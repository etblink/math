// Sparse Gaussian integer arithmetic for the independent FIXED52 replay.
#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <vector>

using Wide = __int128_t;
using UWide = __uint128_t;
constexpr std::size_t dimension = 1 << 24;
constexpr unsigned limb_bits = 30;
constexpr unsigned max_limbs = 5;

struct Entry {
    std::uint32_t mask;
    Wide real;
    Wide imag;
};

class Accumulator {
public:
    std::vector<std::int32_t> slots = std::vector<std::int32_t>(dimension, -1);
    std::vector<Entry> entries;

    void add(std::uint32_t mask, Wide real, Wide imag) {
        auto& slot = slots[mask];
        if (slot < 0) {
            slot = static_cast<std::int32_t>(entries.size());
            entries.push_back({mask, real, imag});
        } else {
            entries[slot].real += real;
            entries[slot].imag += imag;
        }
    }

    std::size_t collect(bool sort_masks) {
        for (const auto& entry : entries)
            slots[entry.mask] = -1;
        const auto empty = [](const Entry& entry) {
            return entry.real == 0 && entry.imag == 0;
        };
        entries.erase(std::remove_if(entries.begin(), entries.end(), empty), entries.end());
        if (sort_masks)
            std::sort(entries.begin(), entries.end(), [](const Entry& a, const Entry& b) {
                return a.mask < b.mask;
            });
        return entries.size();
    }
};

extern "C" {
Accumulator* create_accumulator() { return new Accumulator(); }
void free_accumulator(Accumulator* value) { delete value; }

// Coefficients are assembled from two words. The caller checks the sum
// of absolute contribution bounds before invoking either add operation.
void add_vector(Accumulator* acc, const std::uint32_t* masks,
                const std::int64_t* real, const std::int64_t* imag,
                std::size_t size, std::uint64_t low, std::int64_t high) {
    const Wide coefficient = Wide(high) * (Wide(1) << 64) + Wide(low);
    for (std::size_t i = 0; i < size; ++i)
        acc->add(masks[i], coefficient * real[i], coefficient * imag[i]);
}

void add_action(Accumulator* acc, const std::uint32_t* masks,
                const std::int64_t* real, const std::int64_t* imag,
                std::size_t size, const std::int64_t* terms, std::size_t count) {
    for (std::size_t j = 0; j < count; ++j) {
        const auto flip = static_cast<std::uint32_t>(terms[4*j]);
        const auto parity = static_cast<std::uint32_t>(terms[4*j + 1]);
        const std::int64_t a = terms[4*j + 2], b = terms[4*j + 3];
        for (std::size_t i = 0; i < size; ++i) {
            const int sign = __builtin_parity(parity & masks[i]) ? -1 : 1;
            acc->add(masks[i] ^ flip, sign * (a * real[i] - b * imag[i]),
                     sign * (a * imag[i] + b * real[i]));
        }
    }
}

std::size_t collect(Accumulator* acc) { return acc->collect(true); }
std::size_t collect_primitive(Accumulator* acc) { return acc->collect(false); }

void take_primitive(Accumulator* acc, std::uint32_t* masks,
                    std::int64_t* real, std::int64_t* imag) {
    for (std::size_t i = 0; i < acc->entries.size(); ++i) {
        const auto& entry = acc->entries[i];
        masks[i] = entry.mask;
        real[i] = static_cast<std::int64_t>(entry.real);
        imag[i] = static_cast<std::int64_t>(entry.imag);
    }
    acc->entries.clear();
}

void digits(Wide value, std::int32_t* output, unsigned limbs) {
    const int sign = value < 0 ? -1 : 1;
    UWide magnitude = value < 0 ? UWide(-value) : UWide(value);
    for (unsigned j = 0; j < limbs; ++j) {
        output[j] = sign * static_cast<std::int32_t>(magnitude & ((1U << limb_bits) - 1));
        magnitude >>= limb_bits;
    }
}

void take_section(Accumulator* acc, std::uint32_t* masks,
                  std::int32_t* real, std::int32_t* imag, unsigned limbs) {
    for (std::size_t i = 0; i < acc->entries.size(); ++i) {
        const auto& entry = acc->entries[i];
        masks[i] = entry.mask;
        digits(entry.real, real + i * limbs, limbs);
        digits(entry.imag, imag + i * limbs, limbs);
    }
    acc->entries.clear();
}

void split_word(Wide value, std::uint64_t* output) {
    const auto bits = static_cast<UWide>(value);
    output[0] = static_cast<std::uint64_t>(bits);
    output[1] = static_cast<std::uint64_t>(bits >> 64);
}

// At most 2^24 shared masks and 10 signed products of 30-bit digits
// contribute to one lane. Hence each accumulation has magnitude below 2^88.
void inner(const std::uint32_t* left, const std::int32_t* lr, const std::int32_t* li,
           std::size_t ln, unsigned ll, const std::uint32_t* right,
           const std::int32_t* rr, const std::int32_t* ri, std::size_t rn,
           unsigned rl, std::uint64_t* output) {
    Wide real[2 * max_limbs - 1] = {}, imag[2 * max_limbs - 1] = {};
    for (std::size_t i = 0, j = 0; i < ln && j < rn;) {
        if (left[i] < right[j]) { ++i; continue; }
        if (right[j] < left[i]) { ++j; continue; }
        for (unsigned a = 0; a < ll; ++a) {
            const std::int64_t x = lr[i * ll + a], y = li[i * ll + a];
            for (unsigned b = 0; b < rl; ++b) {
                const std::int64_t u = rr[j * rl + b], v = ri[j * rl + b];
                real[a + b] += x * u + y * v;
                imag[a + b] += x * v - y * u;
            }
        }
        ++i;
        ++j;
    }
    for (unsigned k = 0; k < ll + rl - 1; ++k) {
        split_word(real[k], output + 4*k);
        split_word(imag[k], output + 4*k + 2);
    }
}
}
