"""Exact arithmetic controls for the fixed52 ordered-pair energy bookkeeping."""
import json
from fractions import Fraction as F


def dot(v, w):
    return sum(a * b for a, b in zip(v, w))


def subtract(v, w, factor):
    return tuple(a - factor * b for a, b in zip(v, w))


def check_pair(left, right, left_gradient, right_gradient, left_profile, right_profile):
    x = ((1, 2), (3, 1), (2, -1))
    coords = [(a, i) for a in range(3) for i in range(2)]

    def profile_derivative(profile, a, i):
        return sum(profile[a][b] * x[b][i] for b in range(3))

    def skew(a, i, v):
        scale = 2 * a + i + 1
        return (scale * v[1], -scale * v[0])

    direct_gradient = F(1, 2) * sum(
        dot(subtract(left_gradient[a][i], left, profile_derivative(left_profile, a, i)),
            subtract(right_gradient[a][i], right, profile_derivative(right_profile, a, i)))
        for a, i in coords
    )
    skew_direct = -F(1, 16) * sum(
        dot(left, skew(a, i, subtract(
            right_gradient[a][i], right, profile_derivative(right_profile, a, i))))
        for a, i in coords
    )

    def profile_cross(profile, value, gradient):
        return sum(profile_derivative(profile, a, i) * dot(value, gradient[a][i])
                   for a, i in coords)

    nu_left = profile_cross(left_profile, left, right_gradient)
    nu_right = profile_cross(right_profile, right, left_gradient)
    tau = sum(dot(left_gradient[a][i], right_gradient[a][i]) for a, i in coords)
    overlap = dot(left, right)
    ba = sum(profile_derivative(left_profile, a, i) *
             profile_derivative(right_profile, a, i) for a, i in coords)
    grouped_gradient = F(1, 2) * (tau + ba * overlap - nu_left - nu_right)
    beta = -F(1, 2) * sum(dot(skew(a, i, left), right_gradient[a][i]) for a, i in coords)
    t_right = F(1, 2) * sum(profile_derivative(right_profile, a, i) *
                            dot(left, skew(a, i, right)) for a, i in coords)
    t_left = F(1, 2) * sum(profile_derivative(left_profile, a, i) *
                           dot(left, skew(a, i, right)) for a, i in coords)

    # Use a real symmetric stand-in for CV divided by sqrt(2).
    cv_scaled_right = (2 * right[0] - right[1], -right[0] + 3 * right[1])
    v = dot(left, cv_scaled_right)
    radial = sum(x[a][i] ** 2 for a, i in coords)
    base_potential = 2 * overlap
    e0 = direct_gradient + base_potential
    es = radial * e0 + skew_direct - F(1, 8) * v
    correction = F(1, 8) * (-beta + t_right - v)
    assert grouped_gradient == direct_gradient
    assert -beta / 8 + t_right / 8 == skew_direct
    assert radial * (grouped_gradient + base_potential) + correction == es

    # Residuals of deliberately incorrect ordered-pair rules.
    mutations = {
        "swap_profile_for_nu": F(1, 2) * (
            nu_left + nu_right - profile_cross(right_profile, left, right_gradient)
            - profile_cross(left_profile, right, left_gradient)
        ),
        "reverse_beta_sign": beta / 4,
        "reverse_cv_sign": F(v, 4),
        "omit_right_profile_t": -t_right / 8,
        "swap_profile_for_t": (t_left - t_right) / 8,
        "multiply_weight_corrections_by_s_again": (radial - 1) * correction,
        "use_delta_instead_of_delta_squared": (F(1, 4) - F(1, 16)) * e0,
    }
    assert all(mutations.values()), mutations
    return {"e0": str(e0), "es": str(es), "weighted_delta_quarter": str(es + e0 / 16),
            "mutation_residuals": {name: str(value) for name, value in mutations.items()}}


def main():
    left, right = (1, 2), (3, -1)
    left_gradient = (((2, 0), (1, -1)), ((3, 1), (0, 2)), ((-1, 2), (1, 3)))
    right_gradient = (((-1, 1), (2, 1)), ((1, 2), (-2, 3)), ((0, -1), (2, -2)))
    left_profile = ((3, 1, 0), (1, 4, -1), (0, -1, 5))
    right_profile = ((6, -1, 1), (-1, 4, 0), (1, 0, 3))
    forward = check_pair(
        left, right, left_gradient, right_gradient, left_profile, right_profile)
    reverse = check_pair(
        right, left, right_gradient, left_gradient, right_profile, left_profile)
    print(json.dumps({
        "scope": "Synthetic exact ordered-pair bookkeeping controls",
        "forward": forward, "reverse": reverse,
    }, indent=2))


if __name__ == "__main__":
    main()
