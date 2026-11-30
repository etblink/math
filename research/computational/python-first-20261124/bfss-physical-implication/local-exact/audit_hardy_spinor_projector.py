"""Exact normalization check for the four-plane Hardy spinor projector."""
import ast
import hashlib
import json
from pathlib import Path

import numpy as np


SOURCE_BLOB = "4f6779e6a1c562b16a2f7a4b9f15aba504fa7a5a"


def source_words():
    raw = Path(__file__).with_name("local_beta_sparse.py").read_bytes()
    prefix = f"blob {len(raw)}\0".encode()
    assert hashlib.sha1(prefix + raw).hexdigest() == SOURCE_BLOB
    tree = ast.parse(raw)
    gamma = next(node.value for node in tree.body
                 if isinstance(node, ast.Assign)
                 and any(isinstance(t, ast.Name) and t.id == "gamma" for t in node.targets))
    return ast.literal_eval(gamma.args[0].generators[0].iter)


def gaussian_product(left, right):
    a, b = left
    c, d = right
    return (a @ c - b @ d, a @ d + b @ c)


def main():
    eye = np.eye(16, dtype=np.int64)
    zero = np.zeros_like(eye)
    blocks = {k: np.array(m, dtype=np.int64) for k, m in {
        "I": ((1, 0), (0, 1)), "X": ((0, 1), (1, 0)),
        "Z": ((1, 0), (0, -1)), "J": ((0, 1), (-1, 0)),
    }.items()}
    gamma = []
    for word in source_words():
        matrix = np.ones((1, 1), dtype=np.int64)
        for letter in word:
            matrix = np.kron(matrix, blocks[letter])
        gamma.append(matrix)
    planes = [gamma[k] @ gamma[k+1] for k in (0, 2, 4, 6)]

    def projector_numerator(signs):
        out = (eye, zero)
        for sign, plane in zip(signs, planes):
            out = gaussian_product(out, (eye, -sign*plane))
        return out

    numerator = projector_numerator((1, 1, 1, 1))
    real, imag = numerator
    assert np.array_equal(real, real.T) and np.array_equal(imag, -imag.T)
    assert np.trace(real) == 16 and np.trace(imag) == 0
    assert all(np.array_equal(x, 16*y)
               for x, y in zip(gaussian_product(numerator, numerator), numerator))
    for plane in planes:
        assert np.array_equal(plane @ real, -imag)
        assert np.array_equal(plane @ imag, real)
    twice_generator = (zero, -sum(planes))
    assert all(np.array_equal(x, 4*y)
               for x, y in zip(gaussian_product(twice_generator, numerator), numerator))

    wrong = projector_numerator((-1, 1, 1, 1))
    wrong_action = gaussian_product(twice_generator, wrong)
    assert np.trace(wrong[0]) == 16
    assert all(np.array_equal(x, 2*y) for x, y in zip(wrong_action, wrong))
    assert any(not np.array_equal(x, 4*y) for x, y in zip(wrong_action, wrong))
    print(json.dumps({
        "source_blob": SOURCE_BLOB,
        "projector_trace": 1,
        "plane_eigenvalue": "+i",
        "summed_hermitian_generator_eigenvalue": 2,
        "one_reversed_plane_eigenvalue": 1,
        "one_reversed_plane_detected": True,
    }, indent=2))


if __name__ == "__main__":
    main()
