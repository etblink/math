#!/usr/bin/env python3
"""Independent reconstruction of the video, not recovered original code.
Python 3 standard library only. Run: python replay.py
"""
import math
import platform


def recurrence(n):
    a, b = 1, 2
    for _ in range(n):
        a, b = b, a+b
    return a


def brute(n):
    return sum((word & (word >> 1)) == 0 for word in range(1 << n))


def matmul(A, B):
    return tuple(tuple(sum(A[i][k]*B[k][j] for k in range(2)) for j in range(2)) for i in range(2))


def matrix(n):
    P, M = ((1,0),(0,1)), ((1,1),(1,0))
    while n:
        if n & 1:
            P = matmul(P, M)
        M = matmul(M, M)
        n >>= 1
    return P[1][0]*2 + P[1][1]


def closed_exact(n):
    # (1+sqrt(5))**k = p + q sqrt(5). Subtract conjugate and divide
    # by 2**k sqrt(5). No floating-point arithmetic is used.
    k = n+2
    p, q = 1, 0
    for _ in range(k):
        p, q = p+5*q, p+q
    result, rem = divmod(2*q, 1 << k)
    assert rem == 0
    return result


def float_binet(n):
    s = math.sqrt(5)
    phi, psi = (1+s)/2, (1-s)/2
    A, B = phi**2/s, -psi**2/s
    return round(A*phi**n+B*psi**n)


def tilings(cells):
    if cells == 0:
        yield ()
    else:
        for tail in tilings(cells-1):
            yield (1,)+tail
        if cells >= 2:
            for tail in tilings(cells-2):
                yield (2,)+tail


def seams(tiles):
    bits = [0]*(sum(tiles)-1)
    pos = 0
    for t in tiles:
        if t == 2:
            bits[pos] = 1
        pos += t
    return tuple(bits)


def main():
    print('Python', platform.python_version())
    print('n  brute  recurrence  exact_Binet  matrix')
    for n in range(1,21):
        values = brute(n), recurrence(n), closed_exact(n), matrix(n)
        assert len(set(values)) == 1, (n, values)
        print(n, *values)
    print('20 four-way rows PASS')
    for n in range(1,11):
        T = list(tilings(n+1)); S = {seams(t) for t in T}
        admissible = {tuple((word >> i)&1 for i in range(n)) for word in range(1<<n) if not word & (word>>1)}
        assert len(T) == len(S) and S == admissible
    print('10 explicit seam-bijection checks PASS')
    total = 0
    for n in range(1,101):
        total += recurrence(n)
        assert total == recurrence(n+2)-3
    print('100 partial-sum checks PASS')
    faults = [n for n in range(1,21) if brute(n) != matrix(n)+(n==12)]
    assert faults == [12]
    print('Injected +1 at n=12 detected exactly:', faults, '; expected', recurrence(12), '; mutated', matrix(12)+1)
    print('Float replay (evaluation order specific):')
    first = next(n for n in range(0,101) if float_binet(n) != recurrence(n))
    print('First mismatch n=', first)
    for n in [32,58,first,85,90]:
        exact, rounded = recurrence(n), float_binet(n)
        print(f'n={n}: exact={exact}, rounded={rounded}, signed error={rounded-exact}')
    # Shifted generating-function coefficient [x^n]F = a(n+1).
    coefficients = [recurrence(n+1) for n in range(21)]
    residual = [coefficients[n]-(coefficients[n-1] if n>=1 else 0)-(coefficients[n-2] if n>=2 else 0) for n in range(21)]
    assert residual == [2,1]+[0]*19
    print('Shifted generating-function coefficients PASS')

if __name__ == '__main__':
    main()
