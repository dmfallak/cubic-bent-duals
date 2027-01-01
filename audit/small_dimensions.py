#!/usr/bin/env python3
"""Independent verification of the small-dimension table and explicit examples.

Requires only the Python 3 standard library. Run from the repository root:

    python3 audit/small_dimensions.py

This script reproduces:
  1. The exhaustive small-dimension table (n = 0, 1, 2, 3, 4) of cubic Boolean
     functions, bent counts, ordered cubic pairs, unit-correlation pairs
     (|Phi| = 1), and the largest squared correlation strictly below 1.
  2. The 3-variable witness f(x) = x1 x2 x3 achieving |Phi|^2 = 25/32.
  3. The 6-variable radical-free cubic bent dual pair from Verify.lean.
  4. The dual algebraic degrees of the 10-variable homogeneous cubic bent
     functions h_3^{10} and h_4^{10} outside M# from Appendix A of
     A. Polujan and A. Pott, Des. Codes Cryptogr. 88 (2020), 1701-1722
     (arXiv:1908.11271).
"""

from fractions import Fraction
import time


def fwht(values):
    """Exact integer Fast Walsh-Hadamard Transform."""
    a = list(values)
    h = 1
    n = len(a)
    while h < n:
        step = h * 2
        for i in range(0, n, step):
            for j in range(i, i + h):
                u = a[j]
                v = a[j + h]
                a[j] = u + v
                a[j + h] = u - v
        h = step
    return a


def mobius(n, table):
    """Exact F_2 Mobius transform (truth table <-> ANF coefficients)."""
    a = list(table)
    for i in range(n):
        bit = 1 << i
        for x in range(1 << n):
            if x & bit:
                a[x] ^= a[x ^ bit]
    return a


def anf_degree(anf):
    """Algebraic degree of a Boolean function given its ANF bit-vector."""
    return max((m.bit_count() for m, c in enumerate(anf) if c), default=-1)


def count_affine_derivatives_cubic(n, tt):
    """Count nonzero directions a in F_2^n for which D_a f is affine.

    For a cubic Boolean function f, D_a f is affine iff D_{e_j} D_{e_i} D_a f(0) = 0
    for all 0 <= i < j < n.
    """
    basis_pairs = [(1 << i, 1 << j) for i in range(n) for j in range(i + 1, n)]
    count = 0
    for a in range(1, 1 << n):
        affine = True
        for ei, ej in basis_pairs:
            # D_ej D_ei D_a f(0)
            val = (
                tt[0]
                ^ tt[a]
                ^ tt[ei]
                ^ tt[a ^ ei]
                ^ tt[ej]
                ^ tt[a ^ ej]
                ^ tt[ei ^ ej]
                ^ tt[a ^ ei ^ ej]
            )
            if val:
                affine = False
                break
        if affine:
            count += 1
    return count


def compute_small_dimensions():
    """Compute exact table entries for n = 0, 1, 2, 3, 4."""
    rows = []

    # n = 0, 1, 2, 3: direct exhaustive enumeration over every ordered pair (f, g).
    for n in range(4):
        N = 1 << n
        # Every Boolean function on F_2^n with n <= 3 has algebraic degree <= 3.
        cubics = []
        for mask in range(1 << N):
            tt = [(mask >> x) & 1 for x in range(N)]
            assert anf_degree(mobius(n, tt)) <= 3
            cubics.append(tt)

        signs_list = [[1 - 2 * b for b in tt] for tt in cubics]
        walsh_list = [fwht(s) for s in signs_list]

        bent_count = 0
        if n % 2 == 0:
            bent_mag = 1 << (n // 2)
            bent_count = sum(
                1 for w in walsh_list if all(abs(v) == bent_mag for v in w)
            )

        target_sq = N**3
        unit_pairs = 0
        best_lt_sq = 0
        checked = 0
        for w in walsh_list:
            for s in signs_list:
                num = sum(wi * si for wi, si in zip(w, s))
                sq = num * num
                assert sq <= target_sq
                checked += 1
                if sq == target_sq:
                    unit_pairs += 1
                elif sq > best_lt_sq:
                    best_lt_sq = sq

        assert checked == len(cubics) ** 2
        best_frac = Fraction(best_lt_sq, target_sq) if best_lt_sq > 0 else None
        rows.append((n, len(cubics), bent_count, checked, unit_pairs, best_frac))

    # n = 4: first verify directly that deg(f) <= 3 iff popcount(truth table) is even.
    # The coefficient of x0 x1 x2 x3 in the ANF is the XOR of all 16 truth-table bits.
    n = 4
    N = 16
    cubics_4 = []
    for mask in range(1 << N):
        even_weight = (mask.bit_count() & 1) == 0
        # Spot-check Mobius consistency on all 65,536 truth tables.
        tt = [(mask >> x) & 1 for x in range(N)]
        top_coeff = 0
        for b in tt:
            top_coeff ^= b
        assert (top_coeff == 0) == even_weight
        if even_weight:
            cubics_4.append(mask)
    assert len(cubics_4) == 32768

    # For each of the 32,768 cubic functions f, evaluate sum_y W_f(y) (-1)^{g(y)} over
    # all 32,768 even-weight cubic functions g by splitting y in {0..7} and y in {8..15}
    # and tracking exact sum multiplicities by half-weight parity (even+even, odd+odd).
    # This accounts for all 32,768^2 = 1,073,741,824 ordered pairs with exact counts.
    target_abs = 64  # sqrt(16^3) = sqrt(4096) = 64
    target_sq = N**3
    bent_count = 0
    unit_pairs = 0
    best_lt_abs = 0
    checked = 0

    for mask in cubics_4:
        a = [1 - 2 * ((mask >> x) & 1) for x in range(16)]
        # Inline N=16 FWHT
        for i in range(0, 16, 2):
            u, v = a[i], a[i + 1]
            a[i], a[i + 1] = u + v, u - v
        for i in range(0, 16, 4):
            u, v = a[i], a[i + 2]
            a[i], a[i + 2] = u + v, u - v
            u, v = a[i + 1], a[i + 3]
            a[i + 1], a[i + 3] = u + v, u - v
        for i in range(0, 16, 8):
            for j in range(i, i + 4):
                u, v = a[j], a[j + 4]
                a[j], a[j + 4] = u + v, u - v
        for j in range(8):
            u, v = a[j], a[j + 8]
            a[j], a[j + 8] = u + v, u - v

        if all(v == 4 or v == -4 for v in a):
            bent_count += 1

        # Exact sum-multiplicity tables for the two 8-bit halves, split by parity of g.
        le, lo = {0: 1}, {}
        for k in range(8):
            wk = a[k]
            nle, nlo = {}, {}
            for s, c in le.items():
                sp, sm = s + wk, s - wk
                nle[sp] = nle.get(sp, 0) + c
                nlo[sm] = nlo.get(sm, 0) + c
            for s, c in lo.items():
                sp, sm = s + wk, s - wk
                nlo[sp] = nlo.get(sp, 0) + c
                nle[sm] = nle.get(sm, 0) + c
            le, lo = nle, nlo

        re_, ro = {0: 1}, {}
        for k in range(8, 16):
            wk = a[k]
            nre, nro = {}, {}
            for s, c in re_.items():
                sp, sm = s + wk, s - wk
                nre[sp] = nre.get(sp, 0) + c
                nro[sm] = nro.get(sm, 0) + c
            for s, c in ro.items():
                sp, sm = s + wk, s - wk
                nro[sp] = nro.get(sp, 0) + c
                nre[sm] = nre.get(sm, 0) + c
            re_, ro = nre, nro

        for ld, rd in ((le, re_), (lo, ro)):
            for sl, cl in ld.items():
                for sr, cr in rd.items():
                    cnt = cl * cr
                    checked += cnt
                    mag = abs(sl + sr)
                    assert mag <= target_abs
                    if mag == target_abs:
                        unit_pairs += cnt
                    elif mag > best_lt_abs:
                        best_lt_abs = mag

    assert checked == len(cubics_4) ** 2
    rows.append(
        (
            4,
            len(cubics_4),
            bent_count,
            checked,
            unit_pairs,
            Fraction(best_lt_abs * best_lt_abs, target_sq),
        )
    )
    return rows


def verify_three_variable_witness():
    """Verify f(x) = x0 x1 x2 achieves |Phi|^2 = 25/32."""
    n = 3
    tt_f = [1 if x == 7 else 0 for x in range(8)]
    w_f = fwht([1 - 2 * b for b in tt_f])
    tt_g = [1 if v < 0 else 0 for v in w_f]
    assert anf_degree(mobius(n, tt_f)) == 3
    assert anf_degree(mobius(n, tt_g)) == 3
    num = sum(wi * (1 - 2 * gi) for wi, gi in zip(w_f, tt_g))
    phi_sq = Fraction(num * num, 8**3)
    assert phi_sq == Fraction(25, 32)
    return w_f, phi_sq


def verify_six_variable_witness():
    """Verify the 6-variable radical-free cubic bent dual pair."""
    n = 6

    def P(z):
        a, b, c = (z >> 0) & 1, (z >> 1) & 1, (z >> 2) & 1
        p0 = a ^ b ^ (b & c)
        p1 = b ^ c ^ (c & a)
        p2 = c ^ a ^ (a & b)
        return p0 | (p1 << 1) | (p2 << 2)

    for z in range(8):
        assert P(P(z)) == z

    def dot3(u, v):
        return (u & v).bit_count() & 1

    tt_f = [dot3(w & 7, P(w >> 3)) for w in range(64)]
    tt_g = [dot3(P(w & 7), w >> 3) for w in range(64)]

    deg_f = anf_degree(mobius(n, tt_f))
    deg_g = anf_degree(mobius(n, tt_g))
    assert deg_f == 3 and deg_g == 3

    w_f = fwht([1 - 2 * b for b in tt_f])
    w_g = fwht([1 - 2 * b for b in tt_g])
    assert all(w_f[y] == 8 * (1 - 2 * tt_g[y]) for y in range(64))
    assert all(w_g[x] == 8 * (1 - 2 * tt_f[x]) for x in range(64))

    pos_f = sum(1 for v in w_f if v == 8)
    neg_f = sum(1 for v in w_f if v == -8)
    pos_g = sum(1 for v in w_g if v == 8)
    neg_g = sum(1 for v in w_g if v == -8)
    assert (pos_f, neg_f) == (36, 28) and (pos_g, neg_g) == (36, 28)

    aff_f = count_affine_derivatives_cubic(n, tt_f)
    aff_g = count_affine_derivatives_cubic(n, tt_g)
    assert aff_f == 0 and aff_g == 0
    return deg_f, deg_g, (pos_f, neg_f), aff_f, aff_g


# Explicit ANFs of the 10-variable homogeneous cubic bent functions from
# Appendix A of Polujan and Pott (Des. Codes Cryptogr. 88 (2020), 1701-1722,
# arXiv:1908.11271). Digits 0..9 denote variables x_0..x_9.
POLUJAN_POTT_10 = {
    "h_1^{10} (in M#)": (
        "015 017 018 019 023 026 027 028 034 038 039 046 048 049 067 068 "
        "125 126 128 129 159 168 178 179 189 236 239 245 246 247 248 256 "
        "258 259 269 279 345 346 356 357 359 367 378 379 389 457 459 467 "
        "468 479 589 678 679"
    ),
    "h_2^{10} (in M#)": (
        "012 013 014 015 016 017 018 019 023 024 025 029 036 037 038 045 "
        "048 049 056 059 067 068 078 079 123 126 127 128 134 135 139 145 "
        "148 149 156 159 167 168 178 179 234 235 236 237 238 239 245 248 "
        "249 256 259 267 268 278 279 345 348 349 356 359 367 368 378 379 "
        "456 478 489 568 579 679"
    ),
    "h_3^{10} (outside M#)": (
        "012 015 017 019 024 025 028 029 034 039 046 049 058 067 078 089 "
        "125 126 128 129 159 168 178 179 189 236 239 245 246 247 248 256 "
        "258 259 269 279 345 346 356 357 359 367 378 379 389 457 459 467 "
        "468 479 589 678 679"
    ),
    "h_4^{10} (outside M#)": (
        "015 016 017 019 023 024 026 028 029 034 035 037 038 039 046 056 "
        "057 059 068 069 089 124 127 128 129 135 136 137 145 148 156 158 "
        "159 167 169 178 179 189 236 238 245 246 247 249 257 258 269 278 "
        "279 289 346 348 349 357 359 367 368 369 379 389 457 458 459 468 "
        "469 478 479 489 567 579 589 679"
    ),
}


def verify_polujan_pott_10():
    """Verify bentness, degree, affine derivatives, and dual degree for h_1..h_4^{10}."""
    n = 10
    results = []
    for label, monomial_str in POLUJAN_POTT_10.items():
        terms = monomial_str.split()
        anf = [0] * (1 << n)
        for term in terms:
            mask = 0
            for ch in term:
                mask |= 1 << int(ch)
            anf[mask] ^= 1
        tt = mobius(n, anf)
        w = fwht([1 - 2 * b for b in tt])
        assert all(abs(v) == 32 for v in w), f"{label} is not bent"
        dual_tt = [0 if v > 0 else 1 for v in w]
        dual_anf = mobius(n, dual_tt)
        deg_f = anf_degree(anf)
        deg_dual = anf_degree(dual_anf)
        assert deg_f == 3
        quartic_terms = sum(
            1 for m, c in enumerate(dual_anf) if c and m.bit_count() == 4
        )
        aff_dirs = count_affine_derivatives_cubic(n, tt)
        if "outside" in label:
            assert deg_dual >= 4
        results.append((label, len(terms), deg_f, deg_dual, quartic_terms, aff_dirs))
    return results


def main():
    t0 = time.perf_counter()

    print("=== Small-dimension exhaustive table (cubic f, g on F_2^n) ===")
    print(
        f"{'n':>2}  {'Functions':>9}  {'Bent':>5}  {'Ordered pairs':>14}  "
        f"{'|Phi|=1':>7}  {'Largest |Phi|^2 < 1':>20}"
    )
    for n, funcs, bent, pairs, unit, best in compute_small_dimensions():
        best_str = "---" if best is None else f"{best.numerator}/{best.denominator}"
        print(
            f"{n:>2}  {funcs:>9,}  {bent:>5,}  {pairs:>14,}  "
            f"{unit:>7,}  {best_str:>20}"
        )

    w3, phi3 = verify_three_variable_witness()
    print(
        f"\n=== 3-variable witness ===\n"
        f"f(x) = x0 x1 x2: W_f = {w3}, |Phi(f, g)|^2 = {phi3.numerator}/{phi3.denominator}"
    )

    df, dg, mults, af, ag = verify_six_variable_witness()
    print(
        f"\n=== 6-variable radical-free witness ===\n"
        f"deg(f) = {df}, deg(g) = {dg}, bent duals verified, "
        f"Walsh +8/-8 multiplicities = {mults[0]}/{mults[1]}, "
        f"nonzero affine derivatives = ({af}, {ag})"
    )

    print("\n=== Polujan-Pott (2020, Appendix A) 10-variable homogeneous cubic bents ===")
    for label, nterms, deg_f, deg_dual, qterms, aff_dirs in verify_polujan_pott_10():
        print(
            f"{label:<23}  terms={nterms:>2}  deg(f)={deg_f}  "
            f"deg(dual)={deg_dual} ({qterms} quartic terms)  "
            f"nonzero affine derivs={aff_dirs}"
        )

    elapsed = time.perf_counter() - t0
    print(f"\nAll checks passed in {elapsed:.2f}s.")


if __name__ == "__main__":
    main()
