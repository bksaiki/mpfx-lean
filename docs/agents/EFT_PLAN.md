# EFT engine: open items

What is mechanized is in the README's EFT section (`Mpfx/Eft.lean`). This file keeps the
scope, the model decisions, and the remaining operations of `engine_eft.hpp`.

## Working policy

- **Do not commit.** Commits are made by the repository owner.
- **Side conditions first.** Each operation is proved under conditions that avoid
  its edge cases; fixes to the C++ come later, if at all.
- **Simple fixup.** `round_finalize` is modelled with `nextUp`/`nextDown`, not
  the C++ bit manipulation.

## Model

- Each operation of the C++ type rounds to nearest-even into its format `F` with
  special and overflow maps `S`, `O` (`roundNE F S O`; `±∞` overflow for IEEE).
  `F` is IEEE-like (`p ≠ 1` or a minimum exponent, so RTO is defined). Values are
  `WithSpecial Dyadic`; there is no signed zero.
- Target: `rndUnbounded F .toOdd`, the round-to-odd value in the same `F`.
- Top-level preconditions are on the inputs' formats: `x ∈ F₁`, `y ∈ F₂`. A format's
  exponent doubles as a lower bound on its nonzero values (`2^e ≤ |x|`). Internal
  lemmas assume no overflow directly.
- `round_finalize` needs only a faithful `h` and the sign of `v − h`
  (`roundFinalize_eq`), not an exact error term.

## Remaining operations

Edge cases below are from reading the code and are unconfirmed. Run an
exact-rational simulation over small IEEE-like formats before proving each one.

| Op | Suspected failure | Candidate side condition |
|---|---|---|
| add4 | unknown whether three distillation passes make `a[0]` faithful; simulation (900k random cases, `p = 2..4`) found no failure | add3's method |
| all | `h = ±0` with `l ≠ 0` of the opposite sign: the C++ computes `0 − 1`, a NaN pattern | appears impossible for add/sub/mul/div/sqrt |

Done: `add`, `sub`, `mul`, `sqrt`, `div`, `fma`, `add3`; `addOverflow` and `subOverflow`, exact
against `rnd .toOdd` including overflow (not in the C++ yet). The sqrt and div conditions are
sufficient, not tight. Also open: overflow (the C++ release build saturates to `±maxFinite`;
debug builds assert).

## fma: proof (mechanized as `fma_eq`)

`eft_fma` is ErrFma (Boldo, Muller, "Exact and Approximated Error of the FMA",
IEEE TC 60(2), 2011, Algorithm 5). Their Theorem 1, and Flocq's `ErrFMA_correct_simpl`
(`src/Pff/Pff2Flocq.v`), assume magnitude bounds on `a·x` and `y`. Simulation (exhaustive,
`p = 2..5`, normal and subnormal) showed the grid condition of `mul_eq` suffices; the proof
below is independent. Steps 1 and 4 are `RoundsFinite.mul_sub_mem` and
`RoundsFinite.sub_mem_of_near`.

Notation: `F = A(p, e, ∞)`, `RN` ties-to-even, `x·y ∈ 2^e ℤ`.

1. `two_prod` is exact: with `G = max(cexp x + cexp y, e)`, `xy` and `u1 = RN(xy)` lie in
   `2^G ℤ`, and `|xy − u1| ≤ ulp(xy)/2 ≤ 2^(G+p)`.
2. Both `two_sum`s are exact (`fastTwoSum_eq`), so `v = xy + z = w + α2` for `w = u1 + α1`,
   and `β2 = w − β1 ∈ F`.
3. With `m = min(cexp(xy), cexp(z + u2))`: `w ∈ 2^m ℤ`, and `|α2| ≤ 2^(m−1)`
   (`|α2| ≤ ulp(z + u2)/2`, and `|α2| ≤ |u2| ≤ ulp(xy)/2` since `z ∈ F` is a candidate).
4. **Lemma L.** For `w ∈ 2^m ℤ` (`m ≥ e`), `β1 = RN(w)` with `w − β1 ∈ F`, `a ∈ 2^e ℤ`,
   `|a| ≤ 2^(m−1)`, `r1 = RN(w + a)`: `β1 − r1 ∈ F` and `w − r1 ∈ F`.
   * `w ∈ F`: `β1 = w`. If `m = e` then `a = 0`. Otherwise `w/2 ∈ F` and `|a| ≤ |w|/2`, so
     `w/2 ≤ r1 ≤ 2w` and Sterbenz applies.
   * `w ∉ F`: `cexp w > m`, so `w` is at least `2^m` from its neighbours `d < u`, and
     `w + a ∈ (d, u)`: `r1 ∈ {d, u}`. If `r1 ≠ β1`, the midpoint, a multiple of `2^m`, is
     within `2^(m−1)` of `w`, so equals `w`; the differences are `±ulp w` and `±ulp w / 2`.
5. Hence `γ = RN(RN(β1 − r1) + β2) = w − r1` and `γ + α2 = v − r1`, a multiple of `2^e`:
   `r2 = RN(v − r1)` has its sign (`RoundsFinite.sign_eq`), and `roundFinalize_eq` applies.

Overflow: `|xy| + |z| ≤ M` (a value `M` of `F` within bound) suffices, and simulation shows
no constant `c < 1` would be safe in `c·|…| ≤ M`: failures start at `|xy| + |z| ≈ 1.02 M`.
Every rounded input is at most `|xy| + |z|` except `w = u1 + α1`, which can pass `M` by
`|α2|`; then `|β1| > M` would force `|α2| = ½·2^cexp M` and `u1`, `α1` into `M`'s binade
with one sign, so `|w| ≥ 2^(cexp M + p) > M + ½·2^cexp M`.

Requiring only `|xy| ≤ M` and `|xy + z| ≤ M` is not enough, a spurious overflow in the C++:
with `p = 4`, `M = 30`, `x = −24`, `y = −9/8`, `z = −30`, `xy = 27` rounds (a tie) to
`u1 = 28`, so `z + u2 = −31`, a tie between `−30` and `−32` that RNE overflows to `−∞`,
although `xy + z = −3`.

## add3: proof (mechanized as `add3_eq`)

Simulation: exhaustive over `p = 2..4` (normal and subnormal), about 1.7M triples, no
failure; `p = 1` fails (e.g. `16 + 16 + 16`). The output `a[0]` is faithful but not always
`RN(v)`, so the proof goes through `roundFinalize_eq`. Notation as for fma, `v = x0 + x1 + x2`.

1. **Pass 1** (`distill3<false>`): `s0 = RN(x0 + x1)`, `s1 = RN(s0 + x2)`, `b1 = RN(e0 + e1)`.
   If `s0 + x2 ∉ F` then `|e0 + e1| ≤ |s1|` (`p ≥ 2`): `|e1| ≤ 2^(cexp y − 1) ≤ |s1|/4` for
   `y = s0 + x2` normal, and `|e0| ≤ 2^(cexp s0 − 1) ≤ |s1|/2` (`|s0| ≤ 2|y|` by Sterbenz).
   So a swap (`|s1| < |b1|`) forces `e1 = 0`, `b1 = e0`, `b2 = 0`. Either way the output
   `(A, B, C)` has `|B| ≤ |A|` and `B = RN(B + C)`.
2. **Pass 2** (`distill3<true>`): `|C| ≤ 2^(cexp B − 1)` and `W = A + B` lies on `2^cexp B`.
   **Lemma** (`RoundsFinite.isFaithfulRound_of_near`): for `w` on `2^m` (`m ≥ emin`) and
   `|a| ≤ 2^(m−1)`, `RN(RN(w) + a)` is faithful for `w + a`. If `w ∉ F`, its neighbours
   `d < w < u` are `2^m` away; for `RN(w) = d` and `a < 0`, values of `F` below `d` lie on
   `2^(cexp w − 1)`, so are at least `2^m` away, and at exactly `2^m` both roundings are ties
   between neighbours of opposite parity, so both pick `d`.
3. No swap: `|v − s1| ≤ |s1|` for a faithful `s1` of a multiple of `2^emin`, so
   `|b1| ≤ |s1|`; `b1 = RN(v − s1)` has its sign, and `roundFinalize_eq` applies.

Overflow: `|x0| + |x1| + |x2| < M` (a value `M` of `F` within bound) suffices, and simulation
shows `≤ M` fails: `p = 3`, `M = 14`, `−10 − 1 − 3`: `x0 + x1 = −11` ties to `−12`, then
`−12 − 3 = −15` ties to `−16`. Every rounded input is within `M + ½·2^cexp M`, which rounds
within `M` (`RoundsFinite.abs_le_of_lt`).

## addOverflow: overflow-correct `add` (mechanized as `addOverflow_eq`; `subOverflow` is `addOverflow(x, −y)`)

`add` overflows wrongly on `[M + ½ulp(M), M + ulp(M))` for IEEE-like `F` (`M` odd): RNE
overflows there (`two_sum`'s sum is `±∞`), but round-to-odd gives `±M`. On overflow,
`addOverflow` runs `two_sum`/`round_finalize` on `x/2`, `y/2` and returns `2 * r`:

1. `|v| ≥ M + ½ulp(M)` forces `|x|, |y| ≥ ½ulp(M)`, so with `emin + p + 1 ≤ cexp M` the halves
   are exact (`half_mem`), and `|v/2| ≤ M` cannot overflow: `r = RTO(v/2)`.
2. `RTO(v) = 2r` above the subnormal range, `p ≥ 2` (`RoundsFinite.toOdd_two_mul`).
3. RNE of `2r ∈ F` is `2r` if `|2r| ≤ M`, otherwise `O`, as for round-to-odd.

Without overflow, `M` odd keeps `RTO(v)` within `M`. Simulation (`p = 2..4`) found no failure;
with `M` even, both `add` and `addOverflow` fail even without overflow.
