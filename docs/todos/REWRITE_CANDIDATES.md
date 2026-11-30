# Candidate rewrites beyond Fig. 11

Exploration, not a plan. Each candidate below is a general identity in the
style of §5. None is in the draft. Mechanized by the owner's choice (FPY_PLAN's
provisional decisions): Underflow, Scale (replacing Rescale), ModeLower (as ModeToRTN
and ModeToRTZ), and FloatToFixed with `exp = −∞`. The rounding identities were checked
with a random exact-rational test (20k cases over all seven modes), not proved.
Where a side condition is marked *necessary*, dropping it gave counterexamples.

Notation follows Fig. 11: `[C] s ⇝ s′ if φ`. Each `s′` first binds `e` to a
fresh `t`. `F_C = A(p, exp, b, S)`, and `Fixed(n, rm)` is `A(∞, n, ∞, ∅)`.

## Summary

| # | Name | Kind | Unlocks | Lean basis |
| --- | --- | --- | --- | --- |
| 1 | Underflow | lower | static contexts on both sides of the subnormal boundary; FTZ targets | **mechanized**: `equiv_underflow` |
| 2 | FixedToFloat | lower⁻¹ | **dropped** as written; only the semantic and binade variants are of use | `rndUnbounded_eq_fixed`, read backwards |
| 3 | ModeLower | lower | RTO and other modes from `floor` alone | **mechanized**: `equiv_modeToRTN`, `equiv_modeToRTZ` |
| 4 | TestThrough | branch | tests on `round(t)` move to `t` (`ftz`) | `overflows_iff_of_threshold` |
| 5 | Scale | lower | Rescale for any `p` and any (dynamic) `k` | **mechanized**: `equiv_scale` (static `k`) |
| 6 | Translate | lower | rounds only the unaligned part; with 2, gives the magic-number trick | new, easy |
| 7 | Retarget | context | Elim and Insert as instances; static Overflow and Underflow | `equiv_reround` (exists) |
| 8 | Mirror | lower | RTP from RTN; rounding only `t ≥ 0` | `RoundsFinite.neg_*` |
| 9 | Algebra | exact | factor out a shared `2ⁿ`; reassociate to fit native types | new |
| 10 | Enumerate | context | a runtime context drawn from a finite set becomes a few static ones | refinement |
| 11 | Meet / Fuse | merge | merges two roundings into one | `roundsRTZ_RTZ_finite`, … |
| 12 | Case / Prune / Const | structural | Special and Overflow become corollaries | — |

Underflow, ModeLower and TestThrough are the strongest. Each closes a gap the draft
itself shows (Triton's flushed subnormals, Split's RTO example, `cdna2`'s `ftz`).

## Lowering a rounding

### 1. Underflow (splitting off subnormals)

| C | s | s′ | φ |
| --- | --- | --- | --- |
| C | `x = round(e)` | `if abs(t) < 2^(exp+p−1) then with Fixed(exp, rm) in x = round(t)`<br>`else with C_N in x = round(t)` | `F_C = A(p, exp, ∞, S)`, `1 < p < ∞`; `C_N` is `C` with `exp = −∞` |

This is the dual of Overflow: Overflow removes `b`, and Underflow removes `exp`.
The threshold does not depend on the mode, unlike Overflow's, because the
canonical exponent is a function of `|t|` alone. NaN and `±∞` fall to the
`else` branch, which keeps `S`, so Special is not needed first. A bounded `F_C`
also works if both branches keep `b`.

- Both branches have static contexts. The subnormal branch goes straight to
  Scale with no `logb`, so FloatToFixed is needed only on the normal side.
- Mechanized as `equiv_underflow`, with the test `−θ < t and t < θ` (exact, no
  `abs`) and any shared `b`. It rests on `rndUnbounded_congr`: for `p ≠ 1`, rounding
  depends on the format only through the canonical exponent.
- The normal branch can use native operations that flush subnormals. §7.1.2
  reports that Triton flushes FP32 subnormals by default, which broke the FMA
  chain; Underflow makes that hazard explicit and checkable.

**Relation to FloatToFixed.** FloatToFixed's `max` is Underflow's branch:
`logb(t) − p + 1 < exp` iff `|t| < 2^(exp+p−1)`. So FloatToFixed with a finite `exp`
factors into three steps:

1. Underflow. The subnormal branch is `Fixed(exp)`.
2. FloatToFixed with `exp = −∞` on the normal branch: `n = logb(t) − p + 1`, with no
   `max`. The guard rules out `t = 0`.
3. A branch join. Both branches end in `with Fixed(m) in x = round(t)`, so
   `if c then (m = a; s) else (m = b; s)` becomes `m = (c ? a : b); s`, and
   `c ? exp : logb(t) − p + 1` is the `max`. This is Case (12) run backwards.

| Underflow, then FloatToFixed | FloatToFixed directly |
| --- | --- |
| one branch | no branch (SIMD, GPU) |
| subnormal side static: Scale with `k = exp` applies | `n` is data-dependent everywhere |
| no `max` | `max` |

So FloatToFixed has two variants: `exp = −∞` is the primitive, and the finite one is
the composite above. Mechanized: `equiv_floatToFixed_expBot` is the primitive, and
`equiv_floatToFixed` (the draft's, emitting `max(…, −inf)` at `exp = ⊥`) stays as stated.
Both are instances of `equiv_floatToFixed_of`, which takes any position expression.

### 2. FixedToFloat (converse of FloatToFixed)

| C | s | s′ | φ |
| --- | --- | --- | --- |
| C | `with R in n = max(logb(t) − p + 1, exp);`<br>`with Fixed(n, rm) in x = round(t)` | `with C_F in x = round(t)` | `F_{C_F} = A(p, exp, ∞, ·)`, `p ≥ 2`, `n` dead |

A weaker semantic condition suffices: `Ψ ⊨ val(n) = max(msb(t) − p + 1, exp)`,
which digit-bound analysis states directly (`val(logb(e)) = msb(e)`). A second
instance applies when `fmt(t)` lies in a single binade: then `Fixed(n)` with a
constant `n` is rounding into a `p`-digit float.

**Dropped as written.** The left-hand side matches only the exact text that
FloatToFixed produces. A hand-written specification would almost never contain
it, since nobody writes the `max` with `exp`, least of all `max(…, −∞)`. So the
rule can only undo FloatToFixed. The two variants above are different rewrites:

- **Semantic variant.** This is the only form that could reach the §7.2 CDNA3
  designs, which "round the final sum at a position computed from the sum
  itself" and get no maximum bound. It needs digit-bound analysis to feed rewrite
  conditions, because format inference cannot relate `n` to `t`. That is a large
  change, and it is worth making only if CDNA3's specification computes the
  position from `logb` of the sum. That has not been checked.
- **Binade variant.** It is used only by the magic-number trick, and it needs
  Translate (6).

### 3. ModeLower (each mode from `floor`)

| C | s | s′ | φ |
| --- | --- | --- | --- |
| C | `x = round(e)` | `with Fixed(n, RTN) in f = round(t);`<br>`with R in if f == t then x = f else x = sel_rm(t, f, f + 2ⁿ)` | `F_C = Fixed(n, rm)` |

Every mode returns `RD(t)` or `RU(t)` (faithfulness). `sel_rm` is an exact test:

- RTZ and RAZ test the sign of `t`.
- RTO tests the parity of `f·2⁻ⁿ`.
- RNE and RNA compare `t − f` with `2ⁿ⁻¹` and break ties by parity or by sign.

`trunc` (RTZ) also works as the base mode.

- No hardware rounds to odd, yet §5.1's own Split example ("FP32 under RNE
  equals FP64 under RTO, then FP32") needs an RTO intermediate. After
  FloatToFixed and Scale, ModeLower reduces RTO to `floor` plus a parity test.
  This closes the gap in the draft's own example.
- It also covers targets with only one rounding primitive: integer conversion
  (RTZ), or Triton's FP16 (nearest only).
- Caveat: `t − f` is exact under `R`, but a native datatype must still hold it,
  and Insert decides that.
- Mechanized in two forms, `equiv_modeToRTN` (base `floor`) and
  `equiv_modeToRTZ` (base `trunc`: `g ± q` away from zero), for any `n` and finite
  `t`. Parity is a second base rounding at `2q`, `fEven` (`gEven`): the base
  result is even exactly when it equals that, so the parity modes need no other
  primitive. The tests are `roundsUp` and `roundsAway` (`RoundsUp`, `RoundsAway`
  over ℝ).

### 4. TestThrough (moving a comparison through a rounding)

| C | s | s′ | φ |
| --- | --- | --- | --- |
| C | `with C in r = round(t); if r ⋈ k then s₁ else s₂` | `with C in r = round(t); if t ⋈′ τ then s₁ else s₂` | `k ∈ F_C`; `rnd_C(t) ⋈ k ⟺ t ⋈′ τ` |

`τ` exists by monotonicity. The argument is Overflow's threshold argument
(`overflows_iff_of_threshold`) generalized from `b` to any `k`.

- The test no longer reads `r`, so `round(t)` can move into the branch that uses
  it, and condition refinement narrows `t` instead of `r`.
- `ftz` (`cdna2`, on every product and partial sum): after this rewrite, the
  flush branch needs no rounding. In the other branch `|t| ≥ τ`, so no result is
  subnormal, and Retarget (7) gives Underflow's static `C_N` with no branch.
- Caveat: tests on `abs(r)` need a symmetric mode. Directed modes need a
  threshold per sign, as in the fixed Overflow.

### 5. Scale (Rescale for any format)

| C | s | s′ | φ |
| --- | --- | --- | --- |
| C | `x = round(e)` | `with R in u = 2⁻ᵏ * t; with C_k in r = round(u); with R in x = 2ᵏ * r` | `C_k` is `C` scaled by `2⁻ᵏ`: `A(p, exp − k, b·2⁻ᵏ, S)`, with maps scaled |

The draft's Rescale is the case `p = ∞`, `k = exp`. The identity holds for finite `p` and
every mode, including the parity modes, because scaling leaves the significand
unchanged. `k` may be data-dependent.

- Mechanized as `equiv_scale` for any defined `A(p, exp, b, S)`, every mode and
  every integer `k` (`rndUnbounded_scale`, via `isOdd_scale`). It replaces
  `equiv_rescale`.
- A `k` computed at run time is not stated by the current `Equiv`, which needs a
  known `C` and a `C₀` that `Denotes`. This is the same obstacle as chaining
  Scale after FloatToFixed (FPY_PLAN).
- A context with a data-dependent exponent field, such as block floating point
  or a shared exponent (`A(p, e_blk − c)`), becomes the static `A(p, −c)` applied
  to a scaled value. That static context can then be lowered natively or split.
  FloatToFixed cannot do this, because its condition needs `F_C` statically.

### 6. Translate (moving an aligned addend through a fixed-point rounding)

| C | s | s′ | φ |
| --- | --- | --- | --- |
| C | `x = round(e)` | `with R in u = t + a; with C in r = round(u); with R in x = r − a` | `F_C = Fixed(n, rm)`, `a ∈ 2ⁿℤ`, and the condition for `rm` below |

The condition depends on the mode, and each condition is *necessary*:

| Mode | Condition |
| --- | --- |
| RTN, RTP | none |
| RNE, RTO | `a ∈ 2ⁿ⁺¹ℤ` (parity) |
| RTZ, RAZ, RNA | `t` and `t + a` have the same sign on `fmt(t)` |

- Read right to left, `round(a + t)` becomes `a + round(t)`, so only the
  unaligned part is rounded, and that part may fit a narrower native type.
- With the binade variant of FixedToFloat (2), it gives the **magic-number trick** (below).

## Changing the context

### 7. Retarget (substituting a context)

| C | s | s′ | φ |
| --- | --- | --- | --- |
| C | `x = op(...)` | `with C′ in x = op(t₁, …, tₖ)` | `rnd_C = rnd_{C′}` on `op♯(F₁, …, Fₖ)` |

Elim (`C′ = R`) and Insert (`C = R`) are instances. `equiv_reround` already
states this rule. New instances:

- **Static Overflow.** If `op♯` cannot reach either threshold, drop `b` with no
  branch.
- **Static Underflow.** If `op♯` is subnormal-free, drop `exp`.
- **Drop a special-map entry** that `op♯` cannot reach.
- **Change the mode by sign**: RTZ = RTN on `t ≥ 0` (`toNegative_iff_toZero_of_nonneg`).
  This needs sign information, which `A`'s symmetric bound lacks. Finite sets
  have it, and so does the implementation's bound per sign (footnote 7).

### 8. Mirror (negating through a rounding)

| C | s | s′ | φ |
| --- | --- | --- | --- |
| C | `x = round(e)` | `with R in u = −t; with C̄ in r = round(u); with R in x = −r` | `C̄` swaps RTP and RTN and mirrors `S` and `O` |

For symmetric modes there is also an absolute-value form:
`a = abs(t); r = round_C(a); x = copysign(r, t)`.

- Implements RTP with only `floor`.
- The absolute-value form rounds only `t ≥ 0`. There, RTZ = RTN and RAZ = RTP,
  so with Retarget (7) only the unsigned instructions and mode logic are needed.

### 10. Enumerate (unswitching a context drawn from a finite set)

| C | s | s′ | φ |
| --- | --- | --- | --- |
| C | `with c in s` | `if f == v₁ then with c[v₁] in s elif … else with c[vₖ] in s` | the field `f` of `c` has abstract value `{v₁, …, vₖ}` (Fig. 6) |

- Each branch has a known context, so Elim, Insert and Split apply in it. This
  suits a specification that takes a rounding mode or an output format as a
  runtime flag, which call-site specialization cannot fix statically.
- Gap: refinement on context fields, or on equality with a member of a finite
  set, is not in §4.2. The cost is `k×` code.

## Exact arithmetic and merging

### 9. Algebra (real identities under `R`)

| C | s | s′ | φ |
| --- | --- | --- | --- |
| R | `x = e` | `x = e′` | `e = e′` over ℝ; every operand's format ⊆ ℝ |

The formats must exclude the special values because IEEE special rules break
associativity and distributivity (`∞ − ∞`, `0 · ∞`).

- **Factor.** `Σ 2ⁿ·rᵢ ⇝ 2ⁿ·Σ rᵢ`. After Scale, Fig. 2's loop does
  `s += up * t` in `double`. Factored, it is an `int64` sum and one scaling.
- **Reassociate** so that each partial sum stays Insert-able into a native type.
- Needs a list-level form for `sum`.

### 11. Meet / Fuse (merging two roundings)

| C | s | s′ | φ |
| --- | --- | --- | --- |
| C | `with C′ in r = op(...); with C in x = round(r)` | `with C in x = op(...)` | Split's condition; `r` dead (**Fuse**: Split, read backwards) |
| C | `with Fixed(n₁, rm) in y = round(t); with Fixed(n₂, rm) in x = round(y)` | `with R in n = max(n₁, n₂); with Fixed(n, rm) in x = round(t)` | `rm ∈ {RTZ, RAZ, RTN, RTP, RTO}`; `y` dead (**Meet**) |

- Meet allows data-dependent `n₁` and `n₂`. Fixed-point formats are totally
  ordered by containment, so the Mpfx same-mode rules always apply in one
  direction.
- Removes redundant roundings in specifications, such as chained quantization
  (FP32 → BF16 → FP8 under RTZ or RTO) or a truncation followed by another
  truncation.

## Structural: Case / Prune / Const

Three generic rewrites make the existing lowerings into corollaries:

- **Case**: `s ⇝ if e then s else s`, for a total, exact Boolean `e`.
- **Prune**: drop a branch whose refined environment is empty.
- **Const**: `[C] x = round(t) ⇝ x = rnd_C(v)` if `fmt(t) = {v}`.

They decompose the existing rewrites:

| Rewrite | Decomposition |
| --- | --- |
| Special | Case on `isnan`, `== ±∞`, `== 0`, then Const in each branch |
| Overflow | Case on the thresholds, then Const (`ovf±`) and Retarget (drop `b`) |
| Underflow | Case, then Retarget in each branch |

The compiler could then invent case splits of its own, such as by binade for the
trick below. This decomposition exposes two gaps:

- `A`'s symmetric bound cannot express per-sign thresholds (E4M3 under RTP:
  `448` and `−480`), so Overflow under directed modes does not decompose without
  a bound per sign.
- §4.2 has no `isnan` refinement, which FPY_PLAN already notes.

## Derived example: the magic-number trick

Consider `[Fixed(n, RNE)] x = round(t)` with `|t| < 2^(51+n)` and
`M = 1.5·2^(52+n)`:

1. **Translate** with `a = M`. `M·2⁻ⁿ` is even, so the parity condition holds:
   `u = t + M; r = round(u); x = r − M`.
2. **FixedToFloat**, binade variant. `u ∈ [2^(52+n), 2^(53+n))`, so
   `Fixed(n, RNE)` on `u` is FP64 under RNE.
3. **Fuse** with `C′ = R`: `with FP64(RNE) in r = t + M`.
4. **Insert**: `x = r − M` is exact in FP64.

The result is two native adds, with no scaling and no integer conversion. Unlike
Scale, it works when `2⁻ⁿt` would overflow an integer type. The test also
confirms it for RTN, RTP and RTO; RTZ fails, as Translate predicts.

## Where these fit in §6's phase order

```
Elim → Split/Insert → [Fuse, Meet, Algebra] → Special → Overflow → Underflow
     → FloatToFixed → Scale → [ModeLower, Mirror] (if the target lacks rm)
Enumerate, TestThrough: before analysis or between passes; they improve formats
Retarget: wherever a later rewrite's condition fails only because C is too specific
```
