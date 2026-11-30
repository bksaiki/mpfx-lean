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

- Hardware: an `Eft.Hardware` with mode `.nearest tb` (RNE in practice) into an
  IEEE-like format (`p ≠ 1` or a minimum exponent, so RTO is defined), with
  overflow through its map (`±∞` for IEEE). Values are `WithSpecial Dyadic`;
  there is no signed zero.
- Target: `rndUnbounded F .toOdd`, the round-to-odd value in the hardware format.
- Top-level preconditions are on the inputs: `x ∈ F₁`, `y ∈ F₂`, with the inferred
  result format (`F₁ ⊕ F₂` for add) within the hardware bound. Internal lemmas
  assume no overflow directly.
- `round_finalize` needs only a faithful `h` and the sign of `v − h`
  (`roundFinalize_eq`), not an exact error term.

## Remaining operations

Edge cases below are from reading the code and are unconfirmed. Run an
exact-rational simulation over small IEEE-like formats before proving each one.

| Op | Suspected failure | Candidate side condition |
|---|---|---|
| div | `fma(q, y, −x)` or the final `/ y` underflows to 0 | lower bounds on `q` and on the remainder's quantum |
| sqrt | `x − r1²` below `2^(emin−1)` for tiny `x` | `x` above a threshold (about `2^(emin + 2p)`) |
| fma | intermediate overflow gives `inf − inf = NaN`, and `round_finalize` can return NaN; ErrFma (Boldo–Muller 2011) assumes no underflow | ErrFma's conditions and no intermediate overflow |
| add3, add4 | unknown whether two (three) distillation passes make `a[0]` faithful | test first |
| all | `h = ±0` with `l ≠ 0` of the opposite sign: the C++ computes `0 − 1`, a NaN pattern | appears impossible for add/sub/mul/div/sqrt |

Done: `add`, `sub`, `mul` (`add_eq`, `sub_eq`, `mul_eq`). Also open: overflow (the C++
release build saturates to `±maxFinite`; debug builds assert).

div and sqrt need a lower bound on magnitudes, which formats `A(p, exp, b)` cannot
express: decide between an explicit `|x| ≥ …` hypothesis and extending formats.
