module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Challenge Statement — Poles of Exponential Series with Frequencies `n^{1/d}` (MathOverflow 498254)

In MathOverflow question 498254 (July 2025), Ralph Furman conjectured that if `d ≥ 1` and an
exponential series `f(z) = ∑_{n ≥ 1} a_n exp(i n^{1/d} z)` (`Im z > 0`) admits a meromorphic
continuation to `ℂ` whose poles are simple and contained in finitely many closed half-rays
`ℝ_{≥ 0} · ω` (`ω ≠ 0`) from the origin, then every pole `z` satisfies `Im(z ^ d) = 0`.

We disprove this conjecture at `d = 2` (both via a single-pole counterexample at `z₀ = 1 - i` and
via a sharp-abscissa single-ray strengthening with `‖a_n‖ ≤ 2 / √n`, exact convergence half-plane
`{Im z > 0}`, and simple poles `{0, 1 - i}` on `ℝ_{≥ 0} · (1 - i)`), and establish the contrasting
positive theorem for `d = 1` for poles of arbitrary order.
-/

namespace Mathoverflow498254

open Complex

/-- The term indexed by the positive integer `n + 1`. -/
noncomputable def term (d : ℕ) (a : ℕ → ℂ) (z : ℂ) (n : ℕ) : ℂ :=
  let frequency := Real.rpow ((n : ℝ) + 1) (1 / (d : ℝ))
  a (n + 1) * Complex.exp (Complex.I * (frequency : ℂ) * z)

/-- Disproof of Furman's conjecture (MathOverflow 498254) on the poles of meromorphically continued
exponential series `∑_{n ≥ 1} a_n exp(i n^{1/d} z)`. -/
theorem mathoverflow_498254 :
    ¬ (∀ (d : ℕ) (a : ℕ → ℂ) (f : ℂ → ℂ),
      0 < d →
      (∀ z : ℂ, 0 < z.im → HasSum (term d a z) (f z)) →
      Meromorphic f →
      (∀ z : ℂ, meromorphicOrderAt f z < 0 →
        meromorphicOrderAt f z = ((-1 : ℤ) : WithTop ℤ)) →
      (∃ rays : Finset ℂ, ∀ z : ℂ, meromorphicOrderAt f z < 0 →
        ∃ ω ∈ rays, ω ≠ 0 ∧ ∃ t : ℝ, 0 ≤ t ∧ z = (t : ℂ) * ω) →
      ∀ z : ℂ, meromorphicOrderAt f z < 0 → (z ^ d).im = 0) := by
  sorry

/-- Strengthened `d = 2` single-ray counterexample with `‖a_n‖ ≤ 2 / √n`, exact convergence
half-plane `{z ∈ ℂ | 0 < z.im}`, and simple poles `{0, 1 - i} ⊆ ℝ_{≥ 0} · (1 - i)`. -/
theorem mathoverflow_498254_sharp :
    ∃ (a : ℕ → ℂ) (f : ℂ → ℂ),
      (∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ 2 / Real.sqrt (n : ℝ)) ∧
      (∀ z : ℂ, 0 < z.im → HasSum (term 2 a z) (f z)) ∧
      (∀ z : ℂ, z.im < 0 → ¬ Summable (term 2 a z)) ∧
      Meromorphic f ∧
      (∀ z : ℂ, meromorphicOrderAt f z < 0 →
        meromorphicOrderAt f z = ((-1 : ℤ) : WithTop ℤ)) ∧
      (∀ z : ℂ, meromorphicOrderAt f z < 0 ↔ z = 0 ∨ z = 1 - I) ∧
      (∀ z : ℂ, meromorphicOrderAt f z < 0 →
        ∃ ω ∈ ({1 - I} : Finset ℂ), ω ≠ 0 ∧ ∃ t : ℝ, 0 ≤ t ∧ z = (t : ℂ) * ω) ∧
      meromorphicOrderAt f (1 - I) < 0 ∧ ((1 - I : ℂ) ^ 2).im ≠ 0 := by
  sorry

/-- Positive `d = 1` half of the dichotomy, valid for poles of arbitrary order. -/
theorem mathoverflow_498254_d_eq_one (a : ℕ → ℂ) (f : ℂ → ℂ)
    (hsum : ∀ z : ℂ, 0 < z.im → HasSum (term 1 a z) (f z))
    (hf : Meromorphic f)
    (hrays : ∃ rays : Finset ℂ, ∀ z : ℂ, meromorphicOrderAt f z < 0 →
      ∃ ω ∈ rays, ω ≠ 0 ∧ ∃ t : ℝ, 0 ≤ t ∧ z = (t : ℂ) * ω) :
    ∀ z : ℂ, meromorphicOrderAt f z < 0 → (z ^ 1).im = 0 := by
  sorry

end Mathoverflow498254
