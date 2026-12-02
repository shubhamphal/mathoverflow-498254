module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.SummableUniformlyOn
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Resolution of MathOverflow 498254: Poles of Exponential Series with Frequencies `n^{1/d}`

We disprove the conjecture that if `d > 0` and an exponential series
`f(z) = ∑_{n ≥ 1} a_n exp(i n^{1/d} z)` (`Im z > 0`) admits a meromorphic continuation to `ℂ`
whose poles are all simple and lie on finitely many rays from the origin, then every pole `z`
satisfies `Im(z^d) = 0`.

For `d = 2`, we prove that `F(s) = ∑_{n ≥ 1} exp(-s √n) / √n` (`Re s > 0`) extends to
`2 / s + E(s)` with `E : ℂ → ℂ` entire on all of `ℂ`, via:
1. the Gaussian Laplace identity `exp(-a s) / a = (2 / √π) ∫₀^∞ exp(-a² t² - s² / (4 t²)) dt`,
2. summing the geometric series over `n ≥ 1` and splitting at `t = 1`,
3. expanding `x / (exp x - 1) - 1 = ∑_{k ≥ 1} b_k x^k` on `(0, 1]` (inside radius `4 < 2π`), and
4. analytically continuing `J_k(s) = ∫₁^∞ exp(-s² u² / 4) u^{-(2k+2)} du` to `ℂ` via the
   integration-by-parts recurrence `J_{k+1}(s) = (exp(-s² / 4) - (s² / 2) J_k(s)) / (2k + 3)`.

Setting `z₀ = 1 - i`, `a_n = exp(-(1 + i) √n) / √n`, and `f(z) = 2 / s(z) + E(s(z))` with
`s(z) = (1 + i) - i z = -i (z - z₀)` yields a meromorphic function on `ℂ` agreeing with the
convergent series on `Im z > 0` whose unique pole is the simple pole `z₀ = 1 - i` (all poles on
the single ray `{1 - i}`), whereas `((1 - i)²).im = -2 ≠ 0`.
-/

@[expose] public section

namespace Mathoverflow498254

open Filter MeasureTheory Set Complex
open scoped Topology Real NNReal

/-- The term indexed by the positive integer n + 1. -/
noncomputable def term (d : ℕ) (a : ℕ → ℂ) (z : ℂ) (n : ℕ) : ℂ :=
  let frequency := Real.rpow ((n : ℝ) + 1) (1 / (d : ℝ))
  a (n + 1) * Complex.exp (Complex.I * (frequency : ℂ) * z)

section EntireContinuation

/-! ### Step 1: Power series of `x / (exp x - 1) - 1` on `(0, 1]` -/

private noncomputable def bernGen (z : ℂ) : ℂ :=
  if z = 0 then 1 else z / (Complex.exp z - 1)

private lemma exp_ne_one_of_norm_lt_four {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 4) :
    Complex.exp z ≠ 1 := by
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨n, rfl⟩ := h
  have hn : n ≠ 0 := by
    rintro rfl
    exact hz0 (by simp)
  have hnorm : ‖(n : ℂ) * (2 * ↑Real.pi * I)‖ = |(n : ℝ)| * (2 * Real.pi) := by
    simp [abs_of_pos Real.pi_pos]
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
    exact_mod_cast this
  nlinarith [hnorm ▸ hz, Real.two_le_pi]

private lemma differentiableOn_bernGen : DifferentiableOn ℂ bernGen (Metric.ball 0 4) := by
  have hdiff_punct : DifferentiableOn ℂ bernGen (Metric.ball 0 4 \ {0}) := by
    have hfun : DifferentiableOn ℂ (fun z : ℂ => z / (Complex.exp z - 1))
        (Metric.ball 0 4 \ {0}) := by
      intro z ⟨hz, hz0⟩
      refine (differentiableAt_id.div
        (Complex.differentiableAt_exp.sub (differentiableAt_const 1)) ?_).differentiableWithinAt
      exact sub_ne_zero.mpr (exp_ne_one_of_norm_lt_four (by simpa using hz0) (by simpa using hz))
    refine hfun.congr fun z ⟨_, hz0⟩ => ?_
    simp [bernGen, show z ≠ 0 by simpa using hz0]
  have hcont0 : ContinuousAt bernGen 0 := by
    have hderiv : HasDerivAt Complex.exp 1 0 := by simpa using Complex.hasDerivAt_exp 0
    have hslope : Tendsto (fun z : ℂ => z⁻¹ * (Complex.exp z - 1)) (𝓝[≠] 0) (𝓝 1) := by
      simpa [slope_def_field] using hderiv.tendsto_slope_zero
    have hinv : Tendsto (fun z : ℂ => (z⁻¹ * (Complex.exp z - 1))⁻¹) (𝓝[≠] 0) (𝓝 1) := by
      simpa using hslope.inv₀ (one_ne_zero : (1 : ℂ) ≠ 0)
    have hEq : (fun z : ℂ => (z⁻¹ * (Complex.exp z - 1))⁻¹) =ᶠ[𝓝[≠] 0] bernGen :=
      eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun z (hz : z ≠ 0) => by
        simp [bernGen, hz, div_eq_mul_inv, mul_comm])
    have hpunct : Tendsto bernGen (𝓝[≠] 0) (𝓝 (bernGen 0)) := by
      simpa [bernGen] using hinv.congr' hEq
    exact continuousWithinAt_compl_self.mp hpunct
  exact (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (Metric.ball_mem_nhds 0 (by norm_num))).mp ⟨hdiff_punct, hcont0⟩

private lemma exists_bern_series :
    ∃ b : ℕ → ℝ, Summable (fun k : ℕ => |b k|) ∧
      ∀ x : ℝ, x ∈ Ioc (0 : ℝ) 1 →
        HasSum (fun k : ℕ => b k * x ^ (k + 1)) (x / (Real.exp x - 1) - 1) := by
  have hclosed : DifferentiableOn ℂ bernGen (Metric.closedBall 0 (3 : ℝ≥0)) :=
    differentiableOn_bernGen.mono (Metric.closedBall_subset_ball (by norm_num))
  have hcauchy := hclosed.hasFPowerSeriesOnBall (show (0 : ℝ≥0) < 3 by norm_num)
  let c : ℕ → ℂ := fun n => (cauchyPowerSeries bernGen 0 3).coeff n
  have hsum_z : ∀ z : ℂ, ‖z‖ < 3 → HasSum (fun n : ℕ => z ^ n * c n) (bernGen z) := by
    intro z hz
    have hmem : z ∈ Metric.eball (0 : ℂ) (3 : ℝ≥0) := by
      rw [Metric.mem_eball, edist_zero_right]
      exact lt_of_lt_of_eq (enorm_lt_coe.mpr (show ‖z‖₊ < (3 : ℝ≥0) by exact_mod_cast hz)) rfl
    have hs := hcauchy.hasSum hmem
    simpa [zero_add, c, smul_eq_mul] using hs
  have hc0 : c 0 = 1 := by
    have h0 := hsum_z 0 (by norm_num)
    have hsingle : HasSum (fun n : ℕ => (0 : ℂ) ^ n * c n) ((0 : ℂ) ^ 0 * c 0) :=
      hasSum_single 0 fun n hn => by rw [zero_pow hn, zero_mul]
    rw [pow_zero, one_mul] at hsingle
    have hEq := hsingle.unique h0
    simpa [bernGen] using hEq
  have hnorm_sum : Summable (fun k : ℕ => |(c (k + 1)).re|) := by
    have hterm : ∀ n : ℕ, ‖(cauchyPowerSeries bernGen 0 3 n fun _ => (2 : ℂ))‖ =
        (2 : ℝ) ^ n * ‖c n‖ := by
      intro n
      have : (cauchyPowerSeries bernGen 0 3 n fun _ => (2 : ℂ)) = (2 : ℂ) ^ n * c n := by
        rw [(cauchyPowerSeries bernGen 0 3).apply_eq_pow_smul_coeff, smul_eq_mul]
      rw [this, norm_mul, norm_pow, Complex.norm_ofNat]
    have hrad : (2 : ℂ) ∈ Metric.eball 0 (cauchyPowerSeries bernGen 0 3).radius := by
      rw [Metric.mem_eball, edist_zero_right]
      have hlt : ‖(2 : ℂ)‖ₑ < ((3 : ℝ≥0) : ENNReal) :=
        enorm_lt_coe.mpr (show ‖(2 : ℂ)‖₊ < (3 : ℝ≥0) by
          rw [← NNReal.coe_lt_coe]; simp; norm_num)
      exact lt_of_lt_of_le hlt hcauchy.r_le
    have hs_norm : Summable (fun n : ℕ => ‖cauchyPowerSeries bernGen 0 3 n fun _ => (2 : ℂ)‖) :=
      (cauchyPowerSeries bernGen 0 3).summable_norm_apply hrad
    have hs_shift : Summable (fun k : ℕ =>
        ‖cauchyPowerSeries bernGen 0 3 (k + 1) fun _ => (2 : ℂ)‖) :=
      (summable_nat_add_iff 1).mpr hs_norm
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_) hs_shift
    rw [hterm (k + 1)]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
    have h2' : |(c (k + 1)).re| ≤ ‖c (k + 1)‖ := Complex.abs_re_le_norm _
    nlinarith [norm_nonneg (c (k + 1))]
  refine ⟨fun k => (c (k + 1)).re, hnorm_sum, fun x ⟨hx0, hx1⟩ => ?_⟩
  have hxn : ‖(x : ℂ)‖ < 3 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
    linarith
  have hs := (hasSum_nat_add_iff' 1).mpr (hsum_z (x : ℂ) hxn)
  simp only [Finset.sum_range_one, pow_zero, one_mul, hc0] at hs
  have hre : HasSum (fun k : ℕ => (((x : ℂ) ^ (k + 1) * c (k + 1)).re))
      ((bernGen (x : ℂ) - 1).re) := Complex.reCLM.hasSum hs
  have hbern_x : (bernGen (x : ℂ) - 1).re = x / (Real.exp x - 1) - 1 := by
    have hxne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
    have hcast : bernGen (x : ℂ) = ((x / (Real.exp x - 1) : ℝ) : ℂ) := by
      simp [bernGen, hxne, Complex.ofReal_exp]
    rw [hcast, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_re]
  rw [← hbern_x]
  convert hre using 1
  ext k
  rw [← Complex.ofReal_pow, Complex.re_ofReal_mul, mul_comm]

/-! ### Step 2: Parametric entire integrals and the recurrence `J_k(s)` -/

private lemma differentiable_intervalIntegral_exp_mul {g : ℝ → ℂ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (uIoc (0 : ℝ) 1)))
    (M : ℝ) (_hM : 0 ≤ M) (hg_bound : ∀ t ∈ Icc (0 : ℝ) 1, ‖g t‖ ≤ M) :
    Differentiable ℂ (fun s : ℂ =>
      ∫ t in (0 : ℝ)..1, Complex.exp (-(s ^ 2) * (t : ℂ) ^ 2 / 4) * g t) := by
  intro s₀
  let F : ℂ → ℝ → ℂ := fun s t => Complex.exp (-(s ^ 2) * (t : ℂ) ^ 2 / 4) * g t
  let F' : ℂ → ℝ → ℂ := fun s t =>
    (-(s * (t : ℂ) ^ 2 / 2) * Complex.exp (-(s ^ 2) * (t : ℂ) ^ 2 / 4)) * g t
  let R : ℝ := ‖s₀‖ + 1
  let B : ℝ := (R / 2) * Real.exp (R ^ 2 / 4) * M
  have hR_pos : 0 < R := by positivity
  have hderiv : ∀ s : ℂ, ∀ t : ℝ, HasDerivAt (fun w => F w t) (F' s t) s := by
    intro s t
    have h1 : HasDerivAt (fun w : ℂ => -(w ^ 2) * (t : ℂ) ^ 2 / 4)
        (-(s * (t : ℂ) ^ 2 / 2)) s := by
      have hp : HasDerivAt (fun w : ℂ => w ^ 2) (2 * s) s := by
        simpa using hasDerivAt_pow 2 s
      refine ((hp.neg.mul_const ((t : ℂ) ^ 2)).div_const (4 : ℂ)).congr_deriv ?_
      ring
    exact (h1.cexp.mul_const (g t)).congr_deriv (by dsimp [F']; ring)
  have hexp_bound : ∀ s ∈ Metric.ball s₀ 1, ∀ t ∈ uIoc (0 : ℝ) 1,
      ‖Complex.exp (-(s ^ 2) * (t : ℂ) ^ 2 / 4)‖ ≤ Real.exp (R ^ 2 / 4) := by
    intro s hs t ht
    have hsR : ‖s‖ ≤ R := by
      have : ‖s - s₀‖ < 1 := by simpa [dist_eq_norm] using hs
      have htri : ‖s‖ ≤ ‖s₀‖ + ‖s - s₀‖ := by simpa using norm_add_le s₀ (s - s₀)
      linarith
    have ht1 : |t| ≤ 1 := by
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      rw [abs_of_pos ht.1]; exact ht.2
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    refine (Complex.re_le_norm _).trans ?_
    have hnorm : ‖-(s ^ 2) * (t : ℂ) ^ 2 / 4‖ = ‖s‖ ^ 2 * |t| ^ 2 / 4 := by
      simp [norm_pow]
    rw [hnorm]
    have ht2 : |t| ^ 2 ≤ 1 := by nlinarith [abs_nonneg t]
    have hs2 : ‖s‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg s]
    nlinarith
  have hhas : HasDerivAt (fun s => ∫ t in (0 : ℝ)..1, F s t) (∫ t in (0 : ℝ)..1, F' s₀ t) s₀ := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds s₀ zero_lt_one) ?_ ?_ ?_ ?_
      (intervalIntegrable_const (c := B)) ?_).2
    · refine Eventually.of_forall fun s => ?_
      exact (Continuous.aestronglyMeasurable (by continuity)).mul hg_meas
    · rw [intervalIntegrable_iff]
      refine (integrableOn_const (C := Real.exp (R ^ 2 / 4) * M)
        (hs := by rw [uIoc_of_le zero_le_one]; exact measure_Ioc_lt_top.ne)).mono'
        ((Continuous.aestronglyMeasurable (by continuity)).mul hg_meas) ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      have ht_icc : t ∈ Icc (0 : ℝ) 1 := by
        rw [uIoc_of_le zero_le_one] at ht
        exact ⟨ht.1.le, ht.2⟩
      dsimp only [F]
      rw [norm_mul]
      exact mul_le_mul (hexp_bound s₀ (Metric.mem_ball_self zero_lt_one) t ht)
        (hg_bound t ht_icc) (norm_nonneg _) (by positivity)
    · exact (Continuous.aestronglyMeasurable (by continuity)).mul hg_meas
    · refine ae_of_all _ fun t ht s hs => ?_
      have ht_icc : t ∈ Icc (0 : ℝ) 1 := by
        rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        exact ⟨ht.1.le, ht.2⟩
      have hsR : ‖s‖ ≤ R := by
        have : ‖s - s₀‖ < 1 := by simpa [dist_eq_norm] using hs
        have htri : ‖s‖ ≤ ‖s₀‖ + ‖s - s₀‖ := by simpa using norm_add_le s₀ (s - s₀)
        linarith
      have ht2 : ‖(t : ℂ) ^ 2‖ ≤ 1 := by
        simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs]
        have : |t| ≤ 1 := by rw [abs_of_nonneg ht_icc.1]; exact ht_icc.2
        nlinarith [abs_nonneg t]
      have hfac : ‖-(s * (t : ℂ) ^ 2 / 2)‖ ≤ R / 2 := by
        rw [norm_neg, norm_div, norm_mul, Complex.norm_ofNat]
        have : ‖s‖ * ‖(t : ℂ) ^ 2‖ ≤ R * 1 :=
          mul_le_mul hsR ht2 (norm_nonneg _) hR_pos.le
        linarith
      dsimp only [F', B]
      rw [norm_mul, norm_mul]
      exact mul_le_mul
        (mul_le_mul hfac (hexp_bound s hs t ht) (norm_nonneg _) (by positivity))
        (hg_bound t ht_icc) (norm_nonneg _) (by positivity)
    · exact ae_of_all _ fun t _ s _ => hderiv s t
  exact hhas.differentiableAt

/-- Analytic continuation of `∫₁^∞ exp(-s² u² / 4) u^{-(2k+2)} du` to all `s ∈ ℂ`. -/
private noncomputable def tailJ : ℕ → ℂ → ℂ
  | 0 => fun s =>
      Complex.exp (-(s ^ 2) / 4) - ((Real.sqrt Real.pi / 2 : ℝ) : ℂ) * s +
        (s ^ 2 / 2) * ∫ t in (0 : ℝ)..1, Complex.exp (-(s ^ 2) * (t : ℂ) ^ 2 / 4)
  | k + 1 => fun s =>
      (Complex.exp (-(s ^ 2) / 4) - (s ^ 2 / 2) * tailJ k s) / (2 * (k : ℂ) + 3)

private lemma differentiable_tailJ (k : ℕ) : Differentiable ℂ (tailJ k) := by
  induction k with
  | zero =>
    change Differentiable ℂ (fun s : ℂ =>
      Complex.exp (-(s ^ 2) / 4) - ((Real.sqrt Real.pi / 2 : ℝ) : ℂ) * s +
        (s ^ 2 / 2) * ∫ t in (0 : ℝ)..1, Complex.exp (-(s ^ 2) * (t : ℂ) ^ 2 / 4))
    have hint : Differentiable ℂ (fun s : ℂ =>
        ∫ t in (0 : ℝ)..1, Complex.exp (-(s ^ 2) * (t : ℂ) ^ 2 / 4)) := by
      simpa using differentiable_intervalIntegral_exp_mul (g := fun _ => (1 : ℂ))
        aestronglyMeasurable_const 1 zero_le_one (fun _ _ => by simp)
    have hexp : Differentiable ℂ (fun s : ℂ => Complex.exp (-(s ^ 2) / 4)) :=
      (((differentiable_pow 2).neg).div_const 4).cexp
    exact (hexp.sub (differentiable_id.const_mul _)).add
      (((differentiable_pow 2).div_const 2).mul hint)
  | succ k ih =>
    change Differentiable ℂ (fun s : ℂ =>
      (Complex.exp (-(s ^ 2) / 4) - (s ^ 2 / 2) * tailJ k s) / (2 * (k : ℂ) + 3))
    have hexp : Differentiable ℂ (fun s : ℂ => Complex.exp (-(s ^ 2) / 4)) :=
      (((differentiable_pow 2).neg).div_const 4).cexp
    exact (hexp.sub (((differentiable_pow 2).div_const 2).mul ih)).div_const _

private lemma norm_tailJ_uniform_bound (R : ℝ) (hR : 0 ≤ R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, ∀ s : ℂ, ‖s‖ ≤ R → ‖tailJ k s‖ ≤ M := by
  let E₀ : ℝ := Real.exp (R ^ 2 / 4)
  have hE₀ : 0 < E₀ := Real.exp_pos _
  have hexp_le : ∀ s : ℂ, ‖s‖ ≤ R → ‖Complex.exp (-(s ^ 2) / 4)‖ ≤ E₀ := by
    intro s hs
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
    have : ‖-(s ^ 2) / 4‖ = ‖s‖ ^ 2 / 4 := by simp [norm_pow]
    rw [this]
    have : ‖s‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg s]
    linarith
  have hrec : ∀ k : ℕ, ∀ s : ℂ, ‖s‖ ≤ R →
      ‖tailJ (k + 1) s‖ ≤ (E₀ + (R ^ 2 / 2) * ‖tailJ k s‖) / (2 * (k : ℝ) + 3) := by
    intro k s hs
    change ‖(Complex.exp (-(s ^ 2) / 4) - (s ^ 2 / 2) * tailJ k s) / (2 * (k : ℂ) + 3)‖ ≤ _
    have hden_pos : (0 : ℝ) < 2 * (k : ℝ) + 3 := by positivity
    have hden : ‖(2 * (k : ℂ) + 3)‖ = 2 * (k : ℝ) + 3 := by
      have : (2 * (k : ℂ) + 3) = ((2 * (k : ℝ) + 3 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hden_pos]
    rw [norm_div, hden]
    refine div_le_div_of_nonneg_right ?_ hden_pos.le
    refine (norm_sub_le _ _).trans ?_
    have hs2 : ‖s ^ 2 / 2‖ ≤ R ^ 2 / 2 := by
      simp only [norm_div, norm_pow, Complex.norm_ofNat]
      have : ‖s‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg s]
      linarith
    have hmul : ‖(s ^ 2 / 2) * tailJ k s‖ ≤ (R ^ 2 / 2) * ‖tailJ k s‖ := by
      rw [norm_mul]
      exact mul_le_mul hs2 le_rfl (norm_nonneg _) (by positivity)
    linarith [hexp_le s hs]
  -- Bound each `k` individually first, then stabilize for `2k + 3 ≥ R²`.
  have hfin : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, ‖s‖ ≤ R → ‖tailJ k s‖ ≤ C := by
    intro k
    have hcomp : IsCompact (Metric.closedBall (0 : ℂ) R) := isCompact_closedBall 0 R
    have hne : (Metric.closedBall (0 : ℂ) R).Nonempty := ⟨0, by simp [hR]⟩
    obtain ⟨w, _, hw⟩ := hcomp.exists_isMaxOn hne
      (continuous_norm.comp (differentiable_tailJ k).continuous).continuousOn
    refine ⟨‖tailJ k w‖, norm_nonneg _, fun s hs => hw (by simpa using hs)⟩
  choose C hC0 hC using hfin
  obtain ⟨K, hK⟩ := exists_nat_gt (R ^ 2 / 2)
  let M : ℝ := max (2 * E₀)
    (Finset.sup' (Finset.range (K + 1)) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero K)) C)
  have hM0 : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  refine ⟨M, hM0, fun k => ?_⟩
  induction k with
  | zero =>
    intro s hs
    refine (hC 0 s hs).trans (le_trans ?_ (le_max_right _ _))
    exact Finset.le_sup' C (Finset.mem_range.mpr (Nat.zero_lt_succ K))
  | succ k ih =>
    intro s hs
    by_cases hk : k + 1 < K + 1
    · exact (hC (k + 1) s hs).trans
        (le_trans (Finset.le_sup' C (Finset.mem_range.mpr hk)) (le_max_right _ _))
    · have hkK : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show K ≤ k by omega)
      have hR2 : R ^ 2 / 2 ≤ (k : ℝ) := le_trans hK.le hkK
      have hstep := hrec k s hs
      have hih := ih s hs
      have hME : 2 * E₀ ≤ M := le_max_left _ _
      have hden_pos : (0 : ℝ) < 2 * (k : ℝ) + 3 := by positivity
      have hnum : E₀ + (R ^ 2 / 2) * ‖tailJ k s‖ ≤ M * (2 * (k : ℝ) + 3) := by
        have h1 : (R ^ 2 / 2) * ‖tailJ k s‖ ≤ (k : ℝ) * M :=
          mul_le_mul hR2 hih (norm_nonneg _) (by positivity)
        nlinarith
      exact hstep.trans ((div_le_iff₀ hden_pos).mpr hnum)

private lemma tailJ_eq_real_integral (k : ℕ) {s : ℝ} (hs : 0 < s) :
    tailJ k (s : ℂ) =
      ((∫ u in Ioi (1 : ℝ),
        Real.exp (-(s ^ 2) * u ^ 2 / 4) * u ^ (-(2 * (k : ℤ) + 2)) : ℝ) : ℂ) := by
  have ha : 0 < s ^ 2 / 4 := by positivity
  have hgauss_int : ∀ m : ℤ, m ≤ 0 →
      IntegrableOn (fun u : ℝ => Real.exp (-(s ^ 2 / 4) * u ^ 2) * u ^ m) (Ioi 1) := by
    intro m hm
    have hdom : IntegrableOn (fun u : ℝ => Real.exp (-(s ^ 2 / 4) * u)) (Ioi 1) :=
      (integrableOn_exp_mul_Ioi (show -(s ^ 2 / 4) < 0 by linarith) 1)
    refine hdom.mono' ?_ ?_
    · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi)
      refine (Continuous.continuousOn (by continuity)).mul fun u (hu : 1 < u) => ?_
      exact (hasDerivAt_zpow m u (.inl (by linarith))).continuousAt.continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
      have hum : u ^ m ≤ 1 := zpow_le_one_of_nonpos₀ hu.le hm
      have hum0 : 0 ≤ u ^ m := zpow_nonneg (by linarith) m
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) hum0)]
      have hu2 : u ≤ u ^ 2 := by nlinarith
      have hexp : Real.exp (-(s ^ 2 / 4) * u ^ 2) ≤ Real.exp (-(s ^ 2 / 4) * u) :=
        Real.exp_le_exp.mpr (by nlinarith)
      nlinarith [Real.exp_nonneg (-(s ^ 2 / 4) * u)]
  have hibp : ∀ r : ℕ,
      ∫ u in Ioi (1 : ℝ), Real.exp (-(s ^ 2) * u ^ 2 / 4) * u ^ (-(2 * (r : ℤ) + 2)) =
        (Real.exp (-(s ^ 2) / 4) - (s ^ 2 / 2) *
          ∫ u in Ioi (1 : ℝ), Real.exp (-(s ^ 2) * u ^ 2 / 4) * u ^ (-(2 * (r : ℤ)))) /
          (2 * (r : ℝ) + 1) := by
    intro r
    let m : ℕ := 2 * r + 1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    let g : ℝ → ℝ := fun u => -(Real.exp (-(s ^ 2 / 4) * u ^ 2) * u ^ (-(m : ℤ))) / (m : ℝ)
    let g' : ℝ → ℝ := fun u =>
      Real.exp (-(s ^ 2 / 4) * u ^ 2) * u ^ (-(2 * (r : ℤ) + 2)) +
        ((s ^ 2 / 2) / (m : ℝ)) * (Real.exp (-(s ^ 2 / 4) * u ^ 2) * u ^ (-(2 * (r : ℤ))))
    have hgd : ∀ u ∈ Ici (1 : ℝ), HasDerivAt g (g' u) u := by
      intro u (hu : 1 ≤ u)
      have hune : u ≠ 0 := by linarith
      have hd1 : HasDerivAt (fun x : ℝ => Real.exp (-(s ^ 2 / 4) * x ^ 2))
          (Real.exp (-(s ^ 2 / 4) * u ^ 2) * (-(s ^ 2 / 2) * u)) u := by
        have hp : HasDerivAt (fun x : ℝ => -(s ^ 2 / 4) * x ^ 2) (-(s ^ 2 / 2) * u) u :=
          ((hasDerivAt_pow 2 u).const_mul (-(s ^ 2 / 4))).congr_deriv (by push_cast; ring)
        simpa [mul_comm] using hp.exp
      have hd2 := hasDerivAt_zpow (-(m : ℤ)) u (.inl hune)
      have hprod := ((hd1.mul hd2).neg).div_const (m : ℝ)
      refine hprod.congr_deriv ?_
      have hz1 : -(m : ℤ) - 1 = -(2 * (r : ℤ) + 2) := by omega
      have hz2 : u * u ^ (-(m : ℤ)) = u ^ (-(2 * (r : ℤ))) := by
        have : (1 : ℤ) + (-(m : ℤ)) = -(2 * (r : ℤ)) := by omega
        rw [← this, zpow_add₀ hune, zpow_one]
      have hm_cast : (((-(m : ℤ) : ℤ) : ℝ)) = -(m : ℝ) := by push_cast; ring
      dsimp only [g']
      rw [hz1, hm_cast]
      have hrew : Real.exp (-(s ^ 2 / 4) * u ^ 2) * (-(s ^ 2 / 2) * u) * u ^ (-(m : ℤ)) =
          -(s ^ 2 / 2) * Real.exp (-(s ^ 2 / 4) * u ^ 2) * (u * u ^ (-(m : ℤ))) := by ring
      rw [hrew, hz2]
      field_simp [hm_pos.ne']
      ring
    have hg_top : Tendsto g atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun u => Real.exp (-(s ^ 2 / 4) * u) / (m : ℝ))
        (eventually_gt_atTop (1 : ℝ) |>.mono fun u hu => ?_) ?_
      · have hum : u ^ (-(m : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ hu.le (by omega)
        have hum0 : 0 ≤ u ^ (-(m : ℤ)) := zpow_nonneg (by linarith) _
        have hnorm : ‖g u‖ = Real.exp (-(s ^ 2 / 4) * u ^ 2) * u ^ (-(m : ℤ)) / (m : ℝ) := by
          dsimp only [g]
          rw [Real.norm_eq_abs, abs_div, abs_neg,
            abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) hum0), abs_of_pos hm_pos]
        rw [hnorm]
        refine div_le_div_of_nonneg_right ?_ hm_pos.le
        have hu2 : u ≤ u ^ 2 := by nlinarith
        have hexp : Real.exp (-(s ^ 2 / 4) * u ^ 2) ≤ Real.exp (-(s ^ 2 / 4) * u) :=
          Real.exp_le_exp.mpr (by nlinarith)
        nlinarith [Real.exp_nonneg (-(s ^ 2 / 4) * u)]
      · simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (Tendsto.const_mul_atTop ha tendsto_id)).div_const (m : ℝ)
    have hi1 := hgauss_int (-(2 * (r : ℤ) + 2)) (by omega)
    have hi2 := hgauss_int (-(2 * (r : ℤ))) (by omega)
    have hg'_int : IntegrableOn g' (Ioi 1) := hi1.add (hi2.const_mul _)
    have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hgd hg'_int hg_top
    have hval' : ∫ u in Ioi (1 : ℝ), g' u = Real.exp (-(s ^ 2) / 4) / (m : ℝ) := by
      have hg1 : g 1 = -Real.exp (-(s ^ 2) / 4) / (m : ℝ) := by
        dsimp only [g]; simp; ring_nf
      rw [hval, hg1]; ring
    have hsplit : ∫ u in Ioi (1 : ℝ), g' u =
        (∫ u in Ioi (1 : ℝ), Real.exp (-(s ^ 2 / 4) * u ^ 2) * u ^ (-(2 * (r : ℤ) + 2))) +
          ((s ^ 2 / 2) / (m : ℝ)) *
            (∫ u in Ioi (1 : ℝ), Real.exp (-(s ^ 2 / 4) * u ^ 2) * u ^ (-(2 * (r : ℤ)))) := by
      rw [integral_add hi1 (hi2.const_mul _), integral_const_mul]
    have heq_exp : ∀ u : ℝ, -(s ^ 2) * u ^ 2 / 4 = -(s ^ 2 / 4) * u ^ 2 := fun _ => by ring
    simp_rw [heq_exp]
    have hm_eq : (m : ℝ) = 2 * (r : ℝ) + 1 := by simp [m]
    rw [hsplit, hm_eq] at hval'
    have hden_ne : (2 * (r : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hden_ne] at hval' ⊢
    linarith
  induction k with
  | zero =>
    have h0 := hibp 0
    simp only [CharP.cast_eq_zero, mul_zero, zero_add, neg_zero, zpow_zero, mul_one,
      div_one] at h0
    have hhalf : ∫ u in Ioi (0 : ℝ), Real.exp (-(s ^ 2) * u ^ 2 / 4) =
        Real.sqrt Real.pi / s := by
      have hg := integral_gaussian_Ioi (s ^ 2 / 4)
      have heq : (fun u : ℝ => Real.exp (-(s ^ 2) * u ^ 2 / 4)) =
          (fun u : ℝ => Real.exp (-(s ^ 2 / 4) * u ^ 2)) := by ext u; ring_nf
      rw [heq, hg, Real.sqrt_div Real.pi_pos.le, Real.sqrt_div (sq_nonneg s),
        Real.sqrt_sq hs.le,
        show Real.sqrt 4 = (2 : ℝ) by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      field_simp [hs.ne']
    have hsplit_ioi :
        (∫ t in (0 : ℝ)..1, Real.exp (-(s ^ 2) * t ^ 2 / 4)) +
          (∫ u in Ioi (1 : ℝ), Real.exp (-(s ^ 2) * u ^ 2 / 4)) =
        ∫ u in Ioi (0 : ℝ), Real.exp (-(s ^ 2) * u ^ 2 / 4) := by
      have hint_all : IntegrableOn (fun u : ℝ => Real.exp (-(s ^ 2) * u ^ 2 / 4)) (Ioi 0) := by
        have heq : (fun u : ℝ => Real.exp (-(s ^ 2) * u ^ 2 / 4)) =
            (fun u : ℝ => Real.exp (-(s ^ 2 / 4) * u ^ 2)) := by ext u; ring_nf
        rw [heq]
        exact (integrable_exp_neg_mul_sq ha).integrableOn
      have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi (1 : ℝ)) :=
        Set.disjoint_left.mpr fun _ hx hy => not_lt.mpr hx.2 (mem_Ioi.mp hy)
      rw [intervalIntegral.integral_of_le zero_le_one,
        ← setIntegral_union hdisj measurableSet_Ioi
          (hint_all.mono_set Ioc_subset_Ioi_self)
          (hint_all.mono_set (Ioi_subset_Ioi zero_le_one)),
        Ioc_union_Ioi_eq_Ioi zero_le_one]
    have htail0 : ∫ u in Ioi (1 : ℝ), Real.exp (-(s ^ 2) * u ^ 2 / 4) =
        Real.sqrt Real.pi / s - ∫ t in (0 : ℝ)..1, Real.exp (-(s ^ 2) * t ^ 2 / 4) := by
      linarith
    have h0' : ∫ u in Ioi (1 : ℝ), Real.exp (-(s ^ 2) * u ^ 2 / 4) * u ^ (-2 : ℤ) =
        Real.exp (-(s ^ 2) / 4) - (Real.sqrt Real.pi / 2) * s +
          (s ^ 2 / 2) * ∫ t in (0 : ℝ)..1, Real.exp (-(s ^ 2) * t ^ 2 / 4) := by
      rw [h0, htail0]
      field_simp [hs.ne']
      ring
    simp only [CharP.cast_eq_zero, mul_zero, zero_add]
    rw [h0']
    change Complex.exp (-((s : ℂ) ^ 2) / 4) - ((Real.sqrt Real.pi / 2 : ℝ) : ℂ) * (s : ℂ) +
        ((s : ℂ) ^ 2 / 2) * ∫ t in (0 : ℝ)..1, Complex.exp (-((s : ℂ) ^ 2) * (t : ℂ) ^ 2 / 4) = _
    have hint_cast :
        (∫ t in (0 : ℝ)..1, Complex.exp (-((s : ℂ) ^ 2) * (t : ℂ) ^ 2 / 4)) =
          ((∫ t in (0 : ℝ)..1, Real.exp (-(s ^ 2) * t ^ 2 / 4) : ℝ) : ℂ) := by
      have : (fun t : ℝ => Complex.exp (-((s : ℂ) ^ 2) * (t : ℂ) ^ 2 / 4)) =
          (fun t : ℝ => ((Real.exp (-(s ^ 2) * t ^ 2 / 4) : ℝ) : ℂ)) := by
        ext t; rw [Complex.ofReal_exp]; push_cast; ring_nf
      rw [this, intervalIntegral.integral_ofReal]
    rw [hint_cast]
    push_cast [Complex.ofReal_exp]
    ring
  | succ k ih =>
    have hk := hibp (k + 1)
    have hz2 : -(2 * ((k + 1 : ℕ) : ℤ)) = -(2 * (k : ℤ) + 2) := by push_cast; ring
    rw [hz2] at hk
    change (Complex.exp (-((s : ℂ) ^ 2) / 4) - ((s : ℂ) ^ 2 / 2) * tailJ k (s : ℂ)) /
        (2 * (k : ℂ) + 3) = _
    rw [hk, ih]
    push_cast [Complex.ofReal_exp]
    ring

/-! ### Step 3: Entire remainder `entireRem` and Laplace identity -/

private noncomputable def kernelLow (v : ℝ) : ℝ :=
  if v ≤ 0 then -1 else 1 / (v ^ 2 * (Real.exp (1 / v ^ 2) - 1)) - 1

private lemma kernelLow_bound : ∀ v ∈ Icc (0 : ℝ) 1, |kernelLow v| ≤ 1 := by
  intro v ⟨hv0, hv1⟩
  by_cases h0 : v = 0
  · simp [kernelLow, h0]
  · have hvp : 0 < v := lt_of_le_of_ne hv0 (Ne.symm h0)
    have hnotle : ¬ v ≤ 0 := not_le.mpr hvp
    simp only [kernelLow, hnotle, ↓reduceIte]
    -- `exp u - 1 ≥ u` for all `u`, so `v² (exp(1/v²) - 1) ≥ 1`.
    have hexp : 1 / v ^ 2 ≤ Real.exp (1 / v ^ 2) - 1 := by
      linarith [Real.add_one_le_exp (1 / v ^ 2)]
    have hden : 1 ≤ v ^ 2 * (Real.exp (1 / v ^ 2) - 1) := by
      have : v ^ 2 * (1 / v ^ 2) ≤ v ^ 2 * (Real.exp (1 / v ^ 2) - 1) :=
        mul_le_mul_of_nonneg_left hexp (sq_nonneg v)
      rwa [mul_one_div_cancel (sq_pos_of_pos hvp).ne'] at this
    have hfrac_pos : 0 < 1 / (v ^ 2 * (Real.exp (1 / v ^ 2) - 1)) := by positivity
    have hfrac_le : 1 / (v ^ 2 * (Real.exp (1 / v ^ 2) - 1)) ≤ 1 :=
      div_le_one_of_le₀ hden (by positivity)
    rw [abs_le]
    constructor <;> linarith

private lemma kernelLow_measurable :
    AEStronglyMeasurable (fun v : ℝ => (kernelLow v : ℂ)) (volume.restrict (uIoc (0 : ℝ) 1)) := by
  have hcont : ContinuousOn (fun v : ℝ => (kernelLow v : ℂ)) (Ioc 0 1) := by
    refine ContinuousOn.congr (f := fun v : ℝ =>
        (((1 / (v ^ 2 * (Real.exp (1 / v ^ 2) - 1)) - 1 : ℝ) : ℂ))) ?_ ?_
    · refine Complex.continuous_ofReal.comp_continuousOn ?_
      intro v ⟨hv0, _⟩
      have hne1 : v ^ 2 ≠ 0 := (sq_pos_of_pos hv0).ne'
      have hne2 : Real.exp (1 / v ^ 2) - 1 ≠ 0 :=
        sub_ne_zero.mpr (ne_of_gt (Real.one_lt_exp_iff.mpr (by positivity)))
      refine ContinuousAt.continuousWithinAt ?_
      refine (continuousAt_const.div ((continuousAt_id.pow 2).mul
        ((Real.continuous_exp.continuousAt.comp
          (continuousAt_const.div (continuousAt_id.pow 2) hne1)).sub continuousAt_const))
        (mul_ne_zero hne1 hne2)).sub continuousAt_const
    · intro v ⟨hv0, _⟩
      simp [kernelLow, not_le.mpr hv0]
  rw [uIoc_of_le zero_le_one]
  exact hcont.aestronglyMeasurable measurableSet_Ioc

private noncomputable def bernCoeff : ℕ → ℝ := exists_bern_series.choose

private lemma bernCoeff_summable : Summable (fun k : ℕ => |bernCoeff k|) :=
  exists_bern_series.choose_spec.1

private lemma bernCoeff_hasSum {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    HasSum (fun k : ℕ => bernCoeff k * x ^ (k + 1)) (x / (Real.exp x - 1) - 1) :=
  exists_bern_series.choose_spec.2 x hx

/-- Entire function `E(s)` such that `∑_{n ≥ 1} exp(-s √n) / √n = 2 / s + E(s)` for `Re s > 0`. -/
private noncomputable def entireRem (s : ℂ) : ℂ :=
  ((2 / Real.sqrt Real.pi : ℝ) : ℂ) *
    ((∫ v in (0 : ℝ)..1, Complex.exp (-(s ^ 2) * (v : ℂ) ^ 2 / 4) * (kernelLow v : ℂ)) +
      ∑' k : ℕ, (bernCoeff k : ℂ) * tailJ k s)

private lemma differentiable_entireRem : Differentiable ℂ entireRem := by
  have h1 : Differentiable ℂ (fun s : ℂ =>
      ∫ v in (0 : ℝ)..1, Complex.exp (-(s ^ 2) * (v : ℂ) ^ 2 / 4) * (kernelLow v : ℂ)) :=
    differentiable_intervalIntegral_exp_mul kernelLow_measurable 1 zero_le_one
      (fun v hv => by simpa using kernelLow_bound v hv)
  have h2 : Differentiable ℂ (fun s : ℂ => ∑' k : ℕ, (bernCoeff k : ℂ) * tailJ k s) := by
    intro s₀
    let R : ℝ := ‖s₀‖ + 1
    obtain ⟨M, _, hM⟩ := norm_tailJ_uniform_bound R (by positivity)
    have hunif : TendstoUniformlyOn
        (fun (t : Finset ℕ) (s : ℂ) => ∑ k ∈ t, (bernCoeff k : ℂ) * tailJ k s)
        (fun s : ℂ => ∑' k : ℕ, (bernCoeff k : ℂ) * tailJ k s) atTop (Metric.ball s₀ 1) :=
      tendstoUniformlyOn_tsum (bernCoeff_summable.mul_right M) fun k s hs => by
        have hsR : ‖s‖ ≤ R := by
          have : ‖s - s₀‖ < 1 := by simpa [dist_eq_norm] using hs
          have htri : ‖s‖ ≤ ‖s₀‖ + ‖s - s₀‖ := by simpa using norm_add_le s₀ (s - s₀)
          linarith
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hM k s hsR) (abs_nonneg _)
    exact (hunif.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun t s _ =>
        DifferentiableWithinAt.fun_sum fun k _ =>
          ((differentiable_tailJ k s).const_mul _).differentiableWithinAt)
      Metric.isOpen_ball).differentiableAt (Metric.ball_mem_nhds s₀ zero_lt_one)
  exact (h1.add h2).const_mul _

/-- Classical Gaussian Laplace integral `(2 / √π) ∫₀^∞ exp(-a² t² - b² / t²) dt = exp(-2 a b) / a`
for `a, b > 0`. -/
private lemma gaussian_laplace_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (2 / Real.sqrt Real.pi) *
      (∫ t in Ioi (0 : ℝ), Real.exp (-(a ^ 2 * t ^ 2 + b ^ 2 / t ^ 2))) =
    Real.exp (-(2 * a * b)) / a := by
  let h : ℝ → ℝ := fun t => Real.exp (-((a * t - b / t) ^ 2))
  have hrew : ∀ t ∈ Ioi (0 : ℝ),
      Real.exp (-(a ^ 2 * t ^ 2 + b ^ 2 / t ^ 2)) = Real.exp (-(2 * a * b)) * h t := by
    intro t (ht : 0 < t)
    dsimp only [h]
    rw [← Real.exp_add]
    congr 1
    field_simp [ht.ne']
    ring
  have hh_int : IntegrableOn h (Ioi 0) := by
    have hdom : IntegrableOn (fun t : ℝ => Real.exp (-(a ^ 2) * t ^ 2)) (Ioi 0) :=
      (integrable_exp_neg_mul_sq (sq_pos_of_pos ha)).integrableOn
    refine (hdom.const_mul (Real.exp (2 * a * b))).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro t (ht : 0 < t)
      have hne : t ≠ 0 := ht.ne'
      exact ContinuousAt.continuousWithinAt (by fun_prop)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      dsimp only [h]
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hbt : 0 ≤ b ^ 2 / t ^ 2 := by positivity
      have heq : 2 * a * b + -(a ^ 2) * t ^ 2 - -((a * t - b / t) ^ 2) = b ^ 2 / t ^ 2 := by
        field_simp [ht.ne']; ring
      linarith
  -- Change of variable `t ↦ (b / a) / t` shows `∫ h(t) (b / t²) dt = ∫ h(t) a dt`.
  have hbh_cont : ∀ t : ℝ, 0 < t → ContinuousAt (fun x : ℝ => (b / x ^ 2) * h x) t := fun t ht =>
    (continuousAt_const.div (continuousAt_id.pow 2) (sq_pos_of_pos ht).ne').mul
      (Real.continuous_exp.continuousAt.comp
        ((((continuousAt_const.mul continuousAt_id).sub
          (continuousAt_const.div continuousAt_id ht.ne')).pow 2).neg))
  have hinv_int : IntegrableOn (fun t : ℝ => (b / t ^ 2) * h t) (Ioi 0) := by
    -- Bounds near 0 (exponential decay `exp(-b² / t²)`) and near ∞ (`t⁻²`).
    have hlow : IntegrableOn (fun t : ℝ => (b / t ^ 2) * h t) (Ioc 0 1) := by
      refine (integrableOn_const (C := b * Real.exp (2 * a * b) * (2 / b ^ 2))
        (hs := measure_Ioc_lt_top.ne)).mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
        exact fun t ⟨ht, _⟩ => (hbh_cont t ht).continuousWithinAt
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ⟨ht, _⟩
        dsimp only [h]
        rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
        have hexp1 : Real.exp (-((a * t - b / t) ^ 2)) ≤
            Real.exp (2 * a * b) * Real.exp (-(b ^ 2 / t ^ 2)) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have : 2 * a * b + -(b ^ 2 / t ^ 2) - -((a * t - b / t) ^ 2) = a ^ 2 * t ^ 2 := by
            field_simp [ht.ne']; ring
          nlinarith
        -- `exp(-y) ≤ 1 / y` for `y > 0`, applied to `y = b² / t²` (or `b² / (2 t²)`):
        have hexp2 : Real.exp (-(b ^ 2 / t ^ 2)) ≤ t ^ 2 / b ^ 2 := by
          have hy : 0 < b ^ 2 / t ^ 2 := by positivity
          have h1' : b ^ 2 / t ^ 2 ≤ Real.exp (b ^ 2 / t ^ 2) := by
            linarith [Real.add_one_le_exp (b ^ 2 / t ^ 2)]
          rw [Real.exp_neg]
          have := one_div_le_one_div_of_le hy h1'
          simpa [one_div] using this
        have hprod : (b / t ^ 2) * Real.exp (-((a * t - b / t) ^ 2)) ≤
            b * Real.exp (2 * a * b) * (1 / b ^ 2) := by
          calc (b / t ^ 2) * Real.exp (-((a * t - b / t) ^ 2))
              ≤ (b / t ^ 2) * (Real.exp (2 * a * b) * (t ^ 2 / b ^ 2)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact hexp1.trans (mul_le_mul_of_nonneg_left hexp2 (Real.exp_nonneg _))
            _ = b * Real.exp (2 * a * b) * (1 / b ^ 2) := by
                field_simp [ht.ne', hb.ne']
        have htwo : 1 / b ^ 2 ≤ 2 / b ^ 2 :=
          div_le_div_of_nonneg_right (by norm_num) (sq_nonneg b)
        exact hprod.trans (mul_le_mul_of_nonneg_left htwo (by positivity))
    have hhigh : IntegrableOn (fun t : ℝ => (b / t ^ 2) * h t) (Ioi 1) := by
      refine (hh_int.mono_set (Ioi_subset_Ioi zero_le_one) |>.const_mul b).mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        exact fun t (ht : 1 < t) => (hbh_cont t (by linarith)).continuousWithinAt
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
        rw [Real.norm_eq_abs, abs_of_pos (mul_pos (by positivity) (Real.exp_pos _))]
        have : b / t ^ 2 ≤ b := div_le_self hb.le (by nlinarith)
        exact mul_le_mul_of_nonneg_right this (Real.exp_nonneg _)
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact hlow.union hhigh
  -- Evaluate `∫_{Ioi 0} (a + b / t²) * exp(-(a t - b / t)²) dt = ∫_ℝ exp(-w²) dw = √π`.
  let φ : ℝ → ℝ := fun t => a * t - b / t
  let φ' : ℝ → ℝ := fun t => a + b / t ^ 2
  have hφ_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' t) (Ioi 0) t := by
    intro t (ht : 0 < t)
    have hd1 : HasDerivAt (fun x : ℝ => a * x) a t := by simpa using (hasDerivAt_id t).const_mul a
    have hd2 : HasDerivAt (fun x : ℝ => b / x) (-(b / t ^ 2)) t := by
      have h0 := (hasDerivAt_inv ht.ne').const_mul b
      have hfun : (fun x : ℝ => b * x⁻¹) = (fun x : ℝ => b / x) := by
        ext x; rw [div_eq_mul_inv]
      rw [hfun] at h0
      exact h0.congr_deriv (by ring)
    exact ((hd1.sub hd2).congr_deriv (by dsimp only [φ']; ring)).hasDerivWithinAt
  have hφ_inj : InjOn φ (Ioi 0) := by
    intro t₁ (ht₁ : 0 < t₁) t₂ (ht₂ : 0 < t₂) heq
    dsimp only [φ] at heq
    have hdiff : (t₁ - t₂) * (a + b / (t₁ * t₂)) = 0 := by
      have h0 : a * t₁ - b / t₁ - (a * t₂ - b / t₂) = 0 := sub_eq_zero.mpr heq
      rw [← h0]; field_simp [ht₁.ne', ht₂.ne']; ring
    have hpos : 0 < a + b / (t₁ * t₂) := by positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hpos.ne')
  have hφ_img : φ '' Ioi (0 : ℝ) = univ := by
    ext w; simp only [mem_image, mem_Ioi, mem_univ, iff_true]
    let d : ℝ := Real.sqrt (w ^ 2 + 4 * a * b)
    have hd_sq : d ^ 2 = w ^ 2 + 4 * a * b := Real.sq_sqrt (by positivity)
    have hwd : 0 < w + d := by
      have habs : |w| < d := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg w) (by linarith [mul_pos ha hb])
      linarith [neg_abs_le w]
    refine ⟨(w + d) / (2 * a), div_pos hwd (by positivity), ?_⟩
    dsimp only [φ]
    field_simp [hwd.ne', ha.ne']
    nlinarith [hd_sq]
  have hsum_val : ∫ t in Ioi (0 : ℝ), φ' t * h t = Real.sqrt Real.pi := by
    have hcv := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj
      (fun w : ℝ => Real.exp (-(w ^ 2)))
    have hgauss : ∫ w in (univ : Set ℝ), Real.exp (-(w ^ 2)) = Real.sqrt Real.pi := by
      simpa using integral_gaussian (1 : ℝ)
    rw [hφ_img, hgauss] at hcv
    rw [hcv]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    have hpos : 0 < φ' t := by dsimp only [φ']; positivity
    simp only [φ, h, smul_eq_mul, abs_of_pos hpos]
  -- Symmetry `t ↦ b / (a * t)` equates `∫ a * h t` and `∫ (b / t²) * h t`.
  have hsym : ∫ t in Ioi (0 : ℝ), (b / t ^ 2) * h t = a * ∫ t in Ioi (0 : ℝ), h t := by
    let ψ : ℝ → ℝ := fun t => b / (a * t)
    let ψ' : ℝ → ℝ := fun t => -(b / (a * t ^ 2))
    have hψ_d : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt ψ (ψ' t) (Ioi 0) t := by
      intro t (ht : 0 < t)
      refine HasDerivAt.hasDerivWithinAt ?_
      have h0 : HasDerivAt (fun x : ℝ => (b / a) * x⁻¹) ((b / a) * (-(t ^ 2)⁻¹)) t :=
        (hasDerivAt_inv ht.ne').const_mul (b / a)
      have hfun : (fun x : ℝ => (b / a) * x⁻¹) = ψ := by
        ext x; dsimp only [ψ]; field_simp [ha.ne']
      rw [hfun] at h0
      exact h0.congr_deriv (by dsimp only [ψ']; field_simp [ha.ne', ht.ne'])
    have hψ_inv : ∀ t ∈ Ioi (0 : ℝ), ψ (ψ t) = t := fun t (ht : 0 < t) => by
      dsimp only [ψ]; field_simp [ha.ne', hb.ne', ht.ne']
    have hψ_pos : ∀ t ∈ Ioi (0 : ℝ), ψ t ∈ Ioi (0 : ℝ) := fun t (ht : 0 < t) => by
      dsimp only [ψ]; exact div_pos hb (mul_pos ha ht)
    have hψ_inj : InjOn ψ (Ioi 0) := fun t₁ ht₁ t₂ ht₂ heq => by
      rw [← hψ_inv t₁ ht₁, ← hψ_inv t₂ ht₂, heq]
    have hψ_img : ψ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
      ext u; constructor
      · rintro ⟨t, ht, rfl⟩; exact hψ_pos t ht
      · intro hu; exact ⟨ψ u, hψ_pos u hu, hψ_inv u hu⟩
    have hcv := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hψ_d hψ_inj
      (fun u : ℝ => a * h u)
    rw [hψ_img, integral_const_mul] at hcv
    rw [hcv]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    have hpos : 0 < b / (a * t ^ 2) := by positivity
    dsimp only [ψ, ψ', h, smul_eq_mul]
    rw [abs_neg, abs_of_pos hpos]
    have harg : (a * (b / (a * t)) - b / (b / (a * t))) ^ 2 = (a * t - b / t) ^ 2 := by
      field_simp [ha.ne', hb.ne', ht.ne']; ring
    rw [harg]
    field_simp [ha.ne', ht.ne']
  have hint_h : ∫ t in Ioi (0 : ℝ), h t = Real.sqrt Real.pi / (2 * a) := by
    have hadd : ∫ t in Ioi (0 : ℝ), φ' t * h t =
        a * (∫ t in Ioi (0 : ℝ), h t) + ∫ t in Ioi (0 : ℝ), (b / t ^ 2) * h t := by
      have : (fun t => φ' t * h t) = (fun t => a * h t + (b / t ^ 2) * h t) := by
        ext t; dsimp only [φ']; ring
      rw [this, integral_add (hh_int.const_mul a) hinv_int, integral_const_mul]
    rw [hsum_val, hsym] at hadd
    field_simp [ha.ne']
    linarith
  have hmain : ∫ t in Ioi (0 : ℝ), Real.exp (-(a ^ 2 * t ^ 2 + b ^ 2 / t ^ 2)) =
      Real.exp (-(2 * a * b)) * (Real.sqrt Real.pi / (2 * a)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hrew, integral_const_mul, hint_h]
  rw [hmain]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [ha.ne', hpi]

/-! ### Step 4: Series identity `∑_{n ≥ 1} exp(-s √n) / √n = 2 / s + entireRem s` -/

private lemma real_series_eq {s : ℝ} (hs : 0 < s) :
    (∑' n : ℕ, Real.exp (-s * Real.sqrt ((n : ℝ) + 1)) / Real.sqrt ((n : ℝ) + 1) : ℝ) =
      ((2 / (s : ℂ) + entireRem (s : ℂ)).re) := by
  have hb : 0 < s / 2 := half_pos hs
  -- Rewrite each term using `gaussian_laplace_integral` with `a = √(n+1), b = s/2`.
  let fn : ℕ → ℝ → ℝ := fun n t =>
    Real.exp (-((n : ℝ) + 1) * t ^ 2) * Real.exp (-(s ^ 2 / (4 * t ^ 2)))
  have hterm : ∀ n : ℕ,
      Real.exp (-s * Real.sqrt ((n : ℝ) + 1)) / Real.sqrt ((n : ℝ) + 1) =
        (2 / Real.sqrt Real.pi) * ∫ t in Ioi (0 : ℝ), fn n t := by
    intro n
    have ha : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hgl := gaussian_laplace_integral ha hb
    have harg : -(2 * Real.sqrt ((n : ℝ) + 1) * (s / 2)) = -s * Real.sqrt ((n : ℝ) + 1) := by ring
    rw [harg] at hgl
    rw [← hgl]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    dsimp only [fn]
    rw [← Real.exp_add, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    congr 1; ring
  -- Total function `g t = exp(-s²/(4t²)) / (exp(t²) - 1)`.
  let g : ℝ → ℝ := fun t => Real.exp (-(s ^ 2 / (4 * t ^ 2))) / (Real.exp (t ^ 2) - 1)
  have hsum_fn : ∀ t ∈ Ioi (0 : ℝ), HasSum (fun n : ℕ => fn n t) (g t) := by
    intro t (ht : 0 < t)
    have hr0 : 0 ≤ Real.exp (-(t ^ 2)) := Real.exp_nonneg _
    have hr1 : Real.exp (-(t ^ 2)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have hgeom := (hasSum_geometric_of_lt_one hr0 hr1).mul_left
      (Real.exp (-(t ^ 2)) * Real.exp (-(s ^ 2 / (4 * t ^ 2))))
    have heq_f : (fun n : ℕ =>
        Real.exp (-(t ^ 2)) * Real.exp (-(s ^ 2 / (4 * t ^ 2))) * Real.exp (-(t ^ 2)) ^ n) =
        (fun n : ℕ => fn n t) := by
      ext n; dsimp only [fn]
      rw [← Real.exp_nat_mul, mul_right_comm, ← Real.exp_add]
      congr 2; ring
    have heq_v : Real.exp (-(t ^ 2)) * Real.exp (-(s ^ 2 / (4 * t ^ 2))) *
        (1 - Real.exp (-(t ^ 2)))⁻¹ = g t := by
      dsimp only [g]
      have h1 : Real.exp (t ^ 2) - 1 ≠ 0 :=
        sub_ne_zero.mpr (ne_of_gt (Real.one_lt_exp_iff.mpr (by positivity)))
      have h2 : 1 - Real.exp (-(t ^ 2)) ≠ 0 := by linarith
      have hexp : Real.exp (-(t ^ 2)) * Real.exp (t ^ 2) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      field_simp [h1, h2]
      calc Real.exp (-(t ^ 2)) * (Real.exp (t ^ 2) - 1)
          = Real.exp (-(t ^ 2)) * Real.exp (t ^ 2) - Real.exp (-(t ^ 2)) := by ring
        _ = 1 - Real.exp (-(t ^ 2)) := by rw [hexp]
    rwa [heq_f, heq_v] at hgeom
  have hexp_s_cont : ∀ t : ℝ, 0 < t →
      ContinuousAt (fun x : ℝ => Real.exp (-(s ^ 2 / (4 * x ^ 2)))) t := fun t ht =>
    Real.continuous_exp.continuousAt.comp
      ((continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2))
        (mul_ne_zero (by norm_num) (sq_pos_of_pos ht).ne')).neg)
  have hg_int : IntegrableOn g (Ioi 0) := by
    have hdom1 : IntegrableOn (fun t : ℝ => Real.exp (-(s ^ 2 / (4 * t ^ 2))) / t ^ 2) (Ioi 0) := by
      -- Substitute `u = 1 / t`: becomes `∫_{Ioi 0} exp(-s² u² / 4) du < ∞`.
      have hlow : IntegrableOn (fun t : ℝ => Real.exp (-(s ^ 2 / (4 * t ^ 2))) / t ^ 2)
          (Ioc 0 1) := by
        refine (integrableOn_const (C := 4 / s ^ 2) (hs := measure_Ioc_lt_top.ne)).mono' ?_ ?_
        · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
          exact fun t ⟨ht, _⟩ =>
            ((hexp_s_cont t ht).div (continuousAt_id.pow 2)
              (sq_pos_of_pos ht).ne').continuousWithinAt
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ⟨ht, _⟩
          rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
          have hy : 0 < s ^ 2 / (4 * t ^ 2) := by positivity
          have hle : s ^ 2 / (4 * t ^ 2) ≤ Real.exp (s ^ 2 / (4 * t ^ 2)) := by
            linarith [Real.add_one_le_exp (s ^ 2 / (4 * t ^ 2))]
          have hinv : Real.exp (-(s ^ 2 / (4 * t ^ 2))) ≤ 4 * t ^ 2 / s ^ 2 := by
            rw [Real.exp_neg]
            simpa [one_div, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
              one_div_le_one_div_of_le hy hle
          calc Real.exp (-(s ^ 2 / (4 * t ^ 2))) / t ^ 2
              ≤ (4 * t ^ 2 / s ^ 2) / t ^ 2 :=
                div_le_div_of_nonneg_right hinv (sq_nonneg t)
            _ = 4 / s ^ 2 := by field_simp [ht.ne', hs.ne']
      have hhigh : IntegrableOn (fun t : ℝ => Real.exp (-(s ^ 2 / (4 * t ^ 2))) / t ^ 2)
          (Ioi 1) := by
        have hp : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Ioi 1) :=
          integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
        refine hp.mono' ?_ ?_
        · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
          intro t (ht : 1 < t)
          have ht0 : 0 < t := by linarith
          exact ((hexp_s_cont t ht0).div (continuousAt_id.pow 2)
            (sq_pos_of_pos ht0).ne').continuousWithinAt
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
          have ht0 : 0 < t := by linarith
          rw [Real.norm_eq_abs, abs_of_pos (by positivity),
            show t ^ (-2 : ℝ) = 1 / t ^ 2 by
              rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; simp [one_div]]
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg t)
          exact Real.exp_le_one_iff.mpr (by
            have : 0 ≤ s ^ 2 / (4 * t ^ 2) := by positivity
            linarith)
      rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
      exact hlow.union hhigh
    refine hdom1.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro t (ht : 0 < t)
      have h2 : Real.exp (t ^ 2) - 1 ≠ 0 :=
        sub_ne_zero.mpr (ne_of_gt (Real.one_lt_exp_iff.mpr (by positivity)))
      exact ((hexp_s_cont t ht).div
        ((Real.continuous_exp.continuousAt.comp (continuousAt_id.pow 2)).sub continuousAt_const)
        h2).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      dsimp only [g]
      have hden : t ^ 2 ≤ Real.exp (t ^ 2) - 1 := by linarith [Real.add_one_le_exp (t ^ 2)]
      rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) (by linarith [sq_pos_of_pos ht]))]
      exact div_le_div_of_nonneg_left (Real.exp_nonneg _) (sq_pos_of_pos ht) hden
  -- Swap `∑' n` and `∫_{Ioi 0}` using nonnegativity (Tonelli / `integral_tsum`).
  have htsum_eq : (∑' n : ℕ, ∫ t in Ioi (0 : ℝ), fn n t) = ∫ t in Ioi (0 : ℝ), g t := by
    have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fn n) (volume.restrict (Ioi 0)) := by
      intro n
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro t (ht : 0 < t)
      exact ((Real.continuous_exp.continuousAt.comp
        (continuousAt_const.mul (continuousAt_id.pow 2))).mul
        (hexp_s_cont t ht)).continuousWithinAt
    have hnn : ∀ n : ℕ, ∀ t : ℝ, 0 ≤ fn n t := fun _ _ => by positivity
    have hsum_norm : ∑' n : ℕ, ∫⁻ t in Ioi (0 : ℝ), ‖fn n t‖ₑ ≠ ⊤ := by
      rw [← lintegral_tsum fun n => (hmeas n).enorm]
      have hae : (fun t => ∑' n : ℕ, ‖fn n t‖ₑ) =ᵐ[volume.restrict (Ioi 0)]
          (fun t => ‖g t‖ₑ) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        have hgt : 0 ≤ g t :=
          div_nonneg (Real.exp_nonneg _) (by linarith [Real.one_le_exp (sq_nonneg t)])
        simp_rw [Real.enorm_eq_ofReal (hnn _ t), Real.enorm_eq_ofReal hgt]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => hnn n t) (hsum_fn t ht).summable,
          (hsum_fn t ht).tsum_eq]
      rw [lintegral_congr_ae hae]
      exact hg_int.2.ne
    rw [← integral_tsum hmeas hsum_norm]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => (hsum_fn t ht).tsum_eq
  -- Compute `∫_{Ioi 0} g t dt` by substituting `u = 1 / t`:
  -- `∫_{Ioi 0} g t dt = ∫_{Ioi 0} exp(-s² u² / 4) / (u² (exp(1/u²) - 1)) du`.
  let G : ℝ → ℝ := fun u => Real.exp (-(s ^ 2) * u ^ 2 / 4) / (u ^ 2 * (Real.exp (1 / u ^ 2) - 1))
  have hinv_g : ∫ t in Ioi (0 : ℝ), g t = ∫ u in Ioi (0 : ℝ), G u := by
    have hcv := integral_comp_rpow_Ioi g (p := (-1 : ℝ)) (by norm_num)
    rw [← hcv]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) => ?_
    have hune : u ≠ 0 := hu.ne'
    have hr1 : u ^ (-1 : ℝ) = u⁻¹ := Real.rpow_neg_one u
    have hr2 : |(-1 : ℝ)| * u ^ ((-1 : ℝ) - 1) = (u ^ 2)⁻¹ := by
      rw [abs_neg, abs_one, one_mul, show (-1 : ℝ) - 1 = ((-2 : ℤ) : ℝ) by norm_num,
        Real.rpow_intCast, zpow_neg, zpow_two, ← sq]
    rw [smul_eq_mul, hr1, hr2]
    dsimp only [g, G]
    have h1 : Real.exp (1 / u ^ 2) - 1 ≠ 0 :=
      sub_ne_zero.mpr (ne_of_gt (Real.one_lt_exp_iff.mpr (by positivity)))
    have he1 : -(s ^ 2 / (4 * u⁻¹ ^ 2)) = -(s ^ 2) * u ^ 2 / 4 := by field_simp [hune]
    have he2 : u⁻¹ ^ 2 = 1 / u ^ 2 := by field_simp [hune]
    rw [he1, he2]
    field_simp [hune, h1]
  -- Subtract `∫_{Ioi 0} exp(-s² u² / 4) du = √π / s` and split at `u = 1`!
  let G₀ : ℝ → ℝ := fun u => Real.exp (-(s ^ 2) * u ^ 2 / 4)
  have hG₀_int : IntegrableOn G₀ (Ioi 0) := by
    have : G₀ = fun u => Real.exp (-(s ^ 2 / 4) * u ^ 2) := by ext u; dsimp only [G₀]; ring_nf
    rw [this]
    exact (integrable_exp_neg_mul_sq (by positivity)).integrableOn
  have hG₀_val : ∫ u in Ioi (0 : ℝ), G₀ u = Real.sqrt Real.pi / s := by
    have : G₀ = fun u => Real.exp (-(s ^ 2 / 4) * u ^ 2) := by ext u; dsimp only [G₀]; ring_nf
    rw [this, integral_gaussian_Ioi (s ^ 2 / 4), Real.sqrt_div Real.pi_pos.le,
      Real.sqrt_div (sq_nonneg s), Real.sqrt_sq hs.le,
      show Real.sqrt 4 = (2 : ℝ) by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    field_simp [hs.ne']
  have hG_int : IntegrableOn G (Ioi 0) := by
    refine hG₀_int.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro u (hu : 0 < u)
      have h1 : u ^ 2 ≠ 0 := (sq_pos_of_pos hu).ne'
      have h2 : Real.exp (1 / u ^ 2) - 1 ≠ 0 :=
        sub_ne_zero.mpr (ne_of_gt (Real.one_lt_exp_iff.mpr (by positivity)))
      have hnum : ContinuousAt (fun x : ℝ => Real.exp (-(s ^ 2) * x ^ 2 / 4)) u :=
        Real.continuous_exp.continuousAt.comp
          ((continuousAt_const.mul (continuousAt_id.pow 2)).div_const 4)
      exact (hnum.div ((continuousAt_id.pow 2).mul
        ((Real.continuous_exp.continuousAt.comp
          (continuousAt_const.div (continuousAt_id.pow 2) h1)).sub continuousAt_const))
        (mul_ne_zero h1 h2)).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      dsimp only [G, G₀]
      have hexp : 1 / u ^ 2 ≤ Real.exp (1 / u ^ 2) - 1 := by
        linarith [Real.add_one_le_exp (1 / u ^ 2)]
      have hden : 1 ≤ u ^ 2 * (Real.exp (1 / u ^ 2) - 1) := by
        have := mul_le_mul_of_nonneg_left hexp (sq_nonneg u)
        rwa [mul_one_div_cancel (sq_pos_of_pos hu).ne'] at this
      rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) (by linarith))]
      exact div_le_self (Real.exp_nonneg _) hden
  have hdiff_split :
      ∫ u in Ioi (0 : ℝ), (G u - G₀ u) =
        (∫ v in (0 : ℝ)..1, G₀ v * kernelLow v) + ∫ u in Ioi (1 : ℝ), (G u - G₀ u) := by
    have hsub : IntegrableOn (fun u => G u - G₀ u) (Ioi 0) := hG_int.sub hG₀_int
    have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi (1 : ℝ)) :=
      Set.disjoint_left.mpr fun _ hx hy => not_lt.mpr hx.2 (mem_Ioi.mp hy)
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
      setIntegral_union hdisj measurableSet_Ioi
        (hsub.mono_set Ioc_subset_Ioi_self)
        (hsub.mono_set (Ioi_subset_Ioi zero_le_one)),
      intervalIntegral.integral_of_le zero_le_one]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun v ⟨hv0, _⟩ => ?_
    simp only [G, G₀, kernelLow, not_le.mpr hv0, ↓reduceIte]
    ring
  -- On `Ioi 1`, `G u - G₀ u = ∑' k, bernCoeff k * (exp(-s² u² / 4) * u^{-(2k+2)})`.
  have hhigh_eq :
      ∫ u in Ioi (1 : ℝ), (G u - G₀ u) =
        ∑' k : ℕ, bernCoeff k *
          ∫ u in Ioi (1 : ℝ), G₀ u * u ^ (-(2 * (k : ℤ) + 2)) := by
    let hk : ℕ → ℝ → ℝ := fun k u => bernCoeff k * (G₀ u * u ^ (-(2 * (k : ℤ) + 2)))
    have hpt : ∀ u ∈ Ioi (1 : ℝ), HasSum (fun k : ℕ => hk k u) (G u - G₀ u) := by
      intro u (hu : 1 < u)
      have hx : 1 / u ^ 2 ∈ Ioc (0 : ℝ) 1 :=
        ⟨by positivity, div_le_one_of_le₀ (by nlinarith) (sq_nonneg u)⟩
      have hbs := (bernCoeff_hasSum hx).mul_left (G₀ u)
      have heq_f : (fun k : ℕ => G₀ u * (bernCoeff k * (1 / u ^ 2) ^ (k + 1))) =
          (fun k : ℕ => hk k u) := by
        ext k; dsimp only [hk]
        have hpow : (1 / u ^ 2) ^ (k + 1) = u ^ (-(2 * (k : ℤ) + 2)) := by
          have hexp : -(((2 * (k + 1) : ℕ) : ℤ)) = -(2 * (k : ℤ) + 2) := by omega
          rw [one_div, inv_pow, ← pow_mul, ← zpow_natCast, ← zpow_neg, hexp]
        rw [hpow]; ring
      have heq_v : G₀ u * ((1 / u ^ 2) / (Real.exp (1 / u ^ 2) - 1) - 1) = G u - G₀ u := by
        dsimp only [G, G₀]
        have hune : u ≠ 0 := by linarith
        have h1 : Real.exp (1 / u ^ 2) - 1 ≠ 0 :=
          sub_ne_zero.mpr (ne_of_gt (Real.one_lt_exp_iff.mpr (by positivity)))
        field_simp [hune, h1]
      rwa [heq_f, heq_v] at hbs
    have hmeas : ∀ k : ℕ, AEStronglyMeasurable (hk k) (volume.restrict (Ioi 1)) := by
      intro k
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro u (hu : 1 < u)
      exact ContinuousAt.continuousWithinAt
        (continuousAt_const.mul ((by fun_prop : ContinuousAt G₀ u).mul
          (hasDerivAt_zpow _ u (.inl (by linarith))).continuousAt))
    have hG₀_1 : IntegrableOn G₀ (Ioi 1) := hG₀_int.mono_set (Ioi_subset_Ioi zero_le_one)
    have hsum_norm : ∑' k : ℕ, ∫⁻ u in Ioi (1 : ℝ), ‖hk k u‖ₑ ≠ ⊤ := by
      have hle : ∀ k : ℕ, ∫⁻ u in Ioi (1 : ℝ), ‖hk k u‖ₑ ≤
          ENNReal.ofReal |bernCoeff k| * ∫⁻ u in Ioi (1 : ℝ), ‖G₀ u‖ₑ := by
        intro k
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' measurableSet_Ioi fun u (hu : 1 < u) => ?_
        dsimp only [hk]
        have hu1 : u ^ (-(2 * (k : ℤ) + 2)) ≤ 1 := zpow_le_one_of_nonpos₀ hu.le (by omega)
        have hu0 : 0 ≤ u ^ (-(2 * (k : ℤ) + 2)) := zpow_nonneg (by linarith) _
        have hG0 : 0 ≤ G₀ u := Real.exp_nonneg _
        rw [enorm_mul, ← ofReal_norm (bernCoeff k), Real.norm_eq_abs,
          Real.enorm_eq_ofReal (mul_nonneg hG0 hu0), Real.enorm_eq_ofReal hG0]
        gcongr
        nlinarith
      refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum hle) ?_)
      rw [ENNReal.tsum_mul_right]
      exact ENNReal.mul_lt_top
        (by rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) bernCoeff_summable]
            exact ENNReal.ofReal_lt_top)
        hG₀_1.2
    calc ∫ u in Ioi (1 : ℝ), (G u - G₀ u)
        = ∫ u in Ioi (1 : ℝ), ∑' k : ℕ, hk k u :=
          setIntegral_congr_fun measurableSet_Ioi fun u hu => (hpt u hu).tsum_eq.symm
      _ = ∑' k : ℕ, ∫ u in Ioi (1 : ℝ), hk k u := integral_tsum hmeas hsum_norm
      _ = ∑' k : ℕ, bernCoeff k * ∫ u in Ioi (1 : ℝ), G₀ u * u ^ (-(2 * (k : ℤ) + 2)) := by
          congr 1; ext k; exact integral_const_mul _ _
  -- Assemble the real identity!
  have hG_total : (2 / Real.sqrt Real.pi) * ∫ u in Ioi (0 : ℝ), G u =
      2 / s + (2 / Real.sqrt Real.pi) *
        ((∫ v in (0 : ℝ)..1, G₀ v * kernelLow v) +
          ∑' k : ℕ, bernCoeff k * ∫ u in Ioi (1 : ℝ), G₀ u * u ^ (-(2 * (k : ℤ) + 2))) := by
    have h1 : ∫ u in Ioi (0 : ℝ), G u =
        (∫ u in Ioi (0 : ℝ), G₀ u) + ∫ u in Ioi (0 : ℝ), (G u - G₀ u) := by
      rw [← integral_add (f := G₀) (g := fun u => G u - G₀ u) hG₀_int (hG_int.sub hG₀_int)]
      simp
    rw [h1, hG₀_val, hdiff_split, hhigh_eq, mul_add]
    congr 1
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hs.ne', hpi]
  have hent_real : entireRem (s : ℂ) =
      (((2 / Real.sqrt Real.pi) *
        ((∫ v in (0 : ℝ)..1, G₀ v * kernelLow v) +
          ∑' k : ℕ, bernCoeff k *
            ∫ u in Ioi (1 : ℝ), G₀ u * u ^ (-(2 * (k : ℤ) + 2))) : ℝ) : ℂ) := by
    unfold entireRem
    have hint_eq :
        (∫ v in (0 : ℝ)..1, Complex.exp (-((s : ℂ) ^ 2) * (v : ℂ) ^ 2 / 4) * (kernelLow v : ℂ)) =
          ((∫ v in (0 : ℝ)..1, G₀ v * kernelLow v : ℝ) : ℂ) := by
      have : (fun v : ℝ => Complex.exp (-((s : ℂ) ^ 2) * (v : ℂ) ^ 2 / 4) * (kernelLow v : ℂ)) =
          (fun v : ℝ => ((G₀ v * kernelLow v : ℝ) : ℂ)) := by
        ext v; dsimp only [G₀]; push_cast [Complex.ofReal_exp]; ring_nf
      rw [this, intervalIntegral.integral_ofReal]
    have htsum_c :
        (∑' k : ℕ, (bernCoeff k : ℂ) * tailJ k (s : ℂ)) =
          ((∑' k : ℕ, bernCoeff k *
            ∫ u in Ioi (1 : ℝ), G₀ u * u ^ (-(2 * (k : ℤ) + 2)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      congr 1; ext k
      rw [tailJ_eq_real_integral k hs]
      push_cast; rfl
    rw [hint_eq, htsum_c]
    push_cast; ring
  simp_rw [hterm]
  rw [tsum_mul_left, htsum_eq, hinv_g, hG_total, hent_real]
  have h2s : (2 : ℂ) / (s : ℂ) = ((2 / s : ℝ) : ℂ) := by push_cast; ring
  rw [h2s, ← Complex.ofReal_add, Complex.ofReal_re]

private lemma complex_series_hasSum {s : ℂ} (hs : 0 < s.re) :
    HasSum (fun n : ℕ =>
      Complex.exp (-s * (Real.sqrt ((n : ℝ) + 1) : ℂ)) / (Real.sqrt ((n : ℝ) + 1) : ℂ))
      (2 / s + entireRem s) := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  let termS : ℕ → ℂ → ℂ := fun n w =>
    Complex.exp (-w * (Real.sqrt ((n : ℝ) + 1) : ℂ)) / (Real.sqrt ((n : ℝ) + 1) : ℂ)
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  -- Uniform convergence bound on every half-plane `Re w > δ > 0`:
  have hsummable_δ : ∀ δ : ℝ, 0 < δ →
      Summable (fun n : ℕ => Real.exp (-δ * Real.sqrt ((n : ℝ) + 1))) := by
    intro δ hδ
    -- `(y / 4)⁴ ≤ (1 + y / 4)⁴ ≤ exp(y / 4)⁴ = exp y`, giving `exp(-δ √(n+1)) ≤ 256 / (δ⁴ (n+1)²)`.
    have hdom : Summable (fun n : ℕ => (256 / δ ^ 4) * (1 / ((n : ℝ) + 1) ^ 2)) := by
      have hp : Summable (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ)) ^ 2) :=
        (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
      exact (hp.congr fun n => by push_cast; rfl).mul_left (256 / δ ^ 4)
    refine Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) (fun n => ?_) hdom
    let y : ℝ := δ * Real.sqrt ((n : ℝ) + 1)
    have hy : 0 < y := by positivity
    have hpow : y ^ 4 / 256 ≤ Real.exp y := by
      have h1 : y / 4 ≤ Real.exp (y / 4) := by linarith [Real.add_one_le_exp (y / 4)]
      have h4 : (y / 4) ^ 4 ≤ Real.exp (y / 4) ^ 4 :=
        pow_le_pow_left₀ (by positivity) h1 4
      have hexp4 : Real.exp (y / 4) ^ 4 = Real.exp y := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have hy256 : (y / 4) ^ 4 = y ^ 4 / 256 := by ring
      rwa [hexp4, hy256] at h4
    have hy4 : y ^ 4 = δ ^ 4 * ((n : ℝ) + 1) ^ 2 := by
      dsimp only [y]
      rw [mul_pow, show Real.sqrt ((n : ℝ) + 1) ^ 4 = (Real.sqrt ((n : ℝ) + 1) ^ 2) ^ 2 by ring,
        Real.sq_sqrt (by positivity)]
    have hneg : -δ * Real.sqrt ((n : ℝ) + 1) = -y := by dsimp only [y]; ring
    rw [hneg, Real.exp_neg]
    have hinv := one_div_le_one_div_of_le (by positivity : 0 < y ^ 4 / 256) hpow
    rw [hy4] at hinv
    calc (Real.exp y)⁻¹ = 1 / Real.exp y := (one_div _).symm
      _ ≤ 1 / (δ ^ 4 * ((n : ℝ) + 1) ^ 2 / 256) := hinv
      _ = (256 / δ ^ 4) * (1 / ((n : ℝ) + 1) ^ 2) := by field_simp [hδ.ne']
  have hterm_le : ∀ δ : ℝ, 0 < δ → ∀ n : ℕ, ∀ w : ℂ, δ ≤ w.re →
      ‖termS n w‖ ≤ Real.exp (-δ * Real.sqrt ((n : ℝ) + 1)) := by
    intro δ _ n w hw
    dsimp only [termS]
    have hsq_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hsq_ge1 : 1 ≤ Real.sqrt ((n : ℝ) + 1) :=
      Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [norm_div, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsq_pos]
    have hre : (-w * (Real.sqrt ((n : ℝ) + 1) : ℂ)).re = -w.re * Real.sqrt ((n : ℝ) + 1) := by
      simp
    rw [hre]
    refine (div_le_self (Real.exp_nonneg _) hsq_ge1).trans ?_
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hS_sum : Summable (fun n : ℕ => termS n s) :=
    Summable.of_norm_bounded (hsummable_δ s.re hs) fun n => hterm_le s.re hs n s le_rfl
  suffices hEq : (∑' n : ℕ, termS n s) = 2 / s + entireRem s from hEq ▸ hS_sum.hasSum
  let F₁ : ℂ → ℂ := fun w => ∑' n : ℕ, termS n w
  let F₂ : ℂ → ℂ := fun w => 2 / w + entireRem w
  have hF₁_diff : DifferentiableOn ℂ F₁ U := by
    intro w₀ (hw₀ : 0 < w₀.re)
    let δ : ℝ := w₀.re / 2
    have hδ : 0 < δ := half_pos hw₀
    let V : Set ℂ := {w : ℂ | δ < w.re}
    have hV_open : IsOpen V := isOpen_lt continuous_const Complex.continuous_re
    have hunif : TendstoUniformlyOn (fun (t : Finset ℕ) (w : ℂ) => ∑ n ∈ t, termS n w)
        F₁ atTop V :=
      tendstoUniformlyOn_tsum (hsummable_δ δ hδ) fun n w (hw : δ < w.re) =>
        hterm_le δ hδ n w hw.le
    have hV_diff : DifferentiableOn ℂ F₁ V :=
      hunif.tendstoLocallyUniformlyOn.differentiableOn
        (Eventually.of_forall fun t w _ =>
          DifferentiableWithinAt.fun_sum fun n _ => by
            dsimp only [termS]
            exact ((((differentiableAt_id.neg).mul_const _).cexp).div_const
              _).differentiableWithinAt)
        hV_open
    have hw₀V : w₀ ∈ V := by change δ < w₀.re; dsimp [δ]; linarith
    exact (hV_diff.differentiableAt (hV_open.mem_nhds hw₀V)).differentiableWithinAt
  have hF₂_diff : DifferentiableOn ℂ F₂ U := by
    intro w (hw : 0 < w.re)
    have hwne : w ≠ 0 := by rintro rfl; simp at hw
    exact (((differentiableAt_const 2).div differentiableAt_id hwne).add
      (differentiable_entireRem w)).differentiableWithinAt
  have hF₁_an : AnalyticOnNhd ℂ F₁ U := hF₁_diff.analyticOnNhd hU_open
  have hF₂_an : AnalyticOnNhd ℂ F₂ U := hF₂_diff.analyticOnNhd hU_open
  have hU_conn : IsPreconnected U := by
    refine (?_ : Convex ℝ U).isPreconnected
    intro x (hx : 0 < x.re) y (hy : 0 < y.re) a b ha hb hab
    change 0 < (a • x + b • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb' : 0 < b := by linarith
      nlinarith
    · nlinarith [mul_nonneg hb hy.le]
  -- Agree on `1 + 1 / (m + 1) → 1 ∈ U`!
  have h1_mem : (1 : ℂ) ∈ U := by simp [U]
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), F₁ w = F₂ w := by
    rw [Filter.frequently_iff]
    intro V hV
    rw [mem_nhdsWithin] at hV
    obtain ⟨O, hO_open, h1O, hOV⟩ := hV
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO_open 1 h1O
    let x : ℝ := 1 + ε / 2
    have hx_pos : 0 < x := by dsimp only [x]; linarith
    have hx_mem : (x : ℂ) ∈ V := by
      refine hOV ⟨hball ?_, ?_⟩
      · simp only [x, Metric.mem_ball, dist_eq_norm]
        push_cast
        rw [add_sub_cancel_left, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε,
          Complex.norm_ofNat]
        linarith
      · simp only [mem_compl_iff, mem_singleton_iff, x]
        intro h
        have := congr_arg Complex.re h
        simp at this
        linarith
    refine ⟨(x : ℂ), hx_mem, ?_⟩
    -- For real `x > 0`, both `F₁ x` and `F₂ x` are real and equal by `real_series_eq`!
    have hF₁_real : F₁ (x : ℂ) =
        ((∑' n : ℕ, Real.exp (-x * Real.sqrt ((n : ℝ) + 1)) /
          Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) := by
      dsimp only [F₁, termS]
      rw [Complex.ofReal_tsum]
      congr 1; ext n
      push_cast [Complex.ofReal_exp]; ring_nf
    have hF₂_im : (F₂ (x : ℂ)).im = 0 := by
      dsimp only [F₂, entireRem]
      have h2x : ((2 : ℂ) / (x : ℂ)).im = 0 := by
        rw [show (2 : ℂ) / (x : ℂ) = ((2 / x : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_im]
      have hint_r :
          (∫ v in (0 : ℝ)..1,
            Complex.exp (-((x : ℂ) ^ 2) * (v : ℂ) ^ 2 / 4) * (kernelLow v : ℂ)) =
          ((∫ v in (0 : ℝ)..1,
            Real.exp (-(x ^ 2) * v ^ 2 / 4) * kernelLow v : ℝ) : ℂ) := by
        have : (fun v : ℝ =>
            Complex.exp (-((x : ℂ) ^ 2) * (v : ℂ) ^ 2 / 4) * (kernelLow v : ℂ)) =
            (fun v : ℝ => ((Real.exp (-(x ^ 2) * v ^ 2 / 4) * kernelLow v : ℝ) : ℂ)) := by
          ext v; push_cast [Complex.ofReal_exp]; ring_nf
        rw [this, intervalIntegral.integral_ofReal]
      have htsum_r : (∑' k : ℕ, (bernCoeff k : ℂ) * tailJ k (x : ℂ)) =
          ((∑' k : ℕ, bernCoeff k *
            ∫ u in Ioi (1 : ℝ),
              Real.exp (-(x ^ 2) * u ^ 2 / 4) * u ^ (-(2 * (k : ℤ) + 2)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_tsum]
        congr 1; ext k
        rw [tailJ_eq_real_integral k hx_pos]; push_cast; rfl
      rw [hint_r, htsum_r, Complex.add_im, h2x, zero_add, ← Complex.ofReal_add,
        ← Complex.ofReal_mul, Complex.ofReal_im]
    rw [hF₁_real, real_series_eq hx_pos]
    apply Complex.ext
    · simp [F₂]
    · simp [hF₂_im]
  exact hF₁_an.eqOn_of_preconnected_of_frequently_eq hF₂_an hU_conn h1_mem hfreq hs

end EntireContinuation

/-- Disproof of MathOverflow 498254: for `d = 2` and `a_n = exp(-(1 + i) √n) / √n`, the series
`∑_{n ≥ 1} a_n exp(i √n z)` (`Im z > 0`) extends meromorphically to `ℂ` with a unique pole — a
simple pole at `z₀ = 1 - i` (all poles on the single ray `{1 - i}`), yet `Im(z₀²) = -2 ≠ 0`. -/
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
  intro H
  let z₀ : ℂ := 1 - I
  let sfn : ℂ → ℂ := fun z => (1 + I) - I * z
  let a : ℕ → ℂ := fun n =>
    if n = 0 then 0 else Complex.exp (-(1 + I) * (Real.sqrt (n : ℝ) : ℂ)) / (Real.sqrt (n : ℝ) : ℂ)
  let f : ℂ → ℂ := fun z => 2 / sfn z + entireRem (sfn z)
  have hsfn_eq : ∀ z : ℂ, sfn z = -I * (z - z₀) := by
    intro z; dsimp only [sfn, z₀]; ring_nf; simp; ring
  have h2div : ∀ z : ℂ, 2 / sfn z = (2 * I) * (z - z₀)⁻¹ := by
    intro z
    rw [hsfn_eq z, div_eq_mul_inv, mul_inv]
    have hinv : (-I)⁻¹ = I := inv_eq_of_mul_eq_one_right (by simp)
    rw [hinv]; ring
  have hE_diff : Differentiable ℂ (fun z => entireRem (sfn z)) :=
    differentiable_entireRem.comp
      ((differentiable_const (1 + I)).sub (differentiable_id.const_mul I))
  have hf_mero : Meromorphic f := by
    intro z
    have h1 : MeromorphicAt (fun w : ℂ => 2 / sfn w) z := by
      simp_rw [h2div]
      exact (MeromorphicAt.const (2 * I) z).mul ((MeromorphicAt.id z).sub (.const z₀ z)).inv
    have h2 : MeromorphicAt (fun w : ℂ => entireRem (sfn w)) z :=
      (hE_diff.analyticAt z).meromorphicAt
    exact h1.add h2
  have hf_an_ne : ∀ z : ℂ, z ≠ z₀ → AnalyticAt ℂ f z := by
    intro z hz
    have hsne : sfn z ≠ 0 := by
      rw [hsfn_eq z]
      exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (sub_ne_zero.mpr hz)
    have hlin : AnalyticAt ℂ sfn z :=
      analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
    have h1 : AnalyticAt ℂ (fun w => 2 / sfn w) z := analyticAt_const.div hlin hsne
    have h2 : AnalyticAt ℂ (fun w => entireRem (sfn w)) z := hE_diff.analyticAt z
    exact h1.add h2
  have hord_z₀ : meromorphicOrderAt f z₀ = ((-1 : ℤ) : WithTop ℤ) := by
    rw [meromorphicOrderAt_eq_int_iff (hf_mero z₀)]
    refine ⟨fun z => 2 * I + (z - z₀) * entireRem (sfn z), ?_, ?_, ?_⟩
    · exact analyticAt_const.add
        ((analyticAt_id.sub analyticAt_const).mul (hE_diff.analyticAt z₀))
    · simp [Complex.I_ne_zero]
    · rw [eventually_nhdsWithin_iff]
      refine Eventually.of_forall fun z (hz : z ≠ z₀) => ?_
      have hsub : z - z₀ ≠ 0 := sub_ne_zero.mpr hz
      dsimp only [f]
      rw [h2div z, zpow_neg_one, smul_eq_mul]
      field_simp [hsub]
  have hhasSum : ∀ z : ℂ, 0 < z.im → HasSum (term 2 a z) (f z) := by
    intro z hz
    have hsre : 0 < (sfn z).re := by
      have : (sfn z).re = 1 + z.im := by simp [sfn]
      linarith
    convert complex_series_hasSum hsre using 1
    ext m
    dsimp only [term, a, sfn]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    have hfreq : Real.rpow ((m : ℝ) + 1) (1 / ((2 : ℕ) : ℝ)) = Real.sqrt ((m : ℝ) + 1) := by
      rw [Real.sqrt_eq_rpow]; norm_num
    rw [hfreq, div_mul_eq_mul_div, ← Complex.exp_add]
    congr 2; ring
  have hsimple : ∀ z : ℂ, meromorphicOrderAt f z < 0 →
      meromorphicOrderAt f z = ((-1 : ℤ) : WithTop ℤ) := by
    intro z hz
    by_cases heq : z = z₀
    · exact heq ▸ hord_z₀
    · exact absurd hz (not_lt.mpr (hf_an_ne z heq).meromorphicOrderAt_nonneg)
  have hrays : ∃ rays : Finset ℂ, ∀ z : ℂ, meromorphicOrderAt f z < 0 →
      ∃ ω ∈ rays, ω ≠ 0 ∧ ∃ t : ℝ, 0 ≤ t ∧ z = (t : ℂ) * ω := by
    refine ⟨{z₀}, fun z hz => ?_⟩
    have heq : z = z₀ := by
      by_contra hne
      exact not_lt.mpr (hf_an_ne z hne).meromorphicOrderAt_nonneg hz
    have hz₀_ne : z₀ ≠ 0 := by
      intro h
      have := congr_arg Complex.re h
      simp [z₀] at this
    exact ⟨z₀, Finset.mem_singleton_self z₀, hz₀_ne, 1, zero_le_one, by simp [heq]⟩
  have hpole : meromorphicOrderAt f z₀ < 0 := by
    rw [hord_z₀]
    exact WithTop.coe_lt_coe.mpr (by norm_num)
  have him := H 2 a f (by norm_num) hhasSum hf_mero hsimple hrays z₀ hpole
  have hcalc : (z₀ ^ 2).im = -2 := by
    dsimp only [z₀]
    rw [sq]
    simp
    norm_num
  linarith

set_option linter.hashCommand false in
/--
info: 'Mathoverflow498254.mathoverflow_498254' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms mathoverflow_498254

/-- Sharp-abscissa, polynomial-decay single-ray strengthening of `mathoverflow_498254`: taking
`d = 2` and `a_n = (1 + exp(-(1 + i) √n)) / √n` (`n ≥ 1`), one has `‖a_n‖ ≤ 2 / √n`, exact
half-plane of convergence `{z ∈ ℂ | 0 < z.im}` (the series converges on `{0 < z.im}` and diverges
at every point of `{z.im < 0}`), and meromorphic continuation to `ℂ` whose poles are simple and
equal to `{0, 1 - i}` — still contained in the single ray `ℝ_{≥ 0} · (1 - i)` — while
`Im((1 - i)²) ≠ 0`. -/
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
  let z₀ : ℂ := 1 - I
  let s₀ : ℂ → ℂ := fun z => -I * z
  let s₁ : ℂ → ℂ := fun z => (1 + I) - I * z
  let a : ℕ → ℂ := fun n =>
    if n = 0 then 0
    else (1 + Complex.exp (-(1 + I) * (Real.sqrt (n : ℝ) : ℂ))) / (Real.sqrt (n : ℝ) : ℂ)
  let f : ℂ → ℂ := fun z =>
    (2 / s₀ z + entireRem (s₀ z)) + (2 / s₁ z + entireRem (s₁ z))
  have hz₀_ne : z₀ ≠ 0 := fun h => by
    have := congr_arg Complex.re h; simp [z₀] at this
  have hs₁_eq : ∀ z : ℂ, s₁ z = -I * (z - z₀) := by
    intro z; dsimp only [s₁, z₀]; ring_nf; simp; ring
  have hinvI : (-I : ℂ)⁻¹ = I := inv_eq_of_mul_eq_one_right (by simp)
  have h2s₀ : ∀ z : ℂ, 2 / s₀ z = (2 * I) * z⁻¹ := by
    intro z; dsimp only [s₀]; rw [div_eq_mul_inv, mul_inv, hinvI]; ring
  have h2s₁ : ∀ z : ℂ, 2 / s₁ z = (2 * I) * (z - z₀)⁻¹ := by
    intro z; rw [hs₁_eq z, div_eq_mul_inv, mul_inv, hinvI]; ring
  have hE₀ : Differentiable ℂ (fun z => entireRem (s₀ z)) :=
    differentiable_entireRem.comp (differentiable_id.const_mul (-I))
  have hE₁ : Differentiable ℂ (fun z => entireRem (s₁ z)) :=
    differentiable_entireRem.comp
      ((differentiable_const (1 + I)).sub (differentiable_id.const_mul I))
  have habound : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ 2 / Real.sqrt (n : ℝ) := by
    intro n hn
    have hne : n ≠ 0 := by omega
    have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < n by omega))
    simp only [a, hne, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsq]
    refine div_le_div_of_nonneg_right ?_ hsq.le
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, Complex.norm_exp]
    have hexp : Complex.re (-(1 + I) * (Real.sqrt (n : ℝ) : ℂ)) = -Real.sqrt (n : ℝ) := by simp
    have hle1 : Real.exp (-Real.sqrt (n : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [hexp]; linarith
  have hconv : ∀ z : ℂ, 0 < z.im → HasSum (term 2 a z) (f z) := by
    intro z hz
    have hre₀ : 0 < (s₀ z).re := by simpa [s₀] using hz
    have hre₁ : 0 < (s₁ z).re := by
      have : (s₁ z).re = 1 + z.im := by simp [s₁]
      linarith
    convert (complex_series_hasSum hre₀).add (complex_series_hasSum hre₁) using 1
    ext m
    dsimp only [term, a, s₀, s₁]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    have hfreq : Real.rpow ((m : ℝ) + 1) (1 / ((2 : ℕ) : ℝ)) = Real.sqrt ((m : ℝ) + 1) := by
      rw [Real.sqrt_eq_rpow]; norm_num
    rw [hfreq, add_div, add_mul, one_div_mul_eq_div, div_mul_eq_mul_div, ← Complex.exp_add]
    congr 1
    · congr 2; ring
    · congr 2; ring
  have hdiv : ∀ z : ℂ, z.im < 0 → ¬ Summable (term 2 a z) := by
    intro z hz hsum
    let δ : ℝ := -z.im
    have hδ : 0 < δ := neg_pos.mpr hz
    let c : ℝ := (1 - Real.exp (-1)) * δ
    have hc : 0 < c := mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))) hδ
    have hge : ∀ m : ℕ, c ≤ ‖term 2 a z m‖ := by
      intro m
      let r : ℝ := Real.sqrt ((m : ℝ) + 1)
      have hr1 : 1 ≤ r := Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])
      have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr1
      have hfreq : Real.rpow ((m : ℝ) + 1) (1 / ((2 : ℕ) : ℝ)) = r := by
        dsimp only [r]; rw [Real.sqrt_eq_rpow]; norm_num
      have htnorm : ‖term 2 a z m‖ =
          ‖(1 : ℂ) + Complex.exp (-(1 + I) * (r : ℂ))‖ / r * Real.exp (δ * r) := by
        dsimp only [term, a]
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one, hfreq]
        rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
          Complex.norm_exp]
        have hre : (I * (r : ℂ) * z).re = δ * r := by
          dsimp only [δ]; simp; ring
        rw [hre]
      have hnum : 1 - Real.exp (-1) ≤ ‖(1 : ℂ) + Complex.exp (-(1 + I) * (r : ℂ))‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (-Complex.exp (-(1 + I) * (r : ℂ)))
        simp only [sub_neg_eq_add, norm_one, norm_neg, Complex.norm_exp] at htri
        have hre : (-(1 + I) * (r : ℂ)).re = -r := by simp
        rw [hre] at htri
        have hexp : Real.exp (-r) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
        linarith
      have hexp_ge : δ * r ≤ Real.exp (δ * r) := by linarith [Real.add_one_le_exp (δ * r)]
      rw [htnorm]
      calc c = (1 - Real.exp (-1)) / r * (δ * r) := by dsimp only [c]; field_simp [hr0.ne']
        _ ≤ ‖(1 : ℂ) + Complex.exp (-(1 + I) * (r : ℂ))‖ / r * Real.exp (δ * r) := by
            refine mul_le_mul (div_le_div_of_nonneg_right hnum hr0.le) hexp_ge
              (by positivity) (by positivity)
    have htend : Tendsto (fun m : ℕ => ‖term 2 a z m‖) atTop (𝓝 0) := by
      simpa using hsum.tendsto_atTop_zero.norm
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) c hc
    have hlt : ‖term 2 a z N‖ < c := by
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN N le_rfl
    linarith [hge N]
  have hf_mero : Meromorphic f := by
    intro z
    have hm₀ : MeromorphicAt (fun w : ℂ => 2 / s₀ w) z := by
      simp_rw [h2s₀]
      exact (MeromorphicAt.const (2 * I) z).mul (MeromorphicAt.id z).inv
    have hm₁ : MeromorphicAt (fun w : ℂ => 2 / s₁ w) z := by
      simp_rw [h2s₁]
      exact (MeromorphicAt.const (2 * I) z).mul ((MeromorphicAt.id z).sub (.const z₀ z)).inv
    exact (hm₀.add (hE₀.analyticAt z).meromorphicAt).add
      (hm₁.add (hE₁.analyticAt z).meromorphicAt)
  have hf_an : ∀ z : ℂ, z ≠ 0 → z ≠ z₀ → AnalyticAt ℂ f z := by
    intro z h0 h1
    have hs₀ne : s₀ z ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) h0
    have hs₁ne : s₁ z ≠ 0 := by
      rw [hs₁_eq z]; exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (sub_ne_zero.mpr h1)
    exact ((analyticAt_const.div (analyticAt_const.mul analyticAt_id) hs₀ne).add
      (hE₀.analyticAt z)).add
      ((analyticAt_const.div
        (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) hs₁ne).add
        (hE₁.analyticAt z))
  have hord_0 : meromorphicOrderAt f 0 = ((-1 : ℤ) : WithTop ℤ) := by
    rw [meromorphicOrderAt_eq_int_iff (hf_mero 0)]
    let reg₀ : ℂ → ℂ := fun z => entireRem (s₀ z) + (2 / s₁ z + entireRem (s₁ z))
    have hreg₀ : AnalyticAt ℂ reg₀ 0 := by
      have hs₁0 : s₁ 0 ≠ 0 := by
        rw [hs₁_eq 0]
        exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (by simpa using hz₀_ne)
      exact (hE₀.analyticAt 0).add
        ((analyticAt_const.div
          (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) hs₁0).add
          (hE₁.analyticAt 0))
    refine ⟨fun z => 2 * I + z * reg₀ z,
      analyticAt_const.add (analyticAt_id.mul hreg₀), by simp [Complex.I_ne_zero], ?_⟩
    rw [eventually_nhdsWithin_iff]
    refine Eventually.of_forall fun z (hz : z ≠ 0) => ?_
    simp only [f, reg₀, sub_zero, h2s₀ z, zpow_neg_one, smul_eq_mul]
    field_simp [hz]; ring
  have hord_z₀ : meromorphicOrderAt f z₀ = ((-1 : ℤ) : WithTop ℤ) := by
    rw [meromorphicOrderAt_eq_int_iff (hf_mero z₀)]
    let reg₁ : ℂ → ℂ := fun z => (2 / s₀ z + entireRem (s₀ z)) + entireRem (s₁ z)
    have hreg₁ : AnalyticAt ℂ reg₁ z₀ := by
      have hs₀1 : s₀ z₀ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hz₀_ne
      exact ((analyticAt_const.div (analyticAt_const.mul analyticAt_id) hs₀1).add
        (hE₀.analyticAt z₀)).add (hE₁.analyticAt z₀)
    refine ⟨fun z => 2 * I + (z - z₀) * reg₁ z,
      analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul hreg₁),
      by simp [Complex.I_ne_zero], ?_⟩
    rw [eventually_nhdsWithin_iff]
    refine Eventually.of_forall fun z (hz : z ≠ z₀) => ?_
    have hsub : z - z₀ ≠ 0 := sub_ne_zero.mpr hz
    simp only [f, reg₁, h2s₁ z, zpow_neg_one, smul_eq_mul]
    field_simp [hsub]; ring
  have hpoles : ∀ z : ℂ, meromorphicOrderAt f z < 0 ↔ z = 0 ∨ z = z₀ := by
    intro z
    constructor
    · intro hz
      by_contra h
      push Not at h
      exact not_lt.mpr (hf_an z h.1 h.2).meromorphicOrderAt_nonneg hz
    · rintro (rfl | rfl)
      · rw [hord_0]; exact WithTop.coe_lt_coe.mpr (by norm_num)
      · rw [hord_z₀]; exact WithTop.coe_lt_coe.mpr (by norm_num)
  refine ⟨a, f, habound, hconv, hdiv, hf_mero, ?_, hpoles, ?_,
    (hpoles z₀).mpr (Or.inr rfl), ?_⟩
  · intro z hz
    rcases (hpoles z).mp hz with rfl | rfl
    · exact hord_0
    · exact hord_z₀
  · intro z hz
    rcases (hpoles z).mp hz with rfl | rfl
    · exact ⟨z₀, Finset.mem_singleton_self z₀, hz₀_ne, 0, le_rfl, by simp⟩
    · exact ⟨z₀, Finset.mem_singleton_self z₀, hz₀_ne, 1, zero_le_one, by simp⟩
  · have : (z₀ ^ 2).im = -2 := by dsimp only [z₀]; rw [sq]; simp; norm_num
    linarith

set_option linter.hashCommand false in
/--
info: 'Mathoverflow498254.mathoverflow_498254_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms mathoverflow_498254_sharp

/-- Positive `d = 1` half of the dichotomy in MathOverflow 498254: if `∑_{n ≥ 1} a_n exp(i n z)`
(`Im z > 0`) extends to a meromorphic function `f` on `ℂ` whose poles (of arbitrary order) lie on
finitely many rays from the origin, then every pole `z` of `f` lies on the real axis
(`Im(z^1) = 0`), by `2π`-periodicity and pigeonhole across horizontal translates. -/
theorem mathoverflow_498254_d_eq_one (a : ℕ → ℂ) (f : ℂ → ℂ)
    (hsum : ∀ z : ℂ, 0 < z.im → HasSum (term 1 a z) (f z))
    (hf : Meromorphic f)
    (hrays : ∃ rays : Finset ℂ, ∀ z : ℂ, meromorphicOrderAt f z < 0 →
      ∃ ω ∈ rays, ω ≠ 0 ∧ ∃ t : ℝ, 0 ≤ t ∧ z = (t : ℂ) * ω) :
    ∀ z : ℂ, meromorphicOrderAt f z < 0 → (z ^ 1).im = 0 := by
  let P : ℂ := ((2 * Real.pi : ℝ) : ℂ)
  have hP_im : P.im = 0 := Complex.ofReal_im _
  have hP_re : 0 < P.re := by
    have : P.re = 2 * Real.pi := Complex.ofReal_re _
    rw [this]; exact mul_pos (by norm_num) Real.pi_pos
  -- Step 1: `g(z) = f(z + 2π) - f(z)` vanishes on `{0 < Im z}`, hence `meromorphicOrderAt g = ⊤`.
  let shift : ℂ → ℂ := fun z => z + P
  have hshift_an : ∀ z : ℂ, AnalyticAt ℂ shift z :=
    fun _ => analyticAt_id.add analyticAt_const
  let g : ℂ → ℂ := fun z => f (z + P) - f z
  have hfP : Meromorphic (fun z => f (z + P)) := fun z =>
    (hf (shift z)).comp_analyticAt (hshift_an z)
  have hg : MeromorphicOn g univ := fun z _ => (hfP z).sub (hf z)
  have hg_uhp : ∀ z : ℂ, 0 < z.im → g z = 0 := by
    intro z hz
    have hzP : 0 < (z + P).im := by simp [hP_im, hz]
    have hper : term 1 a (z + P) = term 1 a z := by
      ext m
      dsimp only [term, P]
      have hfreq : Real.rpow ((m : ℝ) + 1) (1 / ((1 : ℕ) : ℝ)) = (m : ℝ) + 1 := by simp
      rw [hfreq]
      congr 1
      have harg : I * (((m : ℝ) + 1 : ℝ) : ℂ) * (z + ((2 * Real.pi : ℝ) : ℂ)) =
          I * (((m : ℝ) + 1 : ℝ) : ℂ) * z + ((m + 1 : ℕ) : ℂ) * (2 * ↑Real.pi * I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    exact sub_eq_zero.mpr ((hper ▸ hsum (z + P) hzP).unique (hsum z hz))
  have hclopen := hg.isClopen_setOfPred_meromorphicOrderAt_eq_top
  have hI_mem : (⟨I, trivial⟩ : (univ : Set ℂ)) ∈
      {u : (univ : Set ℂ) | meromorphicOrderAt g u = ⊤} := by
    change meromorphicOrderAt g I = ⊤
    rw [meromorphicOrderAt_eq_top_iff]
    have hopen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
    exact eventually_nhdsWithin_of_eventually_nhds
      (Filter.mem_of_superset (hopen.mem_nhds (by simp : (0 : ℝ) < I.im)) fun w hw => hg_uhp w hw)
  have hall_top : ∀ z : ℂ, meromorphicOrderAt g z = ⊤ := by
    have : PreconnectedSpace (univ : Set ℂ) := Subtype.preconnectedSpace isPreconnected_univ
    have huniv := hclopen.eq_univ ⟨⟨I, trivial⟩, hI_mem⟩
    intro z
    have hmem : (⟨z, trivial⟩ : (univ : Set ℂ)) ∈
        {u : (univ : Set ℂ) | meromorphicOrderAt g u = ⊤} := huniv ▸ mem_univ _
    exact hmem
  -- Step 2: `meromorphicOrderAt f (z + 2π) = meromorphicOrderAt f z` for all `z ∈ ℂ`.
  have hord_shift : ∀ z : ℂ, meromorphicOrderAt f (z + P) = meromorphicOrderAt f z := by
    intro z
    have hfg : (fun w => f (w + P)) =ᶠ[𝓝[≠] z] f := by
      have hz0 := (meromorphicOrderAt_eq_top_iff).mp (hall_top z)
      exact hz0.mono fun w hw => sub_eq_zero.mp hw
    rw [← meromorphicOrderAt_congr hfg]
    symm
    by_cases htop : meromorphicOrderAt f (z + P) = ⊤
    · rw [htop, meromorphicOrderAt_eq_top_iff]
      have h0 := (meromorphicOrderAt_eq_top_iff).mp htop
      rw [eventually_nhdsWithin_iff] at h0 ⊢
      have hcont : ContinuousAt (fun w : ℂ => w + P) z := continuousAt_id.add continuousAt_const
      exact (hcont.eventually h0).mono fun w hw hne =>
        hw (fun h => hne (add_right_cancel h))
    · lift meromorphicOrderAt f (z + P) to ℤ using htop with n hn
      rw [meromorphicOrderAt_eq_int_iff (hfP z)]
      obtain ⟨h, hh_an, hh_ne, hh_eq⟩ := (meromorphicOrderAt_eq_int_iff (hf (z + P))).mp hn.symm
      refine ⟨h ∘ shift, (show AnalyticAt ℂ h (shift z) from hh_an).comp (hshift_an z),
        hh_ne, ?_⟩
      rw [eventually_nhdsWithin_iff] at hh_eq ⊢
      have hcont : ContinuousAt (fun w : ℂ => w + P) z := continuousAt_id.add continuousAt_const
      refine (hcont.eventually hh_eq).mono fun w hw hne => ?_
      have hne' : w + P ≠ z + P := fun hc => hne (add_right_cancel hc)
      simpa [add_sub_add_right_eq_sub] using hw hne'
  -- Step 3: Pigeonhole on `z + k · 2π` (`0 ≤ k ≤ rays.card`) forces `z.im = 0`.
  obtain ⟨rays, hrays⟩ := hrays
  intro z hz
  rw [pow_one]
  by_contra him
  have hpole_k : ∀ k : ℕ, meromorphicOrderAt f (z + (k : ℂ) * P) < 0 := by
    intro k
    induction k with
    | zero => simpa using hz
    | succ k ih =>
      have hrew : z + ((k + 1 : ℕ) : ℂ) * P = (z + (k : ℂ) * P) + P := by push_cast; ring
      rwa [hrew, hord_shift]
  have hchoose : ∀ k : ℕ, ∃ ω ∈ rays, ω ≠ 0 ∧ ∃ t : ℝ, 0 ≤ t ∧ z + (k : ℂ) * P = (t : ℂ) * ω :=
    fun k => hrays (z + (k : ℂ) * P) (hpole_k k)
  choose ω hω_mem _ t _ ht_eq using hchoose
  let S : Finset ℕ := Finset.range (rays.card + 1)
  have hcard : rays.card < S.card := by simp [S]
  obtain ⟨k₁, _, k₂, _, hkne, hωeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (fun k _ => hω_mem k)
  have him_k : ∀ k : ℕ, t k * (ω k).im = z.im := by
    intro k
    have := congr_arg Complex.im (ht_eq k)
    simpa [hP_im] using this.symm
  have h1 := him_k k₁
  have h2 := him_k k₂
  rw [hωeq] at h1
  have hω_im : (ω k₂).im ≠ 0 := fun h0 => him (by rw [← h2, h0, mul_zero])
  have hteq : t k₁ = t k₂ := mul_right_cancel₀ hω_im (h1.trans h2.symm)
  have hzeq : z + (k₁ : ℂ) * P = z + (k₂ : ℂ) * P := by
    rw [ht_eq k₁, ht_eq k₂, hteq, hωeq]
  have hre := congr_arg Complex.re (add_left_cancel hzeq)
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] at hre
  have hkeq : (k₁ : ℝ) = (k₂ : ℝ) := mul_right_cancel₀ hP_re.ne' hre
  exact hkne (Nat.cast_injective hkeq)

set_option linter.hashCommand false in
/--
info: 'Mathoverflow498254.mathoverflow_498254_d_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms mathoverflow_498254_d_eq_one

end Mathoverflow498254
