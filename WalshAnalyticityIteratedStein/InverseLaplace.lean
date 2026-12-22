import Mathlib

/-!
# The inverse Laplace transform of `s ^ (n + 1) e^{-a s}` on a vertical line

The scalar identity `integral_cexp_mul_I_div_pow` is proved by Fourier inversion. This module is taken over
from the author's repository
<https://github.com/dimaq12/cosine-norm-gap-and-pisier-semigroup-lean>.
-/

open Finset MeasureTheory Set Filter Nat
open scoped Topology FourierTransform RealInnerProductSpace

namespace WalshAnalyticityIteratedStein

/-! ### The elementary Laplace–Gamma integral -/

private lemma neg_mul_ofReal_re' (w : ℂ) (s : ℝ) : (-(w * (s : ℂ))).re = -w.re * s := by
  simp [Complex.mul_re]

private lemma hasDerivAt_ofReal' (s : ℝ) : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 s := by
  simpa using! (hasDerivAt_id s).ofReal_comp

private lemma tendsto_cpow_mul_cexp {w : ℂ} (hw : 0 < w.re) (k : ℕ) :
    Tendsto (fun s : ℝ => (s : ℂ) ^ k * Complex.exp (-(w * s))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) w.re hw).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs,
    Complex.norm_exp, neg_mul_ofReal_re', Real.rpow_natCast]

private lemma hasDerivAt_cexp_neg (w : ℂ) (s : ℝ) :
    HasDerivAt (fun u : ℝ => Complex.exp (-(w * u))) (Complex.exp (-(w * s)) * (-w)) s := by
  have h1 : HasDerivAt (fun u : ℝ => -(w * (u : ℂ))) (-w) s := by
    simpa using! ((hasDerivAt_ofReal' s).const_mul w).neg
  simpa using! h1.cexp

private lemma exists_antideriv {w : ℂ} (hw : 0 < w.re) (q : ℕ) :
    ∃ F : ℝ → ℂ,
      (∀ s : ℝ, HasDerivAt F ((s : ℂ) ^ q * Complex.exp (-(w * s))) s)
        ∧ F 0 = -((q ! : ℂ) / w ^ (q + 1))
        ∧ Tendsto F atTop (𝓝 0) := by
  have hw0 : w ≠ 0 := by
    intro h
    rw [h] at hw
    simp at hw
  induction q with
  | zero =>
    refine ⟨fun s => -(Complex.exp (-(w * s)) / w), fun s => ?_, ?_, ?_⟩
    · have h := ((hasDerivAt_cexp_neg w s).div_const w).neg
      convert h using 1
      field_simp
    · simp
    · simpa using ((tendsto_cpow_mul_cexp hw 0).div_const w).neg
  | succ q ih =>
    obtain ⟨F, hd, h0, hinf⟩ := ih
    refine ⟨fun s => -((s : ℂ) ^ (q + 1) * Complex.exp (-(w * s)) / w)
        + ((q + 1 : ℂ) / w) * F s, fun s => ?_, ?_, ?_⟩
    · have hp : HasDerivAt (fun u : ℝ => (u : ℂ) ^ (q + 1)) (((q : ℂ) + 1) * (s : ℂ) ^ q) s := by
        simpa using! (hasDerivAt_ofReal' s).pow (q + 1)
      have hm := hp.mul (hasDerivAt_cexp_neg w s)
      have h1 := (hm.div_const w).neg
      have h2 := (hd s).const_mul ((q + 1 : ℂ) / w)
      have h3 := h1.add h2
      convert h3 using 1
      field_simp
      ring
    · show -(((0 : ℝ) : ℂ) ^ (q + 1) * Complex.exp (-(w * ((0 : ℝ) : ℂ))) / w)
          + ((q + 1 : ℂ) / w) * F 0 = -((((q + 1)! : ℕ) : ℂ) / w ^ (q + 1 + 1))
      rw [h0, Nat.factorial_succ]
      have hz : ((0 : ℝ) : ℂ) ^ (q + 1) = 0 := by
        rw [Complex.ofReal_zero]
        exact zero_pow (Nat.succ_ne_zero q)
      rw [hz]
      push_cast
      field_simp
      ring
    · have t1 : Tendsto (fun s : ℝ => -((s : ℂ) ^ (q + 1) * Complex.exp (-(w * s)) / w))
          atTop (𝓝 0) := by
        simpa using ((tendsto_cpow_mul_cexp hw (q + 1)).div_const w).neg
      have t2 : Tendsto (fun s : ℝ => ((q + 1 : ℂ) / w) * F s) atTop (𝓝 0) := by
        simpa using hinf.const_mul ((q + 1 : ℂ) / w)
      simpa using t1.add t2

/-- The one-sided power-times-exponential function is integrable on the positive half-line. -/
theorem integrableOn_pow_mul_cexp {w : ℂ} (hw : 0 < w.re) (q : ℕ) :
    IntegrableOn (fun s : ℝ => (s : ℂ) ^ q * Complex.exp (-(w * s))) (Ioi 0) := by
  have hb : IntegrableOn (fun x : ℝ => x ^ (q : ℝ) * Real.exp (-w.re * x)) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (q : ℝ)) (b := w.re)
      (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg q)) one_pos hw
    simpa using h
  refine Integrable.mono' hb (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs,
    Complex.norm_exp, neg_mul_ofReal_re', Real.rpow_natCast]

/-- **The elementary Laplace–Gamma integral.** For every complex `w` in the open right half-plane
and every natural number `q`,
`∫_0^∞ s ^ q exp (-w s) ds = q ! / w ^ (q + 1)`. -/
theorem integral_pow_mul_cexp {w : ℂ} (hw : 0 < w.re) (q : ℕ) :
    (∫ s in Ioi (0 : ℝ), (s : ℂ) ^ q * Complex.exp (-(w * s))) = (q ! : ℂ) / w ^ (q + 1) := by
  obtain ⟨F, hd, h0, hinf⟩ := exists_antideriv hw q
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hd x) (integrableOn_pow_mul_cexp hw q)
    hinf, h0, sub_neg_eq_add, zero_add]

/-! ### Elementary quadratic integrals -/

private lemma norm_ofReal_add_mul_I_sq (a b : ℝ) :
    ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    sub_zero, zero_add, add_zero]
  ring

private lemma integrable_inv_sq_add_mul_sq {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0) :
    Integrable (fun x : ℝ => (a ^ 2 + (b * x) ^ 2)⁻¹) := by
  have hba : b / a ≠ 0 := div_ne_zero hb ha.ne'
  refine ((integrable_inv_one_add_mul_sq hba).const_mul (a ^ 2)⁻¹).congr ?_
  filter_upwards with x
  have : a ^ 2 + (b * x) ^ 2 = a ^ 2 * (1 + (b / a * x) ^ 2) := by
    field_simp
  rw [this, mul_inv]

private lemma integral_inv_sq_add_sq {c : ℝ} (hc : 0 < c) :
    (∫ x : ℝ, (c ^ 2 + x ^ 2)⁻¹) = Real.pi / c := by
  have h : ∀ x : ℝ, (c ^ 2 + x ^ 2)⁻¹ = (c ^ 2)⁻¹ * (1 + (c⁻¹ * x) ^ 2)⁻¹ := by
    intro x
    have : c ^ 2 + x ^ 2 = c ^ 2 * (1 + (c⁻¹ * x) ^ 2) := by
      field_simp
    rw [this, mul_inv]
  simp_rw [h]
  rw [integral_const_mul, integral_univ_inv_one_add_mul_sq, abs_of_pos (inv_pos.2 hc)]
  field_simp

/-! ### The one-sided power-exponential function and its Fourier transform -/

/-- The one-sided function `s ↦ s ^ (n+1) exp (-a s)`, extended by zero to the negative axis. -/
private noncomputable def oneSided (n : ℕ) (a : ℝ) (s : ℝ) : ℂ :=
  ((max s 0 : ℝ) : ℂ) ^ (n + 1) * Complex.exp (-((a : ℂ) * ((max s 0 : ℝ) : ℂ)))

private lemma oneSided_of_nonpos (n : ℕ) (a : ℝ) {s : ℝ} (hs : s ≤ 0) : oneSided n a s = 0 := by
  rw [oneSided, max_eq_right hs]
  simp

private lemma oneSided_of_pos (n : ℕ) (a : ℝ) {s : ℝ} (hs : 0 < s) :
    oneSided n a s = (s : ℂ) ^ (n + 1) * Complex.exp (-((a : ℂ) * (s : ℂ))) := by
  rw [oneSided, max_eq_left hs.le]

private lemma continuous_oneSided (n : ℕ) (a : ℝ) : Continuous (oneSided n a) := by
  unfold oneSided
  fun_prop

private lemma integrable_oneSided (n : ℕ) {a : ℝ} (ha : 0 < a) : Integrable (oneSided n a) := by
  have hare : (0 : ℝ) < ((a : ℂ)).re := by simpa using ha
  have hIoi : IntegrableOn (oneSided n a) (Ioi 0) := by
    refine (integrableOn_pow_mul_cexp hare (n + 1)).congr_fun ?_ measurableSet_Ioi
    intro s hs
    exact (oneSided_of_pos n a hs).symm
  have hIic : IntegrableOn (oneSided n a) (Iic 0) := by
    refine (integrableOn_zero (μ := volume) (s := Iic (0 : ℝ))).congr_fun ?_ measurableSet_Iic
    intro s hs
    exact (oneSided_of_nonpos n a hs).symm
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

private lemma fourier_oneSided (n : ℕ) {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    𝓕 (oneSided n a) ξ
      = (((n + 1)! : ℕ) : ℂ) / ((a : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) ^ (n + 2) := by
  have hW : (0 : ℝ) < ((a : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I).re := by
    simpa using ha
  rw [Real.fourier_eq']
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) (fun x hx => ?_)]
  · refine Eq.trans (setIntegral_congr_fun (g := fun s : ℝ => (s : ℂ) ^ (n + 1)
        * Complex.exp (-(((a : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) * (s : ℂ))))
        measurableSet_Ioi ?_) (integral_pow_mul_cexp hW (n + 1))
    intro s hs
    dsimp only
    rw [smul_eq_mul, oneSided_of_pos n a hs, mul_comm, mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
    push_cast
    ring
  · rw [oneSided_of_nonpos n a (not_lt.1 hx), smul_zero]

private lemma ofReal_le_norm_ofReal_add_mul_I {a : ℝ} (ha : 0 < a) (b : ℝ) :
    a ≤ ‖(a : ℂ) + (b : ℂ) * Complex.I‖ := by
  have h := norm_ofReal_add_mul_I_sq a b
  nlinarith [norm_nonneg ((a : ℂ) + (b : ℂ) * Complex.I), sq_nonneg b]

private lemma integrable_fourier_oneSided (n : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (𝓕 (oneSided n a)) := by
  have hform : 𝓕 (oneSided n a) = fun ξ : ℝ => (((n + 1)! : ℕ) : ℂ)
      / ((a : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) ^ (n + 2) :=
    funext (fourier_oneSided n ha)
  rw [hform]
  have hbd : Integrable (fun ξ : ℝ =>
      ((((n + 1)! : ℕ) : ℝ) / a ^ n) * (a ^ 2 + (2 * Real.pi * ξ) ^ 2)⁻¹) :=
    (integrable_inv_sq_add_mul_sq ha (by positivity)).const_mul _
  have hne : ∀ ξ : ℝ, ((a : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) ^ (n + 2) ≠ 0 := by
    intro ξ
    refine pow_ne_zero _ fun h => ?_
    have h0 : ((a : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I).re = 0 := by
      rw [h]; simp
    rw [show ((a : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I).re = a by simp] at h0
    exact ha.ne' h0
  have hcont : Continuous (fun ξ : ℝ => (((n + 1)! : ℕ) : ℂ)
      / ((a : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) ^ (n + 2)) := by
    simp only [div_eq_mul_inv]
    exact continuous_const.mul
      (((continuous_const.add ((Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)).mul continuous_const)).pow (n + 2)).inv₀ hne)
  refine Integrable.mono' hbd (Continuous.aestronglyMeasurable hcont) ?_
  filter_upwards with ξ
  have hWa : a ≤ ‖(a : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I‖ :=
    ofReal_le_norm_ofReal_add_mul_I ha _
  have hWsq : ‖(a : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I‖ ^ 2
      = a ^ 2 + (2 * Real.pi * ξ) ^ 2 := norm_ofReal_add_mul_I_sq a _
  have hq : (0 : ℝ) < a ^ 2 + (2 * Real.pi * ξ) ^ 2 := by positivity
  have hlow : a ^ n * (a ^ 2 + (2 * Real.pi * ξ) ^ 2)
      ≤ ‖(a : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I‖ ^ (n + 2) := by
    rw [pow_add, ← hWsq]
    gcongr
  have h5 : (((n + 1)! : ℕ) : ℝ) / a ^ n * (a ^ 2 + (2 * Real.pi * ξ) ^ 2)⁻¹
      = (((n + 1)! : ℕ) : ℝ) / (a ^ n * (a ^ 2 + (2 * Real.pi * ξ) ^ 2)) := by
    field_simp
  rw [norm_div, Complex.norm_natCast, norm_pow, h5]
  gcongr

/-- **The inverse-Laplace identity on a vertical line.** For `a > 0`, `t > 0` and `p = n + 2 ≥ 2`,
`(1 / 2 π) ∫_ℝ exp (i τ t) / (a + i τ) ^ p dτ = t ^ (p - 1) exp (-a t) / (p - 1)!`. -/
theorem integral_cexp_mul_I_div_pow {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (n : ℕ) :
    (∫ τ : ℝ, Complex.exp (((τ * t : ℝ) : ℂ) * Complex.I)
        / ((a : ℂ) + ((τ : ℝ) : ℂ) * Complex.I) ^ (n + 2))
      = (2 * Real.pi / (((n + 1)! : ℕ) : ℂ))
          * ((t : ℂ) ^ (n + 1) * Complex.exp (-((a : ℂ) * (t : ℂ)))) := by
  have hfac : (0 : ℝ) < (((n + 1)! : ℕ) : ℝ) := by positivity
  have hfacC : (((n + 1)! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_pos _).ne'
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  set G : ℝ → ℂ := fun τ => Complex.exp (((τ * t : ℝ) : ℂ) * Complex.I)
      / ((a : ℂ) + ((τ : ℝ) : ℂ) * Complex.I) ^ (n + 2) with hG
  have hinv : 𝓕⁻ (𝓕 (oneSided n a)) t = oneSided n a t :=
    (integrable_oneSided n ha).fourierInv_fourier_eq (integrable_fourier_oneSided n ha)
      (continuous_oneSided n a).continuousAt
  have h1 : 𝓕⁻ (𝓕 (oneSided n a)) t
      = (((n + 1)! : ℕ) : ℂ) * ∫ ξ : ℝ, G (2 * Real.pi * ξ) := by
    rw [Real.fourierInv_eq', ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [fourier_oneSided n ha, smul_eq_mul, hG]
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
    rw [mul_div_assoc', mul_div_assoc', mul_comm]
    congr 2
    push_cast
    ring_nf
  have h2 : (∫ ξ : ℝ, G (2 * Real.pi * ξ)) = (2 * Real.pi)⁻¹ • ∫ τ : ℝ, G τ := by
    rw [Measure.integral_comp_mul_left G (2 * Real.pi), abs_of_pos (inv_pos.2 hpi)]
  rw [h1, h2, oneSided_of_pos n a ht, Complex.real_smul] at hinv
  push_cast at hinv
  have hpi2 : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero]
  rw [← hinv, ← mul_assoc, div_mul_cancel₀ _ hfacC, ← mul_assoc, mul_inv_cancel₀ hpi2, one_mul]

end WalshAnalyticityIteratedStein
