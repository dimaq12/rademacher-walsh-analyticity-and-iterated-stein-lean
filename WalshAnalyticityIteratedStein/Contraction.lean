import WalshAnalyticityIteratedStein.RealTime
import WalshAnalyticityIteratedStein.SymbolBounds

/-!
# The contraction principle and the bounds for the lifted Walsh semigroup

Coefficients of modulus at most one act on random sums with real signs with norm at most `2`, and with norm
at most `1` if they are real. The second part verifies the hypotheses of `SymbolBounds` for the lifted
semigroup.
-/

open Finset
open scoped ENNReal

namespace WalshAnalyticityIteratedStein

/-! ### Convex representation of real coefficients -/

section
variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The density of the product measure on the signs with the means `c j`. -/
noncomputable def rieszWeight (c : J → ℝ) (η : J → Bool) : ℝ := ∏ i, (1 + sgn (η i) * c i)

omit [DecidableEq J] in
theorem rieszWeight_nonneg {c : J → ℝ} (hc : ∀ j, |c j| ≤ 1) (η : J → Bool) : 0 ≤ rieszWeight c η :=
  prod_nonneg fun i _ => by
    have h := abs_le.mp (hc i)
    cases η i <;> simp only [sgn_true, sgn_false] <;> linarith

omit [DecidableEq J] in
theorem rieszWeight_eq (c : J → ℝ) (η : J → Bool) :
    rieszWeight c η = ∑ A : Finset J, (∏ i ∈ A, c i) * walsh A η := by
  rw [rieszWeight, prod_one_add, powerset_univ]
  exact sum_congr rfl fun A _ => by rw [prod_mul_distrib, walsh, mul_comm]

theorem mean_rieszWeight (c : J → ℝ) : mean (rieszWeight c) = 1 := by
  have h : rieszWeight c = fun η => ∑ A : Finset J, (∏ i ∈ A, c i) * walsh A η := funext (rieszWeight_eq c)
  rw [h, mean_sum]
  simp only [mean_mul]
  have : ∀ A : Finset J, mean (fun η => walsh A η) = if A = ∅ then 1 else 0 := mean_walsh
  simp [this]

theorem mean_rieszWeight_mul_sgn (c : J → ℝ) (j : J) :
    (mean fun η => rieszWeight c η * sgn (η j)) = c j := by
  have h : ∀ η, rieszWeight c η * sgn (η j) =
      ∑ A : Finset J, (∏ i ∈ A, c i) * (walsh A η * walsh {j} η) := fun η => by
    rw [rieszWeight_eq, sum_mul]
    exact sum_congr rfl fun A _ => by rw [walsh_singleton, mul_assoc]
  simp only [h]
  rw [mean_sum]
  simp only [mean_mul, mean_walsh_mul_walsh]
  simp

end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {J : Type*} [Fintype J] [DecidableEq J] {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X] {p : ℝ}

theorem tupleMult_fst (c : J → ℂ) (f : J → (ι → Bool) → X) :
    tupleMult ι J X (fun a => c a.1) f = fun j => c j • f j := by
  funext j
  rw [tupleMult_apply]
  have h : (fun _ : Finset ι => c j) = c j • (1 : Finset ι → ℂ) := by
    funext A
    simp
  change mult (fun _ => c j) (f j) = _
  rw [h, mult_smul_left, mult_one]

theorem symbolBound_sgn [Fact (1 ≤ ENNReal.ofReal p)] (hp : 0 < p) (η : J → Bool) :
    SymbolBound (tupleMult ι J X) (randomSum p ι J X) (fun a => ((sgn (η a.1) : ℝ) : ℂ)) 1 := fun f => by
  refine (radMoment_le_iff hp zero_le_one _ _).mp ?_
  rw [Real.one_rpow, one_mul, tupleMult_fst fun j => ((sgn (η j) : ℝ) : ℂ)]
  refine le_of_eq ((congrArg (radMoment p) ?_).trans (radMoment_sgn η f))
  funext j x
  exact Complex.coe_smul _ _

/-- **The contraction principle**, real coefficients. -/
theorem symbolBound_real [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 ≤ p) {c : J → ℝ} (hc : ∀ j, |c j| ≤ 1) :
    SymbolBound (tupleMult ι J X) (randomSum p ι J X) (fun a => ((c a.1 : ℝ) : ℂ)) 1 := fun f => by
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (Fintype.card (J → Bool) : ℝ)⁻¹ := ⟨_, rfl⟩
  have h : (fun a : J × Finset ι => ((c a.1 : ℝ) : ℂ)) =
      ∑ η : J → Bool, ((N * rieszWeight c η : ℝ) : ℂ) • fun a : J × Finset ι => ((sgn (η a.1) : ℝ) : ℂ) := by
    funext a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← mean_rieszWeight_mul_sgn c a.1, mean, smul_eq_mul, ← hN, mul_sum, Complex.ofReal_sum]
    refine sum_congr rfl fun η _ => ?_
    push_cast
    ring
  have h0 : ∀ η, 0 ≤ N * rieszWeight c η := fun η => mul_nonneg (by rw [hN]; positivity) (rieszWeight_nonneg hc η)
  have h1 : ∑ η, N * rieszWeight c η = 1 := by
    rw [← mul_sum, hN]
    exact mean_rieszWeight c
  rw [h]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  refine (norm_sum_weights_le h0 _).trans ?_
  calc _ ≤ ∑ η, N * rieszWeight c η * (1 * ‖randomSum p ι J X f‖) :=
        sum_le_sum fun η _ => mul_le_mul_of_nonneg_left (symbolBound_sgn (by linarith) η f) (h0 η)
    _ = _ := by rw [← sum_mul, h1, one_mul]

/-- **The contraction principle**, complex coefficients. -/
theorem symbolBound_complex [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 ≤ p) {c : J → ℂ} (hc : ∀ j, ‖c j‖ ≤ 1) :
    SymbolBound (tupleMult ι J X) (randomSum p ι J X) (fun a => c a.1) 2 := by
  have h1 := symbolBound_real (ι := ι) (X := X) hp (c := fun j => (c j).re)
    fun j => (Complex.abs_re_le_norm _).trans (hc j)
  have h2 := (symbolBound_real (ι := ι) (X := X) hp (c := fun j => (c j).im)
    fun j => (Complex.abs_im_le_norm _).trans (hc j)).smul Complex.I
  have h3 := h1.add h2
  have e : ((fun a : J × Finset ι => (((c a.1).re : ℝ) : ℂ)) +
      Complex.I • fun a : J × Finset ι => (((c a.1).im : ℝ) : ℂ)) = fun a => c a.1 := by
    funext a
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm]
    exact Complex.re_add_im _
  rw [e] at h3
  refine h3.mono ?_
  rw [Complex.norm_I]
  norm_num

/-- Coefficients of modulus at most `M`. -/
theorem symbolBound_coeff [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 ≤ p) {c : J → ℂ} {M : ℝ} (hM : 0 < M) (hc : ∀ j, ‖c j‖ ≤ M) :
    SymbolBound (tupleMult ι J X) (randomSum p ι J X) (fun a => c a.1) (2 * M) := by
  have h := (symbolBound_complex (ι := ι) (X := X) hp (c := fun j => (M : ℂ)⁻¹ * c j) fun j => by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM.le, inv_mul_le_iff₀ hM, mul_one]
    exact hc j).smul (M : ℂ)
  have e : ((M : ℂ) • fun a : J × Finset ι => (M : ℂ)⁻¹ * c a.1) = fun a => c a.1 := by
    funext a
    have : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.ne'
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ this, one_mul]
  rw [e, Complex.norm_real, Real.norm_of_nonneg hM.le, mul_comm] at h
  exact h

end

/-- **The lifted Walsh semigroup satisfies the two bounds**, with constants that depend on `p` and `K` only. -/
theorem exists_semigroupBounds {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X], SteinBound p X K →
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (J : Type) [Fintype J] [DecidableEq J] (t : J → ℝ),
        (∀ j, 0 ≤ t j) → SemigroupBounds (tupleMult ι J X) (randomSum p ι J X)
          (fun a : J × Finset ι => t a.1 * #a.2) K C := by
  obtain ⟨C, hC, h⟩ := exists_lower_bound hp K hK
  refine ⟨C, hC, fun X _ _ hS ι _ _ J _ _ t ht => ?_⟩
  have e : ∀ (s : ℝ) (a : J × Finset ι),
      Complex.exp (-(s * (t a.1 * #a.2) : ℝ)) = ((Real.exp (-(s * t a.1)) ^ #a.2 : ℝ) : ℂ) := fun s a => by
    rw [← Real.exp_nat_mul, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have h0 : ∀ s : ℝ, ∀ j, 0 ≤ Real.exp (-(s * t j)) := fun s j => (Real.exp_pos _).le
  have h1 : ∀ s : ℝ, 0 ≤ s → ∀ j, Real.exp (-(s * t j)) ≤ 1 := fun s hs j =>
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs (ht j)))
  refine ⟨fun a => mul_nonneg (ht _) (Nat.cast_nonneg _), fun s hs => ?_, fun s hs r hr0 hr1 f => ?_⟩
  · have h2 := hS.realTime (ι := ι) hp.le hK (fun j => Real.exp (-(s * t j))) (h0 s) (h1 s hs)
    rw [← funext (e s)] at h2
    exact h2
  · have h2 := h X hS ι J (fun j => Real.exp (-(s * t j))) (h0 s) (h1 s hs) r hr0 hr1 f
    have h3 : (fun a : J × Finset ι => (1 : ℂ) + ((r * Real.exp (-(s * t a.1)) ^ #a.2 : ℝ) : ℂ)) =
        fun a => 1 + r * Complex.exp (-(s * (t a.1 * #a.2) : ℝ)) := funext fun a => by rw [e, Complex.ofReal_mul]
    rw [h3] at h2
    exact h2

end WalshAnalyticityIteratedStein
