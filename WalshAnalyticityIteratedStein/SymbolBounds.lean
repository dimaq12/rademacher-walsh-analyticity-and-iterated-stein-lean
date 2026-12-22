import WalshAnalyticityIteratedStein.InverseLaplace

/-!
# From a lower bound for `1 + r e^{-s a}` to analyticity

Symbols are complex functions on a finite set `B`. They act on a vector space `V` through an algebra
homomorphism `T`, and `v ↦ ‖ν v‖` is a seminorm on `V`. For a nonnegative symbol `a` it is assumed that the
symbols `e^{-s a}`, `s ≥ 0`, are bounded by `K`, and that `‖ν v‖ ≤ C ‖ν (T (1 + r e^{-s a}) v)‖` for
`0 ≤ r ≤ 1`. This gives bounds, in terms of `K` and `C` only, for the resolvent on the right half-plane, for
`a e^{-a}`, and for `e^{-(1 + w) a}` with small complex `w`. The scheme of proof is that of Pisier. The
contour integral over a sector is replaced by an integral over a vertical line in the right half-plane.
-/

open Finset MeasureTheory Set Filter
open scoped Topology

namespace WalshAnalyticityIteratedStein

section
variable {B : Type*} [Fintype B] [DecidableEq B] {V Z : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] (T : (B → ℂ) →ₐ[ℂ] Module.End ℂ V) (ν : V →ₗ[ℂ] Z)

/-- The symbol `m` acts with norm at most `C` for the seminorm `‖ν ·‖`. -/
def SymbolBound (m : B → ℂ) (C : ℝ) : Prop := ∀ v, ‖ν (T m v)‖ ≤ C * ‖ν v‖

variable {T ν}

omit [Fintype B] [DecidableEq B] in
theorem SymbolBound.mono {m : B → ℂ} {C C' : ℝ} (h : SymbolBound T ν m C) (hC : C ≤ C') : SymbolBound T ν m C' :=
  fun v => (h v).trans (by gcongr)

omit [Fintype B] [DecidableEq B] in
theorem SymbolBound.one : SymbolBound T ν 1 1 := fun v => by rw [map_one, one_apply_eq_self, one_mul]

omit [Fintype B] [DecidableEq B] in
theorem SymbolBound.mul {m m' : B → ℂ} {C C' : ℝ} (h : SymbolBound T ν m C) (h' : SymbolBound T ν m' C')
    (hC : 0 ≤ C) : SymbolBound T ν (m * m') (C * C') := fun v => by
  rw [map_mul, mul_apply_eq_comp, mul_assoc]
  exact (h _).trans (mul_le_mul_of_nonneg_left (h' v) hC)

omit [Fintype B] [DecidableEq B] in
theorem SymbolBound.pow {m : B → ℂ} {C : ℝ} (h : SymbolBound T ν m C) (hC : 0 ≤ C) :
    ∀ n : ℕ, SymbolBound T ν (m ^ n) (C ^ n)
  | 0 => by simpa only [pow_zero] using SymbolBound.one
  | n + 1 => by
    rw [pow_succ, pow_succ]
    exact (h.pow hC n).mul h (pow_nonneg hC n)

omit [Fintype B] [DecidableEq B] in
theorem SymbolBound.add {m m' : B → ℂ} {C C' : ℝ} (h : SymbolBound T ν m C) (h' : SymbolBound T ν m' C') :
    SymbolBound T ν (m + m') (C + C') := fun v => by
  rw [map_add, LinearMap.add_apply, map_add, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h v) (h' v))

omit [Fintype B] [DecidableEq B] in
theorem SymbolBound.smul {m : B → ℂ} {C : ℝ} (h : SymbolBound T ν m C) (c : ℂ) :
    SymbolBound T ν (c • m) (‖c‖ * C) := fun v => by
  rw [map_smul, LinearMap.smul_apply, map_smul, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h v) (norm_nonneg _)

omit [Fintype B] [DecidableEq B] in
theorem SymbolBound.sum {κ : Type*} (s : Finset κ) {m : κ → B → ℂ} {C : κ → ℝ}
    (h : ∀ i ∈ s, SymbolBound T ν (m i) (C i)) : SymbolBound T ν (∑ i ∈ s, m i) (∑ i ∈ s, C i) := fun v => by
  rw [map_sum, LinearMap.sum_apply, map_sum, sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i hi => h i hi v)

/-- The action of a symbol in terms of the components. -/
theorem apply_eq_sum (m : B → ℂ) (v : V) : ν (T m v) = ∑ b, m b • ν (T (Pi.single b 1) v) := by
  have h : m = ∑ b, m b • (Pi.single b 1 : B → ℂ) := by
    funext c
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]

theorem SymbolBound.of_tendsto {m : ℕ → B → ℂ} {m₀ : B → ℂ} {C : ℝ} (h : ∀ n, SymbolBound T ν (m n) C)
    (hm : ∀ b, Tendsto (fun n => m n b) atTop (𝓝 (m₀ b))) : SymbolBound T ν m₀ C := fun v => by
  have h1 : Tendsto (fun n => ν (T (m n) v)) atTop (𝓝 (ν (T m₀ v))) := by
    rw [apply_eq_sum m₀ v]
    exact (tendsto_finsetSum _ fun b _ => (hm b).smul_const _).congr fun n => (apply_eq_sum (m n) v).symm
  exact le_of_tendsto h1.norm (Eventually.of_forall fun n => h n v)

theorem SymbolBound.integral [CompleteSpace Z] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : Ω → B → ℂ} {g : Ω → ℝ} (h : ∀ᵐ s ∂μ, SymbolBound T ν (m s) (g s))
    (hm : ∀ b, Integrable (fun s => m s b) μ) (hg : Integrable g μ) :
    SymbolBound T ν (fun b => ∫ s, m s b ∂μ) (∫ s, g s ∂μ) := fun v => by
  have h1 : ν (T (fun b => ∫ s, m s b ∂μ) v) = ∫ s, ν (T (m s) v) ∂μ := by
    rw [apply_eq_sum, integral_congr_ae (Eventually.of_forall fun s => apply_eq_sum (m s) v),
      integral_finsetSum _ fun b _ => (hm b).smul_const _]
    exact sum_congr rfl fun b _ => (integral_smul_const _ _).symm
  rw [h1, ← integral_mul_const]
  exact norm_integral_le_of_norm_le (hg.mul_const _) (h.mono fun s hs => hs v)

/-- The two hypotheses on the symbol `a`: a bound for the semigroup and a lower bound. -/
structure SemigroupBounds (T : (B → ℂ) →ₐ[ℂ] Module.End ℂ V) (ν : V →ₗ[ℂ] Z) (a : B → ℝ) (K C : ℝ) :
    Prop where
  nonneg : ∀ b, 0 ≤ a b
  bound : ∀ s : ℝ, 0 ≤ s → SymbolBound T ν (fun b => Complex.exp (-(s * a b : ℝ))) K
  lower : ∀ s : ℝ, 0 ≤ s → ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ∀ v,
    ‖ν v‖ ≤ C * ‖ν (T (fun b => 1 + r * Complex.exp (-(s * a b : ℝ))) v)‖

omit [Fintype B] [DecidableEq B] in
theorem SemigroupBounds.scale {a : B → ℝ} {K C : ℝ} (h : SemigroupBounds T ν a K C) {t : ℝ} (ht : 0 ≤ t) :
    SemigroupBounds T ν (fun b => t * a b) K C where
  nonneg b := mul_nonneg ht (h.nonneg b)
  bound s hs := by simpa only [mul_assoc] using h.bound (s * t) (mul_nonneg hs ht)
  lower s hs r h0 h1 := by simpa only [mul_assoc] using h.lower (s * t) (mul_nonneg hs ht) r h0 h1

variable [CompleteSpace Z] {a : B → ℝ} {K C : ℝ}

omit [Fintype B] [DecidableEq B] [CompleteSpace Z] in
theorem SemigroupBounds.exp_smul (h : SemigroupBounds T ν a K C) {l : ℂ} {s : ℝ} (hs : 0 ≤ s) :
    SymbolBound T ν (fun b => Complex.exp (-(l + a b) * s)) (Real.exp (-l.re * s) * K) := by
  have h1 := (h.bound s hs).smul (Complex.exp (-l * s))
  rw [Complex.norm_exp] at h1
  have e : (Complex.exp (-l * s) • fun b => Complex.exp (-(s * a b : ℝ))) =
      fun b => Complex.exp (-(l + a b) * s) := by
    funext b
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [e] at h1
  convert h1 using 3
  simp

/-- **The resolvent on the right half-plane.** -/
theorem SemigroupBounds.resolvent (h : SemigroupBounds T ν a K C) (hK : 0 ≤ K) (hC : 1 ≤ C) {l : ℂ}
    (hl : 0 < l.re) :
    SymbolBound T ν (fun b => (l + a b)⁻¹) (2 * Real.pi * C * K / ‖l‖) := by
  have hne : ∀ b, l + a b ≠ 0 := fun b h0 => by
    have := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at this
    linarith [h.nonneg b]
  have hl0 : 0 < ‖l‖ := norm_pos_iff.mpr fun h0 => by rw [h0] at hl; simp at hl
  have hl1 : ‖l‖ ≤ l.re + |l.im| := by
    have := Complex.norm_le_abs_re_add_abs_im l
    rwa [abs_of_pos hl] at this
  have hre : ∀ b, (-(l + a b)).re < 0 := fun b => by
    simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re]
    linarith [h.nonneg b]
  have hpi := Real.pi_gt_three
  rcases le_total |l.im| l.re with him | him
  · -- the Laplace integral
    have h1 : SymbolBound T ν (fun b => ∫ s in Ioi (0 : ℝ), Complex.exp (-(l + a b) * s))
        (∫ s in Ioi (0 : ℝ), Real.exp (-l.re * s) * K) := by
      refine SymbolBound.integral ?_ (fun b => ?_) ?_
      · exact (ae_restrict_mem measurableSet_Ioi).mono fun s hs => h.exp_smul (le_of_lt hs)
      · exact integrableOn_exp_mul_complex_Ioi (hre b) 0
      · exact (integrableOn_exp_mul_Ioi (by linarith) 0).mul_const K
    have h2 : ∀ b, ∫ s in Ioi (0 : ℝ), Complex.exp (-(l + a b) * s) = (l + a b)⁻¹ := fun b => by
      rw [integral_exp_mul_complex_Ioi (hre b) 0]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, one_div]
    have h3 : ∫ s in Ioi (0 : ℝ), Real.exp (-l.re * s) * K = K / l.re := by
      rw [integral_mul_const, integral_exp_mul_Ioi (by linarith) 0]
      simp [div_eq_mul_inv, mul_comm]
    simp only [h2, h3] at h1
    refine h1.mono ?_
    rw [div_le_div_iff₀ hl hl0]
    calc K * ‖l‖ ≤ K * (2 * l.re) := by gcongr; linarith
      _ ≤ K * (2 * Real.pi * C * l.re) := by
        gcongr
        nlinarith
      _ = _ := by ring
  · have him0 : 0 < |l.im| := hl.trans_le him
    set s₀ := Real.pi / |l.im| with hs₀
    have hs0 : 0 < s₀ := by positivity
    set r := Real.exp (-l.re * s₀) with hr
    have hr1 : r ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hexp : Complex.exp (-l * s₀) = -(r : ℂ) := by
      have e1 : -l * s₀ = ((-l.re * s₀ : ℝ) : ℂ) + ((-l.im * s₀ : ℝ) : ℂ) * Complex.I := by
        nth_rewrite 1 [← Complex.re_add_im l]
        push_cast
        ring
      have e2 : Complex.exp (((-l.im * s₀ : ℝ) : ℂ) * Complex.I) = -1 := by
        rcases abs_cases l.im with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have : -l.im * s₀ = -Real.pi := by
            rw [hs₀, h1]
            have : l.im ≠ 0 := by rw [h1] at him0; exact him0.ne'
            field_simp
          rw [this, Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
          norm_num
        · have : -l.im * s₀ = Real.pi := by
            rw [hs₀, h1]
            have : l.im ≠ 0 := h2.ne
            field_simp
          rw [this, Complex.exp_pi_mul_I]
      rw [e1, Complex.exp_add, e2, ← Complex.ofReal_exp, mul_neg, mul_one]
    have h1 : SymbolBound T ν (fun b => ∫ s in Ioc 0 s₀, Complex.exp (-(l + a b) * s))
        (∫ _s in Ioc 0 s₀, K) := by
      refine SymbolBound.integral ?_ (fun b => ?_) ?_
      · refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs => (h.exp_smul hs.1.le).mono ?_
        refine mul_le_of_le_one_left hK (Real.exp_le_one_iff.mpr ?_)
        nlinarith [hs.1]
      · exact (Continuous.integrableOn_Ioc (by fun_prop))
      · exact integrableOn_const (by simp)
    have h2 : ∀ b, ∫ s in Ioc 0 s₀, Complex.exp (-(l + a b) * s) =
        (1 + r * Complex.exp (-(s₀ * a b : ℝ))) * (l + a b)⁻¹ := fun b => by
      rw [← intervalIntegral.integral_of_le hs0.le, integral_exp_mul_complex (neg_ne_zero.mpr (hne b))]
      have e : Complex.exp (-(l + a b) * s₀) = -(r : ℂ) * Complex.exp (-(s₀ * a b : ℝ)) := by
        rw [← hexp, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [e]
      have := hne b
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      field_simp
      ring
    have h3 : ∫ _s in Ioc 0 s₀, K = s₀ * K := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hs0.le]
    simp only [h2, h3] at h1
    intro v
    have h4 := h.lower s₀ hs0.le r (Real.exp_pos _).le hr1 (T (fun b => (l + a b)⁻¹) v)
    rw [← mul_apply_eq_comp, ← map_mul] at h4
    refine h4.trans ?_
    calc _ ≤ C * (s₀ * K * ‖ν v‖) := mul_le_mul_of_nonneg_left (h1 v) (by linarith)
      _ = C * (Real.pi / |l.im| * K) * ‖ν v‖ := by rw [hs₀]; ring
      _ ≤ _ := by
        gcongr
        rw [le_div_iff₀ hl0]
        calc C * (Real.pi / |l.im| * K) * ‖l‖ ≤ C * (Real.pi / |l.im| * K) * (2 * |l.im|) := by
              gcongr
              linarith
          _ = _ := by field_simp

/-- The bound for `a e^{-a}`. -/
noncomputable def derivConst (K C : ℝ) : ℝ :=
  Real.exp 1 * ((1 + 2 * Real.pi * C * K) * (2 * Real.pi * C * K) ^ 2)

/-- **The derivative of the semigroup.** -/
theorem SemigroupBounds.deriv (h : SemigroupBounds T ν a K C) (hK : 0 ≤ K) (hC : 1 ≤ C) :
    SymbolBound T ν (fun b => (a b : ℂ) * Complex.exp (-(a b : ℝ))) (derivConst K C) := by
  set M := 2 * Real.pi * C * K with hM
  have hM0 : 0 ≤ M := by positivity
  let l : ℝ → ℂ := fun τ => 1 + (τ : ℂ) * Complex.I
  have hlre : ∀ τ, (l τ).re = 1 := fun τ => by simp [l]
  have hnl : ∀ τ, ‖l τ‖ ^ 2 = 1 + τ ^ 2 := fun τ => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [l]
    ring
  have hl0 : ∀ τ, 0 < ‖l τ‖ := fun τ => by
    refine lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_
    have := hnl τ
    rw [← h0] at this
    nlinarith [sq_nonneg τ]
  have hne : ∀ τ b, l τ + a b ≠ 0 := fun τ b h0 => by
    have := congrArg Complex.re h0
    simp only [Complex.add_re, hlre, Complex.ofReal_re, Complex.zero_re] at this
    linarith [h.nonneg b]
  let m : ℝ → B → ℂ := fun τ b =>
    (a b : ℂ) * (Complex.exp (((τ * 1 : ℝ) : ℂ) * Complex.I) / (((1 + a b : ℝ) : ℂ) + (τ : ℂ) * Complex.I) ^ (1 + 2))
  have h1 : ∀ τ, SymbolBound T ν (m τ) ((1 + M) * M ^ 2 * (1 + τ ^ 2)⁻¹) := fun τ => by
    have hR := h.resolvent hK hC (l := l τ) (by rw [hlre]; exact one_pos)
    have hA : SymbolBound T ν (fun b => (a b : ℂ) * (l τ + a b)⁻¹) (1 + M) := by
      have h2 := SymbolBound.one.add (hR.smul (-l τ))
      have e : (1 : B → ℂ) + (-l τ) • (fun b => (l τ + a b)⁻¹) = fun b => (a b : ℂ) * (l τ + a b)⁻¹ := by
        funext b
        have := hne τ b
        simp only [Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul]
        field_simp
        ring
      rw [e] at h2
      refine h2.mono (le_of_eq ?_)
      rw [norm_neg, ← hM]
      have := (hl0 τ).ne'
      field_simp
    have h3 := ((hA.mul hR (by positivity)).mul hR (by positivity)).smul
      (Complex.exp (((τ * 1 : ℝ) : ℂ) * Complex.I))
    have e : Complex.exp (((τ * 1 : ℝ) : ℂ) * Complex.I) • ((fun b => (a b : ℂ) * (l τ + a b)⁻¹) *
        (fun b => (l τ + a b)⁻¹) * fun b => (l τ + a b)⁻¹) = m τ := by
      funext b
      have e1 : ((1 + a b : ℝ) : ℂ) + (τ : ℂ) * Complex.I = l τ + a b := by
        simp only [l]
        push_cast
        ring
      have := hne τ b
      simp only [m, e1, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
      field_simp
    rw [e] at h3
    refine h3.mono (le_of_eq ?_)
    rw [Complex.norm_exp_ofReal_mul_I, one_mul, ← hnl τ, ← hM]
    have := (hl0 τ).ne'
    field_simp
  have h2 : ∀ b, ∫ τ, m τ b = (Real.pi * Real.exp (-1) : ℝ) * ((a b : ℂ) * Complex.exp (-(a b : ℝ))) := fun b => by
    have h3 := integral_cexp_mul_I_div_pow (a := 1 + a b) (t := 1) (by linarith [h.nonneg b]) one_pos 1
    simp only [m]
    rw [integral_const_mul, h3]
    have e : Complex.exp (-(((1 + a b : ℝ) : ℂ) * ((1 : ℝ) : ℂ))) =
        ((Real.exp (-1) : ℝ) : ℂ) * Complex.exp (-(a b : ℝ)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [e]
    norm_num
    ring
  have h3 : SymbolBound T ν (fun b => ∫ τ, m τ b) (∫ τ : ℝ, (1 + M) * M ^ 2 * (1 + τ ^ 2)⁻¹) := by
    refine SymbolBound.integral (Eventually.of_forall h1) (fun b => ?_) (integrable_inv_one_add_sq.const_mul _)
    by_cases h4 : a b = 0
    · simp [m, h4]
    · refine Integrable.of_integral_ne_zero ?_
      rw [h2]
      have h5 : (a b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h4
      have h6 : ((Real.pi * Real.exp (-1) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      exact mul_ne_zero h6 (mul_ne_zero h5 (Complex.exp_ne_zero _))
  simp only [h2] at h3
  rw [integral_const_mul, integral_univ_inv_one_add_sq] at h3
  have h4 := h3.smul (((Real.pi * Real.exp (-1))⁻¹ : ℝ) : ℂ)
  have h5 : Real.pi * Real.exp (-1) ≠ 0 := by positivity
  have e : ((((Real.pi * Real.exp (-1))⁻¹ : ℝ) : ℂ) • fun b =>
      ((Real.pi * Real.exp (-1) : ℝ) : ℂ) * ((a b : ℂ) * Complex.exp (-(a b : ℝ)))) =
      fun b => (a b : ℂ) * Complex.exp (-(a b : ℝ)) := by
    funext b
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ h5, Complex.ofReal_one, one_mul]
  rw [e] at h4
  refine h4.mono (le_of_eq ?_)
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), derivConst, ← hM, Real.exp_neg]
  have := Real.exp_ne_zero 1
  have := Real.pi_ne_zero
  field_simp

/-- The bounds for the terms of the Taylor series. -/
theorem SemigroupBounds.taylor_term (h : SemigroupBounds T ν a K C) (hK : 0 ≤ K) (hC : 1 ≤ C) {n : ℕ}
    (hn : 0 < n) :
    SymbolBound T ν (fun b => (a b : ℂ) ^ n / (n.factorial : ℂ) * Complex.exp (-(a b : ℝ)))
      ((Real.exp 1 * derivConst K C) ^ n) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hD : 0 ≤ derivConst K C := by
    unfold derivConst
    positivity
  have h1 := ((h.scale (inv_nonneg.mpr (Nat.cast_nonneg n))).deriv hK hC).pow hD n
  have h2 := h1.smul ((n : ℂ) ^ n / (n.factorial : ℂ))
  have hf : ((n.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have e : ((n : ℂ) ^ n / (n.factorial : ℂ)) •
      (fun b => (((n : ℝ)⁻¹ * a b : ℝ) : ℂ) * Complex.exp (-((n : ℝ)⁻¹ * a b : ℝ))) ^ n =
      fun b => (a b : ℂ) ^ n / (n.factorial : ℂ) * Complex.exp (-(a b : ℝ)) := by
    funext b
    simp only [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, mul_pow]
    rw [← Complex.exp_nat_mul]
    have e1 : (n : ℂ) * -(((n : ℝ)⁻¹ * a b : ℝ) : ℂ) = -((a b : ℝ) : ℂ) := by
      push_cast
      field_simp
    rw [e1]
    push_cast
    rw [mul_pow, inv_pow]
    field_simp
  rw [e] at h2
  refine h2.mono ?_
  rw [norm_div, norm_pow, Complex.norm_natCast, Complex.norm_natCast, mul_pow]
  gcongr
  have := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
  rwa [Real.exp_one_pow]

/-- The half-width of the sector in which the semigroup is bounded. -/
noncomputable def sectorSlope (K C : ℝ) : ℝ := (2 * Real.exp 1 * (1 + derivConst K C))⁻¹

theorem sectorSlope_pos {K C : ℝ} (hK : 0 ≤ K) (hC : 1 ≤ C) : 0 < sectorSlope K C := by
  have : 0 ≤ derivConst K C := by unfold derivConst; positivity
  unfold sectorSlope
  positivity

theorem sectorSlope_le_one {K C : ℝ} (hK : 0 ≤ K) (hC : 1 ≤ C) : sectorSlope K C ≤ 1 := by
  have h1 : 0 ≤ derivConst K C := by unfold derivConst; positivity
  have h2 := Real.add_one_le_exp (1 : ℝ)
  refine inv_le_one_of_one_le₀ ?_
  nlinarith [mul_nonneg (Real.exp_pos 1).le h1]

/-- **Complex times.** The numbers `w b` may vary, if the symbols `c ∘ g` with `‖c‖ ≤ 1` are bounded by `2`. -/
theorem SemigroupBounds.sector (h : SemigroupBounds T ν a K C) (hK : 0 ≤ K) (hC : 1 ≤ C) {J : Type*}
    (g : B → J) (hg : ∀ c : J → ℂ, (∀ j, ‖c j‖ ≤ 1) → SymbolBound T ν (fun b => c (g b)) 2) (w : J → ℂ)
    (hw : ∀ j, ‖w j‖ ≤ sectorSlope K C) :
    SymbolBound T ν (fun b => Complex.exp (-((1 + w (g b)) * a b))) (2 * (K + 2)) := by
  set δ := sectorSlope K C with hδ
  have hδ0 : 0 < δ := sectorSlope_pos hK hC
  have hD : 0 ≤ derivConst K C := by unfold derivConst; positivity
  let u : ℕ → B → ℂ := fun n b =>
    (-w (g b)) ^ n * ((a b : ℂ) ^ n / (n.factorial : ℂ) * Complex.exp (-(a b : ℝ)))
  have hu : ∀ n, SymbolBound T ν (u n) ((K + 2) * (1 / 2) ^ n) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h1 := h.bound 1 zero_le_one
      have e : u 0 = fun b => Complex.exp (-(1 * a b : ℝ)) := by
        funext b
        simp [u]
      rw [e]
      exact h1.mono (by linarith)
    · have h1 := (hg (fun j => (δ : ℂ)⁻¹ ^ n * (-w j) ^ n) fun j => by
        rw [← mul_pow, norm_pow, norm_mul, norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg hδ0.le]
        refine pow_le_one₀ (by positivity) ?_
        rw [inv_mul_le_iff₀ hδ0, mul_one]
        exact hw j).mul (h.taylor_term hK hC hn) zero_le_two
      have h2 := h1.smul ((δ : ℂ) ^ n)
      have e : ((δ : ℂ) ^ n) • ((fun b => (δ : ℂ)⁻¹ ^ n * (-w (g b)) ^ n) *
          fun b => (a b : ℂ) ^ n / (n.factorial : ℂ) * Complex.exp (-(a b : ℝ))) = u n := by
        funext b
        have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ0.ne'
        simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, u]
        have h9 : (δ : ℂ) ^ n * (δ : ℂ)⁻¹ ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ hδC, one_pow]
        linear_combination ((-w (g b)) ^ n * ((a b : ℂ) ^ n / (n.factorial : ℂ) * Complex.exp (-(a b : ℝ)))) * h9
      rw [e] at h2
      refine h2.mono ?_
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hδ0.le]
      have h3 : δ * (Real.exp 1 * derivConst K C) ≤ 1 / 2 := by
        rw [hδ, sectorSlope, inv_mul_le_iff₀ (by positivity)]
        have := Real.exp_pos 1
        nlinarith
      calc δ ^ n * (2 * (Real.exp 1 * derivConst K C) ^ n) = 2 * (δ * (Real.exp 1 * derivConst K C)) ^ n := by
            rw [mul_pow δ]; ring
        _ ≤ 2 * (1 / 2) ^ n := by gcongr
        _ ≤ (K + 2) * (1 / 2) ^ n := by gcongr; linarith
  refine SymbolBound.of_tendsto (m := fun N => ∑ n ∈ range N, u n) (fun N => ?_) fun b => ?_
  · refine (SymbolBound.sum _ fun n _ => hu n).mono ?_
    rw [← mul_sum, mul_comm 2]
    gcongr
    exact sum_geometric_two_le N
  · have h1 := NormedSpace.expSeries_div_hasSum_exp (-(w (g b) * a b))
    rw [← Complex.exp_eq_exp_ℂ] at h1
    have h2 := (h1.mul_right (Complex.exp (-(a b : ℝ)))).tendsto_sum_nat
    have e : Complex.exp (-(w (g b) * a b)) * Complex.exp (-(a b : ℝ)) =
        Complex.exp (-((1 + w (g b)) * a b)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [e] at h2
    refine h2.congr fun N => ?_
    rw [Finset.sum_apply]
    refine sum_congr rfl fun n _ => ?_
    simp only [u]
    rw [← neg_mul, mul_pow]
    ring

end

end WalshAnalyticityIteratedStein
