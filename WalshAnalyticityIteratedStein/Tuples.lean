import WalshAnalyticityIteratedStein.SignDecay

/-!
# Families of Walsh multipliers acting on random sums

A family `(f j)` of functions on the cube is identified with the random sum `∑ ε_j f_j`, a function of the
signs and of the point of the cube. A symbol `m : J × Finset ι → ℂ` acts on it by a different Walsh
multiplier in every index `j`. A bound for these diagonal operators, uniform in the number of indices, is an
`R`-bound.
-/

open Finset
open scoped ENNReal

namespace WalshAnalyticityIteratedStein

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {J : Type*} [Fintype J] [DecidableEq J]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {p : ℝ}

/-- The action of symbols on families of functions on the cube. -/
noncomputable def tupleMult (ι J X : Type*) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup X]
    [NormedSpace ℂ X] : (J × Finset ι → ℂ) →ₐ[ℂ] Module.End ℂ (J → (ι → Bool) → X) :=
  AlgHom.ofLinearMap
    { toFun := fun m =>
        { toFun := fun f j => mult (fun A => m (j, A)) (f j)
          map_add' := fun _ _ => funext fun _ => mult_add _ _ _
          map_smul' := fun _ _ => funext fun _ => mult_smul _ _ _ }
      map_add' := fun _ _ => LinearMap.ext fun _ => funext fun _ => mult_add_left _ _ _
      map_smul' := fun _ _ => LinearMap.ext fun _ => funext fun _ => mult_smul_left _ _ _ }
    (LinearMap.ext fun _ => funext fun _ => mult_one _)
    (fun _ _ => LinearMap.ext fun _ => funext fun _ => (mult_mult _ _ _).symm)

omit [Fintype J] [DecidableEq J] in
theorem tupleMult_apply (m : J × Finset ι → ℂ) (f : J → (ι → Bool) → X) (j : J) :
    tupleMult ι J X m f j = mult (fun A => m (j, A)) (f j) := rfl

/-- The random sum of a family, as an element of a finite `L^p` space. The norm is not normalised. -/
noncomputable def randomSum (p : ℝ) (ι J X : Type*) [Fintype ι] [Fintype J] [NormedAddCommGroup X]
    [NormedSpace ℂ X] :
    (J → (ι → Bool) → X) →ₗ[ℂ] PiLp (ENNReal.ofReal p) fun _ : (J → Bool) × (ι → Bool) => X where
  toFun f := WithLp.toLp _ fun ω => ∑ j, sgn (ω.1 j) • f j ω.2
  map_add' f g := by
    ext ω
    simp only [Pi.add_apply, smul_add, sum_add_distrib, PiLp.add_apply]
  map_smul' c f := by
    ext ω
    simp only [Pi.smul_apply, RingHom.id_apply, PiLp.smul_apply, smul_sum]
    exact sum_congr rfl fun j _ => smul_comm _ _ _

omit [DecidableEq ι] [DecidableEq J] in
theorem randomSum_apply (f : J → (ι → Bool) → X) (ω : (J → Bool) × (ι → Bool)) :
    randomSum p ι J X f ω = ∑ j, sgn (ω.1 j) • f j ω.2 := rfl

omit [NormedSpace ℂ X] in
theorem norm_piLp_rpow {Ω : Type*} [Fintype Ω] (hp : 0 < p)
    (F : PiLp (ENNReal.ofReal p) fun _ : Ω => X) : ‖F‖ ^ p = ∑ ω, ‖F ω‖ ^ p := by
  have h : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  rw [PiLp.norm_eq_sum (by rw [h]; exact hp)]
  simp only [h]
  rw [← Real.rpow_mul (sum_nonneg fun ω _ => Real.rpow_nonneg (norm_nonneg _) _), one_div_mul_cancel hp.ne',
    Real.rpow_one]

theorem norm_randomSum_rpow (hp : 0 < p) (f : J → (ι → Bool) → X) :
    ‖randomSum p ι J X f‖ ^ p =
      (Fintype.card (J → Bool) : ℝ) * Fintype.card (ι → Bool) * radMoment p f := by
  have h1 : (Fintype.card (J → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h2 : (Fintype.card (ι → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [norm_piLp_rpow hp, Fintype.sum_prod_type]
  simp only [randomSum_apply, radMoment, mean, smul_eq_mul, ← mul_sum]
  field_simp

/-- Bounds for moments are bounds for norms. -/
theorem radMoment_le_iff [Fact (1 ≤ ENNReal.ofReal p)] (hp : 0 < p) {C : ℝ} (hC : 0 ≤ C) (f g : J → (ι → Bool) → X) :
    radMoment p f ≤ C ^ p * radMoment p g ↔ ‖randomSum p ι J X f‖ ≤ C * ‖randomSum p ι J X g‖ := by
  have h1 : (0 : ℝ) < (Fintype.card (J → Bool) : ℝ) * Fintype.card (ι → Bool) := by
    have h1 : 0 < Fintype.card (J → Bool) := Fintype.card_pos
    have h2 : 0 < Fintype.card (ι → Bool) := Fintype.card_pos
    positivity
  rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hp, Real.mul_rpow hC (norm_nonneg _),
    norm_randomSum_rpow hp, norm_randomSum_rpow hp, mul_left_comm (C ^ p), mul_le_mul_iff_right₀ h1]

/-- The estimate for signed sums of families, from the moment inequality in `X`. -/
theorem mean_norm_randomSum_le (hp : 1 < p) {n : ℕ} {a δ : ℝ} (hn : 0 < n) (hδ : 0 < δ) (ha0 : 0 ≤ a)
    (ha : a * n ≤ (δ * n) ^ p) (h : RadBound p X (Fin n) a) (u : Fin n → J → (ι → Bool) → X) (M : ℝ)
    (hu : ∀ i, ‖randomSum p ι J X (u i)‖ ≤ M) :
    (mean fun s : Fin n → Bool => ‖∑ i, sgn (s i) • randomSum p ι J X (u i)‖) ≤ δ * n * M := by
  have hp0 : 0 < p := by linarith
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp.le⟩
  have hM : 0 ≤ M := (norm_nonneg _).trans (hu ⟨0, hn⟩)
  have h1 := h.functions fun i ω => randomSum p ι J X (u i) ω
  have h2 : ∀ s : Fin n → Bool, ∑ ω, ‖∑ i, sgn (s i) • randomSum p ι J X (u i) ω‖ ^ p =
      ‖∑ i, sgn (s i) • randomSum p ι J X (u i)‖ ^ p := fun s => by
    rw [norm_piLp_rpow hp0]
    refine sum_congr rfl fun ω _ => ?_
    congr 2
    simp only [WithLp.ofLp_sum, Finset.sum_apply]
    rfl
  simp only [h2, ← norm_piLp_rpow hp0] at h1
  have h3 : (mean fun s : Fin n → Bool => ‖∑ i, sgn (s i) • randomSum p ι J X (u i)‖) ^ p ≤ (δ * n * M) ^ p := by
    refine (mean_rpow_le hp.le fun s => norm_nonneg _).trans (h1.trans ?_)
    calc a * ∑ i, ‖randomSum p ι J X (u i)‖ ^ p ≤ a * ∑ _i : Fin n, M ^ p := by
          gcongr with i
          exact hu i
      _ = a * n * M ^ p := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
      _ ≤ (δ * n) ^ p * M ^ p := by gcongr
      _ = _ := (Real.mul_rpow (by positivity) hM).symm
  exact (Real.rpow_le_rpow_iff (mean_nonneg fun s => norm_nonneg _) (by positivity) hp0).mp h3

end WalshAnalyticityIteratedStein
