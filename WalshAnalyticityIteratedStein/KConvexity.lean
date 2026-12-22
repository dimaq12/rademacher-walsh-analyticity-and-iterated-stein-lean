import WalshAnalyticityIteratedStein.WalshSemigroup

/-!
# `K`-convexity and duality

The first Walsh chaos is isolated from the semigroup at finitely many complex times in the sector of
`R`-analyticity, as in Pisier's work. So the Stein inequality bounds the Rademacher projections uniformly in the
dimension. This is the ingredient that is needed for the duality of the Stein inequality.
-/

open Finset
open scoped ENNReal

namespace WalshAnalyticityIteratedStein

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The Rademacher projection `f ↦ ∑_i r_i 𝔼 (r_i f)`. -/
noncomputable def radProjection (f : (ι → Bool) → X) (x : ι → Bool) : X :=
  ∑ i, sgn (x i) • mean fun y => sgn (y i) • f y

theorem radProjection_eq_mult (f : (ι → Bool) → X) :
    radProjection f = mult (fun A => if #A = 1 then 1 else 0) f := by
  funext x
  have h : (univ.filter fun A : Finset ι => #A = 1) = univ.map ⟨fun i : ι => ({i} : Finset ι), singleton_injective⟩ := by
    ext A
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk, card_eq_one, eq_comm]
  simp only [mult, ite_smul, one_smul, zero_smul]
  rw [← sum_filter, h, sum_map]
  simp only [Function.Embedding.coeFn_mk, walsh_singleton, coeff]
  rfl

end

/-- A finite average over the roots of unity isolates the exponent one. -/
theorem sum_roots_of_unity {n k : ℕ} (hk : k < n + 2) :
    ∑ l ∈ range (n + 2), (Complex.exp (2 * Real.pi * Complex.I / ((n + 2 : ℕ) : ℂ)) *
      (Complex.exp (2 * Real.pi * Complex.I / ((n + 2 : ℕ) : ℂ)))⁻¹ ^ k) ^ l =
        if k = 1 then ((n + 2 : ℕ) : ℂ) else 0 := by
  set ζ := Complex.exp (2 * Real.pi * Complex.I / ((n + 2 : ℕ) : ℂ)) with hζ
  have h : IsPrimitiveRoot ζ (n + 2) := Complex.isPrimitiveRoot_exp _ (by omega)
  have h0 : ζ ≠ 0 := Complex.exp_ne_zero _
  split_ifs with h1
  · subst h1
    simp [h0]
  · have h2 : ζ * ζ⁻¹ ^ k ≠ 1 := fun h3 => by
      have h4 : ζ ^ k = ζ ^ 1 := by
        have h5 : ζ * ζ⁻¹ ^ k * ζ ^ k = ζ ^ k := by rw [h3, one_mul]
        rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ h0, one_pow, mul_one] at h5
        rw [pow_one]
        exact h5.symm
      exact h1 (h.pow_inj hk (by omega) h4)
    have h3 := mul_geom_sum (ζ * ζ⁻¹ ^ k) (n + 2)
    have h4 : (ζ * ζ⁻¹ ^ k) ^ (n + 2) = 1 := by
      rw [mul_pow, h.pow_eq_one, ← pow_mul, mul_comm k, pow_mul, inv_pow, h.pow_eq_one, inv_one, one_pow, one_mul]
    rw [h4, sub_self] at h3
    exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr h2)

theorem radMoment_unique {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (p : ℝ) (f : Unit → (ι → Bool) → X) : radMoment p f = mean fun x => ‖f () x‖ ^ p := by
  simp only [radMoment, univ_unique, sum_singleton, norm_sgn_smul]
  exact mean_const _

/-- **Stein's inequality implies `K`-convexity**, with a constant that depends on `p` and `K` only. -/
theorem exists_kConvexity {p : ℝ} (hp : 1 < p) (K : ℝ) (hK : 0 ≤ K) :
    ∃ M : ℝ, 0 < M ∧
      ∀ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X], SteinBound p X K →
        ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → X),
          (mean fun x => ‖radProjection f x‖ ^ p) ≤ M ^ p * mean fun x => ‖f x‖ ^ p := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp.le⟩
  obtain ⟨δ, M, hδ, -, hM, h⟩ := walshSemigroup_R_analytic hp K hK
  set t := 2 * Real.pi / δ with ht
  have ht0 : 0 < t := by positivity
  refine ⟨Real.exp t * M, by positivity, fun X _ _ _ hS ι _ _ f => ?_⟩
  have hp0 : 0 < p := by linarith
  set n := Fintype.card ι with hn
  have hnn : ((n + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : n + 2 ≠ 0)
  have hnr : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  let y : ℕ → ℝ := fun l => 2 * Real.pi * l / ((n + 2 : ℕ) : ℝ)
  let z : ℕ → ℂ := fun l => t + y l * Complex.I
  let c : ℕ → ℂ := fun l => ((n + 2 : ℕ) : ℂ)⁻¹ * Complex.exp (z l)
  have hc : ∀ l, ‖c l‖ = ((n + 2 : ℕ) : ℝ)⁻¹ * Real.exp t := fun l => by
    simp only [c]
    rw [norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_exp]
    simp [z]
  have h1 : ∀ l ∈ range (n + 2), SymbolBound (tupleMult ι Unit X) (randomSum p ι Unit X)
      (c l • fun a : Unit × Finset ι => Complex.exp (-(z l * #a.2))) (‖c l‖ * M) := fun l hl => by
    refine SymbolBound.smul (fun g => ?_) _
    refine (radMoment_le_iff hp0 hM.le _ _).mp (h X hS ι Unit (fun _ => z l) (fun _ => ?_) g)
    have e1 : (z l).im = y l := by simp [z]
    have e2 : (z l).re = t := by simp [z]
    have h3 : (l : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (mem_range.mp hl).le
    rw [e1, e2, ht, abs_of_nonneg (by positivity), mul_div_cancel₀ _ hδ.ne']
    simp only [y]
    rw [div_le_iff₀ hnr]
    gcongr
  have h2 := SymbolBound.sum (range (n + 2)) h1
  have h3 : ∑ l ∈ range (n + 2), ‖c l‖ * M = Real.exp t * M := by
    simp only [hc, sum_const, card_range, nsmul_eq_mul]
    field_simp
  have h4 : (∑ l ∈ range (n + 2), c l • fun a : Unit × Finset ι => Complex.exp (-(z l * #a.2))) =
      fun a => if #a.2 = 1 then 1 else 0 := by
    funext a
    have hk : #a.2 < n + 2 := (card_le_univ _).trans_lt (by omega)
    set k := #a.2 with hk'
    have h5 : ∀ l : ℕ, c l * Complex.exp (-(z l * k)) =
        ((n + 2 : ℕ) : ℂ)⁻¹ * Complex.exp (t * (1 - k)) *
          (Complex.exp (2 * Real.pi * Complex.I / ((n + 2 : ℕ) : ℂ)) *
            (Complex.exp (2 * Real.pi * Complex.I / ((n + 2 : ℕ) : ℂ)))⁻¹ ^ k) ^ l := fun l => by
      simp only [c]
      rw [← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_nat_mul, mul_assoc,
        mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
      congr 2
      simp only [z, y]
      push_cast
      ring
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    simp only [← hk', h5]
    rw [← mul_sum, sum_roots_of_unity hk]
    split_ifs with h6
    · rw [h6]
      field_simp
      simp
    · rw [mul_zero]
  rw [h3, h4] at h2
  have h5 := (radMoment_le_iff hp0 (by positivity) _ _).mpr (h2 fun _ => f)
  rw [radMoment_unique, radMoment_unique] at h5
  rw [radProjection_eq_mult]
  exact h5

/-! ### Pairings on the cube -/

section pairing
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

omit [Fintype ι] in
theorem merge_merge_self (S : Finset ι) (x y : ι → Bool) : merge S (merge S x y) (merge S y x) = x := by
  funext i
  simp only [merge]
  split_ifs <;> rfl

/-- The exchange of the coordinates outside `S` of two points. -/
def exchange (S : Finset ι) : ((ι → Bool) × (ι → Bool)) ≃ ((ι → Bool) × (ι → Bool)) :=
  Function.Involutive.toPerm (fun z => (merge S z.1 z.2, merge S z.2 z.1)) fun _ =>
    Prod.ext (merge_merge_self S _ _) (merge_merge_self S _ _)

/-- The conditional averages are symmetric for the pairing of a space with its dual. -/
theorem mean_pairing_condAvg (S : Finset ι) (g : (ι → Bool) → StrongDual ℂ X) (F : (ι → Bool) → X) :
    (mean fun x => condAvg S g x (F x)) = mean fun x => g x (condAvg S F x) := by
  have h1 : ∀ x, condAvg S g x (F x) = mean fun y => g (merge S x y) (F x) := fun x => by
    simp only [condAvg, mean, smul_apply, _root_.sum_apply]
  have h2 : ∀ x, g x (condAvg S F x) = mean fun y => g x (F (merge S x y)) := fun x => by
    simp only [condAvg, mean, ← Complex.coe_smul, map_smul, map_sum]
  simp only [h1, h2]
  rw [← mean_prod fun z : (ι → Bool) × (ι → Bool) => g (merge S z.1 z.2) (F z.1),
    ← mean_prod fun z : (ι → Bool) × (ι → Bool) => g z.1 (F (merge S z.1 z.2)), ← mean_equiv (exchange S)]
  refine congrArg mean (funext fun z => ?_)
  change g (merge S (merge S z.1 z.2) (merge S z.2 z.1)) (F (merge S z.1 z.2)) = _
  rw [merge_merge_self]

theorem norm_mean_pairing_sq_le {Ω : Type*} [Fintype Ω] (G : Ω → StrongDual ℂ X) (F : Ω → X) :
    ‖mean fun ω => G ω (F ω)‖ ^ 2 ≤ (mean fun ω => ‖G ω‖ ^ (2 : ℝ)) * mean fun ω => ‖F ω‖ ^ (2 : ℝ) := by
  have h1 : ‖mean fun ω => G ω (F ω)‖ ≤ mean fun ω => ‖G ω‖ * ‖F ω‖ :=
    (norm_mean_le _).trans (mean_mono fun ω => (G ω).le_opNorm _)
  have h2 := sum_mul_sq_le_sq_mul_sq univ (fun ω => ‖G ω‖) fun ω => ‖F ω‖
  calc ‖mean fun ω => G ω (F ω)‖ ^ 2 ≤ (mean fun ω => ‖G ω‖ * ‖F ω‖) ^ 2 := by gcongr
    _ = (Fintype.card Ω : ℝ)⁻¹ ^ 2 * (∑ ω, ‖G ω‖ * ‖F ω‖) ^ 2 := by simp only [mean, smul_eq_mul, mul_pow]
    _ ≤ (Fintype.card Ω : ℝ)⁻¹ ^ 2 * ((∑ ω, ‖G ω‖ ^ 2) * ∑ ω, ‖F ω‖ ^ 2) := by gcongr
    _ = _ := by simp only [mean, smul_eq_mul, Real.rpow_two]; ring

/-- The orthogonality of the signs in pairings of random sums. -/
theorem mean_pairing_signs {J Ω : Type*} [Fintype J] [DecidableEq J] [Fintype Ω] (g : J → Ω → StrongDual ℂ X)
    (f : J → Ω → X) :
    (mean fun s : J → Bool => mean fun x => (∑ i, sgn (s i) • g i x) (∑ j, sgn (s j) • f j x)) =
      ∑ j, mean fun x => g j x (f j x) := by
  have h1 : ∀ (s : J → Bool) x, (∑ i, sgn (s i) • g i x) (∑ j, sgn (s j) • f j x) =
      ∑ i, ∑ j, (sgn (s i) * sgn (s j)) • g i x (f j x) := fun s x => by
    simp only [_root_.sum_apply, smul_apply, ← Complex.coe_smul, map_sum,
      map_smul, smul_sum, smul_smul, Complex.ofReal_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm]
  rw [mean_comm]
  simp only [h1]
  have h2 : ∀ x, (mean fun s : J → Bool => ∑ i, ∑ j, (sgn (s i) * sgn (s j)) • g i x (f j x)) =
      ∑ i, g i x (f i x) := fun x => by
    rw [mean_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mean_sum]
    simp only [mean_smul_const, mean_sgn_mul_sgn, ite_smul, one_smul, zero_smul, sum_ite_eq, mem_univ, ite_true]
  simp only [h2]
  exact mean_sum _ _

theorem radMoment_eq_mean_prod {J : Type*} [Fintype J] [DecidableEq J] {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {p : ℝ} (g : J → (ι → Bool) → Y) :
    radMoment p g = mean fun ω : (J → Bool) × (ι → Bool) => ‖∑ j, sgn (ω.1 j) • g j ω.2‖ ^ p :=
  (mean_prod fun ω : (J → Bool) × (ι → Bool) => ‖∑ j, sgn (ω.1 j) • g j ω.2‖ ^ p).symm

/-- The conditional averages can be moved to the first chaos of the other function. -/
theorem mean_pairing_family {J : Type*} [Fintype J] [DecidableEq J] (S : J → Finset ι)
    (g : J → (ι → Bool) → StrongDual ℂ X) (F : (J → Bool) × (ι → Bool) → X) :
    (mean fun ω : (J → Bool) × (ι → Bool) => (∑ j, sgn (ω.1 j) • condAvg (S j) (g j) ω.2) (F ω)) =
      mean fun ω : (J → Bool) × (ι → Bool) => (∑ i, sgn (ω.1 i) • g i ω.2)
        (∑ j, sgn (ω.1 j) • condAvg (S j) (fun x => mean fun s : J → Bool => sgn (s j) • F (s, x)) ω.2) := by
  rw [mean_prod, mean_prod, mean_pairing_signs, mean_comm]
  simp only [← mean_pairing_condAvg]
  rw [← mean_sum]
  refine congrArg mean (funext fun x => ?_)
  simp only [_root_.sum_apply]
  rw [mean_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [mean, smul_apply, ← Complex.coe_smul, map_smul, map_sum]

theorem exists_norming (φ : StrongDual ℂ X) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) :
    ∃ x : X, ‖x‖ ≤ ‖φ‖ ∧ φ x = ((‖φ x‖ : ℝ) : ℂ) ∧ θ * ‖φ‖ ^ 2 ≤ ‖φ x‖ := by
  rcases eq_or_lt_of_le (norm_nonneg φ) with h | h
  · exact ⟨0, by simp, by simp, by rw [← h]; simp⟩
  obtain ⟨x, hx, hx'⟩ := φ.exists_lt_apply_of_lt_opNorm (show θ * ‖φ‖ < ‖φ‖ by nlinarith)
  have h2 : 0 < ‖φ x‖ := lt_of_le_of_lt (by positivity) hx'
  have h3 : ((‖φ x‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2.ne'
  let c : ℂ := (‖φ‖ : ℂ) * ((starRingEnd ℂ) (φ x) / (‖φ x‖ : ℂ))
  have hc : ‖c‖ = ‖φ‖ := by
    simp only [c]
    rw [norm_mul, norm_div, RCLike.norm_conj, Complex.norm_real, Complex.norm_real, norm_norm, norm_norm,
      div_self h2.ne', mul_one]
  have hv : φ (c • x) = ((‖φ‖ * ‖φ x‖ : ℝ) : ℂ) := by
    rw [map_smul, smul_eq_mul]
    simp only [c]
    have h4 : (starRingEnd ℂ) (φ x) * φ x = ((‖φ x‖ : ℝ) : ℂ) ^ 2 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    rw [mul_assoc, div_mul_eq_mul_div, h4]
    push_cast
    field_simp
  have hn : ‖φ (c • x)‖ = ‖φ‖ * ‖φ x‖ := by
    rw [hv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine ⟨c • x, ?_, by rw [hn, hv], ?_⟩
  · rw [norm_smul, hc]
    exact mul_le_of_le_one_right h.le hx.le
  · rw [hn]
    nlinarith

/-- Functions with values in the dual space are normed by functions with values in the space. -/
theorem mean_sq_le_of_pairing {Ω : Type*} [Fintype Ω] (G : Ω → StrongDual ℂ X) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ F : Ω → X, ‖mean fun ω => G ω (F ω)‖ ^ 2 ≤ B * mean fun ω => ‖F ω‖ ^ (2 : ℝ)) :
    (mean fun ω => ‖G ω‖ ^ (2 : ℝ)) ≤ B := by
  set S := mean fun ω => ‖G ω‖ ^ (2 : ℝ) with hS
  have hS0 : 0 ≤ S := mean_nonneg fun ω => by positivity
  have key : ∀ θ : ℝ, 0 ≤ θ → θ < 1 → θ ^ 2 * S ^ 2 ≤ B * S := fun θ h0 h1 => by
    choose F hF1 hF2 hF3 using fun ω => exists_norming (G ω) h0 h1
    have h2 : (mean fun ω => ‖F ω‖ ^ (2 : ℝ)) ≤ S := mean_mono fun ω => by
      gcongr
      exact hF1 ω
    have h3 : (mean fun ω => G ω (F ω)) = ((mean fun ω => ‖G ω (F ω)‖ : ℝ) : ℂ) := by
      simp only [mean, ← Complex.coe_smul, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_sum]
      congr 1
      exact sum_congr rfl fun ω _ => hF2 ω
    have h4 : θ * S ≤ mean fun ω => ‖G ω (F ω)‖ := by
      rw [hS, ← mean_mul]
      refine mean_mono fun ω => ?_
      rw [Real.rpow_two]
      exact hF3 ω
    have h5 := h F
    rw [h3, Complex.norm_real, Real.norm_of_nonneg (mean_nonneg fun ω => norm_nonneg _)] at h5
    calc θ ^ 2 * S ^ 2 = (θ * S) ^ 2 := by ring
      _ ≤ (mean fun ω => ‖G ω (F ω)‖) ^ 2 := by gcongr
      _ ≤ _ := h5
      _ ≤ B * S := by gcongr
  rcases eq_or_lt_of_le hS0 with h0 | h0
  · rw [← h0]; exact hB
  have h1 : ∀ θ : ℝ, 0 ≤ θ → θ < 1 → θ ^ 2 * S ≤ B := fun θ h2 h3 => by
    have h4 := key θ h2 h3
    have h5 : θ ^ 2 * S * S ≤ B * S := by nlinarith
    exact le_of_mul_le_mul_right h5 h0
  by_contra hc
  push Not at hc
  have h2 : B / S < 1 := (div_lt_one h0).mpr hc
  have h3 : 0 ≤ B / S := by positivity
  set θ := (1 + B / S) / 2 with hθ
  have h4 := h1 θ (by positivity) (by rw [hθ]; linarith)
  have h5 : B = B / S * S := by field_simp
  have h6 : B / S < θ ^ 2 := by
    rw [hθ]
    nlinarith [sq_nonneg (1 - B / S)]
  nlinarith

end pairing

/-! ### Duality of the Stein inequality -/

theorem SteinBound.of_isometry {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] (φ : X →ₗᵢ[ℂ] Y) {p K : ℝ} (h : SteinBound p Y K) : SteinBound p X K := by
  intro d J _ _ τ f
  have h1 := h d τ fun j x => φ (f j x)
  have h2 : ∀ (g : J → (Fin d → Bool) → X), radMoment p (fun j x => φ (g j x)) = radMoment p g := fun g => by
    refine congrArg mean (funext fun s => congrArg mean (funext fun x => ?_))
    have : ∑ j, sgn (s j) • φ (g j x) = φ (∑ j, sgn (s j) • g j x) := by
      simp only [map_sum, ← Complex.coe_smul, map_smul]
    rw [this, φ.norm_map]
  rw [h2] at h1
  refine le_trans (le_of_eq ?_) h1
  rw [← h2]
  refine congrArg (radMoment p) (funext fun j => funext fun x => ?_)
  simp only [condAvg, mean, ← Complex.coe_smul, map_smul, map_sum]

/-- **The Stein inequality passes to the dual space.** The new constant depends on the old one only. -/
theorem exists_stein_dual (K : ℝ) (hK : 0 ≤ K) :
    ∃ K' : ℝ, 0 ≤ K' ∧ ∀ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X],
      SteinBound 2 X K → SteinBound 2 (StrongDual ℂ X) K' := by
  obtain ⟨M, hM, h⟩ := exists_kConvexity (p := 2) one_lt_two K hK
  refine ⟨K * M, by positivity, fun X _ _ _ hS d J _ _ τ g => ?_⟩
  let S : J → Finset (Fin d) := fun j => univ.filter fun i => i.val < τ j
  change radMoment 2 (fun j => condAvg (S j) (g j)) ≤ _
  rw [radMoment_eq_mean_prod]
  refine mean_sq_le_of_pairing _ (mul_nonneg (by positivity) (radMoment_nonneg _)) fun F => ?_
  let F' : J → (Fin d → Bool) → X := fun j x => mean fun s : J → Bool => sgn (s j) • F (s, x)
  rw [mean_pairing_family]
  refine (norm_mean_pairing_sq_le _ _).trans ?_
  rw [← radMoment_eq_mean_prod g, ← radMoment_eq_mean_prod fun j => condAvg (S j) (F' j)]
  have h2 := hS d τ F'
  have h3 : radMoment 2 F' ≤ M ^ (2 : ℝ) * mean fun ω : (J → Bool) × (Fin d → Bool) => ‖F ω‖ ^ (2 : ℝ) := by
    rw [mean_prod, mean_comm, radMoment, mean_comm, ← mean_mul]
    exact mean_mono fun x => h X hS J fun s => F (s, x)
  have hg := radMoment_nonneg (p := 2) g
  calc radMoment 2 g * radMoment 2 (fun j => condAvg (S j) (F' j))
      ≤ radMoment 2 g * (K ^ (2 : ℝ) * (M ^ (2 : ℝ) *
          mean fun ω : (J → Bool) × (Fin d → Bool) => ‖F ω‖ ^ (2 : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (h2.trans ?_) hg
        gcongr
    _ = _ := by rw [Real.mul_rpow hK hM.le]; ring

/-- The dyadic Stein property, at the exponent `2`. -/
def HasStein (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] : Prop := ∃ K : ℝ, 0 ≤ K ∧ SteinBound 2 X K

/-- **The Stein property is self-dual.** -/
theorem hasStein_dual_iff (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] :
    HasStein (StrongDual ℂ X) ↔ HasStein X := by
  constructor
  · rintro ⟨K, hK, h⟩
    obtain ⟨K', hK', h'⟩ := exists_stein_dual K hK
    exact ⟨K', hK', (h' _ h).of_isometry (NormedSpace.inclusionInDoubleDualLi ℂ)⟩
  · rintro ⟨K, hK, h⟩
    obtain ⟨K', hK', h'⟩ := exists_stein_dual K hK
    exact ⟨K', hK', h' X h⟩

end WalshAnalyticityIteratedStein
