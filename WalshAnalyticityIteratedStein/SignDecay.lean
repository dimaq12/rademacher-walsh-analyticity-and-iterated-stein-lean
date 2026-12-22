import WalshAnalyticityIteratedStein.SignGap

/-!
# Decay of the moments of signed sums

`RadBound p X I a` is the inequality `𝔼 ‖∑ ε_i x_i‖ ^ p ≤ a ∑ ‖x_i‖ ^ p` for families indexed by `I`.
It holds with `a = |I| ^ (p - 1)` in every space. The constants are submultiplicative in the index set. A gap
for one index set therefore gives a power decay relative to the trivial constant, which is the form of
nontrivial type that is used later.
-/

open Finset

namespace WalshAnalyticityIteratedStein

/-- The moment inequality for signed sums of families indexed by `I`. -/
def RadBound (p : ℝ) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (I : Type*) [Fintype I]
    [DecidableEq I] (a : ℝ) : Prop :=
  ∀ x : I → X, (mean fun s : I → Bool => ‖∑ i, sgn (s i) • x i‖ ^ p) ≤ a * ∑ i, ‖x i‖ ^ p

section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {p a b : ℝ} {I I' : Type*} [Fintype I]
  [DecidableEq I] [Fintype I'] [DecidableEq I']

theorem RadBound.reindex (h : RadBound p X I a) (e : I ≃ I') : RadBound p X I' a := by
  intro x
  have h1 := h fun i => x (e i)
  rw [e.sum_comp fun i => ‖x i‖ ^ p] at h1
  refine le_trans (le_of_eq ?_) h1
  rw [← mean_reindex e]
  refine congrArg mean (funext fun s => ?_)
  rw [← e.sum_comp]
  simp [Function.comp]

theorem RadBound.prod (ha : 0 ≤ a) (h : RadBound p X I a) (h' : RadBound p X I' b) :
    RadBound p X (I × I') (a * b) := by
  intro x
  have h1 : ∀ η : I → Bool, (mean fun s : I × I' → Bool => ‖∑ k, sgn (s k) • x k‖ ^ p) =
      mean fun s : I × I' → Bool => ‖∑ i, sgn (η i) • ∑ j, sgn (s (i, j)) • x (i, j)‖ ^ p := fun η => by
    rw [← mean_twist fun k : I × I' => η k.1]
    refine congrArg mean (funext fun s => ?_)
    rw [Fintype.sum_prod_type]
    simp only [sgn_beq, smul_sum, smul_smul, mul_comm (sgn (η _))]
  have h2 : ∀ i, (mean fun s : I × I' → Bool => ‖∑ j, sgn (s (i, j)) • x (i, j)‖ ^ p) =
      mean fun t : I' → Bool => ‖∑ j, sgn (t j) • x (i, j)‖ ^ p := fun i =>
    mean_comp_injective (g := fun j : I' => (i, j)) (fun _ _ h => congrArg Prod.snd h)
      fun t => ‖∑ j, sgn (t j) • x (i, j)‖ ^ p
  calc (mean fun s : I × I' → Bool => ‖∑ k, sgn (s k) • x k‖ ^ p)
      = mean fun η : I → Bool => mean fun s : I × I' → Bool =>
          ‖∑ i, sgn (η i) • ∑ j, sgn (s (i, j)) • x (i, j)‖ ^ p := by
        rw [← mean_const (Ω := I → Bool) (mean fun s : I × I' → Bool => ‖∑ k, sgn (s k) • x k‖ ^ p)]
        exact congrArg mean (funext h1)
    _ = mean fun s : I × I' → Bool => mean fun η : I → Bool =>
          ‖∑ i, sgn (η i) • ∑ j, sgn (s (i, j)) • x (i, j)‖ ^ p := mean_comm _
    _ ≤ mean fun s : I × I' → Bool => a * ∑ i, ‖∑ j, sgn (s (i, j)) • x (i, j)‖ ^ p :=
        mean_mono fun s => h _
    _ = a * ∑ i, mean fun t : I' → Bool => ‖∑ j, sgn (t j) • x (i, j)‖ ^ p := by
        rw [mean_mul, mean_sum]
        simp only [h2]
    _ ≤ a * ∑ i, b * ∑ j, ‖x (i, j)‖ ^ p := by
        gcongr with i
        exact h' _
    _ = a * b * ∑ k, ‖x k‖ ^ p := by rw [← mul_sum, Fintype.sum_prod_type, mul_assoc]

theorem radBound_unit : RadBound p X (Fin 1) 1 := by
  intro x
  simp only [univ_unique, sum_singleton, norm_sgn_smul, one_mul, mean_const, le_refl]

theorem RadBound.pow (ha : 0 ≤ a) {n : ℕ} (h : RadBound p X (Fin n) a) :
    ∀ k : ℕ, RadBound p X (Fin (n ^ k)) (a ^ k)
  | 0 => by
    simp only [pow_zero]
    exact radBound_unit
  | k + 1 => by
    rw [pow_succ a]
    exact ((RadBound.pow ha h k).prod (pow_nonneg ha k) h).reindex
      (finProdFinEquiv.trans (finCongr (pow_succ n k).symm))

/-- The inequality passes to functions, by integration. -/
theorem RadBound.functions {Ω : Type*} [Fintype Ω] (h : RadBound p X I a) (u : I → Ω → X) :
    (mean fun s : I → Bool => ∑ ω, ‖∑ i, sgn (s i) • u i ω‖ ^ p) ≤ a * ∑ i, ∑ ω, ‖u i ω‖ ^ p := by
  rw [mean_sum, sum_comm, mul_sum]
  exact sum_le_sum fun ω _ => h fun i => u i ω

end

/-! ### From one gap to a constant below the trivial one -/

theorem sum_rpow_le {I : Type*} (s : Finset I) {p : ℝ} (hp : 1 ≤ p) {c : I → ℝ} (hc : ∀ i, 0 ≤ c i) :
    (∑ i ∈ s, c i) ^ p ≤ (#s : ℝ) ^ (p - 1) * ∑ i ∈ s, c i ^ p :=
  Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg s hp fun i _ => hc i

/-- A numerical inequality: the sum of nonnegative numbers is far from extremal in Hölder's inequality if one
of the numbers is small, and otherwise the subtraction of half of the least one gives a gain. -/
theorem exists_gap_constant (n : ℕ) (hn : 0 < n) {p η : ℝ} (hp : 1 < p) (hη : 0 < η) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = n → ∀ c : I → ℝ,
      (∀ i, 0 ≤ c i) → ∀ i₀, (∀ i, c i₀ ≤ c i) →
        η * (∑ i, c i - c i₀ / 2) ^ p + (1 - η) * (∑ i, c i) ^ p ≤ θ * (n : ℝ) ^ (p - 1) * ∑ i, c i ^ p := by
  have hp0 : 0 < p := by linarith
  have hq : 0 < (p - 1) / p := by apply div_pos <;> linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set A : ℝ := (n : ℝ) ^ ((p - 1) / p) with hA
  set B : ℝ := ((n - 1 : ℕ) : ℝ) ^ ((p - 1) / p) with hB
  have hA0 : 0 < A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hBA : B < A := by
    refine Real.rpow_lt_rpow (Nat.cast_nonneg _) ?_ hq
    exact_mod_cast Nat.sub_lt hn one_pos
  have hpow : ∀ x : ℝ, 0 ≤ x → (x ^ ((p - 1) / p)) ^ p = x ^ (p - 1) := fun x hx => by
    rw [← Real.rpow_mul hx, div_mul_cancel₀ _ hp0.ne']
  set β : ℝ := (A - B) / 2 with hβ
  have hβ0 : 0 < β := by rw [hβ]; linarith
  set θ₁ : ℝ := 1 - η * (β / 2) ^ p / A ^ p with hθ₁
  set θ₂ : ℝ := ((A - β) / A) ^ p with hθ₂
  have hAβ : 0 ≤ A - β := by rw [hβ]; linarith
  have hθ₂0 : 0 ≤ θ₂ := Real.rpow_nonneg (div_nonneg hAβ hA0.le) _
  refine ⟨max θ₁ θ₂, le_max_of_le_right hθ₂0, max_lt ?_ ?_, fun I _ _ hI c hc i₀ hi₀ => ?_⟩
  · rw [hθ₁]
    have : 0 < η * (β / 2) ^ p / A ^ p := by positivity
    linarith
  · refine Real.rpow_lt_one (div_nonneg hAβ hA0.le) ?_ hp0
    rw [div_lt_one hA0]
    linarith
  set T := ∑ i, c i ^ p with hT
  have hT0 : 0 ≤ T := sum_nonneg fun i _ => Real.rpow_nonneg (hc i) _
  set t := T ^ (1 / p) with ht
  have ht0 : 0 ≤ t := Real.rpow_nonneg hT0 _
  have htp : t ^ p = T := by rw [ht, ← Real.rpow_mul hT0, one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hAp : A ^ p = (n : ℝ) ^ (p - 1) := hpow _ hn0.le
  have hS0 : 0 ≤ ∑ i, c i := sum_nonneg fun i _ => hc i
  have hm : c i₀ ≤ ∑ i, c i := single_le_sum (fun i _ => hc i) (mem_univ i₀)
  have hS : (∑ i, c i) ^ p ≤ A ^ p * T := by
    have := sum_rpow_le univ hp.le hc
    rwa [card_univ, hI, ← hAp] at this
  have hfin : ∀ θ, θ ≤ max θ₁ θ₂ → θ * A ^ p * T ≤ max θ₁ θ₂ * (n : ℝ) ^ (p - 1) * T := fun θ h => by
    rw [← hAp]
    gcongr
  rcases le_total (β * t) (c i₀) with h | h
  · refine le_trans ?_ (hfin θ₁ (le_max_left _ _))
    have h1 : (∑ i, c i - c i₀ / 2) ^ p + (c i₀ / 2) ^ p ≤ (∑ i, c i) ^ p := by
      have := Real.add_rpow_le_rpow_add (a := ∑ i, c i - c i₀ / 2) (b := c i₀ / 2)
        (by linarith [hc i₀]) (by linarith [hc i₀]) hp.le
      rwa [sub_add_cancel] at this
    have h2 : (β / 2) ^ p * T ≤ (c i₀ / 2) ^ p := by
      rw [← htp, ← Real.mul_rpow (by positivity) ht0]
      refine Real.rpow_le_rpow (by positivity) ?_ hp0.le
      linarith
    have h3 : θ₁ * A ^ p * T = A ^ p * T - η * ((β / 2) ^ p * T) := by
      rw [hθ₁]
      field_simp
    rw [h3]
    nlinarith
  · refine le_trans ?_ (hfin θ₂ (le_max_right _ _))
    have h1 : ∑ i, c i ≤ (A - β) * t := by
      have h2 := sum_rpow_le (univ.erase i₀) hp.le hc
      rw [card_erase_of_mem (mem_univ i₀), card_univ, hI, ← hpow _ (Nat.cast_nonneg _), ← hB] at h2
      have h3 : ∑ i ∈ univ.erase i₀, c i ^ p ≤ T :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun i _ _ => Real.rpow_nonneg (hc i) _
      have h4 : (∑ i ∈ univ.erase i₀, c i) ^ p ≤ (B * t) ^ p := by
        rw [Real.mul_rpow hB0 ht0, htp]
        exact h2.trans (by gcongr)
      have h5 := (Real.rpow_le_rpow_iff (sum_nonneg fun i _ => hc i) (by positivity) hp0).mp h4
      rw [← add_sum_erase _ _ (mem_univ i₀)]
      have : (A - β) * t = β * t + B * t := by rw [hβ]; ring
      linarith
    have h2 : (∑ i, c i) ^ p ≤ θ₂ * A ^ p * T := by
      calc (∑ i, c i) ^ p ≤ ((A - β) * t) ^ p := Real.rpow_le_rpow hS0 h1 hp0.le
        _ = θ₂ * A ^ p * T := by
          rw [hθ₂, Real.div_rpow hAβ hA0.le, Real.mul_rpow hAβ ht0, htp]
          field_simp
    have h3 : (∑ i, c i - c i₀ / 2) ^ p ≤ (∑ i, c i) ^ p :=
      Real.rpow_le_rpow (by linarith [hc i₀]) (by linarith [hc i₀]) hp0.le
    nlinarith

/-- A gap for signed sums of vectors of the unit ball gives a constant below the trivial one. -/
theorem radBound_of_gap {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {p θ : ℝ} (hp : 1 ≤ p)
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (hθ : ∀ c : I → ℝ, (∀ i, 0 ≤ c i) → ∀ i₀, (∀ i, c i₀ ≤ c i) →
      ((2 : ℝ) ^ Fintype.card I)⁻¹ * (∑ i, c i - c i₀ / 2) ^ p +
        (1 - ((2 : ℝ) ^ Fintype.card I)⁻¹) * (∑ i, c i) ^ p ≤
          θ * (Fintype.card I : ℝ) ^ (p - 1) * ∑ i, c i ^ p)
    (hX : ∀ x : I → X, (∀ i, ‖x i‖ ≤ 1) → ∃ s : I → Bool, ‖∑ i, sgn (s i) • x i‖ ≤ Fintype.card I - 1 / 2) :
    RadBound p X I (θ * (Fintype.card I : ℝ) ^ (p - 1)) := by
  intro x
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨i₀, -, hi₀⟩ := exists_min_image univ (fun i => ‖x i‖) univ_nonempty
  have hi₁ : ∀ i, ‖x i₀‖ ≤ ‖x i‖ := fun i => hi₀ i (mem_univ i)
  obtain ⟨s₀, hs₀⟩ := hX (fun i => ‖x i‖⁻¹ • x i) fun i => by
    rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  have h1 : ‖∑ i, sgn (s₀ i) • x i‖ ≤ ∑ i, ‖x i‖ - ‖x i₀‖ / 2 := by
    have e : ∑ i, sgn (s₀ i) • x i = ‖x i₀‖ • ∑ i, sgn (s₀ i) • ‖x i‖⁻¹ • x i +
        ∑ i, sgn (s₀ i) • (‖x i‖ - ‖x i₀‖) • ‖x i‖⁻¹ • x i := by
      rw [smul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [smul_comm ‖x i₀‖, ← smul_add, ← add_smul, add_sub_cancel, smul_smul ‖x i‖]
      by_cases h : ‖x i‖ = 0
      · rw [norm_eq_zero.mp h]
        simp
      · rw [mul_inv_cancel₀ h, one_smul]
    rw [e]
    calc _ ≤ ‖x i₀‖ * (Fintype.card I - 1 / 2) + ∑ i, (‖x i‖ - ‖x i₀‖) := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)))
          · rw [norm_smul, norm_norm]
            gcongr
          · rw [norm_sgn_smul, norm_smul, norm_smul, norm_inv, norm_norm,
              Real.norm_of_nonneg (sub_nonneg.mpr (hi₁ i))]
            exact mul_le_of_le_one_right (sub_nonneg.mpr (hi₁ i)) inv_mul_le_one
      _ = _ := by
          rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
          ring
  have h2 : ∀ s : I → Bool, ‖∑ i, sgn (s i) • x i‖ ≤ ∑ i, ‖x i‖ := fun s =>
    (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun i _ => norm_sgn_smul _ _))
  refine le_trans ?_ (hθ (fun i => ‖x i‖) (fun i => norm_nonneg _) i₀ hi₁)
  have hcard : (Fintype.card (I → Bool) : ℝ) = 2 ^ Fintype.card I := by simp
  have h3 : ∑ s : I → Bool, ‖∑ i, sgn (s i) • x i‖ ^ p ≤
      (∑ i, ‖x i‖ - ‖x i₀‖ / 2) ^ p + ((2 : ℝ) ^ Fintype.card I - 1) * (∑ i, ‖x i‖) ^ p := by
    rw [← add_sum_erase _ _ (mem_univ s₀)]
    refine add_le_add (Real.rpow_le_rpow (norm_nonneg _) h1 hp0) ?_
    refine (sum_le_sum fun s _ => Real.rpow_le_rpow (norm_nonneg _) (h2 s) hp0).trans (le_of_eq ?_)
    rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul,
      Nat.cast_sub Fintype.card_pos, hcard, Nat.cast_one]
  rw [mean, smul_eq_mul, hcard]
  calc _ ≤ ((2 : ℝ) ^ Fintype.card I)⁻¹ * _ := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by field_simp

/-- **Decay of signed sums under Stein's inequality.** For every `δ > 0` there are `n` and `a`, which
depend on `p`, `K` and `δ` only, such that the moment inequality holds for `n` vectors with the constant `a` and
`a n ≤ (δ n) ^ p`. The trivial constant gives `n ^ p` instead. -/
theorem exists_radBound {p : ℝ} (hp : 1 < p) (K : ℝ) (hK : 0 ≤ K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (a : ℝ), 0 < n ∧ 0 ≤ a ∧ a * n ≤ (δ * n) ^ p ∧
      ∀ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X], SteinBound p X K → RadBound p X (Fin n) a := by
  obtain ⟨d, hd⟩ := exists_sign_gap hp.le K hK
  set N := Fintype.card (Fin d → Bool) with hN
  have hN0 : 0 < N := Fintype.card_pos
  have hN1 : (0 : ℝ) < N := by exact_mod_cast hN0
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := exists_gap_constant N hN0 (η := ((2 : ℝ) ^ N)⁻¹) hp (by positivity)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < δ ^ p by positivity) hθ1
  set a := θ * (N : ℝ) ^ (p - 1) with ha
  have ha0 : 0 ≤ a := by positivity
  refine ⟨N ^ k, a ^ k, by positivity, by positivity, ?_, fun X _ _ hS => ?_⟩
  · have h1 : a * N = θ * (N : ℝ) ^ p := by
      rw [ha, mul_assoc, ← Real.rpow_add_one hN1.ne', sub_add_cancel]
    push_cast
    rw [← mul_pow, h1, mul_pow, Real.mul_rpow hδ.le (by positivity)]
    have h2 : ((N : ℝ) ^ p) ^ k = ((N : ℝ) ^ k) ^ p := by
      rw [← Real.rpow_mul_natCast hN1.le, mul_comm, Real.rpow_natCast_mul hN1.le]
    rw [h2]
    gcongr
  · have h1 : RadBound p X (Fin d → Bool) a := by
      refine radBound_of_gap hp.le (fun c hc i₀ hi₀ => hθ _ rfl c hc i₀ hi₀) fun x hx => ?_
      obtain ⟨s, hs⟩ := hd X hS x hx
      exact ⟨s, by simpa using hs⟩
    exact (h1.reindex (Fintype.equivFin _)).pow ha0 k

end WalshAnalyticityIteratedStein
