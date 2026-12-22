import WalshAnalyticityIteratedStein.Tuples
import WalshAnalyticityIteratedStein.LowerBound

/-!
# The Walsh semigroup in real time

The semigroup at the times `τ j ≥ 0`, acting on random sums, is a convex combination of operators which
take conditional averages with respect to chains of coordinate sets. This representation is due to
van Neerven. It gives the `R`-bound with the constant of Stein's inequality. Together with the lower
bound of `LowerBound` it gives a lower bound for `1 + r e^{-τ_j |A|}`, `0 ≤ r ≤ 1`, uniformly in all
parameters.
-/

open Finset
open scoped ENNReal

namespace WalshAnalyticityIteratedStein

universe u

/-! ### Thresholds -/

theorem exists_weights (s : Finset ℝ) : (∀ x ∈ s, 0 ≤ x) → ∃ w : ℝ → ℝ, (∀ c, 0 ≤ w c) ∧
    (∀ x ∈ s, ∑ c ∈ s with c ≤ x, w c = x) ∧ ∀ b, 0 ≤ b → (∀ x ∈ s, x ≤ b) → ∑ c ∈ s, w c ≤ b := by
  induction s using Finset.induction_on_max with
  | empty => exact fun _ => ⟨fun _ => 0, fun _ => le_rfl, by simp, by simp⟩
  | insert a s has ih =>
    intro h0
    obtain ⟨w, hw, h1, h2⟩ := ih fun x hx => h0 x (mem_insert_of_mem hx)
    have ha0 : 0 ≤ a := h0 a (mem_insert_self _ _)
    have hsa : ∑ c ∈ s, w c ≤ a := h2 a ha0 fun x hx => (has x hx).le
    have has' : a ∉ s := fun h => lt_irrefl _ (has a h)
    let w' : ℝ → ℝ := fun c => if c = a then a - ∑ c ∈ s, w c else w c
    have hw' : ∀ t ⊆ s, ∑ c ∈ t, w' c = ∑ c ∈ t, w c := fun t ht => sum_congr rfl fun c hc => by
      simp only [w']
      exact ite_eq_right fun h : c = a => has' (by rw [← h]; exact ht hc)
    have hall : ∑ c ∈ insert a s, w' c = a := by
      rw [sum_insert has', hw' s subset_rfl]
      simp [w']
    refine ⟨w', fun c => ?_, fun x hx => ?_, fun b _ hb => ?_⟩
    · simp only [w']
      split_ifs
      · linarith
      · exact hw c
    · rcases mem_insert.mp hx with rfl | hx
      · rw [filter_true_of_mem, hall]
        intro c hc
        rcases mem_insert.mp hc with rfl | hc
        · exact le_rfl
        · exact (has c hc).le
      · rw [filter_insert, ite_eq_right (not_le.mpr (has x hx)), hw' _ (filter_subset _ _)]
        exact h1 x hx
    · rw [hall]
      exact hb a (mem_insert_self _ _)

/-- Numbers in `[0, 1]` are the probabilities of a decreasing family of events on a finite set. -/
theorem exists_thresholds {J : Type*} [Fintype J] (ρ : J → ℝ) (h0 : ∀ j, 0 ≤ ρ j) (h1 : ∀ j, ρ j ≤ 1) :
    ∃ (N : Type) (_ : Fintype N) (_ : DecidableEq N) (w : N → ℝ) (χ : N → J → Prop), (∀ c, 0 ≤ w c) ∧
      ∑ c, w c = 1 ∧ (∀ c j k, ρ j ≤ ρ k → χ c j → χ c k) ∧
      ∀ j, (open Classical in ∑ c, if χ c j then w c else 0) = ρ j := by
  classical
  let s : Finset ℝ := univ.image ρ
  have hs : ∀ j, ρ j ∈ s := fun j => mem_image_of_mem _ (mem_univ j)
  obtain ⟨w, hw, h2, h3⟩ := exists_weights s fun x hx => by
    obtain ⟨j, -, rfl⟩ := mem_image.mp hx
    exact h0 j
  have h4 : ∑ c ∈ s, w c ≤ 1 := h3 1 zero_le_one fun x hx => by
    obtain ⟨j, -, rfl⟩ := mem_image.mp hx
    exact h1 j
  refine ⟨Option s, inferInstance, inferInstance, fun c => c.elim (1 - ∑ c ∈ s, w c) fun x => w x,
    fun c j => c.elim False fun x => x.1 ≤ ρ j, ?_, ?_, ?_, fun j => ?_⟩
  · rintro (_ | c)
    · exact sub_nonneg.mpr h4
    · exact hw c
  · rw [Fintype.sum_option]
    simp only [Option.elim]
    rw [sum_coe_sort s w]
    ring
  · rintro (_ | c) j k hjk h
    · exact h
    · exact le_trans h hjk
  · refine Eq.trans ?_ (h2 _ (hs j))
    rw [sum_filter, ← sum_coe_sort s fun c => if c ≤ ρ j then w c else 0, Fintype.sum_option]
    refine (congrArg₂ (· + ·) (ite_eq_right fun h : False => h) (sum_congr rfl fun c _ => ?_)).trans (zero_add _)
    by_cases h : (c : ℝ) ≤ ρ j
    · exact (ite_eq_left h).trans (ite_eq_left h).symm
    · exact (ite_eq_right h).trans (ite_eq_right h).symm

/-! ### Masks -/

section
variable {ι : Type u} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]

/-- The symbols of the conditional averages for a chain of coordinate sets that increases with `ρ`, and the
zero symbol. -/
def IsMask (ρ : J → ℝ) (m : J × Finset ι → ℂ) : Prop :=
  m = 0 ∨ ∃ S : J → Finset ι, (∀ j k, ρ j ≤ ρ k → S j ⊆ S k) ∧ m = fun a => if a.2 ⊆ S a.1 then 1 else 0

omit [Fintype J] [DecidableEq J] in
theorem IsMask.one (ρ : J → ℝ) : IsMask (ι := ι) ρ 1 :=
  Or.inr ⟨fun _ => univ, fun _ _ _ => subset_rfl, by funext a; simp⟩

omit [Fintype ι] [Fintype J] [DecidableEq J] in
theorem IsMask.mul {ρ : J → ℝ} {m m' : J × Finset ι → ℂ} (h : IsMask ρ m) (h' : IsMask ρ m') :
    IsMask ρ (m * m') := by
  rcases h with rfl | ⟨S, hS, rfl⟩
  · exact Or.inl (zero_mul _)
  rcases h' with rfl | ⟨S', hS', rfl⟩
  · exact Or.inl (mul_zero _)
  refine Or.inr ⟨fun j => S j ∩ S' j, fun j k h => inter_subset_inter (hS j k h) (hS' j k h), ?_⟩
  funext a
  simp only [Pi.mul_apply, subset_inter_iff]
  split_ifs <;> simp_all

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {p K : ℝ}

theorem IsMask.bound [Fact (1 ≤ ENNReal.ofReal p)] (hp : 0 < p) (hK : 0 ≤ K) (hS : SteinBound p X K) {ρ : J → ℝ} {m : J × Finset ι → ℂ}
    (h : IsMask ρ m) (f : J → (ι → Bool) → X) :
    ‖randomSum p ι J X (tupleMult ι J X m f)‖ ≤ K * ‖randomSum p ι J X f‖ := by
  rcases h with rfl | ⟨S, hS', rfl⟩
  · rw [map_zero, LinearMap.zero_apply, map_zero]
    rw [norm_zero]
    positivity
  · refine (radMoment_le_iff hp hK _ _).mp ?_
    have h1 := hS.chain S (fun j k => (le_total (ρ j) (ρ k)).imp (hS' j k) (hS' k j)) f
    simp only [condAvg_eq_mult] at h1
    exact h1

omit [DecidableEq J] in
/-- **The semigroup at the times `τ j` is a convex combination of masks.** Here `ρ j = e^{-τ_j}`. -/
theorem exists_mask_representation (ρ : J → ℝ) (h0 : ∀ j, 0 ≤ ρ j) (h1 : ∀ j, ρ j ≤ 1) :
    ∃ (α : Type u) (_ : Fintype α) (_ : DecidableEq α) (l : α → ℝ) (q : α → J × Finset ι → ℂ),
      (∀ b, 0 ≤ l b) ∧ ∑ b, l b = 1 ∧ (∀ b, IsMask ρ (q b)) ∧ (∀ b, q b * q b = q b) ∧
      ∑ b, (l b : ℂ) • q b = fun a => ((ρ a.1 ^ #a.2 : ℝ) : ℂ) := by
  classical
  obtain ⟨N, _, _, w, χ, hw, hw1, hχ, hρ⟩ := exists_thresholds ρ h0 h1
  refine ⟨ι → N, inferInstance, inferInstance, fun v => ∏ i, w (v i),
    fun v a => if a.2 ⊆ univ.filter (fun i => χ (v i) a.1) then 1 else 0,
    fun v => prod_nonneg fun i _ => hw _, ?_, fun v => ?_, fun v => ?_, ?_⟩
  · have := prod_univ_sum (fun _ : ι => (univ : Finset N)) fun _ c => w c
    rw [Fintype.piFinset_univ] at this
    rw [← this]
    simp [hw1]
  · refine Or.inr ⟨fun j => univ.filter fun i => χ (v i) j, fun j k h i hi => ?_, rfl⟩
    rw [mem_filter] at hi ⊢
    exact ⟨hi.1, hχ _ _ _ h hi.2⟩
  · funext a
    simp only [Pi.mul_apply]
    split_ifs <;> simp
  · funext a
    obtain ⟨j, A⟩ := a
    have h2 : ∀ v : ι → N, (∏ i, w (v i)) * (if A ⊆ univ.filter (fun i => χ (v i) j) then (1 : ℝ) else 0) =
        ∏ i, if i ∈ A then (if χ (v i) j then w (v i) else 0) else w (v i) := fun v => by
      split_ifs with h
      · rw [mul_one]
        refine prod_congr rfl fun i _ => ?_
        split_ifs with h3 h4
        · rfl
        · exact absurd (mem_filter.mp (h h3)).2 h4
        · rfl
      · obtain ⟨i, hi, hi'⟩ := not_subset.mp h
        rw [mul_zero, eq_comm]
        refine prod_eq_zero (mem_univ i) ?_
        rw [ite_eq_left hi, ite_eq_right fun h3 => hi' (mem_filter.mpr ⟨mem_univ _, h3⟩)]
    have h3 := prod_univ_sum (fun _ : ι => (univ : Finset N))
      fun i c => if i ∈ A then (if χ c j then w c else 0) else w c
    rw [Fintype.piFinset_univ] at h3
    have h4 : ∀ i, ∑ c, (if i ∈ A then (if χ c j then w c else 0) else w c) = if i ∈ A then ρ j else 1 :=
      fun i => by split_ifs; exacts [hρ j, hw1]
    simp only [h4] at h3
    rw [prod_ite_mem, univ_inter, prod_const] at h3
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [h3, Complex.ofReal_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [← h2 v]
    push_cast
    split_ifs <;> simp

/-- **The real-time `R`-bound**, with the constant of Stein's inequality. -/
theorem SteinBound.realTime (hp : 1 ≤ p) (hK : 0 ≤ K) (hS : SteinBound p X K) (ρ : J → ℝ)
    (h0 : ∀ j, 0 ≤ ρ j) (h1 : ∀ j, ρ j ≤ 1) (f : J → (ι → Bool) → X) :
    ‖randomSum p ι J X (tupleMult ι J X (fun a => ((ρ a.1 ^ #a.2 : ℝ) : ℂ)) f)‖ ≤
      K * ‖randomSum p ι J X f‖ := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  obtain ⟨α, _, _, l, q, hl, hl1, hq, -, h⟩ := exists_mask_representation (ι := ι) ρ h0 h1
  rw [← h]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  refine (norm_sum_weights_le hl _).trans ?_
  calc _ ≤ ∑ b, l b * (K * ‖randomSum p ι J X f‖) :=
        sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ((hq b).bound (by linarith) hK hS f) (hl b)
    _ = _ := by rw [← sum_mul, hl1, one_mul]

end

/-- **The uniform lower bound.** The constant `C` depends on `p` and `K` only: not on the space, the
dimension of the cube, the number of indices, the numbers `ρ j ∈ [0, 1]` or `r ∈ [0, 1]`. -/
theorem exists_lower_bound {p : ℝ} (hp : 1 < p) (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X], SteinBound p X K →
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (J : Type) [Fintype J] [DecidableEq J] (ρ : J → ℝ),
        (∀ j, 0 ≤ ρ j) → (∀ j, ρ j ≤ 1) → ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ∀ f : J → (ι → Bool) → X,
          ‖randomSum p ι J X f‖ ≤ C * ‖randomSum p ι J X
            (tupleMult ι J X (fun a => 1 + ((r * ρ a.1 ^ #a.2 : ℝ) : ℂ)) f)‖ := by
  have hp0 : 0 < p := by linarith
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp.le⟩
  set K' := max K 1 with hK'
  have hK1 : 1 ≤ K' := le_max_right _ _
  have hK0 : 0 < K' := by linarith
  set δ : ℝ := 1 / (2 * K' * (1 + K')) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨n, a, hn, ha0, ha, hr⟩ := exists_radBound hp K hK hδ0
  refine ⟨(2 * n + 1) * K', ?_, fun X _ _ hS ι _ _ J _ _ ρ h0 h1 r hr0 hr1 f => ?_⟩
  · have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  obtain ⟨α, _, _, l, q, hl, hl1, hq, hq2, h⟩ := exists_mask_representation (ι := ι) ρ h0 h1
  let l' : Option α → ℝ := fun b => b.elim (1 - r) fun b => r * l b
  let q' : Option α → J × Finset ι → ℂ := fun b => b.elim 0 q
  have hq' : ∀ b, IsMask ρ (q' b) := by
    rintro (_ | b)
    · exact Or.inl rfl
    · exact hq b
  have hsum : (fun a : J × Finset ι => 1 + ((r * ρ a.1 ^ #a.2 : ℝ) : ℂ)) = 1 + ∑ b, (l' b : ℂ) • q' b := by
    rw [Fintype.sum_option]
    simp only [l', q', Option.elim, smul_zero, zero_add, Complex.ofReal_mul, mul_smul, ← smul_sum]
    rw [h]
    funext a
    simp
  rw [hsum]
  refine norm_le_of_convexCombination (tupleMult ι J X) (randomSum p ι J X) (l := l') (q := q') ?_ ?_ ?_
    hK0.le hn (fun t a v => ?_) (fun u M hu => ?_) f
  · rintro (_ | b)
    · exact sub_nonneg.mpr hr1
    · exact mul_nonneg hr0 (hl b)
  · rw [Fintype.sum_option]
    simp only [l', Option.elim, ← mul_sum, hl1]
    ring
  · rintro (_ | b)
    · exact mul_zero _
    · exact hq2 b
  · have hm : IsMask ρ (∏ i ∈ t, q' (a i)) :=
      prod_induction _ (IsMask ρ) (fun _ _ => IsMask.mul) (IsMask.one ρ) fun i _ => hq' _
    exact (hm.bound hp0 hK hS v).trans (by gcongr; exact le_max_left _ _)
  · have h2 := mean_norm_randomSum_le hp hn hδ0 ha0 ha (hr X hS) u _ hu
    calc _ ≤ K' * (δ * n * ((1 + K') * M)) := mul_le_mul_of_nonneg_left h2 hK0.le
      _ = _ := by
        rw [hδ]
        field_simp

end WalshAnalyticityIteratedStein
