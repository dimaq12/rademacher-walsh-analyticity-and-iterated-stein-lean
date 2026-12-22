import WalshAnalyticityIteratedStein.KConvexity

/-!
# One-sided and two-sided unconditionality of dyadic martingale differences

All martingales are dyadic, that is, they are adapted to the coordinate filtration of a cube. The upper
randomised inequality in `L^p(X)` implies the dyadic Stein inequality with the same constant. At the exponent
`2` the upper inequalities for `X` and for its dual together are equivalent to the two-sided unconditionality of
martingale differences in `X`. With the self-duality of the Stein property this gives an equivalence between
two statements that are quantified over all spaces.
-/

open Finset

namespace WalshAnalyticityIteratedStein

universe u

/-! ### The differences -/

/-- The martingale difference of the `k`-th coordinate of the cube. -/
noncomputable def diff {d : ℕ} {X : Type*} [AddCommGroup X] [Module ℝ X] (k : Fin d) (f : (Fin d → Bool) → X)
    (x : Fin d → Bool) : X :=
  condAvg (univ.filter fun i => i.val < k.val + 1) f x - condAvg (univ.filter fun i => i.val < k.val) f x

theorem sum_diff {d : ℕ} {X : Type*} [AddCommGroup X] [Module ℝ X] (f : (Fin d → Bool) → X) (x : Fin d → Bool) :
    ∑ k, diff k f x = f x - mean f := by
  have h := Finset.sum_range_sub (fun n => condAvg (univ.filter fun i : Fin d => i.val < n) f x) d
  rw [← Fin.sum_univ_eq_sum_range (fun n => condAvg (univ.filter fun i : Fin d => i.val < n + 1) f x -
    condAvg (univ.filter fun i : Fin d => i.val < n) f x)] at h
  have h1 : (univ.filter fun i : Fin d => i.val < d) = univ := by ext i; simp
  have h2 : (univ.filter fun i : Fin d => i.val < 0) = ∅ := by ext i; simp
  have h3 : condAvg ∅ f x = mean f := by
    refine congrArg mean (funext fun y => congrArg f (funext fun i => ?_))
    simp [merge]
  rw [h1, h2, condAvg_univ, h3] at h
  exact h

/-- **The upper randomised inequality** for dyadic martingale differences in `L^p(X)`, with constant `C`. -/
def UmdPlusBound (p : ℝ) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (C : ℝ) : Prop :=
  ∀ (d : ℕ) (f : (Fin d → Bool) → X),
    radMoment p (fun k => diff k f) ≤ C ^ p * mean fun x => ‖∑ k, diff k f x‖ ^ p

theorem diff_smul {d : ℕ} {X : Type*} [AddCommGroup X] [Module ℝ X] (k : Fin d) (c : ℝ) (f : (Fin d → Bool) → X)
    (x : Fin d → Bool) : diff k (fun x => c • f x) x = c • diff k f x := by
  simp only [diff, condAvg_smul, smul_sub]

/-- **Unconditionality of dyadic martingale differences** in `L^p(X)`, with constant `C`. -/
def UmdBound (p : ℝ) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (C : ℝ) : Prop :=
  ∀ (d : ℕ) (η : Fin d → Bool) (f : (Fin d → Bool) → X),
    (mean fun x => ‖∑ k, sgn (η k) • diff k f x‖ ^ p) ≤ C ^ p * mean fun x => ‖∑ k, diff k f x‖ ^ p

theorem UmdBound.umdPlus {p C : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (h : UmdBound p X C) :
    UmdPlusBound p X C := fun d f =>
  (mean_mono fun s => h d s f).trans (le_of_eq (mean_const _))

/-! ### The upper inequality implies the Stein inequality -/

section
variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The conditional averages of a random sum over a joint cube. -/
theorem condAvg_randomSum (S : Finset (ι ⊕ J)) (T : Finset ι) (hT : ∀ i, i ∈ T ↔ Sum.inl i ∈ S)
    (f : J → (ι → Bool) → X) (z : ι ⊕ J → Bool) :
    condAvg S (fun z => ∑ j, sgn (z (Sum.inr j)) • f j (z ∘ Sum.inl)) z =
      ∑ j, (if Sum.inr j ∈ S then sgn (z (Sum.inr j)) else 0) • condAvg T (f j) (z ∘ Sum.inl) := by
  rw [condAvg_sum]
  refine sum_congr rfl fun j _ => ?_
  have h1 : ∀ (s : ι → Bool) (t : J → Bool), merge S z (Sum.elim s t) ∘ Sum.inl = merge T (z ∘ Sum.inl) s := fun s t => by
    funext i
    simp only [merge, Function.comp, Sum.elim_inl, hT]
  have h2 : ∀ (s : ι → Bool) (t : J → Bool), merge S z (Sum.elim s t) (Sum.inr j) =
      if Sum.inr j ∈ S then z (Sum.inr j) else t j := fun s t => rfl
  rw [condAvg, mean_sum_index]
  simp only [h1, h2]
  split_ifs with h3
  · simp only [mean_const, mean_smul]
    rfl
  · have h4 : mean (fun t : J → Bool => sgn (t j)) = 0 := by
      refine mean_eq_zero_of_flip j _ fun s => ?_
      simp
    simp only [mean_smul_const, h4, zero_smul, mean_const]

/-- Conditional averages do not increase moments. -/
theorem mean_condAvg_le {p : ℝ} (hp : 1 ≤ p) (S : Finset ι) (Φ : (ι → Bool) → X) :
    (mean fun s => ‖condAvg S Φ s‖ ^ p) ≤ mean fun s => ‖Φ s‖ ^ p := by
  have h1 := mean_prod fun z : (ι → Bool) × (ι → Bool) => ‖Φ (exchange S z).1‖ ^ p
  have h2 := mean_equiv (exchange S) fun z : (ι → Bool) × (ι → Bool) => ‖Φ z.1‖ ^ p
  have h3 := mean_prod fun z : (ι → Bool) × (ι → Bool) => ‖Φ z.1‖ ^ p
  simp only [mean_const] at h3
  rw [← h3, ← h2, h1]
  exact mean_mono fun s => norm_mean_rpow_le hp fun y => Φ (merge S s y)

/-- Terms of a random sum may be omitted. -/
theorem mean_omit_le {β : Type*} [Fintype β] [DecidableEq β] {p : ℝ} (hp : 1 ≤ p) {g : J → β}
    (hg : Function.Injective g) (v : β → X) :
    (mean fun s : J → Bool => ‖∑ j, sgn (s j) • v (g j)‖ ^ p) ≤ mean fun s : β → Bool => ‖∑ b, sgn (s b) • v b‖ ^ p := by
  rw [← mean_comp_injective hg fun s : J → Bool => ‖∑ j, sgn (s j) • v (g j)‖ ^ p]
  let S : Finset β := univ.map ⟨g, hg⟩
  have h1 : ∀ s : β → Bool, ∑ j, sgn ((s ∘ g) j) • v (g j) =
      condAvg S (fun s : β → Bool => ∑ b, sgn (s b) • v b) s := fun s => by
    have h2 : ∀ b, condAvg S (fun s : β → Bool => sgn (s b) • v b) s = (if b ∈ S then sgn (s b) else 0) • v b := fun b => by
      have h3 := congrFun (condAvg_walsh_smul S {b} (v b)) s
      simpa only [walsh_singleton, singleton_subset_iff] using h3
    rw [condAvg_sum]
    simp only [h2, ite_smul, zero_smul]
    rw [sum_ite_mem, univ_inter, sum_map]
    rfl
  simp only [h1]
  exact mean_condAvg_le hp S _

end

/-- **The upper randomised inequality implies the dyadic Stein inequality**, with the same constant. -/
theorem UmdPlusBound.stein {p C : ℝ} (hp : 1 ≤ p) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : UmdPlusBound p X C) : SteinBound p X C := by
  intro d J _ _ τ f
  have hp0 : p ≠ 0 := by linarith
  -- the coordinate `r_j` is placed directly before the coordinate with the index `τ j`
  let key : Fin d ⊕ J → ℕ := Sum.elim (fun i => 2 * i.val + 1) fun j => 2 * τ j
  let n := Fintype.card (Fin d ⊕ J)
  let e₀ : Fin n ≃ Fin d ⊕ J := (Fintype.equivFin _).symm
  let e : Fin n ≃ Fin d ⊕ J := (Tuple.sort (key ∘ e₀)).trans e₀
  have hmono : Monotone (key ∘ e) := Tuple.monotone_sort (key ∘ e₀)
  let F : (Fin d ⊕ J → Bool) → X := fun z => ∑ j, sgn (z (Sum.inr j)) • f j (z ∘ Sum.inl)
  let G : (Fin n → Bool) → X := fun y => F (y ∘ e.symm)
  let T : J → Finset (Fin d) := fun j => univ.filter fun i => i.val < τ j
  let pos : J → Fin n := fun j => e.symm (Sum.inr j)
  have hpos : Function.Injective pos := fun j j' hjj => Sum.inr_injective (e.symm.injective hjj)
  have hinl : ∀ (j : J) (i : Fin d), e.symm (Sum.inl i) < pos j ↔ i.val < τ j := fun j i => by
    have h1 : key (Sum.inl i) = 2 * i.val + 1 := rfl
    have h2 : key (Sum.inr j) = 2 * τ j := rfl
    constructor
    · intro h3
      have h4 := hmono h3.le
      simp only [Function.comp, pos, Equiv.apply_symm_apply, h1, h2] at h4
      omega
    · intro h3
      by_contra h4
      have h5 := hmono (not_lt.mp h4)
      simp only [Function.comp, pos, Equiv.apply_symm_apply, h1, h2] at h5
      omega
  have hmeanF : mean F = 0 := by
    have h1 : ∀ j, mean (fun z : Fin d ⊕ J → Bool => sgn (z (Sum.inr j)) • f j (z ∘ Sum.inl)) = 0 := fun j => by
      refine mean_eq_zero_of_flip (Sum.inr j) _ fun s => ?_
      have h2 : (fun i : Fin d ⊕ J => s i == decide (i ≠ Sum.inr j)) ∘ Sum.inl = s ∘ Sum.inl := by
        funext i
        simp
      rw [h2]
      simp
    simp only [F]
    rw [mean_sum]
    exact sum_eq_zero fun j _ => h1 j
  -- the differences of the coordinates `r_j`
  have hdiff : ∀ (j : J) (y : Fin n → Bool), diff (pos j) G y =
      sgn (y (pos j)) • condAvg (T j) (f j) ((y ∘ e.symm) ∘ Sum.inl) := fun j y => by
    have hy : y = ((y ∘ e.symm) ∘ e.symm.symm) := by funext i; simp
    let S : ℕ → Finset (Fin d ⊕ J) := fun m => univ.filter fun c => (e.symm c).val < m
    have h1 : ∀ m, condAvg (univ.filter fun i : Fin n => i.val < m) G y = condAvg (S m) F (y ∘ e.symm) := fun m =>
      (condAvg_reindex e (S m) _ (fun i => by simp [S]) F y).symm
    have hT1 : ∀ i, i ∈ T j ↔ Sum.inl i ∈ S (pos j).val := fun i => by
      simp only [T, S, mem_filter, mem_univ, true_and]
      exact (hinl j i).symm
    have hT2 : ∀ i, i ∈ T j ↔ Sum.inl i ∈ S ((pos j).val + 1) := fun i => by
      rw [hT1]
      simp only [S, mem_filter, mem_univ, true_and]
      have h2 : e.symm (Sum.inl i) ≠ pos j := fun h3 => by
        have := e.symm.injective h3
        simp at this
      have h3 : (e.symm (Sum.inl i)).val ≠ (pos j).val := fun h4 => h2 (Fin.ext h4)
      omega
    rw [diff, h1, h1, condAvg_randomSum _ (T j) hT1, condAvg_randomSum _ (T j) hT2, ← sum_sub_distrib,
      sum_eq_single j]
    · have h2 : Sum.inr j ∈ S ((pos j).val + 1) := by simp [S, pos]
      have h3 : Sum.inr j ∉ S (pos j).val := by simp [S, pos]
      rw [ite_eq_left h2, ite_eq_right h3, zero_smul, sub_zero]
      rfl
    · intro l _ hl
      have h2 : Sum.inr l ∈ S ((pos j).val + 1) ↔ Sum.inr l ∈ S (pos j).val := by
        simp only [S, mem_filter, mem_univ, true_and]
        have h3 : (e.symm (Sum.inr l)).val ≠ (pos j).val := fun h4 => hl (hpos (Fin.ext h4))
        omega
      simp only [h2, sub_self]
    · simp
  have h1 := h n G
  have h2 : (mean fun y => ‖∑ k, diff k G y‖ ^ p) = radMoment p f := by
    have h3 : mean G = 0 := (mean_reindex e F).trans hmeanF
    simp only [sum_diff, h3, sub_zero]
    rw [mean_reindex e fun z => ‖F z‖ ^ p, mean_sum_index, mean_comm]
    rfl
  rw [h2] at h1
  refine le_trans ?_ h1
  -- omit the signs of the other coordinates
  have h3 : ∀ y : Fin n → Bool, (mean fun s : J → Bool => ‖∑ j, sgn (s j) • diff (pos j) G y‖ ^ p) ≤
      mean fun s : Fin n → Bool => ‖∑ k, sgn (s k) • diff k G y‖ ^ p := fun y =>
    mean_omit_le hp hpos fun k => diff k G y
  have h4 : radMoment p (fun k => diff k G) = mean fun y => mean fun s : Fin n → Bool => ‖∑ k, sgn (s k) • diff k G y‖ ^ p :=
    mean_comm _
  rw [h4]
  refine le_trans (le_of_eq ?_) (mean_mono h3)
  have h5 : ∀ y : Fin n → Bool, (mean fun s : J → Bool => ‖∑ j, sgn (s j) • diff (pos j) G y‖ ^ p) =
      mean fun s : J → Bool => ‖∑ j, sgn (s j) • condAvg (T j) (f j) ((y ∘ e.symm) ∘ Sum.inl)‖ ^ p := fun y => by
    rw [← mean_twist fun j => y (pos j)]
    refine congrArg mean (funext fun s => ?_)
    simp only [hdiff, sgn_beq, smul_smul]
    congr 2
    refine sum_congr rfl fun j _ => ?_
    rw [mul_assoc, sgn_mul_self, mul_one]
  simp only [h5]
  rw [mean_reindex e fun z : Fin d ⊕ J → Bool =>
    mean fun s : J → Bool => ‖∑ j, sgn (s j) • condAvg (T j) (f j) (z ∘ Sum.inl)‖ ^ p,
    mean_comp_injective Sum.inl_injective fun x : Fin d → Bool =>
      mean fun s : J → Bool => ‖∑ j, sgn (s j) • condAvg (T j) (f j) x‖ ^ p, mean_comm]
  rfl

/-! ### Duality -/

section duality
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Functions with values in the space are normed by functions with values in the dual space. -/
theorem mean_sq_le_of_dual_pairing {Ω : Type*} [Fintype Ω] (F : Ω → X) {B : ℝ}
    (h : ∀ G : Ω → StrongDual ℂ X, ‖mean fun ω => G ω (F ω)‖ ^ 2 ≤ B * mean fun ω => ‖G ω‖ ^ (2 : ℝ)) (hB : 0 ≤ B) :
    (mean fun ω => ‖F ω‖ ^ (2 : ℝ)) ≤ B := by
  have h0 := mean_sq_le_of_pairing (X := StrongDual ℂ X)
    (fun ω => NormedSpace.inclusionInDoubleDualLi (E := X) ℂ (F ω)) hB fun G => by
      refine le_trans (le_of_eq ?_) (h G)
      rfl
  simpa only [LinearIsometry.norm_map] using h0

theorem mean_pairing_diff {d : ℕ} (k : Fin d) (g : (Fin d → Bool) → StrongDual ℂ X) (f : (Fin d → Bool) → X) :
    (mean fun x => diff k g x (f x)) = mean fun x => g x (diff k f x) := by
  simp only [diff, sub_apply, map_sub, mean_sub, mean_pairing_condAvg]

theorem condAvg_condAvg {ι : Type*} [Fintype ι] [DecidableEq ι] (S T : Finset ι) (f : (ι → Bool) → X) :
    condAvg S (condAvg T f) = condAvg (S ∩ T) f := by
  rw [condAvg_eq_mult, condAvg_eq_mult, condAvg_eq_mult, mult_mult]
  congr 1
  funext A
  simp only [Pi.mul_apply, subset_inter_iff]
  split_ifs <;> simp_all

/-- Two different difference operators are orthogonal, and each is a projection. -/
theorem diff_diff {d : ℕ} (k l : Fin d) (f : (Fin d → Bool) → X) :
    diff k (diff l f) = if k = l then diff k f else 0 := by
  have hs : ∀ (l : Fin d) (g : (Fin d → Bool) → X), diff l g =
      mult (fun A => if l ∈ A ∧ ∀ i ∈ A, i ≤ l then 1 else 0) g := fun l g => by
    funext x
    rw [diff, condAvg_eq_mult, condAvg_eq_mult, mult, mult, mult, ← sum_sub_distrib]
    refine sum_congr rfl fun A _ => ?_
    rw [← sub_smul]
    congr 1
    have h1 : A ⊆ univ.filter (fun i : Fin d => i.val < l.val + 1) ↔ ∀ i ∈ A, i ≤ l := by
      simp only [subset_iff, mem_filter, mem_univ, true_and, Fin.le_def, Nat.lt_succ_iff]
    have h2 : A ⊆ univ.filter (fun i : Fin d => i.val < l.val) ↔ l ∉ A ∧ ∀ i ∈ A, i ≤ l := by
      simp only [subset_iff, mem_filter, mem_univ, true_and, Fin.le_def]
      constructor
      · intro h
        exact ⟨fun h3 => lt_irrefl _ (h h3), fun i hi => (h hi).le⟩
      · rintro ⟨h, h'⟩ i hi
        refine lt_of_le_of_ne (h' i hi) fun h3 => h ?_
        rwa [← Fin.ext h3]
    simp only [h1, h2]
    by_cases h3 : l ∈ A <;> by_cases h4 : ∀ i ∈ A, i ≤ l <;> simp [h3, h4]
  rw [hs l, hs k, mult_mult]
  split_ifs with h
  · subst h
    rw [hs k]
    congr 1
    funext A
    simp only [Pi.mul_apply]
    split_ifs <;> simp
  · have h1 : ((fun A : Finset (Fin d) => if k ∈ A ∧ ∀ i ∈ A, i ≤ k then (1 : ℂ) else 0) *
        fun A => if l ∈ A ∧ ∀ i ∈ A, i ≤ l then 1 else 0) = 0 := by
      funext A
      simp only [Pi.mul_apply, Pi.zero_apply]
      split_ifs with h2 h3
      · exact absurd (le_antisymm (h3.2 k h2.1) (h2.2 l h3.1)) h
      all_goals simp
    rw [h1]
    funext x
    simp [mult]

theorem mean_norm_sub_mean_sq_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] (g : Ω → X) :
    (mean fun ω => ‖g ω - mean g‖ ^ (2 : ℝ)) ≤ 2 ^ (2 : ℝ) * mean fun ω => ‖g ω‖ ^ (2 : ℝ) := by
  have h1 : ‖mean g‖ ^ (2 : ℝ) ≤ mean fun ω => ‖g ω‖ ^ (2 : ℝ) := norm_mean_rpow_le one_le_two g
  calc (mean fun ω => ‖g ω - mean g‖ ^ (2 : ℝ)) ≤ mean fun ω => 2 * ‖g ω‖ ^ (2 : ℝ) + 2 * ‖mean g‖ ^ (2 : ℝ) :=
        mean_mono fun ω => by
          have h2 := norm_sub_le (g ω) (mean g)
          simp only [Real.rpow_two]
          nlinarith [norm_nonneg (g ω - mean g), sq_nonneg (‖g ω‖ - ‖mean g‖)]
    _ = 2 * (mean fun ω => ‖g ω‖ ^ (2 : ℝ)) + 2 * ‖mean g‖ ^ (2 : ℝ) := by rw [mean_add, mean_mul, mean_const]
    _ ≤ _ := by
      have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
      rw [h4]
      linarith

/-- **The upper inequalities for the space and its dual give unconditionality**, with the constant
`2 C C'`. -/
theorem UmdPlusBound.umd {C C' : ℝ} (hC : 0 ≤ C) (hC' : 0 ≤ C') (h : UmdPlusBound 2 X C)
    (h' : UmdPlusBound 2 (StrongDual ℂ X) C') : UmdBound 2 X (2 * C' * C) := by
  intro d η f
  have hm : 0 ≤ mean fun x => ‖∑ k, diff k f x‖ ^ (2 : ℝ) := mean_nonneg fun x => by positivity
  refine mean_sq_le_of_dual_pairing _ (fun G => ?_) (by positivity)
  let u : Fin d → (Fin d → Bool) → X := fun k x => sgn (η k) • diff k f x
  have h1 : ∀ k, (mean fun x => G x (u k x)) = mean fun x => diff k G x (u k x) := fun k => by
    rw [mean_pairing_diff]
    refine congrArg mean (funext fun x => congrArg (G x) ?_)
    have h2 : diff k (u k) x = sgn (η k) • diff k (diff k f) x := diff_smul k _ _ x
    rw [h2, diff_diff, ite_eq_left rfl]
  have h2 : (mean fun x => G x (∑ k, sgn (η k) • diff k f x)) =
      mean fun ω : (Fin d → Bool) × (Fin d → Bool) =>
        (∑ i, sgn (ω.1 i) • diff i G ω.2) (∑ j, sgn (ω.1 j) • u j ω.2) := by
    rw [mean_prod, mean_pairing_signs]
    simp only [← h1, map_sum]
    exact mean_sum _ _
  rw [h2]
  refine (norm_mean_pairing_sq_le _ _).trans ?_
  rw [← radMoment_eq_mean_prod fun k => diff k G, ← radMoment_eq_mean_prod u, radMoment_sgn η fun k => diff k f]
  have h3 : radMoment 2 (fun k => diff k G) ≤ C' ^ (2 : ℝ) * (2 ^ (2 : ℝ) * mean fun x => ‖G x‖ ^ (2 : ℝ)) := by
    refine (h' d G).trans ?_
    simp only [sum_diff]
    gcongr
    exact mean_norm_sub_mean_sq_le G
  calc _ ≤ (C' ^ (2 : ℝ) * (2 ^ (2 : ℝ) * mean fun x => ‖G x‖ ^ (2 : ℝ))) *
        (C ^ (2 : ℝ) * mean fun x => ‖∑ k, diff k f x‖ ^ (2 : ℝ)) :=
        mul_le_mul h3 (h d f) (radMoment_nonneg _)
          (mul_nonneg (by positivity) (mul_nonneg (by positivity) (mean_nonneg fun x => by positivity)))
    _ = _ := by rw [Real.mul_rpow (by positivity) hC, Real.mul_rpow zero_le_two hC']; ring

/-- Unconditionality passes to the dual space, with a factor `2`. -/
theorem UmdBound.dual {C : ℝ} (hC : 0 ≤ C) (h : UmdBound 2 X C) : UmdBound 2 (StrongDual ℂ X) (2 * C) := by
  intro d η g
  have hm : 0 ≤ mean fun x => ‖∑ k, diff k g x‖ ^ (2 : ℝ) := mean_nonneg fun x => by positivity
  refine mean_sq_le_of_pairing _ (by positivity) fun F => ?_
  have h1 : (mean fun x => (∑ k, sgn (η k) • diff k g x) (F x)) =
      mean fun x => (∑ k, diff k g x) (∑ k, sgn (η k) • diff k F x) := by
    have h2 : ∀ k, (mean fun x => (sgn (η k) • diff k g x) (F x)) =
        mean fun x => (∑ l, diff l g x) (sgn (η k) • diff k F x) := fun k => by
      have h3 : ∀ l, (mean fun x => diff l g x (diff k F x)) =
          if k = l then mean fun x => g x (diff k F x) else 0 := fun l => by
        have h4 := mean_pairing_diff l g (diff k F)
        rw [diff_diff] at h4
        rw [h4]
        by_cases h5 : k = l
        · subst h5
          simp
        · rw [ite_eq_right (Ne.symm h5), ite_eq_right h5]
          simp only [Pi.zero_apply, map_zero]
          exact mean_const _
      have h4 : ∀ x, (∑ l, diff l g x) (sgn (η k) • diff k F x) =
          ∑ l, sgn (η k) • diff l g x (diff k F x) := fun x => by
        simp only [_root_.sum_apply, ← Complex.coe_smul, map_smul, smul_sum]
      simp only [h4, smul_apply]
      rw [mean_sum]
      simp only [mean_smul, h3, mean_pairing_diff, smul_ite, smul_zero, sum_ite_eq, mem_univ, ite_true]
    simp only [_root_.sum_apply]
    rw [mean_sum]
    simp only [h2]
    rw [← mean_sum]
    refine congrArg mean (funext fun x => ?_)
    simp only [map_sum, _root_.sum_apply]
    exact sum_comm
  rw [h1]
  refine (norm_mean_pairing_sq_le _ _).trans ?_
  have h2 : (mean fun x => ‖∑ k, sgn (η k) • diff k F x‖ ^ (2 : ℝ)) ≤
      C ^ (2 : ℝ) * (2 ^ (2 : ℝ) * mean fun x => ‖F x‖ ^ (2 : ℝ)) := by
    refine (h d η F).trans ?_
    simp only [sum_diff]
    gcongr
    exact mean_norm_sub_mean_sq_le F
  calc _ ≤ (mean fun x => ‖∑ k, diff k g x‖ ^ (2 : ℝ)) *
        (C ^ (2 : ℝ) * (2 ^ (2 : ℝ) * mean fun x => ‖F x‖ ^ (2 : ℝ))) := by gcongr
    _ = _ := by rw [Real.mul_rpow zero_le_two hC]; ring

end duality

/-! ### Properties of spaces -/

/-- The upper randomised property for dyadic martingales, at the exponent `2`. -/
def HasUmdPlus (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop := ∃ C : ℝ, 0 ≤ C ∧ UmdPlusBound 2 X C

/-- Unconditionality of dyadic martingale differences, at the exponent `2`. -/
def HasUmd (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop := ∃ C : ℝ, 0 ≤ C ∧ UmdBound 2 X C

theorem HasUmd.hasUmdPlus {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (h : HasUmd X) : HasUmdPlus X := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, h.umdPlus⟩

theorem HasUmdPlus.hasStein {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (h : HasUmdPlus X) : HasStein X := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, h.stein one_le_two⟩

/-- **Two-sided unconditionality in `X` is the upper property for both `X` and its dual.** -/
theorem hasUmd_iff_hasUmdPlus_and_dual (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    HasUmd X ↔ HasUmdPlus X ∧ HasUmdPlus (StrongDual ℂ X) := by
  constructor
  · intro h
    obtain ⟨C, hC, h'⟩ := id h
    exact ⟨h.hasUmdPlus, 2 * C, by positivity, (h'.dual hC).umdPlus⟩
  · rintro ⟨⟨C, hC, h⟩, C', hC', h'⟩
    exact ⟨2 * C' * C, by positivity, h.umd hC hC' h'⟩

/-- **The equivalence of the two implications for all Banach spaces.** It does not assert that either holds. -/
theorem forall_stein_umdPlus_iff_forall_stein_umd :
    (∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X], HasStein X → HasUmdPlus X) ↔
      ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X], HasStein X → HasUmd X := by
  constructor
  · intro h X _ _ _ hS
    exact (hasUmd_iff_hasUmdPlus_and_dual X).mpr ⟨h X hS, h (StrongDual ℂ X) ((hasStein_dual_iff X).mpr hS)⟩
  · intro h X _ _ _ hS
    exact (h X hS).hasUmdPlus

end WalshAnalyticityIteratedStein
