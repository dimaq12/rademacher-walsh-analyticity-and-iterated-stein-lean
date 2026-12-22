import WalshAnalyticityIteratedStein.Walsh

/-!
# The dyadic Stein inequality for chains of coordinate sets

The dyadic Stein inequality is stated for the averages over the last coordinates of the cubes
`Fin d → Bool`. By a permutation of the coordinates it holds, with the same constant, for the averages
`condAvg (S j)` over any finite cube, if the sets `S j` form a chain.
-/

open Finset

namespace WalshAnalyticityIteratedStein

section
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {J J' : Type*} [Fintype J]
  [DecidableEq J] [Fintype J'] [DecidableEq J'] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {p K : ℝ}

/-- The `p`-th moment of a random sum of functions on the cube, over the signs and the cube. -/
noncomputable def radMoment (p : ℝ) (f : J → (ι → Bool) → X) : ℝ :=
  mean fun s : J → Bool => mean fun x => ‖∑ j, sgn (s j) • f j x‖ ^ p

theorem radMoment_nonneg (f : J → (ι → Bool) → X) : 0 ≤ radMoment p f :=
  mean_nonneg fun _ => mean_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _

/-- Signs can be absorbed. -/
theorem radMoment_sgn (c : J → Bool) (f : J → (ι → Bool) → X) :
    radMoment p (fun j x => sgn (c j) • f j x) = radMoment p f := by
  rw [radMoment, ← mean_twist c]
  simp only [sgn_beq, smul_smul, mul_assoc, sgn_mul_self, mul_one, radMoment]

theorem radMoment_reindex (e : J ≃ J') (f : J' → (ι → Bool) → X) :
    radMoment p (fun j => f (e j)) = radMoment p f := by
  rw [radMoment, ← mean_reindex e.symm, radMoment]
  refine congrArg mean (funext fun s => congrArg mean (funext fun x => ?_))
  rw [← e.sum_comp]
  rfl

theorem radMoment_cube_reindex (e : ι ≃ κ) (f : J → (κ → Bool) → X) :
    radMoment p (fun j (y : ι → Bool) => f j (y ∘ e.symm)) = radMoment p f := by
  refine congrArg mean (funext fun s => ?_)
  exact mean_reindex e fun x => ‖∑ j, sgn (s j) • f j x‖ ^ p

theorem condAvg_reindex {E : Type*} [AddCommGroup E] [Module ℝ E] (e : ι ≃ κ) (S : Finset κ) (T : Finset ι)
    (h : ∀ i, i ∈ T ↔ e i ∈ S) (f : (κ → Bool) → E) (y : ι → Bool) :
    condAvg S f (y ∘ e.symm) = condAvg T (fun z => f (z ∘ e.symm)) y := by
  rw [condAvg, ← mean_reindex e]
  refine congrArg mean (funext fun z => congrArg f (funext fun k => ?_))
  have h1 := h (e.symm k)
  rw [e.apply_symm_apply] at h1
  simp only [merge, Function.comp, h1]

end

/-- **The dyadic Stein inequality** with constant `K` in `L^p(X)`, for the cubes of all dimensions. The
indices `τ j` may be repeated. The moment over the signs has the order `p`. -/
def SteinBound (p : ℝ) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (K : ℝ) : Prop :=
  ∀ (d : ℕ) ⦃J : Type⦄ [Fintype J] [DecidableEq J] (τ : J → ℕ) (f : J → (Fin d → Bool) → X),
    radMoment p (fun j => condAvg (univ.filter fun i => i.val < τ j) (f j)) ≤ K ^ p * radMoment p f

/-- The members of a chain of finite sets are initial segments for a suitable enumeration. -/
theorem exists_enumeration {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] (S : J → Finset ι)
    (hS : ∀ j k, S j ⊆ S k ∨ S k ⊆ S j) :
    ∃ (e : Fin (Fintype.card ι) ≃ ι) (τ : J → ℕ), ∀ j i, e i ∈ S j ↔ i.val < τ j := by
  classical
  let e₀ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let h : Fin (Fintype.card ι) → ℕ := fun k => #{j | e₀ k ∉ S j}
  let e : Fin (Fintype.card ι) ≃ ι := (Tuple.sort h).trans e₀
  have hm : ∀ {k k'}, k ≤ k' → #{j | e k ∉ S j} ≤ #{j | e k' ∉ S j} := fun hk => Tuple.monotone_sort h hk
  have hl : ∀ j k k', k ≤ k' → e k' ∈ S j → e k ∈ S j := fun j k k' hk hk' => by
    by_contra hc
    have h1 : univ.filter (fun i => e k' ∉ S i) ⊂ univ.filter fun i => e k ∉ S i := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun i hi => ?_, fun he => ?_⟩
      · rw [mem_filter] at hi ⊢
        refine ⟨mem_univ _, fun h2 => ?_⟩
        rcases hS i j with h3 | h3
        · exact hc (h3 h2)
        · exact hi.2 (h3 hk')
      · have : j ∈ univ.filter fun i => e k ∉ S i := by simp [hc]
        rw [← he] at this
        simp [hk'] at this
    exact absurd (hm hk) (not_le.mpr (card_lt_card h1))
  refine ⟨e, fun j => #{k | e k ∈ S j}, fun j i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · have h1 : Iic i ⊆ univ.filter fun k => e k ∈ S j := fun k hk => by
      simp only [mem_filter, mem_univ, true_and]
      exact hl j k i (mem_Iic.mp hk) hi
    have := card_le_card h1
    rw [Fin.card_Iic] at this
    exact Nat.lt_of_succ_le this
  · by_contra hc
    have h1 : (univ.filter fun k => e k ∈ S j) ⊆ Iio i := fun k hk => by
      rw [mem_filter] at hk
      rw [mem_Iio]
      by_contra h2
      exact hc (hl j i k (not_lt.mp h2) hk.2)
    have := card_le_card h1
    rw [Fin.card_Iio] at this
    exact absurd hi (not_lt.mpr this)

/-- **The Stein inequality for chains**, with the constant of the dyadic inequality. -/
theorem SteinBound.chain {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {p K : ℝ}
    (h : SteinBound p X K) {ι : Type*} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
    (S : J → Finset ι) (hS : ∀ j k, S j ⊆ S k ∨ S k ⊆ S j) (f : J → (ι → Bool) → X) :
    radMoment p (fun j => condAvg (S j) (f j)) ≤ K ^ p * radMoment p f := by
  obtain ⟨e, τ, he⟩ := exists_enumeration S hS
  rw [← radMoment_cube_reindex e, ← radMoment_cube_reindex e f]
  have h1 := h _ τ fun j (y : Fin (Fintype.card ι) → Bool) => f j (y ∘ e.symm)
  refine le_trans (le_of_eq ?_) h1
  refine congrArg (radMoment p) (funext fun j => funext fun y => ?_)
  exact condAvg_reindex e (S j) _ (fun i => by simp [he]) (f j) y

end WalshAnalyticityIteratedStein
