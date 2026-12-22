import WalshAnalyticityIteratedStein.Averages

/-!
# Walsh functions, conditional averages and Walsh multipliers

On the cube `ι → Bool` with the uniform probability, `condAvg S f` is the average of `f` over the
coordinates outside `S`. The Walsh functions `walsh A`, `A ⊆ ι`, give an expansion of every function on
the cube with values in a complex vector space, and `condAvg S` is the Walsh multiplier with symbol
`1` for `A ⊆ S` and `0` otherwise.
-/

open Finset

namespace WalshAnalyticityIteratedStein

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The point with the coordinates of `x` in `S` and those of `y` outside `S`. -/
def merge (S : Finset ι) (x y : ι → Bool) : ι → Bool := fun i => if i ∈ S then x i else y i

section real
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The average over the coordinates outside `S`. -/
noncomputable def condAvg (S : Finset ι) (f : (ι → Bool) → E) (x : ι → Bool) : E :=
  mean fun y => f (merge S x y)

theorem condAvg_univ (f : (ι → Bool) → E) : condAvg univ f = f := by
  funext x
  have h : ∀ y, merge univ x y = x := fun y => by funext i; simp [merge]
  simp only [condAvg, h, mean_const]

theorem condAvg_add (S : Finset ι) (f g : (ι → Bool) → E) :
    condAvg S (fun x => f x + g x) = fun x => condAvg S f x + condAvg S g x := by
  funext x
  exact mean_add _ _

theorem condAvg_smul (S : Finset ι) (c : ℝ) (f : (ι → Bool) → E) :
    condAvg S (fun x => c • f x) = fun x => c • condAvg S f x := by
  funext x
  exact mean_smul _ _

theorem condAvg_sum {α : Type*} (S : Finset ι) (s : Finset α) (f : α → (ι → Bool) → E) :
    condAvg S (fun x => ∑ a ∈ s, f a x) = fun x => ∑ a ∈ s, condAvg S (f a) x := by
  funext x
  exact mean_sum _ _

/-- The Walsh function of a set of coordinates. -/
noncomputable def walsh (A : Finset ι) (x : ι → Bool) : ℝ := ∏ i ∈ A, sgn (x i)

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem walsh_empty (x : ι → Bool) : walsh ∅ x = 1 := prod_empty

omit [Fintype ι] [DecidableEq ι] in
theorem walsh_singleton (i : ι) (x : ι → Bool) : walsh {i} x = sgn (x i) := prod_singleton _ _

omit [Fintype ι] [DecidableEq ι] in
theorem abs_walsh (A : Finset ι) (x : ι → Bool) : |walsh A x| = 1 := by
  simp [walsh, abs_prod, abs_sgn]

omit [Fintype ι] [DecidableEq ι] in
theorem walsh_mul_self (A : Finset ι) (x : ι → Bool) : walsh A x * walsh A x = 1 := by
  simp [walsh, ← prod_mul_distrib, sgn_mul_self]

omit [Fintype ι] in
theorem walsh_flip (A : Finset ι) (i : ι) (x : ι → Bool) :
    walsh A (fun j => x j == decide (j ≠ i)) = (if i ∈ A then -1 else 1) * walsh A x := by
  have h : ∀ j, sgn (x j == decide (j ≠ i)) = (if j = i then -1 else 1) * sgn (x j) := fun j => by
    by_cases hj : j = i <;> simp [hj]
  simp only [walsh, h, prod_mul_distrib, prod_ite_eq']

/-- The Walsh functions are orthonormal. -/
theorem mean_walsh_mul_walsh (A B : Finset ι) :
    mean (fun x => walsh A x * walsh B x) = if A = B then 1 else 0 := by
  split_ifs with h
  · subst h
    simp only [walsh_mul_self, mean_const]
  · obtain ⟨i, hi⟩ : ∃ i, ¬(i ∈ A ↔ i ∈ B) := by
      by_contra hc
      push Not at hc
      exact h (Finset.ext hc)
    refine mean_eq_zero_of_flip i _ fun s => ?_
    rw [walsh_flip, walsh_flip]
    by_cases h1 : i ∈ A <;> by_cases h2 : i ∈ B <;> simp_all

theorem mean_walsh (A : Finset ι) : mean (walsh A) = if A = ∅ then 1 else 0 := by
  have h := mean_walsh_mul_walsh A ∅
  simpa using h

/-- Conditional averages of Walsh functions. -/
theorem condAvg_walsh (S A : Finset ι) (x : ι → Bool) :
    condAvg S (walsh A) x = if A ⊆ S then walsh A x else 0 := by
  have h : ∀ y, walsh A (merge S x y) = walsh (A ∩ S) x * walsh (A \ S) y := fun y => by
    simp only [walsh, merge]
    rw [← prod_inter_mul_prod_sdiff A S]
    congr 1
    · exact prod_congr rfl fun i hi => by rw [ite_eq_left (mem_inter.mp hi).2]
    · exact prod_congr rfl fun i hi => by rw [ite_eq_right (mem_sdiff.mp hi).2]
  simp only [condAvg, h, mean_mul, mean_walsh, sdiff_eq_empty_iff_subset]
  split_ifs with h1
  · rw [inter_eq_left.mpr h1, mul_one]
  · rw [mul_zero]

theorem condAvg_walsh_smul (S A : Finset ι) (c : E) :
    condAvg S (fun x => walsh A x • c) = fun x => (if A ⊆ S then walsh A x else 0) • c := by
  funext x
  rw [← condAvg_walsh]
  exact mean_smul_const _ _

/-- The Walsh coefficient. -/
noncomputable def coeff (f : (ι → Bool) → E) (A : Finset ι) : E := mean fun x => walsh A x • f x

omit [DecidableEq ι] in
theorem sum_walsh_mul_walsh (x y : ι → Bool) :
    ∑ A : Finset ι, walsh A x * walsh A y = if x = y then (2 : ℝ) ^ Fintype.card ι else 0 := by
  have h : ∑ A : Finset ι, walsh A x * walsh A y = ∏ i, (1 + sgn (x i) * sgn (y i)) := by
    rw [prod_one_add, powerset_univ]
    exact sum_congr rfl fun A _ => by simp only [walsh, prod_mul_distrib]
  rw [h]
  split_ifs with h1
  · subst h1
    simp only [sgn_mul_self, prod_const, card_univ]
    norm_num
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h1
    refine prod_eq_zero (mem_univ i) ?_
    revert hi
    cases x i <;> cases y i <;> simp

/-- **The Walsh expansion.** -/
theorem walsh_expansion (f : (ι → Bool) → E) (x : ι → Bool) : ∑ A, walsh A x • coeff f A = f x := by
  have hc : (Fintype.card (ι → Bool) : ℝ) = 2 ^ Fintype.card ι := by simp
  simp only [coeff, mean, hc, smul_sum, smul_smul]
  rw [sum_comm]
  have h : ∀ y, ∑ A, (walsh A x * (((2 : ℝ) ^ Fintype.card ι)⁻¹ * walsh A y)) • f y =
      if x = y then f y else 0 := fun y => by
    rw [← sum_smul]
    have : ∑ A, walsh A x * (((2 : ℝ) ^ Fintype.card ι)⁻¹ * walsh A y) =
        ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ A, walsh A x * walsh A y := by
      rw [mul_sum]
      exact sum_congr rfl fun A _ => by ring
    rw [this, sum_walsh_mul_walsh]
    split_ifs <;> simp
  simp only [h, sum_ite_eq, mem_univ, ite_true]

theorem coeff_walsh_sum (c : Finset ι → E) (A : Finset ι) :
    coeff (fun x => ∑ B, walsh B x • c B) A = c A := by
  simp only [coeff, smul_sum, smul_smul]
  rw [mean_sum]
  simp only [mean_smul_const, mean_walsh_mul_walsh, ite_smul, one_smul, zero_smul, sum_ite_eq, mem_univ, ite_true]

theorem coeff_add (f g : (ι → Bool) → E) (A : Finset ι) : coeff (f + g) A = coeff f A + coeff g A := by
  simp only [coeff, Pi.add_apply, smul_add]
  exact mean_add _ _

end real

/-! ### Multipliers -/

section complex
variable {X : Type*} [AddCommGroup X] [Module ℂ X]

theorem coeff_smul (c : ℂ) (f : (ι → Bool) → X) (A : Finset ι) : coeff (c • f) A = c • coeff f A := by
  simp only [coeff, mean, Pi.smul_apply, smul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [smul_comm (walsh A x) c, smul_comm _ c]

/-- The Walsh multiplier with symbol `m`. -/
noncomputable def mult (m : Finset ι → ℂ) (f : (ι → Bool) → X) (x : ι → Bool) : X :=
  ∑ A, m A • walsh A x • coeff f A

theorem coeff_mult (m : Finset ι → ℂ) (f : (ι → Bool) → X) (A : Finset ι) :
    coeff (mult m f) A = m A • coeff f A := by
  have h : mult m f = fun x => ∑ B, walsh B x • m B • coeff f B := by
    funext x
    exact sum_congr rfl fun B _ => smul_comm _ _ _
  rw [h, coeff_walsh_sum]

theorem mult_one (f : (ι → Bool) → X) : mult 1 f = f := by
  funext x
  simp only [mult, Pi.one_apply, one_smul, walsh_expansion]

theorem mult_mult (m m' : Finset ι → ℂ) (f : (ι → Bool) → X) : mult m (mult m' f) = mult (m * m') f := by
  funext x
  simp only [mult, coeff_mult, Pi.mul_apply]
  exact sum_congr rfl fun A _ => by rw [smul_comm (walsh A x) (m' A), smul_smul]

theorem mult_add_left (m m' : Finset ι → ℂ) (f : (ι → Bool) → X) : mult (m + m') f = mult m f + mult m' f := by
  funext x
  simp only [mult, Pi.add_apply, add_smul, sum_add_distrib]

theorem mult_add (m : Finset ι → ℂ) (f g : (ι → Bool) → X) : mult m (f + g) = mult m f + mult m g := by
  funext x
  simp only [mult, coeff_add, smul_add, Pi.add_apply, sum_add_distrib]

theorem mult_smul (m : Finset ι → ℂ) (c : ℂ) (f : (ι → Bool) → X) : mult m (c • f) = c • mult m f := by
  funext x
  simp only [mult, coeff_smul, Pi.smul_apply, smul_sum]
  exact sum_congr rfl fun A _ => by rw [smul_comm (walsh A x) c, smul_comm (m A) c]

theorem mult_smul_left (m : Finset ι → ℂ) (c : ℂ) (f : (ι → Bool) → X) : mult (c • m) f = c • mult m f := by
  funext x
  simp only [mult, Pi.smul_apply, smul_sum, smul_eq_mul, mul_smul]

/-- A multiplier acts on a Walsh function as a scalar. -/
theorem mult_walsh (m : Finset ι → ℂ) (A : Finset ι) (c : X) :
    mult m (fun x => walsh A x • c) = fun x => m A • walsh A x • c := by
  have h : ∀ B, coeff (fun x => walsh A x • c) B = if B = A then c else 0 := fun B => by
    simp only [coeff, smul_smul, mean_smul_const, mean_walsh_mul_walsh, ite_smul, one_smul, zero_smul]
  funext x
  simp only [mult, h, smul_ite, smul_zero, sum_ite_eq', mem_univ, ite_true]

/-- **The conditional average is a Walsh multiplier.** -/
theorem condAvg_eq_mult (S : Finset ι) (f : (ι → Bool) → X) :
    condAvg S f = mult (fun A => if A ⊆ S then 1 else 0) f := by
  have h : f = fun x => ∑ A, walsh A x • coeff f A := funext fun x => (walsh_expansion f x).symm
  funext x
  conv_lhs => rw [h, condAvg_sum]
  refine sum_congr rfl fun A _ => ?_
  rw [condAvg_walsh_smul]
  by_cases hA : A ⊆ S <;> simp [hA]

end complex

end WalshAnalyticityIteratedStein
