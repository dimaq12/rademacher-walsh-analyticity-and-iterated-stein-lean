import Mathlib

/-!
# Averages over finite sets and signs

The average `mean F` of a function on a nonempty finite set with values in a real vector space, the
signs `sgn b = ±1`, and the averages of signed sums over the cubes `ι → Bool`.
-/

open Finset

namespace WalshAnalyticityIteratedStein

/-- The sign `1` or `-1` attached to a truth value. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem sgn_true : sgn true = 1 := by simp [sgn]
@[simp] theorem sgn_false : sgn false = -1 := by simp [sgn]

@[simp] theorem sgn_not (b : Bool) : sgn (!b) = -sgn b := by cases b <;> simp

theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp

theorem abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> simp

theorem sgn_beq (a b : Bool) : sgn (a == b) = sgn a * sgn b := by cases a <;> cases b <;> simp

theorem norm_sgn_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (b : Bool) (x : E) :
    ‖sgn b • x‖ = ‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_sgn, one_mul]

/-- The average of a function over a finite set. -/
noncomputable def mean {Ω : Type*} [Fintype Ω] {E : Type*} [AddCommGroup E] [Module ℝ E] (F : Ω → E) : E :=
  (Fintype.card Ω : ℝ)⁻¹ • ∑ ω, F ω

section algebra
variable {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] {E F : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]

theorem mean_const [Nonempty Ω] (x : E) : mean (fun _ : Ω => x) = x := by
  have h : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [mean, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ h, one_smul]

theorem mean_add (F G : Ω → E) : mean (fun ω => F ω + G ω) = mean F + mean G := by
  simp only [mean, sum_add_distrib, smul_add]

theorem mean_neg (F : Ω → E) : mean (fun ω => -F ω) = -mean F := by
  simp only [mean, sum_neg_distrib, smul_neg]

theorem mean_sub (F G : Ω → E) : mean (fun ω => F ω - G ω) = mean F - mean G := by
  simp only [mean, sum_sub_distrib, smul_sub]

theorem mean_sum {κ : Type*} (s : Finset κ) (F : κ → Ω → E) :
    mean (fun ω => ∑ i ∈ s, F i ω) = ∑ i ∈ s, mean (F i) := by
  simp only [mean, ← smul_sum]
  rw [sum_comm]

theorem mean_smul (c : ℝ) (F : Ω → E) : mean (fun ω => c • F ω) = c • mean F := by
  simp only [mean, ← smul_sum, smul_comm c]

theorem mean_smul_const (φ : Ω → ℝ) (x : E) : mean (fun ω => φ ω • x) = mean φ • x := by
  simp only [mean, ← sum_smul, smul_smul, smul_eq_mul]

theorem map_mean (L : E →ₗ[ℝ] F) (G : Ω → E) : L (mean G) = mean fun ω => L (G ω) := by
  simp only [mean, map_smul, map_sum]

theorem mean_equiv (e : Ω ≃ Ω') (F : Ω' → E) : mean (fun ω => F (e ω)) = mean F := by
  simp only [mean, Fintype.card_congr e, e.sum_comp]

theorem mean_comm (H : Ω → Ω' → E) :
    mean (fun a => mean fun b => H a b) = mean fun b => mean fun a => H a b := by
  simp only [mean, ← smul_sum]
  rw [sum_comm, smul_comm]

theorem mean_prod (H : Ω × Ω' → E) : mean H = mean fun a => mean fun b => H (a, b) := by
  simp only [mean, ← smul_sum, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, mul_inv, smul_smul]

end algebra

section order
variable {Ω : Type*} [Fintype Ω]

theorem mean_mono {F G : Ω → ℝ} (h : ∀ ω, F ω ≤ G ω) : mean F ≤ mean G := by
  simp only [mean, smul_eq_mul]
  gcongr
  exact h _

theorem mean_nonneg {F : Ω → ℝ} (h : ∀ ω, 0 ≤ F ω) : 0 ≤ mean F :=
  mul_nonneg (by positivity) (sum_nonneg fun ω _ => h ω)

theorem mean_mul (c : ℝ) (F : Ω → ℝ) : mean (fun ω => c * F ω) = c * mean F := mean_smul c F

theorem norm_mean_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Ω → E) :
    ‖mean F‖ ≤ mean fun ω => ‖F ω‖ := by
  rw [mean, norm_smul, Real.norm_of_nonneg (by positivity)]
  simp only [mean, smul_eq_mul]
  gcongr
  exact norm_sum_le _ _

theorem mean_rpow_le [Nonempty Ω] {p : ℝ} (hp : 1 ≤ p) {F : Ω → ℝ} (hF : ∀ ω, 0 ≤ F ω) :
    mean F ^ p ≤ mean fun ω => F ω ^ p := by
  have h : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 := Real.rpow_arith_mean_le_arith_mean_rpow univ (fun _ : Ω => (Fintype.card Ω : ℝ)⁻¹) F
    (fun _ _ => by positivity) (by simp [h]) (fun ω _ => hF ω) hp
  simpa only [mean, smul_eq_mul, mul_sum] using h1

/-- Convexity of the power function for averages of vectors. -/
theorem norm_mean_rpow_le [Nonempty Ω] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ}
    (hp : 1 ≤ p) (F : Ω → E) : ‖mean F‖ ^ p ≤ mean fun ω => ‖F ω‖ ^ p :=
  (Real.rpow_le_rpow (norm_nonneg _) (norm_mean_le F) (by linarith)).trans
    (mean_rpow_le hp fun _ => norm_nonneg _)

end order

/-! ### Cubes of signs -/

section cube
variable {ι κ : Type*} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Multiplication of all signs by a fixed vector of signs. -/
def twist (c : ι → Bool) : (ι → Bool) ≃ (ι → Bool) where
  toFun s i := s i == c i
  invFun s i := s i == c i
  left_inv s := by
    ext i
    change ((s i == c i) == c i) = s i
    cases s i <;> cases c i <;> rfl
  right_inv s := by
    ext i
    change ((s i == c i) == c i) = s i
    cases s i <;> cases c i <;> rfl

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem mean_twist (c : ι → Bool) (F : (ι → Bool) → E) :
    mean (fun s : ι → Bool => F fun i => s i == c i) = mean F := mean_equiv (twist c) F

/-- A function that changes sign with one coordinate has average zero. -/
theorem mean_eq_zero_of_flip (i : ι) (F : (ι → Bool) → E)
    (h : ∀ s, F (fun j => s j == decide (j ≠ i)) = -F s) : mean F = 0 := by
  have h1 := mean_twist (fun j => decide (j ≠ i)) F
  simp only [h, mean_neg] at h1
  have h2 : (2 : ℝ) • mean F = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h1]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

theorem mean_reindex (e : ι ≃ κ) (F : (κ → Bool) → E) : mean (fun s : ι → Bool => F (s ∘ e.symm)) = mean F :=
  mean_equiv (e.arrowCongr (Equiv.refl Bool)) F

/-- The mean of the product of two sign coordinates. -/
theorem mean_sgn_mul_sgn (i j : ι) :
    mean (fun s : ι → Bool => sgn (s i) * sgn (s j)) = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h
    simp only [sgn_mul_self, mean_const]
  · refine mean_eq_zero_of_flip i _ fun s => ?_
    have h' : ¬ j = i := fun h1 => h h1.symm
    cases h1 : s i <;> simp [h1, h']

/-- Averages over a cube with two groups of coordinates. -/
theorem mean_sum_index (F : (ι ⊕ κ → Bool) → E) :
    mean F = mean fun s : ι → Bool => mean fun t : κ → Bool => F (Sum.elim s t) := by
  rw [← mean_equiv (Equiv.sumArrowEquivProdArrow ι κ Bool).symm F, mean_prod]
  rfl

/-- The coordinates in the range of an injective map are uniformly distributed. -/
theorem mean_comp_injective {g : κ → ι} (hg : Function.Injective g) (G : (κ → Bool) → E) :
    mean (fun s : ι → Bool => G (s ∘ g)) = mean G := by
  classical
  let e : κ ⊕ {a // a ∉ Set.range g} ≃ ι :=
    (Equiv.sumCongr (Equiv.ofInjective g hg) (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range g))
  have he : ∀ k, e.symm (g k) = Sum.inl k := fun k => by
    rw [Equiv.symm_apply_eq]
    rfl
  rw [← mean_reindex e, mean_sum_index]
  have h : ∀ (a : κ → Bool) (b : {a // a ∉ Set.range g} → Bool), (Sum.elim a b ∘ e.symm) ∘ g = a := fun a b => by
    funext k
    simp only [Function.comp, he, Sum.elim_inl]
  simp only [h, mean_const]

end cube

end WalshAnalyticityIteratedStein
