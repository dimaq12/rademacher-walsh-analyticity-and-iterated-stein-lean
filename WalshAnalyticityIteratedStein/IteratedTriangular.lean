import WalshAnalyticityIteratedStein.SteinChains

/-!
# Iterated triangular contractions

For arrays `x i j`, `i : Fin k → Fin (n + 1)`, `j : Fin (n + 1)`, the iterated triangular contraction keeps
in the random sum `∑ ε_j r¹_{i 1} ⋯ r^k_{i k} x i j` the terms with `i 1, …, i k ≤ j`. The dyadic
Stein inequality with constant `K` holds if and only if these contractions are bounded with constant `K`
for all `n` and `k`.
-/

open Finset

namespace WalshAnalyticityIteratedStein

section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {p K : ℝ}

/-- **The iterated triangular contraction property** with `k` sequences of signs and constant `K`. -/
def IteratedTriangularBound (p : ℝ) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (k : ℕ) (K : ℝ) :
    Prop :=
  ∀ (n : ℕ) (x : (Fin k → Fin (n + 1)) → Fin (n + 1) → X),
    (mean fun s : Fin (n + 1) → Bool => mean fun r : Fin k × Fin (n + 1) → Bool =>
      ‖∑ j, ∑ i : Fin k → Fin (n + 1),
        if ∀ l, i l ≤ j then (sgn (s j) * ∏ l, sgn (r (l, i l))) • x i j else 0‖ ^ p) ≤
    K ^ p * mean fun s : Fin (n + 1) → Bool => mean fun r : Fin k × Fin (n + 1) → Bool =>
      ‖∑ j, ∑ i : Fin k → Fin (n + 1), (sgn (s j) * ∏ l, sgn (r (l, i l))) • x i j‖ ^ p

/-- The coordinates used by a multi-index. -/
def path {k n : ℕ} (i : Fin k → Fin n) : Finset (Fin k × Fin n) := univ.image fun l => (l, i l)

theorem walsh_path {k n : ℕ} (i : Fin k → Fin n) (r : Fin k × Fin n → Bool) :
    walsh (path i) r = ∏ l, sgn (r (l, i l)) :=
  prod_image fun _ _ _ _ h => congrArg Prod.fst h

/-- **From the Stein inequality to iterated triangular contractions**: the constant does not change, and it
does not depend on the number `k` of sign sequences. -/
theorem SteinBound.iteratedTriangular (h : SteinBound p X K) (k : ℕ) : IteratedTriangularBound p X k K := by
  intro n x
  let S : Fin (n + 1) → Finset (Fin k × Fin (n + 1)) := fun j => univ.filter fun a => a.2 ≤ j
  have hS : ∀ j l, S j ⊆ S l ∨ S l ⊆ S j := fun j l => by
    rcases le_total j l with h1 | h1
    · exact Or.inl fun a ha => by simp only [S, mem_filter, mem_univ, true_and] at ha ⊢; exact ha.trans h1
    · exact Or.inr fun a ha => by simp only [S, mem_filter, mem_univ, true_and] at ha ⊢; exact ha.trans h1
  have h1 := h.chain S hS fun j r => ∑ i : Fin k → Fin (n + 1), walsh (path i) r • x i j
  have h2 : ∀ (i : Fin k → Fin (n + 1)) j, path i ⊆ S j ↔ ∀ l, i l ≤ j := fun i j => by
    simp [path, S, subset_iff]
  have h3 : ∀ j r, condAvg (S j) (fun r => ∑ i : Fin k → Fin (n + 1), walsh (path i) r • x i j) r =
      ∑ i : Fin k → Fin (n + 1), if ∀ l, i l ≤ j then walsh (path i) r • x i j else 0 := fun j r => by
    rw [condAvg_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [condAvg_walsh_smul]
    simp only [h2]
    split_ifs <;> simp
  simp only [radMoment, h3] at h1
  simpa only [walsh_path, smul_sum, smul_ite, smul_zero, smul_smul] using h1

/-- The products of the signs `r (l, 0)` and `r (l, l + 1)` are independent and uniform. -/
theorem mean_products {E : Type*} [AddCommGroup E] [Module ℝ E] (d : ℕ) (G : (Fin d → Bool) → E) :
    mean (fun r : Fin d × Fin (d + 1) → Bool => G fun l => r (l, 0) == r (l, l.succ)) = mean G := by
  let Φ : (Fin d × Fin (d + 1) → Bool) → Fin d × Fin (d + 1) → Bool :=
    fun r a => if a.2 = a.1.succ then r (a.1, 0) == r a else r a
  have hΦ : Function.Involutive Φ := fun r => by
    funext a
    have h0 : ¬(0 : Fin (d + 1)) = a.1.succ := (Fin.succ_ne_zero _).symm
    simp only [Φ, h0, ite_false]
    split_ifs
    · cases r (a.1, 0) <;> cases r a <;> rfl
    · rfl
  have hg : Function.Injective fun l : Fin d => ((l, l.succ) : Fin d × Fin (d + 1)) :=
    fun a b h => congrArg Prod.fst h
  rw [← mean_comp_injective hg G, ← mean_equiv hΦ.toPerm]
  refine congrArg mean (funext fun r => congrArg G (funext fun l => ?_))
  have h0 : ¬(0 : Fin (d + 1)) = l.succ := (Fin.succ_ne_zero _).symm
  change (Φ r (l, 0) == Φ r (l, l.succ)) = r (l, l.succ)
  simp only [Φ, h0, ite_false, ite_true]
  cases r (l, 0) <;> cases r (l, l.succ) <;> rfl

/-- The multi-index that represents a Walsh function on the cube of dimension `d`. -/
def indexOf {d : ℕ} (A : Finset (Fin d)) (l : Fin d) : Fin (d + 1) := if l ∈ A then l.succ else 0

theorem indexOf_injective {d : ℕ} : Function.Injective (indexOf (d := d)) := fun A B h => by
  ext l
  have := congrFun h l
  by_cases h1 : l ∈ A <;> by_cases h2 : l ∈ B <;> simp_all [indexOf, Fin.succ_ne_zero, eq_comm]

theorem prod_indexOf {d : ℕ} (A : Finset (Fin d)) (r : Fin d × Fin (d + 1) → Bool) :
    ∏ l, sgn (r (l, indexOf A l)) =
      (∏ l, sgn (r (l, 0))) * walsh A fun l => r (l, 0) == r (l, l.succ) := by
  have e : ∀ f : Fin d → ℝ, ∏ l ∈ A, f l = ∏ l, if l ∈ A then f l else 1 := fun f => by
    rw [prod_ite_mem, univ_inter]
  rw [walsh, e, ← prod_mul_distrib]
  refine prod_congr rfl fun l _ => ?_
  by_cases h : l ∈ A
  · rw [indexOf, ite_eq_left h, ite_eq_left h, sgn_beq, ← mul_assoc, sgn_mul_self, one_mul]
  · rw [indexOf, ite_eq_right h, ite_eq_right h, mul_one]

theorem indexOf_le_iff {d : ℕ} (A : Finset (Fin d)) (j : Fin (d + 1)) :
    (∀ l, indexOf A l ≤ j) ↔ A ⊆ univ.filter fun i => i.val < j.val := by
  constructor
  · intro h l hl
    have h1 := h l
    rw [indexOf, ite_eq_left hl, Fin.le_def, Fin.val_succ] at h1
    simp only [mem_filter, mem_univ, true_and]
    omega
  · intro h l
    by_cases hl : l ∈ A
    · have h1 := h hl
      simp only [mem_filter, mem_univ, true_and] at h1
      rw [indexOf, ite_eq_left hl, Fin.le_def, Fin.val_succ]
      omega
    · rw [indexOf, ite_eq_right hl]
      exact Fin.zero_le _

/-- The case of the Stein inequality with one function for every level. -/
theorem IteratedTriangularBound.one_level {d : ℕ} (h : IteratedTriangularBound p X d K)
    (F : Fin (d + 1) → (Fin d → Bool) → X) :
    radMoment p (fun j => condAvg (univ.filter fun i => i.val < j.val) (F j)) ≤ K ^ p * radMoment p F := by
  let x : (Fin d → Fin (d + 1)) → Fin (d + 1) → X := fun i j => ∑ A, if i = indexOf A then coeff (F j) A else 0
  have hx : ∀ (c : (Fin d → Fin (d + 1)) → ℝ) j, ∑ i, c i • x i j = ∑ A, c (indexOf A) • coeff (F j) A :=
    fun c j => by
      simp only [x, smul_sum, smul_ite, smul_zero]
      rw [sum_comm]
      exact sum_congr rfl fun A _ => by rw [sum_ite_eq']; simp
  have h0 : ∀ (r : Fin d × Fin (d + 1) → Bool), |∏ l, sgn (r (l, 0))| = 1 := fun r => by
    simp [abs_prod, abs_sgn]
  have hR : ∀ (s : Fin (d + 1) → Bool) (r : Fin d × Fin (d + 1) → Bool),
      ‖∑ j, ∑ i : Fin d → Fin (d + 1), (sgn (s j) * ∏ l, sgn (r (l, i l))) • x i j‖ =
        ‖∑ j, sgn (s j) • F j fun l => r (l, 0) == r (l, l.succ)‖ := fun s r => by
    have h1 : ∑ j, ∑ i : Fin d → Fin (d + 1), (sgn (s j) * ∏ l, sgn (r (l, i l))) • x i j =
        (∏ l, sgn (r (l, 0))) • ∑ j, sgn (s j) • F j fun l => r (l, 0) == r (l, l.succ) := by
      rw [smul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [hx (fun i => sgn (s j) * ∏ l, sgn (r (l, i l))) j, ← walsh_expansion (F j) _, smul_sum, smul_sum]
      refine sum_congr rfl fun A _ => ?_
      rw [prod_indexOf, smul_smul, smul_smul]
      congr 1
      ring
    rw [h1, norm_smul, Real.norm_eq_abs, h0, one_mul]
  have hL : ∀ (s : Fin (d + 1) → Bool) (r : Fin d × Fin (d + 1) → Bool),
      ‖∑ j, ∑ i : Fin d → Fin (d + 1),
          if ∀ l, i l ≤ j then (sgn (s j) * ∏ l, sgn (r (l, i l))) • x i j else 0‖ =
        ‖∑ j, sgn (s j) • condAvg (univ.filter fun i => i.val < j.val) (F j)
          fun l => r (l, 0) == r (l, l.succ)‖ := fun s r => by
    have h1 : ∑ j, ∑ i : Fin d → Fin (d + 1),
          (if ∀ l, i l ≤ j then (sgn (s j) * ∏ l, sgn (r (l, i l))) • x i j else 0) =
        (∏ l, sgn (r (l, 0))) • ∑ j, sgn (s j) • condAvg (univ.filter fun i => i.val < j.val) (F j)
          fun l => r (l, 0) == r (l, l.succ) := by
      rw [smul_sum]
      refine sum_congr rfl fun j _ => ?_
      have h2 := hx (fun i => if ∀ l, i l ≤ j then sgn (s j) * ∏ l, sgn (r (l, i l)) else 0) j
      simp only [ite_smul, zero_smul] at h2
      rw [h2]
      have h3 : F j = fun y => ∑ A, walsh A y • coeff (F j) A :=
        funext fun y => (walsh_expansion (F j) y).symm
      conv_rhs => rw [h3, condAvg_sum]
      rw [smul_sum, smul_sum]
      refine sum_congr rfl fun A _ => ?_
      rw [condAvg_walsh_smul]
      simp only [indexOf_le_iff, prod_indexOf]
      split_ifs
      · rw [smul_smul, smul_smul]
        congr 1
        ring
      · simp
    rw [h1, norm_smul, Real.norm_eq_abs, h0, one_mul]
  have h1 := h d x
  simp only [hL, hR] at h1
  have h2 : ∀ (s : Fin (d + 1) → Bool) (G : Fin (d + 1) → (Fin d → Bool) → X),
      (mean fun r : Fin d × Fin (d + 1) → Bool => ‖∑ j, sgn (s j) • G j fun l => r (l, 0) == r (l, l.succ)‖ ^ p) =
        mean fun y => ‖∑ j, sgn (s j) • G j y‖ ^ p := fun s G =>
    mean_products d fun y => ‖∑ j, sgn (s j) • G j y‖ ^ p
  rw [radMoment, radMoment]
  simp only [← h2]
  exact h1

/-- **From iterated triangular contractions to the Stein inequality**, with the same constant. -/
theorem SteinBound.of_iteratedTriangular (h : ∀ k, IteratedTriangularBound p X k K) : SteinBound p X K := by
  intro d J _ _ τ f
  let σ : J → Fin (d + 1) := fun j => ⟨min (τ j) d, by omega⟩
  have hσ : ∀ j, (univ.filter fun i : Fin d => i.val < τ j) = univ.filter fun i : Fin d => i.val < (σ j).val :=
    fun j => by
      ext i
      have := i.2
      simp only [σ, mem_filter, mem_univ, true_and]
      omega
  simp only [hσ]
  let F : (J → Bool) → Fin (d + 1) → (Fin d → Bool) → X := fun η l x =>
    ∑ j, if σ j = l then sgn (η j) • f j x else 0
  have key : ∀ G : J → (Fin d → Bool) → X, radMoment p G = mean fun η : J → Bool =>
      radMoment p fun (l : Fin (d + 1)) x => ∑ j, if σ j = l then sgn (η j) • G j x else 0 := fun G => by
    have h1 : ∀ s : Fin (d + 1) → Bool, radMoment p G = mean fun η : J → Bool => mean fun x =>
        ‖∑ l, sgn (s l) • ∑ j, if σ j = l then sgn (η j) • G j x else 0‖ ^ p := fun s => by
      rw [← radMoment_sgn (fun j => s (σ j)) G]
      refine congrArg mean (funext fun η => congrArg mean (funext fun x => ?_))
      congr 2
      simp only [smul_sum, smul_ite, smul_zero]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_ite_eq]
      simp only [mem_univ, ite_true]
      rw [smul_smul, smul_smul, mul_comm]
    calc radMoment p G = mean fun _ : Fin (d + 1) → Bool => radMoment p G := (mean_const _).symm
      _ = _ := congrArg mean (funext fun s => h1 s)
      _ = _ := mean_comm _
  rw [key, key f, ← mean_mul]
  refine mean_mono fun η => ?_
  refine le_trans (le_of_eq ?_) ((h d).one_level (F η))
  refine congrArg (radMoment p) (funext fun l => funext fun x => ?_)
  simp only [F]
  rw [condAvg_sum]
  refine sum_congr rfl fun j _ => ?_
  split_ifs with h1
  · subst h1
    rw [condAvg_smul]
  · exact (mean_const _).symm

/-- **The dyadic Stein inequality is the iterated triangular contraction property**, with equality of the
admissible constants. -/
theorem steinBound_iff_iteratedTriangular :
    SteinBound p X K ↔ ∀ k, IteratedTriangularBound p X k K :=
  ⟨fun h k => h.iteratedTriangular k, SteinBound.of_iteratedTriangular⟩

end

end WalshAnalyticityIteratedStein
