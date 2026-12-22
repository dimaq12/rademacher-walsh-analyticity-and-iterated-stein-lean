import WalshAnalyticityIteratedStein.SteinChains

/-!
# Stein's inequality excludes almost extremal signed sums

Let `X` satisfy the dyadic Stein inequality in `L^p(X)`, `1 < p`, with constant `K`. There is a dimension
`d`, which depends on `p` and `K` only, such that every family of `2 ^ d` vectors in the unit ball of `X`
has a signed sum of norm at most `2 ^ d - 1 / 2`. The proof tests the inequality with the function
`ω ↦ x ω` and all levels: if all signed sums were larger, the vectors would span a copy of `ℓ¹`, and on
such a copy the conditional averages of one function are too large.
-/

open Finset

namespace WalshAnalyticityIteratedStein

/-! ### The kernel of the conditional averages -/

section kernel
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The weight of the point `w` in the average over the coordinates outside `S` at the point `ω`. -/
noncomputable def kernel (S : Finset ι) (ω w : ι → Bool) : ℝ :=
  condAvg S (fun y => if y = w then (1 : ℝ) else 0) ω

theorem kernel_nonneg (S : Finset ι) (ω w : ι → Bool) : 0 ≤ kernel S ω w :=
  mean_nonneg fun y => by positivity

theorem condAvg_eq_sum_kernel {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Finset ι) (f : (ι → Bool) → E)
    (ω : ι → Bool) : condAvg S f ω = ∑ w, kernel S ω w • f w := by
  have h : ∀ y, f y = ∑ w, (if y = w then (1 : ℝ) else 0) • f w := fun y => by simp
  simp only [kernel, condAvg, ← mean_smul_const]
  rw [← mean_sum]
  exact congrArg mean (funext fun y => h _)

theorem sum_kernel (S : Finset ι) (ω : ι → Bool) : ∑ w, kernel S ω w = 1 := by
  have h := condAvg_eq_sum_kernel S (fun _ => (1 : ℝ)) ω
  simp only [smul_eq_mul, mul_one] at h
  rw [← h]
  exact mean_const _

theorem kernel_eq_prod (S : Finset ι) (ω w : ι → Bool) :
    kernel S ω w = ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∏ i ∈ S, (1 + sgn (ω i) * sgn (w i)) := by
  have h : (fun y => if y = w then (1 : ℝ) else 0) = fun y =>
      ∑ A, walsh A y • (((2 : ℝ) ^ Fintype.card ι)⁻¹ * walsh A w) := by
    funext y
    have h1 : ∀ A, walsh A y • (((2 : ℝ) ^ Fintype.card ι)⁻¹ * walsh A w) =
        ((2 : ℝ) ^ Fintype.card ι)⁻¹ * (walsh A y * walsh A w) := fun A => by rw [smul_eq_mul]; ring
    simp only [h1]
    rw [← mul_sum, sum_walsh_mul_walsh]
    split_ifs <;> simp
  rw [kernel, h, condAvg_sum, prod_one_add, mul_sum]
  simp only [condAvg_walsh_smul]
  rw [← sum_subset (subset_univ S.powerset)
    (fun A _ hA => by rw [ite_eq_right (fun h1 => hA (mem_powerset.mpr h1)), zero_smul])]
  refine sum_congr rfl fun A hA => ?_
  rw [ite_eq_left (mem_powerset.mp hA), smul_eq_mul, prod_mul_distrib]
  simp only [walsh]
  ring

end kernel

/-! ### A geometric sum -/

/-- If every term of a sequence is twice the preceding one or zero, then a partial sum is at most twice
one of its terms. -/
theorem exists_sum_le_two_mul (c θ : ℕ → ℝ) (h0 : 0 ≤ c 0) (hθ : ∀ k, θ k = 0 ∨ θ k = 2)
    (hc : ∀ k, c (k + 1) = c k * θ k) (n : ℕ) : ∃ l ≤ n, ∑ k ∈ range (n + 1), c k ≤ 2 * c l := by
  have h : ∀ n, ∑ k ∈ range n, c k ≤ c n ∨ (c n = 0 ∧ ∃ l < n, ∑ k ∈ range n, c k ≤ 2 * c l) := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rcases ih with ih | ⟨ih, l, hl, h1⟩
      · rcases hθ n with h1 | h1
        · right
          refine ⟨by rw [hc, h1, mul_zero], n, Nat.lt_succ_self n, ?_⟩
          rw [sum_range_succ]
          linarith
        · left
          rw [sum_range_succ, hc, h1]
          linarith
      · right
        refine ⟨by rw [hc, ih, zero_mul], l, by omega, ?_⟩
        rw [sum_range_succ, ih, add_zero]
        exact h1
  rcases h n with h1 | ⟨h1, l, hl, h2⟩
  · exact ⟨n, le_rfl, by rw [sum_range_succ]; linarith⟩
  · exact ⟨l, hl.le, by rw [sum_range_succ, h1, add_zero]; exact h2⟩

/-- Each coefficient is bounded by the average of the absolute value of the signed sum. -/
theorem abs_le_mean_abs {J : Type*} [Fintype J] [DecidableEq J] (c : J → ℝ) (l : J) :
    |c l| ≤ mean fun s : J → Bool => |∑ k, sgn (s k) * c k| := by
  have h1 : mean (fun s : J → Bool => sgn (s l) * ∑ k, sgn (s k) * c k) = c l := by
    simp only [mul_sum, ← mul_assoc]
    rw [mean_sum]
    have : ∀ k, mean (fun s : J → Bool => sgn (s l) * sgn (s k) * c k) = (if l = k then 1 else 0) * c k :=
      fun k => by rw [← mean_sgn_mul_sgn]; exact mean_smul_const _ _
    simp [this]
  have h2 := norm_mean_le fun s : J → Bool => sgn (s l) * ∑ k, sgn (s k) * c k
  rw [h1] at h2
  simpa only [Real.norm_eq_abs, abs_mul, abs_sgn, one_mul] using h2

/-! ### Almost extremal families span `ℓ¹` -/

section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem half_sum_abs_le {W : Type*} [Fintype W] (x : W → X) (hx : ∀ w, ‖x w‖ ≤ 1)
    (h : ∀ s : W → Bool, (Fintype.card W : ℝ) - 1 / 2 < ‖∑ w, sgn (s w) • x w‖) (a : W → ℝ) :
    1 / 2 * ∑ w, |a w| ≤ ‖∑ w, a w • x w‖ := by
  classical
  let s : W → Bool := fun w => decide (0 ≤ a w)
  have hs : ∀ w, a w = |a w| * sgn (s w) := fun w => by
    by_cases h1 : 0 ≤ a w
    · simp [s, h1, abs_of_nonneg h1]
    · simp [s, h1, abs_of_neg (not_le.mp h1)]
  obtain ⟨g, hg1, hg⟩ := exists_dual_vector'' ℝ (∑ w, sgn (s w) • x w)
  have hgle : ∀ y, |g y| ≤ ‖y‖ := fun y =>
    (g.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg _) hg1)
  have h1 : ∀ w, g (sgn (s w) • x w) ≤ 1 := fun w =>
    (le_abs_self _).trans ((hgle _).trans ((norm_sgn_smul _ _).trans_le (hx w)))
  have h2 : (Fintype.card W : ℝ) - 1 / 2 < ∑ w, g (sgn (s w) • x w) := by
    rw [← map_sum, hg]
    exact h s
  have h3 : ∀ w, 1 / 2 ≤ g (sgn (s w) • x w) := fun w => by
    have h4 : ∑ v ∈ univ.erase w, g (sgn (s v) • x v) ≤ ∑ v ∈ univ.erase w, (1 : ℝ) :=
      sum_le_sum fun v _ => h1 v
    rw [sum_const, card_erase_of_mem (mem_univ w), card_univ, nsmul_eq_mul, mul_one,
      Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨w⟩)] at h4
    rw [← add_sum_erase _ _ (mem_univ w)] at h2
    push_cast at h4
    linarith
  calc 1 / 2 * ∑ w, |a w| = ∑ w, |a w| * (1 / 2) := by rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ ∑ w, |a w| * g (sgn (s w) • x w) := by
        gcongr with w
        exact h3 w
    _ = g (∑ w, a w • x w) := by
        rw [map_sum]
        refine sum_congr rfl fun w _ => ?_
        nth_rewrite 2 [hs w]
        rw [mul_smul, map_smul _ |a w|, smul_eq_mul]
    _ ≤ ‖∑ w, a w • x w‖ := (le_abs_self _).trans (hgle _)

/-- The conditional averages of the function `x` at all levels have a large random sum. -/
theorem quarter_mul_le_mean {d : ℕ} (x : (Fin d → Bool) → X) (hx : ∀ w, ‖x w‖ ≤ 1)
    (h : ∀ s : (Fin d → Bool) → Bool, (2 : ℝ) ^ d - 1 / 2 < ‖∑ w, sgn (s w) • x w‖) :
    (d : ℝ) / 4 ≤ mean fun s : Fin d → Bool => mean fun ω =>
      ‖∑ k, sgn (s k) • condAvg (univ.filter fun i => i.val < k.val) x ω‖ := by
  let c : Fin d → (Fin d → Bool) → (Fin d → Bool) → ℝ := fun k ω w =>
    kernel (univ.filter fun i => i.val < k.val) ω w
  have h1 : ∀ s : Fin d → Bool, ∀ ω, 1 / 2 * ∑ w, |∑ k, sgn (s k) * c k ω w| ≤
      ‖∑ k, sgn (s k) • condAvg (univ.filter fun i => i.val < k.val) x ω‖ := fun s ω => by
    have h2 := half_sum_abs_le x hx (by simpa using h) fun w => ∑ k, sgn (s k) * c k ω w
    refine h2.trans (le_of_eq (congrArg norm ?_))
    simp only [condAvg_eq_sum_kernel, smul_sum, sum_smul, smul_smul, c]
    rw [sum_comm]
  have h2 : ∀ ω w, 1 / 2 * ∑ k, c k ω w ≤ mean fun s : Fin d → Bool => |∑ k, sgn (s k) * c k ω w| := by
    intro ω w
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [mean]
    let c' : ℕ → ℝ := fun k => kernel (univ.filter fun i : Fin d => i.val < k) ω w
    let θ : ℕ → ℝ := fun k => if hk : k < d then 1 + sgn (ω ⟨k, hk⟩) * sgn (w ⟨k, hk⟩) else 0
    have hθ : ∀ k, k < d → c' (k + 1) = c' k * θ k := fun k hk => by
      have h3 : (univ.filter fun i : Fin d => i.val < k + 1) =
          insert ⟨k, hk⟩ (univ.filter fun i : Fin d => i.val < k) := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
        omega
      simp only [c', kernel_eq_prod, h3]
      rw [prod_insert (by simp)]
      simp only [θ, dite_eq_left hk]
      ring
    -- continue the sequence beyond `d` by zero
    let c'' : ℕ → ℝ := fun k => if k < d then c' k else 0
    let θ' : ℕ → ℝ := fun k => if k + 1 < d then θ k else 0
    obtain ⟨l, hl, h4⟩ := exists_sum_le_two_mul c'' θ' (by
        simp only [c'', ite_eq_left hd]
        exact kernel_nonneg _ _ _) (fun k => by
        simp only [θ']
        split_ifs with hk
        · simp only [θ, dite_eq_left (Nat.lt_of_succ_lt hk)]
          cases ω ⟨k, Nat.lt_of_succ_lt hk⟩ <;> cases w ⟨k, Nat.lt_of_succ_lt hk⟩ <;> norm_num
        · exact Or.inl rfl) (fun k => by
        simp only [c'', θ']
        split_ifs with h5 h6
        · exact hθ k h6
        · omega
        · rw [mul_zero]
        · rw [mul_zero]) (d - 1)
    have hl' : l < d := by omega
    have h5 : ∑ k ∈ range (d - 1 + 1), c'' k = ∑ k, c k ω w := by
      rw [Nat.sub_add_cancel hd, ← Fin.sum_univ_eq_sum_range]
      exact sum_congr rfl fun k _ => by simp only [c'', ite_eq_left k.2]; rfl
    rw [h5] at h4
    have h6 : c'' l = c ⟨l, hl'⟩ ω w := by simp only [c'', ite_eq_left hl']; rfl
    rw [h6] at h4
    have h7 := abs_le_mean_abs (fun k => c k ω w) ⟨l, hl'⟩
    have h8 := le_abs_self (c ⟨l, hl'⟩ ω w)
    linarith
  calc (d : ℝ) / 4 = mean fun ω : Fin d → Bool => 1 / 2 * ∑ w, 1 / 2 * ∑ k, c k ω w := by
        have h3 : ∀ ω, ∑ w, 1 / 2 * ∑ k, c k ω w = (d : ℝ) / 2 := fun ω => by
          rw [← mul_sum, sum_comm]
          simp only [c, sum_kernel, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          ring
        simp only [h3, mean_const]
        ring
    _ ≤ mean fun ω : Fin d → Bool => 1 / 2 * ∑ w, mean fun s : Fin d → Bool => |∑ k, sgn (s k) * c k ω w| := by
        refine mean_mono fun ω => ?_
        gcongr with w
        exact h2 ω w
    _ = mean fun ω : Fin d → Bool => mean fun s : Fin d → Bool => 1 / 2 * ∑ w, |∑ k, sgn (s k) * c k ω w| := by
        refine congrArg mean (funext fun ω => ?_)
        rw [mean_mul, mean_sum]
    _ = mean fun s : Fin d → Bool => mean fun ω : Fin d → Bool => 1 / 2 * ∑ w, |∑ k, sgn (s k) * c k ω w| :=
        mean_comm _
    _ ≤ _ := mean_mono fun s => mean_mono fun ω => h1 s ω

end

/-! ### Moments of scalar signed sums -/

theorem mean_sq_sum_sgn (d : ℕ) : (mean fun s : Fin d → Bool => (∑ k, sgn (s k)) ^ 2) = d := by
  simp only [sq, sum_mul_sum]
  rw [mean_sum]
  simp only [mean_sum, mean_sgn_mul_sgn, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

theorem abs_sum_sgn_le {d : ℕ} (s : Fin d → Bool) : |∑ k, sgn (s k)| ≤ d := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp [abs_sgn]

theorem mean_rpow_sum_sgn_le {d : ℕ} (hd : 0 < d) {p δ : ℝ} (hp : 1 ≤ p) (hδ : 0 < δ) :
    (mean fun s : Fin d → Bool => |∑ k, sgn (s k)| ^ p) ≤ (d : ℝ) ^ p * (δ ^ p + 1 / (δ ^ 2 * d)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : ∀ s : Fin d → Bool, |∑ k, sgn (s k)| ^ p ≤
      (δ * d) ^ p + (d : ℝ) ^ p / (δ * d) ^ 2 * (∑ k, sgn (s k)) ^ 2 := fun s => by
    rcases le_total |∑ k, sgn (s k)| (δ * d) with h | h
    · exact (Real.rpow_le_rpow (abs_nonneg _) h (by linarith)).trans (le_add_of_nonneg_right (by positivity))
    · have h2 : 1 ≤ (∑ k, sgn (s k)) ^ 2 / (δ * d) ^ 2 := by
        rw [one_le_div (by positivity), ← sq_abs (∑ k, sgn (s k))]
        gcongr
      calc |∑ k, sgn (s k)| ^ p ≤ (d : ℝ) ^ p := Real.rpow_le_rpow (abs_nonneg _) (abs_sum_sgn_le s) (by linarith)
        _ ≤ (d : ℝ) ^ p * ((∑ k, sgn (s k)) ^ 2 / (δ * d) ^ 2) := le_mul_of_one_le_right (by positivity) h2
        _ = (d : ℝ) ^ p / (δ * d) ^ 2 * (∑ k, sgn (s k)) ^ 2 := by ring
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
  refine (mean_mono h1).trans (le_of_eq ?_)
  rw [mean_add, mean_const, mean_mul, mean_sq_sum_sgn, Real.mul_rpow hδ.le hd'.le]
  field_simp

/-- **The gap for signed sums.** The dimension `d` depends on `p` and `K` only. -/
theorem exists_sign_gap {p : ℝ} (hp : 1 ≤ p) (K : ℝ) (hK : 0 ≤ K) :
    ∃ d : ℕ, ∀ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X], SteinBound p X K →
      ∀ x : (Fin d → Bool) → X, (∀ w, ‖x w‖ ≤ 1) →
        ∃ s : (Fin d → Bool) → Bool, ‖∑ w, sgn (s w) • x w‖ ≤ (2 : ℝ) ^ d - 1 / 2 := by
  have hp0 : 0 < p := by linarith
  set K' := max K 1 with hK'
  have hK1 : 1 ≤ K' := le_max_right _ _
  have hK0 : 0 < K' := by linarith
  set δ : ℝ := 1 / (8 * K') with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (K' ^ p / δ ^ 2 * 8 ^ p)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hn1 : 0 < n := by exact_mod_cast hn0
  refine ⟨n, fun X _ _ hS x hx => ?_⟩
  by_contra hc
  push Not at hc
  have h1 := quarter_mul_le_mean x hx hc
  have h2 := hS n (fun k : Fin n => k.val) fun _ => x
  have h3 : (mean fun s : Fin n → Bool => mean fun ω =>
      ‖∑ k, sgn (s k) • condAvg (univ.filter fun i => i.val < k.val) x ω‖) ^ p ≤
      radMoment p fun k : Fin n => condAvg (univ.filter fun i : Fin n => i.val < k.val) x := by
    refine (mean_rpow_le hp fun s => mean_nonneg fun ω => norm_nonneg _).trans (mean_mono fun s => ?_)
    exact mean_rpow_le hp fun ω => norm_nonneg _
  have h4 : radMoment p (fun _ : Fin n => x) ≤ mean fun s : Fin n → Bool => |∑ k, sgn (s k)| ^ p := by
    refine mean_mono fun s => ?_
    rw [← mean_const (Ω := Fin n → Bool) (|∑ k, sgn (s k)| ^ p)]
    refine mean_mono fun ω => Real.rpow_le_rpow (norm_nonneg _) ?_ hp0.le
    rw [← sum_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hx ω)
  have h5 := mean_rpow_sum_sgn_le hn1 hp hδ0
  have h6 : ((n : ℝ) / 4) ^ p ≤ K' ^ p * ((n : ℝ) ^ p * (δ ^ p + 1 / (δ ^ 2 * n))) := by
    calc ((n : ℝ) / 4) ^ p ≤ _ := Real.rpow_le_rpow (by positivity) h1 hp0.le
      _ ≤ _ := h3
      _ ≤ _ := h2
      _ ≤ K' ^ p * _ := by
        refine mul_le_mul (Real.rpow_le_rpow hK (le_max_left _ _) hp0.le) (h4.trans h5)
          (radMoment_nonneg _) (by positivity)
  have h7 : K' ^ p * δ ^ p = (1 / 8) ^ p := by
    rw [← Real.mul_rpow hK0.le hδ0.le]
    congr 1
    rw [hδ]
    field_simp
  have h8 : K' ^ p * (1 / (δ ^ 2 * n)) < (1 / 8) ^ p := by
    rw [Real.div_rpow zero_le_one (by norm_num), Real.one_rpow, lt_div_iff₀ (by positivity)]
    calc K' ^ p * (1 / (δ ^ 2 * n)) * 8 ^ p = K' ^ p / δ ^ 2 * 8 ^ p / n := by field_simp
      _ < 1 := by rwa [div_lt_one hn0]
  have h9 : ((n : ℝ) / 4) ^ p = (n : ℝ) ^ p * (1 / 4) ^ p := by
    rw [← Real.mul_rpow hn0.le (by norm_num)]
    congr 1
    ring
  have h10 : (n : ℝ) ^ p * (1 / 4) ^ p < (n : ℝ) ^ p * (2 * (1 / 8) ^ p) := by
    rw [← h9]
    refine h6.trans_lt ?_
    have : K' ^ p * ((n : ℝ) ^ p * (δ ^ p + 1 / (δ ^ 2 * n))) =
        (n : ℝ) ^ p * (K' ^ p * δ ^ p + K' ^ p * (1 / (δ ^ 2 * n))) := by ring
    rw [this, h7]
    have h11 : (0 : ℝ) < (n : ℝ) ^ p := by positivity
    nlinarith
  have h11 : (1 / 4 : ℝ) ^ p = 2 ^ p * (1 / 8) ^ p := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  have h12 : (2 : ℝ) ≤ 2 ^ p := by
    calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ 2 ^ p := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp
  have h13 : (0 : ℝ) < (1 / 8) ^ p := by positivity
  have h14 := lt_of_mul_lt_mul_left h10 (by positivity)
  rw [h11] at h14
  nlinarith

end WalshAnalyticityIteratedStein
