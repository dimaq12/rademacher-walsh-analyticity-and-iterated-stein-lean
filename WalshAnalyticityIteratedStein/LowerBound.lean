import WalshAnalyticityIteratedStein.Averages

/-!
# A lower bound for `I + S`

Let `S` be a convex combination of commuting projections all of whose products have norm at most `K`, on a
space in which signed sums of `n` vectors are small compared with `n`. Then `‖x‖ ≤ (2 n + 1) K ‖x + S x‖`.
For contractive projections on a space of nontrivial type this is a lemma of Pisier. The proof here uses
random products of the projections, and it uses the norm bound for the products directly, without a change
of norm.

The projections are given as the images `T (π b)` of idempotents of a commutative algebra, acting on a
vector space `V` which carries the seminorm `v ↦ ‖ν v‖`.
-/

open Finset

namespace WalshAnalyticityIteratedStein

section algebra
variable {R : Type*} [CommRing R] {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}

omit [DecidableEq α] in
theorem sum_prod_weights (w q : α → R) (hw : ∑ b, w b = 1) (t : Finset (Fin n)) :
    ∑ a : Fin n → α, (∏ i, w (a i)) * ∏ i ∈ t, q (a i) = (∑ b, w b * q b) ^ #t := by
  have h1 : ∀ a : Fin n → α, (∏ i, w (a i)) * ∏ i ∈ t, q (a i) = ∏ i, w (a i) * if i ∈ t then q (a i) else 1 :=
    fun a => by rw [prod_mul_distrib, prod_ite_mem, univ_inter]
  have h2 := prod_univ_sum (fun _ : Fin n => (univ : Finset α)) fun i b => w b * if i ∈ t then q b else 1
  rw [Fintype.piFinset_univ] at h2
  simp only [h1]
  rw [← h2]
  have h3 : ∀ i, ∑ b, w b * (if i ∈ t then q b else 1) = if i ∈ t then ∑ b, w b * q b else 1 := fun i => by
    split_ifs <;> simp [hw]
  simp only [h3]
  rw [prod_ite_mem, univ_inter, prod_const]

theorem sum_prod_weights_one_sub (w q : α → R) (hw : ∑ b, w b = 1) (hq : ∀ b, q b * q b = q b)
    (t : Finset (Fin n)) (j : Fin n) :
    ∑ a : Fin n → α, (∏ i, w (a i)) * ((∏ i ∈ t, q (a i)) * (1 - q (a j))) =
      if j ∈ t then 0 else (∑ b, w b * q b) ^ #t * (1 - ∑ b, w b * q b) := by
  split_ifs with hj
  · refine sum_eq_zero fun a _ => ?_
    rw [← mul_prod_erase t _ hj]
    have : q (a j) * (1 - q (a j)) = 0 := by rw [mul_sub, mul_one, hq, sub_self]
    linear_combination (∏ i, w (a i)) * (∏ i ∈ t.erase j, q (a i)) * this
  · have h1 : ∀ a : Fin n → α, (∏ i, w (a i)) * ((∏ i ∈ t, q (a i)) * (1 - q (a j))) =
        (∏ i, w (a i)) * (∏ i ∈ t, q (a i)) - (∏ i, w (a i)) * ∏ i ∈ insert j t, q (a i) := fun a => by
      rw [prod_insert hj]
      ring
    simp only [h1, sum_sub_distrib, sum_prod_weights w q hw, card_insert_of_notMem hj]
    ring

end algebra

section
variable {R : Type*} [CommRing R] [Algebra ℂ R] {V Z : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}

theorem norm_sum_weights_le {κ : Type*} [Fintype κ] {W : κ → ℝ} (hW : ∀ a, 0 ≤ W a) (z : κ → Z) :
    ‖∑ a, (W a : ℂ) • z a‖ ≤ ∑ a, W a * ‖z a‖ :=
  (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun a _ => by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hW a)]))

/-- **The lower bound.** -/
theorem norm_le_of_convexCombination (T : R →ₐ[ℂ] Module.End ℂ V) (ν : V →ₗ[ℂ] Z) {l : α → ℝ}
    (hl : ∀ b, 0 ≤ l b) (hl1 : ∑ b, l b = 1) {q : α → R} (hq : ∀ b, q b * q b = q b) {K : ℝ} (hK : 0 ≤ K)
    (hn : 0 < n) (hprod : ∀ (t : Finset (Fin n)) (a : Fin n → α) (v : V),
      ‖ν (T (∏ i ∈ t, q (a i)) v)‖ ≤ K * ‖ν v‖)
    (hrad : ∀ (u : Fin n → V) (M : ℝ), (∀ i, ‖ν (u i)‖ ≤ (1 + K) * M) →
      K * (mean fun s : Fin n → Bool => ‖∑ i, sgn (s i) • ν (u i)‖) ≤ n / 2 * M) (v : V) :
    ‖ν v‖ ≤ (2 * n + 1) * K * ‖ν (T (1 + ∑ b, (l b : ℂ) • q b) v)‖ := by
  set S : R := ∑ b, (l b : ℂ) • q b with hS
  set e := ‖ν (T (1 + S) v)‖ with he
  have he0 : 0 ≤ e := norm_nonneg _
  let W : (Fin n → α) → ℝ := fun a => ∏ i, l (a i)
  have hW : ∀ a, 0 ≤ W a := fun a => prod_nonneg fun i _ => hl _
  have hW1 : ∑ a, W a = 1 := by simpa using sum_prod_weights l (fun _ => (1 : ℝ)) hl1 (∅ : Finset (Fin n))
  let w : α → R := fun b => algebraMap ℂ R (l b)
  have hw1 : ∑ b, w b = 1 := by
    simp only [w, ← map_sum]
    rw [← Complex.ofReal_sum, hl1, Complex.ofReal_one, map_one]
  have hSw : ∑ b, w b * q b = S := sum_congr rfl fun b _ => (Algebra.smul_def _ _).symm
  have hWw : ∀ a, ∏ i, w (a i) = algebraMap ℂ R (W a) := fun a => by simp only [w, W, ← map_prod, Complex.ofReal_prod]
  have hsum : ∀ (x : (Fin n → α) → R) (u : V),
      ν (T (∑ a, (∏ i, w (a i)) * x a) u) = ∑ a, (W a : ℂ) • ν (T (x a) u) := fun x u => by
    simp only [hWw, ← Algebra.smul_def, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  -- powers of `S`
  have hpow : ∀ k ≤ n, ∀ u : V, ‖ν (T (S ^ k) u)‖ ≤ K * ‖ν u‖ := fun k hk u => by
    obtain ⟨t, -, ht⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (by simpa using hk)
    rw [← hSw, ← ht, ← sum_prod_weights w q hw1 t, hsum]
    refine (norm_sum_weights_le hW _).trans ?_
    calc _ ≤ ∑ a, W a * (K * ‖ν u‖) := sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hprod t a u) (hW a)
      _ = K * ‖ν u‖ := by rw [← sum_mul, hW1, one_mul]
  have hstep : ∀ k ≤ n, ‖ν (T (S ^ k * (1 + S)) v)‖ ≤ K * e := fun k hk => by
    rw [map_mul]
    exact hpow k hk _
  have hsign : ∀ k ≤ n, ‖ν (T (S ^ k) v) - ((-1 : ℂ) ^ k) • ν v‖ ≤ k * (K * e) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 : ν (T (S ^ (k + 1)) v) - ((-1 : ℂ) ^ (k + 1)) • ν v =
          ν (T (S ^ k * (1 + S)) v) - (ν (T (S ^ k) v) - ((-1 : ℂ) ^ k) • ν v) := by
        rw [mul_add, mul_one, ← pow_succ, map_add, LinearMap.add_apply, map_add, pow_succ (-1 : ℂ)]
        simp only [mul_neg, mul_one, neg_smul]
        abel
      rw [h1]
      refine (norm_sub_le _ _).trans ?_
      have := hstep k (by omega)
      have := ih (by omega)
      push_cast
      linarith
  have hlow : ∀ k ≤ n, 2 * ‖ν v‖ - (2 * n + 1) * (K * e) ≤ ‖ν (T (S ^ k * (1 - S)) v)‖ := fun k hk => by
    have h1 : ν (T (S ^ k * (1 - S)) v) = (2 : ℂ) • ((-1 : ℂ) ^ k • ν v) +
        ((2 : ℂ) • (ν (T (S ^ k) v) - (-1 : ℂ) ^ k • ν v) - ν (T (S ^ k * (1 + S)) v)) := by
      have : S ^ k * (1 - S) = (2 : ℂ) • S ^ k - S ^ k * (1 + S) := by rw [two_smul]; ring
      rw [this, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, smul_sub]
      abel
    have h2 : ‖(2 : ℂ) • ((-1 : ℂ) ^ k • ν v)‖ = 2 * ‖ν v‖ := by
      rw [norm_smul, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      norm_num
    have h3 : ‖(2 : ℂ) • (ν (T (S ^ k) v) - (-1 : ℂ) ^ k • ν v) - ν (T (S ^ k * (1 + S)) v)‖ ≤
        (2 * n + 1) * (K * e) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Complex.norm_ofNat]
      have h4 := hsign k hk
      have h5 := hstep k hk
      have h6 : (k : ℝ) * (K * e) ≤ n * (K * e) := by
        gcongr
      linarith
    rw [h1]
    have := norm_sub_le_norm_add ((2 : ℂ) • ((-1 : ℂ) ^ k • ν v))
      ((2 : ℂ) • (ν (T (S ^ k) v) - (-1 : ℂ) ^ k • ν v) - ν (T (S ^ k * (1 + S)) v))
    linarith
  -- the random products for one vector of signs
  have hs : ∀ s : Fin n → Bool, (∑ i, (1 + sgn (s i)) / 2) * (2 * ‖ν v‖ - (2 * n + 1) * (K * e)) ≤
      ∑ a, W a * (K * ‖∑ i, sgn (s i) • ν (T (1 - q (a i)) v)‖) := fun s => by
    let t : Finset (Fin n) := univ.filter fun i => s i = false
    have hc : ∑ i, (1 + sgn (s i)) / 2 = ∑ i, if i ∈ t then (0 : ℝ) else 1 := by
      refine sum_congr rfl fun i _ => ?_
      by_cases h : s i = false
      · simp [t, h]
      · rw [Bool.not_eq_false] at h
        simp [t, h]
    have h1 : ∑ a, (W a : ℂ) • ν (T (∏ i ∈ t, q (a i)) (∑ j, (sgn (s j) : ℂ) • T (1 - q (a j)) v)) =
        ((∑ i, if i ∈ t then (0 : ℝ) else 1 : ℝ) : ℂ) • ν (T (S ^ #t * (1 - S)) v) := by
      have h2 : ∀ a : Fin n → α, ν (T (∏ i ∈ t, q (a i)) (∑ j, (sgn (s j) : ℂ) • T (1 - q (a j)) v)) =
          ∑ j, (sgn (s j) : ℂ) • ν (T ((∏ i ∈ t, q (a i)) * (1 - q (a j))) v) := fun a => by
        simp only [map_sum, map_smul, map_mul, mul_apply_eq_comp]
      simp only [h2, smul_sum]
      rw [sum_comm, Complex.ofReal_sum, sum_smul]
      refine sum_congr rfl fun j _ => ?_
      simp only [smul_comm _ ((sgn (s j) : ℂ))]
      rw [← smul_sum, ← hsum, sum_prod_weights_one_sub w q hw1 hq, hSw]
      by_cases h3 : j ∈ t
      · rw [ite_eq_left h3, ite_eq_left h3]
        simp
      · have h4 : s j = true := by simpa [t] using h3
        rw [ite_eq_right h3, ite_eq_right h3, h4]
        simp
    have h2 : ‖∑ a, (W a : ℂ) • ν (T (∏ i ∈ t, q (a i)) (∑ j, (sgn (s j) : ℂ) • T (1 - q (a j)) v))‖ ≤
        ∑ a, W a * (K * ‖∑ i, sgn (s i) • ν (T (1 - q (a i)) v)‖) := by
      refine (norm_sum_weights_le hW _).trans (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hW a))
      refine (hprod t a _).trans (le_of_eq ?_)
      simp only [map_sum, map_smul]
      simp only [Complex.coe_smul]
    have h3 : 0 ≤ ∑ i, if i ∈ t then (0 : ℝ) else 1 := sum_nonneg fun i _ => by positivity
    rw [h1, norm_smul, Complex.norm_real, Real.norm_of_nonneg h3] at h2
    rw [hc]
    refine le_trans (mul_le_mul_of_nonneg_left (hlow #t ?_) h3) h2
    simpa using card_le_univ t
  have hm := mean_mono hs
  have hm1 : (mean fun s : Fin n → Bool => (∑ i, (1 + sgn (s i)) / 2) * (2 * ‖ν v‖ - (2 * n + 1) * (K * e))) =
      n / 2 * (2 * ‖ν v‖ - (2 * n + 1) * (K * e)) := by
    have h1 : (mean fun s : Fin n → Bool => ∑ i, (1 + sgn (s i)) / 2) = n / 2 := by
      rw [mean_sum]
      have : ∀ i : Fin n, (mean fun s : Fin n → Bool => (1 + sgn (s i)) / 2) = 1 / 2 := fun i => by
        have h2 : (mean fun s : Fin n → Bool => sgn (s i)) = 0 :=
          mean_eq_zero_of_flip i _ fun s => by simp
        have h3 : ∀ s : Fin n → Bool, (1 + sgn (s i)) / 2 = 1 / 2 + 1 / 2 * sgn (s i) := fun s => by ring
        simp only [h3]
        rw [mean_add, mean_const, mean_mul, h2]
        norm_num
      simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have h2 := mean_smul_const (fun s : Fin n → Bool => ∑ i, (1 + sgn (s i)) / 2)
      (2 * ‖ν v‖ - (2 * n + 1) * (K * e))
    simp only [smul_eq_mul] at h2
    rw [h2, h1]
  have hm2 : (mean fun s : Fin n → Bool => ∑ a, W a * (K * ‖∑ i, sgn (s i) • ν (T (1 - q (a i)) v)‖)) ≤
      n / 2 * ‖ν v‖ := by
    rw [mean_sum]
    calc _ ≤ ∑ a, W a * (n / 2 * ‖ν v‖) := by
          refine sum_le_sum fun a _ => ?_
          rw [mean_mul, mean_mul]
          refine mul_le_mul_of_nonneg_left (hrad _ _ fun i => ?_) (hW a)
          rw [map_sub, map_one, LinearMap.sub_apply, map_sub, one_apply_eq_self]
          refine (norm_sub_le _ _).trans ?_
          have := hprod {i} a v
          rw [prod_singleton] at this
          linarith
      _ = _ := by rw [← sum_mul, hW1, one_mul]
  rw [hm1] at hm
  have h := hm.trans hm2
  have hn' : (0 : ℝ) < n / 2 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have h' := le_of_mul_le_mul_left h hn'
  nlinarith

end

end WalshAnalyticityIteratedStein
