import WalshAnalyticityIteratedStein.WalshSemigroup

/-!
# Recovery of Stein's inequality from the Walsh semigroup and its resolvents

The coordinates of a cube are replaced by products of disjoint blocks of coordinates of a larger cube, with
block lengths that grow fast. The semigroup at a suitable time then almost fixes the products over the first
blocks and almost annihilates the others. So bounds for the semigroup or for the resolvents that are uniform in
the dimension imply the dyadic Stein inequality, with the same constant. Together with the converse estimates
this gives the equality of the constants.
-/

open Finset Filter MeasureTheory
open scoped Topology ENNReal

namespace WalshAnalyticityIteratedStein

/-! ### Blocks of coordinates -/

section blocks
variable {κ : Type*} [Fintype κ] [DecidableEq κ] {n : κ → ℕ}

/-- The sign of the product of the signs in the block `i`. -/
noncomputable def blockSign (n : κ → ℕ) (x : (Σ i, Fin (n i)) → Bool) (i : κ) : Bool :=
  decide (0 < ∏ k, sgn (x ⟨i, k⟩))

/-- The union of the blocks with indices in `A`. -/
def blockSet (n : κ → ℕ) (A : Finset κ) : Finset (Σ i, Fin (n i)) := A.sigma fun _ => univ

omit [Fintype κ] [DecidableEq κ] in
theorem sgn_blockSign (x : (Σ i, Fin (n i)) → Bool) (i : κ) :
    sgn (blockSign n x i) = ∏ k, sgn (x ⟨i, k⟩) := by
  have h : |∏ k, sgn (x ⟨i, k⟩)| = 1 := by simp [abs_prod, abs_sgn]
  rcases (abs_eq zero_le_one).mp h with h1 | h1 <;> norm_num [blockSign, h1]

omit [Fintype κ] [DecidableEq κ] in
theorem walsh_blockSign (A : Finset κ) (x : (Σ i, Fin (n i)) → Bool) :
    walsh A (blockSign n x) = walsh (blockSet n A) x := by
  simp only [walsh, blockSet, prod_sigma, sgn_blockSign]

omit [Fintype κ] [DecidableEq κ] in
theorem card_blockSet (A : Finset κ) : #(blockSet n A) = ∑ i ∈ A, n i := by
  simp [blockSet, card_sigma]

omit [Fintype κ] [DecidableEq κ] in
theorem blockSet_eq_empty (hn : ∀ i, 0 < n i) (A : Finset κ) : blockSet n A = ∅ ↔ A = ∅ := by
  constructor
  · intro h
    refine eq_empty_of_forall_notMem fun i hi => ?_
    have h1 : (⟨i, ⟨0, hn i⟩⟩ : Σ i, Fin (n i)) ∈ blockSet n A := mem_sigma.mpr ⟨hi, mem_univ _⟩
    rw [h] at h1
    exact notMem_empty _ h1
  · rintro rfl
    rfl

/-- The signs of the blocks are independent and uniform. -/
theorem mean_blockSign {E : Type*} [AddCommGroup E] [Module ℝ E] (hn : ∀ i, 0 < n i) (G : (κ → Bool) → E) :
    (mean fun x : (Σ i, Fin (n i)) → Bool => G (blockSign n x)) = mean G := by
  have h1 : ∀ x : (Σ i, Fin (n i)) → Bool, G (blockSign n x) = ∑ A, walsh (blockSet n A) x • coeff G A := fun x => by
    rw [← walsh_expansion G]
    simp only [walsh_blockSign]
  have h2 : mean G = coeff G ∅ := by simp [coeff]
  simp only [h1]
  rw [mean_sum, h2]
  have h3 : ∀ A : Finset κ, (mean fun x : (Σ i, Fin (n i)) → Bool => walsh (blockSet n A) x • coeff G A) =
      if A = ∅ then coeff G A else 0 := fun A => by
    rw [mean_smul_const]
    have := mean_walsh (blockSet n A)
    simp only [blockSet_eq_empty hn] at this
    change mean (walsh (blockSet n A)) • _ = _
    rw [this, ite_smul, one_smul, zero_smul]
  simp only [h3, sum_ite_eq', mem_univ, ite_true]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem mult_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} (m : Finset ι → ℂ) (s : Finset α)
    (f : α → (ι → Bool) → X) : mult m (fun x => ∑ a ∈ s, f a x) = fun x => ∑ a ∈ s, mult m (f a) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    have := mult_smul m 0 (0 : (ι → Bool) → X)
    rw [zero_smul, zero_smul] at this
    exact this
  | insert a s ha ih =>
    simp only [sum_insert ha]
    have := mult_add m (f a) fun x => ∑ a ∈ s, f a x
    rw [ih] at this
    exact this

/-- A multiplier whose symbol depends on the size of the sets acts on the products of blocks. -/
theorem mult_blockSign (φ : ℕ → ℂ) (f : (κ → Bool) → X) (x : (Σ i, Fin (n i)) → Bool) :
    mult (fun A => φ #A) (fun x => f (blockSign n x)) x = mult (fun A => φ (∑ i ∈ A, n i)) f (blockSign n x) := by
  have h1 : (fun x : (Σ i, Fin (n i)) → Bool => f (blockSign n x)) =
      fun x => ∑ A, walsh (blockSet n A) x • coeff f A := funext fun x => by
    rw [← walsh_expansion f]
    simp only [walsh_blockSign]
  rw [h1, mult_sum]
  refine sum_congr rfl fun A _ => ?_
  rw [mult_walsh, card_blockSet, walsh_blockSign]

end blocks

/-! ### The limit -/

/-- **Recovery of the conditional averages.** Let `φ (0) = 1`, let `φ` be continuous at zero from the right and
let it tend to zero at infinity. Bounds for the multipliers `φ (t_j |A|)` that are uniform in the dimension imply
the Stein inequality with the same constant. -/
theorem SteinBound.of_dilations {p K : ℝ} (hp : 0 < p) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {φ : ℝ → ℂ} (h0 : Tendsto φ (𝓝[≥] 0) (𝓝 1)) (h1 : Tendsto φ atTop (𝓝 0))
    (h : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (J : Type) [Fintype J] [DecidableEq J] (t : J → ℝ),
      (∀ j, 0 < t j) → ∀ f : J → (ι → Bool) → X,
        radMoment p (fun j => mult (fun A => φ (t j * #A)) (f j)) ≤ K ^ p * radMoment p f) :
    SteinBound p X K := by
  intro d J _ _ τ f
  let n : ℕ → Fin d → ℕ := fun N i => (N + 1) ^ (2 * i.val + 1)
  let t : ℕ → J → ℝ := fun N j => (((N + 1 : ℕ) : ℝ) ^ (2 * τ j))⁻¹
  let c : ℕ → J → Finset (Fin d) → ℂ := fun N j A => φ (t N j * ((∑ i ∈ A, n N i : ℕ) : ℝ))
  have hn : ∀ N i, 0 < n N i := fun N i => by positivity
  have h2 : ∀ N, radMoment p (fun j => mult (c N j) (f j)) ≤ K ^ p * radMoment p f := fun N => by
    have h3 := h (Σ i, Fin (n N i)) J (t N) (fun j => by positivity) fun j x => f j (blockSign (n N) x)
    have h4 : ∀ g : J → (Fin d → Bool) → X, radMoment p (fun j x => g j (blockSign (n N) x)) = radMoment p g :=
      fun g => congrArg mean (funext fun s => mean_blockSign (hn N) fun x => ‖∑ j, sgn (s j) • g j x‖ ^ p)
    rw [h4] at h3
    rw [← h4]
    refine le_trans (le_of_eq (congrArg (radMoment p) (funext fun j => funext fun x => ?_))) h3
    exact (mult_blockSign (fun m : ℕ => φ (t N j * (m : ℝ))) (f j) x).symm
  have hx : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hform : ∀ N j (A : Finset (Fin d)), t N j * ((∑ i ∈ A, n N i : ℕ) : ℝ) =
      ∑ i ∈ A, ((N + 1 : ℕ) : ℝ) ^ (2 * i.val + 1) / ((N + 1 : ℕ) : ℝ) ^ (2 * τ j) := fun N j A => by
    rw [Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [t, n]
    rw [Nat.cast_pow, div_eq_inv_mul]
  have hc : ∀ j A, Tendsto (fun N => c N j A) atTop
      (𝓝 (if A ⊆ univ.filter (fun i => i.val < τ j) then 1 else 0)) := fun j A => by
    simp only [c, hform]
    split_ifs with hA
    · refine h0.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun N => ?_⟩)
      · have h3 : ∀ i ∈ A, Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (2 * i.val + 1) / ((N + 1 : ℕ) : ℝ) ^ (2 * τ j))
            atTop (𝓝 0) := fun i hi => by
          have h4 : i.val < τ j := (mem_filter.mp (hA hi)).2
          exact (tendsto_pow_div_pow_atTop_zero (𝕜 := ℝ) (show 2 * i.val + 1 < 2 * τ j by omega)).comp hx
        simpa using tendsto_finsetSum A h3
      · rw [Set.mem_Ici]
        exact sum_nonneg fun i _ => by positivity
    · obtain ⟨i, hi, hi'⟩ := not_subset.mp hA
      have h4 : τ j ≤ i.val := by simpa using hi'
      have h5 := (tendsto_pow_div_pow_atTop_atTop (𝕜 := ℝ) (show 2 * τ j < 2 * i.val + 1 by omega)).comp hx
      refine h1.comp (tendsto_atTop_mono (fun N => ?_) h5)
      exact single_le_sum (f := fun i : Fin d => ((N + 1 : ℕ) : ℝ) ^ (2 * i.val + 1) / ((N + 1 : ℕ) : ℝ) ^ (2 * τ j))
        (fun i _ => by positivity) hi
  have hlim : Tendsto (fun N => radMoment p fun j => mult (c N j) (f j)) atTop
      (𝓝 (radMoment p fun j => condAvg (univ.filter fun i => i.val < τ j) (f j))) := by
    simp only [condAvg_eq_mult, radMoment, mean, smul_eq_mul]
    refine Tendsto.const_mul _ (tendsto_finsetSum _ fun s _ => Tendsto.const_mul _ (tendsto_finsetSum _ fun x _ => ?_))
    refine Tendsto.rpow_const (Tendsto.norm (tendsto_finsetSum _ fun j _ => Tendsto.const_smul ?_ _)) (Or.inr hp.le)
    exact tendsto_finsetSum _ fun A _ => (hc j A).smul_const _
  exact le_of_tendsto hlim (Eventually.of_forall h2)

/-! ### Characterisations of the Stein inequality -/

/-- The operators `e^{-t_j A}`, `t_j ≥ 0`, on all finite cubes are `R`-bounded in `L^p(X)` with constant `K`. -/
def SemigroupRBound (p : ℝ) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] (K : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (J : Type) [Fintype J] [DecidableEq J] (t : J → ℝ), (∀ j, 0 ≤ t j) →
    ∀ f : J → (ι → Bool) → X, radMoment p (fun j => walshSemigroup (t j) (f j)) ≤ K ^ p * radMoment p f

/-- The operators `λ_j (λ_j - A)⁻¹`, `λ_j < 0`, on all finite cubes are `R`-bounded in `L^p(X)` with constant `K`. -/
def ResolventRBound (p : ℝ) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] (K : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (J : Type) [Fintype J] [DecidableEq J] (l : J → ℝ), (∀ j, l j < 0) →
    ∀ f : J → (ι → Bool) → X, radMoment p (fun j => walshResolvent (l j) (f j)) ≤ K ^ p * radMoment p f

/-- **Stein's inequality and the semigroup**: the constants are equal. -/
theorem steinBound_iff_semigroupRBound {p K : ℝ} (hp : 1 ≤ p) (hK : 0 ≤ K) {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] : SteinBound p X K ↔ SemigroupRBound p X K := by
  constructor
  · intro hS ι _ _ J _ _ t ht f
    exact walshSemigroup_realTime hp hK hS t ht f
  · intro h
    refine SteinBound.of_dilations (φ := fun s => Complex.exp (-(s : ℂ))) (by linarith) ?_ ?_ fun ι _ _ J _ _ t ht f => ?_
    · have h1 : Continuous fun s : ℝ => Complex.exp (-(s : ℂ)) := by fun_prop
      have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ici 0))
      simpa using h2
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      have h1 : ∀ s : ℝ, ‖Complex.exp (-(s : ℂ))‖ = Real.exp (-s) := fun s => by simp [Complex.norm_exp]
      simp only [h1]
      exact Real.tendsto_exp_neg_atTop_nhds_zero
    · refine le_trans (le_of_eq (congrArg (radMoment p) (funext fun j => ?_))) (h ι J t (fun j => (ht j).le) f)
      rw [walshSemigroup]
      push_cast
      rfl

/-- **Stein's inequality and the resolvents**: the constants are equal. -/
theorem steinBound_iff_resolventRBound {p K : ℝ} (hp : 1 ≤ p) (hK : 0 ≤ K) {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] : SteinBound p X K ↔ ResolventRBound p X K := by
  have hp0 : 0 < p := by linarith
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  constructor
  · intro hS ι _ _ J _ _ l hl f
    have hb : ∀ j, 0 < -(l j)⁻¹ := fun j => neg_pos.mpr (inv_lt_zero.mpr (hl j))
    have h1 : ∀ s : ℝ, 0 < s → SymbolBound (tupleMult ι J X) (randomSum p ι J X)
        (fun a => Complex.exp (((-(1 + -(l a.1)⁻¹ * #a.2) : ℝ) : ℂ) * s)) (Real.exp (-1 * s) * K) := fun s hs g => by
      have h2 := (radMoment_le_iff hp0 hK _ _).mp
        (walshSemigroup_realTime hp hK hS (fun j => s * -(l j)⁻¹) (fun j => (mul_pos hs (hb j)).le) g)
      have h3 : tupleMult ι J X (fun a => Complex.exp (((-(1 + -(l a.1)⁻¹ * #a.2) : ℝ) : ℂ) * s)) g =
          ((Real.exp (-1 * s) : ℝ) : ℂ) • fun j => walshSemigroup ((s * -(l j)⁻¹ : ℝ) : ℂ) (g j) := by
        funext j
        rw [tupleMult_apply, Pi.smul_apply, walshSemigroup, ← mult_smul_left]
        congr 1
        funext A
        rw [Pi.smul_apply, smul_eq_mul, Complex.ofReal_exp, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [h3, map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]
      exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    have hneg : ∀ a : J × Finset ι, (((-(1 + -(l a.1)⁻¹ * #a.2) : ℝ) : ℂ)).re < 0 := fun a => by
      rw [Complex.ofReal_re]
      have := mul_nonneg (hb a.1).le (Nat.cast_nonneg (α := ℝ) #a.2)
      linarith
    have h2 : SymbolBound (tupleMult ι J X) (randomSum p ι J X)
        (fun a => ∫ s in Set.Ioi (0 : ℝ), Complex.exp (((-(1 + -(l a.1)⁻¹ * #a.2) : ℝ) : ℂ) * s))
        (∫ s in Set.Ioi (0 : ℝ), Real.exp (-1 * s) * K) := by
      refine SymbolBound.integral ?_ (fun a => ?_) ?_
      · exact (ae_restrict_mem measurableSet_Ioi).mono fun s hs => h1 s hs
      · exact integrableOn_exp_mul_complex_Ioi (hneg a) 0
      · exact (integrableOn_exp_mul_Ioi (by norm_num) 0).mul_const _
    have h3 : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-1 * s) * K = K := by
      rw [integral_mul_const, integral_exp_mul_Ioi (by norm_num) 0]
      simp
    have h4 : ∀ a : J × Finset ι, ∫ s in Set.Ioi (0 : ℝ), Complex.exp (((-(1 + -(l a.1)⁻¹ * #a.2) : ℝ) : ℂ) * s) =
        (l a.1 : ℂ) / ((l a.1 : ℂ) - #a.2) := fun a => by
      rw [integral_exp_mul_complex_Ioi (hneg a) 0]
      have h5 : (l a.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hl a.1).ne
      have h6 : (l a.1 : ℂ) - #a.2 ≠ 0 := by
        have : l a.1 - #a.2 ≠ 0 := by
          have := hl a.1
          have := Nat.cast_nonneg (α := ℝ) #a.2
          linarith
        exact_mod_cast this
      have h7 : ((-(1 + -(l a.1)⁻¹ * #a.2) : ℝ) : ℂ) = -((l a.1 : ℂ) - #a.2) / l a.1 := by
        push_cast
        field_simp
        ring
      rw [h7]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      field_simp
    simp only [h3, h4] at h2
    exact (radMoment_le_iff hp0 hK _ _).mpr (h2 f)
  · intro h
    refine SteinBound.of_dilations (φ := fun s => (((1 + s)⁻¹ : ℝ) : ℂ)) hp0 ?_ ?_ fun ι _ _ J _ _ t ht f => ?_
    · have h0 : ContinuousAt (fun s : ℝ => (1 + s)⁻¹) 0 := by
        have h1 : Continuous fun s : ℝ => 1 + s := continuous_const.add continuous_id
        exact h1.continuousAt.inv₀ (by rw [add_zero]; exact one_ne_zero)
      have h1 : ContinuousAt (fun s : ℝ => (((1 + s)⁻¹ : ℝ) : ℂ)) 0 := Complex.continuous_ofReal.continuousAt.comp h0
      have h2 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ici 0))
      simpa using h2
    · have h1 : Tendsto (fun s : ℝ => (1 + s)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ tendsto_id)
      have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
      rw [Complex.ofReal_zero] at h2
      exact h2
    · refine le_trans (le_of_eq (congrArg (radMoment p) (funext fun j => ?_)))
        (h ι J (fun j => -(t j)⁻¹) (fun j => neg_lt_zero.mpr (inv_pos.mpr (ht j))) f)
      rw [walshResolvent]
      congr 1
      funext A
      have h1 : (t j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ht j).ne'
      have h2 : (1 : ℂ) + t j * #A ≠ 0 := by
        have h3 : 1 + t j * #A ≠ 0 := by
          have := mul_nonneg (ht j).le (Nat.cast_nonneg (α := ℝ) #A)
          linarith
        exact_mod_cast h3
      have h4 : ((-(t j)⁻¹ : ℝ) : ℂ) - #A ≠ 0 := fun h5 => h2 (by
        have h6 : (1 : ℂ) + t j * #A = -(t j) * (((-(t j)⁻¹ : ℝ) : ℂ) - #A) := by
          push_cast
          field_simp
          ring
        rw [h6, h5, mul_zero])
      rw [eq_div_iff h4]
      push_cast
      field_simp
      ring

/-- **The Stein property, analyticity and sectoriality are equivalent**, for the Walsh semigroups on all
finite cubes. -/
theorem stein_tfae {p : ℝ} (hp : 1 < p) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] :
    [∃ K, 0 ≤ K ∧ SteinBound p X K,
      ∃ K, 0 ≤ K ∧ SemigroupRBound p X K,
      ∃ K, 0 ≤ K ∧ ResolventRBound p X K,
      ∃ δ M : ℝ, 0 < δ ∧ 0 ≤ M ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (J : Type) [Fintype J] [DecidableEq J]
        (z : J → ℂ), (∀ j, |(z j).im| ≤ δ * (z j).re) → ∀ f : J → (ι → Bool) → X,
          radMoment p (fun j => walshSemigroup (z j) (f j)) ≤ M ^ p * radMoment p f,
      ∃ κ M : ℝ, 0 < κ ∧ 0 ≤ M ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (J : Type) [Fintype J] [DecidableEq J]
        (l : J → ℂ), (∀ j, κ * (l j).re < |(l j).im|) → ∀ f : J → (ι → Bool) → X,
          radMoment p (fun j => walshResolvent (l j) (f j)) ≤ M ^ p * radMoment p f].TFAE := by
  tfae_have 1 ↔ 2 := exists_congr fun K => and_congr_right fun hK => steinBound_iff_semigroupRBound hp.le hK
  tfae_have 1 ↔ 3 := exists_congr fun K => and_congr_right fun hK => steinBound_iff_resolventRBound hp.le hK
  tfae_have 1 → 4 := by
    rintro ⟨K, hK, hS⟩
    obtain ⟨δ, M, hδ, -, hM, h⟩ := walshSemigroup_R_analytic hp K hK
    exact ⟨δ, M, hδ, hM.le, fun ι _ _ J _ _ => h X hS ι J⟩
  tfae_have 4 → 2 := by
    rintro ⟨δ, M, hδ, hM, h⟩
    refine ⟨M, hM, fun ι _ _ J _ _ t ht f => h ι J (fun j => (t j : ℂ)) (fun j => ?_) f⟩
    rw [Complex.ofReal_im, Complex.ofReal_re, abs_zero]
    exact mul_nonneg hδ.le (ht j)
  tfae_have 1 → 5 := by
    rintro ⟨K, hK, hS⟩
    obtain ⟨κ, M, hκ, hM, h⟩ := numberOp_R_sectorial hp K hK
    exact ⟨κ, M, hκ, hM.le, fun ι _ _ J _ _ => h X hS ι J⟩
  tfae_have 5 → 3 := by
    rintro ⟨κ, M, hκ, hM, h⟩
    refine ⟨M, hM, fun ι _ _ J _ _ l hl f => h ι J (fun j => (l j : ℂ)) (fun j => ?_) f⟩
    rw [Complex.ofReal_im, Complex.ofReal_re, abs_zero]
    exact mul_neg_of_pos_of_neg hκ (hl j)
  tfae_finish

end WalshAnalyticityIteratedStein
