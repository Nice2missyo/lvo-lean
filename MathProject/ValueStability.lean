import Mathlib

set_option linter.style.header false

/-! Stability of a value function under a Hoffman-type feasible-set error bound.

This is the quantitative core of Lemma `value_lipschitz`. The general Hoffman
theorem for a fixed finite halfspace system is proved here
(`hoffman_finite_halfspace_system_uniform`), and the transport argument of the
paper -- positive residual of a shifted right-hand side bounded by
`‖rhs‖ ‖s - s'‖`, followed by comparison of optimal objective values -- is
proved in `hoffman_feasible_set_transport_uniform` and
`value_lipschitz_of_finite_halfspace_system`. No right-inverse or row-rank
hypothesis is required.
-/

universe uι uE

namespace LVO.ValueStability

open scoped NNReal

open Filter Topology

/-- Eliminate one coefficient from a nonnegative finite conic
representation when its support admits a nontrivial linear relation. The
replacement keeps the represented vector and nonnegativity, and makes at
least one previously positive coefficient zero. -/
theorem eliminate_dependent_conic_coefficient
    {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [Module ℝ E]
    (normal : ι → E) (s : Finset ι) (coeff relation : ι → ℝ)
    (hcoeffpos : ∀ i ∈ s, 0 < coeff i)
    (hcoeffzero : ∀ i ∉ s, coeff i = 0)
    (hrelpos : ∃ i ∈ s, 0 < relation i)
    (hrelzero : ∀ i ∉ s, relation i = 0)
    (hlinearRelation : ∑ i ∈ s, relation i • normal i = 0) :
    ∃ μ : ι → ℝ, (∀ i, 0 ≤ μ i) ∧
      (∀ i ∉ s, μ i = 0) ∧
      (∑ i, μ i • normal i = ∑ i, coeff i • normal i) ∧
      ∃ j ∈ s, μ j = 0 := by
  classical
  let P := s.filter fun i => 0 < relation i
  have hP : P.Nonempty := by
    rcases hrelpos with ⟨i, his, hci⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨his, hci⟩⟩
  obtain ⟨j, hjP, hjmin⟩ := P.exists_min_image (fun i => coeff i / relation i)
    (by simpa [P] using hP)
  have hjS : j ∈ s := (Finset.mem_filter.mp hjP).1
  have hjC : 0 < relation j := (Finset.mem_filter.mp hjP).2
  let t : ℝ := coeff j / relation j
  let μ : ι → ℝ := fun i => coeff i - t * relation i
  have ht_nonneg : 0 ≤ t := div_nonneg (le_of_lt (hcoeffpos j hjS)) (le_of_lt hjC)
  have ht_min : ∀ i ∈ P, t ≤ coeff i / relation i := by
    intro i hi
    simpa [t] using hjmin i hi
  have hμ_nonneg : ∀ i, 0 ≤ μ i := by
    intro i
    by_cases his : i ∈ s
    · by_cases hci : 0 < relation i
      · have hiP : i ∈ P := Finset.mem_filter.mpr ⟨his, hci⟩
        have hratio := ht_min i hiP
        have hmul : t * relation i ≤ coeff i := (le_div_iff₀ hci).1 hratio
        dsimp [μ]
        linarith
      · have hci' : relation i ≤ 0 := le_of_not_gt hci
        have htc : t * relation i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_nonneg hci'
        dsimp [μ]
        linarith [le_of_lt (hcoeffpos i his)]
    · change 0 ≤ coeff i - t * relation i
      rw [hcoeffzero i his, hrelzero i his]
      simp
  have hμzero : ∀ i ∉ s, μ i = 0 := by
    intro i his
    simp [μ, hcoeffzero i his, hrelzero i his]
  have hsumrel : ∑ i, relation i • normal i = 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ s)
      (fun i hi hnot => by rw [hrelzero i hnot, zero_smul])]
    exact hlinearRelation
  have hrep : ∑ i, μ i • normal i = ∑ i, coeff i • normal i := by
    simp only [μ, sub_smul, Finset.sum_sub_distrib, mul_smul]
    rw [← Finset.smul_sum, hsumrel, smul_zero, sub_zero]
  have hμj : μ j = 0 := by
    dsimp [μ, t]
    field_simp [ne_of_gt hjC]
    ring
  exact ⟨μ, hμ_nonneg, hμzero, hrep, ⟨j, hjS, hμj⟩⟩

/-- A dependent positive support can always be reduced by one conic
coefficient while preserving the represented vector. -/
theorem reduce_dependent_conic_support
    {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [Module ℝ E]
    (normal : ι → E) (s : Finset ι) (coeff : ι → ℝ)
    (hcoeffpos : ∀ i ∈ s, 0 < coeff i)
    (hcoeffzero : ∀ i ∉ s, coeff i = 0)
    (hdependent : ¬ LinearIndepOn ℝ normal s) :
    ∃ μ : ι → ℝ, (∀ i, 0 ≤ μ i) ∧ (∀ i ∉ s, μ i = 0) ∧
      (∑ i, μ i • normal i = ∑ i, coeff i • normal i) ∧
      ∃ j ∈ s, μ j = 0 := by
  classical
  obtain ⟨f, g, hfg, i, hi, hdiff⟩ := not_linearIndepOn_finset_iffₛ.mp hdependent
  let c : ι → ℝ := fun j => if j ∈ s then f j - g j else 0
  have hczero : ∀ j ∉ s, c j = 0 := by
    intro j hj
    simp [c, hj]
  have hrelation' : ∑ j ∈ s, c j • normal j = 0 := by
    have hrel : ∑ j ∈ s, (f j - g j) • normal j = 0 := by
      calc
        ∑ j ∈ s, (f j - g j) • normal j =
            (∑ j ∈ s, f j • normal j) - (∑ j ∈ s, g j • normal j) := by
          simp only [sub_smul, Finset.sum_sub_distrib]
        _ = 0 := sub_eq_zero.mpr hfg
    simpa [c] using hrel
  have hri : c i ≠ 0 := by
    simpa [c, hi] using sub_ne_zero.mpr hdiff
  by_cases hpos : 0 < c i
  · exact eliminate_dependent_conic_coefficient normal s coeff c
      hcoeffpos hcoeffzero ⟨i, hi, hpos⟩
      hczero hrelation'
  · have hneg : c i < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hri
    let c' : ι → ℝ := fun j => -c j
    have hc'zero : ∀ j ∉ s, c' j = 0 := by
      intro j hj
      simp [c', hczero j hj]
    have hrelation'' : ∑ j ∈ s, c' j • normal j = 0 := by
      simp only [c', neg_smul, Finset.sum_neg_distrib]
      rw [hrelation']
      simp
    have hc'pos : 0 < c' i := by
      simpa [c', c, hi] using (neg_pos.mpr hneg)
    exact eliminate_dependent_conic_coefficient normal s coeff c'
      hcoeffpos hcoeffzero ⟨i, hi, hc'pos⟩
      hc'zero hrelation''

/-- Every vector in a finitely generated real cone has a nonnegative
representation whose nonzero generators are linearly independent. Choose a
representation with minimum support cardinality; the preceding reduction
would otherwise produce a strictly smaller one. -/
theorem exists_conic_representation_with_independent_support
    {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [Module ℝ E]
    (normal : ι → E) (coeff : ι → ℝ) (hcoeff : ∀ i, 0 ≤ coeff i) :
    ∃ μ : ι → ℝ, (∀ i, 0 ≤ μ i) ∧
      (∑ i, μ i • normal i = ∑ i, coeff i • normal i) ∧
      LinearIndepOn ℝ normal (Finset.univ.filter fun i => μ i ≠ 0) := by
  classical
  let target : E := ∑ i, coeff i • normal i
  let reps : Set (ι → ℝ) :=
    {v | (∀ i, 0 ≤ v i) ∧ ∑ i, v i • normal i = target}
  let supportCard : (ι → ℝ) → ℕ :=
    fun v => (Finset.univ.filter fun i => v i ≠ 0).card
  let cards : Set ℕ := supportCard '' reps
  have hcardsBound : cards ⊆ Set.Iic (Fintype.card ι) := by
    rintro n ⟨v, -, rfl⟩
    exact Finset.card_le_univ _
  have hcardsFinite : cards.Finite := (Set.finite_Iic _).subset hcardsBound
  have hcardsNonempty : cards.Nonempty := by
    refine ⟨supportCard coeff, coeff, ?_, rfl⟩
    exact ⟨hcoeff, by simp [target]⟩
  obtain ⟨m, hmCards, hmMin⟩ :=
    Set.exists_min_image cards id hcardsFinite hcardsNonempty
  obtain ⟨μ, hμrep, hμcard⟩ := hmCards
  have hμnn : ∀ i, 0 ≤ μ i := hμrep.1
  have hμtarget : ∑ i, μ i • normal i = ∑ i, coeff i • normal i := by
    simpa [target] using hμrep.2
  let s := Finset.univ.filter fun i => μ i ≠ 0
  have hspos : ∀ i ∈ s, 0 < μ i := by
    intro i hi
    have hne := (Finset.mem_filter.mp hi).2
    exact lt_of_le_of_ne (hμnn i) (Ne.symm hne)
  have hszero : ∀ i ∉ s, μ i = 0 := by
    intro i hi
    by_contra hne
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
  by_cases hsind : LinearIndepOn ℝ normal s
  · exact ⟨μ, hμnn, hμtarget, hsind⟩
  · obtain ⟨ν, hνnn, hνzero, hνtarget, j, hjS, hνj⟩ :=
      reduce_dependent_conic_support normal s μ hspos hszero hsind
    have hνRep : ν ∈ reps := by
      refine ⟨hνnn, ?_⟩
      simpa [target] using hνtarget.trans hμtarget
    let t := Finset.univ.filter fun i => ν i ≠ 0
    have htSubset : t ⊆ s.erase j := by
      intro i hi
      have hνi := (Finset.mem_filter.mp hi).2
      have his : i ∈ s := by
        by_contra hnot
        exact hνi (hνzero i hnot)
      have hne : i ≠ j := by
        intro heq
        subst i
        exact hνi hνj
      exact Finset.mem_erase.mpr ⟨hne, his⟩
    have htCard : t.card < s.card := by
      calc
        t.card ≤ (s.erase j).card := Finset.card_le_card htSubset
        _ < s.card := Finset.card_erase_lt_of_mem hjS
    have hνcard : supportCard ν < m := by
      dsimp [supportCard, t, s] at *
      rw [← hμcard]
      exact htCard
    have hνinCards : supportCard ν ∈ cards := ⟨ν, hνRep, rfl⟩
    have hmin := hmMin (supportCard ν) hνinCards
    dsimp at hmin
    omega

/-- One-dimensional Hoffman error bound for a single consistent linear
inequality. The feasible point is obtained by clipping `x` at the boundary
`b / a`; the constant is the inverse slope. -/
theorem scalar_hoffman_inequality
    {a b x : ℝ} (ha : 0 < a) :
    ∃ y : ℝ, a * y ≤ b ∧
      |y - x| ≤ max (a * x - b) 0 / a := by
  by_cases hx : a * x ≤ b
  · refine ⟨x, hx, ?_⟩
    simp [hx]
  · refine ⟨b / a, ?_, ?_⟩
    · rw [mul_div_cancel₀ b (ne_of_gt ha)]
    · have hres : 0 < a * x - b := by linarith
      rw [max_eq_left (le_of_lt hres)]
      have habs : |b / a - x| = (a * x - b) / a := by
        have hax : b ≤ a * x := le_of_not_ge hx
        have hsign : b / a - x ≤ 0 := by
          have hdiv := (div_le_iff₀ ha).2 (by simpa [mul_comm] using hax)
          linarith
        rw [abs_of_nonpos hsign]
        field_simp
        ring
      rw [habs]

/-- Scalar Hoffman bound for either sign of a nonzero slope. The positive
part of the constraint violation divided by `|a|` is exactly the distance
needed to reach the half-line `a * y ≤ b`. -/
theorem scalar_hoffman_inequality_signed
    {a b x : ℝ} (ha : a ≠ 0) :
    ∃ y : ℝ, a * y ≤ b ∧
      |y - x| ≤ max (a * x - b) 0 / |a| := by
  by_cases hx : a * x ≤ b
  · refine ⟨x, hx, ?_⟩
    simp [hx]
  · refine ⟨b / a, ?_, ?_⟩
    · rw [mul_div_cancel₀ b ha]
    · have hviol : 0 < a * x - b := by linarith
      rw [max_eq_left (le_of_lt hviol)]
      have hdiff : b / a - x = -(a * x - b) / a := by
        field_simp
        ring
      rw [hdiff, abs_div, abs_neg, abs_of_pos hviol]

/-- Finite-system Hoffman estimate for independent coordinate constraints.
Unlike a right-inverse argument, this allows any finite number of rows and
handles each row's slope sign separately. The common slope lower bound gives
the uniform constant `1 / δ` in the sup norm. -/
theorem diagonal_hoffman_inequality
    {ι : Type*} [Fintype ι] (a b x : ι → ℝ) {δ : ℝ}
    (hδ : 0 < δ)
    (hzero : ∀ i, a i = 0 → 0 ≤ b i)
    (haδ : ∀ i, a i ≠ 0 → δ ≤ |a i|) :
    ∃ y : ι → ℝ, (∀ i, a i * y i ≤ b i) ∧
      ‖y - x‖ ≤ (1 / δ) * ‖fun i => max (a i * x i - b i) 0‖ := by
  have hcoordExists (i : ι) :
      ∃ yi : ℝ, a i * yi ≤ b i ∧
        |yi - x i| ≤ max (a i * x i - b i) 0 / |a i| := by
    by_cases hAi : a i = 0
    · refine ⟨x i, ?_, ?_⟩
      · simpa [hAi] using hzero i hAi
      · simp [hAi, hzero i hAi]
    · exact scalar_hoffman_inequality_signed hAi
  choose y hy using hcoordExists
  refine ⟨y, (fun i => (hy i).1), ?_⟩
  let r : ι → ℝ := fun i => max (a i * x i - b i) 0
  have hbound : ∀ i, ‖y i - x i‖ ≤ (1 / δ) * ‖r‖ := by
    intro i
    have hres : 0 ≤ r i := le_max_right _ _
    have hratio : r i / |a i| ≤ r i / δ := by
      by_cases hAi : a i = 0
      · have hrzero : r i = 0 := by
          dsimp [r]
          rw [hAi]
          simp [hzero i hAi]
        rw [hrzero]
        simp
      · exact div_le_div_of_nonneg_left hres hδ (haδ i hAi)
    have hcoord : ‖y i - x i‖ ≤ r i / δ := by
      rw [Real.norm_eq_abs]
      exact le_trans (hy i).2 hratio
    have hsup : ‖r i‖ ≤ ‖r‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg r)).1 le_rfl i
    have hmul : r i / δ ≤ (1 / δ) * ‖r‖ := by
      rw [div_eq_mul_inv, one_div]
      calc
        r i * δ⁻¹ = δ⁻¹ * r i := by ring
        _ ≤ δ⁻¹ * ‖r‖ :=
          mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hsup)
            (inv_nonneg.mpr (le_of_lt hδ))
    calc
      ‖y i - x i‖ ≤ r i / δ := hcoord
      _ ≤ (1 / δ) * ‖r‖ := by simpa [one_div] using hmul
  have hpi : ‖y - x‖ ≤ (1 / δ) * ‖r‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    simpa [Pi.sub_apply] using hbound i
  simpa [r] using hpi

/-- Exact clipping bound for an interval constraint. The clipped point is
feasible for `[l,u]`; its displacement is bounded by the larger of the two
positive endpoint violations. -/
theorem scalar_interval_hoffman
    {l u x : ℝ} (hlu : l ≤ u) :
    ∃ y : ℝ, l ≤ y ∧ y ≤ u ∧
      |y - x| ≤ max (max (l - x) 0) (max (x - u) 0) := by
  let y := min (max x l) u
  refine ⟨y, ?_, ?_, ?_⟩
  · dsimp [y]
    exact le_min (le_max_right _ _) hlu
  · dsimp [y]
    exact min_le_right _ _
  · dsimp [y]
    by_cases hlow : x < l
    · have hx : max x l = l := max_eq_right (le_of_lt hlow)
      have hy : min (max x l) u = l := by rw [hx, min_eq_left hlu]
      rw [hy, abs_of_nonneg (sub_nonneg.mpr (le_of_lt hlow))]
      have hleft : max (l - x) 0 = l - x := max_eq_left (le_of_lt (sub_pos.mpr hlow))
      have hright : max (x - u) 0 = 0 := by
        rw [max_eq_right]
        linarith
      rw [hleft, hright]
      exact le_max_left _ _
    · have hlow' : l ≤ x := le_of_not_gt hlow
      by_cases hhigh : u < x
      · have hx : max x l = x := max_eq_left hlow'
        have hy : min (max x l) u = u := by rw [hx, min_eq_right (le_of_lt hhigh)]
        rw [hy, abs_of_nonpos (sub_nonpos.mpr (le_of_lt hhigh))]
        have hleft : max (l - x) 0 = 0 := by
          rw [max_eq_right]
          linarith
        have hright : max (x - u) 0 = x - u :=
          max_eq_left (le_of_lt (sub_pos.mpr hhigh))
        rw [hleft, hright]
        have heq : -(u - x) = x - u := by ring
        rw [heq]
        exact le_max_right _ _
      · have hhigh' : x ≤ u := le_of_not_gt hhigh
        have hx : max x l = x := max_eq_left hlow'
        have hy : min (max x l) u = x := by rw [hx, min_eq_left hhigh']
        rw [hy]
        simp only [sub_self, abs_zero]
        have hleft : max (l - x) 0 = 0 := by
          rw [max_eq_right]
          linarith
        have hright : max (x - u) 0 = 0 := by
          rw [max_eq_right]
          linarith
        rw [hleft, hright]
        simp

/-- Residual control from a complementary active-normal representation.
This is the quantitative step in the projection proof of Hoffman stability:
if `x-y` is a nonnegative combination of normals active at the feasible point
`y`, and the coefficient sum is bounded by `C ‖x-y‖`, then the distance to
feasibility is bounded by `C` times the sup norm of the positive residual.
The finite active-normal coefficient estimate is isolated as `hcoef`. -/
theorem hoffman_from_bounded_active_multipliers
    {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (normal : ι → E) (b : ι → ℝ) (x y : E) (mult : ι → ℝ) {C : ℝ}
    (hC : 0 ≤ C)
    (_hy : ∀ i, inner ℝ (normal i) y ≤ b i)
    (hmult : ∀ i, 0 ≤ mult i)
    (hactive : ∀ i, mult i ≠ 0 → inner ℝ (normal i) y = b i)
    (hrepresentation : x - y = ∑ i, mult i • normal i)
    (hcoef : ∑ i, mult i ≤ C * ‖x - y‖) :
    ‖x - y‖ ≤ C *
      ‖fun i => max (inner ℝ (normal i) x - b i) 0‖ := by
  let r : ι → ℝ := fun i => max (inner ℝ (normal i) x - b i) 0
  have hrnonneg : 0 ≤ ‖r‖ := norm_nonneg _
  have hrcoord : ∀ i, r i ≤ ‖r‖ := by
    intro i
    have hnorm :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg r)).1 le_rfl i
    have hri : 0 ≤ r i := by dsimp [r]; positivity
    simpa [Real.norm_eq_abs, abs_of_nonneg hri] using hnorm
  have hterm : ∀ i, mult i * inner ℝ (normal i) (x - y) ≤ mult i * ‖r‖ := by
    intro i
    by_cases hmult_i : mult i = 0
    · simp [hmult_i]
    · have hact := hactive i hmult_i
      have hraw : inner ℝ (normal i) (x - y) =
          inner ℝ (normal i) x - b i := by
        rw [inner_sub_right, hact]
      have hle : inner ℝ (normal i) (x - y) ≤ r i := by
        rw [hraw]
        exact le_max_left _ _
      exact mul_le_mul_of_nonneg_left
        (le_trans hle (hrcoord i)) (hmult i)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  have hnormsq : ‖x - y‖ ^ 2 ≤ ‖r‖ * (∑ i, mult i) := by
    have hinner : inner ℝ (x - y) (x - y) =
        ∑ i, mult i * inner ℝ (normal i) (x - y) := by
      calc
        inner ℝ (x - y) (x - y) =
            inner ℝ (∑ i, mult i • normal i) (x - y) := by rw [hrepresentation]
        _ = ∑ i, inner ℝ (mult i • normal i) (x - y) := sum_inner _ _ _
        _ = ∑ i, mult i * inner ℝ (normal i) (x - y) := by
          simp [inner_smul_left]
    rw [← real_inner_self_eq_norm_sq, hinner]
    calc
      (∑ i, mult i * inner ℝ (normal i) (x - y)) ≤
          ∑ i, mult i * ‖r‖ := hsum
      _ = ‖r‖ * (∑ i, mult i) := by rw [← Finset.sum_mul]; ring
  have hcoef' := mul_le_mul_of_nonneg_left hcoef hrnonneg
  have hnorm_nonneg : 0 ≤ ‖x - y‖ := norm_nonneg _
  by_cases hzero : ‖x - y‖ = 0
  · rw [hzero]
    exact mul_nonneg hC (norm_nonneg _)
  · have hpos : 0 < ‖x - y‖ := lt_of_le_of_ne hnorm_nonneg (Ne.symm hzero)
    have htarget : ‖x - y‖ ^ 2 ≤ ‖r‖ * (C * ‖x - y‖) :=
      le_trans hnormsq (by nlinarith [hcoef'])
    nlinarith [htarget]

/-- The coefficient estimate required by `hoffman_from_bounded_active_multipliers`
is automatic when the represented active normals are linearly independent.
Here `T` maps coefficient vectors to their normal combination, and `R` is a
left inverse of that map. The finite coefficient norm is bounded by the sum
of its coordinate norms, giving the explicit constant `card ι * ‖R‖`. -/
theorem hoffman_from_left_invertible_active_normals
    {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (normal : ι → E) (T : (ι → ℝ) →L[ℝ] E)
    (R : E →L[ℝ] (ι → ℝ))
    (hLeftInv : ∀ c, R (T c) = c)
    (b : ι → ℝ) (x y : E) (mult : ι → ℝ)
    (_hy : ∀ i, inner ℝ (normal i) y ≤ b i)
    (hmult : ∀ i, 0 ≤ mult i)
    (hactive : ∀ i, mult i ≠ 0 → inner ℝ (normal i) y = b i)
    (hrepresentation : T mult = x - y)
    (hnormal : T mult = ∑ i, mult i • normal i) :
    ‖x - y‖ ≤ (Fintype.card ι * ‖R‖) *
      ‖fun i => max (inner ℝ (normal i) x - b i) 0‖ := by
  have hcoord : ∑ i, mult i ≤ (Fintype.card ι : ℝ) * ‖mult‖ := by
    calc
      ∑ i, mult i ≤ ∑ i, ‖mult i‖ :=
        Finset.sum_le_sum fun i _ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hmult i)]
      _ ≤ ∑ _i : ι, ‖mult‖ :=
        Finset.sum_le_sum fun i _ => norm_le_pi_norm mult i
      _ = (Fintype.card ι : ℝ) * ‖mult‖ := by simp
  have hmultnorm : ‖mult‖ ≤ ‖R‖ * ‖T mult‖ := by
    calc
      ‖mult‖ = ‖R (T mult)‖ := by rw [hLeftInv]
      _ ≤ ‖R‖ * ‖T mult‖ := R.le_opNorm _
  have hcoef : ∑ i, mult i ≤
      (Fintype.card ι * ‖R‖) * ‖x - y‖ := by
    rw [hrepresentation] at hmultnorm
    calc
      ∑ i, mult i ≤ (Fintype.card ι : ℝ) * ‖mult‖ := hcoord
      _ ≤ (Fintype.card ι : ℝ) * (‖R‖ * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left hmultnorm (by positivity)
      _ = (Fintype.card ι * ‖R‖) * ‖x - y‖ := by ring
  have hrepresentation' : x - y = ∑ i, mult i • normal i :=
    hrepresentation.symm.trans hnormal
  exact hoffman_from_bounded_active_multipliers normal b x y mult
    (C := (Fintype.card ι : ℝ) * ‖R‖) (by positivity) _hy hmult hactive
    hrepresentation' hcoef

/-- Injectivity of the finite active-normal coefficient map supplies the
left inverse needed for a quantitative Hoffman estimate. Finite-dimensionality
turns the algebraic left inverse into a continuous linear map, whose operator
norm is the (possibly non-sharp) Hoffman constant. -/
theorem hoffman_from_injective_active_normal_map
    {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (normal : ι → E) (T : (ι → ℝ) →L[ℝ] E)
    (hT : Function.Injective T)
    (b : ι → ℝ) (x y : E) (mult : ι → ℝ)
    (_hy : ∀ i, inner ℝ (normal i) y ≤ b i)
    (hmult : ∀ i, 0 ≤ mult i)
    (hactive : ∀ i, mult i ≠ 0 → inner ℝ (normal i) y = b i)
    (hrepresentation : T mult = x - y)
    (hnormal : ∀ c, T c = ∑ i, c i • normal i) :
    ∃ C : ℝ, 0 ≤ C ∧ ‖x - y‖ ≤ ((Fintype.card ι : ℝ) * C) *
      ‖fun i => max (inner ℝ (normal i) x - b i) 0‖ := by
  let g := T.toLinearMap.leftInverse
  have hker : LinearMap.ker T.toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot.mpr hT
  let R : E →L[ℝ] (ι → ℝ) := ⟨g, g.continuous_of_finiteDimensional⟩
  have hLeftInv : ∀ c, R (T c) = c := by
    intro c
    change g (T c) = c
    exact LinearMap.leftInverse_apply_of_inj hker c
  have hbound := hoffman_from_left_invertible_active_normals
    normal T R hLeftInv b x y mult _hy hmult hactive hrepresentation (hnormal mult)
  exact ⟨‖R‖, norm_nonneg _, hbound⟩

/-- Usable form of the active-normal estimate: linear independence of the
normals itself supplies injectivity of the coefficient map and its canonical
finite linear-combination representation. -/
theorem hoffman_from_linearly_independent_active_normals
    {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (normal : ι → E) (hnormal : LinearIndependent ℝ normal)
    (b : ι → ℝ) (x y : E) (mult : ι → ℝ)
    (_hy : ∀ i, inner ℝ (normal i) y ≤ b i)
    (hmult : ∀ i, 0 ≤ mult i)
    (hactive : ∀ i, mult i ≠ 0 → inner ℝ (normal i) y = b i)
    (hrepresentation : ∑ i, mult i • normal i = x - y) :
    ∃ C : ℝ, 0 ≤ C ∧ ‖x - y‖ ≤ ((Fintype.card ι : ℝ) * C) *
      ‖fun i => max (inner ℝ (normal i) x - b i) 0‖ := by
  let Tlin : (ι → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ normal
  let T : (ι → ℝ) →L[ℝ] E := ⟨Tlin, Tlin.continuous_of_finiteDimensional⟩
  have hT : Function.Injective T := by
    intro c d h
    apply LinearIndependent.fintypeLinearCombination_injective hnormal
    exact h
  have hsum : T mult = ∑ i, mult i • normal i := by
    simp [T, Tlin, Fintype.linearCombination_apply]
  have hrep : T mult = x - y := hsum.trans hrepresentation
  have hcomb : ∀ c, T c = ∑ i, c i • normal i := by
    intro c
    simp [T, Tlin, Fintype.linearCombination_apply]
  exact hoffman_from_injective_active_normal_map normal T hT b x y mult
    _hy hmult hactive hrep hcomb

/-- An independent finite family has a coefficient-sum bound controlled by
the norm of its linear combination. The constant is obtained from the
operator norm of a continuous left inverse of its coefficient map. -/
theorem exists_coefficient_sum_bound_of_linearIndepOn
    {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (normal : ι → E) (s : Finset ι)
    (hind : LinearIndepOn ℝ normal (s : Set ι)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ coeff : s → ℝ,
      (∀ i, 0 ≤ coeff i) →
      ∑ i, coeff i ≤ C * ‖∑ i, coeff i • normal i.1‖ := by
  let normalS : s → E := fun i => normal i.1
  have hLI : LinearIndependent ℝ normalS := hind.linearIndependent
  let Tlin : (s → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ normalS
  let T : (s → ℝ) →L[ℝ] E := ⟨Tlin, Tlin.continuous_of_finiteDimensional⟩
  have hT : Function.Injective T := by
    intro c d h
    apply LinearIndependent.fintypeLinearCombination_injective hLI
    exact h
  let g := T.toLinearMap.leftInverse
  have hker : LinearMap.ker T.toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot.mpr hT
  let R : E →L[ℝ] (s → ℝ) := ⟨g, g.continuous_of_finiteDimensional⟩
  have hleft : ∀ c, R (T c) = c := by
    intro c
    change g (T c) = c
    exact LinearMap.leftInverse_apply_of_inj hker c
  have hcomb : ∀ c, T c = ∑ i, c i • normalS i := by
    intro c
    simp [T, Tlin, Fintype.linearCombination_apply]
  refine ⟨(Fintype.card s : ℝ) * ‖R‖, by positivity, ?_⟩
  intro coeff hcoeff
  have hcoord : ∑ i, coeff i ≤ (Fintype.card s : ℝ) * ‖coeff‖ := by
    calc
      ∑ i, coeff i ≤ ∑ i, ‖coeff i‖ :=
        Finset.sum_le_sum fun i _ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hcoeff i)]
      _ ≤ ∑ _i : s, ‖coeff‖ :=
        Finset.sum_le_sum fun i _ => norm_le_pi_norm coeff i
      _ = (Fintype.card s : ℝ) * ‖coeff‖ := by simp
  have hcoeffnorm : ‖coeff‖ ≤ ‖R‖ * ‖T coeff‖ := by
    calc
      ‖coeff‖ = ‖R (T coeff)‖ := by rw [hleft]
      _ ≤ ‖R‖ * ‖T coeff‖ := R.le_opNorm _
  calc
    ∑ i, coeff i ≤ (Fintype.card s : ℝ) * ‖coeff‖ := hcoord
    _ ≤ (Fintype.card s : ℝ) * (‖R‖ * ‖T coeff‖) :=
      mul_le_mul_of_nonneg_left hcoeffnorm (by positivity)
    _ = ((Fintype.card s : ℝ) * ‖R‖) * ‖∑ i, coeff i • normalS i‖ := by
      rw [hcomb]
      ring

/-- A single coefficient-sum constant works for every linearly independent
subfamily of a fixed finite collection of normals. Finiteness is essential
here: we take the maximum of the left-inverse bounds over all row subsets. -/
theorem exists_uniform_coefficient_sum_bound
    {ι E : Type*} [Finite ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (normal : ι → E) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : Finset ι),
      LinearIndepOn ℝ normal (s : Set ι) →
      ∀ coeff : s → ℝ, (∀ i, 0 ≤ coeff i) →
      ∑ i, coeff i ≤ K * ‖∑ i, coeff i • normal i.1‖ := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let localC : Finset ι → ℝ := fun s =>
    if hs : LinearIndepOn ℝ normal (s : Set ι) then
      Classical.choose (exists_coefficient_sum_bound_of_linearIndepOn normal s hs)
    else 0
  have localC_nonneg : ∀ s : Finset ι, 0 ≤ localC s := by
    intro s
    by_cases hs : LinearIndepOn ℝ normal (s : Set ι)
    · simpa [localC, hs] using (Classical.choose_spec
        (exists_coefficient_sum_bound_of_linearIndepOn normal s hs)).1
    · simp [localC, hs]
  have localC_bound : ∀ (s : Finset ι), LinearIndepOn ℝ normal (s : Set ι) →
      ∀ coeff : s → ℝ, (∀ i, 0 ≤ coeff i) →
      ∑ i, coeff i ≤ localC s * ‖∑ i, coeff i • normal i.1‖ := by
    intro s hs coeff hcoeff
    simpa [localC, hs] using
      (Classical.choose_spec
        (exists_coefficient_sum_bound_of_linearIndepOn normal s hs)).2 coeff hcoeff
  let K : ℝ := Finset.univ.sup' Finset.univ_nonempty localC
  have hK : 0 ≤ K := by
    change 0 ≤ Finset.univ.sup' Finset.univ_nonempty localC
    exact le_trans (localC_nonneg ∅)
      (Finset.le_sup' localC (Finset.mem_univ ∅))
  refine ⟨K, hK, ?_⟩
  intro s hs coeff hcoeff
  have hlocal := localC_bound s hs coeff hcoeff
  have hsup : localC s ≤ K := by
    change localC s ≤ Finset.univ.sup' Finset.univ_nonempty localC
    exact Finset.le_sup' localC (Finset.mem_univ s)
  exact le_trans hlocal (mul_le_mul_of_nonneg_right hsup (norm_nonneg _))

/-- The same uniform coefficient estimate holds for any finite injective
selection of rows, even when its index type is not itself a row subtype. -/
theorem uniform_coefficient_sum_bound_of_linearIndependent_selection
    {ι : Type uι} {κ : Type uι} {E : Type*} [Finite ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (normal : ι → E) (pick : κ → ι)
    (hind : LinearIndependent ℝ (normal ∘ pick)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ mult : κ → ℝ, (∀ i, 0 ≤ mult i) →
      ∑ i, mult i ≤ K * ‖∑ i, mult i • normal (pick i)‖ := by
  classical
  have hvec : Function.Injective (normal ∘ pick) := hind.injective
  have hpick : Function.Injective pick := by
    intro a b hab
    apply hvec
    exact congrArg normal hab
  let rows : Finset ι := Finset.univ.image pick
  have hrows : (rows : Set ι) = Set.range pick := by
    ext i
    simp [rows]
  let e : κ ≃ rows :=
      (Equiv.ofInjective pick hpick).trans
      (Equiv.subtypeEquiv (Equiv.refl ι) (by
        intro i
        simp [rows]))
  have he : ∀ i, (e i : ι) = pick i := by
    intro i
    simp [e]
  have hindRows : LinearIndepOn ℝ normal (rows : Set ι) := by
    rw [hrows]
    simpa only [Set.image_univ] using
      (LinearIndepOn.image_of_comp pick normal
        (linearIndepOn_univ_iff.mpr hind))
  obtain ⟨K, hK, hbound⟩ := exists_uniform_coefficient_sum_bound normal
  refine ⟨K, hK, ?_⟩
  intro mult hmult
  let coeff : rows → ℝ := fun i => mult (e.symm i)
  have hcoeff : ∀ i, 0 ≤ coeff i := fun i => hmult (e.symm i)
  have hsum : (∑ i : rows, coeff i) = ∑ i, mult i := by
    calc
      (∑ i : rows, coeff i) = ∑ i : κ, coeff (e i) := (e.sum_comp _).symm
      _ = ∑ i, mult i := by simp [coeff]
  have hvecsum : (∑ i : rows, coeff i • normal i.1) =
      ∑ i, mult i • normal (pick i) := by
    symm
    calc
      (∑ i, mult i • normal (pick i)) =
          ∑ i, mult i • normal (e i).1 := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [he]
      _ = ∑ i : κ, coeff (e i) • normal (e i).1 := by
            simp [coeff]
      _ = ∑ i : rows, coeff i • normal i.1 :=
        e.sum_comp (fun i => coeff i • normal i.1)
  have h := hbound rows hindRows coeff hcoeff
  rw [hsum, hvecsum] at h
  exact h

/-- The nonnegative cone generated by a finite family of vectors is closed in
finite dimension. A convergent sequence of cone combinations can be reduced
to independent supports; the uniform coefficient estimate keeps all reduced
coefficients in one compact ball, so a convergent coefficient subsequence
gives a representation of the limit. -/
theorem isClosed_finite_conic_hull
    {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (normal : ι → E) :
    IsClosed {x : E | ∃ coeff : ι → ℝ, (∀ i, 0 ≤ coeff i) ∧
      x = ∑ i, coeff i • normal i} := by
  let C : Set E := {x : E | ∃ coeff : ι → ℝ, (∀ i, 0 ≤ coeff i) ∧
      x = ∑ i, coeff i • normal i}
  apply (isSeqClosed_iff_isClosed (M := C)).1
  intro seq limit hseq hlim
  choose coeff hcoeff hrep using fun n => hseq n
  obtain ⟨K, hK, hbound⟩ := exists_uniform_coefficient_sum_bound normal
  let reduced : ℕ → (ι → ℝ) := fun n => Classical.choose
    (exists_conic_representation_with_independent_support normal (coeff n) (hcoeff n))
  have hred_nonneg : ∀ n i, 0 ≤ reduced n i := by
    intro n i
    exact (Classical.choose_spec
      (exists_conic_representation_with_independent_support normal (coeff n) (hcoeff n))).1 i
  have hred_rep : ∀ n, ∑ i, reduced n i • normal i = seq n := by
    intro n
    have hs := Classical.choose_spec
      (exists_conic_representation_with_independent_support normal (coeff n) (hcoeff n))
    rw [hs.2.1]
    exact (hrep n).symm
  have hred_ind : ∀ n, LinearIndepOn ℝ normal
      (Finset.univ.filter fun i => reduced n i ≠ 0 : Finset ι) := by
    intro n
    exact (Classical.choose_spec
      (exists_conic_representation_with_independent_support normal (coeff n) (hcoeff n))).2.2
  have hred_bound : ∀ n, ∑ i, reduced n i ≤ K * ‖seq n‖ := by
    intro n
    have hs := hbound (Finset.univ.filter fun i => reduced n i ≠ 0)
      (hred_ind n) (fun i => reduced n i) (fun i => hred_nonneg n i)
    have hzero : ∀ i ∉ (Finset.univ.filter fun i => reduced n i ≠ 0), reduced n i = 0 := by
      intro i hi
      exact Classical.not_not.mp (by simpa using hi)
    let u : Finset ι := Finset.univ.filter fun i => reduced n i ≠ 0
    have hsumSubset : (∑ i : u, reduced n i • normal i.1) =
        ∑ i ∈ u, reduced n i • normal i :=
      Finset.sum_coe_sort u (fun i : ι => reduced n i • normal i)
    have hsum : (∑ i : u, reduced n i • normal i.1) = seq n := by
      calc
        _ = ∑ i, reduced n i • normal i := by
          rw [hsumSubset]
          apply Finset.sum_subset (Finset.subset_univ u)
          intro i hi hnot
          simp [hzero i hnot]
        _ = seq n := hred_rep n
    have hsumCoeff : (∑ i : u, reduced n i) = ∑ i, reduced n i := by
      calc
        (∑ i : u, reduced n i) = ∑ i ∈ u, reduced n i := Finset.sum_coe_sort u _
        _ = ∑ i, reduced n i := by
          apply Finset.sum_subset (Finset.subset_univ u)
          intro i hi hnot
          simp [hzero i hnot]
    rw [hsum] at hs
    rw [← hsumCoeff]
    exact hs
  have hbdd : ∀ n i, ‖reduced n i‖ ≤ K * ‖seq n‖ := by
    intro n i
    have hnonneg := hred_nonneg n i
    have hsum := hred_bound n
    have hcoord : reduced n i ≤ ∑ j, reduced n j :=
      Finset.single_le_sum (fun j _ => hred_nonneg n j) (Finset.mem_univ i)
    have hnorm : ‖reduced n i‖ = reduced n i := by
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact le_trans (by rw [hnorm])
      (le_trans hcoord hsum)
  have hseq_bdd : Bornology.IsBounded (Set.range seq) :=
    Metric.isBounded_range_of_tendsto seq hlim
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hseq_bdd
  have hRnonneg : 0 ≤ R :=
    le_trans (norm_nonneg (seq 0)) (hR (seq 0) (Set.mem_range_self 0))
  have hred_bdd : Bornology.IsBounded (Set.range reduced) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨K * R, ?_⟩
    rintro v ⟨n, rfl⟩
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hK hRnonneg)).2
    intro i
    have hi := hbdd n i
    have hn := hR (seq n) (Set.mem_range_self n)
    calc
      ‖reduced n i‖ ≤ K * ‖seq n‖ := hi
      _ ≤ K * R := mul_le_mul_of_nonneg_left hn hK
  obtain ⟨coeffLim, _, φ, hφmono, hφ⟩ :=
    tendsto_subseq_of_bounded hred_bdd (fun n => Set.mem_range_self n)
  have hseqφ : Tendsto (fun n => seq (φ n)) atTop (𝓝 limit) :=
    hlim.comp hφmono.tendsto_atTop
  have hcoeffφ : Tendsto (fun n => reduced (φ n)) atTop (𝓝 coeffLim) := hφ
  have hnonnegLim : ∀ i, 0 ≤ coeffLim i := by
    intro i
    exact ge_of_tendsto (tendsto_pi_nhds.1 hcoeffφ i)
      (Eventually.of_forall fun n => hred_nonneg (φ n) i)
  refine ⟨coeffLim, hnonnegLim, ?_⟩
  have hsumlim : Tendsto
      (fun n => ∑ i ∈ (Finset.univ : Finset ι), reduced (φ n) i • normal i)
      atTop (𝓝 (∑ i ∈ (Finset.univ : Finset ι), coeffLim i • normal i)) := by
    apply tendsto_finsetSum
    intro i hi
    exact (tendsto_pi_nhds.1 hcoeffφ i).smul_const (normal i)
  have hsumlim' : Tendsto (fun n => ∑ i, reduced (φ n) i • normal i) atTop
      (𝓝 (∑ i, coeffLim i • normal i)) := by
    simpa using hsumlim
  exact tendsto_nhds_unique hseqφ (by simpa [hred_rep] using hsumlim')



/-- Complete finite active-certificate Hoffman estimate. The initial conic
representation is restricted to the active rows, so the support-minimization
step cannot introduce an inactive constraint. -/
theorem hoffman_from_conic_active_certificate
    {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (normal : ι → E) (bound : ι → ℝ) (s : Finset ι)
    (coeff : ι → ℝ) (x y : E)
    (hcoeffpos : ∀ i ∈ s, 0 < coeff i)
    (hcoeffzero : ∀ i ∉ s, coeff i = 0)
    (hactive : ∀ i ∈ s, inner ℝ (normal i) y = bound i)
    (hrepresentation : ∑ i, coeff i • normal i = x - y) :
    ∃ K : ℝ, 0 ≤ K ∧ ‖x - y‖ ≤ K *
      ‖fun i => max (inner ℝ (normal i) x - bound i) 0‖ := by
  let normalS : s → E := fun i => normal i.1
  obtain ⟨K, hK, huniform⟩ := exists_uniform_coefficient_sum_bound normalS
  let coeffS : s → ℝ := fun i => coeff i.1
  have hcoeffS : ∀ i : s, 0 ≤ coeffS i := by
    intro i
    exact le_of_lt (hcoeffpos i.1 i.2)
  obtain ⟨μS, hμS, hμtarget, hμind⟩ :=
    exists_conic_representation_with_independent_support normalS coeffS hcoeffS
  let u : Finset s := Finset.univ.filter fun i => μS i ≠ 0
  let pick : u → ι := fun i => i.1.1
  let mult : u → ℝ := fun i => μS i.1
  have hpickInd : LinearIndependent ℝ (normal ∘ pick) := by
    change LinearIndependent ℝ (fun i : u => normalS i.1)
    exact hμind
  have hmult : ∀ i, 0 ≤ mult i := by
    intro i
    exact hμS i.1
  have hact : ∀ i, mult i ≠ 0 →
      inner ℝ (normal (pick i)) y = bound (pick i) := by
    intro i hi
    apply hactive (pick i) i.1.2
  have hactAll : ∀ i : u,
      inner ℝ (normal (pick i)) y = bound (pick i) := by
    intro i
    apply hactive (pick i) i.1.2
  have hsumμ : ∑ i : u, mult i • normal (pick i) =
      ∑ i : s, μS i • normalS i := by
    calc
      (∑ i : u, mult i • normal (pick i)) =
          ∑ i : u, μS i.1 • normalS i.1 := by
            rfl
      _ = ∑ i ∈ u, μS i • normalS i := by
            exact Finset.sum_coe_sort u (fun i : s => μS i • normalS i)
      _ = ∑ i : s, μS i • normalS i := by
            apply Finset.sum_subset (Finset.subset_univ u)
            intro i hi hnot
            have hzero : μS i = 0 := by
              by_contra hne
              exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
            simp [hzero]
  have hsumCoeffS : ∑ i : s, coeffS i • normalS i =
      ∑ i, coeff i • normal i := by
    calc
      (∑ i : s, coeffS i • normalS i) =
          ∑ i ∈ s, coeff i • normal i := by
            exact Finset.sum_coe_sort s (fun i : ι => coeff i • normal i)
      _ = ∑ i, coeff i • normal i := by
            apply Finset.sum_subset (Finset.subset_univ s)
            intro i hi hnot
            simp [hcoeffzero i hnot]
  have hrep : ∑ i : u, mult i • normal (pick i) = x - y := by
    rw [hsumμ, hμtarget, hsumCoeffS]
    exact hrepresentation
  have hcoeff : ∑ i : u, mult i ≤ K * ‖x - y‖ := by
    have hindU : LinearIndepOn ℝ normalS (u : Set s) := by
      simpa [u] using hμind
    have h := huniform u hindU mult hmult
    have hsumRep : (∑ i : u, mult i • normalS i.1) = x - y := by
      simpa [normalS, pick, mult] using hrep
    rw [← hsumRep]
    exact h
  let pickS : u → s := fun i => i.1
  let normalU : u → E := normalS ∘ pickS
  let boundU : u → ℝ := fun i => bound (pickS i).1
  have hlocal := hoffman_from_bounded_active_multipliers normalU
    boundU x y mult hK (fun i => le_of_eq (hactAll i))
    hmult hact hrep.symm hcoeff
  refine ⟨K, hK, le_trans hlocal ?_⟩
  let rS : s → ℝ := fun j => max (inner ℝ (normal j.1) x - bound j.1) 0
  let r : ι → ℝ := fun j => max (inner ℝ (normal j) x - bound j) 0
  have hnormS : ‖fun i : u => rS i.1‖ ≤ ‖rS‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro i
    exact norm_le_pi_norm rS i.1
  have hnorm : ‖rS‖ ≤ ‖r‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro i
    exact norm_le_pi_norm r i.1
  calc
    K * ‖fun i : u => max (inner ℝ (normalU i) x - boundU i) 0‖
        ≤ K * ‖fun i : u => rS i.1‖ := by rfl
    _ ≤ K * ‖rS‖ := mul_le_mul_of_nonneg_left hnormS hK
    _ ≤ K * ‖r‖ := mul_le_mul_of_nonneg_left hnorm hK

/-- General finite-system Hoffman bound from projection normal-cone
certificates. Unlike `hoffman_of_uniform_projection_certificates`, this
version does not assume a multiplier-sum estimate: finite-dimensionality and
the fixed finite family of normals provide the uniform coefficient bound. -/
theorem hoffman_from_projection_active_certificates
    {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (normal : ι → E) (bound : ι → ℝ)
    (feasible : E → Prop)
    (hprojection : ∀ x, ∃ y : E, ∃ mult : ι → ℝ, feasible y ∧
      (∀ i, 0 ≤ mult i) ∧
      (∀ i, mult i ≠ 0 → inner ℝ (normal i) y = bound i) ∧
      (∑ i, mult i • normal i = x - y)) :
    ∀ x, ∃ y : E, ∃ K : ℝ, feasible y ∧ 0 ≤ K ∧
      ‖x - y‖ ≤ K *
        ‖fun i => max (inner ℝ (normal i) x - bound i) 0‖ := by
  intro x
  obtain ⟨y, mult, hy, hmult, hactive, hrepresentation⟩ := hprojection x
  let s : Finset ι := Finset.univ.filter fun i => mult i ≠ 0
  have hpos : ∀ i ∈ s, 0 < mult i := by
    intro i hi
    exact lt_of_le_of_ne (hmult i) (Ne.symm (Finset.mem_filter.mp hi).2)
  have hzero : ∀ i ∉ s, mult i = 0 := by
    intro i hi
    by_contra hne
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
  have hactiveS : ∀ i ∈ s, inner ℝ (normal i) y = bound i := by
    intro i hi
    exact hactive i (Finset.mem_filter.mp hi).2
  obtain ⟨K, hK, hbound⟩ := hoffman_from_conic_active_certificate
    normal bound s mult x y hpos hzero hactiveS hrepresentation
  exact ⟨y, K, hy, hK, hbound⟩

/-- First-order projection inequality for a nearest point in a convex set.
This is the geometric optimality fact needed before converting a projection
residual into active constraint normals. -/
theorem projection_residual_inner_nonpos
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Set E} (hF : Convex ℝ F) (x y z : E)
    (hy : y ∈ F) (hz : z ∈ F)
    (hmin : ∀ w ∈ F, ‖x - y‖ ≤ ‖x - w‖) :
    inner ℝ (x - y) (z - y) ≤ 0 := by
  by_contra hnot
  have hpos : 0 < inner ℝ (x - y) (z - y) := lt_of_not_ge hnot
  let r := x - y
  let d := z - y
  have hdne : d ≠ 0 := by
    intro hd
    apply (ne_of_gt hpos)
    simp [d, hd]
  have hdnorm : 0 < ‖d‖ := norm_pos_iff.mpr hdne
  have hdSq : 0 < ‖d‖ ^ 2 := sq_pos_of_pos hdnorm
  have hdpos : 0 < ‖d‖ ^ 2 + inner ℝ r d := by positivity
  let t : ℝ := inner ℝ r d / (‖d‖ ^ 2 + inner ℝ r d)
  have htpos : 0 < t := div_pos hpos hdpos
  have htlt : t < 1 := (div_lt_iff₀ hdpos).2 (by linarith [hdSq])
  have htle : t ≤ 1 := le_of_lt htlt
  have hw : (1 - t) • y + t • z ∈ F :=
    hF hy hz (by linarith) (le_of_lt htpos) (by ring)
  have hdist := hmin ((1 - t) • y + t • z) hw
  have hdistSq : ‖r‖ ^ 2 ≤ ‖r - t • d‖ ^ 2 := by
    have hrewrite : x - ((1 - t) • y + t • z) = r - t • d := by
      dsimp [r, d]
      module
    have hnorm : ‖r‖ ≤ ‖r - t • d‖ := by
      simpa [r, hrewrite] using hdist
    nlinarith [norm_nonneg r, norm_nonneg (r - t • d)]
  have hidentity : ‖r - t • d‖ ^ 2 =
      ‖r‖ ^ 2 - 2 * t * inner ℝ r d + t ^ 2 * ‖d‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, real_inner_smul_right,
      Real.norm_eq_abs, abs_of_nonneg htpos.le]
    ring_nf
  have htd : t * ‖d‖ ^ 2 < inner ℝ r d := by
    dsimp [t]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hdpos]
    nlinarith [hdSq, hpos]
  rw [hidentity] at hdistSq
  have : t ^ 2 * ‖d‖ ^ 2 < 2 * t * inner ℝ r d := by
    have := mul_lt_mul_of_pos_left htd htpos
    nlinarith [sq_nonneg t]
  nlinarith [hdistSq]

/-- Every nonempty finite intersection of linear inequality halfspaces in a
finite-dimensional inner product space has a nearest feasible point, and the
residual satisfies the projection variational inequality. -/
theorem exists_polyhedral_projection_with_variational_inequality
    {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (normal : ι → E) (bound : ι → ℝ) (x : E)
    (hne : ∃ y, ∀ i, inner ℝ (normal i) y ≤ bound i) :
    ∃ y, (∀ i, inner ℝ (normal i) y ≤ bound i) ∧
      (∀ z, (∀ i, inner ℝ (normal i) z ≤ bound i) →
        inner ℝ (x - y) (z - y) ≤ 0) := by
  classical
  let F : Set E := {y | ∀ i, inner ℝ (normal i) y ≤ bound i}
  have hclosedHalf : ∀ i, IsClosed {y : E | inner ℝ (normal i) y ≤ bound i} := by
    intro i
    exact isClosed_le (continuous_const.inner continuous_id) continuous_const
  have hclosed : IsClosed F := by
    convert isClosed_iInter hclosedHalf using 1
    ext y
    simp [F]
  have hconvexHalf : ∀ i, Convex ℝ {y : E | inner ℝ (normal i) y ≤ bound i} := by
    intro i
    exact convex_halfSpace_le ((innerSL ℝ (normal i)).toLinearMap.isLinear) _
  have hconvex : Convex ℝ F := by
    convert convex_iInter hconvexHalf using 1
    ext y
    simp [F]
  have hnonempty : F.Nonempty := by
    rcases hne with ⟨y, hy⟩
    exact ⟨y, hy⟩
  obtain ⟨y, hy, hdist⟩ := exists_norm_eq_iInf_of_complete_convex
    hnonempty hclosed.isComplete hconvex x
  have hbdd : BddBelow (Set.range fun w : F => ‖x - (w : E)‖) := by
    refine ⟨0, ?_⟩
    rintro r ⟨w, rfl⟩
    exact norm_nonneg _
  have hmin : ∀ z ∈ F, ‖x - y‖ ≤ ‖x - z‖ := by
    intro z hz
    have hinf : (⨅ w : F, ‖x - (w : E)‖) ≤ ‖x - (⟨z, hz⟩ : F)‖ :=
      ciInf_le hbdd ⟨z, hz⟩
    calc
      ‖x - y‖ = ⨅ w : F, ‖x - (w : E)‖ := hdist
      _ ≤ ‖x - (⟨z, hz⟩ : F)‖ := hinf
      _ = ‖x - z‖ := by rfl
  refine ⟨y, hy, ?_⟩
  intro z hz
  exact projection_residual_inner_nonpos hconvex x y z hy hz hmin

/-- A projection variational inequality onto finitely many halfspaces yields
a nonnegative multiplier representation supported on the constraints active
at the projection point. The proof separates the residual from the closed cone
generated by the active normals; a small step in the separating direction
would otherwise remain feasible and contradict the variational inequality. -/
theorem projection_variational_inequality_has_active_multipliers
    {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (normal : ι → E) (bound : ι → ℝ) (x y : E)
    (hy : ∀ i, inner ℝ (normal i) y ≤ bound i)
    (hvi : ∀ z, (∀ i, inner ℝ (normal i) z ≤ bound i) →
      inner ℝ (x - y) (z - y) ≤ 0) :
    ∃ mult : ι → ℝ, (∀ i, 0 ≤ mult i) ∧
      (∀ i, mult i ≠ 0 → inner ℝ (normal i) y = bound i) ∧
      (∑ i, mult i • normal i = x - y) := by
  classical
  let active : ι → Prop := fun i => inner ℝ (normal i) y = bound i
  let activeNormal : ι → E := fun i => if active i then normal i else 0
  let Cset : Set E := {v | ∃ c : ι → ℝ,
    (∀ i, 0 ≤ c i) ∧ v = ∑ i, c i • activeNormal i}
  have hclosed : IsClosed Cset := by
    simpa [Cset, activeNormal] using isClosed_finite_conic_hull activeNormal
  let P : Submodule ℝ≥0 E :=
    { carrier := Cset
      zero_mem' := by
        refine ⟨fun _ => 0, fun _ => le_rfl, ?_⟩
        simp
      add_mem' := by
        rintro a b ⟨ca, hca, rfl⟩ ⟨cb, hcb, rfl⟩
        refine ⟨fun i => ca i + cb i,
          fun i => add_nonneg (hca i) (hcb i), ?_⟩
        simp [Finset.sum_add_distrib, add_smul]
      smul_mem' := by
        intro c v hv
        rcases hv with ⟨a, ha, rfl⟩
        refine ⟨fun i => (c : ℝ) * a i,
          fun i => mul_nonneg c.property (ha i), ?_⟩
        rw [NNReal.smul_def]
        simp [Finset.smul_sum, smul_smul, mul_comm] }
  let C : ProperCone ℝ E := ClosedSubmodule.mk P (by simpa [P] using hclosed)
  let r : E := x - y
  by_cases hr : r ∈ C
  · have hr' : r ∈ Cset := by
      change r ∈ P at hr
      change r ∈ Cset at hr
      exact hr
    rcases hr' with ⟨c, hc, heq⟩
    let mult : ι → ℝ := fun i => if active i then c i else 0
    refine ⟨mult, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : active i <;> simp [mult, hi, hc]
    · intro i hne
      by_contra hnot
      have hi : active i := by
        by_contra hi
        have hmi : mult i = 0 := by simp [mult, hi]
        exact hne hmi
      exact hnot hi
    · have hsum : (∑ i, mult i • normal i) =
          ∑ i, c i • activeNormal i := by
        apply Finset.sum_congr rfl
        intro i hi
        by_cases hia : active i
        · simp [mult, activeNormal, hia]
        · simp [mult, activeNormal, hia]
      rw [hsum]
      exact heq.symm
  · obtain ⟨q, hqC, hqr⟩ := ProperCone.hyperplane_separation' C hr
    have hqActive : ∀ i, active i → 0 ≤ inner ℝ (normal i) q := by
      intro i hi
      have hgen : activeNormal i ∈ Cset := by
        refine ⟨fun j => if j = i then 1 else 0, ?_, ?_⟩
        · intro j
          change 0 ≤ (if j = i then (1 : ℝ) else 0)
          split_ifs <;> norm_num
        · rw [Finset.sum_eq_single i]
          · simp [activeNormal, hi]
          · intro j hj hji
            simp [hji]
          · simp
      have hgen' : activeNormal i ∈ C := by
        change activeNormal i ∈ P
        change activeNormal i ∈ Cset
        exact hgen
      have hq := hqC (activeNormal i) hgen'
      simpa [activeNormal, hi] using hq
    have hfeas : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        ∀ i, inner ℝ (normal i) (y - t • q) ≤ bound i := by
      have hfinite : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          ∀ i ∈ (Finset.univ : Finset ι), inner ℝ (normal i) (y - t • q) ≤ bound i :=
        (Filter.eventually_all_finset (Finset.univ : Finset ι)).2 (by
          intro i hi
          by_cases hia : active i
          · filter_upwards [self_mem_nhdsWithin] with t ht
            have htpos : 0 < t := ht
            have hinner := hqActive i hia
            have heq : inner ℝ (normal i) (y - t • q) =
                bound i - t * inner ℝ (normal i) q := by
              rw [inner_sub_right, real_inner_smul_right, hia]
            rw [heq]
            nlinarith
          · have hstrict : inner ℝ (normal i) y < bound i := by
              have hle := hy i
              have hne : inner ℝ (normal i) y ≠ bound i := by
                intro heq
                exact hia heq
              rcases eq_or_lt_of_le hle with heq | hlt
              · exact False.elim (hne heq)
              · exact hlt
            let g : ℝ → ℝ := fun t => inner ℝ (normal i) (y - t • q)
            have hgcont : Continuous g := by
              dsimp [g]
              fun_prop
            have hopen : IsOpen {t : ℝ | g t < bound i} :=
              isOpen_lt hgcont continuous_const
            have hmem : {t : ℝ | g t < bound i} ∈ 𝓝 (0 : ℝ) :=
              hopen.mem_nhds (by simpa [g])
            have hevent : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t < bound i :=
              Filter.Eventually.filter_mono nhdsWithin_le_nhds hmem
            filter_upwards [hevent] with t ht
            exact le_of_lt ht)
      simpa using hfinite
    have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact ht
    obtain ⟨t, htz, htpos⟩ := (hfeas.and hpos).exists
    have hvi' := hvi (y - t • q) htz
    have hcontradiction : 0 < inner ℝ r ((y - t • q) - y) := by
      rw [show (y - t • q) - y = -t • q by module, inner_smul_right]
      rw [show inner ℝ r q = inner ℝ (x - y) q by rfl]
      nlinarith [hqr]
    exact False.elim ((not_lt_of_ge hvi') hcontradiction)

/-- General Hoffman estimate for a consistent finite system of linear
inequalities. The constant depends only on the fixed normal family and is
uniform in the right-hand side used by the residual expression. -/
theorem hoffman_finite_halfspace_system
    {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (normal : ι → E) (bound : ι → ℝ)
    (hne : ∃ y, ∀ i, inner ℝ (normal i) y ≤ bound i) :
    ∀ x, ∃ y : E, (∀ i, inner ℝ (normal i) y ≤ bound i) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ‖x - y‖ ≤ K *
        ‖fun i => max (inner ℝ (normal i) x - bound i) 0‖ := by
  let feasible : E → Prop := fun y => ∀ i, inner ℝ (normal i) y ≤ bound i
  have hproj : ∀ x, ∃ y : E, ∃ mult : ι → ℝ, feasible y ∧
      (∀ i, 0 ≤ mult i) ∧
      (∀ i, mult i ≠ 0 → inner ℝ (normal i) y = bound i) ∧
      (∑ i, mult i • normal i = x - y) := by
    intro x
    obtain ⟨y, hy, hvi⟩ := exists_polyhedral_projection_with_variational_inequality
      normal bound x hne
    obtain ⟨mult, hmult, hactive, hrep⟩ :=
      projection_variational_inequality_has_active_multipliers
        normal bound x y hy hvi
    exact ⟨y, mult, hy, hmult, hactive, hrep⟩
  intro x
  obtain ⟨y, mult, hy, hmult, hactive, hrep⟩ := hproj x
  let s : Finset ι := Finset.univ.filter fun i => mult i ≠ 0
  have hpos : ∀ i ∈ s, 0 < mult i := by
    intro i hi
    exact lt_of_le_of_ne (hmult i) (Ne.symm (Finset.mem_filter.mp hi).2)
  have hzero : ∀ i ∉ s, mult i = 0 := by
    intro i hi
    by_contra hne'
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩)
  have hactiveS : ∀ i ∈ s, inner ℝ (normal i) y = bound i := by
    intro i hi
    exact hactive i (Finset.mem_filter.mp hi).2
  obtain ⟨K, hK, hbound⟩ := hoffman_from_conic_active_certificate
    normal bound s mult x y hpos hzero hactiveS hrep
  exact ⟨y, hy, K, hK, hbound⟩

/-- The coefficient estimate can be chosen once for all injective selections
of a fixed finite normal family. This is the uniformity needed when the
right-hand side, and hence the active set of a projection, changes. -/
theorem uniform_selection_bound_with_fixed_constant
    {ι : Type uι} {E : Type uE} [Finite ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (normal : ι → E) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {κ : Type uι} [Fintype κ] (pick : κ → ι),
      LinearIndependent ℝ (normal ∘ pick) → (mult : κ → ℝ) →
      (∀ i, 0 ≤ mult i) →
      ∑ i, mult i ≤ K * ‖∑ i, mult i • normal (pick i)‖ := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨K, hK, hbound⟩ := exists_uniform_coefficient_sum_bound normal
  refine ⟨K, hK, ?_⟩
  intro κ _ pick hLI mult hmult
  have hpick : Function.Injective pick := by
    intro a b hab
    apply hLI.injective
    exact congrArg normal hab
  let rows : Finset ι := Finset.univ.image pick
  have hrows : (rows : Set ι) = Set.range pick := by
    ext i
    simp [rows]
  let e : κ ≃ rows :=
    (Equiv.ofInjective pick hpick).trans
      (Equiv.subtypeEquiv (Equiv.refl ι) (by
        intro i
        simp [rows]))
  have hindRows : LinearIndepOn ℝ normal (rows : Set ι) := by
    rw [hrows]
    simpa only [Set.image_univ] using
      (LinearIndepOn.image_of_comp pick normal
        (linearIndepOn_univ_iff.mpr hLI))
  let coeff : rows → ℝ := fun i => mult (e.symm i)
  have hcoeff : ∀ i, 0 ≤ coeff i := fun i => hmult (e.symm i)
  have hsum : (∑ i : rows, coeff i) = ∑ i : κ, mult i := by
    calc
      (∑ i : rows, coeff i) = ∑ i : κ, coeff (e i) := (e.sum_comp _).symm
      _ = ∑ i, mult i := by simp [coeff]
  have he : ∀ i, (e i : ι) = pick i := by
    intro i
    simp [e]
  have hvecsum : (∑ i : rows, coeff i • normal i.1) =
      ∑ i : κ, mult i • normal (pick i) := by
    symm
    calc
      (∑ i, mult i • normal (pick i)) =
          ∑ i, mult i • normal (e i).1 := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [he]
      _ = ∑ i : κ, coeff (e i) • normal (e i).1 := by simp [coeff]
      _ = ∑ i : rows, coeff i • normal i.1 :=
        e.sum_comp (fun i : rows => coeff i • normal i.1)
  have h := hbound rows hindRows coeff hcoeff
  rw [hsum, hvecsum] at h
  exact h

/-- Uniform active-certificate Hoffman estimate. The supplied `K` is shared
by every linearly independent subfamily of the fixed normal collection; the
conic support reduction above then makes the estimate independent of which
constraints happen to be active at the projection point. -/
theorem hoffman_from_uniform_active_coefficient_bound
    {ι : Type uι} {E : Type uE} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (normal : ι → E) (bound : ι → ℝ) (s : Finset ι)
    (coeff : ι → ℝ) (x y : E) {K : ℝ} (hK : 0 ≤ K)
    (hcoeffpos : ∀ i ∈ s, 0 < coeff i)
    (hcoeffzero : ∀ i ∉ s, coeff i = 0)
    (hactive : ∀ i ∈ s, inner ℝ (normal i) y = bound i)
    (hrepresentation : ∑ i, coeff i • normal i = x - y)
    (huniform : ∀ {κ : Type uι} [Fintype κ] (pick : κ → ι),
      LinearIndependent ℝ (normal ∘ pick) → (mult : κ → ℝ) →
      (∀ j, 0 ≤ mult j) →
      ∑ j, mult j ≤ K * ‖∑ j, mult j • normal (pick j)‖) :
    ‖x - y‖ ≤ K *
      ‖fun i => max (inner ℝ (normal i) x - bound i) 0‖ := by
  let normalS : s → E := fun i => normal i.1
  let coeffS : s → ℝ := fun i => coeff i.1
  have hcoeffS : ∀ i : s, 0 ≤ coeffS i := by
    intro i
    exact le_of_lt (hcoeffpos i.1 i.2)
  obtain ⟨μS, hμS, hμtarget, hμind⟩ :=
    exists_conic_representation_with_independent_support normalS coeffS hcoeffS
  let u : Finset s := Finset.univ.filter fun i => μS i ≠ 0
  let pick : u → ι := fun i => i.1.1
  let mult : u → ℝ := fun i => μS i.1
  have hLI : LinearIndependent ℝ (normal ∘ pick) := by
    change LinearIndependent ℝ (fun i : u => normalS i.1)
    exact hμind
  have hmult : ∀ i, 0 ≤ mult i := fun i => hμS i.1
  have hactive' : ∀ i, mult i ≠ 0 →
      inner ℝ (normal (pick i)) y = bound (pick i) := by
    intro i _
    exact hactive (pick i) i.1.2
  have hactiveAll : ∀ i : u,
      inner ℝ (normal (pick i)) y = bound (pick i) := by
    intro i
    exact hactive (pick i) i.1.2
  have hsum : ∑ i : u, mult i • normal (pick i) = x - y := by
    calc
      (∑ i : u, mult i • normal (pick i)) =
          ∑ i : s, μS i • normalS i := by
            calc
              (∑ i : u, mult i • normal (pick i)) =
                  ∑ i : u, μS i.1 • normalS i.1 := by rfl
              _ = ∑ i ∈ u, μS i • normalS i :=
                Finset.sum_coe_sort u (fun i : s => μS i • normalS i)
              _ = ∑ i : s, μS i • normalS i := by
                apply Finset.sum_subset (Finset.subset_univ u)
                intro i hi hnot
                have hz : μS i = 0 := by
                  by_contra hne
                  exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
                simp [hz]
      _ = ∑ i : s, coeffS i • normalS i := hμtarget
      _ = ∑ i, coeff i • normal i := by
            calc
              (∑ i : s, coeffS i • normalS i) =
                  ∑ i ∈ s, coeff i • normal i :=
                Finset.sum_coe_sort s (fun i : ι => coeff i • normal i)
              _ = ∑ i, coeff i • normal i := by
                apply Finset.sum_subset (Finset.subset_univ s)
                intro i hi hnot
                simp [hcoeffzero i hnot]
      _ = x - y := hrepresentation
  have hcoef : ∑ i : u, mult i ≤ K * ‖x - y‖ := by
    have h := @huniform u (inferInstance) pick hLI mult hmult
    rwa [hsum] at h
  have hlocal := hoffman_from_bounded_active_multipliers (normal ∘ pick)
    (bound ∘ pick) x y mult hK (fun i => le_of_eq (hactiveAll i))
    hmult hactive' hsum.symm hcoef
  have hnorm :
      ‖fun i : u => max (inner ℝ (normal (pick i)) x - bound (pick i)) 0‖ ≤
        ‖fun i : ι => max (inner ℝ (normal i) x - bound i) 0‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro i
    exact norm_le_pi_norm
      (fun i : ι => max (inner ℝ (normal i) x - bound i) 0) (pick i)
  exact le_trans hlocal (mul_le_mul_of_nonneg_left hnorm hK)

/-- Uniform Hoffman error bound for every consistent right-hand side of a
fixed finite halfspace system. -/
theorem hoffman_finite_halfspace_system_uniform
    {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (normal : ι → E) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (bound : ι → ℝ),
      (∃ y, ∀ i, inner ℝ (normal i) y ≤ bound i) →
      ∀ x, ∃ y : E, (∀ i, inner ℝ (normal i) y ≤ bound i) ∧
        ‖x - y‖ ≤ K *
          ‖fun i => max (inner ℝ (normal i) x - bound i) 0‖ := by
  classical
  obtain ⟨K, hK, huniform⟩ := uniform_selection_bound_with_fixed_constant normal
  refine ⟨K, hK, ?_⟩
  intro bound hne x
  obtain ⟨y, hy, hvi⟩ := exists_polyhedral_projection_with_variational_inequality
    normal bound x hne
  obtain ⟨mult, hmult, hactive, hrep⟩ :=
    projection_variational_inequality_has_active_multipliers
      normal bound x y hy hvi
  let s : Finset ι := Finset.univ.filter fun i => mult i ≠ 0
  have hpos : ∀ i ∈ s, 0 < mult i := by
    intro i hi
    exact lt_of_le_of_ne (hmult i) (Ne.symm (Finset.mem_filter.mp hi).2)
  have hzero : ∀ i ∉ s, mult i = 0 := by
    intro i hi
    by_contra hne'
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩)
  have hactiveS : ∀ i ∈ s, inner ℝ (normal i) y = bound i := by
    intro i hi
    exact hactive i (Finset.mem_filter.mp hi).2
  have hlocal := hoffman_from_uniform_active_coefficient_bound
    normal bound s mult x y hK hpos hzero hactiveS hrep huniform
  exact ⟨y, hy, hlocal⟩

/-- Value-function stability for a finite halfspace system with a linearly
moving right-hand side. This composes the general Hoffman theorem with the
feasible-set transport argument, so no right-inverse or row-rank assumption
is needed. -/
theorem value_lipschitz_of_finite_halfspace_system
    {ι S D : Type*} [Fintype ι]
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [FiniteDimensional ℝ D]
    (normal : ι → D) (rhs : S →L[ℝ] (ι → ℝ))
    (F : S → Set D) (ν : S → ℝ) (φ : D → ℝ) {L : ℝ}
    (hL : 0 ≤ L)
    (hφ : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖)
    (hF : ∀ s d, d ∈ F s ↔ ∀ i, inner ℝ (normal i) d ≤ rhs s i)
    (hmin : ∀ s, ∃ d, d ∈ F s ∧ ν s = φ d ∧ ∀ x ∈ F s, φ d ≤ φ x)
    (s t : S) :
    ∃ K : ℝ, 0 ≤ K ∧
      |ν s - ν t| ≤ L * (‖rhs‖ * K) * ‖s - t‖ := by
  obtain ⟨K, hK, hKbound⟩ :=
    hoffman_finite_halfspace_system_uniform (ι := ι) (E := D) normal
  refine ⟨K, hK, ?_⟩
  have herr : ∀ s' t', ∀ d ∈ F s', ∃ e ∈ F t',
      ‖e - d‖ ≤ (‖rhs‖ * K) * ‖t' - s'‖ := by
    intro s' t' d hd
    have hsource : ∀ i, inner ℝ (normal i) d ≤ rhs s' i :=
      (hF s' d).1 hd
    have hcons : ∃ z : D, ∀ i, inner ℝ (normal i) z ≤ rhs t' i := by
      obtain ⟨z, hz, _⟩ := hmin t'
      exact ⟨z, (hF t' z).1 hz⟩
    obtain ⟨e, hefeas, hedist⟩ := hKbound (rhs t') hcons d
    have heF : e ∈ F t' := (hF t' e).2 hefeas
    have hres : ‖fun i => max (inner ℝ (normal i) d - rhs t' i) 0‖ ≤
        ‖rhs‖ * ‖t' - s'‖ := by
      have hcoord : ∀ i, ‖max (inner ℝ (normal i) d - rhs t' i) 0‖ ≤
          ‖rhs (t' - s') i‖ := by
        intro i
        rw [Real.norm_eq_abs]
        have hbound : inner ℝ (normal i) d - rhs t' i ≤
            rhs s' i - rhs t' i := by linarith [hsource i]
        have hcase : |max (inner ℝ (normal i) d - rhs t' i) 0| ≤
            |rhs s' i - rhs t' i| := by
          by_cases hp : 0 < inner ℝ (normal i) d - rhs t' i
          · rw [max_eq_left (le_of_lt hp), abs_of_pos hp]
            exact le_trans hbound (le_abs_self _)
          · rw [max_eq_right (le_of_not_gt hp)]
            simp
        have hmap : rhs (t' - s') i = rhs t' i - rhs s' i := by
          exact congrFun (rhs.map_sub t' s') i
        calc
          ‖max (inner ℝ (normal i) d - rhs t' i) 0‖ =
              |max (inner ℝ (normal i) d - rhs t' i) 0| := Real.norm_eq_abs _
          _ ≤ |rhs s' i - rhs t' i| := hcase
          _ = |rhs t' i - rhs s' i| := abs_sub_comm _ _
          _ = ‖rhs (t' - s') i‖ := by rw [hmap, Real.norm_eq_abs]
      calc
        ‖fun i => max (inner ℝ (normal i) d - rhs t' i) 0‖ ≤
            ‖rhs (t' - s')‖ := by
          apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
          intro i
          exact le_trans (hcoord i)
            ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).1 le_rfl i)
        _ ≤ ‖rhs‖ * ‖t' - s'‖ := rhs.le_opNorm _
    refine ⟨e, heF, ?_⟩
    calc
      ‖e - d‖ ≤ K * ‖fun i => max (inner ℝ (normal i) d - rhs t' i) 0‖ :=
        by simpa [norm_sub_rev] using hedist
      _ ≤ K * (‖rhs‖ * ‖t' - s'‖) :=
        mul_le_mul_of_nonneg_left hres hK
      _ = (‖rhs‖ * K) * ‖t' - s'‖ := by ring
  obtain ⟨d, hdF, hdν, hdmin⟩ := hmin s
  obtain ⟨e, heF, hed⟩ := herr s t d hdF
  obtain ⟨d', hd'F, hd'ν, hd'min⟩ := hmin t
  obtain ⟨e', he'F, he'd'⟩ := herr t s d' hd'F
  have hforward : ν t - ν s ≤ L * (‖rhs‖ * K) * ‖s - t‖ := by
    rw [hdν, hd'ν]
    have hcomp := hd'min e heF
    have hobj' : φ e - φ d ≤ L * ‖e - d‖ :=
      le_trans (le_abs_self _) (hφ e d)
    have hdist : ‖e - d‖ ≤ (‖rhs‖ * K) * ‖s - t‖ := by
      simpa [norm_sub_rev] using hed
    calc
      φ d' - φ d ≤ φ e - φ d := sub_le_sub_right hcomp _
      _ ≤ L * ‖e - d‖ := hobj'
      _ ≤ L * ((‖rhs‖ * K) * ‖s - t‖) :=
        mul_le_mul_of_nonneg_left hdist hL
      _ = L * (‖rhs‖ * K) * ‖s - t‖ := by ring
  have hbackward : ν s - ν t ≤ L * (‖rhs‖ * K) * ‖s - t‖ := by
    rw [hdν, hd'ν]
    have hcomp := hdmin e' he'F
    have hobj' : φ e' - φ d' ≤ L * ‖e' - d'‖ :=
      le_trans (le_abs_self _) (hφ e' d')
    have hdist : ‖e' - d'‖ ≤ (‖rhs‖ * K) * ‖s - t‖ := by
      simpa [norm_sub_rev] using he'd'
    calc
      φ d - φ d' ≤ φ e' - φ d' := sub_le_sub_right hcomp _
      _ ≤ L * ‖e' - d'‖ := hobj'
      _ ≤ L * ((‖rhs‖ * K) * ‖s - t‖) :=
        mul_le_mul_of_nonneg_left hdist hL
      _ = L * (‖rhs‖ * K) * ‖s - t‖ := by ring
  rw [abs_le]
  constructor <;> nlinarith


/-- A polyhedral system may contain dependent rows: it is enough for the
projection certificate to use a linearly independent subset of active rows.
The residual over that subset is bounded by the full system's residual, so
the resulting error bound is stated directly for all original constraints. -/
theorem hoffman_from_sparse_active_normal_certificate
    {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (normal : ι → E) (bound : ι → ℝ) (pick : κ → ι)
    (hlinearIndependent : LinearIndependent ℝ (normal ∘ pick))
    (x y : E) (mult : κ → ℝ)
    (hy : ∀ i, inner ℝ (normal i) y ≤ bound i)
    (hmult : ∀ j, 0 ≤ mult j)
    (hactive : ∀ j, mult j ≠ 0 →
      inner ℝ (normal (pick j)) y = bound (pick j))
    (hrepresentation : ∑ j, mult j • normal (pick j) = x - y) :
    ∃ C : ℝ, 0 ≤ C ∧ ‖x - y‖ ≤ ((Fintype.card κ : ℝ) * C) *
      ‖fun i => max (inner ℝ (normal i) x - bound i) 0‖ := by
  obtain ⟨C, hC, hbound⟩ := hoffman_from_linearly_independent_active_normals
    (normal ∘ pick) (by simpa using hlinearIndependent)
    (bound ∘ pick) x y mult (fun j => hy (pick j)) hmult hactive
    hrepresentation
  refine ⟨C, hC, le_trans hbound ?_⟩
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) hC)
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro j
  have hcomponent := norm_le_pi_norm
    (fun i => max (inner ℝ (normal i) x - bound i) 0) (pick j)
  simpa using hcomponent

/-- Uniform Hoffman estimate from sparse active certificates. This version
keeps the constant independent of the chosen active support: `K` must bound
the multiplier sum for every independent sparse representation. Both inputs
are discharged in this file: the matrix-dependent uniform multiplier bound
is `uniform_selection_bound_with_fixed_constant`, and the projection
certificate is `projection_variational_inequality_has_active_multipliers`,
so the general result is `hoffman_finite_halfspace_system_uniform`. -/
theorem hoffman_from_uniform_sparse_active_certificate
    {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (normal : ι → E) (bound : ι → ℝ) (pick : κ → ι)
    (x y : E) (mult : κ → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hy : ∀ i, inner ℝ (normal i) y ≤ bound i)
    (hmult : ∀ j, 0 ≤ mult j)
    (hactive : ∀ j, mult j ≠ 0 →
      inner ℝ (normal (pick j)) y = bound (pick j))
    (hrepresentation : ∑ j, mult j • normal (pick j) = x - y)
    (hcoeff : ∑ j, mult j ≤ K * ‖x - y‖) :
    ‖x - y‖ ≤ K *
      ‖fun i => max (inner ℝ (normal i) x - bound i) 0‖ := by
  have hlocal := hoffman_from_bounded_active_multipliers
    (normal ∘ pick) (bound ∘ pick) x y mult hK
    (fun j => hy (pick j)) hmult hactive hrepresentation.symm hcoeff
  have hnorm :
      ‖fun j : κ => max (inner ℝ (normal (pick j)) x - bound (pick j)) 0‖ ≤
        ‖fun i : ι => max (inner ℝ (normal i) x - bound i) 0‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro j
    exact norm_le_pi_norm
      (fun i : ι => max (inner ℝ (normal i) x - bound i) 0) (pick j)
  exact le_trans hlocal (mul_le_mul_of_nonneg_left hnorm hK)

/-- Global polyhedral error bound from uniformly bounded projection
certificates. The certificate hypothesis is precisely the normal-cone/KKT
step for the Euclidean projection onto a consistent finite inequality
system; all constants are uniform over the right-hand side and active set.
Both the certificate and the uniform bound are proved here, so the general
result `hoffman_finite_halfspace_system_uniform` is available without any
certificate hypothesis. -/
theorem hoffman_of_uniform_projection_certificates
    {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (normal : ι → E) (bound : ι → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (feasible : E → Prop)
    (hfeasible : ∀ y, feasible y ↔ ∀ i, inner ℝ (normal i) y ≤ bound i)
    (hprojection : ∀ x, ∃ y : E, ∃ mult : ι → ℝ, feasible y ∧
      (∀ i, 0 ≤ mult i) ∧
      (∀ i, mult i ≠ 0 → inner ℝ (normal i) y = bound i) ∧
      (∑ i, mult i • normal i = x - y) ∧
      (∑ i, mult i ≤ K * ‖x - y‖)) :
    ∀ x, ∃ y, feasible y ∧
      ‖x - y‖ ≤ K *
        ‖fun i => max (inner ℝ (normal i) x - bound i) 0‖ := by
  intro x
  obtain ⟨y, mult, hy, hmult, hactive, hrepresentation, hcoeff⟩ :=
    hprojection x
  refine ⟨y, hy, ?_⟩
  exact hoffman_from_bounded_active_multipliers normal bound x y mult hK
    (fun i => (hfeasible y).1 hy i) hmult hactive hrepresentation.symm hcoeff

/-- Hoffman bound for a finite box. In the sup norm, clipping each coordinate
to its interval gives a feasible point with error at most the largest
positive endpoint violation. -/
theorem finite_box_hoffman
    {ι : Type*} [Fintype ι] (l u x : ι → ℝ)
    (hlu : ∀ i, l i ≤ u i) :
    ∃ y : ι → ℝ, (∀ i, l i ≤ y i ∧ y i ≤ u i) ∧
      ‖y - x‖ ≤
        ‖fun i => max (max (l i - x i) 0) (max (x i - u i) 0)‖ := by
  have hcoord (i : ι) :
      ∃ yi : ℝ, l i ≤ yi ∧ yi ≤ u i ∧
        |yi - x i| ≤ max (max (l i - x i) 0) (max (x i - u i) 0) :=
    scalar_interval_hoffman (hlu i)
  choose y hy using hcoord
  refine ⟨y, (fun i => ⟨(hy i).1, (hy i).2.1⟩), ?_⟩
  let r : ι → ℝ := fun i => max (max (l i - x i) 0) (max (x i - u i) 0)
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg r)).2
  intro i
  have hcoord' : ‖y i - x i‖ ≤ ‖r i‖ := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have hr : 0 ≤ r i := by
      dsimp [r]
      positivity
    rw [abs_of_nonneg hr]
    exact (hy i).2.2
  exact le_trans hcoord'
    ((pi_norm_le_iff_of_nonneg (norm_nonneg r)).1 le_rfl i)

/-- Transport a feasible point between finite boxes. The right-hand side
measures how much the old point violates the new box, coordinatewise in the
sup norm; clipping gives a point in the new box at no greater distance. -/
theorem finite_box_feasible_transport
    {ι S : Type*} [Fintype ι]
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    (lo hi : S → ι → ℝ) (F : S → Set (ι → ℝ))
    {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ s x, x ∈ F s ↔ ∀ i, lo s i ≤ x i ∧ x i ≤ hi s i)
    (hinterval : ∀ s i, lo s i ≤ hi s i)
    (hperturb : ∀ s t x, x ∈ F s →
      ∀ i, max (max (lo t i - x i) 0) (max (x i - hi t i) 0) ≤
        K * ‖t - s‖)
    (s t : S) (x : ι → ℝ) (hx : x ∈ F s) :
    ∃ y ∈ F t, ‖y - x‖ ≤ K * ‖t - s‖ := by
  let r : ι → ℝ := fun i =>
    max (max (lo t i - x i) 0) (max (x i - hi t i) 0)
  obtain ⟨y, hy, hyDist⟩ := finite_box_hoffman
    (lo t) (hi t) x (hinterval t)
  have hr : ‖r‖ ≤ K * ‖t - s‖ := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hK (norm_nonneg _))).2
    intro i
    have hiBound := hperturb s t x hx i
    have hnonneg : 0 ≤ r i := by dsimp [r]; positivity
    simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg, r] using hiBound
  refine ⟨y, (hF t y).2 hy, ?_⟩
  simpa [r] using le_trans hyDist hr

/-- A genuine finite-row Hoffman estimate when the row map has a bounded
right inverse. Correcting the positive residual with that inverse produces
a feasible point; the operator norm supplies the error-bound constant.

This is the full-row-rank case of Hoffman stability. The paper's stacked
matrix need not have full row rank, so this theorem is a proved special case,
not a replacement for the general Hoffman theorem. -/
theorem hoffman_inequality_of_right_inverse
    {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] (ι → ℝ)) (R : (ι → ℝ) →L[ℝ] E)
    (hRightInv : A.comp R = ContinuousLinearMap.id ℝ (ι → ℝ))
    (b : ι → ℝ) (x : E) :
    ∃ y : E, (∀ i, A y i ≤ b i) ∧
      ‖y - x‖ ≤ ‖R‖ * ‖fun i => max (A x i - b i) 0‖ := by
  let r : ι → ℝ := fun i => max (A x i - b i) 0
  let y : E := x - R r
  refine ⟨y, ?_, ?_⟩
  · intro i
    have hAr : A (R r) = r := by
      have hfun : A (R r) = (ContinuousLinearMap.id ℝ (ι → ℝ)) r := by
        exact congrArg (fun T : (ι → ℝ) →L[ℝ] (ι → ℝ) => T r) hRightInv
      simpa using hfun
    have hAy : A y = A x - r := by
      simp [y, hAr]
    have hr : A x i - r i ≤ b i := by
      dsimp [r]
      by_cases hi : A x i - b i ≤ 0
      · simp [max_eq_right hi]
        linarith
      · have hpos : 0 < A x i - b i := lt_of_not_ge hi
        rw [max_eq_left (le_of_lt hpos)]
        linarith
    simpa [hAy] using hr
  · have hnorm : ‖y - x‖ = ‖R r‖ := by
      simp [y]
    rw [hnorm]
    have hop := R.le_opNorm r
    simpa [r] using hop

theorem value_lipschitz_of_feasible_error_bound
    {S D : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    (F : S → Set D) (ν : S → ℝ) (φ : D → ℝ)
    {L c : ℝ} (hL : 0 ≤ L) (_hc : 0 ≤ c)
    (hφ : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖)
    (hmin : ∀ s, ∃ d, d ∈ F s ∧ ν s = φ d ∧ ∀ x ∈ F s, φ d ≤ φ x)
    (herr : ∀ s t, ∀ d ∈ F s, ∃ e ∈ F t, ‖e - d‖ ≤ c * ‖t - s‖)
    (s t : S) :
    |ν s - ν t| ≤ L * c * ‖s - t‖ := by
  obtain ⟨d, hdF, hdν, hdmin⟩ := hmin s
  obtain ⟨e, heF, hed⟩ := herr s t d hdF
  obtain ⟨d', hd'F, hd'ν, hd'min⟩ := hmin t
  obtain ⟨e', he'F, he'd'⟩ := herr t s d' hd'F
  have hforward : ν t - ν s ≤ L * c * ‖s - t‖ := by
    rw [hdν, hd'ν]
    have hcomp := hd'min e heF
    have hobj := hφ e d
    have hdist : ‖e - d‖ ≤ c * ‖s - t‖ := by
      simpa [norm_sub_rev] using hed
    have hobj' : φ e - φ d ≤ L * ‖e - d‖ := le_trans (le_abs_self _) hobj
    calc
      φ d' - φ d ≤ φ e - φ d := sub_le_sub_right hcomp _
      _ ≤ L * ‖e - d‖ := hobj'
      _ ≤ L * (c * ‖s - t‖) := mul_le_mul_of_nonneg_left hdist hL
      _ = L * c * ‖s - t‖ := by ring
  have hbackward : ν s - ν t ≤ L * c * ‖s - t‖ := by
    rw [hdν, hd'ν]
    have hcomp := hdmin e' he'F
    have hobj := hφ e' d'
    have hdist : ‖e' - d'‖ ≤ c * ‖s - t‖ := by
      simpa [norm_sub_rev] using he'd'
    have hobj' : φ e' - φ d' ≤ L * ‖e' - d'‖ := le_trans (le_abs_self _) hobj
    have hrev : ‖t - s‖ = ‖s - t‖ := norm_sub_rev _ _
    calc
      φ d - φ d' ≤ φ e' - φ d' := sub_le_sub_right hcomp _
      _ ≤ L * ‖e' - d'‖ := hobj'
      _ ≤ L * (c * ‖s - t‖) := mul_le_mul_of_nonneg_left hdist hL
      _ = L * c * ‖s - t‖ := by ring
  rw [abs_le]
  constructor
  · nlinarith [hforward]
  · exact hbackward

/-- A value function minimized over a parameter-dependent finite box is
Lipschitz whenever its objective is Lipschitz and the endpoint violations
are controlled uniformly. -/
theorem finite_box_value_lipschitz
    {ι S : Type*} [Fintype ι]
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    (lo hi : S → ι → ℝ) (F : S → Set (ι → ℝ))
    (ν : S → ℝ) (φ : (ι → ℝ) → ℝ) {L K : ℝ}
    (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hφ : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖)
    (hF : ∀ s x, x ∈ F s ↔ ∀ i, lo s i ≤ x i ∧ x i ≤ hi s i)
    (hinterval : ∀ s i, lo s i ≤ hi s i)
    (hperturb : ∀ s t x, x ∈ F s →
      ∀ i, max (max (lo t i - x i) 0) (max (x i - hi t i) 0) ≤
        K * ‖t - s‖)
    (hmin : ∀ s, ∃ x, x ∈ F s ∧ ν s = φ x ∧ ∀ y ∈ F s, φ x ≤ φ y)
    (s t : S) :
    |ν s - ν t| ≤ L * K * ‖s - t‖ := by
  apply value_lipschitz_of_feasible_error_bound F ν φ hL hK hφ hmin ?_ s t
  intro s' t' x hx
  obtain ⟨y, hy, hdist⟩ := finite_box_feasible_transport
    lo hi F hK hF hinterval hperturb s' t' x hx
  exact ⟨y, hy, by simpa [norm_sub_rev] using hdist⟩

/-- The endpoint-violation hypothesis in `finite_box_value_lipschitz` follows
from linearly parameterized box endpoints, with a constant given by the
larger endpoint operator norm. -/
theorem finite_box_linear_endpoint_violation
    {ι S : Type*} [Fintype ι]
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    (lo hi : S →L[ℝ] (ι → ℝ))
    (s t : S) (x : ι → ℝ)
    (hfeas : ∀ i, lo s i ≤ x i ∧ x i ≤ hi s i) (i : ι) :
    max (max (lo t i - x i) 0) (max (x i - hi t i) 0) ≤
      max ‖lo‖ ‖hi‖ * ‖t - s‖ := by
  have hloMap : lo t i - lo s i = lo (t - s) i := by
    have h := congrFun (lo.map_sub t s) i
    exact h.symm
  have hhiMap : hi s i - hi t i = -hi (t - s) i := by
    have h := congrFun (hi.map_sub t s) i
    have h' : hi t i - hi s i = hi (t - s) i := by
      exact h.symm
    calc
      hi s i - hi t i = -(hi t i - hi s i) := by ring
      _ = -hi (t - s) i := by rw [h']
  have hloAbs : |lo (t - s) i| ≤ ‖lo‖ * ‖t - s‖ := by
    calc
      |lo (t - s) i| = ‖lo (t - s) i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖lo (t - s)‖ :=
        (pi_norm_le_iff_of_nonneg (norm_nonneg (lo (t - s)))).1 le_rfl i
      _ ≤ ‖lo‖ * ‖t - s‖ := lo.le_opNorm _
  have hhiAbs : |hi (t - s) i| ≤ ‖hi‖ * ‖t - s‖ := by
    calc
      |hi (t - s) i| = ‖hi (t - s) i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖hi (t - s)‖ :=
        (pi_norm_le_iff_of_nonneg (norm_nonneg (hi (t - s)))).1 le_rfl i
      _ ≤ ‖hi‖ * ‖t - s‖ := hi.le_opNorm _
  have hK : 0 ≤ max ‖lo‖ ‖hi‖ * ‖t - s‖ := by positivity
  have hlower : lo t i - x i ≤ max ‖lo‖ ‖hi‖ * ‖t - s‖ := by
    have h := hfeas i |>.1
    calc
      lo t i - x i ≤ lo t i - lo s i := by linarith
      _ = lo (t - s) i := hloMap
      _ ≤ |lo (t - s) i| := le_abs_self _
      _ ≤ ‖lo‖ * ‖t - s‖ := hloAbs
      _ ≤ max ‖lo‖ ‖hi‖ * ‖t - s‖ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have hupper : x i - hi t i ≤ max ‖lo‖ ‖hi‖ * ‖t - s‖ := by
    have h := hfeas i |>.2
    calc
      x i - hi t i ≤ hi s i - hi t i := by linarith
      _ = -hi (t - s) i := hhiMap
      _ ≤ |hi (t - s) i| := neg_le_abs _
      _ ≤ ‖hi‖ * ‖t - s‖ := hhiAbs
      _ ≤ max ‖lo‖ ‖hi‖ * ‖t - s‖ :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  have hlowPos : max (lo t i - x i) 0 ≤ max ‖lo‖ ‖hi‖ * ‖t - s‖ :=
    max_le hlower hK
  have huppPos : max (x i - hi t i) 0 ≤ max ‖lo‖ ‖hi‖ * ‖t - s‖ :=
    max_le hupper hK
  exact max_le hlowPos huppPos

/-- Fully composed box-value stability theorem for linearly moving lower and
upper endpoints. -/
theorem finite_box_value_lipschitz_linear_endpoints
    {ι S : Type*} [Fintype ι]
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    (lo hi : S →L[ℝ] (ι → ℝ)) (F : S → Set (ι → ℝ))
    (ν : S → ℝ) (φ : (ι → ℝ) → ℝ) {L : ℝ}
    (hL : 0 ≤ L)
    (hφ : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖)
    (hF : ∀ s x, x ∈ F s ↔ ∀ i, lo s i ≤ x i ∧ x i ≤ hi s i)
    (hinterval : ∀ s i, lo s i ≤ hi s i)
    (hmin : ∀ s, ∃ x, x ∈ F s ∧ ν s = φ x ∧ ∀ y ∈ F s, φ x ≤ φ y)
    (s t : S) :
    |ν s - ν t| ≤ L * max ‖lo‖ ‖hi‖ * ‖s - t‖ := by
  have hK : 0 ≤ max ‖lo‖ ‖hi‖ := le_max_of_le_left (norm_nonneg _)
  apply finite_box_value_lipschitz lo hi F ν φ hL hK hφ hF hinterval ?_ hmin s t
  intro s' t' x hx i
  exact finite_box_linear_endpoint_violation lo hi s' t' x ((hF s' x).1 hx) i


/-- Value-function stability obtained by composing the proved right-inverse
Hoffman estimate with the feasible-set comparison argument. `hres` records
the residual perturbation bound for the changing right-hand side; in a
finite-dimensional `ℓ∞` norm it follows directly from a Lipschitz bound on
that right-hand side. -/
theorem value_lipschitz_of_right_inverse_hoffman
    {ι S D : Type*} [Fintype ι]
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    (A : D →L[ℝ] (ι → ℝ)) (R : (ι → ℝ) →L[ℝ] D)
    (hRightInv : A.comp R = ContinuousLinearMap.id ℝ (ι → ℝ))
    (F : S → Set D) (rhs : S → ι → ℝ)
    (ν : S → ℝ) (φ : D → ℝ) {L K : ℝ}
    (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hφ : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖)
    (hF : ∀ s d, d ∈ F s ↔ ∀ i, A d i ≤ rhs s i)
    (hres : ∀ s t d, d ∈ F s →
      ‖fun i => max (A d i - rhs t i) 0‖ ≤ K * ‖t - s‖)
    (hmin : ∀ s, ∃ d, d ∈ F s ∧ ν s = φ d ∧ ∀ x ∈ F s, φ d ≤ φ x)
    (s t : S) :
    |ν s - ν t| ≤ L * (‖R‖ * K) * ‖s - t‖ := by
  apply value_lipschitz_of_feasible_error_bound F ν φ hL
    (mul_nonneg (norm_nonneg _) hK) hφ hmin ?_ s t
  intro s' t' d hd
  have hsource : ∀ i, A d i ≤ rhs s' i := (hF s' d).1 hd
  obtain ⟨e, hefeas, hedist⟩ :=
    hoffman_inequality_of_right_inverse A R hRightInv (rhs t') (d)
  have heF : e ∈ F t' := (hF t' e).2 hefeas
  have hres' : ‖fun i => max (A d i - rhs t' i) 0‖ ≤
      K * ‖t' - s'‖ := hres s' t' d hd
  refine ⟨e, heF, ?_⟩
  have hdist' : ‖e - d‖ ≤ ‖R‖ *
      ‖fun i => max (A d i - rhs t' i) 0‖ := by
    simpa [norm_sub_rev] using hedist
  calc
    ‖e - d‖ ≤ ‖R‖ * ‖fun i => max (A d i - rhs t' i) 0‖ := hdist'
    _ ≤ ‖R‖ * (K * ‖t' - s'‖) :=
      mul_le_mul_of_nonneg_left hres' (norm_nonneg R)
    _ = (‖R‖ * K) * ‖t' - s'‖ := by ring

/-- A linear perturbation of the right-hand side automatically satisfies the
positive-residual estimate required above. Feasibility at `s` cancels the
constraint value `A d`; only the change in the right-hand side remains. -/
theorem affine_rhs_positive_residual_bound
    {ι S D : Type*} [Fintype ι]
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    (A : D →L[ℝ] (ι → ℝ)) (rhs : S →L[ℝ] (ι → ℝ))
    (s t : S) (d : D) (hfeas : ∀ i, A d i ≤ rhs s i) :
    ‖fun i => max (A d i - rhs t i) 0‖ ≤ ‖rhs‖ * ‖t - s‖ := by
  have hcoord (i : ι) :
      ‖max (A d i - rhs t i) 0‖ ≤ ‖rhs (t - s) i‖ := by
    rw [Real.norm_eq_abs]
    have hres : |max (A d i - rhs t i) 0| ≤ |rhs s i - rhs t i| := by
      by_cases hpos : 0 < A d i - rhs t i
      · have hle : A d i - rhs t i ≤ rhs s i - rhs t i := by
          linarith [hfeas i]
        have hdiff : 0 ≤ rhs s i - rhs t i := le_trans (le_of_lt hpos) hle
        rw [max_eq_left (le_of_lt hpos), abs_of_pos hpos,
          abs_of_nonneg hdiff]
        exact hle
      · have hnonpos : A d i - rhs t i ≤ 0 := le_of_not_gt hpos
        rw [max_eq_right hnonpos]
        simp
    have hmap : rhs (t - s) i = rhs t i - rhs s i := by
      simp [ContinuousLinearMap.map_sub]
    rw [hmap, Real.norm_eq_abs, abs_sub_comm]
    exact hres
  have hpi : ‖fun i => max (A d i - rhs t i) 0‖ ≤ ‖rhs (t - s)‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro i
    calc
      ‖max (A d i - rhs t i) 0‖ ≤ ‖rhs (t - s) i‖ := hcoord i
      _ ≤ ‖rhs (t - s)‖ :=
        (pi_norm_le_iff_of_nonneg (norm_nonneg (rhs (t - s)))).1 le_rfl i
  calc
    ‖fun i => max (A d i - rhs t i) 0‖ ≤ ‖rhs (t - s)‖ := hpi
    _ ≤ ‖rhs‖ * ‖t - s‖ := rhs.le_opNorm _

/-- Fully discharged value-function Lipschitz estimate for a right-invertible
constraint map and a linear right-hand-side perturbation. -/
theorem value_lipschitz_of_right_inverse_linear_rhs
    {ι S D : Type*} [Fintype ι]
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    (A : D →L[ℝ] (ι → ℝ)) (R : (ι → ℝ) →L[ℝ] D)
    (hRightInv : A.comp R = ContinuousLinearMap.id ℝ (ι → ℝ))
    (F : S → Set D) (rhs : S →L[ℝ] (ι → ℝ))
    (ν : S → ℝ) (φ : D → ℝ) {L : ℝ}
    (hL : 0 ≤ L)
    (hφ : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖)
    (hF : ∀ s d, d ∈ F s ↔ ∀ i, A d i ≤ rhs s i)
    (hmin : ∀ s, ∃ d, d ∈ F s ∧ ν s = φ d ∧ ∀ x ∈ F s, φ d ≤ φ x)
    (s t : S) :
    |ν s - ν t| ≤ L * (‖R‖ * ‖rhs‖) * ‖s - t‖ := by
  apply value_lipschitz_of_right_inverse_hoffman A R hRightInv F rhs ν φ
    hL (norm_nonneg rhs) hφ hF ?_ hmin s t
  intro s' t' d hd
  exact affine_rhs_positive_residual_bound A rhs s' t' d ((hF s' d).1 hd)

end LVO.ValueStability
