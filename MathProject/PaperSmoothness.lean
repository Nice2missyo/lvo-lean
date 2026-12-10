import MathProject.PaperGeometry

/-! Smoothness of the squared positive-part violation, including zero crossings. -/
namespace LVO.PaperSmoothness

open Filter Topology LVO.PaperModel

noncomputable def positiveSquare (t : ℝ) : ℝ := 1 / 2 * (max t 0) ^ 2

/-- The squared positive part is differentiable even at zero. -/
theorem positiveSquare_hasDerivAt (x : ℝ) :
    HasDerivAt positiveSquare (max x 0) x := by
  by_cases hx : x = 0
  · subst x
    have hb : positiveSquare =O[𝓝 (0 : ℝ)] (fun t => t ^ 2) := by
      apply Asymptotics.IsBigO.of_bound 1
      apply Eventually.of_forall
      intro t
      have hs : (max t 0) ^ 2 ≤ t ^ 2 := by
        by_cases ht : 0 ≤ t
        · rw [max_eq_left ht]
        · rw [max_eq_right (le_of_not_ge ht)]
          simpa using sq_nonneg t
      simp only [positiveSquare, Real.norm_eq_abs, one_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2 * (max t 0) ^ 2),
        abs_of_nonneg (sq_nonneg t)]
      nlinarith [sq_nonneg (max t 0)]
    apply HasDerivAt.of_isLittleO
    have ho := hb.trans_isLittleO
      (Asymptotics.isLittleO_pow_id (𝕜 := ℝ) (by norm_num : 1 < 2))
    change (fun t => 1 / 2 * (max t 0) ^ 2) =o[𝓝 (0 : ℝ)] (fun t => t) at ho
    simpa [positiveSquare, smul_eq_mul] using ho
  · by_cases hp : 0 < x
    · have hd : HasDerivAt (fun t : ℝ => 1 / 2 * t ^ 2) x x := by
        convert ((hasDerivAt_id x).pow 2).const_mul (1 / 2 : ℝ) using 1 <;>
          simp only [id_eq, Pi.pow_apply] <;> ring
      rw [max_eq_left hp.le]
      apply hd.congr_of_eventuallyEq
      filter_upwards [eventually_gt_nhds hp] with t ht
      simp [positiveSquare, max_eq_left ht.le]
    · have hn : x < 0 := lt_of_le_of_ne (le_of_not_gt hp) hx
      rw [max_eq_right hn.le]
      apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [eventually_lt_nhds hn] with t ht
      simp [positiveSquare, max_eq_right ht.le]

theorem positiveSquare_hasStrictFDerivAt (x : ℝ) :
    HasStrictFDerivAt positiveSquare
      (ContinuousLinearMap.toSpanSingleton ℝ (max x 0)) x := by
  apply hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
    (Eventually.of_forall fun y => (positiveSquare_hasDerivAt y).hasFDerivAt)
  have heq : (fun y : ℝ => ContinuousLinearMap.toSpanSingleton ℝ (max y 0)) =
      (fun y => max y 0 • ContinuousLinearMap.id ℝ ℝ) := by
    funext y
    ext z
    simp [smul_eq_mul, mul_comm]
  rw [heq]
  exact ((continuous_id.max continuous_const).smul continuous_const).continuousAt

/-- Explicit derivative of the paper's violation function, with arbitrary
numbers of equality and inequality residuals. -/
theorem violation_hasStrictFDerivAt
    {D ε γ : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [Fintype ε] [Fintype γ]
    {h : D → Vec ε} {g : D → Vec γ} {Dh : D →L[ℝ] Vec ε}
    {Dg : D →L[ℝ] Vec γ} {x : D}
    (hh : HasStrictFDerivAt h Dh x) (hg : HasStrictFDerivAt g Dg x) :
    HasStrictFDerivAt (fun z => violation (h z) (g z))
      ((∑ i, (h x i) • ((EuclideanSpace.proj i).comp Dh)) +
       ∑ i, (max (g x i) 0) • ((EuclideanSpace.proj i).comp Dg)) x := by
  have heq : (fun z => violation (h z) (g z)) =
      (fun z => ∑ i, 1 / 2 * (h z i) ^ 2) +
      (fun z => ∑ i, positiveSquare (g z i)) := by
    funext z
    simp [violation, EuclideanSpace.real_norm_sq_eq, positiveSquare, Finset.mul_sum]
  rw [heq]
  apply HasStrictFDerivAt.add
  · have hc : ∀ i : ε, HasStrictFDerivAt (fun z => 1 / 2 * (h z i) ^ 2)
        ((h x i) • ((EuclideanSpace.proj i).comp Dh)) x := by
      intro i
      have hp := (EuclideanSpace.proj i).hasStrictFDerivAt.comp x hh
      convert (hp.mul hp).const_smul (1 / 2 : ℝ) using 1
      · funext z
        simp [pow_two]
      · ext z
        simp
        ring
    convert HasStrictFDerivAt.sum (u := Finset.univ) (fun i _ => hc i) using 1
    ext z
    simp
  · have hc : ∀ i : γ, HasStrictFDerivAt (fun z => positiveSquare (g z i))
        ((max (g x i) 0) • ((EuclideanSpace.proj i).comp Dg)) x := by
      intro i
      have hp : HasStrictFDerivAt (fun z => g z i)
          ((EuclideanSpace.proj i).comp Dg) x :=
        (EuclideanSpace.proj i).hasStrictFDerivAt.comp x hg
      convert (positiveSquare_hasStrictFDerivAt (g x i)).comp x hp using 1
      ext z
      simp [smul_eq_mul, mul_comm]
    convert HasStrictFDerivAt.sum (u := Finset.univ) (fun i _ => hc i) using 1
    ext z
    simp

end LVO.PaperSmoothness
