import Mathlib

set_option linter.style.header false

/-! Derive the quadratic first-order Taylor remainder from a Lipschitz
derivative, as used in the paper's local `C^{1,1}` model-error lemma. -/

namespace LVO.TaylorError

theorem norm_remainder_le_of_lipschitz_fderiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {L : ℝ} (hL : 0 ≤ L)
    (hdiff : ∀ z, DifferentiableAt ℝ f z)
    (hLip : ∀ x y, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * ‖x - y‖)
    (x y : E) :
    ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ L * ‖y - x‖ ^ 2 := by
  let R := ‖y - x‖
  have hx : x ∈ Metric.closedBall x R := by
    simp [R]
  have hy : y ∈ Metric.closedBall x R := by
    rw [Metric.mem_closedBall, dist_eq_norm]
  have hbound : ∀ z ∈ Metric.closedBall x R,
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ L * R := by
    intro z hz
    have hdist : ‖z - x‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    calc
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ L * ‖z - x‖ := hLip z x
      _ ≤ L * R := mul_le_mul_of_nonneg_left hdist hL
  have h := (convex_closedBall x R).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hdiff z) hbound (x := x) (y := y) hx hy
  simpa [R, pow_two] using le_trans h (le_of_eq (by ring))

/-- Sharp Taylor remainder on the actual trial segment. Only differentiability
on this segment and the derivative bound relative to its base are needed. -/
theorem norm_remainder_le_half_of_segment_lipschitz_fderiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {L : ℝ} (_hL : 0 ≤ L) (x d : E)
    (hdiff : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ f (x + t • d))
    (hLip : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ f (x + t • d) - fderiv ℝ f x‖ ≤ L * ‖t • d‖) :
    ‖f (x + d) - f x - fderiv ℝ f x d‖ ≤ L / 2 * ‖d‖ ^ 2 := by
  let R : ℝ → F := fun t => f (x + t • d) - f x - t • fderiv ℝ f x d
  let R' : ℝ → F := fun t => (fderiv ℝ f (x + t • d) - fderiv ℝ f x) d
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt R (R' t) t := by
    intro t ht
    have hp : HasDerivAt (fun u : ℝ => x + u • d) d t := by
      convert (hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const d) using 1
      · funext u
        simp
      · simp
    have hf := (hdiff t ht).hasFDerivAt.comp_hasDerivAt t hp
    have hR := (hf.sub_const (f x)).sub
      ((hasDerivAt_id t).smul_const (fderiv ℝ f x d))
    convert hR using 1
    · funext u
      simp [R]
    · simp [R']
  have hcont : ContinuousOn R (Set.Icc (0 : ℝ) 1) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hB : ∀ t : ℝ, HasDerivAt (fun u => L / 2 * ‖d‖ ^ 2 * u ^ 2)
      (L * ‖d‖ ^ 2 * t) t := by
    intro t
    convert ((hasDerivAt_id t).pow 2).const_mul (L / 2 * ‖d‖ ^ 2) using 1 <;>
      simp; ring
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖R' t‖ ≤ L * ‖d‖ ^ 2 * t := by
    intro t ht
    calc
      ‖R' t‖ ≤ ‖fderiv ℝ f (x + t • d) - fderiv ℝ f x‖ * ‖d‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ (L * ‖t • d‖) * ‖d‖ :=
        mul_le_mul_of_nonneg_right (hLip t ⟨ht.1, ht.2.le⟩) (norm_nonneg _)
      _ = L * ‖d‖ ^ 2 * t := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        ring
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary hcont
    (fun t ht => (hderiv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (show ‖R 0‖ ≤ L / 2 * ‖d‖ ^ 2 * (0 : ℝ) ^ 2 by simp [R]) hB hbound
    (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by constructor <;> norm_num)
  simpa [R] using h

end LVO.TaylorError
