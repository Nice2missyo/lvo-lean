import MathProject.PaperModel

/-! Direct C11-to-model-error wrappers, with the sharp Taylor constants. -/
namespace LVO.PaperC11

open LVO.PaperModel LVO.TaylorError

theorem violation_error_from_segment_regularity
    {D ε γ : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [Fintype ε] [Fintype γ]
    (h : D → Vec ε) (g : D → Vec γ) (x d : D) {Lh Lg M : ℝ}
    (hLh : 0 ≤ Lh) (hLg : 0 ≤ Lg)
    (hhd : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ h (x + t • d))
    (hgd : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ g (x + t • d))
    (hhLip : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ h (x + t • d) - fderiv ℝ h x‖ ≤ Lh * ‖t • d‖)
    (hgLip : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ g (x + t • d) - fderiv ℝ g x‖ ≤ Lg * ‖t • d‖)
    (hh : ‖h (x + d)‖ ≤ M) (hhlin : ‖h x + fderiv ℝ h x d‖ ≤ M)
    (hg : ‖g (x + d)‖ ≤ M) (hglin : ‖g x + fderiv ℝ g x d‖ ≤ M) :
    ‖h (x + d) - (h x + fderiv ℝ h x d)‖ ≤ Lh / 2 * ‖d‖ ^ 2 ∧
    ‖g (x + d) - (g x + fderiv ℝ g x d)‖ ≤ Lg / 2 * ‖d‖ ^ 2 ∧
    |violation (h (x + d)) (g (x + d)) -
      violation (h x + fderiv ℝ h x d) (g x + fderiv ℝ g x d)| ≤
      M * (Lh + Lg) / 2 * ‖d‖ ^ 2 := by
  have hhr := norm_remainder_le_half_of_segment_lipschitz_fderiv hLh x d hhd hhLip
  have hgr := norm_remainder_le_half_of_segment_lipschitz_fderiv hLg x d hgd hgLip
  rw [sub_sub] at hhr hgr
  exact ⟨hhr, hgr, vector_violation_model_error _ _ _ _ hh hhlin hg hglin hhr hgr⟩

theorem tracking_error_from_segment_regularity
    {D R : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup R] [InnerProductSpace ℝ R]
    (r : D → R) (W : R →L[ℝ] R) (x d : D) {L M τ : ℝ}
    (hL : 0 ≤ L) (hτ : 0 ≤ τ)
    (hdiff : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ r (x + t • d))
    (hLip : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ r (x + t • d) - fderiv ℝ r x‖ ≤ L * ‖t • d‖)
    (hr : ‖r (x + d)‖ ≤ M) (hrlin : ‖r x + fderiv ℝ r x d‖ ≤ M) :
    |1 / 2 * inner ℝ (r (x + d)) (W (r (x + d))) -
      (1 / 2 * inner ℝ (r x + fderiv ℝ r x d) (W (r x + fderiv ℝ r x d)) +
        τ / 2 * ‖d‖ ^ 2)| ≤ (‖W‖ * M * L / 2 + τ / 2) * ‖d‖ ^ 2 := by
  have hrem := norm_remainder_le_half_of_segment_lipschitz_fderiv hL x d hdiff hLip
  rw [sub_sub] at hrem
  exact tracking_model_error W _ _ d hτ hr hrlin hrem

/-- Actual/predicted reduction and the ratio bound on the paper's step box. -/
theorem restoration_ratio_on_box
    {ι : Type*} [Fintype ι] (d : Vec ι) {Δ C α : ℝ}
    (hΔ : 0 < Δ) (hC : 0 ≤ C) (hα : 0 < α) (hbox : ∀ i, |d i| ≤ Δ)
    (actual model base : ℝ) (herr : |actual - model| ≤ C * ‖d‖ ^ 2)
    (hpred : α * Δ ≤ base - model) :
    |(base - actual) - (base - model)| ≤ (Fintype.card ι : ℝ) * C * Δ ^ 2 ∧
    1 - ((Fintype.card ι : ℝ) * C) / α * Δ ≤ (base - actual) / (base - model) := by
  have he : |(base - actual) - (base - model)| ≤ (Fintype.card ι : ℝ) * C * Δ ^ 2 := by
    have hnorm := norm_sq_le_card_mul_radius_sq d hΔ.le hbox
    have hmul := mul_le_mul_of_nonneg_left hnorm hC
    have habs : |(base - actual) - (base - model)| = |actual - model| := by
      rw [show (base - actual) - (base - model) = -(actual - model) by ring, abs_neg]
    rw [habs]
    nlinarith
  exact ⟨he, restoration_ratio hΔ (by positivity) hα hpred he⟩

end LVO.PaperC11
