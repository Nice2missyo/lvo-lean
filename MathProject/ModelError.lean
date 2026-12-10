import Mathlib

set_option linter.style.header false

/-! Quantitative model-error estimates used by Proposition 1.

The first-order Taylor remainder bounds are the analytic inputs.  The results
below derive the squared-residual violation bound and the trust-region
acceptance conclusion from those bounds, rather than assuming the final
model-error inequality.
-/

namespace LVO.ModelError

open Filter Topology

theorem half_norm_sq_difference
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) {M R : ℝ} (hM : ‖x‖ ≤ M) (hMy : ‖y‖ ≤ M)
    (_hM0 : 0 ≤ M) (hR0 : 0 ≤ R)
    (hR : ‖x - y‖ ≤ R) :
    |(1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * ‖y‖ ^ 2| ≤ M * R := by
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg _
  have hy0 : 0 ≤ ‖y‖ := norm_nonneg _
  have hdiff : |‖x‖ - ‖y‖| ≤ R := by
    calc
      |‖x‖ - ‖y‖| ≤ ‖x - y‖ := abs_norm_sub_norm_le x y
      _ ≤ R := hR
  have hsum : ‖x‖ + ‖y‖ ≤ 2 * M := by linarith
  rw [show (1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * ‖y‖ ^ 2 =
    (1 / 2 : ℝ) * ((‖x‖ - ‖y‖) * (‖x‖ + ‖y‖)) by ring]
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ))]
  have hprod : |‖x‖ - ‖y‖| * (‖x‖ + ‖y‖) ≤ R * (2 * M) :=
    mul_le_mul hdiff hsum (by positivity) (by linarith)
  have hsum0 : 0 ≤ ‖x‖ + ‖y‖ := by positivity
  rw [abs_mul, abs_of_nonneg hsum0]
  nlinarith [abs_nonneg (‖x‖ - ‖y‖)]

theorem positivePart_lipschitz (x y : ℝ) :
    |max x 0 - max y 0| ≤ |x - y| := by
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 ≤ y
    · simp [max_eq_left hx, max_eq_left hy]
    · rw [max_eq_left hx, max_eq_right (le_of_not_ge hy)]
      have hy' : y ≤ 0 := le_of_not_ge hy
      simp only [sub_zero]
      rw [abs_of_nonneg hx, abs_of_nonneg (by linarith : 0 ≤ x - y)]
      linarith
  · by_cases hy : 0 ≤ y
    · rw [max_eq_right (le_of_not_ge hx), max_eq_left hy]
      have hx' : x ≤ 0 := le_of_not_ge hx
      rw [show |0 - y| = y by rw [abs_of_nonpos (by linarith : 0 - y ≤ 0)]; ring,
        abs_of_nonpos (by linarith : x - y ≤ 0)]
      linarith
    · simp [max_eq_right (le_of_not_ge hx), max_eq_right (le_of_not_ge hy)]

theorem half_sq_positivePart_error
    {x y M R : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M)
    (hR : |x - y| ≤ R) :
    |(1 / 2 : ℝ) * (max x 0) ^ 2 -
      (1 / 2 : ℝ) * (max y 0) ^ 2| ≤ M * R := by
  have hpx : 0 ≤ max x 0 := le_max_right _ _
  have hpy : 0 ≤ max y 0 := le_max_right _ _
  have hpxM : max x 0 ≤ M := by
    rw [max_le_iff]
    exact ⟨le_trans (le_abs_self _) hx, by linarith [abs_nonneg y, hy]⟩
  have hpyM : max y 0 ≤ M := by
    rw [max_le_iff]
    exact ⟨le_trans (le_abs_self _) hy, by linarith [abs_nonneg y, hy]⟩
  have hR0 : 0 ≤ R := le_trans (abs_nonneg _) hR
  have hpxy : |max x 0 - max y 0| ≤ R := by
    exact (positivePart_lipschitz x y).trans hR
  have hsum : max x 0 + max y 0 ≤ 2 * M := by linarith
  rw [show (1 / 2 : ℝ) * (max x 0) ^ 2 -
      (1 / 2 : ℝ) * (max y 0) ^ 2 =
    (1 / 2 : ℝ) * ((max x 0 - max y 0) * (max x 0 + max y 0)) by ring]
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ))]
  have hM0 : 0 ≤ M := le_trans (abs_nonneg x) hx
  have hprod : |max x 0 - max y 0| * (max x 0 + max y 0) ≤ R * (2 * M) :=
    mul_le_mul hpxy hsum (by positivity) (by linarith)
  have hsum0 : 0 ≤ max x 0 + max y 0 := by positivity
  rw [abs_mul, abs_of_nonneg hsum0]
  nlinarith [abs_nonneg (max x 0 - max y 0)]

theorem linearized_residual_error
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r rlin : E) {L M t : ℝ}
    (hr : ‖r‖ ≤ M) (hrlin : ‖rlin‖ ≤ M)
    (hrem : ‖r - rlin‖ ≤ L * t ^ 2) :
    |(1 / 2 : ℝ) * ‖r‖ ^ 2 - (1 / 2 : ℝ) * ‖rlin‖ ^ 2| ≤
      M * L * t ^ 2 := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) hr
  have hR0 : 0 ≤ L * t ^ 2 := le_trans (norm_nonneg _) hrem
  have h := half_norm_sq_difference r rlin hr hrlin hM0 hR0 hrem
  nlinarith

theorem scalar_violation_model_error
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c chat : E) (g ghat M Rc Rg : ℝ)
    (hc : ‖c‖ ≤ M) (hchat : ‖chat‖ ≤ M)
    (hce : ‖c - chat‖ ≤ Rc)
    (hg : |g| ≤ M) (hghat : |ghat| ≤ M)
    (hge : |g - ghat| ≤ Rg) :
    |((1 / 2 : ℝ) * ‖c‖ ^ 2 + (1 / 2 : ℝ) * (max g 0) ^ 2) -
      ((1 / 2 : ℝ) * ‖chat‖ ^ 2 + (1 / 2 : ℝ) * (max ghat 0) ^ 2)| ≤
      M * Rc + M * Rg := by
  have hM : 0 ≤ M := le_trans (norm_nonneg _) hc
  have hRc : 0 ≤ Rc := le_trans (norm_nonneg _) hce
  have hcErr := half_norm_sq_difference c chat hc hchat hM hRc hce
  have hgErr := half_sq_positivePart_error hg hghat hge
  calc
    |((1 / 2 : ℝ) * ‖c‖ ^ 2 + (1 / 2 : ℝ) * (max g 0) ^ 2) -
        ((1 / 2 : ℝ) * ‖chat‖ ^ 2 + (1 / 2 : ℝ) * (max ghat 0) ^ 2)|
        ≤ |(1 / 2 : ℝ) * ‖c‖ ^ 2 - (1 / 2 : ℝ) * ‖chat‖ ^ 2| +
          |(1 / 2 : ℝ) * (max g 0) ^ 2 - (1 / 2 : ℝ) * (max ghat 0) ^ 2| := by
          rw [show ((1 / 2 : ℝ) * ‖c‖ ^ 2 + (1 / 2 : ℝ) * (max g 0) ^ 2) -
            ((1 / 2 : ℝ) * ‖chat‖ ^ 2 + (1 / 2 : ℝ) * (max ghat 0) ^ 2) =
            ((1 / 2 : ℝ) * ‖c‖ ^ 2 - (1 / 2 : ℝ) * ‖chat‖ ^ 2) +
            ((1 / 2 : ℝ) * (max g 0) ^ 2 - (1 / 2 : ℝ) * (max ghat 0) ^ 2) by ring]
          exact abs_add_le _ _
    _ ≤ M * Rc + M * Rg := add_le_add hcErr hgErr

theorem squared_violation_from_taylor_remainders
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c chat : E) (g ghat M Lc Lg t : ℝ)
    (hc : ‖c‖ ≤ M) (hchat : ‖chat‖ ≤ M)
    (hce : ‖c - chat‖ ≤ Lc / 2 * t ^ 2)
    (hg : |g| ≤ M) (hghat : |ghat| ≤ M)
    (hge : |g - ghat| ≤ Lg / 2 * t ^ 2) :
    |((1 / 2 : ℝ) * ‖c‖ ^ 2 + (1 / 2 : ℝ) * (max g 0) ^ 2) -
      ((1 / 2 : ℝ) * ‖chat‖ ^ 2 + (1 / 2 : ℝ) * (max ghat 0) ^ 2)| ≤
      M * (Lc + Lg) / 2 * t ^ 2 := by
  have h := scalar_violation_model_error c chat g ghat M
    (Lc / 2 * t ^ 2) (Lg / 2 * t ^ 2) hc hchat hce hg hghat hge
  nlinarith

/-- The actual and model reductions share the same base violation, so their
difference is exactly the error in the trial-point violation value.  This is
the cancellation used in Proposition 1 of the paper. -/
theorem actual_prediction_gap_from_trial_error
    {base actualTrial modelTrial ared pred Δ C n : ℝ}
    (herr : |actualTrial - modelTrial| ≤ C * n * Δ ^ 2)
    (hared : ared = base - actualTrial) (hpred : pred = base - modelTrial) :
    |ared - pred| ≤ n * C * Δ ^ 2 := by
  rw [hared, hpred]
  rw [show (base - actualTrial) - (base - modelTrial) = modelTrial - actualTrial by ring]
  rw [abs_sub_comm]
  nlinarith [herr]

/-- Error bound on trial values implies the actual-to-predicted reduction
bound when both reductions use the same baseline. -/
theorem actual_prediction_gap_from_violation_model
    {Θ0 Θactual Θmodel Δ C n : ℝ}
    (herr : |Θactual - Θmodel| ≤ C * n * Δ ^ 2) :
    |(Θ0 - Θactual) - (Θ0 - Θmodel)| ≤ n * C * Δ ^ 2 := by
  rw [show (Θ0 - Θactual) - (Θ0 - Θmodel) = Θmodel - Θactual by ring,
    abs_sub_comm]
  nlinarith [herr]

theorem trust_region_actual_prediction_error
    {pred ared Δ C n : ℝ} (hΔ : 0 < Δ)
    (herr : |ared - pred| ≤ n * C * Δ ^ 2) :
    |ared - pred| / Δ ≤ n * C * Δ := by
  rw [div_le_iff₀ hΔ]
  nlinarith

theorem restoration_acceptance
    {pred ared Δ C n α η : ℝ}
    (hΔ : 0 < Δ) (hα : 0 < α) (hη1 : η ≤ 1)
    (hpred : α * Δ ≤ pred)
    (herr : |ared - pred| ≤ n * C * Δ ^ 2)
    (hsmall : Δ ≤ (1 - η) * α / (n * C))
    (hden : 0 < n * C) : η * pred ≤ ared := by
  have hp : 0 < pred := lt_of_lt_of_le (mul_pos hα hΔ) hpred
  have hlow : pred - n * C * Δ ^ 2 ≤ ared := by
    linarith [neg_le_of_abs_le herr]
  have h1 : n * C * Δ ≤ (1 - η) * α := by
    have := (le_div_iff₀ hden).mp hsmall
    nlinarith
  have hq : n * C * Δ ^ 2 ≤ (1 - η) * pred := by
    calc
      n * C * Δ ^ 2 = (n * C * Δ) * Δ := by ring
      _ ≤ ((1 - η) * α) * Δ := mul_le_mul_of_nonneg_right h1 (le_of_lt hΔ)
      _ ≤ (1 - η) * pred := by nlinarith
  linarith

end LVO.ModelError
