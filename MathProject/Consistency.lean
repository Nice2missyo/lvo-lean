import MathProject.Basic

set_option linter.style.header false

/-! Scalar forms of the trust-region estimates used in Proposition 1 and Theorem 2. -/

namespace LVO

theorem acceptance_ratio_bound
    {pred ared Δ n C α η : ℝ}
    (hΔ : 0 < Δ) (_hn : 0 ≤ n) (_hC : 0 ≤ C) (hα : 0 < α) (_hη : 0 < η)
    (hη1 : η ≤ 1)
    (hpred : α * Δ ≤ pred)
    (herr : |ared - pred| ≤ n * C * Δ ^ 2)
    (hsmall : Δ ≤ (1 - η) * α / (n * C))
    (hden : 0 < n * C) :
    η * pred ≤ ared := by
  have hp : 0 < pred := lt_of_lt_of_le (mul_pos hα hΔ) hpred
  have hlow : pred - n * C * Δ ^ 2 ≤ ared := by
    linarith [neg_le_of_abs_le herr]
  have h1' := (le_div_iff₀ hden).mp hsmall
  have h1 : n * C * Δ ≤ (1 - η) * α := by nlinarith [h1']
  have hquad : n * C * Δ ^ 2 ≤ (1 - η) * pred := by
    calc
      n * C * Δ ^ 2 = (n * C * Δ) * Δ := by ring
      _ ≤ ((1 - η) * α) * Δ := mul_le_mul_of_nonneg_right h1 (le_of_lt hΔ)
      _ ≤ (1 - η) * pred := by
        have hηnon : 0 ≤ 1 - η := by linarith
        nlinarith
  linarith

theorem geometric_rejection_radius
    {γ Δmax : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hmax : 0 ≤ Δmax)
    (N : ℕ) (_hN : 0 < N) :
    γ ^ (N - 1) * Δmax ≤ Δmax := by
  have hpow : γ ^ (N - 1) ≤ 1 := by
    exact pow_le_one₀ (le_of_lt hγ0) (le_of_lt hγ1)
  simpa using (mul_le_mul_of_nonneg_right hpow hmax)

end LVO
