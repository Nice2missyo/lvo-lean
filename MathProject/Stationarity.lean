import MathProject.Basic

set_option linter.style.header false

/-! Clarke-style stationarity facts for the infeasible one-dimensional example. -/

namespace LVO

def normalAt (S : Set ℝ) (x : ℝ) : Set ℝ :=
  {z | ∀ y ∈ S, z * (y - x) ≤ 0}

def stationaryAt (φ : ℝ → ℝ) (S : Set ℝ) (x : ℝ) : Prop :=
  deriv φ x ∈ -normalAt S x

theorem normalAt_zero_X : normalAt X 0 = ({0} : Set ℝ) := by
  ext z
  constructor
  · intro hz
    have hp := hz 1 (by norm_num [X])
    have hn := hz (-1) (by norm_num [X])
    simp only [sub_zero, mul_one, mul_neg, mul_one] at hp hn
    apply le_antisymm <;> linarith
  · intro hz y hy
    rcases hz with rfl
    simp

theorem deriv_v_zero : deriv v 0 = 0 := by
  have hc : HasDerivAt c 0 0 := derivatives_at_zero.2
  have hv := (hasDerivAt_const (x := (0 : ℝ)) (1 / 2 : ℝ)).mul
    ((hc.mul hc))
  have hv' : HasDerivAt v 0 0 := by
    convert hv using 1
    · ext x
      simp [v]
      ring
    · norm_num [c]
  exact hv'.deriv

theorem stationaryAt_zero : stationaryAt v X 0 := by
  rw [stationaryAt, deriv_v_zero, normalAt_zero_X]
  simp

theorem positive_violation_stationaryAt_zero :
    (0 : ℝ) ∈ X ∧ (0 : ℝ) < v 0 ∧ stationaryAt v X 0 := by
  refine ⟨X_nonempty, ?_, stationaryAt_zero⟩
  norm_num [v, c]

theorem example_rejection_data {k : ℕ} :
    v 0 - vk 0 = 0 ∧ f 0 - m 0 = 0 ∧
      ((vk 0 - (1 / 2 : ℝ)) / ((2 : ℝ)⁻¹ ^ k) = 0) := by
  constructor
  · norm_num [v, c, vk]
  constructor
  · norm_num [f, r, m]
  · exact chi_zero (Δ := (2 : ℝ)⁻¹ ^ k) (by positivity)

end LVO
