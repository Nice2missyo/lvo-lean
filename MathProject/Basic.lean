import Mathlib

set_option linter.style.header false

/-! Formalization of the one-dimensional example from `theory.md`. -/

namespace LVO

noncomputable def X : Set ℝ := Set.Icc (-1) 1
noncomputable def r (x : ℝ) : ℝ := 1 - x ^ 2
noncomputable def c (x : ℝ) : ℝ := 1 - (1 / 2 : ℝ) * x ^ 2
noncomputable def f (x : ℝ) : ℝ := (1 / 2 : ℝ) * (r x) ^ 2
noncomputable def v (x : ℝ) : ℝ := (1 / 2 : ℝ) * (c x) ^ 2

theorem X_nonempty : (0 : ℝ) ∈ X := by constructor <;> norm_num [X]

theorem c_lower_on_X {x : ℝ} (hx : x ∈ X) : (1 / 2 : ℝ) ≤ c x := by
  rcases hx with ⟨hx1, hx2⟩
  have hxsq : x ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x - 1), sq_nonneg (x + 1)]
  dsimp [c]
  nlinarith

theorem globally_infeasible : ¬ ∃ x : ℝ, x ∈ X ∧ c x = 0 := by
  rintro ⟨x, hx, hzero⟩
  have h := c_lower_on_X hx
  nlinarith

theorem v_pos_on_X {x : ℝ} (hx : x ∈ X) : (1 / 8 : ℝ) ≤ v x := by
  have hc := c_lower_on_X hx
  dsimp [v]
  nlinarith [sq_nonneg (c x - 1 / 2)]

theorem v_zero : v 0 = (1 / 2 : ℝ) := by norm_num [v, c]

theorem v_star : IsLeast (v '' X) (1 / 8 : ℝ) := by
  constructor
  · exact ⟨1, by norm_num [X], by norm_num [v, c]⟩
  · rintro y ⟨x, hx, rfl⟩
    exact v_pos_on_X hx

theorem nc_f : f 0 > (1 / 2 : ℝ) * f (-1) + (1 / 2 : ℝ) * f 1 := by
  norm_num [f, r]

theorem nc_c : c 0 > (1 / 2 : ℝ) * c (-1) + (1 / 2 : ℝ) * c 1 := by
  norm_num [c]

theorem derivatives_at_zero : HasDerivAt r 0 0 ∧ HasDerivAt c 0 0 := by
  constructor
  · convert (hasDerivAt_const (x := (0 : ℝ)) 1).sub
      ((hasDerivAt_id (x := (0 : ℝ))).pow 2) using 1
    · ext x; simp [r]
    · norm_num [id]
  · convert (hasDerivAt_const (x := (0 : ℝ)) 1).sub
      (((hasDerivAt_const (x := (0 : ℝ)) (1 / 2 : ℝ)).mul
        ((hasDerivAt_id (x := (0 : ℝ))).pow 2))) using 1
    · ext x; simp [c]
    · norm_num [id]

noncomputable def D (Δ : ℝ) : Set ℝ := Set.Icc (-Δ) Δ
noncomputable def m (d : ℝ) : ℝ := (1 / 2 : ℝ) + (1 / 2 : ℝ) * d ^ 2
noncomputable def vk (_d : ℝ) : ℝ := (1 / 2 : ℝ)

theorem m_min_on_D {Δ : ℝ} (_hΔ : 0 < Δ) :
    IsLeast (m '' D Δ) (1 / 2 : ℝ) := by
  constructor
  · exact ⟨0, by constructor <;> linarith, by norm_num [m]⟩
  · rintro y ⟨d, _hd, rfl⟩
    dsimp [m]
    norm_num
    positivity

theorem vk_constant : ∀ d, vk d = (1 / 2 : ℝ) := by intro d; rfl

theorem model_violation_min {Δ : ℝ} (_hΔ : 0 < Δ) :
    IsLeast (vk '' D Δ) (1 / 2 : ℝ) := by
  constructor
  · exact ⟨0, by constructor <;> linarith, rfl⟩
  · rintro y ⟨d, _hd, rfl⟩
    rfl

theorem chi_zero {Δ : ℝ} (_hΔ : 0 < Δ) :
    ((vk 0 - (1 / 2 : ℝ)) / Δ) = 0 := by
  rw [show vk 0 = (1 / 2 : ℝ) by rfl]
  norm_num

theorem shifted_tracking_solution {Δ : ℝ} (_hΔ : 0 < Δ) :
    ∀ d ∈ D Δ, m 0 ≤ m d := by
  intro d _hd
  dsimp [m]
  nlinarith [sq_nonneg d]

end LVO
