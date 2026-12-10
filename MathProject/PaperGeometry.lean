import MathProject.PaperModel

/-! Explicit equality/nonpositive cone and least residual corrections. -/
namespace LVO.PaperGeometry

open LVO.PaperModel LVO.FixedModel

variable {ε γ : Type*} [Fintype ε] [Fintype γ]

def stack (h : Vec ε) (g : Vec γ) : Vec (Sum ε γ) :=
  WithLp.toLp 2 (Sum.elim h g)

def constraintCone : Set (Vec (Sum ε γ)) :=
  {z | (∀ i, z (Sum.inl i) = 0) ∧ ∀ i, z (Sum.inr i) ≤ 0}

def canonicalShift (h : Vec ε) (g : Vec γ) : Vec (Sum ε γ) :=
  stack (-h) (-positivePart g)

theorem stack_norm_sq (h : Vec ε) (g : Vec γ) :
    ‖stack h g‖ ^ 2 = ‖h‖ ^ 2 + ‖g‖ ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, stack, Fintype.sum_sum_type]

theorem canonicalShift_feasible (h : Vec ε) (g : Vec γ) :
    stack h g + canonicalShift h g ∈ constraintCone := by
  constructor
  · intro i
    change h i + -(h i) = 0
    ring
  · intro i
    change g i + -max (g i) 0 ≤ 0
    linarith [le_max_left (g i) 0]

theorem canonicalShift_norm_sq (h : Vec ε) (g : Vec γ) :
    ‖canonicalShift h g‖ ^ 2 = 2 * violation h g := by
  rw [canonicalShift, stack_norm_sq, norm_neg, norm_neg]
  unfold violation
  ring

/-- Every feasible shift dominates the explicit least residual correction. -/
theorem violation_le_feasible_shift (h : Vec ε) (g : Vec γ)
    (s : Vec (Sum ε γ)) (hs : stack h g + s ∈ constraintCone) :
    violation h g ≤ 1 / 2 * ‖s‖ ^ 2 := by
  have hh : ∀ i, (h i) ^ 2 ≤ (s (Sum.inl i)) ^ 2 := by
    intro i
    have he := hs.1 i
    change h i + s (Sum.inl i) = 0 at he
    have heq : h i = -s (Sum.inl i) := by linarith
    rw [heq, neg_sq]
  have hg : ∀ i, (max (g i) 0) ^ 2 ≤ (s (Sum.inr i)) ^ 2 := by
    intro i
    have he := hs.2 i
    change g i + s (Sum.inr i) ≤ 0 at he
    by_cases hp : 0 ≤ g i
    · rw [max_eq_left hp]
      have hb : g i ≤ |s (Sum.inr i)| := by
        linarith [neg_le_abs (s (Sum.inr i))]
      simpa using (sq_le_sq₀ hp (abs_nonneg _)).2 hb
    · rw [max_eq_right (le_of_not_ge hp)]
      simpa using sq_nonneg (s (Sum.inr i))
  have hsumh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hh i)
  have hsumg := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hg i)
  unfold violation
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
  simp only [positivePart_apply]
  linarith

/-- Lemma 1's missing equality, including the fact that *each* step in the
least-shift fiber minimizes the violation model. -/
theorem least_shift_violation_minimum
    {D : Type*} {steps : Set D} (h : D → Vec ε) (g : D → Vec γ)
    {sbar : Vec (Sum ε γ)}
    (hleast : ∀ s ∈ shifts steps constraintCone (fun d => stack (h d) (g d)),
      ‖sbar‖ ≤ ‖s‖)
    {dstar : D} (hdstar : dstar ∈
      fiber steps constraintCone (fun d => stack (h d) (g d)) sbar) :
    violation (h dstar) (g dstar) = 1 / 2 * ‖sbar‖ ^ 2 ∧
    IsMinOn (fun d => violation (h d) (g d)) steps dstar := by
  have hlower : ∀ d ∈ steps, 1 / 2 * ‖sbar‖ ^ 2 ≤ violation (h d) (g d) := by
    intro d hd
    have hs := hleast (canonicalShift (h d) (g d))
      ⟨d, hd, canonicalShift_feasible (h d) (g d)⟩
    have hs2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hs
    rw [canonicalShift_norm_sq] at hs2
    linarith
  have heq := le_antisymm (violation_le_feasible_shift (h dstar) (g dstar) sbar hdstar.2)
    (hlower dstar hdstar.1)
  refine ⟨heq, ?_⟩
  intro d hd
  change violation (h dstar) (g dstar) ≤ violation (h d) (g d)
  rw [heq]
  exact hlower d hd

end LVO.PaperGeometry
