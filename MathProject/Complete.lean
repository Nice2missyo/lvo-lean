import MathProject.Theory
import MathProject.ModelError
import MathProject.ShiftGeometry
import MathProject.ValueStability
import MathProject.TaylorError

set_option linter.style.header false

namespace LVO.Complete

open Filter Topology
open LVO.Theory
open LVO.ModelError
open LVO.ShiftGeometry
open LVO.ValueStability

/-- Hoffman for a continuous linear constraint map, including dependent rows.
The constant depends only on the map and is uniform over consistent right sides.
The residual uses the finite product supremum norm. -/
theorem hoffman_linear_map_uniform
    {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : E →L[ℝ] (ι → ℝ)) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ b : ι → ℝ,
      (∃ y, ∀ i, A y i ≤ b i) →
      ∀ x, ∃ y, (∀ i, A y i ≤ b i) ∧
        ‖x - y‖ ≤ H * ‖fun i => max (A x i - b i) 0‖ := by
  let normal : ι → E := fun i =>
    (InnerProductSpace.toDual ℝ E).symm ((ContinuousLinearMap.proj i).comp A)
  have hrow : ∀ i x, inner ℝ (normal i) x = A x i := by
    intro i x
    exact InnerProductSpace.toDual_symm_apply
  simpa only [hrow] using
    LVO.ValueStability.hoffman_finite_halfspace_system_uniform normal

/-! Complete geometric form of the shift-set lemma. -/
theorem shift_set_geometry
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (K A : Set E)
    (hKne : K.Nonempty) (hKclosed : IsClosed K) (hKconv : Convex ℝ K)
    (hAne : A.Nonempty) (hAcompact : IsCompact A) (hAconv : Convex ℝ A) :
    (differenceSet K A).Nonempty ∧
      IsClosed (differenceSet K A) ∧
      Convex ℝ (differenceSet K A) ∧
      ∃! sbar : E, sbar ∈ differenceSet K A ∧
        (∀ s ∈ differenceSet K A, ‖sbar‖ ≤ ‖s‖) ∧
        (∀ s ∈ differenceSet K A, 0 ≤ inner ℝ sbar (s - sbar)) := by
  refine ⟨differenceSet_nonempty hKne hAne,
    differenceSet_isClosed hKclosed hAcompact,
    differenceSet_convex hKconv hAconv, ?_⟩
  exact differenceSet_min_norm_point K A hKne hAne hKclosed hKconv
    hAcompact hAconv

/-! Generic ALM plus an independently supplied quadratic-growth estimate.
This helper does not establish tracking convergence on moving fibers;
use `PaperTracking.tracking_tendsto_of_compact_fibers` for that argument. -/
theorem fixed_model_theory
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {f : E → ℝ}
    (sbar ray₀ : E) (hsbar : sbar ∈ S) (hconv : ConvexOn ℝ S f)
    (hray₀ : IsSubgradient S f sbar ray₀)
    (hproj : ∀ y ∈ S, 0 ≤ inner ℝ sbar (y - sbar))
    (s dualSeq raySeq : ℕ → E) (ρ : ℕ → ℝ) (ρ₀ : ℝ)
    (hρ₀ : 0 < ρ₀) (hρ : ∀ k, ρ₀ ≤ ρ k)
    (hprox : ∀ k, ∀ y ∈ S,
      f (s (k + 1)) - inner ℝ (dualSeq k) (s (k + 1)) +
          ρ k / 2 * ‖s (k + 1)‖ ^ 2 ≤
        f y - inner ℝ (dualSeq k) y + ρ k / 2 * ‖y‖ ^ 2)
    (hs : ∀ k, s (k + 1) ∈ S)
    (hdual : ∀ k, dualSeq k = dualSeq (k + 1) + ρ k • s (k + 1))
    (hray0 : raySeq 0 = ray₀)
    (hrayUpdate : ∀ k, raySeq k = raySeq (k + 1) + ρ k • sbar)
    {d : ℕ → E} {dstar : E} {gap : ℕ → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hgap : Tendsto gap atTop (𝓝 0))
    (hgrowth : ∀ j, μ / 2 * ‖d j - dstar‖ ^ 2 ≤ gap j) :
    Tendsto (fun k => ‖s (k + 1) - sbar‖) atTop (𝓝 0) ∧
      Tendsto d atTop (𝓝 dstar) := by
  refine ⟨?_, ?_⟩
  · exact fixed_model_alm_convergence_varying_penalty sbar ray₀ hsbar hconv
      hray₀ hproj s dualSeq raySeq ρ ρ₀ hρ₀ hρ hprox hs hdual hray0 hrayUpdate
  · exact tracking_iterates_converge_norm (d := d) (dstar := dstar)
      hμ hgap hgrowth

/-! The local C^{1,1} model-error estimate and the acceptance implication in
the form used by the paper.  The remainder constants are left explicit, so a
stronger Taylor estimate (for example with the usual one-half factor) can be
instantiated directly. -/
theorem c11_violation_model_error
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c chat : E} {g ghat M Lc Lg t : ℝ}
    (hc : ‖c‖ ≤ M) (hchat : ‖chat‖ ≤ M)
    (hce : ‖c - chat‖ ≤ Lc * t ^ 2)
    (hg : |g| ≤ M) (hghat : |ghat| ≤ M)
    (hge : |g - ghat| ≤ Lg * t ^ 2) :
    |((1 / 2 : ℝ) * ‖c‖ ^ 2 + (1 / 2 : ℝ) * (max g 0) ^ 2) -
      ((1 / 2 : ℝ) * ‖chat‖ ^ 2 + (1 / 2 : ℝ) * (max ghat 0) ^ 2)| ≤
        M * (Lc + Lg) * t ^ 2 := by
  have h := scalar_violation_model_error c chat g ghat M (Lc * t ^ 2)
    (Lg * t ^ 2) hc hchat hce hg hghat hge
  nlinarith

theorem c11_acceptance
    {pred ared Δ C n α η : ℝ}
    (hΔ : 0 < Δ) (hα : 0 < α) (hη1 : η ≤ 1)
    (hpred : α * Δ ≤ pred)
    (herr : |ared - pred| ≤ n * C * Δ ^ 2)
    (hsmall : Δ ≤ (1 - η) * α / (n * C))
    (hden : 0 < n * C) : η * pred ≤ ared := by
  exact LVO.ModelError.restoration_acceptance hΔ hα hη1 hpred herr hsmall hden

/-! Abstract contradiction helper. Its descent hypothesis must be proved
from a concrete model; this statement alone is not the paper's stationarity theorem. -/
theorem rejection_stationarity_theorem
    {Δ ε χ pred ared : ℕ → ℝ} {n C η : ℝ}
    (hΔpos : ∀ k, 0 < Δ k) (hχnonneg : ∀ k, 0 ≤ χ k)
    (hη0 : 0 < η) (hη1 : η < 1) (hnC : 0 < n * C)
    (hΔzero : Tendsto Δ atTop (𝓝 0))
    (hrelative : Tendsto (fun k => ε k / Δ k) atTop (𝓝 0))
    (hpred : ∀ k, pred k = Δ k * χ k)
    (herror : ∀ k, |ared k - pred k| ≤ n * C * (Δ k) ^ 2)
    (hrejected : ∀ k, pred k ≤ ε k ∨ ared k < η * pred k)
    (nonstationary : Prop)
    (hdescent : nonstationary →
      ∃ γ > 0, ∀ᶠ k in atTop, γ ≤ χ k) :
    ¬ nonstationary := by
  exact idealized_stationarity_chain hΔpos hχnonneg hη0 hη1 hnC hΔzero
    hrelative hpred herror hrejected nonstationary hdescent

end LVO.Complete
