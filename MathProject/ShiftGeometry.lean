import Mathlib

set_option linter.style.header false

/-! Geometry of shifted feasible sets used in Lemma `shift_set`.

The affine image of the compact step set is represented abstractly by `A`.
These lemmas establish the closed/convex/nonempty geometry of `K - A`, the
core set-theoretic fact used for the minimum-norm restoration shift.
-/

namespace LVO.ShiftGeometry

open Filter Topology

/-- Set of differences between a point in `K` and a point in `A`. -/
def differenceSet {E : Type*} [Sub E] (K A : Set E) : Set E :=
  {s | ∃ k ∈ K, ∃ a ∈ A, s = k - a}

theorem differenceSet_nonempty {E : Type*} [Sub E] {K A : Set E}
    (hK : K.Nonempty) (hA : A.Nonempty) : (differenceSet K A).Nonempty := by
  rcases hK with ⟨k, hk⟩
  rcases hA with ⟨a, ha⟩
  exact ⟨k - a, k, hk, a, ha, rfl⟩

theorem differenceSet_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K A : Set E} (hK : Convex ℝ K) (hA : Convex ℝ A) :
    Convex ℝ (differenceSet K A) := by
  intro x hx y hy α β hα hβ hsum
  rcases hx with ⟨kx, hkx, ax, hax, rfl⟩
  rcases hy with ⟨ky, hky, ay, hay, rfl⟩
  refine ⟨α • kx + β • ky, hK hkx hky hα hβ hsum,
    α • ax + β • ay, hA hax hay hα hβ hsum, ?_⟩
  module

theorem differenceSet_isClosed {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K A : Set E}
    (hK : IsClosed K) (hA : IsCompact A) : IsClosed (differenceSet K A) := by
  apply (isSeqClosed_iff_isClosed (M := differenceSet K A)).1
  intro seq limit hseq hseqlim
  choose k hk using fun n => (hseq n)
  choose a ha using fun n => (hk n).2
  have hk_mem : ∀ n, k n ∈ K := fun n => (hk n).1
  have ha_mem : ∀ n, a n ∈ A := fun n => (ha n).1
  have hrepr : ∀ n, seq n = k n - a n := fun n => (ha n).2
  obtain ⟨aLim, haLim, φ, hφmono, hφ⟩ := hA.tendsto_subseq ha_mem
  have hkφ : Tendsto (fun n => k (φ n)) atTop (𝓝 (limit + aLim)) := by
    have huφ := hseqlim.comp hφmono.tendsto_atTop
    have hsum := huφ.add hφ
    have heq : (fun n => k (φ n)) = (fun n => seq (φ n) + a (φ n)) := by
      funext n
      rw [hrepr, sub_add_cancel]
    rw [heq]
    simpa using hsum
  have hsplus : limit + aLim ∈ K :=
    hK.mem_of_tendsto hkφ (Filter.Eventually.of_forall fun n => hk_mem (φ n))
  refine ⟨limit + aLim, hsplus, aLim, haLim, ?_⟩
  simp

/-! The minimum-norm point of a nonempty closed convex shift set. -/

theorem exists_unique_min_norm_point
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E]
    (S : Set E) (hne : S.Nonempty) (hclosed : IsClosed S)
    (hconv : Convex ℝ S) :
    ∃! sbar : E, sbar ∈ S ∧
      (∀ s ∈ S, ‖sbar‖ ≤ ‖s‖) ∧
      (∀ s ∈ S, 0 ≤ inner ℝ sbar (s - sbar)) := by
  have hcomplete : IsComplete S := hclosed.isComplete
  obtain ⟨sbar, hsbar, hnorm⟩ :=
    exists_norm_eq_iInf_of_complete_convex hne hcomplete hconv (0 : E)
  have hmin : ∀ s ∈ S, ‖sbar‖ ≤ ‖s‖ := by
    intro s hs
    have hi : ‖(0 : E) - sbar‖ = ⨅ z : S, ‖(0 : E) - z‖ := hnorm
    have hle : (⨅ z : S, ‖(0 : E) - z‖) ≤
        ‖(0 : E) - (⟨s, hs⟩ : S)‖ :=
      ciInf_le (f := fun z : S => ‖(0 : E) - z‖)
        (show BddBelow (Set.range (fun z : S => ‖(0 : E) - z‖)) from
          ⟨0, fun y ⟨z, hz⟩ => by rw [← hz]; exact norm_nonneg _⟩) (⟨s, hs⟩ : S)
    simpa using hi.le.trans hle
  have hvi : ∀ s ∈ S, 0 ≤ inner ℝ sbar (s - sbar) := by
    intro s hs
    have hp := (norm_eq_iInf_iff_real_inner_le_zero hconv hsbar).1 hnorm
      s hs
    have hp' : -inner ℝ sbar (s - sbar) ≤ 0 := by simpa using hp
    linarith [hp']
  refine ⟨sbar, ⟨hsbar, hmin, hvi⟩, ?_⟩
  intro z hz
  rcases hz with ⟨hzS, hzmin, hzvi⟩
  have h1 := hvi z hzS
  have h2 := hzvi sbar hsbar
  have hsum : 0 ≤ inner ℝ sbar (z - sbar) + inner ℝ z (sbar - z) :=
    add_nonneg h1 h2
  have hsq : inner ℝ sbar (z - sbar) + inner ℝ z (sbar - z) =
      - ‖z - sbar‖ ^ 2 := by
    calc
      inner ℝ sbar (z - sbar) + inner ℝ z (sbar - z) =
          inner ℝ sbar (z - sbar) - inner ℝ z (z - sbar) := by
            rw [show sbar - z = -(z - sbar) by abel, inner_neg_right]
            ring
      _ = inner ℝ (sbar - z) (z - sbar) := by rw [inner_sub_left]
      _ = -inner ℝ (z - sbar) (z - sbar) := by
            rw [show sbar - z = -(z - sbar) by abel, inner_neg_left]
      _ = -‖z - sbar‖ ^ 2 := by rw [real_inner_self_eq_norm_sq]
  have hz_eq : z = sbar := by
    have hsq_nonpos : ‖z - sbar‖ ^ 2 ≤ 0 := by
      linarith [hsq]
    have hnormzero : ‖z - sbar‖ = 0 := by
      nlinarith [sq_nonneg ‖z - sbar‖]
    exact eq_of_sub_eq_zero (norm_eq_zero.mp hnormzero)
  exact hz_eq

theorem differenceSet_min_norm_point
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E]
    (K A : Set E) (hKne : K.Nonempty) (hAne : A.Nonempty)
    (hKclosed : IsClosed K) (hKconv : Convex ℝ K)
    (hAcompact : IsCompact A) (hAconv : Convex ℝ A) :
    ∃! sbar : E, sbar ∈ differenceSet K A ∧
      (∀ s ∈ differenceSet K A, ‖sbar‖ ≤ ‖s‖) ∧
      (∀ s ∈ differenceSet K A, 0 ≤ inner ℝ sbar (s - sbar)) := by
  apply exists_unique_min_norm_point
  · exact differenceSet_nonempty hKne hAne
  · exact differenceSet_isClosed hKclosed hAcompact
  · exact differenceSet_convex hKconv hAconv


end LVO.ShiftGeometry
