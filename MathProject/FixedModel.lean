import MathProject.Theory
import MathProject.ShiftGeometry

set_option linter.style.header false

/-! The compact affine model behind Lemma `shift_set`.

The epigraph is represented as a set, including infeasible shifts. Thus
closedness and convexity below refer to the extended value function, rather
than to an arbitrary real-valued extension outside its effective domain.
-/

namespace LVO.FixedModel

open Filter Topology

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def fiber (steps : Set D) (K : Set E) (a : D → E) (s : E) : Set D :=
  {d | d ∈ steps ∧ a d + s ∈ K}

def shifts (steps : Set D) (K : Set E) (a : D → E) : Set E :=
  {s | (fiber steps K a s).Nonempty}

def valueEpigraph (steps : Set D) (K : Set E) (a : D → E)
    (φ : D → ℝ) : Set (E × ℝ) :=
  {p | ∃ d ∈ fiber steps K a p.1, φ d ≤ p.2}

theorem shifts_eq_differenceSet (steps : Set D) (K : Set E) (a : D → E) :
    shifts steps K a = LVO.ShiftGeometry.differenceSet K (a '' steps) := by
  ext s
  constructor
  · rintro ⟨d, hd, hk⟩
    exact ⟨a d + s, hk, a d, ⟨d, hd, rfl⟩, by abel⟩
  · rintro ⟨k, hk, z, ⟨d, hd, rfl⟩, hs⟩
    refine ⟨d, hd, ?_⟩
    simpa [hs] using hk

theorem affine_image_convex (steps : Set D) (hsteps : Convex ℝ steps)
    (A : D →L[ℝ] E) (offset : E) :
    Convex ℝ ((fun d => offset + A d) '' steps) := by
  intro x hx y hy α β hα hβ hsum
  rcases hx with ⟨d, hd, rfl⟩
  rcases hy with ⟨e, he, rfl⟩
  refine ⟨α • d + β • e, hsteps hd he hα hβ hsum, ?_⟩
  simp only [map_add, map_smul]
  calc
    offset + (α • A d + β • A e) = (α + β) • offset + (α • A d + β • A e) := by rw [hsum]; simp
    _ = α • offset + α • A d + (β • offset + β • A e) := by
      rw [add_smul]
      abel
    _ = α • (offset + A d) + β • (offset + A e) := by
      simp only [smul_add]

theorem fiber_compact {steps : Set D} {K : Set E} {a : D → E}
    (hsteps : IsCompact steps) (hK : IsClosed K) (ha : Continuous a) (s : E) :
    IsCompact (fiber steps K a s) := by
  have hc : IsClosed {d | a d + s ∈ K} :=
    hK.preimage (ha.add continuous_const)
  have hi := hsteps.inter_right hc
  rw [show fiber steps K a s = steps ∩ {d | a d + s ∈ K} by
    ext d; rfl]
  exact hi

theorem fiber_convex {steps : Set D} {K : Set E}
    (hsteps : Convex ℝ steps) (hK : Convex ℝ K)
    (A : D →L[ℝ] E) (offset s : E) :
    Convex ℝ (fiber steps K (fun d => offset + A d) s) := by
  intro d hd e he α β hα hβ hsum
  refine ⟨hsteps hd.1 he.1 hα hβ hsum, ?_⟩
  have hk := hK hd.2 he.2 hα hβ hsum
  convert hk using 1
  simp only [map_add, map_smul]
  calc
    offset + (α • A d + β • A e) + s = (α + β) • offset + (α • A d + β • A e) + (α + β) • s := by rw [hsum]; simp
    _ = α • offset + α • A d + α • s + (β • offset + β • A e + β • s) := by
      rw [add_smul, add_smul]
      abel
    _ = α • (offset + A d + s) + β • (offset + A e + s) := by
      simp only [smul_add]

theorem affine_shift_geometry [CompleteSpace E]
    {steps : Set D} {K : Set E}
    (hne : steps.Nonempty) (hcompact : IsCompact steps) (hconv : Convex ℝ steps)
    (hKne : K.Nonempty) (hKclosed : IsClosed K) (hKconv : Convex ℝ K)
    (A : D →L[ℝ] E) (offset : E) :
    (shifts steps K (fun d => offset + A d)).Nonempty ∧
    IsClosed (shifts steps K (fun d => offset + A d)) ∧
    Convex ℝ (shifts steps K (fun d => offset + A d)) ∧
    ∃! sbar : E, sbar ∈ shifts steps K (fun d => offset + A d) ∧
      (∀ s ∈ shifts steps K (fun d => offset + A d), ‖sbar‖ ≤ ‖s‖) ∧
      (∀ s ∈ shifts steps K (fun d => offset + A d),
        0 ≤ inner ℝ sbar (s - sbar)) := by
  rw [shifts_eq_differenceSet]
  have ha : Continuous (fun d => offset + A d) := continuous_const.add A.continuous
  have hi := hcompact.image ha
  have hc := affine_image_convex steps hconv A offset
  exact ⟨LVO.ShiftGeometry.differenceSet_nonempty hKne (hne.image _),
    LVO.ShiftGeometry.differenceSet_isClosed hKclosed hi,
    LVO.ShiftGeometry.differenceSet_convex hKconv hc,
    LVO.ShiftGeometry.differenceSet_min_norm_point K _ hKne (hne.image _)
      hKclosed hKconv hi hc⟩

theorem tracking_solution_unique {steps : Set D} {K : Set E} {φ : D → ℝ}
    (hcompact : IsCompact steps) (hconv : Convex ℝ steps)
    (hKclosed : IsClosed K) (hKconv : Convex ℝ K)
    (A : D →L[ℝ] E) (offset : E)
    (hφcont : ContinuousOn φ steps) (hφstrict : StrictConvexOn ℝ steps φ)
    {s : E} (hs : s ∈ shifts steps K (fun d => offset + A d)) :
    ∃! d : D, d ∈ fiber steps K (fun d => offset + A d) s ∧
      IsMinOn φ (fiber steps K (fun d => offset + A d) s) d := by
  have hsub : fiber steps K (fun d => offset + A d) s ⊆ steps := fun _ hd => hd.1
  have hc := fiber_convex hconv hKconv A offset s
  exact LVO.Theory.compact_strictConvex_unique_min
    (fiber_compact hcompact hKclosed (continuous_const.add A.continuous) s) hs
    (hφcont.mono hsub) (hφstrict.subset hsub hc)

theorem valueEpigraph_convex {steps : Set D} {K : Set E} {φ : D → ℝ}
    (hsteps : Convex ℝ steps) (hK : Convex ℝ K)
    (A : D →L[ℝ] E) (offset : E) (hφ : ConvexOn ℝ steps φ) :
    Convex ℝ (valueEpigraph steps K (fun d => offset + A d) φ) := by
  intro p hp q hq α β hα hβ hsum
  rcases hp with ⟨d, hd, hdp⟩
  rcases hq with ⟨e, he, heq⟩
  refine ⟨α • d + β • e, ⟨hsteps hd.1 he.1 hα hβ hsum, ?_⟩, ?_⟩
  · have hk := hK hd.2 he.2 hα hβ hsum
    convert hk using 1
    simp only [Prod.fst_add, map_add, map_smul]
    calc
      offset + (α • A d + β • A e) + (α • p.1 + β • q.1) =
          (α + β) • offset + (α • A d + β • A e) + (α • p.1 + β • q.1) := by rw [hsum]; simp
      _ = α • offset + α • A d + α • p.1 + (β • offset + β • A e + β • q.1) := by
        rw [add_smul]
        abel
      _ = α • (offset + A d + p.1) + β • (offset + A e + q.1) := by
        simp only [smul_add]
  · have hobj := hφ.2 hd.1 he.1 hα hβ hsum
    change φ (α • d + β • e) ≤ α * p.2 + β * q.2
    exact hobj.trans (add_le_add
      (mul_le_mul_of_nonneg_left hdp hα) (mul_le_mul_of_nonneg_left heq hβ))

theorem valueEpigraph_closed {steps : Set D} {K : Set E} {a : D → E} {φ : D → ℝ}
    (hsteps : IsCompact steps) (hK : IsClosed K) (ha : Continuous a)
    (hφ : ContinuousOn φ steps) :
    IsClosed (valueEpigraph steps K a φ) := by
  apply (isSeqClosed_iff_isClosed (M := valueEpigraph steps K a φ)).1
  intro p limit hp ht
  choose d hd hval using hp
  obtain ⟨dstar, hdstar, seq, hseq, hdlim⟩ :=
    hsteps.tendsto_subseq (fun n => (hd n).1)
  have hplim := ht.comp hseq.tendsto_atTop
  have hfirst : Tendsto (fun n => (p (seq n)).1) atTop (𝓝 limit.1) :=
    (continuous_fst.tendsto limit).comp hplim
  have hsecond : Tendsto (fun n => (p (seq n)).2) atTop (𝓝 limit.2) :=
    (continuous_snd.tendsto limit).comp hplim
  have hfeas : a dstar + limit.1 ∈ K :=
    hK.mem_of_tendsto ((ha.continuousAt.tendsto.comp hdlim).add hfirst)
      (Eventually.of_forall fun n => (hd (seq n)).2)
  have hφlim : Tendsto (fun n => φ (d (seq n))) atTop (𝓝 (φ dstar)) :=
    (hφ dstar hdstar).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hdlim, Eventually.of_forall fun n => (hd (seq n)).1⟩)
  exact ⟨dstar, ⟨hdstar, hfeas⟩,
    le_of_tendsto_of_tendsto' hφlim hsecond (fun n => hval (seq n))⟩

theorem valueEpigraph_proper {steps : Set D} {K : Set E} {a : D → E} {φ : D → ℝ}
    (hsteps : steps.Nonempty) (hK : K.Nonempty) :
    (valueEpigraph steps K a φ).Nonempty := by
  obtain ⟨d, hd⟩ := hsteps
  obtain ⟨k, hk⟩ := hK
  refine ⟨(k - a d, φ d), d, ⟨hd, ?_⟩, le_rfl⟩
  simpa using hk

end LVO.FixedModel
