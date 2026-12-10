import MathProject.Complete
import MathProject.FixedModel

/-! Value stability on the effective domain and boundary subgradients.
The domain need not have interior or full affine dimension. -/
namespace LVO.PaperValue

open Filter Topology
open LVO.Theory

/-- A uniform, domain-restricted value bound for an affine right-hand side.
Only Lipschitz continuity on the common step set is required. -/
theorem affine_halfspace_value_lipschitz
    {ι S D : Type*} [Fintype ι]
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
    (A : D →L[ℝ] (ι → ℝ)) (R : S →L[ℝ] (ι → ℝ)) (b : ι → ℝ)
    (steps : Set D) (domain : Set S) (ν : S → ℝ) (φ : D → ℝ) {M : ℝ}
    (hM : 0 ≤ M)
    (hφ : ∀ x ∈ steps, ∀ y ∈ steps, |φ x - φ y| ≤ M * ‖x - y‖)
    (hstep : ∀ s ∈ domain, ∀ d, (∀ i, A d i ≤ b i + R s i) → d ∈ steps)
    (hmin : ∀ s ∈ domain, ∃ d, (∀ i, A d i ≤ b i + R s i) ∧
      ν s = φ d ∧ ∀ e, (∀ i, A e i ≤ b i + R s i) → φ d ≤ φ e) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ domain, ∀ t ∈ domain,
      |ν s - ν t| ≤ L * ‖s - t‖ := by
  obtain ⟨H, hH, hbound⟩ := LVO.Complete.hoffman_linear_map_uniform A
  refine ⟨M * (H * ‖R‖), by positivity, ?_⟩
  have hres : ∀ s t d, (∀ i, A d i ≤ b i + R s i) →
      ‖fun i => max (A d i - (b i + R t i)) 0‖ ≤ ‖R‖ * ‖t - s‖ := by
    intro s t d hd
    have hc : ∀ i, |max (A d i - (b i + R t i)) 0| ≤ |R (t - s) i| := by
      intro i
      have hr : R (t - s) i = R t i - R s i := by simp
      rw [hr]
      by_cases hp : 0 ≤ A d i - (b i + R t i)
      · rw [max_eq_left hp, abs_of_nonneg hp]
        have hab := neg_le_abs (R t i - R s i)
        linarith [hd i]
      · rw [max_eq_right (le_of_not_ge hp)]
        simp
    calc
      _ ≤ ‖R (t - s)‖ := by
        apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
        intro i
        have hi : ‖max (A d i - (b i + R t i)) 0‖ ≤ ‖R (t - s) i‖ := by
          simpa only [Real.norm_eq_abs] using hc i
        exact hi.trans
          ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).1 le_rfl i)
      _ ≤ _ := R.le_opNorm _
  have htransport : ∀ s ∈ domain, ∀ t ∈ domain, ∀ d,
      (∀ i, A d i ≤ b i + R s i) →
      ∃ e, (∀ i, A e i ≤ b i + R t i) ∧ ‖e - d‖ ≤ H * ‖R‖ * ‖t - s‖ := by
    intro s hs t ht d hd
    obtain ⟨z, hz, _⟩ := hmin t ht
    obtain ⟨e, he, hed⟩ := hbound (fun i => b i + R t i) ⟨z, hz⟩ d
    refine ⟨e, he, ?_⟩
    calc
      ‖e - d‖ ≤ H * ‖fun i => max (A d i - (b i + R t i)) 0‖ := by
        simpa only [norm_sub_rev] using hed
      _ ≤ H * (‖R‖ * ‖t - s‖) := mul_le_mul_of_nonneg_left (hres s t d hd) hH
      _ = _ := by ring
  have hone : ∀ s ∈ domain, ∀ t ∈ domain,
      ν t - ν s ≤ M * (H * ‖R‖) * ‖s - t‖ := by
    intro s hs t ht
    obtain ⟨d, hd, hdval, _⟩ := hmin s hs
    obtain ⟨e, he, hedist⟩ := htransport s hs t ht d hd
    obtain ⟨d', hd', hd'val, hd'min⟩ := hmin t ht
    have hobj := hφ e (hstep t ht e he) d (hstep s hs d hd)
    have hcomp := hd'min e he
    rw [hdval, hd'val]
    have hdist : ‖e - d‖ ≤ H * ‖R‖ * ‖s - t‖ := by
      simpa only [norm_sub_rev] using hedist
    have hm := mul_le_mul_of_nonneg_left hdist hM
    have hlo := le_abs_self (φ e - φ d)
    nlinarith
  intro s hs t ht
  have hst := hone s hs t ht
  have hts := hone t ht s hs
  rw [norm_sub_rev t s] at hts
  exact abs_le.mpr ⟨by linarith, hts⟩

/-- A convex function Lipschitz on its domain has a subgradient at every
domain point, including boundary points and lower-dimensional domains.
We separate a point from the open Lipschitz enlargement of its epigraph;
no relative-interior subgradient is assumed. -/
theorem exists_subgradient_of_convex_lipschitz
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {S : Set E} {f : E → ℝ} {L : ℝ}
    (hconv : ConvexOn ℝ S f) (hL : 0 ≤ L)
    (hLip : ∀ y ∈ S, ∀ z ∈ S, |f y - f z| ≤ L * ‖y - z‖)
    {x : E} (hx : x ∈ S) : ∃ u : E, IsSubgradient S f x u := by
  let C : Set (E × ℝ) := {p | ∃ z ∈ S, f z + L * ‖p.1 - z‖ < p.2}
  have hCopen : IsOpen C := by
    have heq : C = ⋃ z ∈ S, {p : E × ℝ | f z + L * ‖p.1 - z‖ < p.2} := by
      ext p
      simp [C]
    rw [heq]
    exact isOpen_biUnion fun z _ => isOpen_lt
      (continuous_const.add (continuous_const.mul ((continuous_fst.sub continuous_const).norm)))
      continuous_snd
  have hCconv : Convex ℝ C := by
    intro p hp q hq α β hα hβ hsum
    obtain ⟨z, hz, hpz⟩ := hp
    obtain ⟨w, hw, hqw⟩ := hq
    refine ⟨α • z + β • w, hconv.1 hz hw hα hβ hsum, ?_⟩
    have hn : ‖(α • p + β • q).1 - (α • z + β • w)‖ ≤
        α * ‖p.1 - z‖ + β * ‖q.1 - w‖ := by
      have heq : (α • p + β • q).1 - (α • z + β • w) =
          α • (p.1 - z) + β • (q.1 - w) := by
        change α • p.1 + β • q.1 - (α • z + β • w) = _
        module
      rw [heq]
      simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα, abs_of_nonneg hβ]
        using norm_add_le (α • (p.1 - z)) (β • (q.1 - w))
    have hf := hconv.2 hz hw hα hβ hsum
    have hn' := mul_le_mul_of_nonneg_left hn hL
    have hstrict : α * (f z + L * ‖p.1 - z‖) +
        β * (f w + L * ‖q.1 - w‖) < α * p.2 + β * q.2 := by
      by_cases ha : 0 < α
      · have h1 := mul_lt_mul_of_pos_left hpz ha
        have h2 := mul_le_mul_of_nonneg_left (le_of_lt hqw) hβ
        linarith
      · have ha0 : α = 0 := le_antisymm (le_of_not_gt ha) hα
        have hb1 : β = 1 := by linarith
        simpa [ha0, hb1] using hqw
    simp only [smul_eq_mul] at hf
    change f (α • z + β • w) + L * ‖(α • p + β • q).1 -
      (α • z + β • w)‖ < α * p.2 + β * q.2
    nlinarith
  have hxC : (x, f x) ∉ C := by
    rintro ⟨z, hz, hbad⟩
    have h := hLip x hx z hz
    have hlo := le_abs_self (f x - f z)
    linarith
  obtain ⟨ell, hell⟩ := geometric_hahn_banach_point_open hCconv hCopen hxC
  let c : ℝ := ell (0, 1)
  let a : E →L[ℝ] ℝ := ell.comp (ContinuousLinearMap.inl ℝ E ℝ)
  have heval : ∀ y t, ell (y, t) = a y + c * t := by
    intro y t
    have heq : (y, t) = (y, (0 : ℝ)) + t • ((0 : E), (1 : ℝ)) := by
      ext <;> simp
    rw [heq, map_add, map_smul]
    simp [a, c]
    ring
  have hc : 0 < c := by
    have h := hell (x, f x + 1) ⟨x, hx, by simp⟩
    rw [heval, heval] at h
    linarith
  have hsupport : ∀ y ∈ S, a x + c * f x ≤ a y + c * f y := by
    intro y hy
    by_contra hnot
    have hgap : 0 < (a x + c * f x) - (a y + c * f y) := by linarith
    let ε := ((a x + c * f x) - (a y + c * f y)) / (2 * c)
    have hε : 0 < ε := div_pos hgap (by positivity)
    have heps : c * ε = ((a x + c * f x) - (a y + c * f y)) / 2 := by
      dsimp [ε]
      field_simp
    have h := hell (y, f y + ε) ⟨y, hy, by simpa using hε⟩
    rw [heval, heval] at h
    nlinarith
  let u : E := (InnerProductSpace.toDual ℝ E).symm ((-c⁻¹) • a)
  refine ⟨u, ?_⟩
  intro y hy
  have hu : inner ℝ u (y - x) = -c⁻¹ * (a y - a x) := by
    rw [InnerProductSpace.toDual_symm_apply]
    simp [a, map_sub]
    ring
  rw [hu]
  have h := hsupport y hy
  apply (mul_le_mul_iff_right₀ hc).mp
  have heq : c * (f x + -c⁻¹ * (a y - a x)) = c * f x - (a y - a x) := by
    field_simp
    <;> ring
  rw [heq]
  linarith

/-- The solution subgradient set is closed, even if the effective domain
has empty interior. -/
theorem subgradient_set_closed
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Set E) (f : E → ℝ) (x : E) :
    IsClosed {u | IsSubgradient S f x u} := by
  have heq : {u | IsSubgradient S f x u} =
      ⋂ y ∈ S, {u | f x + inner ℝ u (y - x) ≤ f y} := by
    ext u
    simp [IsSubgradient]
  rw [heq]
  exact isClosed_iInter fun y => isClosed_iInter fun _ =>
    isClosed_le (continuous_const.add (continuous_id.inner continuous_const)) continuous_const

/-- The paper's distance constant is attained by a genuine subgradient;
it is not an arbitrary distance to a preselected ray. -/
theorem nearest_subgradient
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} {f : E → ℝ} {L : ℝ}
    (hconv : ConvexOn ℝ S f) (hL : 0 ≤ L)
    (hLip : ∀ y ∈ S, ∀ z ∈ S, |f y - f z| ≤ L * ‖y - z‖)
    {x : E} (hx : x ∈ S) (ζ : E) :
    ∃ u, IsSubgradient S f x u ∧
      ‖ζ - u‖ = Metric.infDist ζ {v | IsSubgradient S f x v} := by
  obtain ⟨u, hu, hdist⟩ := (subgradient_set_closed S f x).exists_infDist_eq_dist
    (exists_subgradient_of_convex_lipschitz hconv hL hLip hx) ζ
  exact ⟨u, hu, by simpa only [dist_eq_norm] using hdist.symm⟩

end LVO.PaperValue
