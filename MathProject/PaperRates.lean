import MathProject.PaperTracking

/-! Finite-horizon estimates with the distance to the whole dual solution
set, simultaneously for every index attaining the least shift error. -/
namespace LVO.PaperRates

open Filter Topology LVO.Theory

theorem exact_alm_best_rates
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {S : Set E} {f : E → ℝ} {sbar : E} {L ρ₀ : ℝ}
    (hconv : ConvexOn ℝ S f) (hL : 0 ≤ L)
    (hLip : ∀ s ∈ S, ∀ t ∈ S, |f s - f t| ≤ L * ‖s - t‖)
    (hsbar : sbar ∈ S) (hproj : ∀ t ∈ S, 0 ≤ inner ℝ sbar (t - sbar))
    (s ζ : ℕ → E) (ρ : ℕ → ℝ)
    (hρ₀ : 0 < ρ₀) (hρ : ∀ j, ρ₀ ≤ ρ j)
    (hs : ∀ j, s (j + 1) ∈ S)
    (hprox : ∀ j, ∀ t ∈ S,
      f (s (j + 1)) - inner ℝ (ζ j) (s (j + 1)) + ρ j / 2 * ‖s (j + 1)‖ ^ 2 ≤
      f t - inner ℝ (ζ j) t + ρ j / 2 * ‖t‖ ^ 2)
    (hupdate : ∀ j, ζ j = ζ (j + 1) + ρ j • s (j + 1))
    {N : ℕ} (hN : 0 < N) :
    (∃ j < N, ∀ i < N, ‖s (j + 1) - sbar‖ ≤ ‖s (i + 1) - sbar‖) ∧
    ∀ j < N, (∀ i < N, ‖s (j + 1) - sbar‖ ≤ ‖s (i + 1) - sbar‖) →
      ‖s (j + 1) - sbar‖ ≤
        Metric.infDist (ζ 0) {u | IsSubgradient S f sbar u} / (ρ₀ * Real.sqrt N) ∧
      |f (s (j + 1)) - f sbar| ≤
        L * Metric.infDist (ζ 0) {u | IsSubgradient S f sbar u} / (ρ₀ * Real.sqrt N) := by
  obtain ⟨u, hu, hdist⟩ := LVO.PaperValue.nearest_subgradient hconv hL hLip hsbar (ζ 0)
  let ray := fun j => u - (∑ i ∈ Finset.range j, ρ i) • sbar
  have hray0 : ray 0 = u := by simp [ray]
  have hrayUpdate : ∀ j, ray j = ray (j + 1) + ρ j • sbar := by
    intro j
    simp only [ray, Finset.sum_range_succ, add_smul]
    module
  have hray : ∀ j, IsSubgradient S f sbar (ray j) := by
    intro j
    exact subgradient_negative_projection_ray hu hproj _
      (Finset.sum_nonneg fun i _ => (le_of_lt hρ₀).trans (hρ i))
  have hfejer : ∀ j, ‖ζ (j + 1) - ray (j + 1)‖ ^ 2 +
      ρ j ^ 2 * ‖s (j + 1) - sbar‖ ^ 2 ≤ ‖ζ j - ray j‖ ^ 2 := by
    intro j
    exact LVO.PaperTracking.proximal_alm_fejer_step (hs j) hsbar hconv
      ((le_of_lt hρ₀).trans (hρ j)) (hray (j + 1)) (hprox j) (hupdate j) (hrayUpdate j)
  obtain ⟨i, hi, hibound⟩ := fixed_model_alm_best_shift_bound ζ ray s sbar ρ ρ₀ hρ₀ hρ hfejer hN
  have hNreal : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hden : 0 < ρ₀ * Real.sqrt (N : ℝ) := mul_pos hρ₀ (Real.sqrt_pos.mpr hNreal)
  have hdenSq : (ρ₀ * Real.sqrt (N : ℝ)) ^ 2 = ρ₀ ^ 2 * (N : ℝ) := by
    rw [mul_pow, Real.sq_sqrt hNreal.le]
  have hib : ‖s (i + 1) - sbar‖ ≤ ‖ζ 0 - u‖ / (ρ₀ * Real.sqrt N) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [div_pow]
    apply (le_div_iff₀ (sq_pos_of_pos hden)).mpr
    rw [hdenSq]
    simpa only [hray0, mul_assoc, mul_comm, mul_left_comm] using hibound
  constructor
  · obtain ⟨j, hj, hjmin⟩ := (Finset.range N).exists_min_image
      (fun i => ‖s (i + 1) - sbar‖) ⟨0, Finset.mem_range.mpr hN⟩
    exact ⟨j, Finset.mem_range.mp hj, fun k hk => hjmin k (Finset.mem_range.mpr hk)⟩
  · intro j _ hjmin
    have hb := (hjmin i hi).trans hib
    rw [hdist] at hb
    refine ⟨hb, (hLip _ (hs j) _ hsbar).trans ?_⟩
    calc
      L * ‖s (j + 1) - sbar‖ ≤ L * (_ / (ρ₀ * Real.sqrt N)) :=
        mul_le_mul_of_nonneg_left hb hL
      _ = _ := by ring

end LVO.PaperRates
