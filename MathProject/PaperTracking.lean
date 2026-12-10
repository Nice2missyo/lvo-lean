import MathProject.PaperValue

/-! Exact pair minimization and convergence on moving compact fibers.
The step space and shift space are independent types. -/
namespace LVO.PaperTracking

open Filter Topology LVO.FixedModel LVO.Theory

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The actual ALM objective, with residual `s = y - a d`. -/
noncomputable def pairObjective (φ : D → ℝ) (a : D → E)
    (ζ : E) (ρ : ℝ) (d : D) (y : E) : ℝ :=
  φ d - inner ℝ ζ (y - a d) + ρ / 2 * ‖y - a d‖ ^ 2

/-- Exact minimization of `(d,y)` implies minimization on its own fiber and
the proximal inequality for the value function. These are conclusions,
not additional assumptions on the ALM iterates. -/
theorem exact_pair_minimizer
    {steps : Set D} {K : Set E} {a : D → E} {φ : D → ℝ} {ν : E → ℝ}
    {ζ : E} {ρ : ℝ} {d : D} {y : E}
    (hd : d ∈ steps) (hy : y ∈ K)
    (hvalue : ∀ s ∈ shifts steps K a, ∃ e ∈ fiber steps K a s,
      ν s = φ e ∧ IsMinOn φ (fiber steps K a s) e)
    (hmin : ∀ e ∈ steps, ∀ z ∈ K,
      pairObjective φ a ζ ρ d y ≤ pairObjective φ a ζ ρ e z) :
    let s := y - a d
    d ∈ fiber steps K a s ∧ IsMinOn φ (fiber steps K a s) d ∧
    ν s = φ d ∧ ∀ t ∈ shifts steps K a,
      ν s - inner ℝ ζ s + ρ / 2 * ‖s‖ ^ 2 ≤
      ν t - inner ℝ ζ t + ρ / 2 * ‖t‖ ^ 2 := by
  dsimp
  have hdf : d ∈ fiber steps K a (y - a d) := ⟨hd, by simpa using hy⟩
  have hown : IsMinOn φ (fiber steps K a (y - a d)) d := by
    intro e he
    have h := hmin e he.1 (a e + (y - a d)) he.2
    simp only [pairObjective, add_sub_cancel_left] at h
    change φ d ≤ φ e
    linarith
  obtain ⟨e, he, hve, hmine⟩ := hvalue (y - a d) ⟨d, hdf⟩
  have hv : ν (y - a d) = φ d := by
    rw [hve]
    exact le_antisymm (hmine hdf) (hown he)
  refine ⟨hdf, hown, hv, ?_⟩
  intro t ht
  obtain ⟨e, he, hve, _⟩ := hvalue t ht
  have h := hmin e he.1 (a e + t) he.2
  simpa only [pairObjective, add_sub_cancel_left, hv, hve] using h

/-- Compactness, limiting feasibility, value convergence, and uniqueness
give step convergence even though the feasible fiber changes at each step.
No quadratic-growth estimate across different fibers is used. -/
theorem tracking_tendsto_of_compact_fibers
    {steps : Set D} {K : Set E} {a : D → E} {φ : D → ℝ}
    {d : ℕ → D} {s : ℕ → E} {sbar : E} {dstar : D}
    (hcompact : IsCompact steps) (hK : IsClosed K) (ha : Continuous a)
    (hφ : ContinuousOn φ steps)
    (hd : ∀ j, d j ∈ fiber steps K a (s j))
    (hs : Tendsto s atTop (𝓝 sbar))
    (hval : Tendsto (fun j => φ (d j)) atTop (𝓝 (φ dstar)))
    (hunique : ∀ e ∈ fiber steps K a sbar, φ e = φ dstar → e = dstar) :
    Tendsto d atTop (𝓝 dstar) := by
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨e, he, ms, hms, hlim⟩ :=
    hcompact.tendsto_subseq (fun j => (hd (ns j)).1)
  have hindex := hns.comp hms.tendsto_atTop
  have hfeas : a e + sbar ∈ K :=
    hK.mem_of_tendsto ((ha.continuousAt.tendsto.comp hlim).add (hs.comp hindex))
      (Eventually.of_forall fun j => (hd (ns (ms j))).2)
  have hφlim : Tendsto (fun j => φ (d (ns (ms j)))) atTop (𝓝 (φ e)) :=
    (hφ e he).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hlim, Eventually.of_forall fun j => (hd (ns (ms j))).1⟩)
  have heq : φ e = φ dstar := tendsto_nhds_unique hφlim (hval.comp hindex)
  exact ⟨ms, by simpa only [Function.comp_def, hunique e ⟨he, hfeas⟩ heq] using hlim⟩

/-- One genuine ALM step gives Fejér descent relative to any solution ray. -/
theorem proximal_alm_fejer_step
    {S : Set E} {f : E → ℝ} {s sbar ζ ζnext u unext : E} {ρ : ℝ}
    (hs : s ∈ S) (hsbar : sbar ∈ S) (hconv : ConvexOn ℝ S f)
    (hρ : 0 ≤ ρ) (hu : IsSubgradient S f sbar unext)
    (hprox : ∀ t ∈ S, f s - inner ℝ ζ s + ρ / 2 * ‖s‖ ^ 2 ≤
      f t - inner ℝ ζ t + ρ / 2 * ‖t‖ ^ 2)
    (hζ : ζ = ζnext + ρ • s) (huray : u = unext + ρ • sbar) :
    ‖ζnext - unext‖ ^ 2 + ρ ^ 2 * ‖s - sbar‖ ^ 2 ≤ ‖ζ - u‖ ^ 2 := by
  have hnext : IsSubgradient S f s ζnext := by
    have heq : ζ - ρ • s = ζnext := by rw [hζ]; module
    simpa only [heq] using proximal_minimizer_subgradient s ζ hρ hprox hconv hs
  have hm := subgradient_graph_monotone hnext hu hs hsbar
  have hcross : 0 ≤ ρ * inner ℝ (ζnext - unext) (s - sbar) :=
    mul_nonneg hρ (by simpa only [real_inner_comm] using hm)
  have heq : ζ - u = (ζnext - unext) + ρ • (s - sbar) := by
    rw [hζ, huray]
    module
  rw [heq, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs]
  nlinarith [sq_abs ρ]

/-- Full convergence from exact pair minimization. Boundary subgradient
existence is derived from convexity and domain Lipschitz continuity; step
convergence is derived on the moving fibers by compactness. -/
theorem exact_alm_convergence [CompleteSpace E]
    {steps : Set D} {K : Set E} {a : D → E} {φ : D → ℝ} {ν : E → ℝ}
    {d : ℕ → D} {y ζ : ℕ → E} {ρ : ℕ → ℝ} {ρ₀ L : ℝ}
    {sbar : E} {dstar : D}
    (hcompact : IsCompact steps) (hK : IsClosed K) (ha : Continuous a)
    (hφ : ContinuousOn φ steps)
    (hvalue : ∀ s ∈ shifts steps K a, ∃ e ∈ fiber steps K a s,
      ν s = φ e ∧ IsMinOn φ (fiber steps K a s) e)
    (hconv : ConvexOn ℝ (shifts steps K a) ν) (hL : 0 ≤ L)
    (hLip : ∀ s ∈ shifts steps K a, ∀ t ∈ shifts steps K a,
      |ν s - ν t| ≤ L * ‖s - t‖)
    (hsbar : sbar ∈ shifts steps K a)
    (hproj : ∀ s ∈ shifts steps K a, 0 ≤ inner ℝ sbar (s - sbar))
    (hstar : ν sbar = φ dstar)
    (hunique : ∀ e ∈ fiber steps K a sbar, φ e = φ dstar → e = dstar)
    (hd : ∀ j, d (j + 1) ∈ steps) (hy : ∀ j, y (j + 1) ∈ K)
    (hmin : ∀ j, ∀ e ∈ steps, ∀ z ∈ K,
      pairObjective φ a (ζ j) (ρ j) (d (j + 1)) (y (j + 1)) ≤
      pairObjective φ a (ζ j) (ρ j) e z)
    (hρ₀ : 0 < ρ₀) (hρ : ∀ j, ρ₀ ≤ ρ j)
    (hupdate : ∀ j, ζ j = ζ (j + 1) + ρ j • (y (j + 1) - a (d (j + 1)))) :
    Tendsto (fun j => y (j + 1) - a (d (j + 1))) atTop (𝓝 sbar) ∧
    Tendsto (fun j => ν (y (j + 1) - a (d (j + 1)))) atTop (𝓝 (ν sbar)) ∧
    Tendsto (fun j => d (j + 1)) atTop (𝓝 dstar) := by
  let s := fun j => y j - a (d j)
  have hp := fun j => exact_pair_minimizer (hd j) (hy j) hvalue (hmin j)
  have hs : ∀ j, s (j + 1) ∈ shifts steps K a := fun j => ⟨d (j + 1), (hp j).1⟩
  obtain ⟨u, hu⟩ := LVO.PaperValue.exists_subgradient_of_convex_lipschitz hconv hL hLip hsbar
  let ray := fun j => u - (∑ i ∈ Finset.range j, ρ i) • sbar
  have hray0 : ray 0 = u := by simp [ray]
  have hrayUpdate : ∀ j, ray j = ray (j + 1) + ρ j • sbar := by
    intro j
    simp only [ray, Finset.sum_range_succ, add_smul]
    module
  have hsNorm := fixed_model_alm_convergence_varying_penalty sbar u hsbar hconv
    hu hproj s ζ ray ρ ρ₀ hρ₀ hρ (fun j => (hp j).2.2.2) hs hupdate hray0 hrayUpdate
  have hslim : Tendsto (fun j => s (j + 1)) atTop (𝓝 sbar) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hsNorm
  have hval : Tendsto (fun j => ν (s (j + 1))) atTop (𝓝 (ν sbar)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun j => by
      simpa only [Real.norm_eq_abs] using hLip _ (hs j) _ hsbar)
      (by simpa using hsNorm.const_mul L)
  refine ⟨hslim, hval, ?_⟩
  apply tracking_tendsto_of_compact_fibers hcompact hK ha hφ
    (fun j => (hp j).1) hslim
  · rw [hstar] at hval
    exact hval.congr' (Eventually.of_forall fun j => (hp j).2.2.1)
  · exact hunique

end LVO.PaperTracking
