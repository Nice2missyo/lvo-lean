import Mathlib

set_option linter.style.header false

/-! Formal theorem interfaces for the idealized proof chain in `theory.md`.
The analytic and solver facts are explicit hypotheses, as in the paper. -/

namespace LVO.Theory

open Filter Topology

/-- Subgradient inequality for a real-valued convex function, stated explicitly
so the dual-ray argument does not rely on an unexpanded conjugacy interface. -/
def IsSubgradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Set E) (f : E → ℝ) (x u : E) : Prop :=
  ∀ y ∈ S, f x + inner ℝ u (y - x) ≤ f y

/-- Exact minimization of a proximal objective gives its quadratic support
inequality. Convexity is needed to remove the final quadratic remainder and
obtain an ordinary subgradient inequality. -/
theorem proximal_minimizer_quadratic_support
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {f : E → ℝ} (s ζ : E) (ρ : ℝ)
    (hmin : ∀ y ∈ S,
      f s - inner ℝ ζ s + ρ / 2 * ‖s‖ ^ 2 ≤
        f y - inner ℝ ζ y + ρ / 2 * ‖y‖ ^ 2)
    :
    ∀ y ∈ S,
      f s + inner ℝ (ζ - ρ • s) (y - s) ≤
        f y + ρ / 2 * ‖y - s‖ ^ 2 := by
  intro y hy
  have h := hmin y hy
  have hnorm : ‖y‖ ^ 2 = ‖s‖ ^ 2 +
      2 * inner ℝ s (y - s) + ‖y - s‖ ^ 2 := by
    have heq : y = s + (y - s) := by abel
    rw [heq, norm_add_sq_real]
    simp
  rw [hnorm] at h
  have hζ : inner ℝ ζ y = inner ℝ ζ s + inner ℝ ζ (y - s) := by
    calc
      inner ℝ ζ y = inner ℝ ζ (s + (y - s)) := by congr 1; abel
      _ = inner ℝ ζ s + inner ℝ ζ (y - s) := inner_add_right _ _ _
  rw [hζ] at h
  rw [inner_sub_left, inner_smul_left]
  have hstar : (starRingEnd ℝ) ρ = ρ := by simp
  rw [hstar]
  nlinarith [h]

/-- The quadratic remainder in the proximal support inequality disappears
along the segment from `s` to any other feasible point. This is the ordinary
subgradient relation used in the fixed-model ALM proof. -/
theorem proximal_support_to_subgradient
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {f : E → ℝ} {s u : E} {ρ : ℝ}
    (hconv : ConvexOn ℝ S f) (hρ : 0 ≤ ρ)
    (hquad : ∀ y ∈ S,
      f s + inner ℝ u (y - s) ≤ f y + ρ / 2 * ‖y - s‖ ^ 2)
    (hs : s ∈ S) :
    IsSubgradient S f s u := by
  intro y hy
  by_contra hnot
  have hgap : 0 < f s + inner ℝ u (y - s) - f y := by linarith
  have hnorm : 0 ≤ ‖y - s‖ ^ 2 := sq_nonneg ‖y - s‖
  let t : ℝ := min 1 ((f s + inner ℝ u (y - s) - f y) /
    (ρ / 2 * ‖y - s‖ ^ 2 + 1)) / 2
  have htpos : 0 < t := by
    dsimp [t]
    positivity
  have htle : t ≤ 1 := by
    dsimp [t]
    have : 0 ≤ min 1 ((f s + inner ℝ u (y - s) - f y) /
        (ρ / 2 * ‖y - s‖ ^ 2 + 1)) := by positivity
    linarith [min_le_left 1 ((f s + inner ℝ u (y - s) - f y) /
      (ρ / 2 * ‖y - s‖ ^ 2 + 1))]
  have h1t : 0 ≤ 1 - t := by linarith
  have hmix : (1 - t) • s + t • y ∈ S := hconv.1 hs hy h1t (le_of_lt htpos) (by ring)
  have hcv := hconv.2 hs hy h1t (le_of_lt htpos) (by ring)
  have hq := hquad ((1 - t) • s + t • y) hmix
  have hdiff : ((1 - t) • s + t • y) - s = t • (y - s) := by module
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos htpos] at hq
  rw [inner_smul_right] at hq
  have hconvlin : f ((1 - t) • s + t • y) ≤ (1 - t) * f s + t * f y := by
    simpa using hcv
  have hsq : ‖t • (y - s)‖ ^ 2 = t ^ 2 * ‖y - s‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
    ring
  have hdenpos : 0 < ρ / 2 * ‖y - s‖ ^ 2 + 1 := by positivity
  have htgap : t * (ρ / 2 * ‖y - s‖ ^ 2) <
      f s + inner ℝ u (y - s) - f y := by
    dsimp [t]
    have hminle : min 1 ((f s + inner ℝ u (y - s) - f y) /
        (ρ / 2 * ‖y - s‖ ^ 2 + 1)) ≤
        (f s + inner ℝ u (y - s) - f y) /
          (ρ / 2 * ‖y - s‖ ^ 2 + 1) := min_le_right _ _
    have hnumpos : 0 < f s + inner ℝ u (y - s) - f y := hgap
    have hratio : 0 < (f s + inner ℝ u (y - s) - f y) /
        (ρ / 2 * ‖y - s‖ ^ 2 + 1) := div_pos hnumpos hdenpos
    have hsmall : t < (f s + inner ℝ u (y - s) - f y) /
        (ρ / 2 * ‖y - s‖ ^ 2 + 1) := by
      change min 1 ((f s + inner ℝ u (y - s) - f y) /
        (ρ / 2 * ‖y - s‖ ^ 2 + 1)) / 2 < _
      have hml := min_le_right 1 ((f s + inner ℝ u (y - s) - f y) /
        (ρ / 2 * ‖y - s‖ ^ 2 + 1))
      linarith
    have hsmall' : t < (f s + inner ℝ u (y - s) - f y) /
        (ρ / 2 * ‖y - s‖ ^ 2 + 1) := hsmall
    have hmul := (lt_div_iff₀ hdenpos).mp hsmall'
    have hcoef : 0 ≤ ρ / 2 * ‖y - s‖ ^ 2 := by positivity
    nlinarith [hmul, hcoef]
  have hconvlin' : f ((1 - t) • s + t • y) ≤ (1 - t) * f s + t * f y := by
    simpa only [smul_eq_mul] using hconvlin
  have hgapineq : t * (f s + inner ℝ u (y - s) - f y) ≤
      (ρ / 2 * ‖y - s‖ ^ 2) * t ^ 2 := by
    have hsq' : (t * ‖y - s‖) ^ 2 = t ^ 2 * ‖y - s‖ ^ 2 := by ring
    rw [hsq'] at hq
    nlinarith [hq, hconvlin']
  have hstrict := mul_lt_mul_of_pos_left htgap htpos
  nlinarith [hgapineq]

/-- Proximal ALM optimality in its usual subgradient form. The minimizer is
over the fixed feasible set `S`; the step is `s - ζ / ρ` in the quadratic
regularization convention used by the paper. -/
theorem proximal_minimizer_subgradient
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {f : E → ℝ} (s ζ : E) {ρ : ℝ}
    (hρ : 0 ≤ ρ)
    (hmin : ∀ y ∈ S,
      f s - inner ℝ ζ s + ρ / 2 * ‖s‖ ^ 2 ≤
        f y - inner ℝ ζ y + ρ / 2 * ‖y‖ ^ 2)
    (hconv : ConvexOn ℝ S f) (hs : s ∈ S) :
    IsSubgradient S f s (ζ - ρ • s) := by
  apply proximal_support_to_subgradient hconv hρ ?_ hs
  exact proximal_minimizer_quadratic_support s ζ ρ hmin

/-- Subgradients of a convex function are monotone. -/
theorem subgradient_graph_monotone
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {f : E → ℝ} {x y u v : E}
    (hu : IsSubgradient S f x u) (hv : IsSubgradient S f y v)
    (hx : x ∈ S) (hy : y ∈ S) :
    0 ≤ inner ℝ (x - y) (u - v) := by
  have hxy := hu y hy
  have hyx := hv x hx
  have hsum : inner ℝ u (y - x) + inner ℝ v (x - y) ≤ 0 := by
    nlinarith
  have heq : inner ℝ (x - y) (u - v) =
      -(inner ℝ u (y - x) + inner ℝ v (x - y)) := by
    simp only [inner_sub_left, inner_sub_right, real_inner_comm]
    ring_nf
  rw [heq]
  linarith

/-- A subgradient of an `L`-Lipschitz convex function has bounded pairing
with every unit direction whenever a symmetric feasible neighborhood is
available. This is the local estimate used in the paper before taking a
convergent subsequence of relative subgradients. -/
theorem subgradient_directional_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {f : E → ℝ} {x u v : E} {L r : ℝ}
    (hu : IsSubgradient S f x u)
    (hLip : ∀ a b, a ∈ S → b ∈ S → |f a - f b| ≤ L * ‖a - b‖)
    (_hL : 0 ≤ L) (hr : 0 < r) (hx : x ∈ S)
    (hv : ‖v‖ = 1)
    (hplus : x + r • v ∈ S) (hminus : x - r • v ∈ S) :
    |inner ℝ u v| ≤ L := by
  have hplusSub := hu (x + r • v) hplus
  have hminusSub := hu (x - r • v) hminus
  have hplusLip := hLip (x + r • v) x hplus hx
  have hminusLip := hLip (x - r • v) x hminus hx
  have hnormPlus : ‖(x + r • v) - x‖ = r := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    simp [hv]
  have hnormMinus : ‖(x - r • v) - x‖ = r := by
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr]
    simp [hv]
  have hinnerPlus : inner ℝ u (r • v) = r * inner ℝ u v := by
    rw [inner_smul_right]
  have hinnerMinus : inner ℝ u ((-r) • v) = -r * inner ℝ u v := by
    rw [inner_smul_right]
  have hupper : inner ℝ u v ≤ L := by
    have hobj : f (x + r • v) - f x ≤ L * r := by
      have := le_abs_self (f (x + r • v) - f x)
      rw [hnormPlus] at hplusLip
      linarith
    rw [show (x + r • v) - x = r • v by module, hinnerPlus] at hplusSub
    nlinarith [hobj, hr]
  have hlower : -L ≤ inner ℝ u v := by
    have hobj : f (x - r • v) - f x ≤ L * r := by
      have := le_abs_self (f (x - r • v) - f x)
      rw [hnormMinus] at hminusLip
      linarith
    rw [show (x - r • v) - x = -r • v by module, hinnerMinus] at hminusSub
    nlinarith [hobj, hr]
  rw [abs_le]
  exact ⟨hlower, hupper⟩

/-- The graph of the subgradient relation is closed under convergent
sequences when the underlying function is continuous. This justifies passing
the subgradient inequality to the limit after extracting a bounded
subsequence in finite dimension. -/
theorem subgradient_limit
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {f : E → ℝ} {x u : E}
    (hf : Continuous f) (hx : ℕ → E) (hu : ℕ → E)
    (hxt : Tendsto hx atTop (𝓝 x)) (hut : Tendsto hu atTop (𝓝 u))
    (hsub : ∀ n, IsSubgradient S f (hx n) (hu n)) :
    ∀ y ∈ S, f x + inner ℝ u (y - x) ≤ f y := by
  intro y hy
  have hfx : Tendsto (fun n => f (hx n)) atTop (𝓝 (f x)) :=
    hf.continuousAt.tendsto.comp hxt
  have hdiff : Tendsto (fun n => y - hx n) atTop (𝓝 (y - x)) :=
    tendsto_const_nhds.sub hxt
  have hinner : Tendsto (fun n => inner ℝ (hu n) (y - hx n)) atTop
      (𝓝 (inner ℝ u (y - x))) := hut.inner hdiff
  have hsum : Tendsto (fun n => f (hx n) + inner ℝ (hu n) (y - hx n))
      atTop (𝓝 (f x + inner ℝ u (y - x))) := hfx.add hinner
  exact le_of_tendsto' hsum (fun n => hsub n y hy)

/-- In finite dimension, bounded approximate subgradients have a convergent
subsequence, and its limit is a subgradient at the limit point. This packages
the compactness and closed-graph steps used to extend relative subgradients to
boundary points of the feasible shift set. -/
theorem exists_subgradient_of_bounded_approximants
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [ProperSpace E]
    {S : Set E} {f : E → ℝ} {x : E} {C : ℝ}
    (hf : Continuous f) (hx : ℕ → E) (hu : ℕ → E)
    (hxt : Tendsto hx atTop (𝓝 x))
    (hubound : ∀ n, ‖hu n‖ ≤ C)
    (hsub : ∀ n, IsSubgradient S f (hx n) (hu n)) :
    ∃ u, IsSubgradient S f x u := by
  have hcompact : IsCompact (Metric.closedBall (0 : E) C) := isCompact_closedBall _ _
  obtain ⟨u, huBall, φ, hφmono, hφ⟩ := hcompact.tendsto_subseq
    (fun n => show hu n ∈ Metric.closedBall (0 : E) C by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hubound n)
  have hxφ : Tendsto (fun n => hx (φ n)) atTop (𝓝 x) :=
    hxt.comp hφmono.tendsto_atTop
  have huφ : Tendsto (fun n => hu (φ n)) atTop (𝓝 u) := hφ
  refine ⟨u, ?_⟩
  exact subgradient_limit hf (fun n => hx (φ n)) (fun n => hu (φ n))
    hxφ huφ (fun n => hsub (φ n))

/-- One complete fixed-model ALM step: exact proximal minimization gives the
new subgradient, monotonicity against a fixed solution ray gives Fejér
decrease, and the multiplier update transfers it to the previous iterate. -/
theorem fixed_model_alm_step
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {f : E → ℝ} {s sbar dualNext dualPrev ray : E} {ρ : ℝ}
    (hρ : 0 ≤ ρ)
    (hnext : IsSubgradient S f s dualNext)
    (hray : IsSubgradient S f sbar ray)
    (hs : s ∈ S) (hsbar : sbar ∈ S)
    (hupdate : dualPrev = dualNext + ρ • (s - sbar)) :
    ‖dualNext - ray‖ ^ 2 + ρ ^ 2 * ‖s - sbar‖ ^ 2 ≤
      ‖dualPrev - ray‖ ^ 2 := by
  have hmono : 0 ≤ inner ℝ (s - sbar) (dualNext - ray) :=
    subgradient_graph_monotone hnext hray hs hsbar
  have hup : dualPrev - ray = (dualNext - ray) + ρ • (s - sbar) := by
    rw [hupdate]
    module
  rw [hup, norm_add_sq_real]
  have hcross : 0 ≤ inner ℝ (dualNext - ray) (s - sbar) := by
    simpa [real_inner_comm] using hmono
  rw [inner_smul_right]
  have hnorm : ‖ρ • (s - sbar)‖ ^ 2 = ρ ^ 2 * ‖s - sbar‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith [sq_abs ρ]
  rw [hnorm]
  have hprod := mul_nonneg hρ hcross
  nlinarith [sq_nonneg (‖dualNext - ray‖), sq_nonneg (‖s - sbar‖)]

/-- The projection optimality inequality lets one move any subgradient along
the negative projection ray while staying in the subdifferential. -/
theorem subgradient_negative_projection_ray
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {f : E → ℝ} {x u : E}
    (hu : IsSubgradient S f x u)
    (hproj : ∀ y ∈ S, 0 ≤ inner ℝ x (y - x))
    (ρ : ℝ) (hρ : 0 ≤ ρ) :
    IsSubgradient S f x (u - ρ • x) := by
  intro y hy
  have hbase := hu y hy
  have hnormal := hproj y hy
  rw [inner_sub_left, inner_smul_left]
  have hprod := mul_nonneg hρ hnormal
  calc
    f x + (inner ℝ u (y - x) - (starRingEnd ℝ) ρ * inner ℝ x (y - x))
        ≤ f x + inner ℝ u (y - x) := by
          have hstar : (starRingEnd ℝ) ρ = ρ := by simp
          rw [hstar]
          nlinarith
    _ ≤ f y := hbase

/-- Fejér decrease from monotonicity of a subgradient graph. -/
theorem fejer_decrease_of_monotone_graph
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (dualNext dualPrev step : E) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (hupdate : dualPrev = dualNext + ρ • step)
    (hmono : 0 ≤ inner ℝ step dualNext) :
    ‖dualNext‖ ^ 2 + ρ ^ 2 * ‖step‖ ^ 2 ≤ ‖dualPrev‖ ^ 2 := by
  rw [hupdate, norm_add_sq_real]
  have hcross : 0 ≤ inner ℝ dualNext step := by simpa [real_inner_comm] using hmono
  rw [inner_smul_right]
  have hnorm : ‖ρ • step‖ ^ 2 = ρ ^ 2 * ‖step‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith [sq_abs ρ]
  rw [hnorm]
  have hcross' : 0 ≤ ρ * inner ℝ dualNext step := mul_nonneg hρ hcross
  nlinarith [sq_nonneg (‖dualNext‖), sq_nonneg (‖step‖)]

theorem compact_strictConvex_unique_min
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {φ : E → ℝ}
    (hcompact : IsCompact S) (hnonempty : S.Nonempty)
    (hcontinuous : ContinuousOn φ S) (hstrict : StrictConvexOn ℝ S φ) :
    ∃! x : E, x ∈ S ∧ IsMinOn φ S x := by
  obtain ⟨x, hxS, hx⟩ := hcompact.exists_isMinOn hnonempty hcontinuous
  refine ⟨x, ⟨hxS, hx⟩, ?_⟩
  intro y hy
  exact hstrict.eq_of_isMinOn hy.2 hx hy.1 hxS

theorem alm_convergence_from_fejer
    (a e : ℕ → ℝ) (β₀ : ℝ)
    (ha : ∀ j, 0 ≤ a j) (hβ : 0 < β₀)
    (hstep : ∀ j, a (j + 1) + β₀ ^ 2 * e (j + 1) ^ 2 ≤ a j) :
    Tendsto e atTop (𝓝 0) := by
  have htel : ∀ N, β₀ ^ 2 * ∑ j ∈ Finset.range N, e (j + 1) ^ 2 + a N ≤ a 0 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hs := hstep N
      nlinarith
  have hpartial : ∀ N, β₀ ^ 2 * ∑ j ∈ Finset.range N, e (j + 1) ^ 2 ≤ a 0 := by
    intro N
    nlinarith [htel N, ha N]
  have hsum : Summable (fun j => e (j + 1) ^ 2) := by
    refine summable_of_sum_range_le (c := a 0 / β₀ ^ 2)
      (fun j => sq_nonneg (e (j + 1))) ?_
    intro N
    have hb2 : 0 < β₀ ^ 2 := sq_pos_of_pos hβ
    apply (le_div_iff₀ hb2).2
    simpa [mul_comm] using hpartial N
  have hsquare : Tendsto (fun j => e (j + 1) ^ 2) atTop (𝓝 0) :=
    hsum.tendsto_atTop_zero
  have habs : Tendsto (fun j => |e (j + 1)|) atTop (𝓝 0) := by
    simpa [Real.sqrt_sq_eq_abs] using hsquare.sqrt
  have htail : Tendsto (fun j => e (j + 1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [Real.norm_eq_abs] using habs
  exact (Filter.tendsto_add_atTop_iff_nat 1).1 (by simpa [Nat.add_comm] using htail)

/-- Finite-horizon form of the Fejér estimate: among the first `N` inner
iterations there is an iterate with the standard `1 / N` squared-residual
bound. -/
theorem alm_best_iterate_bound
    (a e : ℕ → ℝ) (β₀ : ℝ)
    (ha : ∀ j, 0 ≤ a j) (_hβ : 0 < β₀)
    (hstep : ∀ j, a (j + 1) + β₀ ^ 2 * e (j + 1) ^ 2 ≤ a j)
    {N : ℕ} (hN : 0 < N) :
    ∃ j < N, β₀ ^ 2 * (N : ℝ) * e (j + 1) ^ 2 ≤ a 0 := by
  have htel : ∀ M, β₀ ^ 2 * ∑ j ∈ Finset.range M, e (j + 1) ^ 2 + a M ≤ a 0 := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hs := hstep M
      nlinarith
  have hsum : β₀ ^ 2 * ∑ j ∈ Finset.range N, e (j + 1) ^ 2 ≤ a 0 := by
    nlinarith [htel N, ha N]
  by_contra hnone
  push Not at hnone
  have hstrict : ∀ i ∈ Finset.range N,
      a 0 < β₀ ^ 2 * (N : ℝ) * e (i + 1) ^ 2 := by
    intro i hi
    exact hnone i (Finset.mem_range.mp hi)
  have hsumstrict := Finset.sum_lt_sum_of_nonempty
    (s := Finset.range N) (f := fun _ : ℕ => a 0)
    (g := fun i => β₀ ^ 2 * (N : ℝ) * e (i + 1) ^ 2)
    (by exact ⟨0, Finset.mem_range.mpr hN⟩) hstrict
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsumstrict
  have hNreal : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hsum_scaled := mul_le_mul_of_nonneg_left hsum hNreal
  have hsum_scaled' : β₀ ^ 2 * (N : ℝ) *
      ∑ i ∈ Finset.range N, e (i + 1) ^ 2 ≤ (N : ℝ) * a 0 := by
    nlinarith [hsum_scaled]
  have hsumstrict' : (N : ℝ) * a 0 < β₀ ^ 2 * (N : ℝ) *
      ∑ i ∈ Finset.range N, e (i + 1) ^ 2 := by
    simpa [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm] using hsumstrict
  nlinarith [hsumstrict', hsum_scaled']

/-- Vector-valued finite-horizon ALM estimate. Under the Fejér inequality,
one of the first `N` shifts is within the standard `O(N⁻¹ᐟ²)` distance of
the solution shift. The initial potential is the squared distance to the
dual solution ray. -/
theorem fixed_model_alm_best_shift_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (dual ray shift : ℕ → E) (sbar : E) (ρ : ℕ → ℝ) (ρ₀ : ℝ)
    (hρ₀ : 0 < ρ₀) (hρ : ∀ k, ρ₀ ≤ ρ k)
    (hfejer : ∀ k,
      ‖dual (k + 1) - ray (k + 1)‖ ^ 2 +
        ρ k ^ 2 * ‖shift (k + 1) - sbar‖ ^ 2 ≤
          ‖dual k - ray k‖ ^ 2)
    {N : ℕ} (hN : 0 < N) :
    ∃ j < N, ρ₀ ^ 2 * (N : ℝ) * ‖shift (j + 1) - sbar‖ ^ 2 ≤
      ‖dual 0 - ray 0‖ ^ 2 := by
  have hstep : ∀ k,
      ‖dual (k + 1) - ray (k + 1)‖ ^ 2 +
        ρ₀ ^ 2 * ‖shift (k + 1) - sbar‖ ^ 2 ≤
          ‖dual k - ray k‖ ^ 2 := by
    intro k
    have hρsq : ρ₀ ^ 2 ≤ ρ k ^ 2 := by
      nlinarith [hρ k, le_trans (le_of_lt hρ₀) (hρ k)]
    have hmul := mul_le_mul_of_nonneg_right hρsq
      (sq_nonneg ‖shift (k + 1) - sbar‖)
    nlinarith [hfejer k]
  have h := alm_best_iterate_bound
    (a := fun k => ‖dual k - ray k‖ ^ 2)
    (e := fun k => ‖shift k - sbar‖) ρ₀
    (ha := fun k => sq_nonneg _ ) hρ₀
    (hstep := hstep) hN
  obtain ⟨j, hj, hjbound⟩ := h
  refine ⟨j, hj, ?_⟩
  simpa using hjbound

/-- The value-function Lipschitz estimate transfers the finite-horizon shift
bound to the best-iterate tracking-value bound in the paper. -/
theorem fixed_model_alm_best_tracking_value_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (shift : ℕ → E) (sbar : E) (ρ₀ D L : ℝ)
    (hρ₀ : 0 < ρ₀) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (ν : E → ℝ)
    (hν : ∀ x y, |ν x - ν y| ≤ L * ‖x - y‖)
    {N : ℕ} (hN : 0 < N)
    (hbest : ∃ j < N,
      ρ₀ ^ 2 * (N : ℝ) * ‖shift (j + 1) - sbar‖ ^ 2 ≤ D ^ 2) :
    ∃ j < N, |ν (shift (j + 1)) - ν sbar| ≤
      L * D / (ρ₀ * Real.sqrt (N : ℝ)) := by
  obtain ⟨j, hj, hjbound⟩ := hbest
  refine ⟨j, hj, ?_⟩
  have hNreal : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsqrt : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 hNreal
  have hden : 0 < ρ₀ * Real.sqrt (N : ℝ) := mul_pos hρ₀ hsqrt
  have hsqrtSq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNreal.le
  have herr : ‖shift (j + 1) - sbar‖ ≤
      D / (ρ₀ * Real.sqrt (N : ℝ)) := by
    have hnorm : 0 ≤ ‖shift (j + 1) - sbar‖ := norm_nonneg _
    have hratio : 0 ≤ D / (ρ₀ * Real.sqrt (N : ℝ)) := div_nonneg hD (le_of_lt hden)
    apply (sq_le_sq₀ hnorm hratio).mp
    have hscale : (ρ₀ * Real.sqrt (N : ℝ)) ^ 2 = ρ₀ ^ 2 * (N : ℝ) := by
      rw [mul_pow, hsqrtSq]
    rw [div_pow]
    apply (le_div_iff₀ (sq_pos_of_pos hden)).2
    rw [hscale]
    nlinarith [hjbound]
  have hval := hν (shift (j + 1)) sbar
  calc
    |ν (shift (j + 1)) - ν sbar| ≤ L * ‖shift (j + 1) - sbar‖ := hval
    _ ≤ L * (D / (ρ₀ * Real.sqrt (N : ℝ))) := mul_le_mul_of_nonneg_left herr hL
    _ = L * D / (ρ₀ * Real.sqrt (N : ℝ)) := by ring

/-- Combined fixed-model best-iterate tracking estimate: a Fejér sequence
with penalty bounded below and a Lipschitz value function has an iterate
whose value error is `O(N⁻¹ᐟ²)`. -/
theorem fixed_model_alm_best_tracking_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (dual ray shift : ℕ → E) (sbar : E) (ρ : ℕ → ℝ) (ρ₀ L : ℝ)
    (hρ₀ : 0 < ρ₀) (hρ : ∀ k, ρ₀ ≤ ρ k) (hL : 0 ≤ L)
    (hfejer : ∀ k,
      ‖dual (k + 1) - ray (k + 1)‖ ^ 2 +
        ρ k ^ 2 * ‖shift (k + 1) - sbar‖ ^ 2 ≤
          ‖dual k - ray k‖ ^ 2)
    (ν : E → ℝ)
    (hν : ∀ x y, |ν x - ν y| ≤ L * ‖x - y‖)
    {N : ℕ} (hN : 0 < N) :
    ∃ j < N, |ν (shift (j + 1)) - ν sbar| ≤
      L * ‖dual 0 - ray 0‖ / (ρ₀ * Real.sqrt (N : ℝ)) := by
  apply fixed_model_alm_best_tracking_value_bound shift sbar ρ₀
    ‖dual 0 - ray 0‖ L hρ₀ (norm_nonneg _) hL ν hν hN
  exact fixed_model_alm_best_shift_bound dual ray shift sbar ρ ρ₀
    hρ₀ hρ hfejer hN

/-- Fixed-model ALM Fejér estimates imply convergence of the shift residuals.
The hypotheses below are precisely the estimate supplied by monotonicity of
the conjugate subdifferential together with the dual-ray construction. -/
theorem fixed_model_shift_convergence_from_fejer
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (dual ray shift : ℕ → E) (sbar : E) (ρ : ℕ → ℝ) (ρ₀ : ℝ)
    (hρ₀ : 0 < ρ₀) (hρ : ∀ k, ρ₀ ≤ ρ k)
    (hfejer : ∀ k,
      ‖dual (k + 1) - ray (k + 1)‖ ^ 2 +
        ρ k ^ 2 * ‖shift (k + 1) - sbar‖ ^ 2 ≤
          ‖dual k - ray k‖ ^ 2) :
    Tendsto (fun k => ‖shift (k + 1) - sbar‖) atTop (𝓝 0) := by
  apply alm_convergence_from_fejer
    (a := fun k => ‖dual (k + 1) - ray (k + 1)‖ ^ 2)
    (e := fun k => ‖shift (k + 1) - sbar‖) ρ₀
  · intro k
    positivity
  · exact hρ₀
  · intro k
    have hρk : ρ₀ ^ 2 ≤ ρ (k + 1) ^ 2 := by
      nlinarith [hρ (k + 1), le_trans (le_of_lt hρ₀) (hρ (k + 1))]
    have hmul := mul_le_mul_of_nonneg_right hρk
      (sq_nonneg ‖shift (k + 2) - sbar‖)
    nlinarith [hfejer (k + 1)]

/-- Full fixed-model ALM convergence theorem. At every iteration the exact
proximal subproblem is solved over the same closed convex feasible set, and
the multiplier update uses the fixed solution shift. The shift residuals
converge to zero whenever the penalty parameters have a positive lower bound.
The fixed ray is a subgradient at the solution; it is what handles a
nonzero normal-cone multiplier at a constrained minimizer. -/
theorem fixed_model_alm_convergence
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {f : E → ℝ} (sbar ray : E)
    (hsbar : sbar ∈ S) (hconv : ConvexOn ℝ S f)
    (hray : IsSubgradient S f sbar ray)
    (s dualSeq : ℕ → E) (penalty : ℝ) (hρ : 0 < penalty)
    (hprox : ∀ k, ∀ y ∈ S,
      f (s (k + 1)) - inner ℝ (dualSeq k) (s (k + 1)) +
          penalty / 2 * ‖s (k + 1)‖ ^ 2 ≤
        f y - inner ℝ (dualSeq k) y + penalty / 2 * ‖y‖ ^ 2)
    (hs : ∀ k, s (k + 1) ∈ S)
    (hupdate : ∀ k, dualSeq k = dualSeq (k + 1) +
      penalty • (s (k + 1) - sbar)) :
    Tendsto (fun k => ‖s (k + 1) - sbar‖) atTop (𝓝 0) := by
  let shifted := fun k => dualSeq k - penalty • sbar - ray
  apply fixed_model_shift_convergence_from_fejer
    (dual := shifted) (ray := fun _ => 0) (shift := s)
    (sbar := sbar) (ρ := fun _ => penalty) (ρ₀ := penalty) hρ
    (fun _ => le_of_eq rfl)
  · intro k
    let nextDual := dualSeq k - penalty • s (k + 1)
    have hnext : IsSubgradient S f (s (k + 1)) nextDual := by
      dsimp [nextDual]
      exact proximal_minimizer_subgradient (s (k + 1)) (dualSeq k)
        (le_of_lt hρ) (hprox k) hconv (hs k)
    have hmono : 0 ≤ inner ℝ (s (k + 1) - sbar) (nextDual - ray) :=
      subgradient_graph_monotone hnext hray (hs k) hsbar
    have hdual : shifted k = (nextDual - ray) +
        penalty • (s (k + 1) - sbar) := by
      dsimp [shifted]
      dsimp [nextDual]
      rw [hupdate k]
      module
    have hnextResidual : shifted (k + 1) = nextDual - ray := by
      dsimp [shifted, nextDual]
      rw [hupdate k]
      module
    rw [hdual, hnextResidual]
    simp only [sub_zero]
    rw [norm_add_sq_real]
    have hcross : 0 ≤ inner ℝ (nextDual - ray) (s (k + 1) - sbar) := by
      simpa [real_inner_comm] using hmono
    rw [inner_smul_right]
    have hnorm : ‖penalty • (s (k + 1) - sbar)‖ ^ 2 =
        penalty ^ 2 * ‖s (k + 1) - sbar‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      nlinarith [sq_abs penalty]
    rw [hnorm]
    have hprod := mul_nonneg (le_of_lt hρ) hcross
    nlinarith [sq_nonneg (‖nextDual - ray‖),
      sq_nonneg (‖s (k + 1) - sbar‖)]


/-- Exact ALM convergence with iteration-dependent penalties bounded below.
The dual solution ray is shifted at each iteration by the current penalty;
projection optimality keeps every shifted ray in the solution subgradient. -/
theorem fixed_model_alm_convergence_varying_penalty
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {f : E → ℝ} (sbar ray₀ : E)
    (hsbar : sbar ∈ S) (hconv : ConvexOn ℝ S f)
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
    (hrayUpdate : ∀ k, raySeq k = raySeq (k + 1) + ρ k • sbar) :
    Tendsto (fun k => ‖s (k + 1) - sbar‖) atTop (𝓝 0) := by
  have hray : ∀ k, IsSubgradient S f sbar (raySeq k) := by
    intro k
    induction k with
    | zero => simpa [hray0] using hray₀
    | succ k ih =>
      have heq : raySeq (k + 1) = raySeq k - ρ k • sbar := by
        rw [hrayUpdate k]
        module
      rw [heq]
      exact subgradient_negative_projection_ray ih hproj (ρ k)
        (le_trans (le_of_lt hρ₀) (hρ k))
  apply fixed_model_shift_convergence_from_fejer
    (dual := dualSeq) (ray := raySeq) (shift := s)
    (sbar := sbar) (ρ := ρ) (ρ₀ := ρ₀) hρ₀ hρ
  intro k
  have hnext : IsSubgradient S f (s (k + 1))
      (dualSeq k - ρ k • s (k + 1)) := by
    exact proximal_minimizer_subgradient (s (k + 1)) (dualSeq k)
      (le_trans (le_of_lt hρ₀) (hρ k)) (hprox k) hconv (hs k)
  have hdualNext : dualSeq (k + 1) =
      dualSeq k - ρ k • s (k + 1) := by
    rw [hdual k]
    module
  have hrayNext : raySeq (k + 1) = raySeq k - ρ k • sbar := by
    rw [hrayUpdate k]
    module
  have hmono : 0 ≤ inner ℝ (s (k + 1) - sbar)
      (dualSeq (k + 1) - raySeq (k + 1)) :=
    subgradient_graph_monotone (by simpa [hdualNext] using hnext)
      (hray (k + 1)) (hs k) hsbar
  have hpotential : dualSeq k - raySeq k =
      (dualSeq (k + 1) - raySeq (k + 1)) +
        ρ k • (s (k + 1) - sbar) := by
    rw [hdualNext, hrayNext]
    module
  have hcross : 0 ≤ inner ℝ (dualSeq (k + 1) - raySeq (k + 1))
      (s (k + 1) - sbar) := by
    simpa [real_inner_comm] using hmono
  have hnorm : ‖ρ k • (s (k + 1) - sbar)‖ ^ 2 =
      ρ k ^ 2 * ‖s (k + 1) - sbar‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith [sq_abs (ρ k)]
  have hprod : 0 ≤ ρ k * inner ℝ (dualSeq (k + 1) - raySeq (k + 1))
      (s (k + 1) - sbar) :=
    mul_nonneg (le_trans (le_of_lt hρ₀) (hρ k)) hcross
  calc
    ‖dualSeq (k + 1) - raySeq (k + 1)‖ ^ 2 +
        ρ k ^ 2 * ‖s (k + 1) - sbar‖ ^ 2 ≤
      ‖dualSeq (k + 1) - raySeq (k + 1)‖ ^ 2 +
        2 * (ρ k * inner ℝ (dualSeq (k + 1) - raySeq (k + 1))
          (s (k + 1) - sbar)) +
        ρ k ^ 2 * ‖s (k + 1) - sbar‖ ^ 2 := by linarith
    _ = ‖dualSeq (k + 1) - raySeq (k + 1) +
        ρ k • (s (k + 1) - sbar)‖ ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, hnorm]
    _ = ‖dualSeq k - raySeq k‖ ^ 2 := by rw [← hpotential]


theorem tracking_iterates_converge
    {d : ℕ → ℝ} {dstar μ : ℝ} (hμ : 0 < μ)
    {gap : ℕ → ℝ} (hgap : Tendsto gap atTop (𝓝 0))
    (hgrowth : ∀ j, μ / 2 * (d j - dstar) ^ 2 ≤ gap j) :
    Tendsto d atTop (𝓝 dstar) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  have ht : 0 < μ / 2 * ε ^ 2 := by positivity
  rcases (Metric.tendsto_atTop.1 hgap) _ ht with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro j hj
  have hg : |gap j| < μ / 2 * ε ^ 2 := by
    simpa [dist_eq_norm, Real.norm_eq_abs] using hN j hj
  rw [Real.dist_eq]
  by_contra hnot
  have habs : ε ≤ |d j - dstar| := le_of_not_gt hnot
  have hsquare' : ε ^ 2 ≤ |d j - dstar| ^ 2 :=
    (sq_le_sq₀ (le_of_lt hε) (abs_nonneg _)).2 habs
  have hsquare : ε ^ 2 ≤ (d j - dstar) ^ 2 := by simpa using hsquare'
  have hupper : gap j < μ / 2 * ε ^ 2 := lt_of_le_of_lt (le_abs_self _) hg
  nlinarith [hgrowth j]

/-- Strong quadratic growth converts convergence of objective gaps into
convergence of tracking minimizers in any real normed vector space. -/
theorem tracking_iterates_converge_norm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ → E} {dstar : E} {μ : ℝ} (hμ : 0 < μ)
    {gap : ℕ → ℝ} (hgap : Tendsto gap atTop (𝓝 0))
    (hgrowth : ∀ j, μ / 2 * ‖d j - dstar‖ ^ 2 ≤ gap j) :
    Tendsto d atTop (𝓝 dstar) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  have ht : 0 < μ / 2 * ε ^ 2 := by positivity
  rcases (Metric.tendsto_atTop.1 hgap) _ ht with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro j hj
  have hg : |gap j| < μ / 2 * ε ^ 2 := by
    simpa [dist_eq_norm, Real.norm_eq_abs] using hN j hj
  have hdist : ‖d j - dstar‖ < ε := by
    by_contra hnot
    have habs : ε ≤ ‖d j - dstar‖ := le_of_not_gt hnot
    have hsquare : ε ^ 2 ≤ ‖d j - dstar‖ ^ 2 := by nlinarith
    have hupper : gap j < μ / 2 * ε ^ 2 := lt_of_le_of_lt (le_abs_self _) hg
    nlinarith [hgrowth j]
  simpa [dist_eq_norm] using hdist

theorem shifted_solution_is_violation_minimizer
    {D : Set ℝ} {vk : ℝ → ℝ} {σbar : ℝ} {dk : ℝ}
    (hlower : ∀ d ∈ D, σbar ≤ vk d)
    (hdk : dk ∈ D) (hupper : vk dk ≤ σbar) :
    vk dk = σbar ∧ ∀ d ∈ D, vk dk ≤ vk d := by
  have heq : vk dk = σbar := le_antisymm hupper (hlower dk hdk)
  exact ⟨heq, fun d hd => heq.symm ▸ hlower d hd⟩

theorem exact_prediction_identity
    {v0 vmin vkdk Δ χ pred : ℝ} (hΔ : 0 < Δ)
    (hmin : vkdk = vmin) (hχ : χ = (v0 - vmin) / Δ)
    (hpred : pred = v0 - vkdk) : pred = Δ * χ := by
  rw [hpred, hmin, hχ]
  field_simp

theorem model_error_consistency {pred ared Δ C n : ℝ} (hΔ : 0 < Δ)
    (herr : |ared - pred| ≤ n * C * Δ ^ 2) :
    |ared - pred| / Δ ≤ n * C * Δ := by
  rw [div_le_iff₀ hΔ]
  nlinarith

theorem restoration_acceptance {pred ared Δ C n α η : ℝ}
    (hΔ : 0 < Δ) (hα : 0 < α) (hη1 : η ≤ 1)
    (hpred : α * Δ ≤ pred)
    (herr : |ared - pred| ≤ n * C * Δ ^ 2)
    (hsmall : Δ ≤ (1 - η) * α / (n * C))
    (hden : 0 < n * C) : η * pred ≤ ared := by
  have hp : 0 < pred := lt_of_lt_of_le (mul_pos hα hΔ) hpred
  have hlow : pred - n * C * Δ ^ 2 ≤ ared := by
    linarith [neg_le_of_abs_le herr]
  have h1 : n * C * Δ ≤ (1 - η) * α := by
    have := (le_div_iff₀ hden).mp hsmall
    nlinarith
  have hq : n * C * Δ ^ 2 ≤ (1 - η) * pred := by
    calc
      n * C * Δ ^ 2 = (n * C * Δ) * Δ := by ring
      _ ≤ ((1 - η) * α) * Δ := mul_le_mul_of_nonneg_right h1 (le_of_lt hΔ)
      _ ≤ (1 - η) * pred := by nlinarith
  linarith

theorem rejection_radius_limit {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {Δ : ℕ → ℝ} (hrec : ∀ k, Δ (k + 1) = γ * Δ k) (hinit : Δ 0 = 1) :
    Tendsto Δ atTop (𝓝 0) := by
  have heq : ∀ k, Δ k = γ ^ k := by
    intro k
    induction k with
    | zero => simp [hinit]
    | succ k ih => rw [hrec, ih, pow_succ]; ring
  have hp : Tendsto (fun k : ℕ => γ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hγ0) hγ1
  exact hp.congr' (Filter.Eventually.of_forall (fun k => (heq k).symm))

theorem rejection_blocks_radius_limit
    {γ Δmax : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (_hmax : 0 ≤ Δmax)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {Δ : ℕ → ℝ} (hΔnonneg : ∀ l, 0 ≤ Δ l)
    (hbound : ∀ l, Δ l ≤ γ ^ (N l) * Δmax) :
    Tendsto Δ atTop (𝓝 0) := by
  have hp : Tendsto (fun q : ℕ => γ ^ q) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hγ0) hγ1
  have hupper : Tendsto (fun l => γ ^ (N l) * Δmax) atTop (𝓝 0) := by
    simpa using (hp.comp hN).mul_const Δmax
  exact squeeze_zero' (Filter.Eventually.of_forall hΔnonneg)
    (Filter.Eventually.of_forall hbound) hupper

/-- Radius decay with the exact exponent generated by a block of `N` rejected
trials: the endpoint follows `N - 1` radius contractions. -/
theorem rejection_blocks_radius_limit_exact
    {γ Δmax : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (_hmax : 0 ≤ Δmax)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {Δ : ℕ → ℝ} (hΔnonneg : ∀ l, 0 ≤ Δ l)
    (hbound : ∀ l, Δ l ≤ γ ^ (N l - 1) * Δmax) :
    Tendsto Δ atTop (𝓝 0) := by
  have hNm1 : Tendsto (fun l => N l - 1) atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp hN
  have hp : Tendsto (fun q : ℕ => γ ^ q) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hγ0) hγ1
  have hupper : Tendsto (fun l => γ ^ (N l - 1) * Δmax) atTop (𝓝 0) := by
    simpa using (hp.comp hNm1).mul_const Δmax
  exact squeeze_zero' (Filter.Eventually.of_forall hΔnonneg)
    (Filter.Eventually.of_forall hbound) hupper

theorem criticality_limit {χ : ℕ → ℝ} (hχ : ∀ k, 0 ≤ χ k)
    (hbound : Tendsto χ atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ k in atTop, χ k < ε := by
  intro ε hε
  rcases (Metric.tendsto_atTop.1 hbound) ε hε with ⟨N, hN⟩
  filter_upwards [eventually_ge_atTop N] with k hk
  simpa [dist_eq_norm, abs_of_nonneg (hχ k)] using hN k hk

theorem criticality_from_rejected_trials
    {Δ ε χ pred ared : ℕ → ℝ} {n C η : ℝ}
    (hΔpos : ∀ k, 0 < Δ k) (hχnonneg : ∀ k, 0 ≤ χ k)
    (hη0 : 0 < η) (hη1 : η < 1) (hnC : 0 < n * C)
    (hΔzero : Tendsto Δ atTop (𝓝 0))
    (hrelative : Tendsto (fun k => ε k / Δ k) atTop (𝓝 0))
    (hpred : ∀ k, pred k = Δ k * χ k)
    (herror : ∀ k, |ared k - pred k| ≤ n * C * (Δ k) ^ 2)
    (hrejected : ∀ k, pred k ≤ ε k ∨ ared k < η * pred k) :
    Tendsto χ atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.2
  intro δ hδ
  have hthreshold : 0 < (1 - η) * δ / (n * C) := by positivity
  rcases (Metric.tendsto_atTop.1 hΔzero) _ hthreshold with ⟨NΔ, hNΔ⟩
  rcases (Metric.tendsto_atTop.1 hrelative) (δ / 2) (by positivity) with ⟨Nε, hNε⟩
  refine ⟨max NΔ Nε, ?_⟩
  intro k hk
  have hkΔ : NΔ ≤ k := le_trans (le_max_left _ _) hk
  have hkε : Nε ≤ k := le_trans (le_max_right _ _) hk
  have hsmall : Δ k < (1 - η) * δ / (n * C) := by
    simpa [dist_eq_norm, Real.norm_eq_abs, abs_of_pos (hΔpos k)] using hNΔ k hkΔ
  have hratio : |ε k / Δ k| < δ / 2 := by
    rw [abs_div]
    simpa [dist_eq_norm, Real.norm_eq_abs] using hNε k hkε
  rw [dist_eq_norm, Real.norm_eq_abs, sub_zero, abs_of_nonneg (hχnonneg k)]
  by_contra hnot
  have hχδ : δ ≤ χ k := le_of_not_gt hnot
  have hpredδ : δ * Δ k ≤ pred k := by
    rw [hpred k]
    nlinarith [hΔpos k]
  have hεpred : ε k < pred k := by
    have hratio' : ε k / Δ k < δ / 2 := lt_of_le_of_lt (le_abs_self _) hratio
    have := (div_lt_iff₀ (hΔpos k)).mp hratio'
    have hhalf : δ / 2 * Δ k < δ * Δ k := by
      nlinarith [mul_pos hδ (hΔpos k)]
    exact this.trans (hhalf.trans_le hpredδ)
  have haccept : η * pred k ≤ ared k :=
    restoration_acceptance (hΔpos k) hδ (le_of_lt hη1) hpredδ
      (herror k) (le_of_lt hsmall) hnC
  rcases hrejected k with hp | ha
  · nlinarith [mul_pos hδ (hΔpos k)]
  · linarith

/-- The same rejection argument restricted to endpoints of long rejection
blocks.  The endpoint selector is required to tend to infinity so that the
relative tolerance hypothesis remains applicable on the selected trials. -/
theorem criticality_from_rejection_block_endpoints
    {b : ℕ → ℕ} {Δ ε χ pred ared : ℕ → ℝ} {n C η : ℝ}
    (hb : Tendsto b atTop atTop)
    (hΔpos : ∀ j, 0 < Δ (b j)) (hχnonneg : ∀ j, 0 ≤ χ (b j))
    (hη0 : 0 < η) (hη1 : η < 1) (hnC : 0 < n * C)
    (hΔzero : Tendsto (fun j => Δ (b j)) atTop (𝓝 0))
    (hrelative : Tendsto (fun k => ε k / Δ k) atTop (𝓝 0))
    (hpred : ∀ j, pred (b j) = Δ (b j) * χ (b j))
    (herror : ∀ j, |ared (b j) - pred (b j)| ≤ n * C * (Δ (b j)) ^ 2)
    (hrejected : ∀ j, pred (b j) ≤ ε (b j) ∨ ared (b j) < η * pred (b j)) :
    Tendsto (fun j => χ (b j)) atTop (𝓝 0) := by
  have hΔzero' : Tendsto (fun j => Δ (b j)) atTop (𝓝 0) := hΔzero
  have hrelative' : Tendsto (fun j => ε (b j) / Δ (b j)) atTop (𝓝 0) :=
    hrelative.comp hb
  apply Metric.tendsto_atTop.2
  intro δ hδ
  have hthreshold : 0 < (1 - η) * δ / (n * C) := by positivity
  rcases (Metric.tendsto_atTop.1 hΔzero') _ hthreshold with ⟨NΔ, hNΔ⟩
  rcases (Metric.tendsto_atTop.1 hrelative') (δ / 2) (by positivity) with ⟨Nε, hNε⟩
  refine ⟨max NΔ Nε, ?_⟩
  intro j hj
  have hjΔ : NΔ ≤ j := le_trans (le_max_left _ _) hj
  have hjε : Nε ≤ j := le_trans (le_max_right _ _) hj
  have hsmall : Δ (b j) < (1 - η) * δ / (n * C) := by
    simpa [dist_eq_norm, Real.norm_eq_abs, abs_of_pos (hΔpos j)] using hNΔ j hjΔ
  have hratio : |ε (b j) / Δ (b j)| < δ / 2 := by
    rw [abs_div]
    simpa [dist_eq_norm, Real.norm_eq_abs] using hNε j hjε
  rw [dist_eq_norm, Real.norm_eq_abs, sub_zero,
    abs_of_nonneg (hχnonneg j)]
  by_contra hnot
  have hχδ : δ ≤ χ (b j) := le_of_not_gt hnot
  have hpredδ : δ * Δ (b j) ≤ pred (b j) := by
    rw [hpred j]
    nlinarith [hΔpos j]
  have hεpred : ε (b j) < pred (b j) := by
    have hratio' : ε (b j) / Δ (b j) < δ / 2 :=
      lt_of_le_of_lt (le_abs_self _) hratio
    have hmul := (div_lt_iff₀ (hΔpos j)).mp hratio'
    have hhalf : δ / 2 * Δ (b j) < δ * Δ (b j) := by
      nlinarith [mul_pos hδ (hΔpos j)]
    exact hmul.trans (hhalf.trans_le hpredδ)
  have haccept : η * pred (b j) ≤ ared (b j) :=
    restoration_acceptance (hΔpos j) hδ (le_of_lt hη1) hpredδ
      (herror j) (le_of_lt hsmall) hnC
  rcases hrejected j with hp | ha
  · nlinarith [mul_pos hδ (hΔpos j)]
  · linarith

/- If a limit point were nonstationary, the descent-direction argument in the
   proof of Theorem 2 supplies a uniform positive lower bound on criticality.
   This theorem is the exact contradiction step used there. -/
theorem clarke_stationarity_of_criticality
    {χ : ℕ → ℝ} (hχ_nonneg : ∀ k, 0 ≤ χ k)
    (hχ_zero : Tendsto χ atTop (𝓝 0))
    (nonstationary : Prop)
    (hdescent : nonstationary →
      ∃ γ > 0, ∀ᶠ k in atTop, γ ≤ χ k) :
    ¬ nonstationary := by
  intro hns
  obtain ⟨γ, hγ, hγχ⟩ := hdescent hns
  rcases (Metric.tendsto_atTop.1 hχ_zero) (γ / 2) (by positivity) with ⟨N, hN⟩
  obtain ⟨k, hk, hNk⟩ := (hγχ.and (eventually_ge_atTop N)).exists
  have hsmall : χ k < γ / 2 := by
    simpa [dist_eq_norm, abs_of_nonneg (hχ_nonneg k)] using hN k hNk
  linarith

/-- A feasible trial direction with uniform true violation decrease forces a
uniform lower bound on model criticality, provided both model errors are
quadratic in the trust-region radius. This is the quantitative contradiction
step in the rejection-stationarity proof. -/
theorem criticality_lower_bound_of_feasible_descent
    {Θ0 Θtrial M0 Mtrial Δ C n γ : ℝ}
    (hΔ : 0 < Δ) (hγ : 0 < γ)
    (hbaseErr : |M0 - Θ0| ≤ C * n * Δ ^ 2)
    (htrialErr : |Mtrial - Θtrial| ≤ C * n * Δ ^ 2)
    (hdecrease : Θtrial ≤ Θ0 - 2 * γ * Δ)
    (hsmall : 4 * C * n * Δ ≤ γ)
    {χ : ℝ} (hχ : χ = (M0 - Mtrial) / Δ) :
    γ ≤ χ := by
  have hbase : Θ0 ≤ M0 + C * n * Δ ^ 2 := by
    rcases abs_le.mp hbaseErr with ⟨hlo, hhi⟩
    linarith
  have htrial : Mtrial ≤ Θtrial + C * n * Δ ^ 2 := by
    rcases abs_le.mp htrialErr with ⟨hlo, hhi⟩
    linarith
  have hpred : γ * Δ ≤ M0 - Mtrial := by
    nlinarith [hdecrease, hbase, htrial, hsmall]
  rw [hχ]
  exact (le_div_iff₀ hΔ).2 hpred

/-- A negative directional derivative produces a strictly decreasing feasible
trial along any locally feasible ray. For a box, the componentwise tangent
condition is used to establish `hfeasible`; this lemma supplies the analytic
part of the nonstationarity-to-descent argument. -/
theorem negative_derivative_gives_feasible_descent
    {ψ : ℝ → ℝ} {d : ℝ} {feasible : ℝ → Prop}
    (hderiv : HasDerivAt ψ d 0) (hd : d < 0)
    (hfeasible : ∀ᶠ t in 𝓝[>] (0 : ℝ), feasible t) :
    ∃ t > 0, feasible t ∧ ψ t < ψ 0 := by
  have hslope := hderiv.tendsto_slope_zero_right
  have hnegative : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * (ψ (0 + t) - ψ 0) < 0 :=
    hslope.eventually (Iio_mem_nhds hd)
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ht
  obtain ⟨t, ⟨hdec, hfeas⟩, htpos⟩ :=
    ((hnegative.and hfeasible).and hpos).exists
  refine ⟨t, htpos, hfeas, ?_⟩
  have hinv : 0 < t⁻¹ := inv_pos.mpr htpos
  have hdiff : ψ t - ψ 0 < 0 := by
    have hmul : t⁻¹ * (ψ t - ψ 0) < 0 := by simpa using hdec
    rcases (mul_neg_iff.mp hmul) with ⟨_, hneg⟩ | ⟨hneg, _⟩
    · exact hneg
    · linarith
  linarith

/-- In one coordinate, failure of the box first-order sign conditions gives
an explicit feasible axis direction with negative directional derivative.
The result includes a whole positive interval of feasible step lengths. -/
theorem scalar_box_nonstationary_direction
    {lo x hi d : ℝ}
    (hns : (lo < x ∧ x < hi ∧ d ≠ 0) ∨
      (x = lo ∧ lo < hi ∧ d < 0) ∨
      (x = hi ∧ lo < hi ∧ 0 < d)) :
    ∃ w ε : ℝ, d * w < 0 ∧ 0 < ε ∧
      ∀ t, 0 < t → t < ε → lo ≤ x + t * w ∧ x + t * w ≤ hi := by
  rcases hns with ⟨hlox, hxhi, hd⟩ | ⟨rfl, hlohi, hd⟩ | ⟨rfl, hlohi, hd⟩
  · by_cases hdneg : d < 0
    · refine ⟨1, hi - x, ?_, ?_, ?_⟩
      · nlinarith
      · linarith
      · intro t ht htε
        constructor <;> nlinarith
    · have hdpos : 0 < d := lt_of_le_of_ne (le_of_not_gt hdneg) (Ne.symm hd)
      refine ⟨-1, x - lo, ?_, ?_, ?_⟩
      · nlinarith
      · linarith
      · intro t ht htε
        constructor <;> nlinarith
  · refine ⟨1, hi - x, ?_, ?_, ?_⟩
    · nlinarith
    · linarith
    · intro t ht htε
      constructor <;> nlinarith
  · refine ⟨-1, x - lo, ?_, ?_, ?_⟩
    · nlinarith
    · linarith
    · intro t ht htε
      constructor <;> nlinarith

/-- Scalar box theorem with the analytic descent conclusion. `hderiv` is the
chain-rule derivative of the objective along each axis ray; combining it with
the explicit box tangent direction above yields a feasible strict descent
trial from every point violating the box first-order sign conditions. -/
theorem scalar_box_nonstationary_strict_descent
    {lo x hi d : ℝ} {F : ℝ → ℝ}
    (hns : (lo < x ∧ x < hi ∧ d ≠ 0) ∨
      (x = lo ∧ lo < hi ∧ d < 0) ∨
      (x = hi ∧ lo < hi ∧ 0 < d))
    (hderiv : ∀ w, HasDerivAt (fun t => F (x + t * w)) (d * w) 0) :
    ∃ w t, 0 < t ∧ lo ≤ x + t * w ∧ x + t * w ≤ hi ∧
      F (x + t * w) < F x := by
  obtain ⟨w, ε, hneg, hε, hbox⟩ := scalar_box_nonstationary_direction hns
  have hfeasible : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      lo ≤ x + t * w ∧ x + t * w ≤ hi := by
    filter_upwards [Ioo_mem_nhdsGT hε] with t ht
    exact hbox t ht.1 ht.2
  have hdec := negative_derivative_gives_feasible_descent (hderiv w) hneg hfeasible
  obtain ⟨t, ht, hbox_t, hFt⟩ := hdec
  exact ⟨w, t, ht, hbox_t.1, hbox_t.2, by simpa using hFt⟩

/-- Product-box version of the nonstationary descent argument. If one
coordinate violates its box first-order sign condition, changing only that
coordinate gives a feasible strict descent point. This is the geometric
step needed for box-constrained stationarity in finite dimensions. -/
theorem pi_box_nonstationary_strict_descent
    {ι : Type*} [DecidableEq ι]
    {lo hi x grad : ι → ℝ} {F : (ι → ℝ) → ℝ}
    (hx : ∀ i, lo i ≤ x i ∧ x i ≤ hi i)
    (hns : ∃ i, (lo i < x i ∧ x i < hi i ∧ grad i ≠ 0) ∨
      (x i = lo i ∧ lo i < hi i ∧ grad i < 0) ∨
      (x i = hi i ∧ lo i < hi i ∧ 0 < grad i))
    (hderiv : ∀ i w, HasDerivAt
      (fun t => F (fun j => if j = i then x i + t * w else x j))
      (grad i * w) 0) :
    ∃ i w t, 0 < t ∧ (∀ j, lo j ≤ (if j = i then x i + t * w else x j) ∧
      (if j = i then x i + t * w else x j) ≤ hi j) ∧
      F (fun j => if j = i then x i + t * w else x j) < F x := by
  obtain ⟨i, hcoord⟩ := hns
  let axis := fun z : ℝ => fun j => if j = i then z else x j
  let Faxis := fun z : ℝ => F (axis z)
  have haxisderiv : ∀ w, HasDerivAt (fun t => Faxis (x i + t * w))
      (grad i * w) 0 := by
    intro w
    simpa [Faxis, axis] using hderiv i w
  obtain ⟨w, t, ht, hcoordLo, hcoordHi, hdecrease⟩ :=
    scalar_box_nonstationary_strict_descent hcoord haxisderiv
  have hbox : ∀ j, lo j ≤ (if j = i then x i + t * w else x j) ∧
      (if j = i then x i + t * w else x j) ≤ hi j := by
    intro j
    by_cases hji : j = i
    · subst j
      simpa using ⟨hcoordLo, hcoordHi⟩
    · simpa [hji] using hx j
  have haxis0 : axis (x i) = x := by
    funext j
    by_cases hji : j = i <;> simp [axis, hji]
  have hdecrease' : F (axis (x i + t * w)) < F (axis (x i)) := hdecrease
  refine ⟨i, w, t, ht, hbox, ?_⟩
  simpa [axis, haxis0] using hdecrease'

/-- Pointwise version: if every sufficiently late endpoint admits a feasible
trial with a uniform true decrease and a quadratic model error, criticality is
bounded away from zero on that tail. -/
theorem eventual_criticality_lower_bound_of_descent
    {χ Δ : ℕ → ℝ} {Θ0 Θtrial M0 Mtrial C n γ : ℕ → ℝ}
    (hΔ : ∀ k, 0 < Δ k)
    (hbaseErr : ∀ᶠ k in atTop, |M0 k - Θ0 k| ≤ C k * n k * (Δ k) ^ 2)
    (htrialErr : ∀ᶠ k in atTop, |Mtrial k - Θtrial k| ≤ C k * n k * (Δ k) ^ 2)
    (hdecrease : ∀ᶠ k in atTop, Θtrial k ≤ Θ0 k - 2 * γ k * Δ k)
    (hsmall : ∀ᶠ k in atTop, 4 * C k * n k * Δ k ≤ γ k)
    (hγ : ∀ᶠ k in atTop, 0 < γ k)
    (hχ : ∀ k, χ k = (M0 k - Mtrial k) / Δ k) :
    ∀ᶠ k in atTop, γ k ≤ χ k := by
  filter_upwards [hbaseErr, htrialErr, hdecrease, hsmall, hγ]
    with k hb ht hd hs hg
  have hpoint := criticality_lower_bound_of_feasible_descent (hΔ k) hg hb ht
    hd hs (hχ k)
  exact hpoint

theorem idealized_stationarity_chain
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
  have hχzero := criticality_from_rejected_trials hΔpos hχnonneg hη0 hη1 hnC
    hΔzero hrelative hpred herror hrejected
  exact clarke_stationarity_of_criticality hχnonneg hχzero nonstationary hdescent

end LVO.Theory
