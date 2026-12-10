import MathProject.PaperSmoothness

/-! Concrete first-order stationarity from moving trial models.
Unlike the old abstract contradiction helper, the derivative and feasible
set occur in the conclusion and no descent implication is assumed. -/
namespace LVO.PaperStationarity

open Filter Topology

/-- Convex normal cone; for a box this is the usual outward normal cone. -/
def normalCone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : Set E) (x : E) : Set E := {z | ∀ y ∈ X, inner ℝ z (y - x) ≤ 0}

/-- Vanishing model criticality at shrinking radii implies the actual
variational first-order condition. Norm-ball trials suffice, hence the
result also applies to a trust-region box that contains those trials. -/
theorem stationary_of_model_criticality
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} {F : E → ℝ} {A : E →L[ℝ] ℝ} {q : E}
    {x : ℕ → E} {Δ χ : ℕ → ℝ} {model : ℕ → E → ℝ} {C : ℝ}
    (hX : Convex ℝ X) (hx : ∀ j, x j ∈ X)
    (hxlim : Tendsto x atTop (𝓝 q)) (hderiv : HasStrictFDerivAt F A q)
    (hΔpos : ∀ j, 0 < Δ j) (hΔlim : Tendsto Δ atTop (𝓝 0))
    (hχlim : Tendsto χ atTop (𝓝 0)) (hC : 0 ≤ C)
    (htrial : ∀ j d, x j + d ∈ X → ‖d‖ ≤ Δ j →
      F (x j) - model j d ≤ Δ j * χ j)
    (herror : ∀ j d, x j + d ∈ X → ‖d‖ ≤ Δ j →
      |F (x j + d) - model j d| ≤ C * ‖d‖ ^ 2) :
    ∀ y ∈ X, 0 ≤ A (y - q) := by
  intro y hy
  by_contra hn
  have hneg : A (y - q) < 0 := lt_of_not_ge hn
  let v : ℕ → E := fun j => y - x j
  let B : ℕ → ℝ := fun j => 1 + ‖v j‖
  let t : ℕ → ℝ := fun j => Δ j / B j
  let d : ℕ → E := fun j => t j • v j
  have hB : ∀ j, 0 < B j := fun j => by dsimp [B]; positivity
  have ht : ∀ j, 0 < t j := fun j => div_pos (hΔpos j) (hB j)
  have hvlim : Tendsto v atTop (𝓝 (y - q)) := tendsto_const_nhds.sub hxlim
  have hBlim : Tendsto B atTop (𝓝 (1 + ‖y - q‖)) := tendsto_const_nhds.add hvlim.norm
  have htlim : Tendsto t atTop (𝓝 0) := by
    convert hΔlim.div hBlim (by positivity : (1 + ‖y - q‖) ≠ 0) using 1
    simp
  have hdlim : Tendsto d atTop (𝓝 0) := by simpa using htlim.smul hvlim
  have hnorm : ∀ j, ‖d j‖ ≤ Δ j := by
    intro j
    dsimp [d]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ht j)]
    change Δ j / B j * ‖v j‖ ≤ Δ j
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (hB j)).mpr
    have : Δ j * ‖v j‖ ≤ Δ j * B j := by
      dsimp [B]
      nlinarith [hΔpos j]
    exact this
  let ε : ℝ := -A (y - q) / (2 * (1 + ‖y - q‖))
  have hε : 0 < ε := div_pos (neg_pos.mpr hneg) (by positivity)
  have hp : Tendsto (fun j => (x j + d j, x j)) atTop (𝓝 (q, q)) :=
    by simpa using (hxlim.add hdlim).prodMk_nhds hxlim
  have hrem := (hderiv.isLittleO.comp_tendsto hp).bound hε
  have hsmall : ∀ᶠ j in atTop, t j ≤ 1 := htlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)) |>.mono (fun _ h => h.le)
  have hineq : ∀ᶠ j in atTop,
      -A (v j) ≤ B j * χ j + C * Δ j * B j + ε * ‖v j‖ := by
    filter_upwards [hrem, hsmall] with j hj hs
    have hfeas : x j + d j ∈ X :=
      hX.add_smul_sub_mem (hx j) hy ⟨(ht j).le, hs⟩
    have hm := htrial j (d j) hfeas (hnorm j)
    have he := herror j (d j) hfeas (hnorm j)
    have hr : |F (x j + d j) - F (x j) - t j * A (v j)| ≤ ε * (t j * ‖v j‖) := by
      simpa only [Function.comp_def, add_sub_cancel_left, Real.norm_eq_abs,
        d, map_smul, smul_eq_mul, norm_smul, abs_of_pos (ht j)] using hj
    have hen : |F (x j + d j) - model j (d j)| ≤ C * (Δ j) ^ 2 :=
      he.trans (mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (norm_nonneg _) (hΔpos j).le).2 (hnorm j)) hC)
    have htB : t j * B j = Δ j := by dsimp [t]; exact div_mul_cancel₀ _ (ne_of_gt (hB j))
    have hscaled : t j * (-A (v j)) ≤
        t j * (B j * χ j + C * Δ j * B j + ε * ‖v j‖) := by
      calc
        _ ≤ Δ j * χ j + C * (Δ j) ^ 2 + ε * (t j * ‖v j‖) := by
          nlinarith [le_of_abs_le hr, neg_le_of_abs_le hen]
        _ = _ := by rw [← htB]; ring
    exact (mul_le_mul_iff_right₀ (ht j)).mp hscaled
  have hlhs : Tendsto (fun j => -A (v j)) atTop (𝓝 (-A (y - q))) :=
    (A.continuous.tendsto _ |>.comp hvlim).neg
  have hrhs : Tendsto (fun j => B j * χ j + C * Δ j * B j + ε * ‖v j‖)
      atTop (𝓝 (ε * ‖y - q‖)) := by
    simpa using ((hBlim.mul hχlim).add
      ((tendsto_const_nhds.mul hΔlim).mul hBlim)).add (tendsto_const_nhds.mul hvlim.norm)
  have hlimit := le_of_tendsto_of_tendsto hlhs hrhs hineq
  have heps : ε * (2 * (1 + ‖y - q‖)) = -A (y - q) := by
    dsimp [ε]
    exact div_mul_cancel₀ _ (by positivity)
  nlinarith [norm_nonneg (y - q)]

/-- A concrete rejection-endpoint theorem: the model minimum and reduction
definitions, not an arbitrary nonstationarity predicate, imply stationarity. -/
theorem rejection_endpoints_stationary
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {X : Set E} {F : E → ℝ} {grad q : E}
    {x : ℕ → E} {Δ ε χ pred ared : ℕ → ℝ}
    {model : ℕ → E → ℝ} {dtrial : ℕ → E} {C η : ℝ}
    (hX : Convex ℝ X) (hclosed : IsClosed X) (hx : ∀ j, x j ∈ X)
    (hxlim : Tendsto x atTop (𝓝 q))
    (hderiv : HasStrictFDerivAt F (InnerProductSpace.toDual ℝ E grad) q)
    (hΔpos : ∀ j, 0 < Δ j) (hΔlim : Tendsto Δ atTop (𝓝 0))
    (hrelative : Tendsto (fun j => ε j / Δ j) atTop (𝓝 0))
    (hC : 0 < C) (hη0 : 0 < η) (hη1 : η < 1)
    (hbase : ∀ j, model j 0 = F (x j))
    (hzero : ∀ j, model j (dtrial j) ≤ model j 0)
    (hmin : ∀ j d, x j + d ∈ X → ‖d‖ ≤ Δ j → model j (dtrial j) ≤ model j d)
    (hpreddef : ∀ j, pred j = F (x j) - model j (dtrial j))
    (hχdef : ∀ j, pred j = Δ j * χ j)
    (herror : ∀ j d, x j + d ∈ X → ‖d‖ ≤ Δ j →
      |F (x j + d) - model j d| ≤ C * ‖d‖ ^ 2)
    (hgap : ∀ j, |ared j - pred j| ≤ C * (Δ j) ^ 2)
    (hreject : ∀ j, pred j ≤ ε j ∨ ared j < η * pred j) :
    Tendsto χ atTop (𝓝 0) ∧ q ∈ X ∧ -grad ∈ normalCone X q := by
  have hχnonneg : ∀ j, 0 ≤ χ j := by
    intro j
    have hz := hzero j
    rw [hbase j] at hz
    have hp := hpreddef j
    rw [hχdef j] at hp
    nlinarith [hΔpos j]
  have hχlim := LVO.Theory.criticality_from_rejected_trials (n := 1) (C := C)
    hΔpos hχnonneg hη0 hη1 (by simpa using hC) hΔlim hrelative hχdef
    (by simpa using hgap) hreject
  have hfirst := stationary_of_model_criticality hX hx hxlim hderiv hΔpos hΔlim hχlim hC.le
    (fun j d hd hn => by
      have hm := hmin j d hd hn
      have hp := hpreddef j
      rw [hχdef j] at hp
      linarith) herror
  refine ⟨hχlim, hclosed.mem_of_tendsto hxlim (Eventually.of_forall hx), ?_⟩
  intro y hy
  have h := hfirst y hy
  change 0 ≤ inner ℝ grad (y - q) at h
  simpa only [inner_neg_left] using neg_nonpos.mpr h

end LVO.PaperStationarity
