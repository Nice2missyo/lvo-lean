import MathProject.ALMModel
import MathProject.Rejection

/-! Theorem 1, including the separate, conditional finite stopping claim. -/
noncomputable section
namespace LVO.Paper
open PaperModel PaperGeometry FixedModel PaperTracking Theory Filter Topology

variable {ι ε γ β : Type} [Fintype ι] [Fintype ε] [Fintype γ] [Fintype β]
  {X : Box ι}

structure Inner (m : Model ι ε γ) (Y : Box ι) (f : Vec ι → ℝ) where
  d : ℕ → Vec ι
  y : ℕ → Vec (ε ⊕ γ)
  ζ : ℕ → Vec (ε ⊕ γ)
  ρ : ℕ → ℝ
  primal : ∀ j, d (j+1) ∈ Y.carrier
  cone : ∀ j, y (j+1) ∈ constraintCone
  exact_pair : ∀ j, ∀ e ∈ Y.carrier, ∀ z ∈ constraintCone,
    pairObjective f m.affine (ζ j) (ρ j) (d (j+1)) (y (j+1)) ≤
    pairObjective f m.affine (ζ j) (ρ j) e z
  update : ∀ j, ζ (j+1) = ζ j - ρ j • (y (j+1) - m.affine (d (j+1)))

namespace Inner
variable {m : Model ι ε γ} {Y : Box ι} {f : Vec ι → ℝ} (I : Inner m Y f)

def shift (j : ℕ) := I.y j - m.affine (I.d j)

def dual (s : Vec (ε ⊕ γ)) := {u | IsSubgradient (m.S Y) (m.value Y f) s u}

theorem fixed_convergence (hf : StrictConvexOn ℝ Set.univ f)
    (hρ₀ : 0 < I.ρ 0) (hρ : ∀ j, I.ρ 0 ≤ I.ρ j) :
    ∃ s ∈ m.S Y, (∀ t ∈ m.S Y, ‖s‖ ≤ ‖t‖) ∧
    ∃ e ∈ m.F Y s, IsMinOn f (m.F Y s) e ∧
      (∀ z ∈ m.F Y s, f z = f e → z = e) ∧ IsMinOn m.val Y.carrier e ∧
      Tendsto I.shift atTop (𝓝 s) ∧ Tendsto (fun j => I.d (j+1)) atTop (𝓝 e) ∧
      ∀ N : ℕ, 0 < N → ∃ j < N,
        (∀ i < N, ‖I.shift (j+1) - s‖ ≤ ‖I.shift (i+1) - s‖) ∧
        ‖I.shift (j+1) - s‖ ≤ Metric.infDist (I.ζ 0) (dual (m := m) (Y := Y) (f := f) s) /
          (I.ρ 0 * Real.sqrt N) := by
  have hne : Y.carrier.Nonempty := ⟨_, I.primal 0⟩
  obtain ⟨s,⟨hs,hleast,hproj⟩,_⟩ := (m.geometry Y hne).2.2.2
  have hc := hf.convexOn
  have hval := m.attained Y hc
  have hcont := hc.locallyLipschitz.continuous.continuousOn (s := Y.carrier)
  obtain ⟨e,⟨he,hemin⟩,hu⟩ := tracking_solution_unique Y.compact Y.convex
    Model.cone_closed Model.cone_convex m.linear m.offset hcont
    (hf.subset (Set.subset_univ _) Y.convex) hs
  have heq : m.value Y f s = f e := by
    obtain ⟨z,hz,hv,hm⟩ := hval s hs
    exact hv.trans (le_antisymm (hm he) (hemin hz))
  have huniq (z) (hz : z ∈ m.F Y s) (h : f z = f e) : z = e := by
    apply hu z
    exact ⟨hz,fun x hx => show f z ≤ f x from h.le.trans (hemin hx)⟩
  have hmodel : IsMinOn m.val Y.carrier e := by
    have ha : m.affine = fun d => stack (m.h + m.B d) (m.g + m.C d) :=
      funext m.affine_eq
    change ∀ t ∈ shifts Y.carrier constraintCone m.affine, ‖s‖ ≤ ‖t‖ at hleast
    change e ∈ fiber Y.carrier constraintCone m.affine s at he
    rw [ha] at hleast he
    exact (least_shift_violation_minimum (fun d => m.h + m.B d)
      (fun d => m.g + m.C d) hleast he).2
  have hconv := m.value_convex Y hne hc
  obtain ⟨L,hL,hlip⟩ := m.value_lipschitz Y hc
  have hup (j) : I.ζ j = I.ζ (j+1) + I.ρ j • I.shift (j+1) := by
    rw [I.update, shift, sub_add_cancel]
  have hA : Continuous m.affine := continuous_const.add m.linear.continuous
  obtain ⟨hshift,_,hd⟩ := exact_alm_convergence Y.compact Model.cone_closed hA
    hcont hval hconv hL hlip hs hproj heq huniq I.primal I.cone I.exact_pair hρ₀ hρ hup
  refine ⟨s,hs,hleast,e,he,hemin,huniq,hmodel,(tendsto_add_atTop_iff_nat 1).mp hshift,hd,?_⟩
  intro N hN
  have hp (j) := exact_pair_minimizer (I.primal j) (I.cone j) hval (I.exact_pair j)
  obtain ⟨⟨j,hj,hbest⟩,hrate⟩ := PaperRates.exact_alm_best_rates hconv hL hlip hs hproj
    I.shift I.ζ I.ρ hρ₀ hρ (fun j => ⟨_,(hp j).1⟩) (fun j => (hp j).2.2.2) hup hN
  exact ⟨j,hj,hbest,(hrate j hj hbest).1⟩

end Inner

/-- All four parts, for the clipped box, affine residuals and regularized
weighted objective at a fixed outer iteration. Index j represents i = j+1. -/
theorem alm_convergence (P : Constraints X ε γ) (T : Tracking X β)
    {q : Vec ι} {δ : ℝ} (hδ : 0 < δ)
    (I : Inner (P.model q) (X.trust q δ) (T.model q))
    (hρ₀ : 0 < I.ρ 0) (hρ : ∀ j, I.ρ 0 ≤ I.ρ j) :
    let m := P.model q
    let Y := X.trust q δ
    let f := T.model q
    (∃ s ∈ m.S Y, (∀ t ∈ m.S Y, ‖s‖ ≤ ‖t‖) ∧
      ∃ e ∈ m.F Y s, IsMinOn f (m.F Y s) e ∧
        (∀ z ∈ m.F Y s, f z = f e → z = e) ∧ IsMinOn m.val Y.carrier e ∧
        Tendsto I.shift atTop (𝓝 s) ∧ Tendsto (fun j => I.d (j+1)) atTop (𝓝 e) ∧
        ∀ N : ℕ, 0 < N → ∃ j < N,
          (∀ i < N, ‖I.shift (j+1) - s‖ ≤ ‖I.shift (i+1) - s‖) ∧
          ‖I.shift (j+1) - s‖ ≤ Metric.infDist (I.ζ 0)
            {u | IsSubgradient (m.S Y) (m.value Y f) s u} / (I.ρ 0 * Real.sqrt N)) ∧
    ∀ (j : ℕ) (κ α : ℝ), Y.gap (I.d (j+1)) (m.grad (I.d (j+1))) / δ ≤ κ * δ^(α-1) →
      let d := I.d (j+1)
      Y.gap d (m.grad d) ≤ κ * δ^α ∧
      ∃ z ∈ Y.carrier, IsMinOn m.val Y.carrier z ∧
        m.val d ≤ m.val z + Y.gap d (m.grad d) ∧
        m.val z + Y.gap d (m.grad d) ≤ m.val z + κ * δ^α :=
  ⟨I.fixed_convergence (T.strict q) hρ₀ hρ, fun j _ _ h =>
    (P.model q).alm_stopping _ (I.primal j) hδ h⟩

end LVO.Paper
