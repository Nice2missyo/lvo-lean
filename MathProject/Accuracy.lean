import MathProject.LocalModel

/-! Lemma 1. The bounds M, J and L are uniform on the configuration box.
L controls the Jacobian, as used in the Taylor argument in the paper. -/
noncomputable section
namespace LVO.Paper
open PaperModel ContinuousLinearMap

variable {ι ε γ β : Type} [Fintype ι] [Fintype ε] [Fintype γ] [Fintype β]
  {X : Box ι}

structure Residual (X : Box ι) (β : Type) [Fintype β] where
  f : Vec ι → Vec β
  M : ℝ
  J : ℝ
  L : ℝ
  M0 : 0 ≤ M
  J0 : 0 ≤ J
  L0 : 0 ≤ L
  diff : ∀ x ∈ X.carrier, HasFDerivAt f (fderiv ℝ f x) x
  bound : ∀ x ∈ X.carrier, ‖f x‖ ≤ M
  jac : ∀ x ∈ X.carrier, ‖fderiv ℝ f x‖ ≤ J
  lip : ∀ x ∈ X.carrier, ∀ y ∈ X.carrier,
    ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * ‖x - y‖

namespace Residual
variable (u : Residual X β)

/-- Compactness supplies the two uniform bounds used by the proof. -/
theorem of_lipschitz_jacobian (f : Vec ι → Vec β) {L : ℝ} (hL : 0 ≤ L)
    (hd : ∀ x ∈ X.carrier, DifferentiableAt ℝ f x)
    (hl : ∀ x ∈ X.carrier, ∀ y ∈ X.carrier,
      ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * ‖x - y‖) :
    ∃ r : Residual X β, r.f = f ∧ r.L = L := by
  have hc : ContinuousOn f X.carrier :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hj : LipschitzOnWith ⟨L,hL⟩ (fderiv ℝ f) X.carrier := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [dist_eq_norm, dist_eq_norm]
    exact hl x hx y hy
  obtain ⟨M,hM⟩ := X.compact.exists_bound_of_continuousOn hc
  obtain ⟨J,hJ⟩ := X.compact.exists_bound_of_continuousOn hj.continuousOn
  exact ⟨⟨f,max M 0,max J 0,L,le_max_right _ _,le_max_right _ _,hL,
    fun x hx => (hd x hx).hasFDerivAt,
    fun x hx => (hM x hx).trans (le_max_left _ _),
    fun x hx => (hJ x hx).trans (le_max_left _ _),hl⟩,rfl,rfl⟩

def A := fderiv ℝ u.f
def lin (q d : Vec ι) := u.f q + u.A q d
def coeff (R : ℝ) := u.L / 2 * (u.M + u.J * R) + u.L^2 * R^2 / 8

theorem coeff_nonneg (R : ℝ) (hr : 0 ≤ R) : 0 ≤ u.coeff R := by
  unfold coeff
  have := u.L0
  have := u.M0
  have := u.J0
  positivity

theorem continuous : ContinuousOn u.f X.carrier :=
  fun x hx => (u.diff x hx).continuousAt.continuousWithinAt

theorem jac_cont : ContinuousOn u.A X.carrier := by
  apply LipschitzOnWith.continuousOn (K := ⟨u.L,u.L0⟩)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [dist_eq_norm, dist_eq_norm]
  exact u.lip x hx y hy

theorem estimates {q d : Vec ι} {R : ℝ} (hq : q ∈ X.carrier) (hd : q + d ∈ X.carrier)
    (hr : ‖d‖ ≤ R) :
    ‖u.f (q + d)‖ ≤ u.M + u.J * R ∧ ‖u.lin q d‖ ≤ u.M + u.J * R ∧
    ‖u.f (q + d) - u.lin q d‖ ≤ u.L / 2 * ‖d‖^2 := by
  have hs (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : q+t • d ∈ X.carrier := by
    simpa using X.convex.add_smul_sub_mem hq hd ht
  refine ⟨(u.bound _ hd).trans (le_add_of_nonneg_right
    (mul_nonneg u.J0 ((norm_nonneg _).trans hr))),
    (norm_add_le _ _).trans (add_le_add (u.bound _ hq)
      (((u.A q).le_opNorm d).trans (mul_le_mul (u.jac _ hq) hr (norm_nonneg _) u.J0))), ?_⟩
  have h := TaylorError.norm_remainder_le_half_of_segment_lipschitz_fderiv
    (f := u.f) u.L0 q d (fun t ht => (u.diff _ (hs t ht)).differentiableAt)
    (fun t ht => by simpa using u.lip _ (hs t ht) q hq)
  rwa [sub_sub] at h

theorem half_error {q d : Vec ι} {R : ℝ} (hq : q ∈ X.carrier) (hd : q + d ∈ X.carrier)
    (hr : ‖d‖ ≤ R) (P : Vec β → Vec β) (hp : ∀ x, ‖P x‖ ≤ ‖x‖)
    (hne : ∀ x y, ‖P x - P y‖ ≤ ‖x - y‖) :
    |1/2 * ‖P (u.f (q + d))‖^2 - 1/2 * ‖P (u.lin q d)‖^2| ≤ u.coeff R * ‖d‖^2 := by
  obtain ⟨a,b,c⟩ := u.estimates hq hd hr
  have h := ModelError.half_norm_sq_difference _ _ ((hp _).trans a) ((hp _).trans b)
    ((norm_nonneg _).trans a) ((norm_nonneg _).trans c) ((hne _ _).trans c)
  unfold coeff
  exact h.trans (by nlinarith [show 0 ≤ u.L^2 * R^2 / 8 * ‖d‖^2 by positivity])

end Residual

def radius (ι : Type) [Fintype ι] (cap : ℝ) := Real.sqrt (Fintype.card ι) * cap

theorem norm_le_radius {q d : Vec ι} {δ cap : ℝ} (hd : d ∈ (X.trust q δ).carrier)
    (hδ : 0 ≤ δ) (hc : δ ≤ cap) : ‖d‖ ≤ radius ι cap := by
  have h := hδ.trans hc
  apply (sq_le_sq₀ (norm_nonneg _) (by unfold radius; positivity)).mp
  rw [radius, mul_pow, Real.sq_sqrt (by positivity)]
  exact norm_sq_le_card_mul_radius_sq d h fun i => ((X.mem_trust.mp hd).2 i).trans hc

structure Constraints (X : Box ι) (ε γ : Type) [Fintype ε] [Fintype γ] where
  h : Residual X ε
  g : Residual X γ

namespace Constraints
variable (P : Constraints X ε γ)

def model (q : Vec ι) : Model ι ε γ := ⟨P.h.f q, P.g.f q, P.h.A q, P.g.A q⟩
def θ (q : Vec ι) := violation (P.h.f q) (P.g.f q)
def grad (q : Vec ι) := adjoint (P.h.A q) (P.h.f q) +
  adjoint (P.g.A q) (positivePart (P.g.f q))
def L := P.h.J^2 + P.g.J^2
def C (cap : ℝ) := P.h.coeff (radius ι cap) + P.g.coeff (radius ι cap)

theorem C_nonneg {cap : ℝ} (hc : 0 ≤ cap) : 0 ≤ P.C cap :=
  add_nonneg (P.h.coeff_nonneg _ (by unfold radius; positivity))
    (P.g.coeff_nonneg _ (by unfold radius; positivity))

theorem grad_cont : ContinuousOn P.grad X.carrier := by
  unfold grad
  exact ((adjoint.continuous.comp_continuousOn P.h.jac_cont).clm_apply P.h.continuous).add
    ((adjoint.continuous.comp_continuousOn P.g.jac_cont).clm_apply
      (positivePart_continuous.comp_continuousOn P.g.continuous))

theorem gradient_at {q : Vec ι} (hq : q ∈ X.carrier) : HasGradientAt P.θ (P.grad q) q :=
  violation_gradient (P.h.diff _ hq) (P.g.diff _ hq)

@[simp] theorem base (q : Vec ι) : (P.model q).val 0 = P.θ q := by
  simp [Model.val, model, θ]

@[simp] theorem grad_zero (q : Vec ι) : (P.model q).grad 0 = P.grad q := by
  simp [Model.grad, model, grad]

theorem lip_le {q : Vec ι} (hq : q ∈ X.carrier) : (P.model q).lip ≤ P.L :=
  add_le_add ((sq_le_sq₀ (norm_nonneg _) P.h.J0).mpr (P.h.jac _ hq))
    ((sq_le_sq₀ (norm_nonneg _) P.g.J0).mpr (P.g.jac _ hq))

theorem error {q d : Vec ι} {δ cap : ℝ} (hq : q ∈ X.carrier)
    (hd : d ∈ (X.trust q δ).carrier) (hδ : 0 ≤ δ) (hc : δ ≤ cap) :
    |P.θ (q + d) - (P.model q).val d| ≤ P.C cap * ‖d‖^2 := by
  have h := (X.mem_trust.mp hd).1
  have r := norm_le_radius hd hδ hc
  have a := P.h.half_error hq h r id (fun _ => le_rfl) (fun _ _ => le_rfl)
  have b := P.g.half_error hq h r positivePart positivePart_norm_le positivePart_nonexpansive
  rw [θ, Model.val, violation, violation, add_sub_add_comm, C, add_mul]
  exact (abs_add_le _ _).trans (add_le_add a b)

end Constraints

structure Tracking (X : Box ι) (β : Type) [Fintype β] where
  r : Residual X β
  W : Vec β →L[ℝ] Vec β
  psd : ∀ x, 0 ≤ inner ℝ x (W x)
  τ : ℝ
  reg : 0 < τ

namespace Tracking
variable (T : Tracking X β)

def φ (q : Vec ι) := 1/2 * inner ℝ (T.r.f q) (T.W (T.r.f q))
def model (q d : Vec ι) :=
  1/2 * inner ℝ (T.r.lin q d) (T.W (T.r.lin q d)) + T.τ / 2 * ‖d‖^2
def C (cap : ℝ) := ‖T.W‖ * T.r.coeff (radius ι cap) + T.τ / 2

@[simp] theorem base (q : Vec ι) : T.model q 0 = T.φ q := by
  simp [model, Residual.lin, φ]

theorem consistent {q : Vec ι} (hq : q ∈ X.carrier) :
    fderiv ℝ (T.model q) 0 = fderiv ℝ T.φ q := by
  have h := T.r.diff q hq
  have hl : HasFDerivAt (T.r.lin q) (T.r.A q) 0 :=
    (T.r.A q).hasFDerivAt.const_add _
  have a := (hl.inner ℝ (T.W.hasFDerivAt.comp 0 hl)).const_smul (1/2 : ℝ)
  have b := ((hasFDerivAt_id (𝕜 := ℝ) (0 : Vec ι)).norm_sq).const_smul (T.τ / 2)
  have c := (h.inner ℝ (T.W.hasFDerivAt.comp q h)).const_smul (1/2 : ℝ)
  exact (a.add b).fderiv.trans (by
    rw [← show _ = fderiv ℝ T.φ q from c.fderiv.symm]
    simp [Residual.lin, Residual.A])

theorem error {q d : Vec ι} {δ cap : ℝ} (hq : q ∈ X.carrier)
    (hd : d ∈ (X.trust q δ).carrier) (hδ : 0 ≤ δ) (hc : δ ≤ cap) :
    |T.φ (q + d) - T.model q d| ≤ T.C cap * ‖d‖^2 := by
  obtain ⟨a,b,c⟩ := T.r.estimates hq (X.mem_trust.mp hd).1 (norm_le_radius hd hδ hc)
  apply (tracking_model_error T.W _ _ d T.reg.le a b c).trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold C Residual.coeff
  nlinarith [show 0 ≤ ‖T.W‖ * (T.r.L^2 * (radius ι cap)^2 / 8) by positivity]

end Tracking

theorem model_error_bounds (P : Constraints X ε γ) (T : Tracking X β)
    {q : Vec ι} {δ cap : ℝ} (hq : q ∈ X.carrier) (hδ : 0 ≤ δ) (hc : δ ≤ cap) :
    ContDiff ℝ 1 (P.model q).val ∧ ConvexOn ℝ Set.univ (P.model q).val ∧
    (P.model q).val 0 = P.θ q ∧ gradient (P.model q).val 0 = gradient P.θ q ∧
    T.model q 0 = T.φ q ∧ fderiv ℝ (T.model q) 0 = fderiv ℝ T.φ q ∧
    (∀ d ∈ (X.trust q δ).carrier,
      |P.θ (q + d) - (P.model q).val d| ≤ P.C cap * ‖d‖^2 ∧
      |T.φ (q + d) - T.model q d| ≤ T.C cap * ‖d‖^2) ∧
    (P.model q).lip ≤ P.L ∧
    ∀ x y, ‖(P.model q).grad x - (P.model q).grad y‖ ≤ (P.model q).lip * ‖x - y‖ :=
  ⟨(P.model q).c1, (P.model q).convex, P.base q, by
    rw [((P.model q).gradient_at 0).gradient, (P.gradient_at hq).gradient, P.grad_zero],
    T.base q, T.consistent hq, fun _ hd => ⟨P.error hq hd hδ hc, T.error hq hd hδ hc⟩,
    P.lip_le hq, (P.model q).lipschitz⟩

end LVO.Paper
