import MathProject.BoxGap
import MathProject.PaperSmoothness

/-! Local violation model. The two-sided support estimate also gives the
descent lemma at zero without differentiating the positive part itself. -/
noncomputable section
namespace LVO.Paper
open PaperModel ContinuousLinearMap

variable {ι ε γ : Type} [Fintype ι] [Fintype ε] [Fintype γ]

theorem violation_gradient {h : Vec ι → Vec ε} {g : Vec ι → Vec γ}
    {B : Vec ι →L[ℝ] Vec ε} {C : Vec ι →L[ℝ] Vec γ} {q : Vec ι}
    (hh : HasFDerivAt h B q) (hg : HasFDerivAt g C q) :
    HasGradientAt (fun x => violation (h x) (g x))
      (adjoint B (h q) + adjoint C (positivePart (g q))) q := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hp := PaperSmoothness.violation_hasStrictFDerivAt
    (hasStrictFDerivAt_fst (𝕜 := ℝ) (p := (h q, g q))) hasStrictFDerivAt_snd
  convert hp.hasFDerivAt.comp q (hh.prodMk hg) using 1 <;> try rfl
  ext d
  simp [InnerProductSpace.toDual_apply_apply, adjoint_inner_left,
    PiLp.inner_apply, mul_comm]

private theorem hinge (x y : ℝ) :
    0 ≤ (max y 0)^2 - (max x 0)^2 - 2 * (max x 0 * (y-x)) ∧
    (max y 0)^2 - (max x 0)^2 - 2 * (max x 0 * (y-x)) ≤ (y-x)^2 := by
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy <;>
    simp only [max_eq_left, max_eq_right, hx, hy] <;>
    constructor <;> nlinarith [sq_nonneg (y-x)]

theorem positive_support (x y : Vec γ) :
    0 ≤ ‖positivePart y‖^2 - ‖positivePart x‖^2 -
      2 * inner ℝ (positivePart x) (y-x) ∧
    ‖positivePart y‖^2 - ‖positivePart x‖^2 -
      2 * inner ℝ (positivePart x) (y-x) ≤ ‖y-x‖^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, Real.inner_apply,
    PiLp.sub_apply, positivePart_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  constructor
  · exact Finset.sum_nonneg fun i _ => by simpa [mul_comm] using (hinge (x i) (y i)).1
  · exact Finset.sum_le_sum fun i _ => by simpa [mul_comm] using (hinge (x i) (y i)).2

structure Model (ι ε γ : Type) [Fintype ι] [Fintype ε] [Fintype γ] where
  h : Vec ε
  g : Vec γ
  B : Vec ι →L[ℝ] Vec ε
  C : Vec ι →L[ℝ] Vec γ

namespace Model
variable (m : Model ι ε γ)

def val (d : Vec ι) := violation (m.h + m.B d) (m.g + m.C d)
def grad (d : Vec ι) := adjoint m.B (m.h + m.B d) +
  adjoint m.C (positivePart (m.g + m.C d))
def lip := ‖m.B‖ ^ 2 + ‖m.C‖ ^ 2

theorem gradient_at (d : Vec ι) : HasGradientAt m.val (m.grad d) d :=
  violation_gradient (m.B.hasFDerivAt.const_add m.h) (m.C.hasFDerivAt.const_add m.g)

theorem c1 : ContDiff ℝ 1 m.val := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun d => (m.gradient_at d).differentiableAt, ?_⟩
  have he : fderiv ℝ m.val = fun d => InnerProductSpace.toDual ℝ _ (m.grad d) :=
    funext fun d => (hasGradientAt_iff_hasFDerivAt.mp (m.gradient_at d)).fderiv
  rw [he]
  have hp := positivePart_continuous (ι := γ)
  unfold grad
  fun_prop

theorem lipschitz (x y : Vec ι) : ‖m.grad x - m.grad y‖ ≤ m.lip * ‖x-y‖ := by
  have aux {β : Type} [Fintype β] (A : Vec ι →L[ℝ] Vec β) (u v : Vec β)
      (h : ‖u-v‖ ≤ ‖A (x-y)‖) :
      ‖adjoint A u - adjoint A v‖ ≤ ‖A‖^2 * ‖x-y‖ := by
    rw [← map_sub]
    calc
      _ ≤ ‖adjoint A‖ * ‖u-v‖ := (adjoint A).le_opNorm _
      _ ≤ ‖A‖^2 * ‖x-y‖ := by
        rw [adjoint.norm_map, sq, mul_assoc]
        exact mul_le_mul_of_nonneg_left (h.trans (A.le_opNorm _)) (norm_nonneg _)
  rw [grad, grad, add_sub_add_comm, lip, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (aux m.B _ _ (by simp))
    (aux m.C _ _ ((positivePart_nonexpansive _ _).trans (by simp))))

theorem support (x y : Vec ι) :
    m.val x + inner ℝ (m.grad x) (y-x) ≤ m.val y ∧
    m.val y ≤ m.val x + inner ℝ (m.grad x) (y-x) + m.lip / 2 * ‖y-x‖^2 := by
  have hp := positive_support (m.g + m.C x) (m.g + m.C y)
  rw [add_sub_add_left_eq_sub, ← map_sub] at hp
  have he := norm_add_sq_real (m.h + m.B x) (m.B (y-x))
  rw [show m.h + m.B x + m.B (y-x) = m.h + m.B y by rw [map_sub]; abel] at he
  have hb := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (m.B.le_opNorm (y-x))
  have hc := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (m.C.le_opNorm (y-x))
  unfold val grad lip violation
  rw [inner_add_left, adjoint_inner_left, adjoint_inner_left]
  constructor <;> nlinarith [sq_nonneg ‖m.B (y-x)‖]

theorem convex : ConvexOn ℝ Set.univ m.val := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  let z := a • x + b • y
  have h := add_le_add (mul_le_mul_of_nonneg_left (m.support z x).1 ha)
    (mul_le_mul_of_nonneg_left (m.support z y).1 hb)
  have he : a • (x-z) + b • (y-z) = (0 : Vec ι) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul, sub_self]
  have hi := congrArg (inner ℝ (m.grad z)) he
  rw [inner_add_right, inner_smul_right, inner_smul_right, inner_zero_right] at hi
  change m.val z ≤ a * m.val x + b * m.val y
  nlinarith [congrArg (· * m.val z) hab]

theorem fw (X : Box ι) {d : Vec ι} (hd : d ∈ X.carrier) :
    IsGreatest ((fun z => inner ℝ (m.grad d) (d-z)) '' X.carrier) (X.gap d (m.grad d)) ∧
    ∃ z ∈ X.carrier, IsMinOn m.val X.carrier z ∧
      0 ≤ m.val d - m.val z ∧ m.val d - m.val z ≤ X.gap d (m.grad d) :=
  fw_gap_properties X hd m.c1.continuous fun z _ => (m.support d z).1

theorem alm_stopping (X : Box ι) {d : Vec ι} {δ κ α : ℝ}
    (hd : d ∈ X.carrier) (hδ : 0 < δ)
    (stop : X.gap d (m.grad d) / δ ≤ κ * δ ^ (α - 1)) :
    X.gap d (m.grad d) ≤ κ * δ ^ α ∧
    ∃ z ∈ X.carrier, IsMinOn m.val X.carrier z ∧
      m.val d ≤ m.val z + X.gap d (m.grad d) ∧
      m.val z + X.gap d (m.grad d) ≤ m.val z + κ * δ ^ α := by
  obtain ⟨z,hz,hm,_,he⟩ := (m.fw X hd).2
  have h := scaled_stop hδ stop
  exact ⟨h, z, hz, hm, by linarith, by linarith⟩

end Model
end LVO.Paper
