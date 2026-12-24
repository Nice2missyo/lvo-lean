import MathProject.Accuracy
import MathProject.PaperRates

/-! Concrete fixed-k problem for Theorem 1. Encoding both signs of each
equality allows the finite halfspace error bound to be used on every fiber. -/
noncomputable section
namespace LVO.Paper
open PaperModel PaperGeometry FixedModel

variable {ι ε γ β : Type} [Fintype ι] [Fintype ε] [Fintype γ] [Fintype β]
  {X : Box ι}

private theorem quadratic_mix (W : Vec β →L[ℝ] Vec β) (x y : Vec β) {a b : ℝ}
    (hab : a + b = 1) :
    inner ℝ (a • x + b • y) (W (a • x + b • y)) =
    a * inner ℝ x (W x) + b * inner ℝ y (W y) - a*b*inner ℝ (x-y) (W (x-y)) := by
  simp only [map_add, map_smul, map_sub, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, inner_smul_right]
  linear_combination (a * inner ℝ x (W x) + b * inner ℝ y (W y)) * hab

theorem Tracking.strict (T : Tracking X β) (q : Vec ι) :
    StrictConvexOn ℝ Set.univ (T.model q) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hne a b ha hb hab
  have he : T.r.lin q (a • x + b • y) = a • T.r.lin q x + b • T.r.lin q y := by
    simp only [Residual.lin, map_add, map_smul, smul_add]
    rw [add_add_add_comm (a • T.r.f q), ← add_smul, hab, one_smul]
  have hr := quadratic_mix T.W (T.r.lin q x) (T.r.lin q y) hab
  have hn := quadratic_mix (ContinuousLinearMap.id ℝ (Vec ι)) x y hab
  simp only [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq] at hn
  have hp := mul_pos (mul_pos (mul_pos ha hb) T.reg) (sq_pos_of_pos
    (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
  have hw := mul_nonneg (mul_pos ha hb).le (T.psd (T.r.lin q x - T.r.lin q y))
  simp only [model, smul_eq_mul, he, hr, hn]
  linarith

namespace Model
variable (m : Model ι ε γ) (Y : Box ι)

def linear : Vec ι →L[ℝ] Vec (ε ⊕ γ) := LinearMap.toContinuousLinearMap {
  toFun := fun d => stack (m.B d) (m.C d)
  map_add' := by
    intro x y
    ext i
    cases i <;> simp [stack]
  map_smul' := by
    intro a x
    ext i
    cases i <;> simp [stack] }

def offset := stack m.h m.g
def affine (d : Vec ι) := m.offset + m.linear d
def S := shifts Y.carrier constraintCone m.affine
def F := fiber Y.carrier constraintCone m.affine

theorem affine_eq (d : Vec ι) : m.affine d = stack (m.h + m.B d) (m.g + m.C d) := by
  ext i
  cases i <;> rfl

omit [Fintype ε] [Fintype γ] in
theorem cone_closed : IsClosed (constraintCone (ε := ε) (γ := γ)) := by
  rw [constraintCone, Set.ofPred_and, Set.ofPred_forall, Set.ofPred_forall]
  exact (isClosed_iInter fun i => isClosed_eq (PiLp.continuous_apply 2 _ _) continuous_const).inter
    (isClosed_iInter fun i => isClosed_le (PiLp.continuous_apply 2 _ _) continuous_const)

omit [Fintype ε] [Fintype γ] in
theorem cone_convex : Convex ℝ (constraintCone (ε := ε) (γ := γ)) := by
  intro x hx y hy a b ha hb _
  constructor
  · intro i
    simp [hx.1 i, hy.1 i]
  · intro i
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hx.2 i))
      (mul_nonpos_of_nonneg_of_nonpos hb (hy.2 i))

theorem geometry (hne : Y.carrier.Nonempty) :
    (m.S Y).Nonempty ∧ IsClosed (m.S Y) ∧ Convex ℝ (m.S Y) ∧
    ∃! s ∈ m.S Y, (∀ t ∈ m.S Y, ‖s‖ ≤ ‖t‖) ∧
      ∀ t ∈ m.S Y, 0 ≤ inner ℝ s (t-s) :=
  affine_shift_geometry (K := constraintCone) hne Y.compact Y.convex
    ⟨0, fun _ => rfl, fun _ => le_rfl⟩ cone_closed cone_convex m.linear m.offset

/-- The infimum is used only for feasible shifts, where it is attained. -/
def value (f : Vec ι → ℝ) (s : Vec (ε ⊕ γ)) := sInf (f '' m.F Y s)

theorem attained {f : Vec ι → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (s : Vec (ε ⊕ γ)) (hs : s ∈ m.S Y) :
    ∃ e ∈ m.F Y s, m.value Y f s = f e ∧ IsMinOn f (m.F Y s) e := by
  have hc : IsCompact (m.F Y s) := fiber_compact Y.compact cone_closed
    (continuous_const.add m.linear.continuous) s
  obtain ⟨e,he,hm⟩ := hc.exists_isMinOn hs
    (hf.locallyLipschitz.continuous.continuousOn)
  refine ⟨e,he,?_,hm⟩
  exact IsLeast.csInf_eq ⟨⟨_,he,rfl⟩, by rintro _ ⟨x,hx,rfl⟩; exact hm hx⟩

theorem value_convex (hne : Y.carrier.Nonempty) {f : Vec ι → ℝ}
    (hf : ConvexOn ℝ Set.univ f) : ConvexOn ℝ (m.S Y) (m.value Y f) := by
  have hc := (m.geometry Y hne).2.2.1
  refine ⟨hc, ?_⟩
  intro s hs t ht a b ha hb hab
  obtain ⟨x,hx,hvx,_⟩ := m.attained Y hf s hs
  obtain ⟨y,hy,hvy,_⟩ := m.attained Y hf t ht
  obtain ⟨z,_,hvz,hm⟩ := m.attained Y hf _ (hc hs ht ha hb hab)
  have hep := valueEpigraph_convex Y.convex cone_convex m.linear m.offset
    (hf.subset (Set.subset_univ _) Y.convex)
  obtain ⟨w,hw,hf'⟩ := hep (x := (s,f x)) ⟨x,hx,le_rfl⟩
    (y := (t,f y)) ⟨y,hy,le_rfl⟩ ha hb hab
  rw [hvx,hvy,hvz]
  exact le_trans (show f z ≤ f w from hm hw) hf'

abbrev Rows (ι ε γ : Type) := ι ⊕ ι ⊕ ε ⊕ ε ⊕ γ

def lhs : Vec ι →L[ℝ] (Rows ι ε γ → ℝ) :=
  ContinuousLinearMap.pi fun i => match i with
  | .inl j => EuclideanSpace.proj j
  | .inr (.inl j) => -EuclideanSpace.proj j
  | .inr (.inr (.inl j)) => (EuclideanSpace.proj j).comp m.B
  | .inr (.inr (.inr (.inl j))) => -(EuclideanSpace.proj j).comp m.B
  | .inr (.inr (.inr (.inr j))) => (EuclideanSpace.proj j).comp m.C

def rhs : Vec (ε ⊕ γ) →L[ℝ] (Rows ι ε γ → ℝ) :=
  ContinuousLinearMap.pi fun i => match i with
  | .inl _ | .inr (.inl _) => 0
  | .inr (.inr (.inl j)) => -EuclideanSpace.proj (.inl j)
  | .inr (.inr (.inr (.inl j))) => EuclideanSpace.proj (.inl j)
  | .inr (.inr (.inr (.inr j))) => -EuclideanSpace.proj (.inr j)

def intercept : Rows ι ε γ → ℝ
  | .inl j => Y.hi j
  | .inr (.inl j) => -Y.lo j
  | .inr (.inr (.inl j)) => -m.h j
  | .inr (.inr (.inr (.inl j))) => m.h j
  | .inr (.inr (.inr (.inr j))) => -m.g j

theorem rows_iff (s : Vec (ε ⊕ γ)) (d : Vec ι) :
    (∀ i, m.lhs d i ≤ m.intercept Y i + rhs s i) ↔ d ∈ m.F Y s := by
  have eq : d ∈ m.F Y s ↔ d ∈ Y.carrier ∧
      (∀ i, m.h i + m.B d i + s (.inl i) = 0) ∧
      ∀ i, m.g i + m.C d i + s (.inr i) ≤ 0 := Iff.rfl
  rw [eq]
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
    · have a : d i ≤ Y.hi i + 0 := h (.inl i)
      have b : -d i ≤ -Y.lo i + 0 := h (.inr (.inl i))
      constructor <;> linarith
    · have a : m.B d i ≤ -m.h i + -s (.inl i) := h (.inr (.inr (.inl i)))
      have b : -m.B d i ≤ m.h i + s (.inl i) := h (.inr (.inr (.inr (.inl i))))
      linarith
    · have a : m.C d i ≤ -m.g i + -s (.inr i) := h (.inr (.inr (.inr (.inr i))))
      linarith
  · rintro ⟨hd,hh,hg⟩ (i|i|i|i|i)
    · change d i ≤ Y.hi i + 0
      linarith [hd i]
    · change -d i ≤ -Y.lo i + 0
      linarith [hd i]
    · change m.B d i ≤ -m.h i + -s (.inl i)
      linarith [hh i]
    · change -m.B d i ≤ m.h i + s (.inl i)
      linarith [hh i]
    · change m.C d i ≤ -m.g i + -s (.inr i)
      linarith [hg i]

theorem value_lipschitz {f : Vec ι → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ m.S Y, ∀ t ∈ m.S Y,
      |m.value Y f s - m.value Y f t| ≤ L * ‖s-t‖ := by
  obtain ⟨M,hM⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact Y.compact
    hf.locallyLipschitz.locallyLipschitzOn
  apply PaperValue.affine_halfspace_value_lipschitz m.lhs rhs (m.intercept Y)
    Y.carrier (m.S Y) (m.value Y f) f M.coe_nonneg
  · intro x hx y hy
    simpa only [dist_eq_norm, Real.norm_eq_abs] using hM.dist_le_mul x hx y hy
  · exact fun s _ d h => ((m.rows_iff Y s d).mp h).1
  · intro s hs
    obtain ⟨e,he,hv,hm⟩ := m.attained Y hf s hs
    exact ⟨e,(m.rows_iff Y s e).mpr he,hv,fun d hd => hm ((m.rows_iff Y s d).mp hd)⟩

end Model
end LVO.Paper
