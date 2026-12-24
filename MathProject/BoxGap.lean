import MathProject.PaperModel

/-! The clipped trust box and Lemma 2 of lvo-retarge-humanized.tex. -/
noncomputable section
namespace LVO.Paper
open PaperModel

structure Box (ι : Type) [Fintype ι] where
  lo : Vec ι
  hi : Vec ι

variable {ι : Type} [Fintype ι] (X : Box ι)

def Box.carrier : Set (Vec ι) := {x | ∀ i, X.lo i ≤ x i ∧ x i ≤ X.hi i}

theorem Box.compact : IsCompact X.carrier := by
  have he : X.carrier = WithLp.toLp 2 '' Set.Icc X.lo.ofLp X.hi.ofLp := by
    ext x
    constructor
    · intro h
      exact ⟨x.ofLp, ⟨fun i => (h i).1, fun i => (h i).2⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩ i
      exact ⟨hy.1 i, hy.2 i⟩
  rw [he]
  exact isCompact_Icc.image (PiLp.continuous_toLp 2 _)

theorem Box.convex : Convex ℝ X.carrier := by
  intro x hx y hy a b ha hb hab i
  change X.lo i ≤ a * x i + b * y i ∧ a * x i + b * y i ≤ X.hi i
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left (hx i).1 ha,
      mul_le_mul_of_nonneg_left (hy i).1 hb, congrArg (· * X.lo i) hab]
  · nlinarith [mul_le_mul_of_nonneg_left (hx i).2 ha,
      mul_le_mul_of_nonneg_left (hy i).2 hb, congrArg (· * X.hi i) hab]

def Box.trust (q : Vec ι) (δ : ℝ) : Box ι :=
  ⟨WithLp.toLp 2 (fun i => max (X.lo i - q i) (-δ)),
   WithLp.toLp 2 (fun i => min (X.hi i - q i) δ)⟩

theorem Box.mem_trust {q d : Vec ι} {δ : ℝ} :
    d ∈ (X.trust q δ).carrier ↔ q + d ∈ X.carrier ∧ ∀ i, |d i| ≤ δ := by
  simp only [carrier, Set.mem_ofPred_eq, trust, PiLp.toLp_apply, PiLp.add_apply,
    max_le_iff, le_min_iff, abs_le]
  constructor
  · intro h
    exact ⟨fun i => by specialize h i; constructor <;> linarith,
      fun i => ⟨(h i).1.2, (h i).2.2⟩⟩
  · rintro ⟨h, h'⟩ i
    specialize h i
    specialize h' i
    constructor <;> constructor <;> linarith

theorem Box.zero_mem {q : Vec ι} {δ : ℝ} (hq : q ∈ X.carrier) (hδ : 0 ≤ δ) :
    0 ∈ (X.trust q δ).carrier :=
  X.mem_trust.mpr ⟨by simpa, fun i => by simpa⟩

def Box.corner (w : Vec ι) : Vec ι :=
  WithLp.toLp 2 (fun i => if 0 ≤ w i then X.lo i else X.hi i)

def Box.gap (x w : Vec ι) : ℝ :=
  ∑ i, (max (w i) 0 * (x i - X.lo i) + max (-w i) 0 * (X.hi i - x i))

theorem Box.corner_mem {x : Vec ι} (hx : x ∈ X.carrier) (w : Vec ι) :
    X.corner w ∈ X.carrier := by
  intro i
  have hi := (hx i).1.trans (hx i).2
  simp only [corner, PiLp.toLp_apply]
  split <;> simp [hi]

theorem Box.gap_eq (x w : Vec ι) :
    X.gap x w = inner ℝ w (x - X.corner w) := by
  rw [gap, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Real.inner_apply, PiLp.sub_apply, corner]
  split
  · next h => rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
  · next h =>
      rw [max_eq_right (le_of_not_ge h), max_eq_left (neg_nonneg.mpr (le_of_not_ge h))]
      ring

theorem Box.le_gap {z : Vec ι} (hz : z ∈ X.carrier) (x w : Vec ι) :
    inner ℝ w (x - z) ≤ X.gap x w := by
  rw [gap_eq, PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_le_sum
  intro i _
  simp only [Real.inner_apply, PiLp.sub_apply, corner]
  split
  · next h => nlinarith [mul_le_mul_of_nonneg_left (hz i).1 h]
  · next h => nlinarith [mul_le_mul_of_nonpos_left (hz i).2 (le_of_not_ge h)]

theorem Box.gap_nonneg {x : Vec ι} (hx : x ∈ X.carrier) (w : Vec ι) :
    0 ≤ X.gap x w := by simpa using X.le_gap hx x w

/-- The coordinate sum is attained and bounds the error above the true minimum. -/
theorem fw_gap_properties {x w : Vec ι} {f : Vec ι → ℝ} (hx : x ∈ X.carrier)
    (hc : Continuous f) (hs : ∀ z ∈ X.carrier, f x + inner ℝ w (z - x) ≤ f z) :
    IsGreatest ((fun z => inner ℝ w (x - z)) '' X.carrier) (X.gap x w) ∧
    ∃ z ∈ X.carrier, IsMinOn f X.carrier z ∧
      0 ≤ f x - f z ∧ f x - f z ≤ X.gap x w := by
  obtain ⟨z, hz, hm⟩ := X.compact.exists_isMinOn ⟨x, hx⟩ hc.continuousOn
  refine ⟨⟨⟨_, X.corner_mem hx w, (X.gap_eq x w).symm⟩, ?_⟩,
    z, hz, hm, sub_nonneg.mpr (hm hx), ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact X.le_gap hu x w
  · have h := X.le_gap hz x w
    rw [← neg_sub z x, inner_neg_right] at h
    linarith [hs z hz]

/-- The sup norm of the vector of box widths. -/
def Box.diameter : ℝ := ‖X.hi.ofLp - X.lo.ofLp‖

theorem Box.scaled_mem {q x : Vec ι} {δ D : ℝ} (hq : q ∈ X.carrier)
    (hx : x ∈ X.carrier) (hδ : 0 < δ) (hD : δ ≤ D) (hw : X.diameter ≤ D) :
    (δ / D) • (x - q) ∈ (X.trust q δ).carrier := by
  have hd := hδ.trans_le hD
  have ht := div_pos hδ hd
  refine X.mem_trust.mpr ⟨X.convex.add_smul_sub_mem hq hx
    ⟨ht.le, (div_le_one hd).mpr hD⟩, ?_⟩
  intro i
  have h := (pi_norm_le_iff_of_nonneg hd.le).mp hw i
  change ‖X.hi i - X.lo i‖ ≤ D at h
  rw [Real.norm_eq_abs] at h
  have hi : |x i - q i| ≤ D := abs_le.mpr (by
    have := le_of_abs_le h
    constructor <;> linarith [hx i, hq i])
  change |δ / D * (x i - q i)| ≤ δ
  rw [abs_mul, abs_of_pos ht]
  exact (mul_le_mul_of_nonneg_left hi ht.le).trans_eq (div_mul_cancel₀ _ hd.ne')

theorem outer_gap_relation {q : Vec ι} {δ D : ℝ} (hq : q ∈ X.carrier)
    (hδ : 0 < δ) (hD : δ ≤ D) (hw : X.diameter ≤ D) (w : Vec ι) :
    δ / D * X.gap q w ≤ (X.trust q δ).gap 0 w := by
  have h := (X.trust q δ).le_gap (X.scaled_mem hq (X.corner_mem hq w) hδ hD hw) 0 w
  rw [zero_sub, ← smul_neg, neg_sub, inner_smul_right] at h
  rwa [X.gap_eq]

theorem scaled_stop {δ κ α gap : ℝ} (hδ : 0 < δ)
    (h : gap / δ ≤ κ * δ ^ (α - 1)) : gap ≤ κ * δ ^ α := by
  rw [Real.rpow_sub_one hδ.ne', ← mul_div_assoc] at h
  exact (div_le_div_iff_of_pos_right hδ).mp h


/-- A single scan with one sign comparison, subtraction, multiplication
and addition per coordinate, given the bounds and the gradient. The second
component counts coordinate visits. -/
def Box.scan (X : Box ι) (x w : Vec ι) : List ι → ℝ × ℕ
  | [] => (0, 0)
  | i :: is =>
    let tail := Box.scan X x w is
    let z := if 0 ≤ w i then X.lo i else X.hi i
    ((x i - z) * w i + tail.1, tail.2 + 1)

theorem Box.gap_linear_scan (x w : Vec ι) :
    X.scan x w Finset.univ.toList = (X.gap x w, Fintype.card ι) := by
  classical
  let f (i : ι) := (x i - X.corner w i) * w i
  have aux (l : List ι) : X.scan x w l = ((l.map f).sum, l.length) := by
    induction l with
    | nil => rfl
    | cons i l ih => simp [scan, ih, f, corner]
  rw [aux, ← List.sum_toFinset f (Finset.nodup_toList _), Finset.toList_toFinset,
    Finset.length_toList, X.gap_eq, PiLp.inner_apply]
  rfl

theorem Box.diameter_spec [Nonempty ι] (hne : X.carrier.Nonempty) :
    IsGreatest (Set.range fun i => X.hi i - X.lo i) X.diameter ∧
    IsGreatest ((fun xy : Vec ι × Vec ι => ‖xy.1.ofLp - xy.2.ofLp‖) ''
      (X.carrier ×ˢ X.carrier)) X.diameter := by
  obtain ⟨q,hq⟩ := hne
  have hw (i : ι) := (hq i).1.trans (hq i).2
  have hg := IsGreatest.pi_norm (X.hi.ofLp - X.lo.ofLp)
  have eq : (fun i => ‖(X.hi.ofLp - X.lo.ofLp) i‖) = fun i => X.hi i - X.lo i := by
    funext i
    exact (Real.norm_eq_abs _).trans (abs_of_nonneg (sub_nonneg.mpr (hw i)))
  rw [eq] at hg
  refine ⟨hg, ⟨⟨(X.hi,X.lo), ⟨fun i => ⟨hw i,le_rfl⟩,
    fun i => ⟨le_rfl,hw i⟩⟩,rfl⟩, ?_⟩⟩
  rintro _ ⟨⟨x,y⟩, ⟨hx,hy⟩,rfl⟩
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  change ‖x i - y i‖ ≤ X.diameter
  rw [Real.norm_eq_abs]
  exact le_trans (abs_le.mpr (by constructor <;> linarith [hx i,hy i] :
    -(X.hi i - X.lo i) ≤ x i - y i ∧ x i - y i ≤ X.hi i - X.lo i)) (hg.2 ⟨i,rfl⟩)

end LVO.Paper
