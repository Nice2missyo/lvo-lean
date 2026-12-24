import MathProject.Accuracy
import MathProject.Dynamics

/-! Lemma 5. The trial step only needs the normalized Frank–Wolfe test. -/
noncomputable section
namespace LVO.Paper
open PaperModel

variable {ι ε γ : Type} [Fintype ι] [Fintype ε] [Fintype γ]
  {X : Box ι} (P : Constraints X ε γ) (p : Params)

def Constraints.globalGap (q : Vec ι) := X.gap q (P.grad q)
def Constraints.pred (q d : Vec ι) := (P.model q).val 0 - (P.model q).val d
def Constraints.actual (q d : Vec ι) := P.θ q - P.θ (q+d)
def Constraints.test (q d : Vec ι) (δ : ℝ) :=
  (X.trust q δ).gap d ((P.model q).grad d) / δ ≤ p.κ * δ ^ (p.α-1)
def Constraints.acceptV (q d : Vec ι) (δ : ℝ) :=
  p.c * δ^p.α < P.pred q d ∧ p.η * P.pred q d ≤ P.actual q d

theorem predicted_violation_lower_bound {q d : Vec ι} {δ : ℝ} (hq : q ∈ X.carrier)
    (hd : d ∈ (X.trust q δ).carrier) (hδ : 0 < δ) (stop : P.test p q d δ) :
    (X.trust q δ).gap 0 (P.grad q) - P.L * (Fintype.card ι : ℝ) / 2 * δ ^ 2 -
      p.κ * δ^p.α ≤ P.pred q d := by
  let Y := X.trust q δ
  let z := Y.corner (P.grad q)
  have hz : z ∈ Y.carrier := Y.corner_mem (X.zero_mem hq hδ.le) _
  have hn := norm_sq_le_card_mul_radius_sq z hδ.le (X.mem_trust.mp hz).2
  have hs := ((P.model q).support 0 z).2
  rw [P.grad_zero, sub_zero] at hs
  have hl : (P.model q).lip * ‖z‖^2 ≤ P.L * ((Fintype.card ι : ℝ) * δ ^ 2) :=
    mul_le_mul (P.lip_le hq) hn (sq_nonneg _) (by unfold Constraints.L; positivity)
  obtain ⟨_,u,_,hm,ha,hb⟩ := (P.model q).alm_stopping Y hd hδ stop
  have he : (P.model q).val u ≤ (P.model q).val z := hm hz
  have hgap : Y.gap 0 (P.grad q) = -inner ℝ (P.grad q) z := by
    rw [Y.gap_eq, zero_sub, inner_neg_right]
  change Y.gap _ _ - _ - _ ≤ _
  rw [hgap, Constraints.pred]
  linarith

private theorem failed_acceptance {δ C n pred actual : ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C) (hn : 0 ≤ n)
    (hf : ¬ (p.c * δ^p.α < pred ∧ p.η * pred ≤ actual))
    (he : pred - actual ≤ C * (n * δ ^ 2)) :
    pred ≤ p.c * δ^p.α + n * (C / (1-p.η)) * δ ^ 2 := by
  have hη := sub_pos.mpr p.eta_lt
  by_cases h : p.c * δ^p.α < pred
  · have hh := lt_of_not_ge fun ha => hf ⟨h,ha⟩
    apply le_add_of_nonneg_of_le (mul_pos p.cpos (Real.rpow_pos_of_pos hδ _)).le
    rw [← mul_div_assoc, div_mul_eq_mul_div]
    exact (le_div_iff₀ hη).mpr (by linarith)
  · exact (le_of_not_gt h).trans (le_add_of_nonneg_right (by positivity))

def Box.scale (X : Box ι) (p : Params) := max X.diameter p.cap

theorem rejected_step_bound {q d : Vec ι} {δ : ℝ} (hq : q ∈ X.carrier)
    (hd : d ∈ (X.trust q δ).carrier) (hδ : 0 < δ) (hc : δ ≤ p.cap)
    (stop : P.test p q d δ) (hf : ¬ P.acceptV p q d δ) :
    P.globalGap q ≤ X.scale p * (p.c + p.κ) * δ ^ (p.α-1) +
      X.scale p * (Fintype.card ι : ℝ) * (P.L / 2 + P.C p.cap / (1-p.η)) * δ := by
  have hC := P.C_nonneg (hδ.le.trans hc)
  have he := (le_of_abs_le (P.error hq hd hδ.le hc)).trans
    (mul_le_mul_of_nonneg_left (norm_sq_le_card_mul_radius_sq d hδ.le
      (X.mem_trust.mp hd).2) hC)
  have hu := failed_acceptance p hδ hC (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)) hf
    (by rw [Constraints.pred, Constraints.actual, P.base]; linarith)
  have hl := predicted_violation_lower_bound P p hq hd hδ stop
  have hb : δ ≤ X.scale p := hc.trans (le_max_right _ _)
  have hg := outer_gap_relation X hq hδ hb (le_max_left _ _) (P.grad q)
  have hD := hδ.trans_le hb
  apply (mul_le_mul_iff_right₀ (div_pos hδ hD)).mp
  rw [Real.rpow_sub_one hδ.ne']
  refine hg.trans (le_trans (b := (p.c + p.κ) * δ ^ p.α +
    (Fintype.card ι : ℝ) * (P.L / 2 + P.C p.cap / (1-p.η)) * δ ^ 2) (by linarith) ?_)
  exact le_of_eq (by field_simp)

end LVO.Paper
