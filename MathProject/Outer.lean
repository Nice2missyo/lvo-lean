import MathProject.Rejection
import MathProject.PaperStationarity

/-! Theorem 2 for the actual two-mode outer updates. The verification of
the normalized stopping test is kept separate from the update rules. -/
noncomputable section
namespace LVO.Paper
open Filter Topology PaperModel PaperStationarity

variable {ι ε γ β : Type} [Fintype ι] [Fintype ε] [Fintype γ] [Fintype β]
  {X : Box ι} {P : Constraints X ε γ} {T : Tracking X β}

structure Run (P : Constraints X ε γ) (T : Tracking X β) where
  p : Params
  q : ℕ → Vec ι
  d : ℕ → Vec ι
  δ : ℕ → ℝ
  inc : ℝ
  bd : ℝ
  etaInc : ℝ

namespace Run
variable (R : Run P T)

def V (k : ℕ) := P.acceptV R.p (R.q k) (R.d k) (R.δ k)
def predF (k : ℕ) := T.model (R.q k) 0 - T.model (R.q k) (R.d k)
def actualF (k : ℕ) := T.φ (R.q k) - T.φ (R.q k + R.d k)
def F (k : ℕ) :=
  |P.pred (R.q k) (R.d k)| ≤ R.p.c * R.δ k ^ R.p.α ∧
  R.p.σ * R.δ k ^ R.p.α < R.predF k ∧ R.p.η * R.predF k ≤ R.actualF k ∧
  P.θ (R.q k + R.d k) ≤ P.θ (R.q k)

def ratio (k : ℕ) : ℝ := by
  classical
  exact if R.V k then P.actual (R.q k) (R.d k) / P.pred (R.q k) (R.d k)
    else R.actualF k / R.predF k

def expanded (k : ℕ) :=
  if R.bd * R.δ k ≤ ‖(R.d k).ofLp‖ ∧ R.etaInc ≤ R.ratio k
  then min R.p.cap (R.inc * R.δ k) else R.δ k

structure Rules : Prop where
  init : R.q 0 ∈ X.carrier
  initial : 0 < R.δ 0 ∧ R.δ 0 ≤ R.p.cap
  trial : ∀ k, R.d k ∈ (X.trust (R.q k) (R.δ k)).carrier
  accepted : ∀ k, R.V k ∨ R.F k →
    R.q (k+1) = R.q k + R.d k ∧ R.δ (k+1) = max R.p.reset (R.expanded k)
  rejected : ∀ k, ¬ (R.V k ∨ R.F k) →
    R.q (k+1) = R.q k ∧ R.δ (k+1) = R.p.γ * R.δ k

def G (k : ℕ) := P.globalGap (R.q k)

variable {R}
namespace Rules
variable (h : R.Rules)

include h in
theorem feasible (k : ℕ) : R.q k ∈ X.carrier := by
  induction k with
  | zero => exact h.init
  | succ k ih =>
    by_cases ha : R.V k ∨ R.F k
    · rw [(h.accepted k ha).1]
      exact (X.mem_trust.mp (h.trial k)).1
    · rwa [(h.rejected k ha).1]

include h in
theorem radii (k : ℕ) : 0 < R.δ k ∧ R.δ k ≤ R.p.cap := by
  induction k with
  | zero => exact h.initial
  | succ k ih =>
    by_cases ha : R.V k ∨ R.F k
    · rw [(h.accepted k ha).2]
      refine ⟨R.p.reset_pos.trans_le (le_max_left _ _), max_le R.p.reset_le ?_⟩
      unfold expanded
      split
      · exact min_le_left _ _
      · exact ih.2
    · rw [(h.rejected k ha).2]
      exact ⟨mul_pos R.p.dec ih.1, (mul_le_of_le_one_left ih.1.le R.p.dec_lt.le).trans ih.2⟩

def history : History where
  toParams := R.p
  θ k := P.θ (R.q k)
  φ k := T.φ (R.q k)
  δ := R.δ
  V := R.V
  F := R.F
  pos k := (h.radii k).1
  bounded k := (h.radii k).2
  lower _ := violation_nonneg _ _
  lowerF _ := mul_nonneg (by norm_num) (T.psd _)
  vdrop k hv := by
    rw [(h.accepted k (.inl hv)).1, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hv.1.le R.p.eta.le).trans hv.2
  fdrop k hf := by
    rw [(h.accepted k (.inr hf)).1, mul_assoc]
    exact ⟨hf.2.2.2, (mul_le_mul_of_nonneg_left hf.2.1.le R.p.eta.le).trans hf.2.2.1⟩
  accept k ha := by rw [(h.accepted k ha).2]; exact le_max_left _ _
  reject k hr := by rw [(h.rejected k hr).1]; exact ⟨rfl,rfl,(h.rejected k hr).2⟩

/-- Explicit dependence on the number of contractions in each interval. -/
theorem endpoint_bound
    (stop : ∀ k, ¬ (R.V k ∨ R.F k) → P.test R.p (R.q k) (R.d k) (R.δ k))
    {a b : ℕ → ℕ} (hb : h.history.Blocks a b) (j : ℕ) :
    let A := X.scale R.p * (R.p.c + R.p.κ)
    let B := X.scale R.p * (Fintype.card ι : ℝ) *
      (P.L / 2 + P.C R.p.cap / (1 - R.p.η))
    let n := b j - a j
    R.G (b j) ≤ A * R.p.cap ^ (R.p.α - 1) * R.p.γ ^ ((R.p.α - 1) * (n : ℝ)) +
      B * R.p.cap * R.p.γ ^ n := by
  intro A B n
  have hp := R.p.reset_pos.trans_le R.p.reset_le
  have hd : 0 < X.scale R.p := hp.trans_le (le_max_right _ _)
  have hc := R.p.cpos
  have hk := R.p.kappa
  have he := sub_pos.mpr R.p.eta_lt
  have hC := P.C_nonneg hp.le
  have hL : 0 ≤ P.L := by unfold Constraints.L; positivity
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hγ := R.p.dec
  have hr : ¬ (R.V (b j) ∨ R.F (b j)) := hb.rejected j _ (hb.valid j) le_rfl
  have hm : R.δ (b j) ≤ R.p.cap * R.p.γ ^ n := by
    have eq : R.δ (b j) = R.p.γ ^ n * R.δ (a j) := h.history.block_radius hb j
    rw [eq, mul_comm]
    exact mul_le_mul_of_nonneg_right (h.radii _).2 (pow_nonneg hγ.le _)
  apply (rejected_step_bound P R.p (h.feasible _) (h.trial _) (h.radii _).1
    (h.radii _).2 (stop _ hr) (fun hv => hr (.inl hv))).trans
  have ht := Real.rpow_le_rpow (h.radii _).1.le hm (sub_pos.mpr R.p.alpha).le
  rw [Real.mul_rpow hp.le (pow_nonneg hγ.le _)] at ht
  rw [mul_comm (R.p.α - 1) (n : ℝ), Real.rpow_mul hγ.le, Real.rpow_natCast,
    mul_assoc A, mul_assoc B]
  exact add_le_add (mul_le_mul_of_nonneg_left ht hA) (mul_le_mul_of_nonneg_left hm hB)

theorem gap_limit (stop : ∀ k, ¬ (R.V k ∨ R.F k) → P.test R.p (R.q k) (R.d k) (R.δ k))
    {a b : ℕ → ℕ} (hb : h.history.Blocks a b) :
    Tendsto (fun j => R.G (b j)) atTop (𝓝 0) := by
  have ht : Tendsto (fun j => R.δ (b j)) atTop (𝓝 0) := h.history.block_limit hb
  have hα := sub_pos.mpr R.p.alpha
  have hp := ((Real.continuous_rpow_const hα.le).tendsto (0 : ℝ)).comp ht
  rw [Real.zero_rpow hα.ne'] at hp
  let A := X.scale R.p * (R.p.c + R.p.κ)
  let B := X.scale R.p * (Fintype.card ι : ℝ) * (P.L / 2 + P.C R.p.cap / (1-R.p.η))
  have hu : Tendsto (fun j => A * R.δ (b j) ^ (R.p.α-1) + B * R.δ (b j)) atTop (𝓝 0) := by
    simpa using (hp.const_mul A).add (ht.const_mul B)
  refine squeeze_zero (fun j => X.gap_nonneg (h.feasible _) _) (fun j => ?_) hu
  have hr : ¬ (R.V (b j) ∨ R.F (b j)) := hb.rejected j _ (hb.valid j) le_rfl
  exact rejected_step_bound P R.p (h.feasible _) (h.trial _) (h.radii _).1
    (h.radii _).2 (stop _ hr) (fun hv => hr (.inl hv))

theorem liminf_zero {a b : ℕ → ℕ} (hb : h.history.Blocks a b)
    (hg : Tendsto (fun j => R.G (b j)) atTop (𝓝 0)) : liminf R.G atTop = 0 := by
  have ht : Tendsto b atTop atTop :=
    tendsto_atTop_mono (fun j => show b j - a j + 1 - 1 ≤ b j by omega)
      ((tendsto_sub_atTop_nat 1).comp hb.lengths)
  have hn : ∀ᶠ k in atTop, 0 ≤ R.G k :=
    Eventually.of_forall fun k => X.gap_nonneg (h.feasible k) _
  have hu (x : ℝ) (hx : ∀ᶠ k in atTop, x ≤ R.G k) : x ≤ 0 :=
    ge_of_tendsto hg (ht.eventually hx)
  exact le_antisymm (liminf_le_of_le ⟨0, hn⟩ hu) (le_liminf_of_le ⟨0, hu⟩ hn)

include h in
theorem stationary {b : ℕ → ℕ} (hg : Tendsto (fun j => R.G (b j)) atTop (𝓝 0))
    {q : Vec ι} {s : ℕ → ℕ} (hs : StrictMono s)
    (hl : Tendsto (fun j => R.q (b (s j))) atTop (𝓝 q)) :
    q ∈ X.carrier ∧ -gradient P.θ q ∈ normalCone X.carrier q := by
  have hm := Eventually.of_forall (f := atTop) (fun j => h.feasible (b (s j)))
  have hq := X.compact.isClosed.mem_of_tendsto hl hm
  refine ⟨hq, ?_⟩
  rw [(P.gradient_at hq).gradient]
  intro x hx
  have ht := (P.grad_cont q hq).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hl,hm⟩)
  have hh := le_of_tendsto_of_tendsto (ht.inner (𝕜 := ℝ) (hl.sub (tendsto_const_nhds (x := x))))
    (hg.comp hs.tendsto_atTop) (Eventually.of_forall fun j =>
      X.le_gap hx (R.q (b (s j))) (P.grad (R.q (b (s j)))))
  rwa [inner_neg_left, ← inner_neg_right, neg_sub]

/-- Every sequence of long disjoint rejection intervals has stationary
cluster points. No claim of stationarity is made for the entire sequence. -/
theorem outer_convergence
    (stop : ∀ k, ¬ (R.V k ∨ R.F k) → P.test R.p (R.q k) (R.d k) (R.δ k)) :
    (∃ a b, h.history.Blocks a b) ∧ liminf R.G atTop = 0 ∧
    ∀ a b, h.history.Blocks a b →
      Tendsto (fun j => R.δ (b j)) atTop (𝓝 0) ∧
      Tendsto (fun j => R.G (b j)) atTop (𝓝 0) ∧
      (∃ q ∈ X.carrier, ∃ s : ℕ → ℕ, StrictMono s ∧
        Tendsto (fun j => R.q (b (s j))) atTop (𝓝 q)) ∧
      ∀ (q : Vec ι) (s : ℕ → ℕ), StrictMono s →
        Tendsto (fun j => R.q (b (s j))) atTop (𝓝 q) →
          q ∈ X.carrier ∧ -gradient P.θ q ∈ normalCone X.carrier q := by
  obtain ⟨a,b,hb,_⟩ := h.history.long_rejection_blocks
  refine ⟨⟨a,b,hb⟩, h.liminf_zero hb (h.gap_limit stop hb), ?_⟩
  intro u v hv
  have hg := h.gap_limit stop hv
  refine ⟨h.history.block_limit hv, hg, ?_, fun _ _ => h.stationary hg⟩
  exact X.compact.tendsto_subseq (fun j => h.feasible (v j))

end Rules
end Run
end LVO.Paper
