import MathProject.Theory

/-! Lemmas 3 and 4. Only consequences of the two update rules are used here.
The concrete solver instantiates these inequalities in Outer. -/
noncomputable section
namespace LVO.Paper
open Filter Topology


structure Params where
  α : ℝ
  η : ℝ
  c : ℝ
  σ : ℝ
  κ : ℝ
  γ : ℝ
  reset : ℝ
  cap : ℝ
  alpha : 1 < α
  eta : 0 < η
  eta_lt : η < 1
  cpos : 0 < c
  sigma : 0 < σ
  kappa : 0 < κ
  dec : 0 < γ
  dec_lt : γ < 1
  reset_pos : 0 < reset
  reset_le : reset ≤ cap

structure History extends Params where
  θ : ℕ → ℝ
  φ : ℕ → ℝ
  δ : ℕ → ℝ
  V : ℕ → Prop
  F : ℕ → Prop
  pos : ∀ k, 0 < δ k
  bounded : ∀ k, δ k ≤ cap
  lower : ∀ k, 0 ≤ θ k
  lowerF : ∀ k, 0 ≤ φ k
  vdrop : ∀ k, V k → η * c * δ k ^ α ≤ θ k - θ (k+1)
  fdrop : ∀ k, F k → θ (k+1) ≤ θ k ∧ η * σ * δ k ^ α ≤ φ k - φ (k+1)
  accept : ∀ k, V k ∨ F k → reset ≤ δ (k+1)
  reject : ∀ k, ¬ (V k ∨ F k) →
    θ (k+1) = θ k ∧ φ (k+1) = φ k ∧ δ (k+1) = γ * δ k

namespace History
variable (H : History)

open Classical in
def weight (k : ℕ) := if H.V k then H.δ k ^ H.α else 0
open Classical in
def dropV (k : ℕ) := if H.V k then H.θ k - H.θ (k+1) else 0

theorem decrease (k : ℕ) :
    0 ≤ H.weight k ∧ H.η * H.c * H.weight k ≤ H.dropV k ∧
      H.dropV k ≤ H.θ k - H.θ (k+1) := by
  by_cases hv : H.V k
  · simpa [weight, dropV, hv] using
      And.intro (Real.rpow_nonneg (H.pos k).le H.α) (H.vdrop k hv)
  have h : H.θ (k+1) ≤ H.θ k := by
    by_cases hf : H.F k
    · exact (H.fdrop k hf).1
    · exact (H.reject k (not_or.mpr ⟨hv,hf⟩)).1.le
  simp [weight, dropV, hv, h]

theorem violation_summability :
    Antitone H.θ ∧ ∃ t : ℝ, 0 ≤ t ∧ Tendsto H.θ atTop (𝓝 t) ∧
    Summable H.weight ∧ Summable H.dropV ∧
    H.η * H.c * (∑' k, H.weight k) ≤ ∑' k, H.dropV k ∧
    (∑' k, H.dropV k) ≤ H.θ 0 - t ∧ H.θ 0 - t ≤ H.θ 0 ∧
    ∀ ε > 0, {k | H.V k ∧ ε ≤ H.δ k}.Finite := by
  have hc := mul_pos H.eta H.cpos
  have h0 (k : ℕ) := (mul_nonneg hc.le (H.decrease k).1).trans (H.decrease k).2.1
  have hd (k : ℕ) := (h0 k).trans (H.decrease k).2.2
  have ha := antitone_nat_of_succ_le fun k => sub_nonneg.mp (hd k)
  have ht := tendsto_atTop_ciInf ha ⟨0, by rintro _ ⟨i,rfl⟩; exact H.lower i⟩
  have hn := ge_of_tendsto' ht H.lower
  have hs : HasSum (fun k => H.θ k - H.θ (k+1)) (H.θ 0 - ⨅ k, H.θ k) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hd]
    simpa only [Finset.sum_range_sub'] using tendsto_const_nhds (x := H.θ 0) |>.sub ht
  have hdv := Summable.of_nonneg_of_le h0 (fun k => (H.decrease k).2.2) hs.summable
  have hw := Summable.of_nonneg_of_le (fun k => mul_nonneg hc.le (H.decrease k).1)
    (fun k => (H.decrease k).2.1) hdv
  have hw' : Summable H.weight := (summable_mul_left_iff hc.ne').mp hw
  refine ⟨ha, _, hn, ht, hw', hdv, ?_, ?_, sub_le_self _ hn, ?_⟩
  · rw [← tsum_mul_left]
    exact hw.tsum_le_tsum (fun k => (H.decrease k).2.1) hdv
  · exact (hdv.tsum_le_tsum (fun k => (H.decrease k).2.2) hs.summable).trans_eq hs.tsum_eq
  · intro ε he
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hw'.tendsto_atTop_zero.eventually
      (gt_mem_nhds (Real.rpow_pos_of_pos he H.α)))
    apply (Set.finite_Iio N).subset
    rintro k ⟨hv,hk⟩
    change k < N
    apply lt_of_not_ge
    intro h
    have hh := hN k h
    simp only [weight, hv, ↓reduceIte] at hh
    exact hh.not_ge (Real.rpow_le_rpow he.le hk (by linarith [H.alpha]))

/-- Quantitative bound at the end of Lemma 3, for the entire threshold set. -/
theorem violation_count (ε : ℝ) (he : 0 < ε) :
    ∃ S : Finset ℕ, (∀ k, k ∈ S ↔ H.V k ∧ ε ≤ H.δ k) ∧
      (S.card : ℝ) ≤ H.θ 0 / (H.η * H.c * ε ^ H.α) := by
  obtain ⟨_,t,_,_,hw,_,hs,hb,h0,hfin⟩ := H.violation_summability
  let S := (hfin ε he).toFinset
  have hm (k : ℕ) : k ∈ S ↔ H.V k ∧ ε ≤ H.δ k := (hfin ε he).mem_toFinset
  refine ⟨S, hm, (le_div_iff₀ (mul_pos (mul_pos H.eta H.cpos)
    (Real.rpow_pos_of_pos he H.α))).mpr ?_⟩
  have hsum : (S.card : ℝ) * ε ^ H.α ≤ ∑' k, H.weight k := by
    calc
      _ = ∑ _k ∈ S, ε ^ H.α := by simp
      _ ≤ ∑ k ∈ S, H.weight k := by
        apply Finset.sum_le_sum
        intro k hk
        obtain ⟨hv,hk'⟩ := (hm k).mp hk
        simp only [weight, hv, ↓reduceIte]
        exact Real.rpow_le_rpow he.le hk' (by linarith [H.alpha])
      _ ≤ _ := hw.sum_le_tsum S (fun k _ => (H.decrease k).1)
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hsum (mul_pos H.eta H.cpos).le).trans
    (hs.trans (hb.trans h0))

/-- A positive lower bound would eliminate violation acceptances, then objective
acceptances by convergence of the objective on that tail, then contradict contraction. -/
theorem arbitrarily_small (ε : ℝ) (he : 0 < ε) (K : ℕ) :
    ∃ k ≥ K, H.δ k < ε := by
  by_contra! h
  obtain ⟨_, t, _, _, _, _, _, _, _, hfin⟩ := H.violation_summability
  obtain ⟨B,hB⟩ := (hfin ε he).bddAbove
  let M := K+B+1
  have hv (k : ℕ) (hk : M ≤ k) : ¬ H.V k := by
    intro v
    have : k ≤ B := hB (show k ∈ {j | H.V j ∧ ε ≤ H.δ j} from
      ⟨v, h k (by unfold M at hk; omega)⟩)
    unfold M at hk
    omega
  let f (i : ℕ) := H.φ (M+i)
  have ha : Antitone f := by
    apply antitone_nat_of_succ_le
    intro i
    change H.φ (M+i+1) ≤ H.φ (M+i)
    by_cases hf : H.F (M+i)
    · exact sub_nonneg.mp ((mul_nonneg (mul_pos H.eta H.sigma).le
        (Real.rpow_nonneg (H.pos _).le _)).trans (H.fdrop _ hf).2)
    · exact (H.reject _ (not_or.mpr ⟨hv _ (by omega),hf⟩)).2.1.le
  have ht := tendsto_atTop_ciInf ha ⟨0, by rintro _ ⟨i,rfl⟩; exact H.lowerF _⟩
  have hz : Tendsto (fun i => f i - f (i+1)) atTop (𝓝 0) := by
    simpa using ht.sub ((tendsto_add_atTop_iff_nat 1).mpr ht)
  obtain ⟨I,hI⟩ := eventually_atTop.1 (hz.eventually
    (gt_mem_nhds (mul_pos (mul_pos H.eta H.sigma) (Real.rpow_pos_of_pos he H.α))))
  have hr (i : ℕ) : H.δ (M+(I+i)+1) = H.γ * H.δ (M+(I+i)) := by
    apply (H.reject _ (not_or.mpr ⟨hv _ (by omega), ?_⟩)).2.2
    intro hf
    exact (hI (I+i) (by omega)).not_ge ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow he.le (h (M+(I+i)) (by unfold M; omega))
        (by linarith [H.alpha] : 0 ≤ H.α)) (mul_pos H.eta H.sigma).le).trans
        (H.fdrop _ hf).2)
  have eq (i : ℕ) : H.δ (M+(I+i)) = H.γ ^ i * H.δ (M+I) := by
    induction i with
    | zero => simp
    | succ i ih => rw [← Nat.add_assoc I i 1, ← Nat.add_assoc, hr, ih, pow_succ]; ring
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one H.dec.le H.dec_lt).mul_const (H.δ (M+I))
  have hh := ge_of_tendsto' hl fun i => (h (M+(I+i)) (by unfold M; omega)).trans_eq (eq i)
  simpa using he.not_ge (by simpa using hh)

def Rejected (k : ℕ) := ¬ (H.V k ∨ H.F k)

theorem after_accept (i n : ℕ) (hi : H.V i ∨ H.F i) :
    H.γ ^ n * H.reset ≤ H.δ (i+1+n) := by
  induction n with
  | zero => simpa using H.accept i hi
  | succ n ih =>
    by_cases h : H.V (i+1+n) ∨ H.F (i+1+n)
    · exact (mul_le_of_le_one_left H.reset_pos.le
        (pow_le_one₀ H.dec.le H.dec_lt.le)).trans (H.accept _ h)
    · rw [← Nat.add_assoc, (H.reject _ h).2.2, pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left ih H.dec.le

structure Blocks (a b : ℕ → ℕ) : Prop where
  valid : ∀ j, a j ≤ b j
  rejected : ∀ j k, a j ≤ k → k ≤ b j → H.Rejected k
  disjoint : Pairwise fun i j => Disjoint (Set.Icc (a i) (b i)) (Set.Icc (a j) (b j))
  lengths : Tendsto (fun j => b j - a j + 1) atTop atTop

theorem block_radius {a b : ℕ → ℕ} (h : H.Blocks a b) (j : ℕ) :
    H.δ (b j) = H.γ ^ (b j - a j) * H.δ (a j) := by
  have e (n : ℕ) (hn : a j + n ≤ b j) : H.δ (a j+n) = H.γ ^ n * H.δ (a j) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← Nat.add_assoc, (H.reject _ (h.rejected j _ (by omega) (by omega))).2.2,
        ih (by omega), pow_succ', mul_assoc]
  simpa [Nat.add_sub_of_le (h.valid j)] using e (b j - a j) (by have := h.valid j; omega)

theorem block_limit {a b : ℕ → ℕ} (h : H.Blocks a b) :
    Tendsto (fun j => H.δ (b j)) atTop (𝓝 0) := by
  apply Theory.rejection_blocks_radius_limit_exact H.dec H.dec_lt
    (H.reset_pos.le.trans H.reset_le) h.lengths (fun j => (H.pos _).le)
  intro j
  rw [H.block_radius h j, Nat.add_sub_cancel]
  exact mul_le_mul_of_nonneg_left (H.bounded _) (pow_nonneg H.dec.le _)

theorem long_rejection_blocks :
    ∃ a b, H.Blocks a b ∧ Tendsto (fun j => H.δ (b j)) atTop (𝓝 0) := by
  have hex (j K : ℕ) : ∃ a ≥ K, ∀ k, a ≤ k → k ≤ a+j → H.Rejected k := by
    obtain ⟨n, hn, hs⟩ := H.arbitrarily_small _ (mul_pos (pow_pos H.dec j) H.reset_pos)
      (K+j+1)
    refine ⟨n-(j+1), by omega, ?_⟩
    intro k hk hk' ha
    have h := H.after_accept k (n-(k+1)) ha
    rw [Nat.add_sub_of_le (by omega : k+1 ≤ n)] at h
    exact hs.not_ge ((mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one H.dec.le H.dec_lt.le (by omega : n-(k+1) ≤ j))
      H.reset_pos.le).trans h)
  choose nextA hge hr using hex
  let a : ℕ → ℕ := Nat.rec (nextA 0 0) fun j prev => nextA (j+1) (prev+j+1)
  let b (j : ℕ) := a j + j
  have sep (j : ℕ) : b j < a (j+1) := hge (j+1) (b j+1)
  have mono : StrictMono a := strictMono_nat_of_lt_succ fun j =>
    lt_of_le_of_lt (Nat.le_add_right _ _) (sep j)
  have h : H.Blocks a b := by
    refine ⟨fun j => Nat.le_add_right _ _, ?_, ?_, ?_⟩
    · intro j
      cases j with
      | zero => exact hr 0 0
      | succ j => exact hr (j+1) (b j+1)
    · intro i j hij
      apply Set.disjoint_left.mpr
      intro k hi hj
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · exact (lt_of_lt_of_le (sep i) (mono.monotone hlt)).not_ge (hj.1.trans hi.2)
      · exact (lt_of_lt_of_le (sep j) (mono.monotone hlt)).not_ge (hi.1.trans hj.2)
    · exact tendsto_atTop_mono (fun j => show j ≤ b j - a j + 1 by unfold b; omega)
        tendsto_id
  exact ⟨a, b, h, H.block_limit h⟩

end History
end LVO.Paper
