import OMAReductions.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R2
import Mathlib

-- Source: adapted from https://github.com/kimihiro64/Robin1984 (Apache-2.0)
-- and PrimeNumberTheoremAnd (Apache-2.0), formalizing Guy Robin (1984),
-- Jean-Louis Nicolas (1983), and Jeffrey Lagarias (2002).

section S_0
namespace Robin1984.Core
noncomputable def sigmaOneNat (n : Nat) : Nat :=
  ArithmeticFunction.sigma 1 n
noncomputable def NativeRobinInequality (n : Nat) : Prop :=
  (sigmaOneNat n : Real) <
    Real.exp Real.eulerMascheroniConstant * (n : Real) *
      Real.log (Real.log (n : Real))
noncomputable def NativeRobinInequalityAll : Prop :=
  forall n : Nat, 5040 < n -> NativeRobinInequality n
end Robin1984.Core
namespace Robin1984
noncomputable def sigmaOneNat (n : Nat) : Nat :=
  ArithmeticFunction.sigma 1 n
end Robin1984
end S_0

section S_1
namespace Robin1984
noncomputable def abundancy (n : Nat) : Real :=
  (Core.sigmaOneNat n : Real) / (n : Real)
noncomputable def robinBoundRatio (n : Nat) : Real :=
  Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (n : Real))
noncomputable def robinFrontierCutoff (n : Nat) : Real :=
  (Real.log (n : Real) * Real.log (Real.log (n : Real)))⁻¹
theorem robinBoundRatio_pos_of_cutoff
    {n : Nat} (hnCut : 5040 < n) :
    0 < robinBoundRatio n := by
  unfold robinBoundRatio
  have hnPos : (0 : Real) < (n : Real) := by
    exact_mod_cast (Nat.zero_lt_of_lt hnCut)
  have hlogGtOne : (1 : Real) < Real.log (n : Real) := by
    rw [Real.lt_log_iff_exp_lt hnPos]
    exact lt_trans Real.exp_one_lt_three
      (by exact_mod_cast (by omega : 3 < n))
  have hloglogPos : 0 < Real.log (Real.log (n : Real)) :=
    Real.log_pos hlogGtOne
  positivity
theorem log_robinBoundRatio_eq_of_cutoff
    {n : Nat} (hnCut : 5040 < n) :
    Real.log (robinBoundRatio n) =
      Real.eulerMascheroniConstant +
        Real.log (Real.log (Real.log (n : Real))) := by
  unfold robinBoundRatio
  have hnPos : (0 : Real) < (n : Real) := by
    exact_mod_cast (Nat.zero_lt_of_lt hnCut)
  have hlogGtOne : (1 : Real) < Real.log (n : Real) := by
    rw [Real.lt_log_iff_exp_lt hnPos]
    exact lt_trans Real.exp_one_lt_three
      (by exact_mod_cast (by omega : 3 < n))
  have hloglogPos : 0 < Real.log (Real.log (n : Real)) :=
    Real.log_pos hlogGtOne
  rw [Real.log_mul (Real.exp_ne_zero _) (ne_of_gt hloglogPos), Real.log_exp]
theorem robinFrontierCutoff_pos_of_cutoff
    {n : Nat} (hnCut : 5040 < n) :
    0 < robinFrontierCutoff n := by
  have hnPos : (0 : Real) < (n : Real) := by
    exact_mod_cast (Nat.zero_lt_of_lt hnCut)
  have hlogPos : 0 < Real.log (n : Real) := by
    exact Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlogGtOne : (1 : Real) < Real.log (n : Real) := by
    rw [Real.lt_log_iff_exp_lt hnPos]
    exact lt_trans Real.exp_one_lt_three
      (by exact_mod_cast (by omega : 3 < n))
  have hloglogPos : 0 < Real.log (Real.log (n : Real)) :=
    Real.log_pos hlogGtOne
  unfold robinFrontierCutoff
  exact inv_pos.mpr (mul_pos hlogPos hloglogPos)
theorem nativeRobinInequality_iff_abundancy_lt_bound
    {n : Nat} (hn : 0 < n) :
    Core.NativeRobinInequality n <-> abundancy n < robinBoundRatio n := by
  unfold Core.NativeRobinInequality abundancy robinBoundRatio
  have hnReal : (0 : Real) < (n : Real) := by exact_mod_cast hn
  constructor
  . intro h
    have hdiv := div_lt_div_of_pos_right h hnReal
    have hright :
        (Real.exp Real.eulerMascheroniConstant * (n : Real) *
            Real.log (Real.log (n : Real))) / (n : Real) =
          Real.exp Real.eulerMascheroniConstant *
            Real.log (Real.log (n : Real)) := by
      field_simp [hnReal.ne']
    simpa [abundancy, robinBoundRatio, hright] using hdiv
  . intro h
    have hmul := mul_lt_mul_of_pos_right h hnReal
    have hleft :
        ((Core.sigmaOneNat n : Real) / (n : Real)) * (n : Real) =
          (Core.sigmaOneNat n : Real) := by
      field_simp [hnReal.ne']
    have hright :
        (Real.exp Real.eulerMascheroniConstant *
            Real.log (Real.log (n : Real))) * (n : Real) =
          Real.exp Real.eulerMascheroniConstant * (n : Real) *
            Real.log (Real.log (n : Real)) := by
      ring
    simpa [abundancy, robinBoundRatio, hleft, hright] using hmul
theorem robinFrontierCutoff_antitone_above_cutoff
    {n m : Nat} (hnCut : 5040 < n) (hnm : n <= m) :
    robinFrontierCutoff m <= robinFrontierCutoff n := by
  have hnPosNat : 0 < n := Nat.zero_lt_of_lt hnCut
  have hmPosNat : 0 < m := lt_of_lt_of_le hnPosNat hnm
  have hnRealPos : (0 : Real) < (n : Real) := by exact_mod_cast hnPosNat
  have hmRealPos : (0 : Real) < (m : Real) := by exact_mod_cast hmPosNat
  have hnmReal : (n : Real) <= (m : Real) := by exact_mod_cast hnm
  have hlognPos : 0 < Real.log (n : Real) := by
    exact Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hloglognPos : 0 < Real.log (Real.log (n : Real)) := by
    have hlognGtOne : (1 : Real) < Real.log (n : Real) := by
      rw [Real.lt_log_iff_exp_lt hnRealPos]
      exact lt_trans Real.exp_one_lt_three
        (by exact_mod_cast (by omega : 3 < n))
    exact Real.log_pos hlognGtOne
  have hlogLe : Real.log (n : Real) <= Real.log (m : Real) :=
    Real.log_le_log hnRealPos hnmReal
  have hloglogLe :
      Real.log (Real.log (n : Real)) <= Real.log (Real.log (m : Real)) :=
    Real.log_le_log hlognPos hlogLe
  have hlogmPos : 0 < Real.log (m : Real) := lt_of_lt_of_le hlognPos hlogLe
  have hloglogmPos : 0 < Real.log (Real.log (m : Real)) :=
    lt_of_lt_of_le hloglognPos hloglogLe
  have hProd :
      Real.log (n : Real) * Real.log (Real.log (n : Real)) <=
        Real.log (m : Real) * Real.log (Real.log (m : Real)) := by
    exact mul_le_mul hlogLe hloglogLe
      (le_of_lt hloglognPos) (le_of_lt hlogmPos)
  have hnProdPos :
      0 < Real.log (n : Real) * Real.log (Real.log (n : Real)) :=
    mul_pos hlognPos hloglognPos
  have hmProdPos :
      0 < Real.log (m : Real) * Real.log (Real.log (m : Real)) :=
    mul_pos hlogmPos hloglogmPos
  unfold robinFrontierCutoff
  exact (inv_le_inv₀ hmProdPos hnProdPos).2 hProd
theorem sigmaOneNat_pos {n : Nat} (hn : 0 < n) :
    0 < Core.sigmaOneNat n := by
  unfold Core.sigmaOneNat
  exact ArithmeticFunction.sigma_pos 1 n (Nat.ne_of_gt hn)
theorem abundancy_pos {n : Nat} (hn : 0 < n) :
    0 < abundancy n := by
  unfold abundancy
  exact div_pos
    (by exact_mod_cast sigmaOneNat_pos hn)
    (by exact_mod_cast hn)
end Robin1984
end S_1

section S_2
namespace Robin1984
structure Event where
  p : ℕ
  j : ℕ
  hp : Nat.Prime p
  hj : 0 < j
deriving Repr, DecidableEq
namespace Event
noncomputable def gain (e : Event) : ℝ :=
  Real.log ((1 - (e.p : ℝ) ^ (-(e.j + 1 : ℤ))) /
    (1 - (e.p : ℝ) ^ (-(e.j : ℤ))))
noncomputable def threshold (e : Event) : ℝ :=
  e.gain / Real.log e.p
lemma prime_pos (e : Event) : 0 < (e.p : ℝ) := by
  exact_mod_cast Nat.Prime.pos e.hp
lemma log_prime_pos (e : Event) : 0 < Real.log (e.p : ℝ) := by
  exact Real.log_pos (by exact_mod_cast e.hp.one_lt)
lemma threshold_mul_log (e : Event) :
    e.threshold * Real.log e.p = e.gain := by
  unfold threshold
  field_simp [ne_of_gt e.log_prime_pos]
lemma gain_eq_firstLayerContinuousGain_of_j_eq_one
    {e : Event}
    (hj : e.j = 1) :
    e.gain = Real.log (1 + (e.p : ℝ)⁻¹) := by
  unfold gain
  rw [hj]
  have hpne : (e.p : ℝ) ≠ 0 := ne_of_gt e.prime_pos
  have hpone : (e.p : ℝ) ≠ 1 := by
    have hpgt : (1 : ℝ) < e.p := by exact_mod_cast e.hp.one_lt
    exact ne_of_gt hpgt
  have hden : 1 - (e.p : ℝ) ^ (-(1 : ℤ)) ≠ 0 := by
    have hpgt : (1 : ℝ) < e.p := by exact_mod_cast e.hp.one_lt
    have hinvlt : (e.p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpgt
    rw [zpow_neg, zpow_one]
    linarith
  have hratio :
      (1 - ((e.p : ℝ) ^ 2)⁻¹) / (1 - ((e.p : ℝ))⁻¹) =
        1 + 1 / (e.p : ℝ) := by
    have hden' : -1 + (e.p : ℝ) ≠ 0 := by
      intro h
      apply hpone
      linarith
    field_simp [hpne, hden']
    ring
  norm_num
  exact (congrArg Real.log hratio).trans (by simp [one_div])
lemma threshold_eq_firstLayer_of_j_eq_one
    {e : Event}
    (hj : e.j = 1) :
    e.threshold = Real.log (1 + (e.p : ℝ)⁻¹) / Real.log (e.p : ℝ) := by
  unfold threshold
  rw [gain_eq_firstLayerContinuousGain_of_j_eq_one hj]
end Event
end Robin1984
end S_2

section S_3
namespace Robin1984
structure CAState where
  logN : ℝ
  logSigmaOverN : ℝ
def zeroCAState : CAState where
  logN := 0
  logSigmaOverN := 0
noncomputable def lyapunov (s : CAState) : ℝ :=
  Real.eulerMascheroniConstant + Real.log (Real.log s.logN) - s.logSigmaOverN
noncomputable def applyPacket (s : CAState) (events : Finset Event) : CAState where
  logN := s.logN + (∑ e ∈ events, Real.log (e.p : ℝ))
  logSigmaOverN := s.logSigmaOverN + (∑ e ∈ events, e.gain)
noncomputable def eventLogMass (events : Finset Event) : ℝ :=
  ∑ e ∈ events, Real.log (e.p : ℝ)
def primesUpToSet (P : ℕ) : Finset ℕ :=
  (Finset.range (P + 1)).filter Nat.Prime
def layerEventOfPrime (p j : ℕ) (hp : Nat.Prime p) (hj : 0 < j) : Event where
  p := p
  j := j
  hp := hp
  hj := hj
noncomputable def eventGainSum (events : Finset Event) : ℝ :=
  ∑ e ∈ events, e.gain
end Robin1984
end S_3

section S_4
namespace Robin1984
noncomputable def eventReducedWeight (lambda : Real) (e : Event) : Real :=
  e.gain - lambda * Real.log (e.p : Real)
theorem eventReducedWeight_eq_threshold_sub_mul
    (lambda : Real) (e : Event) :
    eventReducedWeight lambda e =
      (e.threshold - lambda) * Real.log (e.p : Real) := by
  unfold eventReducedWeight
  rw [← e.threshold_mul_log]
  ring
theorem eventReducedWeight_nonneg_iff_threshold
    (lambda : Real) (e : Event) :
    0 <= eventReducedWeight lambda e <-> lambda <= e.threshold := by
  unfold eventReducedWeight
  constructor
  · intro h
    have hmul : lambda * Real.log (e.p : Real) <=
        e.threshold * Real.log (e.p : Real) := by
      rw [e.threshold_mul_log]
      linarith
    have hmulLeft :
        Real.log (e.p : Real) * lambda <=
          Real.log (e.p : Real) * e.threshold := by
      simpa [mul_comm] using hmul
    exact (mul_le_mul_iff_right₀ e.log_prime_pos).mp hmulLeft
  · intro h
    have hmulLeft :
        Real.log (e.p : Real) * lambda <=
          Real.log (e.p : Real) * e.threshold :=
      (mul_le_mul_iff_right₀ e.log_prime_pos).mpr h
    have hmul : lambda * Real.log (e.p : Real) <=
        e.threshold * Real.log (e.p : Real) := by
      simpa [mul_comm] using hmulLeft
    rw [e.threshold_mul_log] at hmul
    linarith
theorem eventReducedWeight_nonpos_iff_threshold
    (lambda : Real) (e : Event) :
    eventReducedWeight lambda e <= 0 <-> e.threshold <= lambda := by
  rw [eventReducedWeight_eq_threshold_sub_mul]
  constructor
  · intro h
    have hgap :
        e.threshold - lambda <= 0 := by
      have hmul :
          (e.threshold - lambda) * Real.log (e.p : Real) <=
            0 * Real.log (e.p : Real) := by
        simpa using h
      exact (mul_le_mul_iff_right₀ e.log_prime_pos).mp
        (by simpa [mul_comm] using hmul)
    linarith
  · intro h
    have hgap : e.threshold - lambda <= 0 := by linarith
    have hmul :
        (e.threshold - lambda) * Real.log (e.p : Real) <=
          0 * Real.log (e.p : Real) :=
      by
        simpa [mul_comm] using
          ((mul_le_mul_iff_right₀ e.log_prime_pos).mpr hgap)
    simpa using hmul
theorem eventReducedWeight_eq_zero_of_threshold_eq
    {lambda : Real} {e : Event} (hTie : e.threshold = lambda) :
    eventReducedWeight lambda e = 0 := by
  rw [eventReducedWeight_eq_threshold_sub_mul, hTie]
  ring
noncomputable def eventPacketReducedWeight
    (lambda : Real) (events : Finset Event) : Real :=
  ∑ e ∈ events, eventReducedWeight lambda e
theorem eventPacketReducedWeight_eq_eventGainSum_sub
    (lambda : Real) (events : Finset Event) :
    eventPacketReducedWeight lambda events =
      eventGainSum events - lambda * eventLogMass events := by
  unfold eventPacketReducedWeight eventReducedWeight eventGainSum eventLogMass
  rw [Finset.sum_sub_distrib]
  rw [Finset.mul_sum]
noncomputable def eventGainRatio (q : Real) (j : Nat) : Real :=
  (1 - q ^ (j + 1)) / (1 - q ^ j)
theorem eventGainRatio_pos
    {q : Real} (hq0 : 0 < q) (hq1 : q < 1)
    {j : Nat} (hj : 0 < j) :
    0 < eventGainRatio q j := by
  unfold eventGainRatio
  have hq0le : 0 <= q := le_of_lt hq0
  have hjne : j ≠ 0 := Nat.ne_of_gt hj
  have hj1ne : j + 1 ≠ 0 := Nat.succ_ne_zero j
  have hpowj_lt : q ^ j < 1 :=
    (pow_lt_one_iff_of_nonneg hq0le hjne).mpr hq1
  have hpowj1_lt : q ^ (j + 1) < 1 :=
    (pow_lt_one_iff_of_nonneg hq0le hj1ne).mpr hq1
  exact div_pos (by linarith) (by linarith)
theorem eventGainRatio_step_le
    {q : Real} (hq0 : 0 < q) (hq1 : q < 1)
    {j : Nat} (hj : 0 < j) :
    eventGainRatio q (j + 1) <= eventGainRatio q j := by
  unfold eventGainRatio
  have hq0le : 0 <= q := le_of_lt hq0
  have hjne : j ≠ 0 := Nat.ne_of_gt hj
  have hj1ne : j + 1 ≠ 0 := Nat.succ_ne_zero j
  have hpowj_lt : q ^ j < 1 :=
    (pow_lt_one_iff_of_nonneg hq0le hjne).mpr hq1
  have hpowj1_lt : q ^ (j + 1) < 1 :=
    (pow_lt_one_iff_of_nonneg hq0le hj1ne).mpr hq1
  have hdenj : 0 < 1 - q ^ j := by linarith
  have hdenj1 : 0 < 1 - q ^ (j + 1) := by linarith
  have hsq : 0 <= q ^ j * (1 - q) ^ 2 :=
    mul_nonneg (pow_nonneg hq0le j) (sq_nonneg (1 - q))
  field_simp [hdenj.ne', hdenj1.ne']
  ring_nf
  nlinarith [hsq]
theorem eventGainRatio_le_of_le
    {q : Real} (hq0 : 0 < q) (hq1 : q < 1)
    {j k : Nat} (hj : 0 < j) (hjk : j <= k) :
    eventGainRatio q k <= eventGainRatio q j := by
  induction hjk with
  | refl => exact le_rfl
  | step hm ih =>
      have hmpos : 0 < _ := lt_of_lt_of_le hj hm
      exact le_trans (eventGainRatio_step_le hq0 hq1 hmpos) ih
theorem event_gain_eq_log_eventGainRatio (e : Event) :
    e.gain = Real.log (eventGainRatio ((e.p : Real)⁻¹) e.j) := by
  unfold Event.gain eventGainRatio
  have hExp1 :
      -((e.j : Int) + 1) = -(((e.j + 1 : Nat) : Int)) := by
    omega
  have hExp0 : -((e.j : Int)) = -(((e.j : Nat) : Int)) := rfl
  rw [hExp1, hExp0]
  rw [zpow_neg, zpow_natCast, inv_pow]
  rw [zpow_neg, zpow_natCast, inv_pow]
theorem event_gain_antitone_same_prime
    {e f : Event} (hSame : e.p = f.p) (hLayer : e.j <= f.j) :
    f.gain <= e.gain := by
  let q : Real := (e.p : Real)⁻¹
  have hq0 : 0 < q := by
    dsimp [q]
    exact inv_pos.mpr e.prime_pos
  have hpgt : (1 : Real) < (e.p : Real) := by
    exact_mod_cast e.hp.one_lt
  have hq1 : q < 1 := by
    dsimp [q]
    exact inv_lt_one_of_one_lt₀ hpgt
  have hle : eventGainRatio q f.j <= eventGainRatio q e.j :=
    eventGainRatio_le_of_le hq0 hq1 e.hj hLayer
  have hpos : 0 < eventGainRatio q f.j :=
    eventGainRatio_pos hq0 hq1 f.hj
  rw [event_gain_eq_log_eventGainRatio e,
    event_gain_eq_log_eventGainRatio f]
  change
    Real.log (eventGainRatio ((f.p : Real)⁻¹) f.j) <=
      Real.log (eventGainRatio q e.j)
  rw [← hSame]
  exact Real.log_le_log hpos hle
theorem event_threshold_antitone_same_prime
    {e f : Event} (hSame : e.p = f.p) (hLayer : e.j <= f.j) :
    f.threshold <= e.threshold := by
  unfold Event.threshold
  have hgain := event_gain_antitone_same_prime hSame hLayer
  have hlogpos : 0 < Real.log (e.p : Real) := e.log_prime_pos
  have hlogeq : Real.log (f.p : Real) = Real.log (e.p : Real) := by
    rw [← hSame]
  rw [hlogeq]
  exact (div_le_div_iff_of_pos_right hlogpos).mpr hgain
end Robin1984
namespace Robin1984
noncomputable def caObjective (eps : Real) (n : Nat) : Real :=
  (sigmaOneNat n : Real) /
    ((n : Real) ^ (1 + eps))
noncomputable def caLogObjective (eps : Real) (n : Nat) : Real :=
  Real.log (caObjective eps n)
noncomputable def IsColossallyAbundantWith (n : Nat) (eps : Real) : Prop :=
  0 < eps ∧ 1 < n ∧
    ∀ k : Nat, 1 < k -> caObjective eps k <= caObjective eps n
theorem IsColossallyAbundantWith.eps_pos
    {n : Nat} {eps : Real} (h : IsColossallyAbundantWith n eps) :
    0 < eps := h.1
theorem IsColossallyAbundantWith.one_lt
    {n : Nat} {eps : Real} (h : IsColossallyAbundantWith n eps) :
    1 < n := h.2.1
theorem IsColossallyAbundantWith.objective_max
    {n : Nat} {eps : Real} (h : IsColossallyAbundantWith n eps)
    {k : Nat} (hk : 1 < k) :
    caObjective eps k <= caObjective eps n := h.2.2 k hk
theorem exists_colossallyAbundantWith_of_tail_le_two
    {eps : Real} (heps : 0 < eps) {B : Nat} (hB : 2 <= B)
    (hTail :
      ∀ k : Nat, B < k -> caObjective eps k <= caObjective eps 2) :
    ∃ m : Nat, IsColossallyAbundantWith m eps := by
  classical
  let candidates : Finset Nat :=
    (Finset.range (B + 1)).filter (fun k => 1 < k)
  have h2Candidates : 2 ∈ candidates := by
    unfold candidates
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hB), by norm_num⟩
  have hCandidatesNonempty : candidates.Nonempty := ⟨2, h2Candidates⟩
  rcases Finset.exists_max_image candidates (fun k => caObjective eps k)
      hCandidatesNonempty with
    ⟨m, hmCandidates, hmMax⟩
  have hmOne : 1 < m := (Finset.mem_filter.mp hmCandidates).2
  refine ⟨m, heps, hmOne, ?_⟩
  intro k hk
  by_cases hkB : k <= B
  · have hkCandidates : k ∈ candidates := by
      unfold candidates
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hkB), hk⟩
    exact hmMax k hkCandidates
  · have hTailK : caObjective eps k <= caObjective eps 2 :=
      hTail k (Nat.lt_of_not_ge hkB)
    have hTwoLeM : caObjective eps 2 <= caObjective eps m :=
      hmMax 2 h2Candidates
    exact le_trans hTailK hTwoLeM
theorem exists_colossallyAbundantWith_of_eventual_tail_le_two
    {eps : Real} (heps : 0 < eps)
    (hTail :
      ∃ B : Nat, ∀ k : Nat, B < k -> caObjective eps k <= caObjective eps 2) :
    ∃ m : Nat, IsColossallyAbundantWith m eps := by
  rcases hTail with ⟨B, hTailB⟩
  exact exists_colossallyAbundantWith_of_tail_le_two heps
    (B := max 2 B) (le_max_left 2 B)
    (fun k hk => hTailB k (lt_of_le_of_lt (le_max_right 2 B) hk))
theorem caObjective_pos {eps : Real} {n : Nat} (hn : 0 < n) :
    0 < caObjective eps n := by
  unfold caObjective
  exact div_pos
    (by exact_mod_cast sigmaOneNat_pos hn)
    (Real.rpow_pos_of_pos (by exact_mod_cast hn) (1 + eps))
theorem exists_colossallyAbundantWith_of_tendsto_caObjective_zero
    {eps : Real} (heps : 0 < eps)
    (hTendsto :
      Filter.Tendsto (fun k : Nat => caObjective eps k) Filter.atTop
        (nhds 0)) :
    ∃ m : Nat, IsColossallyAbundantWith m eps := by
  have hTwoPos : 0 < caObjective eps 2 :=
    caObjective_pos (eps := eps) (n := 2) (by norm_num)
  have hEventuallyLt :
      ∀ᶠ k : Nat in Filter.atTop, caObjective eps k < caObjective eps 2 :=
    hTendsto.eventually (eventually_lt_nhds hTwoPos)
  rcases Filter.eventually_atTop.mp hEventuallyLt with ⟨B, hB⟩
  exact exists_colossallyAbundantWith_of_eventual_tail_le_two heps
    ⟨B, fun k hk => le_of_lt (hB k (le_of_lt hk))⟩
theorem caObjective_eq_abundancy_div_rpow
    {eps : Real} {n : Nat} (hn : 0 < n) :
    caObjective eps n = abundancy n / ((n : Real) ^ eps) := by
  unfold caObjective abundancy
  have hnR : (0 : Real) < n := by exact_mod_cast hn
  have hpow : 0 < (n : Real) ^ eps := Real.rpow_pos_of_pos hnR eps
  rw [show (1 + eps) = (1 : Real) + eps by ring]
  rw [Real.rpow_add hnR, Real.rpow_one]
  field_simp [hnR.ne', hpow.ne']
  rfl
theorem caLogObjective_eq_log_abundancy_sub
    {eps : Real} {n : Nat} (hn : 0 < n) :
    caLogObjective eps n =
      Real.log (abundancy n) - eps * Real.log (n : Real) := by
  unfold caLogObjective
  rw [caObjective_eq_abundancy_div_rpow (eps := eps) hn]
  have hab : 0 < abundancy n := abundancy_pos hn
  have hnR : (0 : Real) < n := by exact_mod_cast hn
  have hpow : 0 < (n : Real) ^ eps := Real.rpow_pos_of_pos hnR eps
  rw [Real.log_div hab.ne' hpow.ne']
  rw [Real.log_rpow hnR]
theorem abundancy_le_harmonic {n : Nat} (hn : 0 < n) :
    abundancy n <= (harmonic n : Real) := by
  unfold abundancy Robin1984.Core.sigmaOneNat
  rw [ArithmeticFunction.sigma_eq_sum_div]
  have hnR : (0 : Real) < (n : Real) := by exact_mod_cast hn
  calc
    ((∑ d ∈ n.divisors, (n / d) ^ 1 : Nat) : Real) / (n : Real)
        = (∑ d ∈ n.divisors, ((n / d : Nat) : Real)) / (n : Real) := by
      simp
    _ = ∑ d ∈ n.divisors, (((n / d : Nat) : Real) / (n : Real)) := by
      rw [Finset.sum_div]
    _ = ∑ d ∈ n.divisors, ((d : Real)⁻¹) := by
      apply Finset.sum_congr rfl
      intro d hd
      have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
      have hdR : (d : Real) ≠ 0 := by exact_mod_cast (ne_of_gt hdpos)
      have hmulNat : d * (n / d) = n := Nat.mul_div_cancel' hdvd
      have hmulReal :
          (d : Real) * ((n / d : Nat) : Real) = (n : Real) := by
        exact_mod_cast hmulNat
      field_simp [hdR, ne_of_gt hnR]
      nlinarith
    _ ≤ ∑ d ∈ Finset.Icc 1 n, ((d : Real)⁻¹) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro d hd
        exact Finset.mem_Icc.mpr
          ⟨Nat.pos_of_mem_divisors hd, Nat.divisor_le hd⟩
      · intro d _hdIcc _hdNot
        exact inv_nonneg.mpr (by positivity)
    _ = (harmonic n : Real) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
        Rat.cast_natCast]
theorem abundancy_le_one_add_log {n : Nat} (hn : 0 < n) :
    abundancy n <= 1 + Real.log (n : Real) :=
  (abundancy_le_harmonic hn).trans (harmonic_le_one_add_log n)
theorem tendsto_nat_one_div_rpow_atTop_zero
    {eps : Real} (heps : 0 < eps) :
    Filter.Tendsto
      (fun n : Nat => (1 : Real) / ((n : Real) ^ eps))
      Filter.atTop (nhds 0) := by
  have hpow :
      Filter.Tendsto (fun x : Real => x ^ (-eps))
        Filter.atTop (nhds 0) :=
    tendsto_rpow_neg_atTop heps
  have hnat :
      Filter.Tendsto (fun n : Nat => (n : Real) ^ (-eps))
        Filter.atTop (nhds 0) :=
    hpow.comp tendsto_natCast_atTop_atTop
  refine hnat.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : Nat)] with n hn
  have hnR : 0 <= (n : Real) := by positivity
  rw [Real.rpow_neg hnR eps]
  simp [one_div]
theorem tendsto_nat_log_div_rpow_atTop_zero
    {eps : Real} (heps : 0 < eps) :
    Filter.Tendsto
      (fun n : Nat => Real.log (n : Real) / ((n : Real) ^ eps))
      Filter.atTop (nhds 0) := by
  exact ((isLittleO_log_rpow_atTop heps).tendsto_div_nhds_zero).comp
    tendsto_natCast_atTop_atTop
theorem tendsto_nat_one_add_log_div_rpow_atTop_zero
    {eps : Real} (heps : 0 < eps) :
    Filter.Tendsto
      (fun n : Nat =>
        (1 + Real.log (n : Real)) / ((n : Real) ^ eps))
      Filter.atTop (nhds 0) := by
  have hone := tendsto_nat_one_div_rpow_atTop_zero (eps := eps) heps
  have hlog := tendsto_nat_log_div_rpow_atTop_zero (eps := eps) heps
  have hsum := hone.add hlog
  have hsum0 :
      Filter.Tendsto
        (fun n : Nat =>
          (1 : Real) / ((n : Real) ^ eps) +
            Real.log (n : Real) / ((n : Real) ^ eps))
        Filter.atTop (nhds 0) := by
    simpa using hsum
  refine hsum0.congr' ?_
  filter_upwards with n
  ring
theorem caObjective_le_one_add_log_div_rpow
    {eps : Real} {n : Nat} (hn : 0 < n) :
    caObjective eps n <=
      (1 + Real.log (n : Real)) / ((n : Real) ^ eps) := by
  rw [caObjective_eq_abundancy_div_rpow (eps := eps) hn]
  have hnR : (0 : Real) < (n : Real) := by exact_mod_cast hn
  have hden : 0 <= (((n : Real) ^ eps)⁻¹) :=
    inv_nonneg.mpr (le_of_lt (Real.rpow_pos_of_pos hnR eps))
  simpa [div_eq_mul_inv] using
    mul_le_mul_of_nonneg_right (abundancy_le_one_add_log hn) hden
theorem tendsto_caObjective_zero
    {eps : Real} (heps : 0 < eps) :
    Filter.Tendsto (fun n : Nat => caObjective eps n)
      Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds
    (tendsto_nat_one_add_log_div_rpow_atTop_zero (eps := eps) heps)
    ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : Nat)] with n hn
    exact le_of_lt (caObjective_pos (eps := eps) hn)
  · filter_upwards [Filter.eventually_gt_atTop (0 : Nat)] with n hn
    exact caObjective_le_one_add_log_div_rpow (eps := eps) hn
theorem exists_colossallyAbundantWith
    {eps : Real} (heps : 0 < eps) :
    ∃ m : Nat, IsColossallyAbundantWith m eps :=
  exists_colossallyAbundantWith_of_tendsto_caObjective_zero heps
    (tendsto_caObjective_zero heps)
theorem sigma_one_prime_pow_real_closed {p a : Nat} (hp : Nat.Prime p) :
    ((Robin1984.Core.sigmaOneNat (p ^ a) : Nat) : Real) =
      (((p : Real) ^ (a + 1) - 1) / ((p : Real) - 1)) := by
  unfold Robin1984.Core.sigmaOneNat
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  norm_num
  have hpne : (p : Real) ≠ 1 := by exact_mod_cast hp.ne_one
  rw [geom_sum_eq (x := (p : Real)) hpne (a + 1)]
theorem eventGainRatio_inv_eq {p : Real} (hp0 : p ≠ 0)
    {k : Nat} (hden : p ^ (k + 1) - 1 ≠ 0) :
    Robin1984.eventGainRatio p⁻¹ (k + 1) =
      (p ^ (k + 2) - 1) / (p * (p ^ (k + 1) - 1)) := by
  unfold Robin1984.eventGainRatio
  rw [inv_pow, inv_pow]
  field_simp [hp0, hden]
  ring
theorem primePowAbundancyRatio_succ_eq_eventGainRatio {p k : Nat}
    (hp : Nat.Prime p) :
    (((Robin1984.Core.sigmaOneNat (p ^ (k + 1)) : Real) /
          ((p : Real) ^ (k + 1))) /
        ((Robin1984.Core.sigmaOneNat (p ^ k) : Real) /
          ((p : Real) ^ k))) =
      Robin1984.eventGainRatio ((p : Real)⁻¹) (k + 1) := by
  have hpRpos : (0 : Real) < p := by exact_mod_cast hp.pos
  have hpRone : (1 : Real) < p := by exact_mod_cast hp.one_lt
  have hpRne0 : (p : Real) ≠ 0 := ne_of_gt hpRpos
  have hpRne1 : (p : Real) ≠ 1 := by exact_mod_cast hp.ne_one
  have hdenSig : (p : Real) ^ (k + 1) - 1 ≠ 0 := by
    have hpowgt : 1 < (p : Real) ^ (k + 1) := by
      induction k with
      | zero =>
          simpa using hpRone
      | succ k ih =>
          rw [pow_succ]
          have hpowpos : 0 < (p : Real) ^ (k + 1) :=
            pow_pos hpRpos (k + 1)
          nlinarith [ih, hpRone, hpowpos]
    exact ne_of_gt (by linarith)
  have hsig1 := sigma_one_prime_pow_real_closed (p := p) (a := k + 1) hp
  have hsig0 := sigma_one_prime_pow_real_closed (p := p) (a := k) hp
  rw [eventGainRatio_inv_eq hpRne0 hdenSig]
  rw [hsig1, hsig0]
  field_simp [hpRne0, hpRne1, hdenSig]
  ring
theorem sigmaOneNat_mul_primePow_ordCompl {n p : Nat}
    (hp : Nat.Prime p) (hn : n ≠ 0) :
    Robin1984.Core.sigmaOneNat n =
      Robin1984.Core.sigmaOneNat (p ^ n.factorization p) *
        Robin1984.Core.sigmaOneNat
          (n / p ^ n.factorization p) := by
  have hcop :
      (p ^ n.factorization p).Coprime
        (n / p ^ n.factorization p) :=
    Nat.Coprime.pow_left (n.factorization p) (Nat.coprime_ordCompl hp hn)
  have hmul :=
    (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime
      hcop
  unfold Robin1984.Core.sigmaOneNat
  conv_lhs =>
    rw [← Nat.ordProj_mul_ordCompl_eq_self n p]
  exact hmul
theorem abundancy_eq_primePow_mul_ordCompl {n p : Nat}
    (hp : Nat.Prime p) (hn : n ≠ 0) :
    abundancy n =
      ((Robin1984.Core.sigmaOneNat (p ^ n.factorization p) : Real) /
        ((p : Real) ^ n.factorization p)) *
      abundancy (n / p ^ n.factorization p) := by
  have hcompPosNat : 0 < n / p ^ n.factorization p := Nat.ordCompl_pos p hn
  have hpRpos : (0 : Real) < p := by exact_mod_cast hp.pos
  have hpPowRealPos : 0 < (p : Real) ^ n.factorization p :=
    pow_pos hpRpos _
  have hcompPos : (0 : Real) <
      (n / p ^ n.factorization p : Nat) := by
    exact_mod_cast hcompPosNat
  have hsig := sigmaOneNat_mul_primePow_ordCompl hp hn
  have hnCast :
      (n : Real) =
        ((p ^ n.factorization p : Nat) : Real) *
          ((n / p ^ n.factorization p : Nat) : Real) := by
    exact_mod_cast (Eq.symm (Nat.ordProj_mul_ordCompl_eq_self n p))
  unfold abundancy
  rw [hsig, hnCast]
  norm_num
  field_simp [hpPowRealPos.ne', hcompPos.ne']
theorem factorization_mul_prime_self {n p : Nat}
    (hp : Nat.Prime p) (hn : n ≠ 0) :
    (n * p).factorization p = n.factorization p + 1 := by
  have hmul := Nat.factorization_mul hn hp.ne_zero
  have happly := congrArg (fun f => f p) hmul
  simpa [Finsupp.add_apply, hp.factorization_self] using happly
theorem ordCompl_mul_prime_eq {n p : Nat}
    (hp : Nat.Prime p) (hn : n ≠ 0) :
    (n * p) / p ^ ((n * p).factorization p) =
      n / p ^ n.factorization p := by
  let a := n.factorization p
  let m := n / p ^ a
  have hfac : (n * p).factorization p = a + 1 := by
    simpa [a] using factorization_mul_prime_self hp hn
  have hrepr : p ^ a * m = n := by
    simpa [a, m] using Nat.ordProj_mul_ordCompl_eq_self n p
  have hnum : n * p = p ^ (a + 1) * m := by
    rw [← hrepr]
    rw [pow_succ]
    ring
  rw [hfac, hnum]
  exact Nat.mul_div_right m (Nat.pow_pos (a := p) (n := a + 1) hp.pos)
theorem abundancy_mul_prime_ratio_eq_eventGainRatio {n p : Nat}
    (hp : Nat.Prime p) (hn : n ≠ 0) :
    abundancy (n * p) / abundancy n =
      Robin1984.eventGainRatio ((p : Real)⁻¹) (n.factorization p + 1) := by
  have hmul :=
    abundancy_eq_primePow_mul_ordCompl hp (Nat.mul_ne_zero hn hp.ne_zero)
  have hbase := abundancy_eq_primePow_mul_ordCompl hp hn
  have hfac := factorization_mul_prime_self hp hn
  have hcompl := ordCompl_mul_prime_eq hp hn
  rw [hmul, hbase, hcompl, hfac]
  have hCpos : 0 < abundancy (n / p ^ n.factorization p) :=
    abundancy_pos (Nat.ordCompl_pos p hn)
  have hApos : 0 <
      ((Robin1984.Core.sigmaOneNat (p ^ n.factorization p) : Real) /
        ((p : Real) ^ n.factorization p)) := by
    exact div_pos
      (by
        exact_mod_cast
          sigmaOneNat_pos
            (Nat.pow_pos (a := p) (n := n.factorization p) hp.pos))
      (pow_pos (by exact_mod_cast hp.pos : (0 : Real) < p) _)
  have hratio :=
    primePowAbundancyRatio_succ_eq_eventGainRatio
      (p := p) (k := n.factorization p) hp
  rw [← hratio]
  field_simp [hCpos.ne', hApos.ne']
theorem eventReducedWeight_add_first_eq_logVariation
    {n : Nat} {eps : Real} {first : Robin1984.Event}
    (hn : 0 < n)
    (hfirst : first.j = n.factorization first.p + 1) :
    Robin1984.eventReducedWeight eps first =
      caLogObjective eps (n * first.p) - caLogObjective eps n := by
  have hnNe : n ≠ 0 := Nat.ne_of_gt hn
  have hpRpos : (0 : Real) < first.p := first.prime_pos
  have hnRpos : (0 : Real) < n := by exact_mod_cast hn
  have hnpPos : 0 < n * first.p := Nat.mul_pos hn first.hp.pos
  have hratio :=
    abundancy_mul_prime_ratio_eq_eventGainRatio first.hp hnNe
  have hlogAb :
      Real.log (abundancy (n * first.p)) - Real.log (abundancy n) =
        Real.log
          (Robin1984.eventGainRatio ((first.p : Real)⁻¹)
            (n.factorization first.p + 1)) := by
    have hdiv :=
      Real.log_div
        (ne_of_gt (abundancy_pos hnpPos))
        (ne_of_gt (abundancy_pos hn))
    rw [hratio] at hdiv
    linarith
  have hlogN :
      Real.log ((n * first.p : Nat) : Real) - Real.log (n : Real) =
        Real.log (first.p : Real) := by
    have hmul : Real.log ((n * first.p : Nat) : Real) =
        Real.log (n : Real) + Real.log (first.p : Real) := by
      rw [Nat.cast_mul]
      exact Real.log_mul (ne_of_gt hnRpos) (ne_of_gt hpRpos)
    linarith
  rw [caLogObjective_eq_log_abundancy_sub (eps := eps) hnpPos,
    caLogObjective_eq_log_abundancy_sub (eps := eps) hn]
  unfold Robin1984.eventReducedWeight
  rw [Robin1984.event_gain_eq_log_eventGainRatio first, hfirst]
  rw [show
      Real.log (abundancy (n * first.p)) -
          eps * Real.log ((n * first.p : Nat) : Real) -
        (Real.log (abundancy n) - eps * Real.log (n : Real)) =
        (Real.log (abundancy (n * first.p)) - Real.log (abundancy n)) -
          eps *
            (Real.log ((n * first.p : Nat) : Real) -
              Real.log (n : Real)) by
    ring]
  rw [hlogAb, hlogN]
theorem IsColossallyAbundantWith.logObjective_max
    {n : Nat} {eps : Real} (h : IsColossallyAbundantWith n eps)
    {k : Nat} (hk : 1 < k) :
    caLogObjective eps k <= caLogObjective eps n := by
  unfold caLogObjective
  exact Real.log_le_log
    (caObjective_pos (Nat.zero_lt_of_lt hk))
    (h.objective_max hk)
noncomputable def actualExponentEvents (n : Nat) : Finset Event := by
  classical
  exact (primesUpToSet n).attach.biUnion fun p =>
    ((Finset.range (n.factorization p.val + 1)).filter (fun j => 0 < j)).attach.image
      (fun j => {
        p := p.val
        j := j.val
        hp := (Finset.mem_filter.mp p.property).2
        hj := (Finset.mem_filter.mp j.property).2
      })
noncomputable def actualExponentState (n : Nat) : CAState :=
  applyPacket zeroCAState (actualExponentEvents n)
theorem mem_actualExponentEvents_iff
    {n : Nat} (hn : n ≠ 0) {e : Robin1984.Event} :
    e ∈ actualExponentEvents n ↔ e.j <= n.factorization e.p := by
  classical
  constructor
  · intro he
    unfold actualExponentEvents at he
    rcases Finset.mem_biUnion.mp he with ⟨p, _hpMem, heImage⟩
    rcases Finset.mem_image.mp heImage with ⟨j, _hjMem, hje⟩
    rw [← hje]
    exact Nat.lt_succ_iff.mp
      (Finset.mem_range.mp (Finset.mem_filter.mp j.property).1)
  · intro hle
    unfold actualExponentEvents
    have hfacpos : n.factorization e.p ≠ 0 := by
      exact ne_of_gt (lt_of_lt_of_le e.hj hle)
    have hpdvd : e.p ∣ n := Nat.dvd_of_factorization_pos hfacpos
    have hp_le_n : e.p <= n :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hpdvd
    have hpMem : e.p ∈ Robin1984.primesUpToSet n := by
      unfold Robin1984.primesUpToSet
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hp_le_n), e.hp⟩
    refine
      Finset.mem_biUnion.mpr
        ⟨⟨e.p, hpMem⟩, Finset.mem_attach _ _, ?_⟩
    apply Finset.mem_image.mpr
    have hjMem :
        e.j ∈ (Finset.range (n.factorization e.p + 1)).filter
          (fun j => 0 < j) := by
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hle), e.hj⟩
    refine ⟨⟨e.j, hjMem⟩, Finset.mem_attach _ _, ?_⟩
    cases e
    rfl
noncomputable def actualFactorizationTowerEventsForPrime
    (n : Nat) (p : {p : Nat // p ∈ n.factorization.support}) :
    Finset Robin1984.Event := by
  classical
  exact (Finset.Icc 1 (n.factorization p.val)).attach.image
    (fun j => {
      p := p.val
      j := j.val
      hp := by
        have hpPrimeFactors : p.val ∈ n.primeFactors := by
          exact p.property
        exact Nat.prime_of_mem_primeFactors hpPrimeFactors
      hj := (Finset.mem_Icc.mp j.property).1
    })
noncomputable def actualFactorizationTowerEvents (n : Nat) :
    Finset Robin1984.Event :=
  n.factorization.support.attach.biUnion
    (actualFactorizationTowerEventsForPrime n)
theorem mem_actualFactorizationTowerEvents_iff
    {n : Nat} {e : Robin1984.Event} :
    e ∈ actualFactorizationTowerEvents n ↔
      e.j <= n.factorization e.p := by
  classical
  constructor
  · intro he
    unfold actualFactorizationTowerEvents at he
    rcases Finset.mem_biUnion.mp he with ⟨p, _hpMem, heImage⟩
    rcases Finset.mem_image.mp heImage with ⟨j, _hjMem, hje⟩
    rw [← hje]
    exact (Finset.mem_Icc.mp j.property).2
  · intro hle
    unfold actualFactorizationTowerEvents
    have hfacpos : n.factorization e.p ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le e.hj hle)
    have hpSupport : e.p ∈ n.factorization.support :=
      Finsupp.mem_support_iff.mpr hfacpos
    refine
      Finset.mem_biUnion.mpr
        ⟨⟨e.p, hpSupport⟩, Finset.mem_attach _ _, ?_⟩
    apply Finset.mem_image.mpr
    have hjMem : e.j ∈ Finset.Icc 1 (n.factorization e.p) :=
      Finset.mem_Icc.mpr ⟨e.hj, hle⟩
    refine ⟨⟨e.j, hjMem⟩, Finset.mem_attach _ _, ?_⟩
    cases e
    rfl
theorem actualExponentEvents_eq_actualFactorizationTowerEvents
    {n : Nat} (hn : n ≠ 0) :
    actualExponentEvents n = actualFactorizationTowerEvents n := by
  classical
  ext e
  rw [mem_actualExponentEvents_iff (n := n) hn,
    mem_actualFactorizationTowerEvents_iff]
theorem pairwiseDisjoint_actualFactorizationTowerEventsForPrime
    (n : Nat) :
    Set.PairwiseDisjoint (↑(n.factorization.support.attach))
      (actualFactorizationTowerEventsForPrime n) := by
  rw [Set.PairwiseDisjoint]
  intro p _hp q _hq hpq
  change Disjoint (actualFactorizationTowerEventsForPrime n p)
    (actualFactorizationTowerEventsForPrime n q)
  rw [Finset.disjoint_left]
  intro e hep heq
  unfold actualFactorizationTowerEventsForPrime at hep heq
  rcases Finset.mem_image.mp hep with ⟨j, _hj, hje⟩
  rcases Finset.mem_image.mp heq with ⟨k, _hk, hke⟩
  have hpvalq : p.val = q.val := by
    have hbase := congrArg Robin1984.Event.p (hje.trans hke.symm)
    simpa using hbase
  exact hpq (Subtype.ext hpvalq)
theorem actualFactorizationTowerEvents_sum_log_eq_factorization_log
    (n : Nat) :
    (actualFactorizationTowerEvents n).sum
        (fun e => Real.log (e.p : Real)) =
      n.factorization.sum
        (fun p t => (t : Real) * Real.log (p : Real)) := by
  classical
  unfold actualFactorizationTowerEvents
  rw [Finset.sum_biUnion
    (pairwiseDisjoint_actualFactorizationTowerEventsForPrime n)]
  rw [Finsupp.sum]
  conv_rhs =>
    rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro p hp
  unfold actualFactorizationTowerEventsForPrime
  rw [Finset.sum_image]
  · simp [Finset.sum_const, Nat.card_Icc, mul_comm]
  · intro a _ha b _hb h
    exact Subtype.ext (congrArg Robin1984.Event.j h)
theorem actualExponentEvents_eventLogMass_eq_log
    {n : Nat} (hn : n ≠ 0) :
    Robin1984.eventLogMass (actualExponentEvents n) = Real.log (n : Real) := by
  rw [actualExponentEvents_eq_actualFactorizationTowerEvents hn]
  unfold Robin1984.eventLogMass
  rw [actualFactorizationTowerEvents_sum_log_eq_factorization_log]
  rw [← Real.log_nat_eq_sum_factorization n]
theorem actualExponentState_logN_eq_log
    {n : Nat} (hn : n ≠ 0) :
    (actualExponentState n).logN = Real.log (n : Real) := by
  unfold actualExponentState Robin1984.applyPacket
  simpa [Robin1984.zeroCAState, Robin1984.eventLogMass] using
    actualExponentEvents_eventLogMass_eq_log (n := n) hn
noncomputable def primeTowerTopCorrection (p j : Nat) : Real :=
  - Real.log (1 - (p : Real) ^ (-(j + 1 : Int)))
theorem one_sub_prime_zpow_neg_pos
    {p : Nat} (hp : 1 < (p : Real)) {j : Nat} (hj : 0 < j) :
    0 < 1 - (p : Real) ^ (-(j : Int)) := by
  have hp_nonneg : 0 <= (p : Real) := le_of_lt (lt_trans zero_lt_one hp)
  have hpow_gt_one : 1 < (p : Real) ^ j := by
    exact (one_lt_pow_iff_of_nonneg hp_nonneg hj.ne').mpr hp
  have hinv_lt_one : ((p : Real) ^ j)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ hpow_gt_one
  rw [zpow_neg, zpow_natCast]
  exact sub_pos.mpr hinv_lt_one
theorem primeTowerEventGain_succ_eq_topCorrection_sub
    {p d : Nat} (hpPrime : Nat.Prime p) :
    ({ p := p, j := d + 1, hp := hpPrime, hj := Nat.succ_pos d } :
        Robin1984.Event).gain =
      primeTowerTopCorrection p d - primeTowerTopCorrection p (d + 1) := by
  have hpReal : 1 < (p : Real) := by exact_mod_cast hpPrime.one_lt
  have hA : 0 < 1 - (p : Real) ^ (-(d + 2 : Int)) := by
    simpa using one_sub_prime_zpow_neg_pos (p := p) hpReal
      (j := d + 2) (by omega)
  have hB : 0 < 1 - (p : Real) ^ (-(d + 1 : Int)) := by
    simpa using one_sub_prime_zpow_neg_pos (p := p) hpReal
      (j := d + 1) (Nat.succ_pos d)
  change
    Real.log
        ((1 - (p : Real) ^ (-(d + 2 : Int))) /
          (1 - (p : Real) ^ (-(d + 1 : Int)))) =
      -Real.log (1 - (p : Real) ^ (-(d + 1 : Int))) -
        -Real.log (1 - (p : Real) ^ (-(d + 2 : Int)))
  rw [Real.log_div (ne_of_gt hA) (ne_of_gt hB)]
  ring
theorem primeTowerEventGains_sum_eq_topCorrection_sub
    {p d : Nat} (hpPrime : Nat.Prime p) :
    (Finset.Icc 1 d).sum
        (fun j =>
          if hj : 0 < j then
            ({ p := p, j := j, hp := hpPrime, hj := hj } : Robin1984.Event).gain
          else 0) =
      primeTowerTopCorrection p 0 - primeTowerTopCorrection p d := by
  induction d with
  | zero =>
      simp [primeTowerTopCorrection]
  | succ d ih =>
      have hIcc :
          Finset.Icc 1 (d + 1) =
            insert (d + 1) (Finset.Icc 1 d) := by
        ext j
        simp
        omega
      have hnotmem : d + 1 ∉ Finset.Icc 1 d := by
        simp
      have hgain :
          (if hj : 0 < d + 1 then
              ({ p := p, j := d + 1, hp := hpPrime, hj := hj } :
                Robin1984.Event).gain
            else 0) =
            primeTowerTopCorrection p d -
              primeTowerTopCorrection p (d + 1) := by
        split
        · simpa using
            primeTowerEventGain_succ_eq_topCorrection_sub
              (p := p) (d := d) hpPrime
        · omega
      rw [hIcc, Finset.sum_insert hnotmem, ih, hgain]
      ring
theorem primeTowerEventGains_attach_sum_eq_topCorrection_sub
    {p d : Nat} (hpPrime : Nat.Prime p) :
    (Finset.Icc 1 d).attach.sum
        (fun j =>
          ({ p := p, j := j.val, hp := hpPrime,
              hj := (Finset.mem_Icc.mp j.property).1 } : Robin1984.Event).gain) =
      primeTowerTopCorrection p 0 - primeTowerTopCorrection p d := by
  have hattach :
      (Finset.Icc 1 d).attach.sum
          (fun j =>
            ({ p := p, j := j.val, hp := hpPrime,
                hj := (Finset.mem_Icc.mp j.property).1 } : Robin1984.Event).gain) =
        (Finset.Icc 1 d).sum
          (fun j =>
            if hj : 0 < j then
              ({ p := p, j := j, hp := hpPrime, hj := hj } :
                Robin1984.Event).gain
            else 0) := by
    rw [← Finset.sum_attach (s := Finset.Icc 1 d)
      (f := fun j =>
        if hj : 0 < j then
          ({ p := p, j := j, hp := hpPrime, hj := hj } : Robin1984.Event).gain
        else 0)]
    apply Finset.sum_congr rfl
    intro j _hj
    have hpos : 0 < (j : Nat) := (Finset.mem_Icc.mp j.property).1
    simp [hpos]
  rw [hattach]
  exact primeTowerEventGains_sum_eq_topCorrection_sub
    (p := p) (d := d) hpPrime
theorem primeTowerTopCorrection_zero_sub_eq_log_geom_div_pow
    {p k : Nat} (hp : 1 < (p : Real)) :
    primeTowerTopCorrection p 0 - primeTowerTopCorrection p k =
      Real.log
        (((Finset.range (k + 1)).sum (fun i => (p : Real) ^ i)) /
          ((p : Real) ^ k)) := by
  have hA : 0 < 1 - (p : Real) ^ (-(k + 1 : Int)) := by
    simpa using
      one_sub_prime_zpow_neg_pos (p := p) hp (j := k + 1)
        (Nat.succ_pos k)
  have hB : 0 < 1 - (p : Real) ^ (-(1 : Int)) := by
    simpa using
      one_sub_prime_zpow_neg_pos (p := p) hp (j := 1)
        (by norm_num : 0 < 1)
  have hlog :
      primeTowerTopCorrection p 0 - primeTowerTopCorrection p k =
        Real.log
          (((1 - (p : Real) ^ (-(k + 1 : Int))) /
            (1 - (p : Real) ^ (-(1 : Int))))) := by
    dsimp [primeTowerTopCorrection]
    rw [Real.log_div (ne_of_gt hA) (ne_of_gt hB)]
    ring
  rw [hlog]
  apply congrArg Real.log
  have hp_pos : 0 < (p : Real) := lt_trans zero_lt_one hp
  have hp0 : (p : Real) ≠ 0 := ne_of_gt hp_pos
  have hp1 : (p : Real) ≠ 1 := ne_of_gt hp
  have hz : (p : Real) ^ ((k : Int) + 1) = (p : Real) ^ (k + 1) := by
    simpa using zpow_natCast (p : Real) (k + 1)
  rw [geom_sum_eq hp1]
  rw [zpow_neg, zpow_neg, hz]
  norm_num
  field_simp [hp0, hp1]
  ring
theorem actualFactorizationTowerEvents_sum_gain_eq_factorization_topCorrection
    (n : Nat) :
    (actualFactorizationTowerEvents n).sum (fun e => e.gain) =
      n.factorization.sum
        (fun p k =>
          primeTowerTopCorrection p 0 - primeTowerTopCorrection p k) := by
  classical
  unfold actualFactorizationTowerEvents
  rw [Finset.sum_biUnion
    (pairwiseDisjoint_actualFactorizationTowerEventsForPrime n)]
  rw [Finsupp.sum]
  conv_rhs =>
    rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro p hp
  unfold actualFactorizationTowerEventsForPrime
  rw [Finset.sum_image]
  · have hpPrime : Nat.Prime p.val := by
      have hpPrimeFactors : p.val ∈ n.primeFactors := by
        exact p.property
      exact Nat.prime_of_mem_primeFactors hpPrimeFactors
    simpa using
      primeTowerEventGains_attach_sum_eq_topCorrection_sub
        (p := p.val) (d := n.factorization p.val) hpPrime
  · intro a _ha b _hb h
    exact Subtype.ext (congrArg Robin1984.Event.j h)
theorem factorization_primeTowerTopCorrection_sum_eq_log_abundancy
    {n : Nat} (hn : n ≠ 0) :
    n.factorization.sum
        (fun p k =>
          primeTowerTopCorrection p 0 - primeTowerTopCorrection p k) =
      Real.log (abundancy n) := by
  classical
  let localGain : Nat → Real := fun p =>
    ((Finset.range (n.factorization p + 1)).sum
        (fun i => (p : Real) ^ i)) /
      ((p : Real) ^ n.factorization p)
  have hsum :
      n.factorization.sum
          (fun p k =>
            primeTowerTopCorrection p 0 - primeTowerTopCorrection p k) =
        ∑ p ∈ n.factorization.support, Real.log (localGain p) := by
    rw [Finsupp.sum]
    apply Finset.sum_congr rfl
    intro p hp
    have hpPrime : Nat.Prime p :=
      Nat.prime_of_mem_primeFactors (by
        simpa [Nat.support_factorization] using hp)
    have hpReal : 1 < (p : Real) := by exact_mod_cast hpPrime.one_lt
    simp [localGain,
      primeTowerTopCorrection_zero_sub_eq_log_geom_div_pow
        (p := p) (k := n.factorization p) hpReal]
  have hlocal_ne :
      ∀ p ∈ n.factorization.support, localGain p ≠ 0 := by
    intro p hp
    have hpPrime : Nat.Prime p :=
      Nat.prime_of_mem_primeFactors (by
        simpa [Nat.support_factorization] using hp)
    have hp_pos : 0 < (p : Real) := by exact_mod_cast hpPrime.pos
    have hden : (p : Real) ^ n.factorization p ≠ 0 :=
      pow_ne_zero _ (ne_of_gt hp_pos)
    have hnum_pos :
        0 <
          (Finset.range (n.factorization p + 1)).sum
            (fun i => (p : Real) ^ i) := by
      refine Finset.sum_pos (fun i _hi => pow_pos hp_pos i) ?_
      exact ⟨0, by simp⟩
    dsimp [localGain]
    exact div_ne_zero (ne_of_gt hnum_pos) hden
  have hprod_log :
      (∑ p ∈ n.factorization.support, Real.log (localGain p)) =
        Real.log (∏ p ∈ n.factorization.support, localGain p) :=
    (Real.log_prod hlocal_ne).symm
  rw [hsum, hprod_log]
  apply congrArg Real.log
  unfold abundancy
  have hsigma :
      (Robin1984.Core.sigmaOneNat n : Real) =
        ∏ p ∈ n.factorization.support,
          (Finset.range (n.factorization p + 1)).sum
            (fun i => (p : Real) ^ i) := by
    have h :=
      ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
        (k := 1) (n := n) hn
    unfold Robin1984.Core.sigmaOneNat
    rw [h]
    simp [Nat.support_factorization]
  have hnprod :
      (n : Real) =
        ∏ p ∈ n.factorization.support,
          (p : Real) ^ n.factorization p := by
    have hNat :
        (∏ p ∈ n.factorization.support, p ^ n.factorization p) = n := by
      simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hn
    exact_mod_cast hNat.symm
  rw [hsigma, hnprod]
  dsimp [localGain]
  rw [Finset.prod_div_distrib]
theorem actualExponentEvents_eventGainSum_eq_log_abundancy
    {n : Nat} (hn : n ≠ 0) :
    Robin1984.eventGainSum (actualExponentEvents n) = Real.log (abundancy n) := by
  rw [actualExponentEvents_eq_actualFactorizationTowerEvents hn]
  unfold Robin1984.eventGainSum
  rw [actualFactorizationTowerEvents_sum_gain_eq_factorization_topCorrection]
  exact factorization_primeTowerTopCorrection_sum_eq_log_abundancy (n := n) hn
theorem caLogObjective_eq_actualExponentEvents_eventPacketReducedWeight
    {eps : Real} {n : Nat} (hn : n ≠ 0) :
    caLogObjective eps n =
      Robin1984.eventPacketReducedWeight eps (actualExponentEvents n) := by
  rw [caLogObjective_eq_log_abundancy_sub (eps := eps)
    (n := n) (Nat.pos_of_ne_zero hn)]
  rw [Robin1984.eventPacketReducedWeight_eq_eventGainSum_sub]
  rw [actualExponentEvents_eventGainSum_eq_log_abundancy (n := n) hn,
    actualExponentEvents_eventLogMass_eq_log (n := n) hn]
theorem actualExponentState_logSigmaOverN_eq_log_abundancy
    {n : Nat} (hn : n ≠ 0) :
    (actualExponentState n).logSigmaOverN = Real.log (abundancy n) := by
  unfold actualExponentState Robin1984.applyPacket
  simpa [Robin1984.zeroCAState, Robin1984.eventGainSum] using
    actualExponentEvents_eventGainSum_eq_log_abundancy (n := n) hn
theorem log_log_sub_le_frontier_tangent_global
    {L U : Real} (hL : 1 < L) (hU : 1 < U) :
    Real.log (Real.log U) - Real.log (Real.log L) <=
      (L * Real.log L)⁻¹ * (U - L) := by
  have hLpos : 0 < L := lt_trans zero_lt_one hL
  have hUpos : 0 < U := lt_trans zero_lt_one hU
  have hLogLpos : 0 < Real.log L := Real.log_pos hL
  have hLogUpos : 0 < Real.log U := Real.log_pos hU
  have hLogRatioPos : 0 < Real.log U / Real.log L :=
    div_pos hLogUpos hLogLpos
  have hLogRatio := Real.log_le_sub_one_of_pos hLogRatioPos
  have hLogDivLogs :
      Real.log (Real.log U / Real.log L) =
        Real.log (Real.log U) - Real.log (Real.log L) :=
    Real.log_div (ne_of_gt hLogUpos) (ne_of_gt hLogLpos)
  have hStep1 :
      Real.log (Real.log U) - Real.log (Real.log L) <=
        Real.log U / Real.log L - 1 := by
    rw [← hLogDivLogs]
    exact hLogRatio
  have hURatioPos : 0 < U / L := div_pos hUpos hLpos
  have hLogURatio := Real.log_le_sub_one_of_pos hURatioPos
  have hLogDivUL : Real.log (U / L) = Real.log U - Real.log L :=
    Real.log_div (ne_of_gt hUpos) (ne_of_gt hLpos)
  have hLogDiff_le : Real.log U - Real.log L <= U / L - 1 := by
    rw [← hLogDivUL]
    exact hLogURatio
  have hUL_sub : U / L - 1 = (U - L) / L := by
    field_simp [ne_of_gt hLpos]
  have hLogDiff_le' : Real.log U - Real.log L <= (U - L) / L := by
    simpa [hUL_sub] using hLogDiff_le
  have hStep2 :
      Real.log U / Real.log L - 1 <=
        ((U - L) / L) / Real.log L := by
    have hEq :
        Real.log U / Real.log L - 1 =
          (Real.log U - Real.log L) / Real.log L := by
      field_simp [ne_of_gt hLogLpos]
    rw [hEq]
    exact div_le_div_of_nonneg_right hLogDiff_le' (le_of_lt hLogLpos)
  have hStep3 :
      ((U - L) / L) / Real.log L =
        (L * Real.log L)⁻¹ * (U - L) := by
    field_simp [ne_of_gt hLpos, ne_of_gt hLogLpos]
  exact hStep1.trans (hStep2.trans (le_of_eq hStep3))
end Robin1984
end S_4

section S_5
namespace Robin1984.FiniteSupport
noncomputable def simplifiedLayerGain (q : Real) (j : Nat) : Real :=
  Real.log (1 + (q - 1) / (q * (q ^ j - 1)))
theorem pow_sub_one_pos_of_one_lt_of_pos_nat
    {q : Real} {j : Nat} (hq : 1 < q) (hj : 0 < j) :
    0 < q ^ j - 1 := by
  have hqnonneg : 0 <= q := le_of_lt (lt_trans zero_lt_one hq)
  have hpow : 1 < q ^ j :=
    (one_lt_pow_iff_of_nonneg hqnonneg hj.ne').mpr hq
  linarith
noncomputable def simplifiedLayerGainDenomSum (q : Real) (j : Nat) : Real :=
  (Finset.range j).sum (fun i => q ^ (i + 1))
theorem simplifiedLayerGainDenomSum_eq
    {q : Real} {j : Nat} (hq : 1 < q) :
    simplifiedLayerGainDenomSum q j =
      q * (q ^ j - 1) / (q - 1) := by
  unfold simplifiedLayerGainDenomSum
  rw [show (Finset.range j).sum (fun i => q ^ (i + 1)) =
      q * (Finset.range j).sum (fun i => q ^ i) by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    rw [pow_succ]
    ring]
  have hqne : Ne q 1 := by linarith
  rw [geom_sum_eq hqne j]
  ring
theorem simplifiedLayerGainDenomSum_pos
    {q : Real} {j : Nat} (hq : 1 < q) (hj : 0 < j) :
    0 < simplifiedLayerGainDenomSum q j := by
  unfold simplifiedLayerGainDenomSum
  apply Finset.sum_pos
  intro i _hi
  exact pow_pos (lt_trans zero_lt_one hq) (i + 1)
  exact Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hj)
theorem real_natPow_mono_of_nonneg
    {a b : Real} (ha : 0 <= a) (hab : a <= b) (n : Nat) :
    a ^ n <= b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hb : 0 <= b := le_trans ha hab
      have hb_pow : 0 <= b ^ n := pow_nonneg hb n
      have hmul := mul_le_mul ih hab ha hb_pow
      simpa [pow_succ] using hmul
theorem simplifiedLayerGainDenomSum_mono
    {a b : Real} {j : Nat} (ha : 0 <= a) (hab : a <= b) :
    simplifiedLayerGainDenomSum a j <= simplifiedLayerGainDenomSum b j := by
  unfold simplifiedLayerGainDenomSum
  apply Finset.sum_le_sum
  intro i _hi
  exact real_natPow_mono_of_nonneg ha hab (i + 1)
theorem simplifiedLayerGain_fraction_le_of_base_le
    {a b : Real} {j : Nat}
    (ha : 1 < a) (hab : a <= b) (hj : 0 < j) :
    (b - 1) / (b * (b ^ j - 1)) <=
      (a - 1) / (a * (a ^ j - 1)) := by
  have hb : 1 < b := lt_of_lt_of_le ha hab
  have hSa := simplifiedLayerGainDenomSum_eq (q := a) (j := j) ha
  have hSb := simplifiedLayerGainDenomSum_eq (q := b) (j := j) hb
  have hSa_pos := simplifiedLayerGainDenomSum_pos (q := a) (j := j) ha hj
  have hSle := simplifiedLayerGainDenomSum_mono (a := a) (b := b) (j := j)
    (le_of_lt (lt_trans zero_lt_one ha)) hab
  have hinv :
      1 / simplifiedLayerGainDenomSum b j <=
        1 / simplifiedLayerGainDenomSum a j :=
    one_div_le_one_div_of_le hSa_pos hSle
  have ha_pos : 0 < a := lt_trans zero_lt_one ha
  have hb_pos : 0 < b := lt_trans zero_lt_one hb
  have haj_pos : 0 < a ^ j - 1 :=
    pow_sub_one_pos_of_one_lt_of_pos_nat ha hj
  have hbj_pos : 0 < b ^ j - 1 :=
    pow_sub_one_pos_of_one_lt_of_pos_nat hb hj
  have hA :
      1 / simplifiedLayerGainDenomSum a j =
        (a - 1) / (a * (a ^ j - 1)) := by
    rw [hSa]
    field_simp [ne_of_gt ha_pos, ne_of_gt haj_pos,
      sub_ne_zero.mpr (ne_of_gt ha)]
  have hB :
      1 / simplifiedLayerGainDenomSum b j =
        (b - 1) / (b * (b ^ j - 1)) := by
    rw [hSb]
    field_simp [ne_of_gt hb_pos, ne_of_gt hbj_pos,
      sub_ne_zero.mpr (ne_of_gt hb)]
  rwa [hA, hB] at hinv
theorem simplifiedLayerGain_le_of_base_le
    {a b : Real} {j : Nat}
    (ha : 1 < a) (hab : a <= b) (hj : 0 < j) :
    simplifiedLayerGain b j <= simplifiedLayerGain a j := by
  have hfrac :=
    simplifiedLayerGain_fraction_le_of_base_le
      (a := a) (b := b) (j := j) ha hab hj
  have hb : 1 < b := lt_of_lt_of_le ha hab
  have hb_num : 0 < b - 1 := by linarith
  have hb_den : 0 < b * (b ^ j - 1) :=
    mul_pos (lt_trans zero_lt_one hb)
      (pow_sub_one_pos_of_one_lt_of_pos_nat hb hj)
  have hb_arg :
      0 < 1 + (b - 1) / (b * (b ^ j - 1)) := by
    have hfrac_pos : 0 < (b - 1) / (b * (b ^ j - 1)) :=
      div_pos hb_num hb_den
    linarith
  have harg_le :
      1 + (b - 1) / (b * (b ^ j - 1)) <=
        1 + (a - 1) / (a * (a ^ j - 1)) := by
    linarith
  unfold simplifiedLayerGain
  exact Real.log_le_log hb_arg harg_le
end Robin1984.FiniteSupport
end S_5

section S_6
namespace Robin1984
noncomputable section
theorem event_gain_eq_caSimplifiedLayerGain
    (e : Robin1984.Event) :
    e.gain = Robin1984.FiniteSupport.simplifiedLayerGain (e.p : Real) e.j := by
  unfold Robin1984.Event.gain Robin1984.FiniteSupport.simplifiedLayerGain
  have hExp1 :
      -((e.j : Int) + 1) = -(((e.j + 1 : Nat) : Int)) := by
    omega
  have hExp0 : -((e.j : Int)) = -(((e.j : Nat) : Int)) := rfl
  rw [hExp1, hExp0]
  rw [zpow_neg, zpow_natCast]
  rw [zpow_neg, zpow_natCast]
  have hp : 1 < (e.p : Real) := by
    exact_mod_cast e.hp.one_lt
  have hp0 : Ne (e.p : Real) 0 :=
    ne_of_gt (lt_trans zero_lt_one hp)
  have hpowj_gt : 1 < (e.p : Real) ^ e.j := by
    have hp_nonneg : 0 <= (e.p : Real) :=
      le_of_lt (lt_trans zero_lt_one hp)
    exact (one_lt_pow_iff_of_nonneg hp_nonneg e.hj.ne').mpr hp
  have hpowj_pos : 0 < (e.p : Real) ^ e.j :=
    lt_trans zero_lt_one hpowj_gt
  have hpowj_ne : Ne ((e.p : Real) ^ e.j - 1) 0 :=
    ne_of_gt (by linarith)
  have hden_left :
      Ne (1 - Inv.inv ((e.p : Real) ^ e.j)) 0 := by
    intro hzero
    have hmul :=
      congrArg (fun x : Real => x * ((e.p : Real) ^ e.j)) hzero
    field_simp [ne_of_gt hpowj_pos] at hmul
    linarith
  have hratio :
      (1 - Inv.inv ((e.p : Real) ^ (e.j + 1))) /
          (1 - Inv.inv ((e.p : Real) ^ e.j)) =
        1 + ((e.p : Real) - 1) /
          ((e.p : Real) * ((e.p : Real) ^ e.j - 1)) := by
    field_simp [hp0, hpowj_ne, hden_left]
    ring
  exact congrArg Real.log hratio
end
end Robin1984
end S_6

section S_7
namespace Robin1984.FiniteSupport
noncomputable section
theorem simplifiedLayerGain_pos
    {q : Real} {j : Nat} (hq : 1 < q) (hj : 0 < j) :
    0 < simplifiedLayerGain q j := by
  unfold simplifiedLayerGain
  have hqpos : 0 < q := lt_trans zero_lt_one hq
  have hnum : 0 < q - 1 := by linarith
  have hpow : 0 < q ^ j - 1 :=
    pow_sub_one_pos_of_one_lt_of_pos_nat hq hj
  have hden : 0 < q * (q ^ j - 1) := mul_pos hqpos hpow
  have hfrac : 0 < (q - 1) / (q * (q ^ j - 1)) := div_pos hnum hden
  exact Real.log_pos (by linarith)
theorem simplifiedLayerThreshold_le_of_base_le
    {a b : Real} {j : Nat}
    (ha : 1 < a) (hab : a <= b) (hj : 0 < j) :
    simplifiedLayerGain b j / Real.log b <=
      simplifiedLayerGain a j / Real.log a := by
  have hb : 1 < b := lt_of_lt_of_le ha hab
  have hgain_le := simplifiedLayerGain_le_of_base_le
    (a := a) (b := b) (j := j) ha hab hj
  have hgain_b_nonneg : 0 <= simplifiedLayerGain b j :=
    le_of_lt (simplifiedLayerGain_pos hb hj)
  have hlog_a_pos : 0 < Real.log a := Real.log_pos ha
  have hlog_le : Real.log a <= Real.log b :=
    Real.log_le_log (lt_trans zero_lt_one ha) hab
  calc
    simplifiedLayerGain b j / Real.log b <=
        simplifiedLayerGain b j / Real.log a := by
          exact div_le_div_of_nonneg_left hgain_b_nonneg hlog_a_pos hlog_le
    _ <= simplifiedLayerGain a j / Real.log a := by
          exact div_le_div_of_nonneg_right hgain_le (le_of_lt hlog_a_pos)
end
end Robin1984.FiniteSupport
end S_7

section S_8
namespace Robin1984
noncomputable section
private theorem robin_div_le_iff_pos_m8 {a b c : Real} (hc : 0 < c) :
    a / c <= b <-> a <= b * c := by
  constructor
  . intro h
    calc
      a = (a / c) * c := by field_simp
      _ <= b * c := mul_le_mul_of_nonneg_right h hc.le
  . intro h
    calc
      a / c <= (b * c) / c := div_le_div_of_nonneg_right h hc.le
      _ = b := by field_simp
private theorem robin_le_div_iff_pos_m8 {a b c : Real} (hc : 0 < c) :
    a <= b / c <-> a * c <= b := by
  constructor
  . intro h
    calc
      a * c <= (b / c) * c := mul_le_mul_of_nonneg_right h hc.le
      _ = b := by field_simp
  . intro h
    calc
      a = (a * c) / c := by field_simp
      _ <= b / c := div_le_div_of_nonneg_right h hc.le
def robinRawEventWeight (lambda : Real) (v : Prod Nat Nat) : Real :=
  Robin1984.FiniteSupport.simplifiedLayerGain (v.1 : Real) v.2 - lambda * Real.log v.1
def robinLayerBox (cuts : List Nat) : Finset (Prod Nat Nat) :=
  (Finset.range cuts.length).biUnion (fun i =>
    (Nat.primesLE cuts[i]!).image (fun p => (p, i + 1)))
theorem robinLayerBox_mem {cuts : List Nat} {p j : Nat} :
    Membership.mem (robinLayerBox cuts) (p, j) <->
      And (0 < j) (And (j <= cuts.length)
        (And (Nat.Prime p) (p <= cuts[j - 1]!))) := by
  classical
  unfold robinLayerBox
  constructor
  . intro h
    choose i hi using Finset.mem_biUnion.mp h
    choose q hq using Finset.mem_image.mp hi.2
    have hEq : And (q = p) (i + 1 = j) := Prod.mk.inj hq.2
    have hp := Nat.mem_primesLE.mp hq.1
    have hiLt := Finset.mem_range.mp hi.1
    have hiEq : i = j - 1 := by omega
    have hqEq := hEq.1
    subst q
    subst i
    exact And.intro (by omega) (And.intro (by omega) (And.intro hp.2 hp.1))
  . intro h
    apply Finset.mem_biUnion.mpr
    refine Exists.intro (j - 1) (And.intro (Finset.mem_range.mpr (by omega)) ?_)
    apply Finset.mem_image.mpr
    exact Exists.intro p (And.intro (Nat.mem_primesLE.mpr (And.intro h.2.2.2 h.2.2.1))
      (by congr 1; omega))
theorem robinRawEventWeight_event (lambda : Real) (e : Robin1984.Event) :
    robinRawEventWeight lambda (e.p, e.j) = Robin1984.eventReducedWeight lambda e := by
  unfold robinRawEventWeight Robin1984.eventReducedWeight
  rw [event_gain_eq_caSimplifiedLayerGain]
theorem robinLayerBox_complete_signs {cuts : List Nat} {lambda : Real}
    (hTop : forall i : Nat, i < cuts.length ->
      2 <= cuts[i]! ->
      lambda * Real.log (cuts[i]! : Real) <=
        Robin1984.FiniteSupport.simplifiedLayerGain (cuts[i]! : Real) (i + 1))
    (hNext : forall i : Nat, i < cuts.length ->
      Robin1984.FiniteSupport.simplifiedLayerGain (max 2 (cuts[i]! + 1) : Nat) (i + 1) <=
        lambda * Real.log (max 2 (cuts[i]! + 1) : Nat))
    (hLast : Robin1984.FiniteSupport.simplifiedLayerGain 2 (cuts.length + 1) <=
      lambda * Real.log 2) :
    And
      (forall v, Membership.mem (robinLayerBox cuts) v -> 0 <= robinRawEventWeight lambda v)
      (forall e : Robin1984.Event, Not (Membership.mem (robinLayerBox cuts) (e.p, e.j)) ->
        Robin1984.eventReducedWeight lambda e <= 0) := by
  constructor
  . intro v hv
    have hm := robinLayerBox_mem.mp hv
    have hpOne : (1 : Real) < v.1 := by exact_mod_cast hm.2.2.1.one_lt
    have hcTwo : 2 <= cuts[v.2 - 1]! := hm.2.2.1.two_le.trans hm.2.2.2
    have hcOne : (1 : Real) < cuts[v.2 - 1]! := by exact_mod_cast (by omega : 1 < cuts[v.2 - 1]!)
    have hMono := Robin1984.FiniteSupport.simplifiedLayerThreshold_le_of_base_le
      (b := (cuts[v.2 - 1]! : Real))
      hpOne (by exact_mod_cast hm.2.2.2) hm.1
    have hTopI := hTop (v.2 - 1) (by omega) hcTwo
    have hJ : v.2 - 1 + 1 = v.2 := by omega
    rw [hJ] at hTopI
    have hLower : lambda <= Robin1984.FiniteSupport.simplifiedLayerGain (cuts[v.2 - 1]! : Real) v.2 /
        Real.log (cuts[v.2 - 1]! : Real) :=
      (robin_le_div_iff_pos_m8 (Real.log_pos hcOne)).mpr hTopI
    have h := (robin_le_div_iff_pos_m8 (Real.log_pos hpOne)).mp (hLower.trans hMono)
    unfold robinRawEventWeight
    linarith
  . intro e he
    have hjPos := e.hj
    have hpOne : (1 : Real) < e.p := by exact_mod_cast e.hp.one_lt
    have hBound : e.threshold <= lambda := by
      by_cases hj : e.j <= cuts.length
      . have hpCut : cuts[e.j - 1]! < e.p := by
          by_contra h
          apply he
          exact robinLayerBox_mem.mpr
            (And.intro e.hj (And.intro hj (And.intro e.hp (le_of_not_gt h))))
        have hBase : max 2 (cuts[e.j - 1]! + 1) <= e.p :=
          max_le e.hp.two_le (by omega)
        have hBaseOne : (1 : Real) < (max 2 (cuts[e.j - 1]! + 1) : Nat) := by
          exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) (le_max_left _ _))
        have hNextI := hNext (e.j - 1) (by omega)
        have hJ : e.j - 1 + 1 = e.j := by omega
        rw [hJ] at hNextI
        have hUpper := (robin_div_le_iff_pos_m8 (Real.log_pos hBaseOne)).mpr hNextI
        have hMono := Robin1984.FiniteSupport.simplifiedLayerThreshold_le_of_base_le
          (b := (e.p : Real))
          hBaseOne (by exact_mod_cast hBase) e.hj
        unfold Robin1984.Event.threshold
        rw [event_gain_eq_caSimplifiedLayerGain]
        exact hMono.trans hUpper
      . let f : Robin1984.Event := { p := e.p, j := cuts.length + 1, hp := e.hp, hj := Nat.succ_pos _ }
        have hLayer : e.threshold <= f.threshold :=
          Robin1984.event_threshold_antitone_same_prime (by rfl) (by dsimp [f]; omega)
        have hMono := Robin1984.FiniteSupport.simplifiedLayerThreshold_le_of_base_le
          (b := (e.p : Real))
          (by norm_num : (1 : Real) < 2) (by exact_mod_cast e.hp.two_le) (Nat.succ_pos cuts.length)
        have hUpper := (robin_div_le_iff_pos_m8 (Real.log_pos (by norm_num : (1 : Real) < 2))).mpr hLast
        have hf : f.threshold <= lambda := by
          unfold Robin1984.Event.threshold
          rw [event_gain_eq_caSimplifiedLayerGain]
          exact hMono.trans hUpper
        exact hLayer.trans hf
    exact (Robin1984.eventReducedWeight_nonpos_iff_threshold lambda e).mpr hBound
theorem robin_objective_le_finite_box {cuts : List Nat} {lambda : Real}
    (hSigns : And
      (forall v, Membership.mem (robinLayerBox cuts) v -> 0 <= robinRawEventWeight lambda v)
      (forall e : Robin1984.Event, Not (Membership.mem (robinLayerBox cuts) (e.p, e.j)) ->
        Robin1984.eventReducedWeight lambda e <= 0))
    {n : Nat} (hn : 0 < n) :
    Real.log (abundancy n) - lambda * Real.log (n : Real) <=
      Finset.sum (robinLayerBox cuts) (robinRawEventWeight lambda) := by
  classical
  let f : Robin1984.Event -> Prod Nat Nat := fun e => (e.p, e.j)
  have hInj : Function.Injective f := by
    intro e d h
    have hp : e.p = d.p := congrArg Prod.fst h
    have hj : e.j = d.j := congrArg Prod.snd h
    cases e
    cases d
    cases hp
    cases hj
    rfl
  let actual := (actualExponentEvents n).image f
  let base := robinLayerBox cuts
  let common := actual.filter (fun v => Membership.mem base v)
  have hCommonA : common <= actual := Finset.filter_subset _ _
  have hCommonB : common <= base := by
    intro v hv
    exact (Finset.mem_filter.mp hv).2
  have hSplit := Finset.sum_sdiff hCommonA (f := robinRawEventWeight lambda)
  have hOutside : Finset.sum (SDiff.sdiff actual common) (robinRawEventWeight lambda) <= 0 := by
    apply Finset.sum_nonpos
    intro v hv
    have ha := Finset.mem_sdiff.mp hv
    choose e he using Finset.mem_image.mp ha.1
    have hNot : Not (Membership.mem base v) := by
      intro h
      exact ha.2 (Finset.mem_filter.mpr (And.intro ha.1 h))
    rw [<- he.2] at hNot
    rw [<- he.2]
    change robinRawEventWeight lambda (e.p, e.j) <= 0
    rw [robinRawEventWeight_event]
    exact hSigns.2 e hNot
  have hCommon : Finset.sum common (robinRawEventWeight lambda) <=
      Finset.sum base (robinRawEventWeight lambda) :=
    Finset.sum_le_sum_of_subset_of_nonneg hCommonB (fun v hv _ => hSigns.1 v hv)
  have hActual : Finset.sum actual (robinRawEventWeight lambda) =
      Real.log (abundancy n) - lambda * Real.log (n : Real) := by
    dsimp only [actual]
    rw [Finset.sum_image (fun _ _ _ _ h => hInj h)]
    simp only [f, robinRawEventWeight_event]
    change Robin1984.eventPacketReducedWeight lambda (actualExponentEvents n) = _
    rw [<- caLogObjective_eq_actualExponentEvents_eventPacketReducedWeight hn.ne',
      caLogObjective_eq_log_abundancy_sub hn]
  linarith
end
end Robin1984
end S_8

section S_9
namespace Robin1984
def robinPacketNumerator (S : Finset (Prod Nat Nat)) : Nat :=
  S.prod (fun v => v.1^(v.2 + 1) - 1)
def robinPacketDenominator (S : Finset (Prod Nat Nat)) : Nat :=
  S.prod (fun v => v.1 * (v.1^v.2 - 1))
def robinPacketBaseProduct (S : Finset (Prod Nat Nat)) : Nat :=
  S.prod Prod.fst
theorem robinRawEventWeight_eq_log_products {v : Prod Nat Nat}
    (hp : 2 <= v.1) (hj : 0 < v.2) (lambda : Real) :
    robinRawEventWeight lambda v =
      Real.log ((v.1^(v.2 + 1) - 1 : Nat) : Real) -
        Real.log ((v.1 * (v.1^v.2 - 1) : Nat) : Real) - lambda * Real.log v.1 := by
  have hpOne : 1 < v.1 := by omega
  have hPow : 1 < v.1^v.2 := Nat.one_lt_pow hj.ne' hpOne
  have hPowNext : 1 < v.1^(v.2 + 1) := Nat.one_lt_pow (Nat.succ_ne_zero _) hpOne
  have hpR : (0 : Real) < v.1 := by exact_mod_cast (by omega : 0 < v.1)
  have hPowR : (0 : Real) < (v.1 : Real)^v.2 - 1 := by
    have h : (1 : Real) < (v.1 : Real)^v.2 := by exact_mod_cast hPow
    linarith
  have hPowNextR : (0 : Real) < (v.1 : Real)^(v.2 + 1) - 1 := by
    have h : (1 : Real) < (v.1 : Real)^(v.2 + 1) := by exact_mod_cast hPowNext
    linarith
  have hRatio : 1 + ((v.1 : Real) - 1) / ((v.1 : Real) * ((v.1 : Real)^v.2 - 1)) =
      ((v.1 : Real)^(v.2 + 1) - 1) / ((v.1 : Real) * ((v.1 : Real)^v.2 - 1)) := by
    rw [pow_succ]
    field_simp
    ring
  unfold robinRawEventWeight Robin1984.FiniteSupport.simplifiedLayerGain
  rw [hRatio, Real.log_div hPowNextR.ne' (mul_pos hpR hPowR).ne']
  rw [Nat.cast_sub hPowNext.le, Nat.cast_mul, Nat.cast_sub hPow.le]
  push_cast
  rfl
theorem robinPacketProducts_pos {S : Finset (Prod Nat Nat)}
    (hShape : forall v, Membership.mem S v -> And (2 <= v.1) (0 < v.2)) :
    And (0 < robinPacketNumerator S)
      (And (0 < robinPacketDenominator S) (0 < robinPacketBaseProduct S)) := by
  have hNum : 0 < robinPacketNumerator S := by
    apply Finset.prod_pos
    intro v hv
    have h := hShape v hv
    exact Nat.sub_pos_of_lt (Nat.one_lt_pow (Nat.succ_ne_zero _) (by omega))
  have hDen : 0 < robinPacketDenominator S := by
    apply Finset.prod_pos
    intro v hv
    have h := hShape v hv
    exact Nat.mul_pos (by omega)
      (Nat.sub_pos_of_lt (Nat.one_lt_pow h.2.ne' (by omega)))
  have hBase : 0 < robinPacketBaseProduct S := by
    apply Finset.prod_pos
    intro v hv
    have h := hShape v hv
    omega
  exact And.intro hNum (And.intro hDen hBase)
theorem robinRawEventWeight_sum_eq_integer_products {S : Finset (Prod Nat Nat)}
    (hShape : forall v, Membership.mem S v -> And (2 <= v.1) (0 < v.2)) (lambda : Real) :
    S.sum (robinRawEventWeight lambda) =
      Real.log (robinPacketNumerator S : Real) -
        Real.log (robinPacketDenominator S : Real) -
          lambda * Real.log (robinPacketBaseProduct S : Real) := by
  have hNum : forall v, Membership.mem S v -> Not (((v.1^(v.2 + 1) - 1 : Nat) : Real) = 0) := by
    intro v hv
    have h := hShape v hv
    have hPos := Nat.sub_pos_of_lt (Nat.one_lt_pow (Nat.succ_ne_zero v.2) (by omega : 1 < v.1))
    exact_mod_cast hPos.ne'
  have hDen : forall v, Membership.mem S v -> Not (((v.1 * (v.1^v.2 - 1) : Nat) : Real) = 0) := by
    intro v hv
    have h := hShape v hv
    have hPos := Nat.mul_pos (by omega : 0 < v.1)
      (Nat.sub_pos_of_lt (Nat.one_lt_pow h.2.ne' (by omega : 1 < v.1)))
    exact_mod_cast hPos.ne'
  have hBase : forall v, Membership.mem S v -> Not ((v.1 : Real) = 0) := by
    intro v hv
    have h := hShape v hv
    exact_mod_cast (by omega : Not (v.1 = 0))
  unfold robinPacketNumerator robinPacketDenominator robinPacketBaseProduct
  rw [Finset.prod_natCast, Finset.prod_natCast, Finset.prod_natCast,
    Real.log_prod hNum, Real.log_prod hDen, Real.log_prod hBase,
    Finset.mul_sum, <- Finset.sum_sub_distrib, <- Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  exact robinRawEventWeight_eq_log_products (hShape v hv).1 (hShape v hv).2 lambda
def robinBoxProduct (cuts : List Nat) (f : Prod Nat Nat -> Nat) : Nat :=
  (Finset.range cuts.length).prod (fun i =>
    (Nat.primesLE cuts[i]!).prod (fun p => f (p, i + 1)))
theorem robinLayerBox_prod (cuts : List Nat) (f : Prod Nat Nat -> Nat) :
    (robinLayerBox cuts).prod f = robinBoxProduct cuts f := by
  classical
  unfold robinLayerBox robinBoxProduct
  have hDisjoint : Set.PairwiseDisjoint (Finset.range cuts.length : Set Nat)
      (fun i => (Nat.primesLE cuts[i]!).image (fun p => (p, i + 1))) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro v hi hj
    choose p hp using Finset.mem_image.mp hi
    choose q hq using Finset.mem_image.mp hj
    have hiEq : i + 1 = v.2 := congrArg Prod.snd hp.2
    have hjEq : j + 1 = v.2 := congrArg Prod.snd hq.2
    exact hij (by omega)
  rw [Finset.prod_biUnion hDisjoint]
  apply Finset.prod_congr rfl
  intro i _
  rw [Finset.prod_image (fun a _ b _ h => (Prod.mk.inj h).1)]
theorem robinRawEventWeight_sum_eq_box_products (cuts : List Nat) (lambda : Real) :
    (robinLayerBox cuts).sum (robinRawEventWeight lambda) =
      Real.log (robinBoxProduct cuts (fun v => v.1^(v.2 + 1) - 1) : Real) -
        Real.log (robinBoxProduct cuts (fun v => v.1 * (v.1^v.2 - 1)) : Real) -
          lambda * Real.log (robinBoxProduct cuts Prod.fst : Real) := by
  have hShape : forall v, Membership.mem (robinLayerBox cuts) v -> And (2 <= v.1) (0 < v.2) := by
    intro v hv
    have h := robinLayerBox_mem.mp hv
    exact And.intro h.2.2.1.two_le h.1
  rw [robinRawEventWeight_sum_eq_integer_products hShape lambda]
  unfold robinPacketNumerator robinPacketDenominator robinPacketBaseProduct
  rw [robinLayerBox_prod, robinLayerBox_prod, robinLayerBox_prod]
end Robin1984
end S_9

section S_10
namespace Robin1984
def robinPrimeBlockProduct (start count : Nat) (f : Nat -> Nat) : Nat :=
  (Finset.range count).prod (fun i => if Nat.Prime (start + i) then f (start + i) else 1)
theorem robinPrimeBlockProduct_add (start a b : Nat) (f : Nat -> Nat) :
    robinPrimeBlockProduct start (a + b) f =
      robinPrimeBlockProduct start a f * robinPrimeBlockProduct (start + a) b f := by
  unfold robinPrimeBlockProduct
  rw [Finset.prod_range_add]
  simp only [Nat.add_assoc]
theorem robinPrimeBlockProduct_eq_primesLE (c : Nat) (f : Nat -> Nat) :
    robinPrimeBlockProduct 0 (c + 1) f = (Nat.primesLE c).prod f := by
  simp only [robinPrimeBlockProduct, Nat.primesLE_eq_filter_range, Finset.prod_filter,
    Nat.zero_add]
structure RobinPrimeProductBlock where
  start : Nat
  count : Nat
  numerator : Nat
  denominator : Nat
  baseProduct : Nat
def robinSmallPrimes : List Nat :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
   179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271,
   277, 281, 283, 293, 307, 311, 313, 317]
private lemma robinSmallPrimes_cover :
    ∀ d : Fin 318, d.val ∈ robinSmallPrimes ∨ d.val < 2 ∨
      ∃ q ∈ ([2, 3, 5, 7, 11, 13, 17] : List Nat), q < d.val ∧ d.val % q = 0 := by
  decide +kernel
private lemma mem_robinSmallPrimes_of_prime {d : Nat} (hd : Nat.Prime d) (h317 : d ≤ 317) :
    d ∈ robinSmallPrimes := by
  rcases robinSmallPrimes_cover ⟨d, by omega⟩ with hmem | hlt | ⟨q, hq, hqlt, hmod⟩
  · exact hmem
  · dsimp only at hlt; have := hd.two_le; omega
  · dsimp only at hqlt hmod
    have hq2 : 2 ≤ q := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
    have hdvd : q ∣ d := Nat.dvd_of_mod_eq_zero hmod
    rcases hd.eq_one_or_self_of_dvd q hdvd with h1 | hself <;> omega
def robinIsPrimeBool (n : Nat) : Bool :=
  if n < 2 then false else robinSmallPrimes.all (fun p => if p * p ≤ n then n % p != 0 else true)
private lemma robinSmallPrimes_ge_two : ∀ p ∈ robinSmallPrimes, 2 ≤ p := by decide +kernel
private lemma robinIsPrimeBool_eq_true_iff {n : Nat} (hn : n ≤ 100000) :
    robinIsPrimeBool n = true ↔ Nat.Prime n := by
  unfold robinIsPrimeBool
  by_cases h2 : n < 2
  · simp only [h2, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro hp; have := hp.two_le; omega
  · simp only [h2, ↓reduceIte, List.all_eq_true]
    constructor
    · intro hall
      by_contra hnotp
      have hne0 : n ≠ 0 := by omega
      have hne1 : n ≠ 1 := by omega
      have hd_prime : Nat.Prime n.minFac := Nat.minFac_prime hne1
      have hd_sq : n.minFac * n.minFac ≤ n := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnotp
      have hd_le : n.minFac ≤ 317 := by nlinarith
      have hd_mem : n.minFac ∈ robinSmallPrimes := mem_robinSmallPrimes_of_prime hd_prime hd_le
      have hc := hall n.minFac hd_mem
      simp only [hd_sq, ↓reduceIte, bne_iff_ne, ne_eq] at hc
      exact hc (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
    · intro hp p hp_mem
      have hp2 : 2 ≤ p := robinSmallPrimes_ge_two p hp_mem
      by_cases hsq : p * p ≤ n
      · simp only [hsq, ↓reduceIte, bne_iff_ne, ne_eq]
        intro hmod
        have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
        rcases hp.eq_one_or_self_of_dvd p hdvd with h1 | hself
        · omega
        · subst hself; nlinarith
      · simp [hsq]
def robinBlockProd3 (start : Nat) : Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | 0, num, den, bas => (num, den, bas)
  | c + 1, num, den, bas =>
    let p := start + c
    if robinIsPrimeBool p then
      robinBlockProd3 start c (num * (p * p - 1)) (den * (p * (p - 1))) (bas * p)
    else
      robinBlockProd3 start c num den bas
private lemma robinBlockProd3_eq {start count num den bas : Nat}
    (h : start + count ≤ 100000) :
    robinBlockProd3 start count num den bas =
      (num * robinPrimeBlockProduct start count (fun p => p ^ 2 - 1),
       den * robinPrimeBlockProduct start count (fun p => p * (p - 1)),
       bas * robinPrimeBlockProduct start count (fun p => p)) := by
  induction count generalizing num den bas with
  | zero => simp [robinBlockProd3, robinPrimeBlockProduct]
  | succ c ih =>
    have hlt : start + c ≤ 100000 := by omega
    have hiff := robinIsPrimeBool_eq_true_iff hlt
    change (if robinIsPrimeBool (start + c) then
        robinBlockProd3 start c (num * ((start + c) * (start + c) - 1))
          (den * ((start + c) * ((start + c) - 1))) (bas * (start + c))
      else robinBlockProd3 start c num den bas) = _
    by_cases hp : robinIsPrimeBool (start + c) = true
    · have hnp : Nat.Prime (start + c) := hiff.mp hp
      rw [if_pos hp, ih hlt]
      simp only [robinPrimeBlockProduct, Finset.prod_range_succ, if_pos hnp, sq, Prod.mk.injEq]
      refine ⟨by ac_rfl, by ac_rfl, by ac_rfl⟩
    · have hnp : ¬Nat.Prime (start + c) := fun h' => hp (hiff.mpr h')
      rw [if_neg hp, ih hlt]
      simp only [robinPrimeBlockProduct, Finset.prod_range_succ, if_neg hnp, mul_one, Prod.mk.injEq, and_self]
def RobinPrimeProductBlockChecks (b : RobinPrimeProductBlock) : Prop :=
  b.count ≤ 1024 ∧ b.start + b.count ≤ 100000 ∧
    robinBlockProd3 b.start b.count 1 1 1 = (b.numerator, b.denominator, b.baseProduct)
instance (b : RobinPrimeProductBlock) : Decidable (RobinPrimeProductBlockChecks b) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))
theorem RobinPrimeProductBlockChecks.numerator_eq {b : RobinPrimeProductBlock}
    (h : RobinPrimeProductBlockChecks b) :
    robinPrimeBlockProduct b.start b.count (fun p => p^2 - 1) = b.numerator := by
  have heq := robinBlockProd3_eq (num := 1) (den := 1) (bas := 1) h.2.1
  rw [h.2.2] at heq
  simpa only [one_mul, Prod.mk.injEq] using (congrArg Prod.fst heq).symm
theorem RobinPrimeProductBlockChecks.denominator_eq {b : RobinPrimeProductBlock}
    (h : RobinPrimeProductBlockChecks b) :
    robinPrimeBlockProduct b.start b.count (fun p => p * (p - 1)) = b.denominator := by
  have heq := robinBlockProd3_eq (num := 1) (den := 1) (bas := 1) h.2.1
  rw [h.2.2] at heq
  simpa only [one_mul] using (congrArg (fun x => x.2.1) heq).symm
theorem RobinPrimeProductBlockChecks.baseProduct_eq {b : RobinPrimeProductBlock}
    (h : RobinPrimeProductBlockChecks b) :
    robinPrimeBlockProduct b.start b.count (fun p => p) = b.baseProduct := by
  have heq := robinBlockProd3_eq (num := 1) (den := 1) (bas := 1) h.2.1
  rw [h.2.2] at heq
  simpa only [one_mul] using (congrArg (fun x => x.2.2) heq).symm
def RobinPrimeBlocksCover (lo hi : Nat) : List RobinPrimeProductBlock -> Prop
  | [] => lo = hi
  | b :: bs => And (lo = b.start) (RobinPrimeBlocksCover (b.start + b.count) hi bs)
instance robinPrimeBlocksCoverDecidable (lo hi : Nat) (bs : List RobinPrimeProductBlock) :
    Decidable (RobinPrimeBlocksCover lo hi bs) :=
  match bs with
  | [] => inferInstanceAs (Decidable (lo = hi))
  | b :: tail => by
    letI := robinPrimeBlocksCoverDecidable (b.start + b.count) hi tail
    exact inferInstanceAs (Decidable (And _ _))
theorem RobinPrimeBlocksCover.product {lo hi : Nat} {bs : List RobinPrimeProductBlock}
    (hCover : RobinPrimeBlocksCover lo hi bs)
    (f : Nat -> Nat) (v : RobinPrimeProductBlock -> Nat)
    (hValues : forall b, Membership.mem bs b -> robinPrimeBlockProduct b.start b.count f = v b) :
    robinPrimeBlockProduct 0 hi f = robinPrimeBlockProduct 0 lo f * (bs.map v).prod := by
  induction bs generalizing lo with
  | nil =>
    change lo = hi at hCover
    subst lo
    simp
  | cons b tail ih =>
    change And (lo = b.start) (RobinPrimeBlocksCover (b.start + b.count) hi tail) at hCover
    have hTail := ih hCover.2 (fun c hc => hValues c (List.mem_cons_of_mem b hc))
    have hFirst := hValues b (by simp)
    rw [hTail, robinPrimeBlockProduct_add, Nat.zero_add, hFirst]
    rw [hCover.1]
    simp only [List.map_cons, List.prod_cons]
    exact mul_assoc _ _ _
theorem RobinPrimeBlocksCover.prime_prefix {c : Nat} {bs : List RobinPrimeProductBlock}
    (hCover : RobinPrimeBlocksCover 0 (c + 1) bs)
    (f : Nat -> Nat) (v : RobinPrimeProductBlock -> Nat)
    (hValues : forall b, Membership.mem bs b -> robinPrimeBlockProduct b.start b.count f = v b) :
    (Nat.primesLE c).prod f = (bs.map v).prod := by
  have h := hCover.product f v hValues
  rw [robinPrimeBlockProduct_eq_primesLE] at h
  simpa only [robinPrimeBlockProduct, Finset.range_zero, Finset.prod_empty, one_mul] using h
theorem robinBoxProduct_cons (c : Nat) (cuts : List Nat) (f : Prod Nat Nat -> Nat) :
    robinBoxProduct (c :: cuts) f = (Nat.primesLE c).prod (fun p => f (p, 1)) *
      robinBoxProduct cuts (fun v => f (v.1, v.2 + 1)) := by
  simp [robinBoxProduct, Finset.prod_range_succ', Nat.add_assoc, mul_comm]
end Robin1984
end S_10

section S_11
namespace Robin1984
def robinPrimeBlock000 : RobinPrimeProductBlock where
  start := 0
  count := 18
  numerator := 160526499840
  denominator := 47048601600
  baseProduct := 510510
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock000_checks : RobinPrimeProductBlockChecks robinPrimeBlock000 := by
  decide +kernel
def robinPrimeBlock001 : RobinPrimeProductBlock where
  start := 18
  count := 11
  numerator := 190080
  denominator := 173052
  baseProduct := 437
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock001_checks : RobinPrimeProductBlockChecks robinPrimeBlock001 := by
  decide +kernel
def robinPrimeBlock002 : RobinPrimeProductBlock where
  start := 29
  count := 18
  numerator := 3424899760128000
  denominator := 2979235241740800
  baseProduct := 58642669
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock002_checks : RobinPrimeProductBlockChecks robinPrimeBlock002 := by
  decide +kernel
def robinPrimeBlock003 : RobinPrimeProductBlock where
  start := 47
  count := 30
  numerator := 9673106229556993327104000
  denominator := 8620381316892759711897600
  baseProduct := 3113232716449
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock003_checks : RobinPrimeProductBlockChecks robinPrimeBlock003 := by
  decide +kernel
def robinPrimeBlock004 : RobinPrimeProductBlock where
  start := 77
  count := 44
  numerator := 601731624334985396978343896678400000
  denominator := 548434058992861157328881671549747200
  baseProduct := 776093850365240417
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock004_checks : RobinPrimeProductBlockChecks robinPrimeBlock004 := by
  decide +kernel
def robinPrimeBlock005 : RobinPrimeProductBlock where
  start := 121
  count := 64
  numerator := 29139543909607388291344386512580055590449971200000000
  denominator := 26940680320947695790881845886666693252461254574080000
  baseProduct := 170747768525029167262956271
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock005_checks : RobinPrimeProductBlockChecks robinPrimeBlock005 := by
  decide +kernel
def robinPrimeBlock006 : RobinPrimeProductBlock where
  start := 185
  count := 90
  numerator := 3441055422298317985962011876623554667740731792871796263119486976000000000000
  denominator := 3208199148311804243338162563207354693202753217287616688671405050429440000000
  baseProduct := 58669672700730402561167463176047360583
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock006_checks : RobinPrimeProductBlockChecks robinPrimeBlock006 := by
  decide +kernel
def robinPrimeBlock007 : RobinPrimeProductBlock where
  start := 275
  count := 121
  numerator := 654481494117079119454072982862431884532357299373035397132155726958108309950552428930662400000000
  denominator := 617953753725743606382279190868069932396194925565484009765220647173582852199348838847528042496000
  baseProduct := 809071570100634918731540230003790633463788552651
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock007_checks : RobinPrimeProductBlockChecks robinPrimeBlock007 := by
  decide +kernel
end Robin1984
end S_11

section S_12
namespace Robin1984
def robinPrimeBlock008 : RobinPrimeProductBlock where
  start := 396
  count := 162
  numerator := 31395723403708433406994365232372480124513610327579607310529342694750177541296131756359184121779710601263886561705984000000000000000000
  denominator := 29755734154969912658567887080915572492408768129385368699357088484856057143929382334827096111685985977314788901016277958105497600000000
  baseProduct := 5603514960483798408565218668209984966325127951665257064452770092723
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock008_checks : RobinPrimeProductBlockChecks robinPrimeBlock008 := by
  decide +kernel
def robinPrimeBlock009 : RobinPrimeProductBlock where
  start := 558
  count := 214
  numerator := 452795581669531709542792897633813727107394376693806429931519136013342836569320144493774966612534478854345443969100990730047777340309073220439200378426994691086329273384960000000000000000000000
  denominator := 429924226014935611108486334038640438045028134275543071938907518741404063052076990003469463294207561302802552236500048583135589484367675156081592147135964107878664945426010828963840000000000000
  baseProduct := 672927731803967353734206996442202116524351242005741468606301476074073105995933628847058513088643
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock009_checks : RobinPrimeProductBlockChecks robinPrimeBlock009 := by
  decide +kernel
def robinPrimeBlock010 : RobinPrimeProductBlock where
  start := 772
  count := 252
  numerator := 464992277578396946607439578945096841088441803508669859592938374036635986620272006475446733291730035316076852113105380963696328393263446856709208096158716898627072554018670342434767754352187209154560000000000000000
  denominator := 446688495102192450680357948992100987425904837694381013149508371990268874163528328189229998585642502637952924104589940877612852935115053363320561324147449063002195042691524419555292091383707438028291466854400000000
  baseProduct := 21564166379069140260962819187785218945553385240171543976835320457865435753078220652006196584305259291138461
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock010_checks : RobinPrimeProductBlockChecks robinPrimeBlock010 := by
  decide +kernel
def robinPrimeBlock011 : RobinPrimeProductBlock where
  start := 1024
  count := 25
  numerator := 1224469158825369600
  denominator := 1220924503271014560
  baseProduct := 1106558897
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock011_checks : RobinPrimeProductBlockChecks robinPrimeBlock011 := by
  decide +kernel
def robinPrimeBlock012 : RobinPrimeProductBlock where
  start := 1049
  count := 343
  numerator := 26643724448696590503272854221643488774036775767875128268039645197892976750657947482397808534719633531526551629476259886768922018805518285358901166115192862698616506947112104094082246397210003489825886236707506432843267702532014996941282745874063158149120000000000000000000000000000000
  denominator := 25642365119076244133156336802884006875921584206639689219395857814990796371090308250319656707196613962807588377951828288590484925890268326092550067230220849171659400789388086948700055904238099886587866639123758609077847918546123277685509766446937602654555695104602931200000000000000000
  baseProduct := 5161838893933143891105668025078950003498057121175833949020085779023806298800039004280873342970830920770079659107146180494631509793801489601643
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock012_checks : RobinPrimeProductBlockChecks robinPrimeBlock012 := by
  decide +kernel
def robinPrimeBlock013 : RobinPrimeProductBlock where
  start := 1392
  count := 415
  numerator := 195297524696127020891040687572952384615599585503691446197949377518108253352777599850435923247195908091704251434532110465947034915147979007479543224488350144574594270145931896453054251421049169021735923883585582800246920161030511654619939660091624313619180210001777433493225644137135519701350513806696743398346327588515725837701379784704000000000000000000000000000000000000
  denominator := 188275608999574834538317346089909880608949107161005440326842676510548790828747044711100484234559131285565575828705255220679796017522272376321840874696514284560132827257681118227995386242960766804988445914912175044997679149825020895746436498538998523097373097014120442232423228957122213712511763957852317834971324810491716185849372414371503241711042180205772800000000000000
  baseProduct := 441929934359480834883113903630389010042188257930709228349806529772785641667425824532013213365595957901268162474383018302558400564005944121508881326407981337702659263137918106064909732871
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock013_checks : RobinPrimeProductBlockChecks robinPrimeBlock013 := by
  decide +kernel
def robinPrimeBlock014 : RobinPrimeProductBlock where
  start := 1807
  count := 241
  numerator := 140563145856097899961600924264583368642530560123491062422046644381716813430168897521696240796153101896038532041882533734848784071112154039957689941902857534758772644121502600396800000000000000000000
  denominator := 138395533030999867192523211314644598240407697888119399960955284157606446402807700420259635442413701427165225713941795037141707713371079850189312559738930324949586496480937995944730527006720000000000
  baseProduct := 374919030600741555545728913168043403571666422180403795305681172977613359498932396074564234309170403
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock014_checks : RobinPrimeProductBlockChecks robinPrimeBlock014 := by
  decide +kernel
def robinPrimeBlock015 : RobinPrimeProductBlock where
  start := 2048
  count := 267
  numerator := 524723972876727086196805798086939736405134791247946831709492555785384904456827011355410608950182626558782233301964611038544897907789975076710602824384542402701622440763352270039326598244193757197334984774558469324800000000000000000000
  denominator := 516370580305693285768727464967121159012425764424308943129079328281465303009246420056161017225698727457279678637880975643561557240243393975271128746584465230089137971227259477472887384323345792854131393742819840037139303628800000000000
  baseProduct := 724381005330951164189103636140573445179386588644699566357171170335063607917190070267862406031688955311349524032604821
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock015_checks : RobinPrimeProductBlockChecks robinPrimeBlock015 := by
  decide +kernel
end Robin1984
end S_12

section S_13
namespace Robin1984
def robinPrimeBlock016 : RobinPrimeProductBlock where
  start := 2315
  count := 613
  numerator := 1253760934171125409512079697348445713741102597700540799897593288820586748433564164701785010151467017450351902704241083442999244174256086433185223510766395292139904819179116498828201059512344413858910663923740095639231175265842377989265422886381719357913902348444704200474085403974463927693784477651871409526233659486639297209224871996347447638045453420659402512837662906313023804309016584379910484618655768864032986310466356802553105197382889686404185386849492570480004560421867894080701328261120000000000000000000000000000000000000000000000
  denominator := 1216447112588999623752896554146914789202646045693776034883420820221648972570199820932870025420308808919105925239987048661824790639497939726507283853554286363558614735396631715906117319446945919780217949447203439106644629871592913828718945499343905021019842656895192919442435203066512983009816255977398190571955186550860722132353137453518017997683684313690434648389336792178997158634858996738463908579878043146563659704560763847255621334809054433256376198437651694871847240046830488272858126926135318438843168628460748800000000000000000000000
  baseProduct := 1119721168058499199327146623210098538435609481361579710223896108186225825915789614385496363909316645596367602163170143414175731058556382249200426151324628792104192903399236659042079744138232728016744342628939393076426121954447850672171559428564441773490765531669940366879
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock016_checks : RobinPrimeProductBlockChecks robinPrimeBlock016 := by
  decide +kernel
def robinPrimeBlock017 : RobinPrimeProductBlock where
  start := 2928
  count := 144
  numerator := 1923168708850220874403612238244625700731427878601289307549343248190131851634391352553994981474304000000000000000
  denominator := 1912951752256261687829111662620343987111402202224191097563161324628366772237765375611704378882453762211840000000
  baseProduct := 43853986376270782885047063660741532517300504609483266909
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock017_checks : RobinPrimeProductBlockChecks robinPrimeBlock017 := by
  decide +kernel
def robinPrimeBlock018 : RobinPrimeProductBlock where
  start := 3072
  count := 591
  numerator := 12142019994193120129800296941351930405156678988980926412004639935298323659983261070205670887578817978037433439961558360287232684772654360157829260499021904756003823540079100226837416686060713991665424067926221143604318829380469431613902083779055357964582499357534116974823092479397985651160540610696501095215664702470751791764873598885667565384981831306729800310576454352633585927854037546210817572401863928824016822464314672054652987403332751932964057772697059328000000000000000000000000000000000000000000000
  denominator := 11885511272777131433488759635817296862655312474184859554705207677485909678222452483121886277678101924949194053107274906445377005287681809622633024255559455320846941083637788583179532714186281096797969921756538269197166081954840532294042496413672591704915058534990911136131630406803856978451997603013575539107345337361524546480708790424213491179309902849158308116762315096623046152111174654214261158046316768909313200513234843142347693997472766618457375860815031007960348476544404217135104000000000000000000000
  baseProduct := 110191184274415031325312871449915102622652414392348767165152567215701729744831753572571322946322201609783333770567366562509983380679154281583565328746381189079738556707428015837408714076249256584572005707024011013108107942212980267342072979963196794161241
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock018_checks : RobinPrimeProductBlockChecks robinPrimeBlock018 := by
  decide +kernel
def robinPrimeBlock019 : RobinPrimeProductBlock where
  start := 3663
  count := 433
  numerator := 242716478383021209058068252473196934862295397400217042539813769515900114238517420990725305960437074031288367656288211519469306041099100059331336302487088116185466829366954462410756651523442507104542766894661990724015114763455938356876469169875405445242815599056838402581519075785825763386308027924189925757984527359029719161201480978494129098394173440000000000000000000000000000000
  denominator := 239420029215120420612659973487355701559483789136327639199926169780753124026140177840620017986294766679997710046618408275292693829311130906952246869253266236227610122267155438231767725153298602703878297632802005690732681413305353557665214991327393970464158273950960763144779523555439556907956267699694240413251646796937634396076470453754856764107781559045997985792000000000000000000
  baseProduct := 15579388173759653066302639997044311447372542517892172854039014189533730772904728716682940662385037467744168736055655570255667496817350473134149595475612707112184817994129670773156387856676371
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock019_checks : RobinPrimeProductBlockChecks robinPrimeBlock019 := by
  decide +kernel
def robinPrimeBlock020 : RobinPrimeProductBlock where
  start := 4096
  count := 433
  numerator := 58106405460394563696652934163746842262951766477867283323222104612266491523873260578469044944863785307004047576015538391980472478373435021422977018044606611275369756048374686313145406872406532632561985645745634757496302826519713301396254070277457746804617918885276152631812378098686803584233002386642823518438050678351196946618200912601735495680000000000000000000000000000
  denominator := 57423396077948181931819116781488887692771882843188705921749991183580016575997505318459246029772855258706180317009732297293293685663928165536386315300036291631385551164472246137291017127719060801376963257346884560850772259891173223154350982430267216182799443829262954430392062983366638046044893622551715543452656125719451846745680162259137891595379136475955200000000000000
  baseProduct := 241053033434919102335720224348136637694224996250001892087956176556415003471824512296436323636886496768742598992704719392331521760337850423898087403943103840265227185604938761959094014133
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock020_checks : RobinPrimeProductBlockChecks robinPrimeBlock020 := by
  decide +kernel
def robinPrimeBlock021 : RobinPrimeProductBlock where
  start := 4529
  count := 591
  numerator := 721473060470969229175170676647609330217060938375952368288622229179149643711976553343994418930774666965843447247620244578367090755402072297220285381959942965174900782846056299974732616716799944662290921039295618550135376439503695155949863621944428955342192834307522388704475012519846604515708741622042351613415109466730226778611413413633436874537859158588303354466072032614071619702958173234331457121135687571816785344951895645331011637507424277292656905298235726233600000000000000000000000000000000000000000000000000
  denominator := 711104764679930732564897843183423058265070761912194076524883758309646335743128024436133707264965580010406230009658607800854965208739340287567052713672721806070579356314245668137566147501601615111713466453900414123320312994720598193383745542474812642252161315146096000568514909883364191681428900281674808828933214554191835505417459724697366732282537599081527620908035517281354054080791953057826265300456101275997157992765964322314964154125784318978229067967741984741288253501704616476441313280000000000000000000000000
  baseProduct := 849396976258564838505012482233143495106314697375728044574813946628347366706766531682985471707119744015689833296358989855986818140837538193807057114720067024708710918986059451335360353594260894801508855367337524739280237804864569391729941707807809843777058821
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock021_checks : RobinPrimeProductBlockChecks robinPrimeBlock021 := by
  decide +kernel
def robinPrimeBlock022 : RobinPrimeProductBlock where
  start := 5120
  count := 423
  numerator := 305521873409792845058270695451297794709933228251817183558169502713555073968141246520434238039856702549432355934254337611058894652724989444999388801622256492934655065248278846927187262299490807939971030301907119233934411444972495466291107282712987088840046509681254682996293456275851088811411518743653744563200480772699979776000000000000000000000000000
  denominator := 302850494802570230531868899061228698239832105571195731322611979374334444283122966200330030469059788439378258557032864996094281275171455650768831932964764155340864387684676921202203758839815658104074687402442206896191316437079084263424390972947023099740781756179038741406677454048158513318491610511774364075086721984177655728704887717888000000000000000
  baseProduct := 17479198354044127505390501404138656684808513262453746501564737853415371434121937551193993863903062068795166019297801375092861735977823981330424682895375911171961960487824992603
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock022_checks : RobinPrimeProductBlockChecks robinPrimeBlock022 := by
  decide +kernel
def robinPrimeBlock023 : RobinPrimeProductBlock where
  start := 5543
  count := 601
  numerator := 6227750477733186879792177516718282241308645636682721882830799005446215556482882879765630280028858502834074013816162812217064542944872508897390506750414854262822110871012446235038792430981065524233938300186984783337442144758437244201956682502135236759310340436441133684807439706882889829786991041879434611204372673216427776409768533613689793278671081987810260729519059786840291561671792675593366800645556392526715406268538700590128774435308880539334369247622244150582804524040192000000000000000000000000000000000000000000
  denominator := 6154612387219755961370148787402093250020103914138010845182085951528135879878263220454707410645069912413079853278880507923535594857102059538387425594836059051038083244766166162849271267832563221961342919527555553984883511329698059429129862840738776442267017871283272982351520994808365252193463734809544497056501167483040612388671432913309359550380022041446599812748581907328081665464410311975820676902393585788903375391981758902599297086663799403798809948890279081882208058885628189978297433587712000000000000000000000000
  baseProduct := 78916177599020329459167645317129468149442405526849283721809757063045793112256594467701619623143502104036225691094015956285387482391391206708842062755540776682751308348408364967084163252632035944219024247802626364505092061831960882520133399058406284342706409053
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock023_checks : RobinPrimeProductBlockChecks robinPrimeBlock023 := by
  decide +kernel
end Robin1984
end S_13

section S_14
namespace Robin1984
def robinPrimeBlock024 : RobinPrimeProductBlock where
  start := 6144
  count := 573
  numerator := 1092776030950408985771472870210633179464922300984988854042900395526907187047479226517014645377026613396271151798088044288661524068352259059987498102116775025045159146654848357023916279557326892287072032405002616619776766786709913617683705235588577886762327808341265848518208267192442629575967424390056336215068051812678577867607256387774439883497692552022365641013051127910539719377263850645613630089167010123640782937009922783826409795519374516289536000000000000000000000000000000000000000000000
  denominator := 1081776525131692814194547280968474057647035434145822280631928929377901806721447557840901032024012002007719243062375222272744399958863158575975601764927138094501226538523365602233043628772274236100193721350792865952795359702401778422086469401034010773246088214866059710300535710518029555620504024550481267752684729361893606668985012147190789879624811141066661906866993351674184990447555986539389277295568061586418258365667326808925472371003624503443924838688409682486650470400000000000000000000000
  baseProduct := 33057189127669294167934777513141389009320772338318028695522187757700864715774914260974253005183012630727340740806025142823868347342944365161137800539184114274877904925291597077046547008679154968501971323819680859436486808771512797170405460050707417
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock024_checks : RobinPrimeProductBlockChecks robinPrimeBlock024 := by
  decide +kernel
def robinPrimeBlock025 : RobinPrimeProductBlock where
  start := 6717
  count := 451
  numerator := 1248341281999976411284227615379689291407010959938986233310987832865805533717651462625634393679377404778581310658107208171462232704519053274823779242382738271096739288093851112998670833680428657610525834284166811436368934218308265538203852842741780354631850200800588606727016599371816231805315242061862053129543753331368806556200965438582183463352312791040000000000000000000000000000000
  denominator := 1239370885161444533093928554203771293055117108964970054884800852252649545061684481898447790899350209540779700362003740380376098120536787521012015734554182388077833954676637801369507674410126515770100598518488533602495788922294923761445447613281004398707955805693436934824946020642679557639821598020858860599097048215946298197307908679070975847535550117799487148562317312000000000000000
  baseProduct := 1117292522627541404806398738431011792030342919621752571951259033822152214531651726289351601618356753843847687024791358962075812976536807658141241949368292304566122315119944322018365695967244841
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock025_checks : RobinPrimeProductBlockChecks robinPrimeBlock025 := by
  decide +kernel
def robinPrimeBlock026 : RobinPrimeProductBlock where
  start := 7168
  count := 892
  numerator := 847751741825578860405839139541362150551253823464152483618793619848912254465029588390542406120294690779289038359626905491754432213002322383231885670746468244314216108531606704207664753289691821705948096098758737997720217767859081971990209982569830797548761188657937154757162155467154114031122606214906641875485422730518179195541651553571387434059085581458923656537141140475194441597667275135811061081317503369200261548799202096365793994675194216336725670497723840381742540039843103844887615900892422096579625901714852164950746794104946258174776553755984952928919949329580899168940434801992547476734346269416947638580734639433251497441937776013421871201773874822044490399580915682718009276217153290240000000000000000000000000000000000000000000000000000000
  denominator := 837001872350999737220168862773132294683028821082166435559564451833870857188969364873935789934700485987518245399673317056059686725940671503138964070105121361277614961421372508961437443436540306812991387377983041515058130593943870711031161039481896968485402514082099982628431088385348190600788924562592947382756048306794797475005398151265096056283030137672421396546228381031509577168360065928228849401310540692237493840403200227433323301353650652539151495339939797973584240542134344229310954924492365721310989072732123430267470684085464516516275792501127664452234322546466895698966277677052800400033808264680509998492908780652814427663066561308410401528937950982782914615020896315510430111244180030971400700899454007852398952883159040000000000000000000000
  baseProduct := 29116201106312660671544979888325014103525438614764203210402086186839270865243417930593587070219000401096055441891476278794376444192649679020657627993546412362329228232296082985926885505877278093847708229410161208653518153171313356550472738683261006633842991175822716307301447253512295083099500684491321744144753973934699680597669377774479844737077008578870417999765000639588741
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock026_checks : RobinPrimeProductBlockChecks robinPrimeBlock026 := by
  decide +kernel
def robinPrimeBlock027 : RobinPrimeProductBlock where
  start := 8060
  count := 132
  numerator := 1976219762264583223942352807033202061683356963826198047343160271723786201061478356771329017717573254717112320000000000
  denominator := 1972575221830642295357246085473814575637653024522144780373164228302845496358872254038628239164432836387793797120000000
  baseProduct := 44454698415819458692547259320438830721593274368586628356801
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock027_checks : RobinPrimeProductBlockChecks robinPrimeBlock027 := by
  decide +kernel
def robinPrimeBlock028 : RobinPrimeProductBlock where
  start := 8192
  count := 1024
  numerator := 17896195782622908407374449556409821062741752407914847727166545469711937051628616874770947227625948095172448091989872042155966938662192404384347953267793433463479845224905711675146752438753502784479149473142716845607858229271774570500432129286695209878645908217384043024838372997933834506661956246860444929103683076958387388271555541724343153595050616856494875754474673067841381621122469798259010925493351867691293135040547263628132234295467640708678716479634807922154503959458222039496131458517942532401760126749963005377605041046840162368570819289288737659680522893897438799091657426189650918880366513010544153376960916458315846170211004243339617062961326573976074239926426706930372711621178964781022547594981634917293505505719069311142496512804566881388979173474836198776177311416258837226883467816325510497634253037323795038208000000000000000000000000000000000000000000000000000000000000000000000
  denominator := 17663203889959765199201205846069295355436930870365729818868105785864089144255937218017367660953082359781703358379944346273980439652062046446301211513305269821856919752228657693089362515030878077072233633757461485397177246509683595883397410921258662565591381212393948447955070717402521261891692901880852957891422059293211818462390877847898777557729595385407892618676874077096536267519204717656339426758163752871814522591181624890614249236456704225559362906978709458754582542476431190933905258051447315765855421287050857346774671508921230710765524037112114843994293814087952124658619133125945250455959976892950988156579324889532748800686238091109557725741628493428972528656120177099799910876906061153617631112440544114707154672628147189153195689299677332196095934942874214177267030280972621824978341860995431987367400698482513061559392432136306366535152755387530215424000000000000000000000000000000000
  baseProduct := 133776764706712472803847833007766665051051323230088295300741457332693848038597263349632318119482172725457424065751379878693676078466197412291562235387951624100742036248271235491507802693432041406770416216187689106225632201318358056895476418321872393384856534496664281826602634813427178148287532069903352702938530044588577181827746042778191125104567895424591698112015852548344100393612081668585855702108749431184297770016917836776581724091078350631389
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock028_checks : RobinPrimeProductBlockChecks robinPrimeBlock028 := by
  decide +kernel
def robinPrimeBlock029 : RobinPrimeProductBlock where
  start := 9216
  count := 388
  numerator := 496067618175426636031795579186010007500530481553413766900872539295195211829831680549457281230288944748705959060202163707095225896346765112402855974674829776752563710504941733422984622971553311734636710441797220336465739914600144208103818847494109768404736714268467538028295042228298819501201984730637676002260423802880000000000000000000000000
  denominator := 493803936075571053279540993760486794342920975515126408698305332082955062956351801618877356321744324027049243075543776155737229268768569033298634100127082062687552211677816621375942009767920682106570325425172934012820787778856796454271129872366377821800231212205577810609497704286029867229814625531919223158480442232054533324800000000000000000
  baseProduct := 704320849867220266415416628478691558427121620708860841187076077325882874035111205267470591315610805846554426979277100872756402819980373145543207444657221188780244473586513
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock029_checks : RobinPrimeProductBlockChecks robinPrimeBlock029 := by
  decide +kernel
def robinPrimeBlock030 : RobinPrimeProductBlock where
  start := 9604
  count := 636
  numerator := 268596130299547754188182384199374933735830479246141366655560331161882743599560797907030876756501717067741425456531287722837036767661586686885134904537284691918896206417165811492551516407863376171756147597536434098331041877063165558573562765643566242376003873502536589495509170000923929259091701374828499393968824005486306019574473031307788906344362786082429020321342295748971635071783962084085570164859622672018997698853031497070449731539662615745171327073906964309625683566317325198718795942884712382464000000000000000000000000000000000000000000000000
  denominator := 266731357635888119205374182914532176895108613422340146716888772160222529998035153867081938158594446950720374852797306047023554412500782202158143765250121426671307243202604050814930507264569994307841062773431625092686803532817893549414757184095003773930617758732658108238129437850298958588168284786668370900966673935709060410310483574345874824040740246059179616764615347004749976530637829617556214432235315252012118447976644316594577690135860224218817309743592346608814788213393013753471775154697442194248547249059744098937766674432000000000000000000000
  baseProduct := 518262789831881327829561143618636122388119383489740217578718803965020866127369981873086000952662503766137911337546535699691124125883184335784584062963430092091158126283606250514117340342877741933733481535871960609334643857354339274863835317739555245142449763618471389221583507
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock030_checks : RobinPrimeProductBlockChecks robinPrimeBlock030 := by
  decide +kernel
def robinPrimeBlock031 : RobinPrimeProductBlock where
  start := 10240
  count := 1024
  numerator := 4641532444698968147185341135475323769931730697061498958663593889209931532455389439695474357199852342704728370150727973752995857654827399749058895531464218591866589285603203974161455919943670532518772146566563713955343515224633256069146862628841824915118617233784809682995567296175404589404129249814219795753319910220537100120427296804476237903705753521595360310383141905572707284235066661549735815149703540034297119483298083207157212862838206506354276270604741339263842000003125482170748312492517293112894154444507129808026784075644022584961399678872188998047387905504329156307149769111648796186635058209824850721021605653582170110517646410214291990066238175711175105168466191016693731503760696703753420650487650329663313755050880636179215553464858548372802204586539875834610150338313977700441320817531289600000000000000000000000000000000000000000000000000000000000000000
  denominator := 4595060365836934228239994316169602641852054544926535579614702593189316145807662228012285236199279870870251003435841427449124061699583968552950536673193016541871078063688381591801057460644569084523758633870513017598550225209662508715539044684378127872602530114329922498364741889124951499072595511836091358413852788106301928803422078259122755022360453807113264041531752693222449900514566874722233583824793711292722576255047697487870843149293160443778769740770894027610060693572978218941542625122358249575917217584827431304986642782553506569949794810763175564146793288746900569096719579694971264800739462109822839372356394366948166866223753438939881208748265388391820458771967022272108922926783669621276477804277934414349017226170821412045334350674428146826511392595224503968548762155411065764520161765297897213420756197996397229812920688312320000000000000000000000000000000
  baseProduct := 2154422614153130408275937188950711963614068837184717639488448956672984414979072692891612275432890472085344665127231958030003776808710968326019119948927218168528868150635253410786593499873752968313231433856813906315329478076951943465314300833704134574842291061927473282084878666810783112759483010070369672311127330817879989639841608073235727721574821003633890166744689471396020234183583904953373610232360201048194127411294474672523373857
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock031_checks : RobinPrimeProductBlockChecks robinPrimeBlock031 := by
  decide +kernel
end Robin1984
end S_14

section S_15
namespace Robin1984
def robinPrimeBlock032 : RobinPrimeProductBlock where
  start := 11264
  count := 93
  numerator := 1176966589552529672051931238474771659104474443040725674238360699498030694400000000
  denominator := 1175926631126216351437344188113175947475386803758752643285328878003262196285440000
  baseProduct := 34306948006669658844686068558717837513879
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock032_checks : RobinPrimeProductBlockChecks robinPrimeBlock032 := by
  decide +kernel
def robinPrimeBlock033 : RobinPrimeProductBlock where
  start := 11357
  count := 931
  numerator := 16689613178798687552490826263331594734264947488315699453786550226745875336692268820787016141093527605528172797159890727725867647799580002578570700913777803571742893487893840402032758763656713505173927260561797516305418503087597381181306116803422209416995459564027997625021863932666001915670967159389800499397517294134942548444718469094475037795422914373012594358517376329224184422503315794205989385930212582439179079623393819761576376237473289981249469374894854659911981542562849872431599104509006165542849215101358722349287746702197246825725548536581631082275823264818356163429962039245013878319696738150643822038905208151439138784876749689683971091078992503985090154524715873914772595203010046067265891099446305575042090570525494476800000000000000000000000000000000000000000000000000000000
  denominator := 16553399723991056239833826451346548878329804027334802347367889148633803938163824778433285972744862499679969880821944090824798793268781810979327634922579070541383299509266664350347102154388831374374714232187546552725167846440309772306350626152958877901325255008808701919128122975489513391966288349205414061246272984811972194670916948655353439204094247846801978608730597375559589576684855086256150747502470501069761050517495390811226259987296077776499818416847910070665077902479226357388107313754984847323191768871510661237407813048743967152347864016672570841412699808376962308874369199799707148676682605504623803001363515547292644166865347934087348525773401758093548232228622485122029830383060511349963078588030157629546553835505412763982128422404670909383809433600000000000000000000000000000
  baseProduct := 129188330513588775144083670287609802732997906126926764225770374755311481893408715341050117549440565740503458053510895843695290817470768503846596792559391255393817585472752596064184468267992092541630170044346798580223352140146573870493894464914719405001598605334794464568710589742333118249513741464680853287979409094966841409381156276625661593461567805891004956078073504866961549374871497699066429
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock033_checks : RobinPrimeProductBlockChecks robinPrimeBlock033 := by
  decide +kernel
def robinPrimeBlock034 : RobinPrimeProductBlock where
  start := 12288
  count := 1024
  numerator := 519146442492740850904929393248699535752434548246029139089650052331959998626636354784011969118919361544149655358090650954684221502773395959727895387872272558721270485077319028236007714855851425884834901331623486022443576350325128632462217403766385339232385421015951198947748286566892918740021935132680073761434227842085063676885437191327065696016849460373888528621273316149072334359200879811157311789006609363859060196197781071747553934282372870609911988219391887896224966861707341268508636568612228420704879522621074761187487385396532561640483526435563329623710679316478418077977806073887152857392007697902459626266969748139500994436519377149017700150477433356095315265362079611582633453588643023641447420426070109956994064398623114494446815799148354587473198206673369660648156100663062380043986918081962834348029167090434528131064078437816729600000000000000000000000000000000000000000000000000000000000000000000
  denominator := 514659012379611375409409220662406828986211641792876817509768091715244317727062379379777402767894199045792928068902951887518246200077048159200332244724208612502307935169175925947239585815325847192293766015883393744180630927309854652986820060979665939908006914296303341060670455074598238840430184394162177102268860578462547334554239628830525147042390846890905103579439743891970712694499484123518930550541073897117597268508646513802918805329377594471247783246255381606351176001414046459408428534193444297591332376911460096658929150783682015261521610014171883250132514930758936411160362359262574134324486079669296544543064423622672295359945211748046460023963655743765451105284264769972442257682703536308620597132088543150826792739937467707699747618863564068325336545838712960724142005589436929407627985112986890906338479606169261872616415762614593729825007107577709366665610694911590400000000000000000000000000000000
  baseProduct := 720518421134150349731547013629361964533022935700351100834857529254780422761691132161283591714736836034166231808354266782441571390203427102872334040371382987568755658730517535827367112147423942574984409263734364588037722039057218865512957163326827699510544602291107601885272911978326799197816070150557090812274761865624091745443990442148328605202948303122500807258682439130405084770235855428635344792010974097558639164203189990289025832934905084146184819001
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock034_checks : RobinPrimeProductBlockChecks robinPrimeBlock034 := by
  decide +kernel
def robinPrimeBlock035 : RobinPrimeProductBlock where
  start := 13312
  count := 24
  numerator := 5594253071091862787850240
  denominator := 5592993639560123862773760
  baseProduct := 2365217361181
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock035_checks : RobinPrimeProductBlockChecks robinPrimeBlock035 := by
  decide +kernel
def robinPrimeBlock036 : RobinPrimeProductBlock where
  start := 13336
  count := 1000
  numerator := 33506564391258472185727358608315293949514693361678073564815691237621347728837534041244162447958757184396445517720697791629989892996073951251416397248360175723503761544833065565606483853604795300725745388483294082928814267329979381467332630465133266943483302336712019991904239844142645862973933505196680216938697253529714641932777521867777847393782802026331281719524758756603851380238378838445612890105865008882209239659312804603436448304406978117277136834847718021657518356687644327353451572265514730876695568576511284624482151997437884618559081352037021111454802467162660619977069649719311247269359599698440794108818286690634567230216631079143611931349156025676622576107499015734221871676872222800900976881013992469015959642873749573764717425459200000000000000000000000000000000000000000000000000000000000000000
  denominator := 33269724848341044146233003056189890415724447287434311270503093127621089745184289041401190900150632277135565182207725609281478107260869013564072721579518574497363943910957704015015300083808092148249033670159845315273839684988976703663474092434585440541122805358142180771947253984398912670226412836673770772139252183935794254336135313650419566851009750179135601204284065919953563891308891963060448209977576826707394303261528606952227036891442519212634376256330819610464174928439885599098718940636770585706598089557024082337194835094888206373298935261562661019562326575869791902686917160734263936282087967014878005336537156419201888900194246901544060241222422358129409670471373245374679536608578376765770675740776102486952469814800358495865497708662123546126577421703452756776321024000000000000000000000000000000000
  baseProduct := 5788486987419837981189787677278028352656773731333517837328540441771259043957515232381359053266310550308551788274352995289662875196554416263257475655636477774717170388694158720674332357544400258203341881183884360545359080716023384694756725110813129926202765220017335188770022948327616612294686647460658891820699835839690205194146620239625426764253294751819695462760427588231338500777718468887771042139760383
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock036_checks : RobinPrimeProductBlockChecks robinPrimeBlock036 := by
  decide +kernel
def robinPrimeBlock037 : RobinPrimeProductBlock where
  start := 14336
  count := 1024
  numerator := 6403890348850412809102989730362767554044177778640855582367559874273246480662815009604416822700109099886178832117980087079130304872966491291799591822646793651830974515839040894234727994715689297857134255183740808922585040223066415141984745340646657001478798766920275316978931211132591273116844942272005600996603871130412463937505908657112078582288586523297292249917879361420329009727511921526413731899671116419677232475211949162637751436532065464309636674215729318912412206344404461274973002312976233516196001127928901312482896498585302384837094170150953562964959650553914076368917005922125512428931690511355625511421912772678640375002962551528785409732282933717219707712072905710480332362769188343755542991928211685692590774560725360157394328323126330165645528020307409566991026868805337369015338617498004912480368427656357713296093371058588969044795058119961346419581779968000000000000000000000000000000000000000000000000000000000000000000000
  denominator := 6355335368697007312635356313585150623203489513286164047350762527330719725734731873454381301573497837250935441098624850585068978047013719990306882458542837275899053355743204417624731110387960334999722424466398230074918274329341648250785224969693905949979786051643752262001138631292845383387948130129228487444037945395522591208566731078455334835457255244246982619661399401533501824646781732386629640583557373516314373229864022889391788299026815977282209045844568041284399927490357508349076974867085637126434767178117784767857693265924896434336275393596658629388469157887811504671986660628182398072226955419458953364504289038933810727680366995162768401492939601828607961383176413985780069759581662341769619489728713818002264687332783730730063995178323579708454501439457226952481868098784165168458414575635723475810982248154270473679056300849872815146941956907109362450105900881588855232229360800762906450932740915200000000000000000000000000000000
  baseProduct := 2530591557962046376570678500719810380421344054997785814808328479106224220696773355348659097404621668642438529058466080343465195038888508723305454317340646793764625827664004913487915267568692036134471951176219316196518340293028166068214118073204452932900461900564380918724028388447054005106329075899167067817616875848438903966660720840901580678508432024463082953263221806354605674738880302384462883297227581075363297258613490422661371165537507504250966284932060976232682681
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock037_checks : RobinPrimeProductBlockChecks robinPrimeBlock037 := by
  decide +kernel
def robinPrimeBlock038 : RobinPrimeProductBlock where
  start := 15360
  count := 228
  numerator := 1244155733326147308896198491977058102594715303318319009409025587213956702159854849239045236454877698621946627058976452025799296069603305347355129192259555675240990803389766831047939457024000000000000000
  denominator := 1242227041019006230992892532455439029087014524617407745788247913548024498898068715894744977737633312189656031025615283364615028926838847591749535434712706113932605321819703027577254620168192000000000000
  baseProduct := 35272593583513614422778392685923050720091940249239534005954866503216485949615173221925986432305824121
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock038_checks : RobinPrimeProductBlockChecks robinPrimeBlock038 := by
  decide +kernel
def robinPrimeBlock039 : RobinPrimeProductBlock where
  start := 15588
  count := 796
  numerator := 219437819518883682355316688988173357172472646048530091672518932766415031208982021461737024976708808224548510468851865291376946064429118359573691426961995022230738828455606763926147962280288826386290782145375469902625542356949630420587443193248711902477389514312613867731776502934797021699214557036279381808627637679710142147852177703648529594621752751943106188461995977679575278080203399602137375432564321871442014189347698920666092635588474711316109394464135549696057320683089047020362837311804874229569955885007533923977777734989687504769008729942448162966153090373234872861917254590437544119702155644259210601411770420132331262931107840000000000000000000000000000000000000000000000000000
  denominator := 218313883004067885023163924642363216606823871167530650835358971968269145717994422469163524698779918435759558341849335979149435425018669399958995335437527468026876135230059921349363254663044457738221973121746449996103292589853352378988172819609604672668688743654075835067465717832559113613401830274624691041567086372147716569463142562964429344560311437281023742208554057240559145158219414009370177478190773454032910525344252821663257895149641559586673430285696430074871101182636142880873924949877512312696420737378871944975833317503848306246435375725117179140558600077109310144671439668659676691985618211767420964812460136312773318908393725974938368277815466267770880000000000000000000000000
  baseProduct := 468441981575854150952624886718853059563292697236755545636631906082841381477344902562741498774729182319682556645368906847207583373018060900306418824934336627494978321873872630725159736693925665328883625681320457955148518757806078501732307139427180202127249736881731214665298658358868260947549662300119783003763900244772748768384487903262257154199
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock039_checks : RobinPrimeProductBlockChecks robinPrimeBlock039 := by
  decide +kernel
end Robin1984
end S_15

section S_16
namespace Robin1984
def robinPrimeBlock040 : RobinPrimeProductBlock where
  start := 16384
  count := 1024
  numerator := 33535780721402965487753958708832192431411650203429720134241457269747902585753922631041452942590420549163255764112024896301186355877502430009998013928294079899012072481654145853873839905230281331419500769930615451736267053223205683220453412399765210150432676822610089933218702465166493210871704089151891492759610308921253981935715776085628321693555779932379734324392224073937773309107061272826078304363215866102929233178297283580499917429332953793937790637577306292603264335853661004532626006982214101968870657957070241484791366112301927528564217533508971737980063784410680974091584926529678574506507615742541162647087496266139412357827799737592155689283639085161078147411611029225003420949828888731488711746982700357608389349169105829831404645969901654238340816698414725206400860690139424560272802211010969600000000000000000000000000000000000000000000000000000000
  denominator := 33334042905055977628544088631386173205369345997011467580296853223029848554615708963656022397948535370784586999022826919470079681736732139202234590117487249949892631148163445492258818913639423859277846046484598591058430784856391061738872933089582720337074649784071576899061365006421051686175525866538749176671235646047968703266170664439005268948099697352952947638845180594539171945003699489731765792846812296933185255951878869325430736476257721885513632756795411675078790239595467160068053107688545931412907853758845024920763259376311646373824691478285848809896017805955087191908064973532328340202342910836060331471152835894305049229110562658433734776072860999063810756191215377086927499530050938828180114768297685580637156943228255404618593946958611067223043526729881847506559194328403012356101129039186583182458920761451869319987200000000000000000000000000000000
  baseProduct := 183127804266800342595190161927963152390318070126742649014653449227952262266246906981857944441955597963648914884291461935724559550417773586061095496871845796950622261910231007721955465142010522383687383004410929525854490080474662415960943096521280534129674224981071194417123866521807902981907541142719574688373766332097118486897628721244252840220083532844155419206069326297089130737842988675065284514805211923272248628492177838810923
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock040_checks : RobinPrimeProductBlockChecks robinPrimeBlock040 := by
  decide +kernel
def robinPrimeBlock041 : RobinPrimeProductBlock where
  start := 17408
  count := 703
  numerator := 802465685864465031723534490972158103071770715892484136541888629284680333886189941095859666200544859932108541684672353677846825119740939908387527914091362355249688426085790610864278464156335976326982169184940319597029408733059538649523922723410665942891524585126606915376413298868631038976528235535743610095743045563488998271992508830762343782569964601143592211287096946946987241406946603979496560449433212905011551716832693142551982886139356675036997125352370684418764593448928453505653511161107982515197880270322228826775801079405047688518648318305671050896080896000000000000000000000000000000000000000000000000
  denominator := 799218109344195995408661981043159039221855926375143409383897188978964250338353571973508070863732856686202572881140534608829648800005571062682833950767023204327267126499523929725211293821345951751277601096572635434728981636840923071428841819521224887462012358914182775528681991538386137167343745512165357246295380283334944467330862756831155529270224579656402842532382370896398572091060920987421492864086300598572453121055413044415921510304722346800353670669179627582884916921537216857774471393129327225310333016222748882188760543510657433755086124823610384847583137009343098488736843423505448960000000000000000000
  baseProduct := 895804593190798558239313624194360395774439470526690375627383606784350708338473369536558835735715739502995209062955094428297055443540699803265560906647669202610020446009659527045884286047135965199643875000569429292570801592329511653135801214775641613927839365118755225566433534898625340554377312857095339733
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock041_checks : RobinPrimeProductBlockChecks robinPrimeBlock041 := by
  decide +kernel
def robinPrimeBlock042 : RobinPrimeProductBlock where
  start := 18111
  count := 321
  numerator := 6748088308035533387799610975450852641263764636284080592755833866741272820607676031533132218490156978829298513455030153597891911509484235294281590268469433366386487570911268969701090671486965329634618859763058999521290060745137725765328127288912874594292229150018114846097669305139200000000000000000000000000
  denominator := 6734798079156541195283317159228509271260096243604334470177568972879043879124649289354848923912306997523352585273445591736334316342970346668265810810700413254903925330288009951394817931092653992859059826015070628251275509025401036881821775644255729518141508439459879538756087636079231901892608000000000000000
  baseProduct := 2597708420244200988669054161599194532818784839332894362559452209033682439248143675455206775960526205032261244235246552006808622009889453308164725569801109
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock042_checks : RobinPrimeProductBlockChecks robinPrimeBlock042 := by
  decide +kernel
def robinPrimeBlock043 : RobinPrimeProductBlock where
  start := 18432
  count := 1024
  numerator := 612939175860726816321672680798660734534839045962886949623381953910459098386496186560449697757401274911287517113877595859887704642726098739275938649539076369077200371853461530149002409867121523547151668811895529688184418967875492324366910229950641177239677957043415648811395127390612474334382583425322381447448903153097620227398913286250977960131384720459209485452636154754422386389660185073094041965262756642098156150653468054279988455349067413536395085681569286023091597776296754992895039107748799784419112748713837215893627450108161536669551002466541223103184619303769066899293254165430468193277962946754409953122709134374835616045599404370543018297520083894083193591846525737993260784199155078451736880815046290490864114456983843490038213434461388800000000000000000000000000000000000000000000000000000000000000
  denominator := 609875282937043359229315575292416665420505278411476244594665493574806435108831810117908626178448730893970704614197392000052892979885108671681456651960483943093812038874017683807646199501498404972017914646831198963895623370143392816555880666834892115107973390428177164504537878855363190417789933374842121943340608533595391174189889387327057803007334421103982247665576323240233857690330514347081927586580428080056181315664345715513317350615816165833480232234570617219167739212129854472700312398428601624986614676384178152732097773812149288582175476361022036294685636983821089279351135659852172479642474498699208910797798840916635899200236126658540825413628678584258099469327911000865570660336309107391211868699187618829175672112698341612166334294172749044977390943818622571359680593920000000000000000000000000000000
  baseProduct := 24757611717190911560757264612124039368228442578297625767803391023194570964660559818460025674918280253598962703232968141896827907000444543990056662331546168404903162674242529921346851836780547589743821778602464334139442799147898611379639450607280633808100812973454874485456797350849920760810994991077146450729100249315750976538956438775792995527922146558454633847522755127451611837703826323291249574157854339
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock043_checks : RobinPrimeProductBlockChecks robinPrimeBlock043 := by
  decide +kernel
def robinPrimeBlock044 : RobinPrimeProductBlock where
  start := 19456
  count := 1024
  numerator := 178053481104021744658368173822145597437956947674990813946808897345797492283065696901298968356830416947738491312584932144004462184357967940404253062743126802874690687612857270865305325119780261793883112431868679802815587679486578509440398867653473119479433067678132931130424987268800682258355639742640264477085243827983404401533020620228074592546664841882457459946701798527293014935242455334986825174644571505776857075272148075148964474952651590712484138831604196506861703122975187496282318978960659376306861717038736713010436029691958918958644749891708376368506378136068409004749667889996455609563742748497467139666314640672696356758304115018885699488525998283196947487112547337864564815527610993129717297550270317621590011944561784515427382896143373601363233334962921201582353402654783853747341848527285043018995434413020707338367751294175768593676894208000000000000000000000000000000000000000000000000000000000000000000
  denominator := 177101622825231101474330910019365664296354675202624484710695923219234171157329095850903270210611133673810360943437690844843521278542933073559480475870889357329590201676468417860093430585561061524854319520475177582977426063594096352816663106694587905972261548731346867367583243424604641347318500302551606655749637427249571725435370165931501039510310418600788688793324932230024557825687244543624119215413018215083229820345287826642838592509534843758981500639760616756223882144590388441954300140588463025333964284420735478731253297335024784863880910636640641251805613641003331408374907849585367467981187027583155748549848207017706150372595346820180447740210935897960420179233686984504969547385745461896658596012508552250833250142428190730057832838790502644447522559404008985783649453859258337160022228338067802168669805471816826299523033841670455031848490192641850331880737609098080341196800000000000000000000000000000000000
  baseProduct := 13343669994764030783232318609876409670459173072569767655543718739036115739303289331755252848063019924269269751137097846253614759432056298722471882502514143461905915057172831602484239576599948286569398151946775403305219316582963201656264785824950331223268109474039536332688022366859086471758748275518024539606059513023280083789732895488928779874711005144068001843455194306300480268191512669227148607916040607084568771621638317323895888743386283914169557341021333
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock044_checks : RobinPrimeProductBlockChecks robinPrimeBlock044 := by
  decide +kernel
def robinPrimeBlock045 : RobinPrimeProductBlock where
  start := 20480
  count := 455
  numerator := 367156767976753408787774249625247151681274778601676206987298953263091874902069647330426216947878801392796080313453226810834189133333630321319374763509323005612527655793108412003513795220277564511918862146333655646708453924204541694211122327808782412343767046680439556286716686862202102975602148823262636852135358248448478170086029393920000000000000000000000000000
  denominator := 366413045968334941557738782727588042439218259915650835518342848281879183573179234747107683258858218220135210403613785961948925933259020054544748637246814094970744404000060328479498663656527163391735523323551714647950329521591748040578972188649548661372815901083338307373632364404821068567709444763548529100871109587389140943509518849301419280574642651136000000000
  baseProduct := 19161336172663658813332395201448027059537807069394652910881088570203672958465346609555125253379247655721643037923303586646604876396786439441195485716748008894996495367038557402545193
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock045_checks : RobinPrimeProductBlockChecks robinPrimeBlock045 := by
  decide +kernel
def robinPrimeBlock046 : RobinPrimeProductBlock where
  start := 20935
  count := 569
  numerator := 3544717163263307038855139782729868698878136154771050561638912514459601588184887930843081015790598094077126531146804864641238236084094756010961084362713960203050276322159557547885190559287853891812890876880433027122317937670842677411660842256071617663503618537977837118047357465874626331214479564954222796593158240913176520037070909523359732815876811052619503644657086817560920345796818757888451728232304033109139843028726769122556185664319965742759888632402924493513175334912000000000000000000000000000000000000
  denominator := 3534873825008745742715273975639135279072849857900935891680224103493265695090414675566111824893527398579339541365246072724151652477826311321920870309492617490101712004286489351684088442248186452425051887473705086247347310592855037231993214636246483181564279916962470577758726353429683275910287350358814215672109436132293629147721806388818090341917080928929140069780087159872670325934371882199315886407054219960867722938574431417022699255614770865359796425013922919479606645492224347064479252480000000000000000000
  baseProduct := 1882742050280224566562192045732504338858281284060267209141976051154509089699970265506271673288841860725502109203655660829606389723659010152409556287001094945615917461435911651422010187009156717173882486153327910691321246157359819352127415797638247080763499
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock046_checks : RobinPrimeProductBlockChecks robinPrimeBlock046 := by
  decide +kernel
def robinPrimeBlock047 : RobinPrimeProductBlock where
  start := 21504
  count := 1024
  numerator := 1552408239035720288742353582677180896859334489830592737014667431072967041224486183705707727396122325000008001515486091002667208661448079602171263482364675266374147123100588361730584610949380292607381261407918755683915276245754493688336350909710144449338499732830701306211968104222162636737596646006280202269415236053481870359893617951334038396077447739940395708270571627675829349362592921900646908877802078379562158114104244437530107969795915093999767744891068401859866256911777621654451129642444566527055015955523693574572909032680142335923109254606544468684519138951230540892100074837585059290786881110129449843358641382483277505202225179429815959860753035812557890328056621688910791625362745123098839125562175892348502419808214629723787633592109167180976666012070462483120085050352620665829324519135623077224717038394097515025674367139840000000000000000000000000000000000000000000000000000000000000000
  denominator := 1545083768055623264276400675439748808052134536143973377863450604575559508657788909805487304502976494801583516886365828478105016488098561610185343809466732391071925014399543942310504414977851020417352651126990903797752847322359889063427757653175698716582659797629263811201071762091555636413267637923269445043742238541845397523373884522147440072351187161803097506185525464694424094052532631690446313726522583968223401836406053493599246271975676003638084753053759802093420549082968337360912651201996741949327356010496867018180395502769341922150045654155373522922875635905191220114235819252206787667722140108316137595001138079510807235868469821128266706656444068269211990397108609517416239364654250760118413462287850501055766375967900925818253062844561981794465533759176931485536271586983572239280413675659928490875731061141900990713152872320684042528602971828455938719744000000000000000000000000000000000000
  baseProduct := 39400616403435237027461190544771811972420637747990317019064467553800146254545507203787287351566498614861467913829004446843867736661786441418905180693629774318701354423034559146298900018397959294841416119998823706477531683500692042217423891586533975226979633649834050488453310458479174033165666485093353224600212733558144087566520346767403192393187010352298379956768666838448681179763342725480341555412209227400456615228004285091542922069384628797783603
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock047_checks : RobinPrimeProductBlockChecks robinPrimeBlock047 := by
  decide +kernel
end Robin1984
end S_16

section S_17
namespace Robin1984
def robinPrimeBlock048 : RobinPrimeProductBlock where
  start := 22528
  count := 1024
  numerator := 128945219627890483652853387442896037686173458285779079148150258547499394139184249854640661479074812682228804294817491891605932684323631909366728904186455494751730701019286338908017835032694157229546607498093819979901450524078578505386443210078096799666101386347252114597818580826256837573266659999741107703711816514149929263232444366090900075206566810555371471395366725006037642820685254667783260062647955987496264699177120157308029166654771801676630269405090899735419426486323958037948420075247124654973701874533627370333217722907372606560242612614063371449611737455649475181032666536924066119989363227266312343192357343034292965241046470199193201094257767372629359392042757796523742083901675827074811655867199339887787346568715186836502918495270780608084348226975249869849268794883709357276077881030715091913277440000000000000000000000000000000000000000000000000000000000000000000
  denominator := 128380457161166647232985611181509158155455124669988839381764700177881312732319892258014323181456811643718130246852705588401044473663117487361004055797182474550891398771685318523154238984064929335324620992362022977695350620560533116348655719772225875670668645573227143341471792295848659858419520659368166004955316996458619802311863905600943150699616382947260405831643406891685719181642580228325889282053260683895113948601487550083405803478226380105498631835703179163312978523594788128766628932534678140536437267898061593771378600180548055126316417095981941725943055036443530022727078912205552118297673335842005371572181642386481431992016916707899565967751089189291887742942275317485950935993112809682304418137451712623646514593243915201553521040939698579424604527141261530749129144928430323434506502044383163212152617933602643392210719063259742208000000000000000000000000000000000000
  baseProduct := 359089465497728957557547311337993138139030123849285876104216421708554252467641515610989175939102162931876651875567822639193559613635198464852358736208820689913437966909571578487849685108524972399558752661280168319385945277398394961843903244900933478698598069864821490663214605653994044952053162602746585033546304226794382607404551212842856356308945725204975961834440951381060078038864992853339723436189919523598610874582730558926351467486151
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock048_checks : RobinPrimeProductBlockChecks robinPrimeBlock048 := by
  decide +kernel
def robinPrimeBlock049 : RobinPrimeProductBlock where
  start := 23552
  count := 537
  numerator := 940602290576429152695765621630910821720543296881931540832005764256464003165088555925785832461780184191569712463547885053468353695045088048706961830031163551670238717148090113344099742920464881739648900949356525293504397935579005949920926062673241035355407372522653962500440979831730196796634148986552281812663899190210655314957070785762124402322343482643985119084648797624041390849284494034346775094373247672001496558193599418111114511365435230298559926740256342989814590836156544965032375264634470400000000000000000000000000000000000
  denominator := 938195993395909162526337625162254634891564460148926084115467050790577753593325785798695033218817416863399641532380544923723517399793424820664590980799436937032787037733391053256593031433564180752635142761695221807809612331293078150282267569016051294954260835594283733448932646868299683893239257716854700605557886971692838436364140805488099485022893437870993369872032748360901864520299354484636899332246945513050635046180497314473149884201495020568450629911729640982420388629449142688447831048445641439403236137359114240000000000000000
  baseProduct := 969846581558468881416710235721954251334089426422989131528754752826344133692757279345067027737287850605032824979759694741431677746450218407677727084666660144053066694613739140852636349143726311520116020045226121297707186181827958571268455092739535974756534456452094259
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock049_checks : RobinPrimeProductBlockChecks robinPrimeBlock049 := by
  decide +kernel
def robinPrimeBlock050 : RobinPrimeProductBlock where
  start := 24089
  count := 487
  numerator := 31979327737308845369005601208482946221112114757862162876555947939325914685028343622479037110235618465300278119175369038537566908416208954890749210890115731650113890173076092414398104947550620987909521949970526413696204480842526240386657248561559975313916044248277855510453623019567881540825437191032043557891941049177117004008564688251337583737038051864807732680198486753280000000000000000000000000000000
  denominator := 31918892043933099427869623681133641277418700655370267024731596160619591889550227573336891381129232266466693650083854695792072106652071324179507414574368655541330084621735007870820161913438054374131356078267347328243074634544541046951062527974587304904700467240348809155710352991039940462007419611372778471804016512959074753897489593790149989279441924214288216065471002254299009180940369920000000000000000
  baseProduct := 5655026987125018071490182417116629820487034299848639916838692256570586680186126682578881386081609139878693727999094798742289196887230611310322597641623680243026099657111071581014804978263730795519566243
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock050_checks : RobinPrimeProductBlockChecks robinPrimeBlock050 := by
  decide +kernel
def robinPrimeBlock051 : RobinPrimeProductBlock where
  start := 24576
  count := 1024
  numerator := 221585289649740008211140639422110100792946439352105327694752151512103444920278882144462166112823119906373251802946815466566807442315844724009366088703102812003779381227560449542091397163418702584721469255566073254507610425494983037719565335670698465158340201712034544073762960287529395570517769170035506076887466878654847969178111582210975592467277753404813040300278598554042052195955288668692940942074758009912314119747980978685627350044522984934065932820035138558407292706768903607373521825878588462251608542602425967980250815756843633086058375262294648362719812056762443081467506026236994105975103810371188980622310264411793865528401533386094022952682507621071136678591484031855013341893575877432888907456127914263262623685395846103988615326686923871429171528398274560000000000000000000000000000000000000000000000000
  denominator := 220765822692610116453783982809123537592160867110596575385444878464526689706011875280204741410366731644744198599726726673577778085277454346433791927372452991145208249480972923345324455751411537386972354362726236259749738156686763844651136054315857398477490690580132259406008970886466437874537437568720031092778887458104536065570642798156335264198408214308767501486265587457978313683580899118036355747562594557286618925620197859322716099542399025493769214672344855718595074384652303239683234170488439028396710119908758009845333813486950819869662612067523404474696699070153378802830547454965530901865298616246741559686068224101462543291942784583260233539243382461147377511510449104675394921563287736381147544031895369299552541291226293103616813317815081537032226257735450351945283844979952636552806400000000000000000000000
  baseProduct := 14885742250984442885964098239573434276130185869180553395095419212711748674022824401181721284279268678717596793423777237771430726975633654733886426356844688861910813996231660272116967883246291211880189097565947333020159280124924079320577778100651085797714724306229323438327737549483258847754694308136998266447949289693635203445186451494162537847606676177737765183174768653034897550623197246781725503023586693421
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock051_checks : RobinPrimeProductBlockChecks robinPrimeBlock051 := by
  decide +kernel
def robinPrimeBlock052 : RobinPrimeProductBlock where
  start := 25600
  count := 1024
  numerator := 18880709255574172403567838092310597165871833648507914414266104076929189648506752438920664680087857115734148577130610389540443739571230630987610317803253620928567790445738018440109949875585050880823901367780554136500562903998822276219667433243519356335258460173178457752089993187273300712499766744665889212808371459046724308551737521132990301137590126260039224058783216487103796329694826231169874199468792350228499742203114639012071878760598528447534544394204835116764324134846699162184438433131450826881320374795308243768076588608970603018196982176159484994677904569634515735231686307905286970379815342543780424720450945954840368840239914887247050515612560278434041063897133328294902797986694532349007110462034130825331056624425812656343583480922906116978537384269928416218157233247020150882572931732416899557003100160000000000000000000000000000000000000000000000000000000000000000000
  denominator := 18808461498036733412084153470619434863424137912209164027308813913741158314181700861416640107182230317073444646709838909118253167113813621260513833137878860331571140313811255818364758726698774958307092590417625872038371822180914254131643381773111789525943424464518582845353777775263366375115589690081334603639905263561788992712565639304851058383340028148026203999465180324437635702922311533157372440699047419317579317286815075060195684982414664314238846403466047932244594588309653657778683191505063614024664867420735918881665377934173361227613399794848819671150666805964263678040864104013310993633729603852517768024665281821622167776348730379023153460125571679005922436866683659857083865964728050509777953716741537042619448063493530744824145684427656484171199748593252143043012835654723979506706880256169178951358746140438748539772276451233512110990295040000000000000000000000000000000
  baseProduct := 4345194130441895055402994461918200764002165148149044776447399407756731308065195024289699837953297277709052298151917647513528075348560270486786079599297583914976752281724271711948890237719834240880038473964144200959622800748284126037562950419250980831662110884605557304334185975418696102117087258243378685827588706143262159820120712956947139101573626582100744746076737414547647979342538775228233084047040056165259709023770044717819198426253397
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock052_checks : RobinPrimeProductBlockChecks robinPrimeBlock052 := by
  decide +kernel
def robinPrimeBlock053 : RobinPrimeProductBlock where
  start := 26624
  count := 947
  numerator := 342782850344353651648228519991851855418445336170498851907627700962730990922488619424603902994410177022280071593612528801431047003333563957176169703446293161325440203251872758251677286170864945978882609700182484163434352563897340810297018878164736668075080797736237214117675011556920685975153587881047615340133596579394194943228448143617587563120937170965771955684515600153306395291415099242071603001052489011190290937653752060749852255344430828345384977781492077033759553286483544997761846873114698126899217786243524977213074232622205539599008227488344456854140764091593520044357304135145805715352265640699205089132223579732478702225318298238131529617026389552484089769222703028839907938092708273960660419765904397244439454436672817323287466593955008670911692800000000000000000000000000000000000000000000000000000000
  denominator := 341619184821233048115695814193503580670158425681614186783927812108202220699040621763034949450624549911520549946918838524189733864212349104001654849691315238363147721023302972251431352858848412479662623018616135510969596236623185452280525159757944966614516717825432245769331846508240909475691712975274526952027374043094514722382110757432801608679142740578033252734639129418532116082429101627071705171694658983310253596829073872406261424208877507810303955701116926107001752726101957313904501433277447895971463092173594004621774535104944639217390955954465914108749146843006152940101393399736633101505484937972690256509995524239363608327102957463960578094452218472518014884368301469631221269329438297503741484780884912821191041430441888618301070032449630487722786879410503187674131930808320000000000000000000000000000000
  baseProduct := 585476637822113959309965964240177562130936313372680288841046312765446309805910918053883066072811815159911530326798833728457657511123089003897267776050591728654510708625215708942620663703503624482583288598911117612357974613075952982352785845173234361815779084202391386009022583735849503293919903896276036687049227634477380837464853301469576012132330917107217933486282443680893569803939744597815364748450059551
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock053_checks : RobinPrimeProductBlockChecks robinPrimeBlock053 := by
  decide +kernel
def robinPrimeBlock054 : RobinPrimeProductBlock where
  start := 27571
  count := 77
  numerator := 196385543306280533904319556616664611061250962489344000
  denominator := 196342874212565954444951988460578172194995071055616000
  baseProduct := 443154087030467512229955457
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock054_checks : RobinPrimeProductBlockChecks robinPrimeBlock054 := by
  decide +kernel
def robinPrimeBlock055 : RobinPrimeProductBlock where
  start := 27648
  count := 1024
  numerator := 14272298672809949587814924659871170130321369399548406871819280185675232492419974181629754372595240583867028177304079068554928347442976797788655426001816828916267059038328184532745962846000321776081535657781605347507925847429163674144607265913577721806692878762124602927753823228344508755491578668770437451334072756372137179839500669681764498816331297307794042793187263351474537657230006527122498357443497330602721223526389751726010076990306622826853625911716400145261263207788264464671889336714144856869886858897720767959496868023171582138107858038284912726641217241657270130045145535570759272578590905213467933532813977940763220681072693624607947888461865964313585695208901210055399359856961531042539888289792058518653684457394485676432241322060673161505184570510310815122668303579860744998994233572028272437215809307743856088142384899947107702122424048260524239968197728179629204449525760000000000000000000000000000000000000000000000000000000000000000000000000
  denominator := 14217683179358767555835223731300876694510872731726252083874384517046081041064226551934507233002525799831953891045148429288658659084723450521070253938084445483297598602636663022528232284474402455699578095207062621063948308906860030466546516060903295332446827053625360075873001715264057035023356902281614345132377007693809942640606204886913581066542437415075580545596092635653542847466347901918860627802108159989532784046758305473288413152347324256068708325614972790430235620091537634348273964521844522880433373787211708556624083942279508938901370420810369601465348818217830421722896766126517969839912687166119634488240134496253524109348682369916130421608323469249022835703710992364097420395260757501723384162338207235716606593394161690274929893798323815883088652894964584330711397065341696599508022454236255550359020974358998802484024086126136655855914649631889649355001675116934937971701665797214286199707639977758670152794112000000000000000000000000000000000000
  baseProduct := 3777869851609979403068586876120660810289346629979733791409796444657096038967568201702826611637756155657068378551938788384531033551281688679597817969956815103125064894720455326710162872963974742877998781081093638595801921717059809867545815455794074936226218302096570688764283333692177136456662942134582106130567410400176810571426395754827797507560513913852846535267663257253830498065408014221803210626422300470652786242051802038902543246088577148539316285725710002550929654999486383
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock055_checks : RobinPrimeProductBlockChecks robinPrimeBlock055 := by
  decide +kernel
end Robin1984
end S_17

section S_18
namespace Robin1984
def robinPrimeBlock056 : RobinPrimeProductBlock where
  start := 28672
  count := 1024
  numerator := 172207081566958030489822852306405826152531058333900332524455186829158007307025260427821644454118190708693358242903861649858786309032773189678880438342119658752393227120424200675438418931203462839039322116758355058307502397471193287492053139615485339466581013248803965541625936621460617863635487164327535254268367515674439802486035557141653089554916218395250010007199759953046408117756871725206097176954417131123173570890196406672089813784394956359835868704169104093652772462294515706510754529506109849360259957294401273136635586505117581512074835967030538321789091195270098105835326539126739005523575341687147138134914207083383803317798889734805513001671269294573807115140860815833074858051154245092586422087304653667599510093220705274284720206250205620795348731074555654909748667469262407824453957580750848000000000000000000000000000000000000000000000000000000000000
  denominator := 171635627707310478544802950002135460447492130450188355663470056764143984837368913384218536201583681305229732745272574451852167357651018242415072794828049301459878009864861378928710789387862945358998781319298711110258403965517938475377208885089570826434146840027899114765077093755976301438569483776806120300685341346268286662898509739680074370807412283557359897841256288037945958670833349811595398950464456226529919365248851692705442590286058828456025770651492077176159585878994625764464365909306651138877420168051368852699179214388589620424625710553217416072190632490137304452984152413919697676565930451839332640253025465608049567061717494970120192084053568477107885574026968571861548933922384373512991409959740420659232733301136415190997285074360518665303652801008726433400913555670148461814583238639585334649032631503906095182643200000000000000000000000000000000000
  baseProduct := 13122770331920953808625209922984326920257936083844010579470751711042002551410229353605561615443402246530987890962657259745245811203273441467482773884547018752291839279247399205578379390443125614170437286266499317307204112596345213308515375145283611082888366472003881419522490183220983448982420827941737268533592683337541297649074042628920256024150451198492469652105579569869531441565151073251684336379196482213616320038651424292841577
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock056_checks : RobinPrimeProductBlockChecks robinPrimeBlock056 := by
  decide +kernel
def robinPrimeBlock057 : RobinPrimeProductBlock where
  start := 29696
  count := 1024
  numerator := 223640543304625068000611144104856068682570396397009893611878428550967903035356262861989329247153875249439354695675751202836770679998714810358339645927495463232794140582768822724907408192062039853812576193825627852952445510626965031871089413240031612484449709109284284789270375729006861633763363811059861764652375601018517338855986137077468035401616314128075901519381164619319437609064764838485811310608768766615248507593394309308502437772200461260164028362859860357441196441412363033696938150918573723957838932668529012515097209964434175282878533070374610681312070622323915511074547331680539838287834728867960195192422009909453766596806666556406720546725181967064625070447654892376618989753180164423263506414394914636701223856619148072855361896750309979908731695977317514255811255205888000000000000000000000000000000000000000000000000
  denominator := 222953467611048096639610101143891710558785229029487073924275169127277607282570936947636339563775830710813238420649926859653924100476893424762515429826082120381235520479313878638949646112702718640416028137583775496746849821929769316844233734748451985327119608485779758574522695766503893738059430055716934171278770246462253263317059981907105976998555961761136815181893108180276001045182744599861405734948214020548794457918900665653823894436811997748078693305971433795345007694134623150567617778272306118954026760439182253408436672856589305141029874578979788289607858043457860525335072670467526160167365036979083431328883409480662453279349611945382455500150068412813598864860920809500261384168096669849322459374104293396299387363558626662953549633112376840629781959059815335377293603855312011003903040027516922232832000000000000000000000
  baseProduct := 472906508809937162114784907535080868906074800528386952498640518110214563839940275588763929040660155079490245216744175997124022891898465270516741934538969995548717005582658033692301051998865137807614666572977361493682558663062385506919503332029877381863375351584522130519391200438137459249717408292579161986843660180074179644458860452283591266398814855486758047708929120621654188279801143379724806572630343370425505709
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock057_checks : RobinPrimeProductBlockChecks robinPrimeBlock057 := by
  decide +kernel
def robinPrimeBlock058 : RobinPrimeProductBlock where
  start := 30720
  count := 707
  numerator := 86272392560711694608618970327105357526814865846500087689869207063581217807669274360249945596033555339952790092203460341523876128477973074278636602858352211423244799469519244165265877581587541087288381112152882958930048470176442724801892176489745117344888479567189917391831142633389438130283617459827229842585905455599592776236830832759798555970515487235264514957672706073656830898927165461188932929671645871079968508366656665239170539094806295879733910230557097704650675183391659937336040311277186681209607922000757405698065862830090099032330635629828785063322380513565337575959549040520069120000000000000000000000000000000000000000000000
  denominator := 86075545172915201545968721186041154400391660340727552082975621001212166018461280065072986402040091817369462677249306521695528543989359187564677786358585901971597382701796080400146795549367684919143466445145476114190363208927576083521266625745874776444536729920121876009788251053995257775430208656088133334594704381616561075840991818564882223998256352769792194030067586692100645377944615702932437692040167066757777598295540620136541507825077636838333475322654126266955342719927373772051456985879940735162455480095450419532256583568832854796086598408966241546566143083287466381778907371770108034992042665628689057710080000000000000000000000
  baseProduct := 9288293648546450681271299358390581750291894494834939131125903193329633125950901050763175465185801710343373138032857289342951833469816676564665679002075709617253969648299468125396186673502223760533932532240819402033230814592724057885463834389633510961194676266852961887159002747626833637531201804322017928453731487646341
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock058_checks : RobinPrimeProductBlockChecks robinPrimeBlock058 := by
  decide +kernel
def robinPrimeBlock059 : RobinPrimeProductBlock where
  start := 31427
  count := 317
  numerator := 963915842677176978863056124576671100347049498925136922321053313673163201391758054189467118991867234315186128004350049547396729635080018243500814268998142860352354759571331257769835206718604212315437847416726781762920471668610215978795253987540992000000000000000
  denominator := 963031729650516767094454995514982131888678075789907606699671353810736995546798343124337510119846290002647504939637790002967128086845004790083988318007334382110318885182503024806393097102081874587910007602691392212838200729587832166887198914210190222950400000000
  baseProduct := 31046994551270137224167747205500104823821056591161213978775619729119519156609220369198383815336880689146377857911153506610475932387
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock059_checks : RobinPrimeProductBlockChecks robinPrimeBlock059 := by
  decide +kernel
def robinPrimeBlock060 : RobinPrimeProductBlock where
  start := 31744
  count := 1024
  numerator := 53965093093403262489774175937766307331601614698889433046479935312055698596482148228933259841525162387509460200765271810300816120922413036847174903700005718617759289497250489035204365824855082636365774717685247373093219710040403941999913625107314204270123127308055238465708725270718611397833958770512314548441234775383610512546868952009895876925874502033166715448740166308504317072606253613754086077834416326939928601091455325794728519696269628723576353377659406093253694903007559503626395449185482118145982842420865398427414665347860227942232256778977491599057467972326755711017740069800007168799953555145401086742417987207317493087305650761273542689639365553531019517117190646837582517598752451691892884948977879633291372857604019399913530246499499780501351170081661633776780364466079604807040034521291275834438609464176148480000000000000000000000000000000000000000000000000000000000
  denominator := 53801467503659877773299240637336622019882705763312548200156503154780631698065313464409308283980758047407047239868769782303728642403631964654552362185797288681867781090907000697338560238016548895907776553938579885796340411872432224233838059971123712853442349071519617070386262989763304698768661828504569233160418839728016695130443490227909006793346461469466254070572612450306694018265185795645866645721268078755171160305683690439158558808556166515747868022269567406544321897031212302127839943858000357738714836284921241139728771685873227314398667607026084863354930229516844812386997021137674852437459398445278451297234202395703096276656981357216988726009063837112959661044343097145342310895387764041687369054487271924883828443698400787628742532771473183782195545148645722650642440941321546049243743606818697474024242069809035656709307628624503235860255211520000000000000000000000000000
  baseProduct := 7346094075888051424543671374053881957639707353926714823438317191691975770854541395149474158620771494577455810959095938365101821235597473888882580365766817292954579884888444764227702882873861592175283546056145482631180073739426201082726645650461888065071608256940309382401178559108427613857219369295474259936967227306788275865891540957952123602142191542055817202705728226795878072987230865960660057918928426181612261165641157735161448241730811
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock060_checks : RobinPrimeProductBlockChecks robinPrimeBlock060 := by
  decide +kernel
def robinPrimeBlock061 : RobinPrimeProductBlock where
  start := 32768
  count := 1024
  numerator := 56896978453867392425499681904749996548352122086633076043420490720619874344421345756794501984518672009238139798100808682020246817059177493098044357682292354132607846579201281500192004151770295826161164151970925758179343212408142949109966242164404224343659058575445443778858110523781245873542946610425632755778735752073278921315098164756803941222670742122561337346206040904036035256875958910786968262140711542630487464099058195984794262241803493676555475340906617711201622160619172185436253075857170900590320125903982575017130899411011914277081255081869815345590885511419645942038736508512687355782960103739723517378779389992890994681562428692347602011204862914629184866545835186242107120530010614768268563065215891214360158803020775989082661062530280936419873914812770048559254007771366106094786924291623583653146847338054356285647301803211245382631667473243144601782035314915685750393294249000960000000000000000000000000000000000000000000000000000000000000000000000000
  denominator := 56714350809232265335936472095817133250400700572628465409077403966095238662117579495441332272278042503055129382146537222859879593995686916616349539484077331558808606815645601604943089964640938968416582677423506495881352115685021087649738321858428392670412359849470518086715203621058115980050370874085357441820754525728450899118289466289811827240771744735349184335878190409450935785282295131649075067949658962140209466716235315416476033561039318309284961290069524109765541219975759617548105690452923562468141514284126875995018023011151202896126429099622051133343288593179972458295760140931925467742453735070907206078183985205402864089509657636516875637007000568897121826081039968615231749123667801562703378293840108907374486662933238462312269408214724436040354382563347797856924939463507541839407535757237216443730016048610664533739806115321047564791314059212604212342875740300214193004011332682224389711046962642197436901453277076599603200000000000000000000000000000000
  baseProduct := 7543008945414679453964485267727797772262915364618953912826547401003800420892985776500470125763334167533254825122788476407390363194868499943693676288923662127087840840355959288746682643989552991176429716143601088978136075943248297632912712590924485155623055879125608250023716128259302424296753212428837421174480420582831187304403376064997845205413258673382323179468164889569345222047807619610361279673393762400043704952110208499525149261064426983307172657648067564085127060212975225807
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock061_checks : RobinPrimeProductBlockChecks robinPrimeBlock061 := by
  decide +kernel
def robinPrimeBlock062 : RobinPrimeProductBlock where
  start := 33792
  count := 1024
  numerator := 7616049710946442443656919415956239280655190432306768801082990571530107466038325158547067942411000987868143237378190887183634043083285732477790852873102075530544263570553011225821792024566095565311219216952548946166414019840563298622641475095454373682478394797930263510230399331265323826077049613877490102280440223289772031362012210708347465285797041694115592313856105539947290388065303470698991746155446783947482937607268305431086542363074814874260903490060898953065265075353857158665795402237649674299246529485899726897719584543656276164566096414438082272948930870316837409604946821243999190580525566251945229780332391201469891400630073615372136782322966451087212780586073065260913338463838090055264687831813968398395250550479811620041516695425369571723332465736724254929228279189441786492535075307655982093442423036313600000000000000000000000000000000000000000000000000000000000
  denominator := 7594550414206607560196087898828144417400701451606507843423473282764541043063987046653854109350766919481962235195641646553517205524987490202481688517133688846984804972457116639373966582462025555090603332180004112397742148079882762172435282443197659038728707925252938121672097997851525953835256841263178444883260994884854450439879511916404133144698979782203761116527386198997457223198439687073057884395698782719550636548226733474937644052895060148961054300533317637313628876983791069042820821281110157288461962822278688412819696875198194531283388659080728580485611133179350118188967925377137973310693366519443473292407504433730811069823301384886236658180842092297297087422057377283362041576013395998978597870894207822141594210358198246675809306327110381579764863321043402457933196240779655761657322602756443983648833346561280840329316725690533412864000000000000000000000000000000000
  baseProduct := 87269985324011144605384058221634397034296086398791959089742076003069480667072978251545632052890048191615990366959820314706128510522441482326769636847478291619276887860816608357546132249045766956391811472961834647935661597683036164680492615395499650646118991857548252155651991116294239834585675301075103636847266890546057649644457240822195072228168377812325163847342401260877668680002857803393641903968082161794104873678429410078601630707749
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock062_checks : RobinPrimeProductBlockChecks robinPrimeBlock062 := by
  decide +kernel
def robinPrimeBlock063 : RobinPrimeProductBlock where
  start := 34816
  count := 875
  numerator := 27346482581066341923630466121669248064592347442873190534608627460328937533202853661674933389897819568420727587034611903132332861399724958979691103006265174839918237917500838280851447308337148765854428529962284783478605387454085336689000494574296624575648208242957171359865062022578134983585700547598366438266006403882439548782055297335842857367405844299688601952662154649557627942007541243545177495140658469104260275075847864144860465304425694377033012569936673521323803475601802022810972508834224361468326052214875515493316651001236472212029809129016939326222992179958530341717650477753961970820965008184550352913569651899760001762236936095752878885554644069755387904000000000000000000000000000000000000000000000000000
  denominator := 27285250761895866462445240573981606378523738870729164842630144240238989610935664995152107198327244599664760719157256949283058125677509067909754961851269493688307667776188386044773715849637491631205022228801567952558574398730447633934235431237161439372953613183561200128347508448742673956435677762858273821643802097855160592823993995690032547945112582593021876391724043618119520627888801984386967362541276793014631961472038277031963660546323917970639946610474428547817295593981322853009056775090205949826920475889694456394511938125263552732956573611260172521972811043543359388134245246116273479109003473033246401318547883202624220730274882519996686676192265167491372265289834477689959832616960000000000000000000000000000
  baseProduct := 165367724543206588218613139541026567272792775071870977161514082482557742302695327086476613027600207117995856164593648994101664414368904723063465215485485443070154072153962037032880960657672729209280041984561894742179577223292869327468528903339510890456514940065516639914272869743295281756883978372850670993010134512855540061024832459008420015008143166389750849
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock063_checks : RobinPrimeProductBlockChecks robinPrimeBlock063 := by
  decide +kernel
end Robin1984
end S_18

section S_19
namespace Robin1984
def robinPrimeBlock064 : RobinPrimeProductBlock where
  start := 35691
  count := 149
  numerator := 24903985275729001384742476943886955922763757361042666901011027658655065891945521691951011474529564236074450944000000000
  denominator := 24894939936777049869851785668932854863666751957710140757892336243695395078144803117961745318385615698048890123059200000
  baseProduct := 157809966505753149959229836875778496999469877284106102015527
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock064_checks : RobinPrimeProductBlockChecks robinPrimeBlock064 := by
  decide +kernel
def robinPrimeBlock065 : RobinPrimeProductBlock where
  start := 35840
  count := 1024
  numerator := 1350728650752013299906436247525257943975437386699841722099512488137897526215774080823450932082451270662258526122125157155005303825387591096500304121050269584487387105218111446411457858638354130841866768360342120300681013644454199425342607290477353312200437404739906517970926777922440649177776620671115681466263196855770834114625067931888900688726700942706888405108260984428069821001481553590711599362105360781217341881098479433988734214800148626136906449499797163578733969968131142870054982046691287079549477345091188285763901073785163678994810690142596659756973572090278001878305222577472286060439025790619866651780849219386212698925862389094013669960171644120116842900049044355801906827934694616738435167890756176248932300383722191803645786152090295365529299253743428685162078164243771259754291046972702100691779210352810840988516087961630242315960320000000000000000000000000000000000000000000000000000000000000
  denominator := 1347019051439087107957610733561728738095045112401811910217483656832265803666710653998675524916512608209036740989193928583246439701611221376505323278290651370441106283809744706327672993207285726586136697664525912151439801475358894823605204738640071942845351667195071145618379374758007490787082572312733529568696645159363048591690297475522813268128582673437355156407371883137477106092213376083859460254908800744371699448858536198127295105804430141785663948271297294128946815342260398438751500885553980981151252088449618316667624861613682916210625626725119098937501212682721945013967813273235109355641115079263056345539438849699893483635284784372729034533896802720231228694439097048740323021508221839649966640646900180046908224441994650751173426330587164514995465979748509010907474964028623500760854731211637880428837490701811997670374653675035527139068598840389074957488411021483704320000000000000000000000000000000
  baseProduct := 1162208566876686379348564577126974292194799679569229981399063343220201798978136301767953263632822380819897969941610216151478328729006010069448863912776389125925049026504698464673662700218738454934336162090234805495579050729029669432976799970393590963913343600307188522811597042828153165564937126842948165792079360906376615936702901002403918684470910980526852816638292724712237875619783784291967404225389895515183798063189734214195469807979382132993380258811
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock065_checks : RobinPrimeProductBlockChecks robinPrimeBlock065 := by
  decide +kernel
def robinPrimeBlock066 : RobinPrimeProductBlock where
  start := 36864
  count := 1024
  numerator := 156189473054732294951803215441850215623447974367322106228347142174725242893229295480050019866135397224410292156728546176752039147304092452605692978381517287475883591341910567666038157682423243941696059928219598553729568968869379602548820842154653994428818084180957779893109907198003110903023765534981342604277991142069188627965317430579015779843115401204134418184356222194967741769482620573369665102318737945843307317851669595976391445317635614836188895456948464317707104388202482324910914179267122066868496659873973230222666641126638077303298350309426947372422421318435140737374165573372528105955938143911087332765720831814278338730795526002452208106069432959480680167980747471805314258271708112776066303992036254882565774490895938381880386879515968937912485496356257020330478160272052228348910329249903000262589265511292090944260669440000000000000000000000000000000000000000000000000000000000000
  denominator := 155780307107631776454403947166735690009080249369233041794459162763647012115653975055683747150221097400823552650984735353657845414234093238123198304728541357194306869237108915540199861604990604521896841734220991790909667518037603180433972468218735780808138394077723558847134019899066519408652297505303163105170862529443819861270569508358136639231015392727299570127975330807025405611827949710315708489253377090770947757475450535504447275880601782806354156678187039318078664819110456796131263215139091559972306047515812951426978407640340786434465782114867176388366865759134674694538416477881736307760810024850040103302569899562904362403194641123586789634063559320862416912188913246584669101818980948222604401725604211085391617756292604065076169155041032151239168611747793316098013321208041375987390146670368194763114424222737907654502317354958170989190019166766325028618240000000000000000000000000000
  baseProduct := 12497579126455194749967360448052832430445241345817826617264484616492405958751826915116625100618015114876603790715062245907777131791600108033853540562368906824814144240606433727673419780251436134689552395701675831484270963041342120098932454146599840383715883772634941746598970387912458315920180274443351217045439527011847257717428493961731713701610889648203179608097400083499401230629470045821695434543300822520093819172348159318096302796504473941931
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock066_checks : RobinPrimeProductBlockChecks robinPrimeBlock066 := by
  decide +kernel
def robinPrimeBlock067 : RobinPrimeProductBlock where
  start := 37888
  count := 1024
  numerator := 3534480564366251104032552333675111605572643280394652488192794219103365247353826615864143361463532270330848452474256498059313516290462204298584553529392989287534240525186113046463231088635331143874322431379498499392904680337698316458675118736076785707981164777643853853398877197965012464272019419813125041499744846806616208768573439198618195260463488075629664459264899834720413955661162653224330329036620725972836536102331350008130893329742395104947303531065535121133785675217620170298505264345577313697033502563682313916370749366185555738539164847253584014365942324765680753915287158091063343674699233384062440408869784332984792905799726015224237727702577995480170693043646528697492071640887206396478638944017414043729776511121607532946949907689183708138522521069944553807515954425364480000000000000000000000000000000000000000000000000000000000
  denominator := 3526025850978144304247695444779879713512720443148813856559559194558325883573945546819046909145510955629438126865483617775069672028708867005542745160893410571823791908196216025142983321504849799538827928457949793885753894914881668696781092466416017054051432221759661488867300012504410948793183761390618934149674350163919395131999391823165811051806485781645198172336945440582114835759941454002611632905481246722111726752690058872588410672445443415074682547895051836395363696061961311814037368012515283751087173469285960654242522493447477614233193834496678330515464414992234408507257201047407249451988901459400157020829454811137562186531492996612343553736180176118007788336430070631414734342295046397554783316222471636134064956381970256259163116340025703494609776704617466918970579522165795325724860650503510064889856000000000000000000000000000000
  baseProduct := 59451499432232225119421061519278408619380421261379587116143188529270816743407380808050552722533381795805635637626437601379874795141986238599568988531898645116397693250365219669172546597927233185892828237121185136405894207727508685642218457736534477508187232159469247824480489327315682670219899132045848101737206190022261731176213828682463359208363380344554264496040433465455010588987997249249806187630742950341238263963429
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock067_checks : RobinPrimeProductBlockChecks robinPrimeBlock067 := by
  decide +kernel
def robinPrimeBlock068 : RobinPrimeProductBlock where
  start := 38912
  count := 1024
  numerator := 8870339518826773571498069593066311380128012548580493858978647967642861549462210477126284516375939232024998468781033072601504815996810212873170302661859780241499988547702299362264638565254489200958064413481215314085714985596697026239093584825608929605342354017797513391950857107632690716249682157902154350545248121539179587438184148751684569462792816645529030589440185930617480533135427568268069906528375884641938745074913867025658487941414747721106533228389506707947517059051700668726009891370295521670374314859949278662885244298545009188116296708586408976602637757101542818129843016723949237384554662933212258129449276627688684436421747594875566913939549805463593024648753222558818462598315513979636244153897175715386697889568892725595187305826294007911377047863368975492506806698365586779903663491456607003807200393371820323337824321530757120000000000000000000000000000000000000000000000000000000000000000000
  denominator := 8848088982291263335620550682874172639196303692007804962232709222606166606167041589306289281028003353807377099308894173723442178435942394464729082489401585328746072940416811393193064541933510090272173857554042579900188889698239569050142442872138306129139843515846393724646448885925896331673093298870783669226279174063812980975137595629017702105663605428417200820181381383931171624672107306403744264075613501142873836552807255863292201678030406976817287871666472590489783882885993535382885610067370838277155725572790700165999879051161478820398029393950986819597166691303736008035186957221664528984987029329133603640187907533334038235868846708291239099137032739280351850223055070387211835582011257822569093473891546859652514793020992216454117873388038948202931888465617085812736365004817926271285770417770092152154669949817951126548975649985160706535000802717685224326392191794544640000000000000000000000000000000
  baseProduct := 94182482893931667143995294341011802597634030968207799493787618154473060007235599993538377972147654050589406771234989305419681527231607577226132606492844506763300908854413587525621858506199167599710207054741106395622922128056464410329987643501915602981100699346413221987622634188584672568314560105021014917387241928392157841036889015630379494371754241704065025123053438347155119510018001430616981059683738183493328401234345617361149759187154495457941488199
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock068_checks : RobinPrimeProductBlockChecks robinPrimeBlock068 := by
  decide +kernel
def robinPrimeBlock069 : RobinPrimeProductBlock where
  start := 39936
  count := 435
  numerator := 74739120455309542721853642099572097662795064666276834866897352996515891643488346024803815461823959312727009062365645508596795933708846455212278373080838106277524886308746181678287792896670014986675718710534721934447225118752900078389963662825583048066421849144668903176769253209391855212122944846891879711331852978836267354134937600000000000000000000
  denominator := 74668403544617801707323876613803571737357933586154636184749511030280811902818252163438542904816868100208255932170008880915315963155157342561544334161833191688452280663940716618011753674857616930524642831922986940125823760732206708709529262202470077733516909834614244488772192652097441545992619561095539796012010758873852526014980595394805760000000000
  baseProduct := 8645179131623417102573265735075029852071845381650402486685904944611525786182466461507042512798396777865576996464720650500635761877909250580658564816852250175762904595656453047
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock069_checks : RobinPrimeProductBlockChecks robinPrimeBlock069 := by
  decide +kernel
def robinPrimeBlock070 : RobinPrimeProductBlock where
  start := 40371
  count := 589
  numerator := 393003485556848827057466855716638194821369088595062282755800595043013526900177717379763775173640337229362947151328989279544600971639469933508943072486871623900642885903684919976612714051628037832831461011336498471001989458867261935146806716098017695887383528414960595762696621042154509012121262779547786039014749049064077368653367025153765010175100656105904319869128906910631591626629478491641802207488987992510388095790357200212084376263856116669054189568000000000000000000000000000000000
  denominator := 392491795909168393119418328408202761789387698893975447048414516729181281240358090672990300585971560903284951123529939474412278808963112378871720296986760737846821046371692510068710107558575439517467702320855382826943211099567470427996229550885827008288272417978429600523631146025181592089878761357468500564685526285175225794193080085493454962145796475727604576663328162070138101204204570488001104888676813710067449921090391718109228523238988441252474719097900481080547557790187520000000000
  baseProduct := 19824315830411969917871313599775767878585888033996300218892322141257445657855676362743433088710114914523264062691447969081290262898118430723749816971632921245434114024044510930141967179597863462731491210841565778029220322838421929130013617431871
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock070_checks : RobinPrimeProductBlockChecks robinPrimeBlock070 := by
  decide +kernel
def robinPrimeBlock071 : RobinPrimeProductBlock where
  start := 40960
  count := 1024
  numerator := 1933088645463802378955018116250476026406121016824312271680414618377180540060928682711235866733857166489055768641787461271755629805060844372097071571010041206915332603991906819270691552897560828331073677860352928316165509636392920126152126158055464246218122231102120204018678241178549017437163470764294220177077548868600921330233213966666610973437374278967293847333306747968937354715463205121849798201849940675379558165621686003980313117674318177656973091342156685472522662013643320207663499233456951262551645507089057009840852070859957475656653663235957532541078323195513240253587613072433055711013558253741856944759229878300980772501337849743848299821514844476597951604760370755030167810260435417353989155554673214257209833129190905358699067592261423488246560609283598597429575220696198796664404894252508087555405148282736837103885650998431992815033718597143132769763227816003860399390720000000000000000000000000000000000000000000000000000000000000000
  denominator := 1928295045260346411346507904051320381193720027005931553000977123765026012223315473849534909260950806322993163528672577162142531874320573013912564132900503040106167523063103679789035252508449942324592475371429189427896607562907881352637266712606168397554930687008324001245431827131089859567158720278313315872489395090498326572670848922062391337967763163887985734489000971824071001108925570992401574716995127424625208587377868322229109181797772326802177249288644567328687160115931766056520625475059182426099991241519349404579879498278542248332176841373995340497110126389302760434239028282939888637916475297236819943203414693144208596989862176737394156652773727789515316587309535923011390926553176500107405496582617373856224675901934010724242299031616957867380604360012283530925494133786202045904496335767122163037212287276716978953233078392018157827328995340788817819562664934317022541744810580202624441253451349465497600000000000000000000000000000000000
  baseProduct := 43966905294405460195173146728540160465365735740458187897209073430358654990523659717476219223715511020571563908586510316270318150239387336542212563413791591428960245903163468835708607044134115274826638071153095770995517395971456286529805010163221144402488679711539305696094596700215336776500671342429161389848404006359349297394358714542912510977301566795680717734183460102488423052065431592503127916906156774263228825925305129701545294003341025819841829457408629602000099026239
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock071_checks : RobinPrimeProductBlockChecks robinPrimeBlock071 := by
  decide +kernel
end Robin1984
end S_19

section S_20
namespace Robin1984
def robinPrimeBlock072 : RobinPrimeProductBlock where
  start := 41984
  count := 1024
  numerator := 500712553049853417276126425678722566173174917672314793131984921205853223354163199561501692132310907455612186275203362004884724724957532203038130034785356129987880010614069956343438233788181444511191741736671961946557900001518912793958754176078236125687177287564962201687440757512035932112211815953535339085356457042753197871843891592461267016531139579414935959570907266887744607930512919561910118687698996292259142542789592455689527667800952252299389891604681033771819993258045409751130383019409938222643440972077478560172745004099713728828264169802966510570093804141332851803752766855880235223610055188775867619135216345646289988869876414259901099120668214414356740819439425815214511777604324950119719672233201350583563725862596461164288299416314154927183979665128344110460179921394729612805773205581860993821231019844001147375560159028504988027761589593457858195487896994574229192313145174377103360000000000000000000000000000000000000000000000000000000000000000
  denominator := 499488692318384982078652296722892770484160348971205239969543739845074816576237878982148101321219439659863417262625454612170924027708408335165057697857131794141806213447357759013397567453407770878640077765158544662090424577689638453779892926857348860931802907531566075244247147704824259699455333599729165612856136513539931095899022696799432426329903505895509694063168575513190271484220029320463451453719104932951777993120747815395907968770873052382714982590488387979279976966826691419421375254383419107804442370105737665416122562204529148084621909947624192614261205750758306306199592504504784271740938113686121188267356604014660022312011568495566104167356149461424757466661433550702145593818078632536387086464891700854984545460524981413550849581766327507798970661977057388518703553007387468412941297131453085791804436764556566108409752581738905436635460168396468642770751323114856332382712390903095768135571909920956979535823396841455616000000000000000000000000000
  baseProduct := 22376607917328603384218046207900397552918469544850292342274366230642168439899634426053856076604839389291199651251583438224598138255382644203744011131665099755718687740966012146382446545371951058109944810316438489377545062192901514474139954725253521863793210548395897319607339943824491356763607916897235654257308812478683948731875082610598632381199497144749167679292381622739625927900493724795046261558591081343740898068374336659929601107748401009259291910067213545195748444863573367
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock072_checks : RobinPrimeProductBlockChecks robinPrimeBlock072 := by
  decide +kernel
def robinPrimeBlock073 : RobinPrimeProductBlock where
  start := 43008
  count := 1024
  numerator := 2857748624846326260366619932510519210359838248617879009408150910560859537324134296250046956558091706655810549668203610695928823175920638551265716491067124541623182159112122445995307995742760827387401332397257959062616419379737547760374435314077226267915218077075571051145169418527617041932664973667238788737251489260716978383310067944500157042376750060892227209339328262602176279926475547446654459309319010718599240455645831468288602331946964353352248446321498217315746296163471487384885611472038456040529317083662081237719561403410116361332488493483674559452607159460061455265484435336867064360206425497957078330432466394578525040323374155420764043479209491625724362151005699559570135204446042723872262607498359754810763420003511922957977702403003723168801095680000000000000000000000000000000000000000000000000000000
  denominator := 2851979381323998014216173344678497077705910789980911515878629979437237702588894625746487715457500379000187339565156976234653923450022671169839411620954259384417498552724823110908998557038907484642084222316230125876589100823152797290003705750955325111534744364814093874922757780415189347841296493059150091551113279672366500950857192871900521681623453172029339858954960289181243128847422563746188577249315867609933604517590598823961199559461050800649851298396799519017433679964497849968968213301873216113386443238162895428951037470123597504333750016321294726135805753654382427643221458629784562538225267215538674309352152528851448584158379676867176874628167140534133816080678784138178614680805496290399340273398901816291697211263895034022776182550226292943934169873434166052826875166720000000000000000000000000000000000
  baseProduct := 1690487727691537971172780114418091627611534989786301148310598819830305170605887106509886767121966530860228541279382069872939405032087080690767686375237745240680996920349947199632284485849141552138983511281342982861446937191329506755968195818025974995441737776144900487093006331241128948926832913536089927866714603086921543070536070839163379698524889619682826632292518787025426494157235864818030385401776228807
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock073_checks : RobinPrimeProductBlockChecks robinPrimeBlock073 := by
  decide +kernel
def robinPrimeBlock074 : RobinPrimeProductBlock where
  start := 44032
  count := 1024
  numerator := 17996757976599372605864612047817664655835906304920482773273629071839962822479082947892564292120496876387918986924664391244275265783152500135633641340392727699998910082700164981049165481515170288736902380058028748415562305684359255805376444240179628952635417737155527843620511082338251089916262572211061364547926271255554326715326831980348237636951068978246689837671764047119825054867279399754010722413548669796219090653721250040560374340524470099894018755007156815800918579498939367904025438985572892042466440132373271789277197381773483346563487856613524540697943184518058048811244485758134788429074063330825394545586983194947634792763378339499489820315633010468775564230675064377334093533081926251531658330442513145796993615175367014085849966200424797214809185965241104417753879440310172254706221138880291756458768125132800000000000000000000000000000000000000000000000000000000000000
  denominator := 17958409532381469113626032359772071050714661366435315344861973669918029128521939716403686251040915074809950804649997984681830197509473941402875303572337556280168173038568934219241691646763367570547072827089155021527031996807706747002023699101034224647736414141019609738077214134111684368562779944420114976406103700744291329725153769622336219336964845562925134816726859864798787067668693431215195002346663318720982922513178349976787918468146721347369595998071540065652900356872153929263116535879763967938735527868911043336863705774176028703391193861339535075612789307175692895512474420203804363035439042798727087443251616876206194236927406676240535336797820538278701395565031366235383435540928805250111087167326665694076948183824028005823092722198532908868580966654102376674659907113147321878665746736925489640368473517018320793105320694006924914248908800000000000000000000000000000000
  baseProduct := 4242258695394395873128686919576555637352382906301033797358493535514131314565129719999770476184553306629124394635133127889495033133842444597046733173930226144343281509815903921537387544857565130159137003999768578293524739510767084220338567919161919758729593863978708895655933943468986767438994086894354045601083144750430329074636024484261221437881243435146626617752154274561130389713637624207125388872526683933033828889589854657719536087262661
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock074_checks : RobinPrimeProductBlockChecks robinPrimeBlock074 := by
  decide +kernel
def robinPrimeBlock075 : RobinPrimeProductBlock where
  start := 45056
  count := 408
  numerator := 162284675226826802850689886440026312151478150654043176146590339937675218630180433857770282095010167499696631995720064234281294716776373965400417995951358896829238545747882658734004781533891922985377458120322100508523702120000635470109583409381213505155703395505872235795093998827580561490223589837477677946217594617856000000000000000000
  denominator := 162155640821259459971486470392626772770453959009598403155614337897388870228268842761632815353115701456852024529788731249640080455260729122321086249112367470021560088153824606518017963054918584754210564255481850820722822447041442931348037250315939991490708013813781778626109658839974101412226061545451706938140746688137959309312000000000
  baseProduct := 402845724911018759697404823735369380771398044205607680197926155547184778067380025729407044401092439497142175552534557322995993327894644001379556323442437946782057002981
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock075_checks : RobinPrimeProductBlockChecks robinPrimeBlock075 := by
  decide +kernel
def robinPrimeBlock076 : RobinPrimeProductBlock where
  start := 45464
  count := 616
  numerator := 103984888080883031058340744022147980657450552252352177962238814178868724157737720278204821590557449845065985946743617848798710034015083612276243201462115985734442522934504916926080964542566550026050889173205053828484206522565142688270461963526979767409458898474346515985086585017530443578818530477317720027550500869424582684416979712128893347541703624412932753023928283003433907274070454034519006419117225633698190483945664779488659250786161744033067747325285236736000000000000000000000000000000
  denominator := 103864535440468887525154594628984456007656222015253137210311332777806472328412415592389076203883304342184580570775414800125743717828052910093028526718026069579246368607901152477284481518574316680205805442247961541832417469072683227953183876614351805305448287172988565264628184162142102101952882964955818142022595628347369886474884173873561143550834401929765767998519586077790480640781993659004561037828273819086414213345724669034627378171865969891476699192352927404340382594498560000000000000000
  baseProduct := 10197298206498863462433400683807052481767799390064262054820369078313450407204017944811918775986011339284499591845152527478731967827630376429820863649766664397820814057585152106074880168808951319772376282261856375427153985980841018672663005743430877
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock076_checks : RobinPrimeProductBlockChecks robinPrimeBlock076 := by
  decide +kernel
def robinPrimeBlock077 : RobinPrimeProductBlock where
  start := 46080
  count := 1024
  numerator := 3906794645164643205868912840643785968739818762874259856566310857373338604050843935095006142452972909218051946076114743427896983410504340470148584698064108518376624823268941529112737164510847720553402019053507294379098111433005221337481085154846819831718156600638839001527695958021292308359872360254411482040035911330038478839357101733162284701895456072658198641989580821920108225229498839095373104904266802033712100488676942679796919505799735405881507496136396047301103484236925022106316671202370036826689029942205227261440286693013674631952520157873379530651001634467489774584693833910920455730541232631881168951760523263780960297698839158285954946338976731076662544485803252185415665838945887916071171904191544451750177716146233973677629825528341763100070320687372420383567652061184000000000000000000000000000000000000000000000000000000000000000000
  denominator := 3899167636190436511403204645098498602001519703902429356756578659435129842349151909288924763033689225741032493862196289098683896666618554420972786831349509606922730738630496213940746869004361473284485187251196790465270508612906668553103459218298735463308983725503235093703921744517760285213131321315892150405479317055806767756001620255388308605452011211563461300573130206148381878676663755780804591829499029913730135057355573242617903404402799402453466306399272077607073681067754275685515064187460628426759372532318602209284517482097430006873543037024692495146060760054261330373158568199765415426418690262533036529977699257795032649931147212111596457105544196412156286758198744000098617204212656075413545966511493131855290793068661602537531256043365449515732999587359239376332390366928860896853335512245559147794268160000000000000000000000000000000000
  baseProduct := 62504358320985446798949136401573223179046546790023148207586755879041938700794021014819011299600470984057377433477300549814614907679600419517963531690560918484121283902264290381534647590952894991034951469106051392957082260861278463204466542379823376819931315513371462643044353120373995466418632269670533189796220962563649786346196860816764732568962975954048317522090044517736035701499756572789225967094252726480476259079131823
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock077_checks : RobinPrimeProductBlockChecks robinPrimeBlock077 := by
  decide +kernel
def robinPrimeBlock078 : RobinPrimeProductBlock where
  start := 47104
  count := 1024
  numerator := 65646505908279754335077598869759825027486630374569815151156220904813083787734225981096343227086417143761628289518400609817518023665021042240943063141703206828960486033721351157650473881983871889074555126617463969137602601388585199432641485835717434159410489438055838254476626027796669290523632011024279154311673730060763261070806967559652574770388375609595855095112972490126987210423807100805224183095104650451760246522383571041880490197770680588774422897201224451634451554288839243173393943635183810237250610457682507578240258866824556784545941725456273180511718765741665745647680353825905990316721666672853041343119369784934118076534712490673211703161192891386539998190886778335206840258029793442367300136300003172386680605406894652759140798623280217317915001750958246007674700941124028438703151379828613929167001262809572021041240080996668172717260800000000000000000000000000000000000000000000000000000000000000000
  denominator := 65511499158694057433475529907257203851679657422638983958578996343206916494934565598335286747720485577105633728644810415221743980000511188767035773424889036322145781137146053142545126582320021523098159114032522719208018568865735511662657656496633961445023178308437263457645269603912503228143960367333483033302738779931939010512529917555142216051762393835651693222551590738339548971820387726543063410272810145253979655003224026711084063854067206853547340868947447871048450630720207630526857095237898392747733982290763982979428646778206059360254365117331361945487099839061470946943628358117372090461552926670576806897165805681329778409419391288047885120788637476988886113893174477306209204071544737160675590485629788934442831958936943856037949807082992294740468014671286743284358261338914775682243340435662719731572922971586422287953759061871310663454214016813309838937217717375455146803200000000000000000000000000000000
  baseProduct := 256215746486155271286151124876533014838347276182292294605108529794700008308142111354583125088799062541677446450385492212363474624284428017531413582900741753640393371967390411941024825350479701340591250347461269661511305558742379596037090035298602392319903085609822456690400178643920220167075251687555748336959875013781223797608427383207907627283475264612423720365679176753572658173046883054194558259079305710874680789100646180957527701754865507750371990555753
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock078_checks : RobinPrimeProductBlockChecks robinPrimeBlock078 := by
  decide +kernel
def robinPrimeBlock079 : RobinPrimeProductBlock where
  start := 48128
  count := 1024
  numerator := 353485371130379649723896379687018881383488501319742513816856635413219415386850965600533305271813482663857811403467886995505669791891498847534977322269213143301043011552686501282341705979559063018004208211558362507233439980779464100153262328893795820491672387270169758937961457116074988887429888211056449623488196704759830970485076108967126398486348626621988312191189044044875701073206088946154538263444356505295528078979110520236270835502738750760346436528241659911557788811913272538523084571072289834027799882551770210878044597661675354301109458468273853577270813579679947524994691288293539938068605755215857036891062294401706909188637484457394553788806596904782216161815512303672681399989166768687009956374369866338853866669251109432489649384324554443048204006736365736904604014367959308970044829721193973248710896928862856840256421888000000000000000000000000000000000000000000000000000000
  denominator := 352795802307146187376013127709910056678058421987682568781817618740902986782111383721828385098284786866593387318610816609948676047386675217952263986999510652723390757354487559816114940704645389068895297898802825262878270837869209269940983364107331449514713922301517667334415470140324781412288485717528490646645227159348436940934788111253963333971526140933588703487995669271417937174898122526379097876692284610660062868617458928806372159770757901251584914892382268449530462879173561088452570349065412922235029531020695929799362706165416703431363442694821120489085918984931925720490542666154769601785770649470334284131392190067771194057142671218786156904833431372138000720566050639152614503107397246929364372961401752864342439825135590372624596392987254187483332309279768815752095591513608905680809198442218064057701284673852702911472470398648638328983253510775426252800000000000000000000000000
  baseProduct := 18801207017602488603848355739364619433804186226604397659886960392490607441671909671848709829950987121473361374562178497517543345159206285652825436415491374338290930471548345848651516306058293419378903577913505496044141508337191888470689552050965284801814847676837386141037778148206258626902265670525979134964100849761445144922756223778509430021040258639765867605200900098864902276142970559597660313789466009164153572664326864553163938487015998541
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock079_checks : RobinPrimeProductBlockChecks robinPrimeBlock079 := by
  decide +kernel
end Robin1984
end S_20

section S_21
namespace Robin1984
def robinPrimeBlock080 : RobinPrimeProductBlock where
  start := 49152
  count := 1024
  numerator := 4073498503409764831140632072273253861286706427309214816678371717753287275868590846949075046889056074745873707143779415226427630975655982376862729308219570988073079566334547931465105426471873231739257963749202046927370552586518053499955955505794362310945756285016362253713750923769398279346665989145190526514154047442374244507661197356021004993688593151121847742256583503660728477849328079133723028174095415953184369432155920448714313353236681721674935392292521298183237337214461768428048686690114515769445032832865511673919512605489042218618542179043841499713266935979035803684908800255260283482244962996547508074217237773812420369900288182717613872986287959525651546942502510983043643282058086939510403108495614138452085811483303073485601620933388572813695905502088765081390293088557722017758544829485947468732495385579207615763201237852940469604182679055374438139192180588549042895585280000000000000000000000000000000000000000000000000000000000000
  denominator := 4065223613999709129531675255701708991718438123897855075982821250458831515587700919438961168958094558194431389913300522220607011979935481478634410894621912611718675993353555960266564020165771321146365175431931575232928644245383559453930559303864676476120614421722661833553488671597446221635392791114451199052831624528515250437150136692571512992605162044893838394593655263879785936091577805472327637220412410631799152746995592217732619534701670093641431601382454041253062473084394196410006336958789706878495761984742344438081570976118815925869742475709692485143805366234321099949992294165644999224778054841649231244104642925045196841239021786602647695478495476972732602993530374468402291906302639997786327655068282074198678645487032682038398261760206360529873555425483899547827020592671280951567102259476621901806984353185972052773365901990685593493672116466826717130897163413161771550963019440711977860166801176953618432000000000000000000000000000000
  baseProduct := 2018291027129021064942260880897987712034327361117519716572664191337856120158039588644933932600490067430679870102106823222893653574238490529510948816400038603762074193310159550996558825167348528551044892062394528218813803444980711041020448223733261737795838127771877350046415929936092170350017409006497171446975223266772826585725296941893174792895418451347338355270670635818871003133236915560151988537691223044605517977872688069746702551209589011499158231588275470007531609967
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock080_checks : RobinPrimeProductBlockChecks robinPrimeBlock080 := by
  decide +kernel
def robinPrimeBlock081 : RobinPrimeProductBlock where
  start := 50176
  count := 853
  numerator := 96467352494787223913268058187146151279023417764102876992472881144787651579021652110553221785862210972971461792694530671502591063318113341243319318655668049102226047787865406104323963287304962115937669266348218297684965905556694089660733559997654346330869186668299978670591956051192951949240817000599171276846099880397692035823090380607266229499091681797965605333976764694122290610247760528555255674015821350807856631799187336246562928616104176368669380387924483639158750944076259639233448834999539443065429982003812642980556827661712240994125227776205348265721392366304769563633740352023572258997987132574788317056679872036864000000000000000000000000000000000000000000
  denominator := 96332076904041663987308662555615808629210650483617372991220376646744875034653330122551926713281297312226766943022757579055666073500485649567123926374449306175253312820113510837252864620214802103714815923869919629522176671144725624437955458422774635568885117317207776897668633499791063713513677789423495258026668365799547648796322775191310049875077474498887309428114789482945027987067287435274626064876539096064734847716557086836245253246173548588729319634833679309732462076595331202497974402555633621552232916698527278854496746014273099242047749924842446791192510508470916337828863778667199596047969853816835749736485117937554472525102684569600000000000000000000000000
  baseProduct := 9821779633571030696119759500553776401852902798493512813565360425077427503375549340770961233595934421211598068429408194590752542760285447717239473729035337170573898625463453567911525794879070734271615798149984394588185680304702888427430042807253218055420719983736580089178237049514527255528310800129025130976636586480230730820641558697
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock081_checks : RobinPrimeProductBlockChecks robinPrimeBlock081 := by
  decide +kernel
def robinPrimeBlock082 : RobinPrimeProductBlock where
  start := 51029
  count := 171
  numerator := 4724487772265297631751171607828861348622634037741237214245460446538818389391785798259751311224380929756665793922333127528516284138501911347200000000000
  denominator := 4723009245530326112854042805766204093786198560957888009349202588413815515960289995279314888580433738553650659814477086896047515896338489857277952000000
  baseProduct := 2173588691816825200783597833820980538268674683776815253201858504857036978777
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock082_checks : RobinPrimeProductBlockChecks robinPrimeBlock082 := by
  decide +kernel
def robinPrimeBlock083 : RobinPrimeProductBlock where
  start := 51200
  count := 1024
  numerator := 4985796255192609759749578010656449264789595651162854203579612681273532614651771876250645456835119423190224234529725889090633936426990619045437413705878576516185932758699302813681219703833848835766401298557611007395232741032711760253897294203905868843144706050502122834622850225159425217269292997047620081562936377232379052665304756402571286507694060051426296772523518058862329482384143940705709671173329542494432467703216890645681086443517520027185371258852633264637717689119399029474056120085543325145663147570736257824890015698981969669906936913603442164283823474478232562099994409945073143579202032305933709268131500426633477961638992497825683716799477210646633662894931596111652990767391598753975911662775733880310392669268971195806871288658832396513428020821518887647136161295466108396086400284013344819042390453863143003325154165683748174228490734407497684384013341519522457190400000000000000000000000000000000000000000000000000000000000
  denominator := 4976161767828494994452563375455250967673210258011940996437674926263593220885256608079906813498947855746989348168104189099875998794064662439005254650293309870955168021756301798624404875341266594267507080636373835375753359301429482810288141754558885100863969331159438062224462365537396969602163585124250824246174611166060439222620238949429317900617921342821471503965990707297709973213774159252836247930865964528035342395608159562881573032082129942448934726647505115404079751294745509366464437266668786731318714157734370924544010103708687886708649003943284486397387426221329176579278429212032457042156219727978513501021870479430254779133402186417866890743278957869114551348335961810870279231701002752297243768171489101217833188466106624142411870491239721234886453542660876533881075420992786034008303128052140566422375843649528257900080676141652353964518169584808281981277383624197718394001266065051673019686740247445504000000000000000000000000000
  baseProduct := 2232889706577135705999275170943124760694714302798809024553884914201578515641648818014791273873704498565691229952278625546022589904313531380275707013884364065870249279226936696813238154614524274206079800021041995007861597826532641967693951318588279566508623852450673659237825992808584210286455570144926000305865311540947169061356889918132348442085264035057956901311501671723511034856888771497403477059592209025485313350772416949343720647817200185188412131761510762029583157
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock083_checks : RobinPrimeProductBlockChecks robinPrimeBlock083 := by
  decide +kernel
def robinPrimeBlock084 : RobinPrimeProductBlock where
  start := 52224
  count := 1024
  numerator := 220943519557276303598437213717979317311880096174961765600320942593107517779501449022966080984416105840871918641008647215010333340394663985009068822791644411683213196659762068968971242012416737659844253360245158810466023590165864284399612249279643714138390315610058686591350772617555794096940615822465998971552782903912430440756891865684470055716746367529618412659284243678518054554626296173978568336554218435289578312544242310265536322173416735594175060164440955578205807733505145876098793163512748963232681494099476828352568041667852773049904119747715053372673053761256361546098876895186269298652934180203508883889476670669384383001872953507676639106150693114570779503693876838947330502964402605816909029889736580680912755036697477954092218321361910665968284098226379120717095446638009604934064085619599557504364707840000000000000000000000000000000000000000000000000000000000000
  denominator := 220554382054410814543929786701602800007838092307213771505384669306693340348939828543610309027759903268119499003231561550546207740999622053678502749399224191699342357904215675623221288102312531297574654747406179383577002122690860923533726357305564928159109259276756828892695044665759588250177006689783442587938210391117566305152252847473996671703389212324941558102016639982851455768792026844638024583334700497418102158462295133051689785997072295208852526807083843498535841646390607798169603246525577192154105982630727258673847035458531026554888687710830245619172314110920315200332496001333586245701851853435408192799489354563983574450042535468295730376426423403542852445721432387133195634012621573295229749460755741432194818619825852313737936327381353930263691312569594957796506432055727896080861420485404403463783978595342730351514818272959660032000000000000000000000000000000000
  baseProduct := 14864169231417380777607134915838427224898079331442470967204058555705467223952632629863920467681543322570790497311667448639592426871189289929611331180553330724404426629554794918131045471958405358171059529531318358846825745605612643512026684378337337221737296557269279470214637157969609479645519598237485026325664279359574954553847815603582040350136454561555557952364083368874110795241019052897660700878524655232628311767960471169363929422229
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock084_checks : RobinPrimeProductBlockChecks robinPrimeBlock084 := by
  decide +kernel
def robinPrimeBlock085 : RobinPrimeProductBlock where
  start := 53248
  count := 1024
  numerator := 34555984804828365225543613795726456149221238601722628748923453360760030629960563395360799430317519856717518507919594091371961464222521741288564996880721251186914464535529565929677893973750038592267377063198231233433666909957248586512061201878580538035051290816346535465046302682554827993660982782189088730244922353502792614764982735812174510053015511225881178369958863956271579261469978609357026110451685984706420554894768357753639141979903884795789804419183786368439056161204384015210185676177742966642622224475597504727800563289660745568377196478687612490203990595973417364294303531544734481094862061609512317234431545375259066622557438895991664453044228611486300215120263806239201779378181560234897593337897317678979209712656857090606845415612686608400561181225385984000000000000000000000000000000000000000000000000000000000000000
  denominator := 34499449492322085454130014879283660770184926160269386814960362252968496678434675747347338642908077821000369713872214549579558698564873119051878575730104790028875613612562143396311447336694700346812597253779869406622834516923081985633456099692125277303829172588373864305560148724274464353547910487136909822739973220489122626291107714468651537159931382913767337518033910382982606331747205866409662151238343701761996130730820874902837712464490429041715194607019162886189155189126927003865389811671864975769166625923647806570529751286188896071975137552997951349004317258511463068619044560118961587620503580019401290946793226297138659073165738430446191161751276775500137111553582320752839425786993058920778621444940176589446391529069943239467187095724561412781043816905417223714116004397196593616077717504000000000000000000000000000000000
  baseProduct := 185892403980565343515004775078743699063399634028946947838523704901889147209305901730323483585396957695308416757297449932247993023430960946129997398599633431616559294024124002649209772105809130452815880643390620152593329709011254796581378076058286723807890798205332581957020484810824901953209870909368247903055844946681128912415898100078419912894306355176513773898105414308021968035702134110548660702522080397847366429
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock085_checks : RobinPrimeProductBlockChecks robinPrimeBlock085 := by
  decide +kernel
def robinPrimeBlock086 : RobinPrimeProductBlock where
  start := 54272
  count := 1024
  numerator := 5949066280551349131144265039533385709347408662046849507708567162623663426971043197471383459540086394491879511302004118289764850766181029462903096929562758610399153248633793221606877977702553568635701502227802040412632152456721003582744157063430928748548699375970778413152915307491824005940367854234828255539896319894380584247672834467319179710326394323746144876264500214113196694034385501028933692116372078918154174140695362839569609578349441070735227595693362430649279641324875292061111287683337585545945567073904650463758312001893721270927710344781402901346547046286413129708464307671730508318280484325581329368959970169829656256714998058065701743443705857357490158645890365382101696613859527644467581932422626932382656094225476434035971888440939018694505836042733494420520535521224935824259894952526720487854312583325750727436243821186252800000000000000000000000000000000000000000000000000000000000000000000
  denominator := 5938644708265153415141946773869434312221789497405808827117155856472627771751780129732761558785654368306124588072050478255073829483651222595220365911901227452843888990878135985295046393349329514546581016872006980792114477441359454633072735128227141138685262958935737341211102813985273068036155588551229099557707947583089831188424737854960620022589614694906433553577843917397683012764975249323417485471876901478658754626553446629429799290716319910863920260419797516030539180444842057667321243884112303221165439989474698137631922858303008887202634002108309983719588131772711432633408954227498313689753099156324071999150765794951159219633122513367947130762484872954275655948109260516912950471581038783545406854585078381299317001447052419913302205561430430878889330056709748367121971448879678553707883018478588572707441450628751415736104366431252833234717145938277460909242913390592000000000000000000000000000000000
  baseProduct := 77130191696028469199389201683713937533407645194348379155205780631303154234092339465675080948273026760870521097059290623351822404102902743099712643698498629921596087266004545478715745254151391836730775742837147050195159003853438046804709193756352693344553414698924500346044576763699007774875817737842935649582205300757337591040299731384180721191268074354134105083620077258789011689401076921641515564659540591381408090477623927243140958508566363927550647219
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock086_checks : RobinPrimeProductBlockChecks robinPrimeBlock086 := by
  decide +kernel
def robinPrimeBlock087 : RobinPrimeProductBlock where
  start := 55296
  count := 1024
  numerator := 75013945874134015299249337402287674380354047057221259600886470873196505583044179102052190002233911040245222775284214353535030409240980197128986780392862589811393622227554846135836901839310828411411098668376675849364067612669676090212904185226546671042774531344035695623034668648230350590316746215842971072568878094570138578413047649545323918180914060776127223496059346836055296328947942622204135400560591110304092209416003344521659178692579734360949749627421386484404528831766636430168400795787638987328561773595415126549470931904293128086877856472393677691306774479838725630114479143658400946335669789152815719754533259223365187655714203077422608691604648128198014408025083055509166513923893061295464850432476289154119067779266918197953225928602935281718430125743942924221757614578472949609030300190507977875978309260610644611715563520000000000000000000000000000000000000000000000000000000000000000000
  denominator := 74886364741041485172832280273331368907949595868131898503459535377075560557706031227255378620552774590095182855260846855197468502280100220629633932527874629110685649439511983088636180147839182030248517395198991546288735607223197878061157026801506347337620946681618664730670480662208261769318932896831877090776191802610887998655703704561771888073734896827117087753407582224930240745007083064683889508229281646945234564352088668959842605438775647469552649238822130734356379620278253816404642156606700156254037450085051751540743381687968522167867106276392999802315283948473600728978980956420062437728423301768767230776173134205647204575846154874727408183590849520238137572327055272050354884181024125333157119194203231710947848733665901278633240241732958303547180393267303326885996976232332523725026446921203382294687872108088195822919183355578697535563834695685459425003307008000000000000000000000000000000
  baseProduct := 8661059297925598370935819458962900101673668717911603302911774614831646937094445659998014287330346319061517471002291668562700682376284777551177218472371858639498649790910529124444673575338882739229883235905264755740451576107484195098710395438201922512137372005131622827985629480371812551984103246635684866536034756569457448577813461750402443688847517759446234947829009929700457725772892296110410238567023443078182649799546139866683146688908215788614111
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock087_checks : RobinPrimeProductBlockChecks robinPrimeBlock087 := by
  decide +kernel
end Robin1984
end S_21

section S_22
namespace Robin1984
def robinPrimeBlock088 : RobinPrimeProductBlock where
  start := 56320
  count := 818
  numerator := 422848438230891573537094782398731416172441235087010272557476897941578027661793791457341994779452956116437386635354222312252064994568738020388618930459674139681693516772348015644542942151691765856114937324367278730899340300692174125996964863359082234853926814479811075044489867683501040188688362110093085899339160136489532100571793358433736345536816606257243323447552367999247301669346455676250107811209663796138047924835860936449847390012878283799096373611048172584496204229297141064812678553987823430329319894538875868461195853183210699933390453205618402638782794336059224239415533164027526508110849088940212170616850616543049265661178122862532662066276883832031694862289824622108109292214509251046371607542240689639827006463179489280000000000000000000000000000000000000000000000
  denominator := 422237684301243275657845618383653529712072949133796672876525441276307615285738575140430353988201082717961418597369549639434831619110702858394536663881827408860519013457518595243138554808179102502684224769185506257805195973048540349215705946724304334177464835502152108813049043876810188186010829375839331116191252124304819577666064462914528001394734947682219816743533947624512945963611362266719287875205052014100258262812069725183441957970936344766807168994491005034156126108010799069221996988199161604416597975909918292158430418589111631712406751348140443516816557457095629689531801028249897276930114894310193213639068203698634840457242556834707875106880405798803826660817977859025490326024638603497915595201898392758979178181159344580816067726782534516736000000000000000000000000
  baseProduct := 650267982454062362432305660254162360619046092308754888688868571520809255423598713089101357698974067321543547521216921333998392592837269787844006368263217288481235189355359714998343676423089721598259267544133213471557775943650232689092551783938278935942748647860530402028676399221964407608473926525374207864735981620965410711981024919358448710058640093985578115454566282508671978991226703951
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock088_checks : RobinPrimeProductBlockChecks robinPrimeBlock088 := by
  decide +kernel
def robinPrimeBlock089 : RobinPrimeProductBlock where
  start := 57138
  count := 206
  numerator := 66026345384553603318636960889111051676314522476746250812982363708069515068704498383669915175574187405881384588533923744337037805434120712401207396589894277752446059133581019278055833600000000000000000
  denominator := 66002121655920817325836669577789450205284635587154692719486803571965761529986082784467747748864814172603544011078003596151166353092813663655594354052853900507435875723437933796640337617223680000000000
  baseProduct := 8125659715242605464236695661134736665872732305732891137933097500318991799411677132786616770789556979
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock089_checks : RobinPrimeProductBlockChecks robinPrimeBlock089 := by
  decide +kernel
def robinPrimeBlock090 : RobinPrimeProductBlock where
  start := 57344
  count := 1024
  numerator := 21298607508964410868986670991427080858770680303556029831576713711772234294054559118956640012330147281901549843098182125624587382250487789301675320885780659054919425077383817740518568741544915279991480967702942164808317915312840381282553850162378756430327378490961747391410642263667333587705318626430633349592742823492083053695150342041373131378921618689181870026198352563287088526404474280688535019186845040082109555768336164148709104892829329203517838633011899342129059863408019748991743650469646834167617684515609828560520118775418430053042342274931502954895669659711726269172480199733263442560032677651292757863973550633843249881763583252433965064686556278420793615513748203717085175199800750976293281020074961931146312558809120471711293650899623181673284189679588674944057372014252105482908705600327744314228905945961936668258498753698201600000000000000000000000000000000000000000000000000000
  denominator := 21264034025653715493328584477379459611705988035454047789664821041535285078893504933851334770885200818437001420708151428420165383323609751888941265131600133080981229839018217051051189195341956540128702633898802202779655522175924448441590811955605090072438336266394197663041024381522057516944061260053584256635232706597992544950298035582180787860503969375799732758299291946932536400284198573018568771194609395924300081337085379769986286789914075805677314098956813223729247621689921128872051439058365512540736607874680794947292640179588298469205733921893160888266912350346523882294618266649313743065459364063633458307971560445367057036435391075041295502674558982542290453427298968242507954569332259514015342755835709450986507743633250923194207327665716275875398958931016304662971707538946409795391693504211738107094038563897653923350693699217156015757411566252021773833863168000000000000000000000000
  baseProduct := 4615041506531165112523038783418494775670435045319521719001775533205595862644841907259377782035960409193294476348251826494966808472888216048803652068095444759841247845076827594678446288991937037401281051065148836481132726892560789575330362068580723179199948286012964422435315522431486433104851937063448590664991533987042838092311951295208581384129942817849362069326234339872087378017708638198353455798315930558575836271111130103053243609933533762311
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock090_checks : RobinPrimeProductBlockChecks robinPrimeBlock090 := by
  decide +kernel
def robinPrimeBlock091 : RobinPrimeProductBlock where
  start := 58368
  count := 1024
  numerator := 2012479184353654968158319839448392050439496931800871045654699794835366116225166278686225396638282441889599001512735185366102606336997319984843410234632094561281239819610856520426693311959452677440355490513942474336492273211256640479974074977772800950195054627048907635627274570157321711095393366004334352577267703740550142247485343407519979671334909176911695772493063571697881133713997571092935944133969295223347027883454526455305807923608346787745108494656074467661306132055266131304493551801316296949652454234124222458713695012015372481374784012293443109948448183358141673499261421754972995353841278120541930129197281809539860481057856368548876595320672909689850432195180499371034743533914430619291187457525810287110860338139891738822324192787437539408929363516079437963135714483498089452322994395676271125732680512186577975865399403899698095463596032000000000000000000000000000000000000000000000000000000
  denominator := 2009235137635743248611173121908161240959064697546825559902764798821498706570959380331470172517018619269575569941803297779077481725628982576083138477287673587311792342850812929059417500871713453178040532454558287581256250368347845039724147400813501945254917757708083509996347433823742996991203242959070288549124968814060134620963920096588376194377290939426825050578209674151022606096983805601657800773620852189437253942649243743910023613676826245655096785791408766129181084147134395236614058340528471630053975618177272953487878399300723476866896527488329300111813068001095741691330551509074823949198943640324035658982899219538687368547022283538797430300674469482293363581305262731175623328088621091407628769888584466036049248065128670315065517737895028284313663049757034591038347569332815192289678545235316259326257695073826228730890027932166580729388775405797232560630074756300800000000000000000000000000000
  baseProduct := 1418618778773941080230887103579861729640040782848176946153780811011419728971624476059594343677697027637689462352385778831224668032457258902568212955664630669320303390399608808195654863753909307329824985488931729214098535945267186187139911914978915878328623772312436370724385460326938454517805558105553370146923218799947848678489256603372336611705757730655395688589079152874600820829383921432809577749235647485540370976813797629421440255337156868622394027
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock091_checks : RobinPrimeProductBlockChecks robinPrimeBlock091 := by
  decide +kernel
def robinPrimeBlock092 : RobinPrimeProductBlock where
  start := 59392
  count := 1024
  numerator := 292740347027379398351482140403397720851932190505442739388604352766295243488174794380650889517599317385082749524608684118871823352078197087352189941870451470660091792033289740868859409657966588207051798412822075525361269209445327380505558747720704588340152601759137145495168354612524440782821008499541552193600070633459947682195200902480680921344780730967555570376927632664420077583156400032793896384246968484430434305050072285965890983671886795051639347524883841552339999143866085147178848505252021057343337518262608755781277583269151058677589371991066077496774113345519311563736752774163652003470294526403764973877881708394152604105892732961316939366949747385859244836190648560134742200539114048734480252876795570472145592958709017051872201494624586159389308204434223647657991944329454411684429030127543220713816064000000000000000000000000000000000000000000000000000000
  denominator := 292295810300305149551368388422620878333201477796109870478671875436184678066606361793461902459302595296028966525076557113967124815154349417722864053798416766117482919410919120857235343228197163102883305610565766988686518953542795896838147944881008634237262346769454774098731044337725240593591385983536163295814767842104323414685102452574356791955179208302996013104125073930018949656811000068545591375437928548572725602831990249466529610175426572895768384158447797792322359659069538342877290903141043077184573744776985218889063302820146601931293963996996320722213621604164327944241179375539167653964250493707237955466265739494105804496368485631455981844218167960292915646568170304890317755284296367937676052825615629303949807300957857459833260298585426290027578930839887552995310524158714502771248456874317090853049728302406991036310845872773529600000000000000000000000000
  baseProduct := 541054853464094539097841892572571300911734826425791044292432315839877945515241815131716718645611026662313435582949054750610779232153770245476699899275126206605996702056677201071931112337246456048275798045615055615082593337424454195596011157040796958227500730075885593006764209100157944048884864664796163312142497496747829975620246004104911851865102519144912841020956627052241945571411050567529208083262457832669259489473522308242310899
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock092_checks : RobinPrimeProductBlockChecks robinPrimeBlock092 := by
  decide +kernel
def robinPrimeBlock093 : RobinPrimeProductBlock where
  start := 60416
  count := 1024
  numerator := 2526081763177497127901698727902577839795920903936187684581624721837357893819200857032789105533131929465533463394171968352065347970958699408485864975294858108920539743871807147899533039275124540986282668032797072292184651454722176579188310812187288791149991201995084428346446936956864158338887816363652150200224489524332408205276735327502594087620326970782719049203751737342860555181126026215355721512034756520224717817144860181523793438345335315850770654602032157025160675807465949737953954182077436985218713046034066178652212383994789626954431927415162179722171204289072816101760886772213842788909597323355203340702905541460552903078976267081051924182264101436039442138986409683961819440601330506383621322814770941523746385991702979077236772114212096047054848000000000000000000000000000000000000000000000000000000
  denominator := 2522559317380442895371198816518649448148034588963439334230106625645803338122235434468474448566692157234174147731814802293245460821705641859580385869229692497197897348231961836687278096395117713695612965299409105028256416811496583333003247625581722550597303333703486315935602666295676229169791216838014184794614955332454094158401805585824518779462398550753275597182341184492899933738833172069514598040088366462376393106871466899859921607792637406466311685588610564078904334300079294052077216273155651934275322240419236691692761861430132807033331418111331695960754425604860926039016375302837646418272443794736520177048290475068290582112272992916883005349079760322445556759829052120305259798288433225748215583506647502930927845339726590937392944285453931099691008671621360507400180308377600000000000000000000000000000
  baseProduct := 50260141474595617721082375097861874816585432727370601414181004437104927040367996745850263130365114234147525723472398568254367003938614362267141284098447204646611777231662577052648886581542214187136369092194192457812192721145997459658153000752579361657774475667975232549351739932576738600648242237987042393789182467009028073370344319374720067353372009300294152326196203323545437681791600999457925257644611177
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock093_checks : RobinPrimeProductBlockChecks robinPrimeBlock093 := by
  decide +kernel
def robinPrimeBlock094 : RobinPrimeProductBlock where
  start := 61440
  count := 1024
  numerator := 126765640026120025491778165513345901949909492621953679938400142240735498229806585853844169862857768823639178355510505249741522822255795421504260590441922108022197120109777331664631141772259047424751904755588271137770851934017959147873397389323587902724508048677032658388613587748327294175842507655624735847210457550407064781617635954026273461924819047387448677169041609152565056476761636840134608720778050277070945266876069735609808147232545457075385587184886495749342660928410809514750333872947054594757186061936098608630327037520030498865430563137875738750766747644275335616647901921110949598781456529667721047787613464544897376790874943144746805231681743299453975140664114516792467521627798737575545312072794809051965041668553335980542071516924016863556276775341416187881364011316008137778258816783100722231852966871040000000000000000000000000000000000000000000000000000
  denominator := 126579452588812916943464899563324229413992004793720294872908909493823489963760958830534419785018298216072711535542671269076217930467450250147851403281346918349288746759504481750364571514123626440514444765552502934577366361764292193008853374729492226808179109664694690092863255471952558709679249093973988013815254818650750946192947602580987280523590162890551719031363046295741547476408019777138424481583801767313506250762146427992237687606703458479528210256340124324028448615204624742533580919649769851304468054239356436611735784115616225557892758271517087578199343509734369052247799919796514261506138682500406263277986666554937302660600390405571374477652382124508312327243323412835749443540569858400309581979955631194159217188372558802401304273083213498479666446428487998580959590530520606355376178621325849629260253674200183769661572204462080000000000000000000000000000000
  baseProduct := 11259024959371352996136221341695637526423234837959226750588013739526765410208419575197978218298535601224661877574541223317629341631758460213259960449940765223384007609681728254008828712838109583296778774440377098690781582096085122063320866055656047016529325342786554272552681880695966035118764300443788560848290373086012459584436209571327590941903704024560543843917072983561544279619607835782922176651469771969209690307737340643752287379
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock094_checks : RobinPrimeProductBlockChecks robinPrimeBlock094 := by
  decide +kernel
def robinPrimeBlock095 : RobinPrimeProductBlock where
  start := 62464
  count := 1024
  numerator := 44872616303133616489940951689516299165768306227094184064787957345002276763000121809295658825945553097442552181737274471273655358227325758610133172507054255686956776884064645173242067500981599661156284372205788409268432413910567458131866809047620929225351488695620531661244451330093452985092724691343789191399556874221025236294312465461238351880261467079897454184548019895884605198034925157512931682213969086087676990875877159791180430983819558417199989194121295242914451478685259793365957242808564007472761351892750807431376017918210144440839056462067335831824381161866662707688097351887161941295208218237001785295053904888707194777445401047104955187588344646856118732934320910419474638766232092464308072870082982647190439250166964445558783836097562085688080335460296434783804639877976863108615172050556781793957350096360574970593961574400000000000000000000000000000000000000000000000000000000
  denominator := 44806403583061296315007416563254652384618342360797598407360514847271574013949739781994502190816983711813136498121308888740625780438007378652968056280899132766870650547227292133314834501503570893672546571106792586517346109547455716633200526377509909782263759770509744283294315352932246439896226524396747698225403138869483870238825012796706468584755055199767335692614773620739661196475914629821529460649156637626513190558868092699225952357499864400528406852746067982126216600981278830809934182196056317315005486620032168129223858171421060583858293344980759377063720993643968219562049746170150144267771877298180449528832515058444651205158991918860945285901831775630257716618791143771427018782623231467946173475360162527609336992989347668636687022719551492038514125636661401687519162572796562495902047149492590370724137954168648045913870508990927303724384078455111680000000000000000000000000000000
  baseProduct := 211831577804827921652146153398020937700125137648700822593014230167436478446200402404634072603691017976504343721395986099665274295362707833602518977759825752805765932029161924721718700831275689897533701398139104426493077294283692231742648618786669591906952083132237066480920870439482027778000507833888451467636485016951126724899177527932682024208704575327453609740392745584678681532936970609001610258624381722080047454298587079915673059988440998197
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock095_checks : RobinPrimeProductBlockChecks robinPrimeBlock095 := by
  decide +kernel
end Robin1984
end S_22

section S_23
namespace Robin1984
def robinPrimeBlock096 : RobinPrimeProductBlock where
  start := 63488
  count := 244
  numerator := 100151555154478380541300519370096818427903255217682827367112813053782021855230233325299960839840776664512457725403466707963527652795653547980877350512112508959847953177733491256536392604136412604829491853734941909170505946769216682459032369418469376000000000000000000000
  denominator := 100107486090454626764818000360098743167017693707098603971434834486774890071981607915958030799181059276023687379424821393586566379055240200863614304280933930599765362837218360059867173941888564190304674734388470740814520153164880743848922551591503146968876287262720000000
  baseProduct := 316467306127104069715957264217695594821340673564087896766131516988880062965779064837956833691921949428788845295942958974582067585365159
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock096_checks : RobinPrimeProductBlockChecks robinPrimeBlock096 := by
  decide +kernel
def robinPrimeBlock097 : RobinPrimeProductBlock where
  start := 63732
  count := 780
  numerator := 113009617453278193465787888575443594985083412624760699197677926242214685509515226003970162385123271680689950185242378399071217931532443144148862171679588714617391746788013552655806474953620074109373958051942815931401576439535186401688787360860299916230967938211183783347791855137781522628892681309589606254559602602501590689572875608210532270052651331644156602868480432855284685916726060923566169787204179375593703342404532382053561259023644981355444494682702157856546530381081400379447182690620324051893164147019091600378341393623080618111337761604535469473792000000000000000000000000000000000000
  denominator := 112900368697170081377750229967425627491960626744650916479794434907090981073350483108885119727405961573782405069611821255173929808457467089417947843086430247513046187311960296397829757579630575766261762711415285543380880976852790584143019548019680950932527678325415759625378338932514009187309632561548653742540391438417382823995479361959018966096264655921483101186909732839996017264757231300585678115271551510341826789637031007406691443511359188007884029293135498928226005005377165648443452193359876898567903583198106017971951798586109793437218915411282233591373768761288030368563200000000000000000
  baseProduct := 10630598250259062478691374930042671316065244126207208049459616339798911206690296475610080627962878821284868548300196068790654478445491623150365589805124271522352245318725739460758120156696722220835923176046661081722910408905777322569165162964370260310526205203521434610764620064459005975262412379873
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock097_checks : RobinPrimeProductBlockChecks robinPrimeBlock097 := by
  decide +kernel
def robinPrimeBlock098 : RobinPrimeProductBlock where
  start := 64512
  count := 1024
  numerator := 53336535653881028625038118693502685666540122438536923102245716651382923940945753082744895997394814585062275988253223112395327043348316816248758601049220084240547111657287277092704933070781034935023107276701750494752645319176982960014603105299903242692313203532980673847667682929346669231797447672125381660327465452383300262894526428786818827567711979968872231675700141475573723483333212591154848138024731915981299732165072173829408801233412513746646203106066083449644814228352228629796070806436939189269483043468651452779246559550107594575367226593155100574780747805319109963442067358266118914144222404103799566577507743262417944088925001347869538001356433595427372116914530328595406456950175470322563394244051557288390044411289078297851508274152201449892130305252025714982497867286016314728145397643489574912000000000000000000000000000000000000000000000000
  denominator := 53263582293307830950100076852714022599476759178670673803758890625766459917207483938898793764045611595312853779815621333124927785784447810563581468660248664423142343594498821638093033014600205592339530174585219872933294289085547291064420420287260770823367204007231011582477670503300756247412454540177656007147066186716653511285953608539461149673147654213167417742698565001002972664967602981390952441277390658676922508295697149217061593017202105819666248733797545852896494243393967933572296972373164905099508344960561183862433594987603105186656510637436232316710437897649631316516550237282895466287105333933830430896854901772546736055994648217131974616357182283286596644267367776639110929129452604333525607536428850239545064801610723855500798486686801338519090759961752694149919332954768082707301545714769637973684461547151020517228544000000000000000000000000
  baseProduct := 230947043229907131917743185721329502403396420690726385110496845710286243022791443767247460681805395998474723984200682595185850575234032945824185146403027913869739233386505856606411034418618653049984003912151628449765570776448660984682377026747216694283733535002959783077434902567880710399479146181514968221074324151842998738404217805505110181491894343247810064203496438191702745982216550616377760177988130997655501870130392833841
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock098_checks : RobinPrimeProductBlockChecks robinPrimeBlock098 := by
  decide +kernel
def robinPrimeBlock099 : RobinPrimeProductBlock where
  start := 65536
  count := 1024
  numerator := 1214256341323324498649266180123895516398298918327741104663436783169697942561038444303771310802019869078835972028205379380864715034616220469736558212961294441348686321096920210910084720200918154915943212386386046368405967028582431290984343038979562204648464112545752331993648710529451502313052209337062272808173674580433782958552493118765064619514587395066924366195941858343976613521640157455309910785432499054021222657219681227124333128332777406102776963020171024376149747264299677438326814974307499010707702618888399095940252753144738802811901500030973966174068099707765734180160422889646433427551952918808176018218442646251132187229588940839863726755226654346634768174865259025308331292129725606909487847756579567918761573566265343642948542119472354117694514253516800296605363230026337402677955989493750814796718514538224525276468907924343540940800000000000000000000000000000000000000000000000000000000000
  denominator := 1212528382986578808094098997261007454533206579633811521682679981345760070848287521897205404294944937111208665311331777509666560272212101750380598008267464698248144891674315475315316862773782668314560233439028771216062007297500890491001407211535207158015359828166413686234317372121710745898355164187031301738205185675008954835806844887291349727425555908277312881278581726180955599630702997105332206542410496060613803566925109753284247217266832093398987207017586617484490804653379144912255927543855848511547754414873366057111322802158198040832068862815391455124242802588389989435586618706115608655454362228668807181586941949315416918871171162192166121887173956602694177512127750901795429092643622813877241780187776527381719025861253814325339408133374109198397031419535879290255643474246441430776664207104383079445954367880699463559658718840338646676543391895084507045972593239654400000000000000000000000000000
  baseProduct := 1101933014080720233667161612608692014422905358170107108703765908633683255544269236973988575094740644017513788653740558429106423699947231814518316723607167738165154555740463716384441057775467753325155901778011465200672319406861911722652421093252313441813044306736586732513017201410486590735039026197502492841836049354570116114188646766348827080949460839543529529884937327146410294285689137390530574191608165957166692135653547230085768389175594667392435217
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock099_checks : RobinPrimeProductBlockChecks robinPrimeBlock099 := by
  decide +kernel
def robinPrimeBlock100 : RobinPrimeProductBlock where
  start := 66560
  count := 1024
  numerator := 10730876541300127337076705578732435347947366004423077418985089926119101069614454719606062309799381515723998384848151740861805720174126424699440266924255034879051398109384453909847468514342879698444166537237410666843171467470169651594370674333786410867796959191204103181422871603529817235883574542314318372793086309467918529045184162533503190641415660307030253546822296855481481163159224383141601088363006659012950463184548151996417789935389868727984109551793445366045339803326041549716161902306349264582662820750804356505551351157771183249361388501483512177955236684892341380652250290701100947237796724287660259363830767525401424543025284476119392437183636538720732325748860259679126040864672538658779045060259706117196510939001888061415884240346193459019287295529712040235452650831040557742380360465424795412618831695527458757418486004729463429867752231705348009395563656554479616000000000000000000000000000000000000000000000000000000000000000000
  denominator := 10715214142040139671503691051062097935829804402094810026024657033331976807871121788853741878693874862697952409914766454030223418656038332120122409889729686242960588102059410280747434505197360468745621591542201308038567735290008435995021734918241998236767612254461806956172145072558374527342700587750399885875048184752642591271758792435720943552521878576660538097364602951698884454110245652392454228090932484299120054119088332856425807782460746764132307428784814546261515848491001893534576750053429702177518342916995414135366287492885465001799633444062208249870611040191906258551903049149600219439753548065982566851394813599026745069154269255127489587538185681638486443448223907464615169747553854910680164326783150663738374544085436941187108186682729420269523903835040697863383089017666020122440263658591443544921388246547849620835248952235947856892244647356526279379700364390385996294059789511817051608426261210202112000000000000000000000000000000
  baseProduct := 103589945336973903023884885917916642794488518971029986939039354882223315789345609138425626120915848052670463492388876876728790280288291697874249624426087628183795133475819054577366292636221032608734373676690708217979719967272700394153891921630649845148066350605383095416397537609456816183941126946006244890922130117179306119767367933406300452499118154521514026212947310066071127915812810160855048159197480167433286499319711239830591518550606411538366259768876899451925681541
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock100_checks : RobinPrimeProductBlockChecks robinPrimeBlock100 := by
  decide +kernel
def robinPrimeBlock101 : RobinPrimeProductBlock where
  start := 67584
  count := 1024
  numerator := 1906854307498573619183431963760831613808577028873026605668407060438056692673525934900310425222627712409870773281901609555715321665073864019692027567734164710354151263314591836138278296199101106558582030506283442079160323159434055308169601254346201656397190670042506090125970222349956041073022761310297689449932082893727805034936977438809533095650531714044372497470372162163083125086719649871257009205836604701482363474267205607444350250902239006761853565680669160984374713854020600755389803750242860482932876868130721384583755869378089956669073971445747082091998752987384360995223377049561964101396286202303452562218806022079435344426693685472606080732070713372867872676202869047202947710769800604604362294361825475237853617509024092549542137615243952535681057292917145600000000000000000000000000000000000000000000000000000000000000
  denominator := 1904447078061342378932318660163143524992030059635599075949540916648016026185183573884265411139018499894525122234097984204133443176858076346101663140890443822467109246116233939070853090422311554914912393686200722976437661812796453859686276408970498934790070613281123810321533765875402672325009289332585637521929199998106822756521205136849339535505106587480509654405837623884962940256402921875120450445176832756763505753694801790172484374770198676769521277362904735897076894559790608531715641345434225035301102518206766333226641893342154312089782920707869782860868753198555968225854709790558153653904109914412217482118210732414198435134069666929920290496952235745938682949118393494354706904775118412024781168805564552265023122836712651122180359152078935060176570878814170025029462701393366633519513600000000000000000000000000000000000
  baseProduct := 43667543357516134720505501207452721267623885404847381851093620147622615344132853884514899151930018805577859577913894864777643196371187141765592959311636567178302569214885550253367967947532149760084941431487695129663535068565075772562240749122004032091032321509367420277679976078068353484617118311688540816765386117299586577183840808822864970107651654466858704996522536307461100449882644600920270301820061236322463193
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock101_checks : RobinPrimeProductBlockChecks robinPrimeBlock101 := by
  decide +kernel
def robinPrimeBlock102 : RobinPrimeProductBlock where
  start := 68608
  count := 1024
  numerator := 24389302268706490125731336282935848438260441669952518989847603100605119187740749477314221100929819218014575583721180694022983636834962730809601746488370685055531903195634011105393710358534495853799123876585010306288823319153419889798228583597356845431057193449889307071428146034834925361737646345566273251908508511085274901355136102483503252793454989295549004825355712543795023216891201879124377898217253321043115699769367124041403506554917781404345546501191429750258174197907215774945885855896096280374931609119456147778180566338879633643592371986577887396447184348103991521929553943236400934688526325585886657363106801033644609481576492250279331469383447337763014207868607623061077119499537629145892374403223254138757278649824007832293521073538175032043814082300663162774487040000000000000000000000000000000000000000000000000000000
  denominator := 24358965614283256188904146226446325095512807832999054363343722136637279163427941542626618476427748304463929782048763170377309919313603590650972532696284085192095384537346763447457563651060782635294630392564923970555862744729592375683352530999460534964004243904659082705135388198548977713517825857773777845941846436799605437549093218366750146636620192490063744149827515327698188355902458243711029219661793595745242805694214212928466222050152387805495247867972434304060290076808514798315466451522173137970118124644293594877955576561601604847523503931862079829436138979479894729011357034804723738880695061102354491707640247248970688137061383600479448705690467675056067847843972024703802085694656018259054259506253076422150993295238640891442305869408265040369644468004636276703663199892523488385899248791106617344000000000000000000000000
  baseProduct := 156170748567192787015679377205673498018619489971951000551321317350299436742858524946575825928159867065724490559162796023175510779198088674138169271209686217115482166591173012311577531102413618203713849766049323688239101368538299802641974369823403530301905392529140057987877371370687034152071219454470286030597112091263468200405519664755547807743187635210147235909992037878420366520055190644894639740826316098599358741
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock102_checks : RobinPrimeProductBlockChecks robinPrimeBlock102 := by
  decide +kernel
def robinPrimeBlock103 : RobinPrimeProductBlock where
  start := 69632
  count := 1024
  numerator := 23462881037001744942983270072343742512105721544515203172851626676056566014874691674035096516207575159484847387606766115853792914606105047434372175981933145859149863187653500971987570278642315800241216851889047003526298679807708365571641179420109638428543837952095432351592279080285590544621299563281102425534491198795948043731409087733582766549584054615073723255860858998404051754244084981980577517657643629892521449418378970712480871031268906982549688149373140162092674448417296609992508748566027762822652503218651953825789011082182000435856126785847558588189471244439149062684826487526644475946330099734855235924200717353045519092763571817092040974848432500719593887384651455001857877742821800234023402193141477980846158677691638605796531661770790220720364307043092666125211891924658315735414180794152007448097005073639405938278400000000000000000000000000000000000000000000000000000000000000000000000
  denominator := 23431799706538822370752194166487413379707155157122615434694149722529452095430360977986631573650268255748486866050110740908741735235147808317175794167034724577892904859324044615988724310179606456127419292749783306892456840421895603484007324984458406373031996481389954681633600092798607742081673267487404050349159022484723023122178408563981564990343571839822857481664903101707026870580303939495432526972315189884955603113567087528156582277919879335027866249109764636453376123366465216006169437207561680717806604147355276207732901346030594431590153557031020653185129147648418989261350777743158659776386983653517196751613746574738865977369222124132256653412382777339749623618548258463330855972897617727367284384419600073969375103075416138651512752702917334067761961148772383601892784914649512262511107382516886742960433930542733397766443021252074197126737621856110929510400000000000000000000000000000000000
  baseProduct := 4843849861456110250400938027411043349911151448472925937497998837865221694900773822037540324580988793222239409559916503477756406625963111335010320795219017952743377264623354274135400448162267775027869320114373163912281967232511551832481235561543626447639319581524613243084306487043922790009726630641716697834974582089301019472580060781648083488867713845804366847196761341567250999298416154575893514740647042587571767209525719603607928077384456486783377
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock103_checks : RobinPrimeProductBlockChecks robinPrimeBlock103 := by
  decide +kernel
end Robin1984
end S_23

section S_24
namespace Robin1984
def robinPrimeBlock104 : RobinPrimeProductBlock where
  start := 70656
  count := 194
  numerator := 31059378815049261166136252100015455884952016469660154276989567796329326188226926131802745178234205917614928739206165372256673435817724608512000000
  denominator := 31052794731237544418230390214562503941075441560042207030828871282179457543462546664654401622037826775506939716049837082858959974806694359665213440
  baseProduct := 5573094195159301989389050795209219452063699298248616131099583109157281969
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinPrimeBlock104_checks : RobinPrimeProductBlockChecks robinPrimeBlock104 := by
  decide +kernel
end Robin1984
end S_24

section S_25

namespace Rat
def logSeriesLower (q : Rat) (N : Nat) : Rat :=
  2 * Finset.sum (Finset.range N)
    (fun i => ((q - 1) / (q + 1)) ^ (2 * i + 1) / (2 * i + 1 : Nat))
def logSeriesUpper (q : Rat) (N : Nat) : Rat :=
  logSeriesLower q N +
    2 * ((q - 1) / (q + 1)) ^ (2 * N + 1) /
      (1 - ((q - 1) / (q + 1)) ^ 2)
theorem logSeriesLower_le_log {q : Rat} (hq : 1 ≤ q) (N : Nat) :
    (logSeriesLower q N : Real) ≤ Real.log (q : Real) := by
  have hqR : (1 : Real) ≤ q := by exact_mod_cast hq
  have hDen : (0 : Real) < (q : Real) + 1 := by linarith
  have hz0 : (0 : Real) ≤ ((q : Real) - 1) / ((q : Real) + 1) :=
    div_nonneg (by linarith) hDen.le
  have hz1 : ((q : Real) - 1) / ((q : Real) + 1) < 1 := by
    apply (div_lt_one hDen).mpr
    linarith
  have hRatio :
      (1 + ((q : Real) - 1) / ((q : Real) + 1)) /
        (1 - ((q : Real) - 1) / ((q : Real) + 1)) = (q : Real) := by
    field_simp
    ring
  have h := Real.sum_range_le_log_div hz0 hz1 N
  rw [hRatio] at h
  unfold logSeriesLower
  push_cast
  linarith
theorem log_le_logSeriesUpper {q : Rat} (hq : 1 ≤ q) (N : Nat) :
    Real.log (q : Real) ≤ (logSeriesUpper q N : Real) := by
  have hqR : (1 : Real) ≤ q := by exact_mod_cast hq
  have hDen : (0 : Real) < (q : Real) + 1 := by linarith
  have hz0 : (0 : Real) ≤ ((q : Real) - 1) / ((q : Real) + 1) :=
    div_nonneg (by linarith) hDen.le
  have hz1 : ((q : Real) - 1) / ((q : Real) + 1) < 1 := by
    apply (div_lt_one hDen).mpr
    linarith
  have hRatio :
      (1 + ((q : Real) - 1) / ((q : Real) + 1)) /
        (1 - ((q : Real) - 1) / ((q : Real) + 1)) = (q : Real) := by
    field_simp
    ring
  have h := Real.log_div_le_sum_range_add hz0 hz1 N
  rw [hRatio] at h
  unfold logSeriesUpper logSeriesLower
  push_cast
  rw [mul_div_assoc]
  linarith
end Rat
end S_25

section S_26
namespace Robin1984
abbrev robinLogLower : Rat -> Nat -> Rat := Rat.logSeriesLower
abbrev robinLogUpper : Rat -> Nat -> Rat := Rat.logSeriesUpper
theorem robinLogLower_le_log {q : Rat} (hq : 1 <= q) (N : Nat) :
    (robinLogLower q N : Real) <= Real.log (q : Real) :=
  Rat.logSeriesLower_le_log hq N
theorem log_le_robinLogUpper {q : Rat} (hq : 1 <= q) (N : Nat) :
    Real.log (q : Real) <= (robinLogUpper q N : Real) :=
  Rat.log_le_logSeriesUpper hq N
theorem robin_log_two_precise_bounds :
    And ((693147180559945309 / 1000000000000000000 : Real) <= Real.log 2)
      (Real.log 2 <= (693147180559945310 / 1000000000000000000 : Real)) := by
  have hLow := robinLogLower_le_log (q := 2) (by norm_num) 20
  have hHigh := log_le_robinLogUpper (q := 2) (by norm_num) 20
  norm_num [robinLogLower, robinLogUpper, Rat.logSeriesLower,
    Rat.logSeriesUpper, Finset.sum_range_succ] at hLow hHigh
  constructor <;> linarith
theorem robin_log_bounds_of_dyadic_bracket
    {x : Real} {q r : Rat} (k N : Nat)
    (hq : 1 <= q) (hr : 1 <= r)
    (hLower : (2 : Real)^k * (q : Real) <= x)
    (hUpper : x <= (2 : Real)^k * (r : Real)) :
    And
      ((k : Real) * (693147180559945309 / 1000000000000000000) +
        (robinLogLower q N : Real) <= Real.log x)
      (Real.log x <=
        (k : Real) * (693147180559945310 / 1000000000000000000) +
          (robinLogUpper r N : Real)) := by
  have hqR : (0 : Real) < (q : Real) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : Rat) < 1) hq)
  have hrR : (0 : Real) < (r : Real) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : Rat) < 1) hr)
  have hBase : (0 : Real) < (2 : Real)^k := pow_pos (by norm_num) k
  have hx : 0 < x := (mul_pos hBase hqR).trans_le hLower
  have hL := Real.log_le_log (mul_pos hBase hqR) hLower
  have hU := Real.log_le_log hx hUpper
  rw [Real.log_mul hBase.ne' hqR.ne', Real.log_pow] at hL
  rw [Real.log_mul hBase.ne' hrR.ne', Real.log_pow] at hU
  have hTwoL := mul_le_mul_of_nonneg_left robin_log_two_precise_bounds.1
    (Nat.cast_nonneg k : (0 : Real) <= k)
  have hTwoU := mul_le_mul_of_nonneg_left robin_log_two_precise_bounds.2
    (Nat.cast_nonneg k : (0 : Real) <= k)
  constructor <;>
    linarith [robinLogLower_le_log hq N, log_le_robinLogUpper hr N]
end Robin1984
end S_26

section S_27
namespace Robin1984
open Filter Topology
theorem robin_log_step_trapezoid {x : Real} (hx : 0 < x) :
    Real.log (x + 1) - Real.log x <= (1 / x + 1 / (x + 1)) / 2 := by
  have hz0 : (0 : Real) <= 1 / (2 * x + 1) := by positivity
  have hz1 : 1 / (2 * x + 1) < (1 : Real) := by
    apply (div_lt_one (by positivity)).mpr
    linarith
  have h := Real.log_div_le_sum_range_add hz0 hz1 0
  simp only [Finset.range_zero, Finset.sum_empty, Nat.mul_zero,
    pow_one, zero_add] at h
  have hRatio : (1 + 1 / (2 * x + 1)) / (1 - 1 / (2 * x + 1)) = (x + 1) / x := by
    field_simp
    ring
  have hTail : 2 * (1 / (2 * x + 1) / (1 - (1 / (2 * x + 1))^2)) =
      (1 / x + 1 / (x + 1)) / 2 := by
    have hDen : 1 - (1 / (2 * x + 1))^2 = 4 * x * (x + 1) / (2 * x + 1)^2 := by
      field_simp
      ring
    rw [hDen]
    field_simp
    ring
  rw [hRatio, Real.log_div (by positivity) hx.ne'] at h
  linarith
noncomputable def robinEulerLowerSeq (n : Nat) : Real :=
  (harmonic (n + 1) : Real) - Real.log (n + 1 : Real) - 1 / (2 * (n + 1 : Real))
theorem robinEulerLowerSeq_monotone : Monotone robinEulerLowerSeq := by
  apply monotone_nat_of_le_succ
  intro n
  have h := robin_log_step_trapezoid (x := (n : Real) + 1) (by positivity)
  unfold robinEulerLowerSeq
  rw [harmonic_succ (n + 1)]
  push_cast
  have hHalf1 : 1 / (2 * ((n : Real) + 1)) = (1 / ((n : Real) + 1)) / 2 := by field_simp
  have hHalf2 : 1 / (2 * ((n : Real) + 1 + 1)) = (1 / ((n : Real) + 1 + 1)) / 2 := by field_simp
  rw [hHalf1, hHalf2]
  simp only [one_div] at h
  simp only [one_div]
  linarith
theorem robinEulerLowerSeq_tendsto :
    Tendsto robinEulerLowerSeq atTop (nhds Real.eulerMascheroniConstant) := by
  have hMain := (tendsto_add_atTop_iff_nat 1).2 Real.tendsto_harmonic_sub_log
  have hInv : Tendsto (fun n : Nat => (1 : Real) / ((n : Real) + 1)) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hTail := hInv.div_const 2
  have h := hMain.sub hTail
  simp only [zero_div, sub_zero] at h
  convert h using 1
  ext n
  simp only [robinEulerLowerSeq, Nat.cast_add, Nat.cast_one]
  congr 1
  field_simp
theorem robinEulerLowerSeq_le (n : Nat) :
    robinEulerLowerSeq n <= Real.eulerMascheroniConstant :=
  robinEulerLowerSeq_monotone.ge_of_tendsto robinEulerLowerSeq_tendsto n
theorem robin_euler_constant_lower :
    (57721 / 100000 : Real) <= Real.eulerMascheroniConstant := by
  have h := robinEulerLowerSeq_le 255
  have hLog : Real.log (256 : Real) = 8 * Real.log 2 := by
    rw [show (256 : Real) = 2^8 by norm_num, Real.log_pow]
    norm_num
  unfold robinEulerLowerSeq at h
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat] at h
  rw [hLog] at h
  have hHarm : (61243449 / 10000000 : Real) <= (harmonic 256 : Real) := by
    norm_num [harmonic]
  linarith [robin_log_two_precise_bounds.2]
end Robin1984
end S_27

section S_28
namespace Robin1984
def robinLogScaledLower (q : Rat) (k N : Nat) : Rat :=
  (k : Rat) * (693147180559945309 / 1000000000000000000) +
    robinLogLower (q / 2^k) N
def robinLogScaledUpper (q : Rat) (k N : Nat) : Rat :=
  (k : Rat) * (693147180559945310 / 1000000000000000000) +
    robinLogUpper (q / 2^k) N
theorem robin_log_scaled_bounds {q : Rat} (k N : Nat) (hq : (2 : Rat)^k <= q) :
    And ((robinLogScaledLower q k N : Real) <= Real.log (q : Real))
      (Real.log (q : Real) <= (robinLogScaledUpper q k N : Real)) := by
  have hp : (0 : Rat) < (2 : Rat)^k := pow_pos (by norm_num) k
  have hz : (1 : Rat) <= q / 2^k := by
    have h := div_le_div_of_nonneg_right hq hp.le
    simpa only [div_self hp.ne'] using h
  have hEq : (2 : Real)^k * ((q / 2^k : Rat) : Real) = (q : Real) := by
    push_cast
    field_simp
  have h := robin_log_bounds_of_dyadic_bracket
    (q := q / 2^k) (r := q / 2^k) k N hz hz hEq.le hEq.ge
  simpa only [robinLogScaledLower, robinLogScaledUpper, Rat.cast_add, Rat.cast_mul,
    Rat.cast_natCast, Rat.cast_div, Rat.cast_ofNat] using h
end Robin1984
end S_28

section S_29
namespace Robin1984
def robinLayerGainRatioRat (c j : Nat) : Rat :=
  1 + ((c : Rat) - 1) / ((c : Rat) * ((c : Rat)^j - 1))
theorem robinLayerGainRatioRat_ge_one {c j : Nat} (hc : 2 <= c) (hj : 0 < j) :
    (1 : Rat) <= robinLayerGainRatioRat c j := by
  have hpow : (1 : Rat) < (c : Rat)^j := by
    exact_mod_cast (Nat.one_lt_pow hj.ne' (by omega : 1 < c))
  have hcR : (2 : Rat) <= c := by exact_mod_cast hc
  unfold robinLayerGainRatioRat
  have h : (0 : Rat) <= ((c : Rat) - 1) / ((c : Rat) * ((c : Rat)^j - 1)) :=
    div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  linarith
theorem robinLayerGainRatioRat_cast (c j : Nat) :
    (robinLayerGainRatioRat c j : Real) =
      1 + ((c : Real) - 1) / ((c : Real) * ((c : Real)^j - 1)) := by
  unfold robinLayerGainRatioRat
  push_cast
  rfl
def RobinLayerTopCheck (lambda : Rat) (c j k : Nat) : Prop :=
  And (2 <= c) (And (0 < j) (And (2^k <= c)
    (lambda * robinLogScaledUpper c k 20 <= robinLogLower (robinLayerGainRatioRat c j) 20)))
def RobinLayerNextCheck (lambda : Rat) (c j k : Nat) : Prop :=
  And (2 <= c) (And (0 < j) (And (2^k <= c)
    (robinLogUpper (robinLayerGainRatioRat c j) 20 <= lambda * robinLogScaledLower c k 20)))
instance (lambda : Rat) (c j k : Nat) : Decidable (RobinLayerTopCheck lambda c j k) :=
  inferInstanceAs (Decidable (And _ (And _ (And _ _))))
instance (lambda : Rat) (c j k : Nat) : Decidable (RobinLayerNextCheck lambda c j k) :=
  inferInstanceAs (Decidable (And _ (And _ (And _ _))))
theorem RobinLayerTopCheck.sound {lambda : Rat} {c j k : Nat}
    (hlambda : 0 <= lambda) (h : RobinLayerTopCheck lambda c j k) :
    (lambda : Real) * Real.log c <= Robin1984.FiniteSupport.simplifiedLayerGain c j := by
  have hLog := (robin_log_scaled_bounds (q := (c : Rat)) k 20 (by exact_mod_cast h.2.2.1)).2
  have hGain := robinLogLower_le_log (robinLayerGainRatioRat_ge_one h.1 h.2.1) 20
  have hLam : (0 : Real) <= lambda := by exact_mod_cast hlambda
  have hMul := mul_le_mul_of_nonneg_left hLog hLam
  have hCheck : (lambda : Real) * (robinLogScaledUpper c k 20 : Real) <=
      (robinLogLower (robinLayerGainRatioRat c j) 20 : Real) := by
    exact_mod_cast h.2.2.2
  rw [robinLayerGainRatioRat_cast] at hGain
  exact hMul.trans (hCheck.trans hGain)
theorem RobinLayerNextCheck.sound {lambda : Rat} {c j k : Nat}
    (hlambda : 0 <= lambda) (h : RobinLayerNextCheck lambda c j k) :
    Robin1984.FiniteSupport.simplifiedLayerGain c j <= (lambda : Real) * Real.log c := by
  have hLog := (robin_log_scaled_bounds (q := (c : Rat)) k 20 (by exact_mod_cast h.2.2.1)).1
  have hGain := log_le_robinLogUpper (robinLayerGainRatioRat_ge_one h.1 h.2.1) 20
  have hLam : (0 : Real) <= lambda := by exact_mod_cast hlambda
  have hMul := mul_le_mul_of_nonneg_left hLog hLam
  have hCheck : (robinLogUpper (robinLayerGainRatioRat c j) 20 : Real) <=
      (lambda : Real) * (robinLogScaledLower c k 20 : Real) := by
    exact_mod_cast h.2.2.2
  rw [robinLayerGainRatioRat_cast] at hGain
  exact hGain.trans (hCheck.trans hMul)
def RobinLayerChecks (cuts : List Nat) (lambda : Rat) : Prop :=
  And (0 <= lambda)
    (And (forall i : Fin cuts.length,
      RobinLayerTopCheck lambda cuts[i.val]! (i.val + 1) (Nat.log2 cuts[i.val]!))
    (And (forall i : Fin cuts.length,
      RobinLayerNextCheck lambda (cuts[i.val]! + 1) (i.val + 1) (Nat.log2 (cuts[i.val]! + 1)))
      (RobinLayerNextCheck lambda 2 (cuts.length + 1) 1)))
instance (cuts : List Nat) (lambda : Rat) : Decidable (RobinLayerChecks cuts lambda) :=
  inferInstanceAs (Decidable (And _ (And _ (And _ _))))
theorem RobinLayerChecks.sound {cuts : List Nat} {lambda : Rat}
    (h : RobinLayerChecks cuts lambda) :
    And
      (forall v, Membership.mem (robinLayerBox cuts) v -> 0 <= robinRawEventWeight lambda v)
      (forall e : Robin1984.Event, Not (Membership.mem (robinLayerBox cuts) (e.p, e.j)) ->
        Robin1984.eventReducedWeight lambda e <= 0) := by
  apply robinLayerBox_complete_signs
  . intro i hi _
    exact (h.2.1 (Fin.mk i hi)).sound h.1
  . intro i hi
    have hc : 2 <= cuts[i]! := (h.2.1 (Fin.mk i hi)).1
    rw [max_eq_right (by omega : 2 <= cuts[i]! + 1)]
    exact (h.2.2.1 (Fin.mk i hi)).sound h.1
  . exact h.2.2.2.sound h.1
end Robin1984
end S_29

section S_30
namespace Robin1984
noncomputable section
theorem actualExponentState_lyapunov_pos_iff_nativeRobinInequality
    {n : Nat} (hnCut : 5040 < n) :
    0 < Robin1984.lyapunov (actualExponentState n) <->
      Robin1984.Core.NativeRobinInequality n := by
  have hnPos : 0 < n := Nat.zero_lt_of_lt hnCut
  have hnNe : Not (n = 0) := Nat.ne_of_gt hnPos
  have hAbundancyPos : 0 < abundancy n := abundancy_pos hnPos
  have hBoundPos : 0 < robinBoundRatio n :=
    robinBoundRatio_pos_of_cutoff hnCut
  rw [nativeRobinInequality_iff_abundancy_lt_bound hnPos]
  unfold Robin1984.lyapunov
  rw [actualExponentState_logN_eq_log hnNe,
    actualExponentState_logSigmaOverN_eq_log_abundancy hnNe]
  constructor
  case mp =>
    intro hMargin
    have hLog :
        Real.log (abundancy n) < Real.log (robinBoundRatio n) := by
      rw [log_robinBoundRatio_eq_of_cutoff hnCut]
      linarith
    calc
      abundancy n = Real.exp (Real.log (abundancy n)) :=
        (Real.exp_log hAbundancyPos).symm
      _ < Real.exp (Real.log (robinBoundRatio n)) :=
        Real.exp_lt_exp.mpr hLog
      _ = robinBoundRatio n := Real.exp_log hBoundPos
  case mpr =>
    intro hRobin
    have hLog :
        Real.log (abundancy n) < Real.log (robinBoundRatio n) :=
      Real.log_lt_log hAbundancyPos hRobin
    rw [log_robinBoundRatio_eq_of_cutoff hnCut] at hLog
    linarith
end
end Robin1984
end S_30

section S_31
namespace Robin1984
noncomputable section
theorem nativeRobinInequality_of_tangentCAObjective_ge
    {n q : Nat}
    (hnCut : 5040 < n)
    (hqCut : 5040 < q)
    (hObj :
      caLogObjective (robinFrontierCutoff n) n <=
        caLogObjective (robinFrontierCutoff n) q)
    (hqRobin : Robin1984.Core.NativeRobinInequality q) :
    Robin1984.Core.NativeRobinInequality n := by
  have hnPos : 0 < n := Nat.zero_lt_of_lt hnCut
  have hqPos : 0 < q := Nat.zero_lt_of_lt hqCut
  have hnNe : Not (n = 0) := Nat.ne_of_gt hnPos
  have hqNe : Not (q = 0) := Nat.ne_of_gt hqPos
  have hnLogOne : 1 < Real.log (n : Real) := by
    have hnRealPos : (0 : Real) < (n : Real) := by
      exact_mod_cast hnPos
    rw [Real.lt_log_iff_exp_lt hnRealPos]
    exact lt_trans Real.exp_one_lt_three
      (by exact_mod_cast (by omega : 3 < n))
  have hqLogOne : 1 < Real.log (q : Real) := by
    have hqRealPos : (0 : Real) < (q : Real) := by
      exact_mod_cast hqPos
    rw [Real.lt_log_iff_exp_lt hqRealPos]
    exact lt_trans Real.exp_one_lt_three
      (by exact_mod_cast (by omega : 3 < q))
  have hObjLog := hObj
  rw [caLogObjective_eq_log_abundancy_sub
        (eps := robinFrontierCutoff n) hnPos,
      caLogObjective_eq_log_abundancy_sub
        (eps := robinFrontierCutoff n) hqPos] at hObjLog
  unfold robinFrontierCutoff at hObjLog
  have hTangent :=
    log_log_sub_le_frontier_tangent_global hnLogOne hqLogOne
  have hqMargin : 0 < Robin1984.lyapunov (actualExponentState q) :=
    (actualExponentState_lyapunov_pos_iff_nativeRobinInequality hqCut).2
      hqRobin
  have hnMargin : 0 < Robin1984.lyapunov (actualExponentState n) := by
    unfold Robin1984.lyapunov at hqMargin
    unfold Robin1984.lyapunov
    rw [actualExponentState_logN_eq_log hqNe,
      actualExponentState_logSigmaOverN_eq_log_abundancy hqNe] at hqMargin
    rw [actualExponentState_logN_eq_log hnNe,
      actualExponentState_logSigmaOverN_eq_log_abundancy hnNe]
    linarith
  exact
    (actualExponentState_lyapunov_pos_iff_nativeRobinInequality hnCut).1
      hnMargin
theorem nativeRobinInequality_of_tangent_colossallyAbundant
    {n q : Nat}
    (hnCut : 5040 < n)
    (hqCut : 5040 < q)
    (hCA : IsColossallyAbundantWith q (robinFrontierCutoff n))
    (hqRobin : Robin1984.Core.NativeRobinInequality q) :
    Robin1984.Core.NativeRobinInequality n := by
  apply nativeRobinInequality_of_tangentCAObjective_ge hnCut hqCut
  case hObj =>
    exact hCA.logObjective_max (by omega : 1 < n)
  case hqRobin =>
    exact hqRobin
theorem tangentCAMaximizer_above_5040_of_shared_5040_55440
    {n q : Nat} {eps0 : Real}
    (hnCut : 5040 < n)
    (hEps : robinFrontierCutoff n < eps0)
    (h5040 : IsColossallyAbundantWith 5040 eps0)
    (h55440 : IsColossallyAbundantWith 55440 eps0)
    (hqCA : IsColossallyAbundantWith q (robinFrontierCutoff n)) :
    5040 < q := by
  by_contra hNot
  have hqLe : q <= 5040 := Nat.le_of_not_gt hNot
  have hqPos : 0 < q := Nat.zero_lt_of_lt hqCA.one_lt
  have hLambdaPos : 0 < robinFrontierCutoff n :=
    robinFrontierCutoff_pos_of_cutoff hnCut
  have hEq :
      caLogObjective eps0 5040 = caLogObjective eps0 55440 :=
    le_antisymm
      (h55440.logObjective_max (by norm_num : 1 < 5040))
      (h5040.logObjective_max (by norm_num : 1 < 55440))
  have hSmall :
      caLogObjective eps0 q <= caLogObjective eps0 5040 :=
    h5040.logObjective_max hqCA.one_lt
  have hMax :
      caLogObjective (robinFrontierCutoff n) 55440 <=
        caLogObjective (robinFrontierCutoff n) q :=
    hqCA.logObjective_max (by norm_num : 1 < 55440)
  rw [caLogObjective_eq_log_abundancy_sub (by norm_num : 0 < 5040),
      caLogObjective_eq_log_abundancy_sub (by norm_num : 0 < 55440)] at hEq
  rw [caLogObjective_eq_log_abundancy_sub hqPos,
      caLogObjective_eq_log_abundancy_sub (by norm_num : 0 < 5040)] at hSmall
  rw [caLogObjective_eq_log_abundancy_sub (by norm_num : 0 < 55440),
      caLogObjective_eq_log_abundancy_sub hqPos] at hMax
  have hqCastLe : (q : Real) <= (5040 : Real) := by
    exact_mod_cast hqLe
  have hLogqLe : Real.log (q : Real) <= Real.log (5040 : Real) :=
    Real.log_le_log (by exact_mod_cast hqPos) hqCastLe
  have hLogStep : Real.log (5040 : Real) < Real.log (55440 : Real) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have hPenaltyNonneg :
      0 <= (eps0 - robinFrontierCutoff n) *
        (Real.log (5040 : Real) - Real.log (q : Real)) :=
    mul_nonneg (sub_nonneg.mpr hEps.le) (sub_nonneg.mpr hLogqLe)
  have hStepPositive :
      0 < (eps0 - robinFrontierCutoff n) *
        (Real.log (55440 : Real) - Real.log (5040 : Real)) :=
    mul_pos (sub_pos.mpr hEps) (sub_pos.mpr hLogStep)
  have hSmallTransport :
      (Real.log (abundancy q) -
          robinFrontierCutoff n * Real.log (q : Real)) -
        (Real.log (abundancy 5040) -
          robinFrontierCutoff n * Real.log (5040 : Real)) =
      ((Real.log (abundancy q) - eps0 * Real.log (q : Real)) -
        (Real.log (abundancy 5040) - eps0 * Real.log (5040 : Real))) -
      (eps0 - robinFrontierCutoff n) *
        (Real.log (5040 : Real) - Real.log (q : Real)) := by
    ring
  have hSmallAtLambda :
      Real.log (abundancy q) -
          robinFrontierCutoff n * Real.log (q : Real) <=
        Real.log (abundancy 5040) -
          robinFrontierCutoff n * Real.log (5040 : Real) := by
    apply sub_nonpos.mp
    rw [hSmallTransport]
    apply sub_nonpos.mpr
    exact (sub_nonpos.mpr hSmall).trans hPenaltyNonneg
  have hStepTransport :
      (Real.log (abundancy 55440) -
          robinFrontierCutoff n * Real.log (55440 : Real)) -
        (Real.log (abundancy 5040) -
          robinFrontierCutoff n * Real.log (5040 : Real)) =
      ((Real.log (abundancy 55440) - eps0 * Real.log (55440 : Real)) -
        (Real.log (abundancy 5040) - eps0 * Real.log (5040 : Real))) +
      (eps0 - robinFrontierCutoff n) *
        (Real.log (55440 : Real) - Real.log (5040 : Real)) := by
    ring
  have hStepAtLambda :
      Real.log (abundancy 5040) -
          robinFrontierCutoff n * Real.log (5040 : Real) <
        Real.log (abundancy 55440) -
          robinFrontierCutoff n * Real.log (55440 : Real) := by
    apply sub_pos.mp
    rw [hStepTransport]
    have hBaseZero :
        (Real.log (abundancy 55440) -
            eps0 * Real.log (55440 : Real)) -
          (Real.log (abundancy 5040) -
            eps0 * Real.log (5040 : Real)) = 0 :=
      sub_eq_zero.mpr hEq.symm
    exact add_pos_of_nonneg_of_pos hBaseZero.ge hStepPositive
  exact (not_lt_of_ge (hMax.trans hSmallAtLambda)) hStepAtLambda
end
end Robin1984
end S_31

section S_32
namespace Robin1984
noncomputable def firstLayerContinuousGain (t : ℝ) : ℝ :=
  Real.log (1 + t⁻¹)
noncomputable def firstLayerThreshold (t : ℝ) : ℝ :=
  firstLayerContinuousGain t / Real.log t
lemma hasDerivAt_firstLayerContinuousGain
    {t : ℝ}
    (ht : t ≠ 0)
    (harg : 1 + 1 / t ≠ 0) :
    HasDerivAt firstLayerContinuousGain (-(1 / (t^2)) / (1 + 1 / t)) t := by
  unfold firstLayerContinuousGain
  have hdiv : HasDerivAt (fun u : ℝ => 1 / u) ((0 * t - 1 * 1) / t ^ 2) t := by
    exact (hasDerivAt_const t (1 : ℝ)).div (hasDerivAt_id t) ht
  have hslope : (0 * t - 1 * 1) / t ^ 2 = -(1 / t^2) := by
    field_simp [ht]
    ring
  have hinner : HasDerivAt (fun u : ℝ => 1 + 1 / u) (-(1 / t^2)) t := by
    exact (hdiv.const_add (1 : Real)).congr_deriv hslope
  simpa [one_div] using hinner.log harg
lemma firstLayerThreshold_derivativeNumerator_neg
    {t : ℝ}
    (ht : 1 < t) :
    (-(1 / (t^2)) / (1 + 1 / t)) * Real.log t -
        firstLayerContinuousGain t * (1 / t) < 0 := by
  have htpos : 0 < t := by linarith
  have htne : t ≠ 0 := ne_of_gt htpos
  have hlogpos : 0 < Real.log t := Real.log_pos ht
  have hgainpos : 0 < firstLayerContinuousGain t := by
    unfold firstLayerContinuousGain
    apply Real.log_pos
    have hinvpos : 0 < t⁻¹ := inv_pos.mpr htpos
    linarith
  have hdenpos : 0 < 1 + 1 / t := by
    have hinvpos : 0 < 1 / t := by positivity
    linarith
  have hleftneg : (-(1 / (t^2)) / (1 + 1 / t)) * Real.log t < 0 := by
    have hslopeNeg : (-(1 / (t^2)) / (1 + 1 / t)) < 0 := by
      have ht2pos : 0 < t^2 := sq_pos_of_ne_zero htne
      have hinv2pos : 0 < 1 / (t^2) := by positivity
      have hnumneg : -(1 / (t^2)) < 0 := by linarith
      exact div_neg_of_neg_of_pos hnumneg hdenpos
    exact mul_neg_of_neg_of_pos hslopeNeg hlogpos
  have hrightpos : 0 < firstLayerContinuousGain t * (1 / t) := by
    have hinvpos : 0 < 1 / t := by positivity
    exact mul_pos hgainpos hinvpos
  nlinarith
lemma hasDerivAt_firstLayerThreshold
    {t : ℝ}
    (ht : 1 < t) :
    HasDerivAt (fun u : ℝ => firstLayerThreshold u)
      (((-(1 / (t^2)) / (1 + 1 / t)) * Real.log t -
          firstLayerContinuousGain t * (1 / t)) / (Real.log t)^2) t := by
  unfold firstLayerThreshold
  have htpos : 0 < t := by linarith
  have htne : t ≠ 0 := ne_of_gt htpos
  have harg : 1 + 1 / t ≠ 0 := by
    have hinvpos : 0 < 1 / t := by positivity
    positivity
  have hg := hasDerivAt_firstLayerContinuousGain (t := t) htne harg
  have hlogd : HasDerivAt (fun u : ℝ => Real.log u) (1 / t) t := by
    simpa [one_div] using Real.hasDerivAt_log htne
  have hlogne : Real.log t ≠ 0 := ne_of_gt (Real.log_pos ht)
  exact hg.div hlogd hlogne
lemma firstLayerThreshold_derivative_neg
    {t : ℝ}
    (ht : 1 < t) :
    ((-(1 / (t^2)) / (1 + 1 / t)) * Real.log t -
        firstLayerContinuousGain t * (1 / t)) / (Real.log t)^2 < 0 := by
  have hnum := firstLayerThreshold_derivativeNumerator_neg ht
  have hdenpos : 0 < (Real.log t)^2 := sq_pos_of_ne_zero (ne_of_gt (Real.log_pos ht))
  exact div_neg_of_neg_of_pos hnum hdenpos
lemma strictAntiOn_firstLayerThreshold :
    StrictAntiOn firstLayerThreshold (Set.Ioi (1 : ℝ)) := by
  exact strictAntiOn_of_deriv_neg (convex_Ioi (1 : ℝ))
    (by
      intro x hx
      exact (hasDerivAt_firstLayerThreshold (t := x) hx).continuousAt.continuousWithinAt)
    (by
      intro x hx
      rw [interior_Ioi] at hx
      have hder := hasDerivAt_firstLayerThreshold (t := x) hx
      rw [hder.deriv]
      exact firstLayerThreshold_derivative_neg hx)
lemma firstLayerThreshold_antitone_on_gt_one
    {a b : ℝ}
    (ha : 1 < a)
    (hab : a ≤ b) :
    firstLayerThreshold b ≤ firstLayerThreshold a := by
  by_cases heq : a = b
  · subst b
    exact le_rfl
  · have hlt : a < b := lt_of_le_of_ne hab heq
    have hb : b ∈ Set.Ioi (1 : ℝ) := by
      exact lt_trans ha hlt
    have ha' : a ∈ Set.Ioi (1 : ℝ) := ha
    exact (strictAntiOn_firstLayerThreshold ha' hb hlt).le
lemma firstLayerThreshold_nat_antitone
    {p q : ℕ}
    (hp : 1 < p)
    (hpq : p ≤ q) :
    firstLayerThreshold (q : ℝ) ≤ firstLayerThreshold (p : ℝ) := by
  have hpReal : 1 < (p : ℝ) := by exact_mod_cast hp
  have hpqReal : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpq
  exact firstLayerThreshold_antitone_on_gt_one hpReal hpqReal
lemma firstLayerEvent_threshold_antitone
    {e f : Event}
    (hej : e.j = 1)
    (hfj : f.j = 1)
    (hpf : e.p ≤ f.p) :
    f.threshold ≤ e.threshold := by
  rw [Event.threshold_eq_firstLayer_of_j_eq_one hej,
    Event.threshold_eq_firstLayer_of_j_eq_one hfj]
  exact firstLayerThreshold_nat_antitone e.hp.one_lt hpf
end Robin1984
end S_32

section S_33
namespace Robin1984
noncomputable section
private theorem startup_mul_div_cancel_left_pos_m33
    (x y : Real) (hx : 0 < x) :
    x * y / x = y := by
  field_simp [ne_of_gt hx]
private theorem startup_div_div_cancel_left_pos_m33
    (x y : Real) (hx : 0 < x) (hy : 0 < y) :
    (x / y) / x = 1 / y := by
  field_simp [ne_of_gt hx, ne_of_gt hy]
def ca5040To55440Cutoff : Real :=
  Robin1984.firstLayerThreshold (11 : Real)
theorem prime_dvd_5040_cases
    {p : Nat} (hp : Nat.Prime p) (hd : Dvd.dvd p 5040) :
    Or (p = 2) (Or (p = 3) (Or (p = 5) (p = 7))) := by
  have hfac : 5040 = (((2 ^ 4) * (3 ^ 2)) * 5) * 7 := by
    norm_num
  rw [hfac] at hd
  exact Or.elim (hp.dvd_mul.mp hd)
    (fun h235 =>
      Or.elim (hp.dvd_mul.mp h235)
        (fun h23 =>
          Or.elim (hp.dvd_mul.mp h23)
            (fun h2 => Or.inl
              ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp
                (hp.dvd_of_dvd_pow h2)))
            (fun h3 => Or.inr (Or.inl
              ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp
                (hp.dvd_of_dvd_pow h3)))))
        (fun h5 => Or.inr (Or.inr (Or.inl
          ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h5)))))
    (fun h7 => Or.inr (Or.inr (Or.inr
      ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h7))))
theorem one_div_nat_lt_event_threshold_of_prime_lt_gainRatio_pow
    {e : Robin1984.Event} {N : Nat} (hN : 0 < N)
    (hPow :
      (e.p : Real) <
        (Robin1984.eventGainRatio ((e.p : Real) ^ (-1 : Int)) e.j) ^ N) :
    1 / (N : Real) < e.threshold := by
  have hNReal : (0 : Real) < (N : Real) := by
    exact_mod_cast hN
  have hRatioPos :
      0 < Robin1984.eventGainRatio ((e.p : Real) ^ (-1 : Int)) e.j := by
    apply Robin1984.eventGainRatio_pos
    rw [zpow_neg_one]
    exact inv_pos.mpr e.prime_pos
    rw [zpow_neg_one]
    have hpOne : (1 : Real) < (e.p : Real) := by
      exact_mod_cast e.hp.one_lt
    have hInv :=
      (div_lt_div_iff_of_pos_left (a := (1 : Real))
        (by norm_num : (0 : Real) < 1) e.prime_pos
        (by norm_num : (0 : Real) < 1)).2 hpOne
    simpa [one_div] using hInv
    exact e.hj
  have hLogPow :
      Real.log (e.p : Real) <
        (N : Real) *
          Real.log
            (Robin1984.eventGainRatio ((e.p : Real) ^ (-1 : Int)) e.j) := by
    have hLog := Real.log_lt_log e.prime_pos hPow
    simpa [Real.log_pow] using hLog
  have hDiv :
      Real.log (e.p : Real) / (N : Real) <
        Real.log
          (Robin1984.eventGainRatio ((e.p : Real) ^ (-1 : Int)) e.j) := by
    have hScaled :=
      (div_lt_div_iff_of_pos_right hNReal).2 hLogPow
    calc
      Real.log (e.p : Real) / (N : Real) <
          ((N : Real) *
              Real.log
                (Robin1984.eventGainRatio
                  ((e.p : Real) ^ (-1 : Int)) e.j)) / (N : Real) := hScaled
      _ = Real.log
          (Robin1984.eventGainRatio ((e.p : Real) ^ (-1 : Int)) e.j) := by
        exact startup_mul_div_cancel_left_pos_m33 _ _ hNReal
  have hFinal :=
    (div_lt_div_iff_of_pos_right e.log_prime_pos).2 hDiv
  have hBound :
      1 / (N : Real) <
        Real.log
            (Robin1984.eventGainRatio ((e.p : Real) ^ (-1 : Int)) e.j) /
          Real.log (e.p : Real) := by
    calc
      1 / (N : Real) =
          (Real.log (e.p : Real) / (N : Real)) /
            Real.log (e.p : Real) := by
        exact
          (startup_div_div_cancel_left_pos_m33 _ _ e.log_prime_pos hNReal).symm
      _ < Real.log
            (Robin1984.eventGainRatio ((e.p : Real) ^ (-1 : Int)) e.j) /
          Real.log (e.p : Real) := hFinal
  rw [Robin1984.Event.threshold, Robin1984.event_gain_eq_log_eventGainRatio]
  simpa [zpow_neg_one] using hBound
theorem event_threshold_lt_one_div_nat_of_gainRatio_pow_lt_prime
    {e : Robin1984.Event} {N : Nat} (hN : 0 < N)
    (hPow :
      (Robin1984.eventGainRatio ((e.p : Real) ^ (-1 : Int)) e.j) ^ N <
        (e.p : Real)) :
    e.threshold < 1 / (N : Real) := by
  have hNReal : (0 : Real) < (N : Real) := by
    exact_mod_cast hN
  have hRatioPos :
      0 < Robin1984.eventGainRatio ((e.p : Real) ^ (-1 : Int)) e.j := by
    apply Robin1984.eventGainRatio_pos
    rw [zpow_neg_one]
    exact inv_pos.mpr e.prime_pos
    rw [zpow_neg_one]
    have hpOne : (1 : Real) < (e.p : Real) := by
      exact_mod_cast e.hp.one_lt
    have hInv :=
      (div_lt_div_iff_of_pos_left (a := (1 : Real))
        (by norm_num : (0 : Real) < 1) e.prime_pos
        (by norm_num : (0 : Real) < 1)).2 hpOne
    simpa [one_div] using hInv
    exact e.hj
  have hLogPow :
      (N : Real) *
          Real.log
            (Robin1984.eventGainRatio ((e.p : Real) ^ (-1 : Int)) e.j) <
        Real.log (e.p : Real) := by
    have hLog := Real.log_lt_log (pow_pos hRatioPos N) hPow
    simpa [Real.log_pow] using hLog
  have hDiv :
      Real.log
          (Robin1984.eventGainRatio ((e.p : Real) ^ (-1 : Int)) e.j) <
        Real.log (e.p : Real) / (N : Real) := by
    have hScaled :=
      (div_lt_div_iff_of_pos_right hNReal).2 hLogPow
    calc
      Real.log
          (Robin1984.eventGainRatio ((e.p : Real) ^ (-1 : Int)) e.j) =
          ((N : Real) *
              Real.log
                (Robin1984.eventGainRatio
                  ((e.p : Real) ^ (-1 : Int)) e.j)) / (N : Real) := by
        exact (startup_mul_div_cancel_left_pos_m33 _ _ hNReal).symm
      _ < Real.log (e.p : Real) / (N : Real) := hScaled
  have hFinal :=
    (div_lt_div_iff_of_pos_right e.log_prime_pos).2 hDiv
  have hBound :
      Real.log
            (Robin1984.eventGainRatio ((e.p : Real) ^ (-1 : Int)) e.j) /
          Real.log (e.p : Real) <
        1 / (N : Real) := by
    calc
      Real.log
            (Robin1984.eventGainRatio ((e.p : Real) ^ (-1 : Int)) e.j) /
          Real.log (e.p : Real) <
          (Real.log (e.p : Real) / (N : Real)) /
            Real.log (e.p : Real) := hFinal
      _ = 1 / (N : Real) := by
        exact startup_div_div_cancel_left_pos_m33 _ _ e.log_prime_pos hNReal
  rw [Robin1984.Event.threshold, Robin1984.event_gain_eq_log_eventGainRatio]
  simpa [zpow_neg_one] using hBound
theorem prime_11 : Nat.Prime 11 := by norm_num
theorem one_pos_nat : 0 < (1 : Nat) := by norm_num
def ca5040To55440Event : Robin1984.Event :=
  Robin1984.layerEventOfPrime 11 1 prime_11 one_pos_nat
theorem ca5040To55440Event_threshold_eq_cutoff :
    ca5040To55440Event.threshold = ca5040To55440Cutoff := by
  rw [Robin1984.Event.threshold_eq_firstLayer_of_j_eq_one
    (e := ca5040To55440Event) (by rfl)]
  rfl
theorem ca5040To55440Cutoff_lower :
    (1 : Real) / 34 < ca5040To55440Cutoff := by
  rw [<- ca5040To55440Event_threshold_eq_cutoff]
  apply one_div_nat_lt_event_threshold_of_prime_lt_gainRatio_pow
    (e := ca5040To55440Event) (N := 34) (by norm_num)
  norm_num [ca5040To55440Event, Robin1984.layerEventOfPrime,
    Robin1984.eventGainRatio]
theorem ca5040To55440Cutoff_upper :
    ca5040To55440Cutoff < (1 : Real) / 22 := by
  rw [<- ca5040To55440Event_threshold_eq_cutoff]
  apply event_threshold_lt_one_div_nat_of_gainRatio_pow_lt_prime
    (e := ca5040To55440Event) (N := 22) (by norm_num)
  norm_num [ca5040To55440Event, Robin1984.layerEventOfPrime,
    Robin1984.eventGainRatio]
theorem factorization_5040_at_11 :
    Nat.factorization 5040 11 = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  norm_num
theorem ca5040To55440Event_is_first_missing :
    ca5040To55440Event.j =
      Nat.factorization 5040 ca5040To55440Event.p + 1 := by
  simp [ca5040To55440Event, Robin1984.layerEventOfPrime,
    factorization_5040_at_11]
theorem caLogObjective_55440_eq_5040_at_cutoff :
    caLogObjective ca5040To55440Cutoff 55440 =
      caLogObjective ca5040To55440Cutoff 5040 := by
  have hWeightZero :
      Robin1984.eventReducedWeight ca5040To55440Cutoff
          ca5040To55440Event = 0 :=
    Robin1984.eventReducedWeight_eq_zero_of_threshold_eq
      ca5040To55440Event_threshold_eq_cutoff
  have hVariation :=
    eventReducedWeight_add_first_eq_logVariation
      (n := 5040) (eps := ca5040To55440Cutoff)
      (first := ca5040To55440Event)
      (by norm_num) ca5040To55440Event_is_first_missing
  rw [hVariation] at hWeightZero
  norm_num [ca5040To55440Event, Robin1984.layerEventOfPrime] at hWeightZero
  linarith
theorem colossallyAbundantWith_55440_of_5040
    (h5040 : IsColossallyAbundantWith 5040 ca5040To55440Cutoff) :
    IsColossallyAbundantWith 55440 ca5040To55440Cutoff := by
  have hLogEq := caLogObjective_55440_eq_5040_at_cutoff
  unfold caLogObjective at hLogEq
  have h55440Pos : 0 < caObjective ca5040To55440Cutoff 55440 :=
    caObjective_pos (by norm_num)
  have h5040Pos : 0 < caObjective ca5040To55440Cutoff 5040 :=
    caObjective_pos (by norm_num)
  have hObjEq :
      caObjective ca5040To55440Cutoff 55440 =
        caObjective ca5040To55440Cutoff 5040 :=
    le_antisymm
      ((Real.log_le_log_iff h55440Pos h5040Pos).mp (le_of_eq hLogEq))
      ((Real.log_le_log_iff h5040Pos h55440Pos).mp (le_of_eq hLogEq.symm))
  exact And.intro h5040.eps_pos
    (And.intro (by norm_num)
      (by
        intro k hk
        rw [hObjEq]
        exact h5040.objective_max hk))
theorem eventPacketReducedWeight_le_of_complete_signs
    {lambda : Real} {base events : Finset Robin1984.Event}
    (hBase : forall e : Robin1984.Event,
      Membership.mem base e -> 0 <= Robin1984.eventReducedWeight lambda e)
    (hOutside : forall e : Robin1984.Event,
      Membership.mem events e -> Not (Membership.mem base e) ->
        Robin1984.eventReducedWeight lambda e <= 0) :
    Robin1984.eventPacketReducedWeight lambda events <=
      Robin1984.eventPacketReducedWeight lambda base := by
  classical
  let common : Finset Robin1984.Event :=
    events.filter (fun e => Membership.mem base e)
  have hCommonEvent : common <= events := by
    exact Finset.filter_subset _ _
  have hCommonBase : common <= base := by
    intro e he
    exact (Finset.mem_filter.mp he).2
  have hEventSplit :=
    Finset.sum_sdiff hCommonEvent
      (f := fun e => Robin1984.eventReducedWeight lambda e)
  have hBaseSplit :=
    Finset.sum_sdiff hCommonBase
      (f := fun e => Robin1984.eventReducedWeight lambda e)
  have hEventRemainder :
      Finset.sum (events \ common)
          (fun e => Robin1984.eventReducedWeight lambda e) <= 0 := by
    calc
      Finset.sum (events \ common)
          (fun e => Robin1984.eventReducedWeight lambda e) <=
          Finset.sum (events \ common) (fun _ => 0) := by
        apply Finset.sum_le_sum
        intro e he
        have heParts := Finset.mem_sdiff.mp he
        have hNotBase : Not (Membership.mem base e) := by
          intro heBase
          exact heParts.2
            (Finset.mem_filter.mpr (And.intro heParts.1 heBase))
        exact hOutside e heParts.1 hNotBase
      _ = 0 := by simp
  have hBaseRemainder :
      0 <= Finset.sum (base \ common)
        (fun e => Robin1984.eventReducedWeight lambda e) := by
    apply Finset.sum_nonneg
    intro e he
    exact hBase e (Finset.mem_sdiff.mp he).1
  unfold Robin1984.eventPacketReducedWeight
  linarith
theorem factorization_5040_at_2 : Nat.factorization 5040 2 = 4 := by
  have hMul := congrArg (fun f => f 2)
    (Nat.factorization_mul (a := 16) (b := 315)
      (by norm_num) (by norm_num))
  have hLeft : Nat.factorization 16 2 = 4 := by
    simpa using Nat.factorization_pow_self (p := 2) (n := 4) Nat.prime_two
  have hRight : Nat.factorization 315 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  calc
    Nat.factorization 5040 2 =
        Nat.factorization 16 2 + Nat.factorization 315 2 := by
      simpa using hMul
    _ = 4 := by rw [hLeft, hRight]
theorem factorization_5040_at_3 : Nat.factorization 5040 3 = 2 := by
  have hp : Nat.Prime 3 := by norm_num
  have hMul := congrArg (fun f => f 3)
    (Nat.factorization_mul (a := 9) (b := 560)
      (by norm_num) (by norm_num))
  have hLeft : Nat.factorization 9 3 = 2 := by
    simpa using Nat.factorization_pow_self (p := 3) (n := 2) hp
  have hRight : Nat.factorization 560 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  calc
    Nat.factorization 5040 3 =
        Nat.factorization 9 3 + Nat.factorization 560 3 := by
      simpa using hMul
    _ = 2 := by rw [hLeft, hRight]
theorem factorization_5040_at_5 : Nat.factorization 5040 5 = 1 := by
  have hp : Nat.Prime 5 := by norm_num
  have hMul := congrArg (fun f => f 5)
    (Nat.factorization_mul (a := 5) (b := 1008)
      (by norm_num) (by norm_num))
  have hLeft : Nat.factorization 5 5 = 1 := hp.factorization_self
  have hRight : Nat.factorization 1008 5 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  calc
    Nat.factorization 5040 5 =
        Nat.factorization 5 5 + Nat.factorization 1008 5 := by
      simpa using hMul
    _ = 1 := by rw [hLeft, hRight]
theorem factorization_5040_at_7 : Nat.factorization 5040 7 = 1 := by
  have hp : Nat.Prime 7 := by norm_num
  have hMul := congrArg (fun f => f 7)
    (Nat.factorization_mul (a := 7) (b := 720)
      (by norm_num) (by norm_num))
  have hLeft : Nat.factorization 7 7 = 1 := hp.factorization_self
  have hRight : Nat.factorization 720 7 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  calc
    Nat.factorization 5040 7 =
        Nat.factorization 7 7 + Nat.factorization 720 7 := by
      simpa using hMul
    _ = 1 := by rw [hLeft, hRight]
theorem cutoff_lt_event_threshold_of_pow22_certificate
    (e : Robin1984.Event)
    (hPow :
      (e.p : Real) <
        (Robin1984.eventGainRatio ((e.p : Real) ^ (-1 : Int)) e.j) ^ 22) :
    ca5040To55440Cutoff < e.threshold :=
  lt_trans ca5040To55440Cutoff_upper
    (one_div_nat_lt_event_threshold_of_prime_lt_gainRatio_pow
      (e := e) (N := 22) (by norm_num) hPow)
theorem event_threshold_lt_cutoff_of_pow34_certificate
    (e : Robin1984.Event)
    (hPow :
      (Robin1984.eventGainRatio ((e.p : Real) ^ (-1 : Int)) e.j) ^ 34 <
        (e.p : Real)) :
    e.threshold < ca5040To55440Cutoff :=
  lt_trans
    (event_threshold_lt_one_div_nat_of_gainRatio_pow_lt_prime
      (e := e) (N := 34) (by norm_num) hPow)
    ca5040To55440Cutoff_lower
def ca5040Top2 : Robin1984.Event :=
  Robin1984.layerEventOfPrime 2 4 Nat.prime_two (by norm_num)
def ca5040Top3 : Robin1984.Event :=
  Robin1984.layerEventOfPrime 3 2 (by norm_num) (by norm_num)
def ca5040Top5 : Robin1984.Event :=
  Robin1984.layerEventOfPrime 5 1 (by norm_num) one_pos_nat
def ca5040Top7 : Robin1984.Event :=
  Robin1984.layerEventOfPrime 7 1 (by norm_num) one_pos_nat
def ca5040FirstMissing2 : Robin1984.Event :=
  Robin1984.layerEventOfPrime 2 5 Nat.prime_two (by norm_num)
def ca5040FirstMissing3 : Robin1984.Event :=
  Robin1984.layerEventOfPrime 3 3 (by norm_num) (by norm_num)
def ca5040FirstMissing5 : Robin1984.Event :=
  Robin1984.layerEventOfPrime 5 2 (by norm_num) (by norm_num)
def ca5040FirstMissing7 : Robin1984.Event :=
  Robin1984.layerEventOfPrime 7 2 (by norm_num) (by norm_num)
theorem cutoff_lt_ca5040Top2_threshold :
    ca5040To55440Cutoff < ca5040Top2.threshold := by
  apply cutoff_lt_event_threshold_of_pow22_certificate
  change (2 : Real) <
    (Robin1984.eventGainRatio ((2 : Real) ^ (-1 : Int)) 4) ^ 22
  have hRatio :
      Robin1984.eventGainRatio ((2 : Real) ^ (-1 : Int)) 4 =
        (31 : Real) / 30 := by
    norm_num [Robin1984.eventGainRatio]
  rw [hRatio]
  norm_num
theorem cutoff_lt_ca5040Top3_threshold :
    ca5040To55440Cutoff < ca5040Top3.threshold := by
  apply cutoff_lt_event_threshold_of_pow22_certificate
  change (3 : Real) <
    (Robin1984.eventGainRatio ((3 : Real) ^ (-1 : Int)) 2) ^ 22
  have hRatio :
      Robin1984.eventGainRatio ((3 : Real) ^ (-1 : Int)) 2 =
        (13 : Real) / 12 := by
    norm_num [Robin1984.eventGainRatio]
  rw [hRatio]
  norm_num
theorem cutoff_lt_ca5040Top5_threshold :
    ca5040To55440Cutoff < ca5040Top5.threshold := by
  apply cutoff_lt_event_threshold_of_pow22_certificate
  change (5 : Real) <
    (Robin1984.eventGainRatio ((5 : Real) ^ (-1 : Int)) 1) ^ 22
  have hRatio :
      Robin1984.eventGainRatio ((5 : Real) ^ (-1 : Int)) 1 =
        (6 : Real) / 5 := by
    norm_num [Robin1984.eventGainRatio]
  rw [hRatio]
  norm_num
theorem cutoff_lt_ca5040Top7_threshold :
    ca5040To55440Cutoff < ca5040Top7.threshold := by
  apply cutoff_lt_event_threshold_of_pow22_certificate
  change (7 : Real) <
    (Robin1984.eventGainRatio ((7 : Real) ^ (-1 : Int)) 1) ^ 22
  have hRatio :
      Robin1984.eventGainRatio ((7 : Real) ^ (-1 : Int)) 1 =
        (8 : Real) / 7 := by
    norm_num [Robin1984.eventGainRatio]
  rw [hRatio]
  norm_num
theorem ca5040FirstMissing2_threshold_lt_cutoff :
    ca5040FirstMissing2.threshold < ca5040To55440Cutoff := by
  apply event_threshold_lt_cutoff_of_pow34_certificate
  change (Robin1984.eventGainRatio ((2 : Real) ^ (-1 : Int)) 5) ^ 34 <
    (2 : Real)
  have hRatio :
      Robin1984.eventGainRatio ((2 : Real) ^ (-1 : Int)) 5 =
        (63 : Real) / 62 := by
    norm_num [Robin1984.eventGainRatio]
  rw [hRatio]
  norm_num
theorem ca5040FirstMissing3_threshold_lt_cutoff :
    ca5040FirstMissing3.threshold < ca5040To55440Cutoff := by
  apply event_threshold_lt_cutoff_of_pow34_certificate
  change (Robin1984.eventGainRatio ((3 : Real) ^ (-1 : Int)) 3) ^ 34 <
    (3 : Real)
  have hRatio :
      Robin1984.eventGainRatio ((3 : Real) ^ (-1 : Int)) 3 =
        (40 : Real) / 39 := by
    norm_num [Robin1984.eventGainRatio]
  rw [hRatio]
  norm_num
theorem ca5040FirstMissing5_threshold_lt_cutoff :
    ca5040FirstMissing5.threshold < ca5040To55440Cutoff := by
  apply event_threshold_lt_cutoff_of_pow34_certificate
  change (Robin1984.eventGainRatio ((5 : Real) ^ (-1 : Int)) 2) ^ 34 <
    (5 : Real)
  have hRatio :
      Robin1984.eventGainRatio ((5 : Real) ^ (-1 : Int)) 2 =
        (31 : Real) / 30 := by
    norm_num [Robin1984.eventGainRatio]
  rw [hRatio]
  norm_num
theorem ca5040FirstMissing7_threshold_lt_cutoff :
    ca5040FirstMissing7.threshold < ca5040To55440Cutoff := by
  apply event_threshold_lt_cutoff_of_pow34_certificate
  change (Robin1984.eventGainRatio ((7 : Real) ^ (-1 : Int)) 2) ^ 34 <
    (7 : Real)
  have hRatio :
      Robin1984.eventGainRatio ((7 : Real) ^ (-1 : Int)) 2 =
        (57 : Real) / 56 := by
    norm_num [Robin1984.eventGainRatio]
  rw [hRatio]
  norm_num
end
end Robin1984
end S_33

section S_34
namespace Robin1984
noncomputable section
structure CA5040EventsPackage where
  events : Finset Robin1984.Event
  eq_actual : events = actualExponentEvents 5040
noncomputable def ca5040EventsPackage : CA5040EventsPackage :=
  Classical.choice ⟨{ events := actualExponentEvents 5040, eq_actual := rfl }⟩
def ca5040Events : Finset Robin1984.Event := ca5040EventsPackage.events
theorem ca5040Events_eq_actualExponentEvents :
    ca5040Events = actualExponentEvents 5040 := by
  exact ca5040EventsPackage.eq_actual
theorem mem_ca5040Events_iff (e : Robin1984.Event) :
    Membership.mem ca5040Events e <->
      e.j <= Nat.factorization 5040 e.p := by
  rw [ca5040Events_eq_actualExponentEvents]
  exact mem_actualExponentEvents_iff (n := 5040) (e := e)
    (by norm_num : Not (5040 = 0))
theorem eventReducedWeight_nonneg_of_actual_5040_top
    (e top : Robin1984.Event)
    (he : Membership.mem ca5040Events e)
    (hSame : e.p = top.p)
    (hFactor : Nat.factorization 5040 e.p = top.j)
    (hTop : ca5040To55440Cutoff < top.threshold) :
    0 <= Robin1984.eventReducedWeight ca5040To55440Cutoff e := by
  have hLayer : e.j <= top.j := by
    rw [<- hFactor]
    exact
      (mem_ca5040Events_iff e).mp he
  have hThreshold : top.threshold <= e.threshold :=
    Robin1984.event_threshold_antitone_same_prime hSame hLayer
  exact
    (Robin1984.eventReducedWeight_nonneg_iff_threshold
      ca5040To55440Cutoff e).mpr
        (le_trans hTop.le hThreshold)
theorem eventReducedWeight_nonpos_of_not_actual_5040_firstMissing
    (e first : Robin1984.Event)
    (heNot : Not (Membership.mem ca5040Events e))
    (hSame : first.p = e.p)
    (hFactor : first.j = Nat.factorization 5040 e.p + 1)
    (hFirst : first.threshold < ca5040To55440Cutoff) :
    Robin1984.eventReducedWeight ca5040To55440Cutoff e <= 0 := by
  have hNotLayer : Not (e.j <= Nat.factorization 5040 e.p) := by
    intro hLayer
    exact heNot
      ((mem_ca5040Events_iff e).mpr hLayer)
  have hLayer : first.j <= e.j := by
    rw [hFactor]
    omega
  have hThreshold : e.threshold <= first.threshold :=
    Robin1984.event_threshold_antitone_same_prime hSame hLayer
  exact
    (Robin1984.eventReducedWeight_nonpos_iff_threshold
      ca5040To55440Cutoff e).mpr
        (le_trans hThreshold hFirst.le)
theorem eleven_le_prime_of_not_two_three_five_seven
    {p : Nat} (hp : Nat.Prime p)
    (h2 : Not (p = 2)) (h3 : Not (p = 3))
    (h5 : Not (p = 5)) (h7 : Not (p = 7)) :
    11 <= p := by
  by_contra hNot
  have hpLt : p < 11 := Nat.lt_of_not_ge hNot
  have hpTwo : 2 <= p := hp.two_le
  interval_cases p
  all_goals norm_num at hp
  all_goals omega
theorem actualExponentEvents_5040_complete_signs :
    And
      (forall e : Robin1984.Event,
        Membership.mem ca5040Events e ->
          0 <= Robin1984.eventReducedWeight ca5040To55440Cutoff e)
      (forall e : Robin1984.Event,
        Not (Membership.mem ca5040Events e) ->
          Robin1984.eventReducedWeight ca5040To55440Cutoff e <= 0) := by
  constructor
  case left =>
    intro e he
    have hLayer :=
      (mem_ca5040Events_iff e).mp he
    have hFactorPos : Not (Nat.factorization 5040 e.p = 0) := by
      intro hZero
      rw [hZero] at hLayer
      have hj := e.hj
      omega
    have hDvd : Dvd.dvd e.p 5040 :=
      Nat.dvd_of_factorization_pos hFactorPos
    have hCases := prime_dvd_5040_cases e.hp hDvd
    exact Or.elim hCases
      (fun hpEq =>
        eventReducedWeight_nonneg_of_actual_5040_top e ca5040Top2 he
          (by simpa [ca5040Top2, Robin1984.layerEventOfPrime] using hpEq)
          (by
            rw [hpEq]
            simpa [ca5040Top2, Robin1984.layerEventOfPrime] using
              factorization_5040_at_2)
          cutoff_lt_ca5040Top2_threshold)
      (fun hRest3 => Or.elim hRest3
        (fun hpEq =>
          eventReducedWeight_nonneg_of_actual_5040_top e ca5040Top3 he
            (by simpa [ca5040Top3, Robin1984.layerEventOfPrime] using hpEq)
            (by
              rw [hpEq]
              simpa [ca5040Top3, Robin1984.layerEventOfPrime] using
                factorization_5040_at_3)
            cutoff_lt_ca5040Top3_threshold)
        (fun hRest5 => Or.elim hRest5
          (fun hpEq =>
            eventReducedWeight_nonneg_of_actual_5040_top e ca5040Top5 he
              (by simpa [ca5040Top5, Robin1984.layerEventOfPrime] using hpEq)
              (by
                rw [hpEq]
                simpa [ca5040Top5, Robin1984.layerEventOfPrime] using
                  factorization_5040_at_5)
              cutoff_lt_ca5040Top5_threshold)
          (fun hpEq =>
            eventReducedWeight_nonneg_of_actual_5040_top e ca5040Top7 he
              (by simpa [ca5040Top7, Robin1984.layerEventOfPrime] using hpEq)
              (by
                rw [hpEq]
                simpa [ca5040Top7, Robin1984.layerEventOfPrime] using
                  factorization_5040_at_7)
              cutoff_lt_ca5040Top7_threshold)))
  case right =>
    intro e heNot
    by_cases hCases :
        Or (e.p = 2) (Or (e.p = 3) (Or (e.p = 5) (e.p = 7)))
    case pos =>
      exact Or.elim hCases
        (fun hpEq =>
          eventReducedWeight_nonpos_of_not_actual_5040_firstMissing
            e ca5040FirstMissing2 heNot
            (by simpa [ca5040FirstMissing2, Robin1984.layerEventOfPrime] using
              hpEq.symm)
            (by
              rw [hpEq, factorization_5040_at_2]
              norm_num [ca5040FirstMissing2, Robin1984.layerEventOfPrime])
            ca5040FirstMissing2_threshold_lt_cutoff)
        (fun hRest3 => Or.elim hRest3
          (fun hpEq =>
            eventReducedWeight_nonpos_of_not_actual_5040_firstMissing
              e ca5040FirstMissing3 heNot
              (by simpa [ca5040FirstMissing3, Robin1984.layerEventOfPrime] using
                hpEq.symm)
              (by
                rw [hpEq, factorization_5040_at_3]
                norm_num [ca5040FirstMissing3, Robin1984.layerEventOfPrime])
              ca5040FirstMissing3_threshold_lt_cutoff)
          (fun hRest5 => Or.elim hRest5
            (fun hpEq =>
              eventReducedWeight_nonpos_of_not_actual_5040_firstMissing
                e ca5040FirstMissing5 heNot
                (by simpa [ca5040FirstMissing5, Robin1984.layerEventOfPrime] using
                  hpEq.symm)
                (by
                  rw [hpEq, factorization_5040_at_5]
                  norm_num [ca5040FirstMissing5, Robin1984.layerEventOfPrime])
                ca5040FirstMissing5_threshold_lt_cutoff)
            (fun hpEq =>
              eventReducedWeight_nonpos_of_not_actual_5040_firstMissing
                e ca5040FirstMissing7 heNot
                (by simpa [ca5040FirstMissing7, Robin1984.layerEventOfPrime] using
                  hpEq.symm)
                (by
                  rw [hpEq, factorization_5040_at_7]
                  norm_num [ca5040FirstMissing7, Robin1984.layerEventOfPrime])
                ca5040FirstMissing7_threshold_lt_cutoff)))
    case neg =>
      have h2 : Not (e.p = 2) := fun hpEq => hCases (Or.inl hpEq)
      have h3 : Not (e.p = 3) :=
        fun hpEq => hCases (Or.inr (Or.inl hpEq))
      have h5 : Not (e.p = 5) :=
        fun hpEq => hCases (Or.inr (Or.inr (Or.inl hpEq)))
      have h7 : Not (e.p = 7) :=
        fun hpEq => hCases (Or.inr (Or.inr (Or.inr hpEq)))
      have hpGe : 11 <= e.p :=
        eleven_le_prime_of_not_two_three_five_seven e.hp h2 h3 h5 h7
      let first : Robin1984.Event :=
        Robin1984.layerEventOfPrime e.p 1 e.hp one_pos_nat
      have hSamePrime : first.p = e.p := by rfl
      have hLayer : first.j <= e.j := by
        exact Nat.succ_le_of_lt e.hj
      have hSamePrimeThreshold : e.threshold <= first.threshold :=
        Robin1984.event_threshold_antitone_same_prime hSamePrime hLayer
      have hFirstThreshold : first.threshold <= ca5040To55440Event.threshold :=
        Robin1984.firstLayerEvent_threshold_antitone
          (e := ca5040To55440Event) (f := first)
          (by rfl) (by rfl) hpGe
      have hFirstCutoff : first.threshold <= ca5040To55440Cutoff := by
        rw [<- ca5040To55440Event_threshold_eq_cutoff]
        exact hFirstThreshold
      exact
        (Robin1984.eventReducedWeight_nonpos_iff_threshold
          ca5040To55440Cutoff e).mpr
            (le_trans hSamePrimeThreshold hFirstCutoff)
theorem colossallyAbundantWith_5040_at_cutoff :
    IsColossallyAbundantWith 5040 ca5040To55440Cutoff := by
  have hSigns := actualExponentEvents_5040_complete_signs
  have hEpsPos : 0 < ca5040To55440Cutoff :=
    lt_trans (by norm_num : (0 : Real) < 1 / 34)
      ca5040To55440Cutoff_lower
  exact And.intro hEpsPos
    (And.intro (by norm_num)
      (by
        intro k hk
        have hkPos : 0 < k := Nat.zero_lt_of_lt hk
        have hPacket :
            Robin1984.eventPacketReducedWeight ca5040To55440Cutoff
                (actualExponentEvents k) <=
              Robin1984.eventPacketReducedWeight ca5040To55440Cutoff
                ca5040Events :=
          eventPacketReducedWeight_le_of_complete_signs
            (lambda := ca5040To55440Cutoff)
            (base := ca5040Events)
            (events := actualExponentEvents k)
            (fun e he => hSigns.1 e he)
            (fun e _he heNot => hSigns.2 e heNot)
        have hLog :
            caLogObjective ca5040To55440Cutoff k <=
              caLogObjective ca5040To55440Cutoff 5040 := by
          rw [caLogObjective_eq_actualExponentEvents_eventPacketReducedWeight
              (eps := ca5040To55440Cutoff) (n := k)
              (Nat.ne_of_gt hkPos),
            caLogObjective_eq_actualExponentEvents_eventPacketReducedWeight
              (eps := ca5040To55440Cutoff) (n := 5040)
              (by norm_num : Not (5040 = 0))]
          simpa only [ca5040Events_eq_actualExponentEvents] using hPacket
        unfold caLogObjective at hLog
        exact
          (Real.log_le_log_iff
            (caObjective_pos hkPos)
            (caObjective_pos (by norm_num : 0 < 5040))).mp hLog))
theorem colossallyAbundantWith_55440_at_cutoff :
    IsColossallyAbundantWith 55440 ca5040To55440Cutoff :=
  colossallyAbundantWith_55440_of_5040
    colossallyAbundantWith_5040_at_cutoff
theorem tangentCAMaximizer_above_5040_at_startup_cutoff
    {n q : Nat}
    (hnCut : 5040 < n)
    (hEps : robinFrontierCutoff n < ca5040To55440Cutoff)
    (hqCA : IsColossallyAbundantWith q (robinFrontierCutoff n)) :
    5040 < q :=
  tangentCAMaximizer_above_5040_of_shared_5040_55440
    hnCut hEps colossallyAbundantWith_5040_at_cutoff
      colossallyAbundantWith_55440_at_cutoff hqCA
end
end Robin1984
end S_34

section S_35
namespace Robin1984
open Set
noncomputable section
theorem concaveOn_log_log_sub_mul
    {eps : Real} (hEps : 0 <= eps) :
    ConcaveOn Real (Set.Ioi (1 : Real)) (fun y : Real =>
      Real.log (Real.log y) - eps * y) := by
  have hImage :
      Real.log '' Set.Ioi (1 : Real) = Set.Ioi (0 : Real) := by
    ext z
    constructor
    case mp =>
      intro hz
      choose y hy hyEq using hz
      rw [<- hyEq]
      exact Real.log_pos hy
    case mpr =>
      intro hz
      apply Exists.intro (Real.exp z)
      have hExpMem : Membership.mem (Set.Ioi (1 : Real)) (Real.exp z) := by
        change 1 < Real.exp z
        simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr hz
      exact And.intro hExpMem (Real.log_exp z)
  have hInner :
      ConcaveOn Real (Set.Ioi (1 : Real)) Real.log :=
    strictConcaveOn_log_Ioi.concaveOn.subset
      (Set.Ioi_subset_Ioi (by norm_num : (0 : Real) <= 1))
      (convex_Ioi 1)
  have hOuter :
      ConcaveOn Real (Real.log '' Set.Ioi (1 : Real)) Real.log := by
    rw [hImage]
    exact strictConcaveOn_log_Ioi.concaveOn
  have hOuterMono :
      MonotoneOn Real.log (Real.log '' Set.Ioi (1 : Real)) := by
    rw [hImage]
    exact Real.strictMonoOn_log.monotoneOn
  have hComposed :
      ConcaveOn Real (Set.Ioi (1 : Real)) (fun y : Real =>
        Real.log (Real.log y)) := by
    have hRaw := hOuter.comp hInner hOuterMono
    change ConcaveOn Real (Set.Ioi (1 : Real))
      (fun y : Real => Real.log (Real.log y)) at hRaw
    exact hRaw
  have hLinear :
      ConvexOn Real (Set.Ioi (1 : Real)) (fun y : Real => eps * y) := by
    simpa only [id_eq, smul_eq_mul] using
      (convexOn_id (convex_Ioi (1 : Real))).smul hEps
  exact hComposed.sub hLinear
theorem min_logLogCATangentEndpoint_le
    {eps a b y : Real} (hEps : 0 <= eps)
    (ha : 1 < a) (hab : a <= b)
    (hy : Membership.mem (Set.Icc a b) y) :
    min (Real.log (Real.log a) - eps * a)
          (Real.log (Real.log b) - eps * b) <=
      Real.log (Real.log y) - eps * y := by
  have hConcave := concaveOn_log_log_sub_mul hEps
  exact hConcave.min_le_of_mem_Icc ha (ha.trans_le hab) hy
def ca5040RobinLogTangentGapAtLog (y : Real) : Real :=
  Real.eulerMascheroniConstant + Real.log (Real.log y) -
    Real.log (abundancy 5040) -
      ca5040To55440Cutoff * (y - Real.log (5040 : Real))
theorem log_abundancy_sub_commonStartupCutoff_log_le_5040
    {n : Nat} (hn : 1 < n) :
    Real.log (abundancy n) -
          ca5040To55440Cutoff * Real.log (n : Real) <=
      Real.log (abundancy 5040) -
        ca5040To55440Cutoff * Real.log (5040 : Real) := by
  have hMax :=
    colossallyAbundantWith_5040_at_cutoff.logObjective_max hn
  rw [caLogObjective_eq_log_abundancy_sub
      (eps := ca5040To55440Cutoff) (n := n) (by omega),
    caLogObjective_eq_log_abundancy_sub
      (eps := ca5040To55440Cutoff) (n := 5040) (by norm_num)] at hMax
  exact hMax
theorem nativeRobinInequality_of_commonStartupTangentEndpoints
    {L U n : Nat}
    (hLCut : 5040 < L) (hLU : L <= U)
    (hLn : L <= n) (hnU : n <= U)
    (hLeft :
      0 < ca5040RobinLogTangentGapAtLog (Real.log (L : Real)))
    (hRight :
      0 < ca5040RobinLogTangentGapAtLog (Real.log (U : Real))) :
    Robin1984.Core.NativeRobinInequality n := by
  let eps : Real := ca5040To55440Cutoff
  let a : Real := Real.log (L : Real)
  let b : Real := Real.log (U : Real)
  let y : Real := Real.log (n : Real)
  let c : Real :=
    Real.eulerMascheroniConstant - Real.log (abundancy 5040) +
      eps * Real.log (5040 : Real)
  have hNcut : 5040 < n := lt_of_lt_of_le hLCut hLn
  have hNOne : 1 < n := by omega
  have hEps : 0 <= eps :=
    (colossallyAbundantWith_5040_at_cutoff.eps_pos).le
  have hLPos : (0 : Real) < (L : Real) := by positivity
  have hNPos : (0 : Real) < (n : Real) := by positivity
  have ha : 1 < a := by
    dsimp only [a]
    rw [Real.lt_log_iff_exp_lt hLPos]
    exact Real.exp_one_lt_three.trans
      (by exact_mod_cast (lt_trans (by norm_num : 3 < 5040) hLCut))
  have hab : a <= b := by
    dsimp only [a, b]
    exact Real.log_le_log hLPos (by exact_mod_cast hLU)
  have hy : Membership.mem (Set.Icc a b) y := by
    apply And.intro
    case left =>
      dsimp only [a, y]
      exact Real.log_le_log hLPos (by exact_mod_cast hLn)
    case right =>
      dsimp only [b, y]
      exact Real.log_le_log hNPos (by exact_mod_cast hnU)
  have hEndpoint := min_logLogCATangentEndpoint_le hEps ha hab hy
  have hLeftExpanded :
      0 < c + (Real.log (Real.log a) - eps * a) := by
    dsimp only [c, a, eps]
    unfold ca5040RobinLogTangentGapAtLog at hLeft
    linarith
  have hRightExpanded :
      0 < c + (Real.log (Real.log b) - eps * b) := by
    dsimp only [c, b, eps]
    unfold ca5040RobinLogTangentGapAtLog at hRight
    linarith
  have hMinPositive :
      0 < c + min
        (Real.log (Real.log a) - eps * a)
        (Real.log (Real.log b) - eps * b) := by
    rcases le_total
        (Real.log (Real.log a) - eps * a)
        (Real.log (Real.log b) - eps * b) with hAB | hBA
    case inl =>
      rw [min_eq_left hAB]
      exact hLeftExpanded
    case inr =>
      rw [min_eq_right hBA]
      exact hRightExpanded
  have hGapPositive :
      0 < c + (Real.log (Real.log y) - eps * y) := by
    linarith
  have hCATangent :=
    log_abundancy_sub_commonStartupCutoff_log_le_5040 hNOne
  have hLogRobin :
      Real.log (abundancy n) <
        Real.eulerMascheroniConstant +
          Real.log (Real.log (Real.log (n : Real))) := by
    dsimp only [c, y, eps] at hGapPositive
    linarith
  have hRobinLog := log_robinBoundRatio_eq_of_cutoff hNcut
  have hLogComparison :
      Real.log (abundancy n) < Real.log (robinBoundRatio n) := by
    rw [hRobinLog]
    exact hLogRobin
  have hAbPos : 0 < abundancy n := abundancy_pos (by omega)
  have hBoundPos : 0 < robinBoundRatio n :=
    robinBoundRatio_pos_of_cutoff hNcut
  have hRatio : abundancy n < robinBoundRatio n := by
    have hExp := Real.exp_lt_exp.mpr hLogComparison
    rw [Real.exp_log hAbPos, Real.exp_log hBoundPos] at hExp
    exact hExp
  exact
    (nativeRobinInequality_iff_abundancy_lt_bound (by omega)).mpr hRatio
end
end Robin1984
end S_35

section S_36
namespace Robin1984
def robinRatLogScale (q : Rat) : Nat := Nat.log2 (q.num.natAbs / q.den)
structure RobinFiniteRow where
  lo : Rat
  hi : Rat
  lambda : Rat
  cuts : List Nat
  gainUpper : Rat
  heightExponent : Nat
  heightMantissa : Rat
  logLoLower : Rat
  logHiLower : Rat
def robinFiniteRowHeightLower (r : RobinFiniteRow) : Rat :=
  (r.heightExponent : Rat) * (693147180559945309 / 1000000000000000000) +
    robinLogLower r.heightMantissa 20
def robinFiniteRowObjectiveUpper (r : RobinFiniteRow) : Rat :=
  robinLogScaledUpper r.gainUpper (robinRatLogScale r.gainUpper) 20 -
    r.lambda * robinFiniteRowHeightLower r
def RobinFiniteProductChecks (r : RobinFiniteRow) : Prop :=
  And (1 <= r.gainUpper)
    (And ((2 : Rat)^(robinRatLogScale r.gainUpper) <= r.gainUpper)
    (And (1 <= r.heightMantissa)
    (And ((robinBoxProduct r.cuts (fun v => v.1^(v.2 + 1) - 1) : Rat) <=
      r.gainUpper * (robinBoxProduct r.cuts (fun v => v.1 * (v.1^v.2 - 1)) : Rat))
      ((2 : Rat)^r.heightExponent * r.heightMantissa <=
        (robinBoxProduct r.cuts Prod.fst : Rat)))))
def RobinFiniteEndpointCheck (H ell lambda upper : Rat) : Prop :=
  And (1 < H) (And (1 <= ell)
    (And ((2 : Rat)^(robinRatLogScale H) <= H)
    (And (ell <= robinLogScaledLower H (robinRatLogScale H) 20)
    (And ((2 : Rat)^(robinRatLogScale ell) <= ell)
      (upper < 57721 / 100000 + robinLogScaledLower ell (robinRatLogScale ell) 20 - lambda * H)))))
def RobinFiniteRowChecks (r : RobinFiniteRow) : Prop :=
  And (RobinLayerChecks r.cuts r.lambda)
    (And (RobinFiniteProductChecks r)
    (And (RobinFiniteEndpointCheck r.lo r.logLoLower r.lambda (robinFiniteRowObjectiveUpper r))
      (RobinFiniteEndpointCheck r.hi r.logHiLower r.lambda (robinFiniteRowObjectiveUpper r))))
instance (r : RobinFiniteRow) : Decidable (RobinFiniteProductChecks r) :=
  inferInstanceAs (Decidable (And _ (And _ (And _ (And _ _)))))
instance (H ell lambda upper : Rat) : Decidable (RobinFiniteEndpointCheck H ell lambda upper) :=
  inferInstanceAs (Decidable (And _ (And _ (And _ (And _ (And _ _))))))
instance (r : RobinFiniteRow) : Decidable (RobinFiniteRowChecks r) :=
  inferInstanceAs (Decidable (And _ (And _ (And _ _))))
theorem RobinFiniteProductChecks.sound {r : RobinFiniteRow}
    (hlambda : 0 <= r.lambda) (h : RobinFiniteProductChecks r) :
    (robinLayerBox r.cuts).sum (robinRawEventWeight r.lambda) <=
      (robinFiniteRowObjectiveUpper r : Real) := by
  let A := robinBoxProduct r.cuts (fun v => v.1^(v.2 + 1) - 1)
  let B := robinBoxProduct r.cuts (fun v => v.1 * (v.1^v.2 - 1))
  let Q := robinBoxProduct r.cuts Prod.fst
  have hShape : forall v, Membership.mem (robinLayerBox r.cuts) v -> And (2 <= v.1) (0 < v.2) := by
    intro v hv
    have hm := robinLayerBox_mem.mp hv
    exact And.intro hm.2.2.1.two_le hm.1
  have hPos := robinPacketProducts_pos hShape
  unfold robinPacketNumerator robinPacketDenominator robinPacketBaseProduct at hPos
  rw [robinLayerBox_prod, robinLayerBox_prod, robinLayerBox_prod] at hPos
  have hA : (0 : Real) < A := by exact_mod_cast hPos.1
  have hB : (0 : Real) < B := by exact_mod_cast hPos.2.1
  have hQ : (0 : Real) < Q := by exact_mod_cast hPos.2.2
  have hGain : (A : Real) <= (r.gainUpper : Real) * B := by exact_mod_cast h.2.2.2.1
  have hRatio : (A : Real) / B <= (r.gainUpper : Real) := by
    calc
      (A : Real) / B <= ((r.gainUpper : Real) * B) / B :=
        div_le_div_of_nonneg_right hGain hB.le
      _ = r.gainUpper := by field_simp
  have hLogG := Real.log_le_log (div_pos hA hB) hRatio
  rw [Real.log_div hA.ne' hB.ne'] at hLogG
  have hGUpper := (robin_log_scaled_bounds
    (robinRatLogScale r.gainUpper) 20 h.2.1).2
  have hM : (0 : Real) < r.heightMantissa := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : Rat) < 1) h.2.2.1)
  have hHeight : (2 : Real)^r.heightExponent * (r.heightMantissa : Real) <= Q := by
    exact_mod_cast h.2.2.2.2
  have hLogQ := Real.log_le_log (mul_pos (pow_pos (by norm_num) _) hM) hHeight
  rw [Real.log_mul (by positivity) hM.ne', Real.log_pow] at hLogQ
  have hMLog := robinLogLower_le_log h.2.2.1 20
  have hLog2 := mul_le_mul_of_nonneg_left robin_log_two_precise_bounds.1
    (Nat.cast_nonneg r.heightExponent : (0 : Real) <= r.heightExponent)
  have hQLower : (robinFiniteRowHeightLower r : Real) <= Real.log Q := by
    unfold robinFiniteRowHeightLower
    push_cast
    linarith
  have hLam : (0 : Real) <= r.lambda := by exact_mod_cast hlambda
  have hPayment := mul_le_mul_of_nonneg_left hQLower hLam
  rw [robinRawEventWeight_sum_eq_box_products]
  change Real.log A - Real.log B - (r.lambda : Real) * Real.log Q <= _
  unfold robinFiniteRowObjectiveUpper
  push_cast
  linarith
theorem RobinFiniteEndpointCheck.sound {H ell lambda upper : Rat}
    (h : RobinFiniteEndpointCheck H ell lambda upper) :
    (upper : Real) < Real.eulerMascheroniConstant + Real.log (Real.log (H : Real)) -
      (lambda : Real) * H := by
  have hLog := (robin_log_scaled_bounds (robinRatLogScale H) 20 h.2.2.1).1
  have hEll : (ell : Real) <= (robinLogScaledLower H (robinRatLogScale H) 20 : Real) := by
    exact_mod_cast h.2.2.2.1
  have hEllPos : (0 : Real) < ell := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : Rat) < 1) h.2.1)
  have hLogLog := Real.log_le_log hEllPos (hEll.trans hLog)
  have hEllLog := (robin_log_scaled_bounds (robinRatLogScale ell) 20 h.2.2.2.2.1).1
  have hCmp : (upper : Real) < 57721 / 100000 +
      (robinLogScaledLower ell (robinRatLogScale ell) 20 : Real) - (lambda : Real) * H := by
    have hRaw : (upper : Real) <
        ((57721 / 100000 + robinLogScaledLower ell (robinRatLogScale ell) 20 - lambda * H : Rat) : Real) :=
      Rat.cast_lt.mpr h.2.2.2.2.2
    push_cast at hRaw
    exact hRaw
  linarith [robin_euler_constant_lower]
theorem RobinFiniteRowChecks.sound {r : RobinFiniteRow} (h : RobinFiniteRowChecks r)
    {n : Nat} (hn : 5040 < n)
    (hLo : (r.lo : Real) <= Real.log (n : Real))
    (hHi : Real.log (n : Real) <= (r.hi : Real)) :
    Robin1984.Core.NativeRobinInequality n := by
  have hnPos : 0 < n := by omega
  have hLam : (0 : Real) <= r.lambda := by exact_mod_cast h.1.1
  have hObj := robin_objective_le_finite_box h.1.sound hnPos
  have hProd := h.2.1.sound h.1.1
  have hLeft := h.2.2.1.sound
  have hRight := h.2.2.2.sound
  have hMin := min_logLogCATangentEndpoint_le hLam
    (by exact_mod_cast h.2.2.1.1) (hLo.trans hHi) (And.intro hLo hHi)
  have hMinBound : (robinFiniteRowObjectiveUpper r : Real) < Real.eulerMascheroniConstant +
      min (Real.log (Real.log (r.lo : Real)) - (r.lambda : Real) * r.lo)
        (Real.log (Real.log (r.hi : Real)) - (r.lambda : Real) * r.hi) := by
    rcases le_total
      (Real.log (Real.log (r.lo : Real)) - (r.lambda : Real) * r.lo)
      (Real.log (Real.log (r.hi : Real)) - (r.lambda : Real) * r.hi) with hLe | hLe
    . rw [min_eq_left hLe]
      linarith
    . rw [min_eq_right hLe]
      linarith
  have hLogBound : Real.log (abundancy n) < Real.log (robinBoundRatio n) := by
    rw [log_robinBoundRatio_eq_of_cutoff hn]
    linarith
  have hRatio := (Real.log_lt_log_iff (abundancy_pos hnPos) (robinBoundRatio_pos_of_cutoff hn)).mp hLogBound
  exact (nativeRobinInequality_iff_abundancy_lt_bound hnPos).mpr hRatio
end Robin1984
end S_36

section S_37
namespace Robin1984
def RobinReducedProductChecks (r : RobinFiniteRow) (tail : List Nat) (u v w : Nat) : Prop :=
  And (1 <= r.gainUpper)
    (And ((2 : Rat)^(robinRatLogScale r.gainUpper) <= r.gainUpper)
    (And (1 <= r.heightMantissa)
    (And (((u * robinBoxProduct tail (fun x => x.1^(x.2 + 2) - 1) : Nat) : Rat) <=
      r.gainUpper * ((v * robinBoxProduct tail (fun x => x.1 * (x.1^(x.2 + 1) - 1)) : Nat) : Rat))
      ((2 : Rat)^r.heightExponent * r.heightMantissa <=
        ((w * robinBoxProduct tail Prod.fst : Nat) : Rat)))))
instance (r : RobinFiniteRow) (tail : List Nat) (u v w : Nat) :
    Decidable (RobinReducedProductChecks r tail u v w) :=
  inferInstanceAs (Decidable (And _ (And _ (And _ (And _ _)))))
theorem RobinFiniteProductChecks.of_first_layer_products
    {r : RobinFiniteRow} {c : Nat} {tail : List Nat} {u v w : Nat}
    (hCuts : r.cuts = c :: tail)
    (hNum : (Nat.primesLE c).prod (fun p => p^2 - 1) = u)
    (hDen : (Nat.primesLE c).prod (fun p => p * (p - 1)) = v)
    (hBase : (Nat.primesLE c).prod (fun p => p) = w)
    (h : RobinReducedProductChecks r tail u v w) :
    RobinFiniteProductChecks r := by
  unfold RobinFiniteProductChecks
  rw [hCuts]
  simp only [robinBoxProduct_cons c tail, Nat.reduceAdd, pow_one]
  rw [hNum, hDen, hBase]
  exact h
theorem RobinFiniteProductChecks.of_first_layer_blocks
    {r : RobinFiniteRow} {c : Nat} {tail : List Nat} {bs : List RobinPrimeProductBlock}
    (hCuts : r.cuts = c :: tail)
    (hCover : RobinPrimeBlocksCover 0 (c + 1) bs)
    (hBlocks : forall b, Membership.mem bs b -> RobinPrimeProductBlockChecks b)
    (h : RobinReducedProductChecks r tail
      (bs.map RobinPrimeProductBlock.numerator).prod
      (bs.map RobinPrimeProductBlock.denominator).prod
      (bs.map RobinPrimeProductBlock.baseProduct).prod) :
    RobinFiniteProductChecks r := by
  apply RobinFiniteProductChecks.of_first_layer_products hCuts
  . exact hCover.prime_prefix _ _ (fun b hb => (hBlocks b hb).numerator_eq)
  . exact hCover.prime_prefix _ _ (fun b hb => (hBlocks b hb).denominator_eq)
  . exact hCover.prime_prefix _ _ (fun b hb => (hBlocks b hb).baseProduct_eq)
  . exact h
end Robin1984
end S_37

section S_38
namespace Robin1984
def robinFiniteRow00 : RobinFiniteRow where
  lo := (336 / 25)
  hi := (22117363 / 1000000)
  lambda := (9771914406623 / 500000000000000)
  gainUpper := (5141587823941 / 1000000000000)
  heightMantissa := (11486475 / 8388608)
  logLoLower := (1299117667 / 500000000)
  logHiLower := (619272591 / 200000000)
  heightExponent := 28
  cuts := [17, 5, 3, 2, 2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow00_checks : RobinFiniteRowChecks robinFiniteRow00 := by
  decide +kernel
end Robin1984
end S_38

section S_39
namespace Robin1984
def robinFiniteRow01 : RobinFiniteRow where
  lo := (22117363 / 1000000)
  hi := (35788699 / 1000000)
  lambda := (2565510579241 / 250000000000000)
  gainUpper := (5692332166421 / 1000000000000)
  heightMantissa := (5019589575 / 4294967296)
  logLoLower := (619272591 / 200000000)
  logHiLower := (894408043 / 250000000)
  heightExponent := 38
  cuts := [28, 6, 3, 2, 2, 2]
def robinFiniteRow01Blocks : List RobinPrimeProductBlock := [
  robinPrimeBlock000,
  robinPrimeBlock001]
theorem robinFiniteRow01Blocks_checks :
    forall b, Membership.mem robinFiniteRow01Blocks b -> RobinPrimeProductBlockChecks b := by
  intro b hb
  simp only [robinFiniteRow01Blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with hb | hb
  all_goals subst b
  . exact robinPrimeBlock000_checks
  . exact robinPrimeBlock001_checks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow01_products : RobinFiniteProductChecks robinFiniteRow01 := by
  apply RobinFiniteProductChecks.of_first_layer_blocks
    (c := 28) (tail := [6, 3, 2, 2, 2]) (bs := robinFiniteRow01Blocks) rfl
  . decide +kernel
  . exact robinFiniteRow01Blocks_checks
  . decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow01_checks : RobinFiniteRowChecks robinFiniteRow01 := by
  apply And.intro
  . decide +kernel
  . apply And.intro
    . exact robinFiniteRow01_products
    . decide +kernel
end Robin1984
end S_39

section S_40
namespace Robin1984
def robinFiniteRow02 : RobinFiniteRow where
  lo := (35788699 / 1000000)
  hi := (29149999 / 500000)
  lambda := (5519615043151 / 1000000000000000)
  gainUpper := (3371325800503 / 500000000000)
  heightMantissa := (6181604729214089175 / 4611686018427387904)
  logLoLower := (894408043 / 250000000)
  logHiLower := (2032801029 / 500000000)
  heightExponent := 69
  cuts := [46, 8, 4, 3, 2, 2, 2]
def robinFiniteRow02Blocks : List RobinPrimeProductBlock := [
  robinPrimeBlock000,
  robinPrimeBlock001,
  robinPrimeBlock002]
theorem robinFiniteRow02Blocks_checks :
    forall b, Membership.mem robinFiniteRow02Blocks b -> RobinPrimeProductBlockChecks b := by
  intro b hb
  simp only [robinFiniteRow02Blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with hb | hb | hb
  all_goals subst b
  . exact robinPrimeBlock000_checks
  . exact robinPrimeBlock001_checks
  . exact robinPrimeBlock002_checks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow02_products : RobinFiniteProductChecks robinFiniteRow02 := by
  apply RobinFiniteProductChecks.of_first_layer_blocks
    (c := 46) (tail := [8, 4, 3, 2, 2, 2]) (bs := robinFiniteRow02Blocks) rfl
  . decide +kernel
  . exact robinFiniteRow02Blocks_checks
  . decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow02_checks : RobinFiniteRowChecks robinFiniteRow02 := by
  apply And.intro
  . decide +kernel
  . apply And.intro
    . exact robinFiniteRow02_products
    . decide +kernel
end Robin1984
end S_40

section S_41
namespace Robin1984
def robinFiniteRow03 : RobinFiniteRow where
  lo := (29149999 / 500000)
  hi := (47544747 / 500000)
  lambda := (3004424868557 / 1000000000000000)
  gainUpper := (767256912829 / 100000000000)
  heightMantissa := (30083315737470684755 / 18446744073709551616)
  logLoLower := (2032801029 / 500000000)
  logHiLower := (4554818489 / 1000000000)
  heightExponent := 116
  cuts := [76, 11, 5, 3, 2, 2, 2]
def robinFiniteRow03Blocks : List RobinPrimeProductBlock := [
  robinPrimeBlock000,
  robinPrimeBlock001,
  robinPrimeBlock002,
  robinPrimeBlock003]
theorem robinFiniteRow03Blocks_checks :
    forall b, Membership.mem robinFiniteRow03Blocks b -> RobinPrimeProductBlockChecks b := by
  intro b hb
  simp only [robinFiniteRow03Blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with hb | hb | hb | hb
  all_goals subst b
  . exact robinPrimeBlock000_checks
  . exact robinPrimeBlock001_checks
  . exact robinPrimeBlock002_checks
  . exact robinPrimeBlock003_checks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow03_products : RobinFiniteProductChecks robinFiniteRow03 := by
  apply RobinFiniteProductChecks.of_first_layer_blocks
    (c := 76) (tail := [11, 5, 3, 2, 2, 2]) (bs := robinFiniteRow03Blocks) rfl
  . decide +kernel
  . exact robinFiniteRow03Blocks_checks
  . decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow03_checks : RobinFiniteRowChecks robinFiniteRow03 := by
  apply And.intro
  . decide +kernel
  . apply And.intro
    . exact robinFiniteRow03_products
    . decide +kernel
end Robin1984
end S_41

section S_42
namespace Robin1984
def robinFiniteRow04 : RobinFiniteRow where
  lo := (47544747 / 500000)
  hi := (146801491 / 1000000)
  lambda := (1724212981141 / 1000000000000000)
  gainUpper := (1700882877263 / 200000000000)
  heightMantissa := (24680549958221430113 / 18446744073709551616)
  logLoLower := (4554818489 / 1000000000)
  logHiLower := (4989081271 / 1000000000)
  heightExponent := 182
  cuts := [120, 14, 6, 4, 3, 2, 2, 2]
def robinFiniteRow04Blocks : List RobinPrimeProductBlock := [
  robinPrimeBlock000,
  robinPrimeBlock001,
  robinPrimeBlock002,
  robinPrimeBlock003,
  robinPrimeBlock004]
theorem robinFiniteRow04Blocks_checks :
    forall b, Membership.mem robinFiniteRow04Blocks b -> RobinPrimeProductBlockChecks b := by
  intro b hb
  simp only [robinFiniteRow04Blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with hb | hb | hb | hb | hb
  all_goals subst b
  . exact robinPrimeBlock000_checks
  . exact robinPrimeBlock001_checks
  . exact robinPrimeBlock002_checks
  . exact robinPrimeBlock003_checks
  . exact robinPrimeBlock004_checks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow04_products : RobinFiniteProductChecks robinFiniteRow04 := by
  apply RobinFiniteProductChecks.of_first_layer_blocks
    (c := 120) (tail := [14, 6, 4, 3, 2, 2, 2]) (bs := robinFiniteRow04Blocks) rfl
  . decide +kernel
  . exact robinFiniteRow04Blocks_checks
  . decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow04_checks : RobinFiniteRowChecks robinFiniteRow04 := by
  apply And.intro
  . decide +kernel
  . apply And.intro
    . exact robinFiniteRow04_products
    . decide +kernel
end Robin1984
end S_42

section S_43
namespace Robin1984
def robinFiniteRow05 : RobinFiniteRow where
  lo := (146801491 / 1000000)
  hi := (111686563 / 500000)
  lambda := (8278925801 / 8000000000000)
  gainUpper := (4630388083099 / 500000000000)
  heightMantissa := (12659228613027413269 / 9223372036854775808)
  logLoLower := (4989081271 / 1000000000)
  logHiLower := (2704421791 / 500000000)
  heightExponent := 277
  cuts := [184, 17, 7, 4, 3, 2, 2, 2, 2]
def robinFiniteRow05Blocks : List RobinPrimeProductBlock := [
  robinPrimeBlock000,
  robinPrimeBlock001,
  robinPrimeBlock002,
  robinPrimeBlock003,
  robinPrimeBlock004,
  robinPrimeBlock005]
theorem robinFiniteRow05Blocks_checks :
    forall b, Membership.mem robinFiniteRow05Blocks b -> RobinPrimeProductBlockChecks b := by
  intro b hb
  simp only [robinFiniteRow05Blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with hb | hb | hb | hb | hb | hb
  all_goals subst b
  . exact robinPrimeBlock000_checks
  . exact robinPrimeBlock001_checks
  . exact robinPrimeBlock002_checks
  . exact robinPrimeBlock003_checks
  . exact robinPrimeBlock004_checks
  . exact robinPrimeBlock005_checks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow05_products : RobinFiniteProductChecks robinFiniteRow05 := by
  apply RobinFiniteProductChecks.of_first_layer_blocks
    (c := 184) (tail := [17, 7, 4, 3, 2, 2, 2, 2]) (bs := robinFiniteRow05Blocks) rfl
  . decide +kernel
  . exact robinFiniteRow05Blocks_checks
  . decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow05_checks : RobinFiniteRowChecks robinFiniteRow05 := by
  apply And.intro
  . decide +kernel
  . apply And.intro
    . exact robinFiniteRow05_products
    . decide +kernel
end Robin1984
end S_43

section S_44
namespace Robin1984
def robinFiniteRow06 : RobinFiniteRow where
  lo := (111686563 / 500000)
  hi := (163594351 / 500000)
  lambda := (80829194299 / 125000000000000)
  gainUpper := (9985855626483 / 1000000000000)
  heightMantissa := (9719554276707939449 / 9223372036854775808)
  logLoLower := (2704421791 / 500000000)
  logHiLower := (5790537073 / 1000000000)
  heightExponent := 412
  cuts := [274, 21, 8, 5, 3, 3, 2, 2, 2, 2]
def robinFiniteRow06Blocks : List RobinPrimeProductBlock := [
  robinPrimeBlock000,
  robinPrimeBlock001,
  robinPrimeBlock002,
  robinPrimeBlock003,
  robinPrimeBlock004,
  robinPrimeBlock005,
  robinPrimeBlock006]
theorem robinFiniteRow06Blocks_checks :
    forall b, Membership.mem robinFiniteRow06Blocks b -> RobinPrimeProductBlockChecks b := by
  intro b hb
  simp only [robinFiniteRow06Blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with hb | hb | hb | hb | hb | hb | hb
  all_goals subst b
  . exact robinPrimeBlock000_checks
  . exact robinPrimeBlock001_checks
  . exact robinPrimeBlock002_checks
  . exact robinPrimeBlock003_checks
  . exact robinPrimeBlock004_checks
  . exact robinPrimeBlock005_checks
  . exact robinPrimeBlock006_checks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow06_products : RobinFiniteProductChecks robinFiniteRow06 := by
  apply RobinFiniteProductChecks.of_first_layer_blocks
    (c := 274) (tail := [21, 8, 5, 3, 3, 2, 2, 2, 2]) (bs := robinFiniteRow06Blocks) rfl
  . decide +kernel
  . exact robinFiniteRow06Blocks_checks
  . decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow06_checks : RobinFiniteRowChecks robinFiniteRow06 := by
  apply And.intro
  . decide +kernel
  . apply And.intro
    . exact robinFiniteRow06_products
    . decide +kernel
end Robin1984
end S_44

section S_45
namespace Robin1984
def robinFiniteRow07 : RobinFiniteRow where
  lo := (163594351 / 500000)
  hi := (464815043 / 1000000)
  lambda := (422180858753 / 1000000000000000)
  gainUpper := (5297643593427 / 500000000000)
  heightMantissa := (30938683420670908437 / 18446744073709551616)
  logLoLower := (5790537073 / 1000000000)
  logHiLower := (383852473 / 62500000)
  heightExponent := 575
  cuts := [395, 26, 9, 5, 4, 3, 2, 2, 2, 2]
def robinFiniteRow07Blocks : List RobinPrimeProductBlock := [
  robinPrimeBlock000,
  robinPrimeBlock001,
  robinPrimeBlock002,
  robinPrimeBlock003,
  robinPrimeBlock004,
  robinPrimeBlock005,
  robinPrimeBlock006,
  robinPrimeBlock007]
theorem robinFiniteRow07Blocks_checks :
    forall b, Membership.mem robinFiniteRow07Blocks b -> RobinPrimeProductBlockChecks b := by
  intro b hb
  simp only [robinFiniteRow07Blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with hb | hb | hb | hb | hb | hb | hb | hb
  all_goals subst b
  . exact robinPrimeBlock000_checks
  . exact robinPrimeBlock001_checks
  . exact robinPrimeBlock002_checks
  . exact robinPrimeBlock003_checks
  . exact robinPrimeBlock004_checks
  . exact robinPrimeBlock005_checks
  . exact robinPrimeBlock006_checks
  . exact robinPrimeBlock007_checks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow07_products : RobinFiniteProductChecks robinFiniteRow07 := by
  apply RobinFiniteProductChecks.of_first_layer_blocks
    (c := 395) (tail := [26, 9, 5, 4, 3, 2, 2, 2, 2]) (bs := robinFiniteRow07Blocks) rfl
  . decide +kernel
  . exact robinFiniteRow07Blocks_checks
  . decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow07_checks : RobinFiniteRowChecks robinFiniteRow07 := by
  apply And.intro
  . decide +kernel
  . apply And.intro
    . exact robinFiniteRow07_products
    . decide +kernel
end Robin1984
end S_45

section S_46
namespace Robin1984
def robinFiniteRow08 : RobinFiniteRow where
  lo := (464815043 / 1000000)
  hi := (130165559 / 200000)
  lambda := (70868018799 / 250000000000000)
  gainUpper := (11213775422259 / 1000000000000)
  heightMantissa := (31050297113955205021 / 18446744073709551616)
  logLoLower := (383852473 / 62500000)
  logHiLower := (3239122541 / 500000000)
  heightExponent := 811
  cuts := [557, 31, 11, 6, 4, 3, 2, 2, 2, 2, 2]
def robinFiniteRow08Blocks : List RobinPrimeProductBlock := [
  robinPrimeBlock000,
  robinPrimeBlock001,
  robinPrimeBlock002,
  robinPrimeBlock003,
  robinPrimeBlock004,
  robinPrimeBlock005,
  robinPrimeBlock006,
  robinPrimeBlock007,
  robinPrimeBlock008]
theorem robinFiniteRow08Blocks_checks :
    forall b, Membership.mem robinFiniteRow08Blocks b -> RobinPrimeProductBlockChecks b := by
  intro b hb
  simp only [robinFiniteRow08Blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb
  all_goals subst b
  . exact robinPrimeBlock000_checks
  . exact robinPrimeBlock001_checks
  . exact robinPrimeBlock002_checks
  . exact robinPrimeBlock003_checks
  . exact robinPrimeBlock004_checks
  . exact robinPrimeBlock005_checks
  . exact robinPrimeBlock006_checks
  . exact robinPrimeBlock007_checks
  . exact robinPrimeBlock008_checks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow08_products : RobinFiniteProductChecks robinFiniteRow08 := by
  apply RobinFiniteProductChecks.of_first_layer_blocks
    (c := 557) (tail := [31, 11, 6, 4, 3, 2, 2, 2, 2, 2]) (bs := robinFiniteRow08Blocks) rfl
  . decide +kernel
  . exact robinFiniteRow08Blocks_checks
  . decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow08_checks : RobinFiniteRowChecks robinFiniteRow08 := by
  apply And.intro
  . decide +kernel
  . apply And.intro
    . exact robinFiniteRow08_products
    . decide +kernel
end Robin1984
end S_46

section S_47
namespace Robin1984
def robinFiniteRow09 : RobinFiniteRow where
  lo := (130165559 / 200000)
  hi := (893036263 / 1000000)
  lambda := (38967393937 / 200000000000000)
  gainUpper := (11822336604089 / 1000000000000)
  heightMantissa := (33931930940556882121 / 18446744073709551616)
  logLoLower := (3239122541 / 500000000)
  logHiLower := (6794627187 / 1000000000)
  heightExponent := 1136
  cuts := [771, 37, 12, 6, 4, 3, 3, 2, 2, 2, 2]
def robinFiniteRow09Blocks : List RobinPrimeProductBlock := [
  robinPrimeBlock000,
  robinPrimeBlock001,
  robinPrimeBlock002,
  robinPrimeBlock003,
  robinPrimeBlock004,
  robinPrimeBlock005,
  robinPrimeBlock006,
  robinPrimeBlock007,
  robinPrimeBlock008,
  robinPrimeBlock009]
theorem robinFiniteRow09Blocks_checks :
    forall b, Membership.mem robinFiniteRow09Blocks b -> RobinPrimeProductBlockChecks b := by
  intro b hb
  simp only [robinFiniteRow09Blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  all_goals subst b
  . exact robinPrimeBlock000_checks
  . exact robinPrimeBlock001_checks
  . exact robinPrimeBlock002_checks
  . exact robinPrimeBlock003_checks
  . exact robinPrimeBlock004_checks
  . exact robinPrimeBlock005_checks
  . exact robinPrimeBlock006_checks
  . exact robinPrimeBlock007_checks
  . exact robinPrimeBlock008_checks
  . exact robinPrimeBlock009_checks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow09_products : RobinFiniteProductChecks robinFiniteRow09 := by
  apply RobinFiniteProductChecks.of_first_layer_blocks
    (c := 771) (tail := [37, 12, 6, 4, 3, 3, 2, 2, 2, 2]) (bs := robinFiniteRow09Blocks) rfl
  . decide +kernel
  . exact robinFiniteRow09Blocks_checks
  . decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow09_checks : RobinFiniteRowChecks robinFiniteRow09 := by
  apply And.intro
  . decide +kernel
  . apply And.intro
    . exact robinFiniteRow09_products
    . decide +kernel
end Robin1984
end S_47

section S_48
namespace Robin1984
def robinFiniteRow10 : RobinFiniteRow where
  lo := (893036263 / 1000000)
  hi := (240770673 / 200000)
  lambda := (137136588803 / 1000000000000000)
  gainUpper := (2474097213021 / 200000000000)
  heightMantissa := (15720314978617663807 / 9223372036854775808)
  logLoLower := (6794627187 / 1000000000)
  logHiLower := (7093282827 / 1000000000)
  heightExponent := 1540
  cuts := [1048, 43, 13, 7, 5, 3, 3, 2, 2, 2, 2, 2]
def robinFiniteRow10Blocks : List RobinPrimeProductBlock := [
  robinPrimeBlock000,
  robinPrimeBlock001,
  robinPrimeBlock002,
  robinPrimeBlock003,
  robinPrimeBlock004,
  robinPrimeBlock005,
  robinPrimeBlock006,
  robinPrimeBlock007,
  robinPrimeBlock008,
  robinPrimeBlock009,
  robinPrimeBlock010,
  robinPrimeBlock011]
theorem robinFiniteRow10Blocks_checks :
    forall b, Membership.mem robinFiniteRow10Blocks b -> RobinPrimeProductBlockChecks b := by
  intro b hb
  simp only [robinFiniteRow10Blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  all_goals subst b
  . exact robinPrimeBlock000_checks
  . exact robinPrimeBlock001_checks
  . exact robinPrimeBlock002_checks
  . exact robinPrimeBlock003_checks
  . exact robinPrimeBlock004_checks
  . exact robinPrimeBlock005_checks
  . exact robinPrimeBlock006_checks
  . exact robinPrimeBlock007_checks
  . exact robinPrimeBlock008_checks
  . exact robinPrimeBlock009_checks
  . exact robinPrimeBlock010_checks
  . exact robinPrimeBlock011_checks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow10_products : RobinFiniteProductChecks robinFiniteRow10 := by
  apply RobinFiniteProductChecks.of_first_layer_blocks
    (c := 1048) (tail := [43, 13, 7, 5, 3, 3, 2, 2, 2, 2, 2]) (bs := robinFiniteRow10Blocks) rfl
  . decide +kernel
  . exact robinFiniteRow10Blocks_checks
  . decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow10_checks : RobinFiniteRowChecks robinFiniteRow10 := by
  apply And.intro
  . decide +kernel
  . apply And.intro
    . exact robinFiniteRow10_products
    . decide +kernel
end Robin1984
end S_48

section S_49
namespace Robin1984
def robinFiniteRow11 : RobinFiniteRow where
  lo := (240770673 / 200000)
  hi := (63176719 / 40000)
  lambda := (99275427189 / 1000000000000000)
  gainUpper := (6429631547689 / 500000000000)
  heightMantissa := (2443405932771137419 / 2305843009213693952)
  logLoLower := (7093282827 / 1000000000)
  logHiLower := (3682405843 / 500000000)
  heightExponent := 2017
  cuts := [1391, 50, 15, 8, 5, 4, 3, 2, 2, 2, 2, 2]
def robinFiniteRow11Blocks : List RobinPrimeProductBlock := [
  robinPrimeBlock000,
  robinPrimeBlock001,
  robinPrimeBlock002,
  robinPrimeBlock003,
  robinPrimeBlock004,
  robinPrimeBlock005,
  robinPrimeBlock006,
  robinPrimeBlock007,
  robinPrimeBlock008,
  robinPrimeBlock009,
  robinPrimeBlock010,
  robinPrimeBlock011,
  robinPrimeBlock012]
theorem robinFiniteRow11Blocks_checks :
    forall b, Membership.mem robinFiniteRow11Blocks b -> RobinPrimeProductBlockChecks b := by
  intro b hb
  simp only [robinFiniteRow11Blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  all_goals subst b
  . exact robinPrimeBlock000_checks
  . exact robinPrimeBlock001_checks
  . exact robinPrimeBlock002_checks
  . exact robinPrimeBlock003_checks
  . exact robinPrimeBlock004_checks
  . exact robinPrimeBlock005_checks
  . exact robinPrimeBlock006_checks
  . exact robinPrimeBlock007_checks
  . exact robinPrimeBlock008_checks
  . exact robinPrimeBlock009_checks
  . exact robinPrimeBlock010_checks
  . exact robinPrimeBlock011_checks
  . exact robinPrimeBlock012_checks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow11_products : RobinFiniteProductChecks robinFiniteRow11 := by
  apply RobinFiniteProductChecks.of_first_layer_blocks
    (c := 1391) (tail := [50, 15, 8, 5, 4, 3, 2, 2, 2, 2, 2]) (bs := robinFiniteRow11Blocks) rfl
  . decide +kernel
  . exact robinFiniteRow11Blocks_checks
  . decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow11_checks : RobinFiniteRowChecks robinFiniteRow11 := by
  apply And.intro
  . decide +kernel
  . apply And.intro
    . exact robinFiniteRow11_products
    . decide +kernel
end Robin1984
end S_49

section S_50
namespace Robin1984
def robinFiniteRow12 : RobinFiniteRow where
  lo := (63176719 / 40000)
  hi := (2035337871 / 1000000)
  lambda := (73775311097 / 1000000000000000)
  gainUpper := (6672846362753 / 500000000000)
  heightMantissa := (19729626364661406045 / 18446744073709551616)
  logLoLower := (3682405843 / 500000000)
  logHiLower := (7618417113 / 1000000000)
  heightExponent := 2642
  cuts := [1806, 57, 16, 8, 5, 4, 3, 3, 2, 2, 2, 2, 2]
def robinFiniteRow12Blocks : List RobinPrimeProductBlock := [
  robinPrimeBlock000,
  robinPrimeBlock001,
  robinPrimeBlock002,
  robinPrimeBlock003,
  robinPrimeBlock004,
  robinPrimeBlock005,
  robinPrimeBlock006,
  robinPrimeBlock007,
  robinPrimeBlock008,
  robinPrimeBlock009,
  robinPrimeBlock010,
  robinPrimeBlock011,
  robinPrimeBlock012,
  robinPrimeBlock013]
theorem robinFiniteRow12Blocks_checks :
    forall b, Membership.mem robinFiniteRow12Blocks b -> RobinPrimeProductBlockChecks b := by
  intro b hb
  simp only [robinFiniteRow12Blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  all_goals subst b
  . exact robinPrimeBlock000_checks
  . exact robinPrimeBlock001_checks
  . exact robinPrimeBlock002_checks
  . exact robinPrimeBlock003_checks
  . exact robinPrimeBlock004_checks
  . exact robinPrimeBlock005_checks
  . exact robinPrimeBlock006_checks
  . exact robinPrimeBlock007_checks
  . exact robinPrimeBlock008_checks
  . exact robinPrimeBlock009_checks
  . exact robinPrimeBlock010_checks
  . exact robinPrimeBlock011_checks
  . exact robinPrimeBlock012_checks
  . exact robinPrimeBlock013_checks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow12_products : RobinFiniteProductChecks robinFiniteRow12 := by
  apply RobinFiniteProductChecks.of_first_layer_blocks
    (c := 1806) (tail := [57, 16, 8, 5, 4, 3, 3, 2, 2, 2, 2, 2]) (bs := robinFiniteRow12Blocks) rfl
  . decide +kernel
  . exact robinFiniteRow12Blocks_checks
  . decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow12_checks : RobinFiniteRowChecks robinFiniteRow12 := by
  apply And.intro
  . decide +kernel
  . apply And.intro
    . exact robinFiniteRow12_products
    . decide +kernel
end Robin1984
end S_50

section S_51
namespace Robin1984
def robinFiniteRow13 : RobinFiniteRow where
  lo := (2035337871 / 1000000)
  hi := (518900301 / 200000)
  lambda := (11152011487 / 200000000000000)
  gainUpper := (13784169975911 / 1000000000000)
  heightMantissa := (29021999988660336459 / 18446744073709551616)
  logLoLower := (7618417113 / 1000000000)
  logHiLower := (7861149677 / 1000000000)
  heightExponent := 3373
  cuts := [2314, 65, 18, 9, 6, 4, 3, 3, 2, 2, 2, 2, 2]
def robinFiniteRow13Blocks : List RobinPrimeProductBlock := [
  robinPrimeBlock000,
  robinPrimeBlock001,
  robinPrimeBlock002,
  robinPrimeBlock003,
  robinPrimeBlock004,
  robinPrimeBlock005,
  robinPrimeBlock006,
  robinPrimeBlock007,
  robinPrimeBlock008,
  robinPrimeBlock009,
  robinPrimeBlock010,
  robinPrimeBlock011,
  robinPrimeBlock012,
  robinPrimeBlock013,
  robinPrimeBlock014,
  robinPrimeBlock015]
theorem robinFiniteRow13Blocks_checks :
    forall b, Membership.mem robinFiniteRow13Blocks b -> RobinPrimeProductBlockChecks b := by
  intro b hb
  simp only [robinFiniteRow13Blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  all_goals subst b
  . exact robinPrimeBlock000_checks
  . exact robinPrimeBlock001_checks
  . exact robinPrimeBlock002_checks
  . exact robinPrimeBlock003_checks
  . exact robinPrimeBlock004_checks
  . exact robinPrimeBlock005_checks
  . exact robinPrimeBlock006_checks
  . exact robinPrimeBlock007_checks
  . exact robinPrimeBlock008_checks
  . exact robinPrimeBlock009_checks
  . exact robinPrimeBlock010_checks
  . exact robinPrimeBlock011_checks
  . exact robinPrimeBlock012_checks
  . exact robinPrimeBlock013_checks
  . exact robinPrimeBlock014_checks
  . exact robinPrimeBlock015_checks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow13_products : RobinFiniteProductChecks robinFiniteRow13 := by
  apply RobinFiniteProductChecks.of_first_layer_blocks
    (c := 2314) (tail := [65, 18, 9, 6, 4, 3, 3, 2, 2, 2, 2, 2]) (bs := robinFiniteRow13Blocks) rfl
  . decide +kernel
  . exact robinFiniteRow13Blocks_checks
  . decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow13_checks : RobinFiniteRowChecks robinFiniteRow13 := by
  apply And.intro
  . decide +kernel
  . apply And.intro
    . exact robinFiniteRow13_products
    . decide +kernel
end Robin1984
end S_51

section S_52
namespace Robin1984
def robinFiniteRow14 : RobinFiniteRow where
  lo := (518900301 / 200000)
  hi := (815385537 / 250000)
  lambda := (42786768497 / 1000000000000000)
  gainUpper := (1421791828229 / 100000000000)
  heightMantissa := (12095416622684725185 / 9223372036854775808)
  logLoLower := (7861149677 / 1000000000)
  logHiLower := (8089955413 / 1000000000)
  heightExponent := 4294
  cuts := [2927, 73, 19, 9, 6, 4, 3, 3, 2, 2, 2, 2, 2, 2]
def robinFiniteRow14Blocks : List RobinPrimeProductBlock := [
  robinPrimeBlock000,
  robinPrimeBlock001,
  robinPrimeBlock002,
  robinPrimeBlock003,
  robinPrimeBlock004,
  robinPrimeBlock005,
  robinPrimeBlock006,
  robinPrimeBlock007,
  robinPrimeBlock008,
  robinPrimeBlock009,
  robinPrimeBlock010,
  robinPrimeBlock011,
  robinPrimeBlock012,
  robinPrimeBlock013,
  robinPrimeBlock014,
  robinPrimeBlock015,
  robinPrimeBlock016]
theorem robinFiniteRow14Blocks_checks :
    forall b, Membership.mem robinFiniteRow14Blocks b -> RobinPrimeProductBlockChecks b := by
  intro b hb
  simp only [robinFiniteRow14Blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  all_goals subst b
  . exact robinPrimeBlock000_checks
  . exact robinPrimeBlock001_checks
  . exact robinPrimeBlock002_checks
  . exact robinPrimeBlock003_checks
  . exact robinPrimeBlock004_checks
  . exact robinPrimeBlock005_checks
  . exact robinPrimeBlock006_checks
  . exact robinPrimeBlock007_checks
  . exact robinPrimeBlock008_checks
  . exact robinPrimeBlock009_checks
  . exact robinPrimeBlock010_checks
  . exact robinPrimeBlock011_checks
  . exact robinPrimeBlock012_checks
  . exact robinPrimeBlock013_checks
  . exact robinPrimeBlock014_checks
  . exact robinPrimeBlock015_checks
  . exact robinPrimeBlock016_checks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow14_products : RobinFiniteProductChecks robinFiniteRow14 := by
  apply RobinFiniteProductChecks.of_first_layer_blocks
    (c := 2927) (tail := [73, 19, 9, 6, 4, 3, 3, 2, 2, 2, 2, 2, 2]) (bs := robinFiniteRow14Blocks) rfl
  . decide +kernel
  . exact robinFiniteRow14Blocks_checks
  . decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow14_checks : RobinFiniteRowChecks robinFiniteRow14 := by
  apply And.intro
  . decide +kernel
  . apply And.intro
    . exact robinFiniteRow14_products
    . decide +kernel
end Robin1984
end S_52

section S_53
namespace Robin1984
def robinFiniteRow15 : RobinFiniteRow where
  lo := (815385537 / 250000)
  hi := (406392661 / 100000)
  lambda := (6654185407 / 200000000000000)
  gainUpper := (91279065703 / 6250000000)
  heightMantissa := (97982466908525699 / 72057594037927936)
  logLoLower := (8089955413 / 1000000000)
  logHiLower := (8309904929 / 1000000000)
  heightExponent := 5329
  cuts := [3662, 82, 21, 10, 6, 4, 3, 3, 2, 2, 2, 2, 2, 2]
def robinFiniteRow15Blocks : List RobinPrimeProductBlock := [
  robinPrimeBlock000,
  robinPrimeBlock001,
  robinPrimeBlock002,
  robinPrimeBlock003,
  robinPrimeBlock004,
  robinPrimeBlock005,
  robinPrimeBlock006,
  robinPrimeBlock007,
  robinPrimeBlock008,
  robinPrimeBlock009,
  robinPrimeBlock010,
  robinPrimeBlock011,
  robinPrimeBlock012,
  robinPrimeBlock013,
  robinPrimeBlock014,
  robinPrimeBlock015,
  robinPrimeBlock016,
  robinPrimeBlock017,
  robinPrimeBlock018]
theorem robinFiniteRow15Blocks_checks :
    forall b, Membership.mem robinFiniteRow15Blocks b -> RobinPrimeProductBlockChecks b := by
  intro b hb
  simp only [robinFiniteRow15Blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  all_goals subst b
  . exact robinPrimeBlock000_checks
  . exact robinPrimeBlock001_checks
  . exact robinPrimeBlock002_checks
  . exact robinPrimeBlock003_checks
  . exact robinPrimeBlock004_checks
  . exact robinPrimeBlock005_checks
  . exact robinPrimeBlock006_checks
  . exact robinPrimeBlock007_checks
  . exact robinPrimeBlock008_checks
  . exact robinPrimeBlock009_checks
  . exact robinPrimeBlock010_checks
  . exact robinPrimeBlock011_checks
  . exact robinPrimeBlock012_checks
  . exact robinPrimeBlock013_checks
  . exact robinPrimeBlock014_checks
  . exact robinPrimeBlock015_checks
  . exact robinPrimeBlock016_checks
  . exact robinPrimeBlock017_checks
  . exact robinPrimeBlock018_checks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow15_products : RobinFiniteProductChecks robinFiniteRow15 := by
  apply RobinFiniteProductChecks.of_first_layer_blocks
    (c := 3662) (tail := [82, 21, 10, 6, 4, 3, 3, 2, 2, 2, 2, 2, 2]) (bs := robinFiniteRow15Blocks) rfl
  . decide +kernel
  . exact robinFiniteRow15Blocks_checks
  . decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow15_checks : RobinFiniteRowChecks robinFiniteRow15 := by
  apply And.intro
  . decide +kernel
  . apply And.intro
    . exact robinFiniteRow15_products
    . decide +kernel
end Robin1984
end S_53

section S_54
namespace Robin1984
def robinFiniteRow16 : RobinFiniteRow where
  lo := (406392661 / 100000)
  hi := (1248690297 / 250000)
  lambda := (2622639723 / 100000000000000)
  gainUpper := (7493566089191 / 500000000000)
  heightMantissa := (32862165079507178585 / 18446744073709551616)
  logLoLower := (8309904929 / 1000000000)
  logHiLower := (4258072439 / 500000000)
  heightExponent := 6593
  cuts := [4528, 91, 22, 10, 6, 5, 4, 3, 3, 2, 2, 2, 2, 2]
def robinFiniteRow16Blocks : List RobinPrimeProductBlock := [
  robinPrimeBlock000,
  robinPrimeBlock001,
  robinPrimeBlock002,
  robinPrimeBlock003,
  robinPrimeBlock004,
  robinPrimeBlock005,
  robinPrimeBlock006,
  robinPrimeBlock007,
  robinPrimeBlock008,
  robinPrimeBlock009,
  robinPrimeBlock010,
  robinPrimeBlock011,
  robinPrimeBlock012,
  robinPrimeBlock013,
  robinPrimeBlock014,
  robinPrimeBlock015,
  robinPrimeBlock016,
  robinPrimeBlock017,
  robinPrimeBlock018,
  robinPrimeBlock019,
  robinPrimeBlock020]
theorem robinFiniteRow16Blocks_checks :
    forall b, Membership.mem robinFiniteRow16Blocks b -> RobinPrimeProductBlockChecks b := by
  intro b hb
  simp only [robinFiniteRow16Blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  all_goals subst b
  . exact robinPrimeBlock000_checks
  . exact robinPrimeBlock001_checks
  . exact robinPrimeBlock002_checks
  . exact robinPrimeBlock003_checks
  . exact robinPrimeBlock004_checks
  . exact robinPrimeBlock005_checks
  . exact robinPrimeBlock006_checks
  . exact robinPrimeBlock007_checks
  . exact robinPrimeBlock008_checks
  . exact robinPrimeBlock009_checks
  . exact robinPrimeBlock010_checks
  . exact robinPrimeBlock011_checks
  . exact robinPrimeBlock012_checks
  . exact robinPrimeBlock013_checks
  . exact robinPrimeBlock014_checks
  . exact robinPrimeBlock015_checks
  . exact robinPrimeBlock016_checks
  . exact robinPrimeBlock017_checks
  . exact robinPrimeBlock018_checks
  . exact robinPrimeBlock019_checks
  . exact robinPrimeBlock020_checks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow16_products : RobinFiniteProductChecks robinFiniteRow16 := by
  apply RobinFiniteProductChecks.of_first_layer_blocks
    (c := 4528) (tail := [91, 22, 10, 6, 5, 4, 3, 3, 2, 2, 2, 2, 2]) (bs := robinFiniteRow16Blocks) rfl
  . decide +kernel
  . exact robinFiniteRow16Blocks_checks
  . decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow16_checks : RobinFiniteRowChecks robinFiniteRow16 := by
  apply And.intro
  . decide +kernel
  . apply And.intro
    . exact robinFiniteRow16_products
    . decide +kernel
end Robin1984
end S_54

section S_55
namespace Robin1984
def robinFiniteRow17 : RobinFiniteRow where
  lo := (1248690297 / 250000)
  hi := (3045165617 / 500000)
  lambda := (20930175389 / 1000000000000000)
  gainUpper := (15346057284307 / 1000000000000)
  heightMantissa := (33170835240659712169 / 18446744073709551616)
  logLoLower := (4258072439 / 500000000)
  logHiLower := (2178614437 / 250000000)
  heightExponent := 8057
  cuts := [5542, 101, 24, 11, 7, 5, 4, 3, 3, 2, 2, 2, 2, 2, 2]
def robinFiniteRow17Blocks : List RobinPrimeProductBlock := [
  robinPrimeBlock000,
  robinPrimeBlock001,
  robinPrimeBlock002,
  robinPrimeBlock003,
  robinPrimeBlock004,
  robinPrimeBlock005,
  robinPrimeBlock006,
  robinPrimeBlock007,
  robinPrimeBlock008,
  robinPrimeBlock009,
  robinPrimeBlock010,
  robinPrimeBlock011,
  robinPrimeBlock012,
  robinPrimeBlock013,
  robinPrimeBlock014,
  robinPrimeBlock015,
  robinPrimeBlock016,
  robinPrimeBlock017,
  robinPrimeBlock018,
  robinPrimeBlock019,
  robinPrimeBlock020,
  robinPrimeBlock021,
  robinPrimeBlock022]
theorem robinFiniteRow17Blocks_checks :
    forall b, Membership.mem robinFiniteRow17Blocks b -> RobinPrimeProductBlockChecks b := by
  intro b hb
  simp only [robinFiniteRow17Blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  all_goals subst b
  . exact robinPrimeBlock000_checks
  . exact robinPrimeBlock001_checks
  . exact robinPrimeBlock002_checks
  . exact robinPrimeBlock003_checks
  . exact robinPrimeBlock004_checks
  . exact robinPrimeBlock005_checks
  . exact robinPrimeBlock006_checks
  . exact robinPrimeBlock007_checks
  . exact robinPrimeBlock008_checks
  . exact robinPrimeBlock009_checks
  . exact robinPrimeBlock010_checks
  . exact robinPrimeBlock011_checks
  . exact robinPrimeBlock012_checks
  . exact robinPrimeBlock013_checks
  . exact robinPrimeBlock014_checks
  . exact robinPrimeBlock015_checks
  . exact robinPrimeBlock016_checks
  . exact robinPrimeBlock017_checks
  . exact robinPrimeBlock018_checks
  . exact robinPrimeBlock019_checks
  . exact robinPrimeBlock020_checks
  . exact robinPrimeBlock021_checks
  . exact robinPrimeBlock022_checks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow17_products : RobinFiniteProductChecks robinFiniteRow17 := by
  apply RobinFiniteProductChecks.of_first_layer_blocks
    (c := 5542) (tail := [101, 24, 11, 7, 5, 4, 3, 3, 2, 2, 2, 2, 2, 2]) (bs := robinFiniteRow17Blocks) rfl
  . decide +kernel
  . exact robinFiniteRow17Blocks_checks
  . decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow17_checks : RobinFiniteRowChecks robinFiniteRow17 := by
  apply And.intro
  . decide +kernel
  . apply And.intro
    . exact robinFiniteRow17_products
    . decide +kernel
end Robin1984
end S_55

section S_56
namespace Robin1984
def robinFiniteRow18 : RobinFiniteRow where
  lo := (3045165617 / 500000)
  hi := (458996953 / 62500)
  lambda := (16893531041 / 1000000000000000)
  gainUpper := (392261124867 / 25000000000)
  heightMantissa := (14408981146089932433 / 9223372036854775808)
  logLoLower := (2178614437 / 250000000)
  logHiLower := (2225408073 / 250000000)
  heightExponent := 9763
  cuts := [6716, 111, 25, 12, 7, 5, 4, 3, 3, 2, 2, 2, 2, 2, 2]
def robinFiniteRow18Blocks : List RobinPrimeProductBlock := [
  robinPrimeBlock000,
  robinPrimeBlock001,
  robinPrimeBlock002,
  robinPrimeBlock003,
  robinPrimeBlock004,
  robinPrimeBlock005,
  robinPrimeBlock006,
  robinPrimeBlock007,
  robinPrimeBlock008,
  robinPrimeBlock009,
  robinPrimeBlock010,
  robinPrimeBlock011,
  robinPrimeBlock012,
  robinPrimeBlock013,
  robinPrimeBlock014,
  robinPrimeBlock015,
  robinPrimeBlock016,
  robinPrimeBlock017,
  robinPrimeBlock018,
  robinPrimeBlock019,
  robinPrimeBlock020,
  robinPrimeBlock021,
  robinPrimeBlock022,
  robinPrimeBlock023,
  robinPrimeBlock024]
theorem robinFiniteRow18Blocks_checks :
    forall b, Membership.mem robinFiniteRow18Blocks b -> RobinPrimeProductBlockChecks b := by
  intro b hb
  simp only [robinFiniteRow18Blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  all_goals subst b
  . exact robinPrimeBlock000_checks
  . exact robinPrimeBlock001_checks
  . exact robinPrimeBlock002_checks
  . exact robinPrimeBlock003_checks
  . exact robinPrimeBlock004_checks
  . exact robinPrimeBlock005_checks
  . exact robinPrimeBlock006_checks
  . exact robinPrimeBlock007_checks
  . exact robinPrimeBlock008_checks
  . exact robinPrimeBlock009_checks
  . exact robinPrimeBlock010_checks
  . exact robinPrimeBlock011_checks
  . exact robinPrimeBlock012_checks
  . exact robinPrimeBlock013_checks
  . exact robinPrimeBlock014_checks
  . exact robinPrimeBlock015_checks
  . exact robinPrimeBlock016_checks
  . exact robinPrimeBlock017_checks
  . exact robinPrimeBlock018_checks
  . exact robinPrimeBlock019_checks
  . exact robinPrimeBlock020_checks
  . exact robinPrimeBlock021_checks
  . exact robinPrimeBlock022_checks
  . exact robinPrimeBlock023_checks
  . exact robinPrimeBlock024_checks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow18_products : RobinFiniteProductChecks robinFiniteRow18 := by
  apply RobinFiniteProductChecks.of_first_layer_blocks
    (c := 6716) (tail := [111, 25, 12, 7, 5, 4, 3, 3, 2, 2, 2, 2, 2, 2]) (bs := robinFiniteRow18Blocks) rfl
  . decide +kernel
  . exact robinFiniteRow18Blocks_checks
  . decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow18_checks : RobinFiniteRowChecks robinFiniteRow18 := by
  apply And.intro
  . decide +kernel
  . apply And.intro
    . exact robinFiniteRow18_products
    . decide +kernel
end Robin1984
end S_56

section S_57
namespace Robin1984
def robinFiniteRow19 : RobinFiniteRow where
  lo := (458996953 / 62500)
  hi := (4387795691 / 500000)
  lambda := (13794103247 / 1000000000000000)
  gainUpper := (16008228581683 / 1000000000000)
  heightMantissa := (18714211614409075569 / 18446744073709551616)
  logLoLower := (2225408073 / 250000000)
  logHiLower := (9079729439 / 1000000000)
  heightExponent := 11659
  cuts := [8059, 122, 27, 12, 7, 5, 4, 3, 3, 2, 2, 2, 2, 2, 2]
def robinFiniteRow19Blocks : List RobinPrimeProductBlock := [
  robinPrimeBlock000,
  robinPrimeBlock001,
  robinPrimeBlock002,
  robinPrimeBlock003,
  robinPrimeBlock004,
  robinPrimeBlock005,
  robinPrimeBlock006,
  robinPrimeBlock007,
  robinPrimeBlock008,
  robinPrimeBlock009,
  robinPrimeBlock010,
  robinPrimeBlock011,
  robinPrimeBlock012,
  robinPrimeBlock013,
  robinPrimeBlock014,
  robinPrimeBlock015,
  robinPrimeBlock016,
  robinPrimeBlock017,
  robinPrimeBlock018,
  robinPrimeBlock019,
  robinPrimeBlock020,
  robinPrimeBlock021,
  robinPrimeBlock022,
  robinPrimeBlock023,
  robinPrimeBlock024,
  robinPrimeBlock025,
  robinPrimeBlock026]
theorem robinFiniteRow19Blocks_checks :
    forall b, Membership.mem robinFiniteRow19Blocks b -> RobinPrimeProductBlockChecks b := by
  intro b hb
  simp only [robinFiniteRow19Blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  all_goals subst b
  . exact robinPrimeBlock000_checks
  . exact robinPrimeBlock001_checks
  . exact robinPrimeBlock002_checks
  . exact robinPrimeBlock003_checks
  . exact robinPrimeBlock004_checks
  . exact robinPrimeBlock005_checks
  . exact robinPrimeBlock006_checks
  . exact robinPrimeBlock007_checks
  . exact robinPrimeBlock008_checks
  . exact robinPrimeBlock009_checks
  . exact robinPrimeBlock010_checks
  . exact robinPrimeBlock011_checks
  . exact robinPrimeBlock012_checks
  . exact robinPrimeBlock013_checks
  . exact robinPrimeBlock014_checks
  . exact robinPrimeBlock015_checks
  . exact robinPrimeBlock016_checks
  . exact robinPrimeBlock017_checks
  . exact robinPrimeBlock018_checks
  . exact robinPrimeBlock019_checks
  . exact robinPrimeBlock020_checks
  . exact robinPrimeBlock021_checks
  . exact robinPrimeBlock022_checks
  . exact robinPrimeBlock023_checks
  . exact robinPrimeBlock024_checks
  . exact robinPrimeBlock025_checks
  . exact robinPrimeBlock026_checks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow19_products : RobinFiniteProductChecks robinFiniteRow19 := by
  apply RobinFiniteProductChecks.of_first_layer_blocks
    (c := 8059) (tail := [122, 27, 12, 7, 5, 4, 3, 3, 2, 2, 2, 2, 2, 2]) (bs := robinFiniteRow19Blocks) rfl
  . decide +kernel
  . exact robinFiniteRow19Blocks_checks
  . decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow19_checks : RobinFiniteRowChecks robinFiniteRow19 := by
  apply And.intro
  . decide +kernel
  . apply And.intro
    . exact robinFiniteRow19_products
    . decide +kernel
end Robin1984
end S_57

section S_58
namespace Robin1984
def robinFiniteRow20 : RobinFiniteRow where
  lo := (4387795691 / 500000)
  hi := (10433152137 / 1000000)
  lambda := (11354367573 / 1000000000000000)
  gainUpper := (4081742288033 / 250000000000)
  heightMantissa := (35268474367176998613 / 18446744073709551616)
  logLoLower := (9079729439 / 1000000000)
  logHiLower := (9252743719 / 1000000000)
  heightExponent := 13935
  cuts := [9603, 133, 29, 13, 8, 5, 4, 3, 3, 2, 2, 2, 2, 2, 2]
def robinFiniteRow20Blocks : List RobinPrimeProductBlock := [
  robinPrimeBlock000,
  robinPrimeBlock001,
  robinPrimeBlock002,
  robinPrimeBlock003,
  robinPrimeBlock004,
  robinPrimeBlock005,
  robinPrimeBlock006,
  robinPrimeBlock007,
  robinPrimeBlock008,
  robinPrimeBlock009,
  robinPrimeBlock010,
  robinPrimeBlock011,
  robinPrimeBlock012,
  robinPrimeBlock013,
  robinPrimeBlock014,
  robinPrimeBlock015,
  robinPrimeBlock016,
  robinPrimeBlock017,
  robinPrimeBlock018,
  robinPrimeBlock019,
  robinPrimeBlock020,
  robinPrimeBlock021,
  robinPrimeBlock022,
  robinPrimeBlock023,
  robinPrimeBlock024,
  robinPrimeBlock025,
  robinPrimeBlock026,
  robinPrimeBlock027,
  robinPrimeBlock028,
  robinPrimeBlock029]
theorem robinFiniteRow20Blocks_checks :
    forall b, Membership.mem robinFiniteRow20Blocks b -> RobinPrimeProductBlockChecks b := by
  intro b hb
  simp only [robinFiniteRow20Blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  all_goals subst b
  . exact robinPrimeBlock000_checks
  . exact robinPrimeBlock001_checks
  . exact robinPrimeBlock002_checks
  . exact robinPrimeBlock003_checks
  . exact robinPrimeBlock004_checks
  . exact robinPrimeBlock005_checks
  . exact robinPrimeBlock006_checks
  . exact robinPrimeBlock007_checks
  . exact robinPrimeBlock008_checks
  . exact robinPrimeBlock009_checks
  . exact robinPrimeBlock010_checks
  . exact robinPrimeBlock011_checks
  . exact robinPrimeBlock012_checks
  . exact robinPrimeBlock013_checks
  . exact robinPrimeBlock014_checks
  . exact robinPrimeBlock015_checks
  . exact robinPrimeBlock016_checks
  . exact robinPrimeBlock017_checks
  . exact robinPrimeBlock018_checks
  . exact robinPrimeBlock019_checks
  . exact robinPrimeBlock020_checks
  . exact robinPrimeBlock021_checks
  . exact robinPrimeBlock022_checks
  . exact robinPrimeBlock023_checks
  . exact robinPrimeBlock024_checks
  . exact robinPrimeBlock025_checks
  . exact robinPrimeBlock026_checks
  . exact robinPrimeBlock027_checks
  . exact robinPrimeBlock028_checks
  . exact robinPrimeBlock029_checks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow20_products : RobinFiniteProductChecks robinFiniteRow20 := by
  apply RobinFiniteProductChecks.of_first_layer_blocks
    (c := 9603) (tail := [133, 29, 13, 8, 5, 4, 3, 3, 2, 2, 2, 2, 2, 2]) (bs := robinFiniteRow20Blocks) rfl
  . decide +kernel
  . exact robinFiniteRow20Blocks_checks
  . decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow20_checks : RobinFiniteRowChecks robinFiniteRow20 := by
  apply And.intro
  . decide +kernel
  . apply And.intro
    . exact robinFiniteRow20_products
    . decide +kernel
end Robin1984
end S_58

section S_59
namespace Robin1984
def robinFiniteRow21 : RobinFiniteRow where
  lo := (10433152137 / 1000000)
  hi := (12279993269 / 1000000)
  lambda := (2357543377 / 250000000000000)
  gainUpper := (16624666370647 / 1000000000000)
  heightMantissa := (24285045387506838059 / 18446744073709551616)
  logLoLower := (9252743719 / 1000000000)
  logHiLower := (2353931663 / 250000000)
  heightExponent := 16454
  cuts := [11356, 145, 31, 13, 8, 6, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2]
def robinFiniteRow21Blocks : List RobinPrimeProductBlock := [
  robinPrimeBlock000,
  robinPrimeBlock001,
  robinPrimeBlock002,
  robinPrimeBlock003,
  robinPrimeBlock004,
  robinPrimeBlock005,
  robinPrimeBlock006,
  robinPrimeBlock007,
  robinPrimeBlock008,
  robinPrimeBlock009,
  robinPrimeBlock010,
  robinPrimeBlock011,
  robinPrimeBlock012,
  robinPrimeBlock013,
  robinPrimeBlock014,
  robinPrimeBlock015,
  robinPrimeBlock016,
  robinPrimeBlock017,
  robinPrimeBlock018,
  robinPrimeBlock019,
  robinPrimeBlock020,
  robinPrimeBlock021,
  robinPrimeBlock022,
  robinPrimeBlock023,
  robinPrimeBlock024,
  robinPrimeBlock025,
  robinPrimeBlock026,
  robinPrimeBlock027,
  robinPrimeBlock028,
  robinPrimeBlock029,
  robinPrimeBlock030,
  robinPrimeBlock031,
  robinPrimeBlock032]
theorem robinFiniteRow21Blocks_checks :
    forall b, Membership.mem robinFiniteRow21Blocks b -> RobinPrimeProductBlockChecks b := by
  intro b hb
  simp only [robinFiniteRow21Blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  all_goals subst b
  . exact robinPrimeBlock000_checks
  . exact robinPrimeBlock001_checks
  . exact robinPrimeBlock002_checks
  . exact robinPrimeBlock003_checks
  . exact robinPrimeBlock004_checks
  . exact robinPrimeBlock005_checks
  . exact robinPrimeBlock006_checks
  . exact robinPrimeBlock007_checks
  . exact robinPrimeBlock008_checks
  . exact robinPrimeBlock009_checks
  . exact robinPrimeBlock010_checks
  . exact robinPrimeBlock011_checks
  . exact robinPrimeBlock012_checks
  . exact robinPrimeBlock013_checks
  . exact robinPrimeBlock014_checks
  . exact robinPrimeBlock015_checks
  . exact robinPrimeBlock016_checks
  . exact robinPrimeBlock017_checks
  . exact robinPrimeBlock018_checks
  . exact robinPrimeBlock019_checks
  . exact robinPrimeBlock020_checks
  . exact robinPrimeBlock021_checks
  . exact robinPrimeBlock022_checks
  . exact robinPrimeBlock023_checks
  . exact robinPrimeBlock024_checks
  . exact robinPrimeBlock025_checks
  . exact robinPrimeBlock026_checks
  . exact robinPrimeBlock027_checks
  . exact robinPrimeBlock028_checks
  . exact robinPrimeBlock029_checks
  . exact robinPrimeBlock030_checks
  . exact robinPrimeBlock031_checks
  . exact robinPrimeBlock032_checks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow21_products : RobinFiniteProductChecks robinFiniteRow21 := by
  apply RobinFiniteProductChecks.of_first_layer_blocks
    (c := 11356) (tail := [145, 31, 13, 8, 6, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2]) (bs := robinFiniteRow21Blocks) rfl
  . decide +kernel
  . exact robinFiniteRow21Blocks_checks
  . decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow21_checks : RobinFiniteRowChecks robinFiniteRow21 := by
  apply And.intro
  . decide +kernel
  . apply And.intro
    . exact robinFiniteRow21_products
    . decide +kernel
end Robin1984
end S_59

section S_60
namespace Robin1984
def robinFiniteRow22 : RobinFiniteRow where
  lo := (12279993269 / 1000000)
  hi := (179906601 / 12500)
  lambda := (1973616211 / 250000000000000)
  gainUpper := (16913595913191 / 1000000000000)
  heightMantissa := (9963771420256332031 / 9223372036854775808)
  logLoLower := (2353931663 / 250000000)
  logHiLower := (4787232233 / 500000000)
  heightExponent := 19344
  cuts := [13335, 157, 32, 14, 8, 6, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2]
def robinFiniteRow22Blocks : List RobinPrimeProductBlock := [
  robinPrimeBlock000,
  robinPrimeBlock001,
  robinPrimeBlock002,
  robinPrimeBlock003,
  robinPrimeBlock004,
  robinPrimeBlock005,
  robinPrimeBlock006,
  robinPrimeBlock007,
  robinPrimeBlock008,
  robinPrimeBlock009,
  robinPrimeBlock010,
  robinPrimeBlock011,
  robinPrimeBlock012,
  robinPrimeBlock013,
  robinPrimeBlock014,
  robinPrimeBlock015,
  robinPrimeBlock016,
  robinPrimeBlock017,
  robinPrimeBlock018,
  robinPrimeBlock019,
  robinPrimeBlock020,
  robinPrimeBlock021,
  robinPrimeBlock022,
  robinPrimeBlock023,
  robinPrimeBlock024,
  robinPrimeBlock025,
  robinPrimeBlock026,
  robinPrimeBlock027,
  robinPrimeBlock028,
  robinPrimeBlock029,
  robinPrimeBlock030,
  robinPrimeBlock031,
  robinPrimeBlock032,
  robinPrimeBlock033,
  robinPrimeBlock034,
  robinPrimeBlock035]
theorem robinFiniteRow22Blocks_checks :
    forall b, Membership.mem robinFiniteRow22Blocks b -> RobinPrimeProductBlockChecks b := by
  intro b hb
  simp only [robinFiniteRow22Blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  all_goals subst b
  . exact robinPrimeBlock000_checks
  . exact robinPrimeBlock001_checks
  . exact robinPrimeBlock002_checks
  . exact robinPrimeBlock003_checks
  . exact robinPrimeBlock004_checks
  . exact robinPrimeBlock005_checks
  . exact robinPrimeBlock006_checks
  . exact robinPrimeBlock007_checks
  . exact robinPrimeBlock008_checks
  . exact robinPrimeBlock009_checks
  . exact robinPrimeBlock010_checks
  . exact robinPrimeBlock011_checks
  . exact robinPrimeBlock012_checks
  . exact robinPrimeBlock013_checks
  . exact robinPrimeBlock014_checks
  . exact robinPrimeBlock015_checks
  . exact robinPrimeBlock016_checks
  . exact robinPrimeBlock017_checks
  . exact robinPrimeBlock018_checks
  . exact robinPrimeBlock019_checks
  . exact robinPrimeBlock020_checks
  . exact robinPrimeBlock021_checks
  . exact robinPrimeBlock022_checks
  . exact robinPrimeBlock023_checks
  . exact robinPrimeBlock024_checks
  . exact robinPrimeBlock025_checks
  . exact robinPrimeBlock026_checks
  . exact robinPrimeBlock027_checks
  . exact robinPrimeBlock028_checks
  . exact robinPrimeBlock029_checks
  . exact robinPrimeBlock030_checks
  . exact robinPrimeBlock031_checks
  . exact robinPrimeBlock032_checks
  . exact robinPrimeBlock033_checks
  . exact robinPrimeBlock034_checks
  . exact robinPrimeBlock035_checks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow22_products : RobinFiniteProductChecks robinFiniteRow22 := by
  apply RobinFiniteProductChecks.of_first_layer_blocks
    (c := 13335) (tail := [157, 32, 14, 8, 6, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2]) (bs := robinFiniteRow22Blocks) rfl
  . decide +kernel
  . exact robinFiniteRow22Blocks_checks
  . decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow22_checks : RobinFiniteRowChecks robinFiniteRow22 := by
  apply And.intro
  . decide +kernel
  . apply And.intro
    . exact robinFiniteRow22_products
    . decide +kernel
end Robin1984
end S_60

section S_61
namespace Robin1984
def robinFiniteRow23 : RobinFiniteRow where
  lo := (179906601 / 12500)
  hi := (16784073643 / 1000000)
  lambda := (6644793849 / 1000000000000000)
  gainUpper := (8596022645987 / 500000000000)
  heightMantissa := (30742308875954151977 / 18446744073709551616)
  logLoLower := (4787232233 / 500000000)
  logHiLower := (9728185717 / 1000000000)
  heightExponent := 22606
  cuts := [15587, 170, 34, 15, 9, 6, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2]
def robinFiniteRow23Blocks : List RobinPrimeProductBlock := [
  robinPrimeBlock000,
  robinPrimeBlock001,
  robinPrimeBlock002,
  robinPrimeBlock003,
  robinPrimeBlock004,
  robinPrimeBlock005,
  robinPrimeBlock006,
  robinPrimeBlock007,
  robinPrimeBlock008,
  robinPrimeBlock009,
  robinPrimeBlock010,
  robinPrimeBlock011,
  robinPrimeBlock012,
  robinPrimeBlock013,
  robinPrimeBlock014,
  robinPrimeBlock015,
  robinPrimeBlock016,
  robinPrimeBlock017,
  robinPrimeBlock018,
  robinPrimeBlock019,
  robinPrimeBlock020,
  robinPrimeBlock021,
  robinPrimeBlock022,
  robinPrimeBlock023,
  robinPrimeBlock024,
  robinPrimeBlock025,
  robinPrimeBlock026,
  robinPrimeBlock027,
  robinPrimeBlock028,
  robinPrimeBlock029,
  robinPrimeBlock030,
  robinPrimeBlock031,
  robinPrimeBlock032,
  robinPrimeBlock033,
  robinPrimeBlock034,
  robinPrimeBlock035,
  robinPrimeBlock036,
  robinPrimeBlock037,
  robinPrimeBlock038]
theorem robinFiniteRow23Blocks_checks :
    forall b, Membership.mem robinFiniteRow23Blocks b -> RobinPrimeProductBlockChecks b := by
  intro b hb
  simp only [robinFiniteRow23Blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  all_goals subst b
  . exact robinPrimeBlock000_checks
  . exact robinPrimeBlock001_checks
  . exact robinPrimeBlock002_checks
  . exact robinPrimeBlock003_checks
  . exact robinPrimeBlock004_checks
  . exact robinPrimeBlock005_checks
  . exact robinPrimeBlock006_checks
  . exact robinPrimeBlock007_checks
  . exact robinPrimeBlock008_checks
  . exact robinPrimeBlock009_checks
  . exact robinPrimeBlock010_checks
  . exact robinPrimeBlock011_checks
  . exact robinPrimeBlock012_checks
  . exact robinPrimeBlock013_checks
  . exact robinPrimeBlock014_checks
  . exact robinPrimeBlock015_checks
  . exact robinPrimeBlock016_checks
  . exact robinPrimeBlock017_checks
  . exact robinPrimeBlock018_checks
  . exact robinPrimeBlock019_checks
  . exact robinPrimeBlock020_checks
  . exact robinPrimeBlock021_checks
  . exact robinPrimeBlock022_checks
  . exact robinPrimeBlock023_checks
  . exact robinPrimeBlock024_checks
  . exact robinPrimeBlock025_checks
  . exact robinPrimeBlock026_checks
  . exact robinPrimeBlock027_checks
  . exact robinPrimeBlock028_checks
  . exact robinPrimeBlock029_checks
  . exact robinPrimeBlock030_checks
  . exact robinPrimeBlock031_checks
  . exact robinPrimeBlock032_checks
  . exact robinPrimeBlock033_checks
  . exact robinPrimeBlock034_checks
  . exact robinPrimeBlock035_checks
  . exact robinPrimeBlock036_checks
  . exact robinPrimeBlock037_checks
  . exact robinPrimeBlock038_checks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow23_products : RobinFiniteProductChecks robinFiniteRow23 := by
  apply RobinFiniteProductChecks.of_first_layer_blocks
    (c := 15587) (tail := [170, 34, 15, 9, 6, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2]) (bs := robinFiniteRow23Blocks) rfl
  . decide +kernel
  . exact robinFiniteRow23Blocks_checks
  . decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow23_checks : RobinFiniteRowChecks robinFiniteRow23 := by
  apply And.intro
  . decide +kernel
  . apply And.intro
    . exact robinFiniteRow23_products
    . decide +kernel
end Robin1984
end S_61

section S_62
namespace Robin1984
def robinFiniteRow24 : RobinFiniteRow where
  lo := (16784073643 / 1000000)
  hi := (9718846411 / 500000)
  lambda := (1126354703 / 200000000000000)
  gainUpper := (4364402569827 / 250000000000)
  heightMantissa := (24737355459205177439 / 18446744073709551616)
  logLoLower := (9728185717 / 1000000000)
  logHiLower := (9874969387 / 1000000000)
  heightExponent := 26225
  cuts := [18110, 184, 36, 15, 9, 6, 5, 4, 3, 3, 2, 2, 2, 2, 2, 2]
def robinFiniteRow24Blocks : List RobinPrimeProductBlock := [
  robinPrimeBlock000,
  robinPrimeBlock001,
  robinPrimeBlock002,
  robinPrimeBlock003,
  robinPrimeBlock004,
  robinPrimeBlock005,
  robinPrimeBlock006,
  robinPrimeBlock007,
  robinPrimeBlock008,
  robinPrimeBlock009,
  robinPrimeBlock010,
  robinPrimeBlock011,
  robinPrimeBlock012,
  robinPrimeBlock013,
  robinPrimeBlock014,
  robinPrimeBlock015,
  robinPrimeBlock016,
  robinPrimeBlock017,
  robinPrimeBlock018,
  robinPrimeBlock019,
  robinPrimeBlock020,
  robinPrimeBlock021,
  robinPrimeBlock022,
  robinPrimeBlock023,
  robinPrimeBlock024,
  robinPrimeBlock025,
  robinPrimeBlock026,
  robinPrimeBlock027,
  robinPrimeBlock028,
  robinPrimeBlock029,
  robinPrimeBlock030,
  robinPrimeBlock031,
  robinPrimeBlock032,
  robinPrimeBlock033,
  robinPrimeBlock034,
  robinPrimeBlock035,
  robinPrimeBlock036,
  robinPrimeBlock037,
  robinPrimeBlock038,
  robinPrimeBlock039,
  robinPrimeBlock040,
  robinPrimeBlock041]
theorem robinFiniteRow24Blocks_checks :
    forall b, Membership.mem robinFiniteRow24Blocks b -> RobinPrimeProductBlockChecks b := by
  intro b hb
  simp only [robinFiniteRow24Blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  all_goals subst b
  . exact robinPrimeBlock000_checks
  . exact robinPrimeBlock001_checks
  . exact robinPrimeBlock002_checks
  . exact robinPrimeBlock003_checks
  . exact robinPrimeBlock004_checks
  . exact robinPrimeBlock005_checks
  . exact robinPrimeBlock006_checks
  . exact robinPrimeBlock007_checks
  . exact robinPrimeBlock008_checks
  . exact robinPrimeBlock009_checks
  . exact robinPrimeBlock010_checks
  . exact robinPrimeBlock011_checks
  . exact robinPrimeBlock012_checks
  . exact robinPrimeBlock013_checks
  . exact robinPrimeBlock014_checks
  . exact robinPrimeBlock015_checks
  . exact robinPrimeBlock016_checks
  . exact robinPrimeBlock017_checks
  . exact robinPrimeBlock018_checks
  . exact robinPrimeBlock019_checks
  . exact robinPrimeBlock020_checks
  . exact robinPrimeBlock021_checks
  . exact robinPrimeBlock022_checks
  . exact robinPrimeBlock023_checks
  . exact robinPrimeBlock024_checks
  . exact robinPrimeBlock025_checks
  . exact robinPrimeBlock026_checks
  . exact robinPrimeBlock027_checks
  . exact robinPrimeBlock028_checks
  . exact robinPrimeBlock029_checks
  . exact robinPrimeBlock030_checks
  . exact robinPrimeBlock031_checks
  . exact robinPrimeBlock032_checks
  . exact robinPrimeBlock033_checks
  . exact robinPrimeBlock034_checks
  . exact robinPrimeBlock035_checks
  . exact robinPrimeBlock036_checks
  . exact robinPrimeBlock037_checks
  . exact robinPrimeBlock038_checks
  . exact robinPrimeBlock039_checks
  . exact robinPrimeBlock040_checks
  . exact robinPrimeBlock041_checks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow24_products : RobinFiniteProductChecks robinFiniteRow24 := by
  apply RobinFiniteProductChecks.of_first_layer_blocks
    (c := 18110) (tail := [184, 36, 15, 9, 6, 5, 4, 3, 3, 2, 2, 2, 2, 2, 2]) (bs := robinFiniteRow24Blocks) rfl
  . decide +kernel
  . exact robinFiniteRow24Blocks_checks
  . decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow24_checks : RobinFiniteRowChecks robinFiniteRow24 := by
  apply And.intro
  . decide +kernel
  . apply And.intro
    . exact robinFiniteRow24_products
    . decide +kernel
end Robin1984
end S_62

section S_63
namespace Robin1984
def robinFiniteRow25 : RobinFiniteRow where
  lo := (9718846411 / 500000)
  hi := (22433188173 / 1000000)
  lambda := (1200244709 / 250000000000000)
  gainUpper := (354242307219 / 20000000000)
  heightMantissa := (31629297847177716087 / 18446744073709551616)
  logLoLower := (9874969387 / 1000000000)
  logHiLower := (2003659351 / 200000000)
  heightExponent := 30244
  cuts := [20934, 197, 38, 16, 9, 6, 5, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2]
def robinFiniteRow25Blocks : List RobinPrimeProductBlock := [
  robinPrimeBlock000,
  robinPrimeBlock001,
  robinPrimeBlock002,
  robinPrimeBlock003,
  robinPrimeBlock004,
  robinPrimeBlock005,
  robinPrimeBlock006,
  robinPrimeBlock007,
  robinPrimeBlock008,
  robinPrimeBlock009,
  robinPrimeBlock010,
  robinPrimeBlock011,
  robinPrimeBlock012,
  robinPrimeBlock013,
  robinPrimeBlock014,
  robinPrimeBlock015,
  robinPrimeBlock016,
  robinPrimeBlock017,
  robinPrimeBlock018,
  robinPrimeBlock019,
  robinPrimeBlock020,
  robinPrimeBlock021,
  robinPrimeBlock022,
  robinPrimeBlock023,
  robinPrimeBlock024,
  robinPrimeBlock025,
  robinPrimeBlock026,
  robinPrimeBlock027,
  robinPrimeBlock028,
  robinPrimeBlock029,
  robinPrimeBlock030,
  robinPrimeBlock031,
  robinPrimeBlock032,
  robinPrimeBlock033,
  robinPrimeBlock034,
  robinPrimeBlock035,
  robinPrimeBlock036,
  robinPrimeBlock037,
  robinPrimeBlock038,
  robinPrimeBlock039,
  robinPrimeBlock040,
  robinPrimeBlock041,
  robinPrimeBlock042,
  robinPrimeBlock043,
  robinPrimeBlock044,
  robinPrimeBlock045]
theorem robinFiniteRow25Blocks_checks :
    forall b, Membership.mem robinFiniteRow25Blocks b -> RobinPrimeProductBlockChecks b := by
  intro b hb
  simp only [robinFiniteRow25Blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  all_goals subst b
  . exact robinPrimeBlock000_checks
  . exact robinPrimeBlock001_checks
  . exact robinPrimeBlock002_checks
  . exact robinPrimeBlock003_checks
  . exact robinPrimeBlock004_checks
  . exact robinPrimeBlock005_checks
  . exact robinPrimeBlock006_checks
  . exact robinPrimeBlock007_checks
  . exact robinPrimeBlock008_checks
  . exact robinPrimeBlock009_checks
  . exact robinPrimeBlock010_checks
  . exact robinPrimeBlock011_checks
  . exact robinPrimeBlock012_checks
  . exact robinPrimeBlock013_checks
  . exact robinPrimeBlock014_checks
  . exact robinPrimeBlock015_checks
  . exact robinPrimeBlock016_checks
  . exact robinPrimeBlock017_checks
  . exact robinPrimeBlock018_checks
  . exact robinPrimeBlock019_checks
  . exact robinPrimeBlock020_checks
  . exact robinPrimeBlock021_checks
  . exact robinPrimeBlock022_checks
  . exact robinPrimeBlock023_checks
  . exact robinPrimeBlock024_checks
  . exact robinPrimeBlock025_checks
  . exact robinPrimeBlock026_checks
  . exact robinPrimeBlock027_checks
  . exact robinPrimeBlock028_checks
  . exact robinPrimeBlock029_checks
  . exact robinPrimeBlock030_checks
  . exact robinPrimeBlock031_checks
  . exact robinPrimeBlock032_checks
  . exact robinPrimeBlock033_checks
  . exact robinPrimeBlock034_checks
  . exact robinPrimeBlock035_checks
  . exact robinPrimeBlock036_checks
  . exact robinPrimeBlock037_checks
  . exact robinPrimeBlock038_checks
  . exact robinPrimeBlock039_checks
  . exact robinPrimeBlock040_checks
  . exact robinPrimeBlock041_checks
  . exact robinPrimeBlock042_checks
  . exact robinPrimeBlock043_checks
  . exact robinPrimeBlock044_checks
  . exact robinPrimeBlock045_checks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow25_products : RobinFiniteProductChecks robinFiniteRow25 := by
  apply RobinFiniteProductChecks.of_first_layer_blocks
    (c := 20934) (tail := [197, 38, 16, 9, 6, 5, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2]) (bs := robinFiniteRow25Blocks) rfl
  . decide +kernel
  . exact robinFiniteRow25Blocks_checks
  . decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow25_checks : RobinFiniteRowChecks robinFiniteRow25 := by
  apply And.intro
  . decide +kernel
  . apply And.intro
    . exact robinFiniteRow25_products
    . decide +kernel
end Robin1984
end S_63

section S_64
namespace Robin1984
def robinFiniteRow26 : RobinFiniteRow where
  lo := (22433188173 / 1000000)
  hi := (1287242339 / 50000)
  lambda := (2057220229 / 500000000000000)
  gainUpper := (3594193175181 / 200000000000)
  heightMantissa := (30201260215318202501 / 18446744073709551616)
  logLoLower := (2003659351 / 200000000)
  logHiLower := (7934367 / 781250)
  heightExponent := 34958
  cuts := [24088, 212, 40, 16, 9, 6, 5, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2]
def robinFiniteRow26Blocks : List RobinPrimeProductBlock := [
  robinPrimeBlock000,
  robinPrimeBlock001,
  robinPrimeBlock002,
  robinPrimeBlock003,
  robinPrimeBlock004,
  robinPrimeBlock005,
  robinPrimeBlock006,
  robinPrimeBlock007,
  robinPrimeBlock008,
  robinPrimeBlock009,
  robinPrimeBlock010,
  robinPrimeBlock011,
  robinPrimeBlock012,
  robinPrimeBlock013,
  robinPrimeBlock014,
  robinPrimeBlock015,
  robinPrimeBlock016,
  robinPrimeBlock017,
  robinPrimeBlock018,
  robinPrimeBlock019,
  robinPrimeBlock020,
  robinPrimeBlock021,
  robinPrimeBlock022,
  robinPrimeBlock023,
  robinPrimeBlock024,
  robinPrimeBlock025,
  robinPrimeBlock026,
  robinPrimeBlock027,
  robinPrimeBlock028,
  robinPrimeBlock029,
  robinPrimeBlock030,
  robinPrimeBlock031,
  robinPrimeBlock032,
  robinPrimeBlock033,
  robinPrimeBlock034,
  robinPrimeBlock035,
  robinPrimeBlock036,
  robinPrimeBlock037,
  robinPrimeBlock038,
  robinPrimeBlock039,
  robinPrimeBlock040,
  robinPrimeBlock041,
  robinPrimeBlock042,
  robinPrimeBlock043,
  robinPrimeBlock044,
  robinPrimeBlock045,
  robinPrimeBlock046,
  robinPrimeBlock047,
  robinPrimeBlock048,
  robinPrimeBlock049]
theorem robinFiniteRow26Blocks_checks :
    forall b, Membership.mem robinFiniteRow26Blocks b -> RobinPrimeProductBlockChecks b := by
  intro b hb
  simp only [robinFiniteRow26Blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  all_goals subst b
  . exact robinPrimeBlock000_checks
  . exact robinPrimeBlock001_checks
  . exact robinPrimeBlock002_checks
  . exact robinPrimeBlock003_checks
  . exact robinPrimeBlock004_checks
  . exact robinPrimeBlock005_checks
  . exact robinPrimeBlock006_checks
  . exact robinPrimeBlock007_checks
  . exact robinPrimeBlock008_checks
  . exact robinPrimeBlock009_checks
  . exact robinPrimeBlock010_checks
  . exact robinPrimeBlock011_checks
  . exact robinPrimeBlock012_checks
  . exact robinPrimeBlock013_checks
  . exact robinPrimeBlock014_checks
  . exact robinPrimeBlock015_checks
  . exact robinPrimeBlock016_checks
  . exact robinPrimeBlock017_checks
  . exact robinPrimeBlock018_checks
  . exact robinPrimeBlock019_checks
  . exact robinPrimeBlock020_checks
  . exact robinPrimeBlock021_checks
  . exact robinPrimeBlock022_checks
  . exact robinPrimeBlock023_checks
  . exact robinPrimeBlock024_checks
  . exact robinPrimeBlock025_checks
  . exact robinPrimeBlock026_checks
  . exact robinPrimeBlock027_checks
  . exact robinPrimeBlock028_checks
  . exact robinPrimeBlock029_checks
  . exact robinPrimeBlock030_checks
  . exact robinPrimeBlock031_checks
  . exact robinPrimeBlock032_checks
  . exact robinPrimeBlock033_checks
  . exact robinPrimeBlock034_checks
  . exact robinPrimeBlock035_checks
  . exact robinPrimeBlock036_checks
  . exact robinPrimeBlock037_checks
  . exact robinPrimeBlock038_checks
  . exact robinPrimeBlock039_checks
  . exact robinPrimeBlock040_checks
  . exact robinPrimeBlock041_checks
  . exact robinPrimeBlock042_checks
  . exact robinPrimeBlock043_checks
  . exact robinPrimeBlock044_checks
  . exact robinPrimeBlock045_checks
  . exact robinPrimeBlock046_checks
  . exact robinPrimeBlock047_checks
  . exact robinPrimeBlock048_checks
  . exact robinPrimeBlock049_checks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow26_products : RobinFiniteProductChecks robinFiniteRow26 := by
  apply RobinFiniteProductChecks.of_first_layer_blocks
    (c := 24088) (tail := [212, 40, 16, 9, 6, 5, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2]) (bs := robinFiniteRow26Blocks) rfl
  . decide +kernel
  . exact robinFiniteRow26Blocks_checks
  . decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow26_checks : RobinFiniteRowChecks robinFiniteRow26 := by
  apply And.intro
  . decide +kernel
  . apply And.intro
    . exact robinFiniteRow26_products
    . decide +kernel
end Robin1984
end S_64

section S_65
namespace Robin1984
def robinFiniteRow27 : RobinFiniteRow where
  lo := (1287242339 / 50000)
  hi := (7349340853 / 250000)
  lambda := (3547339421 / 1000000000000000)
  gainUpper := (4551087575717 / 250000000000)
  heightMantissa := (7516258340239357411 / 4611686018427387904)
  logLoLower := (7934367 / 781250)
  logHiLower := (2572165067 / 250000000)
  heightExponent := 39837
  cuts := [27570, 227, 41, 17, 10, 7, 5, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2]
def robinFiniteRow27Blocks : List RobinPrimeProductBlock := [
  robinPrimeBlock000,
  robinPrimeBlock001,
  robinPrimeBlock002,
  robinPrimeBlock003,
  robinPrimeBlock004,
  robinPrimeBlock005,
  robinPrimeBlock006,
  robinPrimeBlock007,
  robinPrimeBlock008,
  robinPrimeBlock009,
  robinPrimeBlock010,
  robinPrimeBlock011,
  robinPrimeBlock012,
  robinPrimeBlock013,
  robinPrimeBlock014,
  robinPrimeBlock015,
  robinPrimeBlock016,
  robinPrimeBlock017,
  robinPrimeBlock018,
  robinPrimeBlock019,
  robinPrimeBlock020,
  robinPrimeBlock021,
  robinPrimeBlock022,
  robinPrimeBlock023,
  robinPrimeBlock024,
  robinPrimeBlock025,
  robinPrimeBlock026,
  robinPrimeBlock027,
  robinPrimeBlock028,
  robinPrimeBlock029,
  robinPrimeBlock030,
  robinPrimeBlock031,
  robinPrimeBlock032,
  robinPrimeBlock033,
  robinPrimeBlock034,
  robinPrimeBlock035,
  robinPrimeBlock036,
  robinPrimeBlock037,
  robinPrimeBlock038,
  robinPrimeBlock039,
  robinPrimeBlock040,
  robinPrimeBlock041,
  robinPrimeBlock042,
  robinPrimeBlock043,
  robinPrimeBlock044,
  robinPrimeBlock045,
  robinPrimeBlock046,
  robinPrimeBlock047,
  robinPrimeBlock048,
  robinPrimeBlock049,
  robinPrimeBlock050,
  robinPrimeBlock051,
  robinPrimeBlock052,
  robinPrimeBlock053]
theorem robinFiniteRow27Blocks_checks :
    forall b, Membership.mem robinFiniteRow27Blocks b -> RobinPrimeProductBlockChecks b := by
  intro b hb
  simp only [robinFiniteRow27Blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  all_goals subst b
  . exact robinPrimeBlock000_checks
  . exact robinPrimeBlock001_checks
  . exact robinPrimeBlock002_checks
  . exact robinPrimeBlock003_checks
  . exact robinPrimeBlock004_checks
  . exact robinPrimeBlock005_checks
  . exact robinPrimeBlock006_checks
  . exact robinPrimeBlock007_checks
  . exact robinPrimeBlock008_checks
  . exact robinPrimeBlock009_checks
  . exact robinPrimeBlock010_checks
  . exact robinPrimeBlock011_checks
  . exact robinPrimeBlock012_checks
  . exact robinPrimeBlock013_checks
  . exact robinPrimeBlock014_checks
  . exact robinPrimeBlock015_checks
  . exact robinPrimeBlock016_checks
  . exact robinPrimeBlock017_checks
  . exact robinPrimeBlock018_checks
  . exact robinPrimeBlock019_checks
  . exact robinPrimeBlock020_checks
  . exact robinPrimeBlock021_checks
  . exact robinPrimeBlock022_checks
  . exact robinPrimeBlock023_checks
  . exact robinPrimeBlock024_checks
  . exact robinPrimeBlock025_checks
  . exact robinPrimeBlock026_checks
  . exact robinPrimeBlock027_checks
  . exact robinPrimeBlock028_checks
  . exact robinPrimeBlock029_checks
  . exact robinPrimeBlock030_checks
  . exact robinPrimeBlock031_checks
  . exact robinPrimeBlock032_checks
  . exact robinPrimeBlock033_checks
  . exact robinPrimeBlock034_checks
  . exact robinPrimeBlock035_checks
  . exact robinPrimeBlock036_checks
  . exact robinPrimeBlock037_checks
  . exact robinPrimeBlock038_checks
  . exact robinPrimeBlock039_checks
  . exact robinPrimeBlock040_checks
  . exact robinPrimeBlock041_checks
  . exact robinPrimeBlock042_checks
  . exact robinPrimeBlock043_checks
  . exact robinPrimeBlock044_checks
  . exact robinPrimeBlock045_checks
  . exact robinPrimeBlock046_checks
  . exact robinPrimeBlock047_checks
  . exact robinPrimeBlock048_checks
  . exact robinPrimeBlock049_checks
  . exact robinPrimeBlock050_checks
  . exact robinPrimeBlock051_checks
  . exact robinPrimeBlock052_checks
  . exact robinPrimeBlock053_checks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow27_products : RobinFiniteProductChecks robinFiniteRow27 := by
  apply RobinFiniteProductChecks.of_first_layer_blocks
    (c := 27570) (tail := [227, 41, 17, 10, 7, 5, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2]) (bs := robinFiniteRow27Blocks) rfl
  . decide +kernel
  . exact robinFiniteRow27Blocks_checks
  . decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow27_checks : RobinFiniteRowChecks robinFiniteRow27 := by
  apply And.intro
  . decide +kernel
  . apply And.intro
    . exact robinFiniteRow27_products
    . decide +kernel
end Robin1984
end S_65

section S_66
namespace Robin1984
def robinFiniteRow28 : RobinFiniteRow where
  lo := (7349340853 / 250000)
  hi := (1338267981 / 40000)
  lambda := (3072760897 / 1000000000000000)
  gainUpper := (1843931474441 / 100000000000)
  heightMantissa := (15332415054936259621 / 9223372036854775808)
  logLoLower := (2572165067 / 250000000)
  logHiLower := (10418007329 / 1000000000)
  heightExponent := 45443
  cuts := [31426, 242, 43, 18, 10, 7, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2]
def robinFiniteRow28Blocks : List RobinPrimeProductBlock := [
  robinPrimeBlock000,
  robinPrimeBlock001,
  robinPrimeBlock002,
  robinPrimeBlock003,
  robinPrimeBlock004,
  robinPrimeBlock005,
  robinPrimeBlock006,
  robinPrimeBlock007,
  robinPrimeBlock008,
  robinPrimeBlock009,
  robinPrimeBlock010,
  robinPrimeBlock011,
  robinPrimeBlock012,
  robinPrimeBlock013,
  robinPrimeBlock014,
  robinPrimeBlock015,
  robinPrimeBlock016,
  robinPrimeBlock017,
  robinPrimeBlock018,
  robinPrimeBlock019,
  robinPrimeBlock020,
  robinPrimeBlock021,
  robinPrimeBlock022,
  robinPrimeBlock023,
  robinPrimeBlock024,
  robinPrimeBlock025,
  robinPrimeBlock026,
  robinPrimeBlock027,
  robinPrimeBlock028,
  robinPrimeBlock029,
  robinPrimeBlock030,
  robinPrimeBlock031,
  robinPrimeBlock032,
  robinPrimeBlock033,
  robinPrimeBlock034,
  robinPrimeBlock035,
  robinPrimeBlock036,
  robinPrimeBlock037,
  robinPrimeBlock038,
  robinPrimeBlock039,
  robinPrimeBlock040,
  robinPrimeBlock041,
  robinPrimeBlock042,
  robinPrimeBlock043,
  robinPrimeBlock044,
  robinPrimeBlock045,
  robinPrimeBlock046,
  robinPrimeBlock047,
  robinPrimeBlock048,
  robinPrimeBlock049,
  robinPrimeBlock050,
  robinPrimeBlock051,
  robinPrimeBlock052,
  robinPrimeBlock053,
  robinPrimeBlock054,
  robinPrimeBlock055,
  robinPrimeBlock056,
  robinPrimeBlock057,
  robinPrimeBlock058]
theorem robinFiniteRow28Blocks_checks :
    forall b, Membership.mem robinFiniteRow28Blocks b -> RobinPrimeProductBlockChecks b := by
  intro b hb
  simp only [robinFiniteRow28Blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  all_goals subst b
  . exact robinPrimeBlock000_checks
  . exact robinPrimeBlock001_checks
  . exact robinPrimeBlock002_checks
  . exact robinPrimeBlock003_checks
  . exact robinPrimeBlock004_checks
  . exact robinPrimeBlock005_checks
  . exact robinPrimeBlock006_checks
  . exact robinPrimeBlock007_checks
  . exact robinPrimeBlock008_checks
  . exact robinPrimeBlock009_checks
  . exact robinPrimeBlock010_checks
  . exact robinPrimeBlock011_checks
  . exact robinPrimeBlock012_checks
  . exact robinPrimeBlock013_checks
  . exact robinPrimeBlock014_checks
  . exact robinPrimeBlock015_checks
  . exact robinPrimeBlock016_checks
  . exact robinPrimeBlock017_checks
  . exact robinPrimeBlock018_checks
  . exact robinPrimeBlock019_checks
  . exact robinPrimeBlock020_checks
  . exact robinPrimeBlock021_checks
  . exact robinPrimeBlock022_checks
  . exact robinPrimeBlock023_checks
  . exact robinPrimeBlock024_checks
  . exact robinPrimeBlock025_checks
  . exact robinPrimeBlock026_checks
  . exact robinPrimeBlock027_checks
  . exact robinPrimeBlock028_checks
  . exact robinPrimeBlock029_checks
  . exact robinPrimeBlock030_checks
  . exact robinPrimeBlock031_checks
  . exact robinPrimeBlock032_checks
  . exact robinPrimeBlock033_checks
  . exact robinPrimeBlock034_checks
  . exact robinPrimeBlock035_checks
  . exact robinPrimeBlock036_checks
  . exact robinPrimeBlock037_checks
  . exact robinPrimeBlock038_checks
  . exact robinPrimeBlock039_checks
  . exact robinPrimeBlock040_checks
  . exact robinPrimeBlock041_checks
  . exact robinPrimeBlock042_checks
  . exact robinPrimeBlock043_checks
  . exact robinPrimeBlock044_checks
  . exact robinPrimeBlock045_checks
  . exact robinPrimeBlock046_checks
  . exact robinPrimeBlock047_checks
  . exact robinPrimeBlock048_checks
  . exact robinPrimeBlock049_checks
  . exact robinPrimeBlock050_checks
  . exact robinPrimeBlock051_checks
  . exact robinPrimeBlock052_checks
  . exact robinPrimeBlock053_checks
  . exact robinPrimeBlock054_checks
  . exact robinPrimeBlock055_checks
  . exact robinPrimeBlock056_checks
  . exact robinPrimeBlock057_checks
  . exact robinPrimeBlock058_checks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow28_products : RobinFiniteProductChecks robinFiniteRow28 := by
  apply RobinFiniteProductChecks.of_first_layer_blocks
    (c := 31426) (tail := [242, 43, 18, 10, 7, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2]) (bs := robinFiniteRow28Blocks) rfl
  . decide +kernel
  . exact robinFiniteRow28Blocks_checks
  . decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow28_checks : RobinFiniteRowChecks robinFiniteRow28 := by
  apply And.intro
  . decide +kernel
  . apply And.intro
    . exact robinFiniteRow28_products
    . decide +kernel
end Robin1984
end S_66

section S_67
namespace Robin1984
def robinFiniteRow29 : RobinFiniteRow where
  lo := (1338267981 / 40000)
  hi := (9481137173 / 250000)
  lambda := (2672852847 / 1000000000000000)
  gainUpper := (9333484697593 / 500000000000)
  heightMantissa := (1323398228959304581 / 1152921504606846976)
  logLoLower := (10418007329 / 1000000000)
  logHiLower := (10543353903 / 1000000000)
  heightExponent := 51624
  cuts := [35690, 258, 45, 18, 10, 7, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2]
def robinFiniteRow29Blocks : List RobinPrimeProductBlock := [
  robinPrimeBlock000,
  robinPrimeBlock001,
  robinPrimeBlock002,
  robinPrimeBlock003,
  robinPrimeBlock004,
  robinPrimeBlock005,
  robinPrimeBlock006,
  robinPrimeBlock007,
  robinPrimeBlock008,
  robinPrimeBlock009,
  robinPrimeBlock010,
  robinPrimeBlock011,
  robinPrimeBlock012,
  robinPrimeBlock013,
  robinPrimeBlock014,
  robinPrimeBlock015,
  robinPrimeBlock016,
  robinPrimeBlock017,
  robinPrimeBlock018,
  robinPrimeBlock019,
  robinPrimeBlock020,
  robinPrimeBlock021,
  robinPrimeBlock022,
  robinPrimeBlock023,
  robinPrimeBlock024,
  robinPrimeBlock025,
  robinPrimeBlock026,
  robinPrimeBlock027,
  robinPrimeBlock028,
  robinPrimeBlock029,
  robinPrimeBlock030,
  robinPrimeBlock031,
  robinPrimeBlock032,
  robinPrimeBlock033,
  robinPrimeBlock034,
  robinPrimeBlock035,
  robinPrimeBlock036,
  robinPrimeBlock037,
  robinPrimeBlock038,
  robinPrimeBlock039,
  robinPrimeBlock040,
  robinPrimeBlock041,
  robinPrimeBlock042,
  robinPrimeBlock043,
  robinPrimeBlock044,
  robinPrimeBlock045,
  robinPrimeBlock046,
  robinPrimeBlock047,
  robinPrimeBlock048,
  robinPrimeBlock049,
  robinPrimeBlock050,
  robinPrimeBlock051,
  robinPrimeBlock052,
  robinPrimeBlock053,
  robinPrimeBlock054,
  robinPrimeBlock055,
  robinPrimeBlock056,
  robinPrimeBlock057,
  robinPrimeBlock058,
  robinPrimeBlock059,
  robinPrimeBlock060,
  robinPrimeBlock061,
  robinPrimeBlock062,
  robinPrimeBlock063]
theorem robinFiniteRow29Blocks_checks :
    forall b, Membership.mem robinFiniteRow29Blocks b -> RobinPrimeProductBlockChecks b := by
  intro b hb
  simp only [robinFiniteRow29Blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  all_goals subst b
  . exact robinPrimeBlock000_checks
  . exact robinPrimeBlock001_checks
  . exact robinPrimeBlock002_checks
  . exact robinPrimeBlock003_checks
  . exact robinPrimeBlock004_checks
  . exact robinPrimeBlock005_checks
  . exact robinPrimeBlock006_checks
  . exact robinPrimeBlock007_checks
  . exact robinPrimeBlock008_checks
  . exact robinPrimeBlock009_checks
  . exact robinPrimeBlock010_checks
  . exact robinPrimeBlock011_checks
  . exact robinPrimeBlock012_checks
  . exact robinPrimeBlock013_checks
  . exact robinPrimeBlock014_checks
  . exact robinPrimeBlock015_checks
  . exact robinPrimeBlock016_checks
  . exact robinPrimeBlock017_checks
  . exact robinPrimeBlock018_checks
  . exact robinPrimeBlock019_checks
  . exact robinPrimeBlock020_checks
  . exact robinPrimeBlock021_checks
  . exact robinPrimeBlock022_checks
  . exact robinPrimeBlock023_checks
  . exact robinPrimeBlock024_checks
  . exact robinPrimeBlock025_checks
  . exact robinPrimeBlock026_checks
  . exact robinPrimeBlock027_checks
  . exact robinPrimeBlock028_checks
  . exact robinPrimeBlock029_checks
  . exact robinPrimeBlock030_checks
  . exact robinPrimeBlock031_checks
  . exact robinPrimeBlock032_checks
  . exact robinPrimeBlock033_checks
  . exact robinPrimeBlock034_checks
  . exact robinPrimeBlock035_checks
  . exact robinPrimeBlock036_checks
  . exact robinPrimeBlock037_checks
  . exact robinPrimeBlock038_checks
  . exact robinPrimeBlock039_checks
  . exact robinPrimeBlock040_checks
  . exact robinPrimeBlock041_checks
  . exact robinPrimeBlock042_checks
  . exact robinPrimeBlock043_checks
  . exact robinPrimeBlock044_checks
  . exact robinPrimeBlock045_checks
  . exact robinPrimeBlock046_checks
  . exact robinPrimeBlock047_checks
  . exact robinPrimeBlock048_checks
  . exact robinPrimeBlock049_checks
  . exact robinPrimeBlock050_checks
  . exact robinPrimeBlock051_checks
  . exact robinPrimeBlock052_checks
  . exact robinPrimeBlock053_checks
  . exact robinPrimeBlock054_checks
  . exact robinPrimeBlock055_checks
  . exact robinPrimeBlock056_checks
  . exact robinPrimeBlock057_checks
  . exact robinPrimeBlock058_checks
  . exact robinPrimeBlock059_checks
  . exact robinPrimeBlock060_checks
  . exact robinPrimeBlock061_checks
  . exact robinPrimeBlock062_checks
  . exact robinPrimeBlock063_checks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow29_products : RobinFiniteProductChecks robinFiniteRow29 := by
  apply RobinFiniteProductChecks.of_first_layer_blocks
    (c := 35690) (tail := [258, 45, 18, 10, 7, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2]) (bs := robinFiniteRow29Blocks) rfl
  . decide +kernel
  . exact robinFiniteRow29Blocks_checks
  . decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow29_checks : RobinFiniteRowChecks robinFiniteRow29 := by
  apply And.intro
  . decide +kernel
  . apply And.intro
    . exact robinFiniteRow29_products
    . decide +kernel
end Robin1984
end S_67

section S_68
namespace Robin1984
def robinFiniteRow30 : RobinFiniteRow where
  lo := (9481137173 / 250000)
  hi := (1070418171 / 25000)
  lambda := (2335546837 / 1000000000000000)
  gainUpper := (9442891043759 / 500000000000)
  heightMantissa := (25881087461094799483 / 18446744073709551616)
  logLoLower := (10543353903 / 1000000000)
  logHiLower := (5332342059 / 500000000)
  heightExponent := 58355
  cuts := [40370, 275, 47, 19, 11, 7, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2]
def robinFiniteRow30Blocks : List RobinPrimeProductBlock := [
  robinPrimeBlock000,
  robinPrimeBlock001,
  robinPrimeBlock002,
  robinPrimeBlock003,
  robinPrimeBlock004,
  robinPrimeBlock005,
  robinPrimeBlock006,
  robinPrimeBlock007,
  robinPrimeBlock008,
  robinPrimeBlock009,
  robinPrimeBlock010,
  robinPrimeBlock011,
  robinPrimeBlock012,
  robinPrimeBlock013,
  robinPrimeBlock014,
  robinPrimeBlock015,
  robinPrimeBlock016,
  robinPrimeBlock017,
  robinPrimeBlock018,
  robinPrimeBlock019,
  robinPrimeBlock020,
  robinPrimeBlock021,
  robinPrimeBlock022,
  robinPrimeBlock023,
  robinPrimeBlock024,
  robinPrimeBlock025,
  robinPrimeBlock026,
  robinPrimeBlock027,
  robinPrimeBlock028,
  robinPrimeBlock029,
  robinPrimeBlock030,
  robinPrimeBlock031,
  robinPrimeBlock032,
  robinPrimeBlock033,
  robinPrimeBlock034,
  robinPrimeBlock035,
  robinPrimeBlock036,
  robinPrimeBlock037,
  robinPrimeBlock038,
  robinPrimeBlock039,
  robinPrimeBlock040,
  robinPrimeBlock041,
  robinPrimeBlock042,
  robinPrimeBlock043,
  robinPrimeBlock044,
  robinPrimeBlock045,
  robinPrimeBlock046,
  robinPrimeBlock047,
  robinPrimeBlock048,
  robinPrimeBlock049,
  robinPrimeBlock050,
  robinPrimeBlock051,
  robinPrimeBlock052,
  robinPrimeBlock053,
  robinPrimeBlock054,
  robinPrimeBlock055,
  robinPrimeBlock056,
  robinPrimeBlock057,
  robinPrimeBlock058,
  robinPrimeBlock059,
  robinPrimeBlock060,
  robinPrimeBlock061,
  robinPrimeBlock062,
  robinPrimeBlock063,
  robinPrimeBlock064,
  robinPrimeBlock065,
  robinPrimeBlock066,
  robinPrimeBlock067,
  robinPrimeBlock068,
  robinPrimeBlock069]
theorem robinFiniteRow30Blocks_checks :
    forall b, Membership.mem robinFiniteRow30Blocks b -> RobinPrimeProductBlockChecks b := by
  intro b hb
  simp only [robinFiniteRow30Blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  all_goals subst b
  . exact robinPrimeBlock000_checks
  . exact robinPrimeBlock001_checks
  . exact robinPrimeBlock002_checks
  . exact robinPrimeBlock003_checks
  . exact robinPrimeBlock004_checks
  . exact robinPrimeBlock005_checks
  . exact robinPrimeBlock006_checks
  . exact robinPrimeBlock007_checks
  . exact robinPrimeBlock008_checks
  . exact robinPrimeBlock009_checks
  . exact robinPrimeBlock010_checks
  . exact robinPrimeBlock011_checks
  . exact robinPrimeBlock012_checks
  . exact robinPrimeBlock013_checks
  . exact robinPrimeBlock014_checks
  . exact robinPrimeBlock015_checks
  . exact robinPrimeBlock016_checks
  . exact robinPrimeBlock017_checks
  . exact robinPrimeBlock018_checks
  . exact robinPrimeBlock019_checks
  . exact robinPrimeBlock020_checks
  . exact robinPrimeBlock021_checks
  . exact robinPrimeBlock022_checks
  . exact robinPrimeBlock023_checks
  . exact robinPrimeBlock024_checks
  . exact robinPrimeBlock025_checks
  . exact robinPrimeBlock026_checks
  . exact robinPrimeBlock027_checks
  . exact robinPrimeBlock028_checks
  . exact robinPrimeBlock029_checks
  . exact robinPrimeBlock030_checks
  . exact robinPrimeBlock031_checks
  . exact robinPrimeBlock032_checks
  . exact robinPrimeBlock033_checks
  . exact robinPrimeBlock034_checks
  . exact robinPrimeBlock035_checks
  . exact robinPrimeBlock036_checks
  . exact robinPrimeBlock037_checks
  . exact robinPrimeBlock038_checks
  . exact robinPrimeBlock039_checks
  . exact robinPrimeBlock040_checks
  . exact robinPrimeBlock041_checks
  . exact robinPrimeBlock042_checks
  . exact robinPrimeBlock043_checks
  . exact robinPrimeBlock044_checks
  . exact robinPrimeBlock045_checks
  . exact robinPrimeBlock046_checks
  . exact robinPrimeBlock047_checks
  . exact robinPrimeBlock048_checks
  . exact robinPrimeBlock049_checks
  . exact robinPrimeBlock050_checks
  . exact robinPrimeBlock051_checks
  . exact robinPrimeBlock052_checks
  . exact robinPrimeBlock053_checks
  . exact robinPrimeBlock054_checks
  . exact robinPrimeBlock055_checks
  . exact robinPrimeBlock056_checks
  . exact robinPrimeBlock057_checks
  . exact robinPrimeBlock058_checks
  . exact robinPrimeBlock059_checks
  . exact robinPrimeBlock060_checks
  . exact robinPrimeBlock061_checks
  . exact robinPrimeBlock062_checks
  . exact robinPrimeBlock063_checks
  . exact robinPrimeBlock064_checks
  . exact robinPrimeBlock065_checks
  . exact robinPrimeBlock066_checks
  . exact robinPrimeBlock067_checks
  . exact robinPrimeBlock068_checks
  . exact robinPrimeBlock069_checks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow30_products : RobinFiniteProductChecks robinFiniteRow30 := by
  apply RobinFiniteProductChecks.of_first_layer_blocks
    (c := 40370) (tail := [275, 47, 19, 11, 7, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2]) (bs := robinFiniteRow30Blocks) rfl
  . decide +kernel
  . exact robinFiniteRow30Blocks_checks
  . decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow30_checks : RobinFiniteRowChecks robinFiniteRow30 := by
  apply And.intro
  . decide +kernel
  . apply And.intro
    . exact robinFiniteRow30_products
    . decide +kernel
end Robin1984
end S_68

section S_69
namespace Robin1984
def robinFiniteRow31 : RobinFiniteRow where
  lo := (1070418171 / 25000)
  hi := (48110318623 / 1000000)
  lambda := (2050940953 / 1000000000000000)
  gainUpper := (9549440395651 / 500000000000)
  heightMantissa := (6136820303832988357 / 4611686018427387904)
  logLoLower := (5332342059 / 500000000)
  logHiLower := (2695312989 / 250000000)
  heightExponent := 65750
  cuts := [45463, 292, 49, 19, 11, 7, 5, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2]
def robinFiniteRow31Blocks : List RobinPrimeProductBlock := [
  robinPrimeBlock000,
  robinPrimeBlock001,
  robinPrimeBlock002,
  robinPrimeBlock003,
  robinPrimeBlock004,
  robinPrimeBlock005,
  robinPrimeBlock006,
  robinPrimeBlock007,
  robinPrimeBlock008,
  robinPrimeBlock009,
  robinPrimeBlock010,
  robinPrimeBlock011,
  robinPrimeBlock012,
  robinPrimeBlock013,
  robinPrimeBlock014,
  robinPrimeBlock015,
  robinPrimeBlock016,
  robinPrimeBlock017,
  robinPrimeBlock018,
  robinPrimeBlock019,
  robinPrimeBlock020,
  robinPrimeBlock021,
  robinPrimeBlock022,
  robinPrimeBlock023,
  robinPrimeBlock024,
  robinPrimeBlock025,
  robinPrimeBlock026,
  robinPrimeBlock027,
  robinPrimeBlock028,
  robinPrimeBlock029,
  robinPrimeBlock030,
  robinPrimeBlock031,
  robinPrimeBlock032,
  robinPrimeBlock033,
  robinPrimeBlock034,
  robinPrimeBlock035,
  robinPrimeBlock036,
  robinPrimeBlock037,
  robinPrimeBlock038,
  robinPrimeBlock039,
  robinPrimeBlock040,
  robinPrimeBlock041,
  robinPrimeBlock042,
  robinPrimeBlock043,
  robinPrimeBlock044,
  robinPrimeBlock045,
  robinPrimeBlock046,
  robinPrimeBlock047,
  robinPrimeBlock048,
  robinPrimeBlock049,
  robinPrimeBlock050,
  robinPrimeBlock051,
  robinPrimeBlock052,
  robinPrimeBlock053,
  robinPrimeBlock054,
  robinPrimeBlock055,
  robinPrimeBlock056,
  robinPrimeBlock057,
  robinPrimeBlock058,
  robinPrimeBlock059,
  robinPrimeBlock060,
  robinPrimeBlock061,
  robinPrimeBlock062,
  robinPrimeBlock063,
  robinPrimeBlock064,
  robinPrimeBlock065,
  robinPrimeBlock066,
  robinPrimeBlock067,
  robinPrimeBlock068,
  robinPrimeBlock069,
  robinPrimeBlock070,
  robinPrimeBlock071,
  robinPrimeBlock072,
  robinPrimeBlock073,
  robinPrimeBlock074,
  robinPrimeBlock075]
theorem robinFiniteRow31Blocks_checks :
    forall b, Membership.mem robinFiniteRow31Blocks b -> RobinPrimeProductBlockChecks b := by
  intro b hb
  simp only [robinFiniteRow31Blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  all_goals subst b
  . exact robinPrimeBlock000_checks
  . exact robinPrimeBlock001_checks
  . exact robinPrimeBlock002_checks
  . exact robinPrimeBlock003_checks
  . exact robinPrimeBlock004_checks
  . exact robinPrimeBlock005_checks
  . exact robinPrimeBlock006_checks
  . exact robinPrimeBlock007_checks
  . exact robinPrimeBlock008_checks
  . exact robinPrimeBlock009_checks
  . exact robinPrimeBlock010_checks
  . exact robinPrimeBlock011_checks
  . exact robinPrimeBlock012_checks
  . exact robinPrimeBlock013_checks
  . exact robinPrimeBlock014_checks
  . exact robinPrimeBlock015_checks
  . exact robinPrimeBlock016_checks
  . exact robinPrimeBlock017_checks
  . exact robinPrimeBlock018_checks
  . exact robinPrimeBlock019_checks
  . exact robinPrimeBlock020_checks
  . exact robinPrimeBlock021_checks
  . exact robinPrimeBlock022_checks
  . exact robinPrimeBlock023_checks
  . exact robinPrimeBlock024_checks
  . exact robinPrimeBlock025_checks
  . exact robinPrimeBlock026_checks
  . exact robinPrimeBlock027_checks
  . exact robinPrimeBlock028_checks
  . exact robinPrimeBlock029_checks
  . exact robinPrimeBlock030_checks
  . exact robinPrimeBlock031_checks
  . exact robinPrimeBlock032_checks
  . exact robinPrimeBlock033_checks
  . exact robinPrimeBlock034_checks
  . exact robinPrimeBlock035_checks
  . exact robinPrimeBlock036_checks
  . exact robinPrimeBlock037_checks
  . exact robinPrimeBlock038_checks
  . exact robinPrimeBlock039_checks
  . exact robinPrimeBlock040_checks
  . exact robinPrimeBlock041_checks
  . exact robinPrimeBlock042_checks
  . exact robinPrimeBlock043_checks
  . exact robinPrimeBlock044_checks
  . exact robinPrimeBlock045_checks
  . exact robinPrimeBlock046_checks
  . exact robinPrimeBlock047_checks
  . exact robinPrimeBlock048_checks
  . exact robinPrimeBlock049_checks
  . exact robinPrimeBlock050_checks
  . exact robinPrimeBlock051_checks
  . exact robinPrimeBlock052_checks
  . exact robinPrimeBlock053_checks
  . exact robinPrimeBlock054_checks
  . exact robinPrimeBlock055_checks
  . exact robinPrimeBlock056_checks
  . exact robinPrimeBlock057_checks
  . exact robinPrimeBlock058_checks
  . exact robinPrimeBlock059_checks
  . exact robinPrimeBlock060_checks
  . exact robinPrimeBlock061_checks
  . exact robinPrimeBlock062_checks
  . exact robinPrimeBlock063_checks
  . exact robinPrimeBlock064_checks
  . exact robinPrimeBlock065_checks
  . exact robinPrimeBlock066_checks
  . exact robinPrimeBlock067_checks
  . exact robinPrimeBlock068_checks
  . exact robinPrimeBlock069_checks
  . exact robinPrimeBlock070_checks
  . exact robinPrimeBlock071_checks
  . exact robinPrimeBlock072_checks
  . exact robinPrimeBlock073_checks
  . exact robinPrimeBlock074_checks
  . exact robinPrimeBlock075_checks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow31_products : RobinFiniteProductChecks robinFiniteRow31 := by
  apply RobinFiniteProductChecks.of_first_layer_blocks
    (c := 45463) (tail := [292, 49, 19, 11, 7, 5, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2]) (bs := robinFiniteRow31Blocks) rfl
  . decide +kernel
  . exact robinFiniteRow31Blocks_checks
  . decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow31_checks : RobinFiniteRowChecks robinFiniteRow31 := by
  apply And.intro
  . decide +kernel
  . apply And.intro
    . exact robinFiniteRow31_products
    . decide +kernel
end Robin1984
end S_69

section S_70
namespace Robin1984
def robinFiniteRow32 : RobinFiniteRow where
  lo := (48110318623 / 1000000)
  hi := (10789326747 / 200000)
  lambda := (1807809003 / 1000000000000000)
  gainUpper := (9651034107219 / 500000000000)
  heightMantissa := (14266740078647197633 / 9223372036854775808)
  logLoLower := (2695312989 / 250000000)
  logHiLower := (10895750571 / 1000000000)
  heightExponent := 73685
  cuts := [51028, 310, 51, 20, 11, 7, 5, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2]
def robinFiniteRow32Blocks : List RobinPrimeProductBlock := [
  robinPrimeBlock000,
  robinPrimeBlock001,
  robinPrimeBlock002,
  robinPrimeBlock003,
  robinPrimeBlock004,
  robinPrimeBlock005,
  robinPrimeBlock006,
  robinPrimeBlock007,
  robinPrimeBlock008,
  robinPrimeBlock009,
  robinPrimeBlock010,
  robinPrimeBlock011,
  robinPrimeBlock012,
  robinPrimeBlock013,
  robinPrimeBlock014,
  robinPrimeBlock015,
  robinPrimeBlock016,
  robinPrimeBlock017,
  robinPrimeBlock018,
  robinPrimeBlock019,
  robinPrimeBlock020,
  robinPrimeBlock021,
  robinPrimeBlock022,
  robinPrimeBlock023,
  robinPrimeBlock024,
  robinPrimeBlock025,
  robinPrimeBlock026,
  robinPrimeBlock027,
  robinPrimeBlock028,
  robinPrimeBlock029,
  robinPrimeBlock030,
  robinPrimeBlock031,
  robinPrimeBlock032,
  robinPrimeBlock033,
  robinPrimeBlock034,
  robinPrimeBlock035,
  robinPrimeBlock036,
  robinPrimeBlock037,
  robinPrimeBlock038,
  robinPrimeBlock039,
  robinPrimeBlock040,
  robinPrimeBlock041,
  robinPrimeBlock042,
  robinPrimeBlock043,
  robinPrimeBlock044,
  robinPrimeBlock045,
  robinPrimeBlock046,
  robinPrimeBlock047,
  robinPrimeBlock048,
  robinPrimeBlock049,
  robinPrimeBlock050,
  robinPrimeBlock051,
  robinPrimeBlock052,
  robinPrimeBlock053,
  robinPrimeBlock054,
  robinPrimeBlock055,
  robinPrimeBlock056,
  robinPrimeBlock057,
  robinPrimeBlock058,
  robinPrimeBlock059,
  robinPrimeBlock060,
  robinPrimeBlock061,
  robinPrimeBlock062,
  robinPrimeBlock063,
  robinPrimeBlock064,
  robinPrimeBlock065,
  robinPrimeBlock066,
  robinPrimeBlock067,
  robinPrimeBlock068,
  robinPrimeBlock069,
  robinPrimeBlock070,
  robinPrimeBlock071,
  robinPrimeBlock072,
  robinPrimeBlock073,
  robinPrimeBlock074,
  robinPrimeBlock075,
  robinPrimeBlock076,
  robinPrimeBlock077,
  robinPrimeBlock078,
  robinPrimeBlock079,
  robinPrimeBlock080,
  robinPrimeBlock081]
theorem robinFiniteRow32Blocks_checks :
    forall b, Membership.mem robinFiniteRow32Blocks b -> RobinPrimeProductBlockChecks b := by
  intro b hb
  simp only [robinFiniteRow32Blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  all_goals subst b
  . exact robinPrimeBlock000_checks
  . exact robinPrimeBlock001_checks
  . exact robinPrimeBlock002_checks
  . exact robinPrimeBlock003_checks
  . exact robinPrimeBlock004_checks
  . exact robinPrimeBlock005_checks
  . exact robinPrimeBlock006_checks
  . exact robinPrimeBlock007_checks
  . exact robinPrimeBlock008_checks
  . exact robinPrimeBlock009_checks
  . exact robinPrimeBlock010_checks
  . exact robinPrimeBlock011_checks
  . exact robinPrimeBlock012_checks
  . exact robinPrimeBlock013_checks
  . exact robinPrimeBlock014_checks
  . exact robinPrimeBlock015_checks
  . exact robinPrimeBlock016_checks
  . exact robinPrimeBlock017_checks
  . exact robinPrimeBlock018_checks
  . exact robinPrimeBlock019_checks
  . exact robinPrimeBlock020_checks
  . exact robinPrimeBlock021_checks
  . exact robinPrimeBlock022_checks
  . exact robinPrimeBlock023_checks
  . exact robinPrimeBlock024_checks
  . exact robinPrimeBlock025_checks
  . exact robinPrimeBlock026_checks
  . exact robinPrimeBlock027_checks
  . exact robinPrimeBlock028_checks
  . exact robinPrimeBlock029_checks
  . exact robinPrimeBlock030_checks
  . exact robinPrimeBlock031_checks
  . exact robinPrimeBlock032_checks
  . exact robinPrimeBlock033_checks
  . exact robinPrimeBlock034_checks
  . exact robinPrimeBlock035_checks
  . exact robinPrimeBlock036_checks
  . exact robinPrimeBlock037_checks
  . exact robinPrimeBlock038_checks
  . exact robinPrimeBlock039_checks
  . exact robinPrimeBlock040_checks
  . exact robinPrimeBlock041_checks
  . exact robinPrimeBlock042_checks
  . exact robinPrimeBlock043_checks
  . exact robinPrimeBlock044_checks
  . exact robinPrimeBlock045_checks
  . exact robinPrimeBlock046_checks
  . exact robinPrimeBlock047_checks
  . exact robinPrimeBlock048_checks
  . exact robinPrimeBlock049_checks
  . exact robinPrimeBlock050_checks
  . exact robinPrimeBlock051_checks
  . exact robinPrimeBlock052_checks
  . exact robinPrimeBlock053_checks
  . exact robinPrimeBlock054_checks
  . exact robinPrimeBlock055_checks
  . exact robinPrimeBlock056_checks
  . exact robinPrimeBlock057_checks
  . exact robinPrimeBlock058_checks
  . exact robinPrimeBlock059_checks
  . exact robinPrimeBlock060_checks
  . exact robinPrimeBlock061_checks
  . exact robinPrimeBlock062_checks
  . exact robinPrimeBlock063_checks
  . exact robinPrimeBlock064_checks
  . exact robinPrimeBlock065_checks
  . exact robinPrimeBlock066_checks
  . exact robinPrimeBlock067_checks
  . exact robinPrimeBlock068_checks
  . exact robinPrimeBlock069_checks
  . exact robinPrimeBlock070_checks
  . exact robinPrimeBlock071_checks
  . exact robinPrimeBlock072_checks
  . exact robinPrimeBlock073_checks
  . exact robinPrimeBlock074_checks
  . exact robinPrimeBlock075_checks
  . exact robinPrimeBlock076_checks
  . exact robinPrimeBlock077_checks
  . exact robinPrimeBlock078_checks
  . exact robinPrimeBlock079_checks
  . exact robinPrimeBlock080_checks
  . exact robinPrimeBlock081_checks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow32_products : RobinFiniteProductChecks robinFiniteRow32 := by
  apply RobinFiniteProductChecks.of_first_layer_blocks
    (c := 51028) (tail := [310, 51, 20, 11, 7, 5, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2]) (bs := robinFiniteRow32Blocks) rfl
  . decide +kernel
  . exact robinFiniteRow32Blocks_checks
  . decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow32_checks : RobinFiniteRowChecks robinFiniteRow32 := by
  apply And.intro
  . decide +kernel
  . apply And.intro
    . exact robinFiniteRow32_products
    . decide +kernel
end Robin1984
end S_70

section S_71
namespace Robin1984
def robinFiniteRow33 : RobinFiniteRow where
  lo := (10789326747 / 200000)
  hi := (30165067587 / 500000)
  lambda := (1597827091 / 1000000000000000)
  gainUpper := (19507473855129 / 1000000000000)
  heightMantissa := (9344333232307084435 / 9223372036854775808)
  logLoLower := (10895750571 / 1000000000)
  logHiLower := (11007587011 / 1000000000)
  heightExponent := 82678
  cuts := [57137, 328, 53, 21, 11, 8, 6, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2]
def robinFiniteRow33Blocks : List RobinPrimeProductBlock := [
  robinPrimeBlock000,
  robinPrimeBlock001,
  robinPrimeBlock002,
  robinPrimeBlock003,
  robinPrimeBlock004,
  robinPrimeBlock005,
  robinPrimeBlock006,
  robinPrimeBlock007,
  robinPrimeBlock008,
  robinPrimeBlock009,
  robinPrimeBlock010,
  robinPrimeBlock011,
  robinPrimeBlock012,
  robinPrimeBlock013,
  robinPrimeBlock014,
  robinPrimeBlock015,
  robinPrimeBlock016,
  robinPrimeBlock017,
  robinPrimeBlock018,
  robinPrimeBlock019,
  robinPrimeBlock020,
  robinPrimeBlock021,
  robinPrimeBlock022,
  robinPrimeBlock023,
  robinPrimeBlock024,
  robinPrimeBlock025,
  robinPrimeBlock026,
  robinPrimeBlock027,
  robinPrimeBlock028,
  robinPrimeBlock029,
  robinPrimeBlock030,
  robinPrimeBlock031,
  robinPrimeBlock032,
  robinPrimeBlock033,
  robinPrimeBlock034,
  robinPrimeBlock035,
  robinPrimeBlock036,
  robinPrimeBlock037,
  robinPrimeBlock038,
  robinPrimeBlock039,
  robinPrimeBlock040,
  robinPrimeBlock041,
  robinPrimeBlock042,
  robinPrimeBlock043,
  robinPrimeBlock044,
  robinPrimeBlock045,
  robinPrimeBlock046,
  robinPrimeBlock047,
  robinPrimeBlock048,
  robinPrimeBlock049,
  robinPrimeBlock050,
  robinPrimeBlock051,
  robinPrimeBlock052,
  robinPrimeBlock053,
  robinPrimeBlock054,
  robinPrimeBlock055,
  robinPrimeBlock056,
  robinPrimeBlock057,
  robinPrimeBlock058,
  robinPrimeBlock059,
  robinPrimeBlock060,
  robinPrimeBlock061,
  robinPrimeBlock062,
  robinPrimeBlock063,
  robinPrimeBlock064,
  robinPrimeBlock065,
  robinPrimeBlock066,
  robinPrimeBlock067,
  robinPrimeBlock068,
  robinPrimeBlock069,
  robinPrimeBlock070,
  robinPrimeBlock071,
  robinPrimeBlock072,
  robinPrimeBlock073,
  robinPrimeBlock074,
  robinPrimeBlock075,
  robinPrimeBlock076,
  robinPrimeBlock077,
  robinPrimeBlock078,
  robinPrimeBlock079,
  robinPrimeBlock080,
  robinPrimeBlock081,
  robinPrimeBlock082,
  robinPrimeBlock083,
  robinPrimeBlock084,
  robinPrimeBlock085,
  robinPrimeBlock086,
  robinPrimeBlock087,
  robinPrimeBlock088]
theorem robinFiniteRow33Blocks_checks :
    forall b, Membership.mem robinFiniteRow33Blocks b -> RobinPrimeProductBlockChecks b := by
  intro b hb
  simp only [robinFiniteRow33Blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  all_goals subst b
  . exact robinPrimeBlock000_checks
  . exact robinPrimeBlock001_checks
  . exact robinPrimeBlock002_checks
  . exact robinPrimeBlock003_checks
  . exact robinPrimeBlock004_checks
  . exact robinPrimeBlock005_checks
  . exact robinPrimeBlock006_checks
  . exact robinPrimeBlock007_checks
  . exact robinPrimeBlock008_checks
  . exact robinPrimeBlock009_checks
  . exact robinPrimeBlock010_checks
  . exact robinPrimeBlock011_checks
  . exact robinPrimeBlock012_checks
  . exact robinPrimeBlock013_checks
  . exact robinPrimeBlock014_checks
  . exact robinPrimeBlock015_checks
  . exact robinPrimeBlock016_checks
  . exact robinPrimeBlock017_checks
  . exact robinPrimeBlock018_checks
  . exact robinPrimeBlock019_checks
  . exact robinPrimeBlock020_checks
  . exact robinPrimeBlock021_checks
  . exact robinPrimeBlock022_checks
  . exact robinPrimeBlock023_checks
  . exact robinPrimeBlock024_checks
  . exact robinPrimeBlock025_checks
  . exact robinPrimeBlock026_checks
  . exact robinPrimeBlock027_checks
  . exact robinPrimeBlock028_checks
  . exact robinPrimeBlock029_checks
  . exact robinPrimeBlock030_checks
  . exact robinPrimeBlock031_checks
  . exact robinPrimeBlock032_checks
  . exact robinPrimeBlock033_checks
  . exact robinPrimeBlock034_checks
  . exact robinPrimeBlock035_checks
  . exact robinPrimeBlock036_checks
  . exact robinPrimeBlock037_checks
  . exact robinPrimeBlock038_checks
  . exact robinPrimeBlock039_checks
  . exact robinPrimeBlock040_checks
  . exact robinPrimeBlock041_checks
  . exact robinPrimeBlock042_checks
  . exact robinPrimeBlock043_checks
  . exact robinPrimeBlock044_checks
  . exact robinPrimeBlock045_checks
  . exact robinPrimeBlock046_checks
  . exact robinPrimeBlock047_checks
  . exact robinPrimeBlock048_checks
  . exact robinPrimeBlock049_checks
  . exact robinPrimeBlock050_checks
  . exact robinPrimeBlock051_checks
  . exact robinPrimeBlock052_checks
  . exact robinPrimeBlock053_checks
  . exact robinPrimeBlock054_checks
  . exact robinPrimeBlock055_checks
  . exact robinPrimeBlock056_checks
  . exact robinPrimeBlock057_checks
  . exact robinPrimeBlock058_checks
  . exact robinPrimeBlock059_checks
  . exact robinPrimeBlock060_checks
  . exact robinPrimeBlock061_checks
  . exact robinPrimeBlock062_checks
  . exact robinPrimeBlock063_checks
  . exact robinPrimeBlock064_checks
  . exact robinPrimeBlock065_checks
  . exact robinPrimeBlock066_checks
  . exact robinPrimeBlock067_checks
  . exact robinPrimeBlock068_checks
  . exact robinPrimeBlock069_checks
  . exact robinPrimeBlock070_checks
  . exact robinPrimeBlock071_checks
  . exact robinPrimeBlock072_checks
  . exact robinPrimeBlock073_checks
  . exact robinPrimeBlock074_checks
  . exact robinPrimeBlock075_checks
  . exact robinPrimeBlock076_checks
  . exact robinPrimeBlock077_checks
  . exact robinPrimeBlock078_checks
  . exact robinPrimeBlock079_checks
  . exact robinPrimeBlock080_checks
  . exact robinPrimeBlock081_checks
  . exact robinPrimeBlock082_checks
  . exact robinPrimeBlock083_checks
  . exact robinPrimeBlock084_checks
  . exact robinPrimeBlock085_checks
  . exact robinPrimeBlock086_checks
  . exact robinPrimeBlock087_checks
  . exact robinPrimeBlock088_checks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow33_products : RobinFiniteProductChecks robinFiniteRow33 := by
  apply RobinFiniteProductChecks.of_first_layer_blocks
    (c := 57137) (tail := [328, 53, 21, 11, 8, 6, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2]) (bs := robinFiniteRow33Blocks) rfl
  . decide +kernel
  . exact robinFiniteRow33Blocks_checks
  . decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow33_checks : RobinFiniteRowChecks robinFiniteRow33 := by
  apply And.intro
  . decide +kernel
  . apply And.intro
    . exact robinFiniteRow33_products
    . decide +kernel
end Robin1984
end S_71

section S_72
namespace Robin1984
def robinFiniteRow34 : RobinFiniteRow where
  lo := (30165067587 / 500000)
  hi := (33566442549 / 500000)
  lambda := (1418388113 / 1000000000000000)
  gainUpper := (4925509389567 / 250000000000)
  heightMantissa := (5698791309671685549 / 4611686018427387904)
  logLoLower := (11007587011 / 1000000000)
  logHiLower := (2778607323 / 250000000)
  heightExponent := 92192
  cuts := [63731, 346, 55, 21, 12, 8, 6, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2]
def robinFiniteRow34Blocks : List RobinPrimeProductBlock := [
  robinPrimeBlock000,
  robinPrimeBlock001,
  robinPrimeBlock002,
  robinPrimeBlock003,
  robinPrimeBlock004,
  robinPrimeBlock005,
  robinPrimeBlock006,
  robinPrimeBlock007,
  robinPrimeBlock008,
  robinPrimeBlock009,
  robinPrimeBlock010,
  robinPrimeBlock011,
  robinPrimeBlock012,
  robinPrimeBlock013,
  robinPrimeBlock014,
  robinPrimeBlock015,
  robinPrimeBlock016,
  robinPrimeBlock017,
  robinPrimeBlock018,
  robinPrimeBlock019,
  robinPrimeBlock020,
  robinPrimeBlock021,
  robinPrimeBlock022,
  robinPrimeBlock023,
  robinPrimeBlock024,
  robinPrimeBlock025,
  robinPrimeBlock026,
  robinPrimeBlock027,
  robinPrimeBlock028,
  robinPrimeBlock029,
  robinPrimeBlock030,
  robinPrimeBlock031,
  robinPrimeBlock032,
  robinPrimeBlock033,
  robinPrimeBlock034,
  robinPrimeBlock035,
  robinPrimeBlock036,
  robinPrimeBlock037,
  robinPrimeBlock038,
  robinPrimeBlock039,
  robinPrimeBlock040,
  robinPrimeBlock041,
  robinPrimeBlock042,
  robinPrimeBlock043,
  robinPrimeBlock044,
  robinPrimeBlock045,
  robinPrimeBlock046,
  robinPrimeBlock047,
  robinPrimeBlock048,
  robinPrimeBlock049,
  robinPrimeBlock050,
  robinPrimeBlock051,
  robinPrimeBlock052,
  robinPrimeBlock053,
  robinPrimeBlock054,
  robinPrimeBlock055,
  robinPrimeBlock056,
  robinPrimeBlock057,
  robinPrimeBlock058,
  robinPrimeBlock059,
  robinPrimeBlock060,
  robinPrimeBlock061,
  robinPrimeBlock062,
  robinPrimeBlock063,
  robinPrimeBlock064,
  robinPrimeBlock065,
  robinPrimeBlock066,
  robinPrimeBlock067,
  robinPrimeBlock068,
  robinPrimeBlock069,
  robinPrimeBlock070,
  robinPrimeBlock071,
  robinPrimeBlock072,
  robinPrimeBlock073,
  robinPrimeBlock074,
  robinPrimeBlock075,
  robinPrimeBlock076,
  robinPrimeBlock077,
  robinPrimeBlock078,
  robinPrimeBlock079,
  robinPrimeBlock080,
  robinPrimeBlock081,
  robinPrimeBlock082,
  robinPrimeBlock083,
  robinPrimeBlock084,
  robinPrimeBlock085,
  robinPrimeBlock086,
  robinPrimeBlock087,
  robinPrimeBlock088,
  robinPrimeBlock089,
  robinPrimeBlock090,
  robinPrimeBlock091,
  robinPrimeBlock092,
  robinPrimeBlock093,
  robinPrimeBlock094,
  robinPrimeBlock095,
  robinPrimeBlock096]
theorem robinFiniteRow34Blocks_checks :
    forall b, Membership.mem robinFiniteRow34Blocks b -> RobinPrimeProductBlockChecks b := by
  intro b hb
  simp only [robinFiniteRow34Blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  all_goals subst b
  . exact robinPrimeBlock000_checks
  . exact robinPrimeBlock001_checks
  . exact robinPrimeBlock002_checks
  . exact robinPrimeBlock003_checks
  . exact robinPrimeBlock004_checks
  . exact robinPrimeBlock005_checks
  . exact robinPrimeBlock006_checks
  . exact robinPrimeBlock007_checks
  . exact robinPrimeBlock008_checks
  . exact robinPrimeBlock009_checks
  . exact robinPrimeBlock010_checks
  . exact robinPrimeBlock011_checks
  . exact robinPrimeBlock012_checks
  . exact robinPrimeBlock013_checks
  . exact robinPrimeBlock014_checks
  . exact robinPrimeBlock015_checks
  . exact robinPrimeBlock016_checks
  . exact robinPrimeBlock017_checks
  . exact robinPrimeBlock018_checks
  . exact robinPrimeBlock019_checks
  . exact robinPrimeBlock020_checks
  . exact robinPrimeBlock021_checks
  . exact robinPrimeBlock022_checks
  . exact robinPrimeBlock023_checks
  . exact robinPrimeBlock024_checks
  . exact robinPrimeBlock025_checks
  . exact robinPrimeBlock026_checks
  . exact robinPrimeBlock027_checks
  . exact robinPrimeBlock028_checks
  . exact robinPrimeBlock029_checks
  . exact robinPrimeBlock030_checks
  . exact robinPrimeBlock031_checks
  . exact robinPrimeBlock032_checks
  . exact robinPrimeBlock033_checks
  . exact robinPrimeBlock034_checks
  . exact robinPrimeBlock035_checks
  . exact robinPrimeBlock036_checks
  . exact robinPrimeBlock037_checks
  . exact robinPrimeBlock038_checks
  . exact robinPrimeBlock039_checks
  . exact robinPrimeBlock040_checks
  . exact robinPrimeBlock041_checks
  . exact robinPrimeBlock042_checks
  . exact robinPrimeBlock043_checks
  . exact robinPrimeBlock044_checks
  . exact robinPrimeBlock045_checks
  . exact robinPrimeBlock046_checks
  . exact robinPrimeBlock047_checks
  . exact robinPrimeBlock048_checks
  . exact robinPrimeBlock049_checks
  . exact robinPrimeBlock050_checks
  . exact robinPrimeBlock051_checks
  . exact robinPrimeBlock052_checks
  . exact robinPrimeBlock053_checks
  . exact robinPrimeBlock054_checks
  . exact robinPrimeBlock055_checks
  . exact robinPrimeBlock056_checks
  . exact robinPrimeBlock057_checks
  . exact robinPrimeBlock058_checks
  . exact robinPrimeBlock059_checks
  . exact robinPrimeBlock060_checks
  . exact robinPrimeBlock061_checks
  . exact robinPrimeBlock062_checks
  . exact robinPrimeBlock063_checks
  . exact robinPrimeBlock064_checks
  . exact robinPrimeBlock065_checks
  . exact robinPrimeBlock066_checks
  . exact robinPrimeBlock067_checks
  . exact robinPrimeBlock068_checks
  . exact robinPrimeBlock069_checks
  . exact robinPrimeBlock070_checks
  . exact robinPrimeBlock071_checks
  . exact robinPrimeBlock072_checks
  . exact robinPrimeBlock073_checks
  . exact robinPrimeBlock074_checks
  . exact robinPrimeBlock075_checks
  . exact robinPrimeBlock076_checks
  . exact robinPrimeBlock077_checks
  . exact robinPrimeBlock078_checks
  . exact robinPrimeBlock079_checks
  . exact robinPrimeBlock080_checks
  . exact robinPrimeBlock081_checks
  . exact robinPrimeBlock082_checks
  . exact robinPrimeBlock083_checks
  . exact robinPrimeBlock084_checks
  . exact robinPrimeBlock085_checks
  . exact robinPrimeBlock086_checks
  . exact robinPrimeBlock087_checks
  . exact robinPrimeBlock088_checks
  . exact robinPrimeBlock089_checks
  . exact robinPrimeBlock090_checks
  . exact robinPrimeBlock091_checks
  . exact robinPrimeBlock092_checks
  . exact robinPrimeBlock093_checks
  . exact robinPrimeBlock094_checks
  . exact robinPrimeBlock095_checks
  . exact robinPrimeBlock096_checks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow34_products : RobinFiniteProductChecks robinFiniteRow34 := by
  apply RobinFiniteProductChecks.of_first_layer_blocks
    (c := 63731) (tail := [346, 55, 21, 12, 8, 6, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2]) (bs := robinFiniteRow34Blocks) rfl
  . decide +kernel
  . exact robinFiniteRow34Blocks_checks
  . decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow34_checks : RobinFiniteRowChecks robinFiniteRow34 := by
  apply And.intro
  . decide +kernel
  . apply And.intro
    . exact robinFiniteRow34_products
    . decide +kernel
end Robin1984
end S_72

section S_73
namespace Robin1984
def robinFiniteRow35 : RobinFiniteRow where
  lo := (33566442549 / 500000)
  hi := (37283397387 / 500000)
  lambda := (157973183 / 125000000000000)
  gainUpper := (19886145984323 / 1000000000000)
  heightMantissa := (33702234942557961101 / 18446744073709551616)
  logLoLower := (2778607323 / 250000000)
  logHiLower := (448778023 / 40000000)
  heightExponent := 102220
  cuts := [70849, 365, 57, 22, 12, 8, 6, 5, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2]
def robinFiniteRow35Blocks : List RobinPrimeProductBlock := [
  robinPrimeBlock000,
  robinPrimeBlock001,
  robinPrimeBlock002,
  robinPrimeBlock003,
  robinPrimeBlock004,
  robinPrimeBlock005,
  robinPrimeBlock006,
  robinPrimeBlock007,
  robinPrimeBlock008,
  robinPrimeBlock009,
  robinPrimeBlock010,
  robinPrimeBlock011,
  robinPrimeBlock012,
  robinPrimeBlock013,
  robinPrimeBlock014,
  robinPrimeBlock015,
  robinPrimeBlock016,
  robinPrimeBlock017,
  robinPrimeBlock018,
  robinPrimeBlock019,
  robinPrimeBlock020,
  robinPrimeBlock021,
  robinPrimeBlock022,
  robinPrimeBlock023,
  robinPrimeBlock024,
  robinPrimeBlock025,
  robinPrimeBlock026,
  robinPrimeBlock027,
  robinPrimeBlock028,
  robinPrimeBlock029,
  robinPrimeBlock030,
  robinPrimeBlock031,
  robinPrimeBlock032,
  robinPrimeBlock033,
  robinPrimeBlock034,
  robinPrimeBlock035,
  robinPrimeBlock036,
  robinPrimeBlock037,
  robinPrimeBlock038,
  robinPrimeBlock039,
  robinPrimeBlock040,
  robinPrimeBlock041,
  robinPrimeBlock042,
  robinPrimeBlock043,
  robinPrimeBlock044,
  robinPrimeBlock045,
  robinPrimeBlock046,
  robinPrimeBlock047,
  robinPrimeBlock048,
  robinPrimeBlock049,
  robinPrimeBlock050,
  robinPrimeBlock051,
  robinPrimeBlock052,
  robinPrimeBlock053,
  robinPrimeBlock054,
  robinPrimeBlock055,
  robinPrimeBlock056,
  robinPrimeBlock057,
  robinPrimeBlock058,
  robinPrimeBlock059,
  robinPrimeBlock060,
  robinPrimeBlock061,
  robinPrimeBlock062,
  robinPrimeBlock063,
  robinPrimeBlock064,
  robinPrimeBlock065,
  robinPrimeBlock066,
  robinPrimeBlock067,
  robinPrimeBlock068,
  robinPrimeBlock069,
  robinPrimeBlock070,
  robinPrimeBlock071,
  robinPrimeBlock072,
  robinPrimeBlock073,
  robinPrimeBlock074,
  robinPrimeBlock075,
  robinPrimeBlock076,
  robinPrimeBlock077,
  robinPrimeBlock078,
  robinPrimeBlock079,
  robinPrimeBlock080,
  robinPrimeBlock081,
  robinPrimeBlock082,
  robinPrimeBlock083,
  robinPrimeBlock084,
  robinPrimeBlock085,
  robinPrimeBlock086,
  robinPrimeBlock087,
  robinPrimeBlock088,
  robinPrimeBlock089,
  robinPrimeBlock090,
  robinPrimeBlock091,
  robinPrimeBlock092,
  robinPrimeBlock093,
  robinPrimeBlock094,
  robinPrimeBlock095,
  robinPrimeBlock096,
  robinPrimeBlock097,
  robinPrimeBlock098,
  robinPrimeBlock099,
  robinPrimeBlock100,
  robinPrimeBlock101,
  robinPrimeBlock102,
  robinPrimeBlock103,
  robinPrimeBlock104]
theorem robinFiniteRow35Blocks_checks :
    forall b, Membership.mem robinFiniteRow35Blocks b -> RobinPrimeProductBlockChecks b := by
  intro b hb
  simp only [robinFiniteRow35Blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  all_goals subst b
  . exact robinPrimeBlock000_checks
  . exact robinPrimeBlock001_checks
  . exact robinPrimeBlock002_checks
  . exact robinPrimeBlock003_checks
  . exact robinPrimeBlock004_checks
  . exact robinPrimeBlock005_checks
  . exact robinPrimeBlock006_checks
  . exact robinPrimeBlock007_checks
  . exact robinPrimeBlock008_checks
  . exact robinPrimeBlock009_checks
  . exact robinPrimeBlock010_checks
  . exact robinPrimeBlock011_checks
  . exact robinPrimeBlock012_checks
  . exact robinPrimeBlock013_checks
  . exact robinPrimeBlock014_checks
  . exact robinPrimeBlock015_checks
  . exact robinPrimeBlock016_checks
  . exact robinPrimeBlock017_checks
  . exact robinPrimeBlock018_checks
  . exact robinPrimeBlock019_checks
  . exact robinPrimeBlock020_checks
  . exact robinPrimeBlock021_checks
  . exact robinPrimeBlock022_checks
  . exact robinPrimeBlock023_checks
  . exact robinPrimeBlock024_checks
  . exact robinPrimeBlock025_checks
  . exact robinPrimeBlock026_checks
  . exact robinPrimeBlock027_checks
  . exact robinPrimeBlock028_checks
  . exact robinPrimeBlock029_checks
  . exact robinPrimeBlock030_checks
  . exact robinPrimeBlock031_checks
  . exact robinPrimeBlock032_checks
  . exact robinPrimeBlock033_checks
  . exact robinPrimeBlock034_checks
  . exact robinPrimeBlock035_checks
  . exact robinPrimeBlock036_checks
  . exact robinPrimeBlock037_checks
  . exact robinPrimeBlock038_checks
  . exact robinPrimeBlock039_checks
  . exact robinPrimeBlock040_checks
  . exact robinPrimeBlock041_checks
  . exact robinPrimeBlock042_checks
  . exact robinPrimeBlock043_checks
  . exact robinPrimeBlock044_checks
  . exact robinPrimeBlock045_checks
  . exact robinPrimeBlock046_checks
  . exact robinPrimeBlock047_checks
  . exact robinPrimeBlock048_checks
  . exact robinPrimeBlock049_checks
  . exact robinPrimeBlock050_checks
  . exact robinPrimeBlock051_checks
  . exact robinPrimeBlock052_checks
  . exact robinPrimeBlock053_checks
  . exact robinPrimeBlock054_checks
  . exact robinPrimeBlock055_checks
  . exact robinPrimeBlock056_checks
  . exact robinPrimeBlock057_checks
  . exact robinPrimeBlock058_checks
  . exact robinPrimeBlock059_checks
  . exact robinPrimeBlock060_checks
  . exact robinPrimeBlock061_checks
  . exact robinPrimeBlock062_checks
  . exact robinPrimeBlock063_checks
  . exact robinPrimeBlock064_checks
  . exact robinPrimeBlock065_checks
  . exact robinPrimeBlock066_checks
  . exact robinPrimeBlock067_checks
  . exact robinPrimeBlock068_checks
  . exact robinPrimeBlock069_checks
  . exact robinPrimeBlock070_checks
  . exact robinPrimeBlock071_checks
  . exact robinPrimeBlock072_checks
  . exact robinPrimeBlock073_checks
  . exact robinPrimeBlock074_checks
  . exact robinPrimeBlock075_checks
  . exact robinPrimeBlock076_checks
  . exact robinPrimeBlock077_checks
  . exact robinPrimeBlock078_checks
  . exact robinPrimeBlock079_checks
  . exact robinPrimeBlock080_checks
  . exact robinPrimeBlock081_checks
  . exact robinPrimeBlock082_checks
  . exact robinPrimeBlock083_checks
  . exact robinPrimeBlock084_checks
  . exact robinPrimeBlock085_checks
  . exact robinPrimeBlock086_checks
  . exact robinPrimeBlock087_checks
  . exact robinPrimeBlock088_checks
  . exact robinPrimeBlock089_checks
  . exact robinPrimeBlock090_checks
  . exact robinPrimeBlock091_checks
  . exact robinPrimeBlock092_checks
  . exact robinPrimeBlock093_checks
  . exact robinPrimeBlock094_checks
  . exact robinPrimeBlock095_checks
  . exact robinPrimeBlock096_checks
  . exact robinPrimeBlock097_checks
  . exact robinPrimeBlock098_checks
  . exact robinPrimeBlock099_checks
  . exact robinPrimeBlock100_checks
  . exact robinPrimeBlock101_checks
  . exact robinPrimeBlock102_checks
  . exact robinPrimeBlock103_checks
  . exact robinPrimeBlock104_checks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow35_products : RobinFiniteProductChecks robinFiniteRow35 := by
  apply RobinFiniteProductChecks.of_first_layer_blocks
    (c := 70849) (tail := [365, 57, 22, 12, 8, 6, 5, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2]) (bs := robinFiniteRow35Blocks) rfl
  . decide +kernel
  . exact robinFiniteRow35Blocks_checks
  . decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem robinFiniteRow35_checks : RobinFiniteRowChecks robinFiniteRow35 := by
  apply And.intro
  . decide +kernel
  . apply And.intro
    . exact robinFiniteRow35_products
    . decide +kernel
end Robin1984
end S_73

section S_74
namespace Robin1984
def RobinFiniteCover (lo hi : Rat) : List RobinFiniteRow -> Prop
  | [] => lo = hi
  | r :: rs => And (lo = r.lo) (And (r.lo <= r.hi) (RobinFiniteCover r.hi hi rs))
instance robinFiniteCoverDecidable (lo hi : Rat) (rs : List RobinFiniteRow) :
    Decidable (RobinFiniteCover lo hi rs) :=
  match rs with
  | [] => inferInstanceAs (Decidable (lo = hi))
  | r :: tail => by
    letI := robinFiniteCoverDecidable r.hi hi tail
    exact inferInstanceAs (Decidable (And _ (And _ _)))
theorem RobinFiniteCover.exists_row {lo hi : Rat} {rs : List RobinFiniteRow}
    (h : RobinFiniteCover lo hi rs) {H : Real} (hLo : (lo : Real) <= H) (hHi : H < (hi : Real)) :
    Exists fun r : RobinFiniteRow =>
      And (Membership.mem rs r) (And ((r.lo : Real) <= H) (H <= (r.hi : Real))) := by
  induction rs generalizing lo with
  | nil =>
    change lo = hi at h
    subst lo
    exact False.elim (not_lt_of_ge hLo hHi)
  | cons r tail ih =>
    change And (lo = r.lo) (And (r.lo <= r.hi) (RobinFiniteCover r.hi hi tail)) at h
    by_cases hSplit : H <= (r.hi : Real)
    . refine Exists.intro r (And.intro (by simp) (And.intro ?_ hSplit))
      rw [<- h.1]
      exact hLo
    . choose s hs using ih h.2.2 (le_of_lt (lt_of_not_ge hSplit))
      exact Exists.intro s (And.intro (List.mem_cons_of_mem r hs.1) hs.2)
theorem nativeRobinInequality_of_finite_cover {lo hi : Rat} {rs : List RobinFiniteRow}
    (hCover : RobinFiniteCover lo hi rs)
    (hRows : forall r, Membership.mem rs r -> RobinFiniteRowChecks r)
    {n : Nat} (hn : 5040 < n)
    (hLo : (lo : Real) <= Real.log (n : Real))
    (hHi : Real.log (n : Real) < (hi : Real)) :
    Robin1984.Core.NativeRobinInequality n := by
  choose r hr using hCover.exists_row hLo hHi
  exact (hRows r hr.1).sound hn hr.2.1 hr.2.2
end Robin1984
end S_74

section S_75
namespace Robin1984
def robinFiniteRows : List RobinFiniteRow := [
  robinFiniteRow00,
  robinFiniteRow01,
  robinFiniteRow02,
  robinFiniteRow03,
  robinFiniteRow04,
  robinFiniteRow05,
  robinFiniteRow06,
  robinFiniteRow07,
  robinFiniteRow08,
  robinFiniteRow09,
  robinFiniteRow10,
  robinFiniteRow11,
  robinFiniteRow12,
  robinFiniteRow13,
  robinFiniteRow14,
  robinFiniteRow15,
  robinFiniteRow16,
  robinFiniteRow17,
  robinFiniteRow18,
  robinFiniteRow19,
  robinFiniteRow20,
  robinFiniteRow21,
  robinFiniteRow22,
  robinFiniteRow23,
  robinFiniteRow24,
  robinFiniteRow25,
  robinFiniteRow26,
  robinFiniteRow27,
  robinFiniteRow28,
  robinFiniteRow29,
  robinFiniteRow30,
  robinFiniteRow31,
  robinFiniteRow32,
  robinFiniteRow33,
  robinFiniteRow34,
  robinFiniteRow35
]
theorem robinFiniteRows_checks (r : RobinFiniteRow)
    (hr : Membership.mem robinFiniteRows r) : RobinFiniteRowChecks r := by
  simp only [robinFiniteRows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  all_goals subst r
  . exact robinFiniteRow00_checks
  . exact robinFiniteRow01_checks
  . exact robinFiniteRow02_checks
  . exact robinFiniteRow03_checks
  . exact robinFiniteRow04_checks
  . exact robinFiniteRow05_checks
  . exact robinFiniteRow06_checks
  . exact robinFiniteRow07_checks
  . exact robinFiniteRow08_checks
  . exact robinFiniteRow09_checks
  . exact robinFiniteRow10_checks
  . exact robinFiniteRow11_checks
  . exact robinFiniteRow12_checks
  . exact robinFiniteRow13_checks
  . exact robinFiniteRow14_checks
  . exact robinFiniteRow15_checks
  . exact robinFiniteRow16_checks
  . exact robinFiniteRow17_checks
  . exact robinFiniteRow18_checks
  . exact robinFiniteRow19_checks
  . exact robinFiniteRow20_checks
  . exact robinFiniteRow21_checks
  . exact robinFiniteRow22_checks
  . exact robinFiniteRow23_checks
  . exact robinFiniteRow24_checks
  . exact robinFiniteRow25_checks
  . exact robinFiniteRow26_checks
  . exact robinFiniteRow27_checks
  . exact robinFiniteRow28_checks
  . exact robinFiniteRow29_checks
  . exact robinFiniteRow30_checks
  . exact robinFiniteRow31_checks
  . exact robinFiniteRow32_checks
  . exact robinFiniteRow33_checks
  . exact robinFiniteRow34_checks
  . exact robinFiniteRow35_checks
theorem robinFiniteRows_cover :
    RobinFiniteCover (336 / 25) (37283397387 / 500000) robinFiniteRows := by
  decide +kernel
end Robin1984
end S_75

section S_76
namespace Robin1984
noncomputable section
def RobinFiniteTangentCACoverage (N : Nat) : Prop :=
  And
    (forall n : Nat, 5040 < n -> n < N ->
      Robin1984.Core.NativeRobinInequality n)
    (forall n q : Nat, 5040 < n -> N <= n ->
      IsColossallyAbundantWith q (robinFrontierCutoff n) ->
        Robin1984.Core.NativeRobinInequality q)
theorem nativeRobinInequalityAll_iff_finiteTangentCACoverage
    {N : Nat}
    (hN : forall n : Nat, N <= n ->
      robinFrontierCutoff n < ca5040To55440Cutoff) :
    Robin1984.Core.NativeRobinInequalityAll <->
      RobinFiniteTangentCACoverage N := by
  constructor
  case mp =>
    intro hRobin
    exact And.intro
      (fun n hn _hnN => hRobin n hn)
      (fun n q hn hnN hqCA =>
        hRobin q
          (tangentCAMaximizer_above_5040_at_startup_cutoff
            hn (hN n hnN) hqCA))
  case mpr =>
    intro hCoverage n hn
    by_cases hnN : n < N
    case pos =>
      exact hCoverage.1 n hn hnN
    case neg =>
      have hNn : N <= n := Nat.le_of_not_gt hnN
      have hLambdaPos : 0 < robinFrontierCutoff n :=
        robinFrontierCutoff_pos_of_cutoff hn
      choose q hqCA using exists_colossallyAbundantWith hLambdaPos
      have hqCut : 5040 < q :=
        tangentCAMaximizer_above_5040_at_startup_cutoff
          hn (hN n hNn) hqCA
      have hqRobin : Robin1984.Core.NativeRobinInequality q :=
        hCoverage.2 n q hn hNn hqCA
      exact nativeRobinInequality_of_tangent_colossallyAbundant
        hn hqCut hqCA hqRobin
end
end Robin1984
end S_76

section S_77
namespace Robin1984
noncomputable section
theorem rational_336_div_25_lt_log_720720 :
    (336 : Real) / 25 < Real.log (720720 : Real) := by
  have hPowNat : 2 ^ 97 < (720720 : Nat) ^ 5 := by
    norm_num
  have hPowReal : (2 : Real) ^ 97 < (720720 : Real) ^ 5 := by
    exact_mod_cast hPowNat
  have hLog :=
    Real.log_lt_log (pow_pos (by norm_num : (0 : Real) < 2) 97) hPowReal
  have hExpanded :
      (97 : Real) * Real.log 2 <
        5 * Real.log (720720 : Real) := by
    simpa [Real.log_pow] using hLog
  have hRational :
      5 * ((336 : Real) / 25) < (97 : Real) * Real.log 2 := by
    nlinarith [Real.log_two_gt_d9]
  nlinarith
theorem rational_129_div_50_lt_log_336_div_25 :
    (129 : Real) / 50 < Real.log ((336 : Real) / 25) := by
  have hPow :
      (2 : Real) ^ 67 < ((336 : Real) / 25) ^ 18 := by
    norm_num
  have hLog :=
    Real.log_lt_log (pow_pos (by norm_num : (0 : Real) < 2) 67) hPow
  have hExpanded :
      (67 : Real) * Real.log 2 <
        18 * Real.log ((336 : Real) / 25) := by
    simpa [Real.log_pow] using hLog
  have hRational :
      18 * ((129 : Real) / 50) < (67 : Real) * Real.log 2 := by
    nlinarith [Real.log_two_gt_d9]
  nlinarith
theorem rational_129_div_50_lt_log_log_720720 :
    (129 : Real) / 50 <
      Real.log (Real.log (720720 : Real)) := by
  have hApos : (0 : Real) < (336 : Real) / 25 := by norm_num
  have hMono :
      Real.log ((336 : Real) / 25) <
        Real.log (Real.log (720720 : Real)) :=
    Real.log_lt_log hApos rational_336_div_25_lt_log_720720
  exact lt_trans rational_129_div_50_lt_log_336_div_25 hMono
theorem thirty_four_lt_log_mul_log_log_720720 :
    (34 : Real) <
      Real.log (720720 : Real) *
        Real.log (Real.log (720720 : Real)) := by
  have hProduct :
      ((336 : Real) / 25) * ((129 : Real) / 50) <
        Real.log (720720 : Real) *
          Real.log (Real.log (720720 : Real)) :=
    mul_lt_mul rational_336_div_25_lt_log_720720
      (le_of_lt rational_129_div_50_lt_log_log_720720)
      (by norm_num : (0 : Real) < 129 / 50)
      (le_of_lt (lt_trans (by norm_num : (0 : Real) < 336 / 25)
        rational_336_div_25_lt_log_720720))
  have hThirtyFour :
      (34 : Real) < ((336 : Real) / 25) * ((129 : Real) / 50) := by
    norm_num
  exact lt_trans hThirtyFour hProduct
theorem robinFrontierCutoff_720720_lt_one_div_34 :
    robinFrontierCutoff 720720 < (1 : Real) / 34 := by
  have hInv :=
    one_div_lt_one_div_of_lt (by norm_num : (0 : Real) < 34)
      thirty_four_lt_log_mul_log_log_720720
  unfold robinFrontierCutoff
  simpa [one_div] using hInv
theorem robinFrontierCutoff_720720_lt_ca5040To55440Cutoff :
    robinFrontierCutoff 720720 < ca5040To55440Cutoff :=
  lt_trans robinFrontierCutoff_720720_lt_one_div_34
    ca5040To55440Cutoff_lower
theorem robinFrontierCutoff_lt_ca5040To55440Cutoff_of_720720_le
    {n : Nat} (hn : 720720 <= n) :
    robinFrontierCutoff n < ca5040To55440Cutoff := by
  have hAnti :
      robinFrontierCutoff n <= robinFrontierCutoff 720720 :=
    robinFrontierCutoff_antitone_above_cutoff
      (by norm_num : 5040 < 720720) hn
  exact lt_of_le_of_lt hAnti
    robinFrontierCutoff_720720_lt_ca5040To55440Cutoff
theorem nativeRobinInequalityAll_iff_tangentCoverage_720720 :
    Robin1984.Core.NativeRobinInequalityAll <->
      RobinFiniteTangentCACoverage 720720 :=
  nativeRobinInequalityAll_iff_finiteTangentCACoverage
    (fun n hn =>
      robinFrontierCutoff_lt_ca5040To55440Cutoff_of_720720_le
        (n := n) hn)
end
end Robin1984
end S_77


theorem OMA.solution : OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R2.H4 := by
  intro n hLower hUpper
  have hLog : Real.log (720720 : Real) ≤ Real.log (n : Real) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hLower)
  have hLo : (336 : Real) / 25 ≤ Real.log (n : Real) :=
    Robin1984.rational_336_div_25_lt_log_720720.le.trans hLog
  have hHi : Real.log (n : Real) < (37283397387 : Real) / 500000 := by
    calc Real.log (n : Real) < 74500 := hUpper
      _ < (37283397387 : Real) / 500000 := by norm_num
  apply Robin1984.nativeRobinInequality_of_finite_cover
    Robin1984.robinFiniteRows_cover Robin1984.robinFiniteRows_checks (by omega)
  · convert hLo using 1; norm_num
  · simpa using hHi
