import OMAStatements.S_mo_495109

namespace OMA.S_mo_495109.Disproof

open MeasureTheory Filter Topology Set
open scoped BigOperators ENNReal

-- Parameters: P 0 = 1, P (k+1) = P k * M k, where M k = 100 * (k+2) * (k+3) * (k+4)^4 * P k
private def P : ℕ → ℕ
  | 0 => 1
  | k + 1 => P k * (100 * (k + 2) * (k + 3) * (k + 4) ^ 4 * P k)

private def M (k : ℕ) : ℕ := 100 * (k + 2) * (k + 3) * (k + 4) ^ 4 * P k

private lemma P_succ (k : ℕ) : P (k + 1) = P k * M k := rfl

private lemma P_pos : ∀ k, 0 < P k
  | 0 => Nat.zero_lt_one
  | k + 1 => by
    have hk := P_pos k
    rw [P_succ]
    dsimp only [M]
    positivity

private lemma M_pos (k : ℕ) : 0 < M k := by
  have hk := P_pos k
  dsimp only [M]
  positivity

private lemma M_ge_two (k : ℕ) : 2 ≤ M k := by
  have hk := P_pos k
  dsimp only [M]
  have h4 : 1 ≤ (k + 4) ^ 4 := Nat.one_le_pow 4 _ (by omega)
  have h1 : 1 ≤ (k + 2) * (k + 3) * (k + 4) ^ 4 * P k :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) h4) hk
  nlinarith

private lemma P_strictMono : StrictMono P :=
  strictMono_nat_of_lt_succ fun k => by
    rw [P_succ]
    exact lt_mul_of_one_lt_right (P_pos k) (by have := M_ge_two k; omega)

private lemma dvd_P_succ (k : ℕ) : (k + 2) * (k + 3) ∣ P (k + 1) := by
  rw [P_succ]; dsimp only [M]
  refine ⟨P k * (100 * (k + 4) ^ 4 * P k), ?_⟩; ring

private def L (k : ℕ) : ℕ := P (k + 1) / ((k + 2) * (k + 3))

private lemma L_mul (k : ℕ) : L k * ((k + 2) * (k + 3)) = P (k + 1) :=
  Nat.div_mul_cancel (dvd_P_succ k)

-- Odometer space Ω = ∀ k : ℕ, Fin (M k) with discrete measurable space on each factor
private abbrev Odom := ∀ k : ℕ, Fin (M k)

private noncomputable def factorMeas (k : ℕ) : Measure (Fin (M k)) :=
  ((M k : ℝ≥0∞)⁻¹) • Measure.count

private instance factorMeas_prob (k : ℕ) : IsProbabilityMeasure (factorMeas k) := by
  constructor
  rw [factorMeas, Measure.smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (M_pos k).ne') (ENNReal.natCast_ne_top _)

private noncomputable def μ : Measure Odom := Measure.infinitePi factorMeas

private instance μ_prob : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi factorMeas))

-- Base-M evaluation of first k coordinates into Fin (P k)
private def proj : (k : ℕ) → Odom → ℕ
  | 0, _ => 0
  | k + 1, ω => proj k ω + (ω k).val * P k

private lemma proj_lt : ∀ k ω, proj k ω < P k
  | 0, _ => Nat.zero_lt_one
  | k + 1, ω => by
    have hk := proj_lt k ω
    have hω := (ω k).isLt
    rw [proj, P_succ]
    calc proj k ω + (ω k).val * P k
        < P k + (ω k).val * P k := Nat.add_lt_add_right hk _
      _ = ((ω k).val + 1) * P k := by ring
      _ ≤ M k * P k := Nat.mul_le_mul_right _ hω
      _ = P k * M k := mul_comm _ _

private lemma proj_mod_eq (k : ℕ) (ω : Odom) : proj (k + 1) ω % P k = proj k ω := by
  rw [proj, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (proj_lt k ω)]

private lemma proj_div_eq (k : ℕ) (ω : Odom) : proj (k + 1) ω / P k = (ω k).val := by
  rw [proj, Nat.add_mul_div_right _ _ (P_pos k), Nat.div_eq_of_lt (proj_lt k ω), zero_add]

private lemma P_dvd_of_le {a b : ℕ} (h : a ≤ b) : P a ∣ P b := by
  induction h with
  | refl => exact dvd_refl _
  | @step m _ ihm => exact dvd_trans ihm ⟨M m, rfl⟩

private lemma proj_mod_le : ∀ {j k : ℕ}, j ≤ k → ∀ ω, proj k ω % P j = proj j ω := by
  intro j k hjk
  induction hjk with
  | refl => intro ω; exact Nat.mod_eq_of_lt (proj_lt j ω)
  | @step m hjm ih =>
    intro ω
    rw [← Nat.mod_mod_of_dvd (proj (m + 1) ω) (P_dvd_of_le hjm), proj_mod_eq, ih]

private lemma proj_measurable : ∀ k, Measurable (proj k)
  | 0 => measurable_const
  | k + 1 => by
    change Measurable (fun ω : Odom => proj k ω + (ω k).val * P k)
    exact (proj_measurable k).add ((measurable_from_top.comp (measurable_pi_apply k)).mul_const _)

-- Odometer map T: add 1 with carry
private def carry : (k : ℕ) → Odom → Bool
  | 0, _ => true
  | k + 1, ω => carry k ω && decide ((ω k).val + 1 = M k)

private def T (ω : Odom) (k : ℕ) : Fin (M k) :=
  if carry k ω then
    if h : (ω k).val + 1 < M k then ⟨(ω k).val + 1, h⟩ else ⟨0, M_pos k⟩
  else ω k

private lemma carry_iff : ∀ k ω, carry k ω = true ↔ proj k ω + 1 = P k
  | 0, _ => by simp [carry, proj, P]
  | k + 1, ω => by
    simp only [carry, Bool.and_eq_true, decide_eq_true_eq, carry_iff k ω, proj, P_succ]
    have hlt := proj_lt k ω
    have hω := (ω k).isLt
    constructor
    · rintro ⟨h1, h2⟩
      calc proj k ω + (ω k).val * P k + 1 = (proj k ω + 1) + (ω k).val * P k := by ring
        _ = P k + (ω k).val * P k := by rw [h1]
        _ = ((ω k).val + 1) * P k := by ring
        _ = M k * P k := by rw [h2]
        _ = P k * M k := mul_comm _ _
    · intro h
      have hdiv : (proj k ω + (ω k).val * P k + 1) / P k = M k := by
        rw [h, Nat.mul_div_cancel_left _ (P_pos k)]
      have hmod : (proj k ω + (ω k).val * P k + 1) % P k = 0 := by
        rw [h, Nat.mul_mod_right]
      have h1 : proj k ω + 1 = P k := by
        have hlt2 : proj k ω + 1 ≤ P k := hlt
        rcases eq_or_lt_of_le hlt2 with heq | hlt3
        · exact heq
        · exfalso
          have : (proj k ω + (ω k).val * P k + 1) % P k = proj k ω + 1 := by
            rw [show proj k ω + (ω k).val * P k + 1 = (proj k ω + 1) + (ω k).val * P k by ring,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt3]
          omega
      refine ⟨h1, ?_⟩
      have hmul : ((ω k).val + 1) * P k = M k * P k := by
        have : proj k ω + (ω k).val * P k + 1 = ((ω k).val + 1) * P k := by
          calc proj k ω + (ω k).val * P k + 1 = (proj k ω + 1) + (ω k).val * P k := by ring
            _ = P k + (ω k).val * P k := by rw [h1]
            _ = ((ω k).val + 1) * P k := by ring
        linarith [mul_comm (P k) (M k)]
      exact Nat.eq_of_mul_eq_mul_right (P_pos k) hmul

private lemma proj_T : ∀ k ω, proj k (T ω) = (proj k ω + 1) % P k
  | 0, _ => by simp [proj, P]
  | k + 1, ω => by
    rw [proj, proj_T k ω]
    have hlt := proj_lt k ω
    have hω := (ω k).isLt
    by_cases hc : carry k ω = true
    · have hpk : proj k ω + 1 = P k := (carry_iff k ω).mp hc
      rw [hpk, Nat.mod_self, zero_add]
      dsimp only [T]
      rw [if_pos hc]
      split_ifs with hltm
      · simp only
        have hsum : proj k ω + (ω k).val * P k + 1 = ((ω k).val + 1) * P k := by
          calc proj k ω + (ω k).val * P k + 1 = (proj k ω + 1) + (ω k).val * P k := by ring
            _ = P k + (ω k).val * P k := by rw [hpk]
            _ = ((ω k).val + 1) * P k := by ring
        rw [proj, hsum, Nat.mod_eq_of_lt]
        rw [P_succ, mul_comm (P k)]
        exact Nat.mul_lt_mul_of_pos_right hltm (P_pos k)
      · simp only [zero_mul]
        have heq : (ω k).val + 1 = M k := by omega
        have hsum : proj k ω + (ω k).val * P k + 1 = P (k + 1) := by
          rw [P_succ]
          calc proj k ω + (ω k).val * P k + 1 = (proj k ω + 1) + (ω k).val * P k := by ring
            _ = P k + (ω k).val * P k := by rw [hpk]
            _ = ((ω k).val + 1) * P k := by ring
            _ = M k * P k := by rw [heq]
            _ = P k * M k := mul_comm _ _
        rw [proj, hsum, Nat.mod_self]
    · have hc' : carry k ω = false := Bool.eq_false_iff.mpr hc
      have hne : proj k ω + 1 < P k := by
        have hne' : proj k ω + 1 ≠ P k := fun h => hc ((carry_iff k ω).mpr h)
        omega
      rw [Nat.mod_eq_of_lt hne]
      dsimp only [T]
      rw [if_neg hc]
      rw [proj, show proj k ω + (ω k).val * P k + 1 = (proj k ω + 1) + (ω k).val * P k by ring]
      rw [Nat.mod_eq_of_lt]
      rw [P_succ]
      calc (proj k ω + 1) + (ω k).val * P k
          < P k + (ω k).val * P k := Nat.add_lt_add_right hne _
        _ = ((ω k).val + 1) * P k := by ring
        _ ≤ M k * P k := Nat.mul_le_mul_right _ hω
        _ = P k * M k := mul_comm _ _

private lemma proj_T_iter (k : ℕ) : ∀ (n : ℕ) (ω : Odom), proj k (T^[n] ω) = (proj k ω + n) % P k
  | 0, ω => by simp [Nat.mod_eq_of_lt (proj_lt k ω)]
  | n + 1, ω => by
    rw [Function.iterate_succ_apply', proj_T, proj_T_iter k n ω]
    conv_rhs => rw [← Nat.add_assoc]
    rw [Nat.mod_add_mod]

private lemma measurable_carry : ∀ k, Measurable (carry k)
  | 0 => measurable_const
  | k + 1 => by
    change Measurable (fun ω : Odom => carry k ω && decide ((ω k).val + 1 = M k))
    have hdec : Measurable (fun ω : Odom => decide ((ω k).val + 1 = M k)) :=
      (Measurable.of_discrete (f := fun x : Fin (M k) => decide (x.val + 1 = M k))).comp (measurable_pi_apply k)
    have h1 : Measurable (fun ω : Odom => (carry k ω, decide ((ω k).val + 1 = M k))) :=
      (measurable_carry k).prodMk hdec
    exact (Measurable.of_discrete (f := fun p : Bool × Bool => p.1 && p.2)).comp h1

private lemma measurable_T : Measurable T := by
  rw [measurable_pi_iff]
  intro k
  change Measurable (fun ω : Odom => T ω k)
  have hpair : Measurable (fun ω : Odom => (carry k ω, ω k)) :=
    (measurable_carry k).prodMk (measurable_pi_apply k)
  exact (Measurable.of_discrete (f := fun p : Bool × Fin (M k) =>
    if p.1 then if h : p.2.val + 1 < M k then ⟨p.2.val + 1, h⟩ else ⟨0, M_pos k⟩ else p.2)).comp hpair

-- Atoms: atom k r = { ω | proj k ω = r }
private def atom (k r : ℕ) : Set Odom := {ω | proj k ω = r}

private lemma measurableSet_atom (k r : ℕ) : MeasurableSet (atom k r) :=
  (proj_measurable k) (measurableSet_singleton r)

-- Each atom k r (for r < P k) is a cylinder Set.pi (Finset.range k) ...
private def digits (r : ℕ) (j : ℕ) : Fin (M j) :=
  ⟨(r / P j) % M j, Nat.mod_lt _ (M_pos j)⟩

private lemma proj_eq_iff_digits : ∀ k r, r < P k → ∀ ω,
    proj k ω = r ↔ ω ∈ Set.pi (Finset.range k : Set ℕ) (fun j => ({digits r j} : Set (Fin (M j)))) := by
  intro k
  induction k with
  | zero =>
    intro r hr ω
    have hr0 : r = 0 := by dsimp only [P] at hr; omega
    subst hr0; simp [proj]
  | succ k ih =>
    intro r hr ω
    have hdiv_lt : r / P k < M k := by
      rw [Nat.div_lt_iff_lt_mul (P_pos k), mul_comm]; exact hr
    have hmod_lt : r % P k < P k := Nat.mod_lt r (P_pos k)
    constructor
    · intro h j hj
      rw [Finset.mem_coe, Finset.mem_range] at hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · have hmod_eq : proj k ω = r % P k := by
          rw [← h, proj_mod_eq]
        have hmem := (ih (r % P k) hmod_lt ω).mp hmod_eq j (by simp [hlt])
        simp only [Set.mem_singleton_iff] at hmem ⊢
        rw [hmem]
        ext
        dsimp only [digits]
        have h1 : r % P k % P (j + 1) = r % P (j + 1) := Nat.mod_mod_of_dvd r (P_dvd_of_le hlt)
        have h2 : ∀ x : ℕ, (x / P j) % M j = (x % P (j + 1)) / P j := by
          intro x
          rw [P_succ, Nat.mod_mul_right_div_self]
        rw [h2, h2, h1]
      · simp only [Set.mem_singleton_iff]
        ext
        dsimp only [digits]
        rw [Nat.mod_eq_of_lt hdiv_lt, ← h, proj_div_eq]
    · intro h
      have hk : ω k = digits r k := by
        have := h k (by simp)
        simpa using this
      have hprev : proj k ω = r % P k := by
        refine (ih (r % P k) hmod_lt ω).mpr fun j hj => ?_
        rw [Finset.mem_coe, Finset.mem_range] at hj
        have hmem := h j (by simp [Nat.lt_succ_of_lt hj])
        simp only [Set.mem_singleton_iff] at hmem ⊢
        rw [hmem]
        ext
        dsimp only [digits]
        have h1 : r % P k % P (j + 1) = r % P (j + 1) := Nat.mod_mod_of_dvd r (P_dvd_of_le hj)
        have h2 : ∀ x : ℕ, (x / P j) % M j = (x % P (j + 1)) / P j := by
          intro x
          rw [P_succ, Nat.mod_mul_right_div_self]
        rw [h2, h2, h1]
      rw [proj, hprev, hk]
      dsimp only [digits]
      rw [Nat.mod_eq_of_lt hdiv_lt, mul_comm, Nat.mod_add_div]

private lemma P_eq_prod_M : ∀ k, P k = ∏ j ∈ Finset.range k, M j
  | 0 => rfl
  | k + 1 => by rw [Finset.prod_range_succ, ← P_eq_prod_M k, P_succ]

private lemma μ_atom {k r : ℕ} (hr : r < P k) : μ (atom k r) = (P k : ℝ≥0∞)⁻¹ := by
  have heq : atom k r = Set.pi (Finset.range k : Set ℕ) (fun j => ({digits r j} : Set (Fin (M j)))) := by
    ext ω; exact proj_eq_iff_digits k r hr ω
  rw [heq, μ, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  have h1 : ∀ j ∈ Finset.range k, factorMeas j {digits r j} = (M j : ℝ≥0∞)⁻¹ := by
    intro j _
    rw [factorMeas, Measure.smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]
  rw [Finset.prod_congr rfl h1, ← ENNReal.prod_inv_distrib (fun _ _ _ _ _ => Or.inr (ENNReal.natCast_ne_top _)),
    P_eq_prod_M, Nat.cast_prod]

private lemma atom_preimage_T {k r : ℕ} (hr : r < P k) :
    T ⁻¹' atom k r = atom k ((r + P k - 1) % P k) := by
  ext ω
  simp only [Set.mem_preimage, atom, Set.mem_ofPred_eq, proj_T]
  have hlt := proj_lt k ω
  have hpk := P_pos k
  constructor
  · intro h
    rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr0
    · have : proj k ω + 1 = P k := by
        have h1 : proj k ω + 1 ≤ P k := hlt
        rcases eq_or_lt_of_le h1 with h2 | h2
        · exact h2
        · rw [Nat.mod_eq_of_lt h2] at h; omega
      rw [zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    · have : proj k ω + 1 = r := by
        have h1 : proj k ω + 1 ≤ P k := hlt
        rcases eq_or_lt_of_le h1 with h2 | h2
        · rw [h2, Nat.mod_self] at h; omega
        · rwa [Nat.mod_eq_of_lt h2] at h
      have hmod : (r + P k - 1) % P k = r - 1 := by
        rw [show r + P k - 1 = (r - 1) + P k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]; omega
  · intro h
    rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr0
    · rw [zero_add, Nat.mod_eq_of_lt (by omega)] at h
      rw [h, show P k - 1 + 1 = P k by omega, Nat.mod_self]
    · have hmod : (r + P k - 1) % P k = r - 1 := by
        rw [show r + P k - 1 = (r - 1) + P k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at h
      rw [h, show r - 1 + 1 = r by omega, Nat.mod_eq_of_lt hr]

private lemma pi_eq_biUnion_atoms (s : Finset ℕ) (t : ∀ i, Set (Fin (M i))) :
    ∃ (k : ℕ) (S : Finset ℕ), (∀ r ∈ S, r < P k) ∧
      Set.pi (s : Set ℕ) t = ⋃ r ∈ S, atom k r := by
  let k : ℕ := s.sup id + 1
  have hk_gt : ∀ i ∈ s, i < k := fun i hi => Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  classical
  let S : Finset ℕ := (Finset.range (P k)).filter fun r => ∀ i ∈ s, digits r i ∈ t i
  refine ⟨k, S, fun r hr => Finset.mem_range.mp (Finset.mem_filter.mp hr).1, ?_⟩
  ext ω
  simp only [Set.mem_pi, Finset.mem_coe, Set.mem_iUnion, atom, Set.mem_ofPred_eq, S, Finset.mem_filter,
    Finset.mem_range]
  have hdig : ∀ i < k, digits (proj k ω) i = ω i := by
    intro i hi
    have h := (proj_eq_iff_digits k (proj k ω) (proj_lt k ω) ω).mp rfl i (by simp [hi])
    simpa using h.symm
  constructor
  · intro h
    refine ⟨proj k ω, ⟨proj_lt k ω, fun i hi => ?_⟩, rfl⟩
    rw [hdig i (hk_gt i hi)]
    exact h i hi
  · rintro ⟨r, ⟨_, hr⟩, rfl⟩ i hi
    rw [← hdig i (hk_gt i hi)]
    exact hr i hi

private lemma measurePreserving_T : MeasurePreserving T μ μ := by
  refine ⟨measurable_T, ?_⟩
  refine Measure.eq_infinitePi (μ := factorMeas) (ν := μ.map T) fun s t ht => ?_
  rw [Measure.map_apply measurable_T (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  obtain ⟨k, S, hS_lt, hpi⟩ := pi_eq_biUnion_atoms s t
  have hdisj : Set.PairwiseDisjoint (S : Set ℕ) (fun r => atom k r) := by
    intro r₁ _ r₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2; exact hne (h1.symm.trans h2)
  have hdisj_pre : Set.PairwiseDisjoint (S : Set ℕ) (fun r => T ⁻¹' atom k r) := by
    intro r₁ hr₁ r₂ hr₂ hne
    exact (hdisj hr₁ hr₂ hne).preimage T
  rw [hpi, Set.preimage_iUnion₂, measure_biUnion_finset hdisj_pre (fun r _ => measurable_T (measurableSet_atom k r))]
  have hsum_eq : ∑ r ∈ S, μ (T ⁻¹' atom k r) = ∑ r ∈ S, μ (atom k r) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [atom_preimage_T (hS_lt r hr), μ_atom (Nat.mod_lt _ (P_pos k)), μ_atom (hS_lt r hr)]
  rw [hsum_eq, ← measure_biUnion_finset hdisj (fun r _ => measurableSet_atom k r), ← hpi]
  exact Measure.infinitePi_pi factorMeas (fun i _ => ht i)

private lemma atom_preimage_T_iter (k : ℕ) : ∀ (n r : ℕ), r < P k →
    T^[n] ⁻¹' atom k r = atom k ((r + n * P k - n % P k) % P k) := by
  intro n
  induction n with
  | zero =>
    intro r hr
    simp [Nat.mod_eq_of_lt hr]
  | succ n ih =>
    intro r hr
    ext ω
    simp only [Set.mem_preimage, atom, Set.mem_ofPred_eq, proj_T_iter]
    have hlt := proj_lt k ω
    have hpk := P_pos k
    have hmod_le : (n + 1) % P k ≤ (n + 1) * P k :=
      (Nat.mod_lt _ hpk).le.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos n))
    constructor
    · intro h
      have h1 : (proj k ω + (n + 1) % P k) % P k = r := by
        rw [Nat.add_mod_mod]; exact h
      have h2 : proj k ω = (r + P k - (n + 1) % P k) % P k := by
        have hm := Nat.mod_lt (n + 1) hpk
        by_cases hle : (n + 1) % P k ≤ r
        · have h3 : proj k ω + (n + 1) % P k = r := by
            by_cases hlt2 : proj k ω + (n + 1) % P k < P k
            · rwa [Nat.mod_eq_of_lt hlt2] at h1
            · exfalso
              have h4 : (proj k ω + (n + 1) % P k) % P k = proj k ω + (n + 1) % P k - P k := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              omega
          have h4 : (r + P k - (n + 1) % P k) % P k = r - (n + 1) % P k := by
            rw [show r + P k - (n + 1) % P k = (r - (n + 1) % P k) + P k by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · have h3 : proj k ω + (n + 1) % P k = r + P k := by
            by_cases hlt2 : proj k ω + (n + 1) % P k < P k
            · rw [Nat.mod_eq_of_lt hlt2] at h1; omega
            · have h4 : (proj k ω + (n + 1) % P k) % P k = proj k ω + (n + 1) % P k - P k := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              omega
          rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [h2]
      have h3 : r + (n + 1) * P k - (n + 1) % P k = (r + P k - (n + 1) % P k) + n * P k := by
        have hm := Nat.mod_lt (n + 1) hpk
        have : (n + 1) * P k = P k + n * P k := by ring
        omega
      rw [h3, Nat.add_mul_mod_self_right]
    · intro h
      have hm := Nat.mod_lt (n + 1) hpk
      have h3 : r + (n + 1) * P k - (n + 1) % P k = (r + P k - (n + 1) % P k) + n * P k := by
        have : (n + 1) * P k = P k + n * P k := by ring
        omega
      rw [h3, Nat.add_mul_mod_self_right] at h
      rw [h, ← Nat.add_mod_mod, Nat.mod_add_mod,
        show r + P k - (n + 1) % P k + (n + 1) % P k = r + P k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hr]

private lemma ergodic_T : Ergodic T μ := by
  refine ⟨measurePreserving_T, ⟨fun A hA hinv => ?_⟩⟩
  change Filter.EventuallyConst (fun ω : Odom => ω ∈ A) (ae μ)
  rw [Filter.eventuallyConst_iff_exists_eventuallyEq]
  by_cases h0 : μ A = 0
  · refine ⟨False, ?_⟩
    filter_upwards [compl_mem_ae_iff.mpr h0] with ω hω
    exact propext ⟨fun h => False.elim (hω h), False.elim⟩
  · refine ⟨True, ?_⟩
    -- Show μ.restrict A = μ A • μ by eq_infinitePi on (μ A)⁻¹ • μ.restrict A
    have hfin : μ A ≠ ∞ := measure_ne_top μ A
    have hprob : ((μ A)⁻¹ • μ.restrict A) = μ := by
      refine Measure.eq_infinitePi (μ := factorMeas) (ν := (μ A)⁻¹ • μ.restrict A) fun s t ht => ?_
      obtain ⟨k, S, hS_lt, hpi⟩ := pi_eq_biUnion_atoms s t
      -- For every r < P k, μ (A ∩ atom k r) = μ (A ∩ atom k 0)
      have hatom_eq : ∀ r < P k, μ (A ∩ atom k r) = μ (A ∩ atom k 0) := by
        intro r hr
        have hiter : MeasurePreserving (T^[r]) μ μ := measurePreserving_T.iterate r
        have hAinv : ∀ m : ℕ, T^[m] ⁻¹' A = A := by
          intro m
          induction m with
          | zero => rfl
          | succ m ihm => rw [Function.iterate_succ', Set.preimage_comp, hinv, ihm]
        have hpre : T^[r] ⁻¹' (A ∩ atom k r) = A ∩ atom k 0 := by
          rw [Set.preimage_inter, hAinv r, atom_preimage_T_iter k r r hr]
          have hmod : (r + r * P k - r % P k) % P k = 0 := by
            rw [Nat.mod_eq_of_lt hr, Nat.add_sub_cancel_left, Nat.mul_mod_left]
          rw [hmod]
        rw [← hpre, hiter.measure_preimage (hA.inter (measurableSet_atom k r)).nullMeasurableSet]
      have hdisj_all : Set.PairwiseDisjoint (Finset.range (P k) : Set ℕ) (fun r => A ∩ atom k r) := by
        intro r₁ _ r₂ _ hne
        rw [Function.onFun, Set.disjoint_left]
        intro ω h1 h2; exact hne (h1.2.symm.trans h2.2)
      have hA_decomp : A = ⋃ r ∈ Finset.range (P k), (A ∩ atom k r) := by
        ext ω
        simp only [Set.mem_iUnion, Set.mem_inter_iff, atom, Set.mem_ofPred_eq, Finset.mem_range]
        exact ⟨fun h => ⟨proj k ω, proj_lt k ω, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
      have hA_sum : μ A = (P k : ℝ≥0∞) * μ (A ∩ atom k 0) := by
        conv_lhs => rw [hA_decomp]
        rw [measure_biUnion_finset hdisj_all (fun r _ => hA.inter (measurableSet_atom k r))]
        rw [Finset.sum_congr rfl fun r hr => hatom_eq r (Finset.mem_range.mp hr),
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hatom_val : ∀ r < P k, μ (A ∩ atom k r) = μ A * (P k : ℝ≥0∞)⁻¹ := by
        intro r hr
        rw [hatom_eq r hr, hA_sum, mul_comm (P k : ℝ≥0∞), mul_assoc,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (P_pos k).ne') (ENNReal.natCast_ne_top _), mul_one]
      have hdisj_S : Set.PairwiseDisjoint (S : Set ℕ) (fun r => atom k r) := by
        intro r₁ _ r₂ _ hne
        rw [Function.onFun, Set.disjoint_left]
        intro ω h1 h2; exact hne (h1.symm.trans h2)
      have hdisj_SA : Set.PairwiseDisjoint (S : Set ℕ) (fun r => A ∩ atom k r) := by
        intro r₁ hr₁ r₂ hr₂ hne
        exact (hdisj_S hr₁ hr₂ hne).mono Set.inter_subset_right Set.inter_subset_right
      rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (MeasurableSet.pi s.countable_toSet fun i _ => ht i),
        Set.inter_comm, hpi, Set.inter_iUnion₂,
        measure_biUnion_finset hdisj_SA (fun r _ => hA.inter (measurableSet_atom k r))]
      rw [Finset.sum_congr rfl fun r hr => hatom_val r (hS_lt r hr), ← Finset.mul_sum,
        ← mul_assoc, ENNReal.inv_mul_cancel h0 hfin, one_mul]
      have hsum_atoms : ∑ r ∈ S, (P k : ℝ≥0∞)⁻¹ = μ (Set.pi (s : Set ℕ) t) := by
        rw [hpi, measure_biUnion_finset hdisj_S (fun r _ => measurableSet_atom k r)]
        exact Finset.sum_congr rfl fun r hr => (μ_atom (hS_lt r hr)).symm
      rw [hsum_atoms]
      exact Measure.infinitePi_pi factorMeas (fun i _ => ht i)
    have hAc : μ (Aᶜ) = 0 := by
      have h1 := congrArg (fun ν : Measure Odom => ν Aᶜ) hprob
      rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hA.compl, Set.compl_inter_self,
        measure_empty, mul_zero] at h1
      exact h1.symm
    filter_upwards [compl_mem_ae_iff.mpr hAc] with ω hω
    have hωA : ω ∈ A := by simpa using hω
    exact propext ⟨fun _ => trivial, fun _ => hωA⟩

-- Recursive construction of disjoint residue sets R k ⊆ range (P (k + 1)) and Used k ⊆ range (P k)
private def buildSets : (k : ℕ) → Finset ℕ × Finset ℕ
  | 0 => (∅, ∅)
  | k + 1 =>
    let used := (buildSets k).1
    let lifted := (Finset.range (P (k + 1))).filter (fun r => r % P k ∈ used)
    let free := Finset.range (P (k + 1)) \ lifted
    let Rk := ((free.sort (· ≤ ·)).take (L k)).toFinset
    (lifted ∪ Rk, Rk)

private def Used (k : ℕ) : Finset ℕ := (buildSets k).1
private def R (k : ℕ) : Finset ℕ := (buildSets (k + 1)).2

private lemma R_subset_range (k : ℕ) : R k ⊆ Finset.range (P (k + 1)) := by
  intro r hr
  dsimp only [R, buildSets] at hr
  rw [List.mem_toFinset] at hr
  have h1 := List.mem_of_mem_take hr
  rw [Finset.mem_sort] at h1
  exact (Finset.mem_sdiff.mp h1).1

private lemma R_disjoint_lifted (k : ℕ) :
    Disjoint (R k) ((Finset.range (P (k + 1))).filter (fun r => r % P k ∈ Used k)) := by
  rw [Finset.disjoint_left]
  intro r hr hlift
  dsimp only [R, buildSets] at hr
  rw [List.mem_toFinset] at hr
  have h1 := List.mem_of_mem_take hr
  rw [Finset.mem_sort] at h1
  exact (Finset.mem_sdiff.mp h1).2 hlift

private lemma Used_succ (k : ℕ) :
    Used (k + 1) = ((Finset.range (P (k + 1))).filter (fun r => r % P k ∈ Used k)) ∪ R k := rfl

private lemma Used_subset_range : ∀ k, Used k ⊆ Finset.range (P k)
  | 0 => Finset.empty_subset _
  | k + 1 => by
    rw [Used_succ]
    exact Finset.union_subset (Finset.filter_subset _ _) (R_subset_range k)

-- Cardinality of lifted set = (Used k).card * M k
private lemma card_lifted (k : ℕ) :
    ((Finset.range (P (k + 1))).filter (fun r => r % P k ∈ Used k)).card = (Used k).card * M k := by
  let f : ℕ × ℕ → ℕ := fun p => p.1 + p.2 * P k
  have hbij : (Finset.range (P (k + 1))).filter (fun r => r % P k ∈ Used k) =
      (Used k ×ˢ Finset.range (M k)).image f := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_product, f]
    constructor
    · rintro ⟨hr, hmod⟩
      refine ⟨(r % P k, r / P k), ⟨hmod, ?_⟩, ?_⟩
      · rw [Nat.div_lt_iff_lt_mul (P_pos k), mul_comm]; exact hr
      · rw [mul_comm, Nat.mod_add_div]
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      have ha_lt : a < P k := Finset.mem_range.mp (Used_subset_range k ha)
      refine ⟨?_, ?_⟩
      · rw [P_succ]
        calc a + b * P k < P k + b * P k := Nat.add_lt_add_right ha_lt _
          _ = (b + 1) * P k := by ring
          _ ≤ M k * P k := Nat.mul_le_mul_right _ hb
          _ = P k * M k := mul_comm _ _
      · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha_lt]; exact ha
  rw [hbij, Finset.card_image_of_injOn, Finset.card_product, Finset.card_range]
  intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
  simp only [Finset.mem_coe, Finset.mem_product] at h₁ h₂
  have ha₁ : a₁ < P k := Finset.mem_range.mp (Used_subset_range k h₁.1)
  have ha₂ : a₂ < P k := Finset.mem_range.mp (Used_subset_range k h₂.1)
  have hm : a₁ = a₂ := by
    have := congrArg (· % P k) heq
    dsimp only [f] at this
    rwa [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt ha₁, Nat.mod_eq_of_lt ha₂] at this
  have hd : b₁ = b₂ := by
    have := congrArg (· / P k) heq
    dsimp only [f] at this
    rwa [Nat.add_mul_div_right _ _ (P_pos k), Nat.add_mul_div_right _ _ (P_pos k),
      Nat.div_eq_of_lt ha₁, Nat.div_eq_of_lt ha₂, zero_add, zero_add] at this
  exact Prod.ext hm hd

private lemma card_Used_and_R : ∀ k,
    2 * (k + 2) * (Used k).card = k * P k := by
  intro k
  induction k with
  | zero => simp [Used, buildSets]
  | succ k ih =>
    set lifted := (Finset.range (P (k + 1))).filter (fun r => r % P k ∈ Used k)
    set free := Finset.range (P (k + 1)) \ lifted
    have hcard_lift : lifted.card = (Used k).card * M k := card_lifted k
    have hlift_sub : lifted ⊆ Finset.range (P (k + 1)) := Finset.filter_subset _ _
    have hcard_free : free.card = P (k + 1) - lifted.card := by
      rw [Finset.card_sdiff_of_subset hlift_sub, Finset.card_range]
    have hL_le : L k ≤ free.card := by
      rw [hcard_free, hcard_lift]
      have h1 : 2 * (k + 2) * ((Used k).card * M k) = k * P (k + 1) := by
        rw [P_succ]; calc 2 * (k + 2) * ((Used k).card * M k) = (2 * (k + 2) * (Used k).card) * M k := by ring
          _ = (k * P k) * M k := by rw [ih]
          _ = k * (P k * M k) := by ring
      have h2 : (Used k).card * M k * 2 ≤ P (k + 1) := by nlinarith
      have h3 : L k * 2 ≤ P (k + 1) := by
        have hLm := L_mul k
        have : 2 ≤ (k + 2) * (k + 3) := by nlinarith
        nlinarith
      omega
    have hcard_R : (R k).card = L k := by
      change ((free.sort (· ≤ ·)).take (L k)).toFinset.card = L k
      have hnd : ((free.sort (· ≤ ·)).take (L k)).Nodup := (free.sort_nodup _).take
      rw [List.toFinset_card_of_nodup hnd, List.length_take, Finset.length_sort]
      exact min_eq_left hL_le
    rw [Used_succ, Finset.card_union_of_disjoint (R_disjoint_lifted k).symm, hcard_lift, hcard_R]
    have hLm := L_mul k
    have h1 : 2 * (k + 2) * ((Used k).card * M k) = k * P (k + 1) := by
      rw [P_succ]; calc 2 * (k + 2) * ((Used k).card * M k) = (2 * (k + 2) * (Used k).card) * M k := by ring
        _ = (k * P k) * M k := by rw [ih]
        _ = k * (P k * M k) := by ring
    -- Multiply by (k + 2) to clear denominators in ℕ!
    have hmul : (k + 2) * (2 * (k + 3) * ((Used k).card * M k + L k)) =
        (k + 2) * ((k + 1) * P (k + 1)) := by
      calc (k + 2) * (2 * (k + 3) * ((Used k).card * M k + L k))
          = (k + 3) * (2 * (k + 2) * ((Used k).card * M k)) + 2 * (L k * ((k + 2) * (k + 3))) := by ring
        _ = (k + 3) * (k * P (k + 1)) + 2 * P (k + 1) := by rw [h1, hLm]
        _ = (k + 2) * ((k + 1) * P (k + 1)) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < k + 2) hmul

private lemma card_R (k : ℕ) : (R k).card = L k := by
  set lifted := (Finset.range (P (k + 1))).filter (fun r => r % P k ∈ Used k)
  set free := Finset.range (P (k + 1)) \ lifted
  have hcard_lift : lifted.card = (Used k).card * M k := card_lifted k
  have hcard_free : free.card = P (k + 1) - lifted.card := by
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_range]
  have hU := card_Used_and_R k
  have hL_le : L k ≤ free.card := by
    rw [hcard_free, hcard_lift]
    have h1 : 2 * (k + 2) * ((Used k).card * M k) = k * P (k + 1) := by
      rw [P_succ]; calc 2 * (k + 2) * ((Used k).card * M k) = (2 * (k + 2) * (Used k).card) * M k := by ring
        _ = (k * P k) * M k := by rw [hU]
        _ = k * (P k * M k) := by ring
    have h2 : (Used k).card * M k * 2 ≤ P (k + 1) := by nlinarith
    have h3 : L k * 2 ≤ P (k + 1) := by
      have hLm := L_mul k
      have : 2 ≤ (k + 2) * (k + 3) := by nlinarith
      nlinarith
    omega
  change ((free.sort (· ≤ ·)).take (L k)).toFinset.card = L k
  have hnd : ((free.sort (· ≤ ·)).take (L k)).Nodup := (free.sort_nodup _).take
  rw [List.toFinset_card_of_nodup hnd, List.length_take, Finset.length_sort]
  exact min_eq_left hL_le

-- Every element of R k is strictly less than 2 * L k + P k
private lemma R_lt_bound (k : ℕ) {r : ℕ} (hr : r ∈ R k) : r < 2 * L k + P k := by
  set lifted := (Finset.range (P (k + 1))).filter (fun r => r % P k ∈ Used k)
  set free := Finset.range (P (k + 1)) \ lifted
  set B : ℕ := 2 * L k / P k + 1
  have hB_le : B * P k ≤ 2 * L k + P k := by
    dsimp only [B]
    rw [add_mul, one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self (2 * L k) (P k)) (P k)
  have hBP_le_P1 : B * P k ≤ P (k + 1) := by
    have hL : 2 * L k + P k ≤ P (k + 1) := by
      have hLm := L_mul k
      have hM := M_ge_two k
      rw [P_succ] at hLm ⊢
      have h1 : (k + 2) * (k + 3) ≥ 6 := by nlinarith
      nlinarith [P_pos k]
    exact le_trans hB_le hL
  -- Count free elements in range (B * P k): there are B * (P k - (Used k).card) of them!
  have hfree_in_B : L k ≤ (free.filter (· < B * P k)).card := by
    have hsub : free.filter (· < B * P k) =
        Finset.range (B * P k) \ ((Finset.range (B * P k)).filter (fun x => x % P k ∈ Used k)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range, free, lifted]
      constructor
      · rintro ⟨⟨_, hnot⟩, hxB⟩
        exact ⟨hxB, fun ⟨_, hu⟩ => hnot ⟨lt_of_lt_of_le hxB hBP_le_P1, hu⟩⟩
      · rintro ⟨hxB, hnot⟩
        exact ⟨⟨lt_of_lt_of_le hxB hBP_le_P1, fun ⟨_, hu⟩ => hnot ⟨hxB, hu⟩⟩, hxB⟩
    rw [hsub, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_range]
    -- Card of filtered set in range (B * P k) is (Used k).card * B
    have hcard_f : ((Finset.range (B * P k)).filter (fun x => x % P k ∈ Used k)).card = (Used k).card * B := by
      let g : ℕ × ℕ → ℕ := fun p => p.1 + p.2 * P k
      have hbij : (Finset.range (B * P k)).filter (fun x => x % P k ∈ Used k) =
          (Used k ×ˢ Finset.range B).image g := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_product, g]
        constructor
        · rintro ⟨hx, hmod⟩
          refine ⟨(x % P k, x / P k), ⟨hmod, ?_⟩, ?_⟩
          · rw [Nat.div_lt_iff_lt_mul (P_pos k)]; exact hx
          · rw [mul_comm, Nat.mod_add_div]
        · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
          have ha_lt : a < P k := Finset.mem_range.mp (Used_subset_range k ha)
          refine ⟨?_, ?_⟩
          · calc a + b * P k < P k + b * P k := Nat.add_lt_add_right ha_lt _
              _ = (b + 1) * P k := by ring
              _ ≤ B * P k := Nat.mul_le_mul_right _ hb
          · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha_lt]; exact ha
      rw [hbij, Finset.card_image_of_injOn, Finset.card_product, Finset.card_range]
      intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
      simp only [Finset.mem_coe, Finset.mem_product] at h₁ h₂
      have ha₁ : a₁ < P k := Finset.mem_range.mp (Used_subset_range k h₁.1)
      have ha₂ : a₂ < P k := Finset.mem_range.mp (Used_subset_range k h₂.1)
      have hm : a₁ = a₂ := by
        have := congrArg (· % P k) heq; dsimp only [g] at this
        rwa [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt ha₁, Nat.mod_eq_of_lt ha₂] at this
      have hd : b₁ = b₂ := by
        have := congrArg (· / P k) heq; dsimp only [g] at this
        rwa [Nat.add_mul_div_right _ _ (P_pos k), Nat.add_mul_div_right _ _ (P_pos k),
          Nat.div_eq_of_lt ha₁, Nat.div_eq_of_lt ha₂, zero_add, zero_add] at this
      exact Prod.ext hm hd
    rw [hcard_f]
    have hU := card_Used_and_R k
    have h2U : 2 * (Used k).card ≤ P k := by nlinarith
    have h2B : 2 * L k < B * P k := by
      dsimp only [B]
      have := Nat.lt_div_mul_add (a := 2 * L k) (P_pos k)
      linarith
    have hmul2 : 2 * ((Used k).card * B) ≤ B * P k := by
      calc 2 * ((Used k).card * B) = (2 * (Used k).card) * B := by ring
        _ ≤ P k * B := Nat.mul_le_mul_right B h2U
        _ = B * P k := mul_comm _ _
    omega
  -- Since R k consists of the L k smallest elements of free, and free has ≥ L k elements < B * P k,
  -- every element of R k is < B * P k ≤ 2 * L k + P k!
  by_contra hge
  push Not at hge
  have hr_ge_B : B * P k ≤ r := le_trans hB_le hge
  change r ∈ ((free.sort (· ≤ ·)).take (L k)).toFinset at hr
  rw [List.mem_toFinset] at hr
  -- If r is in take (L k) of sorted free, then every element of free < B * P k is < r,
  -- hence appears strictly before r in free.sort (· ≤ ·), so there are ≥ L k elements before r, contradiction!
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hr
  have hidx_take : idx < L k := by
    rw [List.length_take] at hidx_lt
    exact lt_of_lt_of_le hidx_lt (min_le_left _ _)
  have hsub_take : free.filter (· < B * P k) ⊆ ((free.sort (· ≤ ·)).take idx).toFinset := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have hxm : x ∈ free.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hx.1
    obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hxm
    have hj_lt_idx : j < idx := by
      by_contra hj_ge
      push Not at hj_ge
      have hsorted := free.pairwise_sort (· ≤ ·)
      rw [List.pairwise_iff_getElem] at hsorted
      have hidx_len : idx < (free.sort (· ≤ ·)).length := by
        have := hidx_lt
        rw [List.length_take] at this
        exact lt_of_lt_of_le this (min_le_right _ _)
      rcases eq_or_lt_of_le hj_ge with rfl | hlt_j
      · have : x = r := by
          rw [← hj_eq, ← hidx_eq, List.getElem_take]
        omega
      · have hle_rx : (free.sort (· ≤ ·))[idx] ≤ (free.sort (· ≤ ·))[j] :=
          hsorted idx j hidx_len hj_lt hlt_j
        rw [hj_eq] at hle_rx
        have hr_eq : (free.sort (· ≤ ·))[idx] = r := by
          rw [← hidx_eq, List.getElem_take]
        omega
    rw [List.mem_toFinset]
    exact List.mem_iff_getElem.mpr ⟨j, by rw [List.length_take]; exact lt_min hj_lt_idx hj_lt,
      by rw [List.getElem_take]; exact hj_eq⟩
  have hcard_le := Finset.card_le_card hsub_take
  have hcard_idx : (((free.sort (· ≤ ·)).take idx).toFinset).card ≤ idx := by
    calc (((free.sort (· ≤ ·)).take idx).toFinset).card
        ≤ ((free.sort (· ≤ ·)).take idx).length := List.toFinset_card_le _
      _ ≤ idx := by rw [List.length_take]; exact min_le_left _ _
  omega

-- Define B k and f
private def B (k : ℕ) : Set Odom := {ω | proj (k + 1) ω ∈ R k}

private instance instDecidableMemB (k : ℕ) (ω : Odom) : Decidable (ω ∈ B k) :=
  inferInstanceAs (Decidable (proj (k + 1) ω ∈ R k))

private lemma measurableSet_B (k : ℕ) : MeasurableSet (B k) :=
  (proj_measurable (k + 1)) (R k).measurableSet

private lemma B_subset_Used {j : ℕ} : ∀ {k : ℕ}, j < k → ∀ {ω : Odom}, ω ∈ B j → proj k ω ∈ Used k := by
  intro k hjk
  have hle : j + 1 ≤ k := hjk
  clear hjk
  induction hle with
  | refl =>
    intro ω hω
    rw [Used_succ]
    exact Finset.mem_union_right _ hω
  | @step m _ ihm =>
    intro ω hω
    rw [Used_succ]
    refine Finset.mem_union_left _ ?_
    rw [Finset.mem_filter, Finset.mem_range, proj_mod_eq]
    exact ⟨proj_lt (m + 1) ω, ihm hω⟩

private lemma B_pairwiseDisjoint : Set.PairwiseDisjoint (Set.univ : Set ℕ) B := by
  intro j _ k _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro ω hj hk
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hused : proj k ω ∈ Used k := B_subset_Used hlt hj
    have hlift : proj (k + 1) ω ∈ (Finset.range (P (k + 1))).filter (fun r => r % P k ∈ Used k) := by
      rw [Finset.mem_filter, Finset.mem_range, proj_mod_eq]
      exact ⟨proj_lt (k + 1) ω, hused⟩
    exact Finset.disjoint_left.mp (R_disjoint_lifted k) hk hlift
  · have hused : proj j ω ∈ Used j := B_subset_Used hgt hk
    have hlift : proj (j + 1) ω ∈ (Finset.range (P (j + 1))).filter (fun r => r % P j ∈ Used j) := by
      rw [Finset.mem_filter, Finset.mem_range, proj_mod_eq]
      exact ⟨proj_lt (j + 1) ω, hused⟩
    exact Finset.disjoint_left.mp (R_disjoint_lifted j) hj hlift

private lemma μ_B (k : ℕ) : μ (B k) = ENNReal.ofReal (1 / (((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ))) := by
  have hdecomp : B k = ⋃ r ∈ R k, atom (k + 1) r := by
    ext ω; simp [B, atom]
  have hdisj : Set.PairwiseDisjoint (R k : Set ℕ) (fun r => atom (k + 1) r) := by
    intro r₁ _ r₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2; exact hne (h1.symm.trans h2)
  rw [hdecomp, measure_biUnion_finset hdisj (fun r _ => measurableSet_atom (k + 1) r)]
  have hsum : ∑ r ∈ R k, μ (atom (k + 1) r) = (L k : ℝ≥0∞) * (P (k + 1) : ℝ≥0∞)⁻¹ := by
    rw [Finset.sum_congr rfl fun r hr => μ_atom (Finset.mem_range.mp (R_subset_range k hr)),
      Finset.sum_const, card_R, nsmul_eq_mul]
  rw [hsum]
  have hP_pos : (0 : ℝ) < (P (k + 1) : ℝ) := Nat.cast_pos.mpr (P_pos (k + 1))
  have hrat : (L k : ℝ) / (P (k + 1) : ℝ) = 1 / (((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ)) := by
    have hLm : (L k : ℝ) * (((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ)) = (P (k + 1) : ℝ) := by
      exact_mod_cast L_mul k
    rw [div_eq_div_iff hP_pos.ne' (by positivity)]
    linarith
  rw [← hrat, ENNReal.ofReal_div_of_pos hP_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
    div_eq_mul_inv]

private lemma tsum_p : ∑' k : ℕ, (1 / (((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ))) = 1 / 2 := by
  have hpart : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 / (((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ))) =
      1 / 2 - 1 / ((n + 2 : ℕ) : ℝ) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have h1 : (n : ℝ) + 2 ≠ 0 := by positivity
      have h2 : (n : ℝ) + 3 ≠ 0 := by positivity
      field_simp [h1, h2]
      ring
  have hlim : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, (1 / (((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ))))
      atTop (𝓝 (1 / 2)) := by
    simp_rw [hpart]
    have h0 : Tendsto (fun n : ℕ => 1 / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
      exact tendsto_const_nhds.div_atTop h1
    simpa using tendsto_const_nhds.sub h0
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun _ => by positivity) _).mpr hlim |>.tsum_eq

private lemma μ_iUnion_B : μ (⋃ k, B k) = ENNReal.ofReal (1 / 2) := by
  rw [measure_iUnion (fun i j hij => B_pairwiseDisjoint (Set.mem_univ i) (Set.mem_univ j) hij) measurableSet_B]
  simp_rw [μ_B]
  have hsum : Summable (fun k : ℕ => 1 / (((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ))) :=
    summable_of_sum_range_le (fun _ => by positivity) (c := 1 / 2) (fun n => by
      have hpart : ∀ m : ℕ, ∑ k ∈ Finset.range m, (1 / (((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ))) =
          1 / 2 - 1 / ((m + 2 : ℕ) : ℝ) := by
        intro m; induction m with
        | zero => norm_num
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]; push_cast
          field_simp [show (m : ℝ) + 2 ≠ 0 by positivity, show (m : ℝ) + 3 ≠ 0 by positivity]; ring
      rw [hpart n]; linarith [show (0 : ℝ) ≤ 1 / ((n + 2 : ℕ) : ℝ) by positivity])
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum, tsum_p]

private noncomputable def f (ω : Odom) : ℝ :=
  1 + Set.indicator (⋃ k, B k) (fun _ => (-2 : ℝ)) ω

private lemma measurable_f : Measurable f :=
  measurable_const.add (measurable_const.indicator (MeasurableSet.iUnion measurableSet_B))

private lemma f_values (ω : Odom) : f ω = 1 ∨ f ω = -1 := by
  dsimp only [f]
  by_cases h : ω ∈ ⋃ k, B k
  · right; rw [Set.indicator_of_mem h]; norm_num
  · left; rw [Set.indicator_of_notMem h]; norm_num

private lemma integral_f : ∫ ω, f ω ∂μ = 0 := by
  dsimp only [f]
  have hint : Integrable (Set.indicator (⋃ k, B k) (fun _ => (-2 : ℝ))) μ :=
    (integrable_const (-2 : ℝ)).indicator (MeasurableSet.iUnion measurableSet_B)
  rw [integral_add (integrable_const (1 : ℝ)) hint, integral_const, probReal_univ, one_smul,
    integral_indicator_const (-2 : ℝ) (MeasurableSet.iUnion measurableSet_B), smul_eq_mul,
    Measure.real_def, μ_iUnion_B, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

-- Counting visits to B j in a window of length n
private lemma count_B_le_period (j n : ℕ) (ω : Odom) :
    ((Finset.Icc 1 n).filter (fun i => T^[i] ω ∈ B j)).card ≤ (n / P (j + 1) + 1) * L j := by
  -- Split [1, n] into at most (n / P(j+1) + 1) blocks of length P(j+1)
  have hsub : (Finset.Icc 1 n).filter (fun i => T^[i] ω ∈ B j) ⊆
      (Finset.range (n / P (j + 1) + 1)).biUnion fun q =>
        (Finset.range (P (j + 1))).filter (fun t => (proj (j + 1) ω + (q * P (j + 1) + t + 1)) % P (j + 1) ∈ R j)
          |>.image (fun t => q * P (j + 1) + t + 1) := by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_Icc] at hi
    rw [Finset.mem_biUnion]
    refine ⟨(i - 1) / P (j + 1), ?_, ?_⟩
    · rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
    · rw [Finset.mem_image]
      refine ⟨(i - 1) % P (j + 1), ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_range]
        have hdecomp : (i - 1) / P (j + 1) * P (j + 1) + (i - 1) % P (j + 1) + 1 = i := by
          have := Nat.div_add_mod (i - 1) (P (j + 1))
          rw [mul_comm] at this
          omega
        refine ⟨Nat.mod_lt _ (P_pos (j + 1)), ?_⟩
        rw [hdecomp]
        have hB : proj (j + 1) (T^[i] ω) ∈ R j := hi.2
        rwa [proj_T_iter] at hB
      · have := Nat.div_add_mod (i - 1) (P (j + 1))
        rw [mul_comm] at this
        omega
  calc ((Finset.Icc 1 n).filter (fun i => T^[i] ω ∈ B j)).card
      ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ q ∈ Finset.range (n / P (j + 1) + 1),
          (((Finset.range (P (j + 1))).filter (fun t => (proj (j + 1) ω + (q * P (j + 1) + t + 1)) % P (j + 1) ∈ R j)).image
            (fun t => q * P (j + 1) + t + 1)).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ Finset.range (n / P (j + 1) + 1), L j := by
        refine Finset.sum_le_sum fun q _ => ?_
        refine Finset.card_image_le.trans ?_
        -- The map t ↦ (proj (j+1) ω + (q * P(j+1) + t + 1)) % P(j+1) is injective on range (P(j+1))
        let g : ℕ → ℕ := fun t => (proj (j + 1) ω + (q * P (j + 1) + t + 1)) % P (j + 1)
        have hinj : Set.InjOn g (Finset.range (P (j + 1)) : Set ℕ) := by
          intro t₁ ht₁ t₂ ht₂ heq
          rw [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
          dsimp only [g] at heq
          have h1 : ∀ t, (proj (j + 1) ω + (q * P (j + 1) + t + 1)) % P (j + 1) =
              ((proj (j + 1) ω + 1) % P (j + 1) + t) % P (j + 1) := by
            intro t
            rw [show proj (j + 1) ω + (q * P (j + 1) + t + 1) =
                (proj (j + 1) ω + 1) + t + q * P (j + 1) by ring,
              Nat.add_mul_mod_self_right, Nat.mod_add_mod]
          rw [h1, h1] at heq
          set c := (proj (j + 1) ω + 1) % P (j + 1)
          have hc : c < P (j + 1) := Nat.mod_lt _ (P_pos (j + 1))
          by_cases hlt1 : c + t₁ < P (j + 1) <;> by_cases hlt2 : c + t₂ < P (j + 1)
          · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at heq; omega
          · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlt2] at heq; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
        have hmap_sub : ((Finset.range (P (j + 1))).filter (fun t => g t ∈ R j)).image g ⊆ R j := by
          intro y hy; rw [Finset.mem_image] at hy; rcases hy with ⟨t, ht, rfl⟩; exact (Finset.mem_filter.mp ht).2
        rw [← Finset.card_image_of_injOn (hinj.mono (by intro x hx; exact Finset.mem_coe.mpr (Finset.mem_filter.mp hx).1))]
        exact (Finset.card_le_card hmap_sub).trans (card_R j).le
    _ = (n / P (j + 1) + 1) * L j := by simp

-- Bad event at level j: some i ∈ [1, n] hits B j
private def badEvent (j n : ℕ) : Set Odom :=
  {ω | ∃ i ∈ Finset.Icc 1 n, T^[i] ω ∈ B j}

private lemma μ_badEvent_le (j n : ℕ) :
    μ (badEvent j n) ≤ ENNReal.ofReal ((2 * (L j : ℝ) + (P j : ℝ) + (n : ℝ)) / (P (j + 1) : ℝ)) := by
  -- If (r + i) % P(j+1) ∈ R j for some i ∈ [1, n], then (r + i) % P(j+1) < 2 * L j + P j,
  -- so r belongs to { r < P(j+1) | r < 2 * L j + P j ∨ P(j+1) - n ≤ r }
  let K := 2 * L j + P j
  let badRes : Finset ℕ := (Finset.range (P (j + 1))).filter (fun r => r < K ∨ P (j + 1) ≤ r + n)
  have hsub : badEvent j n ⊆ ⋃ r ∈ badRes, atom (j + 1) r := by
    intro ω ⟨i, hi, hB⟩
    rw [Finset.mem_Icc] at hi
    change proj (j + 1) (T^[i] ω) ∈ R j at hB
    rw [proj_T_iter] at hB
    have hltK : (proj (j + 1) ω + i) % P (j + 1) < K := R_lt_bound j hB
    rw [Set.mem_iUnion₂]
    refine ⟨proj (j + 1) ω, ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨proj_lt (j + 1) ω, ?_⟩
    by_cases hwrap : proj (j + 1) ω + i < P (j + 1)
    · left; rw [Nat.mod_eq_of_lt hwrap] at hltK; omega
    · right; omega
  have hcard_bad : badRes.card ≤ K + n := by
    have hsub2 : badRes ⊆ Finset.range K ∪ (Finset.range n).image (fun t => P (j + 1) - 1 - t) := by
      intro r hr
      rw [Finset.mem_filter, Finset.mem_range] at hr
      rw [Finset.mem_union]
      rcases hr.2 with h1 | h2
      · left; exact Finset.mem_range.mpr h1
      · right
        rw [Finset.mem_image]
        refine ⟨P (j + 1) - 1 - r, Finset.mem_range.mpr (by omega), by omega⟩
    calc badRes.card ≤ (Finset.range K ∪ (Finset.range n).image (fun t => P (j + 1) - 1 - t)).card :=
          Finset.card_le_card hsub2
      _ ≤ (Finset.range K).card + ((Finset.range n).image (fun t => P (j + 1) - 1 - t)).card :=
          Finset.card_union_le _ _
      _ ≤ K + n := by
          rw [Finset.card_range]
          exact Nat.add_le_add_left (Finset.card_image_le.trans (by rw [Finset.card_range])) K
  have hdisj : Set.PairwiseDisjoint (badRes : Set ℕ) (fun r => atom (j + 1) r) := by
    intro r₁ _ r₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2; exact hne (h1.symm.trans h2)
  calc μ (badEvent j n)
      ≤ μ (⋃ r ∈ badRes, atom (j + 1) r) := measure_mono hsub
    _ = ∑ r ∈ badRes, μ (atom (j + 1) r) :=
        measure_biUnion_finset hdisj (fun r _ => measurableSet_atom (j + 1) r)
    _ = (badRes.card : ℝ≥0∞) * (P (j + 1) : ℝ≥0∞)⁻¹ := by
        rw [Finset.sum_congr rfl fun r hr => μ_atom (Finset.mem_range.mp (Finset.mem_filter.mp hr).1),
          Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((K + n : ℕ) : ℝ≥0∞) * (P (j + 1) : ℝ≥0∞)⁻¹ := by gcongr
    _ = ENNReal.ofReal ((2 * (L j : ℝ) + (P j : ℝ) + (n : ℝ)) / (P (j + 1) : ℝ)) := by
        have hPpos : (0 : ℝ) < (P (j + 1) : ℝ) := Nat.cast_pos.mpr (P_pos (j + 1))
        rw [ENNReal.ofReal_div_of_pos hPpos, ENNReal.ofReal_natCast, div_eq_mul_inv]
        congr 1
        dsimp only [K]
        push_cast
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

-- Tail bound: for k ≥ 10 and P (k+1) ≤ n < P (k+2), μ {ω | √n < S_n ω} ≥ 1 - 10 / (k + 3)
private lemma tail_sum_p (m : ℕ) :
    ∑' j : ℕ, (1 / (((m + j + 2 : ℕ) : ℝ) * ((m + j + 3 : ℕ) : ℝ))) = 1 / ((m + 2 : ℕ) : ℝ) := by
  have hpart : ∀ N : ℕ, ∑ j ∈ Finset.range N, (1 / (((m + j + 2 : ℕ) : ℝ) * ((m + j + 3 : ℕ) : ℝ))) =
      1 / ((m + 2 : ℕ) : ℝ) - 1 / ((m + N + 2 : ℕ) : ℝ) := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]; push_cast
      have h1 : (m : ℝ) + N + 2 ≠ 0 := by positivity
      have h2 : (m : ℝ) + N + 3 ≠ 0 := by positivity
      field_simp [h1, h2]; ring
  have hlim : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, (1 / (((m + j + 2 : ℕ) : ℝ) * ((m + j + 3 : ℕ) : ℝ))))
      atTop (𝓝 (1 / ((m + 2 : ℕ) : ℝ))) := by
    simp_rw [hpart]
    have h0 : Tendsto (fun N : ℕ => 1 / ((m + N + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => ((m + N + 2 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun N : ℕ => show N ≤ m + N + 2 by omega) tendsto_id)
      exact tendsto_const_nhds.div_atTop h1
    simpa using tendsto_const_nhds.sub h0
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun _ => by positivity) _).mpr hlim |>.tsum_eq

private lemma P_ratio_le (k : ℕ) : (P k : ℝ) / (P (k + 1) : ℝ) ≤ 1 / (100 * ((k + 4 : ℕ) : ℝ) ^ 4) := by
  have hPpos : (0 : ℝ) < (P k : ℝ) := Nat.cast_pos.mpr (P_pos k)
  rw [P_succ, Nat.cast_mul, div_mul_eq_div_div, div_self hPpos.ne']
  dsimp only [M]
  push_cast
  have h1 : 100 * ((k : ℝ) + 4) ^ 4 ≤ 100 * ((k : ℝ) + 2) * ((k : ℝ) + 3) * ((k : ℝ) + 4) ^ 4 * (P k : ℝ) := by
    have hPk : (1 : ℝ) ≤ (P k : ℝ) := by exact_mod_cast P_pos k
    have h23 : (1 : ℝ) ≤ ((k : ℝ) + 2) * ((k : ℝ) + 3) := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    have h12 : (1 : ℝ) ≤ ((k : ℝ) + 2) * ((k : ℝ) + 3) * (P k : ℝ) := by nlinarith
    nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 4) 4]
  exact one_div_le_one_div_of_le (by positivity) h1

private lemma P_geom_le (m : ℕ) : ∀ j : ℕ, (P (m + 1) : ℝ) / (P (m + 1 + j) : ℝ) ≤ (1 / 2 : ℝ) ^ j
  | 0 => by rw [add_zero, pow_zero, div_self (Nat.cast_ne_zero.mpr (P_pos (m + 1)).ne')]
  | j + 1 => by
    have ih := P_geom_le m j
    rw [show m + 1 + (j + 1) = (m + 1 + j) + 1 by omega]
    rw [P_succ (m + 1 + j), Nat.cast_mul, ← div_div, pow_succ]
    have hM2 : (2 : ℝ) ≤ (M (m + 1 + j) : ℝ) := by exact_mod_cast M_ge_two (m + 1 + j)
    calc (P (m + 1) : ℝ) / (P (m + 1 + j) : ℝ) / (M (m + 1 + j) : ℝ)
        ≤ (P (m + 1) : ℝ) / (P (m + 1 + j) : ℝ) / 2 :=
          div_le_div_of_nonneg_left (by positivity) two_pos hM2
      _ = (P (m + 1) : ℝ) / (P (m + 1 + j) : ℝ) * (1 / 2) := by ring
      _ ≤ (1 / 2 : ℝ) ^ j * (1 / 2) := mul_le_mul_of_nonneg_right ih (by norm_num)

private lemma sum_bad_tail_le (m n : ℕ) (hn : n ≤ P (m + 1)) :
    μ (⋃ j : ℕ, badEvent (m + 1 + j) n) ≤ ENNReal.ofReal (4 / ((m + 3 : ℕ) : ℝ)) := by
  have h1 : μ (⋃ j : ℕ, badEvent (m + 1 + j) n) ≤ ∑' j : ℕ, μ (badEvent (m + 1 + j) n) :=
    measure_iUnion_le _
  let a : ℕ → ℝ := fun j => 3 * (1 / (((m + 1 + j + 2 : ℕ) : ℝ) * ((m + 1 + j + 3 : ℕ) : ℝ))) +
    (1 / (2 * ((m + 3 : ℕ) : ℝ))) * (1 / 2 : ℝ) ^ j
  have hterm : ∀ j : ℕ, μ (badEvent (m + 1 + j) n) ≤ ENNReal.ofReal (a j) := by
    intro j
    refine (μ_badEvent_le (m + 1 + j) n).trans (ENNReal.ofReal_le_ofReal ?_)
    have hPpos : (0 : ℝ) < (P (m + 1 + j + 1) : ℝ) := Nat.cast_pos.mpr (P_pos _)
    have hLrat : (L (m + 1 + j) : ℝ) / (P (m + 1 + j + 1) : ℝ) =
        1 / (((m + 1 + j + 2 : ℕ) : ℝ) * ((m + 1 + j + 3 : ℕ) : ℝ)) := by
      have hLm : (L (m + 1 + j) : ℝ) * (((m + 1 + j + 2 : ℕ) : ℝ) * ((m + 1 + j + 3 : ℕ) : ℝ)) =
          (P (m + 1 + j + 1) : ℝ) := by exact_mod_cast L_mul (m + 1 + j)
      rw [div_eq_div_iff hPpos.ne' (by positivity)]; linarith
    have hPrat : (P (m + 1 + j) : ℝ) / (P (m + 1 + j + 1) : ℝ) ≤
        1 / (((m + 1 + j + 2 : ℕ) : ℝ) * ((m + 1 + j + 3 : ℕ) : ℝ)) := by
      refine (P_ratio_le (m + 1 + j)).trans (one_div_le_one_div_of_le (by positivity) ?_)
      push_cast
      set x : ℝ := (m : ℝ) + 1 + j + 4
      have hx1 : 1 ≤ x := by dsimp only [x]; linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) j]
      have hx2 : x ^ 2 ≤ x ^ 4 := by
        have : x ^ 2 ≥ 1 := by nlinarith
        nlinarith [show x ^ 4 = x ^ 2 * x ^ 2 by ring]
      nlinarith
    have hnrat : (n : ℝ) / (P (m + 1 + j + 1) : ℝ) ≤
        (1 / (2 * ((m + 3 : ℕ) : ℝ))) * (1 / 2 : ℝ) ^ j := by
      have hn' : (n : ℝ) ≤ (P (m + 1) : ℝ) := by exact_mod_cast hn
      have hP2pos : (0 : ℝ) < (P (m + 2) : ℝ) := Nat.cast_pos.mpr (P_pos _)
      have hsplit : (P (m + 1) : ℝ) / (P (m + 1 + j + 1) : ℝ) =
          ((P (m + 1) : ℝ) / (P (m + 2) : ℝ)) * ((P (m + 2) : ℝ) / (P (m + 2 + j) : ℝ)) := by
        rw [show m + 1 + j + 1 = m + 2 + j by omega]
        field_simp [hP2pos.ne', hPpos.ne']
      have hfirst : (P (m + 1) : ℝ) / (P (m + 2) : ℝ) ≤ 1 / (2 * ((m + 3 : ℕ) : ℝ)) := by
        refine (P_ratio_le (m + 1)).trans (one_div_le_one_div_of_le (by positivity) ?_)
        push_cast
        set x : ℝ := (m : ℝ) + 1 + 4
        have hx1 : 1 ≤ x := by dsimp only [x]; linarith [Nat.cast_nonneg (α := ℝ) m]
        have hx2 : x ≤ x ^ 2 := by nlinarith
        have hx4 : x ^ 2 ≤ x ^ 4 := by nlinarith [show x ^ 4 = x ^ 2 * x ^ 2 by ring]
        nlinarith
      have hgeom : (P (m + 2) : ℝ) / (P (m + 2 + j) : ℝ) ≤ (1 / 2 : ℝ) ^ j := P_geom_le (m + 1) j
      calc (n : ℝ) / (P (m + 1 + j + 1) : ℝ)
          ≤ (P (m + 1) : ℝ) / (P (m + 1 + j + 1) : ℝ) := div_le_div_of_nonneg_right hn' hPpos.le
        _ = ((P (m + 1) : ℝ) / (P (m + 2) : ℝ)) * ((P (m + 2) : ℝ) / (P (m + 2 + j) : ℝ)) := hsplit
        _ ≤ (1 / (2 * ((m + 3 : ℕ) : ℝ))) * (1 / 2 : ℝ) ^ j :=
            mul_le_mul hfirst hgeom (by positivity) (by positivity)
    dsimp only [a]
    rw [add_div, add_div, mul_div_assoc, hLrat]
    linarith
  have hsum1 : Summable (fun j : ℕ => 3 * (1 / (((m + 1 + j + 2 : ℕ) : ℝ) * ((m + 1 + j + 3 : ℕ) : ℝ)))) := by
    refine Summable.mul_left 3 ?_
    exact summable_of_sum_range_le (fun _ => by positivity) (c := 1 / ((m + 3 : ℕ) : ℝ)) (fun N => by
      have hpart : ∀ K : ℕ, ∑ j ∈ Finset.range K, (1 / (((m + 1 + j + 2 : ℕ) : ℝ) * ((m + 1 + j + 3 : ℕ) : ℝ))) =
          1 / ((m + 3 : ℕ) : ℝ) - 1 / ((m + 1 + K + 2 : ℕ) : ℝ) := by
        intro K; induction K with
        | zero => simp [show m + 1 + 0 + 2 = m + 3 by omega]
        | succ K ih =>
          rw [Finset.sum_range_succ, ih]; push_cast
          field_simp [show (m : ℝ) + 1 + K + 2 ≠ 0 by positivity, show (m : ℝ) + 1 + K + 3 ≠ 0 by positivity]; ring
      rw [hpart N]; linarith [show (0 : ℝ) ≤ 1 / ((m + 1 + N + 2 : ℕ) : ℝ) by positivity])
  have hsum2 : Summable (fun j : ℕ => (1 / (2 * ((m + 3 : ℕ) : ℝ))) * (1 / 2 : ℝ) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htsum_eq : ∑' j : ℕ, a j = 4 / ((m + 3 : ℕ) : ℝ) := by
    dsimp only [a]
    rw [Summable.tsum_add hsum1 hsum2, tsum_mul_left, tsum_mul_left, tail_sum_p (m + 1),
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  calc μ (⋃ j : ℕ, badEvent (m + 1 + j) n)
      ≤ ∑' j : ℕ, μ (badEvent (m + 1 + j) n) := h1
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (a j) := ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (∑' j : ℕ, a j) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) (hsum1.add hsum2)).symm
    _ = ENNReal.ofReal (4 / ((m + 3 : ℕ) : ℝ)) := by rw [htsum_eq]

-- Sum of f(T^[i] ω) over i ∈ [1, n] when hits are captured by a Finset U ⊆ Icc 1 n
private lemma sum_f_ge_of_subset (n : ℕ) (ω : Odom) (U : Finset ℕ)
    (hU : ∀ i ∈ Finset.Icc 1 n, T^[i] ω ∈ ⋃ k, B k → i ∈ U) :
    (n : ℝ) - 2 * (U.card : ℝ) ≤ ∑ i ∈ Finset.Icc 1 n, f (T^[i] ω) := by
  have hterm : ∀ i ∈ Finset.Icc 1 n,
      (1 : ℝ) + (if i ∈ U then (-2 : ℝ) else 0) ≤ f (T^[i] ω) := by
    intro i hi
    dsimp only [f]
    by_cases hmem : T^[i] ω ∈ ⋃ k, B k
    · rw [Set.indicator_of_mem hmem, if_pos (hU i hi hmem)]
    · rw [Set.indicator_of_notMem hmem]
      split_ifs <;> norm_num
  have hsum_le : ∑ i ∈ Finset.Icc 1 n, ((1 : ℝ) + if i ∈ U then (-2 : ℝ) else 0) ≤
      ∑ i ∈ Finset.Icc 1 n, f (T^[i] ω) := Finset.sum_le_sum hterm
  have heval : ∑ i ∈ Finset.Icc 1 n, ((1 : ℝ) + if i ∈ U then (-2 : ℝ) else 0) =
      (n : ℝ) - 2 * (((Finset.Icc 1 n).filter (· ∈ U)).card : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      mul_one, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    ring
  have hcard : (((Finset.Icc 1 n).filter (· ∈ U)).card : ℝ) ≤ (U.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (fun i hi => (Finset.mem_filter.mp hi).2)
  linarith

-- Main lower bound for n ≥ P 11: for any k ≥ 10 with P (k+1) ≤ n < P (k+2),
-- μ {ω | √n < S_n ω} ≥ 1 - 10 / (k + 3)
private lemma good_measure_ge {k n : ℕ} (hk : 10 ≤ k) (hlo : P (k + 1) ≤ n) (hhi : n < P (k + 2)) :
    1 - ENNReal.ofReal (11 / ((k + 3 : ℕ) : ℝ)) ≤
      μ {ω | Real.sqrt n < ∑ i ∈ Finset.Icc 1 n, f (T^[i] ω)} := by
  -- Deterministic upper bound on ∑_{j ≤ k} N_j(n, ω)
  have hdet : ∀ ω : Odom,
      (∑ j ∈ Finset.range (k + 1), (((Finset.Icc 1 n).filter (fun i => T^[i] ω ∈ B j)).card : ℝ)) ≤
        (n : ℝ) * (1 / 2 - 1 / ((k + 3 : ℕ) : ℝ)) + (n : ℝ) / (10 * ((k + 3 : ℕ) : ℝ)) := by
    intro ω
    have hstep1 : ∑ j ∈ Finset.range (k + 1), (((Finset.Icc 1 n).filter (fun i => T^[i] ω ∈ B j)).card : ℝ) ≤
        ∑ j ∈ Finset.range (k + 1), ((n : ℝ) / (((j + 2 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ)) + (L j : ℝ)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hc : (((Finset.Icc 1 n).filter (fun i => T^[i] ω ∈ B j)).card : ℝ) ≤
          (((n / P (j + 1) : ℕ) : ℝ) + 1) * (L j : ℝ) := by
        exact_mod_cast count_B_le_period j n ω
      have hdiv : ((n / P (j + 1) : ℕ) : ℝ) ≤ (n : ℝ) / (P (j + 1) : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr (P_pos (j + 1)))]
        exact_mod_cast Nat.div_mul_le_self n (P (j + 1))
      have hLrat : (L j : ℝ) / (P (j + 1) : ℝ) = 1 / (((j + 2 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ)) := by
        have hLm : (L j : ℝ) * (((j + 2 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ)) = (P (j + 1) : ℝ) := by
          exact_mod_cast L_mul j
        rw [div_eq_div_iff (Nat.cast_pos.mpr (P_pos (j + 1))).ne' (by positivity)]; linarith
      calc (((Finset.Icc 1 n).filter (fun i => T^[i] ω ∈ B j)).card : ℝ)
          ≤ (((n / P (j + 1) : ℕ) : ℝ) + 1) * (L j : ℝ) := hc
        _ ≤ ((n : ℝ) / (P (j + 1) : ℝ) + 1) * (L j : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
        _ = (n : ℝ) * ((L j : ℝ) / (P (j + 1) : ℝ)) + (L j : ℝ) := by ring
        _ = (n : ℝ) / (((j + 2 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ)) + (L j : ℝ) := by rw [hLrat]; ring
    rw [Finset.sum_add_distrib] at hstep1
    have hsum_p : ∑ j ∈ Finset.range (k + 1), (n : ℝ) / (((j + 2 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ)) =
        (n : ℝ) * (1 / 2 - 1 / ((k + 3 : ℕ) : ℝ)) := by
      have hpart : ∀ m : ℕ, ∑ j ∈ Finset.range m, (1 / (((j + 2 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ))) =
          1 / 2 - 1 / ((m + 2 : ℕ) : ℝ) := by
        intro m; induction m with
        | zero => norm_num
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]; push_cast
          field_simp [show (m : ℝ) + 2 ≠ 0 by positivity, show (m : ℝ) + 3 ≠ 0 by positivity]; ring
      have heq : ∑ j ∈ Finset.range (k + 1), (n : ℝ) / (((j + 2 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ)) =
          (n : ℝ) * ∑ j ∈ Finset.range (k + 1), (1 / (((j + 2 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ))) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [heq, hpart (k + 1)]
    have hsum_L : ∑ j ∈ Finset.range (k + 1), (L j : ℝ) ≤ (n : ℝ) / (10 * ((k + 3 : ℕ) : ℝ)) := by
      rw [Finset.sum_range_succ]
      have hLk : (L k : ℝ) ≤ (n : ℝ) / (12 * ((k + 3 : ℕ) : ℝ)) := by
        have hLm : (L k : ℝ) * (((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ)) = (P (k + 1) : ℝ) := by
          exact_mod_cast L_mul k
        have hn' : (P (k + 1) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlo
        have hk12 : (12 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 12 ≤ k + 2)
        rw [le_div_iff₀ (by positivity)]
        nlinarith [show (0 : ℝ) ≤ (L k : ℝ) by positivity, show (0 : ℝ) < ((k + 3 : ℕ) : ℝ) by positivity]
      have hprev : ∑ j ∈ Finset.range k, (L j : ℝ) ≤ (n : ℝ) / (60 * ((k + 3 : ℕ) : ℝ)) := by
        have htermL : ∀ j ∈ Finset.range k, (L j : ℝ) ≤ (P k : ℝ) := by
          intro j hj
          have hj_lt : j < k := Finset.mem_range.mp hj
          have h1 : L j ≤ P (j + 1) := by
            have := L_mul j
            have : 1 ≤ (j + 2) * (j + 3) := by nlinarith
            nlinarith
          have h2 : P (j + 1) ≤ P k := P_strictMono.monotone hj_lt
          exact_mod_cast le_trans h1 h2
        calc ∑ j ∈ Finset.range k, (L j : ℝ)
            ≤ ∑ _j ∈ Finset.range k, (P k : ℝ) := Finset.sum_le_sum htermL
          _ = (k : ℝ) * (P k : ℝ) := by simp
          _ ≤ (P (k + 1) : ℝ) / (60 * ((k + 3 : ℕ) : ℝ)) := by
              rw [le_div_iff₀ (by positivity), P_succ, Nat.cast_mul]
              dsimp only [M]; push_cast
              have hPk : (1 : ℝ) ≤ (P k : ℝ) := by exact_mod_cast P_pos k
              have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
              have hM_big : 60 * ((k : ℝ) + 3) * (k : ℝ) ≤
                  100 * ((k : ℝ) + 2) * ((k : ℝ) + 3) * ((k : ℝ) + 4) ^ 4 * (P k : ℝ) := by
                have h4 : (1 : ℝ) ≤ ((k : ℝ) + 4) ^ 4 := one_le_pow₀ (by linarith)
                have h1 : (k : ℝ) ≤ (k : ℝ) + 2 := by linarith
                have h2 : ((k : ℝ) + 3) * (k : ℝ) ≤ ((k : ℝ) + 2) * ((k : ℝ) + 3) := by nlinarith
                have h3 : ((k : ℝ) + 2) * ((k : ℝ) + 3) ≤ ((k : ℝ) + 2) * ((k : ℝ) + 3) * (((k : ℝ) + 4) ^ 4 * (P k : ℝ)) :=
                  le_mul_of_one_le_right (by positivity) (by nlinarith)
                have hassoc : 100 * ((k : ℝ) + 2) * ((k : ℝ) + 3) * ((k : ℝ) + 4) ^ 4 * (P k : ℝ) =
                    100 * (((k : ℝ) + 2) * ((k : ℝ) + 3) * (((k : ℝ) + 4) ^ 4 * (P k : ℝ))) := by ring
                have h60 : 60 * ((k : ℝ) + 3) * (k : ℝ) = 60 * (((k : ℝ) + 3) * (k : ℝ)) := by ring
                linarith [show (0 : ℝ) ≤ ((k : ℝ) + 2) * ((k : ℝ) + 3) by positivity]
              nlinarith
          _ ≤ (n : ℝ) / (60 * ((k + 3 : ℕ) : ℝ)) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hlo) (by positivity)
      have hadd : (n : ℝ) / (60 * ((k + 3 : ℕ) : ℝ)) + (n : ℝ) / (12 * ((k + 3 : ℕ) : ℝ)) =
          (n : ℝ) / (10 * ((k + 3 : ℕ) : ℝ)) := by ring
      linarith
    linarith
  -- Also √n < n / (k + 3) since n ≥ P (k+1) ≥ 100 * (k+4)^4 > (k+3)^2
  have hsqrt_lt : Real.sqrt n < (n : ℝ) / ((k + 3 : ℕ) : ℝ) := by
    have hn_ge : ((k + 3 : ℕ) : ℝ) ^ 2 < (n : ℝ) := by
      have h1 : (k + 3) ^ 2 < P (k + 1) := by
        rw [P_succ]; dsimp only [M]
        have hPk := P_pos k
        have h4 : 1 ≤ (k + 4) ^ 4 := Nat.one_le_pow 4 _ (by omega)
        have h23 : (k + 3) ^ 2 ≤ 100 * (k + 2) * (k + 3) := by nlinarith
        have hprod : 100 * (k + 2) * (k + 3) ≤ 100 * (k + 2) * (k + 3) * (k + 4) ^ 4 * P k := by
          have : 1 ≤ (k + 4) ^ 4 * P k := Nat.mul_pos h4 hPk
          calc 100 * (k + 2) * (k + 3) ≤ 100 * (k + 2) * (k + 3) * ((k + 4) ^ 4 * P k) :=
                Nat.le_mul_of_pos_right _ this
            _ = 100 * (k + 2) * (k + 3) * (k + 4) ^ 4 * P k := by ring
        have hlt2 : (k + 3) ^ 2 < 100 * (k + 2) * (k + 3) := by nlinarith
        have : P k * (100 * (k + 2) * (k + 3) * (k + 4) ^ 4 * P k) ≥ 100 * (k + 2) * (k + 3) * (k + 4) ^ 4 * P k :=
          Nat.le_mul_of_pos_left _ hPk
        omega
      exact_mod_cast lt_of_lt_of_le h1 hlo
    have h1 : Real.sqrt n < (n : ℝ) / ((k + 3 : ℕ) : ℝ) ↔
        Real.sqrt n * ((k + 3 : ℕ) : ℝ) < (n : ℝ) :=
      lt_div_iff₀ (by positivity : (0 : ℝ) < ((k + 3 : ℕ) : ℝ))
    rw [h1]
    have hsq : (Real.sqrt n * ((k + 3 : ℕ) : ℝ)) ^ 2 < (n : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      nlinarith [show (0 : ℝ) < (n : ℝ) by linarith [sq_nonneg ((k + 3 : ℕ) : ℝ)]]
    nlinarith [Real.sqrt_nonneg n, show (0 : ℝ) < ((k + 3 : ℕ) : ℝ) by positivity]
  -- Split into Case A: n < 4 * P (k+2) / (k + 4) and Case B: n ≥ 4 * P (k+2) / (k + 4)
  by_cases hcase : n * (k + 4) < 4 * P (k + 2)
  · -- Case A: bad set is ⋃_{j ≥ k+1} badEvent j n = badEvent (k+1) n ∪ ⋃_j badEvent (k+2+j) n
    let Bad : Set Odom := badEvent (k + 1) n ∪ ⋃ j : ℕ, badEvent (k + 2 + j) n
    have hBad_meas_le : μ Bad ≤ ENNReal.ofReal (11 / ((k + 3 : ℕ) : ℝ)) := by
      have htail : μ (⋃ j : ℕ, badEvent (k + 2 + j) n) ≤ ENNReal.ofReal (4 / ((k + 4 : ℕ) : ℝ)) :=
        sum_bad_tail_le (k + 1) n hhi.le
      have hhead : μ (badEvent (k + 1) n) ≤ ENNReal.ofReal (7 / ((k + 3 : ℕ) : ℝ)) := by
        refine (μ_badEvent_le (k + 1) n).trans (ENNReal.ofReal_le_ofReal ?_)
        have hPpos : (0 : ℝ) < (P (k + 2) : ℝ) := Nat.cast_pos.mpr (P_pos _)
        have hLrat : (L (k + 1) : ℝ) / (P (k + 2) : ℝ) =
            1 / (((k + 3 : ℕ) : ℝ) * ((k + 4 : ℕ) : ℝ)) := by
          have hLm : (L (k + 1) : ℝ) * (((k + 3 : ℕ) : ℝ) * ((k + 4 : ℕ) : ℝ)) = (P (k + 2) : ℝ) := by
            exact_mod_cast L_mul (k + 1)
          rw [div_eq_div_iff hPpos.ne' (by positivity)]; linarith
        have hL1 : (L (k + 1) : ℝ) / (P (k + 2) : ℝ) ≤ 1 / ((k + 3 : ℕ) : ℝ) := by
          rw [hLrat]; refine one_div_le_one_div_of_le (by positivity) ?_
          have : (1 : ℝ) ≤ ((k + 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 4)
          nlinarith
        have hPrat : (P (k + 1) : ℝ) / (P (k + 2) : ℝ) ≤ 1 / ((k + 3 : ℕ) : ℝ) := by
          refine (P_ratio_le (k + 1)).trans (one_div_le_one_div_of_le (by positivity) ?_)
          push_cast
          set x : ℝ := (k : ℝ) + 1 + 4
          have hx1 : 1 ≤ x := by dsimp only [x]; linarith [Nat.cast_nonneg (α := ℝ) k]
          have hx2 : x ≤ x ^ 2 := by nlinarith
          have hx4 : x ^ 2 ≤ x ^ 4 := by nlinarith [show x ^ 4 = x ^ 2 * x ^ 2 by ring]
          nlinarith
        have hnrat : (n : ℝ) / (P (k + 2) : ℝ) ≤ 4 / ((k + 3 : ℕ) : ℝ) := by
          have hc' : (n : ℝ) * ((k + 4 : ℕ) : ℝ) ≤ 4 * (P (k + 2) : ℝ) := by exact_mod_cast hcase.le
          have h1 : (n : ℝ) / (P (k + 2) : ℝ) ≤ 4 / ((k + 4 : ℕ) : ℝ) := by
            rw [div_le_div_iff₀ hPpos (by positivity)]; linarith
          refine h1.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_)
          exact_mod_cast (by omega : k + 3 ≤ k + 4)
        change (2 * (L (k + 1) : ℝ) + (P (k + 1) : ℝ) + (n : ℝ)) / (P (k + 2) : ℝ) ≤ 7 / ((k + 3 : ℕ) : ℝ)
        rw [add_div, add_div, mul_div_assoc]
        have h7 : 2 * (1 / ((k + 3 : ℕ) : ℝ)) + 1 / ((k + 3 : ℕ) : ℝ) + 4 / ((k + 3 : ℕ) : ℝ) =
            7 / ((k + 3 : ℕ) : ℝ) := by ring
        linarith
      calc μ Bad ≤ μ (badEvent (k + 1) n) + μ (⋃ j : ℕ, badEvent (k + 2 + j) n) := measure_union_le _ _
        _ ≤ ENNReal.ofReal (7 / ((k + 3 : ℕ) : ℝ)) + ENNReal.ofReal (4 / ((k + 4 : ℕ) : ℝ)) :=
            add_le_add hhead htail
        _ ≤ ENNReal.ofReal (7 / ((k + 3 : ℕ) : ℝ)) + ENNReal.ofReal (4 / ((k + 3 : ℕ) : ℝ)) := by
            gcongr; norm_num
        _ = ENNReal.ofReal (11 / ((k + 3 : ℕ) : ℝ)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    have hgood_sub : Badᶜ ⊆ {ω | Real.sqrt n < ∑ i ∈ Finset.Icc 1 n, f (T^[i] ω)} := by
      intro ω hω
      rw [Set.mem_compl_iff] at hω
      rw [Set.mem_ofPred_eq]
      let U : Finset ℕ := (Finset.range (k + 1)).biUnion fun j => (Finset.Icc 1 n).filter (fun i => T^[i] ω ∈ B j)
      have hU : ∀ i ∈ Finset.Icc 1 n, T^[i] ω ∈ ⋃ j, B j → i ∈ U := by
        intro i hi hmem
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmem
        rw [Finset.mem_biUnion]
        by_cases hjk : j < k + 1
        · exact ⟨j, Finset.mem_range.mpr hjk, Finset.mem_filter.mpr ⟨hi, hj⟩⟩
        · exfalso; apply hω
          rcases eq_or_lt_of_le (Nat.not_lt.mp hjk) with rfl | hgt
          · exact Or.inl ⟨i, hi, hj⟩
          · refine Or.inr (Set.mem_iUnion.mpr ⟨j - (k + 2), ⟨i, hi, ?_⟩⟩)
            rwa [show k + 2 + (j - (k + 2)) = j by omega]
      have hsum_ge := sum_f_ge_of_subset n ω U hU
      have hcard_le : (U.card : ℝ) ≤
          ∑ j ∈ Finset.range (k + 1), (((Finset.Icc 1 n).filter (fun i => T^[i] ω ∈ B j)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      have hdet_ω := hdet ω
      have hlow : (n : ℝ) / ((k + 3 : ℕ) : ℝ) ≤ (n : ℝ) - 2 * (U.card : ℝ) := by
        have hpos : (0 : ℝ) ≤ (n : ℝ) / ((k + 3 : ℕ) : ℝ) := by positivity
        have h1 : (n : ℝ) * (1 / 2 - 1 / ((k + 3 : ℕ) : ℝ)) + (n : ℝ) / (10 * ((k + 3 : ℕ) : ℝ)) =
            (n : ℝ) / 2 - (9 / 10 : ℝ) * ((n : ℝ) / ((k + 3 : ℕ) : ℝ)) := by ring
        linarith
      linarith
    have h1 : 1 ≤ μ {ω | Real.sqrt n < ∑ i ∈ Finset.Icc 1 n, f (T^[i] ω)} + μ Bad := by
      calc (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
        _ = μ (Badᶜ ∪ Bad) := by rw [Set.compl_union_self]
        _ ≤ μ (Badᶜ) + μ Bad := measure_union_le _ _
        _ ≤ μ {ω | Real.sqrt n < ∑ i ∈ Finset.Icc 1 n, f (T^[i] ω)} + μ Bad := by gcongr
    have h2 : 1 ≤ μ {ω | Real.sqrt n < ∑ i ∈ Finset.Icc 1 n, f (T^[i] ω)} +
        ENNReal.ofReal (11 / ((k + 3 : ℕ) : ℝ)) := by
      calc (1 : ℝ≥0∞) ≤ μ {ω | Real.sqrt n < ∑ i ∈ Finset.Icc 1 n, f (T^[i] ω)} + μ Bad := h1
        _ ≤ μ {ω | Real.sqrt n < ∑ i ∈ Finset.Icc 1 n, f (T^[i] ω)} +
            ENNReal.ofReal (11 / ((k + 3 : ℕ) : ℝ)) := by gcongr
    exact tsub_le_iff_right.mpr h2
  · -- Case B: 4 * P (k+2) ≤ n * (k + 4); bad set is ⋃_j badEvent (k+2+j) n
    push Not at hcase
    let Bad : Set Odom := ⋃ j : ℕ, badEvent (k + 2 + j) n
    have hBad_meas_le : μ Bad ≤ ENNReal.ofReal (11 / ((k + 3 : ℕ) : ℝ)) := by
      refine (sum_bad_tail_le (k + 1) n hhi.le).trans (ENNReal.ofReal_le_ofReal ?_)
      have heq4 : ((k + 1 + 3 : ℕ) : ℝ) = ((k + 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 1 + 3 = k + 4)
      rw [heq4]
      have hle : (4 : ℝ) / ((k + 4 : ℕ) : ℝ) ≤ 4 / ((k + 3 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast (by omega : k + 3 ≤ k + 4))
      have h10 : (4 : ℝ) / ((k + 3 : ℕ) : ℝ) ≤ 11 / ((k + 3 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith
    have hgood_sub : Badᶜ ⊆ {ω | Real.sqrt n < ∑ i ∈ Finset.Icc 1 n, f (T^[i] ω)} := by
      intro ω hω
      rw [Set.mem_compl_iff] at hω
      rw [Set.mem_ofPred_eq]
      let U : Finset ℕ := (Finset.range (k + 2)).biUnion fun j => (Finset.Icc 1 n).filter (fun i => T^[i] ω ∈ B j)
      have hU : ∀ i ∈ Finset.Icc 1 n, T^[i] ω ∈ ⋃ j, B j → i ∈ U := by
        intro i hi hmem
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmem
        rw [Finset.mem_biUnion]
        by_cases hjk : j < k + 2
        · exact ⟨j, Finset.mem_range.mpr hjk, Finset.mem_filter.mpr ⟨hi, hj⟩⟩
        · exfalso; apply hω
          refine Set.mem_iUnion.mpr ⟨j - (k + 2), ⟨i, hi, ?_⟩⟩
          rwa [show k + 2 + (j - (k + 2)) = j by omega]
      have hsum_ge := sum_f_ge_of_subset n ω U hU
      have hcard_le : (U.card : ℝ) ≤
          (∑ j ∈ Finset.range (k + 1), (((Finset.Icc 1 n).filter (fun i => T^[i] ω ∈ B j)).card : ℝ)) +
            (((Finset.Icc 1 n).filter (fun i => T^[i] ω ∈ B (k + 1))).card : ℝ) := by
        have h1 : (U.card : ℝ) ≤
            ∑ j ∈ Finset.range (k + 2), (((Finset.Icc 1 n).filter (fun i => T^[i] ω ∈ B j)).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
        rwa [Finset.sum_range_succ] at h1
      have hk1_le : (((Finset.Icc 1 n).filter (fun i => T^[i] ω ∈ B (k + 1))).card : ℝ) ≤
          (n : ℝ) / (4 * ((k + 3 : ℕ) : ℝ)) := by
        have hc := count_B_le_period (k + 1) n ω
        have hdiv0 : n / P (k + 2) = 0 := Nat.div_eq_of_lt hhi
        rw [hdiv0, zero_add, one_mul] at hc
        have hL1 : (L (k + 1) : ℝ) ≤ (n : ℝ) / (4 * ((k + 3 : ℕ) : ℝ)) := by
          have hLm : (L (k + 1) : ℝ) * (((k + 3 : ℕ) : ℝ) * ((k + 4 : ℕ) : ℝ)) = (P (k + 2) : ℝ) := by
            exact_mod_cast L_mul (k + 1)
          have hcase' : 4 * (P (k + 2) : ℝ) ≤ (n : ℝ) * ((k + 4 : ℕ) : ℝ) := by exact_mod_cast hcase
          rw [le_div_iff₀ (by positivity)]
          have hk4 : (0 : ℝ) < ((k + 4 : ℕ) : ℝ) := by positivity
          nlinarith
        exact le_trans (by exact_mod_cast hc) hL1
      have hdet_ω := hdet ω
      have hlow : (n : ℝ) / ((k + 3 : ℕ) : ℝ) ≤ (n : ℝ) - 2 * (U.card : ℝ) := by
        have hpos : (0 : ℝ) ≤ (n : ℝ) / ((k + 3 : ℕ) : ℝ) := by positivity
        have h1 : (n : ℝ) * (1 / 2 - 1 / ((k + 3 : ℕ) : ℝ)) + (n : ℝ) / (10 * ((k + 3 : ℕ) : ℝ)) +
            (n : ℝ) / (4 * ((k + 3 : ℕ) : ℝ)) =
            (n : ℝ) / 2 - (13 / 20 : ℝ) * ((n : ℝ) / ((k + 3 : ℕ) : ℝ)) := by ring
        linarith
      linarith
    have h1 : 1 ≤ μ {ω | Real.sqrt n < ∑ i ∈ Finset.Icc 1 n, f (T^[i] ω)} + μ Bad := by
      calc (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
        _ = μ (Badᶜ ∪ Bad) := by rw [Set.compl_union_self]
        _ ≤ μ (Badᶜ) + μ Bad := measure_union_le _ _
        _ ≤ μ {ω | Real.sqrt n < ∑ i ∈ Finset.Icc 1 n, f (T^[i] ω)} + μ Bad := by gcongr
    have h2 : 1 ≤ μ {ω | Real.sqrt n < ∑ i ∈ Finset.Icc 1 n, f (T^[i] ω)} +
        ENNReal.ofReal (11 / ((k + 3 : ℕ) : ℝ)) := by
      calc (1 : ℝ≥0∞) ≤ μ {ω | Real.sqrt n < ∑ i ∈ Finset.Icc 1 n, f (T^[i] ω)} + μ Bad := h1
        _ ≤ μ {ω | Real.sqrt n < ∑ i ∈ Finset.Icc 1 n, f (T^[i] ω)} +
            ENNReal.ofReal (11 / ((k + 3 : ℕ) : ℝ)) := by gcongr
    exact tsub_le_iff_right.mpr h2

private lemma exists_level {K n : ℕ} (hn : P (K + 1) ≤ n) :
    ∃ k : ℕ, K ≤ k ∧ P (k + 1) ≤ n ∧ n < P (k + 2) := by
  have hex : ∃ m : ℕ, n < P (m + 1) := ⟨n, lt_of_le_of_lt (P_strictMono.id_le n) (P_strictMono (Nat.lt_succ_self n))⟩
  let m := Nat.find hex
  have hm_lt : n < P (m + 1) := Nat.find_spec hex
  have hm_pos : K + 1 ≤ m := by
    by_contra hlt
    push Not at hlt
    have hle : m + 1 ≤ K + 1 := hlt
    have hP := P_strictMono.monotone hle
    omega
  refine ⟨m - 1, by omega, ?_, ?_⟩
  · have hprev : ¬ n < P ((m - 1) + 1) := by
      have := Nat.find_min hex (show m - 1 < m by omega)
      exact this
    omega
  · rwa [show m - 1 + 2 = m + 1 by omega]

private lemma tendsto_prob_one :
    Tendsto (fun n : ℕ => μ {ω | Real.sqrt n < ∑ i ∈ Finset.Icc 1 n, f (T^[i] ω)}) atTop (𝓝 1) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    have ha_ne : a ≠ ∞ := ne_top_of_lt ha
    have ha_lt : a.toReal < 1 := by
      have := (ENNReal.toReal_lt_toReal ha_ne ENNReal.one_ne_top).mpr ha
      simpa using this
    obtain ⟨K0, hK0⟩ := exists_nat_gt (11 / (1 - a.toReal))
    let K := max 10 K0
    have hK10 : 10 ≤ K := le_max_left _ _
    have hK_ineq : 11 / ((K + 3 : ℕ) : ℝ) < 1 - a.toReal := by
      have h1 : 11 / (1 - a.toReal) < ((K + 3 : ℕ) : ℝ) := by
        have : (K0 : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_right 10 K0
        push_cast; linarith
      rw [div_lt_iff₀ (by positivity)]
      have h2 := (div_lt_iff₀ (by linarith : 0 < 1 - a.toReal)).mp h1
      linarith
    filter_upwards [Filter.eventually_ge_atTop (P (K + 1))] with n hn
    obtain ⟨k, hKk, hlo, hhi⟩ := exists_level hn
    have hgood := good_measure_ge (le_trans hK10 hKk) hlo hhi
    have hlt1 : a < 1 - ENNReal.ofReal (11 / ((k + 3 : ℕ) : ℝ)) := by
      have hle_k : 11 / ((k + 3 : ℕ) : ℝ) ≤ 11 / ((K + 3 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast (by omega : K + 3 ≤ k + 3))
      have hlt_real : a.toReal < 1 - 11 / ((k + 3 : ℕ) : ℝ) := by linarith
      have hne_rhs : (1 : ℝ≥0∞) - ENNReal.ofReal (11 / ((k + 3 : ℕ) : ℝ)) ≠ ∞ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
      rw [← ENNReal.toReal_lt_toReal ha_ne hne_rhs,
        ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.mpr (by linarith [ENNReal.toReal_nonneg (a := a)])) ENNReal.one_ne_top,
        ENNReal.toReal_one, ENNReal.toReal_ofReal (by positivity)]
      exact hlt_real
    exact lt_of_lt_of_le hlt1 hgood
  · intro b hb
    filter_upwards with n
    exact lt_of_le_of_lt (prob_le_one (μ := μ)) hb

end OMA.S_mo_495109.Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495109.main) := by
  intro hmain
  exact hmain OMA.S_mo_495109.Disproof.Odom OMA.S_mo_495109.Disproof.μ
    OMA.S_mo_495109.Disproof.T OMA.S_mo_495109.Disproof.f
    OMA.S_mo_495109.Disproof.ergodic_T OMA.S_mo_495109.Disproof.measurable_f
    (Filter.Eventually.of_forall OMA.S_mo_495109.Disproof.f_values)
    OMA.S_mo_495109.Disproof.integral_f
    OMA.S_mo_495109.Disproof.tendsto_prob_one


