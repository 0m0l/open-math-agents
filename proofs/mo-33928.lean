import OMAStatements.S_mo_33928

open scoped Cardinal Topology Classical
open Set Filter

namespace OMA.P_mo_33928

noncomputable section

/- The bucket-handle lemmas below are adapted from Erdos910RudinCH by gdyan2022. -/

/- Section 1: Tent map, branch maps, and the bucket-handle continuum `BH` -/

/-- The standard tent map on `[0, 1]`. -/
def tent (t : ℝ) : ℝ := 1 - |2 * t - 1|

lemma continuous_tent : Continuous tent := by
  unfold tent
  fun_prop

lemma tent_eq_two_mul {t : ℝ} (ht : t ≤ 1 / 2) : tent t = 2 * t := by
  unfold tent
  rw [abs_of_nonpos (by linarith)]
  ring

lemma tent_eq_two_sub {t : ℝ} (ht : 1 / 2 ≤ t) : tent t = 2 - 2 * t := by
  unfold tent
  rw [abs_of_nonneg (by linarith)]
  ring

lemma tent_zero : tent 0 = 0 := by simp [tent]
lemma tent_one : tent 1 = 0 := by norm_num [tent]
lemma tent_half : tent (1 / 2) = 1 := by norm_num [tent]

lemma tent_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : tent t ∈ Icc (0 : ℝ) 1 := by
  rcases le_total t (1 / 2) with h | h
  · rw [tent_eq_two_mul h]; constructor <;> linarith [ht.1, ht.2]
  · rw [tent_eq_two_sub h]; constructor <;> linarith [ht.1, ht.2]

lemma tent_iterate_mem_Icc (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    tent^[n] t ∈ Icc (0 : ℝ) 1 := by
  induction n generalizing t with
  | zero => exact ht
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (tent_mem_Icc ht)

/-- One-step inverse branch of the tent map. -/
def branchBit (b : Bool) (t : ℝ) : ℝ :=
  if b then 1 - t / 2 else t / 2

lemma continuous_branchBit (b : Bool) : Continuous (branchBit b) := by
  cases b <;> unfold branchBit <;> simp <;> fun_prop

lemma branchBit_mem_Icc (b : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    branchBit b t ∈ Icc (0 : ℝ) 1 := by
  cases b <;> simp only [branchBit, Bool.false_eq_true, ↓reduceIte, mem_Icc] at * <;>
    constructor <;> linarith [ht.1, ht.2]

lemma branchBit_false_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    branchBit false t ∈ Ioo (0 : ℝ) (1 / 2) := by
  simp only [branchBit, Bool.false_eq_true, ↓reduceIte, mem_Ioo]
  constructor <;> linarith [ht.1, ht.2]

lemma branchBit_true_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    branchBit true t ∈ Ioo (1 / 2 : ℝ) 1 := by
  simp only [branchBit, ↓reduceIte, mem_Ioo]
  constructor <;> linarith [ht.1, ht.2]

lemma tent_branchBit (b : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    tent (branchBit b t) = t := by
  cases b
  · simp only [branchBit, Bool.false_eq_true, ↓reduceIte]
    rw [tent_eq_two_mul (by linarith [ht.2])]; ring
  · simp only [branchBit, ↓reduceIte]
    rw [tent_eq_two_sub (by linarith [ht.2])]; ring

lemma branchBit_tent {s : ℝ} :
    branchBit (decide (1 / 2 < s)) (tent s) = s := by
  by_cases h : 1 / 2 < s
  · simp only [h, decide_true, branchBit, ↓reduceIte]
    rw [tent_eq_two_sub (le_of_lt h)]; ring
  · simp only [h, decide_false, branchBit, Bool.false_eq_true, ↓reduceIte]
    rw [tent_eq_two_mul (not_lt.mp h)]; ring

/-- The Knaster bucket-handle continuum as the inverse limit of `tent` on `[0, 1]`. -/
def BHSet : Set (ℕ → ℝ) :=
  {x | (∀ n, x n ∈ Icc (0 : ℝ) 1) ∧ ∀ n, tent (x (n + 1)) = x n}

abbrev BH := {x : ℕ → ℝ // x ∈ BHSet}

lemma bh_mem_Icc (x : BH) (n : ℕ) : x.1 n ∈ Icc (0 : ℝ) 1 := x.2.1 n

lemma bh_tent (x : BH) (n : ℕ) : tent (x.1 (n + 1)) = x.1 n := x.2.2 n

lemma bh_tent_iterate (x : BH) (n m : ℕ) : tent^[m] (x.1 (n + m)) = x.1 n := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [show n + (m + 1) = (n + 1) + m by omega, Function.iterate_succ_apply', ih (n + 1),
      bh_tent x n]

lemma bh_tent_iterate_of_le (x : BH) {n k : ℕ} (h : n ≤ k) :
    tent^[k - n] (x.1 k) = x.1 n := by
  have h1 := bh_tent_iterate x n (k - n)
  rwa [Nat.add_sub_cancel' h] at h1

/-- The exceptional endpoint `0 = (0, 0, 0, ...)` of `BH`. -/
def bhZero : BH :=
  ⟨fun _ => 0, ⟨fun _ => ⟨le_rfl, zero_le_one⟩, fun _ => tent_zero⟩⟩

lemma isClosed_BHSet : IsClosed BHSet := by
  have h1 : IsClosed {x : ℕ → ℝ | ∀ n, x n ∈ Icc (0 : ℝ) 1} := by
    rw [show {x : ℕ → ℝ | ∀ n, x n ∈ Icc (0 : ℝ) 1} = ⋂ n, (fun x : ℕ → ℝ => x n) ⁻¹' Icc 0 1 by
      ext x; simp]
    exact isClosed_iInter fun n => isClosed_Icc.preimage (continuous_apply n)
  have h2 : IsClosed {x : ℕ → ℝ | ∀ n, tent (x (n + 1)) = x n} := by
    rw [show {x : ℕ → ℝ | ∀ n, tent (x (n + 1)) = x n} =
        ⋂ n, {x : ℕ → ℝ | tent (x (n + 1)) = x n} by ext x; simp]
    exact isClosed_iInter fun n =>
      isClosed_eq (continuous_tent.comp (continuous_apply (n + 1))) (continuous_apply n)
  exact h1.inter h2

instance : CompactSpace BH := by
  rw [← isCompact_univ_iff]
  have hsub : BHSet ⊆ Set.univ.pi (fun _ : ℕ => Icc (0 : ℝ) 1) := fun x hx n _ => hx.1 n
  have hcomp : IsCompact BHSet :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset isClosed_BHSet hsub
  simpa using (Topology.IsInducing.subtypeVal.isCompact_iff (s := univ)).mpr (by simpa using hcomp)

lemma continuous_bhCoord (n : ℕ) : Continuous (fun x : BH => x.1 n) :=
  (continuous_apply n).comp continuous_subtype_val

/-- Coordinate chart `chart k ε t`: the point of `BH` with `x_k = t` and upper bits `ε`. -/
def chartAux (ε : ℕ → Bool) (t : ℝ) : ℕ → ℝ
  | 0 => t
  | j + 1 => branchBit (ε j) (chartAux ε t j)

lemma chartAux_mem_Icc (ε : ℕ → Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (j : ℕ) :
    chartAux ε t j ∈ Icc (0 : ℝ) 1 := by
  induction j with
  | zero => exact ht
  | succ j ih => exact branchBit_mem_Icc (ε j) ih

lemma continuous_chartAux (j : ℕ) :
    Continuous (fun p : (ℕ → Bool) × ℝ => chartAux p.1 p.2 j) := by
  induction j with
  | zero => exact continuous_snd
  | succ j ih =>
    rw [continuous_iff_continuousAt]
    intro ⟨ε, t⟩
    have hcond : Continuous (fun p : (ℕ → Bool) × ℝ => p.1 j) :=
      (continuous_apply j).comp continuous_fst
    have hopen : {p : (ℕ → Bool) × ℝ | p.1 j = ε j} ∈ 𝓝 (ε, t) := by
      have ho : IsOpen ((fun p : (ℕ → Bool) × ℝ => p.1 j) ⁻¹' {ε j}) :=
        (isOpen_discrete _).preimage hcond
      exact ho.mem_nhds rfl
    have hcon : ContinuousAt (fun p : (ℕ → Bool) × ℝ => branchBit (ε j) (chartAux p.1 p.2 j)) (ε, t) :=
      ((continuous_branchBit (ε j)).comp ih).continuousAt
    refine hcon.congr (Filter.eventually_of_mem hopen ?_)
    intro p hp
    have hpe : p.1 j = ε j := hp
    simp only [chartAux, hpe]

def chartVal (k : ℕ) (ε : ℕ → Bool) (t : ℝ) (n : ℕ) : ℝ :=
  if n ≤ k then tent^[k - n] t else chartAux ε t (n - k)

lemma chartVal_mem_BHSet (k : ℕ) (ε : ℕ → Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    chartVal k ε t ∈ BHSet := by
  refine ⟨fun n => ?_, fun n => ?_⟩
  · unfold chartVal
    split_ifs
    · exact tent_iterate_mem_Icc _ ht
    · exact chartAux_mem_Icc ε ht _
  · unfold chartVal
    by_cases h1 : n + 1 ≤ k
    · have h0 : n ≤ k := by omega
      simp only [h1, h0, ↓reduceIte]
      have heq : k - n = (k - (n + 1)) + 1 := by omega
      rw [heq, Function.iterate_succ_apply']
    · by_cases h0 : n ≤ k
      · have hnk : n = k := by omega
        subst hnk
        simp only [h1, le_refl, ↓reduceIte, Nat.add_sub_cancel_left, Nat.sub_self,
          Function.iterate_zero, id_eq, chartAux]
        exact tent_branchBit (ε 0) ht
      · simp only [h1, h0, ↓reduceIte]
        have heq : n + 1 - k = (n - k) + 1 := by omega
        rw [heq, chartAux]
        exact tent_branchBit (ε (n - k)) (chartAux_mem_Icc ε ht (n - k))

/-- Chart map from `(ℕ → Bool) × [0, 1]` to `BH`. -/
def chart (k : ℕ) (ε : ℕ → Bool) (t : Icc (0 : ℝ) 1) : BH :=
  ⟨chartVal k ε t.1, chartVal_mem_BHSet k ε t.2⟩

lemma continuous_chart (k : ℕ) : Continuous (fun p : (ℕ → Bool) × Icc (0 : ℝ) 1 => chart k p.1 p.2) := by
  apply Continuous.subtype_mk
  rw [continuous_pi_iff]
  intro n
  unfold chartVal
  by_cases h : n ≤ k
  · simp only [h, ↓reduceIte]
    have hc : Continuous (tent^[k - n]) := continuous_tent.iterate (k - n)
    exact hc.comp (continuous_subtype_val.comp continuous_snd)
  · simp only [h, ↓reduceIte]
    exact (continuous_chartAux (n - k)).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

lemma chart_coord_self (k : ℕ) (ε : ℕ → Bool) (t : Icc (0 : ℝ) 1) :
    (chart k ε t).1 k = t.1 := by
  simp [chart, chartVal]

lemma chart_coord_add (k : ℕ) (ε : ℕ → Bool) (t : Icc (0 : ℝ) 1) (j : ℕ) :
    (chart k ε t).1 (k + j) = chartAux ε t.1 j := by
  cases j with
  | zero => simp [chart, chartVal, chartAux]
  | succ j =>
    have h : ¬ (k + (j + 1) ≤ k) := by omega
    simp [chart, chartVal, h]

/-- Bit sequence of a point `x ∈ BH` starting at level `k`. -/
def bitsAt (k : ℕ) (x : BH) (j : ℕ) : Bool :=
  decide (1 / 2 < x.1 (k + j + 1))

lemma chart_bitsAt (k : ℕ) (x : BH) :
    chart k (bitsAt k x) ⟨x.1 k, bh_mem_Icc x k⟩ = x := by
  apply Subtype.ext
  funext n
  by_cases h : n ≤ k
  · simp only [chart, chartVal, h, ↓reduceIte]
    exact bh_tent_iterate_of_le x h
  · have haux : ∀ j, chartAux (bitsAt k x) (x.1 k) j = x.1 (k + j) := by
      intro j
      induction j with
      | zero => simp [chartAux]
      | succ j ih =>
        rw [chartAux, ih, bitsAt, show k + j + 1 = k + (j + 1) by omega]
        rw [← bh_tent x (k + (j + 1)), show k + (j + 1) = k + j + 1 by omega]
        simpa [bh_tent] using branchBit_tent (s := x.1 (k + j + 1))
    simp only [chart, chartVal, h, ↓reduceIte]
    rw [haux (n - k), show k + (n - k) = n by omega]

lemma chartAux_mem_Ioo (ε : ℕ → Bool) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (j : ℕ) :
    chartAux ε t j ∈ Ioo (0 : ℝ) 1 := by
  induction j with
  | zero => exact ht
  | succ j ih =>
    rw [chartAux]
    cases ε j
    · have h := branchBit_false_mem_Ioo ih
      exact ⟨h.1, by linarith [h.2]⟩
    · have h := branchBit_true_mem_Ioo ih
      exact ⟨by linarith [h.1], h.2⟩

lemma bitsAt_chart (k : ℕ) (ε : ℕ → Bool) {t : Icc (0 : ℝ) 1} (ht : t.1 ∈ Ioo (0 : ℝ) 1) :
    bitsAt k (chart k ε t) = ε := by
  funext j
  unfold bitsAt
  rw [show k + j + 1 = k + (j + 1) by omega, chart_coord_add, chartAux]
  have hmem := chartAux_mem_Ioo ε ht j
  cases hε : ε j
  · have hlt := (branchBit_false_mem_Ioo hmem).2
    rw [decide_eq_false_iff_not]; linarith
  · have hgt := (branchBit_true_mem_Ioo hmem).1
    rw [decide_eq_true_eq]; exact hgt

/-- `BH` is connected, because the path-connected composant of `bhZero` is dense in `BH`. -/
lemma isConnected_univ_BH : IsConnected (univ : Set BH) := by
  let F : ℕ → Set BH := fun m => range (fun t : Icc (0 : ℝ) 1 => chart m (fun _ => false) t)
  let S : Set BH := ⋃ m : ℕ, F m
  have hzero_mem : ∀ m : ℕ, bhZero ∈ F m := by
    intro m
    refine ⟨⟨0, le_rfl, zero_le_one⟩, ?_⟩
    apply Subtype.ext; funext n
    simp only [chart, chartVal, bhZero]
    split_ifs
    · have h0 : ∀ r, tent^[r] 0 = 0 := by
        intro r; induction r with | zero => rfl | succ r ih => rw [Function.iterate_succ_apply', ih, tent_zero]
      exact h0 _
    · have h0 : ∀ r, chartAux (fun _ => false) 0 r = 0 := by
        intro r; induction r with | zero => rfl | succ r ih => simp [chartAux, branchBit, ih]
      exact h0 _
  have hconnS : IsConnected S := by
    refine ⟨⟨bhZero, mem_iUnion.mpr ⟨0, hzero_mem 0⟩⟩, ?_⟩
    rw [show S = ⋃₀ range F by simp [S]]
    refine isPreconnected_sUnion bhZero (range F) ?_ ?_
    · rintro _ ⟨m, rfl⟩; exact hzero_mem m
    · rintro _ ⟨m, rfl⟩
      have hc : Continuous (fun t : Icc (0 : ℝ) 1 => chart m (fun _ => false) t) :=
        (continuous_chart m).comp (continuous_const.prodMk continuous_id)
      simpa [F, image_univ] using (isPreconnected_univ (α := Icc (0 : ℝ) 1)).image _ hc.continuousOn
  have hdenseS : Dense S := by
    intro x
    rw [mem_closure_iff_nhds]
    intro U hU
    rw [nhds_induced] at hU
    rcases hU with ⟨V, hV, hVU⟩
    rw [nhds_pi, Filter.mem_pi'] at hV
    rcases hV with ⟨I, t, ht, hIt⟩
    let m := I.sup id
    let y : BH := chart m (fun _ => false) ⟨x.1 m, bh_mem_Icc x m⟩
    refine ⟨y, ?_, mem_iUnion.mpr ⟨m, ⟨_, rfl⟩⟩⟩
    apply hVU
    apply hIt
    intro n hn
    have hnm : n ≤ m := Finset.le_sup (f := id) hn
    have hval : y.1 n = x.1 n := by
      simp only [y, chart, chartVal, hnm, ↓reduceIte]
      exact bh_tent_iterate_of_le x hnm
    rw [hval]
    exact mem_of_mem_nhds (ht n)
  rw [← hdenseS.closure_eq]
  exact hconnS.closure

instance : ConnectedSpace BH := connectedSpace_iff_univ.mpr isConnected_univ_BH

/- Section 2: Explicit planar `ℓ¹`-diamond bucket-handle embedding `embedBH : BH → ℝ²` -/

/-- Cumulative XOR (Gray code) of an infinite bit sequence. -/
def cumXor (ε : ℕ → Bool) : ℕ → Bool
  | 0 => ε 0
  | j + 1 => xor (cumXor ε j) (ε (j + 1))

lemma cumXor_injective : Function.Injective cumXor := by
  intro ε₁ ε₂ h
  funext j
  cases j with
  | zero => exact congrFun h 0
  | succ j =>
    have h1 : cumXor ε₁ j = cumXor ε₂ j := congrFun h j
    have h2 : xor (cumXor ε₁ j) (ε₁ (j + 1)) = xor (cumXor ε₂ j) (ε₂ (j + 1)) := congrFun h (j + 1)
    rw [h1] at h2
    cases h0 : cumXor ε₂ j <;> cases h1' : ε₁ (j + 1) <;> cases h2' : ε₂ (j + 1) <;> simp_all

lemma cumXor_zero_prefix (ε : ℕ → Bool) {k : ℕ} (h : ∀ j < k, ε j = false) :
    ∀ j < k, cumXor ε j = false := by
  intro j hj
  induction j with
  | zero => simpa [cumXor] using h 0 hj
  | succ j ih =>
    simp [cumXor, ih (by omega), h (j + 1) hj]

lemma cumXor_first_true (ε : ℕ → Bool) {k : ℕ} (h0 : ∀ j < k, ε j = false) (hk : ε k = true) :
    cumXor ε k = true := by
  cases k with
  | zero => simpa [cumXor] using hk
  | succ k => simp [cumXor, cumXor_zero_prefix ε h0 k (by omega), hk]

/-- Standard middle-thirds Cantor coordinate in `[0, 1]`. -/
def cantorTerm (δ : ℕ → Bool) (j : ℕ) : ℝ :=
  (if δ j then (2 : ℝ) else 0) / (3 : ℝ) ^ (j + 1)

lemma summable_two_div_three_pow : Summable (fun j : ℕ => (2 : ℝ) / (3 : ℝ) ^ (j + 1)) := by
  have h1 : (fun j : ℕ => (2 : ℝ) / (3 : ℝ) ^ (j + 1)) =
      fun j : ℕ => (2 / 3 : ℝ) * ((1 / 3 : ℝ) ^ j) := by
    funext j; rw [pow_succ, one_div_pow]; ring
  rw [h1]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

lemma summable_cantorTerm (δ : ℕ → Bool) : Summable (cantorTerm δ) := by
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) summable_two_div_three_pow
  · unfold cantorTerm; split_ifs <;> positivity
  · unfold cantorTerm; split_ifs
    · exact le_rfl
    · rw [zero_div]; positivity

def cantorVal (δ : ℕ → Bool) : ℝ := ∑' j : ℕ, cantorTerm δ j

lemma tsum_two_div_three_pow : ∑' j : ℕ, (2 : ℝ) / (3 : ℝ) ^ (j + 1) = 1 := by
  have h1 : (fun j : ℕ => (2 : ℝ) / (3 : ℝ) ^ (j + 1)) =
      fun j : ℕ => (2 / 3 : ℝ) * ((1 / 3 : ℝ) ^ j) := by
    funext j; rw [pow_succ, one_div_pow]; ring
  rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

lemma cantorVal_nonneg (δ : ℕ → Bool) : 0 ≤ cantorVal δ :=
  tsum_nonneg fun j => by unfold cantorTerm; split_ifs <;> positivity

lemma cantorVal_le_one (δ : ℕ → Bool) : cantorVal δ ≤ 1 := by
  rw [← tsum_two_div_three_pow]
  refine (summable_cantorTerm δ).tsum_le_tsum (fun j => ?_) summable_two_div_three_pow
  unfold cantorTerm; split_ifs
  · exact le_rfl
  · rw [zero_div]; positivity

lemma cantorVal_split (δ : ℕ → Bool) (m : ℕ) :
    cantorVal δ = (∑ j ∈ Finset.range m, cantorTerm δ j) +
      cantorVal (fun j => δ (m + j)) / (3 : ℝ) ^ m := by
  unfold cantorVal
  rw [← (summable_cantorTerm δ).sum_add_tsum_nat_add m]
  congr 1
  rw [← tsum_div_const]
  congr 1; funext j
  unfold cantorTerm
  rw [show j + m = m + j by omega, show m + j + 1 = (j + 1) + m by omega, pow_add]
  ring

lemma cantorVal_compl (δ : ℕ → Bool) :
    cantorVal (fun j => !δ j) = 1 - cantorVal δ := by
  have hsum : cantorVal (fun j => !δ j) + cantorVal δ = 1 := by
    unfold cantorVal
    rw [← (summable_cantorTerm _).tsum_add (summable_cantorTerm _), ← tsum_two_div_three_pow]
    congr 1; funext j
    unfold cantorTerm
    cases h : δ j <;> simp [h]
  linarith

lemma cantorVal_eq_zero_iff (δ : ℕ → Bool) :
    cantorVal δ = 0 ↔ ∀ j, δ j = false := by
  constructor
  · intro h j
    by_contra hne
    have htrue : δ j = true := by cases hdj : δ j <;> simp_all
    have hpos : 0 < cantorTerm δ j := by simp [cantorTerm, htrue]
    have hle : cantorTerm δ j ≤ cantorVal δ :=
      (summable_cantorTerm δ).le_tsum j (fun i _ => by unfold cantorTerm; split_ifs <;> positivity)
    linarith
  · intro h
    unfold cantorVal
    convert tsum_zero with j
    simp [cantorTerm, h j]

lemma cantorVal_dist_le {δ₁ δ₂ : ℕ → Bool} {m : ℕ} (h : ∀ j < m, δ₁ j = δ₂ j) :
    |cantorVal δ₁ - cantorVal δ₂| ≤ 1 / (3 : ℝ) ^ m := by
  rw [cantorVal_split δ₁ m, cantorVal_split δ₂ m]
  have hsum : ∑ j ∈ Finset.range m, cantorTerm δ₁ j = ∑ j ∈ Finset.range m, cantorTerm δ₂ j := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [cantorTerm, h j (Finset.mem_range.mp hj)]
  rw [hsum, add_sub_add_left_eq_sub, ← sub_div, abs_div,
    abs_of_pos (show (0 : ℝ) < (3 : ℝ) ^ m by positivity)]
  have h1 := cantorVal_nonneg (fun j => δ₁ (m + j))
  have h2 := cantorVal_le_one (fun j => δ₁ (m + j))
  have h3 := cantorVal_nonneg (fun j => δ₂ (m + j))
  have h4 := cantorVal_le_one (fun j => δ₂ (m + j))
  gcongr
  rw [abs_le]; constructor <;> linarith

lemma cantorVal_injective : Function.Injective cantorVal := by
  intro δ₁ δ₂ heq
  by_contra hne
  have hex : ∃ j, δ₁ j ≠ δ₂ j := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  let m := Nat.find hex
  have hm : δ₁ m ≠ δ₂ m := Nat.find_spec hex
  have hlt : ∀ j < m, δ₁ j = δ₂ j := fun j hj => by
    by_contra hne'; exact Nat.find_min hex hj hne'
  have hsplit := heq
  rw [cantorVal_split δ₁ (m + 1), cantorVal_split δ₂ (m + 1),
    Finset.sum_range_succ, Finset.sum_range_succ] at hsplit
  have hsum : ∑ j ∈ Finset.range m, cantorTerm δ₁ j = ∑ j ∈ Finset.range m, cantorTerm δ₂ j :=
    Finset.sum_congr rfl fun j hj => by simp [cantorTerm, hlt j (Finset.mem_range.mp hj)]
  have hdiff : cantorTerm δ₁ m - cantorTerm δ₂ m =
      (cantorVal (fun j => δ₂ (m + 1 + j)) - cantorVal (fun j => δ₁ (m + 1 + j))) /
        (3 : ℝ) ^ (m + 1) := by
    rw [sub_div]; linarith
  have habs_rhs : |(cantorVal (fun j => δ₂ (m + 1 + j)) - cantorVal (fun j => δ₁ (m + 1 + j))) /
      (3 : ℝ) ^ (m + 1)| ≤ 1 / (3 : ℝ) ^ (m + 1) := by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < (3 : ℝ) ^ (m + 1) by positivity)]
    have h1 := cantorVal_nonneg (fun j => δ₁ (m + 1 + j))
    have h2 := cantorVal_le_one (fun j => δ₁ (m + 1 + j))
    have h3 := cantorVal_nonneg (fun j => δ₂ (m + 1 + j))
    have h4 := cantorVal_le_one (fun j => δ₂ (m + 1 + j))
    gcongr; rw [abs_le]; constructor <;> linarith
  have habs_lhs : |cantorTerm δ₁ m - cantorTerm δ₂ m| = 2 / (3 : ℝ) ^ (m + 1) := by
    unfold cantorTerm
    cases h1 : δ₁ m <;> cases h2 : δ₂ m
    · exact absurd (h1.trans h2.symm) hm
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_div, zero_sub, abs_neg,
        abs_of_pos (show (0 : ℝ) < 2 / (3 : ℝ) ^ (m + 1) by positivity)]
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_div, sub_zero,
        abs_of_pos (show (0 : ℝ) < 2 / (3 : ℝ) ^ (m + 1) by positivity)]
    · exact absurd (h1.trans h2.symm) hm
  rw [hdiff] at habs_lhs
  have hpos : (0 : ℝ) < 1 / (3 : ℝ) ^ (m + 1) := by positivity
  have h2eq : 2 / (3 : ℝ) ^ (m + 1) = 2 * (1 / (3 : ℝ) ^ (m + 1)) := by ring
  linarith

lemma cantorVal_bounds_of_first_true {δ : ℕ → Bool} {j0 : ℕ}
    (h0 : ∀ j < j0, δ j = false) (h1 : δ j0 = true) :
    2 / (3 : ℝ) ^ (j0 + 1) ≤ cantorVal δ ∧ cantorVal δ ≤ 1 / (3 : ℝ) ^ j0 := by
  rw [cantorVal_split δ (j0 + 1), Finset.sum_range_succ]
  have hz : ∑ j ∈ Finset.range j0, cantorTerm δ j = 0 :=
    Finset.sum_eq_zero fun j hj => by simp [cantorTerm, h0 j (Finset.mem_range.mp hj)]
  rw [hz, zero_add]
  have ht : cantorTerm δ j0 = 2 / (3 : ℝ) ^ (j0 + 1) := by simp [cantorTerm, h1]
  rw [ht]
  have hn := cantorVal_nonneg (fun j => δ (j0 + 1 + j))
  have hl := cantorVal_le_one (fun j => δ (j0 + 1 + j))
  have hpow : (3 : ℝ) ^ (j0 + 1) = 3 * (3 : ℝ) ^ j0 := by rw [pow_succ]; ring
  constructor
  · have : 0 ≤ cantorVal (fun j => δ (j0 + 1 + j)) / (3 : ℝ) ^ (j0 + 1) := by positivity
    linarith
  · have hdiv : cantorVal (fun j => δ (j0 + 1 + j)) / (3 : ℝ) ^ (j0 + 1) ≤
        1 / (3 : ℝ) ^ (j0 + 1) := by gcongr
    have hsum : 2 / (3 : ℝ) ^ (j0 + 1) + 1 / (3 : ℝ) ^ (j0 + 1) = 1 / (3 : ℝ) ^ j0 := by
      rw [hpow]; field_simp; ring
    linarith

lemma cantorVal_dist_mid_bounds {δ : ℕ → Bool} {j0 : ℕ}
    (h0 : ∀ j < j0, δ j = false) (h1 : δ j0 = true) :
    1 / (6 * (3 : ℝ) ^ (j0 + 1)) ≤ |cantorVal δ - 5 / (2 * (3 : ℝ) ^ (j0 + 1))| ∧
      |cantorVal δ - 5 / (2 * (3 : ℝ) ^ (j0 + 1))| ≤ 1 / (2 * (3 : ℝ) ^ (j0 + 1)) := by
  rw [cantorVal_split δ (j0 + 2), Finset.sum_range_succ, Finset.sum_range_succ]
  have hz : ∑ j ∈ Finset.range j0, cantorTerm δ j = 0 :=
    Finset.sum_eq_zero fun j hj => by simp [cantorTerm, h0 j (Finset.mem_range.mp hj)]
  rw [hz, zero_add]
  have ht0 : cantorTerm δ j0 = 2 / (3 : ℝ) ^ (j0 + 1) := by simp [cantorTerm, h1]
  rw [ht0]
  set r := cantorVal (fun j => δ (j0 + 2 + j))
  have hr0 : 0 ≤ r := cantorVal_nonneg _
  have hr1 : r ≤ 1 := cantorVal_le_one _
  have hpow : (3 : ℝ) ^ (j0 + 2) = 3 * (3 : ℝ) ^ (j0 + 1) := by rw [pow_succ]; ring
  have hp3 : (0 : ℝ) < (3 : ℝ) ^ (j0 + 1) := by positivity
  have hp6 : (0 : ℝ) < 6 * (3 : ℝ) ^ (j0 + 1) := by positivity
  cases h2 : δ (j0 + 1)
  · have ht1 : cantorTerm δ (j0 + 1) = 0 := by simp [cantorTerm, h2]
    rw [ht1, add_zero, hpow]
    have hdiff : 2 / (3 : ℝ) ^ (j0 + 1) + r / (3 * (3 : ℝ) ^ (j0 + 1)) -
        5 / (2 * (3 : ℝ) ^ (j0 + 1)) = -(3 - 2 * r) / (6 * (3 : ℝ) ^ (j0 + 1)) := by
      field_simp; ring
    rw [hdiff, abs_div, abs_neg, abs_of_pos (show 0 < 3 - 2 * r by linarith), abs_of_pos hp6]
    constructor
    · rw [div_le_div_iff_of_pos_right hp6]; linarith
    · rw [div_le_div_iff₀ hp6 (by positivity)]; nlinarith
  · have ht1 : cantorTerm δ (j0 + 1) = 2 / (3 : ℝ) ^ (j0 + 2) := by simp [cantorTerm, h2]
    rw [ht1, hpow]
    have hdiff : 2 / (3 : ℝ) ^ (j0 + 1) + 2 / (3 * (3 : ℝ) ^ (j0 + 1)) +
        r / (3 * (3 : ℝ) ^ (j0 + 1)) - 5 / (2 * (3 : ℝ) ^ (j0 + 1)) =
        (1 + 2 * r) / (6 * (3 : ℝ) ^ (j0 + 1)) := by
      field_simp; ring
    rw [hdiff, abs_div, abs_of_pos (show 0 < 1 + 2 * r by linarith), abs_of_pos hp6]
    constructor
    · rw [div_le_div_iff_of_pos_right hp6]; linarith
    · rw [div_le_div_iff₀ hp6 (by positivity)]; nlinarith

lemma cantorVal_dist_half_bounds (δ : ℕ → Bool) :
    1 / 6 ≤ |cantorVal δ - 1 / 2| ∧ |cantorVal δ - 1 / 2| ≤ 1 / 2 := by
  rw [cantorVal_split δ 1, Finset.sum_range_one]
  set r := cantorVal (fun j => δ (1 + j))
  have hr0 : 0 ≤ r := cantorVal_nonneg _
  have hr1 : r ≤ 1 := cantorVal_le_one _
  cases h0 : δ 0
  · simp only [cantorTerm, h0, Bool.false_eq_true, ↓reduceIte, zero_div, zero_add, pow_one]
    rw [abs_of_neg (by linarith)]
    constructor <;> linarith
  · simp only [cantorTerm, h0, ↓reduceIte, pow_one]
    rw [abs_of_pos (by linarith)]
    constructor <;> linarith

/-- Explicit `ℓ¹`-diamond bucket-handle embedding `BH → ℝ × ℝ`. -/
def embedBH2 (x : BH) : ℝ × ℝ :=
  let ε := bitsAt 0 x
  let c := cantorVal (cumXor ε)
  if h : ∃ j, ε j = true then
    let k := Nat.find h + 1
    let tk : ℝ := 1 / (2 : ℝ) ^ (k + 1)
    let mk : ℝ := 5 / (2 * (3 : ℝ) ^ k)
    if tk ≤ x.1 0 then
      let s := (x.1 0 - tk) / (1 - tk)
      ((1 - s) * c + s / 2, s * |c - 1 / 2|)
    else
      let s := 1 - x.1 0 / tk
      ((1 - s) * c + s * mk, -(s * |c - mk|))
  else
    (x.1 0 / 2, x.1 0 / 2)

/-- Explicit planar embedding `BH → EuclideanSpace ℝ (Fin 2)`. -/
def embedBH (x : BH) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![ (embedBH2 x).1, (embedBH2 x).2 ]

lemma bh_no_half_of_x0_mem_Ioo (x : BH) (hx0 : x.1 0 ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    x.1 (n + 1) ∈ Ioo (0 : ℝ) 1 ∧ x.1 (n + 1) ≠ 1 / 2 := by
  induction n with
  | zero =>
    have ht := bh_tent x 0
    have hmem := bh_mem_Icc x 1
    have hne0 : x.1 1 ≠ 0 := fun h => by rw [h, tent_zero] at ht; linarith [hx0.1]
    have hne1 : x.1 1 ≠ 1 := fun h => by rw [h, tent_one] at ht; linarith [hx0.1]
    have hneh : x.1 1 ≠ 1 / 2 := fun h => by rw [h, tent_half] at ht; linarith [hx0.2]
    exact ⟨⟨lt_of_le_of_ne hmem.1 (Ne.symm hne0), lt_of_le_of_ne hmem.2 hne1⟩, hneh⟩
  | succ n ih =>
    have ht := bh_tent x (n + 1)
    have hmem := bh_mem_Icc x (n + 2)
    have hne0 : x.1 (n + 2) ≠ 0 := fun h => by rw [h, tent_zero] at ht; linarith [ih.1.1]
    have hne1 : x.1 (n + 2) ≠ 1 := fun h => by rw [h, tent_one] at ht; linarith [ih.1.1]
    have hneh : x.1 (n + 2) ≠ 1 / 2 := fun h => by rw [h, tent_half] at ht; linarith [ih.1.2]
    exact ⟨⟨lt_of_le_of_ne hmem.1 (Ne.symm hne0), lt_of_le_of_ne hmem.2 hne1⟩, hneh⟩

lemma bh_after_one (x : BH) {k : ℕ} (hk : x.1 k = 1) :
    x.1 (k + 1) = 1 / 2 ∧ ∀ j, x.1 (k + j + 2) ∈ Ioo (0 : ℝ) 1 ∧ x.1 (k + j + 2) ≠ 1 / 2 := by
  have h1 : x.1 (k + 1) = 1 / 2 := by
    have ht := bh_tent x k
    rw [hk] at ht
    unfold tent at ht
    have habs : |2 * x.1 (k + 1) - 1| = 0 := by linarith
    rw [abs_eq_zero] at habs
    linarith
  refine ⟨h1, fun j => ?_⟩
  induction j with
  | zero =>
    have ht := bh_tent x (k + 1)
    rw [h1] at ht
    have hmem := bh_mem_Icc x (k + 2)
    have hne0 : x.1 (k + 2) ≠ 0 := fun h => by rw [h, tent_zero] at ht; norm_num at ht
    have hne1 : x.1 (k + 2) ≠ 1 := fun h => by rw [h, tent_one] at ht; norm_num at ht
    have hneh : x.1 (k + 2) ≠ 1 / 2 := fun h => by rw [h, tent_half] at ht; norm_num at ht
    exact ⟨⟨lt_of_le_of_ne hmem.1 (Ne.symm hne0), lt_of_le_of_ne hmem.2 hne1⟩, hneh⟩
  | succ j ih =>
    have ht := bh_tent x (k + j + 2)
    have hmem := bh_mem_Icc x (k + (j + 1) + 2)
    rw [show k + (j + 1) + 2 = k + j + 2 + 1 by omega] at hmem ⊢
    have hne0 : x.1 (k + j + 2 + 1) ≠ 0 := fun h => by rw [h, tent_zero] at ht; linarith [ih.1.1]
    have hne1 : x.1 (k + j + 2 + 1) ≠ 1 := fun h => by rw [h, tent_one] at ht; linarith [ih.1.1]
    have hneh : x.1 (k + j + 2 + 1) ≠ 1 / 2 := fun h => by rw [h, tent_half] at ht; linarith [ih.1.2]
    exact ⟨⟨lt_of_le_of_ne hmem.1 (Ne.symm hne0), lt_of_le_of_ne hmem.2 hne1⟩, hneh⟩

lemma bitsAt_zero_eventually_eq {x : BH} {j : ℕ} (hne : x.1 (j + 1) ≠ 1 / 2) :
    ∀ᶠ y : BH in 𝓝 x, bitsAt 0 y j = bitsAt 0 x j := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hopen : IsOpen {y : BH | y.1 (j + 1) < 1 / 2} :=
      isOpen_lt (continuous_bhCoord (j + 1)) continuous_const
    filter_upwards [hopen.mem_nhds hlt] with y hy
    simp only [bitsAt, Nat.zero_add]
    rw [decide_eq_false (by linarith), decide_eq_false (by linarith)]
  · have hopen : IsOpen {y : BH | 1 / 2 < y.1 (j + 1)} :=
      isOpen_lt continuous_const (continuous_bhCoord (j + 1))
    filter_upwards [hopen.mem_nhds hgt] with y hy
    simp only [bitsAt, Nat.zero_add]
    rw [decide_eq_true (by linarith), decide_eq_true (by linarith)]

lemma cantorVal_cumXor_half_formula (w : BH) :
    |cantorVal (cumXor (bitsAt 0 w)) - 1 / 2| =
      1 / 2 - cantorVal (cumXor (fun i => bitsAt 0 w (i + 1))) / 3 := by
  have hcum : ∀ j, cumXor (bitsAt 0 w) (j + 1) =
      xor (bitsAt 0 w 0) (cumXor (fun i => bitsAt 0 w (i + 1)) j) := by
    intro j
    induction j with
    | zero => simp [cumXor]
    | succ j ih =>
      conv_lhs => rw [cumXor]
      rw [ih, cumXor]
      cases bitsAt 0 w 0 <;> cases cumXor (fun i => bitsAt 0 w (i + 1)) j <;>
        cases bitsAt 0 w (j + 2) <;> rfl
  rw [cantorVal_split (cumXor (bitsAt 0 w)) 1, Finset.sum_range_one]
  have htail : (fun j => cumXor (bitsAt 0 w) (1 + j)) =
      if bitsAt 0 w 0 then fun j => !(cumXor (fun i => bitsAt 0 w (i + 1)) j)
      else cumXor (fun i => bitsAt 0 w (i + 1)) := by
    funext j
    rw [Nat.add_comm, hcum j]
    cases bitsAt 0 w 0 <;> simp
  rw [htail]
  have hc0 := cantorVal_nonneg (cumXor (fun i => bitsAt 0 w (i + 1)))
  have hc1 := cantorVal_le_one (cumXor (fun i => bitsAt 0 w (i + 1)))
  cases hw0 : bitsAt 0 w 0
  · simp only [cantorTerm, cumXor, hw0, Bool.false_eq_true, ↓reduceIte, zero_div, zero_add, pow_one]
    rw [abs_of_neg (by linarith)]; ring
  · simp only [cantorTerm, cumXor, hw0, ↓reduceIte, pow_one]
    rw [cantorVal_compl, abs_of_pos (by linarith)]; ring

lemma embedBH2_upper_bound_near_one (z : BH) (hz0 : 1 / 2 < z.1 0) :
    |(embedBH2 z).1 - 1 / 2| ≤ 1 - z.1 0 ∧
      |(embedBH2 z).2 - (|cantorVal (cumXor (bitsAt 0 z)) - 1 / 2|)| ≤ 1 - z.1 0 := by
  have hzle := (bh_mem_Icc z 0).2
  by_cases h1 : ∃ j, bitsAt 0 z j = true
  · set k := Nat.find h1 + 1
    set tk : ℝ := 1 / (2 : ℝ) ^ (k + 1)
    have htk_le : tk ≤ 1 / 4 := by
      have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 1) :=
        calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h2 : tk ≤ z.1 0 := by linarith
    have hemb : embedBH2 z =
        let s := (z.1 0 - tk) / (1 - tk)
        ((1 - s) * cantorVal (cumXor (bitsAt 0 z)) + s / 2,
          s * |cantorVal (cumXor (bitsAt 0 z)) - 1 / 2|) := by
      dsimp only [embedBH2]; rw [dif_pos h1, if_pos h2]
    rw [hemb]
    set s := (z.1 0 - tk) / (1 - tk)
    have h1s : 1 - s = (1 - z.1 0) / (1 - tk) := by
      have : (1 : ℝ) - tk ≠ 0 := by linarith
      dsimp only [s]; field_simp; ring
    have h1s_nonneg : 0 ≤ 1 - s := by rw [h1s]; exact div_nonneg (by linarith) (by linarith)
    have h1s_le : 1 - s ≤ 2 * (1 - z.1 0) := by
      rw [h1s, div_le_iff₀ (by linarith)]; nlinarith
    have hc := cantorVal_dist_half_bounds (cumXor (bitsAt 0 z))
    constructor
    · have : (1 - s) * cantorVal (cumXor (bitsAt 0 z)) + s / 2 - 1 / 2 =
          (1 - s) * (cantorVal (cumXor (bitsAt 0 z)) - 1 / 2) := by ring
      dsimp only
      rw [this, abs_mul, abs_of_nonneg h1s_nonneg]
      nlinarith [hc.2]
    · have : s * |cantorVal (cumXor (bitsAt 0 z)) - 1 / 2| -
          |cantorVal (cumXor (bitsAt 0 z)) - 1 / 2| =
          -(1 - s) * |cantorVal (cumXor (bitsAt 0 z)) - 1 / 2| := by ring
      dsimp only
      rw [this, abs_mul, abs_neg, abs_of_nonneg h1s_nonneg, abs_abs]
      nlinarith [hc.2]
  · have hemb : embedBH2 z = (z.1 0 / 2, z.1 0 / 2) := by
      dsimp only [embedBH2]; rw [dif_neg h1]
    rw [hemb]
    push Not at h1
    have hcz : cantorVal (cumXor (bitsAt 0 z)) = 0 := by
      rw [cantorVal_eq_zero_iff]
      intro j
      exact cumXor_zero_prefix (bitsAt 0 z) (fun i _ => by cases h : bitsAt 0 z i <;> simp_all) j
        (Nat.lt_succ_self j)
    rw [hcz]
    have hrew : z.1 0 / 2 - 1 / 2 = -(1 - z.1 0) / 2 := by ring
    dsimp only
    constructor
    · rw [hrew, abs_div, abs_neg, abs_of_nonneg (by linarith), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    · norm_num
      rw [hrew, abs_div, abs_neg, abs_of_nonneg (by linarith), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith

lemma continuousAt_embedBH2_of_x0_eq_one {x : BH} (hx1 : x.1 0 = 1) :
    ContinuousAt embedBH2 x := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro δ hδ
  have hafter := bh_after_one x hx1
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 1 / (3 : ℝ) ^ (M + 1) < δ / 4 := by
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < δ / 4 by positivity)
      (show (1 / 3 : ℝ) < 1 by norm_num)
    refine ⟨M, ?_⟩
    calc 1 / (3 : ℝ) ^ (M + 1) ≤ 1 / (3 : ℝ) ^ M := by gcongr; norm_num; omega
      _ < δ / 4 := by simpa [one_div_pow, one_div] using hM
  have hbits : ∀ᶠ y : BH in 𝓝 x, ∀ j < M, bitsAt 0 y (j + 1) = bitsAt 0 x (j + 1) := by
    have hfin : ∀ j ∈ Finset.range M, ∀ᶠ y : BH in 𝓝 x, bitsAt 0 y (j + 1) = bitsAt 0 x (j + 1) :=
      fun j _ => bitsAt_zero_eventually_eq (by simpa [Nat.add_assoc] using (hafter.2 j).2)
    filter_upwards [(Filter.eventually_all_finset _).mpr hfin] with y hy j hj
    exact hy j (Finset.mem_range.mpr hj)
  have hclose0 : ∀ᶠ y : BH in 𝓝 x, 1 - min (1 / 4) (δ / 8) < y.1 0 := by
    apply (isOpen_lt continuous_const (continuous_bhCoord 0)).mem_nhds
    show 1 - min (1 / 4 : ℝ) (δ / 8) < x.1 0
    have : 0 < min (1 / 4 : ℝ) (δ / 8) := lt_min (by norm_num) (by positivity)
    linarith
  filter_upwards [hbits, hclose0] with y hybits hy0
  have hux := embedBH2_upper_bound_near_one x (by linarith)
  have huy := embedBH2_upper_bound_near_one y (by linarith [min_le_left (1 / 4 : ℝ) (δ / 8)])
  have h1y : 1 - y.1 0 < δ / 8 := by linarith [min_le_right (1 / 4 : ℝ) (δ / 8)]
  have h1x : 1 - x.1 0 = 0 := by linarith
  have hd1 : |(embedBH2 y).1 - (embedBH2 x).1| < δ := by
    have htri := abs_sub_le (embedBH2 y).1 (1 / 2) (embedBH2 x).1
    rw [abs_sub_comm (1 / 2)] at htri
    linarith [huy.1, hux.1]
  have hagree : ∀ j < M,
      cumXor (fun i => bitsAt 0 y (i + 1)) j = cumXor (fun i => bitsAt 0 x (i + 1)) j := by
    intro j hj
    induction j with
    | zero => simpa [cumXor] using hybits 0 hj
    | succ j ih => simp [cumXor, ih (by omega), hybits (j + 1) hj]
  have habs : |(|cantorVal (cumXor (bitsAt 0 y)) - 1 / 2| -
      |cantorVal (cumXor (bitsAt 0 x)) - 1 / 2|)| ≤ 1 / (3 : ℝ) ^ (M + 1) := by
    rw [cantorVal_cumXor_half_formula y, cantorVal_cumXor_half_formula x]
    rw [show 1 / 2 - cantorVal (cumXor (fun i => bitsAt 0 y (i + 1))) / 3 -
        (1 / 2 - cantorVal (cumXor (fun i => bitsAt 0 x (i + 1))) / 3) =
        -(cantorVal (cumXor (fun i => bitsAt 0 y (i + 1))) -
          cantorVal (cumXor (fun i => bitsAt 0 x (i + 1)))) / 3 by ring]
    rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    calc
      |cantorVal (cumXor (fun i => bitsAt 0 y (i + 1))) -
          cantorVal (cumXor (fun i => bitsAt 0 x (i + 1)))| / 3
        ≤ (1 / (3 : ℝ) ^ M) / 3 := by gcongr; exact cantorVal_dist_le hagree
      _ = 1 / (3 : ℝ) ^ (M + 1) := by rw [pow_succ]; ring
  have hd2 : |(embedBH2 y).2 - (embedBH2 x).2| < δ := by
    have htri1 := abs_sub_le (embedBH2 y).2 |cantorVal (cumXor (bitsAt 0 y)) - 1 / 2| (embedBH2 x).2
    have htri2 := abs_sub_le |cantorVal (cumXor (bitsAt 0 y)) - 1 / 2|
      |cantorVal (cumXor (bitsAt 0 x)) - 1 / 2| (embedBH2 x).2
    rw [abs_sub_comm |cantorVal (cumXor (bitsAt 0 x)) - 1 / 2|] at htri2
    linarith [huy.2, hux.2, habs]
  exact max_lt hd1 hd2

lemma continuousAt_embedBH2_bhZero : ContinuousAt embedBH2 bhZero := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro δ hδ
  have hembed0 : embedBH2 bhZero = (0, 0) := by
    have hno : ¬ ∃ j, bitsAt 0 bhZero j = true := by
      rintro ⟨j, hj⟩; simp [bitsAt, bhZero] at hj; norm_num at hj
    dsimp only [embedBH2]; rw [dif_neg hno]; simp [bhZero]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 4 / (3 : ℝ) ^ N < δ / 2 := by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < δ / 8 by positivity)
      (show (1 / 3 : ℝ) < 1 by norm_num)
    refine ⟨N, ?_⟩
    rw [one_div_pow] at hN
    have h4eq : 4 / (3 : ℝ) ^ N = 4 * (1 / (3 : ℝ) ^ N) := by ring
    linarith
  have h0 : ∀ᶠ y : BH in 𝓝 bhZero, y.1 0 < δ / 4 :=
    (isOpen_lt (continuous_bhCoord 0) continuous_const).mem_nhds (by simp [bhZero]; positivity)
  have hfin : ∀ j ∈ Finset.range N, ∀ᶠ y : BH in 𝓝 bhZero, y.1 (j + 1) < 1 / 2 := fun j _ =>
    (isOpen_lt (continuous_bhCoord (j + 1)) continuous_const).mem_nhds (by simp [bhZero])
  filter_upwards [h0, (Filter.eventually_all_finset _).mpr hfin] with y hy0 hyj
  rw [hembed0]
  have hbits0 : ∀ j < N, bitsAt 0 y j = false := fun j hj => by
    simp only [bitsAt, Nat.zero_add]
    rw [decide_eq_false_iff_not]; linarith [hyj j (Finset.mem_range.mpr hj)]
  have hc_le : cantorVal (cumXor (bitsAt 0 y)) ≤ 1 / (3 : ℝ) ^ N := by
    have h0c := cumXor_zero_prefix _ hbits0
    have hcz : cantorVal (fun _ => false) = 0 := (cantorVal_eq_zero_iff _).mpr fun _ => rfl
    have hd := cantorVal_dist_le (δ₁ := cumXor (bitsAt 0 y)) (δ₂ := fun _ => false) h0c
    rwa [hcz, sub_zero, abs_of_nonneg (cantorVal_nonneg _)] at hd
  have hy0_nn : 0 ≤ y.1 0 := (bh_mem_Icc y 0).1
  have hc_nn : 0 ≤ cantorVal (cumXor (bitsAt 0 y)) := cantorVal_nonneg _
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ N := by positivity
  by_cases h1 : ∃ j, bitsAt 0 y j = true
  · set j0 := Nat.find h1
    set k := j0 + 1
    set tk : ℝ := 1 / (2 : ℝ) ^ (k + 1)
    set mk : ℝ := 5 / (2 * (3 : ℝ) ^ k)
    by_cases h2 : tk ≤ y.1 0
    · have hemb : embedBH2 y =
          let s := (y.1 0 - tk) / (1 - tk)
          ((1 - s) * cantorVal (cumXor (bitsAt 0 y)) + s / 2,
            s * |cantorVal (cumXor (bitsAt 0 y)) - 1 / 2|) := by
        dsimp only [embedBH2]; rw [dif_pos h1, if_pos h2]
      rw [hemb]
      have htk_le : tk ≤ 1 / 4 := by
        have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 1) :=
          calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
            _ ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      set s := (y.1 0 - tk) / (1 - tk)
      have hs_nn : 0 ≤ s := div_nonneg (by linarith) (by linarith)
      have hs_le : s ≤ 2 * y.1 0 := by rw [div_le_iff₀ (by linarith)]; nlinarith [show (0 : ℝ) ≤ tk by positivity]
      have hs_le1 : s ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [(bh_mem_Icc y 0).2])
      have hd1 : |(1 - s) * cantorVal (cumXor (bitsAt 0 y)) + s / 2 - 0| < δ := by
        rw [sub_zero, abs_of_nonneg (by nlinarith)]
        have : 1 / (3 : ℝ) ^ N ≤ 4 / (3 : ℝ) ^ N := by gcongr; norm_num
        nlinarith
      have hd2 : |s * |cantorVal (cumXor (bitsAt 0 y)) - 1 / 2| - 0| < δ := by
        rw [sub_zero, abs_of_nonneg (by positivity)]
        nlinarith [(cantorVal_dist_half_bounds (cumXor (bitsAt 0 y))).2]
      exact max_lt hd1 hd2
    · have hemb : embedBH2 y =
          let s := 1 - y.1 0 / tk
          ((1 - s) * cantorVal (cumXor (bitsAt 0 y)) + s * mk,
            -(s * |cantorVal (cumXor (bitsAt 0 y)) - mk|)) := by
        dsimp only [embedBH2]; rw [dif_pos h1, if_neg h2]
      rw [hemb]
      have hj0_ge : N ≤ j0 := by
        by_contra hlt; push Not at hlt
        exact Bool.false_ne_true ((hbits0 j0 hlt).symm.trans (Nat.find_spec h1))
      set s := 1 - y.1 0 / tk
      have hs_nn : 0 ≤ s := by
        have : y.1 0 / tk ≤ 1 := (div_le_one (by positivity)).mpr (le_of_lt (not_le.mp h2))
        linarith
      have hs_le1 : s ≤ 1 := by
        have : 0 ≤ y.1 0 / tk := div_nonneg hy0_nn (by positivity)
        linarith
      have h3k : (3 : ℝ) ^ N ≤ (3 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
      have hmk_le : mk ≤ 3 / (3 : ℝ) ^ N := by
        calc mk = 5 / (2 * (3 : ℝ) ^ k) := rfl
          _ ≤ 5 / (2 * (3 : ℝ) ^ N) := by gcongr
          _ ≤ 3 / (3 : ℝ) ^ N := by rw [div_le_div_iff₀ (by positivity) h3pos]; nlinarith
      have hd1 : |(1 - s) * cantorVal (cumXor (bitsAt 0 y)) + s * mk - 0| < δ := by
        rw [sub_zero, abs_of_nonneg (by positivity)]
        have : 1 / (3 : ℝ) ^ N + 3 / (3 : ℝ) ^ N = 4 / (3 : ℝ) ^ N := by ring
        nlinarith [show (0 : ℝ) ≤ mk by positivity]
      have hd2 : |-(s * |cantorVal (cumXor (bitsAt 0 y)) - mk|) - 0| < δ := by
        rw [sub_zero, abs_neg, abs_of_nonneg (by positivity)]
        have hcm : |cantorVal (cumXor (bitsAt 0 y)) - mk| ≤ 4 / (3 : ℝ) ^ N := by
          have h34 : 3 / (3 : ℝ) ^ N ≤ 4 / (3 : ℝ) ^ N := by gcongr; norm_num
          have h14 : 1 / (3 : ℝ) ^ N ≤ 4 / (3 : ℝ) ^ N := by gcongr; norm_num
          rw [abs_le]; constructor <;> linarith [show (0 : ℝ) ≤ mk by positivity]
        nlinarith
      exact max_lt hd1 hd2
  · have hemb : embedBH2 y = (y.1 0 / 2, y.1 0 / 2) := by
      dsimp only [embedBH2]; rw [dif_neg h1]
    rw [hemb]
    have hd1 : |y.1 0 / 2 - 0| < δ := by rw [sub_zero, abs_of_nonneg (by linarith)]; linarith
    exact max_lt hd1 hd1

lemma cantorVal_cumXor_mid_formula (k : ℕ) (hk : 0 < k) (w : BH)
    (hw0 : ∀ j < k - 1, bitsAt 0 w j = false) (hw1 : bitsAt 0 w (k - 1) = true) :
    |cantorVal (cumXor (bitsAt 0 w)) - 5 / (2 * (3 : ℝ) ^ k)| =
      1 / (2 * (3 : ℝ) ^ k) -
        cantorVal (cumXor (fun j => bitsAt 0 w (k + 1 + j))) / (3 : ℝ) ^ (k + 1) := by
  have hcum_lt := cumXor_zero_prefix _ hw0
  have hcum_k1 := cumXor_first_true _ hw0 hw1
  have hcum_k : cumXor (bitsAt 0 w) k = !(bitsAt 0 w k) := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk_eq]
    simp [cumXor, hcum_k1, ← hk_eq]
  have hcum_tail : ∀ j, cumXor (bitsAt 0 w) (k + 1 + j) =
      xor (!(bitsAt 0 w k)) (cumXor (fun i => bitsAt 0 w (k + 1 + i)) j) := by
    intro j
    induction j with
    | zero => rw [show k + 1 + 0 = k + 1 by omega]; simp only [cumXor, hcum_k]
    | succ j ih =>
      rw [show k + 1 + (j + 1) = (k + 1 + j) + 1 by omega]
      simp only [cumXor, ih]
      cases bitsAt 0 w k <;> cases cumXor (fun i => bitsAt 0 w (k + 1 + i)) j <;>
        cases bitsAt 0 w (k + 1 + (j + 1)) <;> rfl
  rw [cantorVal_split (cumXor (bitsAt 0 w)) (k + 1), Finset.sum_range_succ,
    show k = (k - 1) + 1 by omega, Finset.sum_range_succ]
  have hsum0 : ∑ j ∈ Finset.range (k - 1), cantorTerm (cumXor (bitsAt 0 w)) j = 0 :=
    Finset.sum_eq_zero fun j hj => by simp [cantorTerm, hcum_lt j (Finset.mem_range.mp hj)]
  rw [hsum0, zero_add]
  have ht1 : cantorTerm (cumXor (bitsAt 0 w)) (k - 1) = 2 / (3 : ℝ) ^ k := by
    simp [cantorTerm, hcum_k1, show k - 1 + 1 = k by omega]
  rw [ht1]
  have htail_fn : (fun j => cumXor (bitsAt 0 w) (k - 1 + 1 + 1 + j)) =
      if bitsAt 0 w k then cumXor (fun i => bitsAt 0 w (k + 1 + i))
      else fun j => !(cumXor (fun i => bitsAt 0 w (k + 1 + i)) j) := by
    funext j
    rw [show k - 1 + 1 + 1 + j = k + 1 + j by omega, hcum_tail j]
    cases bitsAt 0 w k <;> simp
  rw [htail_fn]
  have hpow1 : (3 : ℝ) ^ (k - 1 + 1 + 1) = 3 * (3 : ℝ) ^ k := by
    rw [show k - 1 + 1 + 1 = k + 1 by omega, pow_succ]; ring
  have hpow2 : (3 : ℝ) ^ (k + 1) = 3 * (3 : ℝ) ^ k := by rw [pow_succ]; ring
  set r := cantorVal (cumXor (fun i => bitsAt 0 w (k + 1 + i)))
  have hr0 : 0 ≤ r := cantorVal_nonneg _
  have hr1 : r ≤ 1 := cantorVal_le_one _
  have h3p : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
  have h6p : (0 : ℝ) < 6 * (3 : ℝ) ^ k := by positivity
  cases hwk : bitsAt 0 w k
  · have ht2 : cantorTerm (cumXor (bitsAt 0 w)) k = 2 / (3 * (3 : ℝ) ^ k) := by
      simp [cantorTerm, hcum_k, hwk, hpow2]
    simp only [Bool.false_eq_true, ↓reduceIte, cantorVal_compl, show k - 1 + 1 = k by omega,
      hpow2, ht2]
    have hdiff : 2 / (3 : ℝ) ^ k + 2 / (3 * (3 : ℝ) ^ k) + (1 - r) / (3 * (3 : ℝ) ^ k) -
        5 / (2 * (3 : ℝ) ^ k) = (3 - 2 * r) / (6 * (3 : ℝ) ^ k) := by field_simp; ring
    rw [show 2 / (3 : ℝ) ^ k + 2 / (3 * (3 : ℝ) ^ k) + (1 - r) / (3 * (3 : ℝ) ^ k) -
        5 / (2 * (3 : ℝ) ^ k) = (3 - 2 * r) / (6 * (3 : ℝ) ^ k) from hdiff,
      abs_div, abs_of_pos (show 0 < 3 - 2 * r by linarith), abs_of_pos h6p]
    field_simp; ring
  · have ht2 : cantorTerm (cumXor (bitsAt 0 w)) k = 0 := by
      simp [cantorTerm, hcum_k, hwk]
    simp only [↓reduceIte, show k - 1 + 1 = k by omega, hpow2, ht2, add_zero]
    have hdiff : 2 / (3 : ℝ) ^ k + r / (3 * (3 : ℝ) ^ k) - 5 / (2 * (3 : ℝ) ^ k) =
        -(3 - 2 * r) / (6 * (3 : ℝ) ^ k) := by field_simp; ring
    rw [show 2 / (3 : ℝ) ^ k + r / (3 * (3 : ℝ) ^ k) - 5 / (2 * (3 : ℝ) ^ k) =
        -(3 - 2 * r) / (6 * (3 : ℝ) ^ k) from hdiff,
      abs_div, abs_neg, abs_of_pos (show 0 < 3 - 2 * r by linarith), abs_of_pos h6p]
    field_simp; ring

lemma continuousAt_embedBH2_of_x0_eq_zero_ne {x : BH} (hx0 : x.1 0 = 0) (hne : x ≠ bhZero) :
    ContinuousAt embedBH2 x := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro δ hδ
  have hall0 : ∃ n, x.1 n ≠ 0 := by
    by_contra h; push Not at h; exact hne (Subtype.ext (funext h))
  let k := Nat.find hall0
  have hk_ne : x.1 k ≠ 0 := Nat.find_spec hall0
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 => hk_ne (by rwa [h0])
  have hk_lt : ∀ m < k, x.1 m = 0 := fun m hm => by
    by_contra h; exact Nat.find_min hall0 hm h
  have hxk1 : x.1 k = 1 := by
    have ht := bh_tent x (k - 1)
    rw [show k - 1 + 1 = k by omega, hk_lt (k - 1) (by omega)] at ht
    rcases le_total (x.1 k) (1 / 2) with h | h
    · rw [tent_eq_two_mul h] at ht; exfalso; exact hk_ne (by linarith)
    · rw [tent_eq_two_sub h] at ht; linarith
  have hafter := bh_after_one x hxk1
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 1 / (3 : ℝ) ^ (k + M) < δ / 4 := by
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < δ / 4 by positivity)
      (show (1 / 3 : ℝ) < 1 by norm_num)
    refine ⟨M, ?_⟩
    calc 1 / (3 : ℝ) ^ (k + M) ≤ 1 / (3 : ℝ) ^ M := by gcongr; norm_num; omega
      _ < δ / 4 := by simpa [one_div_pow, one_div] using hM
  set tk : ℝ := 1 / (2 : ℝ) ^ (k + 1)
  set mk : ℝ := 5 / (2 * (3 : ℝ) ^ k)
  have htk_pos : 0 < tk := by positivity
  have hlt_bits : ∀ j ∈ Finset.range (k - 1), ∀ᶠ y : BH in 𝓝 x, bitsAt 0 y j = false := by
    intro j hj
    have hne' : x.1 (j + 1) ≠ 1 / 2 := by rw [hk_lt (j + 1) (by simp at hj; omega)]; norm_num
    filter_upwards [bitsAt_zero_eventually_eq hne'] with y hy
    rw [hy]; simp only [bitsAt, Nat.zero_add]
    rw [decide_eq_false_iff_not, hk_lt (j + 1) (by simp at hj; omega)]; norm_num
  have hkt : ∀ᶠ y : BH in 𝓝 x, bitsAt 0 y (k - 1) = true := by
    have hne' : x.1 (k - 1 + 1) ≠ 1 / 2 := by rw [show k - 1 + 1 = k by omega, hxk1]; norm_num
    filter_upwards [bitsAt_zero_eventually_eq hne'] with y hy
    rw [hy]; simp only [bitsAt, Nat.zero_add]
    rw [decide_eq_true_eq, show k - 1 + 1 = k by omega, hxk1]; norm_num
  have htail : ∀ j ∈ Finset.range M,
      ∀ᶠ y : BH in 𝓝 x, bitsAt 0 y (k + 1 + j) = bitsAt 0 x (k + 1 + j) := fun j _ =>
    bitsAt_zero_eventually_eq (by rw [show k + 1 + j + 1 = k + j + 2 by omega]; exact (hafter.2 j).2)
  have h0 : ∀ᶠ y : BH in 𝓝 x, y.1 0 < min tk (tk * δ / 4) := by
    apply (isOpen_lt (continuous_bhCoord 0) continuous_const).mem_nhds
    show x.1 0 < min tk (tk * δ / 4)
    rw [hx0]; exact lt_min htk_pos (by positivity)
  have hlower_form : ∀ w : BH,
      (∀ j < k - 1, bitsAt 0 w j = false) → bitsAt 0 w (k - 1) = true → w.1 0 < tk →
      embedBH2 w =
        ((w.1 0 / tk) * cantorVal (cumXor (bitsAt 0 w)) + (1 - w.1 0 / tk) * mk,
          -((1 - w.1 0 / tk) * |cantorVal (cumXor (bitsAt 0 w)) - mk|)) := by
    intro w hw0 hw1 hwlt
    have hex : ∃ j, bitsAt 0 w j = true := ⟨k - 1, hw1⟩
    have hfind : Nat.find hex = k - 1 := by
      apply le_antisymm (Nat.find_min' hex hw1)
      by_contra hlt; push Not at hlt
      exact Bool.false_ne_true ((hw0 _ hlt).symm.trans (Nat.find_spec hex))
    dsimp only [embedBH2]
    rw [dif_pos hex]
    simp only [hfind, show k - 1 + 1 = k by omega]
    rw [if_neg (not_le.mpr hwlt)]
    exact Prod.ext (by ring) rfl
  have hx0_lt : ∀ j < k - 1, bitsAt 0 x j = false := fun j hj => by
    simp only [bitsAt, Nat.zero_add]; rw [decide_eq_false_iff_not, hk_lt (j + 1) (by omega)]; norm_num
  have hx0_t : bitsAt 0 x (k - 1) = true := by
    simp only [bitsAt, Nat.zero_add]; rw [decide_eq_true_eq, show k - 1 + 1 = k by omega, hxk1]; norm_num
  have hnhds : ∀ᶠ y : BH in 𝓝 x, dist (embedBH2 y) (embedBH2 x) < δ := by
    filter_upwards [(Filter.eventually_all_finset _).mpr hlt_bits, hkt,
      (Filter.eventually_all_finset _).mpr htail, h0] with y hy0' hy1 hytail' hylt
    have hy0 : ∀ j < k - 1, bitsAt 0 y j = false := fun j hj => hy0' j (Finset.mem_range.mpr hj)
    have hytail : ∀ j < M, bitsAt 0 y (k + 1 + j) = bitsAt 0 x (k + 1 + j) :=
      fun j hj => hytail' j (Finset.mem_range.mpr hj)
    have hylt_tk : y.1 0 < tk := lt_of_lt_of_le hylt (min_le_left _ _)
    have hylt_d : y.1 0 < tk * δ / 4 := lt_of_lt_of_le hylt (min_le_right _ _)
    rw [hlower_form y hy0 hy1 hylt_tk, hlower_form x hx0_lt hx0_t (by rw [hx0]; exact htk_pos)]
    simp only [hx0, zero_div, zero_mul, sub_zero, zero_add, one_mul]
    have hcm_bound : |cantorVal (cumXor (bitsAt 0 y)) - mk| ≤ 1 := by
      have h1 := cantorVal_nonneg (cumXor (bitsAt 0 y))
      have h2 := cantorVal_le_one (cumXor (bitsAt 0 y))
      have h3 : (0 : ℝ) ≤ mk := by positivity
      have h4 : mk ≤ 5 / 6 := by
        unfold mk
        have h3k : (3 : ℝ) ≤ (3 : ℝ) ^ k :=
          calc (3 : ℝ) = (3 : ℝ) ^ 1 := by norm_num
            _ ≤ (3 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      rw [abs_le]; constructor <;> linarith
    have hy0_nn : 0 ≤ y.1 0 := (bh_mem_Icc y 0).1
    have hdiv_lt : y.1 0 / tk < δ / 4 := (div_lt_iff₀ htk_pos).mpr (by linarith)
    have hmul_le : (y.1 0 / tk) * |cantorVal (cumXor (bitsAt 0 y)) - mk| ≤ y.1 0 / tk :=
      mul_le_of_le_one_right (div_nonneg hy0_nn (le_of_lt htk_pos)) hcm_bound
    have hd1 : |(y.1 0 / tk) * cantorVal (cumXor (bitsAt 0 y)) + (1 - y.1 0 / tk) * mk - mk| < δ := by
      rw [show (y.1 0 / tk) * cantorVal (cumXor (bitsAt 0 y)) + (1 - y.1 0 / tk) * mk - mk =
        (y.1 0 / tk) * (cantorVal (cumXor (bitsAt 0 y)) - mk) by ring,
        abs_mul, abs_of_nonneg (div_nonneg hy0_nn (le_of_lt htk_pos))]
      linarith
    have hagree : ∀ j < M,
        cumXor (fun i => bitsAt 0 y (k + 1 + i)) j = cumXor (fun i => bitsAt 0 x (k + 1 + i)) j := by
      intro j hj
      induction j with
      | zero => simpa [cumXor] using hytail 0 hj
      | succ j ih => simp [cumXor, ih (by omega), hytail (j + 1) hj]
    have hrad_diff : |(|cantorVal (cumXor (bitsAt 0 y)) - mk| -
        |cantorVal (cumXor (bitsAt 0 x)) - mk|)| ≤ 1 / (3 : ℝ) ^ (k + M) := by
      rw [cantorVal_cumXor_mid_formula k hk_pos y hy0 hy1,
        cantorVal_cumXor_mid_formula k hk_pos x hx0_lt hx0_t]
      rw [show 1 / (2 * (3 : ℝ) ^ k) -
          cantorVal (cumXor (fun j => bitsAt 0 y (k + 1 + j))) / (3 : ℝ) ^ (k + 1) -
          (1 / (2 * (3 : ℝ) ^ k) -
          cantorVal (cumXor (fun j => bitsAt 0 x (k + 1 + j))) / (3 : ℝ) ^ (k + 1)) =
          -(cantorVal (cumXor (fun j => bitsAt 0 y (k + 1 + j))) -
            cantorVal (cumXor (fun j => bitsAt 0 x (k + 1 + j)))) / (3 : ℝ) ^ (k + 1) by ring]
      rw [abs_div, abs_neg, abs_of_pos (show (0 : ℝ) < (3 : ℝ) ^ (k + 1) by positivity)]
      calc
        |cantorVal (cumXor (fun j => bitsAt 0 y (k + 1 + j))) -
            cantorVal (cumXor (fun j => bitsAt 0 x (k + 1 + j)))| / (3 : ℝ) ^ (k + 1)
          ≤ (1 / (3 : ℝ) ^ M) / (3 : ℝ) ^ (k + 1) := by gcongr; exact cantorVal_dist_le hagree
        _ ≤ 1 / (3 : ℝ) ^ (k + M) := by
          rw [div_div, ← pow_add]
          exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    have hd2 : |-((1 - y.1 0 / tk) * |cantorVal (cumXor (bitsAt 0 y)) - mk|) -
        (-(|cantorVal (cumXor (bitsAt 0 x)) - mk|))| < δ := by
      have hrew : -((1 - y.1 0 / tk) * |cantorVal (cumXor (bitsAt 0 y)) - mk|) -
          (-(|cantorVal (cumXor (bitsAt 0 x)) - mk|)) =
          (y.1 0 / tk) * |cantorVal (cumXor (bitsAt 0 y)) - mk| -
          (|cantorVal (cumXor (bitsAt 0 y)) - mk| - |cantorVal (cumXor (bitsAt 0 x)) - mk|) := by
        ring
      rw [hrew]
      calc |(y.1 0 / tk) * |cantorVal (cumXor (bitsAt 0 y)) - mk| -
            (|cantorVal (cumXor (bitsAt 0 y)) - mk| - |cantorVal (cumXor (bitsAt 0 x)) - mk|)|
        ≤ |(y.1 0 / tk) * (|cantorVal (cumXor (bitsAt 0 y)) - mk|)| +
          |(|cantorVal (cumXor (bitsAt 0 y)) - mk| - |cantorVal (cumXor (bitsAt 0 x)) - mk|)| :=
            abs_sub _ _
        _ = (y.1 0 / tk) * |cantorVal (cumXor (bitsAt 0 y)) - mk| +
            |(|cantorVal (cumXor (bitsAt 0 y)) - mk| - |cantorVal (cumXor (bitsAt 0 x)) - mk|)| := by
            rw [abs_mul, abs_of_nonneg (div_nonneg hy0_nn (le_of_lt htk_pos)), abs_abs]
        _ < δ := by linarith
    exact max_lt hd1 hd2
  exact hnhds

lemma continuousAt_embedBH2_of_x0_mem_Ioo {x : BH} (hx0 : x.1 0 ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt embedBH2 x := by
  have hnohalf := bh_no_half_of_x0_mem_Ioo x hx0
  by_cases hex : ∃ j, bitsAt 0 x j = true
  · let j0 := Nat.find hex
    have hj0_t : bitsAt 0 x j0 = true := Nat.find_spec hex
    have hj0_f : ∀ j < j0, bitsAt 0 x j = false := fun j hj => by
      by_contra h; exact Nat.find_min hex hj (by cases hj' : bitsAt 0 x j <;> simp_all)
    set k := j0 + 1
    set tk : ℝ := 1 / (2 : ℝ) ^ (k + 1)
    set mk : ℝ := 5 / (2 * (3 : ℝ) ^ k)
    have htk_pos : 0 < tk := by positivity
    let F : ℝ × ℝ → ℝ × ℝ := fun p =>
      if tk ≤ p.2 then
        let s := (p.2 - tk) / (1 - tk)
        ((1 - s) * p.1 + s / 2, s * |p.1 - 1 / 2|)
      else
        let s := 1 - p.2 / tk
        ((1 - s) * p.1 + s * mk, -(s * |p.1 - mk|))
    have hF_cont : Continuous F := by
      apply Continuous.if_le _ _ continuous_const continuous_snd
      · intro p hp
        have hpt : p.2 = tk := hp.symm
        simp [hpt, show tk ≠ 0 from ne_of_gt htk_pos]
      · refine Continuous.prodMk ?_ ?_ <;> fun_prop
      · refine Continuous.prodMk ?_ ?_ <;> fun_prop
    have hc_cont : ContinuousAt (fun y : BH => cantorVal (cumXor (bitsAt 0 y))) x := by
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨M, hM⟩ : ∃ M : ℕ, 1 / (3 : ℝ) ^ M < ε := by
        obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε (show (1 / 3 : ℝ) < 1 by norm_num)
        exact ⟨M, by simpa [one_div_pow, one_div] using hM⟩
      have hfin : ∀ j ∈ Finset.range M, ∀ᶠ y : BH in 𝓝 x, bitsAt 0 y j = bitsAt 0 x j :=
        fun j _ => bitsAt_zero_eventually_eq (hnohalf j).2
      filter_upwards [(Filter.eventually_all_finset _).mpr hfin] with y hy
      have hagree : ∀ j < M, cumXor (bitsAt 0 y) j = cumXor (bitsAt 0 x) j := by
        intro j hj
        induction j with
        | zero => simpa [cumXor] using hy 0 (Finset.mem_range.mpr hj)
        | succ j ih => simp [cumXor, ih (by omega), hy (j + 1) (Finset.mem_range.mpr hj)]
      exact lt_of_le_of_lt (cantorVal_dist_le hagree) hM
    have hcomp : ContinuousAt (fun y : BH => F (cantorVal (cumXor (bitsAt 0 y)), y.1 0)) x :=
      hF_cont.continuousAt.comp (hc_cont.prodMk (continuous_bhCoord 0).continuousAt)
    have heq_ev : (fun y : BH => embedBH2 y) =ᶠ[𝓝 x]
        (fun y : BH => F (cantorVal (cumXor (bitsAt 0 y)), y.1 0)) := by
      have hfin : ∀ j ∈ Finset.range (j0 + 1), ∀ᶠ y : BH in 𝓝 x, bitsAt 0 y j = bitsAt 0 x j :=
        fun j _ => bitsAt_zero_eventually_eq (hnohalf j).2
      filter_upwards [(Filter.eventually_all_finset _).mpr hfin] with y hy
      have hex_y : ∃ j, bitsAt 0 y j = true :=
        ⟨j0, by rw [hy j0 (Finset.mem_range.mpr (Nat.lt_succ_self j0)), hj0_t]⟩
      have hfind_y : Nat.find hex_y = j0 := by
        apply le_antisymm (Nat.find_min' hex_y
          (by rw [hy j0 (Finset.mem_range.mpr (Nat.lt_succ_self j0)), hj0_t]))
        by_contra hlt; push Not at hlt
        have hspec := Nat.find_spec hex_y
        rw [hy _ (Finset.mem_range.mpr (by omega)), hj0_f _ hlt] at hspec
        exact Bool.false_ne_true hspec
      dsimp only [embedBH2, F, k, tk, mk]
      rw [dif_pos hex_y]
      simp only [hfind_y]
    exact hcomp.congr heq_ev.symm
  · rw [ContinuousAt, Metric.tendsto_nhds]
    intro δ hδ
    push Not at hex
    have hex_f : ∀ j, bitsAt 0 x j = false := fun j => by cases h : bitsAt 0 x j <;> simp_all
    have hx_emb : embedBH2 x = (x.1 0 / 2, x.1 0 / 2) := by
      have hno : ¬ ∃ j, bitsAt 0 x j = true := by push Not; exact hex
      simp [embedBH2, hno]
    obtain ⟨N, hN1, hN2, hN3⟩ :
        ∃ N : ℕ, 1 / (2 : ℝ) ^ (N + 1) < x.1 0 / 2 ∧
          1 / (2 : ℝ) ^ (N + 1) < δ / 8 ∧ 1 / (3 : ℝ) ^ N < δ / 4 := by
      obtain ⟨N₁, h1⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < min (x.1 0 / 2) (δ / 8) by
        exact lt_min (by linarith [hx0.1]) (by positivity)) (show (1 / 2 : ℝ) < 1 by norm_num)
      obtain ⟨N₂, h2⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < δ / 4 by positivity)
        (show (1 / 3 : ℝ) < 1 by norm_num)
      refine ⟨max N₁ N₂, ?_, ?_, ?_⟩
      · have hle : 1 / (2 : ℝ) ^ (max N₁ N₂ + 1) ≤ (1 / 2 : ℝ) ^ N₁ := by
          rw [one_div_pow]; gcongr; norm_num; omega
        exact lt_of_le_of_lt hle (lt_of_lt_of_le h1 (min_le_left _ _))
      · have hle : 1 / (2 : ℝ) ^ (max N₁ N₂ + 1) ≤ (1 / 2 : ℝ) ^ N₁ := by
          rw [one_div_pow]; gcongr; norm_num; omega
        exact lt_of_le_of_lt hle (lt_of_lt_of_le h1 (min_le_right _ _))
      · have hle : 1 / (3 : ℝ) ^ (max N₁ N₂) ≤ (1 / 3 : ℝ) ^ N₂ := by
          rw [one_div_pow]; gcongr; norm_num; omega
        exact lt_of_le_of_lt hle h2
    have hfin : ∀ j ∈ Finset.range N, ∀ᶠ y : BH in 𝓝 x, bitsAt 0 y j = false := fun j _ => by
      filter_upwards [bitsAt_zero_eventually_eq (hnohalf j).2] with y hy
      rw [hy, hex_f j]
    have hclose0 : ∀ᶠ y : BH in 𝓝 x, |y.1 0 - x.1 0| < min (x.1 0 / 2) (δ / 4) := by
      have hc0 : ContinuousAt (fun y : BH => y.1 0) x := (continuous_bhCoord 0).continuousAt
      have ht := (Metric.tendsto_nhds.mp hc0)
        (min (x.1 0 / 2) (δ / 4)) (lt_min (by linarith [hx0.1]) (by positivity))
      simpa [Real.dist_eq] using ht
    filter_upwards [(Filter.eventually_all_finset _).mpr hfin, hclose0] with y hybits hy0
    rw [hx_emb]
    have hy_diff1 : |y.1 0 - x.1 0| < x.1 0 / 2 := lt_of_lt_of_le hy0 (min_le_left _ _)
    have hy_diff2 : |y.1 0 - x.1 0| < δ / 4 := lt_of_lt_of_le hy0 (min_le_right _ _)
    have hy_gt : x.1 0 / 2 < y.1 0 := by linarith [(abs_lt.mp hy_diff1).1]
    have hbits0 : ∀ j < N, bitsAt 0 y j = false := fun j hj => hybits j (Finset.mem_range.mpr hj)
    have hc_le : cantorVal (cumXor (bitsAt 0 y)) ≤ 1 / (3 : ℝ) ^ N := by
      have h0c := cumXor_zero_prefix _ hbits0
      have hcz : cantorVal (fun _ => false) = 0 := (cantorVal_eq_zero_iff _).mpr fun _ => rfl
      have hd := cantorVal_dist_le (δ₁ := cumXor (bitsAt 0 y)) (δ₂ := fun _ => false) h0c
      rwa [hcz, sub_zero, abs_of_nonneg (cantorVal_nonneg _)] at hd
    have hc_nn : 0 ≤ cantorVal (cumXor (bitsAt 0 y)) := cantorVal_nonneg _
    by_cases h1 : ∃ j, bitsAt 0 y j = true
    · set k := Nat.find h1 + 1
      have hk_ge : N + 1 ≤ k := by
        by_contra hlt; push Not at hlt
        exact Bool.false_ne_true ((hbits0 (Nat.find h1) (by omega)).symm.trans (Nat.find_spec h1))
      set tk : ℝ := 1 / (2 : ℝ) ^ (k + 1)
      have htk_nn : 0 ≤ tk := by positivity
      have htk_le : tk ≤ 1 / (2 : ℝ) ^ (N + 1) :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
      have h2 : tk ≤ y.1 0 := by linarith
      have hemb : embedBH2 y =
          let s := (y.1 0 - tk) / (1 - tk)
          ((1 - s) * cantorVal (cumXor (bitsAt 0 y)) + s / 2,
            s * |cantorVal (cumXor (bitsAt 0 y)) - 1 / 2|) := by
        dsimp only [embedBH2]; rw [dif_pos h1, if_pos h2]
      rw [hemb]
      have htk_half : tk ≤ 1 / 4 := by
        have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 1) :=
          calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
            _ ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      set s := (y.1 0 - tk) / (1 - tk)
      have hs_nn : 0 ≤ s := div_nonneg (by linarith) (by linarith)
      have hs_le1 : s ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [(bh_mem_Icc y 0).2])
      have hs_diff : |s - y.1 0| ≤ 2 * tk := by
        have : s - y.1 0 = -(tk * (1 - y.1 0)) / (1 - tk) := by
          have : (1 : ℝ) - tk ≠ 0 := by linarith
          dsimp only [s]; field_simp; ring
        rw [this, abs_div, abs_neg, abs_of_nonneg (by nlinarith [(bh_mem_Icc y 0).2]),
          abs_of_pos (show 0 < 1 - tk by linarith), div_le_iff₀ (by linarith)]
        nlinarith [(bh_mem_Icc y 0).1, (bh_mem_Icc y 0).2]
      have hhalf_eq : |cantorVal (cumXor (bitsAt 0 y)) - 1 / 2| =
          1 / 2 - cantorVal (cumXor (bitsAt 0 y)) := by
        have hNpos : 1 ≤ N := by
          by_contra h0; push Not at h0
          have : N = 0 := by omega
          subst this; norm_num at hN1; linarith [hx0.2]
        have h3 : 1 / (3 : ℝ) ^ N ≤ 1 / 3 :=
          one_div_le_one_div_of_le (by norm_num)
            (calc (3 : ℝ) = 3 ^ 1 := by norm_num
              _ ≤ (3 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hNpos)
        rw [abs_of_neg (by linarith)]; ring
      have hd1 : |(1 - s) * cantorVal (cumXor (bitsAt 0 y)) + s / 2 - x.1 0 / 2| < δ := by
        have hrew : (1 - s) * cantorVal (cumXor (bitsAt 0 y)) + s / 2 - x.1 0 / 2 =
            (1 - s) * cantorVal (cumXor (bitsAt 0 y)) + (s - y.1 0) / 2 + (y.1 0 - x.1 0) / 2 := by ring
        rw [hrew]
        calc |(1 - s) * cantorVal (cumXor (bitsAt 0 y)) + (s - y.1 0) / 2 + (y.1 0 - x.1 0) / 2|
          ≤ |(1 - s) * cantorVal (cumXor (bitsAt 0 y))| + |(s - y.1 0) / 2| + |(y.1 0 - x.1 0) / 2| :=
            le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
          _ ≤ 1 / (3 : ℝ) ^ N + tk + |y.1 0 - x.1 0| / 2 := by
            rw [abs_of_nonneg (by nlinarith), abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            nlinarith
          _ < δ := by linarith
      have hd2 : |s * |cantorVal (cumXor (bitsAt 0 y)) - 1 / 2| - x.1 0 / 2| < δ := by
        rw [hhalf_eq]
        have hrew : s * (1 / 2 - cantorVal (cumXor (bitsAt 0 y))) - x.1 0 / 2 =
            -(s * cantorVal (cumXor (bitsAt 0 y))) + (s - y.1 0) / 2 + (y.1 0 - x.1 0) / 2 := by ring
        rw [hrew]
        calc |-(s * cantorVal (cumXor (bitsAt 0 y))) + (s - y.1 0) / 2 + (y.1 0 - x.1 0) / 2|
          ≤ |-(s * cantorVal (cumXor (bitsAt 0 y)))| + |(s - y.1 0) / 2| + |(y.1 0 - x.1 0) / 2| :=
            le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
          _ ≤ 1 / (3 : ℝ) ^ N + tk + |y.1 0 - x.1 0| / 2 := by
            rw [abs_neg, abs_of_nonneg (by nlinarith), abs_div, abs_div,
              abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            nlinarith
          _ < δ := by linarith
      exact max_lt hd1 hd2
    · have hemb : embedBH2 y = (y.1 0 / 2, y.1 0 / 2) := by
        dsimp only [embedBH2]; rw [dif_neg h1]
      rw [hemb]
      have hd : |y.1 0 / 2 - x.1 0 / 2| < δ := by
        rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      exact max_lt hd hd

lemma continuous_embedBH2 : Continuous embedBH2 := by
  rw [continuous_iff_continuousAt]
  intro x
  have hx0_mem := bh_mem_Icc x 0
  by_cases hx1 : x.1 0 = 1
  · exact continuousAt_embedBH2_of_x0_eq_one hx1
  · by_cases hx0 : x.1 0 = 0
    · by_cases hzero : x = bhZero
      · subst hzero; exact continuousAt_embedBH2_bhZero
      · exact continuousAt_embedBH2_of_x0_eq_zero_ne hx0 hzero
    · exact continuousAt_embedBH2_of_x0_mem_Ioo
        ⟨lt_of_le_of_ne hx0_mem.1 (Ne.symm hx0), lt_of_le_of_ne hx0_mem.2 hx1⟩

lemma embedBH2_upper_char (z : BH) (hzpos : 0 < (embedBH2 z).2) :
    let c := cantorVal (cumXor (bitsAt 0 z))
    let R := |c - 1 / 2|
    |(embedBH2 z).1 - 1 / 2| + (embedBH2 z).2 = R ∧
    0 < R ∧
    ((embedBH2 z).1 = 1 / 2 → z.1 0 = 1) ∧
    ((embedBH2 z).1 ≠ 1 / 2 →
      ((embedBH2 z).1 < 1 / 2 ↔ c < 1 / 2) ∧
      (embedBH2 z).2 / R =
        if h : ∃ j, bitsAt 0 z j = true then
          let k := Nat.find h + 1
          let tk : ℝ := 1 / (2 : ℝ) ^ (k + 1)
          (z.1 0 - tk) / (1 - tk)
        else z.1 0) := by
  by_cases h1z : ∃ j, bitsAt 0 z j = true
  · set k := Nat.find h1z + 1
    set tk : ℝ := 1 / (2 : ℝ) ^ (k + 1)
    set mk : ℝ := 5 / (2 * (3 : ℝ) ^ k)
    by_cases h2z : tk ≤ z.1 0
    · have hemb : embedBH2 z =
          let s := (z.1 0 - tk) / (1 - tk)
          ((1 - s) * cantorVal (cumXor (bitsAt 0 z)) + s / 2,
            s * |cantorVal (cumXor (bitsAt 0 z)) - 1 / 2|) := by
        dsimp only [embedBH2]; rw [dif_pos h1z, if_pos h2z]
      rw [hemb] at hzpos ⊢
      have htk_lt1 : tk < 1 := (div_lt_one (by positivity)).mpr (one_lt_pow₀ (by norm_num) (by omega))
      set s := (z.1 0 - tk) / (1 - tk)
      have hs_le1 : s ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [(bh_mem_Icc z 0).2])
      set c := cantorVal (cumXor (bitsAt 0 z))
      have hRpos : 0 < |c - 1 / 2| := lt_of_lt_of_le (by norm_num) (cantorVal_dist_half_bounds _).1
      dsimp only
      refine ⟨?_, hRpos, ?_, ?_⟩
      · have : (1 - s) * c + s / 2 - 1 / 2 = (1 - s) * (c - 1 / 2) := by ring
        rw [this, abs_mul, abs_of_nonneg (by linarith)]; ring
      · intro hhalf
        have : (1 - s) * (c - 1 / 2) = 0 := by linarith
        have h1s0 : 1 - s = 0 := (mul_eq_zero.mp this).resolve_right (abs_pos.mp hRpos)
        have hs1 : s = 1 := by linarith
        have := (div_eq_one_iff_eq (show (1 : ℝ) - tk ≠ 0 by linarith)).mp hs1
        linarith
      · intro hne
        have h1s_pos : 0 < 1 - s := by
          refine lt_of_le_of_ne (by linarith) fun h0 => hne ?_
          have : s = 1 := by linarith
          rw [this]; ring
        refine ⟨?_, ?_⟩
        · have : (1 - s) * c + s / 2 - 1 / 2 = (1 - s) * (c - 1 / 2) := by ring
          constructor <;> intro hlt <;> nlinarith
        · rw [dif_pos h1z]
          exact mul_div_cancel_right₀ s (ne_of_gt hRpos)
    · exfalso
      have hemb : embedBH2 z =
          let s := 1 - z.1 0 / tk
          ((1 - s) * cantorVal (cumXor (bitsAt 0 z)) + s * mk,
            -(s * |cantorVal (cumXor (bitsAt 0 z)) - mk|)) := by
        dsimp only [embedBH2]; rw [dif_pos h1z, if_neg h2z]
      rw [hemb] at hzpos
      set s := 1 - z.1 0 / tk
      have hs_nn : 0 ≤ s := by
        have : z.1 0 / tk ≤ 1 := (div_le_one (by positivity)).mpr (le_of_lt (not_le.mp h2z))
        linarith
      have : 0 ≤ s * |cantorVal (cumXor (bitsAt 0 z)) - mk| := by positivity
      dsimp only at hzpos
      linarith
  · have hemb : embedBH2 z = (z.1 0 / 2, z.1 0 / 2) := by
      dsimp only [embedBH2]; rw [dif_neg h1z]
    rw [hemb] at hzpos ⊢
    have h1z' : ∀ j, bitsAt 0 z j = false := by
      intro j; by_contra h; exact h1z ⟨j, by cases hb : bitsAt 0 z j <;> simp_all⟩
    have hcz : cantorVal (cumXor (bitsAt 0 z)) = 0 :=
      (cantorVal_eq_zero_iff _).mpr fun j => cumXor_zero_prefix _ (fun i _ => h1z' i) j (Nat.lt_succ_self j)
    have hR : |cantorVal (cumXor (bitsAt 0 z)) - 1 / 2| = 1 / 2 := by rw [hcz]; norm_num
    have hz0_le := (bh_mem_Icc z 0).2
    dsimp only at hzpos ⊢
    refine ⟨?_, by rw [hR]; norm_num, ?_, ?_⟩
    · rw [hR, abs_of_nonpos (by linarith)]; ring
    · intro hhalf; linarith
    · intro hne
      refine ⟨?_, ?_⟩
      · rw [hcz]; constructor <;> intro _ <;> linarith [lt_of_le_of_ne (show z.1 0 / 2 ≤ 1 / 2 by linarith) hne]
      · rw [dif_neg h1z, hR]; ring

lemma embedBH2_lower_char (z : BH) (hzneg : (embedBH2 z).2 < 0) :
    ∃ h : ∃ j, bitsAt 0 z j = true,
      let k := Nat.find h + 1
      let tk : ℝ := 1 / (2 : ℝ) ^ (k + 1)
      let mk : ℝ := 5 / (2 * (3 : ℝ) ^ k)
      let c := cantorVal (cumXor (bitsAt 0 z))
      let r := |c - mk|
      z.1 0 < tk ∧
      (embedBH2 z).1 ∈ Icc (2 / (3 : ℝ) ^ k) (1 / (3 : ℝ) ^ (k - 1)) ∧
      |(embedBH2 z).1 - mk| - (embedBH2 z).2 = r ∧
      0 < r ∧
      ((embedBH2 z).1 = mk → z.1 0 = 0) ∧
      ((embedBH2 z).1 ≠ mk →
        ((embedBH2 z).1 < mk ↔ c < mk) ∧ -(embedBH2 z).2 / r = 1 - z.1 0 / tk) := by
  by_cases h1z : ∃ j, bitsAt 0 z j = true
  · set j0 := Nat.find h1z
    set k := j0 + 1
    set tk : ℝ := 1 / (2 : ℝ) ^ (k + 1)
    set mk : ℝ := 5 / (2 * (3 : ℝ) ^ k)
    by_cases h2z : tk ≤ z.1 0
    · exfalso
      have hemb : embedBH2 z =
          let s := (z.1 0 - tk) / (1 - tk)
          ((1 - s) * cantorVal (cumXor (bitsAt 0 z)) + s / 2,
            s * |cantorVal (cumXor (bitsAt 0 z)) - 1 / 2|) := by
        dsimp only [embedBH2]; rw [dif_pos h1z, if_pos h2z]
      rw [hemb] at hzneg
      have htk_lt1 : tk < 1 := (div_lt_one (by positivity)).mpr (one_lt_pow₀ (by norm_num) (by omega))
      have : 0 ≤ (z.1 0 - tk) / (1 - tk) * |cantorVal (cumXor (bitsAt 0 z)) - 1 / 2| :=
        mul_nonneg (div_nonneg (by linarith) (by linarith)) (abs_nonneg _)
      dsimp only at hzneg; linarith
    · have hemb : embedBH2 z =
          let s := 1 - z.1 0 / tk
          ((1 - s) * cantorVal (cumXor (bitsAt 0 z)) + s * mk,
            -(s * |cantorVal (cumXor (bitsAt 0 z)) - mk|)) := by
        dsimp only [embedBH2]; rw [dif_pos h1z, if_neg h2z]
      refine ⟨h1z, ?_⟩
      rw [hemb]
      set c := cantorVal (cumXor (bitsAt 0 z))
      set r := |c - mk|
      set s := 1 - z.1 0 / tk
      have hzlt : z.1 0 < tk := not_le.mp h2z
      have hs_pos : 0 < s := by
        have : z.1 0 / tk < 1 := (div_lt_one (by positivity)).mpr hzlt
        linarith
      have hs_le1 : s ≤ 1 := by
        have : 0 ≤ z.1 0 / tk := div_nonneg (bh_mem_Icc z 0).1 (by positivity)
        linarith
      have hj0_f : ∀ j < j0, bitsAt 0 z j = false := fun j hj => by
        by_contra h; exact Nat.find_min h1z hj (by cases hj' : bitsAt 0 z j <;> simp_all)
      have hj0_t : bitsAt 0 z j0 = true := Nat.find_spec h1z
      have hcum_f := cumXor_zero_prefix _ hj0_f
      have hcum_t := cumXor_first_true _ hj0_f hj0_t
      have hc_bds := cantorVal_bounds_of_first_true hcum_f hcum_t
      have hr_bds := cantorVal_dist_mid_bounds hcum_f hcum_t
      have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr_bds.1
      have hmk_bds : 2 / (3 : ℝ) ^ k ≤ mk ∧ mk ≤ 1 / (3 : ℝ) ^ j0 := by
        unfold mk
        have hpow : (3 : ℝ) ^ k = 3 * (3 : ℝ) ^ j0 := by rw [pow_succ]; ring
        have h3p : (0 : ℝ) < (3 : ℝ) ^ j0 := by positivity
        constructor
        · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        · rw [hpow, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      dsimp only
      refine ⟨hzlt, ?_, ?_, hr_pos, ?_, ?_⟩
      · simp only [Nat.add_sub_cancel]
        constructor <;> nlinarith [hc_bds.1, hc_bds.2, hmk_bds.1, hmk_bds.2]
      · have : (1 - s) * c + s * mk - mk = (1 - s) * (c - mk) := by ring
        rw [this, abs_mul, abs_of_nonneg (by linarith)]; ring
      · intro hmk_eq
        have : (1 - s) * (c - mk) = 0 := by linarith
        have h1s0 : 1 - s = 0 := (mul_eq_zero.mp this).resolve_right (abs_pos.mp hr_pos)
        have hdiv0 : z.1 0 / tk = 0 := by linarith
        exact (div_eq_zero_iff.mp hdiv0).resolve_right (by positivity)
      · intro hne
        have h1s_pos : 0 < 1 - s := by
          refine lt_of_le_of_ne (by linarith) fun h0 => hne ?_
          have : s = 1 := by linarith
          rw [this]; ring
        refine ⟨?_, ?_⟩
        · have : (1 - s) * c + s * mk - mk = (1 - s) * (c - mk) := by ring
          constructor <;> intro hlt <;> nlinarith
        · rw [neg_neg]; exact mul_div_cancel_right₀ s (ne_of_gt hr_pos)
  · exfalso
    have hemb : embedBH2 z = (z.1 0 / 2, z.1 0 / 2) := by
      dsimp only [embedBH2]; rw [dif_neg h1z]
    rw [hemb] at hzneg; dsimp only at hzneg; linarith [(bh_mem_Icc z 0).1]

lemma embedBH2_zero_char (z : BH) (hz0 : (embedBH2 z).2 = 0) :
    (embedBH2 z).1 = cantorVal (cumXor (bitsAt 0 z)) ∧
    z.1 0 = (if h : ∃ j, bitsAt 0 z j = true then 1 / (2 : ℝ) ^ (Nat.find h + 1 + 1) else 0) := by
  by_cases h1z : ∃ j, bitsAt 0 z j = true
  · set j0 := Nat.find h1z
    set k := j0 + 1
    set tk : ℝ := 1 / (2 : ℝ) ^ (k + 1)
    set mk : ℝ := 5 / (2 * (3 : ℝ) ^ k)
    by_cases h2z : tk ≤ z.1 0
    · have hemb : embedBH2 z =
          let s := (z.1 0 - tk) / (1 - tk)
          ((1 - s) * cantorVal (cumXor (bitsAt 0 z)) + s / 2,
            s * |cantorVal (cumXor (bitsAt 0 z)) - 1 / 2|) := by
        dsimp only [embedBH2]; rw [dif_pos h1z, if_pos h2z]
      rw [hemb] at hz0 ⊢
      dsimp only at hz0 ⊢
      have hRpos : 0 < |cantorVal (cumXor (bitsAt 0 z)) - 1 / 2| :=
        lt_of_lt_of_le (by norm_num) (cantorVal_dist_half_bounds _).1
      have hs0 : (z.1 0 - tk) / (1 - tk) = 0 := (mul_eq_zero.mp hz0).resolve_right (ne_of_gt hRpos)
      have htk_lt1 : tk < 1 := (div_lt_one (by positivity)).mpr (one_lt_pow₀ (by norm_num) (by omega))
      have hzt : z.1 0 = tk := by
        have := (div_eq_zero_iff.mp hs0).resolve_right (by linarith)
        linarith
      refine ⟨by simp [hs0], by rw [dif_pos h1z]; exact hzt⟩
    · exfalso
      have hemb : embedBH2 z =
          let s := 1 - z.1 0 / tk
          ((1 - s) * cantorVal (cumXor (bitsAt 0 z)) + s * mk,
            -(s * |cantorVal (cumXor (bitsAt 0 z)) - mk|)) := by
        dsimp only [embedBH2]; rw [dif_pos h1z, if_neg h2z]
      rw [hemb] at hz0; dsimp only at hz0
      have hj0_f : ∀ j < j0, bitsAt 0 z j = false := fun j hj => by
        by_contra h; exact Nat.find_min h1z hj (by cases hj' : bitsAt 0 z j <;> simp_all)
      have hr_pos : 0 < |cantorVal (cumXor (bitsAt 0 z)) - mk| :=
        lt_of_lt_of_le (by positivity) (cantorVal_dist_mid_bounds (cumXor_zero_prefix _ hj0_f)
          (cumXor_first_true _ hj0_f (Nat.find_spec h1z))).1
      have hs_pos : 0 < 1 - z.1 0 / tk := by
        have : z.1 0 / tk < 1 := (div_lt_one (by positivity)).mpr (not_le.mp h2z)
        linarith
      linarith [mul_pos hs_pos hr_pos]
  · have hemb : embedBH2 z = (z.1 0 / 2, z.1 0 / 2) := by
      dsimp only [embedBH2]; rw [dif_neg h1z]
    rw [hemb] at hz0 ⊢; dsimp only at hz0 ⊢
    have h1z' : ∀ j, bitsAt 0 z j = false := by
      intro j; by_contra h; exact h1z ⟨j, by cases hb : bitsAt 0 z j <;> simp_all⟩
    have hz00 : z.1 0 = 0 := by linarith
    have hcz : cantorVal (cumXor (bitsAt 0 z)) = 0 :=
      (cantorVal_eq_zero_iff _).mpr fun j => cumXor_zero_prefix _ (fun i _ => h1z' i) j (Nat.lt_succ_self j)
    exact ⟨by linarith, by rw [dif_neg h1z]; exact hz00⟩

lemma injective_embedBH2 : Function.Injective embedBH2 := by
  intro x y hxy
  have h1 : (embedBH2 x).1 = (embedBH2 y).1 := congrArg Prod.fst hxy
  have h2 : (embedBH2 x).2 = (embedBH2 y).2 := congrArg Prod.snd hxy
  rcases lt_trichotomy (embedBH2 x).2 0 with hneg | hzero | hpos
  · obtain ⟨hx_ex, hxlt, hx_int, hx_rad, hx_rpos, hx_at_m, hx_off_m⟩ := embedBH2_lower_char x hneg
    obtain ⟨hy_ex, hylt, hy_int, hy_rad, hy_rpos, hy_at_m, hy_off_m⟩ :=
      embedBH2_lower_char y (by rwa [← h2])
    set kx := Nat.find hx_ex + 1
    set ky := Nat.find hy_ex + 1
    have hk_eq : kx = ky := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h3le : (3 : ℝ) ^ kx ≤ (3 : ℝ) ^ (ky - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        have h1' : 1 / (3 : ℝ) ^ (ky - 1) ≤ 1 / (3 : ℝ) ^ kx := by gcongr
        have h2' : 1 / (3 : ℝ) ^ kx < 2 / (3 : ℝ) ^ kx := by
          rw [div_lt_div_iff_of_pos_right (by positivity)]; norm_num
        linarith [hx_int.1, hy_int.2]
      · have h3le : (3 : ℝ) ^ ky ≤ (3 : ℝ) ^ (kx - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        have h1' : 1 / (3 : ℝ) ^ (kx - 1) ≤ 1 / (3 : ℝ) ^ ky := by gcongr
        have h2' : 1 / (3 : ℝ) ^ ky < 2 / (3 : ℝ) ^ ky := by
          rw [div_lt_div_iff_of_pos_right (by positivity)]; norm_num
        linarith [hy_int.1, hx_int.2]
    have hy_rad' : |(embedBH2 y).1 - 5 / (2 * (3 : ℝ) ^ kx)| - (embedBH2 y).2 =
        |cantorVal (cumXor (bitsAt 0 y)) - 5 / (2 * (3 : ℝ) ^ kx)| := by
      simpa [← hk_eq] using hy_rad
    have hrad_eq : |cantorVal (cumXor (bitsAt 0 x)) - 5 / (2 * (3 : ℝ) ^ kx)| =
        |cantorVal (cumXor (bitsAt 0 y)) - 5 / (2 * (3 : ℝ) ^ kx)| := by
      rw [← hx_rad, ← hy_rad', h1, h2]
    set mk : ℝ := 5 / (2 * (3 : ℝ) ^ kx)
    by_cases hmid : (embedBH2 x).1 = mk
    · have hx0 : x.1 0 = 0 := hx_at_m hmid
      have hy0 : y.1 0 = 0 := hy_at_m (by rw [← h1, ← hk_eq]; exact hmid)
      have hpref_zero : ∀ (z : BH) (hz0 : z.1 0 = 0) (hzex : ∃ j, bitsAt 0 z j = true),
          Nat.find hzex + 1 = kx → (∀ m < kx, z.1 m = 0) ∧ z.1 kx = 1 := by
        intro z hz0 hzex hfk
        have hltz : ∀ m < kx, z.1 m = 0 := by
          intro m hm
          induction m with
          | zero => exact hz0
          | succ m ih =>
            have ht := bh_tent z m
            rw [ih (by omega)] at ht
            have hbf : bitsAt 0 z m = false := by
              by_contra h
              have ht' : bitsAt 0 z m = true := by cases hm' : bitsAt 0 z m <;> simp_all
              have hle := Nat.find_min' hzex ht'
              omega
            simp only [bitsAt, Nat.zero_add, decide_eq_false_iff_not, not_lt] at hbf
            rw [tent_eq_two_mul hbf] at ht; linarith
        refine ⟨hltz, ?_⟩
        have ht := bh_tent z (kx - 1)
        rw [show kx - 1 + 1 = kx by omega, hltz (kx - 1) (by omega)] at ht
        have hbt : bitsAt 0 z (kx - 1) = true := by
          have := Nat.find_spec hzex; rwa [show Nat.find hzex = kx - 1 by omega] at this
        simp only [bitsAt, Nat.zero_add, show kx - 1 + 1 = kx by omega, decide_eq_true_eq] at hbt
        rw [tent_eq_two_sub (le_of_lt hbt)] at ht; linarith
      obtain ⟨_, hxk1⟩ := hpref_zero x hx0 hx_ex rfl
      obtain ⟨_, hyk1⟩ := hpref_zero y hy0 hy_ex hk_eq.symm
      have hx_aft := bh_after_one x hxk1
      have hy_aft := bh_after_one y hyk1
      have hgt_mk : ∀ (z : BH) (hzex : ∃ j, bitsAt 0 z j = true),
          Nat.find hzex + 1 = kx → z.1 (kx + 1) = 1 / 2 →
          mk < cantorVal (cumXor (bitsAt 0 z)) := by
        intro z hzex hfk hzh
        have hz0 : ∀ j < kx - 1, bitsAt 0 z j = false := fun j hj => by
          by_contra h; exact absurd (Nat.find_min' hzex (by cases hj' : bitsAt 0 z j <;> simp_all)) (by omega)
        have hz1 : bitsAt 0 z (kx - 1) = true := by
          have := Nat.find_spec hzex; rwa [show Nat.find hzex = kx - 1 by omega] at this
        have hzk : bitsAt 0 z kx = false := by
          unfold bitsAt; rw [decide_eq_false_iff_not]; simp [hzh]
        have hcf := cumXor_zero_prefix _ hz0
        have hct := cumXor_first_true _ hz0 hz1
        have hck : cumXor (bitsAt 0 z) kx = true := by
          have hke : kx = (kx - 1) + 1 := by omega
          conv_lhs => rw [hke]
          simp [cumXor, hct, ← hke, hzk]
        rw [cantorVal_split (cumXor (bitsAt 0 z)) (kx + 1), Finset.sum_range_succ,
          show kx = (kx - 1) + 1 by omega, Finset.sum_range_succ]
        have hzsum : ∑ j ∈ Finset.range (kx - 1), cantorTerm (cumXor (bitsAt 0 z)) j = 0 :=
          Finset.sum_eq_zero fun j hj => by simp [cantorTerm, hcf j (Finset.mem_range.mp hj)]
        rw [hzsum, zero_add]
        have ht1 : cantorTerm (cumXor (bitsAt 0 z)) (kx - 1) = 2 / (3 : ℝ) ^ kx := by
          simp [cantorTerm, hct, show kx - 1 + 1 = kx by omega]
        have ht2 : cantorTerm (cumXor (bitsAt 0 z)) (kx - 1 + 1) = 2 / (3 : ℝ) ^ (kx + 1) := by
          rw [show kx - 1 + 1 = kx by omega]; simp [cantorTerm, hck]
        rw [ht1, ht2]
        have hnn : 0 ≤ cantorVal (fun j => cumXor (bitsAt 0 z) (kx - 1 + 1 + 1 + j)) /
            (3 : ℝ) ^ (kx - 1 + 1 + 1) := div_nonneg (cantorVal_nonneg _) (by positivity)
        have hpow : (3 : ℝ) ^ (kx + 1) = 3 * (3 : ℝ) ^ kx := by rw [pow_succ]; ring
        have h3p : (0 : ℝ) < (3 : ℝ) ^ kx := by positivity
        have hlt_mk : mk < 2 / (3 : ℝ) ^ kx + 2 / (3 : ℝ) ^ (kx + 1) := by
          unfold mk; rw [hpow]; field_simp; nlinarith
        linarith
      have hxc_gt := hgt_mk x hx_ex rfl hx_aft.1
      have hyc_gt := hgt_mk y hy_ex hk_eq.symm hy_aft.1
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at hrad_eq
      have hbits_eq : bitsAt 0 x = bitsAt 0 y := cumXor_injective (cantorVal_injective (by linarith))
      rw [← chart_bitsAt (kx + 1) x, ← chart_bitsAt (kx + 1) y]
      have hbits_k1 : bitsAt (kx + 1) x = bitsAt (kx + 1) y := by
        funext j
        have h := congrFun hbits_eq (kx + 1 + j)
        simpa [bitsAt, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
      simp [hbits_k1, hx_aft.1, hy_aft.1]
    · have hne_y : (embedBH2 y).1 ≠ 5 / (2 * (3 : ℝ) ^ ky) := by rw [← h1, ← hk_eq]; exact hmid
      have ⟨hx_sgn, hx_s⟩ := hx_off_m hmid
      have ⟨hy_sgn, hy_s⟩ := hy_off_m hne_y
      have hc_eq : cantorVal (cumXor (bitsAt 0 x)) = cantorVal (cumXor (bitsAt 0 y)) := by
        have hy_sgn' : (embedBH2 y).1 < mk ↔ cantorVal (cumXor (bitsAt 0 y)) < mk := by
          simpa [← hk_eq, mk] using hy_sgn
        by_cases hlt : (embedBH2 x).1 < mk
        · have hxc := hx_sgn.mp hlt
          have hyc := hy_sgn'.mp (by rwa [← h1])
          rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at hrad_eq; linarith
        · have hxge : mk ≤ cantorVal (cumXor (bitsAt 0 x)) := not_lt.mp fun h => hlt (hx_sgn.mpr h)
          have hyge : mk ≤ cantorVal (cumXor (bitsAt 0 y)) :=
            not_lt.mp fun h => hlt (by rw [h1]; exact hy_sgn'.mpr h)
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hrad_eq; linarith
      have hbits_eq : bitsAt 0 x = bitsAt 0 y := cumXor_injective (cantorVal_injective hc_eq)
      have hx0_eq : x.1 0 = y.1 0 := by
        have hy_s' : -(embedBH2 y).2 / |cantorVal (cumXor (bitsAt 0 y)) - mk| =
            1 - y.1 0 / (1 / (2 : ℝ) ^ (kx + 1)) := by simpa [← hk_eq, mk] using hy_s
        have hs_eq : 1 - x.1 0 / (1 / (2 : ℝ) ^ (kx + 1)) = 1 - y.1 0 / (1 / (2 : ℝ) ^ (kx + 1)) := by
          rw [← hx_s, ← hy_s', h2, hrad_eq]
        have htk_ne : (1 : ℝ) / (2 : ℝ) ^ (kx + 1) ≠ 0 := by positivity
        exact (div_left_inj' htk_ne).mp (by linarith)
      rw [← chart_bitsAt 0 x, ← chart_bitsAt 0 y]
      simp [hbits_eq, hx0_eq]
  · obtain ⟨hxc, hxt⟩ := embedBH2_zero_char x hzero
    obtain ⟨hyc, hyt⟩ := embedBH2_zero_char y (by rw [← h2]; exact hzero)
    have hbits_eq : bitsAt 0 x = bitsAt 0 y := cumXor_injective (cantorVal_injective (by linarith))
    have hx0_eq : x.1 0 = y.1 0 := by rw [hxt, hyt]; simp [hbits_eq]
    by_cases hex : ∃ j, bitsAt 0 x j = true
    · rw [← chart_bitsAt 0 x, ← chart_bitsAt 0 y]; simp [hbits_eq, hx0_eq]
    · push Not at hex
      have hfx : ∀ n, x.1 n = 0 := by
        intro n; induction n with
        | zero => rw [hxt, dif_neg (by push Not; exact hex)]
        | succ n ih =>
          have ht := bh_tent x n; rw [ih] at ht
          have hle : x.1 (n + 1) ≤ 1 / 2 := by
            have := hex n; unfold bitsAt at this
            by_contra hgt; push Not at hgt; exact this (decide_eq_true (by simpa using hgt))
          rw [tent_eq_two_mul hle] at ht; linarith
      have hfy : ∀ n, y.1 n = 0 := by
        intro n; induction n with
        | zero => rw [hyt, dif_neg (by push Not; rwa [← hbits_eq])]
        | succ n ih =>
          have ht := bh_tent y n; rw [ih] at ht
          have hle : y.1 (n + 1) ≤ 1 / 2 := by
            have := hex n; rw [hbits_eq] at this; unfold bitsAt at this
            by_contra hgt; push Not at hgt; exact this (decide_eq_true (by simpa using hgt))
          rw [tent_eq_two_mul hle] at ht; linarith
      exact Subtype.ext (funext fun n => by rw [hfx n, hfy n])
  · obtain ⟨hx_rad, hx_rpos, hx_at_h, hx_off_h⟩ := embedBH2_upper_char x hpos
    obtain ⟨hy_rad, hy_rpos, hy_at_h, hy_off_h⟩ := embedBH2_upper_char y (by rwa [← h2])
    have hrad_eq : |cantorVal (cumXor (bitsAt 0 x)) - 1 / 2| =
        |cantorVal (cumXor (bitsAt 0 y)) - 1 / 2| := by
      rw [← hx_rad, ← hy_rad, h1, h2]
    by_cases hmid : (embedBH2 x).1 = 1 / 2
    · have hx1 : x.1 0 = 1 := hx_at_h hmid
      have hy1 : y.1 0 = 1 := hy_at_h (by rwa [← h1])
      have hx_aft := bh_after_one x hx1
      have hy_aft := bh_after_one y hy1
      have hx0f : bitsAt 0 x 0 = false := by unfold bitsAt; rw [decide_eq_false_iff_not]; simp [hx_aft.1]
      have hy0f : bitsAt 0 y 0 = false := by unfold bitsAt; rw [decide_eq_false_iff_not]; simp [hy_aft.1]
      have hlt_half : ∀ z : BH, bitsAt 0 z 0 = false → cantorVal (cumXor (bitsAt 0 z)) < 1 / 2 := by
        intro z hz0
        rw [cantorVal_split (cumXor (bitsAt 0 z)) 1, Finset.sum_range_one]
        simp only [cantorTerm, cumXor, hz0, Bool.false_eq_true, ↓reduceIte, zero_div, zero_add, pow_one]
        linarith [cantorVal_le_one (fun j => cumXor (bitsAt 0 z) (1 + j))]
      have hxc := hlt_half x hx0f
      have hyc := hlt_half y hy0f
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at hrad_eq
      have hbits_eq : bitsAt 0 x = bitsAt 0 y := cumXor_injective (cantorVal_injective (by linarith))
      rw [← chart_bitsAt 1 x, ← chart_bitsAt 1 y]
      have hbits1 : bitsAt 1 x = bitsAt 1 y := by
        funext j
        have h := congrFun hbits_eq (j + 1)
        simpa [bitsAt, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
      simp [hbits1, hx_aft.1, hy_aft.1]
    · have ⟨hx_sgn, hx_s⟩ := hx_off_h hmid
      have ⟨hy_sgn, hy_s⟩ := hy_off_h (by rwa [← h1])
      have hc_eq : cantorVal (cumXor (bitsAt 0 x)) = cantorVal (cumXor (bitsAt 0 y)) := by
        by_cases hlt : (embedBH2 x).1 < 1 / 2
        · have hxc := hx_sgn.mp hlt
          have hyc := hy_sgn.mp (by rwa [← h1])
          rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at hrad_eq; linarith
        · have hxge : 1 / 2 ≤ cantorVal (cumXor (bitsAt 0 x)) := not_lt.mp fun h => hlt (hx_sgn.mpr h)
          have hyge : 1 / 2 ≤ cantorVal (cumXor (bitsAt 0 y)) :=
            not_lt.mp fun h => hlt (by rw [h1]; exact hy_sgn.mpr h)
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hrad_eq; linarith
      have hbits_eq : bitsAt 0 x = bitsAt 0 y := cumXor_injective (cantorVal_injective hc_eq)
      have hx0_eq : x.1 0 = y.1 0 := by
        have hs_eq : (embedBH2 x).2 / |cantorVal (cumXor (bitsAt 0 x)) - 1 / 2| =
            (embedBH2 y).2 / |cantorVal (cumXor (bitsAt 0 y)) - 1 / 2| := by rw [h2, hc_eq]
        rw [hx_s, hy_s] at hs_eq
        by_cases hex : ∃ j, bitsAt 0 x j = true
        · have hey : ∃ j, bitsAt 0 y j = true := by rwa [← hbits_eq]
          rw [dif_pos hex, dif_pos hey] at hs_eq
          have hfeq : Nat.find hex = Nat.find hey := by simp [hbits_eq]
          rw [hfeq] at hs_eq
          set tk : ℝ := 1 / (2 : ℝ) ^ (Nat.find hey + 1 + 1)
          have htk_lt1 : tk < 1 := (div_lt_one (by positivity)).mpr (one_lt_pow₀ (by norm_num) (by omega))
          have hsub := (div_left_inj' (show (1 : ℝ) - tk ≠ 0 by linarith)).mp hs_eq
          linarith
        · have hny : ¬ ∃ j, bitsAt 0 y j = true := by rwa [← hbits_eq]
          rw [dif_neg hex, dif_neg hny] at hs_eq
          exact hs_eq
      rw [← chart_bitsAt 0 x, ← chart_bitsAt 0 y]
      simp [hbits_eq, hx0_eq]

lemma isEmbedding_embedBH : Topology.IsEmbedding embedBH := by
  have hcont : Continuous embedBH := by
    unfold embedBH
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · exact continuous_fst.comp continuous_embedBH2
    · exact continuous_snd.comp continuous_embedBH2
  have hinj : Function.Injective embedBH := by
    intro x y h
    have hpi := (EuclideanSpace.equiv (Fin 2) ℝ).symm.injective h
    have h0 : (embedBH2 x).1 = (embedBH2 y).1 := congrFun hpi 0
    have h1 : (embedBH2 x).2 = (embedBH2 y).2 := congrFun hpi 1
    exact injective_embedBH2 (Prod.ext h0 h1)
  exact (hcont.isClosedEmbedding hinj).isEmbedding

/- Section 3: Proper subcontinua and composants of `BH` -/

/-- A single arc fiber of `BH` at level `m` with bit sequence `η`. -/
def arcFiber (m : ℕ) (η : ℕ → Bool) : Set BH :=
  range (fun t : Icc (0 : ℝ) 1 => chart m η t)

lemma proper_subcontinuum_subset_fiber {H : Set BH} (hclosed : IsClosed H) (hconn : IsConnected H)
    (hne : H ≠ univ) : ∃ (m : ℕ) (η : ℕ → Bool), H ⊆ arcFiber m η := by
  -- Step 1: Some coordinate projection of `H` is not all of `[0, 1]`.
  have hex_m : ∃ m : ℕ, (fun x : BH => x.1 m) '' H ≠ Icc (0 : ℝ) 1 := by
    by_contra hall; push Not at hall
    apply hne
    rw [eq_univ_iff_forall]
    intro x
    rw [← hclosed.closure_eq, mem_closure_iff_nhds]
    intro U hU
    rw [nhds_induced] at hU
    rcases hU with ⟨V, hV, hVU⟩
    rw [nhds_pi, Filter.mem_pi'] at hV
    rcases hV with ⟨I, t, ht, hIt⟩
    let m := I.sup id
    have hmem : x.1 m ∈ (fun z : BH => z.1 m) '' H := by
      rw [hall m]; exact bh_mem_Icc x m
    rcases hmem with ⟨h, hhH, hhm⟩
    refine ⟨h, hVU (hIt fun n hn => ?_), hhH⟩
    have hnm : n ≤ m := Finset.le_sup (f := id) hn
    have heq : h.1 n = x.1 n := by
      dsimp only at hhm
      rw [← bh_tent_iterate_of_le h hnm, hhm, bh_tent_iterate_of_le x hnm]
    rw [heq]
    exact mem_of_mem_nhds (ht n)
  rcases hex_m with ⟨m, hm⟩
  -- Helper: if 0 ∉ π_k '' H, then H ⊆ arcFiber (k + 1) η for some η.
  have hcase_no_zero : ∀ k : ℕ, (0 : ℝ) ∉ (fun x : BH => x.1 k) '' H →
      ∃ η : ℕ → Bool, H ⊆ arcFiber (k + 1) η := by
    intro k h0k
    have hno01 : ∀ j : ℕ, ∀ x ∈ H, x.1 (k + j + 1) ∈ Ioo (0 : ℝ) 1 := by
      intro j
      induction j with
      | zero =>
        intro x hx
        have ht := bh_tent x k
        have hmem := bh_mem_Icc x (k + 1)
        have hne0 : x.1 (k + 1) ≠ 0 := fun h => h0k ⟨x, hx, by dsimp only; rw [← ht, h, tent_zero]⟩
        have hne1 : x.1 (k + 1) ≠ 1 := fun h => h0k ⟨x, hx, by dsimp only; rw [← ht, h, tent_one]⟩
        exact ⟨lt_of_le_of_ne hmem.1 (Ne.symm hne0), lt_of_le_of_ne hmem.2 hne1⟩
      | succ j ih =>
        intro x hx
        have ht := bh_tent x (k + j + 1)
        have hmem := bh_mem_Icc x (k + (j + 1) + 1)
        have hprev := ih x hx
        rw [show k + (j + 1) + 1 = k + j + 1 + 1 by omega] at hmem ⊢
        have hne0 : x.1 (k + j + 1 + 1) ≠ 0 := fun h => by rw [h, tent_zero] at ht; linarith [hprev.1]
        have hne1 : x.1 (k + j + 1 + 1) ≠ 1 := fun h => by rw [h, tent_one] at ht; linarith [hprev.1]
        exact ⟨lt_of_le_of_ne hmem.1 (Ne.symm hne0), lt_of_le_of_ne hmem.2 hne1⟩
    rcases hconn.nonempty with ⟨x₀, hx₀⟩
    refine ⟨bitsAt (k + 1) x₀, fun x hx => ?_⟩
    have hbits : bitsAt (k + 1) x = bitsAt (k + 1) x₀ := by
      funext j
      have hconn_j : IsPreconnected ((fun z : BH => z.1 (k + 1 + j + 1)) '' H) :=
        hconn.isPreconnected.image _ (continuous_bhCoord _).continuousOn
      have hnohalf : (1 / 2 : ℝ) ∉ (fun z : BH => z.1 (k + 1 + j + 1)) '' H := by
        rintro ⟨z, hz, hzh⟩
        dsimp only at hzh
        have ht := bh_tent z (k + 1 + j)
        rw [hzh, tent_half] at ht
        have hprev := hno01 j z hz
        rw [show k + 1 + j = k + j + 1 by omega] at ht
        linarith [hprev.2]
      have hne_x : x.1 (k + 1 + j + 1) ≠ 1 / 2 := fun h => hnohalf ⟨x, hx, h⟩
      have hne_x0 : x₀.1 (k + 1 + j + 1) ≠ 1 / 2 := fun h => hnohalf ⟨x₀, hx₀, h⟩
      unfold bitsAt
      by_cases hlt : 1 / 2 < x₀.1 (k + 1 + j + 1)
      · have hltx : 1 / 2 < x.1 (k + 1 + j + 1) := by
          by_contra hle; push Not at hle
          have hmem : (1 / 2 : ℝ) ∈ Icc (x.1 (k + 1 + j + 1)) (x₀.1 (k + 1 + j + 1)) := ⟨hle, le_of_lt hlt⟩
          exact hnohalf (hconn_j.Icc_subset ⟨x, hx, rfl⟩ ⟨x₀, hx₀, rfl⟩ hmem)
        rw [decide_eq_true hltx, decide_eq_true hlt]
      · have hgtx : ¬ 1 / 2 < x.1 (k + 1 + j + 1) := by
          intro hgt
          have hmem : (1 / 2 : ℝ) ∈ Icc (x₀.1 (k + 1 + j + 1)) (x.1 (k + 1 + j + 1)) :=
            ⟨not_lt.mp hlt, le_of_lt hgt⟩
          exact hnohalf (hconn_j.Icc_subset ⟨x₀, hx₀, rfl⟩ ⟨x, hx, rfl⟩ hmem)
        rw [decide_eq_false hgtx, decide_eq_false hlt]
    exact ⟨⟨x.1 (k + 1), bh_mem_Icc x (k + 1)⟩, by dsimp only; rw [← hbits, chart_bitsAt]⟩
  -- Step 2: Either some level k ≥ m misses 0, or every level k ≥ m hits 0 and misses 1.
  by_cases hex0 : ∃ k ≥ m, (0 : ℝ) ∉ (fun x : BH => x.1 k) '' H
  · rcases hex0 with ⟨k, _, hk⟩
    obtain ⟨η, hη⟩ := hcase_no_zero k hk
    exact ⟨k + 1, η, hη⟩
  · push Not at hex0
    have hno1m : (1 : ℝ) ∉ (fun x : BH => x.1 m) '' H := by
      intro h1m
      apply hm
      apply Subset.antisymm
      · rintro _ ⟨x, _, rfl⟩; exact bh_mem_Icc x m
      · exact (hconn.isPreconnected.image _ (continuous_bhCoord m).continuousOn).Icc_subset
          (hex0 m le_rfl) h1m
    have hall_lt : ∀ j : ℕ, (1 : ℝ) ∉ (fun x : BH => x.1 (m + j)) '' H ∧
        ∀ x ∈ H, x.1 (m + j + 1) < 1 / 2 := by
      intro j
      induction j with
      | zero =>
        refine ⟨by simpa using hno1m, fun x hx => ?_⟩
        have hnohalf : (1 / 2 : ℝ) ∉ (fun z : BH => z.1 (m + 1)) '' H := by
          rintro ⟨z, hz, hzh⟩
          dsimp only at hzh
          exact hno1m ⟨z, hz, by dsimp only; rw [← bh_tent z m, hzh, tent_half]⟩
        rcases hex0 (m + 1) (by omega) with ⟨z0, hz0H, hz0⟩
        by_contra hge; push Not at hge
        have hconn1 := hconn.isPreconnected.image _ (continuous_bhCoord (m + 1)).continuousOn
        have hmem : (1 / 2 : ℝ) ∈ Icc (z0.1 (m + 1)) (x.1 (m + 1)) := ⟨by linarith, hge⟩
        exact hnohalf (hconn1.Icc_subset ⟨z0, hz0H, rfl⟩ ⟨x, hx, rfl⟩ hmem)
      | succ j ih =>
        have hno1 : (1 : ℝ) ∉ (fun x : BH => x.1 (m + (j + 1))) '' H := by
          rintro ⟨x, hx, hx1⟩
          have hlt := ih.2 x hx
          rw [show m + (j + 1) = m + j + 1 by omega] at hx1
          linarith
        refine ⟨hno1, fun x hx => ?_⟩
        have hnohalf : (1 / 2 : ℝ) ∉ (fun z : BH => z.1 (m + (j + 1) + 1)) '' H := by
          rintro ⟨z, hz, hzh⟩
          dsimp only at hzh
          exact hno1 ⟨z, hz, by dsimp only; rw [← bh_tent z (m + (j + 1)), hzh, tent_half]⟩
        rcases hex0 (m + (j + 1) + 1) (by omega) with ⟨z0, hz0H, hz0⟩
        by_contra hge; push Not at hge
        have hconn1 := hconn.isPreconnected.image _ (continuous_bhCoord (m + (j + 1) + 1)).continuousOn
        have hmem : (1 / 2 : ℝ) ∈ Icc (z0.1 (m + (j + 1) + 1)) (x.1 (m + (j + 1) + 1)) := ⟨by linarith, hge⟩
        exact hnohalf (hconn1.Icc_subset ⟨z0, hz0H, rfl⟩ ⟨x, hx, rfl⟩ hmem)
    refine ⟨m, fun _ => false, fun x hx => ?_⟩
    have hbits : bitsAt m x = fun _ => false := by
      funext j
      unfold bitsAt
      rw [decide_eq_false_iff_not]
      linarith [(hall_lt j).2 x hx]
    exact ⟨⟨x.1 m, bh_mem_Icc x m⟩, by dsimp only; rw [← hbits, chart_bitsAt]⟩


/-!
The construction follows the jump-graph argument of Lipham (arXiv:1608.00292).
Over a dense set of base points, the graph has two possible heights. Near each such
point, some vertical fibers miss a band around one of its heights. This prevents a
graph from supporting a separation inside a product chart.

We remove these graphs at every level, with rational bands for their heights. Baire
category places any proposed separation locally in one graph. The removed graphs
also meet each nondegenerate interval in an arc fiber.
-/

abbrev Bits := ℕ → Bool

def bitCylinder (x : Bits) (m : ℕ) : Set Bits := {y | ∀ j < m, y j = x j}

lemma isClopen_prefix (x : Bits) (m : ℕ) : IsClopen (bitCylinder x m) := by
  have heq : bitCylinder x m = ⋂ j ∈ Finset.range m, (fun y : Bits => y j) ⁻¹' {x j} := by
    ext y
    simp [bitCylinder]
  rw [heq]
  exact ⟨isClosed_biInter fun j _ => isClosed_singleton.preimage (continuous_apply j),
    isOpen_biInter_finset fun j _ => (isOpen_discrete _).preimage (continuous_apply j)⟩

lemma prefix_basis {x : Bits} {U : Set Bits} (hU : U ∈ 𝓝 x) :
    ∃ m, bitCylinder x m ⊆ U := by
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨s, t, ht, hsub⟩ := hU
  refine ⟨s.sup id + 1, fun y hy => hsub fun j hj => ?_⟩
  have hle : j ≤ s.sup id := Finset.le_sup (f := id) hj
  rw [hy j (Nat.lt_succ_of_le hle)]
  exact mem_of_mem_nhds (ht j)

def prefixNat : ℕ → Bits → ℕ
  | 0, _ => 0
  | m + 1, x => 2 * prefixNat m (fun j => x (j + 1)) + (x 0).toNat

lemma prefixNat_spec (x : Bits) (m : ℕ) : Nat.testBit (prefixNat m x) ∈ bitCylinder x m := by
  intro j hj
  induction m generalizing j x with
  | zero => omega
  | succ m ih =>
    cases j with
    | zero =>
      rw [prefixNat, Nat.testBit_zero]
      cases x 0 <;> simp
    | succ j =>
      rw [prefixNat, Nat.testBit_succ, show
        (2 * prefixNat m (fun j => x (j + 1)) + (x 0).toNat) / 2 =
          prefixNat m (fun j => x (j + 1)) by
          have hb : (x 0).toNat < 2 := by cases x 0 <;> simp
          omega]
      exact ih (fun j => x (j + 1)) j (by omega)

lemma exists_special_mem {U : Set Bits} (hU : IsOpen U) {x : Bits} (hx : x ∈ U) :
    ∃ n, Nat.testBit n ∈ U := by
  obtain ⟨m, hm⟩ := prefix_basis (hU.mem_nhds hx)
  exact ⟨prefixNat m x, hm (prefixNat_spec x m)⟩

def firstDiff (x : Bits) (n j : ℕ) : Prop :=
  x ∈ bitCylinder (Nat.testBit n) j ∧ x j ≠ Nat.testBit n j

lemma isOpen_firstDiff (n j : ℕ) : IsOpen {x | firstDiff x n j} :=
  (isClopen_prefix _ _).2.inter
    (isClosed_singleton.preimage (continuous_apply j)).isOpen_compl

lemma firstDiff_unique {x : Bits} {n i j : ℕ}
    (hi : firstDiff x n i) (hj : firstDiff x n j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (hi.2 (hj.1 i h))
  · exact h
  · exact False.elim (hj.2 (hi.1 j h))

lemma exists_firstDiff {x : Bits} {n : ℕ} (hx : x ≠ Nat.testBit n) :
    ∃ j, firstDiff x n j := by
  have he : ∃ j, x j ≠ Nat.testBit n j := by
    by_contra! h
    exact hx (funext h)
  exact ⟨Nat.find he, fun j hj => by
    by_contra h
    exact Nat.find_min he hj h, Nat.find_spec he⟩

def flipAt (x : Bits) (i : ℕ) : Bits := fun j => if i = j then !(x j) else x j

lemma firstDiff_flipAt (n i : ℕ) : firstDiff (flipAt (Nat.testBit n) i) n i := by
  refine ⟨fun j hj => by simp [flipAt, Nat.ne_of_gt hj], ?_⟩
  cases h : Nat.testBit n i <;> simp [flipAt, h]

lemma special_approach {U : Set Bits} (hU : IsOpen U) {n : ℕ} (hn : Nat.testBit n ∈ U)
    (b : Bool) : ∃ x ∈ U, ∃ j, firstDiff x n j ∧ decide (j % 2 = 1) = b := by
  obtain ⟨m, hm⟩ := prefix_basis (hU.mem_nhds hn)
  let j := 2 * m + b.toNat
  refine ⟨flipAt (Nat.testBit n) j, hm ?_, j, firstDiff_flipAt n j, ?_⟩
  · intro i hi
    have hne : j ≠ i := by dsimp [j]; omega
    simp [flipAt, hne]
  · cases b <;> simp [j]

/-- A closed relation with two possible outputs at each special sequence, and one elsewhere. -/
def mask (x y : Bits) : Prop :=
  ∀ n j, firstDiff x n j → y n = decide (j % 2 = 1)

lemma isClosed_mask : IsClosed {p : Bits × Bits | mask p.1 p.2} := by
  rw [show {p : Bits × Bits | mask p.1 p.2} =
    ⋂ n : ℕ, ⋂ j : ℕ, {p : Bits × Bits | firstDiff p.1 n j → p.2 n = decide (j % 2 = 1)} by
      ext p; simp [mask]]
  refine isClosed_iInter fun n => isClosed_iInter fun j => ?_
  rw [← isOpen_compl_iff, show {p : Bits × Bits |
      firstDiff p.1 n j → p.2 n = decide (j % 2 = 1)}ᶜ =
    {x | firstDiff x n j} ×ˢ ((fun y : Bits => y n) ⁻¹' {decide (j % 2 = 1)})ᶜ by
      ext p; simp]
  exact (isOpen_firstDiff n j).prod
    (isClosed_singleton.preimage (continuous_apply n)).isOpen_compl

lemma exists_mask (x : Bits) : ∃ y, mask x y := by
  classical
  let y : Bits := fun n =>
    if h : ∃ j, firstDiff x n j then decide (Nat.find h % 2 = 1) else false
  refine ⟨y, fun n j hj => ?_⟩
  have h : ∃ k, firstDiff x n k := ⟨j, hj⟩
  simp only [y, dif_pos h, firstDiff_unique (Nat.find_spec h) hj]

lemma mask_agree {x y z : Bits} (hy : mask x y) (hz : mask x z) {n : ℕ}
    (hx : x ≠ Nat.testBit n) : y n = z n := by
  obtain ⟨j, hj⟩ := exists_firstDiff hx
  exact (hy n j hj).trans (hz n j hj).symm

lemma testBit_injective : Function.Injective (fun n : ℕ => Nat.testBit n) :=
  fun _ _ h => Nat.eq_of_testBit_eq (congrFun h)

lemma mask_finite (x : Bits) : {y | mask x y}.Finite := by
  obtain ⟨y, hy⟩ := exists_mask x
  by_cases hx : ∃ n, x = Nat.testBit n
  · obtain ⟨n, rfl⟩ := hx
    refine (finite_singleton y |>.insert (flipAt y n)).subset ?_
    intro z hz
    have hagree : ∀ i, i ≠ n → z i = y i := fun i hi =>
      mask_agree hz hy (fun he => hi (testBit_injective he).symm)
    by_cases hn : z n = y n
    · right
      apply funext
      intro i
      by_cases he : i = n
      · simpa [he] using hn
      · exact hagree i he
    · left
      apply funext
      intro i
      by_cases he : n = i
      · subst i
        have hh : z n = !(y n) := by
          cases hz' : z n <;> cases hy' : y n <;> simp_all
        simpa [flipAt] using hh
      · simpa [flipAt, he] using hagree i (Ne.symm he)
  · refine (finite_singleton y).subset fun z hz => ?_
    exact funext fun i => mask_agree hz hy (fun hi => hx ⟨i, hi⟩)

lemma continuous_cantorVal : Continuous cantorVal := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff']
  intro e he
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (1 / e) (show (1 : ℝ) < 3 by norm_num)
  refine Filter.mem_of_superset ((isClopen_prefix x m).2.mem_nhds ?_) ?_
  · exact fun _ _ => rfl
  · intro y hy
    change dist (cantorVal y) (cantorVal x) < e
    rw [Real.dist_eq]
    refine (cantorVal_dist_le hy).trans_lt ?_
    apply (div_lt_iff₀ (by positivity : 0 < (3 : ℝ) ^ m)).2
    simpa [mul_comm] using (div_lt_iff₀ he).1 hm

def graphOf (f : Bits → ℝ) : Set (Bits × ℝ) :=
  (fun p : Bits × Bits => (p.1, f p.2)) '' {p | mask p.1 p.2}

lemma isCompact_graphOf {f : Bits → ℝ} (hf : Continuous f) : IsCompact (graphOf f) :=
  isClosed_mask.isCompact.image (continuous_fst.prodMk (hf.comp continuous_snd))

lemma mem_graphOf {f : Bits → ℝ} {x : Bits} {t : ℝ} :
    (x, t) ∈ graphOf f ↔ ∃ y, mask x y ∧ f y = t := by
  constructor
  · rintro ⟨⟨z, y⟩, h, he⟩
    cases Prod.mk.inj he |>.1
    exact ⟨y, h, Prod.mk.inj he |>.2⟩
  · rintro ⟨y, h, rfl⟩
    exact ⟨(x, y), h, rfl⟩

lemma graph_fiber_finite (f : Bits → ℝ) (x : Bits) : {t | (x, t) ∈ graphOf f}.Finite := by
  convert (mask_finite x).image f using 1
  ext t
  exact mem_graphOf

/-- At either possible graph height over a special sequence, nearby fibers miss a whole band. -/
lemma graph_avoidance {f : Bits → ℝ} (hf : Continuous f) (hinj : Function.Injective f)
    {n : ℕ} {t : ℝ} (ht : (Nat.testBit n, t) ∈ graphOf f) :
    ∃ a b : ℝ, a < t ∧ t < b ∧ ∀ U : Set Bits, IsOpen U → Nat.testBit n ∈ U →
      ∃ x ∈ U, ∀ r ∈ Icc a b, (x, r) ∉ graphOf f := by
  obtain ⟨y, hy, rfl⟩ := mem_graphOf.mp ht
  let z := flipAt y n
  have hzy : z ≠ y := by
    intro hz
    have he := congrFun hz n
    cases hn : y n <;> simp [z, flipAt, hn] at he
  have hd : 0 < |f z - f y| / 2 := by
    have hne : f z - f y ≠ 0 := sub_ne_zero.mpr (fun h => hzy (hinj h))
    positivity
  let a := f y - |f z - f y| / 2
  let b := f y + |f z - f y| / 2
  have hz_out : f z ∉ Icc a b := by
    intro h
    have habs : |f z - f y| ≤ |f z - f y| / 2 :=
      abs_le.mpr ⟨by dsimp [a] at h; linarith [h.1], by dsimp [b] at h; linarith [h.2]⟩
    linarith
  let K : Set (Bits × Bits) := {p | mask p.1 p.2} ∩
    {p | p.2 n = z n} ∩ (fun p => f p.2) ⁻¹' Icc a b
  have hK : IsClosed K :=
    (isClosed_mask.inter (isClosed_eq ((continuous_apply n).comp continuous_snd) continuous_const)).inter
      (isClosed_Icc.preimage (hf.comp continuous_snd))
  have hproj : IsClosed (Prod.fst '' K) := (hK.isCompact.image continuous_fst).isClosed
  have hnproj : Nat.testBit n ∉ Prod.fst '' K := by
    rintro ⟨⟨w, v⟩, hv, rfl⟩
    have he : v = z := by
      funext i
      by_cases hi : i = n
      · simpa [hi] using hv.1.2
      · have ha := mask_agree hv.1.1 hy (fun e => hi (testBit_injective e).symm)
        simpa [z, flipAt, Ne.symm hi] using ha
    exact hz_out (he ▸ hv.2)
  refine ⟨a, b, sub_lt_self _ hd, lt_add_of_pos_right _ hd, fun U hU hn => ?_⟩
  obtain ⟨x, hx, j, hj, hb⟩ :=
    special_approach (hU.inter hproj.isOpen_compl) (⟨hn, hnproj⟩ :
      Nat.testBit n ∈ U ∩ (Prod.fst '' K)ᶜ) (z n)
  refine ⟨x, hx.1, fun r hr hgr => hx.2 ?_⟩
  obtain ⟨v, hv, rfl⟩ := mem_graphOf.mp hgr
  exact ⟨(x, v), ⟨⟨hv, (hv n j hj).trans hb⟩, hr⟩, rfl⟩

lemma exists_avoiding_finite {V F : Set ℝ} (hV : IsOpen V) (hne : V.Nonempty)
    (hF : F.Finite) : ∃ t ∈ V, t ∉ F := by
  obtain ⟨a, b, hab, hsub⟩ := hV.exists_Ioo_subset hne
  obtain ⟨t, ht, htt⟩ := ((Ioo_infinite hab).sdiff hF).nonempty
  exact ⟨t, hsub ht, htt⟩

def vertical (P : Set (Bits × ℝ)) (x : Bits) : Set ℝ := (fun t => (x, t)) ⁻¹' P

lemma isOpen_vertical {P : Set (Bits × ℝ)} (hP : IsOpen P) (x : Bits) :
    IsOpen (vertical P x) :=
  hP.preimage (continuous_const.prodMk continuous_id)

lemma projection_cover {f : Bits → ℝ} {U : Set Bits} {u v : ℝ} {P Q : Set (Bits × ℝ)}
    (huv : u < v) (hcover : P ∪ Q = (U ×ˢ Ioo u v) \ graphOf f) :
    U ⊆ Prod.fst '' P ∪ Prod.fst '' Q := by
  intro x hx
  obtain ⟨t, ht, htF⟩ := exists_avoiding_finite isOpen_Ioo (nonempty_Ioo.mpr huv)
    (graph_fiber_finite f x)
  have hpq : (x, t) ∈ P ∪ Q := hcover.symm ▸ ⟨⟨hx, ht⟩, htF⟩
  exact hpq.elim (fun hp => Or.inl ⟨_, hp, rfl⟩) (fun hq => Or.inr ⟨_, hq, rfl⟩)

lemma no_mixed_special {f : Bits → ℝ} (hf : Continuous f) (hinj : Function.Injective f)
    {U : Set Bits} {u v : ℝ} {P Q : Set (Bits × ℝ)} (hP : IsOpen P) (hQ : IsOpen Q)
    (hPQ : Disjoint P Q) (hcover : P ∪ Q = (U ×ˢ Ioo u v) \ graphOf f)
    (hU : IsOpen U) {n : ℕ} (hn : Nat.testBit n ∈ U)
    (hp : Nat.testBit n ∈ Prod.fst '' P) (hq : Nat.testBit n ∈ Prod.fst '' Q) : False := by
  let x := Nat.testBit n
  let Pv := vertical P x
  let Qv := vertical Q x
  have hvP : IsOpen Pv := isOpen_vertical hP x
  have hvQ : IsOpen Qv := isOpen_vertical hQ x
  have hPS : P ⊆ (U ×ˢ Ioo u v) \ graphOf f := hcover ▸ subset_union_left
  have hQS : Q ⊆ (U ×ˢ Ioo u v) \ graphOf f := hcover ▸ subset_union_right
  have hcovered : Ioo u v ⊆ closure Pv ∪ closure Qv := by
    intro t ht
    rw [← closure_union, mem_closure_iff]
    intro W hW hWt
    obtain ⟨r, hr, hrF⟩ := exists_avoiding_finite (hW.inter isOpen_Ioo)
      ⟨t, hWt, ht⟩ (graph_fiber_finite f x)
    have hr' : (x, r) ∈ P ∪ Q := hcover.symm ▸ ⟨⟨hn, hr.2⟩, hrF⟩
    exact ⟨r, hr.1, hr'⟩
  obtain ⟨⟨xp, tp⟩, htp, hp'⟩ := hp
  obtain ⟨⟨xq, tq⟩, htq, hq'⟩ := hq
  change xp = x at hp'
  change xq = x at hq'
  subst xp xq
  obtain ⟨t, ht, htP, htQ⟩ := isPreconnected_closed_iff.mp (isPreconnected_Ioo (a := u) (b := v))
    _ _ isClosed_closure isClosed_closure hcovered
    ⟨tp, (hPS htp).1.2, subset_closure htp⟩ ⟨tq, (hQS htq).1.2, subset_closure htq⟩
  have hD : (x, t) ∈ graphOf f := by
    by_contra h
    have hh : (x, t) ∈ P ∪ Q := hcover.symm ▸ ⟨⟨hn, ht⟩, h⟩
    rcases hh with h | h
    · obtain ⟨r, hrP, hrQ⟩ := mem_closure_iff.mp htQ Pv hvP h
      exact Set.disjoint_left.mp hPQ hrP hrQ
    · obtain ⟨r, hrQ, hrP⟩ := mem_closure_iff.mp htP Qv hvQ h
      exact Set.disjoint_left.mp hPQ hrP hrQ
  obtain ⟨a, b, hat, htb, hav⟩ := graph_avoidance hf hinj hD
  let V := Ioo a b ∩ Ioo u v
  have hV : IsOpen V := isOpen_Ioo.inter isOpen_Ioo
  obtain ⟨r, hrV, hrP⟩ := mem_closure_iff.mp htP V hV ⟨⟨hat, htb⟩, ht⟩
  obtain ⟨s, hsV, hsQ⟩ := mem_closure_iff.mp htQ V hV ⟨⟨hat, htb⟩, ht⟩
  obtain ⟨Up, Vp, hUp, _, hxUp, hrVp, hsubP⟩ := isOpen_prod_iff.mp hP x r hrP
  obtain ⟨Uq, Vq, hUq, _, hxUq, hsVq, hsubQ⟩ := isOpen_prod_iff.mp hQ x s hsQ
  obtain ⟨z, hz, hza⟩ := hav (U ∩ Up ∩ Uq) ((hU.inter hUp).inter hUq) ⟨⟨hn, hxUp⟩, hxUq⟩
  let J := Icc (min r s) (max r s)
  have hrJ : r ∈ J := ⟨min_le_left _ _, le_max_left _ _⟩
  have hsJ : s ∈ J := ⟨min_le_right _ _, le_max_right _ _⟩
  have hJ : J ⊆ vertical P z ∪ vertical Q z := by
    intro w hw
    have hlt : u < min r s := lt_min hrV.2.1 hsV.2.1
    have hgt : max r s < v := max_lt hrV.2.2 hsV.2.2
    have hlt' : a ≤ min r s := le_min hrV.1.1.le hsV.1.1.le
    have hgt' : max r s ≤ b := max_le hrV.1.2.le hsV.1.2.le
    change (z, w) ∈ P ∪ Q
    exact hcover.symm ▸
      ⟨⟨hz.1.1, hlt.trans_le hw.1, hw.2.trans_lt hgt⟩, hza w ⟨hlt'.trans hw.1, hw.2.trans hgt'⟩⟩
  have hd : Disjoint (vertical P z) (vertical Q z) :=
    Set.disjoint_left.mpr fun _ h1 h2 => Set.disjoint_left.mp hPQ h1 h2
  rcases isPreconnected_Icc.subset_or_subset (isOpen_vertical hP z) (isOpen_vertical hQ z)
      hd hJ with h | h
  · exact Set.disjoint_left.mp hPQ (h hsJ) (hsubQ ⟨hz.2, hsVq⟩)
  · exact Set.disjoint_left.mp hPQ (hsubP ⟨hz.1.2, hrVp⟩) (h hrJ)

lemma no_overlap_in_box {f : Bits → ℝ} (hf : Continuous f) (hinj : Function.Injective f)
    {U : Set Bits} (hU : IsOpen U) {u v : ℝ} (huv : u < v)
    {P Q : Set (Bits × ℝ)} (hP : IsOpen P) (hQ : IsOpen Q) (hd : Disjoint P Q)
    (hcover : P ∪ Q = (U ×ˢ Ioo u v) \ graphOf f)
    {x : Bits} {t : ℝ} (hx : x ∈ U)
    (hp : (x, t) ∈ closure P) (hq : (x, t) ∈ closure Q) : False := by
  have hPo := isOpenMap_fst _ hP
  have hQo := isOpenMap_fst _ hQ
  have hdis : Disjoint (Prod.fst '' P) (Prod.fst '' Q) := by
    refine Set.disjoint_left.mpr fun z hzp hzq => ?_
    obtain ⟨n, hnP, hnQ⟩ := exists_special_mem (hPo.inter hQo) ⟨hzp, hzq⟩
    obtain ⟨w, hw, hw'⟩ := hnP
    have hwu : w.1 ∈ U := (show w ∈ (U ×ˢ Ioo u v) \ graphOf f from
      hcover ▸ Or.inl hw).1.1
    exact no_mixed_special hf hinj hP hQ hd hcover hU (hw' ▸ hwu) ⟨w, hw, hw'⟩ hnQ
  rcases projection_cover huv hcover hx with hxP | hxQ
  · obtain ⟨w, hw, hwQ⟩ := mem_closure_iff.mp hq ((Prod.fst '' P) ×ˢ (univ : Set ℝ))
      (hPo.prod isOpen_univ) ⟨hxP, mem_univ _⟩
    exact Set.disjoint_left.mp hdis hw.1 ⟨w, hwQ, rfl⟩
  · obtain ⟨w, hw, hwP⟩ := mem_closure_iff.mp hp ((Prod.fst '' Q) ×ˢ (univ : Set ℝ))
      (hQo.prod isOpen_univ) ⟨hxQ, mem_univ _⟩
    exact Set.disjoint_left.mp hdis ⟨w, hwP, rfl⟩ hw.1

def chartR (k : ℕ) (z : Bits × ℝ) : BH :=
  chart k z.1 (projIcc 0 1 zero_le_one z.2)

lemma continuous_chartR (k : ℕ) : Continuous (chartR k) := by
  have h : Continuous (projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
  exact (continuous_chart k).comp (continuous_fst.prodMk (h.comp continuous_snd))

def strip : Set (Bits × ℝ) := univ ×ˢ Ioo 0 1

def level (k : ℕ) : Set BH := (fun x : BH => x.1 k) ⁻¹' Ioo 0 1

lemma isOpen_strip : IsOpen strip := isOpen_univ.prod isOpen_Ioo

lemma isOpen_level (k : ℕ) : IsOpen (level k) := isOpen_Ioo.preimage (continuous_bhCoord k)

lemma chartR_coord {k : ℕ} {z : Bits × ℝ} (hz : z.2 ∈ Icc (0 : ℝ) 1) :
    (chartR k z).1 k = z.2 := by
  rw [chartR, projIcc_of_mem _ hz, chart_coord_self]

lemma chartR_bits {k : ℕ} {z : Bits × ℝ} (hz : z ∈ strip) :
    bitsAt k (chartR k z) = z.1 := by
  rw [chartR, projIcc_of_mem _ (Ioo_subset_Icc_self hz.2)]
  exact bitsAt_chart _ _ hz.2

lemma chartR_mem_level {k : ℕ} {z : Bits × ℝ} (hz : z ∈ strip) : chartR k z ∈ level k := by
  change (chartR k z).1 k ∈ Ioo 0 1
  rw [chartR_coord (Ioo_subset_Icc_self hz.2)]
  exact hz.2

lemma level_in_chart {k : ℕ} {x : BH} (_hx : x ∈ level k) :
    chartR k (bitsAt k x, x.1 k) = x := by
  unfold chartR
  rw [projIcc_of_mem _ (bh_mem_Icc x k), chart_bitsAt]

lemma chartR_injOn (k : ℕ) : InjOn (chartR k) strip := by
  intro x hx y hy he
  apply Prod.ext
  · simpa only [chartR_bits hx, chartR_bits hy] using congrArg (bitsAt k) he
  · simpa only [chartR_coord (Ioo_subset_Icc_self hx.2), chartR_coord (Ioo_subset_Icc_self hy.2)]
      using congrArg (fun x : BH => x.1 k) he

lemma coord_ne_half {k : ℕ} {x : BH} (hx : x ∈ level k) (j : ℕ) :
    x.1 (k + j + 1) ≠ 1 / 2 := by
  have hmid : x.1 (k + j) ∈ Ioo (0 : ℝ) 1 := by
    rw [← chart_bitsAt k x, chart_coord_add]
    exact chartAux_mem_Ioo _ hx j
  intro he
  have h := bh_tent x (k+j)
  rw [he, tent_half] at h
  exact hmid.2.ne h.symm

lemma continuous_bitsAt_level (k : ℕ) : Continuous (fun x : level k => bitsAt k x.1) := by
  rw [continuous_pi_iff]
  intro j
  rw [continuous_bool_rng true]
  have hc := (continuous_bhCoord (k + j + 1)).comp
    (continuous_subtype_val : Continuous (Subtype.val : level k → BH))
  have htrue : (fun x : level k => bitsAt k x.1 j) ⁻¹' {true} =
      {x | (1 / 2 : ℝ) < x.1.1 (k + j + 1)} := by
    ext x; simp [bitsAt]
  rw [htrue]
  refine ⟨?_, isOpen_lt continuous_const hc⟩
  rw [← isOpen_compl_iff, show {x : level k | (1 / 2 : ℝ) < x.1.1 (k + j + 1)}ᶜ =
      {x | x.1.1 (k + j + 1) < (1 / 2 : ℝ)} by
    ext x
    simp only [mem_compl_iff, mem_ofPred_eq, not_lt]
    exact ⟨fun h => lt_of_le_of_ne h (coord_ne_half x.2 j), le_of_lt⟩]
  exact isOpen_lt hc continuous_const

/-- Product coordinates on the open set where the height lies in the open unit interval. -/
def chartHomeo (k : ℕ) : strip ≃ₜ level k where
  toFun z := ⟨chartR k z.1, chartR_mem_level z.2⟩
  invFun x := ⟨(bitsAt k x.1, x.1.1 k), mem_univ _, x.2⟩
  left_inv z := Subtype.ext (Prod.ext (chartR_bits z.2) (chartR_coord (Ioo_subset_Icc_self z.2.2)))
  right_inv x := Subtype.ext (level_in_chart x.2)
  continuous_toFun := ((continuous_chartR k).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_bitsAt_level k).prodMk
    ((continuous_bhCoord k).comp continuous_subtype_val)).subtype_mk _

lemma isOpen_chartR_image {O : Set (Bits × ℝ)} (hO : IsOpen O) (hsub : O ⊆ strip) (k : ℕ) :
    IsOpen (chartR k '' O) := by
  let g : strip → BH := fun z => (chartHomeo k z).1
  have hg : IsOpenMap g := (isOpen_level k).isOpenEmbedding_subtypeVal.isOpenMap.comp
    (chartHomeo k).isOpenMap
  convert hg (Subtype.val ⁻¹' O) (hO.preimage continuous_subtype_val) using 1
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, hsub hz⟩, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z.1, hz, rfl⟩

abbrev RationalBand := {ab : ℚ × ℚ // 0 < ab.1 ∧ ab.1 < ab.2 ∧ ab.2 < 1}

def height (ab : RationalBand) (y : Bits) : ℝ :=
  (ab.1.1 : ℝ) + ((ab.1.2 : ℝ) - (ab.1.1 : ℝ)) * cantorVal y

lemma continuous_height (ab : RationalBand) : Continuous (height ab) := by
  exact continuous_const.add (continuous_const.mul continuous_cantorVal)

lemma height_injective (ab : RationalBand) : Function.Injective (height ab) := by
  intro x y he
  apply cantorVal_injective
  unfold height at he
  have hlt : (ab.1.1 : ℝ) < (ab.1.2 : ℝ) := by exact_mod_cast ab.2.2.1
  exact mul_left_cancel₀ (sub_ne_zero.mpr hlt.ne') (add_left_cancel he)

lemma height_bounds (ab : RationalBand) (y : Bits) :
    height ab y ∈ Icc (ab.1.1 : ℝ) (ab.1.2 : ℝ) := by
  have hlt : (ab.1.1 : ℝ) < (ab.1.2 : ℝ) := by exact_mod_cast ab.2.2.1
  have h1 := cantorVal_nonneg y
  have h2 := cantorVal_le_one y
  unfold height
  constructor <;> nlinarith

lemma graph_height_in_strip (ab : RationalBand) : graphOf (height ab) ⊆ strip := by
  rintro ⟨x, t⟩ ht
  rcases mem_graphOf.mp ht with ⟨y, _, rfl⟩
  have h0 : (0 : ℝ) < (ab.1.1 : ℝ) := by exact_mod_cast ab.2.1
  have h1 : (ab.1.2 : ℝ) < 1 := by exact_mod_cast ab.2.2.2
  exact ⟨mem_univ _, h0.trans_le (height_bounds ab y).1, (height_bounds ab y).2.trans_lt h1⟩

abbrev Index := ℕ × RationalBand

def obstacle (i : Index) : Set BH := chartR i.1 '' graphOf (height i.2)

lemma isClosed_obstacle (i : Index) : IsClosed (obstacle i) :=
  ((isCompact_graphOf (continuous_height i.2)).image (continuous_chartR i.1)).isClosed

lemma preimage_obstacle_on_strip {k : ℕ} {ab : RationalBand} {z : Bits × ℝ} (hz : z ∈ strip) :
    chartR k z ∈ obstacle (k, ab) ↔ z ∈ graphOf (height ab) := by
  constructor
  · rintro ⟨w, hw, he⟩
    rwa [← chartR_injOn k (graph_height_in_strip ab hw) hz he]
  · exact fun h => ⟨z, h, rfl⟩

lemma dense_obstacle_compl (i : Index) : Dense (obstacle i)ᶜ := by
  rw [dense_iff_inter_open]
  intro O hO hne
  obtain ⟨p, hp⟩ := hne
  by_cases hm : p ∈ obstacle i
  · obtain ⟨⟨x, t⟩, hgraph, rfl⟩ := hm
    have hc : Continuous (fun r : ℝ => chartR i.1 (x, r)) :=
      (continuous_chartR i.1).comp (continuous_const.prodMk continuous_id)
    let V : Set ℝ := (fun r : ℝ => chartR i.1 (x, r)) ⁻¹' O ∩ Ioo 0 1
    have ht : t ∈ V := ⟨hp, (graph_height_in_strip i.2 hgraph).2⟩
    obtain ⟨r, hr, hnot⟩ := exists_avoiding_finite ((hO.preimage hc).inter isOpen_Ioo)
      ⟨t, ht⟩ (graph_fiber_finite (height i.2) x)
    exact ⟨chartR i.1 (x, r), hr.1,
      fun h => hnot ((preimage_obstacle_on_strip ⟨mem_univ _, hr.2⟩).mp h)⟩
  · exact ⟨p, hp, hm⟩

def witness : Set BH := ⋂ i : Index, (obstacle i)ᶜ

lemma dense_witness : Dense witness :=
  dense_iInter_of_isOpen (fun i => (isClosed_obstacle i).isOpen_compl) dense_obstacle_compl

lemma witness_not_obstacle {x : BH} (hx : x ∈ witness) (i : Index) : x ∉ obstacle i :=
  mem_iInter.mp hx i

lemma exists_obstacle_box {S : Set BH} (hS : IsClosed S) (hSn : S.Nonempty)
    (hcover : S ⊆ ⋃ i : Index, obstacle i) :
    ∃ (i : Index) (O : Set BH), IsOpen O ∧ (O ∩ S).Nonempty ∧ O ∩ S ⊆ obstacle i := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS.isCompact
  let : Nonempty S := hSn.to_subtype
  have hclosed (i : Index) : IsClosed ((Subtype.val : S → BH) ⁻¹' obstacle i) :=
    (isClosed_obstacle i).preimage continuous_subtype_val
  have hunion : (⋃ i : Index, (Subtype.val : S → BH) ⁻¹' obstacle i) = univ := by
    ext x
    constructor
    · simp
    · intro _
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover x.2)
      exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨i, hni⟩ := nonempty_interior_of_iUnion_of_closed hclosed hunion
  obtain ⟨O, hO, hOeq⟩ := (Topology.IsInducing.subtypeVal (t := S)).isOpen_iff.mp
    (isOpen_interior (s := (Subtype.val : S → BH) ⁻¹' obstacle i))
  refine ⟨i, O, hO, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hni
    exact ⟨x.1, ⟨show x ∈ Subtype.val ⁻¹' O from hOeq.symm ▸ hx, x.2⟩⟩
  · intro x hx
    have hi : (⟨x, hx.2⟩ : S) ∈ interior ((Subtype.val : S → BH) ⁻¹' obstacle i) :=
      hOeq ▸ (show (⟨x, hx.2⟩ : S) ∈ Subtype.val ⁻¹' O from hx.1)
    exact (interior_subset hi : (⟨x, hx.2⟩ : S) ∈ (Subtype.val : S → BH) ⁻¹' obstacle i)

lemma chart_near_witness {k : ℕ} {ab : RationalBand} {B : Set (Bits × ℝ)} (hB : IsOpen B)
    (hs : B ⊆ strip) {C D : Set BH} (hC : C ⊆ witness) (hCD : Disjoint C D)
    {z : Bits × ℝ} (hz : z ∈ B) (hc : chartR k z ∈ closure C) :
    z ∈ closure (B \ (chartR k ⁻¹' D ∪ graphOf (height ab))) := by
  rw [mem_closure_iff]
  intro R hR hzR
  have hO := isOpen_chartR_image (hR.inter hB) (inter_subset_right.trans hs) k
  obtain ⟨_, ⟨w, hw, rfl⟩, hwC⟩ :=
    mem_closure_iff.mp hc _ hO ⟨z, ⟨hzR, hz⟩, rfl⟩
  refine ⟨w, hw.1, hw.2, fun h => ?_⟩
  rcases h with h | h
  · exact Set.disjoint_left.mp hCD hwC h
  · exact witness_not_obstacle (hC hwC) (k, ab) ⟨w, h, rfl⟩

lemma isConnected_witness : IsConnected witness := by
  refine ⟨dense_witness.nonempty, isPreconnected_closed_iff.mpr ?_⟩
  intro A' B' hA' hB' hcover hnA hnB
  by_contra h
  let A := closure (witness ∩ A')
  let B := closure (witness ∩ B')
  let S := A ∩ B
  have hA : IsClosed A := isClosed_closure
  have hB : IsClosed B := isClosed_closure
  have hcover' : A ∪ B = univ := by
    change closure (witness ∩ A') ∪ closure (witness ∩ B') = univ
    rw [← closure_union, ← inter_union_distrib_left,
      inter_eq_self_of_subset_left hcover, dense_witness.closure_eq]
  have hAs : A ⊆ A' := closure_minimal inter_subset_right hA'
  have hBs : B ⊆ B' := closure_minimal inter_subset_right hB'
  have hSn : S.Nonempty := by
    obtain ⟨x, _, hx⟩ := isPreconnected_closed_iff.mp isConnected_univ_BH.isPreconnected
      A B hA hB hcover'.ge
      (by rw [univ_inter]; exact hnA.closure) (by rw [univ_inter]; exact hnB.closure)
    exact ⟨x, hx⟩
  have hdis : Disjoint witness S :=
    Set.disjoint_left.mpr fun x hx hs => h ⟨x, hx, hAs hs.1, hBs hs.2⟩
  have hcoverS : S ⊆ ⋃ i : Index, obstacle i := by
    intro p hp
    have hn : p ∉ witness := fun hw => Set.disjoint_left.mp hdis hw hp
    by_contra hno
    exact hn (mem_iInter.mpr fun i hi => hno (mem_iUnion.mpr ⟨i, hi⟩))
  obtain ⟨⟨k, ab⟩, O, hO, ⟨p, hpO, hpS⟩, hsub⟩ := exists_obstacle_box (hA.inter hB) hSn hcoverS
  obtain ⟨⟨x, t⟩, hxt, rfl⟩ := hsub ⟨hpO, hpS⟩
  let E := chartR k ⁻¹' O ∩ strip
  have hE : IsOpen E := (hO.preimage (continuous_chartR k)).inter isOpen_strip
  obtain ⟨U, V, hU, hV, hx, ht, hbox⟩ := isOpen_prod_iff.mp hE x t
    ⟨hpO, graph_height_in_strip ab hxt⟩
  obtain ⟨u, v, ⟨hu, hv⟩, hsubV⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hV.mem_nhds ht)
  let Box := U ×ˢ Ioo u v
  have hboxE : Box ⊆ E := fun z hz => hbox ⟨hz.1, hsubV hz.2⟩
  have hBox : IsOpen Box := hU.prod isOpen_Ioo
  let P := Box \ (chartR k ⁻¹' B ∪ graphOf (height ab))
  let Q := Box \ (chartR k ⁻¹' A ∪ graphOf (height ab))
  have hG : IsClosed (graphOf (height ab)) := (isCompact_graphOf (continuous_height ab)).isClosed
  have hP : IsOpen P := hBox.sdiff ((hB.preimage (continuous_chartR k)).union hG)
  have hQ : IsOpen Q := hBox.sdiff ((hA.preimage (continuous_chartR k)).union hG)
  have hd : Disjoint P Q := by
    refine Set.disjoint_left.mpr fun z hzP hzQ => ?_
    have hc : chartR k z ∈ A ∪ B := hcover'.symm ▸ mem_univ _
    exact hc.elim (fun hA' => hzQ.2 (Or.inl hA')) (fun hB' => hzP.2 (Or.inl hB'))
  have heq : P ∪ Q = Box \ graphOf (height ab) := by
    ext z
    constructor
    · rintro (hp | hq)
      · exact ⟨hp.1, fun h' => hp.2 (Or.inr h')⟩
      · exact ⟨hq.1, fun h' => hq.2 (Or.inr h')⟩
    · intro hz
      by_cases hb : chartR k z ∈ B
      · right
        refine ⟨hz.1, ?_⟩
        rintro (ha | hg)
        · have hh := hsub ⟨(hboxE hz.1).1, ha, hb⟩
          exact hz.2 ((preimage_obstacle_on_strip (hboxE hz.1).2).mp hh)
        · exact hz.2 hg
      · exact Or.inl ⟨hz.1, fun h' => h'.elim hb hz.2⟩
  have hp : (x, t) ∈ closure P :=
    chart_near_witness (ab := ab) hBox (hboxE.trans inter_subset_right) inter_subset_left
      (Set.disjoint_left.mpr fun w hw hwB => h ⟨w, hw.1, hw.2, hBs hwB⟩)
      ⟨hx, hu, hv⟩ hpS.1
  have hq : (x, t) ∈ closure Q :=
    chart_near_witness (ab := ab) hBox (hboxE.trans inter_subset_right) inter_subset_left
      (Set.disjoint_left.mpr fun w hw hwA => h ⟨w, hw.1, hAs hwA, hw.2⟩)
      ⟨hx, hu, hv⟩ hpS.2
  exact no_overlap_in_box (continuous_height ab) (height_injective ab) hU (hu.trans hv)
    hP hQ hd heq hx hp hq

lemma fiber_coord_injOn (k : ℕ) (x : Bits) : InjOn (fun z : BH => z.1 k) (arcFiber k x) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
  simp only [chart_coord_self] at hab
  rw [show a = b from Subtype.ext hab]

lemma fiber_no_nontrivial {H : Set BH} (hH : H ⊆ witness) (hc : IsPreconnected H)
    {k : ℕ} {x : Bits} (hf : H ⊆ arcFiber k x) : H.Subsingleton := by
  intro p hp q hq
  by_contra hne
  let a := p.1 k
  let b := q.1 k
  have hab : a ≠ b := fun h => hne (fiber_coord_injOn k x (hf hp) (hf hq) h)
  have hlt : min a b < max a b := min_lt_max.mpr hab
  obtain ⟨u, hu, hu'⟩ := exists_rat_btwn hlt
  obtain ⟨v, hv, hv'⟩ := exists_rat_btwn hu'
  have hab0 : 0 ≤ min a b := le_min (bh_mem_Icc p k).1 (bh_mem_Icc q k).1
  have hab1 : max a b ≤ 1 := max_le (bh_mem_Icc p k).2 (bh_mem_Icc q k).2
  let ab : RationalBand := ⟨(u, v), by exact_mod_cast hab0.trans_lt hu,
    by exact_mod_cast hv, by exact_mod_cast hv'.trans_le hab1⟩
  obtain ⟨y, hy⟩ := exists_mask x
  let t := height ab y
  have ht : t ∈ Ioo (min a b) (max a b) :=
    ⟨hu.trans_le (height_bounds ab y).1, (height_bounds ab y).2.trans_lt hv'⟩
  have ht01 : t ∈ Icc (0 : ℝ) 1 :=
    ⟨hab0.trans ht.1.le, ht.2.le.trans hab1⟩
  have himg := hc.image (fun z : BH => z.1 k) (continuous_bhCoord k).continuousOn
  have hi := himg.ordConnected.uIcc_subset (show a ∈ (fun z : BH => z.1 k) '' H from ⟨p, hp, rfl⟩)
    (show b ∈ (fun z : BH => z.1 k) '' H from ⟨q, hq, rfl⟩)
  obtain ⟨r, hr, hr'⟩ := hi ⟨ht.1.le, ht.2.le⟩
  have hcF : chartR k (x, t) ∈ arcFiber k x := ⟨projIcc 0 1 zero_le_one t, rfl⟩
  have hre : r = chartR k (x, t) :=
    fiber_coord_injOn k x (hf hr) hcF (hr'.trans (chartR_coord (k := k) (z := (x, t)) ht01).symm)
  exact witness_not_obstacle (hH hr) (k, ab)
    ⟨(x, t), mem_graphOf.mpr ⟨y, hy, rfl⟩, hre.symm⟩

lemma dense_of_nontrivial_connected_subset {H : Set BH} (hH : H ⊆ witness)
    (hc : IsConnected H) (hn : H.Nontrivial) : closure H = univ := by
  by_contra hproper
  obtain ⟨k, x, hx⟩ := proper_subcontinuum_subset_fiber isClosed_closure hc.closure hproper
  exact hn.not_subsingleton (fiber_no_nontrivial hH hc.isPreconnected (subset_closure.trans hx))

lemma infinite_witness : witness.Infinite := by
  intro hf
  have heq := hf.isClosed.closure_eq.symm.trans dense_witness.closure_eq
  apply (Ioo_infinite (show (0 : ℝ) < 1 by norm_num))
  have hsub : Ioo (0 : ℝ) 1 ⊆ (fun x : BH => x.1 0) '' witness := by
    intro t ht
    refine ⟨chartR 0 (fun _ => false, t), heq.symm ▸ mem_univ _, ?_⟩
    exact chartR_coord (Ioo_subset_Icc_self ht)
  exact (hf.image _).subset hsub

lemma closedEmbedding_embedBH : Topology.IsClosedEmbedding embedBH :=
  isEmbedding_embedBH.continuous.isClosedEmbedding isEmbedding_embedBH.injective

lemma isGDelta_planar_witness : IsGδ (embedBH '' witness) := by
  have heq : embedBH '' witness =
      range embedBH ∩ ⋂ i : Index, (embedBH '' obstacle i)ᶜ := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, rfl⟩, mem_iInter.mpr fun i h => ?_⟩
      obtain ⟨y, hy, he⟩ := h
      exact witness_not_obstacle hx i (closedEmbedding_embedBH.injective he ▸ hy)
    · rintro ⟨⟨x, rfl⟩, hx⟩
      refine ⟨x, mem_iInter.mpr fun i hi => ?_, rfl⟩
      exact mem_iInter.mp hx i ⟨x, hi, rfl⟩
  rw [heq]
  exact closedEmbedding_embedBH.isClosed_range.isGδ.inter (IsGδ.iInter_of_isOpen fun i =>
    (closedEmbedding_embedBH.isClosedMap _ (isClosed_obstacle i)).isOpen_compl)

lemma planar_no_such_point {H : Set (EuclideanSpace ℝ (Fin 2))} (hH : H ⊆ embedBH '' witness)
    (hc : IsConnected H) (hn : H.Infinite) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ embedBH '' witness) : p ∈ closure (H \ {p}) := by
  let e := embedBH
  let T := e ⁻¹' H
  have hrange : H ⊆ range e := hH.trans (image_subset_range _ _)
  have heq : e '' T = H := image_preimage_eq_of_subset hrange
  have hT : T ⊆ witness := by
    intro x hx
    obtain ⟨y, hy, he⟩ := hH hx
    exact closedEmbedding_embedBH.injective he ▸ hy
  have hTc : IsConnected T :=
    hc.preimage_of_isClosedMap closedEmbedding_embedBH.injective
      closedEmbedding_embedBH.isClosedMap hrange
  have hTi : T.Infinite := fun hf => hn (heq ▸ hf.image e)
  have hclosure : closure H = range e := by
    calc
      closure H = closure (embedBH '' T) := congrArg closure heq.symm
      _ = embedBH '' closure T := closedEmbedding_embedBH.closure_image_eq T
      _ = range e := by rw [dense_of_nontrivial_connected_subset hT hTc hTi.nontrivial, image_univ]
  let S := embedBH '' witness
  have hS : IsConnected S :=
    isConnected_witness.image _ closedEmbedding_embedBH.continuous.continuousOn
  let C := closure (H \ {p})
  have hcover : S ⊆ C ∪ {p} := by
    calc
      S ⊆ closure H := hclosure.symm ▸ image_subset_range _ _
      _ ⊆ C ∪ {p} := closure_minimal (fun x hx => by
        by_cases he : x = p
        · exact Or.inr he
        · exact Or.inl (subset_closure ⟨hx, he⟩))
        (isClosed_closure.union isClosed_singleton)
  obtain ⟨q, hq, hqp⟩ := (hn.sdiff (finite_singleton p)).nonempty
  obtain ⟨z, _, hzC, hzp⟩ := isPreconnected_closed_iff.mp hS.isPreconnected
    C {p} isClosed_closure isClosed_singleton hcover
    ⟨q, hH hq, subset_closure ⟨hq, hqp⟩⟩ ⟨p, hp, rfl⟩
  change z = p at hzp
  subst z
  exact hzC

end
end OMA.P_mo_33928

open OMA.P_mo_33928

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_33928.main) := by
  intro h
  obtain ⟨H, p, hH, hi, hc, hp, hnot⟩ :=
    h (EuclideanSpace ℝ (Fin 2)) (embedBH '' witness)
      (infinite_witness.image closedEmbedding_embedBH.injective.injOn)
      (isConnected_witness.image _ closedEmbedding_embedBH.continuous.continuousOn)
      isGDelta_planar_witness
  exact hnot (planar_no_such_point hH.le hc hi hp)
