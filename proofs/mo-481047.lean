import OMAStatements.S_mo_481047
import Mathlib

-- Problem: Moment ratio problem for a non-negative random variable
-- Statement: statements/mo-481047.lean (declaration OMA.S_mo_481047.main)
-- Credit: @mjkang-estrella

/-! The statement says that no non-negative random variable `U` with all moments finite satisfies
`E[U^k 1_{U ≥ (k+1)/2}] / E[U^k] = 1/2` for every `k`. It is false: such a `U` exists, and can even be
taken strictly positive (a discrete law on the points `(2j+1)/4`, following the answers
https://mathoverflow.net/a/481428 and https://mathoverflow.net/a/481447). -/

open Finset

namespace OMAMomentRatio

/-- A finite law `q` supported on `{0, ..., m}` with the balance property for every `k < m`. -/
def Bal (y : ℕ → ℝ) (m : ℕ) (q : ℕ → ℝ) : Prop :=
  (∀ j, 0 ≤ q j) ∧ (∀ j, m < j → q j = 0) ∧ (∑ j ∈ range (m + 1), q j = 1) ∧
  ∀ k < m, 2 * ∑ j ∈ range (k + 1), q j * y j ^ k = ∑ j ∈ range (m + 1), q j * y j ^ k

lemma bal_base (y : ℕ → ℝ) : Bal y 1 (fun j => if j ≤ 1 then 1 / 2 else 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j; show 0 ≤ (if j ≤ 1 then (1 / 2 : ℝ) else 0); split_ifs <;> norm_num
  · intro j hj; simp [show ¬ j ≤ 1 by omega]
  · simp [sum_range_succ]; norm_num
  · intro k hk
    have : k = 0 := by omega
    subst this
    simp [sum_range_succ]; norm_num

lemma bal_step (n : ℕ)
    (IH : ∀ y : ℕ → ℝ, (∀ j, 0 < y j) → Monotone y → ∃ q, Bal y (n + 1) q)
    (y : ℕ → ℝ) (hy : ∀ j, 0 < y j) (hmono : Monotone y) : ∃ r, Bal y (n + 2) r := by
  obtain ⟨p, hp0, hps, hp1, hpb⟩ := IH y hy hmono
  set y' : ℕ → ℝ := fun j => if j < n + 1 then y j else y (j + 1) with hy'
  have hy'pos : ∀ j, 0 < y' j := by
    intro j; simp only [hy']; split_ifs <;> exact hy _
  have hy'mono : Monotone y' := by
    intro i j hij
    simp only [hy']
    split_ifs with h1 h2 h2
    · exact hmono hij
    · exact hmono (by omega)
    · omega
    · exact hmono (by omega)
  obtain ⟨q, hq0, hqs, hq1, hqb⟩ := IH y' hy'pos hy'mono
  set q' : ℕ → ℝ := fun j => if j < n + 1 then q j else if j = n + 1 then 0 else q (j - 1)
    with hq'
  have hq'0 : ∀ j, 0 ≤ q' j := by
    intro j; simp only [hq']; split_ifs
    · exact hq0 _
    · exact le_refl _
    · exact hq0 _
  have hq's : ∀ j, n + 2 < j → q' j = 0 := by
    intro j hj; simp only [hq']
    rw [if_neg (by omega), if_neg (by omega)]
    exact hqs _ (by omega)
  have hlow : ∀ k, k ≤ n + 1 →
      ∑ j ∈ range (k + 1), q' j * y j ^ k = ∑ j ∈ range k, q j * y' j ^ k +
        (if k < n + 1 then q k * y' k ^ k else 0) := by
    intro k hk
    rw [sum_range_succ]
    congr 1
    · apply sum_congr rfl
      intro j hj
      have : j < n + 1 := by simp at hj; omega
      simp only [hq', hy', if_pos this]
    · by_cases hkn : k < n + 1
      · simp only [hq', hy', if_pos hkn]
      · have : k = n + 1 := by omega
        subst this
        simp only [hq', if_neg (lt_irrefl _), if_true, zero_mul]
  have hlow' : ∀ k, k < n + 1 →
      ∑ j ∈ range (k + 1), q' j * y j ^ k = ∑ j ∈ range (k + 1), q j * y' j ^ k := by
    intro k hk
    rw [hlow k (by omega), if_pos hk, sum_range_succ]
  have htot : ∀ k, ∑ j ∈ range (n + 2 + 1), q' j * y j ^ k =
      ∑ j ∈ range (n + 1 + 1), q j * y' j ^ k := by
    intro k
    rw [sum_range_succ, sum_range_succ, sum_range_succ (n := n + 1)]
    have h1 : ∑ j ∈ range (n + 1), q' j * y j ^ k = ∑ j ∈ range (n + 1), q j * y' j ^ k := by
      apply sum_congr rfl
      intro j hj
      have : j < n + 1 := by simpa using hj
      simp only [hq', hy', if_pos this]
    rw [h1]
    have h2 : q' (n + 1) = 0 := by simp [hq']
    have h3 : q' (n + 2) = q (n + 1) := by simp [hq']
    have h4 : y' (n + 1) = y (n + 2) := by simp [hy']
    rw [h2, h3, h4]; ring
  have ptot : ∀ k, ∑ j ∈ range (n + 2 + 1), p j * y j ^ k =
      ∑ j ∈ range (n + 1 + 1), p j * y j ^ k := by
    intro k
    rw [sum_range_succ (n := n + 2), hps (n + 2) (by omega)]
    simp
  -- the two imbalances at order n + 1
  set a : ℝ := 2 * ∑ j ∈ range (n + 1 + 1), p j * y j ^ (n + 1) -
      ∑ j ∈ range (n + 2 + 1), p j * y j ^ (n + 1) with ha
  set b : ℝ := 2 * ∑ j ∈ range (n + 1 + 1), q' j * y j ^ (n + 1) -
      ∑ j ∈ range (n + 2 + 1), q' j * y j ^ (n + 1) with hb
  have hp00 : p 0 = 1 / 2 := by
    have := hpb 0 (by omega)
    have h1' : ∑ j ∈ range (n + 1 + 1), p j * y j ^ 0 = 1 := by simpa using hp1
    rw [h1'] at this
    simp at this
    linarith
  have ha_pos : 0 < a := by
    have e : a = ∑ j ∈ range (n + 1 + 1), p j * y j ^ (n + 1) := by rw [ha, ptot]; ring
    rw [e]
    have hle : p 0 * y 0 ^ (n + 1) ≤ ∑ j ∈ range (n + 1 + 1), p j * y j ^ (n + 1) :=
      single_le_sum (f := fun j => p j * y j ^ (n + 1))
        (fun j _ => mul_nonneg (hp0 j) (pow_nonneg (hy j).le _)) (by simp)
    have : 0 < p 0 * y 0 ^ (n + 1) := by
      rw [hp00]; exact mul_pos (by norm_num) (pow_pos (hy 0) _)
    linarith
  have hb_nonpos : b ≤ 0 := by
    have e1 := hlow (n + 1) le_rfl
    rw [if_neg (lt_irrefl _), add_zero] at e1
    have e2 := htot (n + 1)
    rw [sum_range_succ (n := n + 1)] at e2
    have hy'n : y' (n + 1) = y (n + 2) := by simp [hy']
    rw [hy'n] at e2
    -- balance of q at order n
    have hb' := hqb n (by omega)
    rw [sum_range_succ (n := n + 1)] at hb'
    have hy'n' : y' (n + 1) = y (n + 2) := hy'n
    rw [hy'n'] at hb'
    -- S = q (n+1) * y (n+2) ^ n
    have hS : ∑ j ∈ range (n + 1), q j * y' j ^ n = q (n + 1) * y (n + 2) ^ n := by linarith
    have hle : ∑ j ∈ range (n + 1), q j * y' j ^ (n + 1) ≤
        (∑ j ∈ range (n + 1), q j * y' j ^ n) * y (n + 2) := by
      rw [sum_mul]
      apply sum_le_sum
      intro j hj
      have hj' : j < n + 1 := by simpa using hj
      have hyj : y' j ≤ y (n + 2) := by
        simp only [hy', if_pos hj']; exact hmono (by omega)
      rw [pow_succ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hyj
        (mul_nonneg (hq0 j) (pow_nonneg (hy'pos j).le _))
    rw [hS] at hle
    rw [hb, e1, e2]
    have : q (n + 1) * y (n + 2) ^ n * y (n + 2) = q (n + 1) * y (n + 2) ^ (n + 1) := by ring
    linarith
  -- interpolation
  set lam : ℝ := -b / (a - b) with hlam
  have hab : 0 < a - b := by linarith
  have hlam0 : 0 ≤ lam := div_nonneg (by linarith) hab.le
  have hlam1 : 0 ≤ 1 - lam := by
    have : 1 - lam = a / (a - b) := by rw [hlam]; field_simp; ring
    rw [this]; exact div_nonneg ha_pos.le hab.le
  have hcomb : lam * a + (1 - lam) * b = 0 := by
    rw [hlam]; field_simp; ring
  refine ⟨fun j => lam * p j + (1 - lam) * q' j, ?_, ?_, ?_, ?_⟩
  · intro j
    exact add_nonneg (mul_nonneg hlam0 (hp0 j)) (mul_nonneg hlam1 (hq'0 j))
  · intro j hj
    simp [hps j (by omega), hq's j hj]
  · have e1 : ∑ j ∈ range (n + 2 + 1), p j = 1 := by
      have := ptot 0; simp at this; rw [this]; simpa using hp1
    have e2 : ∑ j ∈ range (n + 2 + 1), q' j = 1 := by
      have := htot 0; simp at this; rw [this]; simpa using hq1
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, e1, e2]; ring
  · intro k hk
    have lin : ∀ K : ℕ, ∀ f : ℕ → ℝ,
        ∑ j ∈ range K, (lam * p j + (1 - lam) * q' j) * f j =
          lam * ∑ j ∈ range K, p j * f j + (1 - lam) * ∑ j ∈ range K, q' j * f j := by
      intro K f
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl; intro j _; ring
    rw [lin, lin]
    by_cases hkn : k < n + 1
    · have e1 := hpb k hkn
      rw [← ptot] at e1
      have e2 := hqb k hkn
      rw [← hlow' k hkn, ← htot] at e2
      rw [← e1, ← e2]; ring
    · have : k = n + 1 := by omega
      subst this
      have : lam * a + (1 - lam) * b = 0 := hcomb
      rw [ha, hb] at this
      linarith

theorem finite_law (n : ℕ) :
    ∀ y : ℕ → ℝ, (∀ j, 0 < y j) → Monotone y → ∃ q, Bal y (n + 1) q := by
  induction n with
  | zero => intro y _ _; exact ⟨_, bal_base y⟩
  | succ n ih => intro y hy hm; exact bal_step n ih y hy hm

open Filter Topology MeasureTheory

/-- The support points `x_j = (2j+1)/4`; `x_j ≥ (k+1)/2` exactly when `j > k`. -/
noncomputable def xs (j : ℕ) : ℝ := (2 * (j : ℝ) + 1) / 4

lemma xs_pos (j : ℕ) : 0 < xs j := by unfold xs; positivity

lemma xs_mono : Monotone xs := by
  intro i j hij
  unfold xs
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  linarith

/-- The dominating weights. -/
noncomputable def B (j : ℕ) : ℝ := 4 * (3 / 4 : ℝ) ^ j

lemma B_pos (j : ℕ) : 0 < B j := by unfold B; positivity

lemma bal_bound {n : ℕ} {q : ℕ → ℝ} (h : Bal xs (n + 1) q) (j : ℕ) : q j ≤ B j := by
  obtain ⟨h0, hs, h1, hb⟩ := h
  by_cases hj : n + 1 < j
  · rw [hs j hj]; exact (B_pos j).le
  replace hj : j ≤ n + 1 := not_lt.mp hj
  have hle1 : q j ≤ 1 := by
    rw [← h1]
    exact single_le_sum (f := q) (fun i _ => h0 i) (by simp; omega)
  by_cases hj2 : j < 2
  · have : (3 : ℝ) ≤ B j := by
      unfold B
      interval_cases j <;> norm_num
    linarith
  replace hj2 : 2 ≤ j := not_lt.mp hj2
  set k := (j - 2) / 2 with hk
  have hk1 : 2 * k + 2 ≤ j := by omega
  have hk2 : j ≤ 2 * k + 3 := by omega
  have hkn : k < n + 1 := by omega
  have hbal := hb k hkn
  have hsplit := sum_range_add_sum_Ico (fun i => q i * xs i ^ k)
    (show k + 1 ≤ n + 1 + 1 by omega)
  set L := ∑ i ∈ range (k + 1), q i * xs i ^ k with hL_def
  have hupper : ∑ i ∈ Ico (k + 1) (n + 1 + 1), q i * xs i ^ k = L := by linarith
  have hqj : q j * xs j ^ k ≤ L := by
    rw [← hupper]
    exact single_le_sum (f := fun i => q i * xs i ^ k)
      (fun i _ => mul_nonneg (h0 i) (pow_nonneg (xs_pos i).le _)) (by simp; omega)
  have hL : L ≤ (((k : ℝ) + 1) / 2) ^ k := by
    have h2 : L ≤ ∑ i ∈ range (k + 1), q i * (((k : ℝ) + 1) / 2) ^ k := by
      apply sum_le_sum; intro i hi
      have hi' : i ≤ k := by simp at hi; omega
      apply mul_le_mul_of_nonneg_left _ (h0 i)
      apply pow_le_pow_left₀ (xs_pos i).le
      unfold xs
      have : (i : ℝ) ≤ k := by exact_mod_cast hi'
      linarith
    have h3 : ∑ i ∈ range (k + 1), q i ≤ 1 := by
      rw [← h1]
      exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) (fun i _ _ => h0 i)
    rw [← sum_mul] at h2
    have : 0 ≤ (((k : ℝ) + 1) / 2) ^ k := by positivity
    nlinarith
  have hxj : (k : ℝ) + 1 ≤ xs j := by
    unfold xs
    have : (2 * k + 2 : ℝ) ≤ j := by exact_mod_cast hk1
    linarith
  have hqj2 : q j * ((k : ℝ) + 1) ^ k ≤ (1 / 2 : ℝ) ^ k * ((k : ℝ) + 1) ^ k := by
    calc q j * ((k : ℝ) + 1) ^ k ≤ q j * xs j ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hxj k) (h0 j)
      _ ≤ L := hqj
      _ ≤ (((k : ℝ) + 1) / 2) ^ k := hL
      _ = (1 / 2 : ℝ) ^ k * ((k : ℝ) + 1) ^ k := by rw [← mul_pow]; ring_nf
  have hqj3 : q j ≤ (1 / 2 : ℝ) ^ k := le_of_mul_le_mul_right hqj2 (by positivity)
  have hgeo : (1 / 2 : ℝ) ^ k ≤ B j := by
    unfold B
    calc (1 / 2 : ℝ) ^ k ≤ (9 / 16) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
      _ ≤ 4 * (3 / 4) ^ (2 * k + 3) := by
          rw [pow_add, pow_mul]
          have : (0 : ℝ) ≤ (9 / 16) ^ k := by positivity
          norm_num
          nlinarith
      _ ≤ 4 * (3 / 4) ^ j := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk2
  linarith

lemma summable_B_xs (k : ℕ) : Summable (fun j => B j * xs j ^ k) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) k (r := 3 / 4)
    (by rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num)
  have h' := (summable_nat_add_iff 1).mpr h
  refine Summable.of_nonneg_of_le (fun j => (mul_pos (B_pos j) (pow_pos (xs_pos j) _)).le)
    (fun j => ?_) (h'.mul_left (16 / 3))
  have hx : xs j ≤ (j : ℝ) + 1 := by
    unfold xs
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  have hx' : xs j ^ k ≤ ((j : ℝ) + 1) ^ k := pow_le_pow_left₀ (xs_pos j).le hx k
  have hg : (0 : ℝ) ≤ (3 / 4) ^ j := by positivity
  simp only [B]
  push_cast
  rw [pow_succ]
  nlinarith

theorem limit_law : ∃ a : ℕ → ℝ, (∀ j, 0 ≤ a j) ∧ (∀ j, a j ≤ B j) ∧ (∑' j, a j = 1) ∧
    ∀ k, 2 * ∑ j ∈ range (k + 1), a j * xs j ^ k = ∑' j, a j * xs j ^ k := by
  have hex : ∀ n, ∃ q, Bal xs (n + 1) q := fun n => finite_law n xs xs_pos xs_mono
  choose Q hQ using hex
  set S : Set (ℕ → ℝ) := Set.pi Set.univ (fun j => Set.Icc (0 : ℝ) (B j)) with hS_def
  have hS : IsCompact S := isCompact_univ_pi (fun j => isCompact_Icc)
  have hQS : ∀ n, Q n ∈ S := fun n => by
    simp only [hS_def, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
    exact fun j => ⟨(hQ n).1 j, bal_bound (hQ n) j⟩
  obtain ⟨a, haS, φ, hφ, hlim⟩ := hS.tendsto_subseq hQS
  have haS' : ∀ j, 0 ≤ a j ∧ a j ≤ B j := by
    intro j
    have := haS j (Set.mem_univ j)
    exact this
  have hcoord : ∀ j, Tendsto (fun n => Q (φ n) j) atTop (𝓝 (a j)) :=
    fun j => (tendsto_pi_nhds.1 hlim) j
  have htot : ∀ k, Tendsto (fun n => ∑' j, Q (φ n) j * xs j ^ k) atTop
      (𝓝 (∑' j, a j * xs j ^ k)) := by
    intro k
    apply tendsto_tsum_of_dominated_convergence (summable_B_xs k)
    · intro j; exact (hcoord j).mul_const _
    · apply Eventually.of_forall
      intro n j
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg ((hQ _).1 j) (pow_nonneg (xs_pos j).le _))]
      exact mul_le_mul_of_nonneg_right (bal_bound (hQ _) j) (pow_nonneg (xs_pos j).le _)
  have htsum_eq : ∀ n k, ∑' j, Q n j * xs j ^ k = ∑ j ∈ range (n + 1 + 1), Q n j * xs j ^ k := by
    intro n k
    apply tsum_eq_sum
    intro j hj
    simp only [mem_range, not_lt] at hj
    rw [(hQ n).2.1 j (by omega), zero_mul]
  have hlow : ∀ k, Tendsto (fun n => 2 * ∑ j ∈ range (k + 1), Q (φ n) j * xs j ^ k) atTop
      (𝓝 (2 * ∑ j ∈ range (k + 1), a j * xs j ^ k)) := by
    intro k
    apply Tendsto.const_mul
    apply tendsto_finsetSum
    intro j _
    exact (hcoord j).mul_const _
  have heq : ∀ k, 2 * ∑ j ∈ range (k + 1), a j * xs j ^ k = ∑' j, a j * xs j ^ k := by
    intro k
    apply tendsto_nhds_unique (hlow k)
    apply (htot k).congr'
    filter_upwards [eventually_ge_atTop k] with n hn
    rw [htsum_eq]
    have h2 : n ≤ φ n := hφ.id_le n
    have : k < φ n + 1 := by omega
    exact ((hQ (φ n)).2.2.2 k this).symm
  refine ⟨a, fun j => (haS' j).1, fun j => (haS' j).2, ?_, heq⟩
  have h1 : Tendsto (fun n => ∑' j, Q (φ n) j * xs j ^ 0) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr
    intro n
    rw [htsum_eq]
    simp only [pow_zero, mul_one]
    exact (hQ (φ n)).2.2.1.symm
  have := tendsto_nhds_unique (htot 0) h1
  simpa using this

theorem main_proof :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (U : Ω → ℝ),
      IsProbabilityMeasure P ∧ Measurable U ∧ (∀ ω, 0 < U ω) ∧
      (∀ k : ℕ, Integrable (fun ω => U ω ^ k) P) ∧
      ∀ k : ℕ,
        (∫ ω, {ω | ((k : ℝ) + 1) / 2 ≤ U ω}.indicator (fun ω => U ω ^ k) ω ∂P) /
          (∫ ω, U ω ^ k ∂P) = 1 / 2 := by
  obtain ⟨a, ha0, haB, ha1, hbal⟩ := limit_law
  have hsum : ∀ k, Summable (fun j => a j * xs j ^ k) := by
    intro k
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (ha0 j) (pow_nonneg (xs_pos j).le _))
      (fun j => ?_) (summable_B_xs k)
    exact mul_le_mul_of_nonneg_right (haB j) (pow_nonneg (xs_pos j).le _)
  have hsumA : Summable a := by simpa using hsum 0
  have hpmf : HasSum (fun j => ENNReal.ofReal (a j)) 1 := by
    have := ENNReal.ofReal_tsum_of_nonneg ha0 hsumA
    rw [ha1, ENNReal.ofReal_one] at this
    rw [this]
    exact ENNReal.summable.hasSum
  let p : PMF ℕ := ⟨fun j => ENNReal.ofReal (a j), hpmf⟩
  have hp : ∀ j, (p j).toReal = a j := fun j => ENNReal.toReal_ofReal (ha0 j)
  have hsing : ∀ j, p.toMeasure {j} = ENNReal.ofReal (a j) :=
    fun j => p.toMeasure_apply_singleton j (MeasurableSet.singleton j)
  have hint : ∀ f : ℕ → ℝ, (∀ j, 0 ≤ f j) → Summable (fun j => a j * f j) →
      Integrable f p.toMeasure := by
    intro f hf hs
    refine ⟨(measurable_from_nat (f := f)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hf), lintegral_countable']
    have e : ∀ j, ENNReal.ofReal (f j) * p.toMeasure {j} = ENNReal.ofReal (a j * f j) := by
      intro j
      rw [hsing, ← ENNReal.ofReal_mul (hf j), mul_comm]
    simp_rw [e]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (ha0 j) (hf j)) hs]
    exact ENNReal.ofReal_lt_top
  have hintk : ∀ k, Integrable (fun j => xs j ^ k) p.toMeasure :=
    fun k => hint _ (fun j => pow_nonneg (xs_pos j).le k) (hsum k)
  refine ⟨ℕ, inferInstance, p.toMeasure, xs, inferInstance, measurable_from_nat, xs_pos, hintk, ?_⟩
  intro k
  have hiff : ∀ j : ℕ, ((k : ℝ) + 1) / 2 ≤ xs j ↔ k < j := by
    intro j
    unfold xs
    constructor
    · intro h
      by_contra hh
      have : (j : ℝ) ≤ k := by exact_mod_cast not_lt.mp hh
      linarith
    · intro h
      have : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith
  have hind : ∀ j, {ω | ((k : ℝ) + 1) / 2 ≤ xs ω}.indicator (fun ω => xs ω ^ k) j =
      if k < j then xs j ^ k else 0 := by
    intro j
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hiff]
  set g : ℕ → ℝ := fun j => if k < j then xs j ^ k else 0 with hg
  have hg0 : ∀ j, 0 ≤ g j := by
    intro j; simp only [hg]; split_ifs
    · exact pow_nonneg (xs_pos j).le _
    · exact le_refl _
  have hgs : Summable (fun j => a j * g j) := by
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (ha0 j) (hg0 j)) (fun j => ?_) (hsum k)
    apply mul_le_mul_of_nonneg_left _ (ha0 j)
    simp only [hg]; split_ifs
    · exact le_refl _
    · exact pow_nonneg (xs_pos j).le _
  have hfun : (fun ω => {ω | ((k : ℝ) + 1) / 2 ≤ xs ω}.indicator (fun ω => xs ω ^ k) ω) = g := by
    funext j; rw [hind]
  rw [hfun, PMF.integral_eq_tsum _ _ (hint g hg0 hgs), PMF.integral_eq_tsum _ _ (hintk k)]
  simp only [hp, smul_eq_mul]
  -- split the total moment into the lower part (j ≤ k) and the upper part (j > k)
  set h : ℕ → ℝ := fun j => if j < k + 1 then a j * xs j ^ k else 0 with hh
  have hhs : ∑' j, h j = ∑ j ∈ range (k + 1), a j * xs j ^ k := by
    rw [tsum_eq_sum (s := range (k + 1))]
    · apply sum_congr rfl
      intro j hj
      simp only [hh, if_pos (mem_range.mp hj)]
    · intro j hj
      simp only [hh, if_neg (fun h' => hj (mem_range.mpr h'))]
  have hhsum : Summable h := by
    apply summable_of_ne_finset_zero (s := range (k + 1))
    intro j hj
    simp only [hh, if_neg (fun h' => hj (mem_range.mpr h'))]
  have hsplit : (fun j => a j * xs j ^ k) = fun j => h j + a j * g j := by
    funext j
    simp only [hh, hg]
    by_cases hjk : k < j
    · rw [if_neg (by omega), if_pos hjk]; ring
    · rw [if_pos (by omega), if_neg hjk]; ring
  have htot : ∑' j, a j * xs j ^ k = ∑ j ∈ range (k + 1), a j * xs j ^ k + ∑' j, a j * g j := by
    have e : ∑' j, a j * xs j ^ k = ∑' j, (h j + a j * g j) := congrArg tsum hsplit
    rw [e, hhsum.tsum_add hgs, hhs]
  -- positivity of the lower part
  have ha00 : a 0 = 1 / 2 := by
    have := hbal 0
    simp only [zero_add, range_one, sum_singleton, pow_zero, mul_one] at this
    rw [ha1] at this
    linarith
  have hLpos : 0 < ∑ j ∈ range (k + 1), a j * xs j ^ k := by
    have hle : a 0 * xs 0 ^ k ≤ ∑ j ∈ range (k + 1), a j * xs j ^ k :=
      single_le_sum (f := fun j => a j * xs j ^ k)
        (fun j _ => mul_nonneg (ha0 j) (pow_nonneg (xs_pos j).le _)) (by simp)
    have : 0 < a 0 * xs 0 ^ k := by
      rw [ha00]; exact mul_pos (by norm_num) (pow_pos (xs_pos 0) _)
    linarith
  have hb := hbal k
  rw [div_eq_iff (by linarith)]
  linarith

end OMAMomentRatio

open MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_481047.main) := by
  intro h
  apply h
  obtain ⟨Ω, mΩ, P, U, hP, hU, hpos, hint, hk⟩ := OMAMomentRatio.main_proof
  refine ⟨Ω, mΩ, P, hP, U, hU, fun ω => (hpos ω).le, hint, fun k => ?_⟩
  have e : (fun ω => U ω ^ k * (if ((k : ℝ) + 1) / 2 ≤ U ω then (1 : ℝ) else 0)) =
      (fun ω => {ω | ((k : ℝ) + 1) / 2 ≤ U ω}.indicator (fun ω => U ω ^ k) ω) := by
    funext ω
    by_cases hω : ((k : ℝ) + 1) / 2 ≤ U ω
    · simp [Set.indicator, hω]
    · simp [Set.indicator, hω]
  have hkk := hk k
  rw [← e] at hkk
  exact hkk
