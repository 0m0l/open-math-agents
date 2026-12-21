/-
SPDX-License-Identifier: Apache-2.0
Formal statement by max-otc (upstream commit cad6a90ab4264222f3446544b41d79cd7b068bc7).
Proof from @shubhamphal (PR #186173, commit d8fd71189362a3f455064fb9f5e40fd4d6619317).
Source: https://github.com/lefttosolve2/open-math-agents/blob/d8fd71189362a3f455064fb9f5e40fd4d6619317/proofs/oeis-a302495.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_oeis_a302495

namespace OeisA302495

/-! ### Public definitions -/

/-- A positive even integer that is not a value of Euler's totient function (OEIS A005277). -/
def IsNontotient (N : ℕ) : Prop :=
  0 < N ∧ Even N ∧ ¬ ∃ m : ℕ, Nat.totient m = N

/-- A natural number lying in the image of Euler's totient function (OEIS A002202). -/
def IsTotientValue (t : ℕ) : Prop := ∃ m : ℕ, Nat.totient m = t

/-- A positive even integer `N` has rigid `(k, M)`-totient-multiplier spectrum if for every `j`
with `1 ≤ j ≤ M`, `j * N` is a totient value if and only if `k ∣ j` and `j / k` is a totient
value. -/
def HasTotientMultiplierSpectrum (k M N : ℕ) : Prop :=
  0 < N ∧ Even N ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ M → (IsTotientValue (j * N) ↔ k ∣ j ∧ IsTotientValue (j / k))

/-! ### Elementary logarithmic, harmonic, and prime-reciprocal bounds -/

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
    linarith
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hmul : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.exp_add]
      simp
    nlinarith
  calc
    (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
    _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) h2

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

private lemma one_le_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log (n : ℝ) := by
  have h1 : Real.exp 1 ≤ 3 := by
    have h6 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
    have hm6 : Real.exp (1 / 6 : ℝ) * Real.exp (-(1 / 6 : ℝ)) = 1 := by
      rw [← Real.exp_add]
      simp
    have hp6 : 0 < Real.exp (1 / 6 : ℝ) := Real.exp_pos _
    have he6 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by nlinarith
    have hsix : Real.exp 1 = Real.exp (1 / 6 : ℝ) ^ 6 := by
      rw [← Real.exp_nat_mul]
      norm_num
    linarith [pow_le_pow_left₀ hp6.le he6 6, show (6 / 5 : ℝ) ^ 6 ≤ 3 by norm_num]
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  calc
    (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) (h1.trans h3)

private lemma sum_union_le_nonneg {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have hu : s ∪ t = s ∪ (t \ s) := (Finset.union_sdiff_self_eq_union).symm
  rw [hu, Finset.sum_union Finset.disjoint_sdiff]
  exact add_le_add_right
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun x _ _ ↦ hf x) _

private lemma sum_biUnion_le_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ y, 0 ≤ f y) :
    ∑ y ∈ s.biUnion t, f y ≤ ∑ x ∈ s, ∑ y ∈ t x, f y := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a r har ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert har]
    exact (sum_union_le_nonneg (t a) (r.biUnion t) f hf).trans (add_le_add_right ih _)

private lemma log_succ_le_harmonic (N : ℕ) :
    Real.log ((N : ℝ) + 1) ≤ ∑ j ∈ Finset.Icc 1 N, (1 : ℝ) / (j : ℝ) := by
  induction N with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hstep : Real.log ((m : ℝ) + 2) - Real.log ((m : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
      rw [← Real.log_div (by positivity) hm1.ne']
      have h := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < m + 2) hm1)
      have hsub : ((m : ℝ) + 2) / ((m : ℝ) + 1) - 1 = 1 / ((m : ℝ) + 1) := by
        field_simp
        ring
      linarith
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hcast, show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]
    linarith

private lemma harmonic_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ j ∈ Finset.Icc 1 N, (1 : ℝ) / (j : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  induction k with
  | zero => simp
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := by omega
    have ih' := ih hm1
    have hsplit : Finset.Icc 1 (m + 1 + 1) = insert (m + 1 + 1) (Finset.Icc 1 (m + 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m + 1 + 1 ∉ Finset.Icc 1 (m + 1) := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have ha : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hb : (0 : ℝ) < ((m + 1 + 1 : ℕ) : ℝ) := by positivity
    have hstep : 1 / ((m + 1 + 1 : ℕ) : ℝ) ≤
        Real.log ((m + 1 + 1 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos ha hb)
      rw [Real.log_div ha.ne' hb.ne'] at hlog
      have hdiff : ((m + 1 : ℕ) : ℝ) / ((m + 1 + 1 : ℕ) : ℝ) - 1 =
          -(1 / ((m + 1 + 1 : ℕ) : ℝ)) := by
        have hba : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hba]
        field_simp
        ring
      linarith
    linarith

private lemma sum_inv_mul_sqrt_le (N : ℕ) :
    ∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / ((a : ℝ) * Real.sqrt (a : ℝ)) ≤ 3 := by
  suffices h : ∀ m : ℕ,
      ∑ a ∈ Finset.Icc 1 (m + 1), (1 : ℝ) / ((a : ℝ) * Real.sqrt (a : ℝ)) ≤
        3 - 2 / Real.sqrt ((m + 1 : ℕ) : ℝ) by
    rcases N with _ | m
    · simp
    · have hpos : (0 : ℝ) ≤ 2 / Real.sqrt ((m + 1 : ℕ) : ℝ) := by positivity
      linarith [h m]
  intro m
  induction m with
  | zero =>
    norm_num
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1 + 1) = insert (k + 1 + 1) (Finset.Icc 1 (k + 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 + 1 ∉ Finset.Icc 1 (k + 1) := by simp
    rw [hsplit, Finset.sum_insert hnot]
    set u : ℝ := ((k + 1 : ℕ) : ℝ)
    set v : ℝ := ((k + 1 + 1 : ℕ) : ℝ)
    have hu : 0 < u := by positivity
    have hv : 0 < v := by positivity
    have huv : v = u + 1 := by simp [u, v]
    have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
    have hsv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
    have hsu_le : Real.sqrt u ≤ Real.sqrt v := Real.sqrt_le_sqrt (by linarith)
    have hstep : 1 / (v * Real.sqrt v) ≤ 2 / Real.sqrt u - 2 / Real.sqrt v := by
      have hdiff : (Real.sqrt v - Real.sqrt u) * (Real.sqrt v + Real.sqrt u) = 1 := by
        calc
          (Real.sqrt v - Real.sqrt u) * (Real.sqrt v + Real.sqrt u)
              = Real.sqrt v ^ 2 - Real.sqrt u ^ 2 := by ring
          _ = 1 := by rw [Real.sq_sqrt hv.le, Real.sq_sqrt hu.le]; linarith
      have hsum_le : Real.sqrt v + Real.sqrt u ≤ 2 * Real.sqrt v := by linarith
      have h1 : 1 ≤ (Real.sqrt v - Real.sqrt u) * (2 * Real.sqrt v) := by
        have hsub : 0 ≤ Real.sqrt v - Real.sqrt u := by linarith
        nlinarith
      have h2 : Real.sqrt u ≤ 2 * (Real.sqrt v - Real.sqrt u) * v := by
        have hmul : Real.sqrt u * 1 ≤
            Real.sqrt v * ((Real.sqrt v - Real.sqrt u) * (2 * Real.sqrt v)) :=
          mul_le_mul hsu_le h1 zero_le_one hsv.le
        have hsq : Real.sqrt v * Real.sqrt v = v := Real.mul_self_sqrt hv.le
        nlinarith
      rw [div_sub_div _ _ hsu.ne' hsv.ne', div_le_div_iff₀ (mul_pos hv hsv) (mul_pos hsu hsv)]
      nlinarith
    linarith

private lemma summable_log_pow_div_sq (L : ℕ) :
    Summable (fun n : ℕ ↦
      if n = 0 then (0 : ℝ) else (Real.log (n : ℝ) + 2) ^ L / (n : ℝ) ^ 2) := by
  set M : ℕ := L + 1
  have hM : 0 < M := Nat.succ_pos L
  set C : ℝ := (2 * (M : ℝ)) ^ M * Real.exp 1
  have hC : 0 ≤ C := by positivity
  have hbound : ∀ n : ℕ, 1 ≤ n →
      (Real.log (n : ℝ) + 2) ^ L / (n : ℝ) ^ 2 ≤ C / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    have hbase : 1 ≤ Real.log (n : ℝ) + 2 := by linarith
    have hpow_le : (Real.log (n : ℝ) + 2) ^ L ≤ (Real.log (n : ℝ) + 2) ^ M :=
      pow_le_pow_right₀ hbase (Nat.le_succ L)
    set u : ℝ := (Real.log (n : ℝ) + 2) / (2 * (M : ℝ))
    have hu_nn : 0 ≤ u := by positivity
    have hu_exp : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have hu_pow : u ^ (2 * M) ≤ Real.exp (Real.log (n : ℝ) + 2) := by
      calc
        u ^ (2 * M) ≤ Real.exp u ^ (2 * M) := pow_le_pow_left₀ hu_nn hu_exp (2 * M)
        _ = Real.exp (((2 * M : ℕ) : ℝ) * u) := (Real.exp_nat_mul u (2 * M)).symm
        _ = Real.exp (Real.log (n : ℝ) + 2) := by
          congr 1
          have hMr : (2 * (M : ℝ)) ≠ 0 := by positivity
          simp only [u, Nat.cast_mul, Nat.cast_ofNat]
          field_simp
    have hexp_eq : Real.exp (Real.log (n : ℝ) + 2) = Real.exp 1 ^ 2 * (n : ℝ) := by
      rw [Real.exp_add, Real.exp_log hn_pos, ← Real.exp_nat_mul]
      norm_num
      ring
    have hsq : ((Real.log (n : ℝ) + 2) ^ M) ^ 2 ≤ (C * Real.sqrt (n : ℝ)) ^ 2 := by
      have h1 : (Real.log (n : ℝ) + 2) ^ (2 * M) ≤
          (2 * (M : ℝ)) ^ (2 * M) * (Real.exp 1 ^ 2 * (n : ℝ)) := by
        rw [div_pow] at hu_pow
        have hd : (0 : ℝ) < (2 * (M : ℝ)) ^ (2 * M) := by positivity
        rw [div_le_iff₀ hd, hexp_eq] at hu_pow
        linarith
      have hlhs : ((Real.log (n : ℝ) + 2) ^ M) ^ 2 = (Real.log (n : ℝ) + 2) ^ (2 * M) := by
        rw [← pow_mul, mul_comm]
      calc
        ((Real.log (n : ℝ) + 2) ^ M) ^ 2 = (Real.log (n : ℝ) + 2) ^ (2 * M) := hlhs
        _ ≤ (2 * (M : ℝ)) ^ (2 * M) * (Real.exp 1 ^ 2 * (n : ℝ)) := h1
        _ = (C * Real.sqrt (n : ℝ)) ^ 2 := by
          symm
          rw [mul_pow, Real.sq_sqrt hn_pos.le]
          simp only [C, mul_pow, ← pow_mul, show M * 2 = 2 * M by ring]
          ring
    have hM_le : (Real.log (n : ℝ) + 2) ^ M ≤ C * Real.sqrt (n : ℝ) := by
      have hnn : 0 ≤ C * Real.sqrt (n : ℝ) := by positivity
      nlinarith [pow_nonneg (by linarith : 0 ≤ Real.log (n : ℝ) + 2) M]
    have hL_le : (Real.log (n : ℝ) + 2) ^ L ≤ C * Real.sqrt (n : ℝ) := hpow_le.trans hM_le
    have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    calc
      (Real.log (n : ℝ) + 2) ^ L / (n : ℝ) ^ 2
          ≤ C * Real.sqrt (n : ℝ) / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hL_le (sq_nonneg _)
      _ = C / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
        rw [div_eq_div_iff (pow_ne_zero 2 hn_pos.ne') (mul_pos hn_pos hsn).ne']
        have hms : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        calc
          C * Real.sqrt (n : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ))
              = C * (n : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
          _ = C * (n : ℝ) ^ 2 := by rw [hms]; ring
  refine summable_of_sum_range_le (fun n ↦ ?_) (c := 3 * C) (fun N ↦ ?_)
  · split_ifs with hn
    · exact le_rfl
    · have h1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast h1)
      positivity
  · calc
      ∑ n ∈ Finset.range N,
          (if n = 0 then (0 : ℝ) else (Real.log (n : ℝ) + 2) ^ L / (n : ℝ) ^ 2)
          ≤ ∑ n ∈ Finset.Icc 1 N, C / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
        have hzero : ∑ n ∈ Finset.range N,
            (if n = 0 then (0 : ℝ) else (Real.log (n : ℝ) + 2) ^ L / (n : ℝ) ^ 2) =
            ∑ n ∈ (Finset.range N).filter (fun n ↦ n ≠ 0),
              (Real.log (n : ℝ) + 2) ^ L / (n : ℝ) ^ 2 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          by_cases hn : n = 0 <;> simp [hn]
        rw [hzero]
        have hsub : (Finset.range N).filter (fun n ↦ n ≠ 0) ⊆ Finset.Icc 1 N := by
          intro n hn
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hn ⊢
          omega
        calc
          ∑ n ∈ (Finset.range N).filter (fun n ↦ n ≠ 0),
              (Real.log (n : ℝ) + 2) ^ L / (n : ℝ) ^ 2
              ≤ ∑ n ∈ (Finset.range N).filter (fun n ↦ n ≠ 0),
                  C / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
            refine Finset.sum_le_sum fun n hn ↦ hbound n ?_
            simp only [Finset.mem_filter] at hn
            exact Nat.pos_of_ne_zero hn.2
          _ ≤ ∑ n ∈ Finset.Icc 1 N, C / ((n : ℝ) * Real.sqrt (n : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦ by positivity
      _ = C * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ by ring
      _ ≤ 3 * C := by nlinarith [sum_inv_mul_sqrt_le N]

private lemma sum_log_primes_le (m : ℕ) :
    ∑ p ∈ (Finset.range (m + 1)).filter Nat.Prime, Real.log (p : ℝ) ≤
      (m : ℝ) * Real.log 4 := by
  have hprim : primorial m ≤ 4 ^ m := primorial_le_four_pow m
  have hpos : (0 : ℝ) < (primorial m : ℝ) := by exact_mod_cast primorial_pos m
  have hlog : Real.log (primorial m : ℝ) ≤ Real.log (((4 ^ m : ℕ) : ℝ)) :=
    Real.log_le_log hpos (by exact_mod_cast hprim)
  have hlhs : Real.log (primorial m : ℝ) =
      ∑ p ∈ (Finset.range (m + 1)).filter Nat.Prime, Real.log (p : ℝ) := by
    simp only [primorial, Nat.cast_prod]
    rw [Real.log_prod]
    intro p hp
    exact Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero
  rw [hlhs, Nat.cast_pow, Real.log_pow] at hlog
  exact_mod_cast hlog

private lemma sum_prime_inv_dyadic_le {i : ℕ} (hi : 1 ≤ i) :
    ∑ p ∈ (Finset.Ioc (2 ^ i) (2 ^ (i + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      4 / (i : ℝ) := by
  have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi
  have hl2 : 0 < Real.log 2 := lt_of_lt_of_le (by norm_num) half_le_log_two
  set D : ℝ := (2 : ℝ) ^ i * ((i : ℝ) * Real.log 2)
  have hD : 0 < D := mul_pos (by positivity) (mul_pos hi_pos hl2)
  have hterm : ∀ p ∈ (Finset.Ioc (2 ^ i) (2 ^ (i + 1))).filter Nat.Prime,
      (1 : ℝ) / (p : ℝ) ≤ Real.log (p : ℝ) / D := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    have hp_gt : (2 : ℝ) ^ i < (p : ℝ) := by exact_mod_cast hp.1.1
    have h2i_pos : (0 : ℝ) < (2 : ℝ) ^ i := pow_pos zero_lt_two i
    have hp_pos : (0 : ℝ) < (p : ℝ) := h2i_pos.trans hp_gt
    have hlog_gt : (i : ℝ) * Real.log 2 < Real.log (p : ℝ) := by
      rw [← Real.log_pow]
      exact Real.log_lt_log (by positivity) hp_gt
    have hlog_pos : 0 < Real.log (p : ℝ) := lt_trans (mul_pos hi_pos hl2) hlog_gt
    rw [div_le_div_iff₀ hp_pos hD, one_mul]
    calc
      D = (2 : ℝ) ^ i * ((i : ℝ) * Real.log 2) := rfl
      _ ≤ (p : ℝ) * Real.log (p : ℝ) :=
        mul_le_mul hp_gt.le hlog_gt.le (mul_pos hi_pos hl2).le hp_pos.le
      _ = Real.log (p : ℝ) * (p : ℝ) := mul_comm _ _
  have hsub : (Finset.Ioc (2 ^ i) (2 ^ (i + 1))).filter Nat.Prime ⊆
      (Finset.range (2 ^ (i + 1) + 1)).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  calc
    ∑ p ∈ (Finset.Ioc (2 ^ i) (2 ^ (i + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ (Finset.Ioc (2 ^ i) (2 ^ (i + 1))).filter Nat.Prime, Real.log (p : ℝ) / D :=
      Finset.sum_le_sum hterm
    _ = (∑ p ∈ (Finset.Ioc (2 ^ i) (2 ^ (i + 1))).filter Nat.Prime, Real.log (p : ℝ)) / D :=
      (Finset.sum_div _ _ _).symm
    _ ≤ (∑ p ∈ (Finset.range (2 ^ (i + 1) + 1)).filter Nat.Prime, Real.log (p : ℝ)) / D := by
      refine div_le_div_of_nonneg_right ?_ hD.le
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦ ?_
      exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)
    _ ≤ (((2 ^ (i + 1) : ℕ) : ℝ) * Real.log 4) / D :=
      div_le_div_of_nonneg_right (sum_log_primes_le (2 ^ (i + 1))) hD.le
    _ = 4 / (i : ℝ) := by
      have hl4 : Real.log 4 = 2 * Real.log 2 := by
        have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        rw [h4, Real.log_pow]
        norm_num
      have hcast : ((2 ^ (i + 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ i := by
        rw [pow_succ', Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [hcast, hl4]
      simp only [D]
      have h2i : (2 : ℝ) ^ i ≠ 0 := by positivity
      have hl2ne : Real.log 2 ≠ 0 := hl2.ne'
      have hine : (i : ℝ) ≠ 0 := hi_pos.ne'
      field_simp
      ring

private lemma sum_prime_inv_two_pow_le {K : ℕ} (hK : 1 ≤ K) :
    ∑ p ∈ (Finset.range (2 ^ K + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      5 + 4 * Real.log (K : ℝ) := by
  have hcov : (Finset.range (2 ^ K + 1)).filter Nat.Prime ⊆
      {2} ∪ (Finset.Icc 1 K).biUnion
        (fun i ↦ (Finset.Ioc (2 ^ i) (2 ^ (i + 1))).filter Nat.Prime) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    have hp2 : 2 ≤ p := hp.2.two_le
    rcases eq_or_lt_of_le hp2 with rfl | hgt
    · exact Finset.mem_union_left _ (Finset.mem_singleton_self 2)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_)
      set i : ℕ := Nat.log 2 (p - 1)
      have hpm : 2 ≤ p - 1 := by omega
      have hi1 : 1 ≤ i := Nat.le_log_of_pow_le Nat.one_lt_two (by simpa using hpm)
      have hlo : 2 ^ i ≤ p - 1 := Nat.pow_log_le_self 2 (by omega)
      have hhi : p - 1 < 2 ^ (i + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two (p - 1)
      have hiK : i ≤ K := by
        have hlt : 2 ^ i < 2 ^ K := by omega
        exact (Nat.le_of_lt ((Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp hlt))
      refine ⟨i, Finset.mem_Icc.mpr ⟨hi1, hiK⟩, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ?_, hp.2⟩⟩
      omega
  calc
    ∑ p ∈ (Finset.range (2 ^ K + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ {2} ∪ (Finset.Icc 1 K).biUnion
            (fun i ↦ (Finset.Ioc (2 ^ i) (2 ^ (i + 1))).filter Nat.Prime),
            (1 : ℝ) / (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hcov fun p _ _ ↦ by positivity
    _ ≤ (∑ p ∈ ({2} : Finset ℕ), (1 : ℝ) / (p : ℝ)) +
        ∑ p ∈ (Finset.Icc 1 K).biUnion
          (fun i ↦ (Finset.Ioc (2 ^ i) (2 ^ (i + 1))).filter Nat.Prime),
          (1 : ℝ) / (p : ℝ) :=
      sum_union_le_nonneg _ _ _ fun _ ↦ by positivity
    _ ≤ (1 / 2 : ℝ) + ∑ i ∈ Finset.Icc 1 K,
        ∑ p ∈ (Finset.Ioc (2 ^ i) (2 ^ (i + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
      have hs : ∑ p ∈ ({2} : Finset ℕ), (1 : ℝ) / (p : ℝ) = 1 / 2 := by norm_num
      rw [hs]
      exact add_le_add_right (sum_biUnion_le_nonneg _ _ _ fun q ↦ by positivity) _
    _ ≤ (1 / 2 : ℝ) + ∑ i ∈ Finset.Icc 1 K, (4 : ℝ) / (i : ℝ) :=
      add_le_add_right
        (Finset.sum_le_sum fun i hi ↦ sum_prime_inv_dyadic_le (Finset.mem_Icc.mp hi).1) _
    _ = (1 / 2 : ℝ) + 4 * ∑ i ∈ Finset.Icc 1 K, (1 : ℝ) / (i : ℝ) := by
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ 5 + 4 * Real.log (K : ℝ) := by linarith [harmonic_le_one_add_log hK]

private lemma sum_prime_inv_le {X : ℕ} (hX : 1 ≤ X) :
    ∑ p ∈ (Finset.range (X + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      9 + 4 * Real.log (Real.log (X : ℝ) + 2) := by
  set K : ℕ := Nat.log 2 X + 1
  have hK1 : 1 ≤ K := by omega
  have hlt : X < 2 ^ K := Nat.lt_pow_succ_log_self Nat.one_lt_two X
  have hsub : (Finset.range (X + 1)).filter Nat.Prime ⊆
      (Finset.range (2 ^ K + 1)).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  have hK_le : (K : ℝ) ≤ 2 * (Real.log (X : ℝ) + 2) := by
    have hpow : 2 ^ Nat.log 2 X ≤ X := Nat.pow_log_le_self 2 (by omega)
    have hlogp : (Nat.log 2 X : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast hpow)
    have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := half_le_log_two
    have hnl : (Nat.log 2 X : ℝ) ≤ 2 * Real.log (X : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 X)]
    have hKc : (K : ℝ) = (Nat.log 2 X : ℝ) + 1 := by simp [K]
    linarith
  have hlogK : Real.log (K : ℝ) ≤ 1 + Real.log (Real.log (X : ℝ) + 2) := by
    calc
      Real.log (K : ℝ) ≤ Real.log (2 * (Real.log (X : ℝ) + 2)) :=
        Real.log_le_log (by exact_mod_cast hK1) hK_le
      _ = Real.log 2 + Real.log (Real.log (X : ℝ) + 2) :=
        Real.log_mul (by norm_num) (by linarith)
      _ ≤ 1 + Real.log (Real.log (X : ℝ) + 2) := by linarith [log_two_le_one]
  calc
    ∑ p ∈ (Finset.range (X + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ (Finset.range (2 ^ K + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ by positivity
    _ ≤ 5 + 4 * Real.log (K : ℝ) := sum_prime_inv_two_pow_le hK1
    _ ≤ 9 + 4 * Real.log (Real.log (X : ℝ) + 2) := by linarith

private lemma prod_one_add_two_div_le {X : ℕ} (hX : 1 ≤ X) {T : Finset ℕ}
    (hT : T ⊆ (Finset.range (X + 1)).filter Nat.Prime) :
    ∏ p ∈ T, (1 + 2 / (p : ℝ)) ≤ Real.exp 18 * (Real.log (X : ℝ) + 2) ^ 8 := by
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  have hsum : ∑ p ∈ T, (2 : ℝ) / (p : ℝ) ≤ 18 + 8 * Real.log (Real.log (X : ℝ) + 2) := by
    have h1 : ∑ p ∈ T, (2 : ℝ) / (p : ℝ) = 2 * ∑ p ∈ T, (1 : ℝ) / (p : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    have h2 : ∑ p ∈ T, (1 : ℝ) / (p : ℝ) ≤
        ∑ p ∈ (Finset.range (X + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hT fun p _ _ ↦ by positivity
    linarith [sum_prime_inv_le hX]
  calc
    ∏ p ∈ T, (1 + 2 / (p : ℝ))
        ≤ ∏ p ∈ T, Real.exp (2 / (p : ℝ)) := by
      gcongr with p
      linarith [Real.add_one_le_exp (2 / (p : ℝ))]
    _ = Real.exp (∑ p ∈ T, (2 : ℝ) / (p : ℝ)) := (Real.exp_sum T _).symm
    _ ≤ Real.exp (18 + 8 * Real.log (Real.log (X : ℝ) + 2)) := Real.exp_le_exp.mpr hsum
    _ = Real.exp 18 * (Real.log (X : ℝ) + 2) ^ 8 := by
      rw [Real.exp_add]
      congr 1
      have h8 : (8 : ℝ) = ((8 : ℕ) : ℝ) := by norm_num
      rw [h8, Real.exp_nat_mul, Real.exp_log (by linarith)]

/-! ### Module A: Reciprocal divergence of primes in an arithmetic progression -/

private lemma avg_prime_rpow_le_inv {p J : ℕ} (hp : p.Prime) (hJ : 1 ≤ J) :
    (1 / (J : ℝ)) * ∑ j ∈ Finset.Icc 1 J, Real.log (p : ℝ) / (p : ℝ) ^ (1 + (j : ℝ) / (J : ℝ)) ≤
      1 / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  set u : ℝ := Real.log (p : ℝ) / (J : ℝ)
  have hu_pos : 0 < u := div_pos (Real.log_pos hp_gt) hJ_pos
  set r : ℝ := Real.exp (-u)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hrewrite : (1 / (J : ℝ)) *
      ∑ j ∈ Finset.Icc 1 J, Real.log (p : ℝ) / (p : ℝ) ^ (1 + (j : ℝ) / (J : ℝ)) =
      (1 / (p : ℝ)) * (u * ∑ j ∈ Finset.Icc 1 J, r ^ j) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hrj : r ^ j = ((p : ℝ) ^ ((j : ℝ) / (J : ℝ)))⁻¹ := by
      simp only [r, u, ← Real.exp_nat_mul]
      rw [Real.rpow_def_of_pos hp_pos, ← Real.exp_neg]
      congr 1
      ring
    rw [Real.rpow_add hp_pos, Real.rpow_one, hrj]
    simp only [u]
    field_simp
  rw [hrewrite]
  suffices h : u * ∑ j ∈ Finset.Icc 1 J, r ^ j ≤ 1 by
    calc
      (1 / (p : ℝ)) * (u * ∑ j ∈ Finset.Icc 1 J, r ^ j) ≤ (1 / (p : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = 1 / (p : ℝ) := mul_one _
  have hgeom : ∑ j ∈ Finset.Icc 1 J, r ^ j ≤ r / (1 - r) := by
    have hbij : ∑ j ∈ Finset.Icc 1 J, r ^ j = r * ∑ i ∈ Finset.range J, r ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢
        omega
      · intro j₁ hj₁ j₂ hj₂ heq
        simp only [Finset.mem_Icc] at hj₁ hj₂
        omega
      · intro i hi
        refine ⟨i + 1, ?_, by omega⟩
        simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢
        omega
      · intro j hj
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        conv_lhs => rw [show j = (j - 1) + 1 by omega]
        rw [pow_succ']
    rw [hbij, geom_sum_eq hr_lt.ne]
    have h1r : 0 < 1 - r := by linarith
    have hrJ : 0 ≤ r ^ J := pow_nonneg hr_pos.le J
    have hnum : (1 - r ^ J) / (r - 1) = (1 - r ^ J) / -(1 - r) := by congr 1; ring
    have hle : (1 - r ^ J) / (1 - r) ≤ 1 / (1 - r) :=
      div_le_div_of_nonneg_right (by linarith) h1r.le
    have hgs : (r ^ J - 1) / (r - 1) = (1 - r ^ J) / (1 - r) := by
      rw [div_eq_div_iff (sub_ne_zero.mpr hr_lt.ne) h1r.ne']
      ring
    rw [hgs]
    calc
      r * ((1 - r ^ J) / (1 - r)) ≤ r * (1 / (1 - r)) :=
        mul_le_mul_of_nonneg_left hle hr_pos.le
      _ = r / (1 - r) := by ring
  have hur : u * (r / (1 - r)) ≤ 1 := by
    have h1r : 0 < 1 - r := by linarith
    have hexp : (u + 1) * r ≤ 1 := by
      have ha := Real.add_one_le_exp u
      have hmul : Real.exp u * r = 1 := by
        simp only [r, ← Real.exp_add]
        simp
      nlinarith
    rw [mul_div_assoc', div_le_one h1r]
    linarith
  exact (mul_le_mul_of_nonneg_left hgeom hu_pos.le).trans hur

private lemma not_summable_prime_inv_modEq {D p₀ : ℕ} (hD : 1 ≤ D) (hcop : p₀.Coprime D) :
    ¬ Summable (fun p : ℕ ↦ if p.Prime ∧ p ≡ p₀ [MOD D] then (1 : ℝ) / (p : ℝ) else 0) := by
  have : NeZero D := ⟨by omega⟩
  intro hsum
  set a : ZMod D := (p₀ : ZMod D)
  have ha : IsUnit a := by
    have heq : ((ZMod.unitOfCoprime p₀ hcop : (ZMod D)ˣ) : ZMod D) = a :=
      ZMod.coe_unitOfCoprime p₀ hcop
    rw [← heq]
    exact Units.isUnit _
  set f : ℕ → ℝ := fun p ↦ if p.Prime ∧ p ≡ p₀ [MOD D] then (1 : ℝ) / (p : ℝ) else 0
  set S₀ : ℝ := ∑' p, f p
  obtain ⟨C₁, hC₁⟩ := ArithmeticFunction.vonMangoldt.LSeries_residueClass_lower_bound ha
  have hnp := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div a
  set gnp : ℕ → ℝ := fun n ↦
    (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) / (n : ℝ)
  set C₂ : ℝ := ∑' n, gnp n
  have hprime_term : ∀ {x : ℝ}, 1 < x → ∀ n : ℕ,
      (if n.Prime then ArithmeticFunction.vonMangoldt.residueClass a n else 0) / (n : ℝ) ^ x =
        if n.Prime ∧ n ≡ p₀ [MOD D] then Real.log (n : ℝ) / (n : ℝ) ^ x else 0 := by
    intro x _ n
    by_cases hnp' : n.Prime
    · have hmod : ((n : ZMod D) = a) ↔ n ≡ p₀ [MOD D] :=
        ZMod.natCast_eq_natCast_iff n p₀ D
      by_cases hm : n ≡ p₀ [MOD D]
      · have hza : (n : ZMod D) = a := hmod.mpr hm
        simp [hnp', hm, hza, ArithmeticFunction.vonMangoldt.residueClass,
          ArithmeticFunction.vonMangoldt_apply_prime hnp']
      · have hza : (n : ZMod D) ≠ a := fun h ↦ hm (hmod.mp h)
        simp [hnp', hm, hza, ArithmeticFunction.vonMangoldt.residueClass]
    · simp [hnp']
  have hlower_x : ∀ {x : ℝ}, x ∈ Set.Ioc (1 : ℝ) 2 →
      (D.totient : ℝ)⁻¹ / (x - 1) - (C₁ + C₂) ≤
        ∑' n, (if n.Prime ∧ n ≡ p₀ [MOD D] then Real.log (n : ℝ) / (n : ℝ) ^ x else 0) ∧
      Summable (fun n : ℕ ↦
        if n.Prime ∧ n ≡ p₀ [MOD D] then Real.log (n : ℝ) / (n : ℝ) ^ x else 0) := by
    intro x hx
    have hs_all : Summable (fun n : ℕ ↦
        ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ x) :=
      LSeries.summable_real_of_abscissaOfAbsConv_lt <|
        (ArithmeticFunction.vonMangoldt.abscissaOfAbsConv_residueClass_le_one a).trans_lt
          (by exact_mod_cast hx.1)
    have hrc_nn : ∀ n : ℕ, 0 ≤ ArithmeticFunction.vonMangoldt.residueClass a n :=
      ArithmeticFunction.vonMangoldt.residueClass_nonneg a
    have hs_np : Summable (fun n : ℕ ↦
        (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) /
          (n : ℝ) ^ x) := by
      refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hs_all
      · refine div_nonneg ?_ (Real.rpow_nonneg (Nat.cast_nonneg n) x)
        split_ifs
        · exact le_rfl
        · exact hrc_nn n
      · refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg n) x)
        split_ifs
        · exact hrc_nn n
        · exact le_rfl
    have hs_pr : Summable (fun n : ℕ ↦
        if n.Prime ∧ n ≡ p₀ [MOD D] then Real.log (n : ℝ) / (n : ℝ) ^ x else 0) := by
      have hs_pr' : Summable (fun n : ℕ ↦
          (if n.Prime then ArithmeticFunction.vonMangoldt.residueClass a n else 0) /
            (n : ℝ) ^ x) := by
        refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hs_all
        · refine div_nonneg ?_ (Real.rpow_nonneg (Nat.cast_nonneg n) x)
          split_ifs
          · exact hrc_nn n
          · exact le_rfl
        · refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg n) x)
          split_ifs
          · exact le_rfl
          · exact hrc_nn n
      exact hs_pr'.congr (hprime_term hx.1)
    have hsplit : ∑' n : ℕ, ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ x =
        (∑' n : ℕ, (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) /
          (n : ℝ) ^ x) +
        ∑' n : ℕ, (if n.Prime ∧ n ≡ p₀ [MOD D] then Real.log (n : ℝ) / (n : ℝ) ^ x else 0) := by
      rw [← hs_np.tsum_add hs_pr]
      refine tsum_congr fun n ↦ ?_
      rw [← hprime_term hx.1 n, ← add_div]
      congr 1
      split_ifs <;> simp
    have hnp_le : (∑' n : ℕ,
        (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) /
          (n : ℝ) ^ x) ≤ C₂ := by
      refine hs_np.tsum_le_tsum (fun n ↦ ?_) hnp
      rcases n.eq_zero_or_pos with rfl | hn
      · have hx0 : x ≠ 0 := ne_of_gt (zero_lt_one.trans hx.1)
        simp [gnp, Real.zero_rpow hx0]
      · refine div_le_div_of_nonneg_left ?_ (by exact_mod_cast hn) ?_
        · split_ifs
          · exact le_rfl
          · exact hrc_nn n
        · calc
            (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (n : ℝ) ^ x :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hx.1.le
    have hlb := hC₁ hx
    exact ⟨by linarith, hs_pr⟩
  have hharm_bound : ∀ J : ℕ, 1 ≤ J →
      (D.totient : ℝ)⁻¹ * (∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / (j : ℝ)) - (C₁ + C₂) ≤ S₀ := by
    intro J hJ
    have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
    have hx_mem : ∀ j ∈ Finset.Icc 1 J, (1 + (j : ℝ) / (J : ℝ)) ∈ Set.Ioc (1 : ℝ) 2 := by
      intro j hj
      simp only [Finset.mem_Icc] at hj
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
      have hjJ : (j : ℝ) ≤ (J : ℝ) := by exact_mod_cast hj.2
      refine ⟨by linarith [div_pos (by positivity : (0 : ℝ) < j) hJ_pos], ?_⟩
      have hd : (j : ℝ) / (J : ℝ) ≤ 1 := (div_le_one hJ_pos).mpr hjJ
      linarith
    have hsum_lb : ∑ j ∈ Finset.Icc 1 J,
        ((D.totient : ℝ)⁻¹ / ((j : ℝ) / (J : ℝ)) - (C₁ + C₂)) ≤
        ∑ j ∈ Finset.Icc 1 J, ∑' n,
          (if n.Prime ∧ n ≡ p₀ [MOD D] then
            Real.log (n : ℝ) / (n : ℝ) ^ (1 + (j : ℝ) / (J : ℝ)) else 0) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have h := (hlower_x (hx_mem j hj)).1
      simpa using h
    have hlhs : (1 / (J : ℝ)) * ∑ j ∈ Finset.Icc 1 J,
        ((D.totient : ℝ)⁻¹ / ((j : ℝ) / (J : ℝ)) - (C₁ + C₂)) =
        (D.totient : ℝ)⁻¹ * (∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / (j : ℝ)) - (C₁ + C₂) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
        show J + 1 - 1 = J by omega, nsmul_eq_mul, mul_sub]
      have h1 : (1 / (J : ℝ)) * ((J : ℝ) * (C₁ + C₂)) = C₁ + C₂ := by
        field_simp
      rw [h1]
      congr 1
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      field_simp
    have hswap : ∑ j ∈ Finset.Icc 1 J, ∑' n,
        (if n.Prime ∧ n ≡ p₀ [MOD D] then
          Real.log (n : ℝ) / (n : ℝ) ^ (1 + (j : ℝ) / (J : ℝ)) else 0) =
        ∑' n, ∑ j ∈ Finset.Icc 1 J,
          (if n.Prime ∧ n ≡ p₀ [MOD D] then
            Real.log (n : ℝ) / (n : ℝ) ^ (1 + (j : ℝ) / (J : ℝ)) else 0) :=
      (Summable.tsum_finsetSum fun j hj ↦ (hlower_x (hx_mem j hj)).2).symm
    have hsum_fn : Summable (fun n : ℕ ↦ (1 / (J : ℝ)) * ∑ j ∈ Finset.Icc 1 J,
        (if n.Prime ∧ n ≡ p₀ [MOD D] then
          Real.log (n : ℝ) / (n : ℝ) ^ (1 + (j : ℝ) / (J : ℝ)) else 0)) :=
      (summable_sum fun j hj ↦ (hlower_x (hx_mem j hj)).2).mul_left (1 / (J : ℝ))
    have hrhs : (1 / (J : ℝ)) * (∑' n, ∑ j ∈ Finset.Icc 1 J,
        (if n.Prime ∧ n ≡ p₀ [MOD D] then
          Real.log (n : ℝ) / (n : ℝ) ^ (1 + (j : ℝ) / (J : ℝ)) else 0)) ≤ S₀ := by
      rw [← tsum_mul_left]
      refine hsum_fn.tsum_le_tsum (fun n ↦ ?_) hsum
      by_cases hcond : n.Prime ∧ n ≡ p₀ [MOD D]
      · simp only [f, hcond, and_self, ↓reduceIte]
        exact avg_prime_rpow_le_inv hcond.1 hJ
      · simp [f, hcond]
    have hmul := mul_le_mul_of_nonneg_left hsum_lb (by positivity : (0 : ℝ) ≤ 1 / (J : ℝ))
    rw [hlhs, hswap] at hmul
    exact hmul.trans hrhs
  have hphi_pos : (0 : ℝ) < (D.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hD
  have hinv_pos : (0 : ℝ) < (D.totient : ℝ)⁻¹ := inv_pos.mpr hphi_pos
  set B : ℝ := max 0 ((S₀ + (C₁ + C₂) + 1) * (D.totient : ℝ))
  set J : ℕ := max 1 ⌈Real.exp B⌉₊
  have hJ1 : 1 ≤ J := le_max_left _ _
  have hJB : Real.exp B < (J : ℝ) + 1 := by
    have hle : Real.exp B ≤ (⌈Real.exp B⌉₊ : ℝ) := Nat.le_ceil _
    have hle2 : (⌈Real.exp B⌉₊ : ℝ) ≤ (J : ℝ) := by exact_mod_cast le_max_right 1 ⌈Real.exp B⌉₊
    linarith
  have hlogJ : B < Real.log ((J : ℝ) + 1) := by
    calc
      B = Real.log (Real.exp B) := (Real.log_exp B).symm
      _ < Real.log ((J : ℝ) + 1) := Real.log_lt_log (Real.exp_pos B) hJB
  have hharm : B < ∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / (j : ℝ) :=
    hlogJ.trans_le (log_succ_le_harmonic J)
  have hB_ge : (S₀ + (C₁ + C₂) + 1) * (D.totient : ℝ) ≤ B := le_max_right _ _
  have hmul : S₀ + (C₁ + C₂) + 1 <
      (D.totient : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / (j : ℝ) := by
    have h1 := mul_lt_mul_of_pos_left (lt_of_le_of_lt hB_ge hharm) hinv_pos
    have h2 : (D.totient : ℝ)⁻¹ * ((S₀ + (C₁ + C₂) + 1) * (D.totient : ℝ)) =
        S₀ + (C₁ + C₂) + 1 := by
      field_simp
    linarith
  linarith [hharm_bound J hJ1]

/-! ### Module B: Self-contained two-dimensional Selberg sieve -/

private abbrev GoodMod (Δ q : ℕ) : Prop :=
  Squarefree q ∧ Odd q ∧ q.Coprime Δ

private def sNu (q : ℕ) : ℕ := 2 ^ q.primeFactors.card

private def sPhi2 (q : ℕ) : ℕ := ∏ r ∈ q.primeFactors, (r - 2)

private noncomputable def sG (q : ℕ) : ℝ := (sNu q : ℝ) / (sPhi2 q : ℝ)

private noncomputable def sMu (q : ℕ) : ℝ := (-1 : ℝ) ^ q.primeFactors.card

private lemma goodMod_one (Δ : ℕ) : GoodMod Δ 1 :=
  ⟨squarefree_one, odd_one, Nat.coprime_one_left Δ⟩

private lemma goodMod_pos {Δ q : ℕ} (hq : GoodMod Δ q) : 0 < q :=
  Nat.pos_of_ne_zero hq.1.ne_zero

private lemma goodMod_of_dvd {Δ q e : ℕ} (hq : GoodMod Δ q) (he : e ∣ q) : GoodMod Δ e :=
  ⟨hq.1.squarefree_of_dvd he, Odd.of_dvd_nat hq.2.1 he, hq.2.2.coprime_dvd_left he⟩

private lemma goodMod_mul {Δ a b : ℕ} (ha : GoodMod Δ a) (hb : GoodMod Δ b)
    (hcop : a.Coprime b) : GoodMod Δ (a * b) :=
  ⟨(Nat.squarefree_mul hcop).mpr ⟨ha.1, hb.1⟩, ha.2.1.mul hb.2.1, ha.2.2.mul_left hb.2.2⟩

private lemma goodMod_lcm {Δ a b : ℕ} (ha : GoodMod Δ a) (hb : GoodMod Δ b) :
    GoodMod Δ (Nat.lcm a b) := by
  have hd : a / Nat.gcd a b ∣ a := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left a b)
  have hda : GoodMod Δ (a / Nat.gcd a b) := goodMod_of_dvd ha hd
  have hlcm : Nat.lcm a b = a / Nat.gcd a b * b := by
    rw [Nat.lcm, Nat.div_mul_right_comm (Nat.gcd_dvd_left a b)]
  have hsq : Squarefree (Nat.lcm a b) := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpd
    have hmul : p * p ∣ a ∨ p * p ∣ b := by
      have hp2 : p ^ 2 ∣ Nat.lcm a b := by simpa [sq] using hpd
      exact (hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha.1.ne_zero hb.1.ne_zero)).mp hp2
        |> fun hle ↦ by
          rw [Nat.factorization_lcm ha.1.ne_zero hb.1.ne_zero, Finsupp.sup_apply] at hle
          rcases le_sup_iff.mp hle with h1 | h2
          · left
            simpa [sq] using (hp.pow_dvd_iff_le_factorization ha.1.ne_zero).mpr h1
          · right
            simpa [sq] using (hp.pow_dvd_iff_le_factorization hb.1.ne_zero).mpr h2
    rcases hmul with h1 | h2
    · exact hp.ne_one (Nat.isUnit_iff.mp (ha.1 p h1))
    · exact hp.ne_one (Nat.isUnit_iff.mp (hb.1 p h2))
  exact ⟨hsq, hlcm ▸ hda.2.1.mul hb.2.1, hlcm ▸ hda.2.2.mul_left hb.2.2⟩

private lemma prime_three_le_of_mem_goodMod {Δ q r : ℕ} (hq : GoodMod Δ q)
    (hr : r ∈ q.primeFactors) : 3 ≤ r := by
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hrd : r ∣ q := Nat.dvd_of_mem_primeFactors hr
  have hro : Odd r := Odd.of_dvd_nat hq.2.1 hrd
  have hr2 : r ≠ 2 := fun h ↦ by
    rw [h] at hro
    exact Nat.not_even_iff_odd.mpr hro even_two
  have hge := hrp.two_le
  omega

private lemma sPhi2_pos {Δ q : ℕ} (hq : GoodMod Δ q) : 0 < sPhi2 q := by
  refine Finset.prod_pos fun r hr ↦ ?_
  have h3 := prime_three_le_of_mem_goodMod hq hr
  omega

private lemma sNu_pos (q : ℕ) : 0 < sNu q := pow_pos zero_lt_two _

private lemma sG_pos {Δ q : ℕ} (hq : GoodMod Δ q) : 0 < sG q :=
  div_pos (by exact_mod_cast sNu_pos q) (by exact_mod_cast sPhi2_pos hq)

private lemma sNu_le_self {q : ℕ} (hq : Squarefree q) : sNu q ≤ q := by
  conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hq]
  simp only [sNu, ← Finset.prod_const]
  gcongr with r hr; exact (Nat.prime_of_mem_primeFactors hr).two_le

private lemma sPhi2_le_self {q : ℕ} (hq : Squarefree q) : sPhi2 q ≤ q := by
  conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hq]
  rw [sPhi2]; gcongr with r; exact Nat.sub_le r 2

private lemma sNu_div_le_sG {Δ q : ℕ} (hq : GoodMod Δ q) : (sNu q : ℝ) / (q : ℝ) ≤ sG q :=
  div_le_div_of_nonneg_left (by exact_mod_cast (sNu_pos q).le)
    (by exact_mod_cast sPhi2_pos hq) (by exact_mod_cast sPhi2_le_self hq.1)

private lemma sNu_mul {a b : ℕ} (hcop : a.Coprime b) : sNu (a * b) = sNu a * sNu b := by
  simp only [sNu, hcop.primeFactors_mul]
  rw [Finset.card_union_of_disjoint hcop.disjoint_primeFactors, pow_add]

private lemma sPhi2_mul {a b : ℕ} (hcop : a.Coprime b) : sPhi2 (a * b) = sPhi2 a * sPhi2 b := by
  simp only [sPhi2, hcop.primeFactors_mul]
  exact Finset.prod_union hcop.disjoint_primeFactors

private lemma sG_mul {a b : ℕ} (hcop : a.Coprime b) : sG (a * b) = sG a * sG b := by
  simp only [sG, sNu_mul hcop, sPhi2_mul hcop, Nat.cast_mul]
  ring

private lemma sMu_mul {a b : ℕ} (hcop : a.Coprime b) : sMu (a * b) = sMu a * sMu b := by
  simp only [sMu, hcop.primeFactors_mul]
  rw [Finset.card_union_of_disjoint hcop.disjoint_primeFactors, pow_add]

private lemma sum_divisors_squarefree {q : ℕ} (hq : Squarefree q) (f : ℕ → ℝ)
    (hf1 : f 1 = 1) (hfmul : ∀ {a b : ℕ}, a.Coprime b → f (a * b) = f a * f b) :
    ∑ d ∈ q.divisors, f d = ∏ r ∈ q.primeFactors, (1 + f r) := by
  have hbij : ∑ d ∈ q.divisors, f d =
      ∑ T ∈ q.primeFactors.powerset, ∏ r ∈ T, f r := by
    refine Finset.sum_bij (fun d _ ↦ d.primeFactors) ?_ ?_ ?_ ?_
    · intro d hd
      exact Finset.mem_powerset.mpr
        (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hq.ne_zero)
    · intro d₁ hd₁ d₂ hd₂ heq
      have hsq₁ : Squarefree d₁ := hq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd₁)
      have hsq₂ : Squarefree d₂ := hq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd₂)
      rw [← Nat.prod_primeFactors_of_squarefree hsq₁,
        ← Nat.prod_primeFactors_of_squarefree hsq₂, heq]
    · intro T hT
      have hsub : T ⊆ q.primeFactors := Finset.mem_powerset.mp hT
      have hprimes : ∀ r ∈ T, r.Prime := fun r hr ↦ Nat.prime_of_mem_primeFactors (hsub hr)
      refine ⟨∏ r ∈ T, r, Nat.mem_divisors.mpr ⟨?_, hq.ne_zero⟩, Nat.primeFactors_prod hprimes⟩
      rw [← Nat.prod_primeFactors_of_squarefree hq]
      exact Finset.prod_dvd_prod_of_subset T q.primeFactors id hsub
    · intro d hd
      have hsqd : Squarefree d := hq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
      have hpr : ∀ r ∈ d.primeFactors, r.Prime := fun r hr ↦ Nat.prime_of_mem_primeFactors hr
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsqd]
      exact Finset.induction_on d.primeFactors (by simpa using hf1)
        (fun r S hrS ih hprS ↦ by
          have hrp : r.Prime := hprS r (Finset.mem_insert_self r S)
          have hcop : r.Coprime (∏ s ∈ S, s) :=
            Nat.Coprime.prod_right fun s hs ↦
              (hrp.coprime_iff_not_dvd).mpr fun hdvd ↦
                hrS ((Nat.prime_dvd_prime_iff_eq hrp
                  (hprS s (Finset.mem_insert_of_mem hs))).mp hdvd ▸ hs)
          rw [Finset.prod_insert hrS, Finset.prod_insert hrS, hfmul hcop,
            ih (fun s hs ↦ hprS s (Finset.mem_insert_of_mem hs))]) hpr
  rw [hbij, Finset.prod_one_add]

private lemma sum_divisors_sMu {q : ℕ} (hq : Squarefree q) :
    ∑ d ∈ q.divisors, sMu d = if q = 1 then 1 else 0 := by
  have hs := sum_divisors_squarefree hq sMu (by simp [sMu]) (fun h ↦ sMu_mul h)
  rw [hs]
  by_cases hq1 : q = 1
  · subst hq1
    simp
  · simp only [hq1, ↓reduceIte]
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hq1
    have hpm : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hq.ne_zero⟩
    refine Finset.prod_eq_zero hpm ?_
    simp [sMu, Nat.Prime.primeFactors hp]

private lemma sum_divisors_inv_sG {Δ q : ℕ} (hq : GoodMod Δ q) :
    ∑ e ∈ q.divisors, (1 : ℝ) / sG e = (q : ℝ) / (sNu q : ℝ) := by
  have hs := sum_divisors_squarefree hq.1 (fun e ↦ (1 : ℝ) / sG e)
    (by simp [sG, sNu, sPhi2])
    (fun {a b} hcop ↦ by rw [sG_mul hcop]; ring)
  rw [hs]
  have hprod : ∏ r ∈ q.primeFactors, (1 + (1 : ℝ) / sG r) =
      ∏ r ∈ q.primeFactors, ((r : ℝ) / 2) := by
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
    have h3 : 3 ≤ r := prime_three_le_of_mem_goodMod hq hr
    have hsg : sG r = 2 / ((r : ℝ) - 2) := by
      simp [sG, sNu, sPhi2, hrp.primeFactors, Nat.cast_sub (show 2 ≤ r by omega)]
    rw [hsg, one_div_div]
    ring
  rw [hprod, Finset.prod_div_distrib, Finset.prod_const]
  simp only [sNu, Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hq.1]

private lemma sNu_gcd_mul_lcm {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    sNu (Nat.gcd a b) * sNu (Nat.lcm a b) = sNu a * sNu b := by
  have hgcd : (Nat.gcd a b).primeFactors = a.primeFactors ∩ b.primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_inter, Nat.dvd_gcd_iff,
      ha.ne_zero, hb.ne_zero, Nat.gcd_ne_zero_left ha.ne_zero, ne_eq, not_false_eq_true, and_true]
    tauto
  have hlcm : (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_union,
      ha.ne_zero, hb.ne_zero, Nat.lcm_ne_zero ha.ne_zero hb.ne_zero,
      ne_eq, not_false_eq_true, and_true]
    refine ⟨fun ⟨hp, hd⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases hp.dvd_mul.mp (hd.trans (Nat.lcm_dvd_mul a b)) with h1 | h2
      · exact Or.inl ⟨hp, h1⟩
      · exact Or.inr ⟨hp, h2⟩
    · rcases h with ⟨hp, h1⟩ | ⟨hp, h2⟩
      · exact ⟨hp, h1.trans (Nat.dvd_lcm_left a b)⟩
      · exact ⟨hp, h2.trans (Nat.dvd_lcm_right a b)⟩
  simp only [sNu, ← pow_add, hgcd, hlcm, add_comm (a.primeFactors ∩ b.primeFactors).card,
    Finset.card_union_add_card_inter]

private lemma card_roots_prime {d A r : ℕ} (hd : 1 ≤ d) (hA : 1 ≤ A) (hne : d ≠ A)
    (hr : r.Prime) (hrodd : Odd r)
    (hcop : r.Coprime (d * A * (max d A - min d A))) :
    ((Finset.range r).filter
      (fun x ↦ r ∣ (2 * d * x + 1) * (2 * A * x + 1))).card = 2 := by
  have : Fact r.Prime := ⟨hr⟩
  have h2ne : (2 : ZMod r) ≠ 0 := by
    intro h
    have hdvd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h)
    have hr2 : r = 2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hdvd
    rw [hr2] at hrodd
    exact Nat.not_even_iff_odd.mpr hrodd even_two
  have hdne : (d : ZMod r) ≠ 0 := by
    intro h
    have hdvd : r ∣ d := (ZMod.natCast_eq_zero_iff d r).mp h
    have hdΔ : r ∣ d * A * (max d A - min d A) :=
      hdvd.trans ((Nat.dvd_mul_right d A).trans (Nat.dvd_mul_right _ _))
    exact hr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl r) hdΔ)
  have hAne : (A : ZMod r) ≠ 0 := by
    intro h
    have hdvd : r ∣ A := (ZMod.natCast_eq_zero_iff A r).mp h
    have hdΔ : r ∣ d * A * (max d A - min d A) :=
      hdvd.trans ((Nat.dvd_mul_left A d).trans (Nat.dvd_mul_right _ _))
    exact hr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl r) hdΔ)
  have h2d : ((2 * d : ℕ) : ZMod r) ≠ 0 := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact mul_ne_zero h2ne hdne
  have h2A : ((2 * A : ℕ) : ZMod r) ≠ 0 := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact mul_ne_zero h2ne hAne
  set u₁ : ZMod r := -(((2 * d : ℕ) : ZMod r))⁻¹
  set u₂ : ZMod r := -(((2 * A : ℕ) : ZMod r))⁻¹
  have hu_ne : u₁ ≠ u₂ := by
    intro heq
    have hinv : (((2 * d : ℕ) : ZMod r))⁻¹ = (((2 * A : ℕ) : ZMod r))⁻¹ := neg_inj.mp heq
    have hmul : ((2 * d : ℕ) : ZMod r) = ((2 * A : ℕ) : ZMod r) := inv_inj.mp hinv
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hmul
    have hdA : (d : ZMod r) = (A : ZMod r) := mul_left_cancel₀ h2ne hmul
    have hdiff : ((max d A - min d A : ℕ) : ZMod r) = 0 := by
      rw [Nat.cast_sub (min_le_max (a := d) (b := A))]
      rcases le_total d A with hle | hle
      · simp [max_eq_right hle, min_eq_left hle, hdA]
      · simp [max_eq_left hle, min_eq_right hle, hdA]
    have hdvd : r ∣ max d A - min d A := (ZMod.natCast_eq_zero_iff _ r).mp hdiff
    have hdΔ : r ∣ d * A * (max d A - min d A) := hdvd.trans (Nat.dvd_mul_left _ _)
    have _ := hd
    have _ := hA
    have _ := hne
    exact hr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl r) hdΔ)
  have hset : (Finset.range r).filter (fun x ↦ r ∣ (2 * d * x + 1) * (2 * A * x + 1)) =
      {u₁.val, u₂.val} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ⟨hxr, hdvd⟩
      have hz : (((2 * d * x + 1) * (2 * A * x + 1) : ℕ) : ZMod r) = 0 :=
        (ZMod.natCast_eq_zero_iff _ r).mpr hdvd
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hz
      rcases mul_eq_zero.mp hz with h1 | h2
      · left
        have hx1 : (x : ZMod r) = u₁ := by
          have ha : ((2 * d : ℕ) : ZMod r) * (x : ZMod r) = -1 := by
            rw [Nat.cast_mul]
            exact eq_neg_of_add_eq_zero_left h1
          calc
            (x : ZMod r) = (((2 * d : ℕ) : ZMod r))⁻¹ *
                (((2 * d : ℕ) : ZMod r) * (x : ZMod r)) := by
              rw [inv_mul_cancel_left₀ h2d]
            _ = u₁ := by rw [ha]; simp [u₁]
        have hv := congrArg ZMod.val hx1
        rwa [ZMod.val_natCast_of_lt hxr] at hv
      · right
        have hx2 : (x : ZMod r) = u₂ := by
          have ha : ((2 * A : ℕ) : ZMod r) * (x : ZMod r) = -1 := by
            rw [Nat.cast_mul]
            exact eq_neg_of_add_eq_zero_left h2
          calc
            (x : ZMod r) = (((2 * A : ℕ) : ZMod r))⁻¹ *
                (((2 * A : ℕ) : ZMod r) * (x : ZMod r)) := by
              rw [inv_mul_cancel_left₀ h2A]
            _ = u₂ := by rw [ha]; simp [u₂]
        have hv := congrArg ZMod.val hx2
        rwa [ZMod.val_natCast_of_lt hxr] at hv
    · intro hmem
      rcases hmem with rfl | rfl
      · refine ⟨ZMod.val_lt u₁, (ZMod.natCast_eq_zero_iff _ r).mp ?_⟩
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
          ZMod.natCast_zmod_val]
        have h1 : (2 : ZMod r) * (d : ZMod r) * u₁ + 1 = 0 := by
          have hmul : ((2 * d : ℕ) : ZMod r) * u₁ = -1 := by
            simp only [u₁, mul_neg, mul_inv_cancel₀ h2d]
          rw [Nat.cast_mul, Nat.cast_ofNat] at hmul
          rw [hmul, neg_add_cancel]
        rw [h1, zero_mul]
      · refine ⟨ZMod.val_lt u₂, (ZMod.natCast_eq_zero_iff _ r).mp ?_⟩
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
          ZMod.natCast_zmod_val]
        have h2 : (2 : ZMod r) * (A : ZMod r) * u₂ + 1 = 0 := by
          have hmul : ((2 * A : ℕ) : ZMod r) * u₂ = -1 := by
            simp only [u₂, mul_neg, mul_inv_cancel₀ h2A]
          rw [Nat.cast_mul, Nat.cast_ofNat] at hmul
          rw [hmul, neg_add_cancel]
        rw [h2, mul_zero]
  rw [hset, Finset.card_pair]
  intro hv
  exact hu_ne (ZMod.val_injective r hv)

private lemma poly_modEq_dvd {d A m x y : ℕ} (hxy : x ≡ y [MOD m]) :
    m ∣ (2 * d * x + 1) * (2 * A * x + 1) ↔ m ∣ (2 * d * y + 1) * (2 * A * y + 1) := by
  have h1 : (2 * d * x + 1) * (2 * A * x + 1) ≡ (2 * d * y + 1) * (2 * A * y + 1) [MOD m] :=
    (((Nat.ModEq.refl (2 * d)).mul hxy).add (Nat.ModEq.refl 1)).mul
      (((Nat.ModEq.refl (2 * A)).mul hxy).add (Nat.ModEq.refl 1))
  exact ⟨fun h ↦ (Nat.modEq_zero_iff_dvd.mp ((h1.symm).trans (Nat.modEq_zero_iff_dvd.mpr h))),
    fun h ↦ (Nat.modEq_zero_iff_dvd.mp (h1.trans (Nat.modEq_zero_iff_dvd.mpr h)))⟩

private lemma card_roots_goodMod {d A q : ℕ} (hd : 1 ≤ d) (hA : 1 ≤ A) (hne : d ≠ A)
    (hq : GoodMod (d * A * (max d A - min d A)) q) :
    ((Finset.range q).filter
      (fun x ↦ q ∣ (2 * d * x + 1) * (2 * A * x + 1))).card = sNu q := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases hq1 : q = 1
    · subst hq1
      simp [sNu]
    · set r : ℕ := q.minFac
      have hrp : r.Prime := Nat.minFac_prime hq1
      have hrd : r ∣ q := Nat.minFac_dvd q
      set q' : ℕ := q / r
      have hmul : r * q' = q := Nat.mul_div_cancel' hrd
      have hq'lt : q' < q := Nat.div_lt_self (goodMod_pos hq) hrp.one_lt
      have hq' : GoodMod (d * A * (max d A - min d A)) q' :=
        goodMod_of_dvd hq (Nat.div_dvd_of_dvd hrd)
      have hcop : r.Coprime q' := by
        refine (hrp.coprime_iff_not_dvd).mpr fun hdvd ↦ ?_
        have hrr : r * r ∣ q := by
          rw [← hmul]
          exact Nat.mul_dvd_mul_left r hdvd
        exact hrp.ne_one (Nat.isUnit_iff.mp (hq.1 r hrr))
      have hr_good : GoodMod (d * A * (max d A - min d A)) r := goodMod_of_dvd hq hrd
      set P : ℕ → ℕ := fun x ↦ (2 * d * x + 1) * (2 * A * x + 1)
      set Fr := (Finset.range r).filter (fun a ↦ r ∣ P a)
      set Fq' := (Finset.range q').filter (fun b ↦ q' ∣ P b)
      have hcard : ((Finset.range q).filter (fun x ↦ q ∣ P x)).card = (Fr ×ˢ Fq').card := by
        refine Finset.card_bij (fun x _ ↦ (x % r, x % q')) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_range] at hx
          have h1 : r ∣ P (x % r) :=
            (poly_modEq_dvd (Nat.mod_modEq x r)).mpr (hrd.trans hx.2)
          have h2 : q' ∣ P (x % q') :=
            (poly_modEq_dvd (Nat.mod_modEq x q')).mpr ((Nat.div_dvd_of_dvd hrd).trans hx.2)
          exact Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x hrp.pos), h1⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x (goodMod_pos hq')), h2⟩⟩
        · intro x₁ hx₁ x₂ hx₂ heq
          simp only [Prod.mk.injEq] at heq
          have hxr : x₁ ≡ x₂ [MOD r] := heq.1
          have hxq : x₁ ≡ x₂ [MOD q'] := heq.2
          have hxm : x₁ ≡ x₂ [MOD q] := by
            rw [← hmul]
            rcases le_total x₁ x₂ with hle | hle
            · exact (Nat.modEq_iff_dvd' hle).mpr (hcop.mul_dvd_of_dvd_of_dvd
                ((Nat.modEq_iff_dvd' hle).mp hxr) ((Nat.modEq_iff_dvd' hle).mp hxq))
            · exact ((Nat.modEq_iff_dvd' hle).mpr (hcop.mul_dvd_of_dvd_of_dvd
                ((Nat.modEq_iff_dvd' hle).mp hxr.symm)
                ((Nat.modEq_iff_dvd' hle).mp hxq.symm))).symm
          have h1 : x₁ < q := Finset.mem_range.mp (Finset.mem_filter.mp hx₁).1
          have h2 : x₂ < q := Finset.mem_range.mp (Finset.mem_filter.mp hx₂).1
          rwa [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hxm
        · intro ⟨a, b⟩ hab
          rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
          simp only [Fr, Fq', Finset.mem_filter, Finset.mem_range] at ha hb
          set cr := Nat.chineseRemainder hcop a b
          set x : ℕ := cr.val % q
          have hxr : x ≡ a [MOD r] :=
            ((Nat.mod_modEq cr.val q).of_dvd hrd).trans cr.prop.1
          have hxq : x ≡ b [MOD q'] :=
            ((Nat.mod_modEq cr.val q).of_dvd (Nat.div_dvd_of_dvd hrd)).trans cr.prop.2
          have hdiv : q ∣ P x := by
            rw [← hmul]
            exact hcop.mul_dvd_of_dvd_of_dvd
              ((poly_modEq_dvd hxr).mpr ha.2) ((poly_modEq_dvd hxq).mpr hb.2)
          refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
            (Nat.mod_lt _ (goodMod_pos hq)), hdiv⟩, ?_⟩
          ext
          · simpa [Nat.ModEq, Nat.mod_eq_of_lt ha.1] using hxr
          · simpa [Nat.ModEq, Nat.mod_eq_of_lt hb.1] using hxq
      rw [hcard, Finset.card_product,
        card_roots_prime hd hA hne hrp hr_good.2.1 hr_good.2.2,
        ih q' hq'lt hq', ← hmul, sNu_mul hcop]
      simp [sNu, hrp.primeFactors]

private lemma abs_interval_roots_sub_le {d A q : ℕ} (hd : 1 ≤ d) (hA : 1 ≤ A) (hne : d ≠ A)
    (hq : GoodMod (d * A * (max d A - min d A)) q) (S : ℕ) :
    |(((Finset.Icc 1 S).filter
        (fun s ↦ q ∣ (2 * d * s + 1) * (2 * A * s + 1))).card : ℝ) -
      (S : ℝ) * ((sNu q : ℝ) / (q : ℝ))| ≤ (sNu q : ℝ) := by
  have hqp : 0 < q := goodMod_pos hq
  set P : ℕ → ℕ := fun s ↦ (2 * d * s + 1) * (2 * A * s + 1)
  have hblock : ∀ b : ℕ,
      ((Finset.Icc (b * q + 1) ((b + 1) * q)).filter (fun s ↦ q ∣ P s)).card = sNu q := by
    intro b
    rw [← card_roots_goodMod hd hA hne hq]
    refine Finset.card_bij (fun s _ ↦ s % q) ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter] at hs
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt s hqp), (poly_modEq_dvd (Nat.mod_modEq s q)).mpr hs.2⟩
    · intro s₁ hs₁ s₂ hs₂ heq
      simp only [Finset.mem_filter, Finset.mem_Icc] at hs₁ hs₂
      have hm : s₁ ≡ s₂ [MOD q] := heq
      have hb1 : (b + 1) * q = b * q + q := Nat.succ_mul b q
      rcases le_total s₁ s₂ with hle | hle
      · obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' hle).mp hm
        have hlt : q * c < q * 1 := by omega
        have hc1 : c < 1 := (Nat.mul_lt_mul_left hqp).mp hlt
        have hc0 : c = 0 := by omega
        simp only [hc0, mul_zero] at hc
        omega
      · obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' hle).mp hm.symm
        have hlt : q * c < q * 1 := by omega
        have hc1 : c < 1 := (Nat.mul_lt_mul_left hqp).mp hlt
        have hc0 : c = 0 := by omega
        simp only [hc0, mul_zero] at hc
        omega
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      by_cases hr0 : r = 0
      · subst hr0
        refine ⟨(b + 1) * q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, ?_⟩,
          Nat.mul_mod_left _ _⟩
        · exact ⟨by nlinarith, le_rfl⟩
        · have hm : (b + 1) * q ≡ 0 [MOD q] := by simp [Nat.ModEq]
          exact (poly_modEq_dvd hm).mpr hr.2
      · refine ⟨b * q + r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, ?_⟩, ?_⟩
        · exact ⟨by omega, by nlinarith⟩
        · have hm : b * q + r ≡ r [MOD q] := by
            simp [Nat.ModEq, Nat.mod_eq_of_lt hr.1]
          exact (poly_modEq_dvd hm).mpr hr.2
        · simp [Nat.mod_eq_of_lt hr.1]
  set m : ℕ := S / q
  set rem : ℕ := S % q
  have hS_eq : m * q + rem = S := by
    rw [mul_comm]
    exact Nat.div_add_mod S q
  have hpart : (Finset.Icc 1 S).filter (fun s ↦ q ∣ P s) =
      (Finset.Icc 1 (m * q)).filter (fun s ↦ q ∣ P s) ∪
      (Finset.Icc (m * q + 1) S).filter (fun s ↦ q ∣ P s) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc]
    constructor
    · intro ⟨⟨h1, h2⟩, hp⟩
      by_cases hle : s ≤ m * q
      · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨h1, by omega⟩, hp⟩
      · exact ⟨⟨by omega, h2⟩, hp⟩
  have hdisj : Disjoint ((Finset.Icc 1 (m * q)).filter (fun s ↦ q ∣ P s))
      ((Finset.Icc (m * q + 1) S).filter (fun s ↦ q ∣ P s)) := by
    refine Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_Icc] at hs₁ hs₂
    omega
  have hmain : ∀ t : ℕ, ((Finset.Icc 1 (t * q)).filter (fun s ↦ q ∣ P s)).card = t * sNu q := by
    intro t
    induction t with
    | zero => simp
    | succ k ih =>
      have hu : (Finset.Icc 1 ((k + 1) * q)).filter (fun s ↦ q ∣ P s) =
          (Finset.Icc 1 (k * q)).filter (fun s ↦ q ∣ P s) ∪
          (Finset.Icc (k * q + 1) ((k + 1) * q)).filter (fun s ↦ q ∣ P s) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc]
        have hk : k * q ≤ (k + 1) * q := by nlinarith
        constructor
        · intro ⟨⟨h1, h2⟩, hp⟩
          by_cases hle : s ≤ k * q
          · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
          · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
        · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
      have hd' : Disjoint ((Finset.Icc 1 (k * q)).filter (fun s ↦ q ∣ P s))
          ((Finset.Icc (k * q + 1) ((k + 1) * q)).filter (fun s ↦ q ∣ P s)) := by
        refine Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_Icc] at hs₁ hs₂
        omega
      rw [hu, Finset.card_union_of_disjoint hd', ih, hblock k, Nat.succ_mul]
  have hmain' : ((Finset.Icc 1 (m * q)).filter (fun s ↦ q ∣ P s)).card = m * sNu q := hmain m
  have hrem_le : ((Finset.Icc (m * q + 1) S).filter (fun s ↦ q ∣ P s)).card ≤ sNu q := by
    have hsub : (Finset.Icc (m * q + 1) S).filter (fun s ↦ q ∣ P s) ⊆
        (Finset.Icc (m * q + 1) ((m + 1) * q)).filter (fun s ↦ q ∣ P s) := by
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_Icc] at hs ⊢
      have hrem_lt : rem < q := Nat.mod_lt S hqp
      have hSle : S ≤ (m + 1) * q := by nlinarith
      exact ⟨⟨hs.1.1, hs.1.2.trans hSle⟩, hs.2⟩
    exact (Finset.card_le_card hsub).trans_eq (hblock m)
  rw [hpart, Finset.card_union_of_disjoint hdisj, hmain']
  set c : ℕ := ((Finset.Icc (m * q + 1) S).filter (fun s ↦ q ∣ P s)).card
  have hc_nn : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  have hc_le : (c : ℝ) ≤ (sNu q : ℝ) := by exact_mod_cast hrem_le
  have hrem_lt : (rem : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Nat.mod_lt S hqp).le
  have hSr : (S : ℝ) * ((sNu q : ℝ) / (q : ℝ)) =
      (m : ℝ) * (sNu q : ℝ) + ((rem : ℝ) / (q : ℝ)) * (sNu q : ℝ) := by
    have hSc : (S : ℝ) = (m : ℝ) * (q : ℝ) + (rem : ℝ) := by
      exact_mod_cast hS_eq.symm
    have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast hqp.ne'
    rw [hSc]
    field_simp
  have hr_nn : (0 : ℝ) ≤ ((rem : ℝ) / (q : ℝ)) * (sNu q : ℝ) := by positivity
  have hr_le : ((rem : ℝ) / (q : ℝ)) * (sNu q : ℝ) ≤ (sNu q : ℝ) := by
    have hd1 : (rem : ℝ) / (q : ℝ) ≤ 1 :=
      (div_le_one (by exact_mod_cast hqp)).mpr hrem_lt
    calc
      ((rem : ℝ) / (q : ℝ)) * (sNu q : ℝ) ≤ 1 * (sNu q : ℝ) :=
        mul_le_mul_of_nonneg_right hd1 (Nat.cast_nonneg _)
      _ = (sNu q : ℝ) := one_mul _
  rw [hSr, Nat.cast_add, Nat.cast_mul, abs_le]
  constructor <;> linarith

private lemma selberg_raw_bound {d A : ℕ} (hd : 1 ≤ d) (hA : 1 ≤ A) (hne : d ≠ A)
    (S z : ℕ) (hz : 1 ≤ z) :
    (((Finset.Icc 1 S).filter
        (fun s ↦ (2 * d * s + 1).Prime ∧ (2 * A * s + 1).Prime)).card : ℝ) ≤
      (z : ℝ) +
      (S : ℝ) / (∑ q ∈ (Finset.Icc 1 z).filter (GoodMod (d * A * (max d A - min d A))), sG q) +
      (z : ℝ) ^ 6 := by
  set Δ : ℕ := d * A * (max d A - min d A)
  set Qz : Finset ℕ := (Finset.Icc 1 z).filter (GoodMod Δ)
  set G : ℝ := ∑ q ∈ Qz, sG q
  have h1mem : 1 ∈ Qz := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hz⟩, goodMod_one Δ⟩
  have hG1 : 1 ≤ G := by
    have hg1 : sG 1 = 1 := by simp [sG, sNu, sPhi2]
    have hle : sG 1 ≤ G :=
      Finset.single_le_sum (f := sG) (fun q hq ↦ (sG_pos (Finset.mem_filter.mp hq).2).le) h1mem
    linarith
  have hG_pos : 0 < G := lt_of_lt_of_le zero_lt_one hG1
  set lam : ℕ → ℝ := fun q ↦
    (sMu q / G) * ((q : ℝ) / (sPhi2 q : ℝ)) *
      ∑ u ∈ Qz.filter (fun u ↦ q * u ≤ z ∧ q.Coprime u), sG u
  have hlam1 : lam 1 = 1 := by
    have hfilt : Qz.filter (fun u ↦ 1 * u ≤ z ∧ (1 : ℕ).Coprime u) = Qz := by
      refine Finset.filter_true_of_mem fun u hu ↦ ?_
      simp only [Qz, Finset.mem_filter, Finset.mem_Icc] at hu
      exact ⟨by simpa using hu.1.2, Nat.coprime_one_left u⟩
    have h1s : sMu 1 = 1 := by simp [sMu]
    have h1p : sPhi2 1 = 1 := by simp [sPhi2]
    simp only [lam, hfilt, h1s, h1p, Nat.cast_one, div_one, mul_one]
    exact one_div_mul_cancel hG_pos.ne'
  have hlam_abs : ∀ q ∈ Qz, |lam q| ≤ (z : ℝ) := by
    intro q hq
    have hq_mem := Finset.mem_filter.mp hq
    have hqz : q ≤ z := (Finset.mem_Icc.mp hq_mem.1).2
    have hq_good : GoodMod Δ q := hq_mem.2
    have hsub_sum : ∑ u ∈ Qz.filter (fun u ↦ q * u ≤ z ∧ q.Coprime u), sG u ≤ G :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Qz)
        fun u hu _ ↦ (sG_pos (Finset.mem_filter.mp hu).2).le
    have hsub_nn : 0 ≤ ∑ u ∈ Qz.filter (fun u ↦ q * u ≤ z ∧ q.Coprime u), sG u :=
      Finset.sum_nonneg fun u hu ↦
        (sG_pos (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2).le
    have hmu_abs : |sMu q| = 1 := by simp [sMu]
    have hphi_ge : (1 : ℝ) ≤ (sPhi2 q : ℝ) := by exact_mod_cast sPhi2_pos hq_good
    have hq_div : (q : ℝ) / (sPhi2 q : ℝ) ≤ (q : ℝ) :=
      div_le_self (Nat.cast_nonneg q) hphi_ge
    rw [abs_mul, abs_mul, abs_div, hmu_abs, abs_of_pos hG_pos,
      abs_of_nonneg (by positivity), abs_of_nonneg hsub_nn]
    calc
      1 / G * ((q : ℝ) / (sPhi2 q : ℝ)) *
          (∑ u ∈ Qz.filter (fun u ↦ q * u ≤ z ∧ q.Coprime u), sG u)
          ≤ 1 / G * (q : ℝ) * G := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hq_div (by positivity))
          hsub_sum hsub_nn (by positivity)
      _ = (q : ℝ) := by field_simp
      _ ≤ (z : ℝ) := by exact_mod_cast hqz
  have hy : ∀ e ∈ Qz,
      ∑ q ∈ Qz.filter (fun q ↦ e ∣ q), lam q * ((sNu q : ℝ) / (q : ℝ)) =
        sMu e * sG e / G := by
    intro e he
    have he_good : GoodMod Δ e := (Finset.mem_filter.mp he).2
    have hterm : ∀ q ∈ Qz.filter (fun q ↦ e ∣ q),
        lam q * ((sNu q : ℝ) / (q : ℝ)) =
          (1 / G) * ∑ m ∈ Qz.filter (fun m ↦ q ∣ m), sMu q * sG m := by
      intro q hq
      have hqQ : q ∈ Qz := (Finset.mem_filter.mp hq).1
      have hq_good : GoodMod Δ q := (Finset.mem_filter.mp hqQ).2
      have hqp : (q : ℝ) ≠ 0 := by exact_mod_cast (goodMod_pos hq_good).ne'
      have hbij : sG q * ∑ u ∈ Qz.filter (fun u ↦ q * u ≤ z ∧ q.Coprime u), sG u =
          ∑ m ∈ Qz.filter (fun m ↦ q ∣ m), sG m := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun u _ ↦ q * u) ?_ ?_ ?_ ?_
        · intro u hu
          simp only [Finset.mem_filter] at hu
          have hu_good : GoodMod Δ u := (Finset.mem_filter.mp hu.1).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_,
            goodMod_mul hq_good hu_good hu.2.2⟩, dvd_mul_right q u⟩
          exact ⟨Nat.mul_pos (goodMod_pos hq_good) (goodMod_pos hu_good), hu.2.1⟩
        · intro u₁ _ u₂ _ heq
          exact mul_left_cancel₀ (goodMod_pos hq_good).ne' heq
        · intro m hm
          rcases Finset.mem_filter.mp hm with ⟨hmQ, hqm⟩
          rcases Finset.mem_filter.mp hmQ with ⟨hmI, hm_good⟩
          set u : ℕ := m / q
          have hmul : q * u = m := Nat.mul_div_cancel' hqm
          have hu_good : GoodMod Δ u := goodMod_of_dvd hm_good (Nat.div_dvd_of_dvd hqm)
          have hcop : q.Coprime u :=
            Nat.coprime_of_squarefree_mul (hmul.symm ▸ hm_good.1)
          have huz : u ≤ z := (Nat.div_le_self m q).trans (Finset.mem_Icc.mp hmI).2
          refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨goodMod_pos hu_good, huz⟩, hu_good⟩,
            hmul.symm ▸ (Finset.mem_Icc.mp hmI).2, hcop⟩, hmul⟩
        · intro u hu
          exact (sG_mul (Finset.mem_filter.mp hu).2.2).symm
      have halg : lam q * ((sNu q : ℝ) / (q : ℝ)) =
          (1 / G) * (sMu q * (sG q *
            ∑ u ∈ Qz.filter (fun u ↦ q * u ≤ z ∧ q.Coprime u), sG u)) := by
        simp only [lam, sG]
        field_simp
      rw [halg, hbij, Finset.mul_sum]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hswap : ∑ q ∈ Qz.filter (fun q ↦ e ∣ q),
        ∑ m ∈ Qz.filter (fun m ↦ q ∣ m), sMu q * sG m =
        ∑ m ∈ Qz.filter (fun m ↦ e ∣ m),
          sG m * ∑ q ∈ m.divisors.filter (fun q ↦ e ∣ q), sMu q := by
      have hl : ∑ q ∈ Qz.filter (fun q ↦ e ∣ q),
          ∑ m ∈ Qz.filter (fun m ↦ q ∣ m), sMu q * sG m =
          ∑ q ∈ Qz, ∑ m ∈ Qz, if e ∣ q ∧ q ∣ m then sMu q * sG m else 0 := by
        simp only [Finset.sum_filter]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        split_ifs with heq
        · refine Finset.sum_congr rfl fun m _ ↦ ?_
          simp [heq]
        · symm
          exact Finset.sum_eq_zero fun m _ ↦ by simp [heq]
      rw [hl, Finset.sum_comm]
      simp only [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_mem := Finset.mem_filter.mp hm
      have hmz : m ≤ z := (Finset.mem_Icc.mp hm_mem.1).2
      have hm_good : GoodMod Δ m := hm_mem.2
      by_cases hem : e ∣ m
      · simp only [hem, ↓reduceIte, mul_ite, mul_zero]
        rw [← Finset.sum_filter (s := Qz) (p := fun x ↦ e ∣ x ∧ x ∣ m),
          ← Finset.sum_filter (s := m.divisors) (p := fun x ↦ e ∣ x)]
        have hfeq : Qz.filter (fun x ↦ e ∣ x ∧ x ∣ m) = m.divisors.filter (fun x ↦ e ∣ x) := by
          ext x
          simp only [Qz, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
          refine ⟨fun ⟨_, he, hx⟩ ↦ ⟨⟨hx, hm_good.1.ne_zero⟩, he⟩, fun ⟨⟨hx, _⟩, he⟩ ↦ ?_⟩
          have hxg := goodMod_of_dvd hm_good hx
          exact ⟨⟨⟨goodMod_pos hxg, (Nat.le_of_dvd (goodMod_pos hm_good) hx).trans hmz⟩, hxg⟩,
            he, hx⟩
        rw [hfeq]
        exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
      · simp only [hem, ↓reduceIte]
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        split_ifs with h
        · exact absurd (h.1.trans h.2) hem
        · rfl
    rw [hswap]
    have hinner : ∀ m ∈ Qz.filter (fun m ↦ e ∣ m),
        ∑ q ∈ m.divisors.filter (fun q ↦ e ∣ q), sMu q = if m = e then sMu e else 0 := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmQ, hem⟩
      have hm_good : GoodMod Δ m := (Finset.mem_filter.mp hmQ).2
      set k : ℕ := m / e
      have hmul : e * k = m := Nat.mul_div_cancel' hem
      have hk_sq : Squarefree k := hm_good.1.squarefree_of_dvd (Nat.div_dvd_of_dvd hem)
      have hcop_ek : e.Coprime k := Nat.coprime_of_squarefree_mul (hmul.symm ▸ hm_good.1)
      have hbij : ∑ q ∈ m.divisors.filter (fun q ↦ e ∣ q), sMu q =
          sMu e * ∑ w ∈ k.divisors, sMu w := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun q _ ↦ q / e) ?_ ?_ ?_ ?_
        · intro q hq
          rcases Finset.mem_filter.mp hq with ⟨hqd, heq⟩
          have hqm : q ∣ m := Nat.dvd_of_mem_divisors hqd
          refine Nat.mem_divisors.mpr ⟨?_, hk_sq.ne_zero⟩
          have h1 : e * (q / e) ∣ e * k := by rwa [Nat.mul_div_cancel' heq, hmul]
          exact (Nat.mul_dvd_mul_iff_left (goodMod_pos he_good)).mp h1
        · intro q₁ hq₁ q₂ hq₂ hdiv
          have he₁ : e ∣ q₁ := (Finset.mem_filter.mp hq₁).2
          have he₂ : e ∣ q₂ := (Finset.mem_filter.mp hq₂).2
          rw [← Nat.mul_div_cancel' he₁, ← Nat.mul_div_cancel' he₂, hdiv]
        · intro w hw
          have hwk : w ∣ k := Nat.dvd_of_mem_divisors hw
          refine ⟨e * w, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
            ⟨hmul ▸ Nat.mul_dvd_mul_left e hwk, hm_good.1.ne_zero⟩, dvd_mul_right e w⟩,
            Nat.mul_div_cancel_left w (goodMod_pos he_good)⟩
        · intro q hq
          rcases Finset.mem_filter.mp hq with ⟨hqd, heq⟩
          have hwk : q / e ∣ k := by
            have h1 : e * (q / e) ∣ e * k := by
              rw [Nat.mul_div_cancel' heq, hmul]
              exact Nat.dvd_of_mem_divisors hqd
            exact (Nat.mul_dvd_mul_iff_left (goodMod_pos he_good)).mp h1
          conv_lhs => rw [← Nat.mul_div_cancel' heq]
          exact sMu_mul (hcop_ek.coprime_dvd_right hwk)
      rw [hbij, sum_divisors_sMu hk_sq]
      have hk1 : k = 1 ↔ m = e := by
        constructor
        · intro h
          rw [← hmul, h, mul_one]
        · intro h
          subst h
          exact Nat.div_self (goodMod_pos he_good)
      by_cases hme : m = e
      · simp [hme, hk1.mpr hme]
      · have hkne : k ≠ 1 := fun h ↦ hme (hk1.mp h)
        simp [hme, hkne]
    have hsum_m : ∑ m ∈ Qz.filter (fun m ↦ e ∣ m),
        sG m * (∑ q ∈ m.divisors.filter (fun q ↦ e ∣ q), sMu q) = sG e * sMu e := by
      have he_mem : e ∈ Qz.filter (fun m ↦ e ∣ m) := Finset.mem_filter.mpr ⟨he, dvd_refl e⟩
      rw [Finset.sum_eq_single e]
      · rw [hinner e he_mem]
        simp
      · intro m hm hme
        rw [hinner m hm]
        simp [hme]
      · intro hnot
        exact absurd he_mem hnot
    rw [hsum_m]
    ring
  have hdiag : ∑ q₁ ∈ Qz, ∑ q₂ ∈ Qz,
      lam q₁ * lam q₂ * ((sNu (Nat.lcm q₁ q₂) : ℝ) / (Nat.lcm q₁ q₂ : ℝ)) = 1 / G := by
    have hrewrite : ∀ q₁ ∈ Qz, ∀ q₂ ∈ Qz,
        lam q₁ * lam q₂ * ((sNu (Nat.lcm q₁ q₂) : ℝ) / (Nat.lcm q₁ q₂ : ℝ)) =
          ∑ e ∈ Qz, if e ∣ q₁ ∧ e ∣ q₂ then
            ((1 : ℝ) / sG e) * (lam q₁ * ((sNu q₁ : ℝ) / (q₁ : ℝ))) *
              (lam q₂ * ((sNu q₂ : ℝ) / (q₂ : ℝ)))
          else 0 := by
      intro q₁ hq₁ q₂ hq₂
      have hg₁ : GoodMod Δ q₁ := (Finset.mem_filter.mp hq₁).2
      have hg₂ : GoodMod Δ q₂ := (Finset.mem_filter.mp hq₂).2
      set c : ℕ := Nat.gcd q₁ q₂
      have hcg : GoodMod Δ c := goodMod_of_dvd hg₁ (Nat.gcd_dvd_left q₁ q₂)
      have hprod_q : (c : ℝ) * (Nat.lcm q₁ q₂ : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) := by
        exact_mod_cast Nat.gcd_mul_lcm q₁ q₂
      have hprod_nu : (sNu c : ℝ) * (sNu (Nat.lcm q₁ q₂) : ℝ) = (sNu q₁ : ℝ) * (sNu q₂ : ℝ) := by
        exact_mod_cast sNu_gcd_mul_lcm hg₁.1 hg₂.1
      have hq₁ne : (q₁ : ℝ) ≠ 0 := by exact_mod_cast (goodMod_pos hg₁).ne'
      have hq₂ne : (q₂ : ℝ) ≠ 0 := by exact_mod_cast (goodMod_pos hg₂).ne'
      have hcne : (c : ℝ) ≠ 0 := by exact_mod_cast (goodMod_pos hcg).ne'
      have hlne : (Nat.lcm q₁ q₂ : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.lcm_ne_zero hg₁.1.ne_zero hg₂.1.ne_zero)
      have hnuc : (sNu c : ℝ) ≠ 0 := by exact_mod_cast (sNu_pos c).ne'
      have hfrac : (sNu (Nat.lcm q₁ q₂) : ℝ) / (Nat.lcm q₁ q₂ : ℝ) =
          ((sNu q₁ : ℝ) / (q₁ : ℝ)) * ((sNu q₂ : ℝ) / (q₂ : ℝ)) * ((c : ℝ) / (sNu c : ℝ)) := by
        rw [div_mul_div_comm, div_mul_div_comm,
          div_eq_div_iff hlne (mul_ne_zero (mul_ne_zero hq₁ne hq₂ne) hnuc)]
        calc
          (sNu (Nat.lcm q₁ q₂) : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ) * (sNu c : ℝ))
              = ((sNu c : ℝ) * (sNu (Nat.lcm q₁ q₂) : ℝ)) * ((q₁ : ℝ) * (q₂ : ℝ)) := by ring
          _ = ((sNu q₁ : ℝ) * (sNu q₂ : ℝ)) * ((c : ℝ) * (Nat.lcm q₁ q₂ : ℝ)) := by
            rw [hprod_nu, hprod_q]
          _ = (sNu q₁ : ℝ) * (sNu q₂ : ℝ) * (c : ℝ) * (Nat.lcm q₁ q₂ : ℝ) := by ring
      have hdiv_eq : Qz.filter (fun e ↦ e ∣ q₁ ∧ e ∣ q₂) = c.divisors := by
        ext e
        simp only [c, Qz, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors,
          Nat.dvd_gcd_iff, hcg.1.ne_zero, ne_eq, not_false_eq_true, and_true]
        refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨⟨?_, ?_⟩, goodMod_of_dvd hg₁ h.1⟩, h⟩⟩
        · exact goodMod_pos (goodMod_of_dvd hg₁ h.1)
        · exact (Nat.le_of_dvd (goodMod_pos hg₁) h.1).trans
            (Finset.mem_Icc.mp (Finset.mem_filter.mp hq₁).1).2
      rw [hfrac, ← sum_divisors_inv_sG hcg, ← hdiv_eq, Finset.sum_filter,
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      split_ifs <;> ring
    calc
      ∑ q₁ ∈ Qz, ∑ q₂ ∈ Qz,
          lam q₁ * lam q₂ * ((sNu (Nat.lcm q₁ q₂) : ℝ) / (Nat.lcm q₁ q₂ : ℝ))
          = ∑ q₁ ∈ Qz, ∑ q₂ ∈ Qz, ∑ e ∈ Qz,
              if e ∣ q₁ ∧ e ∣ q₂ then
                ((1 : ℝ) / sG e) * (lam q₁ * ((sNu q₁ : ℝ) / (q₁ : ℝ))) *
                  (lam q₂ * ((sNu q₂ : ℝ) / (q₂ : ℝ)))
              else 0 :=
        Finset.sum_congr rfl fun q₁ hq₁ ↦ Finset.sum_congr rfl fun q₂ hq₂ ↦
          hrewrite q₁ hq₁ q₂ hq₂
      _ = ∑ e ∈ Qz, ((1 : ℝ) / sG e) *
            (∑ q₁ ∈ Qz.filter (fun q ↦ e ∣ q), lam q₁ * ((sNu q₁ : ℝ) / (q₁ : ℝ))) *
            (∑ q₂ ∈ Qz.filter (fun q ↦ e ∣ q), lam q₂ * ((sNu q₂ : ℝ) / (q₂ : ℝ))) := by
        trans ∑ e ∈ Qz, ∑ q₁ ∈ Qz, ∑ q₂ ∈ Qz,
          if e ∣ q₁ ∧ e ∣ q₂ then
            ((1 : ℝ) / sG e) * (lam q₁ * ((sNu q₁ : ℝ) / (q₁ : ℝ))) *
              (lam q₂ * ((sNu q₂ : ℝ) / (q₂ : ℝ)))
          else 0
        · trans ∑ q₁ ∈ Qz, ∑ e ∈ Qz, ∑ q₂ ∈ Qz,
            if e ∣ q₁ ∧ e ∣ q₂ then
              ((1 : ℝ) / sG e) * (lam q₁ * ((sNu q₁ : ℝ) / (q₁ : ℝ))) *
                (lam q₂ * ((sNu q₂ : ℝ) / (q₂ : ℝ)))
            else 0
          · exact Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_comm
          · exact Finset.sum_comm
        · refine Finset.sum_congr rfl fun e _ ↦ ?_
          simp_rw [Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ ?_
          by_cases h1 : e ∣ q₁
          · by_cases h2 : e ∣ q₂
            · simp only [h1, h2, and_self, ↓reduceIte]
              ring
            · simp [h1, h2]
          · simp [h1]
      _ = ∑ e ∈ Qz, sG e / G ^ 2 := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        rw [hy e he]
        have hmu_sq : sMu e ^ 2 = 1 := by
          rw [sMu, ← pow_mul, mul_comm, pow_mul]
          norm_num
        have hge : sG e ≠ 0 := (sG_pos (Finset.mem_filter.mp he).2).ne'
        have hGne : G ≠ 0 := hG_pos.ne'
        have hnum : (1 : ℝ) / sG e * (sMu e * sG e / G) * (sMu e * sG e / G) =
            sMu e ^ 2 * (sG e / G ^ 2) := by field_simp
        rw [hnum, hmu_sq, one_mul]
      _ = 1 / G := by
        rw [← Finset.sum_div]
        change G / G ^ 2 = 1 / G
        field_simp
  set P : ℕ → ℕ := fun s ↦ (2 * d * s + 1) * (2 * A * s + 1)
  have hsieve_sum : ∑ s ∈ Finset.Icc 1 S, (∑ q ∈ Qz.filter (fun q ↦ q ∣ P s), lam q) ^ 2 ≤
      (S : ℝ) / G + (z : ℝ) ^ 6 := by
    have hexp : ∑ s ∈ Finset.Icc 1 S, (∑ q ∈ Qz.filter (fun q ↦ q ∣ P s), lam q) ^ 2 =
        ∑ q₁ ∈ Qz, ∑ q₂ ∈ Qz, lam q₁ * lam q₂ *
          (((Finset.Icc 1 S).filter (fun s ↦ Nat.lcm q₁ q₂ ∣ P s)).card : ℝ) := by
      have h1 : ∀ s ∈ Finset.Icc 1 S,
          (∑ q ∈ Qz.filter (fun q ↦ q ∣ P s), lam q) ^ 2 =
            ∑ q₁ ∈ Qz, ∑ q₂ ∈ Qz,
              if Nat.lcm q₁ q₂ ∣ P s then lam q₁ * lam q₂ else 0 := by
        intro s _
        rw [sq, Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
        by_cases h1' : q₁ ∣ P s <;> by_cases h2' : q₂ ∣ P s <;>
          simp [Nat.lcm_dvd_iff, h1', h2']
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hexp]
    have hdiff : (∑ q₁ ∈ Qz, ∑ q₂ ∈ Qz, lam q₁ * lam q₂ *
          (((Finset.Icc 1 S).filter (fun s ↦ Nat.lcm q₁ q₂ ∣ P s)).card : ℝ)) -
        (S : ℝ) * (∑ q₁ ∈ Qz, ∑ q₂ ∈ Qz,
          lam q₁ * lam q₂ * ((sNu (Nat.lcm q₁ q₂) : ℝ) / (Nat.lcm q₁ q₂ : ℝ))) ≤
        (z : ℝ) ^ 6 := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hterm : ∀ q₁ ∈ Qz, ∀ q₂ ∈ Qz,
          lam q₁ * lam q₂ *
            (((Finset.Icc 1 S).filter (fun s ↦ Nat.lcm q₁ q₂ ∣ P s)).card : ℝ) -
          (S : ℝ) * (lam q₁ * lam q₂ * ((sNu (Nat.lcm q₁ q₂) : ℝ) / (Nat.lcm q₁ q₂ : ℝ))) ≤
          (z : ℝ) ^ 4 := by
        intro q₁ hq₁ q₂ hq₂
        set L : ℕ := Nat.lcm q₁ q₂
        have hLg : GoodMod Δ L :=
          goodMod_lcm (Finset.mem_filter.mp hq₁).2 (Finset.mem_filter.mp hq₂).2
        have herr := abs_interval_roots_sub_le hd hA hne hLg S
        have hfactor : lam q₁ * lam q₂ *
              (((Finset.Icc 1 S).filter (fun s ↦ L ∣ P s)).card : ℝ) -
            (S : ℝ) * (lam q₁ * lam q₂ * ((sNu L : ℝ) / (L : ℝ))) =
            (lam q₁ * lam q₂) *
              ((((Finset.Icc 1 S).filter (fun s ↦ L ∣ P s)).card : ℝ) -
                (S : ℝ) * ((sNu L : ℝ) / (L : ℝ))) := by ring
        rw [hfactor]
        have hnu_le : (sNu L : ℝ) ≤ (z : ℝ) ^ 2 := by
          have h1 : sNu L ≤ L := sNu_le_self hLg.1
          have h2 : L ≤ q₁ * q₂ := Nat.le_of_dvd
            (Nat.mul_pos (goodMod_pos (Finset.mem_filter.mp hq₁).2)
              (goodMod_pos (Finset.mem_filter.mp hq₂).2))
            (Nat.lcm_dvd_mul q₁ q₂)
          have hq₁z : q₁ ≤ z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq₁).1).2
          have hq₂z : q₂ ≤ z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq₂).1).2
          have h3 : sNu L ≤ z ^ 2 := by
            rw [sq]
            exact (h1.trans h2).trans (Nat.mul_le_mul hq₁z hq₂z)
          exact_mod_cast h3
        calc
          (lam q₁ * lam q₂) *
              ((((Finset.Icc 1 S).filter (fun s ↦ L ∣ P s)).card : ℝ) -
                (S : ℝ) * ((sNu L : ℝ) / (L : ℝ)))
              ≤ |(lam q₁ * lam q₂) *
                  ((((Finset.Icc 1 S).filter (fun s ↦ L ∣ P s)).card : ℝ) -
                    (S : ℝ) * ((sNu L : ℝ) / (L : ℝ)))| := le_abs_self _
          _ = |lam q₁| * |lam q₂| *
              |(((Finset.Icc 1 S).filter (fun s ↦ L ∣ P s)).card : ℝ) -
                (S : ℝ) * ((sNu L : ℝ) / (L : ℝ))| := by rw [abs_mul, abs_mul]
          _ ≤ ((z : ℝ) * (z : ℝ)) * (sNu L : ℝ) :=
            mul_le_mul (mul_le_mul (hlam_abs q₁ hq₁) (hlam_abs q₂ hq₂)
              (abs_nonneg _) (Nat.cast_nonneg z))
              herr (abs_nonneg _) (by positivity)
          _ ≤ ((z : ℝ) * (z : ℝ)) * (z : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hnu_le (by positivity)
          _ = (z : ℝ) ^ 4 := by ring
      have hQz_card : (Qz.card : ℝ) ≤ (z : ℝ) := by
        have hc : Qz.card ≤ (Finset.Icc 1 z).card := Finset.card_filter_le _ _
        simp only [Nat.card_Icc, show z + 1 - 1 = z by omega] at hc
        exact_mod_cast hc
      calc
        ∑ q₁ ∈ Qz, ∑ q₂ ∈ Qz,
            (lam q₁ * lam q₂ *
                (((Finset.Icc 1 S).filter (fun s ↦ Nat.lcm q₁ q₂ ∣ P s)).card : ℝ) -
              (S : ℝ) * (lam q₁ * lam q₂ *
                ((sNu (Nat.lcm q₁ q₂) : ℝ) / (Nat.lcm q₁ q₂ : ℝ))))
            ≤ ∑ _q₁ ∈ Qz, ∑ _q₂ ∈ Qz, (z : ℝ) ^ 4 :=
          Finset.sum_le_sum fun q₁ hq₁ ↦ Finset.sum_le_sum fun q₂ hq₂ ↦ hterm q₁ hq₁ q₂ hq₂
        _ = (Qz.card : ℝ) * ((Qz.card : ℝ) * (z : ℝ) ^ 4) := by simp
        _ ≤ (z : ℝ) * ((z : ℝ) * (z : ℝ) ^ 4) :=
          mul_le_mul hQz_card (mul_le_mul_of_nonneg_right hQz_card (by positivity))
            (by positivity) (Nat.cast_nonneg z)
        _ = (z : ℝ) ^ 6 := by ring
    rw [hdiag] at hdiff
    have hsd : (S : ℝ) * (1 / G) = (S : ℝ) / G := mul_one_div _ _
    linarith
  have hcount : (((Finset.Icc 1 S).filter
      (fun s ↦ (2 * d * s + 1).Prime ∧ (2 * A * s + 1).Prime ∧ z < s)).card : ℝ) ≤
      ∑ s ∈ Finset.Icc 1 S, (∑ q ∈ Qz.filter (fun q ↦ q ∣ P s), lam q) ^ 2 := by
    have h1 : ∀ s ∈ (Finset.Icc 1 S).filter
        (fun s ↦ (2 * d * s + 1).Prime ∧ (2 * A * s + 1).Prime ∧ z < s),
        (1 : ℝ) ≤ (∑ q ∈ Qz.filter (fun q ↦ q ∣ P s), lam q) ^ 2 := by
      intro s hs
      rcases (Finset.mem_filter.mp hs).2 with ⟨hp₁, hp₂, hzs⟩
      have honly : Qz.filter (fun q ↦ q ∣ P s) = {1} := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_singleton]
        refine ⟨fun ⟨hqQ, hqd⟩ ↦ ?_, fun hq1 ↦ by subst hq1; exact ⟨h1mem, one_dvd _⟩⟩
        by_contra hq1
        set r : ℕ := q.minFac
        have hrp : r.Prime := Nat.minFac_prime hq1
        have hrd : r ∣ q := Nat.minFac_dvd q
        have hqz : q ≤ z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hqQ).1).2
        have hrz : r ≤ z := (Nat.le_of_dvd (goodMod_pos (Finset.mem_filter.mp hqQ).2) hrd).trans hqz
        rcases hrp.dvd_mul.mp (hrd.trans hqd) with h1' | h2'
        · have heq := (Nat.prime_dvd_prime_iff_eq hrp hp₁).mp h1'
          nlinarith
        · have heq := (Nat.prime_dvd_prime_iff_eq hrp hp₂).mp h2'
          nlinarith
      rw [honly, Finset.sum_singleton, hlam1, one_pow]
    calc
      (((Finset.Icc 1 S).filter
          (fun s ↦ (2 * d * s + 1).Prime ∧ (2 * A * s + 1).Prime ∧ z < s)).card : ℝ)
          = ∑ _s ∈ (Finset.Icc 1 S).filter
              (fun s ↦ (2 * d * s + 1).Prime ∧ (2 * A * s + 1).Prime ∧ z < s), (1 : ℝ) := by
        simp
      _ ≤ ∑ s ∈ (Finset.Icc 1 S).filter
            (fun s ↦ (2 * d * s + 1).Prime ∧ (2 * A * s + 1).Prime ∧ z < s),
            (∑ q ∈ Qz.filter (fun q ↦ q ∣ P s), lam q) ^ 2 :=
        Finset.sum_le_sum h1
      _ ≤ ∑ s ∈ Finset.Icc 1 S, (∑ q ∈ Qz.filter (fun q ↦ q ∣ P s), lam q) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
  have hsplit : ((Finset.Icc 1 S).filter
      (fun s ↦ (2 * d * s + 1).Prime ∧ (2 * A * s + 1).Prime)).card ≤
      z + ((Finset.Icc 1 S).filter
        (fun s ↦ (2 * d * s + 1).Prime ∧ (2 * A * s + 1).Prime ∧ z < s)).card := by
    have hsub : (Finset.Icc 1 S).filter
        (fun s ↦ (2 * d * s + 1).Prime ∧ (2 * A * s + 1).Prime) ⊆
        Finset.Icc 1 z ∪ (Finset.Icc 1 S).filter
          (fun s ↦ (2 * d * s + 1).Prime ∧ (2 * A * s + 1).Prime ∧ z < s) := by
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union] at hs ⊢
      by_cases hle : s ≤ z
      · exact Or.inl ⟨hs.1.1, hle⟩
      · exact Or.inr ⟨hs.1, hs.2.1, hs.2.2, by omega⟩
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    simpa [Nat.card_Icc, show z + 1 - 1 = z by omega] using hc
  have hsplit_r : (((Finset.Icc 1 S).filter
      (fun s ↦ (2 * d * s + 1).Prime ∧ (2 * A * s + 1).Prime)).card : ℝ) ≤
      (z : ℝ) + (((Finset.Icc 1 S).filter
        (fun s ↦ (2 * d * s + 1).Prime ∧ (2 * A * s + 1).Prime ∧ z < s)).card : ℝ) := by
    exact_mod_cast hsplit
  linarith

/-! ### Lower bound on the Selberg sieve sum `G` -/

private lemma card_divisors_mul_le {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    (u * v).divisors.card ≤ u.divisors.card * v.divisors.card := by
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun e ↦ (Nat.gcd e u, e / Nat.gcd e u)) ?_ ?_
  · intro e he
    have heuv : e ∣ u * v := Nat.dvd_of_mem_divisors he
    have hg_pos : 0 < Nat.gcd e u := Nat.gcd_pos_of_pos_right e hu
    have hcop : (e / Nat.gcd e u).Coprime (u / Nat.gcd e u) :=
      Nat.coprime_div_gcd_div_gcd hg_pos
    have hdvd_prod : e / Nat.gcd e u ∣ (u / Nat.gcd e u) * v := by
      have hmul : Nat.gcd e u * (e / Nat.gcd e u) ∣ Nat.gcd e u * ((u / Nat.gcd e u) * v) := by
        rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left e u), ← mul_assoc,
          Nat.mul_div_cancel' (Nat.gcd_dvd_right e u)]
        exact heuv
      exact (Nat.mul_dvd_mul_iff_left hg_pos).mp hmul
    exact Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right e u, hu.ne'⟩,
       Nat.mem_divisors.mpr ⟨hcop.dvd_of_dvd_mul_left hdvd_prod, hv.ne'⟩⟩
  · intro e₁ _ e₂ _ heq
    have h1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left e₁ u)
    have h2 := Nat.mul_div_cancel' (Nat.gcd_dvd_left e₂ u)
    have hm : Nat.gcd e₁ u * (e₁ / Nat.gcd e₁ u) = Nat.gcd e₂ u * (e₂ / Nat.gcd e₂ u) :=
      congrArg (fun p : ℕ × ℕ ↦ p.1 * p.2) heq
    rw [← h1, ← h2, hm]

private lemma card_divisors_squarefree {b : ℕ} (hb : Squarefree b) :
    b.divisors.card = sNu b := by
  have hs := sum_divisors_squarefree hb (fun _ ↦ (1 : ℝ)) rfl (fun _ ↦ (mul_one 1).symm)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, show (1 : ℝ) + 1 = 2 by norm_num,
    Finset.prod_const] at hs
  unfold sNu
  exact_mod_cast hs

private lemma two_mul_add_one_sq_le_of_eleven {p e : ℕ} (hp : 11 ≤ p) (he : 1 ≤ e) :
    (2 * e + 1) ^ 2 ≤ p ^ e := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' he
  induction k with
  | zero =>
    simp only [zero_add, pow_one]
    omega
  | succ m ih =>
    have ih' := ih (by omega)
    have hstep : (2 * (m + 1 + 1) + 1) ^ 2 ≤ 11 * (2 * (m + 1) + 1) ^ 2 := by nlinarith
    calc
      (2 * (m + 1 + 1) + 1) ^ 2 ≤ 11 * (2 * (m + 1) + 1) ^ 2 := hstep
      _ ≤ p * p ^ (m + 1) := Nat.mul_le_mul hp ih'
      _ = p ^ (m + 1 + 1) := (pow_succ' p (m + 1)).symm

private lemma two_mul_add_one_sq_le_three_mul {p e : ℕ} (hp : 3 ≤ p) :
    (2 * e + 1) ^ 2 ≤ 3 * p ^ e := by
  suffices h3 : (2 * e + 1) ^ 2 ≤ 3 * 3 ^ e from
    h3.trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hp e))
  induction e with
  | zero => norm_num
  | succ m ih =>
    rcases m with _ | k
    · norm_num
    · have hstep : (2 * (k + 1 + 1) + 1) ^ 2 ≤ 3 * (2 * (k + 1) + 1) ^ 2 := by
        have : 0 ≤ k * k := Nat.zero_le _
        nlinarith
      calc
        (2 * (k + 1 + 1) + 1) ^ 2 ≤ 3 * (2 * (k + 1) + 1) ^ 2 := hstep
        _ ≤ 3 * (3 * 3 ^ (k + 1)) := Nat.mul_le_mul_left 3 ih
        _ = 3 * 3 ^ (k + 1 + 1) := by ring

private lemma card_divisors_sq_le_odd {a : ℕ} (ha : Odd a) :
    (a ^ 2).divisors.card ^ 2 ≤ 3 ^ ((a.primeFactors.filter (fun p ↦ p < 11)).card) * a := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    have hap : 0 < a := Odd.pos ha
    by_cases ha1 : a = 1
    · subst ha1
      simp
    · set p : ℕ := a.minFac
      have hpp : p.Prime := Nat.minFac_prime ha1
      have hpd : p ∣ a := Nat.minFac_dvd a
      have hpo : Odd p := Odd.of_dvd_nat ha hpd
      have hp3 : 3 ≤ p := by
        have hp2 := hpp.two_le
        have hne2 : p ≠ 2 := fun h ↦ Nat.not_even_iff_odd.mpr (h ▸ hpo) even_two
        omega
      set e : ℕ := a.factorization p
      have he1 : 1 ≤ e :=
        Nat.succ_le_of_lt (Nat.Prime.factorization_pos_of_dvd hpp hap.ne' hpd)
      have hpe_dvd : p ^ e ∣ a := Nat.ordProj_dvd a p
      set a' : ℕ := a / p ^ e
      have hmul : p ^ e * a' = a := Nat.mul_div_cancel' hpe_dvd
      have hcop : (p ^ e).Coprime a' :=
        (Nat.coprime_ordCompl hpp hap.ne').pow_left e
      have ha'o : Odd a' := Odd.of_dvd_nat ha (Nat.div_dvd_of_dvd hpe_dvd)
      have ha'lt : a' < a :=
        Nat.div_lt_self hap (one_lt_pow₀ hpp.one_lt (by omega))
      have ih' := ih a' ha'lt ha'o
      have hsq_eq : a ^ 2 = p ^ (2 * e) * a' ^ 2 := by
        rw [← hmul, mul_pow, ← pow_mul, mul_comm e 2]
      have hdiv_le : (a ^ 2).divisors.card ≤ (2 * e + 1) * (a' ^ 2).divisors.card := by
        rw [hsq_eq]
        have h1 := card_divisors_mul_le (pow_pos hpp.pos (2 * e)) (pow_pos (Odd.pos ha'o) 2)
        rwa [Nat.divisors_prime_pow hpp, Finset.card_map, Finset.card_range] at h1
      have hpf : a.primeFactors = insert p a'.primeFactors := by
        rw [← hmul, hcop.primeFactors_mul, Nat.primeFactors_prime_pow (by omega : _ ≠ 0) hpp]
        simp
      have hp_not : p ∉ a'.primeFactors := fun hm ↦
        hpp.not_dvd_one ((Nat.coprime_ordCompl hpp hap.ne').gcd_eq_one ▸
          Nat.dvd_gcd (dvd_refl p) (Nat.dvd_of_mem_primeFactors hm))
      by_cases hlt11 : p < 11
      · have hfilt : (a.primeFactors.filter (fun q ↦ q < 11)).card =
            (a'.primeFactors.filter (fun q ↦ q < 11)).card + 1 := by
          rw [hpf, Finset.filter_insert]
          simp only [hlt11, ↓reduceIte]
          exact Finset.card_insert_of_notMem fun hm ↦ hp_not (Finset.mem_filter.mp hm).1
        calc
          (a ^ 2).divisors.card ^ 2
              ≤ ((2 * e + 1) * (a' ^ 2).divisors.card) ^ 2 := Nat.pow_le_pow_left hdiv_le 2
          _ = (2 * e + 1) ^ 2 * (a' ^ 2).divisors.card ^ 2 := mul_pow _ _ 2
          _ ≤ (3 * p ^ e) *
                (3 ^ (a'.primeFactors.filter (fun q ↦ q < 11)).card * a') :=
            Nat.mul_le_mul (two_mul_add_one_sq_le_three_mul hp3) ih'
          _ = 3 ^ ((a'.primeFactors.filter (fun q ↦ q < 11)).card + 1) * (p ^ e * a') := by
            rw [pow_succ]
            ring
          _ = 3 ^ (a.primeFactors.filter (fun q ↦ q < 11)).card * a := by rw [hfilt, hmul]
      · have hge11 : 11 ≤ p := by omega
        have hfilt : (a.primeFactors.filter (fun q ↦ q < 11)).card =
            (a'.primeFactors.filter (fun q ↦ q < 11)).card := by
          rw [hpf, Finset.filter_insert]
          simp [hlt11]
        calc
          (a ^ 2).divisors.card ^ 2
              ≤ ((2 * e + 1) * (a' ^ 2).divisors.card) ^ 2 := Nat.pow_le_pow_left hdiv_le 2
          _ = (2 * e + 1) ^ 2 * (a' ^ 2).divisors.card ^ 2 := mul_pow _ _ 2
          _ ≤ p ^ e * (3 ^ (a'.primeFactors.filter (fun q ↦ q < 11)).card * a') :=
            Nat.mul_le_mul (two_mul_add_one_sq_le_of_eleven hge11 he1) ih'
          _ = 3 ^ (a'.primeFactors.filter (fun q ↦ q < 11)).card * (p ^ e * a') := by ring
          _ = 3 ^ (a.primeFactors.filter (fun q ↦ q < 11)).card * a := by rw [hfilt, hmul]

private lemma card_divisors_sq_le_six_sqrt {a : ℕ} (ha : Odd a) :
    ((a ^ 2).divisors.card : ℝ) ≤ 6 * Real.sqrt (a : ℝ) := by
  have hsub : a.primeFactors.filter (fun p ↦ p < 11) ⊆ {3, 5, 7} := by
    intro p hp
    simp only [Finset.mem_filter, Nat.mem_primeFactors] at hp
    have hpo : Odd p := Odd.of_dvd_nat ha hp.1.2.1
    rcases hpo with ⟨k, rfl⟩
    have hlt : k < 5 := by omega
    have hpr : (2 * k + 1).Prime := hp.1.1
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hk0 : k = 0
    · subst hk0; exact absurd hpr Nat.not_prime_one
    · by_cases hk4 : k = 4
      · subst hk4
        exfalso
        have hd3 : 3 ∣ 2 * 4 + 1 := ⟨3, rfl⟩
        rcases hpr.eq_one_or_self_of_dvd 3 hd3 with h | h <;> omega
      · omega
  have hcard : (a.primeFactors.filter (fun p ↦ p < 11)).card ≤ 3 :=
    (Finset.card_le_card hsub).trans (by norm_num)
  have hpow : 3 ^ (a.primeFactors.filter (fun p ↦ p < 11)).card ≤ 36 :=
    (Nat.pow_le_pow_right (by norm_num) hcard).trans (by norm_num)
  have hnat : (a ^ 2).divisors.card ^ 2 ≤ 36 * a :=
    (card_divisors_sq_le_odd ha).trans (Nat.mul_le_mul_right a hpow)
  have hreal : ((a ^ 2).divisors.card : ℝ) ^ 2 ≤ (6 * Real.sqrt (a : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg a)]
    norm_num
    exact_mod_cast hnat
  nlinarith [Real.sqrt_nonneg (a : ℝ), Nat.cast_nonneg (α := ℝ) (a ^ 2).divisors.card]

private lemma sum_sNu_div_odd_squarefree_ge (z : ℕ) :
    Real.log (z : ℝ) ^ 2 / 288 ≤
      ∑ b ∈ (Finset.Icc 1 z).filter (fun q ↦ Squarefree q ∧ Odd q), (sNu b : ℝ) / (b : ℝ) := by
  rcases z with _ | z'
  · simp
  set z : ℕ := z' + 1
  set Sz : Finset ℕ := (Finset.Icc 1 z).filter (fun q ↦ Squarefree q ∧ Odd q)
  set Az : Finset ℕ := (Finset.Icc 1 z).filter Odd
  have hupper : ∑ k ∈ Az, (k.divisors.card : ℝ) / (k : ℝ) ≤
      18 * ∑ b ∈ Sz, (sNu b : ℝ) / (b : ℝ) := by
    have hprod_le : ∑ k ∈ Az, (k.divisors.card : ℝ) / (k : ℝ) ≤
        ∑ p ∈ Az ×ˢ Sz, (((p.1 ^ 2).divisors.card : ℝ) / (p.1 : ℝ) ^ 2) *
          ((sNu p.2 : ℝ) / (p.2 : ℝ)) := by
      have hchoose : ∀ k : ℕ, ∃ ab : ℕ × ℕ, ab.1 ^ 2 * ab.2 = k ∧ Squarefree ab.2 := fun k ↦ by
        obtain ⟨b, a, h, hsq⟩ := Nat.sq_mul_squarefree k
        exact ⟨(a, b), h, hsq⟩
      choose f hf using hchoose
      have hinj : Set.InjOn f (Az : Set ℕ) := by
        intro k₁ _ k₂ _ heq
        rw [← (hf k₁).1, ← (hf k₂).1, heq]
      have hmaps : ∀ k ∈ Az, f k ∈ Az ×ˢ Sz := by
        intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hkI, hko⟩
        rcases Finset.mem_Icc.mp hkI with ⟨hk1, hkz⟩
        obtain ⟨hmul, hsq⟩ := hf k
        set a : ℕ := (f k).1
        set b : ℕ := (f k).2
        have hmul' : a ^ 2 * b = k := hmul
        have hao : Odd a := Odd.of_dvd_nat hko ⟨a * b, by rw [← hmul']; ring⟩
        have hbo : Odd b := Odd.of_dvd_nat hko ⟨a ^ 2, by rw [← hmul', mul_comm]⟩
        have hap : 1 ≤ a := Odd.pos hao
        have hbp : 1 ≤ b := Odd.pos hbo
        have haz : a ≤ z := by
          have h1 : a ≤ a ^ 2 * b := by nlinarith
          exact h1.trans (hmul'.le.trans hkz)
        have hbz : b ≤ z := by
          have ha2 : 1 ≤ a ^ 2 := by nlinarith
          have h1 : b ≤ a ^ 2 * b := Nat.le_mul_of_pos_left b ha2
          exact h1.trans (hmul'.le.trans hkz)
        exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hap, haz⟩, hao⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hbp, hbz⟩, hsq, hbo⟩⟩
      set hF : ℕ × ℕ → ℝ := fun p ↦
        (((p.1 ^ 2).divisors.card : ℝ) / (p.1 : ℝ) ^ 2) * ((sNu p.2 : ℝ) / (p.2 : ℝ))
      calc
        ∑ k ∈ Az, (k.divisors.card : ℝ) / (k : ℝ)
            ≤ ∑ k ∈ Az, hF (f k) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          obtain ⟨hmul, hsq⟩ := hf k
          have hmem := Finset.mem_product.mp (hmaps k hk)
          have hap : 0 < (f k).1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem.1).1).1
          have hbp : 0 < (f k).2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem.2).1).1
          have hcd : k.divisors.card ≤ ((f k).1 ^ 2).divisors.card * sNu (f k).2 := by
            have h1 := card_divisors_mul_le (pow_pos hap 2) hbp
            rwa [hmul, card_divisors_squarefree hsq] at h1
          dsimp only [hF]
          rw [div_mul_div_comm]
          have hkeq : ((f k).1 : ℝ) ^ 2 * ((f k).2 : ℝ) = (k : ℝ) := by exact_mod_cast hmul
          rw [hkeq]
          exact div_le_div_of_nonneg_right (by exact_mod_cast hcd) (Nat.cast_nonneg k)
        _ = ∑ p ∈ Az.image f, hF p := (Finset.sum_image (f := hF) hinj).symm
        _ ≤ ∑ p ∈ Az ×ˢ Sz, hF p := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ ↦ by dsimp only [hF]; positivity
          intro p hp
          rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
          exact hmaps k hk
    have hfact : ∑ p ∈ Az ×ˢ Sz, (((p.1 ^ 2).divisors.card : ℝ) / (p.1 : ℝ) ^ 2) *
        ((sNu p.2 : ℝ) / (p.2 : ℝ)) =
        (∑ a ∈ Az, ((a ^ 2).divisors.card : ℝ) / (a : ℝ) ^ 2) *
          (∑ b ∈ Sz, (sNu b : ℝ) / (b : ℝ)) := by
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ by rw [Finset.mul_sum]
    have hasum : ∑ a ∈ Az, ((a ^ 2).divisors.card : ℝ) / (a : ℝ) ^ 2 ≤ 18 := by
      calc
        ∑ a ∈ Az, ((a ^ 2).divisors.card : ℝ) / (a : ℝ) ^ 2
            ≤ ∑ a ∈ Az, 6 / ((a : ℝ) * Real.sqrt (a : ℝ)) := by
          refine Finset.sum_le_sum fun a ha ↦ ?_
          rcases Finset.mem_filter.mp ha with ⟨haI, hao⟩
          have hap : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp haI).1
          have hsa : 0 < Real.sqrt (a : ℝ) := Real.sqrt_pos.mpr hap
          calc
            ((a ^ 2).divisors.card : ℝ) / (a : ℝ) ^ 2
                ≤ 6 * Real.sqrt (a : ℝ) / (a : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right (card_divisors_sq_le_six_sqrt hao) (sq_nonneg _)
            _ = 6 / ((a : ℝ) * Real.sqrt (a : ℝ)) := by
              rw [div_eq_div_iff (pow_ne_zero 2 hap.ne') (mul_pos hap hsa).ne']
              have hms := Real.mul_self_sqrt hap.le
              calc
                6 * Real.sqrt (a : ℝ) * ((a : ℝ) * Real.sqrt (a : ℝ))
                    = 6 * (a : ℝ) * (Real.sqrt (a : ℝ) * Real.sqrt (a : ℝ)) := by ring
                _ = 6 * (a : ℝ) ^ 2 := by rw [hms]; ring
        _ ≤ ∑ a ∈ Finset.Icc 1 z, 6 / ((a : ℝ) * Real.sqrt (a : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
        _ = 6 * ∑ a ∈ Finset.Icc 1 z, (1 : ℝ) / ((a : ℝ) * Real.sqrt (a : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ by ring
        _ ≤ 18 := by linarith [sum_inv_mul_sqrt_le z]
    have hb_nn : 0 ≤ ∑ b ∈ Sz, (sNu b : ℝ) / (b : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    calc
      ∑ k ∈ Az, (k.divisors.card : ℝ) / (k : ℝ)
          ≤ (∑ a ∈ Az, ((a ^ 2).divisors.card : ℝ) / (a : ℝ) ^ 2) *
              (∑ b ∈ Sz, (sNu b : ℝ) / (b : ℝ)) := hfact ▸ hprod_le
      _ ≤ 18 * ∑ b ∈ Sz, (sNu b : ℝ) / (b : ℝ) := mul_le_mul_of_nonneg_right hasum hb_nn
  set w : ℕ := Nat.sqrt z
  set Ow : Finset ℕ := (Finset.Icc 1 w).filter Odd
  have hlower_sq : (∑ u ∈ Ow, (1 : ℝ) / (u : ℝ)) ^ 2 ≤
      ∑ k ∈ Az, (k.divisors.card : ℝ) / (k : ℝ) := by
    have hlhs : (∑ u ∈ Ow, (1 : ℝ) / (u : ℝ)) ^ 2 =
        ∑ uv ∈ Ow ×ˢ Ow, (1 : ℝ) / ((uv.1 * uv.2 : ℕ) : ℝ) := by
      rw [sq, Finset.sum_mul, Finset.sum_product]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ by
        rw [div_mul_div_comm, one_mul, Nat.cast_mul]
    have hrhs : ∑ k ∈ Az, (k.divisors.card : ℝ) / (k : ℝ) =
        ∑ kd ∈ Az.sigma (fun k ↦ k.divisors), (1 : ℝ) / (kd.1 : ℝ) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun k _ ↦ by simp [div_eq_mul_inv]
    rw [hlhs, hrhs]
    set g : ℕ × ℕ → Σ _k : ℕ, ℕ := fun uv ↦ ⟨uv.1 * uv.2, uv.1⟩
    set hS : (Σ _k : ℕ, ℕ) → ℝ := fun kd ↦ (1 : ℝ) / (kd.1 : ℝ)
    have hinj : Set.InjOn g ((Ow ×ˢ Ow : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ _ heq
      have h1 : u₁ * v₁ = u₂ * v₂ := congrArg Sigma.fst heq
      have h2 : u₁ = u₂ := heq_iff_eq.mp (Sigma.mk.inj heq).2
      subst h2
      have h₁' : (u₁, v₁) ∈ Ow ×ˢ Ow := h₁
      have hu₁mem : u₁ ∈ Ow := (Finset.mem_product.mp h₁').1
      have hup : 0 < u₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu₁mem).1).1
      exact Prod.ext rfl (mul_left_cancel₀ hup.ne' h1)
    have hsub : (Ow ×ˢ Ow).image g ⊆ Az.sigma (fun k ↦ k.divisors) := by
      intro kd hkd
      rcases Finset.mem_image.mp hkd with ⟨⟨u, v⟩, huv, rfl⟩
      rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
      rcases Finset.mem_filter.mp hu with ⟨huI, huo⟩
      rcases Finset.mem_filter.mp hv with ⟨hvI, hvo⟩
      have h1 : 1 ≤ u * v := Nat.mul_pos (Finset.mem_Icc.mp huI).1 (Finset.mem_Icc.mp hvI).1
      have h2 : u * v ≤ z :=
        (Nat.mul_le_mul (Finset.mem_Icc.mp huI).2 (Finset.mem_Icc.mp hvI).2).trans (Nat.sqrt_le z)
      exact Finset.mem_sigma.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, huo.mul hvo⟩,
         Nat.mem_divisors.mpr ⟨dvd_mul_right u v, Nat.pos_iff_ne_zero.mp h1⟩⟩
    have himg_eq : ∑ kd ∈ (Ow ×ˢ Ow).image g, hS kd = ∑ uv ∈ Ow ×ˢ Ow, hS (g uv) :=
      Finset.sum_image hinj
    calc
      ∑ uv ∈ Ow ×ˢ Ow, (1 : ℝ) / ((uv.1 * uv.2 : ℕ) : ℝ)
          = ∑ kd ∈ (Ow ×ˢ Ow).image g, hS kd := by
        exact himg_eq.symm
      _ ≤ ∑ kd ∈ Az.sigma (fun k ↦ k.divisors), hS kd :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun kd _ _ ↦ by dsimp only [hS]; positivity
  have hodd_harm : Real.log (z : ℝ) / 4 ≤ ∑ u ∈ Ow, (1 : ℝ) / (u : ℝ) := by
    have h2 : ∑ t ∈ Finset.Icc 1 w, (1 : ℝ) / (t : ℝ) ≤ 2 * ∑ u ∈ Ow, (1 : ℝ) / (u : ℝ) := by
      have hpart : ∑ t ∈ Finset.Icc 1 w, (1 : ℝ) / (t : ℝ) =
          (∑ u ∈ Ow, (1 : ℝ) / (u : ℝ)) +
          ∑ t ∈ (Finset.Icc 1 w).filter (fun t ↦ ¬ Odd t), (1 : ℝ) / (t : ℝ) :=
        (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 w) Odd _).symm
      set Ew : Finset ℕ := (Finset.Icc 1 w).filter (fun t ↦ ¬ Odd t)
      have heven_le : ∑ t ∈ Ew, (1 : ℝ) / (t : ℝ) ≤ ∑ u ∈ Ow, (1 : ℝ) / (u : ℝ) := by
        have hinj : Set.InjOn (fun t : ℕ ↦ t - 1) (Ew : Set ℕ) := by
          intro t₁ ht₁ t₂ ht₂ heq
          dsimp only at heq
          have h1 : 1 ≤ t₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht₁).1).1
          have h2 : 1 ≤ t₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht₂).1).1
          omega
        have hmaps : Ew.image (fun t ↦ t - 1) ⊆ Ow := by
          intro u hu
          rcases Finset.mem_image.mp hu with ⟨t, ht, rfl⟩
          rcases Finset.mem_filter.mp ht with ⟨htI, hno⟩
          rcases Nat.not_odd_iff_even.mp hno with ⟨m, rfl⟩
          have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp htI).1; omega
          have hmw : m + m - 1 ≤ w := by have := (Finset.mem_Icc.mp htI).2; omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hmw⟩,
            ⟨m - 1, by omega⟩⟩
        set fn : ℕ → ℝ := fun u ↦ (1 : ℝ) / (u : ℝ)
        calc
          ∑ t ∈ Ew, (1 : ℝ) / (t : ℝ) ≤ ∑ t ∈ Ew, fn (t - 1) := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            rcases Finset.mem_filter.mp ht with ⟨htI, hno⟩
            have ht2 : 2 ≤ t := by
              have h1 := (Finset.mem_Icc.mp htI).1
              have hne1 : t ≠ 1 := fun h ↦ hno (h ▸ odd_one)
              omega
            exact one_div_le_one_div_of_le (by exact_mod_cast (show 0 < t - 1 by omega))
              (by exact_mod_cast Nat.sub_le t 1)
          _ = ∑ u ∈ Ew.image (fun t ↦ t - 1), fn u :=
            (Finset.sum_image (f := fn) hinj).symm
          _ ≤ ∑ u ∈ Ow, fn u :=
            Finset.sum_le_sum_of_subset_of_nonneg hmaps fun u _ _ ↦ by dsimp only [fn]; positivity
      linarith
    have hlog_w : Real.log (z : ℝ) ≤ 2 * Real.log ((w : ℝ) + 1) := by
      have hlt : z < (w + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt z
      have hle : (z : ℝ) ≤ ((w : ℝ) + 1) ^ 2 := by exact_mod_cast hlt.le
      have hlog := Real.log_le_log (by exact_mod_cast (show 0 < z by omega)) hle
      rwa [Real.log_pow, Nat.cast_ofNat] at hlog
    linarith [log_succ_le_harmonic w]
  have hlog_nn : 0 ≤ Real.log (z : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ z by omega))
  have hsq : Real.log (z : ℝ) ^ 2 / 16 ≤ (∑ u ∈ Ow, (1 : ℝ) / (u : ℝ)) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hodd_harm 2
    linarith
  linarith

private lemma selberg_G_lower_bound {Δ z : ℕ} (hΔ : 1 ≤ Δ) (hz : 1 ≤ z) :
    Real.log (z : ℝ) ^ 2 / 288 ≤
      (∑ q ∈ (Finset.Icc 1 z).filter (GoodMod Δ), sG q) *
        ∏ r ∈ Δ.primeFactors.filter Odd, (1 + 2 / (r : ℝ)) := by
  set Qz : Finset ℕ := (Finset.Icc 1 z).filter (GoodMod Δ)
  set Sz : Finset ℕ := (Finset.Icc 1 z).filter (fun q ↦ Squarefree q ∧ Odd q)
  set TΔ : Finset ℕ := Δ.primeFactors.filter Odd
  have hprod_eq : ∏ r ∈ TΔ, (1 + 2 / (r : ℝ)) =
      ∑ T ∈ TΔ.powerset, ∏ r ∈ T, (2 / (r : ℝ)) := Finset.prod_one_add TΔ
  have hsum_le : ∑ m ∈ Sz, (sNu m : ℝ) / (m : ℝ) ≤
      (∑ q ∈ Qz, (sNu q : ℝ) / (q : ℝ)) * ∑ T ∈ TΔ.powerset, ∏ r ∈ T, (2 / (r : ℝ)) := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, ← Finset.sum_product']
    set f : ℕ → ℕ × Finset ℕ := fun m ↦
      (∏ r ∈ m.primeFactors \ TΔ, r, m.primeFactors ∩ TΔ)
    have hdecomp : ∀ m ∈ Sz,
        (f m).1 * (∏ r ∈ (f m).2, r) = m ∧ ((f m).1).Coprime (∏ r ∈ (f m).2, r) ∧
        f m ∈ Qz ×ˢ TΔ.powerset := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmI, hmsq, hmo⟩
      have hdisj : Disjoint (m.primeFactors \ TΔ) (m.primeFactors ∩ TΔ) :=
        Finset.disjoint_left.mpr fun r hr₁ hr₂ ↦
          (Finset.mem_sdiff.mp hr₁).2 (Finset.mem_inter.mp hr₂).2
      have hunion : (m.primeFactors \ TΔ) ∪ (m.primeFactors ∩ TΔ) = m.primeFactors :=
        Finset.sdiff_union_inter _ _
      have hmul : (f m).1 * (∏ r ∈ (f m).2, r) = m := by
        simp only [f]
        rw [← Finset.prod_union hdisj, hunion, Nat.prod_primeFactors_of_squarefree hmsq]
      have hcop : (f m).1.Coprime (∏ r ∈ (f m).2, r) :=
        Nat.coprime_of_squarefree_mul (hmul.symm ▸ hmsq)
      have hqd : (f m).1 ∣ m := ⟨∏ r ∈ (f m).2, r, hmul.symm⟩
      have hqsq : Squarefree (f m).1 := hmsq.squarefree_of_dvd hqd
      have hqo : Odd (f m).1 := Odd.of_dvd_nat hmo hqd
      have hqcop : (f m).1.Coprime Δ := by
        dsimp only [f]
        refine Nat.Coprime.prod_left fun r hr ↦ ?_
        rcases Finset.mem_sdiff.mp hr with ⟨hrm, hrnT⟩
        have hrp : r.Prime := Nat.prime_of_mem_primeFactors hrm
        have hro : Odd r := Odd.of_dvd_nat hmo (Nat.dvd_of_mem_primeFactors hrm)
        refine (hrp.coprime_iff_not_dvd.mpr fun hdΔ ↦ hrnT ?_)
        exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hrp, hdΔ, by omega⟩, hro⟩
      have hq1 : 1 ≤ (f m).1 := Odd.pos hqo
      have hqz : (f m).1 ≤ z :=
        (Nat.le_of_dvd (Finset.mem_Icc.mp hmI).1 hqd).trans (Finset.mem_Icc.mp hmI).2
      exact ⟨hmul, hcop, Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq1, hqz⟩, hqsq, hqo, hqcop⟩,
         Finset.mem_powerset.mpr Finset.inter_subset_right⟩⟩
    have hinj : Set.InjOn f (Sz : Set ℕ) := by
      intro m₁ hm₁ m₂ hm₂ heq
      have h1 := (hdecomp m₁ hm₁).1
      have h2 := (hdecomp m₂ hm₂).1
      rw [← h1, ← h2, heq]
    set hP : ℕ × Finset ℕ → ℝ := fun p ↦
      ((sNu p.1 : ℝ) / (p.1 : ℝ)) * ∏ r ∈ p.2, (2 / (r : ℝ))
    have hval : ∀ m ∈ Sz, (sNu m : ℝ) / (m : ℝ) = hP (f m) := by
      intro m hm
      obtain ⟨hmul, hcop, _⟩ := hdecomp m hm
      have hpr : ∀ r ∈ (f m).2, r.Prime := fun r hr ↦
        Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hr).1
      have hnu_t : (sNu (∏ r ∈ (f m).2, r) : ℝ) = (2 : ℝ) ^ (f m).2.card := by
        simp [sNu, Nat.primeFactors_prod hpr]
      dsimp only [hP]
      set q1 : ℕ := (f m).1
      set T2 : Finset ℕ := (f m).2
      have hmul' : q1 * (∏ r ∈ T2, r) = m := hmul
      rw [← hmul', sNu_mul hcop, Nat.cast_mul, Nat.cast_mul, ← div_mul_div_comm, hnu_t]
      congr 1
      rw [Finset.prod_div_distrib, Finset.prod_const, Nat.cast_prod]
    have hsub : Sz.image f ⊆ Qz ×ˢ TΔ.powerset := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨m, hm, rfl⟩
      exact (hdecomp m hm).2.2
    calc
      ∑ m ∈ Sz, (sNu m : ℝ) / (m : ℝ)
          = ∑ m ∈ Sz, hP (f m) := Finset.sum_congr rfl hval
      _ = ∑ p ∈ Sz.image f, hP p := (Finset.sum_image (f := hP) hinj).symm
      _ ≤ ∑ p ∈ Qz ×ˢ TΔ.powerset, hP p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ by
          dsimp only [hP]
          exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity)
  have hG_ge : ∑ q ∈ Qz, (sNu q : ℝ) / (q : ℝ) ≤ ∑ q ∈ Qz, sG q :=
    Finset.sum_le_sum fun q hq ↦ sNu_div_le_sG (Finset.mem_filter.mp hq).2
  have hprod_nn : 0 ≤ ∏ r ∈ TΔ, (1 + 2 / (r : ℝ)) :=
    Finset.prod_nonneg fun _ _ ↦ by positivity
  have _ := hz
  calc
    Real.log (z : ℝ) ^ 2 / 288 ≤ ∑ m ∈ Sz, (sNu m : ℝ) / (m : ℝ) :=
      sum_sNu_div_odd_squarefree_ge z
    _ ≤ (∑ q ∈ Qz, (sNu q : ℝ) / (q : ℝ)) * ∏ r ∈ TΔ, (1 + 2 / (r : ℝ)) := by
      rwa [hprod_eq]
    _ ≤ (∑ q ∈ Qz, sG q) * ∏ r ∈ TΔ, (1 + 2 / (r : ℝ)) :=
      mul_le_mul_of_nonneg_right hG_ge hprod_nn

private lemma prod_odd_primeFactors_le {Δ n : ℕ} (hΔ : 1 ≤ Δ) (hn : 3 ≤ n)
    (hΔ_le : Δ ≤ 2 ^ (4 * n)) :
    ∏ r ∈ Δ.primeFactors.filter Odd, (1 + 2 / (r : ℝ)) ≤
      Real.exp 26 * (Real.log (n : ℝ) + 2) ^ 8 := by
  set T : Finset ℕ := Δ.primeFactors.filter Odd
  set Tlo : Finset ℕ := T.filter (fun r ↦ r ≤ n)
  set Thi : Finset ℕ := T.filter (fun r ↦ ¬ r ≤ n)
  have hsplit : ∏ r ∈ T, (1 + 2 / (r : ℝ)) =
      (∏ r ∈ Tlo, (1 + 2 / (r : ℝ))) * ∏ r ∈ Thi, (1 + 2 / (r : ℝ)) :=
    (Finset.prod_filter_mul_prod_filter_not T (fun r ↦ r ≤ n) _).symm
  have hlo : ∏ r ∈ Tlo, (1 + 2 / (r : ℝ)) ≤ Real.exp 18 * (Real.log (n : ℝ) + 2) ^ 8 := by
    refine prod_one_add_two_div_le (by omega) fun r hr ↦ ?_
    simp only [Tlo, T, Finset.mem_filter, Finset.mem_range] at hr ⊢
    exact ⟨by omega, Nat.prime_of_mem_primeFactors hr.1.1⟩
  have hhi : ∏ r ∈ Thi, (1 + 2 / (r : ℝ)) ≤ Real.exp 8 := by
    have hpow_le : n ^ Thi.card ≤ 2 ^ (4 * n) := by
      have h1 : n ^ Thi.card ≤ ∏ r ∈ Thi, r := by
        rw [← Finset.prod_const]
        gcongr with r hr
        have hgt : ¬ r ≤ n := (Finset.mem_filter.mp hr).2
        omega
      have hsub : Thi ⊆ Δ.primeFactors :=
        (Finset.filter_subset _ T).trans (Finset.filter_subset _ _)
      have h2 : ∏ r ∈ Thi, r ≤ ∏ r ∈ Δ.primeFactors, r :=
        Nat.le_of_dvd (Finset.prod_pos fun r hr ↦ (Nat.prime_of_mem_primeFactors hr).pos)
          (Finset.prod_dvd_prod_of_subset Thi Δ.primeFactors id hsub)
      have h3 : ∏ r ∈ Δ.primeFactors, r ≤ Δ :=
        Nat.le_of_dvd hΔ (Nat.prod_primeFactors_dvd Δ)
      exact (h1.trans (h2.trans h3)).trans hΔ_le
    have hcard_le : (Thi.card : ℝ) ≤ 4 * (n : ℝ) := by
      have hlog := Real.log_le_log (by positivity : (0 : ℝ) < ((n ^ Thi.card : ℕ) : ℝ))
        (by exact_mod_cast hpow_le : ((n ^ Thi.card : ℕ) : ℝ) ≤ ((2 ^ (4 * n) : ℕ) : ℝ))
      simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul] at hlog
      have hln : 1 ≤ Real.log (n : ℝ) := one_le_log_of_three_le hn
      have hl2 : Real.log 2 ≤ 1 := log_two_le_one
      nlinarith [Nat.cast_nonneg (α := ℝ) Thi.card, Nat.cast_nonneg (α := ℝ) n]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    calc
      ∏ r ∈ Thi, (1 + 2 / (r : ℝ))
          ≤ ∏ _r ∈ Thi, Real.exp (2 / (n : ℝ)) := by
        gcongr with r hr
        have hgt : n < r := not_le.mp (Finset.mem_filter.mp hr).2
        have hle : 2 / (r : ℝ) ≤ 2 / (n : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) hn_pos (by exact_mod_cast hgt.le)
        have hex : 1 + 2 / (r : ℝ) ≤ Real.exp (2 / (r : ℝ)) := by
          linarith [Real.add_one_le_exp (2 / (r : ℝ))]
        exact hex.trans (Real.exp_le_exp.mpr hle)
      _ = Real.exp ((Thi.card : ℝ) * (2 / (n : ℝ))) := by
        rw [Finset.prod_const, Real.exp_nat_mul]
      _ ≤ Real.exp 8 := by
        refine Real.exp_le_exp.mpr ?_
        rw [mul_div_assoc', div_le_iff₀ hn_pos]
        linarith
  rw [hsplit]
  calc
    (∏ r ∈ Tlo, (1 + 2 / (r : ℝ))) * ∏ r ∈ Thi, (1 + 2 / (r : ℝ))
        ≤ (Real.exp 18 * (Real.log (n : ℝ) + 2) ^ 8) * Real.exp 8 :=
      mul_le_mul hlo hhi (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
    _ = Real.exp 26 * (Real.log (n : ℝ) + 2) ^ 8 := by
      rw [mul_right_comm, ← Real.exp_add]
      norm_num

private lemma sq_le_two_pow {m : ℕ} (hm : 4 ≤ m) : m ^ 2 ≤ 2 ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction k with
  | zero => norm_num
  | succ j ih =>
    have ih' := ih (by omega)
    have hstep : (j + 4 + 1) ^ 2 ≤ 2 * (j + 4) ^ 2 := by nlinarith
    calc
      (j + 4 + 1) ^ 2 ≤ 2 * (j + 4) ^ 2 := hstep
      _ ≤ 2 * 2 ^ (j + 4) := Nat.mul_le_mul_left 2 ih'
      _ = 2 ^ (j + 4 + 1) := (pow_succ' 2 (j + 4)).symm

private lemma selberg_two_primes_bound {d A S m n : ℕ}
    (hd : 1 ≤ d) (hA : 1 ≤ A) (hne : d ≠ A)
    (hm : 4 ≤ m) (hn : 3 ≤ n) (hS : 2 ^ (7 * m) ≤ S)
    (hΔ_le : d * A * (max d A - min d A) ≤ 2 ^ (4 * n)) :
    (((Finset.Icc 1 S).filter
        (fun s ↦ (2 * d * s + 1).Prime ∧ (2 * A * s + 1).Prime)).card : ℝ) ≤
      (1154 * Real.exp 26) * (S : ℝ) * (Real.log (n : ℝ) + 2) ^ 8 / (m : ℝ) ^ 2 := by
  set Δ : ℕ := d * A * (max d A - min d A)
  have hdiff_pos : 1 ≤ max d A - min d A := by
    rcases lt_or_gt_of_ne hne with h | h
    · rw [max_eq_right h.le, min_eq_left h.le]; omega
    · rw [max_eq_left h.le, min_eq_right h.le]; omega
  have hΔ1 : 1 ≤ Δ := Nat.mul_pos (Nat.mul_pos hd hA) hdiff_pos
  set z : ℕ := 2 ^ m
  have hz1 : 1 ≤ z := Nat.one_le_pow m 2 zero_lt_two
  have hraw := selberg_raw_bound hd hA hne S z hz1
  set G : ℝ := ∑ q ∈ (Finset.Icc 1 z).filter (GoodMod Δ), sG q
  have hG_pos : 0 < G := by
    have h1 : 1 ∈ (Finset.Icc 1 z).filter (GoodMod Δ) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hz1⟩, goodMod_one Δ⟩
    exact lt_of_lt_of_le (sG_pos (goodMod_one Δ))
      (Finset.single_le_sum (f := sG) (fun q hq ↦ (sG_pos (Finset.mem_filter.mp hq).2).le) h1)
  have hlogz : (m : ℝ) ^ 2 / 4 ≤ Real.log (z : ℝ) ^ 2 := by
    have h1 : (m : ℝ) / 2 ≤ Real.log (z : ℝ) := by
      simp only [z, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      have hl2 := half_le_log_two
      nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    linarith
  have hG_prod := selberg_G_lower_bound hΔ1 hz1
  have hprod := prod_odd_primeFactors_le hΔ1 hn hΔ_le
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hmain_term : (S : ℝ) / G ≤
      1152 * Real.exp 26 * (S : ℝ) * (Real.log (n : ℝ) + 2) ^ 8 / (m : ℝ) ^ 2 := by
    have h1 : (m : ℝ) ^ 2 / 1152 ≤ G * (Real.exp 26 * (Real.log (n : ℝ) + 2) ^ 8) := by
      have ha : (m : ℝ) ^ 2 / 1152 ≤ Real.log (z : ℝ) ^ 2 / 288 := by linarith
      have hb : G * ∏ r ∈ Δ.primeFactors.filter Odd, (1 + 2 / (r : ℝ)) ≤
          G * (Real.exp 26 * (Real.log (n : ℝ) + 2) ^ 8) :=
        mul_le_mul_of_nonneg_left hprod hG_pos.le
      exact ha.trans (hG_prod.trans hb)
    rw [div_le_div_iff₀ hG_pos (sq_pos_of_pos hm_pos)]
    have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) S)
    linarith
  have hz6 : (z : ℝ) ^ 6 ≤ (S : ℝ) / (m : ℝ) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hm_pos)]
    have hnat : z ^ 6 * m ^ 2 ≤ S := by
      calc
        z ^ 6 * m ^ 2 ≤ (2 ^ m) ^ 6 * 2 ^ m := Nat.mul_le_mul_left _ (sq_le_two_pow hm)
        _ = 2 ^ (7 * m) := by rw [← pow_mul, ← pow_add]; congr 1; ring
        _ ≤ S := hS
    exact_mod_cast hnat
  have hz_le_z6 : (z : ℝ) ≤ (z : ℝ) ^ 6 :=
    le_self_pow₀ (by exact_mod_cast hz1) (by norm_num)
  have herr_le : 2 * ((S : ℝ) / (m : ℝ) ^ 2) ≤
      2 * Real.exp 26 * (S : ℝ) * (Real.log (n : ℝ) + 2) ^ 8 / (m : ℝ) ^ 2 := by
    have hge1 : (1 : ℝ) ≤ Real.exp 26 * (Real.log (n : ℝ) + 2) ^ 8 := by
      have he1 : (1 : ℝ) ≤ Real.exp 26 := Real.one_le_exp (by norm_num)
      have hp1 : (1 : ℝ) ≤ (Real.log (n : ℝ) + 2) ^ 8 :=
        one_le_pow₀ (by linarith)
      nlinarith
    have hnum : 2 * (S : ℝ) ≤ 2 * Real.exp 26 * (S : ℝ) * (Real.log (n : ℝ) + 2) ^ 8 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) S]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hnum (sq_nonneg _)
  have hsum_eq :
      1152 * Real.exp 26 * (S : ℝ) * (Real.log (n : ℝ) + 2) ^ 8 / (m : ℝ) ^ 2 +
      2 * Real.exp 26 * (S : ℝ) * (Real.log (n : ℝ) + 2) ^ 8 / (m : ℝ) ^ 2 =
      (1154 * Real.exp 26) * (S : ℝ) * (Real.log (n : ℝ) + 2) ^ 8 / (m : ℝ) ^ 2 := by ring
  linarith

/-! ### Module C: Auxiliary sums for high prime powers and smooth totient factors -/

private lemma high_prime_power_sum_le {n K E : ℕ} (hn : 2 ≤ n) :
    ∑ q ∈ Finset.Icc 3 K,
      ∑ e ∈ (Finset.Icc 2 E).filter (fun e ↦ n ^ 6 < q ^ (e - 1)),
        (1 : ℝ) / (q : ℝ) ^ e ≤ 4 / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hgeom_tail : ∀ {q A : ℕ}, 3 ≤ q → 1 ≤ A →
      ∀ S : Finset ℕ, (∀ e ∈ S, A ≤ q ^ e) →
        ∑ e ∈ S, (1 : ℝ) / (q : ℝ) ^ e ≤ 2 / (A : ℝ) := by
    intro q A hq hA S hS
    by_cases hne : S.Nonempty
    · set e₀ : ℕ := S.min' hne
      have hA_le : (A : ℝ) ≤ (q : ℝ) ^ e₀ := by exact_mod_cast hS e₀ (Finset.min'_mem S hne)
      set M : ℕ := S.max' hne + 1
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
      have hqr : (1 : ℝ) / (q : ℝ) < 1 :=
        (div_lt_one hq_pos).mpr (by exact_mod_cast (show 1 < q by omega))
      have hbij : ∑ e ∈ S, (1 : ℝ) / (q : ℝ) ^ e ≤
          ((1 : ℝ) / (q : ℝ) ^ e₀) * ∑ i ∈ Finset.range M, ((1 : ℝ) / (q : ℝ)) ^ i := by
        rw [Finset.mul_sum]
        set sh : ℕ → ℕ := fun e ↦ e - e₀
        have hinj : Set.InjOn sh (S : Set ℕ) := by
          intro e₁ he₁ e₂ he₂ heq
          have h1 := Finset.min'_le S e₁ he₁
          have h2 := Finset.min'_le S e₂ he₂
          dsimp only [sh] at heq
          omega
        have hsub : S.image sh ⊆ Finset.range M := by
          intro i hi
          rcases Finset.mem_image.mp hi with ⟨e, he, rfl⟩
          have hle := Finset.le_max' S e he
          exact Finset.mem_range.mpr (by dsimp only [sh, M]; omega)
        calc
          ∑ e ∈ S, (1 : ℝ) / (q : ℝ) ^ e
              = ∑ e ∈ S, ((1 : ℝ) / (q : ℝ) ^ e₀) * ((1 : ℝ) / (q : ℝ)) ^ (sh e) := by
            refine Finset.sum_congr rfl fun e he ↦ ?_
            have hle := Finset.min'_le S e he
            rw [one_div_pow, div_mul_div_comm, one_mul, ← pow_add]
            congr 2
            dsimp only [sh]
            omega
          _ = ∑ i ∈ S.image sh, ((1 : ℝ) / (q : ℝ) ^ e₀) * ((1 : ℝ) / (q : ℝ)) ^ i :=
            (Finset.sum_image
              (f := fun i : ℕ ↦ ((1 : ℝ) / (q : ℝ) ^ e₀) * ((1 : ℝ) / (q : ℝ)) ^ i) hinj).symm
          _ ≤ ∑ i ∈ Finset.range M, ((1 : ℝ) / (q : ℝ) ^ e₀) * ((1 : ℝ) / (q : ℝ)) ^ i :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      have hgs : ∑ i ∈ Finset.range M, ((1 : ℝ) / (q : ℝ)) ^ i ≤ 2 := by
        rw [geom_sum_eq hqr.ne]
        have hd : 0 < 1 - (1 : ℝ) / (q : ℝ) := by linarith
        have h1 : (1 - ((1 : ℝ) / (q : ℝ)) ^ M) / (1 - (1 : ℝ) / (q : ℝ)) ≤
            1 / (1 - (1 : ℝ) / (q : ℝ)) :=
          div_le_div_of_nonneg_right (by linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / q) M])
            hd.le
        have heq : (((1 : ℝ) / (q : ℝ)) ^ M - 1) / ((1 : ℝ) / (q : ℝ) - 1) =
            (1 - ((1 : ℝ) / (q : ℝ)) ^ M) / (1 - (1 : ℝ) / (q : ℝ)) := by
          rw [div_eq_div_iff (by linarith) hd.ne']
          ring
        have h2 : 1 / (1 - (1 : ℝ) / (q : ℝ)) ≤ 2 := by
          rw [div_le_iff₀ hd]
          have hq3 : (1 : ℝ) / (q : ℝ) ≤ 1 / 3 :=
            one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hq)
          linarith
        rw [heq]
        exact h1.trans h2
      calc
        ∑ e ∈ S, (1 : ℝ) / (q : ℝ) ^ e ≤ ((1 : ℝ) / (q : ℝ) ^ e₀) * 2 :=
          hbij.trans (mul_le_mul_of_nonneg_left hgs (by positivity))
        _ = 2 / (q : ℝ) ^ e₀ := by ring
        _ ≤ 2 / (A : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hA) hA_le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      positivity
  set fe : ℕ → ℝ := fun q ↦
    ∑ e ∈ (Finset.Icc 2 E).filter (fun e ↦ n ^ 6 < q ^ (e - 1)), (1 : ℝ) / (q : ℝ) ^ e
  have hcov : Finset.Icc 3 K ⊆
      Finset.Icc 3 (n ^ 3) ∪ (Finset.Icc (n ^ 3 + 1) (n ^ 6) ∪ Finset.Icc (n ^ 6 + 1) K) := by
    intro q hq
    simp only [Finset.mem_Icc, Finset.mem_union] at hq ⊢
    omega
  have hs1 : ∑ q ∈ Finset.Icc 3 (n ^ 3), fe q ≤ 1 / (n : ℝ) ^ 2 := by
    have ht : ∀ q ∈ Finset.Icc 3 (n ^ 3), fe q ≤ 2 / (3 * (n : ℝ) ^ 6) := by
      intro q hq
      have hq3 : 3 ≤ q := (Finset.mem_Icc.mp hq).1
      have h := hgeom_tail (A := 3 * n ^ 6) hq3 (Nat.succ_le_of_lt (by positivity))
        ((Finset.Icc 2 E).filter (fun e ↦ n ^ 6 < q ^ (e - 1))) fun e he ↦ by
        rcases Finset.mem_filter.mp he with ⟨heI, hgt⟩
        have he2 : 2 ≤ e := (Finset.mem_Icc.mp heI).1
        calc
          3 * n ^ 6 ≤ q * q ^ (e - 1) := Nat.mul_le_mul hq3 hgt.le
          _ = q ^ e := by rw [← pow_succ', show e - 1 + 1 = e by omega]
      simpa [fe] using h
    calc
      ∑ q ∈ Finset.Icc 3 (n ^ 3), fe q
          ≤ ∑ _q ∈ Finset.Icc 3 (n ^ 3), 2 / (3 * (n : ℝ) ^ 6) := Finset.sum_le_sum ht
      _ ≤ (n : ℝ) ^ 3 * (2 / (3 * (n : ℝ) ^ 6)) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [Nat.card_Icc]
        have hle : n ^ 3 + 1 - 3 ≤ n ^ 3 := by omega
        exact_mod_cast hle
      _ = (2 / 3 : ℝ) / (n : ℝ) ^ 3 := by field_simp
      _ ≤ 1 / (n : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (pow_pos hn_pos 3) (pow_pos hn_pos 2)]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
        nlinarith [sq_nonneg (n : ℝ)]
  have hs2 : ∑ q ∈ Finset.Icc (n ^ 3 + 1) (n ^ 6), fe q ≤ 2 / (n : ℝ) ^ 2 := by
    have ht : ∀ q ∈ Finset.Icc (n ^ 3 + 1) (n ^ 6), fe q ≤ 2 / (n : ℝ) ^ 9 := by
      intro q hq
      have hqlo : n ^ 3 + 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have hq3 : 3 ≤ q := by
        have h8 : 8 ≤ n ^ 3 := Nat.pow_le_pow_left hn 3
        omega
      have h := hgeom_tail (A := n ^ 9) hq3 (Nat.succ_le_of_lt (by positivity))
        ((Finset.Icc 2 E).filter (fun e ↦ n ^ 6 < q ^ (e - 1))) fun e he ↦ by
        rcases Finset.mem_filter.mp he with ⟨heI, hgt⟩
        have he2 : 2 ≤ e := (Finset.mem_Icc.mp heI).1
        calc
          n ^ 9 = n ^ 3 * n ^ 6 := by ring
          _ ≤ q * q ^ (e - 1) := Nat.mul_le_mul (by omega) hgt.le
          _ = q ^ e := by rw [← pow_succ', show e - 1 + 1 = e by omega]
      simpa [fe] using h
    calc
      ∑ q ∈ Finset.Icc (n ^ 3 + 1) (n ^ 6), fe q
          ≤ ∑ _q ∈ Finset.Icc (n ^ 3 + 1) (n ^ 6), 2 / (n : ℝ) ^ 9 := Finset.sum_le_sum ht
      _ ≤ (n : ℝ) ^ 6 * (2 / (n : ℝ) ^ 9) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [Nat.card_Icc]
        have hle : n ^ 6 + 1 - (n ^ 3 + 1) ≤ n ^ 6 := by omega
        exact_mod_cast hle
      _ = 2 / (n : ℝ) ^ 3 := by field_simp
      _ ≤ 2 / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (pow_pos hn_pos 2)
          (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ n by omega)) (by omega))
  have hs3 : ∑ q ∈ Finset.Icc (n ^ 6 + 1) K, fe q ≤ 1 / (n : ℝ) ^ 2 := by
    have ht : ∀ q ∈ Finset.Icc (n ^ 6 + 1) K,
        fe q ≤ 2 / (((q - 1 : ℕ) : ℝ)) - 2 / (q : ℝ) := by
      intro q hq
      have hqlo : n ^ 6 + 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have h64 : 64 ≤ n ^ 6 := Nat.pow_le_pow_left hn 6
      have hq3 : 3 ≤ q := by omega
      have h1 := hgeom_tail (A := q ^ 2) hq3 (Nat.succ_le_of_lt (by positivity))
        ((Finset.Icc 2 E).filter (fun e ↦ n ^ 6 < q ^ (e - 1))) fun e he ↦
        Nat.pow_le_pow_right (by omega) (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
      have h1' : fe q ≤ 2 / (q : ℝ) ^ 2 := by simpa [fe] using h1
      have h2 : 2 / (q : ℝ) ^ 2 ≤ 2 / ((q - 1 : ℕ) : ℝ) - 2 / (q : ℝ) := by
        have hqm : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
          rw [Nat.cast_sub (show 1 ≤ q by omega), Nat.cast_one]
        have hqp : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
        have hqmp : (0 : ℝ) < (q : ℝ) - 1 := by
          have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
          linarith
        rw [hqm, div_sub_div _ _ hqmp.ne' hqp.ne',
          div_le_div_iff₀ (sq_pos_of_pos hqp) (mul_pos hqmp hqp)]
        nlinarith
      exact h1'.trans h2
    have htele : ∀ m : ℕ,
        ∑ q ∈ Finset.Icc (n ^ 6 + 1) (n ^ 6 + m),
          (2 / ((q - 1 : ℕ) : ℝ) - 2 / (q : ℝ)) ≤ 2 / ((n ^ 6 : ℕ) : ℝ) := by
      intro m
      suffices heq : ∑ q ∈ Finset.Icc (n ^ 6 + 1) (n ^ 6 + m),
          (2 / ((q - 1 : ℕ) : ℝ) - 2 / (q : ℝ)) =
          2 / ((n ^ 6 : ℕ) : ℝ) - 2 / ((n ^ 6 + m : ℕ) : ℝ) by
        linarith [show (0 : ℝ) ≤ 2 / ((n ^ 6 + m : ℕ) : ℝ) by positivity]
      induction m with
      | zero => simp
      | succ j ih =>
        have hsp : Finset.Icc (n ^ 6 + 1) (n ^ 6 + (j + 1)) =
            insert (n ^ 6 + j + 1) (Finset.Icc (n ^ 6 + 1) (n ^ 6 + j)) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnot : n ^ 6 + j + 1 ∉ Finset.Icc (n ^ 6 + 1) (n ^ 6 + j) := by simp
        rw [hsp, Finset.sum_insert hnot, ih]
        simp only [Nat.add_sub_cancel, show n ^ 6 + (j + 1) = n ^ 6 + j + 1 by omega]
        ring
    have hsum_tele : ∑ q ∈ Finset.Icc (n ^ 6 + 1) K, fe q ≤ 2 / (n : ℝ) ^ 6 := by
      by_cases hle : n ^ 6 + 1 ≤ K
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show n ^ 6 ≤ K by omega)
        calc
          ∑ q ∈ Finset.Icc (n ^ 6 + 1) (n ^ 6 + m), fe q
              ≤ ∑ q ∈ Finset.Icc (n ^ 6 + 1) (n ^ 6 + m),
                  (2 / ((q - 1 : ℕ) : ℝ) - 2 / (q : ℝ)) := Finset.sum_le_sum ht
          _ ≤ 2 / ((n ^ 6 : ℕ) : ℝ) := htele m
          _ = 2 / (n : ℝ) ^ 6 := by simp
      · have hemp : Finset.Icc (n ^ 6 + 1) K = ∅ := by
          ext x
          simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
          omega
        rw [hemp, Finset.sum_empty]
        positivity
    refine hsum_tele.trans ?_
    rw [div_le_div_iff₀ (pow_pos hn_pos 6) (pow_pos hn_pos 2)]
    have h16 : (16 : ℝ) ≤ (n : ℝ) ^ 4 := by exact_mod_cast Nat.pow_le_pow_left hn 4
    have h6 : (n : ℝ) ^ 6 = (n : ℝ) ^ 4 * (n : ℝ) ^ 2 := by ring
    rw [h6]
    nlinarith [sq_nonneg (n : ℝ)]
  have hfe_nn : ∀ q : ℕ, 0 ≤ fe q := fun q ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  calc
    ∑ q ∈ Finset.Icc 3 K, fe q
        ≤ ∑ q ∈ Finset.Icc 3 (n ^ 3) ∪
            (Finset.Icc (n ^ 3 + 1) (n ^ 6) ∪ Finset.Icc (n ^ 6 + 1) K), fe q :=
      Finset.sum_le_sum_of_subset_of_nonneg hcov fun q _ _ ↦ hfe_nn q
    _ ≤ (∑ q ∈ Finset.Icc 3 (n ^ 3), fe q) +
        ((∑ q ∈ Finset.Icc (n ^ 3 + 1) (n ^ 6), fe q) +
          ∑ q ∈ Finset.Icc (n ^ 6 + 1) K, fe q) :=
      (sum_union_le_nonneg _ _ _ hfe_nn).trans
        (add_le_add_right (sum_union_le_nonneg _ _ _ hfe_nn) _)
    _ ≤ 4 / (n : ℝ) ^ 2 := by
      have h4 : 1 / (n : ℝ) ^ 2 + (2 / (n : ℝ) ^ 2 + 1 / (n : ℝ) ^ 2) = 4 / (n : ℝ) ^ 2 := by
        ring
      linarith

private lemma sum_inv_totient_prime_pow_le {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (E : ℕ) :
    ∑ e ∈ Finset.Icc 1 E, (1 : ℝ) / (Nat.totient (q ^ e) : ℝ) ≤ 3 / (q : ℝ) := by
  have hqp : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
  have hqm : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    linarith
  have hqr : (1 : ℝ) / (q : ℝ) < 1 := (div_lt_one hqp).mpr (by exact_mod_cast hq.one_lt)
  have hrewrite : ∑ e ∈ Finset.Icc 1 E, (1 : ℝ) / (Nat.totient (q ^ e) : ℝ) =
      (1 / ((q : ℝ) - 1)) * ∑ i ∈ Finset.range E, ((1 : ℝ) / (q : ℝ)) ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun e _ ↦ e - 1) ?_ ?_ ?_ ?_
    · intro e he
      have := Finset.mem_Icc.mp he
      exact Finset.mem_range.mpr (by omega)
    · intro e₁ he₁ e₂ he₂ heq
      have := Finset.mem_Icc.mp he₁
      have := Finset.mem_Icc.mp he₂
      omega
    · intro i hi
      have := Finset.mem_range.mp hi
      exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro e he
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
      rw [Nat.totient_prime_pow hq he1, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_sub (by omega), Nat.cast_one, one_div_pow, mul_comm ((q : ℝ) ^ (e - 1)),
        div_mul_div_comm, one_mul]
  rw [hrewrite, geom_sum_eq hqr.ne]
  have hd : 0 < 1 - (1 : ℝ) / (q : ℝ) := by linarith
  have heq : (((1 : ℝ) / (q : ℝ)) ^ E - 1) / ((1 : ℝ) / (q : ℝ) - 1) =
      (1 - ((1 : ℝ) / (q : ℝ)) ^ E) / (1 - (1 : ℝ) / (q : ℝ)) := by
    rw [div_eq_div_iff (by linarith) hd.ne']
    ring
  rw [heq]
  have hle : (1 - ((1 : ℝ) / (q : ℝ)) ^ E) / (1 - (1 : ℝ) / (q : ℝ)) ≤
      (q : ℝ) / ((q : ℝ) - 1) := by
    have h1 : (1 - ((1 : ℝ) / (q : ℝ)) ^ E) / (1 - (1 : ℝ) / (q : ℝ)) ≤
        1 / (1 - (1 : ℝ) / (q : ℝ)) :=
      div_le_div_of_nonneg_right (by linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / q) E])
        hd.le
    have h2 : 1 / (1 - (1 : ℝ) / (q : ℝ)) = (q : ℝ) / ((q : ℝ) - 1) := by
      field_simp
    rwa [h2] at h1
  calc
    1 / ((q : ℝ) - 1) * ((1 - ((1 : ℝ) / (q : ℝ)) ^ E) / (1 - (1 : ℝ) / (q : ℝ)))
        ≤ 1 / ((q : ℝ) - 1) * ((q : ℝ) / ((q : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (q : ℝ) / ((q : ℝ) - 1) ^ 2 := by rw [div_mul_div_comm, one_mul, sq]
    _ ≤ 3 / (q : ℝ) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hqm) hqp]
      have h3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
      nlinarith

private lemma sum_inv_totient_odd_smooth_le (t P E L : ℕ) :
    ∑ z ∈ (Finset.Icc 1 L).filter (fun z ↦
        Odd z ∧ z.primeFactors.card ≤ t ∧
          ∀ q ∈ z.primeFactors, q ≤ P ∧ z.factorization q ≤ E),
      (1 : ℝ) / (Nat.totient z : ℝ) ≤
      (2 * (1 + ∑ q ∈ (Finset.Icc 3 P).filter Nat.Prime,
        ∑ e ∈ Finset.Icc 1 E, (1 : ℝ) / (Nat.totient (q ^ e) : ℝ))) ^ t := by
  set R : ℝ := 1 + ∑ q ∈ (Finset.Icc 3 P).filter Nat.Prime,
    ∑ e ∈ Finset.Icc 1 E, (1 : ℝ) / (Nat.totient (q ^ e) : ℝ)
  have hR1 : 1 ≤ R := by
    have hnn : 0 ≤ ∑ q ∈ (Finset.Icc 3 P).filter Nat.Prime,
        ∑ e ∈ Finset.Icc 1 E, (1 : ℝ) / (Nat.totient (q ^ e) : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  induction t generalizing L with
  | zero =>
    have hsub : (Finset.Icc 1 L).filter (fun z ↦
        Odd z ∧ z.primeFactors.card ≤ 0 ∧
          ∀ q ∈ z.primeFactors, q ≤ P ∧ z.factorization q ≤ E) ⊆ {1} := by
      intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hzI, _, hcard, _⟩
      have hz1 : 1 ≤ z := (Finset.mem_Icc.mp hzI).1
      simp only [Finset.mem_singleton]
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have hmem : p ∈ z.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩
      have hpos : 0 < z.primeFactors.card := Finset.card_pos.mpr ⟨p, hmem⟩
      omega
    calc
      ∑ z ∈ (Finset.Icc 1 L).filter _, (1 : ℝ) / (Nat.totient z : ℝ)
          ≤ ∑ z ∈ ({1} : Finset ℕ), (1 : ℝ) / (Nat.totient z : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = 1 := by simp
  | succ k ih =>
    set Zk : Finset ℕ := (Finset.Icc 1 L).filter (fun z ↦
      Odd z ∧ z.primeFactors.card ≤ k ∧
        ∀ q ∈ z.primeFactors, q ≤ P ∧ z.factorization q ≤ E)
    set Zs : Finset ℕ := (Finset.Icc 1 L).filter (fun z ↦
      Odd z ∧ z.primeFactors.card ≤ k + 1 ∧
        ∀ q ∈ z.primeFactors, q ≤ P ∧ z.factorization q ≤ E)
    set QP : Finset ℕ := (Finset.Icc 3 P).filter Nat.Prime
    have hsplit : ∑ z ∈ Zs, (1 : ℝ) / (Nat.totient z : ℝ) ≤
        1 + ∑ z ∈ Zs.filter (fun z ↦ z ≠ 1), (1 : ℝ) / (Nat.totient z : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Zs (fun z ↦ z = 1)]
      have h1 : ∑ z ∈ Zs.filter (fun z ↦ z = 1), (1 : ℝ) / (Nat.totient z : ℝ) ≤ 1 := by
        have hsub : Zs.filter (fun z ↦ z = 1) ⊆ {1} := fun z hz ↦
          Finset.mem_singleton.mpr (Finset.mem_filter.mp hz).2
        calc
          ∑ z ∈ Zs.filter (fun z ↦ z = 1), (1 : ℝ) / (Nat.totient z : ℝ)
              ≤ ∑ z ∈ ({1} : Finset ℕ), (1 : ℝ) / (Nat.totient z : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
          _ = 1 := by simp
      linarith
    have hrest : ∑ z ∈ Zs.filter (fun z ↦ z ≠ 1), (1 : ℝ) / (Nat.totient z : ℝ) ≤
        (∑ q ∈ QP, ∑ e ∈ Finset.Icc 1 E, (1 : ℝ) / (Nat.totient (q ^ e) : ℝ)) *
          ∑ z' ∈ Zk, (1 : ℝ) / (Nat.totient z' : ℝ) := by
      set idx : ℕ → (ℕ × ℕ) × ℕ := fun z ↦
        ((z.minFac, z.factorization z.minFac), z / z.minFac ^ z.factorization z.minFac)
      have hdec : ∀ z ∈ Zs.filter (fun z ↦ z ≠ 1),
          (idx z).1.1 ^ (idx z).1.2 * (idx z).2 = z ∧
          ((idx z).1.1 ^ (idx z).1.2).Coprime (idx z).2 ∧
          idx z ∈ (QP ×ˢ Finset.Icc 1 E) ×ˢ Zk := by
        intro z hz
        rcases Finset.mem_filter.mp hz with ⟨hzZ, hzne1⟩
        rcases Finset.mem_filter.mp hzZ with ⟨hzI, hzo, hcard, hall⟩
        have hzp : 0 < z := (Finset.mem_Icc.mp hzI).1
        set q : ℕ := z.minFac
        set e : ℕ := z.factorization q
        set z' : ℕ := z / q ^ e
        have hqp : q.Prime := Nat.minFac_prime hzne1
        have hqd : q ∣ z := Nat.minFac_dvd z
        have hqm : q ∈ z.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd, hzp.ne'⟩
        have hqo : Odd q := Odd.of_dvd_nat hzo hqd
        have hq3 : 3 ≤ q := by
          have := hqp.two_le
          have hne2 : q ≠ 2 := fun h ↦ Nat.not_even_iff_odd.mpr (h ▸ hqo) even_two
          omega
        have he1 : 1 ≤ e :=
          Nat.succ_le_of_lt (Nat.Prime.factorization_pos_of_dvd hqp hzp.ne' hqd)
        obtain ⟨hqP, heE⟩ := hall q hqm
        have hmul : q ^ e * z' = z := Nat.mul_div_cancel' (Nat.ordProj_dvd z q)
        have hcop : (q ^ e).Coprime z' := (Nat.coprime_ordCompl hqp hzp.ne').pow_left e
        have hz'd : z' ∣ z := Nat.div_dvd_of_dvd (Nat.ordProj_dvd z q)
        have hz'o : Odd z' := Odd.of_dvd_nat hzo hz'd
        have hz'I : z' ∈ Finset.Icc 1 L :=
          Finset.mem_Icc.mpr ⟨Odd.pos hz'o, (Nat.div_le_self z _).trans (Finset.mem_Icc.mp hzI).2⟩
        have hpf : z.primeFactors = insert q z'.primeFactors := by
          rw [← hmul, hcop.primeFactors_mul, Nat.primeFactors_prime_pow (by omega : _ ≠ 0) hqp]
          simp
        have hqnot : q ∉ z'.primeFactors := fun hm ↦
          hqp.not_dvd_one ((Nat.coprime_ordCompl hqp hzp.ne').gcd_eq_one ▸
            Nat.dvd_gcd (dvd_refl q) (Nat.dvd_of_mem_primeFactors hm))
        have hcz' : z'.primeFactors.card ≤ k := by
          rw [hpf, Finset.card_insert_of_notMem hqnot] at hcard
          omega
        have hall' : ∀ r ∈ z'.primeFactors, r ≤ P ∧ z'.factorization r ≤ E := by
          intro r hr
          have hrz : r ∈ z.primeFactors := by rw [hpf]; exact Finset.mem_insert_of_mem hr
          have hfz : z'.factorization r ≤ z.factorization r :=
            (Nat.factorization_le_iff_dvd (Odd.pos hz'o).ne' hzp.ne').mpr hz'd r
          exact ⟨(hall r hrz).1, hfz.trans (hall r hrz).2⟩
        exact ⟨hmul, hcop, Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq3, hqP⟩, hqp⟩,
             Finset.mem_Icc.mpr ⟨he1, heE⟩⟩,
           Finset.mem_filter.mpr ⟨hz'I, hz'o, hcz', hall'⟩⟩⟩
      have hinj : Set.InjOn idx ((Zs.filter (fun z ↦ z ≠ 1)) : Set ℕ) := by
        intro z₁ hz₁ z₂ hz₂ heq
        rw [← (hdec z₁ hz₁).1, ← (hdec z₂ hz₂).1, heq]
      have hval : ∀ z ∈ Zs.filter (fun z ↦ z ≠ 1),
          (1 : ℝ) / (Nat.totient z : ℝ) =
            ((1 : ℝ) / (Nat.totient ((idx z).1.1 ^ (idx z).1.2) : ℝ)) *
              ((1 : ℝ) / (Nat.totient (idx z).2 : ℝ)) := by
        intro z hz
        obtain ⟨hmul, hcop, _⟩ := hdec z hz
        set q1 : ℕ := (idx z).1.1
        set e1 : ℕ := (idx z).1.2
        set z2 : ℕ := (idx z).2
        have hmul' : q1 ^ e1 * z2 = z := hmul
        rw [← hmul', Nat.totient_mul hcop, Nat.cast_mul, div_mul_div_comm, one_mul]
      have hsub : (Zs.filter (fun z ↦ z ≠ 1)).image idx ⊆ (QP ×ˢ Finset.Icc 1 E) ×ˢ Zk := by
        intro t ht
        rcases Finset.mem_image.mp ht with ⟨z, hz, rfl⟩
        exact (hdec z hz).2.2
      have hprod_sum : ∑ t ∈ (QP ×ˢ Finset.Icc 1 E) ×ˢ Zk,
          ((1 : ℝ) / (Nat.totient (t.1.1 ^ t.1.2) : ℝ)) *
            ((1 : ℝ) / (Nat.totient t.2 : ℝ)) =
          (∑ q ∈ QP, ∑ e ∈ Finset.Icc 1 E, (1 : ℝ) / (Nat.totient (q ^ e) : ℝ)) *
            ∑ z' ∈ Zk, (1 : ℝ) / (Nat.totient z' : ℝ) := by
        rw [Finset.sum_product, Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun e _ ↦ by rw [Finset.mul_sum]
      rw [← hprod_sum]
      calc
        ∑ z ∈ Zs.filter (fun z ↦ z ≠ 1), (1 : ℝ) / (Nat.totient z : ℝ)
            = ∑ z ∈ Zs.filter (fun z ↦ z ≠ 1),
                ((1 : ℝ) / (Nat.totient ((idx z).1.1 ^ (idx z).1.2) : ℝ)) *
                  ((1 : ℝ) / (Nat.totient (idx z).2 : ℝ)) :=
          Finset.sum_congr rfl hval
        _ = ∑ t ∈ (Zs.filter (fun z ↦ z ≠ 1)).image idx,
              ((1 : ℝ) / (Nat.totient (t.1.1 ^ t.1.2) : ℝ)) *
                ((1 : ℝ) / (Nat.totient t.2 : ℝ)) :=
          (Finset.sum_image (f := fun t : (ℕ × ℕ) × ℕ ↦
            ((1 : ℝ) / (Nat.totient (t.1.1 ^ t.1.2) : ℝ)) *
              ((1 : ℝ) / (Nat.totient t.2 : ℝ))) hinj).symm
        _ ≤ ∑ t ∈ (QP ×ˢ Finset.Icc 1 E) ×ˢ Zk,
              ((1 : ℝ) / (Nat.totient (t.1.1 ^ t.1.2) : ℝ)) *
                ((1 : ℝ) / (Nat.totient t.2 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    have h2R_ge1 : (1 : ℝ) ≤ (2 * R) ^ k := one_le_pow₀ (by linarith)
    have hS_le : ∑ q ∈ QP, ∑ e ∈ Finset.Icc 1 E, (1 : ℝ) / (Nat.totient (q ^ e) : ℝ) ≤ R := by
      simp only [R, QP]
      linarith
    have hZk_nn : 0 ≤ ∑ z' ∈ Zk, (1 : ℝ) / (Nat.totient z' : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hprod_le : (∑ q ∈ QP, ∑ e ∈ Finset.Icc 1 E, (1 : ℝ) / (Nat.totient (q ^ e) : ℝ)) *
        (∑ z' ∈ Zk, (1 : ℝ) / (Nat.totient z' : ℝ)) ≤ R * (2 * R) ^ k :=
      mul_le_mul hS_le (ih L) hZk_nn (by linarith)
    calc
      ∑ z ∈ Zs, (1 : ℝ) / (Nat.totient z : ℝ)
          ≤ 1 + R * (2 * R) ^ k := by linarith
      _ ≤ R * (2 * R) ^ k + R * (2 * R) ^ k := by nlinarith
      _ = (2 * R) ^ (k + 1) := by rw [pow_succ]; ring

private lemma sum_inv_totient_smooth_le {B n L : ℕ} (hB : 1 ≤ B) (hn : 1 ≤ n) :
    ∑ y ∈ (Finset.Icc 1 L).filter (fun y ↦
        y.factorization 2 ≤ B + 1 ∧
        (y.primeFactors.filter Odd).card ≤ B - 1 ∧
        ∀ q ∈ y.primeFactors.filter Odd, q ≤ 2 ^ (2 * n) ∧ y.factorization q ≤ 2 * n),
      (1 : ℝ) / (Nat.totient y : ℝ) ≤
      ((B : ℝ) + 2) * (56 * (Real.log (n : ℝ) + 2)) ^ B := by
  set P : ℕ := 2 ^ (2 * n)
  set E : ℕ := 2 * n
  set Z : Finset ℕ := (Finset.Icc 1 L).filter (fun z ↦
    Odd z ∧ z.primeFactors.card ≤ B - 1 ∧
      ∀ q ∈ z.primeFactors, q ≤ P ∧ z.factorization q ≤ E)
  set Y : Finset ℕ := (Finset.Icc 1 L).filter (fun y ↦
    y.factorization 2 ≤ B + 1 ∧
    (y.primeFactors.filter Odd).card ≤ B - 1 ∧
    ∀ q ∈ y.primeFactors.filter Odd, q ≤ P ∧ y.factorization q ≤ E)
  have hfact : ∑ y ∈ Y, (1 : ℝ) / (Nat.totient y : ℝ) ≤
      (∑ ε ∈ Finset.range (B + 2), (1 : ℝ) / (Nat.totient (2 ^ ε) : ℝ)) *
        ∑ z ∈ Z, (1 : ℝ) / (Nat.totient z : ℝ) := by
    set sp : ℕ → ℕ × ℕ := fun y ↦ (y.factorization 2, y / 2 ^ y.factorization 2)
    have hdec : ∀ y ∈ Y, 2 ^ (sp y).1 * (sp y).2 = y ∧
        (2 ^ (sp y).1).Coprime (sp y).2 ∧ sp y ∈ Finset.range (B + 2) ×ˢ Z := by
      intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyI, hf2, hcard, hall⟩
      have hyp : 0 < y := (Finset.mem_Icc.mp hyI).1
      set ε : ℕ := y.factorization 2
      set z : ℕ := y / 2 ^ ε
      have hmul : 2 ^ ε * z = y := Nat.mul_div_cancel' (Nat.ordProj_dvd y 2)
      have hcop : (2 ^ ε).Coprime z := (Nat.coprime_ordCompl Nat.prime_two hyp.ne').pow_left ε
      have hzo : Odd z := Nat.not_even_iff_odd.mp fun hev ↦
        Nat.prime_two.not_dvd_one ((Nat.coprime_ordCompl Nat.prime_two hyp.ne').gcd_eq_one ▸
          Nat.dvd_gcd (dvd_refl 2) (even_iff_two_dvd.mp hev))
      have hzd : z ∣ y := Nat.div_dvd_of_dvd (Nat.ordProj_dvd y 2)
      have hzpf : z.primeFactors = y.primeFactors.filter Odd := by
        ext q
        simp only [Finset.mem_filter, Nat.mem_primeFactors]
        constructor
        · intro ⟨hqp, hqdz, _⟩
          exact ⟨⟨hqp, hqdz.trans hzd, hyp.ne'⟩, Odd.of_dvd_nat hzo hqdz⟩
        · intro ⟨⟨hqp, hqdy, _⟩, hqo⟩
          have hcop_q : q.Coprime (2 ^ ε) := by
            refine (hqp.coprime_iff_not_dvd.mpr fun hd2 ↦ ?_).pow_right ε
            have hq2 := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp hd2
            exact Nat.not_even_iff_odd.mpr (hq2 ▸ hqo) even_two
          rw [← hmul] at hqdy
          exact ⟨hqp, hcop_q.dvd_of_dvd_mul_left hqdy, (Odd.pos hzo).ne'⟩
      have hall' : ∀ q ∈ z.primeFactors, q ≤ P ∧ z.factorization q ≤ E := by
        intro q hq
        have hqy : q ∈ y.primeFactors.filter Odd := hzpf ▸ hq
        have hfz : z.factorization q ≤ y.factorization q :=
          (Nat.factorization_le_iff_dvd (Odd.pos hzo).ne' hyp.ne').mpr hzd q
        exact ⟨(hall q hqy).1, hfz.trans (hall q hqy).2⟩
      have hε_lt : ε < B + 2 := Nat.lt_succ_of_le hf2
      exact ⟨hmul, hcop, Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr hε_lt,
         Finset.mem_filter.mpr
           ⟨Finset.mem_Icc.mpr ⟨Odd.pos hzo, (Nat.div_le_self y _).trans (Finset.mem_Icc.mp hyI).2⟩,
            hzo, hzpf ▸ hcard, hall'⟩⟩⟩
    have hinj : Set.InjOn sp (Y : Set ℕ) := by
      intro y₁ hy₁ y₂ hy₂ heq
      rw [← (hdec y₁ hy₁).1, ← (hdec y₂ hy₂).1, heq]
    have hsub : Y.image sp ⊆ Finset.range (B + 2) ×ˢ Z := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨y, hy, rfl⟩
      exact (hdec y hy).2.2
    have hprod_eq : ∑ p ∈ Finset.range (B + 2) ×ˢ Z,
        ((1 : ℝ) / (Nat.totient (2 ^ p.1) : ℝ)) * ((1 : ℝ) / (Nat.totient p.2 : ℝ)) =
        (∑ ε ∈ Finset.range (B + 2), (1 : ℝ) / (Nat.totient (2 ^ ε) : ℝ)) *
          ∑ z ∈ Z, (1 : ℝ) / (Nat.totient z : ℝ) := by
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ε _ ↦ by rw [Finset.mul_sum]
    rw [← hprod_eq]
    calc
      ∑ y ∈ Y, (1 : ℝ) / (Nat.totient y : ℝ)
          = ∑ y ∈ Y, ((1 : ℝ) / (Nat.totient (2 ^ (sp y).1) : ℝ)) *
              ((1 : ℝ) / (Nat.totient (sp y).2 : ℝ)) := by
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        obtain ⟨hmul, hcop, _⟩ := hdec y hy
        set e1 : ℕ := (sp y).1
        set z2 : ℕ := (sp y).2
        have hmul' : 2 ^ e1 * z2 = y := hmul
        rw [← hmul', Nat.totient_mul hcop, Nat.cast_mul, div_mul_div_comm, one_mul]
      _ = ∑ p ∈ Y.image sp, ((1 : ℝ) / (Nat.totient (2 ^ p.1) : ℝ)) *
            ((1 : ℝ) / (Nat.totient p.2 : ℝ)) :=
        (Finset.sum_image (f := fun p : ℕ × ℕ ↦
          ((1 : ℝ) / (Nat.totient (2 ^ p.1) : ℝ)) *
            ((1 : ℝ) / (Nat.totient p.2 : ℝ))) hinj).symm
      _ ≤ ∑ p ∈ Finset.range (B + 2) ×ˢ Z,
            ((1 : ℝ) / (Nat.totient (2 ^ p.1) : ℝ)) * ((1 : ℝ) / (Nat.totient p.2 : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have h2sum : ∑ ε ∈ Finset.range (B + 2), (1 : ℝ) / (Nat.totient (2 ^ ε) : ℝ) ≤ (B : ℝ) + 2 := by
    calc
      ∑ ε ∈ Finset.range (B + 2), (1 : ℝ) / (Nat.totient (2 ^ ε) : ℝ)
          ≤ ∑ _ε ∈ Finset.range (B + 2), (1 : ℝ) := by
        refine Finset.sum_le_sum fun ε _ ↦ ?_
        have hp : 1 ≤ Nat.totient (2 ^ ε) := Nat.totient_pos.mpr (pow_pos zero_lt_two ε)
        exact div_le_one_of_le₀ (by exact_mod_cast hp) (Nat.cast_nonneg _)
      _ = (B : ℝ) + 2 := by simp
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hR_le : 1 + ∑ q ∈ (Finset.Icc 3 P).filter Nat.Prime,
      ∑ e ∈ Finset.Icc 1 E, (1 : ℝ) / (Nat.totient (q ^ e) : ℝ) ≤
      28 * (Real.log (n : ℝ) + 2) := by
    have h1 : ∑ q ∈ (Finset.Icc 3 P).filter Nat.Prime,
        ∑ e ∈ Finset.Icc 1 E, (1 : ℝ) / (Nat.totient (q ^ e) : ℝ) ≤
        3 * ∑ q ∈ (Finset.range (P + 1)).filter Nat.Prime, (1 : ℝ) / (q : ℝ) := by
      have hsub : (Finset.Icc 3 P).filter Nat.Prime ⊆ (Finset.range (P + 1)).filter Nat.Prime := by
        intro q hq
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hq ⊢
        exact ⟨by omega, hq.2⟩
      calc
        ∑ q ∈ (Finset.Icc 3 P).filter Nat.Prime,
            ∑ e ∈ Finset.Icc 1 E, (1 : ℝ) / (Nat.totient (q ^ e) : ℝ)
            ≤ ∑ q ∈ (Finset.Icc 3 P).filter Nat.Prime, 3 / (q : ℝ) :=
          Finset.sum_le_sum fun q hq ↦
            sum_inv_totient_prime_pow_le (Finset.mem_filter.mp hq).2
              (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1 E
        _ ≤ ∑ q ∈ (Finset.range (P + 1)).filter Nat.Prime, 3 / (q : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
        _ = 3 * ∑ q ∈ (Finset.range (P + 1)).filter Nat.Prime, (1 : ℝ) / (q : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2 : ∑ q ∈ (Finset.range (P + 1)).filter Nat.Prime, (1 : ℝ) / (q : ℝ) ≤
        9 + 4 * Real.log (n : ℝ) := by
      have hp := sum_prime_inv_two_pow_le (K := 2 * n) (by omega)
      have hl : Real.log ((2 * n : ℕ) : ℝ) ≤ 1 + Real.log (n : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat,
          Real.log_mul (by norm_num) (by exact_mod_cast (show 0 < n by omega) |> ne_of_gt)]
        linarith [log_two_le_one]
      linarith
    linarith
  have hZ_le : ∑ z ∈ Z, (1 : ℝ) / (Nat.totient z : ℝ) ≤
      (56 * (Real.log (n : ℝ) + 2)) ^ B := by
    have h1 := sum_inv_totient_odd_smooth_le (B - 1) P E L
    set R : ℝ := 1 + ∑ q ∈ (Finset.Icc 3 P).filter Nat.Prime,
      ∑ e ∈ Finset.Icc 1 E, (1 : ℝ) / (Nat.totient (q ^ e) : ℝ)
    have hR_nn : 0 ≤ 2 * R := by
      have : 0 ≤ ∑ q ∈ (Finset.Icc 3 P).filter Nat.Prime,
          ∑ e ∈ Finset.Icc 1 E, (1 : ℝ) / (Nat.totient (q ^ e) : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
      linarith
    have h2 : (2 * R) ^ (B - 1) ≤ (56 * (Real.log (n : ℝ) + 2)) ^ (B - 1) :=
      pow_le_pow_left₀ hR_nn (by linarith) (B - 1)
    have h3 : (56 * (Real.log (n : ℝ) + 2)) ^ (B - 1) ≤ (56 * (Real.log (n : ℝ) + 2)) ^ B :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have _ := hB
    exact (h1.trans h2).trans h3
  have hZ_nn : 0 ≤ ∑ z ∈ Z, (1 : ℝ) / (Nat.totient z : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  exact hfact.trans (mul_le_mul h2sum hZ_le hZ_nn (by positivity))

/-! ### Module D: CRT arithmetic progression and dyadic bad-prime summability -/

private lemma coprime_of_modEq {x y m : ℕ} (h : x ≡ y [MOD m]) (hy : y.Coprime m) :
    x.Coprime m := by
  have h1 : m.gcd x = (x % m).gcd m := Nat.gcd_rec m x
  have h2 : m.gcd y = (y % m).gcd m := Nat.gcd_rec m y
  have hmx : x % m = y % m := h
  rw [Nat.Coprime, Nat.gcd_comm, h1, hmx, ← h2, Nat.gcd_comm]
  exact hy

private lemma exists_crt_progression {k M : ℕ} (hk : 1 ≤ k) (C : Finset ℕ)
    (hC : ∀ c ∈ C, 1 ≤ c ∧ c ≤ M ∧ c ≠ k) :
    ∃ (D p₀ Smax : ℕ), 1 ≤ D ∧ 4 * k ∣ D ∧ p₀.Coprime D ∧ p₀ ≡ 2 * k + 1 [MOD 4 * k] ∧
      ∀ c ∈ C, ∃ s : ℕ, s.Prime ∧ 4 * k < s ∧ s ≤ Smax ∧
        ∀ p : ℕ, 1 ≤ p → p ≡ p₀ [MOD D] → s ∣ c * (p - 1) + k := by
  have hex_primes : ∀ S : Finset ℕ,
      ∃ s : ℕ → ℕ, (∀ c ∈ S, (s c).Prime ∧ max (4 * k) M < s c) ∧
        Set.InjOn s (S : Set ℕ) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ ↦ 2, by simp, by simp⟩
    | insert a T haT ih =>
      obtain ⟨s, hs, hinj⟩ := ih
      set Bnd : ℕ := max (max (4 * k) M) (T.sup s) + 1
      obtain ⟨q, hq_ge, hqp⟩ := Nat.exists_infinite_primes Bnd
      refine ⟨fun c ↦ if c = a then q else s c, ?_, ?_⟩
      · intro c hc
        rcases Finset.mem_insert.mp hc with rfl | hcT
        · simp only [↓reduceIte]
          exact ⟨hqp, lt_of_lt_of_le (by simp [Bnd]; omega) hq_ge⟩
        · have hne : c ≠ a := fun h ↦ haT (h ▸ hcT)
          simp only [hne, ↓reduceIte]
          exact hs c hcT
      · intro c₁ hc₁ c₂ hc₂ heq
        dsimp only at heq
        have hgt : ∀ c ∈ T, s c < q := fun c hc ↦ by
          have h1 : s c ≤ T.sup s := Finset.le_sup hc
          have h2 : T.sup s < Bnd := Nat.lt_succ_of_le (le_max_right _ _)
          exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 hq_ge)
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hc₁) with h1 | h1 <;>
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hc₂) with h2 | h2
        · exact h1.trans h2.symm
        · have hne : c₂ ≠ a := fun h ↦ haT (h ▸ h2)
          simp only [h1, hne, ↓reduceIte] at heq
          exact absurd heq (ne_of_gt (hgt c₂ h2))
        · have hne : c₁ ≠ a := fun h ↦ haT (h ▸ h1)
          simp only [h2, hne, ↓reduceIte] at heq
          exact absurd heq (ne_of_lt (hgt c₁ h1))
        · have hne1 : c₁ ≠ a := fun h ↦ haT (h ▸ h1)
          have hne2 : c₂ ≠ a := fun h ↦ haT (h ▸ h2)
          simp only [hne1, hne2, ↓reduceIte] at heq
          exact hinj h1 h2 heq
  obtain ⟨s, hs, hinj⟩ := hex_primes C
  have hcrt : ∀ S : Finset ℕ, S ⊆ C →
      ∃ p₀ : ℕ, p₀.Coprime (4 * k * ∏ c ∈ S, s c) ∧ p₀ ≡ 2 * k + 1 [MOD 4 * k] ∧
        ∀ c ∈ S, ∀ p : ℕ, 1 ≤ p → p ≡ p₀ [MOD 4 * k * ∏ b ∈ S, s b] →
          s c ∣ c * (p - 1) + k := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨2 * k + 1, ?_, Nat.ModEq.refl _, by simp⟩
      simp only [Finset.prod_empty, mul_one]
      have hodd : (2 * k + 1).Coprime 4 := by
        have h2 : (2 * k + 1).Coprime 2 :=
          Nat.prime_two.coprime_iff_not_dvd.mpr (by omega) |> Nat.Coprime.symm
        simpa using h2.pow_right 2
      have hck : (2 * k + 1).Coprime k := by
        have heq : 2 * k + 1 = 1 + k * 2 := by ring
        rw [heq]
        simp
      exact hodd.mul_right hck
    | insert a T haT ih =>
      intro hsub
      have haC : a ∈ C := hsub (Finset.mem_insert_self a T)
      have hTC : T ⊆ C := fun c hc ↦ hsub (Finset.mem_insert_of_mem hc)
      obtain ⟨p₁, hp₁_cop, hp₁_mod, hp₁_div⟩ := ih hTC
      obtain ⟨hsp, hs_gt⟩ := hs a haC
      obtain ⟨hc1, hcM, hck⟩ := hC a haC
      set D₁ : ℕ := 4 * k * ∏ c ∈ T, s c
      have hcop_D : D₁.Coprime (s a) := by
        refine (Nat.Coprime.mul_left ?_ ?_)
        · exact (hsp.coprime_iff_not_dvd.mpr fun hd ↦ by
            have := Nat.le_of_dvd (by omega) hd
            have : 4 * k < s a := (le_max_left _ _).trans_lt hs_gt
            omega).symm
        · refine Nat.Coprime.prod_left fun c hc ↦ ?_
          have hcp : (s c).Prime := (hs c (hTC hc)).1
          refine hcp.coprime_iff_not_dvd.mpr fun hd ↦ ?_
          have heq := (Nat.prime_dvd_prime_iff_eq hcp hsp).mp hd
          exact haT (hinj (hTC hc) haC heq ▸ hc)
      have : Fact (s a).Prime := ⟨hsp⟩
      have has_gt4k : 4 * k < s a := (le_max_left _ _).trans_lt hs_gt
      have has_gtM : M < s a := (le_max_right _ _).trans_lt hs_gt
      have ha_ne : (a : ZMod (s a)) ≠ 0 := by
        intro hz
        have hd := (ZMod.natCast_eq_zero_iff a (s a)).mp hz
        have := Nat.le_of_dvd hc1 hd
        omega
      set r_z : ZMod (s a) := ((a : ZMod (s a)) - (k : ZMod (s a))) * (a : ZMod (s a))⁻¹
      have hrz_ne : r_z ≠ 0 := by
        refine mul_ne_zero (sub_ne_zero.mpr fun heq ↦ hck ?_) (inv_ne_zero ha_ne)
        have hmod : a ≡ k [MOD s a] := (ZMod.natCast_eq_natCast_iff a k (s a)).mp heq
        rwa [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
      set r : ℕ := r_z.val
      have hr_cop : r.Coprime (s a) := by
        refine (hsp.coprime_iff_not_dvd.mpr fun hd ↦ hrz_ne ?_).symm
        have hz : (r : ZMod (s a)) = 0 := (ZMod.natCast_eq_zero_iff r (s a)).mpr hd
        rwa [ZMod.natCast_zmod_val] at hz
      set cr := Nat.chineseRemainder hcop_D p₁ r
      have hD_eq : 4 * k * ∏ c ∈ insert a T, s c = D₁ * s a := by
        rw [Finset.prod_insert haT]
        ring
      refine ⟨cr.val, ?_, ?_, ?_⟩
      · rw [hD_eq]
        exact (coprime_of_modEq cr.prop.1 hp₁_cop).mul_right
          (coprime_of_modEq cr.prop.2 hr_cop)
      · exact (cr.prop.1.of_dvd (dvd_mul_right (4 * k) _)).trans hp₁_mod
      · intro c hc p hp1 hpmod
        rw [hD_eq] at hpmod
        rcases Finset.mem_insert.mp hc with hca | hcT
        · rw [hca]
          have hps : p ≡ r [MOD s a] :=
            (hpmod.of_dvd (dvd_mul_left (s a) D₁)).trans cr.prop.2
          have hpz : (p : ZMod (s a)) = r_z := by
            have h1 : (p : ZMod (s a)) = (r : ZMod (s a)) :=
              (ZMod.natCast_eq_natCast_iff p r (s a)).mpr hps
            rwa [ZMod.natCast_zmod_val] at h1
          refine (ZMod.natCast_eq_zero_iff _ (s a)).mp ?_
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_one, hpz]
          have hmul : (a : ZMod (s a)) * r_z = (a : ZMod (s a)) - (k : ZMod (s a)) := by
            simp only [r_z]
            rw [mul_comm ((a : ZMod (s a)) - _), ← mul_assoc, mul_inv_cancel₀ ha_ne, one_mul]
          rw [mul_sub, hmul, mul_one]
          ring
        · exact hp₁_div c hcT p hp1 ((hpmod.of_dvd (dvd_mul_right D₁ (s a))).trans cr.prop.1)
  obtain ⟨p₀, hp₀_cop, hp₀_mod, hp₀_div⟩ := hcrt C (Finset.Subset.refl C)
  set D : ℕ := 4 * k * ∏ c ∈ C, s c
  have hD1 : 1 ≤ D :=
    Nat.mul_pos (by omega) (Finset.prod_pos fun c hc ↦ (hs c hc).1.pos)
  refine ⟨D, p₀, C.sup s, hD1, dvd_mul_right (4 * k) _, hp₀_cop, hp₀_mod, fun c hc ↦ ?_⟩
  exact ⟨s c, (hs c hc).1, (le_max_left _ _).trans_lt (hs c hc).2,
    Finset.le_sup hc, hp₀_div c hc⟩

private lemma self_le_two_pow_mul_totient {y B : ℕ} (hy1 : 1 ≤ y)
    (hcard : (y.primeFactors.filter Odd).card + 1 ≤ B) :
    y ≤ 2 ^ B * Nat.totient y := by
  have hy : 0 < y := hy1
  set ε : ℕ := y.factorization 2
  set z : ℕ := y / 2 ^ ε
  have hmul : 2 ^ ε * z = y := Nat.mul_div_cancel' (Nat.ordProj_dvd y 2)
  have hcop : (2 ^ ε).Coprime z := (Nat.coprime_ordCompl Nat.prime_two hy.ne').pow_left ε
  have hzo : Odd z := Nat.not_even_iff_odd.mp fun hev ↦
    Nat.prime_two.not_dvd_one ((Nat.coprime_ordCompl Nat.prime_two hy.ne').gcd_eq_one ▸
      Nat.dvd_gcd (dvd_refl 2) (even_iff_two_dvd.mp hev))
  have h2 : 2 ^ ε ≤ 2 * Nat.totient (2 ^ ε) := by
    rcases ε with _ | e
    · simp
    · rw [Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos e), pow_succ']
      simp
  have hodd_le : ∀ w : ℕ, Odd w → w ≤ 2 ^ w.primeFactors.card * Nat.totient w := by
    intro w
    induction w using Nat.strong_induction_on with
    | h w ih =>
      intro hwo
      by_cases hw1 : w = 1
      · subst hw1; simp
      · set q : ℕ := w.minFac
        have hqp : q.Prime := Nat.minFac_prime hw1
        have hqd : q ∣ w := Nat.minFac_dvd w
        set e : ℕ := w.factorization q
        have he1 : 1 ≤ e :=
          Nat.succ_le_of_lt (Nat.Prime.factorization_pos_of_dvd hqp (Odd.pos hwo).ne' hqd)
        set w' : ℕ := w / q ^ e
        have hmw : q ^ e * w' = w := Nat.mul_div_cancel' (Nat.ordProj_dvd w q)
        have hcw : (q ^ e).Coprime w' :=
          (Nat.coprime_ordCompl hqp (Odd.pos hwo).ne').pow_left e
        have hw'o : Odd w' := Odd.of_dvd_nat hwo (Nat.div_dvd_of_dvd (Nat.ordProj_dvd w q))
        have hw'lt : w' < w :=
          Nat.div_lt_self (Odd.pos hwo) (one_lt_pow₀ hqp.one_lt (by omega))
        have hpf : w.primeFactors.card = w'.primeFactors.card + 1 := by
          have hpfeq : w.primeFactors = insert q w'.primeFactors := by
            rw [← hmw, hcw.primeFactors_mul, Nat.primeFactors_prime_pow (by omega : _ ≠ 0) hqp]
            simp
          have hqnot : q ∉ w'.primeFactors := fun hm ↦
            hqp.not_dvd_one ((Nat.coprime_ordCompl hqp (Odd.pos hwo).ne').gcd_eq_one ▸
              Nat.dvd_gcd (dvd_refl q) (Nat.dvd_of_mem_primeFactors hm))
          rw [hpfeq, Finset.card_insert_of_notMem hqnot]
        have hqe : q ^ e ≤ 2 * Nat.totient (q ^ e) := by
          rw [Nat.totient_prime_pow hqp he1]
          have hq2 : q ≤ 2 * (q - 1) := by have := hqp.two_le; omega
          calc
            q ^ e = q * q ^ (e - 1) := by rw [← pow_succ', show e - 1 + 1 = e by omega]
            _ ≤ 2 * (q - 1) * q ^ (e - 1) := Nat.mul_le_mul_right _ hq2
            _ = 2 * (q ^ (e - 1) * (q - 1)) := by ring
        calc
          w = q ^ e * w' := hmw.symm
          _ ≤ (2 * Nat.totient (q ^ e)) * (2 ^ w'.primeFactors.card * Nat.totient w') :=
            Nat.mul_le_mul hqe (ih w' hw'lt hw'o)
          _ = 2 ^ w.primeFactors.card * Nat.totient w := by
            rw [hpf, pow_succ, ← hmw, Nat.totient_mul hcw]
            ring
  have hzsub : z.primeFactors ⊆ y.primeFactors.filter Odd := by
    intro q hq
    rcases Nat.mem_primeFactors.mp hq with ⟨hqp, hqdz, _⟩
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr
        ⟨hqp, hqdz.trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd y 2)), hy.ne'⟩,
       Odd.of_dvd_nat hzo hqdz⟩
  have hcz : z.primeFactors.card + 1 ≤ B :=
    (Nat.add_le_add_right (Finset.card_le_card hzsub) 1).trans hcard
  calc
    y = 2 ^ ε * z := hmul.symm
    _ ≤ (2 * Nat.totient (2 ^ ε)) * (2 ^ z.primeFactors.card * Nat.totient z) :=
      Nat.mul_le_mul h2 (hodd_le z hzo)
    _ = 2 ^ (z.primeFactors.card + 1) * Nat.totient y := by
      rw [pow_succ, ← hmul, Nat.totient_mul hcop]
      ring
    _ ≤ 2 ^ B * Nat.totient y :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hcz)

private lemma totient_odd_bound {z : ℕ} (hzo : Odd z) {Q R : ℕ}
    (hall : ∀ q ∈ z.primeFactors, q ≤ Q ∧ q ^ (z.factorization q - 1) ≤ R) :
    Nat.totient z ≤ (Q * R) ^ z.primeFactors.card := by
  induction z using Nat.strong_induction_on with
  | h z ih =>
    by_cases hz1 : z = 1
    · subst hz1; simp
    · set q : ℕ := z.minFac
      have hqp : q.Prime := Nat.minFac_prime hz1
      have hqd : q ∣ z := Nat.minFac_dvd z
      set e : ℕ := z.factorization q
      have he1 : 1 ≤ e :=
        Nat.succ_le_of_lt (Nat.Prime.factorization_pos_of_dvd hqp (Odd.pos hzo).ne' hqd)
      set z' : ℕ := z / q ^ e
      have hmul : q ^ e * z' = z := Nat.mul_div_cancel' (Nat.ordProj_dvd z q)
      have hcop : (q ^ e).Coprime z' :=
        (Nat.coprime_ordCompl hqp (Odd.pos hzo).ne').pow_left e
      have hz'd : z' ∣ z := Nat.div_dvd_of_dvd (Nat.ordProj_dvd z q)
      have hz'o : Odd z' := Odd.of_dvd_nat hzo hz'd
      have hz'lt : z' < z :=
        Nat.div_lt_self (Odd.pos hzo) (one_lt_pow₀ hqp.one_lt (by omega))
      have hpf : z.primeFactors = insert q z'.primeFactors := by
        rw [← hmul, hcop.primeFactors_mul, Nat.primeFactors_prime_pow (by omega : _ ≠ 0) hqp]
        simp
      have hqnot : q ∉ z'.primeFactors := fun hm ↦
        hqp.not_dvd_one ((Nat.coprime_ordCompl hqp (Odd.pos hzo).ne').gcd_eq_one ▸
          Nat.dvd_gcd (dvd_refl q) (Nat.dvd_of_mem_primeFactors hm))
      have hqm : q ∈ z.primeFactors := by rw [hpf]; exact Finset.mem_insert_self q _
      obtain ⟨hqQ, hqR⟩ := hall q hqm
      have hall' : ∀ r ∈ z'.primeFactors, r ≤ Q ∧ r ^ (z'.factorization r - 1) ≤ R := by
        intro r hr
        have hrz : r ∈ z.primeFactors := by rw [hpf]; exact Finset.mem_insert_of_mem hr
        have hfr : z'.factorization r ≤ z.factorization r :=
          (Nat.factorization_le_iff_dvd (Odd.pos hz'o).ne' (Odd.pos hzo).ne').mpr hz'd r
        have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
        exact ⟨(hall r hrz).1,
          (Nat.pow_le_pow_right hrp.pos (by omega)).trans (hall r hrz).2⟩
      have hqe : Nat.totient (q ^ e) ≤ Q * R := by
        rw [Nat.totient_prime_pow hqp he1, mul_comm]
        exact Nat.mul_le_mul ((Nat.sub_le q 1).trans hqQ) hqR
      rw [hpf, Finset.card_insert_of_notMem hqnot, pow_succ']
      conv_lhs => rw [← hmul]
      rw [Nat.totient_mul hcop]
      exact Nat.mul_le_mul hqe (ih z' hz'lt hz'o hall')

private lemma two_pow_dvd_totient_odd {z : ℕ} (hzo : Odd z) :
    2 ^ z.primeFactors.card ∣ Nat.totient z := by
  induction z using Nat.strong_induction_on with
  | h z ih =>
    by_cases hz1 : z = 1
    · subst hz1; simp
    · set q : ℕ := z.minFac
      have hqp : q.Prime := Nat.minFac_prime hz1
      have hqd : q ∣ z := Nat.minFac_dvd z
      have hqo : Odd q := Odd.of_dvd_nat hzo hqd
      set e : ℕ := z.factorization q
      have he1 : 1 ≤ e :=
        Nat.succ_le_of_lt (Nat.Prime.factorization_pos_of_dvd hqp (Odd.pos hzo).ne' hqd)
      set z' : ℕ := z / q ^ e
      have hmul : q ^ e * z' = z := Nat.mul_div_cancel' (Nat.ordProj_dvd z q)
      have hcop : (q ^ e).Coprime z' :=
        (Nat.coprime_ordCompl hqp (Odd.pos hzo).ne').pow_left e
      have hz'o : Odd z' := Odd.of_dvd_nat hzo (Nat.div_dvd_of_dvd (Nat.ordProj_dvd z q))
      have hz'lt : z' < z :=
        Nat.div_lt_self (Odd.pos hzo) (one_lt_pow₀ hqp.one_lt (by omega))
      have hpf : z.primeFactors = insert q z'.primeFactors := by
        rw [← hmul, hcop.primeFactors_mul, Nat.primeFactors_prime_pow (by omega : _ ≠ 0) hqp]
        simp
      have hqnot : q ∉ z'.primeFactors := fun hm ↦
        hqp.not_dvd_one ((Nat.coprime_ordCompl hqp (Odd.pos hzo).ne').gcd_eq_one ▸
          Nat.dvd_gcd (dvd_refl q) (Nat.dvd_of_mem_primeFactors hm))
      have h2qe : 2 ∣ Nat.totient (q ^ e) := by
        rw [Nat.totient_prime_pow hqp he1]
        rcases hqo with ⟨m, hm⟩
        exact (show 2 ∣ q - 1 by omega).trans (dvd_mul_left _ _)
      rw [hpf, Finset.card_insert_of_notMem hqnot, pow_succ']
      conv_rhs => rw [← hmul]
      rw [Nat.totient_mul hcop]
      exact Nat.mul_dvd_mul h2qe (ih z' hz'lt hz'o)

private lemma exists_large_n_threshold (k M B Amax Smax : ℕ) (hk : 1 ≤ k) (hM : 1 ≤ M)
    (hB : 1 ≤ B) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      400 * B ≤ n ∧
      max Amax (max (2 * k + 1) (k * Smax + 1)) ≤ 2 ^ (n - 1) ∧
      2 * M ≤ 2 ^ n ∧
      n ^ 6 ≤ 2 ^ (n / (2 * B)) ∧
      2 ^ B * n ^ (6 * B) * 2 ^ (n / 2) < 2 ^ (n - 1) / k ∧
      2 ^ (7 * (n / (20 * B))) ≤ 2 ^ (n / (2 * B)) / (2 * M) ∧
      M * (2 * k * M * 2 ^ n) ^ 2 ≤ 2 ^ (4 * n) := by
  have hlin_lt_exp : ∀ a : ℕ, 1 ≤ a → ∀ n : ℕ, 16 * a ^ 2 ≤ n → n ≤ 2 ^ (n / a) := by
    intro a ha n hn
    set t : ℕ := n / a
    have ht_ge : 16 * a ≤ t :=
      (Nat.le_div_iff_mul_le ha).mpr (by nlinarith)
    have ht4 : 4 ≤ t := by nlinarith
    have hsq : t ^ 2 ≤ 2 ^ t := sq_le_two_pow ht4
    have hn_le : n ≤ t ^ 2 := by
      have h1 : n < a * (t + 1) := by
        have hda := Nat.div_add_mod n a
        have hmr := Nat.mod_lt n ha
        change a * t + n % a = n at hda
        nlinarith
      nlinarith
    exact hn_le.trans hsq
  set a₁ : ℕ := 24 * B
  have ha₁ : 1 ≤ a₁ := by omega
  set K₁ : ℕ := max Amax (max (2 * k + 1) (k * Smax + 1)) + 1
  set K₂ : ℕ := 4 * k * 2 ^ B + 1
  set K₃ : ℕ := 4 * k ^ 2 * M ^ 3 + 1
  set n₀ : ℕ := 16 * a₁ ^ 2 + 400 * B + K₁ + 4 * K₂ + K₃ + 40 * B * (2 * M + 4) + 100
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have hn_le_pow : n ≤ 2 ^ (n / a₁) := hlin_lt_exp a₁ ha₁ n (by omega)
  have h1 : 400 * B ≤ n := by omega
  have h2 : max Amax (max (2 * k + 1) (k * Smax + 1)) ≤ 2 ^ (n - 1) := by
    have hlt : n - 1 < 2 ^ (n - 1) := Nat.lt_two_pow_self
    omega
  have h3 : 2 * M ≤ 2 ^ n := by
    have hlt : n < 2 ^ n := Nat.lt_two_pow_self
    have h2Mn : 2 * M ≤ n := by
      have : 40 * 1 * (2 * M + 4) ≤ 40 * B * (2 * M + 4) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 40 hB)
      omega
    omega
  have h4 : n ^ 6 ≤ 2 ^ (n / (2 * B)) := by
    calc
      n ^ 6 ≤ (2 ^ (n / a₁)) ^ 6 := Nat.pow_le_pow_left hn_le_pow 6
      _ = 2 ^ (6 * (n / a₁)) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ (n / (2 * B)) := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        have hmul : 6 * (n / (24 * B)) * (2 * B) ≤ n := by
          have := Nat.div_mul_le_self n (24 * B)
          nlinarith
        exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul
  have h5 : 2 ^ B * n ^ (6 * B) * 2 ^ (n / 2) < 2 ^ (n - 1) / k := by
    have hn6B : n ^ (6 * B) ≤ 2 ^ (n / 4) := by
      calc
        n ^ (6 * B) ≤ (2 ^ (n / a₁)) ^ (6 * B) := Nat.pow_le_pow_left hn_le_pow (6 * B)
        _ = 2 ^ ((6 * B) * (n / a₁)) := by rw [← pow_mul, mul_comm]
        _ ≤ 2 ^ (n / 4) := by
          refine Nat.pow_le_pow_right (by norm_num) ?_
          have hd : (n / (24 * B)) * (24 * B) ≤ n := Nat.div_mul_le_self n (24 * B)
          exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by dsimp only [a₁]; nlinarith)
    have hk2B : 4 * k * 2 ^ B ≤ 2 ^ (n - 1 - (n / 2 + n / 4)) := by
      have hexp_ge : K₂ ≤ n - 1 - (n / 2 + n / 4) := by omega
      have hlt : K₂ < 2 ^ K₂ := Nat.lt_two_pow_self
      exact (show 4 * k * 2 ^ B ≤ 2 ^ K₂ by omega).trans
        (Nat.pow_le_pow_right (by norm_num) hexp_ge)
    have hprod : k * (2 ^ B * n ^ (6 * B) * 2 ^ (n / 2) + 1) ≤ 2 ^ (n - 1) := by
      have hpos : 1 ≤ 2 ^ B * 2 ^ (n / 4) * 2 ^ (n / 2) :=
        Nat.succ_le_of_lt (by positivity)
      calc
        k * (2 ^ B * n ^ (6 * B) * 2 ^ (n / 2) + 1)
            ≤ k * (2 ^ B * 2 ^ (n / 4) * 2 ^ (n / 2) + 2 ^ B * 2 ^ (n / 4) * 2 ^ (n / 2)) :=
          Nat.mul_le_mul_left k (Nat.add_le_add
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn6B)) hpos)
        _ ≤ (4 * k * 2 ^ B) * 2 ^ (n / 2 + n / 4) := by
          rw [pow_add]
          nlinarith
        _ ≤ 2 ^ (n - 1 - (n / 2 + n / 4)) * 2 ^ (n / 2 + n / 4) :=
          Nat.mul_le_mul_right _ hk2B
        _ = 2 ^ (n - 1) := by
          rw [← pow_add]
          congr 1
          omega
    have hlt' : 2 ^ B * n ^ (6 * B) * 2 ^ (n / 2) <
        2 ^ B * n ^ (6 * B) * 2 ^ (n / 2) + 1 := Nat.lt_succ_self _
    exact lt_of_lt_of_le hlt' ((Nat.le_div_iff_mul_le hk).mpr (by rwa [mul_comm]))
  have h6 : 2 ^ (7 * (n / (20 * B))) ≤ 2 ^ (n / (2 * B)) / (2 * M) := by
    refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
    have h2M : 2 * M ≤ 2 ^ (2 * M) := Nat.lt_two_pow_self.le
    calc
      2 ^ (7 * (n / (20 * B))) * (2 * M)
          ≤ 2 ^ (7 * (n / (20 * B))) * 2 ^ (2 * M) := Nat.mul_le_mul_left _ h2M
      _ = 2 ^ (7 * (n / (20 * B)) + 2 * M) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (n / (2 * B)) := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
        have hd : (n / (20 * B)) * (20 * B) ≤ n := Nat.div_mul_le_self n (20 * B)
        have hnb : 40 * B * (2 * M + 4) ≤ n := by omega
        nlinarith
  have h7 : M * (2 * k * M * 2 ^ n) ^ 2 ≤ 2 ^ (4 * n) := by
    have hK3_le : 4 * k ^ 2 * M ^ 3 ≤ 2 ^ (2 * n) := by
      have hlt : K₃ < 2 ^ K₃ := Nat.lt_two_pow_self
      have hKn : K₃ ≤ 2 * n := by omega
      exact (show 4 * k ^ 2 * M ^ 3 ≤ 2 ^ K₃ by omega).trans
        (Nat.pow_le_pow_right (by norm_num) hKn)
    calc
      M * (2 * k * M * 2 ^ n) ^ 2 = (4 * k ^ 2 * M ^ 3) * 2 ^ (2 * n) := by
        rw [mul_pow, ← pow_mul]
        ring
      _ ≤ 2 ^ (2 * n) * 2 ^ (2 * n) := Nat.mul_le_mul_right _ hK3_le
      _ = 2 ^ (4 * n) := by rw [← pow_add]; congr 1; omega
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

private def bad2Finset (k M n : ℕ) (F : Finset ℕ) : Finset ℕ :=
  F.biUnion (fun j ↦
    (Finset.Icc 3 (2 * M * 2 ^ n)).biUnion (fun q ↦
      ((Finset.Icc 2 (2 * n)).filter (fun e ↦ n ^ 6 < q ^ (e - 1))).biUnion (fun e ↦
        (Finset.Icc 1 ((2 * M * 2 ^ n) / q ^ e)).image
          (fun W ↦ k * ((q - 1) * q ^ (e - 1) * W / j) + 1))))

private def smoothYFinset (M B n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (2 ^ B * M * 2 ^ n)).filter (fun y ↦
    y.factorization 2 ≤ B + 1 ∧
    (y.primeFactors.filter Odd).card ≤ B - 1 ∧
    ∀ q ∈ y.primeFactors.filter Odd, q ≤ 2 ^ (2 * n) ∧ y.factorization q ≤ 2 * n)

private def smoothUFinset (M B n : ℕ) : Finset ℕ :=
  ((smoothYFinset M B n).image Nat.totient).filter (fun U ↦ 2 ≤ U ∧ Even U)

private def bad3Slice (k M B n j U : ℕ) : Finset ℕ :=
  let u := U / 2
  let g := Nat.gcd j u
  let j' := j / g
  let u' := u / g
  let d := j' / 2
  let A := k * u'
  if 1 ≤ d ∧ d ≠ A ∧ 2 ^ (n / (2 * B)) / (2 * M) ≤ 2 ^ n / (2 * A) then
    ((Finset.Icc 1 (2 ^ n / (2 * A))).filter
      (fun w ↦ (2 * d * w + 1).Prime ∧ (2 * A * w + 1).Prime)).image
      (fun w ↦ 2 * A * w + 1)
  else ∅

private def bad3Finset (k M B n : ℕ) (F : Finset ℕ) : Finset ℕ :=
  F.biUnion (fun j ↦ (smoothUFinset M B n).biUnion (fun U ↦ bad3Slice k M B n j U))

private lemma bad2Finset_card_le {k M n : ℕ} {F : Finset ℕ}
    (hFM : F.card ≤ M) (hn : 2 ≤ n) :
    ((bad2Finset k M n F).card : ℝ) ≤ 8 * (M : ℝ) ^ 2 * (2 : ℝ) ^ n / (n : ℝ) ^ 2 := by
  have hcard_nat : (bad2Finset k M n F).card ≤
      F.card * ∑ q ∈ Finset.Icc 3 (2 * M * 2 ^ n),
        ∑ e ∈ (Finset.Icc 2 (2 * n)).filter (fun e ↦ n ^ 6 < q ^ (e - 1)),
          (2 * M * 2 ^ n) / q ^ e := by
    unfold bad2Finset
    calc
      _ ≤ ∑ _j ∈ F, ∑ q ∈ Finset.Icc 3 (2 * M * 2 ^ n),
            ∑ e ∈ (Finset.Icc 2 (2 * n)).filter (fun e ↦ n ^ 6 < q ^ (e - 1)),
              (2 * M * 2 ^ n) / q ^ e := by
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ ?_)
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ ?_)
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ ?_)
        exact Finset.card_image_le.trans (by simp)
      _ = _ := by simp
  have hF_card : (F.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hFM
  calc
    ((bad2Finset k M n F).card : ℝ)
        ≤ (F.card : ℝ) * ∑ q ∈ Finset.Icc 3 (2 * M * 2 ^ n),
            ∑ e ∈ (Finset.Icc 2 (2 * n)).filter (fun e ↦ n ^ 6 < q ^ (e - 1)),
              (((2 * M * 2 ^ n) / q ^ e : ℕ) : ℝ) := by exact_mod_cast hcard_nat
    _ ≤ (M : ℝ) * ((2 * (M : ℝ) * (2 : ℝ) ^ n) *
          ∑ q ∈ Finset.Icc 3 (2 * M * 2 ^ n),
            ∑ e ∈ (Finset.Icc 2 (2 * n)).filter (fun e ↦ n ^ 6 < q ^ (e - 1)),
              (1 : ℝ) / (q : ℝ) ^ e) := by
      refine mul_le_mul hF_card ?_ (by positivity) (Nat.cast_nonneg M)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ ↦ ?_
      have hd : (((2 * M * 2 ^ n) / q ^ e : ℕ) : ℝ) ≤
          (2 * (M : ℝ) * (2 : ℝ) ^ n) / (q : ℝ) ^ e := by
        simpa [mul_assoc] using Nat.cast_div_le (α := ℝ) (m := 2 * M * 2 ^ n) (n := q ^ e)
      rwa [mul_one_div]
    _ ≤ (M : ℝ) * ((2 * (M : ℝ) * (2 : ℝ) ^ n) * (4 / (n : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (high_prime_power_sum_le hn) (by positivity))
        (Nat.cast_nonneg M)
    _ = 8 * (M : ℝ) ^ 2 * (2 : ℝ) ^ n / (n : ℝ) ^ 2 := by ring

private lemma bad3Slice_card_le {k M B n j U : ℕ} (hk : 0 < k) (hM1 : 1 ≤ M) (hB1 : 1 ≤ B)
    (hn_ge : 400 * B ≤ n)
    (hS_ge : 2 ^ (7 * (n / (20 * B))) ≤ 2 ^ (n / (2 * B)) / (2 * M))
    (hΔ_bnd : M * (2 * k * M * 2 ^ n) ^ 2 ≤ 2 ^ (4 * n))
    (hj1 : 1 ≤ j) (hjM : j ≤ M) (hU2 : 2 ≤ U) (hUev : Even U) :
    ((bad3Slice k M B n j U).card : ℝ) ≤
      ((1154 * Real.exp 26) * ((M : ℝ) * (21 * (B : ℝ)) ^ 2) *
        (2 : ℝ) ^ n * (Real.log (n : ℝ) + 2) ^ 8 / (n : ℝ) ^ 2) * ((1 : ℝ) / (U : ℝ)) := by
  have hn3 : 3 ≤ n := by omega
  set m : ℕ := n / (20 * B)
  have hm4 : 4 ≤ m := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hm_lb : (n : ℝ) / (21 * (B : ℝ)) ≤ (m : ℝ) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 21 * (B : ℝ))]
    have hnat : n ≤ m * (21 * B) := by
      have hda := Nat.div_add_mod n (20 * B)
      have hmr := Nat.mod_lt n (show 0 < 20 * B by omega)
      change (20 * B) * m + n % (20 * B) = n at hda
      have hm20 : 20 ≤ m := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have h20B : 20 * B ≤ m * B := by simpa [mul_comm] using Nat.mul_le_mul_right B hm20
      linarith [show 20 * B * m = 20 * (m * B) by ring,
        show m * (21 * B) = 21 * (m * B) by ring]
    exact_mod_cast hnat
  unfold bad3Slice
  set u : ℕ := U / 2
  have hU2u : U = 2 * u := by rcases hUev with ⟨r, hr⟩; omega
  have hu1 : 1 ≤ u := by omega
  set g : ℕ := Nat.gcd j u
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left u hj1
  set j' : ℕ := j / g
  set u' : ℕ := u / g
  set d : ℕ := j' / 2
  set A : ℕ := k * u'
  have hu'1 : 1 ≤ u' := Nat.div_pos (Nat.le_of_dvd hu1 (Nat.gcd_dvd_right j u)) hg_pos
  have hA1 : 1 ≤ A := Nat.mul_pos hk hu'1
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  change ((if 1 ≤ d ∧ d ≠ A ∧ 2 ^ (n / (2 * B)) / (2 * M) ≤ 2 ^ n / (2 * A) then
      ((Finset.Icc 1 (2 ^ n / (2 * A))).filter
        (fun w ↦ (2 * d * w + 1).Prime ∧ (2 * A * w + 1).Prime)).image
        (fun w ↦ 2 * A * w + 1)
    else ∅).card : ℝ) ≤ _
  by_cases hcond : 1 ≤ d ∧ d ≠ A ∧ 2 ^ (n / (2 * B)) / (2 * M) ≤ 2 ^ n / (2 * A)
  · rw [if_pos hcond]
    set S : ℕ := 2 ^ n / (2 * A)
    have hSm : 2 ^ (7 * m) ≤ S := hS_ge.trans hcond.2.2
    have hdM : d ≤ M := (Nat.div_le_self j' 2).trans ((Nat.div_le_self j g).trans hjM)
    have hA_le : A ≤ 2 * k * M * 2 ^ n := by
      have hS1 : 1 ≤ S := (Nat.one_le_pow _ 2 zero_lt_two).trans hSm
      have h2A : 2 * A ≤ 2 ^ n :=
        (Nat.le_mul_of_pos_right (2 * A) hS1).trans (Nat.mul_div_le (2 ^ n) (2 * A))
      nlinarith [Nat.mul_pos hk hM1]
    have hmax_le : max d A ≤ 2 * k * M * 2 ^ n :=
      max_le (by nlinarith [Nat.mul_pos (show 0 < 2 * k by omega) (pow_pos zero_lt_two n)]) hA_le
    have hΔ : d * A * (max d A - min d A) ≤ 2 ^ (4 * n) := by
      calc
        d * A * (max d A - min d A) ≤ d * A * max d A :=
          Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ ≤ M * (2 * k * M * 2 ^ n) * (2 * k * M * 2 ^ n) :=
          Nat.mul_le_mul (Nat.mul_le_mul hdM hA_le) hmax_le
        _ = M * (2 * k * M * 2 ^ n) ^ 2 := by ring
        _ ≤ 2 ^ (4 * n) := hΔ_bnd
    have hsieve := selberg_two_primes_bound hcond.1 hA1 hcond.2.1 hm4 hn3 hSm hΔ
    have hS_real : (S : ℝ) ≤ (M : ℝ) * (2 : ℝ) ^ n * ((1 : ℝ) / (U : ℝ)) := by
      have h1 : (S : ℝ) ≤ (2 : ℝ) ^ n / (2 * (A : ℝ)) := by
        simpa using Nat.cast_div_le (α := ℝ) (m := 2 ^ n) (n := 2 * A)
      have hU_le_2MA : (U : ℝ) ≤ 2 * (M : ℝ) * (A : ℝ) := by
        have hgM : g ≤ M := (Nat.le_of_dvd hj1 (Nat.gcd_dvd_left j u)).trans hjM
        have hnat : U ≤ 2 * M * A := calc
          U = 2 * (g * u') := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right j u), hU2u]
          _ ≤ 2 * (M * (k * u')) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul hgM (Nat.le_mul_of_pos_left u' hk))
          _ = 2 * M * A := by ring
        exact_mod_cast hnat
      have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (show 0 < U by omega)
      have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA1
      refine h1.trans ?_
      rw [mul_one_div, div_le_div_iff₀ (by positivity) hU_pos]
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
    have hinv_m : 1 / (m : ℝ) ^ 2 ≤ (21 * (B : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hB_pos : (0 : ℝ) < 21 * (B : ℝ) := by positivity
      have hsq := pow_le_pow_left₀ (by positivity) hm_lb 2
      rw [div_pow] at hsq
      rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hn_pos), one_mul]
      rw [mul_comm]
      exact (div_le_iff₀ (sq_pos_of_pos hB_pos)).mp hsq
    have himg : ((((Finset.Icc 1 S).filter
        (fun w ↦ (2 * d * w + 1).Prime ∧ (2 * A * w + 1).Prime)).image
        (fun w ↦ 2 * A * w + 1)).card : ℝ) ≤
        (((Finset.Icc 1 S).filter
          (fun w ↦ (2 * d * w + 1).Prime ∧ (2 * A * w + 1).Prime)).card : ℝ) := by
      exact_mod_cast Finset.card_image_le
    calc
      ((((Finset.Icc 1 S).filter _).image _).card : ℝ)
          ≤ (1154 * Real.exp 26) * (Real.log (n : ℝ) + 2) ^ 8 *
              (S : ℝ) * (1 / (m : ℝ) ^ 2) := by
        have h := himg.trans hsieve
        linarith [show (1154 * Real.exp 26) * (S : ℝ) * (Real.log (n : ℝ) + 2) ^ 8 /
            (m : ℝ) ^ 2 = (1154 * Real.exp 26) * (Real.log (n : ℝ) + 2) ^ 8 *
            (S : ℝ) * (1 / (m : ℝ) ^ 2) by ring]
      _ ≤ (1154 * Real.exp 26) * (Real.log (n : ℝ) + 2) ^ 8 *
            ((M : ℝ) * (2 : ℝ) ^ n * ((1 : ℝ) / (U : ℝ))) *
            ((21 * (B : ℝ)) ^ 2 / (n : ℝ) ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hS_real (by positivity))
          hinv_m (by positivity) (by positivity)
      _ = ((1154 * Real.exp 26) * ((M : ℝ) * (21 * (B : ℝ)) ^ 2) *
            (2 : ℝ) ^ n * (Real.log (n : ℝ) + 2) ^ 8 / (n : ℝ) ^ 2) *
            ((1 : ℝ) / (U : ℝ)) := by ring
  · rw [if_neg hcond, Finset.card_empty, Nat.cast_zero]
    positivity

private lemma bad3Finset_card_le {k M B n : ℕ} {F : Finset ℕ}
    (hk : 0 < k) (hM1 : 1 ≤ M) (hB1 : 1 ≤ B) (hn_ge : 400 * B ≤ n)
    (hS_ge : 2 ^ (7 * (n / (20 * B))) ≤ 2 ^ (n / (2 * B)) / (2 * M))
    (hΔ_bnd : M * (2 * k * M * 2 ^ n) ^ 2 ≤ 2 ^ (4 * n))
    (hF : ∀ j ∈ F, 1 ≤ j ∧ j ≤ M) (hFM : F.card ≤ M) :
    ((bad3Finset k M B n F).card : ℝ) ≤
      (1154 * Real.exp 26) * ((M : ℝ) ^ 2 * (21 * (B : ℝ)) ^ 2) *
        (((B : ℝ) + 2) * 56 ^ B) *
        (2 : ℝ) ^ n * (Real.log (n : ℝ) + 2) ^ (B + 8) / (n : ℝ) ^ 2 := by
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  set K₀ : ℝ := (1154 * Real.exp 26) * ((M : ℝ) * (21 * (B : ℝ)) ^ 2) *
    (2 : ℝ) ^ n * (Real.log (n : ℝ) + 2) ^ 8 / (n : ℝ) ^ 2
  have hK₀_nn : 0 ≤ K₀ := by positivity
  have hnat : (bad3Finset k M B n F).card ≤
      ∑ j ∈ F, ∑ U ∈ smoothUFinset M B n, (bad3Slice k M B n j U).card :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le)
  have hUsum : ∑ U ∈ smoothUFinset M B n, (1 : ℝ) / (U : ℝ) ≤
      ((B : ℝ) + 2) * (56 * (Real.log (n : ℝ) + 2)) ^ B := by
    calc
      ∑ U ∈ smoothUFinset M B n, (1 : ℝ) / (U : ℝ)
          ≤ ∑ U ∈ (smoothYFinset M B n).image Nat.totient, (1 : ℝ) / (U : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
      _ ≤ ∑ y ∈ smoothYFinset M B n, (1 : ℝ) / (Nat.totient y : ℝ) :=
        Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity
      _ ≤ ((B : ℝ) + 2) * (56 * (Real.log (n : ℝ) + 2)) ^ B :=
        sum_inv_totient_smooth_le hB1 (by omega)
  have hF_card : (F.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hFM
  calc
    ((bad3Finset k M B n F).card : ℝ)
        ≤ ∑ j ∈ F, ∑ U ∈ smoothUFinset M B n, ((bad3Slice k M B n j U).card : ℝ) := by
      exact_mod_cast hnat
    _ ≤ ∑ _j ∈ F, ∑ U ∈ smoothUFinset M B n, K₀ * ((1 : ℝ) / (U : ℝ)) := by
      refine Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun U hU ↦ ?_
      rcases Finset.mem_filter.mp hU with ⟨_, hU2, hUev⟩
      exact bad3Slice_card_le hk hM1 hB1 hn_ge hS_ge hΔ_bnd (hF j hj).1 (hF j hj).2 hU2 hUev
    _ = (F.card : ℝ) * (K₀ * ∑ U ∈ smoothUFinset M B n, (1 : ℝ) / (U : ℝ)) := by
      simp_rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ (M : ℝ) * (K₀ * (((B : ℝ) + 2) * (56 * (Real.log (n : ℝ) + 2)) ^ B)) :=
      mul_le_mul hF_card (mul_le_mul_of_nonneg_left hUsum hK₀_nn)
        (by positivity) (Nat.cast_nonneg M)
    _ = (1154 * Real.exp 26) * ((M : ℝ) ^ 2 * (21 * (B : ℝ)) ^ 2) *
          (((B : ℝ) + 2) * 56 ^ B) *
          (2 : ℝ) ^ n * (Real.log (n : ℝ) + 2) ^ (B + 8) / (n : ℝ) ^ 2 := by
      simp only [K₀]
      have hpow : (56 * (Real.log (n : ℝ) + 2)) ^ B =
          (56 : ℝ) ^ B * (Real.log (n : ℝ) + 2) ^ B := mul_pow _ _ B
      have hadd : (Real.log (n : ℝ) + 2) ^ (B + 8) =
          (Real.log (n : ℝ) + 2) ^ B * (Real.log (n : ℝ) + 2) ^ 8 := pow_add _ B 8
      rw [hpow, hadd]
      ring

private lemma summable_inv_ind_of_subtype {P : ℕ → Prop} [DecidablePred P]
    (h : Summable (fun x : {n : ℕ // P n} ↦ (1 : ℝ) / (x.1 : ℝ))) :
    Summable (fun n : ℕ ↦ if P n then (1 : ℝ) / (n : ℝ) else 0) := by
  refine summable_of_sum_range_le (fun n ↦ by split_ifs <;> positivity)
    (c := ∑' x : {n : ℕ // P n}, (1 : ℝ) / (x.1 : ℝ)) (fun R ↦ ?_)
  rw [← Finset.sum_filter]
  set S : Finset {n : ℕ // P n} := ((Finset.range R).filter P).attach.image
    (fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩)
  have hle : ∑ x ∈ S, (1 : ℝ) / (x.1 : ℝ) ≤ ∑' x : {n : ℕ // P n}, (1 : ℝ) / (x.1 : ℝ) :=
    h.sum_le_tsum S fun _ _ ↦ by positivity
  have heq : ∑ n ∈ (Finset.range R).filter P, (1 : ℝ) / (n : ℝ) =
      ∑ x ∈ S, (1 : ℝ) / (x.1 : ℝ) := by
    refine Finset.sum_bij (fun n hn ↦ ⟨n, (Finset.mem_filter.mp hn).2⟩) ?_ ?_ ?_ ?_
    · intro n hn
      exact Finset.mem_image.mpr ⟨⟨n, hn⟩, Finset.mem_attach _ _, rfl⟩
    · intro _ _ _ _ h'
      exact Subtype.mk.inj h'
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨⟨n, hn⟩, _, rfl⟩
      exact ⟨n, hn, rfl⟩
    · intro _ _
      rfl
  exact heq.trans_le hle

private lemma summable_inv_subtype_of_ind {P : ℕ → Prop} [DecidablePred P]
    (h : Summable (fun n : ℕ ↦ if P n then (1 : ℝ) / (n : ℝ) else 0)) :
    Summable (fun x : {n : ℕ // P n} ↦ (1 : ℝ) / (x.1 : ℝ)) := by
  have hsub : Summable (fun x : {n : ℕ // P n} ↦ if P x.1 then (1 : ℝ) / (x.1 : ℝ) else 0) :=
    h.comp_injective Subtype.val_injective
  exact hsub.congr fun x ↦ if_pos x.2

private lemma summable_inv_comp_sub {P Q : ℕ → Prop} (hPQ : ∀ n, P n → Q n)
    (hQ : Summable (fun x : {n : ℕ // Q n} ↦ (1 : ℝ) / (x.1 : ℝ))) :
    Summable (fun x : {n : ℕ // P n} ↦ (1 : ℝ) / (x.1 : ℝ)) := by
  classical
  refine summable_inv_subtype_of_ind ?_
  refine Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity) (fun n ↦ ?_)
    (summable_inv_ind_of_subtype hQ)
  by_cases hp : P n
  · rw [if_pos hp, if_pos (hPQ n hp)]
  · rw [if_neg hp]
    split_ifs <;> positivity

private lemma summable_inv_subtype_of_gt {P : ℕ → Prop} (K : ℕ)
    (h : Summable (fun x : {n : ℕ // P n ∧ K < n} ↦ (1 : ℝ) / (x.1 : ℝ))) :
    Summable (fun x : {n : ℕ // P n} ↦ (1 : ℝ) / (x.1 : ℝ)) := by
  classical
  have hgt := summable_inv_ind_of_subtype h
  have hle : Summable (fun n : ℕ ↦ if P n ∧ n ≤ K then (1 : ℝ) / (n : ℝ) else 0) := by
    refine summable_of_ne_finset_zero (s := Finset.range (K + 1)) fun n hn ↦ ?_
    have hnot : ¬ n ≤ K := by simp only [Finset.mem_range] at hn; omega
    exact if_neg fun hc ↦ hnot hc.2
  refine summable_inv_subtype_of_ind ((hgt.add hle).congr fun n ↦ ?_)
  by_cases hp : P n
  · by_cases hk : K < n
    · rw [if_pos ⟨hp, hk⟩, if_neg (fun hc ↦ not_le_of_gt hk hc.2), add_zero, if_pos hp]
    · rw [if_neg (fun hc ↦ hk hc.2), if_pos ⟨hp, le_of_not_gt hk⟩, zero_add, if_pos hp]
  · rw [if_neg (fun hc ↦ hp hc.1), if_neg (fun hc ↦ hp hc.1), add_zero, if_neg hp]

private lemma not_summable_inv_totientMultiplierSpectrum_mod_four {k M : ℕ}
    (hk : 0 < k) (hkM : k ≤ M) :
    ¬ Summable (fun N : {N : ℕ // HasTotientMultiplierSpectrum k M N ∧ N % 4 = 2} ↦
      (1 : ℝ) / (N.1 : ℝ)) := by
  have hM1 : 1 ≤ M := le_trans hk hkM
  classical
  -- Pre-select totient preimages for all `s ∈ [1, M]` that are totient values.
  set Ttot : Finset ℕ := (Finset.Icc 1 M).filter IsTotientValue
  have hpre : ∀ s : ℕ, ∃ a : ℕ, s ∈ Ttot → 1 ≤ a ∧ Nat.totient a = s := by
    intro s
    by_cases hs : s ∈ Ttot
    · obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hs).2
      have hm1 : 1 ≤ m := by
        rcases m with _ | m'
        · simp at hm
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1
          omega
        · omega
      exact ⟨m, fun _ ↦ ⟨hm1, hm⟩⟩
    · exact ⟨1, fun h ↦ absurd h hs⟩
  choose awit hawit using hpre
  set Amax : ℕ := Ttot.sup awit
  -- Forbidden multipliers `j ∈ [1, M]` and their odd-shifted quotients `c = j / 2^a`.
  set F : Finset ℕ := (Finset.Icc 1 M).filter (fun j ↦ ¬ (k ∣ j ∧ IsTotientValue (j / k)))
  set C : Finset ℕ := F.biUnion (fun j ↦
    ((Finset.range (M + 1)).filter (fun a ↦ 2 ^ a ∣ j)).image (fun a ↦ j / 2 ^ a))
  have hC_prop : ∀ c ∈ C, 1 ≤ c ∧ c ≤ M ∧ c ≠ k := by
    intro c hc
    rcases Finset.mem_biUnion.mp hc with ⟨j, hjF, hcj⟩
    rcases Finset.mem_image.mp hcj with ⟨a, ha, rfl⟩
    have hjI := Finset.mem_Icc.mp (Finset.mem_filter.mp hjF).1
    have hjnot := (Finset.mem_filter.mp hjF).2
    have h2ad : 2 ^ a ∣ j := (Finset.mem_filter.mp ha).2
    have hc1 : 1 ≤ j / 2 ^ a :=
      Nat.div_pos (Nat.le_of_dvd hjI.1 h2ad) (pow_pos zero_lt_two a)
    have hcM : j / 2 ^ a ≤ M := (Nat.div_le_self j _).trans hjI.2
    refine ⟨hc1, hcM, fun heq ↦ hjnot ?_⟩
    have hj_eq : j = 2 ^ a * k := by rw [← heq, Nat.mul_div_cancel' h2ad]
    refine ⟨⟨2 ^ a, by rw [hj_eq, mul_comm]⟩, 2 ^ (a + 1), ?_⟩
    rw [hj_eq, Nat.mul_div_cancel _ hk,
      Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos a)]
    simp
  obtain ⟨D, p₀, Smax, hD1, h4kD, hp₀_cop, hp₀_mod, hC_crt⟩ :=
    exists_crt_progression hk C hC_prop
  set B : ℕ := Nat.log 2 M + 1
  have hB1 : 1 ≤ B := by omega
  have h2B_gt : 2 * M < 2 ^ (B + 1) := by
    have hlt : M < 2 ^ B := Nat.lt_pow_succ_log_self Nat.one_lt_two M
    rw [pow_succ']
    omega
  obtain ⟨n₀, hn₀⟩ := exists_large_n_threshold k M B Amax Smax hk hM1 hB1
  set isSpec : ℕ → Prop := fun N ↦ HasTotientMultiplierSpectrum k M N ∧ N % 4 = 2
  set isBad : ℕ → Prop := fun p ↦ p.Prime ∧ p ≡ p₀ [MOD D] ∧ ¬ isSpec ((p - 1) / k)
  -- Constant for the dyadic upper bound on bad primes.
  set Cconst : ℝ := 8 * (M : ℝ) ^ 2 +
    (1154 * Real.exp 26) * ((M : ℝ) ^ 2 * (21 * (B : ℝ)) ^ 2) *
      (((B : ℝ) + 2) * 56 ^ B)
  have hdyadic : ∀ n : ℕ, n₀ ≤ n →
      (((Finset.Ioc (2 ^ (n - 1)) (2 ^ n)).filter isBad).card : ℝ) ≤
        Cconst * (2 : ℝ) ^ n * (Real.log (n : ℝ) + 2) ^ (B + 8) / (n : ℝ) ^ 2 := by
    intro n hn
    obtain ⟨hn_ge, hlo_bnd, h2M_pow, hn6_pow, hsmooth_lt, hS_ge, hΔ_bnd⟩ := hn₀ n hn
    have hn3 : 3 ≤ n := by omega
    set Badn : Finset ℕ := (Finset.Ioc (2 ^ (n - 1)) (2 ^ n)).filter isBad
    have _ := hn3
    let Bad2 : Finset ℕ := bad2Finset k M n F
    let Yset : Finset ℕ := smoothYFinset M B n
    let Uset : Finset ℕ := smoothUFinset M B n
    let Bad3 : Finset ℕ := bad3Finset k M B n F
    have hBad_cov : Badn ⊆ Bad2 ∪ Bad3 := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpI, hpp, hpmod, hnotspec⟩
      rcases Finset.mem_Ioc.mp hpI with ⟨hplo, hphi⟩
      have hp_gt_max : max Amax (max (2 * k + 1) (k * Smax + 1)) < p :=
        lt_of_le_of_lt hlo_bnd hplo
      have hp_gtA : Amax < p := lt_of_le_of_lt (le_max_left _ _) hp_gt_max
      have hp_gt2k : 2 * k + 1 < p :=
        lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hp_gt_max
      have hp_gtS : k * Smax + 1 < p :=
        lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hp_gt_max
      have hp_mod4k : p ≡ 2 * k + 1 [MOD 4 * k] :=
        (hpmod.of_dvd h4kD).trans hp₀_mod
      have h4k_dvd : 4 * k ∣ p - (2 * k + 1) := by
        have hm : p % (4 * k) = (2 * k + 1) % (4 * k) := hp_mod4k
        have hlt : 2 * k + 1 < 4 * k := by omega
        rw [Nat.mod_eq_of_lt hlt] at hm
        refine ⟨p / (4 * k), ?_⟩
        have hda := Nat.div_add_mod p (4 * k)
        omega
      obtain ⟨t, ht⟩ := h4k_dvd
      set M₀ : ℕ := 2 * t + 1
      have hM₀_odd : Odd M₀ := ⟨t, by simp [M₀]⟩
      have ht_pos : 1 ≤ t := by
        rcases t with _ | t'
        · simp only [mul_zero] at ht; omega
        · omega
      have hM₀_gt1 : 1 < M₀ := by omega
      have hp1_eq : p - 1 = 2 * k * M₀ := by
        have hpe : p = 4 * k * t + (2 * k + 1) := by omega
        have halg : 4 * k * t + 2 * k = 2 * k * M₀ := by simp only [M₀]; ring
        omega
      set N : ℕ := (p - 1) / k
      have hN_eq : N = 2 * M₀ := by
        simp only [N, hp1_eq, show 2 * k * M₀ = k * (2 * M₀) by ring,
          Nat.mul_div_cancel_left _ hk]
      have hN_mod4 : N % 4 = 2 := by simp only [hN_eq, M₀]; omega
      have hN_pos : 0 < N := by omega
      have hN_even : Even N := ⟨M₀, by rw [hN_eq]; ring⟩
      -- Since `¬ isSpec N`, some `j ∈ F` has `IsTotientValue (j * N)`.
      have hex_bad_j : ∃ j ∈ F, IsTotientValue (j * N) := by
        by_contra hno
        refine hnotspec ⟨⟨hN_pos, hN_even, fun j hj1 hjM ↦ ?_⟩, hN_mod4⟩
        constructor
        · intro hjtot
          by_contra hnk
          have hjF : j ∈ F :=
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hjM⟩, hnk⟩
          exact hno ⟨j, hjF, hjtot⟩
        · rintro ⟨hkj, hstot⟩
          set s : ℕ := j / k
          have hs1 : 1 ≤ s := Nat.div_pos (Nat.le_of_dvd hj1 hkj) hk
          have hsM : s ≤ M := (Nat.div_le_self j k).trans hjM
          have hsT : s ∈ Ttot :=
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs1, hsM⟩, hstot⟩
          obtain ⟨ha1, haphi⟩ := hawit s hsT
          have ha_lt_p : awit s < p := lt_of_le_of_lt (Finset.le_sup hsT) hp_gtA
          have hcop_ap : (awit s).Coprime p :=
            (hpp.coprime_iff_not_dvd.mpr fun hd ↦
              not_lt_of_ge (Nat.le_of_dvd ha1 hd) ha_lt_p).symm
          refine ⟨awit s * p, ?_⟩
          rw [Nat.totient_mul hcop_ap, haphi, Nat.totient_prime hpp, hp1_eq, hN_eq]
          have hjs : s * k = j := Nat.div_mul_cancel hkj
          calc
            s * (2 * k * M₀) = (s * k) * (2 * M₀) := by ring
            _ = j * (2 * M₀) := by rw [hjs]
      obtain ⟨j, hjF, x, hxphi⟩ := hex_bad_j
      have hjI := Finset.mem_Icc.mp (Finset.mem_filter.mp hjF).1
      have hjnot := (Finset.mem_filter.mp hjF).2
      rw [hN_eq, show j * (2 * M₀) = 2 * j * M₀ by ring] at hxphi
      have hx_pos : 0 < x := by
        rcases x with _ | x'
        · simp at hxphi; omega
        · omega
      set ε : ℕ := x.factorization 2
      set xodd : ℕ := x / 2 ^ ε
      have hx_mul : 2 ^ ε * xodd = x := Nat.mul_div_cancel' (Nat.ordProj_dvd x 2)
      have hx_cop : (2 ^ ε).Coprime xodd :=
        (Nat.coprime_ordCompl Nat.prime_two hx_pos.ne').pow_left ε
      have hxodd_odd : Odd xodd := Nat.not_even_iff_odd.mp fun hev ↦
        Nat.prime_two.not_dvd_one ((Nat.coprime_ordCompl Nat.prime_two hx_pos.ne').gcd_eq_one ▸
          Nat.dvd_gcd (dvd_refl 2) (even_iff_two_dvd.mp hev))
      have hphi_split : Nat.totient (2 ^ ε) * Nat.totient xodd = 2 * j * M₀ := by
        rw [← Nat.totient_mul hx_cop, hx_mul, hxphi]
      have h2pow_le_B : ∀ t : ℕ, 2 ^ t ∣ 2 * j * M₀ → t ≤ B := by
        intro t htd
        have hcop_M : (2 ^ t).Coprime M₀ :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr fun hd ↦
            Nat.not_even_iff_odd.mpr hM₀_odd (even_iff_two_dvd.mpr hd)).pow_left t
        have hd2j : 2 ^ t ∣ 2 * j := hcop_M.dvd_of_dvd_mul_right htd
        have hle : 2 ^ t ≤ 2 * M :=
          (Nat.le_of_dvd (by omega) hd2j).trans (by omega)
        by_contra hgt
        have hge : 2 ^ (B + 1) ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      set S : Finset ℕ := xodd.primeFactors
      have hScard_le : S.card ≤ B :=
        h2pow_le_B S.card ((two_pow_dvd_totient_odd hxodd_odd).trans
          ⟨Nat.totient (2 ^ ε), by rw [← hphi_split, mul_comm]⟩)
      have hε_le : ε ≤ B + 1 := by
        rcases ε with _ | e
        · omega
        · have hd : 2 ^ e ∣ 2 * j * M₀ := by
            have h1 : Nat.totient (2 ^ (e + 1)) = 2 ^ e := by
              rw [Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos e)]
              simp
            exact ⟨Nat.totient xodd, by rw [← hphi_split, h1]⟩
          have := h2pow_le_B e hd
          omega
      have hS_nonempty : S.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hxodd1 : xodd = 1 := by
          by_contra hne
          obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hne
          have hmem : q ∈ S :=
            Nat.mem_primeFactors.mpr ⟨hqp, hqd, (Odd.pos hxodd_odd).ne'⟩
          rw [hemp] at hmem
          exact Finset.notMem_empty q hmem
        rw [hxodd1, Nat.totient_one, mul_one] at hphi_split
        have hM_dvd : M₀ ∣ 2 ^ ε := by
          rcases ε with _ | e
          · simp only [pow_zero, Nat.totient_one] at hphi_split
            exact ⟨2 * j, by rw [pow_zero, hphi_split, mul_comm]⟩
          · rw [Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos e)] at hphi_split
            have h2e : 2 * j * M₀ = 2 ^ e := by simpa using hphi_split.symm
            have hd1 : M₀ ∣ 2 ^ e := ⟨2 * j, by rw [← h2e, mul_comm]⟩
            exact hd1.trans (Nat.pow_dvd_pow 2 (Nat.le_succ e))
        obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd (show M₀ ≠ 1 by omega)
        have hq2 : q = 2 :=
          (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp (hqp.dvd_of_dvd_pow (hqd.trans hM_dvd))
        exact Nat.not_even_iff_odd.mpr hM₀_odd (even_iff_two_dvd.mpr (hq2 ▸ hqd))
      have h2jM_le : 2 * j * M₀ ≤ M * 2 ^ n := by
        have h2M₀ : 2 * M₀ ≤ 2 ^ n := by
          have h1 : 2 * M₀ ≤ k * (2 * M₀) := Nat.le_mul_of_pos_left _ hk
          have h2 : k * (2 * M₀) = p - 1 := by rw [hp1_eq]; ring
          omega
        calc
          2 * j * M₀ = j * (2 * M₀) := by ring
          _ ≤ M * 2 ^ n := Nat.mul_le_mul hjI.2 h2M₀
      -- Case split on whether some `q ∈ S` has `n ^ 6 < q ^ (e_q - 1)`.
      by_cases hcase2 : ∃ q ∈ S, 2 ≤ xodd.factorization q ∧ n ^ 6 < q ^ (xodd.factorization q - 1)
      · -- Case 2: falls in `Bad2`.
        refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, hjF, ?_⟩)
        obtain ⟨q, hqS, he2, hqgt⟩ := hcase2
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqS
        have hqd : q ∣ xodd := Nat.dvd_of_mem_primeFactors hqS
        have hqo : Odd q := Odd.of_dvd_nat hxodd_odd hqd
        have hq3 : 3 ≤ q := by
          have := hqp.two_le
          have hne2 : q ≠ 2 := fun h ↦ Nat.not_even_iff_odd.mpr (h ▸ hqo) even_two
          omega
        set e : ℕ := xodd.factorization q
        have hphi_qe_dvd : (q - 1) * q ^ (e - 1) ∣ 2 * j * M₀ := by
          have hcop' : (q ^ e).Coprime (xodd / q ^ e) :=
            (Nat.coprime_ordCompl hqp (Odd.pos hxodd_odd).ne').pow_left e
          have hm' : q ^ e * (xodd / q ^ e) = xodd :=
            Nat.mul_div_cancel' (Nat.ordProj_dvd xodd q)
          have hd1 : Nat.totient (q ^ e) ∣ Nat.totient xodd :=
            ⟨Nat.totient (xodd / q ^ e), by rw [← Nat.totient_mul hcop', hm']⟩
          rw [Nat.totient_prime_pow hqp (by omega), mul_comm] at hd1
          exact hd1.trans ⟨Nat.totient (2 ^ ε), by rw [← hphi_split, mul_comm]⟩
        obtain ⟨W, hW⟩ := hphi_qe_dvd
        have hW1 : 1 ≤ W := by
          rcases W with _ | W'
          · simp at hW; omega
          · omega
        have hqe_le : q ^ e * W ≤ 2 * M * 2 ^ n := by
          have hq_le : q ≤ 2 * (q - 1) := by omega
          calc
            q ^ e * W = q * q ^ (e - 1) * W := by
              rw [← pow_succ', show e - 1 + 1 = e by omega]
            _ ≤ 2 * (q - 1) * q ^ (e - 1) * W :=
              Nat.mul_le_mul_right W (Nat.mul_le_mul_right _ hq_le)
            _ = 2 * ((q - 1) * q ^ (e - 1) * W) := by ring
            _ = 2 * (2 * j * M₀) := by rw [← hW]
            _ ≤ 2 * (M * 2 ^ n) := Nat.mul_le_mul_left 2 h2jM_le
            _ = 2 * M * 2 ^ n := by ring
        have hq_hi : q ≤ 2 * M * 2 ^ n :=
          (Nat.le_self_pow (by omega) q).trans ((Nat.le_mul_of_pos_right _ hW1).trans hqe_le)
        have he_hi : e ≤ 2 * n := by
          have h2e : 2 ^ e ≤ 2 ^ (2 * n) :=
            (Nat.pow_le_pow_left hqp.two_le e).trans
              (((Nat.le_mul_of_pos_right _ hW1).trans hqe_le).trans
                (by rw [pow_mul', sq]; exact Nat.mul_le_mul_right _ h2M_pow))
          exact (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp h2e
        have hW_hi : W ≤ (2 * M * 2 ^ n) / q ^ e :=
          (Nat.le_div_iff_mul_le (pow_pos hqp.pos e)).mpr (by rwa [mul_comm])
        refine Finset.mem_biUnion.mpr ⟨q, Finset.mem_Icc.mpr ⟨hq3, hq_hi⟩,
          Finset.mem_biUnion.mpr ⟨e,
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨he2, he_hi⟩, hqgt⟩,
            Finset.mem_image.mpr ⟨W, Finset.mem_Icc.mpr ⟨hW1, hW_hi⟩, ?_⟩⟩⟩
        have hpeq : k * ((q - 1) * q ^ (e - 1) * W / j) = p - 1 := by
          rw [← hW, show 2 * j * M₀ = j * (2 * M₀) by ring,
            Nat.mul_div_cancel_left _ hjI.1, hp1_eq]
          ring
        have hp1 : 1 ≤ p := hpp.pos
        omega
      · -- Not Case 2: every `q ∈ S` satisfies `q ^ (e_q - 1) ≤ n ^ 6`.
        have hall_e : ∀ q ∈ S, q ^ (xodd.factorization q - 1) ≤ n ^ 6 := by
          intro q hq
          by_cases he2 : 2 ≤ xodd.factorization q
          · by_contra hgt
            exact hcase2 ⟨q, hq, he2, not_le.mp hgt⟩
          · have hz : xodd.factorization q - 1 = 0 := by omega
            rw [hz, pow_zero]
            exact one_le_pow₀ (by omega)
        set qm : ℕ := S.max' hS_nonempty
        have hqm_mem : qm ∈ S := Finset.max'_mem S hS_nonempty
        have hqm_prime : qm.Prime := Nat.prime_of_mem_primeFactors hqm_mem
        -- Rule out smooth case `qm ≤ 2 ^ (n / (2 * B))`.
        have hqm_gt : 2 ^ (n / (2 * B)) < qm := by
          by_contra hle
          have hqm_le : qm ≤ 2 ^ (n / (2 * B)) := le_of_not_gt hle
          have hodd_phi : Nat.totient xodd ≤ (2 ^ (n / (2 * B)) * n ^ 6) ^ B :=
            (totient_odd_bound hxodd_odd fun q hq ↦
              ⟨(Finset.le_max' S q hq).trans hqm_le, hall_e q hq⟩).trans
              (Nat.pow_le_pow_right (by positivity) hScard_le)
          have h2_phi : Nat.totient (2 ^ ε) ≤ 2 ^ B := by
            rcases ε with _ | e
            · exact Nat.one_le_pow B 2 zero_lt_two
            · have hte : Nat.totient (2 ^ (e + 1)) = 2 ^ e := by
                simpa using Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos e)
              rw [hte]
              exact Nat.pow_le_pow_right (by norm_num) (by omega)
          have hup : 2 * j * M₀ ≤ 2 ^ B * n ^ (6 * B) * 2 ^ (n / 2) := by
            calc
              2 * j * M₀ = Nat.totient (2 ^ ε) * Nat.totient xodd := hphi_split.symm
              _ ≤ 2 ^ B * (2 ^ (n / (2 * B)) * n ^ 6) ^ B := Nat.mul_le_mul h2_phi hodd_phi
              _ = 2 ^ B * n ^ (6 * B) * 2 ^ (B * (n / (2 * B))) := by
                rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (n / (2 * B)) B]
                ring
              _ ≤ 2 ^ B * n ^ (6 * B) * 2 ^ (n / 2) := by
                have hexp : B * (n / (2 * B)) ≤ n / 2 := by
                  have hd : n / (2 * B) * (2 * B) ≤ n := Nat.div_mul_le_self n (2 * B)
                  have h2 : B * (n / (2 * B)) * 2 ≤ n := by
                    calc
                      B * (n / (2 * B)) * 2 = n / (2 * B) * (2 * B) := by ring
                      _ ≤ n := hd
                  exact (Nat.le_div_iff_mul_le zero_lt_two).mpr h2
                exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hexp)
          have hdn : 2 ^ (n - 1) / k ≤ 2 * j * M₀ := by
            have h1 : 2 ^ (n - 1) / k ≤ 2 * M₀ := by
              have hkm : k * (2 * M₀) = p - 1 := by rw [hp1_eq]; ring
              exact (Nat.div_le_iff_le_mul_add_pred hk).mpr (by omega)
            calc
              2 ^ (n - 1) / k ≤ 1 * (2 * M₀) := by simpa using h1
              _ ≤ j * (2 * M₀) := Nat.mul_le_mul_right _ hjI.1
              _ = 2 * j * M₀ := by ring
          omega
        -- Hence `xodd.factorization qm = 1`.
        have he_qm : xodd.factorization qm = 1 := by
          have hge1 : 1 ≤ xodd.factorization qm :=
            Nat.succ_le_of_lt (Nat.Prime.factorization_pos_of_dvd hqm_prime
              (Odd.pos hxodd_odd).ne' (Nat.dvd_of_mem_primeFactors hqm_mem))
          by_contra hne1
          have hge2 : 2 ≤ xodd.factorization qm := by omega
          have h1 : qm ≤ qm ^ (xodd.factorization qm - 1) :=
            Nat.le_self_pow (by omega) qm
          have h2 : qm ≤ n ^ 6 := h1.trans (hall_e qm hqm_mem)
          omega
        -- Rule out Case 1 (`S.card = 1`) via the CRT progression!
        have hScard_ge2 : 2 ≤ S.card := by
          by_contra hlt2
          have hSc1 : S.card = 1 := by
            have hpos := hS_nonempty.card_pos
            omega
          have hSeq : S = {qm} := by
            rcases Finset.card_eq_one.mp hSc1 with ⟨r, hr⟩
            have : qm = r := Finset.mem_singleton.mp (hr ▸ hqm_mem)
            rwa [this]
          have hxodd_eq : xodd = qm := by
            have h1 := Nat.prod_factorization_pow_eq_self (Odd.pos hxodd_odd).ne'
            rw [Finsupp.prod] at h1
            change ∏ q ∈ S, q ^ xodd.factorization q = xodd at h1
            rw [hSeq, Finset.prod_singleton, he_qm, pow_one] at h1
            exact h1.symm
          obtain ⟨a, hphi2⟩ : ∃ a : ℕ, Nat.totient (2 ^ ε) = 2 ^ a := by
            rcases ε with _ | e
            · exact ⟨0, by simp⟩
            · refine ⟨e, ?_⟩
              rw [Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos e)]
              simp
          rw [hxodd_eq, hphi2, Nat.totient_prime hqm_prime] at hphi_split
          have hqm_odd : Odd qm := hxodd_eq ▸ hxodd_odd
          obtain ⟨h, hh⟩ : ∃ h : ℕ, qm - 1 = 2 * h := by
            rcases hqm_odd with ⟨h, hh⟩
            exact ⟨h, by omega⟩
          have hjM_eq : 2 ^ a * h = j * M₀ := by
            apply mul_left_cancel₀ two_ne_zero
            calc
              2 * (2 ^ a * h) = 2 ^ a * (2 * h) := by ring
              _ = 2 * j * M₀ := by rw [← hh, hphi_split]
              _ = 2 * (j * M₀) := by ring
          have h2a_cop : (2 ^ a).Coprime M₀ :=
            (Nat.prime_two.coprime_iff_not_dvd.mpr fun hd ↦
              Nat.not_even_iff_odd.mpr hM₀_odd (even_iff_two_dvd.mpr hd)).pow_left a
          have h2a_dvd : 2 ^ a ∣ j :=
            h2a_cop.dvd_of_dvd_mul_right ⟨h, by rw [← hjM_eq, mul_comm]⟩
          have ha_le_M : a ≤ M := by
            have hle : 2 ^ a ≤ M := (Nat.le_of_dvd hjI.1 h2a_dvd).trans hjI.2
            have hlt : a < 2 ^ a := Nat.lt_two_pow_self
            omega
          set c : ℕ := j / 2 ^ a
          have hcC : c ∈ C :=
            Finset.mem_biUnion.mpr ⟨j, hjF, Finset.mem_image.mpr
              ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h2a_dvd⟩, rfl⟩⟩
          obtain ⟨s, hsp, hs_gt4k, hs_le, hs_dvd⟩ := hC_crt c hcC
          have hcM_eq : h = c * M₀ := by
            apply mul_left_cancel₀ (pow_ne_zero a (two_ne_zero))
            rw [hjM_eq, ← mul_assoc, Nat.mul_div_cancel' h2a_dvd]
          have hkqm : k * qm = c * (p - 1) + k := by
            have hqm_eq : qm = 2 * h + 1 := by have := hqm_prime.two_le; omega
            rw [hqm_eq, hcM_eq, hp1_eq]
            ring
          have hsd : s ∣ k * qm := hkqm ▸ hs_dvd p hpp.pos hpmod
          have hscop : s.Coprime k :=
            hsp.coprime_iff_not_dvd.mpr fun hd ↦
              not_lt_of_ge (Nat.le_of_dvd hk hd) (by omega)
          have hsqm : qm = s :=
            (Nat.prime_dvd_prime_iff_eq hsp hqm_prime).mp (hscop.dvd_of_dvd_mul_left hsd) |>
              Eq.symm
          have hc1 : 1 ≤ c := (hC_prop c hcC).1
          have hp_le : p ≤ k * Smax + 1 := by
            have h1 : p - 1 ≤ c * (p - 1) := Nat.le_mul_of_pos_left _ hc1
            have h2 : c * (p - 1) ≤ k * s := by rw [hsqm] at hkqm; omega
            have h3 : k * s ≤ k * Smax := Nat.mul_le_mul_left k hs_le
            omega
          omega
        -- Case 3b: `2 ≤ S.card ≤ B`, `xodd.factorization qm = 1`, `qm > 2 ^ (n / (2 * B))`.
        refine Finset.mem_union_right _ ?_
        have hqm_dvd_xodd : qm ∣ xodd := Nat.dvd_of_mem_primeFactors hqm_mem
        set yodd : ℕ := xodd / qm
        have hyodd_mul : yodd * qm = xodd := Nat.div_mul_cancel hqm_dvd_xodd
        have hyodd_cop : yodd.Coprime qm := by
          have hc := Nat.coprime_ordCompl hqm_prime (Odd.pos hxodd_odd).ne'
          simpa [yodd, he_qm] using hc.symm
        set y : ℕ := 2 ^ ε * yodd
        have hy_mul : y * qm = x := by rw [← hx_mul, mul_assoc, hyodd_mul]
        have hqm_odd : Odd qm := Odd.of_dvd_nat hxodd_odd hqm_dvd_xodd
        have hy_cop : y.Coprime qm := by
          refine Nat.Coprime.mul_left ?_ hyodd_cop
          exact (Nat.prime_two.coprime_iff_not_dvd.mpr fun hd ↦
            Nat.not_even_iff_odd.mpr hqm_odd (even_iff_two_dvd.mpr hd)).pow_left ε
        set U : ℕ := Nat.totient y
        have hU_eq : U * (qm - 1) = 2 * j * M₀ := by
          rw [← Nat.totient_prime hqm_prime, ← Nat.totient_mul hy_cop, hy_mul, hxphi]
        have hyodd_odd : Odd yodd := Odd.of_dvd_nat hxodd_odd ⟨qm, hyodd_mul.symm⟩
        have hy_odd_pf : y.primeFactors.filter Odd = S.erase qm := by
          have h1 : yodd.primeFactors = S.erase qm := by
            have hpfx : S = insert qm yodd.primeFactors := by
              change xodd.primeFactors = insert qm yodd.primeFactors
              rw [← hyodd_mul, mul_comm, hyodd_cop.symm.primeFactors_mul, hqm_prime.primeFactors]
              simp
            have hnot : qm ∉ yodd.primeFactors := fun hm ↦
              hqm_prime.not_dvd_one (hyodd_cop.symm.gcd_eq_one ▸
                Nat.dvd_gcd (dvd_refl qm) (Nat.dvd_of_mem_primeFactors hm))
            rw [hpfx, Finset.erase_insert hnot]
          rw [← h1]
          have hcop2 : (2 ^ ε).Coprime yodd := hx_cop.coprime_dvd_right ⟨qm, hyodd_mul.symm⟩
          ext q
          simp only [y, hcop2.primeFactors_mul, Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hq2 | hqy, hqo⟩
            · exfalso
              have hq_eq : q = 2 :=
                (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hq2) Nat.prime_two).mp
                  ((Nat.prime_of_mem_primeFactors hq2).dvd_of_dvd_pow
                    (Nat.dvd_of_mem_primeFactors hq2))
              exact Nat.not_even_iff_odd.mpr (hq_eq ▸ hqo) even_two
            · exact hqy
          · intro hqy
            exact ⟨Or.inr hqy, Odd.of_dvd_nat hyodd_odd (Nat.dvd_of_mem_primeFactors hqy)⟩
        have hy_card : (y.primeFactors.filter Odd).card ≤ B - 1 := by
          rw [hy_odd_pf, Finset.card_erase_of_mem hqm_mem]
          omega
        have hy_pos : 1 ≤ y := Nat.mul_pos (pow_pos zero_lt_two ε) (Odd.pos hyodd_odd)
        have hU_le : U ≤ M * 2 ^ n := by
          have hqm2 : 1 ≤ qm - 1 := by have := hqm_prime.two_le; omega
          exact (Nat.le_mul_of_pos_right U hqm2).trans (hU_eq.le.trans h2jM_le)
        have hy_le : y ≤ 2 ^ B * M * 2 ^ n := by
          calc
            y ≤ 2 ^ B * U := self_le_two_pow_mul_totient hy_pos (by omega)
            _ ≤ 2 ^ B * (M * 2 ^ n) := Nat.mul_le_mul_left _ hU_le
            _ = 2 ^ B * M * 2 ^ n := by ring
        have hy_f2 : y.factorization 2 = ε := by
          have hcop2 : (2 ^ ε).Coprime yodd := hx_cop.coprime_dvd_right ⟨qm, hyodd_mul.symm⟩
          rw [Nat.factorization_mul (pow_ne_zero ε two_ne_zero) (Odd.pos hyodd_odd).ne',
            Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
            Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd fun hd ↦
              Nat.not_even_iff_odd.mpr hyodd_odd (even_iff_two_dvd.mpr hd), add_zero]
        have hyY : y ∈ Yset := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hy_pos, hy_le⟩,
            hy_f2 ▸ hε_le, hy_card, fun q hq ↦ ?_⟩
          have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
          set eq : ℕ := y.factorization q
          have heq1 : 1 ≤ eq := Nat.succ_le_of_lt
            (Nat.Prime.factorization_pos_of_dvd hqp (show y ≠ 0 by omega)
              (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hq).1))
          have hphi_dvd : (q - 1) * q ^ (eq - 1) ∣ U := by
            have hc := (Nat.coprime_ordCompl hqp (show y ≠ 0 by omega)).pow_left eq
            have hm := Nat.mul_div_cancel' (Nat.ordProj_dvd y q)
            have hd : Nat.totient (q ^ eq) ∣ U :=
              ⟨Nat.totient (y / q ^ eq), by simp only [U]; rw [← Nat.totient_mul hc, hm]⟩
            rwa [Nat.totient_prime_pow hqp heq1, mul_comm] at hd
          have hphi_le : (q - 1) * q ^ (eq - 1) ≤ M * 2 ^ n :=
            (Nat.le_of_dvd (Nat.totient_pos.mpr hy_pos) hphi_dvd).trans hU_le
          have hqe_le : q ^ eq ≤ 2 ^ (2 * n) := by
            have hq2 : q ≤ 2 * (q - 1) := by have := hqp.two_le; omega
            calc
              q ^ eq = q * q ^ (eq - 1) := by
                rw [← pow_succ', show eq - 1 + 1 = eq by omega]
              _ ≤ 2 * (q - 1) * q ^ (eq - 1) := Nat.mul_le_mul_right _ hq2
              _ = 2 * ((q - 1) * q ^ (eq - 1)) := by ring
              _ ≤ 2 * M * 2 ^ n := by linarith
              _ ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_right _ h2M_pow
              _ = 2 ^ (2 * n) := by rw [← pow_add, two_mul]
          refine ⟨(Nat.le_self_pow (by omega) q).trans hqe_le, ?_⟩
          exact (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
            ((Nat.pow_le_pow_left hqp.two_le eq).trans hqe_le)
        have hU_even : Even U := by
          have hpos_card : 1 ≤ (S.erase qm).card := by
            rw [Finset.card_erase_of_mem hqm_mem]
            omega
          have hcop2 : (2 ^ ε).Coprime yodd := hx_cop.coprime_dvd_right ⟨qm, hyodd_mul.symm⟩
          have hd1 : 2 ^ yodd.primeFactors.card ∣ U := by
            refine (two_pow_dvd_totient_odd hyodd_odd).trans ⟨Nat.totient (2 ^ ε), ?_⟩
            simp only [U, y]
            rw [Nat.totient_mul hcop2, mul_comm]
          have hcy : 1 ≤ yodd.primeFactors.card := by
            have : yodd.primeFactors = y.primeFactors.filter Odd := by
              ext q
              simp only [y, hcop2.primeFactors_mul, Finset.mem_filter, Finset.mem_union]
              refine ⟨fun h ↦ ⟨Or.inr h,
                Odd.of_dvd_nat hyodd_odd (Nat.dvd_of_mem_primeFactors h)⟩, ?_⟩
              rintro ⟨h | h, hqo⟩
              · exfalso
                have hq2 := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors h)
                  Nat.prime_two).mp ((Nat.prime_of_mem_primeFactors h).dvd_of_dvd_pow
                    (Nat.dvd_of_mem_primeFactors h))
                exact Nat.not_even_iff_odd.mpr (hq2 ▸ hqo) even_two
              · exact h
            rw [this, hy_odd_pf]
            exact hpos_card
          exact even_iff_two_dvd.mpr ((Nat.pow_dvd_pow 2 hcy).trans hd1)
        have hU_ge2 : 2 ≤ U := by
          have hup : 0 < U := Nat.totient_pos.mpr hy_pos
          rcases hU_even with ⟨u, hu⟩
          omega
        have hUU : U ∈ Uset :=
          Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨y, hyY, rfl⟩, hU_ge2, hU_even⟩
        set u : ℕ := U / 2
        have hU2u : U = 2 * u := by
          rcases hU_even with ⟨u', hu'⟩
          omega
        have hu1 : 1 ≤ u := by omega
        have hu_eq : u * (qm - 1) = j * M₀ := by
          apply mul_left_cancel₀ two_ne_zero
          calc
            2 * (u * (qm - 1)) = U * (qm - 1) := by rw [hU2u]; ring
            _ = 2 * (j * M₀) := by rw [hU_eq]; ring
        set g : ℕ := Nat.gcd j u
        have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left u hjI.1
        set j' : ℕ := j / g
        set u' : ℕ := u / g
        have hj'_cop : j'.Coprime u' := Nat.coprime_div_gcd_div_gcd hg_pos
        have hu'_eq : u' * (qm - 1) = j' * M₀ := by
          apply mul_left_cancel₀ hg_pos.ne'
          calc
            g * (u' * (qm - 1)) = (g * u') * (qm - 1) := by ring
            _ = u * (qm - 1) := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right j u)]
            _ = j * M₀ := hu_eq
            _ = (g * j') * M₀ := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left j u)]
            _ = g * (j' * M₀) := by ring
        have hu'_dvd : u' ∣ M₀ :=
          hj'_cop.symm.dvd_of_dvd_mul_left ⟨qm - 1, by rw [← hu'_eq, mul_comm]⟩
        set w : ℕ := M₀ / u'
        have hM₀_w : u' * w = M₀ := Nat.mul_div_cancel' hu'_dvd
        have hqm_w : qm - 1 = j' * w := by
          have hu'p : 0 < u' := Nat.div_pos (Nat.le_of_dvd hu1 (Nat.gcd_dvd_right j u)) hg_pos
          apply mul_left_cancel₀ hu'p.ne'
          rw [hu'_eq, ← hM₀_w]
          ring
        have hw_odd : Odd w := Odd.of_dvd_nat hM₀_odd ⟨u', by rw [← hM₀_w, mul_comm]⟩
        have hj'_even : Even j' := by
          have hev : Even (j' * w) := by
            rw [← hqm_w]
            rcases hqm_odd with ⟨m, hm⟩
            exact ⟨m, by omega⟩
          have h2d : 2 ∣ j' * w := even_iff_two_dvd.mp hev
          have hc2 : (2 : ℕ).Coprime w :=
            Nat.prime_two.coprime_iff_not_dvd.mpr fun hd ↦
              Nat.not_even_iff_odd.mpr hw_odd (even_iff_two_dvd.mpr hd)
          exact even_iff_two_dvd.mpr (hc2.dvd_of_dvd_mul_right h2d)
        set d : ℕ := j' / 2
        have hj'2d : j' = 2 * d := by rcases hj'_even with ⟨d', hd'⟩; omega
        have hd1 : 1 ≤ d := by
          have hj'1 : 1 ≤ j' := Nat.div_pos (Nat.le_of_dvd hjI.1 (Nat.gcd_dvd_left j u)) hg_pos
          omega
        set A : ℕ := k * u'
        have hd_ne_A : d ≠ A := by
          intro hda
          have hj_kU : j = k * U := by
            calc
              j = g * j' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left j u)).symm
              _ = g * (2 * (k * u')) := by rw [hj'2d, hda]
              _ = k * (2 * (g * u')) := by ring
              _ = k * U := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right j u), ← hU2u]
          exact hjnot ⟨⟨U, hj_kU⟩, y, by rw [hj_kU, Nat.mul_div_cancel_left _ hk]⟩
        have hqm_form : qm = 2 * d * w + 1 := by
          have := hqm_prime.two_le
          rw [hj'2d] at hqm_w
          omega
        have hp_form : p = 2 * A * w + 1 := by
          have hp1 : 1 ≤ p := hpp.pos
          have : p - 1 = 2 * A * w := by
            rw [hp1_eq, ← hM₀_w]
            simp only [A]
            ring
          omega
        have hw1 : 1 ≤ w := Odd.pos hw_odd
        have hw_hi : w ≤ 2 ^ n / (2 * A) := by
          have hA1 : 1 ≤ A :=
            Nat.mul_pos hk (Nat.div_pos (Nat.le_of_dvd hu1 (Nat.gcd_dvd_right j u)) hg_pos)
          exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
        have hw_lo : 2 ^ (n / (2 * B)) / (2 * M) ≤ w := by
          refine Nat.div_le_of_le_mul ?_
          have hdM : d ≤ M := by
            have : j' ≤ M := (Nat.div_le_self j g).trans hjI.2
            omega
          calc
            2 ^ (n / (2 * B)) ≤ qm - 1 := by omega
            _ = 2 * d * w := by omega
            _ ≤ 2 * M * w := Nat.mul_le_mul_right w (by omega)
        refine Finset.mem_biUnion.mpr ⟨j, hjF, Finset.mem_biUnion.mpr ⟨U, hUU, ?_⟩⟩
        have hcond : 1 ≤ d ∧ d ≠ A ∧ 2 ^ (n / (2 * B)) / (2 * M) ≤ 2 ^ n / (2 * A) :=
          ⟨hd1, hd_ne_A, hw_lo.trans hw_hi⟩
        change p ∈ if 1 ≤ d ∧ d ≠ A ∧ 2 ^ (n / (2 * B)) / (2 * M) ≤ 2 ^ n / (2 * A) then
            ((Finset.Icc 1 (2 ^ n / (2 * A))).filter
              (fun w' ↦ (2 * d * w' + 1).Prime ∧ (2 * A * w' + 1).Prime)).image
              (fun w' ↦ 2 * A * w' + 1)
          else ∅
        rw [if_pos hcond]
        exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hw1, hw_hi⟩, hqm_form ▸ hqm_prime, hp_form ▸ hpp⟩, hp_form.symm⟩
    have hFM : F.card ≤ M := by
      have hc : F.card ≤ (Finset.Icc 1 M).card := Finset.card_filter_le _ _
      simpa [Nat.card_Icc, show M + 1 - 1 = M by omega] using hc
    have hBad2_le : (Bad2.card : ℝ) ≤ 8 * (M : ℝ) ^ 2 * (2 : ℝ) ^ n / (n : ℝ) ^ 2 :=
      bad2Finset_card_le hFM (by omega)
    have hBad3_le : (Bad3.card : ℝ) ≤
        (1154 * Real.exp 26) * ((M : ℝ) ^ 2 * (21 * (B : ℝ)) ^ 2) *
          (((B : ℝ) + 2) * 56 ^ B) *
          (2 : ℝ) ^ n * (Real.log (n : ℝ) + 2) ^ (B + 8) / (n : ℝ) ^ 2 :=
      bad3Finset_card_le hk hM1 hB1 hn_ge hS_ge hΔ_bnd
        (fun j hj ↦ Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1) hFM
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    have hlog_ge1 : (1 : ℝ) ≤ (Real.log (n : ℝ) + 2) ^ (B + 8) :=
      one_le_pow₀ (by linarith)
    have hBad2' : (Bad2.card : ℝ) ≤
        8 * (M : ℝ) ^ 2 * (2 : ℝ) ^ n * (Real.log (n : ℝ) + 2) ^ (B + 8) / (n : ℝ) ^ 2 := by
      refine hBad2_le.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
      nlinarith [mul_nonneg (sq_nonneg (M : ℝ)) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n)]
    have htot : (Badn.card : ℝ) ≤ (Bad2.card : ℝ) + (Bad3.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hBad_cov).trans (Finset.card_union_le Bad2 Bad3)
    calc
      (Badn.card : ℝ) ≤ (Bad2.card : ℝ) + (Bad3.card : ℝ) := htot
      _ ≤ Cconst * (2 : ℝ) ^ n * (Real.log (n : ℝ) + 2) ^ (B + 8) / (n : ℝ) ^ 2 := by
        have hsum : 8 * (M : ℝ) ^ 2 * (2 : ℝ) ^ n * (Real.log (n : ℝ) + 2) ^ (B + 8) /
              (n : ℝ) ^ 2 +
            (1154 * Real.exp 26) * ((M : ℝ) ^ 2 * (21 * (B : ℝ)) ^ 2) *
              (((B : ℝ) + 2) * 56 ^ B) *
              (2 : ℝ) ^ n * (Real.log (n : ℝ) + 2) ^ (B + 8) / (n : ℝ) ^ 2 =
            Cconst * (2 : ℝ) ^ n * (Real.log (n : ℝ) + 2) ^ (B + 8) / (n : ℝ) ^ 2 := by
          simp only [Cconst]
          ring
        linarith
  -- Deduce summability of `1 / p` over `isBad p`.
  have hbad_sum : Summable (fun p : ℕ ↦ if isBad p then (1 : ℝ) / (p : ℝ) else 0) := by
    have hlog_sum := (summable_log_pow_div_sq (B + 8)).mul_left (2 * Cconst)
    set S_tail : ℝ := ∑' n : ℕ, 2 * Cconst *
      (if n = 0 then (0 : ℝ) else (Real.log (n : ℝ) + 2) ^ (B + 8) / (n : ℝ) ^ 2)
    set S_init : ℝ := ∑ p ∈ Finset.range (2 ^ n₀ + 1), (1 : ℝ) / (p : ℝ)
    have hC_nn : 0 ≤ Cconst := by positivity
    refine summable_of_sum_range_le (fun p ↦ by split_ifs <;> positivity)
      (c := S_init + S_tail) (fun R ↦ ?_)
    set K : ℕ := max n₀ (Nat.log 2 R + 1)
    have hR_le : R ≤ 2 ^ K :=
      (Nat.lt_pow_succ_log_self Nat.one_lt_two R).le.trans
        (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
    have hcov : (Finset.range R).filter isBad ⊆
        Finset.range (2 ^ n₀ + 1) ∪
          (Finset.Icc (max 1 n₀) K).biUnion
            (fun n ↦ (Finset.Ioc (2 ^ (n - 1)) (2 ^ n)).filter isBad) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpR, hpbad⟩
      by_cases hle : p ≤ 2 ^ n₀
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_)
        have hp2 : 2 ≤ p := hpbad.1.two_le
        set n : ℕ := Nat.log 2 (p - 1) + 1
        have hlo : 2 ^ (n - 1) < p := by
          have := Nat.pow_log_le_self 2 (show p - 1 ≠ 0 by omega)
          simp only [n, Nat.add_sub_cancel]
          omega
        have hhi : p ≤ 2 ^ n := by
          have hlt' : p - 1 < 2 ^ n := Nat.lt_pow_succ_log_self Nat.one_lt_two (p - 1)
          omega
        have hnn₀ : n₀ ≤ n := by
          have hlt : 2 ^ n₀ < 2 ^ n := by omega
          exact ((Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp hlt).le
        have hnK : n ≤ K := by
          have hpK : p ≤ 2 ^ K := (Finset.mem_range.mp hpR).le.trans hR_le
          have hlt : 2 ^ (n - 1) < 2 ^ K := lt_of_lt_of_le hlo hpK
          have hnlt : n - 1 < K := (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp hlt
          exact Nat.le_of_pred_lt hnlt
        exact ⟨n, Finset.mem_Icc.mpr ⟨max_le (by omega) hnn₀, hnK⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo, hhi⟩, hpbad⟩⟩
    have hblock_inv : ∀ n ∈ Finset.Icc (max 1 n₀) K,
        ∑ p ∈ (Finset.Ioc (2 ^ (n - 1)) (2 ^ n)).filter isBad, (1 : ℝ) / (p : ℝ) ≤
          2 * Cconst *
            (if n = 0 then (0 : ℝ) else (Real.log (n : ℝ) + 2) ^ (B + 8) / (n : ℝ) ^ 2) := by
      intro n hn
      have hn1 : 1 ≤ n := (le_max_left _ _).trans (Finset.mem_Icc.mp hn).1
      have hnn₀ : n₀ ≤ n := (le_max_right _ _).trans (Finset.mem_Icc.mp hn).1
      have hne0 : n ≠ 0 := by omega
      simp only [hne0, ↓reduceIte]
      calc
        ∑ p ∈ (Finset.Ioc (2 ^ (n - 1)) (2 ^ n)).filter isBad, (1 : ℝ) / (p : ℝ)
            ≤ ∑ _p ∈ (Finset.Ioc (2 ^ (n - 1)) (2 ^ n)).filter isBad,
                (1 : ℝ) / (2 : ℝ) ^ (n - 1) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hgt : (2 : ℝ) ^ (n - 1) < (p : ℝ) := by
            exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
          exact one_div_le_one_div_of_le (by positivity) hgt.le
        _ = (((Finset.Ioc (2 ^ (n - 1)) (2 ^ n)).filter isBad).card : ℝ) *
              ((1 : ℝ) / (2 : ℝ) ^ (n - 1)) := by simp
        _ ≤ (Cconst * (2 : ℝ) ^ n * (Real.log (n : ℝ) + 2) ^ (B + 8) / (n : ℝ) ^ 2) *
              ((1 : ℝ) / (2 : ℝ) ^ (n - 1)) :=
          mul_le_mul_of_nonneg_right (hdyadic n hnn₀) (by positivity)
        _ = 2 * Cconst * ((Real.log (n : ℝ) + 2) ^ (B + 8) / (n : ℝ) ^ 2) := by
          have h2n : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
            conv_lhs => rw [show n = (n - 1) + 1 by omega]
            rw [pow_succ']
          have h2ne : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
          rw [h2n]
          field_simp
    have htail_le : ∑ n ∈ Finset.Icc (max 1 n₀) K,
        2 * Cconst *
          (if n = 0 then (0 : ℝ) else (Real.log (n : ℝ) + 2) ^ (B + 8) / (n : ℝ) ^ 2) ≤
        S_tail :=
      hlog_sum.sum_le_tsum _ fun n _ ↦ by
        split_ifs with hz
        · simp
        · have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hz)
          positivity
    rw [← Finset.sum_filter]
    calc
      ∑ p ∈ (Finset.range R).filter isBad, (1 : ℝ) / (p : ℝ)
          ≤ S_init + ∑ n ∈ Finset.Icc (max 1 n₀) K,
              ∑ p ∈ (Finset.Ioc (2 ^ (n - 1)) (2 ^ n)).filter isBad, (1 : ℝ) / (p : ℝ) := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ by positivity).trans ?_
        refine (sum_union_le_nonneg _ _ _ fun _ ↦ by positivity).trans ?_
        exact add_le_add_right (sum_biUnion_le_nonneg _ _ _ fun q ↦ by positivity) _
      _ ≤ S_init + S_tail :=
        add_le_add_right ((Finset.sum_le_sum hblock_inv).trans htail_le) _
  -- Combine with Dirichlet's reciprocal divergence to conclude.
  intro hspec_sum
  have hspec_ind : Summable (fun N : ℕ ↦ if isSpec N then (1 : ℝ) / (N : ℝ) else 0) :=
    summable_inv_ind_of_subtype hspec_sum
  set isGood : ℕ → Prop := fun p ↦ p.Prime ∧ p ≡ p₀ [MOD D] ∧ isSpec ((p - 1) / k)
  have hgood_sum : Summable (fun p : ℕ ↦ if isGood p then (1 : ℝ) / (p : ℝ) else 0) := by
    set emb : ℕ → ℕ := fun N ↦ k * N + 1
    have hcomp : Summable (fun N : ℕ ↦
        if isSpec N then (1 : ℝ) / (N : ℝ) else 0) := hspec_ind
    have hsub_sum : Summable (fun p : ℕ ↦
        if isGood p then (1 : ℝ) / (((p - 1) / k : ℕ) : ℝ) else 0) := by
      set gdom : ℕ → ℝ := fun p ↦
        if ∃ N, emb N = p ∧ isSpec N then (1 : ℝ) / (((p - 1) / k : ℕ) : ℝ) else 0
      refine Summable.of_nonneg_of_le (f := gdom) (fun p ↦ by split_ifs <;> positivity)
        (fun p ↦ ?_) ?_
      · by_cases hg : isGood p
        · have hex : ∃ N, emb N = p ∧ isSpec N := by
            refine ⟨(p - 1) / k, ?_, hg.2.2⟩
            have hpm : p ≡ 2 * k + 1 [MOD 4 * k] :=
              (hg.2.1.of_dvd h4kD).trans hp₀_mod
            have hkd : k ∣ p - 1 := by
              have h1 : p ≡ 2 * k + 1 [MOD k] := hpm.of_dvd ⟨4, by ring⟩
              have h2 : 2 * k + 1 ≡ 1 [MOD k] := by
                change (2 * k + 1) % k = 1 % k
                rw [mul_comm, Nat.mul_add_mod]
              exact (Nat.modEq_iff_dvd' hg.1.pos).mp (h1.trans h2).symm
            simp only [emb]
            rw [Nat.mul_div_cancel' hkd]
            have := hg.1.pos
            omega
          simp only [gdom, hg, hex, ↓reduceIte, le_refl]
        · simp only [gdom, hg, ↓reduceIte]
          split_ifs <;> positivity
      · refine summable_of_sum_range_le (fun p ↦ by dsimp only [gdom]; split_ifs <;> positivity)
          (c := ∑' N, if isSpec N then (1 : ℝ) / (N : ℝ) else 0) (fun R ↦ ?_)
        set Pfin := (Finset.range R).filter (fun p ↦ ∃ N, emb N = p ∧ isSpec N)
        have hle_img : ∑ p ∈ Pfin, (1 : ℝ) / (((p - 1) / k : ℕ) : ℝ) ≤
            ∑ N ∈ Pfin.image (fun p ↦ (p - 1) / k),
              (if isSpec N then (1 : ℝ) / (N : ℝ) else 0) := by
          have hinj : Set.InjOn (fun p ↦ (p - 1) / k) (Pfin : Set ℕ) := by
            intro p₁ hp₁ p₂ hp₂ heq
            obtain ⟨N₁, rfl, _⟩ := (Finset.mem_filter.mp hp₁).2
            obtain ⟨N₂, rfl, _⟩ := (Finset.mem_filter.mp hp₂).2
            simp only [emb, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hk] at heq
            simp [emb, heq]
          rw [Finset.sum_image (f := fun N : ℕ ↦ if isSpec N then (1 : ℝ) / (N : ℝ) else 0) hinj]
          refine Finset.sum_le_sum fun p hp ↦ ?_
          obtain ⟨N, rfl, hN⟩ := (Finset.mem_filter.mp hp).2
          have hdiv : (emb N - 1) / k = N := by
            simp [emb, Nat.mul_div_cancel_left _ hk]
          simp [hdiv, hN]
        rw [← Finset.sum_filter]
        exact hle_img.trans (hcomp.sum_le_tsum _ fun _ _ ↦ by split_ifs <;> positivity)
    refine Summable.of_nonneg_of_le (fun p ↦ by split_ifs <;> positivity) (fun p ↦ ?_) hsub_sum
    by_cases hg : isGood p
    · simp only [hg, ↓reduceIte]
      have hNp : 0 < (p - 1) / k := hg.2.2.1.1
      have hle : (p - 1) / k ≤ p := (Nat.div_le_self _ _).trans (Nat.sub_le p 1)
      exact one_div_le_one_div_of_le (by exact_mod_cast hNp) (by exact_mod_cast hle)
    · simp [hg]
  have hall_sum : Summable (fun p : ℕ ↦
      if p.Prime ∧ p ≡ p₀ [MOD D] then (1 : ℝ) / (p : ℝ) else 0) := by
    refine (hbad_sum.add hgood_sum).congr fun p ↦ ?_
    by_cases hp : p.Prime ∧ p ≡ p₀ [MOD D]
    · by_cases hs : isSpec ((p - 1) / k) <;> simp [isBad, isGood, hp, hs]
    · rw [if_neg (fun h ↦ hp ⟨h.1, h.2.1⟩), if_neg (fun h ↦ hp ⟨h.1, h.2.1⟩), add_zero,
        if_neg hp]
  exact not_summable_prime_inv_modEq hD1 hp₀_cop hall_sum

/-! ### Main theorems -/

/-- For every `k ≥ 1` and `M ≥ k`, the reciprocals of the positive even integers `N` exhibiting
exact `(k, M)`-totient-multiplier rigidity (`∀ j ∈ [1, M], j * N ∈ φ(ℕ) ↔ k ∣ j ∧ j / k ∈ φ(ℕ)`)
form a divergent series over `ℝ`. -/
theorem not_summable_inv_totientMultiplierSpectrum {k M : ℕ} (hk : 0 < k) (hkM : k ≤ M) :
    ¬ Summable (fun N : {N : ℕ // HasTotientMultiplierSpectrum k M N} ↦ (1 : ℝ) / (N.1 : ℝ)) :=
  fun hsum ↦ not_summable_inv_totientMultiplierSpectrum_mod_four hk hkM
    (summable_inv_comp_sub (fun _ h ↦ h.1) hsum)

/-- For every `k ≥ 1` and `M ≥ k`, there are infinitely many positive even integers `N` with
rigid `(k, M)`-totient-multiplier spectrum. -/
theorem infinite_totientMultiplierSpectrum {k M : ℕ} (hk : 0 < k) (hkM : k ≤ M) :
    {N : ℕ | HasTotientMultiplierSpectrum k M N}.Infinite := by
  intro hfin
  have : Finite {N : ℕ // HasTotientMultiplierSpectrum k M N} := hfin.to_subtype
  exact not_summable_inv_totientMultiplierSpectrum hk hkM (Summable.of_finite)

private lemma nontotient_isLeast_of_spectrum {k N : ℕ} (hk : 1 < k)
    (hN : HasTotientMultiplierSpectrum k k N) :
    IsNontotient N ∧ IsLeast {j : ℕ | 0 < j ∧ IsTotientValue (j * N)} k := by
  obtain ⟨hpos, heven, hiff⟩ := hN
  have hnot1 : ¬ IsTotientValue N := by
    intro ht
    have h1 := (hiff 1 le_rfl hk.le).mp (by simpa using ht)
    exact not_lt_of_ge (Nat.le_of_dvd zero_lt_one h1.1) hk
  have hk_tot : IsTotientValue (k * N) :=
    (hiff k (by omega) le_rfl).mpr ⟨dvd_refl k, 1, by simp [Nat.div_self (show 0 < k by omega)]⟩
  refine ⟨⟨hpos, heven, hnot1⟩, ⟨by omega, hk_tot⟩, fun j hj ↦ ?_⟩
  by_contra hlt
  have hj_lt : j < k := not_le.mp hlt
  have hres := (hiff j hj.1 hj_lt.le).mp hj.2
  exact not_lt_of_ge (Nat.le_of_dvd hj.1 hres.1) hj_lt

/-- For every integer `k > 1`, the reciprocals of the even nontotients `N` whose least positive
totient multiplier equals `k` form a divergent series over `ℝ`. -/
theorem not_summable_inv_nontotients_least_totient_mul {k : ℕ} (hk : 1 < k) :
    ¬ Summable (fun N : {N : ℕ // IsNontotient N ∧
        IsLeast {j : ℕ | 0 < j ∧ IsTotientValue (j * N)} k} ↦ (1 : ℝ) / (N.1 : ℝ)) :=
  fun hsum ↦ not_summable_inv_totientMultiplierSpectrum (Nat.zero_lt_of_lt hk) (le_refl k)
    (summable_inv_comp_sub (fun _ h ↦ nontotient_isLeast_of_spectrum hk h) hsum)

/-- For every integer `k > 1`, infinitely many even nontotients `N` have least positive totient
multiplier `k`. -/
theorem infinite_nontotients_least_totient_mul {k : ℕ} (hk : 1 < k) :
    {N : ℕ | IsNontotient N ∧ IsLeast {j : ℕ | 0 < j ∧ IsTotientValue (j * N)} k}.Infinite := by
  intro hfin
  have : Finite {N : ℕ // IsNontotient N ∧
      IsLeast {j : ℕ | 0 < j ∧ IsTotientValue (j * N)} k} := hfin.to_subtype
  exact not_summable_inv_nontotients_least_totient_mul hk Summable.of_finite

/-- Affirmative resolution of Torlach Rush's OEIS A302495 conjecture: every integer `k > 1` is
the least positive integer `j` such that `j * N` is a value of Euler's totient function, for some
even nontotient `N`. -/
theorem oeis_a302495 : ∀ k : ℕ, 1 < k → ∃ N : ℕ, IsNontotient N ∧
    IsLeast {j : ℕ | 0 < j ∧ IsTotientValue (j * N)} k :=
  fun _ hk ↦ (infinite_nontotients_least_totient_mul hk).nonempty

/-- Sharp characterization of the range of OEIS A302495: an integer `k : ℕ` arises as the least
positive totient multiplier of some even nontotient `N` if and only if `1 < k`. -/
theorem exists_nontotient_least_totient_mul_iff (k : ℕ) :
    (∃ N : ℕ, IsNontotient N ∧ IsLeast {j : ℕ | 0 < j ∧ IsTotientValue (j * N)} k) ↔ 1 < k := by
  refine ⟨fun ⟨N, hN, hk⟩ ↦ ?_, oeis_a302495 k⟩
  have hk_pos : 0 < k := hk.1.1
  have hk_ne1 : k ≠ 1 := fun h1 ↦ by
    have ht : IsTotientValue N := by simpa [h1] using hk.1.2
    exact hN.2.2 ht
  omega

private lemma not_isTotientValue_of_odd_gt_one {t : ℕ} (ho : Odd t) (hgt : 1 < t) :
    ¬ IsTotientValue t := by
  rintro ⟨m, rfl⟩
  by_cases hm2 : m ≤ 2
  · have : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp at hgt
  · exact Nat.not_even_iff_odd.mpr ho (Nat.totient_even (by omega))

/-- For every positive even integer `k`, the reciprocals of the odd nontotients `N` whose least
positive totient multiplier equals `k` form a divergent series over `ℝ`. -/
theorem not_summable_inv_odd_nontotients_least_totient_mul {k : ℕ} (hk : 0 < k) (hke : Even k) :
    ¬ Summable (fun N : {N : ℕ // 0 < N ∧ Odd N ∧ ¬ IsTotientValue N ∧
        IsLeast {j : ℕ | 0 < j ∧ IsTotientValue (j * N)} k} ↦ (1 : ℝ) / (N.1 : ℝ)) := by
  obtain ⟨r, hr_eq⟩ := hke
  have hk2r : k = 2 * r := by omega
  have hr_pos : 0 < r := by omega
  intro hsum
  have hodd_of_spec : ∀ N' : ℕ, HasTotientMultiplierSpectrum r r N' ∧ N' % 4 = 2 → 2 < N' →
      0 < N' / 2 ∧ Odd (N' / 2) ∧ ¬ IsTotientValue (N' / 2) ∧
        IsLeast {j : ℕ | 0 < j ∧ IsTotientValue (j * (N' / 2))} k := by
    intro N' ⟨hspec, hmod4⟩ hgt2
    set N : ℕ := N' / 2
    have hN' : N' = 2 * N := by omega
    have hNo : Odd N := ⟨N' / 4, by omega⟩
    have hN_gt1 : 1 < N := by omega
    have hN_nontot : ¬ IsTotientValue N := not_isTotientValue_of_odd_gt_one hNo hN_gt1
    have hk_tot : IsTotientValue (k * N) := by
      have hr_tot : IsTotientValue (r * N') :=
        (hspec.2.2 r hr_pos le_rfl).mpr ⟨dvd_refl r, 1, by simp [Nat.div_self hr_pos]⟩
      rwa [show k * N = r * N' by rw [hk2r, hN']; ring]
    refine ⟨by omega, hNo, hN_nontot, ⟨hk, hk_tot⟩, fun j hj ↦ ?_⟩
    by_contra hlt
    have hj_lt : j < 2 * r := by omega
    rcases Nat.even_or_odd j with hje | hjo
    · obtain ⟨j₁, rfl⟩ := hje
      have hj₁_eq : (j₁ + j₁) * N = j₁ * N' := by rw [hN']; ring
      have hj₁_pos : 1 ≤ j₁ := by have := hj.1; omega
      have hj₁_lt : j₁ < r := by omega
      have hres := (hspec.2.2 j₁ hj₁_pos hj₁_lt.le).mp (hj₁_eq ▸ hj.2)
      exact not_lt_of_ge (Nat.le_of_dvd hj₁_pos hres.1) hj₁_lt
    · have hjN_odd : Odd (j * N) := hjo.mul hNo
      have hjN_gt1 : 1 < j * N :=
        lt_of_lt_of_le hN_gt1 (Nat.le_mul_of_pos_left N hj.1)
      exact not_isTotientValue_of_odd_gt_one hjN_odd hjN_gt1 hj.2
  have hsub_gt2 : Summable (fun x : {N' : ℕ //
      (HasTotientMultiplierSpectrum r r N' ∧ N' % 4 = 2) ∧ 2 < N'} ↦
      (1 : ℝ) / (x.1 : ℝ)) := by
    let mp : {N' : ℕ // (HasTotientMultiplierSpectrum r r N' ∧ N' % 4 = 2) ∧ 2 < N'} →
        {N : ℕ // 0 < N ∧ Odd N ∧ ¬ IsTotientValue N ∧
          IsLeast {j : ℕ | 0 < j ∧ IsTotientValue (j * N)} k} :=
      fun x ↦ ⟨x.1 / 2, hodd_of_spec x.1 x.2.1 x.2.2⟩
    have hinj : Function.Injective mp := by
      intro x y h
      have hv : x.1 / 2 = y.1 / 2 := Subtype.mk.inj h
      have hx4 : x.1 % 4 = 2 := x.2.1.2
      have hy4 : y.1 % 4 = 2 := y.2.1.2
      exact Subtype.ext (by omega)
    have hcomp := hsum.comp_injective hinj
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun x ↦ ?_) hcomp
    dsimp only [Function.comp_apply, mp]
    have hpos : 0 < x.1 / 2 := by have := x.2.2; omega
    exact one_div_le_one_div_of_le (by exact_mod_cast hpos)
      (by exact_mod_cast Nat.div_le_self x.1 2)
  have hfull := summable_inv_subtype_of_gt 2 hsub_gt2
  exact not_summable_inv_totientMultiplierSpectrum_mod_four hr_pos (le_refl r) hfull

/-- Sharp characterization of least positive totient multipliers of odd nontotients: an integer
`k : ℕ` arises as the least positive totient multiplier of some odd nontotient `N` if and only if
`0 < k` and `Even k`. -/
theorem exists_odd_nontotient_least_totient_mul_iff (k : ℕ) :
    (∃ N : ℕ, 0 < N ∧ Odd N ∧ ¬ IsTotientValue N ∧
      IsLeast {j : ℕ | 0 < j ∧ IsTotientValue (j * N)} k) ↔ 0 < k ∧ Even k := by
  refine ⟨fun ⟨N, hNp, hNo, hNnt, hk⟩ ↦ ?_, fun ⟨hk, hke⟩ ↦ ?_⟩
  · refine ⟨hk.1.1, ?_⟩
    have hN_ne1 : N ≠ 1 := fun h1 ↦ hNnt ⟨1, by simp [h1]⟩
    have hN_gt1 : 1 < N := by omega
    have hkN_gt1 : 1 < k * N := lt_of_lt_of_le hN_gt1 (Nat.le_mul_of_pos_left N hk.1.1)
    by_contra hko
    have hodd : Odd (k * N) := (Nat.not_even_iff_odd.mp hko).mul hNo
    exact not_isTotientValue_of_odd_gt_one hodd hkN_gt1 hk.1.2
  · have hinf : {N : ℕ | 0 < N ∧ Odd N ∧ ¬ IsTotientValue N ∧
        IsLeast {j : ℕ | 0 < j ∧ IsTotientValue (j * N)} k}.Infinite := by
      intro hfin
      have : Finite {N : ℕ // 0 < N ∧ Odd N ∧ ¬ IsTotientValue N ∧
          IsLeast {j : ℕ | 0 < j ∧ IsTotientValue (j * N)} k} := hfin.to_subtype
      exact not_summable_inv_odd_nontotients_least_totient_mul hk hke Summable.of_finite
    exact hinf.nonempty

end OeisA302495

theorem OMA.solution : type_of% @OMA.S_oeis_a302495.main :=
  OeisA302495.oeis_a302495
