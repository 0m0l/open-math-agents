import OMAReductions.R_Erdos396_erdos_396_R4_H2_R3_H2_R3_H2_R1
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic

/-! Proof of Erdos396.erdos_396.R4.H2.R3.H2.R3.H2.R1.H2
-- Credit: @longvvy
-/

open Finset

private lemma sum_Icc_le_sq (m : ℕ) : ∑ j ∈ Finset.Icc 1 m, j ≤ m ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    nlinarith

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R3_H2_R1.H2 := by
  intro D C
  refine ⟨8 * (D * C) + 1, Nat.succ_pos _, 1, fun N _ => ?_⟩
  set u := 8 * (D * C) + 1
  have hu : 0 < u := Nat.succ_pos _
  set P := (Finset.Icc 1 N).filter (fun p => p.Prime ∧ p ^ u ≤ N)
  set L := Nat.log 2 N
  by_cases hLN : L < u
  · have hP : P = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      have h2p : 2 ^ u ≤ N := (Nat.pow_le_pow_left hp'.1.two_le u).trans hp'.2
      have hN0 : N ≠ 0 := by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
        omega
      have huL : u ≤ L := Nat.le_log_of_pow_le (by norm_num) h2p
      omega
    simp [P, hP]
  have huL : u ≤ L := Nat.le_of_not_lt hLN
  have hLpos : 1 ≤ L := le_trans hu huL
  have hN0 : N ≠ 0 := by
    intro h
    simp [L, h] at hLpos
  let S : ℕ → Finset ℕ := fun j => P.filter (fun p => Nat.log 2 p = j)
  have hP_eq : P = (Finset.Icc 1 (L / u)).biUnion S := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_Icc, S, Finset.mem_filter]
    constructor
    · intro hp
      have hp' := (Finset.mem_filter.mp hp).2
      have hj1 : 1 ≤ Nat.log 2 p := Nat.log_pos (by norm_num) hp'.1.two_le
      have h2p : 2 ^ Nat.log 2 p ≤ p := Nat.pow_log_le_self 2 hp'.1.ne_zero
      have hpow : 2 ^ (Nat.log 2 p * u) ≤ N := by
        rw [pow_mul]
        exact (Nat.pow_le_pow_left h2p u).trans hp'.2
      have hju : Nat.log 2 p * u ≤ L := Nat.le_log_of_pow_le (by norm_num) hpow
      exact ⟨Nat.log 2 p, ⟨hj1, (Nat.le_div_iff_mul_le hu).mpr hju⟩, hp, rfl⟩
    · rintro ⟨_, _, hp, _⟩
      exact hp
  have hdisj : Set.PairwiseDisjoint ↑(Finset.Icc 1 (L / u)) S := by
    intro j₁ _ j₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
  have hsum_part :
      ∑ p ∈ P, C * N / (p * (Nat.log p N) ^ 2) =
        ∑ j ∈ Finset.Icc 1 (L / u), ∑ p ∈ S j, C * N / (p * (Nat.log p N) ^ 2) := by
    rw [hP_eq, Finset.sum_biUnion hdisj]
  have hcard (j : ℕ) (hj : j ∈ Finset.Icc 1 (L / u)) :
      j * (S j).card ≤ 4 * 2 ^ j := by
    have hsub : S j ⊆ (Finset.range (2 ^ (j + 1) + 1)).filter Nat.Prime := by
      intro p hp
      have hpP := (Finset.mem_filter.mp hp).1
      have hlog : Nat.log 2 p = j := (Finset.mem_filter.mp hp).2
      have hprime : p.Prime := (Finset.mem_filter.mp hpP).2.1
      have hlt : p < 2 ^ (j + 1) := by
        simpa [hlog] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprime⟩
    have hprod_le : ∏ _ ∈ S j, (2 ^ j : ℕ) ≤ ∏ p ∈ S j, p := by
      refine Finset.prod_le_prod' fun p hp => ?_
      have hpP := (Finset.mem_filter.mp hp).1
      have hlog : Nat.log 2 p = j := (Finset.mem_filter.mp hp).2
      have hprime : p.Prime := (Finset.mem_filter.mp hpP).2.1
      simpa [hlog] using Nat.pow_log_le_self 2 hprime.ne_zero
    have hprod_prim : ∏ p ∈ S j, p ≤ primorial (2 ^ (j + 1)) := by
      refine Finset.prod_le_prod_of_subset_of_one_le' hsub fun p hp _ => ?_
      exact (Finset.mem_filter.mp hp).2.one_le
    have hprim_four : primorial (2 ^ (j + 1)) ≤ 4 ^ (2 ^ (j + 1)) :=
      primorial_le_four_pow _
    have hfour_pow : (4 : ℕ) ^ (2 ^ (j + 1)) = 2 ^ (4 * 2 ^ j) := by
      rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, pow_succ']
      congr 1
      ring
    have hpow_le : 2 ^ (j * (S j).card) ≤ 2 ^ (4 * 2 ^ j) := by
      calc
        2 ^ (j * (S j).card) = (2 ^ j) ^ (S j).card := by rw [pow_mul]
        _ = ∏ _ ∈ S j, (2 ^ j : ℕ) := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ S j, p := hprod_le
        _ ≤ primorial (2 ^ (j + 1)) := hprod_prim
        _ ≤ 4 ^ (2 ^ (j + 1)) := hprim_four
        _ = 2 ^ (4 * 2 ^ j) := hfour_pow
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow_le
  have hlog_bound (j : ℕ) (hj : j ∈ Finset.Icc 1 (L / u)) (p : ℕ) (hp : p ∈ S j) :
      2 ^ j * L ^ 2 ≤ 16 * j ^ 2 * (p * (Nat.log p N) ^ 2) := by
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hpP := (Finset.mem_filter.mp hp).1
    have hlog2 : Nat.log 2 p = j := (Finset.mem_filter.mp hp).2
    have hprime : p.Prime := (Finset.mem_filter.mp hpP).2.1
    have hpu : p ^ u ≤ N := (Finset.mem_filter.mp hpP).2.2
    have hk_ge_u : u ≤ Nat.log p N := Nat.le_log_of_pow_le hprime.one_lt hpu
    have hk1 : 1 ≤ Nat.log p N := le_trans hu hk_ge_u
    have hN_lt : N < p ^ (Nat.log p N + 1) := Nat.lt_pow_succ_log_self hprime.one_lt N
    have hp_lt : p < 2 ^ (j + 1) := by
      simpa [hlog2] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p
    have hpow_lt : p ^ (Nat.log p N + 1) < (2 ^ (j + 1)) ^ (Nat.log p N + 1) :=
      Nat.pow_lt_pow_left hp_lt (Nat.succ_ne_zero _)
    have h2L : 2 ^ L ≤ N := Nat.pow_log_le_self 2 hN0
    have h2L_lt : 2 ^ L < 2 ^ ((j + 1) * (Nat.log p N + 1)) := by
      calc
        2 ^ L ≤ N := h2L
        _ < p ^ (Nat.log p N + 1) := hN_lt
        _ < (2 ^ (j + 1)) ^ (Nat.log p N + 1) := hpow_lt
        _ = 2 ^ ((j + 1) * (Nat.log p N + 1)) := by rw [← pow_mul]
    have hL_lt : L < (j + 1) * (Nat.log p N + 1) :=
      (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2L_lt
    have hL_le : L ≤ 4 * j * Nat.log p N := by nlinarith
    have hL2_le : L ^ 2 ≤ 16 * j ^ 2 * (Nat.log p N) ^ 2 := by nlinarith
    have h2jp : 2 ^ j ≤ p := by
      simpa [hlog2] using Nat.pow_log_le_self 2 hprime.ne_zero
    calc
      2 ^ j * L ^ 2 ≤ p * (16 * j ^ 2 * (Nat.log p N) ^ 2) :=
        Nat.mul_le_mul h2jp hL2_le
      _ = 16 * j ^ 2 * (p * (Nat.log p N) ^ 2) := by ring
  have hQ_bound :
      ((D * ∑ p ∈ P, C * N / (p * (Nat.log p N) ^ 2) : ℕ) : ℚ) ≤ (N : ℚ) := by
    rw [Nat.cast_mul, hsum_part, Nat.cast_sum]
    have hL_pos_Q : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hLpos
    have hu_pos_Q : (0 : ℚ) < (u : ℚ) := by exact_mod_cast hu
    have hper_j (j : ℕ) (hj : j ∈ Finset.Icc 1 (L / u)) :
        ((∑ p ∈ S j, C * N / (p * (Nat.log p N) ^ 2) : ℕ) : ℚ) ≤
          (64 * (C : ℚ) * (N : ℚ) / (L : ℚ) ^ 2) * (j : ℚ) := by
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hj_pos_Q : (0 : ℚ) < (j : ℚ) := by exact_mod_cast hj1
      have h2j_pos_Q : (0 : ℚ) < (2 : ℚ) ^ j := by positivity
      rw [Nat.cast_sum]
      have hterm (p : ℕ) (hp : p ∈ S j) :
          ((C * N / (p * (Nat.log p N) ^ 2) : ℕ) : ℚ) ≤
            (16 * (j : ℚ) ^ 2 * (C : ℚ) * (N : ℚ)) / ((2 : ℚ) ^ j * (L : ℚ) ^ 2) := by
        have hpP := (Finset.mem_filter.mp hp).1
        have hprime : p.Prime := (Finset.mem_filter.mp hpP).2.1
        have hpu : p ^ u ≤ N := (Finset.mem_filter.mp hpP).2.2
        have hk1 : 1 ≤ Nat.log p N := le_trans hu (Nat.le_log_of_pow_le hprime.one_lt hpu)
        have hden_pos_N : 0 < p * (Nat.log p N) ^ 2 :=
          Nat.mul_pos hprime.pos (pow_pos hk1 2)
        have hden_pos_Q : (0 : ℚ) < ((p * (Nat.log p N) ^ 2 : ℕ) : ℚ) := by
          exact_mod_cast hden_pos_N
        have hdiv_le : ((C * N / (p * (Nat.log p N) ^ 2) : ℕ) : ℚ) ≤
            ((C * N : ℕ) : ℚ) / ((p * (Nat.log p N) ^ 2 : ℕ) : ℚ) := by
          rw [le_div_iff₀ hden_pos_Q]
          exact_mod_cast Nat.div_mul_le_self (C * N) (p * (Nat.log p N) ^ 2)
        have hlog_Q : (2 : ℚ) ^ j * (L : ℚ) ^ 2 ≤
            16 * (j : ℚ) ^ 2 * ((p : ℚ) * (Nat.log p N : ℚ) ^ 2) := by
          exact_mod_cast hlog_bound j hj p hp
        refine hdiv_le.trans ?_
        rw [div_le_div_iff₀ hden_pos_Q (by positivity)]
        push_cast
        calc
          (C : ℚ) * (N : ℚ) * ((2 : ℚ) ^ j * (L : ℚ) ^ 2)
              ≤ (C : ℚ) * (N : ℚ) * (16 * (j : ℚ) ^ 2 * ((p : ℚ) * (Nat.log p N : ℚ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hlog_Q (by positivity)
          _ = 16 * (j : ℚ) ^ 2 * (C : ℚ) * (N : ℚ) * ((p : ℚ) * (Nat.log p N : ℚ) ^ 2) := by
            ring
      calc
        ∑ p ∈ S j, ((C * N / (p * (Nat.log p N) ^ 2) : ℕ) : ℚ)
            ≤ ∑ _ ∈ S j, (16 * (j : ℚ) ^ 2 * (C : ℚ) * (N : ℚ)) /
                ((2 : ℚ) ^ j * (L : ℚ) ^ 2) := Finset.sum_le_sum hterm
        _ = ((S j).card : ℚ) * ((16 * (j : ℚ) ^ 2 * (C : ℚ) * (N : ℚ)) /
              ((2 : ℚ) ^ j * (L : ℚ) ^ 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (64 * (C : ℚ) * (N : ℚ) / (L : ℚ) ^ 2) * (j : ℚ) := by
          have hcard_Q : (j : ℚ) * ((S j).card : ℚ) ≤ 4 * (2 : ℚ) ^ j := by
            exact_mod_cast hcard j hj
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          have : ((S j).card : ℚ) * (16 * (j : ℚ) ^ 2 * (C : ℚ) * (N : ℚ)) =
              16 * (((S j).card : ℚ) * (j : ℚ)) * ((C : ℚ) * (N : ℚ) * (j : ℚ)) := by ring
          rw [this]
          have h1 : 16 * ((S j).card : ℚ) * (j : ℚ) ≤ 64 * (2 : ℚ) ^ j := by linarith
          calc
            16 * (((S j).card : ℚ) * (j : ℚ)) * ((C : ℚ) * (N : ℚ) * (j : ℚ))
                = (16 * ((S j).card : ℚ) * (j : ℚ)) * ((C : ℚ) * (N : ℚ) * (j : ℚ)) := by ring
            _ ≤ (64 * (2 : ℚ) ^ j) * ((C : ℚ) * (N : ℚ) * (j : ℚ)) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = (64 * (C : ℚ) * (N : ℚ) / (L : ℚ) ^ 2) * (j : ℚ) *
                  ((2 : ℚ) ^ j * (L : ℚ) ^ 2) := by
              field_simp
    have hsum_j :
        (∑ j ∈ Finset.Icc 1 (L / u), ((∑ p ∈ S j, C * N / (p * (Nat.log p N) ^ 2) : ℕ) : ℚ)) ≤
          (64 * (C : ℚ) * (N : ℚ) / (L : ℚ) ^ 2) * ((L / u : ℕ) : ℚ) ^ 2 := by
      calc
        (∑ j ∈ Finset.Icc 1 (L / u), ((∑ p ∈ S j, C * N / (p * (Nat.log p N) ^ 2) : ℕ) : ℚ))
            ≤ ∑ j ∈ Finset.Icc 1 (L / u), (64 * (C : ℚ) * (N : ℚ) / (L : ℚ) ^ 2) * (j : ℚ) :=
          Finset.sum_le_sum hper_j
        _ = (64 * (C : ℚ) * (N : ℚ) / (L : ℚ) ^ 2) * ∑ j ∈ Finset.Icc 1 (L / u), (j : ℚ) := by
          rw [Finset.mul_sum]
        _ ≤ (64 * (C : ℚ) * (N : ℚ) / (L : ℚ) ^ 2) * ((L / u : ℕ) : ℚ) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simpa [Nat.cast_sum] using (Nat.cast_le (α := ℚ)).mpr (sum_Icc_le_sq (L / u))
    have hdiv_sq : ((L / u : ℕ) : ℚ) ^ 2 ≤ (L : ℚ) ^ 2 / (u : ℚ) ^ 2 := by
      have hmul : ((L / u : ℕ) : ℚ) * (u : ℚ) ≤ (L : ℚ) := by
        exact_mod_cast Nat.div_mul_le_self L u
      rw [le_div_iff₀ (by positivity)]
      nlinarith [show (0 : ℚ) ≤ ((L / u : ℕ) : ℚ) * (u : ℚ) by positivity]
    have htot_Q :
        (∑ j ∈ Finset.Icc 1 (L / u), ((∑ p ∈ S j, C * N / (p * (Nat.log p N) ^ 2) : ℕ) : ℚ)) ≤
          64 * (C : ℚ) * (N : ℚ) / (u : ℚ) ^ 2 := by
      calc
        _ ≤ (64 * (C : ℚ) * (N : ℚ) / (L : ℚ) ^ 2) * ((L / u : ℕ) : ℚ) ^ 2 := hsum_j
        _ ≤ (64 * (C : ℚ) * (N : ℚ) / (L : ℚ) ^ 2) * ((L : ℚ) ^ 2 / (u : ℚ) ^ 2) :=
          mul_le_mul_of_nonneg_left hdiv_sq (by positivity)
        _ = 64 * (C : ℚ) * (N : ℚ) / (u : ℚ) ^ 2 := by
          field_simp
    have hu_sq : (64 * (D * C) : ℚ) ≤ (u : ℚ) ^ 2 := by
      have huN : 64 * (D * C) ≤ u ^ 2 := by
        have hk : u ^ 2 = 64 * ((D * C) * (D * C)) + 16 * (D * C) + 1 := by
          dsimp only [u]; ring
        have hk2 : D * C ≤ (D * C) * (D * C) := Nat.le_mul_self (D * C)
        omega
      exact_mod_cast huN
    calc
      (D : ℚ) * ∑ j ∈ Finset.Icc 1 (L / u),
          ((∑ p ∈ S j, C * N / (p * (Nat.log p N) ^ 2) : ℕ) : ℚ)
          ≤ (D : ℚ) * (64 * (C : ℚ) * (N : ℚ) / (u : ℚ) ^ 2) :=
        mul_le_mul_of_nonneg_left htot_Q (by positivity)
      _ = (64 * (D * C : ℚ) / (u : ℚ) ^ 2) * (N : ℚ) := by ring
      _ ≤ 1 * (N : ℚ) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_le_one (by positivity)]
        exact hu_sq
      _ = (N : ℚ) := one_mul _
  exact_mod_cast hQ_bound
