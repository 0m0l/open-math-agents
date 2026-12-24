import OMAReductions.R_mo_76465_R1
import Mathlib.NumberTheory.Bertrand

/-!
# Weak Chebyshev lower bound for primeCounting' N

For `N ≥ 10`, let `m = (N - 1) / 2 ≥ 4`. Since `2 * m < N`, every prime factor of
`Nat.centralBinom m = (2 * m).choose m` lies in `Finset.range N`, and each prime
power `p ^ v_p((2 * m).choose m)` is at most `2 * m` by `Nat.pow_factorization_choose_le`.
Combining this with `Nat.four_pow_lt_mul_centralBinom` and `N < 2 ^ (Nat.log 2 N + 1)`
yields `2 * m < (Nat.log 2 N + 1) * (Nat.primeCounting' N + 1)`, from which
`N ≤ Nat.primeCounting' N * (Nat.log 2 N + 2) ^ 2` follows immediately.
-/

theorem OMA.solution : OMA.R_mo_76465_R1.H1 := by
  refine ⟨10, fun N hN => ?_⟩
  let m := (N - 1) / 2
  have hm4 : 4 ≤ m := by dsimp [m]; omega
  have hm2N : 2 * m < N := by dsimp [m]; omega
  have hm0 : 0 < 2 * m := by omega
  have hcb_lt : 4 ^ m < m * Nat.centralBinom m := Nat.four_pow_lt_mul_centralBinom m hm4
  let S₀ := (Finset.range (2 * m + 1)).filter Nat.Prime
  let S := (Finset.range N).filter Nat.Prime
  have hprod_eq : ∏ p ∈ S₀, p ^ (Nat.centralBinom m).factorization p = Nat.centralBinom m := by
    have hfilt : ∏ p ∈ S₀, p ^ (Nat.centralBinom m).factorization p =
        ∏ p ∈ Finset.range (2 * m + 1), p ^ (Nat.centralBinom m).factorization p := by
      refine Finset.prod_filter_of_ne fun p _ hp => ?_
      contrapose hp
      rw [Nat.factorization_eq_zero_of_not_prime _ hp, pow_zero]
    rw [hfilt, Nat.prod_pow_factorization_centralBinom m]
  have hcb_le : Nat.centralBinom m ≤ (2 * m) ^ S₀.card := by
    rw [← hprod_eq]
    calc ∏ p ∈ S₀, p ^ (Nat.centralBinom m).factorization p
        ≤ ∏ _p ∈ S₀, (2 * m) :=
          Finset.prod_le_prod' fun p _ => Nat.pow_factorization_choose_le hm0
      _ = (2 * m) ^ S₀.card := Finset.prod_const _
  have hsub : S₀ ⊆ S := Finset.filter_subset_filter _ (Finset.range_mono (by omega))
  have hcnt : S.card = Nat.primeCounting' N := by
    unfold Nat.primeCounting'
    rw [Nat.count_eq_card_filter_range]
  have hcard_le : S₀.card ≤ Nat.primeCounting' N := hcnt ▸ Finset.card_le_card hsub
  have hcb_le' : Nat.centralBinom m ≤ (2 * m) ^ Nat.primeCounting' N :=
    hcb_le.trans (Nat.pow_le_pow_right hm0 hcard_le)
  have hlog : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by decide) N
  have hm_lt_pow : m < 2 ^ (Nat.log 2 N + 1) := lt_of_le_of_lt (by omega) hlog
  have h2m_lt_pow : 2 * m < 2 ^ (Nat.log 2 N + 1) := hm2N.trans hlog
  have h2pow : 2 ^ (2 * m) < 2 ^ ((Nat.log 2 N + 1) * (Nat.primeCounting' N + 1)) := by
    calc 2 ^ (2 * m)
        = (2 ^ 2) ^ m := by rw [← pow_mul]
      _ = 4 ^ m := by norm_num
      _ < m * Nat.centralBinom m := hcb_lt
      _ ≤ m * (2 * m) ^ Nat.primeCounting' N := Nat.mul_le_mul_left m hcb_le'
      _ ≤ 2 ^ (Nat.log 2 N + 1) * (2 ^ (Nat.log 2 N + 1)) ^ Nat.primeCounting' N :=
          Nat.mul_le_mul hm_lt_pow.le (Nat.pow_le_pow_left h2m_lt_pow.le _)
      _ = 2 ^ ((Nat.log 2 N + 1) * (Nat.primeCounting' N + 1)) := by
          rw [← pow_mul, ← pow_add]; ring_nf
  have hexp : 2 * m < (Nat.log 2 N + 1) * (Nat.primeCounting' N + 1) :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2pow
  have h2_mem : 2 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
  have hpi_pos : 1 ≤ Nat.primeCounting' N := hcnt ▸ Finset.card_pos.mpr ⟨2, h2_mem⟩
  have hN_sub : N - 2 ≤ 2 * m := by dsimp [m]; omega
  have hbound : N ≤ 2 * (Nat.log 2 N + 1) * Nat.primeCounting' N + 1 := by
    have hpi2 : Nat.primeCounting' N + 1 ≤ 2 * Nat.primeCounting' N := by omega
    have hmul : (Nat.log 2 N + 1) * (Nat.primeCounting' N + 1) ≤
        2 * (Nat.log 2 N + 1) * Nat.primeCounting' N := by
      calc (Nat.log 2 N + 1) * (Nat.primeCounting' N + 1)
          ≤ (Nat.log 2 N + 1) * (2 * Nat.primeCounting' N) := Nat.mul_le_mul_left _ hpi2
        _ = 2 * (Nat.log 2 N + 1) * Nat.primeCounting' N := by ring
    omega
  have hsq : 2 * (Nat.log 2 N + 1) + 1 ≤ (Nat.log 2 N + 2) ^ 2 := by nlinarith
  calc N
      ≤ 2 * (Nat.log 2 N + 1) * Nat.primeCounting' N + Nat.primeCounting' N := by omega
    _ = Nat.primeCounting' N * (2 * (Nat.log 2 N + 1) + 1) := by ring
    _ ≤ Nat.primeCounting' N * (Nat.log 2 N + 2) ^ 2 := Nat.mul_le_mul_left _ hsq
