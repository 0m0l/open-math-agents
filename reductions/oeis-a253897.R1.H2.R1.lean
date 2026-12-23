import OMAReductions.R_oeis_a253897_R1
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Range
import Mathlib.Tactic.Ring

/-!
# Reduction of `oeis-a253897.R1.H2`: Zero-Excess Transition & Prime-Barrier Split

For the restarted A127644 orbit `L_n = (fun l => l ++ [next l])^[n] (List.range' 1 50)`,
whenever `L_n` is a permutation of `{1, ..., n + 50}` and `n + 52` is composite (covering
all odd `n` and all composite even `n`), we prove unconditionally that `next L_n = n + 51`
and `L_{n+1}` is again a permutation of `{1, ..., n + 51}`.

Consequently, `H2` reduces to proving that whenever `L_n` hits a prime barrier `p = n + 52`,
the orbit eventually returns to a full permutation `L_{n+k}` of `{1, ..., n + k + 50}`,
split cleanly by `p % 4 = 1` (`H1`) and `p % 4 = 3` (`H2`).
-/

namespace OMA.R_oeis_a253897_R1_H2_R1

open OMA.S_oeis_a253897 OMA.R_oeis_a253897_R1 Finset

private lemma dvd_factorial_of_pos_le {a N : ℕ} (ha : 0 < a) (hle : a ≤ N) :
    a ∣ Nat.factorial N := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [Nat.factorial_succ]
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact dvd_mul_right (N + 1) (Nat.factorial N)
    · exact dvd_mul_of_dvd_right (ih (by omega)) (N + 1)

private lemma mul_dvd_factorial_of_lt {a b N : ℕ} (ha : 0 < a) (hab : a < b) (hb : b ≤ N) :
    a * b ∣ Nat.factorial N := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [Nat.factorial_succ]
    rcases Nat.eq_or_lt_of_le hb with rfl | hlt
    · have ha' : a ∣ Nat.factorial N := dvd_factorial_of_pos_le ha (by omega)
      rw [Nat.mul_comm a (N + 1)]
      exact Nat.mul_dvd_mul_left (N + 1) ha'
    · exact dvd_mul_of_dvd_right (ih (by omega)) (N + 1)

private lemma range'_one_succ (N : ℕ) :
    List.range' 1 (N + 1) = List.range' 1 N ++ [N + 1] := by
  rw [List.range'_concat]
  congr 1
  simp [Nat.add_comm]

private lemma two_mul_sum_range'_one (N : ℕ) :
    2 * (List.range' 1 N).sum = N * (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [range'_one_succ, List.sum_append, List.sum_singleton, Nat.mul_add, ih]
    ring

private lemma prod_range'_one (N : ℕ) :
    (List.range' 1 N).prod = Nat.factorial N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [range'_one_succ, List.prod_append, List.prod_singleton, ih, Nat.factorial_succ,
      Nat.mul_comm]

private lemma sum_range'_one_eq_finset (N : ℕ) :
    (List.range' 1 N).sum = ∑ i ∈ Finset.range N, (i + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [range'_one_succ, List.sum_append, List.sum_singleton, Finset.sum_range_succ, ih]

private lemma add_two_dvd_two_mul_factorial {N : ℕ} (hN : 50 ≤ N) (hnp : ¬ (N + 2).Prime) :
    N + 2 ∣ 2 * Nat.factorial N := by
  by_cases he : 2 ∣ N + 2
  · obtain ⟨k, hk⟩ := he
    have hk_pos : 0 < k := by omega
    have hk_le : k ≤ N := by omega
    rw [hk]
    exact Nat.mul_dvd_mul_left 2 (dvd_factorial_of_pos_le hk_pos hk_le)
  · have hge2 : 2 ≤ N + 2 := by omega
    set p := (N + 2).minFac with hp_def
    have hp_prime : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd : p ∣ N + 2 := Nat.minFac_dvd (N + 2)
    have hp_lt : p < N + 2 := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hp_dvd) (fun h => hnp (h ▸ hp_prime))
    obtain ⟨q, hq⟩ := hp_dvd
    have hp_ne2 : p ≠ 2 := by
      intro h2
      apply he
      rw [hq, h2]
      exact dvd_mul_right 2 q
    have hp3 : 3 ≤ p := by
      have := hp_prime.two_le
      omega
    have hq_ge2 : 2 ≤ q := by
      by_contra h
      have hq1 : q = 0 ∨ q = 1 := by omega
      rcases hq1 with rfl | rfl <;> omega
    have hq_ne2 : q ≠ 2 := by
      intro h2
      apply he
      rw [hq, h2]
      exact dvd_mul_left 2 p
    have hq3 : 3 ≤ q := by omega
    have hp_le : p ≤ N := by nlinarith
    have hq_le : q ≤ N := by nlinarith
    have hfac : p * q ∣ Nat.factorial N := by
      rcases lt_trichotomy p q with hlt | rfl | hgt
      · exact mul_dvd_factorial_of_lt (by omega) hlt hq_le
      · have h2p : 2 * p ≤ N := by nlinarith
        have hd : p * (2 * p) ∣ Nat.factorial N :=
          mul_dvd_factorial_of_lt (by omega) (by omega) h2p
        have hpp : p * p ∣ p * (2 * p) := ⟨2, by ring⟩
        exact dvd_trans hpp hd
      · rw [Nat.mul_comm]
        exact mul_dvd_factorial_of_lt (by omega) hgt hp_le
    rw [hq]
    exact dvd_mul_of_dvd_right hfac 2

private lemma zero_excess_step {L : List ℕ} {N : ℕ} (hN : 50 ≤ N)
    (hperm : L.Perm (List.range' 1 N)) (hnp : ¬ (N + 2).Prime) :
    next L = N + 1 ∧ (L ++ [next L]).Perm (List.range' 1 (N + 1)) := by
  have hsum : L.sum = (List.range' 1 N).sum := hperm.sum_eq
  have hprod : L.prod = Nat.factorial N := by
    rw [hperm.prod_eq, prod_range'_one]
  have hs_pos : 0 < L.sum := by
    rw [hsum]
    have h2 := two_mul_sum_range'_one N
    have hmul : 0 < N * (N + 1) := Nat.mul_pos (by omega) (by omega)
    omega
  have hp_ge3 : 3 ≤ L.prod := by
    rw [hprod]
    have h3 : 3 ≤ Nat.factorial 3 := by decide
    exact le_trans h3 (Nat.factorial_le (by omega))
  have hmem : N + 1 ∈ {m : ℕ | 0 < m ∧ m ∉ L ∧ (L.sum + m) ∣ (L.prod * m)} := by
    refine ⟨by omega, ?_, ?_⟩
    · intro hm
      have hm' : N + 1 ∈ List.range' 1 N := hperm.subset hm
      rw [List.mem_range'] at hm'
      omega
    · have hd2 : N + 2 ∣ 2 * Nat.factorial N := add_two_dvd_two_mul_factorial hN hnp
      obtain ⟨c, hc⟩ := hd2
      have h2sum : 2 * (L.sum + (N + 1)) = (N + 1) * (N + 2) := by
        rw [hsum, Nat.mul_add, two_mul_sum_range'_one]
        ring
      refine ⟨c, ?_⟩
      have hmul2 : 2 * (L.prod * (N + 1)) = 2 * ((L.sum + (N + 1)) * c) := by
        calc 2 * (L.prod * (N + 1))
            = (2 * Nat.factorial N) * (N + 1) := by rw [hprod]; ring
          _ = ((N + 2) * c) * (N + 1) := by rw [hc]
          _ = ((N + 1) * (N + 2)) * c := by ring
          _ = (2 * (L.sum + (N + 1))) * c := by rw [h2sum]
          _ = 2 * ((L.sum + (N + 1)) * c) := by ring
      omega
  have hle : next L ≤ N + 1 := Nat.sInf_le hmem
  have hfr := fresh hs_pos hp_ge3
  have hge : N + 1 ≤ next L := by
    by_contra hlt
    have hmem_r : next L ∈ List.range' 1 N := by
      rw [List.mem_range']
      refine ⟨next L - 1, by omega, by omega⟩
    exact hfr.2.1 (hperm.symm.subset hmem_r)
  have hnext : next L = N + 1 := le_antisymm hle hge
  refine ⟨hnext, ?_⟩
  rw [hnext, range'_one_succ]
  exact hperm.append (List.Perm.refl [N + 1])

/-- Prime-barrier recovery for `p ≡ 1 (mod 4)`: whenever the restarted orbit reaches a
permutation of `{1, ..., n + 50}` and `n + 52` is a prime congruent to `1 mod 4`, it
eventually returns to a permutation of `{1, ..., n + k + 50}` for some `k > 0`. -/
def H1 : Prop :=
  ∀ n : ℕ,
    ((fun l => l ++ [next l])^[n] (List.range' 1 50)).Perm (List.range' 1 (n + 50)) →
    (n + 52).Prime → (n + 52) % 4 = 1 →
    ∃ k : ℕ, 0 < k ∧
      ((fun l => l ++ [next l])^[n + k] (List.range' 1 50)).Perm (List.range' 1 (n + k + 50))

/-- Prime-barrier recovery for `p ≡ 3 (mod 4)`: whenever the restarted orbit reaches a
permutation of `{1, ..., n + 50}` and `n + 52` is a prime congruent to `3 mod 4`, it
eventually returns to a permutation of `{1, ..., n + k + 50}` for some `k > 0`. -/
def H2 : Prop :=
  ∀ n : ℕ,
    ((fun l => l ++ [next l])^[n] (List.range' 1 50)).Perm (List.range' 1 (n + 50)) →
    (n + 52).Prime → (n + 52) % 4 = 3 →
    ∃ k : ℕ, 0 < k ∧
      ((fun l => l ++ [next l])^[n + k] (List.range' 1 50)).Perm (List.range' 1 (n + k + 50))

theorem main : H1 → H2 → OMA.R_oeis_a253897_R1.H2 := by
  intro h1 h2 b
  have hstep : ∀ n : ℕ,
      ((fun l => l ++ [next l])^[n] (List.range' 1 50)).Perm (List.range' 1 (n + 50)) →
      ∃ k : ℕ, 0 < k ∧
        ((fun l => l ++ [next l])^[n + k] (List.range' 1 50)).Perm (List.range' 1 (n + k + 50)) := by
    intro n hperm
    by_cases hp : (n + 52).Prime
    · have hodd : (n + 52) % 2 = 1 := by
        rcases hp.eq_two_or_odd with h2eq | hodd
        · omega
        · exact hodd
      have hmod4 : (n + 52) % 4 = 1 ∨ (n + 52) % 4 = 3 := by omega
      rcases hmod4 with h1m | h3m
      · exact h1 n hperm hp h1m
      · exact h2 n hperm hp h3m
    · refine ⟨1, by omega, ?_⟩
      rw [Function.iterate_succ_apply']
      have hzs := zero_excess_step (N := n + 50) (by omega) hperm (by simpa [Nat.add_assoc] using hp)
      simpa [Nat.add_assoc, Nat.add_comm 1 50] using hzs.2
  have hreach : ∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧
      ((fun l => l ++ [next l])^[n] (List.range' 1 50)).Perm (List.range' 1 (n + 50)) := by
    intro m
    induction m with
    | zero => exact ⟨0, le_rfl, List.Perm.refl _⟩
    | succ m ih =>
      obtain ⟨n, hn, hperm⟩ := ih
      obtain ⟨k, hk, hperm'⟩ := hstep n hperm
      exact ⟨n + k, by omega, hperm'⟩
  obtain ⟨n, hn, hperm⟩ := hreach b
  refine ⟨n, ?_⟩
  rw [hperm.sum_eq, sum_range'_one_eq_finset, Finset.sum_range_succ (fun i => i + 1) (n + 50)]
  omega

end OMA.R_oeis_a253897_R1_H2_R1
