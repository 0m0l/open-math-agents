import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1_H2_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R6.H2.R3.H2.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R6.H2.R3.H2.R1.H2.R2.H2.R1
-- Credit: @lennyRug
-- H1 := ∀ p e : ℕ, p.Prime → p ≠ 2 → 1 < e → let m := p ^ e + 1; let q := (m / 2 ^ m.factorization 2).minFac; q.Prime ∧ q ≠ 2

/-- For an odd prime `p` and `e > 1`, `p ^ e + 1` is not a power of two. -/
lemma OMA.no_two_pow (p e k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 < e)
    (h : p ^ e + 1 = 2 ^ k) : False := by
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hlt : p < p ^ e := by
    calc p = p ^ 1 := (pow_one p).symm
      _ < p ^ e := Nat.pow_lt_pow_right (by omega) he
  rcases Nat.even_or_odd e with hev | hod
  · obtain ⟨j, rfl⟩ := hev
    obtain ⟨t, ht⟩ : Odd (p ^ j) := hodd.pow
    have h4 : p ^ (j + j) = 4 * (t * t + t) + 1 := by rw [pow_add, ht]; ring
    rcases Nat.lt_or_ge k 2 with hk | hk
    · have : 2 ^ k ≤ 2 := by interval_cases k <;> simp
      omega
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
      have h2k : 2 ^ (2 + i) = 4 * 2 ^ i := by rw [pow_add]; norm_num
      omega
  · have hS : (∑ i ∈ Finset.range e, (p : ℤ) ^ i * (-1) ^ (e - 1 - i)) * ((p : ℤ) + 1) = 2 ^ k := by
      have h1 := geom_sum₂_mul (p : ℤ) (-1) e
      rw [hod.neg_one_pow] at h1
      have h' : (p : ℤ) ^ e + 1 = 2 ^ k := by exact_mod_cast h
      linarith
    generalize hSdef : (∑ i ∈ Finset.range e, (p : ℤ) ^ i * (-1) ^ (e - 1 - i)) = S at hS
    have hSodd : Odd S := by
      rw [← ZMod.intCast_eq_one_iff_odd, ← hSdef]
      have hp1 : ((p : ℕ) : ZMod 2) = 1 := ZMod.natCast_eq_one_iff_odd.2 hodd
      have he1 : ((e : ℕ) : ZMod 2) = 1 := ZMod.natCast_eq_one_iff_odd.2 hod
      push_cast
      simp [hp1, he1]
    have hdvd : S.natAbs ∣ 2 ^ k := by
      have : S ∣ (2 : ℤ) ^ k := Dvd.intro _ hS
      have := Int.natAbs_dvd_natAbs.2 this
      simpa [Int.natAbs_pow] using this
    obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
    have hno : Odd S.natAbs := Int.natAbs_odd.2 hSodd
    have hi0 : i = 0 := by
      by_contra hne
      obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
      rw [hi, pow_succ] at hno
      exact (Nat.not_even_iff_odd.2 hno) (even_two.mul_left _)
    rw [hi0, pow_zero] at hi
    have h' : (p : ℤ) ^ e + 1 = 2 ^ k := by exact_mod_cast h
    have hlt' : (p : ℤ) < (p : ℤ) ^ e := by exact_mod_cast hlt
    have hpos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
    rcases Int.natAbs_eq S with hS1 | hS1
    · rw [hi] at hS1
      rw [hS1] at hS
      push_cast at hS
      linarith
    · rw [hi] at hS1
      rw [hS1] at hS
      push_cast at hS
      have : (0 : ℤ) < 2 ^ k := by positivity
      linarith

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1_H2_R2_H2_R1.H1 := by
  intro p e hp hp2 he
  have hm0 : p ^ e + 1 ≠ 0 := by omega
  have hnd : ¬ 2 ∣ (p ^ e + 1) / 2 ^ (p ^ e + 1).factorization 2 :=
    Nat.not_dvd_ordCompl Nat.prime_two hm0
  have hne1 : (p ^ e + 1) / 2 ^ (p ^ e + 1).factorization 2 ≠ 1 := by
    intro h1
    have h2 := Nat.ordProj_mul_ordCompl_eq_self (p ^ e + 1) 2
    rw [h1, mul_one] at h2
    exact OMA.no_two_pow p e _ hp hp2 he h2.symm
  refine ⟨Nat.minFac_prime hne1, ?_⟩
  intro h2
  apply hnd
  have := Nat.minFac_dvd ((p ^ e + 1) / 2 ^ (p ^ e + 1).factorization 2)
  rwa [h2] at this
