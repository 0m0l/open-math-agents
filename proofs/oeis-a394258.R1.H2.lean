import OMAReductions.R_oeis_a394258_R1
import Mathlib

namespace L13A394258
open OMA.S_oeis_a394258

theorem prev_eq {m q N : ℕ} (hq : q.Prime) (hqm : q < m) (hmN : m ≤ N)
    (gap : ∀ p, q < p → p < N → ¬ p.Prime) : prevPrime m = q := by
  unfold prevPrime
  apply IsGreatest.csSup_eq
  refine ⟨⟨hq, hqm⟩, ?_⟩
  rintro p ⟨hp, hpm⟩
  by_contra h
  exact gap p (by omega) (by omega) hp

theorem bounds {m q N : ℕ} (h2 : 2 < m) (hN : N.Prime) (hqN : q < N) (h : prevPrime m = q) :
    q < m ∧ m ≤ N := by
  have hne : ({p : ℕ | p.Prime ∧ p < m}).Nonempty := ⟨2, Nat.prime_two, h2⟩
  have hbdd : BddAbove ({p : ℕ | p.Prime ∧ p < m}) := ⟨m, fun p hp => le_of_lt hp.2⟩
  have hmem := Nat.sSup_mem hne hbdd
  unfold prevPrime at h
  rw [h] at hmem
  refine ⟨hmem.2, ?_⟩
  by_contra hc
  have := le_csSup hbdd (show N ∈ ({p : ℕ | p.Prime ∧ p < m}) from ⟨hN, by omega⟩)
  omega

theorem pc32 : PrimeComplete 32 := by
  refine ⟨by norm_num, ?_⟩
  intro p r hp hr hrp hpd
  have h' : p ∣ 2*2*2*2*2 := by rw [show (2*2*2*2*2 : ℕ) = 32 by norm_num]; exact hpd
  simp only [hp.dvd_mul] at h'
  have hP : p ≤ 2 := by
    rcases h' with (((h' | h') | h') | h') | h' <;> (have := Nat.le_of_dvd (by norm_num) h'; omega)
  have hrP : r ≤ 2 := le_trans hrp hP
  interval_cases r <;> first | decide | (norm_num at hr)

theorem pc36 : PrimeComplete 36 := by
  refine ⟨by norm_num, ?_⟩
  intro p r hp hr hrp hpd
  have h' : p ∣ 2*2*3*3 := by rw [show (2*2*3*3 : ℕ) = 36 by norm_num]; exact hpd
  simp only [hp.dvd_mul] at h'
  have hP : p ≤ 3 := by
    rcases h' with ((h' | h') | h') | h' <;> (have := Nat.le_of_dvd (by norm_num) h'; omega)
  have hrP : r ≤ 3 := le_trans hrp hP
  interval_cases r <;> first | decide | (norm_num at hr)

theorem fib31 : fiber 31 = ({32, 36} : Set ℕ) := by
  ext m
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h2, hpc, hpp⟩
    obtain ⟨h1, h3⟩ := bounds h2 (by norm_num : Nat.Prime 37) (by norm_num) hpp
    interval_cases m
    · left; rfl
    · exact absurd (hpc.2 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hpc.2 17 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hpc.2 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · right; rfl
    · exact absurd (hpc.2 37 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · have gap : ∀ p, 31 < p → p < 37 → ¬ p.Prime := by
      intro p h1 h3
      interval_cases p <;> norm_num
    rintro (rfl | rfl)
    · exact ⟨by norm_num, pc32, prev_eq (by norm_num) (by norm_num) (by norm_num) gap⟩
    · exact ⟨by norm_num, pc36, prev_eq (by norm_num) (by norm_num) (by norm_num) gap⟩

theorem pc90 : PrimeComplete 90 := by
  refine ⟨by norm_num, ?_⟩
  intro p r hp hr hrp hpd
  have h' : p ∣ 2*3*3*5 := by rw [show (2*3*3*5 : ℕ) = 90 by norm_num]; exact hpd
  simp only [hp.dvd_mul] at h'
  have hP : p ≤ 5 := by
    rcases h' with ((h' | h') | h') | h' <;> (have := Nat.le_of_dvd (by norm_num) h'; omega)
  have hrP : r ≤ 5 := le_trans hrp hP
  interval_cases r <;> first | decide | (norm_num at hr)

theorem pc96 : PrimeComplete 96 := by
  refine ⟨by norm_num, ?_⟩
  intro p r hp hr hrp hpd
  have h' : p ∣ 2*2*2*2*2*3 := by rw [show (2*2*2*2*2*3 : ℕ) = 96 by norm_num]; exact hpd
  simp only [hp.dvd_mul] at h'
  have hP : p ≤ 3 := by
    rcases h' with ((((h' | h') | h') | h') | h') | h' <;> (have := Nat.le_of_dvd (by norm_num) h'; omega)
  have hrP : r ≤ 3 := le_trans hrp hP
  interval_cases r <;> first | decide | (norm_num at hr)

theorem fib89 : fiber 89 = ({90, 96} : Set ℕ) := by
  ext m
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h2, hpc, hpp⟩
    obtain ⟨h1, h3⟩ := bounds h2 (by norm_num : Nat.Prime 97) (by norm_num) hpp
    interval_cases m
    · left; rfl
    · exact absurd (hpc.2 13 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hpc.2 23 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hpc.2 31 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hpc.2 47 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hpc.2 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · right; rfl
    · exact absurd (hpc.2 97 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · have gap : ∀ p, 89 < p → p < 97 → ¬ p.Prime := by
      intro p h1 h3
      interval_cases p <;> norm_num
    rintro (rfl | rfl)
    · exact ⟨by norm_num, pc90, prev_eq (by norm_num) (by norm_num) (by norm_num) gap⟩
    · exact ⟨by norm_num, pc96, prev_eq (by norm_num) (by norm_num) (by norm_num) gap⟩

theorem pc480 : PrimeComplete 480 := by
  refine ⟨by norm_num, ?_⟩
  intro p r hp hr hrp hpd
  have h' : p ∣ 2*2*2*2*2*3*5 := by rw [show (2*2*2*2*2*3*5 : ℕ) = 480 by norm_num]; exact hpd
  simp only [hp.dvd_mul] at h'
  have hP : p ≤ 5 := by
    rcases h' with (((((h' | h') | h') | h') | h') | h') | h' <;> (have := Nat.le_of_dvd (by norm_num) h'; omega)
  have hrP : r ≤ 5 := le_trans hrp hP
  interval_cases r <;> first | decide | (norm_num at hr)

theorem pc486 : PrimeComplete 486 := by
  refine ⟨by norm_num, ?_⟩
  intro p r hp hr hrp hpd
  have h' : p ∣ 2*3*3*3*3*3 := by rw [show (2*3*3*3*3*3 : ℕ) = 486 by norm_num]; exact hpd
  simp only [hp.dvd_mul] at h'
  have hP : p ≤ 3 := by
    rcases h' with ((((h' | h') | h') | h') | h') | h' <;> (have := Nat.le_of_dvd (by norm_num) h'; omega)
  have hrP : r ≤ 3 := le_trans hrp hP
  interval_cases r <;> first | decide | (norm_num at hr)

theorem fib479 : fiber 479 = ({480, 486} : Set ℕ) := by
  ext m
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h2, hpc, hpp⟩
    obtain ⟨h1, h3⟩ := bounds h2 (by norm_num : Nat.Prime 487) (by norm_num) hpp
    interval_cases m
    · left; rfl
    · exact absurd (hpc.2 37 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hpc.2 241 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hpc.2 23 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hpc.2 11 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hpc.2 97 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · right; rfl
    · exact absurd (hpc.2 487 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · have gap : ∀ p, 479 < p → p < 487 → ¬ p.Prime := by
      intro p h1 h3
      interval_cases p <;> norm_num
    rintro (rfl | rfl)
    · exact ⟨by norm_num, pc480, prev_eq (by norm_num) (by norm_num) (by norm_num) gap⟩
    · exact ⟨by norm_num, pc486, prev_eq (by norm_num) (by norm_num) (by norm_num) gap⟩

theorem pc4608 : PrimeComplete 4608 := by
  refine ⟨by norm_num, ?_⟩
  intro p r hp hr hrp hpd
  have h' : p ∣ 2*2*2*2*2*2*2*2*2*3*3 := by rw [show (2*2*2*2*2*2*2*2*2*3*3 : ℕ) = 4608 by norm_num]; exact hpd
  simp only [hp.dvd_mul] at h'
  have hP : p ≤ 3 := by
    rcases h' with (((((((((h' | h') | h') | h') | h') | h') | h') | h') | h') | h') | h' <;> (have := Nat.le_of_dvd (by norm_num) h'; omega)
  have hrP : r ≤ 3 := le_trans hrp hP
  interval_cases r <;> first | decide | (norm_num at hr)

theorem pc4620 : PrimeComplete 4620 := by
  refine ⟨by norm_num, ?_⟩
  intro p r hp hr hrp hpd
  have h' : p ∣ 2*2*3*5*7*11 := by rw [show (2*2*3*5*7*11 : ℕ) = 4620 by norm_num]; exact hpd
  simp only [hp.dvd_mul] at h'
  have hP : p ≤ 11 := by
    rcases h' with ((((h' | h') | h') | h') | h') | h' <;> (have := Nat.le_of_dvd (by norm_num) h'; omega)
  have hrP : r ≤ 11 := le_trans hrp hP
  interval_cases r <;> first | decide | (norm_num at hr)

theorem fib4603 : fiber 4603 = ({4608, 4620} : Set ℕ) := by
  ext m
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h2, hpc, hpp⟩
    obtain ⟨h1, h3⟩ := bounds h2 (by norm_num : Nat.Prime 4621) (by norm_num) hpp
    interval_cases m
    · exact absurd (hpc.2 1151 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hpc.2 307 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hpc.2 47 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hpc.2 271 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · left; rfl
    · exact absurd (hpc.2 419 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hpc.2 461 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hpc.2 53 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hpc.2 1153 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hpc.2 659 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hpc.2 769 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hpc.2 71 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hpc.2 577 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hpc.2 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hpc.2 2309 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (hpc.2 149 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    · right; rfl
    · exact absurd (hpc.2 4621 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · have gap : ∀ p, 4603 < p → p < 4621 → ¬ p.Prime := by
      intro p h1 h3
      interval_cases p <;> norm_num
    rintro (rfl | rfl)
    · exact ⟨by norm_num, pc4608, prev_eq (by norm_num) (by norm_num) (by norm_num) gap⟩
    · exact ⟨by norm_num, pc4620, prev_eq (by norm_num) (by norm_num) (by norm_num) gap⟩

end L13A394258

theorem OMA.solution : OMA.R_oeis_a394258_R1.H2 := by
  rintro q (rfl | rfl | rfl | rfl)
  · rw [L13A394258.fib31]; exact Set.ncard_pair (by norm_num)
  · rw [L13A394258.fib89]; exact Set.ncard_pair (by norm_num)
  · rw [L13A394258.fib479]; exact Set.ncard_pair (by norm_num)
  · rw [L13A394258.fib4603]; exact Set.ncard_pair (by norm_num)
