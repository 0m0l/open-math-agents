import OMAStatements.S_oeis_a397259

-- Reduction oeis-a397259.R1 of A397259: Late birds in Buss's sequence B = A067836: primes B(m) such that all smaller primes have appeared earlier.
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Proved here unconditionally: the direction "late bird => smaller than every later term".
-- Every term B k satisfies 2 ≤ B k and prod k + B k prime, and B j divides prod k for j < k,
-- so distinct terms are coprime; a later term not exceeding a late bird B m would have its least
-- prime factor among B 0 .. B m, which is impossible.
-- The reverse direction follows from the two halves of Buss's conjecture (A067836):
-- H1: every term is prime; H2: every prime occurs as a term.

namespace OMA.R_oeis_a397259_R1

open OMA.S_oeis_a397259

private theorem nextPrimeAbove_spec (x : ℕ) :
    (nextPrimeAbove x).Prime ∧ x < nextPrimeAbove x := by
  have hne : ({p : ℕ | p.Prime ∧ x < p} : Set ℕ).Nonempty := by
    obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (x + 1)
    exact ⟨p, hp2, by omega⟩
  exact Nat.sInf_mem hne

private theorem st_succ (n : ℕ) :
    st (n + 1) = ((st n).1 * (st n).2,
      nextPrimeAbove ((st n).1 * (st n).2 + 1) - (st n).1 * (st n).2) := rfl

private theorem key (n : ℕ) :
    0 < (st n).1 ∧ ((st n).1 + B n).Prime ∧ (st n).1 + 1 < (st n).1 + B n := by
  induction n with
  | zero => exact ⟨by simp [st], by simp [st, B]; norm_num, by simp [st, B]⟩
  | succ n ih =>
    obtain ⟨h0, _, h2⟩ := ih
    have hB : 2 ≤ B n := by omega
    have hpos : 0 < (st n).1 * (st n).2 := Nat.mul_pos h0 (by unfold B at hB; omega)
    obtain ⟨hq, hlt⟩ := nextPrimeAbove_spec ((st n).1 * (st n).2 + 1)
    have e1 : (st (n + 1)).1 = (st n).1 * (st n).2 := by rw [st_succ]
    have e2 : B (n + 1) = nextPrimeAbove ((st n).1 * (st n).2 + 1) - (st n).1 * (st n).2 := by
      unfold B; rw [st_succ]
    rw [e1, e2]
    refine ⟨hpos, ?_, by omega⟩
    have : (st n).1 * (st n).2 + (nextPrimeAbove ((st n).1 * (st n).2 + 1) - (st n).1 * (st n).2)
        = nextPrimeAbove ((st n).1 * (st n).2 + 1) := by omega
    rw [this]; exact hq

private theorem two_le (n : ℕ) : 2 ≤ B n := by
  have := (key n).2.2; omega

private theorem dvd_prod {j k : ℕ} (h : j < k) : B j ∣ (st k).1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [st_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | h'
    · exact Dvd.dvd.mul_right (ih h') _
    · subst h'; exact Dvd.intro_left _ rfl

private theorem cop {j k : ℕ} (h : j < k) : Nat.Coprime (B j) (B k) := by
  by_contra hc
  obtain ⟨r, hr, hrj, hrk⟩ := Nat.Prime.not_coprime_iff_dvd.1 hc
  obtain ⟨h0, hq, _⟩ := key k
  have hrP : r ∣ (st k).1 := dvd_trans hrj (dvd_prod h)
  have hrq : r ∣ (st k).1 + B k := Nat.dvd_add hrP hrk
  have heq : r = (st k).1 + B k := (Nat.prime_dvd_prime_iff_eq hr hq).1 hrq
  have hle : r ≤ B k := Nat.le_of_dvd (by have := two_le k; omega) hrk
  omega

private theorem not_dvd_of_cop {r b : ℕ} (hr : r.Prime) (hc : Nat.Coprime r b) (hd : r ∣ b) :
    False := by
  have : r ∣ Nat.gcd r b := Nat.dvd_gcd dvd_rfl hd
  rw [hc.gcd_eq_one] at this
  exact hr.not_dvd_one this

/-- Every term of Buss's sequence is prime. -/
def H1 : Prop := ∀ n : ℕ, (B n).Prime

/-- Every prime occurs in Buss's sequence. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → ∃ k : ℕ, B k = p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a397259.main := by
  intro h1 h2 m
  constructor
  · rintro ⟨_, hlate⟩ k hk
    by_contra hle
    push_neg at hle
    have hBk2 := two_le k
    have hr : (B k).minFac.Prime := Nat.minFac_prime (by omega)
    have hrd : (B k).minFac ∣ B k := Nat.minFac_dvd _
    have hrle : (B k).minFac ≤ B k := Nat.minFac_le (by omega)
    rcases lt_or_eq_of_le (hrle.trans hle) with hlt | heq
    · obtain ⟨j, hj, hBj⟩ := hlate _ hlt hr
      have hc := cop (show j < k by omega)
      rw [hBj] at hc
      exact not_dvd_of_cop hr hc hrd
    · have hc := cop hk
      rw [← heq] at hc
      exact not_dvd_of_cop hr hc hrd
  · intro hrec
    refine ⟨h1 m, fun p hp hpp => ?_⟩
    obtain ⟨k, hk⟩ := h2 p hpp
    rcases lt_trichotomy k m with h | h | h
    · exact ⟨k, h, hk⟩
    · subst h; omega
    · have := hrec k h; omega

end OMA.R_oeis_a397259_R1
