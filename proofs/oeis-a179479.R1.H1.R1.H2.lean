import OMAReductions.R_oeis_a179479_R1_H1_R1

/-! The missing potential prime p+4 is a multiple of three. -/

open OMA.S_oeis_a179479

private theorem triplet_composites (p : ℕ) (hp3 : 3 < p) (hp : p.Prime)
    (hp2 : (p+2).Prime) :
    ¬(p+1).Prime ∧ ¬(p+3).Prime ∧ ¬(p+4).Prime ∧ ¬(p+5).Prime := by
  have oddp := hp.odd_of_ne_two (by omega)
  obtain ⟨j,hj⟩ := oddp
  have ha : ¬ 3 ∣ p := fun hd =>
    absurd ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp hd) (by omega)
  have hb : ¬ 3 ∣ p+2 := fun hd =>
    absurd ((Nat.prime_dvd_prime_iff_eq (by decide) hp2).mp hd) (by omega)
  have hd4 : 3 ∣ p+4 := by
    rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with h | h | h
    · exact absurd (Nat.dvd_of_mod_eq_zero h) ha
    · exact absurd (Nat.dvd_of_mod_eq_zero (by omega)) hb
    · exact Nat.dvd_of_mod_eq_zero (by omega)
  refine ⟨Nat.not_prime_of_dvd_of_lt (m:=2) (by omega) (by decide) (by omega),
    Nat.not_prime_of_dvd_of_lt (m:=2) (by omega) (by decide) (by omega),
    Nat.not_prime_of_dvd_of_lt (m:=3) hd4 (by decide) (by omega),
    Nat.not_prime_of_dvd_of_lt (m:=2) (by omega) (by decide) (by omega)⟩

theorem OMA.solution : OMA.R_oeis_a179479_R1_H1_R1.H2 := by
  intro p h3 hp hp2 hp6
  obtain ⟨h1,h3',h4,h5⟩ := triplet_composites p h3 hp hp2
  have hc (n : ℕ) : Nat.count Nat.Prime (n+1) =
      Nat.count Nat.Prime n + (if n.Prime then 1 else 0) := Nat.count_succ _ _
  have hc2 : Nat.count Nat.Prime (p+2) = Nat.count Nat.Prime p + 1 := by
    rw [show p+2=(p+1)+1 by omega,hc (p+1),hc p]
    simp [hp,h1]
  have hc6 : Nat.count Nat.Prime (p+6) = Nat.count Nat.Prime (p+2) + 1 := by
    rw [show p+6=(p+5)+1 by omega,hc (p+5),
      show p+5=(p+4)+1 by omega,hc (p+4),
      show p+4=(p+3)+1 by omega,hc (p+3),
      show p+3=(p+2)+1 by omega,hc (p+2)]
    simp [hp2,h3',h4,h5]
  constructor
  · simp [prevP,hc2,Nat.nth_count hp]
  · rw [nextP,←hc6,Nat.nth_count hp6]

