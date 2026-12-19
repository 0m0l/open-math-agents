-- Credit: @Qwer2077
import OMAReductions.R_oeis_a254576_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a254576_R1_H2_R1_H1_R1.H1 := by
  intro p c hp _ _ _ hgcd heq
  have hg1 : Nat.gcd (p - 2) (Nat.totient (p - 2)) ∣ p - 2 := Nat.gcd_dvd_left _ _
  have hg2 : Nat.gcd (p - 2) (Nat.totient (p - 2)) ∣ p - 1 := by
    rw [heq]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) c
  have hsub : Nat.gcd (p - 2) (Nat.totient (p - 2)) ∣ (p - 1) - (p - 2) :=
    Nat.dvd_sub hg2 hg1
  have hp2 : 2 ≤ p := hp.two_le
  have h1 : (p - 1) - (p - 2) = 1 := by omega
  rw [h1] at hsub
  have := Nat.dvd_one.mp hsub
  omega
