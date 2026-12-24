import OMAReductions.R_OeisA236998_conjecture_1_R2_H2_R1
import Mathlib.Tactic.Ring

/-!
# Normalize all three sums to the prime

A split of the prime into summands coprime to five with square totient product
works for the prime and for five times the prime. A split with twice-square
totient product works for twice the prime, since exactly one summand is even.
The scaled summands can have no prime factors above the original prime.
-/

namespace OMA.R_OeisA236998_conjecture_1_R2_H2_R1_H2_R1

private theorem scale_of_square {a b p d : ℕ}
    (ha : 0 < a) (hab : a < b) (hs : a + b = p) (hd : 0 < d) (hdp : d ≤ p)
    (hsq : IsSquare ((d * a).totient * (d * b).totient)) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = d * p ∧
      IsSquare (x.totient * y.totient) ∧
      ∀ q ∈ (x * y).primeFactors, q ≤ p := by
  refine ⟨d * a, d * b, Nat.mul_pos hd ha, Nat.mul_lt_mul_of_pos_left hab hd, ?_, hsq, ?_⟩
  · rw [← mul_add, hs]
  · intro q hq
    obtain ⟨hprime, hdiv, _⟩ := Nat.mem_primeFactors.mp hq
    have bound {u : ℕ} (hu : 0 < u) (hup : u ≤ p) (hdu : q ∣ d * u) : q ≤ p := by
      rcases hprime.dvd_mul.mp hdu with h | h
      · exact (Nat.le_of_dvd hd h).trans hdp
      · exact (Nat.le_of_dvd hu h).trans hup
    rcases hprime.dvd_mul.mp hdiv with h | h
    · exact bound ha (by omega) h
    · exact bound (by omega) (by omega) h

private theorem totient_double_product {a b : ℕ} (h : ¬ 2 ∣ a + b) :
    (2 * a).totient * (2 * b).totient = 2 * (a.totient * b.totient) := by
  by_cases ha : 2 ∣ a
  · have hb : ¬ 2 ∣ b := by omega
    rw [Nat.totient_mul_of_prime_of_dvd (by decide) ha,
      Nat.totient_mul_of_prime_of_not_dvd (by decide) hb]
    ring
  · have hb : 2 ∣ b := by omega
    rw [Nat.totient_mul_of_prime_of_not_dvd (by decide) ha,
      Nat.totient_mul_of_prime_of_dvd (by decide) hb]
    ring

/-- One split serves both the unscaled sum and the multiplier five. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 997 < p →
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = p ∧ ¬ 5 ∣ a ∧ ¬ 5 ∣ b ∧
      IsSquare (a.totient * b.totient)

/-- A twice-square product at the prime becomes a square after doubling. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 997 < p →
    ∃ a b s : ℕ, 0 < a ∧ a < b ∧ a + b = p ∧
      a.totient * b.totient = 2 * s ^ 2

theorem main : H1 → H2 → OMA.R_OeisA236998_conjecture_1_R2_H2_R1.H2 := by
  intro hs ht p c hp hpbig hc
  rcases hc with rfl | rfl | rfl
  · obtain ⟨a, b, ha, hab, hsum, _, _, hsq⟩ := hs p hp hpbig
    apply scale_of_square ha hab hsum (d := 1) (by omega) (by omega)
    simpa only [one_mul] using hsq
  · obtain ⟨a, b, s, ha, hab, hsum, htwice⟩ := ht p hp hpbig
    apply scale_of_square ha hab hsum (d := 2) (by omega) (by omega)
    have hodd : ¬ 2 ∣ a + b := by
      rw [hsum]
      exact (hp.odd_of_ne_two (by omega)).not_two_dvd_nat
    refine ⟨2 * s, ?_⟩
    rw [totient_double_product hodd, htwice]
    ring
  · obtain ⟨a, b, ha, hab, hsum, hna, hnb, s, hsquare⟩ := hs p hp hpbig
    apply scale_of_square ha hab hsum (d := 5) (by omega) (by omega)
    refine ⟨4 * s, ?_⟩
    rw [Nat.totient_mul_of_prime_of_not_dvd (by decide) hna,
      Nat.totient_mul_of_prime_of_not_dvd (by decide) hnb]
    calc
      (5 - 1) * a.totient * ((5 - 1) * b.totient) = 16 * (a.totient * b.totient) := by ring
      _ = _ := by rw [hsquare]; ring

end OMA.R_OeisA236998_conjecture_1_R2_H2_R1_H2_R1
