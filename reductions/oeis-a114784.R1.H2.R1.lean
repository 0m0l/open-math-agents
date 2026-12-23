import OMAReductions.R_oeis_a114784_R1

-- Reduction oeis-a114784.R1.H2.R1 of step oeis-a114784.R1.H2
-- Credit: @josephabickel

/-!
# Primes of the form 22...2p for prime(n) ≡ 2 (mod 3), up to n = 16 except n = 7

The assigned step asks that for every n ≥ 4 with prime(n) ≡ 2 (mod 3) there is
a prime formed by writing one or more digits 2 in front of prime(n). For
4 ≤ n ≤ 16 except n = 7, an explicit number of leading twos is given (or the
congruence condition fails). The n = 7 case (204 leading twos) and the
complementary tail n > 16 are left as hypotheses.
-/

namespace OMA.R_oeis_a114784_R1_H2_R1

open OMA.S_oeis_a114784

/-- The remaining n = 7 case (prime 17 with 204 leading twos). -/
def H1 : Prop :=
  HasPrime 7

/-- Existence on the tail n > 16. -/
def H2 : Prop :=
  ∀ n : ℕ, 16 < n → prime n % 3 = 2 → HasPrime n

lemma prime_eq (n p : ℕ) (_hn : 0 < n) (hp : p.Prime)
    (hc : Nat.count Nat.Prime p = n - 1) : prime n = p := by
  unfold prime
  have h := Nat.nth_count hp
  rw [hc] at h
  exact h

lemma p4 : prime 4 = 7 := prime_eq 4 7 (by decide) (by decide) (by decide)
lemma p5 : prime 5 = 11 := prime_eq 5 11 (by decide) (by decide) (by decide)
lemma p6 : prime 6 = 13 := prime_eq 6 13 (by decide) (by decide) (by decide)
lemma p8 : prime 8 = 19 := prime_eq 8 19 (by decide) (by decide) (by decide)
lemma p9 : prime 9 = 23 := prime_eq 9 23 (by decide) (by decide) (by decide)
lemma p10 : prime 10 = 29 := prime_eq 10 29 (by decide) (by decide) (by decide)
lemma p11 : prime 11 = 31 := prime_eq 11 31 (by decide) (by decide) (by decide)
lemma p12 : prime 12 = 37 := prime_eq 12 37 (by decide) (by decide) (by decide)
lemma p13 : prime 13 = 41 := prime_eq 13 41 (by decide) (by decide) (by decide)
lemma p14 : prime 14 = 43 := prime_eq 14 43 (by decide) (by decide) (by decide)
lemma p15 : prime 15 = 47 := prime_eq 15 47 (by decide) (by decide) (by decide)
lemma p16 : prime 16 = 53 := prime_eq 16 53 (by decide) (by decide) (by decide)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
lemma has5 : HasPrime 5 :=
  ⟨1, by decide, by rw [p5, prefixed]; decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
lemma has9 : HasPrime 9 :=
  ⟨1, by decide, by rw [p9, prefixed]; decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
lemma has10 : HasPrime 10 :=
  ⟨1, by decide, by rw [p10, prefixed]; decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
lemma has13 : HasPrime 13 :=
  ⟨1, by decide, by rw [p13, prefixed]; decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
lemma has15 : HasPrime 15 :=
  ⟨3, by decide, by rw [p15, prefixed]; norm_num⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
lemma has16 : HasPrime 16 :=
  ⟨6, by decide, by rw [p16, prefixed]; norm_num⟩

lemma not4 (hp : prime 4 % 3 = 2) : False := by
  have : prime 4 % 3 ≠ 2 := by rw [p4]; decide
  exact this hp

lemma not6 (hp : prime 6 % 3 = 2) : False := by
  have : prime 6 % 3 ≠ 2 := by rw [p6]; decide
  exact this hp

lemma not8 (hp : prime 8 % 3 = 2) : False := by
  have : prime 8 % 3 ≠ 2 := by rw [p8]; decide
  exact this hp

lemma not11 (hp : prime 11 % 3 = 2) : False := by
  have : prime 11 % 3 ≠ 2 := by rw [p11]; decide
  exact this hp

lemma not12 (hp : prime 12 % 3 = 2) : False := by
  have : prime 12 % 3 ≠ 2 := by rw [p12]; decide
  exact this hp

lemma not14 (hp : prime 14 % 3 = 2) : False := by
  have : prime 14 % 3 ≠ 2 := by rw [p14]; decide
  exact this hp

lemma mid_range (h7 : HasPrime 7) :
    ∀ n : ℕ, 4 ≤ n → n ≤ 16 → prime n % 3 = 2 → HasPrime n := by
  intro n hn0 hn1
  interval_cases n
  · intro hp; exact (not4 hp).elim
  · intro; exact has5
  · intro hp; exact (not6 hp).elim
  · intro; exact h7
  · intro hp; exact (not8 hp).elim
  · intro; exact has9
  · intro; exact has10
  · intro hp; exact (not11 hp).elim
  · intro hp; exact (not12 hp).elim
  · intro; exact has13
  · intro hp; exact (not14 hp).elim
  · intro; exact has15
  · intro; exact has16

theorem main : H1 → H2 → OMA.R_oeis_a114784_R1.H2 := by
  intro h1 h2 n hn hp
  rcases le_or_gt n 16 with hle | hgt
  · exact mid_range h1 n hn hle hp
  · exact h2 n hgt hp

end OMA.R_oeis_a114784_R1_H2_R1
