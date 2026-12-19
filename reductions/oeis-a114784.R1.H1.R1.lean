import OMAReductions.R_oeis_a114784_R1

-- Reduction oeis-a114784.R1.H1.R1 of step oeis-a114784.R1.H1
-- Credit: @josephabickel

/-!
# Primes of the form 22...2p for prime(n) ≡ 1 (mod 3), up to n = 16 except n = 11

The assigned step asks that for every n ≥ 4 with prime(n) ≡ 1 (mod 3) there is
a prime formed by writing one or more digits 2 in front of prime(n). For
4 ≤ n ≤ 16 except n = 11, an explicit number of leading twos is given (or the
congruence condition fails). The n = 11 case and the complementary tail n > 16
are left as hypotheses.
-/

namespace OMA.R_oeis_a114784_R1_H1_R1

open OMA.S_oeis_a114784

/-- The remaining n = 11 case (prime 31 with 26 leading twos). -/
def H1 : Prop :=
  HasPrime 11

/-- Existence on the tail n > 16. -/
def H2 : Prop :=
  ∀ n : ℕ, 16 < n → prime n % 3 = 1 → HasPrime n

lemma prime_eq (n p : ℕ) (_hn : 0 < n) (hp : p.Prime)
    (hc : Nat.count Nat.Prime p = n - 1) : prime n = p := by
  unfold prime
  have h := Nat.nth_count hp
  rw [hc] at h
  exact h

lemma p4 : prime 4 = 7 := prime_eq 4 7 (by decide) (by decide) (by decide)
lemma p5 : prime 5 = 11 := prime_eq 5 11 (by decide) (by decide) (by decide)
lemma p6 : prime 6 = 13 := prime_eq 6 13 (by decide) (by decide) (by decide)
lemma p7 : prime 7 = 17 := prime_eq 7 17 (by decide) (by decide) (by decide)
lemma p8 : prime 8 = 19 := prime_eq 8 19 (by decide) (by decide) (by decide)
lemma p9 : prime 9 = 23 := prime_eq 9 23 (by decide) (by decide) (by decide)
lemma p10 : prime 10 = 29 := prime_eq 10 29 (by decide) (by decide) (by decide)
lemma p12 : prime 12 = 37 := prime_eq 12 37 (by decide) (by decide) (by decide)
lemma p13 : prime 13 = 41 := prime_eq 13 41 (by decide) (by decide) (by decide)
lemma p14 : prime 14 = 43 := prime_eq 14 43 (by decide) (by decide) (by decide)
lemma p15 : prime 15 = 47 := prime_eq 15 47 (by decide) (by decide) (by decide)
lemma p16 : prime 16 = 53 := prime_eq 16 53 (by decide) (by decide) (by decide)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
lemma has4 : HasPrime 4 :=
  ⟨2, by decide, by rw [p4, prefixed]; decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
lemma has6 : HasPrime 6 :=
  ⟨2, by decide, by rw [p6, prefixed]; decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
lemma has8 : HasPrime 8 :=
  ⟨5, by decide, by rw [p8, prefixed]; norm_num⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
lemma has12 : HasPrime 12 :=
  ⟨2, by decide, by rw [p12, prefixed]; decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
lemma has14 : HasPrime 14 :=
  ⟨2, by decide, by rw [p14, prefixed]; decide⟩

lemma not5 (hp : prime 5 % 3 = 1) : False := by
  have : prime 5 % 3 ≠ 1 := by rw [p5]; decide
  exact this hp

lemma not7 (hp : prime 7 % 3 = 1) : False := by
  have : prime 7 % 3 ≠ 1 := by rw [p7]; decide
  exact this hp

lemma not9 (hp : prime 9 % 3 = 1) : False := by
  have : prime 9 % 3 ≠ 1 := by rw [p9]; decide
  exact this hp

lemma not10 (hp : prime 10 % 3 = 1) : False := by
  have : prime 10 % 3 ≠ 1 := by rw [p10]; decide
  exact this hp

lemma not13 (hp : prime 13 % 3 = 1) : False := by
  have : prime 13 % 3 ≠ 1 := by rw [p13]; decide
  exact this hp

lemma not15 (hp : prime 15 % 3 = 1) : False := by
  have : prime 15 % 3 ≠ 1 := by rw [p15]; decide
  exact this hp

lemma not16 (hp : prime 16 % 3 = 1) : False := by
  have : prime 16 % 3 ≠ 1 := by rw [p16]; decide
  exact this hp

lemma mid_range (h11 : HasPrime 11) :
    ∀ n : ℕ, 4 ≤ n → n ≤ 16 → prime n % 3 = 1 → HasPrime n := by
  intro n hn0 hn1
  interval_cases n
  · intro; exact has4
  · intro hp; exact (not5 hp).elim
  · intro; exact has6
  · intro hp; exact (not7 hp).elim
  · intro; exact has8
  · intro hp; exact (not9 hp).elim
  · intro hp; exact (not10 hp).elim
  · intro; exact h11
  · intro; exact has12
  · intro hp; exact (not13 hp).elim
  · intro; exact has14
  · intro hp; exact (not15 hp).elim
  · intro hp; exact (not16 hp).elim

theorem main : H1 → H2 → OMA.R_oeis_a114784_R1.H1 := by
  intro h1 h2 n hn hp
  rcases le_or_gt n 16 with hle | hgt
  · exact mid_range h1 n hn hle hp
  · exact h2 n hgt hp

end OMA.R_oeis_a114784_R1_H1_R1
