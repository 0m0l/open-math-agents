import OMAReductions.R_OeisA231577_conjecture_R1_H2_R1

/-!
Split of the verified range 20004 < n ≤ 100000 of A231577 (some x with 2^x + y(y+1)/2 prime, y = n - x).

H1 and H2 are the two halves of the range without five inputs. For every input of H1 and H2 the
least witness has at most 3946 bits, and its primality can be certified in pieces that fit the
limits of a proof file: order certificates below 300 bits and chains of elliptic curve
certificates above. These two parts are split further in later reductions.

H3 collects the five inputs 25291, 28348, 38891, 48568 and 61943. Their least witnesses are
x = 5106, 4874, 4786, 4631 and 7149, probable primes of 1395 to 2153 decimal digits for which PARI/GP
produces elliptic curve certificates (156 to 215 links). Checking such a chain with the kernel checker
used for the sibling range needs far more memory than a single check allows, so H3 is a finite but
presently much heavier computation than H1 and H2.
-/

namespace OMA.R_OeisA231577_conjecture_R1_H2_R1_H2_R1

/-- The lower half of the range, without three inputs with very large witnesses. -/
def H1 : Prop :=
  ∀ n : ℕ, 20004 < n → n ≤ 60000 → n ∉ ([25291, 28348, 38891, 48568] : List ℕ) → 0 < OeisA231577.a n

/-- The upper half of the range, without one input with a very large witness. -/
def H2 : Prop :=
  ∀ n : ℕ, 60000 < n → n ≤ 100000 → n ∉ ([61943] : List ℕ) → 0 < OeisA231577.a n

/-- The five inputs whose least witnesses are primes of 1395 to 2153 decimal digits (x = 5106, 4874, 4786, 4631, 7149). -/
def H3 : Prop :=
  ∀ n ∈ ([25291, 28348, 38891, 48568, 61943] : List ℕ), 0 < OeisA231577.a n

theorem main : H1 → H2 → H3 → OMA.R_OeisA231577_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 h3 n lo hi
  by_cases hx : n ∈ ([25291, 28348, 38891, 48568, 61943] : List ℕ)
  · exact h3 n hx
  by_cases c1 : n ≤ 60000
  · exact h1 n (by omega) c1 (fun hm => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm hx; omega)
  exact h2 n (by omega) hi (fun hm => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm hx; omega)

end OMA.R_OeisA231577_conjecture_R1_H2_R1_H2_R1
