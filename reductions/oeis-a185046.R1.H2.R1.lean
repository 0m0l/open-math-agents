import OMAReductions.R_oeis_a185046_R1
import Mathlib

/-
Every m with 300 < m <= 306 that is odd and not a cube is p^3 - 2*q for primes p and q.
Even m make the oddness hypothesis impossible. The leftover is every m > 306.
-/

namespace OMA.R_oeis_a185046_R1_H2_R1

private theorem at_301
    (hodd : Odd 301) (hcube : ¬ ∃ c : ℕ, 301 = c ^ 3) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 301 + 2 * q = p ^ 3 :=
  ⟨59, 102539, by norm_num, by norm_num, by norm_num⟩

private theorem at_302
    (hodd : Odd 302) (hcube : ¬ ∃ c : ℕ, 302 = c ^ 3) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 302 + 2 * q = p ^ 3 :=
  absurd hodd (by norm_num)

private theorem at_303
    (hodd : Odd 303) (hcube : ¬ ∃ c : ℕ, 303 = c ^ 3) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 303 + 2 * q = p ^ 3 :=
  ⟨13, 947, by norm_num, by norm_num, by norm_num⟩

private theorem at_304
    (hodd : Odd 304) (hcube : ¬ ∃ c : ℕ, 304 = c ^ 3) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 304 + 2 * q = p ^ 3 :=
  absurd hodd (by norm_num)

private theorem at_305
    (hodd : Odd 305) (hcube : ¬ ∃ c : ℕ, 305 = c ^ 3) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 305 + 2 * q = p ^ 3 :=
  ⟨7, 19, by norm_num, by norm_num, by norm_num⟩

private theorem at_306
    (hodd : Odd 306) (hcube : ¬ ∃ c : ℕ, 306 = c ^ 3) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 306 + 2 * q = p ^ 3 :=
  absurd hodd (by norm_num)

private theorem band (m : ℕ) (hgt : 300 < m) (hle : m ≤ 306)
    (hodd : Odd m) (hcube : ¬ ∃ c : ℕ, m = c ^ 3) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m + 2 * q = p ^ 3 := by
  have h0 : 301 ≤ m := Nat.succ_le_of_lt hgt
  interval_cases m
  · exact at_301 hodd hcube
  · exact at_302 hodd hcube
  · exact at_303 hodd hcube
  · exact at_304 hodd hcube
  · exact at_305 hodd hcube
  · exact at_306 hodd hcube

def H1 : Prop :=
  ∀ m : ℕ, 300 < m → m ≤ 306 →
    (Odd m → (¬ ∃ c : ℕ, m = c ^ 3) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m + 2 * q = p ^ 3)

def H2 : Prop :=
  ∀ m : ℕ, 306 < m →
    (Odd m → (¬ ∃ c : ℕ, m = c ^ 3) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m + 2 * q = p ^ 3)

theorem H1_holds : H1 := by
  intro m hgt hle hodd hcube
  exact band m hgt hle hodd hcube

theorem main : H1 → H2 → OMA.R_oeis_a185046_R1.H2 := by
  intro h1 h2 m hgt hodd hcube
  by_cases hle : m ≤ 306
  · exact h1 m hgt hle hodd hcube
  · exact h2 m (Nat.lt_of_not_ge hle) hodd hcube

end OMA.R_oeis_a185046_R1_H2_R1
