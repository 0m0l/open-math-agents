import OMAReductions.R_mo_302465_R1_H2_R2
import Mathlib

/-!
# Two witness constructions for the primitive four-square problem

Reduction mo-302465.R1.H2.R2.H2.R1, Z.-W. Sun, MathOverflow 302465.
Source: https://mathoverflow.net/questions/302465
Credit: @TheBeems

Parent board note #2974254 of @alinamuliak suggests a mod 3 sieve.
For n congruent to 1 we prove it by applying the parent Legendre theorem to
(n-9)/4. Two of the three coordinates must be multiples of three.
Independently, set x = 2^a and w = 1 + 4^a t. Completing this substitution
leaves a sum of two squares. This also works in the other residue classes.
For example a = 3, b = 7 + u^2 admits t = -1, y = 2u and z = 0.
-/

namespace OMA.R_mo_302465_R1_H2_R2_H2_R1

private lemma three_witness (n m u v w : ℕ) (hn : n = 4*m+9)
    (he : u^2+v^2+w^2=m) (hv : v % 3 = 0) (hw : w % 3 = 0) :
    ∃ w x y z : ℤ, x ≠ 0 ∧ (n : ℤ) = w^2 + x^2*(1 + 2*y^2 + 2*z^2) := by
  obtain ⟨i, hi⟩ := Nat.dvd_of_mod_eq_zero hv
  obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero hw
  refine ⟨2*(u : ℤ), 3, (i : ℤ)+j, (i : ℤ)-j, by norm_num, ?_⟩
  rw [hn, ← he, hi, hj]
  push_cast
  ring

private lemma mod_three (n : ℕ) (h64 : n % 64 = 1) (hbig : 9 ≤ n)
    (h3 : n % 3 = 1) : ∃ w x y z : ℤ, x ≠ 0 ∧ (n : ℤ) = w^2 + x^2*(1 + 2*y^2 + 2*z^2) := by
  let m := (n-9)/4
  have hn : n = 4*m+9 := by unfold m; omega
  have hm : m % 4 = 2 := by omega
  have rep : ∃ u v w : ℕ, u^2+v^2+w^2=m := by
    apply OMAmo302465R1H1Legendre.legendre_three_squares
    intro i j h
    cases i with
    | zero => simp at h; omega
    | succ i =>
      have hd : 4 ∣ m := ⟨4^i*(8*j+7), by rw [h, pow_succ]; ring⟩
      omega
  obtain ⟨u, v, w, he⟩ := rep
  have sq (x : ℕ) : (x^2 % 3 = 0 ∧ x % 3 = 0) ∨ x^2 % 3 = 1 := by
    rw [Nat.pow_mod]
    have tab : ∀ i : Fin 3, (i.val^2 % 3 = 0 ∧ i.val = 0) ∨ i.val^2 % 3 = 1 := by decide
    exact tab ⟨x % 3, by omega⟩
  have pairs : (v%3=0 ∧ w%3=0) ∨ (u%3=0 ∧ w%3=0) ∨ (u%3=0 ∧ v%3=0) := by
    have su := sq u
    have sv := sq v
    have sw := sq w
    omega
  rcases pairs with h | h | h
  · exact three_witness n m u v w hn he h.1 h.2
  · exact three_witness n m v u w hn (by linarith) h.1 h.2
  · exact three_witness n m w u v hn (by linarith) h.1 h.2

def H1 : Prop := ∀ n a b : ℕ, 3 ≤ a → n = 4^a*(8*b+7)+1 → Squarefree n →
    (¬ ∃ w x : ℤ, x ≠ 0 ∧ (n:ℤ)=w^2+x^2) →
    (∀ p q : ℕ, p%4=3 → 1<q → q%2=1 → ¬ (p*q)^2 ∣ n-16) →
    n % 3 = 0 →
    (¬ ∃ t y z : ℤ, 8*(b : ℤ)+6 = 2*t + 4^a*t^2 + 2*(y^2+z^2)) →
    ∃ w x y z : ℤ, x ≠ 0 ∧ (n : ℤ) = w^2 + x^2*(1 + 2*y^2 + 2*z^2)

def H2 : Prop := ∀ n a b : ℕ, 3 ≤ a → n = 4^a*(8*b+7)+1 → Squarefree n →
    (¬ ∃ w x : ℤ, x ≠ 0 ∧ (n:ℤ)=w^2+x^2) →
    (∀ p q : ℕ, p%4=3 → 1<q → q%2=1 → ¬ (p*q)^2 ∣ n-16) →
    n % 3 = 2 →
    (¬ ∃ t y z : ℤ, 8*(b : ℤ)+6 = 2*t + 4^a*t^2 + 2*(y^2+z^2)) →
    ∃ w x y z : ℤ, x ≠ 0 ∧ (n : ℤ) = w^2 + x^2*(1 + 2*y^2 + 2*z^2)

theorem main : H1 → H2 → OMA.R_mo_302465_R1_H2_R2.H2 := by
  intro h0 h2 n a b ha hn hsf hsum hdiv
  by_cases h3 : n % 3 = 1
  · have hd : 64 ∣ n-1 := by
      rw [hn, Nat.add_sub_cancel]
      exact dvd_mul_of_dvd_left (show 4^3 ∣ 4^a from pow_dvd_pow 4 ha) _
    have hbig : 9 ≤ n := by
      have hp : 4^3 ≤ (4:ℕ)^a := Nat.pow_le_pow_right (by decide) ha
      have hb : 7 ≤ 8*b+7 := by omega
      have := Nat.mul_le_mul hp hb
      norm_num at this
      omega
    exact mod_three n (by omega) hbig h3
  by_cases hs : ∃ t y z : ℤ, 8*(b : ℤ)+6 = 2*t + 4^a*t^2 + 2*(y^2+z^2)
  · obtain ⟨t, y, z, ht⟩ := hs
    refine ⟨1+4^a*t, 2^a, y, z, by positivity, ?_⟩
    have hp : ((2 : ℤ)^a)^2 = 4^a := by
      rw [← pow_mul, Nat.mul_comm, pow_mul] <;> norm_num
    rw [hn, hp]
    push_cast
    linear_combination (4 : ℤ)^a * ht
  rcases (show n % 3 = 0 ∨ n % 3 = 2 by omega) with h | h
  · exact h0 n a b ha hn hsf hsum hdiv h hs
  · exact h2 n a b ha hn hsf hsum hdiv h hs

end OMA.R_mo_302465_R1_H2_R2_H2_R1
