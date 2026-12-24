import OMAReductions.R_OeisA135508_conjecture_R2_H2_R1
import Mathlib

-- Reduction OeisA135508.conjecture.R2.H2.R1.H2.R1
-- Credit: @neurofoo
-- Source: https://oeis.org/A135508
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA135508.conjecture.R2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA135508.conjecture.R2.H2.R1.lean

/-!
# Two successive prime tests for balanced semiprimes

Suppose neither q nor r divides x(qr). Consider any prime s between 7
and qr for which q or r divides s+2. Every divisor of x(s−3) must be
coprime to s−2, since otherwise s+2 would divide x(s).

In particular s−2 must be coprime to x(4) = 60. The same argument
one level earlier adds a second test. If 7 ≤ t ≤ s−3 is prime and
t−2 has a common factor with 60, then t+2 divides x(s−3), so even
t+2 must be coprime to s−2. This catches primes s for which the first
test alone is inconclusive. For instance s=331 has gcd(329,60)=1,
but t=47 has gcd(45,60)=15 and gcd(329,49)=7.

The remaining two statements use only finite arithmetic, with no
recurrence. The smaller factor is at least 23 and its residue modulo 3
determines which progression can supply a witness at multiplier 1.
-/

namespace OMA.R_OeisA135508_conjecture_R2_H2_R1_H2_R1

open OeisA135508
open OMA.R_OeisA135508_conjecture_R2 (x_succ_mul_a divides_later target_of_noncoprime)

lemma from_divisor {s n d : ℕ} (hs : s.Prime) (lo : 7 ≤ s) (hi : s ≤ n)
    (hd : d ∣ x (s-3)) (hit : ¬ d.Coprime (s-2)) : s+2 ∣ x n := by
  have bad : ¬ (x (s-3)).Coprime (s-2) := by
    intro hc
    have hg := Nat.dvd_gcd ((Nat.gcd_dvd_left d (s-2)).trans hd) (Nat.gcd_dvd_right d (s-2))
    rw [hc.gcd_eq_one] at hg
    apply hit
    exact Nat.eq_one_of_dvd_one hg
  have ha := target_of_noncoprime hs (by omega) bad
  have step := x_succ_mul_a (s-1) (by omega)
  rw [Nat.sub_add_cancel hs.one_le, ha] at step
  apply divides_later hs.pos hi
  rw [step]
  exact dvd_mul_left _ _

lemma from_sixty {s n : ℕ} (hs : s.Prime) (lo : 7 ≤ s) (hi : s ≤ n)
    (hit : ¬ Nat.Coprime 60 (s-2)) : s+2 ∣ x n := by
  have base : 60 ∣ x 4 := by decide
  exact from_divisor hs lo hi (divides_later (by decide : 1 ≤ 4) (by omega) base) hit

lemma forced_tests {q r : ℕ} (absent : ¬ (q ∣ x (q*r) ∨ r ∣ x (q*r)))
    (s : ℕ) (hs : s.Prime) (lo : 7 ≤ s) (hi : s ≤ q*r)
    (link : q ∣ s+2 ∨ r ∣ s+2) :
    Nat.Coprime 60 (s-2) ∧ ∀ t : ℕ, t.Prime → 7 ≤ t → t+3 ≤ s →
      ¬ Nat.Coprime 60 (t-2) → Nat.Coprime (t+2) (s-2) := by
  have missing : ¬ s+2 ∣ x (q*r) := by
    intro h
    exact absent (link.imp (fun hq => hq.trans h) (fun hr => hr.trans h))
  constructor
  · by_contra hn
    exact missing (from_sixty hs lo hi hn)
  · intro t ht low high hit
    by_contra hn
    have hd : t+2 ∣ x (s-3) := from_sixty ht low (by omega) hit
    exact missing (from_divisor hs lo hi hd hn)

set_option maxHeartbeats 500000 in
lemma large_left {q r : ℕ} (hq : q.Prime) (h5 : 5 ≤ q) (order : q ≤ r)
    (absent : ¬ (q ∣ x (q*r) ∨ r ∣ x (q*r))) : 23 ≤ q := by
  have lower : q*q ≤ q*r := Nat.mul_le_mul_left q order
  have ex (s : ℕ) (hs : s.Prime) (lo : 7 ≤ s) (hi : s ≤ q*q)
      (hd : q ∣ s+2) (hbad : ¬ Nat.Coprime 60 (s-2)) : False :=
    hbad (forced_tests absent s hs lo (hi.trans lower) (Or.inl hd)).1
  by_contra! hsmall
  have only : ∀ i : Fin 23, 5 ≤ i.val → i.val.Prime →
      i.val = 5 ∨ i.val = 7 ∨ i.val = 11 ∨ i.val = 13 ∨ i.val = 17 ∨ i.val = 19 := by decide
  have casesQ : q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 :=
    only ⟨q,hsmall⟩ h5 hq
  rcases casesQ with h | h | h | h | h | h
  · subst q
    exact absent (Or.inl (divides_later (by decide : 1 ≤ 4) (by omega)
      (by decide : 5 ∣ x 4)))
  · subst q
    exact ex 47 (by decide) (by decide) (by decide) (by decide) (by decide)
  · subst q
    exact ex 53 (by decide) (by decide) (by decide) (by decide) (by decide)
  · subst q
    exact ex 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  · subst q
    exact ex 83 (by decide) (by decide) (by decide) (by decide) (by decide)
  · subst q
    exact ex 17 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The smaller prime is 1 modulo three. -/
def H1 : Prop :=
  ∀ q r : ℕ, q.Prime → r.Prime → 23 ≤ q → q < r → r < q^2 →
    q % 3 = 1 → r % 3 = 2 → (q*r+2).Prime → ¬ r ∣ q^2+2 →
    (∀ s : ℕ, s.Prime → 7 ≤ s → s ≤ q*r → (q ∣ s+2 ∨ r ∣ s+2) →
      Nat.Coprime 60 (s-2) ∧ ∀ t : ℕ, t.Prime → 7 ≤ t → t+3 ≤ s →
        ¬ Nat.Coprime 60 (t-2) → Nat.Coprime (t+2) (s-2)) → False

/-- The smaller prime is 2 modulo three. -/
def H2 : Prop :=
  ∀ q r : ℕ, q.Prime → r.Prime → 23 ≤ q → q < r → r < q^2 →
    q % 3 = 2 → r % 3 = 1 → (q*r+2).Prime → ¬ r ∣ q^2+2 →
    (∀ s : ℕ, s.Prime → 7 ≤ s → s ≤ q*r → (q ∣ s+2 ∨ r ∣ s+2) →
      Nat.Coprime 60 (s-2) ∧ ∀ t : ℕ, t.Prime → 7 ≤ t → t+3 ≤ s →
        ¬ Nat.Coprime 60 (t-2) → Nat.Coprime (t+2) (s-2)) → False

lemma orientations {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (h5 : 5 ≤ q)
    (le : q ≤ r) (hp : (q*r+2).Prime) :
    q % 3 = 1 ∧ r % 3 = 2 ∨ q % 3 = 2 ∧ r % 3 = 1 := by
  have res (v : ℕ) (hv : v.Prime) (big : 3 < v) : v % 3 = 1 ∨ v % 3 = 2 := by
    have hn : ¬ 3 ∣ v := by
      intro hd
      have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hv).mp hd
      omega
    omega
  have lower := Nat.mul_le_mul h5 (h5.trans le)
  have hp' := res (q*r+2) hp (by omega)
  have hx : q*r % 3 = (q%3)*(r%3) % 3 := Nat.mul_mod q r 3
  rcases res q hq (by omega) with hq' | hq' <;>
    rcases res r hr (by omega) with hr' | hr' <;> rw [hq', hr'] at hx <;> omega

theorem main : H1 → H2 → OMA.R_OeisA135508_conjecture_R2_H2_R1.H2 := by
  intro h1 h2 q r hq hr h5 order upper hp hsq
  by_contra absent
  have h23 := large_left hq h5 order absent
  have tests := forced_tests absent
  rcases orientations hq hr h5 order hp with ⟨hq', hr'⟩ | ⟨hq', hr'⟩
  · exact h1 q r hq hr h23 (by omega) upper hq' hr' hp hsq tests
  · exact h2 q r hq hr h23 (by omega) upper hq' hr' hp hsq tests

end OMA.R_OeisA135508_conjecture_R2_H2_R1_H2_R1
