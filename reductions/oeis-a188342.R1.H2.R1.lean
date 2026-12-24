import OMAReductions.R_oeis_a188342_R1

/-!
Comparison via a consecutive prime block with at most one omission.
The witness condition only needs a size bound against that block, or
an inequality with a power of the divisor sum for exceptional small primes.
-/

namespace OMA.R_oeis_a188342_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ (S : Finset ℕ) (p h : ℕ), p ∈ S → (∀ r ∈ S, p ≤ r) → 3 ≤ p →
    (∀ r ∈ S, Nat.Prime r) →
    (∀ a ∈ S, ∀ b ∈ S, ∀ r : ℕ, Nat.Prime r → a < r → r < b → r ≠ h → r ∈ S) →
    2 * (∏ r ∈ S, r) < (∏ r ∈ S, (r+1)) →
    ∀ D : Finset ℕ, D.card = S.card → (∀ r ∈ D, Nat.Prime r) →
      (∏ r ∈ D, (r+1)) ≤ 2 * (∏ r ∈ D, r) →
      ∀ q ∈ D, (∏ r ∈ S, r) < (∏ r ∈ D, r) ∧
        9 * p * (∏ r ∈ S, r) < 16 * q * (∏ r ∈ D, r)

def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∃ T : Finset ℕ, T.card = n ∧
    (∀ p ∈ T, Nat.Prime p ∧ Odd p) ∧
    2 * (∏ p ∈ T, p) < (∏ p ∈ T, (p+1)) ∧
    (∀ q ∈ T, (∏ p ∈ T.erase q, (p+1)) ≤ 2 * (∏ p ∈ T.erase q, p)) ∧
    ∃ (S : Finset ℕ) (p h : ℕ), S.card = n ∧ p ∈ S ∧ (∀ r ∈ S, p ≤ r) ∧ 3 ≤ p ∧
      (∀ r ∈ S, Nat.Prime r) ∧
      (∀ a ∈ S, ∀ b ∈ S, ∀ r : ℕ, Nat.Prime r → a < r → r < b → r ≠ h → r ∈ S) ∧
      2 * (∏ r ∈ S, r) < (∏ r ∈ S, (r+1)) ∧
      ∀ q : ℕ, Nat.Prime q → Odd q →
        (∏ r ∈ T, r) ≤ q * (∏ r ∈ S, r) ∨
        16 * (∏ r ∈ T, r) ≤ 9 * p * (∏ r ∈ S, r) ∨
        ∃ j : ℕ, ∀ D : Finset ℕ, D.card = n → (∀ r ∈ D, Nat.Prime r ∧ Odd r) →
          q ∈ D → (∏ r ∈ T, r) * (2 * (∏ r ∈ D, r))^j <
            (q * (∏ r ∈ D, r)) * (∏ r ∈ D, (r+1))^j

theorem main : H1 → H2 → OMA.R_oeis_a188342_R1.H2 := by
  intro cmp build n hn
  obtain ⟨T,ct,ht,at',et,S,p,h,cs,ps,mi,hp,sp,block,as',bound⟩ := build n hn
  refine ⟨T,ct,ht,at',et,?_⟩
  intro D cd hd defic q hq
  obtain ⟨l,r⟩ := cmp S p h ps mi hp sp block as' D (cd.trans cs.symm)
    (fun x hx => (hd x hx).1) defic q hq
  rcases bound q (hd q hq).1 (hd q hq).2 with e|e|⟨j,e⟩
  · exact lt_of_le_of_lt e (Nat.mul_lt_mul_of_pos_left l (hd q hq).1.pos)
  · have u := lt_of_le_of_lt e r
    rw [mul_assoc 16 q] at u
    exact lt_of_mul_lt_mul_left u (by decide)
  · by_contra! hle
    exact (e D cd hd hq).not_ge (Nat.mul_le_mul hle (Nat.pow_le_pow_left defic j))

end OMA.R_oeis_a188342_R1_H2_R1
