import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1
import Mathlib

/-! A primitive ray is obstructed by a prime whose output multiplicity is not
divisible by the target exponent. For each normalized candidate retained by the
parent, the remaining problem is to find such a prime above seven after all
smaller support primes have passed. The local precision needed depends on N. -/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3

def H1 : Prop := ∀ N r : ℕ, 0<N →
    ((∃ c : ℕ, N=c^r) ↔ ∀ p ∈ N.primeFactors, r ∣ N.factorization p) ∧
    ((∃ c : ℕ, N=c^r) ↔ ∀ p ∈ N.primeFactors,
      ∃ x : ℕ, x^r ≡ N [MOD p^(N.factorization p+1)])

def H2 : Prop := ∀ a b i j r : ℕ,
    let N := a^i+b^j
    let c := Nat.nthRoot r N
    0<a → 0<b → 0<c → a.Coprime b →
    (i=4 ∨ (i.Prime ∧ Odd i)) → (j=4 ∨ (j.Prime ∧ Odd j)) →
    (r=4 ∨ (r.Prime ∧ Odd r)) → i<j →
    (a.Coprime c ∧ b.Coprime c) → (2 ≤ c ∧ 2 ≤ max a b) →
    ((j=4 → i=3) ∧ (i=4 → j.Prime ∧ 5≤j)) →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c)) →
    (Even c → (i=4 → b%8=7) ∧ (j=4 → a%8=7) ∧ (Odd i → Odd j → 8∣a+b)) →
    (r=4 → (Even a → Odd j → b%8=1) ∧ (Even b → Odd i → a%8=1)) →
    (∀ p ∈ N.primeFactors, p≤7 → r ∣ N.factorization p) →
    ∃ p ∈ N.primeFactors, 7<p ∧ ¬r ∣ N.factorization p

private theorem exponent_ne_zero {r:ℕ} (norm:r=4 ∨ (r.Prime ∧ Odd r)) : r≠0 := by
  rcases norm with rfl|⟨prime,_⟩
  · decide
  · exact prime.ne_zero

theorem residual_iff (detector : H1) : H2 ↔ OMA.R_BealConjecture_beal_conjecture_R3_H1_R1.H2 := by
  classical
  constructor
  · intro h a b c i j r ha hb hc co hi hj hr ij cp size ord parity mc mr eq
    have pos : 0<a^i+b^j := by positivity
    have marks := (detector _ r pos).1.mp ⟨c,eq⟩
    specialize h a b i j r
    dsimp only at h
    rw [show Nat.nthRoot r (a^i+b^j)=c by rw [eq,Nat.nthRoot_pow (exponent_ne_zero hr)]] at h
    obtain ⟨p, hp, _, bad⟩ := h ha hb hc co hi hj hr ij cp size ord parity mc mr
      (fun p hp _ => marks p hp)
    exact bad (marks p hp)
  · intro exclude a b i j r
    dsimp only
    intro ha hb hc co hi hj hr ij cp size ord parity mc mr small
    by_contra missing
    have pos : 0<a^i+b^j := by positivity
    have good : ∀ p ∈ (a^i+b^j).primeFactors, r ∣ (a^i+b^j).factorization p := by
      intro p hp
      by_cases low:p≤7
      · exact small p hp low
      · by_contra bad
        exact missing ⟨p,hp,by omega,bad⟩
    obtain ⟨c,eq⟩ := (detector _ r pos).1.mpr good
    have root : Nat.nthRoot r (a^i+b^j)=c := by rw [eq,Nat.nthRoot_pow (exponent_ne_zero hr)]
    rw [root] at hc cp size parity mc
    exact exclude a b c i j r ha hb hc co hi hj hr ij cp size ord parity mc mr eq

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1.H2 := fun detector => (residual_iff detector).mp

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3
