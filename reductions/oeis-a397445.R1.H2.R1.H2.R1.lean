import OMAReductions.R_oeis_a397445_R1_H2_R1
import Mathlib

/-! A sufficient modular criterion. When n/2 < p < n is prime, the
two diagonal blocks have sizes 2(n-p) and 2p-n. The lower left block
vanishes by a factorial divisibility argument. The proposed supply of
useful primes in that interval is a stronger hypothesis, not a converse. -/

namespace OMA.R_oeis_a397445_R1_H2_R1_H2_R1
open OMA.S_oeis_a397445

def H1 : Prop :=
  ∀ n p : ℕ, p.Prime →
    let edge (i : Fin n) := i.val < n-p ∨ p ≤ i.val
    let M := (krawtchouk n).map (· % (p:ℤ))
    let l := fun i : {i // edge i} => i.val
    let r := fun i : {i // ¬edge i} => i.val
    (krawtchouk n).permanent ≡
      (M.submatrix l l).permanent * (M.submatrix r r).permanent [ZMOD (p:ℤ)]

/-- The first order not already covered by the binary-power family. -/
def H2 : Prop := (krawtchouk 21).permanent % 17 = 1

/-- Seek a prime for which both smaller blocks survive. -/
def H3 : Prop :=
  ∀ n : ℕ, 37 ≤ n → n % 8 = 5 → (¬ ∃ h : ℕ, 3 ≤ h ∧ n+3 = 2^h) →
    ∃ p : ℕ, p.Prime ∧ p < n ∧ n < 2*p ∧
    let edge (i : Fin n) := i.val < n-p ∨ p ≤ i.val
    let M := (krawtchouk n).map (· % (p:ℤ))
    let l := fun i : {i // edge i} => i.val
    let r := fun i : {i // ¬edge i} => i.val
    ((M.submatrix l l).permanent * (M.submatrix r r).permanent) % (p:ℤ) ≠ 0

theorem main : H1 → H2 → H3 → OMA.R_oeis_a397445_R1_H2_R1.H2 := by
  intro splitPrime first large n hn he hz
  by_cases h : 37 ≤ n
  · obtain ⟨p,hp,_,_,hm⟩ := large n h hn he
    have hh := splitPrime n p hp
    rw [hz] at hh
    apply hm
    exact Eq.trans (Eq.symm hh) (Int.zero_emod _)
  have h₅ : n ≠ 5 := fun h => he ⟨3,by decide,by omega⟩
  have h₁₃ : n ≠ 13 := fun h => he ⟨4,by decide,by omega⟩
  have h₂₉ : n ≠ 29 := fun h => he ⟨5,by decide,by omega⟩
  have : n = 21 := by omega
  subst n
  change (krawtchouk 21).permanent % 17 = 1 at first
  exact (by decide : (0:ℤ)%17 ≠ 1) ((congrArg (· % 17) hz.symm).trans first)

end OMA.R_oeis_a397445_R1_H2_R1_H2_R1
