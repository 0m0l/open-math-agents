import OMAStatements.S_mse_3206134
import Mathlib

/-!
# Periodic trailing digits and a leading block test

For k digits the product has a uniform eventual period in the length,
regardless of common factors with the base. This gives a test using only
the two progression parameters modulo 10^k and a bounded representative
of the length. The other input to the test is the leading k digits.
H4, asserting a mismatch by the halfway point, remains open.
-/

namespace OMA.R_mse_3206134_R4

open Finset OMA.S_mse_3206134

/-- Uniform block idempotence, also for nonunits. -/
def H1 : Prop :=
  ∀ a d k : ℕ,
    let B := ∏ i ∈ range (40*10^k), (a+i*d)
    B*B ≡ B [MOD 10^k]

/-- Shorten the progression to fewer than two blocks and reduce both
parameters, preserving the trailing k digits. -/
def H2 : Prop :=
  ∀ n a d k : ℕ,
    let T := 40*10^k
    let B := ∏ i ∈ range T, (a+i*d)
    B*B ≡ B [MOD 10^k] →
    let m := if n < T then n else T+n%T
    m < 2*T ∧ (∏ i ∈ range n, (a+i*d)) ≡
      (∏ i ∈ range m, (a%10^k+i*(d%10^k))) [MOD 10^k]

/-- Recover the trailing residue by reversing the leading block. -/
def H3 : Prop :=
  ∀ P k : ℕ, IsPalindrome P → k ≤ (Nat.digits 10 P).length →
    P % 10^k = Nat.ofDigits 10
      (((Nat.digits 10 P).drop ((Nat.digits 10 P).length-k)).reverse)

/-- The first discrepancy occurs within the first half of the digits. -/
def H4 : Prop :=
  ∀ n a d : ℕ, 6 ≤ n → 1 ≤ a → 1 ≤ d →
    let P := ∏ i ∈ range n, (a+i*d)
    let L := (Nat.digits 10 P).length
    ∃ k : ℕ, 1 ≤ k ∧ 2*k ≤ L ∧
      let T := 40*10^k
      let m := if n < T then n else T+n%T
      m < 2*T ∧ (∏ i ∈ range m, (a%10^k+i*(d%10^k))) % 10^k ≠
        Nat.ofDigits 10 (((Nat.digits 10 P).drop (L-k)).reverse)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mse_3206134.main := by
  intro block shorten mirror mismatch n a d hn ha hd pal
  obtain ⟨k,_,hl,_,ne⟩ := mismatch n a d hn ha hd
  have eq := (shorten n a d k (block a d k)).2
  exact ne (Eq.trans (Nat.ModEq.symm eq) (mirror _ k pal (by omega)))

end OMA.R_mse_3206134_R4
