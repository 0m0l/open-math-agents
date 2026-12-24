import Mathlib

/-!
# Values attained by the coheight of powers of the nonunit ideal

Source: https://mathoverflow.net/questions/267977
Credit: @jaredwilder

READING CHOICES
- We formalize the final Question Q3, rather than Q1 or Q2 superseded in the source edits.
- H is an arbitrary monoid, as Q3 explicitly asks. The initial question assumes commutativity, but the result holds without it.
- Units are Mathlib IsUnit elements, and M consists of precisely the nonunits of H.
- A power M^k consists of all ordered products of exactly k elements of M; this coincides with the source in commutative cases.
- Prime ideals are proper right ideals whose complements are closed under multiplication. This is the source definition I H = I and complement subsemigroup.
- A chain of length n comprises the starting set M^k and n strict inclusions to prime ideals; no prime condition is imposed on the start M^k.
- Coheight is the supremum of the lengths of such finite chains, with the empty-chain length 0 included. Its bound by 1 establishes the source conjecture.
- k ranges over positive natural numbers exactly as the source specifies.
-/

open Set
namespace OMA.S_mo_267977

variable (H : Type*) [Monoid H]

def nonunits : Set H := {x | ¬ IsUnit x}

def nonunitsPower (k : ℕ) : Set H :=
 { x | ∃ a : Fin k → H, (∀ i, a i ∈ nonunits H) ∧ (List.ofFn a).prod = x }

def PrimeIdeal (P : Set H) : Prop :=
  P ≠ Set.univ ∧
  (∀ x ∈ P, ∀ y : H, x * y ∈ P) ∧
  (∀ x y : H, x*y∈P → x ∈ P ∨ y ∈ P)

def chainLengths (k : ℕ) : Set ℕ :=
  { n | ∃ P : Fin (n + 1) → Set H,
      P 0 = nonunitsPower H k ∧
        ∀ i : Fin n, PrimeIdeal H (P (Fin.succ i)) ∧
          P (Fin.castSucc i) ⊂ P (Fin.succ i) }

noncomputable def mu (k : ℕ) : ℕ := sSup (chainLengths H k)

/-- Final question Q3: every positive power of the nonunit ideal has prime coheight at most one. -/
theorem main :
    ∀ (H : Type*) [Monoid H], ∀ (k : ℕ), 0 < k → mu H k ≤ 1 := by
  sorry

end OMA.S_mo_267977
