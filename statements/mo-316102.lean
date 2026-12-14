import Mathlib

/-!
# Odd positive roots of gl(m|n) and the Weyl group of the even part
Source: https://mathoverflow.net/questions/316102
The asker wants to know whether the set of odd positive roots of a basic classical Lie
superalgebra is invariant under the Weyl group W of the even part, and what
w . (sum of the odd positive roots) is.  We answer this completely for gl(m|n), for an
arbitrary Borel subalgebra.  A Borel subalgebra of gl(m|n) containing the diagonal Cartan
corresponds to a linear arrangement of the m + n basis symbols (the position function `r`
below is injective); the positive roots are `e a - e b` with `a` before `b`; the odd
roots are those with `a`, `b` of different parity (one epsilon, one delta).  W = S_m x S_n
permutes the epsilon and the delta coordinates separately.

Claim: the following are equivalent for an arbitrary Borel:
(1) the set of odd positive roots is W-invariant;
(2) the sum of the odd positive roots is W-fixed;
(3) all the epsilons come before all the deltas, or all the deltas before all the epsilons
    (the two "distinguished" Borel subalgebras).
-/

namespace OMA.S_mo_316102

/-- The weight lattice of gl(m|n): integer vectors indexed by the basis symbols. -/
abbrev Wt (m n : ℕ) := (Fin m ⊕ Fin n) → ℤ

/-- The basis weight of a symbol. -/
def e {m n : ℕ} (a : Fin m ⊕ Fin n) : Wt m n := Pi.single a 1

/-- The Weyl group `S_m × S_n` of the even part acts by permuting coordinates. -/
def act {m n : ℕ} (w : Equiv.Perm (Fin m) × Equiv.Perm (Fin n)) (v : Wt m n) : Wt m n :=
  v ∘ (Equiv.sumCongr w.1 w.2).symm

/-- The odd positive roots for the Borel subalgebra given by the arrangement `r`
(position of each symbol): `e a - e b` with `a` before `b` and `a`, `b` of different parity. -/
def oddPos {m n : ℕ} (r : Fin m ⊕ Fin n → ℕ) : Set (Wt m n) :=
  {v | ∃ a b, r a < r b ∧ a.isLeft ≠ b.isLeft ∧ v = e a - e b}

/-- The sum of the odd positive roots. -/
noncomputable def oddSum {m n : ℕ} (r : Fin m ⊕ Fin n → ℕ) : Wt m n :=
  ∑ a, ∑ b, if r a < r b ∧ a.isLeft ≠ b.isLeft then e a - e b else 0

theorem main : ∀ (m n : ℕ) (r : Fin m ⊕ Fin n → ℕ), Function.Injective r →
    (((∀ w : Equiv.Perm (Fin m) × Equiv.Perm (Fin n), act w '' oddPos r = oddPos r) ↔
        ((∀ i j, r (Sum.inl i) < r (Sum.inr j)) ∨ (∀ i j, r (Sum.inr j) < r (Sum.inl i)))) ∧
     ((∀ w : Equiv.Perm (Fin m) × Equiv.Perm (Fin n), act w (oddSum r) = oddSum r) ↔
        ((∀ i j, r (Sum.inl i) < r (Sum.inr j)) ∨ (∀ i j, r (Sum.inr j) < r (Sum.inl i))))) := by
  sorry

end OMA.S_mo_316102
