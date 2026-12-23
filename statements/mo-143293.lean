import Mathlib

/-!
Source: https://mathoverflow.net/questions/143293

The question asks whether the adjoint Chevalley–Eilenberg cochains of a
finite-dimensional unimodular Lie algebra admit a multiplication for
which the Nijenhuis–Richardson bracket is a Batalin–Vilkovisky bracket.

Unimodularity over a characteristic-zero field is trace zero for every
adjoint endomorphism. The degree-p adjoint cochains are alternating
p-linear maps with values in the Lie algebra. Insertion sums over
permutations, with the internal factorials dividing out repetitions
of each unshuffle. The grading is the usual cochain grading, so the
bracket and the BV operator have degree minus one. The BV conditions
use a degree-zero graded-commutative associative product and the
derived-bracket Leibniz rule, and allow any square-zero BV operator.
This includes the operator proposed from homology and does not require
a unit or compatibility with the Chevalley–Eilenberg differential.

The MathOverflow reply uses symmetric-algebra coefficients instead
and does not settle the claim about adjoint coefficients.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_143293

open scoped DirectSum BigOperators

section

variable (k g : Type) [Field k] [AddCommGroup g] [Module k g]

abbrev Cochain (p : ℕ) := AlternatingMap k g g (Fin p)

abbrev A := ⨁ p : ℕ, Cochain k g p

noncomputable def slot (p : ℕ) : Cochain k g p →ₗ[k] A k g :=
  DirectSum.lof k ℕ (Cochain k g) p

def value {r : ℕ} (a : Fin r → g) (i : ℕ) : g :=
  if hi : i < r then a ⟨i, hi⟩ else 0

noncomputable def insert (p q r : ℕ) (a : Cochain k g p) (b : Cochain k g q)
    (v : Fin r → g) : g :=
  if p = 0 then 0 else
    ((Nat.factorial (p - 1) : k) * (Nat.factorial q : k))⁻¹ •
      ∑ σ : Equiv.Perm (Fin r),
        (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : k) •
          a (fun i => if i.val = 0 then b (fun j => value g (v ∘ σ) j.val)
            else value g (v ∘ σ) (q + (i.val - 1)))

noncomputable def NR (p q r : ℕ) (a : Cochain k g p) (b : Cochain k g q)
    (v : Fin r → g) : g :=
  insert k g p q r a b v -
    (-1 : k) ^ ((p + 1) * (q + 1)) • insert k g q p r b a v

abbrev Product := A k g →ₗ[k] A k g →ₗ[k] A k g
abbrev Operator := A k g →ₗ[k] A k g

def derived (m : Product k g) (Δ : Operator k g) (p : ℕ) (a b : A k g) : A k g :=
  (-1 : k)^p • (Δ (m a b) - m (Δ a) b - (-1 : k)^p • m a (Δ b))

structure HasBV : Prop where
  exists_data : ∃ (m : Product k g) (Δ : Operator k g),
    (∀ p q : ℕ, ∀ a : Cochain k g p, ∀ b : Cochain k g q,
      ∃ z : Cochain k g (p + q), m (slot k g p a) (slot k g q b) = slot k g (p + q) z) ∧
    (∀ a b c, m (m a b) c = m a (m b c)) ∧
    (∀ p q : ℕ, ∀ a : Cochain k g p, ∀ b : Cochain k g q,
      m (slot k g p a) (slot k g q b) = (-1 : k)^(p*q) • m (slot k g q b) (slot k g p a)) ∧
    (∀ a : Cochain k g 0, Δ (slot k g 0 a) = 0) ∧
    (∀ p : ℕ, ∀ a : Cochain k g (p + 1),
      ∃ z : Cochain k g p, Δ (slot k g (p + 1) a) = slot k g p z) ∧
    (∀ a, Δ (Δ a) = 0) ∧
    (∀ a b : Cochain k g 0, derived k g m Δ 0 (slot k g 0 a) (slot k g 0 b) = 0) ∧
    (∀ p q r : ℕ, p + q = r + 1 →
      ∀ a : Cochain k g p, ∀ b : Cochain k g q,
      let w := derived k g m Δ p (slot k g p a) (slot k g q b)
      ∃ c : Cochain k g r, w = slot k g r c ∧ ∀ v : Fin r → g, c v = NR k g p q r a b v) ∧
    (∀ p q r : ℕ, ∀ a : Cochain k g p, ∀ b : Cochain k g q, ∀ c : Cochain k g r,
      let x := slot k g p a
      let y := slot k g q b
      let z := slot k g r c
      derived k g m Δ p x (m y z) =
        m (derived k g m Δ p x y) z +
          (-1 : k)^((p + 1)*q) • m y (derived k g m Δ p x z))

end

theorem main : ∀ (k g : Type) [Field k] [CharZero k] [LieRing g] [LieAlgebra k g]
    [FiniteDimensional k g],
    (∀ x : g, LinearMap.trace k g (LieAlgebra.ad k g x) = 0) → HasBV k g := by
  sorry

end OMA.S_mo_143293
