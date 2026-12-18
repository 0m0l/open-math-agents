import Mathlib

/-!
# Congruences of binary forms

This result answers question 1 of https://mathoverflow.net/questions/153361.
It counts all integer pairs in the symmetric box `[-B, B] × [-B, B]` for the fixed
irreducible homogeneous form `f(x,y) = x² + y²`, which has no fixed prime divisor.

At the fixed modulus 4, the squarefree target 3 is ruled out by a local obstruction.
Squares modulo 4 are 0 or 1, so no pair reaches 3. The number of solutions for the
zero target grows without bound as the box expands.

Uniform comparability across moduli fails even when both congruences are solvable.
For each positive exponent `k`, take modulus `m = 5^k`, box radius `B = m / 2`
rounded down, and squarefree target 1. Both congruences have solutions in this box,
and the ratio of the zero-target count to the count for target 1 is at least `k / 5`.
An invertible linear change of variables reduces the congruences to `uv = c` modulo
`5^k`. For `c = 0` we count a family of solutions in each stratum of the 5-adic
valuation of `u`. For `c = 1` each `u` has at most one possible `v`.
-/

namespace OMA.S_mo_153361

def form (x y : ℤ) : ℤ := x ^ 2 + y ^ 2

noncomputable def binaryForm : MvPolynomial (Option Unit) ℤ :=
  MvPolynomial.X none ^ 2 + MvPolynomial.X (some ()) ^ 2

def centered (m : ℕ) (i : Fin m) : ℤ :=
  (i.val : ℤ) - ((m / 2 : ℕ) : ℤ)

def boxPoint (B : ℕ) (i : Fin (2 * B + 1)) : ℤ := (i.val : ℤ) - B

abbrev boxSolutions (B m : ℕ) (c : ℤ) :=
  {v : Fin (2 * B + 1) × Fin (2 * B + 1) //
    (form (boxPoint B v.1) (boxPoint B v.2) : ZMod m) = (c : ZMod m)}

theorem main :
    Irreducible binaryForm ∧
    (∀ x y : ℤ, MvPolynomial.eval (fun i => i.elim x (fun _ => y)) binaryForm = form x y) ∧
    binaryForm.IsHomogeneous 2 ∧
    (∀ p : ℤ, Prime p → ∃ x y : ℤ, ¬ p ∣ form x y) ∧
    (∀ (B : ℕ) (x : ℤ), (-(B : ℤ) ≤ x ∧ x ≤ B) ↔ ∃! i, boxPoint B i = x) ∧
    (∀ j : ℕ,
      let m := 5 ^ (j + 1)
      let B := m / 2
      Nonempty (boxSolutions B m 0) ∧ Nonempty (boxSolutions B m 1) ∧
        (j + 1) * Fintype.card (boxSolutions B m 1) ≤
          5 * Fintype.card (boxSolutions B m 0)) ∧
    (Squarefree (1 : ℤ) ∧ ∀ K : ℕ, ∃ k : ℕ, 2 ≤ k ∧
      let m := 5 ^ k
      let B := m / 2
      Nonempty (boxSolutions B m 1) ∧
        K * Fintype.card (boxSolutions B m 1) < Fintype.card (boxSolutions B m 0)) ∧
    (Squarefree (3 : ℤ) ∧ ∀ B : ℕ,
      B / 2 + 1 ≤ Fintype.card (boxSolutions B 4 0) ∧ IsEmpty (boxSolutions B 4 3)) := by
  sorry

end OMA.S_mo_153361
