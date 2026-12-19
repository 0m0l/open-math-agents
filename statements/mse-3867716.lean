import Mathlib

/-!
# A natural open question expressible in Presburger arithmetic

Source: https://math.stackexchange.com/questions/3867716

Determining the diagonal Ramsey number R(5,5) amounts to determining which
finite complete graphs admit a red/blue edge coloring without a monochromatic
five-set. We give an explicit sentence over (ℕ,0,1,+) for each candidate order.
There is a universally quantified natural for each vertex pair. The variable
with indices (min i j, max i j) is zero for red and nonzero for blue. The
remaining connectives are finite disjunctions and conjunctions over subsets
and their pairs. They expand into ordinary first-order syntax.

The equivalence holds for every size and both requested clique orders, so it
also encodes off-diagonal Ramsey thresholds. The order and clique sizes are
inputs to the formula builder. For the diagonal instance see V. Angeltveit and
B. D. McKay, “R(5,5) ≤ 46” (https://arxiv.org/abs/2409.15709).
-/

namespace OMA.S_mse_3867716

open FirstOrder Language

abbrev PairVar (n : ℕ) := Fin n × Fin n
abbrev Context (n : ℕ) := Empty ⊕ PairVar n
abbrev Family (n k : ℕ) := {S : Finset (Fin n) // S.card = k}
abbrev Internal {n : ℕ} (S : Finset (Fin n)) :=
  {p : PairVar n // p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2}

def test {n : ℕ} (i j : Fin n) : presburger.Formula (Context n) :=
  (Term.var (Sum.inr (min i j, max i j)) : presburger.Term (Context n)).equal 0

noncomputable def homogeneous (n k : ℕ) (red : Bool) : presburger.Formula (Context n) :=
  Formula.iSup fun S : Family n k => Formula.iInf fun e : Internal S.val =>
    if red then test e.val.1 e.val.2 else (test e.val.1 e.val.2).not

noncomputable def threshold (n r b : ℕ) : presburger.Sentence :=
  (homogeneous n r true ⊔ homogeneous n b false).iAlls (PairVar n)

def RamseyAt (n r b : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n),
    (∃ S : Finset (Fin n), S.card = r ∧ G.IsClique (S : Set (Fin n))) ∨
    (∃ S : Finset (Fin n), S.card = b ∧ Gᶜ.IsClique (S : Set (Fin n)))

theorem main : ∀ n r b : ℕ, (ℕ ⊨ threshold n r b) ↔ RamseyAt n r b := by
  sorry

end OMA.S_mse_3867716
