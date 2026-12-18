import Mathlib

/-!
# Character table of the symmetric group $S_n$ according to James

Source: https://mathoverflow.net/questions/362533 (Stefan Witzel, 8 June 2020)
Credit: @sobrien032

Question (MathOverflow 362533). "Edit: a formulation of the question that does not involve
characters is how to see"

$$\lvert S_\lambda \backslash S_n / S_\nu \rvert =
\frac{\lvert S_n \rvert}{\lvert S_\lambda \rvert \lvert S_\nu \rvert }
\sum_\mu \frac{1}{\lvert S_\mu \rvert}
\lvert S_\lambda \cap S_\mu \rvert \lvert S_\nu \cap S_\mu \rvert.$$

The asker's Solution edit resolves the notation: "So every $S_\mu$ has to be a
$C_\mu = (g^{\mu})^{S_n}$."

`main` states the displayed double-coset identity with the asker's correction.

Conventions:
* `Equiv.Perm (Fin n)` is the symmetric group, for all natural numbers `n`, including
  the trivial symmetric group on the empty set.
* The outside indices and the summation index run over Mathlib's partitions of `n`.
  The Young subgroup of a partition preserves each consecutive block setwise, with
  block sizes given by its parts in decreasing order. Each block is labelled by
  the number of prefix boundaries at or before the given point, including zero.
* `cycleClass μ` consists of permutations whose full cycle-length partition is
  `μ`, including cycles of length one. This expresses `C_μ` independently of which
  representative of that type is used.
* Cardinalities of the finite types and sets are taken with `Nat.card`. The
  equality is in the rationals so the divisions are exact. In the denominator
  the subgroups contain the identity and each cycle class has a representative.
* The first edit is the asker's character-free formulation of the same question.
  The initial character notation and intermediate calculation motivate the
  displayed identity. The speculative second edit is resolved by the notation
  correction. The questions about typography, ease and prerequisites concern
  the presentation of the calculation.
-/

namespace OMA.S_mo_362533

open scoped BigOperators

/-- The label of the consecutive block containing a point. -/
private def blockLabel {n : ℕ} (lam : n.Partition) (i : Fin n) : ℕ :=
  (((lam.parts.sort (· ≥ ·)).scanl (· + ·) 0).countP (· ≤ i.val))

/-- The Young subgroup preserving the labelled blocks. -/
def youngSubgroup {n : ℕ} (lam : n.Partition) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {g | ∀ i, blockLabel lam (g i) = blockLabel lam i}
  one_mem' := fun _ => rfl
  mul_mem' := fun ha hb i => (ha _).trans (hb i)
  inv_mem' := by
    intro g hg i
    exact (hg (g.symm i)).symm.trans (congrArg (blockLabel lam) (g.apply_symm_apply i))

/-- Mathlib's full cycle-length partition, indexed by the size of `Fin n`. -/
def cyclePartition {n : ℕ} (g : Equiv.Perm (Fin n)) : n.Partition :=
  Fintype.card_fin n ▸ g.partition

/-- The conjugacy class of the given cycle type. -/
def cycleClass {n : ℕ} (μ : n.Partition) : Set (Equiv.Perm (Fin n)) :=
  {g | cyclePartition g = μ}

/-- James's double-coset formula using conjugacy classes. -/
theorem main : ∀ (n : ℕ) (lam nu : n.Partition),
    (Nat.card (DoubleCoset.Quotient (youngSubgroup lam : Set (Equiv.Perm (Fin n)))
      (youngSubgroup nu : Set (Equiv.Perm (Fin n)))) : ℚ) =
      (Nat.card (Equiv.Perm (Fin n)) : ℚ) /
        ((Nat.card (youngSubgroup lam) : ℚ) * (Nat.card (youngSubgroup nu) : ℚ)) *
      ∑ μ : n.Partition, (1 / (Nat.card ↥(cycleClass μ) : ℚ)) *
        (Nat.card ↥((youngSubgroup lam : Set (Equiv.Perm (Fin n))) ∩ cycleClass μ) : ℚ) *
        (Nat.card ↥((youngSubgroup nu : Set (Equiv.Perm (Fin n))) ∩ cycleClass μ) : ℚ) := by
  sorry

end OMA.S_mo_362533
