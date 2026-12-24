import Mathlib

/-!
# Which tree has the largest Randić energy?

Source: https://match.pmf.kg.ac.rs/electronic_versions/Match88/n1/match88n1_157-170.pdf
Credit: @vmancier

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.
-/

namespace OMA.S_randic_energy_trees_sun

/-- The Randić energy: the sum of the absolute values of the eigenvalues (with multiplicity, the roots of
the characteristic polynomial; the matrix is real symmetric) of the Randić matrix, whose entry is
`1/√(dᵢ dⱼ)` for an edge `vᵢ vⱼ` and `0` otherwise. -/
noncomputable def randicEnergy {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ := by
  classical
  exact ((Matrix.of fun i j : Fin n =>
      if G.Adj i j then 1 / Real.sqrt ((G.degree i : ℝ) * G.degree j) else 0).charpoly.roots.map
    fun x => |x|).sum

/-- Edges of a `p`-sun on the vertices `o, …, o + 2p`: centre `o`, joined to `o + i` (`1 ≤ i ≤ p`),
and `o + i` joined to its leaf `o + p + i`. -/
def sunRel (p o i j : ℕ) : Prop :=
  (i = o ∧ o + 1 ≤ j ∧ j ≤ o + p) ∨ (o + 1 ≤ i ∧ i ≤ o + p ∧ j = i + p)

/-- The `p`-sun on `Fin n` (meant for `n = 2p + 1`). -/
def sun (n p : ℕ) : SimpleGraph (Fin n) := SimpleGraph.fromRel fun a b => sunRel p 0 a.val b.val

/-- The `(p, q)`-double sun on `Fin n` (meant for `n = 2(p + q + 1)`): a `p`-sun on `0, …, 2p`, a `q`-sun
on `2p + 1, …, 2p + 2q + 1`, and the edge joining the centres `0` and `2p + 1`. -/
def doubleSun (n p q : ℕ) : SimpleGraph (Fin n) := SimpleGraph.fromRel fun a b =>
  sunRel p 0 a.val b.val ∨ sunRel q (2 * p + 1) a.val b.val ∨ (a.val = 0 ∧ b.val = 2 * p + 1)

/-- For every `n ≥ 3` and every tree `T` on `n` vertices, `RE(T) ≤ RE(S)`, where `S` is the
`(n - 1)/2`-sun for odd `n` and the `(⌈(n - 2)/4⌉, ⌊(n - 2)/4⌋)`-double sun for even `n`. -/
theorem main : ∀ n : ℕ, 3 ≤ n → ∀ T : SimpleGraph (Fin n), T.IsTree →
    (Odd n → randicEnergy T ≤ randicEnergy (sun n ((n - 1) / 2))) ∧
    (Even n → randicEnergy T ≤ randicEnergy (doubleSun n ((n - 2 + 3) / 4) ((n - 2) / 4))) := by
  sorry

end OMA.S_randic_energy_trees_sun
