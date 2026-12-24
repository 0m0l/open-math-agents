import Mathlib

/-!
# Cubic graphs of minimum Wiener index and small diameter

Source: https://arxiv.org/abs/2612.04745
Credit: @vmancier

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.
-/

namespace OMA.S_minimum_wiener_cubic_diameter_plus_one

/-- The Wiener index: the sum of the distances over all unordered pairs of vertices (half the sum over
ordered pairs). -/
noncomputable def wiener {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := (∑ u, ∑ v, G.dist u v) / 2

/-- A connected graph with all degrees equal to 3. -/
def ConnCubic {n : ℕ} (G : SimpleGraph (Fin n)) : Prop := by
  classical
  exact G.Connected ∧ ∀ v, G.degree v = 3

/-- `D(n)`: the smallest diameter of a connected cubic graph on `n` vertices. -/
noncomputable def D (n : ℕ) : ℕ := sInf {d | ∃ G : SimpleGraph (Fin n), ConnCubic G ∧ G.diam = d}

/-- For every even `n ≥ 4`, some connected cubic graph on `n` vertices with the smallest Wiener index
among connected cubic graphs on `n` vertices has diameter at most `D(n) + 1`. -/
theorem main : ∀ n : ℕ, Even n → 4 ≤ n → ∃ G : SimpleGraph (Fin n), ConnCubic G ∧
    (∀ H : SimpleGraph (Fin n), ConnCubic H → wiener G ≤ wiener H) ∧ G.diam ≤ D n + 1 := by
  sorry

end OMA.S_minimum_wiener_cubic_diameter_plus_one
