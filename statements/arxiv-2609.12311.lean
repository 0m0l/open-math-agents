import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.Bounded

namespace OMA.S_arxiv_2609_12311

/-- Lemma 4.9 of Passaro and San Martín Suárez. The cone R contains the
recession directions of the real state polyhedron, with sign constraints
specified by the inversion datum. A is the linear part of minimum degree,
and totalDegree sums its components. A nonempty bounded degree cutoff
is the niceness hypothesis. -/
theorem main : ∀ {E V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (R : Set V) (coord : V →ₗ[ℝ] (E → ℝ)) (coord_inj : Function.Injective coord)
    (inverted : E → Bool)
    (add_mem : ∀ {r s}, r ∈ R → s ∈ R → r + s ∈ R)
    (smul_mem : ∀ {r : V} (t : ℝ), 0 ≤ t → r ∈ R → t • r ∈ R)
    (signs : ∀ r ∈ R, ∀ e, if inverted e then coord r e ≤ 0 else 0 ≤ coord r e)
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    (A : V →ₗ[ℝ] W) (totalDegree : W →ₗ[ℝ] ℝ)
    (ground : V) (shift cutoff : ℝ)
    (nice : Bornology.IsBounded {s : V | s - ground ∈ R ∧ totalDegree (A s) + shift ≤ cutoff})
    (inhabitedCutoff : ∃ s : V, s - ground ∈ R ∧ totalDegree (A s) + shift ≤ cutoff),
    ∀ v ∈ A '' R, -v ∈ A '' R → v = 0 := by
  sorry

end OMA.S_arxiv_2609_12311
