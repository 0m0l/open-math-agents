import Mathlib

/-!
# Principal isotropy fixed points and iterated involutions

Claudio Gorodski asks whether every nontrivial principal isotropy group `H` of an
orthogonal representation of a compact Lie group admits a subgroup built by
finitely many extensions by the group of order two with the same fixed points.
Source: https://mathoverflow.net/questions/65899

The answer is no, even for a connected compact Lie group. The example is
`Sp(1) × Circle` on the real Euclidean space `ℍ ⊕ ℂ`. A pair `(a,c)` acts by
`(v,z) ↦ (a * v * c⁻¹, c³ * z)`, embedding the unit complex numbers in the
unit quaternions in the first coordinate. The action is effective. The
stabilizer of `(1,1)` is `H = {(c,c) : c³ = 1}`, cyclic of order three, and the
stabilizers on the open dense set where both coordinates are nonzero are
conjugate to it. This makes it a principal isotropy group. Its only subgroup of
2-power order is trivial, with fixed set all of `V`, while `H` moves `(j,0)`.

Each extension by the group of order two doubles the order, starting from
one. Thus `IsPGroup 2 L` includes every candidate subgroup in the question.
The theorem rules out all such subgroups by comparing their fixed point sets.
The live question had no posted answer when checked, and no published answer
to this question was located.
-/

open scoped Manifold ContDiff

namespace OMA.S_mo_65899

/-- The Euclidean direct sum of the real quaternions and complex numbers. -/
abbrev V := WithLp 2 (Quaternion ℝ × ℂ)

theorem main :
    ∃ (G : Type) (gr : Group G) (top : TopologicalSpace G),
      letI := gr
      letI := top
      ∃ chart : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 1))) G,
        letI := chart
        CompactSpace G ∧ ConnectedSpace G ∧ T2Space G ∧ SecondCountableTopology G ∧
        IsManifold ((𝓡 3).prod (𝓡 1)) ω G ∧ LieGroup ((𝓡 3).prod (𝓡 1)) ω G ∧
        ∃ act : MulAction G V,
          letI := act
          Continuous (fun p : G × V => p.1 • p.2) ∧
          (∀ g : G, ∃ e : V ≃ₗᵢ[ℝ] V, ∀ v, e v = g • v) ∧
          let H := MulAction.stabilizer G (WithLp.toLp 2 (1, 1) : V)
          H ≠ ⊥ ∧
          (∃ S : Set V, IsOpen S ∧ Dense S ∧
            ∀ v ∈ S, ∃ g : G,
              MulAction.stabilizer G v = H.map (MulAut.conj g).toMonoidHom) ∧
          ∀ L : Subgroup G, L ≤ H → IsPGroup 2 L →
            MulAction.fixedPoints L V ≠ MulAction.fixedPoints H V := by
  sorry

end OMA.S_mo_65899
