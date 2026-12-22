import Mathlib

/-!
# Homogeneous vector bundles: a G-equivariant bundle over G/H is G ×_H V
Source: https://mathoverflow.net/questions/450034

The asker knows the model `G ×_ρ V → G/H` for an `H`-representation `(V, ρ)` and asks for an
equivalent intrinsic definition: a vector bundle `F → G/H` with a left `G`-action, and how the
equivalence is established.  The answer (classical): it is enough that `G` acts on the total space
by bundle maps covering the left translation action on `G/H`, linearly from fibre to fibre
(which is not "too weak", because `G` is transitive on the base).  Then the fibre `V = E_o` over the
base point `o = eH` is an `H`-representation `ρ` and the total space is `G`-equivariantly
homeomorphic to `G ×_ρ V` (quotient of `G × V` by `(g h, v) ~ (g, ρ(h) v)`).

Setting.  `G` a topological group, `H` a subgroup such that `G → G/H` has local sections (e.g. a Lie
subgroup of a Lie group); `E x` the fibres (real vector spaces with a topology), `TotalSpace F E`
the total space with a topology such that the projection is continuous and the fibres carry the
subspace topology; `A g` the action of `g` on the total space (a continuous group action covering
`x ↦ g • x`, linear on fibres).  Local triviality of the bundle is not even needed.
-/

namespace OMA.S_mo_450034

open Bundle

/-- The relation defining `G ×_ρ V = (G × V) / ((g h, v) ~ (g, ρ h v))`. -/
def AssocRel {G : Type} [Group G] (H : Subgroup G) {V : Type} [AddCommGroup V] [Module ℝ V]
    (ρ : H →* Module.End ℝ V) : G × V → G × V → Prop :=
  fun p q => ∃ h : H, q.1 = p.1 * (h : G) ∧ p.2 = ρ h q.2

theorem main : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G)
    (hsec : ∀ x : G ⧸ H, ∃ U ∈ nhds x, ∃ s : G ⧸ H → G,
      ContinuousOn s U ∧ ∀ y ∈ U, ((s y : G) : G ⧸ H) = y)
    (F : Type) (E : G ⧸ H → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
    (hproj : Continuous (TotalSpace.proj : TotalSpace F E → G ⧸ H))
    (hinc : ∀ x, Topology.IsInducing (fun v : E x => (⟨x, v⟩ : TotalSpace F E)))
    (A : G → TotalSpace F E → TotalSpace F E)
    (hA1 : ∀ e, A 1 e = e) (hAmul : ∀ g g' e, A (g * g') e = A g (A g' e))
    (hAcont : Continuous (fun p : G × TotalSpace F E => A p.1 p.2))
    (hAlin : ∀ g x, ∃ L : E x →ₗ[ℝ] E (g • x), ∀ v, A g ⟨x, v⟩ = ⟨g • x, L v⟩),
    ∃ ρ : H →* Module.End ℝ (E ((1 : G) : G ⧸ H)),
      (∀ (h : H) v, A h ⟨((1 : G) : G ⧸ H), v⟩ = ⟨((1 : G) : G ⧸ H), ρ h v⟩) ∧
      ∃ Φ : Quot (AssocRel H ρ) ≃ₜ TotalSpace F E,
        ∀ (g : G) v, Φ (Quot.mk _ (g, v)) = A g ⟨((1 : G) : G ⧸ H), v⟩ := by
  sorry

end OMA.S_mo_450034
