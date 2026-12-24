import Mathlib

/-!
# CW-complexes that cannot be homotopically compressed (claim 1, deformation retraction)

Source: https://mathoverflow.net/questions/409742
(Question body, first bullet: "It is clear that among the 1-dimensional CW-complexes
these are exactly bouquets of circles, and all the other one-dimensional ones are
deformation retracted on them.")

This formalizes the universal claim that every finite connected compact Hausdorff
1-dimensional CW-complex (using Mathlib's `CWComplex` and `CWComplex.Finite`, with
no cells in dimension `>= 2`) admits a deformation retraction onto a subspace
homeomorphic to a bouquet of `n` circles (`Bouquet n`, defined as the wedge sum of
`n` copies of `AddCircle (1 : ℝ)` at `0`, with `Bouquet 0` a single point).
The retraction condition `H (0, x) = x`, `H (1, x) ∈ B`, `∀ b ∈ B, H (1, b) = b`
is the weak deformation retraction condition (stronger than none, weaker than fixing
`B` for all `t`), so disproving this claim also disproves the strong version.

Not stated: the quotient-by-a-contractible-subcomplex compression relation, infinite
or disconnected 1-dimensional CW-complexes, or the later questions about spheres,
closed manifolds, and 2-dimensional CW-complexes.

Credit: @yhay81
-/

namespace OMA.S_mo_409742

/-- Equivalence relation identifying the basepoint with `(i, 0)` in each copy of `AddCircle 1`. -/
def bouquetSetoid (n : ℕ) : Setoid (Unit ⊕ (Fin n × AddCircle (1 : ℝ))) where
  r x y :=
    x = y ∨
    (match x with
      | Sum.inl () => True
      | Sum.inr (_, t) => t = 0) ∧
    (match y with
      | Sum.inl () => True
      | Sum.inr (_, t) => t = 0)
  iseqv := by
    refine ⟨fun x => Or.inl rfl, fun h => ?_, fun h₁ h₂ => ?_⟩
    · rcases h with rfl | ⟨hx, hy⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hy, hx⟩
    · rcases h₁ with rfl | ⟨hx, hy⟩
      · exact h₂
      · rcases h₂ with rfl | ⟨_, hz⟩
        · exact Or.inr ⟨hx, hy⟩
        · exact Or.inr ⟨hx, hz⟩

/-- Bouquet (wedge sum) of `n` circles `AddCircle (1 : ℝ)`, with `Bouquet 0` a singleton. -/
abbrev Bouquet (n : ℕ) : Type := Quotient (bouquetSetoid n)

/-- Every finite compact connected Hausdorff 1-dimensional CW-complex admits a deformation
retraction onto a subspace homeomorphic to a bouquet of finitely many circles. -/
theorem main :
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
      [Topology.CWComplex (Set.univ : Set X)],
      Topology.CWComplex.Finite (Set.univ : Set X) →
      (∀ n, 2 ≤ n → IsEmpty (Topology.CWComplex.cell (Set.univ : Set X) n)) →
      ∃ (n : ℕ) (B : Set X) (H : C(unitInterval × X, X)),
        Nonempty (B ≃ₜ Bouquet n) ∧
        (∀ x, H (0, x) = x) ∧
        (∀ x, H (1, x) ∈ B) ∧
        (∀ b ∈ B, H (1, b) = b) := by
  sorry

end OMA.S_mo_409742
