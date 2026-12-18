import Mathlib

namespace OMA.S_mo_372096

noncomputable def nuInv {L G V : Type*} [Field L] [Group G] [Fintype G]
    [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    (ρ : Representation L G V) (s : ℕ) : L :=
  (Fintype.card G : L)⁻¹ * ∑ g : G, ρ.character (g ^ s)

noncomputable def matrixRep {L G : Type*} [Field L] [Group G] {d : ℕ}
    (M : G →* GL (Fin d) L) : Representation L G (Fin d → L) where
  toFun g := Matrix.toLin' (M g : Matrix (Fin d) (Fin d) L)
  map_one' := by simp; rfl
  map_mul' g₁ g₂ := by simp [Matrix.toLin'_mul]; rfl

def DescendsTo {L G V : Type*} [Field L] [Group G] [AddCommGroup V] [Module L V]
    (L' : Subfield L) (ρ : Representation L G V) : Prop :=
  ∃ (d : ℕ) (M : G →* GL (Fin d) L),
    (∀ g i j, (M g : Matrix (Fin d) (Fin d) L) i j ∈ L') ∧
    Nonempty (ρ.Equiv (matrixRep M))

def AdmitsXStructure {p : ℕ} [Fact p.Prime] {X L G V : Type*}
    [DivisionRing X] [Algebra ℚ_[p] X] [Field L] [Algebra ℚ_[p] L]
    [Group G] [AddCommGroup V] [Module L V]
    (ι : L →ₐ[ℚ_[p]] X) (ρ : Representation L G V) : Prop :=
  ∃ m : Module X V,
    (∀ (c : L) (v : V), m.smul (ι c) v = c • v) ∧
    (∀ (x : X) (g : G) (v : V), m.smul x (ρ g v) = ρ g (m.smul x v))

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Fintype G]
      (X : Type) [DivisionRing X] [Algebra ℚ_[p] X] [FiniteDimensional ℚ_[p] X],
      Subalgebra.center ℚ_[p] X = ⊥ →
      ∀ (L : Type) [Field L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L]
        (ι : L →ₐ[ℚ_[p]] X),
        (∀ x : X, (∀ y : L, x * ι y = ι y * x) → x ∈ Set.range ι) →
        2 ≤ Module.finrank ℚ_[p] L →
        ∀ (V₁ V₂ : Type) [AddCommGroup V₁] [Module L V₁] [FiniteDimensional L V₁]
          [AddCommGroup V₂] [Module L V₂] [FiniteDimensional L V₂]
          (ρ₁ : Representation L G V₁) (ρ₂ : Representation L G V₂),
          ρ₁.IsIrreducible → ρ₂.IsIrreducible →
          (∀ s : ℕ, nuInv ρ₁ s = nuInv ρ₂ s) →
          (((∃ L' : IntermediateField ℚ_[p] L, L' ≠ ⊤ ∧ DescendsTo L'.toSubfield ρ₁) ∨
              AdmitsXStructure ι ρ₁) ↔
            ((∃ L' : IntermediateField ℚ_[p] L, L' ≠ ⊤ ∧ DescendsTo L'.toSubfield ρ₂) ∨
              AdmitsXStructure ι ρ₂)) := by
  sorry

end OMA.S_mo_372096
