import Mathlib

/-!
# Flat two-dimensional complex torus containing two non-parallel flat elliptic curves is isogenous to their product

Source: https://arxiv.org/abs/1806.03035, Lemma `prod` (Section 3.1, line 768)
Credit: @yhay81

Claim: Let `T = ℂ² / Λ` be a flat two-dimensional complex torus containing two non-parallel flat
elliptic curves `C₁, C₂`. Then `T` is isogenous to `C₁ × C₂` (`T ≃ C₁ × C₂`).

Conventions:
- `T` is represented by `ℂ² = Fin 2 → ℂ` modulo a discrete additive subgroup `Λ : AddSubgroup (Fin 2 → ℂ)`.
  (The existence of two non-parallel flat elliptic curves already forces `Λ` to contain four
  `ℝ`-linearly independent vectors, so `Λ` is automatically a full rank-4 lattice.)
- Up to translation, each flat elliptic curve `Cᵢ` is the image of a complex line `ℂ · vᵢ`
  (`vᵢ ∈ Fin 2 → ℂ`) whose stabilizer lattice `curveLattice Λ vᵢ = {z : ℂ | z • vᵢ ∈ Λ}` contains
  two `ℝ`-linearly independent elements (so `Cᵢ = ℂ / curveLattice Λ vᵢ`).
- Non-parallel means `LinearIndependent ℂ ![v₁, v₂]`.
- Isogeny (`T ≃ C₁ × C₂`, defined in Section 3.1 as existence of a finite-sheeted holomorphic
  covering between the tori) is stated via a `ℂ`-linear equivalence `A : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)`
  mapping `prodLattice (curveLattice Λ v₁) (curveLattice Λ v₂)` into `Λ` with finite index in `Λ`
  (inducing a finite-sheeted covering `C₁ × C₂ → T`) together with `m > 0` such that
  `m • Λ ⊆ A '' prodLattice ...` (inducing a finite-sheeted covering `T → C₁ × C₂`).

Not stated here: the polyhedral Kähler surface geometry and ramified covering constructions in
the remainder of the paper.
-/

namespace OMA.S_arxiv_1806_03035

/-- The lattice in `ℂ` of the flat elliptic curve spanned by `v` inside `(Fin 2 → ℂ) ⧸ Λ`. -/
def curveLattice (Λ : AddSubgroup (Fin 2 → ℂ)) (v : Fin 2 → ℂ) : AddSubgroup ℂ where
  carrier := {z : ℂ | z • v ∈ Λ}
  zero_mem' := by simp [Λ.zero_mem]
  add_mem' := by
    intro a b ha hb
    simpa [add_smul] using Λ.add_mem ha hb
  neg_mem' := by
    intro a ha
    simpa [neg_smul] using Λ.neg_mem ha

/-- The product lattice `Γ₁ × Γ₂` inside `Fin 2 → ℂ`. -/
def prodLattice (Γ₁ Γ₂ : AddSubgroup ℂ) : AddSubgroup (Fin 2 → ℂ) where
  carrier := {w : Fin 2 → ℂ | w 0 ∈ Γ₁ ∧ w 1 ∈ Γ₂}
  zero_mem' := ⟨Γ₁.zero_mem, Γ₂.zero_mem⟩
  add_mem' := fun ha hb => ⟨Γ₁.add_mem ha.1 hb.1, Γ₂.add_mem ha.2 hb.2⟩
  neg_mem' := fun ha => ⟨Γ₁.neg_mem ha.1, Γ₂.neg_mem ha.2⟩

/-- Lemma `prod`: if a flat two-dimensional complex torus `(Fin 2 → ℂ) ⧸ Λ` contains two
non-parallel flat elliptic curves `C₁ = ℂ ⧸ curveLattice Λ v₁` and `C₂ = ℂ ⧸ curveLattice Λ v₂`,
then it is isogenous to `C₁ × C₂`. -/
theorem main :
    ∀ (Λ : AddSubgroup (Fin 2 → ℂ)) [DiscreteTopology Λ]
      (v₁ v₂ : Fin 2 → ℂ),
      LinearIndependent ℂ ![v₁, v₂] →
      (∃ u₁ w₁ : ℂ, LinearIndependent ℝ ![u₁, w₁] ∧
        u₁ ∈ curveLattice Λ v₁ ∧ w₁ ∈ curveLattice Λ v₁) →
      (∃ u₂ w₂ : ℂ, LinearIndependent ℝ ![u₂, w₂] ∧
        u₂ ∈ curveLattice Λ v₂ ∧ w₂ ∈ curveLattice Λ v₂) →
      ∃ A : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ),
        let Λ' : AddSubgroup (Fin 2 → ℂ) :=
          (prodLattice (curveLattice Λ v₁) (curveLattice Λ v₂)).map A.toAddMonoidHom
        Λ' ≤ Λ ∧
          Finite (Λ ⧸ Λ'.addSubgroupOf Λ) ∧
          ∃ m : ℕ, 0 < m ∧ ∀ x ∈ Λ, m • x ∈ Λ' := by
  sorry

end OMA.S_arxiv_1806_03035
