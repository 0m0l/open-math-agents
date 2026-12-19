import Mathlib

/- Source: https://mathoverflow.net/questions/469330
   Soergel's example is a strongly continuous, topologically
   irreducible isometric complex Banach representation of SL(2,R)
   with an infinite-dimensional SO(2) weight space. The same property
   is impossible for irreducible unitary Hilbert representations.
   Soergel's paper: https://doi.org/10.1090/s0002-9939-1988-0949881-8. -/

namespace OMA.S_mo_469330

abbrev SL2 := Matrix.SpecialLinearGroup (Fin 2) ℝ

local instance : TopologicalSpace SL2 :=
  TopologicalSpace.induced (fun A : SL2 => (A : Matrix (Fin 2) (Fin 2) ℝ)) inferInstance

structure BanachData where
  V : Type
  [ng : NormedAddCommGroup V]
  [ns : NormedSpace ℂ V]
  [cp : CompleteSpace V]

local instance (B : BanachData) : NormedAddCommGroup B.V := B.ng
local instance (B : BanachData) : NormedSpace ℂ B.V := B.ns
local instance (B : BanachData) : CompleteSpace B.V := B.cp

noncomputable def rotation (t : ℝ) : SL2 :=
  ⟨!![Real.cos t,-Real.sin t;Real.sin t,Real.cos t], by
    rw [Matrix.det_fin_two]
    simp
    nlinarith [Real.sin_sq_add_cos_sq t]⟩

def irreducible {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (ρ : SL2 →* (V ≃L[ℂ] V)) : Prop :=
  ∀ U : Submodule ℂ V, IsClosed (U : Set V) →
    (∀ g : SL2, ∀ x ∈ U, ρ g x ∈ U) → U = ⊥ ∨ U = ⊤

def hasWeight {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (ρ : SL2 →* (V ≃L[ℂ] V)) (m : ℤ) (v : V) : Prop :=
  ∀ t : ℝ, ρ (rotation t) v = Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I) • v

theorem main :
    (∃ (B : BanachData) (ρ : SL2 →* (B.V ≃L[ℂ] B.V)),
      Continuous (fun p : SL2 × B.V => ρ p.1 p.2) ∧ irreducible ρ ∧
      (∀ g, Isometry (ρ g)) ∧
      ∃ m : ℤ, ∀ n : ℕ, ∃ v : Fin n → B.V,
        LinearIndependent ℂ v ∧ ∀ i, hasWeight ρ m (v i)) ∧
    (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (ρ : SL2 →* (H ≃L[ℂ] H)),
      Continuous (fun p : SL2 × H => ρ p.1 p.2) → irreducible ρ →
      (∀ g, Isometry (ρ g)) →
      ∀ m : ℤ, ∃ n : ℕ, ¬∃ v : Fin n → H,
        LinearIndependent ℂ v ∧ ∀ i, hasWeight ρ m (v i)) := by
  sorry

end OMA.S_mo_469330
