import Mathlib

namespace OMA.S_mo_278649

open Matrix MeasureTheory

noncomputable def Tmat : Matrix (Fin 2) (Fin 2) ℂ := !![1, -Complex.I; 1, Complex.I]
noncomputable def Tinv : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 2, 1 / 2; Complex.I / 2, -Complex.I / 2]

noncomputable def conjT (M : SpecialLinearGroup (Fin 2) ℝ) : SpecialLinearGroup (Fin 2) ℂ :=
  ⟨Tmat * (M.map Complex.ofRealHom : SpecialLinearGroup (Fin 2) ℂ).1 * Tinv, by
    have hdet : Tmat.det * Tinv.det = 1 := by
      simp [Tmat, Tinv, det_fin_two]; ring_nf; simp
    have hM : ((M.map Complex.ofRealHom : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det = 1 :=
      (M.map Complex.ofRealHom).2
    rw [det_mul, det_mul, hM, mul_one]
    exact hdet⟩

noncomputable def phi (m n : ℕ) (M : SpecialLinearGroup (Fin 2) ℝ) : ℂ :=
  let g : Matrix (Fin 2) (Fin 2) ℂ := (conjT M⁻¹).1
  (g 1 1) ^ (-(m : ℤ)) * (g 0 1 / g 1 1) ^ n

noncomputable def IsLattice (Γ : Subgroup (SpecialLinearGroup (Fin 2) ℝ)) : Prop :=
  letI := borel (SpecialLinearGroup (Fin 2) ℝ)
  haveI : BorelSpace (SpecialLinearGroup (Fin 2) ℝ) := ⟨rfl⟩
  have hce : Topology.IsClosedEmbedding
      (Subtype.val : SpecialLinearGroup (Fin 2) ℝ → (Fin 2 → Fin 2 → ℝ)) :=
    { toIsInducing := ⟨rfl⟩
      injective := Subtype.val_injective
      isClosed_range := by
        have hr : Set.range (Subtype.val : SpecialLinearGroup (Fin 2) ℝ → (Fin 2 → Fin 2 → ℝ)) =
            { A : Matrix (Fin 2) (Fin 2) ℝ | A.det = 1 } := by
          ext A; exact ⟨fun ⟨x, hx⟩ => hx ▸ x.2, fun hA => ⟨⟨A, hA⟩, rfl⟩⟩
        rw [hr]
        exact isClosed_eq continuous_id.matrix_det continuous_const }
  haveI : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℝ))
  haveI : LocallyCompactSpace (SpecialLinearGroup (Fin 2) ℝ) := hce.locallyCompactSpace
  DiscreteTopology Γ ∧
    ∃ F : Set (SpecialLinearGroup (Fin 2) ℝ),
      MeasurableSet F ∧ Measure.haar F < ⊤ ∧ ∀ g, ∃ γ ∈ Γ, γ * g ∈ F

theorem main :
    ∀ (Γ : Subgroup (SpecialLinearGroup (Fin 2) ℝ)), IsLattice Γ →
      ∀ (m n : ℕ), 4 ≤ m →
        ((∃ g, (∑' γ : Γ, phi m n (γ.1 * g)) ≠ 0) ↔
          (∃ g, (∑' γ : Γ, phi m n (g * γ.1)) ≠ 0)) := by
  sorry

end OMA.S_mo_278649
