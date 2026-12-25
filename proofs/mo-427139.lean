import OMAStatements.S_mo_427139
import Mathlib

private lemma finrank_quat : Module.finrank ℝ (Quaternion ℝ) = 4 := Quaternion.finrank_eq_four

private lemma four_dvd_of_hom (V : Type) [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    (φ : Quaternion ℝ →ₐ[ℝ] Module.End ℝ V) : 4 ∣ Module.finrank ℝ V := by
  letI : Module (Quaternion ℝ) V := Module.compHom V φ.toRingHom
  letI : IsScalarTower ℝ (Quaternion ℝ) V :=
    ⟨fun r q v ↦ by
      change φ (r • q) v = r • φ q v
      rw [map_smul]; rfl⟩
  have hmul : Module.finrank ℝ (Quaternion ℝ) * Module.finrank (Quaternion ℝ) V =
      Module.finrank ℝ V := Module.finrank_mul_finrank ℝ (Quaternion ℝ) V
  rw [finrank_quat] at hmul
  exact ⟨Module.finrank (Quaternion ℝ) V, hmul.symm⟩

theorem OMA.solution : type_of% @OMA.S_mo_427139.main := by
  refine ⟨finrank_quat, four_dvd_of_hom, ?_, ?_⟩
  · intro V _ _ _ hdim
    refine ⟨fun φ ↦ ?_⟩
    have hd := four_dvd_of_hom V φ
    rw [hdim] at hd; omega
  · refine ⟨fun φ ↦ ?_⟩
    let ψ : Quaternion ℝ →ₐ[ℝ] Module.End ℝ (Fin 2 → ℝ) :=
      (Matrix.toLinAlgEquiv' (R := ℝ) (n := Fin 2)).toAlgHom.comp φ
    have hd := four_dvd_of_hom (Fin 2 → ℝ) ψ
    have hdim : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp
    rw [hdim] at hd; omega
