import OMAStatements.S_mo_128968
import Mathlib

theorem OMA.span_frame {R : Type} [CommRing R] {V D : Type}
    [AddCommGroup V] [Module R V] [AddCommGroup D] [Module R D]
    {ι : Type} (b : Module.Basis ι R V) (E : V →ₗ[R] D) (t : D ≃ₗ[R] R) :
    (t.toLinearMap.comp E).range = Ideal.span (Set.range (fun i => t (E (b i)))) := by
  rw [LinearMap.range_eq_map, ← b.span_eq, Submodule.map_span, ← Set.range_comp]
  rfl

theorem OMA.range_le {R : Type} [CommRing R] {V D : Type}
    [AddCommGroup V] [Module R V] [AddCommGroup D] [Module R D]
    (E : V →ₗ[R] D) (t u : D ≃ₗ[R] R) :
    (u.toLinearMap.comp E).range ≤ (t.toLinearMap.comp E).range := by
  rintro y ⟨v, rfl⟩
  refine ⟨u (t.symm 1) • v, ?_⟩
  have h1 : E v = t.symm (t (E v) • (1 : R)) := by simp
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, map_smul,
    smul_eq_mul]
  conv_rhs => rw [h1]
  rw [map_smul, map_smul, smul_eq_mul, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_128968.main := by
  intro R _ V D _ _ _ _ ι κ b c E t u
  have h2 : (t.toLinearMap.comp E).range = (u.toLinearMap.comp E).range :=
    le_antisymm (OMA.range_le E u t) (OMA.range_le E t u)
  refine ⟨OMA.span_frame b E t, h2, ?_⟩
  rw [← OMA.span_frame b E t, ← OMA.span_frame c E u, h2]
