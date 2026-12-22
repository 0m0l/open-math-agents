import OMAStatements.S_mo_336568
import Mathlib
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_336568.main := by
  intro R I
  have a : C 2 ∈ I := Ideal.subset_span (by simp)
  have b : X ∈ I := Ideal.subset_span (by simp)
  refine ⟨inferInstance, inferInstance, le_antisymm (by simpa using I.subtype.rank_le_of_injective Subtype.val_injective) (Cardinal.one_le_iff_pos.2 (rank_pos_iff_exists_ne_zero.2 ⟨⟨X, b⟩, fun h => X_ne_zero (congrArg Subtype.val h)⟩)), fun _ => ?_⟩
  let f : R × R →ₗ[R] I := (LinearMap.id.smulRight ⟨C 2, a⟩).coprod (LinearMap.id.smulRight ⟨X, b⟩)
  obtain ⟨g, hg⟩ := Module.projective_lifting_property f LinearMap.id fun x => by obtain ⟨u, v, h⟩ := Ideal.mem_span_pair.1 x.2; exact ⟨(u, v), Subtype.ext h⟩
  have h1 : (X : R) • g ⟨C 2, a⟩ = (C 2 : R) • g ⟨X, b⟩ := by rw [← map_smul, ← map_smul]; exact congrArg g (Subtype.ext (mul_comm _ _))
  have h2 := congrArg (fun v : I => coeff (R := ℤ) v.1 (0 + 1)) (LinearMap.congr_fun hg ⟨X, b⟩)
  replace h1 := congrArg (fun v => coeff (R := ℤ) v.2 0) h1
  simp [f, R, coeff_mul_X] at h1 h2
  omega
