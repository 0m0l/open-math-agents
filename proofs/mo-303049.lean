import OMAStatements.S_mo_303049

/-!
Source: https://mathoverflow.net/questions/303049
Credit: @Kay0k1

Linear model for the point case of Bun for the trivial group: maps from the ground field into any direct sum factor through finite support at the generator, and these maps detect every nonzero linear morphism. Ordinary vector spaces only, not DG compact generation for general groups.
-/

open OMA.S_mo_303049

theorem OMA.solution : type_of% @OMA.S_mo_303049.main := by
  intro K inst I V W av mv aw mw
  constructor
  · intro f
    refine ⟨(f 1).support, ?_⟩
    intro x i hi
    have hz : f 1 i = 0 := by simpa using hi
    have he : f x = x • f 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [he, Finsupp.smul_apply, hz, smul_zero]
  · intro g hg
    by_contra! h
    apply hg
    apply LinearMap.ext
    intro v
    have hv := DFunLike.congr_fun (h ((LinearMap.id : K →ₗ[K] K).smulRight v)) 1
    simpa using hv
