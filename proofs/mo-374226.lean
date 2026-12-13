import OMAStatements.S_mo_374226
open OMA.S_mo_374226

-- Conjugation C is the real postcomposition with conj, made semilinear by hand; e composes with C.
theorem OMA.solution : type_of% @OMA.S_mo_374226.main := fun _ _ _ _ =>
  let R : Test →L[ℝ] _ := SchwartzMap.postcompCLM Complex.conjCLE
  let C : Test →L⋆[ℂ] Test := ⟨⟨R.1.1, fun _ _ => by ext; simp [R]⟩, R.2⟩
  have hi : Function.Involutive C := fun _ => by ext; simp [C, R]
  by refine ⟨C, fun _ _ => rfl, hi, ⟨(·.comp C), (·.comp C), ?_, ?_⟩, fun _ _ => rfl, ?_⟩ <;> intro <;> (try ext) <;> simp [hi _]
