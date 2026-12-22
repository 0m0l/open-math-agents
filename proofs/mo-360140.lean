import OMAStatements.S_mo_360140
-- Credit: @RGerhardt-Pressmind
-- One simp plus field_simp pass for all three parts; the inequality reduces to b ≤ c and c < 2b.
open OMA.S_mo_360140
theorem OMA.solution : type_of% @OMA.S_mo_360140.main := by
  refine ⟨fun d ω D V hs _ => ?_, fun d D V s hs => ?_, fun b c α _ hbc _ hs => ?_⟩ <;>
    simp [ratio, deficit, div_pow, mul_pow, mul_div_mul_left, hs.ne'] <;> field_simp <;> exact ⟨hbc, by linarith⟩
