import OMAStatements.S_mo_401944
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_401944.main := by
  refine ⟨AddMonoidHom.inl ℝ ℝ, (AddMonoidHom.inl ℝ ℝ) + (AddMonoidHom.inr ℝ ℝ), ?_, ?_,
    fun x => rfl, fun x => by simp, fun p => Ideal.eq_bot_or_top p, fun x v => ?_, ?_⟩
  · exact contDiff_id.prodMk contDiff_const
  · have e : ⇑(AddMonoidHom.inl ℝ ℝ + AddMonoidHom.inr ℝ ℝ) = fun x : ℝ => (x, x) := by
      funext x; simp
    rw [e]; exact contDiff_id.prodMk contDiff_id
  · simp
  · intro h
    have : ((1 : ℝ), (1 : ℝ)) ∈ Set.range (AddMonoidHom.inl ℝ ℝ) := by
      rw [h]; exact ⟨1, by simp⟩
    obtain ⟨y, hy⟩ := this
    simp [Prod.ext_iff] at hy
