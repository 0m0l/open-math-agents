import OMAStatements.S_mo_230176
import Mathlib

/-- A copy of the reals without any instances. -/
def OMA.Syn230176 : Type := ℝ

theorem OMA.aux230176 (V : Type) [AddCommGroup V] [Module ℚ V]
    (h : Cardinal.mk V = Cardinal.mk ℝ) : Nonempty (ℝ ≃+ V) := by
  have h1 : Module.rank ℚ V = Cardinal.mk V :=
    Module.Free.rank_eq_mk_of_infinite_lt ℚ V
      (by simp [h, Cardinal.mk_real, Cardinal.aleph0_lt_continuum])
  have h2 : Module.rank ℚ ℝ = Module.rank ℚ V := by
    rw [h1, h, Real.rank_rat_real, Cardinal.mk_real]
  obtain ⟨e⟩ := nonempty_linearEquiv_of_rank_eq h2
  exact ⟨e.toAddEquiv⟩

theorem OMA.solution : type_of% @OMA.S_mo_230176.main := by
  intro U
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f.symm.addCommGroup, fun x y => ?_, ⟨f.symm.module ℚ⟩⟩
    show f.symm.symm (f.symm x + f.symm y) = U x y
    rw [Equiv.symm_symm, hf]
    simp
  · rintro ⟨G, hG, ⟨M⟩⟩
    letI G' : AddCommGroup OMA.Syn230176 := G
    letI M' : Module ℚ OMA.Syn230176 := M
    obtain ⟨e⟩ := OMA.aux230176 OMA.Syn230176 rfl
    refine ⟨(e.toEquiv : ℝ ≃ ℝ), fun x y => ?_⟩
    have h1 := e.map_add x y
    exact h1.trans (hG (e x) (e y))
