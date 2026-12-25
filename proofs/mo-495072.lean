import OMAStatements.S_mo_495072
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_495072.main := by
  refine ⟨?_, ?_, ?_, fun d i hi ↦ ⟨by omega, by omega, by omega⟩⟩
  · intro R M _ _ _ act
    have hker : RingHom.ker act = Module.annihilator R M := by
      ext r
      rw [RingHom.mem_ker, Module.mem_annihilator]
      constructor
      · intro h m; exact congrArg (fun f : Module.End R M ↦ f m) h
      · intro h; ext m; exact h m
    refine ⟨hker, ?_⟩
    rw [← hker]
    exact ⟨RingHom.quotientKerEquivRange act⟩
  · intro R M N A _ _ _ _ _ _ B hself hndl hndr
    have hann : Module.annihilator R M = Module.annihilator R N := by
      ext r
      simp only [Module.mem_annihilator]
      constructor
      · intro hm n
        refine hndr (r • n) fun m ↦ ?_
        rw [← hself r m n, hm m, map_zero, AddMonoidHom.zero_apply]
      · intro hn m
        refine hndl (r • m) fun n ↦ ?_
        rw [hself r m n, hn n, map_zero]
    rw [hann]
    exact ⟨rfl, ⟨RingEquiv.refl _⟩⟩
  · intro M _ p m hkill
    rw [Module.mem_annihilator]
    intro x
    change ((p ^ m : ℕ) : ℤ) • x = 0
    rw [natCast_zsmul]
    exact hkill x
