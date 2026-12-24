import OMAStatements.S_mo_492844

open OMA.S_mo_492844

theorem OMA.solution : type_of% @OMA.S_mo_492844.main := by
  refine ⟨?_, ?_⟩
  · intro M r hwf hext f hf x
    refine @WellFounded.induction M r hwf (fun a => f a = a) x ?_
    intro a ih
    apply hext
    intro z
    constructor
    · intro hz
      have hpre : r (f (f.symm z)) (f a) := by simpa using hz
      have hya : r (f.symm z) a := (hf (f.symm z) a).1 hpre
      have hfix : f (f.symm z) = f.symm z := ih (f.symm z) hya
      have hzeq : z = f.symm z := by simpa using hfix
      rwa [hzeq]
    · intro hz
      have hfix : f z = z := ih z hz
      rw [← hfix]
      exact (hf z a).2 hz
  · refine ⟨Bool, Eq, ?_, ?_, ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩, ?_, false, by decide⟩
    · intro x y h
      exact (h x).1 rfl
    · intro hwf
      have hacc := hwf.apply false
      have hloop : ∀ b : Bool, Acc Eq b → False := by
        intro b hb
        induction hb with
        | intro y _ ih => exact ih y rfl
      exact hloop false hacc
    · intro x y
      cases x <;> cases y <;> decide
