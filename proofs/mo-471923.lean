import OMAStatements.S_mo_471923

open CategoryTheory CategoryTheory.Limits
open OMA.S_mo_471923

theorem OMA.solution : type_of% @OMA.S_mo_471923.main := by
  intro C _category
  constructor
  · intro X Y i _splitMono
    refine ⟨by simp, ⟨?_⟩⟩
    refine Fork.IsLimit.mk _ (fun s => s.ι ≫ retraction i) ?_ ?_
    · intro s
      change (s.ι ≫ retraction i) ≫ i = s.ι
      simpa only [Category.comp_id, Category.assoc] using s.condition.symm
    · intro s m hm
      change m ≫ i = s.ι at hm
      rw [← hm]
      simp
  · rintro X Y Z i f g h ⟨limitFork⟩
    haveI monoI : Mono i := Fork.IsLimit.mono limitFork
    refine ⟨monoI, ?_⟩
    intro A B e _epi u v square
    have equalizes : v ≫ f = v ≫ g := by
      apply (cancel_epi e).mp
      simpa only [← Category.assoc, square] using congrArg (fun k => u ≫ k) h
    obtain ⟨d, hd, unique⟩ := Fork.IsLimit.existsUnique limitFork v equalizes
    change d ≫ i = v at hd
    refine ⟨d, ⟨?_, hd⟩, fun m hm => unique m hm.2⟩
    apply (cancel_mono i).mp
    rw [Category.assoc, hd, square]
