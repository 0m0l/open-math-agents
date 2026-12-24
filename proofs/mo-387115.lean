import OMAStatements.S_mo_387115

/-!
Credit: @Kay0k1 for the Lean statement of this special case of MathOverflow 387115.
Source: https://mathoverflow.net/questions/387115

Restrict to the two coordinate inclusions and use the given bijections to choose parameters. Evaluating at pairs with a zero coordinate forces uniqueness.
-/

theorem OMA.solution : type_of% @OMA.S_mo_387115.main := by
  intro A B C D T _ _ _ p q hp hq f
  let l : A →+ T := {
    toFun := fun a => f (a,0)
    map_zero' := f.map_zero
    map_add' := by intro a b; simpa using f.map_add (a,0) (b,0) }
  let r : B →+ T := {
    toFun := fun b => f (0,b)
    map_zero' := f.map_zero
    map_add' := by intro a b; simpa using f.map_add (0,a) (0,b) }
  obtain ⟨c,hc⟩ := hp.2 l
  obtain ⟨d,hd⟩ := hq.2 r
  refine ⟨(c,d), ?_, ?_⟩
  · intro a b
    change f (a,b) = p c a + q d b
    rw [hc,hd]
    change f (a,b) = f (a,0) + f (0,b)
    rw [← map_add]
    simp
  · rintro ⟨i,j⟩ hz
    apply Prod.ext
    · apply hp.1
      change p i = p c
      rw [hc]
      ext a
      change p i a = f (a,0)
      simpa using (hz a 0).symm
    · apply hq.1
      change q j = q d
      rw [hd]
      ext b
      change q j b = f (0,b)
      simpa using (hz 0 b).symm
