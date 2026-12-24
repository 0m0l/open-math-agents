import OMAStatements.S_mo_81620

open OMA.S_mo_81620

theorem OMA.solution : type_of% @OMA.S_mo_81620.main := by
  intro I A C ia ic E B ie ib j p k r onto exactness nat
  let f : E →+ ((∀ i, A i) × B) := {
    toFun := Coordinates p k r
    map_zero' := by
      apply Prod.ext
      · funext i
        change (k i).symm (r i 0) = 0
        rw [map_zero, map_zero]
      · exact map_zero p
    map_add' := by
      intro x y
      apply Prod.ext
      · funext i
        change (k i).symm (r i (x+y)) = (k i).symm (r i x) + (k i).symm (r i y)
        rw [map_add, map_add]
      · exact map_add p x y }
  have fj (a) : f (j a) = (a,0) := by
    apply Prod.ext
    · funext i
      change (k i).symm (r i (j a)) = a i
      rw [nat, AddEquiv.symm_apply_apply]
    · exact (exactness _).mpr ⟨a,rfl⟩
  have inj : Function.Injective f := by
    intro x y h
    have he : f (x-y) = 0 := by rw [map_sub, h, sub_self]
    obtain ⟨a, ha⟩ := (exactness (x-y)).mp (congrArg Prod.snd he)
    rw [← ha, fj] at he
    have az : a = 0 := congrArg Prod.fst he
    rw [az, map_zero] at ha
    exact sub_eq_zero.mp ha.symm
  have surj : Function.Surjective f := by
    rintro ⟨a,b⟩
    obtain ⟨e,rfl⟩ := onto b
    refine ⟨j (a - (f e).1) + e, ?_⟩
    rw [map_add, fj]
    exact Prod.ext (sub_add_cancel _ _) (zero_add (p e))
  exact ⟨AddEquiv.ofBijective f ⟨inj,surj⟩, fun _ => rfl⟩
