import OMAStatements.S_mo_342461

namespace OMA.Mo342461Aux

open CategoryTheory

private theorem not_lengthBound {k : Type*} [Field k] {R : Type u}
    [Ring R] [Algebra k R] [Subsingleton R] :
    ¬ OMA.S_mo_342461.LengthBound k R := by
  intro h
  let S := ObjectProperty.FullSubcategory (fun M : ModuleCat.{u} R => Simple M)
  have hcard : (1 : Cardinal) ≤ Cardinal.mk (Skeleton S) := by
    simpa only [List.length_singleton, Nat.cast_one] using
      h [ModuleCat.of R R] (List.isChain_singleton _)
  obtain ⟨X⟩ := Cardinal.mk_ne_zero_iff.mp (Cardinal.one_le_iff_ne_zero.mp hcard)
  let Y : S := (fromSkeleton S).obj X
  letI : Simple Y.obj := Y.property
  apply Simple.not_isZero Y.obj
  apply ModuleCat.isZero_iff_subsingleton.mpr
  have hone : (1 : R) = 0 := Subsingleton.elim _ _
  have eq_zero (x : Y.obj) : x = 0 := by
    calc
      x = (1 : R) • x := (one_smul R x).symm
      _ = 0 := by rw [hone, zero_smul]
  exact ⟨fun x y => (eq_zero x).trans (eq_zero y).symm⟩

end OMA.Mo342461Aux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_342461.main) := by
  intro h
  exact OMA.Mo342461Aux.not_lengthBound (h (ULift ℚ) PUnit)
