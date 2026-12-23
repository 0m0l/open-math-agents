import OMAStatements.S_mo_395435

open CategoryTheory Limits

namespace OMA_Helpers

universe u

def bad : OMA.S_mo_395435.CubicalLimitColimitData Unit (ULiftHom.{u} (Finset Unit)) :=
  ⟨ULiftHom.up⟩

theorem thin {X Y : ULiftHom.{u} (Finset Unit)} (f g : X ⟶ Y) : f = g := by
  apply ULift.ext
  exact Subsingleton.elim (ULiftHom.down.map f) (ULiftHom.down.map g)

end OMA_Helpers

open OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_395435.main) := by
  intro h
  specialize h bad
  let c : Cone bad.F :=
    { pt := bad.F.obj ∅
      π := { app := fun j => bad.F.map (homOfLE (Finset.empty_subset j))
             naturality := by intros; apply thin } }
  have hc : IsLimit c :=
    { lift := fun s => s.π.app ∅
      fac := fun _ _ => thin _ _
      uniq := fun _ _ _ => thin _ _ }
  obtain ⟨d, hd, _⟩ := (h c).mp ⟨hc⟩
  have hs : ({()} : Finset Unit) ≤ ULiftHom.objDown d.pt := leOfHom (d.ι.app {()}).down
  rw [hd] at hs
  exact Finset.notMem_empty () (hs (Finset.mem_singleton_self ()))
