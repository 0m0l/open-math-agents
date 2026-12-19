import OMAStatements.S_mo_448921
import Mathlib

namespace OMA.W249

def sInv (W : Type) (x : OMA.S_mo_448921.tVal Unit Bool Bool Bool W W) : Bool :=
  x (fun p1 => x (fun p2 => p1.2 (p1.1, ()) == p1.2 (p2.1, ())))

def xA : OMA.S_mo_448921.tVal Unit Bool Bool Bool Bool Bool :=
  fun k => k (false, fun z => z.1) && k (true, fun z => z.1)

def xB : OMA.S_mo_448921.tVal Unit Bool Bool Bool Bool Bool :=
  fun k => k (false, fun _ => false) && k (true, fun _ => true)

end OMA.W249

theorem OMA.solution : type_of% @OMA.S_mo_448921.main := by
  intro h
  obtain ⟨m, hm, -⟩ := h Unit Bool Bool Bool Bool OMA.W249.sInv (by
    intro U V f x
    rfl)
  have h1 := hm Bool OMA.W249.xA
  have h2 := hm Bool OMA.W249.xB
  have e : OMA.S_mo_448921.evalLeg Unit Bool Bool Bool Bool OMA.W249.xA
      = OMA.S_mo_448921.evalLeg Unit Bool Bool Bool Bool OMA.W249.xB := rfl
  rw [e, h2] at h1
  revert h1
  decide
