import OMAStatements.S_mo_358571
import Mathlib
open OMA.S_mo_358571
 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358571.main) := by
  intro h
  let f : ℤ →+ ZMod 2 := (Int.castRingHom (ZMod 2)).toAddMonoidHom
  have hf (x y : ℤ) : Cell f.ker x y ↔ f x = f y := by rw [Cell, AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
  have hk (x y : ZMod 2) : Cell ⊥ x y ↔ x = y := sub_eq_zero
  have section' (y : ZMod 2) : f (y.val : ℤ) = y := by
    change ((y.val : ℤ) : ZMod 2) = y
    simp
  obtain ⟨g, _, _, u, hu⟩ := (h ℤ (ZMod 2) f.ker ⊥ f (fun x y e => (hk _ _).2 ((hf _ _).1 e))).2
    ⟨fun y => y.val, fun x y e => by rw [(hk _ _).1 e]; exact (hf _ _).2 rfl,
      fun x => (hf _ _).2 (section' _), fun y => (hk _ _).2 (section' _).symm⟩
  have eqn := (hk _ _).1 (hu 1)
  have gz : g 1 + g 1 = 0 := (map_add g 1 1).symm.trans (map_zero g)
  simp [show g 1 = 0 by omega] at eqn
