import OMAStatements.S_mo_282556
import Mathlib
open OMA.S_mo_282556 Multiplicative

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_282556.main) := by
  intro t
  let i : Multiplicative (ZMod 2) →* Multiplicative (ZMod 4) := .mk' (fun h => ofAdd (2 * h.toAdd.val)) (by decide)
  have hi : Function.Injective i := by decide
  have b (c : Char _) : c.comp i ≠ .id _ := fun e => by
    have := DFunLike.congr_fun e (ofAdd 1)
    rw [MonoidHom.comp_apply, show i (ofAdd 1) = ofAdd 1 * ofAdd 1 from rfl, map_mul] at this
    revert this; generalize c _ = y; revert y; decide
  have := (Equivalence.eqvGen_iff (r := fun u v : Char _ ⊕ Char _ => u = .inl (.id _) ↔ v = .inl (.id _)) ⟨fun _ => .rfl, .symm, .trans⟩).1
    (Relation.EqvGen.eqvGen_mono (fun u v ⟨c, h1, h2⟩ => by simp [h1, h2, b]) _ _ (t _ _ _ i i hi hi (.id _) (.id _) fun h k e => hi e))
  simp at this
