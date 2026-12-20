import OMAStatements.S_oeis_a130058
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.ReduceModChar

/-!
The witness is the square of 3842760169, listed in OEIS A376896.
It suffices to check the two powers modulo the square itself.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a130058.main) := by
  intro h
  let k := 14766805716452908561
  have hs : ¬ Squarefree k := fun e =>
    (by decide : ¬ IsUnit (3842760169 : ℕ)) (e _ dvd_rfl)
  have hm : 2 ^ (k - 1) ≡ 3 ^ (k - 1) [MOD k] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    push_cast
    dsimp [k]
    reduce_mod_char
  exact (by decide : ¬ 23 ^ 2 ∣ k)
    (h k (by decide) (fun p => hs p.squarefree) hm.dvd' hs)
