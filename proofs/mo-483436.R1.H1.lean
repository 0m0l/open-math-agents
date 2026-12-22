import OMAReductions.R_mo_483436_R1

namespace OCA483436

open Turing Turing.PartrecToTM2

private def bitsValue : List Γ' → ℕ
  | [] => 0
  | .bit0 :: xs => 2 * bitsValue xs
  | .bit1 :: xs => 2 * bitsValue xs + 1
  | _ :: _ => 0

private theorem readPos (p : PosNum) : bitsValue (trPosNum p) = (p : ℕ) := by
  induction p with
  | one => rfl
  | bit1 p ih => simp [trPosNum, bitsValue, ih, PosNum.cast_bit1, two_mul]
  | bit0 p ih => simp [trPosNum, bitsValue, ih, PosNum.cast_bit0, two_mul]

private theorem readNum (p : Num) : bitsValue (trNum p) = (p : ℕ) := by
  cases p with
  | zero => rfl
  | pos p => exact readPos p

theorem halt_singleton_injective : Function.Injective (fun y : ℕ => halt [y]) := by
  intro a b h
  have he : trNat a ++ [Γ'.cons] = trNat b ++ [Γ'.cons] :=
    congrArg (fun c : Cfg' => c.stk K'.main) h
  have same := congrArg bitsValue (List.append_cancel_right he)
  simpa only [trNat, readNum, Num.of_natCast, Nat.cast_id] using same

end OCA483436

open Turing Turing.PartrecToTM2 StateTransition
open Nat.Partrec.Code

theorem OMA.solution : OMA.R_mo_483436_R1.H1 := by
  have hu : Partrec₂ (fun e n : ℕ => (ofNatCode e).eval n) :=
    eval_part.comp ((Computable.ofNat _).comp Computable.fst) Computable.snd
  obtain ⟨c, spec⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₂.mpr hu)
  refine ⟨c, fun e n y => ?_⟩
  let v : List.Vector ℕ 2 := ⟨[e,n], rfl⟩
  have hs : c.eval [e,n] = List.singleton <$> (ofNatCode e).eval n := spec v
  rw [PartrecToTM2.tr_eval, hs]
  constructor
  · intro h
    exact Part.mem_map halt (Part.mem_map List.singleton h)
  · intro h
    obtain ⟨xs, hxs, heq⟩ := (Part.mem_map_iff halt).mp h
    obtain ⟨x, hx, rfl⟩ := (Part.mem_map_iff List.singleton).mp hxs
    exact OCA483436.halt_singleton_injective heq ▸ hx
