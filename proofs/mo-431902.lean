import OMAStatements.S_mo_431902
import Mathlib.Data.Int.Basic

open OMA.S_mo_431902

namespace OMA.P_mo_431902

theorem vanishes (SS : SpectralSequence) (r : Nat) (row : Int)
    (hr : 2 ≤ r) (h : RowConcentrated SS r row)
    (p q : Int) (x : SS.E r p q) :
    SS.d r p q x = SS.zero r (p + (r : Int)) (q + 1 - (r : Int)) := by
  by_cases hq : q = row
  · exact h _ _ (by omega) _
  · rw [h p q hq x]
    exact SS.d_zero r p q

def compose {A B C : Type} (f : Iso A B) (g : Iso B C) : Iso A C where
  toFun a := g.toFun (f.toFun a)
  invFun c := f.invFun (g.invFun c)
  left_inv a := by rw [g.left_inv, f.left_inv]
  right_inv c := by rw [f.right_inv, g.right_inv]

end OMA.P_mo_431902

open OMA.P_mo_431902

theorem OMA.solution : type_of% @OMA.S_mo_431902.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n SS h₂ r hr
    obtain ⟨k, rfl⟩ : ∃ k : Nat, r = 2 + k := ⟨r - 2, by omega⟩
    clear hr
    induction k with
    | zero =>
        exact ⟨h₂, vanishes SS 2 _ (by omega) h₂,
          fun _ _ => ⟨⟨id, id, fun _ => rfl, fun _ => rfl⟩⟩⟩
    | succ k ih =>
        obtain ⟨hrow, hd, hiso⟩ := ih
        have step (p q : Int) : Iso (SS.E (2 + k) p q) (SS.E (2 + k + 1) p q) :=
          SS.pageStep (2 + k) p q (p - ((2 + k : Nat) : Int))
            (q - 1 + ((2 + k : Nat) : Int)) (by omega) (by omega) (by omega)
            (hd p q) (hd _ _)
        have nextRow : RowConcentrated SS (2 + k + 1) (2 * (n : Int)) := by
          intro p q hq x
          calc
            x = (step p q).toFun ((step p q).invFun x) := ((step p q).right_inv x).symm
            _ = (step p q).toFun ((step p q).invFun (SS.zero (2 + k + 1) p q)) :=
              congrArg (step p q).toFun
                ((hrow p q hq _).trans (hrow p q hq _).symm)
            _ = SS.zero (2 + k + 1) p q := (step p q).right_inv _
        refine ⟨nextRow, vanishes SS _ _ (by omega) nextRow, ?_⟩
        intro p q
        obtain ⟨f⟩ := hiso p q
        exact ⟨compose f (step p q)⟩
  · intro n D p
    constructor
    · intro c
      apply D.pairB_inj p
      intro β
      calc
        D.pairB p β (D.sUpper p (D.fUpper p c)) =
            D.pairE _ (D.sStar p β) (D.fUpper p c) := (D.adj_s p β _).symm
        _ = D.pairB p (D.fShriek p (D.sStar p β)) c := (D.adj_f p _ c).symm
        _ = D.pairB p β c := by rw [D.fShriek_sStar]
    · intro γ
      apply D.pairE_inj _
      intro α
      calc
        D.pairE _ α (D.fUpper p (D.sUpper p γ)) =
            D.pairB p (D.fShriek p α) (D.sUpper p γ) := (D.adj_f p α _).symm
        _ = D.pairE _ (D.sStar p (D.fShriek p α)) γ := (D.adj_s p _ γ).symm
        _ = D.pairE _ α γ := by rw [D.sStar_fShriek]
  · intro n hn
    have hne : 2 * (n : Int) ≠ 0 := by omega
    unfold BMCn BMPoint
    rw [if_pos (rfl : 2 * (n : Int) = 2 * (n : Int)), if_neg hne,
      if_pos (rfl : (0 : Int) = 0)]
    constructor
    · intro g
      exact ⟨0, 1, by omega, Subsingleton.elim _ _⟩
    · exact ⟨⟨id, id, fun _ => rfl, fun _ => rfl⟩⟩
