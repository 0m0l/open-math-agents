import OMAStatements.S_mo_431902
import Mathlib.Data.Nat.Basic

open OMA.S_mo_431902

namespace PageProof

private theorem vanish (S : SpectralSequence) {r : Nat} {k : Int}
    (hr : 2 ≤ r) (h : RowConcentrated S r k) (p q : Int) (x : S.E r p q) :
    S.d r p q x = S.zero r (p + (r : Int)) (q + 1 - (r : Int)) := by
  by_cases e : q = k
  · exact h _ _ (by omega) _
  · rw [h p q e x, S.d_zero]

private def compose {A B C : Type} (f : Iso A B) (g : Iso B C) : Iso A C where
  toFun x := g.toFun (f.toFun x)
  invFun y := f.invFun (g.invFun y)
  left_inv x := by rw [g.left_inv, f.left_inv]
  right_inv y := by rw [f.right_inv, g.right_inv]

end PageProof

open PageProof

theorem OMA.solution : type_of% @OMA.S_mo_431902.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n S h r hr
    induction r, hr using Nat.le_induction with
    | base =>
      exact ⟨h, vanish S (by decide) h, fun _ _ => ⟨⟨id, id, fun _ => rfl, fun _ => rfl⟩⟩⟩
    | succ r hr ih =>
      obtain ⟨hc, hd, hi⟩ := ih
      let step := fun (p q : Int) =>
        S.pageStep r p q (p - r) (q - 1 + r) hr (by omega) (by omega) (hd p q) (hd _ _)
      have hn : RowConcentrated S (r + 1) (2 * (n : Int)) := by
        intro p q hq x
        let f := step p q
        have eq : f.invFun x = f.invFun (S.zero (r + 1) p q) :=
          (hc p q hq _).trans (hc p q hq _).symm
        exact (f.right_inv x).symm.trans ((congrArg f.toFun eq).trans (f.right_inv _))
      refine ⟨hn, vanish S (by omega) hn, ?_⟩
      intro p q
      obtain ⟨f⟩ := hi p q
      exact ⟨compose f (step p q)⟩
  · intro n D p
    constructor
    · intro c
      apply D.pairB_inj p
      intro b
      rw [← D.adj_s, ← D.adj_f, D.fShriek_sStar]
    · intro y
      apply D.pairE_inj _
      intro a
      rw [← D.adj_f, ← D.adj_s, D.sStar_fShriek]
  · intro n hn
    have h : 2 * (n : Int) ≠ 0 := by omega
    have e : BMCn n (2 * (n : Int)) = Int := if_pos rfl
    have u : BMPoint (2 * (n : Int)) = Unit := if_neg h
    have z : BMPoint 0 = Int := if_pos rfl
    rw [e, u, z]
    constructor
    · intro g
      exact ⟨0, 1, by decide, Subsingleton.elim _ _⟩
    · exact ⟨⟨id, id, fun _ => rfl, fun _ => rfl⟩⟩
