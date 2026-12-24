import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_R3
import Mathlib

/-!
# A cyclic total colouring for an odd palette
Label the vertices injectively in ZMod q. Colour each edge by its endpoint
sum and each vertex by twice its label.
-/

open SimpleGraph

theorem OMA.solution : OMA.R_TotalColoringConjecture_total_coloring_conjecture_R3.H1 := by
  intro V _ _ G _ q ho hv _
  have : NeZero q := ⟨by obtain ⟨k,hk⟩ := ho; omega⟩
  let lab : V ↪ ZMod q := (Fintype.equivFin V).toEmbedding.trans
    ((Fin.castLEEmb hv).trans (Fintype.equivFinOfCardEq (ZMod.card q)).symm.toEmbedding)
  let col : ZMod q ≃ Fin q := Fintype.equivFinOfCardEq (ZMod.card q)
  let edge : Sym2 V → ZMod q :=
    Sym2.lift ⟨fun x y => lab x + lab y, fun _ _ => add_comm _ _⟩
  have dbl (x y : ZMod q) (h : x+x = y+y) : x = y := by
    obtain ⟨k,hk⟩ := ho
    have hz : 2 * (k : ZMod q) + 1 = 0 := by
      have hq : (q : ZMod q) = 0 := ZMod.natCast_self q
      exact (show 2 * (k : ZMod q) + 1 = (q : ZMod q) by rw [hk]; push_cast; rfl).trans hq
    linear_combination (x-y) * hz - (k : ZMod q) * h
  refine ⟨Sum.elim (fun x => col (lab x + lab x)) (fun e => col (edge e.val)), ?_, ?_, ?_⟩
  · intro u v huv he
    exact huv.ne (lab.injective (dbl _ _ (col.injective he)))
  · rintro e f hne ⟨v,he,hf⟩ h
    obtain ⟨x,hx⟩ := Sym2.mem_iff_exists.mp he
    obtain ⟨y,hy⟩ := Sym2.mem_iff_exists.mp hf
    have eq : edge e.val = edge f.val := col.injective h
    rw [hx,hy] at eq
    change lab v + lab x = lab v + lab y at eq
    exact hne (Subtype.ext (hx.trans (by rw [lab.injective (add_left_cancel eq), ← hy])))
  · intro v e he h
    obtain ⟨x,hx⟩ := Sym2.mem_iff_exists.mp he
    have eq : lab v + lab v = edge e.val := col.injective h
    rw [hx] at eq
    change lab v + lab v = lab v + lab x at eq
    have ha := e.property
    rw [hx] at ha
    exact (show G.Adj v x from ha).ne (lab.injective (add_left_cancel eq))
