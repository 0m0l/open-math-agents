import OMAStatements.S_mo_425993
import Mathlib

open SimpleGraph OMA.S_mo_425993

private abbrev pt (p q : ℕ) : SimpleGraph (Fin p × Fin q) := (completeGraph (Fin p)).comap Prod.fst

theorem OMA.solution : type_of% @OMA.S_mo_425993.main := by
  have pc {p q : ℕ} (hp : 2 ≤ p := by decide) (hq : 0 < q := by decide) : (pt p q).Connected := by
    have _ : Nonempty (Fin p × Fin q) := ⟨(⟨0, by omega⟩, ⟨0, hq⟩)⟩
    have _ : Nontrivial (Fin p) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
    refine ⟨fun x y => ?_⟩
    by_cases h : x.1 = y.1
    · obtain ⟨i, hi⟩ := exists_ne x.1
      exact ⟨Walk.cons (v := (i, x.2)) hi.symm (Walk.cons (by change i ≠ y.1; rwa [← h]) .nil)⟩
    · exact ⟨Walk.cons h .nil⟩
  have pi {p q : ℕ} (hp : 2 ≤ p := by decide) (hq : 0 < q := by decide) : properlyIrreducible (pt p q) := by
    let x : Fin p × Fin q := (⟨0, by omega⟩, ⟨0, hq⟩)
    let y : Fin p × Fin q := (⟨1, by omega⟩, ⟨0, hq⟩)
    have hxy : (pt p q).Adj x y := Fin.ne_of_val_ne (by simp [x, y])
    refine ⟨⟨⟨x, y, hxy.ne⟩⟩, fun ⟨A, B, P, Q, _, _, ⟨e⟩⟩ => hxy ?_⟩
    let z : A × B := ((e x).1, (e y).2)
    have h1 : x.1 = (e.symm z).1 := by_contra fun h => P.loopless.irrefl (e x).1 (by simpa [z] using (e.map_adj_iff.2 (show (pt p q).Adj x (e.symm z) from h)).1)
    have h2 : (e.symm z).1 = y.1 := by_contra fun h => Q.loopless.irrefl (e y).2 (by simpa [z] using (e.map_adj_iff.2 (show (pt p q).Adj (e.symm z) y from h)).2)
    exact h1.trans h2
  have ni {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
      (h : Fintype.card V ≠ Fintype.card W := by decide) : ¬ Nonempty (G ≃g H) :=
    fun ⟨e⟩ => h (Fintype.card_congr e.toEquiv)
  exact ⟨_, _, _, _, pt 2 2, pt 3 3, pt 3 2, pt 2 3, pc, pc, pc, pc, pi, pi, pi, pi,
    ⟨⟨⟨fun x => ((x.2.1, x.1.2), (x.1.1, x.2.2)), fun x => ((x.2.1, x.1.2), (x.1.1, x.2.2)), fun _ => rfl, fun _ => rfl⟩, and_comm⟩⟩,
    ni, ni, ni, ni⟩
