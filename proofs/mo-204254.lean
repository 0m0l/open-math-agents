import OMAStatements.S_mo_204254
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

open OMA.S_mo_204254

namespace OMA.P_mo_204254

def HasTriangle {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ f : Fin 3 ↪ V, ∀ i j, (⊤ : SimpleGraph (Fin 3)).Adj i j → G.Adj (f i) (f j)

theorem triangle {V : Type} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) :
    HasTriangle G := by
  let f : Fin 3 → V := ![a, b, c]
  have hf : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact (hab.ne h).elim
      | exact (hac.ne h).elim
      | exact (hbc.ne h).elim
      | exact (hab.ne' h).elim
      | exact (hac.ne' h).elim
      | exact (hbc.ne' h).elim
  refine ⟨⟨f, hf⟩, ?_⟩
  intro i j h
  have hij := h.ne
  fin_cases i <;> fin_cases j <;>
    first
    | exact (hij rfl).elim
    | exact hab
    | exact hac
    | exact hbc
    | exact hab.symm
    | exact hac.symm
    | exact hbc.symm

theorem triangles_of_neighbors {V : Type} {G : SimpleGraph V} {o a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : G.Adj o a) (hb : G.Adj o b) (hc : G.Adj o c) :
    HasTriangle G ∨ HasTriangle Gᶜ := by
  by_cases eab : G.Adj a b
  · exact Or.inl (triangle ha hb eab)
  by_cases eac : G.Adj a c
  · exact Or.inl (triangle ha hc eac)
  by_cases ebc : G.Adj b c
  · exact Or.inl (triangle hb hc ebc)
  exact Or.inr (triangle
    ((SimpleGraph.compl_adj G a b).2 ⟨hab, eab⟩)
    ((SimpleGraph.compl_adj G a c).2 ⟨hac, eac⟩)
    ((SimpleGraph.compl_adj G b c).2 ⟨hbc, ebc⟩))

set_option maxHeartbeats 1000000 in
theorem same_color :
    ∀ p : Fin 5 → Bool, ∃ (color : Bool) (a b c : Fin 5),
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ p a = color ∧ p b = color ∧ p c = color := by
  decide +kernel

theorem ramsey (G : SimpleGraph (Fin 6)) : HasTriangle G ∨ HasTriangle Gᶜ := by
  classical
  let p (i : Fin 5) := decide (G.Adj 0 i.succ)
  obtain ⟨color, a, b, c, hab, hac, hbc, ha, hb, hc⟩ := same_color p
  have hab' : a.succ ≠ b.succ := fun h => hab (Fin.succ_inj.mp h)
  have hac' : a.succ ≠ c.succ := fun h => hac (Fin.succ_inj.mp h)
  have hbc' : b.succ ≠ c.succ := fun h => hbc (Fin.succ_inj.mp h)
  cases color with
  | false =>
    have blue (i : Fin 5) (hi : p i = false) : Gᶜ.Adj 0 i.succ :=
      (SimpleGraph.compl_adj G _ _).2
        ⟨(Fin.succ_ne_zero i).symm, by simpa [p] using hi⟩
    have h := triangles_of_neighbors hab' hac' hbc' (blue a ha) (blue b hb) (blue c hc)
    simpa only [compl_compl] using h.symm
  | true =>
    have red (i : Fin 5) (hi : p i = true) : G.Adj 0 i.succ := by simpa [p] using hi
    exact triangles_of_neighbors hab' hac' hbc' (red a ha) (red b hb) (red c hc)

end OMA.P_mo_204254

open OMA.P_mo_204254

theorem OMA.solution : type_of% @OMA.S_mo_204254.main := by
  constructor
  · intro V W₁ W₂ F₁ F₂ G H hF hA red _
    rcases hA (F₁ ⊓ red) inf_le_left with ⟨f, hf⟩ | ⟨f, hf⟩
    · exact Or.inl ⟨f, fun u v huv => ((SimpleGraph.inf_adj _ _ _ _).1 (hf u v huv)).2⟩
    · refine Or.inr ⟨f, ?_⟩
      intro u v huv
      obtain ⟨hedge, hnred⟩ := hf u v huv
      exact ⟨hF hedge, fun hred => hnred ((SimpleGraph.inf_adj _ _ _ _).2 ⟨hedge, hred⟩)⟩
  · intro red _
    rcases ramsey red with h | ⟨f, hf⟩
    · exact Or.inl h
    · refine Or.inr ⟨f, ?_⟩
      intro u v huv
      obtain ⟨hne, hnred⟩ := (SimpleGraph.compl_adj red _ _).1 (hf u v huv)
      exact ⟨(SimpleGraph.top_adj _ _).2 hne, hnred⟩
