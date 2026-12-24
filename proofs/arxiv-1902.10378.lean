import OMAStatements.S_arxiv_1902_10378
import Mathlib

open OMA.S_arxiv_1902_10378

theorem OMA.solution : type_of% @OMA.S_arxiv_1902_10378.main := by
  intro k Arc Endpoint _ T
  classical
  have hc : ∀ s : Bool, colorCount T s =
      (Finset.univ.filter fun e : Endpoint => (T.ends.symm e).2 = s).card := by
    intro s
    unfold colorCount
    rw [Finset.card_eq_sum_card_fiberwise (f := T.boundary) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    ext e
    simp [Finset.mem_filter]
  rw [hc, hc]
  let φ : Endpoint → Endpoint := fun e => T.ends ((T.ends.symm e).1, !(T.ends.symm e).2)
  apply Finset.card_bij' (fun e _ => φ e) (fun e _ => φ e)
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    simp [φ, he]
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    simp [φ, he]
  · intro e _
    simp [φ]
  · intro e _
    simp [φ]
