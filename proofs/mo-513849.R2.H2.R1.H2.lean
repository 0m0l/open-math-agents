import OMAReductions.R_mo_513849_R2_H2_R1
import Mathlib

-- Credit: @pankajarm. Empty rectangle bound for a prescribed derangement.
open Finset
theorem OMA.solution : OMA.R_mo_513849_R2_H2_R1.H2 := by
  intro k n t m c I hsym hbound f hf σ hσ A B hrect
  let U (j : Fin t) := A.filter (fun x => f x = j)
  let V (j : Fin t) := B.filter (fun x => f x = j)
  have hpair (j : Fin t) : (U j).card + (V (σ j)).card ≤ m := by
    have hdis : Disjoint (U j) (V (σ j)) := by
      refine Finset.disjoint_left.mpr ?_
      intro x hx hy
      exact hσ j ((mem_filter.mp hy).2.symm.trans (mem_filter.mp hx).2)
    rw [← card_union_of_disjoint hdis]
    apply hbound
    intro x hx y hy hxy
    simp only [U, V, mem_union, mem_filter] at hx hy
    rcases hx with ⟨hxA, hx⟩ | ⟨hxB, hx⟩ <;> rcases hy with ⟨hyA, hy⟩ | ⟨hyB, hy⟩
    · exact hf x y hxy (hx.trans hy.symm)
    · exact fun h => hrect x hxA y hyB ⟨by rw [hx, hy], h⟩
    · rw [hsym x y]
      exact fun h => hrect y hyA x hxB ⟨by rw [hx, hy], h⟩
    · exact hf x y hxy (hx.trans hy.symm)
  have ha : A.card = ∑ j, (U j).card :=
    card_eq_sum_card_fiberwise (f := f) (t := univ) (fun x _ => mem_univ (f x))
  have hb : B.card = ∑ j, (V j).card :=
    card_eq_sum_card_fiberwise (f := f) (t := univ) (fun x _ => mem_univ (f x))
  calc
    A.card + B.card = ∑ j, ((U j).card + (V (σ j)).card) := by
      rw [ha, hb, sum_add_distrib, Equiv.sum_comp σ (fun j => (V j).card)]
    _ ≤ ∑ _j : Fin t, m := sum_le_sum (fun j _ => hpair j)
    _ = t * m := by simp
