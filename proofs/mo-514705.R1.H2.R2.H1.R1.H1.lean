import OMAReductions.R_mo_514705_R1_H2_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Adjoining `{a, b}` maps the members avoiding both points injectively to the members containing both.
Adding the counts for `a` and `b` then shows that one of the two points is abundant.
-/

open Finset in
theorem OMA.solution : OMA.R_mo_514705_R1_H2_R2_H1_R1.H1 := by
  intro n F a b hab hF huc
  have key : (F.filter fun A => a ∉ A ∧ b ∉ A).card ≤ (F.filter fun A => a ∈ A ∧ b ∈ A).card := by
    refine card_le_card_of_injOn (fun A => {a, b} ∪ A) ?_ ?_
    · intro A hA
      have hA := mem_filter.mp (mem_coe.mp hA)
      exact mem_coe.mpr (mem_filter.mpr ⟨huc _ hF A hA.1, by simp, by simp⟩)
    · intro A hA B hB hAB
      have hA := (mem_filter.mp (mem_coe.mp hA)).2
      have hB := (mem_filter.mp (mem_coe.mp hB)).2
      ext x
      have hx := Finset.ext_iff.mp hAB x
      simp only [mem_union, mem_insert, mem_singleton] at hx
      by_cases hxa : x = a
      · subst hxa; simp [hA.1, hB.1]
      by_cases hxb : x = b
      · subst hxb; simp [hA.2, hB.2]
      simpa [hxa, hxb] using hx
  have split (p q : Finset (Fin n) → Prop) [DecidablePred p] [DecidablePred q] :
      (F.filter p).card = (F.filter fun A => p A ∧ q A).card +
        (F.filter fun A => p A ∧ ¬ q A).card := by
    rw [← card_filter_add_card_filter_not (s := F.filter p) q, filter_filter, filter_filter]
  have e1 := split (fun A => a ∈ A) (fun A => b ∈ A)
  have e2 := split (fun A => a ∉ A) (fun A => b ∈ A)
  have e3 := split (fun A => b ∈ A) (fun A => a ∈ A)
  have e4 := split (fun A => b ∉ A) (fun A => a ∈ A)
  have c1 : (F.filter fun A => b ∈ A ∧ a ∈ A).card = (F.filter fun A => a ∈ A ∧ b ∈ A).card :=
    congrArg card (filter_congr fun A _ => and_comm)
  have c2 : (F.filter fun A => b ∈ A ∧ a ∉ A).card = (F.filter fun A => a ∉ A ∧ b ∈ A).card :=
    congrArg card (filter_congr fun A _ => and_comm)
  have c3 : (F.filter fun A => b ∉ A ∧ a ∈ A).card = (F.filter fun A => a ∈ A ∧ b ∉ A).card :=
    congrArg card (filter_congr fun A _ => and_comm)
  have c4 : (F.filter fun A => b ∉ A ∧ a ∉ A).card = (F.filter fun A => a ∉ A ∧ b ∉ A).card :=
    congrArg card (filter_congr fun A _ => and_comm)
  omega
