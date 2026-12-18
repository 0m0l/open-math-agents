import OMAStatements.S_mo_258398
import Mathlib

open OMA.S_mo_258398 Topology Filter

/-!
The printed condition holds in every space (take V = ∅ and W = univ), while the Sierpinski
space `Prop` is not regular: the closed set {False} has neighbourhood filter ⊤, which is not
disjoint from the neighbourhood filter `pure True` of the point True outside it.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258398.main) := by
  intro h
  have hP : PrintedCondition Prop := fun x U _ _ =>
    ⟨∅, Set.univ, isOpen_empty, isOpen_univ, Set.mem_univ x, Set.empty_inter _, Set.union_univ U⟩
  have hR : RegularSpace Prop := (h Prop).2 hP
  have hc : IsClosed ({False} : Set Prop) := by
    rw [← isOpen_compl_iff]
    have : ({False} : Set Prop)ᶜ = {True} := by
      ext p; simp
    rw [this]; exact isOpen_singleton_true
  have hd := hR.regular hc (show True ∉ ({False} : Set Prop) by simp)
  rw [nhdsSet_singleton, nhds_false, nhds_true, top_disjoint] at hd
  exact (Filter.pure_neBot (a := True)).ne hd
