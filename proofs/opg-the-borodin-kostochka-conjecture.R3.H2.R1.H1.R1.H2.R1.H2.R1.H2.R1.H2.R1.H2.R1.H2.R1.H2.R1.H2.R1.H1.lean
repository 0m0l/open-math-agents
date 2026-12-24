import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro S L X _ _ _ C U P maximize unique
  let tips (s : S) := univ.filter fun i : L => ∃ x ∈ U s, P i x
  obtain ⟨s, hs, best⟩ := maximize fun t => (tips t).card
  let I := tips s
  have chooseTip (i : I) : ∃ x ∈ U s, P i.val x := (mem_filter.mp i.property).2
  choose tip atRoot certified using chooseTip
  let H := I.attach.image tip
  have representative (x : X) (hx : x ∈ H) : ∃ i : I, tip i = x := by
    obtain ⟨i, _, h⟩ := mem_image.mp hx
    exact ⟨i, h⟩
  let pick (x : X) (hx : x ∈ H) := Classical.choose (representative x hx)
  have pick_spec x hx : tip (pick x hx) = x := Classical.choose_spec (representative x hx)
  let label (x : X) : L := if hx : x ∈ H then (pick x hx).val else Classical.choice ‹Nonempty L›
  have label_eq x hx : label x = (pick x hx).val := dif_pos hx
  refine ⟨s, hs, H, ?_, label, ?_, ?_, ?_⟩
  · intro x hx
    exact pick_spec x hx ▸ atRoot (pick x hx)
  · intro x hx y hy hxy
    have he : pick x hx = pick y hy :=
      Subtype.ext ((label_eq x hx).symm.trans (hxy.trans (label_eq y hy)))
    exact (pick_spec x hx).symm.trans ((congrArg tip he).trans (pick_spec y hy))
  · intro x hx
    rw [label_eq x hx]
    exact (congrArg (P (pick x hx).val) (pick_spec x hx)) ▸ certified (pick x hx)
  · intro t ht holds i x hx hi
    have sub : I ⊆ tips t := by
      intro j hj
      let k : I := ⟨j, hj⟩
      exact mem_filter.mpr ⟨mem_univ _, tip k, holds (mem_image.mpr ⟨k, mem_attach _ _, rfl⟩), certified k⟩
    have eq : I = tips t := eq_of_subset_of_card_le sub (best t ht)
    let k : I := ⟨i, eq.symm ▸ mem_filter.mpr ⟨mem_univ _, x, hx, hi⟩⟩
    have hk : tip k ∈ H := mem_image.mpr ⟨k, mem_attach _ _, rfl⟩
    exact unique t ht i (tip k) x (holds hk) hx (certified k) hi ▸ hk
