import OMAReductions.R_oeis_a121087_R1_H2_R1
import Mathlib
open Finset Filter

theorem OMA.solution : OMA.R_oeis_a121087_R1_H2_R1.H1 := by
  intro a b c
  constructor
  · intro h S hb he
    have H := h (fun x y z => S x y z ∧ S x (-y) z)
      ⟨hb,by simpa using hb⟩
    refine (H ?_).1
    rintro x y z ⟨hr,hs⟩
    have r := he x y z hr
    have s := he x (-y) z hs
    refine ⟨⟨hs,by simpa only [neg_neg] using hr⟩,
      ⟨by simpa only [neg_neg] using s.2.1,r.1⟩,?_,r.2.2.1⟩
    simpa only [neg_neg,sub_eq_add_neg] using s.2.2.2
  · intro h S hb hs
    apply h S hb
    intro x y z hr
    have r := hs x y z hr
    refine ⟨(hs _ _ _ r.2.1).1,(hs _ _ _ r.1).2.1,(hs _ _ _ r.2.2).1,?_⟩
    simpa only [sub_neg_eq_add] using (hs _ _ _ r.1).2.2
