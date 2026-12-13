import OMAReductions.R_oeis_a285493_R1

namespace OMA.F1A285493
open OMA.S_oeis_a285493

theorem H1_holds : OMA.R_oeis_a285493_R1.H1 := by
  intro a ha
  refine ⟨fun n hn => (ha n hn).1, fun m hm n hn hmn => ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact (ha n hn).2.1 m hm h hmn
  · exact (ha m hm).2.1 n hn h hmn.symm

end OMA.F1A285493

theorem OMA.solution : OMA.R_oeis_a285493_R1.H1 := OMA.F1A285493.H1_holds
