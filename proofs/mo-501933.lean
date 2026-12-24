import OMAStatements.S_mo_501933

/-!
Source: https://mathoverflow.net/questions/501933
Credit: @Kay0k1

Discrete rational vector groups, assuming the degree-zero comparison with free rational chains. Bijectivity on free chains forces bijectivity of the original map. No motivic comparison or higher homotopy.
-/

open OMA.S_mo_501933

theorem OMA.solution : type_of% @OMA.S_mo_501933.main := by
  classical
  intro M N f T basis support h
  constructor
  · intro x y e
    have a := h.1 (show T (Finsupp.single x 1) = T (Finsupp.single y 1) by rw [basis, basis, e])
    by_contra ne
    have b := DFunLike.congr_fun a x
    simp [Finsupp.single_apply, ne, Ne.symm ne] at b
  · intro y
    obtain ⟨v, hv⟩ := h.2 (Finsupp.single y 1)
    by_contra hy
    have a := support v y (fun x e => hy ⟨x,e⟩)
    rw [hv, Finsupp.single_eq_same] at a
    exact one_ne_zero a
