import OMAStatements.S_mo_387086
import Mathlib
open OMA.S_mo_387086

theorem OMA.solution : type_of% @OMA.S_mo_387086.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro u w hu hw he hn hm
    cases hu with
    | nil => have : w = [] := by simpa [x] using congrArg List.length he |>.symm
             subst w; simp
    | @cons s t hs ht =>
      simp at hs
      rcases hs with rfl|rfl|rfl|rfl|rfl <;> simp [x] at he
      exact False.elim (hn ⟨[], t, .nil, ht, rfl⟩)
  · intro u w hu hw he
    have h := congrArg List.length he
    simp [x] at h
    have hu' : u = [] := List.length_eq_zero_iff.mp (by omega)
    have hw' : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst u; subst w; simp
  · let p := term [0,2,1,3] - term [0,1,2,3]
    refine ⟨p, ?_, [0,2,1,3], ?_, ?_⟩
    · have gen (s t : W) (hs : OK s) (ht : OK t) : ctx s t ∈ ideal := Submodule.subset_span ⟨s,t,hs,ht,rfl⟩
      have one (s : W) (hs : s ∈ ([[0],[1],[3],[0,1,2],[2,1,3]] : List W)) : OK s := by simpa using OK.cons hs OK.nil
      have h := ideal.sub_mem (gen [0,1,2] [3] (one _ (by decide)) (one _ (by decide))) (gen [0] [2,1,3] (one _ (by decide)) (one _ (by decide)))
      convert h using 1 <;> dsimp [ctx,x,p] <;> abel
    · constructor
      · norm_num [p,term,Finsupp.single_apply]
      · intro t ht
        by_cases h : t = [0,2,1,3]; exact Or.inl h
        by_cases h' : t = [0,1,2,3]; subst t; exact Or.inr (by unfold smaller; decide)
        simp [p,term,Finsupp.single_apply,Ne.symm h,Ne.symm h'] at ht
    · rintro ⟨a,b,ha,hb,he⟩
      cases ha with
      | nil => simp [x] at he
      | @cons s t hs ht =>
        simp at hs
        rcases hs with rfl|rfl|rfl|rfl|rfl <;> simp [x] at he
        cases ht with
        | nil => simp at he
        | @cons s t hs ht =>
          simp at hs
          rcases hs with rfl|rfl|rfl|rfl|rfl <;> simp at he
