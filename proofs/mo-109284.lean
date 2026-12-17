import OMAStatements.S_mo_109284
import Mathlib

/-!
Compare the three sums one crossing at a time. Only crossings between
the two distinguished arcs contribute to their differences.
-/

open OMA.S_mo_109284 in
theorem OMA.solution : type_of% @OMA.S_mo_109284.main := by
  have sums (cs : List Crossing) :
      othersSelfWrithe true false cs - othersSelfWrithe false false cs = interArcWrithe cs ∧
      othersSelfWrithe false false cs - othersSelfWrithe true true cs = interArcWrithe cs := by
    induction cs with
    | nil => simp [othersSelfWrithe, interArcWrithe]
    | cons c cs ih =>
      rcases c with ⟨a,b,s⟩
      unfold othersSelfWrithe interArcWrithe at ih ⊢
      simp only [List.map_cons, List.sum_cons]
      cases a <;> cases b <;> simp [sameComp, unorientedFactor] at ih ⊢ <;> omega
  have flip (s : Sign) : s.flip.val = -s.val := by cases s <;> rfl
  let rev (c : Crossing) : Crossing := {c with sign := c.sign.flip}
  have mir (a b : Bool) (cs : List Crossing) :
      othersSelfWrithe a b (cs.map rev) = -othersSelfWrithe a b cs := by
    induction cs with
    | nil => simp [othersSelfWrithe]
    | cons c cs ih =>
      unfold othersSelfWrithe at ih ⊢
      rw [List.map_cons, List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]
      simp only [rev, flip]
      split_ifs <;> ring
  have van (cs : List Crossing) (h : ∀ c ∈ cs, ¬((c.s1 = Strand.p1 ∧ c.s2 = Strand.p2) ∨
      (c.s1 = Strand.p2 ∧ c.s2 = Strand.p1))) : interArcWrithe cs = 0 := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      have hz := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
      have hc := h c (List.mem_cons_self ..)
      rcases c with ⟨a,b,s⟩
      unfold interArcWrithe at hz ⊢
      rw [List.map_cons, List.sum_cons, hz]
      cases a <;> cases b <;> simp at hc ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a,s,cs⟩
    cases a <;> simp [selfWrithe, FocusedLink.flipCenter, meanWrithe,
      orientedSmoothWrithe, unorientedSmoothWrithe, flip, (sums cs).1, (sums cs).2] <;> omega
  · rintro ⟨a,s,cs⟩
    have hi : interArcWrithe (cs.map rev) = -interArcWrithe cs := by
      rw [← (sums _).1, ← (sums cs).1, mir, mir]
      omega
    refine ⟨rfl, ?_, mir a false cs, mir (!a) false cs, mir true true cs, hi⟩
    change ((if a then s.flip.val else 0) + othersSelfWrithe a false (cs.map rev) =
      -((if a then s.val else 0) + othersSelfWrithe a false cs))
    rw [mir, flip]
    cases a <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  · intro cs extra h
    have hz := van extra (by
      rintro ⟨a,b,s⟩ hc
      specialize h _ hc
      cases a <;> cases b <;> simp [isDisjointCrossing] at h ⊢)
    unfold interArcWrithe at hz ⊢
    rw [List.map_append, List.sum_append, hz, add_zero]
  · rintro ⟨a,s,cs⟩ h
    have hz := van cs h
    have hs := sums cs
    cases a <;> simp [meanWrithe, orientedSmoothWrithe, unorientedSmoothWrithe, hz] <;> omega
  · intro s ext
    cases s <;> simp [interArcWrithe, Sign.flip, Sign.val]
  · decide
