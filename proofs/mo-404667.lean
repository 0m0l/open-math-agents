import OMAStatements.S_mo_404667
import Mathlib

/-!
The one-point structure with the total parthood relation is a finite model of the mereology
axioms. For the second part, pairing gives singletons; starting from an empty element `e`, the
iterated singletons `e, {e}, {{e}}, ...` are pairwise distinct (`e` has no member, and the only
member of `{x}` is `x`), so the universe is infinite.
-/

theorem OMA.solution : type_of% @OMA.S_mo_404667.main := by
  constructor
  · refine ⟨Unit, fun _ _ => True, inferInstance, ?_⟩
    unfold OMA.S_mo_404667.gemModel OMA.S_mo_404667.mereologicalOverlap
    refine ⟨⟨()⟩, fun _ => trivial, fun _ _ _ _ _ => trivial, fun _ _ _ _ => Subsingleton.elim _ _,
      fun _ _ h => absurd trivial h, fun S hS => ⟨(), fun _ => ?_⟩⟩
    obtain ⟨s, hs⟩ := hS
    exact ⟨fun _ => ⟨s, hs, (), trivial, trivial⟩, fun _ => ⟨(), trivial, trivial⟩⟩
  · intro N mem h
    obtain ⟨_, ⟨e, he⟩, hpair⟩ := h
    choose sing hsing using fun x => hpair x x
    have hinj : ∀ m n : ℕ, sing^[m] e = sing^[n] e → m = n := by
      intro m
      induction m with
      | zero =>
        intro n h
        cases n with
        | zero => rfl
        | succ n =>
          exfalso
          have h' : e = sing (sing^[n] e) := h.trans (Function.iterate_succ_apply' sing n e)
          have h1 : mem (sing^[n] e) (sing (sing^[n] e)) := (hsing _ _).mpr (Or.inl rfl)
          rw [← h'] at h1
          exact he _ h1
      | succ m ih =>
        intro n h
        cases n with
        | zero =>
          exfalso
          have h' : sing (sing^[m] e) = e := (Function.iterate_succ_apply' sing m e).symm.trans h
          have h1 : mem (sing^[m] e) (sing (sing^[m] e)) := (hsing _ _).mpr (Or.inl rfl)
          rw [h'] at h1
          exact he _ h1
        | succ n =>
          have h' : sing (sing^[m] e) = sing (sing^[n] e) :=
            ((Function.iterate_succ_apply' sing m e).symm.trans h).trans
              (Function.iterate_succ_apply' sing n e)
          have h1 : mem (sing^[m] e) (sing (sing^[m] e)) := (hsing _ _).mpr (Or.inl rfl)
          rw [h'] at h1
          have h2 : sing^[m] e = sing^[n] e := ((hsing _ _).mp h1).elim id id
          exact congrArg (· + 1) (ih n h2)
    exact Infinite.of_injective (fun n : ℕ => sing^[n] e) (fun m n h => hinj m n h)
