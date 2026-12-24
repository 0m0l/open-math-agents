import OMAStatements.S_mo_212543

/-!
Source: https://mathoverflow.net/questions/212543
Credit: @Kay0k1

Object-class recovery criterion: a tensor on enhancements descends uniquely along a surjective homotopy-class map iff indistinguishability is stable under tensoring on the right, assuming symmetry on classes. No coherence or actual stable-category descent asserted.
-/

open OMA.S_mo_212543

theorem OMA.solution : type_of% @OMA.S_mo_212543.main := by
  intro E T h m hs symm
  constructor
  · rintro ⟨t,ht,_⟩ x y z e
    rw [← ht, ← ht, e]
  · intro hc
    have hs2 := hs
    choose s he using hs2
    let t := fun a b => h (m (s a) (s b))
    have ht : ∀ x y, t (h x) (h y) = h (m x y) := by
      intro x y
      exact (hc _ x _ (he (h x))).trans ((symm _ _).trans
        ((hc _ y x (he (h y))).trans (symm y x)))
    refine ⟨t,ht,?_⟩
    intro u hu; funext a b
    obtain ⟨x,rfl⟩ := hs a
    obtain ⟨y,rfl⟩ := hs b
    exact (hu x y).trans (ht x y).symm
