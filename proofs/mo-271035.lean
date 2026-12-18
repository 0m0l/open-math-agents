import OMAStatements.S_mo_271035
import Mathlib.Algebra.Group.Basic

theorem OMA.solution : type_of% @OMA.S_mo_271035.main := by
  refine ⟨?_, ?_⟩
  · intro A _ L
    constructor
    · intro hnt B _ d hd φ hker
      refine ⟨fun h0 => hnt d hd (hker L h0), fun h0 => ?_⟩
      have hneg : d • (-L) = 0 := hker (-L) h0
      have hpos : d • L = 0 := by
        have hsum : d • L + d • (-L) = 0 := by
          rw [← nsmul_add, add_neg_cancel, nsmul_zero]
        rwa [hneg, add_zero] at hsum
      exact hnt d hd hpos
    · intro hall n hn h0
      let φ : A →+ A :=
        { toFun := fun x => n • x
          map_zero' := nsmul_zero n
          map_add' := fun x y => nsmul_add x y n }
      have hker : ∀ x : A, φ x = 0 → n • x = 0 := fun _ hx => hx
      exact (hall A n hn φ hker).1 h0
  · intro V₁ _ V₂ _ V₃ _ f g hf hexact
    refine ⟨?_, ?_⟩
    · rintro ⟨h1, h3⟩
      refine ⟨fun a b => ?_⟩
      have hg : g (a - b) = 0 := Subsingleton.elim _ _
      obtain ⟨y, hy⟩ := hexact (a - b) hg
      have hy0 : y = 0 := Subsingleton.elim y 0
      rw [hy0, map_zero] at hy
      exact sub_eq_zero.mp hy.symm
    · intro h2
      refine ⟨fun a b => hf (Subsingleton.elim (f a) (f b))⟩
