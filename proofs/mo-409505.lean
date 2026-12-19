import OMAStatements.S_mo_409505
import Mathlib

/-!
The commutative monoid is the quotient by isomorphism with multiplication induced by `t`.
Units, divisibility, irreducibility and primality are then translated through
representatives, using that `cl A = cl B` iff `A` and `B` are isomorphic.
-/

open CategoryTheory OMA.S_mo_409505 in
theorem OMA.solution : type_of% @OMA.S_mo_409505.main := by
  intro C _ t e h1 h2 h3 h4
  have hcl : ∀ A B : C, cl A = cl B ↔ Nonempty (A ≅ B) := fun A B =>
    ⟨fun h => @Quotient.exact _ (isoRel C) A B h, fun h => @Quotient.sound _ (isoRel C) A B h⟩
  let m : CommMonoid (Quotient (isoRel C)) :=
          { mul := Quotient.map₂ t (fun _ _ hA _ _ hD => h1 hA hD)
            one := cl e
            mul_assoc := by
              rintro ⟨A⟩ ⟨B⟩ ⟨D⟩
              show cl (t (t A B) D) = cl (t A (t B D))
              exact (hcl _ _).2 (h2 A B D)
            one_mul := by
              rintro ⟨A⟩
              show cl (t e A) = cl A
              exact (hcl _ _).2 (h3 A)
            mul_one := by
              rintro ⟨A⟩
              show cl (t A e) = cl A
              obtain ⟨f⟩ := h4 A e
              obtain ⟨g⟩ := h3 A
              exact (hcl _ _).2 ⟨f ≪≫ g⟩
            mul_comm := by
              rintro ⟨A⟩ ⟨B⟩
              show cl (t A B) = cl (t B A)
              exact (hcl _ _).2 (h4 A B) }
  refine ⟨m, ?_⟩
  intro _ _
  have hU : ∀ A, IsUnit (cl A) ↔ ∃ B, Nonempty (t A B ≅ e) := by
    intro A
    rw [isUnit_iff_exists_inv]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨B, rfl⟩ := Quotient.exists_rep y
      exact ⟨B, (hcl (t A B) e).1 hy⟩
    · rintro ⟨B, hB⟩
      exact ⟨cl B, (hcl (t A B) e).2 hB⟩
  have hD : ∀ A D, cl A ∣ cl D ↔ ∃ B, Nonempty (D ≅ t A B) := by
    intro A D
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨B, rfl⟩ := Quotient.exists_rep y
      exact ⟨B, (hcl D (t A B)).1 hy⟩
    · rintro ⟨B, hB⟩
      exact ⟨cl B, (hcl D (t A B)).2 hB⟩
  refine ⟨rfl, fun _ _ => rfl, hU, hD, ?_, ?_⟩
  · intro P
    rw [irreducible_iff]
    constructor
    · rintro ⟨k1, k2⟩
      refine ⟨fun h => k1 ((hU P).2 h), fun A B hP => ?_⟩
      rcases @k2 (cl A) (cl B) ((hcl P (t A B)).2 hP) with h | h
      · exact Or.inl ((hU A).1 h)
      · exact Or.inr ((hU B).1 h)
    · rintro ⟨k1, k2⟩
      refine ⟨fun h => k1 ((hU P).1 h), ?_⟩
      intro a b hab
      obtain ⟨A, rfl⟩ := Quotient.exists_rep a
      obtain ⟨B, rfl⟩ := Quotient.exists_rep b
      rcases k2 A B ((hcl P (t A B)).1 hab) with h | h
      · exact Or.inl ((hU A).2 h)
      · exact Or.inr ((hU B).2 h)
  · intro P
    constructor
    · rintro ⟨k1, k2⟩
      refine ⟨fun h => k1 ((hU P).2 h), fun A B hP => ?_⟩
      rcases k2 (cl A) (cl B) ((hD P (t A B)).2 hP) with h | h
      · exact Or.inl ((hD P A).1 h)
      · exact Or.inr ((hD P B).1 h)
    · rintro ⟨k1, k2⟩
      refine ⟨fun h => k1 ((hU P).1 h), ?_⟩
      intro a b hab
      obtain ⟨A, rfl⟩ := Quotient.exists_rep a
      obtain ⟨B, rfl⟩ := Quotient.exists_rep b
      rcases k2 A B ((hD P (t A B)).1 hab) with h | h
      · exact Or.inl ((hD P A).2 h)
      · exact Or.inr ((hD P B).2 h)
