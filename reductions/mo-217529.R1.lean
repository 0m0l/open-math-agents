import OMAStatements.S_mo_217529

-- Credit: @bigdegenenergy

namespace OMA.R_mo_217529_R1

open OMA.S_mo_217529 (alt braidRelations ArtinGroup wordValue IsReducedWord)

/-- With no finite off-diagonal entries, geodesic representatives are unique, even without
requiring that their index sequences agree. -/
def H1 : Prop :=
  ∀ (B : Type) [Finite B] (M : CoxeterMatrix B),
    (∀ i j : B, i ≠ j → M i j = 0) →
    ∀ w₁ w₂ : List (B × Bool),
      IsReducedWord M w₁ → IsReducedWord M w₂ →
      wordValue M w₁ = wordValue M w₂ → w₁ = w₂

section FreeCase

private theorem mk_word {B : Type} (M : CoxeterMatrix B) (w : List (B × Bool)) :
    PresentedGroup.mk (braidRelations M) (FreeGroup.mk w) = wordValue M w := by
  have hlift :
      FreeGroup.lift (PresentedGroup.of (rels := braidRelations M)) =
        PresentedGroup.mk (braidRelations M) := by
    apply FreeGroup.ext_hom
    intro i
    exact FreeGroup.lift_apply_of
  rw [← hlift, FreeGroup.lift_mk, wordValue]
  congr 1
  apply List.map_congr_left
  rintro ⟨i, b⟩ _
  cases b <;> rfl

private theorem free_projection_injective {B : Type} (M : CoxeterMatrix B)
    (hM : ∀ i j : B, i ≠ j → M i j = 0) :
    Function.Injective (PresentedGroup.mk (braidRelations M)) := by
  have hrel : ∀ r ∈ braidRelations M, FreeGroup.lift (FreeGroup.of : B → FreeGroup B) r = 1 := by
    rintro r ⟨⟨i, j⟩, rfl⟩
    rw [FreeGroup.lift_of_apply]
    change alt i j (M i j) * (alt j i (M i j))⁻¹ = 1
    by_cases hij : i = j
    · subst j
      exact mul_inv_cancel _
    · simp [hM i j hij, alt]
  let f : ArtinGroup M →* FreeGroup B := PresentedGroup.toGroup hrel
  have hcomp : f.comp (PresentedGroup.mk (braidRelations M)) = MonoidHom.id (FreeGroup B) := by
    apply FreeGroup.ext_hom
    intro i
    exact PresentedGroup.toGroup.of hrel
  have hleft : Function.LeftInverse f (PresentedGroup.mk (braidRelations M)) :=
    fun x => DFunLike.congr_fun hcomp x
  exact hleft.injective

/-- The free-group normal form of a geodesic word cannot be shorter. -/
private theorem reduce_eq_of_geodesic {B : Type} [DecidableEq B] (M : CoxeterMatrix B)
    (w : List (B × Bool)) (hw : IsReducedWord M w) : FreeGroup.reduce w = w := by
  have heq : wordValue M (FreeGroup.reduce w) = wordValue M w := by
    rw [← mk_word M (FreeGroup.reduce w), ← mk_word M w, FreeGroup.reduce.self]
  exact FreeGroup.reduce.red.sublist.eq_of_length_le (hw _ heq)

theorem free_case : H1 := by
  classical
  intro B _ M hM w₁ w₂ h₁ h₂ heq
  have hmk : FreeGroup.mk w₁ = FreeGroup.mk w₂ := by
    apply free_projection_injective M hM
    simpa only [mk_word] using heq
  simpa only [reduce_eq_of_geodesic M w₁ h₁, reduce_eq_of_geodesic M w₂ h₂] using
    FreeGroup.reduce.sound hmk

end FreeCase

/-- In a presentation with a finite off-diagonal entry, test only pairs that already
have opposite signs at their first generator. -/
def H2 : Prop :=
  ∀ (B : Type) [Finite B] (M : CoxeterMatrix B),
    (∃ i j : B, i ≠ j ∧ M i j ≠ 0) →
    ∀ (i : B) (u v : List (B × Bool)),
      u.map Prod.fst = v.map Prod.fst →
      IsReducedWord M ((i, true) :: u) → IsReducedWord M ((i, false) :: v) →
      wordValue M ((i, true) :: u) ≠ wordValue M ((i, false) :: v)

section FirstLetter

private theorem reduced_tail {B : Type} {M : CoxeterMatrix B} {a : B × Bool}
    {w : List (B × Bool)} (hw : IsReducedWord M (a :: w)) : IsReducedWord M w := by
  intro v hv
  have happ : wordValue M (a :: v) = wordValue M (a :: w) := by
    simp only [wordValue, List.map_cons, List.prod_cons] at hv ⊢
    rw [hv]
  simpa only [List.length_cons, Nat.succ_le_succ_iff] using hw (a :: v) happ

private theorem same_of_no_opposite_head {B : Type} (M : CoxeterMatrix B)
    (h : ∀ (i : B) (u v : List (B × Bool)),
      u.map Prod.fst = v.map Prod.fst →
      IsReducedWord M ((i, true) :: u) → IsReducedWord M ((i, false) :: v) →
      wordValue M ((i, true) :: u) ≠ wordValue M ((i, false) :: v))
    (w₁ w₂ : List (B × Bool)) (h₁ : IsReducedWord M w₁) (h₂ : IsReducedWord M w₂)
    (heq : wordValue M w₁ = wordValue M w₂) (hi : w₁.map Prod.fst = w₂.map Prod.fst) :
    w₁ = w₂ := by
  induction w₁ generalizing w₂ with
  | nil => cases w₂ <;> simp_all
  | cons a u ih =>
    cases w₂ with
    | nil => simp at hi
    | cons b v =>
      rcases a with ⟨i, e⟩
      rcases b with ⟨j, d⟩
      have hij : i = j ∧ u.map Prod.fst = v.map Prod.fst := by simpa using hi
      rcases hij with ⟨rfl, huv⟩
      have hed : e = d := by
        cases e <;> cases d
        · rfl
        · exact (h i v u huv.symm h₂ h₁ heq.symm).elim
        · exact (h i u v huv h₁ h₂ heq).elim
        · rfl
      subst d
      have hval : wordValue M u = wordValue M v := by
        apply mul_left_cancel (a := if e then PresentedGroup.of i else (PresentedGroup.of i)⁻¹)
        exact heq
      rw [ih v (reduced_tail h₁) (reduced_tail h₂) hval huv]

end FirstLetter

theorem main : H1 → H2 → type_of% @OMA.S_mo_217529.main := by
  classical
  intro h₁ h₂ B _ M w₁ w₂ hw₁ hw₂ heq hi
  by_cases hm : ∃ i j : B, i ≠ j ∧ M i j ≠ 0
  · exact same_of_no_opposite_head M (h₂ B M hm) w₁ w₂ hw₁ hw₂ heq hi
  · have hfree : ∀ i j : B, i ≠ j → M i j = 0 := by
      intro i j hij
      by_contra hne
      exact hm ⟨i, j, hij, hne⟩
    exact h₁ B M hfree w₁ w₂ hw₁ hw₂ heq

end OMA.R_mo_217529_R1
