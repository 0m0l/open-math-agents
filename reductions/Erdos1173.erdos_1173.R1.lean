import FormalConjectures.ErdosProblems.«1173»

/-!
# Erdős Problem 1173: splitting off the small-image case

For a set mapping `f` on `ω_{ω+1}` whose images have size at most `ℵ_ω`, every point has an
image of size below `ℵ_ω` or of size exactly `ℵ_ω`, and one of the two kinds of point occurs
`ℵ_{ω+1}` many times.

* `H1`: if `ℵ_{ω+1}` many points have an image of size below `ℵ_ω`, there is a free set of
  size `ℵ_{ω+1}`. This is the regular case of Hajnal's set mapping theorem (the images of
  `ℵ_{ω+1}` many of those points are bounded by one `ℵ_n`); it needs neither GCH nor the
  other set mapping conditions, so it is stated for an arbitrary map into the subsets.
* `H2`: the same conclusion, under GCH, when `ℵ_{ω+1}` many points have an image of size
  exactly `ℵ_ω`. This is the open core.

Both hypotheses are stated in universe `0`; `main` transports the problem there.
-/

namespace OMA.R_Erdos1173_erdos_1173_R1

open Cardinal Ordinal Set
open scoped Cardinal Ordinal

universe u

/-- **Small images.** A map from `ω_{ω+1}` to its subsets for which `ℵ_{ω+1}` many points have an image
of size below `ℵ_ω` has a free set of size `ℵ_{ω+1}`. -/
def H1 : Prop :=
  ∀ f : (ω_ (ω + 1 : Ordinal.{0})).ToType → Set (ω_ (ω + 1 : Ordinal.{0})).ToType,
    #{α : (ω_ (ω + 1 : Ordinal.{0})).ToType | #(f α) < ℵ_ ω} = ℵ_ (ω + 1) →
    ∃ Y : Set (ω_ (ω + 1 : Ordinal.{0})).ToType, Erdos1173.IsFreeSet f Y ∧ #Y = ℵ_ (ω + 1)

/-- **Full images.** Under GCH, a set mapping on `ω_{ω+1}` for which `ℵ_{ω+1}` many points
have an image of size exactly `ℵ_ω` has a free set of size `ℵ_{ω+1}`. -/
def H2 : Prop :=
  GCH →
  ∀ f : (ω_ (ω + 1 : Ordinal.{0})).ToType → Set (ω_ (ω + 1 : Ordinal.{0})).ToType,
    Erdos1173.IsSetMapping f →
    #{α : (ω_ (ω + 1 : Ordinal.{0})).ToType | #(f α) = ℵ_ ω} = ℵ_ (ω + 1) →
    ∃ Y : Set (ω_ (ω + 1 : Ordinal.{0})).ToType, Erdos1173.IsFreeSet f Y ∧ #Y = ℵ_ (ω + 1)

lemma lift_mk_preimage {A : Type} {B : Type u} (e : A ≃ B) (s : Set B) :
    Cardinal.lift.{u} #(e ⁻¹' s) = #s := by
  simp

lemma main_in_universe : H1 → H2 → type_of% @Erdos1173.erdos_1173.{u} := by
  intro h1 h2 hG f hf
  have hcard : Cardinal.lift.{u} #(ω_ (ω + 1 : Ordinal.{0})).ToType =
      Cardinal.lift.{0} #(ω_ (ω + 1 : Ordinal.{u})).ToType := by
    rw [mk_toType, mk_toType, Ordinal.card_omega, Ordinal.card_omega, Cardinal.lift_aleph]
    simp
  obtain ⟨e⟩ := Cardinal.lift_mk_eq'.1 hcard
  let f0 : (ω_ (ω + 1 : Ordinal.{0})).ToType → Set (ω_ (ω + 1 : Ordinal.{0})).ToType :=
    fun a => e ⁻¹' f (e a)
  have hω : Cardinal.lift.{u} (ℵ_ (ω : Ordinal.{0})) = ℵ_ (ω : Ordinal.{u}) := by
    rw [Cardinal.lift_aleph]; simp
  have hω1 : Cardinal.lift.{u} (ℵ_ (ω + 1 : Ordinal.{0})) = ℵ_ (ω + 1 : Ordinal.{u}) := by
    rw [Cardinal.lift_aleph]; simp
  have hf0 : Erdos1173.IsSetMapping f0 := by
    refine ⟨fun a ha => hf.1 (e a) ha, fun a => ?_, fun a b hab => ?_⟩
    · refine (Cardinal.lift_le (a := #(f0 a)) (b := ℵ_ ω)).1 ?_
      rw [lift_mk_preimage, hω]
      exact hf.2.1 (e a)
    · have : f0 a ∩ f0 b = e ⁻¹' (f (e a) ∩ f (e b)) := rfl
      rw [this]
      refine (Cardinal.lift_lt (a := #(e ⁻¹' (f (e a) ∩ f (e b)))) (b := ℵ_ ω)).1 ?_
      rw [lift_mk_preimage, hω]
      exact hf.2.2 (e a) (e b) fun h => hab (e.injective h)
  have hfin : ∀ Y0 : Set (ω_ (ω + 1 : Ordinal.{0})).ToType,
      Erdos1173.IsFreeSet f0 Y0 ∧ #Y0 = ℵ_ (ω + 1) →
      ∃ Y : Set (ω_ (ω + 1 : Ordinal.{u})).ToType,
        Erdos1173.IsFreeSet f Y ∧ #Y = ℵ_ (ω + 1) := by
    rintro Y0 ⟨hfree, hY0⟩
    refine ⟨e '' Y0, ?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      exact hfree a ha b hb fun h => hab (congrArg e h)
    · have h := Cardinal.mk_image_eq_lift e Y0 e.injective
      rw [hY0, hω1] at h
      simpa using h
  have hκ : ℵ₀ ≤ ℵ_ (ω + 1 : Ordinal.{0}) := Cardinal.aleph0_le_aleph _
  have hT : #(ω_ (ω + 1 : Ordinal.{0})).ToType = ℵ_ (ω + 1) := by
    rw [mk_toType, Ordinal.card_omega]
  have hcover : {α | #(f0 α) < ℵ_ ω} ∪ {α | #(f0 α) = ℵ_ ω} = Set.univ :=
    eq_univ_of_forall fun a => (hf0.2.1 a).lt_or_eq
  by_cases hA : #{α | #(f0 α) < ℵ_ ω} = ℵ_ (ω + 1)
  · obtain ⟨Y0, hY0⟩ := h1 f0 hA
    exact hfin Y0 hY0
  by_cases hB : #{α | #(f0 α) = ℵ_ ω} = ℵ_ (ω + 1)
  · obtain ⟨Y0, hY0⟩ := h2 hG f0 hf0 hB
    exact hfin Y0 hY0
  exfalso
  have hA' : #{α | #(f0 α) < ℵ_ ω} < ℵ_ (ω + 1) := lt_of_le_of_ne (hT ▸ mk_set_le _) hA
  have hB' : #{α | #(f0 α) = ℵ_ ω} < ℵ_ (ω + 1) := lt_of_le_of_ne (hT ▸ mk_set_le _) hB
  have hlt := lt_of_le_of_lt (mk_union_le _ _) (add_lt_of_lt hκ hA' hB')
  rw [hcover, mk_univ, hT] at hlt
  exact lt_irrefl _ hlt

theorem main : H1 → H2 → type_of% @Erdos1173.erdos_1173 :=
  main_in_universe

end OMA.R_Erdos1173_erdos_1173_R1
