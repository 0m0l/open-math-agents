import OMAStatements.S_mo_209808

-- An arc over `N ⊇ A` gives `≡_N`, hence `≡_{M₀}` since `M₀ ⊆ N`; conversely `≡_{M₀}` is an arc
-- witnessed by `M₀` itself. `≡_{M₀}` is an equivalence relation, so it is the generated one.

namespace OMA.P209808

open FirstOrder FirstOrder.Language OMA.S_mo_209808

variable {L : Language} {M : Type*} [L.Structure M]

theorem sameType_mono {B C : Set M} (hBC : B ⊆ C) {a b : M}
    (h : SameTypeOver (L := L) C a b) : SameTypeOver (L := L) B a b := by
  intro k φ c
  exact h k φ (fun i => ⟨(c i : M), hBC (c i).2⟩)

theorem sameType_symm {B : Set M} {a b : M} (h : SameTypeOver (L := L) B a b) :
    SameTypeOver (L := L) B b a := fun k φ c => (h k φ c).symm

theorem sameType_trans {B : Set M} {a b d : M} (h1 : SameTypeOver (L := L) B a b)
    (h2 : SameTypeOver (L := L) B b d) : SameTypeOver (L := L) B a d :=
  fun k φ c => (h1 k φ c).trans (h2 k φ c)

theorem sameType_refl (B : Set M) (a : M) : SameTypeOver (L := L) B a a :=
  fun _ _ _ => Iff.rfl

end OMA.P209808

open OMA.P209808 OMA.S_mo_209808 in
theorem OMA.solution : type_of% @OMA.S_mo_209808.main := by
  intro L M _ A M₀ hA hmin
  have arc_iff : ∀ a b : M, LascarArc (L := L) A a b ↔ SameTypeOver (L := L) (M₀ : Set M) a b := by
    intro a b
    constructor
    · rintro ⟨N, hAN, h⟩
      exact sameType_mono (hmin N hAN) h
    · intro h
      exact ⟨M₀, hA, h⟩
  have gen_iff : ∀ a b : M, Relation.EqvGen (LascarArc (L := L) A) a b ↔
      SameTypeOver (L := L) (M₀ : Set M) a b := by
    intro a b
    constructor
    · intro h
      induction h with
      | rel x y hxy => exact (arc_iff x y).1 hxy
      | refl x => exact sameType_refl _ x
      | symm x y _ ih => exact sameType_symm ih
      | trans x y z _ _ ih1 ih2 => exact sameType_trans ih1 ih2
    · intro h
      exact Relation.EqvGen.rel _ _ ((arc_iff a b).2 h)
  exact ⟨gen_iff, fun a b => (gen_iff a b).trans (arc_iff a b).symm⟩
