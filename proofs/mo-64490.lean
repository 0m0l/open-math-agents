import OMAStatements.S_mo_64490
open CategoryTheory
open OMA.S_mo_64490
namespace OMAAux_S_mo_64490

theorem main_aux : ¬ (∀ (C : Type) [SmallCategory C],
    ∀ (X Y : Cᵒᵖ ⥤ Type) (α β : X ⟶ Y), α ≠ β →
      ∃ s : Y ⟶ omega C, α ≫ s ≠ β ≫ s) := by
  intro h
  let C := CategoryTheory.SingleObj (Multiplicative (ZMod 2))
  let star : C := CategoryTheory.SingleObj.star _
  let g : star ⟶ star := (Multiplicative.ofAdd (1 : ZMod 2) : Multiplicative (ZMod 2))
  have hne : yoneda.map g ≠ 𝟙 (yoneda.obj star) := by
    intro e
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app e (Opposite.op star)) (𝟙 star)
    have h2 : 𝟙 star ≫ g = 𝟙 star := h1
    rw [Category.id_comp] at h2
    have h3 : (Multiplicative.ofAdd (1 : ZMod 2) : Multiplicative (ZMod 2)) = 1 := h2
    exact absurd h3 (by decide)
  obtain ⟨s, hs⟩ := h C _ _ _ _ hne
  apply hs
  have stable : ∀ (V : C) (S : Sieve V) (k : V ⟶ V), S.pullback k = S := by
    intro V S k
    ext W f
    show S (f ≫ k) ↔ S f
    constructor
    · intro hf
      have h1 := S.downward_closed hf (f ≫ Groupoid.inv (f ≫ k))
      rwa [Category.assoc, Groupoid.inv_comp, Category.comp_id] at h1
    · intro hf
      have h1 := S.downward_closed hf ((f ≫ k) ≫ Groupoid.inv f)
      rwa [Category.assoc, Groupoid.inv_comp, Category.comp_id] at h1
  ext U x
  show s.app U (x ≫ g) = s.app U x
  let k : U.unop ⟶ U.unop := (x ≫ g) ≫ Groupoid.inv x
  have hk : k ≫ x = x ≫ g := by
    simp only [k, Category.assoc, Groupoid.inv_comp, Category.comp_id]
  have nat : s.app U (k ≫ x) = (s.app U x).pullback k :=
    ConcreteCategory.congr_hom (s.naturality k.op) x
  rw [← hk, nat]
  exact stable _ _ k
end OMAAux_S_mo_64490

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_64490.main) := by exact @OMAAux_S_mo_64490.main_aux
