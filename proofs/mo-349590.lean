import OMAStatements.S_mo_349590
import Mathlib

namespace OMA_H_S
open CategoryTheory

theorem mc (X : Type) (x0 : X) (G A : Type) [AddCommGroup G] [AddCommGroup A]
    (K : AddSubgroup (X →₀ G))
    (hK : K = AddSubgroup.closure {v : X →₀ G | ∃ g : G, v = Finsupp.single x0 g}) :
    Nonempty (((X →₀ G) ⧸ K →+ A) ≃ {φ : X → (G →+ A) // φ x0 = 0}) := by
  have mem : ∀ g : G, Finsupp.single x0 g ∈ K := fun g => by
    rw [hK]; exact AddSubgroup.subset_closure ⟨g, rfl⟩
  have le : ∀ φ : X → (G →+ A), φ x0 = 0 → K ≤ (Finsupp.liftAddHom φ).ker := by
    intro φ h
    rw [hK, AddSubgroup.closure_le]
    rintro v ⟨g, rfl⟩
    simp [h]
  refine ⟨{ toFun := fun f => ⟨fun x => (f.comp (QuotientAddGroup.mk' K)).comp (Finsupp.singleAddHom x), ?_⟩
            invFun := fun φ => QuotientAddGroup.lift K (Finsupp.liftAddHom φ.1) (le φ.1 φ.2)
            left_inv := ?_
            right_inv := ?_ }⟩
  · ext g
    have : (QuotientAddGroup.mk' K) (Finsupp.single x0 g) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).2 (mem g)
    change f ((QuotientAddGroup.mk' K) (Finsupp.single x0 g)) = 0
    rw [this, map_zero]
  · intro f
    apply QuotientAddGroup.addMonoidHom_ext
    apply Finsupp.addHom_ext
    intro x g
    simp
  · intro φ
    apply Subtype.ext
    funext x
    ext g
    simp

theorem bq (H : Type) [AddCommGroup H]
    (K : AddSubgroup (Bool →₀ H))
    (hK : K = AddSubgroup.closure {v : Bool →₀ H | ∃ h : H, v = Finsupp.single false h}) :
    Nonempty (((Bool →₀ H) ⧸ K) ≃+ H) := by
  have le : K ≤ (Finsupp.applyAddHom (M := H) true).ker := by
    rw [hK, AddSubgroup.closure_le]
    rintro v ⟨g, rfl⟩
    simp
  let f := QuotientAddGroup.lift K (Finsupp.applyAddHom true) le
  let i : H →+ (Bool →₀ H) ⧸ K := (QuotientAddGroup.mk' K).comp (Finsupp.singleAddHom true)
  have h1 : i.comp f = AddMonoidHom.id _ := by
    apply QuotientAddGroup.addMonoidHom_ext
    apply Finsupp.addHom_ext
    intro x g
    cases x
    · have : (QuotientAddGroup.mk' K) (Finsupp.single false g) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).2 (by rw [hK]; exact AddSubgroup.subset_closure ⟨g, rfl⟩)
      simp [i, f, this]
    · simp [i, f]
  refine ⟨{ toFun := f, invFun := i, left_inv := fun x => DFunLike.congr_fun h1 x,
            right_inv := fun x => ?_, map_add' := f.map_add }⟩
  simp [i, f]

theorem sub (n m : ℕ) (h : m ≠ n) (G H : AddCommGrpCat.{0}) :
    Subsingleton
      ((HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.down ℕ) n).obj G ⟶
       (HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.down ℕ) m).obj H) := by
  refine ⟨fun a b => ?_⟩
  apply HomologicalComplex.from_single_hom_ext
  exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) m H n h.symm).eq_of_tgt _ _

end OMA_H_S

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_349590.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n G H
    refine ⟨⟨(Functor.FullyFaithful.ofFullyFaithful _).homEquiv.symm⟩, ?_, ?_, ?_⟩
    · exact ⟨(CategoryTheory.Abelian.DoldKan.equivalence (A := AddCommGrpCat.{0})).fullyFaithfulInverse.homEquiv.symm.trans
        (Functor.FullyFaithful.ofFullyFaithful _).homEquiv.symm⟩
    · refine ⟨(Equiv.ofBijective (fun f => (HomotopyCategory.quotient AddCommGrpCat.{0} (ComplexShape.down ℕ)).map f)
        ⟨?_, Functor.map_surjective _⟩).symm.trans (Functor.FullyFaithful.ofFullyFaithful _).homEquiv.symm⟩
      intro a b hab
      have ht := HomotopyCategory.homotopyOfEq _ _ hab
      apply HomologicalComplex.from_single_hom_ext
      rw [ht.comm n]
      simp [dNext, prevD]
    · intro m hm
      have := OMA_H_S.sub n m hm G H
      exact ⟨this, (CategoryTheory.Abelian.DoldKan.equivalence (A := AddCommGrpCat.{0})).fullyFaithfulInverse.homEquiv.symm.subsingleton⟩
  · intro _ _ n G H
    exact ⟨⟨(Functor.FullyFaithful.ofFullyFaithful _).homEquiv.symm⟩, ⟨Abelian.Ext.addEquiv₀.toEquiv⟩⟩
  · intro X x0 G H A _ _ _
    refine ⟨OMA_H_S.mc X x0 G A _ rfl, ?_⟩
    intro K0G K0H
    obtain ⟨e1⟩ := OMA_H_S.mc Bool false G ((Bool →₀ H) ⧸ K0H) K0G rfl
    obtain ⟨e2⟩ := OMA_H_S.bq H K0H rfl
    have e3 : {φ : Bool → (G →+ ((Bool →₀ H) ⧸ K0H)) // φ false = 0} ≃ (G →+ ((Bool →₀ H) ⧸ K0H)) :=
      { toFun := fun φ => φ.1 true
        invFun := fun f => ⟨fun b => cond b f 0, rfl⟩
        left_inv := fun φ => by
          apply Subtype.ext
          funext b
          cases b
          · exact φ.2.symm
          · rfl
        right_inv := fun f => rfl }
    exact ⟨(e1.trans e3).trans
      { toFun := fun f => e2.toAddMonoidHom.comp f
        invFun := fun f => e2.symm.toAddMonoidHom.comp f
        left_inv := fun f => by ext x; simp
        right_inv := fun f => by ext x; simp }⟩
