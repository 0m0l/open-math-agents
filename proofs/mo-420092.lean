import OMAStatements.S_mo_420092

open OMA.S_mo_420092

namespace OMA.P_mo_420092
open CategoryTheory Opposite

universe v w

noncomputable def repOfBij {C : Type w} [Category.{v} C] (F : Cᵒᵖ ⥤ Type v) (R : C)
    (u : F.obj (op R)) (h : ∀ X : C, Function.Bijective (fun f : X ⟶ R => F.map f.op u)) :
    F.RepresentableBy R where
  homEquiv {X} := Equiv.ofBijective _ (h X)
  homEquiv_comp {X X'} f g := by
    simp

lemma repOfBij_id {C : Type w} [Category.{v} C] (F : Cᵒᵖ ⥤ Type v) (R : C)
    (u : F.obj (op R)) (h : ∀ X : C, Function.Bijective (fun f : X ⟶ R => F.map f.op u)) :
    (repOfBij F R u h).homEquiv (𝟙 R) = u := by
  simp [repOfBij]

lemma bij_of_rep {C : Type w} [Category.{v} C] (F : Cᵒᵖ ⥤ Type v) (R : C)
    (r : F.RepresentableBy R) (X : C) :
    Function.Bijective (fun f : X ⟶ R => F.map f.op (r.homEquiv (𝟙 R))) := by
  have : (fun f : X ⟶ R => F.map f.op (r.homEquiv (𝟙 R))) = r.homEquiv := by
    funext f
    rw [r.homEquiv_eq f]
  rw [this]
  exact r.homEquiv.bijective

end OMA.P_mo_420092

open CategoryTheory Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_420092.main := by
  intro C _ F
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨R, ⟨r⟩⟩
    refine ⟨R, r.homEquiv (𝟙 R), fun X a => ?_⟩
    have hb := OMA.P_mo_420092.bij_of_rep F R r X
    obtain ⟨f, hf⟩ := hb.2 a
    exact ⟨f, hf, fun g hg => hb.1 (hg.trans hf.symm)⟩
  · rintro ⟨R, u, h⟩
    have hb : ∀ X : C, Function.Bijective (fun f : X ⟶ R => F.map f.op u) := fun X =>
      ⟨fun f1 f2 hf => (h X (F.map f2.op u)).unique hf rfl, fun a => (h X a).exists⟩
    exact (OMA.P_mo_420092.repOfBij F R u hb).isRepresentable
  · intro R u
    constructor
    · rintro ⟨e, he⟩ X
      let r : F.RepresentableBy R := Functor.representableByEquiv.symm e
      have hu : r.homEquiv (𝟙 R) = u := by rw [← he]; rfl
      have := OMA.P_mo_420092.bij_of_rep F R r X
      rw [hu] at this
      exact this
    · intro h
      refine ⟨Functor.representableByEquiv (OMA.P_mo_420092.repOfBij F R u h), ?_⟩
      exact Eq.trans rfl (OMA.P_mo_420092.repOfBij_id F R u h)
  · intro R S e1 e2
    exact ⟨Yoneda.fullyFaithful.preimageIso (e1 ≪≫ e2.symm)⟩
