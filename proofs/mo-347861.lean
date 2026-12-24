import OMAStatements.S_mo_347861
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
Crux: an entailment between subobjects is a unique arrow-diagram map
over the identity. Pointwise tensor transports pairs of such squares.
For implication, test containment on pure tensors before currying.
-/

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.ComposableArrows
open OMA.S_mo_347861
noncomputable section
namespace Predicates
universe w z

theorem catRules : Categorical.{w,z} := by
  intro C _ _ F
  refine ⟨?_,?_,?_,fun _ _ _ _ _ _ => rfl,?_⟩
  · have m : F.CoreMonoidal := {
      εIso := Iso.refl _
      μIso := fun X Y => NatIso.ofComponents (fun _ => Iso.refl _) (by intros; simp [F])
      μIso_hom_natural_left := by intros; apply NatTrans.ext; funext i; simp [F, NatIso.ofComponents]
      μIso_hom_natural_right := by intros; apply NatTrans.ext; funext i; simp [F, NatIso.ofComponents]
      associativity := by intros; apply NatTrans.ext; funext i; simp [F, NatIso.ofComponents]
      left_unitality := by intros; apply NatTrans.ext; funext i; simp [F, NatIso.ofComponents]
      right_unitality := by intros; apply NatTrans.ext; funext i; simp [F, NatIso.ofComponents] }
    exact ⟨m.toMonoidal⟩
  · intro X Y φ
    refine ⟨φ.app 1,?_,fun f h => ?_⟩
    · apply hom_ext₁
      · have e := φ.naturality (homOfLE (show (0:Fin 2) ≤ 1 by decide))
        simpa [F] using e
      · rfl
    · exact congrArg (fun a => a.app 1) h
  · intro A B X s t _ _
    have square (φ : mk₁ s ⟶ mk₁ t) (h : φ.app 1 = 𝟙 X) : φ.app 0 ≫ t = s := by
      have e := φ.naturality (homOfLE (show (0:Fin 2) ≤ 1 by decide))
      change s ≫ φ.app 1 = φ.app 0 ≫ t at e
      rw [h] at e
      change s ≫ 𝟙 X = φ.app 0 ≫ t at e
      rw [Category.comp_id] at e
      exact e.symm
    constructor
    · intro h
      let g := Subobject.ofMkLEMk s t h
      have eg : g ≫ t = s := Subobject.ofMkLEMk_comp h
      refine ⟨homMk₁ g (𝟙 X) (by change s ≫ 𝟙 X = g ≫ t; rw [eg,Category.comp_id]),rfl,?_⟩
      intro φ hφ
      apply hom_ext₁
      · change φ.app 0 = g
        exact (cancel_mono t).mp ((square φ hφ).trans eg.symm)
      · exact hφ
    · rintro ⟨φ,hφ,_⟩
      exact Subobject.mk_le_mk_of_comm _ (square φ hφ)
  · exact ⟨fun h _ _ _ _ s t => h (mk₁ s) (mk₁ t),
      fun h P Q => h _ _ _ _ (P.map' 0 1) (Q.map' 0 1)⟩

open scoped TensorProduct

theorem linRules : LinearRules.{z} := by
  intro K A B D _ _ _ _ _ _ _ S T U
  refine ⟨TensorProduct.map_injective_of_flat_flat _ _ S.subtype_injective T.subtype_injective,
    le_antisymm ?_ ?_,?_,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | tmul a b =>
      rw [TensorProduct.map_tmul]
      exact Submodule.subset_span ⟨a,a.property,b,b.property,rfl⟩
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,b,hb,rfl⟩
    exact ⟨(⟨a,ha⟩ : S) ⊗ₜ[K] (⟨b,hb⟩ : T),TensorProduct.map_tmul ..⟩
  · intro f
    rw [Submodule.map_le_iff_le_comap,Submodule.map_le_iff_le_comap,tensorPred,
      Submodule.span_le]
    constructor
    · intro h a ha
      change ∀ b ∈ T, (TensorProduct.curry f) a b ∈ U
      intro b hb
      rw [TensorProduct.curry_apply]
      exact h ⟨a,ha,b,hb,rfl⟩
    · rintro h _ ⟨a,ha,b,hb,rfl⟩
      change f (a ⊗ₜ[K] b) ∈ U
      rw [← TensorProduct.curry_apply]
      exact h ha b hb
  · intro f g
    simp only [Submodule.map_le_iff_le_comap]
    exact ⟨fun h => ⟨fun _ hx => (h hx).1,fun _ hx => (h hx).2⟩,
      fun h _ hx => ⟨h.1 hx,h.2 hx⟩⟩
  · ext f
    rw [Submodule.mem_dualAnnihilator]
    exact Iff.rfl

end Predicates

theorem OMA.solution : type_of% @OMA.S_mo_347861.main :=
  ⟨Predicates.catRules,Predicates.linRules⟩
