import OMAStatements.S_mo_466652
import Mathlib

-- Problem: mo-466652
-- Upstream: https://mathoverflow.net/questions/466652
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace OMA.Aux_mo_466652

variable {C : Type 1} [Category.{0} C]

lemma retractSeq {A : C} (f g : A ⟶ A) (h : f ≫ g = 𝟙 A) (n : ℕ) :
    ∃ a : ℕ → (A ⟶ A), a n = 𝟙 A ∧ ∀ i, f ≫ a (i+1) = a i := by
  induction n with
  | zero =>
    refine ⟨fun i => Nat.rec (motive := fun _ => A ⟶ A) (𝟙 A) (fun _ x => g ≫ x) i,
      rfl, fun i => ?_⟩
    simp [← Category.assoc, h]
  | succ n ih =>
    obtain ⟨a, ha, hw⟩ := ih
    refine ⟨fun i => Nat.casesOn (motive := fun _ => A ⟶ A) i (f ≫ a 0) a, ha, ?_⟩
    rintro (_ | i)
    · rfl
    · exact hw i

lemma epiStage (D : ℕ ⥤ Ind C) (Y : C) (e : Ind.yoneda.obj Y ≅ colimit D) :
    ∃ n, Epi (colimit.ι D n) := by
  let I := Ind.inclusion C
  let u := (Ind.yonedaCompInclusion (C := C)).symm.app Y ≪≫ I.mapIso e
  let E := I ⋙ (evaluation _ _).obj (op Y)
  obtain ⟨n, x, hx⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves E (colimit.isColimit D)) (yonedaEquiv u.hom)
  change ((I.map (colimit.ι D n)).app (op Y)) x = yonedaEquiv u.hom at hx
  have fac : yonedaEquiv.symm x ≫ I.map (colimit.ι D n) = u.hom := by
    apply yonedaEquiv.injective
    rw [← hx]
    change (I.map (colimit.ι D n)).app (op Y) (yonedaEquiv (yonedaEquiv.symm x)) = _
    rw [Equiv.apply_symm_apply]
  refine ⟨n, ⟨?_⟩⟩
  intro Z a b hab
  apply I.map_injective
  apply (cancel_epi u.hom).mp
  rw [← fac, Category.assoc, Category.assoc, ← I.map_comp, ← I.map_comp, hab]

lemma strict {A : C} (f g : A ⟶ A) (h : f ≫ g = 𝟙 A) (k : g ≫ f ≠ 𝟙 A) :
    ∃ X : Ind C, ∀ Y : C, IsEmpty (Ind.yoneda.obj Y ≅ X) := by
  let F := Ind.yoneda (C := C)
  let B := F.obj A
  let D := Functor.ofSequence (X := fun _ => B) (fun _ => F.map f)
  refine ⟨colimit D, fun Y => ⟨fun e => ?_⟩⟩
  obtain ⟨n, hn⟩ := epiStage D Y e
  have hfg : F.map f ≫ F.map g = 𝟙 B := by rw [← F.map_comp, h, F.map_id]
  obtain ⟨a, ha, hw⟩ := retractSeq _ _ hfg (n+1)
  let c : Cocone D := ⟨B, NatTrans.ofSequence a (by
    intro i
    simp [D, B]
    exact (hw i).trans (Category.comp_id (a i)).symm)⟩
  let j : ℕ → (B ⟶ colimit D) := fun i => colimit.ι D i
  let d : colimit D ⟶ B := colimit.desc D c
  have : Epi (j n) := hn
  have r : j (n+1) ≫ d = 𝟙 B :=
    (colimit.ι_desc c _).trans ha
  have w : F.map f ≫ j (n+1) = j n := by
    simpa [D] using! colimit.w D (homOfLE (n.le_add_right 1))
  apply k
  apply F.map_injective
  rw [F.map_comp, F.map_id]
  have q : d ≫ F.map g ≫ F.map f = d := by
    apply (cancel_epi (j n)).mp
    rw [← w, Category.assoc, Category.assoc, ← Category.assoc _ (d), r,
      Category.id_comp, Category.comp_id, ← Category.assoc, hfg, Category.id_comp]
  simpa only [← Category.assoc, r, Category.id_comp] using
    congrArg (fun t => j (n+1) ≫ t) q

abbrev R := CommRingCat.of (ℕ → ℤ)

def shift (p : ℕ → ℕ) : R ⟶ R :=
  CommRingCat.ofHom (RingHom.pi fun i => Pi.evalRingHom (fun _ : ℕ => ℤ) (p i))

lemma shifts : ∃ A : Scheme.{0}, ∃ f g : A ⟶ A, f ≫ g = 𝟙 A ∧ g ≫ f ≠ 𝟙 A := by
  let a := shift Nat.succ
  let b := shift Nat.pred
  have h : b ≫ a = 𝟙 R := by
    ext x i
    rfl
  have k : a ≫ b ≠ 𝟙 R := by
    intro he
    have z := congrArg (fun t : R ⟶ R => t.hom (fun i : ℕ => (i : ℤ)) 0) he
    exact one_ne_zero (show (1 : ℤ) = 0 from z)
  refine ⟨Spec R, Spec.map a, Spec.map b, ?_, ?_⟩
  · rw [← Spec.map_comp, h, Spec.map_id]
  · intro he
    rw [← Spec.map_comp, ← Spec.map_id] at he
    exact k (Spec.map_injective he)

end OMA.Aux_mo_466652

open OMA.Aux_mo_466652

theorem OMA.solution : type_of% @OMA.S_mo_466652.main := by
  obtain ⟨A, f, g, h, k⟩ := shifts
  refine ⟨⟨⟨.ofFullyFaithful _⟩, ⟨.ofFullyFaithful _⟩, inferInstance⟩,
    ⟨⟨.ofFullyFaithful _⟩, inferInstance⟩, strict f g h k, ?_⟩
  obtain ⟨X, hx⟩ := strict g.op f.op (by rw [← op_comp, h, op_id])
    (fun he => k (congrArg Quiver.Hom.unop he))
  exact ⟨op X, fun Y => ⟨fun e => (hx (op Y)).false e.unop.symm⟩⟩
