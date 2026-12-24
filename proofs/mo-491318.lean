import OMAStatements.S_mo_491318

open OMA.S_mo_491318
open CategoryTheory Opposite AlgebraicTopology TopologicalSpace

namespace OMA.P_mo_491318

variable {B E : Type} [TopologicalSpace B] [TopologicalSpace E]
variable {p : C(E, B)} {U : Opens B}
variable (L : C(↥(U : Set B) × ↥(p ⁻¹' (U : Set B)), E))
variable (hL : ∀ x y, p (L (x,y)) = x.val)

def move {X : Type} [TopologicalSpace X] {A : Set E} {S : Set B}
    (hA : ∀ y, p y ∈ S → y ∈ A) (hS : S ⊆ U)
    (f : C(X, S)) (g : C(X, ↥(p ⁻¹' (U : Set B)))) : C(X, A) where
  toFun x := ⟨L (⟨f x, hS (f x).property⟩, g x),
    hA _ ((hL _ _).symm ▸ (f x).property)⟩
  continuous_toFun :=
    (L.continuous.comp (((continuous_subtype_val.comp f.continuous).subtype_mk
      (fun x => hS (f x).property)).prodMk g.continuous)).subtype_mk _

def liftContract {A : Set E} {S : Set B}
    (hA : ∀ y, y ∈ A ↔ p y ∈ S) (hS : S ⊆ U)
    (hId : ∀ y, L (⟨p y.val, y.property⟩, y) = y.val) (b : S)
    (H : ContinuousMap.Homotopy (ContinuousMap.id S) (ContinuousMap.const S b))
    (g : TopCat.of A ⟶ TopCat.of A)
    (hg : ∀ y : A, (g.hom y).val = L (⟨b, hS b.property⟩,
      ⟨y, hS ((hA y).mp y.property)⟩)) :
    TopCat.Homotopy (𝟙 (TopCat.of A)) g := by
  let f : C(A, S) :=
    ⟨fun y => ⟨p y, (hA y).mp y.property⟩,
      (p.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let k : C(A, ↥(p ⁻¹' (U : Set B))) :=
    ⟨fun y => ⟨y, hS ((hA y).mp y.property)⟩, continuous_subtype_val.subtype_mk _⟩
  refine ⟨move L hL (fun y => (hA y).mpr) hS
    (H.toContinuousMap.comp ((ContinuousMap.id _).prodMap f))
    (k.comp ContinuousMap.snd), ?_, ?_⟩
  · intro y
    apply Subtype.ext
    change L (⟨H.toContinuousMap (0, f y), _⟩, k y) = y.val
    have h := H.map_zero_left (f y)
    change H.toContinuousMap (0, f y) = f y at h
    exact (congrArg (fun x : S => L (⟨x, hS x.property⟩, k y)) h).trans (hId (k y))
  · intro y
    apply Subtype.ext
    change L (⟨H.toContinuousMap (1, f y), _⟩, k y) = (g.hom y).val
    have h := H.map_one_left (f y)
    change H.toContinuousMap (1, f y) = b at h
    exact (congrArg (fun x : S => L (⟨x, hS x.property⟩, k y)) h).trans (hg y).symm

lemma cohomotopy (n : ℕ) {X Y : TopCat.{0}} {f g : X ⟶ Y} (H : TopCat.Homotopy f g) :
    (sing ⋙ cohom n).map f.op = (sing ⋙ cohom n).map g.op := by
  have h :=
    (H.congr_homologyMap_singularChainComplexFunctor (op (ModuleCat.of ℂ ℂ)) n)
  exact congrArg (fun k => k.unop) h

set_option maxHeartbeats 800000 in
lemma basisIso {ι : Type} (U : ι → Opens B) (V : ι → Set E)
    (hV : ∀ i y, y ∈ V i ↔ p y ∈ U i)
    (hGood : Good U) (hTransport : ∀ i, Transport p (U i)) (n : ℕ)
    (W : Opens B) (hW : (W : Set B).Nonempty ∧ (∃ i, W ≤ U i) ∧ Contracts (W : Set B)) :
    IsIso ((Functor.whiskerRight (compare p U V hV) (cohom n)).app (op W)) := by
  obtain ⟨⟨b, hb⟩, ⟨i, hi⟩, hContract⟩ := hW
  obtain ⟨L, hL, hId⟩ := hTransport i
  let S := meet (fun j => (U j : Set B)) (indices U W)
  let D := meet V (indices U W)
  let A := p ⁻¹' (W : Set B)
  have hD (y : E) : y ∈ D ↔ p y ∈ S :=
    ⟨fun hy j hj => (hV j y).mp (hy j hj), fun hy j hj => (hV j y).mpr (hy j hj)⟩
  have hS : S ⊆ U i := fun _ hx => hx i hi
  have hbS : b ∈ S := fun j hj => hj hb
  obtain ⟨H₁⟩ := hContract ⟨b, hb⟩
  obtain ⟨H₂⟩ := hGood.2.1 (indices U W) ⟨i, hi⟩ ⟨b, hbS⟩
  let j : TopCat.of A ⟶ TopCat.of D := (restrictTo p U V hV).app W
  let k : C(D, ↥(p ⁻¹' (U i : Set B))) :=
    ⟨fun y => ⟨y, hS ((hD y).mp y.property)⟩, continuous_subtype_val.subtype_mk _⟩
  let r : TopCat.of D ⟶ TopCat.of A :=
    TopCat.ofHom (move L hL (fun _ h => h) hi (ContinuousMap.const D ⟨b, hb⟩) k)
  have h₁ : TopCat.Homotopy (𝟙 (TopCat.of A)) (j ≫ r) :=
    liftContract L hL (fun _ => Iff.rfl) hi hId ⟨b, hb⟩ H₁ _ (fun _ => rfl)
  have h₂ : TopCat.Homotopy (𝟙 (TopCat.of D)) (r ≫ j) :=
    liftContract L hL hD hS hId ⟨b, hbS⟩ H₂ _ (fun _ => rfl)
  let F := sing ⋙ cohom n
  change IsIso (F.map j.op)
  refine ⟨⟨F.map r.op, ?_, ?_⟩⟩
  · rw [← F.map_comp, ← op_comp, ← F.map_id]
    exact (cohomotopy n h₂).symm
  · rw [← F.map_comp, ← op_comp, ← F.map_id]
    exact (cohomotopy n h₁).symm

end OMA.P_mo_491318

open OMA.P_mo_491318

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_491318.main := by
  intro B E _ _ ι _ p U V hV hGood hTransport b n
  let α := Functor.whiskerRight (compare p U V hV) (cohom n)
  let S : Set (Opens (TopCat.of B)) := {W |
    (W : Set B).Nonempty ∧ (∃ i, W ≤ U i) ∧ Contracts (W : Set B)}
  have hB : Opens.IsBasis S := hGood.2.2
  have bij (W : Opens B) (hW : W ∈ {W : Opens B |
      (W : Set B).Nonempty ∧ (∃ i, W ≤ U i) ∧ Contracts (W : Set B)}) :
      Function.Bijective (α.app (op W)) := by
    letI : IsIso (α.app (op W)) := basisIso U V hV hGood hTransport n W hW
    exact ConcreteCategory.bijective_of_isIso _
  change IsIso ((TopCat.Presheaf.stalkFunctor Vec (X := TopCat.of B) b).map α)
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · exact TopCat.Presheaf.stalkFunctor_map_injective_of_isBasis
      (X := TopCat.of B) (C := Vec) (α := α) hB
      (fun W hW => (bij W hW).1) b
  · intro t
    obtain ⟨W, hb, hW, s, rfl⟩ := TopCat.Presheaf.exists_mem_germ_eq_of_isBasis hB (direct p ⋙ cohom n) b t
    obtain ⟨z, hz⟩ := (bij W hW).2 s
    refine ⟨TopCat.Presheaf.germ (X := TopCat.of B) (table U V ⋙ cohom n) W b hb z, ?_⟩
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, hz]
