import OMAStatements.S_mo_248771
import Mathlib
-- Credit: @pankajarm
open Polynomial

namespace X259w3A

open OMA.S_mo_248771

theorem trans_inj {R B : Type} [CommRing R] [CommRing B] (f : R →+* B) (u : Bˣ)
    (hf : Function.Injective f) : Function.Injective (trans f u) := by
  intro p q h
  have key : ∀ r : R[X], (trans f u r).comp (C ((u⁻¹ : Bˣ) : B) * X) = r.map f := by
    intro r
    simp only [OMA.S_mo_248771.trans, RingHom.comp_apply, coe_compRingHom_apply, coe_mapRingHom]
    rw [comp_assoc]
    have : (C (u : B) * X).comp (C ((u⁻¹ : Bˣ) : B) * X) = X := by
      simp only [mul_comp, C_comp, X_comp]
      rw [← mul_assoc, ← C_mul, Units.mul_inv, C_1, one_mul]
    rw [this, comp_X]
  have h2 := congrArg (fun r => r.comp (C ((u⁻¹ : Bˣ) : B) * X)) h
  simp only [key] at h2
  exact map_injective f hf h2

variable {I : Type} {R : I → Type} [∀ i, CommRing (R i)]
  {J : I → I → Type} {B : (i j : I) → J i j → Type} [∀ i j e, CommRing (B i j e)]

theorem mem_iff (s : ∀ i j e, R i →+* B i j e) (t : ∀ i j e, R j →+* B i j e)
    (u : ∀ i j e, (B i j e)ˣ) (p : ∀ i, (R i)[X]) :
    p ∈ sectionRing s t u ↔
      ∀ i j e, trans (s i j e) (u i j e) (p i) = mapRingHom (t i j e) (p j) := Iff.rfl

theorem comp_zero [∀ i j, Nonempty (J i j)]
    (s : ∀ i j e, R i →+* B i j e) (t : ∀ i j e, R j →+* B i j e)
    (u : ∀ i j e, (B i j e)ˣ) (ht : ∀ i j e, Function.Injective (t i j e))
    (p : ∀ i, (R i)[X]) (hp : p ∈ sectionRing s t u) (i : I) (hi : p i = 0) (j : I) :
    p j = 0 := by
  obtain ⟨e⟩ := (inferInstance : Nonempty (J i j))
  have h := (mem_iff s t u p).1 hp i j e
  rw [hi, map_zero, coe_mapRingHom] at h
  exact map_injective _ (ht i j e) (by rw [← h, Polynomial.map_zero])

noncomputable def proj (s : ∀ i j e, R i →+* B i j e) (t : ∀ i j e, R j →+* B i j e)
    (u : ∀ i j e, (B i j e)ˣ) (i : I) : sectionRing s t u →+* (R i)[X] :=
  (Pi.evalRingHom (fun i => (R i)[X]) i).comp (sectionRing s t u).subtype

theorem proj_apply (s : ∀ i j e, R i →+* B i j e) (t : ∀ i j e, R j →+* B i j e)
    (u : ∀ i j e, (B i j e)ˣ) (i : I) (p : sectionRing s t u) : proj s t u i p = p.1 i := rfl

theorem proj_inj [∀ i j, Nonempty (J i j)]
    (s : ∀ i j e, R i →+* B i j e) (t : ∀ i j e, R j →+* B i j e)
    (u : ∀ i j e, (B i j e)ˣ) (ht : ∀ i j e, Function.Injective (t i j e)) (i : I) :
    Function.Injective (proj s t u i) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  rw [proj_apply] at hp
  exact Subtype.ext (funext fun j => comp_zero s t u ht p.1 p.2 i hp j)

theorem dom [Nonempty I] [∀ i, IsDomain (R i)] [∀ i j, Nonempty (J i j)]
    (s : ∀ i j e, R i →+* B i j e) (t : ∀ i j e, R j →+* B i j e)
    (u : ∀ i j e, (B i j e)ˣ) (ht : ∀ i j e, Function.Injective (t i j e)) :
    IsDomain (sectionRing s t u) :=
  Function.Injective.isDomain (proj s t u (Classical.arbitrary I))
    (proj_inj s t u ht _)

theorem icl [Nonempty I] [∀ i, IsDomain (R i)] [∀ i, IsIntegrallyClosed (R i)]
    [∀ i j, Nonempty (J i j)] [∀ i j e, IsDomain (B i j e)]
    (s : ∀ i j e, R i →+* B i j e) (t : ∀ i j e, R j →+* B i j e)
    (u : ∀ i j e, (B i j e)ˣ) (hs : ∀ i j e, Function.Injective (s i j e))
    (ht : ∀ i j e, Function.Injective (t i j e)) :
    IsIntegrallyClosed (sectionRing s t u) := by
  classical
  have : IsDomain (sectionRing s t u) := dom s t u ht
  rw [isIntegrallyClosed_iff (FractionRing (sectionRing s t u))]
  intro x hx
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (sectionRing s t u)) x
  have hb0 : (b : sectionRing s t u) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have hbi : ∀ i, (b : sectionRing s t u).1 i ≠ 0 := by
    intro i h
    apply hb0
    exact Subtype.ext (funext fun j => comp_zero s t u ht _ (b : sectionRing s t u).2 i h j)
  have hc : ∀ i, ∃ c : (R i)[X], c * (b : sectionRing s t u).1 i = (a : sectionRing s t u).1 i := by
    intro i
    let L := FractionRing (R i)[X]
    let g : sectionRing s t u →+* L := (algebraMap (R i)[X] L).comp (proj s t u i)
    have hg : Function.Injective g :=
      (IsFractionRing.injective (R i)[X] L).comp (proj_inj s t u ht i)
    let φ : FractionRing (sectionRing s t u) →+* L := IsFractionRing.lift hg
    have hcomp : (algebraMap (R i)[X] L).comp (proj s t u i) =
        φ.comp (algebraMap (sectionRing s t u) (FractionRing (sectionRing s t u))) := by
      ext y
      simp only [RingHom.comp_apply, φ, IsFractionRing.lift_algebraMap, g]
    have hint := IsIntegral.map_of_comp_eq (proj s t u i) φ hcomp hx
    obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    refine ⟨c, ?_⟩
    have hφ : φ (IsLocalization.mk' (FractionRing (sectionRing s t u)) a b) = g a / g b :=
      IsFractionRing.lift_mk' hg a b
    rw [hφ] at hc
    have hgb : g b ≠ 0 := by
      intro h
      exact hb0 (hg (by rw [h, map_zero]))
    rw [eq_div_iff hgb] at hc
    apply IsFractionRing.injective (R i)[X] L
    rw [map_mul]
    exact hc
  choose c hc using hc
  have hmem : (fun i => c i) ∈ sectionRing s t u := by
    rw [mem_iff]
    intro i j e
    have ha := (mem_iff s t u _).1 (a : sectionRing s t u).2 i j e
    have hb := (mem_iff s t u _).1 (b : sectionRing s t u).2 i j e
    have hne : trans (s i j e) (u i j e) ((b : sectionRing s t u).1 i) ≠ 0 := by
      intro h
      exact hbi i (trans_inj _ _ (hs i j e) (by rw [h, map_zero]))
    apply mul_right_cancel₀ hne
    rw [← map_mul, hc i, ha, hb, ← map_mul, hc j]
  refine ⟨⟨fun i => c i, hmem⟩, ?_⟩
  rw [IsLocalization.eq_mk'_iff_mul_eq, ← map_mul]
  congr 1
  exact Subtype.ext (funext fun i => hc i)

theorem fin : ∀ (I : Type) [Finite I] [Nonempty I]
      (A K : I → Type) [∀ i, CommRing (A i)] [∀ i, Field (K i)] [∀ i, Algebra (A i) (K i)]
      (J : I → I → Type) [∀ i j, Nonempty (J i j)]
      (B : (i j : I) → J i j → Type) [∀ i j e, CommRing (B i j e)] [∀ i j e, IsDomain (B i j e)]
      (s : ∀ i j e, integralClosure (A i) (K i) →+* B i j e)
      (t : ∀ i j e, integralClosure (A j) (K j) →+* B i j e)
      (u : ∀ i j e, (B i j e)ˣ),
      (∀ i j e, Function.Injective (s i j e)) →
      (∀ i j e, Function.Injective (t i j e)) →
      IsDomain (sectionRing s t u) ∧ IsIntegrallyClosed (sectionRing s t u) := by
  intro I _ _ A K _ _ _ J _ B _ _ s t u hs ht
  have : ∀ i, IsIntegrallyClosed (integralClosure (A i) (K i)) := fun i =>
    IsIntegrallyClosed.of_isIntegrallyClosedIn (integralClosure (A i) (K i)) (K i)
  exact ⟨dom s t u ht, icl s t u hs ht⟩

end X259w3A

theorem OMA.solution : type_of% @OMA.S_mo_248771.main := X259w3A.fin
