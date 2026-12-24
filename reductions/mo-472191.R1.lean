import OMAStatements.S_mo_472191

/-!
Credit: @bigdegenenergy

The pointed center supplies an involution in the group of invertible classes.
This excludes the odd-order case. The existence problem for even order is left open.
-/

open CategoryTheory MonoidalCategory Limits
open OMA.S_mo_472191 (IsFusionCategory IsIntegral IsIsingType PtCenterIsSVec IsNondegenerate Centralizes)

namespace OMA.R_mo_472191_R1

/-- Odd-order obstruction for integral braided fusion categories of Ising type. -/
def H1 : Prop :=
  ∀ (C : Type) [Category.{0} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    [RigidCategory C] [BraidedCategory C],
    IsFusionCategory C → IsIntegral C → IsIsingType C → ¬ Odd (Nat.card (Units (Skeleton C)))

/-- Open remainder: existence with a finite, even-order group of invertible classes. -/
def H2 : Prop :=
  ∃ (C : Type) (_ : Category.{0} C) (_ : Abelian C) (_ : Linear ℂ C)
    (_ : MonoidalCategory C) (_ : MonoidalPreadditive C) (_ : MonoidalLinear ℂ C)
    (_ : RigidCategory C) (_ : BraidedCategory C),
    IsFusionCategory C ∧ IsIntegral C ∧ IsIsingType C ∧
      Finite (Units (Skeleton C)) ∧ Even (Nat.card (Units (Skeleton C)))

section

private theorem even_of_fermion (C : Type) [Category.{0} C] [Abelian C] [MonoidalCategory C]
    [BraidedCategory C] (h : PtCenterIsSVec C) : Even (Nat.card (Units (Skeleton C))) := by
  obtain ⟨f, _, _, _, hne, hff, _⟩ := h
  have hm : toSkeleton f * toSkeleton f = (1 : Skeleton C) := by
    rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
    exact toSkeleton_eq_toSkeleton_iff.mpr hff
  let u : Units (Skeleton C) := ⟨toSkeleton f, toSkeleton f, hm, hm⟩
  have hu : u ≠ 1 := by
    intro e
    apply hne
    exact toSkeleton_eq_toSkeleton_iff.mp (congrArg Units.val e)
  have hu2 : u ^ 2 = 1 := by
    rw [pow_two]
    apply Units.ext
    exact hm
  have hord : orderOf u = 2 :=
    ((Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hu2)).resolve_left
      (fun e => hu (orderOf_eq_one_iff.mp e))
  exact even_iff_two_dvd.mpr (hord ▸ orderOf_dvd_natCard u)

/-- The fermion class has order two, so Lagrange's theorem rules out odd order. -/
theorem odd_order_obstruction : H1 := by
  intro C _ _ _ _ _ _ _ _ _ _ hIsing
  exact Nat.not_odd_iff_even.mpr (even_of_fermion C hIsing.2.2)

private theorem simple_of_inverse {C : Type} [Category.{0} C] [Abelian C]
    [MonoidalCategory C] [MonoidalPreadditive C] [Simple (𝟙_ C)] {X Y : C}
    (e : X ⊗ Y ≅ 𝟙_ C) (e' : Y ⊗ X ≅ 𝟙_ C) : Simple X := by
  let E : C ≌ C := CategoryTheory.Equivalence.mk (tensorLeft X) (tensorLeft Y)
    ((leftUnitorNatIso C).symm ≪≫ (tensoringLeft C).mapIso e'.symm ≪≫ tensorLeftTensor Y X)
    ((tensorLeftTensor X Y).symm ≪≫ (tensoringLeft C).mapIso e ≪≫ leftUnitorNatIso C)
  haveI : (tensorLeft X).IsEquivalence := E.isEquivalence_functor
  have hs : Simple ((tensorLeft X).obj (𝟙_ C)) :=
    (simple_obj_iff (tensorLeft X) (𝟙_ C)).mpr inferInstance
  exact (Simple.iff_of_iso (ρ_ X)).mp hs

private theorem finite_invertible_classes (C : Type) [Category.{0} C] [Abelian C]
    [Linear ℂ C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear ℂ C] [RigidCategory C] (h : IsFusionCategory C) :
    Finite (Units (Skeleton C)) := by
  classical
  obtain ⟨_, _, ⟨n, S, hS⟩, hunit⟩ := h
  haveI : Simple (𝟙_ C) := hunit
  have hrep (u : Units (Skeleton C)) : ∃ i : Fin n, u.val = toSkeleton (S i) := by
    let X := (fromSkeleton C).obj u.val
    let Y := (fromSkeleton C).obj u.inv
    have hx : toSkeleton X = u.val := toSkeleton_fromSkeleton_obj _
    have hy : toSkeleton Y = u.inv := toSkeleton_fromSkeleton_obj _
    have e : toSkeleton (X ⊗ Y) = toSkeleton (𝟙_ C) := by
      rw [Skeleton.toSkeleton_tensorObj, hx, hy, ← Skeleton.one_eq]
      exact u.val_inv
    have e' : toSkeleton (Y ⊗ X) = toSkeleton (𝟙_ C) := by
      rw [Skeleton.toSkeleton_tensorObj, hy, hx, ← Skeleton.one_eq]
      exact u.inv_val
    obtain ⟨i, hi⟩ := hS X (simple_of_inverse (Skeleton.isoOfEq e) (Skeleton.isoOfEq e'))
    exact ⟨i, hx.symm.trans (toSkeleton_eq_toSkeleton_iff.mpr hi)⟩
  choose i hi using hrep
  apply Finite.of_injective i
  intro u v huv
  apply Units.ext
  exact (hi u).trans ((congrArg (fun j => toSkeleton (S j)) huv).trans (hi v).symm)

/-- The odd-order obstruction makes the finite even-order restriction exhaustive.
The forward implication also transfers a negative answer for that restriction. -/
theorem even_order_reduction (h₁ : H1) : (type_of% @OMA.S_mo_472191.main) ↔ H2 := by
  constructor
  · rintro ⟨C, c, a, l, m, p, ml, r, b, hf, hi, ht⟩
    exact ⟨C, c, a, l, m, p, ml, r, b, hf, hi, ht, finite_invertible_classes C hf,
      Nat.not_odd_iff_even.mp (h₁ C hf hi ht)⟩
  · rintro ⟨C, c, a, l, m, p, ml, r, b, hf, hi, ht, _, _⟩
    exact ⟨C, c, a, l, m, p, ml, r, b, hf, hi, ht⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_472191.main := by
  intro h₁ h₂
  exact (even_order_reduction h₁).mpr h₂

end

end OMA.R_mo_472191_R1
