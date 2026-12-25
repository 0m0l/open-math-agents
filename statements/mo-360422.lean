import Mathlib

/-!
# Reflexive vs. pseudo-coherent abelian groups

Source: https://mathoverflow.net/questions/360422

Over `ℤ`, an abelian group `M` is pseudo-coherent if it admits a resolution by finitely generated
projective `ℤ`-modules, and derived-reflexive if the canonical evaluation map
`M → RHom(RHom(M, ℤ), ℤ)` in `D(Mod_ℤ)` is a quasi-isomorphism. Using the two-term injective
resolution `0 → ℤ → ℚ → ℚ/ℤ → 0`, the double derived dual is represented by the three-term
total Hom complex `doubleDualDegNeg1 → doubleDualDeg0 → doubleDualDeg1`, and `IsDerivedReflexive`
states that `evalDeg0` induces an isomorphism on cohomology.
-/

namespace OMA.S_mo_360422

abbrev RatModInt : Type := ℚ ⧸ (Int.castAddHom ℚ).range

noncomputable def ratToModInt : ℚ →+ RatModInt :=
  QuotientAddGroup.mk' (Int.castAddHom ℚ).range

def postComp {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (g : B →+ C) : (A →+ B) →+ (A →+ C) :=
  { toFun := fun f => g.comp f
    map_zero' := AddMonoidHom.comp_zero g
    map_add' := fun f₁ f₂ => AddMonoidHom.comp_add g f₁ f₂ }

def preComp {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) : (B →+ C) →+ (A →+ C) :=
  { toFun := fun g => g.comp f
    map_zero' := AddMonoidHom.zero_comp f
    map_add' := fun g₁ g₂ => AddMonoidHom.add_comp g₁ g₂ f }

def evalHom (M B : Type) [AddCommGroup M] [AddCommGroup B] :
    M →+ ((M →+ B) →+ B) :=
  { toFun := fun m =>
      { toFun := fun f => f m
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    map_zero' := AddMonoidHom.ext fun f => map_zero f
    map_add' := fun m₁ m₂ => AddMonoidHom.ext fun f => map_add f m₁ m₂ }

abbrev doubleDualDegNeg1 (M : Type) [AddCommGroup M] : Type :=
  (M →+ RatModInt) →+ ℚ

abbrev doubleDualDeg0 (M : Type) [AddCommGroup M] : Type :=
  ((M →+ ℚ) →+ ℚ) × ((M →+ RatModInt) →+ RatModInt)

abbrev doubleDualDeg1 (M : Type) [AddCommGroup M] : Type :=
  (M →+ ℚ) →+ RatModInt

noncomputable def dNeg1 (M : Type) [AddCommGroup M] :
    doubleDualDegNeg1 M →+ doubleDualDeg0 M :=
  (preComp (postComp (A := M) ratToModInt)).prod (postComp ratToModInt)

noncomputable def d0 (M : Type) [AddCommGroup M] :
    doubleDualDeg0 M →+ doubleDualDeg1 M :=
  (postComp ratToModInt).comp (AddMonoidHom.fst _ _) -
    (preComp (postComp (A := M) ratToModInt)).comp (AddMonoidHom.snd _ _)

noncomputable def evalDeg0 (M : Type) [AddCommGroup M] :
    M →+ doubleDualDeg0 M :=
  (evalHom M ℚ).prod (evalHom M RatModInt)

def IsDerivedReflexive (M : Type) [AddCommGroup M] : Prop :=
  Function.Injective (dNeg1 M) ∧
  Function.Surjective (d0 M) ∧
  (∀ m : M, evalDeg0 M m ∈ (dNeg1 M).range → m = 0) ∧
  (∀ x : doubleDualDeg0 M, d0 M x = 0 →
    ∃ m : M, x - evalDeg0 M m ∈ (dNeg1 M).range)

def IsPseudoCoherent (M : Type) [AddCommGroup M] : Prop :=
  ∃ (P : ℕ → Type) (_ : ∀ n, AddCommGroup (P n))
    (_ : ∀ n, Module.Finite ℤ (P n)) (_ : ∀ n, Module.Projective ℤ (P n))
    (d : ∀ n, P (n + 1) →ₗ[ℤ] P n) (ε : P 0 →ₗ[ℤ] M),
    Function.Surjective ε ∧
    LinearMap.range (d 0) = LinearMap.ker ε ∧
    ∀ n, LinearMap.range (d (n + 1)) = LinearMap.ker (d n)

theorem main :
    ∀ (M : Type) [AddCommGroup M], IsDerivedReflexive M ↔ IsPseudoCoherent M := by
  sorry

end OMA.S_mo_360422
