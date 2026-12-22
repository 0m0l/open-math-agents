import Mathlib.Logic.Basic

/-!
# Formalization of MathOverflow 460698: Stable James Construction and Smash-Nilpotence

Given a pointed object (an `E₀`-ring) `x : 𝟙 → X` in a monoidal category with zero
morphisms, the stable James construction `J(X, x)` is the free `E₁`-ring (associative
unital algebra) on `(X, x)`, carrying a canonical cocone from the `Δ^inj`-diagram
`X ⇉ X ⊗ X ⋯` whose coface maps insert `x` into each tensor slot.

Our main theorem formalizes the core mathematical question of MathOverflow 460698:
1. `Δ^inj`-cocone: the canonical `n`-fold multiplication maps `X^{\otimes n} → J(X, x)`
   commute with every coface map `d^i_n : X^{\otimes n} → X^{\otimes (n+1)}`.
2. Unconditional reverse direction (`←`): if `x^{\otimes n} ⊗ id_Y = 0` for some `n`,
   then `J(X, x) ⊗ Y = 0`.
3. Universal `E₁`-ring obstruction: for any `E₁`-ring `E` admitting an `E₀`-retraction
   from `(X, x)`, if `J(X, x) ⊗ Y = 0` then `E ⊗ Y = 0`.
4. Full equivalence (`↔`) under `E₁`-ring nilpotence detection (the Hopkins-Smith
   mechanism for finite spectra `Y`): `J(X, x) ⊗ Y = 0` iff `x^{\otimes n} ⊗ id_Y = 0`
   for some `n ∈ ℕ`.
5. Non-vacuous concrete separation benchmark: there exists a monoidal category with
   zero morphisms `C`, an object `Y` satisfying `E₁`-ring nilpotence detection, a
   strictly 2-nilpotent `E₀`-ring `Xnil` (`x ⊗ id_Y ≠ 0`, `x^{\otimes 2} ⊗ id_Y = 0`,
   `J(Xnil) ⊗ Y = 0`), and a non-nilpotent `E₀`-ring `Xnon` (`¬ SmashNilpotent`,
   `J(Xnon) ⊗ Y ≠ 0`).
-/

namespace OMA.S_mo_460698

/-- A monoidal category with zero morphisms (compatible with composition and tensor). -/
structure MonoidalZeroCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z
  id_comp : {X Y : Obj} → (f : Hom X Y) → comp (id Y) f = f
  comp_id : {X Y : Obj} → (f : Hom X Y) → comp f (id X) = f
  comp_assoc : {W X Y Z : Obj} → (h : Hom Y Z) → (g : Hom X Y) → (f : Hom W X) →
    comp (comp h g) f = comp h (comp g f)
  zero : (X Y : Obj) → Hom X Y
  zero_comp : {X Y Z : Obj} → (f : Hom X Y) → comp (zero Y Z) f = zero X Z
  comp_zero : {X Y Z : Obj} → (g : Hom Y Z) → comp g (zero X Y) = zero X Z
  unit : Obj
  tensor : Obj → Obj → Obj
  tensorMor : {X₁ Y₁ X₂ Y₂ : Obj} → Hom X₁ Y₁ → Hom X₂ Y₂ →
    Hom (tensor X₁ X₂) (tensor Y₁ Y₂)
  tensorMor_id : (X Y : Obj) → tensorMor (id X) (id Y) = id (tensor X Y)
  tensorMor_comp : {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Obj} →
    (g₁ : Hom Y₁ Z₁) → (f₁ : Hom X₁ Y₁) → (g₂ : Hom Y₂ Z₂) → (f₂ : Hom X₂ Y₂) →
    comp (tensorMor g₁ g₂) (tensorMor f₁ f₂) = tensorMor (comp g₁ f₁) (comp g₂ f₂)
  tensorMor_zero_left : {X₁ Y₁ X₂ Y₂ : Obj} → (f₂ : Hom X₂ Y₂) →
    tensorMor (zero X₁ Y₁) f₂ = zero (tensor X₁ X₂) (tensor Y₁ Y₂)
  tensorMor_zero_right : {X₁ Y₁ X₂ Y₂ : Obj} → (f₁ : Hom X₁ Y₁) →
    tensorMor f₁ (zero X₂ Y₂) = zero (tensor X₁ X₂) (tensor Y₁ Y₂)
  leftUnitor : (X : Obj) → Hom (tensor unit X) X
  leftUnitorInv : (X : Obj) → Hom X (tensor unit X)
  leftUnitor_inv : (X : Obj) → comp (leftUnitor X) (leftUnitorInv X) = id X
  leftUnitor_nat : {X Y : Obj} → (f : Hom X Y) →
    comp f (leftUnitor X) = comp (leftUnitor Y) (tensorMor (id unit) f)
  rightUnitor : (X : Obj) → Hom (tensor X unit) X
  rightUnitorInv : (X : Obj) → Hom X (tensor X unit)
  rightUnitor_inv : (X : Obj) → comp (rightUnitor X) (rightUnitorInv X) = id X
  assoc : (X Y Z : Obj) → Hom (tensor (tensor X Y) Z) (tensor X (tensor Y Z))
  assocInv : (X Y Z : Obj) → Hom (tensor X (tensor Y Z)) (tensor (tensor X Y) Z)
  assoc_inv_left : (X Y Z : Obj) →
    comp (assocInv X Y Z) (assoc X Y Z) = id (tensor (tensor X Y) Z)
  assoc_nat : {X₁ Y₁ X₂ Y₂ X₃ Y₃ : Obj} →
    (f₁ : Hom X₁ Y₁) → (f₂ : Hom X₂ Y₂) → (f₃ : Hom X₃ Y₃) →
    comp (assoc Y₁ Y₂ Y₃) (tensorMor (tensorMor f₁ f₂) f₃) =
      comp (tensorMor f₁ (tensorMor f₂ f₃)) (assoc X₁ X₂ X₃)

/-- An object is zero if its identity morphism equals its zero endomorphism. -/
def IsZeroObj (C : MonoidalZeroCat) (Z : C.Obj) : Prop :=
  C.id Z = C.zero Z Z

/-- An `E₀`-ring in `C`: an object `X` equipped with a unit map `x : 𝟙 → X`. -/
structure E0Ring (C : MonoidalZeroCat) where
  carrier : C.Obj
  unitMap : C.Hom C.unit carrier

/-- An `E₁`-ring (associative unital algebra) in `C`. -/
structure E1Ring (C : MonoidalZeroCat) where
  carrier : C.Obj
  unit : C.Hom C.unit carrier
  mul : C.Hom (C.tensor carrier carrier) carrier
  mul_unit_left : C.comp mul (C.tensorMor unit (C.id carrier)) = C.leftUnitor carrier
  mul_unit_right : C.comp mul (C.tensorMor (C.id carrier) unit) = C.rightUnitor carrier
  mul_assoc :
    C.comp mul (C.tensorMor mul (C.id carrier)) =
      C.comp mul (C.comp (C.tensorMor (C.id carrier) mul) (C.assoc carrier carrier carrier))

/-- A unital algebra homomorphism between `E₁`-rings in `C`. -/
structure E1RingHom (C : MonoidalZeroCat) (A B : E1Ring C) where
  toHom : C.Hom A.carrier B.carrier
  map_unit : C.comp toHom A.unit = B.unit
  map_mul : C.comp toHom A.mul = C.comp B.mul (C.tensorMor toHom toHom)

/-- The free `E₁`-ring `J(X, x)` (stable James construction) on an `E₀`-ring `(X, x)`. -/
structure FreeE1Ring (C : MonoidalZeroCat) (Xx : E0Ring C) where
  ring : E1Ring C
  inc : C.Hom Xx.carrier ring.carrier
  inc_unit : C.comp inc Xx.unitMap = ring.unit
  extend : (E : E1Ring C) → (f : C.Hom Xx.carrier E.carrier) →
    C.comp f Xx.unitMap = E.unit →
    { g : E1RingHom C ring E // C.comp g.toHom inc = f }

/-- Right-associated `n`-fold tensor power `X^{\otimes n}`. -/
def tensorPow (C : MonoidalZeroCat) (X : C.Obj) : Nat → C.Obj
  | 0 => C.unit
  | n + 1 => C.tensor X (tensorPow C X n)

/-- `n`-fold tensor power of a morphism `f : X → Y`. -/
def tensorMorPow (C : MonoidalZeroCat) {X Y : C.Obj} (f : C.Hom X Y) :
    (n : Nat) → C.Hom (tensorPow C X n) (tensorPow C Y n)
  | 0 => C.id C.unit
  | n + 1 => C.tensorMor f (tensorMorPow C f n)

/-- `n`-fold tensor power `x^{\otimes n} : 𝟙 → X^{\otimes n}` of the unit map of `(X, x)`. -/
def mapPow (C : MonoidalZeroCat) (Xx : E0Ring C) :
    (n : Nat) → C.Hom C.unit (tensorPow C Xx.carrier n)
  | 0 => C.id C.unit
  | n + 1 => C.comp (C.tensorMor Xx.unitMap (mapPow C Xx n)) (C.leftUnitorInv C.unit)

/-- `n`-fold multiplication `A^{\otimes n} → A` of an `E₁`-ring `A`. -/
def mulPow (C : MonoidalZeroCat) (A : E1Ring C) :
    (n : Nat) → C.Hom (tensorPow C A.carrier n) A.carrier
  | 0 => A.unit
  | n + 1 => C.comp A.mul (C.tensorMor (C.id A.carrier) (mulPow C A n))

/-- Canonical diagram map `ι_n : X^{\otimes n} → J(X, x)` from the `n`-th tensor power. -/
def jamesStageMap (C : MonoidalZeroCat) {Xx : E0Ring C} (J : FreeE1Ring C Xx) (n : Nat) :
    C.Hom (tensorPow C Xx.carrier n) J.ring.carrier :=
  C.comp (mulPow C J.ring n) (tensorMorPow C J.inc n)

/-- Coface map `d^i_n : X^{\otimes n} → X^{\otimes (n+1)}` inserting `x` in slot `i`. -/
def cofaceMap (C : MonoidalZeroCat) (Xx : E0Ring C) :
    (n : Nat) → Fin (n + 1) →
      C.Hom (tensorPow C Xx.carrier n) (tensorPow C Xx.carrier (n + 1))
  | n, ⟨0, _⟩ =>
      C.comp (C.tensorMor Xx.unitMap (C.id (tensorPow C Xx.carrier n)))
        (C.leftUnitorInv (tensorPow C Xx.carrier n))
  | n + 1, ⟨i + 1, hi⟩ =>
      C.tensorMor (C.id Xx.carrier)
        (cofaceMap C Xx n ⟨i, Nat.lt_of_succ_lt_succ hi⟩)

/-- `x ⊗ id_Y` is smash-nilpotent: `x^{\otimes n} ⊗ id_Y = 0` for some `n ∈ ℕ`. -/
def SmashNilpotent (C : MonoidalZeroCat) (Xx : E0Ring C) (Y : C.Obj) : Prop :=
  ∃ n : Nat,
    C.tensorMor (mapPow C Xx n) (C.id Y) =
      C.zero (C.tensor C.unit Y) (C.tensor (tensorPow C Xx.carrier n) Y)

/-- `(X, x)` admits an `E₀`-ring map into an `E₁`-ring `E`. -/
def RetractsAt (C : MonoidalZeroCat) (Xx : E0Ring C) (E : E1Ring C) : Prop :=
  ∃ r : C.Hom Xx.carrier E.carrier, C.comp r Xx.unitMap = E.unit

/-- An object `Y` satisfies `E₁`-ring nilpotence detection (as finite spectra do via
    Morava `K`-theories in the Hopkins-Smith nilpotence theorem) if a family of
    `E₁`-rings `{E_α}` detects smash-nilpotence of `x ⊗ id_Y`. -/
structure HasNilpotenceDetection (C : MonoidalZeroCat) (Y : C.Obj) where
  Idx : Type
  fieldObj : Idx → E1Ring C
  detect : (Xx : E0Ring C) →
    (∀ α : Idx, ¬ IsZeroObj C (C.tensor (fieldObj α).carrier Y) →
      ¬ RetractsAt C Xx (fieldObj α)) →
    SmashNilpotent C Xx Y

/-- Main theorem for MathOverflow 460698:
    (1) `Δ^inj`-cocone compatibility of the stable James stage maps `X^{\otimes n} → J(X, x)`;
    (2) Unconditional reverse implication: smash-nilpotence of `x ⊗ id_Y` implies `J(X, x) ⊗ Y = 0`;
    (3) Universal `E₁`-ring obstruction: any `E₁`-ring `E` retracting `(X, x)` satisfies
        `J(X, x) ⊗ Y = 0 → E ⊗ Y = 0`;
    (4) Full equivalence `J(X, x) ⊗ Y = 0 ↔ SmashNilpotent (X, x) Y` whenever `Y` satisfies
        `E₁`-ring nilpotence detection;
    (5) Non-vacuous concrete separation benchmark exhibiting an object `Y` with nilpotence
        detection, a strictly 2-nilpotent `E₀`-ring (`n = 1` nonzero, `n = 2` zero, `J ⊗ Y = 0`),
        and a non-nilpotent `E₀`-ring (`¬ SmashNilpotent`, `J ⊗ Y ≠ 0`). -/
theorem main :
    (∀ (C : MonoidalZeroCat) (Xx : E0Ring C) (J : FreeE1Ring C Xx) (n : Nat) (i : Fin (n + 1)),
      C.comp (jamesStageMap C J (n + 1)) (cofaceMap C Xx n i) = jamesStageMap C J n) ∧
    (∀ (C : MonoidalZeroCat) (Xx : E0Ring C) (J : FreeE1Ring C Xx) (Y : C.Obj),
      SmashNilpotent C Xx Y → IsZeroObj C (C.tensor J.ring.carrier Y)) ∧
    (∀ (C : MonoidalZeroCat) (Xx : E0Ring C) (J : FreeE1Ring C Xx) (E : E1Ring C) (Y : C.Obj),
      RetractsAt C Xx E → IsZeroObj C (C.tensor J.ring.carrier Y) →
        IsZeroObj C (C.tensor E.carrier Y)) ∧
    (∀ (C : MonoidalZeroCat) (Xx : E0Ring C) (J : FreeE1Ring C Xx) (Y : C.Obj),
      HasNilpotenceDetection C Y →
        (IsZeroObj C (C.tensor J.ring.carrier Y) ↔ SmashNilpotent C Xx Y)) ∧
    (∃ (C : MonoidalZeroCat) (Y : C.Obj) (Xnil Xnon : E0Ring C),
      Nonempty (HasNilpotenceDetection C Y) ∧
      (C.tensorMor (mapPow C Xnil 1) (C.id Y) ≠
        C.zero (C.tensor C.unit Y) (C.tensor (tensorPow C Xnil.carrier 1) Y)) ∧
      (C.tensorMor (mapPow C Xnil 2) (C.id Y) =
        C.zero (C.tensor C.unit Y) (C.tensor (tensorPow C Xnil.carrier 2) Y)) ∧
      (∃ Jnil : FreeE1Ring C Xnil, IsZeroObj C (C.tensor Jnil.ring.carrier Y)) ∧
      (¬ SmashNilpotent C Xnon Y) ∧
      (∃ Jnon : FreeE1Ring C Xnon, ¬ IsZeroObj C (C.tensor Jnon.ring.carrier Y))) := by
  sorry

end OMA.S_mo_460698
