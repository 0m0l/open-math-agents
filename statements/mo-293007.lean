import Mathlib.Algebra.Group.Basic

namespace OMA.S_mo_293007

/-!
# Steenrod cup-`i` obstructions to commutative models of cochain DGAs (`mo-293007`)

Source: https://mathoverflow.net/questions/293007

MathOverflow question 293007 asks why the existence of a DGA quasi-isomorphism
`g : C^*(BT, R) → H^*(BT, R)` (Gugenheim–May) into a strictly commutative DGA does not contradict
the non-existence of a commutative `E_∞` model for cochains on a space, focusing on how Steenrod
operations arising from higher cup-`i` products vanish on strictly commutative DGAs and obstruct
cup-`i`-preserving (`E_∞`) quasi-isomorphisms.

We formalize from first principles over characteristic `2` (`x + x = 0`):
1. **Steenrod operations from cup-`i` products**: For any `SteenrodDGA` `A` (an `𝔽₂`-DGA equipped
   with bilinear operations `⌣_i` satisfying Steenrod's coboundary formula
   `d(x ⌣_{i+1} y) = d(x) ⌣_{i+1} y + x ⌣_{i+1} d(y) + x ⌣_i y + y ⌣_i x`), the square
   `x ↦ x ⌣_{i+1} x` sends cocycles to cocycles, is well-defined on cohomology classes, and is
   additive on cohomology.
2. **Naturality and vanishing on strictly commutative DGAs**: Every `SteenrodDGAMor` commutes with
   `x ↦ x ⌣_{i+1} x`; every strictly commutative `𝔽₂`-DGA `B` carries a canonical `SteenrodDGA`
   structure (`strictCommSteenrodDGA`) with `⌣_{i+1} = 0`, on which all higher Steenrod squares
   vanish identically.
3. **General obstruction theorem**: If `A` admits a cocycle `x` whose Steenrod square `x ⌣_{i+1} x`
   is not a coboundary, then no `SteenrodDGAMor` from `A` to `strictCommSteenrodDGA B hB` is
   injective on cohomology (in particular, no cup-`i` quasi-isomorphism exists). Moreover, any DGA
   morphism `g : A → B` that is injective on cohomology cannot kill `x ⌣_{i+1} x`.
4. **Explicit non-contradiction witness**: There exist a `SteenrodDGA` `A` and a strictly
   commutative `𝔽₂`-DGA `B` admitting a DGA quasi-isomorphism `g : A → B` (preserving `d` and `⌣₀`,
   bijective on cohomology), yet admitting no `SteenrodDGAMor` from `A` to
   `strictCommSteenrodDGA B hB` that is injective on cohomology.
-/

/-- A differential graded algebra over `𝔽₂` (total graded additive group of characteristic `2`,
with coboundary `d` and associative bilinear cup product `cup` satisfying the Leibniz rule). -/
structure Char2DGA (A : Type) [AddCommGroup A] where
  char2 : ∀ x : A, x + x = 0
  d : A → A
  d_add : ∀ x y : A, d (x + y) = d x + d y
  d_sq : ∀ x : A, d (d x) = 0
  cup : A → A → A
  cup_add_left : ∀ x y z : A, cup (x + y) z = cup x z + cup y z
  cup_add_right : ∀ x y z : A, cup x (y + z) = cup x y + cup x z
  cup_assoc : ∀ x y z : A, cup (cup x y) z = cup x (cup y z)
  leibniz : ∀ x y : A, d (cup x y) = cup (d x) y + cup x (d y)

/-- Strict commutativity of the cup product on a characteristic-`2` DGA. -/
def IsStrictComm {A : Type} [AddCommGroup A] (D : Char2DGA A) : Prop :=
  ∀ x y : A, D.cup x y = D.cup y x

/-- A Steenrod cup-`i` DGA over `𝔽₂`: a `Char2DGA` equipped with bilinear operations `cupI i`
extending `cupI 0 = cup` and satisfying Steenrod's coboundary formula for all `i ≥ 0`. -/
structure SteenrodDGA (A : Type) [AddCommGroup A] extends Char2DGA A where
  cupI : ℕ → A → A → A
  cupI_zero : ∀ x y : A, cupI 0 x y = cup x y
  cupI_add_left : ∀ (i : ℕ) (x y z : A), cupI i (x + y) z = cupI i x z + cupI i y z
  cupI_add_right : ∀ (i : ℕ) (x y z : A), cupI i x (y + z) = cupI i x y + cupI i x z
  steenrod : ∀ (i : ℕ) (x y : A),
    d (cupI (i + 1) x y) =
      cupI (i + 1) (d x) y + cupI (i + 1) x (d y) + cupI i x y + cupI i y x

/-- Canonical trivial cup-`i` structure (`cupI (i + 1) = 0`) on a strictly commutative `𝔽₂`-DGA. -/
def strictCommSteenrodDGA {B : Type} [AddCommGroup B] (DB : Char2DGA B)
    (hB : IsStrictComm DB) : SteenrodDGA B where
  toChar2DGA := DB
  cupI
    | 0, x, y => DB.cup x y
    | _ + 1, _, _ => 0
  cupI_zero := fun _ _ => rfl
  cupI_add_left
    | 0, x, y, z => DB.cup_add_left x y z
    | _ + 1, _, _, _ => (add_zero (0 : B)).symm
  cupI_add_right
    | 0, x, y, z => DB.cup_add_right x y z
    | _ + 1, _, _, _ => (add_zero (0 : B)).symm
  steenrod
    | 0, x, y => by
        have hd0 : DB.d 0 = 0 := by
          have h : DB.d 0 + DB.d 0 = DB.d 0 + 0 := by
            rw [← DB.d_add, add_zero, add_zero]
          exact add_left_cancel h
        dsimp only
        rw [hd0, zero_add, zero_add, hB y x, DB.char2]
    | _ + 1, _, _ => by
        have hd0 : DB.d 0 = 0 := by
          have h : DB.d 0 + DB.d 0 = DB.d 0 + 0 := by
            rw [← DB.d_add, add_zero, add_zero]
          exact add_left_cancel h
        rw [hd0, zero_add, zero_add, zero_add]

/-- Cocycle predicate `d x = 0`. -/
def IsCocycle {A : Type} [AddCommGroup A] (D : Char2DGA A) (x : A) : Prop :=
  D.d x = 0

/-- Coboundary predicate `∃ u, d u = x`. -/
def IsCoboundary {A : Type} [AddCommGroup A] (D : Char2DGA A) (x : A) : Prop :=
  ∃ u : A, D.d u = x

/-- Cohomology equivalence `x ~ y` in characteristic `2` (`x + y` is a coboundary). -/
def CohomEq {A : Type} [AddCommGroup A] (D : Char2DGA A) (x y : A) : Prop :=
  IsCoboundary D (x + y)

/-- A morphism of characteristic-`2` DGAs (preserving `+`, `d`, and `cup`). -/
structure DGAMor {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (DA : Char2DGA A) (DB : Char2DGA B) where
  toFun : A → B
  map_add : ∀ x y : A, toFun (x + y) = toFun x + toFun y
  map_d : ∀ x : A, toFun (DA.d x) = DB.d (toFun x)
  map_cup : ∀ x y : A, toFun (DA.cup x y) = DB.cup (toFun x) (toFun y)

/-- A morphism of Steenrod cup-`i` DGAs (preserving `+`, `d`, and every `cupI i`). -/
structure SteenrodDGAMor {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (SA : SteenrodDGA A) (SB : SteenrodDGA B) extends DGAMor SA.toChar2DGA SB.toChar2DGA where
  map_cupI : ∀ (i : ℕ) (x y : A), toFun (SA.cupI i x y) = SB.cupI i (toFun x) (toFun y)

/-- Injectivity on cohomology for a DGA morphism. -/
def IsCohomInj {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {DA : Char2DGA A} {DB : Char2DGA B} (f : DGAMor DA DB) : Prop :=
  ∀ x : A, IsCocycle DA x → IsCoboundary DB (f.toFun x) → IsCoboundary DA x

/-- Quasi-isomorphism of characteristic-`2` DGAs (bijective on cohomology). -/
def IsQuasiIso {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {DA : Char2DGA A} {DB : Char2DGA B} (f : DGAMor DA DB) : Prop :=
  IsCohomInj f ∧ ∀ y : B, IsCocycle DB y → ∃ x : A, IsCocycle DA x ∧ CohomEq DB (f.toFun x) y

/-- Main theorem for `mo-293007`:
1. In any `SteenrodDGA`, `x ↦ x ⌣_{i+1} x` preserves cocycles, descends to cohomology classes, and
   is additive on cohomology.
2. Every `SteenrodDGAMor` commutes with `x ↦ x ⌣_{i+1} x`, whereas on `strictCommSteenrodDGA B hB`
   every higher square `x ⌣_{i+1} x` vanishes identically.
3. If `A` has a cocycle `x` with `¬ IsCoboundary A (A.cupI (i + 1) x x)`, then no `SteenrodDGAMor`
   `A → strictCommSteenrodDGA B hB` is injective on cohomology; moreover, no cohomology-injective
   DGA morphism `g : A → B` can send `A.cupI (i + 1) x x` to `0`.
4. Explicit non-contradiction witness: there exist a `SteenrodDGA` `A` and a strictly commutative
   `Char2DGA` `B` such that a DGA quasi-isomorphism `g : A → B` exists, yet no `SteenrodDGAMor`
   `A → strictCommSteenrodDGA B hB` is injective on cohomology. -/
theorem main :
    (∀ (A : Type) [AddCommGroup A] (SA : SteenrodDGA A) (i : ℕ),
      (∀ x : A, IsCocycle SA.toChar2DGA x → IsCocycle SA.toChar2DGA (SA.cupI (i + 1) x x)) ∧
      (∀ x y : A, IsCocycle SA.toChar2DGA x → IsCocycle SA.toChar2DGA y →
        CohomEq SA.toChar2DGA x y →
        CohomEq SA.toChar2DGA (SA.cupI (i + 1) x x) (SA.cupI (i + 1) y y)) ∧
      (∀ x y : A, IsCocycle SA.toChar2DGA x → IsCocycle SA.toChar2DGA y →
        CohomEq SA.toChar2DGA (SA.cupI (i + 1) (x + y) (x + y))
          (SA.cupI (i + 1) x x + SA.cupI (i + 1) y y))) ∧
    (∀ (A B : Type) [AddCommGroup A] [AddCommGroup B]
      (SA : SteenrodDGA A) (SB : SteenrodDGA B) (f : SteenrodDGAMor SA SB) (i : ℕ) (x : A),
      f.toFun (SA.cupI (i + 1) x x) = SB.cupI (i + 1) (f.toFun x) (f.toFun x)) ∧
    (∀ (A B : Type) [AddCommGroup A] [AddCommGroup B]
      (SA : SteenrodDGA A) (DB : Char2DGA B) (hB : IsStrictComm DB) (i : ℕ) (x : A),
      IsCocycle SA.toChar2DGA x →
      ¬ IsCoboundary SA.toChar2DGA (SA.cupI (i + 1) x x) →
      (∀ f : SteenrodDGAMor SA (strictCommSteenrodDGA DB hB), ¬ IsCohomInj f.toDGAMor) ∧
      (∀ g : DGAMor SA.toChar2DGA DB, IsCohomInj g → g.toFun (SA.cupI (i + 1) x x) ≠ 0)) ∧
    (∃ (A : Type) (_ : AddCommGroup A) (SA : SteenrodDGA A)
       (B : Type) (_ : AddCommGroup B) (DB : Char2DGA B) (hB : IsStrictComm DB),
      (∃ g : DGAMor SA.toChar2DGA DB, IsQuasiIso g) ∧
      (∀ f : SteenrodDGAMor SA (strictCommSteenrodDGA DB hB), ¬ IsCohomInj f.toDGAMor)) := by
  sorry

end OMA.S_mo_293007
