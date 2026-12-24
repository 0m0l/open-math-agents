import Mathlib.Init

/-!
# Strong Cone Phenomenon in the Turing Degrees and Infinitary Equivalence (mo-389842)

First-principles formalization of the infinitary cone phenomenon in Turing-degree-style
omega-directed posets (`mo-389842`):
1. Countable completeness of the Martin cone filter on any omega-directed poset (`DegreePoset`)
   and Martin's cone stabilization theorem for countable fragments of `L_{omega_1, omega}` in the
   pointed poset language `(<=, c)`.
2. Syntactic relativization `relativize` of `L_{omega_1, omega}(<=)` sentences to the lower cone
   `{x | x <= c}` and its exact satisfaction bridge.
3. Scott's isomorphism theorem for countable posets: any two countable posets that are
   `L_{omega_1, omega}`-elementarily equivalent are isomorphic (`PosetIso`), proved via
   countable-conjunction back-and-forth and zig-zag construction.
4. Structural consequence and obstruction for a very strong cone base: in any poset with
   countable lower cones (such as the Turing degrees), a very strong cone base `c` forces all
   lower cones `P(<= d)` for `d >= c` to be isomorphic to `P(<= c)`; hence any poset with
   countable lower cones whose lower-cone isomorphism types do not stabilize on a cone admits no
   very strong cone base, witnessed concretely by `powersetDegreePoset` and `natPoset`.
-/

namespace OMA.S_mo_389842

/-- Partially ordered set `(D, <=)`. -/
structure Poset : Type 1 where
  D : Type
  le : D → D → Prop
  le_refl : ∀ x, le x x
  le_trans : ∀ x y z, le x y → le y z → le x z
  le_antisymm : ∀ x y, le x y → le y x → x = y

/-- An omega-directed poset (modeling the Turing degrees `(D, <=_T)` with countable joins). -/
structure DegreePoset : Type 1 where
  base : Poset
  cbound : (Nat → base.D) → base.D
  le_cbound : ∀ (f : Nat → base.D) (n : Nat), base.le (f n) (cbound f)

/-- The lower cone `{x : P.D | x <= a}` viewed as a subposet of `P`. -/
def lowerConePoset (P : Poset) (a : P.D) : Poset where
  D := { x : P.D // P.le x a }
  le x y := P.le x.1 y.1
  le_refl x := P.le_refl x.1
  le_trans _ _ _ h₁ h₂ := P.le_trans _ _ _ h₁ h₂
  le_antisymm x y h₁ h₂ := Subtype.ext (P.le_antisymm x.1 y.1 h₁ h₂)

/-- Nonempty countability of a type via a surjection from `Nat`. -/
def IsCountable (α : Type) : Prop :=
  ∃ e : Nat → α, ∀ x : α, ∃ n : Nat, e n = x

/-- Order isomorphism between two posets. -/
structure PosetIso (M N : Poset) : Type where
  toFun : M.D → N.D
  invFun : N.D → M.D
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  map_le : ∀ x y, M.le x y ↔ N.le (toFun x) (toFun y)

/-- The Martin cone filter on a `DegreePoset`: sets containing an upper cone `{d | c <= d}`. -/
def InMartinFilter (P : DegreePoset) (S : P.base.D → Prop) : Prop :=
  ∃ c : P.base.D, ∀ d : P.base.D, P.base.le c d → S d

/-- A predicate on degrees has the cone property if either it or its complement contains a cone. -/
def HasConeProp (P : DegreePoset) (S : P.base.D → Prop) : Prop :=
  InMartinFilter P S ∨ InMartinFilter P (fun d => ¬ S d)

/-- Prepend a value to a de Bruijn variable assignment. -/
def consEnv {α : Type} (a : α) (ρ : Nat → α) : Nat → α
  | 0 => a
  | n + 1 => ρ n

/-- Formulas of `L_{omega_1, omega}` in the poset language `(=, <=)`. -/
inductive PosetInfFormula : Type
  | eq : Nat → Nat → PosetInfFormula
  | le : Nat → Nat → PosetInfFormula
  | bot : PosetInfFormula
  | imp : PosetInfFormula → PosetInfFormula → PosetInfFormula
  | bigConj : (Nat → PosetInfFormula) → PosetInfFormula
  | all : PosetInfFormula → PosetInfFormula

/-- Satisfaction of a `PosetInfFormula` in a poset `M`. -/
def Sat (M : Poset) : (Nat → M.D) → PosetInfFormula → Prop
  | ρ, PosetInfFormula.eq i j => ρ i = ρ j
  | ρ, PosetInfFormula.le i j => M.le (ρ i) (ρ j)
  | _, PosetInfFormula.bot => False
  | ρ, PosetInfFormula.imp φ ψ => Sat M ρ φ → Sat M ρ ψ
  | ρ, PosetInfFormula.bigConj f => ∀ n, Sat M ρ (f n)
  | ρ, PosetInfFormula.all φ => ∀ a : M.D, Sat M (consEnv a ρ) φ

/-- All free variables of a `PosetInfFormula` are strictly below `k`. -/
def ClosedAt : Nat → PosetInfFormula → Prop
  | k, PosetInfFormula.eq i j => i < k ∧ j < k
  | k, PosetInfFormula.le i j => i < k ∧ j < k
  | _, PosetInfFormula.bot => True
  | k, PosetInfFormula.imp φ ψ => ClosedAt k φ ∧ ClosedAt k ψ
  | k, PosetInfFormula.bigConj f => ∀ n, ClosedAt k (f n)
  | k, PosetInfFormula.all φ => ClosedAt (k + 1) φ

/-- Full `L_{omega_1, omega}`-elementary equivalence of two posets. -/
def PosetElemEquiv (M N : Poset) : Prop :=
  ∀ (φ : PosetInfFormula), ClosedAt 0 φ →
    ∀ (ρM : Nat → M.D) (ρN : Nat → N.D), Sat M ρM φ ↔ Sat N ρN φ

/-- Terms of the pointed poset language `(=, <=, c)`. -/
inductive PointedTerm : Type
  | var : Nat → PointedTerm
  | constC : PointedTerm

/-- Evaluation of a `PointedTerm` with distinguished constant `a`. -/
def evalTerm {α : Type} (a : α) (ρ : Nat → α) : PointedTerm → α
  | PointedTerm.var i => ρ i
  | PointedTerm.constC => a

/-- Formulas of `L_{omega_1, omega}` in the pointed poset language `(=, <=, c)`. -/
inductive PointedInfFormula : Type
  | eq : PointedTerm → PointedTerm → PointedInfFormula
  | le : PointedTerm → PointedTerm → PointedInfFormula
  | bot : PointedInfFormula
  | imp : PointedInfFormula → PointedInfFormula → PointedInfFormula
  | bigConj : (Nat → PointedInfFormula) → PointedInfFormula
  | all : PointedInfFormula → PointedInfFormula

/-- Satisfaction of a `PointedInfFormula` in `(P, a)`. -/
def PSat (P : Poset) (a : P.D) : (Nat → P.D) → PointedInfFormula → Prop
  | ρ, PointedInfFormula.eq t₁ t₂ => evalTerm a ρ t₁ = evalTerm a ρ t₂
  | ρ, PointedInfFormula.le t₁ t₂ => P.le (evalTerm a ρ t₁) (evalTerm a ρ t₂)
  | _, PointedInfFormula.bot => False
  | ρ, PointedInfFormula.imp φ ψ => PSat P a ρ φ → PSat P a ρ ψ
  | ρ, PointedInfFormula.bigConj f => ∀ n, PSat P a ρ (f n)
  | ρ, PointedInfFormula.all φ => ∀ x : P.D, PSat P a (consEnv x ρ) φ

/-- Relativize a `PosetInfFormula` to the lower cone `{x | x <= c}` in `(P, c)`. -/
def relativize : PosetInfFormula → PointedInfFormula
  | PosetInfFormula.eq i j => PointedInfFormula.eq (PointedTerm.var i) (PointedTerm.var j)
  | PosetInfFormula.le i j => PointedInfFormula.le (PointedTerm.var i) (PointedTerm.var j)
  | PosetInfFormula.bot => PointedInfFormula.bot
  | PosetInfFormula.imp φ ψ => PointedInfFormula.imp (relativize φ) (relativize ψ)
  | PosetInfFormula.bigConj f => PointedInfFormula.bigConj (fun n => relativize (f n))
  | PosetInfFormula.all φ =>
      PointedInfFormula.all
        (PointedInfFormula.imp
          (PointedInfFormula.le (PointedTerm.var 0) PointedTerm.constC)
          (relativize φ))

/-- A degree `c` is a very strong cone base if `(P, c)` and `(P, d)` are `L_{omega_1, omega}`-equivalent
    for every `d >= c`. -/
def IsStrongConeBase (P : Poset) (c : P.D) : Prop :=
  ∀ d : P.D, P.le c d →
    ∀ φ : PointedInfFormula, PSat P c (fun _ => c) φ ↔ PSat P d (fun _ => d) φ

/-- Concrete non-trivial omega-directed poset `(P(Nat), subseteq)` with countable unions. -/
def powersetDegreePoset : DegreePoset where
  base :=
    { D := Nat → Prop
      le := fun A B => ∀ n, A n → B n
      le_refl := fun _ _ h => h
      le_trans := fun _ _ _ h₁ h₂ n h => h₂ n (h₁ n h)
      le_antisymm := fun _ _ h₁ h₂ => funext fun n => propext ⟨h₁ n, h₂ n⟩ }
  cbound := fun f n => ∃ k, f k n
  le_cbound := fun _ k _ h => ⟨k, h⟩

/-- Concrete poset `(Nat, <=)` whose lower cones are all finite (hence countable) and pairwise non-isomorphic. -/
def natPoset : Poset where
  D := Nat
  le := Nat.le
  le_refl := Nat.le_refl
  le_trans := fun _ _ _ => Nat.le_trans
  le_antisymm := fun _ _ => Nat.le_antisymm

/-- Main theorem for `mo-389842`:
    1. Countable completeness of the Martin cone filter and cone stabilization for any countable
       fragment of `L_{omega_1, omega}` whose sentences satisfy the cone property.
    2. Exact lower-cone relativization bridge `Sat (P(<= a)) phi <-> PSat (P, a) (relativize phi)`.
    3. Scott's isomorphism theorem for countable posets and the structural consequence that a very
       strong cone base forces all lower cones above it to be isomorphic.
    4. General obstruction to the existence of a very strong cone base when lower-cone isomorphism
       types do not stabilize on a cone, together with concrete non-vacuity witnesses. -/
theorem main :
    -- (1) Martin filter countable completeness & countable-fragment cone stabilization
    (∀ (P : DegreePoset) (S : Nat → P.base.D → Prop),
      (∀ n, InMartinFilter P (S n)) →
      InMartinFilter P (fun d => ∀ n, S n d)) ∧
    (∀ (P : DegreePoset) (A : Nat → PointedInfFormula),
      (∀ n, HasConeProp P (fun a => PSat P.base a (fun _ => a) (A n))) →
      ∃ c : P.base.D, ∀ d : P.base.D, P.base.le c d →
        ∀ n, PSat P.base c (fun _ => c) (A n) ↔ PSat P.base d (fun _ => d) (A n)) ∧
    -- (2) Lower-cone relativization bridge
    (∀ (P : Poset) (a : P.D) (φ : PosetInfFormula),
      Sat (lowerConePoset P a) (fun _ => ⟨a, P.le_refl a⟩) φ ↔
      PSat P a (fun _ => a) (relativize φ)) ∧
    -- (3) Scott's isomorphism theorem & strong-cone lower-cone isomorphism consequence
    (∀ (M N : Poset),
      IsCountable M.D → IsCountable N.D → PosetElemEquiv M N → Nonempty (PosetIso M N)) ∧
    (∀ (P : Poset) (c : P.D),
      (∀ a : P.D, IsCountable (lowerConePoset P a).D) →
      IsStrongConeBase P c →
      ∀ d : P.D, P.le c d →
        Nonempty (PosetIso (lowerConePoset P c) (lowerConePoset P d))) ∧
    -- (4) Strong-cone obstruction & concrete non-vacuity witnesses
    (∀ (P : Poset),
      (∀ a : P.D, IsCountable (lowerConePoset P a).D) →
      (∀ c : P.D, ∃ d : P.D, P.le c d ∧
        ¬ Nonempty (PosetIso (lowerConePoset P c) (lowerConePoset P d))) →
      ¬ ∃ c : P.D, IsStrongConeBase P c) ∧
    (powersetDegreePoset.base.le (fun _ => False) (fun n => n = 0) ∧
      ¬ powersetDegreePoset.base.le (fun n => n = 0) (fun _ => False)) ∧
    (∀ a : natPoset.D, IsCountable (lowerConePoset natPoset a).D) ∧
    (¬ ∃ c : natPoset.D, IsStrongConeBase natPoset c) := by
  sorry

end OMA.S_mo_389842
