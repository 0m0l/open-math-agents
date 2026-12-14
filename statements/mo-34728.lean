import Mathlib

/-!
# A maximal ideal of infinite Gorenstein injective dimension

Source: https://mathoverflow.net/questions/34728

This answers the separate yes/no question of whether the maximal ideals of a
non-Gorenstein algebra always have finite Gorenstein injective dimension. The
example is the square-zero extension of `F₂` by the vector space `F₂²`. Its
own injective dimension is infinite. Here the complete
injective coresolution is described by its cycles and their short exact
sequences. The lifting condition means that `Hom(Q, -)` preserves their
exactness for every injective module `Q`. The finite dimension predicate uses
finite coresolutions by these Gorenstein injective modules.
-/

open CategoryTheory

namespace OMA.S_mo_34728

universe u
variable {R : Type u} [Ring R]

structure InjectiveCycles (R : Type u) [Ring R] where
  Z : ℤ → ModuleCat.{u} R
  I : ℤ → ModuleCat.{u} R
  incoming : ∀ i, Z i ⟶ I i
  outgoing : ∀ i, I i ⟶ Z (i + 1)
  comp_zero : ∀ i, incoming i ≫ outgoing i = 0
  exact : ∀ i, (ShortComplex.mk (incoming i) (outgoing i) (comp_zero i)).ShortExact
  inj : ∀ i, Injective (I i)
  lift_test : ∀ i (Q : ModuleCat.{u} R), Injective Q →
    ∀ f : Q ⟶ Z (i + 1), ∃ g : Q ⟶ I i, g ≫ outgoing i = f

def IsGorensteinInjective (M : ModuleCat.{u} R) : Prop :=
  ∃ data : InjectiveCycles R, data.Z 0 = M

def GorensteinInjectiveDimensionLE : ℕ → ModuleCat.{u} R → Prop
  | 0, X => IsGorensteinInjective X
  | n + 1, X => ∃ S : ShortComplex (ModuleCat.{u} R), S.X₁ = X ∧ S.ShortExact ∧
      IsGorensteinInjective S.X₂ ∧ GorensteinInjectiveDimensionLE n S.X₃

abbrev k := ZMod 2
abbrev A := TrivSqZeroExt k (Fin 2 → k)

def reduction : A →+* k := (TrivSqZeroExt.fstHom k k (Fin 2 → k)).toRingHom

def maximalIdeal : Ideal A := RingHom.ker reduction


theorem main : Finite A ∧ maximalIdeal.IsMaximal ∧ maximalIdeal ≠ ⊥ ∧
    (∀ m : Ideal A, m.IsMaximal → m = maximalIdeal) ∧
    injectiveDimension (ModuleCat.of A A) = ⊤ ∧
    ¬ ∃ n, GorensteinInjectiveDimensionLE n (ModuleCat.of A maximalIdeal) := by
  sorry

end OMA.S_mo_34728
