import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Smooth.Basic

open Matrix Polynomial CategoryTheory Simplicial

namespace OMA.S_mo_365192

/-!
# A naive affine-line homotopy that the classifying presheaf does not preserve

Source: https://mathoverflow.net/questions/365192/

This answers the question for naive homotopy in the underlying simplicial
presheaves, with base field Q. Take the constant presheaf C₂ and the
presheaf SL₂, whose value on a scheme is SL₂ of its ring of global functions.
The endpoint group maps send the generator to I and −I.

A map from a product with the discrete simplicial presheaf A¹ is a family
indexed by sections of A¹ and natural under restriction. PlainHomotopy
models the set-valued family on all commutative Q-algebras. Its polynomial
formula therefore applies to global functions on every smooth scheme.
ClassifyingHomotopy is the family of ordinary simplicial nerve maps on
smooth affine schemes. Any homotopy on the site in the question would
restrict to such a family. Its nonexistence is detected by Q[T] and the
two evaluations to Q. A homotopy required to consist of group homomorphisms,
as in the comment on the source, is a stronger premise.
-/

abbrev C₂ := Multiplicative (ZMod 2)
abbrev SL (R : Type) [CommRing R] := Matrix.SpecialLinearGroup (Fin 2) R

def gen : C₂ := Multiplicative.ofAdd 1

def signSL {R : Type} [CommRing R] : SL R :=
  ⟨-1, by simp [Matrix.det_neg]⟩

def endSign (R : Type) [CommRing R] : C₂ →* SL R where
  toFun g := if g = 1 then 1 else signSL
  map_one' := if_pos rfl
  map_mul' g h := by
    have gen_sq : gen * gen = 1 := by decide
    have gen_ne : gen ≠ 1 := by decide
    have hz (a : ZMod 2) : a = 0 ∨ a = 1 := by
      fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl
    have hg : g = 1 ∨ g = gen := by
      change g.toAdd = (0 : ZMod 2) ∨ g.toAdd = 1
      exact hz g.toAdd
    have hh : h = 1 ∨ h = gen := by
      change h.toAdd = (0 : ZMod 2) ∨ h.toAdd = 1
      exact hz h.toAdd
    rcases hg with rfl | rfl <;> rcases hh with rfl | rfl <;>
      simp [gen_sq, gen_ne]
    apply Subtype.ext
    change (1 : Matrix (Fin 2) (Fin 2) R) = (-1) * (-1)
    simp

def B (M : Type) [Monoid M] : SSet := nerve (SingleObj M)

def bmap {M N : Type} [Monoid M] [Monoid N] (f : M →* N) :
    B M ⟶ B N := nerveMap (SingleObj.mapHom M N f)

structure PlainHomotopy where
  atParameter : ∀ (R : Type) [CommRing R] [Algebra ℚ R], R → C₂ → SL R
  zero : ∀ (R : Type) [CommRing R] [Algebra ℚ R], atParameter R 0 = fun _ => 1
  one : ∀ (R : Type) [CommRing R] [Algebra ℚ R], atParameter R 1 = endSign R
  natural : ∀ (R S : Type) [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    (f : R →+* S) (t : R) (g : C₂),
    Matrix.SpecialLinearGroup.map f (atParameter R t g) = atParameter S (f t) g

structure ClassifyingHomotopy where
  atParameter : ∀ (R : Type) [CommRing R] [Algebra ℚ R] [Algebra.Smooth ℚ R], R → (B C₂ ⟶ B (SL R))
  zero : ∀ (R : Type) [CommRing R] [Algebra ℚ R] [Algebra.Smooth ℚ R], atParameter R 0 = bmap (1 : C₂ →* SL R)
  one : ∀ (R : Type) [CommRing R] [Algebra ℚ R] [Algebra.Smooth ℚ R], atParameter R 1 = bmap (endSign R)
  natural : ∀ (R S : Type) [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra.Smooth ℚ R] [Algebra ℚ S] [Algebra.Smooth ℚ S]
    (f : R →+* S) (t : R),
    atParameter R t ≫ bmap (Matrix.SpecialLinearGroup.map f) = atParameter S (f t)

theorem main : Nonempty PlainHomotopy ∧ ¬ Nonempty ClassifyingHomotopy := by
  sorry

end OMA.S_mo_365192
