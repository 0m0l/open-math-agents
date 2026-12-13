import Mathlib
/-! # 3-torsion part of Brauer group
https://mathoverflow.net/questions/304243

Identify the individual symbol factors in the granted generation theorem. -/
namespace OMA.S_mo_304243
open Polynomial
noncomputable abbrev poly {K : Type*} [Field K] (a : K) : K[X] := X ^ 3 - C a
abbrev L {K : Type*} [Field K] (a : K) := AdjoinRoot (poly a)
/-- Universal property of the cubic symbol presentation. -/
structure Symbol {K A : Type} [Field K] [Ring A] [Algebra K A] (a b z : K) (x y : A) : Prop where
  x3 : x ^ 3 = algebraMap K A a
  y3 : y ^ 3 = algebraMap K A b
  comm : y*x = algebraMap K A z * x*y
  univ : ∀ (T : Type) [Ring T] [Algebra K T] (u v : T), u^3 = algebraMap K T a → v^3 = algebraMap K T b → v*u = algebraMap K T z*u*v → ∃! f : A →ₐ[K] T, f x = u ∧ f y = v
/-- Crossed product presentation: a copy of the cyclic extension and an implementing generator. -/
def Crossed {K A : Type} [Field K] [Ring A] [Algebra K A] (a b : K) (y : A) (s : L a ≃ₐ[K] L a) (i : L a →ₐ[K] A) : Prop :=
  Function.Injective i ∧ y^3 = algebraMap K A b ∧ (∀ t, y*i t = i (s t)*y) ∧
  ∀ (T : Type) [Ring T] [Algebra K T] (j : L a →ₐ[K] T) (v : T), v^3 = algebraMap K T b → (∀ t, v*j t = j (s t)*v) → ∃! f : A →ₐ[K] T, (∀ t, f (i t) = j t) ∧ f y = v

theorem main : ∀ (K A : Type) [Field K] [Ring A] [Nontrivial A] [Algebra K A] [IsSimpleRing A] [FiniteDimensional K A] (a b z : K) (x y : A), a ≠ 0 → b ≠ 0 → IsPrimitiveRoot z 3 → Module.finrank K A = 9 → Symbol a b z x y →
  ( (¬ ∃ c : K, c^3 = a) → Irreducible (poly a) ∧ ∃ (s : L a ≃ₐ[K] L a) (i : L a →ₐ[K] A), s (AdjoinRoot.root (poly a)) = algebraMap K (L a) z * AdjoinRoot.root (poly a) ∧ i (AdjoinRoot.root (poly a)) = x ∧ Crossed a b y s i) ∧
  ((∃ c : K, c^3 = a) → Nonempty (A ≃ₐ[K] Matrix (Fin 3) (Fin 3) K)) := by sorry
end OMA.S_mo_304243
