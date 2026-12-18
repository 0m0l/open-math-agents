import Mathlib

/-!
# Rays through positive imaginary roots
Source: https://mathoverflow.net/questions/264186

The question asks whether the rays through positive imaginary roots are dense
in the convex hull of those roots together with zero. They are dense whenever
there is a positive imaginary root. In the empty case, the convex hull is the
singleton zero and the union of the rays is empty.

We use simple-root coordinates for an indecomposable generalized Cartan
matrix. Its Weyl group acts by the simple reflections on the integral root
lattice. The positive imaginary roots are encoded by Kac's connected-support
antidominant characterization quoted in the post, together with the standard
fact that the Weyl group preserves positive imaginary roots. The statement
asserts containment in the closure of the union of the rays. The post cites
Kac for the claim and the characterization and asks how to obtain the density.

Proof idea: let s be the sum of finitely many Weyl-orbit elements spanning the integral span
of an orbit of a positive imaginary root. Every Weyl translate of s has strictly positive
coordinates. Hence s plus any nonnegative integer combination of positive imaginary roots
reduces, by height-lowering reflections, to a full-support antidominant vector, and so it is
again a positive imaginary root. Scaling such vectors by 1/N approximates every point of Z.
Since kα is a positive imaginary root for every k ≥ 1, the rays lie in Z, so the inclusion
is density.
-/

namespace OMA.S_mo_264186

open Finset

abbrev Cartan (n : ℕ) := Matrix (Fin n) (Fin n) ℤ
abbrev RootLattice (n : ℕ) := Fin n → ℤ

def diagram {n : ℕ} (A : Cartan n) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ A i j ≠ 0 ∧ A j i ≠ 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

def pairing {n : ℕ} (A : Cartan n) (i : Fin n) : RootLattice n →ₗ[ℤ] ℤ :=
  ∑ j : Fin n, A i j • LinearMap.proj j

def reflectionMap {n : ℕ} (A : Cartan n) (i : Fin n) :
    RootLattice n →ₗ[ℤ] RootLattice n :=
  LinearMap.id - (pairing A i).smulRight (Pi.single i 1)

def reflection {n : ℕ} (A : Cartan n) (hdiag : ∀ i, A i i = 2) (i : Fin n) :
    RootLattice n ≃ₗ[ℤ] RootLattice n :=
  LinearEquiv.ofInvolutive (reflectionMap A i) (by
    have h : pairing A i (Pi.single i 1) = 2 := by
      simp [pairing, Pi.single_apply, mul_ite, hdiag]
    intro x
    change x - pairing A i x • Pi.single i 1 -
      pairing A i (x - pairing A i x • Pi.single i 1) • Pi.single i 1 = x
    rw [map_sub, map_smul, h]
    module)

def weylGroup {n : ℕ} (A : Cartan n) (hdiag : ∀ i, A i i = 2) :
    Subgroup (RootLattice n ≃ₗ[ℤ] RootLattice n) :=
  Subgroup.closure (Set.range (reflection A hdiag))

def positiveImaginary {n : ℕ} (A : Cartan n) (hdiag : ∀ i, A i i = 2) :
    Set (RootLattice n) :=
  {x | x ≠ 0 ∧
    (∀ w : weylGroup A hdiag, ∀ i, 0 ≤ w.val x i) ∧
    ∃ w : weylGroup A hdiag,
      ((diagram A).induce {i | w.val x i ≠ 0}).Connected ∧
      ∀ i, pairing A i (w.val x) ≤ 0}

def realCoordinates {n : ℕ} (x : RootLattice n) : Fin n → ℝ :=
  fun i ↦ (x i : ℝ)

def rays {n : ℕ} (A : Cartan n) (hdiag : ∀ i, A i i = 2) : Set (Fin n → ℝ) :=
  {y | ∃ x ∈ positiveImaginary A hdiag, ∃ t : ℝ, 0 ≤ t ∧ y = t • realCoordinates x}

theorem main :
    ∀ (n : ℕ) (A : Cartan n) (hdiag : ∀ i, A i i = 2),
      (∀ i j, i ≠ j → A i j ≤ 0) →
      (∀ i j, A i j = 0 ↔ A j i = 0) →
      (diagram A).Connected →
      ((positiveImaginary A hdiag).Nonempty ↔
        convexHull ℝ (insert 0 (realCoordinates '' positiveImaginary A hdiag)) ⊆
          closure (rays A hdiag)) := by
  sorry

end OMA.S_mo_264186
