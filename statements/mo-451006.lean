import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.RepresentationTheory.Character

/-!
# Double Schur polynomials as virtual characters

Source: https://mathoverflow.net/questions/451006 (Antoine Labelle)
Credit: @samuelkahessay

Reverse both sets of determinant columns, so the parts of λ are written
in nondecreasing order and the shift is 0, …, n-1. Parameters start at t 0.

We give a virtual GLₙ × T character. As in the question, ordinary GLₙ
characters are written by the Weyl bialternant formula on distinct
eigenvalues. A strictly increasing exponent vector e gives the polynomial
irreducible with parts e j - j in this order. The parameter characters
are traces of one-dimensional representations. Each uses only finitely
many coordinates and extends to zero parameter values. We also give the
identity before division, so repeated eigenvalues are allowed there.

A choice s records the factors supplying a parameter in each column.
Repeated residual exponents give zero. For the remaining choices, sorting
the exponents contributes a permutation sign in addition to the signs of
the selected parameters. The signs allow a virtual character even when
the polynomial cannot be an ordinary character, as with x₁ - t₁.
-/

namespace OMA.S_mo_451006

open Finset
noncomputable section

variable {n : ℕ}

def factorialDet (x : Fin n → ℂ) (t : ℕ → ℂ) (d : Fin n → ℕ) : ℂ :=
  (Matrix.of fun i j => ∏ k ∈ range (d j), (x i - t k)).det

def alternant (x : Fin n → ℂ) (e : Fin n → ℕ) : ℂ :=
  (Matrix.of fun i j => x i ^ e j).det

def weylChar (x : Fin n → ℂ) (e : Fin n → ℕ) : ℂ :=
  alternant x e / (Matrix.vandermonde x).det

abbrev Choice (n : ℕ) := Fin n → Finset ℕ

def remainingExp (d : Fin n → ℕ) (s : Choice n) (j : Fin n) : ℕ :=
  (range (d j) \ s j).card

def terms (d : Fin n → ℕ) : Finset (Choice n) :=
  (Fintype.piFinset fun j => (range (d j)).powerset).filter fun s =>
    Function.Injective (remainingExp d s)

def ordered (e : Fin n → ℕ) : Fin n → ℕ := e ∘ Tuple.sort e

def coefficient (d : Fin n → ℕ) (s : Choice n) : ℤˣ :=
  (-1) ^ (∑ j, (s j).card) * Equiv.Perm.sign (Tuple.sort (remainingExp d s))

def weight (s : Choice n) : Representation ℂ (ℕ → ℂ) ℂ where
  toFun t := (∏ j, ∏ k ∈ s j, t k) • LinearMap.id
  map_one' := by ext; simp
  map_mul' t u := by ext; simp [Finset.prod_mul_distrib, mul_comm]

theorem main :
    ∀ (n : ℕ) (lam : Fin n → ℕ), Monotone lam →
      let d := fun j => lam j + j.val
      (∀ s ∈ terms d, StrictMono (ordered (remainingExp d s))) ∧
      ∀ (x : Fin n → ℂ) (t : ℕ → ℂ),
        factorialDet x t Fin.val = (Matrix.vandermonde x).det ∧
        factorialDet x t d =
          (∑ s ∈ terms d, ((coefficient d s : ℤ) : ℂ) * (weight s).character t *
            alternant x (ordered (remainingExp d s))) ∧
        (Function.Injective x →
          factorialDet x t Fin.val ≠ 0 ∧
          factorialDet x t d / factorialDet x t Fin.val =
            ∑ s ∈ terms d, ((coefficient d s : ℤ) : ℂ) * (weight s).character t *
              weylChar x (ordered (remainingExp d s))) := by
  sorry

end

end OMA.S_mo_451006
