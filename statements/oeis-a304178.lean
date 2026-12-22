import Mathlib

/-!
# Autocorrelation polynomials of Hertzsprung patterns

Claesson, “From Hertzsprung’s problem to pattern-rewriting systems” (2022),
Section 2 and Conjecture 3.12, https://doi.org/10.5802/alco.202.
The polynomial coefficients are the two signed shift tests printed just after
Corollary 2.8. The prefix-length count is Jeffrey Shallit’s OEIS A304178,
https://oeis.org/A304178.
-/

namespace OMA.S_oeis_a304178

abbrev Word (α : Type*) := ℕ → α

/-- A displacement identifies two factors when every pair of corresponding letters agrees. -/
def Period {α : Type*} (N : ℕ) (w : Word α) (p : ℕ) : Prop :=
  ∀ i : ℕ, i+p<N → w (i+p)=w i

/-- Symmetry of the initial word of the indicated length. -/
def Pal {α : Type*} (N : ℕ) (w : Word α) : Prop :=
  ∀ i : ℕ, i<N → w (N-1-i)=w i

/-- Extend a permutation by fixed points outside its interval. -/
def entry {n : ℕ} (π : Equiv.Perm (Fin n)) (i : ℕ) : ℕ :=
  if h : i<n then (π ⟨i,h⟩).val else i

/-- Claesson's translates of overlapping occurrences, in their two orientations. -/
def Up {n : ℕ} (π : Equiv.Perm (Fin n)) (p : ℕ) : Prop :=
  ∀ i : ℕ, i+p<n → entry π (i+p)=entry π i+p

def Down {n : ℕ} (π : Equiv.Perm (Fin n)) (p : ℕ) : Prop :=
  ∀ i : ℕ, i+p<n → entry π i=entry π (i+p)+p

end OMA.S_oeis_a304178

namespace OMA.S_oeis_a304178
open Finset Polynomial

/-- The positive exponents of the Hertzsprung autocorrelation of a permutation. -/
noncomputable def shifts {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset ℕ := by
  classical exact (Ico 1 n).filter fun p => Up π p ∨ Down π p

/-- Claesson's autocorrelation polynomial, in the coefficient formula of Section 2. -/
noncomputable def autocorrelation {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ[X] :=
  ∑ p ∈ shifts π, X^p

/-- Distinct autocorrelation polynomials of patterns of size n. Claesson's
Corollary 2.8 identifies their number with the number of Hertzsprung Wilf classes. -/
noncomputable def polynomials (n : ℕ) : Finset ℕ[X] := by
  classical exact univ.image (autocorrelation (n:=n))

/-- All positive palindromic prefix lengths, including the full length for a palindrome. -/
noncomputable def lengths (N : ℕ) (w : Word Bool) : Finset ℕ := by
  classical exact (Icc 1 N).filter fun j => Pal j w

/-- Distinct sets of prefix lengths among binary palindromes of length N.
Only the first N letters of w enter the defining predicates. -/
noncomputable def profiles (N : ℕ) : Finset (Finset ℕ) := by
  classical exact (Icc 1 N).powerset.filter fun s =>
    ∃ w : Word Bool, Pal N w ∧ lengths N w=s

/-- Anders Claesson's Conjecture 3.12, with the shift in OEIS A304178. -/
theorem main : ∀ n : ℕ, 3 ≤ n →
    (polynomials n).card=(profiles (n+1)).card := by
  sorry

end OMA.S_oeis_a304178
