import Mathlib

/-!
Ficarra and Moradi, arXiv:2502.19998, Conjectures A and B.
We represent monomial ideals by their upward-closed exponent sets. The
symbolic power uses all associated primes. Monomial localization at a
coordinate prime allows arbitrary multiplication outside its support.

The multidegree-a part of the Koszul complex on the variables has a basis
indexed by subsets t of the variables for which a - 1_t is in the ideal,
with t contained in the support of a. Its homology computes graded Tor
against the residue field. Consequently the regularity bounds below are
the Castelnuovo–Mumford regularity bounds for the ideal as a module.
-/

open scoped BigOperators
open Finset

universe u

namespace OMA.S_arxiv_2502_19998

abbrev Exponent (n : ℕ) := Fin n → ℕ

def unitExponent {n : ℕ} (i : Fin n) : Exponent n :=
  fun j => if j = i then 1 else 0

def degree {n : ℕ} (a : Exponent n) : ℕ := ∑ i, a i

def MonomialIdeal {n : ℕ} (B : Finset (Exponent n)) (a : Exponent n) : Prop :=
  ∃ b ∈ B, b ≤ a

def Polymatroidal {n : ℕ} (B : Finset (Exponent n)) : Prop :=
  B.Nonempty ∧
    (∃ d, ∀ b ∈ B, degree b = d) ∧
    ∀ a ∈ B, ∀ b ∈ B, ∀ i, b i < a i →
      ∃ j, a j < b j ∧ a - unitExponent i + unitExponent j ∈ B

def OrdinaryPower {n : ℕ} (B : Finset (Exponent n)) (k : ℕ) (a : Exponent n) : Prop :=
  ∃ b : Fin k → Exponent n, (∀ j, b j ∈ B) ∧
    ∀ i, (∑ j, b j i) ≤ a i

/-- The coordinate prime on T is the colon of the ideal by some monomial. -/
def Associated {n : ℕ} (B : Finset (Exponent n)) (T : Finset (Fin n)) : Prop :=
  ∃ a : Exponent n, ∀ b : Exponent n,
    MonomialIdeal B (a + b) ↔ ∃ i ∈ T, 0 < b i

def SymbolicPower {n : ℕ} (B : Finset (Exponent n)) (k : ℕ) (a : Exponent n) : Prop :=
  ∀ T : Finset (Fin n), Associated B T →
    ∃ c : Exponent n, (∀ i ∈ T, c i = 0) ∧ OrdinaryPower B k (a + c)

def DegreeComponent {n : ℕ} (J : Exponent n → Prop) (q : ℕ) (a : Exponent n) : Prop :=
  ∃ b : Exponent n, b ≤ a ∧ degree b = q ∧ J b

def KoszulChain {n : ℕ} {K : Type u} [Field K] (J : Exponent n → Prop)
    (a : Exponent n) (p : ℕ) (c : Finset (Fin n) → K) : Prop :=
  ∀ t, c t ≠ 0 → t.card = p ∧ (∀ i ∈ t, 0 < a i) ∧
    J (fun i => a i - if i ∈ t then 1 else 0)

def koszulBoundary {n : ℕ} {K : Type u} [Field K]
    (c : Finset (Fin n) → K) (t : Finset (Fin n)) : K :=
  ∑ i ∈ univ \ t, (-1 : K) ^ (t.filter (· < i)).card * c (insert i t)

def KoszulExactAt {n : ℕ} (K : Type u) [Field K] (J : Exponent n → Prop)
    (a : Exponent n) (p : ℕ) : Prop :=
  ∀ c : Finset (Fin n) → K, KoszulChain J a p c →
    (∀ t, koszulBoundary c t = 0) →
    ∃ b : Finset (Fin n) → K, KoszulChain J a (p + 1) b ∧
      ∀ t, koszulBoundary b t = c t

def RegularityLE {n : ℕ} (K : Type u) [Field K]
    (J : Exponent n → Prop) (r : ℤ) : Prop :=
  ∀ (a : Exponent n) (p : ℕ), r < (degree a : ℤ) - p → KoszulExactAt K J a p

def ComponentwiseLinear {n : ℕ} (K : Type u) [Field K] (J : Exponent n → Prop) : Prop :=
  ∀ (q : ℕ) (a : Exponent n) (p : ℕ), degree a ≠ q + p →
    KoszulExactAt K (DegreeComponent J q) a p

theorem main : ∀ (n : ℕ) (K : Type u) [Field K] (B : Finset (Exponent n)),
    Polymatroidal B → ∀ k : ℕ, 1 ≤ k →
    (∀ r : ℤ, RegularityLE K (SymbolicPower B k) r ↔
      RegularityLE K (OrdinaryPower B k) r) ∧
    ComponentwiseLinear K (SymbolicPower B k) := by
  sorry

end OMA.S_arxiv_2502_19998
