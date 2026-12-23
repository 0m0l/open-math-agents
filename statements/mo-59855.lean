import Mathlib

/-!
Source: https://mathoverflow.net/questions/59855

The question asks if the maximal-minor ideal of the block matrix
(x I - A z - B w | y I - C z - D w) always has Castelnuovo–Mumford
regularity m, for arbitrary complex m by m matrices A, B, C, D.

The ideal is taken in the graded polynomial ring itself. Regularity
is defined by the largest i plus j for which the degree-j part of
the i-th local cohomology at the irrelevant ideal is nonzero. This
local cohomology is computed by the augmented Cech complex for the
four variables. Localized homogeneous elements are represented by
fractions with homogeneous numerator and a power of the product of
the inverted variables in the denominator.

The MathOverflow replies give results under genericity assumptions
and do not settle the stated unrestricted claim.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_59855

open MvPolynomial
open scoped BigOperators

noncomputable section

abbrev S := MvPolynomial (Fin 4) ℂ
abbrev K := FractionRing S

def Block {m : ℕ} (A B C D : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin m) (Fin m ⊕ Fin m) S :=
  Matrix.of fun i j => match j with
  | Sum.inl j => (if i = j then X 0 else 0) - MvPolynomial.C (A i j) * X 2 -
      MvPolynomial.C (B i j) * X 3
  | Sum.inr j => (if i = j then X 1 else 0) - MvPolynomial.C (C i j) * X 2 -
      MvPolynomial.C (D i j) * X 3

def MinorIdeal {m : ℕ} (A B C D : Matrix (Fin m) (Fin m) ℂ) : Ideal S :=
  Ideal.span (Set.range fun e : Fin m → Fin m ⊕ Fin m =>
    ((Block A B C D).submatrix id e).det)

def LocPart (I : Ideal S) (j : ℤ) (t : Finset (Fin 4)) (z : K) : Prop :=
  ∃ (k : ℕ) (b : S), b ∈ I ∧
    (if 0 ≤ j + (k : ℤ) * t.card then b.IsHomogeneous (j + (k : ℤ) * t.card).toNat
      else b = 0) ∧
    algebraMap S K b / (algebraMap S K (∏ i ∈ t, (X i : S))) ^ k = z

def CechCochain (I : Ideal S) (j : ℤ) (p : ℕ) (z : Finset (Fin 4) → K) : Prop :=
  ∀ t : Finset (Fin 4), t.card = p → LocPart I j t (z t)

def CechD (z : Finset (Fin 4) → K) (t : Finset (Fin 4)) : K :=
  ∑ i ∈ t, (-1 : K) ^ (t.filter (fun q => q < i)).card * z (t.erase i)

def CechCycle (I : Ideal S) (j : ℤ) (p : ℕ) (z : Finset (Fin 4) → K) : Prop :=
  CechCochain I j p z ∧ ∀ t : Finset (Fin 4), t.card = p + 1 → CechD z t = 0

def CechBoundary (I : Ideal S) (j : ℤ) (p : ℕ) (z : Finset (Fin 4) → K) : Prop :=
  if p = 0 then z ∅ = 0 else
    ∃ v : Finset (Fin 4) → K, CechCochain I j (p - 1) v ∧
      ∀ t : Finset (Fin 4), t.card = p → CechD v t = z t

def RegularityIs (I : Ideal S) (m : ℕ) : Prop :=
  (∀ (p : ℕ), p ≤ 4 → ∀ (j : ℤ), (m : ℤ) < (p : ℤ) + j →
    ∀ z, CechCycle I j p z → CechBoundary I j p z) ∧
  ∃ (p : ℕ) (_ : p ≤ 4) (j : ℤ) (z : Finset (Fin 4) → K), (p : ℤ) + j = m ∧
    CechCycle I j p z ∧ ¬ CechBoundary I j p z

theorem main :
    ∀ (m : ℕ), 0 < m → ∀ A B C D : Matrix (Fin m) (Fin m) ℂ,
      RegularityIs (MinorIdeal A B C D) m := by
  sorry

end

end OMA.S_mo_59855
