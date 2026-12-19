import Mathlib

/-!
# Smith normal form of the hypercube Laplacian

Source: https://mathoverflow.net/questions/444177
Credit: @romechenko

Splitting off one binary coordinate gives an integer Smith equivalence
to an identity block and a block of half the original dimension. The
odd-prime multiplicities follow from the Walsh eigenvalues. The
2-primary multiplicities are given explicitly for dimension 13, so
together the two rules determine its full Smith normal form. The sparse
matrix comes from the basis of products of the elements zᵢ - 1 in
the integral group ring, where zᵢ² = 1.
-/

open scoped BigOperators

namespace OMA.S_mo_444177

abbrev Vertex (n : ℕ) := Finset (Fin n)

def laplacian (n : ℕ) : Matrix (Vertex n) (Vertex n) ℤ :=
  fun s t => if s = t then n else
    if (s \ t).card + (t \ s).card = 1 then -1 else 0

def splitLaplacian (n : ℕ) : Matrix (Vertex n ⊕ Vertex n) (Vertex n ⊕ Vertex n) ℤ :=
  Matrix.fromBlocks (laplacian n + 1) (-1) (-1) (laplacian n + 1)

def compressed (n : ℕ) : Matrix (Vertex n ⊕ Vertex n) (Vertex n ⊕ Vertex n) ℤ :=
  Matrix.fromBlocks 1 0 0 (laplacian n * (laplacian n + 2 • (1 : Matrix (Vertex n) (Vertex n) ℤ)))

def sparseRemainder (n : ℕ) : Matrix (Vertex n) (Vertex n) ℤ :=
  fun s t =>
    if s = t then 2 * (s.card : ℤ) * ((s.card : ℤ) + 1)
    else if s ⊆ t then
      if s.card + 1 = t.card then -2 * ((s.card : ℤ) + 1)
      else if s.card + 2 = t.card then 1 else 0
    else 0

def SmithDiagonal {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (L : Matrix ι ι ℤ) (d : Fin m → ℤ) : Prop :=
  (∀ i, 0 ≤ d i) ∧
  (∀ i j, i ≤ j → d i ∣ d j) ∧
  ∃ (e : Fin m ≃ ι) (U V : Matrix (Fin m) (Fin m) ℤ),
    IsUnit U.det ∧ IsUnit V.det ∧
      U * (Matrix.of (fun i j : Fin m => L (e i) (e j))) * V = Matrix.diagonal d

def multiplicity {m : ℕ} (d : Fin m → ℤ) (p k : ℕ) : ℕ :=
  (Finset.univ.filter fun i =>
    d i ≠ 0 ∧ p ^ k ∣ (d i).natAbs ∧ ¬ p ^ (k + 1) ∣ (d i).natAbs).card

def oddMultiplicity (n p k : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 n,
    if p ^ k ∣ 2 * i ∧ ¬ p ^ (k + 1) ∣ 2 * i then n.choose i else 0

def twoMultiplicities13 : List ℕ :=
  [4096, 2016, 364, 64, 364, 1, 0, 560, 12, 364, 1, 336, 1, 0, 12]

theorem main :
    (∀ n : ℕ,
      (∃ e : Vertex (n + 1) ≃ Vertex n ⊕ Vertex n,
        ∀ s t, laplacian (n + 1) s t = splitLaplacian n (e s) (e t)) ∧
      (∃ U V : Matrix (Vertex n ⊕ Vertex n) (Vertex n ⊕ Vertex n) ℤ,
        IsUnit U.det ∧ IsUnit V.det ∧ U * splitLaplacian n * V = compressed n)) ∧
    (∀ n : ℕ, ∃ P : Matrix (Vertex n) (Vertex n) ℤ,
      IsUnit P.det ∧
        P * (laplacian n * (laplacian n + 2 • (1 : Matrix (Vertex n) (Vertex n) ℤ))) =
        (2 • sparseRemainder n) * P) ∧
    (∀ n : ℕ, ∃ d : Fin (2 ^ n) → ℤ, SmithDiagonal (laplacian n) d ∧
      (Finset.univ.filter fun i => d i = 0).card = 1 ∧
      ∀ p k : ℕ, p.Prime → p ≠ 2 → multiplicity d p k = oddMultiplicity n p k) ∧
    (∃ d : Fin (2 ^ 13) → ℤ, SmithDiagonal (laplacian 13) d ∧
      (Finset.univ.filter fun i => d i = 0).card = 1 ∧
      (∀ k : ℕ, multiplicity d 2 k = twoMultiplicities13.getD k 0) ∧
      ∀ p k : ℕ, p.Prime → p ≠ 2 → multiplicity d p k = oddMultiplicity 13 p k) := by
  sorry

end OMA.S_mo_444177
