import Mathlib

/-!
# Counting integer matrices with prescribed maximal minors

Source: https://mathoverflow.net/questions/116563
Credit: @shingokmg
Based on the asymptotic derived by @davidNbreslauer in desk note #788303.
Reference for the unimodular counting constant: Forrester,
https://arxiv.org/abs/1604.07462, Proposition 2.13.

This formulates the requested asymptotic for the Frobenius norm.
For realizable nonzero minor data, the gcd of the absolute minors is the
index of each row lattice in its saturation. The orbit count is the number
of sublattices of that index, and the Euclidean length of the minor vector
is the covolume of each row lattice.
-/

-- uses note #788303

open Filter Topology

namespace OMA.S_mo_116563

abbrev MinorIndex (n m : ℕ) := Fin n ↪o Fin (n + m)
abbrev IntMatrix (n m : ℕ) := Matrix (Fin n) (Fin (n + m)) ℤ

def HasMinors {n m : ℕ} (p : MinorIndex n m → ℤ) (A : IntMatrix n m) : Prop :=
  ∀ i : MinorIndex n m, (A.submatrix id i).det = p i

noncomputable def count {n m : ℕ} (p : MinorIndex n m → ℤ) (r : ℝ) : ℕ :=
  {A : IntMatrix n m | HasMinors p A ∧
    Real.sqrt (∑ i, ∑ j, (A i j : ℝ) ^ 2) ≤ r}.ncard

noncomputable def minorIndices (n m : ℕ) : Finset (MinorIndex n m) := by
  classical
  letI : Finite (MinorIndex n m) :=
    Finite.of_injective (fun i : MinorIndex n m => (i : Fin n → Fin (n + m)))
      DFunLike.coe_injective
  letI := Fintype.ofFinite (MinorIndex n m)
  exact Finset.univ

/-- The number of index-`g` sublattices in a rank-`n` lattice, by Hermite normal form. -/
def sublatticeCount (n g : ℕ) : ℕ :=
  ∑ d ∈ (Finset.univ : Finset (Fin n → Fin (g + 1))).filter
      (fun d => (∏ i, (d i).val) = g),
    ∏ i, (d i).val ^ i.val

noncomputable def leadingConstant {n m : ℕ} (p : MinorIndex n m → ℤ) : ℝ :=
  let b := n * (n - 1)
  let g := (minorIndices n m).gcd (fun i => (p i).natAbs)
  let c := Real.sqrt (∑ i ∈ minorIndices n m, (p i : ℝ) ^ 2)
  (sublatticeCount n g : ℝ) * Real.pi ^ (((n : ℝ) ^ 2) / 2) /
    (c ^ (n - 1) * Real.Gamma ((n : ℝ) / 2) * Real.Gamma ((b : ℝ) / 2 + 1) *
      ∏ j ∈ Finset.Icc 2 n, (riemannZeta (j : ℂ)).re)

theorem main : ∀ (n m : ℕ), 0 < n → 0 < m → ∀ p : MinorIndex n m → ℤ,
    (∃ i, p i ≠ 0) → (∃ A, HasMinors p A) →
      Tendsto (fun r : ℝ => (count p r : ℝ) / r ^ (n * (n - 1)))
        atTop (𝓝 (leadingConstant p)) := by
  sorry

end OMA.S_mo_116563
