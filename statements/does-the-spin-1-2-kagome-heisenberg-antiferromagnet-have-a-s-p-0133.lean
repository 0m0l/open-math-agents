import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Spin gap of the spin-1/2 kagome Heisenberg antiferromagnet

For even `L ≥ 2`, `Λ_L` is the kagome lattice on the `L × L` torus of primitive cells
(`3 L²` sites, coordination 4, corner-sharing up and down triangles). The spin-1/2
antiferromagnetic Heisenberg Hamiltonian is `H_L = ∑_{⟨i,j⟩} S_i · S_j`, where each
nearest-neighbour bond operator acts on `(ℂ²)⊗(3 L²)` as `S_i · S_j = (1/2) P_{ij} - (1/4) I`.
Let `E_0(L, S)` be the lowest eigenvalue of `H_L` on the total-spin `S` eigenspace
(`S_tot² ψ = S (S + 1) ψ`), and `Δ_L = E_0(L, 1) - E_0(L, 0)` be the singlet–triplet gap.

The conjecture asks whether `liminf_{L → ∞, L even} Δ_L > 0`.
-/

open scoped BigOperators ComplexConjugate

namespace OMA.S_does_the_spin_1_2_kagome_heisenberg_antiferromagnet_have_a_s_p_0133

/-- Sites of the kagome lattice `Λ_L` on the `L × L` torus: primitive cell `(x, y)` and
sublattice index `s ∈ {0, 1, 2}` (total `3 L²` sites). -/
abbrev Site (L : ℕ) := Fin L × Fin L × Fin 3

/-- Computational basis of the `3 L²`-site spin-1/2 Hilbert space `(ℂ²)⊗(3 L²)`. -/
abbrev SpinConfig (L : ℕ) := Site L → Fin 2

/-- Index type for the `6 L²` nearest-neighbour bonds of the kagome torus `Λ_L`
(3 up-triangle bonds and 3 down-triangle bonds per primitive cell). -/
abbrev BondIdx (L : ℕ) := Fin L × Fin L × Fin 6

/-- Cyclic increment by 1 modulo `L` (for `L ≥ 1`). -/
def shiftPlus {L : ℕ} (x : Fin L) : Fin L :=
  ⟨(x.val + 1) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le x.val) x.isLt)⟩

/-- Cyclic decrement by 1 modulo `L` (for `L ≥ 1`). -/
def shiftMinus {L : ℕ} (x : Fin L) : Fin L :=
  ⟨(x.val + L - 1) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le x.val) x.isLt)⟩

/-- Endpoints of each of the `6 L²` nearest-neighbour bonds on the `L × L` kagome torus:
- indices `0, 1, 2`: up-triangle inside cell `(x, y)`,
- indices `3, 4, 5`: down-triangle connecting `(x, y, 1)`, `(x + 1, y, 0)`, and `(x + 1, y - 1, 2)`.
For `L = 2` each bond arising from the lattice quotient is counted with its quotient multiplicity. -/
def bondEndpoints {L : ℕ} (b : BondIdx L) : Site L × Site L :=
  let x := b.1
  let y := b.2.1
  match b.2.2 with
  | ⟨0, _⟩ => ((x, y, 0), (x, y, 1))
  | ⟨1, _⟩ => ((x, y, 0), (x, y, 2))
  | ⟨2, _⟩ => ((x, y, 1), (x, y, 2))
  | ⟨3, _⟩ => ((x, y, 1), (shiftPlus x, y, 0))
  | ⟨4, _⟩ => ((x, y, 2), (x, shiftPlus y, 0))
  | ⟨5, _⟩ => ((x, y, 1), (shiftPlus x, shiftMinus y, 2))

/-- Swap the spin states at sites `i` and `j` in a computational-basis configuration `σ`. -/
def swapSites {L : ℕ} (i j : Site L) (σ : SpinConfig L) : SpinConfig L :=
  fun s => if s = i then σ j else if s = j then σ i else σ s

/-- The spin-1/2 Heisenberg exchange matrix `S_i · S_j = (1/2) P_{ij}^{swap} - (1/4) I`
acting on `SpinConfig L` (for `i ≠ j`). -/
noncomputable def spinDot {L : ℕ} (i j : Site L) :
    Matrix (SpinConfig L) (SpinConfig L) ℂ :=
  Matrix.of fun σ τ =>
    (if σ = swapSites i j τ then (1 / 2 : ℂ) else 0) -
    (if σ = τ then (1 / 4 : ℂ) else 0)

/-- The spin-1/2 kagome Heisenberg antiferromagnet Hamiltonian
`H_L = ∑_{⟨i,j⟩} S_i · S_j` on the `L × L` torus. -/
noncomputable def kagomeHamiltonian (L : ℕ) :
    Matrix (SpinConfig L) (SpinConfig L) ℂ :=
  ∑ b : BondIdx L, spinDot (bondEndpoints b).1 (bondEndpoints b).2

/-- Total spin squared operator `S_tot² = (3/4) N I + ∑_{i ≠ j} S_i · S_j` on `3 L²` spin-1/2 sites,
whose eigenvalues on integer-spin sectors are `S (S + 1)`. -/
noncomputable def totalSpinSq (L : ℕ) :
    Matrix (SpinConfig L) (SpinConfig L) ℂ :=
  (((3 : ℂ) / 4) * (Fintype.card (Site L) : ℂ)) • (1 : Matrix (SpinConfig L) (SpinConfig L) ℂ) +
    ∑ i : Site L, ∑ j : Site L, if i ≠ j then spinDot i j else 0

/-- Squared Euclidean norm `‖ψ‖²` of a state vector `ψ` on `SpinConfig L`. -/
def normSqVec {L : ℕ} (ψ : SpinConfig L → ℂ) : ℝ :=
  ∑ σ : SpinConfig L, Complex.normSq (ψ σ)

/-- Real expectation value `Re ⟨ψ | A | ψ⟩` of a matrix `A` on `SpinConfig L`. -/
def expectRe {L : ℕ} (A : Matrix (SpinConfig L) (SpinConfig L) ℂ) (ψ : SpinConfig L → ℂ) : ℝ :=
  (∑ σ : SpinConfig L, conj (ψ σ) * (A.mulVec ψ) σ).re

/-- A state vector `ψ` belongs to the total-spin `S` eigenspace if `S_tot² ψ = S (S + 1) ψ`. -/
def InTotalSpinSector (L : ℕ) (S : ℕ) (ψ : SpinConfig L → ℂ) : Prop :=
  (totalSpinSq L).mulVec ψ = ((S * (S + 1) : ℕ) : ℂ) • ψ

/-- Lowest eigenvalue `E_0(L, S)` of `H_L` on the total-spin `S` eigenspace, given by the
Rayleigh–Ritz infimum over unit vectors in that sector. -/
noncomputable def sectorGroundEnergy (L : ℕ) (S : ℕ) : ℝ :=
  sInf {e : ℝ | ∃ ψ : SpinConfig L → ℂ,
    normSqVec ψ = 1 ∧ InTotalSpinSector L S ψ ∧ e = expectRe (kagomeHamiltonian L) ψ}

/-- Singlet–triplet spin gap `Δ_L = E_0(L, 1) - E_0(L, 0)`. -/
noncomputable def spinGap (L : ℕ) : ℝ :=
  sectorGroundEnergy L 1 - sectorGroundEnergy L 0

/-- Does the spin-1/2 kagome Heisenberg antiferromagnet have a nonzero spin gap in the
thermodynamic limit over even torus sizes `L = 2 k`, i.e. `liminf_{L → ∞, L even} Δ_L > 0`?
Equivalently, there exist `c > 0` and `N` such that `Δ_{2k} ≥ c` for all `k ≥ N` (`k ≥ 1`). -/
theorem main :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ k : ℕ, 1 ≤ k → N ≤ k → c ≤ spinGap (2 * k) := by
  sorry

end OMA.S_does_the_spin_1_2_kagome_heisenberg_antiferromagnet_have_a_s_p_0133
