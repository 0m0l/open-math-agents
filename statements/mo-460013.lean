import Mathlib

/-!
# Leading free energy for a skew-circulant matrix with diagonal bimodal disorder
Source: https://mathoverflow.net/questions/460013
Credit: @seionwon

The displayed equation (1) sums over even sign parity and divides by 2^M.
The numerical example (4) and the Mathematica implementation use the
conditional uniform distribution on that parity class, which doubles (1).
We use the normalization in the question's displayed definition. Either
normalization recovers the other by an exact factor of two.

For the request for polynomial complexity we use the bit model for the
limiting real number: a finite Turing machine gets the desired precision
in unary and returns a signed binary dyadic numerator in polynomial time.
The optional constant term is named separately below.
-/

open Filter
open scoped Topology
noncomputable section
namespace OMA.S_mo_460013

def side (m : ℕ) : ℕ := 2*(m+1)

def spin (b : Bool) : ℝ := if b then 1 else -1

def coupling (M : ℕ) : Matrix (Fin M) (Fin M) ℝ :=
  fun i j => 1 / ((M:ℝ)*Real.sin (Real.pi/(M:ℝ)*((i.val:ℝ)-(j.val:ℝ)+1/2)))

def evenSpin {M : ℕ} (s : Fin M → Bool) : Prop :=
  (∏ i, spin (s i)) = 1

def partitionDet {M : ℕ} (s : Fin M → Bool) : ℝ :=
  (Matrix.diagonal (fun i => spin (s i)) + coupling M).det

def meanFreeEnergy (M : ℕ) : ℝ := by
  classical
  exact -(∑ s ∈ Finset.univ.filter (@evenSpin M), Real.log (partitionDet s)) / (2:ℝ)^(M+1)

def density (m : ℕ) : ℝ := meanFreeEnergy (side m) / (side m : ℝ)

def unaryPrecision (p : ℕ) : List Bool := List.replicate p true

def signedBinary (z : ℤ) : List Bool := decide (z < 0) :: z.natAbs.bits

def polytimeReal (x : ℝ) : Prop :=
  ∃ a : ℕ → ℤ, Nonempty (Turing.TM2ComputableInPolyTime unaryPrecision signedBinary a) ∧
    ∀ p : ℕ, |(a p : ℝ)/(2:ℝ)^p - x| ≤ 1/(2:ℝ)^p

def validLogs : Prop :=
  ∀ (m : ℕ) (s : Fin (side m) → Bool), evenSpin s → 0 < partitionDet s

/-! The associated finite lattice-gas expression. Each pivot in a principal
sine Cauchy minor contributes a diagonal factor and two factors per remaining
site. The reduction proves this product formula and the equality of the
signed partition function with the Walsh polynomial below. -/
def kernel {n : ℕ} (ρ a : ℝ) (t : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ρ/Real.sin (a+t i-t j)

def rowFactor (a u v : ℝ) : ℝ := Real.sin (u-v)/Real.sin (a+u-v)

def minorProduct (ρ a : ℝ) : (n : ℕ) → (Fin n → ℝ) → ℝ
  | 0, _ => 1
  | n+1, t =>
    (ρ/Real.sin a) *
      ((∏ i : Fin n, rowFactor a (t i.succ) (t 0)) *
        ((∏ j : Fin n, rowFactor a (t 0) (t j.succ)) *
           minorProduct ρ a n (fun i => t i.succ)))

def angle (M : ℕ) (i : Fin M) : ℝ := (Real.pi / M)*i.val

def moments (M : ℕ) (s : Finset (Fin M)) : ℝ :=
  minorProduct (1/(M:ℝ)) (Real.pi/(M:ℝ)/2) s.card
    (fun i => angle M ((s.orderIsoOfFin rfl i : s) : Fin M))

/-- Walsh polynomial of a circular gas with explicit two-site sine factors. -/
def gas {M : ℕ} (b : Fin M → Bool) : ℝ :=
  ∑ s : Finset (Fin M), (∏ i : Fin M, if i ∈ s then 1 else spin (b i)) * moments M s

def pressure (m : ℕ) : ℝ := by
  classical
  let M := side m
  exact (-(∑ b ∈ Finset.univ.filter (@evenSpin M), Real.log (gas b)) /
    (2:ℝ)^(M+1)) / M

/-- The optional subleading question, with the leading coefficient fixed. -/
def subleadingQuestion (leading : ℝ) : Prop :=
  ∃ delta : ℝ, polytimeReal delta ∧
    Tendsto (fun m => meanFreeEnergy (side m) - (side m:ℝ)*leading) atTop (𝓝 delta)

/-- Q1, including the domain condition for the real logarithms. -/
theorem main : validLogs ∧ ∃ leading : ℝ, polytimeReal leading ∧
    Tendsto density atTop (𝓝 leading) := by
  sorry

end OMA.S_mo_460013
