import Mathlib

/-!
# Collapse of the odd spectral sequence

Source: https://mathoverflow.net/questions/284923

Write `a = a₁`, `m = deg a`, `B = Λ(a₂, …, aₙ)` and `I = a B`. The first
generator is closed. In total degree `n`, the exterior algebra is `Bⁿ ⊕ Iⁿ`,
where `Iⁿ = a Bⁿ⁻ᵐ`. Its differential has the unique form
`d(b + i) = dB b + θ b + dI i`. Here `dB` is the quotient differential and
`dI(a b) = -a dB b`, by the odd degree of `a` and the Leibniz rule.

The filtration by degree in `Λ a` has `Fᵖ = B ⊕ I` for `p ≤ 0`, `Fᵖ = I`
for `0 < p ≤ m`, and `Fᵖ = 0` for `m < p`. The split cochain formulation
below works for arbitrary coefficient complexes with these same two columns.
The condition is computed from the original differential: for each quotient
cocycle `b`, the `a`-component of `d b` must belong to the image of `dI`.
-/

namespace OMA.S_mo_284923

variable {B I : ℤ → Type*}
  [∀ n, AddCommGroup (B n)] [∀ n, AddCommGroup (I n)]
  [∀ n, Module ℚ (B n)] [∀ n, Module ℚ (I n)]

/-- The three components of the differential in the two-column decomposition. -/
structure SplitDifferential (B I : ℤ → Type*)
    [∀ n, AddCommGroup (B n)] [∀ n, AddCommGroup (I n)]
    [∀ n, Module ℚ (B n)] [∀ n, Module ℚ (I n)] where
  quotient (n : ℤ) : B n →ₗ[ℚ] B (n + 1)
  ideal (n : ℤ) : I n →ₗ[ℚ] I (n + 1)
  twisting (n : ℤ) : B n →ₗ[ℚ] I (n + 1)
  quotient_sq (n : ℤ) (b : B n) : quotient (n + 1) (quotient n b) = 0
  ideal_sq (n : ℤ) (i : I n) : ideal (n + 1) (ideal n i) = 0
  twisting_sq (n : ℤ) (b : B n) :
    twisting (n + 1) (quotient n b) + ideal (n + 1) (twisting n b) = 0

def SplitDifferential.total (D : SplitDifferential B I) (n : ℤ) (x : B n × I n) :
    B (n + 1) × I (n + 1) := (D.quotient n x.1, D.twisting n x.1 + D.ideal n x.2)

def InFiltration (m p : ℤ) {n : ℤ} (x : B n × I n) : Prop :=
  (0 < p → x.1 = 0) ∧ (m < p → x.2 = 0)

/-- The numerator `Zᵣᵖ` of the page in total degree `n`. -/
def PageCycle (D : SplitDifferential B I) (m r p n : ℤ) (x : B n × I n) : Prop :=
  InFiltration m p x ∧ InFiltration m (p + r) (D.total n x)

/-- The differential vanishes if each `d x` belongs to the target page denominator
`Zᵣ₋₁^(p+r+1) + d Zᵣ₋₁^(p+1)`, in total degree `n + 1`. -/
def PageDifferentialVanishes (D : SplitDifferential B I) (m r : ℤ) : Prop :=
  ∀ (p n : ℤ) (x : B n × I n), PageCycle D m r p n x →
    ∃ (u : B (n + 1) × I (n + 1)) (v : B n × I n),
      PageCycle D m (r - 1) (p + r + 1) (n + 1) u ∧
      PageCycle D m (r - 1) (p + 1) n v ∧ D.total n x = u + D.total n v

def CollapsesAtTwo (D : SplitDifferential B I) (m : ℤ) : Prop :=
  ∀ r : ℤ, 2 ≤ r → PageDifferentialVanishes D m r

/-- The test on the `a`-coefficient of the differential of quotient cocycles. -/
def CorrectionCriterion (D : SplitDifferential B I) : Prop :=
  ∀ (n : ℤ) (b : B n), D.quotient n b = 0 → ∃ i : I n, D.ideal n i = D.twisting n b

/-- The odd spectral sequence collapses at `E₂` exactly when every quotient
cocycle passes the coefficient test. It always collapses by `E_(m+1)`. -/
theorem main :
    ∀ (D : SplitDifferential B I) (m : ℤ), 2 ≤ m →
      (CollapsesAtTwo D m ↔ CorrectionCriterion D) ∧
        ∀ r : ℤ, m < r → PageDifferentialVanishes D m r := by
  sorry

end OMA.S_mo_284923
