import Mathlib

/-!
# Injectivity of the α-genus

Niccolò Pederzani asks whether the Atiyah–Bott–Shapiro α-genus on spin bordism
is injective in every dimension congruent to 0, 1, 2 or 4 modulo 8.
The range is the one in the injectivity question and includes the degrees
highlighted in the final sentence about n ≥ 9. The question describes the
Clifford-linear Dirac index with coefficient target KO⁻ⁿ. The comment gives
an ordinary spin bordism class, the quaternionic projective plane, as its
counterexample. Thus the domain and target are both taken over a point.
https://mathoverflow.net/questions/291016
https://mathoverflow.net/questions/291016#comment731244_291016

The answer cites the Anderson–Brown–Peterson splitting, which we use to
give a degreewise additive presentation. In the splitting at 2, Hopkins–Hovey,
§2, Theorem 2, identify projection to the empty partition summand with the
ABS orientation. Bott periodicity gives the KO coefficient groups, and the
connective cover has those same groups in nonnegative degrees.
https://mathoverflow.net/a/291021
https://ncatlab.org/nlab/files/HopkinsHoveyCobordismK.pdf

Spin bordism is finitely generated with no odd torsion, so the splitting
at 2 gives its integral free and elementary 2-torsion ranks. The integral
coefficient map is surjective, as in Paternain–Petean, §5. In free target
degrees it splits because the target is ℤ. In torsion target degrees it splits
as a surjection of elementary 2-groups, since the source has free rank zero
in those degrees. Consequently, in each degree there are additive isomorphisms
from the geometric source and target to the groups below under which the
geometric α-genus is exactly the projection `alpha`.
https://arxiv.org/abs/math/0507099

The power series are truncated at the degree being computed. The mod 2
cohomology series in Anderson–Brown–Peterson, Theorem 1.11, give the
multiplicities of the Eilenberg–Mac Lane factors after removing the
contributions of the connective KO summands.
https://doi.org/10.1090/S0002-9904-1966-11486-6
https://arxiv.org/abs/2312.08209

Lean evaluation matches the free rank, torsion rank and Eilenberg–Mac Lane
multiplicity in the Bunke–Naumann §10 table in every degree from 0 through 127.
The kernel factors computed in degrees 8 and 9 are respectively ℤ and ℤ/2.
The degree 8 result agrees with the quaternionic projective plane
counterexample in the comment, and degree 9 lies in the range singled out
by the last sentence of the question.
https://arxiv.org/abs/0912.4875
-/

namespace OMA.S_mo_291016

def coefficients (bound : ℕ) (coefficient : ℕ → ℤ) : Array ℤ :=
  Array.ofFn fun i : Fin (bound + 1) => coefficient i.val

def seriesProduct (bound : ℕ) (left right : Array ℤ) : Array ℤ :=
  coefficients bound fun n =>
    ((List.range (n + 1)).map fun k =>
      left[k]?.getD 0 * right[n - k]?.getD 0).sum

/-- The coefficients of 1 / (1 - X^degree) for a positive degree. -/
def geometricSeries (bound degree : ℕ) : Array ℤ :=
  coefficients bound fun n => if n % degree = 0 then 1 else 0

def partitionSeries (bound : ℕ) (degrees : List ℕ) : Array ℤ :=
  degrees.foldl (fun series d => seriesProduct bound series (geometricSeries bound d))
    (coefficients bound fun n => if n = 0 then 1 else 0)

def partitionsWithoutOne (n : ℕ) : ℤ :=
  (partitionSeries n (List.range' 2 (n - 1)))[n]?.getD 0

/-- Shifts of ko indexed by partitions of even weight without parts of size 1. -/
def koShifts (bound : ℕ) : Array ℤ :=
  coefficients bound fun n => if n % 8 = 0 then partitionsWithoutOne (n / 4) else 0

/-- Bottom degrees of the ko⟨2⟩ summands indexed by partitions of odd weight
without parts of size 1. -/
def koTwoShifts (bound : ℕ) : Array ℤ :=
  coefficients bound fun n => if n % 8 = 2 then partitionsWithoutOne (n / 4 + 1) else 0

def steenrodDegrees (bound first : ℕ) : List ℕ :=
  (List.range' first ((bound + 1).log2 + 1 - first)).map fun k => 2 ^ k - 1

/-- The mod 2 cohomology series of MSpin has a geometric factor in each
degree at least 4 except the degrees one greater than a power of 2. -/
def spinCohomologySeries (bound : ℕ) : Array ℤ :=
  let excluded := (List.range (bound.log2 + 1)).map fun k => 2 ^ k + 1
  partitionSeries bound ((List.range' 4 (bound - 3)).filter fun d => !excluded.contains d)

/-- Each remaining mod 2 cohomology summand is a shifted copy of the Steenrod algebra. -/
def eilenbergMacLaneSeries (bound : ℕ) : Array ℤ :=
  let koCohomology := partitionSeries bound (4 :: 6 :: steenrodDegrees bound 3)
  let koTwoCohomology := seriesProduct bound
    (coefficients bound fun d => if d ≤ 4 then 1 else 0) koCohomology
  let remaining := Array.zipWith (· - ·)
    (Array.zipWith (· - ·) (spinCohomologySeries bound)
      (seriesProduct bound (koShifts bound) koCohomology))
    (seriesProduct bound (koTwoShifts bound) koTwoCohomology)
  -- Divide by the Steenrod algebra series by multiplying by the factors 1 - X^d.
  (steenrodDegrees bound 1).foldl (fun series d =>
    coefficients bound fun n =>
      series[n]?.getD 0 - (if d ≤ n then series[n - d]?.getD 0 else 0)) remaining

/-- The number of infinite cyclic summands in degree n. -/
def spinFreeRank (n : ℕ) : ℕ :=
  let koFree := seriesProduct n (koShifts n) (geometricSeries n 4)
  let koTwoFree := seriesProduct n (koTwoShifts n)
    (coefficients n fun d => if d % 4 = 2 then 1 else 0)
  (koFree[n]?.getD 0 + koTwoFree[n]?.getD 0).toNat

/-- The number of cyclic summands of order 2 in degree n. -/
def spinTorsionRank (n : ℕ) : ℕ :=
  let koTorsion := seriesProduct n (koShifts n)
    (coefficients n fun d => if d % 8 = 1 ∨ d % 8 = 2 then 1 else 0)
  let koTwoTorsion := seriesProduct n (koTwoShifts n)
    (coefficients n fun d => if d % 8 = 0 ∨ d % 8 = 7 then 1 else 0)
  (koTorsion[n]?.getD 0 + koTwoTorsion[n]?.getD 0 +
    (eilenbergMacLaneSeries n)[n]?.getD 0).toNat

def koFreeRank (n : ℕ) : ℕ := if n % 4 = 0 then 1 else 0

def koTorsionRank (n : ℕ) : ℕ := if n % 8 = 1 ∨ n % 8 = 2 then 1 else 0

/-- The additive group KO⁻ⁿ of a point. -/
abbrev KOCoefficients (n : ℕ) :=
  (Fin (koFreeRank n) → ℤ) × (Fin (koTorsionRank n) → ZMod 2)

/-- The degree n spin bordism group of a point in additive coordinates adapted to α. -/
abbrev SpinBordism (n : ℕ) :=
  KOCoefficients n × (Fin (spinFreeRank n - koFreeRank n) → ℤ) ×
    (Fin (spinTorsionRank n - koTorsionRank n) → ZMod 2)

def alpha (n : ℕ) : SpinBordism n →+ KOCoefficients n :=
  AddMonoidHom.fst _ _

theorem main : ∀ n : ℕ, (n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 4) →
    Function.Injective (alpha n) := by
  sorry

end OMA.S_mo_291016

