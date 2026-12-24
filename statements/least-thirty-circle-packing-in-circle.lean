import Mathlib

/-!
# Smallest circle containing 30 unit circles

Source: https://www.packomania.com/cci/cci.html
Credit: @theopavlove

The source: let `R 30` be the least real number `R` such that 30 closed unit disks with pairwise
disjoint interiors can be placed inside a closed disk of radius `R`. Equivalently, `R 30 - 1` is the
least `b` for which there are points `p 1, ..., p 30` in the plane with `‖p i‖ ≤ b` for all `i` and
`‖p i - p j‖ ≥ 2` for `i ≠ j`. The minimum exists by compactness, and it is this least value that
`Fits` and `IsLeast` below capture, attainment included.

Conjecture (the source): `R 30 = 1 + Real.sqrt x0 = 6.19774107087922602...`, where
`x0 = 27.0165122399...` is the largest real root of the irreducible polynomial
`P x = ∑ k in range 45, c k * x ^ k` whose integer coefficients `c 0, ..., c 44` are listed below
in increasing order of the power of `x`. The upper bound `R 30 ≤ 1 + Real.sqrt x0` is certified in
exact arithmetic in the proposer's repository; the open part is the lower bound. A solution may
prove the conjecture or determine a different value of `R 30`.

Conventions: the plane is `EuclideanSpace ℝ (Fin 2)`; a unit disk is taken closed, so two unit
disks have disjoint interiors exactly when their centres are at distance at least `2`, and the
container of radius `R` is taken about the origin, which loses nothing by translation.

Check of the algebraic datum (not part of the statement): evaluating the integer polynomial below
in floating point, its largest real root is `27.0165122399015...`, and `1 + Real.sqrt` of it is
`6.1977410708...`, matching the source's value.
-/

namespace OMA.S_least_thirty_circle_packing_in_circle

/-- Thirty closed unit disks fit inside the closed disk of radius `R` about the origin: there are
centres lying in the closed disk of radius `R - 1` that are pairwise at distance at least `2`. -/
def Fits (R : ℝ) : Prop :=
  ∃ p : Fin 30 → EuclideanSpace ℝ (Fin 2),
    (∀ i, ‖p i‖ + 1 ≤ R) ∧ ∀ i j : Fin 30, i ≠ j → 2 ≤ ‖p i - p j‖

/-- The integer coefficients `c 0, ..., c 44` of the polynomial of the conjectured radius, in
increasing order of the power of `x`. -/
def coeffs : List ℤ :=
  [ -604462909807314587353088, 12844836833405434981253120, -131659577542405708557844480,
    866979262590038164782448640, -4121461876207172904011431936, 15068859530641119101574971392,
    -44082198627617116695367254016, 105983012261060825118683430912, -213459481933563655543314186240,
    365305074643765578524434366464, -536927627390022657288167227392, 683384208996315943924905541632,
    -757955245456519483020969771008, 736095423120314546692768661504, -628166280476433121861263425536,
    472205627591654166583228497920, -313139999001516395147244339200, 183278697986298991002133725184,
    -94629576961396105841173594112, 43028471874482908124034367488, -17176630799712830347387338752,
    5988567674495269752778260480, -1808255025121505118018076672, 466206727273977043665027072,
    -99949856453075149785137152, 16793072052436538159529984, -1820945365928925850501120,
    -32104808925942652076032, 75525787858870126772224, -22487476127326875418624,
    4499048365910265954304, -699861117509700681728, 88363851778658729984,
    -9187767366025056256, 788408723962447872, -55522354485972224,
    3168659912855808, -143429632380720, 4967355304152,
    -123215536572, 1879404313, -8463828,
    -214276, 2256, 16 ]

/-- `P x = ∑ k in range 45, c k * x ^ k` for the coefficients `coeffs`, written in Horner form. -/
noncomputable def P : Polynomial ℝ :=
  (coeffs.map fun c => (c : ℝ)).foldr (fun c acc => Polynomial.C c + Polynomial.X * acc) 0

/-- `x0` is the largest real root of `P`. -/
def IsLargestRoot (x0 : ℝ) : Prop :=
  P.IsRoot x0 ∧ ∀ y : ℝ, P.IsRoot y → y ≤ x0

/-- The conjecture of the source: `R 30 = 1 + Real.sqrt x0`, where `x0` is the largest real root of
the polynomial `P`. Stated as the leastness of `1 + Real.sqrt x0` among the radii that admit a
packing, which is the same as saying that thirty unit disks fit in that circle and in no smaller
one. -/
theorem main :
    ∃ x0 : ℝ, IsLargestRoot x0 ∧ IsLeast {R : ℝ | Fits R} (1 + Real.sqrt x0) := by
  sorry

end OMA.S_least_thirty_circle_packing_in_circle
