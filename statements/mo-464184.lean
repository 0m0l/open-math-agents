import Mathlib.Data.Int.Basic

/-!
# Equality Case of the Log-Bogomolov-Miyaoka-Yau Inequality (MO-464184)

For a smooth projective surface `X` and a reduced simple normal crossings (snc) divisor
`D = ∑ C_i` with `K_X + D` effective, the log-Bogomolov-Miyaoka-Yau (log-BMY) inequality states
`(K_X + D)^2 ≤ 3 c_2(Ω_X^1(log D))`, where `c_2(Ω_X^1(log D)) = e(X \ D)` is the topological
Euler characteristic of the open surface `X \ D`.

We formalize from first principles:
1. The intersection-theoretic model `SncLogSurface` of a smooth projective surface paired with an
   snc divisor, its logarithmic Chern numbers `logC1Sq = (K_X + D)^2`, `logC2 = c_2(Ω_X^1(log D))`,
   and the log-BMY deficit `logBMYDeficit = 3 * logC2 - logC1Sq`.
2. The arithmetic characterization of log-BMY equality for toroidal compactifications of cusped
   ball quotients (disjoint smooth elliptic boundary components).
3. Exact transformation laws under logarithmic blow-ups (with exceptional divisor) and strict
   blow-ups, proving that an snc logarithmic blow-up preserves the log-BMY deficit if and only if
   the center is a node of `D` (multiplicity 2), and strictly increases it by 1 otherwise.
4. Complete equality classification for `d` lines in general position on `ℙ^2` (for `d ≥ 3`,
   equality holds iff `d = 3`, the log Calabi-Yau case with `logC1Sq = logC2 = 0`).
5. Explicit log-general-type equality examples (`logC1Sq = 3 * logC2 > 0`) via the
   Hirzebruch-Holzapfel cusped ball quotient obtained by strictly blowing up the 4-fold point of
   four elliptic curves on `E_ω × E_ω`, together with its infinite tower of degree-`m` étale
   covers, contrasted with the Hirzebruch `A_3` complete quadrilateral blow-up (deficit 1).
-/

namespace OMA.S_mo_464184

/-- Finite sum over `Fin n`. -/
def sumFin : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFin (fun i : Fin n => f i.castSucc) + f (Fin.last n)

/-- Strict upper-triangular sum `∑_{i < j} M i j` over `Fin n`. -/
def sumStrictPairs : {n : Nat} → (Fin n → Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, M =>
      sumStrictPairs (fun i j : Fin n => M i.castSucc j.castSucc) +
      sumFin (fun i : Fin n => M i.castSucc (Fin.last n))

/-- Number of selected components in a Boolean mask on `Fin n`. -/
def countHit : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, hit =>
      countHit (fun i : Fin n => hit i.castSucc) + (if hit (Fin.last n) then 1 else 0)

/-- Numerical intersection data of a smooth projective surface `X` paired with a reduced
divisor `D = ∑_{i=0}^{numComp-1} C_i` having smooth irreducible components. -/
structure SncLogSurface where
  /-- Canonical self-intersection `K_X^2`. -/
  kSq : Int
  /-- Topological Euler characteristic `c_2(X)`. -/
  c2 : Int
  /-- Number of irreducible smooth components of `D`. -/
  numComp : Nat
  /-- Canonical intersection numbers `K_X · C_i`. -/
  kDot : Fin numComp → Int
  /-- Component self-intersections `C_i^2`. -/
  selfInt : Fin numComp → Int
  /-- Off-diagonal pairwise intersection numbers `C_i · C_j` (`0` on the diagonal). -/
  pairInt : Fin numComp → Fin numComp → Int
  /-- Symmetry of the intersection pairing. -/
  pairInt_symm : ∀ i j, pairInt i j = pairInt j i
  /-- Zero diagonal convention. -/
  pairInt_diag : ∀ i, pairInt i i = 0
  /-- Non-negativity of pairwise intersections. -/
  pairInt_nonneg : ∀ i j, 0 ≤ pairInt i j

/-- By adjunction, `2 g(C_i) - 2 = (K_X + C_i) · C_i = -e(C_i)`. -/
def compEuler2gMinus2 (P : SncLogSurface) (i : Fin P.numComp) : Int :=
  P.kDot i + P.selfInt i

/-- Total canonical intersection `K_X · D`. -/
def kDotD (P : SncLogSurface) : Int :=
  sumFin P.kDot

/-- Self-intersection `D^2 = ∑ C_i^2 + 2 ∑_{i < j} C_i · C_j`. -/
def dSq (P : SncLogSurface) : Int :=
  sumFin P.selfInt + 2 * sumStrictPairs P.pairInt

/-- Logarithmic first Chern number `(K_X + D)^2 = K_X^2 + 2 K_X · D + D^2`. -/
def logC1Sq (P : SncLogSurface) : Int :=
  P.kSq + 2 * kDotD P + dSq P

/-- Logarithmic second Chern number `c_2(Ω_X^1(log D)) = e(X \ D)`. -/
def logC2 (P : SncLogSurface) : Int :=
  P.c2 + sumFin (compEuler2gMinus2 P) + sumStrictPairs P.pairInt

/-- The log-Bogomolov-Miyaoka-Yau deficit `3 c_2(Ω_X^1(log D)) - (K_X + D)^2`. -/
def logBMYDeficit (P : SncLogSurface) : Int :=
  3 * logC2 P - logC1Sq P

/-- Boundary condition for a toroidal compactification of a cusped ball quotient:
`D` is a disjoint union of smooth elliptic curves (`2 g(C_i) - 2 = 0` and `C_i · C_j = 0`). -/
def isEllipticCuspCompactification (P : SncLogSurface) : Prop :=
  (∀ i, compEuler2gMinus2 P i = 0) ∧ (∀ i j, P.pairInt i j = 0)

/-- Blow-up of `(X, D)` at a point lying on the components selected by `hit`, keeping only
the strict transform `π_*^{-1} D` (without the exceptional curve `E`). -/
def blowUpStrict (P : SncLogSurface) (hit : Fin P.numComp → Bool)
    (hpair : ∀ i j, i ≠ j → hit i = true → hit j = true → 1 ≤ P.pairInt i j) :
    SncLogSurface where
  kSq := P.kSq - 1
  c2 := P.c2 + 1
  numComp := P.numComp
  kDot := fun i => if hit i then P.kDot i + 1 else P.kDot i
  selfInt := fun i => if hit i then P.selfInt i - 1 else P.selfInt i
  pairInt := fun i j =>
    if i = j then 0
    else if hit i && hit j then P.pairInt i j - 1
    else P.pairInt i j
  pairInt_symm := by
    intro i j
    split
    · next hij => subst hij; simp
    · next hij =>
      have hji : j ≠ i := fun h => hij h.symm
      simp only [hji, ↓reduceIte, Bool.and_comm, P.pairInt_symm i j]
  pairInt_diag := by
    intro i; simp
  pairInt_nonneg := by
    intro i j
    split
    · decide
    · next hij =>
      cases hhit : (hit i && hit j)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact P.pairInt_nonneg i j
      · simp only [↓reduceIte]
        have hi : hit i = true := (Bool.and_eq_true _ _).mp hhit |>.1
        have hj : hit j = true := (Bool.and_eq_true _ _).mp hhit |>.2
        have h1 := hpair i j hij hi hj
        omega

/-- Helper for off-diagonal intersection numbers after a logarithmic blow-up adding `E`. -/
def blowUpLogPairInt (P : SncLogSurface) (hit : Fin P.numComp → Bool)
    (i j : Fin (P.numComp + 1)) : Int :=
  if i = j then 0
  else
    match Fin.lastCases (motive := fun _ => Option (Fin P.numComp)) none some i,
          Fin.lastCases (motive := fun _ => Option (Fin P.numComp)) none some j with
    | some i', some j' =>
        if hit i' && hit j' then P.pairInt i' j' - 1 else P.pairInt i' j'
    | some i', none => if hit i' then 1 else 0
    | none, some j' => if hit j' then 1 else 0
    | none, none => 0

/-- Logarithmic blow-up of `(X, D)` at a point lying on the components selected by `hit`,
retaining the reduced total transform `π_*^{-1} D + E`. -/
def blowUpLog (P : SncLogSurface) (hit : Fin P.numComp → Bool)
    (hpair : ∀ i j, i ≠ j → hit i = true → hit j = true → 1 ≤ P.pairInt i j) :
    SncLogSurface where
  kSq := P.kSq - 1
  c2 := P.c2 + 1
  numComp := P.numComp + 1
  kDot := Fin.lastCases (-1) (fun i => if hit i then P.kDot i + 1 else P.kDot i)
  selfInt := Fin.lastCases (-1) (fun i => if hit i then P.selfInt i - 1 else P.selfInt i)
  pairInt := blowUpLogPairInt P hit
  pairInt_symm := by
    intro i j
    unfold blowUpLogPairInt
    refine Fin.lastCases ?_ ?_ i
    · refine Fin.lastCases ?_ ?_ j
      · simp
      · intro j'
        have hne1 : Fin.last P.numComp ≠ j'.castSucc := (fun h => Nat.ne_of_lt j'.isLt (congrArg Fin.val h.symm))
        have hne2 : j'.castSucc ≠ Fin.last P.numComp := (fun h => Nat.ne_of_lt j'.isLt (congrArg Fin.val h))
        simp only [hne1, hne2, ↓reduceIte, Fin.lastCases_last, Fin.lastCases_castSucc]
    · intro i'
      refine Fin.lastCases ?_ ?_ j
      · have hne1 : i'.castSucc ≠ Fin.last P.numComp := (fun h => Nat.ne_of_lt i'.isLt (congrArg Fin.val h))
        have hne2 : Fin.last P.numComp ≠ i'.castSucc := (fun h => Nat.ne_of_lt i'.isLt (congrArg Fin.val h.symm))
        simp only [hne1, hne2, ↓reduceIte, Fin.lastCases_last, Fin.lastCases_castSucc]
      · intro j'
        split
        · next hij =>
          have hji : j'.castSucc = i'.castSucc := hij.symm
          simp [hji]
        · next hij =>
          have hji : j'.castSucc ≠ i'.castSucc := fun h => hij h.symm
          simp only [hji, ↓reduceIte, Fin.lastCases_castSucc, Bool.and_comm, P.pairInt_symm i' j']
  pairInt_diag := by
    intro i
    unfold blowUpLogPairInt
    simp
  pairInt_nonneg := by
    intro i j
    unfold blowUpLogPairInt
    refine Fin.lastCases ?_ ?_ i
    · refine Fin.lastCases ?_ ?_ j
      · simp
      · intro j'
        have hne : Fin.last P.numComp ≠ j'.castSucc := (fun h => Nat.ne_of_lt j'.isLt (congrArg Fin.val h.symm))
        simp only [hne, ↓reduceIte, Fin.lastCases_last, Fin.lastCases_castSucc]
        cases hit j' <;> decide
    · intro i'
      refine Fin.lastCases ?_ ?_ j
      · have hne : i'.castSucc ≠ Fin.last P.numComp := (fun h => Nat.ne_of_lt i'.isLt (congrArg Fin.val h))
        simp only [hne, ↓reduceIte, Fin.lastCases_last, Fin.lastCases_castSucc]
        cases hit i' <;> decide
      · intro j'
        split
        · decide
        · next hij =>
          simp only [Fin.lastCases_castSucc]
          cases hhit : (hit i' && hit j')
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact P.pairInt_nonneg i' j'
          · simp only [↓reduceIte]
            have hij' : i' ≠ j' := fun h => hij (congrArg Fin.castSucc h)
            have hi : hit i' = true := (Bool.and_eq_true _ _).mp hhit |>.1
            have hj : hit j' = true := (Bool.and_eq_true _ _).mp hhit |>.2
            have h1 := hpair i' j' hij' hi hj
            omega

/-- `d` lines in general position on `ℙ^2` (`K^2 = 9`, `c_2 = 3`, `K · L_i = -3`, `L_i^2 = 1`,
`L_i · L_j = 1` for `i ≠ j`). -/
def p2Lines (d : Nat) : SncLogSurface where
  kSq := 9
  c2 := 3
  numComp := d
  kDot := fun _ => -3
  selfInt := fun _ => 1
  pairInt := fun i j => if i = j then 0 else 1
  pairInt_symm := by
    intro i j
    split
    · next hij => subst hij; simp
    · next hij =>
      have hji : j ≠ i := fun h => hij h.symm
      simp [hji]
  pairInt_diag := by intro i; simp
  pairInt_nonneg := by
    intro i j; split <;> decide

/-- Pre-blow-up configuration of four smooth elliptic curves on `E_ω × E_ω` (`y = 0`, `x = 0`,
`y = x`, `y = -ω x`) meeting pairwise transversely at the single 4-fold point `(0, 0)`. -/
def abelianFourElliptic : SncLogSurface where
  kSq := 0
  c2 := 0
  numComp := 4
  kDot := fun _ => 0
  selfInt := fun _ => 0
  pairInt := fun i j => if i = j then 0 else 1
  pairInt_symm := by
    intro i j
    split
    · next hij => subst hij; simp
    · next hij =>
      have hji : j ≠ i := fun h => hij h.symm
      simp [hji]
  pairInt_diag := by intro i; simp
  pairInt_nonneg := by
    intro i j; split <;> decide

/-- The Hirzebruch-Holzapfel cusped ball quotient compactification `(Bl_{(0,0)}(E_ω × E_ω), D')`,
obtained by strictly blowing up the 4-fold point `(0, 0)` of `abelianFourElliptic`. -/
def hirzebruchHolzapfel : SncLogSurface :=
  blowUpStrict abelianFourElliptic (fun _ => true) (by
    intro i j hij _ _
    change 1 ≤ (if i = j then 0 else 1)
    simp [hij])

/-- Degree-`m` étale cover model of the Hirzebruch-Holzapfel cusped ball quotient:
`K^2 = -m`, `c_2 = m`, with `4 m` disjoint smooth elliptic `(-1)`-curves. -/
def hirzebruchHolzapfelCover (m : Nat) : SncLogSurface where
  kSq := -(m : Int)
  c2 := (m : Int)
  numComp := 4 * m
  kDot := fun _ => 1
  selfInt := fun _ => -1
  pairInt := fun _ _ => 0
  pairInt_symm := by intro _ _; rfl
  pairInt_diag := by intro _; rfl
  pairInt_nonneg := by intro _ _; decide

/-- The Hirzebruch `A_3` complete quadrilateral log surface: `ℙ^2` blown up at the 4 triple points
of 6 lines (`K^2 = 5`, `c_2 = 7`), with 10 smooth rational `(-1)`-curves (6 strict transforms and
4 exceptional curves) meeting in 15 nodes (12 curve-exceptional nodes and 3 double-point nodes). -/
def hirzebruchA3 : SncLogSurface where
  kSq := 5
  c2 := 7
  numComp := 10
  kDot := fun _ => -1
  selfInt := fun _ => -1
  pairInt := fun i j =>
    if i = j then 0
    else if (i.val == 0 && j.val == 5) || (i.val == 5 && j.val == 0) ||
            (i.val == 1 && j.val == 4) || (i.val == 4 && j.val == 1) ||
            (i.val == 2 && j.val == 3) || (i.val == 3 && j.val == 2) ||
            (i.val == 6 && (j.val == 0 || j.val == 1 || j.val == 3)) ||
            (j.val == 6 && (i.val == 0 || i.val == 1 || i.val == 3)) ||
            (i.val == 7 && (j.val == 0 || j.val == 2 || j.val == 4)) ||
            (j.val == 7 && (i.val == 0 || i.val == 2 || i.val == 4)) ||
            (i.val == 8 && (j.val == 1 || j.val == 2 || j.val == 5)) ||
            (j.val == 8 && (i.val == 1 || i.val == 2 || i.val == 5)) ||
            (i.val == 9 && (j.val == 3 || j.val == 4 || j.val == 5)) ||
            (j.val == 9 && (i.val == 3 || i.val == 4 || i.val == 5))
    then 1 else 0
  pairInt_symm := by
    intro i j
    revert i j
    decide
  pairInt_diag := by intro i; simp
  pairInt_nonneg := by
    intro i j
    split
    · decide
    · split <;> decide

/-- Main theorem characterizing the equality case of the log-Bogomolov-Miyaoka-Yau inequality
`(K_X + D)^2 ≤ 3 c_2(Ω_X^1(log D))` across elliptic cusp compactifications, logarithmic blow-ups,
general-position line arrangements on `ℙ^2`, the Hirzebruch-Holzapfel cusped ball quotient tower,
and the Hirzebruch `A_3` complete quadrilateral arrangement. -/
theorem main :
    -- (1) Toroidal elliptic cusp compactification proportionality criterion
    (∀ P : SncLogSurface, isEllipticCuspCompactification P →
      logC2 P = P.c2 ∧
      logC1Sq P = P.kSq - sumFin P.selfInt ∧
      (logBMYDeficit P = 0 ↔ 3 * P.c2 = P.kSq - sumFin P.selfInt)) ∧
    -- (2) Exact transformation laws and snc rigidity under logarithmic blow-up
    (∀ (P : SncLogSurface) (hit : Fin P.numComp → Bool)
      (hpair : ∀ i j, i ≠ j → hit i = true → hit j = true → 1 ≤ P.pairInt i j),
      logC1Sq (blowUpLog P hit hpair) = logC1Sq P - ((countHit hit : Int) - 2) ^ 2 ∧
      2 * logC2 (blowUpLog P hit hpair) =
        2 * logC2 P - ((countHit hit : Int) - 1) * ((countHit hit : Int) - 2) ∧
      (countHit hit ≤ 2 →
        logBMYDeficit P ≤ logBMYDeficit (blowUpLog P hit hpair) ∧
        (logBMYDeficit (blowUpLog P hit hpair) = logBMYDeficit P ↔ countHit hit = 2))) ∧
    -- (3) Complete equality classification for `d` general-position lines on `ℙ^2`
    (∀ d : Nat,
      logC1Sq (p2Lines d) = ((d : Int) - 3) ^ 2 ∧
      2 * logC2 (p2Lines d) = ((d : Int) - 2) * ((d : Int) - 3) ∧
      2 * logBMYDeficit (p2Lines d) = (d : Int) * ((d : Int) - 3) ∧
      (3 ≤ d → 0 ≤ logBMYDeficit (p2Lines d) ∧ (logBMYDeficit (p2Lines d) = 0 ↔ d = 3))) ∧
    -- (4) Hirzebruch-Holzapfel cusped ball quotient and infinite étale cover tower
    (isEllipticCuspCompactification hirzebruchHolzapfel ∧
      logC1Sq hirzebruchHolzapfel = 3 ∧
      logC2 hirzebruchHolzapfel = 1 ∧
      logBMYDeficit hirzebruchHolzapfel = 0 ∧
      ∀ m : Nat, 1 ≤ m →
        isEllipticCuspCompactification (hirzebruchHolzapfelCover m) ∧
        logC1Sq (hirzebruchHolzapfelCover m) = 3 * (m : Int) ∧
        logC2 (hirzebruchHolzapfelCover m) = (m : Int) ∧
        0 < logC1Sq (hirzebruchHolzapfelCover m) ∧
        logBMYDeficit (hirzebruchHolzapfelCover m) = 0) ∧
    -- (5) Hirzebruch A_3 complete quadrilateral blow-up has strict positive deficit 1
    (logC1Sq hirzebruchA3 = 5 ∧
      logC2 hirzebruchA3 = 2 ∧
      logBMYDeficit hirzebruchA3 = 1) := by
  sorry

end OMA.S_mo_464184
