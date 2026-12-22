import Mathlib.Init

/-!
MO 292671. Pair labels of regular circle configurations are constant along
every continuous family with connected parameter space, in particular
along paths. Labels need not completely classify path components.
The finite enumerations below concern algebraic incidence types and
nesting forests. Codimensions are attached labels, not dimension proofs.
-/

namespace OMA.S_mo_292671

/-! ### Section 1: Ordered Fields and Planar Euclidean Geometry -/

/-- Ordered field structure (pure `Mathlib.Init`). -/
structure OrderedField where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  inv : carrier → carrier
  lt : carrier → carrier → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  one_ne_zero : one ≠ zero
  mul_inv_cancel : ∀ {a}, a ≠ zero → mul a (inv a) = one
  lt_irrefl : ∀ a, ¬ lt a a
  lt_trans : ∀ {a b c}, lt a b → lt b c → lt a c
  lt_trichotomy : ∀ a b, lt a b ∨ a = b ∨ lt b a
  add_lt_add_left : ∀ {a b}, lt a b → ∀ c, lt (add c a) (add c b)
  mul_pos : ∀ {a b}, lt zero a → lt zero b → lt zero (mul a b)
  zero_lt_one : lt zero one

/-- Subtraction `a - b` in an ordered field. -/
def subF (F : OrderedField) (a b : F.carrier) : F.carrier :=
  F.add a (F.neg b)

/-- Non-strict order `a ≤ b` in an ordered field. -/
def leF (F : OrderedField) (a b : F.carrier) : Prop :=
  F.lt a b ∨ a = b

/-- Square `a² = a · a` in an ordered field. -/
def sqF (F : OrderedField) (a : F.carrier) : F.carrier :=
  F.mul a a

/-- Scalar `2 = 1 + 1` in an ordered field. -/
def twoF (F : OrderedField) : F.carrier :=
  F.add F.one F.one

/-- Point in the plane `F²`. -/
abbrev Pt2 (F : OrderedField) : Type := F.carrier × F.carrier

/-- Squared Euclidean distance `‖p - q‖²` in `F²`. -/
def distSq (F : OrderedField) (p q : Pt2 F) : F.carrier :=
  F.add (sqF F (subF F p.1 q.1)) (sqF F (subF F p.2 q.2))

/-- A circle in the plane `F²`: center `(cx, cy)` and positive radius `r > 0`. -/
structure Circle (F : OrderedField) where
  cx : F.carrier
  cy : F.carrier
  rad : F.carrier
  rad_pos : F.lt F.zero rad

/-- Center point of a circle. -/
def Circle.center {F : OrderedField} (c : Circle F) : Pt2 F :=
  (c.cx, c.cy)

/-- Point `p` lies on circle `c`, i.e., `‖p - c.center‖² = c.rad²`. -/
def OnCircle {F : OrderedField} (c : Circle F) (p : Pt2 F) : Prop :=
  distSq F p c.center = sqF F c.rad

/-- Power of a point `p` with respect to circle `c`: `‖p - c.center‖² - c.rad²`. -/
def circlePower {F : OrderedField} (c : Circle F) (p : Pt2 F) : F.carrier :=
  subF F (distSq F p c.center) (sqF F c.rad)

/-- Pairwise tangency discriminant
    `Δ_tan(c₁, c₂) = (d² - (r₁ + r₂)²) · (d² - (r₁ - r₂)²)`. -/
def tanDisc {F : OrderedField} (c₁ c₂ : Circle F) : F.carrier :=
  let d2 := distSq F c₁.center c₂.center
  F.mul (subF F d2 (sqF F (F.add c₁.rad c₂.rad)))
        (subF F d2 (sqF F (subF F c₁.rad c₂.rad)))

/-! ### Section 2: Pairwise Strata (`Rel2`) & Tangency Points -/

/-- The 8 pairwise incidence strata of two labelled circles in `C₂`:
    4 codim-0 (`extDisj`, `transverse`, `nested12`, `nested21`),
    3 codim-1 (`extTan`, `intTan12`, `intTan21`),
    and 1 codim-3 (`coinc`). -/
inductive Rel2 where
  | extDisj
  | transverse
  | nested12
  | nested21
  | extTan
  | intTan12
  | intTan21
  | coinc
  deriving DecidableEq

/-- Codimension of a pairwise stratum in `C₂`. -/
def Rel2.codim : Rel2 → Nat
  | .extDisj => 0
  | .transverse => 0
  | .nested12 => 0
  | .nested21 => 0
  | .extTan => 1
  | .intTan12 => 1
  | .intTan21 => 1
  | .coinc => 3

/-- Exact geometric predicate for two circles `(c₁, c₂)` to belong to stratum `rel`. -/
def HasRel2 {F : OrderedField} (c₁ c₂ : Circle F) : Rel2 → Prop
  | .extDisj =>
      F.lt (sqF F (F.add c₁.rad c₂.rad)) (distSq F c₁.center c₂.center)
  | .transverse =>
      F.lt (sqF F (subF F c₁.rad c₂.rad)) (distSq F c₁.center c₂.center) ∧
      F.lt (distSq F c₁.center c₂.center) (sqF F (F.add c₁.rad c₂.rad))
  | .nested12 =>
      F.lt c₂.rad c₁.rad ∧
      F.lt (distSq F c₁.center c₂.center) (sqF F (subF F c₁.rad c₂.rad))
  | .nested21 =>
      F.lt c₁.rad c₂.rad ∧
      F.lt (distSq F c₁.center c₂.center) (sqF F (subF F c₁.rad c₂.rad))
  | .extTan =>
      distSq F c₁.center c₂.center = sqF F (F.add c₁.rad c₂.rad)
  | .intTan12 =>
      F.lt c₂.rad c₁.rad ∧
      distSq F c₁.center c₂.center = sqF F (subF F c₁.rad c₂.rad)
  | .intTan21 =>
      F.lt c₁.rad c₂.rad ∧
      distSq F c₁.center c₂.center = sqF F (subF F c₁.rad c₂.rad)
  | .coinc =>
      c₁.cx = c₂.cx ∧ c₁.cy = c₂.cy ∧ c₁.rad = c₂.rad

/-- Explicit external tangency point `(r₂ v₁ + r₁ v₂) / (r₁ + r₂)`. -/
def extTanPt {F : OrderedField} (c₁ c₂ : Circle F) : Pt2 F :=
  let s := F.inv (F.add c₁.rad c₂.rad)
  (F.mul s (F.add (F.mul c₂.rad c₁.cx) (F.mul c₁.rad c₂.cx)),
   F.mul s (F.add (F.mul c₂.rad c₁.cy) (F.mul c₁.rad c₂.cy)))

/-- Explicit internal tangency point `(r₁ v₂ - r₂ v₁) / (r₁ - r₂)` (valid when `r₁ ≠ r₂`). -/
def intTanPt {F : OrderedField} (c₁ c₂ : Circle F) : Pt2 F :=
  let s := F.inv (subF F c₁.rad c₂.rad)
  (F.mul s (subF F (F.mul c₁.rad c₂.cx) (F.mul c₂.rad c₁.cx)),
   F.mul s (subF F (F.mul c₁.rad c₂.cy) (F.mul c₂.rad c₁.cy)))

/-! ### Section 3: Radical Axis, Radical Center, and Triple Intersections -/

/-- Determinant `det(v₂ - v₁, v₃ - v₁)` measuring non-collinearity of three circle centers. -/
def centerDet {F : OrderedField} (c₁ c₂ c₃ : Circle F) : F.carrier :=
  subF F (F.mul (subF F c₂.cx c₁.cx) (subF F c₃.cy c₁.cy))
         (F.mul (subF F c₃.cx c₁.cx) (subF F c₂.cy c₁.cy))

/-- Constant term `k(c₁, c₂) = (‖v₂‖² - r₂²) - (‖v₁‖² - r₁²)` of the radical axis equation. -/
def radicalRHS {F : OrderedField} (c₁ c₂ : Circle F) : F.carrier :=
  let n1 := subF F (F.add (sqF F c₁.cx) (sqF F c₁.cy)) (sqF F c₁.rad)
  let n2 := subF F (F.add (sqF F c₂.cx) (sqF F c₂.cy)) (sqF F c₂.rad)
  subF F n2 n1

/-- Radical axis linear functional `L(c₁, c₂; p) = 2⟨v₂ - v₁, p⟩ - radicalRHS(c₁, c₂)`. -/
def radicalAxisFun {F : OrderedField} (c₁ c₂ : Circle F) (p : Pt2 F) : F.carrier :=
  subF F (F.mul (twoF F)
           (F.add (F.mul (subF F c₂.cx c₁.cx) p.1)
                  (F.mul (subF F c₂.cy c₁.cy) p.2)))
         (radicalRHS c₁ c₂)

/-- Explicit radical center `R(c₁, c₂, c₃)` via Cramer's rule (valid when `centerDet ≠ 0`). -/
def radicalCenter {F : OrderedField} (c₁ c₂ c₃ : Circle F) : Pt2 F :=
  let a1 := F.mul (twoF F) (subF F c₂.cx c₁.cx)
  let b1 := F.mul (twoF F) (subF F c₂.cy c₁.cy)
  let k1 := radicalRHS c₁ c₂
  let a2 := F.mul (twoF F) (subF F c₃.cx c₁.cx)
  let b2 := F.mul (twoF F) (subF F c₃.cy c₁.cy)
  let k2 := radicalRHS c₁ c₃
  let invD := F.inv (subF F (F.mul a1 b2) (F.mul a2 b1))
  (F.mul invD (subF F (F.mul k1 b2) (F.mul k2 b1)),
   F.mul invD (subF F (F.mul a1 k2) (F.mul a2 k1)))

/-- Triple intersection predicate: three circles share at least one point in `F²`. -/
def HasTripleIntersection {F : OrderedField} (c₁ c₂ c₃ : Circle F) : Prop :=
  ∃ p : Pt2 F, OnCircle c₁ p ∧ OnCircle c₂ p ∧ OnCircle c₃ p

/-! ### Section 4: Cyclographic Lorentzian Geometry, Similarities, and Regularity -/

/-- Cyclographic Minkowski `ℝ^{2,1}` squared Lorentzian norm of the difference `c₁ - c₂`:
    `‖v₁ - v₂‖² - (r₁ - r₂)²`. -/
def cyclographicNormSq {F : OrderedField} (c₁ c₂ : Circle F) : F.carrier :=
  subF F (distSq F c₁.center c₂.center) (sqF F (subF F c₁.rad c₂.rad))

/-- Euclidean similarity transformation `v ↦ λ · M v + t`, `r ↦ λ · r` with `Mᵀ M = I` and `λ > 0`. -/
structure PlaneSimilarity (F : OrderedField) where
  m00 : F.carrier
  m01 : F.carrier
  m10 : F.carrier
  m11 : F.carrier
  tx : F.carrier
  ty : F.carrier
  scale : F.carrier
  scale_pos : F.lt F.zero scale
  col0_norm : F.add (sqF F m00) (sqF F m10) = F.one
  col1_norm : F.add (sqF F m01) (sqF F m11) = F.one
  cols_orth : F.add (F.mul m00 m01) (F.mul m10 m11) = F.zero

/-- Action of a plane similarity on a point `p ∈ F²`. -/
def PlaneSimilarity.actPt {F : OrderedField} (S : PlaneSimilarity F) (p : Pt2 F) : Pt2 F :=
  (F.add (F.mul S.scale (F.add (F.mul S.m00 p.1) (F.mul S.m01 p.2))) S.tx,
   F.add (F.mul S.scale (F.add (F.mul S.m10 p.1) (F.mul S.m11 p.2))) S.ty)

/-- Action of a plane similarity on a circle `c ∈ C₁(F)`. -/
def PlaneSimilarity.actCircle {F : OrderedField} (S : PlaneSimilarity F) (c : Circle F) : Circle F where
  cx := (S.actPt c.center).1
  cy := (S.actPt c.center).2
  rad := F.mul S.scale c.rad
  rad_pos := F.mul_pos S.scale_pos c.rad_pos

/-- Regular `n`-circle configuration (lies in the codim-0 complement of pairwise tangency,
    coincidence, and triple-intersection walls). -/
def IsRegularConfig {F : OrderedField} {n : Nat} (C : Fin n → Circle F) : Prop :=
  (∀ i j : Fin n, i ≠ j → tanDisc (C i) (C j) ≠ F.zero) ∧
  (∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k → ¬ HasTripleIntersection (C i) (C j) (C k))

/-- `ℓ^∞` proximity of two circles: `|Δcx| < ε`, `|Δcy| < ε`, `|Δrad| < ε`. -/
def CircleNear {F : OrderedField} (eps : F.carrier) (c c' : Circle F) : Prop :=
  F.lt (F.neg eps) (subF F c'.cx c.cx) ∧ F.lt (subF F c'.cx c.cx) eps ∧
  F.lt (F.neg eps) (subF F c'.cy c.cy) ∧ F.lt (subF F c'.cy c.cy) eps ∧
  F.lt (F.neg eps) (subF F c'.rad c.rad) ∧ F.lt (subF F c'.rad c.rad) eps

/-! ### Section 5: Laminar Nesting Forests & Concrete `ℚ` Realizations -/

/-- A pairwise-disjoint configuration of `n` labelled circles (no two circles intersect). -/
def IsPairwiseDisjoint {F : OrderedField} {n : Nat} (C : Fin n → Circle F) : Prop :=
  ∀ i j : Fin n, i ≠ j →
    HasRel2 (C i) (C j) .extDisj ∨
    HasRel2 (C i) (C j) .nested12 ∨
    HasRel2 (C i) (C j) .nested21

/-- Laminar rooted-forest axioms on a binary nesting relation `nest : Fin n → Fin n → Prop`
    (`nest i j` means circle `j` is strictly inside circle `i`):
    irreflexive, transitive, and comparable ancestors. -/
def IsLaminarForest {n : Nat} (nest : Fin n → Fin n → Prop) : Prop :=
  (∀ i, ¬ nest i i) ∧
  (∀ i j k, nest i j → nest j k → nest i k) ∧
  (∀ i j k, nest i k → nest j k → i ≠ j → nest i j ∨ nest j i)

/-- Standard ordered field structure on `Rat`. -/
def ratOF : OrderedField where
  carrier := Rat
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  inv := Rat.inv
  lt := (· < ·)
  add_assoc := Rat.add_assoc
  zero_add := Rat.zero_add
  add_comm := Rat.add_comm
  add_left_neg := Rat.neg_add_cancel
  mul_assoc := Rat.mul_assoc
  one_mul := Rat.one_mul
  mul_comm := Rat.mul_comm
  left_distrib := Rat.mul_add
  one_ne_zero := by decide
  mul_inv_cancel := fun h => Rat.mul_inv_cancel _ h
  lt_irrefl := fun a => Rat.lt_irrefl (a := a)
  lt_trans := fun {a b c} h1 h2 =>
    if hac : a < c then hac
    else
      let hle : a ≤ c := Rat.le_trans (Rat.le_of_lt h1) (Rat.le_of_lt h2)
      let heq : a = c := Rat.le_antisymm hle (Rat.not_lt.mp hac)
      let hba : b ≤ a := heq ▸ Rat.le_of_lt h2
      let hab : a = b := Rat.le_antisymm (Rat.le_of_lt h1) hba
      False.elim (Rat.lt_irrefl (a := a) (hab ▸ h1))
  lt_trichotomy := fun a b =>
    if h1 : a < b then Or.inl h1
    else if h2 : b < a then Or.inr (Or.inr h2)
    else Or.inr (Or.inl (Rat.le_antisymm (Rat.not_lt.mp h2) (Rat.not_lt.mp h1)))
  add_lt_add_left := fun h c => by
    rw [Rat.add_comm c, Rat.add_comm c]
    exact Rat.add_lt_add_right.mpr h
  mul_pos := fun ha hb => Rat.mul_pos ha hb
  zero_lt_one := by decide

/-- Boolean laminar forest on `Fin 3` (used for exact enumeration of the 16 nesting forests). -/
def IsBoolLaminar3 (f : Fin 3 → Fin 3 → Bool) : Prop :=
  (∀ i, f i i = false) ∧
  (∀ i j k, f i j = true → f j k = true → f i k = true) ∧
  (∀ i j k, f i k = true → f j k = true → i ≠ j → f i j = true ∨ f j i = true)

/-! ### Section 6: Four Pillars and Main Theorem -/

/-- Pillar 1: Exact pairwise intersection bounds, uniqueness of external and internal tangency
    points, and exact 8-stratum partition of `C₂(F)` matching the tangency discriminant. -/
def Pillar1PairwiseTangencyAndC2Partition : Prop :=
  ∀ (F : OrderedField) (c₁ c₂ : Circle F),
    (∀ p : Pt2 F, OnCircle c₁ p → OnCircle c₂ p →
      leF F (sqF F (subF F c₁.rad c₂.rad)) (distSq F c₁.center c₂.center) ∧
      leF F (distSq F c₁.center c₂.center) (sqF F (F.add c₁.rad c₂.rad))) ∧
    (HasRel2 c₁ c₂ .extTan →
      OnCircle c₁ (extTanPt c₁ c₂) ∧ OnCircle c₂ (extTanPt c₁ c₂) ∧
      ∀ p : Pt2 F, OnCircle c₁ p → OnCircle c₂ p → p = extTanPt c₁ c₂) ∧
    ((HasRel2 c₁ c₂ .intTan12 ∨ HasRel2 c₁ c₂ .intTan21) →
      OnCircle c₁ (intTanPt c₁ c₂) ∧ OnCircle c₂ (intTanPt c₁ c₂) ∧
      ∀ p : Pt2 F, OnCircle c₁ p → OnCircle c₂ p → p = intTanPt c₁ c₂) ∧
    (∃ r : Rel2, HasRel2 c₁ c₂ r ∧ ∀ r' : Rel2, HasRel2 c₁ c₂ r' → r' = r) ∧
    ((tanDisc c₁ c₂ ≠ F.zero) ↔
      (HasRel2 c₁ c₂ .extDisj ∨ HasRel2 c₁ c₂ .transverse ∨
       HasRel2 c₁ c₂ .nested12 ∨ HasRel2 c₁ c₂ .nested21))

/-- Pillar 2: Radical axis identity, equal power at the radical center, and exact codimension-1
    triple-intersection characterization for any three circles with non-collinear centers. -/
def Pillar2RadicalCenterAndTripleLocus : Prop :=
  ∀ (F : OrderedField) (c₁ c₂ c₃ : Circle F),
    (∀ p : Pt2 F, subF F (circlePower c₁ p) (circlePower c₂ p) = radicalAxisFun c₁ c₂ p) ∧
    (centerDet c₁ c₂ c₃ ≠ F.zero →
      let R := radicalCenter c₁ c₂ c₃
      circlePower c₁ R = circlePower c₂ R ∧
      circlePower c₁ R = circlePower c₃ R ∧
      (HasTripleIntersection c₁ c₂ c₃ ↔ circlePower c₁ R = F.zero) ∧
      (∀ p : Pt2 F, OnCircle c₁ p → OnCircle c₂ p → OnCircle c₃ p → p = R))

/-- Pillar 3: Similarity invariance, cyclographic Minkowski light-cone characterization of
    oriented tangency, and open-ball local constancy of pairwise strata on regular configurations. -/
def Pillar3SymmetryCyclographicAndStability : Prop :=
  (∀ (F : OrderedField) (S : PlaneSimilarity F) (c₁ c₂ c₃ : Circle F),
    (∀ r : Rel2, HasRel2 (S.actCircle c₁) (S.actCircle c₂) r ↔ HasRel2 c₁ c₂ r) ∧
    (HasTripleIntersection c₁ c₂ c₃ →
      HasTripleIntersection (S.actCircle c₁) (S.actCircle c₂) (S.actCircle c₃))) ∧
  (∀ (F : OrderedField) (c₁ c₂ : Circle F),
    cyclographicNormSq c₁ c₂ = F.zero ↔
      (HasRel2 c₁ c₂ .intTan12 ∨ HasRel2 c₁ c₂ .intTan21 ∨ HasRel2 c₁ c₂ .coinc)) ∧
  (∀ (F : OrderedField) (n : Nat) (C : Fin n → Circle F),
    IsRegularConfig C →
    ∃ eps : F.carrier, F.lt F.zero eps ∧
      ∀ C' : Fin n → Circle F,
        (∀ i : Fin n, CircleNear eps (C i) (C' i)) →
        ∀ (i j : Fin n) (r : Rel2), i ≠ j → HasRel2 (C i) (C j) r → HasRel2 (C' i) (C' j) r)

/-- Pillar 4: Laminar rooted-forest theorem for pairwise-disjoint configurations in `C_n(F)`,
    exact realization of all 8 strata of `C₂(ℚ)` (codim counts `(4, 3, 0, 1)`), exact
    enumeration & realization of all 16 laminar nesting forests in `C₃(ℚ)`, and concrete
    codim-1 triple-intersection wall crossing in `C₃(ℚ)`. -/
def Pillar4ExactEnumerationAndWallCrossing : Prop :=
  (∀ (F : OrderedField) (n : Nat) (C : Fin n → Circle F),
    IsPairwiseDisjoint C →
    IsLaminarForest (fun i j => HasRel2 (C i) (C j) .nested12)) ∧
  (∀ r : Rel2, ∃ c₁ c₂ : Circle ratOF, HasRel2 c₁ c₂ r) ∧
  (let allRel2 : List Rel2 :=
      [.extDisj, .transverse, .nested12, .nested21, .extTan, .intTan12, .intTan21, .coinc];
    (∀ r : Rel2, r ∈ allRel2) ∧
    (allRel2.filter (fun r => r.codim == 0)).length = 4 ∧
    (allRel2.filter (fun r => r.codim == 1)).length = 3 ∧
    (allRel2.filter (fun r => r.codim == 2)).length = 0 ∧
    (allRel2.filter (fun r => r.codim == 3)).length = 1) ∧
  (∃ (F16 : Fin 16 → (Fin 3 → Fin 3 → Bool)),
    (∀ a b : Fin 16, (∀ i j, F16 a i j = F16 b i j) → a = b) ∧
    (∀ a : Fin 16, IsBoolLaminar3 (F16 a)) ∧
    (∀ f : Fin 3 → Fin 3 → Bool, IsBoolLaminar3 f → ∃ a : Fin 16, ∀ i j, f i j = F16 a i j) ∧
    (∀ a : Fin 16, ∃ C : Fin 3 → Circle ratOF,
      IsPairwiseDisjoint C ∧
      ∀ i j : Fin 3, HasRel2 (C i) (C j) .nested12 ↔ F16 a i j = true)) ∧
  (∃ (c₁ c₂ c₃ c₃Neg c₃Pos : Circle ratOF),
    centerDet c₁ c₂ c₃ ≠ ratOF.zero ∧
    HasRel2 c₁ c₂ .transverse ∧ HasRel2 c₁ c₃ .transverse ∧ HasRel2 c₂ c₃ .transverse ∧
    HasTripleIntersection c₁ c₂ c₃ ∧
    HasRel2 c₁ c₃Neg .transverse ∧ HasRel2 c₂ c₃Neg .transverse ∧
    ratOF.lt (circlePower c₁ (radicalCenter c₁ c₂ c₃Neg)) ratOF.zero ∧
    ¬ HasTripleIntersection c₁ c₂ c₃Neg ∧
    HasRel2 c₁ c₃Pos .transverse ∧ HasRel2 c₂ c₃Pos .transverse ∧
    ratOF.lt ratOF.zero (circlePower c₁ (radicalCenter c₁ c₂ c₃Pos)) ∧
    ¬ HasTripleIntersection c₁ c₂ c₃Pos)


/-- Local openness in a parameter space with a specified family of open sets. -/
def LocOpen (T : Type) (U : (T → Prop) → Prop) (P : T → Prop) : Prop :=
  ∀ t, P t → ∃ V, U V ∧ V t ∧ ∀ u, V u → P u

/-- No nontrivial clopen subsets. No choice of coordinates on the parameter
space is required, so the same proof covers intervals and connected spaces. -/
def ConnectedDomain (T : Type) (U : (T → Prop) → Prop) : Prop :=
  ∀ P, LocOpen T U P → LocOpen T U (fun t => ¬ P t) → ∀ t u, P t → P u

/-- Continuity in the product of the coordinate topologies. -/
def ContinuousFamily (F : OrderedField) (n : Nat) (T : Type)
    (U : (T → Prop) → Prop) (C : T → Fin n → Circle F) : Prop :=
  ∀ t ε, F.lt F.zero ε → ∃ V, U V ∧ V t ∧
    ∀ u, V u → ∀ i, CircleNear ε (C t i) (C u i)

/-- A combinatorial invariant of components of the regular configuration space. -/
def ConnectedLabels : Prop :=
  ∀ (F : OrderedField) (n : Nat) (T : Type) (U : (T → Prop) → Prop)
    (C : T → Fin n → Circle F),
    ConnectedDomain T U → ContinuousFamily F n T U C →
    (∀ t, IsRegularConfig (C t)) →
    ∀ t u i j r, i ≠ j → HasRel2 (C t i) (C t j) r → HasRel2 (C u i) (C u j) r

theorem main :
    ConnectedLabels ∧
    Pillar1PairwiseTangencyAndC2Partition ∧
    Pillar2RadicalCenterAndTripleLocus ∧
    Pillar3SymmetryCyclographicAndStability ∧
    Pillar4ExactEnumerationAndWallCrossing := by
  sorry

end OMA.S_mo_292671
