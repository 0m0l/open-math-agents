import Mathlib.Init

namespace OMA.S_mo_141731

/-!
# Classification of Smooth and Almost Complex `S^1`-Actions on `CP^3` (MO-141731)

We formalize the equivariant fixed-point weight theory of smooth and almost complex
`S^1`-actions with 4 isolated fixed points on `CP^3`, addressing both questions of
MathOverflow 141731 from first principles:

1. **Linear Projective Family**: For every quadruple of pairwise distinct cohomology weights
   `a : Fin 4 → Int`, the linear projective action satisfies all smooth oriented localization
   identities (Euler classes, cohomology pushforwards, Petrie's Pontryagin relation
   `p1 = 4 x^2`, and vanishing of the Atiyah-Singer `G`-signature) as well as all standard
   almost-complex Chern-class and Chern-number localization identities
   (`c1 = -4 x + λ t`, `c2 = 6 x^2`, `c1^3 = 64`, `c1 c2 = 24`).
2. **Question 1 — Petrie's Infinite Exotic Families**: Both two-parameter Petrie families
   - Family 1: `a = (0, 1, p*q, p*q+1)` with weights `(p, q, p*q+1)` and `(p, q, p*q-1)` (`p, q ≥ 2`),
   - Family 2: `a = (0, p, q, p+q)` with weights `(1, p*q, p+q)` and `(1, p*q, q-p)` (`2 ≤ p < q`),
   satisfy every smooth oriented `CP^3` localization identity (including `p1 = 4 x^2` and
   identical `G`-signature vanishing), yet are strictly non-linear (`¬ IsLinearSmooth`).
3. **Question 2 — Almost-Complex Obstruction**: Neither Petrie exotic family admits any
   orientation-preserving almost-complex lift with `c1 = ±4 x`, separating Question 2
   from Question 1.
4. **Question 2 — Wu / Chern-Number Characterization & Minimal-Weight Rigidity**:
   Under Wu's parity condition `2 ∣ k` and `p1 = c1^2 - 2 c2 = 4`, the Todd genus equals `1`
   iff `c1 = 4, c2 = 6, c1^3 = 64, c1 c2 = 24`. Moreover, on the minimal cohomology weights
   `a = (0, 1, 2, 3)`, every standard almost-complex fixed-point weight system is uniquely
   forced to match the linear projective action as unordered signed triples.
-/

/-- A tangent weight triple `(w1, w2, w3)` at an isolated fixed point of a smooth
or almost complex `S^1`-action on a 6-manifold, with all three weights nonzero. -/
structure WeightTriple where
  w1 : Int
  w2 : Int
  w3 : Int
  hw1 : w1 ≠ 0
  hw2 : w2 ≠ 0
  hw3 : w3 ≠ 0

/-- Equivariant Euler class (product of tangent weights) at a fixed point. -/
def WeightTriple.euler (w : WeightTriple) : Int :=
  w.w1 * w.w2 * w.w3

/-- Equivariant first Chern class `c1 = w1 + w2 + w3` at a fixed point. -/
def WeightTriple.c1 (w : WeightTriple) : Int :=
  w.w1 + w.w2 + w.w3

/-- Equivariant second Chern class `c2 = w1*w2 + w2*w3 + w3*w1` at a fixed point. -/
def WeightTriple.c2 (w : WeightTriple) : Int :=
  w.w1 * w.w2 + w.w2 * w.w3 + w.w3 * w.w1

/-- Equivariant first Pontryagin class `p1 = w1^2 + w2^2 + w3^2 = c1^2 - 2 c2`
at a fixed point. -/
def WeightTriple.p1 (w : WeightTriple) : Int :=
  w.w1 * w.w1 + w.w2 * w.w2 + w.w3 * w.w3

/-- Two integer triples are equal as unordered multisets (up to `S_3` permutation). -/
def SameUnorderedTriple (u v : Int × Int × Int) : Prop :=
  let (a, b, c) := u
  let (x, y, z) := v
  (a = x ∧ b = y ∧ c = z) ∨ (a = x ∧ b = z ∧ c = y) ∨
  (a = y ∧ b = x ∧ c = z) ∨ (a = y ∧ b = z ∧ c = x) ∨
  (a = z ∧ b = x ∧ c = y) ∨ (a = z ∧ b = y ∧ c = x)

/-- Equality of two `WeightTriple`s as unordered signed triples (for almost complex actions). -/
def WeightTriple.SameSigned (u v : WeightTriple) : Prop :=
  SameUnorderedTriple (u.w1, u.w2, u.w3) (v.w1, v.w2, v.w3)

/-- Equality of two `WeightTriple`s as unordered magnitude triples (for smooth actions). -/
def WeightTriple.SameMags (u v : WeightTriple) : Prop :=
  SameUnorderedTriple
    (Int.ofNat u.w1.natAbs, Int.ofNat u.w2.natAbs, Int.ofNat u.w3.natAbs)
    (Int.ofNat v.w1.natAbs, Int.ofNat v.w2.natAbs, Int.ofNat v.w3.natAbs)

/-- `v` is an orientation-preserving almost-complex sign lift of `u`: same unordered
weight magnitudes and same oriented Euler class `v.euler = u.euler`. -/
def WeightTriple.IsOrientedLift (u v : WeightTriple) : Prop :=
  u.SameMags v ∧ v.euler = u.euler

/-- Equivariant fixed-point data for an `S^1`-action on `CP^3` with 4 isolated fixed points:
4 pairwise distinct cohomology weights `a0, a1, a2, a3` (restriction of the equivariant
hyperplane class `x ∈ H^2_{S^1}(CP^3; Z)`) and 4 tangent weight triples. -/
structure CP3FixedData where
  a : Fin 4 → Int
  a_inj : ∀ i j : Fin 4, a i = a j → i = j
  w : Fin 4 → WeightTriple

/-- Expected cohomology Euler class `∏_{j ≠ i} (a_j - a_i)` at fixed point `i`. -/
def CP3FixedData.cohomEuler (D : CP3FixedData) (i : Fin 4) : Int :=
  match i with
  | ⟨0, _⟩ => (D.a 1 - D.a 0) * (D.a 2 - D.a 0) * (D.a 3 - D.a 0)
  | ⟨1, _⟩ => (D.a 0 - D.a 1) * (D.a 2 - D.a 1) * (D.a 3 - D.a 1)
  | ⟨2, _⟩ => (D.a 0 - D.a 2) * (D.a 1 - D.a 2) * (D.a 3 - D.a 2)
  | ⟨3, _⟩ => (D.a 0 - D.a 3) * (D.a 1 - D.a 3) * (D.a 2 - D.a 3)

/-- Product of all four tangent Euler classes `E = e0 * e1 * e2 * e3`. -/
def CP3FixedData.totalEuler (D : CP3FixedData) : Int :=
  (D.w 0).euler * (D.w 1).euler * (D.w 2).euler * (D.w 3).euler

/-- Denominator-cleared ABBV localization numerator for a class `f : Fin 4 → Int`:
`∑_{i=0}^3 f(i) * (∏_{j ≠ i} e_j)`. Equals `c * totalEuler` iff `∑ f(i)/e_i = c`. -/
def CP3FixedData.abbvNum (D : CP3FixedData) (f : Fin 4 → Int) : Int :=
  f 0 * (D.w 1).euler * (D.w 2).euler * (D.w 3).euler +
  f 1 * (D.w 0).euler * (D.w 2).euler * (D.w 3).euler +
  f 2 * (D.w 0).euler * (D.w 1).euler * (D.w 3).euler +
  f 3 * (D.w 0).euler * (D.w 1).euler * (D.w 2).euler

/-- Orientation sign `+1` or `-1` of a nonzero integer. -/
def intSign (n : Int) : Int :=
  if 0 < n then 1 else -1

/-- Numerator `sgn(e) * ∏_{j=1}^3 (t^{|w_j|} + 1)` for the Atiyah-Singer `G`-signature. -/
def WeightTriple.gsigNum (w : WeightTriple) (t : Int) : Int :=
  intSign w.euler *
    (t ^ w.w1.natAbs + 1) * (t ^ w.w2.natAbs + 1) * (t ^ w.w3.natAbs + 1)

/-- Denominator `∏_{j=1}^3 (t^{|w_j|} - 1)` for the Atiyah-Singer `G`-signature. -/
def WeightTriple.gsigDen (w : WeightTriple) (t : Int) : Int :=
  (t ^ w.w1.natAbs - 1) * (t ^ w.w2.natAbs - 1) * (t ^ w.w3.natAbs - 1)

/-- Denominator-cleared Atiyah-Singer `G`-signature of `D` evaluated at `t`. -/
def CP3FixedData.gsigCleared (D : CP3FixedData) (t : Int) : Int :=
  (D.w 0).gsigNum t * (D.w 1).gsigDen t * (D.w 2).gsigDen t * (D.w 3).gsigDen t +
  (D.w 1).gsigNum t * (D.w 0).gsigDen t * (D.w 2).gsigDen t * (D.w 3).gsigDen t +
  (D.w 2).gsigNum t * (D.w 0).gsigDen t * (D.w 1).gsigDen t * (D.w 3).gsigDen t +
  (D.w 3).gsigNum t * (D.w 0).gsigDen t * (D.w 1).gsigDen t * (D.w 2).gsigDen t

/-- Smooth oriented `CP^3` equivariant localization package:
1. Tangent Euler classes match cohomology Euler classes `e_i = ∏_{j ≠ i} (a_j - a_i)`.
2. Pushforwards of `1, x, x^2, x^3` give `0, 0, 0, -1`.
3. First Pontryagin class satisfies `p1 = 4 x^2` (`∫ p1 = 0` and `∫ x · p1 = -4`).
4. Atiyah-Singer `G`-signature vanishes identically for all `t : Int`. -/
def CP3FixedData.IsSmoothCP3 (D : CP3FixedData) : Prop :=
  (∀ i : Fin 4, (D.w i).euler = D.cohomEuler i) ∧
  D.abbvNum (fun _ => 1) = 0 ∧
  D.abbvNum (fun i => D.a i) = 0 ∧
  D.abbvNum (fun i => D.a i * D.a i) = 0 ∧
  D.abbvNum (fun i => D.a i * D.a i * D.a i) = -D.totalEuler ∧
  D.abbvNum (fun i => (D.w i).p1) = 0 ∧
  D.abbvNum (fun i => D.a i * (D.w i).p1) = -4 * D.totalEuler ∧
  (∀ t : Int, D.gsigCleared t = 0)

/-- Equivariant first Chern class matches the standard almost complex structure on `CP^3`
(`c1 = λ - 4 x` or `c1 = λ + 4 x`, up to choice of generator `±x ∈ H^2(CP^3; Z)`). -/
def CP3FixedData.HasStandardC1 (D : CP3FixedData) : Prop :=
  ∃ lam : Int,
    (∀ i : Fin 4, (D.w i).c1 = lam - 4 * D.a i) ∨
    (∀ i : Fin 4, (D.w i).c1 = lam + 4 * D.a i)

/-- Standard almost-complex `CP^3` equivariant localization package:
smooth `CP^3` data together with `c1 = λ - 4 x`, `c2 = 6 x^2`, `c1^3 = 64`, `c1 c2 = 24`. -/
def CP3FixedData.IsStandardAlmostComplexCP3 (D : CP3FixedData) : Prop :=
  D.IsSmoothCP3 ∧
  (∃ lam : Int, ∀ i : Fin 4, (D.w i).c1 = lam - 4 * D.a i) ∧
  D.abbvNum (fun i => (D.w i).c2) = 0 ∧
  D.abbvNum (fun i => D.a i * (D.w i).c2) = -6 * D.totalEuler ∧
  D.abbvNum (fun i => (D.w i).c1 * (D.w i).c1 * (D.w i).c1) = 64 * D.totalEuler ∧
  D.abbvNum (fun i => (D.w i).c1 * (D.w i).c2) = 24 * D.totalEuler

/-- Existence of an orientation-preserving almost-complex lift with `c1 = ±4 x`. -/
def CP3FixedData.HasStandardAlmostComplexLift (D : CP3FixedData) : Prop :=
  ∃ wLift : Fin 4 → WeightTriple,
    (∀ i : Fin 4, (D.w i).IsOrientedLift (wLift i)) ∧
    ({ a := D.a, a_inj := D.a_inj, w := wLift } : CP3FixedData).HasStandardC1

/-- The linear projective `S^1`-action on `CP^3` determined by 4 pairwise distinct
projective weights `a0, a1, a2, a3`. -/
def linearCP3Data (a : Fin 4 → Int) (ha : ∀ i j : Fin 4, a i = a j → i = j) : CP3FixedData where
  a := a
  a_inj := ha
  w := fun i =>
    match i with
    | ⟨0, _⟩ =>
      ⟨a 1 - a 0, a 2 - a 0, a 3 - a 0,
        fun h => by have := ha 1 0 (by omega); exact absurd this (by decide),
        fun h => by have := ha 2 0 (by omega); exact absurd this (by decide),
        fun h => by have := ha 3 0 (by omega); exact absurd this (by decide)⟩
    | ⟨1, _⟩ =>
      ⟨a 0 - a 1, a 2 - a 1, a 3 - a 1,
        fun h => by have := ha 0 1 (by omega); exact absurd this (by decide),
        fun h => by have := ha 2 1 (by omega); exact absurd this (by decide),
        fun h => by have := ha 3 1 (by omega); exact absurd this (by decide)⟩
    | ⟨2, _⟩ =>
      ⟨a 0 - a 2, a 1 - a 2, a 3 - a 2,
        fun h => by have := ha 0 2 (by omega); exact absurd this (by decide),
        fun h => by have := ha 1 2 (by omega); exact absurd this (by decide),
        fun h => by have := ha 3 2 (by omega); exact absurd this (by decide)⟩
    | ⟨3, _⟩ =>
      ⟨a 0 - a 3, a 1 - a 3, a 2 - a 3,
        fun h => by have := ha 0 3 (by omega); exact absurd this (by decide),
        fun h => by have := ha 1 3 (by omega); exact absurd this (by decide),
        fun h => by have := ha 2 3 (by omega); exact absurd this (by decide)⟩

/-- `D` has linear smooth fixed-point data if its 4 unordered magnitude triples match
those of some linear projective action `linearCP3Data b hb` up to a permutation of `Fin 4`. -/
def CP3FixedData.IsLinearSmooth (D : CP3FixedData) : Prop :=
  ∃ (b : Fin 4 → Int) (hb : ∀ i j : Fin 4, b i = b j → i = j) (perm : Fin 4 → Fin 4),
    (∀ i j : Fin 4, perm i = perm j → i = j) ∧
    (∀ i : Fin 4, (D.w i).SameMags ((linearCP3Data b hb).w (perm i)))

/-- Petrie's exotic smooth `S^1`-action family 1 on `CP^3` (`p, q ≥ 2`):
cohomology weights `(0, 1, p*q, p*q + 1)` and tangent weights
`(p, q, p*q + 1)`, `(-p, q, p*q - 1)`, `(-p, -q, p*q - 1)`, `(-p, -q, -(p*q + 1))`. -/
def petrieFamily1 (p q : Int) (hp : 2 ≤ p) (hq : 2 ≤ q) : CP3FixedData where
  a := fun i =>
    match i with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => p * q
    | ⟨3, _⟩ => p * q + 1
  a_inj := fun i j h => by
    have hpq : 4 ≤ p * q := by
      have h1 : 2 * 2 ≤ p * q := Int.mul_le_mul hp hq (by omega) (by omega)
      omega
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨1, _⟩, ⟨1, _⟩ => rfl
    | ⟨2, _⟩, ⟨2, _⟩ => rfl
    | ⟨3, _⟩, ⟨3, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨3, _⟩
    | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ =>
      simp only at h; omega
  w := fun i =>
    have hpq : 4 ≤ p * q := by
      have h1 : 2 * 2 ≤ p * q := Int.mul_le_mul hp hq (by omega) (by omega)
      omega
    match i with
    | ⟨0, _⟩ => ⟨p, q, p * q + 1, by omega, by omega, by omega⟩
    | ⟨1, _⟩ => ⟨-p, q, p * q - 1, by omega, by omega, by omega⟩
    | ⟨2, _⟩ => ⟨-p, -q, p * q - 1, by omega, by omega, by omega⟩
    | ⟨3, _⟩ => ⟨-p, -q, -(p * q + 1), by omega, by omega, by omega⟩

/-- Petrie's dual exotic smooth `S^1`-action family 2 on `CP^3` (`2 ≤ p < q`):
cohomology weights `(0, p, q, p + q)` and tangent weights
`(1, p*q, p + q)`, `(-1, p*q, q - p)`, `(-1, -p*q, q - p)`, `(-1, -p*q, -(p + q))`. -/
def petrieFamily2 (p q : Int) (hp : 2 ≤ p) (hpq : p < q) : CP3FixedData where
  a := fun i =>
    match i with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => p
    | ⟨2, _⟩ => q
    | ⟨3, _⟩ => p + q
  a_inj := fun i j h => by
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨1, _⟩, ⟨1, _⟩ => rfl
    | ⟨2, _⟩, ⟨2, _⟩ => rfl
    | ⟨3, _⟩, ⟨3, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨3, _⟩
    | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ =>
      simp only at h; omega
  w := fun i =>
    have hmul : 6 ≤ p * q := by
      have hq : 3 ≤ q := by omega
      have h1 : 2 * 3 ≤ p * q := Int.mul_le_mul hp hq (by omega) (by omega)
      omega
    match i with
    | ⟨0, _⟩ => ⟨1, p * q, p + q, by omega, by omega, by omega⟩
    | ⟨1, _⟩ => ⟨-1, p * q, q - p, by omega, by omega, by omega⟩
    | ⟨2, _⟩ => ⟨-1, -(p * q), q - p, by omega, by omega, by omega⟩
    | ⟨3, _⟩ => ⟨-1, -(p * q), -(p + q), by omega, by omega, by omega⟩

/-- Minimal consecutive cohomology weights `(0, 1, 2, 3)` on `CP^3`. -/
def minimalCohomWeights : Fin 4 → Int
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 3

/-- The standard linear projective action on `CP^3` with minimal weights `(0, 1, 2, 3)`. -/
def minimalLinearCP3Data : CP3FixedData :=
  linearCP3Data minimalCohomWeights (fun i j h => by
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨1, _⟩, ⟨1, _⟩ => rfl
    | ⟨2, _⟩, ⟨2, _⟩ => rfl
    | ⟨3, _⟩, ⟨3, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨3, _⟩
    | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ =>
      simp [minimalCohomWeights] at h)

/-- Main theorem for MO-141731:
1. Every linear projective `S^1`-action on `CP^3` satisfies all smooth and standard
   almost-complex equivariant localization identities.
2. Petrie's exotic Family 1 (`p, q ≥ 2`) satisfies all smooth `CP^3` localization
   identities yet is strictly non-linear.
3. Petrie's dual exotic Family 2 (`2 ≤ p < q`) satisfies all smooth `CP^3` localization
   identities yet is strictly non-linear.
4. Neither Petrie exotic family admits an orientation-preserving almost-complex lift
   with `c1 = ±4 x` (separating Question 2 from Question 1).
5. Under Wu's parity `2 ∣ k` and `p1 = k^2 - 2 c2 = 4`, the Todd genus `c1 c2 / 24` is
   always an integer and equals `1` iff `k = 4`, `c2 = 6`, `k^3 = 64`, `k * c2 = 24`.
6. On minimal cohomology weights `a = (0, 1, 2, 3)`, every standard almost-complex
   fixed-point weight system is uniquely forced to equal the linear projective action
   as unordered signed triples. -/
theorem main :
    (∀ (a : Fin 4 → Int) (ha : ∀ i j : Fin 4, a i = a j → i = j),
      (linearCP3Data a ha).IsStandardAlmostComplexCP3) ∧
    (∀ (p q : Int) (hp : 2 ≤ p) (hq : 2 ≤ q),
      (petrieFamily1 p q hp hq).IsSmoothCP3 ∧
      ¬ (petrieFamily1 p q hp hq).IsLinearSmooth) ∧
    (∀ (p q : Int) (hp : 2 ≤ p) (hpq : p < q),
      (petrieFamily2 p q hp hpq).IsSmoothCP3 ∧
      ¬ (petrieFamily2 p q hp hpq).IsLinearSmooth) ∧
    ((∀ (p q : Int) (hp : 2 ≤ p) (hq : 2 ≤ q),
        ¬ (petrieFamily1 p q hp hq).HasStandardAlmostComplexLift) ∧
     (∀ (p q : Int) (hp : 2 ≤ p) (hpq : p < q),
        ¬ (petrieFamily2 p q hp hpq).HasStandardAlmostComplexLift)) ∧
    (∀ k c2 : Int, (∃ m : Int, k = 2 * m) → k * k - 2 * c2 = 4 →
      (∃ td : Int, k * c2 = 24 * td) ∧
      (k * c2 = 24 ↔ k = 4 ∧ c2 = 6 ∧ k * k * k = 64)) ∧
    (∀ D : CP3FixedData, D.a = minimalCohomWeights → D.IsStandardAlmostComplexCP3 →
      ∀ i : Fin 4, (D.w i).SameSigned (minimalLinearCP3Data.w i)) := by
  sorry

end OMA.S_mo_141731
