import Mathlib

/-!
# Complexified Exceptional Jordan Algebra, Cartan Cubic/Quartic Cones, and Freudenthal Space

Source: https://mathoverflow.net/questions/273389
This formalization captures the exact algebraic models discussed in the question body and Robert
Bryant's two comments for the two compact exceptional Hermitian symmetric spaces
`E_6 / (U(1) Spin(10))` (complex dimension 16 in `CP^26`) and `E_7 / (U(1) E_6)` (complex
dimension 27 in `CP^55`):
1. Complexified octonions `OctC` (complex dimension 8) via Cayley-Dickson doubling of complex
   quaternions: complex-bilinear composition norm, alternativity, non-associativity, and existence
   of a nonzero isotropic (null) vector.
2. The complex exceptional Jordan algebra `J3OC = h_3(O_C)` (complex dimension 27): commutative
   unital Jordan product, Cartan cubic form `jDet`, quadratic adjoint (Freudenthal sharp map)
   `jSharp` as the exact gradient of `jDet` via its algebraic Taylor expansion, Euler identity
   `3 * jDet A = jTraceMul (jSharp A) A`, adjoint identities `(A#)# = jDet A • A` and
   `jDet (A#) = (jDet A)^2`.
3. The rank-1 cone `{A ∈ J3OC | jSharp A = 0}`: every point has `jDet A = 0`, and its open locus
   `A.1.1 ≠ 0` is in explicit polynomial bijection with `C^× × OctC × OctC` (complex dimension 17,
   projectivizing to a 16-dimensional chart in `CP^26`).
4. The Freudenthal vector space `Freud = C × C × J3OC × J3OC` (complex dimension 56) with its
   nondegenerate alternating form `fSymp`, Cartan-Freudenthal quartic form `fQuartic`, exact
   directional derivative `fDQ`, and the injective polynomial map
   `freudCone (α, A) = (α, α⁻¹^2 * jDet A, A, α⁻¹ • jSharp A)` from `C^× × J3OC` (dimension 28,
   projectivizing to a 27-dimensional chart in `CP^55`) into `{u | fQuartic u = 0 ∧ ∀ v, fDQ u v = 0}`.
5. Honesty check on the second comment: the highest-weight point `u_0 = (1, 0, 0, 0)` lies on
   the singular cone `{fQuartic = 0 ∧ fDQ = 0}`, whereas the second directional derivative
   `d^2/dt^2|_{t=0} fQuartic (u_0 + t • (0, 1, 0, 0)) = 2 ≠ 0`; thus the 28-dimensional cone is
   cut out by the first partials (or the Freudenthal triple-system quadrics), not all second
   partials of `fQuartic`.

Not formalized here: Lie group actions of `E_6^C`, `E_7^C`, `Spin(10)`, and their maximal compact
subgroups, homogeneity of the projective orbits, and the invariant Kähler/Riemannian metrics.

Credit: @yhay81
-/

namespace OMA.S_mo_273389

/-- Complex quaternions modeled as `ℂ × ℂ × ℂ × ℂ` for clean polynomial algebra. -/
abbrev QuatC := ℂ × ℂ × ℂ × ℂ

/-- Complexified quaternion multiplication with basis relations `i^2 = j^2 = k^2 = ijk = -1`. -/
def qMul (a b : QuatC) : QuatC :=
  (a.1 * b.1 - a.2.1 * b.2.1 - a.2.2.1 * b.2.2.1 - a.2.2.2 * b.2.2.2,
   a.1 * b.2.1 + a.2.1 * b.1 + a.2.2.1 * b.2.2.2 - a.2.2.2 * b.2.2.1,
   a.1 * b.2.2.1 - a.2.1 * b.2.2.2 + a.2.2.1 * b.1 + a.2.2.2 * b.2.1,
   a.1 * b.2.2.2 + a.2.1 * b.2.2.1 - a.2.2.1 * b.2.1 + a.2.2.2 * b.1)

/-- Complex-linear quaternionic conjugation. -/
def qConj (a : QuatC) : QuatC := (a.1, -a.2.1, -a.2.2.1, -a.2.2.2)

/-- Complex-bilinear quaternion quadratic norm. -/
def qNormSq (a : QuatC) : ℂ := a.1 ^ 2 + a.2.1 ^ 2 + a.2.2.1 ^ 2 + a.2.2.2 ^ 2

/-- Complex-bilinear quaternion inner product. -/
def qDot (a b : QuatC) : ℂ := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2.1 * b.2.2.1 + a.2.2.2 * b.2.2.2

/-- Complexified octonions `𝕆_ℂ = ℍ_ℂ × ℍ_ℂ` via Cayley-Dickson doubling. -/
abbrev OctC := QuatC × QuatC

/-- Cayley-Dickson multiplication on `OctC`. -/
def octCMul (x y : OctC) : OctC :=
  (qMul x.1 y.1 - qMul (qConj y.2) x.2, qMul y.2 x.1 + qMul x.2 (qConj y.1))

/-- Complex-linear octonion conjugation on `OctC`. -/
def octCStar (x : OctC) : OctC := (qConj x.1, -x.2)

/-- Complex-bilinear quadratic norm on `OctC`. -/
def octCNormSq (x : OctC) : ℂ := qNormSq x.1 + qNormSq x.2

/-- Complex-bilinear inner product on `OctC`. -/
def octCDot (x y : OctC) : ℂ := qDot x.1 y.1 + qDot x.2 y.2

/-- Complex exceptional Jordan algebra `J₃(𝕆_ℂ)`. -/
abbrev J3OC := (ℂ × ℂ × ℂ) × (OctC × OctC × OctC)

/-- Multiplicative unit of `J₃(𝕆_ℂ)`. -/
def jOne : J3OC := ((1, 1, 1), (0, 0, 0))

/-- Trace on `J₃(𝕆_ℂ)`. -/
def jTrace (A : J3OC) : ℂ := A.1.1 + A.1.2.1 + A.1.2.2

/-- Bilinear trace pairing `tr(A ∘ B)` on `J₃(𝕆_ℂ)`. -/
def jTraceMul (A B : J3OC) : ℂ :=
  A.1.1 * B.1.1 + A.1.2.1 * B.1.2.1 + A.1.2.2 * B.1.2.2 +
    2 * octCDot A.2.1 B.2.1 + 2 * octCDot A.2.2.1 B.2.2.1 + 2 * octCDot A.2.2.2 B.2.2.2

/-- Jordan product `A ∘ B = (AB + BA) / 2` on `J₃(𝕆_ℂ)`. -/
noncomputable def jMul (A B : J3OC) : J3OC :=
  let (r1, r2, r3) := A.1
  let (s1, s2, s3) := B.1
  let (x1, x2, x3) := A.2
  let (y1, y2, y3) := B.2
  ((r1 * s1 + octCDot x3 y3 + octCDot x2 y2,
    r2 * s2 + octCDot x1 y1 + octCDot x3 y3,
    r3 * s3 + octCDot x2 y2 + octCDot x1 y1),
   (((r2 + r3) / 2) • y1 + ((s2 + s3) / 2) • x1 +
      ((1 : ℂ) / 2) • (octCMul (octCStar x3) (octCStar y2) + octCMul (octCStar y3) (octCStar x2)),
    ((r3 + r1) / 2) • y2 + ((s3 + s1) / 2) • x2 +
      ((1 : ℂ) / 2) • (octCMul (octCStar x1) (octCStar y3) + octCMul (octCStar y1) (octCStar x3)),
    ((r1 + r2) / 2) • y3 + ((s1 + s2) / 2) • x3 +
      ((1 : ℂ) / 2) • (octCMul (octCStar x2) (octCStar y1) + octCMul (octCStar y2) (octCStar x1))))

/-- Cartan's `E₆`-invariant cubic form (Freudenthal determinant) on `J₃(𝕆_ℂ)`. -/
def jDet (A : J3OC) : ℂ :=
  let (r1, r2, r3) := A.1
  let (x1, x2, x3) := A.2
  r1 * r2 * r3 - r1 * octCNormSq x1 - r2 * octCNormSq x2 - r3 * octCNormSq x3 +
    2 * octCDot x1 (octCMul (octCStar x3) (octCStar x2))

/-- Freudenthal quadratic adjoint `A#` (exact Jacobian gradient of `jDet`). -/
def jSharp (A : J3OC) : J3OC :=
  let (r1, r2, r3) := A.1
  let (x1, x2, x3) := A.2
  ((r2 * r3 - octCNormSq x1, r3 * r1 - octCNormSq x2, r1 * r2 - octCNormSq x3),
   (octCMul (octCStar x3) (octCStar x2) - r1 • x1,
    octCMul (octCStar x1) (octCStar x3) - r2 • x2,
    octCMul (octCStar x2) (octCStar x1) - r3 • x3))

/-- Symmetric bilinear Freudenthal cross product `A × B = (A + B)# - A# - B#`. -/
def jCross (A B : J3OC) : J3OC := jSharp (A + B) - jSharp A - jSharp B

/-- Parametrization of the affine chart `{A.1.1 ≠ 0}` of the rank-1 cone `{A# = 0}`. -/
noncomputable def e6Chart (p : ℂ × OctC × OctC) : J3OC :=
  let (r, x2, x3) := p
  ((r, r⁻¹ * octCNormSq x3, r⁻¹ * octCNormSq x2),
   (r⁻¹ • octCMul (octCStar x3) (octCStar x2), x2, x3))

/-- Freudenthal vector space `F = ℂ ⊕ ℂ ⊕ J₃(𝕆_ℂ) ⊕ J₃(𝕆_ℂ)` of complex dimension 56. -/
abbrev Freud := ℂ × ℂ × J3OC × J3OC

/-- Canonical `E₇`-invariant alternating bilinear form on `Freud`. -/
def fSymp (u v : Freud) : ℂ :=
  u.1 * v.2.1 - v.1 * u.2.1 + jTraceMul u.2.2.1 v.2.2.2 - jTraceMul v.2.2.1 u.2.2.2

/-- Cartan-Freudenthal `E₇`-invariant quartic form on `Freud`. -/
def fQuartic (u : Freud) : ℂ :=
  let (α, β, A, B) := u
  (α * β - jTraceMul A B) ^ 2 +
    4 * (α * jDet B + β * jDet A - jTraceMul (jSharp A) (jSharp B))

/-- Exact directional derivative of `fQuartic` at `u` in direction `v`. -/
def fDQ (u v : Freud) : ℂ :=
  let (α, β, A, B) := u
  let (α', β', A', B') := v
  let s := α * β - jTraceMul A B
  2 * s * (α' * β + α * β' - jTraceMul A' B - jTraceMul A B') +
    4 * (α' * jDet B + α * jTraceMul (jSharp B) B' +
         β' * jDet A + β * jTraceMul (jSharp A) A' -
         jTraceMul (jCross A A') (jSharp B) - jTraceMul (jSharp A) (jCross B B'))

/-- Parametrization of the 28-dimensional cone chart in `Freud` over `CP^55`. -/
noncomputable def freudCone (p : ℂ × J3OC) : Freud :=
  let (α, A) := p
  (α, (α⁻¹) ^ 2 * jDet A, A, α⁻¹ • jSharp A)

theorem main : ∀ (x y : OctC) (A B : J3OC) (t : ℂ) (u v : Freud),
    Module.finrank ℂ OctC = 8 ∧
    (octCNormSq (octCMul x y) = octCNormSq x * octCNormSq y ∧
     octCMul (octCMul x x) y = octCMul x (octCMul x y) ∧
     octCMul (octCMul y x) x = octCMul y (octCMul x x)) ∧
    (∃ a b c : OctC, octCMul (octCMul a b) c ≠ octCMul a (octCMul b c)) ∧
    (∃ w : OctC, w ≠ 0 ∧ octCNormSq w = 0) ∧
    Module.finrank ℂ J3OC = 27 ∧
    (jMul A B = jMul B A ∧ jMul jOne A = A) ∧
    (jDet (t • A) = t ^ 3 * jDet A ∧
     jSharp (t • A) = t ^ 2 • jSharp A ∧
     jTraceMul (jSharp A) A = 3 * jDet A ∧
     jDet (A + t • B) = jDet A + t * jTraceMul (jSharp A) B +
       t ^ 2 * jTraceMul (jSharp B) A + t ^ 3 * jDet B ∧
     jSharp (jSharp A) = jDet A • A ∧
     jDet (jSharp A) = jDet A ^ 2) ∧
    (∀ C : J3OC, jSharp C = 0 → jDet C = 0) ∧
    (∀ p : ℂ × OctC × OctC, p.1 ≠ 0 → jSharp (e6Chart p) = 0 ∧ (e6Chart p).1.1 ≠ 0) ∧
    (∀ C : J3OC, jSharp C = 0 → C.1.1 ≠ 0 → e6Chart (C.1.1, C.2.2.1, C.2.2.2) = C) ∧
    (∀ p q : ℂ × OctC × OctC, e6Chart p = e6Chart q → p = q) ∧
    Module.finrank ℂ Freud = 56 ∧
    (fSymp u v = -fSymp v u ∧ ((∀ w : Freud, fSymp u w = 0) → u = 0)) ∧
    fQuartic (t • u) = t ^ 4 * fQuartic u ∧
    HasDerivAt (fun s : ℂ => fQuartic (u + s • v)) (fDQ u v) 0 ∧
    (∀ p : ℂ × J3OC, p.1 ≠ 0 →
      fQuartic (freudCone p) = 0 ∧ ∀ w : Freud, fDQ (freudCone p) w = 0) ∧
    Function.Injective freudCone ∧
    (let u0 : Freud := (1, 0, 0, 0)
     let eβ : Freud := (0, 1, 0, 0)
     fQuartic u0 = 0 ∧ (∀ w : Freud, fDQ u0 w = 0) ∧
     HasDerivAt (fun s : ℂ => fDQ (u0 + s • eβ) eβ) 2 0) := by
  sorry

end OMA.S_mo_273389
