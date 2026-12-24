import Mathlib.Logic.Basic

namespace OMA.S_mo_423530

/-!
# The Index of an Order Defined by a Binary Form (mo-423530)

This file formalizes Nakagawa's canonical algebraic order `O_F` associated to an
arbitrary binary `n`-ic form `F ∈ Z[x, y]` (generalizing Birch–Merriman and
Delone–Faddeev–Levi) and the algebraic theory of its index `[O : O_F]` inside
overorders:

1. **Part 1 (Nakagawa's Universal Order for Arbitrary Degree `n ≥ 2`)**:
   Explicit universal multiplication law on `O_F = Z·1 ⊕ Z·ω_1 ⊕ ... ⊕ Z·ω_{n-1}`
   for every degree `n ≥ 2` and every binary form `F : Nat → Int`, with unitality,
   commutativity, bilinearity, faithful ring-homomorphism realization into any
   commutative ring `R` with a root `θ` of `F(θ, 1) = 0`, and monic unimodularity
   (`O_F = Z[θ]` when `f_0 = 1`).
2. **Part 2 (Content-Scaling Index Theorem for All `n ≥ 2`)**:
   Scaling `F ↦ c·F` induces an exact ring homomorphism `O_{cF} → O_F` of diagonal
   lattice index `c^(n-1)`.
3. **Part 3 (Quadratic & Cubic Ring Laws, Trace, and Nakagawa's Discriminant Theorem)**:
   Exact agreement with `n = 2` and `n = 3` tuple orders, unconditional associativity,
   commutativity, and unitality over `Z`, and exact discriminant identities
   `disc(O_F) = Disc_2(F)` and `disc(O_F) = Disc_3(F)`.
4. **Part 4 (Discriminant–Index Identity & Squarefree Maximality)**:
   For any `Z`-linear ring embedding `O_F → O_G` with basis-change matrix `B` fixing `1`,
   `disc(O_F) = (det B)^2 * disc(O_G)`. Hence `(det B)^2 ∣ Disc(F)`, and squarefree
   `Disc(F)` forces `|det B| = 1` (maximality).
5. **Part 5 (`M_2(Z)` Functoriality, `GL_2(Z)`-Invariance & Overorder Index Criteria)**:
   - Quadratic (`n = 2`): `GL_2(Z)`-invariance of `O_F`, plus the exact iff criterion
     that `O_F` embeds into a quadratic overorder `O_G` of index `m > 0` iff
     `m^2 ∣ Disc_2(F)` and `(Disc_2(F) / m^2) % 4 ∈ {0, 1}`.
   - Cubic (`n = 3`): universal `M_2(Z)` ring homomorphism `O_{F·γ} → O_F` of index
     `(det γ)^3`, yielding `GL_2(Z)`-invariance when `det γ = ±1`, and whenever
     `m · G = F · γ` with `det γ = m > 0` (Delone–Faddeev twisted action), an
     exact index-`m` overorder embedding `O_G → O_F` with `Disc_3(G) = m^2 * Disc_3(F)`.
6. **Part 6 (Delone–Faddeev–Levi Cubic Index Form Theorem)**:
   For every binary cubic form `F = (a, b, c, d)` and every `α = x_0 + x_1 ω_1 + x_2 ω_2 ∈ O_F`,
   the basis-change determinant from `(1, ω_1, ω_2)` to `(1, α, α^2)` equals `F(x_1, x_2)`.
   In particular, `Z[α] = O_F` iff `F(x_1, x_2) = ±1`.
-/

/-- Finite sum `∑_{i=0}^{n-1} g(i)` in an additive monoid. -/
def sumNat {M : Type} (mzero : M) (madd : M → M → M) : Nat → (Nat → M) → M
  | 0, _ => mzero
  | n + 1, g => madd (sumNat mzero madd n g) (g n)

/-- Integer power `x ^ k` in an arbitrary multiplicative monoid. -/
def powMon {R : Type} (rone : R) (rmul : R → R → R) (x : R) : Nat → R
  | 0 => rone
  | k + 1 => rmul (powMon rone rmul x k) x

/-- Integer scalar multiplication `z • x` in an additive group `(R, 0, +, -)`. -/
def zsmulGrp {R : Type} (rzero : R) (radd : R → R → R) (rneg : R → R) (z : Int) (x : R) : R :=
  let rec nsmul : Nat → R
    | 0 => rzero
    | n + 1 => radd (nsmul n) x
  match z with
  | Int.ofNat n => nsmul n
  | Int.negSucc n => rneg (nsmul (n + 1))

/-! ### Part 1 Definitions: Nakagawa's Universal Order `O_F` -/

/-- Basis element `e_i` of `Z^n`. -/
def basisVec (i : Nat) : Nat → Int :=
  fun k => if k = i then 1 else 0

/-- Multiplicative unit `1 = e_0` of `O_F`. -/
def nakagawaOne : Nat → Int :=
  basisVec 0

/-- Pointwise addition on `Z^n`. -/
def vecAdd (u v : Nat → Int) : Nat → Int :=
  fun k => u k + v k

/-- Nakagawa's universal basis product `ω_i * ω_j` for `0 ≤ i, j < n`,
    returning the coefficient of `ω_k` (`0 ≤ k < n`). -/
def nakagawaBasisMul (n : Nat) (F : Nat → Int) (i j : Nat) : Nat → Int :=
  if i = 0 then basisVec j
  else if j = 0 then basisVec i
  else
    let lo := if i ≤ j then i else j
    let hi := if i ≤ j then j else i
    fun k =>
      if k = 0 then
        if lo + hi ≥ n then -(F (lo + hi - n) * F n) else 0
      else if k ≤ lo ∧ k + n ≥ lo + hi then
        -(F (lo + hi - k))
      else if hi < k ∧ k < n ∧ k ≤ lo + hi then
        F (lo + hi - k)
      else
        0

/-- Bilinear multiplication on Nakagawa's order `O_F` of degree `n`. -/
def nakagawaMul (n : Nat) (F : Nat → Int) (u v : Nat → Int) : Nat → Int :=
  fun k =>
    sumNat 0 (· + ·) n (fun i =>
      sumNat 0 (· + ·) n (fun j =>
        u i * v j * nakagawaBasisMul n F i j k))

/-- Nakagawa's `k`-th basis element `ω_k = ∑_{r=0}^{k-1} f_r θ^{k-r}` in a ring `R`
    (with `ω_0 = 1`). -/
def nakagawaOmega {R : Type} (rzero rone : R) (radd : R → R → R) (rneg : R → R)
    (rmul : R → R → R) (F : Nat → Int) (θ : R) (k : Nat) : R :=
  if k = 0 then rone
  else
    sumNat rzero radd k (fun r =>
      zsmulGrp rzero radd rneg (F r) (powMon rone rmul θ (k - r)))

/-- Evaluation homomorphism `O_F → R` sending `u ↦ ∑_{k=0}^{n-1} u(k) · ω_k`. -/
def nakagawaEval {R : Type} (rzero rone : R) (radd : R → R → R) (rneg : R → R)
    (rmul : R → R → R) (n : Nat) (F : Nat → Int) (θ : R) (u : Nat → Int) : R :=
  sumNat rzero radd n (fun k =>
    zsmulGrp rzero radd rneg (u k) (nakagawaOmega rzero rone radd rneg rmul F θ k))

/-- Standard power-basis evaluation `∑_{k=0}^{n-1} c(k) · θ^k`. -/
def polyEval {R : Type} (rzero rone : R) (radd : R → R → R) (rneg : R → R)
    (rmul : R → R → R) (n : Nat) (θ : R) (c : Nat → Int) : R :=
  sumNat rzero radd n (fun k =>
    zsmulGrp rzero radd rneg (c k) (powMon rone rmul θ k))

/-- Content scaling of a binary form: `(c · F)(r) = c * F(r)`. -/
def scaleForm (c : Int) (F : Nat → Int) : Nat → Int :=
  fun r => c * F r

/-- Diagonal lattice embedding `O_{cF} → O_F` sending `ω_0 ↦ ω_0` and `ω_k ↦ c · ω_k` (`k ≥ 1`). -/
def scaleEmbed (c : Int) (u : Nat → Int) : Nat → Int :=
  fun k => if k = 0 then u 0 else c * u k

/-- Product `∏_{i=0}^{n-1} g(i)` of integers (for diagonal lattice determinant). -/
def prodNat : Nat → (Nat → Int) → Int
  | 0, _ => 1
  | n + 1, g => prodNat n g * g n

/-! ### Part 3–6 Definitions: Quadratic (`n = 2`) and Cubic (`n = 3`) Orders -/

/-- Convert a binary quadratic form `(a, b, c)` to a `Nat → Int` form. -/
def quadToForm (F : Int × Int × Int) : Nat → Int
  | 0 => F.1
  | 1 => F.2.1
  | 2 => F.2.2
  | _ => 0

/-- Convert a binary cubic form `(a, b, c, d)` to a `Nat → Int` form. -/
def cubicToForm (F : Int × Int × Int × Int) : Nat → Int
  | 0 => F.1
  | 1 => F.2.1
  | 2 => F.2.2.1
  | 3 => F.2.2.2
  | _ => 0

/-- Explicit multiplication on the quadratic Nakagawa order `O_{(a,b,c)} = Z ⊕ Z·ω_1`
    with `ω_1^2 = -a·c - b·ω_1`. -/
def quadMul (F : Int × Int × Int) (u v : Int × Int) : Int × Int :=
  let (a, b, c) := F
  (u.1 * v.1 - a * c * (u.2 * v.2),
   u.1 * v.2 + u.2 * v.1 - b * (u.2 * v.2))

/-- Explicit multiplication on the cubic Nakagawa order `O_{(a,b,c,d)} = Z ⊕ Z·ω_1 ⊕ Z·ω_2`
    with `ω_1^2 = a·ω_2 - b·ω_1`, `ω_1·ω_2 = -a·d - c·ω_1`, `ω_2^2 = -b·d - d·ω_1 - c·ω_2`. -/
def cubicMul (F : Int × Int × Int × Int) (u v : Int × Int × Int) : Int × Int × Int :=
  let (a, b, c, d) := F
  let (u0, u1, u2) := u
  let (v0, v1, v2) := v
  (u0 * v0 - a * d * (u1 * v2 + u2 * v1) - b * d * (u2 * v2),
   u0 * v1 + u1 * v0 - b * (u1 * v1) - c * (u1 * v2 + u2 * v1) - d * (u2 * v2),
   u0 * v2 + u2 * v0 + a * (u1 * v1) - c * (u2 * v2))

/-- Trace of left multiplication by `u` in `O_F` (`n = 2`). -/
def quadTrace (F : Int × Int × Int) (u : Int × Int) : Int :=
  (quadMul F u (1, 0)).1 + (quadMul F u (0, 1)).2

/-- Ring discriminant `det(Tr(e_i e_j))_{0 ≤ i,j < 2}` of `O_F` (`n = 2`). -/
def quadRingDisc (F : Int × Int × Int) : Int :=
  let t00 := quadTrace F (quadMul F (1, 0) (1, 0))
  let t01 := quadTrace F (quadMul F (1, 0) (0, 1))
  let t10 := quadTrace F (quadMul F (0, 1) (1, 0))
  let t11 := quadTrace F (quadMul F (0, 1) (0, 1))
  t00 * t11 - t01 * t10

/-- Classical polynomial discriminant `b^2 - 4ac` of a binary quadratic form. -/
def quadDisc (F : Int × Int × Int) : Int :=
  F.2.1 * F.2.1 - 4 * F.1 * F.2.2

/-- Trace of left multiplication by `u` in `O_F` (`n = 3`). -/
def cubicTrace (F : Int × Int × Int × Int) (u : Int × Int × Int) : Int :=
  (cubicMul F u (1, 0, 0)).1 + (cubicMul F u (0, 1, 0)).2.1 + (cubicMul F u (0, 0, 1)).2.2

/-- Determinant of a `3 × 3` integer matrix given by its three rows. -/
def det3 (r0 r1 r2 : Int × Int × Int) : Int :=
  r0.1 * (r1.2.1 * r2.2.2 - r1.2.2 * r2.2.1) -
  r0.2.1 * (r1.1 * r2.2.2 - r1.2.2 * r2.1) +
  r0.2.2 * (r1.1 * r2.2.1 - r1.2.1 * r2.1)

/-- Ring discriminant `det(Tr(e_i e_j))_{0 ≤ i,j < 3}` of `O_F` (`n = 3`). -/
def cubicRingDisc (F : Int × Int × Int × Int) : Int :=
  let e0 : Int × Int × Int := (1, 0, 0)
  let e1 : Int × Int × Int := (0, 1, 0)
  let e2 : Int × Int × Int := (0, 0, 1)
  det3
    (cubicTrace F (cubicMul F e0 e0), cubicTrace F (cubicMul F e0 e1), cubicTrace F (cubicMul F e0 e2))
    (cubicTrace F (cubicMul F e1 e0), cubicTrace F (cubicMul F e1 e1), cubicTrace F (cubicMul F e1 e2))
    (cubicTrace F (cubicMul F e2 e0), cubicTrace F (cubicMul F e2 e1), cubicTrace F (cubicMul F e2 e2))

/-- Classical polynomial discriminant of a binary cubic form `(a, b, c, d)`. -/
def cubicDisc (F : Int × Int × Int × Int) : Int :=
  let (a, b, c, d) := F
  b * b * c * c - 4 * a * c * c * c - 4 * b * b * b * d -
  27 * a * a * d * d + 18 * a * b * c * d

/-- Predicate that a non-zero integer `D` is squarefree. -/
def isSquarefreeInt (D : Int) : Prop :=
  D ≠ 0 ∧ ∀ m : Int, m * m ∣ D → m = 1 ∨ m = -1

/-- Right action of `γ = (p, q, r, s) ∈ M_2(Z)` on a binary quadratic form `F(px+qy, rx+sy)`. -/
def actQuad (F : Int × Int × Int) (γ : Int × Int × Int × Int) : Int × Int × Int :=
  let (a, b, c) := F
  let (p, q, r, s) := γ
  (a * p * p + b * p * r + c * r * r,
   2 * a * p * q + b * (p * s + q * r) + 2 * c * r * s,
   a * q * q + b * q * s + c * s * s)

/-- Right action of `γ = (p, q, r, s) ∈ M_2(Z)` on a binary cubic form `F(px+qy, rx+sy)`. -/
def actCubic (F : Int × Int × Int × Int) (γ : Int × Int × Int × Int) : Int × Int × Int × Int :=
  let (a, b, c, d) := F
  let (p, q, r, s) := γ
  (a * p * p * p + b * p * p * r + c * p * r * r + d * r * r * r,
   3 * a * p * p * q + b * (2 * p * q * r + p * p * s) + c * (q * r * r + 2 * p * r * s) + 3 * d * r * r * s,
   3 * a * p * q * q + b * (q * q * r + 2 * p * q * s) + c * (2 * q * r * s + p * s * s) + 3 * d * r * s * s,
   a * q * q * q + b * q * q * s + c * q * s * s + d * s * s * s)

/-- Universal `M_2(Z)` ring homomorphism `O_{F·γ} → O_F` for binary cubic forms. -/
def cubicActHom (F : Int × Int × Int × Int) (γ : Int × Int × Int × Int)
    (u : Int × Int × Int) : Int × Int × Int :=
  let (a, b, c, d) := F
  let (p, q, r, s) := γ
  let Δ := p * s - q * r
  let t1 := -(a * p * p * q + b * p * q * r + c * q * r * r + d * r * r * s)
  let t2 := -(2 * a * p * q * q + b * p * q * s + b * q * q * r + 2 * c * q * r * s + 2 * d * r * s * s)
  (u.1 + u.2.1 * t1 + u.2.2 * t2,
   u.2.1 * (Δ * p) + u.2.2 * (Δ * q),
   u.2.1 * (Δ * r) + u.2.2 * (Δ * s))

/-- Basis-change determinant from `(1, ω_1, ω_2)` to `(1, α, α^2)` in the cubic order `O_F`. -/
def cubicPowerBasisDet (F : Int × Int × Int × Int) (α : Int × Int × Int) : Int :=
  let α2 := cubicMul F α α
  det3 (1, 0, 0) α α2

/-- Evaluation `a x^3 + b x^2 y + c x y^2 + d y^3` of a binary cubic form. -/
def evalCubicForm (F : Int × Int × Int × Int) (x y : Int) : Int :=
  let (a, b, c, d) := F
  a * x * x * x + b * x * x * y + c * x * y * y + d * y * y * y

/-- **Main Theorem (mo-423530)**: Nakagawa's canonical order `O_F` associated to a binary form
    `F ∈ Z[x, y]`, its content-scaling index, discriminant–index identities, `M_2(Z)`/`GL_2(Z)`
    functoriality, quadratic and cubic overorder index criteria, and the Delone–Faddeev–Levi
    cubic index form theorem. -/
theorem main :
    -- Part 1: Nakagawa's universal order O_F for all degrees n ≥ 2
    (∀ (n : Nat) (F : Nat → Int) (u v : Nat → Int), 2 ≤ n →
      (∀ k, k < n → nakagawaMul n F nakagawaOne u k = u k) ∧
      (∀ k, k < n → nakagawaMul n F u nakagawaOne k = u k) ∧
      (∀ k, k < n → nakagawaMul n F u v k = nakagawaMul n F v u k)) ∧
    -- Part 1b: Faithful ring-homomorphism realization into any commutative ring R with F(θ, 1) = 0,
    --          plus monic unimodularity O_F = Z[θ] when F(0) = 1
    (∀ (R : Type) (rzero rone : R) (radd : R → R → R) (rneg : R → R) (rmul : R → R → R),
      (∀ x y z, radd (radd x y) z = radd x (radd y z)) →
      (∀ x y, radd x y = radd y x) →
      (∀ x, radd rzero x = x) →
      (∀ x, radd x (rneg x) = rzero) →
      (∀ x y z, rmul (rmul x y) z = rmul x (rmul y z)) →
      (∀ x y, rmul x y = rmul y x) →
      (∀ x, rmul rone x = x) →
      (∀ x y z, rmul x (radd y z) = radd (rmul x y) (rmul x z)) →
      ∀ (n : Nat) (F : Nat → Int) (θ : R), 2 ≤ n →
        sumNat rzero radd (n + 1) (fun r => zsmulGrp rzero radd rneg (F r) (powMon rone rmul θ (n - r))) = rzero →
        (nakagawaEval rzero rone radd rneg rmul n F θ nakagawaOne = rone) ∧
        (∀ u v, nakagawaEval rzero rone radd rneg rmul n F θ (vecAdd u v) =
          radd (nakagawaEval rzero rone radd rneg rmul n F θ u)
               (nakagawaEval rzero rone radd rneg rmul n F θ v)) ∧
        (∀ u v, nakagawaEval rzero rone radd rneg rmul n F θ (nakagawaMul n F u v) =
          rmul (nakagawaEval rzero rone radd rneg rmul n F θ u)
               (nakagawaEval rzero rone radd rneg rmul n F θ v)) ∧
        (F 0 = 1 →
          (∀ u, ∃ c, polyEval rzero rone radd rneg rmul n θ c =
            nakagawaEval rzero rone radd rneg rmul n F θ u) ∧
          (∀ c, ∃ u, nakagawaEval rzero rone radd rneg rmul n F θ u =
            polyEval rzero rone radd rneg rmul n θ c))) ∧
    -- Part 2: General content-scaling index theorem: O_{cF} → O_F has index c^(n-1)
    (∀ (n : Nat) (F : Nat → Int) (c : Int), 2 ≤ n →
      (∀ k, k < n → scaleEmbed c nakagawaOne k = nakagawaOne k) ∧
      (∀ u v k, k < n → scaleEmbed c (vecAdd u v) k = vecAdd (scaleEmbed c u) (scaleEmbed c v) k) ∧
      (∀ u v k, k < n → scaleEmbed c (nakagawaMul n (scaleForm c F) u v) k =
        nakagawaMul n F (scaleEmbed c u) (scaleEmbed c v) k) ∧
      prodNat n (fun k => if k = 0 then 1 else c) = c ^ (n - 1)) ∧
    -- Part 3: Quadratic & cubic orders match Nakagawa's universal law, are associative commutative
    --         unital rings over Z, and satisfy Nakagawa's Discriminant Theorem disc(O_F) = Disc(F)
    ((∀ (F : Int × Int × Int) (u v w : Int × Int),
      (let uf : Nat → Int := fun k => if k = 0 then u.1 else if k = 1 then u.2 else 0
       let vf : Nat → Int := fun k => if k = 0 then v.1 else if k = 1 then v.2 else 0
       nakagawaMul 2 (quadToForm F) uf vf 0 = (quadMul F u v).1 ∧
       nakagawaMul 2 (quadToForm F) uf vf 1 = (quadMul F u v).2) ∧
      quadMul F (1, 0) u = u ∧
      quadMul F u v = quadMul F v u ∧
      quadMul F (quadMul F u v) w = quadMul F u (quadMul F v w) ∧
      quadRingDisc F = quadDisc F) ∧
     (∀ (F : Int × Int × Int × Int) (u v w : Int × Int × Int),
      (let uf : Nat → Int := fun k => if k = 0 then u.1 else if k = 1 then u.2.1 else if k = 2 then u.2.2 else 0
       let vf : Nat → Int := fun k => if k = 0 then v.1 else if k = 1 then v.2.1 else if k = 2 then v.2.2 else 0
       nakagawaMul 3 (cubicToForm F) uf vf 0 = (cubicMul F u v).1 ∧
       nakagawaMul 3 (cubicToForm F) uf vf 1 = (cubicMul F u v).2.1 ∧
       nakagawaMul 3 (cubicToForm F) uf vf 2 = (cubicMul F u v).2.2) ∧
      cubicMul F (1, 0, 0) u = u ∧
      cubicMul F u v = cubicMul F v u ∧
      cubicMul F (cubicMul F u v) w = cubicMul F u (cubicMul F v w) ∧
      cubicRingDisc F = cubicDisc F)) ∧
    -- Part 4: Discriminant–Index Identity & Squarefree Maximality (n = 2 and n = 3)
    ((∀ (F G : Int × Int × Int) (t m : Int), m ≠ 0 →
      (let φ : Int × Int → Int × Int := fun u => (u.1 + u.2 * t, u.2 * m)
       (∀ u v, φ (quadMul F u v) = quadMul G (φ u) (φ v)) →
       quadDisc F = m * m * quadDisc G ∧
       (isSquarefreeInt (quadDisc F) → m = 1 ∨ m = -1))) ∧
     (∀ (F G : Int × Int × Int × Int) (t1 b11 b12 t2 b21 b22 : Int),
      (let φ : Int × Int × Int → Int × Int × Int := fun u =>
         (u.1 + u.2.1 * t1 + u.2.2 * t2,
          u.2.1 * b11 + u.2.2 * b21,
          u.2.1 * b12 + u.2.2 * b22)
       let m := b11 * b22 - b12 * b21
       m ≠ 0 →
       (∀ u v, φ (cubicMul F u v) = cubicMul G (φ u) (φ v)) →
       cubicDisc F = m * m * cubicDisc G ∧
       (isSquarefreeInt (cubicDisc F) → m = 1 ∨ m = -1)))) ∧
    -- Part 5: M_2(Z) Functoriality, GL_2(Z)-Invariance & Exact Overorder Index Construction
    ((∀ (F : Int × Int × Int) (γ : Int × Int × Int × Int),
      let Δ := γ.1 * γ.2.2.2 - γ.2.1 * γ.2.2.1
      quadDisc (actQuad F γ) = Δ * Δ * quadDisc F ∧
      ((Δ = 1 ∨ Δ = -1) →
        ∃ (φ ψ : Int × Int → Int × Int),
          φ (1, 0) = (1, 0) ∧
          (∀ u v, φ (quadMul (actQuad F γ) u v) = quadMul F (φ u) (φ v)) ∧
          (∀ u, ψ (φ u) = u) ∧ (∀ u, φ (ψ u) = u))) ∧
     (∀ (F : Int × Int × Int) (m : Int), 0 < m →
      ((∃ (G : Int × Int × Int) (t : Int),
        let φ : Int × Int → Int × Int := fun u => (u.1 + u.2 * t, u.2 * m)
        ∀ u v, φ (quadMul F u v) = quadMul G (φ u) (φ v)) ↔
       (m * m ∣ quadDisc F ∧
        ((quadDisc F / (m * m)) % 4 = 0 ∨ (quadDisc F / (m * m)) % 4 = 1)))) ∧
     (∀ (F : Int × Int × Int × Int) (γ : Int × Int × Int × Int),
      let Δ := γ.1 * γ.2.2.2 - γ.2.1 * γ.2.2.1
      cubicDisc (actCubic F γ) = Δ * Δ * Δ * Δ * Δ * Δ * cubicDisc F ∧
      cubicActHom F γ (1, 0, 0) = (1, 0, 0) ∧
      (∀ u v, cubicActHom F γ (cubicMul (actCubic F γ) u v) =
        cubicMul F (cubicActHom F γ u) (cubicActHom F γ v)) ∧
      det3 (cubicActHom F γ (1, 0, 0)) (cubicActHom F γ (0, 1, 0)) (cubicActHom F γ (0, 0, 1)) =
        Δ * Δ * Δ ∧
      ((Δ = 1 ∨ Δ = -1) →
        ∃ ψ : Int × Int × Int → Int × Int × Int,
          (∀ u, ψ (cubicActHom F γ u) = u) ∧ (∀ u, cubicActHom F γ (ψ u) = u))) ∧
     (∀ (F G : Int × Int × Int × Int) (γ : Int × Int × Int × Int) (m : Int),
      0 < m → γ.1 * γ.2.2.2 - γ.2.1 * γ.2.2.1 = m →
      actCubic F γ = (m * G.1, m * G.2.1, m * G.2.2.1, m * G.2.2.2) →
      cubicDisc G = m * m * cubicDisc F ∧
      ∃ (t1 t2 : Int),
        let ψ : Int × Int × Int → Int × Int × Int := fun u =>
          (u.1 + u.2.1 * t1 + u.2.2 * t2,
           u.2.1 * γ.1 + u.2.2 * γ.2.1,
           u.2.1 * γ.2.2.1 + u.2.2 * γ.2.2.2)
        ψ (1, 0, 0) = (1, 0, 0) ∧
        (∀ u v, ψ (cubicMul G u v) = cubicMul F (ψ u) (ψ v)) ∧
        det3 (ψ (1, 0, 0)) (ψ (0, 1, 0)) (ψ (0, 0, 1)) = m)) ∧
    -- Part 6: Delone–Faddeev–Levi Cubic Index Form Theorem
    (∀ (F : Int × Int × Int × Int) (x0 x1 x2 : Int),
      cubicPowerBasisDet F (x0, x1, x2) = evalCubicForm F x1 x2 ∧
      ((∃ k : Int, cubicPowerBasisDet F (x0, x1, x2) * k = 1) ↔
        (evalCubicForm F x1 x2 = 1 ∨ evalCubicForm F x1 x2 = -1))) := by
  sorry

end OMA.S_mo_423530
