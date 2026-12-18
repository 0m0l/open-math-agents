import Mathlib.Tactic.Ring

/-!
# MathOverflow 435816 — Standard 2-Instantons on the 4-Sphere under Conformal Transformation

For `SU(2)` instantons on `S⁴ = ℍℙ¹` via the ADHM construction:
1. For `k = 1`, there is a single standard 1-instanton and the conformal group `GL₂(ℍ)`
   acts transitively on all affine 1-instantons.
2. For `k = 2`, the explicit 1-parameter family of standard 2-instantons
   `L_ρ = (ρ, ρ i)`, `B_ρ = [[1, -(ρ²/2) i], [-(ρ²/2) i, -1]]` (`ρ ≠ 0`) satisfies the
   full homogeneous ADHM reality and positive-definiteness equations, has a 3-dimensional
   spacelike kernel `K_ρ ⊂ ℝ^{5,1}` (corresponding to the `SO(3)` conformal stabilizer),
   and simultaneously diagonalizes the determinant quadratic form on `K_ρ^⊥ ≅ ℝ^{2,1}`
   with eigenvalues `((2 + ρ²)², 4, ρ⁴)` satisfying the Poncelet porism identity.
3. The Hartshorne–ADHM conformal invariant `I(M) = det(J M) / tr(J M)³` on `ℝ^{2,1}` is
   strictly invariant under all Lorentz/conformal transformations `P ∈ O(2, 1)` and all
   nonzero gauge scalings `α ≠ 0`.
4. `I(stdDetMat ρ) = ρ⁴ (ρ² + 2)² / (2 (ρ⁴ + 2 ρ² + 4)³)` satisfies the sharp upper bound
   `I ≤ 1/54` (equality iff `ρ² = 2`), conformal duality `I(2/ρ) = I(ρ)`, and strict
   monotonicity on `0 < ρ₁² < ρ₂² ≤ 2`, proving that no single standard 2-instanton
   generates all 2-instantons under conformal transformations.
-/

namespace OMA.S_mo_435816

/-- Quaternions over `ℚ`. -/
structure Quat where
  re : Rat
  i : Rat
  j : Rat
  k : Rat

def qzero : Quat := ⟨0, 0, 0, 0⟩
def qone : Quat := ⟨1, 0, 0, 0⟩
def qI : Quat := ⟨0, 1, 0, 0⟩

def qadd (x y : Quat) : Quat := ⟨x.re + y.re, x.i + y.i, x.j + y.j, x.k + y.k⟩
def qneg (x : Quat) : Quat := ⟨-x.re, -x.i, -x.j, -x.k⟩
def qconj (x : Quat) : Quat := ⟨x.re, -x.i, -x.j, -x.k⟩
def qsmul (c : Rat) (x : Quat) : Quat := ⟨c * x.re, c * x.i, c * x.j, c * x.k⟩

def qmul (x y : Quat) : Quat :=
  ⟨x.re * y.re - x.i * y.i - x.j * y.j - x.k * y.k,
   x.re * y.i + x.i * y.re + x.j * y.k - x.k * y.j,
   x.re * y.j - x.i * y.k + x.j * y.re + x.k * y.i,
   x.re * y.k + x.i * y.j - x.j * y.i + x.k * y.re⟩

def qnormSq (x : Quat) : Rat := x.re ^ 2 + x.i ^ 2 + x.j ^ 2 + x.k ^ 2

def qIsReal (x : Quat) : Prop := x.i = 0 ∧ x.j = 0 ∧ x.k = 0

/-- Homogeneous ADHM datum `(A₁, A₂) ∈ ℍ² × ℍ²` for a 1-instanton on `S⁴ = ℍℙ¹`. -/
abbrev ADHM1 := (Quat × Quat) × (Quat × Quat)

/-- Gram entry `Δ₁(x₁, x₂)† Δ₁(x₁, x₂)` for `Δ₁(x₁, x₂) = A₁ x₁ + A₂ x₂`. -/
def gram1 (D : ADHM1) (x1 x2 : Quat) : Quat :=
  let v0 := qadd (qmul D.1.1 x1) (qmul D.2.1 x2)
  let v1 := qadd (qmul D.1.2 x1) (qmul D.2.2 x2)
  qadd (qmul (qconj v0) v0) (qmul (qconj v1) v1)

/-- Full ADHM reality and nondegeneracy condition for `k = 1`. -/
def IsADHM1 (D : ADHM1) : Prop :=
  (∀ x1 x2 : Quat, qIsReal (gram1 D x1 x2)) ∧
  (∀ x1 x2 : Quat, (x1 ≠ qzero ∨ x2 ≠ qzero) → 0 < (gram1 D x1 x2).re)

/-- `2 × 2` quaternionic matrices representing conformal transformations on `ℍℙ¹`. -/
abbrev Mat2H := (Quat × Quat) × (Quat × Quat)

def mat2H_id : Mat2H := ((qone, qzero), (qzero, qone))

def mat2H_mul (g h : Mat2H) : Mat2H :=
  ((qadd (qmul g.1.1 h.1.1) (qmul g.1.2 h.2.1),
    qadd (qmul g.1.1 h.1.2) (qmul g.1.2 h.2.2)),
   (qadd (qmul g.2.1 h.1.1) (qmul g.2.2 h.2.1),
    qadd (qmul g.2.1 h.1.2) (qmul g.2.2 h.2.2)))

def IsInv2H (g : Mat2H) : Prop :=
  ∃ ginv : Mat2H, mat2H_mul g ginv = mat2H_id ∧ mat2H_mul ginv g = mat2H_id

/-- Conformal action of `g = [[a, b], [c, d]] ∈ GL₂(ℍ)` on a 1-instanton datum `(A₁, A₂)`. -/
def confAct1 (g : Mat2H) (D : ADHM1) : ADHM1 :=
  ((qadd (qmul D.1.1 g.1.1) (qmul D.2.1 g.2.1),
    qadd (qmul D.1.2 g.1.1) (qmul D.2.2 g.2.1)),
   (qadd (qmul D.1.1 g.1.2) (qmul D.2.1 g.2.2),
    qadd (qmul D.1.2 g.1.2) (qmul D.2.2 g.2.2)))

/-- The standard 1-instanton `Δ₁(x₁, x₂) = (x₂, x₁)`. -/
def stdInstanton1 : ADHM1 := ((qzero, qone), (qone, qzero))

/-- Affine 1-instanton of scale `lam` and center `b`: `Δ₁(x, 1) = (lam, x - b)`. -/
def affineInstanton1 (lam : Rat) (b : Quat) : ADHM1 :=
  ((qzero, qone), (⟨lam, 0, 0, 0⟩, qneg b))

/-- Homogeneous ADHM datum `(A₁, A₂) ∈ M_{3×2}(ℍ)²` for a 2-instanton on `S⁴ = ℍℙ¹`. -/
abbrev Mat3x2H := Fin 3 → Fin 2 → Quat
abbrev ADHM2 := Mat3x2H × Mat3x2H

/-- `(r, c)` entry of the `2 × 2` Gram matrix `Δ₂(x₁, x₂)† Δ₂(x₁, x₂)`. -/
def gram2 (D : ADHM2) (x1 x2 : Quat) (r c : Fin 2) : Quat :=
  let d0r := qadd (qmul (D.1 0 r) x1) (qmul (D.2 0 r) x2)
  let d1r := qadd (qmul (D.1 1 r) x1) (qmul (D.2 1 r) x2)
  let d2r := qadd (qmul (D.1 2 r) x1) (qmul (D.2 2 r) x2)
  let d0c := qadd (qmul (D.1 0 c) x1) (qmul (D.2 0 c) x2)
  let d1c := qadd (qmul (D.1 1 c) x1) (qmul (D.2 1 c) x2)
  let d2c := qadd (qmul (D.1 2 c) x1) (qmul (D.2 2 c) x2)
  qadd (qadd (qmul (qconj d0r) d0c) (qmul (qconj d1r) d1c)) (qmul (qconj d2r) d2c)

/-- Full ADHM reality, symmetry, and positive-definiteness condition for `k = 2`. -/
def IsADHM2 (D : ADHM2) : Prop :=
  (∀ x1 x2 : Quat, ∀ r c : Fin 2, qIsReal (gram2 D x1 x2 r c)) ∧
  (∀ x1 x2 : Quat, (gram2 D x1 x2 0 1).re = (gram2 D x1 x2 1 0).re) ∧
  (∀ x1 x2 : Quat, (x1 ≠ qzero ∨ x2 ≠ qzero) →
    0 < (gram2 D x1 x2 0 0).re ∧
    0 < (gram2 D x1 x2 0 0).re * (gram2 D x1 x2 1 1).re - (gram2 D x1 x2 0 1).re ^ 2)

/-- Explicit 1-parameter family of standard 2-instantons `L_ρ = (ρ, ρ i)`,
`B_ρ = [[1, -(ρ²/2) i], [-(ρ²/2) i, -1]]`. -/
def stdInstanton2 (rho : Rat) : ADHM2 :=
  (fun r c =>
     match r.val, c.val with
     | 1, 0 => qone
     | 2, 1 => qone
     | _, _ => qzero,
   fun r c =>
     match r.val, c.val with
     | 0, 0 => qsmul rho qone
     | 0, 1 => qsmul rho qI
     | 1, 0 => qone
     | 1, 1 => qsmul (-(rho ^ 2 / 2)) qI
     | 2, 0 => qsmul (-(rho ^ 2 / 2)) qI
     | 2, 1 => qneg qone
     | _, _ => qzero)

/-- `2 × 2` Hermitian quaternionic matrices `Herm₂(ℍ) ≅ ℝ^{5,1}`. -/
structure Herm2 where
  u : Rat
  v : Rat
  w0 : Rat
  w1 : Rat
  w2 : Rat
  w3 : Rat

/-- Lorentzian quadratic form `u v - |w|²` on `Herm₂(ℍ) ≅ ℝ^{5,1}`. -/
def minkQ (h : Herm2) : Rat :=
  h.u * h.v - (h.w0 ^ 2 + h.w1 ^ 2 + h.w2 ^ 2 + h.w3 ^ 2)

/-- Null-cone embedding `ℍ² → Herm₂(ℍ)`, `(x₁, x₂) ↦ (|x₁|², |x₂|², x₁ x̄₂)`. -/
def nullConeMap (x1 x2 : Quat) : Herm2 :=
  let w := qmul x1 (qconj x2)
  ⟨qnormSq x1, qnormSq x2, w.re, w.i, w.j, w.k⟩

/-- Linear map `Φ_ρ : Herm₂(ℍ) → Sym₂(ℚ)` induced by `stdInstanton2 ρ`. -/
def phiStd2 (rho : Rat) (h : Herm2) (r c : Fin 2) : Rat :=
  let c0 := (1 + rho ^ 2 / 2) ^ 2
  match r.val, c.val with
  | 0, 0 => h.u + c0 * h.v + 2 * h.w0
  | 0, 1 => -(rho ^ 2) * h.w1
  | 1, 0 => -(rho ^ 2) * h.w1
  | 1, 1 => h.u + c0 * h.v - 2 * h.w0
  | _, _ => 0

/-- `3 × 3` rational matrices for the conformal action on `K_ρ^⊥ ≅ ℝ^{2,1}`. -/
abbrev Mat3 := Fin 3 → Fin 3 → Rat

def mat3Mul (A B : Mat3) : Mat3 :=
  fun i k => A i 0 * B 0 k + A i 1 * B 1 k + A i 2 * B 2 k

def mat3T (A : Mat3) : Mat3 := fun i j => A j i

def mat3Smul (a : Rat) (A : Mat3) : Mat3 := fun i j => a * A i j

def mat3J : Mat3 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => 1
    | 1, 1 => -1
    | 2, 2 => -1
    | _, _ => 0

def mat3Tr (A : Mat3) : Rat := A 0 0 + A 1 1 + A 2 2

def mat3Det (A : Mat3) : Rat :=
  A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) -
  A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0) +
  A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0)

/-- Lorentz/conformal orthogonal group `O(2, 1)` preserving `J = diag(1, -1, -1)`. -/
def IsO21 (P : Mat3) : Prop := mat3Mul (mat3T P) (mat3Mul mat3J P) = mat3J

/-- Scale- and Lorentz-invariant conformal invariant `I(M) = det(J M) / tr(J M)³`. -/
def confInv (M : Mat3) : Rat :=
  mat3Det (mat3Mul mat3J M) / (mat3Tr (mat3Mul mat3J M)) ^ 3

/-- Diagonalized determinant matrix of `stdInstanton2 ρ` on `K_ρ^⊥ ≅ ℝ^{2,1}`. -/
def stdDetMat (rho : Rat) : Mat3 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => (2 + rho ^ 2) ^ 2
    | 1, 1 => -4
    | 2, 2 => -(rho ^ 4)
    | _, _ => 0

theorem main :
    -- Part 1: Standard 1-instanton and transitivity of the conformal group `GL₂(ℍ)` for `k = 1`
    (IsADHM1 stdInstanton1 ∧
     (∀ g : Mat2H, ∀ D : ADHM1, IsInv2H g → IsADHM1 D → IsADHM1 (confAct1 g D)) ∧
     (∀ (lam : Rat) (b : Quat), 0 < lam →
       ∃ g : Mat2H, IsInv2H g ∧ confAct1 g stdInstanton1 = affineInstanton1 lam b)) ∧
    -- Part 2: Explicit 1-parameter standard 2-instanton family `stdInstanton2 ρ`,
    -- 3D spacelike kernel (`SO(3)` symmetry), simultaneous diagonalization, and Poncelet porism
    (∀ rho : Rat, rho ≠ 0 →
      IsADHM2 (stdInstanton2 rho) ∧
      (∀ x1 x2 : Quat, ∀ r c : Fin 2,
        (gram2 (stdInstanton2 rho) x1 x2 r c).re = phiStd2 rho (nullConeMap x1 x2) r c) ∧
      (∀ a b c : Rat,
        let h : Herm2 := ⟨-((1 + rho ^ 2 / 2) ^ 2) * a, a, 0, 0, b, c⟩
        (∀ r c' : Fin 2, phiStd2 rho h r c' = 0) ∧
        ((a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) → minkQ h < 0)) ∧
      (∀ v w0 w1 : Rat,
        let c0 := (1 + rho ^ 2 / 2) ^ 2
        let t := (1 + rho ^ 2 / 2) * v
        let h : Herm2 := ⟨c0 * v, v, w0, w1, 0, 0⟩
        minkQ h = t ^ 2 - w0 ^ 2 - w1 ^ 2 ∧
        phiStd2 rho h 0 0 * phiStd2 rho h 1 1 - (phiStd2 rho h 0 1) ^ 2 =
          (2 + rho ^ 2) ^ 2 * t ^ 2 - 4 * w0 ^ 2 - rho ^ 4 * w1 ^ 2) ∧
      (let mu0 := (2 + rho ^ 2) ^ 2
       let mu1 : Rat := 4
       let mu2 := rho ^ 4
       (mu0 + mu1 + mu2) ^ 2 = 4 * (mu0 * mu1 + mu1 * mu2 + mu2 * mu0))) ∧
    -- Part 3: Full `O(2, 1) × ℚˣ` conformal and gauge invariance of `I(M)`
    (∀ (M P : Mat3) (alpha : Rat),
      IsO21 P → alpha ≠ 0 →
      confInv (mat3Smul alpha (mat3Mul (mat3T P) (mat3Mul M P))) = confInv M) ∧
    -- Part 4: Closed form, sharp maximum `1/54`, duality `ρ ↔ 2/ρ`, and strict separation
    -- proving no single standard 2-instanton generates all 2-instantons conformally
    ((∀ rho : Rat, rho ≠ 0 →
        confInv (stdDetMat rho) = rho ^ 4 * (rho ^ 2 + 2) ^ 2 / (2 * (rho ^ 4 + 2 * rho ^ 2 + 4) ^ 3) ∧
        confInv (stdDetMat rho) ≤ 1 / 54 ∧
        (confInv (stdDetMat rho) = 1 / 54 ↔ rho ^ 2 = 2) ∧
        confInv (stdDetMat (2 / rho)) = confInv (stdDetMat rho)) ∧
     (∀ rho1 rho2 : Rat, 0 < rho1 ^ 2 → rho1 ^ 2 < rho2 ^ 2 → rho2 ^ 2 ≤ 2 →
        confInv (stdDetMat rho1) < confInv (stdDetMat rho2) ∧
        ¬ ∃ (P : Mat3) (alpha : Rat),
          IsO21 P ∧ alpha ≠ 0 ∧
          mat3Smul alpha (mat3Mul (mat3T P) (mat3Mul (stdDetMat rho1) P)) = stdDetMat rho2)) := by
  sorry

end OMA.S_mo_435816
