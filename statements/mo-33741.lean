import Mathlib.Init

/-!
# From Thom Polynomials to Enumerating Singular Plane Curves (mo-33741)

Question (MathOverflow 33741):
How do you go from the Thom polynomial of a singularity (such as `A₁` or `A₃`)
to enumerating degree-`d` plane curves in `ℂℙ²` having that singularity and
passing through the appropriate number of general points?
Specifically, derive:
- `N_{A₁}(d) = 3(d - 1)²` (nodal curves in a pencil `ℙ¹ ⊂ |𝒪(d)|`),
- `N_{A₂}(d) = 12(d - 1)(d - 2)` (cuspidal curves in a net `ℙ² ⊂ |𝒪(d)|`),
- `N_{A₃}(d) = 50 d² - 192 d + 168` (tacnodal curves in a web `ℙ³ ⊂ |𝒪(d)|`).

We formalize the complete first-principles Kazarian / Porteous–Thom projective-bundle
construction on `ℂℙ² × ℙʳ` and `ℙ(Tℂℙ²) × ℙʳ` using 100% concrete polynomial rings
in pure `Mathlib.Init`:
1. The cohomology ring `H*(ℂℙ², ℤ) ≅ ℤ[h]/(h³)` (`CP2Class`) and the product ring
   `H*(ℂℙ² × ℙ³, ℤ) ≅ ℤ[h, t]/(h³, t⁴)` (`RingHT`), with concrete multiplication
   and Gysin integration `integrateHT k : RingHT → Int` extracting the `h² tᵏ`
   coefficient (`∫_{ℂℙ² × ℙᵏ}`).
2. The Euler total Chern class `c(Tℂℙ²) = (1 + h)³ = 1 + 3h + 3h²`, giving
   `c₁ = 3h`, `c₂ = 3h²`, and `u = d h + t = c₁(𝒪_{ℂℙ²}(d) ⊠ 𝒪_{ℙʳ}(1))`.
3. The projective tangent bundle ring `H*(ℙ(Tℂℙ²) × ℙ³, ℤ) ≅ RingHT[x]/(x² + c₁ x + c₂)`
   (`ProjTan`) with the tautological kernel class `x = c₁(K*)` and Gysin pushforward
   `gysinPush : ProjTan → RingHT` (`π_*(p₀ + p₁ x) = p₁`), satisfying the Grothendieck
   relation `x² + c₁ x + c₂ = 0` and the projection formula
   `π_*(π^*(A) · Q) = A · π_*(Q)`.
4. The exact Thom-polynomial jet classes:
   - `A₁` (node): `u · c₂(T*ℂℙ² ⊗ E) = u (u² - c₁ u + c₂) = c₃(J¹(E))`,
     whose integral over `ℂℙ² × ℙ¹` is `3(d - 1)²`.
   - `A₂` (cusp): `u · c₂(T*ℂℙ² ⊗ E) · π_*[(2x + u)(u - c₁)]`,
     whose integral over `ℂℙ² × ℙ²` is `12(d - 1)(d - 2)`.
   - `A₃` (tacnode): `u · c₂(T*ℂℙ² ⊗ E) · π_*[(2x + u)(u - c₁)(3x + u)]`,
     whose integral over `ℂℙ² × ℙ³` is `50 d² - 192 d + 168`.
-/

namespace OMA.S_mo_33741

/-- Element `c0 + c1 h + c2 h²` of `H*(ℂℙ², ℤ) ≅ ℤ[h]/(h³)`. -/
structure CP2Class where
  c0 : Int
  c1 : Int
  c2 : Int
  deriving DecidableEq

/-- Zero in `H*(ℂℙ², ℤ)`. -/
def cp2Zero : CP2Class := ⟨0, 0, 0⟩

/-- Unit `1` in `H*(ℂℙ², ℤ)`. -/
def cp2One : CP2Class := ⟨1, 0, 0⟩

/-- Hyperplane class `h = c₁(𝒪_{ℂℙ²}(1))`. -/
def cp2H : CP2Class := ⟨0, 1, 0⟩

/-- Addition in `ℤ[h]/(h³)`. -/
def cp2Add (x y : CP2Class) : CP2Class :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩

/-- Negation in `ℤ[h]/(h³)`. -/
def cp2Neg (x : CP2Class) : CP2Class :=
  ⟨-x.c0, -x.c1, -x.c2⟩

/-- Multiplication in `ℤ[h]/(h³)`. -/
def cp2Mul (x y : CP2Class) : CP2Class :=
  ⟨x.c0 * y.c0,
   x.c0 * y.c1 + x.c1 * y.c0,
   x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0⟩

/-- Integer scalar multiplication in `ℤ[h]/(h³)`. -/
def cp2Scale (k : Int) (x : CP2Class) : CP2Class :=
  ⟨k * x.c0, k * x.c1, k * x.c2⟩

/-- Total Chern class of `Tℂℙ²` via the Euler sequence: `c(Tℂℙ²) = (1 + h)³`. -/
def chernTCP2 : CP2Class :=
  let onePlusH := cp2Add cp2One cp2H
  cp2Mul onePlusH (cp2Mul onePlusH onePlusH)

/-- Element `t0 + t1 t + t2 t² + t3 t³` of `H*(ℂℙ² × ℙ³, ℤ) ≅ ℤ[h, t]/(h³, t⁴)`. -/
structure RingHT where
  t0 : CP2Class
  t1 : CP2Class
  t2 : CP2Class
  t3 : CP2Class
  deriving DecidableEq

/-- Zero in `RingHT`. -/
def htZero : RingHT := ⟨cp2Zero, cp2Zero, cp2Zero, cp2Zero⟩

/-- Unit `1` in `RingHT`. -/
def htOne : RingHT := ⟨cp2One, cp2Zero, cp2Zero, cp2Zero⟩

/-- Pullback of a class from `H*(ℂℙ², ℤ)` to `H*(ℂℙ² × ℙ³, ℤ)`. -/
def htFromCP2 (a : CP2Class) : RingHT :=
  ⟨a, cp2Zero, cp2Zero, cp2Zero⟩

/-- Hyperplane class `t = c₁(𝒪_{ℙ³}(1))` in `RingHT`. -/
def htT : RingHT := ⟨cp2Zero, cp2One, cp2Zero, cp2Zero⟩

/-- Addition in `RingHT`. -/
def htAdd (P Q : RingHT) : RingHT :=
  ⟨cp2Add P.t0 Q.t0, cp2Add P.t1 Q.t1, cp2Add P.t2 Q.t2, cp2Add P.t3 Q.t3⟩

/-- Negation in `RingHT`. -/
def htNeg (P : RingHT) : RingHT :=
  ⟨cp2Neg P.t0, cp2Neg P.t1, cp2Neg P.t2, cp2Neg P.t3⟩

/-- Subtraction in `RingHT`. -/
def htSub (P Q : RingHT) : RingHT :=
  htAdd P (htNeg Q)

/-- Multiplication in `ℤ[h, t]/(h³, t⁴)`. -/
def htMul (P Q : RingHT) : RingHT :=
  ⟨cp2Mul P.t0 Q.t0,
   cp2Add (cp2Mul P.t0 Q.t1) (cp2Mul P.t1 Q.t0),
   cp2Add (cp2Add (cp2Mul P.t0 Q.t2) (cp2Mul P.t1 Q.t1)) (cp2Mul P.t2 Q.t0),
   cp2Add (cp2Add (cp2Mul P.t0 Q.t3) (cp2Mul P.t1 Q.t2))
          (cp2Add (cp2Mul P.t2 Q.t1) (cp2Mul P.t3 Q.t0))⟩

/-- Integer scalar multiplication in `RingHT`. -/
def htScale (k : Int) (P : RingHT) : RingHT :=
  ⟨cp2Scale k P.t0, cp2Scale k P.t1, cp2Scale k P.t2, cp2Scale k P.t3⟩

/-- Gysin integration `∫_{ℂℙ² × ℙᵏ} P`: extracts the coefficient of `h² tᵏ`. -/
def integrateHT (k : Fin 4) (P : RingHT) : Int :=
  match k.val with
  | 0 => P.t0.c2
  | 1 => P.t1.c2
  | 2 => P.t2.c2
  | _ => P.t3.c2

/-- First Chern class `c₁(Tℂℙ²) = 3h` lifted to `RingHT`. -/
def c1TCP2 : RingHT := htFromCP2 ⟨0, chernTCP2.c1, 0⟩

/-- Second Chern class `c₂(Tℂℙ²) = 3h²` lifted to `RingHT`. -/
def c2TCP2 : RingHT := htFromCP2 ⟨0, 0, chernTCP2.c2⟩

/-- Universal curve class `u = d h + t = c₁(𝒪_{ℂℙ²}(d) ⊠ 𝒪_{ℙʳ}(1))`. -/
def classU (d : Int) : RingHT :=
  htAdd (htFromCP2 (cp2Scale d cp2H)) htT

/-- Critical-point Thom class `c₂(T*ℂℙ² ⊗ E) = u² - c₁ u + c₂`. -/
def critClass (d : Int) : RingHT :=
  let u := classU d
  htAdd (htSub (htMul u u) (htMul c1TCP2 u)) c2TCP2

/-- Element `p0 + p1 x` of `H*(ℙ(Tℂℙ²) × ℙ³, ℤ) ≅ RingHT[x]/(x² + c₁ x + c₂)`,
    where `x = c₁(K*)` is the dual tautological line bundle on `ℙ(Tℂℙ²)`. -/
structure ProjTan where
  p0 : RingHT
  p1 : RingHT
  deriving DecidableEq

/-- Pullback `π^* : H*(ℂℙ² × ℙ³) → H*(ℙ(Tℂℙ²) × ℙ³)`. -/
def ptLift (A : RingHT) : ProjTan := ⟨A, htZero⟩

/-- Tautological class `x = c₁(K*)` on `ℙ(Tℂℙ²)`. -/
def ptX : ProjTan := ⟨htZero, htOne⟩

/-- Addition in `H*(ℙ(Tℂℙ²) × ℙ³)`. -/
def ptAdd (P Q : ProjTan) : ProjTan :=
  ⟨htAdd P.p0 Q.p0, htAdd P.p1 Q.p1⟩

/-- Multiplication in `RingHT[x]/(x² + c₁ x + c₂)`, reducing `x² = -c₁ x - c₂`. -/
def ptMul (P Q : ProjTan) : ProjTan :=
  let a0 := htMul P.p0 Q.p0
  let a1 := htAdd (htMul P.p0 Q.p1) (htMul P.p1 Q.p0)
  let a2 := htMul P.p1 Q.p1
  ⟨htSub a0 (htMul c2TCP2 a2), htSub a1 (htMul c1TCP2 a2)⟩

/-- Integer scalar multiplication in `ProjTan`. -/
def ptScale (k : Int) (P : ProjTan) : ProjTan :=
  ⟨htScale k P.p0, htScale k P.p1⟩

/-- Gysin pushforward `π_* : H*(ℙ(Tℂℙ²) × ℙ³) → H*(ℂℙ² × ℙ³)`, where `π_*(1) = 0, π_*(x) = 1`. -/
def gysinPush (P : ProjTan) : RingHT := P.p1

/-- Hypersurface `A₁` (node) Thom class: `u · c₂(T*ℂℙ² ⊗ E) = c₃(J¹(E))`. -/
def thomA1 (d : Int) : RingHT :=
  htMul (classU d) (critClass d)

/-- Hypersurface `A₂` (cusp) Thom class via `ℙ(Tℂℙ²)` pushforward:
    `u · c₂(T*ℂℙ² ⊗ E) · π_*[(2x + u)(u - c₁)]`. -/
def thomA2 (d : Int) : RingHT :=
  let u := classU d
  let hessK := ptMul (ptAdd (ptScale 2 ptX) (ptLift u)) (ptLift (htSub u c1TCP2))
  htMul (htMul u (critClass d)) (gysinPush hessK)

/-- Hypersurface `A₃` (tacnode) Thom class via `ℙ(Tℂℙ²)` pushforward:
    `u · c₂(T*ℂℙ² ⊗ E) · π_*[(2x + u)(u - c₁)(3x + u)]`. -/
def thomA3 (d : Int) : RingHT :=
  let u := classU d
  let hessK := ptMul (ptAdd (ptScale 2 ptX) (ptLift u)) (ptLift (htSub u c1TCP2))
  let jet3K := ptMul hessK (ptAdd (ptScale 3 ptX) (ptLift u))
  htMul (htMul u (critClass d)) (gysinPush jet3K)

/-- Main theorem for `mo-33741`:
1. Euler total Chern class of `Tℂℙ²`: `c(Tℂℙ²) = 1 + 3h + 3h²`.
2. Grothendieck relation on `ℙ(Tℂℙ²)`: `x² + c₁ x + c₂ = 0`, and the Gysin
   projection formula `π_*(π^*(A) · Q) = A · π_*(Q)` for all `A : RingHT`, `Q : ProjTan`.
3. `A₁` (node) Thom-polynomial enumeration: for every `d : Int`,
   `∫_{ℂℙ² × ℙ¹} thomA1 d = 3 * (d - 1) * (d - 1)`, with values `0, 3, 12` at `d = 1, 2, 3`.
4. `A₂` (cusp) Thom-polynomial enumeration: for every `d : Int`,
   `∫_{ℂℙ² × ℙ²} thomA2 d = 12 * (d - 1) * (d - 2)`, with values `0, 0, 24` at `d = 1, 2, 3`.
5. `A₃` (tacnode) Thom-polynomial enumeration: for every `d : Int`,
   `∫_{ℂℙ² × ℙ³} thomA3 d = 50 * d * d - 192 * d + 168`, with values `42, 200` at `d = 3, 4`. -/
theorem main :
    (chernTCP2 = ⟨1, 3, 3⟩) ∧
    (ptAdd (ptAdd (ptMul ptX ptX) (ptMul (ptLift c1TCP2) ptX)) (ptLift c2TCP2) = ptLift htZero) ∧
    (∀ (A : RingHT) (Q : ProjTan), gysinPush (ptMul (ptLift A) Q) = htMul A (gysinPush Q)) ∧
    (∀ d : Int, integrateHT ⟨1, by decide⟩ (thomA1 d) = 3 * (d - 1) * (d - 1)) ∧
    (integrateHT ⟨1, by decide⟩ (thomA1 1) = 0 ∧
     integrateHT ⟨1, by decide⟩ (thomA1 2) = 3 ∧
     integrateHT ⟨1, by decide⟩ (thomA1 3) = 12) ∧
    (∀ d : Int, integrateHT ⟨2, by decide⟩ (thomA2 d) = 12 * (d - 1) * (d - 2)) ∧
    (integrateHT ⟨2, by decide⟩ (thomA2 1) = 0 ∧
     integrateHT ⟨2, by decide⟩ (thomA2 2) = 0 ∧
     integrateHT ⟨2, by decide⟩ (thomA2 3) = 24) ∧
    (∀ d : Int, integrateHT ⟨3, by decide⟩ (thomA3 d) = 50 * d * d - 192 * d + 168) ∧
    (integrateHT ⟨3, by decide⟩ (thomA3 3) = 42 ∧
     integrateHT ⟨3, by decide⟩ (thomA3 4) = 200) := by
  sorry

end OMA.S_mo_33741
