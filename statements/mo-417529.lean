import Mathlib.Tactic.Ring

/-!
# Dimensions of Centralizers in the Quantum Lie Algebra `sl_{2,q}` (mo-417529)

In the Lyubaschenko--Sudbery / Delius construction of the quantum Lie algebra `L = sl_{2,q}`
inside `U_q(sl_2)` (for `q` not a root of unity), `L` is the `3`-dimensional adjoint module
`V(2) = K X_+ + K H + K X_-` endowed with the unique (up to scalar) `U_q(sl_2)`-equivariant
bracket `[x, y]_q = ad_x(y)`.

In the classical limit `q = 1` (`char K != 2`), `ad_x(x) = 0` for all `x`, so `det(ad_x) = 0`
identically and the possible dimensions of `ker(ad_x)` are `{1, 3}` (never `0` and never `2`).
In the quantum regime (`q^4 != 1`), `[x, x]_q = -(q^4 - 1) b x` is generically nonzero and
`det(ad_x) = -q^2 (q^2 - 1) (q^2 + 1)^3 b (a c q - b^2)`, completely changing the centralizer
dimension spectrum from `{1, 3}` to `{0, 1, 3}`.

We formalize from first principles over an arbitrary field `K`:
1. **`U_q(sl_2)`-module structure and equivariance**: Define the spin-`1` representation
   `(actE, actF, actK, actKInv)` of `U_q(sl_2)` on `K^3` and the polynomial quantum bracket
   `qBracket q`, and prove exact `K`-, `E`-, and `F`-equivariance with respect to the coproduct
   `Delta(K) = K otimes K`, `Delta(E) = E otimes K + 1 otimes E`,
   `Delta(F) = F otimes 1 + K^{-1} otimes F`, as well as uniqueness of `qBracket q` up to scalar
   among all `U_q(sl_2)`-equivariant bilinear maps `K^3 x K^3 -> K^3` (for `q(q^2+1)(q^2-1) != 0`).
2. **Exact determinant and universal `dim ker(ad_x) <= 1` bound for `x != 0`**: Prove
   `detAd q x = -q^2 * (q^2 - 1) * (q^2 + 1)^3 * x.2 * (x.1 * x.3 * q - x.2^2)` and prove that
   for every `q` with `q * (q^2 + 1) != 0` and every `x != 0`, any two vectors `u, v` in
   `ker(ad_x)` have vanishing exterior product (`u wedge v = 0`), ruling out `dim ker(ad_x) = 2`
   in both the classical and quantum regimes.
3. **Classical limit (`q = 1`, `(2 : K) != 0`)**: `qBracket 1` is skew-symmetric and satisfies
   the Jacobi identity, `detAd 1 x = 0`, and for every `x != 0`, `ker(ad_x) = K * x` (exact
   dimension `1`), so the possible centralizer dimensions are `{1, 3}`.
4. **Complete quantum trichotomy (`q != 0`, `q^2 != 1`, `q^2 + 1 != 0`)**:
   - Exact self-bracket `qBracket q x x = (-(q^4 - 1) * x.2) • x`.
   - `dim ker(ad_x) = 3` iff `x = 0`.
   - `dim ker(ad_x) = 0` (`ker(ad_x) = {0}`, invertible `ad_x`) iff
     `x.2 != 0 /\ x.1 * x.3 * q != x.2^2`, realized explicitly by `H = (0, 1, 0)`.
   - `dim ker(ad_x) = 1` iff `x != 0 /\ x.2 * (x.1 * x.3 * q - x.2^2) = 0`, with explicit basis
     `x` on the hyperplane `x.2 = 0` (realized by `X_+ = (1, 0, 0)`) and the `q`-twisted basis
     `(x.1 * q^4, x.2 * q^2, x.3)` on the quantum cone `x.1 * x.3 * q = x.2^2` with `x.2 != 0`
     (realized by `(1, q, q)`, where `[x, x]_q != 0` yet `dim ker(ad_x) = 1`).
-/

namespace OMA.S_mo_417529

/-- Vector in the `3`-dimensional adjoint module `V(2) = K X_+ + K H + K X_-`. -/
abbrev Vec3 (K : Type) := K × K × K

/-- Componentwise addition on `Vec3 K`. -/
def vAdd {K : Type} [Add K] (u v : Vec3 K) : Vec3 K :=
  (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)

/-- Scalar multiplication on `Vec3 K`. -/
def vSmul {K : Type} [Mul K] (c : K) (u : Vec3 K) : Vec3 K :=
  (c * u.1, c * u.2.1, c * u.2.2)

/-- Zero vector in `Vec3 K`. -/
def vZero {K : Type} [Zero K] : Vec3 K :=
  (0, 0, 0)

/-- Basis vectors `X_+`, `H`, `X_-` of `sl_{2,q}`. -/
def ePlus {K : Type} [Zero K] [One K] : Vec3 K := (1, 0, 0)
def eCartan {K : Type} [Zero K] [One K] : Vec3 K := (0, 1, 0)
def eMinus {K : Type} [Zero K] [One K] : Vec3 K := (0, 0, 1)

/-- Action of `K` in `U_q(sl_2)` on `V(2)`: `diag(q^2, 1, q^{-2})`. -/
def actK {K : Type} [Field K] (q : K) (v : Vec3 K) : Vec3 K :=
  (q ^ 2 * v.1, v.2.1, (q ^ 2)⁻¹ * v.2.2)

/-- Action of `K^{-1}` in `U_q(sl_2)` on `V(2)`: `diag(q^{-2}, 1, q^2)`. -/
def actKInv {K : Type} [Field K] (q : K) (v : Vec3 K) : Vec3 K :=
  ((q ^ 2)⁻¹ * v.1, v.2.1, q ^ 2 * v.2.2)

/-- Action of `E` in `U_q(sl_2)` on `V(2)`. -/
def actE {K : Type} [Field K] (q : K) (v : Vec3 K) : Vec3 K :=
  ((q + q⁻¹) * v.2.1, v.2.2, 0)

/-- Action of `F` in `U_q(sl_2)` on `V(2)`. -/
def actF {K : Type} [Field K] (q : K) (v : Vec3 K) : Vec3 K :=
  (0, v.1, (q + q⁻¹) * v.2.1)

/-- The polynomial Lyubaschenko--Sudbery / Delius quantum Lie bracket `[x, y]_q = ad_x(y)` on
    `sl_{2,q}` (normalized to coincide identically with the classical `sl_2` bracket at `q = 1`). -/
def qBracket {K : Type} [CommRing K] (q : K) (x y : Vec3 K) : Vec3 K :=
  ((q ^ 2 + 1) * x.2.1 * y.1 - q ^ 2 * (q ^ 2 + 1) * x.1 * y.2.1,
   q ^ 3 * x.2.2 * y.1 + (1 - q ^ 4) * x.2.1 * y.2.1 - q ^ 3 * x.1 * y.2.2,
   (q ^ 2 + 1) * x.2.2 * y.2.1 - q ^ 2 * (q ^ 2 + 1) * x.2.1 * y.2.2)

/-- Determinant of the `3 x 3` linear operator `ad_x = qBracket q x`. -/
def detAd {K : Type} [CommRing K] (q : K) (x : Vec3 K) : K :=
  let a11 := (q ^ 2 + 1) * x.2.1
  let a12 := -(q ^ 2 * (q ^ 2 + 1) * x.1)
  let a21 := q ^ 3 * x.2.2
  let a22 := (1 - q ^ 4) * x.2.1
  let a23 := -(q ^ 3 * x.1)
  let a32 := (q ^ 2 + 1) * x.2.2
  let a33 := -(q ^ 2 * (q ^ 2 + 1) * x.2.1)
  a11 * (a22 * a33 - a23 * a32) - a12 * (a21 * a33)

/-- Bilinearity of a map `B : Vec3 K -> Vec3 K -> Vec3 K`. -/
def IsBilinear {K : Type} [Field K] (B : Vec3 K → Vec3 K → Vec3 K) : Prop :=
  (∀ u₁ u₂ v, B (vAdd u₁ u₂) v = vAdd (B u₁ v) (B u₂ v)) ∧
  (∀ c u v, B (vSmul c u) v = vSmul c (B u v)) ∧
  (∀ u v₁ v₂, B u (vAdd v₁ v₂) = vAdd (B u v₁) (B u v₂)) ∧
  (∀ c u v, B u (vSmul c v) = vSmul c (B u v))

/-- `U_q(sl_2)`-equivariance of a bracket `B : V(2) x V(2) -> V(2)` with respect to the standard
    coproduct `Delta(K) = K otimes K`, `Delta(E) = E otimes K + 1 otimes E`,
    `Delta(F) = F otimes 1 + K^{-1} otimes F`. -/
def IsUqEquivariant {K : Type} [Field K] (q : K) (B : Vec3 K → Vec3 K → Vec3 K) : Prop :=
  (∀ x y, B (actK q x) (actK q y) = actK q (B x y)) ∧
  (∀ x y, vAdd (B (actE q x) (actK q y)) (B x (actE q y)) = actE q (B x y)) ∧
  (∀ x y, vAdd (B (actF q x) y) (B (actKInv q x) (actF q y)) = actF q (B x y))

/-- Vanishing of the exterior product `u wedge v = 0` in `K^3` (linear dependence of `u, v`). -/
def WedgeZero {K : Type} [CommRing K] (u v : Vec3 K) : Prop :=
  u.1 * v.2.1 - u.2.1 * v.1 = 0 ∧
  u.1 * v.2.2 - u.2.2 * v.1 = 0 ∧
  u.2.1 * v.2.2 - u.2.2 * v.2.1 = 0

/-- The `q`-twisted kernel generator `(a q^4, b q^2, c)` on the quantum nilpotent cone
    `a c q = b^2`. -/
def twistedKerGen {K : Type} [CommRing K] (q : K) (x : Vec3 K) : Vec3 K :=
  (x.1 * q ^ 4, x.2.1 * q ^ 2, x.2.2)

theorem main :
    -- (1) U_q(sl_2)-equivariance and uniqueness (up to scalar) of qBracket q on V(2).
    (∀ (K : Type) [Field K] (q : K), q ≠ 0 →
      IsBilinear (qBracket q) ∧ IsUqEquivariant q (qBracket q)) ∧
    (∀ (K : Type) [Field K] (q : K) (B : Vec3 K → Vec3 K → Vec3 K),
      q ≠ 0 → q ^ 2 + 1 ≠ 0 → q ^ 2 ≠ 1 → q ^ 4 ≠ 1 → q ^ 4 + q ^ 2 + 1 ≠ 0 →
      IsBilinear B → IsUqEquivariant q B →
        ∃ lam : K, ∀ x y, B x y = vSmul lam (qBracket q x y)) ∧
    -- (2) Exact determinant formula and universal dim ker(ad_x) <= 1 for x != 0 (no dim 2).
    (∀ (K : Type) [CommRing K] (q : K) (x : Vec3 K),
      detAd q x = -(q ^ 2 * (q ^ 2 - 1) * (q ^ 2 + 1) ^ 3 * x.2.1 *
        (x.1 * x.2.2 * q - x.2.1 ^ 2))) ∧
    (∀ (K : Type) [Field K] (q : K) (x u v : Vec3 K),
      q ≠ 0 → q ^ 2 + 1 ≠ 0 → x ≠ vZero →
      qBracket q x u = vZero → qBracket q x v = vZero →
        WedgeZero u v) ∧
    -- (3) Classical limit (q = 1, 2 != 0): skew-symmetry, Jacobi identity, det = 0,
    --     and dim ker(ad_x) in {1, 3} (ker(ad_x) = K * x for all x != 0).
    (∀ (K : Type) [Field K], (2 : K) ≠ 0 →
      (∀ x y : Vec3 K, vAdd (qBracket (1 : K) x y) (qBracket (1 : K) y x) = vZero) ∧
      (∀ x y z : Vec3 K,
        vAdd (vAdd (qBracket (1 : K) x (qBracket (1 : K) y z))
                   (qBracket (1 : K) y (qBracket (1 : K) z x)))
             (qBracket (1 : K) z (qBracket (1 : K) x y)) = vZero) ∧
      (∀ x : Vec3 K, detAd (1 : K) x = 0) ∧
      (∀ x : Vec3 K, x ≠ vZero →
        ∀ v : Vec3 K, qBracket (1 : K) x v = vZero ↔ ∃ t : K, v = vSmul t x)) ∧
    -- (4) Quantum regime (q != 0, q^2 != 1, q^2 + 1 != 0):
    --     exact self-bracket and complete centralizer dimension classification {0, 1, 3}.
    (∀ (K : Type) [Field K] (q : K), q ≠ 0 → q ^ 2 ≠ 1 → q ^ 2 + 1 ≠ 0 →
      -- (4a) Exact self-bracket [x, x]_q = -(q^4 - 1) * x.2 * x
      (∀ x : Vec3 K, qBracket q x x = vSmul (-(q ^ 4 - 1) * x.2.1) x) ∧
      -- (4b) dim ker(ad_x) = 3 iff x = 0
      (∀ x : Vec3 K, (∀ v : Vec3 K, qBracket q x v = vZero) ↔ x = vZero) ∧
      -- (4c) dim ker(ad_x) = 0 (invertible ad_x) iff x.2 != 0 /\ x.1 * x.3 * q != x.2^2
      (∀ x : Vec3 K,
        (∀ v : Vec3 K, qBracket q x v = vZero → v = vZero) ↔
          (x.2.1 ≠ 0 ∧ x.1 * x.2.2 * q ≠ x.2.1 ^ 2)) ∧
      -- (4d) dim ker(ad_x) = 1 on the hyperplane x.2 = 0 (x != 0): ker(ad_x) = K * x
      (∀ x : Vec3 K, x ≠ vZero → x.2.1 = 0 →
        ∀ v : Vec3 K, qBracket q x v = vZero ↔ ∃ t : K, v = vSmul t x) ∧
      -- (4e) dim ker(ad_x) = 1 on the quantum cone x.1 * x.3 * q = x.2^2 (x.2 != 0):
      --      ker(ad_x) = K * twistedKerGen q x, while [x, x]_q != 0
      (∀ x : Vec3 K, x.2.1 ≠ 0 → x.1 * x.2.2 * q = x.2.1 ^ 2 →
        twistedKerGen q x ≠ vZero ∧
        qBracket q x x ≠ vZero ∧
        ∀ v : Vec3 K, qBracket q x v = vZero ↔ ∃ t : K, v = vSmul t (twistedKerGen q x)) ∧
      -- (4f) Explicit witnesses realizing all three nonzero/zero centralizer dimensions 0, 1, 3
      (∀ v : Vec3 K, qBracket q (eCartan : Vec3 K) v = vZero → v = vZero) ∧
      (∀ v : Vec3 K, qBracket q (ePlus : Vec3 K) v = vZero ↔ ∃ t : K, v = vSmul t ePlus) ∧
      (qBracket q (1, q, q) (1, q, q) ≠ vZero ∧
        ∀ v : Vec3 K, qBracket q (1, q, q) v = vZero ↔
          ∃ t : K, v = vSmul t (twistedKerGen q (1, q, q))) ∧
      (∀ v : Vec3 K, qBracket q (eMinus : Vec3 K) v = vZero ↔ ∃ t : K, v = vSmul t eMinus)) := by
  sorry

end OMA.S_mo_417529
