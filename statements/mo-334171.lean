import Mathlib.Algebra.Ring.Defs

/-!
# Explicit deformation of the second Hirzebruch surface `F_2` to the smooth quadric `F_0` over `ℙ¹`

Formalization of `mo-334171`: does there exist a smooth projective 3-fold `X`
with a smooth fibration `π : X → ℙ¹` whose central fiber `π⁻¹(0)` is the second
Hirzebruch surface `F_2 = ℙ(O(2) ⊕ O)` and whose fiber `π⁻¹(t)` for every
`t ∈ ℙ¹ \ {0}` is the smooth quadric `F_0 = ℙ¹ × ℙ¹ = ℙ(O(1) ⊕ O(1))`, and is
such a 3-fold unique?

We give an explicit, constructive affirmative answer and an infinite family
`X_k = ℙ(E^(k)) → ℙ¹` (`k ≥ 1`) via rank-2 vector bundles `E^(k)` on
`ℙ¹_z × ℙ¹_t`:
1. **Explicit 4-chart transition family `M_k(z, t) = [[z², t^k z], [0, 1]]`**:
   - For every `s` (in particular `s = t^k`), `M(z, s)` has determinant `z²`
     and explicit inverse `M⁻¹(z⁻¹, s)` over `z · z⁻¹ = 1`, defining a rank-2
     vector bundle `E_s` on `ℙ¹_z` for all `s`.
   - At `t = 0` (`s = 0`), `M(z, 0) = diag(z², 1)` is the transition matrix of
     `O_{ℙ¹}(2) ⊕ O_{ℙ¹}`, whose projectivization is `F_2`.
   - For every `k ≥ 1` and every unit `t` (`t · t⁻¹ = 1`), the explicit gauge
     matrices `A_∞(z⁻¹, t^k) = [[1, 0], [z⁻¹, -t^k]]` (regular on `U_∞ = 𝔸¹_{z⁻¹}`
     with constant unit determinant `-t^k`) and
     `A_0(z, t^k, t⁻ᵏ) = [[0, 1], [t⁻ᵏ, -t⁻ᵏ z]]` (regular on `U_0 = 𝔸¹_z` with
     constant unit determinant `-t⁻ᵏ`) are invertible and satisfy the exact
     4-chart cocycle identity
     `A_∞(z⁻¹, t^k) · M(z, t^k) · A_0(z, t^k, t⁻ᵏ) = diag(z, z)`.
     This simultaneously shows that every fiber `t ≠ 0` is isomorphic to
     `O(1) ⊕ O(1)` (so `ℙ(E_t) ≅ F_0`), glues the family over `t = ∞` with
     fiber `F_0`, and produces a `k`-indexed family of such 3-folds (`k = 1`
     being the simplest).
2. **Genuine jump of fibers (`O(2) ⊕ O ≇ O(1) ⊕ O(1)`)**:
   over any nontrivial commutative ring `R` (`0 ≠ 1`), there do not exist
   `P(z⁻¹) ∈ M_2(R[z⁻¹])` and `B(z), Q(z) ∈ M_2(R[z])` with `B(0) Q(0) = I_2`
   and `P(z⁻¹) · diag(z², 1) = diag(z, z) · B(z)` in `R[z, z⁻¹]`.
-/

namespace OMA.S_mo_334171

/-- Multiplication of `2 × 2` matrices represented as `Fin 2 → Fin 2 → R`. -/
def matMul {R : Type} [CommRing R] (A B : Fin 2 → Fin 2 → R) : Fin 2 → Fin 2 → R :=
  fun i j => A i 0 * B 0 j + A i 1 * B 1 j

/-- The `2 × 2` identity matrix. -/
def matOne {R : Type} [CommRing R] : Fin 2 → Fin 2 → R :=
  fun i j => if i = j then 1 else 0

/-- Diagonal `2 × 2` matrix `diag(a, b)`. -/
def matDiag {R : Type} [CommRing R] (a b : R) : Fin 2 → Fin 2 → R :=
  fun i j =>
    if i = 0 ∧ j = 0 then a
    else if i = 1 ∧ j = 1 then b
    else 0

/-- Determinant of a `2 × 2` matrix. -/
def matDet {R : Type} [CommRing R] (A : Fin 2 → Fin 2 → R) : R :=
  A 0 0 * A 1 1 - A 0 1 * A 1 0

/-- Transition matrix `M(z, s) = [[z², s z], [0, 1]]` of the rank-2 bundle
degenerating `O(1) ⊕ O(1)` to `O(2) ⊕ O`. -/
def bundleTrans {R : Type} [CommRing R] (z s : R) : Fin 2 → Fin 2 → R :=
  fun i j =>
    if i = 0 ∧ j = 0 then z * z
    else if i = 0 ∧ j = 1 then s * z
    else if i = 1 ∧ j = 1 then 1
    else 0

/-- Explicit inverse `M⁻¹(z⁻¹, s) = [[z⁻², -s z⁻¹], [0, 1]]` on `U_0 ∩ U_∞`. -/
def bundleTransInv {R : Type} [CommRing R] (zInv s : R) : Fin 2 → Fin 2 → R :=
  fun i j =>
    if i = 0 ∧ j = 0 then zInv * zInv
    else if i = 0 ∧ j = 1 then -(s * zInv)
    else if i = 1 ∧ j = 1 then 1
    else 0

/-- Gauge matrix `A_∞(z⁻¹, s) = [[1, 0], [z⁻¹, -s]]` regular on `U_∞ = 𝔸¹_{z⁻¹}`. -/
def gaugeInf {R : Type} [CommRing R] (zInv s : R) : Fin 2 → Fin 2 → R :=
  fun i j =>
    if i = 0 ∧ j = 0 then 1
    else if i = 1 ∧ j = 0 then zInv
    else if i = 1 ∧ j = 1 then -s
    else 0

/-- Inverse of `A_∞(z⁻¹, s)` over `s · s⁻¹ = 1`: `[[1, 0], [s⁻¹ z⁻¹, -s⁻¹]]`. -/
def gaugeInfInv {R : Type} [CommRing R] (zInv sInv : R) : Fin 2 → Fin 2 → R :=
  fun i j =>
    if i = 0 ∧ j = 0 then 1
    else if i = 1 ∧ j = 0 then sInv * zInv
    else if i = 1 ∧ j = 1 then -sInv
    else 0

/-- Gauge matrix `A_0(z, s⁻¹) = [[0, 1], [s⁻¹, -s⁻¹ z]]` regular on `U_0 = 𝔸¹_z`. -/
def gaugeZero {R : Type} [CommRing R] (z sInv : R) : Fin 2 → Fin 2 → R :=
  fun i j =>
    if i = 0 ∧ j = 1 then 1
    else if i = 1 ∧ j = 0 then sInv
    else if i = 1 ∧ j = 1 then -(sInv * z)
    else 0

/-- Inverse of `A_0(z, s⁻¹)`: `[[z, s], [1, 0]]`. -/
def gaugeZeroInv {R : Type} [CommRing R] (z s : R) : Fin 2 → Fin 2 → R :=
  fun i j =>
    if i = 0 ∧ j = 0 then z
    else if i = 0 ∧ j = 1 then s
    else if i = 1 ∧ j = 0 then 1
    else 0

/-- Embed a polynomial `∑_{d ≥ 0} p(d) z^d` into Laurent series `ℤ → R`. -/
def asPosLaurent {R : Type} [CommRing R] (p : ℕ → R) : ℤ → R
  | Int.ofNat d => p d
  | Int.negSucc _ => 0

/-- Embed a polynomial in `z⁻¹`, `∑_{d ≥ 0} p(d) z^{-d}`, into Laurent series `ℤ → R`. -/
def asNegLaurent {R : Type} [CommRing R] (p : ℕ → R) : ℤ → R
  | Int.ofNat 0 => p 0
  | Int.ofNat (_ + 1) => 0
  | Int.negSucc d => p (d + 1)

/-- Multiplication of a Laurent series `f : ℤ → R` by `z^m`. -/
def shiftLaurent {R : Type} (m : ℤ) (f : ℤ → R) : ℤ → R :=
  fun n => f (n - m)

theorem main :
    (∀ {R : Type} [CommRing R] (z zInv s : R), z * zInv = 1 →
      matDet (bundleTrans z s) = z * z ∧
      matMul (bundleTrans z s) (bundleTransInv zInv s) = matOne ∧
      matMul (bundleTransInv zInv s) (bundleTrans z s) = matOne ∧
      bundleTrans z 0 = matDiag (z * z) 1) ∧
    (∀ {R : Type} [CommRing R] (k : ℕ) (z zInv t tInv : R),
      z * zInv = 1 → t * tInv = 1 →
      matDet (gaugeInf zInv (t ^ k)) = -(t ^ k) ∧
      matMul (gaugeInf zInv (t ^ k)) (gaugeInfInv zInv (tInv ^ k)) = matOne ∧
      matDet (gaugeZero z (tInv ^ k)) = -(tInv ^ k) ∧
      matMul (gaugeZero z (tInv ^ k)) (gaugeZeroInv z (t ^ k)) = matOne ∧
      matMul (matMul (gaugeInf zInv (t ^ k)) (bundleTrans z (t ^ k)))
        (gaugeZero z (tInv ^ k)) = matDiag z z) ∧
    (∀ {R : Type} [CommRing R], (0 : R) ≠ 1 →
      ¬ ∃ (p00 p01 p10 p11 b00 b01 b10 b11 q00 q01 q10 q11 : ℕ → R),
        shiftLaurent 2 (asNegLaurent p00) = shiftLaurent 1 (asPosLaurent b00) ∧
        asNegLaurent p01 = shiftLaurent 1 (asPosLaurent b01) ∧
        shiftLaurent 2 (asNegLaurent p10) = shiftLaurent 1 (asPosLaurent b10) ∧
        asNegLaurent p11 = shiftLaurent 1 (asPosLaurent b11) ∧
        matMul (fun i j => if i = 0 ∧ j = 0 then b00 0 else if i = 0 ∧ j = 1 then b01 0
          else if i = 1 ∧ j = 0 then b10 0 else b11 0)
          (fun i j => if i = 0 ∧ j = 0 then q00 0 else if i = 0 ∧ j = 1 then q01 0
          else if i = 1 ∧ j = 0 then q10 0 else q11 0) = matOne) := by
  sorry

end OMA.S_mo_334171
