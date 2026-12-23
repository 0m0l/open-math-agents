import Mathlib.Algebra.Field.Rat

/-!
# L-functions of residues of Eisenstein series on GL(n) (MO 275572)

By the Mœglin-Waldspurger classification of the discrete spectrum of `GL(n)`,
every non-cuspidal discrete automorphic representation `π = MW(τ, m)` with
`n = d * m` (`m ≥ 2`) arises as a residue of an Eisenstein series induced from
`m` copies of a cuspidal automorphic representation `τ` on `GL(d)`.

At each unramified place `v` with `r = q_v^{1/2}`, `π_v` is the Langlands
quotient whose Satake parameters are the Arthur `SL_2`-segment shifts
`α_i * r^{2j - (m - 1)}` (`0 ≤ i < d`, `0 ≤ j < m`). Consequently, its
L-function is NOT `L(s, τ)^m`, but the shifted product
`L(s, π) = ∏_{j=0}^{m-1} L(s + (m - 1)/2 - j, τ)`.

We formalize:
1. Exact factorization of the local reciprocal Euler factor of `π = MW(τ, m)`
   as the product of `m` shifted local reciprocal Euler factors of `τ`.
2. Antisymmetry `spehShift m (m - 1 - j) = -spehShift m j` and vanishing sum
   `∑_{j=0}^{m-1} spehShift m j = 0` of the Arthur shifts.
3. Automatic inheritance of the global completed L-function functional equation
   `Λ_π(s) = ε_π(s) * Λ_{π̃}(1 - s)` from that of `τ`.
4. Contrast with the naive guess `L(s, τ)^m`: agreement for `m = 1` (cuspidal)
   and strict disagreement for every `m ≥ 2`, witnessed by the shifted pole at
   `T = r^{1 - m}` (`s = (m - 1)/2`) for `τ = 1` on `GL(1)`.
-/

namespace OMA.S_mo_275572

/-- Finite product `f 0 * f 1 * ... * f (k - 1)` in a commutative ring. -/
def prodFin {R : Type} [CommRing R] : Nat → (Nat → R) → R
  | 0, _ => 1
  | k + 1, f => prodFin k f * f k

/-- Finite sum `f 0 + f 1 + ... + f (k - 1)` in a commutative ring. -/
def sumFin {R : Type} [CommRing R] : Nat → (Nat → R) → R
  | 0, _ => 0
  | k + 1, f => sumFin k f + f k

/-- The `j`-th Arthur `SL_2`-segment shift `(m - 1)/2 - j` for a Speh
representation `MW(τ, m)` of length `m`. -/
def spehShift (m j : Nat) : ℚ :=
  ((m - 1 : Nat) : ℚ) / 2 - (j : ℚ)

/-- Reciprocal local Euler factor `∏_{i=0}^{d-1} (1 - α_i * T)` of a
representation `τ` on `GL(d)` with Satake parameters `α` at `T = q_v^{-s}`. -/
def localEulerInv {K : Type} [Field K] (d : Nat) (α : Nat → K) (T : K) : K :=
  prodFin d (fun i => 1 - α i * T)

/-- Reciprocal local Euler factor of the Mœglin-Waldspurger Speh residue
`π = MW(τ, m)` on `GL(d * m)` with shifted Satake parameters
`α_i * r^{2j - (m - 1)}`, where `r = q_v^{1/2}`. -/
def spehEulerInv {K : Type} [Field K] (d m : Nat) (α : Nat → K) (r T : K) : K :=
  prodFin m (fun j =>
    prodFin d (fun i =>
      1 - (α i * r ^ (2 * (j : Int) - ((m - 1 : Nat) : Int))) * T))

/-- Completed global L-function `∏_{j=0}^{m-1} Λ(s + (m - 1)/2 - j)` of the
Speh residue `MW(τ, m)`. -/
def spehCompletedL {K : Type} [CommRing K] (m : Nat) (L : ℚ → K) (s : ℚ) : K :=
  prodFin m (fun j => L (s + spehShift m j))

/-- Mœglin-Waldspurger Speh L-function theorem for residues of Eisenstein
series on `GL(n)`:
1. Local Euler factor factorization `L_v(s, MW(τ, m)) = ∏_j L_v(s + (m-1)/2 - j, τ)`.
2. Reversal antisymmetry and vanishing sum of the shifts `spehShift m j`.
3. Functional equation inheritance for the completed L-function `spehCompletedL`.
4. Exact match with `L(s, τ)^m` at `m = 1`, and strict separation from `L(s, τ)^m`
   at the shifted pole `T = 2^{1 - m}` for every `m ≥ 2`. -/
theorem main :
    (∀ (K : Type) [Field K] (d m : Nat) (α : Nat → K) (r T : K),
      spehEulerInv d m α r T =
        prodFin m (fun j =>
          localEulerInv d α (r ^ (2 * (j : Int) - ((m - 1 : Nat) : Int)) * T))) ∧
    (∀ m j : Nat, j < m → spehShift m (m - 1 - j) = -spehShift m j) ∧
    (∀ m : Nat, 0 < m → sumFin m (fun j => spehShift m j) = 0) ∧
    (∀ (K : Type) [CommRing K] (m : Nat) (L Ldual eps : ℚ → K),
      (∀ s : ℚ, L s = eps s * Ldual (1 - s)) →
      ∀ s : ℚ,
        spehCompletedL m L s =
          spehCompletedL m eps s * spehCompletedL m Ldual (1 - s)) ∧
    (∀ (K : Type) [Field K] (d : Nat) (α : Nat → K) (r T : K),
      spehEulerInv d 1 α r T = (localEulerInv d α T) ^ 1) ∧
    (∀ m : Nat, 2 ≤ m →
      spehEulerInv 1 m (fun _ => (1 : ℚ)) (2 : ℚ) ((2 : ℚ) ^ (1 - (m : Int))) = 0 ∧
      (localEulerInv 1 (fun _ => (1 : ℚ)) ((2 : ℚ) ^ (1 - (m : Int)))) ^ m ≠ 0) := by
  sorry

end OMA.S_mo_275572
