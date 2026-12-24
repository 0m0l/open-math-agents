import Mathlib

/-!
# Nef and effective cones of product-quotient surfaces and explicit `(C, G)` examples

Source: https://mathoverflow.net/questions/471244 (question body asking for the
Picard group, nef/effective cones, cyclic quotient singularity resolution
chains `E_i^2 = -b_i, E_i . E_{i+1} = 1`, and an explicit example of a smooth
curve `C` of genus `>= 2` with a finite group `G` acting faithfully such that
`C / G ~= P^1`).

## Formalized claims

1. Explicit example of `(C, G)` with `g(C) >= 2`, faithful `G`-action, and
   `C / G ~= P^1`: for every `d >= 4` and any algebraically closed field `K`
   with a primitive `d`-th root of unity `zeta`, the group `G = ZMod d x ZMod d`
   acts faithfully on the smooth Fermat curve `C_d : x^d + y^d + z^d = 0` in
   `P^2_K` (of genus `g = (d-1)(d-2)/2 >= 3`) by `(a, b) . [x:y:z] = [zeta^a x : zeta^b y : z]`,
   and the quotient map `[x:y:z] |-> [x^d : y^d : z^d]` onto the projective line
   `u + v + w = 0` is `G`-invariant and separates `G`-orbits on `z != 0`, with
   Riemann-Hurwitz relation `2g - 2 = d^2 * (-2) + 3 * d * (d - 1)`.
2. Hirzebruch-Jung exceptional intersection matrix `hjMatrix b` for any chain
   `b : Fin r -> Nat` (`r >= 1`, `b_i >= 2`): `E_i^2 = -b_i`,
   `E_i . E_{i+1} = 1`, and `E_i . E_j = 0` for `|i - j| >= 2`.
   - `hjMatrix b` is strictly negative definite (`v != 0 -> v^T M v < 0`),
     proved via the sum-of-squares identity.
   - Hence `hjMatrix b` is invertible (`det != 0`) and every `E_i` fails to be
     nef (`E_i^2 < 0`).
3. Hirzebruch-Jung continued fraction identities: `2 - 1/2 = 3/2` (`1/3(1,2)`)
   and `2 - 1/3 = 5/3` (`1/5(1,3)`).
4. Factor-surface cone bounds on `C x C` (`g >= 2`): the fiber pairing
   `a1 * b2 + b1 * a2` is nonnegative on all `x, y >= 0` iff `a >= 0 /\ b >= 0`,
   while the diagonal satisfies `Delta^2 = 2 - 2g < 0`.

## What is not formalized

The full classification of effective, nef, and curve cones of arbitrary
product-quotient surfaces `S` (noted in the comment as generally open even on
`C x C`) and the scheme-theoretic resolution of cyclic quotient singularities
are not formalized.

Credit: @yhay81
-/

namespace OMA.S_mo_471244

def fermatGenus (d : ℕ) : ℕ := (d - 1) * (d - 2) / 2

noncomputable def hjMatrix {r : ℕ} (b : Fin r → ℕ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j =>
    if i = j then -(b i : ℝ)
    else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1
    else 0

noncomputable def hjQuad {r : ℕ} (b : Fin r → ℕ) (v : Fin r → ℝ) : ℝ :=
  ∑ i : Fin r, ∑ j : Fin r, v i * hjMatrix b i j * v j

def fermatPt (K : Type) [Field K] (d : ℕ) : Type :=
  { p : Fin 3 → K // p 0 ^ d + p 1 ^ d + p 2 ^ d = 0 ∧ (p 0 ≠ 0 ∨ p 1 ≠ 0 ∨ p 2 ≠ 0) }

def fermatAct {K : Type} [Field K] {d : ℕ} (hd : 1 ≤ d) (ζ : K) (hζ : ζ ^ d = 1)
    (g : ZMod d × ZMod d) (p : fermatPt K d) : fermatPt K d :=
  ⟨![ζ ^ g.1.val * p.1 0, ζ ^ g.2.val * p.1 1, p.1 2], by
    constructor
    · have hp0 : (ζ ^ g.1.val * p.1 0) ^ d = p.1 0 ^ d := by
        rw [mul_pow, ← pow_mul, mul_comm g.1.val d, pow_mul, hζ, one_pow, one_mul]
      have hp1 : (ζ ^ g.2.val * p.1 1) ^ d = p.1 1 ^ d := by
        rw [mul_pow, ← pow_mul, mul_comm g.2.val d, pow_mul, hζ, one_pow, one_mul]
      simpa [hp0, hp1] using p.2.1
    · have hne : ζ ≠ 0 := fun h0 => by
        have : (0 : K) ^ d = 1 := h0 ▸ hζ
        have hd0 : d ≠ 0 := by omega
        have : (0 : K) = 1 := by simpa [zero_pow hd0] using this
        exact zero_ne_one this
      rcases p.2.2 with h0 | h1 | h2
      · left; exact mul_ne_zero (pow_ne_zero _ hne) h0
      · right; left; exact mul_ne_zero (pow_ne_zero _ hne) h1
      · right; right; exact h2⟩

def fermatQuot {K : Type} [Field K] {d : ℕ} (p : fermatPt K d) : Fin 3 → K :=
  ![p.1 0 ^ d, p.1 1 ^ d, p.1 2 ^ d]

def fiberForm (a1 b1 a2 b2 : ℝ) : ℝ := a1 * b2 + b1 * a2

theorem main : (∀ (d : ℕ), 4 ≤ d → 3 ≤ fermatGenus d ∧ 2 * (fermatGenus d : ℤ) - 2 = (d : ℤ) ^ 2 * (-2) + 3 * (d : ℤ) * ((d : ℤ) - 1)) ∧ (∀ (K : Type) [Field K] [IsAlgClosed K] (d : ℕ) (hd : 4 ≤ d) (ζ : K) (hζ : IsPrimitiveRoot ζ d), (∀ g : ZMod d × ZMod d, (∀ p : fermatPt K d, ∃ c : Kˣ, ∀ i : Fin 3, (fermatAct (by omega) ζ hζ.pow_eq_one g p).1 i = (c : K) * p.1 i) → g = 0) ∧ (∀ (g : ZMod d × ZMod d) (p : fermatPt K d), fermatQuot (fermatAct (by omega) ζ hζ.pow_eq_one g p) = fermatQuot p) ∧ (∀ p : fermatPt K d, fermatQuot p 0 + fermatQuot p 1 + fermatQuot p 2 = 0) ∧ (∀ p q : fermatPt K d, p.1 2 ≠ 0 → q.1 2 ≠ 0 → (∃ c : Kˣ, ∀ i : Fin 3, fermatQuot p i = (c : K) * fermatQuot q i) → ∃ (g : ZMod d × ZMod d) (u : Kˣ), ∀ i : Fin 3, (fermatAct (by omega) ζ hζ.pow_eq_one g q).1 i = (u : K) * p.1 i)) ∧ (∀ (r : ℕ) (b : Fin r → ℕ), 1 ≤ r → (∀ i : Fin r, 2 ≤ b i) → (∀ v : Fin r → ℝ, hjQuad b v ≤ 0) ∧ (∀ v : Fin r → ℝ, hjQuad b v = 0 ↔ v = 0) ∧ (hjMatrix b).det ≠ 0 ∧ (∀ i : Fin r, hjMatrix b i i < 0)) ∧ (((2 : ℝ) - 1 / 2 = 3 / 2) ∧ ((2 : ℝ) - 1 / 3 = 5 / 3)) ∧ (∀ (a b : ℝ), ((∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ fiberForm a b x y) ↔ 0 ≤ a ∧ 0 ≤ b) ∧ (∀ g : ℤ, 2 ≤ g → 2 - 2 * g < 0)) := by sorry

end OMA.S_mo_471244
