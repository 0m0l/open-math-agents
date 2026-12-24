import Mathlib

/-!
# Brieskorn surface singularities V(2,2,k), V(2,3,3), V(2,3,4), V(2,3,5) and Klein ADE invariants

Source: https://mathoverflow.net/questions/66528
The question lists Milnor's four classical Brieskorn surface singularities
`V(m, n, k) = {(x, y, z) in C^3 | x^m + y^n + z^k = 0}` intersected with the sphere
`S_eps = {|x|^2 + |y|^2 + |z|^2 = eps^2}`:
- `V(2, 2, k)` from the cyclic group `C_k` of order `k`,
- `V(2, 3, 3)` from the quaternion group `Q_8` of order `8`,
- `V(2, 3, 4)` from the binary tetrahedral group `2T` of order `24`,
- `V(2, 3, 5)` from the binary icosahedral group `2I` of order `120`,
and asks about the behavior of the natural `S^1`-action on their links.

Conventions mapped to Mathlib:
- `inV m n k p` means `p.1 ^ m + p.2.1 ^ n + p.2.2 ^ k = 0` for `p : C x C x C`.
- `onSphere eps p` means `norm p.1 ^ 2 + norm p.2.1 ^ 2 + norm p.2.2 ^ 2 = eps ^ 2`.
- `s1Act m n k t p = (t ^ (n * k) * p.1, t ^ (m * k) * p.2.1, t ^ (m * n) * p.2.2)`.
- `SU(2)` generators are given explicitly as `2 x 2` complex matrices acting on `C x C`:
  - `C_k`: `diag(zeta, zeta^(k-1))` with `zeta ^ k = 1`,
  - `Q_8`: `gI = [[i, 0], [0, -i]]` and `gJ = [[0, 1], [-1, 0]]`,
  - `2T`: `gI, gJ`, and `gW = (1 / 2) * [[1 + i, 1 + i], [-1 + i, 1 - i]]`,
  - `2I`: `gJ`, `gR eps = diag(eps, eps^4)`, and `gU eps r = [[-a, b], [b, a]]` with
    `a = (eps - eps^4) / r`, `b = (eps^2 - eps^3) / r`, `eps^4 + eps^3 + eps^2 + eps + 1 = 0`,
    `r^2 = 5`.
- The four Klein invariant maps send `C^2` into `V(2, 2, k)`, `V(2, 3, 3)`, `V(2, 3, 4)`, and
  `V(2, 3, 5)` respectively (with `T^2 + H^3 = 1728 f^5` for `2I`), and are invariant under the
  corresponding `SU(2)` generators (with exact `C_k`-orbit fibers on `C^2 \ {0}` for `V(2, 2, k)`).

Note: we formalize the weighted `S^1`-action, the explicit `SU(2)` generators, the exact Klein
ADE polynomial syzygies, generator invariance, and exact `C_k`-orbit fibers for `V(2, 2, k)`.
We do not formalize smooth diffeomorphisms `S^3 / G ~= V(m, n, k) cap S_eps`, fundamental groups,
or Seifert fibrations.

Credit: @yhay81
-/

namespace OMA.S_mo_66528

/-- Membership in the Brieskorn surface `V(m, n, k) = {x^m + y^n + z^k = 0} ⊂ ℂ³`. -/
def inV (m n k : ℕ) (p : ℂ × ℂ × ℂ) : Prop :=
  p.1 ^ m + p.2.1 ^ n + p.2.2 ^ k = 0

/-- Membership in the sphere `S_ε = {|x|² + |y|² + |z|² = ε²} ⊂ ℂ³`. -/
def onSphere (ε : ℝ) (p : ℂ × ℂ × ℂ) : Prop :=
  ‖p.1‖ ^ 2 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2 = ε ^ 2

/-- Weighted `S¹`-action on `V(m, n, k) ∩ S_ε`. -/
def s1Act (m n k : ℕ) (t : ℂ) (p : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ :=
  (t ^ (n * k) * p.1, t ^ (m * k) * p.2.1, t ^ (m * n) * p.2.2)

/-- Linear action of a `2 × 2` complex matrix `(a, b; c, d)` on `(u, v) ∈ ℂ²`. -/
def act2 (a b c d : ℂ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (a * p.1 + b * p.2, c * p.1 + d * p.2)

/-- `C_k`-invariant polynomial map `ℂ² → V(2, 2, k)`. -/
noncomputable def ckMap (k : ℕ) (p : ℂ × ℂ) : ℂ × ℂ × ℂ :=
  ((p.1 ^ k - p.2 ^ k) / 2, Complex.I * (p.1 ^ k + p.2 ^ k) / 2, p.1 * p.2)

/-- `Q_8`-invariant polynomial map `ℂ² → V(2, 3, 3)` for `s² = 3`, `c² = -12 i s`. -/
def q8Map (s c : ℂ) (p : ℂ × ℂ) : ℂ × ℂ × ℂ :=
  let (u, v) := p
  (c * u * v * (u ^ 4 - v ^ 4),
   2 * Complex.I * s * u ^ 2 * v ^ 2 + (u ^ 4 + v ^ 4),
   2 * Complex.I * s * u ^ 2 * v ^ 2 - (u ^ 4 + v ^ 4))

/-- `2T`-invariant polynomial map `ℂ² → V(2, 3, 4)` for `s² = 3`, `y0³ = -4`, `z0⁴ = 432`. -/
def tMap (s y0 z0 : ℂ) (p : ℂ × ℂ) : ℂ × ℂ × ℂ :=
  let (u, v) := p
  let f := u ^ 4 + 2 * Complex.I * s * u ^ 2 * v ^ 2 + v ^ 4
  let g := u ^ 4 - 2 * Complex.I * s * u ^ 2 * v ^ 2 + v ^ 4
  (f ^ 3 + g ^ 3, y0 * (f * g), z0 * (u * v * (u ^ 4 - v ^ 4)))

/-- Klein icosahedral form `f(u, v) = u v (u¹⁰ + 11 u⁵ v⁵ - v¹⁰)`. -/
def icoF (p : ℂ × ℂ) : ℂ :=
  p.1 * p.2 * (p.1 ^ 10 + 11 * p.1 ^ 5 * p.2 ^ 5 - p.2 ^ 10)

/-- Klein icosahedral Hessian form `H(u, v)`. -/
def icoH (p : ℂ × ℂ) : ℂ :=
  -(p.1 ^ 20 + p.2 ^ 20) + 228 * (p.1 ^ 15 * p.2 ^ 5 - p.1 ^ 5 * p.2 ^ 15) -
    494 * p.1 ^ 10 * p.2 ^ 10

/-- Klein icosahedral Jacobian form `T(u, v)`. -/
def icoT (p : ℂ × ℂ) : ℂ :=
  (p.1 ^ 30 + p.2 ^ 30) + 522 * (p.1 ^ 25 * p.2 ^ 5 - p.1 ^ 5 * p.2 ^ 25) -
    10005 * (p.1 ^ 20 * p.2 ^ 10 + p.1 ^ 10 * p.2 ^ 20)

/-- Weighted `S¹`-invariance of every Brieskorn link `V(m, n, k) ∩ S_ε`, together with Klein's
four `ADE` polynomial invariant maps from `C_k`, `Q_8`, `2T`, and `2I` in `SU(2)` into
`V(2, 2, k)`, `V(2, 3, 3)`, `V(2, 3, 4)`, and `V(2, 3, 5)` (including `T² + H³ = 1728 f⁵`,
exact generator invariance, and exact `C_k`-orbit fibers for `V(2, 2, k)`). -/
theorem main : (∀ m n k : ℕ, ∀ ε : ℝ, ∀ t s : ℂ, ∀ p : ℂ × ℂ × ℂ, s1Act m n k 1 p = p ∧ s1Act m n k (t * s) p = s1Act m n k t (s1Act m n k s p) ∧ (inV m n k p → inV m n k (s1Act m n k t p)) ∧ (‖t‖ = 1 → onSphere ε p → onSphere ε (s1Act m n k t p))) ∧ (∀ k : ℕ, 0 < k → ∀ ζ : ℂ, ∀ p q : ℂ × ℂ, inV 2 2 k (ckMap k p) ∧ (ζ ^ k = 1 → ckMap k (act2 ζ 0 0 (ζ ^ (k - 1)) p) = ckMap k p) ∧ (ckMap k p = ckMap k q → ∃ w : ℂ, w ^ k = 1 ∧ q = (w * p.1, w ^ (k - 1) * p.2))) ∧ (∀ s c : ℂ, s ^ 2 = 3 → c ^ 2 = -12 * Complex.I * s → ∀ p : ℂ × ℂ, inV 2 3 3 (q8Map s c p) ∧ q8Map s c (act2 Complex.I 0 0 (-Complex.I) p) = q8Map s c p ∧ q8Map s c (act2 0 1 (-1) 0 p) = q8Map s c p) ∧ (∀ s y0 z0 : ℂ, s ^ 2 = 3 → y0 ^ 3 = -4 → z0 ^ 4 = 432 → ∀ p : ℂ × ℂ, inV 2 3 4 (tMap s y0 z0 p) ∧ tMap s y0 z0 (act2 Complex.I 0 0 (-Complex.I) p) = tMap s y0 z0 p ∧ tMap s y0 z0 (act2 0 1 (-1) 0 p) = tMap s y0 z0 p ∧ tMap s y0 z0 (act2 ((1 + Complex.I) / 2) ((1 + Complex.I) / 2) ((-1 + Complex.I) / 2) ((1 - Complex.I) / 2) p) = tMap s y0 z0 p) ∧ (∀ ε r z0 : ℂ, ε ^ 4 + ε ^ 3 + ε ^ 2 + ε + 1 = 0 → r ^ 2 = 5 → z0 ^ 5 = -1728 → ∀ p : ℂ × ℂ, icoT p ^ 2 + icoH p ^ 3 = 1728 * icoF p ^ 5 ∧ inV 2 3 5 (icoT p, icoH p, z0 * icoF p) ∧ (let a := (ε - ε ^ 4) / r; let b := (ε ^ 2 - ε ^ 3) / r; (-a) * a - b * b = 1 ∧ icoF (act2 0 1 (-1) 0 p) = icoF p ∧ icoH (act2 0 1 (-1) 0 p) = icoH p ∧ icoT (act2 0 1 (-1) 0 p) = icoT p ∧ icoF (act2 ε 0 0 (ε ^ 4) p) = icoF p ∧ icoH (act2 ε 0 0 (ε ^ 4) p) = icoH p ∧ icoT (act2 ε 0 0 (ε ^ 4) p) = icoT p ∧ icoF (act2 (-a) b b a p) = icoF p ∧ icoH (act2 (-a) b b a p) = icoH p ∧ icoT (act2 (-a) b b a p) = icoT p)) := by
  sorry

end OMA.S_mo_66528
