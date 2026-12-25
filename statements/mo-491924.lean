import Mathlib

/-!
# Symplectic canonical class positivity, Hodge index reversed Cauchy–Schwarz, and torus obstruction

Source: https://mathoverflow.net/questions/491924 (question body and comments:
canonical class `K_X = -c₁(TX, J)` on a symplectic 4-manifold, Nakai–Moishezon
positivity `K_X^{dim Y} · Y > 0`, and comment `[1]` noting that a complex
torus has trivial canonical class `K = 0` so `K² = 0`).

Formalized results:
1. Hodge Index Theorem reversed Cauchy–Schwarz inequality on a Lorentzian
   intersection lattice `(ℝ^{1 + r}, Q)` with `Q(x, y) = x₀ y₀ - ∑_{i=1}^r x_i y_i`:
   for ANY two classes `K, L` in the positive cone (`Q(K, K) > 0`, `Q(L, L) > 0`,
   `K₀ > 0`, `L₀ > 0`):
   - `Q(K, L) > 0`,
   - `Q(K, K) * Q(L, L) ≤ Q(K, L)²`,
   - equality holds iff `K` and `L` are positively proportional!
2. Complex torus check (comment `[1]`):
   for `K = 0`, `Q(K, K) = 0` and `Q(K, Y) = 0` for every class `Y` (so `K`
   fails strict Nakai–Moishezon positivity `K² > 0` and `K · Y > 0`), while the
   cone contains nonzero ample-like classes `L = (1, 0)` with `Q(L, L) = 1 > 0`!
3. Nakai–Moishezon scaling homogeneity and convexity of the positive cone:
   - for all `m > 0` and `d ≥ 1`, `(m^d * I) > 0 ↔ I > 0`,
   - the positive cone `{x : Q(x, x) > 0 ∧ x₀ > 0}` is a convex cone (closed
     under positive linear combinations `a K + b L` with `a, b > 0`)!

Not formalized: Donaldson's symplectic submanifolds theorem, Auroux's vector
bundle analogue, and `J`-independence of symplectic canonical ampleness.

Credit: @yhay81
-/

namespace OMA.S_mo_491924

/-- Lorentzian Hodge-index intersection pairing `Q(x, y) = x₀ y₀ - ∑_{i=1}^r x_i y_i` on `ℝ × ℝ^r`. -/
def hodgeQ (r : ℕ) (x y : ℝ × (Fin r → ℝ)) : ℝ :=
  x.1 * y.1 - ∑ i : Fin r, x.2 i * y.2 i

/-- Positive cone `{x : Q(x, x) > 0 ∧ 0 < x₀}` (symplectic/Kähler cone model). -/
def posCone (r : ℕ) (x : ℝ × (Fin r → ℝ)) : Prop := 0 < hodgeQ r x x ∧ 0 < x.1

/-- Hodge-index reversed Cauchy–Schwarz inequality and proportionality rigidity on the positive cone, convexity of the positive cone, trivial-canonical-class obstruction on complex tori, and Nakai–Moishezon positive scaling homogeneity. -/
theorem main : (∀ (r : ℕ) (K L : ℝ × (Fin r → ℝ)), posCone r K → posCone r L → 0 < hodgeQ r K L ∧ hodgeQ r K K * hodgeQ r L L ≤ (hodgeQ r K L) ^ 2 ∧ (hodgeQ r K K * hodgeQ r L L = (hodgeQ r K L) ^ 2 ↔ ∃ c : ℝ, 0 < c ∧ L = (c * K.1, fun i => c * K.2 i))) ∧ (∀ (r : ℕ) (K L : ℝ × (Fin r → ℝ)) (a b : ℝ), posCone r K → posCone r L → 0 < a → 0 < b → posCone r (a * K.1 + b * L.1, fun i => a * K.2 i + b * L.2 i)) ∧ (∀ (r : ℕ) (Y : ℝ × (Fin r → ℝ)), let K0 : ℝ × (Fin r → ℝ) := (0, fun _ => 0); hodgeQ r K0 K0 = 0 ∧ hodgeQ r K0 Y = 0 ∧ ¬ posCone r K0 ∧ posCone r (1, fun _ => 0)) ∧ (∀ (m I : ℝ) (d : ℕ), 0 < m → 1 ≤ d → (0 < m ^ d * I ↔ 0 < I)) := by sorry

end OMA.S_mo_491924
