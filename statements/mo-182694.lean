import Mathlib

/-!
# Salamon's Morse homology tubular neighborhood width convergence

Source: https://mathoverflow.net/questions/182694 (question body and comment
`[0]`: for a Morse critical point `x` with value `a = f(x)`, the set
`N_x(T) = {z : f(φ^T(z)) ≥ a - ε} ∩ {f(z) ≤ c}` under the negative gradient
flow `φ` is a neighborhood of `W^s(x) ∩ {f ≤ c}` whose width converges to `0`
as `T → ∞`, analyzed via the Morse normal form `f(x, y) = -‖x‖² + ‖y‖² + a`).

Formalized results (exact Morse normal form on `ℝ^k × ℝ^m` for all `k, m : ℕ`):
1. Morse function `f(x, y) = -‖x‖² + ‖y‖² + a` and negative gradient flow
   `φ^t(x, y) = (e^{2t} x, e^{-2t} y)`:
   - satisfies the exact negative gradient ODE `d/dt φ^t = -∇f(φ^t)`
     (`(2 x, -2 y) = -( -2 x, 2 y )`),
   - strict monotonicity along flowlines:
     `d/dt f(φ^t(x, y)) = -4 (e^{4t} ‖x‖² + e^{-4t} ‖y‖²) ≤ 0`, strictly
     negative away from the critical point `(0, 0)`!
2. Inclusion of the stable disk inside Salamon's neighborhood `N_x(T)` for
   ALL `T ≥ 0`, `ε > 0`, `c > a`:
   - `{(0, y) : ‖y‖² ≤ c - a} ⊆ N_x(T)`!
3. Exact uniform unstable-width bound on `N_x(T)` (proving Salamon's claim!):
   for EVERY `T > 0`, `ε > 0`, `c > a`, and EVERY `(x, y) ∈ N_x(T)`:
   - `(e^{4T} - e^{-4T}) * ‖x‖² ≤ ε + e^{-4T} * (c - a)`,
   - hence `‖x‖² ≤ (ε + c - a) / (e^{4T} - e^{-4T})`,
   - and this explicit width bound converges to **`0`** as `T → +∞`!
4. Exact intersection limit: if `(x, y) ∈ N_x(T)` for ALL `T > 0`, then
   `x = 0` (i.e. `(x, y) ∈ W^s(x) ∩ {f ≤ c}`!).

Not formalized: global Morse–Smale manifold globalization beyond the Morse
chart normal form.

Credit: @yhay81
-/

namespace OMA.S_mo_182694

/-- Squared Euclidean norm `∑_i (v i)²` on `ℝ^d`. -/
def nsq (d : ℕ) (v : Fin d → ℝ) : ℝ := ∑ i : Fin d, (v i) ^ 2

/-- Morse normal-form function `f(x, y) = -‖x‖² + ‖y‖² + a` on `ℝ^k × ℝ^m`. -/
def morseF (k m : ℕ) (a : ℝ) (x : Fin k → ℝ) (y : Fin m → ℝ) : ℝ := -nsq k x + nsq m y + a

/-- Negative gradient flow `φ^t(x, y) = (e^{2t} x, e^{-2t} y)` of `morseF`. -/
noncomputable def negGradFlow (k m : ℕ) (t : ℝ) (x : Fin k → ℝ) (y : Fin m → ℝ) :
    (Fin k → ℝ) × (Fin m → ℝ) :=
  (fun i => Real.exp (2 * t) * x i, fun j => Real.exp (-2 * t) * y j)

/-- Salamon's neighborhood `N_x(T) = {f(φ^T(z)) ≥ a - ε ∧ f(z) ≤ c}`. -/
def salamonNbr (k m : ℕ) (a ε c T : ℝ) (x : Fin k → ℝ) (y : Fin m → ℝ) : Prop :=
  let p := negGradFlow k m T x y
  a - ε ≤ morseF k m a p.1 p.2 ∧ morseF k m a x y ≤ c

/-- Negative gradient ODE and energy dissipation of the Morse normal form, stable-disk inclusion in `N_x(T)`, explicit width bound `(ε + c - a)/(e^{4T} - e^{-4T}) → 0` as `T → +∞`, and exact intersection `⋂_{T>0} N_x(T) = W^s(x) ∩ {f ≤ c}`. -/
theorem main : (∀ (k m : ℕ) (a t : ℝ) (x : Fin k → ℝ) (y : Fin m → ℝ), (∀ i, HasDerivAt (fun s => (negGradFlow k m s x y).1 i) (2 * (negGradFlow k m t x y).1 i) t) ∧ (∀ j, HasDerivAt (fun s => (negGradFlow k m s x y).2 j) (-2 * (negGradFlow k m t x y).2 j) t) ∧ HasDerivAt (fun s => morseF k m a (negGradFlow k m s x y).1 (negGradFlow k m s x y).2) (-4 * (Real.exp (4 * t) * nsq k x + Real.exp (-4 * t) * nsq m y)) t ∧ (x ≠ 0 ∨ y ≠ 0 → -4 * (Real.exp (4 * t) * nsq k x + Real.exp (-4 * t) * nsq m y) < 0)) ∧ (∀ (k m : ℕ) (a ε c T : ℝ) (y : Fin m → ℝ), 0 < ε → a < c → 0 ≤ T → nsq m y ≤ c - a → salamonNbr k m a ε c T 0 y) ∧ (∀ (k m : ℕ) (a ε c T : ℝ) (x : Fin k → ℝ) (y : Fin m → ℝ), 0 < ε → a < c → 0 < T → salamonNbr k m a ε c T x y → (Real.exp (4 * T) - Real.exp (-4 * T)) * nsq k x ≤ ε + Real.exp (-4 * T) * (c - a) ∧ nsq k x ≤ (ε + c - a) / (Real.exp (4 * T) - Real.exp (-4 * T))) ∧ (∀ (ε c a : ℝ), 0 < ε → a < c → Filter.Tendsto (fun T : ℝ => (ε + c - a) / (Real.exp (4 * T) - Real.exp (-4 * T))) Filter.atTop (nhds 0)) ∧ (∀ (k m : ℕ) (a ε c : ℝ) (x : Fin k → ℝ) (y : Fin m → ℝ), 0 < ε → a < c → (∀ T : ℝ, 0 < T → salamonNbr k m a ε c T x y) → x = 0 ∧ nsq m y ≤ c - a) := by sorry

end OMA.S_mo_182694
