import Mathlib

/-!
# Milnor fibration monodromy and A'Campo's Lefschetz trace formula for weighted homogeneous germs

Source: https://mathoverflow.net/questions/432791
- Question body: Studies the Milnor fibration `p : S_ε \ (H ∩ S_ε) → S^1`,
  `p(z) = P(z) / |P(z)|`, for a holomorphic germ `P : ℂ^{n+1} → ℂ` with `P(0) = 0`, and
  the geometric monodromy obtained by lifting `γ(t) = e^{2πi t}` along `p`.

Formalized as exact self-contained theorems:
1. Weighted homogeneous Milnor fibration and explicit monodromy lift:
   For any `m : ℕ`, positive integer weights `w : Fin m → ℕ`, positive degree `d : ℕ`, and
   weighted homogeneous `P : (Fin m → ℂ) → ℂ` (`∀ c z, P (fun i => c^(w i) * z i) = c^d * P z`):
   defining `milnorMap P z = P z / (‖P z‖ : ℂ)` and
   `monodromyFlow w d t z i = exp(2πi * w i * t / d) * z i`:
   - `‖milnorMap P z‖ = 1` whenever `P z ≠ 0`;
   - `monodromyFlow` preserves the Euclidean sphere `S_ε = {z | ∑ ‖z_i‖^2 = ε^2}` for all `t ∈ ℝ`;
   - `P (monodromyFlow w d t z) = exp(2πi * t) * P z` and
     `milnorMap P (monodromyFlow w d t z) = exp(2πi * t) * milnorMap P z` (exact lift of `γ(t)`);
   - at `t = 1`, `h = monodromyFlow w d 1` preserves every Milnor fiber `p^{-1}(θ)` and
     satisfies `h^d = id` (finite order dividing `d`).
2. Brieskorn-Pham polynomial `P(z) = ∑_{i ∈ Fin m} z_i^{a_i}` (`a_i ≥ 2`):
   - `P` is weighted homogeneous with `d = ∏ a_i` and `w_i = d / a_i`;
   - the time-1 monodromy is `h(z)_i = exp(2πi / a_i) * z_i`, preserving `S_ε` and `P`,
     and `h^k = id` (on all of `ℂ^m`) iff `∀ i, a_i ∣ k`, i.e., iff `Finset.lcm Finset.univ a ∣ k`!
3. A'Campo's vanishing Lefschetz trace for Brieskorn-Pham singularities (`m ≥ 1`, all `a_i ≥ 2`):
   - Sum of nontrivial `a`-th roots of unity: `∑_{j=1}^{a-1} exp(2πi j / a) = -1`;
   - Trace of the algebraic monodromy on `H_{m-1}(F)` (sum of all `∏ (a_i - 1)` eigenvalues
     `∏_i exp(2πi j_i / a_i)`, `1 ≤ j_i ≤ a_i - 1`) equals `(-1)^m`;
   - Total Lefschetz number `Λ(h) = 1 + (-1)^{m-1} * (-1)^m = 0` for all `m ≥ 1` and all `a_i ≥ 2`!

Not formalized: Milnor's fibration theorem for arbitrary non-weighted-homogeneous germs,
homotopy equivalence of the fiber to a bouquet of `μ` spheres, or resolution of singularities.

Credit: @yhay81
-/

namespace OMA.S_mo_432791

/-- The Milnor fibration map `z ↦ P(z) / |P(z)|`. -/
noncomputable def milnorMap {m : ℕ} (P : (Fin m → ℂ) → ℂ) (z : Fin m → ℂ) : ℂ :=
  P z / (‖P z‖ : ℂ)

/-- The geometric monodromy flow `t ↦ (z_i ↦ exp(2πi w_i t / d) z_i)`. -/
noncomputable def monodromyFlow {m : ℕ} (w : Fin m → ℕ) (d : ℕ) (t : ℝ) (z : Fin m → ℂ) :
    Fin m → ℂ :=
  fun i => Complex.exp (2 * Real.pi * Complex.I * ((w i : ℂ) * (t : ℂ) / (d : ℂ))) * z i

/-- Weighted homogeneity of degree `d` with weights `w`. -/
def IsWeightedHomog {m : ℕ} (w : Fin m → ℕ) (d : ℕ) (P : (Fin m → ℂ) → ℂ) : Prop :=
  ∀ (c : ℂ) (z : Fin m → ℂ), P (fun i => c ^ w i * z i) = c ^ d * P z

/-- Brieskorn-Pham polynomial `∑ z_i^{a_i}`. -/
def brieskornFun {m : ℕ} (a : Fin m → ℕ) (z : Fin m → ℂ) : ℂ :=
  ∑ i : Fin m, z i ^ a i

/-- Sum of monodromy eigenvalues on `H_{m-1}(F)` for `∑ z_i^{a_i}`. -/
noncomputable def brieskornMonodromyTrace {m : ℕ} (a : Fin m → ℕ) : ℂ :=
  ∑ j : (∀ i : Fin m, Fin (a i - 1)),
    ∏ i : Fin m, Complex.exp (2 * Real.pi * Complex.I * ((((j i).1 + 1 : ℕ) : ℂ) / (a i : ℂ)))

theorem main : (∀ (m : ℕ) (P : (Fin m → ℂ) → ℂ) (z : Fin m → ℂ), P z ≠ 0 → ‖milnorMap P z‖ = 1) ∧ (∀ (m : ℕ) (w : Fin m → ℕ) (d : ℕ) (t : ℝ) (z : Fin m → ℂ), ∑ i : Fin m, ‖monodromyFlow w d t z i‖ ^ 2 = ∑ i : Fin m, ‖z i‖ ^ 2) ∧ (∀ (m : ℕ) (w : Fin m → ℕ) (d : ℕ) (P : (Fin m → ℂ) → ℂ), 1 ≤ d → IsWeightedHomog w d P → ∀ (t : ℝ) (z : Fin m → ℂ), P (monodromyFlow w d t z) = Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) * P z ∧ (P z ≠ 0 → milnorMap P (monodromyFlow w d t z) = Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) * milnorMap P z)) ∧ (∀ (m : ℕ) (w : Fin m → ℕ) (d : ℕ), 1 ≤ d → ∀ (z : Fin m → ℂ), (monodromyFlow w d 1)^[d] z = z) ∧ (∀ (m : ℕ) (a : Fin m → ℕ), (∀ i, 1 ≤ a i) → IsWeightedHomog (fun i => (∏ j : Fin m, a j) / a i) (∏ j : Fin m, a j) (brieskornFun a)) ∧ (∀ (m : ℕ) (a : Fin m → ℕ) (k : ℕ), (∀ i, 1 ≤ a i) → ((∀ z : Fin m → ℂ, (fun (w : Fin m → ℂ) (i : Fin m) => Complex.exp (2 * Real.pi * Complex.I / (a i : ℂ)) * w i)^[k] z = z) ↔ (∀ i : Fin m, a i ∣ k))) ∧ (∀ (a : ℕ), 2 ≤ a → ∑ j : Fin (a - 1), Complex.exp (2 * Real.pi * Complex.I * (((j.1 + 1 : ℕ) : ℂ) / (a : ℂ))) = -1) ∧ (∀ (m : ℕ) (a : Fin m → ℕ), 1 ≤ m → (∀ i, 2 ≤ a i) → brieskornMonodromyTrace a = (-1 : ℂ) ^ m ∧ (1 : ℂ) + (-1 : ℂ) ^ (m - 1) * brieskornMonodromyTrace a = 0) := by sorry

end OMA.S_mo_432791
