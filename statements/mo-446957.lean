import Mathlib

/-!
# Rabinowitz Floer homology action functional and critical-point equations

Source: https://mathoverflow.net/questions/446957 (question body: exact
symplectic manifold `(M, dλ)`, defining function `F`, unperturbed Rabinowitz
action functional `A_F(v, η) = -∫_{S¹} v*λ - η ∫_0^1 F(v(t)) dt`, and
time-dependent Hamiltonian perturbation `A_{F,H}`).

Formalized results (on `ℝ^{2n}` with standard symplectic form `ω` and
Liouville primitive `λ_z(w) = (1/2) ω(z, w)`, so `dλ = ω`):
1. Exact pointwise first variation of the Rabinowitz Lagrangian
   `L_F(v, v', η) = -λ_v(v') - η F(v)` and perturbed Lagrangian `L_{F,H}`:
   - `∂_η L_F = -F(v)`,
   - exact integration-by-parts identity for the `v`-variation:
     `-(1/2) (ω(δv, v') + ω(v, δv')) + d/dt ((1/2) ω(v, δv)) - η dF(v)(δv) = ω(v', δv) - η dF(v)(δv)`,
     and similarly `ω(v', δv) - η dF(v)(δv) - dH_t(v)(δv)` for `L_{F,H}`.
2. Integral first variation on `C¹` periodic loops on `[0, 1]`:
   - `d/ds|_{s=0} A_F(v, η + s) = -∫_0^1 F(v(t)) dt`,
   - if `v' = η X_F(v)` (`ω(v', w) = η dF(v)(w)`) and `∫_0^1 F(v(t)) dt = 0`,
     then the periodic `v`-variation vanishes identically and
     `A_F(v, η) = -∫_0^1 λ_v(η X_F(v)) dt` (generalizing to `A_{F,H}`!).
3. Exact critical-point family on `ℝ²` for the unit circle `F(x, y) = (x² + y² - 1)/2`:
   for every `k : ℤ`, setting `η = 2π k` and `v(t) = (cos(η t), -sin(η t))`,
   - `v(1) = v(0)` (1-periodic),
   - `F(v(t)) = 0` for all `t` (lies on `S¹`),
   - `ω₂(v'(t), w) = η (v(t) · w)` for all `w` (solves `v' = η X_F(v)`),
   - exact action value `A_F(v, 2π k) = π k`!

Not formalized: infinite-dimensional Morse-Bott/Morse Floer homology and
pair-of-pants product structures on Rabinowitz Floer homology.

Credit: @yhay81
-/

namespace OMA.S_mo_446957

/-- Standard real symplectic form on `ℝ^{2n}`. -/
noncomputable def sympR (n : ℕ) (u v : Fin (2 * n) → ℝ) : ℝ :=
  ∑ i : Fin n,
    (u ⟨2 * i.val, by omega⟩ * v ⟨2 * i.val + 1, by omega⟩ -
     u ⟨2 * i.val + 1, by omega⟩ * v ⟨2 * i.val, by omega⟩)

/-- Standard Liouville 1-form `λ_z(w) = (1/2) ω(z, w)` on `ℝ^{2n}`. -/
noncomputable def liouv (n : ℕ) (z w : Fin (2 * n) → ℝ) : ℝ := (1 / 2 : ℝ) * sympR n z w

/-- Rabinowitz action functional on a loop `v : ℝ → ℝ^{2n}` and multiplier `η : ℝ`. -/
noncomputable def rabAct (n : ℕ) (F : (Fin (2 * n) → ℝ) → ℝ) (v : ℝ → Fin (2 * n) → ℝ) (η : ℝ) : ℝ :=
  -(∫ t in (0 : ℝ)..1, liouv n (v t) (fun k => deriv (fun s => v s k) t)) -
    η * (∫ t in (0 : ℝ)..1, F (v t))

/-- Perturbed Rabinowitz action functional with time-dependent Hamiltonian `H`. -/
noncomputable def rabActH (n : ℕ) (F : (Fin (2 * n) → ℝ) → ℝ)
    (H : ℝ → (Fin (2 * n) → ℝ) → ℝ) (v : ℝ → Fin (2 * n) → ℝ) (η : ℝ) : ℝ :=
  rabAct n F v η - ∫ t in (0 : ℝ)..1, H t (v t)

/-- Circle defining function `F(x, y) = (x² + y² - 1) / 2` on `ℝ²`. -/
noncomputable def circleDef (z : Fin 2 → ℝ) : ℝ := ((z 0) ^ 2 + (z 1) ^ 2 - 1) / 2

/-- Closed Reeb orbit `v_k(t) = (cos(2π k t), -sin(2π k t))` of multiplicity `k`. -/
noncomputable def reebLoop (k : ℤ) (t : ℝ) : Fin 2 → ℝ :=
  ![Real.cos (2 * Real.pi * (k : ℝ) * t), -Real.sin (2 * Real.pi * (k : ℝ) * t)]

/-- Pointwise and integral first variations of the Rabinowitz action functional (unperturbed and perturbed), action formula at critical points, and exact closed Reeb orbit family on `S¹ ⊂ ℝ²` with action `π k`. -/
theorem main : (∀ (n : ℕ) (v v' δv δv' : Fin (2 * n) → ℝ) (η dF dH : ℝ), (-liouv n δv v' - liouv n v δv' - η * dF) + (liouv n v' δv + liouv n v δv') = sympR n v' δv - η * dF ∧ (-liouv n δv v' - liouv n v δv' - η * dF - dH) + (liouv n v' δv + liouv n v δv') = sympR n v' δv - η * dF - dH) ∧ (∀ (n : ℕ) (F : (Fin (2 * n) → ℝ) → ℝ) (v : ℝ → Fin (2 * n) → ℝ) (η : ℝ), HasDerivAt (fun s : ℝ => rabAct n F v (η + s)) (-(∫ t in (0 : ℝ)..1, F (v t))) 0 ∧ (∀ (H : ℝ → (Fin (2 * n) → ℝ) → ℝ), HasDerivAt (fun s : ℝ => rabActH n F H v (η + s)) (-(∫ t in (0 : ℝ)..1, F (v t))) 0)) ∧ (∀ (n : ℕ) (v δv : ℝ → Fin (2 * n) → ℝ), (∀ t ∈ Set.uIcc (0 : ℝ) 1, ∀ k : Fin (2 * n), DifferentiableAt ℝ (fun s => v s k) t ∧ DifferentiableAt ℝ (fun s => δv s k) t) → ContinuousOn (fun t => liouv n (fun k => deriv (fun s => v s k) t) (δv t) + liouv n (v t) (fun k => deriv (fun s => δv s k) t)) (Set.uIcc (0 : ℝ) 1) → ContinuousOn (fun t => sympR n (fun k => deriv (fun s => v s k) t) (δv t)) (Set.uIcc (0 : ℝ) 1) → v 1 = v 0 → δv 1 = δv 0 → (∫ t in (0 : ℝ)..1, (-(liouv n (δv t) (fun k => deriv (fun s => v s k) t)) - liouv n (v t) (fun k => deriv (fun s => δv s k) t))) = ∫ t in (0 : ℝ)..1, sympR n (fun k => deriv (fun s => v s k) t) (δv t)) ∧ (∀ (k : ℤ), let η : ℝ := 2 * Real.pi * (k : ℝ); reebLoop k 1 = reebLoop k 0 ∧ (∀ t : ℝ, circleDef (reebLoop k t) = 0) ∧ (∀ (t : ℝ) (w : Fin 2 → ℝ), sympR 1 (fun j => deriv (fun s => reebLoop k s j) t) w = η * (reebLoop k t 0 * w 0 + reebLoop k t 1 * w 1)) ∧ rabAct 1 circleDef (reebLoop k) η = Real.pi * (k : ℝ)) := by sorry

end OMA.S_mo_446957
