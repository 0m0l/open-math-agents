import Mathlib

/-!
# Weighted projective plane symplectic reduction and Gromov-width volume bound

Source: https://mathoverflow.net/q/420411 (question body: Gromov width of the
weighted projective plane `ℂℙ(a, b, c)` obtained by symplectic reduction of
`ℂ^3` under `t · (z_0, z_1, z_2) = (t^a z_0, t^b z_1, t^c z_2)` for positive
integers `a, b, c`, and upper bounds on `sup {r : B^4(r) ↪ (X, ω_X)}`).

Formalized results:
1. Weighted `S^1` Hamiltonian moment map on `ℂ^3`:
   `μ(z) = (a |z_0|^2 + b |z_1|^2 + c |z_2|^2) / 2` is strictly invariant under
   `θ · z = (e^{i a θ} z_0, e^{i b θ} z_1, e^{i c θ} z_2)`, and the infinitesimal
   generator `X_μ(z) = (i a z_0, i b z_1, i c z_2)` obeys the exact Hamiltonian
   equation `ω_0(X_μ(z), w) = -dμ_z(w)` (i.e. `∑ Im(conj(i w_k z_k) v_k)` matches
   `∑ w_k Re(conj(z_k) v_k)`).
2. Weighted projective plane Delzant moment triangle
   `Δ_{a,b}(E) = {(t_0, t_1) ∈ ℝ^2 | 0 ≤ t_0, 0 ≤ t_1, a t_0 + b t_1 ≤ E}`:
   exact area `∫_0^{E/a} (E - a t_0) / b dt_0 = E^2 / (2 a b)`, and exact
   Gromov-width volume obstruction: any symplectic embedding of a 4-ball
   `B^4(r)` (with normalized volume `r^2 / 2`) into a 4-manifold of volume
   `E^2 / (2 a b)` satisfies `r ≤ E / √(a b)`, which at `a = b = c = 1` reduces
   to the sharp bound `r ≤ E`.
3. General `2n`-dimensional Darboux ball volume obstruction: `r^n / n! ≤ V`
   implies `r ≤ (n! V)^{1/n}`, and exact volume scaling `B^{2n}(λ r)` has volume
   `λ^n (r^n / n!)`.
4. Orbifold isotropy stabilizer arithmetic along coordinate strata: for any
   `s ∈ ℂ` and positive integers `b, c`, `s^b = 1 ∧ s^c = 1 ↔ s^{gcd(b, c)} = 1`.

Not formalized: holomorphic-curve / symplectic-capacity upper bounds sharper
than the volume bound on `ℂℙ(a, b, c) \ {3 orbifold points}`.

Credit: @yhay81
-/

namespace OMA.S_mo_420411

/-- Weighted `S^1` moment map `μ(z) = (a |z_0|^2 + b |z_1|^2 + c |z_2|^2) / 2` on `ℂ^3`. -/
noncomputable def wMoment (a b c : ℕ) (z : Fin 3 → ℂ) : ℝ :=
  ((a : ℝ) * Complex.normSq (z 0) + (b : ℝ) * Complex.normSq (z 1) +
    (c : ℝ) * Complex.normSq (z 2)) / 2

/-- Weighted `S^1` action `(e^{i a θ} z_0, e^{i b θ} z_1, e^{i c θ} z_2)` on `ℂ^3`. -/
noncomputable def wAct (a b c : ℕ) (θ : ℝ) (z : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![Complex.exp (Complex.I * ((a : ℝ) * θ : ℝ)) * z 0,
    Complex.exp (Complex.I * ((b : ℝ) * θ : ℝ)) * z 1,
    Complex.exp (Complex.I * ((c : ℝ) * θ : ℝ)) * z 2]

/-- Standard symplectic form `ω_0(u, v) = ∑ Im(conj(u_k) * v_k)` on `ℂ^3`. -/
noncomputable def stdSymp3 (u v : Fin 3 → ℂ) : ℝ :=
  ∑ k : Fin 3, (star (u k) * v k).im

/-- Weighted `S^1` moment map invariance and Hamiltonian equation, exact Delzant triangle area and Gromov-width volume bound, general `2n`-ball volume scaling, and orbifold isotropy gcd law. -/
theorem main : (∀ (a b c : ℕ) (θ : ℝ) (z v : Fin 3 → ℂ), wMoment a b c (wAct a b c θ z) = wMoment a b c z ∧ HasDerivAt (fun t : ℝ => wMoment a b c (fun k => z k + (t : ℂ) * v k)) (∑ k : Fin 3, (![(a : ℝ), (b : ℝ), (c : ℝ)] k) * (star (z k) * v k).re) 0 ∧ stdSymp3 (fun k => Complex.I * ((![(a : ℝ), (b : ℝ), (c : ℝ)] k : ℝ) : ℂ) * z k) v = -(∑ k : Fin 3, (![(a : ℝ), (b : ℝ), (c : ℝ)] k) * (star (z k) * v k).re)) ∧ (∀ (a b : ℕ) (E r : ℝ), 0 < a → 0 < b → 0 < E → 0 ≤ r → (∫ t in (0 : ℝ)..(E / (a : ℝ)), (E - (a : ℝ) * t) / (b : ℝ)) = E ^ 2 / (2 * (a : ℝ) * (b : ℝ)) ∧ (r ^ 2 / 2 ≤ E ^ 2 / (2 * (a : ℝ) * (b : ℝ)) → r ≤ E / Real.sqrt ((a : ℝ) * (b : ℝ))) ∧ (a = 1 → b = 1 → (r ^ 2 / 2 ≤ E ^ 2 / (2 * (a : ℝ) * (b : ℝ)) → r ≤ E))) ∧ (∀ (n : ℕ) (r lam V : ℝ), 0 < n → 0 ≤ r → 0 ≤ lam → 0 ≤ V → (lam * r) ^ n / (Nat.factorial n : ℝ) = lam ^ n * (r ^ n / (Nat.factorial n : ℝ)) ∧ (r ^ n / (Nat.factorial n : ℝ) ≤ V → r ≤ ((Nat.factorial n : ℝ) * V) ^ (1 / (n : ℝ)))) ∧ (∀ (s : ℂ) (b c : ℕ), (s ^ b = 1 ∧ s ^ c = 1) ↔ s ^ Nat.gcd b c = 1) := by sorry

end OMA.S_mo_420411
