import Mathlib

/-!
# Lagrangian submanifolds, Dazord mean-curvature 1-form, and Clifford torus minimality

Source: https://mathoverflow.net/q/281510 (question body: monotone Lagrangian
submanifolds in Kähler–Einstein manifolds of positive scalar curvature,
Dazord's closed mean-curvature 1-form `α = ω(·, H)`, vanishing `[α] = 0` for
monotone Lagrangians, and Hamiltonian isotopy to minimal Lagrangians).

Formalized results:
1. Linear Lagrangian orthogonality: on `ℝ^{2n} = (Fin n → ℝ) × (Fin n → ℝ)`
   with standard `J(u, v) = (-v, u)` and `ω(u, v) = ⟨J u, v⟩`, any Lagrangian
   pair (`ω(u, v) = 0`) satisfies `⟨u, J v⟩ = 0`, and for any `u, v` with
   `ω(u, v) = 0`, the Pythagorean identity `‖u + J v‖^2 = ‖u‖^2 + ‖v‖^2` holds.
2. Standard Lagrangian product torus `T^{n+1}(r_0, ..., r_n) ⊂ ℂ^{n+1}`
   (`r_k > 0`, `z_k(θ) = r_k e^{i θ_k}`):
   - Exact Lagrangian vanishing `ω(e_j, e_k) = 0` and orthogonal tangent metric
     `⟨e_j, e_k⟩ = r_j^2 δ_{jk}` for `e_k(θ) = i r_k e^{i θ_k}`.
   - Exact mean curvature vector `H(θ) = -∑_k (1/r_k) e^{i θ_k} ∂_k` satisfies
     the exact Dazord 1-form pairing `α(e_k) = ω(e_k, H) = 1` for every `k` and
     every `θ`, so `α` has constant coefficients (`∂_{θ_j} α_k - ∂_{θ_k} α_j = 0`,
     closed!) and nonzero period `∫_0^{2π} α(e_k) dθ = 2 π ≠ 0` (hence never
     exact in `ℂ^{n+1}`!).
3. Projected mean-curvature 1-form in `ℂℙ^n` (modding out the Hopf fiber `i z`):
   setting `S = ∑ r_j^2` and `H_{proj} = H + ((n + 1) / S) z`:
   - Exact pairing `α_{ℂℙ^n}(e_k) = ω(e_k, H_{proj}) = 1 - (n + 1) r_k^2 / S`,
     with zero sum along the Hopf fiber `∑_k α_{ℂℙ^n}(e_k) = 0`.
   - Exact minimality equivalence: `(∀ k, α_{ℂℙ^n}(e_k) = 0) ↔ ∀ j k, r_j = r_k`
     (the monotone Clifford torus is the UNIQUE minimal product torus in `ℂℙ^n`!).

Not formalized: general Hamiltonian isotopy existence for arbitrary monotone
Lagrangian submanifolds in positive Kähler–Einstein manifolds.

Credit: @yhay81
-/

namespace OMA.S_mo_281510

/-- Euclidean inner product on `ℂ^n = (Fin n → ℝ) × (Fin n → ℝ)`. -/
noncomputable def cIp {n : ℕ} (u v : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  (∑ i : Fin n, u.1 i * v.1 i) + (∑ i : Fin n, u.2 i * v.2 i)

/-- Standard complex structure `J(u, v) = (-v, u)` on `ℝ^{2n}`. -/
noncomputable def cJ {n : ℕ} (u : (Fin n → ℝ) × (Fin n → ℝ)) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (-u.2, u.1)

/-- Standard symplectic form `ω(u, v) = ⟨J u, v⟩` on `ℝ^{2n}`. -/
noncomputable def cOmega {n : ℕ} (u v : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  cIp (cJ u) v

/-- Product-torus parametrization `z_k(θ) = r_k e^{i θ_k}` in `ℂ^n`. -/
noncomputable def torusPt {n : ℕ} (r θ : Fin n → ℝ) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (fun k => r k * Real.cos (θ k), fun k => r k * Real.sin (θ k))

/-- Coordinate tangent vector `e_k = i r_k e^{i θ_k}` of the product torus. -/
noncomputable def torusTan {n : ℕ} (r θ : Fin n → ℝ) (k : Fin n) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (Pi.single k (-r k * Real.sin (θ k)), Pi.single k (r k * Real.cos (θ k)))

/-- Ambient mean curvature vector `H = -∑_k (1/r_k) e^{i θ_k} ∂_k` of the product torus in `ℂ^n`. -/
noncomputable def torusH {n : ℕ} (r θ : Fin n → ℝ) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (fun k => -(Real.cos (θ k) / r k), fun k => -(Real.sin (θ k) / r k))

/-- Linear Lagrangian orthogonality, product-torus Dazord 1-form closedness and nonzero period in `ℂ^n`, and uniqueness of the Clifford torus as minimal product torus in `ℂℙ^n`. -/
theorem main : (∀ (n : ℕ) (u v : (Fin n → ℝ) × (Fin n → ℝ)), cOmega u v = 0 → cIp u (cJ v) = 0 ∧ cIp (u.1 + (cJ v).1, u.2 + (cJ v).2) (u.1 + (cJ v).1, u.2 + (cJ v).2) = cIp u u + cIp v v) ∧ (∀ (n : ℕ) (r θ : Fin (n + 1) → ℝ) (j k : Fin (n + 1)), (∀ i, 0 < r i) → cOmega (torusTan r θ j) (torusTan r θ k) = 0 ∧ cIp (torusTan r θ j) (torusTan r θ k) = (if j = k then r j ^ 2 else 0) ∧ cOmega (torusTan r θ k) (torusH r θ) = 1 ∧ (∫ t in (0 : ℝ)..(2 * Real.pi), cOmega (torusTan r (Function.update θ k t) k) (torusH r (Function.update θ k t))) = 2 * Real.pi ∧ let S := ∑ i : Fin (n + 1), r i ^ 2; let Hproj : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) := ((torusH r θ).1 + (((n + 1 : ℝ) / S) • (torusPt r θ).1), (torusH r θ).2 + (((n + 1 : ℝ) / S) • (torusPt r θ).2)); cOmega (torusTan r θ k) Hproj = 1 - ((n + 1 : ℝ) * r k ^ 2) / S) ∧ (∀ (n : ℕ) (r : Fin (n + 1) → ℝ), (∀ i, 0 < r i) → let S := ∑ i : Fin (n + 1), r i ^ 2; (∑ k : Fin (n + 1), (1 - ((n + 1 : ℝ) * r k ^ 2) / S) = 0) ∧ ((∀ k : Fin (n + 1), 1 - ((n + 1 : ℝ) * r k ^ 2) / S = 0) ↔ ∀ j k : Fin (n + 1), r j = r k)) := by sorry

end OMA.S_mo_281510
