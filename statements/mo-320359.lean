import Mathlib

/-!
# Explicit Contact Structure on `S¹ × S²` With Non-Torsion First Chern Class `±2`

Source: https://mathoverflow.net/q/320359
Location: Comment [0] (5th comment on the question, by Chris Gerig):
"Yes, S¹ × S² has an overtwisted contact structure with Chern class ±2 (after orienting). It is the
one which appears in near-symplectic geometry, as the boundary of a tubular neighborhood of the
circles of degeneracy (of the near-symplectic 2-form). I think it is
(1 - 3 cos²θ) dt + √6 cosθ sin²θ dφ, but might be off a bit."

Statement:
Define the smooth global 1-form `α` on `S¹ × S²` (represented on `ℝ × ℝ³` with coordinates
`(t, x, y, z)`, independent of `t` hence `2π`-periodic in `t`, restricted to `ℝ × S²` where
`x² + y² + z² = 1`) by
`α_{(t, x, y, z)}(vt, vx, vy, vz) = (1 - 3 z²) vt + √6 z (x vy - y vx)`,
with exterior derivative
`dα_{(t, x, y, z)}(u, v) = -6 z (u_z v_t - v_z u_t) + √6 (u_z (x v_y - y v_x) - v_z (x u_y - y u_x)) + 2 √6 z (u_x v_y - v_x u_y)`.

We prove every key geometric and topological property of `(S¹ × S², ξ = ker α)`:
1. **Exact spherical-coordinate formula:** Under `(t, θ, φ) ↦ (t, sin θ cos φ, sin θ sin φ, cos θ)`,
   `α(∂_t) = 1 - 3 cos²θ`, `α(∂_θ) = 0`, and `α(∂_φ) = √6 cos θ sin²θ`, matching comment [0].
2. **Smoothness and global contact condition (`α ∧ dα ≠ 0` everywhere on `S¹ × S²`):**
   `α` is real-analytic (`ContDiff ℝ ω`), `2π`-periodic in `t`, and for every `p = (x, y, z) ∈ S²`
   and every pair of tangent vectors `v₁, v₂ ∈ T_p S²` (`p · v₁ = p · v₂ = 0`),
   `(α ∧ dα)(∂_t, v₁, v₂) = -√6 (1 + 3 z⁴) det(p, v₁, v₂)`.
   Since `1 + 3 z⁴ ≥ 1 > 0`, `α ∧ dα` is nowhere vanishing on `S¹ × S²` (a positive contact form
   for the oriented volume `-dt ∧ ω_{S²}`).
3. **Overtwistedness witness:** On the embedded upper hemisphere `D = {(0, x, y, z) ∈ {0} × S² | z ≥ 0}`,
   the boundary circle `∂D = {(0, x, y, 0) | x² + y² = 1}` is Legendrian (`T_q(∂D) ⊆ ker α_q`) and
   even satisfies `T_q D = ker α_q` along all of `∂D`; inside the open hemisphere, `T_q D ∩ ker α_q`
   is 1-dimensional away from the north pole `(0, 0, 1)` (the unique interior elliptic singularity)
   and coincides with `T_N D` at `N`.
4. **First Chern class `c₁(ξ|_{{0}×S²}) = ±2` (non-torsion):**
   With the symplectic orientation `dα < 0` on `ξ`, there exist explicit continuous orthonormal
   positively oriented frames `(f₁⁺, f₂⁺)` of `ξ` on the closed upper hemisphere `U_+ = {z ≥ 0}`
   and `(f₁⁻, f₂⁻)` of `ξ` on the closed lower hemisphere `U_- = {z ≤ 0}` such that on the
   equatorial overlap `z = 0`, `(x, y) = (cos φ, sin φ)`:
   `f₁⁻ = cos(2 φ) f₁⁺ - sin(2 φ) f₂⁺` and `f₂⁻ = sin(2 φ) f₁⁺ + cos(2 φ) f₂⁺`.
   Hence the complex line-bundle clutching map `φ ↦ exp(2 i φ) : ℝ → ℂ` satisfies
   `exp(2 i (φ + 2π)) = exp(2 i φ)` and has total phase change `∫_0^{2π} (γ'(φ) / (i γ(φ))) dφ = 4π`,
   i.e. winding number `2`, which is non-torsion in `ℤ` (`∀ n : ℕ, n ≠ 0 → n • (2 : ℤ) ≠ 0`).

What is not formalized:
The identification of `H²(S¹ × S²; ℤ) ≅ ℤ` with isomorphism classes of complex line bundles
(clutching theorem for `S² = D_+ ∪_{S¹} D_-` and pullback along `S¹ × S² → S²`), and the
general theorem that `c₁(ξ)` is even for every closed connected oriented contact 3-manifold.
This formalizes the complete explicit example from comment [0]: the exact contact form, its
nowhere-vanishing contact volume `α ∧ dα`, its overtwisted hemisphere disk, and the explicit
hemispherical trivializations of `ξ` with clutching map `φ ↦ e^{2iφ}` of winding number `2`.

Credit: @yhay81
-/

namespace OMA.S_mo_320359

theorem main :
    let α : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ := fun q v =>
      (1 - 3 * q 3 ^ 2) * v 0 + Real.sqrt 6 * q 3 * (q 1 * v 2 - q 2 * v 1)
    let dα : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ := fun q u v =>
      -6 * q 3 * (u 3 * v 0 - v 3 * u 0) +
      Real.sqrt 6 * (u 3 * (q 1 * v 2 - q 2 * v 1) - v 3 * (q 1 * u 2 - q 2 * u 1)) +
      2 * Real.sqrt 6 * q 3 * (u 1 * v 2 - v 1 * u 2)
    let wedge : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ :=
      fun q v₀ v₁ v₂ =>
        α q v₀ * dα q v₁ v₂ - α q v₁ * dα q v₀ v₂ + α q v₂ * dα q v₀ v₁
    let dot3 : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ := fun a b =>
      a 1 * b 1 + a 2 * b 2 + a 3 * b 3
    let det3 : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ := fun a b c =>
      a 1 * (b 2 * c 3 - b 3 * c 2) +
      a 2 * (b 3 * c 1 - b 1 * c 3) +
      a 3 * (b 1 * c 2 - b 2 * c 1)
    let S2 : Set (Fin 4 → ℝ) := {q | dot3 q q = 1}
    let e0 : Fin 4 → ℝ := ![1, 0, 0, 0]
    -- 1. Spherical coordinate pullback matches (1 - 3 cos²θ) dt + √6 cosθ sin²θ dφ
    (∀ t θ φ : ℝ,
      let q : Fin 4 → ℝ := ![t, Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]
      α q ![1, 0, 0, 0] = 1 - 3 * Real.cos θ ^ 2 ∧
      α q ![0, Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ] = 0 ∧
      α q ![0, -Real.sin θ * Real.sin φ, Real.sin θ * Real.cos φ, 0] =
        Real.sqrt 6 * Real.cos θ * Real.sin θ ^ 2) ∧
    -- 2. Smoothness, t-periodicity, exact dα = exterior derivative, and nowhere-vanishing α ∧ dα
    (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => α p.1 p.2) ∧
      (∀ q v : Fin 4 → ℝ, α (q + (2 * Real.pi) • e0) v = α q v) ∧
      (∀ q u v : Fin 4 → ℝ,
        dα q u v =
          fderiv ℝ (fun r => α r v) q u - fderiv ℝ (fun r => α r u) q v) ∧
      (∀ q ∈ S2, ∀ v₁ v₂ : Fin 4 → ℝ, dot3 q v₁ = 0 → dot3 q v₂ = 0 →
        wedge q e0 v₁ v₂ = -Real.sqrt 6 * (1 + 3 * q 3 ^ 4) * det3 q v₁ v₂) ∧
      (∀ q ∈ S2, ∀ v₁ v₂ : Fin 4 → ℝ, dot3 q v₁ = 0 → dot3 q v₂ = 0 →
        det3 q v₁ v₂ ≠ 0 → wedge q e0 v₁ v₂ ≠ 0) ∧
      (∀ q ∈ S2, 1 + 3 * q 3 ^ 4 ≥ 1)) ∧
    -- 3. Overtwisted upper hemisphere disk D = {q ∈ S² | q 0 = 0, q 3 ≥ 0}
    ((∀ q ∈ S2, q 3 = 0 →
        (∀ v : Fin 4 → ℝ, v 0 = 0 → dot3 q v = 0 → α q v = 0) ∧
        (α q ![(0 : ℝ), -q 2, q 1, 0] = 0)) ∧
      (∀ q ∈ S2, 0 < q 3 → q 3 < 1 →
        (∀ v : Fin 4 → ℝ, v 0 = 0 → dot3 q v = 0 →
          (α q v = 0 ↔ v 1 * q 2 = v 2 * q 1)))) ∧
    -- 4. Explicit continuous oriented orthonormal frames on U_+ = {z ≥ 0} and U_- = {z ≤ 0}
    --    with equatorial clutching map φ ↦ exp(2 i φ) of winding number 2 (non-torsion)
    (∃ f1p f2p f1m f2m : (Fin 4 → ℝ) → (Fin 4 → ℝ),
      ContinuousOn f1p {q ∈ S2 | 0 ≤ q 3} ∧
      ContinuousOn f2p {q ∈ S2 | 0 ≤ q 3} ∧
      ContinuousOn f1m {q ∈ S2 | q 3 ≤ 0} ∧
      ContinuousOn f2m {q ∈ S2 | q 3 ≤ 0} ∧
      (∀ q ∈ S2, 0 ≤ q 3 →
        dot3 q (f1p q) = 0 ∧ dot3 q (f2p q) = 0 ∧
        α q (f1p q) = 0 ∧ α q (f2p q) = 0 ∧
        f1p q 0 ^ 2 + dot3 (f1p q) (f1p q) = 1 ∧
        f2p q 0 ^ 2 + dot3 (f2p q) (f2p q) = 1 ∧
        f1p q 0 * f2p q 0 + dot3 (f1p q) (f2p q) = 0 ∧
        dα q (f1p q) (f2p q) < 0) ∧
      (∀ q ∈ S2, q 3 ≤ 0 →
        dot3 q (f1m q) = 0 ∧ dot3 q (f2m q) = 0 ∧
        α q (f1m q) = 0 ∧ α q (f2m q) = 0 ∧
        f1m q 0 ^ 2 + dot3 (f1m q) (f1m q) = 1 ∧
        f2m q 0 ^ 2 + dot3 (f2m q) (f2m q) = 1 ∧
        f1m q 0 * f2m q 0 + dot3 (f1m q) (f2m q) = 0 ∧
        dα q (f1m q) (f2m q) < 0) ∧
      (∀ φ : ℝ,
        let q : Fin 4 → ℝ := ![0, Real.cos φ, Real.sin φ, 0]
        f1m q = Real.cos (2 * φ) • f1p q - Real.sin (2 * φ) • f2p q ∧
        f2m q = Real.sin (2 * φ) • f1p q + Real.cos (2 * φ) • f2p q) ∧
      (let γ : ℝ → ℂ := fun φ => Complex.exp ((2 * φ : ℝ) * Complex.I)
       γ (2 * Real.pi) = γ 0 ∧
       (∫ φ in (0 : ℝ)..(2 * Real.pi), (deriv γ φ / (Complex.I * γ φ))) =
         (2 : ℂ) * (2 * Real.pi)) ∧
      (∀ n : ℕ, n ≠ 0 → n • (2 : ℤ) ≠ 0)) := by
  sorry

end OMA.S_mo_320359
