import Mathlib

/-!
# Hyperkähler Twistor Sphere, `ζ`-Solitons, 3d Fueter Equation, and BPS Area Calibration

Source: https://arxiv.org/abs/2210.17001 (Pierrick Bousseau, "Holomorphic Floer theory and
Donaldson-Thomas theory", Section 3.1 `sec_hsg`, Section 3.2 `sec_hol_action`, Section 3.3
Lemma `lem_soliton` and Lemma `lem_instanton`, and Section 3.4 Lemma `lem_area`).

This statement formalizes the hyperkähler, twistor, variational, and calibration theorems of
Section 3 on any real inner product space `(V, g)` equipped with a compatible hyperkähler
structure `(I, J, K)` (linear operators satisfying `I² = J² = K² = IJK = -id` and preserving `g`):
1. **Twistor sphere (`sec_hsg`)**: Every `J_{a,b,c} = a I + b J + c K` with `a² + b² + c² = 1`
   satisfies `J_{a,b,c}² = -id`, preserves `g`, and is skew-adjoint for `g`.
2. **Equatorial Kähler form (`eq_omega_zeta`)**: For `Ω_I(u, v) = ω_J(u, v) + i ω_K(u, v)` and
   `ζ ∈ ℂ` with `‖ζ‖ = 1`, setting `J_ζ = (Re ζ) J + (Im ζ) K` and `ω_ζ(u, v) = g(J_ζ u, v)`:
   - `ω_ζ(u, v) = Re(ζ⁻¹ Ω_I(u, v)) = -g(u, J_ζ v)`;
   - `Ω_I` is skew-symmetric and `I`-complex-bilinear (`Ω_I(I u, v) = i Ω_I(u, v) = Ω_I(u, I v)`);
   - every `I`-holomorphic Lagrangian subspace (`Ω_I|_L = 0`) is `ω_ζ`-Lagrangian (`ω_ζ|_L = 0`).
3. **`ζ`-soliton equation (`lem_soliton`)**: For the path-space metric
   `g_P(ξ, η) = ∫ y in 0..1, g(ξ y, η y)` and action differential
   `dReW_ζ(u_y, ξ) = -∫ y in 0..1, ω_ζ(ξ y, u_y y)`, one has
   `dReW_ζ(u_y, ξ) = g_P(ξ, fun y => J_ζ (u_y y))`, so the gradient flow equation
   `u_x + J_ζ u_y = 0` holds iff `g_P(ξ, u_x) + dReW_ζ(u_y, ξ) = 0` for all continuous `ξ`.
4. **3d `ζ`-Fueter instanton equation (`lem_instanton`)**:
   - The `ζ`-instanton equation `u_t + I(u_x + J_ζ u_y) = 0` equals the 3d Dirac–Fueter equation
     `u_t + I u_x + J_{i ζ} u_y = 0` (since `I J_ζ = J_{i ζ}`).
   - It satisfies the exact pointwise Weitzenböck / BPS identity:
     `‖u_t + I(u_x + J_ζ u_y)‖² = ‖u_t‖² + ‖u_x‖² + ‖u_y‖² + 2 ω_I(u_x, u_t) + 2 ω_{iζ}(u_y, u_t) + 2 ω_ζ(u_y, u_x)`.
5. **BPS area calibration (`lem_area`)**:
   - Pointwise Wirtinger/energy bound: `ω_ζ(u_x, u_y) ≤ (‖u_x‖² + ‖u_y‖²) / 2`, with equality iff
     `u_x + J_ζ u_y = 0`.
   - For any `J_ζ`-holomorphic tangent pair (`u_x + J_ζ u_y = 0`), one has `‖u_x‖ = ‖u_y‖`,
     `g(u_x, u_y) = 0`, `Ω_I(u_x, u_y) = ζ * ‖u_y‖²`, and `ω_ζ(u_x, u_y) = √(‖u_x‖² ‖u_y‖² - g(u_x, u_y)²)`.
   - Integrated on `[a, b] × [0, 1]` for any continuous `J_ζ`-holomorphic strip with nonzero
     period `Z = ∫ x in a..b, ∫ y in 0..1, Ω_I(u_x x y, u_y x y)`:
     `ζ = Z / ‖Z‖` and `‖Z‖ = ∫ x in a..b, ∫ y in 0..1, √(‖u_x x y‖² ‖u_y x y‖² - g(u_x x y, u_y x y)²)`.

Not stated:
- Infinite-dimensional manifold structure of the path space `𝒫₀`, Fukaya/DT category equivalences,
  and the conjectural holomorphic Floer homology are not formalized here.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2210_17001

open scoped RealInnerProductSpace

/-- A compatible hyperkähler structure `(I, J, K)` on a real inner product space `V`. -/
def isHyperkahler {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (I J K : V →ₗ[ℝ] V) : Prop :=
  I.comp I = -LinearMap.id ∧
  J.comp J = -LinearMap.id ∧
  K.comp K = -LinearMap.id ∧
  I.comp (J.comp K) = -LinearMap.id ∧
  (∀ u v : V, ⟪I u, I v⟫ = ⟪u, v⟫) ∧
  (∀ u v : V, ⟪J u, J v⟫ = ⟪u, v⟫) ∧
  (∀ u v : V, ⟪K u, K v⟫ = ⟪u, v⟫)

/-- Kähler `2`-form `ω_A(u, v) = ⟪A u, v⟫`. -/
def kahlerForm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A : V →ₗ[ℝ] V) (u v : V) : ℝ :=
  ⟪A u, v⟫

/-- Holomorphic symplectic `2`-form `Ω_I = ω_J + i ω_K`. -/
noncomputable def holSymp {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (J K : V →ₗ[ℝ] V) (u v : V) : ℂ :=
  (kahlerForm J u v : ℂ) + Complex.I * (kahlerForm K u v : ℂ)

/-- Equatorial twistor complex structure `J_ζ = (Re ζ) J + (Im ζ) K`. -/
def twistorEq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (J K : V →ₗ[ℝ] V) (ζ : ℂ) : V →ₗ[ℝ] V :=
  ζ.re • J + ζ.im • K

/-- Hyperkähler twistor sphere, equatorial Kähler form, `ζ`-soliton, 3d Fueter equation,
    and BPS area calibration theorems from Bousseau (arXiv:2210.17001, Section 3). -/
theorem main :
    ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      (I J K : V →ₗ[ℝ] V), isHyperkahler I J K →
      -- (1) Twistor sphere: every unit combination a I + b J + c K is a compatible complex structure
      (∀ a b c : ℝ, a ^ 2 + b ^ 2 + c ^ 2 = 1 →
        let T := a • I + b • J + c • K
        T.comp T = -LinearMap.id ∧
        (∀ u v : V, ⟪T u, T v⟫ = ⟪u, v⟫) ∧
        (∀ u v : V, ⟪T u, v⟫ = -⟪u, T v⟫)) ∧
      -- (2) Equatorial Kähler form identity (eq_omega_zeta) & holomorphic symplectic properties
      (∀ ζ : ℂ, ‖ζ‖ = 1 →
        (∀ u v : V, kahlerForm (twistorEq J K ζ) u v = (ζ⁻¹ * holSymp J K u v).re) ∧
        (∀ u v : V, kahlerForm (twistorEq J K ζ) u v = -⟪u, twistorEq J K ζ v⟫) ∧
        (∀ L : Submodule ℝ V, (∀ u ∈ L, ∀ v ∈ L, holSymp J K u v = 0) →
          ∀ u ∈ L, ∀ v ∈ L, kahlerForm (twistorEq J K ζ) u v = 0)) ∧
      (∀ u v : V,
        holSymp J K u v = -holSymp J K v u ∧
        holSymp J K (I u) v = Complex.I * holSymp J K u v ∧
        holSymp J K u (I v) = Complex.I * holSymp J K u v) ∧
      -- (3) ζ-soliton equation (Lemma lem_soliton) on continuous paths [0, 1] → V
      (∀ (ζ : ℂ), ‖ζ‖ = 1 →
        ∀ (ux uy : ℝ → V), Continuous ux → Continuous uy →
          (∀ ξ : ℝ → V, Continuous ξ →
            -(∫ y in (0 : ℝ)..1, kahlerForm (twistorEq J K ζ) (ξ y) (uy y)) =
              ∫ y in (0 : ℝ)..1, ⟪ξ y, twistorEq J K ζ (uy y)⟫) ∧
          ((∀ ξ : ℝ → V, Continuous ξ →
              (∫ y in (0 : ℝ)..1, ⟪ξ y, ux y⟫) -
                (∫ y in (0 : ℝ)..1, kahlerForm (twistorEq J K ζ) (ξ y) (uy y)) = 0) ↔
           (∀ y ∈ Set.Icc (0 : ℝ) 1, ux y + twistorEq J K ζ (uy y) = 0))) ∧
      -- (4) 3d ζ-Fueter equation (Lemma lem_instanton) and pointwise Weitzenböck identity
      (∀ (ζ : ℂ), ‖ζ‖ = 1 →
        I.comp (twistorEq J K ζ) = twistorEq J K (Complex.I * ζ) ∧
        (∀ ut ux uy : V,
          ut + I (ux + twistorEq J K ζ uy) = ut + I ux + twistorEq J K (Complex.I * ζ) uy ∧
          ‖ut + I (ux + twistorEq J K ζ uy)‖ ^ 2 =
            ‖ut‖ ^ 2 + ‖ux‖ ^ 2 + ‖uy‖ ^ 2 +
            2 * kahlerForm I ux ut +
            2 * kahlerForm (twistorEq J K (Complex.I * ζ)) uy ut +
            2 * kahlerForm (twistorEq J K ζ) uy ux)) ∧
      -- (5) BPS area calibration (Lemma lem_area): pointwise & integrated
      (∀ (ζ : ℂ), ‖ζ‖ = 1 →
        (∀ ux uy : V,
          kahlerForm (twistorEq J K ζ) ux uy ≤ (‖ux‖ ^ 2 + ‖uy‖ ^ 2) / 2 ∧
          (kahlerForm (twistorEq J K ζ) ux uy = (‖ux‖ ^ 2 + ‖uy‖ ^ 2) / 2 ↔
            ux + twistorEq J K ζ uy = 0)) ∧
        (∀ ux uy : V, ux + twistorEq J K ζ uy = 0 →
          ‖ux‖ = ‖uy‖ ∧
          ⟪ux, uy⟫ = 0 ∧
          holSymp J K ux uy = ζ * ((‖uy‖ ^ 2 : ℝ) : ℂ) ∧
          kahlerForm (twistorEq J K ζ) ux uy =
            Real.sqrt (‖ux‖ ^ 2 * ‖uy‖ ^ 2 - ⟪ux, uy⟫ ^ 2)) ∧
        (∀ (a b : ℝ) (ux uy : ℝ → ℝ → V), a ≤ b →
          Continuous (fun p : ℝ × ℝ => ux p.1 p.2) →
          Continuous (fun p : ℝ × ℝ => uy p.1 p.2) →
          (∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc (0 : ℝ) 1,
            ux x y + twistorEq J K ζ (uy x y) = 0) →
          let Z := ∫ x in a..b, ∫ y in (0 : ℝ)..1, holSymp J K (ux x y) (uy x y)
          let area := ∫ x in a..b, ∫ y in (0 : ℝ)..1,
            Real.sqrt (‖ux x y‖ ^ 2 * ‖uy x y‖ ^ 2 - ⟪ux x y, uy x y⟫ ^ 2)
          Z = ζ * (area : ℂ) ∧ ‖Z‖ = area ∧ (Z ≠ 0 → ζ = Z / (‖Z‖ : ℂ)))) := by
  sorry

end OMA.S_arxiv_2210_17001
