import Mathlib

/-!
# Dirac quantization and Cartan–Maurer / Berry connection on ℂℙ¹ = S² = SU(2)/U(1)

Source: https://mathoverflow.net/q/137102 (comments [0] on the Cartan–Maurer connection
`A = -i u^* du` over `ℂℙ¹ = S² = SU(2)/U(1)`, the stereographic curvature integral
`∫_{ℂℙ¹} dA = 2π`, and the equatorial `S¹` loop `u(φ) = (e^{iφ}, 0)ᵀ`).

The question (rewritten by David Speyer) asks how to compute the integral of a closed 2-form `η`
on a Grassmannian `G(k, n)` that pulls back to `dω` on `SU(n)` by integrating `ω` over a cycle.
In the comments, the `ℂℙ¹ = S² = SU(2)/U(1)` case is explained explicitly via the unit spinor
connection `A = -i u^* du` (which is only locally defined on `ℂℙ¹`, though its curvature `dA`
is globally defined and integrates to `2π`, giving the Dirac quantization rule) and via the
equatorial `S¹` loop `u(φ) = (e^{iφ}, 0)ᵀ`.

In real stereographic coordinates `(x, y) ∈ ℝ²` (`r² = x² + y²`) on `ℂℙ¹ \ {∞}`, we define:
- northern normalized spinor section `uN(x, y) = (1 + r²)^{-1/2} (1, x + i y)ᵀ`;
- southern normalized spinor section `uS(x, y) = (1 + r²)^{-1/2} ((x - i y)/r, r)ᵀ` on `ℝ² \ {0}`;
- local connection 1-forms `AN = (AxN, AyN) = (-y/(1+r²), x/(1+r²))` and
  `AS = (AxS, AyS) = (y/(r²(1+r²)), -x/(r²(1+r²)))`;
- curvature density `F(x, y) = ∂_x AyN - ∂_y AxN`.

We formalize five exact results:
1. Unit-norm spinor sections and exact Cartan–Maurer formula: `‖uN(x,y)‖² = 1`, `‖uS(x,y)‖² = 1`
   on `ℝ² \ {0}`, and `(-i ∑_j conj(uN_j) ∂_a uN_j).re = A_a N` (and `.im = 0`) for `a ∈ {x, y}`.
2. Gauge invariance of curvature: on `ℝ²`, `F(x, y) = 2 / (1 + x² + y²)²`, and on `ℝ² \ {0}`,
   `∂_x AyS - ∂_y AxS = F(x, y)` (so `dAN = dAS` is a globally defined curvature 2-form on `ℂℙ¹`).
3. Transition function and exact equatorial Stokes identity: on `ℝ² \ {0}`,
   `AN - AS = (-y/r², x/r²) = dφ`, and along the unit circle `γ(φ) = (cos φ, sin φ)`,
   `∫_0^{2π} AN(γ(φ)) · γ'(φ) dφ = π`, `∫_0^{2π} AS(γ(φ)) · γ'(φ) dφ = -π`, and
   `∫_0^{2π} (AN - AS)(γ(φ)) · γ'(φ) dφ = 2π`.
4. Exact stereographic curvature integrals: in polar coordinates,
   `∫_0^{2π} ∫_0^1 F(r cos φ, r sin φ) r dr dφ = π` (northern hemisphere),
   `∫_0^{2π} ∫_0^∞ F(r cos φ, r sin φ) r dr dφ = 2π` (Dirac quantization over all of `ℂℙ¹`),
   matching `∮_{S¹} (AN - AS) = 2π` (hence `F` is NOT globally exact on `ℂℙ¹`).
5. Circle loop `u(φ) = (e^{iφ}, 0)ᵀ`: `‖u(φ)‖² = 1`, `-i (conj(u₁) u₁' + conj(u₂) u₂') = 1`,
   and its line integral over `[0, 2π]` equals `2π`.

What is not stated: higher-dimensional Grassmannians `G(k, n)` or general principal bundle
Chern–Weil theory.

Credit: @yhay81
-/

namespace OMA.S_mo_137102

open scoped ComplexConjugate

theorem main :
    let r2 : ℝ → ℝ → ℝ := fun x y => x ^ 2 + y ^ 2
    let uN : ℝ → ℝ → Fin 2 → ℂ := fun x y =>
      ![((Real.sqrt (1 + r2 x y))⁻¹ : ℝ), (((Real.sqrt (1 + r2 x y))⁻¹ : ℝ) : ℂ) * ⟨x, y⟩]
    let uS : ℝ → ℝ → Fin 2 → ℂ := fun x y =>
      let s := Real.sqrt (r2 x y)
      let d := Real.sqrt (1 + r2 x y)
      ![(((d * s)⁻¹ : ℝ) : ℂ) * ⟨x, -y⟩, ((s / d : ℝ) : ℂ)]
    let AxN : ℝ → ℝ → ℝ := fun x y => -y / (1 + r2 x y)
    let AyN : ℝ → ℝ → ℝ := fun x y => x / (1 + r2 x y)
    let AxS : ℝ → ℝ → ℝ := fun x y => y / (r2 x y * (1 + r2 x y))
    let AyS : ℝ → ℝ → ℝ := fun x y => -x / (r2 x y * (1 + r2 x y))
    let F : ℝ → ℝ → ℝ := fun x y =>
      deriv (fun s => AyN s y) x - deriv (fun t => AxN x t) y
    -- 1. Unit spinors and Cartan–Maurer 1-form -i uN^* duN = AN (purely real).
    ((∀ x y : ℝ, Complex.normSq (uN x y 0) + Complex.normSq (uN x y 1) = 1) ∧
      (∀ x y : ℝ, r2 x y ≠ 0 → Complex.normSq (uS x y 0) + Complex.normSq (uS x y 1) = 1) ∧
      (∀ x y : ℝ,
        -Complex.I *
            (conj (uN x y 0) * deriv (fun s => uN s y 0) x +
              conj (uN x y 1) * deriv (fun s => uN s y 1) x) = (AxN x y : ℂ) ∧
        -Complex.I *
            (conj (uN x y 0) * deriv (fun t => uN x t 0) y +
              conj (uN x y 1) * deriv (fun t => uN x t 1) y) = (AyN x y : ℂ))) ∧
    -- 2. Exact curvature formula and gauge invariance dAN = dAS on ℝ² \ {0}.
    ((∀ x y : ℝ, F x y = 2 / (1 + r2 x y) ^ 2) ∧
      (∀ x y : ℝ, r2 x y ≠ 0 →
        deriv (fun s => AyS s y) x - deriv (fun t => AxS x t) y = F x y)) ∧
    -- 3. Gauge transition AN - AS = dφ and equatorial S¹ line integrals.
    ((∀ x y : ℝ, r2 x y ≠ 0 →
        AxN x y - AxS x y = -y / r2 x y ∧ AyN x y - AyS x y = x / r2 x y) ∧
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        AxN (Real.cos φ) (Real.sin φ) * (-Real.sin φ) +
          AyN (Real.cos φ) (Real.sin φ) * Real.cos φ) = Real.pi ∧
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        AxS (Real.cos φ) (Real.sin φ) * (-Real.sin φ) +
          AyS (Real.cos φ) (Real.sin φ) * Real.cos φ) = -Real.pi ∧
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        (AxN (Real.cos φ) (Real.sin φ) - AxS (Real.cos φ) (Real.sin φ)) * (-Real.sin φ) +
          (AyN (Real.cos φ) (Real.sin φ) - AyS (Real.cos φ) (Real.sin φ)) * Real.cos φ) =
        2 * Real.pi) ∧
    -- 4. Stereographic curvature integrals: northern hemisphere π, full ℂℙ¹ 2π.
    ((∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ r in (0 : ℝ)..(1 : ℝ), F (r * Real.cos φ) (r * Real.sin φ) * r) = Real.pi ∧
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ r in Set.Ioi (0 : ℝ), F (r * Real.cos φ) (r * Real.sin φ) * r) = 2 * Real.pi) ∧
    -- 5. Loop u(φ) = (e^{iφ}, 0)ᵀ gives -i u^* u' = 1 and integral 2π.
    (let uloop : ℝ → Fin 2 → ℂ := fun φ => ![Complex.exp (Complex.I * φ), 0]
     (∀ φ : ℝ, Complex.normSq (uloop φ 0) + Complex.normSq (uloop φ 1) = 1) ∧
     (∀ φ : ℝ,
       -Complex.I *
         (conj (uloop φ 0) * deriv (fun s => uloop s 0) φ +
           conj (uloop φ 1) * deriv (fun s => uloop s 1) φ) = 1) ∧
     (∫ φ in (0 : ℝ)..(2 * Real.pi),
       (-Complex.I *
         (conj (uloop φ 0) * deriv (fun s => uloop s 0) φ +
           conj (uloop φ 1) * deriv (fun s => uloop s 1) φ)).re) = 2 * Real.pi) := by
  sorry

end OMA.S_mo_137102
