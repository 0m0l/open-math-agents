import Mathlib

/-!
# Free boundary limit of tumor growth model with nutrient

Source: https://arxiv.org/abs/2003.10731 (Noemi David and Benoît Perthame), Theorem 1.1 /
Theorem 4.1 (complementarity relation).
Credit: @dr-jun

The compressible model, for `γ > 1`, in `ℝ^d × (0, ∞)`:

  `∂_t n - div (n ∇p) = n G(p, c)`,  `p = n^γ`,
  `∂_t c - Δc + n H(c) = (c_B - c) K(p)`.

Statement: for every family of weak solutions `(n_γ, c_γ)`, `γ > 1`, with initial data as in
Section 1 of the paper (including the compact support assumption of the main theorem), every
limit `(p_∞, c_∞)` of `(p_{γ_k}, c_{γ_k})` in `L¹(Q_T)` for all `T`, along a sequence
`γ_k → ∞`, satisfies the complementarity relation

  `∬ ( -|∇p_∞|² ζ - p_∞ ∇p_∞ · ∇ζ + p_∞ G(p_∞, c_∞) ζ ) = 0` for all test functions `ζ ∈ 𝒟(Q)`,

where `∇p_∞` is a weak spatial gradient, square integrable on every `Q_T`.

Reading choices:
* The theorem of the paper has two parts: convergence of a subsequence, strongly in `L¹(Q_T)`
  for the pressure and the nutrient, and the complementarity relation for the limit. This file
  states the second part, for every limit of that kind; it does not assert that a convergent
  subsequence exists.
* Functions of space-time are functions on `ℝ × ℝ^d` (time first).
* The inequalities on `G, H, K` are required for nonnegative arguments (the model's range).
* The paper writes `c⁰ - c_B ∈ L¹₊` and `c ∈ L^∞(0,T; L^p)`; since `0 ≤ c ≤ c_B` and
  `c → c_B` at infinity, these are read as statements about `c_B - c`.
* The limits `p_∞, c_∞` are measurable functions, as elements of `L¹` are in the paper
  (the seminorm `eLpNorm` alone does not force measurability of the limit).
* `(∂_t n)⁰` and `(∂_t c)⁰` are the right-hand sides of the equations evaluated on the initial
  data, in the weak sense.
-/

namespace OMA.S_arxiv_2003_10731

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- The space `ℝ^d`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Space-time `ℝ × ℝ^d`, time first. -/
abbrev ST (d : ℕ) := ℝ × E d

/-- The slab `Q_T = (0, T) × ℝ^d`. -/
def Q (d : ℕ) (T : ℝ) : Set (ST d) := Ioo (0 : ℝ) T ×ˢ (univ : Set (E d))

/-- Time derivative of a function of space-time. -/
noncomputable def dt {d : ℕ} (φ : ST d → ℝ) (z : ST d) : ℝ := fderiv ℝ φ z (1, 0)

/-- Spatial derivative of a function of space-time in the direction `v`. -/
noncomputable def dx {d : ℕ} (φ : ST d → ℝ) (z : ST d) (v : E d) : ℝ := fderiv ℝ φ z (0, v)

/-- The assumptions (2.1)-(2.3) on the reaction terms. -/
structure Reaction (G : ℝ → ℝ → ℝ) (H K : ℝ → ℝ) (β pH pB cB : ℝ) : Prop where
  beta_pos : 0 < β
  pH_pos : 0 < pH
  pB_pos : 0 < pB
  cB_pos : 0 < cB
  G_smooth : ContDiff ℝ ∞ (fun y : ℝ × ℝ => G y.1 y.2)
  H_smooth : ContDiff ℝ ∞ H
  K_smooth : ContDiff ℝ ∞ K
  G_decr : ∀ p c : ℝ, 0 ≤ p → 0 ≤ c → deriv (fun q => G q c) p < -β
  G_incr : ∀ p c : ℝ, 0 ≤ p → 0 ≤ c → 0 ≤ deriv (fun b => G p b) c
  G_homeostatic : ∀ p : ℝ, pH ≤ p → G p cB ≤ 0
  G_necrosis : ∀ p : ℝ, 0 ≤ p → ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 ≤ c → c < c₀ → G p c < 0
  K_decr : ∀ p : ℝ, 0 ≤ p → deriv K p ≤ 0
  K_range : ∀ p : ℝ, 0 ≤ p → 0 ≤ K p ∧ K p ≤ 1
  K_zero : ∀ p : ℝ, pB ≤ p → K p = 0
  H_incr : ∀ c : ℝ, 0 ≤ c → 0 ≤ deriv H c
  H_nonneg : ∀ c : ℝ, 0 ≤ c → 0 ≤ H c
  H_zero : H 0 = 0

/-- `g` is the weak gradient of `f` on `ℝ^d`. -/
def IsWeakGrad {d : ℕ} (f : E d → ℝ) (g : E d → E d) : Prop :=
  LocallyIntegrable f ∧ LocallyIntegrable g ∧
  ∀ ψ : E d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ v : E d,
    ∫ x, f x * fderiv ℝ ψ x v = -∫ x, inner ℝ (g x) v * ψ x

/-- `h` is the weak divergence of the vector field `F` on `ℝ^d`. -/
def IsWeakDiv {d : ℕ} (F : E d → E d) (h : E d → ℝ) : Prop :=
  LocallyIntegrable F ∧ LocallyIntegrable h ∧
  ∀ ψ : E d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    ∫ x, fderiv ℝ ψ x (F x) = -∫ x, h x * ψ x

/-- `g` is the weak spatial gradient of `f` on the slab `Q_T`. -/
def IsSpaceGrad {d : ℕ} (T : ℝ) (f : ST d → ℝ) (g : ST d → E d) : Prop :=
  ∀ φ : ST d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Q d T → ∀ v : E d,
    ∫ z in Q d T, f z * dx φ z v = -∫ z in Q d T, inner ℝ (g z) v * φ z

/-- `(n, c)`, with pressure `p = n^γ` and weak spatial gradients `gp = ∇p`, `gc = ∇c`, is a weak
solution on `(0, T)` with initial data `(n₀, c₀)` (Definition 1.1 of the paper). -/
structure IsWeakSolution {d : ℕ} (γ : ℝ) (G : ℝ → ℝ → ℝ) (H K : ℝ → ℝ) (cB T : ℝ)
    (n₀ c₀ : E d → ℝ) (n c : ST d → ℝ) (gp gc : ST d → E d) : Prop where
  n_meas : AEStronglyMeasurable n (volume.restrict (Q d T))
  c_meas : AEStronglyMeasurable c (volume.restrict (Q d T))
  n_nonneg : ∀ᵐ z ∂(volume.restrict (Q d T)), 0 ≤ n z
  n_bound : ∀ q : ℝ≥0∞, 1 ≤ q → ∃ M : ℝ≥0, ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
    eLpNorm (fun x : E d => n (t, x)) q volume ≤ M
  p_bound : ∀ q : ℝ≥0∞, 1 ≤ q → ∃ M : ℝ≥0, ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
    eLpNorm (fun x : E d => n (t, x) ^ γ) q volume ≤ M
  c_bound : ∀ q : ℝ≥0∞, 1 ≤ q → ∃ M : ℝ≥0, ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
    eLpNorm (fun x : E d => cB - c (t, x)) q volume ≤ M
  gp_L2 : MemLp gp 2 (volume.restrict (Q d T))
  gc_L2 : MemLp gc 2 (volume.restrict (Q d T))
  gp_grad : IsSpaceGrad T (fun z => n z ^ γ) gp
  gc_grad : IsSpaceGrad T c gc
  eq_n : ∀ φ : ST d → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
    tsupport φ ⊆ Iio T ×ˢ (univ : Set (E d)) →
    ∫ z in Q d T, (-(n z * dt φ z) + n z * dx φ z (gp z) - n z * G (n z ^ γ) (c z) * φ z)
      = ∫ x, n₀ x * φ (0, x)
  eq_c : ∀ φ : ST d → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
    tsupport φ ⊆ Iio T ×ˢ (univ : Set (E d)) →
    ∫ z in Q d T, (-(c z * dt φ z) + dx φ z (gc z) + n z * H (c z) * φ z
        - (cB - c z) * K (n z ^ γ) * φ z)
      = ∫ x, c₀ x * φ (0, x)

/-- The assumptions (1.8)-(1.12) on the family of initial data `(n₀ γ, c₀ γ)`, `γ > 1`, with
limits `(nLim, cLim)`, and the compact support assumption of the main theorem. -/
structure InitialFamily {d : ℕ} (G : ℝ → ℝ → ℝ) (H K : ℝ → ℝ) (pH cB : ℝ)
    (n₀ c₀ : ℝ → E d → ℝ) (nLim cLim : E d → ℝ) : Prop where
  n_meas : ∀ γ : ℝ, 1 < γ → AEStronglyMeasurable (n₀ γ) volume
  c_meas : ∀ γ : ℝ, 1 < γ → AEStronglyMeasurable (c₀ γ) volume
  n_range : ∀ γ : ℝ, 1 < γ → ∀ᵐ x : E d, 0 ≤ n₀ γ x ∧ n₀ γ x ≤ pH ^ (1 / γ)
  c_range : ∀ γ : ℝ, 1 < γ → ∀ᵐ x : E d, 0 ≤ c₀ γ x ∧ c₀ γ x ≤ cB
  nLim_integrable : Integrable nLim volume
  nLim_nonneg : ∀ᵐ x : E d, 0 ≤ nLim x
  cLim_integrable : Integrable (fun x => cB - cLim x) volume
  cLim_le : ∀ᵐ x : E d, cLim x ≤ cB
  n_conv : Tendsto (fun γ : ℝ => eLpNorm (fun x => n₀ γ x - nLim x) 1 volume) atTop (𝓝 0)
  c_conv : Tendsto (fun γ : ℝ => eLpNorm (fun x => c₀ γ x - cLim x) 1 volume) atTop (𝓝 0)
  support : ∃ R : ℝ, ∀ γ : ℝ, 1 < γ → ∀ x : E d, R < ‖x‖ → n₀ γ x = 0
  regular : ∃ C : ℝ≥0, ∀ γ : ℝ, 1 < γ → ∃ (gp gc : E d → E d) (lp lc dn : E d → ℝ),
    IsWeakGrad (fun x => n₀ γ x ^ γ) gp ∧ IsWeakDiv gp lp ∧
    IsWeakGrad (c₀ γ) gc ∧ IsWeakDiv gc lc ∧
    IsWeakDiv (fun x => n₀ γ x • gp x) dn ∧
    eLpNorm gp 2 volume + eLpNorm lp 2 volume ≤ C ∧
    eLpNorm (fun x => dn x + n₀ γ x * G (n₀ γ x ^ γ) (c₀ γ x)) 1 volume
      + eLpNorm (fun x => lc x - n₀ γ x * H (c₀ γ x) + (cB - c₀ γ x) * K (n₀ γ x ^ γ)) 1 volume
      ≤ C ∧
    eLpNorm gc 2 volume ≤ C

/-- The complementarity relation for the incompressible limit (Theorem 1.1 / Theorem 4.1). -/
theorem main :
    ∀ (d : ℕ) (G : ℝ → ℝ → ℝ) (H K : ℝ → ℝ) (β pH pB cB : ℝ)
      (n₀ c₀ : ℝ → E d → ℝ) (nLim cLim : E d → ℝ) (n c : ℝ → ST d → ℝ),
      0 < d →
      Reaction G H K β pH pB cB →
      InitialFamily G H K pH cB n₀ c₀ nLim cLim →
      (∀ γ : ℝ, 1 < γ → ∀ T : ℝ, 0 < T → ∃ gp gc : ST d → E d,
        IsWeakSolution γ G H K cB T (n₀ γ) (c₀ γ) (n γ) (c γ) gp gc) →
      ∀ (γs : ℕ → ℝ) (pInf cInf : ST d → ℝ),
        (∀ k, 1 < γs k) → Tendsto γs atTop atTop →
        AEStronglyMeasurable pInf (volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set (E d)))) →
        AEStronglyMeasurable cInf (volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set (E d)))) →
        (∀ T : ℝ, 0 < T → Tendsto
          (fun k => eLpNorm (fun z => n (γs k) z ^ γs k - pInf z) 1 (volume.restrict (Q d T)))
          atTop (𝓝 0)) →
        (∀ T : ℝ, 0 < T → Tendsto
          (fun k => eLpNorm (fun z => c (γs k) z - cInf z) 1 (volume.restrict (Q d T)))
          atTop (𝓝 0)) →
        ∃ g : ST d → E d,
          (∀ T : ℝ, 0 < T → MemLp g 2 (volume.restrict (Q d T)) ∧ IsSpaceGrad T pInf g) ∧
          ∀ ζ : ST d → ℝ, ContDiff ℝ ∞ ζ → HasCompactSupport ζ →
            tsupport ζ ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set (E d)) →
            ∫ z in Ioi (0 : ℝ) ×ˢ (univ : Set (E d)),
              (-(‖g z‖ ^ 2 * ζ z) - pInf z * dx ζ z (g z) + pInf z * G (pInf z) (cInf z) * ζ z)
              = 0 := by
  sorry

end OMA.S_arxiv_2003_10731
