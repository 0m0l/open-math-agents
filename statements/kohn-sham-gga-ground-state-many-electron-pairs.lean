import Mathlib

/-!
# Do Kohn-Sham GGA ground states exist for more than one electron pair?

Source: https://arxiv.org/abs/0809.5139
Credit: @nlhoahiep

Question, as the problem states it: "For finitely many nuclei, numbered by k, let z_k > 0,
R_k ∈ ℝ³, V(r) = −∑_k z_k/|r − R_k|, Z = ∑_k z_k, and J(ρ) = ½∬ρ(x)ρ(y)/|x−y| dx dy. For N_p ∈ ℕ
let K_{N_p} = {γ = γ* ∈ B(L²(ℝ³)) : 0 ≤ γ ≤ 1, Tr γ = N_p, Tr(−Δγ) < ∞}, let ρ_γ(x) = 2γ(x,x),
and define the extended spin-unpolarised Kohn-Sham energy with a generalised gradient approximation
by E(γ) = Tr(−Δγ) + ∫Vρ_γ + J(ρ_γ) + ∫_{ℝ³} h(ρ_γ, ½|∇√ρ_γ|²) dx. Here h(ρ,κ) is a C¹ function on
ℝ₊ × ℝ₊, twice differentiable in κ, such that: h(0,κ) = 0; ∂_ρh ≤ 0; there are
0 < β₋ ≤ β₊ < 2/3 with sup|∂_ρh|/(ρ^{β₋} + ρ^{β₊}) < ∞; there is 1 ≤ α < 3/2 with
limsup_{(ρ,κ)→(0⁺,0⁺)} h(ρ,κ)/ρ^α < 0; there are 0 < a ≤ b < ∞ with a ≤ 1 + ∂_κh ≤ b; and
1 + ∂_κh + 2κ∂²_κh ≥ 0 everywhere. Question. Is it true that for every such h, every choice of
nuclei and every integer N_p ≥ 2 with 2N_p ≤ Z, the infimum of E over K_{N_p} is attained?"

Conventions:
* `ℝ³ = EuclideanSpace ℝ (Fin 3)`; `ℝ₊ = [0, ∞)`. Partial derivatives of `h` are one-sided
  where needed: `derivWithin` on `[0, ∞)` in the relevant variable. "C¹ on ℝ₊ × ℝ₊" is
  `ContDiffOn ℝ 1` on the closed quadrant; "twice differentiable in κ" asks `∂_κh(ρ, ·)` to be
  differentiable on `[0, ∞)`. The sup bound and the limsup condition are taken over `ρ > 0`
  (resp. `ρ, κ > 0`), where the quotients are defined; the limsup being negative means
  `h(ρ,κ)/ρ^α ≤ −c` for some `c > 0` and all small positive `ρ, κ`.
* A density matrix `γ ∈ K_{N_p}` is encoded by the integral kernel `K x y` of its positive square
  root `γ^{1/2}` (Hilbert–Schmidt since `Tr γ < ∞`; conversely `K` determines `γ = (γ^{1/2})²`).
  `IsState K N` asks that `K` be square integrable and hermitian, that the operator `S` with kernel
  `K` be positive with `S² ≤ 1`, that `Tr γ = ∬|K|² = N`, and that `K` have weak `x`-derivatives
  in `L²` (`Tr(−Δγ) < ∞`). Then `γ(x,x) = ∫|K x y|² dy`, so `ρ_γ(x) = 2∫|K x y|² dy`, and
  `Tr(−Δγ) = ∬|∇_x K|²` (the infimum over weak gradients, which all agree).
* `∇√ρ_γ` is a weak gradient of `√ρ_γ` in `L²` (it exists for states of finite kinetic energy and
  all choices agree a.e.); the GGA term is the infimum over such gradients of the integral.
* Weak derivatives are tested against real `C¹` functions of compact support.

`main` states the positive answer. Its negation (an admissible `h`, nuclei and `N_p ≥ 2` with no
minimiser) answers it negatively.
-/

namespace OMA.S_kohn_sham_gga_ground_state_many_electron_pairs

open MeasureTheory Set

/-- Three-dimensional space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- `∂_ρ h` (one-sided at `ρ = 0`). -/
noncomputable def dRho (h : ℝ → ℝ → ℝ) (ρ κ : ℝ) : ℝ := derivWithin (fun r => h r κ) (Ici 0) ρ

/-- `∂_κ h` (one-sided at `κ = 0`). -/
noncomputable def dKappa (h : ℝ → ℝ → ℝ) (ρ κ : ℝ) : ℝ := derivWithin (fun k => h ρ k) (Ici 0) κ

/-- `∂²_κ h`. -/
noncomputable def dKappa2 (h : ℝ → ℝ → ℝ) (ρ κ : ℝ) : ℝ :=
  derivWithin (fun k => dKappa h ρ k) (Ici 0) κ

/-- The admissible GGA functions `h`. -/
def IsAdmissibleGGA (h : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 (fun p : ℝ × ℝ => h p.1 p.2) (Ici 0 ×ˢ Ici 0) ∧
  (∀ ρ, 0 ≤ ρ → DifferentiableOn ℝ (fun k => dKappa h ρ k) (Ici 0)) ∧
  (∀ κ, 0 ≤ κ → h 0 κ = 0) ∧
  (∀ ρ κ, 0 ≤ ρ → 0 ≤ κ → dRho h ρ κ ≤ 0) ∧
  (∃ βm βp : ℝ, 0 < βm ∧ βm ≤ βp ∧ βp < 2 / 3 ∧ ∃ C : ℝ, ∀ ρ κ, 0 < ρ → 0 ≤ κ →
    |dRho h ρ κ| ≤ C * (ρ ^ βm + ρ ^ βp)) ∧
  (∃ α : ℝ, 1 ≤ α ∧ α < 3 / 2 ∧ ∃ c > 0, ∃ δ > 0, ∀ ρ κ, 0 < ρ → ρ < δ → 0 < κ → κ < δ →
    h ρ κ / ρ ^ α ≤ -c) ∧
  (∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ ρ κ, 0 ≤ ρ → 0 ≤ κ →
    a ≤ 1 + dKappa h ρ κ ∧ 1 + dKappa h ρ κ ≤ b) ∧
  (∀ ρ κ, 0 ≤ ρ → 0 ≤ κ → 0 ≤ 1 + dKappa h ρ κ + 2 * κ * dKappa2 h ρ κ)

/-- The nuclear potential `V(r) = −∑_k z_k / |r − R_k|`. -/
noncomputable def potential {m : ℕ} (z : Fin m → ℝ) (R : Fin m → E3) (r : E3) : ℝ :=
  -∑ k, z k / dist r (R k)

/-- The `x`-direction `a` in `ℝ³ × ℝ³`. -/
noncomputable def dirX (a : Fin 3) : E3 × E3 := (EuclideanSpace.single a 1, 0)

/-- `G a` is a weak derivative of `K` in the variable `x_a`. -/
def IsWeakGradX (K : E3 → E3 → ℂ) (G : Fin 3 → E3 → E3 → ℂ) : Prop :=
  ∀ φ : E3 × E3 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∀ a,
    ∫ p : E3 × E3, K p.1 p.2 * (fderiv ℝ φ p (dirX a) : ℂ) = -∫ p : E3 × E3, G a p.1 p.2 * (φ p : ℂ)

/-- `g` is a weak gradient of the real function `u` on `ℝ³`. -/
def IsWeakGrad (u : E3 → ℝ) (g : Fin 3 → E3 → ℝ) : Prop :=
  ∀ φ : E3 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∀ a,
    ∫ x, u x * fderiv ℝ φ x (EuclideanSpace.single a 1) = -∫ x, g a x * φ x

/-- The operator with kernel `K` applied to `f`. -/
noncomputable def apply (K : E3 → E3 → ℂ) (f : E3 → ℂ) : E3 → ℂ := fun x => ∫ y, K x y * f y

/-- `K` is the kernel of `γ^{1/2}` for some `γ ∈ K_N`. -/
def IsState (K : E3 → E3 → ℂ) (N : ℝ) : Prop :=
  MemLp (fun p : E3 × E3 => K p.1 p.2) 2 ∧
  (∀ᵐ p : E3 × E3, K p.2 p.1 = starRingEnd ℂ (K p.1 p.2)) ∧
  (∀ f : E3 → ℂ, MemLp f 2 →
    0 ≤ (∫ x, starRingEnd ℂ (f x) * apply K f x).re ∧
    ∫ x, ‖apply K f x‖ ^ 2 ≤ ∫ x, ‖f x‖ ^ 2) ∧
  ∫ p : E3 × E3, ‖K p.1 p.2‖ ^ 2 = N ∧
  ∃ G, (∀ a, MemLp (fun p : E3 × E3 => G a p.1 p.2) 2) ∧ IsWeakGradX K G

/-- `Tr(−Δγ) = ∬ |∇_x K|²`. -/
noncomputable def kinetic (K : E3 → E3 → ℂ) : ℝ :=
  sInf {e | ∃ G, (∀ a, MemLp (fun p : E3 × E3 => G a p.1 p.2) 2) ∧ IsWeakGradX K G ∧
    e = ∑ a, ∫ p : E3 × E3, ‖G a p.1 p.2‖ ^ 2}

/-- `ρ_γ(x) = 2 γ(x,x) = 2 ∫ |K x y|² dy`. -/
noncomputable def density (K : E3 → E3 → ℂ) (x : E3) : ℝ := 2 * ∫ y, ‖K x y‖ ^ 2

/-- `∫ h(ρ_γ, ½|∇√ρ_γ|²)`. -/
noncomputable def ggaTerm (h : ℝ → ℝ → ℝ) (K : E3 → E3 → ℂ) : ℝ :=
  sInf {e | ∃ g : Fin 3 → E3 → ℝ, (∀ a, MemLp (g a) 2) ∧
    IsWeakGrad (fun x => Real.sqrt (density K x)) g ∧
    e = ∫ x, h (density K x) ((1 / 2 : ℝ) * ∑ a, g a x ^ 2)}

/-- The extended Kohn-Sham GGA energy `E(γ)`. -/
noncomputable def energy (h : ℝ → ℝ → ℝ) {m : ℕ} (z : Fin m → ℝ) (R : Fin m → E3)
    (K : E3 → E3 → ℂ) : ℝ :=
  kinetic K + ∫ x, potential z R x * density K x +
    (1 / 2 : ℝ) * ∫ p : E3 × E3, density K p.1 * density K p.2 / dist p.1 p.2 + ggaTerm h K

/-- For `N_p ≥ 2` electron pairs with `2 N_p ≤ Z`, the GGA energy has a minimiser on `K_{N_p}`. -/
theorem main : ∀ h : ℝ → ℝ → ℝ, IsAdmissibleGGA h → ∀ (m : ℕ) (z : Fin m → ℝ) (R : Fin m → E3),
    (∀ k, 0 < z k) → ∀ Np : ℕ, 2 ≤ Np → (2 * Np : ℝ) ≤ ∑ k, z k →
      ∃ K, IsState K Np ∧ ∀ K', IsState K' Np → energy h z R K ≤ energy h z R K' := by
  sorry

end OMA.S_kohn_sham_gga_ground_state_many_electron_pairs
