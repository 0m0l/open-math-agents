import Mathlib

/-!
# Interpolation of some Sobolev spaces

Source: https://mathoverflow.net/questions/320667 (Saj_Eda, 2019; CC BY-SA).

Let $X_0 = L^2(0, 1)$, $X_1 = H^4(0, 1)$, and $X_2 = H^4(0, 1) \cap H^2_0(0, 1)$.
Given that the real interpolation space $(X_0, X_1)_{1/2, 2} = H^2(0, 1)$, the question asks
to identify $(X_0, X_2)_{1/2, 2}$, and specifically whether it equals $H^2_0(0, 1)$.

Conventions:
* $L^2(0, 1)$ is Mathlib's `Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))`.
* Test functions $C_c^\infty(0, 1)$ are smooth functions `φ : ℝ → ℝ` (`ContDiff ℝ (⊤ : ℕ∞) φ`)
  with compact support contained in the open interval `(0, 1)` (`tsupport φ ⊆ Set.Ioo 0 1`).
* Weak derivatives are defined via integration by parts against all test functions in
  $C_c^\infty(0, 1)$. $H^k(0, 1)$ consists of all $u \in L^2(0, 1)$ admitting weak
  derivatives in $L^2(0, 1)$ of all orders $j \le k$, equipped with the standard Sobolev
  Hilbert norm $\|u\|_{H^k} = (\sum_{j=0}^k \|u^{(j)}\|_{L^2}^2)^{1/2}$.
* $H^2_0(0, 1)$ is the closure of $C_c^\infty(0, 1)$ in $H^2(0, 1)$.
* $X_2 = H^4(0, 1) \cap H^2_0(0, 1)$, equipped with the $H^4(0, 1)$ norm.
* $(X_0, X_2)_{1/2, 2}$ is the standard Lions–Peetre real interpolation space defined via the
  Peetre $K$-functional $K(t, u) = \inf_{v \in X_2} (\|u - v\|_{L^2} + t \|v\|_{H^4})$ and
  interpolation norm $\|u\|_{(X_0, X_2)_{1/2, 2}} = (\int_0^\infty (t^{-1/2} K(t, u))^2 \,
  \frac{dt}{t})^{1/2}$.
-/

open MeasureTheory Filter Topology

namespace OMA.S_mo_320667

/-- Lebesgue measure restricted to the open unit interval `(0, 1)`. -/
noncomputable abbrev μ01 : Measure ℝ :=
  volume.restrict (Set.Ioo (0 : ℝ) 1)

/-- The Hilbert space $X_0 = L^2(0, 1)$. -/
abbrev L2_01 : Type := Lp ℝ 2 μ01

/-- Smooth compactly supported test functions on `(0, 1)`, i.e. $C_c^\infty(0, 1)$. -/
def IsTestFun (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Set.Ioo (0 : ℝ) 1

/-- Embed a test function `φ ∈ C_c^∞(0, 1)` into $L^2(0, 1)$. -/
noncomputable def ofTestFun (φ : ℝ → ℝ) (hφ : IsTestFun φ) : L2_01 :=
  ((hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1 (p := 2) (μ := volume)).restrict
    (Set.Ioo (0 : ℝ) 1)).toLp φ

/-- `v` is the `m`-th weak derivative of `u` on `(0, 1)`. -/
def HasWeakDeriv (m : ℕ) (u v : L2_01) : Prop :=
  ∀ φ : ℝ → ℝ, IsTestFun φ →
    ∫ x in Set.Ioo (0 : ℝ) 1, (u : ℝ → ℝ) x * iteratedDeriv m φ x =
    (-1 : ℝ) ^ m * ∫ x in Set.Ioo (0 : ℝ) 1, (v : ℝ → ℝ) x * φ x

/-- Canonical choice of the `m`-th weak derivative of `u` in $L^2(0, 1)$ (or `0` if none exists). -/
noncomputable def weakDeriv (m : ℕ) (u : L2_01) : L2_01 :=
  open Classical in
  if h : ∃ v : L2_01, HasWeakDeriv m u v then h.choose else 0

/-- Membership in the Sobolev space $H^k(0, 1)$. -/
def MemHk (k : ℕ) (u : L2_01) : Prop :=
  ∀ j : ℕ, j ≤ k → ∃ v : L2_01, HasWeakDeriv j u v

/-- The standard Hilbert-space Sobolev norm on $H^k(0, 1)$:
$\|u\|_{H^k} = \left(\sum_{j=0}^k \|u^{(j)}\|_{L^2}^2\right)^{1/2}$. -/
noncomputable def normHk (k : ℕ) (u : L2_01) : ℝ :=
  Real.sqrt (∑ j ∈ Finset.range (k + 1), ‖weakDeriv j u‖ ^ 2)

/-- Membership in $H^2_0(0, 1)$, defined as the closure of $C_c^\infty(0, 1)$ in $H^2(0, 1)$. -/
def MemH2_0 (u : L2_01) : Prop :=
  MemHk 2 u ∧ ∀ ε : ℝ, 0 < ε →
    ∃ (φ : ℝ → ℝ) (hφ : IsTestFun φ), normHk 2 (u - ofTestFun φ hφ) < ε

/-- Membership in $X_2 = H^4(0, 1) \cap H^2_0(0, 1)$. -/
def MemX2 (u : L2_01) : Prop :=
  MemHk 4 u ∧ MemH2_0 u

/-- The Peetre $K$-functional
$K(t, u; X_0, X_2) = \inf_{v \in X_2} \left(\|u - v\|_{L^2(0,1)} + t \|v\|_{H^4(0,1)}\right)$. -/
noncomputable def peetreK (t : ℝ) (u : L2_01) : ℝ :=
  sInf { r : ℝ | ∃ v : L2_01, MemX2 v ∧ r = ‖u - v‖ + t * normHk 4 v }

/-- The Lions–Peetre $(1/2, 2)$ real interpolation norm
$\|u\|_{(X_0, X_2)_{1/2, 2}} = \left(\int_0^\infty (t^{-1/2} K(t, u))^2 \, \frac{dt}{t}\right)^{1/2}$
in `ENNReal`. -/
noncomputable def interpNorm (u : L2_01) : ENNReal :=
  (∫⁻ t in Set.Ioi (0 : ℝ),
    ENNReal.ofReal ((t ^ (-(1 / 2 : ℝ)) * peetreK t u) ^ 2 / t)) ^ (1 / 2 : ℝ)

/-- Membership in the real interpolation space $(X_0, X_2)_{1/2, 2}$. -/
def MemInterp (u : L2_01) : Prop :=
  interpNorm u < ⊤

/-- The real interpolation space $(L^2(0, 1), H^4(0, 1) \cap H^2_0(0, 1))_{1/2, 2}$ equals
$H^2_0(0, 1)$, with equivalent norms. -/
theorem main :
    (∀ u : L2_01, MemInterp u ↔ MemH2_0 u) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ u : L2_01, MemH2_0 u →
        ENNReal.ofReal (c * normHk 2 u) ≤ interpNorm u ∧
        interpNorm u ≤ ENNReal.ofReal (C * normHk 2 u) := by
  sorry

end OMA.S_mo_320667
