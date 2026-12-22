import Mathlib.Analysis.PSeries

namespace OMA.S_mo_491347

/-!
# Harish-Chandra Schwartz Algebra Action Beyond Tempered Representations (mo-491347)

On a reductive $p$-adic group $G$ with compact open subgroup $K$, a $K$-bi-invariant
function lives on the discrete double-coset space $X = K \backslash G / K$ equipped
with double-coset Haar volumes $\mathrm{vol}(x) > 0$, Harish-Chandra's logarithmic
scale function $\sigma(x) \ge 0$, and Harish-Chandra's $\Xi$-function $\Xi(x) > 0$.

A function $f : X \to \mathbb{C}$ lies in the Harish-Chandra Schwartz space
$\mathcal{C}(X)$ if for every $d \in \mathbb{N}$ there is $C \ge 0$ such that
$\|f(x)\| \le C \, \Xi(x) / (1 + \sigma(x))^d$ for all $x \in X$.
A matrix coefficient $c : X \to \mathbb{C}$ of a representation $\rho$ satisfies
Harish-Chandra's weak inequality (the criterion for temperedness) if there exist
$C \ge 0$ and $D \in \mathbb{N}$ such that $\|c(x)\| \le C \, \Xi(x) (1 + \sigma(x))^D$
for all $x \in X$.

We formalize the sharp negative answer to mo-491347:
1. On any discrete Harish-Chandra space $(X, \mathrm{vol}, \sigma, \Xi)$, the
   Schwartz pairing $\sum_{x \in X} \mathrm{vol}(x) f(x) c(x)$ converges for every
   $f \in \mathcal{C}(X)$ if and only if $c$ satisfies the weak inequality (temperedness).
   Hence no non-tempered representation admits a well-defined action of $\mathcal{C}(G)$.
2. Concretely, on the valuation lattice $\mathbb{Z} \cong \mathbb{Q}_p^\times / \mathbb{Z}_p^\times$
   of the rank-$1$ $p$-adic split torus, a character $\chi_z(n) = z^n$ ($z \in \mathbb{C}^\times$)
   admits a well-defined action of $\mathcal{C}(\mathbb{Z})$ if and only if $\|z\| = 1$.
-/

/-- A discrete Harish-Chandra space modeling $X = K \backslash G / K$ for a $p$-adic
reductive group $G$ with compact open subgroup $K$, equipped with double-coset volume,
scale function $\sigma$, and Harish-Chandra function $\Xi$. -/
structure HarishChandraSpace (X : Type*) where
  /-- Double-coset Haar volume $\mathrm{vol}(K x K)$. -/
  vol : X → ℝ
  /-- Harish-Chandra logarithmic scale function $\sigma$. -/
  sigma : X → ℝ
  /-- Harish-Chandra spherical function $\Xi$. -/
  xi : X → ℝ
  /-- Positivity of double-coset volumes. -/
  vol_pos : ∀ x, 0 < vol x
  /-- Non-negativity of the scale function. -/
  sigma_nonneg : ∀ x, 0 ≤ sigma x
  /-- Positivity of the $\Xi$-function. -/
  xi_pos : ∀ x, 0 < xi x
  /-- Harish-Chandra's polynomial-weighted square-integrability of $\Xi$. -/
  xi_sq_summable :
    ∃ d₀ : ℕ, Summable (fun x => vol x * (xi x) ^ 2 / (1 + sigma x) ^ d₀)
  /-- Harish-Chandra's lower estimate on $\mathrm{vol}(x) \Xi(x)^2$. -/
  vol_xi_sq_lower :
    ∃ (c₀ : ℝ) (d₁ : ℕ), 0 < c₀ ∧ ∀ x, c₀ / (1 + sigma x) ^ d₁ ≤ vol x * (xi x) ^ 2

/-- Membership in the Harish-Chandra Schwartz space $\mathcal{C}(X)$. -/
def IsHCSchwartz {X : Type*} (H : HarishChandraSpace X) (f : X → ℂ) : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, ‖f x‖ ≤ C * H.xi x / (1 + H.sigma x) ^ d

/-- Harish-Chandra's weak inequality characterizing matrix coefficients of
tempered representations. -/
def IsTemperedCoeff {X : Type*} (H : HarishChandraSpace X) (c : X → ℂ) : Prop :=
  ∃ (C : ℝ) (D : ℕ), 0 ≤ C ∧ ∀ x : X, ‖c x‖ ≤ C * H.xi x * (1 + H.sigma x) ^ D

/-- Unconditional convergence of the integrated Schwartz pairing
$\sum_{x \in X} \mathrm{vol}(x) f(x) c(x)$ for every $f \in \mathcal{C}(X)$. -/
def SchwartzPairingConverges {X : Type*} (H : HarishChandraSpace X) (c : X → ℂ) : Prop :=
  ∀ f : X → ℂ, IsHCSchwartz H f → Summable (fun x => (H.vol x : ℂ) * f x * c x)

/-- Main theorem for mo-491347: the Harish-Chandra Schwartz algebra acts on a
representation if and only if its matrix coefficients satisfy the weak inequality
(temperedness), with explicit characterization on the rank-$1$ $p$-adic split torus
$\mathbb{Q}_p^\times / \mathbb{Z}_p^\times \cong \mathbb{Z}$. -/
theorem main :
    (∀ {X : Type*} (H : HarishChandraSpace X) (c : X → ℂ),
      SchwartzPairingConverges H c ↔ IsTemperedCoeff H c) ∧
    (∀ (z : ℂ), z ≠ 0 →
      ((∀ f : ℤ → ℂ,
          (∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℤ, ‖f n‖ ≤ C / (1 + |(n : ℝ)|) ^ d) →
          Summable (fun n : ℤ => f n * z ^ n)) ↔ ‖z‖ = 1)) := by
  sorry

end OMA.S_mo_491347
