import Mathlib

/-!
# Is the Fourier Transform of $e^{i(zR\arctan(k/R))} \frac{1}{\sqrt{1 + k^2/R^2}}$ a nascent delta function?

Source: https://mathoverflow.net/questions/481206 (Qualearn, 2024; CC BY-SA).

Let $R > 0$ and $h = 1/R$, and let $G \in C^\infty(\mathbb{R}) \cap L^\infty(\mathbb{R})$
(further restrictions on $G$ are allowed, excluding the trivial constant case where the
kernel vanishes identically). Consider the integral operator
$K_R : L^2(\mathbb{R}) \to \ell^2(h\mathbb{Z})$ with integral kernel
$$
k_R(z, x) = (G(x) - G(z)) \int_{\mathbb{R}} e^{-i(xk - zR\arctan(k/R))}
  \frac{1}{\sqrt{1 + k^2/R^2}}\,dk.
$$
The question asks whether one can establish that the operator norm
$\|K_R\|_{L^2(\mathbb{R}) \to \ell^2(h\mathbb{Z})} \to 0$ as $R \to \infty$, or via the
Schur test that $\sup_{z \in h\mathbb{Z}} \int_{\mathbb{R}} |k_R(z, x)|\,dx \to 0$ as
$R \to \infty$.

Conventions:
* The improper $k$-integral defining the oscillatory kernel is taken as the symmetric
  Cauchy principal value limit $\lim_{M \to \infty} \int_{-M}^{M} \cdots \,dk$.
* Smoothness $G \in C^\infty(\mathbb{R})$ is Mathlib `ContDiff ℝ (⊤ : ℕ∞) G`, and
  boundedness $G \in L^\infty(\mathbb{R})$ is `∃ C : ℝ, ∀ x, ‖G x‖ ≤ C`.
* To cover both standard conventions for $\ell^2(h\mathbb{Z})$ (mesh-weighted norm
  $(h \sum_{n \in \mathbb{Z}} |a_n|^2)^{1/2}$ and unweighted norm
  $(\sum_{n \in \mathbb{Z}} |a_n|^2)^{1/2}$) as well as the Schur-test supremum, `main`
  states the existence of a non-constant $G \in C^\infty(\mathbb{R}) \cap L^\infty(\mathbb{R})$
  for which at least one of these three quantities tends to $0$ as $R \to \infty$.
  (Refuting `main` proves that none of the three tends to $0$ for any non-constant
  $G \in C^\infty(\mathbb{R}) \cap L^\infty(\mathbb{R})$.)
-/

open MeasureTheory Filter Topology

namespace OMA.S_mo_481206

/-- The symmetric improper $k$-integral
$\int_{\mathbb{R}} e^{-i(xk - zR\arctan(k/R))} (1 + k^2/R^2)^{-1/2}\,dk$. -/
noncomputable def oscillatoryKernel (R z x : ℝ) : ℂ :=
  Filter.limUnder Filter.atTop (fun M : ℝ =>
    ∫ k in (-M)..M,
      Complex.exp (-Complex.I * ((x * k - z * R * Real.arctan (k / R) : ℝ) : ℂ)) /
        ((Real.sqrt (1 + (k / R) ^ 2) : ℝ) : ℂ))

/-- The integral kernel $k_R(z, x) = (G(x) - G(z)) I_R(z, x)$. -/
noncomputable def kernel (G : ℝ → ℂ) (R z x : ℝ) : ℂ :=
  (G x - G z) * oscillatoryKernel R z x

/-- Action of the integral operator $K_R$ at $z \in \mathbb{R}$. -/
noncomputable def integralOp (G : ℝ → ℂ) (R : ℝ) (f : ℝ → ℂ) (z : ℝ) : ℂ :=
  ∫ x : ℝ, kernel G R z x * f x

/-- The Schur-test supremum $\sup_{z \in h\mathbb{Z}} \int_{\mathbb{R}} |k_R(z, x)|\,dx$
with $h = 1/R$. -/
noncomputable def schurSup (G : ℝ → ℂ) (R : ℝ) : ENNReal :=
  ⨆ n : ℤ, ∫⁻ x : ℝ, ‖kernel G R ((n : ℝ) / R) x‖ₑ

/-- The $L^2(\mathbb{R}) \to \ell^2(h\mathbb{Z})$ operator norm of $K_R$ with the
$h$-weighted norm $\left(h \sum_{n \in \mathbb{Z}} |(K_R f)(nh)|^2\right)^{1/2}$. -/
noncomputable def weightedOpNorm (G : ℝ → ℂ) (R : ℝ) : ENNReal :=
  ⨆ (f : ℝ → ℂ) (_ : MemLp f 2 volume) (_ : eLpNorm f 2 volume ≤ 1),
    (ENNReal.ofReal (1 / R) * ∑' n : ℤ, ‖integralOp G R f ((n : ℝ) / R)‖ₑ ^ 2) ^ (1 / 2 : ℝ)

/-- The $L^2(\mathbb{R}) \to \ell^2(h\mathbb{Z})$ operator norm of $K_R$ with the
unweighted norm $\left(\sum_{n \in \mathbb{Z}} |(K_R f)(nh)|^2\right)^{1/2}$. -/
noncomputable def unweightedOpNorm (G : ℝ → ℂ) (R : ℝ) : ENNReal :=
  ⨆ (f : ℝ → ℂ) (_ : MemLp f 2 volume) (_ : eLpNorm f 2 volume ≤ 1),
    (∑' n : ℤ, ‖integralOp G R f ((n : ℝ) / R)‖ₑ ^ 2) ^ (1 / 2 : ℝ)

/-- Does there exist a non-constant $G \in C^\infty(\mathbb{R}) \cap L^\infty(\mathbb{R})$
such that the Schur-test supremum or the $L^2(\mathbb{R}) \to \ell^2(h\mathbb{Z})$
operator norm of $K_R$ tends to $0$ as $R \to \infty$? -/
theorem main :
    ∃ (G : ℝ → ℂ), ContDiff ℝ (⊤ : ℕ∞) G ∧ (∃ C : ℝ, ∀ x : ℝ, ‖G x‖ ≤ C) ∧
      (∃ x₁ x₂ : ℝ, G x₁ ≠ G x₂) ∧
      (Tendsto (schurSup G) atTop (𝓝 0) ∨
       Tendsto (weightedOpNorm G) atTop (𝓝 0) ∨
       Tendsto (unweightedOpNorm G) atTop (𝓝 0)) := by
  sorry

end OMA.S_mo_481206
