import Mathlib

/-!
# Is there a relationship between the zeta function of a Laplacian and the Selberg Zeta Function?

Source: https://mathoverflow.net/questions/299684
Credit: @TeranUpchurch

The source asks, in the wording of MathOverflow question 299684: for an elliptic
differential operator H with eigenvalues lambda_n, define zeta_H(s) = tr(H^{-s})
= sum_{n>=1} lambda_n^{-s}; for a compact Riemannian manifold M with
Laplace-Beltrami operator Delta, zeta_Delta is the Minakshisundaram-Pleijel zeta
function; the Selberg zeta function of a Riemannian surface is defined in the
linked text (Bunke-Olbrich, arXiv:dg-ga/9407012, Definition 4.1, in the rank-one
locally symmetric setting). Is there anything connecting the
Minakshisundaram-Pleijel zeta function to the Selberg zeta function, and are
there rigorous connections between them?

The MathOverflow page has no answers, and seven comments (all read). The
resolving comment is by user1688: one needs zeta_Delta to define the
regularized determinant, and the latter can be used to express the Selberg
zeta function, citing Sarnak, Determinants of Laplacians, Communications in
Mathematical Physics 110 (1987), 113-120. Asked whether Delta_n in that paper
is simply the Laplacian, user1688 replies that it is the spinor Laplacian,
and for n = 0 it is the usual one. The remaining comments concern the
questioner's analogy between Selberg zeta functions and Artin L-functions
(cf. MathOverflow 179583); that analogy is not encoded here.

This is a question-type source, so the question is converted to the precise
assertion it asks about, in the form in which the literature answers it: the
zeta-regularized determinant of the (usual, function) Laplacian Delta on a
compact hyperbolic surface is a constant multiple, depending only on the
genus, of the derivative at s = 1 of the Selberg zeta function. In full, for
a discrete co-compact torsion-free Fuchsian group Gamma, Hashimoto-Wakayama
(arXiv:math-ph/0501047, eq. (1.2)) and Sarnak (1987) give
Z_Gamma(s) * G_Gamma(s) = det(Delta + s(1-s)), where the right side is the
zeta-regularized determinant defined from the analytically continued
Minakshisundaram-Pleijel zeta function, and G_Gamma is an explicit factor
built from Barnes double gamma functions; see also D'Hoker-Phong,
Communications in Mathematical Physics 104 (1986), 537-545, and Koyama,
Determinant expression of Selberg zeta functions I, Transactions of the
American Mathematical Society 324 (1991), where the complete Selberg zeta
function is exp(c + c's(s-1)) times det(Delta, s). Specializing at the simple
zero s = 1 of Z (the zero-mode factor s(s-1) of the determinant contributes
derivative 1 at s = 1) gives det' Delta = C(g) * Z'(1) with C(g) built from
the Barnes factor at s = 1, hence depending only on the genus g. The spinor
variant in Sarnak (determinant of the spinor Laplacian against the Selberg
zeta value at the middle of the critical strip) is a different operator and
is not the zeta_Delta of the source, so it is not encoded.

Reading choices and limitations:

* Compact hyperbolic means the curvature -1 normalization of the literature
  (the quotient of the Poincare upper half-plane by a discrete co-compact
  torsion-free Fuchsian group), compact with genus g >= 2. The curvature
  normalization is recorded through the Weyl-law coefficient below:
  counting eigenvalues gives Area/(4 pi) = g - 1, since by Gauss-Bonnet
  Area = -2 pi chi = 4 pi (g - 1) for chi = 2 - 2g, so the n-th eigenvalue
  (counted with multiplicity, from n = 0) satisfies lam_n / n -> 1/(g-1).
* lam is the eigenvalue enumeration of Delta with multiplicity:
  lam 0 = 0 (constants, connected case), lam (n+1) > 0, monotone,
  tending to infinity, with the Weyl law above. specZeta is its
  Minakshisundaram-Pleijel analytic continuation with the zero mode omitted
  (the sum over lam (n+1)), agreeing with the convergent series for
  Re w > 1 and differentiable at w = 0, as proved by
  Minakshisundaram-Pleijel; detPrime is exp(-specZeta'(0)), the standard
  zeta-regularized determinant of the nonzero spectrum.
* norm enumerates, with multiplicity, the norms N(p) = exp(length p) of the
  primitive closed geodesics p of the surface, all > 1, tending to infinity
  along the enumeration, finitely many below any bound, and satisfying the
  prime geodesic asymptotic #{k : norm k <= exp L} ~ exp(L)/L as L -> infinity.
  selberg is the analytic continuation of the Selberg product
  prod_k prod_j (1 - norm(k)^{-(s+j)}) for Re s > 1 (the product in
  Bunke-Olbrich Definition 4.1 specialized to a surface; j = 0, 1, ... is
  the surface spacing), differentiable at the simple zero s = 1.
* Mathlib has no Laplace-Beltrami spectrum or length spectrum for a compact
  hyperbolic surface, no Selberg trace formula, and no Barnes double gamma
  function, so the spectrum and the primitive length spectrum are bundled
  sequence data with the standard properties above, and the two zeta
  functions are bundled as the analytic continuations agreeing with the
  series and product on their half-planes of convergence. Deriving the
  bundled sequences from a single metric on a single surface, beyond the
  genus tie recorded in the Weyl coefficient, is not attempted; that is the
  main limitation of this formalization.
* main is the special-value form of the determinant expression: the
  genus-only constant form avoids asserting a normalization of the Barnes
  factor, while retaining the content that det' Delta / Z'(1) depends only
  on g. No published Lean proof of this statement was found (checked:
  MathOverflow page with all answers and comments, Palomar registry, LTS
  wiki problem and failures endpoints, formal-conjectures issues and pull
  requests, and GitHub code search), so this is statement-only: a proof
  would need the spectral theory of Delta on Gamma-backslash-H, the
  analytic continuation of the Minakshisundaram-Pleijel zeta function, the
  Selberg trace formula and Barnes double gamma factors, none of which
  Mathlib currently provides.
-/

namespace OMA.S_mo_299684

open Filter Topology

/-- Bundled spectral and length data of a compact hyperbolic surface of
genus at least two: the eigenvalue enumeration of the Laplace-Beltrami
operator and the primitive norm enumeration, with their standard Weyl-law,
prime-geodesic, and analytic-continuation properties. See the header for
what these fields mean and for the limitation of the bundling. -/
structure CompactHyperbolicSurfaceData where
  genus : ℕ
  genus_ge_two : 2 ≤ genus
  lam : ℕ → ℝ
  lam_zero : lam 0 = 0
  lam_pos : ∀ n, 0 < lam (n + 1)
  lam_mono : Monotone lam
  lam_tendsto_atTop : Tendsto lam atTop atTop
  lam_weyl : Tendsto (fun n : ℕ => lam n / (n : ℝ)) atTop (𝓝 (1 / ((genus : ℝ) - 1)))
  norm : ℕ → ℝ
  norm_gt_one : ∀ k, 1 < norm k
  norm_tendsto_atTop : Tendsto norm atTop atTop
  norm_finite_below : ∀ R : ℝ, Set.Finite {k : ℕ | norm k ≤ R}
  norm_prime_geodesic :
    Tendsto (fun L : ℝ => (Nat.card {k : ℕ // norm k ≤ Real.exp L} : ℝ) / (Real.exp L / L))
      atTop (𝓝 1)
  specZeta : ℂ → ℂ
  specZeta_agree :
    ∀ w : ℂ, 1 < w.re → specZeta w = ∑' n : ℕ, ((lam (n + 1) : ℂ) ^ (-w))
  specZeta_differentiableAt_zero : DifferentiableAt ℂ specZeta 0
  selberg : ℂ → ℂ
  selberg_agree :
    ∀ s : ℂ, 1 < s.re →
      selberg s = ∏' k : ℕ, ∏' j : ℕ, (1 - ((norm k : ℂ) ^ (-(s + (j : ℂ)))))
  selberg_differentiableAt_one : DifferentiableAt ℂ selberg 1

/-- The zeta-regularized determinant of the nonzero spectrum of Delta,
exp(-zeta_Delta'(0)), where zeta_Delta is the bundled
Minakshisundaram-Pleijel continuation with the zero mode omitted. -/
noncomputable def detPrime (D : CompactHyperbolicSurfaceData) : ℂ :=
  Complex.exp (-deriv D.specZeta 0)

/-- The rigorous connection asked for in the source, in special-value form:
for each genus g >= 2 there is a nonzero constant C(g), depending only on
the genus, such that the zeta-regularized determinant det' Delta equals
C(g) times Z'(1) for every compact hyperbolic surface of genus g. -/
theorem main :
    ∀ g : ℕ, 2 ≤ g → ∃ C : ℂ, C ≠ 0 ∧
      ∀ D : CompactHyperbolicSurfaceData, D.genus = g →
        detPrime D = C * deriv D.selberg 1 := by
  sorry

end OMA.S_mo_299684
