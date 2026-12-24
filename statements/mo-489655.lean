import Mathlib.Analysis.Calculus.FDeriv.Symmetric

namespace OMA.S_mo_489655

/-!
# Vertical and Horizontal Lifts, Connection Maps, and Dombrowski's Identities on TM (mo-489655)

We formalize the complete geometric framework of MathOverflow 489655 on the tangent
bundle `TM = E x E` over a real normed space `E` equipped with an affine connection
`Gamma : E -> (E ->L[R] E ->L[R] E)`:

1. **Vertical bundle, almost tangent structure, and nonlinear connections**:
   - `tauPush E : E x E ->L[R] E` is the bundle projection differential `tau_*`.
   - `verticalSubspace E = ker(tau_*)`.
   - `almostTangentJ E (u, w) = (0, u)` satisfies `J^2 = 0` and `range(J) = ker(J) = V`.
   - A linear map `K : E x E ->l[R] E` satisfies `K o J = tau_*` iff `ker(K)` is a
     complementary subspace `H` to `V` (`IsCompl H V`), and every complement `H` of `V`
     is the kernel of a unique such connection map `K`.
2. **Sasaki-Dombrowski connection map and intrinsic variation formula**:
   - `dombrowskiK Gamma (x, v) (u, w) = w + Gamma x u v` satisfies `K o J = tau_*`.
   - For any `C^2` variation `gamma : R x R -> E` with `gamma(0,0) = x`,
     `d_t gamma(0,0) = v`, `d_s gamma(0,0) = u`, and `d_s(d_t gamma)(0,0) = w`,
     when `Gamma x` is symmetric (torsion-free / Levi-Civita), the covariant derivative
     `D_t(d_s gamma)|_{(0,0)} = d_t(d_s gamma)(0,0) + Gamma x v u` equals
     `dombrowskiK Gamma (x, v) (u, w)`.
3. **Vertical and horizontal lifts**:
   - `vertLift Y (x, v) = (0, Y x)` and `horizLift Gamma X (x, v) = (X x, -Gamma x (X x) v)`
     are uniquely characterized by `(tau_*, K)` and yield the direct-sum splitting
     `W = (tau_* W)^h + (K W)^v`.
4. **All four Dombrowski Lie-bracket identities**:
   - `[X^v, Y^v] = 0`,
   - `tau_*([X^h, Y^h]) = [X, Y]`,
   - `[X^h, Y^v] = (nabla_X Y)^v`,
   - `K([X^h, Y^h](x, v)) = -R(X, Y)Z(x)` for every `C^2` vector field `Z` with `Z(x) = v`,
     together with the full splitting `[X^h, Y^h](x, v) = [X, Y]^h(x, v) - (R(X, Y)Z(x))^v`.
-/

/-- The differential of the tangent bundle projection `tau : E x E -> E`. -/
def tauPush (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : E × E →L[ℝ] E :=
  ContinuousLinearMap.fst ℝ E E

/-- The canonical vertical subspace `V = ker(tau_*)` in `E x E`. -/
def verticalSubspace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Submodule ℝ (E × E) :=
  LinearMap.ker (tauPush E : E × E →ₗ[ℝ] E)

/-- The almost tangent structure `J(u, w) = (0, u)` on `T(TM) = E x E`. -/
def almostTangentJ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : E × E →L[ℝ] E × E :=
  (0 : E × E →L[ℝ] E).prod (ContinuousLinearMap.fst ℝ E E)

/-- The Lie bracket `[A, B](p) = DB_p(A(p)) - DA_p(B(p))` of vector fields on a normed space. -/
noncomputable def lieBracket {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A B : F → F) (p : F) : F :=
  fderiv ℝ B p (A p) - fderiv ℝ A p (B p)

/-- Covariant derivative `(nabla_X Y)(x) = DY_x(X(x)) + Gamma(x)(X(x), Y(x))`. -/
noncomputable def covDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (X Y : E → E) (x : E) : E :=
  fderiv ℝ Y x (X x) + Γ x (X x) (Y x)

/-- Riemann curvature operator `R(X, Y)Z = nabla_X(nabla_Y Z) - nabla_Y(nabla_X Z) - nabla_{[X,Y]} Z`. -/
noncomputable def riemannCurv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (X Y Z : E → E) (x : E) : E :=
  covDeriv Γ X (covDeriv Γ Y Z) x - covDeriv Γ Y (covDeriv Γ X Z) x -
    covDeriv Γ (lieBracket X Y) Z x

/-- The Sasaki-Dombrowski connection map `K_{(x,v)}(u, w) = w + Gamma(x)(u, v)`. -/
noncomputable def dombrowskiK {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (p : E × E) : E × E →L[ℝ] E :=
  ContinuousLinearMap.snd ℝ E E +
    ((Γ p.1).flip p.2).comp (ContinuousLinearMap.fst ℝ E E)

/-- The vertical lift `Y^v(x, v) = (0, Y(x))` of a vector field `Y` on `E`. -/
def vertLift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Y : E → E) (p : E × E) : E × E :=
  (0, Y p.1)

/-- The horizontal lift `X^h(x, v) = (X(x), -Gamma(x)(X(x), v))` of a vector field `X` on `E`. -/
noncomputable def horizLift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (X : E → E) (p : E × E) : E × E :=
  (X p.1, -Γ p.1 (X p.1) p.2)

/-- Partial derivative along the first parameter `s` of a two-parameter variation `gamma(s, t)`. -/
noncomputable def partialS {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ℝ × ℝ → E) (st : ℝ × ℝ) : E :=
  fderiv ℝ γ st (1, 0)

/-- Partial derivative along the second parameter `t` of a two-parameter variation `gamma(s, t)`. -/
noncomputable def partialT {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ℝ × ℝ → E) (st : ℝ × ℝ) : E :=
  fderiv ℝ γ st (0, 1)

theorem main :
    -- (1) Almost tangent structure J and bijection between nonlinear connections H and connection maps K
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
      (almostTangentJ E).comp (almostTangentJ E) = 0 ∧
      LinearMap.range (almostTangentJ E : E × E →ₗ[ℝ] E × E) = verticalSubspace E ∧
      LinearMap.ker (almostTangentJ E : E × E →ₗ[ℝ] E × E) = verticalSubspace E ∧
      (∀ K : E × E →ₗ[ℝ] E,
        K.comp (almostTangentJ E : E × E →ₗ[ℝ] E × E) = (tauPush E : E × E →ₗ[ℝ] E) →
        IsCompl (LinearMap.ker K) (verticalSubspace E)) ∧
      (∀ H : Submodule ℝ (E × E), IsCompl H (verticalSubspace E) →
        ∃! K : E × E →ₗ[ℝ] E,
          K.comp (almostTangentJ E : E × E →ₗ[ℝ] E × E) = (tauPush E : E × E →ₗ[ℝ] E) ∧
          LinearMap.ker K = H)) ∧
    -- (2) Sasaki-Dombrowski connection map K, lift characterizations, and direct-sum splitting
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (Γ : E → E →L[ℝ] E →L[ℝ] E) (X : E → E) (p W : E × E),
      (dombrowskiK Γ p).comp (almostTangentJ E) = tauPush E ∧
      tauPush E (vertLift X p) = 0 ∧
      dombrowskiK Γ p (vertLift X p) = X p.1 ∧
      tauPush E (horizLift Γ X p) = X p.1 ∧
      dombrowskiK Γ p (horizLift Γ X p) = 0 ∧
      W = horizLift Γ (fun _ => tauPush E W) p + vertLift (fun _ => dombrowskiK Γ p W) p) ∧
    -- (3) Intrinsic curve-variation formula for K under torsion-free (symmetric) Gamma
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (Γ : E → E →L[ℝ] E →L[ℝ] E) (γ : ℝ × ℝ → E),
      ContDiffAt ℝ 2 γ (0, 0) →
      (∀ u w : E, Γ (γ (0, 0)) u w = Γ (γ (0, 0)) w u) →
      fderiv ℝ (partialS γ) (0, 0) (0, 1) + Γ (γ (0, 0)) (partialT γ (0, 0)) (partialS γ (0, 0)) =
        dombrowskiK Γ (γ (0, 0), partialT γ (0, 0))
          (partialS γ (0, 0), fderiv ℝ (partialT γ) (0, 0) (1, 0))) ∧
    -- (4) All four Dombrowski Lie-bracket identities and full horizontal-vertical splitting
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (Γ : E → E →L[ℝ] E →L[ℝ] E) (X Y Z : E → E) (x v : E),
      DifferentiableAt ℝ Γ x →
      DifferentiableAt ℝ X x →
      DifferentiableAt ℝ Y x →
      ContDiffAt ℝ 2 Z x →
      Z x = v →
      lieBracket (vertLift X) (vertLift Y) (x, v) = 0 ∧
      tauPush E (lieBracket (horizLift Γ X) (horizLift Γ Y) (x, v)) = lieBracket X Y x ∧
      lieBracket (horizLift Γ X) (vertLift Y) (x, v) = vertLift (covDeriv Γ X Y) (x, v) ∧
      dombrowskiK Γ (x, v) (lieBracket (horizLift Γ X) (horizLift Γ Y) (x, v)) =
        -riemannCurv Γ X Y Z x ∧
      lieBracket (horizLift Γ X) (horizLift Γ Y) (x, v) =
        horizLift Γ (lieBracket X Y) (x, v) -
          vertLift (riemannCurv Γ X Y Z) (x, v)) := by
  sorry

end OMA.S_mo_489655
