import Mathlib

/-!
# Non-Existence of `S¹`-Equivariant dg-Module Structure on `k[y]` over `k[x, y]` with `dx = uy`

Source: https://mathoverflow.net/q/229564 (comment by Pavel Safronov explaining
that over the derived loop space algebra `k[x, y]` with `deg(x) = 0, deg(y) = -1`,
the module `k[y]` has zero singular support and does not admit `S¹`-equivariance,
which corresponds to extending it to a dg-module when setting `dx = u y` for a
formal degree-`2` variable `u`).

Statement: Let `k` be a nontrivial commutative ring. Let `A_u = k[x, u] ⊗_k Λ(y)`
be the graded-commutative algebra over `k[u]` with `deg(x) = 0`, `deg(y) = -1`
(odd, `y² = 0`), and `deg(u) = 2`, equipped with the `k[u]`-linear operator
`d(f + g y) = (u * ∂_x f) y` so that `d(x) = u y`, `d(y) = 0`, `d(u) = 0`.
1. `(A_u, d)` is a graded-commutative `k[u]`-linear dg-algebra: `d` is
   `k[u]`-linear, has degree `+1`, satisfies `d ∘ d = 0`, satisfies the graded
   Leibniz rule `d(a * b) = d(a) * b + (-1)^|a| * a * d(b)` on homogeneous
   elements, maps `x ↦ u y`, `y ↦ 0`, `u ↦ 0`, and vanishes modulo `u`.
2. Let `M_u = k[u] ⊗_k Λ(y)` carry the grading `deg(u^b) = 2b`, `deg(u^b y) = 2b - 1`.
   There is NO `k[u]`-linear graded `A_u`-module structure on `M_u` reducing modulo
   `u` to `x · 1 = 0, y · 1 = y` that admits a degree-`+1` map `dM : M_u →ₗ[k] M_u`
   satisfying the graded Leibniz rule `dM(x • 1) = d(x) • 1 + x • dM(1)`.
   (This rules out even arbitrary graded deformations of the module action and
   does not even require `dM² = 0` or `dM ≡ 0 (mod u)`.)
3. Even forgetting the grading, no `A_u`-module structure on `M_u` with trivial
   `x`-action `x • m = 0` and `y • 1 = y` admits any map `dM : M_u → M_u`
   satisfying `dM(x • 1) = d(x) • 1 + x • dM(1)`.
4. Sharpness: both the zero-section module `k[x, u]` (`y ↦ 0`) and the
   cotangent-fiber module `k[u]` (`x ↦ 0, y ↦ 0`) DO extend to genuine
   `k[u]`-linear graded dg-modules over `(A_u, d)` with `dM = 0`.

Conventions:
- `Au := DualNumber (MvPolynomial (Fin 2) k)` where `X 0 = x`, `X 1 = u`, and
  `DualNumber.eps = y`, representing `k[x, u] ⊗_k Λ(y)` (the derived loop
  space algebra `𝒪(L𝔸¹)` tensored with `k[u]`).
- `Mu := DualNumber (Polynomial k)` where `Polynomial.X = u`, `DualNumber.eps = y`.
- A polynomial `f : MvPolynomial (Fin 2) k` is homogeneous of degree `d : ℤ` if
  every monomial `s ∈ f.support` satisfies `2 * (s 1 : ℤ) = d`.
- Note: `y` is treated as an odd coordinate (`y² = 0`) as in graded-commutative
  `k[x, y] = 𝒪(L𝔸¹)` with `deg(y) = -1`. Not formalized: the open general
  question of `mo-229564` on deducing Gabber's involutivity theorem from `S¹`-equivariance.

Credit: @yhay81
-/

namespace OMA.S_mo_229564

section

variable {k : Type*} [CommRing k]

/-- The graded-commutative algebra `A_u = k[x, u] ⊗_k Λ(y)` with `X 0 = x`, `X 1 = u`, `eps = y`. -/
abbrev Au (k : Type*) [CommRing k] : Type _ :=
  DualNumber (MvPolynomial (Fin 2) k)

/-- The generator `x` of degree `0`. -/
noncomputable def xVar : Au k :=
  TrivSqZeroExt.inl (MvPolynomial.X 0)

/-- The formal loop-rotation variable `u` of degree `2`. -/
noncomputable def uVar : Au k :=
  TrivSqZeroExt.inl (MvPolynomial.X 1)

/-- The odd generator `y` of degree `-1` (`y² = 0`). -/
noncomputable def yVar : Au k :=
  TrivSqZeroExt.inr 1

/-- The `k[u]`-linear differential `d(f + g y) = (u * ∂_x f) y`. -/
noncomputable def diffAu : Au k →ₗ[k] Au k where
  toFun a := TrivSqZeroExt.inr (MvPolynomial.X 1 * MvPolynomial.pderiv 0 a.fst)
  map_add' a b := TrivSqZeroExt.ext (by simp) (by simp [mul_add])
  map_smul' c a := TrivSqZeroExt.ext (by simp) (by simp [mul_comm, mul_left_comm])

/-- A polynomial in `k[x, u]` is homogeneous of `ℤ`-degree `d` when `2 * deg_u = d` on its support. -/
def IsHomPoly (d : ℤ) (f : MvPolynomial (Fin 2) k) : Prop :=
  ∀ s ∈ f.support, 2 * (s 1 : ℤ) = d

/-- An element `f + g y ∈ A_u` is homogeneous of degree `d` when `deg(f) = d` and `deg(g) = d + 1`. -/
def IsHomAu (d : ℤ) (a : Au k) : Prop :=
  IsHomPoly d a.fst ∧ IsHomPoly (d + 1) a.snd

/-- Reduction of `A_u` modulo `u` (setting `u = 0`). -/
noncomputable def evalUZeroAu (a : Au k) : DualNumber (Polynomial k) :=
  let φ : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k :=
    MvPolynomial.aeval ![Polynomial.X, 0]
  TrivSqZeroExt.inl (φ a.fst) + TrivSqZeroExt.inr (φ a.snd)

/-- The `k[u]`-free graded module `M_u = k[u] ⊗_k Λ(y)` with `Polynomial.X = u`, `eps = y`. -/
abbrev Mu (k : Type*) [CommRing k] : Type _ :=
  DualNumber (Polynomial k)

/-- A polynomial in `k[u]` is homogeneous of degree `d` when `2 * deg_u = d` on its support. -/
def IsHomUPoly (d : ℤ) (p : Polynomial k) : Prop :=
  ∀ b ∈ p.support, 2 * (b : ℤ) = d

/-- An element `p(u) + q(u) y ∈ M_u` is homogeneous of degree `d` when `deg(p) = d` and `deg(q) = d + 1`. -/
def IsHomMu (d : ℤ) (m : Mu k) : Prop :=
  IsHomUPoly d m.fst ∧ IsHomUPoly (d + 1) m.snd

/-- Reduction of `M_u` modulo `u` (evaluating `u = 0`). -/
def evalUZeroMu (m : Mu k) : DualNumber k :=
  TrivSqZeroExt.inl (m.fst.eval 0) + TrivSqZeroExt.inr (m.snd.eval 0)

/-- Embedding `k[u] ↪ A_u` sending `u ↦ X 1`. -/
noncomputable def embedU (p : Polynomial k) : Au k :=
  TrivSqZeroExt.inl (Polynomial.aeval (MvPolynomial.X 1) p)

/-- A `k[u]`-linear graded dg-module structure on a `ℤ`-graded `k[u]`-module over `(A_u, d)`. -/
def IsGradedDGMod {M : Type*} [AddCommGroup M] [Module k M]
    (IsHomM : ℤ → M → Prop) (act : Module (Au k) M) (dM : M →ₗ[k] M) : Prop :=
  (∀ c : k, ∀ m : M, act.smul (algebraMap k (Au k) c) m = c • m) ∧
  (∀ d₁ d₂ : ℤ, ∀ a : Au k, ∀ m : M, IsHomAu d₁ a → IsHomM d₂ m → IsHomM (d₁ + d₂) (act.smul a m)) ∧
  (∀ d : ℤ, ∀ m : M, IsHomM d m → IsHomM (d + 1) (dM m)) ∧
  (∀ m : M, dM (dM m) = 0) ∧
  (∀ d : ℤ, ∀ a : Au k, ∀ m : M, IsHomAu d a →
    dM (act.smul a m) = act.smul (diffAu a) m + (if Even d then (1 : ℤ) else -1) • (act.smul a (dM m)))

/-- Graded extension condition on `M_u = k[u] ⊗ Λ(y)` reducing mod `u` to `(x·1=0, y·1=y)`. -/
def ExtendsGraded (act : Module (Au k) (Mu k)) (dM : Mu k →ₗ[k] Mu k) : Prop :=
  (∀ c : k, ∀ m : Mu k, act.smul (algebraMap k (Au k) c) m = c • m) ∧
  (∀ p : Polynomial k, ∀ m : Mu k,
    act.smul (embedU p) m = TrivSqZeroExt.inl (p * m.fst) + TrivSqZeroExt.inr (p * m.snd)) ∧
  (∀ d₁ d₂ : ℤ, ∀ a : Au k, ∀ m : Mu k,
    IsHomAu d₁ a → IsHomMu d₂ m → IsHomMu (d₁ + d₂) (act.smul a m)) ∧
  evalUZeroMu (act.smul (xVar (k := k)) (1 : Mu k)) = 0 ∧
  evalUZeroMu (act.smul (yVar (k := k)) (1 : Mu k)) = TrivSqZeroExt.inr 1 ∧
  (∀ d : ℤ, ∀ m : Mu k, IsHomMu d m → IsHomMu (d + 1) (dM m)) ∧
  dM (act.smul (xVar (k := k)) (1 : Mu k)) =
    act.smul (diffAu (xVar (k := k))) (1 : Mu k) + act.smul (xVar (k := k)) (dM (1 : Mu k))

/-- Ungraded extension condition on `M_u` with trivial `x`-action `x • m = 0` and `y • 1 = y`. -/
def ExtendsUngraded (act : Module (Au k) (Mu k)) (dM : Mu k →+ Mu k) : Prop :=
  (∀ m : Mu k, act.smul (xVar (k := k)) m = 0) ∧
  act.smul (yVar (k := k)) (1 : Mu k) = TrivSqZeroExt.inr 1 ∧
  (∀ p : Polynomial k, ∀ m : Mu k,
    act.smul (embedU p) m = TrivSqZeroExt.inl (p * m.fst) + TrivSqZeroExt.inr (p * m.snd)) ∧
  dM (act.smul (xVar (k := k)) (1 : Mu k)) =
    act.smul (diffAu (xVar (k := k))) (1 : Mu k) + act.smul (xVar (k := k)) (dM (1 : Mu k))

end

theorem main : ∀ (k : Type*) [CommRing k] [Nontrivial k],
    -- (1) (A_u, diffAu) is a graded-commutative k[u]-linear dg-algebra with dx = u y, dy = 0, du = 0
    (diffAu (xVar (k := k)) = uVar * yVar ∧
     diffAu (yVar (k := k)) = 0 ∧
     diffAu (uVar (k := k)) = 0 ∧
     (∀ a : Au k, diffAu (uVar * a) = uVar * diffAu a) ∧
     (∀ d : ℤ, ∀ a : Au k, IsHomAu d a → IsHomAu (d + 1) (diffAu a)) ∧
     (∀ a : Au k, diffAu (diffAu a) = 0) ∧
     (∀ d : ℤ, ∀ a b : Au k, IsHomAu d a →
       diffAu (a * b) = diffAu a * b + (if Even d then (1 : ℤ) else -1) • (a * diffAu b)) ∧
     (∀ a : Au k, evalUZeroAu (diffAu a) = 0)) ∧
    -- (2) No graded A_u-module structure on M_u = k[u] ⊗ Λ(y) reducing mod u to (x·1=0, y·1=y)
    --     admits a degree-+1 k-linear map dM satisfying dM(x • 1) = d(x) • 1 + x • dM(1)
    (¬ ∃ (act : Module (Au k) (Mu k)) (dM : Mu k →ₗ[k] Mu k), ExtendsGraded act dM) ∧
    -- (3) Even ungraded: no A_u-module structure on M_u with x • m = 0 and y • 1 = y satisfies Leibniz
    (¬ ∃ (act : Module (Au k) (Mu k)) (dM : Mu k →+ Mu k), ExtendsUngraded act dM) ∧
    -- (4) Sharpness: k[x, u] (zero section, y ↦ 0) and k[u] (cotangent fiber, x, y ↦ 0) extend with dM = 0
    (∃ (act1 : Module (Au k) (MvPolynomial (Fin 2) k)),
      IsGradedDGMod (IsHomPoly (k := k)) act1 0 ∧
      act1.smul (yVar (k := k)) (1 : MvPolynomial (Fin 2) k) = 0 ∧
      act1.smul (xVar (k := k)) (1 : MvPolynomial (Fin 2) k) = MvPolynomial.X 0) ∧
    (∃ (act2 : Module (Au k) (Polynomial k)),
      IsGradedDGMod (IsHomUPoly (k := k)) act2 0 ∧
      act2.smul (xVar (k := k)) (1 : Polynomial k) = 0 ∧
      act2.smul (yVar (k := k)) (1 : Polynomial k) = 0 ∧
      act2.smul (uVar (k := k)) (1 : Polynomial k) = Polynomial.X) := by
  sorry

end OMA.S_mo_229564
