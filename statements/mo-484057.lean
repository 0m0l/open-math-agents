import Mathlib

/-!
# Bounding the degree of a smooth compact leaf of a holomorphic foliation by its genus

Source: https://mathoverflow.net/questions/484057

Let `X` be a smooth projective variety over `ℂ` with a fixed ample line bundle `H`, and let `F` be
a (possibly singular) holomorphic foliation by curves on `X`. Given a genus `g` (allowing the
restriction `g > 1`), does there always exist a constant `R = R(X, F, H, g)` such that every
smooth projective curve `C ⊆ X` of genus `g` which is a compact leaf of `F` (not contained in the
singularities of `F`) satisfies `H · C ≤ R`?

Conventions:
* Since a positive tensor power `H^⊗r` (`r ≥ 1`) of any ample line bundle `H` on `X` is very ample
  and embeds `X` into a complex projective space `ℂP^N = Projectivization ℂ (Fin (N + 1) → ℂ)` with
  `H · C = (1 / r) (O_X(1) · C)`, existence of an upper bound `R(X, F, H, g)` for every ample `H`
  is equivalent to existence of an upper bound for the hyperplane bundle `O_X(1)` of every smooth
  connected complex projective subvariety `X ⊆ ℂP^N`.
* A (possibly singular, saturated) holomorphic foliation by curves `F` on `X` is given by a closed
  singular locus `sing ⊆ X` of complex codimension at least `2` together with an open cover of `X`
  by local holomorphic tangent vector fields vanishing on `X` precisely along `sing` and agreeing
  up to nowhere-vanishing holomorphic factors on overlaps (a holomorphic line-bundle morphism
  `T_F → T_X` with codimension-`≥ 2` zero locus).
* A smooth projective curve `C ⊆ X` is a smooth compact leaf of `F` when `C` is disjoint from
  `F.sing` and `T_p C` equals the foliation line at every point `p ∈ C`; its genus `g` is
  `dim_ℂ H^0(C, Ω^1_C)`, and its degree `O_X(1) · C` is the common cardinality of `C ∩ L` across
  all projective hyperplanes `L ⊆ ℂP^N` meeting `C` transversely.
* Following the question's parenthetical "(perhaps strictly bigger than one)", `main` assumes
  `1 < g`.
-/

namespace OMA.S_mo_484057

/-- Complex projective `N`-space `ℂP^N`, equipped with its standard quotient topology from
`ℂ^(N + 1) \ {0}`. -/
abbrev ProjSpace (N : ℕ) : Type := Projectivization ℂ (Fin (N + 1) → ℂ)

/-- Standard quotient topology on `ℂP^N = (ℂ^(N + 1) \ {0}) / ℂˣ`. -/
noncomputable instance instTopologicalSpaceProjSpace (N : ℕ) : TopologicalSpace (ProjSpace N) :=
  TopologicalSpace.coinduced (Projectivization.mk' ℂ) inferInstance

/-- Inhomogeneous coordinates on the `i`-th standard affine chart `{[z] ∈ ℂP^N | z_i ≠ 0}`. -/
noncomputable def affineCoords {N : ℕ} (i : Fin (N + 1)) (p : ProjSpace N) : Fin N → ℂ :=
  fun j => p.rep (i.succAbove j) / p.rep i

/-- Homogeneous lift `x ↦ (x_0, …, 1, …, x_{N-1})` (with `1` in slot `i`) of the `i`-th chart. -/
def affineLift {N : ℕ} (i : Fin (N + 1)) (x : Fin N → ℂ) : Fin (N + 1) → ℂ :=
  Fin.insertNth i 1 x

/-- Transition map from the `i`-th standard affine chart of `ℂP^N` to the `j`-th chart. -/
noncomputable def chartTransition {N : ℕ} (i j : Fin (N + 1)) (x : Fin N → ℂ) : Fin N → ℂ :=
  fun k => affineLift i x (j.succAbove k) / affineLift i x j

/-- A smooth connected complex projective subvariety `X ⊆ ℂP^N` of complex dimension `d`: the
projective zero locus of a finite set of homogeneous polynomials over `ℂ`, connected and nonempty,
and cut out locally in every affine chart by a holomorphic submersion to `ℂ^(N - d)`. -/
def IsSmoothProjVariety (N d : ℕ) (X : Set (ProjSpace N)) : Prop :=
  d ≤ N ∧
  IsConnected X ∧
  (∃ P : Finset (MvPolynomial (Fin (N + 1)) ℂ),
    (∀ f ∈ P, ∃ k : ℕ, f.IsHomogeneous k) ∧
    X = {p : ProjSpace N | ∀ f ∈ P, MvPolynomial.eval p.rep f = 0}) ∧
  ∀ p ∈ X, ∀ i : Fin (N + 1), p.rep i ≠ 0 →
    ∃ (U : Set (Fin N → ℂ)) (g : (Fin N → ℂ) → (Fin (N - d) → ℂ)),
      IsOpen U ∧
      affineCoords i p ∈ U ∧
      DifferentiableOn ℂ g U ∧
      (∀ x ∈ U, (∃ q ∈ X, q.rep i ≠ 0 ∧ affineCoords i q = x) ↔ g x = 0) ∧
      Function.Surjective (fderiv ℂ g (affineCoords i p))

/-- `v ∈ ℂ^N` lies in the complex tangent space `T_p X` of `X ⊆ ℂP^N` at `p` in chart `i`:
every local holomorphic function vanishing on `X` near `p` has vanishing derivative along `v`. -/
def IsTangentVec {N : ℕ} (X : Set (ProjSpace N)) (i : Fin (N + 1)) (p : ProjSpace N)
    (v : Fin N → ℂ) : Prop :=
  ∀ (U : Set (Fin N → ℂ)) (h : (Fin N → ℂ) → ℂ),
    IsOpen U → affineCoords i p ∈ U → DifferentiableOn ℂ h U →
    (∀ q ∈ X, q.rep i ≠ 0 → affineCoords i q ∈ U → h (affineCoords i q) = 0) →
    fderiv ℂ h (affineCoords i p) v = 0

/-- A locally closed complex submanifold of `ℂP^N` of complex dimension at most `k`. -/
def IsComplexSubmanifoldLE (N k : ℕ) (M : Set (ProjSpace N)) : Prop :=
  ∃ m : ℕ, m ≤ k ∧ m ≤ N ∧
    ∀ p ∈ M, ∀ i : Fin (N + 1), p.rep i ≠ 0 →
      ∃ (U : Set (Fin N → ℂ)) (g : (Fin N → ℂ) → (Fin (N - m) → ℂ)),
        IsOpen U ∧
        affineCoords i p ∈ U ∧
        DifferentiableOn ℂ g U ∧
        (∀ x ∈ U, (∃ q ∈ M, q.rep i ≠ 0 ∧ affineCoords i q = x) ↔ g x = 0) ∧
        Function.Surjective (fderiv ℂ g (affineCoords i p))

/-- `S` has complex codimension at least `2` inside a `d`-dimensional manifold `X ⊆ ℂP^N` when `S`
is empty or (`2 ≤ d` and) a finite union of complex submanifolds of dimension at most `d - 2`. -/
def HasComplexCodimAtLeastTwo (N d : ℕ) (S : Set (ProjSpace N)) : Prop :=
  S = ∅ ∨
    (2 ≤ d ∧ ∃ T : Finset (Set (ProjSpace N)),
      S = ⋃ M ∈ T, M ∧ ∀ M ∈ T, IsComplexSubmanifoldLE N (d - 2) M)

/-- A (possibly singular, saturated) holomorphic foliation by curves on a smooth projective variety
`X ⊆ ℂP^N` of complex dimension `d`: a closed singular set `sing ⊆ X` of complex codimension at
least `2` and an open cover of `X` by local holomorphic tangent vector fields vanishing on `X`
precisely on `sing` and related on overlaps by nowhere-vanishing holomorphic functions. -/
structure HolomorphicCurveFoliation (N d : ℕ) (X : Set (ProjSpace N)) where
  sing : Set (ProjSpace N)
  sing_subset : sing ⊆ X
  isClosed_sing : IsClosed sing
  codim_sing : HasComplexCodimAtLeastTwo N d sing
  ι : Type
  chart : ι → Fin (N + 1)
  dom : ι → Set (Fin N → ℂ)
  vec : ι → (Fin N → ℂ) → (Fin N → ℂ)
  isOpen_dom : ∀ a, IsOpen (dom a)
  diff_vec : ∀ a, DifferentiableOn ℂ (vec a) (dom a)
  covers : ∀ p ∈ X, ∃ a, p.rep (chart a) ≠ 0 ∧ affineCoords (chart a) p ∈ dom a
  tangent_vec : ∀ a p, p ∈ X → p.rep (chart a) ≠ 0 → affineCoords (chart a) p ∈ dom a →
    IsTangentVec X (chart a) p (vec a (affineCoords (chart a) p))
  zero_iff_sing : ∀ a p, p ∈ X → p.rep (chart a) ≠ 0 → affineCoords (chart a) p ∈ dom a →
    (vec a (affineCoords (chart a) p) = 0 ↔ p ∈ sing)
  cocycle : ∀ a b p, p ∈ X →
    p.rep (chart a) ≠ 0 → affineCoords (chart a) p ∈ dom a →
    p.rep (chart b) ≠ 0 → affineCoords (chart b) p ∈ dom b →
    ∃ (W : Set (Fin N → ℂ)) (u : (Fin N → ℂ) → ℂ),
      IsOpen W ∧
      affineCoords (chart a) p ∈ W ∧
      DifferentiableOn ℂ u W ∧
      (∀ x ∈ W, u x ≠ 0) ∧
      ∀ q ∈ X, q.rep (chart a) ≠ 0 → q.rep (chart b) ≠ 0 →
        affineCoords (chart a) q ∈ W ∩ dom a → affineCoords (chart b) q ∈ dom b →
        fderiv ℂ (chartTransition (chart a) (chart b)) (affineCoords (chart a) q)
          (vec a (affineCoords (chart a) q)) =
          u (affineCoords (chart a) q) • vec b (affineCoords (chart b) q)

/-- A smooth projective curve `C ⊆ X` is a smooth compact leaf of `F` if `C` lies in `X \ F.sing`
and its complex tangent space `T_p C` coincides with the foliation line at every `p ∈ C`. -/
def HolomorphicCurveFoliation.IsSmoothLeaf {N d : ℕ} {X : Set (ProjSpace N)}
    (F : HolomorphicCurveFoliation N d X) (C : Set (ProjSpace N)) : Prop :=
  C ⊆ X ∧
  Disjoint C F.sing ∧
  ∀ a p, p ∈ C → p.rep (F.chart a) ≠ 0 → affineCoords (F.chart a) p ∈ F.dom a →
    ∀ v : Fin N → ℂ,
      IsTangentVec C (F.chart a) p v ↔
        ∃ c : ℂ, v = c • F.vec a (affineCoords (F.chart a) p)

/-- A global holomorphic `1`-form `ω ∈ H^0(C, Ω^1_C)` on a smooth projective curve `C ⊆ ℂP^N`. -/
structure HolomorphicOneForm (N : ℕ) (C : Set (ProjSpace N)) where
  toFun : ProjSpace N → Fin (N + 1) → (Fin N → ℂ) → ℂ
  zero_outside : ∀ p i v, (p ∉ C ∨ p.rep i = 0 ∨ ¬ IsTangentVec C i p v) → toFun p i v = 0
  add_tangent : ∀ p ∈ C, ∀ i, p.rep i ≠ 0 → ∀ v w,
    IsTangentVec C i p v → IsTangentVec C i p w →
    toFun p i (v + w) = toFun p i v + toFun p i w
  smul_tangent : ∀ p ∈ C, ∀ i, p.rep i ≠ 0 → ∀ (c : ℂ) v,
    IsTangentVec C i p v → toFun p i (c • v) = c * toFun p i v
  compat : ∀ p ∈ C, ∀ i j, p.rep i ≠ 0 → p.rep j ≠ 0 → ∀ v,
    IsTangentVec C i p v →
    toFun p j (fderiv ℂ (chartTransition i j) (affineCoords i p) v) = toFun p i v
  holomorphic : ∀ p ∈ C, ∀ i, p.rep i ≠ 0 →
    ∃ (U : Set (Fin N → ℂ)) (α : (Fin N → ℂ) → (Fin N → ℂ) →L[ℂ] ℂ),
      IsOpen U ∧
      affineCoords i p ∈ U ∧
      DifferentiableOn ℂ α U ∧
      ∀ q ∈ C, q.rep i ≠ 0 → affineCoords i q ∈ U → ∀ v,
        IsTangentVec C i q v → toFun q i v = α (affineCoords i q) v

/-- A smooth projective curve `C ⊆ ℂP^N` has genus `g` when `dim_ℂ H^0(C, Ω^1_C) = g`. -/
def HasGenus (N : ℕ) (C : Set (ProjSpace N)) (g : ℕ) : Prop :=
  ∃ b : Fin g → HolomorphicOneForm N C,
    (∀ c : Fin g → ℂ,
      (∀ p ∈ C, ∀ i, p.rep i ≠ 0 → ∀ v, IsTangentVec C i p v →
        (∑ k : Fin g, c k * (b k).toFun p i v) = 0) → c = 0) ∧
    ∀ ω : HolomorphicOneForm N C, ∃ c : Fin g → ℂ,
      ∀ p ∈ C, ∀ i, p.rep i ≠ 0 → ∀ v, IsTangentVec C i p v →
        ω.toFun p i v = ∑ k : Fin g, c k * (b k).toFun p i v

/-- The projective hyperplane `{[z] ∈ ℂP^N | ℓ(z) = 0}` cut out by a linear form `ℓ`. -/
def hyperplane (N : ℕ) (ℓ : (Fin (N + 1) → ℂ) →ₗ[ℂ] ℂ) : Set (ProjSpace N) :=
  {p : ProjSpace N | ℓ p.rep = 0}

/-- A hyperplane `{ℓ = 0}` meets a curve `C ⊆ ℂP^N` transversely if `ℓ ≠ 0` and at every point of
`C ∩ {ℓ = 0}` the differential of the dehomogenized linear form is nonzero on `T_p C`. -/
def IsTransverseHyperplane (N : ℕ) (C : Set (ProjSpace N))
    (ℓ : (Fin (N + 1) → ℂ) →ₗ[ℂ] ℂ) : Prop :=
  ℓ ≠ 0 ∧
  ∀ p ∈ C ∩ hyperplane N ℓ, ∀ i : Fin (N + 1), p.rep i ≠ 0 →
    ∃ v : Fin N → ℂ, IsTangentVec C i p v ∧
      fderiv ℂ (fun x => ℓ (affineLift i x)) (affineCoords i p) v ≠ 0

/-- The intersection degree `O_X(1) · C` of a smooth projective curve `C ⊆ ℂP^N`: the common
cardinality of `C ∩ L` across all hyperplanes `L` meeting `C` transversely. -/
def HasProjectiveDegree (N : ℕ) (C : Set (ProjSpace N)) (k : ℕ) : Prop :=
  (∃ ℓ, IsTransverseHyperplane N C ℓ) ∧
  ∀ ℓ, IsTransverseHyperplane N C ℓ → (C ∩ hyperplane N ℓ).ncard = k

/-- For every smooth complex projective variety `X ⊆ ℂP^N`, every (possibly singular) holomorphic
foliation by curves `F` on `X`, and every genus `g > 1`, is the degree `O_X(1) · C` uniformly
bounded over all smooth projective curves `C ⊆ X` of genus `g` that are compact leaves of `F`? -/
theorem main :
    ∀ (N d : ℕ) (X : Set (ProjSpace N)),
      IsSmoothProjVariety N d X →
      ∀ (F : HolomorphicCurveFoliation N d X) (g : ℕ),
        1 < g →
        ∃ R : ℝ, ∀ (C : Set (ProjSpace N)) (k : ℕ),
          IsSmoothProjVariety N 1 C →
          HasGenus N C g →
          F.IsSmoothLeaf C →
          HasProjectiveDegree N C k →
          (k : ℝ) ≤ R := by
  sorry

end OMA.S_mo_484057
