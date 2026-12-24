import Mathlib

/-!
# MO 282697: Intersection of curves in abelian varieties

Source: https://mathoverflow.net/questions/282697

Question (Felipe Voloch): Fix an abelian variety `A` of dimension at least `3` and a smooth,
projective, irreducible curve `C` inside `A` that generates `A` as an algebraic group, over an
algebraically closed field (specifically over `ℂ`, per the author's edit after Brendan Creutz
resolved the finite-field algebraic closure case). Fix a smooth, projective, irreducible curve `X`
and consider the set `S` of morphisms `f : X → A` with `f(X) ≠ C`. Is `#(f(X) ∩ C)` bounded or
unbounded as `f` varies in `S`?

Formalization: `main` states the universal boundedness assertion over `ℂ` for complex projective
abelian varieties `A ⊆ ℙ^N(ℂ)` of dimension `≥ 3`, smooth projective irreducible curves `C ⊆ A`
generating `A` (requiring both `⟨C⟩ = A` and `⟨C - p₀⟩ = A` for every `p₀ ∈ C`), and smooth
projective irreducible curves `X` over `ℂ`, with intersection size measured by `Set.encard`.
-/

namespace OMA.S_mo_282697

/-- Complex projective space `ℙ^N(ℂ)`. -/
abbrev ProjSpace (N : ℕ) := Projectivization ℂ (Fin (N + 1) → ℂ)

/-- A homogeneous polynomial `F` vanishes at `p ∈ ℙ^N(ℂ)` (well-defined independent of
representative when `F` is homogeneous). -/
def HomogZeroAt {N : ℕ} (F : MvPolynomial (Fin (N + 1)) ℂ) (p : ProjSpace N) : Prop :=
  MvPolynomial.eval p.rep F = 0

/-- A subset of `ℙ^N(ℂ)` is Zariski-closed if it is the common zero locus of a family of
homogeneous polynomials. -/
def IsZariskiClosed {N : ℕ} (S : Set (ProjSpace N)) : Prop :=
  ∃ I : Set (MvPolynomial (Fin (N + 1)) ℂ),
    (∀ F ∈ I, ∃ d : ℕ, F.IsHomogeneous d) ∧
    S = {p : ProjSpace N | ∀ F ∈ I, HomogZeroAt F p}

/-- Zariski-irreducibility of a subset of `ℙ^N(ℂ)`. -/
def IsZariskiIrreducible {N : ℕ} (S : Set (ProjSpace N)) : Prop :=
  S.Nonempty ∧
    ∀ Z₁ Z₂ : Set (ProjSpace N), IsZariskiClosed Z₁ → IsZariskiClosed Z₂ →
      S ⊆ Z₁ ∪ Z₂ → S ⊆ Z₁ ∨ S ⊆ Z₂

/-- The `i`-th standard affine chart `ℂ^N → ℙ^N(ℂ)`, inserting `1` at coordinate `i`. -/
noncomputable def affineChart {N : ℕ} (i : Fin (N + 1)) (x : Fin N → ℂ) : ProjSpace N :=
  Projectivization.mk ℂ (Fin.insertNth (α := fun _ => ℂ) i (1 : ℂ) x)
    (fun h => one_ne_zero
      ((Fin.insertNth_apply_same (α := fun _ => ℂ) i (1 : ℂ) x).symm.trans (congrFun h i)))

/-- The affine trace of `V ⊆ ℙ^N(ℂ)` in the `i`-th standard affine chart. -/
def affineTrace {N : ℕ} (i : Fin (N + 1)) (V : Set (ProjSpace N)) : Set (Fin N → ℂ) :=
  {x | affineChart i x ∈ V}

/-- The full affine vanishing ideal of `V` in the `i`-th standard affine chart. -/
def affineVanishingIdeal {N : ℕ} (i : Fin (N + 1)) (V : Set (ProjSpace N)) :
    Set (MvPolynomial (Fin N) ℂ) :=
  {g | ∀ x ∈ affineTrace i V, MvPolynomial.eval x g = 0}

/-- Differential linear functional `v ↦ ∑ j, (∂_j g)(x) * v_j` of a polynomial `g` at `x`. -/
noncomputable def polyDiff {N : ℕ} (x : Fin N → ℂ) (g : MvPolynomial (Fin N) ℂ) :
    (Fin N → ℂ) →ₗ[ℂ] ℂ :=
  ∑ j : Fin N, (MvPolynomial.eval x (MvPolynomial.pderiv j g)) • LinearMap.proj j

/-- The Zariski tangent space to `V` at `x` in the `i`-th affine chart: the common kernel of the
differentials of all polynomials vanishing on `V ∩ U_i`. -/
noncomputable def zariskiTangentSpace {N : ℕ} (i : Fin (N + 1)) (V : Set (ProjSpace N))
    (x : Fin N → ℂ) : Submodule ℂ (Fin N → ℂ) :=
  ⨅ g : affineVanishingIdeal i V, LinearMap.ker (polyDiff x g.1)

/-- The Jacobian linear map of an `m`-tuple of polynomials at `x`. -/
noncomputable def polyJacobian {N m : ℕ} (x : Fin N → ℂ) (g : Fin m → MvPolynomial (Fin N) ℂ) :
    (Fin N → ℂ) →ₗ[ℂ] (Fin m → ℂ) :=
  LinearMap.pi (fun k => polyDiff x (g k))

/-- A projective algebraic set `V ⊆ ℙ^N(ℂ)` is smooth of dimension `d` if `d ≤ N`, its Zariski
tangent space in every standard affine chart containing `p ∈ V` has dimension `d`, and every
`p ∈ V` has a Zariski-open neighborhood in some standard affine chart cut out by `N - d`
polynomials with surjective Jacobian at `p`. -/
def IsSmoothOfDim {N : ℕ} (V : Set (ProjSpace N)) (d : ℕ) : Prop :=
  d ≤ N ∧
  (∀ (i : Fin (N + 1)) (x : Fin N → ℂ), affineChart i x ∈ V →
    Module.finrank ℂ (zariskiTangentSpace i V x) = d) ∧
  (∀ p ∈ V, ∃ (i : Fin (N + 1)) (x : Fin N → ℂ) (U : Set (ProjSpace N))
      (g : Fin (N - d) → MvPolynomial (Fin N) ℂ),
    affineChart i x = p ∧ IsZariskiClosed Uᶜ ∧ p ∈ U ∧
    (∀ y : Fin N → ℂ, affineChart i y ∈ U →
      (affineChart i y ∈ V ↔ ∀ k : Fin (N - d), MvPolynomial.eval y (g k) = 0)) ∧
    Function.Surjective (polyJacobian x g))

/-- Regular morphism between projective algebraic subsets `V ⊆ ℙ^M(ℂ)` and `W ⊆ ℙ^N(ℂ)`: locally
on Zariski-open neighborhoods in `ℙ^M(ℂ)`, represented by homogeneous polynomials of a common
degree with no common zero on `V ∩ U`. -/
def IsRegularMorphism {M N : ℕ} {V : Set (ProjSpace M)} {W : Set (ProjSpace N)}
    (f : V → W) : Prop :=
  ∀ p : V, ∃ (U : Set (ProjSpace M)) (d : ℕ)
      (H : Fin (N + 1) → MvPolynomial (Fin (M + 1)) ℂ),
    IsZariskiClosed Uᶜ ∧ p.1 ∈ U ∧
    (∀ j : Fin (N + 1), (H j).IsHomogeneous d) ∧
    ∀ q : V, q.1 ∈ U →
      ∃ (hq : (fun j => MvPolynomial.eval q.1.rep (H j)) ≠ 0),
        (f q).1 = Projectivization.mk ℂ (fun j => MvPolynomial.eval q.1.rep (H j)) hq

/-- Index equivalence `(M + 1) * (N + 1) = (M * N + M + N) + 1` for the Segre embedding. -/
def segreEquiv (M N : ℕ) : Fin (M + 1) × Fin (N + 1) ≃ Fin ((M * N + M + N) + 1) :=
  finProdFinEquiv.trans
    (finCongr ((Nat.succ_mul M (N + 1)).trans
      ((congrArg (· + (N + 1)) (Nat.mul_succ M N)).trans
        (Nat.add_assoc (M * N + M) N 1).symm)))

/-- Raw Segre tensor product of two nonzero coordinate vectors. -/
def segreVec {M N : ℕ} (v : Fin (M + 1) → ℂ) (w : Fin (N + 1) → ℂ) :
    Fin ((M * N + M + N) + 1) → ℂ :=
  fun k => v ((segreEquiv M N).symm k).1 * w ((segreEquiv M N).symm k).2

/-- The Segre embedding `ℙ^M(ℂ) × ℙ^N(ℂ) → ℙ^(M*N + M + N)(ℂ)`. -/
noncomputable def segreMap {M N : ℕ} (p : ProjSpace M) (q : ProjSpace N) :
    ProjSpace (M * N + M + N) :=
  Projectivization.mk ℂ (segreVec p.rep q.rep)
    (fun h =>
      let ⟨i, hi⟩ := Function.ne_iff.mp p.rep_nonzero
      let ⟨j, hj⟩ := Function.ne_iff.mp q.rep_nonzero
      mul_ne_zero hi hj
        (show p.rep i * q.rep j = 0 from
          (congrArg (fun a => p.rep a.1 * q.rep a.2)
            ((segreEquiv M N).symm_apply_apply (i, j))).symm.trans
            (congrFun h (segreEquiv M N (i, j)))))

/-- The Segre product of two subsets `V₁ ⊆ ℙ^{M₁}(ℂ)` and `V₂ ⊆ ℙ^{M₂}(ℂ)`. -/
def segreProd {M₁ M₂ : ℕ} (V₁ : Set (ProjSpace M₁)) (V₂ : Set (ProjSpace M₂)) :
    Set (ProjSpace (M₁ * M₂ + M₁ + M₂)) :=
  {r | ∃ (p : V₁) (q : V₂), r = segreMap p.1 q.1}

/-- A binary map `V₁ → V₂ → W` is a regular morphism if the induced map on the Segre product
`segreProd V₁ V₂ → W` is a regular morphism. -/
def IsRegularProdMorphism {M₁ M₂ N : ℕ}
    {V₁ : Set (ProjSpace M₁)} {V₂ : Set (ProjSpace M₂)} {W : Set (ProjSpace N)}
    (f : V₁ → V₂ → W) : Prop :=
  ∃ g : segreProd V₁ V₂ → W,
    IsRegularMorphism g ∧
    ∀ (p : V₁) (q : V₂), g ⟨segreMap p.1 q.1, ⟨p, q, rfl⟩⟩ = f p q

/-- A smooth, projective, irreducible algebraic variety over `ℂ`. -/
structure SmoothProjVariety where
  ambDim : ℕ
  dim : ℕ
  carrier : Set (ProjSpace ambDim)
  closed : IsZariskiClosed carrier
  irreducible : IsZariskiIrreducible carrier
  smooth : IsSmoothOfDim carrier dim

/-- A complex projective abelian variety: a smooth, projective, irreducible variety over `ℂ`
equipped with a commutative algebraic group structure (regular addition and negation). -/
structure AbelianVariety extends SmoothProjVariety where
  groupInst : AddCommGroup carrier
  add_regular : IsRegularProdMorphism
    (fun p q => @HAdd.hAdd _ _ _ (@instHAdd _ groupInst.toAdd) p q)
  neg_regular : IsRegularMorphism (fun p => @Neg.neg _ groupInst.toNeg p)

/-- A smooth, projective, irreducible curve contained in `A`. -/
structure CurveIn (A : AbelianVariety) where
  carrier : Set (ProjSpace A.ambDim)
  subset : carrier ⊆ A.carrier
  closed : IsZariskiClosed carrier
  irreducible : IsZariskiIrreducible carrier
  smooth : IsSmoothOfDim carrier 1

/-- `C` generates `A` as an algebraic group: `C` generates `A` as a group, and every translate
`C - p₀` (`p₀ ∈ C`) also generates `A`. -/
def GeneratesAbelianVariety (A : AbelianVariety) (C : CurveIn A) : Prop :=
  letI := A.groupInst
  AddSubgroup.closure {p : A.carrier | p.1 ∈ C.carrier} = ⊤ ∧
    ∀ p₀ : A.carrier, p₀.1 ∈ C.carrier →
      AddSubgroup.closure
        {q : A.carrier | ∃ p : A.carrier, p.1 ∈ C.carrier ∧ q = p - p₀} = ⊤

/-- MO 282697 over `ℂ`: for every complex abelian variety `A` of dimension `≥ 3`, every smooth
projective irreducible curve `C ⊆ A` generating `A`, and every smooth projective irreducible curve
`X`, is `#(f(X) ∩ C)` bounded over all regular morphisms `f : X → A` with `f(X) ≠ C`? -/
theorem main :
    ∀ (A : AbelianVariety), 3 ≤ A.dim →
    ∀ (C : CurveIn A), GeneratesAbelianVariety A C →
    ∀ (X : SmoothProjVariety), X.dim = 1 →
      ∃ B : ℕ, ∀ f : X.carrier → A.carrier,
        IsRegularMorphism f →
        Subtype.val '' Set.range f ≠ C.carrier →
        (Subtype.val '' Set.range f ∩ C.carrier).encard ≤ (B : ℕ∞) := by
  sorry

end OMA.S_mo_282697
