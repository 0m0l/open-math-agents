import Mathlib

/-!
# Is a Kummer surface unirational over a sufficiently large finite field of characteristic 2?

Source: https://mathoverflow.net/questions/243830
Credit: @chenyangsu

Let A be a supersingular abelian surface over a sufficiently large finite field F_q of
characteristic 2, and let K_A = A / (-1) be its Kummer surface. Assume that A is F_q-simple
(that is, A is not F_q-isogenous to a direct product of two elliptic curves over F_q). Is the
Kummer surface K_A unirational over F_q?

Formalization notes:
- An abelian variety over a field k is formalized as a proper, geometrically integral group
  scheme over Spec k (following `Mathlib.AlgebraicGeometry.Group.Abelian`), with dimension
  given by `topologicalKrullDim A.left`. Smoothness over k (`AlgebraicGeometry.smooth_of_grpObj`)
  and commutativity of the group law (`isCommMonObj_of_isProper_of_geometricallyIntegral`) follow
  automatically in Mathlib.
- For an abelian surface A over a field k of characteristic 2, the Newton polygon of A[2^infinity]
  is symmetric of height 4 and dimension 2, so the only Newton polygon with no slope 0 is
  (1/2, 1/2, 1/2, 1/2). Thus A is supersingular if and only if A has 2-rank 0, equivalently
  A[2](k_bar) = {0}, i.e., every geometric point P : Spec k_bar -> A fixed by inversion [-1]
  equals the identity section.
- An abelian surface A over k is k-simple if there do not exist elliptic curves (1-dimensional
  abelian varieties) E_1, E_2 over k and a k-isogeny (finite surjective group-scheme morphism)
  E_1 x_k E_2 -> A.
- Even in characteristic 2, the inversion morphism [-1] on a 2-dimensional abelian variety A is
  a nontrivial k-automorphism of order 2, and the quotient Kummer surface K_A = A / (-1) is a
  geometrically integral surface over k whose function field K(K_A) is canonically isomorphic over
  k to the fixed subfield K(A)^{[-1]} of K(A) under the pullback of [-1] (for any integral domain
  R with an involution sigma, Frac(R^sigma) = (Frac R)^sigma holds in every characteristic via
  a/b = (a * sigma(b)) / (b * sigma(b))).
- Unirationality over k is a birational invariant: K_A (equivalently, its minimal smooth model)
  is k-unirational if and only if there exists a dominant k-rational map P^2_k -> K_A,
  equivalently a k-algebra homomorphism from K(K_A) = K(A)^{[-1]} into the rational function field
  k(t_0, t_1) = FractionRing (MvPolynomial (Fin 2) k).
-/

namespace OMA.S_mo_243830

open AlgebraicGeometry CategoryTheory MonoidalCategory

noncomputable section

/-- The geometric point `Spec (AlgebraicClosure k) ⟶ Spec k` over a field `k`. -/
def geomSpec (k : Type) [Field k] : Over (Spec (CommRingCat.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))

/-- An abelian surface `A` over a field `k` of characteristic 2 is supersingular iff it has
2-rank 0, i.e., the only geometric 2-torsion point `Spec (AlgebraicClosure k) ⟶ A` is the
identity section. -/
def IsSupersingularAbelianSurface {k : Type} [Field k]
    (A : Over (Spec (CommRingCat.of k))) [GrpObj A] : Prop :=
  ∀ P : geomSpec k ⟶ A,
    P ≫ GrpObj.inv = P → P = CartesianMonoidalCategory.toUnit (geomSpec k) ≫ MonObj.one

/-- An abelian surface `A` over `k` is `k`-simple iff it is not `k`-isogenous to a direct
product of two elliptic curves (1-dimensional abelian varieties) over `k`. -/
def IsSimpleAbelianSurface {k : Type} [Field k]
    (A : Over (Spec (CommRingCat.of k))) [GrpObj A] : Prop :=
  ¬ ∃ (E₁ E₂ : Over (Spec (CommRingCat.of k)))
      (_ : IsProper E₁.hom) (_ : GeometricallyIntegral E₁.hom) (hG₁ : GrpObj E₁)
      (_ : IsProper E₂.hom) (_ : GeometricallyIntegral E₂.hom) (hG₂ : GrpObj E₂),
      topologicalKrullDim E₁.left = (1 : WithBot ℕ∞) ∧
      topologicalKrullDim E₂.left = (1 : WithBot ℕ∞) ∧
      ∃ φ : E₁ ⊗ E₂ ⟶ A,
        (letI := hG₁; letI := hG₂; IsMonHom φ) ∧
        IsFinite φ.left ∧ AlgebraicGeometry.Surjective φ.left

/-- The canonical ring homomorphism `k →+* K(A)` into the function field of a geometrically
integral `k`-scheme `A`. -/
def functionFieldAlgebraMap {k : Type} [Field k]
    (A : Over (Spec (CommRingCat.of k))) [GeometricallyIntegral A.hom] :
    letI : IsIntegral A.left := GeometricallyIntegral.isIntegral_of_subsingleton A.hom
    k →+* A.left.functionField :=
  letI : IsIntegral A.left := GeometricallyIntegral.isIntegral_of_subsingleton A.hom
  letI : Nonempty (⊤ : A.left.Opens) := ⟨⟨genericPoint A.left, trivial⟩⟩
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
    A.hom.appTop ≫ A.left.germToFunctionField ⊤).hom

/-- The `k`-algebra involution on the function field `K(A)` induced by the group inversion
morphism `[-1] : A ⟶ A`. -/
def invFunctionField {k : Type} [Field k]
    (A : Over (Spec (CommRingCat.of k))) [GeometricallyIntegral A.hom] [GrpObj A] :
    letI : IsIntegral A.left := GeometricallyIntegral.isIntegral_of_subsingleton A.hom
    letI : Algebra k A.left.functionField := (functionFieldAlgebraMap A).toAlgebra
    A.left.functionField →ₐ[k] A.left.functionField :=
  letI : IsIntegral A.left := GeometricallyIntegral.isIntegral_of_subsingleton A.hom
  letI : Nonempty (⊤ : A.left.Opens) := ⟨⟨genericPoint A.left, trivial⟩⟩
  letI : Algebra k A.left.functionField := (functionFieldAlgebraMap A).toAlgebra
  let f : A.left ⟶ A.left := (GrpObj.inv (X := A)).left
  have hff : f ≫ f = 𝟙 A.left := by
    change (GrpObj.inv (X := A) ≫ GrpObj.inv (X := A)).left = 𝟙 A.left
    rw [GrpObj.inv_comp_inv]
    rfl
  haveI : IsIso f := ⟨⟨f, hff, hff⟩⟩
  have hgen : f (genericPoint A.left) = genericPoint A.left :=
    genericPoint_eq_of_isOpenImmersion f
  let φ : A.left.functionField ⟶ A.left.functionField :=
    A.left.presheaf.stalkSpecializes (show f (genericPoint A.left) ⤳ genericPoint A.left by rw [hgen]) ≫
      f.stalkMap (genericPoint A.left)
  { φ.hom with
    commutes' := fun c => by
      have hw : f ≫ A.hom = A.hom := (GrpObj.inv (X := A)).w
      have hsec :
          A.left.germToFunctionField ⊤ ≫ φ = f.appTop ≫ A.left.germToFunctionField ⊤ := by
        dsimp [φ, Scheme.germToFunctionField]
        rw [← Category.assoc, TopCat.Presheaf.germ_stalkSpecializes, Scheme.Hom.germ_stalkMap]
        rfl
      have happ : A.hom.appTop ≫ f.appTop = A.hom.appTop := by
        rw [← Scheme.Hom.comp_appTop, hw]
      change φ (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
          A.hom.appTop ≫ A.left.germToFunctionField ⊤) c) =
        ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
          A.hom.appTop ≫ A.left.germToFunctionField ⊤) c
      have hcomp :
          ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
            A.hom.appTop ≫ A.left.germToFunctionField ⊤) ≫ φ =
          (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
            A.hom.appTop ≫ A.left.germToFunctionField ⊤ := by
        rw [Category.assoc, Category.assoc, hsec, ← Category.assoc A.hom.appTop, happ]
      exact ConcreteCategory.congr_hom hcomp c }

/-- The function field `K(K_A) = K(A)^{[-1]}` of the Kummer surface `K_A = A / (-1)`, defined as
the fixed subfield of `K(A)` under the group inversion involution `[-1]`. -/
def kummerFunctionField {k : Type} [Field k]
    (A : Over (Spec (CommRingCat.of k))) [GeometricallyIntegral A.hom] [GrpObj A] :
    letI : IsIntegral A.left := GeometricallyIntegral.isIntegral_of_subsingleton A.hom
    letI : Algebra k A.left.functionField := (functionFieldAlgebraMap A).toAlgebra
    IntermediateField k A.left.functionField :=
  letI : IsIntegral A.left := GeometricallyIntegral.isIntegral_of_subsingleton A.hom
  letI : Algebra k A.left.functionField := (functionFieldAlgebraMap A).toAlgebra
  { AlgHom.equalizer (invFunctionField A) (AlgHom.id k A.left.functionField) with
    inv_mem' := fun x (hx : invFunctionField A x = x) => by
      change invFunctionField A x⁻¹ = x⁻¹
      rw [map_inv₀, hx] }

/-- The Kummer surface `K_A = A / (-1)` is unirational over `k` iff its function field
`K(K_A) = K(A)^{[-1]}` admits a `k`-algebra homomorphism into the rational function field
`k(t_0, t_1)` of `ℙ²_k` (equivalently, there exists a dominant `k`-rational map
`ℙ²_k ⤏ K_A`). -/
def IsKummerUnirational {k : Type} [Field k]
    (A : Over (Spec (CommRingCat.of k))) [GeometricallyIntegral A.hom] [GrpObj A] : Prop :=
  letI : IsIntegral A.left := GeometricallyIntegral.isIntegral_of_subsingleton A.hom
  letI : Algebra k A.left.functionField := (functionFieldAlgebraMap A).toAlgebra
  Nonempty (kummerFunctionField A →ₐ[k] FractionRing (MvPolynomial (Fin 2) k))

/-- Over a sufficiently large finite field `k` of characteristic 2, for every `k`-simple
supersingular abelian surface `A` over `k`, the Kummer surface `K_A = A / (-1)` is unirational
over `k`. -/
theorem main :
    ∃ N : ℕ, ∀ (k : Type) [Field k] [Fintype k] [CharP k 2], N ≤ Fintype.card k →
      ∀ (A : Over (Spec (CommRingCat.of k)))
        [IsProper A.hom] [GeometricallyIntegral A.hom] [GrpObj A],
        topologicalKrullDim A.left = (2 : WithBot ℕ∞) →
        IsSupersingularAbelianSurface A →
        IsSimpleAbelianSurface A →
        IsKummerUnirational A := by
  sorry

end

end OMA.S_mo_243830
