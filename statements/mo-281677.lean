import Mathlib

/-!
# Can Kummer surfaces coming from the same abelian surface be Cremona equivalent / isomorphic?

Source: https://mathoverflow.net/questions/281677
Credit: @chenyangsu

Let `A` be a simple complex abelian surface admitting two non-equivalent principal polarizations
`D₁` and `D₂` in `NS(A)` (up to isomorphism of principally polarized abelian surfaces), giving
two non-isomorphic smooth projective curves of genus `2`. Each `Dᵢ` yields the complete linear
system `|2 Dᵢ| : A → ℙ³_ℂ`, which factors through a closed embedding `A / (-1) ↪ ℙ³_ℂ` onto a
Kummer quartic surface `Sᵢ ⊂ ℙ³_ℂ` with sixteen nodes.

The question asks whether such surfaces `S₁` and `S₂` can be Cremona equivalent (related by
`f ∈ Bir(ℙ³_ℂ)` inducing a birational map `S₁ ⤏ S₂`), Cremona isomorphic (`f` inducing an
isomorphism `S₁ ≅ S₂`), or projectively equivalent (`g ∈ Aut(ℙ³_ℂ)` restricting to `S₁ ≅ S₂`).
Projective equivalence is classically impossible (as noted in the MathOverflow discussion, since
pulling back `𝒪(1)` recovers the principal polarization), and Cremona isomorphism implies
Cremona equivalence. Thus the open existence question asks whether there exists such a pair
`(S₁, S₂)` that is Cremona equivalent in `ℙ³_ℂ`.

Conventions:
- A principally polarized complex abelian surface is represented by a period matrix `τ` in the
  Siegel upper half-space `ℌ₂` (a symmetric `2 × 2` complex matrix with positive-definite
  imaginary part), with period lattice `Λ_τ = τ ℤ² + ℤ² ⊂ ℂ²`.
- Simplicity of `A_τ = ℂ² / Λ_τ` means `ℂ²` has no `1`-dimensional complex subspace whose
  intersection with `Λ_τ` has real rank `2` (equivalently, no elliptic curve subgroup).
- Two period matrices `τ₁, τ₂ ∈ ℌ₂` define isomorphic unpolarized abelian surfaces iff there
  exists `M ∈ GL₂(ℂ)` with `M(Λ_{τ₁}) = Λ_{τ₂}`, and isomorphic principally polarized abelian
  surfaces iff such an `M` arises from a symplectic change of basis in `Sp₄(ℤ)`.
- The embedding `|2Θ| : A_τ / (-1) ↪ ℙ³_ℂ` is given by the four classical second-order Riemann
  theta functions `θ_i(τ, z)` for `i ∈ Fin 4` (characteristics `{0, 1/2}²`), and `S_τ ⊂ ℙ³_ℂ`
  is `Proj (ℂ[X₀, X₁, X₂, X₃] ⧸ I_τ)` for its homogeneous vanishing ideal `I_τ`, equipped with
  its canonical closed immersion `S_τ ⟶ ℙ³_ℂ` via `Proj.map`.
- Cremona equivalence of `S₁, S₂ ⊂ ℙ³_ℂ` means there exists `f ∈ Bir(ℙ³_ℂ)` (a `Scheme.PartialIso`
  of `ℙ³_ℂ` over `Spec ℂ`) restricting to a birational map (`Scheme.PartialIso`) between `S₁` and
  `S₂` over `Spec ℂ`.
-/

namespace OMA.S_mo_281677

open AlgebraicGeometry CategoryTheory
open scoped DirectSum

noncomputable section

/-- A `2 × 2` complex matrix `τ` lies in the Siegel upper half-space `ℌ₂` if it is symmetric
and its imaginary part is positive definite. -/
def InSiegelUpperHalfSpace (τ : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  τ.IsSymm ∧
    ∀ v : Fin 2 → ℝ, v ≠ 0 →
      0 < ∑ i : Fin 2, ∑ j : Fin 2, v i * (τ i j).im * v j

/-- The period lattice `Λ_τ = τ ℤ² + ℤ² ⊂ ℂ²` associated to `τ ∈ ℌ₂`. -/
def periodLattice (τ : Matrix (Fin 2) (Fin 2) ℂ) : Set (Fin 2 → ℂ) :=
  { v | ∃ m n : Fin 2 → ℤ,
      v = τ.mulVec (fun i => (m i : ℂ)) + fun i => (n i : ℂ) }

/-- The complex abelian surface `A_τ = ℂ² / Λ_τ` is simple iff it contains no `1`-dimensional
complex subtorus, i.e., no `1`-dimensional complex line in `ℂ²` meets `Λ_τ` in a rank-`2`
real lattice. -/
def IsSimpleAbelianSurface (τ : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ¬ ∃ w : Fin 2 → ℂ, w ≠ 0 ∧
      ∃ a b : ℂ, (a * starRingEnd ℂ b).im ≠ 0 ∧
        (a • w) ∈ periodLattice τ ∧ (b • w) ∈ periodLattice τ

/-- Two period matrices `τ₁, τ₂ ∈ ℌ₂` define isomorphic unpolarized complex abelian surfaces
`ℂ² / Λ_{τ₁} ≅ ℂ² / Λ_{τ₂}` iff some `M ∈ GL₂(ℂ)` maps `Λ_{τ₁}` bijectively onto `Λ_{τ₂}`. -/
def IsIsomorphicAbelianSurface (τ₁ τ₂ : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∃ M : Matrix.GeneralLinearGroup (Fin 2) ℂ,
    ∀ v : Fin 2 → ℂ, v ∈ periodLattice τ₁ ↔ M.1.mulVec v ∈ periodLattice τ₂

/-- Two period matrices `τ₁, τ₂ ∈ ℌ₂` define isomorphic principally polarized abelian surfaces
iff an isomorphism `M ∈ GL₂(ℂ)` from `ℂ² / Λ_{τ₁}` to `ℂ² / Λ_{τ₂}` preserves the standard
unimodular symplectic form (equivalently, arises from a block matrix in `Sp₄(ℤ)`). -/
def IsIsomorphicPPAS (τ₁ τ₂ : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∃ (M : Matrix.GeneralLinearGroup (Fin 2) ℂ) (A B C D : Matrix (Fin 2) (Fin 2) ℤ),
    A.transpose * C = C.transpose * A ∧
    B.transpose * D = D.transpose * B ∧
    A.transpose * D - C.transpose * B = 1 ∧
    M.1 * τ₁ = τ₂ * A.map (Int.cast : ℤ → ℂ) + C.map (Int.cast : ℤ → ℂ) ∧
    M.1 = τ₂ * B.map (Int.cast : ℤ → ℂ) + D.map (Int.cast : ℤ → ℂ)

/-- The four half-integer characteristics in `{0, 1/2}²` indexed by `Fin 4`. -/
def halfChar (i : Fin 4) : Fin 2 → ℂ :=
  ![((i.val / 2 : ℕ) : ℂ) / 2, ((i.val % 2 : ℕ) : ℂ) / 2]

/-- The four classical second-order Riemann theta functions giving the canonical map
`|2Θ| : ℂ² / Λ_τ → ℙ³_ℂ` onto the Kummer quartic surface `A_τ / (-1) ↪ ℙ³_ℂ`. -/
def theta2 (τ : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 4) (z : Fin 2 → ℂ) : ℂ :=
  tsum fun n : Fin 2 → ℤ =>
    Complex.exp
      (2 * Real.pi * Complex.I *
          (∑ j : Fin 2, ∑ k : Fin 2,
            ((n j : ℂ) + halfChar i j) * τ j k * ((n k : ℂ) + halfChar i k)) +
        4 * Real.pi * Complex.I *
          (∑ j : Fin 2, ((n j : ℂ) + halfChar i j) * z j))

/-- The standard `ℕ`-grading by total degree on `ℂ[X₀, X₁, X₂, X₃]`. -/
abbrev polyGrading : ℕ → Submodule ℂ (MvPolynomial (Fin 4) ℂ) :=
  MvPolynomial.homogeneousSubmodule (Fin 4) ℂ

/-- Projective `3`-space `ℙ³_ℂ = Proj ℂ[X₀, X₁, X₂, X₃]`. -/
def proj3 : Scheme.{0} :=
  letI : GradedRing polyGrading := MvPolynomial.gradedAlgebra
  Proj polyGrading

/-- The canonical identification of `ℂ` with the degree-`0` part of `ℂ[X₀, X₁, X₂, X₃]`. -/
def complexToPolyDegZero :
    letI : GradedRing polyGrading := MvPolynomial.gradedAlgebra
    ℂ →+* polyGrading 0 :=
  letI : GradedRing polyGrading := MvPolynomial.gradedAlgebra
  { toFun := fun c => ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C _ c⟩
    map_one' := Subtype.ext MvPolynomial.C_1
    map_mul' := fun _ _ => Subtype.ext MvPolynomial.C_mul
    map_zero' := Subtype.ext MvPolynomial.C_0
    map_add' := fun _ _ => Subtype.ext MvPolynomial.C_add }

/-- The canonical structure morphism `ℙ³_ℂ ⟶ Spec ℂ`. -/
def proj3ToSpec : proj3 ⟶ Spec (.of ℂ) :=
  letI : GradedRing polyGrading := MvPolynomial.gradedAlgebra
  Proj.toSpecZero polyGrading ≫ Spec.map (CommRingCat.ofHom complexToPolyDegZero)

/-- The homogeneous vanishing ideal in `ℂ[X₀, X₁, X₂, X₃]` of the affine cone over the image of
`|2Θ| : A_τ → ℙ³_ℂ`. When `A_τ` is simple, this is the principal prime ideal generated by the
irreducible Kummer quartic polynomial of `S_τ = A_τ / (-1) ⊂ ℙ³_ℂ`. -/
def kummerIdeal (τ : Matrix (Fin 2) (Fin 2) ℂ) : Ideal (MvPolynomial (Fin 4) ℂ) where
  carrier :=
    { P | ∀ (c : ℂ) (z : Fin 2 → ℂ),
        MvPolynomial.eval (fun i => c * theta2 τ i z) P = 0 }
  add_mem' {P Q} hP hQ c z := by
    simp [map_add, hP c z, hQ c z]
  zero_mem' c z := by
    simp
  smul_mem' R {P} hP c z := by
    simp [smul_eq_mul, map_mul, hP c z]

/-- The quotient `ℕ`-grading on `ℂ[X₀, X₁, X₂, X₃] ⧸ kummerIdeal τ`. -/
def kummerGrading (τ : Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) :
    Submodule ℂ (MvPolynomial (Fin 4) ℂ ⧸ kummerIdeal τ) :=
  (polyGrading k).map (Ideal.Quotient.mkₐ ℂ (kummerIdeal τ)).toLinearMap

/-- Because `kummerIdeal τ` is homogeneous, `ℂ[X₀, X₁, X₂, X₃] ⧸ kummerIdeal τ` inherits an
`ℕ`-graded ring structure. -/
abbrev kummerGradedRing (τ : Matrix (Fin 2) (Fin 2) ℂ) : GradedRing (kummerGrading τ) := by
  letI : GradedRing polyGrading := MvPolynomial.gradedAlgebra
  have hEvalScale :
      ∀ (k : ℕ) (R : MvPolynomial (Fin 4) ℂ) (_ : R.IsHomogeneous k) (t : ℂ) (v : Fin 4 → ℂ),
        MvPolynomial.eval (fun i => t * v i) R = t ^ k * MvPolynomial.eval v R := by
    intro k R hR t v
    rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdeg : ∑ i : Fin 4, d i = k := by
      have hmem : R.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
      have h1 : d.sum (fun _ n => n) = k := by
        simpa [Finsupp.weight_apply] using hR hmem
      rw [← h1, Finsupp.sum_fintype _ _ (fun _ => rfl)]
    have hprod :
        (∏ i : Fin 4, (t * v i) ^ d i) = t ^ k * ∏ i : Fin 4, v i ^ d i := by
      simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
    rw [hprod]
    ring
  have hI : (kummerIdeal τ).IsHomogeneous polyGrading := by
    intro d P hP
    change (DirectSum.decompose polyGrading P d : MvPolynomial (Fin 4) ℂ) ∈ kummerIdeal τ
    have hdecomp :
        (DirectSum.decompose polyGrading P d : MvPolynomial (Fin 4) ℂ) =
          MvPolynomial.homogeneousComponent d P :=
      MvPolynomial.decomposition.decompose'_apply P d
    rw [hdecomp]
    intro c z
    let v : Fin 4 → ℂ := fun i => theta2 τ i z
    have hvan : MvPolynomial.eval v (MvPolynomial.homogeneousComponent d P) = 0 := by
      by_cases hlt : P.totalDegree < d
      · rw [MvPolynomial.homogeneousComponent_eq_zero d P hlt, map_zero]
      · let q : Polynomial ℂ :=
          ∑ k ∈ Finset.range (P.totalDegree + 1),
            Polynomial.monomial k (MvPolynomial.eval v (MvPolynomial.homogeneousComponent k P))
        have hqeval : ∀ t : ℂ, q.eval t = 0 := by
          intro t
          have h1 :
              q.eval t =
                ∑ k ∈ Finset.range (P.totalDegree + 1),
                  MvPolynomial.eval (fun i => t * v i)
                    (MvPolynomial.homogeneousComponent k P) := by
            simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hEvalScale k _ (MvPolynomial.homogeneousComponent_isHomogeneous k P) t v,
              mul_comm]
          rw [h1, ← map_sum, MvPolynomial.sum_homogeneousComponent]
          exact hP t z
        have hq0 : q = 0 := Polynomial.funext fun t => by simp [hqeval t]
        have hcoeff : q.coeff d = 0 := by rw [hq0, Polynomial.coeff_zero]
        have hdmem : d ∈ Finset.range (P.totalDegree + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp hlt))
        have hqcoeff :
            q.coeff d = MvPolynomial.eval v (MvPolynomial.homogeneousComponent d P) := by
          simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
          rw [Finset.sum_ite_eq' _ d, if_pos hdmem]
        exact hqcoeff.symm.trans hcoeff
    rw [hEvalScale d _ (MvPolynomial.homogeneousComponent_isHomogeneous d P) c v, hvan, mul_zero]
  let qMap : MvPolynomial (Fin 4) ℂ →ₗ[ℂ] MvPolynomial (Fin 4) ℂ ⧸ kummerIdeal τ :=
    (Ideal.Quotient.mkₐ ℂ (kummerIdeal τ)).toLinearMap
  let compHom (i : ℕ) : polyGrading i →+ kummerGrading τ i :=
    { toFun := fun x => ⟨qMap x.1, x.1, x.2, rfl⟩
      map_zero' := Subtype.ext (map_zero qMap)
      map_add' := fun x y => Subtype.ext (map_add qMap x.1 y.1) }
  let liftAux : MvPolynomial (Fin 4) ℂ →+ ⨁ i, kummerGrading τ i :=
    (DirectSum.map compHom).comp (DirectSum.decomposeAddEquiv polyGrading).toAddMonoidHom
  have hker : ∀ p ∈ kummerIdeal τ, liftAux p = 0 := by
    intro p hp
    ext i
    change qMap (DirectSum.decompose polyGrading p i : MvPolynomial (Fin 4) ℂ) = 0
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (hI i hp)
  let decomp : (MvPolynomial (Fin 4) ℂ ⧸ kummerIdeal τ) →+ ⨁ i, kummerGrading τ i :=
    QuotientAddGroup.lift (kummerIdeal τ).toAddSubgroup liftAux hker
  refine
    { one_mem := ⟨1, MvPolynomial.isHomogeneous_one _ _, map_one (Ideal.Quotient.mk _)⟩
      mul_mem := ?_
      decompose' := decomp
      left_inv := ?_
      right_inv := ?_ }
  · intro i j x y hx hy
    rcases hx with ⟨p, hp, rfl⟩
    rcases hy with ⟨q, hq, rfl⟩
    exact ⟨p * q, MvPolynomial.IsHomogeneous.mul hp hq, map_mul (Ideal.Quotient.mk _) p q⟩
  · intro q
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    change DirectSum.coeAddMonoidHom (kummerGrading τ) (liftAux p) =
      Ideal.Quotient.mk (kummerIdeal τ) p
    have hcomm :
        (DirectSum.coeAddMonoidHom (kummerGrading τ)).comp (DirectSum.map compHom) =
          (Ideal.Quotient.mk (kummerIdeal τ)).toAddMonoidHom.comp
            (DirectSum.coeAddMonoidHom polyGrading) := by
      ext i x
      rfl
    have h1 := DFunLike.congr_fun hcomm (DirectSum.decompose polyGrading p)
    have h2 : DirectSum.coeAddMonoidHom polyGrading (DirectSum.decompose polyGrading p) = p :=
      DirectSum.Decomposition.left_inv p
    simpa [liftAux, DirectSum.decomposeAddEquiv, h2] using h1
  · intro x
    refine DirectSum.induction_on x ?_ ?_ ?_
    · simp
    · intro i y
      rcases y with ⟨q, p, hp, rfl⟩
      rw [DirectSum.coeAddMonoidHom_of]
      change liftAux p = DirectSum.of (fun j => kummerGrading τ j) i ⟨qMap p, p, hp, rfl⟩
      simp [liftAux, DirectSum.decomposeAddEquiv, DirectSum.decompose_of_mem polyGrading hp,
        compHom]
    · intro a b ha hb
      simp [map_add, ha, hb]

/-- The Kummer quartic surface `S_τ = Proj (ℂ[X₀, X₁, X₂, X₃] ⧸ kummerIdeal τ)` in `ℙ³_ℂ`. -/
def kummerSurface (τ : Matrix (Fin 2) (Fin 2) ℂ) : Scheme.{0} :=
  letI : GradedRing (kummerGrading τ) := kummerGradedRing τ
  Proj (kummerGrading τ)

/-- The canonical graded quotient homomorphism `ℂ[X₀, X₁, X₂, X₃] →+*ᵍ ℂ[X₀, X₁, X₂, X₃] ⧸ I_τ`. -/
def kummerQuotHom (τ : Matrix (Fin 2) (Fin 2) ℂ) :
    polyGrading →+*ᵍ kummerGrading τ where
  toRingHom := Ideal.Quotient.mk (kummerIdeal τ)
  map_mem {_ x} hx := ⟨x, hx, rfl⟩

/-- The canonical closed immersion `S_τ ↪ ℙ³_ℂ` induced by `kummerQuotHom τ`. -/
def kummerEmbedding (τ : Matrix (Fin 2) (Fin 2) ℂ) : kummerSurface τ ⟶ proj3 :=
  letI : GradedRing polyGrading := MvPolynomial.gradedAlgebra
  letI : GradedRing (kummerGrading τ) := kummerGradedRing τ
  Proj.map (kummerQuotHom τ) <| by
    change HomogeneousIdeal.irrelevant (kummerGrading τ) ≤
      (HomogeneousIdeal.irrelevant polyGrading).map (kummerQuotHom τ)
    change (HomogeneousIdeal.irrelevant (kummerGrading τ)).toIdeal ≤
      ((HomogeneousIdeal.irrelevant polyGrading).map (kummerQuotHom τ)).toIdeal
    rw [HomogeneousIdeal.irrelevant_eq_span, HomogeneousIdeal.toIdeal_map, Ideal.span_le]
    rintro y hy
    rcases Set.mem_iUnion.mp hy with ⟨i, hy⟩
    rcases Set.mem_iUnion.mp hy with ⟨hi, ⟨p, hp, rfl⟩⟩
    exact Ideal.mem_map_of_mem (kummerQuotHom τ).toRingHom
      (HomogeneousIdeal.mem_irrelevant_of_mem polyGrading hi hp)

/-- The canonical structure morphism `S_τ ⟶ Spec ℂ`. -/
def kummerToSpec (τ : Matrix (Fin 2) (Fin 2) ℂ) : kummerSurface τ ⟶ Spec (.of ℂ) :=
  kummerEmbedding τ ≫ proj3ToSpec

/-- Two Kummer quartic surfaces `S₁, S₂ ⊂ ℙ³_ℂ` are Cremona equivalent if there exists a
birational transformation `f ∈ Bir(ℙ³_ℂ)` over `Spec ℂ` restricting to a birational equivalence
`ft : S₁ ⤏ S₂` over `Spec ℂ`. -/
def CremonaEquivalent (τ₁ τ₂ : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∃ (f : Scheme.PartialIso proj3 proj3)
    (ft : Scheme.PartialIso (kummerSurface τ₁) (kummerSurface τ₂))
    (h₁ : ft.source.toScheme ⟶ f.source.toScheme)
    (h₂ : ft.target.toScheme ⟶ f.target.toScheme),
    f.IsOver proj3ToSpec proj3ToSpec ∧
    ft.IsOver (kummerToSpec τ₁) (kummerToSpec τ₂) ∧
    h₁ ≫ f.source.ι = ft.source.ι ≫ kummerEmbedding τ₁ ∧
    h₂ ≫ f.target.ι = ft.target.ι ≫ kummerEmbedding τ₂ ∧
    h₁ ≫ f.iso.hom = ft.iso.hom ≫ h₂

theorem main :
    ∃ τ₁ τ₂ : Matrix (Fin 2) (Fin 2) ℂ,
      InSiegelUpperHalfSpace τ₁ ∧
      InSiegelUpperHalfSpace τ₂ ∧
      IsSimpleAbelianSurface τ₁ ∧
      IsIsomorphicAbelianSurface τ₁ τ₂ ∧
      ¬ IsIsomorphicPPAS τ₁ τ₂ ∧
      CremonaEquivalent τ₁ τ₂ := by
  sorry

end

end OMA.S_mo_281677
