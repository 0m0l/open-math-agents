import Mathlib

/-!
# Are smooth specializations of smooth hypersurfaces again hypersurfaces

Source: https://mathoverflow.net/questions/290955
Credit: @chenyangsu

Let `X ⊂ ℙ^n` be a smooth projective hypersurface of prime degree `d` over `ℂ`, with `n`
sufficiently large compared to `d`. Let `X₀` be a smooth projective specialization of `X`,
meaning there exists a smooth proper morphism of schemes `𝒳 ⟶ Spec ℂ[[t]]` whose generic fiber
is isomorphic over `ℂ((t))` to `X ×_{Spec ℂ} Spec ℂ((t))` and whose special fiber is isomorphic
over `ℂ` to `X₀`. The question asks whether `X₀` must again be a hypersurface in `ℙ^n`.

Conventions:
- `ℙ^n_ℂ` is `Proj ℂ[x₀, ..., xₙ]` with its standard `ℕ`-grading by total degree and canonical
  structure morphism to `Spec ℂ`.
- A hypersurface of degree `d ≥ 1` in `ℙ^n_ℂ` is `Proj (ℂ[x₀, ..., xₙ] ⧸ (F))` for a nonzero
  homogeneous polynomial `F` of degree `d`, equipped with its canonical structure morphism
  to `Spec ℂ`.
- A `ℂ`-scheme is projective over `Spec ℂ` if it admits a closed immersion into `ℙ^m_ℂ` over
  `Spec ℂ` for some `m : ℕ`.
- `Spec ℂ((t)) ⟶ Spec ℂ[[t]]` and `Spec ℂ ⟶ Spec ℂ[[t]]` are induced by the fraction-field
  inclusion `PowerSeries ℂ →+* LaurentSeries ℂ` and the constant-coefficient homomorphism
  `PowerSeries ℂ →+* ℂ`.
-/

namespace OMA.S_mo_290955

open AlgebraicGeometry CategoryTheory Limits
open scoped DirectSum

noncomputable section

/-- The standard `ℕ`-grading by total degree on `ℂ[x₀, ..., xₙ]`. -/
abbrev polyGrading (n : ℕ) : ℕ → Submodule ℂ (MvPolynomial (Fin (n + 1)) ℂ) :=
  MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ

/-- Projective `n`-space over `ℂ`, defined as `Proj ℂ[x₀, ..., xₙ]`. -/
def projSpace (n : ℕ) : Scheme.{0} :=
  letI : GradedRing (polyGrading n) := MvPolynomial.gradedAlgebra
  Proj (polyGrading n)

/-- The canonical identification of `ℂ` with the degree-`0` part of `ℂ[x₀, ..., xₙ]`. -/
def complexToPolyDegZero (n : ℕ) :
    letI : GradedRing (polyGrading n) := MvPolynomial.gradedAlgebra
    ℂ →+* polyGrading n 0 :=
  letI : GradedRing (polyGrading n) := MvPolynomial.gradedAlgebra
  { toFun := fun c => ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C _ c⟩
    map_one' := Subtype.ext MvPolynomial.C_1
    map_mul' := fun _ _ => Subtype.ext MvPolynomial.C_mul
    map_zero' := Subtype.ext MvPolynomial.C_0
    map_add' := fun _ _ => Subtype.ext MvPolynomial.C_add }

/-- The canonical structure morphism `ℙ^n_ℂ ⟶ Spec ℂ`. -/
def projSpaceToSpec (n : ℕ) : projSpace n ⟶ Spec (.of ℂ) :=
  letI : GradedRing (polyGrading n) := MvPolynomial.gradedAlgebra
  Proj.toSpecZero (polyGrading n) ≫ Spec.map (CommRingCat.ofHom (complexToPolyDegZero n))

/-- The quotient `ℕ`-grading on `ℂ[x₀, ..., xₙ] ⧸ (F)`. -/
def hypersurfaceGrading {n : ℕ} (F : MvPolynomial (Fin (n + 1)) ℂ) (k : ℕ) :
    Submodule ℂ
      (MvPolynomial (Fin (n + 1)) ℂ ⧸ Ideal.span ({F} : Set (MvPolynomial (Fin (n + 1)) ℂ))) :=
  (polyGrading n k).map (Ideal.Quotient.mkₐ ℂ (Ideal.span {F})).toLinearMap

/-- When `F` is homogeneous, the quotient `ℂ[x₀, ..., xₙ] ⧸ (F)` is an `ℕ`-graded ring. -/
abbrev hypersurfaceGradedRing {n d : ℕ} {F : MvPolynomial (Fin (n + 1)) ℂ}
    (hF : F.IsHomogeneous d) : GradedRing (hypersurfaceGrading F) := by
  letI : GradedRing (polyGrading n) := MvPolynomial.gradedAlgebra
  let I : Ideal (MvPolynomial (Fin (n + 1)) ℂ) := Ideal.span {F}
  have hI : I.IsHomogeneous (polyGrading n) :=
    Ideal.homogeneous_span (polyGrading n) {F} fun p hp =>
      ⟨d, by rwa [Set.mem_singleton_iff.mp hp]⟩
  let qMap : MvPolynomial (Fin (n + 1)) ℂ →ₗ[ℂ] MvPolynomial (Fin (n + 1)) ℂ ⧸ I :=
    (Ideal.Quotient.mkₐ ℂ I).toLinearMap
  let compHom (i : ℕ) : polyGrading n i →+ hypersurfaceGrading F i :=
    { toFun := fun x => ⟨qMap x.1, x.1, x.2, rfl⟩
      map_zero' := Subtype.ext (map_zero qMap)
      map_add' := fun x y => Subtype.ext (map_add qMap x.1 y.1) }
  let liftAux : MvPolynomial (Fin (n + 1)) ℂ →+ ⨁ i, hypersurfaceGrading F i :=
    (DirectSum.map compHom).comp (DirectSum.decomposeAddEquiv (polyGrading n)).toAddMonoidHom
  have hker : ∀ p ∈ I, liftAux p = 0 := by
    intro p hp
    ext i
    change qMap (DirectSum.decompose (polyGrading n) p i : MvPolynomial (Fin (n + 1)) ℂ) = 0
    have hmem : (DirectSum.decompose (polyGrading n) p i : MvPolynomial (Fin (n + 1)) ℂ) ∈ I :=
      hI i hp
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
  let decomp : (MvPolynomial (Fin (n + 1)) ℂ ⧸ I) →+ ⨁ i, hypersurfaceGrading F i :=
    QuotientAddGroup.lift I.toAddSubgroup liftAux hker
  refine
    { one_mem := ⟨1, MvPolynomial.isHomogeneous_one _ _, map_one (Ideal.Quotient.mk I)⟩
      mul_mem := ?_
      decompose' := decomp
      left_inv := ?_
      right_inv := ?_ }
  · intro i j x y hx hy
    rcases hx with ⟨p, hp, rfl⟩
    rcases hy with ⟨q, hq, rfl⟩
    exact ⟨p * q, MvPolynomial.IsHomogeneous.mul hp hq, map_mul (Ideal.Quotient.mk I) p q⟩
  · intro q
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    change DirectSum.coeAddMonoidHom (hypersurfaceGrading F) (liftAux p) = Ideal.Quotient.mk I p
    have hcomm :
        (DirectSum.coeAddMonoidHom (hypersurfaceGrading F)).comp (DirectSum.map compHom) =
          (Ideal.Quotient.mk I).toAddMonoidHom.comp (DirectSum.coeAddMonoidHom (polyGrading n)) := by
      ext i x
      rfl
    have h1 := DFunLike.congr_fun hcomm (DirectSum.decompose (polyGrading n) p)
    have h2 :
        DirectSum.coeAddMonoidHom (polyGrading n) (DirectSum.decompose (polyGrading n) p) = p :=
      DirectSum.Decomposition.left_inv p
    simpa [liftAux, DirectSum.decomposeAddEquiv, h2] using h1
  · intro x
    refine DirectSum.induction_on x ?_ ?_ ?_
    · simp
    · intro i y
      rcases y with ⟨q, p, hp, rfl⟩
      rw [DirectSum.coeAddMonoidHom_of]
      change liftAux p = DirectSum.of (fun j => hypersurfaceGrading F j) i ⟨qMap p, p, hp, rfl⟩
      simp [liftAux, DirectSum.decomposeAddEquiv, DirectSum.decompose_of_mem (polyGrading n) hp,
        compHom]
    · intro a b ha hb
      simp [map_add, ha, hb]

/-- The projective hypersurface `V₊(F) = Proj (ℂ[x₀, ..., xₙ] ⧸ (F)) ⊂ ℙ^n_ℂ`. -/
def hypersurface {n d : ℕ} (F : MvPolynomial (Fin (n + 1)) ℂ)
    (hF : F.IsHomogeneous d) : Scheme.{0} :=
  letI : GradedRing (hypersurfaceGrading F) := hypersurfaceGradedRing hF
  Proj (hypersurfaceGrading F)

/-- The canonical ring homomorphism from `ℂ` to the degree-`0` part of `ℂ[x₀, ..., xₙ] ⧸ (F)`. -/
def complexToHypersurfaceDegZero {n d : ℕ} (F : MvPolynomial (Fin (n + 1)) ℂ)
    (hF : F.IsHomogeneous d) :
    letI : GradedRing (hypersurfaceGrading F) := hypersurfaceGradedRing hF
    ℂ →+* hypersurfaceGrading F 0 :=
  letI : GradedRing (hypersurfaceGrading F) := hypersurfaceGradedRing hF
  { toFun := fun c =>
      ⟨Ideal.Quotient.mk _ (MvPolynomial.C c), MvPolynomial.C c,
        MvPolynomial.isHomogeneous_C _ c, rfl⟩
    map_one' := Subtype.ext (by simp)
    map_mul' := fun _ _ => Subtype.ext (by simp)
    map_zero' := Subtype.ext (by simp)
    map_add' := fun _ _ => Subtype.ext (by simp) }

/-- The canonical structure morphism `V₊(F) ⟶ Spec ℂ`. -/
def hypersurfaceToSpec {n d : ℕ} (F : MvPolynomial (Fin (n + 1)) ℂ)
    (hF : F.IsHomogeneous d) : hypersurface F hF ⟶ Spec (.of ℂ) :=
  letI : GradedRing (hypersurfaceGrading F) := hypersurfaceGradedRing hF
  Proj.toSpecZero (hypersurfaceGrading F) ≫
    Spec.map (CommRingCat.ofHom (complexToHypersurfaceDegZero F hF))

/-- A `ℂ`-scheme `X ⟶ Spec ℂ` is projective over `Spec ℂ` if it admits a closed immersion
into `ℙ^m_ℂ` over `Spec ℂ` for some `m : ℕ`. -/
def IsProjectiveOverC {X : Scheme.{0}} (sX : X ⟶ Spec (.of ℂ)) : Prop :=
  ∃ (m : ℕ) (i : X ⟶ projSpace m), IsClosedImmersion i ∧ i ≫ projSpaceToSpec m = sX

/-- The formal disc `Spec ℂ[[t]]`. -/
def specPowerSeries : Scheme.{0} :=
  Spec (.of (PowerSeries ℂ))

/-- The formal punctured disc `Spec ℂ((t))`. -/
def specLaurentSeries : Scheme.{0} :=
  Spec (.of (LaurentSeries ℂ))

/-- The generic point `Spec ℂ((t)) ⟶ Spec ℂ[[t]]`. -/
def genericPoint : specLaurentSeries ⟶ specPowerSeries :=
  Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries ℂ) (LaurentSeries ℂ)))

/-- The closed point `Spec ℂ ⟶ Spec ℂ[[t]]` given by `t ↦ 0`. -/
def specialPoint : Spec (.of ℂ) ⟶ specPowerSeries :=
  Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R := ℂ)))

/-- The canonical inclusion `ℂ →+* ℂ((t))`. -/
def complexToLaurent : ℂ →+* LaurentSeries ℂ :=
  (algebraMap (PowerSeries ℂ) (LaurentSeries ℂ)).comp (PowerSeries.C (R := ℂ))

/-- The base-change morphism `Spec ℂ((t)) ⟶ Spec ℂ`. -/
def specLaurentToSpecC : specLaurentSeries ⟶ Spec (.of ℂ) :=
  Spec.map (CommRingCat.ofHom complexToLaurent)

/-- `X` specializes smoothly to `X₀` if there exists a smooth proper morphism
`𝒳 ⟶ Spec ℂ[[t]]` whose generic fiber is isomorphic over `Spec ℂ((t))` to
`X ×_{Spec ℂ} Spec ℂ((t))` and whose special fiber is isomorphic over `Spec ℂ` to `X₀`. -/
def IsSmoothSpecialization {X X₀ : Scheme.{0}}
    (sX : X ⟶ Spec (.of ℂ)) (sX₀ : X₀ ⟶ Spec (.of ℂ)) : Prop :=
  ∃ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ specPowerSeries),
    Smooth f ∧ IsProper f ∧
    Nonempty (Over.mk (pullback.snd f genericPoint) ≅
      Over.mk (pullback.snd sX specLaurentToSpecC)) ∧
    Nonempty (Over.mk (pullback.snd f specialPoint) ≅ Over.mk sX₀)

theorem main :
    ∀ d : ℕ, d.Prime →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ (F : MvPolynomial (Fin (n + 1)) ℂ) (hF : F.IsHomogeneous d),
          F ≠ 0 →
          Smooth (hypersurfaceToSpec F hF) →
          ∀ (X₀ : Scheme.{0}) (sX₀ : X₀ ⟶ Spec (.of ℂ)),
            Smooth sX₀ →
            IsProjectiveOverC sX₀ →
            IsSmoothSpecialization (hypersurfaceToSpec F hF) sX₀ →
            ∃ (e : ℕ) (_ : 1 ≤ e) (G : MvPolynomial (Fin (n + 1)) ℂ)
              (hG : G.IsHomogeneous e),
              G ≠ 0 ∧
              Nonempty (Over.mk sX₀ ≅ Over.mk (hypersurfaceToSpec G hG)) := by
  sorry

end

end OMA.S_mo_290955
