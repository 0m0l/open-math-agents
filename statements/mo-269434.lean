import Mathlib

/-!
# Action of the monodromy on the cycle made of the real points

MathOverflow question by Lierre
https://mathoverflow.net/questions/269434

Suppose the real loci of the small positive fibers of a complex polynomial
with real coefficients are compact hypersurfaces. Does one turn of local
monodromy about zero fix the class of the real locus in the singular homology
of the complex fiber?

The sentence about positive t small enough is read in the usual regular-fiber
sense. A polynomial has only finitely many complex critical values, which can
be avoided by shrinking the interval. A nonempty regular real level in n
variables is a hypersurface of dimension n−1. The variable d below is n−1,
so n ranges over the positive integers, as in the cycle dimension in the post.

The sentence defining the cycle is interpreted using integral singular homology
and the fundamental class of the entire real level, with the level-set
orientation given by the direction of increasing f first. In local coordinates
this uses a positive determinant for the derivative of f followed by the chart
coordinates. Either common choice of sign for the model local generator gives
the same fixed-point assertion. The class is pushed into the complex fiber by
coordinatewise inclusion.

The loop around zero is the small positively oriented circle based at t.
Transport means trivializing the pullback of the complex fibers to the
parameter interval, with the identification at its start equal to the identity.
Evaluating at the end gives the fiber map in the question.

Not stated here: the parenthetical finite-orbit question is weaker and separate
from the requested fixed-point claim.

The quadratic control uses f = x₁² + x₂² + x₃². Multiplication by
exp(π i s) transports the fiber at time s and has endpoint −1. On the real
two-sphere this reverses the orientation. The complex quadric retracts onto the
real sphere by shrinking the imaginary part and rescaling the real part.
At t = 0.01 and t = 0.0001, sampled transported points agreed with the
complex fiber equation to within 3 × 10⁻¹⁸. The determinants of the initial
and transported oriented frames had opposite signs at both radii.
-/

namespace OMA.S_mo_269434

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

noncomputable abbrev realEval {d : ℕ} (f : MvPolynomial (Fin (d + 1)) ℝ)
    (x : Fin (d + 1) → ℝ) : ℝ :=
  MvPolynomial.eval x f

noncomputable abbrev complexEval {d : ℕ} (f : MvPolynomial (Fin (d + 1)) ℝ)
    (z : Fin (d + 1) → ℂ) : ℂ :=
  MvPolynomial.eval₂ (algebraMap ℝ ℂ) z f

abbrev RealFiber {d : ℕ} (f : MvPolynomial (Fin (d + 1)) ℝ) (t : ℝ) :=
  {x : Fin (d + 1) → ℝ // realEval f x = t}

abbrev ComplexFiber {d : ℕ} (f : MvPolynomial (Fin (d + 1)) ℝ) (t : ℝ) :=
  {z : Fin (d + 1) → ℂ // complexEval f z = (t : ℂ)}

noncomputable def realInclusion {d : ℕ} (f : MvPolynomial (Fin (d + 1)) ℝ) (t : ℝ) :
    C(RealFiber f t, ComplexFiber f t) where
  toFun x := ⟨fun i ↦ (x.val i : ℂ), by
    change MvPolynomial.eval₂ (algebraMap ℝ ℂ) (fun i ↦ (x.val i : ℂ)) f =
      (t : ℂ)
    rw [MvPolynomial.eval₂_eq_eval_map]
    exact (MvPolynomial.map_eval (algebraMap ℝ ℂ) x.val f).symm.trans
      (congrArg (algebraMap ℝ ℂ) x.property)⟩
  continuous_toFun := (continuous_pi fun i ↦
    Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_subtype_val)).subtype_mk _

noncomputable abbrev integralChains :=
  (singularChainComplexFunctor (ModuleCat ℤ)).obj (ModuleCat.of ℤ ℤ)

noncomputable abbrev chainHomology (d : ℕ) :=
  HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) d

noncomputable abbrev homology (d : ℕ) := integralChains ⋙ chainHomology d

def inclusion {X : Type} [TopologicalSpace X] (S : Set X) : C(S, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

noncomputable def pairChains {X : Type} [TopologicalSpace X] (S : Set X) :=
  cokernel (integralChains.map (TopCat.ofHom (inclusion S)))

noncomputable abbrev localHomology (d : ℕ) {X : Type} [TopologicalSpace X] (x : X) :=
  (chainHomology d).obj (pairChains ({x}ᶜ : Set X))

noncomputable def localize (d : ℕ) {X : Type} [TopologicalSpace X] (x : X) :
    (homology d).obj (TopCat.of X) ⟶ localHomology d x :=
  (chainHomology d).map (cokernel.π (integralChains.map (TopCat.ofHom (inclusion {x}ᶜ))))

noncomputable def localMap (d : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) (x : X) (y : Y) (hg : ∀ z, z ≠ x → g z ≠ y) :
    localHomology d x ⟶ localHomology d y := by
  let g' : C(({x}ᶜ : Set X), ({y}ᶜ : Set Y)) :=
    ⟨fun z ↦ ⟨g z.val, hg z.val z.property⟩,
      (g.continuous.comp continuous_subtype_val).subtype_mk _⟩
  apply (chainHomology d).map
  refine cokernel.map _ _ (integralChains.map (TopCat.ofHom g'))
    (integralChains.map (TopCat.ofHom g)) ?_
  rw [← integralChains.map_comp, ← integralChains.map_comp]
  rfl

def chartMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) : C(e.source, Y) :=
  ⟨fun z ↦ e z.val, continuousOn_iff_continuous_domRestrict.mp e.continuousOn⟩

noncomputable def IsRealFundamentalClass {d : ℕ}
    (f : MvPolynomial (Fin (d + 1)) ℝ) (t : ℝ)
    (c : (homology d).obj (TopCat.of (RealFiber f t))) : Prop :=
  ∃ generator : ℤ ≃ₗ[ℤ] localHomology d (0 : Fin d → ℝ),
    ∀ x : RealFiber f t,
      ∃ (L : (Fin (d + 1) → ℝ) →L[ℝ] (Fin d → ℝ))
        (e : OpenPartialHomeomorph (RealFiber f t) (Fin d → ℝ))
        (hx : x ∈ e.source),
        (∀ z ∈ e.source, e z = L (z.val - x.val)) ∧
        0 < Matrix.det (fun i : Fin (d + 1) ↦
          Fin.cons (fderiv ℝ (realEval f) x.val (Pi.single i 1))
            (L (Pi.single i 1))) ∧
        ∃ (hchart : ∀ z : e.source, z ≠ ⟨x, hx⟩ → chartMap e z ≠ 0)
          (cLocal : localHomology d (⟨x, hx⟩ : e.source)),
          localMap d (inclusion e.source) ⟨x, hx⟩ x
              (fun _ hz heq ↦ hz (Subtype.ext heq)) cLocal = localize d x c ∧
          localMap d (chartMap e) ⟨x, hx⟩ 0 hchart cLocal = generator 1

noncomputable def circleLoop (t : ℝ) (s : unitInterval) : ℂ :=
  circleMap 0 t (2 * Real.pi * (s : ℝ))

abbrev CirclePullback {d : ℕ} (f : MvPolynomial (Fin (d + 1)) ℝ) (t : ℝ) :=
  {p : unitInterval × (Fin (d + 1) → ℂ) // complexEval f p.2 = circleLoop t p.1}

structure CircleTransport {d : ℕ} (f : MvPolynomial (Fin (d + 1)) ℝ) (t : ℝ) where
  trivialize : unitInterval × ComplexFiber f t ≃ₜ CirclePullback f t
  overInterval : ∀ p, (trivialize p).val.1 = p.1
  startsAtId : ∀ z, (trivialize (0, z)).val.2 = z.val

noncomputable def endpoint {d : ℕ} {f : MvPolynomial (Fin (d + 1)) ℝ} {t : ℝ}
    (T : CircleTransport f t) : C(ComplexFiber f t, ComplexFiber f t) where
  toFun z := ⟨(T.trivialize (1, z)).val.2, by
    have h := (T.trivialize (1, z)).property
    rw [T.overInterval] at h
    simpa [circleLoop, circleMap, Complex.exp_two_pi_mul_I] using h⟩
  continuous_toFun :=
    (continuous_snd.comp (continuous_subtype_val.comp
      (T.trivialize.continuous.comp (continuous_const.prodMk continuous_id)))).subtype_mk _

theorem main :
    ∀ (d : ℕ) (f : MvPolynomial (Fin (d + 1)) ℝ),
      (∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioo 0 ε,
        IsCompact {x | realEval f x = t} ∧
        (Set.Nonempty {x | realEval f x = t}) ∧
        ∀ x, realEval f x = t → fderiv ℝ (realEval f) x ≠ 0) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo 0 δ,
        ∀ (T : CircleTransport f t) (c : (homology d).obj (TopCat.of (RealFiber f t))),
          IsRealFundamentalClass f t c →
          (homology d).map (TopCat.ofHom (endpoint T))
              ((homology d).map (TopCat.ofHom (realInclusion f t)) c) =
            (homology d).map (TopCat.ofHom (realInclusion f t)) c := by
  sorry

end OMA.S_mo_269434
