import Mathlib

/-!
# Global sections of exceptional divisor in normalized blow-up

Source https://mathoverflow.net/questions/152100, asked by Manoj Kummini.
Credit @evnsnclr.

For a Noetherian normal local domain and an ideal I, does restriction from the base
identify the quotient by the integral closure of I with the global functions on the
exceptional Cartier divisor of the normalized blow-up?

The sentence defining X as the normalization of Proj of the Rees algebra is implemented
using the coefficient grading of the Rees algebra and normalization in the residue field
of the generic point. The sentence defining E by the invertible ideal I O_X is implemented
as base change of Spec(R/I) to X. It refers to the birational blow-up of an ideal in a
domain, so I is taken nonzero. For I = 0, Proj is empty and the asserted inclusion of
R modulo the integral closure of I into global sections already fails.

The sentence permitting hypotheses that guarantee X is of finite type over Spec(R) is
implemented by requiring this morphism to be quasi-compact and locally of finite type.
Integral dependence on I is encoded by integral dependence of r t on the Rees algebra.
The inclusion furnished by the exact sequence fixes the meaning of equality. The ring
isomorphism must agree with restriction of functions from R after the quotient map.

Not stated here: The two-dimensional primary non-pseudorational case is the stated focus
within the general equality question. The parenthetical pseudorational case is background,
and the request for references is separate from the equality.

Over F5, the line z = 0 meets x^4 - y^4 + z^4 = 0 at four points. For the
quartic cone and the ideal z times the homogeneous maximal ideal plus its cube, the
degree-two comparison on the exceptional divisor charts uses values at these four
points. On the y-chart, writing d = z/y, the two local equations of the exceptional
divisor are d³u² and t³ with t = du. The class of t² at each point has one coefficient
in F5. Enumerating the restrictions of quadratics gave 125 of 625 tuples and omitted
(1, 0, 0, 0). On the blow-up of the plane at its origin over F5, comparing quadratics
in the two exceptional-line chart coordinates u and u⁻¹ over the overlap gave exactly
the five constant sections, agreeing with the residue field.
-/

namespace OMA.S_mo_152100

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial

universe u

variable {R : Type u} [CommRing R]

def reesGrade (I : Ideal R) (n : ℕ) : AddSubgroup (reesAlgebra I) where
  carrier := {p | ∀ j, j ≠ n → (p : R[X]).coeff j = 0}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq j hj
    change (p : R[X]).coeff j + (q : R[X]).coeff j = 0
    rw [hp j hj, hq j hj, add_zero]
  neg_mem' := by
    intro p hp j hj
    change -(p : R[X]).coeff j = 0
    rw [hp j hj, neg_zero]

noncomputable def reesTerm (I : Ideal R) (n : ℕ) (a : ↥(I ^ n)) : reesGrade I n :=
  ⟨⟨monomial n a, reesAlgebra.monomial_mem.mpr a.property⟩,
    fun j hj => by simp [coeff_monomial, Ne.symm hj]⟩

noncomputable def reesDecompose (I : Ideal R) (p : reesAlgebra I) :
    DirectSum ℕ (fun n => reesGrade I n) :=
  DFinsupp.mk (p : R[X]).support (fun n =>
    reesTerm I n ⟨(p : R[X]).coeff n, p.property n⟩)

def reesDecompose_apply (I : Ideal R) (p : reesAlgebra I) (n : ℕ) :
    ((reesDecompose I p n : reesAlgebra I) : R[X]) = monomial n ((p : R[X]).coeff n) := by
  classical
  rw [reesDecompose, DFinsupp.mk_apply]
  split
  · rfl
  · simp_all

noncomputable def reesDecomposeAdd (I : Ideal R) :
    reesAlgebra I →+ DirectSum ℕ (fun n => reesGrade I n) where
  toFun := reesDecompose I
  map_zero' := by
    ext n : 1
    apply Subtype.ext
    apply Subtype.ext
    rw [reesDecompose_apply]
    simp
  map_add' p q := by
    ext n : 1
    apply Subtype.ext
    apply Subtype.ext
    change ((reesDecompose I (p + q) n : reesAlgebra I) : R[X]) =
      ((reesDecompose I p n : reesAlgebra I) : R[X]) +
      ((reesDecompose I q n : reesAlgebra I) : R[X])
    simp [reesDecompose_apply]

noncomputable instance (I : Ideal R) : GradedRing (reesGrade I) where
  one_mem := by
    intro j hj
    change (1 : R[X]).coeff j = 0
    simp [coeff_one, hj]
  mul_mem := by
    intro n m p q hp hq
    have hterm (i : ℕ) (s : reesAlgebra I) (hs : s ∈ reesGrade I i) :
        (s : R[X]) = monomial i ((s : R[X]).coeff i) := by
      ext j
      by_cases hj : j = i
      · subst j
        simp
      · rw [hs j hj, coeff_monomial, if_neg (Ne.symm hj)]
    intro j hj
    change ((p : R[X]) * (q : R[X])).coeff j = 0
    rw [hterm n p hp, hterm m q hq, monomial_mul_monomial, coeff_monomial,
      if_neg (Ne.symm hj)]
  decompose' := reesDecomposeAdd I
  left_inv p := by
    classical
    apply Subtype.ext
    change (reesAlgebra I).val (DirectSum.coeAddMonoidHom (reesGrade I)
      (reesDecompose I p)) = _
    have h : reesDecompose I p = ∑ n ∈ (p : R[X]).support,
        DirectSum.of (fun j => reesGrade I j) n (reesDecompose I p n) := by
      ext n : 1
      rw [DFinsupp.finsetSum_apply]
      by_cases hn : n ∈ (p : R[X]).support
      · rw [Finset.sum_eq_single_of_mem n hn]
        · simp
        · intro j hj hne
          exact DirectSum.of_eq_of_ne _ _ _ (fun he => hne he.symm)
      · have hz : (p : R[X]).coeff n = 0 := by simpa using hn
        rw [Finset.sum_eq_zero]
        · apply Subtype.ext
          apply Subtype.ext
          simp [reesDecompose_apply, hz]
        · intro j hj
          exact DirectSum.of_eq_of_ne j n _ (by rintro rfl; exact hn hj)
    conv_lhs => rw [h]
    rw [map_sum, map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    exact (Finset.sum_congr rfl (fun n _ => reesDecompose_apply I p n)).trans
      (p : R[X]).as_sum_support.symm
  right_inv d := by
    classical
    induction d using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | of n a =>
      rw [DirectSum.coeAddMonoidHom_of]
      ext j : 1
      apply Subtype.ext
      apply Subtype.ext
      change ((reesDecompose I (a : reesAlgebra I) j : reesAlgebra I) : R[X]) = _
      rw [reesDecompose_apply]
      by_cases hj : j = n
      · subst j
        rw [DirectSum.of_eq_same]
        ext k
        by_cases hk : k = n
        · subst k
          simp
        · rw [a.property k hk, coeff_monomial, if_neg (Ne.symm hk)]
      · rw [DirectSum.of_eq_of_ne _ _ _ hj, a.property j hj, monomial_zero_right]
        rfl

noncomputable abbrev blowup (I : Ideal R) : Scheme :=
  Proj (reesGrade I)

noncomputable def reesConstants (I : Ideal R) : R →+* reesGrade I 0 :=
  (algebraMap R (reesAlgebra I)).codRestrict (SetLike.GradeZero.subring (reesGrade I))
    fun r j hj => by
      change (C r).coeff j = 0
      simp [coeff_C, hj]

noncomputable def blowupToSpec (I : Ideal R) : blowup I ⟶ Spec (.of R) :=
  Proj.toSpecZero (reesGrade I) ≫ Spec.map (CommRingCat.ofHom (reesConstants I))

noncomputable def reesGenericPoint [IsDomain R] (I : Ideal R) (hI : I ≠ ⊥) :
    ProjectiveSpectrum (reesGrade I) where
  asHomogeneousIdeal := ⊥
  isPrime := Ideal.isPrime_bot
  not_irrelevant_le := by
    intro h
    obtain ⟨a, ha, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    let b : reesGrade I 1 := reesTerm I 1 ⟨a, by simpa using ha⟩
    have hb := h (HomogeneousIdeal.mem_irrelevant_of_mem (reesGrade I) (by decide : 0 < 1)
      b.property)
    change (b : reesAlgebra I) ∈ (⊥ : HomogeneousIdeal (reesGrade I)).toIdeal at hb
    rw [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at hb
    have hc := congrArg (fun f : reesAlgebra I => (f : R[X]).coeff 1) hb
    exact hne (by simpa [b, reesTerm] using hc)

noncomputable def genericPointMap [IsDomain R] (I : Ideal R) (hI : I ≠ ⊥) :
    Spec ((blowup I).residueField (reesGenericPoint I hI)) ⟶ blowup I :=
  (blowup I).fromSpecResidueField (reesGenericPoint I hI)

instance [IsDomain R] (I : Ideal R) (hI : I ≠ ⊥) :
    QuasiCompact (genericPointMap I hI) := by
  constructor
  intro _ _ _
  have samePoint (Y : Scheme.{u}) (y : Y) (a b : Spec (Y.residueField y)) : a = b := by
    let uniqueSpec : Unique (Spec (Y.residueField y)) := inferInstance
    exact (uniqueSpec.uniq a).trans (uniqueSpec.uniq b).symm
  exact Set.Subsingleton.isCompact (fun a _ b _ =>
    samePoint (blowup I) (reesGenericPoint I hI) a b)

instance [IsDomain R] (I : Ideal R) (hI : I ≠ ⊥) :
    QuasiSeparated (genericPointMap I hI) := by
  unfold genericPointMap
  infer_instance

noncomputable def normalizedBlowupMap [IsDomain R] (I : Ideal R) (hI : I ≠ ⊥) :
    (genericPointMap I hI).normalization ⟶ Spec (.of R) :=
  (genericPointMap I hI).fromNormalization ≫ blowupToSpec I

noncomputable abbrev exceptionalDivisor {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
    (I : Ideal R) : Scheme :=
  pullback f (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))

noncomputable def divisorToSpec {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) (I : Ideal R) :
    exceptionalDivisor f I ⟶ Spec (.of R) :=
  pullback.fst f (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) ≫ f

noncomputable def restrictToDivisor {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) (I : Ideal R) :
    R →+* Γ(exceptionalDivisor f I, ⊤) :=
  (divisorToSpec f I).appTop.hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom

noncomputable def idealIntegralClosure (I : Ideal R) : Ideal R :=
  letI : Algebra (reesAlgebra I) R[X] := (reesAlgebra I).val.toRingHom.toAlgebra
  Ideal.span {r | _root_.IsIntegral (reesAlgebra I) (monomial 1 r)}

theorem main :
    ∀ [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R] [IsLocalRing R]
      (I : Ideal R) (hI : I ≠ ⊥),
    QuasiCompact (normalizedBlowupMap I hI) → LocallyOfFiniteType (normalizedBlowupMap I hI) →
    ∃ e : (R ⧸ idealIntegralClosure I) ≃+*
        Γ(exceptionalDivisor (normalizedBlowupMap I hI) I, ⊤),
      e.toRingHom.comp (Ideal.Quotient.mk (idealIntegralClosure I)) =
        restrictToDivisor (normalizedBlowupMap I hI) I := by
  sorry

end OMA.S_mo_152100
