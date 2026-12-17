import OMAStatements.S_mo_303921
import Mathlib

open OMA.S_mo_303921

namespace OMA.Aux_mo303921
open Polynomial

theorem part1 : displayHasse (X : P) = (1 - X) * scale X := by
  have h2 : (2 : P) = 0 := CharP.cast_eq_zero P 2
  unfold displayHasse cubic scale
  linear_combination (X^7+X^5+X^4+X^2+X : P) * h2

theorem part2 : denominator.eval 1 ≠ 0 ∧ (displayHasse (X : P)).eval 1 = 0 ∧
      (derivative (displayHasse (X : P))).eval 1 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [denominator, disc, scale]; decide
  · simp [displayHasse, cubic]; decide
  · simp [displayHasse, cubic, derivative_mul, derivative_pow]; decide

theorem evalₐ_factor {A : Type} [CommRing A] (I : Ideal A) {m n : ℕ} (hle : m ≤ n)
    (x : AdicCompletion I A) :
    Ideal.Quotient.factorPow I hle (AdicCompletion.evalₐ I n x) = AdicCompletion.evalₐ I m x := by
  induction x using AdicCompletion.induction_on with | _ s
  have h := (s.2 hle)
  rw [SModEq.sub_mem] at h
  simp only [smul_eq_mul, Ideal.mul_top] at h
  simp only [AdicCompletion.evalₐ_mk]
  rw [Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk, Ideal.Quotient.eq]
  have := neg_mem h
  simpa using this

theorem atTwo_factor {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {m n : ℕ} (hle : m ≤ n)
    (y : A ⧸ (twoIdeal A)^n) :
    Ideal.Quotient.factorPow (twoIdeal B) hle (atTwoStage f n y) =
      atTwoStage f m (Ideal.Quotient.factorPow (twoIdeal A) hle y) := by
  induction y using Quotient.inductionOn' with | _ a
  rfl

theorem liftF_compat {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow (twoIdeal IntegralChart) hle).comp
        (completedStage integralCoordinate n) =
      completedStage integralCoordinate m := by
  ext x
  simp only [completedStage, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [atTwo_factor, evalₐ_factor]

noncomputable def liftF :
    AdicCompletion (twoIdeal IntegralPolynomial) IntegralPolynomial →+*
      AdicCompletion (twoIdeal IntegralChart) IntegralChart :=
  AdicCompletion.liftRingHom (twoIdeal IntegralChart)
    (fun n => completedStage integralCoordinate n) liftF_compat

theorem liftF_spec (n : ℕ) (x) :
    AdicCompletion.evalₐ (twoIdeal IntegralChart) n (liftF x) =
      completedStage integralCoordinate n x :=
  AdicCompletion.evalₐ_liftRingHom _ _ liftF_compat _ _


theorem key {R S C D : Type} [CommRing R] [CommRing S] [CommRing C] [CommRing D] [Algebra R S]
    [Algebra.FormallyUnramified R S] (F : C →+* D) (hF : IsNilpotent (RingHom.ker F))
    (ψ0 ψ1 : S →+* C) (h : ∀ r, ψ0 (algebraMap R S r) = ψ1 (algebraMap R S r))
    (h' : ∀ s, F (ψ0 s) = F (ψ1 s)) : ψ0 = ψ1 := by
  letI : Algebra R C := (ψ0.comp (algebraMap R S)).toAlgebra
  let g0 : S →ₐ[R] C := { ψ0 with commutes' := fun r => rfl }
  let g1 : S →ₐ[R] C := { ψ1 with commutes' := fun r => (h r).symm }
  have := Algebra.FormallyUnramified.ext' F hF g0 g1 h'
  ext s
  exact AlgHom.congr_fun this s

theorem isUnit_add_sq {R : Type*} [CommRing R] {a m : R} (ha : IsUnit a) (hm : m ^ 2 = 0) :
    IsUnit (a + m) := by
  obtain ⟨u, rfl⟩ := ha
  exact IsUnit.of_mul_eq_one ((↑u⁻¹ : R) - (↑u⁻¹ : R) ^ 2 * m)
    (by linear_combination (1 - (↑u⁻¹ : R) * m) * u.mul_inv - (↑u⁻¹ : R) ^ 2 * hm)

noncomputable abbrev cc : (ZMod 2)[X] := X ^ 3 + X + 1
abbrev Q := AdjoinRoot cc
abbrev Cc := DualNumber Q

noncomputable def rt : Q := AdjoinRoot.root cc
noncomputable def ρ : Cc := algebraMap Q Cc rt

theorem hρ : ρ ^ 3 + ρ + 1 = 0 := by
  have h : rt ^ 3 + rt + 1 = 0 := by
    have := AdjoinRoot.eval₂_root cc
    simpa [cc, rt] using this
  have : algebraMap Q Cc (rt ^ 3 + rt + 1) = 0 := by rw [h, map_zero]
  simpa [ρ, map_add, map_pow] using this

theorem h2 : (2 : Cc) = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  calc (2 : Cc) = algebraMap (ZMod 2) Cc 2 := (map_ofNat _ 2).symm
    _ = 0 := by rw [h, map_zero]

theorem heps : (DualNumber.eps : Cc) ^ 2 = 0 := DualNumber.eps_pow_two

noncomputable def gHom (t : Cc) : ℤ[X] →+* Cc := eval₂RingHom (Int.castRingHom Cc) t

theorem unit0 : IsUnit (gHom ρ integralDenominator) := by
  have e1 : ρ * (ρ^2+1) = 1 := by linear_combination hρ - h2
  have e2 : (ρ^2 - 11*ρ - 1) * ρ^2 = 1 := by
    linear_combination (ρ-11)*hρ + (-ρ^2+5*ρ+5)*h2
  have e3 : (ρ^6+ρ^5+ρ^4+ρ^3+1) * ρ^3 = 1 := by
    linear_combination (3+ρ-ρ^2-ρ^3+ρ^5+ρ^6)*hρ + (-2-2*ρ)*h2
  have : gHom ρ integralDenominator =
      ρ^5 * (ρ^2 - 11*ρ - 1) * (ρ^6+ρ^5+ρ^4+ρ^3+1) := by
    simp [gHom, integralDenominator, disc, scale]
  rw [this]
  exact (((IsUnit.of_mul_eq_one _ e1).pow 5).mul (IsUnit.of_mul_eq_one _ e2)).mul
    (IsUnit.of_mul_eq_one _ e3)

theorem unit1 : IsUnit (gHom (ρ + DualNumber.eps) integralDenominator) := by
  have hq := unit0
  simp only [gHom, coe_eval₂RingHom] at hq ⊢
  rw [← eval_map] at hq ⊢
  rw [eval_add_of_sq_eq_zero _ _ _ heps]
  refine isUnit_add_sq hq ?_
  rw [mul_pow, heps, mul_zero]

noncomputable def phi (t : Cc) (hu : IsUnit (gHom t integralDenominator)) :
    IntegralChart →+* Cc :=
  IsLocalization.Away.lift integralDenominator hu

theorem phi_alg (t : Cc) (hu : IsUnit (gHom t integralDenominator)) (a : IntegralPolynomial) :
    phi t hu (algebraMap IntegralPolynomial IntegralChart a) = gHom t a :=
  IsLocalization.Away.lift_eq _ _ _

noncomputable def psi (t : Cc) (hu : IsUnit (gHom t integralDenominator)) :
    AdicCompletion (twoIdeal IntegralChart) IntegralChart →+* Cc :=
  (Ideal.Quotient.lift ((twoIdeal IntegralChart) ^ 1) (phi t hu) (by
    intro a ha
    rw [pow_one, twoIdeal, Ideal.mem_span_singleton'] at ha
    obtain ⟨k, rfl⟩ := ha
    rw [map_mul, map_ofNat, h2, mul_zero])).comp (AdicCompletion.evalₐ (twoIdeal IntegralChart) 1).toRingHom

theorem psi_of_mk (t : Cc) (hu : IsUnit (gHom t integralDenominator))
    (s : AdicCompletion (twoIdeal IntegralChart) IntegralChart) (b : IntegralChart)
    (hb : AdicCompletion.evalₐ (twoIdeal IntegralChart) 1 s = Ideal.Quotient.mk _ b) :
    psi t hu s = phi t hu b := by
  simp [psi, hb]

theorem gH (t : Cc) : gHom t (displayHasse (X : ℤ[X])) = 1 + t * (t ^ 3 + t + 1) ^ 2 := by
  simp [gHom, displayHasse, cubic, eval₂_pow, eval₂_add]

theorem gH_eq : gHom ρ (displayHasse (X : ℤ[X])) =
    gHom (ρ + DualNumber.eps) (displayHasse (X : ℤ[X])) := by
  have hc1 : (ρ + DualNumber.eps) ^ 3 + (ρ + DualNumber.eps) + 1
      = DualNumber.eps * (3 * ρ ^ 2 + 1) := by
    linear_combination hρ + (3 * ρ + DualNumber.eps) * heps
  rw [gH, gH, hc1, hρ]
  linear_combination (-((ρ + DualNumber.eps) * (3 * ρ ^ 2 + 1) ^ 2)) * heps

theorem comp_eq (t0 t1 : Cc) (h : gHom t0 (displayHasse (X : ℤ[X])) =
    gHom t1 (displayHasse (X : ℤ[X]))) (p : ℤ[X]) :
    gHom t0 (eval₂ C (displayHasse (X : ℤ[X])) p) = gHom t1 (eval₂ C (displayHasse (X : ℤ[X])) p) := by
  have : (gHom t0).comp (eval₂RingHom C (displayHasse (X : ℤ[X]))) =
      (gHom t1).comp (eval₂RingHom C (displayHasse (X : ℤ[X]))) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [gHom]
    · simpa using h
  exact congrArg (fun F => F p) this


theorem fst_phi (b : IntegralChart) :
    TrivSqZeroExt.fst (phi ρ unit0 b) =
      TrivSqZeroExt.fst (phi (ρ + DualNumber.eps) unit1 b) := by
  have : (TrivSqZeroExt.fstHom Q Q Q : Cc →+* Q).comp (phi ρ unit0) =
      (TrivSqZeroExt.fstHom Q Q Q : Cc →+* Q).comp (phi (ρ + DualNumber.eps) unit1) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers integralDenominator)
    apply Polynomial.ringHom_ext
    · intro a
      simp [phi_alg, gHom]
    · simp [phi_alg, gHom, ρ]
      rfl
  exact congrArg (fun F => F b) this

theorem agree (f : AdicCompletion (twoIdeal IntegralPolynomial) IntegralPolynomial →+*
      AdicCompletion (twoIdeal IntegralChart) IntegralChart)
    (hf : ∀ n x, AdicCompletion.evalₐ (twoIdeal IntegralChart) n (f x) =
      completedStage integralCoordinate n x) (x) :
    psi ρ unit0 (f x) = psi (ρ + DualNumber.eps) unit1 (f x) := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ (twoIdeal IntegralPolynomial) 1 x)
  have hb : AdicCompletion.evalₐ (twoIdeal IntegralChart) 1 (f x) =
      Ideal.Quotient.mk _ (integralCoordinate p) := by
    rw [hf]
    simp only [completedStage, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← hp]
    simp [atTwoStage]
  rw [psi_of_mk _ _ _ _ hb, psi_of_mk _ _ _ _ hb]
  have : integralCoordinate p = algebraMap IntegralPolynomial IntegralChart
      (eval₂ C (displayHasse (X : ℤ[X])) p) := rfl
  rw [this, phi_alg, phi_alg]
  exact comp_eq _ _ gH_eq p

theorem not_unram (f : AdicCompletion (twoIdeal IntegralPolynomial) IntegralPolynomial →+*
      AdicCompletion (twoIdeal IntegralChart) IntegralChart)
    (hf : ∀ n x, AdicCompletion.evalₐ (twoIdeal IntegralChart) n (f x) =
      completedStage integralCoordinate n x) :
    ¬ f.range.subtype.FormallyUnramified := by
  intro h
  unfold RingHom.FormallyUnramified at h
  letI := f.range.subtype.toAlgebra
  haveI : Algebra.FormallyUnramified f.range
      (AdicCompletion (twoIdeal IntegralChart) IntegralChart) := h
  have hker : IsNilpotent (RingHom.ker (TrivSqZeroExt.fstHom Q Q Q : Cc →+* Q)) :=
    ⟨2, TrivSqZeroExt.kerIdeal_sq Q Q⟩
  have hψ := key (R := f.range) (TrivSqZeroExt.fstHom Q Q Q : Cc →+* Q) hker
    (psi ρ unit0) (psi (ρ + DualNumber.eps) unit1) (by
      intro r
      obtain ⟨x, hx⟩ := r.2
      have : algebraMap f.range (AdicCompletion (twoIdeal IntegralChart) IntegralChart) r
          = f x := hx.symm
      rw [this]
      exact agree f hf x) (by
      intro s
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective
        (AdicCompletion.evalₐ (twoIdeal IntegralChart) 1 s)
      rw [psi_of_mk _ _ _ _ hb.symm, psi_of_mk _ _ _ _ hb.symm]
      exact fst_phi b)
  have hz := congrArg (fun F => F (AdicCompletion.of (twoIdeal IntegralChart) IntegralChart
    (algebraMap IntegralPolynomial IntegralChart X))) hψ
  have hb : AdicCompletion.evalₐ (twoIdeal IntegralChart) 1
      (AdicCompletion.of (twoIdeal IntegralChart) IntegralChart
        (algebraMap IntegralPolynomial IntegralChart X)) =
      Ideal.Quotient.mk _ (algebraMap IntegralPolynomial IntegralChart X) := by simp
  rw [psi_of_mk _ _ _ _ hb, psi_of_mk _ _ _ _ hb, phi_alg, phi_alg] at hz
  simp only [gHom, coe_eval₂RingHom, eval₂_X] at hz
  have h0 : (DualNumber.eps : Cc) = 0 := by
    have := congrArg (fun y => y - ρ) hz
    simpa using this.symm
  haveI : Nontrivial Q := AdjoinRoot.nontrivial cc (by
    have h3 : cc.degree = 3 := by
      simp only [cc]
      compute_degree!
    rw [h3]
    norm_num)
  have := congrArg TrivSqZeroExt.snd h0
  simp at this

end OMA.Aux_mo303921

theorem OMA.solution : type_of% @OMA.S_mo_303921.main :=
  ⟨OMA.Aux_mo303921.part1,
    ⟨OMA.Aux_mo303921.liftF, OMA.Aux_mo303921.liftF_spec,
      OMA.Aux_mo303921.not_unram _ OMA.Aux_mo303921.liftF_spec⟩,
    OMA.Aux_mo303921.part2⟩
