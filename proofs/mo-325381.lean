import OMAStatements.S_mo_325381

open OMA.S_mo_325381

namespace OMA.P_mo_325381

universe u w

section Local

variable {R M : Type*} [CommRing R] [Algebra ℂ R]
  [AddCommGroup M] [Module R M] [Module ℂ M] [IsScalarTower ℂ R M]

lemma logDerivative_mul (d : Derivation ℂ R M) (g h : Rˣ) :
    logDerivative d (g * h) = logDerivative d g + logDerivative d h := by
  have hg : (↑((g * h)⁻¹) : R) * (h : R) = (↑g⁻¹ : R) := by
    rw [← Units.val_mul, mul_inv_rev, mul_comm (h⁻¹ : Rˣ) (g⁻¹ : Rˣ), mul_assoc, inv_mul_cancel, mul_one]
  have hh : (↑((g * h)⁻¹) : R) * (g : R) = (↑h⁻¹ : R) := by
    rw [← Units.val_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  simp only [logDerivative, Units.val_mul, d.leibniz, smul_add, smul_smul]
  rw [hh, hg, add_comm]

lemma operatorTransport_eq (d : Derivation ℂ R M) (g : Rˣ) (a : M) (f : R) :
    operatorTransport d g a f = d f + f • (a - logDerivative d g) := by
  have h : (g : R) • d ((↑g⁻¹ : R) * f) + f • logDerivative d g = d f := by
    rw [logDerivative, smul_smul, mul_comm f, ← d.leibniz, Units.mul_inv_cancel_left]
  unfold operatorTransport
  rw [smul_add, smul_smul, Units.mul_inv_cancel_left, smul_sub]
  rw [← h]
  abel

lemma frameTransport_eq (d : Derivation ℂ R M) (g t : Rˣ) (a : M) :
    frameTransport d g t a = logDerivative d g + a := by
  have ht : (↑((g * t)⁻¹) : R) * (t : R) = (↑g⁻¹ : R) := by
    rw [← Units.val_mul, mul_inv_rev, mul_comm (t⁻¹ : Rˣ) (g⁻¹ : Rˣ), mul_assoc, inv_mul_cancel, mul_one]
  change (↑((g * t)⁻¹) : R) • ((t : R) • d g + (↑(g * t) : R) • a) = _
  rw [smul_add, smul_smul, smul_smul, ht, Units.inv_mul, one_smul]
  rfl

end Local

lemma omegaRestriction_log {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] (f : R →ₐ[ℂ] S) (g : Rˣ) :
    omegaRestriction f (logDerivative (KaehlerDifferential.D ℂ R) g) =
      logDerivative (KaehlerDifferential.D ℂ S) (Units.map f.toRingHom.toMonoidHom g) := by
  letI : Algebra R S := f.toRingHom.toAlgebra
  letI : IsScalarTower ℂ R S := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  change KaehlerDifferential.map ℂ ℂ R S ((↑g⁻¹ : R) • KaehlerDifferential.D ℂ R g) = _
  rw [map_smul, KaehlerDifferential.map_D, ← IsScalarTower.algebraMap_smul S]
  rfl

variable {I : Type u} {A : IntersectionAlgebras.{u,w} I}

lemma lineForm_closed (g : LineTransitions A) : closed (forms A) (lineForm g) := by
  intro i j k
  change omegaRestriction (A.restrict (pairFirst i j k)) (lineForm g i j) +
      omegaRestriction (A.restrict (pairLast i j k)) (lineForm g j k) =
    omegaRestriction (A.restrict (pairMiddle i j k)) (lineForm g i k)
  simp only [lineForm, omegaRestriction_log, ← logDerivative_mul, g.cocycle]

lemma cup_eq_log (g : LineTransitions A) (v : VectorField A) (i j : I) :
    cup g v i j = logDerivative (v.on (pair i j)) (g.unit i j) := by
  simp [cup, lineForm, logDerivative, Derivation.liftKaehlerDifferential_apply]

lemma restrict_log (v : VectorField A) {U V : Set I} (h : U ⊆ V) (g : (A.ring U)ˣ) :
    A.restrict h (logDerivative (v.on U) g) =
      logDerivative (v.on V) (Units.map (A.restrict h).toRingHom.toMonoidHom g) := by
  change A.restrict h ((↑g⁻¹ : A.ring U) * v.on U g) =
    A.restrict h (↑g⁻¹ : A.ring U) * v.on V (A.restrict h g)
  rw [map_mul, v.compatible h]

lemma cup_closed (g : LineTransitions A) (v : VectorField A) :
    closed (functions A) (cup g v) := by
  intro i j k
  change A.restrict (pairFirst i j k) (cup g v i j) +
      A.restrict (pairLast i j k) (cup g v j k) =
    A.restrict (pairMiddle i j k) (cup g v i k)
  simp only [cup_eq_log, restrict_log, ← logDerivative_mul, g.cocycle]

lemma coboundary_closed (a : Cochain0 (functions A)) :
    closed (functions A) (coboundary (functions A) a) := by
  intro i j k
  change A.restrict (pairFirst i j k) (A.restrict (singleRight i j) (a j) -
      A.restrict (singleLeft i j) (a i)) +
    A.restrict (pairLast i j k) (A.restrict (singleRight j k) (a k) -
      A.restrict (singleLeft j k) (a j)) =
    A.restrict (pairMiddle i j k) (A.restrict (singleRight i k) (a k) -
      A.restrict (singleLeft i k) (a i))
  simp only [map_sub, A.restrict_trans]
  abel

lemma closed_neg (F : Coefficients.{u,w} I) {c : Cochain1 F} (h : closed F c) :
    closed F (-c) := by
  intro i j k
  simpa only [Pi.neg_apply, map_neg, neg_add] using congrArg Neg.neg (h i j k)

lemma closed_add (F : Coefficients.{u,w} I) {c e : Cochain1 F}
    (hc : closed F c) (he : closed F e) : closed F (c + e) := by
  intro i j k
  simp only [Pi.add_apply, map_add]
  rw [← hc i j k, ← he i j k]
  abel

lemma delta_eq (g : LineTransitions A) (v : VectorField A) (a : Cochain0 (functions A)) :
    operatorDelta g v a = -cup g v + coboundary (functions A) a := by
  funext i j
  change operatorTransport (v.on (pair i j)) (g.unit i j)
      (A.restrict (singleRight i j) (a j)) 1 -
      (v.on (pair i j) 1 + A.restrict (singleLeft i j) (a i)) =
    -cup g v i j + (A.restrict (singleRight i j) (a j) - A.restrict (singleLeft i j) (a i))
  rw [operatorTransport_eq, one_smul, cup_eq_log]
  abel

end OMA.P_mo_325381

open OMA.P_mo_325381 in
theorem OMA.solution : type_of% @OMA.S_mo_325381.main := by
  intro I A g
  refine ⟨lineForm_closed g, ?_, ?_, ?_, ?_⟩
  · funext i j
    simp only [frameForm, lineForm, frameTransport_eq, add_zero]
  · funext i j
    simp only [jetForm, lineForm, Pi.neg_apply, operatorTransport_eq, one_smul,
      zero_sub, Derivation.map_one_eq_zero, zero_add, sub_zero]
  · intro i j d a f
    rw [operatorTransport_eq, frameTransport_eq]
    simp only [sub_eq_add_neg, mul_add, smul_eq_mul, mul_neg, neg_add]
    abel
  · intro v a
    have hc := closed_neg (functions A) (cup_closed g v)
    have he := delta_eq g v a
    have hd : closed (functions A) (operatorDelta g v a) :=
      he.symm ▸ closed_add (functions A) hc (coboundary_closed a)
    refine ⟨hc, hd, he, ?_⟩
    apply Eq.symm
    apply Quot.sound
    exact ⟨a, fun i j => congrFun (congrFun he i) j⟩
