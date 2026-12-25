import OMAStatements.S_mo_128749
import Mathlib

namespace Mo128749Disproof

open scoped BigOperators Matrix
open MvPolynomial OMA.S_mo_128749

/-! ### Section 1: Algebraic local-surjectivity theorem via etale morphisms -/

section EtaleImage

/-- Any `ℂ`-derivation `MvPolynomial Var ℂ → ℂ` for the `eval x`-module structure is given by
partial derivatives at `x`. -/
private lemma derivation_mvPolynomial_eval {Var : Type} [Fintype Var] [DecidableEq Var]
    (x : Var → ℂ) (f : MvPolynomial Var ℂ) (d : MvPolynomial Var ℂ → ℂ)
    (hC : ∀ c : ℂ, d (MvPolynomial.C c) = 0)
    (hadd : ∀ p q, d (p + q) = d p + d q)
    (hmul : ∀ p q, d (p * q) = MvPolynomial.eval x p * d q + MvPolynomial.eval x q * d p) :
    d f = ∑ v : Var, MvPolynomial.eval x (MvPolynomial.pderiv v f) * d (MvPolynomial.X v) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [hC]
    exact (Finset.sum_eq_zero fun v _ => by simp).symm
  | add p q hp hq =>
    rw [hadd, hp, hq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by simp [map_add, add_mul]
  | mul_X p i hp =>
    rw [hmul p (MvPolynomial.X i), hp]
    have hsplit : ∀ v : Var,
        MvPolynomial.eval x (MvPolynomial.pderiv v (p * MvPolynomial.X i)) *
            d (MvPolynomial.X v) =
          MvPolynomial.eval x (MvPolynomial.X i) *
            (MvPolynomial.eval x (MvPolynomial.pderiv v p) * d (MvPolynomial.X v)) +
          (if i = v then MvPolynomial.eval x p * d (MvPolynomial.X v) else 0) := by
      intro v
      rw [Derivation.leibniz, MvPolynomial.pderiv_X]
      simp only [smul_eq_mul, map_add, map_mul, Pi.single_apply]
      by_cases hiv : i = v
      · subst hiv; simp; ring
      · simp [hiv]; ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring

/-- A localized polynomial ring `B = Localization.Away Δ'` is standard etale over `MvPolynomial Θ ℂ`
acting via rational functions `Num t / Δ` whenever `Δ` and the Jacobian numerator determinant both
divide `Δ'`. -/
private lemma etale_of_rational_jacobian {Θ : Type} [Fintype Θ] [DecidableEq Θ]
    (Num : Θ → MvPolynomial Θ ℂ) (Δ Δ' : MvPolynomial Θ ℂ)
    (hΔ_dvd : Δ ∣ Δ')
    (hJ_dvd : (Matrix.of fun t s : Θ =>
      MvPolynomial.pderiv s Δ * Num t - Δ * MvPolynomial.pderiv s (Num t)).det ∣ Δ')
    (gB : MvPolynomial Θ ℂ →ₐ[ℂ] Localization.Away Δ')
    (hgB : ∀ t : Θ,
      gB (MvPolynomial.X t) * algebraMap (MvPolynomial Θ ℂ) (Localization.Away Δ') Δ =
        algebraMap (MvPolynomial Θ ℂ) (Localization.Away Δ') (Num t)) :
    @Algebra.Etale (MvPolynomial Θ ℂ) (Localization.Away Δ') _ _ gB.toRingHom.toAlgebra := by
  let R0 : Type := MvPolynomial Θ ℂ
  let B : Type := Localization.Away Δ'
  let Jnum : Matrix Θ Θ R0 := Matrix.of fun t s =>
    MvPolynomial.pderiv s Δ * Num t - Δ * MvPolynomial.pderiv s (Num t)
  let baseAlg : Algebra R0 B := inferInstance
  let bmap : R0 →+* B := @algebraMap R0 B _ _ baseAlg
  have hΔ'unit : IsUnit (bmap Δ') :=
    IsLocalization.Away.algebraMap_isUnit Δ'
  have hΔunit : IsUnit (bmap Δ) := by
    rcases hΔ_dvd with ⟨u, rfl⟩
    exact isUnit_of_mul_isUnit_left (by simpa [map_mul] using hΔ'unit)
  have hJunit : IsUnit (bmap Jnum.det) := by
    rcases hJ_dvd with ⟨u, hu⟩
    have : IsUnit (bmap (Jnum.det * u)) := hu ▸ hΔ'unit
    exact isUnit_of_mul_isUnit_left (by simpa [map_mul] using this)
  have hgB' : ∀ t : Θ, gB (MvPolynomial.X t) * bmap Δ = bmap (Num t) := hgB
  have hgB_eq : ∀ t : Θ, gB (MvPolynomial.X t) = bmap (Num t) * (↑hΔunit.unit⁻¹ : B) := by
    intro t
    apply hΔunit.mul_right_cancel
    rw [mul_assoc, IsUnit.val_inv_mul, mul_one]
    exact hgB t
  let invΔ' : B := IsLocalization.Away.invSelf (S := B) Δ'
  have hmul_invΔ' : bmap Δ' * invΔ' = 1 := IsLocalization.Away.mul_invSelf Δ'
  have hmk_surj : ∀ x : B, ∃ (p : R0) (k : ℕ), x * bmap Δ' ^ k = bmap p := fun x => by
    obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.surj (Submonoid.powers Δ') x
    obtain ⟨k, hk⟩ := s.2
    have hk' : Δ' ^ k = s.1 := hk
    exact ⟨p, k, by rw [← map_pow, hk']; exact hps⟩
  have hlift_B : ∀ {S : Type} [CommRing S] (f : R0 →+* S), IsUnit (f Δ') →
      ∃ F : B →+* S, ∀ p : R0, F (bmap p) = f p := fun {S} _ f hf => by
    let _ : Algebra R0 S := f.toAlgebra
    exact ⟨IsLocalization.Away.lift Δ' hf, fun p => IsLocalization.Away.lift_eq Δ' hf p⟩
  let _ : Algebra R0 B := gB.toRingHom.toAlgebra
  have halg : ∀ p : R0, algebraMap R0 B p = gB p := fun _ => rfl
  let liftY : R0 →+* MvPolynomial (Θ ⊕ Unit) R0 :=
    (MvPolynomial.rename (Sum.inl : Θ → Θ ⊕ Unit)).toRingHom.comp
      (MvPolynomial.map (MvPolynomial.C : ℂ →+* R0))
  have hliftY_X : ∀ s : Θ, liftY (MvPolynomial.X s) = MvPolynomial.X (Sum.inl s) := fun s => by
    change MvPolynomial.rename Sum.inl (MvPolynomial.map MvPolynomial.C (MvPolynomial.X s)) = _
    rw [MvPolynomial.map_X, MvPolynomial.rename_X]
  have hliftY_C : ∀ c : ℂ, liftY (MvPolynomial.C c) = MvPolynomial.C (MvPolynomial.C c) :=
    fun c => by
      change MvPolynomial.rename Sum.inl (MvPolynomial.map MvPolynomial.C (MvPolynomial.C c)) = _
      rw [MvPolynomial.map_C, MvPolynomial.rename_C]
  let rel : Θ ⊕ Unit → MvPolynomial (Θ ⊕ Unit) R0
    | Sum.inl t => liftY Δ * MvPolynomial.C (MvPolynomial.X t) - liftY (Num t)
    | Sum.inr () => liftY Δ' * MvPolynomial.X (Sum.inr ()) - 1
  let Irel : Ideal (MvPolynomial (Θ ⊕ Unit) R0) := Ideal.span (Set.range rel)
  let Q : Type := MvPolynomial (Θ ⊕ Unit) R0 ⧸ Irel
  let valB : Θ ⊕ Unit → B
    | Sum.inl s => bmap (MvPolynomial.X s)
    | Sum.inr () => invΔ'
  let toB_poly : MvPolynomial (Θ ⊕ Unit) R0 →ₐ[R0] B := MvPolynomial.aeval valB
  have htoB_liftY : ∀ p : R0, toB_poly (liftY p) = bmap p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [hliftY_C, MvPolynomial.aeval_C, halg]
      exact gB.commutes c
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p s hp =>
      rw [map_mul, map_mul, hp, hliftY_X, MvPolynomial.aeval_X]
      exact (map_mul bmap p (MvPolynomial.X s)).symm
  have hrel_zero : ∀ i : Θ ⊕ Unit, toB_poly (rel i) = 0 := by
    rintro (t | ⟨⟩)
    · change toB_poly (liftY Δ * MvPolynomial.C (MvPolynomial.X t) - liftY (Num t)) = 0
      rw [map_sub, map_mul, htoB_liftY, htoB_liftY, MvPolynomial.aeval_C, halg, hgB_eq,
        ← mul_assoc, mul_comm (bmap Δ), mul_assoc, IsUnit.mul_val_inv, mul_one, sub_self]
    · change toB_poly (liftY Δ' * MvPolynomial.X (Sum.inr ()) - 1) = 0
      rw [map_sub, map_mul, map_one, htoB_liftY, MvPolynomial.aeval_X]
      exact sub_eq_zero.mpr hmul_invΔ'
  let toB : Q →ₐ[R0] B := Ideal.Quotient.liftₐ Irel toB_poly (fun x hx => by
    refine Submodule.span_induction ?_ (map_zero _)
      (fun _ _ _ _ ha hb => by rw [map_add, ha, hb, add_zero])
      (fun a _ _ hb => by rw [smul_eq_mul, map_mul, hb, mul_zero]) hx
    rintro _ ⟨i, rfl⟩
    exact hrel_zero i)
  let mkQ : MvPolynomial (Θ ⊕ Unit) R0 →+* Q := Ideal.Quotient.mk Irel
  let yHom : R0 →+* Q := mkQ.comp liftY
  have hyΔ' : yHom Δ' * mkQ (MvPolynomial.X (Sum.inr ())) = 1 :=
    sub_eq_zero.mp (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨Sum.inr (), rfl⟩))
  have hyΔ'_unit : IsUnit (yHom Δ') := IsUnit.of_mul_eq_one _ hyΔ'
  obtain ⟨fromB, hfromB_eq⟩ := @hlift_B Q _ yHom hyΔ'_unit
  have hfromB_toB : Function.RightInverse fromB toB := by
    intro x
    obtain ⟨p, k, hspec⟩ := hmk_surj x
    have h1 : toB (fromB x) * bmap Δ' ^ k = bmap p := by
      have hq := congrArg (fun z => toB (fromB z)) hspec
      simp only [map_mul, map_pow, hfromB_eq] at hq
      rwa [show toB (yHom Δ') = bmap Δ' from htoB_liftY Δ',
        show toB (yHom p) = bmap p from htoB_liftY p] at hq
    exact (hΔ'unit.pow k).mul_right_cancel (h1.trans hspec.symm)
  have htoB_fromB : Function.LeftInverse fromB toB := by
    have hyΔ_unit : IsUnit (yHom Δ) := by
      rcases hΔ_dvd with ⟨u, hu⟩
      have : IsUnit (yHom (Δ * u)) := hu ▸ hyΔ'_unit
      exact isUnit_of_mul_isUnit_left (by simpa [map_mul] using this)
    have hbase : ∀ p : R0, fromB (gB p) = mkQ (MvPolynomial.C p) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c =>
        have hc : gB (MvPolynomial.C c) = bmap (MvPolynomial.C c) := gB.commutes c
        rw [hc, hfromB_eq]
        change mkQ (liftY (MvPolynomial.C c)) = _
        rw [hliftY_C]
      | add p1 p2 h1 h2 => simp only [map_add, h1, h2]
      | mul_X p1 t h1 =>
        simp only [map_mul, h1]
        congr 1
        apply hyΔ_unit.mul_right_cancel
        have h0 : yHom Δ * mkQ (MvPolynomial.C (MvPolynomial.X t)) = yHom (Num t) :=
          sub_eq_zero.mp (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨Sum.inl t, rfl⟩))
        rw [mul_comm (mkQ _), h0, ← hfromB_eq (Num t), ← hfromB_eq Δ, ← map_mul]
        exact congrArg fromB (hgB' t)
    intro q
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective q
    change fromB (toB_poly F) = mkQ F
    induction F using MvPolynomial.induction_on with
    | C p => rw [MvPolynomial.aeval_C, halg, hbase]
    | add F1 F2 h1 h2 => simp only [map_add, h1, h2]
    | mul_X F1 i h1 =>
      rw [map_mul, map_mul, map_mul, h1]
      congr 1
      rcases i with s | ⟨⟩
      · rw [MvPolynomial.aeval_X]
        change fromB (bmap (MvPolynomial.X s)) = mkQ (MvPolynomial.X (Sum.inl s))
        rw [hfromB_eq]
        change mkQ (liftY (MvPolynomial.X s)) = _
        rw [hliftY_X]
      · rw [MvPolynomial.aeval_X]
        change fromB invΔ' = mkQ (MvPolynomial.X (Sum.inr ()))
        apply hyΔ'_unit.mul_left_cancel
        rw [hyΔ', ← hfromB_eq Δ', ← map_mul, hmul_invΔ', map_one]
  let eQB : Q ≃ₐ[R0] B := AlgEquiv.ofBijective toB ⟨htoB_fromB.injective, hfromB_toB.surjective⟩
  have hpderiv_inl : ∀ (s : Θ) (p : R0),
      MvPolynomial.pderiv (Sum.inl s) (liftY p) = liftY (MvPolynomial.pderiv s p) := by
    intro s p
    induction p using MvPolynomial.induction_on with
    | C c => simp [hliftY_C]
    | add p1 p2 h1 h2 => simp [map_add, h1, h2]
    | mul_X p1 t h1 =>
      rw [map_mul, hliftY_X, Derivation.leibniz, Derivation.leibniz, h1,
        MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]
      simp only [smul_eq_mul, map_add, map_mul, hliftY_X, Pi.single_apply, Sum.inl.injEq]
      by_cases hts : t = s <;> simp [hts]
  have hpderiv_inr : ∀ p : R0, MvPolynomial.pderiv (Sum.inr ()) (liftY p) = 0 := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => simp [hliftY_C]
    | add p1 p2 h1 h2 => simp [map_add, h1, h2]
    | mul_X p1 t h1 =>
      rw [map_mul, hliftY_X, Derivation.leibniz, h1, MvPolynomial.pderiv_X]
      simp
  let Ppre : Algebra.PreSubmersivePresentation R0 Q (Θ ⊕ Unit) (Θ ⊕ Unit) :=
    Algebra.PreSubmersivePresentation.naive (v := rel) id Function.injective_id
  have hjac_unit : IsUnit Ppre.jacobian := by
    have hB : IsUnit (eQB Ppre.jacobian) := by
      let Mmat : Matrix (Θ ⊕ Unit) (Θ ⊕ Unit) B :=
        toB_poly.toRingHom.mapMatrix Ppre.jacobiMatrix
      have hval : eQB Ppre.jacobian = Mmat.det := by
        have h1 : eQB Ppre.jacobian = toB_poly Ppre.jacobiMatrix.det := by
          change toB Ppre.jacobian = _; rw [Ppre.jacobian_eq_jacobiMatrix_det]; rfl
        rw [h1]
        exact RingHom.map_det toB_poly.toRingHom Ppre.jacobiMatrix
      rw [hval]
      let M11 : Matrix Θ Θ B := Matrix.of fun s t => Mmat (Sum.inl s) (Sum.inl t)
      let M12 : Matrix Θ Unit B := Matrix.of fun s u => Mmat (Sum.inl s) (Sum.inr u)
      let M22 : Matrix Unit Unit B := Matrix.of fun u v => Mmat (Sum.inr u) (Sum.inr v)
      have hjac_entry : ∀ i j : Θ ⊕ Unit,
          Mmat i j = toB_poly (MvPolynomial.pderiv i (rel j)) := fun i j =>
        congrArg toB_poly (Algebra.PreSubmersivePresentation.jacobiMatrix_naive
          (v := rel) id Function.injective_id _ _ i j)
      have hblock : Mmat = Matrix.fromBlocks M11 M12 0 M22 := by
        ext (s | ⟨⟩) (t | ⟨⟩)
        · rfl
        · rfl
        · rw [hjac_entry]
          simp [rel, map_sub, Derivation.leibniz, hpderiv_inr]
        · rfl
      rw [hblock, Matrix.det_fromBlocks_zero₂₁, IsUnit.mul_iff]
      refine ⟨?_, ?_⟩
      · have hM11 : M11 = (↑hΔunit.unit⁻¹ : B) • (bmap.mapMatrix Jnum.transpose) := by
          ext s t
          change Mmat (Sum.inl s) (Sum.inl t) = (↑hΔunit.unit⁻¹ : B) * bmap (Jnum t s)
          rw [hjac_entry]
          change toB_poly (MvPolynomial.pderiv (Sum.inl s)
            (liftY Δ * MvPolynomial.C (MvPolynomial.X t) - liftY (Num t))) = _
          rw [map_sub, Derivation.leibniz, MvPolynomial.pderiv_C, hpderiv_inl, hpderiv_inl]
          simp only [smul_eq_mul, mul_zero, zero_add, map_sub, map_mul, htoB_liftY,
            Jnum, Matrix.of_apply]
          rw [show toB_poly (MvPolynomial.C (MvPolynomial.X t)) = gB (MvPolynomial.X t) from
            MvPolynomial.aeval_C valB (MvPolynomial.X t), hgB_eq,
            mul_comm (bmap (Num t) * ↑hΔunit.unit⁻¹)]
          have hinv : bmap Δ * (↑hΔunit.unit⁻¹ : B) = 1 := IsUnit.mul_val_inv hΔunit
          calc
            bmap (MvPolynomial.pderiv s Δ) * (bmap (Num t) * ↑hΔunit.unit⁻¹) -
                bmap (MvPolynomial.pderiv s (Num t))
              = bmap (MvPolynomial.pderiv s Δ) * (bmap (Num t) * ↑hΔunit.unit⁻¹) -
                (bmap Δ * ↑hΔunit.unit⁻¹) * bmap (MvPolynomial.pderiv s (Num t)) := by
                rw [hinv, one_mul]
            _ = _ := by ring
        rw [hM11, Matrix.det_smul, IsUnit.mul_iff]
        refine ⟨hΔunit.unit⁻¹.isUnit.pow _, ?_⟩
        rw [← RingHom.map_det, Matrix.det_transpose]
        exact hJunit
      · rw [Matrix.det_unique]
        change IsUnit (Mmat (Sum.inr ()) (Sum.inr ()))
        rw [hjac_entry]
        change IsUnit (toB_poly (MvPolynomial.pderiv (Sum.inr ())
          (liftY Δ' * MvPolynomial.X (Sum.inr ()) - 1)))
        rw [map_sub, show MvPolynomial.pderiv (Sum.inr ()) (1 : MvPolynomial (Θ ⊕ Unit) R0) = 0
          from Derivation.map_one_eq_zero _, sub_zero, Derivation.leibniz,
          hpderiv_inr, MvPolynomial.pderiv_X_self]
        simp only [smul_eq_mul, mul_one, mul_zero, add_zero, htoB_liftY]
        exact hΔ'unit
    obtain ⟨u, hu⟩ := hB
    exact IsUnit.of_mul_eq_one (eQB.symm ↑u⁻¹) (eQB.injective (by
      rw [map_mul, ← hu, eQB.apply_symm_apply, Units.mul_inv, map_one]))
  let Psub : Algebra.SubmersivePresentation R0 Q (Θ ⊕ Unit) (Θ ⊕ Unit) :=
    { toPreSubmersivePresentation := Ppre, jacobian_isUnit := hjac_unit }
  have _ : Algebra.IsStandardSmoothOfRelativeDimension 0 R0 B :=
    (Psub.ofAlgEquiv eQB).isStandardSmoothOfRelativeDimension
      (by simp [Algebra.Presentation.dimension])
  infer_instance

private lemma ker_isMaximal_of_surj {R K : Type} [CommRing R] [Field K]
    (f : R →+* K) (hf : Function.Surjective f) : (RingHom.ker f).IsMaximal :=
  Ideal.Quotient.maximal_of_isField (RingHom.ker f)
    ((RingHom.quotientKerEquivOfSurjective hf).toMulEquiv.isField (Field.toIsField K))

private lemma exists_linearMap_ne_zero {V : Type} [AddCommGroup V] [Module ℂ V]
    {v : V} (hv : v ≠ 0) :
    ∃ ψ : V →+ ℂ, (∀ (c : ℂ) (u : V), ψ (c • u) = c * ψ u) ∧ ψ v ≠ 0 := by
  let b := Module.Basis.ofVectorSpace ℂ V
  have hne : b.repr v ≠ 0 := fun h0 => hv (b.repr.injective (h0.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
  let f : V →ₗ[ℂ] ℂ := (Finsupp.lapply i).comp b.repr.toLinearMap
  exact ⟨f.toAddMonoidHom, fun c u => by simp [f.map_smul c u],
    Finsupp.mem_support_iff.mp hi⟩

/-- Nakayama criterion for `Algebra.IsUnramifiedAt R (RingHom.ker evA)` for a finite-type algebra
`A` over `R` equipped with a surjective ring homomorphism `evA : A →+* ℂ`. -/
private lemma isUnramifiedAt_of_surj_to_C {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FiniteType R A] (evA : A →+* ℂ) (hevA_surj : Function.Surjective evA)
    (hliftC : ℂ → A) (hliftC_spec : ∀ c : ℂ, evA (hliftC c) = c)
    (hmax : (RingHom.ker evA).IsMaximal)
    (hdA_zero :
      (∀ r : R, KaehlerDifferential.D R (Localization.AtPrime (RingHom.ker evA))
        (algebraMap A (Localization.AtPrime (RingHom.ker evA)) (algebraMap R A r)) = 0) →
      ∀ (φ : Ω[Localization.AtPrime (RingHom.ker evA)⁄R] →+ ℂ),
      (∀ (r : Localization.AtPrime (RingHom.ker evA))
         (ω : Ω[Localization.AtPrime (RingHom.ker evA)⁄R]),
        have _ : (RingHom.ker evA).IsPrime := hmax.isPrime
        φ (r • ω) = IsLocalization.lift (M := (RingHom.ker evA).primeCompl) (g := evA)
          (fun y => Ne.isUnit y.2) r * φ ω) →
      ∀ a : A, φ (KaehlerDifferential.D R (Localization.AtPrime (RingHom.ker evA))
        (algebraMap A (Localization.AtPrime (RingHom.ker evA)) a)) = 0) :
    have _ : (RingHom.ker evA).IsPrime := hmax.isPrime
    Algebra.IsUnramifiedAt R (RingHom.ker evA) := by
  have _ : (RingHom.ker evA).IsPrime := hmax.isPrime
  have hevA_unit : ∀ y : (RingHom.ker evA).primeCompl, IsUnit (evA y.1) := fun y => Ne.isUnit y.2
  let evL : Localization.AtPrime (RingHom.ker evA) →+* ℂ :=
    IsLocalization.lift (M := (RingHom.ker evA).primeCompl) (g := evA) hevA_unit
  have hevL_eq : ∀ a : A,
      evL (algebraMap A (Localization.AtPrime (RingHom.ker evA)) a) = evA a :=
    fun a => IsLocalization.lift_eq (M := (RingHom.ker evA).primeCompl) (g := evA) hevA_unit a
  have hevL_surj : Function.Surjective evL := fun c => by
    obtain ⟨a, ha⟩ := hevA_surj c
    exact ⟨algebraMap A _ a, (hevL_eq a).trans ha⟩
  have hker_evL : RingHom.ker evL =
      IsLocalRing.maximalIdeal (Localization.AtPrime (RingHom.ker evA)) :=
    IsLocalRing.eq_maximalIdeal (ker_isMaximal_of_surj evL hevL_surj)
  have hdual_zero : ∀ φ : Ω[Localization.AtPrime (RingHom.ker evA)⁄R] →+ ℂ,
      (∀ r ω, φ (r • ω) = evL r * φ ω) → φ = 0 := by
    intro φ hφ
    have hcomp : ∀ r : R, KaehlerDifferential.D R (Localization.AtPrime (RingHom.ker evA))
        (algebraMap A (Localization.AtPrime (RingHom.ker evA)) (algebraMap R A r)) = 0 :=
      fun r => by
        rw [← IsScalarTower.algebraMap_apply R A (Localization.AtPrime (RingHom.ker evA))]
        exact Derivation.map_algebraMap _ r
    have hdA := hdA_zero hcomp φ hφ
    have hdL : ∀ x : Localization.AtPrime (RingHom.ker evA),
        φ (KaehlerDifferential.D R _ x) = 0 := fun x => by
      obtain ⟨⟨a, u⟩, hau⟩ := IsLocalization.surj (RingHom.ker evA).primeCompl x
      dsimp only at hau
      have hspec := congrArg (fun z => φ (KaehlerDifferential.D R _ z)) hau
      rw [Derivation.leibniz, map_add, hφ, hφ, hdA a, hdA u.1, mul_zero, zero_add,
        hevL_eq] at hspec
      exact (mul_eq_zero.mp hspec).resolve_left u.2
    ext ω
    have hmem : ω ∈ Submodule.span (Localization.AtPrime (RingHom.ker evA))
        (Set.range (KaehlerDifferential.D R (Localization.AtPrime (RingHom.ker evA)))) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    change φ ω = 0
    refine Submodule.span_induction (p := fun u _ => φ u = 0) ?_ (map_zero φ)
      (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
      (fun r _ _ h1 => by rw [hφ, h1, mul_zero]) hmem
    rintro _ ⟨x, rfl⟩
    exact hdL x
  have _ : Algebra.EssFiniteType R (Localization.AtPrime (RingHom.ker evA)) :=
    Algebra.EssFiniteType.comp R A (Localization.AtPrime (RingHom.ker evA))
  have _ : Module.Finite (Localization.AtPrime (RingHom.ker evA))
      Ω[Localization.AtPrime (RingHom.ker evA)⁄R] := inferInstance
  let N : Submodule (Localization.AtPrime (RingHom.ker evA))
      Ω[Localization.AtPrime (RingHom.ker evA)⁄R] :=
    IsLocalRing.maximalIdeal (Localization.AtPrime (RingHom.ker evA)) • ⊤
  have hle : (⊤ : Submodule (Localization.AtPrime (RingHom.ker evA))
      Ω[Localization.AtPrime (RingHom.ker evA)⁄R]) ≤ N := by
    intro ω _
    by_contra hnot
    let V : Type := Ω[Localization.AtPrime (RingHom.ker evA)⁄R] ⧸ N
    have hne : (Submodule.Quotient.mk ω : V) ≠ 0 :=
      fun h0 => hnot ((Submodule.Quotient.mk_eq_zero N).mp h0)
    let liftL : ℂ → Localization.AtPrime (RingHom.ker evA) :=
      fun c => algebraMap A _ (hliftC c)
    have hev_liftL : ∀ c : ℂ, evL (liftL c) = c :=
      fun c => (hevL_eq (hliftC c)).trans (hliftC_spec c)
    have hsmul_eq : ∀ (r1 r2 : Localization.AtPrime (RingHom.ker evA)) (v : V),
        evL r1 = evL r2 → r1 • v = r2 • v := fun r1 r2 v heq => by
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective N v
      rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
        Submodule.Quotient.eq, ← sub_smul]
      have hmem : r1 - r2 ∈ IsLocalRing.maximalIdeal _ := by
        rw [← hker_evL, RingHom.mem_ker, map_sub, heq, sub_self]
      exact Submodule.smul_mem_smul hmem trivial
    let modC : Module ℂ V :=
      { smul := fun c v => liftL c • v
        one_smul := fun v =>
          (hsmul_eq (liftL 1) 1 v (by rw [hev_liftL, map_one])).trans (one_smul _ v)
        mul_smul := fun c1 c2 v =>
          (hsmul_eq (liftL (c1 * c2)) (liftL c1 * liftL c2) v
            (by rw [hev_liftL, map_mul, hev_liftL, hev_liftL])).trans (mul_smul _ _ v)
        smul_zero := fun c => smul_zero (liftL c)
        smul_add := fun c v1 v2 => smul_add (liftL c) v1 v2
        add_smul := fun c1 c2 v =>
          (hsmul_eq (liftL (c1 + c2)) (liftL c1 + liftL c2) v
            (by rw [hev_liftL, map_add, hev_liftL, hev_liftL])).trans (add_smul _ _ v)
        zero_smul := fun v =>
          (hsmul_eq (liftL 0) 0 v (by rw [hev_liftL, map_zero])).trans (zero_smul _ v) }
    obtain ⟨ψ, hψ_smul, hψ⟩ := @exists_linearMap_ne_zero V _ modC _ hne
    let φ : Ω[Localization.AtPrime (RingHom.ker evA)⁄R] →+ ℂ :=
      ψ.comp (Submodule.mkQ N).toAddMonoidHom
    have hφ : ∀ r u, φ (r • u) = evL r * φ u := fun r u => by
      change ψ (r • Submodule.Quotient.mk u) = evL r * ψ (Submodule.Quotient.mk u)
      rw [hsmul_eq r (liftL (evL r)) (Submodule.Quotient.mk u) (hev_liftL (evL r)).symm]
      exact hψ_smul (evL r) (Submodule.Quotient.mk u)
    have h0 : φ ω = 0 := by rw [hdual_zero φ hφ]; rfl
    exact hψ h0
  have hbot : (⊤ : Submodule (Localization.AtPrime (RingHom.ker evA))
      Ω[Localization.AtPrime (RingHom.ker evA)⁄R]) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot
      (IsLocalRing.maximalIdeal (Localization.AtPrime (RingHom.ker evA))) ⊤
      Module.Finite.fg_top hle (IsLocalRing.maximalIdeal_le_jacobson ⊥)
  rw [Algebra.IsUnramifiedAt, Algebra.formallyUnramified_iff]
  exact (subsingleton_iff_forall_eq 0).mpr fun ω =>
    (Submodule.mem_bot _).mp (hbot ▸ Submodule.mem_top)

private lemma exists_unramified_away_of_ker {Θ Var Eqs : Type}
    [Fintype Θ] [Fintype Var] [DecidableEq Var]
    (Ψ : Eqs → MvPolynomial Var ℂ) (μ₀ : Var → ℂ)
    (hΨ₀ : ∀ e : Eqs, MvPolynomial.eval μ₀ (Ψ e) = 0)
    (π : Θ → Var)
    (hker : ∀ w : Var → ℂ,
      (∀ e : Eqs, ∑ v : Var, MvPolynomial.eval μ₀ (MvPolynomial.pderiv v (Ψ e)) * w v = 0) →
      (∀ t : Θ, w (π t) = 0) → w = 0) :
    let IΨ : Ideal (MvPolynomial Var ℂ) := Ideal.span (Set.range Ψ)
    let gA : MvPolynomial Θ ℂ →ₐ[ℂ] MvPolynomial Var ℂ ⧸ IΨ :=
      MvPolynomial.aeval fun t => Ideal.Quotient.mk IΨ (MvPolynomial.X (π t))
    ∃ q₀ : MvPolynomial Var ℂ, MvPolynomial.eval μ₀ q₀ ≠ 0 ∧
      @Algebra.FormallyUnramified (MvPolynomial Θ ℂ)
        (Localization.Away (Ideal.Quotient.mk IΨ q₀)) _ _
        ((algebraMap (MvPolynomial Var ℂ ⧸ IΨ)
          (Localization.Away (Ideal.Quotient.mk IΨ q₀))).comp gA.toRingHom).toAlgebra := by
  intro IΨ gA
  let R0 : Type := MvPolynomial Θ ℂ
  let A : Type := MvPolynomial Var ℂ ⧸ IΨ
  let _ : Algebra R0 A := gA.toRingHom.toAlgebra
  have _ : Algebra.FiniteType R0 A := by
    let liftA : MvPolynomial Var R0 →ₐ[R0] A :=
      MvPolynomial.aeval fun v => Ideal.Quotient.mk IΨ (MvPolynomial.X v)
    refine Algebra.FiniteType.of_surjective liftA fun a => ?_
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨MvPolynomial.map (MvPolynomial.C : ℂ →+* R0) f, ?_⟩
    induction f using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.map_C, MvPolynomial.aeval_C]
      exact gA.commutes c
    | add f1 f2 h1 h2 => simp only [map_add, h1, h2]
    | mul_X f1 v h1 => simp only [map_mul, h1, MvPolynomial.map_X, MvPolynomial.aeval_X, liftA]
  have hIΨ₀ : ∀ x ∈ IΨ, MvPolynomial.eval μ₀ x = 0 := fun x hx => by
    refine Submodule.span_induction ?_ (map_zero _)
      (fun _ _ _ _ ha hb => by rw [map_add, ha, hb, add_zero])
      (fun a _ _ hb => by rw [smul_eq_mul, map_mul, hb, mul_zero]) hx
    rintro _ ⟨e, rfl⟩
    exact hΨ₀ e
  let evA : A →+* ℂ := (Ideal.Quotient.liftₐ IΨ (MvPolynomial.aeval μ₀) hIΨ₀).toRingHom
  have hevA_mk : ∀ f : MvPolynomial Var ℂ, evA (Ideal.Quotient.mk IΨ f) = MvPolynomial.eval μ₀ f :=
    fun _ => rfl
  have hevA_surj : Function.Surjective evA := fun c =>
    ⟨Ideal.Quotient.mk IΨ (MvPolynomial.C c), MvPolynomial.eval_C c⟩
  let pA : Ideal A := RingHom.ker evA
  have hpA_max : pA.IsMaximal := ker_isMaximal_of_surj evA hevA_surj
  have _ : pA.IsPrime := hpA_max.isPrime
  have _ : Algebra.IsUnramifiedAt R0 pA :=
    isUnramifiedAt_of_surj_to_C (R := R0) (A := A) evA hevA_surj
      (fun c => Ideal.Quotient.mk IΨ (MvPolynomial.C c)) (fun c => MvPolynomial.eval_C c)
      hpA_max fun hcomp φ hφ a => by
        let amap : A →+* Localization.AtPrime pA := algebraMap A (Localization.AtPrime pA)
        have hevL_eq : ∀ b : A,
            IsLocalization.lift (M := pA.primeCompl) (g := evA) (fun y => Ne.isUnit y.2)
              (amap b) = evA b :=
          fun b => IsLocalization.lift_eq (M := pA.primeCompl) (g := evA) _ b
        let dP : MvPolynomial Var ℂ → ℂ := fun f =>
          φ (KaehlerDifferential.D R0 (Localization.AtPrime pA) (amap (Ideal.Quotient.mk IΨ f)))
        have hdP_add : ∀ f1 f2, dP (f1 + f2) = dP f1 + dP f2 := fun _ _ => by
          simp only [dP, map_add]
        have hdP_mul : ∀ f1 f2, dP (f1 * f2) =
            MvPolynomial.eval μ₀ f1 * dP f2 + MvPolynomial.eval μ₀ f2 * dP f1 := fun _ _ => by
          simp only [dP, map_mul, Derivation.leibniz, map_add, hφ, hevL_eq, hevA_mk]
        have hdP_C : ∀ c : ℂ, dP (MvPolynomial.C c) = 0 := fun c => by
          have hEq : Ideal.Quotient.mk IΨ (MvPolynomial.C c) = gA (MvPolynomial.C c) :=
            (gA.commutes c).symm
          simp only [dP, hEq]
          rw [show KaehlerDifferential.D R0 (Localization.AtPrime pA)
              (amap (gA (MvPolynomial.C c))) = 0 from hcomp (MvPolynomial.C c), map_zero]
        have hw0 : (fun v : Var => dP (MvPolynomial.X v)) = 0 := by
          refine hker _ (fun e => ?_) (fun t => ?_)
          · have hmk0 : Ideal.Quotient.mk IΨ (Ψ e) = 0 :=
              Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨e, rfl⟩)
            have h0 : dP (Ψ e) = 0 := by simp only [dP, hmk0, map_zero]
            rwa [derivation_mvPolynomial_eval μ₀ (Ψ e) dP hdP_C hdP_add hdP_mul] at h0
          · have hmkX : Ideal.Quotient.mk IΨ (MvPolynomial.X (π t)) = gA (MvPolynomial.X t) :=
              (MvPolynomial.aeval_X (fun s => Ideal.Quotient.mk IΨ (MvPolynomial.X (π s))) t).symm
            simp only [dP, hmkX]
            rw [show KaehlerDifferential.D R0 (Localization.AtPrime pA)
                (amap (gA (MvPolynomial.X t))) = 0 from hcomp (MvPolynomial.X t), map_zero]
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
        change dP f = 0
        rw [derivation_mvPolynomial_eval μ₀ f dP hdP_C hdP_add hdP_mul]
        exact Finset.sum_eq_zero fun v _ => by rw [congrFun hw0 v]; exact mul_zero _
  obtain ⟨qA, hqA, hunram⟩ := Algebra.exists_formallyUnramified_of_isUnramifiedAt (R := R0) pA
  obtain ⟨q₀, rfl⟩ := Ideal.Quotient.mk_surjective qA
  refine ⟨q₀, hqA, ?_⟩
  have halg_eq : (inferInstance : Algebra R0 (Localization.Away (Ideal.Quotient.mk IΨ q₀))) =
      ((algebraMap A (Localization.Away (Ideal.Quotient.mk IΨ q₀))).comp gA.toRingHom).toAlgebra :=
    Algebra.algebra_ext _ _ fun _ => rfl
  exact halg_eq ▸ hunram

/-- Algebraic local-surjectivity theorem over `ℂ`: if a rational map `Φ = Num / Δ` sends `D(Δ)` into
`V(Ψ)`, `ker(dΨ_{μ₀}) ∩ ker(π) = 0`, and `det d(π ∘ Φ)(θ₀) ≠ 0`, then `Φ(D(Δ))` contains a
principal Zariski-open neighborhood `V(Ψ) ∩ D(p₀)` of `μ₀ = Φ(θ₀)`. -/
private theorem exists_zariskiOpen_image_of_jacobian {Θ Var Eqs : Type}
    [Fintype Θ] [DecidableEq Θ] [Fintype Var] [DecidableEq Var]
    (Num : Var → MvPolynomial Θ ℂ) (Δ : MvPolynomial Θ ℂ)
    (θ₀ : Θ → ℂ) (hΔ₀ : MvPolynomial.eval θ₀ Δ ≠ 0)
    (Ψ : Eqs → MvPolynomial Var ℂ)
    (hΨ : ∀ θ : Θ → ℂ, MvPolynomial.eval θ Δ ≠ 0 →
      ∀ e : Eqs, MvPolynomial.eval
        (fun v => MvPolynomial.eval θ (Num v) / MvPolynomial.eval θ Δ) (Ψ e) = 0)
    (π : Θ → Var)
    (hker : ∀ w : Var → ℂ,
      (∀ e : Eqs, ∑ v : Var,
        MvPolynomial.eval (fun u => MvPolynomial.eval θ₀ (Num u) / MvPolynomial.eval θ₀ Δ)
          (MvPolynomial.pderiv v (Ψ e)) * w v = 0) →
      (∀ t : Θ, w (π t) = 0) → w = 0)
    (hjac : (Matrix.of fun t s : Θ =>
      (MvPolynomial.eval θ₀ Δ * MvPolynomial.eval θ₀ (MvPolynomial.pderiv s (Num (π t))) -
        MvPolynomial.eval θ₀ (MvPolynomial.pderiv s Δ) * MvPolynomial.eval θ₀ (Num (π t))) /
      (MvPolynomial.eval θ₀ Δ) ^ 2).det ≠ 0) :
    ∃ p₀ : MvPolynomial Var ℂ,
      MvPolynomial.eval (fun v => MvPolynomial.eval θ₀ (Num v) / MvPolynomial.eval θ₀ Δ) p₀ ≠ 0 ∧
      ∀ μ : Var → ℂ, (∀ e : Eqs, MvPolynomial.eval μ (Ψ e) = 0) →
        MvPolynomial.eval μ p₀ ≠ 0 →
        ∃ θ : Θ → ℂ, MvPolynomial.eval θ Δ ≠ 0 ∧
          ∀ v : Var, μ v = MvPolynomial.eval θ (Num v) / MvPolynomial.eval θ Δ := by
  let μ₀ : Var → ℂ := fun v => MvPolynomial.eval θ₀ (Num v) / MvPolynomial.eval θ₀ Δ
  let R0 : Type := MvPolynomial Θ ℂ
  let IΨ : Ideal (MvPolynomial Var ℂ) := Ideal.span (Set.range Ψ)
  let A : Type := MvPolynomial Var ℂ ⧸ IΨ
  let gA : R0 →ₐ[ℂ] A :=
    MvPolynomial.aeval fun t => Ideal.Quotient.mk IΨ (MvPolynomial.X (π t))
  obtain ⟨q₀, hq₀_μ₀, hqA_unram⟩ :=
    exists_unramified_away_of_ker Ψ μ₀ (hΨ θ₀ hΔ₀) π hker
  let Jnum : Matrix Θ Θ R0 := Matrix.of fun t s =>
    MvPolynomial.pderiv s Δ * Num (π t) - Δ * MvPolynomial.pderiv s (Num (π t))
  have hJnum₀ : MvPolynomial.eval θ₀ Jnum.det ≠ 0 := by
    rw [RingHom.map_det]
    let d0 : ℂ := MvPolynomial.eval θ₀ Δ
    let J0 : Matrix Θ Θ ℂ := Matrix.of fun t s : Θ =>
      (d0 * MvPolynomial.eval θ₀ (MvPolynomial.pderiv s (Num (π t))) -
        MvPolynomial.eval θ₀ (MvPolynomial.pderiv s Δ) * MvPolynomial.eval θ₀ (Num (π t))) /
      d0 ^ 2
    have hmat : (MvPolynomial.eval θ₀).mapMatrix Jnum = (-(d0 ^ 2)) • J0 := by
      ext t s
      change MvPolynomial.eval θ₀ (Jnum t s) = -(d0 ^ 2) * J0 t s
      simp only [Jnum, J0, d0, Matrix.of_apply, map_sub, map_mul]
      field_simp [hΔ₀]
      ring
    change ((MvPolynomial.eval θ₀).mapMatrix Jnum).det ≠ 0
    rw [hmat, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (pow_ne_zero 2 hΔ₀))) hjac
  let Dq : ℕ := q₀.totalDegree
  let qNum : R0 := ∑ α ∈ q₀.support,
    MvPolynomial.C (MvPolynomial.coeff α q₀) *
      (Δ ^ (Dq - (α.sum fun _ k => k)) * ∏ v : Var, (Num v) ^ (α v))
  have hqNum₀ : MvPolynomial.eval θ₀ qNum ≠ 0 := by
    have heq : MvPolynomial.eval θ₀ qNum =
        (MvPolynomial.eval θ₀ Δ) ^ Dq * MvPolynomial.eval μ₀ q₀ := by
      change MvPolynomial.eval θ₀ (∑ α ∈ q₀.support, _) = _
      have hqev : MvPolynomial.eval μ₀ q₀ =
          ∑ α ∈ q₀.support, MvPolynomial.coeff α q₀ * ∏ v : Var, μ₀ v ^ α v :=
        MvPolynomial.eval_eq' μ₀ q₀
      rw [map_sum, hqev, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α hα => ?_
      simp only [map_mul, MvPolynomial.eval_C, map_pow, map_prod]
      have hdeg : (α.sum fun _ k => k) ≤ Dq := MvPolynomial.le_totalDegree hα
      have hprod : (∏ v : Var, (μ₀ v) ^ α v) =
          (∏ v : Var, MvPolynomial.eval θ₀ (Num v) ^ α v) /
            (MvPolynomial.eval θ₀ Δ) ^ (α.sum fun _ k => k) := by
        simp_rw [μ₀, div_pow]
        rw [Finset.prod_div_distrib,
          Finsupp.sum_of_support_subset α (Finset.subset_univ _) _ (fun _ _ => rfl),
          ← Finset.prod_pow_eq_pow_sum]
      have hpow : MvPolynomial.eval θ₀ Δ ^ Dq =
          MvPolynomial.eval θ₀ Δ ^ (Dq - (α.sum fun _ k => k)) *
            MvPolynomial.eval θ₀ Δ ^ (α.sum fun _ k => k) := by
        rw [← pow_add, Nat.sub_add_cancel hdeg]
      have hne : MvPolynomial.eval θ₀ Δ ^ (α.sum fun _ k => k) ≠ 0 := pow_ne_zero _ hΔ₀
      rw [hprod, hpow]
      field_simp [hne]
    rw [heq]
    exact mul_ne_zero (pow_ne_zero Dq hΔ₀) hq₀_μ₀
  let Δ' : R0 := Δ * Jnum.det * qNum
  have hΔ'₀ : MvPolynomial.eval θ₀ Δ' ≠ 0 := by
    change MvPolynomial.eval θ₀ (Δ * Jnum.det * qNum) ≠ 0
    rw [map_mul, map_mul]
    exact mul_ne_zero (mul_ne_zero hΔ₀ hJnum₀) hqNum₀
  let B : Type := Localization.Away Δ'
  let bmap : R0 →+* B := algebraMap R0 B
  have hΔ'u : IsUnit (bmap Δ') := IsLocalization.Away.algebraMap_isUnit Δ'
  have hΔu : IsUnit (bmap Δ) :=
    isUnit_of_dvd_unit ⟨bmap (Jnum.det * qNum), by rw [← map_mul]; congr 1; ring⟩ hΔ'u
  have hqu : IsUnit (bmap qNum) :=
    isUnit_of_dvd_unit ⟨bmap (Δ * Jnum.det), by rw [← map_mul]; congr 1; ring⟩ hΔ'u
  let φP : MvPolynomial Var ℂ →ₐ[ℂ] B :=
    MvPolynomial.aeval fun v => bmap (Num v) * (↑hΔu.unit⁻¹ : B)
  have hφP_eval : ∀ (f : MvPolynomial Var ℂ) (θ : Θ → ℂ) (hθ : MvPolynomial.eval θ Δ' ≠ 0),
      (let _ : Algebra R0 ℂ := (MvPolynomial.eval θ).toAlgebra
       IsLocalization.Away.lift Δ' (Ne.isUnit hθ) (φP f)) =
        MvPolynomial.eval (fun v => MvPolynomial.eval θ (Num v) / MvPolynomial.eval θ Δ) f := by
    intro f θ hθ
    have hΔθ : MvPolynomial.eval θ Δ ≠ 0 := fun h0 => hθ (by simp [Δ', h0])
    let _ : Algebra R0 ℂ := (MvPolynomial.eval θ).toAlgebra
    let evB : B →+* ℂ := IsLocalization.Away.lift Δ' (Ne.isUnit hθ)
    have hevB : ∀ p : R0, evB (bmap p) = MvPolynomial.eval θ p :=
      fun p => IsLocalization.Away.lift_eq Δ' (Ne.isUnit hθ) p
    have hinv : evB (↑hΔu.unit⁻¹ : B) = (MvPolynomial.eval θ Δ)⁻¹ :=
      mul_left_cancel₀ hΔθ (by
        rw [mul_inv_cancel₀ hΔθ, ← hevB Δ, ← map_mul, IsUnit.mul_val_inv, map_one])
    change evB (φP f) = _
    induction f using MvPolynomial.induction_on with
    | C c =>
      have hc : φP (MvPolynomial.C c) = bmap (MvPolynomial.C c) := φP.commutes c
      rw [hc, hevB, MvPolynomial.eval_C, MvPolynomial.eval_C]
    | add f1 f2 h1 h2 => simp only [map_add, h1, h2]
    | mul_X f1 v h1 =>
      rw [map_mul, map_mul, map_mul, h1, show φP (MvPolynomial.X v) =
        bmap (Num v) * (↑hΔu.unit⁻¹ : B) from MvPolynomial.aeval_X _ v,
        map_mul, hevB, hinv, MvPolynomial.eval_X, div_eq_mul_inv]
  have hφP_IΨ : ∀ f ∈ IΨ, φP f = 0 := fun f hf => by
    refine Submodule.span_induction ?_ (map_zero _)
      (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
      (fun a _ _ h1 => by rw [smul_eq_mul, map_mul, h1, mul_zero]) hf
    rintro _ ⟨e, rfl⟩
    obtain ⟨⟨p, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers Δ') (φP (Ψ e))
    obtain ⟨k, hk⟩ := s.2
    have hpeq : bmap p = φP (Ψ e) * bmap Δ' ^ k := by
      rw [← hk, map_pow] at hs; exact hs.symm
    have hpΔ' : p * Δ' = 0 := MvPolynomial.funext fun θ => by
      rw [map_mul, map_zero]
      by_cases hθ : MvPolynomial.eval θ Δ' = 0
      · rw [hθ, mul_zero]
      · have hΔθ : MvPolynomial.eval θ Δ ≠ 0 := fun h0 => hθ (by simp [Δ', h0])
        let _ : Algebra R0 ℂ := (MvPolynomial.eval θ).toAlgebra
        have hev := congrArg (IsLocalization.Away.lift Δ' (Ne.isUnit hθ)) hpeq
        rw [show IsLocalization.Away.lift Δ' (Ne.isUnit hθ) (bmap p) = MvPolynomial.eval θ p from
          IsLocalization.Away.lift_eq Δ' (Ne.isUnit hθ) p,
          map_mul, hφP_eval (Ψ e) θ hθ, hΨ θ hΔθ e, zero_mul] at hev
        rw [hev, zero_mul]
    have hΔ'ne : Δ' ≠ 0 := fun h0 => hΔ'₀ (by rw [h0, map_zero])
    rw [(mul_eq_zero.mp hpΔ').resolve_right hΔ'ne, map_zero] at hpeq
    exact (hΔ'u.pow k).mul_right_cancel (by rw [zero_mul]; exact hpeq.symm)
  let φA : A →ₐ[ℂ] B := Ideal.Quotient.liftₐ IΨ φP hφP_IΨ
  have hφA_q : IsUnit (φA (Ideal.Quotient.mk IΨ q₀)) := by
    have hmul : bmap Δ ^ Dq * φP q₀ = bmap qNum := by
      conv_lhs => rw [q₀.as_sum, map_sum, Finset.mul_sum]
      change _ = bmap (∑ α ∈ q₀.support, _)
      rw [map_sum]
      refine Finset.sum_congr rfl fun α hα => ?_
      simp only [map_mul, map_pow, map_prod]
      have hdeg : (α.sum fun _ k => k) ≤ Dq := MvPolynomial.le_totalDegree hα
      rw [MvPolynomial.monomial_eq, map_mul,
        show φP (MvPolynomial.C (MvPolynomial.coeff α q₀)) =
          bmap (MvPolynomial.C (MvPolynomial.coeff α q₀)) from φP.commutes _,
        Finsupp.prod, map_prod]
      have hpow : bmap Δ ^ Dq =
          bmap Δ ^ (Dq - (α.sum fun _ k => k)) * bmap Δ ^ (α.sum fun _ k => k) := by
        rw [← pow_add, Nat.sub_add_cancel hdeg]
      have hprod : bmap Δ ^ (α.sum fun _ k => k) *
          (∏ v ∈ α.support, φP (MvPolynomial.X v ^ α v)) =
          ∏ v : Var, bmap (Num v) ^ α v := by
        have hsup : (∏ v ∈ α.support, φP (MvPolynomial.X v ^ α v)) =
            ∏ v : Var, (bmap (Num v) * ↑hΔu.unit⁻¹) ^ α v := by
          simp_rw [map_pow,
            show ∀ v, φP (MvPolynomial.X v) = _ from fun v => MvPolynomial.aeval_X _ v]
          exact Finset.prod_subset (Finset.subset_univ _) fun v _ hv => by
            rw [Finsupp.notMem_support_iff.mp hv, pow_zero]
        rw [hsup, Finsupp.sum_of_support_subset α (Finset.subset_univ _) _ (fun _ _ => rfl),
          ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun v _ => ?_
        rw [← mul_pow, ← mul_assoc, mul_comm (bmap Δ), mul_assoc, IsUnit.mul_val_inv, mul_one]
      rw [hpow]
      calc
        (bmap Δ ^ (Dq - (α.sum fun _ k => k)) * bmap Δ ^ (α.sum fun _ k => k)) *
            (bmap (MvPolynomial.C (MvPolynomial.coeff α q₀)) *
              ∏ v ∈ α.support, φP (MvPolynomial.X v ^ α v))
          = bmap (MvPolynomial.C (MvPolynomial.coeff α q₀)) *
              (bmap Δ ^ (Dq - (α.sum fun _ k => k)) *
                (bmap Δ ^ (α.sum fun _ k => k) *
                  ∏ v ∈ α.support, φP (MvPolynomial.X v ^ α v))) := by ring
        _ = _ := by rw [hprod]
    exact isUnit_of_mul_isUnit_right (hmul.symm ▸ hqu)
  let qA : A := Ideal.Quotient.mk IΨ q₀
  let Aq : Type := Localization.Away qA
  let fAqB : Aq →+* B := IsLocalization.Away.lift qA hφA_q
  let gB : R0 →ₐ[ℂ] B := φA.comp gA
  have hopen_map : IsOpenMap (PrimeSpectrum.comap fAqB) := by
    have _ : Algebra.FiniteType ℂ Aq :=
      Algebra.FiniteType.trans (S := A) inferInstance inferInstance
    have _ : Algebra.FiniteType ℂ B := inferInstance
    have _ : IsNoetherianRing Aq := Algebra.FiniteType.isNoetherianRing ℂ Aq
    have hetale_R0B : @Algebra.Etale R0 B _ _ gB.toRingHom.toAlgebra :=
      etale_of_rational_jacobian (fun t => Num (π t)) Δ Δ'
        ⟨Jnum.det * qNum, by change Δ' = _; ring⟩ ⟨Δ * qNum, by change Δ' = _; ring⟩ gB (fun t => by
          have h1 : gA (MvPolynomial.X t) = Ideal.Quotient.mk IΨ (MvPolynomial.X (π t)) :=
            MvPolynomial.aeval_X _ t
          have h2 : gB (MvPolynomial.X t) = φP (MvPolynomial.X (π t)) := by
            change φA (gA (MvPolynomial.X t)) = _; rw [h1]; rfl
          have h3 : φP (MvPolynomial.X (π t)) = bmap (Num (π t)) * (↑hΔu.unit⁻¹ : B) :=
            MvPolynomial.aeval_X _ (π t)
          rw [h2, h3, mul_assoc, IsUnit.val_inv_mul, mul_one])
    let algR0Aq : Algebra R0 Aq := ((algebraMap A Aq).comp gA.toRingHom).toAlgebra
    let algR0B : Algebra R0 B := gB.toRingHom.toAlgebra
    let algAqB : Algebra Aq B := fAqB.toAlgebra
    have _ : @IsScalarTower R0 Aq B algR0Aq.toSMul algAqB.toSMul algR0B.toSMul :=
      @IsScalarTower.of_algebraMap_eq R0 Aq B _ _ _ algR0Aq algAqB algR0B fun r =>
        (IsLocalization.Away.lift_eq qA hφA_q (gA r)).symm
    have hfe : @Algebra.FormallyEtale Aq B _ _ algAqB := by
      let _ : Algebra R0 Aq := algR0Aq
      let _ : Algebra R0 B := algR0B
      let _ : Algebra Aq B := algAqB
      have _ : Algebra.FormallyUnramified R0 Aq := hqA_unram
      have _ : Algebra.FormallyEtale R0 B := hetale_R0B.1
      exact Algebra.FormallyEtale.of_restrictScalars (R := R0) (A := Aq) (B := B)
    have _ : @IsScalarTower ℂ Aq B _ algAqB.toSMul _ :=
      @IsScalarTower.of_algebraMap_eq ℂ Aq B _ _ _ _ algAqB _ fun c => by
        change algebraMap ℂ B c = fAqB (algebraMap A Aq (algebraMap ℂ A c))
        rw [IsLocalization.Away.lift_eq]
        exact (φA.commutes c).symm
    have hft : @Algebra.FiniteType Aq B _ _ algAqB :=
      @Algebra.FiniteType.of_restrictScalars_finiteType ℂ Aq B _ _ _ _ _ algAqB _ _
    have hfp : @Algebra.FinitePresentation Aq B _ _ algAqB := by
      let _ : Algebra Aq B := algAqB
      exact Algebra.FinitePresentation.of_finiteType.mp hft
    let _ : Algebra Aq B := algAqB
    have _ : Algebra.FormallyEtale Aq B := hfe
    have _ : Algebra.FinitePresentation Aq B := hfp
    have _ : Algebra.Smooth Aq B := ⟨inferInstance, inferInstance⟩
    exact PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation
  have hopen_range : IsOpen (Set.range (PrimeSpectrum.comap fAqB)) := by
    rw [← Set.image_univ]; exact hopen_map Set.univ isOpen_univ
  let _ : Algebra R0 ℂ := (MvPolynomial.eval θ₀).toAlgebra
  let evB₀ : B →+* ℂ := IsLocalization.Away.lift Δ' (Ne.isUnit hΔ'₀)
  have hevB₀_surj : Function.Surjective evB₀ := fun c =>
    ⟨bmap (MvPolynomial.C c), by
      change IsLocalization.Away.lift Δ' (Ne.isUnit hΔ'₀) (algebraMap R0 B _) = c
      rw [IsLocalization.Away.lift_eq]; exact MvPolynomial.eval_C c⟩
  let qB₀ : PrimeSpectrum B := ⟨RingHom.ker evB₀,
    (Ideal.Quotient.maximal_of_isField _
      ((RingHom.quotientKerEquivOfSurjective hevB₀_surj).toMulEquiv.isField
        (Field.toIsField ℂ))).isPrime⟩
  obtain ⟨_, ⟨_, ⟨rAq, rfl⟩, rfl⟩, hmem_r, hsub_r⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open
      (⟨qB₀, rfl⟩ : PrimeSpectrum.comap fAqB qB₀ ∈ Set.range (PrimeSpectrum.comap fAqB))
      hopen_range
  obtain ⟨⟨rA, sAq⟩, hrAq⟩ := IsLocalization.surj (Submonoid.powers qA) rAq
  obtain ⟨m, hm⟩ := sAq.2
  have hm' : qA ^ m = sAq.1 := hm
  obtain ⟨r₀, rfl⟩ := Ideal.Quotient.mk_surjective rA
  refine ⟨q₀ * r₀, ?_, ?_⟩
  · rw [map_mul]
    refine mul_ne_zero hq₀_μ₀ fun hr0 => hmem_r ?_
    change evB₀ (fAqB rAq) = 0
    have hspec := congrArg (fun z => evB₀ (fAqB z)) hrAq
    have hq_ev : evB₀ (fAqB (algebraMap A Aq qA)) = MvPolynomial.eval μ₀ q₀ := by
      rw [show fAqB (algebraMap A Aq qA) = φP q₀ from IsLocalization.Away.lift_eq qA hφA_q qA]
      exact hφP_eval q₀ θ₀ hΔ'₀
    have hr_ev :
        evB₀ (fAqB (algebraMap A Aq (Ideal.Quotient.mk IΨ r₀))) = MvPolynomial.eval μ₀ r₀ := by
      rw [show fAqB (algebraMap A Aq _) = φP r₀ from IsLocalization.Away.lift_eq qA hφA_q _]
      exact hφP_eval r₀ θ₀ hΔ'₀
    rw [map_mul, map_mul, ← hm', map_pow, map_pow, map_pow, hq_ev, hr_ev, hr0] at hspec
    exact (mul_eq_zero.mp hspec).resolve_right (pow_ne_zero m hq₀_μ₀)
  · intro μ hμΨ hμqr
    rw [map_mul] at hμqr
    have hμq : MvPolynomial.eval μ q₀ ≠ 0 := left_ne_zero_of_mul hμqr
    have hμr : MvPolynomial.eval μ r₀ ≠ 0 := right_ne_zero_of_mul hμqr
    have hIΨ_μ : ∀ x ∈ IΨ, MvPolynomial.eval μ x = 0 := fun x hx => by
      refine Submodule.span_induction ?_ (map_zero _)
        (fun _ _ _ _ ha hb => by rw [map_add, ha, hb, add_zero])
        (fun a _ _ hb => by rw [smul_eq_mul, map_mul, hb, mul_zero]) hx
      rintro _ ⟨e, rfl⟩
      exact hμΨ e
    let evμ : A →+* ℂ := (Ideal.Quotient.liftₐ IΨ (MvPolynomial.aeval μ) hIΨ_μ).toRingHom
    let _ : Algebra A ℂ := evμ.toAlgebra
    let evAq : Aq →+* ℂ := IsLocalization.Away.lift qA (Ne.isUnit (show evμ qA ≠ 0 from hμq))
    have hevAq_surj : Function.Surjective evAq := fun c =>
      ⟨algebraMap A Aq (Ideal.Quotient.mk IΨ (MvPolynomial.C c)),
        by rw [IsLocalization.Away.lift_eq]; exact MvPolynomial.eval_C c⟩
    have hmAq_max : (RingHom.ker evAq).IsMaximal := Ideal.Quotient.maximal_of_isField _
      ((RingHom.quotientKerEquivOfSurjective hevAq_surj).toMulEquiv.isField (Field.toIsField ℂ))
    let ptAq : PrimeSpectrum Aq := ⟨RingHom.ker evAq, hmAq_max.isPrime⟩
    have hpt_in : ptAq ∈ PrimeSpectrum.basicOpen rAq := by
      intro h0
      have hspec := congrArg evAq hrAq
      have h0' : evAq rAq = 0 := h0
      rw [map_mul, h0', zero_mul, IsLocalization.Away.lift_eq] at hspec
      exact hμr hspec.symm
    obtain ⟨qB, hqB⟩ := hsub_r hpt_in
    obtain ⟨mB, hmB_max, hqB_le⟩ := Ideal.exists_le_maximal qB.asIdeal qB.isPrime.ne_top
    have hcomap_le : RingHom.ker evAq ≤ Ideal.comap fAqB mB := by
      have heq : Ideal.comap fAqB qB.asIdeal = RingHom.ker evAq :=
        congrArg PrimeSpectrum.asIdeal hqB
      simpa only [Matrix.add_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
        using heq ▸ Ideal.comap_mono hqB_le
    have hcomap_ne : Ideal.comap fAqB mB ≠ ⊤ := fun htop =>
      hmB_max.ne_top (Ideal.eq_top_of_isUnit_mem mB
        (by
          have : (1 : Aq) ∈ Ideal.comap fAqB mB := htop ▸ Submodule.mem_top
          rwa [Ideal.mem_comap, map_one] at this) isUnit_one)
    have hcomap_eq : Ideal.comap fAqB mB = RingHom.ker evAq :=
      (hmAq_max.eq_of_le hcomap_ne hcomap_le).symm
    let presB : MvPolynomial (Θ ⊕ Unit) ℂ →ₐ[ℂ] B := MvPolynomial.aeval fun
      | Sum.inl s => bmap (MvPolynomial.X s)
      | Sum.inr () => IsLocalization.Away.invSelf (S := B) Δ'
    have hpresB_inl : ∀ p : R0, presB (MvPolynomial.rename Sum.inl p) = bmap p := fun p => by
      induction p using MvPolynomial.induction_on with
      | C c => rw [MvPolynomial.rename_C]; exact presB.commutes c
      | add p1 p2 h1 h2 => simp only [map_add, h1, h2]
      | mul_X p1 s h1 =>
        rw [map_mul, map_mul, map_mul, h1, MvPolynomial.rename_X]
        exact congrArg (bmap p1 * ·) (MvPolynomial.aeval_X _ (Sum.inl s))
    have hpresB_surj : Function.Surjective presB := fun x => by
      obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.surj (Submonoid.powers Δ') x
      obtain ⟨k, hk⟩ := s.2
      have hk' : Δ' ^ k = s.1 := hk
      refine ⟨MvPolynomial.rename Sum.inl p * MvPolynomial.X (Sum.inr ()) ^ k, ?_⟩
      apply (hΔ'u.pow k).mul_right_cancel
      rw [map_mul, map_pow, hpresB_inl, show presB (MvPolynomial.X (Sum.inr ())) =
        IsLocalization.Away.invSelf (S := B) Δ' from MvPolynomial.aeval_X _ _,
        mul_assoc, ← mul_pow, mul_comm _ (bmap Δ'), IsLocalization.Away.mul_invSelf, one_pow,
        mul_one, ← map_pow, hk', hps]
    let mExt : Ideal (MvPolynomial (Θ ⊕ Unit) ℂ) :=
      RingHom.ker ((Ideal.Quotient.mk mB).comp presB.toRingHom)
    have hmExt_max : mExt.IsMaximal := by
      let _ : Field (B ⧸ mB) := Ideal.Quotient.field mB
      exact ker_isMaximal_of_surj ((Ideal.Quotient.mk mB).comp presB.toRingHom)
        (Ideal.Quotient.mk_surjective.comp hpresB_surj)
    obtain ⟨θext, hθext⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal (K := ℂ) hmExt_max
    let θ : Θ → ℂ := fun s => θext (Sum.inl s)
    have hmem_iff : ∀ p : R0, bmap p ∈ mB ↔ MvPolynomial.eval θ p = 0 := fun p => by
      have h1 : bmap p ∈ mB ↔ MvPolynomial.rename Sum.inl p ∈ mExt := by
        change bmap p ∈ mB ↔ Ideal.Quotient.mk mB (presB (MvPolynomial.rename Sum.inl p)) = 0
        rw [hpresB_inl, Ideal.Quotient.eq_zero_iff_mem]
      rw [h1, hθext, MvPolynomial.mem_vanishingIdeal_singleton_iff]
      change MvPolynomial.eval θext (MvPolynomial.rename Sum.inl p) = 0 ↔ _
      rw [MvPolynomial.eval_rename]; rfl
    have hθΔ' : MvPolynomial.eval θ Δ' ≠ 0 := fun h0 =>
      hmB_max.ne_top (Ideal.eq_top_of_isUnit_mem mB ((hmem_iff Δ').mpr h0) hΔ'u)
    have hθΔ : MvPolynomial.eval θ Δ ≠ 0 := fun h0 => hθΔ' (by simp [Δ', h0])
    refine ⟨θ, hθΔ, fun v => ?_⟩
    have hdiff_Aq : algebraMap A Aq
        (Ideal.Quotient.mk IΨ (MvPolynomial.X v - MvPolynomial.C (μ v))) ∈ RingHom.ker evAq := by
      change evAq (algebraMap A Aq _) = 0
      rw [IsLocalization.Away.lift_eq]
      change MvPolynomial.eval μ (MvPolynomial.X v - MvPolynomial.C (μ v)) = 0
      simp
    rw [← hcomap_eq, Ideal.mem_comap, IsLocalization.Away.lift_eq] at hdiff_Aq
    have hmul_mB : bmap (Num v - MvPolynomial.C (μ v) * Δ) ∈ mB := by
      have h1 := Ideal.mul_mem_right (bmap Δ) mB hdiff_Aq
      have h2 : φA (Ideal.Quotient.mk IΨ (MvPolynomial.X v - MvPolynomial.C (μ v))) * bmap Δ =
          bmap (Num v - MvPolynomial.C (μ v) * Δ) := by
        change φP (MvPolynomial.X v - MvPolynomial.C (μ v)) * bmap Δ = _
        rw [map_sub, sub_mul, show φP (MvPolynomial.X v) = bmap (Num v) * ↑hΔu.unit⁻¹ from
          MvPolynomial.aeval_X _ v, mul_assoc, IsUnit.val_inv_mul, mul_one,
          show φP (MvPolynomial.C (μ v)) = bmap (MvPolynomial.C (μ v)) from φP.commutes _,
          map_sub, map_mul]
      exact h2 ▸ h1
    have hev0 : MvPolynomial.eval θ (Num v - MvPolynomial.C (μ v) * Δ) = 0 :=
      (hmem_iff _).mp hmul_mB
    rw [map_sub, map_mul, MvPolynomial.eval_C, sub_eq_zero] at hev0
    exact (eq_div_iff hθΔ).mpr hev0.symm

end EtaleImage

/-! ### Section 2: Formal power series length, Artinian truncation, and polynomial bridge -/

section PowerSeriesBridge

private abbrev P6 : Type := MvPolynomial (Fin 6) ℂ
private abbrev R6 : Type := PowerSeriesRing 6
private noncomputable abbrev maxR6 : Ideal R6 := IsLocalRing.maximalIdeal R6
private abbrev T6 : Type := TruncatedRing 6 20

private def expDeg (α : Fin 6 →₀ ℕ) : ℕ := α.sum fun _ k => k

private lemma expDeg_add (α β : Fin 6 →₀ ℕ) : expDeg (α + β) = expDeg α + expDeg β :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

private lemma expDeg_single (i : Fin 6) (k : ℕ) : expDeg (Finsupp.single i k) = k := by
  simp [expDeg]

private lemma mem_maxR6_iff (f : R6) : f ∈ maxR6 ↔ MvPowerSeries.constantCoeff f = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
    isUnit_iff_ne_zero, not_not]

/-- A power series in `maxR6 ^ n` has zero coefficients in all degrees `< n`. -/
private lemma coeff_eq_zero_of_mem_maxR6_pow :
    ∀ {n : ℕ} {f : R6}, f ∈ maxR6 ^ n → ∀ α : Fin 6 →₀ ℕ, expDeg α < n →
      MvPowerSeries.coeff α f = 0
  | 0, _, _, _, hα => absurd hα (Nat.not_lt_zero _)
  | n + 1, f, hf, α, hα => by
    rw [pow_succ'] at hf
    refine Submodule.mul_induction_on hf (fun a ha b hb => ?_) (fun x y hx hy => ?_)
    · rw [MvPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun uv huv => ?_
      have hsum : expDeg uv.1 + expDeg uv.2 = expDeg α := by
        rw [← expDeg_add, (by simpa using huv : uv.1 + uv.2 = α)]
      by_cases h1 : uv.1 = 0
      · rw [h1]
        have ha0 : MvPowerSeries.coeff 0 a = 0 := (mem_maxR6_iff a).mp ha
        rw [ha0, zero_mul]
      · have hpos : 0 < expDeg uv.1 := by
          obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr h1
          have hle : uv.1 i ≤ expDeg uv.1 :=
            Finset.single_le_sum (f := fun j => uv.1 j) (fun _ _ => Nat.zero_le _) hi
          exact Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)) hle
        have h2 : expDeg uv.2 < n := by omega
        rw [coeff_eq_zero_of_mem_maxR6_pow hb uv.2 h2, mul_zero]
    · rw [map_add, hx, hy, add_zero]

/-- Conversely, any power series whose coefficients vanish in all degrees `< n` lies in `maxR6 ^ n`.
Proved by peeling off one variable at a time from each degree-`≥ n` monomial. -/
private lemma mem_maxR6_pow_of_coeff_eq_zero :
    ∀ (n : ℕ) (f : R6), (∀ α : Fin 6 →₀ ℕ, expDeg α < n → MvPowerSeries.coeff α f = 0) →
      f ∈ maxR6 ^ n
  | 0, _, _ => by simp
  | n + 1, f, hf => by
    have hcoeff_X_mul : ∀ (i : Fin 6) (φ : R6) (β : Fin 6 →₀ ℕ),
        MvPowerSeries.coeff (β + Finsupp.single i 1) (MvPowerSeries.X i * φ) =
          MvPowerSeries.coeff β φ := fun i φ β => by
      rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single (Finsupp.single i 1, β)]
      · simp [MvPowerSeries.coeff_X]
      · intro uv huv hne
        rw [MvPowerSeries.coeff_X]
        by_cases h1 : uv.1 = Finsupp.single i 1
        · exfalso; apply hne
          have h2 : uv.1 + uv.2 = β + Finsupp.single i 1 := by simpa using huv
          have h3 : uv.2 = β := add_left_cancel (a := Finsupp.single i 1)
            (by calc Finsupp.single i 1 + uv.2 = uv.1 + uv.2 := by rw [h1]
              _ = Finsupp.single i 1 + β := by rw [h2, add_comm])
          exact Prod.ext h1 h3
        · rw [if_neg h1, zero_mul]
      · intro hnot
        exact absurd (by simp [add_comm] : (Finsupp.single i 1, β) ∈ _) hnot
    let g : Fin 6 → R6 := fun i β =>
      if (∀ j : Fin 6, j < i → β j = 0) then
        MvPowerSeries.coeff (β + Finsupp.single i 1) f
      else 0
    have hf_eq : f = ∑ i : Fin 6, MvPowerSeries.X i * g i := by
      ext α
      rw [map_sum]
      by_cases hα0 : α = 0
      · subst hα0
        rw [hf 0 (by simp [expDeg])]
        refine (Finset.sum_eq_zero fun i _ => ?_).symm
        rw [MvPowerSeries.coeff_zero_X_mul]
      · have hne : (Finset.univ.filter fun i : Fin 6 => 0 < α i).Nonempty := by
          obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hα0
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)⟩⟩
        let i0 : Fin 6 := Finset.min' _ hne
        have hi0_pos : 0 < α i0 := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
        have hi0_min : ∀ j : Fin 6, j < i0 → α j = 0 := fun j hj => by
          by_contra hne0
          have hmem : j ∈ Finset.univ.filter (fun i : Fin 6 => 0 < α i) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne0⟩
          exact not_le_of_gt hj (Finset.min'_le _ j hmem)
        rw [Finset.sum_eq_single i0]
        · let β : Fin 6 →₀ ℕ := α - Finsupp.single i0 1
          have hβα : β + Finsupp.single i0 1 = α := by
            ext j
            simp only [β, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
            by_cases hj : i0 = j
            · subst hj; simp; omega
            · simp [hj]
          rw [← hβα, hcoeff_X_mul]
          have hβmin : ∀ j : Fin 6, j < i0 → β j = 0 := fun j hj => by
            have hij : i0 ≠ j := ne_of_gt hj
            simp [β, hij, hi0_min j hj]
          have hgval : MvPowerSeries.coeff β (g i0) =
              if (∀ j : Fin 6, j < i0 → β j = 0) then
                MvPowerSeries.coeff (β + Finsupp.single i0 1) f else 0 := rfl
          rw [hgval, if_pos hβmin]
        · intro i _ hii0
          by_cases hpos : 0 < α i
          · have hi0_lt : i0 < i := lt_of_le_of_ne
              (Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)) hii0.symm
            let β : Fin 6 →₀ ℕ := α - Finsupp.single i 1
            have hβα : β + Finsupp.single i 1 = α := by
              ext j
              simp only [β, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
              by_cases hj : i = j
              · subst hj; simp; omega
              · simp [hj]
            rw [← hβα, hcoeff_X_mul]
            change (if (∀ j : Fin 6, j < i → β j = 0) then _ else 0) = 0
            refine if_neg fun hall => ?_
            have h0 := hall i0 hi0_lt
            have hij : i ≠ i0 := ne_of_gt hi0_lt
            simp only [β, Finsupp.tsub_apply, Finsupp.single_apply, if_neg hij, tsub_zero] at h0
            omega
          · have hαi : α i = 0 := by omega
            rw [MvPowerSeries.coeff_mul]
            refine Finset.sum_eq_zero fun uv huv => ?_
            rw [MvPowerSeries.coeff_X]
            by_cases h1 : uv.1 = Finsupp.single i 1
            · exfalso
              have := congrArg (fun γ : Fin 6 →₀ ℕ => γ i) (by simpa using huv : uv.1 + uv.2 = α)
              simp [h1, hαi] at this
            · rw [if_neg h1, zero_mul]
        · intro h; exact absurd (Finset.mem_univ i0) h
    rw [hf_eq, pow_succ']
    refine Submodule.sum_mem _ fun i _ => Submodule.mul_mem_mul ?_ ?_
    · rw [mem_maxR6_iff, MvPowerSeries.constantCoeff_X]
    · refine mem_maxR6_pow_of_coeff_eq_zero n (g i) fun β hβ => ?_
      change (if (∀ j : Fin 6, j < i → β j = 0) then
        MvPowerSeries.coeff (β + Finsupp.single i 1) f else 0) = 0
      split_ifs
      · exact hf _ (by rw [expDeg_add, expDeg_single]; omega)
      · rfl

private lemma mem_maxR6_pow_iff (n : ℕ) (f : R6) :
    f ∈ maxR6 ^ n ↔ ∀ α : Fin 6 →₀ ℕ, expDeg α < n → MvPowerSeries.coeff α f = 0 :=
  ⟨fun hf => coeff_eq_zero_of_mem_maxR6_pow hf, mem_maxR6_pow_of_coeff_eq_zero n f⟩

/-- Finite set of all exponents `α : Fin 6 →₀ ℕ` with `expDeg α < n`, built recursively without
enumerating `Fin 6 → Fin n`. -/
private noncomputable def expBelow : ℕ → Finset (Fin 6 →₀ ℕ)
  | 0 => ∅
  | 1 => {0}
  | n + 2 =>
      expBelow (n + 1) ∪
        (expBelow (n + 1)).biUnion fun β =>
          Finset.univ.image fun i : Fin 6 => β + Finsupp.single i 1

private lemma mem_expBelow_iff : ∀ (n : ℕ) (α : Fin 6 →₀ ℕ), α ∈ expBelow n ↔ expDeg α < n
  | 0, α => by simp [expBelow]
  | 1, α => by
    simp only [expBelow, Finset.mem_singleton, Nat.lt_one_iff]
    refine ⟨fun h => by simp [h, expDeg], fun h => ?_⟩
    by_contra hne
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
    have hle : α i ≤ expDeg α :=
      Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _) hi
    have hpos : 0 < α i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    omega
  | n + 2, α => by
    simp only [expBelow, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
      true_and, mem_expBelow_iff (n + 1)]
    constructor
    · rintro (h | ⟨β, hβ, i, rfl⟩)
      · omega
      · rw [expDeg_add, expDeg_single]; omega
    · intro h
      by_cases hlt : expDeg α < n + 1
      · exact Or.inl hlt
      · right
        have hne : α ≠ 0 := fun h0 => by simp [h0, expDeg] at hlt
        obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
        have hpos : 0 < α i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
        let β : Fin 6 →₀ ℕ := α - Finsupp.single i 1
        have hβα : β + Finsupp.single i 1 = α := by
          ext j; by_cases hj : i = j
          · subst hj; simp only [β, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
            omega
          · simp [β, hj]
        refine ⟨β, ?_, i, hβα⟩
        have := congrArg expDeg hβα; rw [expDeg_add, expDeg_single] at this; omega

/-- Truncating a power series to a polynomial of total degree `< n` does not change its class modulo
`maxR6 ^ n`. -/
private noncomputable def truncPoly (n : ℕ) (f : R6) : P6 :=
  ∑ α ∈ expBelow n, MvPolynomial.monomial α (MvPowerSeries.coeff α f)

private lemma sub_truncPoly_mem_maxR6_pow (n : ℕ) (f : R6) :
    f - (truncPoly n f : R6) ∈ maxR6 ^ n := by
  rw [mem_maxR6_pow_iff]
  intro α hα
  have hmem : α ∈ expBelow n := (mem_expBelow_iff n α).mpr hα
  rw [map_sub, MvPolynomial.coeff_coe, truncPoly, MvPolynomial.coeff_sum, Finset.sum_eq_single α]
  · simp
  · intro β _ hβα; rw [MvPolynomial.coeff_monomial, if_neg hβα]
  · intro h; exact absurd hmem h

/-- For finite-length `R6`-modules, `R6`-length equals `ℂ`-length and `maxR6 ^ n`
annihilates `M`. -/
private lemma length_R6_eq_length_C_and_ann :
    ∀ (n : ℕ) {M : Type} [AddCommGroup M] [Module R6 M] [Module ℂ M] [IsScalarTower ℂ R6 M],
      Module.length R6 M = (n : ℕ∞) →
        Module.length ℂ M = (n : ℕ∞) ∧ ∀ f ∈ maxR6 ^ n, ∀ x : M, f • x = 0
  | 0, M, _, _, _, _, hlen => by
    have _ : Subsingleton M := Module.length_eq_zero_iff.mp hlen
    exact ⟨Module.length_eq_zero, fun _ _ _ => Subsingleton.elim _ _⟩
  | n + 1, M, _, _, _, _, hlen => by
    have _ : Nontrivial M := by
      rw [← not_subsingleton_iff_nontrivial]
      intro hs
      have h0 : Module.length R6 M = 0 := Module.length_eq_zero
      rw [h0] at hlen
      exact (by norm_cast at hlen : False)
    have _ : IsArtinian R6 M :=
      (isFiniteLength_iff_isNoetherian_isArtinian.mp
        (Module.length_ne_top_iff.mp (by rw [hlen]; exact ENat.natCast_ne_top _))).2
    have hne_set : { N : Submodule R6 M | N ≠ ⊥ }.Nonempty := ⟨⊤, top_ne_bot⟩
    obtain ⟨S, hSne, hSmin⟩ := IsArtinian.set_has_minimal { N : Submodule R6 M | N ≠ ⊥ } hne_set
    have _ : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hSne
    have _ : IsSimpleModule R6 S := by
      rw [isSimpleModule_iff]
      refine ⟨fun K => ?_⟩
      by_cases hK : K = ⊥
      · exact Or.inl hK
      · right
        let K' : Submodule R6 M := Submodule.map S.subtype K
        have hK'ne : K' ≠ ⊥ := fun h0 => hK (by
          ext x
          simp only [Submodule.mem_bot]
          refine ⟨fun hx => ?_, fun hx => hx.symm ▸ K.zero_mem⟩
          have : (x : M) ∈ K' := ⟨x, hx, rfl⟩
          rw [h0, Submodule.mem_bot] at this
          exact Subtype.ext this)
        have hK'le : K' ≤ S := by rintro _ ⟨x, _, rfl⟩; exact x.2
        have hK'eq : K' = S := by
          by_contra hne
          exact hSmin K' hK'ne (lt_of_le_of_ne hK'le hne)
        ext x
        refine ⟨fun _ => trivial, fun _ => ?_⟩
        have hxK' : (x : M) ∈ K' := hK'eq.symm ▸ x.2
        obtain ⟨y, hy, hyx⟩ := hxK'
        exact (Subtype.ext hyx : y = x) ▸ hy
    have hS_len : Module.length R6 S = 1 := Module.length_eq_one R6 S
    obtain ⟨s0, hs0⟩ := exists_ne (0 : S)
    let toS : R6 →ₗ[R6] S := LinearMap.toSpanSingleton R6 S s0
    have htoS_surj : Function.Surjective toS := by
      have hne_range : LinearMap.range toS ≠ ⊥ := fun h0 => hs0 (by
        have : toS 1 ∈ LinearMap.range toS := ⟨1, rfl⟩
        rw [h0, Submodule.mem_bot] at this
        simpa [toS] using this)
      have htop : LinearMap.range toS = ⊤ :=
        (eq_bot_or_eq_top (LinearMap.range toS)).resolve_left hne_range
      exact LinearMap.range_eq_top.mp htop
    have hker_max : Ideal.IsMaximal (LinearMap.ker toS) := by

      rw [Ideal.isMaximal_iff]
      refine ⟨fun h1 => hs0 (by simpa [toS] using h1), fun J r hle hrnot hrJ => ?_⟩
      let K : Submodule R6 S := Submodule.map toS J
      have hKne : K ≠ ⊥ := fun h0 => hrnot (by
        have : toS r ∈ K := ⟨r, hrJ, rfl⟩
        rw [h0, Submodule.mem_bot] at this
        exact this)
      have hKtop : K = ⊤ := (eq_bot_or_eq_top K).resolve_left hKne
      obtain ⟨r', hr'J, hr'1⟩ : toS 1 ∈ K := hKtop.symm ▸ trivial
      have hdiff : 1 - r' ∈ LinearMap.ker toS := by rw [LinearMap.mem_ker, map_sub, hr'1, sub_self]
      have := J.add_mem (hle hdiff) hr'J
      rwa [sub_add_cancel] at this
    have hker_eq : LinearMap.ker toS = maxR6 := IsLocalRing.eq_maximalIdeal hker_max
    have hS_ann : ∀ m ∈ maxR6, ∀ x : S, m • x = 0 := by
      intro m hm x
      obtain ⟨r, rfl⟩ := htoS_surj x
      change m • (r • s0) = 0
      rw [← mul_smul, mul_comm, mul_smul]
      have hm0 : m • s0 = 0 := by
        have : m ∈ LinearMap.ker toS := hker_eq.symm ▸ hm
        exact this
      rw [hm0, smul_zero]
    have hS_Clen : Module.length ℂ S = 1 := by
      let linC : ℂ →ₗ[ℂ] S :=
        { toFun := fun c => c • s0
          map_add' := fun c1 c2 => add_smul c1 c2 s0
          map_smul' := fun c1 c2 => by simp [mul_smul] }
      have hbij : Function.Bijective linC := by
        refine ⟨fun c1 c2 h => ?_, fun x => ?_⟩
        · by_contra hne
          have hsub : (c1 - c2) • s0 = 0 := by
            have heq : c1 • s0 = c2 • s0 := h
            have : (c1 - c2) • s0 + c2 • s0 = c2 • s0 := by rw [← add_smul, sub_add_cancel, heq]
            exact add_right_cancel (by rwa [zero_add] : (c1 - c2) • s0 + c2 • s0 = 0 + c2 • s0)
          have : s0 = 0 := by
            have := congrArg ((c1 - c2)⁻¹ • ·) hsub
            rwa [← mul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul, smul_zero] at this
          exact hs0 this
        · obtain ⟨r, rfl⟩ := htoS_surj x
          let c : ℂ := MvPowerSeries.constantCoeff r
          refine ⟨c, ?_⟩
          have hrm : r - MvPowerSeries.C c ∈ maxR6 := by
            rw [mem_maxR6_iff, map_sub, MvPowerSeries.constantCoeff_C, sub_self]
          have h0 : r • s0 = (MvPowerSeries.C c : R6) • s0 := by
            have := hS_ann _ hrm s0
            have hadd : (r - MvPowerSeries.C c) • s0 + (MvPowerSeries.C c : R6) • s0 = r • s0 := by
              rw [← add_smul, sub_add_cancel]
            rw [this, zero_add] at hadd; exact hadd.symm
          have hc : (MvPowerSeries.C c : R6) • s0 = c • s0 := algebraMap_smul R6 c s0
          change c • s0 = r • s0
          rw [hc] at h0
          exact h0.symm
      rw [← (LinearEquiv.ofBijective linC hbij).length_eq, Module.length_eq_finrank,
        Module.finrank_self, Nat.cast_one]
    have hexact_R := Module.length_eq_add_of_exact S.subtype S.mkQ
      (Submodule.subtype_injective S) (Submodule.mkQ_surjective S) (LinearMap.exact_subtype_mkQ S)
    rw [hlen, hS_len] at hexact_R
    have hQ_len : Module.length R6 (M ⧸ S) = (n : ℕ∞) := by
      cases hq : Module.length R6 (M ⧸ S) with
      | top => rw [hq] at hexact_R; exact absurd hexact_R (ENat.natCast_ne_top _)
      | coe m =>
        rw [hq] at hexact_R
        have : (n + 1 : ℕ) = 1 + m := by norm_cast at hexact_R
        exact congrArg (fun k : ℕ => (k : ℕ∞)) (by omega)
    let S_C : Submodule ℂ M := S.restrictScalars ℂ
    let _ : Module ℂ (M ⧸ S) := Submodule.Quotient.module' S
    have _ : IsScalarTower ℂ R6 (M ⧸ S) :=
      { smul_assoc := fun c r q => by
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S q
          exact congrArg (Submodule.Quotient.mk (p := S)) (smul_assoc c r x) }
    obtain ⟨hQ_Clen, hQ_ann⟩ := length_R6_eq_length_C_and_ann n hQ_len
    refine ⟨?_, ?_⟩
    · have hexact_C := Module.length_eq_add_of_exact S_C.subtype S_C.mkQ
        (Submodule.subtype_injective S_C) (Submodule.mkQ_surjective S_C)
        (LinearMap.exact_subtype_mkQ S_C)
      have hSC_len : Module.length ℂ S_C = 1 := hS_Clen
      have hQC_len : Module.length ℂ (M ⧸ S_C) = (n : ℕ∞) := hQ_Clen
      rw [hexact_C, hSC_len, hQC_len]
      push_cast; ring
    · intro f hf x
      rw [pow_succ'] at hf
      refine Submodule.mul_induction_on hf (fun a ha b hb => ?_)
        (fun f1 f2 h1 h2 => by rw [add_smul, h1, h2, add_zero])
      rw [mul_smul]
      have hbx : b • x ∈ S := by
        rw [← Submodule.Quotient.mk_eq_zero]
        exact hQ_ann b hb (Submodule.Quotient.mk x)
      exact congrArg Subtype.val (hS_ann a ha ⟨b • x, hbx⟩)

/-- Every `I : PunctualHilb 6 n` contains `maxR6 ^ n` and has `Module.finrank ℂ (R6 ⧸ I.1) = n`. -/
private lemma punctualHilb_spec {n : ℕ} (I : PunctualHilb 6 n) :
    maxR6 ^ n ≤ I.1 ∧ FiniteDimensional ℂ (R6 ⧸ I.1) ∧ Module.finrank ℂ (R6 ⧸ I.1) = n := by
  obtain ⟨hClen, hann⟩ := length_R6_eq_length_C_and_ann n I.2
  have hle : maxR6 ^ n ≤ I.1 := fun f hf => by
    have h0 := hann f hf (Ideal.Quotient.mk I.1 1)
    change Ideal.Quotient.mk I.1 (f * 1) = 0 at h0
    rwa [mul_one, Ideal.Quotient.eq_zero_iff_mem] at h0
  have _ : IsNoetherian ℂ (R6 ⧸ I.1) :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp
      (Module.length_ne_top_iff.mp (by rw [hClen]; exact ENat.natCast_ne_top _))).1
  have hfd : FiniteDimensional ℂ (R6 ⧸ I.1) := inferInstance
  rw [Module.length_eq_finrank] at hClen
  exact ⟨hle, hfd, by exact_mod_cast hClen⟩

/-- Conversely, an ideal `I` of `R6` with `FiniteDimensional ℂ (R6 ⧸ I)` and `finrank ℂ = n` lies
in `PunctualHilb 6 n`. -/
private lemma length_R6_eq_of_finrank {n : ℕ} (I : Ideal R6)
    [FiniteDimensional ℂ (R6 ⧸ I)] (hfin : Module.finrank ℂ (R6 ⧸ I) = n) :
    Module.length R6 (R6 ⧸ I) = (n : ℕ∞) := by
  have hClen : Module.length ℂ (R6 ⧸ I) = (n : ℕ∞) := by
    rw [Module.length_eq_finrank, hfin]
  have hle : Module.length R6 (R6 ⧸ I) ≤ Module.length ℂ (R6 ⧸ I) := by
    rw [Module.length_eq_height, Module.length_eq_height]
    let f : Submodule R6 (R6 ⧸ I) → Submodule ℂ (R6 ⧸ I) := fun N => N.restrictScalars ℂ
    have hstrict : StrictMono f := fun N1 N2 hlt =>
      lt_of_le_of_ne hlt.le fun heq =>
        ne_of_lt hlt (SetLike.ext fun x => SetLike.ext_iff.mp heq x)
    exact Order.height_le_height_apply_of_strictMono f hstrict ⊤
  cases hR : Module.length R6 (R6 ⧸ I) with
  | top =>
    rw [hR, hClen] at hle
    exact absurd hle (not_le_of_gt (ENat.natCast_lt_top n))
  | coe m =>
    have hm := (length_R6_eq_length_C_and_ann m hR).1
    rw [hClen] at hm
    exact hm.symm

/-- Canonical `ℂ`-algebra isomorphism `R6 ⧸ I ≃ₐ[ℂ] P6 ⧸ (I.comap coe)` whenever `maxR6 ^ n ≤ I`. -/
private noncomputable def quotPowerSeriesAlgEquiv {n : ℕ}
    (I : Ideal R6) (hI : maxR6 ^ n ≤ I) :
    (P6 ⧸ Ideal.comap (MvPolynomial.coeToMvPowerSeries.ringHom (R := ℂ) (σ := Fin 6)) I) ≃ₐ[ℂ]
      (R6 ⧸ I) := by
  let coeAlg : P6 →ₐ[ℂ] R6 := MvPolynomial.coeToMvPowerSeries.algHom ℂ
  have hcoe : ∀ p : P6, coeAlg p = (p : R6) := fun p => by
    rw [MvPolynomial.coeToMvPowerSeries.algHom_apply]
    ext α; simp
  let toR : P6 →ₐ[ℂ] R6 ⧸ I := (Ideal.Quotient.mkₐ ℂ I).comp coeAlg
  have hker : RingHom.ker toR =
      Ideal.comap (MvPolynomial.coeToMvPowerSeries.ringHom (R := ℂ) (σ := Fin 6)) I := by
    ext p
    change Ideal.Quotient.mk I (coeAlg p) = 0 ↔ (p : R6) ∈ I
    rw [hcoe, Ideal.Quotient.eq_zero_iff_mem]
  have hsurj : Function.Surjective toR := fun q => by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨truncPoly n f, ?_⟩
    change Ideal.Quotient.mk I (coeAlg (truncPoly n f)) = Ideal.Quotient.mk I f
    rw [hcoe]; symm; rw [Ideal.Quotient.eq]
    exact hI (sub_truncPoly_mem_maxR6_pow n f)
  exact (Ideal.quotientEquivAlgOfEq ℂ hker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective hsurj)

/-- Conversely, from a polynomial ideal `J` containing all monomials of degree `≥ 20`, lifting
along `truncPoly 20` defines an ideal `I` of `R6` with `maxR6 ^ 20 ≤ I` and `I.comap coe = J`. -/
private lemma exists_powerSeriesIdeal_of_polyIdeal (J : Ideal P6)
    (hJ : ∀ α : Fin 6 →₀ ℕ, 20 ≤ expDeg α → MvPolynomial.monomial α 1 ∈ J) :
    ∃ I : Ideal R6, maxR6 ^ 20 ≤ I ∧
      Ideal.comap (MvPolynomial.coeToMvPowerSeries.ringHom (R := ℂ) (σ := Fin 6)) I = J := by
  have hJ_mem : ∀ p : P6, (∀ α, expDeg α < 20 → MvPolynomial.coeff α p = 0) → p ∈ J := by
    intro p hp
    rw [p.as_sum]
    refine Submodule.sum_mem J fun α hα => ?_
    have hdeg : 20 ≤ expDeg α := by
      by_contra hlt
      exact Finsupp.mem_support_iff.mp hα (hp α (by omega))
    have heq : MvPolynomial.monomial α (MvPolynomial.coeff α p) =
        MvPolynomial.C (MvPolynomial.coeff α p) * MvPolynomial.monomial α 1 := by
      simp [MvPolynomial.C_mul_monomial]
    rw [heq]
    exact J.mul_mem_left _ (hJ α hdeg)
  let I : Ideal R6 :=
    { carrier := { f : R6 | truncPoly 20 f ∈ J }
      add_mem' := fun {f1 f2} h1 h2 => by
        have heq : truncPoly 20 (f1 + f2) = truncPoly 20 f1 + truncPoly 20 f2 := by
          simp [truncPoly, map_add, Finset.sum_add_distrib]
        change truncPoly 20 (f1 + f2) ∈ J
        rw [heq]; exact J.add_mem h1 h2
      zero_mem' := by
        change truncPoly 20 0 ∈ J
        have : truncPoly 20 0 = 0 := by simp [truncPoly]
        rw [this]; exact J.zero_mem
      smul_mem' := fun r f hf => by
        change truncPoly 20 (r * f) ∈ J
        have hdiff : truncPoly 20 (r * f) - truncPoly 20 r * truncPoly 20 f ∈ J := by
          refine hJ_mem _ fun α hα => ?_
          have h1 := coeff_eq_zero_of_mem_maxR6_pow
            (sub_truncPoly_mem_maxR6_pow 20 (r * f)) α hα
          have h2 : r * f - ((truncPoly 20 r * truncPoly 20 f : P6) : R6) ∈ maxR6 ^ 20 := by
            have hr := sub_truncPoly_mem_maxR6_pow 20 r
            have hf' := sub_truncPoly_mem_maxR6_pow 20 f
            have hid : r * f - ((truncPoly 20 r * truncPoly 20 f : P6) : R6) =
                (r - (truncPoly 20 r : R6)) * f +
                (truncPoly 20 r : R6) * (f - (truncPoly 20 f : R6)) := by
              have hm : ((truncPoly 20 r * truncPoly 20 f : P6) : R6) =
                  (truncPoly 20 r : R6) * (truncPoly 20 f : R6) :=
                MvPolynomial.coe_mul (truncPoly 20 r) (truncPoly 20 f)
              rw [hm, sub_mul, mul_sub]; ring
            rw [hid]
            exact (maxR6 ^ 20).add_mem ((maxR6 ^ 20).mul_mem_right _ hr)
              ((maxR6 ^ 20).mul_mem_left _ hf')
          have h3 := coeff_eq_zero_of_mem_maxR6_pow h2 α hα
          rw [map_sub, MvPolynomial.coeff_coe] at h1 h3
          rw [MvPolynomial.coeff_sub, (sub_eq_zero.mp h1).symm, ← sub_eq_zero.mp h3, sub_self]
        have hmul : truncPoly 20 r * truncPoly 20 f ∈ J := J.mul_mem_left _ hf
        simpa using J.add_mem hdiff hmul }
  refine ⟨I, fun f hf => ?_, ?_⟩
  · change truncPoly 20 f ∈ J
    have h0 : truncPoly 20 f = 0 := Finset.sum_eq_zero fun α hα => by
      rw [coeff_eq_zero_of_mem_maxR6_pow hf α ((mem_expBelow_iff 20 α).mp hα), map_zero]
    rw [h0]; exact J.zero_mem
  · ext p
    change truncPoly 20 (p : R6) ∈ J ↔ p ∈ J
    have hdiff : p - truncPoly 20 (p : R6) ∈ J := hJ_mem _ fun α hα => by
      have h1 := coeff_eq_zero_of_mem_maxR6_pow
        (sub_truncPoly_mem_maxR6_pow 20 (p : R6)) α hα
      simpa [map_sub, MvPolynomial.coeff_coe] using h1
    exact ⟨fun h => by simpa using J.add_mem hdiff h,
      fun h => by simpa using J.sub_mem h hdiff⟩

/-- The images of distinct monomials of degree `< 20` form a `ℂ`-linearly independent family in
`T6 = R6 ⧸ maxR6 ^ 20`, and `T6` is finite-dimensional over `ℂ`. -/
private lemma monomials_lt20_basis :
    FiniteDimensional ℂ T6 ∧
    ∀ {ι : Type} (α : ι → (Fin 6 →₀ ℕ)), Function.Injective α →
      (∀ i : ι, expDeg (α i) < 20) →
      LinearIndependent ℂ (fun i : ι =>
        Ideal.Quotient.mk (maxR6 ^ 20) ((MvPolynomial.monomial (α i) (1 : ℂ) : P6) : R6)) := by
  let S : Finset (Fin 6 →₀ ℕ) := expBelow 20
  have hspan : Submodule.span ℂ
      (Set.range fun α : S =>
        Ideal.Quotient.mk (maxR6 ^ 20) ((MvPolynomial.monomial α.1 (1 : ℂ) : P6) : R6)) = ⊤ := by
    rw [eq_top_iff]
    rintro q -
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    have heq : Ideal.Quotient.mk (maxR6 ^ 20) f =
        Ideal.Quotient.mk (maxR6 ^ 20) (truncPoly 20 f : R6) :=
      Ideal.Quotient.eq.mpr (sub_truncPoly_mem_maxR6_pow 20 f)
    rw [heq, truncPoly]
    have hsum : Ideal.Quotient.mk (maxR6 ^ 20)
        ((∑ α ∈ S, MvPolynomial.monomial α (MvPowerSeries.coeff α f) : P6) : R6) =
        ∑ α : S, MvPowerSeries.coeff α.1 f •
          Ideal.Quotient.mk (maxR6 ^ 20) ((MvPolynomial.monomial α.1 (1 : ℂ) : P6) : R6) := by
      rw [← Finset.sum_attach S]
      simp only [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hm : MvPolynomial.coeToMvPowerSeries.ringHom
          (MvPolynomial.monomial α.1 (MvPowerSeries.coeff α.1 f)) =
          MvPowerSeries.coeff α.1 f •
            MvPolynomial.coeToMvPowerSeries.ringHom (MvPolynomial.monomial α.1 (1 : ℂ)) := by
        ext β
        simp [MvPowerSeries.coeff_monomial]
      rw [hm]; exact map_smul (Ideal.Quotient.mkₐ ℂ (maxR6 ^ 20)) _ _
    rw [hsum]
    exact Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)
  refine ⟨Module.finite_def.mpr
    ⟨(Set.finite_range _).toFinset, by simpa using hspan⟩, ?_⟩
  intro ι α hinj hlt
  rw [linearIndependent_iff']
  intro s c hc i hi
  have hmem : (∑ j ∈ s, c j • ((MvPolynomial.monomial (α j) (1 : ℂ) : P6) : R6)) ∈ maxR6 ^ 20 := by
    have hc' : Ideal.Quotient.mk (maxR6 ^ 20)
        (∑ j ∈ s, c j • ((MvPolynomial.monomial (α j) (1 : ℂ) : P6) : R6)) = 0 := by
      rw [map_sum, ← hc]
      exact Finset.sum_congr rfl fun j _ => map_smul (Ideal.Quotient.mkₐ ℂ (maxR6 ^ 20)) _ _
    exact Ideal.Quotient.eq_zero_iff_mem.mp hc'
  have h0 := coeff_eq_zero_of_mem_maxR6_pow hmem (α i) (hlt i)
  rw [map_sum] at h0
  simp only [LinearMap.map_smul, smul_eq_mul, MvPolynomial.coeff_coe,
    MvPolynomial.coeff_monomial] at h0
  rw [Finset.sum_eq_single i] at h0
  · simpa using h0
  · intro j _ hji; rw [if_neg (fun h => hji (hinj h)), mul_zero]
  · intro h; exact absurd hi h

end PowerSeriesBridge

/-! ### Section 3: The Pasch octahedron algebra and its 112-dimensional tangent bound -/

section PaschOctahedron

/-- The antipodal fixed-point-free involution on `Fin 6`: `0 ↔ 3, 1 ↔ 5, 2 ↔ 4`. -/
private def anti : Fin 6 → Fin 6
  | 0 => 3 | 1 => 5 | 2 => 4 | 3 => 0 | 4 => 2 | 5 => 1

/-- The four alternate octahedron faces (Pasch configuration)
`{{0, 1, 2}, {0, 4, 5}, {1, 3, 4}, {2, 3, 5}}`, encoded by the partial third-vertex map. -/
private def third : Fin 6 → Fin 6 → Option (Fin 6)
  | 0, 1 => some 2 | 1, 0 => some 2 | 0, 2 => some 1 | 2, 0 => some 1
  | 1, 2 => some 0 | 2, 1 => some 0
  | 0, 4 => some 5 | 4, 0 => some 5 | 0, 5 => some 4 | 5, 0 => some 4
  | 4, 5 => some 0 | 5, 4 => some 0
  | 1, 3 => some 4 | 3, 1 => some 4 | 1, 4 => some 3 | 4, 1 => some 3
  | 3, 4 => some 1 | 4, 3 => some 1
  | 2, 3 => some 5 | 3, 2 => some 5 | 2, 5 => some 3 | 5, 2 => some 3
  | 3, 5 => some 2 | 5, 3 => some 2
  | _, _ => none

/-- One chosen Pasch face `{i, (chosenPair i).1, (chosenPair i).2}` through each vertex `i`. -/
private def chosenPair : Fin 6 → Fin 6 × Fin 6
  | 0 => (1, 2) | 1 => (0, 2) | 2 => (0, 1)
  | 3 => (1, 4) | 4 => (1, 3) | 5 => (0, 4)

private lemma anti_ne (i : Fin 6) : anti i ≠ i := by
  fin_cases i <;> simp [anti]

private lemma anti_anti (i : Fin 6) : anti (anti i) = i := by
  fin_cases i <;> rfl

private lemma third_symm (u v : Fin 6) : third u v = third v u := by
  fin_cases u <;> fin_cases v <;> rfl

private lemma third_none_iff (u v : Fin 6) : third u v = none ↔ v = u ∨ v = anti u := by
  fin_cases u <;> fin_cases v <;> simp [third, anti]

private lemma third_some_spec {u v w : Fin 6} (h : third u v = some w) :
    u ≠ v ∧ w ≠ u ∧ w ≠ v ∧ third v w = some u ∧ third w u = some v := by
  fin_cases u <;> fin_cases v <;> simp [third] at h <;> subst h <;> simp [third]

private lemma third_anti_left {u v w : Fin 6} (h : third u v = some w) :
    third (anti u) v = some (anti w) := by
  fin_cases u <;> fin_cases v <;> simp [third] at h <;> subst h <;> rfl

private lemma chosenPair_spec (i : Fin 6) :
    (chosenPair i).1 < (chosenPair i).2 ∧
    third (chosenPair i).1 (chosenPair i).2 = some i := by
  fin_cases i <;> simp [chosenPair, third]

/-- Index type for the 20 standard monomials `1, X_i, X_i^2, X_i^3, X_0^4`. -/
private inductive BIdx : Type
  | one : BIdx
  | x1 : Fin 6 → BIdx
  | x2 : Fin 6 → BIdx
  | x3 : Fin 6 → BIdx
  | x4 : BIdx
  deriving DecidableEq

private def bidxEquivFin20 : BIdx ≃ Fin 20 where
  toFun
    | .one => ⟨0, by omega⟩
    | .x1 i => ⟨1 + i.1, by omega⟩
    | .x2 i => ⟨7 + i.1, by omega⟩
    | .x3 i => ⟨13 + i.1, by omega⟩
    | .x4 => ⟨19, by omega⟩
  invFun r :=
    if h1 : r.1 = 0 then .one
    else if h2 : r.1 < 7 then .x1 ⟨r.1 - 1, by omega⟩
    else if h3 : r.1 < 13 then .x2 ⟨r.1 - 7, by omega⟩
    else if h4 : r.1 < 19 then .x3 ⟨r.1 - 13, by omega⟩
    else .x4
  left_inv b := by
    cases b with
    | one => rfl
    | x1 i => fin_cases i <;> rfl
    | x2 i => fin_cases i <;> rfl
    | x3 i => fin_cases i <;> rfl
    | x4 => rfl
  right_inv r := by
    ext
    by_cases h1 : r.1 = 0
    · simp [h1]
    · by_cases h2 : r.1 < 7
      · simp [h1, h2]; omega
      · by_cases h3 : r.1 < 13
        · simp [h1, h2, h3]; omega
        · by_cases h4 : r.1 < 19
          · simp [h1, h2, h3, h4]; omega
          · simp [h1, h2, h3, h4]; omega

private instance : Fintype BIdx := Fintype.ofEquiv (Fin 20) bidxEquivFin20.symm

/-- Gorenstein duality involution on `BIdx`: `one ↔ x4`, `x1 i ↔ x3 i`, `x2 i ↔ x2 i`. -/
private def bidxDual : BIdx → BIdx
  | .one => .x4
  | .x1 i => .x3 i
  | .x2 i => .x2 i
  | .x3 i => .x1 i
  | .x4 => .one

private lemma bidxDual_invol (r : BIdx) : bidxDual (bidxDual r) = r := by
  cases r <;> rfl

private noncomputable def bidxExp : BIdx → (Fin 6 →₀ ℕ)
  | .one => 0
  | .x1 i => Finsupp.single i 1
  | .x2 i => Finsupp.single i 2
  | .x3 i => Finsupp.single i 3
  | .x4 => Finsupp.single 0 4

private noncomputable def B0 (r : BIdx) : P6 := MvPolynomial.monomial (bidxExp r) 1

/-- Index types for unordered pairs, ordered distinct pairs, nonzero vertices, and triples. -/
private abbrev UPair : Type := { p : Fin 6 × Fin 6 // p.1 < p.2 }
private abbrev DPair : Type := { p : Fin 6 × Fin 6 // p.1 ≠ p.2 }
private abbrev NzFin6 : Type := { i : Fin 6 // i ≠ 0 }
private abbrev UTriple : Type := { t : Fin 6 × Fin 6 × Fin 6 // t.1 < t.2.1 ∧ t.2.1 < t.2.2 }

private def mkUPair {u v : Fin 6} (h : u ≠ v) : UPair :=
  if hlt : u < v then ⟨(u, v), hlt⟩ else ⟨(v, u), lt_of_le_of_ne (not_lt.mp hlt) h.symm⟩

private lemma mkUPair_symm {u v : Fin 6} (h : u ≠ v) : mkUPair h = mkUPair h.symm := by
  apply Subtype.ext
  by_cases hlt : u < v
  · have hnot : ¬ v < u := lt_asymm hlt
    simp [mkUPair, hlt, hnot]
  · have hgt : v < u := lt_of_le_of_ne (not_lt.mp hlt) h.symm
    simp [mkUPair, hlt, hgt]

/-- The 86 non-basis border monomials `X_i * B0 s`:
`P(u<v) = X_u X_v` (15), `Q(i≠0) = X_i^4` (5), `R(i≠j) = X_i X_j^2` (30),
`T(i≠j) = X_i X_j^3` (30), and `S(i) = X_i X_0^4` (6). -/
private inductive NB : Type
  | P : UPair → NB
  | Q : NzFin6 → NB
  | R : DPair → NB
  | T : DPair → NB
  | S : Fin 6 → NB
  deriving DecidableEq

private instance : Fintype NB :=
  Fintype.ofEquiv (UPair ⊕ NzFin6 ⊕ DPair ⊕ DPair ⊕ Fin 6)
    { toFun
        | Sum.inl p => .P p
        | Sum.inr (Sum.inl i) => .Q i
        | Sum.inr (Sum.inr (Sum.inl p)) => .R p
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) => .T p
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr i))) => .S i
      invFun
        | .P p => Sum.inl p
        | .Q i => Sum.inr (Sum.inl i)
        | .R p => Sum.inr (Sum.inr (Sum.inl p))
        | .T p => Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))
        | .S i => Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))
      left_inv := by rintro (p | i | p | p | i) <;> rfl
      right_inv := by rintro (p | i | p | p | i) <;> rfl }

private noncomputable def nbExp : NB → (Fin 6 →₀ ℕ)
  | .P p => Finsupp.single p.1.1 1 + Finsupp.single p.1.2 1
  | .Q i => Finsupp.single i.1 4
  | .R p => Finsupp.single p.1.1 1 + Finsupp.single p.1.2 2
  | .T p => Finsupp.single p.1.1 1 + Finsupp.single p.1.2 3
  | .S i => Finsupp.single i 1 + Finsupp.single 0 4

private noncomputable def nbMon (b : NB) : P6 := MvPolynomial.monomial (nbExp b) 1

private lemma sumExp_deg_lt20 (x : BIdx ⊕ NB) : expDeg (Sum.elim bidxExp nbExp x) < 20 := by
  rcases x with r | b
  · cases r <;> simp [bidxExp, expDeg]
  · cases b <;> simp [nbExp, expDeg_add, expDeg_single]

private lemma sumExp_injective : Function.Injective (Sum.elim bidxExp nbExp) := by
  have hdeg : ∀ x : BIdx ⊕ NB, expDeg (Sum.elim bidxExp nbExp x) =
      match x with
      | Sum.inl .one => 0 | Sum.inl (.x1 _) => 1 | Sum.inl (.x2 _) => 2
      | Sum.inl (.x3 _) => 3 | Sum.inl .x4 => 4
      | Sum.inr (.P _) => 2 | Sum.inr (.R _) => 3 | Sum.inr (.Q _) => 4
      | Sum.inr (.T _) => 4 | Sum.inr (.S _) => 5 := by
    rintro (r | b)
    · cases r <;> simp [bidxExp, expDeg]
    · cases b <;> simp [nbExp, expDeg_add, expDeg_single]
  have hsingle_inj : ∀ {a b : Fin 6} {k : ℕ}, 0 < k →
      (Finsupp.single a k : Fin 6 →₀ ℕ) = Finsupp.single b k → a = b := fun {a b k} hk h => by
    by_contra hab
    have := congrArg (fun α : Fin 6 →₀ ℕ => α a) h
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hab] at this; omega
  have hsingle_ne_pair : ∀ {a u v : Fin 6} {k m n : ℕ}, u ≠ v → 0 < m → 0 < n →
      (Finsupp.single a k : Fin 6 →₀ ℕ) ≠ Finsupp.single u m + Finsupp.single v n :=
    fun {a u v k m n} huv hm hn h => by
      by_cases hau : a = u
      · have := congrArg (fun α : Fin 6 →₀ ℕ => α v) h
        rw [hau, Finsupp.single_eq_of_ne huv.symm, Finsupp.add_apply,
          Finsupp.single_eq_of_ne huv.symm, Finsupp.single_eq_same] at this; omega
      · have := congrArg (fun α : Fin 6 →₀ ℕ => α u) h
        rw [Finsupp.single_eq_of_ne (Ne.symm hau), Finsupp.add_apply,
          Finsupp.single_eq_same] at this; omega
  have hasym_inj : ∀ {p q : DPair} {k : ℕ}, 2 ≤ k →
      (Finsupp.single p.1.1 1 + Finsupp.single p.1.2 k : Fin 6 →₀ ℕ) =
        Finsupp.single q.1.1 1 + Finsupp.single q.1.2 k → p = q := fun {p q k} hk h => by
    have hval : ∀ (r : DPair) (x : Fin 6),
        (Finsupp.single r.1.1 1 + Finsupp.single r.1.2 k : Fin 6 →₀ ℕ) x =
          if x = r.1.1 then 1 else if x = r.1.2 then k else 0 := fun r x => by
      simp only [Finsupp.add_apply]
      by_cases h1 : x = r.1.1
      · rw [if_pos h1, h1, Finsupp.single_eq_same, Finsupp.single_eq_of_ne r.2, add_zero]
      · by_cases h2 : x = r.1.2
        · rw [if_neg h1, if_pos h2, h2, Finsupp.single_eq_of_ne r.2.symm,
            Finsupp.single_eq_same, zero_add]
        · rw [if_neg h1, if_neg h2, Finsupp.single_eq_of_ne h1,
            Finsupp.single_eq_of_ne h2, add_zero]
    have e1 : p.1.1 = q.1.1 := by
      have := congrArg (fun α : Fin 6 →₀ ℕ => α p.1.1) h
      rw [hval p, hval q, if_pos rfl] at this
      split_ifs at this <;> first | assumption | omega
    have e2 : p.1.2 = q.1.2 := by
      have := congrArg (fun α : Fin 6 →₀ ℕ => α p.1.2) h
      rw [hval p, hval q, if_neg p.2.symm, if_pos rfl] at this
      split_ifs at this <;> first | assumption | omega
    exact Subtype.ext (Prod.ext e1 e2)
  have hupair_inj : ∀ {p q : UPair},
      (Finsupp.single p.1.1 1 + Finsupp.single p.1.2 1 : Fin 6 →₀ ℕ) =
        Finsupp.single q.1.1 1 + Finsupp.single q.1.2 1 → p = q := fun {p q} h => by
    have hpos : ∀ (r : UPair) (x : Fin 6),
        0 < (Finsupp.single r.1.1 1 + Finsupp.single r.1.2 1 : Fin 6 →₀ ℕ) x ↔
          x = r.1.1 ∨ x = r.1.2 := fun r x => by
      by_cases h1 : x = r.1.1
      · subst h1; simp
      · by_cases h2 : x = r.1.2
        · subst h2; simp
        · simp [Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2, h1, h2]
    have h1 : p.1.1 = q.1.1 ∨ p.1.1 = q.1.2 :=
      (hpos q p.1.1).mp (h ▸ (hpos p p.1.1).mpr (Or.inl rfl))
    have h2 : p.1.2 = q.1.1 ∨ p.1.2 = q.1.2 :=
      (hpos q p.1.2).mp (h ▸ (hpos p p.1.2).mpr (Or.inr rfl))
    have hp := p.2; have hq := q.2
    apply Subtype.ext
    rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2
    · exact absurd (e1.trans e2.symm) (ne_of_lt hp)
    · exact Prod.ext e1 e2
    · exfalso; rw [e1] at hp; exact lt_asymm hq (lt_of_lt_of_eq hp e2)
    · exact absurd (e1.trans e2.symm) (ne_of_lt hp)
  intro x y hxy
  have hd := (hdeg x).symm.trans ((congrArg expDeg hxy).trans (hdeg y))
  rcases x with (⟨⟩ | i | i | i | ⟨⟩) | (p | i | p | p | i) <;>
    rcases y with (⟨⟩ | j | j | j | ⟨⟩) | (q | j | q | q | j) <;>
    try (simp at hd; done)
  · rfl
  · exact congrArg (Sum.inl ∘ BIdx.x1) (hsingle_inj (by omega) hxy)
  · exact congrArg (Sum.inl ∘ BIdx.x2) (hsingle_inj (by omega) hxy)
  · exact absurd hxy (hsingle_ne_pair (ne_of_lt q.2) (by omega) (by omega))
  · exact congrArg (Sum.inl ∘ BIdx.x3) (hsingle_inj (by omega) hxy)
  · exact absurd hxy (hsingle_ne_pair q.2 (by omega) (by omega))
  · rfl
  · exact absurd (hsingle_inj (by omega) hxy).symm j.2
  · exact absurd hxy (hsingle_ne_pair q.2 (by omega) (by omega))
  · exact absurd hxy.symm (hsingle_ne_pair (ne_of_lt p.2) (by omega) (by omega))
  · exact congrArg (Sum.inr ∘ NB.P) (hupair_inj hxy)
  · exact absurd (hsingle_inj (by omega) hxy) i.2
  · exact congrArg (Sum.inr ∘ NB.Q) (Subtype.ext (hsingle_inj (by omega) hxy))
  · exact absurd hxy (hsingle_ne_pair q.2 (by omega) (by omega))
  · exact absurd hxy.symm (hsingle_ne_pair p.2 (by omega) (by omega))
  · exact congrArg (Sum.inr ∘ NB.R) (hasym_inj (by omega) hxy)
  · exact absurd hxy.symm (hsingle_ne_pair p.2 (by omega) (by omega))
  · exact absurd hxy.symm (hsingle_ne_pair p.2 (by omega) (by omega))
  · exact congrArg (Sum.inr ∘ NB.T) (hasym_inj (by omega) hxy)
  · exact congrArg (Sum.inr ∘ NB.S) (hsingle_inj (by omega) (add_right_cancel hxy))

/-- Classification of every product `X_i * B0 s` into either a basis element or a border element. -/
private def mulStep (i : Fin 6) (s : BIdx) : BIdx ⊕ NB :=
  match s with
  | .one => Sum.inl (.x1 i)
  | .x1 j => if h : i = j then Sum.inl (.x2 i) else Sum.inr (.P (mkUPair h))
  | .x2 j => if h : i = j then Sum.inl (.x3 i) else Sum.inr (.R ⟨(i, j), h⟩)
  | .x3 j =>
      if h : i = j then
        if h0 : i = 0 then Sum.inl .x4 else Sum.inr (.Q ⟨i, h0⟩)
      else Sum.inr (.T ⟨(i, j), h⟩)
  | .x4 => Sum.inr (.S i)

private lemma X_eq_mon (i : Fin 6) :
    (MvPolynomial.X i : P6) = MvPolynomial.monomial (Finsupp.single i 1) 1 := rfl

private lemma mulStep_spec (i : Fin 6) (s : BIdx) :
    MvPolynomial.X i * B0 s = Sum.elim B0 nbMon (mulStep i s) := by
  have hx : (MvPolynomial.X i : P6) = MvPolynomial.monomial (Finsupp.single i 1) 1 := rfl
  rw [hx, B0, MvPolynomial.monomial_mul, one_mul]
  cases s with
  | one => simp [mulStep, B0, bidxExp]
  | x1 j =>
    by_cases h : i = j
    · subst h
      change MvPolynomial.monomial (Finsupp.single i 1 + Finsupp.single i 1) 1 = _
      rw [← Finsupp.single_add]; simp [mulStep, B0, bidxExp]
    · simp only [mulStep, dif_neg h, Sum.elim_inr, nbMon, nbExp, mkUPair, bidxExp]
      by_cases hlt : i < j
      · simp [hlt]
      · simp [hlt, add_comm]
  | x2 j =>
    by_cases h : i = j
    · subst h
      change MvPolynomial.monomial (Finsupp.single i 1 + Finsupp.single i 2) 1 = _
      rw [← Finsupp.single_add]; simp [mulStep, B0, bidxExp]
    · simp [mulStep, h, nbMon, nbExp, bidxExp]
  | x3 j =>
    by_cases h : i = j
    · subst h
      change MvPolynomial.monomial (Finsupp.single i 1 + Finsupp.single i 3) 1 = _
      rw [← Finsupp.single_add]
      by_cases h0 : i = 0
      · subst h0; simp [mulStep, B0, bidxExp]
      · simp [mulStep, h0, nbMon, nbExp]
    · simp [mulStep, h, nbMon, nbExp, bidxExp]
  | x4 => simp [mulStep, nbMon, nbExp, bidxExp]

/-- Coordinate variables and polynomial commutator equations on the `B0`-multiplication-table
chart. -/
private abbrev Var : Type := NB × BIdx
private abbrev Eqs : Type := Fin 6 × Fin 6 × BIdx × BIdx

private def mulMatEntry {R : Type} [CommRing R] (μ : Var → R) (i : Fin 6) (r s : BIdx) : R :=
  match mulStep i s with
  | Sum.inl r' => if r = r' then 1 else 0
  | Sum.inr b => μ (b, r)

private def mulMat {R : Type} [CommRing R] (μ : Var → R) (i : Fin 6) : Matrix BIdx BIdx R :=
  Matrix.of (mulMatEntry μ i)

private noncomputable def Ψ (e : Eqs) : MvPolynomial Var ℂ :=
  let (i, j, r, s) := e
  ((mulMat (MvPolynomial.X : Var → MvPolynomial Var ℂ) i *
      mulMat (MvPolynomial.X : Var → MvPolynomial Var ℂ) j) -
    (mulMat (MvPolynomial.X : Var → MvPolynomial Var ℂ) j *
      mulMat (MvPolynomial.X : Var → MvPolynomial Var ℂ) i)) r s

private lemma eval_Ψ (μ : Var → ℂ) (e : Eqs) :
    MvPolynomial.eval μ (Ψ e) =
      ((mulMat μ e.1 * mulMat μ e.2.1) - (mulMat μ e.2.1 * mulMat μ e.1)) e.2.2.1 e.2.2.2 := by
  rcases e with ⟨i, j, r, s⟩
  have hentry : ∀ (k : Fin 6) (a b : BIdx),
      MvPolynomial.eval μ (mulMat (MvPolynomial.X : Var → MvPolynomial Var ℂ) k a b) =
        mulMat μ k a b := by
    intro k a b
    simp only [mulMat, Matrix.of_apply, mulMatEntry]
    cases mulStep k b with
    | inl r' => by_cases h : a = r' <;> simp [h]
    | inr nb => simp
  simp [Ψ, Matrix.mul_apply, map_sub, map_sum, map_mul, hentry]

/-- Structure constants of the Pasch octahedron origin `I₀`. -/
private def μ0 : Var → ℂ
  | (.P p, r) =>
      match third p.1.1 p.1.2 with
      | some w => if r = .x3 w then 1 else 0
      | none => 0
  | (.Q _, r) => if r = .x4 then 1 else 0
  | (.R _, _) => 0
  | (.T _, _) => 0
  | (.S _, _) => 0

private def M0 (i : Fin 6) : Matrix BIdx BIdx ℂ := mulMat μ0 i

private lemma M0_mulVec (i : Fin 6) (v : BIdx → ℂ) (r : BIdx) :
    (M0 i *ᵥ v) r =
      match r with
      | .one => 0
      | .x1 k => if k = i then v .one else 0
      | .x2 k => if k = i then v (.x1 i) else 0
      | .x3 k => (if k = i then v (.x2 i) else 0) +
          ∑ j : Fin 6, if third i j = some k then v (.x1 j) else 0
      | .x4 => v (.x3 i) := by
  have hP : ∀ (j : Fin 6) (h : i ≠ j) (r : BIdx),
      μ0 (.P (mkUPair h), r) =
        match third i j with
        | some w => if r = .x3 w then 1 else 0
        | none => 0 := by
    intro j h r
    simp only [mkUPair]
    by_cases hlt : i < j
    · simp [hlt, μ0]
    · simp [hlt, μ0, third_symm j i]
  have hsum : (M0 i *ᵥ v) r =
      (if r = .x1 i then v .one else 0) +
      (∑ j : Fin 6, (if h : i = j then (if r = .x2 i then 1 else 0)
        else μ0 (.P (mkUPair h), r)) * v (.x1 j)) +
      (∑ j : Fin 6, (if i = j then (if r = .x3 i then 1 else 0) else 0) * v (.x2 j)) +
      (∑ j : Fin 6, (if i = j then (if r = .x4 then 1 else 0) else 0) * v (.x3 j)) := by
    change (∑ s : BIdx, M0 i r s * v s) = _
    have huniv : ∀ f : BIdx → ℂ, ∑ s : BIdx, f s =
        f .one + (∑ j, f (.x1 j)) + (∑ j, f (.x2 j)) + (∑ j, f (.x3 j)) + f .x4 := by
      intro f
      let e : (Unit ⊕ Fin 6 ⊕ Fin 6 ⊕ Fin 6 ⊕ Unit) ≃ BIdx :=
        { toFun
            | Sum.inl () => .one
            | Sum.inr (Sum.inl j) => .x1 j
            | Sum.inr (Sum.inr (Sum.inl j)) => .x2 j
            | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => .x3 j
            | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => .x4
          invFun
            | .one => Sum.inl ()
            | .x1 j => Sum.inr (Sum.inl j)
            | .x2 j => Sum.inr (Sum.inr (Sum.inl j))
            | .x3 j => Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))
            | .x4 => Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))
          left_inv := by rintro (⟨⟩ | j | j | j | ⟨⟩) <;> rfl
          right_inv := by rintro (⟨⟩ | j | j | j | ⟨⟩) <;> rfl }
      rw [← Equiv.sum_comp e f]
      simp only [e, Equiv.coe_fn_mk, Fintype.sum_sum_type, Fintype.sum_unique]
      ring
    rw [huniv]
    have h4 : M0 i r .x4 * v .x4 = 0 := by simp [M0, mulMat, mulMatEntry, mulStep, μ0]
    rw [h4, add_zero]
    congr 1; congr 1; congr 1
    · simp [M0, mulMat, mulMatEntry, mulStep]
    · refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i = j <;> simp [M0, mulMat, mulMatEntry, mulStep, h]
    · refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i = j <;> simp [M0, mulMat, mulMatEntry, mulStep, h, μ0]
    · refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i = j
      · subst h
        by_cases h0 : i = 0 <;> simp [M0, mulMat, mulMatEntry, mulStep, h0, μ0]
      · simp [M0, mulMat, mulMatEntry, mulStep, h, μ0]
  rw [hsum]
  cases r with
  | one =>
    have h1 : ∀ j : Fin 6, (if h : i = j then (0 : ℂ) else μ0 (.P (mkUPair h), .one)) *
        v (.x1 j) = 0 := fun j => by
      by_cases h : i = j
      · simp [h]
      · rw [dif_neg h, hP]; cases third i j <;> simp
    simp [h1]
  | x1 k =>
    have h1 : ∀ j : Fin 6, (if h : i = j then (0 : ℂ) else μ0 (.P (mkUPair h), .x1 k)) *
        v (.x1 j) = 0 := fun j => by
      by_cases h : i = j
      · simp [h]
      · rw [dif_neg h, hP]; cases third i j <;> simp
    simp [h1]
  | x2 k =>
    have h1 : ∀ j : Fin 6,
        (if h : i = j then (if BIdx.x2 k = BIdx.x2 i then (1 : ℂ) else 0)
          else μ0 (.P (mkUPair h), .x2 k)) * v (.x1 j) =
        if j = i ∧ k = i then v (.x1 i) else 0 := fun j => by
      by_cases h : i = j
      · subst h; by_cases hk : k = i <;> simp [hk]
      · rw [dif_neg h, hP, if_neg (fun h' => h h'.1.symm)]
        cases third i j <;> simp
    simp_rw [h1]
    by_cases hk : k = i <;> simp [hk]
  | x3 k =>
    have h1 : ∀ j : Fin 6,
        (if h : i = j then (if BIdx.x3 k = BIdx.x2 i then (1 : ℂ) else 0)
          else μ0 (.P (mkUPair h), .x3 k)) * v (.x1 j) =
        if third i j = some k then v (.x1 j) else 0 := fun j => by
      by_cases h : i = j
      · subst h
        have hnone : third i i = none := (third_none_iff i i).mpr (Or.inl rfl)
        simp [hnone]
      · rw [dif_neg h, hP]
        cases ht : third i j with
        | none => simp
        | some w =>
          by_cases hk : k = w
          · subst hk; simp
          · have hwk : w ≠ k := Ne.symm hk
            simp [hk, hwk]
    have h2 : (∑ j : Fin 6,
        (if i = j then if BIdx.x3 k = BIdx.x3 i then (1 : ℂ) else 0 else 0) * v (.x2 j)) =
        if k = i then v (.x2 i) else 0 := by
      rw [Finset.sum_eq_single i]
      · by_cases hk : k = i <;> simp [hk]
      · intro j _ hji; rw [if_neg hji.symm, zero_mul]
      · intro h; exact absurd (Finset.mem_univ i) h
    simp_rw [h1]
    have h0a : (if BIdx.x3 k = BIdx.x1 i then v .one else 0) = 0 := if_neg (by intro h; cases h)
    have h0b : (∑ j : Fin 6,
        (if i = j then if BIdx.x3 k = BIdx.x4 then (1 : ℂ) else 0 else 0) * v (.x3 j)) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        have : (if BIdx.x3 k = BIdx.x4 then (1 : ℂ) else 0) = 0 := if_neg (by intro h; cases h)
        rw [this, ite_self, zero_mul]
    rw [h0a, h2, h0b, zero_add, add_zero, add_comm]
  | x4 =>
    have h1 : ∀ j : Fin 6,
        (if h : i = j then (if BIdx.x4 = BIdx.x2 i then (1 : ℂ) else 0)
          else μ0 (.P (mkUPair h), .x4)) * v (.x1 j) = 0 := fun j => by
      by_cases h : i = j
      · simp [h]
      · rw [dif_neg h, hP]; cases third i j <;> simp
    simp_rw [h1]
    have h2 : (∑ j : Fin 6,
        (if i = j then if BIdx.x4 = BIdx.x4 then (1 : ℂ) else 0 else 0) * v (.x3 j)) =
        v (.x3 i) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; rw [if_neg hji.symm, zero_mul]
      · intro h; exact absurd (Finset.mem_univ i) h
    have h0a : (if BIdx.x4 = BIdx.x1 i then v .one else 0) = 0 := if_neg (by intro h; cases h)
    have h0b : (∑ j : Fin 6,
        (if i = j then if BIdx.x4 = BIdx.x3 i then (1 : ℂ) else 0 else 0) * v (.x2 j)) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        have : (if BIdx.x4 = BIdx.x3 i then (1 : ℂ) else 0) = 0 := if_neg (by intro h; cases h)
        rw [this, ite_self, zero_mul]
    simp only [h0a, h0b, Finset.sum_const_zero, add_zero, zero_add]
    simpa only [if_true] using h2

/-- The 112-element parameter index type `Θ` and its coordinate projection `π : Θ → Var`. -/
private inductive Θ : Type
  | p : Fin 6 → Θ
  | A : DPair → Θ
  | t : Fin 6 → Θ
  | lam : NzFin6 → Θ
  | b : DPair → Θ
  | c : UTriple → Θ
  | a : UPair → Θ
  deriving DecidableEq

private instance : Fintype Θ :=
  Fintype.ofEquiv (Fin 6 ⊕ DPair ⊕ Fin 6 ⊕ NzFin6 ⊕ DPair ⊕ UTriple ⊕ UPair)
    { toFun
        | Sum.inl i => .p i
        | Sum.inr (Sum.inl x) => .A x
        | Sum.inr (Sum.inr (Sum.inl i)) => .t i
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => .lam i
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))) => .b x
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))) => .c x
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr x))))) => .a x
      invFun
        | .p i => Sum.inl i
        | .A x => Sum.inr (Sum.inl x)
        | .t i => Sum.inr (Sum.inr (Sum.inl i))
        | .lam i => Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))
        | .b x => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))
        | .c x => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))))
        | .a x => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr x)))))
      left_inv := by rintro (x | x | x | x | x | x | x) <;> rfl
      right_inv := by rintro (x | x | x | x | x | x | x) <;> rfl }

private def πVar : Θ → Var
  | .p i => (.P (mkUPair (anti_ne i).symm), .x1 (anti i))
  | .A uv => (.P (mkUPair uv.2), .x2 uv.1.2)
  | .t i => (.P ⟨chosenPair i, (chosenPair_spec i).1⟩, .x2 i)
  | .lam i => (.Q i, .x4)
  | .b uv => (.P (mkUPair uv.2), .x3 uv.1.1)
  | .c uvk => (.P ⟨(uvk.1.1, uvk.1.2.1), uvk.2.1⟩, .x3 uvk.1.2.2)
  | .a uv => (.P uv, .x4)

/-- Directional derivative of `Ψ e` at `μ₀` along `w : Var → ℂ`. -/
private lemma directional_deriv_Ψ (w : Var → ℂ) (e : Eqs) :
    let dM : Fin 6 → Matrix BIdx BIdx ℂ := fun i => Matrix.of fun r s =>
      match mulStep i s with
      | Sum.inl _ => 0
      | Sum.inr b => w (b, r)
    (∑ v : Var, MvPolynomial.eval μ0 (MvPolynomial.pderiv v (Ψ e)) * w v) =
      ((M0 e.1 * dM e.2.1 + dM e.1 * M0 e.2.1) -
        (M0 e.2.1 * dM e.1 + dM e.2.1 * M0 e.1)) e.2.2.1 e.2.2.2 := by
  intro dM
  let linD : MvPolynomial Var ℂ → ℂ := fun f =>
    ∑ v : Var, MvPolynomial.eval μ0 (MvPolynomial.pderiv v f) * w v
  have hadd : ∀ f g, linD (f + g) = linD f + linD g := fun f g => by
    simp only [linD, map_add, add_mul, Finset.sum_add_distrib]
  have hsub : ∀ f g, linD (f - g) = linD f - linD g := fun f g => by
    simp only [linD, map_sub, sub_mul, Finset.sum_sub_distrib]
  have hsum : ∀ (s : Finset BIdx) (f : BIdx → MvPolynomial Var ℂ),
      linD (∑ q ∈ s, f q) = ∑ q ∈ s, linD (f q) := fun s f => by
    induction s using Finset.cons_induction with
    | empty => simp [linD]
    | cons a s has ih => rw [Finset.sum_cons, Finset.sum_cons, hadd, ih]
  have hmul : ∀ f g, linD (f * g) =
      MvPolynomial.eval μ0 f * linD g + linD f * MvPolynomial.eval μ0 g := fun f g => by
    have hl : linD (f * g) = ∑ v : Var,
        (MvPolynomial.eval μ0 f * MvPolynomial.eval μ0 (MvPolynomial.pderiv v g) * w v +
         MvPolynomial.eval μ0 g * MvPolynomial.eval μ0 (MvPolynomial.pderiv v f) * w v) := by
      simp only [linD, Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul]
    rw [hl, Finset.sum_add_distrib]
    simp only [linD, Finset.mul_sum, Finset.sum_mul]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun v _ => by ring)
      (Finset.sum_congr rfl fun v _ => by ring)
  have hentry_ev : ∀ (k : Fin 6) (a b : BIdx),
      MvPolynomial.eval μ0 (mulMat (MvPolynomial.X : Var → MvPolynomial Var ℂ) k a b) =
        M0 k a b := by
    intro k a b
    simp only [M0, mulMat, Matrix.of_apply, mulMatEntry]
    cases mulStep k b with
    | inl r' => by_cases h : a = r' <;> simp [h]
    | inr nb => simp
  have hentry_d : ∀ (k : Fin 6) (a b : BIdx),
      linD (mulMat (MvPolynomial.X : Var → MvPolynomial Var ℂ) k a b) = dM k a b := by
    intro k a b
    simp only [linD, dM, mulMat, Matrix.of_apply, mulMatEntry]
    cases mulStep k b with
    | inl r' => by_cases h : a = r' <;> simp [h]
    | inr nb =>
      rw [Finset.sum_eq_single (nb, a)]
      · rw [MvPolynomial.pderiv_X_self, map_one, one_mul]
      · intro v _ hv; rw [MvPolynomial.pderiv_X_of_ne hv.symm, map_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
  rcases e with ⟨i, j, r, s⟩
  change linD (Ψ (i, j, r, s)) = _
  have hΨ_def : Ψ (i, j, r, s) =
      (∑ q, mulMat (MvPolynomial.X : Var → MvPolynomial Var ℂ) i r q *
          mulMat (MvPolynomial.X : Var → MvPolynomial Var ℂ) j q s) -
      (∑ q, mulMat (MvPolynomial.X : Var → MvPolynomial Var ℂ) j r q *
          mulMat (MvPolynomial.X : Var → MvPolynomial Var ℂ) i q s) := rfl
  have hrhs_def : ((M0 i * dM j + dM i * M0 j) - (M0 j * dM i + dM j * M0 i)) r s =
      (∑ q, M0 i r q * dM j q s + ∑ q, dM i r q * M0 j q s) -
      (∑ q, M0 j r q * dM i q s + ∑ q, dM j r q * M0 i q s) := by
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply]
  rw [hΨ_def, hrhs_def, hsub, hsum, hsum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun q _ => ?_) (Finset.sum_congr rfl fun q _ => ?_)
  · rw [hmul, hentry_ev, hentry_d, hentry_ev, hentry_d]
  · rw [hmul, hentry_ev, hentry_d, hentry_ev, hentry_d]

/-- Zero-matrix proof that `ker(dΨ_{μ₀}) ∩ ker(πVar) = 0` on the Pasch octahedron algebra. -/
private lemma pasch_tangent_injective (w : Var → ℂ)
    (hw : ∀ e : Eqs, ∑ v : Var, MvPolynomial.eval μ0 (MvPolynomial.pderiv v (Ψ e)) * w v = 0)
    (hπ : ∀ t : Θ, w (πVar t) = 0) :
    w = 0 := by
  let dM : Fin 6 → Matrix BIdx BIdx ℂ := fun i => Matrix.of fun r s =>
    match mulStep i s with
    | Sum.inl _ => 0
    | Sum.inr b => w (b, r)
  have hcomm : ∀ (i j : Fin 6) (s r : BIdx),
      (M0 i *ᵥ (fun q => dM j q s)) r + (dM i *ᵥ (fun q => M0 j q s)) r =
      (M0 j *ᵥ (fun q => dM i q s)) r + (dM j *ᵥ (fun q => M0 i q s)) r := by
    intro i j s r
    have h0 := (directional_deriv_Ψ w (i, j, r, s)).symm.trans (hw (i, j, r, s))
    have heq := sub_eq_zero.mp h0
    exact heq
  let Pv : Fin 6 → Fin 6 → BIdx → ℂ := fun u v r =>
    if h : u = v then 0 else w (.P (mkUPair h), r)
  let Qv : Fin 6 → BIdx → ℂ := fun i r =>
    if h : i = 0 then 0 else w (.Q ⟨i, h⟩, r)
  let Rv : Fin 6 → Fin 6 → BIdx → ℂ := fun i j r =>
    if h : i = j then 0 else w (.R ⟨(i, j), h⟩, r)
  let Tv : Fin 6 → Fin 6 → BIdx → ℂ := fun i j r =>
    if h : i = j then 0 else w (.T ⟨(i, j), h⟩, r)
  let Sv : Fin 6 → BIdx → ℂ := fun i r => w (.S i, r)
  have hPsym : ∀ u v r, Pv u v r = Pv v u r := fun u v r => by
    by_cases h : u = v
    · subst h; rfl
    · simp only [Pv, dif_neg h, dif_neg (Ne.symm h), mkUPair_symm h]
  have hdM_x1 : ∀ i j r, dM i r (.x1 j) = Pv i j r := fun i j r => by
    by_cases h : i = j <;> simp [dM, Pv, mulStep, h]
  have hdM_x2 : ∀ i j r, dM i r (.x2 j) = Rv i j r := fun i j r => by
    by_cases h : i = j <;> simp [dM, Rv, mulStep, h]
  have hdM_x3 : ∀ i j r, dM i r (.x3 j) = if i = j then Qv i r else Tv i j r := fun i j r => by
    by_cases h : i = j
    · subst h; by_cases h0 : i = 0 <;> simp [dM, Qv, mulStep, h0]
    · simp [dM, Tv, mulStep, h]
  have hdM_M0_x1 : ∀ {j k : Fin 6}, j ≠ k → ∀ (i : Fin 6) (r : BIdx),
      (dM i *ᵥ (fun q => M0 j q (.x1 k))) r =
        match third j k with
        | none => 0
        | some m => if i = m then Qv i r else Tv i m r := by
    intro j k hjk i r
    have hcol : ∀ q : BIdx, M0 j q (.x1 k) =
        match third j k with
        | none => 0
        | some m => if q = .x3 m then 1 else 0 := by
      intro q
      simp only [M0, mulMat, Matrix.of_apply, mulMatEntry, mulStep, dif_neg hjk, μ0, mkUPair]
      by_cases hlt : j < k
      · rw [dif_pos hlt]; cases third j k <;> rfl
      · rw [dif_neg hlt]; dsimp only; rw [third_symm]; cases third j k <;> rfl
    change (∑ q : BIdx, dM i r q * M0 j q (.x1 k)) = _
    simp_rw [hcol]
    cases third j k with
    | none => simp
    | some m => simp [hdM_x3]
  -- Basic secondary identities: R(i,j) and T(i,j) from P.
  have hR_eq : ∀ {i j : Fin 6}, i ≠ j → ∀ r : BIdx,
      Rv i j r = (M0 j *ᵥ Pv i j) r +
        match third i j with
        | none => 0
        | some m => Tv j m r := by
    intro i j hij r
    have hc := hcomm i j (.x1 j) r
    have hj1 : (fun q => dM j q (.x1 j)) = 0 := by ext q; simp [hdM_x1, Pv]
    have hj2 : (dM i *ᵥ (fun q => M0 j q (.x1 j))) r = Rv i j r := by
      have hcol : ∀ q, M0 j q (.x1 j) = if q = .x2 j then 1 else 0 := fun q => by
        simp [M0, mulMat, Matrix.of_apply, mulMatEntry, mulStep]
      simp only [Matrix.mulVec, dotProduct]; simp [hcol, hdM_x2]
    rw [hj1, Matrix.mulVec_zero, Pi.zero_apply, zero_add, hj2,
      show (fun q => dM i q (.x1 j)) = Pv i j from funext (hdM_x1 i j),
      hdM_M0_x1 hij j r] at hc
    rw [hc]; congr 1
    cases ht : third i j with
    | none => rfl
    | some m => exact if_neg (third_some_spec ht).2.2.1.symm
  have hT_eq : ∀ {i j : Fin 6}, i ≠ j → ∀ r : BIdx,
      Tv i j r = (M0 j *ᵥ Rv i j) r := by
    intro i j hij r
    have hc := hcomm i j (.x2 j) r
    have hj1 : (fun q => dM j q (.x2 j)) = 0 := by ext q; simp [hdM_x2, Rv]
    have hj2 : (dM i *ᵥ (fun q => M0 j q (.x2 j))) r = Tv i j r := by
      have hcol : ∀ q, M0 j q (.x2 j) = if q = .x3 j then 1 else 0 := fun q => by
        simp [M0, mulMat, Matrix.of_apply, mulMatEntry, mulStep]
      simp only [Matrix.mulVec, dotProduct]; simp [hcol, hdM_x3, hij]
    have hi2 : (dM j *ᵥ (fun q => M0 i q (.x2 j))) r = 0 := by
      have hcol : ∀ q, M0 i q (.x2 j) = 0 := fun q => by
        simp [M0, mulMat, Matrix.of_apply, mulMatEntry, mulStep, hij, μ0]
      simp only [Matrix.mulVec, dotProduct]; simp [hcol]
    rw [hj1, Matrix.mulVec_zero, Pi.zero_apply, zero_add, hj2, hi2, add_zero,
      show (fun q => dM i q (.x2 j)) = Rv i j from funext (hdM_x2 i j)] at hc
    exact hc
  -- The fundamental 3-index identity side(i, j, k) = side(j, i, k) for distinct i, j, k.
  have hside : ∀ {i j k : Fin 6}, i ≠ j → i ≠ k → j ≠ k → ∀ r : BIdx,
      (M0 i *ᵥ Pv j k) r +
        (match third j k with | none => 0 | some m => if i = m then Qv i r else Tv i m r) =
      (M0 j *ᵥ Pv i k) r +
        (match third i k with | none => 0 | some m => if j = m then Qv j r else Tv j m r) := by
    intro i j k _ hik hjk r
    have hc := hcomm i j (.x1 k) r
    rwa [show (fun q => dM j q (.x1 k)) = Pv j k from funext (hdM_x1 j k),
      show (fun q => dM i q (.x1 k)) = Pv i k from funext (hdM_x1 i k),
      hdM_M0_x1 hjk i r, hdM_M0_x1 hik j r] at hc
  -- Projection vanishing hypotheses from hπ.
  have hP_x4 : ∀ u v, Pv u v .x4 = 0 := fun u v => by
    by_cases h : u = v
    · simp [Pv, h]
    · simpa [Pv, h, πVar] using hπ (.a (mkUPair h))
  have hP_x3_self : ∀ u v, Pv u v (.x3 u) = 0 := fun u v => by
    by_cases h : u = v
    · simp [Pv, h]
    · simpa [Pv, h, πVar] using hπ (.b ⟨(u, v), h⟩)
  have hP_x3_ord : ∀ {u v k : Fin 6}, u < v → v < k → Pv u v (.x3 k) = 0 :=
    fun {u v k} huv hvk => by
    have hne : u ≠ v := ne_of_lt huv
    have hmk : mkUPair hne = ⟨(u, v), huv⟩ := by simp [mkUPair, huv]
    simpa [Pv, hne, hmk, πVar] using hπ (.c ⟨(u, v, k), huv, hvk⟩)
  have hP_x2_self : ∀ u v, Pv u v (.x2 v) = 0 := fun u v => by
    by_cases h : u = v
    · simp [Pv, h]
    · simpa [Pv, h, πVar] using hπ (.A ⟨(u, v), h⟩)
  have hP_x2_chosen : ∀ i : Fin 6, Pv (chosenPair i).1 (chosenPair i).2 (.x2 i) = 0 := fun i => by
    have hlt := (chosenPair_spec i).1
    have hne : (chosenPair i).1 ≠ (chosenPair i).2 := ne_of_lt hlt
    have hmk : mkUPair hne = ⟨chosenPair i, hlt⟩ := by simp [mkUPair, hlt]
    simpa [Pv, hne, hmk, πVar] using hπ (.t i)
  have hP_p : ∀ i : Fin 6, Pv i (anti i) (.x1 (anti i)) = 0 := fun i => by
    have hne : i ≠ anti i := (anti_ne i).symm
    simpa [Pv, hne, πVar] using hπ (.p i)
  have hQ_x4 : ∀ i : Fin 6, Qv i .x4 = 0 := fun i => by
    by_cases h : i = 0
    · simp [Qv, h]
    · simpa [Qv, h, πVar] using hπ (.lam ⟨i, h⟩)
  -- R and T automatically vanish in degree 0, and T vanishes in degree ≤ 2.
  have hR_one : ∀ i j, Rv i j .one = 0 := fun i j => by
    by_cases h : i = j
    · simp [Rv, h]
    · rw [hR_eq h, M0_mulVec, zero_add]
      cases ht : third i j with
      | none => rfl
      | some m => exact (hT_eq (third_some_spec ht).2.2.1.symm .one).trans (M0_mulVec m _ .one)
  have hT_one : ∀ i j, Tv i j .one = 0 := fun i j => by
    by_cases h : i = j
    · simp [Tv, h]
    · rw [hT_eq h, M0_mulVec]
  have hT_x1 : ∀ i j r, Tv i j (.x1 r) = 0 := fun i j r => by
    by_cases h : i = j
    · simp [Tv, h]
    · simp [hT_eq h, M0_mulVec, hR_one]
  have hR_x1 : ∀ i j r, Rv i j (.x1 r) = if r = j then Pv i j .one else 0 := fun i j r => by
    by_cases h : i = j
    · simp [Rv, Pv, h]
    · rw [hR_eq h, M0_mulVec]
      cases third i j <;> simp [hT_x1]
  -- Step 1: Pv j k .one = 0 for all j, k.
  have hP_one : ∀ j k, Pv j k .one = 0 := fun j k => by
    by_cases hjk : j = k
    · simp [Pv, hjk]
    · by_cases hka : k = anti j
      · obtain ⟨i, hij, hik⟩ : ∃ i : Fin 6, i ≠ j ∧ i ≠ k := by
          have hcard : ({j, k} : Finset (Fin 6)).card < (Finset.univ : Finset (Fin 6)).card :=
            lt_of_le_of_lt (Finset.card_insert_le j {k}) (by simp)
          obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
          exact ⟨i, fun h => hi (by simp [h]), fun h => hi (by simp [h])⟩
        have hs := hside hij hik hjk (.x1 i)
        have hnone : third j k = none := (third_none_iff j k).mpr (Or.inr hka)
        have hnotj : third i k ≠ some j := fun ht => by
          have := (third_some_spec ht).2.2.2.1
          rw [third_symm, hnone] at this; cases this
        have hl : (match third j k with
            | none => (0 : ℂ) | some m => if i = m then Qv i (.x1 i) else Tv i m (.x1 i)) = 0 := by
          rw [hnone]
        have hr : (match third i k with
            | none => (0 : ℂ) | some m => if j = m then Qv j (.x1 i) else Tv j m (.x1 i)) = 0 := by
          cases ht : third i k with
          | none => rfl
          | some m => dsimp only; rw [if_neg (fun h : j = m => hnotj (h ▸ ht)), hT_x1]
        rw [hl, hr, add_zero, add_zero, M0_mulVec, M0_mulVec] at hs
        dsimp only at hs; rwa [if_pos rfl, if_neg hij] at hs
      · let i : Fin 6 := anti j
        have hij : i ≠ j := anti_ne j
        have hik : i ≠ k := Ne.symm hka
        have hs := hside hij hik hjk (.x1 i)
        have hnoti : third j k ≠ some i := fun ht => by
          have hki := (third_some_spec ht).2.2.2.1
          have hij' : third j i = none := (third_none_iff j i).mpr (Or.inr rfl)
          have hji := (third_some_spec hki).2.2.2.1
          rw [third_symm, hij'] at hji; cases hji
        have hnotj : third i k ≠ some j := fun ht => by
          have hji := (third_some_spec ht).2.2.2.2
          rw [(third_none_iff j i).mpr (Or.inr rfl)] at hji; cases hji
        rw [M0_mulVec, M0_mulVec] at hs
        dsimp only at hs; rw [if_pos rfl, if_neg hij, zero_add] at hs
        have hl : (match third j k with
            | none => (0 : ℂ) | some m => if i = m then Qv i (.x1 i) else Tv i m (.x1 i)) = 0 := by
          cases ht : third j k with
          | none => rfl
          | some m => dsimp only; rw [if_neg (fun h : i = m => hnoti (h ▸ ht)), hT_x1]
        have hr : (match third i k with
            | none => (0 : ℂ) | some m => if j = m then Qv j (.x1 i) else Tv j m (.x1 i)) = 0 := by
          cases ht : third i k with
          | none => rfl
          | some m => dsimp only; rw [if_neg (fun h : j = m => hnotj (h ▸ ht)), hT_x1]
        rwa [hl, hr, add_zero] at hs
  have hR_x1_zero : ∀ i j r, Rv i j (.x1 r) = 0 := fun i j r => by simp [hR_x1, hP_one]
  have hT_x2 : ∀ i j r, Tv i j (.x2 r) = 0 := fun i j r => by
    by_cases h : i = j
    · simp [Tv, h]
    · simp [hT_eq h, M0_mulVec, hR_x1_zero]
  have hR_x2 : ∀ i j r, Rv i j (.x2 r) = if r = j then Pv i j (.x1 j) else 0 := fun i j r => by
    by_cases h : i = j
    · simp [Rv, Pv, h]
    · rw [hR_eq h, M0_mulVec]; cases third i j <;> simp [hT_x2]
  have hT_x3 : ∀ i j r, Tv i j (.x3 r) = if r = j then Pv i j (.x1 j) else 0 := fun i j r => by
    by_cases h : i = j
    · simp [Tv, Pv, h]
    · rw [hT_eq h, M0_mulVec, hR_x2]
      simp [hR_x1_zero]
  -- Helper: non-triple hside at x2 and x3.
  have hP_x1_nontriple : ∀ {i j k : Fin 6}, i ≠ j → i ≠ k → j ≠ k →
      third j k ≠ some i → Pv j k (.x1 i) = 0 := by
    intro i j k hij hik hjk hnoti
    have hnotj : third i k ≠ some j := fun ht => hnoti (by
      rw [third_symm]; exact (third_some_spec ht).2.2.2.1)
    have hs := hside hij hik hjk (.x2 i)
    rw [M0_mulVec, M0_mulVec] at hs
    dsimp only at hs; rw [if_pos rfl, if_neg hij, zero_add] at hs
    have hl : (match third j k with
        | none => (0 : ℂ) | some m => if i = m then Qv i (.x2 i) else Tv i m (.x2 i)) = 0 := by
      cases ht : third j k with
      | none => rfl
      | some m => dsimp only; rw [if_neg (fun h : i = m => hnoti (h ▸ ht)), hT_x2]
    have hr : (match third i k with
        | none => (0 : ℂ) | some m => if j = m then Qv j (.x2 i) else Tv j m (.x2 i)) = 0 := by
      cases ht : third i k with
      | none => rfl
      | some m => dsimp only; rw [if_neg (fun h : j = m => hnotj (h ▸ ht)), hT_x2]
    rwa [hl, hr, add_zero] at hs
  -- Step 2a: Pv j k (.x1 i) = 0 even when third j k = some i.
  have hP_x1_triple : ∀ {i j k : Fin 6}, third j k = some i → Pv j k (.x1 i) = 0 := by
    intro i j k hjk_i
    obtain ⟨hjk, hij', hik', hki_j, hij_k⟩ := third_some_spec hjk_i
    let a : Fin 6 := anti k
    let r : Fin 6 := anti j
    have haj : a ≠ j := fun h => by
      have hkj : k = anti j := by simpa [a, anti_anti] using congrArg anti h
      have := (third_none_iff j k).mpr (Or.inr hkj)
      rw [hjk_i] at this; cases this
    have hak : a ≠ k := anti_ne k
    have hs := hside haj hak hjk (.x3 r)
    have hr_ne_a : r ≠ a := fun h => hjk (by simpa [r, a, anti_anti] using congrArg anti h)
    have hr_ne_j : r ≠ j := anti_ne j
    have ha_ne_i : a ≠ i := fun h => by
      have := (third_none_iff k a).mpr (Or.inr rfl)
      rw [h, hki_j] at this; cases this
    have hr_ne_i : r ≠ i := fun h => by
      have := (third_none_iff j r).mpr (Or.inr rfl)
      rw [h, third_symm, hij_k] at this; cases this
    have hak_none : third a k = none := by
      rw [third_symm]; exact (third_none_iff k a).mpr (Or.inr rfl)
    have hl : (match third j k with
        | none => (0 : ℂ) | some m => if a = m then Qv a (.x3 r) else Tv a m (.x3 r)) = 0 := by
      rw [hjk_i]; dsimp only; rw [if_neg ha_ne_i, hT_x3, if_neg hr_ne_i]
    have hr' : (match third a k with
        | none => (0 : ℂ) | some m => if j = m then Qv j (.x3 r) else Tv j m (.x3 r)) = 0 := by
      rw [hak_none]
    rw [hl, hr', add_zero, add_zero, M0_mulVec, M0_mulVec] at hs
    dsimp only at hs; rw [if_neg hr_ne_a, if_neg hr_ne_j, zero_add, zero_add] at hs
    have hair : third a i = some r := third_anti_left hki_j
    have hlhs : (∑ s : Fin 6, if third a s = some r then Pv j k (.x1 s) else 0) =
        Pv j k (.x1 i) := by
      rw [Finset.sum_eq_single i]
      · rw [if_pos hair]
      · intro s _ hsi
        refine if_neg fun has => hsi ?_
        have h1 := (third_some_spec has).2.2.2.2
        have h2 := (third_some_spec hair).2.2.2.2
        exact Option.some.inj (h1.symm.trans h2)
      · intro h; exact absurd (Finset.mem_univ i) h
    have hrhs : (∑ s : Fin 6, if third j s = some r then Pv a k (.x1 s) else 0) = 0 :=
      Finset.sum_eq_zero fun s _ => if_neg fun hjs => by
        have := (third_some_spec hjs).2.2.2.2
        rw [third_symm, (third_none_iff j r).mpr (Or.inr rfl)] at this; cases this
    rwa [hlhs, hrhs] at hs
  have hP_x1_off : ∀ {u v r : Fin 6}, r ≠ u → r ≠ v → Pv u v (.x1 r) = 0 := by
    intro u v r hru hrv
    by_cases huv : u = v
    · simp [Pv, huv]
    · by_cases ht : third u v = some r
      · exact hP_x1_triple ht
      · exact hP_x1_nontriple hru hrv huv ht
  -- Step 2b: Pv j v (.x1 v) = 0 for all j, v (using hP_p on anti j).
  have hP_x1_self : ∀ j v, Pv j v (.x1 v) = 0 := fun j v => by
    by_cases hjv : j = v
    · simp [Pv, hjv]
    · by_cases hva : v = anti j
      · subst hva; exact hP_p j
      · let k : Fin 6 := anti j
        have hkv_some : ∃ i : Fin 6, third v k = some i := by
          cases ht : third v k with
          | some i => exact ⟨i, rfl⟩
          | none =>
            exfalso
            rcases (third_none_iff v k).mp ht with h | h
            · exact hva h.symm
            · exact hjv (by simpa [k, anti_anti] using congrArg anti h)
        obtain ⟨i, hvk_i⟩ := hkv_some
        obtain ⟨hvk, hiv, hik, hki_v, hiv_k⟩ := third_some_spec hvk_i
        have hij : i ≠ j := fun h => by
          subst h
          have := (third_none_iff i k).mpr (Or.inr rfl)
          rw [third_symm, hki_v] at this; cases this
        have hjk : j ≠ k := (anti_ne j).symm
        have hs := hside hij hik hjk (.x3 v)
        have hjk_none : third j k = none := (third_none_iff j k).mpr (Or.inr rfl)
        have hik_v : third i k = some v := by rw [third_symm]; exact hki_v
        have hl : (match third j k with
            | none => (0 : ℂ) | some m => if i = m then Qv i (.x3 v) else Tv i m (.x3 v)) = 0 := by
          rw [hjk_none]
        have hr' : (match third i k with
            | none => (0 : ℂ) | some m => if j = m then Qv j (.x3 v) else Tv j m (.x3 v)) =
            Pv j v (.x1 v) := by
          rw [hik_v]; dsimp only; rw [if_neg hjv, hT_x3, if_pos rfl]
        rw [hl, hr', add_zero, M0_mulVec, M0_mulVec] at hs
        dsimp only at hs; rw [if_neg (Ne.symm hiv), if_neg (Ne.symm hjv), zero_add, zero_add] at hs
        have hlhs : (∑ s : Fin 6, if third i s = some v then Pv j k (.x1 s) else 0) =
            Pv j k (.x1 k) := by
          rw [Finset.sum_eq_single k]
          · rw [if_pos hik_v]
          · intro s _ hsk
            refine if_neg fun his => hsk ?_
            exact Option.some.inj
              ((third_some_spec his).2.2.2.2.symm.trans (third_some_spec hik_v).2.2.2.2)
          · intro h; exact absurd (Finset.mem_univ k) h
        have hrhs : (∑ s : Fin 6, if third j s = some v then Pv i k (.x1 s) else 0) = 0 := by
          refine Finset.sum_eq_zero fun s _ => ?_
          by_cases hjs : third j s = some v
          · rw [if_pos hjs]
            have hsi : s ≠ i := fun h => by
              rw [h] at hjs
              have h1 := third_anti_left hjs
              change third k i = some (anti v) at h1
              rw [hki_v] at h1
              exact anti_ne v (Option.some.inj h1.symm)
            have hsk : s ≠ k := fun h => by
              subst h; rw [hjk_none] at hjs; cases hjs
            exact hP_x1_off (u := i) (v := k) (r := s) hsi hsk
          · rw [if_neg hjs]
        rw [hlhs, hrhs, zero_add, hP_p j] at hs
        exact hs.symm
  have hP_x1 : ∀ u v r, Pv u v (.x1 r) = 0 := fun u v r => by
    by_cases hru : r = u
    · subst hru; rw [hPsym]; exact hP_x1_self v r
    · by_cases hrv : r = v
      · subst hrv; exact hP_x1_self u r
      · exact hP_x1_off hru hrv
  -- Also kill all remaining Pv u v (.x3 k) (when k < v) from x4 row of non-triple hside.
  -- Specifically: R_x2 = 0, T_x3 = 0, and M0 j (Pv i j) vanishes off x4 = Pv i j (.x3 j) = 0.
  have hT_x3_zero : ∀ i j r, Tv i j (.x3 r) = 0 := fun i j r => by simp [hT_x3, hP_x1]
  have hR_x3 : ∀ i j r, Rv i j (.x3 r) = 0 := fun i j r => by
    by_cases h : i = j
    · simp [Rv, h]
    · rw [hR_eq h, M0_mulVec]
      cases third i j <;> simp [hP_x2_self, hP_x1, hT_x3_zero]
  have hT_x4 : ∀ i j, Tv i j .x4 = 0 := fun i j => by
    by_cases h : i = j
    · simp [Tv, h]
    · rw [hT_eq h, M0_mulVec, hR_x3]
  have hT_zero : ∀ i j r, Tv i j r = 0 := fun i j r => by
    cases r
    · exact hT_one i j
    · exact hT_x1 i j _
    · exact hT_x2 i j _
    · exact hT_x3_zero i j _
    · exact hT_x4 i j
  have hR_zero : ∀ i j r, Rv i j r = 0 := fun i j r => by
    by_cases h : i = j
    · simp [Rv, h]
    · rw [hR_eq h]
      have ht0 : (match third i j with | none => (0 : ℂ) | some m => Tv j m r) = 0 := by
        cases third i j <;> simp [hT_zero]
      have hxj : Pv i j (.x3 j) = 0 := (hPsym i j (.x3 j)).trans (hP_x3_self j i)
      rw [ht0, add_zero, M0_mulVec]
      cases r <;> simp [hP_one, hP_x1, hP_x2_self, hxj]
  -- Step 3: Pv j k (.x3 i) = 0 for all j, k, i.
  -- From hside i j k at .x4 (with T = 0):
  --   if non-triple: Pv j k (.x3 i) = Pv i k (.x3 j) (symmetry in all 3 indices).
  --   if triple: Pv j k (.x3 i) + Qv i .x4 = Pv i k (.x3 j) + Qv j .x4, and Qv * .x4 = 0.
  have hP_x3_sym : ∀ {i j k : Fin 6}, i ≠ j → i ≠ k → j ≠ k →
      Pv j k (.x3 i) = Pv i k (.x3 j) := by
    intro i j k hij hik hjk
    have hs := hside hij hik hjk .x4
    rw [M0_mulVec, M0_mulVec] at hs
    have hl : (match third j k with
        | none => (0 : ℂ) | some m => if i = m then Qv i .x4 else Tv i m .x4) = 0 := by
      cases third j k with
      | none => rfl
      | some m =>
        dsimp only
        by_cases h : i = m
        · rw [if_pos h, hQ_x4]
        · rw [if_neg h, hT_zero]
    have hr : (match third i k with
        | none => (0 : ℂ) | some m => if j = m then Qv j .x4 else Tv j m .x4) = 0 := by
      cases third i k with
      | none => rfl
      | some m =>
        dsimp only
        by_cases h : j = m
        · rw [if_pos h, hQ_x4]
        · rw [if_neg h, hT_zero]
    rwa [hl, hr, add_zero, add_zero] at hs
  have hP_x3 : ∀ u v k, Pv u v (.x3 k) = 0 := fun u v k => by
    by_cases huv : u = v
    · simp [Pv, huv]
    · by_cases hku : k = u
      · subst hku; exact hP_x3_self k v
      · by_cases hkv : k = v
        · subst hkv; rw [hPsym]; exact hP_x3_self k u
        · -- Permute distinct {u, v, k} into strictly increasing order a < b < c.
          have h3 : ∀ a b c : Fin 6, a < b → b < c →
              Pv a b (.x3 c) = 0 ∧ Pv a c (.x3 b) = 0 ∧ Pv b c (.x3 a) = 0 := by
            intro a b c hab hbc
            have hac : a < c := lt_trans hab hbc
            have h1 : Pv a b (.x3 c) = 0 := hP_x3_ord hab hbc
            have h2 : Pv b c (.x3 a) = Pv a c (.x3 b) :=
              hP_x3_sym (ne_of_lt hab) (ne_of_lt hac) (ne_of_lt hbc)
            have h3' : Pv a c (.x3 b) = Pv a b (.x3 c) := by
              rw [hPsym a c, hPsym a b]
              exact hP_x3_sym (ne_of_lt hbc) (Ne.symm (ne_of_lt hab)) (Ne.symm (ne_of_lt hac))
            exact ⟨h1, h3'.trans h1, h2.trans (h3'.trans h1)⟩
          rcases lt_or_gt_of_ne huv with h1 | h1
          · rcases lt_or_gt_of_ne hkv with h2 | h2
            · rcases lt_or_gt_of_ne hku with h3' | h3'
              · exact (h3 k u v h3' h1).2.2
              · exact (h3 u k v h3' h2).2.1
            · exact (h3 u v k h1 h2).1
          · rw [hPsym]
            rcases lt_or_gt_of_ne hku with h2 | h2
            · rcases lt_or_gt_of_ne hkv with h3' | h3'
              · exact (h3 k v u h3' h1).2.2
              · exact (h3 v k u h3' h2).2.1
            · exact (h3 v u k h1 h2).1
  -- Step 4: Triple identity M0 i (Pv j k) + Qv i = M0 j (Pv i k) + Qv j kills all remaining P, Q.
  have htriple : ∀ {i j k : Fin 6}, third j k = some i → ∀ r : BIdx,
      (M0 i *ᵥ Pv j k) r + Qv i r = (M0 j *ᵥ Pv i k) r + Qv j r := by
    intro i j k ht r
    obtain ⟨hjk, hij, hik, hki, _⟩ := third_some_spec ht
    have hik' : third i k = some j := by rw [third_symm]; exact hki
    have hs := hside hij hik hjk r
    simpa [ht, hik'] using hs
  have hP_x2_nontriple : ∀ {i j k : Fin 6}, i ≠ j → i ≠ k → j ≠ k →
      third j k ≠ some i → Pv j k (.x2 i) = 0 := by
    intro i j k hij hik hjk hnoti
    have hnotj : third i k ≠ some j := fun ht => hnoti (by
      rw [third_symm]; exact (third_some_spec ht).2.2.2.1)
    have hs := hside hij hik hjk (.x3 i)
    have hl : (match third j k with
        | none => (0 : ℂ) | some m => if i = m then Qv i (.x3 i) else Tv i m (.x3 i)) = 0 := by
      cases ht : third j k with
      | none => rfl
      | some m => dsimp only; rw [if_neg (fun h : i = m => hnoti (h ▸ ht)), hT_zero]
    have hr : (match third i k with
        | none => (0 : ℂ) | some m => if j = m then Qv j (.x3 i) else Tv j m (.x3 i)) = 0 := by
      cases ht : third i k with
      | none => rfl
      | some m => dsimp only; rw [if_neg (fun h : j = m => hnotj (h ▸ ht)), hT_zero]
    rw [hl, hr, add_zero, add_zero, M0_mulVec, M0_mulVec] at hs
    simpa [hij, hP_x1] using hs
  -- Edge constancy of Qv on rows not equal to .x3 i, .x3 j.
  have hQ_edge : ∀ {i j k : Fin 6}, third j k = some i → ∀ r : BIdx,
      r ≠ .x3 i → r ≠ .x3 j → Qv i r = Qv j r := by
    intro i j k ht r hri hrj
    have h := htriple ht r
    have h1 : (M0 i *ᵥ Pv j k) r = 0 := by
      rw [M0_mulVec]
      cases r with
      | one => rfl
      | x1 m => simp [hP_one]
      | x2 m => simp [hP_x1]
      | x3 m => dsimp only; rw [if_neg (fun h => hri (congrArg BIdx.x3 h))]; simp [hP_x1]
      | x4 => exact hP_x3 j k i
    have h2 : (M0 j *ᵥ Pv i k) r = 0 := by
      rw [M0_mulVec]
      cases r with
      | one => rfl
      | x1 m => simp [hP_one]
      | x2 m => simp [hP_x1]
      | x3 m => dsimp only; rw [if_neg (fun h => hrj (congrArg BIdx.x3 h))]; simp [hP_x1]
      | x4 => exact hP_x3 i k j
    rwa [h1, h2, zero_add, zero_add] at h
  have hQ0 : ∀ r, Qv 0 r = 0 := fun r => by simp [Qv]
  have hQ_low : ∀ (i : Fin 6) (r : BIdx), (∀ m, r ≠ .x3 m) → Qv i r = 0 := by
    intro i r hr
    have he : ∀ a b c : Fin 6, third b c = some a → Qv a r = Qv b r :=
      fun a b c h => hQ_edge h r (hr a) (hr b)
    have h1 : Qv 1 r = 0 := (he 1 0 2 rfl).trans (hQ0 r)
    fin_cases i
    · exact hQ0 r
    · exact h1
    · exact (he 2 0 1 rfl).trans (hQ0 r)
    · exact (he 3 1 4 rfl).trans h1
    · exact (he 4 0 5 rfl).trans (hQ0 r)
    · exact (he 5 0 4 rfl).trans (hQ0 r)
  have hQ_x3_off : ∀ (i m : Fin 6), m ≠ 0 → i ≠ m → Qv i (.x3 m) = 0 := by
    intro i m hm him
    have he : ∀ a b c : Fin 6, third b c = some a → a.1 ≠ m.1 → b.1 ≠ m.1 →
        Qv a (.x3 m) = Qv b (.x3 m) :=
      fun a b c h ha hb => hQ_edge h (.x3 m)
        (fun h' => ha (congrArg Fin.val (BIdx.x3.inj h').symm))
        (fun h' => hb (congrArg Fin.val (BIdx.x3.inj h').symm))
    fin_cases m
    · exact absurd rfl hm
    · have h4 := (he 4 0 5 rfl (by norm_num) (by norm_num)).trans (hQ0 _)
      have h5 := (he 5 0 4 rfl (by norm_num) (by norm_num)).trans (hQ0 _)
      have h2 := (he 2 5 3 rfl (by norm_num) (by norm_num)).trans h5
      have h3 := (he 3 5 2 rfl (by norm_num) (by norm_num)).trans h5
      fin_cases i <;> first | assumption | exact hQ0 _ | exact absurd rfl him
    · have h4 := (he 4 0 5 rfl (by norm_num) (by norm_num)).trans (hQ0 _)
      have h5 := (he 5 0 4 rfl (by norm_num) (by norm_num)).trans (hQ0 _)
      have h1 := (he 1 4 3 rfl (by norm_num) (by norm_num)).trans h4
      have h3 := (he 3 4 1 rfl (by norm_num) (by norm_num)).trans h4
      fin_cases i <;> first | assumption | exact hQ0 _ | exact absurd rfl him
    · have h1 := (he 1 0 2 rfl (by norm_num) (by norm_num)).trans (hQ0 _)
      have h2 := (he 2 0 1 rfl (by norm_num) (by norm_num)).trans (hQ0 _)
      have h4 := (he 4 0 5 rfl (by norm_num) (by norm_num)).trans (hQ0 _)
      have h5 := (he 5 0 4 rfl (by norm_num) (by norm_num)).trans (hQ0 _)
      fin_cases i <;> first | assumption | exact hQ0 _ | exact absurd rfl him
    · have h1 := (he 1 0 2 rfl (by norm_num) (by norm_num)).trans (hQ0 _)
      have h2 := (he 2 0 1 rfl (by norm_num) (by norm_num)).trans (hQ0 _)
      have h3 := (he 3 2 5 rfl (by norm_num) (by norm_num)).trans h2
      have h5 := (he 5 2 3 rfl (by norm_num) (by norm_num)).trans h2
      fin_cases i <;> first | assumption | exact hQ0 _ | exact absurd rfl him
    · have h1 := (he 1 0 2 rfl (by norm_num) (by norm_num)).trans (hQ0 _)
      have h2 := (he 2 0 1 rfl (by norm_num) (by norm_num)).trans (hQ0 _)
      have h3 := (he 3 1 4 rfl (by norm_num) (by norm_num)).trans h1
      have h4 := (he 4 1 3 rfl (by norm_num) (by norm_num)).trans h1
      fin_cases i <;> first | assumption | exact hQ0 _ | exact absurd rfl him
  have hQ_x3_zero_const : ∀ i : Fin 6, i ≠ 0 → Qv i (.x3 0) = Qv 1 (.x3 0) := by
    intro i hi
    have he : ∀ a b c : Fin 6, third b c = some a → a.1 ≠ 0 → b.1 ≠ 0 →
        Qv a (.x3 0) = Qv b (.x3 0) :=
      fun a b c h ha hb => hQ_edge h (.x3 0)
        (fun h' => ha (congrArg Fin.val (BIdx.x3.inj h').symm))
        (fun h' => hb (congrArg Fin.val (BIdx.x3.inj h').symm))
    have h3 : Qv 3 (.x3 0) = Qv 1 (.x3 0) := he 3 1 4 rfl (by norm_num) (by norm_num)
    have h4 : Qv 4 (.x3 0) = Qv 1 (.x3 0) := he 4 1 3 rfl (by norm_num) (by norm_num)
    have h2 : Qv 2 (.x3 0) = Qv 1 (.x3 0) := (he 2 3 5 rfl (by norm_num) (by norm_num)).trans h3
    have h5 : Qv 5 (.x3 0) = Qv 1 (.x3 0) := (he 5 3 2 rfl (by norm_num) (by norm_num)).trans h3
    fin_cases i <;> first | rfl | assumption | exact absurd rfl hi
  have htriple_x3 : ∀ {i j k : Fin 6}, third j k = some i →
      Pv j k (.x2 i) + Qv i (.x3 i) = Qv j (.x3 i) := by
    intro i j k ht
    have hij := (third_some_spec ht).2.1
    have h := htriple ht (.x3 i)
    rw [M0_mulVec, M0_mulVec] at h
    simpa [hij, hP_x1] using h
  have hQ1_x3_0 : Qv 1 (.x3 0) = 0 := by
    have h := htriple_x3 (show third (1 : Fin 6) 2 = some 0 from rfl)
    have hp : Pv 1 2 (.x2 0) = 0 := hP_x2_chosen 0
    rw [hp, hQ0, add_zero] at h
    exact h.symm
  have hQ_x3_diag : ∀ i : Fin 6, Qv i (.x3 i) = 0 := fun i => by
    by_cases hi : i = 0
    · subst hi; exact hQ0 _
    · have ht := (chosenPair_spec i).2
      have h := htriple_x3 ht
      have hij : (chosenPair i).1 ≠ i := (third_some_spec ht).2.1.symm
      rw [hP_x2_chosen i, zero_add, hQ_x3_off _ i hi hij] at h
      exact h
  have hQ_zero : ∀ i r, Qv i r = 0 := fun i r => by
    cases r with
    | one => exact hQ_low i .one (fun _ => by simp)
    | x1 m => exact hQ_low i (.x1 m) (fun _ => by simp)
    | x2 m => exact hQ_low i (.x2 m) (fun _ => by simp)
    | x3 m =>
      by_cases him : i = m
      · subst him; exact hQ_x3_diag i
      · by_cases hm : m = 0
        · subst hm; exact (hQ_x3_zero_const i him).trans hQ1_x3_0
        · exact hQ_x3_off i m hm him
    | x4 => exact hQ_x4 i
  have hP_x2 : ∀ u v i, Pv u v (.x2 i) = 0 := fun u v i => by
    by_cases huv : u = v
    · simp [Pv, huv]
    · by_cases hiu : i = u
      · subst hiu; rw [hPsym]; exact hP_x2_self v i
      · by_cases hiv : i = v
        · subst hiv; exact hP_x2_self u i
        · by_cases ht : third u v = some i
          · have h := htriple_x3 ht
            rwa [hQ_zero, hQ_zero, add_zero] at h
          · exact hP_x2_nontriple hiu hiv huv ht
  have hP_zero : ∀ u v r, Pv u v r = 0 := fun u v r => by
    cases r
    · exact hP_one u v
    · exact hP_x1 u v _
    · exact hP_x2 u v _
    · exact hP_x3 u v _
    · exact hP_x4 u v
  have hS_zero : ∀ i r, Sv i r = 0 := fun i r => by
    let j : Fin 6 := anti i
    have hij : i ≠ j := (anti_ne i).symm
    have hc := hcomm i j (.x3 j) r
    have hj1 : (fun q => dM j q (.x3 j)) = Qv j := by ext q; simp [hdM_x3]
    have hi1 : (fun q => dM i q (.x3 j)) = Tv i j := by ext q; simp [hdM_x3, hij]
    have hj2 : (dM i *ᵥ (fun q => M0 j q (.x3 j))) r = Sv i r := by
      have hcol : ∀ q, M0 j q (.x3 j) = if q = .x4 then 1 else 0 := fun q => by
        by_cases hj0 : j = 0
        · rw [hj0]; simp [M0, mulMat, Matrix.of_apply, mulMatEntry, mulStep]
        · simp [M0, mulMat, Matrix.of_apply, mulMatEntry, mulStep, hj0, μ0]
      simp only [Matrix.mulVec, dotProduct]; simp [hcol, dM, mulStep, Sv]
    have hi2 : (dM j *ᵥ (fun q => M0 i q (.x3 j))) r = 0 := by
      have hcol : ∀ q, M0 i q (.x3 j) = 0 := fun q => by
        simp [M0, mulMat, Matrix.of_apply, mulMatEntry, mulStep, hij, μ0]
      simp only [Matrix.mulVec, dotProduct]; simp [hcol]
    rw [hj1, show Qv j = 0 from funext (hQ_zero j), Matrix.mulVec_zero, Pi.zero_apply, zero_add,
      hj2, hi1, show Tv i j = 0 from funext (hT_zero i j), Matrix.mulVec_zero, Pi.zero_apply,
      hi2, add_zero] at hc
    exact hc
  ext ⟨b, r⟩
  cases b with
  | P p =>
    have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
    have hmk : mkUPair hne = p := by apply Subtype.ext; simp [mkUPair, p.2]
    have := hP_zero p.1.1 p.1.2 r
    simpa [Pv, hne, hmk] using this
  | Q i => simpa [Qv, i.2] using hQ_zero i.1 r
  | R p => simpa [Rv, p.2] using hR_zero p.1.1 p.1.2 r
  | T p => simpa [Tv, p.2] using hT_zero p.1.1 p.1.2 r
  | S i => exact hS_zero i r

end PaschOctahedron

/-! ### Section 4: The 112-parameter Macaulay family, nilpotency, and Kaehler obstruction -/

section MacaulayFamily

private noncomputable def lamCoeff (i : Fin 6) : MvPolynomial Θ ℂ :=
  if h : i = 0 then 1 else 1 + MvPolynomial.X (.lam ⟨i, h⟩)

private def isPaschTriple (t : UTriple) : Bool :=
  third t.1.1 t.1.2.1 == some t.1.2.2

/-- Polynomial-valued Macaulay inverse-system functional on `Y`-exponents `α : Fin 6 →₀ ℕ`. -/
private noncomputable def lamYExp (α : Fin 6 →₀ ℕ) : MvPolynomial Θ ℂ :=
  if h1 : ∃ i : Fin 6, 4 ≤ α i ∧ α = Finsupp.single i (α i) then
    let i := Classical.choose h1
    lamCoeff i * MvPolynomial.X (.t i) ^ (α i - 4)
  else if h2 : ∃ t : UTriple,
      α = Finsupp.single t.1.1 1 + Finsupp.single t.1.2.1 1 + Finsupp.single t.1.2.2 1 then
    let t := Classical.choose h2
    (if isPaschTriple t then 1 else 0) + MvPolynomial.X (.c t)
  else if h3 : ∃ p : DPair, α = Finsupp.single p.1.1 2 + Finsupp.single p.1.2 1 then
    MvPolynomial.X (.b (Classical.choose h3))
  else if h4 : ∃ p : UPair, α = Finsupp.single p.1.1 1 + Finsupp.single p.1.2 1 then
    MvPolynomial.X (.a (Classical.choose h4))
  else 0

private lemma lamYExp_pure (i : Fin 6) {k : ℕ} (hk : 4 ≤ k) :
    lamYExp (Finsupp.single i k) = lamCoeff i * MvPolynomial.X (.t i) ^ (k - 4) := by
  have h1 : ∃ j : Fin 6, 4 ≤ (Finsupp.single i k : Fin 6 →₀ ℕ) j ∧
      Finsupp.single i k = Finsupp.single j ((Finsupp.single i k : Fin 6 →₀ ℕ) j) :=
    ⟨i, by simp [hk], by simp⟩
  rw [lamYExp, dif_pos h1]
  have hj : Classical.choose h1 = i := by
    by_contra hne
    have h4 := (Classical.choose_spec h1).1
    rw [Finsupp.single_eq_of_ne hne] at h4; omega
  dsimp only; rw [hj, Finsupp.single_eq_same]

private lemma lamYExp_triple (t : UTriple) :
    lamYExp (Finsupp.single t.1.1 1 + Finsupp.single t.1.2.1 1 + Finsupp.single t.1.2.2 1) =
      (if isPaschTriple t then 1 else 0) + MvPolynomial.X (.c t) := by
  set α := Finsupp.single t.1.1 1 + Finsupp.single t.1.2.1 1 + Finsupp.single t.1.2.2 1
  have hdeg : expDeg α = 3 := by simp [α, expDeg_add, expDeg_single]
  have hn1 : ¬ ∃ i : Fin 6, 4 ≤ α i ∧ α = Finsupp.single i (α i) := by
    rintro ⟨i, hi, heq⟩
    have := congrArg expDeg heq; rw [hdeg, expDeg_single] at this; omega
  have h2 : ∃ s : UTriple,
      α = Finsupp.single s.1.1 1 + Finsupp.single s.1.2.1 1 + Finsupp.single s.1.2.2 1 :=
    ⟨t, rfl⟩
  rw [lamYExp, dif_neg hn1, dif_pos h2]
  have hs : Classical.choose h2 = t := by
    let s := Classical.choose h2
    have hst : α = Finsupp.single s.1.1 1 + Finsupp.single s.1.2.1 1 + Finsupp.single s.1.2.2 1 :=
      Classical.choose_spec h2
    have hmem_tr : ∀ (r : UTriple) (j : Fin 6),
        (Finsupp.single r.1.1 1 + Finsupp.single r.1.2.1 1 + Finsupp.single r.1.2.2 1 :
          Fin 6 →₀ ℕ) j = 1 ↔ j = r.1.1 ∨ j = r.1.2.1 ∨ j = r.1.2.2 := fun r j => by
      have h12 := ne_of_lt r.2.1; have h23 := ne_of_lt r.2.2
      have h13 := ne_of_lt (lt_trans r.2.1 r.2.2)
      by_cases a : r.1.1 = j
      · subst a; simp [h12.symm, h13.symm]
      · by_cases b : r.1.2.1 = j
        · subst b; simp [h12, h23.symm]
        · by_cases c : r.1.2.2 = j
          · subst c; simp [h13, h23]
          · simp [Ne.symm a, Ne.symm b, Ne.symm c]
    have hmem : ∀ j : Fin 6, α j = 1 ↔ j = t.1.1 ∨ j = t.1.2.1 ∨ j = t.1.2.2 := hmem_tr t
    have hmem_s : ∀ j : Fin 6, α j = 1 ↔ j = s.1.1 ∨ j = s.1.2.1 ∨ j = s.1.2.2 :=
      fun j => hst ▸ hmem_tr s j
    have hset : ({s.1.1, s.1.2.1, s.1.2.2} : Finset (Fin 6)) = {t.1.1, t.1.2.1, t.1.2.2} := by
      ext j; simp [← hmem j, ← hmem_s j]
    have hst_eq : ∀ (a b : UTriple),
        ({a.1.1, a.1.2.1, a.1.2.2} : Finset (Fin 6)) = {b.1.1, b.1.2.1, b.1.2.2} → a = b := by
      rintro ⟨⟨s1, s2, s3⟩, hs12, hs23⟩ ⟨⟨t1, t2, t3⟩, ht12, ht23⟩ hset'
      have hs1 : s1 ∈ ({t1, t2, t3} : Finset (Fin 6)) := hset' ▸ by simp
      have hs2 : s2 ∈ ({t1, t2, t3} : Finset (Fin 6)) := hset' ▸ by simp
      have hs3 : s3 ∈ ({t1, t2, t3} : Finset (Fin 6)) := hset' ▸ by simp
      have ht1 : t1 ∈ ({s1, s2, s3} : Finset (Fin 6)) := hset'.symm ▸ by simp
      have ht3 : t3 ∈ ({s1, s2, s3} : Finset (Fin 6)) := hset'.symm ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs1 hs2 hs3 ht1 ht3
      have h12s : s1.1 < s2.1 := hs12; have h23s : s2.1 < s3.1 := hs23
      have h12t : t1.1 < t2.1 := ht12; have h23t : t2.1 < t3.1 := ht23
      have e1 : s1 = t1 := by
        rcases hs1 with rfl | rfl | rfl <;> rcases ht1 with h | h | h <;>
          first | rfl | (subst h; omega)
      have e3 : s3 = t3 := by
        rcases hs3 with rfl | rfl | rfl <;> rcases ht3 with h | h | h <;>
          first | rfl | (subst h; omega)
      have e2 : s2 = t2 := by
        subst e1; subst e3
        rcases hs2 with rfl | rfl | rfl <;> first | rfl | omega
      exact Subtype.ext (Prod.ext e1 (Prod.ext e2 e3))
    exact hst_eq s t hset
  rw [hs]

private lemma lamYExp_b (p : DPair) :
    lamYExp (Finsupp.single p.1.1 2 + Finsupp.single p.1.2 1) = MvPolynomial.X (.b p) := by
  set α := Finsupp.single p.1.1 2 + Finsupp.single p.1.2 1
  have hdeg : expDeg α = 3 := by simp [α, expDeg_add, expDeg_single]
  have hval : α p.1.1 = 2 := by simp [α, p.2.symm]
  have hn1 : ¬ ∃ i : Fin 6, 4 ≤ α i ∧ α = Finsupp.single i (α i) := by
    rintro ⟨i, hi, heq⟩
    have := congrArg expDeg heq; rw [hdeg, expDeg_single] at this; omega
  have hn2 : ¬ ∃ t : UTriple,
      α = Finsupp.single t.1.1 1 + Finsupp.single t.1.2.1 1 + Finsupp.single t.1.2.2 1 := by
    rintro ⟨t, heq⟩
    have h := congrArg (fun β : Fin 6 →₀ ℕ => β p.1.1) heq
    rw [hval] at h
    have h12 : t.1.1 ≠ t.1.2.1 := ne_of_lt t.2.1
    have h23 : t.1.2.1 ≠ t.1.2.2 := ne_of_lt t.2.2
    have h13 : t.1.1 ≠ t.1.2.2 := ne_of_lt (lt_trans t.2.1 t.2.2)
    simp only [Finsupp.add_apply, Finsupp.single_apply] at h
    split_ifs at h <;> omega
  have h3 : ∃ q : DPair, α = Finsupp.single q.1.1 2 + Finsupp.single q.1.2 1 := ⟨p, rfl⟩
  rw [lamYExp, dif_neg hn1, dif_neg hn2, dif_pos h3]
  have hq : Classical.choose h3 = p := by
    let q := Classical.choose h3
    have hqp : α = Finsupp.single q.1.1 2 + Finsupp.single q.1.2 1 := Classical.choose_spec h3
    have h1 := congrArg (fun β : Fin 6 →₀ ℕ => β p.1.1) hqp
    have h2 := congrArg (fun β : Fin 6 →₀ ℕ => β p.1.2) hqp
    simp only [α, Finsupp.add_apply, Finsupp.single_apply, if_true, if_neg p.2,
      if_neg p.2.symm] at h1 h2
    have e1 : q.1.1 = p.1.1 := by
      by_cases a : q.1.1 = p.1.1
      · exact a
      · by_cases b : q.1.2 = p.1.1 <;> simp [a, b] at h1
    have e2 : q.1.2 = p.1.2 := by
      by_cases b : q.1.2 = p.1.2
      · exact b
      · by_cases a : q.1.1 = p.1.2 <;> simp [a, b] at h2
    exact Subtype.ext (Prod.ext e1 e2)
  rw [hq]

private lemma lamYExp_a (p : UPair) :
    lamYExp (Finsupp.single p.1.1 1 + Finsupp.single p.1.2 1) = MvPolynomial.X (.a p) := by
  set α := Finsupp.single p.1.1 1 + Finsupp.single p.1.2 1
  have hdeg : expDeg α = 2 := by simp [α, expDeg_add, expDeg_single]
  have hn1 : ¬ ∃ i : Fin 6, 4 ≤ α i ∧ α = Finsupp.single i (α i) := by
    rintro ⟨i, hi, heq⟩; have := congrArg expDeg heq; rw [hdeg, expDeg_single] at this; omega
  have hn2 : ¬ ∃ t : UTriple,
      α = Finsupp.single t.1.1 1 + Finsupp.single t.1.2.1 1 + Finsupp.single t.1.2.2 1 := by
    rintro ⟨t, heq⟩
    have := congrArg expDeg heq; simp [hdeg, expDeg_add, expDeg_single] at this
  have hn3 : ¬ ∃ q : DPair, α = Finsupp.single q.1.1 2 + Finsupp.single q.1.2 1 := by
    rintro ⟨q, heq⟩
    have := congrArg expDeg heq; simp [hdeg, expDeg_add, expDeg_single] at this
  have h4 : ∃ q : UPair, α = Finsupp.single q.1.1 1 + Finsupp.single q.1.2 1 := ⟨p, rfl⟩
  rw [lamYExp, dif_neg hn1, dif_neg hn2, dif_neg hn3, dif_pos h4]
  have hq : Classical.choose h4 = p := by
    have hinj := @sumExp_injective (Sum.inr (.P (Classical.choose h4))) (Sum.inr (.P p))
      (Classical.choose_spec h4).symm
    exact NB.P.inj (Sum.inr.inj hinj)
  rw [hq]

private lemma lamYExp_eq_zero_of_mixed_deg_ge4 {α : Fin 6 →₀ ℕ} (hdeg : 4 ≤ expDeg α)
    (hmix : ∃ i j : Fin 6, i ≠ j ∧ 0 < α i ∧ 0 < α j) :
    lamYExp α = 0 := by
  rcases hmix with ⟨i, j, hij, hi, hj⟩
  have hn1 : ¬ ∃ k : Fin 6, 4 ≤ α k ∧ α = Finsupp.single k (α k) := by
    rintro ⟨k, _, heq⟩
    by_cases hki : k = i
    · have := congrArg (fun β : Fin 6 →₀ ℕ => β j) heq
      simp [hki, hij] at this; omega
    · have := congrArg (fun β : Fin 6 →₀ ℕ => β i) heq
      simp [hki] at this; omega
  have hn2 : ¬ ∃ t : UTriple,
      α = Finsupp.single t.1.1 1 + Finsupp.single t.1.2.1 1 + Finsupp.single t.1.2.2 1 := by
    rintro ⟨t, heq⟩; rw [heq] at hdeg; simp [expDeg_add, expDeg_single] at hdeg
  have hn3 : ¬ ∃ q : DPair, α = Finsupp.single q.1.1 2 + Finsupp.single q.1.2 1 := by
    rintro ⟨q, heq⟩; rw [heq] at hdeg; simp [expDeg_add, expDeg_single] at hdeg
  have hn4 : ¬ ∃ q : UPair, α = Finsupp.single q.1.1 1 + Finsupp.single q.1.2 1 := by
    rintro ⟨q, heq⟩; rw [heq] at hdeg; simp [expDeg_add, expDeg_single] at hdeg
  rw [lamYExp, dif_neg hn1, dif_neg hn2, dif_neg hn3, dif_neg hn4]

private lemma lamYExp_pure_lt4 (i : Fin 6) {k : ℕ} (hk : k < 4) :
    lamYExp (Finsupp.single i k) = 0 := by
  set α := (Finsupp.single i k : Fin 6 →₀ ℕ)
  have hsupp : ∀ j : Fin 6, j ≠ i → α j = 0 := fun j hj => Finsupp.single_eq_of_ne hj
  have hn1 : ¬ ∃ j : Fin 6, 4 ≤ α j ∧ α = Finsupp.single j (α j) := by
    rintro ⟨j, hj, _⟩
    by_cases hji : j = i
    · subst hji; simp [α] at hj; omega
    · rw [hsupp j hji] at hj; omega
  have hn2 : ¬ ∃ t : UTriple,
      α = Finsupp.single t.1.1 1 + Finsupp.single t.1.2.1 1 + Finsupp.single t.1.2.2 1 := by
    rintro ⟨t, heq⟩
    by_cases h1 : t.1.1 = i
    · have h2 : t.1.2.1 ≠ i := h1 ▸ (ne_of_lt t.2.1).symm
      have := congrArg (fun β : Fin 6 →₀ ℕ => β t.1.2.1) heq
      rw [hsupp _ h2] at this
      simp [ne_of_lt t.2.1, (ne_of_lt t.2.2).symm] at this
    · have := congrArg (fun β : Fin 6 →₀ ℕ => β t.1.1) heq
      rw [hsupp _ h1] at this
      simp [(ne_of_lt t.2.1).symm, (ne_of_lt (lt_trans t.2.1 t.2.2)).symm] at this
  have hn3 : ¬ ∃ q : DPair, α = Finsupp.single q.1.1 2 + Finsupp.single q.1.2 1 := by
    rintro ⟨q, heq⟩
    by_cases h1 : q.1.1 = i
    · have := congrArg (fun β : Fin 6 →₀ ℕ => β q.1.2) heq
      rw [hsupp _ (by rw [← h1]; exact q.2.symm)] at this; simp [q.2] at this
    · have := congrArg (fun β : Fin 6 →₀ ℕ => β q.1.1) heq
      rw [hsupp _ h1] at this; simp [q.2.symm] at this
  have hn4 : ¬ ∃ q : UPair, α = Finsupp.single q.1.1 1 + Finsupp.single q.1.2 1 := by
    rintro ⟨q, heq⟩
    have hqne : q.1.1 ≠ q.1.2 := ne_of_lt q.2
    by_cases h1 : q.1.1 = i
    · have := congrArg (fun β : Fin 6 →₀ ℕ => β q.1.2) heq
      rw [hsupp _ (by rw [← h1]; exact hqne.symm)] at this; simp [hqne] at this
    · have := congrArg (fun β : Fin 6 →₀ ℕ => β q.1.1) heq
      rw [hsupp _ h1] at this; simp [hqne.symm] at this
  rw [lamYExp, dif_neg hn1, dif_neg hn2, dif_neg hn3, dif_neg hn4]

/-- Evaluation of `lamY` at `θ : Θ → ℂ` as a `ℂ`-linear functional `P6 →ₗ[ℂ] ℂ`. -/
private noncomputable def lamY (θ : Θ → ℂ) : P6 →ₗ[ℂ] ℂ where
  toFun f := ∑ α ∈ f.support, MvPolynomial.coeff α f * MvPolynomial.eval θ (lamYExp α)
  map_add' f g := by
    have hsup : ∀ h : P6, h.support ⊆ f.support ∪ g.support →
        (∑ α ∈ h.support, MvPolynomial.coeff α h * MvPolynomial.eval θ (lamYExp α)) =
        ∑ α ∈ f.support ∪ g.support, MvPolynomial.coeff α h * MvPolynomial.eval θ (lamYExp α) :=
      fun h hsub => Finset.sum_subset hsub fun α _ hn => by
        rw [MvPolynomial.notMem_support_iff.mp hn, zero_mul]
    rw [hsup (f + g) MvPolynomial.support_add, hsup f Finset.subset_union_left,
      hsup g Finset.subset_union_right, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => by rw [MvPolynomial.coeff_add, add_mul]
  map_smul' a f := by
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine (Finset.sum_subset MvPolynomial.support_smul fun α _ hn => by
      rw [MvPolynomial.notMem_support_iff.mp hn, zero_mul]).trans ?_
    exact Finset.sum_congr rfl fun α _ => by rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc]

private lemma lamY_monomial (θ : Θ → ℂ) (α : Fin 6 →₀ ℕ) (c : ℂ) :
    lamY θ (MvPolynomial.monomial α c) = c * MvPolynomial.eval θ (lamYExp α) := by
  change (∑ β ∈ (MvPolynomial.monomial α c).support, _) = _
  refine (Finset.sum_subset MvPolynomial.support_monomial_subset fun β _ hn => by
    rw [MvPolynomial.notMem_support_iff.mp hn, zero_mul]).trans ?_
  simp

/-- Polynomial affine-linear change of variables `X_k = p_k + ∑_j E_{k,j} Y_j`, `E = 1 + A`. -/
private noncomputable def Epoly : Matrix (Fin 6) (Fin 6) (MvPolynomial Θ ℂ) :=
  Matrix.of fun k j => if h : k = j then 1 else MvPolynomial.X (.A ⟨(k, j), h⟩)

private noncomputable def substXY : P6 →ₐ[ℂ] MvPolynomial (Fin 6) (MvPolynomial Θ ℂ) :=
  MvPolynomial.aeval fun k : Fin 6 =>
    MvPolynomial.C (MvPolynomial.X (.p k)) +
      ∑ j : Fin 6, MvPolynomial.C (Epoly k j) * MvPolynomial.X j

private noncomputable def lamPoly (f : P6) : MvPolynomial Θ ℂ :=
  ∑ α ∈ (substXY f).support, MvPolynomial.coeff α (substXY f) * lamYExp α

private lemma lamPoly_add (f1 f2 : P6) : lamPoly (f1 + f2) = lamPoly f1 + lamPoly f2 := by
  have hsup : ∀ F : MvPolynomial (Fin 6) (MvPolynomial Θ ℂ),
      F.support ⊆ (substXY f1).support ∪ (substXY f2).support →
      (∑ α ∈ F.support, MvPolynomial.coeff α F * lamYExp α) =
      ∑ α ∈ (substXY f1).support ∪ (substXY f2).support, MvPolynomial.coeff α F * lamYExp α :=
    fun F hsub => Finset.sum_subset hsub fun α _ hn => by
      rw [MvPolynomial.notMem_support_iff.mp hn, zero_mul]
  simp only [lamPoly, map_add]
  rw [hsup _ MvPolynomial.support_add, hsup _ Finset.subset_union_left,
    hsup _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun α _ => by rw [MvPolynomial.coeff_add, add_mul]

private lemma lamPoly_sub (f1 f2 : P6) : lamPoly (f1 - f2) = lamPoly f1 - lamPoly f2 :=
  eq_sub_of_add_eq (by rw [← lamPoly_add, sub_add_cancel])

private lemma lamPoly_C_mul (c : ℂ) (f : P6) :
    lamPoly (MvPolynomial.C c * f) = MvPolynomial.C c * lamPoly f := by
  have hsc : substXY (MvPolynomial.C c * f) =
      (MvPolynomial.C c : MvPolynomial Θ ℂ) • substXY f := by
    rw [map_mul, show substXY (MvPolynomial.C c) =
      MvPolynomial.C (MvPolynomial.C c : MvPolynomial Θ ℂ) from substXY.commutes c,
      MvPolynomial.C_mul']
  simp only [lamPoly, hsc, Finset.mul_sum]
  refine (Finset.sum_subset MvPolynomial.support_smul fun α _ hn => by
    rw [MvPolynomial.notMem_support_iff.mp hn, zero_mul]).trans ?_
  exact Finset.sum_congr rfl fun α _ => by rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc]

private noncomputable def substXYAt (θ : Θ → ℂ) : P6 →ₐ[ℂ] P6 :=
  MvPolynomial.aeval fun k : Fin 6 =>
    MvPolynomial.C (θ (.p k)) +
      ∑ j : Fin 6, MvPolynomial.C (MvPolynomial.eval θ (Epoly k j)) * MvPolynomial.X j

private noncomputable def lamAt (θ : Θ → ℂ) (f : P6) : ℂ :=
  lamY θ (substXYAt θ f)

private lemma map_eval_substXY (θ : Θ → ℂ) (f : P6) :
    MvPolynomial.map (MvPolynomial.eval θ) (substXY f) = substXYAt θ f := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [show substXY (MvPolynomial.C c) = MvPolynomial.C (MvPolynomial.C c) from substXY.commutes c,
      MvPolynomial.map_C, MvPolynomial.eval_C]
    exact (substXYAt θ).commutes c |>.symm
  | add f1 f2 h1 h2 => simp only [map_add, h1, h2]
  | mul_X f1 k h1 =>
    rw [map_mul, map_mul, map_mul, h1]
    refine congrArg (substXYAt θ f1 * ·) ?_
    rw [show substXY (MvPolynomial.X k) = _ from MvPolynomial.aeval_X _ k,
      show substXYAt θ (MvPolynomial.X k) = _ from MvPolynomial.aeval_X _ k,
      map_add, MvPolynomial.map_C, MvPolynomial.eval_X, map_sum]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
    rw [map_mul, MvPolynomial.map_C, MvPolynomial.map_X]

private lemma eval_lamPoly (θ : Θ → ℂ) (f : P6) :
    MvPolynomial.eval θ (lamPoly f) = lamAt θ f := by
  change MvPolynomial.eval θ (∑ α ∈ (substXY f).support,
      MvPolynomial.coeff α (substXY f) * lamYExp α) =
    ∑ α ∈ (substXYAt θ f).support, MvPolynomial.coeff α (substXYAt θ f) *
      MvPolynomial.eval θ (lamYExp α)
  rw [← map_eval_substXY θ f, map_sum]
  simp only [map_mul, MvPolynomial.coeff_map]
  symm
  refine Finset.sum_subset (MvPolynomial.support_map_subset _ _) fun α _ hnot => ?_
  have h0 : MvPolynomial.eval θ (MvPolynomial.coeff α (substXY f)) = 0 := by
    rwa [MvPolynomial.notMem_support_iff, MvPolynomial.coeff_map] at hnot
  rw [h0, zero_mul]

private lemma substXYAt_zero (f : P6) : substXYAt 0 f = f := by
  have hE : ∀ k j : Fin 6, MvPolynomial.eval (0 : Θ → ℂ) (Epoly k j) = if k = j then 1 else 0 :=
    fun k j => by by_cases h : k = j <;> simp [Epoly, h]
  induction f using MvPolynomial.induction_on with
  | C c => exact (substXYAt 0).commutes c
  | add f1 f2 h1 h2 => simp only [map_add, h1, h2]
  | mul_X f1 k h1 =>
    rw [map_mul, h1]
    congr 1
    simp only [substXYAt, MvPolynomial.aeval_X, Pi.zero_apply, map_zero, zero_add, hE]
    simp

private lemma eval_zero_lamYExp (α : Fin 6 →₀ ℕ) :
    MvPolynomial.eval (0 : Θ → ℂ) (lamYExp α) =
      if (∃ i : Fin 6, α = Finsupp.single i 4) ∨
         (∃ t : UTriple, isPaschTriple t = true ∧
           α = Finsupp.single t.1.1 1 + Finsupp.single t.1.2.1 1 + Finsupp.single t.1.2.2 1)
      then 1 else 0 := by
  have hlam0 : ∀ i : Fin 6, MvPolynomial.eval (0 : Θ → ℂ) (lamCoeff i) = 1 := fun i => by
    by_cases h : i = 0 <;> simp [lamCoeff, h]
  by_cases h1 : ∃ i : Fin 6, 4 ≤ α i ∧ α = Finsupp.single i (α i)
  · obtain ⟨i, hi4, heq⟩ := h1
    have hno_t : ¬ ∃ t : UTriple, isPaschTriple t = true ∧
        α = Finsupp.single t.1.1 1 + Finsupp.single t.1.2.1 1 + Finsupp.single t.1.2.2 1 := by
      rintro ⟨t, _, ht⟩
      have := congrArg expDeg (heq.symm.trans ht)
      simp [expDeg_single, expDeg_add] at this; omega
    conv_lhs => rw [heq]
    rw [lamYExp_pure i hi4, map_mul, hlam0, one_mul, map_pow, MvPolynomial.eval_X, Pi.zero_apply]
    by_cases hk : α i = 4
    · rw [hk, if_pos (Or.inl ⟨i, by rwa [hk] at heq⟩)]; simp
    · have hne0 : α i - 4 ≠ 0 := by omega
      rw [zero_pow hne0, if_neg]
      rintro (⟨j, hj⟩ | ht)
      · have := congrArg expDeg (heq.symm.trans hj); simp [expDeg_single] at this; omega
      · exact hno_t ht
  · by_cases h2 : ∃ t : UTriple,
        α = Finsupp.single t.1.1 1 + Finsupp.single t.1.2.1 1 + Finsupp.single t.1.2.2 1
    · obtain ⟨t, rfl⟩ := h2
      rw [lamYExp_triple, map_add, MvPolynomial.eval_X, Pi.zero_apply, add_zero]
      have hno1 : ¬ ∃ i : Fin 6,
          Finsupp.single t.1.1 1 + Finsupp.single t.1.2.1 1 + Finsupp.single t.1.2.2 1 =
            Finsupp.single i 4 := by
        rintro ⟨i, hi⟩; have := congrArg expDeg hi; simp [expDeg_add, expDeg_single] at this
      by_cases hp : isPaschTriple t = true
      · rw [if_pos hp, map_one, if_pos (Or.inr ⟨t, hp, rfl⟩)]
      · rw [if_neg hp, map_zero, if_neg]
        rintro (h | ⟨s, hs, hst⟩)
        · exact hno1 h
        · have h1 := congrArg (MvPolynomial.eval (0 : Θ → ℂ) ∘ lamYExp) hst
          simp [lamYExp_triple, hp, hs] at h1
    · have hno : ¬ ((∃ i : Fin 6, α = Finsupp.single i 4) ∨
          ∃ t : UTriple, isPaschTriple t = true ∧
            α = Finsupp.single t.1.1 1 + Finsupp.single t.1.2.1 1 + Finsupp.single t.1.2.2 1) := by
        rintro (⟨i, rfl⟩ | ⟨t, _, ht⟩)
        · exact h1 ⟨i, by simp, by simp⟩
        · exact h2 ⟨t, ht⟩
      rw [if_neg hno, lamYExp, dif_neg h1, dif_neg h2]
      split_ifs <;> simp

/-- Helper matching unordered distinct triples with `third`. -/
private lemma exists_paschTriple_iff (u v w : Fin 6) :
    (∃ t : UTriple, isPaschTriple t = true ∧
      Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1 =
        Finsupp.single t.1.1 1 + Finsupp.single t.1.2.1 1 + Finsupp.single t.1.2.2 1) ↔
      third u v = some w := by
  constructor
  · rintro ⟨t, hpt, heq⟩
    have hpt' : third t.1.1 t.1.2.1 = some t.1.2.2 := by simpa [isPaschTriple] using hpt
    have hdist : u ≠ v ∧ v ≠ w ∧ u ≠ w := by
      have hbd : ∀ j : Fin 6,
          (Finsupp.single t.1.1 1 + Finsupp.single t.1.2.1 1 +
            Finsupp.single t.1.2.2 1 : Fin 6 →₀ ℕ) j ≤ 1 := by
        intro j
        have h12 := ne_of_lt t.2.1; have h23 := ne_of_lt t.2.2
        have h13 := ne_of_lt (lt_trans t.2.1 t.2.2)
        simp only [Finsupp.add_apply, Finsupp.single_apply]
        split_ifs <;> simp_all
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · subst h; have := hbd u; rw [← heq] at this
        simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this; omega
      · subst h; have := hbd v; rw [← heq] at this
        simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this; omega
      · subst h; have := hbd u; rw [← heq] at this
        simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this; omega
    have hmem : ∀ j ∈ ({u, v, w} : Finset (Fin 6)),
        j = t.1.1 ∨ j = t.1.2.1 ∨ j = t.1.2.2 := by
      intro j hj
      have hpos :
          0 < (Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1 : Fin 6 →₀ ℕ) j := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl <;> simp
      rw [heq] at hpos
      simp only [Finsupp.add_apply, Finsupp.single_apply] at hpos
      by_cases a : t.1.1 = j
      · exact Or.inl a.symm
      · by_cases b : t.1.2.1 = j
        · exact Or.inr (Or.inl b.symm)
        · by_cases c : t.1.2.2 = j
          · exact Or.inr (Or.inr c.symm)
          · simp [a, b, c] at hpos
    have hu := hmem u (by simp); have hv := hmem v (by simp); have hw := hmem w (by simp)
    obtain ⟨_, _, _, h23, h31⟩ := third_some_spec hpt'
    rcases hdist with ⟨huv, hvw, huw⟩
    have hcases : ∀ a b c : Fin 6, a ≠ b → b ≠ c → a ≠ c →
        (a = t.1.1 ∨ a = t.1.2.1 ∨ a = t.1.2.2) →
        (b = t.1.1 ∨ b = t.1.2.1 ∨ b = t.1.2.2) →
        (c = t.1.1 ∨ c = t.1.2.1 ∨ c = t.1.2.2) → third a b = some c := by
      rintro a b c hab hbc hac (rfl | rfl | rfl) (rfl | rfl | rfl) (rfl | rfl | rfl)
      all_goals first
        | exact absurd rfl hab
        | exact absurd rfl hbc
        | exact absurd rfl hac
        | exact hpt'
        | exact (third_symm _ _).trans hpt'
        | exact h23
        | exact (third_symm _ _).trans h23
        | exact h31
        | exact (third_symm _ _).trans h31
    exact hcases u v w huv hvw huw hu hv hw
  · intro ht
    obtain ⟨huv, hwu, hwv, hvw, hwu'⟩ := third_some_spec ht
    have hmk : ∀ (a b c : Fin 6), a < b → b < c → third a b = some c →
        Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1 =
          Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1 →
        ∃ t : UTriple, isPaschTriple t = true ∧
          Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1 =
            Finsupp.single t.1.1 1 + Finsupp.single t.1.2.1 1 + Finsupp.single t.1.2.2 1 :=
      fun a b c hab hbc htab heq => ⟨⟨(a, b, c), hab, hbc⟩, by simp [isPaschTriple, htab], heq⟩
    rcases lt_or_gt_of_ne huv with h1 | h1
    · rcases lt_or_gt_of_ne hwv.symm with h2 | h2
      · exact hmk u v w h1 h2 ht rfl
      · rcases lt_or_gt_of_ne hwu.symm with h3 | h3
        · exact hmk u w v h3 h2 (by rw [third_symm]; exact hwu') (by abel)
        · exact hmk w u v h3 h1 hwu' (by abel)
    · rcases lt_or_gt_of_ne hwu.symm with h2 | h2
      · exact hmk v u w h1 h2 (by rw [third_symm]; exact ht) (by abel)
      · rcases lt_or_gt_of_ne hwv.symm with h3 | h3
        · exact hmk v w u h3 h2 hvw (by abel)
        · exact hmk w v u h3 h1 (by rw [third_symm]; exact hvw) (by abel)

/-- The `20 × 20` Hankel matrix `Gpoly` and the `86 × 20` border Hankel array `Hpoly`. -/
private noncomputable def Gpoly : Matrix BIdx BIdx (MvPolynomial Θ ℂ) :=
  Matrix.of fun q r => lamPoly (B0 q * B0 r)

private noncomputable def Hpoly (b : NB) (q : BIdx) : MvPolynomial Θ ℂ :=
  lamPoly (B0 q * nbMon b)

private def G0 : Matrix BIdx BIdx ℂ :=
  Matrix.of fun q r => if q = bidxDual r then 1 else 0

private lemma Gpoly_at_zero : Gpoly.map (MvPolynomial.eval (0 : Θ → ℂ)) = G0 := by
  ext q r
  simp only [Gpoly, G0, Matrix.map_apply, Matrix.of_apply, eval_lamPoly, lamAt, substXYAt_zero,
    B0, MvPolynomial.monomial_mul, one_mul, lamY_monomial, one_mul, eval_zero_lamYExp]
  have hsingle_ne_triple : ∀ (a : Fin 6) (m : ℕ) (t : UTriple),
      Finsupp.single a m ≠
        Finsupp.single t.1.1 1 + Finsupp.single t.1.2.1 1 + Finsupp.single t.1.2.2 1 := by
    intro a m t h
    by_cases h1 : t.1.1 = a
    · have := congrArg (fun β : Fin 6 →₀ ℕ => β t.1.2.1) h
      have h12 : t.1.2.1 ≠ a := h1 ▸ (ne_of_lt t.2.1).symm
      have h23 : t.1.2.1 ≠ t.1.2.2 := ne_of_lt t.2.2
      simp [h1, h12, h23] at this
    · have := congrArg (fun β : Fin 6 →₀ ℕ => β t.1.1) h
      simp [h1, (ne_of_lt t.2.1).symm, (ne_of_lt (lt_trans t.2.1 t.2.2)).symm] at this
  have hpair_ne_triple : ∀ (a b : Fin 6) (m n : ℕ) (t : UTriple),
      Finsupp.single a m + Finsupp.single b n ≠
        Finsupp.single t.1.1 1 + Finsupp.single t.1.2.1 1 + Finsupp.single t.1.2.2 1 := by
    intro a b m n t h
    have h12 := ne_of_lt t.2.1; have h23 := ne_of_lt t.2.2
    have h13 := ne_of_lt (lt_trans t.2.1 t.2.2)
    have hmem : ∀ x ∈ ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin 6)), x = a ∨ x = b := by
      intro x hx
      have hpos : 0 < (Finsupp.single t.1.1 1 + Finsupp.single t.1.2.1 1 +
          Finsupp.single t.1.2.2 1 : Fin 6 →₀ ℕ) x := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> simp
      rw [← h] at hpos
      by_cases ha : a = x
      · exact Or.inl ha.symm
      · by_cases hb : b = x
        · exact Or.inr hb.symm
        · simp [ha, hb] at hpos
    have c1 := hmem t.1.1 (by simp); have c2 := hmem t.1.2.1 (by simp)
    have c3 := hmem t.1.2.2 (by simp)
    rcases c1 with h1' | h1' <;> rcases c2 with h2' | h2' <;> rcases c3 with h3' | h3'
    all_goals first
      | exact h12 (h1'.trans h2'.symm)
      | exact h13 (h1'.trans h3'.symm)
      | exact h23 (h2'.trans h3'.symm)
  have hpair_eq_four : ∀ (a b : Fin 6) (m n : ℕ), 0 < m → 0 < n →
      ((∃ k : Fin 6, Finsupp.single a m + Finsupp.single b n = Finsupp.single k 4) ↔
        a = b ∧ m + n = 4) := by
    intro a b m n hm hn
    refine ⟨fun ⟨k, hk⟩ => ?_, fun ⟨hab, hmn⟩ => ⟨a, by subst hab; rw [← Finsupp.single_add, hmn]⟩⟩
    have hab : a = b := by
      by_contra hne
      by_cases hka : k = a
      · have := congrArg (fun β : Fin 6 →₀ ℕ => β b) hk
        simp [hka, hne] at this; omega
      · have := congrArg (fun β : Fin 6 →₀ ℕ => β a) hk
        simp [Finsupp.single_apply, hka] at this; omega
    subst hab
    have := congrArg expDeg hk; simp [expDeg_add, expDeg_single] at this
    exact ⟨rfl, this⟩
  have hsingle_eq_four : ∀ (a : Fin 6) (m : ℕ),
      ((∃ k : Fin 6, Finsupp.single a m = Finsupp.single k 4) ↔ m = 4) := by
    intro a m
    refine ⟨fun ⟨k, hk⟩ => ?_, fun hm => ⟨a, by rw [hm]⟩⟩
    have := congrArg expDeg hk; simp [expDeg_single] at this; exact this
  have hno_tr : ∀ (q r : BIdx),
      ¬ ∃ t : UTriple, isPaschTriple t = true ∧
        bidxExp q + bidxExp r =
          Finsupp.single t.1.1 1 + Finsupp.single t.1.2.1 1 + Finsupp.single t.1.2.2 1 := by
    rintro (⟨⟩ | a | a | a | ⟨⟩) (⟨⟩ | b | b | b | ⟨⟩) ⟨t, _, ht⟩ <;>
      simp only [bidxExp, zero_add, add_zero] at ht
    · have := congrArg expDeg ht
      rw [expDeg_add, expDeg_add, expDeg_single, expDeg_single, expDeg_single] at this
      simp [expDeg] at this
    all_goals first | exact hsingle_ne_triple _ _ t ht | exact hpair_ne_triple _ _ _ _ t ht
  simp only [hno_tr q r, or_false]
  cases q <;> cases r <;> simp only [bidxExp, zero_add, add_zero] <;> dsimp only [bidxDual]
  · rw [if_neg]
    · rfl
    · rintro ⟨k, hk⟩
      have := congrArg (fun β : Fin 6 →₀ ℕ => β k) hk; simp at this
  · simp [hsingle_eq_four]
  · simp [hsingle_eq_four]
  · simp [hsingle_eq_four]
  · simp [hsingle_eq_four]
  · simp [hsingle_eq_four]
  · simp [hpair_eq_four _ _ 1 1 (by omega) (by omega)]
  · simp [hpair_eq_four _ _ 1 2 (by omega) (by omega)]
  · simp [hpair_eq_four _ _ 1 3 (by omega) (by omega), BIdx.x1.injEq]
  · simp [hpair_eq_four _ _ 1 4 (by omega) (by omega)]
  · simp [hsingle_eq_four]
  · simp [hpair_eq_four _ _ 2 1 (by omega) (by omega)]
  · simp [hpair_eq_four _ _ 2 2 (by omega) (by omega), BIdx.x2.injEq]
  · simp [hpair_eq_four _ _ 2 3 (by omega) (by omega)]
  · simp [hpair_eq_four _ _ 2 4 (by omega) (by omega)]
  · simp [hsingle_eq_four]
  · simp [hpair_eq_four _ _ 3 1 (by omega) (by omega), BIdx.x3.injEq]
  · simp [hpair_eq_four _ _ 3 2 (by omega) (by omega)]
  · simp [hpair_eq_four _ _ 3 3 (by omega) (by omega)]
  · simp [hpair_eq_four _ _ 3 4 (by omega) (by omega)]
  · simp [hsingle_eq_four]
  · simp [hpair_eq_four _ _ 4 1 (by omega) (by omega)]
  · simp [hpair_eq_four _ _ 4 2 (by omega) (by omega)]
  · simp [hpair_eq_four _ _ 4 3 (by omega) (by omega)]
  · simp [hpair_eq_four _ _ 4 4 (by omega) (by omega)]

private lemma G0_mul_self : G0 * G0 = 1 := by
  ext q r
  simp only [G0, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (bidxDual r)]
  · simp [bidxDual_invol]
  · intro s _ hs
    have : s ≠ bidxDual r := hs
    have : bidxDual r ≠ s := hs.symm
    have hne : s ≠ bidxDual r := hs
    rw [if_neg hne, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma det_G0_ne_zero : G0.det ≠ 0 := by
  intro h0
  have h1 : (G0 * G0).det = 1 := by rw [G0_mul_self, Matrix.det_one]
  rw [Matrix.det_mul, h0, zero_mul] at h1
  exact zero_ne_one h1

/-- Auxiliary `6 × 6` matrix `M3poly` (`M3poly(0) = 1`) for the cubic spanning elements in `I_Y(θ)`,
and the full denominator `Δ` and numerators `Num v`. -/
private noncomputable def M3poly : Matrix (Fin 6) (Fin 6) (MvPolynomial Θ ℂ) :=
  Matrix.of fun v k =>
    if h : k = v then lamCoeff k
    else -(MvPolynomial.X (.t k) * MvPolynomial.X (.b ⟨(k, v), h⟩))

private def t012 : UTriple :=
  ⟨(0, 1, 2), Fin.mk_lt_mk.mpr (by norm_num), Fin.mk_lt_mk.mpr (by norm_num)⟩

private noncomputable def extraPoly : MvPolynomial Θ ℂ :=
  Epoly.det * M3poly.det *
    (∏ i : NzFin6, (1 + MvPolynomial.X (.lam i))) *
    (1 + MvPolynomial.X (.c t012))

private noncomputable def detG : MvPolynomial Θ ℂ := Gpoly.det

private noncomputable def Δpoly : MvPolynomial Θ ℂ := detG * extraPoly

private noncomputable def NumRaw (v : Var) : MvPolynomial Θ ℂ :=
  ∑ q : BIdx, Gpoly.adjugate v.2 q * Hpoly v.1 q

private noncomputable def NumPoly (v : Var) : MvPolynomial Θ ℂ :=
  NumRaw v * extraPoly

private lemma eval_zero_extraPoly : MvPolynomial.eval (0 : Θ → ℂ) extraPoly = 1 := by
  have hE : Epoly.map (MvPolynomial.eval (0 : Θ → ℂ)) = 1 := by
    ext k j; by_cases h : k = j <;> simp [Epoly, Matrix.one_apply, h]
  have hM3 : M3poly.map (MvPolynomial.eval (0 : Θ → ℂ)) = 1 := by
    ext v k
    by_cases h : k = v
    · subst h; by_cases h0 : k = 0 <;> simp [M3poly, lamCoeff, h0]
    · simp [M3poly, h, Ne.symm h]
  have hEd : MvPolynomial.eval (0 : Θ → ℂ) Epoly.det = 1 := by
    rw [RingHom.map_det]; change (Epoly.map (MvPolynomial.eval 0)).det = 1; rw [hE, Matrix.det_one]
  have hM3d : MvPolynomial.eval (0 : Θ → ℂ) M3poly.det = 1 := by
    rw [RingHom.map_det]; change (M3poly.map (MvPolynomial.eval 0)).det = 1
    rw [hM3, Matrix.det_one]
  simp only [extraPoly, map_mul, hEd, hM3d, one_mul, map_prod, map_add, map_one,
    MvPolynomial.eval_X, Pi.zero_apply, add_zero, Finset.prod_const_one]

private lemma eval_zero_Δpoly : MvPolynomial.eval (0 : Θ → ℂ) Δpoly ≠ 0 := by
  rw [Δpoly, map_mul, eval_zero_extraPoly, mul_one, detG, RingHom.map_det]
  change (Gpoly.map (MvPolynomial.eval 0)).det ≠ 0
  rw [Gpoly_at_zero]
  exact det_G0_ne_zero

private noncomputable def Φat (θ : Θ → ℂ) (v : Var) : ℂ :=
  MvPolynomial.eval θ (NumPoly v) / MvPolynomial.eval θ Δpoly

private lemma Φat_eq_raw {θ : Θ → ℂ} (hθ : MvPolynomial.eval θ Δpoly ≠ 0) (v : Var) :
    Φat θ v = MvPolynomial.eval θ (NumRaw v) / MvPolynomial.eval θ detG := by
  simp only [Φat, NumPoly, Δpoly, map_mul]
  have hex : MvPolynomial.eval θ extraPoly ≠ 0 :=
    right_ne_zero_of_mul (by rwa [Δpoly, map_mul] at hθ)
  exact mul_div_mul_right _ _ hex

/-- The Macaulay annihilator ideals `IY θ` (in `Y`-coordinates) and `IX θ` (in `X`-coordinates). -/
private noncomputable def IY (θ : Θ → ℂ) : Ideal P6 :=
  { carrier := { f : P6 | ∀ g : P6, lamY θ (g * f) = 0 }
    add_mem' := fun {f1 f2} h1 h2 g => by rw [mul_add, map_add, h1, h2, add_zero]
    zero_mem' := fun g => by rw [mul_zero, map_zero]
    smul_mem' := fun r f hf g => by rw [smul_eq_mul, ← mul_assoc, hf] }

private noncomputable def IX (θ : Θ → ℂ) : Ideal P6 :=
  { carrier := { f : P6 | ∀ g : P6, lamAt θ (g * f) = 0 }
    add_mem' := fun {f1 f2} h1 h2 g => by
      simp only [lamAt, map_mul, mul_add, map_add] at h1 h2 ⊢
      rw [h1, h2, add_zero]
    zero_mem' := fun g => by simp [lamAt]
    smul_mem' := fun r f hf g => by
      change lamAt θ (g * (r * f)) = 0
      rw [← mul_assoc]; exact hf (g * r) }

/-- When `det E(θ) ≠ 0`, `substXYAt θ` is a `ℂ`-algebra automorphism of `P6` mapping `IX θ` to
`IY θ`. -/
private noncomputable def quotIXEquivIY {θ : Θ → ℂ}
    (hE : (Epoly.map (MvPolynomial.eval θ)).det ≠ 0) :
    (P6 ⧸ IX θ) ≃ₐ[ℂ] (P6 ⧸ IY θ) := by
  let E : Matrix (Fin 6) (Fin 6) ℂ := Epoly.map (MvPolynomial.eval θ)
  let Einv : Matrix (Fin 6) (Fin 6) ℂ := E⁻¹
  have hEE : E * Einv = 1 := Matrix.mul_nonsing_inv E (Ne.isUnit hE)
  have hE'E : Einv * E = 1 := Matrix.nonsing_inv_mul E (Ne.isUnit hE)
  let invSubst : P6 →ₐ[ℂ] P6 := MvPolynomial.aeval fun j : Fin 6 =>
    ∑ k : Fin 6, MvPolynomial.C (Einv j k) * (MvPolynomial.X k - MvPolynomial.C (θ (.p k)))
  have hcomp1 : (substXYAt θ).comp invSubst = AlgHom.id ℂ P6 := by
    apply MvPolynomial.algHom_ext; intro j
    simp only [AlgHom.comp_apply, AlgHom.id_apply, invSubst, MvPolynomial.aeval_X, map_sum,
      map_mul, map_sub, substXYAt, MvPolynomial.algHom_C, algebraMap_eq]
    have hEev : ∀ k : Fin 6,
        MvPolynomial.C (θ (.p k)) +
          (∑ m' : Fin 6, MvPolynomial.C (MvPolynomial.eval θ (Epoly k m')) * MvPolynomial.X m') -
        MvPolynomial.C (θ (.p k)) =
        ∑ m' : Fin 6, MvPolynomial.C (E k m') * MvPolynomial.X m' := fun _ =>
      add_sub_cancel_left _ _
    simp_rw [hEev, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcoeff : ∀ m : Fin 6,
        (∑ k : Fin 6, MvPolynomial.C (Einv j k) * (MvPolynomial.C (E k m) * MvPolynomial.X m)) =
        MvPolynomial.C ((Einv * E) j m) * MvPolynomial.X m := fun m => by
      rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by rw [map_mul, mul_assoc]
    simp_rw [hcoeff, hE'E, Matrix.one_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro m _ hmj; rw [if_neg hmj.symm, map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hcomp2 : invSubst.comp (substXYAt θ) = AlgHom.id ℂ P6 := by
    apply MvPolynomial.algHom_ext; intro k
    simp only [AlgHom.comp_apply, AlgHom.id_apply, substXYAt, MvPolynomial.aeval_X, map_add,
      map_sum, map_mul, invSubst, MvPolynomial.algHom_C, algebraMap_eq]
    have hsum_eq : (∑ j : Fin 6, MvPolynomial.C (MvPolynomial.eval θ (Epoly k j)) *
          ∑ m : Fin 6, MvPolynomial.C (Einv j m) *
            (MvPolynomial.X m - MvPolynomial.C (θ (.p m)))) =
        MvPolynomial.X k - MvPolynomial.C (θ (.p k)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hcoeff : ∀ m : Fin 6,
          (∑ j : Fin 6, MvPolynomial.C (MvPolynomial.eval θ (Epoly k j)) *
            (MvPolynomial.C (Einv j m) * (MvPolynomial.X m - MvPolynomial.C (θ (.p m))))) =
          MvPolynomial.C ((E * Einv) k m) * (MvPolynomial.X m - MvPolynomial.C (θ (.p m))) :=
        fun m => by
          rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by rw [map_mul, mul_assoc]; rfl
      simp_rw [hcoeff, hEE, Matrix.one_apply]
      rw [Finset.sum_eq_single k]
      · simp
      · intro m _ hmk; rw [if_neg hmk.symm, map_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [hsum_eq]; ring
  have hsurj : Function.Surjective (substXYAt θ) := fun y =>
    ⟨invSubst y, AlgHom.congr_fun hcomp1 y⟩
  have hmem : ∀ f : P6, f ∈ IX θ ↔ substXYAt θ f ∈ IY θ := fun f =>
    ⟨fun hf g => by obtain ⟨g', rfl⟩ := hsurj g; simpa [lamAt, map_mul] using hf g',
     fun hf g => by simpa [lamAt, map_mul] using hf (substXYAt θ g)⟩
  let eAlg : P6 ≃ₐ[ℂ] P6 := AlgEquiv.ofAlgHom (substXYAt θ) invSubst hcomp1 hcomp2
  exact Ideal.quotientEquivAlgOfEq ℂ (Ideal.ext fun y => by
    change y ∈ Ideal.map eAlg.toRingHom (IX θ) ↔ y ∈ IY θ
    constructor
    · intro hy
      refine Submodule.span_induction ?_ (IY θ).zero_mem
        (fun _ _ _ _ => (IY θ).add_mem) (fun a _ _ hb => (IY θ).smul_mem a hb) hy
      rintro _ ⟨f, hf, rfl⟩
      exact (hmem f).mp hf
    · intro hy
      have hy' : substXYAt θ (invSubst y) = y := AlgHom.congr_fun hcomp1 y
      have hmem' : invSubst y ∈ IX θ := (hmem (invSubst y)).mpr (by rwa [hy'])
      simpa [eAlg, hy'] using Ideal.mem_map_of_mem eAlg.toRingHom hmem') |> fun h =>
    (Ideal.quotientEquivAlg (IX θ) (Ideal.map eAlg.toRingHom (IX θ)) eAlg
      (Ideal.ext fun _ => Iff.rfl)).trans h

/-- Fundamental evaluation identities for `lamY θ`: `w4 = Y_0^4 - t_0 Y_0^3` evaluates at `0`,
`Y_i^4` evaluates at `t_i e_i`, and `IY θ` contains the 5 Macaulay border families, proving
`finrank ℂ (P6 ⧸ IY θ) ≤ 20`. -/
private lemma lamY_mul_w4 (θ : Θ → ℂ) (f : P6) :
    lamY θ (f * (MvPolynomial.X 0 ^ 4 - MvPolynomial.C (θ (.t 0)) * MvPolynomial.X 0 ^ 3)) =
      MvPolynomial.eval 0 f := by
  have hmon : ∀ β : Fin 6 →₀ ℕ,
      lamY θ (MvPolynomial.monomial β 1 *
          (MvPolynomial.X 0 ^ 4 - MvPolynomial.C (θ (.t 0)) * MvPolynomial.X 0 ^ 3)) =
        if β = 0 then 1 else 0 := by
    intro β
    have hx : ∀ k : ℕ, (MvPolynomial.X (0 : Fin 6) ^ k : P6) =
        MvPolynomial.monomial (Finsupp.single 0 k) 1 := fun k => MvPolynomial.X_pow_eq_monomial
    rw [mul_sub, ← mul_assoc, mul_comm (MvPolynomial.monomial β 1) (MvPolynomial.C _),
      mul_assoc, hx 4, hx 3, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul,
      MvPolynomial.C_mul_monomial, one_mul, mul_one, map_sub, lamY_monomial, lamY_monomial, one_mul]
    by_cases hpure : β = Finsupp.single 0 (β 0)
    · conv_lhs => rw [hpure]
      rw [← Finsupp.single_add, ← Finsupp.single_add, lamYExp_pure 0 (by omega)]
      have hl0 : MvPolynomial.eval θ (lamCoeff 0) = 1 := by simp [lamCoeff]
      by_cases hm : β 0 = 0
      · have hβ0 : β = 0 := by rw [hpure, hm, Finsupp.single_zero]
        rw [hm, lamYExp_pure_lt4 0 (by omega), if_pos hβ0]
        simp [hl0]
      · have hβne : β ≠ 0 := fun h => hm (by simp [h])
        rw [lamYExp_pure 0 (by omega), if_neg hβne]
        simp only [map_mul, hl0, one_mul, map_pow, MvPolynomial.eval_X]
        have he : β 0 + 4 - 4 = (β 0 + 3 - 4) + 1 := by omega
        rw [he, pow_succ']; ring
    · have hβne : β ≠ 0 := fun h => hpure (by simp [h])
      obtain ⟨j, hj0, hjpos⟩ : ∃ j : Fin 6, j ≠ 0 ∧ 0 < β j := by
        by_contra hall; push Not at hall
        refine hpure (Finsupp.ext fun j => ?_)
        by_cases h : j = 0
        · subst h; simp
        · have := hall j h; simp [Ne.symm h]; omega
      have h1 : lamYExp (β + Finsupp.single 0 4) = 0 :=
        lamYExp_eq_zero_of_mixed_deg_ge4 (by rw [expDeg_add, expDeg_single]; omega)
          ⟨0, j, hj0.symm, by simp, by simp [hjpos]⟩
      have h2 : lamYExp (β + Finsupp.single 0 3) = 0 :=
        lamYExp_eq_zero_of_mixed_deg_ge4
          (by
            have hle : β j ≤ expDeg β := Finset.single_le_sum (f := fun k => β k)
              (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr (by omega))
            rw [expDeg_add, expDeg_single]; omega)
          ⟨0, j, hj0.symm, by simp, by simp [hjpos]⟩
      simp [h1, h2, hβne]
  conv_lhs => rw [f.as_sum, Finset.sum_mul, map_sum]
  conv_rhs => rw [f.as_sum, map_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  have hm : MvPolynomial.monomial β (MvPolynomial.coeff β f) =
      MvPolynomial.coeff β f • MvPolynomial.monomial β 1 := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hm, smul_mul_assoc, LinearMap.map_smul, hmon β, smul_eq_mul, ← MvPolynomial.C_mul',
    map_mul, MvPolynomial.eval_C]
  congr 1
  rw [MvPolynomial.eval_monomial, one_mul]
  by_cases hβ : β = 0
  · subst hβ; simp
  · rw [if_neg hβ]
    obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hβ
    symm; rw [Finsupp.prod, Finset.prod_eq_zero hj]
    exact zero_pow (Finsupp.mem_support_iff.mp hj)

private lemma lamY_mul_X_pow4 (θ : Θ → ℂ) (i : Fin 6) (f : P6) :
    lamY θ (f * MvPolynomial.X i ^ 4) =
      MvPolynomial.eval θ (lamCoeff i) * MvPolynomial.eval (Pi.single i (θ (.t i))) f := by
  have hmon : ∀ β : Fin 6 →₀ ℕ,
      lamY θ (MvPolynomial.monomial β 1 * MvPolynomial.X i ^ 4) =
        MvPolynomial.eval θ (lamCoeff i) *
          MvPolynomial.eval (Pi.single i (θ (.t i))) (MvPolynomial.monomial β 1) := by
    intro β
    rw [show (MvPolynomial.X i ^ 4 : P6) = MvPolynomial.monomial (Finsupp.single i 4) 1 from
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul, lamY_monomial, one_mul,
      MvPolynomial.eval_monomial, one_mul]
    by_cases hpure : β = Finsupp.single i (β i)
    · conv_lhs => rw [hpure]
      conv_rhs => rw [hpure]
      have hps : ((Finsupp.single i (β i) : Fin 6 →₀ ℕ).prod
          fun k e => (Pi.single i (θ (.t i)) : Fin 6 → ℂ) k ^ e) = θ (.t i) ^ β i := by
        let g : Fin 6 → ℕ → ℂ := fun k e => (Pi.single i (θ (.t i)) : Fin 6 → ℂ) k ^ e
        change Finsupp.prod (Finsupp.single i (β i)) g = _
        rw [@Finsupp.prod_single_index (Fin 6) ℕ ℂ _ _ i (β i) g (pow_zero _)]
        simp only [g, Pi.single_eq_same]
      rw [← Finsupp.single_add, lamYExp_pure i (by omega), map_mul, map_pow, MvPolynomial.eval_X,
        show β i + 4 - 4 = β i from by omega, hps]
    · obtain ⟨j, hji, hjpos⟩ : ∃ j : Fin 6, j ≠ i ∧ 0 < β j := by
        by_contra hall; push Not at hall
        refine hpure (Finsupp.ext fun j => ?_)
        by_cases h : j = i
        · subst h; simp
        · have := hall j h; simp [Ne.symm h]; omega
      rw [lamYExp_eq_zero_of_mixed_deg_ge4 (by rw [expDeg_add, expDeg_single]; omega)
        ⟨i, j, hji.symm, by simp, by simp [hjpos]⟩, map_zero]
      have h0 : (β.prod fun k e => (Pi.single i (θ (.t i)) : Fin 6 → ℂ) k ^ e) = 0 := by
        rw [Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr (by omega : β j ≠ 0))]
        rw [Pi.single_eq_of_ne hji, zero_pow (by omega)]
      rw [h0, mul_zero]
  conv_lhs => rw [f.as_sum, Finset.sum_mul, map_sum]
  conv_rhs => rw [f.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  have hm : MvPolynomial.monomial β (MvPolynomial.coeff β f) =
      MvPolynomial.coeff β f • MvPolynomial.monomial β 1 := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hm, smul_mul_assoc, LinearMap.map_smul, smul_eq_mul, hmon β, ← MvPolynomial.C_mul',
    map_mul, MvPolynomial.eval_C]
  ring

private lemma eq_single_one_of_expDeg_one {β : Fin 6 →₀ ℕ} (hd : expDeg β = 1) :
    ∃ v : Fin 6, β = Finsupp.single v 1 := by
  obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr
    (fun h : β = 0 => by rw [h] at hd; simp [expDeg] at hd)
  have hvp : 0 < β v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
  have hle : β v ≤ expDeg β :=
    Finset.single_le_sum (f := fun m => β m) (fun _ _ => Nat.zero_le _) hv
  refine ⟨v, Finsupp.ext fun j => ?_⟩
  by_cases hj : j = v
  · rw [hj, Finsupp.single_eq_same]; omega
  · rw [Finsupp.single_eq_of_ne hj]
    by_contra hne
    have hjp : 0 < β j := Nat.pos_of_ne_zero hne
    have hsub : ({v, j} : Finset (Fin 6)) ⊆ β.support := fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hv
      · exact Finsupp.mem_support_iff.mpr ((Finset.mem_singleton.mp hx') ▸ hne)
    have h2 : β v + β j ≤ expDeg β := by
      rw [← Finset.sum_pair (Ne.symm hj)]
      exact Finset.sum_le_sum_of_subset (f := fun m => β m) hsub
    omega

private lemma two_le_expDeg_of_ne_zero_ne_single {β : Fin 6 →₀ ℕ}
    (h0 : β ≠ 0) (h1 : ∀ v : Fin 6, β ≠ Finsupp.single v 1) : 2 ≤ expDeg β := by
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr h0
  have hjp : 0 < β j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
  have hle : β j ≤ expDeg β :=
    Finset.single_le_sum (f := fun m => β m) (fun _ _ => Nat.zero_le _) hj
  by_contra hlt
  obtain ⟨v, hv⟩ := eq_single_one_of_expDeg_one (by omega : expDeg β = 1)
  exact h1 v hv

private lemma IY_relations {θ : Θ → ℂ} :
    let w4 : P6 := MvPolynomial.X 0 ^ 4 - MvPolynomial.C (θ (.t 0)) * MvPolynomial.X 0 ^ 3
    let w3 : Fin 6 → P6 := fun k =>
      MvPolynomial.X k ^ 3 - MvPolynomial.C (θ (.t k)) * MvPolynomial.X k ^ 2
    (∀ i : Fin 6, MvPolynomial.X i ^ 5 - MvPolynomial.C (θ (.t i)) * MvPolynomial.X i ^ 4 ∈ IY θ) ∧
    (∀ i : Fin 6, MvPolynomial.X i ^ 4 - MvPolynomial.C (θ (.t i)) * MvPolynomial.X i ^ 3 -
      MvPolynomial.C (MvPolynomial.eval θ (lamCoeff i)) * w4 ∈ IY θ) ∧
    (∀ u v : Fin 6, u ≠ v → MvPolynomial.X u ^ 3 * MvPolynomial.X v ∈ IY θ) ∧
    (∀ p : DPair, MvPolynomial.X p.1.1 ^ 2 * MvPolynomial.X p.1.2 -
      MvPolynomial.C (θ (.b p)) * w4 ∈ IY θ) ∧
    ((M3poly.map (MvPolynomial.eval θ)).det ≠ 0 →
      ∀ p : UPair, ∃ d : Fin 6 → ℂ,
        MvPolynomial.X p.1.1 * MvPolynomial.X p.1.2 -
          MvPolynomial.C (θ (.a p)) * w4 -
          ∑ k : Fin 6, MvPolynomial.C (d k) * w3 k ∈ IY θ) := by
  intro w4 w3
  have mem_of_mon : ∀ f : P6, (∀ β : Fin 6 →₀ ℕ, lamY θ (MvPolynomial.monomial β 1 * f) = 0) →
      f ∈ IY θ := fun f hf g => by
    rw [g.as_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun β _ => ?_
    have hm : MvPolynomial.monomial β (MvPolynomial.coeff β g) =
        MvPolynomial.coeff β g • MvPolynomial.monomial β 1 := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hm, smul_mul_assoc, LinearMap.map_smul, hf β, smul_zero]
  have hw4_mon : ∀ β : Fin 6 →₀ ℕ, lamY θ (MvPolynomial.monomial β 1 * w4) =
      if β = 0 then 1 else 0 := fun β => by
    rw [lamY_mul_w4, MvPolynomial.eval_monomial, one_mul]
    by_cases h : β = 0
    · subst h; simp
    · rw [if_neg h]
      obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr h
      exact Finset.prod_eq_zero hj (zero_pow (Finsupp.mem_support_iff.mp hj))
  have hw3_mon : ∀ (k : Fin 6) (β : Fin 6 →₀ ℕ),
      lamY θ (MvPolynomial.monomial β 1 * w3 k) =
        ∑ v : Fin 6, if β = Finsupp.single v 1 then
          MvPolynomial.eval θ (M3poly v k) else 0 := by
    intro k β
    have hxk : ∀ m : ℕ, (MvPolynomial.X k ^ m : P6) =
        MvPolynomial.monomial (Finsupp.single k m) 1 := fun _ => MvPolynomial.X_pow_eq_monomial
    have hsub_w3 : MvPolynomial.monomial β 1 * w3 k =
        MvPolynomial.monomial (β + Finsupp.single k 3) 1 -
        MvPolynomial.monomial (β + Finsupp.single k 2) (θ (.t k)) := by
      dsimp only [w3]
      rw [mul_sub, ← mul_assoc, mul_comm (MvPolynomial.monomial β 1) (MvPolynomial.C _),
        mul_assoc, hxk 3, hxk 2, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul,
        MvPolynomial.C_mul_monomial, one_mul, mul_one]
    rw [hsub_w3, map_sub, lamY_monomial, lamY_monomial, one_mul]
    by_cases hdeg1 : expDeg β = 1
    · obtain ⟨v, rfl⟩ := eq_single_one_of_expDeg_one hdeg1
      have hrhs : (∑ u : Fin 6, if Finsupp.single v 1 = Finsupp.single u 1 then
          MvPolynomial.eval θ (M3poly u k) else 0) = MvPolynomial.eval θ (M3poly v k) := by
        rw [Finset.sum_eq_single v]
        · simp
        · intro u _ huv
          refine if_neg fun h => huv ?_
          have := congrArg (fun γ : Fin 6 →₀ ℕ => γ u) h
          simp [huv] at this
        · intro h; exact absurd (Finset.mem_univ v) h
      rw [hrhs]
      by_cases hkv : k = v
      · subst hkv
        rw [← Finsupp.single_add, ← Finsupp.single_add, lamYExp_pure k (by omega),
          lamYExp_pure_lt4 k (by omega)]
        simp [M3poly]
      · have h1 : lamYExp (Finsupp.single v 1 + Finsupp.single k 3) = 0 :=
          lamYExp_eq_zero_of_mixed_deg_ge4 (by simp [expDeg_add, expDeg_single])
            ⟨v, k, Ne.symm hkv, by simp, by simp⟩
        have h2 : lamYExp (Finsupp.single v 1 + Finsupp.single k 2) =
            MvPolynomial.X (.b ⟨(k, v), hkv⟩) := by
          rw [add_comm]; exact lamYExp_b ⟨(k, v), hkv⟩
        simp [h1, h2, M3poly, hkv]
    · have hrhs : (∑ v : Fin 6, if β = Finsupp.single v 1 then
          MvPolynomial.eval θ (M3poly v k) else 0) = 0 :=
        Finset.sum_eq_zero fun v _ => if_neg fun h => hdeg1 (by simp [h, expDeg_single])
      rw [hrhs]
      by_cases hβ0 : β = 0
      · subst hβ0
        simp [lamYExp_pure_lt4 k (show 3 < 4 by omega), lamYExp_pure_lt4 k (show 2 < 4 by omega)]
      · have hdeg2 : 2 ≤ expDeg β := by
          have hpos : 0 < expDeg β := by
            obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hβ0
            exact Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj))
              (Finset.single_le_sum (f := fun m => β m) (fun _ _ => Nat.zero_le _) hj)
          omega
        by_cases hpure : β = Finsupp.single k (β k)
        · have hbk : 2 ≤ β k := by
            have := congrArg expDeg hpure; rw [expDeg_single] at this; omega
          conv_lhs => rw [hpure]
          rw [← Finsupp.single_add, ← Finsupp.single_add, lamYExp_pure k (by omega),
            lamYExp_pure k (by omega)]
          simp only [map_mul, map_pow, MvPolynomial.eval_X]
          have he : β k + 3 - 4 = (β k + 2 - 4) + 1 := by omega
          rw [he, pow_succ']; ring
        · obtain ⟨j, hjk, hjpos⟩ : ∃ j : Fin 6, j ≠ k ∧ 0 < β j := by
            by_contra hall; push Not at hall
            refine hpure (Finsupp.ext fun j => ?_)
            by_cases h : j = k
            · subst h; simp
            · have := hall j h; simp [Ne.symm h]; omega
          rw [lamYExp_eq_zero_of_mixed_deg_ge4 (by rw [expDeg_add, expDeg_single]; omega)
              ⟨k, j, hjk.symm, by simp, by simp [hjpos]⟩,
            lamYExp_eq_zero_of_mixed_deg_ge4 (by rw [expDeg_add, expDeg_single]; omega)
              ⟨k, j, hjk.symm, by simp, by simp [hjpos]⟩]
          simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Y_i^5 - t_i Y_i^4
    intro i
    refine mem_of_mon _ fun β => ?_
    have h5 : MvPolynomial.monomial β 1 * (MvPolynomial.X i : P6) ^ 5 =
        (MvPolynomial.monomial β 1 * MvPolynomial.X i) * MvPolynomial.X i ^ 4 := by ring
    have h4 : MvPolynomial.monomial β 1 * (MvPolynomial.C (θ (.t i)) * MvPolynomial.X i ^ 4) =
        (MvPolynomial.C (θ (.t i)) * MvPolynomial.monomial β 1) * MvPolynomial.X i ^ 4 := by ring
    rw [mul_sub, map_sub, h5, h4, lamY_mul_X_pow4, lamY_mul_X_pow4, map_mul, map_mul,
      MvPolynomial.eval_X, MvPolynomial.eval_C, Pi.single_eq_same]
    ring
  · -- (2) Y_i^4 - t_i Y_i^3 - lam_i w4
    intro i
    refine mem_of_mon _ fun β => ?_
    have hxi : ∀ m : ℕ, (MvPolynomial.X i ^ m : P6) =
        MvPolynomial.monomial (Finsupp.single i m) 1 := fun _ => MvPolynomial.X_pow_eq_monomial
    rw [mul_sub, mul_sub, map_sub, map_sub, ← mul_assoc _ (MvPolynomial.C _) w4,
      mul_comm (MvPolynomial.monomial β 1) (MvPolynomial.C _), mul_assoc,
      show MvPolynomial.C (MvPolynomial.eval θ (lamCoeff i)) * (MvPolynomial.monomial β 1 * w4) =
        MvPolynomial.eval θ (lamCoeff i) • (MvPolynomial.monomial β 1 * w4) from
        (Algebra.smul_def _ _).symm,
      LinearMap.map_smul, smul_eq_mul, hw4_mon,
      show MvPolynomial.monomial β 1 * (MvPolynomial.C (θ (.t i)) * MvPolynomial.X i ^ 3) =
        MvPolynomial.C (θ (.t i)) * (MvPolynomial.monomial β 1 * MvPolynomial.X i ^ 3) from by ring,
      hxi 4, hxi 3, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul,
      MvPolynomial.C_mul_monomial, one_mul, mul_one, lamY_monomial, lamY_monomial, one_mul]
    by_cases hpure : β = Finsupp.single i (β i)
    · by_cases hm : β i = 0
      · have hβ0 : β = 0 := by rw [hpure, hm, Finsupp.single_zero]
        rw [if_pos hβ0, hβ0, zero_add, zero_add, lamYExp_pure i (by omega),
          lamYExp_pure_lt4 i (by omega)]; simp
      · have hβne : β ≠ 0 := fun h => hm (by simp [h])
        rw [if_neg hβne]; conv_lhs => rw [hpure]
        rw [← Finsupp.single_add, ← Finsupp.single_add, lamYExp_pure i (by omega),
          lamYExp_pure i (by omega)]
        simp only [map_mul, map_pow, MvPolynomial.eval_X, mul_zero, sub_zero]
        have he : β i + 4 - 4 = (β i + 3 - 4) + 1 := by omega
        rw [he, pow_succ']; ring
    · have hβne : β ≠ 0 := fun h => hpure (by simp [h])
      obtain ⟨j, hji, hjpos⟩ : ∃ j : Fin 6, j ≠ i ∧ 0 < β j := by
        by_contra hall; push Not at hall
        refine hpure (Finsupp.ext fun j => ?_)
        by_cases h : j = i
        · subst h; simp
        · have := hall j h; simp [Ne.symm h]; omega
      have hle : β j ≤ expDeg β := Finset.single_le_sum (f := fun m => β m)
        (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr (by omega))
      rw [lamYExp_eq_zero_of_mixed_deg_ge4 (by rw [expDeg_add, expDeg_single]; omega)
          ⟨i, j, hji.symm, by simp, by simp [hjpos]⟩,
        lamYExp_eq_zero_of_mixed_deg_ge4 (by rw [expDeg_add, expDeg_single]; omega)
          ⟨i, j, hji.symm, by simp, by simp [hjpos]⟩,
        if_neg hβne]
      simp
  · -- (3) Y_u^3 Y_v
    intro u v huv
    refine mem_of_mon _ fun β => ?_
    rw [show (MvPolynomial.X u ^ 3 * MvPolynomial.X v : P6) =
        MvPolynomial.monomial (Finsupp.single u 3 + Finsupp.single v 1) 1 from by
        rw [MvPolynomial.X_pow_eq_monomial, X_eq_mon, MvPolynomial.monomial_mul, one_mul],
      MvPolynomial.monomial_mul, one_mul, lamY_monomial, one_mul,
      lamYExp_eq_zero_of_mixed_deg_ge4 (by simp [expDeg_add, expDeg_single])
        ⟨u, v, huv, by simp, by simp⟩,
      map_zero]
  · -- (4) Y_u^2 Y_v - b_{u,v} w4
    intro p
    refine mem_of_mon _ fun β => ?_
    rw [mul_sub, map_sub,
      show MvPolynomial.monomial β 1 * (MvPolynomial.C (θ (.b p)) * w4) =
        θ (.b p) • (MvPolynomial.monomial β 1 * w4) from by
        rw [← mul_assoc, mul_comm (MvPolynomial.monomial β 1), mul_assoc, MvPolynomial.C_mul'],
      LinearMap.map_smul, smul_eq_mul, hw4_mon,
      show (MvPolynomial.X p.1.1 ^ 2 * MvPolynomial.X p.1.2 : P6) =
        MvPolynomial.monomial (Finsupp.single p.1.1 2 + Finsupp.single p.1.2 1) 1 from by
        rw [MvPolynomial.X_pow_eq_monomial, X_eq_mon, MvPolynomial.monomial_mul, one_mul],
      MvPolynomial.monomial_mul, one_mul, lamY_monomial, one_mul]
    by_cases hβ0 : β = 0
    · subst hβ0; simp [lamYExp_b]
    · have hpos : 0 < expDeg β := by
        obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hβ0
        exact Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj))
          (Finset.single_le_sum (f := fun m => β m) (fun _ _ => Nat.zero_le _) hj)
      rw [lamYExp_eq_zero_of_mixed_deg_ge4 (by simp [expDeg_add, expDeg_single]; omega)
        ⟨p.1.1, p.1.2, p.2, by simp, by simp⟩, if_neg hβ0]
      simp
  · -- (5) Y_u Y_v - a_{u,v} w4 - ∑_k d_k w3_k
    intro hM3 p
    let M3 : Matrix (Fin 6) (Fin 6) ℂ := M3poly.map (MvPolynomial.eval θ)
    let rhs : Fin 6 → ℂ := fun v =>
      MvPolynomial.eval θ
        (lamYExp (Finsupp.single v 1 + (Finsupp.single p.1.1 1 + Finsupp.single p.1.2 1)))
    let d : Fin 6 → ℂ := M3⁻¹ *ᵥ rhs
    have hMd : M3 *ᵥ d = rhs := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M3 (Ne.isUnit hM3), Matrix.one_mulVec]
    refine ⟨d, mem_of_mon _ fun β => ?_⟩
    rw [mul_sub, mul_sub, map_sub, map_sub,
      ← mul_assoc _ (MvPolynomial.C (θ (.a p))) w4,
      mul_comm (MvPolynomial.monomial β 1) (MvPolynomial.C (θ (.a p))), mul_assoc,
      show MvPolynomial.C (θ (.a p)) * (MvPolynomial.monomial β 1 * w4) =
        θ (.a p) • (MvPolynomial.monomial β 1 * w4) from MvPolynomial.C_mul',
      LinearMap.map_smul, smul_eq_mul, hw4_mon, Finset.mul_sum, map_sum]
    have hsum_w3 : (∑ k : Fin 6,
        lamY θ (MvPolynomial.monomial β 1 * (MvPolynomial.C (d k) * w3 k))) =
        ∑ v : Fin 6, if β = Finsupp.single v 1 then rhs v else 0 := by
      have hterm : ∀ k : Fin 6,
          lamY θ (MvPolynomial.monomial β 1 * (MvPolynomial.C (d k) * w3 k)) =
            ∑ v : Fin 6, if β = Finsupp.single v 1 then M3 v k * d k else 0 := fun k => by
        rw [← mul_assoc, mul_comm (MvPolynomial.monomial β 1), mul_assoc,
          show MvPolynomial.C (d k) * (MvPolynomial.monomial β 1 * w3 k) =
            d k • (MvPolynomial.monomial β 1 * w3 k) from MvPolynomial.C_mul',
          LinearMap.map_smul, smul_eq_mul, hw3_mon, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs
        · change d k * M3 v k = M3 v k * d k; ring
        · ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : β = Finsupp.single v 1
      · simp only [if_pos hv]
        exact congrFun hMd v
      · simp [hv]
    rw [hsum_w3, show (MvPolynomial.X p.1.1 * MvPolynomial.X p.1.2 : P6) =
        MvPolynomial.monomial (Finsupp.single p.1.1 1 + Finsupp.single p.1.2 1) 1 from by
        rw [X_eq_mon, X_eq_mon, MvPolynomial.monomial_mul, one_mul],
      MvPolynomial.monomial_mul, one_mul, lamY_monomial, one_mul]
    by_cases hβ0 : β = 0
    · subst hβ0
      have h0s : ∀ v : Fin 6, (0 : Fin 6 →₀ ℕ) ≠ Finsupp.single v 1 := fun v h => by
        have := congrArg expDeg h; rw [expDeg_single] at this; simp [expDeg] at this
      simp [lamYExp_a, h0s]
    · by_cases h1 : ∃ v : Fin 6, β = Finsupp.single v 1
      · obtain ⟨v, rfl⟩ := h1
        rw [if_neg hβ0, mul_zero, sub_zero, Finset.sum_eq_single v]
        · simp [rhs]
        · intro u _ huv
          refine if_neg fun h => huv ?_
          have := congrArg (fun γ : Fin 6 →₀ ℕ => γ u) h
          simp [huv] at this
        · intro h; exact absurd (Finset.mem_univ v) h
      · have hdeg2 : 2 ≤ expDeg β := two_le_expDeg_of_ne_zero_ne_single hβ0 fun v hv => h1 ⟨v, hv⟩
        have hsum0 : (∑ v : Fin 6, if β = Finsupp.single v 1 then rhs v else 0) = 0 :=
          Finset.sum_eq_zero fun v _ => if_neg fun h => h1 ⟨v, h⟩
        rw [if_neg hβ0, mul_zero, sub_zero, hsum0, sub_zero,
          lamYExp_eq_zero_of_mixed_deg_ge4 (by simp [expDeg_add, expDeg_single]; omega)
            ⟨p.1.1, p.1.2, ne_of_lt p.2, by simp, by simp⟩,
          map_zero]

/-- For every `J : Ideal P6` containing border reductions of all `b : NB` modulo `span(range B0)`,
`span(range (mk ∘ B0)) = ⊤` in `P6 ⧸ J`. -/
private lemma span_B0_eq_top_of_border (J : Ideal P6)
    (hborder : ∀ b : NB, Ideal.Quotient.mk J (nbMon b) ∈
      Submodule.span ℂ (Set.range fun r : BIdx => Ideal.Quotient.mk J (B0 r))) :
    Submodule.span ℂ (Set.range fun r : BIdx => Ideal.Quotient.mk J (B0 r)) = ⊤ := by
  let S : Submodule ℂ (P6 ⧸ J) :=
    Submodule.span ℂ (Set.range fun r : BIdx => Ideal.Quotient.mk J (B0 r))
  have hmulX : ∀ (i : Fin 6) {q : P6 ⧸ J}, q ∈ S →
      Ideal.Quotient.mk J (MvPolynomial.X i) * q ∈ S := by
    intro i q hq
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ h1 h2 => by rw [mul_add]; exact S.add_mem h1 h2)
      (fun c _ _ h1 => by rw [mul_smul_comm]; exact S.smul_mem c h1) hq
    rintro _ ⟨s, rfl⟩
    rw [← map_mul, mulStep_spec]
    cases mulStep i s with
    | inl r' => exact Submodule.subset_span ⟨r', rfl⟩
    | inr b => exact hborder b
  rw [eq_top_iff]
  rintro q -
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
  induction f using MvPolynomial.induction_on with
  | C c =>
    have h1 : Ideal.Quotient.mk J (MvPolynomial.C c) = c • Ideal.Quotient.mk J (B0 .one) := by
      have hc1 : (MvPolynomial.C c : P6) = c • B0 .one := by
        rw [B0, bidxExp, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]; rfl
      rw [hc1]; exact map_smul (Ideal.Quotient.mkₐ ℂ J) c (B0 .one)
    rw [h1]; exact S.smul_mem c (Submodule.subset_span ⟨.one, rfl⟩)
  | add f1 f2 h1 h2 => rw [map_add]; exact S.add_mem h1 h2
  | mul_X f1 i h1 => rw [map_mul, mul_comm]; exact hmulX i h1

/-- When `eval θ Δpoly ≠ 0`, `mk ∘ B0` is a `ℂ`-basis of `P6 ⧸ IX θ`, each border monomial satisfies
`nbMon b - ∑_r Φat θ (b, r) • B0 r ∈ IX θ`, and `Ψ e` vanishes at `Φat θ`. -/
private lemma IX_basis_and_border {θ : Θ → ℂ} (hθ : MvPolynomial.eval θ Δpoly ≠ 0) :
    LinearIndependent ℂ (fun r : BIdx => Ideal.Quotient.mk (IX θ) (B0 r)) ∧
    Submodule.span ℂ (Set.range fun r : BIdx => Ideal.Quotient.mk (IX θ) (B0 r)) = ⊤ ∧
    (∀ b : NB, nbMon b - ∑ r : BIdx, MvPolynomial.C (Φat θ (b, r)) * B0 r ∈ IX θ) ∧
    (∀ e : Eqs, MvPolynomial.eval (Φat θ) (Ψ e) = 0) := by
  rw [Δpoly, map_mul] at hθ
  have hdetG : MvPolynomial.eval θ detG ≠ 0 := left_ne_zero_of_mul hθ
  have hex : MvPolynomial.eval θ extraPoly ≠ 0 := right_ne_zero_of_mul hθ
  have hE : (Epoly.map (MvPolynomial.eval θ)).det ≠ 0 := fun h0 =>
    hex (by simp [extraPoly, RingHom.map_det, h0])
  have hM3 : (M3poly.map (MvPolynomial.eval θ)).det ≠ 0 := fun h0 =>
    hex (by simp [extraPoly, RingHom.map_det, h0])
  -- Linear independence of mk ∘ B0 in P6 ⧸ IX θ from det G(θ) ≠ 0.
  have hli : LinearIndependent ℂ (fun r : BIdx => Ideal.Quotient.mk (IX θ) (B0 r)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmem : (∑ r : BIdx, MvPolynomial.C (c r) * B0 r) ∈ IX θ := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum, ← hc]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [MvPolynomial.C_mul']; exact map_smul (Ideal.Quotient.mkₐ ℂ (IX θ)) _ _
    let Gθ : Matrix BIdx BIdx ℂ := Gpoly.map (MvPolynomial.eval θ)
    have hGθ_det : Gθ.det ≠ 0 := by rwa [detG, RingHom.map_det] at hdetG
    have hGc : Gθ *ᵥ c = 0 := by
      ext q
      have h0 := hmem (B0 q)
      simp only [Finset.mul_sum, lamAt, map_sum] at h0
      have hterm : ∀ r : BIdx,
          lamY θ (substXYAt θ (B0 q * (MvPolynomial.C (c r) * B0 r))) = Gθ q r * c r := fun r => by
        have hcr : B0 q * (MvPolynomial.C (c r) * B0 r) = c r • (B0 q * B0 r) := by
          rw [← mul_assoc, mul_comm (B0 q) (MvPolynomial.C (c r)), mul_assoc,
            MvPolynomial.C_mul']
        rw [hcr, map_smul, LinearMap.map_smul, smul_eq_mul]
        change c r * lamAt θ (B0 q * B0 r) = Gθ q r * c r
        rw [← eval_lamPoly]; dsimp only [Gθ, Matrix.map_apply, Gpoly, Matrix.of_apply]; ring
      simp_rw [hterm] at h0
      exact h0
    have hc0 : c = 0 := by
      have := congrArg (Gθ⁻¹ *ᵥ ·) hGc
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Gθ (Ne.isUnit hGθ_det),
        Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact congrFun hc0
  -- Spanning of mk ∘ B0 in P6 ⧸ IY θ from IY_relations.
  obtain ⟨hrel5, hrel4, hrel31, hrel21, hrel11⟩ := IY_relations (θ := θ)
  have hIY_span : Submodule.span ℂ
      (Set.range fun r : BIdx => Ideal.Quotient.mk (IY θ) (B0 r)) = ⊤ := by
    let S : Submodule ℂ (P6 ⧸ IY θ) :=
      Submodule.span ℂ (Set.range fun r : BIdx => Ideal.Quotient.mk (IY θ) (B0 r))
    have hmemB : ∀ r : BIdx, Ideal.Quotient.mk (IY θ) (B0 r) ∈ S :=
      fun r => Submodule.subset_span ⟨r, rfl⟩
    have hx1 : ∀ i, Ideal.Quotient.mk (IY θ) (MvPolynomial.X i) ∈ S := fun i => by
      simpa [B0, bidxExp, X_eq_mon] using hmemB (.x1 i)
    have hx2 : ∀ i, Ideal.Quotient.mk (IY θ) (MvPolynomial.X i ^ 2) ∈ S := fun i => by
      simpa [B0, bidxExp, MvPolynomial.X_pow_eq_monomial] using hmemB (.x2 i)
    have hx3 : ∀ i, Ideal.Quotient.mk (IY θ) (MvPolynomial.X i ^ 3) ∈ S := fun i => by
      simpa [B0, bidxExp, MvPolynomial.X_pow_eq_monomial] using hmemB (.x3 i)
    have hx4_0 : Ideal.Quotient.mk (IY θ) (MvPolynomial.X 0 ^ 4) ∈ S := by
      simpa [B0, bidxExp, MvPolynomial.X_pow_eq_monomial] using hmemB .x4
    have hc_smul : ∀ (c : ℂ) (f : P6), Ideal.Quotient.mk (IY θ) f ∈ S →
        Ideal.Quotient.mk (IY θ) (MvPolynomial.C c * f) ∈ S := fun c f hf => by
      rw [MvPolynomial.C_mul', show Ideal.Quotient.mk (IY θ) (c • f) =
        c • Ideal.Quotient.mk (IY θ) f from map_smul (Ideal.Quotient.mkₐ ℂ (IY θ)) c f]
      exact S.smul_mem c hf
    have hw4S : Ideal.Quotient.mk (IY θ)
        (MvPolynomial.X 0 ^ 4 - MvPolynomial.C (θ (.t 0)) * MvPolynomial.X 0 ^ 3) ∈ S := by
      rw [map_sub]; exact S.sub_mem hx4_0 (hc_smul _ _ (hx3 0))
    have hw3S : ∀ k, Ideal.Quotient.mk (IY θ)
        (MvPolynomial.X k ^ 3 - MvPolynomial.C (θ (.t k)) * MvPolynomial.X k ^ 2) ∈ S := fun k => by
      rw [map_sub]; exact S.sub_mem (hx3 k) (hc_smul _ _ (hx2 k))
    have hx4 : ∀ i, Ideal.Quotient.mk (IY θ) (MvPolynomial.X i ^ 4) ∈ S := fun i => by
      have h0 : Ideal.Quotient.mk (IY θ) _ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hrel4 i)
      have heq : Ideal.Quotient.mk (IY θ) (MvPolynomial.X i ^ 4) =
          Ideal.Quotient.mk (IY θ) (MvPolynomial.C (θ (.t i)) * MvPolynomial.X i ^ 3) +
          Ideal.Quotient.mk (IY θ) (MvPolynomial.C (MvPolynomial.eval θ (lamCoeff i)) *
            (MvPolynomial.X 0 ^ 4 - MvPolynomial.C (θ (.t 0)) * MvPolynomial.X 0 ^ 3)) := by
        rw [map_sub, map_sub] at h0
        exact eq_add_of_sub_eq (sub_eq_zero.mp h0) |> fun h => by
          rw [add_comm (Ideal.Quotient.mk (IY θ) (MvPolynomial.C (θ (.t i)) * _))]; exact h
      rw [heq]; exact S.add_mem (hc_smul _ _ (hx3 i)) (hc_smul _ _ hw4S)
    refine span_B0_eq_top_of_border (IY θ) fun b => ?_
    cases b with
    | P p =>
      have hmon : nbMon (.P p) = MvPolynomial.X p.1.1 * MvPolynomial.X p.1.2 := by
        simp [nbMon, nbExp, X_eq_mon, MvPolynomial.monomial_mul]
      rw [hmon]
      obtain ⟨d, hd⟩ := hrel11 hM3 p
      have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr hd
      rw [map_sub, map_sub] at h0
      have h1 := sub_eq_zero.mp h0
      have h2 := eq_add_of_sub_eq h1
      rw [h2, map_sum]
      exact S.add_mem (Submodule.sum_mem S fun k _ => hc_smul _ _ (hw3S k)) (hc_smul _ _ hw4S)
    | Q i =>
      have hmon : nbMon (.Q i) = MvPolynomial.X i.1 ^ 4 := by
        simp [nbMon, nbExp, MvPolynomial.X_pow_eq_monomial]
      rw [hmon]; exact hx4 i.1
    | R p =>
      have hmon : nbMon (.R p) = MvPolynomial.X p.1.2 ^ 2 * MvPolynomial.X p.1.1 := by
        rw [nbMon, nbExp, MvPolynomial.X_pow_eq_monomial, X_eq_mon,
          MvPolynomial.monomial_mul, one_mul, add_comm]
      rw [hmon]
      have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hrel21 ⟨(p.1.2, p.1.1), p.2.symm⟩)
      rw [map_sub] at h0
      rw [sub_eq_zero.mp h0]; exact hc_smul _ _ hw4S
    | T p =>
      have hmon : nbMon (.T p) = MvPolynomial.X p.1.2 ^ 3 * MvPolynomial.X p.1.1 := by
        rw [nbMon, nbExp, MvPolynomial.X_pow_eq_monomial, X_eq_mon,
          MvPolynomial.monomial_mul, one_mul, add_comm]
      rw [hmon, Ideal.Quotient.eq_zero_iff_mem.mpr (hrel31 p.1.2 p.1.1 p.2.symm)]
      exact S.zero_mem
    | S i =>
      have hmon : nbMon (.S i) = MvPolynomial.X 0 ^ 4 * MvPolynomial.X i := by
        rw [nbMon, nbExp, MvPolynomial.X_pow_eq_monomial, X_eq_mon,
          MvPolynomial.monomial_mul, one_mul, add_comm]
      rw [hmon]
      by_cases hi0 : i = 0
      · subst hi0
        rw [show (MvPolynomial.X (0 : Fin 6) ^ 4 * MvPolynomial.X 0 : P6) =
          MvPolynomial.X 0 ^ 5 from by ring]
        have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hrel5 0)
        rw [map_sub] at h0; rw [sub_eq_zero.mp h0]; exact hc_smul _ _ (hx4 0)
      · have hmul : (MvPolynomial.X (0 : Fin 6) ^ 4 * MvPolynomial.X i : P6) =
            MvPolynomial.X 0 * (MvPolynomial.X 0 ^ 3 * MvPolynomial.X i) := by ring
        rw [hmul, Ideal.Quotient.eq_zero_iff_mem.mpr
          ((IY θ).mul_mem_left _ (hrel31 0 i (Ne.symm hi0)))]
        exact S.zero_mem
  have _ : FiniteDimensional ℂ (P6 ⧸ IY θ) :=
    Module.finite_def.mpr ⟨(Set.finite_range _).toFinset, by simpa using hIY_span⟩
  have hfin_IY : Module.finrank ℂ (P6 ⧸ IY θ) ≤ Fintype.card BIdx := by
    rw [← finrank_top ℂ (P6 ⧸ IY θ), ← hIY_span]
    exact finrank_range_le_card (fun r : BIdx => Ideal.Quotient.mk (IY θ) (B0 r))
  let eXY := quotIXEquivIY hE
  have _ : FiniteDimensional ℂ (P6 ⧸ IX θ) := Module.Finite.equiv eXY.symm.toLinearEquiv
  have hfin_IX : Module.finrank ℂ (P6 ⧸ IX θ) = Fintype.card BIdx :=
    le_antisymm (by rwa [eXY.toLinearEquiv.finrank_eq]) hli.fintype_card_le_finrank
  have hspan_IX : Submodule.span ℂ
      (Set.range fun r : BIdx => Ideal.Quotient.mk (IX θ) (B0 r)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hli).trans hfin_IX.symm)
  let basIX : Module.Basis BIdx ℂ (P6 ⧸ IX θ) := Module.Basis.mk hli (le_of_eq hspan_IX.symm)
  -- Deduce border relations nbMon b - ∑_r Φat θ (b, r) B0 r ∈ IX θ from G(θ) * c = H_b(θ).
  have hborder : ∀ b : NB, nbMon b - ∑ r : BIdx, MvPolynomial.C (Φat θ (b, r)) * B0 r ∈ IX θ := by
    intro b
    let c : BIdx → ℂ := fun r => basIX.repr (Ideal.Quotient.mk (IX θ) (nbMon b)) r
    have hmem : nbMon b - ∑ r : BIdx, MvPolynomial.C (c r) * B0 r ∈ IX θ := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      have hrepr := (basIX.sum_repr (Ideal.Quotient.mk (IX θ) (nbMon b))).symm
      rw [hrepr, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [MvPolynomial.C_mul', Module.Basis.mk_apply]
      exact (map_smul (Ideal.Quotient.mkₐ ℂ (IX θ)) (c r) (B0 r)).symm
    let Gθ : Matrix BIdx BIdx ℂ := Gpoly.map (MvPolynomial.eval θ)
    have hGc : ∀ q : BIdx, (Gθ *ᵥ c) q = MvPolynomial.eval θ (Hpoly b q) := fun q => by
      have h0 := hmem (B0 q)
      change lamY θ (substXYAt θ (B0 q * (nbMon b - ∑ r, MvPolynomial.C (c r) * B0 r))) = 0 at h0
      rw [mul_sub, map_sub, map_sub, sub_eq_zero, Finset.mul_sum, map_sum, map_sum] at h0
      rw [Hpoly, eval_lamPoly, lamAt, h0, Matrix.mulVec, dotProduct]
      refine (Finset.sum_congr rfl fun r _ => ?_).symm
      have hcr : B0 q * (MvPolynomial.C (c r) * B0 r) = c r • (B0 q * B0 r) := by
        rw [← mul_assoc, mul_comm (B0 q) (MvPolynomial.C (c r)), mul_assoc,
          MvPolynomial.C_mul']
      rw [hcr, map_smul, LinearMap.map_smul, smul_eq_mul]
      change c r * lamAt θ (B0 q * B0 r) = Gθ q r * c r
      rw [← eval_lamPoly]; dsimp only [Gθ, Matrix.map_apply, Gpoly, Matrix.of_apply]; ring
    have hc_eq : ∀ r : BIdx, c r = Φat θ (b, r) := fun r => by
      rw [Φat_eq_raw (by rw [Δpoly, map_mul]; exact hθ), eq_div_iff hdetG]
      have hadj : (Gθ.adjugate * Gθ) = Gθ.det • (1 : Matrix BIdx BIdx ℂ) := Gθ.adjugate_mul
      have hmul := congrFun (congrArg (Gθ.adjugate *ᵥ ·) (funext hGc)) r
      rw [Matrix.mulVec_mulVec, hadj, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.smul_apply, smul_eq_mul] at hmul
      have hdet_eq : MvPolynomial.eval θ detG = Gθ.det := by
        rw [detG, RingHom.map_det]; rfl
      rw [hdet_eq, mul_comm (c r), hmul, NumRaw, map_sum, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_mul]; congr 1
      change Gθ.adjugate r q = MvPolynomial.eval θ (Gpoly.adjugate r q)
      have hmadj : (MvPolynomial.eval θ).mapMatrix Gpoly.adjugate = Gθ.adjugate :=
        RingHom.map_adjugate (MvPolynomial.eval θ) Gpoly
      rw [← hmadj]; rfl
    simpa [hc_eq] using hmem
  -- Commutativity of multiplication by X_i and X_j on P6 ⧸ IX θ yields eval (Φat θ) (Ψ e) = 0.
  have hstep_IX : ∀ (i : Fin 6) (s : BIdx),
      Ideal.Quotient.mk (IX θ) (MvPolynomial.X i) * basIX s =
        ∑ r : BIdx, mulMat (Φat θ) i r s • basIX r := by
    intro i s
    have hbs : ∀ r : BIdx, basIX r = Ideal.Quotient.mk (IX θ) (B0 r) :=
      fun r => Module.Basis.mk_apply hli (le_of_eq hspan_IX.symm) r
    simp_rw [hbs]
    rw [← map_mul, mulStep_spec]
    simp only [mulMat, Matrix.of_apply, mulMatEntry]
    cases hm : mulStep i s with
    | inl r' => simp
    | inr b =>
      have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hborder b)
      dsimp only; rw [Sum.elim_inr]; rw [map_sub, sub_eq_zero, map_sum] at h0; rw [h0]
      exact Finset.sum_congr rfl fun r _ => by
        rw [MvPolynomial.C_mul']
        exact map_smul (Ideal.Quotient.mkₐ ℂ (IX θ)) _ _
  have hΨ_zero : ∀ e : Eqs, MvPolynomial.eval (Φat θ) (Ψ e) = 0 := by
    rintro ⟨i, j, r, s⟩
    rw [eval_Ψ, Matrix.sub_apply, sub_eq_zero]
    have hprod : ∀ a b : Fin 6,
        Ideal.Quotient.mk (IX θ) (MvPolynomial.X a) *
          (Ideal.Quotient.mk (IX θ) (MvPolynomial.X b) * basIX s) =
        ∑ q : BIdx, (mulMat (Φat θ) a * mulMat (Φat θ) b) q s • basIX q := fun a b => by
      rw [hstep_IX b s, Finset.mul_sum]
      simp_rw [mul_smul_comm, hstep_IX a, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.sum_smul, Matrix.mul_apply]
      congr 1; refine Finset.sum_congr rfl fun m _ => mul_comm _ _
    have hcomm_vec :
        Ideal.Quotient.mk (IX θ) (MvPolynomial.X i) *
          (Ideal.Quotient.mk (IX θ) (MvPolynomial.X j) * basIX s) =
        Ideal.Quotient.mk (IX θ) (MvPolynomial.X j) *
          (Ideal.Quotient.mk (IX θ) (MvPolynomial.X i) * basIX s) := by ring
    rw [hprod i j, hprod j i] at hcomm_vec
    have := congrArg (fun x => basIX.repr x r) hcomm_vec
    simpa [map_sum, LinearMap.map_smul, Module.Basis.repr_self, Finsupp.single_apply] using this
  exact ⟨hli, hspan_IX, hborder, hΨ_zero⟩

/-- At `θ = 0`, `nbMon b - ∑_r μ0 (b, r) B0 r ∈ IX 0`, hence `Φat 0 = μ0`. -/
private noncomputable def g0 (b : NB) : P6 :=
  nbMon b - ∑ r : BIdx, MvPolynomial.C (μ0 (b, r)) * B0 r

private lemma g0_eq (b : NB) : g0 b =
    match b with
    | .P p =>
        match third p.1.1 p.1.2 with
        | some w =>
            MvPolynomial.monomial (nbExp (.P p)) 1 - MvPolynomial.monomial (Finsupp.single w 3) 1
        | none => MvPolynomial.monomial (nbExp (.P p)) 1
    | .Q i =>
        MvPolynomial.monomial (Finsupp.single i.1 4) 1 -
          MvPolynomial.monomial (Finsupp.single 0 4) 1
    | .R p => MvPolynomial.monomial (nbExp (.R p)) 1
    | .T p => MvPolynomial.monomial (nbExp (.T p)) 1
    | .S i => MvPolynomial.monomial (nbExp (.S i)) 1 := by
  cases b with
  | P p =>
    simp only [g0, nbMon, μ0]
    cases third p.1.1 p.1.2 with
    | none => simp
    | some w => simp [B0, bidxExp]
  | Q i => simp [g0, nbMon, nbExp, μ0, B0, bidxExp]
  | R p => simp [g0, nbMon, μ0]
  | T p => simp [g0, nbMon, μ0]
  | S i => simp [g0, nbMon, μ0]

private lemma g0_mem_IX_zero (b : NB) : g0 b ∈ IX 0 := by
  have mem_of_mon : ∀ f : P6, (∀ β : Fin 6 →₀ ℕ,
      lamY 0 (MvPolynomial.monomial β 1 * f) = 0) → f ∈ IX 0 := fun f hf g => by
    simp only [lamAt, substXYAt_zero]
    rw [g.as_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun β _ => ?_
    have hm : MvPolynomial.monomial β (MvPolynomial.coeff β g) =
        MvPolynomial.coeff β g • MvPolynomial.monomial β 1 := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hm, smul_mul_assoc, LinearMap.map_smul, hf β, smul_zero]
  obtain ⟨hrel5, hrel4, hrel31, hrel21, _⟩ := IY_relations (θ := 0)
  have ht0 : ∀ i, (0 : Θ → ℂ) (.t i) = 0 := fun _ => rfl
  have hb0 : ∀ p, (0 : Θ → ℂ) (.b p) = 0 := fun _ => rfl
  have hl0 : ∀ i, MvPolynomial.eval (0 : Θ → ℂ) (lamCoeff i) = 1 := fun i => by
    by_cases h : i = 0 <;> simp [lamCoeff, h]
  rw [g0_eq]
  cases b with
  | Q i =>
    have h := hrel4 i.1
    simp only [ht0, hl0, map_zero, map_one, zero_mul, one_mul, sub_zero] at h
    convert mem_of_mon _ (fun β => h (MvPolynomial.monomial β 1)) using 1
    simp [MvPolynomial.X_pow_eq_monomial]
  | R p =>
    have h := hrel21 ⟨(p.1.2, p.1.1), p.2.symm⟩
    simp only [hb0, map_zero, zero_mul, sub_zero] at h
    have hmon : MvPolynomial.monomial (nbExp (.R p)) (1 : ℂ) =
        MvPolynomial.X p.1.2 ^ 2 * MvPolynomial.X p.1.1 := by
      rw [nbExp, MvPolynomial.X_pow_eq_monomial, X_eq_mon,
        MvPolynomial.monomial_mul, one_mul, add_comm]
    dsimp only [g0]; rw [hmon]
    exact mem_of_mon _ fun β => h (MvPolynomial.monomial β 1)
  | T p =>
    have h := hrel31 p.1.2 p.1.1 p.2.symm
    have hmon : MvPolynomial.monomial (nbExp (.T p)) (1 : ℂ) =
        MvPolynomial.X p.1.2 ^ 3 * MvPolynomial.X p.1.1 := by
      rw [nbExp, MvPolynomial.X_pow_eq_monomial, X_eq_mon,
        MvPolynomial.monomial_mul, one_mul, add_comm]
    dsimp only [g0]; rw [hmon]
    exact mem_of_mon _ fun β => h (MvPolynomial.monomial β 1)
  | S i =>
    refine mem_of_mon _ fun β => ?_
    by_cases hi0 : i = 0
    · subst hi0
      have h := hrel5 0 (MvPolynomial.monomial β 1)
      simp only [ht0, map_zero, zero_mul, sub_zero] at h
      convert h using 2
      simp [nbExp, MvPolynomial.X_pow_eq_monomial, ← Finsupp.single_add]
    · have h := hrel31 0 i (Ne.symm hi0) (MvPolynomial.monomial β 1 * MvPolynomial.X 0)
      dsimp only [g0]
      have hmon : MvPolynomial.monomial β (1 : ℂ) * MvPolynomial.monomial (nbExp (.S i)) 1 =
          MvPolynomial.monomial β 1 * MvPolynomial.X 0 *
            (MvPolynomial.X 0 ^ 3 * MvPolynomial.X i) := by
        rw [MvPolynomial.X_pow_eq_monomial, X_eq_mon (i := 0), X_eq_mon (i := i)]
        simp only [nbExp, MvPolynomial.monomial_mul, one_mul]
        congr 1
        rw [add_assoc β (Finsupp.single 0 1), ← add_assoc (Finsupp.single 0 1),
          ← Finsupp.single_add, add_comm (Finsupp.single i 1)]
      rw [hmon]; exact h
  | P p =>
    have hpne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
    have hmon_P : ∀ β : Fin 6 →₀ ℕ,
        lamY 0 (MvPolynomial.monomial β 1 * MvPolynomial.monomial (nbExp (.P p)) 1) =
          match third p.1.1 p.1.2 with
          | some w => if β = Finsupp.single w 1 then 1 else 0
          | none => 0 := by
      intro β
      rw [MvPolynomial.monomial_mul, one_mul, lamY_monomial, one_mul, eval_zero_lamYExp]
      have hno4 : ¬ ∃ i : Fin 6, β + nbExp (.P p) = Finsupp.single i 4 := by
        rintro ⟨i, hi⟩
        by_cases h1 : i = p.1.1
        · have := congrArg (fun γ : Fin 6 →₀ ℕ => γ p.1.2) hi
          simp [nbExp, h1, hpne] at this
        · have := congrArg (fun γ : Fin 6 →₀ ℕ => γ p.1.1) hi
          simp [nbExp, Finsupp.single_apply, h1] at this
      by_cases hd1 : expDeg β = 1
      · obtain ⟨w, rfl⟩ := eq_single_one_of_expDeg_one hd1
        have heq_exp : Finsupp.single w 1 + nbExp (.P p) =
            Finsupp.single p.1.1 1 + Finsupp.single p.1.2 1 + Finsupp.single w 1 := by
          simp [nbExp]; abel
        rw [heq_exp]
        have hiff0 : ((∃ i : Fin 6,
              Finsupp.single p.1.1 1 + Finsupp.single p.1.2 1 + Finsupp.single w 1 =
                Finsupp.single i 4) ∨
            (∃ t : UTriple, isPaschTriple t = true ∧
              Finsupp.single p.1.1 1 + Finsupp.single p.1.2 1 + Finsupp.single w 1 =
                Finsupp.single t.1.1 1 + Finsupp.single t.1.2.1 1 + Finsupp.single t.1.2.2 1)) ↔
            third p.1.1 p.1.2 = some w := by
          rw [← exists_paschTriple_iff]
          exact or_iff_right (by rwa [← heq_exp])
        cases ht : third p.1.1 p.1.2 with
        | none =>
          exact if_neg (fun h => by have := hiff0.mp h; rw [ht] at this; cases this)
        | some w0 =>
          dsimp only
          by_cases hw : w0 = w
          · subst hw
            rw [if_pos (hiff0.mpr ht), if_pos rfl]
          · have hne_s : Finsupp.single w (1 : ℕ) ≠ Finsupp.single w0 1 := fun h => hw (by
              have := congrArg (fun γ : Fin 6 →₀ ℕ => γ w) h; simp [hw] at this)
            rw [if_neg (fun h => hw (Option.some.inj (ht.symm.trans (hiff0.mp h)))),
              if_neg hne_s]
      · have hnot : ¬ ∃ t : UTriple, isPaschTriple t = true ∧
            β + nbExp (.P p) =
              Finsupp.single t.1.1 1 + Finsupp.single t.1.2.1 1 + Finsupp.single t.1.2.2 1 := by
          rintro ⟨t, _, heq⟩
          have := congrArg expDeg heq
          simp [nbExp, expDeg_add, expDeg_single] at this; omega
        rw [if_neg (by rintro (h | h); exact hno4 h; exact hnot h)]
        cases third p.1.1 p.1.2 with
        | none => rfl
        | some w =>
          exact (if_neg (fun h => hd1 (by rw [h, expDeg_single]))).symm
    cases ht : third p.1.1 p.1.2 with
    | none =>
      refine mem_of_mon _ fun β => by dsimp only [g0]; rw [ht]; dsimp only; rw [hmon_P, ht]
    | some w =>
      refine mem_of_mon _ fun β => ?_
      dsimp only [g0]; rw [ht]; dsimp only
      rw [mul_sub, map_sub, hmon_P, ht, sub_eq_zero, MvPolynomial.monomial_mul, one_mul,
        lamY_monomial, one_mul, eval_zero_lamYExp]
      by_cases hβ : β = Finsupp.single w 1
      · subst hβ
        dsimp only; rw [if_pos rfl]
        exact (if_pos (Or.inl ⟨w, by rw [← Finsupp.single_add]⟩)).symm
      · dsimp only; rw [if_neg hβ, eq_comm, if_neg]
        rintro (⟨i, hi⟩ | ⟨t, _, htr⟩)
        · have hwi : i = w := by
            by_contra hne
            have := congrArg (fun γ : Fin 6 →₀ ℕ => γ w) hi
            simp [hne] at this
          subst hwi
          refine hβ (Finsupp.ext fun j => ?_)
          have := congrArg (fun γ : Fin 6 →₀ ℕ => γ j) hi
          by_cases hj : i = j <;> simp [hj] at this ⊢ <;> omega
        · have := congrArg (fun γ : Fin 6 →₀ ℕ => γ w) htr
          have h12 := ne_of_lt t.2.1; have h23 := ne_of_lt t.2.2
          have h13 := ne_of_lt (lt_trans t.2.1 t.2.2)
          have hbd : (Finsupp.single t.1.1 1 + Finsupp.single t.1.2.1 1 +
              Finsupp.single t.1.2.2 1 : Fin 6 →₀ ℕ) w ≤ 1 := by
            by_cases a : t.1.1 = w
            · subst a; simp [h12.symm, h13.symm]
            · by_cases b : t.1.2.1 = w
              · subst b; simp [h12, h23.symm]
              · by_cases c : t.1.2.2 = w
                · subst c; simp [h13, h23]
                · simp [a, b, c]
          rw [← htr] at hbd
          simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hbd; omega

private lemma Φat_zero : Φat 0 = μ0 := by
  obtain ⟨hli, _, hborder, _⟩ := IX_basis_and_border eval_zero_Δpoly
  ext ⟨b, r⟩
  have hdiff : (∑ q : BIdx, MvPolynomial.C (Φat 0 (b, q) - μ0 (b, q)) * B0 q) ∈ IX 0 := by
    have h := (IX 0).sub_mem (g0_mem_IX_zero b) (hborder b)
    convert h using 1
    simp [g0, sub_mul, Finset.sum_sub_distrib]
  have h0 : ∑ q : BIdx, (Φat 0 (b, q) - μ0 (b, q)) • Ideal.Quotient.mk (IX 0) (B0 q) = 0 := by
    have hz := Ideal.Quotient.eq_zero_iff_mem.mpr hdiff
    rw [map_sum] at hz; rw [← hz]
    exact Finset.sum_congr rfl fun q _ => by
      rw [MvPolynomial.C_mul']; exact (map_smul (Ideal.Quotient.mkₐ ℂ (IX 0)) _ _).symm
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ h0 r)

/-- Exact first-order derivative formula for `Φat` at `θ = 0`, and invertibility of the strictly
lower-triangular `112 × 112` Jacobian `d(πVar ∘ Φat)(0)`. -/
private noncomputable def d0At (s : Θ) (p : MvPolynomial Θ ℂ) : ℂ :=
  MvPolynomial.eval 0 (MvPolynomial.pderiv s p)

private lemma jac_entry_eq (v : Var) (s : Θ) :
    (MvPolynomial.eval 0 Δpoly * d0At s (NumPoly v) -
      d0At s Δpoly * MvPolynomial.eval 0 (NumPoly v)) /
      (MvPolynomial.eval 0 Δpoly) ^ 2 =
    d0At s (lamPoly (B0 (bidxDual v.2) * g0 v.1)) := by
  have hd0 : ∀ f g : MvPolynomial Θ ℂ,
      d0At s (f * g) = MvPolynomial.eval 0 f * d0At s g + d0At s f * MvPolynomial.eval 0 g :=
    fun f g => by simp only [d0At, Derivation.leibniz, smul_eq_mul, map_add, map_mul]; ring
  have hd0_sum : ∀ {ι : Type} (S : Finset ι) (f : ι → MvPolynomial Θ ℂ),
      d0At s (∑ i ∈ S, f i) = ∑ i ∈ S, d0At s (f i) := fun S f => by
    simp [d0At, map_sum]
  -- Cancel the unit factor extraPoly (eval 0 extraPoly = 1).
  have hdet0 : MvPolynomial.eval 0 detG ≠ 0 := by
    rw [detG, RingHom.map_det]
    change (Gpoly.map (MvPolynomial.eval 0)).det ≠ 0
    rw [Gpoly_at_zero]; exact det_G0_ne_zero
  have hcancel :
      (MvPolynomial.eval 0 Δpoly * d0At s (NumPoly v) -
        d0At s Δpoly * MvPolynomial.eval 0 (NumPoly v)) / (MvPolynomial.eval 0 Δpoly) ^ 2 =
      (MvPolynomial.eval 0 detG * d0At s (NumRaw v) -
        d0At s detG * MvPolynomial.eval 0 (NumRaw v)) / (MvPolynomial.eval 0 detG) ^ 2 := by
    simp only [Δpoly, NumPoly, map_mul, hd0, eval_zero_extraPoly, mul_one]
    field_simp [hdet0]; ring
  rw [hcancel]
  rcases v with ⟨b, r⟩
  let q : BIdx := bidxDual r
  -- Identity ∑_m Gpoly q m * NumRaw (b, m) = detG * Hpoly b q.
  have hid : ∑ m : BIdx, Gpoly q m * NumRaw (b, m) = detG * Hpoly b q := by
    have h1 : (∑ m : BIdx, Gpoly q m * NumRaw (b, m)) =
        ∑ k : BIdx, (Gpoly * Gpoly.adjugate) q k * Hpoly b k := by
      simp_rw [NumRaw, Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    rw [h1, Gpoly.mul_adjugate]
    simp [Matrix.one_apply, detG]
  have hNum0 : ∀ m : BIdx, MvPolynomial.eval 0 (NumRaw (b, m)) =
      MvPolynomial.eval 0 detG * μ0 (b, m) := fun m => by
    have := Φat_eq_raw eval_zero_Δpoly (b, m)
    rw [Φat_zero] at this
    rw [eq_div_iff hdet0] at this; rw [← this, mul_comm]
  have hH0 : MvPolynomial.eval 0 (Hpoly b q) =
      ∑ m : BIdx, MvPolynomial.eval 0 (Gpoly q m) * μ0 (b, m) := by
    have := congrArg (MvPolynomial.eval (0 : Θ → ℂ)) hid
    simp only [map_sum, map_mul, hNum0] at this
    apply mul_left_cancel₀ hdet0
    rw [← this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  have hG0 : ∀ m : BIdx, MvPolynomial.eval 0 (Gpoly q m) = if m = r then 1 else 0 := fun m => by
    have := congrFun (congrFun Gpoly_at_zero q) m
    simp only [Matrix.map_apply, G0, Matrix.of_apply] at this
    rw [this]
    have hiff : bidxDual r = bidxDual m ↔ m = r :=
      ⟨fun h => by simpa [bidxDual_invol] using congrArg bidxDual h.symm, fun h => by rw [h]⟩
    simp [q, hiff]
  have hdiff := congrArg (d0At s) hid
  rw [hd0_sum, hd0] at hdiff
  simp_rw [hd0, hNum0, hH0, hG0] at hdiff
  have hsum1 : (∑ m : BIdx,
      ((if m = r then (1 : ℂ) else 0) * d0At s (NumRaw (b, m)) +
        d0At s (Gpoly q m) * (MvPolynomial.eval 0 detG * μ0 (b, m)))) =
      d0At s (NumRaw (b, r)) +
        MvPolynomial.eval 0 detG * ∑ m : BIdx, d0At s (Gpoly q m) * μ0 (b, m) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · simp
    · exact Finset.sum_congr rfl fun m _ => by ring
  have hsum2 : (∑ m : BIdx, (if m = r then (1 : ℂ) else 0) * μ0 (b, m)) = μ0 (b, r) := by simp
  rw [hsum1, hsum2] at hdiff
  have hlin : d0At s (lamPoly (B0 q * g0 b)) =
      d0At s (Hpoly b q) - ∑ m : BIdx, d0At s (Gpoly q m) * μ0 (b, m) := by
    have hlp : lamPoly (B0 q * g0 b) =
        Hpoly b q - ∑ m : BIdx, MvPolynomial.C (μ0 (b, m)) * Gpoly q m := by
      have hmap_add := lamPoly_add
      have hmap_sub := lamPoly_sub
      have hmap_C := lamPoly_C_mul
      simp only [g0, mul_sub, hmap_sub, Hpoly, Gpoly, Matrix.of_apply, Finset.mul_sum]
      congr 1
      have hsum_lp : ∀ (S : Finset BIdx),
          lamPoly (∑ m ∈ S, B0 q * (MvPolynomial.C (μ0 (b, m)) * B0 m)) =
            ∑ m ∈ S, MvPolynomial.C (μ0 (b, m)) * lamPoly (B0 q * B0 m) := by
        intro S
        induction S using Finset.cons_induction with
        | empty => simp [lamPoly]
        | cons m S hm ih =>
          rw [Finset.sum_cons, Finset.sum_cons, hmap_add, ih,
            show B0 q * (MvPolynomial.C (μ0 (b, m)) * B0 m) =
              MvPolynomial.C (μ0 (b, m)) * (B0 q * B0 m) from by ring,
            hmap_C]
      exact hsum_lp Finset.univ
    rw [hlp, show ∀ x y, d0At s (x - y) = d0At s x - d0At s y from
      fun x y => by simp [d0At, map_sub], hd0_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hd0]; simp [d0At, mul_comm]
  rw [hlin, hNum0 r]
  have hnum : MvPolynomial.eval 0 detG * d0At s (NumRaw (b, r)) -
      d0At s detG * (MvPolynomial.eval 0 detG * μ0 (b, r)) =
      (MvPolynomial.eval 0 detG) ^ 2 *
        (d0At s (Hpoly b q) - ∑ m : BIdx, d0At s (Gpoly q m) * μ0 (b, m)) := by
    have hd1 : d0At s (NumRaw (b, r)) =
        MvPolynomial.eval 0 detG * d0At s (Hpoly b q) +
        d0At s detG * μ0 (b, r) -
        MvPolynomial.eval 0 detG * ∑ m : BIdx, d0At s (Gpoly q m) * μ0 (b, m) :=
      eq_sub_of_add_eq hdiff
    rw [hd1]; ring
  rw [hnum, mul_div_cancel_left₀ _ (pow_ne_zero 2 hdet0)]

private noncomputable def mapPolyAdd (φ : MvPolynomial Θ ℂ →+ ℂ)
    (F : MvPolynomial (Fin 6) (MvPolynomial Θ ℂ)) : P6 :=
  ∑ α ∈ F.support, MvPolynomial.monomial α (φ (MvPolynomial.coeff α F))

private lemma coeff_mapPolyAdd (φ : MvPolynomial Θ ℂ →+ ℂ)
    (F : MvPolynomial (Fin 6) (MvPolynomial Θ ℂ)) (α : Fin 6 →₀ ℕ) :
    MvPolynomial.coeff α (mapPolyAdd φ F) = φ (MvPolynomial.coeff α F) := by
  simp only [mapPolyAdd, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hα : α ∈ F.support
  · rw [Finset.sum_eq_single α (fun β _ h => if_neg h) (fun h => absurd hα h), if_pos rfl]
  · rw [Finset.sum_eq_zero fun β hβ => if_neg (fun h : β = α => hα (h ▸ hβ)),
      MvPolynomial.notMem_support_iff.mp hα, map_zero]

private noncomputable def mapPolyAddHom (φ : MvPolynomial Θ ℂ →+ ℂ) :
    MvPolynomial (Fin 6) (MvPolynomial Θ ℂ) →+ P6 where
  toFun := mapPolyAdd φ
  map_zero' := MvPolynomial.ext _ _ fun α => by
    rw [coeff_mapPolyAdd, MvPolynomial.coeff_zero, MvPolynomial.coeff_zero, map_zero]
  map_add' F1 F2 := MvPolynomial.ext _ _ fun α => by
    rw [coeff_mapPolyAdd, MvPolynomial.coeff_add, MvPolynomial.coeff_add, map_add,
      coeff_mapPolyAdd, coeff_mapPolyAdd]

private lemma d0At_lamYExp (s : Θ) (α : Fin 6 →₀ ℕ) : d0At s (lamYExp α) =
    match s with
    | .p _ => 0
    | .A _ => 0
    | .t i => if α = Finsupp.single i 5 then 1 else 0
    | .lam i => if α = Finsupp.single i.1 4 then 1 else 0
    | .b uv => if α = Finsupp.single uv.1.1 2 + Finsupp.single uv.1.2 1 then 1 else 0
    | .c uvk =>
        if α = Finsupp.single uvk.1.1 1 + Finsupp.single uvk.1.2.1 1 +
            Finsupp.single uvk.1.2.2 1 then 1 else 0
    | .a uv => if α = Finsupp.single uv.1.1 1 + Finsupp.single uv.1.2 1 then 1 else 0 := by
  have hd0_X : ∀ t : Θ, d0At s (MvPolynomial.X t) = if t = s then 1 else 0 :=
    fun t => by simp [d0At, MvPolynomial.pderiv_X, Pi.single_apply]
  have hd0_lam : ∀ j : Fin 6, d0At s (lamCoeff j) =
      if h : j = 0 then 0 else if Θ.lam ⟨j, h⟩ = s then 1 else 0 := fun j => by
    by_cases h : j = 0
    · simp [lamCoeff, h, d0At]
    · simp [lamCoeff, h, d0At, map_add, MvPolynomial.pderiv_X,
        Pi.single_apply]
  have hd0_tpow : ∀ (j : Fin 6) (m : ℕ),
      d0At s (MvPolynomial.X (.t j) ^ m) =
        if m = 1 ∧ Θ.t j = s then 1 else 0 := fun j m => by
    cases m with
    | zero => simp [d0At]
    | succ m =>
      cases m with
      | zero => simp [pow_one, hd0_X]
      | succ m =>
        have : d0At s (MvPolynomial.X (.t j) * MvPolynomial.X (.t j) ^ (m + 1)) = 0 := by
          simp [d0At, Derivation.leibniz, smul_eq_mul]
        simpa [pow_succ'] using this
  by_cases h1 : ∃ j : Fin 6, 4 ≤ α j ∧ α = Finsupp.single j (α j)
  · obtain ⟨j, hj4, heq⟩ := h1
    rw [heq, lamYExp_pure j hj4]
    have hmul : d0At s (lamCoeff j * MvPolynomial.X (.t j) ^ (α j - 4)) =
        MvPolynomial.eval 0 (lamCoeff j) * d0At s (MvPolynomial.X (.t j) ^ (α j - 4)) +
        d0At s (lamCoeff j) * MvPolynomial.eval 0 (MvPolynomial.X (Θ.t j) ^ (α j - 4)) := by
      simp [d0At, Derivation.leibniz, smul_eq_mul, mul_comm]
    have hl0 : MvPolynomial.eval 0 (lamCoeff j) = 1 := by
      by_cases h : j = 0 <;> simp [lamCoeff, h]
    rw [hmul, hl0, one_mul, hd0_tpow, hd0_lam]
    have hne_deg : ∀ {β : Fin 6 →₀ ℕ}, expDeg β < 4 → Finsupp.single j (α j) ≠ β :=
      fun hlt h => by have := congrArg expDeg h; rw [expDeg_single] at this; omega
    have hsingle_iff : ∀ (i : Fin 6) (m : ℕ), 0 < m →
        (Finsupp.single j (α j) = Finsupp.single i m ↔ j = i ∧ α j = m) := fun i m hm => by
      refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => by rw [h2, h1]⟩
      have hji : j = i := by
        by_contra hne
        have := congrArg (fun β : Fin 6 →₀ ℕ => β i) h
        simp [hne] at this; omega
      subst hji
      have := congrArg expDeg h; simp [expDeg_single] at this; exact ⟨rfl, this⟩
    cases s with
    | p i => by_cases h : j = 0 <;> simp [h]
    | A uv => by_cases h : j = 0 <;> simp [h]
    | t i =>
      simp only [hsingle_iff i 5 (by omega)]
      have h5 : α j - 4 = 1 ↔ α j = 5 := by omega
      by_cases h : j = 0
      · subst h; simp [h5, and_comm]
      · simp [h, h5, and_comm]
    | lam i =>
      simp only [hsingle_iff i.1 4 (by omega)]
      by_cases hj0 : j = 0
      · subst hj0; simp [i.2.symm]
      · simp only [dif_neg hj0, reduceCtorEq, and_false, if_false, zero_add, Θ.lam.injEq,
          Subtype.ext_iff]
        by_cases hk : α j = 4
        · simp [hk]
        · have : α j - 4 ≠ 0 := by omega
          simp [hk, map_pow, zero_pow this]
    | b uv =>
      dsimp only; rw [if_neg (hne_deg (by simp [expDeg_add, expDeg_single]))]
      by_cases h : j = 0 <;> simp [h]
    | c uvk =>
      dsimp only; rw [if_neg (hne_deg (by simp [expDeg_add, expDeg_single]))]
      by_cases h : j = 0 <;> simp [h]
    | a uv =>
      dsimp only; rw [if_neg (hne_deg (by simp [expDeg_add, expDeg_single]))]
      by_cases h : j = 0 <;> simp [h]
  · have hne_pure : ∀ (i : Fin 6) (m : ℕ), 4 ≤ m → α ≠ Finsupp.single i m :=
      fun i m hm h => h1 ⟨i, by simp [h, hm], by simp [h]⟩
    by_cases h2 : ∃ t : UTriple,
        α = Finsupp.single t.1.1 1 + Finsupp.single t.1.2.1 1 + Finsupp.single t.1.2.2 1
    · obtain ⟨t, heq⟩ := h2
      have hval : d0At s (lamYExp α) = if Θ.c t = s then 1 else 0 := by
        rw [heq, lamYExp_triple]
        by_cases hp : isPaschTriple t = true <;>
          simp [hp, d0At, map_add, MvPolynomial.pderiv_X, Pi.single_apply]
      rw [hval]
      cases s with
      | p _ | A _ => simp
      | t i => simp [hne_pure i 5 (by omega)]
      | lam i => simp [hne_pure i.1 4 (by omega)]
      | b uv =>
        simp only [reduceCtorEq, if_false, eq_comm]
        symm; refine if_neg fun hb => ?_
        have := congrArg lamYExp (heq.symm.trans hb)
        rw [lamYExp_triple, lamYExp_b] at this
        have := congrArg (d0At (.b uv)) this
        simp [d0At, MvPolynomial.pderiv_X] at this
        split_ifs at this <;> simp at this
      | c uvk =>
        have hiff : t = uvk ↔ α = Finsupp.single uvk.1.1 1 + Finsupp.single uvk.1.2.1 1 +
            Finsupp.single uvk.1.2.2 1 := by
          refine ⟨fun h => h ▸ heq, fun hc => ?_⟩
          by_contra hne
          have := congrArg (fun β => d0At (.c uvk) (lamYExp β)) (heq.symm.trans hc)
          rw [lamYExp_triple, lamYExp_triple] at this
          by_cases hp1 : isPaschTriple t = true <;> by_cases hp2 : isPaschTriple uvk = true <;>
            simp [hp1, hp2, d0At, MvPolynomial.pderiv_X, hne] at this
        simp [hiff]
      | a uv =>
        simp only [reduceCtorEq, if_false, eq_comm]
        symm; refine if_neg fun ha => ?_
        have := congrArg expDeg (heq.symm.trans ha)
        simp [expDeg_add, expDeg_single] at this
    · by_cases h3 : ∃ p : DPair, α = Finsupp.single p.1.1 2 + Finsupp.single p.1.2 1
      · obtain ⟨p, heq⟩ := h3
        rw [heq, lamYExp_b, hd0_X]
        cases s with
        | p _ | A _ => simp
        | t i => simp [hne_pure i 5 (by omega) |> fun h => heq ▸ h]
        | lam i => simp [hne_pure i.1 4 (by omega) |> fun h => heq ▸ h]
        | c uvk =>
          simp only [reduceCtorEq, if_false]
          exact (if_neg fun hc => h2 ⟨uvk, heq.trans hc⟩).symm
        | a uv =>
          simp only [reduceCtorEq, if_false, eq_comm]
          symm; refine if_neg fun ha => ?_
          have := congrArg expDeg ha; simp [expDeg_add, expDeg_single] at this
        | b uv =>
          have hiff : p = uv ↔ Finsupp.single p.1.1 2 + Finsupp.single p.1.2 1 =
              Finsupp.single uv.1.1 2 + Finsupp.single uv.1.2 1 := by
            refine ⟨fun h => by rw [h], fun hb => ?_⟩
            by_contra hne
            have := congrArg (fun β => d0At (.b uv) (lamYExp β)) hb
            rw [lamYExp_b, lamYExp_b] at this
            simp [d0At, MvPolynomial.pderiv_X, hne] at this
          simp [hiff]
      · by_cases h4 : ∃ p : UPair, α = Finsupp.single p.1.1 1 + Finsupp.single p.1.2 1
        · obtain ⟨p, heq⟩ := h4
          rw [heq, lamYExp_a, hd0_X]
          cases s with
          | p _ | A _ => simp
          | t i => simp [heq ▸ hne_pure i 5 (by omega)]
          | lam i => simp [heq ▸ hne_pure i.1 4 (by omega)]
          | c uvk => simp [show Finsupp.single p.1.1 1 + Finsupp.single p.1.2 1 ≠ _ from
              fun hc => h2 ⟨uvk, heq.trans hc⟩]
          | b uv => simp [show Finsupp.single p.1.1 1 + Finsupp.single p.1.2 1 ≠ _ from
              fun hb => h3 ⟨uv, heq.trans hb⟩]
          | a uv =>
            have hiff : p = uv ↔ Finsupp.single p.1.1 1 + Finsupp.single p.1.2 1 =
                Finsupp.single uv.1.1 1 + Finsupp.single uv.1.2 1 :=
              ⟨fun h => by rw [h], fun ha => by
                have := @sumExp_injective (Sum.inr (.P p)) (Sum.inr (.P uv)) ha
                cases this; rfl⟩
            simp [hiff]
        · have h0 : lamYExp α = 0 := by rw [lamYExp, dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4]
          rw [h0, show d0At s 0 = 0 from by simp [d0At]]
          cases s with
          | p _ | A _ => rfl
          | t i => simp [hne_pure i 5 (by omega)]
          | lam i => simp [hne_pure i.1 4 (by omega)]
          | c uvk => simp [show α ≠ _ from fun hc => h2 ⟨uvk, hc⟩]
          | b uv => simp [show α ≠ _ from fun hb => h3 ⟨uv, hb⟩]
          | a uv => simp [show α ≠ _ from fun ha => h4 ⟨uv, ha⟩]

private lemma d0At_lamPoly (s : Θ) (f : P6) :
    d0At s (lamPoly f) =
      match s with
      | .p i => lamY 0 (MvPolynomial.pderiv i f)
      | .A uv => lamY 0 (MvPolynomial.X uv.1.2 * MvPolynomial.pderiv uv.1.1 f)
      | .t i => MvPolynomial.coeff (Finsupp.single i 5) f
      | .lam i => MvPolynomial.coeff (Finsupp.single i.1 4) f
      | .b uv => MvPolynomial.coeff (Finsupp.single uv.1.1 2 + Finsupp.single uv.1.2 1) f
      | .c uvk => MvPolynomial.coeff
          (Finsupp.single uvk.1.1 1 + Finsupp.single uvk.1.2.1 1 + Finsupp.single uvk.1.2.2 1) f
      | .a uv => MvPolynomial.coeff (Finsupp.single uv.1.1 1 + Finsupp.single uv.1.2 1) f := by
  let d0Hom : MvPolynomial Θ ℂ →+ ℂ :=
    (MvPolynomial.eval (0 : Θ → ℂ)).toAddMonoidHom.comp (MvPolynomial.pderiv s).toAddMonoidHom
  let mapD : MvPolynomial (Fin 6) (MvPolynomial Θ ℂ) →+ P6 := mapPolyAddHom d0Hom
  have hcoeff_mapD : ∀ (F : MvPolynomial (Fin 6) (MvPolynomial Θ ℂ)) (α : Fin 6 →₀ ℕ),
      MvPolynomial.coeff α (mapD F) = d0Hom (MvPolynomial.coeff α F) :=
    coeff_mapPolyAdd d0Hom
  have hsupp_mapD : ∀ F : MvPolynomial (Fin 6) (MvPolynomial Θ ℂ),
      (mapD F).support ⊆ F.support := fun F α hα =>
    MvPolynomial.mem_support_iff.mpr fun h0 =>
      MvPolynomial.mem_support_iff.mp hα (by rw [hcoeff_mapD, h0, map_zero])
  have hmapD_C : ∀ p : MvPolynomial Θ ℂ, mapD (MvPolynomial.C p) = MvPolynomial.C (d0Hom p) :=
    fun p => MvPolynomial.ext _ _ fun α => by
      rw [hcoeff_mapD, MvPolynomial.coeff_C, MvPolynomial.coeff_C]; split_ifs <;> simp
  have hgen : d0At s (lamPoly f) =
      lamY 0 (mapD (substXY f)) +
      ∑ α ∈ f.support, MvPolynomial.coeff α f * d0At s (lamYExp α) := by
    let F := substXY f
    have hF0 : MvPolynomial.map (MvPolynomial.eval (0 : Θ → ℂ)) F = f :=
      (map_eval_substXY 0 f).trans (substXYAt_zero f)
    have hlp : d0At s (lamPoly f) =
        ∑ α ∈ F.support, d0At s (MvPolynomial.coeff α F) * MvPolynomial.eval 0 (lamYExp α) +
        ∑ α ∈ F.support, MvPolynomial.eval 0 (MvPolynomial.coeff α F) * d0At s (lamYExp α) := by
      simp only [d0At, lamPoly, map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun α _ => by ring
    rw [hlp]
    refine congrArg₂ (· + ·) ?_ ?_
    · dsimp only [lamY, LinearMap.coe_mk, AddHom.coe_mk]
      simp_rw [hcoeff_mapD]
      symm
      refine Finset.sum_subset (hsupp_mapD F) fun α _ hnot => ?_
      have h0 : d0Hom (MvPolynomial.coeff α F) = 0 := by
        rwa [MvPolynomial.notMem_support_iff, hcoeff_mapD] at hnot
      rw [h0, zero_mul]
    · have hcoeff0 : ∀ α, MvPolynomial.eval 0 (MvPolynomial.coeff α F) =
          MvPolynomial.coeff α f := fun α => by
        rw [← hF0, MvPolynomial.coeff_map]
      simp_rw [hcoeff0]
      symm
      refine Finset.sum_subset (by rw [← hF0]; exact MvPolynomial.support_map_subset _ _)
        fun α _ hnot => by rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]
  have hmap_der : ∀ (g : Fin 6 → P6),
      (∀ k : Fin 6, mapD (substXY (MvPolynomial.X k)) = g k) →
      mapD (substXY f) = ∑ k : Fin 6, g k * MvPolynomial.pderiv k f := by
    intro g hg
    have hd0_mul : ∀ p q : MvPolynomial Θ ℂ,
        d0Hom (p * q) = MvPolynomial.eval 0 p * d0Hom q + d0Hom p * MvPolynomial.eval 0 q :=
      fun p q => by simp [d0Hom, Derivation.leibniz, smul_eq_mul, mul_comm]
    have hF_mul : ∀ F1 F2 : MvPolynomial (Fin 6) (MvPolynomial Θ ℂ),
        mapD (F1 * F2) =
          MvPolynomial.map (MvPolynomial.eval 0) F1 * mapD F2 +
          mapD F1 * MvPolynomial.map (MvPolynomial.eval 0) F2 := by
      intro F1 F2; refine MvPolynomial.ext _ _ fun α => ?_
      simp [hcoeff_mapD, MvPolynomial.coeff_map, MvPolynomial.coeff_mul, map_sum, hd0_mul,
        Finset.sum_add_distrib]
    clear hgen
    induction f using MvPolynomial.induction_on with
    | C c =>
      have : substXY (MvPolynomial.C c) = MvPolynomial.C (MvPolynomial.C c) :=
        substXY.commutes c
      rw [this, hmapD_C]
      have hc0 : d0Hom (MvPolynomial.C c) = 0 := by simp [d0Hom]
      simp [hc0]
    | add f1 f2 h1 h2 =>
      simp [map_add, h1, h2, mul_add, Finset.sum_add_distrib]
    | mul_X f1 k h1 =>
      rw [map_mul, hF_mul, (map_eval_substXY 0 f1).trans (substXYAt_zero f1),
        (map_eval_substXY 0 (MvPolynomial.X k)).trans (substXYAt_zero _), hg k, h1]
      simp_rw [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, smul_eq_mul,
        mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      have hterm : (∑ j : Fin 6, g j * (f1 * if k = j then 1 else 0)) = f1 * g k := by
        rw [Finset.sum_eq_single k]
        · simp [mul_comm]
        · intro j _ hjk; simp [hjk.symm]
        · intro h; exact absurd (Finset.mem_univ k) h
      rw [hterm]
      have hs1 : (∑ j : Fin 6, g j * MvPolynomial.pderiv j f1 * MvPolynomial.X k) =
          ∑ j : Fin 6, g j * (MvPolynomial.X k * MvPolynomial.pderiv j f1) :=
        Finset.sum_congr rfl fun j _ => by
          rw [mul_assoc, mul_comm (MvPolynomial.pderiv j f1)]
      rw [hs1]
  have hd0_X : ∀ t : Θ, d0At s (MvPolynomial.X t) = if t = s then 1 else 0 := fun t => by
    simp [d0At, MvPolynomial.pderiv_X, Pi.single_apply]
  have hd0_noPA : (∀ i, s ≠ .p i) → (∀ uv, s ≠ .A uv) →
      mapD (substXY f) = 0 := fun hp hA => by
    rw [hmap_der 0 (fun k => ?_)]; simp
    simp only [substXY, MvPolynomial.aeval_X, map_add, map_sum, hmapD_C]
    have h1 : d0Hom (MvPolynomial.X (.p k)) = 0 := by
      change d0At s _ = 0; rw [hd0_X, if_neg (hp k).symm]
    have h2 : ∀ j : Fin 6, mapD
        (MvPolynomial.C (Epoly k j) * MvPolynomial.X j) = 0 := fun j => by
      refine MvPolynomial.ext _ _ fun α => ?_
      have hc : d0Hom (Epoly k j) = 0 := by
        change d0At s (Epoly k j) = 0
        by_cases h : k = j
        · simp [Epoly, h, d0At]
        · simp [Epoly, h, hd0_X, (hA ⟨(k, j), h⟩).symm]
      rw [hcoeff_mapD, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      split_ifs <;> simp [hc]
    simp [h1, h2]
  have hsum_single : ∀ α₀ : Fin 6 →₀ ℕ,
      (∀ α, d0At s (lamYExp α) = if α = α₀ then 1 else 0) →
      (∑ α ∈ f.support, MvPolynomial.coeff α f * d0At s (lamYExp α)) =
        MvPolynomial.coeff α₀ f := fun α₀ hα => by
    simp_rw [hα]
    by_cases hmem : α₀ ∈ f.support
    · rw [Finset.sum_eq_single α₀]
      · simp
      · intro α _ hne; simp [hne]
      · intro h; exact absurd hmem h
    · rw [MvPolynomial.notMem_support_iff.mp hmem]
      exact Finset.sum_eq_zero fun α hα' => by
        rw [if_neg (fun h : α = α₀ => hmem (h ▸ hα')), mul_zero]
  have hd0_lamY := d0At_lamYExp s
  have hgen' : d0At s (lamPoly f) =
      lamY 0 (mapD (substXY f)) +
      ∑ α ∈ f.support, MvPolynomial.coeff α f * d0At s (lamYExp α) := hgen
  rw [hgen']
  cases s with
  | p i =>
    have hsum0 : (∑ α ∈ f.support, MvPolynomial.coeff α f * d0At (.p i) (lamYExp α)) = 0 := by
      simp [hd0_lamY]
    rw [hsum0, add_zero, hmap_der (fun k => if k = i then 1 else 0) (fun k => ?_)]
    · simp
    · simp only [substXY, MvPolynomial.aeval_X, map_add, map_sum, hmapD_C]
      have h1 : d0Hom (MvPolynomial.X (.p k)) = if k = i then 1 else 0 := by
        change d0At (.p i) _ = _; simp [hd0_X]
      have h2 : ∀ j : Fin 6, mapD
          (MvPolynomial.C (Epoly k j) * MvPolynomial.X j) = 0 := fun j => by
        refine MvPolynomial.ext _ _ fun α => ?_
        have hc : d0Hom (Epoly k j) = 0 := by
          change d0At (.p i) (Epoly k j) = 0
          by_cases h : k = j
          · simp [Epoly, h, d0At]
          · simp [Epoly, h, d0At, MvPolynomial.pderiv_X]
        rw [hcoeff_mapD, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
        split_ifs <;> simp [hc]
      rw [h1]; simp only [h2, Finset.sum_const_zero, add_zero]
      by_cases h : k = i <;> simp [h]
  | A uv =>
    have hsum0 : (∑ α ∈ f.support, MvPolynomial.coeff α f * d0At (.A uv) (lamYExp α)) = 0 := by
      simp [hd0_lamY]
    rw [hsum0, add_zero,
      hmap_der (fun k => if k = uv.1.1 then MvPolynomial.X uv.1.2 else 0) (fun k => ?_)]
    · simp
    · simp only [substXY, MvPolynomial.aeval_X, map_add, map_sum, hmapD_C]
      have h1 : d0Hom (MvPolynomial.X (.p k)) = 0 := by
        change d0At (.A uv) _ = _; simp [hd0_X]
      have h2 : ∀ j : Fin 6, mapD
          (MvPolynomial.C (Epoly k j) * MvPolynomial.X j) =
          if k = uv.1.1 ∧ j = uv.1.2 then MvPolynomial.X uv.1.2 else 0 := fun j => by
        have hc : d0Hom (Epoly k j) = if k = uv.1.1 ∧ j = uv.1.2 then 1 else 0 := by
          change d0At (.A uv) (Epoly k j) = _
          by_cases h : k = j
          · subst h
            have : ¬ (k = uv.1.1 ∧ k = uv.1.2) := fun ⟨a, b⟩ => uv.2 (a.symm.trans b)
            simp [Epoly, this, d0At]
          · simp [Epoly, h, hd0_X, Subtype.ext_iff, Prod.ext_iff]
        refine MvPolynomial.ext _ _ fun α => ?_
        rw [hcoeff_mapD, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
        by_cases h : k = uv.1.1 ∧ j = uv.1.2
        · have hc1 : d0Hom (Epoly k j) = 1 := hc.trans (if_pos h)
          rw [if_pos h, MvPolynomial.coeff_X, ← h.2]
          split_ifs <;> simp [hc1]
        · rw [if_neg h, MvPolynomial.coeff_zero]
          split_ifs <;> simp [hc, h]
      rw [h1, map_zero, zero_add]; simp_rw [h2]
      rw [Finset.sum_eq_single uv.1.2]
      · by_cases hk : k = uv.1.1 <;> simp [hk]
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
  | t i =>
    rw [hd0_noPA (by simp) (by simp), map_zero, zero_add, hsum_single _ (fun α => hd0_lamY α)]
  | lam i =>
    rw [hd0_noPA (by simp) (by simp), map_zero, zero_add, hsum_single _ (fun α => hd0_lamY α)]
  | b uv =>
    rw [hd0_noPA (by simp) (by simp), map_zero, zero_add, hsum_single _ (fun α => hd0_lamY α)]
  | c uvk =>
    rw [hd0_noPA (by simp) (by simp), map_zero, zero_add, hsum_single _ (fun α => hd0_lamY α)]
  | a uv =>
    rw [hd0_noPA (by simp) (by simp), map_zero, zero_add, hsum_single _ (fun α => hd0_lamY α)]

private lemma family_jacobian_det_ne_zero :
    (Matrix.of fun t s : Θ =>
      (MvPolynomial.eval 0 Δpoly * MvPolynomial.eval 0 (MvPolynomial.pderiv s (NumPoly (πVar t))) -
        MvPolynomial.eval 0 (MvPolynomial.pderiv s Δpoly) *
          MvPolynomial.eval 0 (NumPoly (πVar t))) /
      (MvPolynomial.eval 0 Δpoly) ^ 2).det ≠ 0 := by
  let J : Matrix Θ Θ ℂ :=
    Matrix.of fun t s => d0At s (lamPoly (B0 (bidxDual (πVar t).2) * g0 (πVar t).1))
  suffices hJ : J.det ≠ 0 by
    convert hJ using 2
    ext t s; exact jac_entry_eq (πVar t) s
  -- Prove J *ᵥ v = 0 → v = 0 in 7 one-line block steps.
  suffices hinj : ∀ v : Θ → ℂ, J *ᵥ v = 0 → v = 0 by
    by_contra hdet
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    exact hv_ne (hinj v hv0)
  intro v hv
  have hrow : ∀ t : Θ,
      (∑ s : Θ, d0At s (lamPoly (B0 (bidxDual (πVar t).2) * g0 (πVar t).1)) * v s) = 0 :=
    fun t => congrFun hv t
  -- Test polynomial B0 (bidxDual (πVar t).2) * g0 (πVar t).1 and degree-based coeff vanishing.
  have hdeg_ne : ∀ {α β : Fin 6 →₀ ℕ}, expDeg α ≠ expDeg β →
      MvPolynomial.coeff α (MvPolynomial.monomial β (1 : ℂ)) = 0 := fun hne => by
    rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne (congrArg expDeg h.symm))]
  have hpderiv_mon : ∀ (k : Fin 6) (α : Fin 6 →₀ ℕ),
      MvPolynomial.pderiv k (MvPolynomial.monomial α (1 : ℂ)) =
        MvPolynomial.monomial (α - Finsupp.single k 1) (α k : ℂ) := fun k α => by
    simp [MvPolynomial.pderiv_monomial]
  have hlam0_deg5 : ∀ α : Fin 6 →₀ ℕ, expDeg α = 5 →
      lamY 0 (MvPolynomial.monomial α 1) = 0 := fun α hd => by
    rw [lamY_monomial, one_mul, eval_zero_lamYExp, if_neg]
    rintro (⟨i, rfl⟩ | ⟨t, _, rfl⟩) <;> simp [expDeg_single, expDeg_add] at hd
  -- Block 1: v (.p i) = 0 for all i.
  have hvp : ∀ i : Fin 6, v (.p i) = 0 := fun i => by
    let j := anti i
    have hij : i ≠ j := (anti_ne i).symm
    have hnone : third (mkUPair hij).1.1 (mkUPair hij).1.2 = none := by
      simp only [mkUPair]
      split_ifs
      · exact (third_none_iff i j).mpr (Or.inr rfl)
      · rw [third_symm]; exact (third_none_iff i j).mpr (Or.inr rfl)
    have hf : B0 (bidxDual (πVar (.p i)).2) * g0 (πVar (.p i)).1 =
        MvPolynomial.monomial (Finsupp.single i 1 + Finsupp.single j 4) 1 := by
      simp only [πVar, bidxDual, B0, bidxExp, g0_eq, hnone, MvPolynomial.monomial_mul, one_mul]
      congr 1
      simp only [nbExp, mkUPair]
      by_cases hlt : i < j
      · rw [dif_pos hlt]
        dsimp only
        rw [← add_assoc, add_comm (Finsupp.single j 3), add_assoc, ← Finsupp.single_add]
      · rw [dif_neg hlt]
        dsimp only
        rw [← add_assoc, ← Finsupp.single_add,
          add_comm (Finsupp.single j 4) (Finsupp.single i 1)]
    have hαdeg : expDeg (Finsupp.single i 1 + Finsupp.single j 4) = 5 := by
      simp [expDeg_add, expDeg_single]
    have hr := hrow (.p i)
    rw [hf, Finset.sum_eq_single (.p i)] at hr
    · rw [d0At_lamPoly] at hr; dsimp only at hr; rw [hpderiv_mon] at hr
      have hsub1 : (Finsupp.single i 1 + Finsupp.single j 4 - Finsupp.single i 1 : Fin 6 →₀ ℕ) =
          Finsupp.single j 4 := by
        ext m; by_cases h : i = m <;> simp [h]
      have h4j : MvPolynomial.eval (0 : Θ → ℂ) (lamYExp (Finsupp.single j 4)) = 1 := by
        rw [eval_zero_lamYExp]; exact if_pos (Or.inl ⟨j, rfl⟩)
      simp only [hsub1, Finsupp.add_apply, Finsupp.single_apply, if_true, if_neg hij.symm,
        add_zero, Nat.cast_one, lamY_monomial, h4j, one_mul] at hr
      exact hr
    · intro s _ hs
      suffices d0At s (lamPoly (MvPolynomial.monomial
          (Finsupp.single i 1 + Finsupp.single j 4) 1)) = 0 by rw [this, zero_mul]
      rw [d0At_lamPoly]
      cases s with
      | p k =>
        have hki : k ≠ i := fun h => hs (by rw [h])
        dsimp only; rw [hpderiv_mon, lamY_monomial, eval_zero_lamYExp]
        by_cases hkj : j = k
        · rw [hkj]
          have hsub : Finsupp.single i 1 + Finsupp.single k 4 - Finsupp.single k 1 =
              Finsupp.single i 1 + Finsupp.single k 3 := by
            ext m; by_cases hm : k = m
            · subst hm; simp [hkj ▸ hij]
            · simp [Finsupp.single_apply, hm]
          rw [hsub, if_neg, mul_zero]
          rintro (⟨m, hm⟩ | ⟨t, _, ht⟩)
          · by_cases hmi : m = i
            · have hik : i ≠ k := hkj ▸ hij
              have := congrArg (fun β : Fin 6 →₀ ℕ => β k) hm
              simp [hmi, hik] at this
            · have := congrArg (fun β : Fin 6 →₀ ℕ => β i) hm
              simp [Finsupp.single_apply, hmi] at this
          · have := congrArg expDeg ht; simp [expDeg_add, expDeg_single] at this
        · simp [hki.symm, hkj]
      | A uv =>
        dsimp only; rw [hpderiv_mon, X_eq_mon, MvPolynomial.monomial_mul, one_mul]
        set α := Finsupp.single i 1 + Finsupp.single j 4
        by_cases hpos : α uv.1.1 = 0
        · simp [hpos]
        · have hd5 : expDeg (Finsupp.single uv.1.2 1 + (α - Finsupp.single uv.1.1 1)) = 5 := by
            have heq : Finsupp.single uv.1.1 1 + (α - Finsupp.single uv.1.1 1) = α := by
              ext m; by_cases h : uv.1.1 = m
              · subst h; simp; omega
              · simp [h]
            have := congrArg expDeg heq
            rw [expDeg_add, expDeg_single, hαdeg] at this
            rw [expDeg_add, expDeg_single]; omega
          rw [show MvPolynomial.monomial _ (α uv.1.1 : ℂ) =
              (α uv.1.1 : ℂ) • MvPolynomial.monomial _ 1 from by
            rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one],
            LinearMap.map_smul, hlam0_deg5 _ hd5, smul_zero]
      | t k =>
        dsimp only; rw [MvPolynomial.coeff_monomial, if_neg]
        intro h
        by_cases hki : k = i
        · have := congrArg (fun β : Fin 6 →₀ ℕ => β j) h
          simp [hki, hij] at this
        · have := congrArg (fun β : Fin 6 →₀ ℕ => β i) h
          simp [Finsupp.single_apply, hki] at this
      | lam k => dsimp only; exact hdeg_ne (by simp [hαdeg, expDeg_single])
      | b uv => dsimp only; exact hdeg_ne (by simp [hαdeg, expDeg_add, expDeg_single])
      | c uvk => dsimp only; exact hdeg_ne (by simp [hαdeg, expDeg_add, expDeg_single])
      | a uv => dsimp only; exact hdeg_ne (by simp [hαdeg, expDeg_add, expDeg_single])
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Helper: for any monomial of degree 5, d0At (.A uv) (lamPoly (monomial β 1)) = 0.
  have hd0A_deg5 : ∀ (uv : DPair) (β : Fin 6 →₀ ℕ), expDeg β = 5 →
      d0At (.A uv) (lamPoly (MvPolynomial.monomial β 1)) = 0 := fun uv β hβ => by
    rw [d0At_lamPoly]; dsimp only
    rw [hpderiv_mon, X_eq_mon, MvPolynomial.monomial_mul, one_mul]
    by_cases h0 : β uv.1.1 = 0
    · simp [h0]
    · have hd5 : expDeg (Finsupp.single uv.1.2 1 + (β - Finsupp.single uv.1.1 1)) = 5 := by
        have heq : Finsupp.single uv.1.1 1 + (β - Finsupp.single uv.1.1 1) = β := by
          ext m; by_cases h : uv.1.1 = m
          · subst h; simp; omega
          · simp [h]
        have := congrArg expDeg heq
        rw [expDeg_add, expDeg_single, hβ] at this
        rw [expDeg_add, expDeg_single]; omega
      rw [show MvPolynomial.monomial _ (β uv.1.1 : ℂ) =
          (β uv.1.1 : ℂ) • MvPolynomial.monomial _ 1 from by
            rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one],
        LinearMap.map_smul, hlam0_deg5 _ hd5, smul_zero]
  have hd0_sub : ∀ (s : Θ) (f1 f2 : P6),
      d0At s (lamPoly (f1 - f2)) = d0At s (lamPoly f1) - d0At s (lamPoly f2) := fun s f1 f2 => by
    simp [d0At, lamPoly_sub, map_sub]
  -- Helper: compute f_P(u, v, k) = B0 (.x2 k) * g0 (.P (mkUPair huv)).
  have hfP : ∀ {u v : Fin 6} (huv : u ≠ v) (k : Fin 6),
      B0 (.x2 k) * g0 (.P (mkUPair huv)) =
        MvPolynomial.monomial
          (Finsupp.single k 2 + Finsupp.single u 1 + Finsupp.single v 1) (1 : ℂ) -
        match third u v with
        | some w => MvPolynomial.monomial (Finsupp.single k 2 + Finsupp.single w 3) (1 : ℂ)
        | none => (0 : P6) := by
    intro u v huv k
    have hth : third (mkUPair huv).1.1 (mkUPair huv).1.2 = third u v := by
      simp only [mkUPair]; split_ifs
      · rfl
      · exact third_symm v u
    have hexp : Finsupp.single k 2 + nbExp (.P (mkUPair huv)) =
        Finsupp.single k 2 + Finsupp.single u 1 + Finsupp.single v 1 := by
      simp only [nbExp, mkUPair]; split_ifs <;> abel
    simp only [B0, bidxExp, g0_eq, hth]
    cases third u v with
    | none => simp [MvPolynomial.monomial_mul, hexp]
    | some w => simp [mul_sub, MvPolynomial.monomial_mul, hexp]
  -- Block 2: v (.A pq) = 0 for all pq : DPair.
  have hvA : ∀ pq : DPair, v (.A pq) = 0 := fun pq => by
    rcases pq with ⟨⟨u, k⟩, huk⟩
    have hr := hrow (.A ⟨(u, k), huk⟩)
    have hf : B0 (bidxDual (πVar (.A ⟨(u, k), huk⟩)).2) * g0 (πVar (.A ⟨(u, k), huk⟩)).1 =
        MvPolynomial.monomial (Finsupp.single u 1 + Finsupp.single k 3) (1 : ℂ) -
        match third u k with
        | some w => MvPolynomial.monomial (Finsupp.single k 2 + Finsupp.single w 3) (1 : ℂ)
        | none => (0 : P6) := by
      change B0 (.x2 k) * g0 (.P (mkUPair huk)) = _
      rw [hfP huk k]
      congr 2
      rw [add_comm (Finsupp.single k 2), add_assoc, ← Finsupp.single_add]
    have hnot5 : ∀ (j : Fin 6) (w : Fin 6), w ≠ k →
        Finsupp.single k 2 + Finsupp.single w 3 ≠ Finsupp.single j 5 := fun j w hwk h => by
      by_cases hjk : j = k
      · have := congrArg (fun β : Fin 6 →₀ ℕ => β w) h
        simp [hjk, hwk.symm] at this
      · have := congrArg (fun β : Fin 6 →₀ ℕ => β k) h
        simp [hjk] at this
    have hnot4 : ∀ j : Fin 6,
        Finsupp.single u 1 + Finsupp.single k 3 ≠ Finsupp.single j 4 := fun j h => by
      by_cases hju : j = u
      · have := congrArg (fun β : Fin 6 →₀ ℕ => β k) h
        simp [hju, huk] at this
      · have := congrArg (fun β : Fin 6 →₀ ℕ => β u) h
        simp [Finsupp.single_apply, hju] at this
    rw [hf, Finset.sum_eq_single (.A ⟨(u, k), huk⟩)] at hr
    · rw [hd0_sub] at hr
      have h2 : d0At (.A ⟨(u, k), huk⟩) (lamPoly
          (match third u k with
            | some w => MvPolynomial.monomial (Finsupp.single k 2 + Finsupp.single w 3) (1 : ℂ)
            | none => (0 : P6))) = 0 := by
        cases third u k with
        | none => simp [d0At, lamPoly]
        | some w => exact hd0A_deg5 _ _ (by simp [expDeg_add, expDeg_single])
      rw [h2, sub_zero, d0At_lamPoly] at hr; dsimp only at hr
      rw [hpderiv_mon, X_eq_mon, MvPolynomial.monomial_mul, one_mul] at hr
      have hsub : Finsupp.single k 1 +
          (Finsupp.single u 1 + Finsupp.single k 3 - Finsupp.single u 1) =
          Finsupp.single k 4 := by
        ext m; by_cases h1 : u = m
        · subst h1; simp [huk.symm]
        · by_cases h2 : k = m
          · subst h2; simp
          · simp [h2]
      have h4k : MvPolynomial.eval (0 : Θ → ℂ) (lamYExp (Finsupp.single k 4)) = 1 := by
        rw [eval_zero_lamYExp]; exact if_pos (Or.inl ⟨k, rfl⟩)
      simp only [hsub, Finsupp.add_apply, Finsupp.single_apply, if_true, if_neg huk.symm,
        add_zero, Nat.cast_one, lamY_monomial, h4k, one_mul] at hr
      exact hr
    · intro s _ hs
      rw [hd0_sub]
      cases s with
      | p i => rw [hvp i, mul_zero]
      | A rs =>
        have h2 : d0At (.A rs) (lamPoly
            (match third u k with
              | some w => MvPolynomial.monomial (Finsupp.single k 2 + Finsupp.single w 3) (1 : ℂ)
              | none => (0 : P6))) = 0 := by
          cases third u k with
          | none => simp [d0At, lamPoly]
          | some w => exact hd0A_deg5 _ _ (by simp [expDeg_add, expDeg_single])
        rw [h2, sub_zero, d0At_lamPoly]; dsimp only; rw [hpderiv_mon, X_eq_mon,
          MvPolynomial.monomial_mul, one_mul, lamY_monomial, eval_zero_lamYExp]
        have hzero : MvPolynomial.eval 0 (lamYExp
            (Finsupp.single rs.1.2 1 +
              (Finsupp.single u 1 + Finsupp.single k 3 - Finsupp.single rs.1.1 1))) = 0 ∨
            (((Finsupp.single u 1 + Finsupp.single k 3 : Fin 6 →₀ ℕ) rs.1.1 : ℕ) : ℂ) = 0 := by
          by_cases hru : rs.1.1 = u
          · have hsk : rs.1.2 ≠ k := fun h => hs (by
              apply congrArg Θ.A; apply Subtype.ext; exact Prod.ext hru h)
            left
            have hsub : Finsupp.single rs.1.2 1 +
                (Finsupp.single u 1 + Finsupp.single k 3 - Finsupp.single rs.1.1 1) =
                Finsupp.single rs.1.2 1 + Finsupp.single k 3 := by
              rw [hru]; ext m
              by_cases hm : u = m
              · subst hm; simp [huk.symm]
              · simp
            rw [eval_zero_lamYExp, hsub, if_neg]
            rintro (⟨j, hj⟩ | ⟨t, _, ht⟩)
            · by_cases hjk : j = k
              · have := congrArg (fun β : Fin 6 →₀ ℕ => β rs.1.2) hj
                simp [hjk, hsk.symm] at this
              · have := congrArg (fun β : Fin 6 →₀ ℕ => β k) hj
                simp [hjk] at this
            · have := congrArg expDeg ht; simp [expDeg_add, expDeg_single] at this
          · by_cases hrk : rs.1.1 = k
            · have hsk : rs.1.2 ≠ k := hrk ▸ rs.2.symm
              left
              have hsub : Finsupp.single rs.1.2 1 +
                  (Finsupp.single u 1 + Finsupp.single k 3 - Finsupp.single rs.1.1 1) =
                  Finsupp.single rs.1.2 1 + Finsupp.single u 1 + Finsupp.single k 2 := by
                rw [hrk]; ext m
                by_cases hm : k = m
                · subst hm; simp [huk]
                · simp [hm]
              rw [eval_zero_lamYExp, hsub, if_neg]
              rintro (⟨j, hj⟩ | ⟨t, _, ht⟩)
              · by_cases hjk : j = k
                · have := congrArg (fun β : Fin 6 →₀ ℕ => β rs.1.2) hj
                  simp [hjk, hsk.symm] at this
                · have := congrArg (fun β : Fin 6 →₀ ℕ => β k) hj
                  simp [hjk] at this
              · have := congrArg expDeg ht; simp [expDeg_add, expDeg_single] at this
            · right; simp [Ne.symm hru, Ne.symm hrk]
        rw [← eval_zero_lamYExp]
        rcases hzero with h0 | h0
        · rw [h0, mul_zero, zero_mul]
        · change ((((Finsupp.single u 1 + Finsupp.single k 3 : Fin 6 →₀ ℕ) rs.1.1 : ℕ) : ℂ) *
            _) * _ = 0
          rw [h0, zero_mul, zero_mul]
      | t j =>
        simp only [d0At_lamPoly]; rw [hdeg_ne (by simp [expDeg_add, expDeg_single])]
        cases ht : third u k with
        | none => simp
        | some w =>
          rw [MvPolynomial.coeff_monomial, if_neg (hnot5 j w (third_some_spec ht).2.2.1)]; simp
      | lam j =>
        simp only [d0At_lamPoly]; rw [MvPolynomial.coeff_monomial, if_neg (hnot4 j.1)]
        cases third u k with
        | none => simp
        | some _ => rw [hdeg_ne (by simp [expDeg_add, expDeg_single])]; simp
      | b rs =>
        simp only [d0At_lamPoly]; rw [hdeg_ne (by simp [expDeg_add, expDeg_single])]
        cases third u k with
        | none => simp
        | some _ => rw [hdeg_ne (by simp [expDeg_add, expDeg_single])]; simp
      | c uvk =>
        simp only [d0At_lamPoly]; rw [hdeg_ne (by simp [expDeg_add, expDeg_single])]
        cases third u k with
        | none => simp
        | some _ => rw [hdeg_ne (by simp [expDeg_add, expDeg_single])]; simp
      | a rs =>
        simp only [d0At_lamPoly]; rw [hdeg_ne (by simp [expDeg_add, expDeg_single])]
        cases third u k with
        | none => simp
        | some _ => rw [hdeg_ne (by simp [expDeg_add, expDeg_single])]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Block 3: v (.t i) = 0 for all i (diagonal -1).
  have hvt : ∀ i : Fin 6, v (.t i) = 0 := fun i => by
    obtain ⟨hlt, hth⟩ := chosenPair_spec i
    obtain ⟨huv, hiu, hiv, _, _⟩ := third_some_spec hth
    have hf : B0 (bidxDual (πVar (.t i)).2) * g0 (πVar (.t i)).1 =
        MvPolynomial.monomial
          (Finsupp.single i 2 + Finsupp.single (chosenPair i).1 1 +
            Finsupp.single (chosenPair i).2 1) 1 -
        MvPolynomial.monomial (Finsupp.single i 5) 1 := by
      simp [πVar, bidxDual, B0, bidxExp, g0_eq, hth, nbExp, mul_sub, MvPolynomial.monomial_mul,
        ← add_assoc, ← Finsupp.single_add]
    have hnot4 : ∀ j : Fin 6,
        Finsupp.single i 2 + Finsupp.single (chosenPair i).1 1 +
          Finsupp.single (chosenPair i).2 1 ≠ Finsupp.single j 4 := fun j h => by
      by_cases hji : j = i
      · have := congrArg (fun β : Fin 6 →₀ ℕ => β (chosenPair i).1) h
        simp [hji, hiu, huv.symm] at this
      · have := congrArg (fun β : Fin 6 →₀ ℕ => β i) h
        simp [Finsupp.single_apply, hji] at this
    have hr := hrow (.t i)
    rw [hf, Finset.sum_eq_single (.t i)] at hr
    · simp only [hd0_sub, d0At_lamPoly] at hr
      rw [        hdeg_ne (by simp [expDeg_add, expDeg_single]), MvPolynomial.coeff_monomial,
        if_pos rfl] at hr
      simpa using hr
    · intro s _ hs
      rw [hd0_sub]
      cases s with
      | p k => rw [hvp k, mul_zero]
      | A rs => rw [hvA rs, mul_zero]
      | t k =>
        have hki : k ≠ i := fun h => hs (by rw [h])
        simp only [d0At_lamPoly]; rw [hdeg_ne (by simp [expDeg_add, expDeg_single]),
          MvPolynomial.coeff_monomial, if_neg (fun h => hki (by
            by_contra hne
            have := congrArg (fun β : Fin 6 →₀ ℕ => β k) h
            simp [Ne.symm hne] at this))]
        simp
      | lam k =>
        simp only [d0At_lamPoly]; rw [MvPolynomial.coeff_monomial, if_neg (hnot4 k.1),
          hdeg_ne (by simp [expDeg_single])]; simp
      | b rs =>
        simp only [d0At_lamPoly]; rw [hdeg_ne (by simp [expDeg_add, expDeg_single]),
          hdeg_ne (by simp [expDeg_add, expDeg_single])]; simp
      | c uvk =>
        simp only [d0At_lamPoly]; rw [hdeg_ne (by simp [expDeg_add, expDeg_single]),
          hdeg_ne (by simp [expDeg_add, expDeg_single])]; simp
      | a rs =>
        simp only [d0At_lamPoly]; rw [hdeg_ne (by simp [expDeg_add, expDeg_single]),
          hdeg_ne (by simp [expDeg_add, expDeg_single])]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Block 4: v (.lam i) = 0 for all i : NzFin6.
  have hvlam : ∀ i : NzFin6, v (.lam i) = 0 := fun i => by
    have hf : B0 (bidxDual (πVar (.lam i)).2) * g0 (πVar (.lam i)).1 =
        MvPolynomial.monomial (Finsupp.single i.1 4) 1 -
        MvPolynomial.monomial (Finsupp.single 0 4) 1 := by
      simp [πVar, bidxDual, B0, bidxExp, g0_eq]
    have hr := hrow (.lam i)
    rw [hf, Finset.sum_eq_single (.lam i)] at hr
    · simp only [hd0_sub, d0At_lamPoly] at hr; rw [MvPolynomial.coeff_monomial, if_pos rfl,
        MvPolynomial.coeff_monomial, if_neg (fun h => i.2 (by
          by_contra hne; have := congrArg (fun β : Fin 6 →₀ ℕ => β i.1) h
          simp [Ne.symm hne] at this))] at hr
      simpa using hr
    · intro s _ hs
      rw [hd0_sub]
      cases s with
      | p k => rw [hvp, mul_zero]
      | A rs => rw [hvA, mul_zero]
      | t k => rw [hvt, mul_zero]
      | lam k =>
        have hki : k.1 ≠ i.1 := fun h => hs (congrArg Θ.lam (Subtype.ext h))
        simp only [d0At_lamPoly]; rw [MvPolynomial.coeff_monomial,
          if_neg (fun h => hki (by
            by_contra hne; have := congrArg (fun β : Fin 6 →₀ ℕ => β k.1) h
            simp [Ne.symm hne] at this)),
          MvPolynomial.coeff_monomial, if_neg (fun h => k.2 (by
            by_contra hne; have := congrArg (fun β : Fin 6 →₀ ℕ => β k.1) h
            simp [Ne.symm hne] at this))]
        simp
      | b _ | c _ | a _ =>
        simp only [d0At_lamPoly]
        rw [hdeg_ne (by simp [expDeg_add, expDeg_single]),
          hdeg_ne (by simp [expDeg_add, expDeg_single])]
        simp
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Block 5: v (.b pq) = 0 for all pq : DPair.
  have hvb : ∀ pq : DPair, v (.b pq) = 0 := fun pq => by
    have hf : B0 (bidxDual (πVar (.b pq)).2) * g0 (πVar (.b pq)).1 =
        MvPolynomial.monomial (Finsupp.single pq.1.1 2 + Finsupp.single pq.1.2 1) (1 : ℂ) -
        match third pq.1.1 pq.1.2 with
        | some w => MvPolynomial.monomial (Finsupp.single pq.1.1 1 + Finsupp.single w 3) (1 : ℂ)
        | none => (0 : P6) := by
      have hth : third (mkUPair pq.2).1.1 (mkUPair pq.2).1.2 = third pq.1.1 pq.1.2 := by
        simp only [mkUPair]; split_ifs
        · rfl
        · exact third_symm _ _
      have hexp : Finsupp.single pq.1.1 1 + nbExp (.P (mkUPair pq.2)) =
          Finsupp.single pq.1.1 2 + Finsupp.single pq.1.2 1 := by
        simp only [nbExp, mkUPair]
        by_cases hlt : pq.1.1 < pq.1.2
        · simp only [dif_pos hlt, ← add_assoc, ← Finsupp.single_add]
        · simp only [dif_neg hlt]
          rw [add_comm (Finsupp.single pq.1.2 1), ← add_assoc, ← Finsupp.single_add]
      simp only [πVar, bidxDual, B0, bidxExp, g0_eq, hth]
      cases third pq.1.1 pq.1.2 <;> simp [mul_sub, MvPolynomial.monomial_mul, hexp]
    have hr := hrow (.b pq)
    rw [hf, Finset.sum_eq_single (.b pq)] at hr
    · simp only [hd0_sub, d0At_lamPoly] at hr; rw [MvPolynomial.coeff_monomial, if_pos rfl] at hr
      cases ht' : third pq.1.1 pq.1.2 with
      | none => rw [ht'] at hr; simpa using hr
      | some w =>
        rw [ht'] at hr; dsimp only at hr
        rw [hdeg_ne (by simp [expDeg_add, expDeg_single])] at hr; simpa using hr
    · intro s _ hs
      rw [hd0_sub]
      cases s with
      | p _ => rw [hvp, mul_zero]
      | A _ => rw [hvA, mul_zero]
      | t _ => rw [hvt, mul_zero]
      | lam _ => rw [hvlam, mul_zero]
      | b rs =>
        have hne : rs ≠ pq := fun h => hs (by rw [h])
        simp only [d0At_lamPoly]; rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne (by
          have h1 := congrArg lamYExp h
          rw [lamYExp_b, lamYExp_b] at h1
          have := congrArg (MvPolynomial.eval (Pi.single (.b rs) (1 : ℂ))) h1
          exact by_contra fun e => by simp [Ne.symm e] at this))]
        cases third pq.1.1 pq.1.2 with
        | none => simp
        | some _ => rw [hdeg_ne (by simp [expDeg_add, expDeg_single])]; simp
      | c uvk =>
        simp only [d0At_lamPoly]; rw [MvPolynomial.coeff_monomial, if_neg (fun h => by
          have h1 := congrArg lamYExp h
          rw [lamYExp_b, lamYExp_triple] at h1
          have := congrArg (d0At (.b pq)) h1
          by_cases hp : isPaschTriple uvk = true <;>
            simp [hp, d0At, MvPolynomial.pderiv_X] at this)]
        cases third pq.1.1 pq.1.2 with
        | none => simp
        | some _ => rw [hdeg_ne (by simp [expDeg_add, expDeg_single])]; simp
      | a rs =>
        simp only [d0At_lamPoly]; rw [hdeg_ne (by simp [expDeg_add, expDeg_single])]
        cases third pq.1.1 pq.1.2 with
        | none => simp
        | some _ => rw [hdeg_ne (by simp [expDeg_add, expDeg_single])]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Block 6: v (.c tr) = 0 for all tr : UTriple.
  have hvc : ∀ tr : UTriple, v (.c tr) = 0 := fun tr => by
    have hf : B0 (bidxDual (πVar (.c tr)).2) * g0 (πVar (.c tr)).1 =
        MvPolynomial.monomial
          (Finsupp.single tr.1.1 1 + Finsupp.single tr.1.2.1 1 +
            Finsupp.single tr.1.2.2 1) (1 : ℂ) -
        match third tr.1.1 tr.1.2.1 with
        | some w => MvPolynomial.monomial (Finsupp.single tr.1.2.2 1 + Finsupp.single w 3) (1 : ℂ)
        | none => (0 : P6) := by
      simp only [πVar, bidxDual, B0, bidxExp, g0_eq, nbExp]
      cases third tr.1.1 tr.1.2.1 <;>
        simp [mul_sub, MvPolynomial.monomial_mul, add_comm, add_left_comm]
    have hr := hrow (.c tr)
    rw [hf, Finset.sum_eq_single (.c tr)] at hr
    · simp only [hd0_sub, d0At_lamPoly] at hr; rw [MvPolynomial.coeff_monomial, if_pos rfl] at hr
      cases ht' : third tr.1.1 tr.1.2.1 with
      | none => rw [ht'] at hr; simpa using hr
      | some w =>
        rw [ht'] at hr; dsimp only at hr
        rw [hdeg_ne (by simp [expDeg_add, expDeg_single])] at hr; simpa using hr
    · intro s _ hs
      rw [hd0_sub]
      cases s with
      | p _ => rw [hvp, mul_zero]
      | A _ => rw [hvA, mul_zero]
      | t _ => rw [hvt, mul_zero]
      | lam _ => rw [hvlam, mul_zero]
      | b _ => rw [hvb, mul_zero]
      | c uvk =>
        have hne : uvk ≠ tr := fun h => hs (by rw [h])
        simp only [d0At_lamPoly]; rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne (by
          have h1 := congrArg (fun β => d0At (.c uvk) (lamYExp β)) h
          rw [lamYExp_triple, lamYExp_triple] at h1
          by_cases p1 : isPaschTriple tr = true <;> by_cases p2 : isPaschTriple uvk = true <;>
            simp [p1, p2, d0At, MvPolynomial.pderiv_X, hne.symm] at h1))]
        cases third tr.1.1 tr.1.2.1 with
        | none => simp
        | some _ => rw [hdeg_ne (by simp [expDeg_add, expDeg_single])]; simp
      | a rs =>
        simp only [d0At_lamPoly]; rw [hdeg_ne (by simp [expDeg_add, expDeg_single])]
        cases third tr.1.1 tr.1.2.1 with
        | none => simp
        | some _ => rw [hdeg_ne (by simp [expDeg_add, expDeg_single])]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Block 7: v (.a pq) = 0 for all pq : UPair.
  have hva : ∀ pq : UPair, v (.a pq) = 0 := fun pq => by
    have hf : B0 (bidxDual (πVar (.a pq)).2) * g0 (πVar (.a pq)).1 =
        MvPolynomial.monomial (Finsupp.single pq.1.1 1 + Finsupp.single pq.1.2 1) (1 : ℂ) -
        match third pq.1.1 pq.1.2 with
        | some w => MvPolynomial.monomial (Finsupp.single w 3) (1 : ℂ)
        | none => (0 : P6) := by
      simp only [πVar, bidxDual, B0, bidxExp, g0_eq, nbExp]
      cases third pq.1.1 pq.1.2 <;> simp [mul_sub]
    have hr := hrow (.a pq)
    rw [hf, Finset.sum_eq_single (.a pq)] at hr
    · simp only [hd0_sub, d0At_lamPoly] at hr; rw [MvPolynomial.coeff_monomial, if_pos rfl] at hr
      cases ht' : third pq.1.1 pq.1.2 with
      | none => rw [ht'] at hr; simpa using hr
      | some w =>
        rw [ht'] at hr; dsimp only at hr
        rw [hdeg_ne (by simp [expDeg_add, expDeg_single])] at hr; simpa using hr
    · intro s _ hs
      rw [hd0_sub]
      cases s with
      | p _ => rw [hvp, mul_zero]
      | A _ => rw [hvA, mul_zero]
      | t _ => rw [hvt, mul_zero]
      | lam _ => rw [hvlam, mul_zero]
      | b _ => rw [hvb, mul_zero]
      | c _ => rw [hvc, mul_zero]
      | a rs =>
        have hne : rs ≠ pq := fun h => hs (by rw [h])
        simp only [d0At_lamPoly]; rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne (by
          have := @sumExp_injective (Sum.inr (.P rs)) (Sum.inr (.P pq)) h.symm
          cases this; rfl))]
        cases third pq.1.1 pq.1.2 with
        | none => simp
        | some _ => rw [hdeg_ne (by simp [expDeg_add, expDeg_single])]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  ext s
  cases s
  · exact hvp _
  · exact hvA _
  · exact hvt _
  · exact hvlam _
  · exact hvb _
  · exact hvc _
  · exact hva _

/-- Nilpotency collapse: every family member `IX θ` (`eval θ Δpoly ≠ 0`) containing `X_r ^ 20` for
all `r : Fin 6` forces `p_0 = 0` and `t = 0`. -/
private lemma nilpotency_collapse {θ : Θ → ℂ} (hθ : MvPolynomial.eval θ Δpoly ≠ 0)
    (hnil : ∀ r : Fin 6, MvPolynomial.X r ^ 20 ∈ IX θ) :
    (∀ r : Fin 6, θ (.p r) = 0) ∧ (∀ i : Fin 6, θ (.t i) = 0) := by
  have hex : MvPolynomial.eval θ extraPoly ≠ 0 :=
    right_ne_zero_of_mul (by rwa [Δpoly, map_mul] at hθ)
  have hE : (Epoly.map (MvPolynomial.eval θ)).det ≠ 0 := fun h0 =>
    hex (by simp [extraPoly, RingHom.map_det, h0])
  have hlam_ne : ∀ i : Fin 6, MvPolynomial.eval θ (lamCoeff i) ≠ 0 := fun i => by
    by_cases h : i = 0
    · simp [lamCoeff, h]
    · intro h0
      apply hex
      have hprod : (∏ j : NzFin6, (1 + θ (.lam j))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ ⟨i, h⟩) (by simpa [lamCoeff, h] using h0)
      simp [extraPoly, map_prod, hprod]
  -- Every f ∈ IY θ equals substXYAt θ f' for some f' ∈ IX θ; hence substXYAt θ (X_r ^ 20) ∈ IY θ.
  have hy_in : ∀ r : Fin 6, substXYAt θ (MvPolynomial.X r ^ 20) ∈ IY θ := fun r => by
    intro g
    -- Invert substXYAt θ on g.
    let E : Matrix (Fin 6) (Fin 6) ℂ := Epoly.map (MvPolynomial.eval θ)
    let invS : P6 →ₐ[ℂ] P6 := MvPolynomial.aeval fun j =>
      ∑ k : Fin 6, MvPolynomial.C (E⁻¹ j k) * (MvPolynomial.X k - MvPolynomial.C (θ (.p k)))
    have hsg : substXYAt θ (invS g) = g := by
      have hcomp : (substXYAt θ).comp invS = AlgHom.id ℂ P6 := by
        apply MvPolynomial.algHom_ext; intro j
        simp only [AlgHom.comp_apply, AlgHom.id_apply, invS, MvPolynomial.aeval_X, map_sum,
          map_mul, map_sub, substXYAt, MvPolynomial.algHom_C, algebraMap_eq,
          add_sub_cancel_left, Finset.mul_sum]
        rw [Finset.sum_comm]
        have hc : ∀ m, (∑ k : Fin 6, MvPolynomial.C (E⁻¹ j k) *
            (MvPolynomial.C (MvPolynomial.eval θ (Epoly k m)) * MvPolynomial.X m)) =
            MvPolynomial.C ((E⁻¹ * E) j m) * MvPolynomial.X m := fun m => by
          simp [E, Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, mul_assoc]
        simp_rw [hc, Matrix.nonsing_inv_mul E (Ne.isUnit hE), Matrix.one_apply]; simp
      exact AlgHom.congr_fun hcomp g
    have h0 := hnil r (invS g)
    simpa [lamAt, map_mul, hsg] using h0
  have hp0 : ∀ r : Fin 6, θ (.p r) = 0 := fun r => by
    have h0 := hy_in r
      (MvPolynomial.X 0 ^ 4 - MvPolynomial.C (θ (.t 0)) * MvPolynomial.X 0 ^ 3)
    rw [mul_comm, lamY_mul_w4, map_pow, substXYAt, MvPolynomial.aeval_X] at h0
    simp only [map_pow, map_add, MvPolynomial.eval_C, map_sum, map_mul, MvPolynomial.eval_X,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h0
    exact eq_zero_of_pow_eq_zero h0
  have ht0 : ∀ i : Fin 6, θ (.t i) = 0 := fun i => by
    let E : Matrix (Fin 6) (Fin 6) ℂ := Epoly.map (MvPolynomial.eval θ)
    have hvec : E *ᵥ Pi.single i (θ (.t i)) = 0 := by
      ext r
      have h0 := hy_in r (MvPolynomial.X i ^ 4)
      rw [mul_comm, lamY_mul_X_pow4] at h0
      have hev := (mul_eq_zero.mp h0).resolve_left (hlam_ne i)
      rw [map_pow, substXYAt, MvPolynomial.aeval_X, hp0 r, map_zero, zero_add, map_pow] at hev
      have hpow := eq_zero_of_pow_eq_zero hev
      simpa [E, Matrix.mulVec, dotProduct, map_sum, map_mul, Pi.single_apply] using hpow
    have hsingle0 : (Pi.single i (θ (.t i)) : Fin 6 → ℂ) = 0 := by
      have := congrArg (E⁻¹ *ᵥ ·) hvec
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul E (Ne.isUnit hE),
        Matrix.one_mulVec, Matrix.mulVec_zero] at this
    simpa using congrFun hsingle0 i
  exact ⟨hp0, ht0⟩

/-- Universal Kaehler differential obstruction: for every `θ` with `eval θ Δpoly ≠ 0` and `t = 0`,
the socle element `σ = mk (Y_0^4) ∈ P6 ⧸ IY θ` is nonconstant and lies in `ker D`! -/
private lemma kaehler_obstruction_IY {θ : Θ → ℂ} (hθ : MvPolynomial.eval θ Δpoly ≠ 0)
    (ht0 : ∀ i : Fin 6, θ (.t i) = 0) :
    ∃ σ : P6 ⧸ IY θ,
      KaehlerDifferential.D ℂ (P6 ⧸ IY θ) σ = 0 ∧
      σ ∉ Set.range (algebraMap ℂ (P6 ⧸ IY θ)) := by
  have hex : MvPolynomial.eval θ extraPoly ≠ 0 :=
    right_ne_zero_of_mul (by rwa [Δpoly, map_mul] at hθ)
  have hlam : ∀ i : Fin 6, MvPolynomial.eval θ (lamCoeff i) ≠ 0 := fun i => by
    by_cases h : i = 0
    · simp [lamCoeff, h]
    · intro h0; apply hex
      have hp : (∏ j : NzFin6, (1 + θ (.lam j))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ ⟨i, h⟩) (by simpa [lamCoeff, h] using h0)
      simp [extraPoly, map_prod, hp]
  let c012 : ℂ := 1 + θ (.c t012)
  have hc012 : c012 ≠ 0 := fun h0 => hex (by simp [extraPoly, c012, h0])
  let A := P6 ⧸ IY θ
  let mk : P6 →ₐ[ℂ] A := Ideal.Quotient.mkₐ ℂ (IY θ)
  let y : Fin 6 → A := fun i => mk (MvPolynomial.X i)
  let σ : A := y 0 ^ 4
  let d : Derivation ℂ A Ω[A⁄ℂ] := KaehlerDifferential.D ℂ A
  -- σ ∉ Set.range (algebraMap ℂ A) because lamY θ vanishes on 1 and IY θ, while lamY θ (Y_0^4) = 1.
  have hσ_nonconst : σ ∉ Set.range (algebraMap ℂ A) := by
    rintro ⟨c, hc⟩
    have hmem : MvPolynomial.X 0 ^ 4 - MvPolynomial.C c ∈ IY θ := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
      have hmk : Ideal.Quotient.mk (IY θ) (MvPolynomial.X 0 ^ 4) = σ := rfl
      have hmkC : Ideal.Quotient.mk (IY θ) (MvPolynomial.C c) = algebraMap ℂ A c := rfl
      rw [hmk, hmkC, hc, sub_self]
    have h1 := hmem 1
    rw [one_mul, map_sub,
      show MvPolynomial.X (0 : Fin 6) ^ 4 = 1 * MvPolynomial.X 0 ^ 4 from (one_mul _).symm,
      lamY_mul_X_pow4, map_one, mul_one, show MvPolynomial.eval θ (lamCoeff 0) = 1 from
        by simp [lamCoeff],
      show MvPolynomial.C c = MvPolynomial.monomial (0 : Fin 6 →₀ ℕ) c from rfl,
      lamY_monomial, show (0 : Fin 6 →₀ ℕ) = Finsupp.single 0 0 from by simp,
      lamYExp_pure_lt4 0 (by omega), map_zero, mul_zero, sub_zero] at h1
    exact one_ne_zero h1
  -- Algebra relations in A at t = 0:
  obtain ⟨hrel5, hrel4, hrel31, hrel21, _⟩ := IY_relations (θ := θ)
  have hy5 : ∀ u : Fin 6, y u ^ 5 = 0 := fun u => by
    have h := hrel5 u; simp only [ht0, map_zero, zero_mul, sub_zero] at h
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h
  have hy4 : ∀ u : Fin 6, y u ^ 4 = MvPolynomial.eval θ (lamCoeff u) • σ := fun u => by
    have h := hrel4 u; simp only [ht0, map_zero, zero_mul, sub_zero] at h
    have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
    rw [map_sub, MvPolynomial.C_mul'] at h0
    have hsm : Ideal.Quotient.mk (IY θ)
        (MvPolynomial.eval θ (lamCoeff u) • MvPolynomial.X 0 ^ 4) =
        MvPolynomial.eval θ (lamCoeff u) • σ :=
      map_smul mk (MvPolynomial.eval θ (lamCoeff u)) (MvPolynomial.X 0 ^ 4)
    rw [hsm] at h0
    exact sub_eq_zero.mp h0
  have hy31 : ∀ {u v : Fin 6}, u ≠ v → y u ^ 3 * y v = 0 := fun huv =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (hrel31 _ _ huv)
  have hy21 : ∀ {u v : Fin 6} (huv : u ≠ v), y u ^ 2 * y v = θ (.b ⟨(u, v), huv⟩) • σ := by
    intro u v huv
    have h := hrel21 ⟨(u, v), huv⟩; simp only [ht0, map_zero, zero_mul, sub_zero] at h
    have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
    rw [map_sub, MvPolynomial.C_mul'] at h0
    have hsm : Ideal.Quotient.mk (IY θ) (θ (.b ⟨(u, v), huv⟩) • MvPolynomial.X 0 ^ 4) =
        θ (.b ⟨(u, v), huv⟩) • σ := map_smul mk _ (MvPolynomial.X 0 ^ 4)
    rw [hsm] at h0
    exact sub_eq_zero.mp h0
  have hd_pow : ∀ (x : A) (m : ℕ), d (x ^ m) = (m : ℂ) • (x ^ (m - 1) • d x) := fun x m => by
    rw [d.leibniz_pow, Nat.cast_smul_eq_nsmul ℂ]
  -- (i) σ • d (y u) = 0 for all u : Fin 6.
  have hσ_dy : ∀ u : Fin 6, σ • d (y u) = 0 := fun u => by
    have h0 : d (y u ^ 5) = 0 := by rw [hy5, map_zero]
    rw [hd_pow (y u) 5, show 5 - 1 = 4 from rfl, hy4 u,
      IsScalarTower.smul_assoc, ← mul_smul] at h0
    have hcoeff : (5 : ℂ) * MvPolynomial.eval θ (lamCoeff u) ≠ 0 :=
      mul_ne_zero (by norm_num) (hlam u)
    exact (smul_eq_zero.mp h0).resolve_left hcoeff
  -- (ii) (y u ^ 3) • d (y v) = 0 for all u ≠ v.
  have hy3_dy : ∀ {u v : Fin 6}, u ≠ v → (y u ^ 3) • d (y v) = 0 := fun {u v} huv => by
    have h0 : d (y u ^ 3 * y v) = 0 := by rw [hy31 huv, map_zero]
    rw [d.leibniz, hd_pow (y u) 3, show 3 - 1 = 2 from rfl,
      show ((3 : ℕ) : ℂ) = 3 from by norm_num, smul_comm (y v) (3 : ℂ),
      show y v • (y u ^ 2 • d (y u)) = (y v * y u ^ 2) • d (y u) from
        (mul_smul (y v) (y u ^ 2) (d (y u))).symm,
      mul_comm (y v), hy21 huv, IsScalarTower.smul_assoc, hσ_dy u,
      smul_zero, smul_zero, add_zero] at h0
    exact h0
  -- (iii) y u * y v for u < v at t = 0:
  have hy11 : ∀ p : UPair,
      y p.1.1 * y p.1.2 = θ (.a p) • σ +
        ∑ k : Fin 6,
          (MvPolynomial.eval θ
            (lamYExp (Finsupp.single k 1 + (Finsupp.single p.1.1 1 + Finsupp.single p.1.2 1))) /
            MvPolynomial.eval θ (lamCoeff k)) • y k ^ 3 := by
    intro p
    suffices hmem : MvPolynomial.X p.1.1 * MvPolynomial.X p.1.2 -
        MvPolynomial.C (θ (.a p)) * MvPolynomial.X 0 ^ 4 -
        ∑ k : Fin 6, MvPolynomial.C
          (MvPolynomial.eval θ
            (lamYExp (Finsupp.single k 1 + (Finsupp.single p.1.1 1 + Finsupp.single p.1.2 1))) /
            MvPolynomial.eval θ (lamCoeff k)) * MvPolynomial.X k ^ 3 ∈ IY θ by
      have hmk_sm : ∀ (c : ℂ) (f : P6),
          Ideal.Quotient.mk (IY θ) (MvPolynomial.C c * f) =
            c • Ideal.Quotient.mk (IY θ) f := fun c f => by
        rw [MvPolynomial.C_mul']; exact map_smul mk c f
      have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
      rw [map_sub, map_sub, map_mul, hmk_sm, map_sum, sub_sub] at h0
      simp_rw [hmk_sm, map_pow] at h0
      exact sub_eq_zero.mp h0
    intro g
    rw [g.as_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun β _ => ?_
    have hm : MvPolynomial.monomial β (MvPolynomial.coeff β g) =
        MvPolynomial.coeff β g • MvPolynomial.monomial β 1 := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hm, smul_mul_assoc, LinearMap.map_smul]
    suffices lamY θ (MvPolynomial.monomial β 1 * _) = 0 by rw [this, smul_zero]
    rw [mul_sub, mul_sub, map_sub, map_sub, Finset.mul_sum, map_sum]
    have hterm4 : lamY θ (MvPolynomial.monomial β 1 *
        (MvPolynomial.C (θ (.a p)) * MvPolynomial.X 0 ^ 4)) =
        if β = 0 then θ (.a p) else 0 := by
      have hw4 : (MvPolynomial.X (0 : Fin 6) ^ 4 : P6) =
          MvPolynomial.X 0 ^ 4 - MvPolynomial.C (θ (.t 0)) * MvPolynomial.X 0 ^ 3 := by
        simp [ht0]
      rw [← mul_assoc, mul_comm (MvPolynomial.monomial β 1), mul_assoc,
        show MvPolynomial.C (θ (.a p)) * _ = θ (.a p) • _ from MvPolynomial.C_mul',
        LinearMap.map_smul, smul_eq_mul, hw4, lamY_mul_w4, MvPolynomial.eval_monomial, one_mul]
      by_cases h : β = 0
      · subst h; simp
      · rw [if_neg h]; obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr h
        rw [Finsupp.prod, Finset.prod_eq_zero hj (zero_pow (Finsupp.mem_support_iff.mp hj)),
          mul_zero]
    have hterm3 : ∀ k : Fin 6,
        lamY θ (MvPolynomial.monomial β 1 * MvPolynomial.X k ^ 3) =
          if β = Finsupp.single k 1 then MvPolynomial.eval θ (lamCoeff k) else 0 := fun k => by
      rw [show (MvPolynomial.X k ^ 3 : P6) = MvPolynomial.monomial (Finsupp.single k 3) 1 from
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul, lamY_monomial, one_mul]
      by_cases hpure : β = Finsupp.single k (β k)
      · conv_lhs => rw [hpure]
        rw [← Finsupp.single_add]
        by_cases hm0 : β k = 0
        · have hne : β ≠ Finsupp.single k 1 := fun h => by simp [h] at hm0
          rw [hm0, lamYExp_pure_lt4 k (by omega), if_neg hne, map_zero]
        · by_cases hm1 : β k = 1
          · rw [if_pos (by rwa [hm1] at hpure), hm1, lamYExp_pure k (by omega)]; simp
          · have hne : β ≠ Finsupp.single k 1 := fun h => hm1 (by rw [h]; simp)
            rw [if_neg hne, lamYExp_pure k (by omega)]
            have hne0 : β k + 3 - 4 ≠ 0 := by omega
            rw [map_mul, map_pow, MvPolynomial.eval_X, ht0 k, zero_pow hne0, mul_zero]
      · have hne : β ≠ Finsupp.single k 1 := fun h => hpure (by simp [h])
        obtain ⟨j, hjk, hjpos⟩ : ∃ j : Fin 6, j ≠ k ∧ 0 < β j := by
          by_contra hall; push Not at hall
          refine hpure (Finsupp.ext fun j => ?_)
          by_cases h : j = k
          · subst h; simp
          · have := hall j h; simp [Ne.symm h]; omega
        have hle : β j ≤ expDeg β := Finset.single_le_sum (f := fun m => β m)
          (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr (by omega))
        rw [if_neg hne, lamYExp_eq_zero_of_mixed_deg_ge4 (by rw [expDeg_add, expDeg_single]; omega)
          ⟨k, j, hjk.symm, by simp, by simp [hjpos]⟩, map_zero]
    have hterm3' : ∀ k : Fin 6,
        lamY θ (MvPolynomial.monomial β 1 *
          (MvPolynomial.C
            (MvPolynomial.eval θ
              (lamYExp (Finsupp.single k 1 + (Finsupp.single p.1.1 1 + Finsupp.single p.1.2 1))) /
              MvPolynomial.eval θ (lamCoeff k)) * MvPolynomial.X k ^ 3)) =
        if β = Finsupp.single k 1 then
          MvPolynomial.eval θ
            (lamYExp (Finsupp.single k 1 + (Finsupp.single p.1.1 1 + Finsupp.single p.1.2 1)))
        else 0 := fun k => by
      rw [← mul_assoc, mul_comm (MvPolynomial.monomial β 1), mul_assoc,
        show MvPolynomial.C _ * _ = (_ / _) • _ from MvPolynomial.C_mul',
        LinearMap.map_smul, smul_eq_mul, hterm3 k]
      split_ifs
      · exact div_mul_cancel₀ _ (hlam k)
      · exact mul_zero _
    simp_rw [hterm4, hterm3']
    rw [show (MvPolynomial.X p.1.1 * MvPolynomial.X p.1.2 : P6) =
        MvPolynomial.monomial (Finsupp.single p.1.1 1 + Finsupp.single p.1.2 1) 1 from by
        rw [X_eq_mon, X_eq_mon, MvPolynomial.monomial_mul, one_mul],
      MvPolynomial.monomial_mul, one_mul, lamY_monomial, one_mul]
    by_cases hβ0 : β = 0
    · subst hβ0
      have h0s : ∀ k : Fin 6, (0 : Fin 6 →₀ ℕ) ≠ Finsupp.single k 1 := fun k h => by
        have := congrArg expDeg h; rw [expDeg_single] at this; simp [expDeg] at this
      simp [lamYExp_a, h0s]
    · rw [if_neg hβ0, sub_zero]
      by_cases h1 : ∃ k : Fin 6, β = Finsupp.single k 1
      · obtain ⟨k, rfl⟩ := h1
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk
          refine if_neg fun h => hjk ?_
          have := congrArg (fun γ : Fin 6 →₀ ℕ => γ j) h
          simp [hjk] at this
        · intro h; exact absurd (Finset.mem_univ k) h
      · have hsum0 : (∑ k : Fin 6, if β = Finsupp.single k 1 then
            MvPolynomial.eval θ (lamYExp
              (Finsupp.single k 1 + (Finsupp.single p.1.1 1 + Finsupp.single p.1.2 1)))
            else 0) = 0 := Finset.sum_eq_zero fun k _ => if_neg fun h => h1 ⟨k, h⟩
        have hdeg2 : 2 ≤ expDeg β := two_le_expDeg_of_ne_zero_ne_single hβ0 fun k hk => h1 ⟨k, hk⟩
        rw [hsum0, sub_zero,
          lamYExp_eq_zero_of_mixed_deg_ge4 (by simp [expDeg_add, expDeg_single]; omega)
            ⟨p.1.1, p.1.2, ne_of_lt p.2, by simp, by simp⟩,
          map_zero]
  -- (iv) Apply hy11 to (0,1), (0,2), (1,2) and differentiate y 0 * y 1 * y 2 = c012 • σ.
  let ω : Fin 6 → Ω[A⁄ℂ] := fun i =>
    (MvPolynomial.eval θ (lamCoeff i))⁻¹ • ((y i ^ 3) • d (y i))
  have hpair_dy : ∀ (p : UPair) (u : Fin 6),
      Finsupp.single u 1 + (Finsupp.single p.1.1 1 + Finsupp.single p.1.2 1) =
        Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1 →
      (y p.1.1 * y p.1.2) • d (y u) = c012 • ω u := by
    intro p u hexp
    have hc_val : MvPolynomial.eval θ
        (lamYExp (Finsupp.single u 1 + (Finsupp.single p.1.1 1 + Finsupp.single p.1.2 1))) =
        c012 := by
      have ht : isPaschTriple t012 = true := rfl
      rw [hexp]
      change MvPolynomial.eval θ
        (lamYExp (Finsupp.single t012.1.1 1 + Finsupp.single t012.1.2.1 1 +
          Finsupp.single t012.1.2.2 1)) = c012
      rw [lamYExp_triple, ht]; simp [c012]
    have haddA : ∀ (a1 a2 : A) (z : Ω[A⁄ℂ]), (a1 + a2) • z = a1 • z + a2 • z :=
      fun a1 a2 z => add_smul a1 a2 z
    have hsumA : ∀ (S : Finset (Fin 6)) (g : Fin 6 → A) (z : Ω[A⁄ℂ]),
        (∑ k ∈ S, g k) • z = ∑ k ∈ S, g k • z := fun S g z => by
      induction S using Finset.cons_induction with
      | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact zero_smul A z
      | cons a S ha ih => rw [Finset.sum_cons, Finset.sum_cons, haddA, ih]
    rw [hy11 p, haddA, IsScalarTower.smul_assoc, hσ_dy u, smul_zero, zero_add,
      hsumA, Finset.sum_eq_single u]
    · rw [hc_val, div_eq_mul_inv, mul_smul, IsScalarTower.smul_assoc,
        IsScalarTower.smul_assoc]
    · intro k _ hku; rw [IsScalarTower.smul_assoc, hy3_dy hku, smul_zero]
    · intro h; exact absurd (Finset.mem_univ u) h
  have hy012 : y 0 * y 1 * y 2 = c012 • σ := by
    have hmem : MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 -
        MvPolynomial.C c012 * MvPolynomial.X 0 ^ 4 ∈ IY θ := by
      intro g
      rw [g.as_sum, Finset.sum_mul, map_sum]
      refine Finset.sum_eq_zero fun β _ => ?_
      have hm : MvPolynomial.monomial β (MvPolynomial.coeff β g) =
          MvPolynomial.coeff β g • MvPolynomial.monomial β 1 := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hm, smul_mul_assoc, LinearMap.map_smul]
      suffices lamY θ (MvPolynomial.monomial β 1 * _) = 0 by rw [this, smul_zero]
      rw [mul_sub, map_sub,
        show MvPolynomial.monomial β 1 * (MvPolynomial.C c012 * MvPolynomial.X 0 ^ 4) =
          c012 • (MvPolynomial.monomial β 1 * MvPolynomial.X 0 ^ 4) from by
          rw [← mul_assoc, mul_comm (MvPolynomial.monomial β 1), mul_assoc,
            MvPolynomial.C_mul'],
        LinearMap.map_smul, smul_eq_mul,
        show (MvPolynomial.X (0 : Fin 6) ^ 4 : P6) =
          MvPolynomial.X 0 ^ 4 - MvPolynomial.C (θ (.t 0)) * MvPolynomial.X 0 ^ 3 from by
          simp [ht0],
        lamY_mul_w4,
        show (MvPolynomial.X (0 : Fin 6) * MvPolynomial.X 1 * MvPolynomial.X 2 : P6) =
          MvPolynomial.monomial
            (Finsupp.single t012.1.1 1 + Finsupp.single t012.1.2.1 1 +
              Finsupp.single t012.1.2.2 1) 1 from by
          simp [t012, X_eq_mon, MvPolynomial.monomial_mul],
        MvPolynomial.monomial_mul, one_mul, lamY_monomial, one_mul]
      by_cases hβ0 : β = 0
      · subst hβ0
        have ht : isPaschTriple t012 = true := rfl
        simp [lamYExp_triple, ht, c012]
      · obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hβ0
        have hpos : 0 < β j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
        have hle : β j ≤ expDeg β :=
          Finset.single_le_sum (f := fun m => β m) (fun _ _ => Nat.zero_le _) hj
        rw [lamYExp_eq_zero_of_mixed_deg_ge4
          (by rw [expDeg_add, expDeg_add, expDeg_add]; simp only [expDeg_single]; omega)
          ⟨0, 1, Fin.ne_of_val_ne (by norm_num), by simp [t012], by simp [t012]⟩, map_zero,
          MvPolynomial.eval_monomial, one_mul, Finsupp.prod,
          Finset.prod_eq_zero hj (zero_pow (by omega)), mul_zero, sub_self]
    have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [map_sub, MvPolynomial.C_mul',
      show Ideal.Quotient.mk (IY θ) (c012 • MvPolynomial.X 0 ^ 4) = c012 • σ from
        map_smul mk c012 (MvPolynomial.X 0 ^ 4)] at h0
    exact sub_eq_zero.mp h0
  have hd_σ : ∀ i : Fin 6, d σ = (4 : ℂ) • ω i := fun i => by
    have h := congrArg d (hy4 i)
    rw [d.map_smul, hd_pow (y i) 4, show 4 - 1 = 3 from rfl,
      show ((4 : ℕ) : ℂ) = 4 from by norm_num] at h
    have := congrArg ((MvPolynomial.eval θ (lamCoeff i))⁻¹ • ·) h
    rw [smul_comm ((MvPolynomial.eval θ (lamCoeff i))⁻¹) (4 : ℂ),
      ← mul_smul ((MvPolynomial.eval θ (lamCoeff i))⁻¹), inv_mul_cancel₀ (hlam i),
      one_smul] at this
    exact this.symm
  have hd_y012 : d (y 0 * y 1 * y 2) = c012 • (ω 0 + ω 1 + ω 2) := by
    rw [d.leibniz, d.leibniz, smul_add, smul_smul, smul_smul,
      show y 2 * y 0 = y 0 * y 2 from mul_comm _ _,
      show y 2 * y 1 = y 1 * y 2 from mul_comm _ _,
      hpair_dy ⟨(0, 1), Fin.mk_lt_mk.mpr (by norm_num)⟩ 2 (by abel),
      hpair_dy ⟨(0, 2), Fin.mk_lt_mk.mpr (by norm_num)⟩ 1 (by abel),
      hpair_dy ⟨(1, 2), Fin.mk_lt_mk.mpr (by norm_num)⟩ 0 (by abel)]
    simp only [smul_add]; abel
  -- Compare: c012 • (ω 0 + ω 1 + ω 2) = c012 • d σ, cancel c012 ≠ 0, sum d σ = 4 ω i over i=0,1,2.
  have hsum_eq : ω 0 + ω 1 + ω 2 = d σ := by
    have h := (hd_y012.symm.trans (congrArg d hy012)).trans (d.map_smul c012 σ)
    have := congrArg (c012⁻¹ • ·) h
    rwa [← mul_smul, ← mul_smul, inv_mul_cancel₀ hc012, one_smul, one_smul] at this
  have h34 : (3 : ℂ) • d σ = (4 : ℂ) • d σ := by
    calc
      (3 : ℂ) • d σ = d σ + d σ + d σ := by
        rw [show (3 : ℂ) = 1 + 1 + 1 from by norm_num, add_smul, add_smul, one_smul]
      _ = (4 : ℂ) • ω 0 + (4 : ℂ) • ω 1 + (4 : ℂ) • ω 2 := by
        exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (hd_σ 0) (hd_σ 1)) (hd_σ 2)
      _ = (4 : ℂ) • (ω 0 + ω 1 + ω 2) := by simp only [smul_add, add_assoc]
      _ = (4 : ℂ) • d σ := by rw [hsum_eq]
  have hdσ_zero : d σ = 0 := by
    have : ((4 : ℂ) - 3) • d σ = 0 := by rw [sub_smul]; exact sub_eq_zero.mpr h34.symm
    exact (smul_eq_zero.mp this).resolve_left (by norm_num)
  exact ⟨σ, hdσ_zero, hσ_nonconst⟩

/-- Transport nonconstant elements of `ker D` along any `ℂ`-algebra isomorphism `e : A ≃ₐ[ℂ] B`. -/
private lemma ker_D_ne_constants_of_algEquiv {A B : Type} [CommRing A] [Algebra ℂ A]
    [CommRing B] [Algebra ℂ B] (e : A ≃ₐ[ℂ] B)
    (h : ∃ σ : A, KaehlerDifferential.D ℂ A σ = 0 ∧ σ ∉ Set.range (algebraMap ℂ A)) :
    LinearMap.ker (KaehlerDifferential.D ℂ B).toLinearMap ≠
      LinearMap.range (Algebra.linearMap ℂ B) := by
  obtain ⟨σ, hdσ, hσ⟩ := h
  intro heq
  have hmem : e σ ∈ LinearMap.ker (KaehlerDifferential.D ℂ B).toLinearMap := by
    change KaehlerDifferential.D ℂ B (e.toAlgHom σ) = 0
    let _ : Algebra A B := e.toAlgHom.toRingHom.toAlgebra
    have _ : IsScalarTower ℂ A B := IsScalarTower.of_algebraMap_eq fun c => (e.commutes c).symm
    have hmap := KaehlerDifferential.map_D ℂ ℂ A B σ
    change KaehlerDifferential.map ℂ ℂ A B (KaehlerDifferential.D ℂ A σ) =
      KaehlerDifferential.D ℂ B (e.toAlgHom σ) at hmap
    rw [← hmap, hdσ, map_zero]
  rw [heq] at hmem
  obtain ⟨c, hc⟩ := hmem
  refine hσ ⟨c, e.injective ?_⟩
  rw [e.commutes]; exact hc

end MacaulayFamily

/-! ### Section 5: Grassmannian chart assembly and disproof of `OMA.S_mo_128749.main` -/

section FinalDisproof

/-- Two polynomial ideals admitting the same multiplication table `μ` on the basis `B0` coincide
whenever `mk ∘ B0` is linearly independent in `P6 ⧸ J1` and `P6 ⧸ J2`. -/
private lemma eq_of_same_border (J1 J2 : Ideal P6) (μ : Var → ℂ)
    (hli1 : LinearIndependent ℂ (fun r : BIdx => Ideal.Quotient.mk J1 (B0 r)))
    (hli2 : LinearIndependent ℂ (fun r : BIdx => Ideal.Quotient.mk J2 (B0 r)))
    (hb1 : ∀ b : NB, nbMon b - ∑ r : BIdx, MvPolynomial.C (μ (b, r)) * B0 r ∈ J1)
    (hb2 : ∀ b : NB, nbMon b - ∑ r : BIdx, MvPolynomial.C (μ (b, r)) * B0 r ∈ J2) :
    J1 = J2 := by
  have hred : ∀ f : P6, ∃ c : BIdx → ℂ,
      f - ∑ r : BIdx, MvPolynomial.C (c r) * B0 r ∈ J1 ∧
      f - ∑ r : BIdx, MvPolynomial.C (c r) * B0 r ∈ J2 := by
    have hmulX : ∀ (i : Fin 6) (c : BIdx → ℂ), ∃ c' : BIdx → ℂ,
        MvPolynomial.X i * (∑ s : BIdx, MvPolynomial.C (c s) * B0 s) -
          ∑ r : BIdx, MvPolynomial.C (c' r) * B0 r ∈ J1 ∧
        MvPolynomial.X i * (∑ s : BIdx, MvPolynomial.C (c s) * B0 s) -
          ∑ r : BIdx, MvPolynomial.C (c' r) * B0 r ∈ J2 := by
      intro i c
      refine ⟨mulMat μ i *ᵥ c, ?_⟩
      have hJ : ∀ (J : Ideal P6),
          (∀ b : NB, nbMon b - ∑ r : BIdx, MvPolynomial.C (μ (b, r)) * B0 r ∈ J) →
          MvPolynomial.X i * (∑ s : BIdx, MvPolynomial.C (c s) * B0 s) -
            ∑ r : BIdx, MvPolynomial.C ((mulMat μ i *ᵥ c) r) * B0 r ∈ J := by
        intro J hbJ
        have hsum : MvPolynomial.X i * (∑ s : BIdx, MvPolynomial.C (c s) * B0 s) -
            ∑ r : BIdx, MvPolynomial.C ((mulMat μ i *ᵥ c) r) * B0 r =
            ∑ s : BIdx, MvPolynomial.C (c s) *
              (MvPolynomial.X i * B0 s -
                ∑ r : BIdx, MvPolynomial.C (mulMat μ i r s) * B0 r) := by
          rw [Finset.mul_sum]
          have hsub_eq : (∑ s : BIdx, MvPolynomial.C (c s) *
              (MvPolynomial.X i * B0 s -
                ∑ r : BIdx, MvPolynomial.C (mulMat μ i r s) * B0 r)) =
              (∑ s : BIdx, MvPolynomial.C (c s) * (MvPolynomial.X i * B0 s)) -
              (∑ s : BIdx, ∑ r : BIdx,
                MvPolynomial.C (c s) * (MvPolynomial.C (mulMat μ i r s) * B0 r)) := by
            simp_rw [mul_sub, Finset.mul_sum]
            rw [Finset.sum_sub_distrib]
          rw [hsub_eq]
          refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun s _ => by ring) ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Matrix.mulVec, dotProduct, map_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun s _ => by rw [map_mul]; ring
        rw [hsum]
        refine Submodule.sum_mem J fun s _ => J.mul_mem_left _ ?_
        rw [mulStep_spec]
        simp only [mulMat, Matrix.of_apply, mulMatEntry]
        cases mulStep i s with
        | inl r' => simp [J.zero_mem]
        | inr b => exact hbJ b
      exact ⟨hJ J1 hb1, hJ J2 hb2⟩
    intro f
    induction f using MvPolynomial.induction_on with
    | C a =>
      have hC : (∑ r : BIdx, MvPolynomial.C (if r = .one then a else 0) * B0 r) =
          MvPolynomial.C a := by
        rw [Finset.sum_eq_single .one]
        · simp [B0, bidxExp]
        · intro r _ hr; rw [if_neg hr, map_zero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      exact ⟨fun r => if r = .one then a else 0,
        by rw [hC, sub_self]; exact J1.zero_mem,
        by rw [hC, sub_self]; exact J2.zero_mem⟩
    | add f1 f2 h1 h2 =>
      obtain ⟨c1, h1a, h1b⟩ := h1; obtain ⟨c2, h2a, h2b⟩ := h2
      refine ⟨fun r => c1 r + c2 r, ?_, ?_⟩
      · convert J1.add_mem h1a h2a using 1
        simp [map_add, add_mul, Finset.sum_add_distrib]; ring
      · convert J2.add_mem h1b h2b using 1
        simp [map_add, add_mul, Finset.sum_add_distrib]; ring
    | mul_X f1 i h1 =>
      obtain ⟨c1, h1a, h1b⟩ := h1
      obtain ⟨c', hc'a, hc'b⟩ := hmulX i c1
      refine ⟨c', ?_, ?_⟩
      · convert J1.add_mem (J1.mul_mem_left (MvPolynomial.X i) h1a) hc'a using 1; ring
      · convert J2.add_mem (J2.mul_mem_left (MvPolynomial.X i) h1b) hc'b using 1; ring
  have hmem_iff : ∀ (J : Ideal P6),
      LinearIndependent ℂ (fun r : BIdx => Ideal.Quotient.mk J (B0 r)) →
      ∀ (f : P6) (c : BIdx → ℂ), f - ∑ r : BIdx, MvPolynomial.C (c r) * B0 r ∈ J →
      (f ∈ J ↔ c = 0) := by
    intro J hli f c hfc
    refine ⟨fun hf => funext fun r => ?_, fun hc => ?_⟩
    · have hsum : (∑ q : BIdx, MvPolynomial.C (c q) * B0 q) ∈ J := by
        simpa using J.sub_mem hf hfc
      have h0 : ∑ q : BIdx, c q • Ideal.Quotient.mk J (B0 q) = 0 := by
        have hz := Ideal.Quotient.eq_zero_iff_mem.mpr hsum
        rw [map_sum] at hz; rw [← hz]
        exact Finset.sum_congr rfl fun q _ => by
          rw [MvPolynomial.C_mul']; exact (map_smul (Ideal.Quotient.mkₐ ℂ J) _ _).symm
      exact Fintype.linearIndependent_iff.mp hli c h0 r
    · subst hc; simpa using hfc
  ext f
  obtain ⟨c, hc1, hc2⟩ := hred f
  rw [hmem_iff J1 hli1 f c hc1, hmem_iff J2 hli2 f c hc2]

/-- Every monomial of degree `≥ 5` lies in `IX 0`. -/
private lemma monomial_mem_IX_zero_of_deg_ge5 {α : Fin 6 →₀ ℕ} (hα : 5 ≤ expDeg α) :
    MvPolynomial.monomial α 1 ∈ IX 0 := by
  intro g
  simp only [lamAt, substXYAt_zero]
  rw [g.as_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun β _ => ?_
  rw [show MvPolynomial.monomial β (MvPolynomial.coeff β g) =
      MvPolynomial.coeff β g • MvPolynomial.monomial β 1 from by
            rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one],
    smul_mul_assoc, LinearMap.map_smul, MvPolynomial.monomial_mul, one_mul, lamY_monomial,
    one_mul, eval_zero_lamYExp, if_neg, smul_zero]
  rintro (⟨i, hi⟩ | ⟨t, _, ht⟩)
  · have := congrArg expDeg hi; rw [expDeg_add, expDeg_single] at this; omega
  · have := congrArg expDeg ht; simp [expDeg_add, expDeg_single] at this; omega

/-- Construction of a decomposed `ℂ`-basis `v : Module.Basis (Fin 20 ⊕ Fin k) ℂ T6` extending the
20 basis monomials `B0` (in `inl`) and the 86 border monomials `nbMon` (in `inr`). -/
private lemma exists_chart_basis :
    ∃ (k : ℕ) (v : Module.Basis (Fin 20 ⊕ Fin k) ℂ T6) (embNB : NB → Fin k),
      (∀ r : BIdx, v (Sum.inl (bidxEquivFin20 r)) =
        Ideal.Quotient.mk (maxR6 ^ 20) (B0 r : R6)) ∧
      (∀ b : NB, v (Sum.inr (embNB b)) =
        Ideal.Quotient.mk (maxR6 ^ 20) (nbMon b : R6)) := by
  obtain ⟨hfd, hli_mon⟩ := monomials_lt20_basis
  let fam : BIdx ⊕ NB → T6 := fun x =>
    Ideal.Quotient.mk (maxR6 ^ 20)
      ((MvPolynomial.monomial (Sum.elim bidxExp nbExp x) (1 : ℂ) : P6) : R6)
  have hli : LinearIndependent ℂ fam := hli_mon _ sumExp_injective sumExp_deg_lt20
  have hli_set : LinearIndepOn ℂ id (Set.range fam) := hli.linearIndepOn_id
  let extSet : Set T6 := hli_set.extend (Set.subset_univ _)
  let basExt : Module.Basis extSet ℂ T6 := Module.Basis.extend hli_set
  have hsub : Set.range fam ⊆ extSet := hli_set.subset_extend (Set.subset_univ _)
  let _ : Fintype extSet := FiniteDimensional.fintypeBasisIndex basExt
  let _ : DecidableEq extSet := Classical.decEq extSet
  let embAll : BIdx ⊕ NB → extSet := fun x => ⟨fam x, hsub ⟨x, rfl⟩⟩
  have hemb_inj : Function.Injective embAll := fun x y h =>
    hli.injective (congrArg Subtype.val h)
  let inlSet : Finset extSet := Finset.univ.image (fun r : BIdx => embAll (Sum.inl r))
  let complType : Type := { z : extSet // z ∉ inlSet }
  let k : ℕ := Fintype.card complType
  let eCompl : complType ≃ Fin k := Fintype.equivFin complType
  have hnot_inl : ∀ b : NB, embAll (Sum.inr b) ∉ inlSet := by
    intro b hmem
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hmem
    cases hemb_inj hr
  let eIdx : Fin 20 ⊕ Fin k ≃ extSet :=
    { toFun
        | Sum.inl j => embAll (Sum.inl (bidxEquivFin20.symm j))
        | Sum.inr i => (eCompl.symm i).1
      invFun z :=
        if hz : z ∈ inlSet then
          Sum.inl (bidxEquivFin20 (Classical.choose (Finset.mem_image.mp hz)))
        else Sum.inr (eCompl ⟨z, hz⟩)
      left_inv := by
        rintro (j | i)
        · have hz : embAll (Sum.inl (bidxEquivFin20.symm j)) ∈ inlSet :=
            Finset.mem_image.mpr ⟨bidxEquivFin20.symm j, Finset.mem_univ _, rfl⟩
          simp only [dif_pos hz, Sum.inl.injEq]
          have hspec := (Classical.choose_spec (Finset.mem_image.mp hz)).2
          have heq : Classical.choose (Finset.mem_image.mp hz) = bidxEquivFin20.symm j := by
            exact Sum.inl.inj (hemb_inj hspec)
          rw [heq, Equiv.apply_symm_apply]
        · have hz : (eCompl.symm i).1 ∉ inlSet := (eCompl.symm i).2
          simp [dif_neg hz]
      right_inv := fun z => by
        by_cases hz : z ∈ inlSet
        · simp only [dif_pos hz, Equiv.symm_apply_apply]
          exact (Classical.choose_spec (Finset.mem_image.mp hz)).2
        · simp [dif_neg hz] }
  let v : Module.Basis (Fin 20 ⊕ Fin k) ℂ T6 := basExt.reindex eIdx.symm
  let embNB : NB → Fin k := fun b => eCompl ⟨embAll (Sum.inr b), hnot_inl b⟩
  refine ⟨k, v, embNB, fun r => ?_, fun b => ?_⟩
  · have he1 : eIdx (Sum.inl (bidxEquivFin20 r)) = embAll (Sum.inl r) :=
      congrArg (fun x => embAll (Sum.inl x)) (Equiv.symm_apply_apply bidxEquivFin20 r)
    have hv1 : v (Sum.inl (bidxEquivFin20 r)) = basExt (eIdx (Sum.inl (bidxEquivFin20 r))) :=
      Module.Basis.reindex_apply basExt eIdx.symm _
    rw [hv1, he1]
    exact Module.Basis.extend_apply_self hli_set (embAll (Sum.inl r))
  · have he2 : eIdx (Sum.inr (embNB b)) = embAll (Sum.inr b) :=
      congrArg Subtype.val (Equiv.symm_apply_apply eCompl ⟨embAll (Sum.inr b), hnot_inl b⟩)
    have hv2 : v (Sum.inr (embNB b)) = basExt (eIdx (Sum.inr (embNB b))) :=
      Module.Basis.reindex_apply basExt eIdx.symm _
    rw [hv2, he2]
    exact Module.Basis.extend_apply_self hli_set (embAll (Sum.inr b))

/-- Disproof of Mohan Kumar's question: for `(e, n) = (6, 20)`, the Pasch octahedron Artin local
ring `I₀` admits a nonempty Zariski-open neighborhood in `PunctualHilb 6 20` on which `ker(d)` is
strictly larger than the constants `ℂ`. -/
theorem not_dense_6_20 : ¬ Dense (ConstantDerivationKernelLocus 6 20) := by
  -- Step 1: Obtain the principal Zariski-open `p₀` on the multiplication-table space `ℂ^Var`.
  have hΦ0 : (fun v : Var => MvPolynomial.eval 0 (NumPoly v) / MvPolynomial.eval 0 Δpoly) = μ0 :=
    Φat_zero
  obtain ⟨p₀, hp₀_ne, hp₀_surj⟩ := exists_zariskiOpen_image_of_jacobian
    NumPoly Δpoly 0 eval_zero_Δpoly Ψ
    (fun θ hθ => (IX_basis_and_border hθ).2.2.2)
    πVar
    (fun w hw hπ => pasch_tangent_injective w (by rwa [hΦ0] at hw) hπ)
    family_jacobian_det_ne_zero
  rw [hΦ0] at hp₀_ne
  -- Step 2: Pull `p₀` back to a standard affine Grassmannian chart of `PunctualHilb 6 20`.
  obtain ⟨k, v, embNB, hv_inl, hv_inr⟩ := exists_chart_basis
  let pChart : MvPolynomial (Fin k × Fin 20) ℂ :=
    MvPolynomial.rename (fun br : Var => (embNB br.1, bidxEquivFin20 br.2)) p₀
  let mkT : R6 →+* T6 := Ideal.Quotient.mk (maxR6 ^ 20)
  let U : Set (PunctualHilb 6 20) :=
    { I : PunctualHilb 6 20 |
      ∃ C : Fin k × Fin 20 → ℂ,
        (Ideal.map mkT I.1).restrictScalars ℂ = grassmannChartSubspace v C ∧
        MvPolynomial.eval C pChart ≠ 0 }
  have hU_open : IsOpen U :=
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨k, v, pChart, rfl⟩
  -- Step 3: Show `I₀ ∈ U`, so `U` is nonempty.
  obtain ⟨I0_raw, hI0_le, hI0_comap⟩ := exists_powerSeriesIdeal_of_polyIdeal (IX 0)
    (fun α hα => monomial_mem_IX_zero_of_deg_ge5 (by omega))
  obtain ⟨hli0, hspan0, _, _⟩ := IX_basis_and_border eval_zero_Δpoly
  let bas0 : Module.Basis BIdx ℂ (P6 ⧸ IX 0) := Module.Basis.mk hli0 (le_of_eq hspan0.symm)
  have _ : FiniteDimensional ℂ (P6 ⧸ IX 0) := Module.Finite.of_basis bas0
  let e0 : (P6 ⧸ IX 0) ≃ₐ[ℂ] (R6 ⧸ I0_raw) :=
    (Ideal.quotientEquivAlgOfEq ℂ hI0_comap.symm).trans
      (quotPowerSeriesAlgEquiv I0_raw hI0_le)
  have _ : FiniteDimensional ℂ (R6 ⧸ I0_raw) := Module.Finite.equiv e0.toLinearEquiv
  have hfin0 : Module.finrank ℂ (R6 ⧸ I0_raw) = 20 := by
    rw [← e0.toLinearEquiv.finrank_eq, Module.finrank_eq_card_basis bas0,
      Fintype.card_congr bidxEquivFin20, Fintype.card_fin]
  let I0 : PunctualHilb 6 20 := ⟨I0_raw, length_R6_eq_of_finrank I0_raw hfin0⟩
  have hI0_mem : I0 ∈ U := by
    -- Factor mkQ : T6 →ₗ[ℂ] R6 ⧸ I0_raw and check basR0 j = mkQ (v (inl j)) is a ℂ-basis.
    let proj0 : T6 →ₗ[ℂ] R6 ⧸ I0_raw :=
      { toFun := Ideal.Quotient.factor hI0_le
        map_add' := map_add _
        map_smul' := fun c q => by
          obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
          change Ideal.Quotient.mk I0_raw (c • f) = c • Ideal.Quotient.mk I0_raw f
          exact map_smul (Ideal.Quotient.mkₐ ℂ I0_raw) c f }
    let basR0 : Module.Basis (Fin 20) ℂ (R6 ⧸ I0_raw) :=
      (bas0.map e0.toLinearEquiv).reindex bidxEquivFin20
    have hbasR0 : ∀ j : Fin 20, basR0 j = proj0 (v (Sum.inl j)) := fun j => by
      obtain ⟨r, rfl⟩ := bidxEquivFin20.surjective j
      rw [hv_inl]
      simp only [basR0, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
        Module.Basis.map_apply, AlgEquiv.toLinearEquiv_apply, bas0, Module.Basis.mk_apply]
      rfl
    let C0 : Fin k × Fin 20 → ℂ := fun ij => (basR0.repr (proj0 (v (Sum.inr ij.1)))) ij.2
    have hker_proj : LinearMap.ker proj0 = (Ideal.map mkT I0_raw).restrictScalars ℂ := by
      ext q
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
      change Ideal.Quotient.mk I0_raw f = 0 ↔ mkT f ∈ Ideal.map mkT I0_raw
      rw [Ideal.Quotient.eq_zero_iff_mem]
      refine ⟨fun hf => Ideal.mem_map_of_mem mkT hf, fun hmem => ?_⟩
      obtain ⟨g, hg, hgf⟩ := (Ideal.mem_map_iff_of_surjective mkT
        Ideal.Quotient.mk_surjective).mp hmem
      have hdiff : f - g ∈ maxR6 ^ 20 := Ideal.Quotient.eq.mp hgf.symm
      simpa using I0_raw.add_mem (hI0_le hdiff) hg
    have hchart : (Ideal.map mkT I0_raw).restrictScalars ℂ = grassmannChartSubspace v C0 := by
      rw [← hker_proj]
      apply le_antisymm
      · intro q hq
        have hsum := (v.sum_repr q).symm
        rw [Fintype.sum_sum_type] at hsum
        have heq : q =
            (∑ i : Fin k, (v.repr q (Sum.inr i)) •
              (v (Sum.inr i) - ∑ j : Fin 20, C0 (i, j) • v (Sum.inl j))) +
            ∑ j : Fin 20, (v.repr q (Sum.inl j) +
              ∑ i : Fin k, v.repr q (Sum.inr i) * C0 (i, j)) • v (Sum.inl j) := by
          conv_lhs => rw [hsum]
          simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul, add_smul,
            Finset.sum_add_distrib]
          have hcomm_sum :
              (∑ i : Fin k, ∑ j : Fin 20,
                (v.repr q (Sum.inr i) * C0 (i, j)) • v (Sum.inl j)) =
              (∑ j : Fin 20, (∑ i : Fin k,
                v.repr q (Sum.inr i) * C0 (i, j)) • v (Sum.inl j)) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => (Finset.sum_smul).symm
          rw [hcomm_sum]
          abel
        have hgen_ker : ∀ i : Fin k,
            proj0 (v (Sum.inr i) - ∑ j : Fin 20, C0 (i, j) • v (Sum.inl j)) = 0 := fun i => by
          rw [map_sub, map_sum, sub_eq_zero]
          simp_rw [map_smul, ← hbasR0, C0]
          exact (basR0.sum_repr _).symm
        have hproj := congrArg proj0 heq
        rw [show proj0 q = 0 from hq, map_add, map_sum] at hproj
        simp_rw [map_smul, hgen_ker, smul_zero, Finset.sum_const_zero, zero_add,
          map_sum, map_smul, ← hbasR0] at hproj
        have hcoeff0 : ∀ j : Fin 20,
            v.repr q (Sum.inl j) + ∑ i : Fin k, v.repr q (Sum.inr i) * C0 (i, j) = 0 :=
          fun j => Fintype.linearIndependent_iff.mp basR0.linearIndependent _ hproj.symm j
        rw [heq]
        simp only [hcoeff0, zero_smul, Finset.sum_const_zero, add_zero]
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · rw [grassmannChartSubspace, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        change proj0 (v (Sum.inr i) - ∑ j : Fin 20, C0 (i, j) • v (Sum.inl j)) = 0
        rw [map_sub, map_sum, sub_eq_zero]
        simp_rw [map_smul, ← hbasR0, C0]
        exact (basR0.sum_repr _).symm
    have hC0_μ0 : ∀ br : Var, C0 (embNB br.1, bidxEquivFin20 br.2) = μ0 br := by
      rintro ⟨b, r⟩
      have h0 : Ideal.Quotient.mk I0_raw (nbMon b : R6) =
          ∑ q : BIdx, μ0 (b, q) • Ideal.Quotient.mk I0_raw (B0 q : R6) := by
        have hmem : (g0 b : R6) ∈ I0_raw := by
          change g0 b ∈ Ideal.comap (MvPolynomial.coeToMvPowerSeries.ringHom (R := ℂ)) I0_raw
          rw [hI0_comap]; exact g0_mem_IX_zero b
        have hz := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
        simp only [g0, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sub, map_sum,
          sub_eq_zero] at hz
        change Ideal.Quotient.mk I0_raw (MvPolynomial.coeToMvPowerSeries.ringHom (nbMon b)) = _
        rw [hz]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [MvPolynomial.C_mul']
        change Ideal.Quotient.mk I0_raw ((μ0 (b, q) • B0 q : P6) : R6) = _
        have hcoe_sm : ((μ0 (b, q) • B0 q : P6) : R6) = μ0 (b, q) • (B0 q : R6) := by
          rw [← MvPolynomial.C_mul', MvPolynomial.coe_mul, MvPolynomial.coe_C,
            Algebra.smul_def]; rfl
        rw [hcoe_sm]
        exact map_smul (Ideal.Quotient.mkₐ ℂ I0_raw) _ _
      have hproj_nb : proj0 (v (Sum.inr (embNB b))) =
          ∑ j : Fin 20, μ0 (b, bidxEquivFin20.symm j) • basR0 j := by
        rw [hv_inr]
        change Ideal.Quotient.mk I0_raw (nbMon b : R6) = _
        rw [h0, ← Equiv.sum_comp bidxEquivFin20.symm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hbasR0, ← Equiv.apply_symm_apply bidxEquivFin20 j, hv_inl, Equiv.symm_apply_apply]
        rfl
      simp only [C0, hproj_nb, map_sum, map_smul, Module.Basis.repr_self, Finsupp.smul_single,
        smul_eq_mul, mul_one, Finsupp.finsetSum_apply, Finsupp.single_apply]
      rw [Finset.sum_eq_single (bidxEquivFin20 r)]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    refine ⟨C0, hchart, ?_⟩
    rw [MvPolynomial.eval_rename]
    have hfn : (C0 ∘ fun br : Var => (embNB br.1, bidxEquivFin20 br.2)) = μ0 :=
      funext hC0_μ0
    rwa [hfn]
  -- Step 4: Every `I ∈ U` lies outside `ConstantDerivationKernelLocus 6 20`.
  have hU_disj : ∀ I : PunctualHilb 6 20, I ∈ U → I ∉ ConstantDerivationKernelLocus 6 20 := by
    rintro I ⟨C, hchart, hpC⟩
    obtain ⟨hI_le, hI_fd, hI_fin⟩ := punctualHilb_spec I
    let μ : Var → ℂ := fun br => C (embNB br.1, bidxEquivFin20 br.2)
    have hμ_p₀ : MvPolynomial.eval μ p₀ ≠ 0 := by
      rwa [MvPolynomial.eval_rename] at hpC
    let J : Ideal P6 :=
      Ideal.comap (MvPolynomial.coeToMvPowerSeries.ringHom (R := ℂ) (σ := Fin 6)) I.1
    have hmem_I_of_chart : ∀ i : Fin k,
        v (Sum.inr i) - ∑ j : Fin 20, C (i, j) • v (Sum.inl j) ∈
          (Ideal.map mkT I.1).restrictScalars ℂ := fun i => by
      rw [hchart]; exact Submodule.subset_span ⟨i, rfl⟩
    have hborder_J : ∀ b : NB, nbMon b - ∑ r : BIdx, MvPolynomial.C (μ (b, r)) * B0 r ∈ J := by
      intro b
      have hch := hmem_I_of_chart (embNB b)
      rw [hv_inr, ← Equiv.sum_comp bidxEquivFin20] at hch
      simp_rw [hv_inl] at hch
      have hmk : mkT ((nbMon b - ∑ r : BIdx, MvPolynomial.C (μ (b, r)) * B0 r : P6) : R6) ∈
          Ideal.map mkT I.1 := by
        have hcoe : mkT ((nbMon b - ∑ r : BIdx, MvPolynomial.C (μ (b, r)) * B0 r : P6) : R6) =
            mkT (nbMon b : R6) - ∑ r : BIdx, μ (b, r) • mkT (B0 r : R6) := by
          simp only [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sub, map_sum]
          refine congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun r _ => ?_)
          rw [MvPolynomial.C_mul', MvPolynomial.coeToMvPowerSeries.ringHom_apply]
          have hcoe_sm : ((μ (b, r) • B0 r : P6) : R6) = μ (b, r) • (B0 r : R6) := by
            rw [← MvPolynomial.C_mul', MvPolynomial.coe_mul, MvPolynomial.coe_C,
              Algebra.smul_def]; rfl
          rw [hcoe_sm]
          exact map_smul (Ideal.Quotient.mkₐ ℂ (maxR6 ^ 20)) _ _
        rwa [hcoe]
      obtain ⟨g, hg, hgf⟩ := (Ideal.mem_map_iff_of_surjective mkT
        Ideal.Quotient.mk_surjective).mp hmk
      have hdiff : ((nbMon b - ∑ r, MvPolynomial.C (μ (b, r)) * B0 r : P6) : R6) - g ∈
          maxR6 ^ 20 := Ideal.Quotient.eq.mp hgf.symm
      have hadd := I.1.add_mem (hI_le hdiff) hg
      rw [sub_add_cancel] at hadd
      exact hadd
    have hspan_J : Submodule.span ℂ
        (Set.range fun r : BIdx => Ideal.Quotient.mk J (B0 r)) = ⊤ :=
      span_B0_eq_top_of_border J fun b => by
        have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hborder_J b)
        rw [map_sub, sub_eq_zero, map_sum] at h0
        rw [h0]
        exact Submodule.sum_mem _ fun r _ => by
          rw [MvPolynomial.C_mul', show Ideal.Quotient.mk J (μ (b, r) • B0 r) =
            μ (b, r) • Ideal.Quotient.mk J (B0 r) from
            map_smul (Ideal.Quotient.mkₐ ℂ J) _ _]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    let eJR : (P6 ⧸ J) ≃ₐ[ℂ] (R6 ⧸ I.1) :=
      quotPowerSeriesAlgEquiv I.1 hI_le
    have _ : FiniteDimensional ℂ (P6 ⧸ J) := Module.Finite.equiv eJR.symm.toLinearEquiv
    have hfin_J : Module.finrank ℂ (P6 ⧸ J) = Fintype.card BIdx := by
      rw [eJR.toLinearEquiv.finrank_eq, hI_fin, Fintype.card_congr bidxEquivFin20,
        Fintype.card_fin]
    have hli_J : LinearIndependent ℂ (fun r : BIdx => Ideal.Quotient.mk J (B0 r)) :=
      linearIndependent_of_top_le_span_of_card_eq_finrank (le_of_eq hspan_J.symm) hfin_J.symm
    let basJ : Module.Basis BIdx ℂ (P6 ⧸ J) := Module.Basis.mk hli_J (le_of_eq hspan_J.symm)
    -- Commutativity of X_i and X_j on P6 ⧸ J gives eval μ (Ψ e) = 0.
    have hstep_J : ∀ (i : Fin 6) (s : BIdx),
        Ideal.Quotient.mk J (MvPolynomial.X i) * basJ s =
          ∑ r : BIdx, mulMat μ i r s • basJ r := by
      intro i s
      have hbs : ∀ r : BIdx, basJ r = Ideal.Quotient.mk J (B0 r) :=
        fun r => Module.Basis.mk_apply hli_J (le_of_eq hspan_J.symm) r
      rw [hbs s]
      rw [← map_mul, mulStep_spec]
      simp only [mulMat, Matrix.of_apply, mulMatEntry]
      cases mulStep i s with
      | inl r' => simp [basJ]
      | inr b =>
        dsimp only; rw [Sum.elim_inr]
        have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hborder_J b)
        rw [map_sub, sub_eq_zero, map_sum] at h0
        rw [h0]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [MvPolynomial.C_mul', hbs r]
        exact map_smul (Ideal.Quotient.mkₐ ℂ J) (μ (b, r)) (B0 r)
    have hμ_Ψ : ∀ e : Eqs, MvPolynomial.eval μ (Ψ e) = 0 := by
      rintro ⟨i, j, r, s⟩
      rw [eval_Ψ, Matrix.sub_apply, sub_eq_zero]
      have hprod : ∀ a b : Fin 6,
          Ideal.Quotient.mk J (MvPolynomial.X a) *
            (Ideal.Quotient.mk J (MvPolynomial.X b) * basJ s) =
          ∑ q : BIdx, (mulMat μ a * mulMat μ b) q s • basJ q := fun a b => by
        rw [hstep_J b s, Finset.mul_sum]
        simp_rw [mul_smul_comm, hstep_J a, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← Finset.sum_smul, Matrix.mul_apply]
        congr 1; exact Finset.sum_congr rfl fun m _ => mul_comm _ _
      have hcomm : Ideal.Quotient.mk J (MvPolynomial.X i) *
          (Ideal.Quotient.mk J (MvPolynomial.X j) * basJ s) =
          Ideal.Quotient.mk J (MvPolynomial.X j) *
          (Ideal.Quotient.mk J (MvPolynomial.X i) * basJ s) := by ring
      rw [hprod i j, hprod j i] at hcomm
      have := congrArg (fun x => basJ.repr x r) hcomm
      simpa [map_sum, LinearMap.map_smul, Module.Basis.repr_self, Finsupp.single_apply] using this
    -- Apply local surjectivity: μ = Φat θ for some θ with eval θ Δpoly ≠ 0.
    obtain ⟨θ, hθ, hμ_eq⟩ := hp₀_surj μ hμ_Ψ hμ_p₀
    obtain ⟨hliθ, _, hborderθ, _⟩ := IX_basis_and_border hθ
    have hJ_eq : J = IX θ := eq_of_same_border J (IX θ) (Φat θ) hli_J hliθ
      (by simpa [show μ = Φat θ from funext hμ_eq] using hborder_J) hborderθ
    -- Nilpotency collapse gives t(θ) = 0.
    have hnil : ∀ r : Fin 6, MvPolynomial.X r ^ 20 ∈ IX θ := fun r => by
      rw [← hJ_eq]
      refine hI_le ?_
      rw [map_pow]
      have hx : MvPolynomial.coeToMvPowerSeries.ringHom (MvPolynomial.X r : P6) =
          (MvPowerSeries.X r : R6) := MvPolynomial.coe_X r
      rw [hx]
      exact Ideal.pow_mem_pow ((mem_maxR6_iff _).mpr (MvPowerSeries.constantCoeff_X r)) 20
    obtain ⟨_, ht0⟩ := nilpotency_collapse hθ hnil
    have hE : (Epoly.map (MvPolynomial.eval θ)).det ≠ 0 := by
      have hex := right_ne_zero_of_mul (by rwa [Δpoly, map_mul] at hθ)
      exact fun h0 => hex (by simp [extraPoly, RingHom.map_det, h0])
    let eTot : (P6 ⧸ IY θ) ≃ₐ[ℂ] (R6 ⧸ I.1) :=
      (quotIXEquivIY hE).symm.trans ((Ideal.quotientEquivAlgOfEq ℂ hJ_eq.symm).trans eJR)
    exact ker_D_ne_constants_of_algEquiv eTot (kaehler_obstruction_IY hθ ht0)
  -- Conclude ¬ Dense (ConstantDerivationKernelLocus 6 20).
  intro hdense
  obtain ⟨I, hIU, hIG⟩ := hdense.inter_open_nonempty U hU_open ⟨I0, hI0_mem⟩
  exact hU_disj I hIU hIG

end FinalDisproof

end Mo128749Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_128749.main) := by
  intro h
  exact Mo128749Disproof.not_dense_6_20 (h 6 20 (by omega))
