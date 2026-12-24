import OMAStatements.S_mo_50747

open OMA.S_mo_50747 Polynomial
open scoped LaurentPolynomial PowerSeries

namespace OMA.P_mo_50747

variable {R : Type*} [CommRing R]

@[local simp] lemma chart_X (w : Rˣ) (n : ℕ) : chart w n X = C (w : R) * X ^ n := by
  simp [chart]

@[local simp] lemma chart_C (w : Rˣ) (n : ℕ) (r : R) : chart w n (C r) = C r := by
  simp [chart]

@[local simp] lemma alg_C (e : R[X] →ₐ[R] R[X]) (r : R) : e (C r) = C r := by
  simpa only [Polynomial.algebraMap_eq] using e.commutes r

@[local simp] lemma equiv_C (e : R[X] ≃ₐ[R] R[X]) (r : R) : e (C r) = C r :=
  alg_C e.toAlgHom r

noncomputable def tUnit (R : Type*) [CommRing R] (i : ℤ) : R[T;T⁻¹]ˣ :=
  ⟨LaurentPolynomial.T i, LaurentPolynomial.T (-i),
    by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero],
    by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]⟩

lemma glue (w : Rˣ) (n : ℕ) : Glues (chart w n) (chart w⁻¹ n) := by
  let u := Units.map LaurentPolynomial.C.toMonoidHom w * tUnit R n
  refine ⟨LaurentPolynomial.eval₂ LaurentPolynomial.C u, ?_, ?_⟩ <;>
    apply Polynomial.ringHom_ext
  · intro r
    simp
  · simp [u, tUnit, toLaurent_X_pow]
  · intro r
    change LaurentPolynomial.eval₂ LaurentPolynomial.C u
      (LaurentPolynomial.invert (toLaurent (C r))) = _
    simp [atInfinity]
  · change LaurentPolynomial.eval₂ LaurentPolynomial.C u
      (LaurentPolynomial.invert (toLaurent X)) =
      LaurentPolynomial.invert (toLaurent (chart w⁻¹ n X))
    simp only [toLaurent_X, LaurentPolynomial.invert_T, LaurentPolynomial.eval₂_T,
      zpow_neg, zpow_one, chart_X, map_mul, toLaurent_C, toLaurent_X_pow,
      LaurentPolynomial.invert_C]
    change LaurentPolynomial.T (-(n : ℤ)) * LaurentPolynomial.C (↑w⁻¹ : R) =
      LaurentPolynomial.C (↑w⁻¹ : R) * LaurentPolynomial.T (-(n : ℤ))
    exact mul_comm _ _

noncomputable def scale (s : Rˣ) : R[X] ≃ₐ[R] R[X] :=
  AlgEquiv.ofAlgHom (chart s 1) (chart s⁻¹ 1)
    (Polynomial.algHom_ext (by
      simp only [AlgHom.comp_apply, chart_X, pow_one, map_mul, alg_C, AlgHom.id_apply]
      rw [← mul_assoc, ← C_mul, Units.inv_mul, C_1, one_mul]))
    (Polynomial.algHom_ext (by
      simp only [AlgHom.comp_apply, chart_X, pow_one, map_mul, alg_C, AlgHom.id_apply]
      rw [← mul_assoc, ← C_mul, Units.mul_inv, C_1, one_mul]))

@[local simp] lemma scale_X (s : Rˣ) : scale s X = C (s : R) * X := by
  change chart s 1 X = _
  simp

lemma scale_cover (w z s : Rˣ) (h : z * s ^ 2 = w) :
    Glues (scale s).toAlgHom (scale s⁻¹).toAlgHom ∧
    (scale s).toAlgHom.comp (chart z 2) = chart w 2 ∧
    (scale s⁻¹).toAlgHom.comp (chart z⁻¹ 2) = chart w⁻¹ 2 := by
  refine ⟨glue s 1, ?_, ?_⟩
  · apply Polynomial.algHom_ext
    have hc := congrArg (fun a : Rˣ => C (a : R)) h
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, C_mul, map_pow] at hc
    simpa [AlgHom.comp_apply, mul_pow, ← mul_assoc] using
      congrArg (fun a : R[X] => a * X ^ 2) hc
  · apply Polynomial.algHom_ext
    have hi : z⁻¹ * (s⁻¹)^2 = w⁻¹ := by simpa only [mul_inv_rev, inv_pow, mul_comm] using congrArg Inv.inv h
    have hc := congrArg (fun a : Rˣ => C (a : R)) hi
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, C_mul, map_pow] at hc
    simpa [AlgHom.comp_apply, mul_pow, ← mul_assoc] using
      congrArg (fun a : R[X] => a * X ^ 2) hc

lemma over_X (e : R[X] →ₐ[R] R[X]) (w z : Rˣ) (h : e.comp (chart z 2) = chart w 2) :
    C (z : R) * (e X)^2 = C (w : R) * X^2 := by
  simpa [AlgHom.comp_apply] using DFunLike.congr_fun h X

lemma iso_test [IsDomain R] (w z : Rˣ) : CoverIso w z ↔ ∃ s : Rˣ, z * s ^ 2 = w := by
  constructor
  · rintro ⟨e, _, _, he, _⟩
    have h := over_X e.toAlgHom w z he
    have h0 := congrArg (evalRingHom (0 : R)) h
    simp at h0
    have hz : (z : R) ≠ 0 := Units.ne_zero z
    have hp : (e X).coeff 0 = 0 := by
      simpa [coeff_zero_eq_eval_zero, hz] using h0
    obtain ⟨p, hp⟩ := X_dvd_iff.mpr hp
    change e X = X * p at hp
    simp only [AlgEquiv.coe_toAlgHom, hp, mul_pow] at h
    have hc : C (z : R) * p^2 = C (w : R) := by
      apply mul_right_cancel₀ (pow_ne_zero 2 (X_ne_zero : (X : R[X]) ≠ 0))
      convert h using 1 <;> ring
    have hr : (z : R) * p.eval 0 ^ 2 = w := by
      simpa using congrArg (evalRingHom (0 : R)) hc
    have hu : IsUnit (p.eval 0) := by
      have : IsUnit ((z : R) * (p.eval 0 * p.eval 0)) := by rw [← pow_two, hr]; exact w.isUnit
      exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_right this)
    obtain ⟨b, hb⟩ := hu
    exact ⟨b, Units.ext (by simpa [hb] using hr)⟩
  · rintro ⟨s, hs⟩
    exact ⟨scale s, scale s⁻¹, scale_cover w z s hs⟩

lemma unique_inf (f g h j : R[X] →ₐ[R] R[X]) (hf : f X = g X)
    (hh : Glues f h) (hj : Glues g j) : h X = j X := by
  obtain ⟨a, ha, ha'⟩ := hh
  obtain ⟨b, hb, hb'⟩ := hj
  have he : a (LaurentPolynomial.T 1) = b (LaurentPolynomial.T 1) := by
    have haX : a (toLaurent X) = toLaurent (f X) := RingHom.congr_fun ha X
    have hbX : b (toLaurent X) = toLaurent (g X) := RingHom.congr_fun hb X
    rw [toLaurent_X] at haX hbX
    exact haX.trans ((congrArg toLaurent hf).trans hbX.symm)
  have hm : (LaurentPolynomial.T 1 : R[T;T⁻¹]) * LaurentPolynomial.T (-1) = 1 :=
    (tUnit R 1).val_inv
  have he' : a (LaurentPolynomial.T (-1)) = b (LaurentPolynomial.T (-1)) := by
    apply ((LaurentPolynomial.isUnit_T 1).map a).mul_left_cancel
    calc
      a (LaurentPolynomial.T 1) * a (LaurentPolynomial.T (-1)) = 1 := by
        rw [← map_mul, hm, map_one]
      1 = a (LaurentPolynomial.T 1) * b (LaurentPolynomial.T (-1)) := by
        rw [he, ← map_mul, hm, map_one]
  apply toLaurent_injective
  apply LaurentPolynomial.invert.injective
  have haX : a (LaurentPolynomial.T (-1)) = LaurentPolynomial.invert (toLaurent (h X)) := by
    simpa [atInfinity] using RingHom.congr_fun ha' X
  have hbX : b (LaurentPolynomial.T (-1)) = LaurentPolynomial.invert (toLaurent (j X)) := by
    simpa [atInfinity] using RingHom.congr_fun hb' X
  exact haX.symm.trans (he'.trans hbX)

lemma deck_test [IsDomain R] (w : Rˣ) (e f : R[X] ≃ₐ[R] R[X]) :
    Deck w e f ↔ (e X = X ∧ f X = X) ∨ (e X = -X ∧ f X = -X) := by
  have models (s : Rˣ) (hs : s^2 = 1) : Deck w (scale s) (scale s⁻¹) :=
    scale_cover w w s (by rw [hs, mul_one])
  have pos := models 1 (by simp)
  have neg := models (-1) (by simp)
  constructor
  · intro h
    have hsq := (w.isUnit.map C).mul_left_cancel (over_X e.toAlgHom w w h.2.1)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he | he
    · exact Or.inl ⟨he, (unique_inf _ _ _ _ (by simpa) h.1 pos.1).trans (by simp)⟩
    · exact Or.inr ⟨he, (unique_inf _ _ _ _ (by simpa) h.1 neg.1).trans (by simp)⟩
  · rintro (⟨he, hf⟩ | ⟨he, hf⟩)
    · have h1 : e = scale 1 := AlgEquiv.coe_toAlgHom_injective (Polynomial.algHom_ext (by simpa))
      have h2 : f = scale (1 : Rˣ)⁻¹ := AlgEquiv.coe_toAlgHom_injective (Polynomial.algHom_ext (by simpa))
      simpa [h1, h2] using pos
    · have h1 : e = scale (-1) := AlgEquiv.coe_toAlgHom_injective (Polynomial.algHom_ext (by simpa))
      have h2 : f = scale (-1 : Rˣ)⁻¹ := AlgEquiv.coe_toAlgHom_injective (Polynomial.algHom_ext (by simpa))
      simpa [h1, h2] using neg

lemma presents (w : Rˣ) : PresentsChart w := by
  let l : R[X] ≃+* ULift.{0} R[X] := ULift.ringEquiv.symm
  let A : Algebra R[X] (ULift.{0} R[X]) := (l.toRingHom.comp (chart w 2).toRingHom).toAlgebra
  letI := A
  letI : SMul R[X] (ULift.{0} R[X]) := A.toSMul
  have ha (p : R[X]) : algebraMap R[X] (ULift.{0} R[X]) p = l (chart w 2 p) := rfl
  have hrel : l X * l X = (C (↑w⁻¹ : R) * X) • (1 : ULift.{0} R[X]) + (0 : R[X]) • l X := by
    rw [Algebra.smul_def, Algebra.smul_def, ha, ha, map_zero, map_zero, zero_mul, add_zero,
      mul_one]
    rw [← map_mul]
    congr 1
    simp [← mul_assoc, ← C_mul, pow_two]
  let G : QuadraticChart w →ₐ[R[X]] ULift.{0} R[X] :=
    (QuadraticAlgebra.lift (R := R[X]) (a := C (↑w⁻¹ : R) * X) (b := 0)) ⟨l X, hrel⟩
  let g := l.symm.toRingHom.comp G.toRingHom
  let f : R[X] →ₐ[R] QuadraticChart w := aeval QuadraticAlgebra.omega
  have hf : f X = QuadraticAlgebra.omega := aeval_X _
  have hg : g QuadraticAlgebra.omega = X := by simp [g, G, Algebra.smul_def, ha]
  have hgbase (p : R[X]) : g (algebraMap R[X] (QuadraticChart w) p) = chart w 2 p := by
    change l.symm (G (algebraMap R[X] (QuadraticChart w) p)) = _
    rw [G.commutes, ha, l.symm_apply_apply]
  have hC (r : R) : f (C r) = algebraMap R[X] (QuadraticChart w) (C r) := by
    exact f.commutes r
  have hbase : f.toRingHom.comp (chart w 2).toRingHom = algebraMap R[X] (QuadraticChart w) := by
    apply Polynomial.ringHom_ext
    · intro r
      change f (chart w 2 (C r)) = _
      rw [chart_C, hC]
    · change f (chart w 2 X) = _
      rw [chart_X, map_mul, hC, map_pow, hf, pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
      simp [← map_mul, ← mul_assoc, ← C_mul]
  have hl : Function.LeftInverse f g := by
    intro q
    have h (p : R[X]) : f (chart w 2 p) = algebraMap _ _ p := RingHom.congr_fun hbase p
    have hq : g q = chart w 2 q.re + chart w 2 q.im * X := by
      conv_lhs => rw [show q = _ from QuadraticAlgebra.mk_eq_add_smul_omega q.re q.im]
      simp only [Algebra.smul_def, mul_one, map_add, map_mul, hgbase, hg]

    change f (g q) = q
    rw [hq]
    simp only [map_add, map_mul, h, hf]
    simpa only [Algebra.smul_def, mul_one] using
      (QuadraticAlgebra.mk_eq_add_smul_omega q.re q.im).symm
  have hr : Function.RightInverse f g := by
    have hgC (r : R) : g (algebraMap R (QuadraticChart w) r) = C r := by
      change g (algebraMap R[X] (QuadraticChart w) (C r)) = C r
      simpa only [chart_C] using hgbase (C r)
    have hgf : g.comp f.toRingHom = RingHom.id R[X] := by
      apply Polynomial.ringHom_ext
      · intro r
        simpa [f] using hgC r
      · simpa [f] using hg
    exact RingHom.congr_fun hgf
  let E : QuadraticChart w ≃+* R[X] :=
    { g, Equiv.mk g f hl hr with }
  exact ⟨E, RingHom.ext (fun p => hgbase p), hg⟩

set_option maxHeartbeats 1000000 in
lemma discr (w : Rˣ) (h : IsUnit (2 : R)) :
    Ideal.span {chartDiscriminant w} = Ideal.span {(X : R[X])} := by
  have ht (q : QuadraticChart w) : Algebra.trace R[X] (QuadraticChart w) q = 2 * q.re := by
    rw [Algebra.trace_eq_matrix_trace (chartBasis w), Matrix.trace, Fin.sum_univ_two]
    change ((q * 1).re + (q * QuadraticAlgebra.omega).im) = _
    simp [two_mul]
  have hd : chartDiscriminant w = ((2 : R[X]) * 2 * C (↑w⁻¹ : R)) * X := by
    rw [chartDiscriminant, Algebra.discr_def, Matrix.det_fin_two]
    simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, ht]
    have h0 : chartBasis w 0 = 1 := by
      simp [chartBasis, QuadraticAlgebra.basis, Pi.single_apply, QuadraticAlgebra.ext_iff, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    have h1 : chartBasis w 1 = QuadraticAlgebra.omega := by
      simp [chartBasis, QuadraticAlgebra.basis, Pi.single_apply, QuadraticAlgebra.ext_iff, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    simp [h0, h1, QuadraticAlgebra.re_one, QuadraticAlgebra.omega_mul_omega_eq_mk, mul_assoc]
  rw [hd]
  have h2 : IsUnit (2 : R[X]) := by simpa only [map_ofNat] using h.map (C (R := R))
  exact Ideal.span_singleton_mul_left_unit ((h2.mul h2).mul (w⁻¹.isUnit.map C)) X

lemma lift_root {k : Type*} [Field k] (h : (2 : k) ≠ 0)
    (a : (PowerSeries k)ˣ) (b : kˣ) (hb : (b : k)^2 = PowerSeries.constantCoeff (a : PowerSeries k)) :
    ∃ s : (PowerSeries k)ˣ, s^2 = a := by
  let I : Ideal (PowerSeries k) := Ideal.span {PowerSeries.X}
  let f : (PowerSeries k)[X] := X^2 - C (a : PowerSeries k)
  let x := PowerSeries.C (b : k)
  have hI : I = RingHom.ker (PowerSeries.constantCoeff (R := k)) := by
    rw [PowerSeries.ker_coeff_eq_max_ideal, PowerSeries.maximalIdeal_eq_span_X]
  have hm : f.Monic := monic_X_pow_sub_C _ (by decide)
  have hx : f.eval x ∈ I := by
    rw [hI, RingHom.mem_ker]
    simp [f, x, hb]
  have hd : IsUnit (Ideal.Quotient.mk I (f.derivative.eval x)) := by
    apply IsUnit.map
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [f, x, show (1 : k) + 1 ≠ 0 by simpa only [one_add_one_eq_two] using h, Units.ne_zero b]
  obtain ⟨y, hy, _⟩ := HenselianRing.is_henselian f hm x hx hd
  have hy' : y^2 = (a : PowerSeries k) := by simpa [IsRoot, f, sub_eq_zero] using hy
  obtain ⟨s, hs⟩ := (isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp (hy'.symm ▸ a.isUnit)
  exact ⟨s, Units.ext (by simpa [hs] using hy')⟩

end OMA.P_mo_50747

open OMA.P_mo_50747

theorem OMA.solution : type_of% @OMA.S_mo_50747.main := by
  intro k _ hk u
  have test (v : kˣ) : CoverIso u (constUnit v) ↔
      ∃ b : kˣ, v * b ^ 2 = Units.map (PowerSeries.constantCoeff (R := k)).toMonoidHom u := by
    rw [iso_test]
    constructor
    · rintro ⟨s, hs⟩
      refine ⟨Units.map (PowerSeries.constantCoeff (R := k)).toMonoidHom s, Units.ext ?_⟩
      simpa [constUnit] using congrArg (fun a : (PowerSeries k)ˣ =>
        PowerSeries.constantCoeff (a : PowerSeries k)) hs
    · rintro ⟨b, hb⟩
      have hc : (v : k) * (b : k)^2 = PowerSeries.constantCoeff (u : PowerSeries k) :=
        congrArg (fun a : kˣ => (a : k)) hb
      obtain ⟨s, hs⟩ := lift_root hk ((constUnit v)⁻¹ * u) b (by
        change (b : k)^2 = _
        rw [Units.val_mul, map_mul]
        change (b : k)^2 = PowerSeries.constantCoeff (PowerSeries.C (↑v⁻¹ : k)) * _
        rw [PowerSeries.constantCoeff_C, ← hc]
        change (b : k)^2 = (↑v⁻¹ : k) * ((v : k) * (b : k)^2)
        rw [← mul_assoc, Units.inv_mul, one_mul])
      exact ⟨s, by rw [hs, ← mul_assoc, mul_inv_cancel, one_mul]⟩
  refine ⟨?_, ?_, fun _ _ _ => iso_test, fun _ _ _ _ => deck_test, ?_, test, ?_⟩
  · intro R _ w
    refine ⟨glue w 2, presents w, ?_, discr w⟩
    intro p hp
    have : C (w : R) ∉ p := by
      intro hm
      apply hp.ne_top
      apply (Ideal.eq_top_iff_one _).mpr
      simpa [← C_mul] using p.mul_mem_left (C (↑w⁻¹ : R)) hm
    rw [chart, aeval_X, hp.mul_mem_iff_mem_or_mem, or_iff_right this, hp.pow_mem_iff_mem 2 (by decide)]
  · intro v n
    apply Polynomial.ringHom_ext <;> simp [completionMap, constUnit, chart]
  · intro R _ _ _ w
    refine ⟨scale (-1), scale (-1), (deck_test _ _ _).2 (Or.inr ⟨?_, ?_⟩), ?_, ?_⟩ <;>
      simp [scale_X]
  · exact (test _).2 ⟨1, by simp⟩
