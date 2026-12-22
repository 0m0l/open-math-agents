import OMAStatements.S_mo_378817

/-
Crux: for every characteristic-zero field F, all derivations D E of F[X] over ℤ,
and all a b c d e h in F[X], let A = a^6+b^6 and B = c^6+d^6. If a,b and
c,d are coprime, A,B,e,h are nonzero, and A*e^3 = B*h^3, then A*B divides
((b*D a-a*D b)*(d*E c-c*E d) - (b*E a-a*E b)*(d*D c-c*D d))^2.
-/

noncomputable section

namespace OMA.Surface378817

open Polynomial

local instance (priority := 2000) ratFuncIntAlgebra (F : Type*) [Field F] :
    Algebra ℤ (RatFunc F) := Ring.toIntAlgebra _

private def wd {R : Type*} [CommRing R] [Algebra ℤ R] (D : Derivation ℤ R R) (a b : R) : R :=
  b * D a - a * D b

private def jac {R : Type*} [CommRing R] [Algebra ℤ R] (D E : Derivation ℤ R R) (a b c d : R) : R :=
  wd D a b * wd E c d - wd E a b * wd D c d

private lemma wpattern {R : Type*} [CommRing R] [Algebra ℤ R] (D : Derivation ℤ R R)
    (a b p q : R) (n : ℕ) (h : a ^ 6 + b ^ 6 = p ^ (n + 1) * q) :
    (6 * a ^ 5) * wd D a b =
      p ^ n * (b * (n + 1) * q * D p + p * (b * D q - 6 * D b * q)) := by
  have hd := congrArg D h
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, show 6 - 1 = (5 : ℕ) by decide] at hd
  unfold wd
  calc
    _ = b * (((6 : ℕ) : R) * (a ^ 5 * D a) + ((6 : ℕ) : R) * (b ^ 5 * D b)) - 6 * D b * (a ^ 6 + b ^ 6) := by ring
    _ = _ := by rw [hd, h, pow_succ]; ring

private lemma prime_not_dvd_left {F : Type*} [Field F] {p a b : F[X]}
    (hp : Prime p) (hab : IsCoprime a b) (ha : p ∣ a ^ 6 + b ^ 6) : ¬ p ∣ a := by
  intro h
  have hb : p ∣ b ^ 6 := by
    have hh := dvd_sub ha (dvd_pow h (by decide : 6 ≠ 0))
    rwa [add_sub_cancel_left] at hh
  exact hp.not_unit (hab.isUnit_of_dvd' h (hp.dvd_of_dvd_pow hb))

private lemma cancel_wfactor {F : Type*} [Field F] [CharZero F] {p a x : F[X]}
    (hp : Prime p) (ha : ¬ p ∣ a) {n : ℕ} (h : p ^ n ∣ (6 * a ^ 5) * x) : p ^ n ∣ x := by
  have h6 : IsUnit (6 : F[X]) := by
    simpa only [map_ofNat] using (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by norm_num : (6 : F) ≠ 0)))
  have hc : IsCoprime p (6 * a ^ 5) :=
    (isCoprime_mul_unit_left_right h6 p (a ^ 5)).mpr
      (hp.coprime_iff_not_dvd.mpr ha).pow_right
  exact hc.pow_left.dvd_of_dvd_mul_left h

private lemma jac_local {F : Type*} [Field F] [CharZero F]
    (D E : Derivation ℤ F[X] F[X]) {p a b c d : F[X]}
    (hp : Prime p) (hab : IsCoprime a b) (hcd : IsCoprime c d)
    {m n : ℕ} (hm : p ^ m ∣ a ^ 6 + b ^ 6) (hn : p ^ n ∣ c ^ 6 + d ^ 6) :
    p ^ (m + n - 1) ∣ jac D E a b c d := by
  cases m with
  | zero =>
    cases n with
    | zero => simp
    | succ n =>
      have hcp := prime_not_dvd_left hp hcd ((dvd_pow_self _ (Nat.succ_ne_zero _)).trans hn)
      obtain ⟨q, hq⟩ := hn
      have hw (L : Derivation ℤ F[X] F[X]) : p ^ n ∣ wd L c d :=
        cancel_wfactor hp hcp ⟨_, wpattern L c d p q n hq⟩
      simpa [jac] using dvd_sub (dvd_mul_of_dvd_right (hw E) _) (dvd_mul_of_dvd_right (hw D) _)
  | succ m =>
    have hap := prime_not_dvd_left hp hab ((dvd_pow_self _ (Nat.succ_ne_zero _)).trans hm)
    obtain ⟨q, hq⟩ := hm
    cases n with
    | zero =>
      have hw (L : Derivation ℤ F[X] F[X]) : p ^ m ∣ wd L a b :=
        cancel_wfactor hp hap ⟨_, wpattern L a b p q m hq⟩
      simpa [jac] using dvd_sub (dvd_mul_of_dvd_left (hw D) _) (dvd_mul_of_dvd_left (hw E) _)
    | succ n =>
      have hcp := prime_not_dvd_left hp hcd ((dvd_pow_self _ (Nat.succ_ne_zero _)).trans hn)
      obtain ⟨r, hr⟩ := hn
      apply cancel_wfactor hp hcp
      apply cancel_wfactor hp hap
      let U := b * (m + 1) * q
      let V := d * (n + 1) * r
      let L (T : Derivation ℤ F[X] F[X]) := b * T q - 6 * T b * q
      let M (T : Derivation ℤ F[X] F[X]) := d * T r - 6 * T d * r
      refine ⟨U * D p * M E + L D * V * E p + p * L D * M E
        - U * E p * M D - L E * V * D p - p * L E * M D, ?_⟩
      calc
        _ = ((6*a^5) * wd D a b) * ((6*c^5) * wd E c d) -
            ((6*a^5) * wd E a b) * ((6*c^5) * wd D c d) := by unfold jac; ring
        _ = _ := by
          rw [wpattern D a b p q m hq, wpattern E a b p q m hq,
            wpattern D c d p r n hr, wpattern E c d p r n hr]
          have he : m + 1 + (n + 1) - 1 = m + n + 1 := by omega
          change _ = p ^ (m + 1 + (n + 1) - 1) * _
          rw [he]
          simp only [pow_add, pow_one]
          change p ^ m * (U * D p + p * L D) * (p ^ n * (V * E p + p * M E)) -
            p ^ m * (U * E p + p * L E) * (p ^ n * (V * D p + p * M D)) = _
          ring

private lemma jac_dvd {F : Type*} [Field F] [CharZero F]
    (D E : Derivation ℤ F[X] F[X]) {a b c d e h : F[X]}
    (hab : IsCoprime a b) (hcd : IsCoprime c d)
    (ha : a ^ 6 + b ^ 6 ≠ 0) (hb : c ^ 6 + d ^ 6 ≠ 0)
    (he : e ≠ 0) (hh : h ≠ 0)
    (heq : (a ^ 6 + b ^ 6) * e ^ 3 = (c ^ 6 + d ^ 6) * h ^ 3) :
    (a ^ 6 + b ^ 6) * (c ^ 6 + d ^ 6) ∣ jac D E a b c d ^ 2 := by
  rw [UniqueFactorizationMonoid.dvd_iff_emultiplicity_le (mul_ne_zero ha hb)]
  intro p hp
  let m := multiplicity p (a ^ 6 + b ^ 6)
  let n := multiplicity p (c ^ 6 + d ^ 6)
  let i := multiplicity p e
  let j := multiplicity p h
  have hA := (FiniteMultiplicity.of_prime_left hp ha).emultiplicity_eq_multiplicity
  have hB := (FiniteMultiplicity.of_prime_left hp hb).emultiplicity_eq_multiplicity
  have hE := (FiniteMultiplicity.of_prime_left hp he).emultiplicity_eq_multiplicity
  have hH := (FiniteMultiplicity.of_prime_left hp hh).emultiplicity_eq_multiplicity
  have heq' := congrArg (emultiplicity p) heq
  rw [emultiplicity_mul hp, emultiplicity_mul hp, emultiplicity_pow hp, emultiplicity_pow hp,
    hA, hB, hE, hH] at heq'
  have hmn : m + 3 * i = n + 3 * j := by exact_mod_cast heq'
  have hle : m + n ≤ 2 * (m + n - 1) := by omega
  have hm : p ^ m ∣ a ^ 6 + b ^ 6 :=
    (FiniteMultiplicity.of_prime_left hp ha).pow_dvd_iff_le_multiplicity.mpr le_rfl
  have hn : p ^ n ∣ c ^ 6 + d ^ 6 :=
    (FiniteMultiplicity.of_prime_left hp hb).pow_dvd_iff_le_multiplicity.mpr le_rfl
  have hd := pow_dvd_pow_of_dvd (jac_local D E hp hab hcd hm hn) 2
  rw [← pow_mul, mul_comm (m + n - 1) 2] at hd
  have hd' := dvd_trans (pow_dvd_pow p hle) hd
  rw [emultiplicity_mul hp, hA, hB, ← Nat.cast_add]
  exact pow_dvd_iff_le_emultiplicity.mp hd'

private lemma wd_degree {F : Type*} [Field F] (D : Derivation ℤ F[X] F[X])
    (hD : ∀ p, (D p).natDegree ≤ p.natDegree) (a b : F[X]) :
    (wd D a b).natDegree ≤ a.natDegree + b.natDegree := by
  unfold wd
  refine (natDegree_sub_le _ _).trans ?_
  apply max_le
  · exact natDegree_mul_le.trans (by have := hD a; omega)
  · exact natDegree_mul_le.trans (by have := hD b; omega)

private lemma jac_zero_of_degree {F : Type*} [Field F] [CharZero F]
    (D E : Derivation ℤ F[X] F[X]) (hD : ∀ p, (D p).natDegree ≤ p.natDegree)
    (hE : ∀ p, (E p).natDegree ≤ p.natDegree)
    (hD0 : ∀ p, p.natDegree = 0 → D p = 0)
    {a b c d e h : F[X]}
    (hab : IsCoprime a b) (hcd : IsCoprime c d)
    (ha : a ^ 6 + b ^ 6 ≠ 0) (hb : c ^ 6 + d ^ 6 ≠ 0)
    (he : e ≠ 0) (hh : h ≠ 0)
    (heq : (a ^ 6 + b ^ 6) * e ^ 3 = (c ^ 6 + d ^ 6) * h ^ 3)
    (hA : (a ^ 6 + b ^ 6).natDegree = 6 * max a.natDegree b.natDegree)
    (hB : (c ^ 6 + d ^ 6).natDegree = 6 * max c.natDegree d.natDegree) :
    jac D E a b c d = 0 := by
  by_contra hz
  have hdeg := natDegree_le_of_dvd (jac_dvd D E hab hcd ha hb he hh heq) (pow_ne_zero 2 hz)
  rw [natDegree_mul ha hb, natDegree_pow, hA, hB] at hdeg
  have hJ : (jac D E a b c d).natDegree ≤
      a.natDegree + b.natDegree + (c.natDegree + d.natDegree) := by
    unfold jac
    refine (natDegree_sub_le _ _).trans ?_
    apply max_le
    · exact natDegree_mul_le.trans (Nat.add_le_add (wd_degree D hD a b) (wd_degree E hE c d))
    · exact natDegree_mul_le.trans (Nat.add_le_add (wd_degree E hE a b) (wd_degree D hD c d))
  have ha0 : a.natDegree = 0 := by omega
  have hb0 : b.natDegree = 0 := by omega
  have hc0 : c.natDegree = 0 := by omega
  have hd0 : d.natDegree = 0 := by omega
  apply hz
  unfold jac wd
  erw [hD0 a ha0, hD0 b hb0, hD0 c hc0, hD0 d hd0]
  simp

private def dualMap {R L : Type*} [CommRing R] [Field L] [Algebra R L] [Algebra ℤ R]
    (D : Derivation ℤ R R) : R →+* TrivSqZeroExt L L where
  toFun x := ⟨algebraMap R L x, algebraMap R L (D x)⟩
  map_zero' := TrivSqZeroExt.ext (map_zero _) (by simp)
  map_one' := TrivSqZeroExt.ext (map_one _) (by simp)
  map_add' a b := TrivSqZeroExt.ext (map_add ..) (by
    change algebraMap R L (D (a + b)) = algebraMap R L (D a) + algebraMap R L (D b)
    simp)
  map_mul' a b := TrivSqZeroExt.ext (map_mul ..) (by
    change algebraMap R L (D (a*b)) = algebraMap R L a * algebraMap R L (D b) +
      algebraMap R L (D a) * algebraMap R L b
    simp [Derivation.leibniz, smul_eq_mul, mul_comm])

open scoped nonZeroDivisors in
private def dualLift {R L : Type*} [CommRing R] [Field L] [Algebra R L] [Algebra ℤ R] [IsFractionRing R L]
    (D : Derivation ℤ R R) : L →+* TrivSqZeroExt L L :=
  IsLocalization.lift (M := R⁰) (g := dualMap D) fun a =>
    TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (IsLocalization.map_units L a)

open scoped nonZeroDivisors in
private lemma dualLift_fst {R L : Type*} [CommRing R] [Field L] [Algebra R L] [Algebra ℤ R] [IsFractionRing R L]
    (D : Derivation ℤ R R) (a : L) : (dualLift D a).fst = a := by
  have h : (TrivSqZeroExt.fstHom L L L).toRingHom.comp (dualLift D) = RingHom.id L := by
    apply IsLocalization.ringHom_ext R⁰
    apply RingHom.ext
    intro x
    change (dualLift D (algebraMap R L x)).fst = _
    unfold dualLift
    rw [IsLocalization.lift_eq]
    rfl
  exact RingHom.congr_fun h a

private def extendD {R L : Type*} [CommRing R] [Field L] [Algebra R L] [Algebra ℤ R] [IsFractionRing R L]
    (D : Derivation ℤ R R) : Derivation ℤ L L where
  toLinearMap := ({
    toFun := fun x => (dualLift D x).snd
    map_zero' := by simp
    map_add' := by simp } : L →+ L).toIntLinearMap
  map_one_eq_zero' := by change (dualLift D (1 : L)).snd = 0; simp
  leibniz' a b := by
    change (dualLift D (a*b)).snd = a * (dualLift D b).snd + b * (dualLift D a).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, dualLift_fst, dualLift_fst]
    simp only [smul_eq_mul, op_smul_eq_mul, mul_comm b ((dualLift D a).snd)]

private lemma extendD_map {R L : Type*} [CommRing R] [Field L] [Algebra R L] [Algebra ℤ R] [IsFractionRing R L]
    (D : Derivation ℤ R R) (a : R) :
    extendD D (algebraMap R L a) = algebraMap R L (D a) := by
  change (dualLift D (algebraMap R L a)).snd = _
  unfold dualLift
  rw [IsLocalization.lift_eq]
  rfl


private def ratAt {F : Type*} [Field F] (x : RatFunc F) (hx : Transcendental F x) :
    RatFunc F →ₐ[F] RatFunc F :=
  IsFractionRing.liftAlgHom (transcendental_iff_injective.mp hx)

private lemma ratAt_poly {F : Type*} [Field F] (x : RatFunc F)
    (hx : Transcendental F x) (p : F[X]) :
    ratAt x hx (algebraMap F[X] (RatFunc F) p) = aeval x p := by
  simp [ratAt]

private lemma mob_transc {F : Type*} [Field F] (r : F) :
    Transcendental F (algebraMap F (RatFunc F) r + RatFunc.X⁻¹) := by
  intro h
  have hi := h.isIntegral.sub (isIntegral_algebraMap (R := F) (x := r))
  rw [add_sub_cancel_left] at hi
  exact (RatFunc.transcendental_X (K := F)) (by simpa using hi.inv.isAlgebraic)

private def mob {F : Type*} [Field F] (r : F) : RatFunc F →ₐ[F] RatFunc F :=
  ratAt _ (mob_transc r)

private lemma mob_poly {F : Type*} [Field F] (r : F) (p : F[X]) :
    mob r (algebraMap F[X] (RatFunc F) p) =
      aeval (algebraMap F (RatFunc F) r + RatFunc.X⁻¹) p :=
  ratAt_poly _ (mob_transc r) p

private lemma mob_X {F : Type*} [Field F] (r : F) :
    mob r RatFunc.X = algebraMap F (RatFunc F) r + RatFunc.X⁻¹ :=
  (mob_poly r X).trans (aeval_X _)

private def revShift {F : Type*} [Field F] (r : F) (m : ℕ) (p : F[X]) : F[X] :=
  reflect m (p.comp (X + C r))

private lemma revShift_degree {F : Type*} [Field F] (r : F) {m : ℕ} {p : F[X]}
    (hp : p.natDegree ≤ m) : (revShift r m p).natDegree ≤ m := by
  unfold revShift
  apply natDegree_reflect_le.trans
  simp [natDegree_comp, natDegree_X_add_C, hp]

private lemma revShift_coeff {F : Type*} [Field F] (r : F) (m : ℕ) (p : F[X]) :
    (revShift r m p).coeff m = p.eval r := by
  simp [revShift, coeff_reflect, revAt_le, coeff_zero_eq_eval_zero, eval_comp]

private lemma revShift_map {F : Type*} [Field F] (r : F) {m : ℕ} {p : F[X]}
    (hp : p.natDegree ≤ m) :
    algebraMap F[X] (RatFunc F) (revShift r m p) =
      mob r (algebraMap F[X] (RatFunc F) p) * RatFunc.X ^ m := by
  letI : Invertible (RatFunc.X⁻¹ : RatFunc F) := invertibleOfNonzero (inv_ne_zero RatFunc.X_ne_zero)
  have hdeg : (p.comp (X + C r)).natDegree ≤ m := by
    simpa [natDegree_comp, natDegree_X_add_C] using hp
  have hr := eval₂_reflect_mul_pow ((algebraMap F[X] (RatFunc F)).comp (C : F →+* F[X]))
    (RatFunc.X⁻¹ : RatFunc F) m (p.comp (X + C r)) hdeg
  rw [invOf_eq_inv, inv_inv] at hr
  have hcomp : (algebraMap F[X] (RatFunc F)).comp C = algebraMap F (RatFunc F) := by
    apply RingHom.ext
    intro x
    exact (IsScalarTower.algebraMap_apply F F[X] (RatFunc F) x).symm
  rw [hcomp] at hr
  change aeval (RatFunc.X : RatFunc F) (revShift r m p) * _ =
    aeval (RatFunc.X⁻¹ : RatFunc F) (p.comp (X + C r)) at hr
  have hx (q : F[X]) : aeval (RatFunc.X : RatFunc F) q = algebraMap F[X] _ q := by
    let i := IsScalarTower.toAlgHom F F[X] (RatFunc F)
    change aeval (i X) q = i q
    rw [aeval_algHom_apply, aeval_X_left_apply]
  rw [hx, aeval_comp] at hr
  simp only [map_add, aeval_X, aeval_C] at hr
  rw [mob_poly]
  rw [add_comm (algebraMap F (RatFunc F) r)]
  have he := (eq_div_iff (pow_ne_zero m (inv_ne_zero RatFunc.X_ne_zero))).mpr hr
  simpa only [div_eq_mul_inv, inv_pow, inv_inv] using he

private lemma mob_good_degree {F : Type*} [Field F] (r : F) (x : RatFunc F)
    (hd : x.denom.eval r ≠ 0)
    (hA : (x.num ^ 6 + x.denom ^ 6).eval r ≠ 0) :
    let y := mob r x
    (y.num ^ 6 + y.denom ^ 6).natDegree = 6 * max y.num.natDegree y.denom.natDegree := by
  let m := max x.num.natDegree x.denom.natDegree
  let a := revShift r m x.num
  let b := revShift r m x.denom
  let y := mob r x
  have ha : a.natDegree ≤ m := revShift_degree r (le_max_left ..)
  have hb : b.natDegree ≤ m := revShift_degree r (le_max_right ..)
  have hbc : b.coeff m ≠ 0 := by rwa [show b.coeff m = x.denom.eval r from revShift_coeff ..]
  have hb0 : b ≠ 0 := fun h => hbc (by rw [h, coeff_zero])
  have hbdeg := natDegree_eq_of_le_of_coeff_ne_zero hb hbc
  have hAB : (a ^ 6 + b ^ 6).coeff (6*m) ≠ 0 := by
    rwa [coeff_add, coeff_pow_of_natDegree_le ha, coeff_pow_of_natDegree_le hb,
      revShift_coeff, revShift_coeff, ← eval_pow, ← eval_pow, ← eval_add]
  have hAB0 : a ^ 6 + b ^ 6 ≠ 0 := by
    intro hz
    exact hAB (by rw [hz, coeff_zero])
  have hABle : (a^6+b^6).natDegree ≤ 6*m := (natDegree_add_le _ _).trans
    (max_le (by simpa [natDegree_pow, Nat.mul_comm] using Nat.mul_le_mul_left 6 ha)
      (by simpa [natDegree_pow, Nat.mul_comm] using Nat.mul_le_mul_left 6 hb))
  have hABdeg := natDegree_eq_of_le_of_coeff_ne_zero hABle hAB
  have hy : y = algebraMap F[X] (RatFunc F) a / algebraMap F[X] (RatFunc F) b := by
    rw [show algebraMap F[X] (RatFunc F) a = mob r (algebraMap F[X] (RatFunc F) x.num) *
          RatFunc.X ^ m from revShift_map r (le_max_left ..),
        show algebraMap F[X] (RatFunc F) b = mob r (algebraMap F[X] (RatFunc F) x.denom) *
          RatFunc.X ^ m from revShift_map r (le_max_right ..),
        mul_div_mul_right _ _ (pow_ne_zero _ RatFunc.X_ne_zero), ← map_div₀, RatFunc.num_div_denom]
  have hcross := (RatFunc.num_mul_eq_mul_denom_iff hb0).mpr hy
  have hdiv : y.denom ∣ b := by rw [hy]; exact RatFunc.denom_div_dvd a b
  obtain ⟨g, hg⟩ := hdiv
  have hg0 : g ≠ 0 := right_ne_zero_of_mul (hg ▸ hb0)
  have hga : a = y.num * g := by
    apply mul_right_cancel₀ (RatFunc.denom_ne_zero y)
    rw [← hcross, hg]
    ring
  have hgdeg : y.denom.natDegree + g.natDegree = m := by
    rw [← natDegree_mul (RatFunc.denom_ne_zero y) hg0, ← hg, hbdeg]
  have hdle : y.num.natDegree ≤ y.denom.natDegree := by
    by_cases h0 : y.num = 0
    · simp [h0]
    rw [hga, natDegree_mul h0 hg0] at ha
    omega
  have hprod : a ^ 6 + b ^ 6 = (y.num ^ 6 + y.denom ^ 6) * g ^ 6 := by rw [hga, hg]; ring
  have hY0 : y.num ^ 6 + y.denom ^ 6 ≠ 0 := by
    intro h
    exact hAB0 (by rw [hprod, h, zero_mul])
  rw [hprod, natDegree_mul hY0 (pow_ne_zero _ hg0), natDegree_pow] at hABdeg
  change (y.num ^ 6 + y.denom ^ 6).natDegree = _
  rw [max_eq_right hdle]
  omega

private lemma choice_chart {K F : Type*} [Field K] [Infinite K] [Field F] [Algebra K F]
    (u v : RatFunc F) (hu : u.num ^ 6 + u.denom ^ 6 ≠ 0) (hv : v.num ^ 6 + v.denom ^ 6 ≠ 0) :
    ∃ r : K, let a := algebraMap K F r
      u.denom.eval a ≠ 0 ∧ v.denom.eval a ≠ 0 ∧
      (u.num ^ 6 + u.denom ^ 6).eval a ≠ 0 ∧ (v.num ^ 6 + v.denom ^ 6).eval a ≠ 0 := by
  let p := u.denom * (v.denom * ((u.num ^ 6 + u.denom ^ 6) * (v.num ^ 6 + v.denom ^ 6)))
  have hp : p ≠ 0 := mul_ne_zero (RatFunc.denom_ne_zero _) <|
    mul_ne_zero (RatFunc.denom_ne_zero _) (mul_ne_zero hu hv)
  have h : ∃ r : K, p.eval (algebraMap K F r) ≠ 0 := by
    by_contra! h
    apply hp
    apply eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective (algebraMap K F).injective).mono
    rintro x ⟨r, rfl⟩
    exact h r
  simpa only [p, eval_mul, mul_ne_zero_iff] using h


private def bracket {L : Type*} [Field L] [Algebra ℤ L] (D E : Derivation ℤ L L) (u v : L) : L :=
  D u * E v - E u * D v

private lemma sixth {F : Type*} [Field F] (x : RatFunc F) :
    algebraMap F[X] (RatFunc F) (x.num ^ 6 + x.denom ^ 6) =
      (x ^ 6 + 1) * (algebraMap F[X] (RatFunc F) x.denom) ^ 6 := by
  have h := (div_eq_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero x))).mp
    (RatFunc.num_div_denom x)
  rw [map_add, map_pow, map_pow, h]
  ring

private lemma bracket_vanishes {F : Type*} [Field F] [CharZero F]
    (D E : Derivation ℤ F[X] F[X])
    (hD : ∀ p, (D p).natDegree ≤ p.natDegree)
    (hE : ∀ p, (E p).natDegree ≤ p.natDegree)
    (hD0 : ∀ p, p.natDegree = 0 → D p = 0)
    (u v w : RatFunc F) (hu : u ^ 6 + 1 ≠ 0) (hv : v ^ 6 + 1 ≠ 0) (hw : w ≠ 0)
    (heq : (u ^ 6 + 1) * w ^ 3 = v ^ 6 + 1)
    (hA : (u.num ^ 6 + u.denom ^ 6).natDegree = 6 * max u.num.natDegree u.denom.natDegree)
    (hB : (v.num ^ 6 + v.denom ^ 6).natDegree = 6 * max v.num.natDegree v.denom.natDegree) :
    bracket (extendD D) (extendD E) u v = 0 := by
  let i := algebraMap F[X] (RatFunc F)
  have hb : i u.denom ≠ 0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero u)
  have hd : i v.denom ≠ 0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero v)
  have hu' : u.num ^ 6 + u.denom ^ 6 ≠ 0 := fun h =>
    (mul_ne_zero hu (pow_ne_zero _ hb)) (by rw [← sixth u, h, map_zero])
  have hv' : v.num ^ 6 + v.denom ^ 6 ≠ 0 := fun h =>
    (mul_ne_zero hv (pow_ne_zero _ hd)) (by rw [← sixth v, h, map_zero])
  let z := w * i v.denom ^ 2 / i u.denom ^ 2
  have hz : z ≠ 0 := div_ne_zero (mul_ne_zero hw (pow_ne_zero _ hd)) (pow_ne_zero _ hb)
  have hnum : i z.num = z * i z.denom :=
    (div_eq_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero z))).mp (RatFunc.num_div_denom z)
  have hpol : (u.num ^ 6 + u.denom ^ 6) * z.num ^ 3 =
      (v.num ^ 6 + v.denom ^ 6) * z.denom ^ 3 := by
    apply RatFunc.algebraMap_injective F
    simp only [map_mul, map_pow, sixth]
    change (u ^ 6 + 1) * i u.denom ^ 6 * i z.num ^ 3 =
      (v ^ 6 + 1) * i v.denom ^ 6 * i z.denom ^ 3
    rw [hnum, ← heq]
    dsimp [z]
    field_simp
  have hj := jac_zero_of_degree D E hD hE hD0 (RatFunc.isCoprime_num_denom u)
    (RatFunc.isCoprime_num_denom v) hu' hv' (RatFunc.num_ne_zero hz)
    (RatFunc.denom_ne_zero z) hpol hA hB
  have hh (T : Derivation ℤ F[X] F[X]) (x : RatFunc F) :
      extendD T x = (i x.denom)⁻¹ ^ 2 * i (wd T x.num x.denom) := by
    conv_lhs => rw [← RatFunc.num_div_denom x]
    simp only [Derivation.leibniz_div, smul_eq_mul, wd, map_sub, map_mul]
    erw [extendD_map, extendD_map]
  calc
    bracket (extendD D) (extendD E) u v =
        (i u.denom)⁻¹ ^ 2 * (i v.denom)⁻¹ ^ 2 * i (jac D E u.num u.denom v.num v.denom) := by
      simp only [bracket, hh, jac, map_sub, map_mul]
      ring
    _ = 0 := by rw [hj, map_zero, mul_zero]

private def polyD (F : Type*) [Field F] : Derivation ℤ F[X] F[X] :=
  (Polynomial.derivative' (R := F)).restrictScalars ℤ

private def innerD (K : Type*) [Field K] : Derivation ℤ (RatFunc K) (RatFunc K) :=
  extendD (polyD K)

private abbrev RR (K : Type*) [Field K] := RatFunc (RatFunc K)

private def coeffD (K : Type*) [Field K] : Derivation ℤ (RatFunc K)[X] (RatFunc K)[X] :=
  @Differential.mapCoeffs (RatFunc K) _ ⟨innerD K⟩

private def dS (K : Type*) [Field K] : Derivation ℤ (RR K) (RR K) :=
  extendD (polyD (RatFunc K))

private def dT (K : Type*) [Field K] : Derivation ℤ (RR K) (RR K) :=
  extendD (coeffD K)

private abbrev sVar (K : Type*) [Field K] : RR K := RatFunc.X

private abbrev tVar (K : Type*) [Field K] : RR K :=
  algebraMap (RatFunc K) (RR K) RatFunc.X

private lemma dS_s (K : Type*) [Field K] : dS K (sVar K) = 1 := by
  change extendD (polyD (RatFunc K)) (algebraMap (RatFunc K)[X] (RR K) X) = _
  rw [extendD_map]
  change algebraMap _ _ (derivative _) = _
  simp

private lemma dT_s (K : Type*) [Field K] : dT K (sVar K) = 0 := by
  change extendD (coeffD K) (algebraMap (RatFunc K)[X] (RR K) X) = _
  rw [extendD_map]
  letI : Differential (RatFunc K) := ⟨innerD K⟩
  change algebraMap (RatFunc K)[X] (RR K) (Differential.mapCoeffs X) = _
  simp

private lemma dS_coeff (K : Type*) [Field K] (x : RatFunc K) :
    dS K (algebraMap (RatFunc K) (RR K) x) = 0 := by
  rw [IsScalarTower.algebraMap_apply (RatFunc K) (RatFunc K)[X] (RR K)]
  change extendD (polyD (RatFunc K)) (algebraMap (RatFunc K)[X] (RR K) (C x)) = _
  rw [extendD_map]
  change algebraMap _ _ (derivative _) = _
  simp

private lemma dT_coeff (K : Type*) [Field K] (x : RatFunc K) :
    dT K (algebraMap (RatFunc K) (RR K) x) = algebraMap (RatFunc K) (RR K) (innerD K x) := by
  rw [IsScalarTower.algebraMap_apply (RatFunc K) (RatFunc K)[X] (RR K) x,
    IsScalarTower.algebraMap_apply (RatFunc K) (RatFunc K)[X] (RR K) (innerD K x)]
  change extendD (coeffD K) (algebraMap (RatFunc K)[X] (RR K) (C x)) = _
  rw [extendD_map]
  letI : Differential (RatFunc K) := ⟨innerD K⟩
  change algebraMap (RatFunc K)[X] (RR K) (Differential.mapCoeffs (C x)) = _
  simp [show Differential.deriv x = innerD K x from rfl]

private lemma innerD_X (K : Type*) [Field K] : innerD K RatFunc.X = 1 := by
  change extendD (polyD K) (algebraMap K[X] (RatFunc K) X) = _
  rw [extendD_map]
  change algebraMap _ _ (derivative _) = _
  simp

private lemma innerD_const (K : Type*) [Field K] (x : K) :
    innerD K (algebraMap K (RatFunc K) x) = 0 := by
  rw [IsScalarTower.algebraMap_apply K K[X] (RatFunc K)]
  change extendD (polyD K) (algebraMap K[X] (RatFunc K) (C x)) = _
  rw [extendD_map]
  change algebraMap _ _ (derivative _) = _
  simp

private lemma dS_const (K : Type*) [Field K] (x : K) : dS K (algebraMap K (RR K) x) = 0 := by
  rw [IsScalarTower.algebraMap_apply K (RatFunc K) (RR K), dS_coeff]

private lemma dT_const (K : Type*) [Field K] (x : K) : dT K (algebraMap K (RR K) x) = 0 := by
  rw [IsScalarTower.algebraMap_apply K (RatFunc K) (RR K), dT_coeff, innerD_const, map_zero]

private lemma poly_bracket_vanishes (K : Type*) [Field K] [CharZero K]
    (u v w : RR K) (hu : u ^ 6 + 1 ≠ 0) (hv : v ^ 6 + 1 ≠ 0) (hw : w ≠ 0)
    (heq : (u ^ 6 + 1) * w ^ 3 = v ^ 6 + 1)
    (hA : (u.num ^ 6 + u.denom ^ 6).natDegree = 6 * max u.num.natDegree u.denom.natDegree)
    (hB : (v.num ^ 6 + v.denom ^ 6).natDegree = 6 * max v.num.natDegree v.denom.natDegree) :
    bracket (dS K) (dT K) u v = 0 := by
  apply bracket_vanishes (polyD (RatFunc K)) (coeffD K) _ _ _ u v w hu hv hw heq hA hB
  · intro p
    exact (natDegree_derivative_le p).trans (Nat.sub_le ..)
  · intro p
    letI : Differential (RatFunc K) := ⟨innerD K⟩
    change (Differential.mapCoeffs p).natDegree ≤ p.natDegree
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [Differential.coeff_mapCoeffs, coeff_eq_zero_of_natDegree_lt hn, map_zero]
  · intro p hp
    exact derivative_of_natDegree_zero hp


private def biCoeff (K : Type*) [Field K] : MvPolynomial (Fin 1) K →ₐ[K] RatFunc K :=
  (IsScalarTower.toAlgHom K K[X] (RatFunc K)).comp
    (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toAlgHom

private def biPoly (K : Type*) [Field K] : MvPolynomial (Fin 2) K →ₐ[K] RR K :=
  (IsScalarTower.toAlgHom K (RatFunc K)[X] (RR K)).comp <|
    (Polynomial.mapAlgHom (biCoeff K)).comp (MvPolynomial.finSuccEquiv K 1).toAlgHom

private lemma biPoly_injective (K : Type*) [Field K] : Function.Injective (biPoly K) := by
  have hcoeff : Function.Injective (biCoeff K).toRingHom :=
    (RatFunc.algebraMap_injective K).comp (MvPolynomial.uniqueAlgEquiv K (Fin 1)).injective
  exact (RatFunc.algebraMap_injective _).comp <|
    (Polynomial.map_injective (biCoeff K).toRingHom hcoeff).comp (MvPolynomial.finSuccEquiv K 1).injective

private def biFrac (K : Type*) [Field K] :
    FractionRing (MvPolynomial (Fin 2) K) →ₐ[K] RR K :=
  IsFractionRing.liftAlgHom (biPoly_injective K)

private lemma biPoly_s (K : Type*) [Field K] : biPoly K (MvPolynomial.X 0) = sVar K := by
  change algebraMap (RatFunc K)[X] (RR K)
    ((MvPolynomial.finSuccEquiv K 1 (MvPolynomial.X 0)).map (biCoeff K).toRingHom) = _
  rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X]
  rfl

private lemma biPoly_t (K : Type*) [Field K] : biPoly K (MvPolynomial.X 1) = tVar K := by
  change algebraMap (RatFunc K)[X] (RR K)
    ((MvPolynomial.finSuccEquiv K 1 (MvPolynomial.X (0 : Fin 1).succ)).map
      (biCoeff K).toRingHom) = _
  rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
  change algebraMap (RatFunc K)[X] (RR K)
    (algebraMap (RatFunc K) (RatFunc K)[X] (biCoeff K (MvPolynomial.X 0))) = _
  rw [← IsScalarTower.algebraMap_apply (RatFunc K) (RatFunc K)[X] (RR K)]
  congr 1
  change algebraMap K[X] (RatFunc K)
    (MvPolynomial.uniqueAlgEquiv K (Fin 1) (MvPolynomial.X 0)) = RatFunc.X
  simp [MvPolynomial.uniqueAlgEquiv]

private lemma biFrac_poly (K : Type*) [Field K] (p : MvPolynomial (Fin 2) K) :
    biFrac K (algebraMap _ (FractionRing (MvPolynomial (Fin 2) K)) p) = biPoly K p := by
  simp [biFrac]

private lemma deriv_kills_third {L : Type*} [Field L] [CharZero L] [Algebra ℤ L]
    (D : Derivation ℤ L L) {u v w : L} (hu : u ^ 6 + 1 ≠ 0) (hw : w ≠ 0)
    (he : (u ^ 6 + 1) * w ^ 3 = v ^ 6 + 1) (hDu : D u = 0) (hDv : D v = 0) :
    D w = 0 := by
  have h := congrArg D he
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, Derivation.map_one_eq_zero,
    nsmul_eq_mul, smul_eq_mul, hDu, hDv, mul_zero, add_zero] at h
  have h3 : ((3 : ℕ) : L) ≠ 0 := by norm_num
  have hprod := (mul_eq_zero.mp h).resolve_left hu
  have hpow := (mul_eq_zero.mp hprod).resolve_left h3
  exact (mul_eq_zero.mp hpow).resolve_left (pow_ne_zero _ hw)

open OMA.S_mo_378817 (f)

private abbrev surfaceIdeal (K : Type) [Field K] : Ideal (MvPolynomial (Fin 3) K) :=
  Ideal.span {f K}

private abbrev coord (K : Type) [Field K] := MvPolynomial (Fin 3) K ⧸ surfaceIdeal K

private abbrev qm (K : Type) [Field K] := Ideal.Quotient.mkₐ K (surfaceIdeal K)

private abbrev fracCoord (K : Type) [Field K] := FractionRing (coord K)

private def imagePoly (K : Type) [Field K] (g : fracCoord K →ₐ[K] RR K) :
    MvPolynomial (Fin 3) K →ₐ[K] RR K :=
  (g.comp (IsScalarTower.toAlgHom K (coord K) (fracCoord K))).comp (qm K)

open scoped nonZeroDivisors in
private lemma deriv_kills_image (K : Type) [Field K] (g : fracCoord K →ₐ[K] RR K)
    (D : Derivation ℤ (RR K) (RR K)) (hconst : ∀ x : K, D (algebraMap K (RR K) x) = 0)
    (hX : ∀ i : Fin 3, D (imagePoly K g (MvPolynomial.X i)) = 0) (z : fracCoord K) :
    D (g z) = 0 := by
  have hpoly (p : MvPolynomial (Fin 3) K) : D (imagePoly K g p) = 0 := by
    induction p using MvPolynomial.induction_on with
    | C x => rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, hconst]
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | mul_X p i hp => rw [map_mul, Derivation.leibniz, hp, hX i, smul_zero, smul_zero, add_zero]
  obtain ⟨a, b, hab⟩ := IsLocalization.exists_mk'_eq (coord K)⁰ z
  have h := IsLocalization.mk'_spec (fracCoord K) a b
  rw [hab] at h
  have hb : IsUnit (g (algebraMap (coord K) (fracCoord K) b)) :=
    (IsLocalization.map_units (fracCoord K) b).map g.toMonoidHom
  have hz := congrArg g h
  rw [map_mul] at hz
  have hz' := congrArg D hz
  rw [Derivation.leibniz] at hz'
  obtain ⟨p, hp⟩ := Ideal.Quotient.mkₐ_surjective K (surfaceIdeal K) a
  obtain ⟨q, hq⟩ := Ideal.Quotient.mkₐ_surjective K (surfaceIdeal K) (b : coord K)
  have ha0 : D (g (algebraMap (coord K) (fracCoord K) a)) = 0 := hp ▸ hpoly p
  have hb0 : D (g (algebraMap (coord K) (fracCoord K) b)) = 0 := hq ▸ hpoly q
  rw [ha0, hb0, smul_zero, zero_add, smul_eq_mul] at hz'
  exact (mul_eq_zero.mp hz').resolve_left hb.ne_zero

private lemma surface_nonzero (K : Type) [Field K] [CharZero K] :
    qm K (MvPolynomial.X 0 ^ 6 + 1) ≠ 0 ∧ qm K (MvPolynomial.X 2) ≠ 0 := by
  let ev : MvPolynomial (Fin 3) K →ₐ[K] K := MvPolynomial.aeval (fun _ => (1 : K))
  have hk : surfaceIdeal K ≤ RingHom.ker ev.toRingHom := by
    apply (Ideal.span_singleton_le_iff_mem (RingHom.ker ev.toRingHom)).mpr
    change ev (f K) = 0
    simp [ev, f]
  constructor
  · intro h
    have h' := hk (Ideal.Quotient.eq_zero_iff_mem.mp h)
    change ev (MvPolynomial.X 0 ^ 6 + 1) = 0 at h'
    norm_num [ev] at h'
  · intro h
    have h' := hk (Ideal.Quotient.eq_zero_iff_mem.mp h)
    change ev (MvPolynomial.X 2) = 0 at h'
    simp [ev] at h'

private lemma no_equiv (K : Type) [Field K] [CharZero K]
    (e : fracCoord K ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K)) : False := by
  let g := (biFrac K).comp e.toAlgHom
  let j := imagePoly K g
  let u := j (MvPolynomial.X 0)
  let v := j (MvPolynomial.X 1)
  let w := j (MvPolynomial.X 2)
  have hj : j (f K) = 0 := by
    have hq : qm K (f K) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    simp [j, imagePoly, hq]
  have heq : (u ^ 6 + 1) * w ^ 3 = v ^ 6 + 1 := by
    apply sub_eq_zero.mp
    simpa only [f, map_add, map_sub, map_mul, map_pow, map_one] using hj
  have hg : Function.Injective g := (biFrac K).injective.comp e.injective
  have hjnz (p : MvPolynomial (Fin 3) K) (h : qm K p ≠ 0) : j p ≠ 0 := by
    intro hp
    apply h
    apply IsFractionRing.injective (coord K) (fracCoord K)
    apply hg
    rw [map_zero (algebraMap (coord K) (fracCoord K)), map_zero g]
    exact hp
  have hu : u ^ 6 + 1 ≠ 0 := by
    simpa only [map_add, map_pow, map_one] using hjnz _ (surface_nonzero K).1
  have hw : w ≠ 0 := hjnz _ (surface_nonzero K).2
  have hv : v ^ 6 + 1 ≠ 0 := heq ▸ mul_ne_zero hu (pow_ne_zero _ hw)
  have sech {x : RR K} (h : x ^ 6 + 1 ≠ 0) : x.num ^ 6 + x.denom ^ 6 ≠ 0 := by
    intro hz
    have h' := sixth x
    rw [hz, map_zero] at h'
    exact (mul_ne_zero h (pow_ne_zero _ (RatFunc.algebraMap_ne_zero
      (RatFunc.denom_ne_zero x)))) h'.symm
  obtain ⟨r, hud, hvd, hua, hva⟩ := choice_chart (K := K) u v (sech hu) (sech hv)
  let m := (mob (algebraMap K (RatFunc K) r)).restrictScalars K
  let U := m u
  let V := m v
  let W := m w
  have hmi : Function.Injective m := m.toRingHom.injective
  have hU : U ^ 6 + 1 ≠ 0 := by
    simpa only [map_add, map_pow, map_one, map_zero] using hmi.ne hu
  have hV : V ^ 6 + 1 ≠ 0 := by
    simpa only [map_add, map_pow, map_one, map_zero] using hmi.ne hv
  have hW : W ≠ 0 := by simpa only [map_zero] using hmi.ne hw
  have hUVW : (U ^ 6 + 1) * W ^ 3 = V ^ 6 + 1 := by
    simpa only [map_mul, map_add, map_pow, map_one] using congrArg m heq
  have hjac := poly_bracket_vanishes K U V W hU hV hW hUVW
    (mob_good_degree _ _ hud hua) (mob_good_degree _ _ hvd hva)
  have hgen (D : Derivation ℤ (RR K) (RR K))
      (hc : ∀ x : K, D (algebraMap K (RR K) x) = 0) (hdu : D U = 0) (hdv : D V = 0) :
      D (sVar K) = 0 ∧ D (tVar K) = 0 := by
    have hdw := deriv_kills_third D hU hW hUVW hdu hdv
    have hk (z : fracCoord K) : D ((m.comp g) z) = 0 := by
      apply deriv_kills_image K (m.comp g) D hc ?_ z
      intro i
      fin_cases i
      · exact hdu
      · exact hdv
      · exact hdw
    have hm (i : Fin 2) : D (m (biPoly K (MvPolynomial.X i))) = 0 := by
      obtain ⟨z, hz⟩ := e.surjective
        (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
          (MvPolynomial.X i))
      have h := hk z
      change D (m (biFrac K (e z))) = 0 at h
      rwa [hz, biFrac_poly] at h
    have hs := hm 0
    rw [biPoly_s] at hs
    change D (mob (algebraMap K (RatFunc K) r) (sVar K)) = 0 at hs
    rw [mob_X, ← IsScalarTower.algebraMap_apply K (RatFunc K) (RR K), map_add, hc,
      zero_add, Derivation.leibniz_inv, smul_eq_mul] at hs
    have ht := hm 1
    rw [biPoly_t] at ht
    change D (mob (algebraMap K (RatFunc K) r)
      (algebraMap (RatFunc K) (RR K) RatFunc.X)) = 0 at ht
    rw [AlgHom.commutes] at ht
    exact ⟨(mul_eq_zero.mp hs).resolve_left (neg_ne_zero.mpr
      (pow_ne_zero _ (inv_ne_zero RatFunc.X_ne_zero))), ht⟩
  have hs0 (z : RR K) (hzU : bracket (dS K) (dT K) U z = 0)
      (hzV : bracket (dS K) (dT K) V z = 0) : dS K z = 0 := by
    let D := dT K z • dS K - dS K z • dT K
    have h (x : RR K) : D x = bracket (dS K) (dT K) x z := by
      simp only [D, Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul, bracket]
      ring
    have hc (x : K) : D (algebraMap K (RR K) x) = 0 := by
      rw [h, bracket, dS_const, dT_const, zero_mul, zero_mul, sub_self]
    have ht := (hgen D hc ((h U).trans hzU) ((h V).trans hzV)).2
    rw [h, bracket, dS_coeff, dT_coeff, innerD_X, map_one, zero_mul, one_mul,
      zero_sub, neg_eq_zero] at ht
    exact ht
  have huu : bracket (dS K) (dT K) U U = 0 := by unfold bracket; ring
  have hvv : bracket (dS K) (dT K) V V = 0 := by unfold bracket; ring
  have hvu : bracket (dS K) (dT K) V U = 0 := by
    unfold bracket at hjac ⊢
    linear_combination -hjac
  have h := (hgen (dS K) (dS_const K) (hs0 U huu hvu) (hs0 V hjac hvv)).1
  exact one_ne_zero ((dS_s K).symm.trans h)

end OMA.Surface378817

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_378817.main) := by
  intro h
  let K := AlgebraicClosure ℚ
  have h0 : ringChar K = 0 := ringChar.eq_zero
  obtain ⟨e⟩ := h K (by rw [h0]; decide) (by rw [h0]; decide)
  exact OMA.Surface378817.no_equiv K e
