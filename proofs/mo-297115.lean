import OMAStatements.S_mo_297115

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Polynomial PowerSeries TensorProduct

universe u

namespace Mo297115
private lemma desura {A : Type*} [Semiring A] [Nontrivial A] (d : ℕ) (f : ℕ → A) :
    (∑ i ∈ Finset.range d, Polynomial.monomial i (f i) : A[X]).degree <
      (Polynomial.X ^ d : A[X]).degree := by
  rw [Polynomial.degree_X_pow]
  have haux : ∀ m ≤ d,
      (∑ i ∈ Finset.range m, Polynomial.monomial i (f i) : A[X]).degree < (d : WithBot ℕ) := by
    intro m hm
    induction m with
    | zero => simp
    | succ k ih =>
      have hkd : k < d := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hm
      rw [Finset.sum_range_succ]
      refine (Polynomial.degree_add_le _ _).trans_lt (max_lt (ih hkd.le) ?_)
      exact (Polynomial.degree_monomial_le k (f k)).trans_lt (WithBot.coe_lt_coe.mpr hkd)
  exact haux d le_rfl
private lemma moeqX {A : Type*} [Semiring A] {P : A[X]} (hP : P.Monic) {d : ℕ} (hd : P.natDegree = d) :
    P = Polynomial.X ^ d + ∑ i ∈ Finset.range d, Polynomial.monomial i (P.coeff i) := by
  ext k
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  by_cases hkd : k = d
  · rw [if_pos hkd, if_neg (by omega), add_zero, hkd, ← hd]; exact hP.leadingCoeff
  · rw [if_neg hkd, zero_add]
    by_cases hlt : k < d
    · rw [if_pos hlt]
    · rw [if_neg hlt]; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
private lemma coXad {A : Type*} [CommSemiring A] {d : ℕ} (hd : 0 < d) (c : A) :
    ((Polynomial.X + Polynomial.C c : A[X]) ^ d).coeff (d - 1) = (d : A) * c := by
  rcases d with _ | k
  · omega
  · clear hd
    simp only [Nat.add_one_sub_one]
    induction k with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_X, ih, Polynomial.coeff_mul_C]
      have hlc : ((Polynomial.X + Polynomial.C c : A[X]) ^ (m + 1)).coeff (m + 1) = 1 := by
        clear ih
        induction m with
        | zero => simp
        | succ j ihj =>
          rw [pow_succ, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_X, ihj, Polynomial.coeff_mul_C, Polynomial.coeff_eq_zero_of_natDegree_lt
              (by
                have h1 : (Polynomial.X + Polynomial.C c : A[X]).natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans
                    (max_le Polynomial.natDegree_X_le (by rw [Polynomial.natDegree_C]; exact Nat.zero_le 1))
                exact (Polynomial.natDegree_pow_le.trans (le_trans (Nat.mul_le_mul_left (j + 1) h1) (Nat.mul_one _).le)).trans_lt
                  (Nat.lt_succ_self _)),
            zero_mul, add_zero]
      have hcast : ((m + 1 + 1 : ℕ) : A) * c = (m : A) * c + c + c := by
        rw [Nat.cast_succ, Nat.cast_succ, add_mul, add_mul, one_mul]
      rw [hlc, one_mul, hcast, Nat.cast_succ, add_mul, one_mul]
structure BK : Type u where
  val : ℚ
noncomputable def ba : BK ≃ ℚ where
  toFun x := x.val
  invFun q := ⟨q⟩
  left_inv _ := rfl
  right_inv _ := rfl
noncomputable instance : Field BK := ba.field
noncomputable def ba1 : BK ≃+* ℚ := ba.ringEquiv
instance : CharZero BK :=
  ⟨fun a b hab => Nat.cast_injective (by
    have := congr_arg ba1 hab
    rwa [map_natCast, map_natCast] at this)⟩
lemma banois (q : BK) : q ^ 2 ≠ (2 : BK) := by
  intro hq
  have h2 : (ba1 q) ^ 2 = (2 : ℚ) := by
    have := congr_arg ba1 hq
    rwa [map_pow, map_ofNat] at this
  set r : ℚ := ba1 q
  have hr : (r : ℝ) ^ 2 = (2 : ℝ) := by exact_mod_cast h2
  have hne : |(r : ℝ)| = Real.sqrt 2 := by rw [← Real.sqrt_sq_eq_abs, hr]
  rcases abs_cases (r : ℝ) with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact irrational_sqrt_two ⟨r, by simpa [h1] using hne⟩
  · exact irrational_sqrt_two ⟨-r, by simpa [h1] using hne⟩
lemma twoU (R : Type*) [CommRing R] [Algebra BK R] : IsUnit (2 : R) := by
  have h2 : (2 : BK) ≠ 0 := by norm_num
  rw [← map_ofNat (algebraMap BK R) 2]
  exact (IsUnit.mk0 (2 : BK) h2).map (algebraMap BK R)
abbrev Poly2 : Type u := MvPolynomial (Fin 2) BK
abbrev FK : Type u := FractionRing Poly2
noncomputable def varU : Poly2 := MvPolynomial.X 0
noncomputable def varV : Poly2 := MvPolynomial.X 1
noncomputable def uK : FK := algebraMap Poly2 FK varU
noncomputable def vK : FK := algebraMap Poly2 FK varV
lemma poin : Function.Injective (algebraMap Poly2 FK) := IsFractionRing.injective Poly2 FK
lemma vaneze : varU ≠ (0 : Poly2) := MvPolynomial.X_ne_zero 0
lemma van1 : varV ≠ (0 : Poly2) := MvPolynomial.X_ne_zero 1
lemma pomane {p : Poly2} (hp : p ≠ 0) : algebraMap Poly2 FK p ≠ 0 :=
  fun h => hp (poin (h.trans (map_zero _).symm))
lemma uKneze : uK ≠ 0 := pomane vaneze
lemma vKneze : vK ≠ 0 := pomane van1
lemma fufg : IntermediateField.FG (⊤ : IntermediateField BK FK) := by
  classical
  refine ⟨{uK, vK}, le_antisymm le_top ?_⟩
  rintro z -
  let L := IntermediateField.adjoin BK ({uK, vK} : Set FK)
  have hpoly : ∀ p : Poly2, algebraMap Poly2 FK p ∈ L := fun p => by
    induction p using MvPolynomial.induction_on with
    | C c =>
      change algebraMap BK FK c ∈ L
      exact L.algebraMap_mem c
    | add a b ha hb => rw [RingHom.map_add]; exact L.add_mem ha hb
    | mul_X a i ha =>
      rw [RingHom.map_mul]
      refine L.mul_mem ha (IntermediateField.subset_adjoin BK _ ?_)
      fin_cases i
      · exact Set.mem_insert uK {vK}
      · exact Set.mem_insert_of_mem uK rfl
  rcases IsFractionRing.div_surjective (A := Poly2) z with ⟨a, b, _, rfl⟩
  have hset : (({uK, vK} : Finset FK) : Set FK) = {uK, vK} := by simp
  rw [hset]; exact L.div_mem (hpoly a) (hpoly b)
noncomputable def eval0 : Poly2 →ₐ[BK] BK := MvPolynomial.aeval (0 : Fin 2 → BK)
noncomputable def or : Ideal Poly2 := RingHom.ker eval0.toRingHom
instance originIdeal_isPrime : or.IsPrime := RingHom.ker_isPrime eval0.toRingHom
lemma poneze {q : Poly2} (hq : eval0 q ≠ 0) : q ≠ 0 :=
  fun h => hq (by rw [h, map_zero])
lemma pom1 {q : Poly2} (hq : eval0 q ≠ 0) :
    algebraMap Poly2 FK q ≠ 0 :=
  pomane (poneze hq)
noncomputable def locA : Subalgebra BK FK where
  carrier := {z : FK | ∃ p q : Poly2, eval0 q ≠ 0 ∧
    z = algebraMap Poly2 FK p / algebraMap Poly2 FK q}
  mul_mem' := by
    rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
    refine ⟨p₁ * p₂, q₁ * q₂, by rw [map_mul]; exact mul_ne_zero hq₁ hq₂, ?_⟩
    rw [RingHom.map_mul, RingHom.map_mul, div_mul_div_comm]
  one_mem' := ⟨1, 1, by simp [eval0], by simp⟩
  add_mem' := by
    rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
    have hq₁F := pom1 hq₁
    have hq₂F := pom1 hq₂
    refine ⟨p₁ * q₂ + q₁ * p₂, q₁ * q₂, by rw [map_mul]; exact mul_ne_zero hq₁ hq₂, ?_⟩
    rw [div_add_div _ _ hq₁F hq₂F, (algebraMap Poly2 FK).map_add, (algebraMap Poly2 FK).map_mul, (algebraMap Poly2 FK).map_mul, (algebraMap Poly2 FK).map_mul]
  zero_mem' := ⟨0, 1, by simp [eval0], by simp⟩
  algebraMap_mem' c := ⟨MvPolynomial.C c, 1, by simp [eval0], by
    rw [RingHom.map_one, div_one]; rfl⟩
noncomputable def pToA : Poly2 →+* locA where
  toFun p := ⟨algebraMap Poly2 FK p, p, 1, by simp [eval0], by simp⟩
  map_one' := Subtype.ext (RingHom.map_one (algebraMap Poly2 FK))
  map_mul' a b := Subtype.ext (RingHom.map_mul (algebraMap Poly2 FK) a b)
  map_zero' := Subtype.ext (RingHom.map_zero (algebraMap Poly2 FK))
  map_add' a b := Subtype.ext (RingHom.map_add (algebraMap Poly2 FK) a b)
noncomputable instance localA_polyAlgebra : Algebra Poly2 locA := pToA.toAlgebra
instance localA_isLoc : IsLocalization.AtPrime locA or where
  map_units := by
    rintro ⟨q, hq⟩
    have hq0 : eval0 q ≠ 0 := hq
    have hqF := pom1 hq0
    exact ⟨⟨pToA q, ⟨(algebraMap Poly2 FK q)⁻¹, 1, q, hq0, by simp [one_div]⟩,
      Subtype.ext (mul_inv_cancel₀ hqF), Subtype.ext (inv_mul_cancel₀ hqF)⟩, rfl⟩
  surj := by
    rintro ⟨_, p, q, hq, rfl⟩
    exact ⟨(p, ⟨q, hq⟩), Subtype.ext (div_mul_cancel₀ _ (pom1 hq))⟩
  exists_of_eq hxy := ⟨1, by rw [poin (congr_arg Subtype.val hxy)]⟩
instance localA_isLocalRing : IsLocalRing locA := IsLocalization.AtPrime.isLocalRing locA or
lemma lois : IsIntegrallyClosed locA := by
  have : IsFractionRing locA FK :=
    { map_units := fun ⟨y, hy⟩ =>
        IsUnit.mk0 y.1 (fun h => mem_nonZeroDivisors_iff_ne_zero.mp hy (Subtype.ext h))
      surj := fun z => by
        rcases IsFractionRing.div_surjective (A := Poly2) z with ⟨a, b, hb, rfl⟩
        have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
        have hbA : pToA b ≠ 0 := fun h =>
          hb0 (poin ((congr_arg Subtype.val h).trans (map_zero _).symm))
        exact ⟨(pToA a, ⟨pToA b, mem_nonZeroDivisors_iff_ne_zero.mpr hbA⟩), div_mul_cancel₀ _ (pomane hb0)⟩
      exists_of_eq := fun h => ⟨1, Subtype.ext (by change (1 : FK) * _ = 1 * _; rw [one_mul, one_mul]; exact h)⟩ }
  rw [isIntegrallyClosed_iff FK]
  rintro z ⟨P, hPmon, hPz⟩
  let d := P.natDegree
  have hcd : ∀ i, ∃ (a : Poly2) (b : Poly2), eval0 b ≠ 0 ∧
      (P.coeff i).1 = algebraMap Poly2 FK a / algebraMap Poly2 FK b :=
    fun i => (P.coeff i).2
  choose af bf hbf0 hbf using hcd
  let s : Poly2 := ∏ i ∈ Finset.range d, bf i
  have hs0 : eval0 s ≠ 0 := by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun i _ => hbf0 i
  have hsF := pom1 hs0
  let Q : Poly2[X] := Polynomial.X ^ d + ∑ i ∈ Finset.range d, Polynomial.monomial i
      (af i * (∏ j ∈ (Finset.range d).erase i, bf j) * s ^ (d - 1 - i))
  have hQdeg : (∑ i ∈ Finset.range d, Polynomial.monomial i
      (af i * (∏ j ∈ (Finset.range d).erase i, bf j) * s ^ (d - 1 - i)) : Poly2[X]).degree <
      (Polynomial.X ^ d : Poly2[X]).degree :=
    desura d _
  have hQmon : Q.Monic := Polynomial.Monic.add_of_left (Polynomial.monic_X_pow d) hQdeg
  have hQev : Polynomial.aeval (algebraMap Poly2 FK s * z) Q = 0 := by
    simp only [Q, map_add, map_pow, Polynomial.aeval_X, map_sum, Polynomial.aeval_monomial]
    have hPev : z ^ d + ∑ i ∈ Finset.range d, (P.coeff i).1 * z ^ i = 0 := by
      have hsp : P = Polynomial.X ^ d + ∑ i ∈ Finset.range d,
          Polynomial.monomial i (P.coeff i) :=
        moeqX hPmon rfl
      have := hPz
      conv_lhs at this => rw [hsp]
      simpa [Polynomial.eval₂_add, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial] using this
    have hterm : ∀ i ∈ Finset.range d, algebraMap Poly2 FK (af i * (∏ j ∈ (Finset.range d).erase i, bf j) * s ^ (d - 1 - i)) * (algebraMap Poly2 FK s * z) ^ i =
        (algebraMap Poly2 FK s) ^ d * ((P.coeff i).1 * z ^ i) := by
      intro i hi
      have hilt : i < d := Finset.mem_range.mp hi
      have hs_sp : s = bf i * ∏ j ∈ (Finset.range d).erase i, bf j := (Finset.mul_prod_erase _ _ hi).symm
      have hbiF := pom1 (hbf0 i)
      have hexp : 1 + (d - 1 - i) + i = d := by omega
      rw [hbf i, map_mul, map_mul, map_pow, mul_pow]
      calc algebraMap Poly2 FK (af i) *
              algebraMap Poly2 FK (∏ j ∈ (Finset.range d).erase i, bf j) *
              algebraMap Poly2 FK s ^ (d - 1 - i) *
              (algebraMap Poly2 FK s ^ i * z ^ i)
          = (algebraMap Poly2 FK (bf i) * algebraMap Poly2 FK (∏ j ∈ (Finset.range d).erase i, bf j)) * algebraMap Poly2 FK s ^ (d - 1 - i) * algebraMap Poly2 FK s ^ i *
              ((algebraMap Poly2 FK (af i) / algebraMap Poly2 FK (bf i)) * z ^ i) := by
                field_simp [hbiF]
        _ = algebraMap Poly2 FK s ^ (1 + (d - 1 - i) + i) *
              ((algebraMap Poly2 FK (af i) / algebraMap Poly2 FK (bf i)) * z ^ i) := by
                rw [← map_mul, ← hs_sp, pow_add, pow_add, pow_one]
        _ = _ := by rw [hexp]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, mul_pow, ← mul_add, hPev, mul_zero]
  rcases IsIntegrallyClosed.isIntegral_iff.mp ⟨Q, hQmon, hQev⟩ with ⟨p, hp⟩
  refine ⟨⟨z, p, s, hs0, (eq_div_iff hsF).mpr (by rw [mul_comm]; exact hp.symm)⟩, rfl⟩
noncomputable def evalA : locA →+* BK :=
  IsLocalization.lift (M := or.primeCompl) (g := eval0.toRingHom)
    (fun ⟨_, hq⟩ => IsUnit.mk0 _ hq)
lemma evpo (p : Poly2) : evalA (pToA p) = eval0 p :=
  IsLocalization.lift_eq (M := or.primeCompl) _ p
lemma memalo (a : locA) :
    a ∈ IsLocalRing.maximalIdeal locA ↔ evalA a = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  refine ⟨fun hnu => by_contra fun hev => hnu ?_, fun hev hu => (hu.map evalA).ne_zero hev⟩
  rcases a with ⟨_, p, q, hq, rfl⟩
  have ha_eq : (⟨algebraMap Poly2 FK p / algebraMap Poly2 FK q,
      p, q, hq, rfl⟩ : locA) * pToA q = pToA p :=
    Subtype.ext (div_mul_cancel₀ _ (pom1 hq))
  have hp0 : eval0 p ≠ 0 := by
    rw [← evpo, ← ha_eq, map_mul, evpo]; exact mul_ne_zero hev hq
  have hpF := pom1 hp0
  have hqF := pom1 hq
  exact ⟨⟨_, ⟨algebraMap Poly2 FK q / algebraMap Poly2 FK p, q, p, hp0, rfl⟩,
    Subtype.ext ((div_mul_div_cancel₀ hqF).trans (div_self hpF)),
    Subtype.ext ((div_mul_div_cancel₀ hpF).trans (div_self hqF))⟩, rfl⟩
noncomputable def uA : locA := pToA varU
lemma evuA : evalA uA = 0 := by rw [uA, evpo]; simp [eval0, varU]
lemma prva : Prime varU := by
  let evU0 : Poly2 →ₐ[BK] BK[X] :=
    MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then 0 else Polynomial.X)
  have hker : ∀ p : Poly2, evU0 p = 0 ↔ varU ∣ p := fun p => by
    refine ⟨fun hp => ?_, fun ⟨t, ht⟩ => by simp [ht, evU0, varU]⟩
    let liftV : BK[X] →ₐ[BK] Poly2 := Polynomial.aeval varV
    have hdecomp : ∀ r : Poly2, varU ∣ r - liftV (evU0 r) := fun r => by
      induction r using MvPolynomial.induction_on with
      | C c => simp [evU0, liftV]
      | add a b ha hb =>
        rw [map_add, map_add, add_sub_add_comm]; exact dvd_add ha hb
      | mul_X a i ha =>
        fin_cases i
        · change varU ∣ a * varU - liftV (evU0 (a * varU)); simp [evU0, varU]
        · change varU ∣ a * varV - liftV (evU0 (a * varV))
          have hmv : liftV (evU0 (a * varV)) = liftV (evU0 a) * varV := by
            simp [evU0, varV, liftV]
          rw [hmv, ← sub_mul]; exact dvd_mul_of_dvd_left ha varV
    simpa [hp] using hdecomp p
  refine ⟨vaneze, fun hu => ?_, fun a b hab => ?_⟩
  · have := (hu.map evU0.toRingHom).ne_zero; simp [evU0, varU] at this
  · have : evU0 a * evU0 b = 0 := by rw [← map_mul]; exact (hker _).mpr hab
    exact (mul_eq_zero.mp this).imp (hker a).mp (hker b).mp
lemma locA_no (r c w z : locA) (hrw : r ^ 2 * w = 2 * uA ^ 2)
    (hcw : 1 - c ^ 2 * w = 2 * uA ^ 2 * z) : False := by
  have hvarU_prime : Prime varU := prva
  have hdvd : uA ∣ r := by
    rcases r.2 with ⟨pr, qr, hqr0, hr'⟩
    rcases w.2 with ⟨pw, qw, hqw0, hw'⟩
    have hqrF := pom1 hqr0
    have hqwF := pom1 hqw0
    have h1 : (algebraMap Poly2 FK pr / algebraMap Poly2 FK qr) ^ 2 * (algebraMap Poly2 FK pw / algebraMap Poly2 FK qw) =
        2 * (algebraMap Poly2 FK varU) ^ 2 := by
      have hval : r.1 ^ 2 * w.1 = 2 * (uA : FK) ^ 2 := congr_arg Subtype.val hrw
      rw [hr', hw'] at hval; exact hval
    have hpoly : pr ^ 2 * pw = 2 * varU ^ 2 * (qr ^ 2 * qw) := by
      apply poin
      simp only [map_mul, map_pow, map_ofNat]
      field_simp [hqrF, hqwF] at h1
      linear_combination h1
    have hu_dvd : varU ∣ pr ^ 2 * pw := ⟨2 * varU * (qr ^ 2 * qw), by rw [hpoly]; ring⟩
    have hnot_pw : ¬ varU ∣ pw := by
      rintro ⟨t, rfl⟩
      have hcw1 : evalA c ^ 2 * evalA w = 1 := by
        have := congr_arg evalA hcw
        simp only [map_sub, map_one, map_mul, map_pow, map_ofNat, evuA] at this
        linear_combination -this
      have hw_mul : w * pToA qw = pToA (varU * t) :=
        Subtype.ext (by change w.1 * _ = _; rw [hw']; exact div_mul_cancel₀ _ hqwF)
      have hw0 : evalA w = 0 := by
        have := congr_arg evalA hw_mul
        rw [map_mul, evpo, evpo, map_mul] at this
        have hv0 : eval0 varU = 0 := by simp [eval0, varU]
        rw [hv0, zero_mul] at this
        exact (mul_eq_zero.mp this).resolve_right hqw0
      rw [hw0, mul_zero] at hcw1; exact zero_ne_one hcw1
    rcases hvarU_prime.dvd_of_dvd_pow
      ((hvarU_prime.dvd_or_dvd hu_dvd).resolve_right hnot_pw) with ⟨pr₀, rfl⟩
    refine ⟨⟨algebraMap Poly2 FK pr₀ / algebraMap Poly2 FK qr, pr₀, qr, hqr0, rfl⟩,
      Subtype.ext ?_⟩
    change r.1 = algebraMap Poly2 FK varU * _
    rw [hr', map_mul, mul_div_assoc]
  rcases hdvd with ⟨r₀, rfl⟩
  have huA0 : uA ≠ 0 := fun h => uKneze (congr_arg Subtype.val h)
  have hr₀w : r₀ ^ 2 * w = 2 := mul_left_cancel₀ (pow_ne_zero 2 huA0) (by
    linear_combination hrw)
  have hrel : 2 * c ^ 2 = r₀ ^ 2 * (1 - 2 * uA ^ 2 * z) := by
    rw [← hcw]; linear_combination c ^ 2 * hr₀w.symm
  have hev := congr_arg evalA hrel
  simp only [map_mul, map_pow, map_sub, map_one, map_ofNat, evuA] at hev
  have hev' : 2 * evalA c ^ 2 = evalA r₀ ^ 2 := by linear_combination hev
  have hc0 : evalA c ≠ 0 := fun h0 => by
    have := congr_arg evalA hcw; simp [h0, evuA] at this
  exact banois (evalA r₀ / evalA c) (by
    rw [div_pow, ← hev', mul_div_cancel_right₀ _ (pow_ne_zero 2 hc0)])
abbrev BigPoly : Type u := MvPolynomial (ULift.{u} ℝ) BK
abbrev BigFrac : Type u := FractionRing BigPoly
abbrev CF : Type u := AlgebraicClosure BigFrac
instance : CharZero CF := by
  have : CharZero BigPoly := charZero_of_injective_algebraMap (MvPolynomial.C_injective _ _)
  have : CharZero BigFrac := charZero_of_injective_algebraMap (IsFractionRing.injective BigPoly BigFrac)
  exact charZero_of_injective_algebraMap (algebraMap BigFrac CF).injective
lemma exsqtw : ∃ s2 : CF, s2 ^ 2 = 2 :=
  IsAlgClosed.exists_pow_nat_eq (2 : CF) (by norm_num : 0 < 2)
lemma extrov (seq : ℕ → CF.{u}) :
    ∃ γ : CF, ∀ P : (Subfield.closure (Set.range seq))[X],
      Polynomial.eval₂ (Subfield.closure (Set.range seq)).subtype γ P = 0 → P = 0 := by
  classical
  let gen : ULift.{u} ℝ → CF :=
    fun r => algebraMap BigFrac CF (algebraMap BigPoly BigFrac (MvPolynomial.X r))
  have hclear_alg : ∀ (R₀ K₀ L₀ : Type u) [CommRing R₀] [IsDomain R₀] [Field K₀] [Field L₀]
      [Algebra R₀ K₀] [IsFractionRing R₀ K₀] (j : K₀ →+* L₀) (x : L₀) (P : K₀[X]),
      P ≠ 0 → Polynomial.eval₂ j x P = 0 →
      ∃ Q : R₀[X], Q ≠ 0 ∧ Polynomial.eval₂ (j.comp (algebraMap R₀ K₀)) x Q = 0 := by
    intro R₀ K₀ L₀ _ _ _ _ _ _ j x P hP0 hPx
    have hcd : ∀ i, ∃ (a : R₀) (b : nonZeroDivisors R₀),
        algebraMap R₀ K₀ a / algebraMap R₀ K₀ b.1 = P.coeff i := fun i => by
      rcases IsFractionRing.div_surjective (A := R₀) (P.coeff i) with ⟨a, b, hb, hab⟩
      exact ⟨a, ⟨b, hb⟩, hab⟩
    choose af bf hbf using hcd
    let d := P.natDegree + 1
    let s : R₀ := ∏ i ∈ Finset.range d, (bf i).1
    have hs0 : s ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
      mem_nonZeroDivisors_iff_ne_zero.mp (bf i).2
    let Q : R₀[X] := ∑ i ∈ Finset.range d, Polynomial.monomial i (af i * ∏ j ∈ (Finset.range d).erase i, (bf j).1)
    have hQmap : Q.map (algebraMap R₀ K₀) = Polynomial.C (algebraMap R₀ K₀ s) * P := by
      ext i
      simp only [Q, Polynomial.map_sum, Polynomial.map_monomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range, Polynomial.coeff_C_mul]
      split_ifs with hi
      · have hsp : s = (bf i).1 * ∏ j ∈ (Finset.range d).erase i, (bf j).1 := (Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hi)).symm
        have hbi : algebraMap R₀ K₀ (bf i).1 ≠ 0 := fun h =>
          mem_nonZeroDivisors_iff_ne_zero.mp (bf i).2
            (IsFractionRing.injective R₀ K₀ (h.trans (map_zero _).symm))
        rw [← hbf i, hsp, map_mul, map_mul]
        field_simp [hbi]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    have hQ0 : Q ≠ 0 := fun h => by
      rw [h, Polynomial.map_zero] at hQmap
      have hsK : algebraMap R₀ K₀ s ≠ 0 := fun h0 =>
        hs0 (IsFractionRing.injective R₀ K₀ (h0.trans (map_zero _).symm))
      exact hP0 ((mul_eq_zero.mp hQmap.symm).resolve_left (Polynomial.C_ne_zero.mpr hsK))
    refine ⟨Q, hQ0, ?_⟩
    rw [← Polynomial.eval₂_map, hQmap, Polynomial.eval₂_mul, hPx, mul_zero]
  let bpToCF : BigPoly →+* CF := (algebraMap BigFrac CF).comp (algebraMap BigPoly BigFrac)
  have hvars : ∀ x : CF, ∃ S : Finset (ULift.{u} ℝ),
      IsIntegral (IntermediateField.adjoin BK (gen '' (S : Set (ULift.{u} ℝ)))) x := by
    intro x
    rcases Algebra.IsAlgebraic.isAlgebraic (R := BigFrac) x with ⟨Px, hPx0, hPxx⟩
    rcases hclear_alg BigPoly BigFrac CF (algebraMap BigFrac CF) x Px hPx0
      (by rwa [← Polynomial.aeval_def]) with ⟨Q, hQ0, hQx⟩
    let S : Finset (ULift.{u} ℝ) :=
      (Finset.range (Q.natDegree + 1)).biUnion fun i => (Q.coeff i).vars
    let E : IntermediateField BK CF :=
      IntermediateField.adjoin BK (gen '' (S : Set (ULift.{u} ℝ)))
    have hmem : ∀ q : BigPoly, (q.vars : Set (ULift.{u} ℝ)) ⊆ (S : Set (ULift.{u} ℝ)) →
        bpToCF q ∈ E := by
      intro q hqv
      rw [q.as_sum, map_sum]
      refine E.sum_mem fun d hd => ?_
      rw [MvPolynomial.monomial_eq, map_mul]
      have hc : bpToCF (MvPolynomial.C (MvPolynomial.coeff d q)) ∈ E := E.algebraMap_mem _
      refine E.mul_mem hc ?_
      rw [Finsupp.prod, map_prod]
      refine E.prod_mem fun r hr => ?_
      rw [map_pow]
      have hrS : r ∈ (S : Set (ULift.{u} ℝ)) :=
        hqv (MvPolynomial.mem_vars _ |>.mpr ⟨d, hd, hr⟩)
      have hg : bpToCF (MvPolynomial.X r) ∈ E :=
        IntermediateField.subset_adjoin BK _ ⟨r, hrS, rfl⟩
      exact E.toSubalgebra.pow_mem hg (d r)
    have hcoeff : ∀ i, bpToCF (Q.coeff i) ∈ E := fun i => by
      by_cases hi : i < Q.natDegree + 1
      · exact hmem (Q.coeff i) fun r hr => Finset.mem_coe.mpr
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, hr⟩)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), RingHom.map_zero]
        exact E.zero_mem
    let QE : E[X] := ∑ i ∈ Finset.range (Q.natDegree + 1), Polynomial.monomial i ⟨_, hcoeff i⟩
    have hQinj : Function.Injective (bpToCF) := (algebraMap BigFrac CF).injective.comp (IsFractionRing.injective BigPoly BigFrac)
    have hQE_map : QE.map E.val.toRingHom = Q.map (bpToCF) := by
      ext i
      simp only [QE, Polynomial.map_sum, Polynomial.map_monomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range, Polynomial.coeff_map]
      split_ifs with hi
      · rfl
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), RingHom.map_zero]
    have hQE0 : QE ≠ 0 := fun h => by
      rw [h, Polynomial.map_zero] at hQE_map
      exact hQ0 (Polynomial.map_injective _ hQinj
        (hQE_map.symm.trans (Polynomial.map_zero _).symm))
    refine ⟨S, isAlgebraic_iff_isIntegral.mp ⟨QE, hQE0, ?_⟩⟩
    have h1 : Polynomial.aeval x QE = Polynomial.eval₂ (RingHom.id CF) x
        (QE.map E.val.toRingHom) := by rw [Polynomial.eval₂_map]; rfl
    rw [h1, hQE_map, Polynomial.eval₂_map, RingHom.id_comp]; exact hQx
  choose S hS using fun n => hvars (seq n)
  let U : Set (ULift.{u} ℝ) := ⋃ n : ℕ, (S n : Set (ULift.{u} ℝ))
  have hU_cnt : U.Countable := Set.countable_iUnion fun n => (S n).countable_toSet
  have hnot_univ : U ≠ Set.univ := fun huniv => by
    have hR : (Set.univ : Set ℝ).Countable := by
      have hc : (ULift.up '' (Set.univ : Set ℝ) : Set (ULift.{u} ℝ)).Countable :=
        (huniv ▸ hU_cnt).mono (Set.subset_univ _)
      refine (hc.image ULift.down).mono ?_
      intro x _
      exact Set.mem_image_of_mem ULift.down (Set.mem_image_of_mem ULift.up (Set.mem_univ x))
    exact Cardinal.not_countable_real hR
  rcases Set.nonempty_compl.mpr hnot_univ with ⟨r₀, hr₀⟩
  let EU : IntermediateField BK CF := IntermediateField.adjoin BK (gen '' U)
  let FU : Subfield CF :=
    { carrier := {x : CF | IsIntegral EU x}
      mul_mem' := fun ha hb => ha.mul hb
      one_mem' := isIntegral_one
      add_mem' := fun ha hb => ha.add hb
      zero_mem' := isIntegral_zero
      neg_mem' := fun ha => ha.neg
      inv_mem' := fun {x} hx => by
        by_cases hx0 : x = 0
        · rw [hx0, inv_zero]; exact isIntegral_zero
        · exact isAlgebraic_iff_isIntegral.mp
            ((isAlgebraic_iff_isIntegral.mpr hx).inv) }
  have hle : Subfield.closure (Set.range seq) ≤ FU := by
    rw [Subfield.closure_le]
    rintro _ ⟨n, rfl⟩
    have hsub : IntermediateField.adjoin BK (gen '' (S n : Set (ULift.{u} ℝ))) ≤ EU :=
      IntermediateField.adjoin_le_iff.mpr fun _ hx =>
        IntermediateField.subset_adjoin BK (gen '' U)
          (Set.image_mono (Set.subset_iUnion (fun k => (S k : Set (ULift.{u} ℝ))) n) hx)
    rcases hS n with ⟨P, hPmon, hPn⟩
    refine ⟨P.map (IntermediateField.inclusion hsub).toRingHom, hPmon.map _, ?_⟩
    rw [Polynomial.eval₂_map]; exact hPn
  let γ : CF := gen r₀
  have hγ_not : γ ∉ FU := by
    intro hmem
    let ιU : MvPolynomial U BK →ₐ[BK] BigPoly := MvPolynomial.rename Subtype.val
    have hιU_inj : Function.Injective ιU := MvPolynomial.rename_injective _ Subtype.val_injective
    let toCF : MvPolynomial U BK →ₐ[BK] CF := (IsScalarTower.toAlgHom BK BigFrac CF).comp
        ((IsScalarTower.toAlgHom BK BigPoly BigFrac).comp ιU)
    have htoCF_inj : Function.Injective toCF := fun a b hab =>
      hιU_inj (IsFractionRing.injective BigPoly BigFrac
        ((algebraMap BigFrac CF).injective hab))
    let jU : FractionRing (MvPolynomial U BK) →ₐ[BK] CF :=
      IsFractionRing.liftAlgHom (K := FractionRing (MvPolynomial U BK)) htoCF_inj
    have hjU_poly : ∀ q : MvPolynomial U BK,
        jU (algebraMap (MvPolynomial U BK) _ q) = toCF q :=
      fun q => IsFractionRing.lift_algebraMap htoCF_inj q
    have hEU_sub : ∀ x : EU, ∃ z : FractionRing (MvPolynomial U BK), jU z = x.1 := by
      have hrange : EU ≤ jU.fieldRange := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨r, hr, rfl⟩
        exact show gen r ∈ jU.fieldRange from ⟨algebraMap (MvPolynomial U BK) (FractionRing (MvPolynomial U BK))
            (MvPolynomial.X ⟨r, hr⟩), by
              change jU _ = gen r; rw [hjU_poly]; simp [toCF, ιU, gen, bpToCF]⟩
      exact fun x => hrange x.2
    rcases isAlgebraic_iff_isIntegral.mpr hmem with ⟨P, hP0, hPγ⟩
    choose zf hzf using fun i => hEU_sub (P.coeff i)
    let PF : (FractionRing (MvPolynomial U BK))[X] := ∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.monomial i (zf i)
    have hPF_map : PF.map jU.toRingHom = P.map EU.val.toRingHom := by
      ext i
      simp only [PF, Polynomial.map_sum, Polynomial.map_monomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range, Polynomial.coeff_map]
      split_ifs with hi
      · exact hzf i
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
    have hPF0 : PF ≠ 0 := fun h => by
      rw [h, Polynomial.map_zero] at hPF_map
      exact hP0 (Polynomial.map_injective _ EU.val.injective
        (hPF_map.symm.trans (Polynomial.map_zero _).symm))
    have hPFγ : Polynomial.eval₂ jU.toRingHom γ PF = 0 := by
      have h1 : Polynomial.eval₂ jU.toRingHom γ PF =
          Polynomial.eval₂ (RingHom.id CF) γ (PF.map jU.toRingHom) := by
        rw [Polynomial.eval₂_map, RingHom.id_comp]
      rw [h1, hPF_map, Polynomial.eval₂_map]; exact hPγ
    rcases hclear_alg (MvPolynomial U BK) (FractionRing (MvPolynomial U BK)) CF
      jU.toRingHom γ PF hPF0 hPFγ with ⟨R0, hR0, hR0γ⟩
    have hcomp_eq : jU.toRingHom.comp
        (algebraMap (MvPolynomial U BK) (FractionRing (MvPolynomial U BK))) =
        bpToCF.comp ιU.toRingHom := RingHom.ext fun q => hjU_poly q
    rw [hcomp_eq] at hR0γ
    have hR0_big : Polynomial.eval₂ ιU.toRingHom (MvPolynomial.X r₀) R0 = 0 := by
      apply IsFractionRing.injective BigPoly BigFrac
      apply (algebraMap BigFrac CF).injective
      rw [map_zero, map_zero, Polynomial.hom_eval₂, Polynomial.hom_eval₂]; exact hR0γ
    let proj : BigPoly →ₐ[BK] (MvPolynomial U BK)[X] :=
      MvPolynomial.aeval fun r =>
        if h : r ∈ U then Polynomial.C (MvPolynomial.X ⟨r, h⟩)
        else if r = r₀ then Polynomial.X else 0
    have hproj_ι : ∀ q : MvPolynomial U BK, proj (ιU q) = Polynomial.C q := fun q => by
      induction q using MvPolynomial.induction_on with
      | C c => simp [ιU, proj, Polynomial.algebraMap_eq]
      | add a b ha hb => simp [map_add, ha, hb]
      | mul_X a u ha => simp [ιU, proj, map_mul, ha, u.2]
    have hproj_eq : proj.toRingHom
        (Polynomial.eval₂ ιU.toRingHom (MvPolynomial.X r₀) R0) = R0 := by
      rw [Polynomial.hom_eval₂,
        show proj.toRingHom (MvPolynomial.X r₀) = Polynomial.X by
          change proj (MvPolynomial.X r₀) = _; rw [MvPolynomial.aeval_X, dif_neg hr₀, if_pos rfl],
        show proj.toRingHom.comp ιU.toRingHom = Polynomial.C from RingHom.ext hproj_ι,
        Polynomial.eval₂_C_X]
    exact hR0 (by rw [← hproj_eq, hR0_big, RingHom.map_zero])
  refine ⟨γ, fun P hP => ?_⟩
  by_contra hP0
  apply hγ_not
  let incF : Subfield.closure (Set.range seq) →+* FU := Subfield.inclusion hle
  have halgF : IsAlgebraic FU γ :=
    ⟨P.map incF, Polynomial.map_ne_zero hP0, by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact hP⟩
  let euToFU : EU →+* FU :=
    { toFun := fun x => ⟨x.1, isIntegral_algebraMap⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI : Algebra EU FU := euToFU.toAlgebra
  have : IsScalarTower EU FU CF := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsIntegral EU FU := ⟨fun y => by
    rcases y.2 with ⟨Q, hQm, hQy⟩
    refine ⟨Q, hQm, Subtype.ext ?_⟩
    change FU.subtype (Polynomial.eval₂ euToFU y Q) = 0
    rw [Polynomial.hom_eval₂]; exact hQy⟩
  exact isIntegral_trans (R := EU) (A := FU) _ (isAlgebraic_iff_isIntegral.mp halgF)
noncomputable def su {e : ℕ} (he : 0 < e) : CF⟦X⟧ →+* CF⟦X⟧ where
  toFun f := PowerSeries.mk fun n => if e ∣ n then PowerSeries.coeff (n / e) f else 0
  map_zero' := by ext n; simp
  map_one' := by
    ext n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    rcases n with _ | m
    · simp
    · have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
      rw [if_neg hne]
      split_ifs with h1 h2
      · exfalso; rcases h1 with ⟨k, hk⟩
        rw [hk, Nat.mul_div_cancel_left k he] at h2; subst h2; omega
      · rfl
      · rfl
  map_add' f g := by
    ext n; simp only [PowerSeries.coeff_mk, map_add]; split_ifs <;> simp
  map_mul' f g := by
    ext n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    split_ifs with hd
    · rcases hd with ⟨m, rfl⟩
      rw [Nat.mul_div_cancel_left m he]
      have hfilt : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (e * m),
          (if e ∣ x.1 then (PowerSeries.coeff (x.1 / e)) f else 0) *
            (if e ∣ x.2 then (PowerSeries.coeff (x.2 / e)) g else 0) =
          ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (e * m)).filter (fun x : ℕ × ℕ => e ∣ x.1 ∧ e ∣ x.2),
            (if e ∣ x.1 then (PowerSeries.coeff (x.1 / e)) f else 0) *
              (if e ∣ x.2 then (PowerSeries.coeff (x.2 / e)) g else 0) :=
        (Finset.sum_filter_of_ne fun x _ hne => by
          by_cases h1 : e ∣ x.1
          · exact ⟨h1, by by_contra h2; simp [h2] at hne⟩
          · simp [h1] at hne).symm
      rw [hfilt]
      refine Finset.sum_bij' (fun ab _ => (e * ab.1, e * ab.2))
        (fun cd _ => (cd.1 / e, cd.2 / e))
        (fun ab hab => Finset.mem_filter.mpr
          ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by rw [← mul_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hab]),
           dvd_mul_right e ab.1, dvd_mul_right e ab.2⟩)
        (fun cd hcd => by
          rcases Finset.mem_filter.mp hcd with ⟨hmem, h1, h2⟩
          exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (mul_left_cancel₀ he.ne' (by
            rw [mul_add, Nat.mul_div_cancel' h1, Nat.mul_div_cancel' h2, Finset.HasAntidiagonal.mem_antidiagonal.mp hmem])))
        (fun ab _ => Prod.ext (Nat.mul_div_cancel_left _ he) (Nat.mul_div_cancel_left _ he))
        (fun cd hcd => by
          rcases Finset.mem_filter.mp hcd with ⟨_, h1, h2⟩
          exact Prod.ext (Nat.mul_div_cancel' h1) (Nat.mul_div_cancel' h2))
        (fun ab _ => by simp [Nat.mul_div_cancel_left _ he])
    · symm
      refine Finset.sum_eq_zero fun cd hcd => ?_
      by_cases h1 : e ∣ cd.1
      · have h2 : ¬ e ∣ cd.2 := fun h2 =>
          hd (Finset.HasAntidiagonal.mem_antidiagonal.mp hcd ▸ dvd_add h1 h2)
        simp [h2]
      · simp [h1]
lemma cosu {e : ℕ} (he : 0 < e) (f : CF⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (su he f) =
      if e ∣ n then PowerSeries.coeff (n / e) f else 0 :=
  PowerSeries.coeff_mk n fun k => if e ∣ k then PowerSeries.coeff (k / e) f else 0
lemma suco {e₁ e₂ : ℕ} (h₁ : 0 < e₁) (h₂ : 0 < e₂) (f : CF⟦X⟧) :
    su h₂ (su h₁ f) = su (Nat.mul_pos h₁ h₂) f := by
  ext n
  simp only [cosu]
  by_cases h2 : e₂ ∣ n
  · rcases h2 with ⟨q, rfl⟩
    rw [if_pos ⟨q, rfl⟩, Nat.mul_div_cancel_left q h₂]
    by_cases h1 : e₁ ∣ q
    · rcases h1 with ⟨r, rfl⟩
      rw [if_pos ⟨r, rfl⟩, if_pos ⟨r, by ring⟩, Nat.mul_div_cancel_left r h₁,
        show e₂ * (e₁ * r) = (e₁ * e₂) * r by ring,
        Nat.mul_div_cancel_left r (Nat.mul_pos h₁ h₂)]
    · rw [if_neg h1, if_neg]
      rintro ⟨r, hr⟩
      exact h1 ⟨r, mul_left_cancel₀ h₂.ne' (by linarith)⟩
  · rw [if_neg h2, if_neg]
    rintro ⟨r, hr⟩; exact h2 ⟨e₁ * r, by linarith⟩
lemma suX {e : ℕ} (he : 0 < e) :
    su he PowerSeries.X = PowerSeries.X ^ e := by
  ext n
  rw [cosu, PowerSeries.coeff_X_pow]
  by_cases hn : n = e
  · subst hn; simp [Nat.div_self he]
  · rw [if_neg hn]
    split_ifs with hd
    · rcases hd with ⟨k, rfl⟩
      rw [Nat.mul_div_cancel_left k he, PowerSeries.coeff_X, if_neg]
      rintro rfl; exact hn (mul_one e)
    · rfl
lemma suC {e : ℕ} (he : 0 < e) (c : CF) :
    su he (PowerSeries.C c) = PowerSeries.C c := by
  ext n
  rw [cosu]
  rcases n with _ | m
  · simp [PowerSeries.coeff_zero_C]
  · rw [PowerSeries.coeff_succ_C]
    split_ifs with hd
    · have hq0 : (m + 1) / e ≠ 0 := by
        rcases hd with ⟨k, hk⟩
        rw [hk, Nat.mul_div_cancel_left k he]
        rintro rfl; omega
      rw [PowerSeries.coeff_C, if_neg hq0]
    · rfl
lemma cozesu {e : ℕ} (he : 0 < e) (f : CF⟦X⟧) :
    PowerSeries.constantCoeff (su he f) = PowerSeries.constantCoeff f := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff, cosu]
private lemma powest (d : ℕ) (u₀ r : CF[X]) (hu₀ : u₀.coeff 0 ≠ 0) :
    ∃ s q : CF[X], (∀ i ≥ d, s.coeff i = 0) ∧ q.natDegree ≤ max r.natDegree u₀.natDegree ∧
      r = u₀ * s + Polynomial.X ^ d * q := by
  induction d generalizing r with
  | zero =>
    refine ⟨0, r, fun _ _ => Polynomial.coeff_zero _, le_max_left _ _, by simp⟩
  | succ k ih =>
    let c₀ : CF := r.coeff 0 * (u₀.coeff 0)⁻¹
    let r₁ : CF[X] := r - Polynomial.C c₀ * u₀
    have hr₁0 : r₁.coeff 0 = 0 := by
      simp [r₁, c₀, inv_mul_cancel_right₀ hu₀]
    let r' : CF[X] := r₁ /ₘ Polynomial.X
    have hr₁_eq : r₁ = Polynomial.X * r' := by
      have := (Polynomial.modByMonic_add_div r₁ Polynomial.X).symm
      have hmod : r₁ %ₘ Polynomial.X = 0 := by
        rw [Polynomial.modByMonic_X, ← Polynomial.coeff_zero_eq_eval_zero, hr₁0, map_zero]
      rw [hmod, zero_add] at this
      exact this
    have hr'_deg : r'.natDegree ≤ max r.natDegree u₀.natDegree := by
      by_cases hr'0 : r' = 0
      · simp [hr'0]
      · have h1 : r₁.natDegree = r'.natDegree + 1 := by
          rw [hr₁_eq, Polynomial.natDegree_mul Polynomial.X_ne_zero hr'0, Polynomial.natDegree_X, add_comm]
        have h2 : r₁.natDegree ≤ max r.natDegree u₀.natDegree := by
          refine (Polynomial.natDegree_sub_le _ _).trans (max_le (le_max_left _ _) ?_)
          exact Polynomial.natDegree_C_mul_le c₀ u₀ |>.trans (le_max_right _ _)
        omega
    rcases ih r' with ⟨s', q', hs', hq', hr'eq⟩
    refine ⟨Polynomial.C c₀ + Polynomial.X * s', q', ?_, ?_, ?_⟩
    · intro i hi
      rcases i with _ | j
      · omega
      · simp [Polynomial.coeff_X_mul, hs' j (by omega)]
    · exact hq'.trans (max_le hr'_deg (le_max_right _ _))
    · have : r = Polynomial.C c₀ * u₀ + Polynomial.X * r' := by
        rw [← hr₁_eq]; simp [r₁]
      rw [this, hr'eq, pow_succ]
      ring
lemma wepr (d : ℕ) (g : (CF⟦X⟧)[X]) (hlow : ∀ i < d, PowerSeries.constantCoeff (g.coeff i) = 0) (hd : PowerSeries.constantCoeff (g.coeff d) ≠ 0) :
    ∃ U w : (CF⟦X⟧)[X], w.Monic ∧ w.natDegree = d ∧ (∀ i < d, PowerSeries.constantCoeff (w.coeff i) = 0) ∧ PowerSeries.constantCoeff (U.coeff 0) ≠ 0 ∧
      g = U * w := by
  let D : ℕ := max g.natDegree d
  let slice : ℕ → (CF⟦X⟧)[X] → CF[X] := fun n P =>
    ∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.monomial i (PowerSeries.coeff n (P.coeff i))
  have hslice_coeff : ∀ n (P : (CF⟦X⟧)[X]) i,
      (slice n P).coeff i = PowerSeries.coeff n (P.coeff i) := fun n P i => by
    simp only [slice, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hi
    · rfl
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  have hslice_deg : ∀ n (P : (CF⟦X⟧)[X]), (slice n P).natDegree ≤ P.natDegree := by
    intro n P
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [hslice_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hi, map_zero]
  let u₀ : CF[X] := ∑ j ∈ Finset.range (D + 1), Polynomial.monomial j (PowerSeries.constantCoeff (g.coeff (j + d)))
  have hu₀_0 : u₀.coeff 0 ≠ 0 := by
    simpa [u₀, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial] using hd
  have hu₀_deg : u₀.natDegree ≤ D := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj; simp [u₀, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, show ¬ j < D + 1 by omega]
  have hg0 : slice 0 g = Polynomial.X ^ d * u₀ := by
    ext i
    rw [hslice_coeff, Polynomial.coeff_X_pow_mul']
    split_ifs with hi
    · simp only [u₀, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
      by_cases hlt : i - d < D + 1
      · rw [if_pos hlt, Nat.sub_add_cancel hi, PowerSeries.coeff_zero_eq_constantCoeff]
      · rw [if_neg hlt, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
    · rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact hlow i (by omega)
  let sq_step : ∀ (n : ℕ)
      (prev : ∀ k < n + 1, {p : CF[X] × CF[X] //
        (∀ i ≥ d, p.1.coeff i = 0) ∧ p.2.natDegree ≤ 2 * D}),
      {p : CF[X] × CF[X] //
        (∀ i ≥ d, p.1.coeff i = 0) ∧ p.2.natDegree ≤ 2 * D} := fun n sq_prev =>
    let rhs : CF[X] := slice (n + 1) g -
      ∑ a : Fin n, (sq_prev (a.1 + 1) (by omega)).1.2 *
        (sq_prev (n - a.1) (by omega)).1.1
    have hrhs_deg : rhs.natDegree ≤ 2 * D + d := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (hslice_deg (n + 1) g).trans (by omega)
      · refine (Polynomial.natDegree_sum_le _ _).trans ?_
        simp only [Finset.fold_max_le]
        refine ⟨by omega, fun a _ => ?_⟩
        have h1 := (sq_prev (a.1 + 1) (by omega)).2.2
        have h2 : (sq_prev (n - a.1) (by omega)).1.1.natDegree ≤ d := by
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro i hi; exact (sq_prev (n - a.1) (by omega)).2.1 i hi.le
        exact Polynomial.natDegree_mul_le.trans (by omega)
    let ch := powest d u₀ rhs hu₀_0
    ⟨(Classical.choose ch, Classical.choose (Classical.choose_spec ch)),
     (Classical.choose_spec (Classical.choose_spec ch)).1, by
      have hspec := Classical.choose_spec (Classical.choose_spec ch)
      set s1 := Classical.choose ch
      set q1 := Classical.choose (Classical.choose_spec ch)
      by_cases hq0 : q1 = 0
      · simp [hq0]
      · have hYd : Polynomial.X ^ d * q1 = rhs - u₀ * s1 := eq_sub_of_add_eq' hspec.2.2.symm
        have hdeg_lhs : (Polynomial.X ^ d * q1).natDegree = d + q1.natDegree := by
          rw [Polynomial.natDegree_mul (pow_ne_zero d Polynomial.X_ne_zero) hq0, Polynomial.natDegree_X_pow]
        have hs1_deg : s1.natDegree ≤ d := by
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro i hi; exact hspec.1 i hi.le
        have hmul_deg : (u₀ * s1).natDegree ≤ D + d := Polynomial.natDegree_mul_le.trans (add_le_add hu₀_deg hs1_deg)
        have hdeg_rhs : (rhs - u₀ * s1).natDegree ≤ 2 * D + d := (Polynomial.natDegree_sub_le _ _).trans
            (max_le hrhs_deg (hmul_deg.trans (by omega)))
        rw [hYd] at hdeg_lhs; linarith⟩
  let sq_fn : ∀ (m : ℕ) (prev : ∀ k < m, {p : CF[X] × CF[X] //
        (∀ i ≥ d, p.1.coeff i = 0) ∧ p.2.natDegree ≤ 2 * D}),
      {p : CF[X] × CF[X] //
        (∀ i ≥ d, p.1.coeff i = 0) ∧ p.2.natDegree ≤ 2 * D}
    | 0, _ => ⟨(0, u₀), fun _ _ => by simp, hu₀_deg.trans (by omega)⟩
    | n + 1, prev => sq_step n prev
  let sq : ℕ → {p : CF[X] × CF[X] //
      (∀ i ≥ d, p.1.coeff i = 0) ∧ p.2.natDegree ≤ 2 * D} :=
    fun k => WellFounded.fix Nat.lt_wfRel.wf sq_fn k
  have hsq_eq : ∀ m, sq m = sq_fn m (fun k _ => sq k) := fun m =>
    WellFounded.fix_eq Nat.lt_wfRel.wf sq_fn m
  have hsq_zero : (sq 0).1 = (0, u₀) := by rw [hsq_eq 0]
  have hsq_succ : ∀ n, slice (n + 1) g - ∑ a : Fin n, (sq (a.1 + 1)).1.2 * (sq (n - a.1)).1.1 =
        u₀ * (sq (n + 1)).1.1 + Polynomial.X ^ d * (sq (n + 1)).1.2 := fun n => by
    have heq := hsq_eq (n + 1)
    have hspec := (Classical.choose_spec (Classical.choose_spec
      (powest d u₀
        (slice (n + 1) g - ∑ a : Fin n, (sq (a.1 + 1)).1.2 * (sq (n - a.1)).1.1)
        hu₀_0))).2.2
    rw [heq]; exact hspec
  let w : (CF⟦X⟧)[X] := Polynomial.X ^ d + ∑ i ∈ Finset.range d, Polynomial.monomial i
      (PowerSeries.mk fun n => (sq n).1.1.coeff i)
  let U : (CF⟦X⟧)[X] := ∑ j ∈ Finset.range (2 * D + 1),
    Polynomial.monomial j (PowerSeries.mk fun n => (sq n).1.2.coeff j)
  have hw_deg_sum : (∑ i ∈ Finset.range d, Polynomial.monomial i
      (PowerSeries.mk fun n => (sq n).1.1.coeff i) : (CF⟦X⟧)[X]).degree <
      (Polynomial.X ^ d : (CF⟦X⟧)[X]).degree :=
    desura d _
  have hw_mon : w.Monic := Polynomial.Monic.add_of_left (Polynomial.monic_X_pow d) hw_deg_sum
  have hw_ndeg : w.natDegree = d := by
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hw_deg_sum, Polynomial.natDegree_X_pow]
  have hw_low : ∀ i < d, PowerSeries.constantCoeff (w.coeff i) = 0 := by
    intro i hi
    have h0i : (sq 0).1.1.coeff i = 0 := by rw [hsq_zero]; simp
    simp [w, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hi.ne, hi, h0i]
  have hU0 : PowerSeries.constantCoeff (U.coeff 0) ≠ 0 := by
    have h00 : (sq 0).1.2.coeff 0 = u₀.coeff 0 := by rw [hsq_zero]
    simpa [U, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, h00] using hu₀_0
  have hslice_w : ∀ n, slice n w = (if n = 0 then Polynomial.X ^ d else 0) + (sq n).1.1 := by
    intro n; ext i
    rw [hslice_coeff, Polynomial.coeff_add]
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range, map_add]
    have hfirst : PowerSeries.coeff n (if i = d then (1 : CF⟦X⟧) else 0) =
        (if n = 0 then (Polynomial.X ^ d : CF[X]) else 0).coeff i := by
      by_cases hn : n = 0 <;> by_cases hid : i = d <;>
        simp [hn, hid, PowerSeries.coeff_one, Polynomial.coeff_X_pow]
    have hsecond : PowerSeries.coeff n
        (if i < d then (PowerSeries.mk fun m => (sq m).1.1.coeff i) else 0) =
        (sq n).1.1.coeff i := by
      by_cases hilt : i < d
      · simp [hilt]
      · simp [hilt, (sq n).2.1 i (by omega)]
    rw [hfirst, hsecond]
  have hslice_U : ∀ n, slice n U = (sq n).1.2 := by
    intro n; ext j
    rw [hslice_coeff]
    simp only [U, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hj
    · simp [PowerSeries.coeff_mk]
    · rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (sq n).2.2 (by omega))]
  refine ⟨U, w, hw_mon, hw_ndeg, hw_low, hU0, ?_⟩
  ext i n
  rw [← hslice_coeff n g i, ← hslice_coeff n (U * w) i]
  have hprod : slice n (U * w) =
      ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n, slice ab.1 U * slice ab.2 w := by
    ext k
    rw [hslice_coeff, Polynomial.coeff_mul, map_sum]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_mul, PowerSeries.coeff_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ab _ => Finset.sum_congr rfl fun ij _ => ?_
    rw [hslice_coeff, hslice_coeff]
  rw [hprod]
  congr 1
  rcases n with _ | m
  · have ha0 : Finset.HasAntidiagonal.antidiagonal (0 : ℕ) = {(0, 0)} := rfl
    rw [ha0, Finset.sum_singleton, hslice_U, hslice_w, if_pos rfl, hsq_zero, hg0]
    simp [mul_comm]
  · have hspec := hsq_succ m
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => slice a U * slice b w) (m + 1)]
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [hslice_U, hslice_w, Nat.sub_self, Nat.add_one_ne_zero, ↓reduceIte, zero_add, add_zero, Nat.sub_zero]
    have hs0 : (sq 0).1.1 = 0 := by rw [hsq_zero]
    have hq0 : (sq 0).1.2 = u₀ := by rw [hsq_zero]
    have hmid : ∑ k ∈ Finset.range m, (sq (k + 1)).1.2 *
        ((if m + 1 - (k + 1) = 0 then Polynomial.X ^ d else 0) + (sq (m + 1 - (k + 1))).1.1) =
        ∑ a : Fin m, (sq (a.1 + 1)).1.2 * (sq (m - a.1)).1.1 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hsub : m + 1 - (a.1 + 1) = m - a.1 := Nat.succ_sub_succ m a.1
      have hne : m - a.1 ≠ 0 := by have := a.2; omega
      rw [hsub, if_neg hne, zero_add]
    rw [hmid, hs0, hq0, add_zero, eq_add_of_sub_eq hspec]; ring
lemma expuro : ∀ (d : ℕ), 0 < d → ∀ (g : (CF⟦X⟧)[X]), (∀ i < d, PowerSeries.constantCoeff (g.coeff i) = 0) → PowerSeries.constantCoeff (g.coeff d) ≠ 0 →
      ∃ (e : ℕ) (he : 0 < e) (v₀ : CF⟦X⟧), PowerSeries.constantCoeff v₀ = 0 ∧
        Polynomial.eval₂ (su he) v₀ g = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd_pos g hlow hgd
    rcases wepr d g hlow hgd with ⟨U, w, hw_mon, hw_deg, hw_low, _, rfl⟩
    suffices ∃ (e : ℕ) (he : 0 < e) (v₀ : CF⟦X⟧),
        PowerSeries.constantCoeff v₀ = 0 ∧ Polynomial.eval₂ (su he) v₀ w = 0 by
      rcases this with ⟨e, he, v₀, hv0, hw0⟩
      exact ⟨e, he, v₀, hv0, by rw [Polynomial.eval₂_mul, hw0, mul_zero]⟩
    have hdC : (d : CF) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    let sh : CF⟦X⟧ := -PowerSeries.C (d : CF)⁻¹ * w.coeff (d - 1)
    have hsh0 : PowerSeries.constantCoeff sh = 0 := by
      simp [sh, hw_low (d - 1) (by omega)]
    let w₁ : (CF⟦X⟧)[X] := w.comp (Polynomial.X + Polynomial.C sh)
    have hw₁_mon : w₁.Monic := by
      have hlin : (Polynomial.X + Polynomial.C sh).Monic := Polynomial.monic_X_add_C sh
      exact hw_mon.comp hlin (by rw [Polynomial.natDegree_X_add_C]; omega)
    have hw₁_deg : w₁.natDegree = d := by
      rw [Polynomial.natDegree_comp, hw_deg, Polynomial.natDegree_X_add_C, mul_one]
    have hw₁_dm1 : w₁.coeff (d - 1) = 0 := by
      have hw_split : w = Polynomial.X ^ d +
          ∑ i ∈ Finset.range d, Polynomial.monomial i (w.coeff i) :=
        moeqX hw_mon hw_deg
      have hcomp : w₁ = (Polynomial.X + Polynomial.C sh) ^ d + ∑ i ∈ Finset.range d, Polynomial.C (w.coeff i) *
            (Polynomial.X + Polynomial.C sh) ^ i := by
        conv_lhs => rw [show w₁ = w.comp (Polynomial.X + Polynomial.C sh) from rfl, hw_split]
        simp [Polynomial.add_comp, Polynomial.sum_comp, Polynomial.monomial_comp]
      rw [hcomp, Polynomial.coeff_add, Polynomial.finsetSum_coeff]
      have h1 : ((Polynomial.X + Polynomial.C sh) ^ d).coeff (d - 1) =
          (d : CF⟦X⟧) * sh :=
        coXad hd_pos sh
      have h2 : ∑ i ∈ Finset.range d, (Polynomial.C (w.coeff i) * (Polynomial.X + Polynomial.C sh) ^ i).coeff (d - 1) =
          w.coeff (d - 1) := by
        rw [Finset.sum_eq_single (d - 1)]
        · have hmoni : ((Polynomial.X + Polynomial.C sh) ^ (d - 1)).Monic := (Polynomial.monic_X_add_C sh).pow (d - 1)
          have hdegi : ((Polynomial.X + Polynomial.C sh) ^ (d - 1)).natDegree = d - 1 := by
            rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
          have hlci : ((Polynomial.X + Polynomial.C sh) ^ (d - 1)).coeff (d - 1) = 1 := by
            have hml : ((Polynomial.X + Polynomial.C sh) ^ (d - 1)).coeff ((Polynomial.X + Polynomial.C sh) ^ (d - 1)).natDegree = 1 := hmoni.leadingCoeff
            rwa [hdegi] at hml
          rw [Polynomial.coeff_C_mul, hlci, mul_one]
        · intro i hi hne
          have hilt : i < d - 1 := by have := Finset.mem_range.mp hi; omega
          have hzi : ((Polynomial.X + Polynomial.C sh) ^ i).coeff (d - 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt
              (by rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]; exact hilt)
          rw [Polynomial.coeff_C_mul, hzi, mul_zero]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      rw [h1, h2]
      have hdinv : (d : CF⟦X⟧) * PowerSeries.C (d : CF)⁻¹ = 1 := by
        rw [← map_natCast PowerSeries.C d, ← map_mul, mul_inv_cancel₀ hdC, map_one]
      dsimp only [sh]
      rw [neg_mul, mul_neg, ← mul_assoc, hdinv, one_mul, neg_add_cancel]
    have hw₁_low : ∀ i < d, PowerSeries.constantCoeff (w₁.coeff i) = 0 := by
      intro i hi
      have hmap : w₁.map PowerSeries.constantCoeff = Polynomial.X ^ d := by
        have hw_map : w.map PowerSeries.constantCoeff = Polynomial.X ^ d := by
          ext k
          rw [Polynomial.coeff_map, Polynomial.coeff_X_pow]
          split_ifs with hk
          · rw [hk, ← hw_deg, ← Polynomial.leadingCoeff, hw_mon.leadingCoeff, map_one]
          · by_cases hlt : k < d
            · exact hw_low k hlt
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
        rw [Polynomial.map_comp, hw_map]
        simp [hsh0]
      have := congr_arg (fun p : CF[X] => p.coeff i) hmap
      simpa [Polynomial.coeff_X_pow, hi.ne] using this
    by_cases hall : ∀ i < d, w₁.coeff i = 0
    · refine ⟨1, Nat.one_pos, su Nat.one_pos sh, by
        rw [cozesu, hsh0], ?_⟩
      have hw₁_eq : w₁ = Polynomial.X ^ d := by
        ext k : 1
        rw [Polynomial.coeff_X_pow]
        split_ifs with hk
        · rw [hk, ← hw₁_deg]; exact hw₁_mon.leadingCoeff
        · by_cases hlt : k < d
          · exact hall k hlt
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hev : Polynomial.eval₂ (su Nat.one_pos) 0 w₁ = 0 := by
        rw [hw₁_eq]; simp [zero_pow hd_pos.ne']
      simpa [w₁, Polynomial.eval₂_comp] using hev
    · push Not at hall
      have hd2 : 2 ≤ d := by
        by_contra hlt
        have hd1 : d = 1 := by omega
        rcases hall with ⟨i, hi, hne⟩
        have : i = d - 1 := by omega
        exact hne (this ▸ hw₁_dm1)
      classical
      let S : Finset ℕ := (Finset.range d).filter fun i => w₁.coeff i ≠ 0
      have hS_ne : S.Nonempty := by
        rcases hall with ⟨i, hi, hne⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hne⟩⟩
      let ordNat : ℕ → ℕ := fun i => (w₁.coeff i).order.toNat
      have hord_spec : ∀ i ∈ S, 0 < ordNat i ∧ PowerSeries.coeff (ordNat i) (w₁.coeff i) ≠ 0 ∧
          ∀ m < ordNat i, PowerSeries.coeff m (w₁.coeff i) = 0 := by
        intro i hi
        have hne : w₁.coeff i ≠ 0 := (Finset.mem_filter.mp hi).2
        have hilt : i < d := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        have hfin : (w₁.coeff i).order ≠ ⊤ := (PowerSeries.order_finite_iff_ne_zero.mpr hne).ne
        have heq : ((ordNat i : ℕ) : ℕ∞) = (w₁.coeff i).order := ENat.natCast_toNat hfin
        have hcm : PowerSeries.coeff (ordNat i) (w₁.coeff i) ≠ 0 := PowerSeries.coeff_order hne
        have hltm : ∀ m < ordNat i, PowerSeries.coeff m (w₁.coeff i) = 0 := fun m hm =>
          PowerSeries.coeff_of_lt_order m (by rw [← heq]; exact_mod_cast hm)
        have hpos : 0 < ordNat i := by
          by_contra h0
          have hz : ordNat i = 0 := by omega
          exact hcm (by rw [hz, PowerSeries.coeff_zero_eq_constantCoeff, hw₁_low i hilt])
        exact ⟨hpos, hcm, hltm⟩
      have hex_min : ∃ i₀ ∈ S, ∀ i ∈ S, ordNat i₀ * (d - i) ≤ ordNat i * (d - i₀) := by
        refine Finset.exists_min_image S
          (fun i => (ordNat i : ℚ) / ((d - i : ℕ) : ℚ)) hS_ne |> fun ⟨i₀, hi₀, hmin⟩ =>
          ⟨i₀, hi₀, fun i hi => ?_⟩
        have hdi₀ : (0 : ℚ) < ((d - i₀ : ℕ) : ℚ) := by
          have := Finset.mem_range.mp (Finset.mem_filter.mp hi₀).1; exact_mod_cast (show 0 < d - i₀ by omega)
        have hdi : (0 : ℚ) < ((d - i : ℕ) : ℚ) := by
          have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; exact_mod_cast (show 0 < d - i by omega)
        have hq := (div_le_div_iff₀ hdi₀ hdi).mp (hmin i hi)
        exact_mod_cast hq
      rcases hex_min with ⟨i₀, hi₀S, hmin⟩
      have hi₀_lt : i₀ < d := Finset.mem_range.mp (Finset.mem_filter.mp hi₀S).1
      rcases hord_spec i₀ hi₀S with ⟨hm₀_pos, hcm₀, _⟩
      set m₀ := ordNat i₀
      let k₁ : ℕ := d - i₀
      have hk₁_pos : 0 < k₁ := by omega
      have hdiv : ∀ i < d, ∃ b : CF⟦X⟧, su hk₁_pos (w₁.coeff i) = PowerSeries.X ^ ((d - i) * m₀) * b ∧
          (i = i₀ → PowerSeries.constantCoeff b ≠ 0) := by
        intro i hi
        by_cases hne : w₁.coeff i = 0
        · exact ⟨0, by simp [hne], fun h => absurd hne (h ▸ (Finset.mem_filter.mp hi₀S).2)⟩
        · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hne⟩
          rcases hord_spec i hiS with ⟨_, hci, hlti⟩
          have hle_ord : (d - i) * m₀ ≤ k₁ * ordNat i := by
            have := hmin i hiS; dsimp [k₁]; nlinarith
          let fi := su hk₁_pos (w₁.coeff i)
          let b : CF⟦X⟧ := PowerSeries.mk fun n =>
            PowerSeries.coeff (n + (d - i) * m₀) fi
          refine ⟨b, ?_, ?_⟩
          · ext n
            rw [PowerSeries.coeff_X_pow_mul']
            split_ifs with hge
            · rw [PowerSeries.coeff_mk, Nat.sub_add_cancel hge]
            · simp only [fi, cosu]
              split_ifs with hdvd
              · rcases hdvd with ⟨q, rfl⟩
                rw [Nat.mul_div_cancel_left q hk₁_pos]
                exact hlti q (by nlinarith)
              · rfl
          · rintro rfl
            simp only [b, PowerSeries.constantCoeff_mk, zero_add, fi]
            change PowerSeries.coeff (k₁ * m₀) (su hk₁_pos (w₁.coeff i)) ≠ 0
            rw [cosu, if_pos ⟨m₀, rfl⟩, Nat.mul_div_cancel_left m₀ hk₁_pos]
            exact hcm₀
      let bf : ℕ → CF⟦X⟧ := fun i =>
        if hi : i < d then Classical.choose (hdiv i hi) else 0
      have hbf_eq : ∀ i (hi : i < d),
          su hk₁_pos (w₁.coeff i) = PowerSeries.X ^ ((d - i) * m₀) * bf i :=
        fun i hi => by simp only [bf, dif_pos hi]; exact (Classical.choose_spec (hdiv i hi)).1
      have hbf_i₀ : PowerSeries.constantCoeff (bf i₀) ≠ 0 := by
        have hsp := (Classical.choose_spec (hdiv i₀ hi₀_lt)).2 rfl
        simpa only [bf, dif_pos hi₀_lt] using hsp
      have hbf_dm1 : bf (d - 1) = 0 := by
        have hlt : d - 1 < d := by omega
        have h := hbf_eq (d - 1) hlt
        rw [hw₁_dm1, map_zero] at h
        exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ PowerSeries.X_ne_zero)
      let w₂ : (CF⟦X⟧)[X] := Polynomial.X ^ d + ∑ i ∈ Finset.range d, Polynomial.monomial i (bf i)
      have hw₂_deg_sum : (∑ i ∈ Finset.range d, Polynomial.monomial i (bf i) :
          (CF⟦X⟧)[X]).degree < (Polynomial.X ^ d : (CF⟦X⟧)[X]).degree :=
        desura d bf
      have hw₂_mon : w₂.Monic := Polynomial.Monic.add_of_left (Polynomial.monic_X_pow d) hw₂_deg_sum
      have hw₂_deg : w₂.natDegree = d := by
        rw [Polynomial.natDegree_add_eq_left_of_degree_lt hw₂_deg_sum, Polynomial.natDegree_X_pow]
      let p₀ : CF[X] := w₂.map PowerSeries.constantCoeff
      have hp₀_mon : p₀.Monic := hw₂_mon.map PowerSeries.constantCoeff
      have hp₀_deg : p₀.natDegree = d := (hw₂_mon.natDegree_map PowerSeries.constantCoeff).trans hw₂_deg
      have hp₀_coeff : ∀ i < d, p₀.coeff i = PowerSeries.constantCoeff (bf i) := by
        intro i hi
        simp [p₀, w₂, Polynomial.coeff_map, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hi.ne, hi]
      rcases IsAlgClosed.exists_root p₀ (by
        rw [Polynomial.degree_eq_natDegree hp₀_mon.ne_zero, hp₀_deg]; exact_mod_cast hd_pos.ne')
        with ⟨α, hα⟩
      let w₃ : (CF⟦X⟧)[X] := w₂.comp (Polynomial.X + Polynomial.C (PowerSeries.C α))
      let p₃ : CF[X] := w₃.map PowerSeries.constantCoeff
      have hp₃_eq : p₃ = p₀.comp (Polynomial.X + Polynomial.C α) := by
        simp [p₃, w₃, p₀, Polynomial.map_comp]
      have hp₃_mon : p₃.Monic := by
        rw [hp₃_eq]
        exact hp₀_mon.comp (Polynomial.monic_X_add_C α)
          (by rw [Polynomial.natDegree_X_add_C]; omega)
      have hp₃_deg : p₃.natDegree = d := by
        rw [hp₃_eq, Polynomial.natDegree_comp, hp₀_deg, Polynomial.natDegree_X_add_C, mul_one]
      have hp₃_0 : p₃.coeff 0 = 0 := by
        rw [Polynomial.coeff_zero_eq_eval_zero, hp₃_eq, Polynomial.eval_comp]
        simpa [Polynomial.IsRoot.def] using hα
      have hex_nz : ∃ k, p₃.coeff k ≠ 0 := ⟨d, by rw [← hp₃_deg, ← Polynomial.leadingCoeff, hp₃_mon.leadingCoeff]; exact one_ne_zero⟩
      let d' : ℕ := Nat.find hex_nz
      have hd'_spec : p₃.coeff d' ≠ 0 := Nat.find_spec hex_nz
      have hd'_low : ∀ i < d', p₃.coeff i = 0 := fun i hi =>
        Classical.not_not.mp (Nat.find_min hex_nz hi)
      have hd'_pos : 0 < d' := by
        by_contra h0; have : d' = 0 := by omega
        exact hd'_spec (this ▸ hp₃_0)
      have hd'_le : d' ≤ d := Nat.find_min' hex_nz
        (by rw [← hp₃_deg, ← Polynomial.leadingCoeff, hp₃_mon.leadingCoeff]; exact one_ne_zero)
      have hd'_lt : d' < d := by
        refine lt_of_le_of_ne hd'_le fun heq => ?_
        have hp₃_Xd : p₃ = Polynomial.X ^ d := by
          ext k
          rw [Polynomial.coeff_X_pow]
          split_ifs with hk
          · rw [hk, ← hp₃_deg]; exact hp₃_mon.leadingCoeff
          · by_cases hlt : k < d
            · exact hd'_low k (heq ▸ hlt)
            · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hp₀_pow : p₀ = (Polynomial.X - Polynomial.C α) ^ d := by
          have := congr_arg (fun q : CF[X] => q.comp (Polynomial.X - Polynomial.C α)) hp₃_eq
          simp only [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, sub_add_cancel, Polynomial.comp_X] at this
          rw [← this, hp₃_Xd, Polynomial.X_pow_comp]
        have hdm1_0 : p₀.coeff (d - 1) = 0 := by
          rw [hp₀_coeff (d - 1) (by omega), hbf_dm1, map_zero]
        have hα0 : α = 0 := by
          have h1 : ((Polynomial.X + Polynomial.C (-α)) ^ d).coeff (d - 1) =
              (d : CF) * (-α) :=
            coXad hd_pos (-α)
          rw [hp₀_pow, sub_eq_add_neg, ← Polynomial.C_neg, h1] at hdm1_0
          exact neg_eq_zero.mp ((mul_eq_zero.mp hdm1_0).resolve_left hdC)
        rw [hα0, map_zero, sub_zero] at hp₀_pow
        have := hp₀_coeff i₀ hi₀_lt
        rw [hp₀_pow, Polynomial.coeff_X_pow, if_neg hi₀_lt.ne] at this
        exact hbf_i₀ this.symm
      rcases ih d' hd'_lt hd'_pos w₃
        (fun i hi => by simpa [p₃] using hd'_low i hi)
        (by simpa [p₃] using hd'_spec) with ⟨e', he', z₁, hz₁0, hw₃0⟩
      have he_pos : 0 < k₁ * e' := Nat.mul_pos hk₁_pos he'
      let z : CF⟦X⟧ := PowerSeries.C α + z₁
      have hw₂0 : Polynomial.eval₂ (su he') z w₂ = 0 := by
        simpa [w₃, Polynomial.eval₂_comp, suC, z, add_comm] using hw₃0
      let v₁ : CF⟦X⟧ := PowerSeries.X ^ (m₀ * e') * z
      have hv₁0 : PowerSeries.constantCoeff v₁ = 0 := by
        have hme : m₀ * e' ≠ 0 := (Nat.mul_pos hm₀_pos he').ne'
        simp [v₁, hme]
      have hw₁0 : Polynomial.eval₂ (su he_pos) v₁ w₁ = 0 := by
        have hw₁_split : w₁ = Polynomial.X ^ d +
            ∑ i ∈ Finset.range d, Polynomial.monomial i (w₁.coeff i) :=
          moeqX hw₁_mon hw₁_deg
        conv_lhs => rw [hw₁_split]
        simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial]
        have hterm : ∀ i ∈ Finset.range d, su he_pos (w₁.coeff i) * v₁ ^ i =
              PowerSeries.X ^ (d * (m₀ * e')) * (su he' (bf i) * z ^ i) := by
          intro i hi
          have hilt : i < d := Finset.mem_range.mp hi
          rw [← suco hk₁_pos he', hbf_eq i hilt, map_mul, map_pow, suX, ← pow_mul]
          simp only [v₁, mul_pow, ← pow_mul]
          have hexp : e' * ((d - i) * m₀) + m₀ * e' * i = d * (m₀ * e') := by
            calc e' * ((d - i) * m₀) + m₀ * e' * i
                = ((d - i) + i) * (m₀ * e') := by ring
              _ = d * (m₀ * e') := by rw [Nat.sub_add_cancel hilt.le]
          calc PowerSeries.X ^ (e' * ((d - i) * m₀)) * su he' (bf i) *
                (PowerSeries.X ^ (m₀ * e' * i) * z ^ i)
              = PowerSeries.X ^ (e' * ((d - i) * m₀) + m₀ * e' * i) *
                  (su he' (bf i) * z ^ i) := by rw [pow_add]; ring
            _ = _ := by rw [hexp]
        have hlead : v₁ ^ d = PowerSeries.X ^ (d * (m₀ * e')) * z ^ d := by
          simp only [v₁, mul_pow, ← pow_mul, mul_comm (m₀ * e') d]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hlead, ← mul_add]
        have hw₂_ev : z ^ d + ∑ i ∈ Finset.range d, su he' (bf i) * z ^ i = 0 := by
          simpa [w₂, Polynomial.eval₂_add, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial] using hw₂0
        rw [hw₂_ev, mul_zero]
      refine ⟨k₁ * e', he_pos, v₁ + su he_pos sh, ?_, ?_⟩
      · rw [map_add, hv₁0, cozesu, hsh0, zero_add]
      · simpa [w₁, Polynomial.eval₂_comp] using hw₁0
structure SDVR.{v} where
  φ : Poly2.{v} →ₐ[BK.{v}] CF.{v}⟦X⟧
  inj : Function.Injective φ
  u_zero : PowerSeries.constantCoeff (φ varU) = 0
  v_zero : PowerSeries.constantCoeff (φ varV) = 0
  has_sqrt2 : ∃ p q : Poly2, q ≠ 0 ∧ (φ q).order ≤ (φ p).order ∧ (φ (q ^ 2)).order < (φ (p ^ 2 - 2 * q ^ 2)).order
noncomputable def SDVR.subalg (s : SDVR) : Subalgebra BK FK where
  carrier := {z : FK | ∃ p q : Poly2, q ≠ 0 ∧
    (s.φ q).order ≤ (s.φ p).order ∧
    z = algebraMap Poly2 FK p / algebraMap Poly2 FK q}
  mul_mem' := by
    rintro _ _ ⟨p₁, q₁, hq₁, ho₁, rfl⟩ ⟨p₂, q₂, hq₂, ho₂, rfl⟩
    refine ⟨p₁ * p₂, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_, ?_⟩
    · rw [map_mul, map_mul, PowerSeries.order_mul, PowerSeries.order_mul]
      exact add_le_add ho₁ ho₂
    · rw [RingHom.map_mul, RingHom.map_mul, div_mul_div_comm]
  one_mem' := ⟨1, 1, one_ne_zero, le_rfl, by simp⟩
  add_mem' := by
    rintro _ _ ⟨p₁, q₁, hq₁, ho₁, rfl⟩ ⟨p₂, q₂, hq₂, ho₂, rfl⟩
    refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_, ?_⟩
    · rw [map_add, map_mul, map_mul, map_mul, PowerSeries.order_mul]
      refine le_trans (le_min ?_ ?_) (PowerSeries.min_order_le_order_add _ _)
      · rw [PowerSeries.order_mul]; exact add_le_add ho₁ le_rfl
      · rw [PowerSeries.order_mul, add_comm]; exact add_le_add ho₂ le_rfl
    · rw [div_add_div _ _ (pomane hq₁) (pomane hq₂), (algebraMap Poly2 FK).map_add, (algebraMap Poly2 FK).map_mul, (algebraMap Poly2 FK).map_mul, (algebraMap Poly2 FK).map_mul,
        mul_comm (algebraMap Poly2 FK q₁)]
  zero_mem' := ⟨0, 1, one_ne_zero, by simp, by simp⟩
  algebraMap_mem' c := ⟨MvPolynomial.C c, 1, one_ne_zero, by
    by_cases hc : c = 0
    · simp [hc]
    · have h1 : s.φ 1 = 1 := map_one s.φ
      have h1o : (s.φ 1).order = 0 := by rw [h1, PowerSeries.order_one]
      rw [h1o]; exact bot_le,
    by rw [map_one, div_one]; rfl⟩
lemma SDVR.add_mem_fix (s : SDVR) {p₁ q₁ p₂ q₂ : Poly2} (ho₁ : (s.φ q₁).order ≤ (s.φ p₁).order) (ho₂ : (s.φ q₂).order ≤ (s.φ p₂).order) :
    (s.φ (q₁ * q₂)).order ≤ (s.φ (p₁ * q₂ + p₂ * q₁)).order := by
  rw [map_add, map_mul, map_mul, map_mul, PowerSeries.order_mul]
  refine le_trans (le_min ?_ ?_) (PowerSeries.min_order_le_order_add _ _)
  · rw [PowerSeries.order_mul]; exact add_le_add ho₁ le_rfl
  · rw [PowerSeries.order_mul, add_comm]; exact add_le_add ho₂ le_rfl
lemma SDVR.order_le_iff (s : SDVR) {p q : Poly2} (hq : q ≠ 0) :
    algebraMap Poly2 FK p / algebraMap Poly2 FK q ∈ s.subalg ↔
      (s.φ q).order ≤ (s.φ p).order := by
  refine ⟨?_, fun h => ⟨p, q, hq, h, rfl⟩⟩
  rintro ⟨p', q', hq', ho', heq⟩
  have hmul : p * q' = p' * q := poin (by
    simp only [map_mul]
    exact (div_eq_div_iff (pomane hq) (pomane hq')).mp heq)
  have hord := congr_arg (fun r => (s.φ r).order) hmul
  rw [map_mul, map_mul, PowerSeries.order_mul, PowerSeries.order_mul] at hord
  have hq'0 : s.φ q' ≠ 0 := fun h => hq' (s.inj (h.trans (map_zero _).symm))
  have hq'fin : (s.φ q').order ≠ ⊤ := (PowerSeries.order_finite_iff_ne_zero.mpr hq'0).ne
  by_cases hp0 : p = 0
  · simp [hp0]
  · have hpfin : (s.φ p).order ≠ ⊤ := (PowerSeries.order_finite_iff_ne_zero.mpr
      (fun h => hp0 (s.inj (h.trans (map_zero _).symm)))).ne
    have hqfin : (s.φ q).order ≠ ⊤ := (PowerSeries.order_finite_iff_ne_zero.mpr
      (fun h => hq (s.inj (h.trans (map_zero _).symm)))).ne
    have hp'0 : p' ≠ 0 := fun h => by simp [h, hq', hp0] at hmul
    have hp'fin : (s.φ p').order ≠ ⊤ := (PowerSeries.order_finite_iff_ne_zero.mpr
      (fun h => hp'0 (s.inj (h.trans (map_zero _).symm)))).ne
    lift (s.φ p).order to ℕ using hpfin with op
    lift (s.φ q).order to ℕ using hqfin with oq
    lift (s.φ p').order to ℕ using hp'fin with op'
    lift (s.φ q').order to ℕ using hq'fin with oq'
    norm_cast at hord ho' ⊢
    omega
lemma SDVR.isUnit_iff (s : SDVR) {p q : Poly2} (hq : q ≠ 0) (ho : (s.φ q).order ≤ (s.φ p).order) :
    IsUnit (⟨algebraMap Poly2 FK p / algebraMap Poly2 FK q,
      p, q, hq, ho, rfl⟩ : s.subalg) ↔ p ≠ 0 ∧ (s.φ p).order = (s.φ q).order := by
  constructor
  · rintro ⟨u, hu⟩
    have hp0 : p ≠ 0 := by
      rintro rfl
      have hu0 : (u : s.subalg) = 0 := Subtype.ext (by simpa using congr_arg Subtype.val hu)
      have h1 := u.mul_inv
      rw [hu0, zero_mul] at h1
      exact zero_ne_one h1
    have hinv : algebraMap Poly2 FK q / algebraMap Poly2 FK p ∈ s.subalg := by
      have : ((u⁻¹ : s.subalgˣ) : s.subalg).1 =
          algebraMap Poly2 FK q / algebraMap Poly2 FK p := by
        have hmul : (u : s.subalg).1 * ((u⁻¹ : s.subalgˣ) : s.subalg).1 = 1 := congr_arg Subtype.val u.val_inv
        have hu' : (u : s.subalg).1 =
            algebraMap Poly2 FK p / algebraMap Poly2 FK q := congr_arg Subtype.val hu
        rw [hu'] at hmul
        have hpF := pomane hp0
        have hqF := pomane hq
        exact mul_left_cancel₀ (div_ne_zero hpF hqF)
          (hmul.trans ((div_mul_div_cancel₀ hqF).trans (div_self hpF)).symm)
      rw [← this]; exact (u⁻¹ : s.subalgˣ).1.2
    exact ⟨hp0, le_antisymm ((s.order_le_iff hp0).mp hinv) ho⟩
  · rintro ⟨hp0, heq⟩
    have hpF := pomane hp0
    have hqF := pomane hq
    exact ⟨⟨_, ⟨algebraMap Poly2 FK q / algebraMap Poly2 FK p, q, p, hp0, heq.le, rfl⟩,
      Subtype.ext ((div_mul_div_cancel₀ hqF).trans (div_self hpF)),
      Subtype.ext ((div_mul_div_cancel₀ hpF).trans (div_self hqF))⟩, rfl⟩
instance SDVR.valuationRing (s : SDVR) : ValuationRing s.subalg := by
  rw [ValuationRing.iff_dvd_total]
  refine ⟨?_⟩
  rintro ⟨_, p₁, q₁, hq₁, ho₁, rfl⟩ ⟨_, p₂, q₂, hq₂, ho₂, rfl⟩
  by_cases hp₁ : p₁ = 0
  · right; refine ⟨0, Subtype.ext ?_⟩; simp [hp₁]
  · by_cases hp₂ : p₂ = 0
    · left; refine ⟨0, Subtype.ext ?_⟩; simp [hp₂]
    · rcases le_total ((s.φ (p₁ * q₂)).order) ((s.φ (p₂ * q₁)).order) with h | h
      · left
        refine ⟨⟨algebraMap Poly2 FK (p₂ * q₁) / algebraMap Poly2 FK (p₁ * q₂),
          p₂ * q₁, p₁ * q₂, mul_ne_zero hp₁ hq₂, h, rfl⟩, Subtype.ext ?_⟩
        change _ = (algebraMap Poly2 FK p₁ / algebraMap Poly2 FK q₁) * _
        simp only [map_mul]
        field_simp [pomane hp₁, pomane hq₁, pomane hq₂]
      · right
        refine ⟨⟨algebraMap Poly2 FK (p₁ * q₂) / algebraMap Poly2 FK (p₂ * q₁),
          p₁ * q₂, p₂ * q₁, mul_ne_zero hp₂ hq₁, h, rfl⟩, Subtype.ext ?_⟩
        change _ = (algebraMap Poly2 FK p₂ / algebraMap Poly2 FK q₂) * _
        simp only [map_mul]
        field_simp [pomane hp₂, pomane hq₁, pomane hq₂]
instance SDVR.isLocalRing (s : SDVR) : IsLocalRing s.subalg := inferInstance
lemma SDVR.isIntegrallyClosed (s : SDVR) : IsIntegrallyClosed s.subalg := by
  haveI : IsFractionRing s.subalg FK :=
    { map_units := fun ⟨y, hy⟩ => IsUnit.mk0 y.1 (fun h => mem_nonZeroDivisors_iff_ne_zero.mp hy (Subtype.ext h))
      surj := fun z => by
        rcases IsFractionRing.div_surjective (A := Poly2) z with ⟨a, b, hb, rfl⟩
        have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
        have ha_mem : algebraMap Poly2 FK a ∈ s.subalg := ⟨a, 1, one_ne_zero, by rw [map_one, PowerSeries.order_one]; exact bot_le, by rw [map_one, div_one]⟩
        have hb_mem : algebraMap Poly2 FK b ∈ s.subalg := ⟨b, 1, one_ne_zero, by rw [map_one, PowerSeries.order_one]; exact bot_le, by rw [map_one, div_one]⟩
        have hbS : (⟨algebraMap Poly2 FK b, hb_mem⟩ : s.subalg) ≠ 0 := fun h => pomane hb0 (congr_arg Subtype.val h)
        exact ⟨(⟨_, ha_mem⟩, ⟨⟨_, hb_mem⟩, mem_nonZeroDivisors_iff_ne_zero.mpr hbS⟩), div_mul_cancel₀ _ (pomane hb0)⟩
      exists_of_eq := fun h => ⟨1, Subtype.ext (by change (1 : FK) * _ = 1 * _; rw [one_mul, one_mul]; exact h)⟩ }
  rw [isIntegrallyClosed_iff FK]
  rintro z ⟨P, hPmon, hPz⟩
  by_cases hz : z ∈ s.subalg
  · exact ⟨⟨z, hz⟩, rfl⟩
  · exfalso
    have hz0 : z ≠ 0 := fun h => hz (h ▸ s.subalg.zero_mem)
    have hinv_mem : z⁻¹ ∈ s.subalg := by
      rcases IsFractionRing.div_surjective (A := Poly2) z with ⟨a, b, hb, rfl⟩
      have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
      have ha0 : a ≠ 0 := fun h => hz0 (by simp [h])
      have hnot : ¬ (s.φ b).order ≤ (s.φ a).order := fun hle => hz ⟨a, b, hb0, hle, rfl⟩
      exact ⟨b, a, ha0, (lt_of_not_ge hnot).le, inv_div (algebraMap Poly2 FK a) (algebraMap Poly2 FK b)⟩
    let d := P.natDegree
    have hd_pos : 0 < d := by
      by_contra h0; have hd0 : d = 0 := by omega
      have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hPmon hd0
      rw [hP1, Polynomial.eval₂_one] at hPz; exact one_ne_zero hPz
    have hev := hPz
    rw [moeqX hPmon (rfl : P.natDegree = d), Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum] at hev
    have hmul := congr_arg (fun w : FK => w * (z⁻¹) ^ (d - 1)) hev
    simp only [zero_mul, add_mul, Finset.sum_mul] at hmul
    have hfirst : z ^ d * (z⁻¹) ^ (d - 1) = z := by
      have h1 : z ^ d = z ^ (d - 1) * z := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
      rw [h1, mul_comm (z ^ (d - 1)) z, mul_assoc, ← mul_pow, mul_inv_cancel₀ hz0, one_pow, mul_one]
    rw [hfirst] at hmul
    have hsum_mem : (∑ i ∈ Finset.range d, Polynomial.eval₂ (algebraMap s.subalg FK) z (Polynomial.monomial i (P.coeff i)) * (z⁻¹) ^ (d - 1)) ∈ s.subalg := by
      refine s.subalg.sum_mem fun i hi => ?_
      have hilt : i ≤ d - 1 := by have := Finset.mem_range.mp hi; omega
      rw [Polynomial.eval₂_monomial, mul_assoc]
      have hzp : z ^ i * (z⁻¹) ^ (d - 1) = (z⁻¹) ^ (d - 1 - i) := by
        have hsub : d - 1 = i + (d - 1 - i) := by omega
        conv_lhs => rw [hsub, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hz0, one_pow, one_mul]
      rw [hzp]; exact s.subalg.mul_mem (P.coeff i).2 (s.subalg.pow_mem hinv_mem _)
    exact hz (eq_neg_of_add_eq_zero_left hmul ▸ s.subalg.neg_mem hsum_mem)
lemma SDVR.eval0_eq_const (s : SDVR) (p : Poly2) :
    PowerSeries.constantCoeff (s.φ p) = algebraMap BK CF (eval0 p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have h1 : eval0 (MvPolynomial.C c) = c := MvPolynomial.aeval_C _ c
    have h2 : s.φ (MvPolynomial.C c) = algebraMap BK CF⟦X⟧ c := s.φ.commutes c
    rw [h1, h2]; rfl
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a i _ =>
    fin_cases i
    · change PowerSeries.constantCoeff (s.φ (a * varU)) = algebraMap BK CF (eval0 (a * varU))
      have hvu : eval0 varU = 0 := by simp [eval0, varU]
      rw [map_mul, map_mul, s.u_zero, mul_zero, map_mul, hvu, mul_zero, map_zero]
    · change PowerSeries.constantCoeff (s.φ (a * varV)) = algebraMap BK CF (eval0 (a * varV))
      have hvv : eval0 varV = 0 := by simp [eval0, varV]
      rw [map_mul, map_mul, s.v_zero, mul_zero, map_mul, hvv, mul_zero, map_zero]
lemma SDVR.order_eq_zero_of_eval0 (s : SDVR) {q : Poly2} (hq : eval0 q ≠ 0) :
    (s.φ q).order = 0 := by
  apply PowerSeries.order_zero_of_unit
  rw [PowerSeries.isUnit_iff_constantCoeff, s.eval0_eq_const]
  exact Ne.isUnit fun h => hq ((algebraMap BK CF).injective (h.trans (map_zero _).symm))
lemma SDVR.pos_order_of_eval0_zero (s : SDVR) {p : Poly2} (hp : eval0 p = 0) :
    0 < (s.φ p).order := by
  by_contra h
  have h0 : (s.φ p).order = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h)
  have hnz : s.φ p ≠ 0 := fun hz => by simp [hz] at h0
  have hc : PowerSeries.coeff (s.φ p).order.toNat (s.φ p) ≠ 0 := PowerSeries.coeff_order hnz
  rw [h0, ENat.toNat_zero, PowerSeries.coeff_zero_eq_constantCoeff, s.eval0_eq_const, hp, map_zero] at hc
  exact hc rfl
lemma SDVR.localA_le (s : SDVR) : locA ≤ s.subalg := by
  rintro _ ⟨p, q, hq, rfl⟩
  exact ⟨p, q, poneze hq, by rw [s.order_eq_zero_of_eval0 hq]; exact bot_le, rfl⟩
lemma SDVR.dominates (s : SDVR) (a : locA) : Subalgebra.inclusion s.localA_le a ∈ IsLocalRing.maximalIdeal s.subalg ↔
      a ∈ IsLocalRing.maximalIdeal locA := by
  rcases a with ⟨_, p, q, hq, rfl⟩
  rw [memalo, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have hq0 := poneze hq
  have hqo := s.order_eq_zero_of_eval0 hq
  have ho : (s.φ q).order ≤ (s.φ p).order := by rw [hqo]; exact bot_le
  have hev : evalA ⟨algebraMap Poly2 FK p / algebraMap Poly2 FK q, p, q, hq, rfl⟩ =
      eval0 p / eval0 q := by
    have ha_eq : (⟨algebraMap Poly2 FK p / algebraMap Poly2 FK q,
        p, q, hq, rfl⟩ : locA) * pToA q = pToA p :=
      Subtype.ext (div_mul_cancel₀ _ (pom1 hq))
    have := congr_arg evalA ha_eq
    rw [map_mul, evpo, evpo] at this
    exact eq_div_of_mul_eq hq this
  rw [hev, div_eq_zero_iff, or_iff_left hq]
  change ¬ IsUnit (⟨algebraMap Poly2 FK p / algebraMap Poly2 FK q,
    p, q, hq0, ho, rfl⟩ : s.subalg) ↔ eval0 p = 0
  rw [s.isUnit_iff hq0 ho, hqo]
  constructor
  · intro h
    by_contra hp0
    exact h ⟨poneze hp0, s.order_eq_zero_of_eval0 hp0⟩
  · rintro hp0 ⟨_, hpo⟩
    exact (s.pos_order_of_eval0_zero hp0).ne' hpo
lemma SDVR.ex_isq2 (s : SDVR) :
    let uS : s.subalg := Subalgebra.inclusion s.localA_le uA
    ∃ m z : s.subalg, 1 - 2 * m ^ 2 = 2 * uS ^ 2 * z := by
  intro uS
  rcases s.has_sqrt2 with ⟨p, q, hq, ho, hlt⟩
  let c₀ : s.subalg := ⟨algebraMap Poly2 FK p / algebraMap Poly2 FK q, p, q, hq, ho, rfl⟩
  let err₀ : s.subalg := c₀ ^ 2 - 2
  have herr₀ : err₀ ∈ IsLocalRing.maximalIdeal s.subalg := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    have heq : err₀.1 = algebraMap Poly2 FK (p ^ 2 - 2 * q ^ 2) /
        algebraMap Poly2 FK (q ^ 2) := by
      change (algebraMap Poly2 FK p / algebraMap Poly2 FK q) ^ 2 - 2 = _
      simp only [map_sub, map_pow, map_mul, map_ofNat]
      field_simp [pomane hq]
    have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
    have herr_eq : err₀ = ⟨_, p ^ 2 - 2 * q ^ 2, q ^ 2, hq2, hlt.le, rfl⟩ := Subtype.ext heq
    rw [herr_eq, s.isUnit_iff hq2 hlt.le]
    rintro ⟨_, heqo⟩
    exact hlt.ne' heqo
  have h2u : IsUnit (2 : s.subalg) := twoU s.subalg
  have hc₀2u : IsUnit (c₀ ^ 2) := by
    have : c₀ ^ 2 = 2 * (1 + ↑h2u.unit⁻¹ * err₀) := by
      simp [err₀, mul_add, ← mul_assoc]
    rw [this]
    refine h2u.mul ?_
    have hmem : (↑h2u.unit⁻¹ : s.subalg) * err₀ ∈ IsLocalRing.maximalIdeal s.subalg := Ideal.mul_mem_left _ _ herr₀
    by_contra hnu
    have h1m : (1 : s.subalg) + ↑h2u.unit⁻¹ * err₀ ∈ IsLocalRing.maximalIdeal s.subalg := (IsLocalRing.mem_maximalIdeal _).mpr hnu
    have : (1 : s.subalg) ∈ IsLocalRing.maximalIdeal s.subalg := by
      have := Ideal.sub_mem _ h1m hmem; simpa using this
    exact (IsLocalRing.maximalIdeal.isMaximal s.subalg).ne_top
      (Ideal.eq_top_of_isUnit_mem _ this isUnit_one)
  have hc₀u : IsUnit c₀ := by
    rcases hc₀2u with ⟨u, hu⟩
    exact IsUnit.of_mul_eq_one (c₀ * ↑u⁻¹)
      (by rw [← mul_assoc, ← sq, ← hu, Units.mul_inv])
  have hpow_dvd : ∃ k : ℕ, 2 * uS ^ 2 ∣ err₀ ^ (2 ^ k) := by
    by_cases he0 : err₀ = 0
    · exact ⟨1, 0, by simp [he0]⟩
    · rcases err₀ with ⟨_, pe, qe, hqe, hoe, hval⟩
      have hpe0 : pe ≠ 0 := by
        rintro rfl; apply he0; apply Subtype.ext
        exact hval.trans (by simp)
      have hlt_e : (s.φ qe).order < (s.φ pe).order := lt_of_le_of_ne hoe fun heqo =>
        (IsLocalRing.mem_maximalIdeal _).mp herr₀
          (by
            have : (⟨_, pe, qe, hqe, hoe, hval⟩ : s.subalg) =
                ⟨_, pe, qe, hqe, hoe, rfl⟩ := Subtype.ext hval
            rw [this]; exact (s.isUnit_iff hqe hoe).mpr ⟨hpe0, heqo.symm⟩)
      have hpe_fin : (s.φ pe).order ≠ ⊤ := (PowerSeries.order_finite_iff_ne_zero.mpr
        (fun h => hpe0 (s.inj (h.trans (map_zero _).symm)))).ne
      have hqe_fin : (s.φ qe).order ≠ ⊤ := (PowerSeries.order_finite_iff_ne_zero.mpr
        (fun h => hqe (s.inj (h.trans (map_zero _).symm)))).ne
      have hu_fin : (s.φ (varU ^ 2)).order ≠ ⊤ := (PowerSeries.order_finite_iff_ne_zero.mpr
        (fun h => pow_ne_zero 2 vaneze (s.inj (h.trans (map_zero _).symm)))).ne
      let ope : ℕ := (s.φ pe).order.toNat
      let oqe : ℕ := (s.φ qe).order.toNat
      let ou2 : ℕ := (s.φ (varU ^ 2)).order.toNat
      have hope : (s.φ pe).order = ope := (ENat.natCast_toNat hpe_fin).symm
      have hoqe : (s.φ qe).order = oqe := (ENat.natCast_toNat hqe_fin).symm
      have hou2 : (s.φ (varU ^ 2)).order = ou2 := (ENat.natCast_toNat hu_fin).symm
      have hlt_nat : oqe < ope := by
        rw [hope, hoqe] at hlt_e; exact_mod_cast hlt_e
      let K : ℕ := ou2 + 1
      have h2K : ou2 + 2 ^ K * oqe ≤ 2 ^ K * ope := by
        have h1 : ou2 < 2 ^ K := lt_trans (Nat.lt_succ_self ou2) Nat.lt_two_pow_self
        have h2 : oqe + 1 ≤ ope := hlt_nat
        have h3 : 2 ^ K * (oqe + 1) ≤ 2 ^ K * ope := Nat.mul_le_mul_left _ h2
        linarith
      refine ⟨K, ?_⟩
      suffices uS ^ 2 ∣ (⟨_, pe, qe, hqe, hoe, hval⟩ : s.subalg) ^ (2 ^ K) by
        rcases this with ⟨t, ht⟩
        refine ⟨↑h2u.unit⁻¹ * t, ?_⟩
        rw [ht]
        have h2i : (2 : s.subalg) * ↑h2u.unit⁻¹ = 1 := h2u.mul_val_inv
        symm
        calc 2 * uS ^ 2 * (↑h2u.unit⁻¹ * t) = (2 * ↑h2u.unit⁻¹) * (uS ^ 2 * t) := by ring
          _ = uS ^ 2 * t := by rw [h2i, one_mul]
      have hord_div : (s.φ (varU ^ 2 * qe ^ (2 ^ K))).order ≤ (s.φ (pe ^ (2 ^ K))).order := by
        rw [map_mul, PowerSeries.order_mul, hou2, map_pow (s.φ) qe, PowerSeries.order_pow, hoqe, map_pow (s.φ) pe, PowerSeries.order_pow, hope, nsmul_eq_mul, nsmul_eq_mul]
        exact_mod_cast h2K
      refine ⟨⟨algebraMap Poly2 FK (pe ^ (2 ^ K)) /
          algebraMap Poly2 FK (varU ^ 2 * qe ^ (2 ^ K)),
        pe ^ (2 ^ K), varU ^ 2 * qe ^ (2 ^ K),
        mul_ne_zero (pow_ne_zero 2 vaneze) (pow_ne_zero _ hqe),
        hord_div, rfl⟩, Subtype.ext ?_⟩
      simp only [SubmonoidClass.coe_pow, MulMemClass.coe_mul, hval]
      have huS_val : (uS : FK) = algebraMap Poly2 FK varU := by
        change (uA : FK) = _; simp [uA, pToA]
      rw [huS_val, (algebraMap Poly2 FK).map_mul, (algebraMap Poly2 FK).map_pow, (algebraMap Poly2 FK).map_pow, (algebraMap Poly2 FK).map_pow, div_pow]
      field_simp [pomane vaneze, pomane hqe]
  rcases hpow_dvd with ⟨K, z₀, hz₀⟩
  have hnewton : ∀ n : ℕ, ∃ (c : s.subalgˣ) (v : s.subalgˣ),
      (c : s.subalg) ^ 2 - 2 = (v : s.subalg) * err₀ ^ (2 ^ n) := by
    intro n
    induction n with
    | zero => exact ⟨hc₀u.unit, 1, by simp [err₀]⟩
    | succ k ihk =>
      rcases ihk with ⟨c, v, hcv⟩
      let half : s.subalgˣ := h2u.unit⁻¹
      let c_val : s.subalg := (half : s.subalg) * ((c : s.subalg) + 2 * ↑c⁻¹)
      have hsq : c_val ^ 2 - 2 =
          ((half * c⁻¹) ^ 2 : s.subalgˣ) * ((c : s.subalg) ^ 2 - 2) ^ 2 := by
        have h2h : (2 : s.subalg) * (half : s.subalg) = 1 := h2u.mul_val_inv
        have hcc : (c : s.subalg) * ↑c⁻¹ = 1 := c.mul_inv
        simp only [c_val, Units.val_pow_eq_pow_val, Units.val_mul]
        calc ((half : s.subalg) * (↑c + 2 * ↑c⁻¹)) ^ 2 - 2
            = (half : s.subalg) ^ 2 * (↑c ^ 2 + 4 * (↑c * ↑c⁻¹) + 4 * (↑c⁻¹) ^ 2) -
                1 ^ 2 * 2 := by ring
          _ = (half : s.subalg) ^ 2 * (↑c ^ 2 + 4 * 1 + 4 * (↑c⁻¹) ^ 2) -
                ((2 : s.subalg) * ↑half) ^ 2 * 2 := by rw [hcc, ← h2h]
          _ = (half : s.subalg) ^ 2 * (1 ^ 2 * ↑c ^ 2 - 4 * 1 ^ 2 + 4 * (↑c⁻¹) ^ 2) := by ring
          _ = (half : s.subalg) ^ 2 *
                ((↑c * ↑c⁻¹) ^ 2 * ↑c ^ 2 - 4 * (↑c * ↑c⁻¹) ^ 2 + 4 * (↑c⁻¹) ^ 2) := by
                rw [hcc]
          _ = (↑half * ↑c⁻¹) ^ 2 * (↑c ^ 2 - 2) ^ 2 := by ring
      have hsq' : c_val ^ 2 - 2 =
          (((half * c⁻¹) ^ 2 * v ^ 2 : s.subalgˣ) : s.subalg) * err₀ ^ (2 ^ (k + 1)) := by
        rw [hsq, hcv]
        have hpow : (err₀ ^ (2 ^ k)) ^ 2 = err₀ ^ (2 ^ (k + 1)) := by rw [← pow_mul, pow_succ]
        simp only [Units.val_mul, Units.val_pow_eq_pow_val, mul_pow, hpow]; ring
      have hc_val_u : IsUnit c_val := by
        have hmem : c_val ^ 2 - 2 ∈ IsLocalRing.maximalIdeal s.subalg := by
          rw [hsq']
          exact Ideal.mul_mem_left _ _
            (Ideal.pow_mem_of_mem _ herr₀ _ (Nat.two_pow_pos (k + 1)))
        have hcu2 : IsUnit (c_val ^ 2) := by
          by_contra hnu
          have hm1 := (IsLocalRing.mem_maximalIdeal _).mpr hnu
          have h2m : (2 : s.subalg) ∈ IsLocalRing.maximalIdeal s.subalg := by
            have := Ideal.sub_mem _ hm1 hmem; simpa using this
          exact (IsLocalRing.maximalIdeal.isMaximal s.subalg).ne_top
            (Ideal.eq_top_of_isUnit_mem _ h2m h2u)
        rcases hcu2 with ⟨u, hu⟩
        exact IsUnit.of_mul_eq_one (c_val * ↑u⁻¹)
          (by rw [← mul_assoc, ← sq, ← hu, Units.mul_inv])
      exact ⟨hc_val_u.unit, (half * c⁻¹) ^ 2 * v ^ 2, hsq'⟩
  rcases hnewton K with ⟨c, v, hcv⟩
  let half : s.subalg := ↑h2u.unit⁻¹
  have h2h : (2 : s.subalg) * half = 1 := h2u.mul_val_inv
  refine ⟨half * (c : s.subalg), -half * (v : s.subalg) * z₀, ?_⟩
  have h1 : 1 - 2 * (half * (c : s.subalg)) ^ 2 = -half * ((c : s.subalg) ^ 2 - 2) := by
    calc 1 - 2 * (half * (c : s.subalg)) ^ 2
        = 1 - (2 * half) * half * (c : s.subalg) ^ 2 := by ring
      _ = (2 * half) - 1 * half * (c : s.subalg) ^ 2 := by rw [h2h]
      _ = -half * ((c : s.subalg) ^ 2 - 2) := by ring
  rw [h1, hcv, hz₀]; ring
noncomputable def toUV (p : Poly2) : (BK[X])[X] :=
  MvPolynomial.aeval (fun i : Fin 2 =>
    if i = 0 then Polynomial.C (Polynomial.X : BK[X]) else Polynomial.X) p
lemma toeqin : Function.Injective toUV := by
  intro p q hpq
  let uHom : Poly2 →+* (BK[X])[X] :=
    (MvPolynomial.aeval (R := BK) (fun i : Fin 2 =>
      if i = 0 then Polynomial.C (Polynomial.X : BK[X]) else Polynomial.X)).toRingHom
  let inv : (BK[X])[X] →+* Poly2 := Polynomial.eval₂RingHom
      (Polynomial.eval₂RingHom MvPolynomial.C varU) varV
  have hcomp : inv.comp uHom = RingHom.id Poly2 := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change inv (toUV (MvPolynomial.C c)) = MvPolynomial.C c
      rw [toUV, MvPolynomial.aeval_C]
      change inv (Polynomial.C (Polynomial.C c)) = MvPolynomial.C c
      simp [inv]
    · intro i
      change inv (toUV (MvPolynomial.X i)) = MvPolynomial.X i
      rw [toUV, MvPolynomial.aeval_X]
      fin_cases i
      · simp [inv, varU]
      · simp [inv, varV]
  have hleft : ∀ r : Poly2, inv (toUV r) = r := fun r =>
    RingHom.congr_fun hcomp r
  rw [← hleft p, ← hleft q, hpq]
noncomputable def frUV : (BK[X])[X] →+* Poly2 := Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C varU) varV
lemma frto (r : Poly2) : frUV (toUV r) = r := by
  let uHom : Poly2 →+* (BK[X])[X] :=
    (MvPolynomial.aeval (R := BK) (fun i : Fin 2 => if i = 0 then Polynomial.C (Polynomial.X : BK[X]) else Polynomial.X)).toRingHom
  have hcomp : frUV.comp uHom = RingHom.id Poly2 := by
    apply MvPolynomial.ringHom_ext
    · intro c; change frUV (toUV (MvPolynomial.C c)) = MvPolynomial.C c
      rw [toUV, MvPolynomial.aeval_C]; change frUV (Polynomial.C (Polynomial.C c)) = MvPolynomial.C c; simp [frUV]
    · intro i; change frUV (toUV (MvPolynomial.X i)) = MvPolynomial.X i
      rw [toUV, MvPolynomial.aeval_X]; fin_cases i <;> simp [frUV, varU, varV]
  exact RingHom.congr_fun hcomp r
lemma vadvof {r : Poly2} (h : ∀ j, ((toUV r).coeff j).coeff 0 = 0) : varU ∣ r := by
  refine ⟨frUV (∑ j ∈ Finset.range ((toUV r).natDegree + 1), Polynomial.monomial j (((toUV r).coeff j) /ₘ Polynomial.X)), ?_⟩
  have hvu : frUV (Polynomial.C Polynomial.X) = varU := by simp [frUV]
  symm
  rw [← hvu, ← map_mul]
  conv_rhs => rw [← frto r]
  apply congr_arg frUV
  ext j : 1
  simp only [Finset.mul_sum, Polynomial.C_mul_monomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with hj
  · set fj : BK[X] := (toUV r).coeff j
    have h0 : fj.coeff 0 = 0 := h j
    ext m
    rcases m with _ | k
    · rw [Polynomial.coeff_X_mul_zero, h0]
    · have hdiv := congr_arg (fun q : BK[X] => q.coeff (k + 1))
        (Polynomial.modByMonic_add_div fj Polynomial.X)
      have hmod0 : (fj %ₘ Polynomial.X).coeff (k + 1) = 0 := Polynomial.coeff_eq_zero_of_degree_lt
          ((Polynomial.degree_modByMonic_lt fj Polynomial.monic_X).trans_le
            (by rw [Polynomial.degree_X]; exact_mod_cast Nat.succ_pos k))
      rwa [Polynomial.coeff_add, hmod0, zero_add] at hdiv
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge fun hle => hj (Nat.lt_succ_of_le hle))).symm
lemma evseeq (u₀ v₀ : CF⟦X⟧) (p : Poly2) :
    (MvPolynomial.aeval (R := BK) (fun i : Fin 2 => if i = 0 then u₀ else v₀) p) =
      Polynomial.eval₂
        (Polynomial.eval₂RingHom (PowerSeries.C.comp (algebraMap BK CF)) u₀)
        v₀ (toUV p) := by
  let lhs : Poly2 →+* CF⟦X⟧ :=
    (MvPolynomial.aeval (R := BK) (fun i : Fin 2 => if i = 0 then u₀ else v₀)).toRingHom
  let uHom : Poly2 →+* (BK[X])[X] :=
    (MvPolynomial.aeval (R := BK) (fun i : Fin 2 =>
      if i = 0 then Polynomial.C (Polynomial.X : BK[X]) else Polynomial.X)).toRingHom
  let ev : (BK[X])[X] →+* CF⟦X⟧ := Polynomial.eval₂RingHom
      (Polynomial.eval₂RingHom (PowerSeries.C.comp (algebraMap BK CF)) u₀) v₀
  have hcomp : lhs = ev.comp uHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change lhs (MvPolynomial.C c) = ev (toUV (MvPolynomial.C c))
      rw [show lhs (MvPolynomial.C c) = algebraMap BK CF⟦X⟧ c from MvPolynomial.aeval_C _ c, toUV, MvPolynomial.aeval_C]
      change algebraMap BK CF⟦X⟧ c = ev (Polynomial.C (Polynomial.C c))
      simp only [ev, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.comp_apply, PowerSeries.algebraMap_apply]
    · intro i
      change lhs (MvPolynomial.X i) = ev (toUV (MvPolynomial.X i))
      simp only [lhs, toUV, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
      fin_cases i <;> simp [ev]
  exact RingHom.congr_fun hcomp p
private lemma seaein (L₀ : Subfield CF) {e : ℕ} (he : 0 < e) (k : ℕ) (w₀ : CF⟦X⟧) (hw₀ : ∀ n, PowerSeries.coeff n w₀ ∈ L₀) (γ : CF) (hγ : ∀ P : L₀[X], Polynomial.eval₂ L₀.subtype γ P = 0 → P = 0) :
    Function.Injective (MvPolynomial.aeval (R := BK)
      (fun i : Fin 2 => if i = 0 then (PowerSeries.X : CF⟦X⟧) ^ e
        else w₀ + PowerSeries.C γ * PowerSeries.X ^ k)) := by
  let φ := MvPolynomial.aeval (R := BK)
    (fun i : Fin 2 => if i = 0 then (PowerSeries.X : CF⟦X⟧) ^ e
      else w₀ + PowerSeries.C γ * PowerSeries.X ^ k)
  rw [RingHom.injective_iff_ker_eq_bot, Submodule.eq_bot_iff]
  intro p hp
  have hp0 : φ p = 0 := hp
  have hbase_mem : ∀ c : BK, algebraMap BK CF c ∈ L₀ := fun c => by
    have hc : c = (ba1 c : BK) :=
      ba1.injective (by rw [map_ratCast, Rat.cast_id])
    rw [hc, map_ratCast]; exact SubfieldClass.ratCast_mem L₀ _
  let wL : L₀⟦X⟧ := PowerSeries.mk fun n => ⟨PowerSeries.coeff n w₀, hw₀ n⟩
  let uHom : BK[X] →+* L₀⟦X⟧ := Polynomial.eval₂RingHom
      { toFun := fun c => PowerSeries.C ⟨algebraMap BK CF c, hbase_mem c⟩
        map_one' := by
          have h1 : (⟨algebraMap BK CF 1, hbase_mem 1⟩ : L₀) = 1 :=
            Subtype.ext (map_one _)
          rw [h1, map_one]
        map_mul' := fun a b => by simp [← map_mul]
        map_zero' := by
          have h0 : (⟨algebraMap BK CF 0, hbase_mem 0⟩ : L₀) = 0 :=
            Subtype.ext (map_zero _)
          rw [h0, map_zero]
        map_add' := fun a b => by simp [← map_add] }
      ((PowerSeries.X : L₀⟦X⟧) ^ e)
  let Q : (L₀⟦X⟧)[X] := ((toUV p).map uHom).comp
    (Polynomial.C wL + Polynomial.C ((PowerSeries.X : L₀⟦X⟧) ^ k) * Polynomial.X)
  let mapL : L₀⟦X⟧ →+* CF⟦X⟧ := PowerSeries.map L₀.subtype
  have hQ_ev : Polynomial.eval₂ mapL (PowerSeries.C γ) Q = 0 := by
    have : Polynomial.eval₂ mapL (PowerSeries.C γ) Q = φ p := by
      simp only [Q, Polynomial.eval₂_comp, Polynomial.eval₂_map, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
      rw [show φ p = _ from evseeq _ _ p]
      congr 1
      · apply Polynomial.ringHom_ext'
        · ext c; simp [uHom, mapL, PowerSeries.map_C]
        · simp [uHom, mapL]
      · have hwL : mapL wL = w₀ := by ext n; simp [mapL, wL]
        simp [hwL, mapL, mul_comm (PowerSeries.C γ)]
    rw [this, hp0]
  have hQ0 : Q = 0 := by
    ext j n
    have hslice' : ∑ i ∈ Finset.range (Q.natDegree + 1),
        Polynomial.monomial i (PowerSeries.coeff n (Q.coeff i)) = 0 := by
      apply hγ
      have := congr_arg (PowerSeries.coeff n) hQ_ev
      rw [map_zero, Polynomial.eval₂_eq_sum_range, map_sum] at this
      rw [Polynomial.eval₂_finsetSum]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans this
      simp [Polynomial.eval₂_monomial, mapL, ← map_pow, PowerSeries.coeff_mul_C]
    by_cases hj : j < Q.natDegree + 1
    · have := congr_arg (fun r : L₀[X] => r.coeff j) hslice'
      simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hj] using this
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt
        (Nat.lt_of_not_ge fun hle => hj (Nat.lt_succ_of_le hle))]
  have hmap0 : (toUV p).map uHom = 0 := by
    by_contra hne
    let P1 := (toUV p).map uHom
    let d := P1.natDegree
    have hlc : P1.coeff d ≠ 0 := fun h => hne (Polynomial.leadingCoeff_eq_zero.mp h)
    have hQd : Q.coeff d = P1.coeff d * (PowerSeries.X : L₀⟦X⟧) ^ (k * d) := by
      have hsplit : P1 = ∑ i ∈ Finset.range (d + 1), Polynomial.monomial i (P1.coeff i) := by
        ext i : 1
        simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
        split_ifs with hi
        · rfl
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt
            (Nat.lt_of_not_ge fun h => hi (Nat.lt_succ_of_le h))
      change (P1.comp _).coeff d = _
      rw [hsplit, Polynomial.sum_comp, Polynomial.finsetSum_coeff, Finset.sum_eq_single d]
      · rw [Polynomial.monomial_comp, Polynomial.coeff_C_mul]
        have hpow_d : ∀ m : ℕ, ((Polynomial.C wL + Polynomial.C ((PowerSeries.X : L₀⟦X⟧) ^ k) * Polynomial.X) ^ m).coeff m = (PowerSeries.X : L₀⟦X⟧) ^ (k * m) := fun m => by
          induction m with
          | zero => simp
          | succ j ihj =>
            have hzj : ((Polynomial.C wL + Polynomial.C ((PowerSeries.X : L₀⟦X⟧) ^ k) * Polynomial.X) ^ j).coeff (j + 1) = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by
                have h1 : (Polynomial.C wL + Polynomial.C ((PowerSeries.X : L₀⟦X⟧) ^ k) * Polynomial.X).natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans (max_le (by rw [Polynomial.natDegree_C]; exact Nat.zero_le 1) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
                exact (Polynomial.natDegree_pow_le.trans (le_trans (Nat.mul_le_mul_left j h1) (Nat.mul_one j).le)).trans_lt
                  (Nat.lt_succ_self j))
            rw [pow_succ, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C, hzj, zero_mul, zero_add, ← mul_assoc, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, ihj, Nat.mul_succ, pow_add]
        rw [hpow_d d, ← hsplit]
      · intro i hi hid
        have hilt : i < d := by have := Finset.mem_range.mp hi; omega
        have hzi : ((Polynomial.C wL +
            Polynomial.C ((PowerSeries.X : L₀⟦X⟧) ^ k) * Polynomial.X) ^ i).coeff d = 0 := by
          apply Polynomial.coeff_eq_zero_of_natDegree_lt
          have hlin : (Polynomial.C wL +
              Polynomial.C ((PowerSeries.X : L₀⟦X⟧) ^ k) * Polynomial.X).natDegree ≤ 1 := by
            compute_degree
          exact (Polynomial.natDegree_pow_le.trans (by nlinarith)).trans_lt hilt
        rw [Polynomial.monomial_comp, Polynomial.coeff_C_mul, hzi, mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) h
    rw [hQ0, Polynomial.coeff_zero] at hQd
    exact hlc ((mul_eq_zero.mp hQd.symm).resolve_right (pow_ne_zero _ PowerSeries.X_ne_zero))
  have huHom_inj : Function.Injective uHom := by
    intro a b hab
    ext m
    have := congr_arg (fun f : L₀⟦X⟧ => (PowerSeries.coeff (e * m) f).1) hab
    have hcoeff : ∀ r : BK[X], (PowerSeries.coeff (e * m) (uHom r)).1 =
        algebraMap BK CF (r.coeff m) := fun r => by
      simp only [uHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range, map_sum, AddSubmonoidClass.coe_finset_sum]
      by_cases hm : m < r.natDegree + 1
      · rw [Finset.sum_eq_single m]
        · simp [← pow_mul, mul_comm e m, PowerSeries.coeff_C_mul_X_pow]
        · intro i _ him
          have hne : e * m ≠ e * i := fun h => him (mul_left_cancel₀ he.ne' h).symm
          simp [← pow_mul, PowerSeries.coeff_C_mul_X_pow, hne]
        · intro h; exact absurd (Finset.mem_range.mpr hm) h
      · have hrm : r.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        conv_rhs => rw [hrm, (algebraMap BK CF).map_zero]
        apply Finset.sum_eq_zero
        intro i hi
        have hilt : i < m := by have := Finset.mem_range.mp hi; omega
        have hne : e * m ≠ e * i := fun h => hilt.ne' (mul_left_cancel₀ he.ne' h)
        simp [← pow_mul, PowerSeries.coeff_C_mul_X_pow, hne]
    rw [hcoeff a, hcoeff b] at this
    exact (algebraMap BK CF).injective this
  apply toeqin
  rw [show toUV 0 = 0 by simp [toUV]]
  ext i : 1
  rw [Polynomial.coeff_zero]
  apply huHom_inj
  have hci := congr_arg (fun r : (L₀⟦X⟧)[X] => r.coeff i) hmap0
  simpa only [Polynomial.coeff_map, Polynomial.coeff_zero, map_zero] using hci
private lemma potatw (P : (CF⟦X⟧)[X]) (v₀ ε : CF⟦X⟧) : ∃ H : CF⟦X⟧,
      P.eval (v₀ + ε) = P.eval v₀ + P.derivative.eval v₀ * ε + ε ^ 2 * H := by
  refine Polynomial.induction_on' P ?_ ?_
  · rintro a b ⟨Ha, ha⟩ ⟨Hb, hb⟩
    refine ⟨Ha + Hb, ?_⟩
    simp only [Polynomial.eval_add, Polynomial.derivative_add, ha, hb]; ring
  · intro n c
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      rcases ih with ⟨Hk, hk⟩
      have h1 : Polynomial.eval (v₀ + ε) (Polynomial.monomial k c) = c * (v₀ + ε) ^ k := Polynomial.eval_monomial
      simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial] at hk
      refine ⟨(c * (k : CF⟦X⟧) * v₀ ^ (k - 1)) + v₀ * Hk + ε * Hk, ?_⟩
      simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial]
      have hmul : c * (v₀ + ε) ^ (k + 1) = (v₀ + ε) * (c * (v₀ + ε) ^ k) := by
        rw [pow_succ]; ring
      rw [hmul, hk]
      rcases k with _ | m
      · simp; ring
      · have hsub : m + 1 - 1 = m := rfl
        have hpow1 : v₀ ^ (m + 1 + 1) = v₀ ^ m * v₀ * v₀ := by rw [pow_succ, pow_succ]
        have hpow2 : v₀ ^ (m + 1) = v₀ ^ m * v₀ := by rw [pow_succ]
        rw [hsub, hpow1, hpow2]; push_cast; ring
private lemma exseof (P Q q : Poly2.{u}) (hQ0 : Q ≠ 0) (hq_irr : Irreducible q) (hq_dvd_Q : q ∣ Q) (hq_ndvd_P : ¬ q ∣ P) (hu_dvd_q : varU ∣ q) (s2 : CF.{u}) (hs2 : s2 ^ 2 = 2) (hs2_0 : s2 ≠ 0) :
    ∃ s : SDVR.{u}, algebraMap Poly2 FK P / algebraMap Poly2 FK Q ∉ s.subalg := by
  classical
  have hu_ndvd_P : ¬ varU ∣ P := fun hd => hq_ndvd_P (by
    rcases hu_dvd_q with ⟨c, rfl⟩
    have hcu : IsUnit c :=
      (hq_irr.isUnit_or_isUnit rfl).resolve_left (prva).not_isUnit
    rcases hd with ⟨t, rfl⟩
    exact ⟨↑hcu.unit⁻¹ * t, by calc varU * t = varU * (c * ↑hcu.unit⁻¹) * t := by rw [hcu.mul_val_inv, mul_one]
      _ = varU * c * (↑hcu.unit⁻¹ * t) := by ring⟩)
  let p0 : CF⟦X⟧ := MvPolynomial.aeval (R := BK)
    (fun i : Fin 2 => if i = 0 then (0 : CF⟦X⟧) else PowerSeries.X) P
  have hp0_ne : p0 ≠ 0 := by
    intro hz; apply hu_ndvd_P
    have hcoeff0 : ∀ j, ((toUV P).coeff j).coeff 0 = 0 := fun j => by
      have := congr_arg (PowerSeries.coeff j) hz
      rw [map_zero, show p0 = _ from evseeq 0 PowerSeries.X P, Polynomial.eval₂_eq_sum_range, map_sum] at this
      by_cases hj : j < (toUV P).natDegree + 1
      · rw [Finset.sum_eq_single j] at this
        · simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_at_zero, RingHom.comp_apply, PowerSeries.coeff_C_mul_X_pow, ↓reduceIte] at this
          exact (algebraMap BK CF).injective (by simpa using this)
        · intro i _ hij; simp [hij.symm]
        · intro h; exact absurd (Finset.mem_range.mpr hj) h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
          (Nat.lt_of_not_ge fun hle => hj (Nat.lt_succ_of_le hle)), Polynomial.coeff_zero]
    exact vadvof hcoeff0
  let r : ℕ := p0.order.toNat
  have hr_eq : (p0.order : ℕ∞) = r := (ENat.natCast_toNat ((PowerSeries.order_finite_iff_ne_zero.mpr hp0_ne).ne)).symm
  let N : ℕ := r + 1
  have hN_pos : 0 < N := Nat.succ_pos r
  rcases extrov (fun _ => s2) with ⟨γ, hγ⟩
  let L₀ := Subfield.closure (Set.range fun _ : ℕ => s2)
  have hs2_L : s2 ∈ L₀ := Subfield.subset_closure ⟨0, rfl⟩
  let u₀ : CF⟦X⟧ := PowerSeries.C s2 * PowerSeries.X ^ N + PowerSeries.C γ * PowerSeries.X ^ (N + 1)
  let φ : Poly2 →ₐ[BK] CF⟦X⟧ :=
    MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then u₀ else PowerSeries.X)
  have hφ_inj : Function.Injective φ := by
    let sw : Poly2 ≃ₐ[BK] Poly2 := MvPolynomial.renameEquiv BK (Equiv.swap 0 1)
    have hcomp : Function.Injective (φ.comp sw.toAlgHom) := by
      have heq : φ.comp sw.toAlgHom = MvPolynomial.aeval (R := BK)
          (fun i : Fin 2 => if i = 0 then (PowerSeries.X : CF⟦X⟧) ^ 1
            else PowerSeries.C s2 * PowerSeries.X ^ N +
              PowerSeries.C γ * PowerSeries.X ^ (N + 1)) := by
        apply MvPolynomial.algHom_ext; intro i; fin_cases i
        · change φ (sw (MvPolynomial.X 0)) = _; rw [show sw (MvPolynomial.X 0) = MvPolynomial.X 1 from MvPolynomial.rename_X _ 0]; simp [φ]
        · change φ (sw (MvPolynomial.X 1)) = _; rw [show sw (MvPolynomial.X 1) = MvPolynomial.X 0 from MvPolynomial.rename_X _ 1]; simp [φ, u₀]
      rw [heq]; refine seaein L₀ Nat.one_pos (N + 1) (PowerSeries.C s2 * PowerSeries.X ^ N) (fun n => ?_) γ hγ
      rw [PowerSeries.coeff_C_mul_X_pow]; split_ifs with hni
      · exact hs2_L
      · exact L₀.zero_mem
    intro a b hab
    have h1 : (φ.comp sw.toAlgHom) (sw.symm a) = (φ.comp sw.toAlgHom) (sw.symm b) := by
      change φ (sw (sw.symm a)) = φ (sw (sw.symm b))
      rwa [sw.apply_symm_apply, sw.apply_symm_apply]
    exact sw.symm.injective (hcomp h1)
  have hu₀_ord : u₀.order = N := by
    refine PowerSeries.order_eq_nat.mpr ⟨?_, fun m hm => ?_⟩
    · simp [u₀, PowerSeries.coeff_C_mul_X_pow, hs2_0]
    · simp [u₀, PowerSeries.coeff_C_mul_X_pow, hm.ne, show m ≠ N + 1 by omega]
  let dvr : SDVR.{u} :=
    { φ := φ
      inj := hφ_inj
      u_zero := by rw [show φ varU = u₀ by simp [φ, varU]]; simp [u₀, map_pow, zero_pow hN_pos.ne', zero_pow (Nat.succ_ne_zero N)]
      v_zero := by rw [show φ varV = PowerSeries.X by simp [φ, varV], PowerSeries.constantCoeff_X]
      has_sqrt2 := by
        refine ⟨varU, varV ^ N, pow_ne_zero N van1, ?_, ?_⟩
        · have hvN : (φ (varV ^ N)).order = N := by
            simp [φ, varV, PowerSeries.order_X_pow]
          have huo : (φ varU).order = N := by simpa [φ, varU] using hu₀_ord
          rw [hvN, huo]
        · have hv2 : (φ ((varV ^ N) ^ 2)).order = (2 * N : ℕ) := by
            simp [φ, varV, ← pow_mul, mul_comm N 2, PowerSeries.order_X_pow]
          rw [hv2]
          have hdiff : φ (varU ^ 2 - 2 * (varV ^ N) ^ 2) = PowerSeries.X ^ (2 * N + 1) *
                (PowerSeries.C (2 * s2 * γ) + PowerSeries.C (γ ^ 2) * PowerSeries.X) := by
            have h1 : φ varU = u₀ := by simp [φ, varU]
            have h2 : φ varV = PowerSeries.X := by simp [φ, varV]
            simp only [map_sub, map_pow, map_mul, map_ofNat, h1, h2, u₀]
            have h2C : (PowerSeries.C s2 : CF⟦X⟧) ^ 2 = 2 := by
              rw [← map_pow, hs2, map_ofNat]
            calc (PowerSeries.C s2 * PowerSeries.X ^ N +
                    PowerSeries.C γ * PowerSeries.X ^ (N + 1)) ^ 2 -
                  2 * (PowerSeries.X ^ N) ^ 2
                = ((PowerSeries.C s2) ^ 2 - 2) * PowerSeries.X ^ (2 * N) + 2 * PowerSeries.C s2 * PowerSeries.C γ * PowerSeries.X ^ (2 * N + 1) +
                  (PowerSeries.C γ) ^ 2 * PowerSeries.X ^ (2 * N + 2) := by
                    simp only [pow_add, pow_mul]; ring
              _ = _ := by
                    rw [h2C, sub_self, zero_mul, zero_add, ← map_ofNat PowerSeries.C 2, ← map_mul, ← map_mul, ← map_pow]
                    simp only [pow_add, pow_one]; ring
          rw [hdiff, PowerSeries.order_mul, PowerSeries.order_X_pow]
          calc ((2 * N : ℕ) : ℕ∞) < ((2 * N + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self _
            _ ≤ ((2 * N + 1 : ℕ) : ℕ∞) + _ := le_self_add }
  refine ⟨dvr, ?_⟩
  rw [dvr.order_le_iff hQ0, not_le]
  have hP_ord : (φ P).order = r := by
    apply PowerSeries.order_eq_nat.mpr
    have hcong : ∀ m < N, PowerSeries.coeff m (φ P) = PowerSeries.coeff m p0 := by
      intro m hm
      have hdiff_dvd : PowerSeries.X ^ N ∣ φ P - p0 := by
        let ψ0 : Poly2 →ₐ[BK] CF⟦X⟧ :=
          MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then (0 : CF⟦X⟧) else PowerSeries.X)
        have hstep : ∀ R : Poly2, PowerSeries.X ^ N ∣ φ R - ψ0 R := by
          intro R
          induction R using MvPolynomial.induction_on with
          | C c => simp [φ, ψ0]
          | add a b ha hb =>
            rw [map_add, map_add, add_sub_add_comm]; exact dvd_add ha hb
          | mul_X a i ha =>
            fin_cases i
            · rw [map_mul, map_mul]
              simp only [Fin.zero_eta]
              have h1 : φ (MvPolynomial.X 0) = u₀ := by simp [φ]
              have h2 : ψ0 (MvPolynomial.X 0) = 0 := by simp [ψ0]
              rw [h1, h2, mul_zero, sub_zero]
              have hu_dvd : PowerSeries.X ^ N ∣ u₀ :=
                ⟨PowerSeries.C s2 + PowerSeries.C γ * PowerSeries.X, by
                  simp only [u₀, pow_succ]; ring⟩
              exact dvd_mul_of_dvd_right hu_dvd _
            · rw [map_mul, map_mul]
              simp only [Fin.mk_one]
              have h1 : φ (MvPolynomial.X 1) = PowerSeries.X := by
                simp [φ, show (1 : Fin 2) ≠ 0 by omega]
              have h2 : ψ0 (MvPolynomial.X 1) = PowerSeries.X := by
                simp [ψ0, show (1 : Fin 2) ≠ 0 by omega]
              rw [h1, h2, ← sub_mul]; exact dvd_mul_of_dvd_left ha _
        exact hstep P
      rcases hdiff_dvd with ⟨t, ht⟩
      have := congr_arg (PowerSeries.coeff m) ht
      rw [map_sub, PowerSeries.coeff_X_pow_mul', if_neg (by omega)] at this
      exact sub_eq_zero.mp this
    refine ⟨?_, fun m hm => ?_⟩
    · rw [hcong r (by omega)]
      exact PowerSeries.coeff_order hp0_ne
    · rw [hcong m (by omega)]
      exact PowerSeries.coeff_of_lt_order m (by rw [hr_eq]; exact_mod_cast hm)
  have hQ_ord : ((N : ℕ) : ℕ∞) ≤ (φ Q).order := by
    rcases hu_dvd_q.trans hq_dvd_Q with ⟨Q₁, rfl⟩
    rw [map_mul, PowerSeries.order_mul]
    have : (φ varU).order = N := by simpa [φ, varU] using hu₀_ord
    rw [this]; exact le_self_add
  rw [hP_ord]
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self r) hQ_ord
private lemma exseno (P Q q : Poly2.{u}) (hP0 : P ≠ 0) (hQ0 : Q ≠ 0) (hq_irr : Irreducible q) (hq_dvd_Q : q ∣ Q) (hq_ev0 : eval0 q = 0) (hq_ndvd_P : ¬ q ∣ P)
    (hu_dvd_q : ¬ varU ∣ q) (s2 : CF.{u}) (hs2 : s2 ^ 2 = 2) (hs2_0 : s2 ≠ 0) :
    ∃ s : SDVR.{u}, algebraMap Poly2 FK P / algebraMap Poly2 FK Q ∉ s.subalg := by
  classical
  have hq0 : q ≠ 0 := hq_irr.ne_zero
  let baseToPS : BK[X] →+* CF⟦X⟧ := Polynomial.eval₂RingHom (PowerSeries.C.comp (algebraMap BK CF)) PowerSeries.X
  let gq : (CF⟦X⟧)[X] := (toUV q).map baseToPS
  have hgq_0 : PowerSeries.constantCoeff (gq.coeff 0) = 0 := by
    have h1 : MvPolynomial.aeval (R := BK) (fun _ : Fin 2 => (0 : CF⟦X⟧)) q = Polynomial.eval₂ (Polynomial.eval₂RingHom (PowerSeries.C.comp (algebraMap BK CF)) 0) 0 (toUV q) := by
      simpa using evseeq (0 : CF⟦X⟧) 0 q
    have h2 : MvPolynomial.aeval (R := BK) (fun _ : Fin 2 => (0 : CF⟦X⟧)) q = algebraMap BK CF⟦X⟧ (eval0 q) := by
      have hcomp : MvPolynomial.aeval (R := BK) (fun _ : Fin 2 => (0 : CF⟦X⟧)) = (Algebra.ofId BK CF⟦X⟧).comp eval0 := by
        apply MvPolynomial.algHom_ext; intro i; simp [eval0]
      exact AlgHom.congr_fun hcomp q
    rw [hq_ev0, map_zero] at h2
    have h3 := congr_arg PowerSeries.constantCoeff (h1.symm.trans h2)
    rw [Polynomial.eval₂_at_zero, map_zero] at h3
    simp only [gq, Polynomial.coeff_map, baseToPS, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range, map_sum] at h3 ⊢
    rw [← h3]; refine Finset.sum_congr rfl fun i _ => ?_; rcases i with _ | i <;> simp
  have hgq_nz : ∃ k, PowerSeries.constantCoeff (gq.coeff k) ≠ 0 := by
    by_contra hall; push Not at hall
    apply hu_dvd_q
    have hcoeff0 : ∀ j, ((toUV q).coeff j).coeff 0 = 0 := fun j => by
      have := hall j
      simp only [gq, Polynomial.coeff_map, baseToPS, Polynomial.coe_eval₂RingHom] at this
      have hc : PowerSeries.constantCoeff
          (Polynomial.eval₂ (PowerSeries.C.comp (algebraMap BK CF))
            PowerSeries.X ((toUV q).coeff j)) =
          algebraMap BK CF (((toUV q).coeff j).coeff 0) := by
        rw [Polynomial.eval₂_eq_sum_range, map_sum]
        by_cases h0 : 0 < ((toUV q).coeff j).natDegree + 1
        · rw [Finset.sum_eq_single 0]
          · simp
          · intro i _ hi; simp [hi]
          · intro h; exact absurd (Finset.mem_range.mpr h0) h
        · omega
      rw [hc] at this
      exact (algebraMap BK CF).injective (by simpa using this)
    exact vadvof hcoeff0
  let d := Nat.find hgq_nz
  have hd_spec : PowerSeries.constantCoeff (gq.coeff d) ≠ 0 := Nat.find_spec hgq_nz
  have hd_low : ∀ i < d, PowerSeries.constantCoeff (gq.coeff i) = 0 := fun i hi =>
    Classical.not_not.mp (Nat.find_min hgq_nz hi)
  have hd_pos : 0 < d := by
    by_contra h0; have : d = 0 := by omega
    exact hd_spec (this ▸ hgq_0)
  rcases expuro d hd_pos gq hd_low hd_spec with ⟨e, he, v₀, hv₀0, hqv₀⟩
  let uMap : BK[X] →+* CF⟦X⟧ := (su he).comp baseToPS
  have huMap_eq : uMap = Polynomial.eval₂RingHom
      (PowerSeries.C.comp (algebraMap BK CF)) (PowerSeries.X ^ e) := by
    ext c
    · simp [uMap, baseToPS, suC]
    · simp [uMap, baseToPS, suX]
  have huMap_ne : ∀ f : BK[X], f ≠ 0 → uMap f ≠ 0 := by
    intro f hf h0
    let m := f.natDegree
    have hm' : f.coeff m ≠ 0 := fun h => hf (Polynomial.leadingCoeff_eq_zero.mp h)
    have := congr_arg (PowerSeries.coeff (e * m)) h0
    rw [map_zero, huMap_eq, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range, map_sum, Finset.sum_eq_single m] at this
    · simp only [RingHom.comp_apply, ← pow_mul, PowerSeries.coeff_C_mul_X_pow, ↓reduceIte] at this
      exact hm' ((algebraMap BK CF).injective (by simpa using this))
    · intro i _ him
      have hne : e * m ≠ e * i := fun h => him (mul_left_cancel₀ he.ne' h).symm
      simp [← pow_mul, PowerSeries.coeff_C_mul_X_pow, hne]
    · intro h
      exact absurd (Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hm'))) h
  have hq_root : ((toUV q).map uMap).eval v₀ = 0 := by
    rw [Polynomial.eval_map]; simpa [gq, uMap, Polynomial.eval₂_map] using hqv₀
  let qU : (BK[X])[X] := toUV q
  have hqU_deg_pos : 0 < qU.natDegree := by
    have hd_le : d ≤ qU.natDegree := by
      by_contra hlt
      exact hd_spec (by
        have h0 : qU.coeff d = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [gq, qU, h0])
    omega
  let hinv2_bij : (BK[X])[X] ≃+* Poly2 :=
    { toFun := frUV
      invFun := toUV
      left_inv := fun P1 => by
        let uHom : Poly2 →+* (BK[X])[X] :=
          (MvPolynomial.aeval (R := BK) (fun i : Fin 2 =>
            if i = 0 then Polynomial.C (Polynomial.X : BK[X]) else Polynomial.X)).toRingHom
        have hc : uHom.comp frUV = RingHom.id (BK[X])[X] := by
          apply Polynomial.ringHom_ext'
          · apply Polynomial.ringHom_ext'
            · apply RingHom.ext; intro c
              have hf : frUV (Polynomial.C (Polynomial.C c)) = MvPolynomial.C c := by
                dsimp only [frUV]; rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
              change toUV (frUV (Polynomial.C (Polynomial.C c))) = Polynomial.C (Polynomial.C c)
              rw [hf, toUV, MvPolynomial.aeval_C]; rfl
            · change toUV (frUV (Polynomial.C Polynomial.X)) = Polynomial.C Polynomial.X
              have hf : frUV (Polynomial.C Polynomial.X) = varU := by
                dsimp only [frUV]; rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
              rw [hf, toUV, varU, MvPolynomial.aeval_X, if_pos rfl]
          · change toUV (frUV Polynomial.X) = Polynomial.X
            have hf : frUV Polynomial.X = varV := by
              dsimp only [frUV]; rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
            rw [hf, toUV, varV, MvPolynomial.aeval_X, if_neg (by omega : (1 : Fin 2) ≠ 0)]
        exact RingHom.congr_fun hc P1
      right_inv := frto
      map_mul' := frUV.map_mul
      map_add' := frUV.map_add }
  have hqU_irr : Irreducible qU := by
    have : Irreducible (hinv2_bij.symm q) := (MulEquiv.irreducible_iff hinv2_bij.symm.toMulEquiv).mpr hq_irr
    have heq : hinv2_bij.symm q = qU := rfl
    rwa [heq] at this
  have hqU_prim : qU.IsPrimitive := hqU_irr.isPrimitive hqU_deg_pos.ne'
  let KU := FractionRing (BK[X])
  have hqKU_irr : Irreducible (qU.map (algebraMap BK[X] KU)) := (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hqU_prim).mp hqU_irr
  have hbezout_nz : ∀ R1 : (BK[X])[X], ¬ (qU.map (algebraMap BK[X] KU) ∣
      R1.map (algebraMap BK[X] KU)) → (R1.map uMap).eval v₀ ≠ 0 := by
    intro R1 hndvd hev0
    have hcopK : IsCoprime (qU.map (algebraMap BK[X] KU))
        (R1.map (algebraMap BK[X] KU)) :=
      hqKU_irr.coprime_iff_not_dvd.mpr hndvd
    rcases hcopK with ⟨A1, B1, hAB⟩
    have hclear : ∀ F : KU[X], ∃ (s : BK[X]) (F0 : (BK[X])[X]),
        s ≠ 0 ∧ F0.map (algebraMap BK[X] KU) = Polynomial.C (algebraMap BK[X] KU s) * F :=
      fun F => by
        have hcd : ∀ i, ∃ (a : BK[X]) (b : nonZeroDivisors BK[X]),
            algebraMap BK[X] KU a / algebraMap BK[X] KU b.1 = F.coeff i := fun i => by
          rcases IsFractionRing.div_surjective (A := BK[X]) (F.coeff i) with ⟨a, b, hb, hab⟩
          exact ⟨a, ⟨b, hb⟩, hab⟩
        choose af bf hbf using hcd
        let s : BK[X] := ∏ i ∈ Finset.range (F.natDegree + 1), (bf i).1
        have hs0 : s ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
          mem_nonZeroDivisors_iff_ne_zero.mp (bf i).2
        let F0 : (BK[X])[X] := ∑ i ∈ Finset.range (F.natDegree + 1), Polynomial.monomial i (af i * ∏ j ∈ (Finset.range (F.natDegree + 1)).erase i, (bf j).1)
        refine ⟨s, F0, hs0, ?_⟩
        ext i
        simp only [F0, Polynomial.map_sum, Polynomial.map_monomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range, Polynomial.coeff_C_mul]
        split_ifs with hi
        · rw [← hbf i, map_mul, map_prod]
          have hsp : s = (bf i).1 * ∏ j ∈ (Finset.range (F.natDegree + 1)).erase i, (bf j).1 := (Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hi)).symm
          have hbiF : algebraMap BK[X] KU (bf i).1 ≠ 0 := fun h =>
            mem_nonZeroDivisors_iff_ne_zero.mp (bf i).2
              (IsFractionRing.injective BK[X] KU (h.trans (map_zero _).symm))
          rw [hsp, map_mul, map_prod, mul_comm (algebraMap BK[X] KU (bf i).1), mul_assoc, mul_div_cancel₀ _ hbiF, mul_comm]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    rcases hclear A1 with ⟨sA, A0, hsA, hA0⟩
    rcases hclear B1 with ⟨sB, B0, hsB, hB0⟩
    have hpoly_eq : Polynomial.C sB * A0 * qU + Polynomial.C sA * B0 * R1 =
        Polynomial.C (sA * sB) := by
      apply Polynomial.map_injective (algebraMap BK[X] KU)
        (IsFractionRing.injective BK[X] KU)
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hA0, hB0, map_mul]
      rw [← mul_one (Polynomial.C (algebraMap BK[X] KU sA) * Polynomial.C (algebraMap BK[X] KU sB)), ← hAB]
      ring
    have hev := congr_arg (fun T : (BK[X])[X] => (T.map uMap).eval v₀) hpoly_eq
    have hqU_root : (qU.map uMap).eval v₀ = 0 := hq_root
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hqU_root, hev0, mul_zero, add_zero] at hev
    exact huMap_ne (sA * sB) (mul_ne_zero hsA hsB) hev.symm
  have hPv₀_nz : ((toUV P).map uMap).eval v₀ ≠ 0 := by
    refine hbezout_nz (toUV P) fun hdvd => hq_ndvd_P ?_
    have hdvd0 : qU ∣ toUV P :=
      (hqU_prim.dvd_iff_fraction_map_dvd_fraction_map (K := KU)).mpr hdvd
    rcases hdvd0 with ⟨T, hT⟩
    exact ⟨frUV T, by
      have := congr_arg frUV hT
      rwa [map_mul, frto, frto] at this⟩
  have hq'v₀_nz : (qU.map uMap).derivative.eval v₀ ≠ 0 := by
    have hder : (qU.map uMap).derivative = qU.derivative.map uMap := Polynomial.derivative_map qU uMap
    rw [hder]
    refine hbezout_nz qU.derivative fun hdvd => ?_
    have hderK : (qU.derivative).map (algebraMap BK[X] KU) =
        (qU.map (algebraMap BK[X] KU)).derivative := (Polynomial.derivative_map qU (algebraMap BK[X] KU)).symm
    rw [hderK] at hdvd
    have hdegK : 0 < (qU.map (algebraMap BK[X] KU)).natDegree := by
      rwa [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective BK[X] KU)]
    have : CharZero KU := charZero_of_injective_algebraMap
      (IsFractionRing.injective BK[X] KU)
    have hder_ne : (qU.map (algebraMap BK[X] KU)).derivative ≠ 0 := fun h0 => by
      let r := qU.map (algebraMap BK[X] KU)
      have hlc : r.derivative.coeff (r.natDegree - 1) =
          r.leadingCoeff * (r.natDegree : KU) := by
        rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hdegK, Polynomial.leadingCoeff]
        congr 1; exact_mod_cast Nat.sub_add_cancel hdegK
      rw [h0, Polynomial.coeff_zero] at hlc
      rcases mul_eq_zero.mp hlc.symm with h1 | h2
      · exact Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt hdegK) h1
      · exact Nat.cast_ne_zero.mpr hdegK.ne' h2
    have hle := Polynomial.natDegree_le_of_dvd hdvd hder_ne
    have hlt := Polynomial.natDegree_derivative_lt hdegK.ne'
    omega
  let pv := ((toUV P).map uMap).eval v₀
  let q'v := (qU.map uMap).derivative.eval v₀
  let r : ℕ := pv.order.toNat
  let m : ℕ := q'v.order.toNat
  have hr_eq : pv.order = r := (ENat.natCast_toNat (PowerSeries.order_finite_iff_ne_zero.mpr hPv₀_nz).ne).symm
  have hm_eq : q'v.order = m := (ENat.natCast_toNat (PowerSeries.order_finite_iff_ne_zero.mpr hq'v₀_nz).ne).symm
  let β : CF := PowerSeries.coeff m q'v
  have hβ0 : β ≠ 0 := PowerSeries.coeff_order hq'v₀_nz
  let M : ℕ := r + 2 * m + 2
  let N : ℕ := e * M - m
  have heM : m < e * M := by
    have : 1 * M ≤ e * M := Nat.mul_le_mul_right M he
    dsimp [M] at this ⊢; omega
  have hNm : N + m = e * M := Nat.sub_add_cancel heM.le
  have hN_gt_r : r < N := by
    have : 1 * M ≤ e * M := Nat.mul_le_mul_right M he
    dsimp [N, M] at this ⊢; omega
  have hN_gt_m : m < N := by
    have : 1 * M ≤ e * M := Nat.mul_le_mul_right M he
    dsimp [N, M] at this ⊢; omega
  have hN_pos : 0 < N := by omega
  let seq : ℕ → CF
    | 0 => s2
    | 1 => β
    | n + 2 => PowerSeries.coeff n v₀
  rcases extrov seq with ⟨γ, hγ⟩
  let L₀ := Subfield.closure (Set.range seq)
  let w₀ : CF⟦X⟧ := v₀ + PowerSeries.C (s2 * β⁻¹) * PowerSeries.X ^ N
  have hw₀_L : ∀ n, PowerSeries.coeff n w₀ ∈ L₀ := fun n => by
    rw [map_add, PowerSeries.coeff_C_mul_X_pow]
    refine L₀.add_mem (Subfield.subset_closure ⟨n + 2, rfl⟩) ?_
    split_ifs
    · exact L₀.mul_mem (Subfield.subset_closure ⟨0, rfl⟩)
        (L₀.inv_mem (Subfield.subset_closure ⟨1, rfl⟩))
    · exact L₀.zero_mem
  let ε : CF⟦X⟧ := PowerSeries.C (s2 * β⁻¹) * PowerSeries.X ^ N + PowerSeries.C γ * PowerSeries.X ^ (N + 1)
  let v : CF⟦X⟧ := v₀ + ε
  have hv_eq : v = w₀ + PowerSeries.C γ * PowerSeries.X ^ (N + 1) := by
    simp only [v, w₀, ε, add_assoc]
  let φ : Poly2 →ₐ[BK] CF⟦X⟧ :=
    MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then PowerSeries.X ^ e else v)
  have hφ_inj : Function.Injective φ := by
    simpa only [φ, hv_eq] using seaein L₀ he (N + 1) w₀ hw₀_L γ hγ
  have hφ_eval : ∀ R : Poly2, φ R = ((toUV R).map uMap).eval v := fun R => by
    rw [show φ R = _ from evseeq _ _ R, Polynomial.eval_map, huMap_eq]
  have hφq_coeff : PowerSeries.coeff (e * M) (φ q) = s2 ∧
      ∀ k < e * M, PowerSeries.coeff k (φ q) = 0 := by
    rw [hφ_eval q]
    rcases potatw (qU.map uMap) v₀ ε with ⟨H, hH⟩
    change (qU.map uMap).eval (v₀ + ε) = _ at hH
    rw [hq_root, zero_add] at hH
    rw [hH]
    have hε_dvd : PowerSeries.X ^ N ∣ ε :=
      ⟨PowerSeries.C (s2 * β⁻¹) + PowerSeries.C γ * PowerSeries.X, by
        simp only [ε, pow_succ]; ring⟩
    have hε2_zero : ∀ k ≤ e * M, PowerSeries.coeff k (ε ^ 2 * H) = 0 := by
      intro k hk
      rcases hε_dvd with ⟨t, ht⟩
      have : ε ^ 2 * H = PowerSeries.X ^ (2 * N) * (t ^ 2 * H) := by
        rw [ht, mul_pow, ← pow_mul]; ring
      rw [this, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
    have hq'v_low : ∀ j < m, PowerSeries.coeff j q'v = 0 := fun j hj =>
      PowerSeries.coeff_of_lt_order j (by rw [hm_eq]; exact_mod_cast hj)
    have hlin : ∀ k ≤ e * M, PowerSeries.coeff k (q'v * ε) =
        if k = e * M then s2 else 0 := by
      intro k hk
      change PowerSeries.coeff k (q'v * (PowerSeries.C (s2 * β⁻¹) * PowerSeries.X ^ N + PowerSeries.C γ * PowerSeries.X ^ (N + 1))) = _
      rw [mul_add, map_add]
      have h2nd : PowerSeries.coeff k
          (q'v * (PowerSeries.C γ * PowerSeries.X ^ (N + 1))) = 0 := by
        rw [show q'v * (PowerSeries.C γ * PowerSeries.X ^ (N + 1)) =
          PowerSeries.X ^ (N + 1) * (q'v * PowerSeries.C γ) by ring,
          PowerSeries.coeff_X_pow_mul']
        split_ifs with hge
        · rw [PowerSeries.coeff_mul_C, hq'v_low _ (by omega), zero_mul]
        · rfl
      rw [h2nd, add_zero, show q'v * (PowerSeries.C (s2 * β⁻¹) * PowerSeries.X ^ N) =
        PowerSeries.X ^ N * (q'v * PowerSeries.C (s2 * β⁻¹)) by ring,
        PowerSeries.coeff_X_pow_mul']
      split_ifs with hge hke
      · have hsub : k - N = m := by omega
        rw [hsub, PowerSeries.coeff_mul_C]
        change β * (s2 * β⁻¹) = s2
        rw [mul_comm s2, ← mul_assoc, mul_inv_cancel₀ hβ0, one_mul]
      · rw [PowerSeries.coeff_mul_C, hq'v_low _ (by omega), zero_mul]
      · exfalso; omega
      · rfl
    refine ⟨?_, fun k hk => ?_⟩
    · rw [map_add, hlin (e * M) le_rfl, if_pos rfl, hε2_zero (e * M) le_rfl, add_zero]
    · rw [map_add, hlin k hk.le, if_neg hk.ne, hε2_zero k hk.le, add_zero]
  have hφq_ord : (φ q).order = (e * M : ℕ) :=
    PowerSeries.order_eq_nat.mpr ⟨by rw [hφq_coeff.1]; exact hs2_0, hφq_coeff.2⟩
  have hφuM_ord : (φ (varU ^ M)).order = (e * M : ℕ) := by
    simp [φ, varU, ← pow_mul, PowerSeries.order_X_pow]
  let dvr : SDVR.{u} :=
    { φ := φ
      inj := hφ_inj
      u_zero := by simp [φ, varU, he.ne']
      v_zero := by simp [φ, varV, v, ε, hv₀0, hN_pos.ne']
      has_sqrt2 := by
        refine ⟨q, varU ^ M, pow_ne_zero M vaneze, by rw [hφq_ord, hφuM_ord], ?_⟩
        have hu2 : (φ ((varU ^ M) ^ 2)).order = (2 * (e * M) : ℕ) := by
          simp [φ, varU, ← pow_mul, PowerSeries.order_X_pow]; ring_nf
        rw [hu2]
        let t : CF⟦X⟧ := PowerSeries.mk fun n => PowerSeries.coeff (e * M + 1 + n) (φ q)
        have hq_fac : φ q = PowerSeries.X ^ (e * M) *
            (PowerSeries.C s2 + PowerSeries.X * t) := by
          ext k
          rw [PowerSeries.coeff_X_pow_mul']
          split_ifs with hge
          · by_cases hk : k = e * M
            · subst hk; simp [hφq_coeff.1]
            · have hpos : k - e * M = (k - e * M - 1) + 1 := by omega
              rw [hpos, map_add, PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero _), zero_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
              have h1 : e * M + 1 ≤ k := Nat.succ_le_of_lt (lt_of_le_of_ne hge (Ne.symm hk))
              rw [show k - e * M - 1 = k - (e * M + 1) from Nat.sub_sub k (e * M) 1, Nat.add_sub_of_le h1]
          · exact hφq_coeff.2 k (by omega)
        have hdiff : φ (q ^ 2 - 2 * (varU ^ M) ^ 2) = PowerSeries.X ^ (2 * (e * M) + 1) *
              (PowerSeries.C (2 * s2) * t + PowerSeries.X * t ^ 2) := by
          have hu1 : φ (varU ^ M) = PowerSeries.X ^ (e * M) := by
            simp [φ, varU, ← pow_mul]
          simp only [map_sub, map_pow, map_mul, map_ofNat, hq_fac, hu1]
          have h2C : (PowerSeries.C s2 : CF⟦X⟧) ^ 2 = 2 := by
            rw [← map_pow, hs2, map_ofNat]
          calc (PowerSeries.X ^ (e * M) * (PowerSeries.C s2 + PowerSeries.X * t)) ^ 2 -
                2 * (PowerSeries.X ^ (e * M)) ^ 2
              = ((PowerSeries.C s2) ^ 2 - 2) * PowerSeries.X ^ (2 * (e * M)) + PowerSeries.X ^ (2 * (e * M) + 1) *
                  (2 * PowerSeries.C s2 * t + PowerSeries.X * t ^ 2) := by
                    simp only [pow_add, pow_mul, pow_one]; ring
            _ = _ := by
                  rw [h2C, sub_self, zero_mul, zero_add, ← map_ofNat PowerSeries.C 2, ← map_mul]
        rw [hdiff, PowerSeries.order_mul, PowerSeries.order_X_pow]
        calc ((2 * (e * M) : ℕ) : ℕ∞) < ((2 * (e * M) + 1 : ℕ) : ℕ∞) := by
              exact_mod_cast Nat.lt_succ_self _
          _ ≤ ((2 * (e * M) + 1 : ℕ) : ℕ∞) + _ := le_self_add }
  refine ⟨dvr, ?_⟩
  rw [dvr.order_le_iff hQ0, not_le]
  have hP_ord : (φ P).order = r := by
    rw [hφ_eval P]
    rcases potatw ((toUV P).map uMap) v₀ ε with ⟨HP, hHP⟩
    have hε_dvd : PowerSeries.X ^ N ∣ ε :=
      ⟨PowerSeries.C (s2 * β⁻¹) + PowerSeries.C γ * PowerSeries.X, by
        simp only [ε, pow_succ]; ring⟩
    have hrem_dvd : PowerSeries.X ^ N ∣
        ((toUV P).map uMap).derivative.eval v₀ * ε + ε ^ 2 * HP := by
      refine dvd_add (dvd_mul_of_dvd_right hε_dvd _) ?_
      rw [sq, mul_assoc]; exact dvd_mul_of_dvd_left hε_dvd _
    rcases hrem_dvd with ⟨tr, htr⟩
    have hcong : ∀ k < N, PowerSeries.coeff k (((toUV P).map uMap).eval v) =
        PowerSeries.coeff k pv := by
      intro k hk
      change PowerSeries.coeff k (((toUV P).map uMap).eval (v₀ + ε)) = _
      rw [hHP, add_assoc, htr, map_add, PowerSeries.coeff_X_pow_mul',
        if_neg (by omega), add_zero]
    refine PowerSeries.order_eq_nat.mpr ⟨?_, fun k hk => ?_⟩
    · rw [hcong r hN_gt_r]; exact PowerSeries.coeff_order hPv₀_nz
    · rw [hcong k (lt_trans hk hN_gt_r)]
      exact PowerSeries.coeff_of_lt_order k (by rw [hr_eq]; exact_mod_cast hk)
  have hQ_ord : ((e * M : ℕ) : ℕ∞) ≤ (φ Q).order := by
    rcases hq_dvd_Q with ⟨Q₁, rfl⟩
    rw [map_mul, PowerSeries.order_mul, hφq_ord]; exact le_self_add
  rw [hP_ord]
  exact lt_of_lt_of_le (by exact_mod_cast (show r < e * M by omega)) hQ_ord
theorem exists_seriesDVR_not_mem (h : FK.{u}) (hh : h ∉ locA) :
    ∃ s : SDVR.{u}, h ∉ s.subalg := by
  classical
  rcases IsFractionRing.div_surjective (A := Poly2) h with ⟨P₀, Q₀, hQ₀_nzd, rfl⟩
  have hQ₀ : Q₀ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hQ₀_nzd
  have hP₀ : P₀ ≠ 0 := by
    rintro rfl; apply hh; exact ⟨0, 1, by simp [eval0], by simp⟩
  letI : GCDMonoid Poly2 := UniqueFactorizationMonoid.toGCDMonoid Poly2
  let g := gcd P₀ Q₀
  have hg_P : g ∣ P₀ := gcd_dvd_left P₀ Q₀
  have hg_Q : g ∣ Q₀ := gcd_dvd_right P₀ Q₀
  rcases hg_P with ⟨P, hP_eq⟩
  rcases hg_Q with ⟨Q, hQ_eq⟩
  have hg0 : g ≠ 0 := fun h0 => by simp [h0, hQ₀] at hQ_eq
  have hP0 : P ≠ 0 := fun h0 => by simp [h0, hP₀] at hP_eq
  have hQ0 : Q ≠ 0 := fun h0 => by simp [h0, hQ₀] at hQ_eq
  have hred : algebraMap Poly2 FK P₀ / algebraMap Poly2 FK Q₀ =
      algebraMap Poly2 FK P / algebraMap Poly2 FK Q := by
    rw [hP_eq, hQ_eq, map_mul, map_mul, mul_div_mul_left _ _ (pomane hg0)]
  rw [hred] at hh ⊢
  have hQ_ev0 : eval0 Q = 0 := by
    by_contra hne; exact hh ⟨P, Q, hne, rfl⟩
  have hQ_nu : ¬ IsUnit Q := fun hu =>
    (hu.map eval0.toRingHom).ne_zero hQ_ev0
  have hcop : IsRelPrime P Q := fun d hdP hdQ => by
    have hdg : d * g ∣ g := by
      have h1 : d * g ∣ P₀ := hP_eq ▸ mul_comm g d ▸ mul_dvd_mul_left g hdP
      have h2 : d * g ∣ Q₀ := hQ_eq ▸ mul_comm g d ▸ mul_dvd_mul_left g hdQ
      exact dvd_gcd h1 h2
    rcases hdg with ⟨u, hu⟩
    exact IsUnit.of_mul_eq_one u (mul_left_cancel₀ hg0 (by
      calc g * (d * u) = d * g * u := by ring
        _ = g * 1 := by rw [← hu, mul_one]))
  have hex_irr : ∃ q : Poly2, Irreducible q ∧ q ∣ Q ∧ eval0 q = 0 := by
    rcases WfDvdMonoid.exists_factors Q hQ0 with ⟨fs, hfs_irr, hfs_prod⟩
    have hev : (fs.map eval0.toRingHom).prod = 0 := by
      rw [← map_multiset_prod]
      rcases hfs_prod with ⟨u, hu⟩
      have := congr_arg eval0.toRingHom hu
      rw [map_mul, show eval0.toRingHom Q = 0 from hQ_ev0] at this
      exact (mul_eq_zero.mp this).resolve_right (u.isUnit.map eval0.toRingHom).ne_zero
    have h0mem : (0 : BK) ∈ fs.map eval0.toRingHom := Multiset.prod_eq_zero_iff.mp hev
    rcases Multiset.mem_map.mp h0mem with ⟨q, hqfs, hqev⟩
    exact ⟨q, hfs_irr q hqfs, (Multiset.dvd_prod hqfs).trans hfs_prod.dvd, hqev⟩
  rcases hex_irr with ⟨q, hq_irr, hq_dvd_Q, hq_ev0⟩
  have hq0 : q ≠ 0 := hq_irr.ne_zero
  have hq_ndvd_P : ¬ q ∣ P := fun hd => hq_irr.not_isUnit (hcop hd hq_dvd_Q)
  rcases exsqtw.{u} with ⟨s2, hs2⟩
  have hs2_0 : s2 ≠ (0 : CF) := fun h0 => by rw [h0] at hs2; norm_num at hs2
  by_cases hu_dvd_q : varU ∣ q
  · exact exseof P Q q hQ0 hq_irr hq_dvd_Q hq_ndvd_P hu_dvd_q s2 hs2 hs2_0
  · exact exseno P Q q hP0 hQ0 hq_irr hq_dvd_Q hq_ev0 hq_ndvd_P hu_dvd_q s2 hs2 hs2_0
instance seriesDVR_nonempty : Nonempty SDVR.{u} := by
  have hnot : uK⁻¹ ∉ locA := by
    rintro ⟨p, q, hq, heq⟩
    have hmul : q = varU * p := poin (by
      have h1 : uK⁻¹ * algebraMap Poly2 FK q = algebraMap Poly2 FK p := (eq_div_iff (pom1 hq)).mp heq
      have h2 : uK * (uK⁻¹ * algebraMap Poly2 FK q) = algebraMap Poly2 FK varU * algebraMap Poly2 FK p := congr_arg (uK * ·) h1
      rwa [← mul_assoc, mul_inv_cancel₀ uKneze, one_mul, ← (algebraMap Poly2 FK).map_mul] at h2)
    apply hq
    rw [hmul, map_mul]
    have : eval0 varU = 0 := by simp [eval0, varU]
    rw [this, zero_mul]
  rcases exists_seriesDVR_not_mem uK⁻¹ hnot with ⟨s, _⟩
  exact ⟨s⟩
theorem sDVR_inf : (⨅ s : SDVR.{u}, s.subalg) = locA.{u} := by
  apply le_antisymm
  · intro h hh
    by_contra hnot
    rcases exists_seriesDVR_not_mem h hnot with ⟨s, hs⟩
    have hle : (⨅ t : SDVR.{u}, t.subalg) ≤ s.subalg := iInf_le _ s
    exact hs (hle hh)
  · exact le_iInf fun s => s.localA_le
end Mo297115
namespace Mo297115
structure IQ (R : Type u) [CommRing R] where
  n : ℕ
  K : Submodule R (Fin n → R)
  B : ((Fin n → R) ⧸ K) →ₗ[R] ((Fin n → R) ⧸ K) →ₗ[R] R
  symm : ∀ a b, B a b = B b a
  rank1 : ∀ a b c, B a b • c = B a c • b
  unimod : ∃ (k : ℕ) (x y : Fin k → (Fin n → R) ⧸ K), ∑ i, B (x i) (y i) = 1
abbrev IQ.Mod {R : Type u} [CommRing R] (Q : IQ R) : Type u :=
  (Fin Q.n → R) ⧸ Q.K
lemma IQ.expand {R : Type u} [CommRing R] (Q : IQ R) {k : ℕ} {x y : Fin k → Q.Mod} (hxy : ∑ i, Q.B (x i) (y i) = 1) (m : Q.Mod) :
    ∑ i, Q.B (x i) m • y i = m := by
  have h : ∀ i, Q.B (x i) m • y i = Q.B (x i) (y i) • m := fun i => Q.rank1 (x i) m (y i)
  simp only [h, ← Finset.sum_smul, hxy, one_smul]
lemma IQ.B_mul_comm {R : Type u} [CommRing R] (Q : IQ R) (a b c d : Q.Mod) :
    Q.B a b * Q.B c d = Q.B a c * Q.B b d := by
  calc Q.B a b * Q.B c d = Q.B (Q.B a b • c) d := by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    _ = Q.B (Q.B a c • b) d := by rw [Q.rank1 a b c]
    _ = Q.B a c * Q.B b d := by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
noncomputable def IQ.mkOfMod {R : Type u} [CommRing R] (M : Type u) [AddCommGroup M] [Module R M] (B : M →ₗ[R] M →ₗ[R] R) (hsym : ∀ a b, B a b = B b a) (hrk1 : ∀ a b c, B a b • c = B a c • b)
    (huni : ∃ (k : ℕ) (x y : Fin k → M), ∑ i, B (x i) (y i) = 1) :
    Σ Q : IQ R, Q.Mod ≃ₗ[R] M := by
  let k : ℕ := Classical.choose huni
  let x : Fin k → M := Classical.choose (Classical.choose_spec huni)
  let y : Fin k → M := Classical.choose (Classical.choose_spec (Classical.choose_spec huni))
  have hxy : ∑ i, B (x i) (y i) = 1 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec huni))
  let surj : (Fin k → R) →ₗ[R] M :=
    { toFun := fun f => ∑ i, f i • y i
      map_add' := fun f g => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r f => by simp [mul_smul, Finset.smul_sum] }
  have hsurj : Function.Surjective surj := fun m =>
    ⟨fun i => B (x i) m, by
      change ∑ i, B (x i) m • y i = m
      simp only [fun i => hrk1 (x i) m (y i), ← Finset.sum_smul, hxy, one_smul]⟩
  let e : ((Fin k → R) ⧸ LinearMap.ker surj) ≃ₗ[R] M := LinearMap.quotKerEquivOfSurjective surj hsurj
  let BQ : ((Fin k → R) ⧸ LinearMap.ker surj) →ₗ[R]
      ((Fin k → R) ⧸ LinearMap.ker surj) →ₗ[R] R :=
    B.compl₁₂ e.toLinearMap e.toLinearMap
  have hBQ : ∀ a b, BQ a b = B (e a) (e b) := fun _ _ => rfl
  refine ⟨{ n := k
            K := LinearMap.ker surj
            B := BQ
            symm := fun a b => hsym (e a) (e b)
            rank1 := fun a b c => e.injective (by
              simp only [map_smul, hBQ]; exact hrk1 (e a) (e b) (e c))
            unimod := ⟨k, fun i => e.symm (x i), fun i => e.symm (y i), by
              simp only [hBQ, LinearEquiv.apply_symm_apply]; exact hxy⟩ }, e⟩
private lemma leq_ss {R M N : Type u} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (a b w : M) (c : R)
    (h : e a - e b = c • e w) : e (a - b) = e (c • w) :=
  (e.map_sub a b).trans (h.trans (e.map_smul c w).symm)
private lemma leq_ssm {R M N : Type u} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) {a b w : M} {c : R}
    (h : a - b = c • w) : e a - e b = c • e w :=
  (e.map_sub a b).symm.trans ((congr_arg e h).trans (e.map_smul c w))
structure FD (R : Type u) [CommRing R] where
  Q : IQ R
  s : Q.Mod
  m : Q.Mod
  hm : ∃ z : R, 1 - Q.B m m = Q.B s s * z
structure FIso {R : Type u} [CommRing R] (d₁ d₂ : FD R) where
  e : d₁.Q.Mod ≃ₗ[R] d₂.Q.Mod
  map_B : ∀ a b, d₂.Q.B (e a) (e b) = d₁.Q.B a b
  map_s : e d₁.s = d₂.s
  map_m : ∃ w : d₂.Q.Mod, e d₁.m - d₂.m = d₂.Q.B d₂.s d₂.s • w
def FIso.refl {R : Type u} [CommRing R] (d : FD R) : FIso d d where
  e := LinearEquiv.refl R d.Q.Mod
  map_B _ _ := rfl
  map_s := rfl
  map_m := ⟨0, by simp⟩
def FIso.symm {R : Type u} [CommRing R] {d₁ d₂ : FD R}
    (f : FIso d₁ d₂) : FIso d₂ d₁ where
  e := f.e.symm
  map_B a b := by
    have := f.map_B (f.e.symm a) (f.e.symm b)
    simp only [LinearEquiv.apply_symm_apply] at this
    exact this.symm
  map_s := f.e.injective (by simp [f.map_s])
  map_m := by
    rcases f.map_m with ⟨w, hw⟩
    refine ⟨-f.e.symm w, f.e.injective ?_⟩
    have hy : d₁.Q.B d₁.s d₁.s = d₂.Q.B d₂.s d₂.s := by
      rw [← f.map_s, f.map_B]
    simp only [map_sub, map_smul, map_neg, LinearEquiv.apply_symm_apply, hy, smul_neg]
    rw [← hw]; abel
def FIso.trans {R : Type u} [CommRing R] {d₁ d₂ d₃ : FD R}
    (f : FIso d₁ d₂) (g : FIso d₂ d₃) : FIso d₁ d₃ where
  e := f.e.trans g.e
  map_B a b := (g.map_B (f.e a) (f.e b)).trans (f.map_B a b)
  map_s := (congr_arg g.e f.map_s).trans g.map_s
  map_m := by
    rcases f.map_m with ⟨w₁, hw₁⟩
    rcases g.map_m with ⟨w₂, hw₂⟩
    have hy : d₂.Q.B d₂.s d₂.s = d₃.Q.B d₃.s d₃.s := by rw [← g.map_s, g.map_B]
    refine ⟨g.e w₁ + w₂, ?_⟩
    change g.e (f.e d₁.m) - d₃.m = _
    have h1 : g.e (f.e d₁.m) - g.e d₂.m = d₃.Q.B d₃.s d₃.s • g.e w₁ := by
      rw [← map_sub, hw₁, map_smul, hy]
    rw [smul_add, ← h1, ← hw₂]; abel
lemma FIso.eq_of_isUnit_two {R : Type u} [CommRing R] (h2 : IsUnit (2 : R))
    {d₁ d₂ : FD R} (f g : FIso d₁ d₂) : f = g := by
  suffices ∀ h : FIso d₁ d₁, h.e = LinearEquiv.refl R d₁.Q.Mod by
    have hfg := this (f.trans g.symm)
    have he : f.e = g.e := LinearEquiv.ext fun a => g.e.symm.injective (by
      have ha := LinearEquiv.congr_fun hfg a
      simpa [FIso.trans, FIso.symm] using ha)
    cases f; cases g; simp only [mk.injEq]; exact he
  intro h
  rcases d₁.Q.unimod with ⟨k, x, y, hxy⟩
  let ε : R := ∑ i, d₁.Q.B (h.e (x i)) (y i)
  have hε_inv : ∀ c : d₁.Q.Mod, ε • h.e c = c := fun c => by
    simp only [ε, Finset.sum_smul]
    have hstep : ∀ i, d₁.Q.B (h.e (x i)) (y i) • h.e c = d₁.Q.B (x i) c • y i := fun i => by
      rw [d₁.Q.rank1 (h.e (x i)) (y i) (h.e c), h.map_B]
    simp only [hstep]
    exact d₁.Q.expand hxy c
  have hε_sq : ε * ε = 1 := by
    calc ε * ε = ∑ i, d₁.Q.B (ε • h.e (x i)) (y i) := by
          simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← Finset.mul_sum, ε]
      _ = ∑ i, d₁.Q.B (x i) (y i) := by simp only [hε_inv]
      _ = 1 := hxy
  have hε_act : ∀ c : d₁.Q.Mod, h.e c = ε • c := fun c => by
    calc h.e c = (ε * ε) • h.e c := by rw [hε_sq, one_smul]
      _ = ε • (ε • h.e c) := mul_smul ε ε _
      _ = ε • c := by rw [hε_inv]
  let y₀ : R := d₁.Q.B d₁.s d₁.s
  have hsy : (1 - ε) * y₀ = 0 := by
    have hs : (1 - ε) • d₁.s = 0 := by
      rw [sub_smul, one_smul, ← hε_act, h.map_s, sub_self]
    calc (1 - ε) * y₀ = d₁.Q.B ((1 - ε) • d₁.s) d₁.s := by
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      _ = 0 := by rw [hs, map_zero, LinearMap.zero_apply]
  rcases h.map_m with ⟨w, hw⟩
  rcases d₁.hm with ⟨z, hz⟩
  have hbm : (1 - ε) * d₁.Q.B d₁.m d₁.m = -y₀ * d₁.Q.B w d₁.m := by
    have hm' : (1 - ε) • d₁.m = -(y₀ • w) := by
      rw [sub_smul, one_smul, ← hε_act, ← hw]; abel
    calc (1 - ε) * d₁.Q.B d₁.m d₁.m = d₁.Q.B ((1 - ε) • d₁.m) d₁.m := by
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      _ = -y₀ * d₁.Q.B w d₁.m := by
          rw [hm', map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul, neg_mul]
  have h1ε : 1 - ε = -y₀ * d₁.Q.B w d₁.m := by
    calc 1 - ε = (1 - ε) * (d₁.Q.B d₁.m d₁.m + (1 - d₁.Q.B d₁.m d₁.m)) := by ring
      _ = (1 - ε) * d₁.Q.B d₁.m d₁.m + (1 - ε) * y₀ * z := by rw [hz]; ring
      _ = -y₀ * d₁.Q.B w d₁.m := by rw [hbm, hsy, zero_mul, add_zero]
  have h2_1ε : (2 : R) * (1 - ε) = 0 := by
    calc (2 : R) * (1 - ε) = (1 - ε) * (1 - ε) := by linear_combination 1 - hε_sq
      _ = (1 - ε) * (-y₀ * d₁.Q.B w d₁.m) := by conv_lhs => arg 2; rw [h1ε]
      _ = -((1 - ε) * y₀) * d₁.Q.B w d₁.m := by ring
      _ = 0 := by rw [hsy, neg_zero, zero_mul]
  have hε1 : ε = 1 := by
    have : 1 - ε = 0 := h2.mul_right_eq_zero.mp h2_1ε
    exact (sub_eq_zero.mp this).symm
  ext c
  rw [hε_act, hε1, one_smul]; rfl
def fo (R : Type u) [CommRing R] : Setoid (FD R) where
  r d₁ d₂ := Nonempty (FIso d₁ d₂)
  iseqv := ⟨fun d => ⟨FIso.refl d⟩,
            fun ⟨f⟩ => ⟨f.symm⟩,
            fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩⟩
def AF (R : Type u) [CommRing R] : Type u := Quotient (fo R)
noncomputable def fQ (R : Type u) [CommRing R] (u : Rˣ) : IQ R where
  n := 1
  K := ⊥
  B :=
    let ev : ((Fin 1 → R) ⧸ (⊥ : Submodule R (Fin 1 → R))) →ₗ[R] R :=
      Submodule.liftQ ⊥ (LinearMap.proj 0) (by simp)
    { toFun := fun a => (u.val * ev a) • ev
      map_add' := fun a b => by ext c; simp [add_mul, mul_add]
      map_smul' := fun r a => by ext c; simp; ring }
  symm a b := by simp; ring
  rank1 a b c := by
    rcases Submodule.Quotient.mk_surjective ⊥ a with ⟨fa, rfl⟩
    rcases Submodule.Quotient.mk_surjective ⊥ b with ⟨fb, rfl⟩
    rcases Submodule.Quotient.mk_surjective ⊥ c with ⟨fc, rfl⟩
    apply (Submodule.quotEquivOfEqBot ⊥ rfl).injective
    ext i; fin_cases i
    change (u.val * fa 0 * fb 0) * fc 0 = (u.val * fa 0 * fc 0) * fb 0
    ring
  unimod := ⟨1,
    fun _ => Submodule.Quotient.mk (fun _ => u.inv),
    fun _ => Submodule.Quotient.mk (fun _ => 1),
    by simp [Submodule.liftQ_apply]⟩
noncomputable def fQEq (R : Type u) [CommRing R] (u : Rˣ) :
    (fQ R u).Mod ≃ₗ[R] R :=
  (Submodule.quotEquivOfEqBot ⊥ rfl).trans (LinearEquiv.funUnique (Fin 1) R R)
lemma fQB (R : Type u) [CommRing R] (u : Rˣ) (a b : (fQ R u).Mod) : (fQ R u).B a b =
      u.val * fQEq R u a * fQEq R u b := by
  rcases Submodule.Quotient.mk_surjective ⊥ a with ⟨fa, rfl⟩
  rcases Submodule.Quotient.mk_surjective ⊥ b with ⟨fb, rfl⟩
  rfl
noncomputable def fFD (R : Type u) [CommRing R] (u : Rˣ) (s m : R)
    (hm : ∃ z : R, 1 - u.val * m ^ 2 = u.val * s ^ 2 * z) : FD R where
  Q := fQ R u
  s := (fQEq R u).symm s
  m := (fQEq R u).symm m
  hm := by
    simp only [fQB, LinearEquiv.apply_symm_apply]
    rcases hm with ⟨z, hz⟩
    exact ⟨z, by simpa only [sq, mul_assoc] using hz⟩
noncomputable def atDat (R : Type u) [CommRing R] (a : R) : FD R :=
  fFD R 1 a 1 ⟨0, by simp⟩
noncomputable def bcBil {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) {M : Type u} [AddCommGroup M] [Module R M] (B : M →ₗ[R] M →ₗ[R] R) :
    letI : Algebra R S := φ.toAlgebra
    (S ⊗[R] M) →ₗ[S] (S ⊗[R] M) →ₗ[S] S := by
  letI : Algebra R S := φ.toAlgebra
  let fR : M →ₗ[R] (S ⊗[R] M) →ₗ[S] S :=
    { toFun := fun a => TensorProduct.AlgebraTensorModule.lift
        { toFun := fun s =>
            { toFun := fun b => s * algebraMap R S (B a b)
              map_add' := fun b₁ b₂ => by simp [map_add, mul_add]
              map_smul' := fun r b => by simp [Algebra.smul_def]; ring }
          map_add' := fun s₁ s₂ => by ext b; simp [add_mul]
          map_smul' := fun s₁ s₂ => by ext b; simp [mul_assoc] }
      map_add' := fun a₁ a₂ => by
        apply TensorProduct.AlgebraTensorModule.ext; intro s b
        simp [map_add, mul_add]
      map_smul' := fun r a => by
        apply TensorProduct.AlgebraTensorModule.ext; intro s b
        simp [Algebra.smul_def]; ring }
  exact TensorProduct.AlgebraTensorModule.lift
    { toFun := fun s => s • fR
      map_add' := fun s₁ s₂ => by ext a x; simp [add_smul]
      map_smul' := fun s₁ s₂ => by ext a x; simp [mul_smul] }
lemma bcBil_t {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) {M : Type u} [AddCommGroup M] [Module R M] (B : M →ₗ[R] M →ₗ[R] R) (s₁ s₂ : S) (a b : M) :
    letI : Algebra R S := φ.toAlgebra
    bcBil φ B (s₁ ⊗ₜ[R] a) (s₂ ⊗ₜ[R] b) = s₁ * s₂ * φ (B a b) := by
  letI : Algebra R S := φ.toAlgebra
  change s₁ * (s₂ * φ (B a b)) = s₁ * s₂ * φ (B a b)
  ring
lemma basy {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) {M : Type u} [AddCommGroup M] [Module R M] (B : M →ₗ[R] M →ₗ[R] R) (hsym : ∀ a b, B a b = B b a) :
    letI : Algebra R S := φ.toAlgebra
    ∀ x y : S ⊗[R] M, bcBil φ B x y = bcBil φ B y x := by
  letI : Algebra R S := φ.toAlgebra
  intro x y
  refine TensorProduct.induction_on x (by simp) (fun s₁ a => ?_)
    (fun u v hu hv => by simp [map_add, hu, hv])
  refine TensorProduct.induction_on y (by simp) (fun s₂ b => ?_)
    (fun u v hu hv => by simp [map_add, hu, hv])
  rw [bcBil_t, bcBil_t, hsym a b, mul_comm s₁ s₂]
lemma bara {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) {M : Type u} [AddCommGroup M] [Module R M] (B : M →ₗ[R] M →ₗ[R] R) (hrk1 : ∀ a b c, B a b • c = B a c • b) :
    letI : Algebra R S := φ.toAlgebra
    ∀ x y z : S ⊗[R] M,
      bcBil φ B x y • z = bcBil φ B x z • y := by
  letI : Algebra R S := φ.toAlgebra
  intro x y z
  refine TensorProduct.induction_on x (by simp) (fun s₁ a => ?_)
    (fun u v hu hv => by simp [map_add, add_smul, hu, hv])
  refine TensorProduct.induction_on y (by simp) (fun s₂ b => ?_)
    (fun u v hu hv => by simp [map_add, add_smul, smul_add, hu, hv])
  refine TensorProduct.induction_on z (by simp) (fun s₃ c => ?_)
    (fun u v hu hv => by simp [map_add, add_smul, smul_add, hu, hv])
  rw [bcBil_t, bcBil_t, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul]
  have h1 : (s₁ * s₂ * φ (B a b) * s₃) ⊗ₜ[R] c =
      (s₁ * s₂ * s₃) ⊗ₜ[R] (B a b • c) := by
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def,
      show algebraMap R S (B a b) = φ (B a b) from rfl]
    congr 1; ring
  have h2 : (s₁ * s₃ * φ (B a c) * s₂) ⊗ₜ[R] b =
      (s₁ * s₂ * s₃) ⊗ₜ[R] (B a c • b) := by
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def,
      show algebraMap R S (B a c) = φ (B a c) from rfl]
    congr 1; ring
  rw [h1, h2, hrk1]
noncomputable def IQ.bcPkg {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (Q : IQ R) :
    letI : Algebra R S := φ.toAlgebra
    Σ Q' : IQ S, Q'.Mod ≃ₗ[S] (S ⊗[R] Q.Mod) :=
  letI : Algebra R S := φ.toAlgebra
  IQ.mkOfMod (S ⊗[R] Q.Mod) (bcBil φ Q.B)
    (basy φ Q.B Q.symm)
    (bara φ Q.B Q.rank1)
    (by
      rcases Q.unimod with ⟨k, x, y, hxy⟩
      refine ⟨k, fun i => (1 : S) ⊗ₜ[R] x i, fun i => (1 : S) ⊗ₜ[R] y i, ?_⟩
      simp only [bcBil_t, mul_one, one_mul, ← map_sum, hxy, map_one])
lemma IQ.mkOfMod_B {R : Type u} [CommRing R] (M : Type u) [AddCommGroup M] [Module R M] (B : M →ₗ[R] M →ₗ[R] R) (hsym hrk huni) (a b) :
    (IQ.mkOfMod M B hsym hrk huni).1.B a b = B ((IQ.mkOfMod M B hsym hrk huni).2 a)
        ((IQ.mkOfMod M B hsym hrk huni).2 b) := rfl
lemma IQ.baseChangePkg_B {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (Q : IQ R) (a b : (Q.bcPkg φ).1.Mod) :
    letI : Algebra R S := φ.toAlgebra
    (Q.bcPkg φ).1.B a b =
      bcBil φ Q.B ((Q.bcPkg φ).2 a) ((Q.bcPkg φ).2 b) := rfl
noncomputable def FD.baseChange {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (d : FD R) : FD S :=
  letI : Algebra R S := φ.toAlgebra
  let pkg := d.Q.bcPkg φ
  { Q := pkg.1
    s := pkg.2.symm ((1 : S) ⊗ₜ[R] d.s)
    m := pkg.2.symm ((1 : S) ⊗ₜ[R] d.m)
    hm := by
      rcases d.hm with ⟨z, hz⟩
      refine ⟨φ z, ?_⟩
      have hB : ∀ a b, pkg.1.B a b = bcBil φ d.Q.B (pkg.2 a) (pkg.2 b) := IQ.mkOfMod_B _ _ _ _ _
      simp only [hB, LinearEquiv.apply_symm_apply, bcBil_t, one_mul]
      rw [← map_mul, ← hz, map_sub, map_one] }
lemma FD.baseChange_B {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (d : FD R) (a b : (d.baseChange φ).Q.Mod) :
    letI : Algebra R S := φ.toAlgebra
    (d.baseChange φ).Q.B a b =
      bcBil φ d.Q.B ((d.Q.bcPkg φ).2 a) ((d.Q.bcPkg φ).2 b) := rfl
lemma FD.bc_s {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (d : FD R) :
    letI : Algebra R S := φ.toAlgebra
    (d.Q.bcPkg φ).2 (d.baseChange φ).s = (1 : S) ⊗ₜ[R] d.s :=
  letI : Algebra R S := φ.toAlgebra
  (d.Q.bcPkg φ).2.apply_symm_apply _
lemma FD.bc_m {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (d : FD R) :
    letI : Algebra R S := φ.toAlgebra
    (d.Q.bcPkg φ).2 (d.baseChange φ).m = (1 : S) ⊗ₜ[R] d.m :=
  letI : Algebra R S := φ.toAlgebra
  (d.Q.bcPkg φ).2.apply_symm_apply _
lemma FD.bc_Bs {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (d : FD R) :
    (d.baseChange φ).Q.B (d.baseChange φ).s (d.baseChange φ).s = φ (d.Q.B d.s d.s) := by
  letI : Algebra R S := φ.toAlgebra
  rw [d.baseChange_B φ, d.bc_s φ, bcBil_t, one_mul, one_mul]
noncomputable def FIso.baseChange {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) {d₁ d₂ : FD R} (f : FIso d₁ d₂) :
    FIso (d₁.baseChange φ) (d₂.baseChange φ) := by
  letI : Algebra R S := φ.toAlgebra
  let p₁ := d₁.Q.bcPkg φ
  let p₂ := d₂.Q.bcPkg φ
  let eT : (S ⊗[R] d₁.Q.Mod) ≃ₗ[S] (S ⊗[R] d₂.Q.Mod) := f.e.baseChange R S d₁.Q.Mod d₂.Q.Mod
  refine { e := p₁.2.trans (eT.trans p₂.2.symm)
           map_B := fun a b => ?_
           map_s := ?_
           map_m := ?_ }
  · rw [d₂.baseChange_B φ, d₁.baseChange_B φ]
    have htr : ∀ x, p₂.2 ((p₁.2.trans (eT.trans p₂.2.symm)) x) = eT (p₁.2 x) :=
      fun _ => p₂.2.apply_symm_apply _
    refine (congr_arg₂ (fun x y => bcBil φ d₂.Q.B x y) (htr a) (htr b)).trans ?_
    refine TensorProduct.induction_on (p₁.2 a) (by simp) (fun s₁ x => ?_)
      (fun u v hu hv => by simp [map_add, hu, hv])
    refine TensorProduct.induction_on (p₁.2 b) (by simp) (fun s₂ y => ?_)
      (fun u v hu hv => by simp [map_add, hu, hv])
    change bcBil φ d₂.Q.B (s₁ ⊗ₜ f.e x) (s₂ ⊗ₜ f.e y) = _
    rw [bcBil_t, bcBil_t, f.map_B]
  · apply p₂.2.injective
    calc p₂.2 ((p₁.2.trans (eT.trans p₂.2.symm)) (d₁.baseChange φ).s)
        = eT (p₁.2 (d₁.baseChange φ).s) := p₂.2.apply_symm_apply _
      _ = eT ((1 : S) ⊗ₜ[R] d₁.s) := by rw [d₁.bc_s φ]
      _ = (1 : S) ⊗ₜ[R] f.e d₁.s := rfl
      _ = (1 : S) ⊗ₜ[R] d₂.s := by rw [f.map_s]
      _ = p₂.2 (d₂.baseChange φ).s := (d₂.bc_s φ).symm
  · rcases f.map_m with ⟨w, hw⟩
    refine ⟨p₂.2.symm ((1 : S) ⊗ₜ[R] w), p₂.2.injective (leq_ss p₂.2 _ _ _ _ ?_)⟩
    rw [d₂.bc_Bs φ, p₂.2.apply_symm_apply]
    have hL : p₂.2 ((p₁.2.trans (eT.trans p₂.2.symm)) (d₁.baseChange φ).m) =
        (1 : S) ⊗ₜ[R] f.e d₁.m := by
      calc p₂.2 ((p₁.2.trans (eT.trans p₂.2.symm)) (d₁.baseChange φ).m)
          = eT (p₁.2 (d₁.baseChange φ).m) := p₂.2.apply_symm_apply _
        _ = eT ((1 : S) ⊗ₜ[R] d₁.m) := by rw [d₁.bc_m φ]
        _ = (1 : S) ⊗ₜ[R] f.e d₁.m := rfl
    refine (congr_arg₂ (· - ·) hL (d₂.bc_m φ)).trans ?_
    rw [← TensorProduct.tmul_sub, hw, TensorProduct.tmul_smul]; rfl
noncomputable def FD.baseChangeId {R : Type u} [CommRing R]
    (d : FD R) : FIso (d.baseChange (RingHom.id R)) d := by
  letI : Algebra R R := (RingHom.id R).toAlgebra
  let pkg := d.Q.bcPkg (RingHom.id R)
  let lid : (R ⊗[R] d.Q.Mod) ≃ₗ[R] d.Q.Mod := TensorProduct.lid R d.Q.Mod
  refine { e := pkg.2.trans lid
           map_B := fun a b => ?_
           map_s := by
             change lid (pkg.2 (d.baseChange (RingHom.id R)).s) = d.s
             rw [d.bc_s (RingHom.id R)]; exact one_smul R d.s
           map_m := ⟨0, by
             rw [smul_zero, sub_eq_zero]
             change lid (pkg.2 (d.baseChange (RingHom.id R)).m) = d.m
             rw [d.bc_m (RingHom.id R)]; exact one_smul R d.m⟩ }
  rw [d.baseChange_B (RingHom.id R)]
  change d.Q.B (lid (pkg.2 a)) (lid (pkg.2 b)) = bcBil (RingHom.id R) d.Q.B (pkg.2 a) (pkg.2 b)
  refine TensorProduct.induction_on (pkg.2 a) (by simp) (fun r₁ x => ?_)
    (fun u v hu hv => by simp [map_add, hu, hv])
  refine TensorProduct.induction_on (pkg.2 b) (by simp) (fun r₂ y => ?_)
    (fun u v hu hv => by simp [map_add, hu, hv])
  simp only [lid, TensorProduct.lid_tmul, bcBil_t, map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
  ring
noncomputable def FD.bcComp {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] (φ : R →+* S) (ψ : S →+* T) (d : FD R) :
    FIso ((d.baseChange φ).baseChange ψ) (d.baseChange (ψ.comp φ)) := by
  letI algRS : Algebra R S := φ.toAlgebra
  letI algST : Algebra S T := ψ.toAlgebra
  letI algRT : Algebra R T := (ψ.comp φ).toAlgebra
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let pRS := d.Q.bcPkg φ
  let pST := (d.baseChange φ).Q.bcPkg ψ
  let pRT := d.Q.bcPkg (ψ.comp φ)
  let cancel : (T ⊗[S] (S ⊗[R] d.Q.Mod)) ≃ₗ[T] (T ⊗[R] d.Q.Mod) := TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T d.Q.Mod
  let mid : (T ⊗[S] pRS.1.Mod) ≃ₗ[T] (T ⊗[R] d.Q.Mod) := (pRS.2.baseChange S T pRS.1.Mod (S ⊗[R] d.Q.Mod)).trans cancel
  refine { e := pST.2.trans (mid.trans pRT.2.symm)
           map_B := fun a b => ?_
           map_s := ?_
           map_m := ?_ }
  · rw [d.baseChange_B (ψ.comp φ), (d.baseChange φ).baseChange_B ψ]
    have htr : ∀ x, pRT.2 ((pST.2.trans (mid.trans pRT.2.symm)) x) = mid (pST.2 x) :=
      fun _ => pRT.2.apply_symm_apply _
    refine (congr_arg₂ (fun x y => bcBil (ψ.comp φ) d.Q.B x y) (htr a) (htr b)).trans ?_
    let B1 := bcBil (ψ.comp φ) d.Q.B
    let B2 := bcBil ψ (d.baseChange φ).Q.B
    have htm : ∀ (t₁ : T) (x : (d.baseChange φ).Q.Mod) (t₂ : T) (y : (d.baseChange φ).Q.Mod),
        B1 (mid (t₁ ⊗ₜ[S] x)) (mid (t₂ ⊗ₜ[S] y)) = B2 (t₁ ⊗ₜ[S] x) (t₂ ⊗ₜ[S] y) := by
      intro t₁ x t₂ y
      rw [bcBil_t]
      change bcBil (ψ.comp φ) d.Q.B (cancel (t₁ ⊗ₜ pRS.2 x))
        (cancel (t₂ ⊗ₜ pRS.2 y)) = t₁ * t₂ * ψ (bcBil φ d.Q.B (pRS.2 x) (pRS.2 y))
      refine TensorProduct.induction_on (pRS.2 x)
        (by rw [TensorProduct.tmul_zero, map_zero, map_zero, LinearMap.zero_apply, map_zero,
              LinearMap.zero_apply, map_zero, mul_zero])
        (fun s₁ u => ?_)
        (fun a₁ a₂ h₁ h₂ => by
          rw [TensorProduct.tmul_add, map_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, map_add, mul_add, h₁, h₂])
      refine TensorProduct.induction_on (pRS.2 y)
        (by rw [TensorProduct.tmul_zero, map_zero, map_zero, map_zero, map_zero, mul_zero])
        (fun s₂ v => ?_)
        (fun a₁ a₂ h₁ h₂ => by
          rw [TensorProduct.tmul_add, map_add, map_add, map_add, map_add, mul_add, h₁, h₂])
      change bcBil (ψ.comp φ) d.Q.B ((s₁ • t₁) ⊗ₜ[R] u) ((s₂ • t₂) ⊗ₜ[R] v) = t₁ * t₂ * ψ (bcBil φ d.Q.B (s₁ ⊗ₜ[R] u) (s₂ ⊗ₜ[R] v))
      rw [bcBil_t, bcBil_t, map_mul, map_mul, RingHom.comp_apply]
      change (s₁ • t₁) * (s₂ • t₂) * ψ (φ (d.Q.B u v)) = _
      have hs₁ : s₁ • t₁ = ψ s₁ * t₁ := Algebra.smul_def s₁ t₁
      have hs₂ : s₂ • t₂ = ψ s₂ * t₂ := Algebra.smul_def s₂ t₂
      rw [hs₁, hs₂]; ring
    letI : Algebra S T := algST
    exact TensorProduct.induction_on (pST.2 a)
      ((congr_arg (fun z => B1 z (mid (pST.2 b))) mid.map_zero).trans ((LinearMap.congr_fun B1.map_zero _).trans (LinearMap.congr_fun B2.map_zero (pST.2 b)).symm))
      (fun t₁ x => TensorProduct.induction_on (pST.2 b)
        ((congr_arg (B1 _) mid.map_zero).trans (((B1 _).map_zero).trans ((B2 _).map_zero).symm))
        (htm t₁ x)
        (fun u v hu hv => (congr_arg (B1 _) (mid.map_add u v)).trans
          (((B1 _).map_add _ _).trans ((congr_arg₂ (· + ·) hu hv).trans ((B2 _).map_add u v).symm))))
      (fun u v hu hv => (congr_arg (fun z => B1 z (mid (pST.2 b))) (mid.map_add u v)).trans ((LinearMap.congr_fun (B1.map_add _ _) _).trans
          ((congr_arg₂ (· + ·) hu hv).trans (LinearMap.congr_fun (B2.map_add u v) (pST.2 b)).symm)))
  · apply pRT.2.injective
    have hL : pRT.2 ((pST.2.trans (mid.trans pRT.2.symm)) ((d.baseChange φ).baseChange ψ).s) =
        cancel ((1 : T) ⊗ₜ[S] pRS.2 (d.baseChange φ).s) := by
      calc pRT.2 ((pST.2.trans (mid.trans pRT.2.symm)) ((d.baseChange φ).baseChange ψ).s)
          = mid (pST.2 ((d.baseChange φ).baseChange ψ).s) := pRT.2.apply_symm_apply _
        _ = mid ((1 : T) ⊗ₜ[S] (d.baseChange φ).s) := congr_arg mid ((d.baseChange φ).bc_s ψ)
        _ = cancel ((1 : T) ⊗ₜ[S] pRS.2 (d.baseChange φ).s) := rfl
    refine hL.trans (Eq.trans ?_ (d.bc_s (ψ.comp φ)).symm)
    have h1 : pRS.2 (d.baseChange φ).s = (1 : S) ⊗ₜ[R] d.s := d.bc_s φ
    refine (congr_arg (fun z => cancel ((1 : T) ⊗ₜ[S] z)) h1).trans ?_
    exact (TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul R S T (1 : T) d.s (1 : S)).trans
      (congr_arg (fun c : T => c ⊗ₜ[R] d.s) (one_smul S (1 : T)))
  · refine ⟨0, ?_⟩
    rw [smul_zero, sub_eq_zero]
    apply pRT.2.injective
    have hL : pRT.2 ((pST.2.trans (mid.trans pRT.2.symm)) ((d.baseChange φ).baseChange ψ).m) =
        cancel ((1 : T) ⊗ₜ[S] pRS.2 (d.baseChange φ).m) := by
      calc pRT.2 ((pST.2.trans (mid.trans pRT.2.symm)) ((d.baseChange φ).baseChange ψ).m)
          = mid (pST.2 ((d.baseChange φ).baseChange ψ).m) := pRT.2.apply_symm_apply _
        _ = mid ((1 : T) ⊗ₜ[S] (d.baseChange φ).m) := congr_arg mid ((d.baseChange φ).bc_m ψ)
        _ = cancel ((1 : T) ⊗ₜ[S] pRS.2 (d.baseChange φ).m) := rfl
    refine hL.trans (Eq.trans ?_ (d.bc_m (ψ.comp φ)).symm)
    have h1 : pRS.2 (d.baseChange φ).m = (1 : S) ⊗ₜ[R] d.m := d.bc_m φ
    refine (congr_arg (fun z => cancel ((1 : T) ⊗ₜ[S] z)) h1).trans ?_
    exact (TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul R S T (1 : T) d.m (1 : S)).trans
      (congr_arg (fun c : T => c ⊗ₜ[R] d.m) (one_smul S (1 : T)))
noncomputable def AF.map {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) : AF R → AF S :=
  Quotient.map (FD.baseChange φ) (fun _ _ ⟨f⟩ => ⟨f.baseChange φ⟩)
@[simp]
lemma AF.map_id {R : Type u} [CommRing R] (x : AF R) :
    AF.map (RingHom.id R) x = x := by
  refine Quotient.inductionOn x fun d => Quotient.sound ⟨d.baseChangeId⟩
lemma AF.map_comp {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] (φ : R →+* S) (ψ : S →+* T) (x : AF R) :
    AF.map ψ (AF.map φ x) = AF.map (ψ.comp φ) x := by
  refine Quotient.inductionOn x fun d => Quotient.sound ⟨d.bcComp φ ψ⟩
lemma AF.map_free {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (u : Rˣ) (s m : R) (hm : ∃ z : R, 1 - u.val * m ^ 2 = u.val * s ^ 2 * z) :
    AF.map φ ⟦fFD R u s m hm⟧ = ⟦fFD S (Units.map φ.toMonoidHom u) (φ s) (φ m)
        (let ⟨z, hz⟩ := hm; ⟨φ z, by
          have := congr_arg φ hz
          simpa [map_sub, map_one, map_mul, map_pow] using this⟩)⟧ := by
  letI : Algebra R S := φ.toAlgebra
  apply Quotient.sound
  let d₁ := fFD R u s m hm
  let d₂ := fFD S (Units.map φ.toMonoidHom u) (φ s) (φ m)
    (let ⟨z, hz⟩ := hm; ⟨φ z, by
      have := congr_arg φ hz; simpa [map_sub, map_one, map_mul, map_pow] using this⟩)
  let pkg := d₁.Q.bcPkg φ
  let e1 : (S ⊗[R] (fQ R u).Mod) ≃ₗ[S] S := ((fQEq R u).baseChange R S (fQ R u).Mod R).trans
      { toFun := TensorProduct.rid R S
        invFun := fun s => s ⊗ₜ[R] (1 : R)
        left_inv := fun z => TensorProduct.induction_on z (by simp)
          (fun s r => by
            change (r • s) ⊗ₜ[R] (1 : R) = s ⊗ₜ[R] r
            rw [TensorProduct.smul_tmul, smul_eq_mul, mul_one])
          (fun a b ha hb => by simp [map_add, TensorProduct.add_tmul, ha, hb])
        right_inv := fun s => by simp
        map_add' := map_add _
        map_smul' := fun s z => TensorProduct.induction_on z (by simp)
          (fun s₁ r => by
            change φ r * (s * s₁) = s * (φ r * s₁); ring)
          (fun a b ha hb => by rw [smul_add, map_add, map_add, smul_add, ha, hb]) }
  refine ⟨{ e := pkg.2.trans (e1.trans (fQEq S (Units.map φ.toMonoidHom u)).symm)
            map_B := fun a b => ?_
            map_s := ?_
            map_m := ⟨0, ?_⟩ }⟩
  · let uS := Units.map φ.toMonoidHom u
    refine (fQB S uS _ _).trans (Eq.trans ?_ (d₁.baseChange_B φ a b).symm)
    have htr : ∀ x, fQEq S uS ((pkg.2.trans (e1.trans (fQEq S uS).symm)) x) =
        e1 (pkg.2 x) := fun _ => (fQEq S uS).apply_symm_apply _
    refine (congr_arg₂ (fun x y => (uS : S) * x * y) (htr a) (htr b)).trans ?_
    change φ u.val * e1 (pkg.2 a) * e1 (pkg.2 b) = bcBil φ d₁.Q.B (pkg.2 a) (pkg.2 b)
    let B1 := bcBil φ d₁.Q.B
    have htm : ∀ (s₁ : S) (x : d₁.Q.Mod) (s₂ : S) (y : d₁.Q.Mod),
        φ u.val * e1 (s₁ ⊗ₜ[R] x) * e1 (s₂ ⊗ₜ[R] y) = B1 (s₁ ⊗ₜ[R] x) (s₂ ⊗ₜ[R] y) := by
      intro s₁ x s₂ y
      have hfB : d₁.Q.B x y = u.val * fQEq R u x * fQEq R u y := fQB R u x y
      rw [bcBil_t, hfB]
      change φ u.val * (fQEq R u x • s₁) * (fQEq R u y • s₂) = _
      simp only [Algebra.smul_def, map_mul]
      change φ u.val * (φ (fQEq R u x) * s₁) * (φ (fQEq R u y) * s₂) = _
      ring
    exact TensorProduct.induction_on (pkg.2 a)
      ((congr_arg (fun z => φ u.val * z * e1 (pkg.2 b)) e1.map_zero).trans
        (by rw [mul_zero, zero_mul]; exact (LinearMap.congr_fun B1.map_zero (pkg.2 b)).symm))
      (fun s₁ x => TensorProduct.induction_on (pkg.2 b)
        ((congr_arg (fun z => φ u.val * e1 (s₁ ⊗ₜ[R] x) * z) e1.map_zero).trans ((mul_zero _).trans ((B1 _).map_zero).symm))
        (htm s₁ x)
        (fun v₁ v₂ h₁ h₂ => (congr_arg (fun z => φ u.val * e1 (s₁ ⊗ₜ[R] x) * z)
          (e1.map_add v₁ v₂)).trans ((mul_add _ _ _).trans ((congr_arg₂ (· + ·) h₁ h₂).trans ((B1 _).map_add v₁ v₂).symm))))
      (fun v₁ v₂ h₁ h₂ => (congr_arg (fun z => φ u.val * z * e1 (pkg.2 b))
        (e1.map_add v₁ v₂)).trans (by
          rw [mul_add, add_mul, h₁, h₂]
          exact (LinearMap.congr_fun (B1.map_add v₁ v₂) (pkg.2 b)).symm))
  · let uS := Units.map φ.toMonoidHom u
    apply (fQEq S uS).injective
    calc (fQEq S uS) ((pkg.2.trans (e1.trans (fQEq S uS).symm))
            (d₁.baseChange φ).s)
        = e1 (pkg.2 (d₁.baseChange φ).s) := (fQEq S uS).apply_symm_apply _
      _ = e1 ((1 : S) ⊗ₜ[R] d₁.s) := congr_arg e1 (d₁.bc_s φ)
      _ = fQEq R u d₁.s • (1 : S) := rfl
      _ = φ s := by
            have hv : fQEq R u d₁.s = s := (fQEq R u).apply_symm_apply s
            rw [hv, Algebra.smul_def, mul_one]; rfl
      _ = fQEq S uS d₂.s := ((fQEq S uS).apply_symm_apply _).symm
  · let uS := Units.map φ.toMonoidHom u
    rw [smul_zero, sub_eq_zero]
    apply (fQEq S uS).injective
    calc (fQEq S uS) ((pkg.2.trans (e1.trans (fQEq S uS).symm))
            (d₁.baseChange φ).m)
        = e1 (pkg.2 (d₁.baseChange φ).m) := (fQEq S uS).apply_symm_apply _
      _ = e1 ((1 : S) ⊗ₜ[R] d₁.m) := congr_arg e1 (d₁.bc_m φ)
      _ = fQEq R u d₁.m • (1 : S) := rfl
      _ = φ m := by
            have hv : fQEq R u d₁.m = m := (fQEq R u).apply_symm_apply m
            rw [hv, Algebra.smul_def, mul_one]; rfl
      _ = fQEq S uS d₂.m := ((fQEq S uS).apply_symm_apply _).symm
section FlatDescent
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]
private noncomputable def ffRet {M : Type u} [AddCommGroup M] [Module R M] :
    (S ⊗[R] (S ⊗[R] M)) →ₗ[R] S ⊗[R] M :=
  TensorProduct.lift
    { toFun := fun s₀ => (LinearMap.mulLeft R s₀).rTensor M
      map_add' := fun a b => TensorProduct.ext' fun s₁ m => by
        change ((a + b) * s₁) ⊗ₜ[R] m = (a * s₁) ⊗ₜ[R] m + (b * s₁) ⊗ₜ[R] m
        rw [add_mul, TensorProduct.add_tmul]
      map_smul' := fun r a => TensorProduct.ext' fun s₁ m => by
        change ((r • a) * s₁) ⊗ₜ[R] m = r • ((a * s₁) ⊗ₜ[R] m)
        rw [smul_mul_assoc, TensorProduct.smul_tmul'] }
private noncomputable def ff {M : Type u} [AddCommGroup M] [Module R M] (s₀ : S) :
    (S ⊗[R] S) →ₗ[R] (M →ₗ[R] S ⊗[R] (S ⊗[R] M)) :=
  TensorProduct.lift
    { toFun := fun s₁ =>
        { toFun := fun s₂ =>
            (TensorProduct.mk R S (S ⊗[R] M) (s₀ * s₁)).comp (TensorProduct.mk R S M s₂)
          map_add' := fun a b => LinearMap.ext fun m => by
            change (s₀ * s₁) ⊗ₜ[R] ((a + b) ⊗ₜ[R] m) = _
            rw [TensorProduct.add_tmul, TensorProduct.tmul_add]; rfl
          map_smul' := fun r a => LinearMap.ext fun m => by
            change (s₀ * s₁) ⊗ₜ[R] ((r • a) ⊗ₜ[R] m) = _
            rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul]; rfl }
      map_add' := fun a b => LinearMap.ext fun s₂ => LinearMap.ext fun m => by
        change (s₀ * (a + b)) ⊗ₜ[R] (s₂ ⊗ₜ[R] m) = _
        rw [mul_add, TensorProduct.add_tmul]; rfl
      map_smul' := fun r a => LinearMap.ext fun s₂ => LinearMap.ext fun m => by
        change (s₀ * (r • a)) ⊗ₜ[R] (s₂ ⊗ₜ[R] m) = _
        rw [mul_smul_comm, ← TensorProduct.smul_tmul']; rfl }
private noncomputable def ffSig {M : Type u} [AddCommGroup M] [Module R M] :
    (S ⊗[R] ((S ⊗[R] S) ⊗[R] M)) →ₗ[R] S ⊗[R] (S ⊗[R] M) :=
  TensorProduct.lift
    { toFun := fun s₀ => TensorProduct.lift (ff (R := R) (S := S) (M := M) s₀)
      map_add' := fun a b => TensorProduct.ext' fun ss m =>
        TensorProduct.induction_on ss
          (by change (0 : S ⊗[R] (S ⊗[R] M)) = 0 + 0; rw [add_zero])
          (fun s₁ s₂ => by
            change ((a + b) * s₁) ⊗ₜ[R] (s₂ ⊗ₜ[R] m) = (a * s₁) ⊗ₜ[R] (s₂ ⊗ₜ[R] m) + (b * s₁) ⊗ₜ[R] (s₂ ⊗ₜ[R] m)
            rw [add_mul, TensorProduct.add_tmul])
          (fun u v hu hv => by
            change (ff (a + b) (u + v)) m = (ff a (u + v)) m + (ff b (u + v)) m
            have h1 : (ff (R := R) (S := S) (M := M) (a + b) (u + v)) m =
                (ff (a + b) u) m + (ff (a + b) v) m := by rw [map_add]; rfl
            have h2 : (ff (R := R) (S := S) (M := M) a (u + v)) m =
                (ff a u) m + (ff a v) m := by rw [map_add]; rfl
            have h3 : (ff (R := R) (S := S) (M := M) b (u + v)) m =
                (ff b u) m + (ff b v) m := by rw [map_add]; rfl
            have hu' : (ff (a + b) u) m = (ff a u) m + (ff b u) m := hu
            have hv' : (ff (a + b) v) m = (ff a v) m + (ff b v) m := hv
            rw [h1, h2, h3, hu', hv']; abel)
      map_smul' := fun r a => TensorProduct.ext' fun ss m =>
        TensorProduct.induction_on ss
          (by change (0 : S ⊗[R] (S ⊗[R] M)) = r • 0; rw [smul_zero])
          (fun s₁ s₂ => by
            change ((r • a) * s₁) ⊗ₜ[R] (s₂ ⊗ₜ[R] m) = r • ((a * s₁) ⊗ₜ[R] (s₂ ⊗ₜ[R] m))
            rw [smul_mul_assoc, TensorProduct.smul_tmul'])
          (fun u v hu hv => by
            change (ff (r • a) (u + v)) m = r • ((ff a (u + v)) m)
            have h1 : (ff (R := R) (S := S) (M := M) (r • a) (u + v)) m =
                (ff (r • a) u) m + (ff (r • a) v) m := by rw [map_add]; rfl
            have h2 : (ff (R := R) (S := S) (M := M) a (u + v)) m =
                (ff a u) m + (ff a v) m := by rw [map_add]; rfl
            rw [h1, h2, smul_add]; exact congr_arg₂ (· + ·) hu hv) }
lemma famoeq {M : Type u} [AddCommGroup M] [Module R M] (x : S ⊗[R] M) (hx : TensorProduct.map (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] S).toLinearMap
            LinearMap.id x =
          TensorProduct.map (Algebra.TensorProduct.includeRight : S →ₐ[R] S ⊗[R] S).toLinearMap
            LinearMap.id x) :
    ∃! m : M, (1 : S) ⊗ₜ[R] m = x := by
  have hinj : Function.Injective (fun m : M => (1 : S) ⊗ₜ[R] m) :=
    Module.FaithfullyFlat.tensorProduct_mk_injective (A := R) (B := S) M
  refine existsUnique_of_exists_of_unique ?_ (fun _ _ h₁ h₂ => hinj (h₁.trans h₂.symm))
  let iM : M →ₗ[R] S ⊗[R] M := TensorProduct.mk R S M 1
  let dM : (S ⊗[R] M) →ₗ[R] (S ⊗[R] S) ⊗[R] M := TensorProduct.map (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] S).toLinearMap
      LinearMap.id -
    TensorProduct.map (Algebra.TensorProduct.includeRight : S →ₐ[R] S ⊗[R] S).toLinearMap
      LinearMap.id
  have hexact : Function.Exact iM dM := by
    refine (Module.FaithfullyFlat.lTensor_exact_iff_exact R S iM dM).mp fun z =>
      ⟨fun hz => ?_, ?_⟩
    · let ret := ffRet (R := R) (S := S) (M := M)
      let sig := ffSig (R := R) (S := S) (M := M)
      refine ⟨ret z, ?_⟩
      have hhom : ∀ w : S ⊗[R] (S ⊗[R] M), iM.lTensor S (ret w) - sig (dM.lTensor S w) = w := by
        intro w
        refine TensorProduct.induction_on w
          (by rw [map_zero, map_zero, map_zero, map_zero, sub_zero])
          (fun s₀ sm => TensorProduct.induction_on sm
            (by rw [TensorProduct.tmul_zero, map_zero, map_zero, map_zero, map_zero, sub_zero])
            (fun s₁ m => by
              have h1 : iM.lTensor S (ret (s₀ ⊗ₜ[R] (s₁ ⊗ₜ[R] m))) =
                  (s₀ * s₁) ⊗ₜ[R] ((1 : S) ⊗ₜ[R] m) := rfl
              have h2 : dM.lTensor S (s₀ ⊗ₜ[R] (s₁ ⊗ₜ[R] m)) = s₀ ⊗ₜ[R] ((s₁ ⊗ₜ[R] (1 : S)) ⊗ₜ[R] m) -
                    s₀ ⊗ₜ[R] (((1 : S) ⊗ₜ[R] s₁) ⊗ₜ[R] m) := by
                change s₀ ⊗ₜ[R] (dM (s₁ ⊗ₜ[R] m)) = _
                rw [LinearMap.sub_apply, TensorProduct.tmul_sub]; rfl
              have h3 : sig (s₀ ⊗ₜ[R] ((s₁ ⊗ₜ[R] (1 : S)) ⊗ₜ[R] m)) =
                  (s₀ * s₁) ⊗ₜ[R] ((1 : S) ⊗ₜ[R] m) := rfl
              have h4 : sig (s₀ ⊗ₜ[R] (((1 : S) ⊗ₜ[R] s₁) ⊗ₜ[R] m)) =
                  s₀ ⊗ₜ[R] (s₁ ⊗ₜ[R] m) := by
                change (s₀ * 1) ⊗ₜ[R] (s₁ ⊗ₜ[R] m) = _; rw [mul_one]
              rw [h1, h2, map_sub, h3, h4, sub_sub_cancel])
            (fun a b ha hb => by
              rw [TensorProduct.tmul_add, map_add, map_add, map_add, map_add, ← sub_add_sub_comm, ha, hb]))
          (fun a b ha hb => by
            rw [map_add, map_add, map_add, map_add, ← sub_add_sub_comm, ha, hb])
      have hzz := hhom z
      have hdz : dM.lTensor S z = 0 := hz
      rwa [hdz, map_zero, sub_zero] at hzz
    · rintro ⟨y, rfl⟩
      refine TensorProduct.induction_on y (by rw [map_zero, map_zero])
        (fun s₀ m => by
          change s₀ ⊗ₜ[R] (dM ((1 : S) ⊗ₜ[R] m)) = 0
          have h0 : dM ((1 : S) ⊗ₜ[R] m) = 0 := sub_self (((1 : S) ⊗ₜ[R] (1 : S)) ⊗ₜ[R] m)
          rw [h0, TensorProduct.tmul_zero])
        (fun a b ha hb => by rw [map_add, map_add, ha, hb, add_zero])
  exact (hexact x).mp (sub_eq_zero.mpr hx)
lemma farieq (s : S) (hs : (s ⊗ₜ[R] (1 : S) : S ⊗[R] S) = (1 : S) ⊗ₜ[R] s) :
    ∃! r : R, algebraMap R S r = s := by
  let rid : (S ⊗[R] R) ≃ₗ[R] S := TensorProduct.rid R S
  rcases famoeq (R := R) (S := S) (M := R) (s ⊗ₜ[R] (1 : R))
    (by
      change (s ⊗ₜ[R] (1 : S)) ⊗ₜ[R] (1 : R) = ((1 : S) ⊗ₜ[R] s) ⊗ₜ[R] (1 : R)
      rw [hs]) with ⟨r, hr, huniq⟩
  have heq : ∀ r' : R, ((1 : S) ⊗ₜ[R] r' : S ⊗[R] R) = s ⊗ₜ[R] 1 ↔ algebraMap R S r' = s := by
    intro r'
    constructor
    · intro h
      have := congr_arg rid h
      simpa [rid, Algebra.smul_def, mul_one] using this
    · intro h
      apply rid.injective
      simpa [rid, Algebra.smul_def, mul_one] using h
  exact ⟨r, (heq r).mp hr, fun r' hr' => huniq r' ((heq r').mpr hr')⟩
lemma faideq (I : Ideal R) (hI : I.map (algebraMap R S) = ⊤) :
    I = ⊤ := by
  by_contra hne
  haveI : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hne
  have hnt : Nontrivial (S ⊗[R] (R ⧸ I)) :=
    (Module.FaithfullyFlat.nontrivial_tensorProduct_iff_right (R := R) (M := S)
      (N := R ⧸ I)).mpr inferInstance
  have h1 : (1 : S) ∈ I.map (algebraMap R S) := hI ▸ Submodule.mem_top
  have hzero : ∀ s ∈ I.map (algebraMap R S), (s ⊗ₜ[R] (1 : R ⧸ I) : S ⊗[R] (R ⧸ I)) = 0 := by
    intro s hs
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb => by rw [TensorProduct.add_tmul, ha, hb, add_zero])
      (fun t a _ ha => by
        rw [← TensorProduct.smul_tmul', ha, smul_zero]) hs
    rintro _ ⟨r, hr, rfl⟩
    have : algebraMap R S r ⊗ₜ[R] (1 : R ⧸ I) = (1 : S) ⊗ₜ[R] (Ideal.Quotient.mk I r) := by
      have hsr : algebraMap R S r = r • (1 : S) := by rw [Algebra.smul_def, mul_one]
      have hqr : Ideal.Quotient.mk I r = r • (1 : R ⧸ I) := by
        change Ideal.Quotient.mk I r = Ideal.Quotient.mk I (r * 1); rw [mul_one]
      rw [hsr, hqr, TensorProduct.smul_tmul]
    rw [this, Ideal.Quotient.eq_zero_iff_mem.mpr hr, TensorProduct.tmul_zero]
  have hall : ∀ z : S ⊗[R] (R ⧸ I), z = 0 := fun z =>
    TensorProduct.induction_on z rfl
      (fun s q => by
        rcases Ideal.Quotient.mk_surjective q with ⟨r, rfl⟩
        have : s ⊗ₜ[R] Ideal.Quotient.mk I r = (r • s) ⊗ₜ[R] (1 : R ⧸ I) := by
          have hqr : Ideal.Quotient.mk I r = r • (1 : R ⧸ I) := by
            change Ideal.Quotient.mk I r = Ideal.Quotient.mk I (r * 1); rw [mul_one]
          rw [hqr, TensorProduct.smul_tmul]
        rw [this]
        have hmem : r • s ∈ I.map (algebraMap R S) := by
          have hs1 : r • s = (algebraMap R S r * s) * 1 := by rw [Algebra.smul_def, mul_one]
          rw [hs1]; exact Ideal.mul_mem_left _ _ h1
        exact hzero _ hmem)
      (fun a b ha hb => by rw [ha, hb, add_zero])
  rcases hnt with ⟨a, b, hab⟩
  exact hab ((hall a).trans (hall b).symm)
end FlatDescent
section AffFoldedDescent
noncomputable def inlHom {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) :
    letI : Algebra R S := φ.toAlgebra
    S →+* (S ⊗[R] S) :=
  letI : Algebra R S := φ.toAlgebra
  (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] S).toRingHom
noncomputable def inrHom {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) :
    letI : Algebra R S := φ.toAlgebra
    S →+* (S ⊗[R] S) :=
  letI : Algebra R S := φ.toAlgebra
  (Algebra.TensorProduct.includeRight : S →ₐ[R] S ⊗[R] S).toRingHom
lemma incoeq {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) :
    (inlHom φ).comp φ = (inrHom φ).comp φ := by
  letI : Algebra R S := φ.toAlgebra
  ext r
  change φ r ⊗ₜ[R] (1 : S) = (1 : S) ⊗ₜ[R] φ r
  have h1 : φ r ⊗ₜ[R] (1 : S) = r • ((1 : S) ⊗ₜ[R] (1 : S)) := by
    rw [TensorProduct.smul_tmul', Algebra.smul_def, mul_one]; rfl
  have h2 : (1 : S) ⊗ₜ[R] φ r = r • ((1 : S) ⊗ₜ[R] (1 : S)) := by
    have hr : φ r = r • (1 : S) := by change φ r = φ r * 1; rw [mul_one]
    rw [hr, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
  rw [h1, h2]
private lemma bacois {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] (φ : R →+* S) (ψ : S →+* T) {d₁ d₂ : FD R} (α : FIso (d₁.baseChange φ) (d₂.baseChange φ)) (a : d₁.Q.Mod) :
    letI : Algebra R S := φ.toAlgebra
    letI : Algebra R T := (ψ.comp φ).toAlgebra
    let p₁ := d₁.Q.bcPkg φ
    let p₂ := d₂.Q.bcPkg φ
    let pRT₁ := d₁.Q.bcPkg (ψ.comp φ)
    let pRT₂ := d₂.Q.bcPkg (ψ.comp φ)
    let β : FIso (d₁.baseChange (ψ.comp φ)) (d₂.baseChange (ψ.comp φ)) := (d₁.bcComp φ ψ).symm.trans ((α.baseChange ψ).trans (d₂.bcComp φ ψ))
    let liftψ : S ⊗[R] d₂.Q.Mod →ₗ[R] T ⊗[R] d₂.Q.Mod := TensorProduct.lift
        { toFun := fun s =>
            { toFun := fun b => ψ s ⊗ₜ[R] b
              map_add' := fun x y => TensorProduct.tmul_add _ x y
              map_smul' := fun r x => TensorProduct.tmul_smul r (ψ s) x }
          map_add' := fun x y => LinearMap.ext fun b => by
            change ψ (x + y) ⊗ₜ[R] b = ψ x ⊗ₜ[R] b + ψ y ⊗ₜ[R] b
            rw [map_add, TensorProduct.add_tmul]
          map_smul' := fun r x => LinearMap.ext fun b => by
            change ψ (r • x) ⊗ₜ[R] b = r • (ψ x ⊗ₜ[R] b)
            rw [Algebra.smul_def, map_mul, TensorProduct.smul_tmul', Algebra.smul_def]; rfl }
    pRT₂.2 (β.e (pRT₁.2.symm ((1 : T) ⊗ₜ[R] a))) =
      liftψ (p₂.2 (α.e (p₁.2.symm ((1 : S) ⊗ₜ[R] a)))) := by
  letI : Algebra R S := φ.toAlgebra
  letI : Algebra S T := ψ.toAlgebra
  letI : Algebra R T := (ψ.comp φ).toAlgebra
  haveI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  intro p₁ p₂ pRT₁ pRT₂ β liftψ
  let can₁ : (T ⊗[S] (S ⊗[R] d₁.Q.Mod)) ≃ₗ[T] (T ⊗[R] d₁.Q.Mod) := TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T d₁.Q.Mod
  let can₂ : (T ⊗[S] (S ⊗[R] d₂.Q.Mod)) ≃ₗ[T] (T ⊗[R] d₂.Q.Mod) := TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T d₂.Q.Mod
  have hsub : pRT₂.2 (β.e (pRT₁.2.symm ((1 : T) ⊗ₜ[R] a))) =
      can₂ ((1 : T) ⊗ₜ[S] p₂.2 (α.e (p₁.2.symm ((1 : S) ⊗ₜ[R] a)))) := by
    let pST₁ := (d₁.baseChange φ).Q.bcPkg ψ
    let pST₂ := (d₂.baseChange φ).Q.bcPkg ψ
    let b1 : T ⊗[S] p₁.1.Mod ≃ₗ[T] T ⊗[S] (S ⊗[R] d₁.Q.Mod) := p₁.2.baseChange S T _ _
    let b2 : T ⊗[S] p₂.1.Mod ≃ₗ[T] T ⊗[S] (S ⊗[R] d₂.Q.Mod) := p₂.2.baseChange S T _ _
    let bα : T ⊗[S] p₁.1.Mod ≃ₗ[T] T ⊗[S] p₂.1.Mod := α.e.baseChange S T _ _
    have h1 : (d₁.bcComp φ ψ).symm.e (pRT₁.2.symm ((1 : T) ⊗ₜ[R] a)) =
        pST₁.2.symm ((1 : T) ⊗ₜ[S] p₁.2.symm ((1 : S) ⊗ₜ[R] a)) := by
      have hcan : can₁ ((1 : T) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] a)) = (1 : T) ⊗ₜ[R] a := by
        change ((1 : S) • (1 : T)) ⊗ₜ[R] a = (1 : T) ⊗ₜ[R] a; rw [one_smul]
      have hb1 : b1 ((1 : T) ⊗ₜ[S] p₁.2.symm ((1 : S) ⊗ₜ[R] a)) =
          (1 : T) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] a) := by
        change (1 : T) ⊗ₜ[S] p₁.2 (p₁.2.symm ((1 : S) ⊗ₜ[R] a)) = _
        rw [p₁.2.apply_symm_apply]
      have hfwd : (d₁.bcComp φ ψ).e
          (pST₁.2.symm ((1 : T) ⊗ₜ[S] p₁.2.symm ((1 : S) ⊗ₜ[R] a))) =
          pRT₁.2.symm ((1 : T) ⊗ₜ[R] a) := by
        change pRT₁.2.symm (can₁ (b1 (pST₁.2 (pST₁.2.symm _)))) = _
        rw [pST₁.2.apply_symm_apply]; exact congr_arg pRT₁.2.symm ((congr_arg can₁ hb1).trans hcan)
      exact (congr_arg (d₁.bcComp φ ψ).symm.e hfwd).symm.trans ((d₁.bcComp φ ψ).e.symm_apply_apply _)
    have h2 : (α.baseChange ψ).e
        (pST₁.2.symm ((1 : T) ⊗ₜ[S] p₁.2.symm ((1 : S) ⊗ₜ[R] a))) =
        pST₂.2.symm ((1 : T) ⊗ₜ[S] α.e (p₁.2.symm ((1 : S) ⊗ₜ[R] a))) := by
      change pST₂.2.symm (bα (pST₁.2 (pST₁.2.symm _))) = _
      rw [pST₁.2.apply_symm_apply]; rfl
    have h3 : pRT₂.2 ((d₂.bcComp φ ψ).e
        (pST₂.2.symm ((1 : T) ⊗ₜ[S] α.e (p₁.2.symm ((1 : S) ⊗ₜ[R] a))))) =
        can₂ ((1 : T) ⊗ₜ[S] p₂.2 (α.e (p₁.2.symm ((1 : S) ⊗ₜ[R] a)))) := by
      change pRT₂.2 (pRT₂.2.symm (can₂ (b2 (pST₂.2 (pST₂.2.symm _))))) = _
      rw [pRT₂.2.apply_symm_apply, pST₂.2.apply_symm_apply]; rfl
    exact (congr_arg (fun z => pRT₂.2 ((d₂.bcComp φ ψ).e ((α.baseChange ψ).e z))) h1).trans
      ((congr_arg (fun z => pRT₂.2 ((d₂.bcComp φ ψ).e z)) h2).trans h3)
  rw [hsub]
  refine TensorProduct.induction_on (p₂.2 (α.e (p₁.2.symm ((1 : S) ⊗ₜ[R] a))))
    (by rw [TensorProduct.tmul_zero, map_zero, map_zero])
    (fun s b => by
      change (s • (1 : T)) ⊗ₜ[R] b = ψ s ⊗ₜ[R] b
      have hs : s • (1 : T) = ψ s * 1 := Algebra.smul_def s 1
      rw [hs, mul_one])
    (fun u v hu hv => by rw [TensorProduct.tmul_add, map_add, map_add, hu, hv])
private noncomputable def li {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] (φ : R →+* S) (ψ : S →+* T) (ρ : R →+* T) (hc : ρ = ψ.comp φ) (M : Type u) [AddCommGroup M] [Module R M] :
    (letI : Algebra R S := φ.toAlgebra
     letI : Algebra R T := ρ.toAlgebra
     (S ⊗[R] M) →ₗ[R] (T ⊗[R] M)) := by
  letI : Algebra R S := φ.toAlgebra
  letI : Algebra R T := ρ.toAlgebra
  exact TensorProduct.lift
    { toFun := fun s =>
        { toFun := fun b => ψ s ⊗ₜ[R] b
          map_add' := fun x y => TensorProduct.tmul_add (ψ s) x y
          map_smul' := fun r x => TensorProduct.tmul_smul r (ψ s) x }
      map_add' := fun x y => LinearMap.ext fun b => by
        change ψ (x + y) ⊗ₜ[R] b = ψ x ⊗ₜ[R] b + ψ y ⊗ₜ[R] b
        rw [map_add, TensorProduct.add_tmul]
      map_smul' := fun r x => LinearMap.ext fun b => by
        change ψ (φ r * x) ⊗ₜ[R] b = ρ r • (ψ x ⊗ₜ[R] b)
        rw [hc, RingHom.comp_apply, map_mul, TensorProduct.smul_tmul']; rfl }
private noncomputable def ca1 {R T : Type u} [CommRing R] [CommRing T] {ρ₁ ρ₂ : R →+* T} (h : ρ₁ = ρ₂) (d : FD R) :
    FIso (d.baseChange ρ₁) (d.baseChange ρ₂) :=
  h ▸ FIso.refl (d.baseChange ρ₁)
private lemma exbaco {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] (φ : R →+* S) (ψ : S →+* T) (ρ : R →+* T) (hc : ρ = ψ.comp φ)
    {d₁ d₂ : FD R} (α : FIso (d₁.baseChange φ) (d₂.baseChange φ)) :
    ∃ β : FIso (d₁.baseChange ρ) (d₂.baseChange ρ), ∀ a : d₁.Q.Mod,
      letI : Algebra R S := φ.toAlgebra
      letI : Algebra R T := ρ.toAlgebra
      (d₂.Q.bcPkg ρ).2 (β.e ((d₁.Q.bcPkg ρ).2.symm ((1 : T) ⊗ₜ[R] a))) = li φ ψ ρ hc d₂.Q.Mod
          ((d₂.Q.bcPkg φ).2 (α.e ((d₁.Q.bcPkg φ).2.symm ((1 : S) ⊗ₜ[R] a)))) := by
  subst hc
  refine ⟨(d₁.bcComp φ ψ).symm.trans ((α.baseChange ψ).trans (d₂.bcComp φ ψ)),
    fun a => (bacois φ ψ α a).trans ?_⟩
  letI : Algebra R S := φ.toAlgebra
  letI : Algebra R T := (ψ.comp φ).toAlgebra
  let L1 := TensorProduct.map
    ({ toFun := ψ, map_add' := ψ.map_add,
       map_smul' := fun r s => by
         dsimp only [RingHom.id_apply]
         change ψ (φ r * s) = ψ (φ r) * ψ s; exact ψ.map_mul _ _ } : S →ₗ[R] T)
    (LinearMap.id : d₂.Q.Mod →ₗ[R] d₂.Q.Mod)
  let L2 := li φ ψ (ψ.comp φ) rfl d₂.Q.Mod
  exact @TensorProduct.induction_on R _ S d₂.Q.Mod _ _ φ.toAlgebra.toModule _
    (fun z => L1 z = L2 z)
    ((d₂.Q.bcPkg φ).2 (α.e ((d₁.Q.bcPkg φ).2.symm ((1 : S) ⊗ₜ[R] a))))
    (by rw [L1.map_zero, L2.map_zero]) (fun _ _ => rfl)
    (fun u v hu hv => by rw [L1.map_add, L2.map_add, hu, hv])
private lemma afiseq {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] (φ : R →+* S) (ψ₁ ψ₂ : S →+* T) (hc : ψ₁.comp φ = ψ₂.comp φ) (h2T : IsUnit (2 : T))
    {d₁ d₂ : FD R} (α : FIso (d₁.baseChange φ) (d₂.baseChange φ))
    (a : d₁.Q.Mod) :
    letI : Algebra R S := φ.toAlgebra
    let w := (d₂.Q.bcPkg φ).2 (α.e ((d₁.Q.bcPkg φ).2.symm ((1 : S) ⊗ₜ[R] a)))
    li φ ψ₁ (ψ₁.comp φ) rfl d₂.Q.Mod w =
      li φ ψ₂ (ψ₁.comp φ) hc d₂.Q.Mod w := by
  rcases exbaco φ ψ₁ (ψ₁.comp φ) rfl α with ⟨β₁, hβ₁⟩
  rcases exbaco φ ψ₂ (ψ₁.comp φ) hc α with ⟨β₂, hβ₂⟩
  exact (hβ₁ a).symm.trans ((FIso.eq_of_isUnit_two h2T β₁ β₂ ▸ rfl : _ = _).trans (hβ₂ a))
theorem af_inj {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (h2 : IsUnit (2 : R))
    (hff : letI : Algebra R S := φ.toAlgebra; Module.FaithfullyFlat R S) :
    Function.Injective (AF.map φ) := by
  letI : Algebra R S := φ.toAlgebra
  haveI : Module.FaithfullyFlat R S := hff
  intro x₁ x₂ hx
  refine Quotient.inductionOn₂ x₁ x₂ (fun d₁ d₂ hq => ?_) hx
  rcases Quotient.exact hq with ⟨α⟩
  let p₁ := d₁.Q.bcPkg φ
  let p₂ := d₂.Q.bcPkg φ
  let eS : (S ⊗[R] d₁.Q.Mod) ≃ₗ[S] (S ⊗[R] d₂.Q.Mod) := p₁.2.symm.trans (α.e.trans p₂.2)
  let inl : S →+* (S ⊗[R] S) := inlHom φ
  let inr : S →+* (S ⊗[R] S) := inrHom φ
  have hcomm : inl.comp φ = inr.comp φ := incoeq φ
  have h2SS : IsUnit (2 : S ⊗[R] S) := by
    simpa only [map_ofNat] using h2.map (inl.comp φ)
  have heq_elem : ∀ a : d₁.Q.Mod, TensorProduct.map (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] S).toLinearMap
        LinearMap.id (eS ((1 : S) ⊗ₜ[R] a)) =
      TensorProduct.map (Algebra.TensorProduct.includeRight : S →ₐ[R] S ⊗[R] S).toLinearMap
        LinearMap.id (eS ((1 : S) ⊗ₜ[R] a)) := fun a => by
    have h0 : li φ inl (inl.comp φ) rfl d₂.Q.Mod (eS ((1 : S) ⊗ₜ[R] a)) =
        li φ inr (inl.comp φ) hcomm d₂.Q.Mod (eS ((1 : S) ⊗ₜ[R] a)) :=
      afiseq φ inl inr hcomm h2SS α a
    let algT : Algebra R (S ⊗[R] S) := (inl.comp φ).toAlgebra
    let j : (@TensorProduct R _ (S ⊗[R] S) d₂.Q.Mod _ _ algT.toModule _) →+
        ((S ⊗[R] S) ⊗[R] d₂.Q.Mod) :=
      @TensorProduct.liftAddHom R _ (S ⊗[R] S) d₂.Q.Mod ((S ⊗[R] S) ⊗[R] d₂.Q.Mod)
        _ _ _ algT.toModule _
        { toFun := fun ss =>
            { toFun := fun b => ss ⊗ₜ[R] b
              map_zero' := TensorProduct.tmul_zero d₂.Q.Mod ss
              map_add' := TensorProduct.tmul_add ss }
          map_zero' := AddMonoidHom.ext fun b => TensorProduct.zero_tmul (S ⊗[R] S) b
          map_add' := fun x y => AddMonoidHom.ext fun b => TensorProduct.add_tmul x y b }
        (fun r ss b => by
          change (inl (φ r) * ss) ⊗ₜ[R] b = ss ⊗ₜ[R] (r • b)
          rw [← TensorProduct.smul_tmul]; congr 1
          exact TensorProduct.induction_on ss (by rw [mul_zero, smul_zero])
            (fun s₁ s₂ => by
              change (φ r ⊗ₜ[R] (1 : S)) * (s₁ ⊗ₜ[R] s₂) = (r • s₁) ⊗ₜ[R] s₂
              rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]; rfl)
            (fun u v hu hv => by rw [mul_add, smul_add, hu, hv]))
    let iL : S →ₗ[R] S ⊗[R] S :=
      { toFun := fun s => s ⊗ₜ[R] (1 : S)
        map_add' := fun x y => TensorProduct.add_tmul x y 1
        map_smul' := fun r x => TensorProduct.smul_tmul' r x 1 }
    let iR : S →ₗ[R] S ⊗[R] S :=
      { toFun := fun s => (1 : S) ⊗ₜ[R] s
        map_add' := TensorProduct.tmul_add 1
        map_smul' := fun r x => TensorProduct.tmul_smul r (1 : S) x }
    let mL := TensorProduct.map iL (LinearMap.id : d₂.Q.Mod →ₗ[R] d₂.Q.Mod)
    let mR := TensorProduct.map iR (LinearMap.id : d₂.Q.Mod →ₗ[R] d₂.Q.Mod)
    have hL : j (li φ inl (inl.comp φ) rfl d₂.Q.Mod (eS ((1 : S) ⊗ₜ[R] a))) =
        mL (eS ((1 : S) ⊗ₜ[R] a)) :=
      TensorProduct.induction_on (eS ((1 : S) ⊗ₜ[R] a))
        (by rw [map_zero, map_zero, mL.map_zero]) (fun _ _ => rfl)
        (fun u v hu hv => by rw [map_add, map_add, mL.map_add, hu, hv])
    have hR : j (li φ inr (inl.comp φ) hcomm d₂.Q.Mod (eS ((1 : S) ⊗ₜ[R] a))) =
        mR (eS ((1 : S) ⊗ₜ[R] a)) :=
      TensorProduct.induction_on (eS ((1 : S) ⊗ₜ[R] a))
        (by rw [map_zero, map_zero, mR.map_zero]) (fun _ _ => rfl)
        (fun u v hu hv => by rw [map_add, map_add, mR.map_add, hu, hv])
    exact hL.symm.trans ((congr_arg j h0).trans hR)
  have hex : ∀ a : d₁.Q.Mod, ∃! b : d₂.Q.Mod, ((1 : S) ⊗ₜ[R] b : S ⊗[R] d₂.Q.Mod) =
      eS ((1 : S) ⊗ₜ[R] a) :=
    fun a => famoeq (eS ((1 : S) ⊗ₜ[R] a)) (heq_elem a)
  have hmk₂_inj : Function.Injective (fun b : d₂.Q.Mod => ((1 : S) ⊗ₜ[R] b : S ⊗[R] d₂.Q.Mod)) :=
    Module.FaithfullyFlat.tensorProduct_mk_injective (A := R) (B := S) d₂.Q.Mod
  have hmk₁_inj : Function.Injective (fun a : d₁.Q.Mod => ((1 : S) ⊗ₜ[R] a : S ⊗[R] d₁.Q.Mod)) :=
    Module.FaithfullyFlat.tensorProduct_mk_injective (A := R) (B := S) d₁.Q.Mod
  let f₀ : d₁.Q.Mod →ₗ[R] d₂.Q.Mod :=
    { toFun := fun a => (hex a).choose
      map_add' := fun a₁ a₂ => hmk₂_inj (by
        have ha12 := (hex (a₁ + a₂)).choose_spec.1
        have ha1 := (hex a₁).choose_spec.1
        have ha2 := (hex a₂).choose_spec.1
        change ((1 : S) ⊗ₜ[R] (hex (a₁ + a₂)).choose : S ⊗[R] d₂.Q.Mod) =
          (1 : S) ⊗ₜ[R] ((hex a₁).choose + (hex a₂).choose)
        rw [ha12, TensorProduct.tmul_add, eS.map_add, TensorProduct.tmul_add, ha1, ha2])
      map_smul' := fun r a => hmk₂_inj (by
        dsimp only [RingHom.id_apply]
        have hra := (hex (r • a)).choose_spec.1
        have ha := (hex a).choose_spec.1
        have h1 : ((1 : S) ⊗ₜ[R] (r • a) : S ⊗[R] d₁.Q.Mod) = φ r • ((1 : S) ⊗ₜ[R] a) := by
          rw [TensorProduct.tmul_smul]; rfl
        have h2 : ((1 : S) ⊗ₜ[R] (r • (hex a).choose) : S ⊗[R] d₂.Q.Mod) =
            φ r • ((1 : S) ⊗ₜ[R] (hex a).choose) := by
          rw [TensorProduct.tmul_smul]; rfl
        rw [hra, h1, map_smul, h2, ha]) }
  have hf₀ : ∀ a : d₁.Q.Mod, ((1 : S) ⊗ₜ[R] f₀ a : S ⊗[R] d₂.Q.Mod) = eS ((1 : S) ⊗ₜ[R] a) :=
    fun a => (hex a).choose_spec.1
  have hf₀_bc : ∀ z : S ⊗[R] d₁.Q.Mod, f₀.lTensor S z = eS z := fun z =>
    TensorProduct.induction_on z (by simp)
      (fun s a => by
        have hs : s ⊗ₜ[R] a = s • ((1 : S) ⊗ₜ[R] a) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [LinearMap.lTensor_tmul, hs, map_smul, ← hf₀ a, TensorProduct.smul_tmul', smul_eq_mul, mul_one])
      (fun u v hu hv => by rw [map_add, map_add, hu, hv])
  have hf₀_bij : Function.Bijective f₀ := by
    constructor
    · intro a₁ a₂ hab
      exact hmk₁_inj (eS.injective (by rw [← hf₀ a₁, ← hf₀ a₂, hab]))
    · have hsurjS : Function.Surjective (f₀.lTensor S) := fun w =>
        ⟨eS.symm w, by rw [hf₀_bc, LinearEquiv.apply_symm_apply]⟩
      exact (Module.FaithfullyFlat.lTensor_surjective_iff_surjective R S f₀).mp hsurjS
  let e₀ : d₁.Q.Mod ≃ₗ[R] d₂.Q.Mod := LinearEquiv.ofBijective f₀ hf₀_bij
  have hφ_inj : Function.Injective φ := fun r₁ r₂ hr => by
    have hmkR := Module.FaithfullyFlat.tensorProduct_mk_injective (A := R) (B := S) R
    apply hmkR
    have htm : ∀ r : R, ((1 : S) ⊗ₜ[R] r : S ⊗[R] R) = φ r ⊗ₜ[R] (1 : R) := fun r => by
      calc ((1 : S) ⊗ₜ[R] r : S ⊗[R] R) = (1 : S) ⊗ₜ[R] (r • (1 : R)) := by
            rw [smul_eq_mul, mul_one]
        _ = (r • (1 : S)) ⊗ₜ[R] (1 : R) := (TensorProduct.smul_tmul r (1 : S) (1 : R)).symm
        _ = φ r ⊗ₜ[R] (1 : R) := by rw [Algebra.smul_def, mul_one]; rfl
    change ((1 : S) ⊗ₜ[R] r₁ : S ⊗[R] R) = (1 : S) ⊗ₜ[R] r₂
    rw [htm r₁, htm r₂, hr]
  refine Quotient.sound ⟨{ e := e₀, map_B := fun a b => ?_, map_s := ?_, map_m := ?_ }⟩
  · apply hφ_inj
    have hB : bcBil φ d₂.Q.B (eS ((1 : S) ⊗ₜ[R] a)) (eS ((1 : S) ⊗ₜ[R] b)) = bcBil φ d₁.Q.B (p₁.2 (p₁.2.symm ((1 : S) ⊗ₜ[R] a)))
          (p₁.2 (p₁.2.symm ((1 : S) ⊗ₜ[R] b))) :=
      α.map_B (p₁.2.symm ((1 : S) ⊗ₜ[R] a)) (p₁.2.symm ((1 : S) ⊗ₜ[R] b))
    rw [p₁.2.apply_symm_apply, p₁.2.apply_symm_apply] at hB
    rw [← hf₀ a, ← hf₀ b, bcBil_t, bcBil_t, one_mul, one_mul, one_mul] at hB
    exact hB
  · apply hmk₂_inj
    change (1 : S) ⊗ₜ[R] f₀ d₁.s = (1 : S) ⊗ₜ[R] d₂.s
    rw [hf₀]
    have hs₁ : (d₁.baseChange φ).s = p₁.2.symm ((1 : S) ⊗ₜ[R] d₁.s) := rfl
    have hs₂ : p₂.2 (d₂.baseChange φ).s = (1 : S) ⊗ₜ[R] d₂.s := p₂.2.apply_symm_apply _
    have hms := congr_arg p₂.2 α.map_s
    rw [hs₂] at hms
    exact hms
  · let y₂ : R := d₂.Q.B d₂.s d₂.s
    let I₂ : Submodule R d₂.Q.Mod := LinearMap.range (y₂ • (LinearMap.id : d₂.Q.Mod →ₗ[R] d₂.Q.Mod))
    let q₂ : d₂.Q.Mod →ₗ[R] (d₂.Q.Mod ⧸ I₂) := Submodule.mkQ I₂
    suffices hmem : e₀ d₁.m - d₂.m ∈ I₂ by
      rcases hmem with ⟨w, hw⟩
      exact ⟨w, hw.symm⟩
    rw [← Submodule.Quotient.mk_eq_zero]
    apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := R) (B := S) (d₂.Q.Mod ⧸ I₂)
    change q₂.lTensor S ((1 : S) ⊗ₜ[R] (f₀ d₁.m - d₂.m)) = (1 : S) ⊗ₜ[R] 0
    rw [TensorProduct.tmul_zero]
    rw [TensorProduct.tmul_sub, hf₀]
    rcases α.map_m with ⟨wS, hwS⟩
    have hw' : eS ((1 : S) ⊗ₜ[R] d₁.m) - (1 : S) ⊗ₜ[R] d₂.m = (φ y₂) • p₂.2 wS := by
      have := congr_arg p₂.2 hwS
      have hm₁ : (d₁.baseChange φ).m = p₁.2.symm ((1 : S) ⊗ₜ[R] d₁.m) := rfl
      have hm₂ : p₂.2 (d₂.baseChange φ).m = (1 : S) ⊗ₜ[R] d₂.m := p₂.2.apply_symm_apply _
      have hs₂ : p₂.2 (d₂.baseChange φ).s = (1 : S) ⊗ₜ[R] d₂.s := p₂.2.apply_symm_apply _
      have hBs : (d₂.baseChange φ).Q.B (d₂.baseChange φ).s (d₂.baseChange φ).s =
          φ y₂ := by
        exact d₂.bc_Bs φ
      have hsub := leq_ssm p₂.2 hwS
      have hL : eS ((1 : S) ⊗ₜ[R] d₁.m) = p₂.2 (α.e (d₁.baseChange φ).m) := rfl
      exact (congr_arg₂ (· - ·) hL hm₂.symm).trans (hsub.trans (congr_arg (· • p₂.2 wS) hBs))
    rw [hw']
    refine TensorProduct.induction_on (p₂.2 wS) (by simp)
      (fun s b => by
        have hs : (φ y₂) • (s ⊗ₜ[R] b) = s ⊗ₜ[R] (y₂ • b) := by
          rw [TensorProduct.smul_tmul', ← TensorProduct.smul_tmul, smul_eq_mul,
            Algebra.smul_def]; rfl
        rw [hs, LinearMap.lTensor_tmul]
        have hzb : q₂ (y₂ • b) = 0 :=
          (Submodule.Quotient.mk_eq_zero I₂).mpr (⟨b, rfl⟩)
        rw [hzb, TensorProduct.tmul_zero])
      (fun u v hu hv => by rw [smul_add, map_add, hu, hv, add_zero])
private noncomputable def co {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (M : Type u) [AddCommGroup M] [Module S M] :
    (letI : Algebra R S := φ.toAlgebra
     letI : Module R M := Module.compHom M φ
     (S ⊗[R] S) →ₗ[R] (M →ₗ[R] S ⊗[R] M)) :=
  letI : Algebra R S := φ.toAlgebra
  letI : Module R M := Module.compHom M φ
  TensorProduct.lift
    { toFun := fun s₁ =>
        { toFun := fun s₂ =>
            { toFun := fun n => s₁ ⊗ₜ[R] (s₂ • n)
              map_add' := fun a b => by rw [smul_add, TensorProduct.tmul_add]
              map_smul' := fun r a => by
                have hc : s₂ • (φ r • a) = φ r • (s₂ • a) := by
                  rw [← mul_smul, mul_comm, mul_smul]
                change s₁ ⊗ₜ[R] (s₂ • (φ r • a)) = r • (s₁ ⊗ₜ[R] (s₂ • a))
                rw [hc]; exact TensorProduct.tmul_smul r s₁ (s₂ • a) }
          map_add' := fun a b => LinearMap.ext fun n => by
            change s₁ ⊗ₜ[R] ((a + b) • n) = s₁ ⊗ₜ[R] (a • n) + s₁ ⊗ₜ[R] (b • n)
            rw [add_smul, TensorProduct.tmul_add]
          map_smul' := fun r a => LinearMap.ext fun n => by
            change s₁ ⊗ₜ[R] ((φ r * a) • n) = r • (s₁ ⊗ₜ[R] (a • n))
            rw [mul_smul]; exact TensorProduct.tmul_smul r s₁ (a • n) }
      map_add' := fun a b => LinearMap.ext fun s₂ => LinearMap.ext fun n =>
        TensorProduct.add_tmul a b (s₂ • n)
      map_smul' := fun r a => LinearMap.ext fun s₂ => LinearMap.ext fun n =>
        TensorProduct.smul_tmul' r a (s₂ • n) }
private noncomputable def co1 {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (M : Type u) [AddCommGroup M] [Module S M] :
    (letI : Algebra R S := φ.toAlgebra
     letI : Module R M := Module.compHom M φ
     let algR : Algebra S (S ⊗[R] S) := (inrHom φ).toAlgebra
     (@TensorProduct S _ (S ⊗[R] S) M _ _ algR.toModule _) →ₗ[R] (S ⊗[R] M)) := by
  letI : Algebra R S := φ.toAlgebra
  letI : Module R M := Module.compHom M φ
  let step1 := co φ M
  let algR : Algebra S (S ⊗[R] S) := (inrHom φ).toAlgebra
  let liftZ : (@TensorProduct S _ (S ⊗[R] S) M _ _ algR.toModule _) →+ (S ⊗[R] M) := @TensorProduct.liftAddHom S _ (S ⊗[R] S) M (S ⊗[R] M) _ _ _ algR.toModule _
      { toFun := fun ss => (step1 ss).toAddHom
        map_zero' := AddMonoidHom.ext fun n => by rw [map_zero]; rfl
        map_add' := fun a b => AddMonoidHom.ext fun n => LinearMap.congr_fun (step1.map_add a b) n }
      (fun s ss n =>
        TensorProduct.induction_on ss
          (by change step1 (inrHom φ s * 0) n = step1 0 (s • n); rw [mul_zero, map_zero]; rfl)
          (fun s₁ s₂ => by
            have hs : inrHom φ s * (s₁ ⊗ₜ[R] s₂) = s₁ ⊗ₜ[R] (s * s₂) := by
              change ((1 : S) ⊗ₜ[R] s) * (s₁ ⊗ₜ[R] s₂) = _
              rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
            change step1 (inrHom φ s * (s₁ ⊗ₜ[R] s₂)) n = s₁ ⊗ₜ[R] (s₂ • (s • n))
            rw [hs]; change s₁ ⊗ₜ[R] ((s * s₂) • n) = _; rw [mul_comm s s₂, mul_smul])
          (fun u v hu hv => by
            change step1 (inrHom φ s * (u + v)) n = step1 (u + v) (s • n)
            rw [mul_add, map_add, map_add]; exact congr_arg₂ (· + ·) hu hv))
  exact
    { toFun := fun z => liftZ z
      map_add' := liftZ.map_add
      map_smul' := fun r z =>
        @TensorProduct.induction_on S _ (S ⊗[R] S) M _ _ algR.toModule _
          (fun w => liftZ (r • w) = r • liftZ w) z
          (by
            have hz : r • (0 : @TensorProduct S _ (S ⊗[R] S) M _ _ algR.toModule _) = 0 := @smul_zero R (@TensorProduct S _ (S ⊗[R] S) M _ _ algR.toModule _) _ _ r
            rw [hz, map_zero, smul_zero])
          (fun ss n => by change step1 (r • ss) n = r • step1 ss n; rw [step1.map_smul]; rfl)
          (fun u v hu hv => by
            have ha : r • (u + v) = r • u + r • v := smul_add r u v
            rw [ha, map_add, map_add, smul_add, hu, hv]) }
private lemma tmsmal {S A M : Type u} [CommRing S] [CommRing A] [AddCommGroup M] [Module S M] (ρ : S →+* A) (s : S) (a : A) (m : M) :
    let alg : Algebra S A := ρ.toAlgebra
    let tm := @TensorProduct.tmul S _ A M _ _ alg.toModule _
    tm a (s • m) = tm (ρ s * a) m := by
  letI : Algebra S A := ρ.toAlgebra
  exact (TensorProduct.smul_tmul s a m).symm
private noncomputable def ex {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (M : Type u) [AddCommGroup M] [Module S M] :
    (letI : Algebra R S := φ.toAlgebra
     letI : Module R M := Module.compHom M φ
     let algR : Algebra S (S ⊗[R] S) := (inrHom φ).toAlgebra
     (S ⊗[R] M) →ₗ[R] (@TensorProduct S _ (S ⊗[R] S) M _ _ algR.toModule _)) := by
  letI : Algebra R S := φ.toAlgebra
  letI : Module R M := Module.compHom M φ
  let algR : Algebra S (S ⊗[R] S) := (inrHom φ).toAlgebra
  let tm := @TensorProduct.tmul S _ (S ⊗[R] S) M _ _ algR.toModule _
  exact TensorProduct.lift
    { toFun := fun s₁ =>
        { toFun := fun n => tm (s₁ ⊗ₜ[R] (1 : S)) n
          map_add' := fun a b =>
            @TensorProduct.tmul_add S _ (S ⊗[R] S) M _ _ algR.toModule _ _ a b
          map_smul' := fun r a => by
            have h1 : tm (s₁ ⊗ₜ[R] (1 : S)) (φ r • a) =
                tm (inrHom φ (φ r) * (s₁ ⊗ₜ[R] (1 : S))) a :=
              tmsmal (inrHom φ) (φ r) (s₁ ⊗ₜ[R] (1 : S)) a
            have h2 : inrHom φ (φ r) * (s₁ ⊗ₜ[R] (1 : S)) = (r • s₁) ⊗ₜ[R] (1 : S) := by
              change ((1 : S) ⊗ₜ[R] φ r) * (s₁ ⊗ₜ[R] (1 : S)) = (r • s₁) ⊗ₜ[R] (1 : S)
              rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
              have hr : (φ r : S) = r • (1 : S) := by rw [Algebra.smul_def, mul_one]; rfl
              rw [hr, ← TensorProduct.smul_tmul]
            exact h1.trans (congr_arg (fun t => tm t a) h2) }
      map_add' := fun a b => LinearMap.ext fun n => by
        change tm ((a + b) ⊗ₜ[R] (1 : S)) n = tm (a ⊗ₜ[R] (1 : S)) n + tm (b ⊗ₜ[R] (1 : S)) n
        rw [TensorProduct.add_tmul]
        exact @TensorProduct.add_tmul S _ (S ⊗[R] S) M _ _ algR.toModule _ _ _ n
      map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }
private lemma exco {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (M : Type u) [AddCommGroup M] [Module S M]
    (z : letI : Algebra R S := φ.toAlgebra
         let algR : Algebra S (S ⊗[R] S) := (inrHom φ).toAlgebra
         @TensorProduct S _ (S ⊗[R] S) M _ _ algR.toModule _) :
    ex φ M (co1 φ M z) = z := by
  letI : Algebra R S := φ.toAlgebra
  letI : Module R M := Module.compHom M φ
  let algR : Algebra S (S ⊗[R] S) := (inrHom φ).toAlgebra
  let tm := @TensorProduct.tmul S _ (S ⊗[R] S) M _ _ algR.toModule _
  refine @TensorProduct.induction_on S _ (S ⊗[R] S) M _ _ algR.toModule _
    (fun w => ex φ M (co1 φ M w) = w) z
    (by rw [map_zero, map_zero])
    (fun ss n => TensorProduct.induction_on ss
      (by
        have h0 : tm 0 n = 0 := @TensorProduct.zero_tmul S _ (S ⊗[R] S) M _ _ algR.toModule _ n
        change ex φ M (co1 φ M (tm 0 n)) = tm 0 n
        rw [h0, map_zero, map_zero])
      (fun s₁ s₂ => by
        have hcol : co1 φ M (tm (s₁ ⊗ₜ[R] s₂) n) = s₁ ⊗ₜ[R] (s₂ • n) := rfl
        change ex φ M (co1 φ M (tm (s₁ ⊗ₜ[R] s₂) n)) = tm (s₁ ⊗ₜ[R] s₂) n
        rw [hcol]
        have h1 : tm (s₁ ⊗ₜ[R] (1 : S)) (s₂ • n) = tm (inrHom φ s₂ * (s₁ ⊗ₜ[R] (1 : S))) n := tmsmal (inrHom φ) s₂ (s₁ ⊗ₜ[R] (1 : S)) n
        have h2 : inrHom φ s₂ * (s₁ ⊗ₜ[R] (1 : S)) = s₁ ⊗ₜ[R] s₂ := by
          change ((1 : S) ⊗ₜ[R] s₂) * (s₁ ⊗ₜ[R] (1 : S)) = s₁ ⊗ₜ[R] s₂
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
        exact h1.trans (congr_arg (fun t => tm t n) h2))
      (fun u v hu hv => by
        have ha : tm (u + v) n = tm u n + tm v n := @TensorProduct.add_tmul S _ (S ⊗[R] S) M _ _ algR.toModule _ u v n
        change ex φ M (co1 φ M (tm (u + v) n)) = tm (u + v) n
        rw [ha, map_add, map_add, hu, hv]))
    (fun u v hu hv => by rw [map_add, map_add, hu, hv])
private lemma insm {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (d : FD S) (s : S) (n : d.Q.Mod) :
    letI : Algebra R S := φ.toAlgebra
    let algL : Algebra S (S ⊗[R] S) := (inlHom φ).toAlgebra
    let tmL := @TensorProduct.tmul S _ (S ⊗[R] S) d.Q.Mod _ _ algL.toModule _
    (d.Q.bcPkg (inlHom φ)).2.symm (tmL (1 : S ⊗[R] S) (s • n)) =
      (inlHom φ s) • (d.Q.bcPkg (inlHom φ)).2.symm (tmL (1 : S ⊗[R] S) n) := by
  letI : Algebra R S := φ.toAlgebra
  let algL : Algebra S (S ⊗[R] S) := (inlHom φ).toAlgebra
  let tmL := @TensorProduct.tmul S _ (S ⊗[R] S) d.Q.Mod _ _ algL.toModule _
  let pL := d.Q.bcPkg (inlHom φ)
  have h1 : tmL (1 : S ⊗[R] S) (s • n) = tmL (inlHom φ s * 1) n := tmsmal (inlHom φ) s (1 : S ⊗[R] S) n
  have h2 : pL.2.symm (tmL (inlHom φ s * 1) n) = (inlHom φ s) • pL.2.symm (tmL 1 n) := pL.2.symm.map_smul (inlHom φ s) (tmL 1 n)
  exact (congr_arg pL.2.symm h1).trans h2
private lemma colesm {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (M : Type u) [AddCommGroup M] [Module S M] (s : S)
    (z : letI : Algebra R S := φ.toAlgebra
         let algR : Algebra S (S ⊗[R] S) := (inrHom φ).toAlgebra
         @TensorProduct S _ (S ⊗[R] S) M _ _ algR.toModule _) :
    letI : Algebra R S := φ.toAlgebra
    letI : Algebra S (S ⊗[R] S) := (inrHom φ).toAlgebra
    co1 φ M ((inlHom φ s) • z) = s • co1 φ M z := by
  letI : Algebra R S := φ.toAlgebra
  letI : Module R M := Module.compHom M φ
  let algR : Algebra S (S ⊗[R] S) := (inrHom φ).toAlgebra
  let tm := @TensorProduct.tmul S _ (S ⊗[R] S) M _ _ algR.toModule _
  refine @TensorProduct.induction_on S _ (S ⊗[R] S) M _ _ algR.toModule _
    (fun w => co1 φ M ((inlHom φ s) • w) = s • co1 φ M w) z
    (by
      have h0 : (inlHom φ s) • (0 : @TensorProduct S _ (S ⊗[R] S) M _ _ algR.toModule _) = 0 := smul_zero _
      rw [h0, map_zero, smul_zero])
    (fun ss m => TensorProduct.induction_on ss
      (by
        have h0 : tm 0 m = 0 := @TensorProduct.zero_tmul S _ (S ⊗[R] S) M _ _ algR.toModule _ m
        change co1 φ M ((inlHom φ s) • tm 0 m) = s • co1 φ M (tm 0 m)
        rw [h0, show (inlHom φ s) • (0 : @TensorProduct S _ (S ⊗[R] S) M _ _ algR.toModule _) = 0
          from smul_zero _, map_zero, smul_zero])
      (fun s₁ s₂ => by
        change co1 φ M (tm ((s ⊗ₜ[R] (1 : S)) * (s₁ ⊗ₜ[R] s₂)) m) = s • (s₁ ⊗ₜ[R] (s₂ • m))
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.smul_tmul', smul_eq_mul]
        rfl)
      (fun u v hu hv => by
        have ha : tm (u + v) m = tm u m + tm v m := @TensorProduct.add_tmul S _ (S ⊗[R] S) M _ _ algR.toModule _ u v m
        change co1 φ M ((inlHom φ s) • tm (u + v) m) = s • co1 φ M (tm (u + v) m)
        rw [ha, show (inlHom φ s) • (tm u m + tm v m) = (inlHom φ s) • tm u m + (inlHom φ s) • tm v m from smul_add _ _ _, map_add, map_add, smul_add, hu, hv]))
    (fun u v hu hv => by
      rw [show (inlHom φ s) • (u + v) = (inlHom φ s) • u + (inlHom φ s) • v from smul_add _ _ _, map_add, map_add, smul_add, hu, hv])
private noncomputable def descF0 {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (d : FD S) (θ : FIso (d.baseChange (inlHom φ)) (d.baseChange (inrHom φ))) :
    (letI : Algebra R S := φ.toAlgebra
     letI : Module R d.Q.Mod := Module.compHom d.Q.Mod φ
     d.Q.Mod →ₗ[R] (S ⊗[R] d.Q.Mod)) := by
  letI : Algebra R S := φ.toAlgebra
  letI : Module R d.Q.Mod := Module.compHom d.Q.Mod φ
  let algL : Algebra S (S ⊗[R] S) := (inlHom φ).toAlgebra
  let tmL := @TensorProduct.tmul S _ (S ⊗[R] S) d.Q.Mod _ _ algL.toModule _
  let pL := d.Q.bcPkg (inlHom φ)
  let pR := d.Q.bcPkg (inrHom φ)
  exact
    { toFun := fun n => co1 φ d.Q.Mod (pR.2 (θ.e (pL.2.symm (tmL 1 n))))
      map_add' := fun a b => by
        have ht : tmL 1 (a + b) = tmL 1 a + tmL 1 b := @TensorProduct.tmul_add S _ (S ⊗[R] S) d.Q.Mod _ _ algL.toModule _ 1 a b
        have h1 := congr_arg (fun z => co1 φ d.Q.Mod (pR.2 (θ.e (pL.2.symm z)))) ht
        exact h1.trans (by
          have ha := pL.2.symm.map_add (tmL 1 a) (tmL 1 b)
          have hb := θ.e.map_add (pL.2.symm (tmL 1 a)) (pL.2.symm (tmL 1 b))
          have hc := pR.2.map_add (θ.e (pL.2.symm (tmL 1 a))) (θ.e (pL.2.symm (tmL 1 b)))
          exact (congr_arg (fun z => co1 φ d.Q.Mod (pR.2 (θ.e z))) ha).trans ((congr_arg (co1 φ d.Q.Mod) ((congr_arg pR.2 hb).trans hc)).trans
              (map_add (co1 φ d.Q.Mod) _ _)))
      map_smul' := fun r a => by
        letI : Algebra S (S ⊗[R] S) := (inrHom φ).toAlgebra
        dsimp only [RingHom.id_apply]
        change co1 φ d.Q.Mod (pR.2 (θ.e (pL.2.symm (tmL 1 (φ r • a))))) = r • co1 φ d.Q.Mod (pR.2 (θ.e (pL.2.symm (tmL 1 a))))
        have h1 : pR.2 (θ.e (pL.2.symm (tmL 1 (φ r • a)))) =
            inlHom φ (φ r) • pR.2 (θ.e (pL.2.symm (tmL 1 a))) :=
          (congr_arg (fun z => pR.2 (θ.e z)) (insm φ d (φ r) a)).trans ((congr_arg pR.2 (θ.e.map_smul (inlHom φ (φ r)) _)).trans (pR.2.map_smul (inlHom φ (φ r)) _))
        rw [h1, colesm φ d.Q.Mod (φ r)]
        exact TensorProduct.induction_on
          (co1 φ d.Q.Mod (pR.2 (θ.e (pL.2.symm (tmL 1 a)))))
          (by rw [smul_zero, smul_zero])
          (fun s₁ m => by
            rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, Algebra.smul_def]
            rfl)
          (fun u v hu hv => by rw [smul_add, smul_add, hu, hv]) }
private noncomputable def descMuN {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (M : Type u) [AddCommGroup M] [Module S M] :
    (letI : Algebra R S := φ.toAlgebra
     letI : Module R M := Module.compHom M φ
     (S ⊗[R] M) →ₗ[S] M) := by
  letI : Algebra R S := φ.toAlgebra
  letI : Module R M := Module.compHom M φ
  let L : (S ⊗[R] M) →ₗ[R] M := TensorProduct.lift
      { toFun := fun s =>
          { toFun := fun n => s • n
            map_add' := fun a b => smul_add s a b
            map_smul' := fun r a => smul_comm s (φ r) a }
        map_add' := fun a b => LinearMap.ext fun n => add_smul a b n
        map_smul' := fun r a => LinearMap.ext fun n => by
          change (r • a) • n = φ r • (a • n)
          rw [Algebra.smul_def, mul_smul]; rfl }
  exact
    { toFun := L
      map_add' := L.map_add
      map_smul' := fun s z => TensorProduct.induction_on z
        (by rw [smul_zero, map_zero, smul_zero])
        (fun s₁ n => mul_smul s s₁ n)
        (fun u v hu hv => by rw [smul_add, map_add, map_add, smul_add, hu, hv]) }
private noncomputable def de {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (M : Type u) [AddCommGroup M] [Module S M] :
    (letI : Algebra R S := φ.toAlgebra
     letI : Module R M := Module.compHom M φ
     (S ⊗[R] (S ⊗[R] S)) →ₗ[R] (M →ₗ[R] (S ⊗[R] (S ⊗[R] M)))) := by
  letI : Algebra R S := φ.toAlgebra
  letI : Module R M := Module.compHom M φ
  let inner : (S ⊗[R] S) →ₗ[R] (M →ₗ[R] (S ⊗[R] M)) := co φ M
  exact TensorProduct.lift
    { toFun := fun s₁ =>
        { toFun := fun ss =>
            { toFun := fun n => s₁ ⊗ₜ[R] inner ss n
              map_add' := fun a b => by rw [map_add, TensorProduct.tmul_add]
              map_smul' := fun r a => by
                dsimp only [RingHom.id_apply]
                rw [(inner ss).map_smul, TensorProduct.tmul_smul] }
          map_add' := fun a b => LinearMap.ext fun n => by
            change s₁ ⊗ₜ[R] inner (a + b) n = s₁ ⊗ₜ[R] inner a n + s₁ ⊗ₜ[R] inner b n
            rw [map_add, LinearMap.add_apply, TensorProduct.tmul_add]
          map_smul' := fun r a => LinearMap.ext fun n => by
            change s₁ ⊗ₜ[R] inner (r • a) n = r • (s₁ ⊗ₜ[R] inner a n)
            rw [inner.map_smul, LinearMap.smul_apply, TensorProduct.tmul_smul] }
      map_add' := fun a b => LinearMap.ext fun ss => LinearMap.ext fun n =>
        TensorProduct.add_tmul a b (inner ss n)
      map_smul' := fun r a => LinearMap.ext fun ss => LinearMap.ext fun n =>
        TensorProduct.smul_tmul' r a (inner ss n) }
private noncomputable def de1 {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (M : Type u) [AddCommGroup M] [Module S M] (ρ : S →+* (letI := φ.toAlgebra; S ⊗[R] (S ⊗[R] S)))
    (hρ : ∀ s s₁ s₂ s₃ : S,
      letI : Algebra R S := φ.toAlgebra
      ρ s * (s₁ ⊗ₜ[R] (s₂ ⊗ₜ[R] s₃)) = s₁ ⊗ₜ[R] (s₂ ⊗ₜ[R] (s * s₃))) :
    (letI : Algebra R S := φ.toAlgebra
     letI : Module R M := Module.compHom M φ
     let alg3 : Algebra S (S ⊗[R] (S ⊗[R] S)) := ρ.toAlgebra
     (@TensorProduct S _ (S ⊗[R] (S ⊗[R] S)) M _ _ alg3.toModule _) →ₗ[R]
       (S ⊗[R] (S ⊗[R] M))) := by
  letI : Algebra R S := φ.toAlgebra
  letI : Module R M := Module.compHom M φ
  let S3 := S ⊗[R] (S ⊗[R] S)
  let alg3 : Algebra S S3 := ρ.toAlgebra
  let st := de φ M
  let stA : S3 →+ (M →+ (S ⊗[R] (S ⊗[R] M))) :=
    { toFun := fun u => (st u).toAddMonoidHom
      map_zero' := by ext n; change st 0 n = 0; rw [map_zero]; rfl
      map_add' := fun a b => by ext n; change st (a + b) n = st a n + st b n; rw [map_add]; rfl }
  let L : (@TensorProduct S _ S3 M _ _ alg3.toModule _) →+ (S ⊗[R] (S ⊗[R] M)) := @TensorProduct.liftAddHom S _ S3 M (S ⊗[R] (S ⊗[R] M)) _ _ _ alg3.toModule _
      stA
      (fun s u n => TensorProduct.induction_on u
        (by change st (ρ s * 0) n = st 0 (s • n); rw [mul_zero, map_zero]; rfl)
        (fun s₁ ss => TensorProduct.induction_on ss
          (by
            change st (ρ s * (s₁ ⊗ₜ[R] 0)) n = st (s₁ ⊗ₜ[R] 0) (s • n)
            rw [TensorProduct.tmul_zero, mul_zero, map_zero]; rfl)
          (fun s₂ s₃ => by
            change st (ρ s * (s₁ ⊗ₜ[R] (s₂ ⊗ₜ[R] s₃))) n = s₁ ⊗ₜ[R] (s₂ ⊗ₜ[R] (s₃ • (s • n)))
            rw [hρ s s₁ s₂ s₃]
            change s₁ ⊗ₜ[R] (s₂ ⊗ₜ[R] ((s * s₃) • n)) = _
            rw [mul_comm s s₃, mul_smul])
          (fun a b ha hb => by
            change st (ρ s * (s₁ ⊗ₜ[R] (a + b))) n = st (s₁ ⊗ₜ[R] (a + b)) (s • n)
            rw [TensorProduct.tmul_add, mul_add, map_add, map_add]
            exact congr_arg₂ (· + ·) ha hb))
        (fun a b ha hb => by
          change st (ρ s * (a + b)) n = st (a + b) (s • n)
          rw [mul_add, map_add, map_add]; exact congr_arg₂ (· + ·) ha hb))
  exact
    { toFun := L
      map_add' := L.map_add
      map_smul' := fun r z =>
        @TensorProduct.induction_on S _ S3 M _ _ alg3.toModule _
          (fun w => L (r • w) = r • L w) z
          (by
            have h0 : r • (0 : @TensorProduct S _ S3 M _ _ alg3.toModule _) = 0 := @smul_zero R (@TensorProduct S _ S3 M _ _ alg3.toModule _) _ _ r
            rw [h0, map_zero, smul_zero])
          (fun u n => by
            have hl : L (@TensorProduct.tmul S _ S3 M _ _ alg3.toModule _ (r • u) n) =
              st (r • u) n := rfl
            exact hl.trans (by rw [st.map_smul]; rfl))
          (fun a b ha hb => by
            have h1 : r • (a + b) = r • a + r • b := smul_add r a b
            rw [h1, map_add, map_add, smul_add, ha, hb]) }
private noncomputable def li1 {R' S' T' M : Type u} [CommRing R'] [CommRing S'] [CommRing T'] [AddCommGroup M] [Module R' M] (α₂ : R' →+* S') (β : S' →+* T') (ρ₂ : R' →+* T') (h₂ : β.comp α₂ = ρ₂) :
    (let alg2 : Algebra R' S' := α₂.toAlgebra
     let algρ2 : Algebra R' T' := ρ₂.toAlgebra
     (@TensorProduct R' _ S' M _ _ alg2.toModule _) →+
       (@TensorProduct R' _ T' M _ _ algρ2.toModule _)) := by
  let alg2 : Algebra R' S' := α₂.toAlgebra
  let algρ2 : Algebra R' T' := ρ₂.toAlgebra
  let tmρ2 := @TensorProduct.tmul R' _ T' M _ _ algρ2.toModule _
  exact @TensorProduct.liftAddHom R' _ S' M _ _ _ _ alg2.toModule _
    { toFun := fun s =>
        { toFun := fun m => tmρ2 (β s) m
          map_zero' := @TensorProduct.tmul_zero R' _ T' M _ _ algρ2.toModule _ (β s)
          map_add' := @TensorProduct.tmul_add R' _ T' M _ _ algρ2.toModule _ (β s) }
      map_zero' := AddMonoidHom.ext fun m => by
        change tmρ2 (β 0) m = 0; rw [map_zero]
        exact @TensorProduct.zero_tmul R' _ T' M _ _ algρ2.toModule _ m
      map_add' := fun a b => AddMonoidHom.ext fun m => by
        change tmρ2 (β (a + b)) m = tmρ2 (β a) m + tmρ2 (β b) m; rw [map_add]
        exact @TensorProduct.add_tmul R' _ T' M _ _ algρ2.toModule _ (β a) (β b) m }
    (fun r s m => by
      refine Eq.trans ?_ (tmsmal ρ₂ r (β s) m).symm
      change tmρ2 (β (α₂ r * s)) m = tmρ2 (ρ₂ r * β s) m
      rw [← h₂, RingHom.comp_apply, map_mul])
private lemma extrbc {R' S' T' : Type u} [CommRing R'] [CommRing S'] [CommRing T'] (α₁ α₂ : R' →+* S') (β : S' →+* T') (ρ₁ ρ₂ : R' →+* T') (h₁ : ρ₁ = β.comp α₁) (h₂ : β.comp α₂ = ρ₂)
    (d : FD R') (θ : FIso (d.baseChange α₁) (d.baseChange α₂)) :
    ∃ ξ : FIso (d.baseChange ρ₁) (d.baseChange ρ₂), ∀ n : d.Q.Mod,
      let alg1 : Algebra R' S' := α₁.toAlgebra
      let algρ1 : Algebra R' T' := ρ₁.toAlgebra
      let tm1 := @TensorProduct.tmul R' _ S' d.Q.Mod _ _ alg1.toModule _
      let tmρ1 := @TensorProduct.tmul R' _ T' d.Q.Mod _ _ algρ1.toModule _
      (d.Q.bcPkg ρ₂).2 (ξ.e ((d.Q.bcPkg ρ₁).2.symm (tmρ1 1 n))) = li1 α₂ β ρ₂ h₂
          ((d.Q.bcPkg α₂).2 (θ.e ((d.Q.bcPkg α₁).2.symm (tm1 1 n)))) := by
  subst h₁; subst h₂
  refine ⟨(d.bcComp α₁ β).symm.trans
    ((θ.baseChange β).trans (d.bcComp α₂ β)), fun n => ?_⟩
  intro alg1 algρ1 tm1 tmρ1
  let alg2 : Algebra R' S' := α₂.toAlgebra
  let algT : Algebra S' T' := β.toAlgebra
  let algρ2 : Algebra R' T' := (β.comp α₂).toAlgebra
  let tmT1 := @TensorProduct.tmul S' _ T' (d.baseChange α₁).Q.Mod _ _ algT.toModule _
  let tmT2 := @TensorProduct.tmul S' _ T' (d.baseChange α₂).Q.Mod _ _ algT.toModule _
  let c₁ := d.bcComp α₁ β
  let c₂ := d.bcComp α₂ β
  let θβ := θ.baseChange β
  have hL : c₁.symm.e ((d.Q.bcPkg (β.comp α₁)).2.symm (tmρ1 1 n)) = ((d.baseChange α₁).Q.bcPkg β).2.symm
        (tmT1 1 ((d.Q.bcPkg α₁).2.symm (tm1 1 n))) := by
    apply c₁.e.injective
    refine (c₁.e.apply_symm_apply _).trans (Eq.symm ?_)
    apply (d.Q.bcPkg (β.comp α₁)).2.injective
    refine Eq.trans ?_ ((d.Q.bcPkg (β.comp α₁)).2.apply_symm_apply _).symm
    letI : Algebra R' S' := alg1; letI : Algebra S' T' := algT; letI : Algebra R' T' := algρ1
    haveI : IsScalarTower R' S' T' := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let can1 := TensorProduct.AlgebraTensorModule.cancelBaseChange R' S' T' T' d.Q.Mod
    have h1 := ((d.Q.bcPkg (β.comp α₁)).2.apply_symm_apply
      (can1 ((LinearEquiv.baseChange S' T' _ _ (d.Q.bcPkg α₁).2)
        (((d.baseChange α₁).Q.bcPkg β).2
          (((d.baseChange α₁).Q.bcPkg β).2.symm
            ((1 : T') ⊗ₜ[S'] (d.Q.bcPkg α₁).2.symm ((1 : S') ⊗ₜ[R'] n)))))))
    have h2 : can1 ((LinearEquiv.baseChange S' T' _ _ (d.Q.bcPkg α₁).2)
        (((d.baseChange α₁).Q.bcPkg β).2
          (((d.baseChange α₁).Q.bcPkg β).2.symm
            ((1 : T') ⊗ₜ[S'] (d.Q.bcPkg α₁).2.symm ((1 : S') ⊗ₜ[R'] n))))) =
        (1 : T') ⊗ₜ[R'] n := by
      rw [((d.baseChange α₁).Q.bcPkg β).2.apply_symm_apply]
      change can1 ((1 : T') ⊗ₜ[S'] (d.Q.bcPkg α₁).2
        ((d.Q.bcPkg α₁).2.symm ((1 : S') ⊗ₜ[R'] n))) = _
      rw [(d.Q.bcPkg α₁).2.apply_symm_apply, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul]
    exact h1.trans h2
  have hM : θβ.e (((d.baseChange α₁).Q.bcPkg β).2.symm
      (tmT1 1 ((d.Q.bcPkg α₁).2.symm (tm1 1 n)))) =
      ((d.baseChange α₂).Q.bcPkg β).2.symm
        (tmT2 1 (θ.e ((d.Q.bcPkg α₁).2.symm (tm1 1 n)))) := by
    letI : Algebra S' T' := algT
    apply ((d.baseChange α₂).Q.bcPkg β).2.injective
    refine (((d.baseChange α₂).Q.bcPkg β).2.apply_symm_apply _).trans (Eq.trans ?_
      (((d.baseChange α₂).Q.bcPkg β).2.apply_symm_apply _).symm)
    exact congr_arg (LinearEquiv.baseChange S' T' _ _ θ.e)
      (((d.baseChange α₁).Q.bcPkg β).2.apply_symm_apply _)
  have hcomp_app : (c₁.symm.trans (θβ.trans c₂)).e
      ((d.Q.bcPkg (β.comp α₁)).2.symm (tmρ1 1 n)) =
      c₂.e (θβ.e (c₁.symm.e ((d.Q.bcPkg (β.comp α₁)).2.symm (tmρ1 1 n)))) := rfl
  have hLM : θβ.e (c₁.symm.e ((d.Q.bcPkg (β.comp α₁)).2.symm (tmρ1 1 n))) = ((d.baseChange α₂).Q.bcPkg β).2.symm
        (tmT2 1 (θ.e ((d.Q.bcPkg α₁).2.symm (tm1 1 n)))) :=
    (congr_arg θβ.e hL).trans hM
  have hstep1 : (d.Q.bcPkg (β.comp α₂)).2
      ((c₁.symm.trans (θβ.trans c₂)).e ((d.Q.bcPkg (β.comp α₁)).2.symm (tmρ1 1 n))) =
      (d.Q.bcPkg (β.comp α₂)).2
        (c₂.e (((d.baseChange α₂).Q.bcPkg β).2.symm
          (tmT2 1 (θ.e ((d.Q.bcPkg α₁).2.symm (tm1 1 n)))))) := by
    rw [hcomp_app, hLM]
  let w := (d.Q.bcPkg α₂).2 (θ.e ((d.Q.bcPkg α₁).2.symm (tm1 1 n)))
  letI : Algebra R' S' := alg2; letI : Algebra S' T' := algT; letI : Algebra R' T' := algρ2
  haveI : IsScalarTower R' S' T' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let can2 := TensorProduct.AlgebraTensorModule.cancelBaseChange R' S' T' T' d.Q.Mod
  have hc2 : (d.Q.bcPkg (β.comp α₂)).2
      (c₂.e (((d.baseChange α₂).Q.bcPkg β).2.symm
        (tmT2 1 (θ.e ((d.Q.bcPkg α₁).2.symm (tm1 1 n)))))) = can2 ((1 : T') ⊗ₜ[S'] w) :=
    ((d.Q.bcPkg (β.comp α₂)).2.apply_symm_apply _).trans
      (congr_arg (fun z => can2 (LinearEquiv.baseChange S' T' _ _ (d.Q.bcPkg α₂).2 z))
        (((d.baseChange α₂).Q.bcPkg β).2.apply_symm_apply _))
  have hc3 : ∀ z, can2 ((1 : T') ⊗ₜ[S'] z) = li1 α₂ β (β.comp α₂) rfl z := fun z =>
    TensorProduct.induction_on z
      (by rw [TensorProduct.tmul_zero, map_zero, map_zero])
      (fun s m => by
        rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul]
        change (β s * 1) ⊗ₜ[R'] m = β s ⊗ₜ[R'] m; rw [mul_one])
      (fun a b ha hb => by rw [TensorProduct.tmul_add, map_add, map_add, ha, hb])
  exact hstep1.trans (hc2.trans (hc3 w))
private lemma deun {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (h2S : IsUnit (2 : S)) (d : FD S) (θ : FIso (d.baseChange (inlHom φ)) (d.baseChange (inrHom φ))) (n : d.Q.Mod) :
    descMuN φ d.Q.Mod (descF0 φ d θ n) = n := by
  letI : Algebra R S := φ.toAlgebra
  let mulH : (S ⊗[R] S) →+* S :=
    (Algebra.TensorProduct.lmul' R (S := S)).toRingHom
  have hml : RingHom.id S = mulH.comp (inlHom φ) := by
    ext s; exact (mul_one s).symm
  have hmr : mulH.comp (inrHom φ) = RingHom.id S := by
    ext s; exact one_mul s
  rcases extrbc (inlHom φ) (inrHom φ) mulH (RingHom.id S) (RingHom.id S)
    hml hmr d θ with ⟨ξ, hξ⟩
  have hstep := hξ n
  rw [FIso.eq_of_isUnit_two h2S ξ (FIso.refl _)] at hstep
  have h1 := congr_arg (TensorProduct.lid S d.Q.Mod)
    (hstep.symm.trans ((d.Q.bcPkg (RingHom.id S)).2.apply_symm_apply ((1 : S) ⊗ₜ[S] n)))
  rw [TensorProduct.lid_tmul, one_smul] at h1
  refine Eq.trans ?_ h1
  let algL : Algebra S (S ⊗[R] S) := (inlHom φ).toAlgebra
  let algR : Algebra S (S ⊗[R] S) := (inrHom φ).toAlgebra
  let tmL := @TensorProduct.tmul S _ (S ⊗[R] S) d.Q.Mod _ _ algL.toModule _
  let tmR := @TensorProduct.tmul S _ (S ⊗[R] S) d.Q.Mod _ _ algR.toModule _
  let w := (d.Q.bcPkg (inrHom φ)).2
    (θ.e ((d.Q.bcPkg (inlHom φ)).2.symm (tmL 1 n)))
  let L := li1 (inrHom φ) mulH (RingHom.id S) hmr (M := d.Q.Mod)
  change descMuN φ d.Q.Mod (co1 φ d.Q.Mod w) = TensorProduct.lid S d.Q.Mod (L w)
  exact @TensorProduct.induction_on S _ (S ⊗[R] S) d.Q.Mod _ _ algR.toModule _
    (fun z => descMuN φ d.Q.Mod (co1 φ d.Q.Mod z) = TensorProduct.lid S d.Q.Mod (L z)) w
    (by rw [map_zero, map_zero, map_zero, map_zero])
    (fun ss m => TensorProduct.induction_on ss
      (by
        have h0 : tmR 0 m = 0 := @TensorProduct.zero_tmul S _ (S ⊗[R] S) d.Q.Mod _ _ algR.toModule _ m
        change descMuN φ d.Q.Mod (co1 φ d.Q.Mod (tmR 0 m)) = TensorProduct.lid S d.Q.Mod (L (tmR 0 m))
        rw [h0, map_zero, map_zero, map_zero, map_zero])
      (fun s₁ s₂ => (mul_smul s₁ s₂ m).symm)
      (fun a b ha hb => by
        have ha' : tmR (a + b) m = tmR a m + tmR b m := @TensorProduct.add_tmul S _ (S ⊗[R] S) d.Q.Mod _ _ algR.toModule _ a b m
        change descMuN φ d.Q.Mod (co1 φ d.Q.Mod (tmR (a + b) m)) = TensorProduct.lid S d.Q.Mod (L (tmR (a + b) m))
        rw [ha', map_add, map_add, map_add, map_add, ha, hb]))
    (fun a b ha hb => by rw [map_add, map_add, map_add, map_add, ha, hb])
private lemma deco {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (h2 : IsUnit (2 : R)) (d : FD S) (θ : FIso (d.baseChange (inlHom φ)) (d.baseChange (inrHom φ))) (n : d.Q.Mod) :
    letI : Algebra R S := φ.toAlgebra
    letI : Module R d.Q.Mod := Module.compHom d.Q.Mod φ
    let mk₁ : d.Q.Mod →ₗ[R] (S ⊗[R] d.Q.Mod) :=
      { toFun := fun m => (1 : S) ⊗ₜ[R] m
        map_add' := TensorProduct.tmul_add 1
        map_smul' := fun r a => TensorProduct.tmul_smul r (1 : S) a }
    (descF0 φ d θ).lTensor S (descF0 φ d θ n) = mk₁.lTensor S (descF0 φ d θ n) := by
  letI : Algebra R S := φ.toAlgebra
  letI : Module R d.Q.Mod := Module.compHom d.Q.Mod φ
  let inl := inlHom φ; let inr := inrHom φ
  let S3 := S ⊗[R] (S ⊗[R] S)
  have h2S3 : IsUnit (2 : S3) := (map_ofNat (algebraMap R S3) 2) ▸ h2.map (algebraMap R S3)
  let p12 : (S ⊗[R] S) →+* S3 := (Algebra.TensorProduct.lift
      (Algebra.TensorProduct.includeLeft : S →ₐ[R] S3)
      ((Algebra.TensorProduct.includeRight : (S ⊗[R] S) →ₐ[R] S3).comp
        (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] S))
      (fun _ _ => Commute.all _ _)).toRingHom
  let p23 : (S ⊗[R] S) →+* S3 := (Algebra.TensorProduct.includeRight : (S ⊗[R] S) →ₐ[R] S3).toRingHom
  let p13 : (S ⊗[R] S) →+* S3 := (Algebra.TensorProduct.lift
      (Algebra.TensorProduct.includeLeft : S →ₐ[R] S3)
      ((Algebra.TensorProduct.includeRight : (S ⊗[R] S) →ₐ[R] S3).comp
        (Algebra.TensorProduct.includeRight : S →ₐ[R] S ⊗[R] S))
      (fun _ _ => Commute.all _ _)).toRingHom
  have hp12_l : p13.comp inl = p12.comp inl := by ext s; rfl
  have hp12_r : p12.comp inr = p23.comp inl := by ext s; exact one_mul _
  have hp23_r : p23.comp inr = p13.comp inr := by ext s; exact (one_mul _).symm
  rcases extrbc inl inr p12 (p13.comp inl) (p23.comp inl)
    hp12_l hp12_r d θ with ⟨θ12, hθ12⟩
  rcases extrbc inl inr p23 (p23.comp inl) (p13.comp inr)
    rfl hp23_r d θ with ⟨θ23, hθ23⟩
  rcases extrbc inl inr p13 (p13.comp inl) (p13.comp inr)
    rfl rfl d θ with ⟨θ13, hθ13⟩
  have hcoc : θ12.trans θ23 = θ13 := FIso.eq_of_isUnit_two h2S3 _ _
  let col3 := de1 φ d.Q.Mod (p13.comp inr) (fun s s₁ s₂ s₃ => by
    have hpr : (p13.comp inr) s = (1 : S) ⊗ₜ[R] ((1 : S) ⊗ₜ[R] s) := one_mul _
    rw [hpr, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul])
  let algL : Algebra S (S ⊗[R] S) := inl.toAlgebra
  let algR : Algebra S (S ⊗[R] S) := inr.toAlgebra
  let alg3L : Algebra S S3 := (p13.comp inl).toAlgebra
  let alg3M : Algebra S S3 := (p23.comp inl).toAlgebra
  let alg3R : Algebra S S3 := (p13.comp inr).toAlgebra
  let tmL := @TensorProduct.tmul S _ (S ⊗[R] S) d.Q.Mod _ _ algL.toModule _
  let tmR := @TensorProduct.tmul S _ (S ⊗[R] S) d.Q.Mod _ _ algR.toModule _
  let tm3L := @TensorProduct.tmul S _ S3 d.Q.Mod _ _ alg3L.toModule _
  let tm3M := @TensorProduct.tmul S _ S3 d.Q.Mod _ _ alg3M.toModule _
  let tm3R := @TensorProduct.tmul S _ S3 d.Q.Mod _ _ alg3R.toModule _
  let p3L := d.Q.bcPkg (p13.comp inl)
  let p3M := d.Q.bcPkg (p23.comp inl)
  let p3R := d.Q.bcPkg (p13.comp inr)
  let f₀ := descF0 φ d θ
  have hf₀_smul : ∀ (s : S) (m : d.Q.Mod), f₀ (s • m) = s • f₀ m := fun s m => by
    have h1 : (d.Q.bcPkg inr).2 (θ.e ((d.Q.bcPkg inl).2.symm (tmL 1 (s • m)))) =
        inl s • (d.Q.bcPkg inr).2 (θ.e ((d.Q.bcPkg inl).2.symm (tmL 1 m))) :=
      (congr_arg (fun z => (d.Q.bcPkg inr).2 (θ.e z)) (insm φ d s m)).trans ((congr_arg (d.Q.bcPkg inr).2 (θ.e.map_smul (inl s) _)).trans ((d.Q.bcPkg inr).2.map_smul (inl s) _))
    exact (congr_arg (co1 φ d.Q.Mod) h1).trans (colesm φ d.Q.Mod s _)
  let mk₁ : d.Q.Mod →ₗ[R] (S ⊗[R] d.Q.Mod) :=
    { toFun := fun m => (1 : S) ⊗ₜ[R] m
      map_add' := TensorProduct.tmul_add 1
      map_smul' := fun r a => TensorProduct.tmul_smul r (1 : S) a }
  let w := (d.Q.bcPkg inr).2 (θ.e ((d.Q.bcPkg inl).2.symm (tmL 1 n)))
  have hpt := congr_arg (fun g => col3 (p3R.2 (g.e (p3L.2.symm (tm3L 1 n))))) hcoc
  let L13 := li1 inr p13 (p13.comp inr) rfl (M := d.Q.Mod)
  have hRHS : col3 (p3R.2 (θ13.e (p3L.2.symm (tm3L 1 n)))) = mk₁.lTensor S (f₀ n) := by
    refine (congr_arg col3 (hθ13 n)).trans ?_
    exact @TensorProduct.induction_on S _ (S ⊗[R] S) d.Q.Mod _ _ algR.toModule _
      (fun z => col3 (L13 z) = mk₁.lTensor S (co1 φ d.Q.Mod z)) w
      (by simp only [map_zero])
      (fun ss m => TensorProduct.induction_on ss
        (by
          have hz : tmR 0 m = 0 := @TensorProduct.zero_tmul S _ (S ⊗[R] S) d.Q.Mod _ _ algR.toModule _ m
          change col3 (L13 (tmR 0 m)) = mk₁.lTensor S (co1 φ d.Q.Mod (tmR 0 m))
          rw [hz]; simp only [map_zero])
        (fun s₁ s₂ => by
          have hp : p13 (s₁ ⊗ₜ[R] s₂) = s₁ ⊗ₜ[R] ((1 : S) ⊗ₜ[R] s₂) := by
            change (s₁ ⊗ₜ[R] (1 : S ⊗[R] S)) * ((1 : S) ⊗ₜ[R] ((1 : S) ⊗ₜ[R] s₂)) = _
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          exact (congr_arg (fun t => col3 (tm3R t m)) hp : col3 (tm3R (p13 (s₁ ⊗ₜ[R] s₂)) m) = s₁ ⊗ₜ[R] ((1 : S) ⊗ₜ[R] (s₂ • m))))
        (fun a b ha hb => by
          have ha' : tmR (a + b) m = tmR a m + tmR b m := @TensorProduct.add_tmul S _ (S ⊗[R] S) d.Q.Mod _ _ algR.toModule _ a b m
          change col3 (L13 (tmR (a + b) m)) = mk₁.lTensor S (co1 φ d.Q.Mod (tmR (a + b) m))
          rw [ha', map_add, map_add, map_add, map_add, ha, hb]))
      (fun a b ha hb => by rw [map_add, map_add, map_add, map_add, ha, hb])
  let L23 := li1 inr p23 (p13.comp inr) hp23_r (M := d.Q.Mod)
  have h23_elem : ∀ (s₁ s₂ : S) (m : d.Q.Mod), col3 (p3R.2 (θ23.e (p3M.2.symm (tm3M (s₁ ⊗ₜ[R] (s₂ ⊗ₜ[R] (1 : S))) m)))) =
        s₁ ⊗ₜ[R] (s₂ • f₀ m) := fun s₁ s₂ m => by
    let u₁ : S3 := s₁ ⊗ₜ[R] (1 : S ⊗[R] S)
    have hsm : tm3M (s₁ ⊗ₜ[R] (s₂ ⊗ₜ[R] (1 : S))) m = u₁ • tm3M 1 (s₂ • m) := by
      refine Eq.trans ?_ (congr_arg (u₁ • ·) (tmsmal (p23.comp inl) s₂ 1 m).symm)
      change tm3M _ m = tm3M (u₁ * ((p23.comp inl) s₂ * 1)) m
      congr 1; rw [mul_one]
      change _ = (s₁ ⊗ₜ[R] (1 : S ⊗[R] S)) * ((1 : S) ⊗ₜ[R] (s₂ ⊗ₜ[R] (1 : S)))
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have hlin : p3R.2 (θ23.e (p3M.2.symm (u₁ • tm3M 1 (s₂ • m)))) =
        u₁ • p3R.2 (θ23.e (p3M.2.symm (tm3M 1 (s₂ • m)))) :=
      (congr_arg (fun z => p3R.2 (θ23.e z)) (p3M.2.symm.map_smul u₁ _)).trans ((congr_arg p3R.2 (θ23.e.map_smul u₁ _)).trans (p3R.2.map_smul u₁ _))
    rw [hsm, hlin, ← hf₀_smul s₂ m]
    refine (congr_arg (fun z => col3 (u₁ • z)) (hθ23 (s₂ • m))).trans ?_
    let w' := (d.Q.bcPkg inr).2 (θ.e ((d.Q.bcPkg inl).2.symm (tmL 1 (s₂ • m))))
    exact @TensorProduct.induction_on S _ (S ⊗[R] S) d.Q.Mod _ _ algR.toModule _
      (fun z => col3 (u₁ • L23 z) = s₁ ⊗ₜ[R] co1 φ d.Q.Mod z) w'
      (by
        have h0 : u₁ • (0 : @TensorProduct S _ S3 d.Q.Mod _ _ alg3R.toModule _) = 0 := smul_zero u₁
        rw [map_zero, h0, map_zero, map_zero, TensorProduct.tmul_zero])
      (fun ss m' => TensorProduct.induction_on ss
        (by
          have hz : tmR 0 m' = 0 := @TensorProduct.zero_tmul S _ (S ⊗[R] S) d.Q.Mod _ _ algR.toModule _ m'
          have h0 : u₁ • (0 : @TensorProduct S _ S3 d.Q.Mod _ _ alg3R.toModule _) = 0 := smul_zero u₁
          change col3 (u₁ • L23 (tmR 0 m')) = s₁ ⊗ₜ[R] co1 φ d.Q.Mod (tmR 0 m')
          rw [hz, map_zero, h0, map_zero, map_zero, TensorProduct.tmul_zero])
        (fun b₁ b₂ => by
          have hm3 : u₁ * p23 (b₁ ⊗ₜ[R] b₂) = s₁ ⊗ₜ[R] (b₁ ⊗ₜ[R] b₂) := by
            change (s₁ ⊗ₜ[R] (1 : S ⊗[R] S)) * ((1 : S) ⊗ₜ[R] (b₁ ⊗ₜ[R] b₂)) = _
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          change col3 (tm3R (u₁ * p23 (b₁ ⊗ₜ[R] b₂)) m') = s₁ ⊗ₜ[R] (b₁ ⊗ₜ[R] (b₂ • m'))
          rw [hm3]; rfl)
        (fun a b ha hb => by
          have ha' : tmR (a + b) m' = tmR a m' + tmR b m' := @TensorProduct.add_tmul S _ (S ⊗[R] S) d.Q.Mod _ _ algR.toModule _ a b m'
          have hsa : ∀ x y : @TensorProduct S _ S3 d.Q.Mod _ _ alg3R.toModule _,
              u₁ • (x + y) = u₁ • x + u₁ • y := smul_add u₁
          change col3 (u₁ • L23 (tmR (a + b) m')) = s₁ ⊗ₜ[R] co1 φ d.Q.Mod (tmR (a + b) m')
          rw [ha', map_add, hsa, map_add, map_add, TensorProduct.tmul_add, ha, hb]))
      (fun a b ha hb => by
        have hsa : ∀ x y : @TensorProduct S _ S3 d.Q.Mod _ _ alg3R.toModule _,
            u₁ • (x + y) = u₁ • x + u₁ • y := smul_add u₁
        rw [map_add, hsa, map_add, map_add, TensorProduct.tmul_add, ha, hb])
  let L12 := li1 inr p12 (p23.comp inl) hp12_r (M := d.Q.Mod)
  have hLHS : col3 (p3R.2 ((θ12.trans θ23).e (p3L.2.symm (tm3L 1 n)))) = f₀.lTensor S (f₀ n) := by
    let g23 : (@TensorProduct S _ S3 d.Q.Mod _ _ alg3M.toModule _) →+ (S ⊗[R] (S ⊗[R] d.Q.Mod)) :=
      { toFun := fun z => col3 (p3R.2 (θ23.e (p3M.2.symm z)))
        map_zero' :=
          (congr_arg (fun z => col3 (p3R.2 (θ23.e z))) p3M.2.symm.map_zero).trans
            ((congr_arg (fun z => col3 (p3R.2 z)) θ23.e.map_zero).trans ((congr_arg col3 p3R.2.map_zero).trans col3.map_zero))
        map_add' := fun a b =>
          (congr_arg (fun z => col3 (p3R.2 (θ23.e z))) (p3M.2.symm.map_add a b)).trans ((congr_arg col3 ((congr_arg p3R.2 (θ23.e.map_add _ _)).trans
              (p3R.2.map_add _ _))).trans (col3.map_add _ _)) }
    have htr : col3 (p3R.2 ((θ12.trans θ23).e (p3L.2.symm (tm3L 1 n)))) =
        g23 (p3M.2 (θ12.e (p3L.2.symm (tm3L 1 n)))) :=
      congr_arg (fun z => col3 (p3R.2 (θ23.e z))) (p3M.2.symm_apply_apply _).symm
    refine htr.trans ((congr_arg g23 (hθ12 n)).trans ?_)
    exact @TensorProduct.induction_on S _ (S ⊗[R] S) d.Q.Mod _ _ algR.toModule _
      (fun z => g23 (L12 z) = f₀.lTensor S (co1 φ d.Q.Mod z)) w
      (by simp only [map_zero])
      (fun ss m => TensorProduct.induction_on ss
        (by
          have hz : tmR 0 m = 0 := @TensorProduct.zero_tmul S _ (S ⊗[R] S) d.Q.Mod _ _ algR.toModule _ m
          change g23 (L12 (tmR 0 m)) = f₀.lTensor S (co1 φ d.Q.Mod (tmR 0 m))
          rw [hz]; simp only [map_zero])
        (fun s₁ s₂ => by
          have hp : p12 (s₁ ⊗ₜ[R] s₂) = s₁ ⊗ₜ[R] (s₂ ⊗ₜ[R] (1 : S)) := by
            change (s₁ ⊗ₜ[R] (1 : S ⊗[R] S)) * ((1 : S) ⊗ₜ[R] (s₂ ⊗ₜ[R] (1 : S))) = _
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          exact (congr_arg (fun t => g23 (tm3M t m)) hp).trans
            ((h23_elem s₁ s₂ m).trans (congr_arg (s₁ ⊗ₜ[R] ·) (hf₀_smul s₂ m).symm)))
        (fun a b ha hb => by
          have ha' : tmR (a + b) m = tmR a m + tmR b m := @TensorProduct.add_tmul S _ (S ⊗[R] S) d.Q.Mod _ _ algR.toModule _ a b m
          change g23 (L12 (tmR (a + b) m)) = f₀.lTensor S (co1 φ d.Q.Mod (tmR (a + b) m))
          rw [ha', map_add, map_add, map_add, map_add, ha, hb]))
      (fun a b ha hb => by rw [map_add, map_add, map_add, map_add, ha, hb])
  exact hLHS.symm.trans (hpt.trans hRHS)
private lemma demo {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (hff : letI := φ.toAlgebra; Module.FaithfullyFlat R S)
    (d : FD S) (θ : FIso (d.baseChange (inlHom φ)) (d.baseChange (inrHom φ)))
    (M₀ : Type u) [AddCommGroup M₀] [Module R M₀]
    (j₀ : letI : Module R d.Q.Mod := Module.compHom d.Q.Mod φ; M₀ →ₗ[R] d.Q.Mod)
    (canEquiv : letI := φ.toAlgebra; (S ⊗[R] M₀) ≃ₗ[S] d.Q.Mod)
    (hcan : ∀ (s : S) (m : M₀), letI := φ.toAlgebra; canEquiv (s ⊗ₜ[R] m) = s • j₀ m)
    (hθ_M₀ : ∀ m : M₀,
      letI := φ.toAlgebra
      let algL := (inlHom φ).toAlgebra; let algR := (inrHom φ).toAlgebra
      (d.Q.bcPkg (inrHom φ)).2 (θ.e ((d.Q.bcPkg (inlHom φ)).2.symm
        (@TensorProduct.tmul S _ (S ⊗[R] S) d.Q.Mod _ _ algL.toModule _ 1 (j₀ m)))) =
      @TensorProduct.tmul S _ (S ⊗[R] S) d.Q.Mod _ _ algR.toModule _ 1 (j₀ m))
    (y₀ : R) (hy₀ : φ y₀ = d.Q.B d.s d.s) :
    ∃ (m₀ : M₀) (v : d.Q.Mod), j₀ m₀ - d.m = φ y₀ • v := by
  letI : Algebra R S := φ.toAlgebra
  haveI : Module.FaithfullyFlat R S := hff
  letI : Module R d.Q.Mod := Module.compHom d.Q.Mod φ
  let inl := inlHom φ; let inr := inrHom φ
  let pL := d.Q.bcPkg inl; let pR := d.Q.bcPkg inr
  let algL0 : Algebra S (S ⊗[R] S) := inl.toAlgebra
  let algR0 : Algebra S (S ⊗[R] S) := inr.toAlgebra
  let tmL0 := @TensorProduct.tmul S _ (S ⊗[R] S) d.Q.Mod _ _ algL0.toModule _
  let tmR0 := @TensorProduct.tmul S _ (S ⊗[R] S) d.Q.Mod _ _ algR0.toModule _
  let collapseR := co1 φ d.Q.Mod
  let J₀ : Submodule R M₀ := LinearMap.range (y₀ • (LinearMap.id : M₀ →ₗ[R] M₀))
  let qJ : M₀ →ₗ[R] (M₀ ⧸ J₀) := Submodule.mkQ J₀
  let u_m : S ⊗[R] M₀ := canEquiv.symm d.m
  let q_m : S ⊗[R] (M₀ ⧸ J₀) := qJ.lTensor S u_m
  let inlL : S →ₗ[R] S ⊗[R] S := (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] S).toLinearMap
  let inrL : S →ₗ[R] S ⊗[R] S := (Algebra.TensorProduct.includeRight : S →ₐ[R] S ⊗[R] S).toLinearMap
  have hq_eq : inlL.rTensor (M₀ ⧸ J₀) q_m = inrL.rTensor (M₀ ⧸ J₀) q_m := by
    let invR : d.Q.Mod →ₗ[R] (S ⊗[R] M₀) :=
      { toFun := canEquiv.symm
        map_add' := canEquiv.symm.map_add
        map_smul' := fun r n => by
          dsimp only [RingHom.id_apply]
          refine (canEquiv.symm.map_smul (φ r) n).trans
            (TensorProduct.induction_on (canEquiv.symm n) (by rw [smul_zero, smul_zero])
              (fun s₁ m => by
                rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul',
                  smul_eq_mul, Algebra.smul_def]; rfl)
              (fun a b ha hb => by rw [smul_add, smul_add, ha, hb])) }
    let gQ : d.Q.Mod →ₗ[R] (S ⊗[R] (M₀ ⧸ J₀)) := (qJ.lTensor S).comp invR
    let projR : (@TensorProduct S _ (S ⊗[R] S) d.Q.Mod _ _ algR0.toModule _) →ₗ[R]
        ((S ⊗[R] S) ⊗[R] (M₀ ⧸ J₀)) :=
      (TensorProduct.assoc R S S (M₀ ⧸ J₀)).symm.toLinearMap.comp
        ((gQ.lTensor S).comp collapseR)
    have hL : projR (pR.2 (θ.e (pL.2.symm (tmL0 1 d.m)))) = inlL.rTensor (M₀ ⧸ J₀) q_m := by
      have hdm : d.m = canEquiv u_m := (canEquiv.apply_symm_apply d.m).symm
      rw [show q_m = qJ.lTensor S u_m from rfl]; conv_lhs => rw [hdm]
      exact TensorProduct.induction_on u_m
        (by
          have hz : projR (pR.2 (θ.e (pL.2.symm (tmL0 1 (canEquiv 0))))) = 0 := by
            rw [canEquiv.map_zero, show tmL0 1 0 = 0 from @TensorProduct.tmul_zero S _ (S ⊗[R] S) d.Q.Mod _ _ algL0.toModule _ 1]
            exact (congr_arg (fun z => projR (pR.2 (θ.e z))) pL.2.symm.map_zero).trans
              ((congr_arg (fun z => projR (pR.2 z)) θ.e.map_zero).trans ((congr_arg projR pR.2.map_zero).trans projR.map_zero))
          rw [hz, map_zero, map_zero])
        (fun s m => by
          rw [hcan s m]
          have h1 : pR.2 (θ.e (pL.2.symm (tmL0 1 (s • j₀ m)))) = inl s • tmR0 1 (j₀ m) :=
            (congr_arg (fun z => pR.2 (θ.e z)) (insm φ d s (j₀ m))).trans ((congr_arg pR.2 (θ.e.map_smul (inl s) _)).trans
                ((pR.2.map_smul (inl s) _).trans (congr_arg (inl s • ·) (hθ_M₀ m))))
          rw [h1]
          have h2 : collapseR (inl s • tmR0 1 (j₀ m)) = s ⊗ₜ[R] j₀ m := by
            change collapseR (tmR0 ((s ⊗ₜ[R] (1 : S)) * 1) (j₀ m)) = s ⊗ₜ[R] j₀ m
            rw [mul_one]; exact congr_arg (s ⊗ₜ[R] ·) (one_smul S (j₀ m))
          have hcm : canEquiv.symm (j₀ m) = (1 : S) ⊗ₜ[R] m :=
            canEquiv.injective (by rw [canEquiv.apply_symm_apply, hcan, one_smul])
          change (TensorProduct.assoc R S S (M₀ ⧸ J₀)).symm (gQ.lTensor S (collapseR _)) = (s ⊗ₜ[R] (1 : S)) ⊗ₜ[R] qJ m
          rw [h2, LinearMap.lTensor_tmul]
          change (TensorProduct.assoc R S S (M₀ ⧸ J₀)).symm
            (s ⊗ₜ[R] qJ.lTensor S (canEquiv.symm (j₀ m))) = _
          rw [hcm]; rfl)
        (fun a b ha hb => by
          rw [canEquiv.map_add]
          have ht : tmL0 1 (canEquiv a + canEquiv b) = tmL0 1 (canEquiv a) + tmL0 1 (canEquiv b) := @TensorProduct.tmul_add S _ (S ⊗[R] S) d.Q.Mod _ _ algL0.toModule _ 1 _ _
          have hlin : projR (pR.2 (θ.e (pL.2.symm (tmL0 1 (canEquiv a) + tmL0 1 (canEquiv b))))) = projR (pR.2 (θ.e (pL.2.symm (tmL0 1 (canEquiv a))))) +
                projR (pR.2 (θ.e (pL.2.symm (tmL0 1 (canEquiv b))))) :=
            (congr_arg (fun z => projR (pR.2 (θ.e z))) (pL.2.symm.map_add _ _)).trans ((congr_arg projR ((congr_arg pR.2 (θ.e.map_add _ _)).trans (pR.2.map_add _ _))).trans (projR.map_add _ _))
          rw [ht, hlin, map_add, map_add]; exact congr_arg₂ (· + ·) ha hb)
    have hR : projR (tmR0 1 d.m) = inrL.rTensor (M₀ ⧸ J₀) q_m := by
      have hc : collapseR (tmR0 1 d.m) = (1 : S) ⊗ₜ[R] d.m :=
        congr_arg ((1 : S) ⊗ₜ[R] ·) (one_smul S d.m)
      change (TensorProduct.assoc R S S (M₀ ⧸ J₀)).symm (gQ.lTensor S (collapseR (tmR0 1 d.m))) = _
      rw [hc, LinearMap.lTensor_tmul, show gQ d.m = q_m from rfl]
      exact TensorProduct.induction_on q_m (by rw [TensorProduct.tmul_zero, map_zero, map_zero])
        (fun _ _ => rfl) (fun a b ha hb => by rw [TensorProduct.tmul_add, map_add, map_add, ha, hb])
    rw [← hL, ← hR, ← sub_eq_zero, ← projR.map_sub]
    rcases θ.map_m with ⟨wθ, hwθ⟩
    have hdiff : pR.2 (θ.e (pL.2.symm (tmL0 1 d.m))) - tmR0 1 d.m = inr (φ y₀) • pR.2 wθ := by
      have h1 := leq_ssm pR.2 hwθ
      rwa [d.bc_Bs inr, ← hy₀, d.bc_m inr] at h1
    rw [hdiff]
    have hgQ_y : ∀ n : d.Q.Mod, gQ (φ y₀ • n) = 0 := fun n => by
      change qJ.lTensor S (canEquiv.symm (φ y₀ • n)) = 0
      rw [canEquiv.symm.map_smul]
      exact TensorProduct.induction_on (canEquiv.symm n) (by rw [smul_zero, map_zero])
        (fun s₁ m => by
          have hs : φ y₀ • (s₁ ⊗ₜ[R] m) = s₁ ⊗ₜ[R] (y₀ • m) := by
            rw [TensorProduct.smul_tmul', ← TensorProduct.smul_tmul, smul_eq_mul,
              Algebra.smul_def]; rfl
          have hq0 : qJ (y₀ • m) = 0 := (Submodule.Quotient.mk_eq_zero J₀).mpr ⟨m, rfl⟩
          rw [hs, LinearMap.lTensor_tmul, hq0, TensorProduct.tmul_zero])
        (fun a b ha hb => by rw [smul_add, map_add, ha, hb, add_zero])
    exact @TensorProduct.induction_on S _ (S ⊗[R] S) d.Q.Mod _ _ algR0.toModule _
      (fun z => projR (inr (φ y₀) • z) = 0) (pR.2 wθ)
      (by
        rw [show inr (φ y₀) • (0 : @TensorProduct S _ (S ⊗[R] S) d.Q.Mod _ _ algR0.toModule _) = 0
          from smul_zero _, map_zero])
      (fun ss n => by
        refine (congr_arg projR (tmsmal inr (φ y₀) ss n).symm).trans ?_
        exact TensorProduct.induction_on ss
          (by
            have hz : tmR0 0 (φ y₀ • n) = 0 := @TensorProduct.zero_tmul S _ (S ⊗[R] S) d.Q.Mod _ _ algR0.toModule _ _
            change projR (tmR0 0 (φ y₀ • n)) = 0; rw [hz, map_zero])
          (fun s₁ s₂ => by
            change (TensorProduct.assoc R S S (M₀ ⧸ J₀)).symm
              (s₁ ⊗ₜ[R] gQ (s₂ • (φ y₀ • n))) = 0
            rw [smul_comm s₂ (φ y₀) n, hgQ_y, TensorProduct.tmul_zero, map_zero])
          (fun a b ha hb => by
            have ha' : tmR0 (a + b) (φ y₀ • n) = tmR0 a (φ y₀ • n) + tmR0 b (φ y₀ • n) := @TensorProduct.add_tmul S _ (S ⊗[R] S) d.Q.Mod _ _ algR0.toModule _ a b _
            change projR (tmR0 (a + b) (φ y₀ • n)) = 0; rw [ha', map_add, ha, hb, add_zero]))
      (fun a b ha hb => by
        rw [show inr (φ y₀) • (a + b) = inr (φ y₀) • a + inr (φ y₀) • b from smul_add _ a b, map_add, ha, hb, add_zero])
  let iL : S →ₗ[R] S ⊗[R] S :=
    { toFun := fun s => s ⊗ₜ[R] (1 : S)
      map_add' := fun x y => TensorProduct.add_tmul x y 1
      map_smul' := fun r x => TensorProduct.smul_tmul' r x 1 }
  let iR : S →ₗ[R] S ⊗[R] S :=
    { toFun := fun s => (1 : S) ⊗ₜ[R] s
      map_add' := TensorProduct.tmul_add 1
      map_smul' := fun r x => TensorProduct.tmul_smul r (1 : S) x }
  have hiL : TensorProduct.map iL (LinearMap.id : (M₀ ⧸ J₀) →ₗ[R] (M₀ ⧸ J₀)) q_m =
      inlL.rTensor (M₀ ⧸ J₀) q_m :=
    TensorProduct.induction_on q_m (by rw [map_zero, map_zero])
      (fun _ _ => rfl) (fun a b ha hb => by rw [map_add, map_add, ha, hb])
  have hiR : TensorProduct.map iR (LinearMap.id : (M₀ ⧸ J₀) →ₗ[R] (M₀ ⧸ J₀)) q_m =
      inrL.rTensor (M₀ ⧸ J₀) q_m :=
    TensorProduct.induction_on q_m (by rw [map_zero, map_zero])
      (fun _ _ => rfl) (fun a b ha hb => by rw [map_add, map_add, ha, hb])
  have hq_map := hiL.trans (hq_eq.trans hiR.symm)
  rcases famoeq q_m hq_map with ⟨q₀, hq₀, _⟩
  rcases Submodule.Quotient.mk_surjective J₀ q₀ with ⟨m₀, rfl⟩
  have hker : (1 : S) ⊗ₜ[R] m₀ - u_m ∈ LinearMap.ker (qJ.lTensor S) := by
    change qJ.lTensor S ((1 : S) ⊗ₜ[R] m₀ - u_m) = 0
    rw [map_sub, LinearMap.lTensor_tmul]; exact sub_eq_zero.mpr hq₀
  have hexJ : Function.Exact (J₀.subtype.lTensor S) (qJ.lTensor S) := Module.Flat.lTensor_exact S (LinearMap.exact_subtype_mkQ J₀)
  rcases (LinearMap.exact_iff.mp hexJ ▸ hker :
    (1 : S) ⊗ₜ[R] m₀ - u_m ∈ LinearMap.range (J₀.subtype.lTensor S)) with ⟨t, ht⟩
  have hdiv : ∃ v : d.Q.Mod, canEquiv (J₀.subtype.lTensor S t) = φ y₀ • v :=
    TensorProduct.induction_on t ⟨0, by rw [map_zero, map_zero, smul_zero]⟩
      (fun s jm => by
        rcases jm.2 with ⟨m', hm'⟩
        refine ⟨canEquiv (s ⊗ₜ[R] m'), ?_⟩
        have hjm : jm.1 = y₀ • m' := hm'.symm
        change canEquiv (s ⊗ₜ[R] jm.1) = φ y₀ • canEquiv (s ⊗ₜ[R] m')
        rw [hjm, hcan, hcan, show j₀ (y₀ • m') = φ y₀ • j₀ m' from j₀.map_smul y₀ m']
        exact smul_comm s (φ y₀) (j₀ m'))
      (fun a b ⟨va, hva⟩ ⟨vb, hvb⟩ =>
        ⟨va + vb, by rw [map_add, map_add, hva, hvb, smul_add]⟩)
  rcases hdiv with ⟨v, hv⟩
  refine ⟨m₀, v, ?_⟩
  have hc := congr_arg canEquiv ht
  rw [hv, map_sub, hcan 1 m₀, one_smul, canEquiv.apply_symm_apply] at hc
  exact hc.symm
private lemma deex {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (hff : @Module.FaithfullyFlat R S _ _ φ.toAlgebra.toModule) (a y₀ : R) (uS : S) (h : φ a = φ y₀ * uS) :
    ∃ z₀ : R, a = y₀ * z₀ := by
  letI : Algebra R S := φ.toAlgebra
  let Iy : Ideal R := Ideal.span {y₀}
  suffices hmem : a ∈ Iy from Ideal.mem_span_singleton.mp hmem
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := R) (B := S) (R ⧸ Iy)
  change ((1 : S) ⊗ₜ[R] Ideal.Quotient.mk Iy a : S ⊗[R] (R ⧸ Iy)) = (1 : S) ⊗ₜ[R] 0
  rw [TensorProduct.tmul_zero]
  let qI := Ideal.Quotient.mk Iy
  have hqmul : ∀ r : R, r • qI 1 = qI r := fun r => by
    change qI r * qI 1 = qI r; rw [← map_mul, mul_one]
  have h1 : ((1 : S) ⊗ₜ[R] qI a : S ⊗[R] (R ⧸ Iy)) = φ a ⊗ₜ[R] qI 1 := by
    rw [← hqmul a, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
    rfl
  have h2 : (φ y₀ * uS) ⊗ₜ[R] qI 1 = uS ⊗ₜ[R] qI y₀ := by
    change (y₀ • uS) ⊗ₜ[R] qI 1 = _
    rw [TensorProduct.smul_tmul, hqmul y₀]
  have hq0 : qI y₀ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [h1, h, h2, hq0, TensorProduct.tmul_zero]
private lemma mkofde {R S M₀ : Type u} [CommRing R] [CommRing S] (φ : R →+* S) [AddCommGroup M₀] [Module R M₀] (B₀ : M₀ →ₗ[R] M₀ →ₗ[R] R) (hsym : ∀ a b, B₀ a b = B₀ b a)
    (hrk1 : ∀ a b c, B₀ a b • c = B₀ a c • b)
    (huni : ∃ (k : ℕ) (x y : Fin k → M₀), ∑ i, B₀ (x i) (y i) = 1)
    (s₀ m₀ : M₀) (hm₀ : ∃ z₀ : R, 1 - B₀ m₀ m₀ = B₀ s₀ s₀ * z₀)
    (d : FD S)
    (canE : (letI := φ.toAlgebra; S ⊗[R] M₀) ≃ₗ[S] d.Q.Mod)
    (hBcan : letI := φ.toAlgebra; ∀ x y : S ⊗[R] M₀, d.Q.B (canE x) (canE y) = bcBil φ B₀ x y)
    (hs : letI := φ.toAlgebra; canE ((1 : S) ⊗ₜ[R] s₀) = d.s)
    (v : d.Q.Mod)
    (hv : letI := φ.toAlgebra; canE ((1 : S) ⊗ₜ[R] m₀) - d.m = d.Q.B d.s d.s • v) :
    ∃ x₀ : AF R, AF.map φ x₀ = ⟦d⟧ := by
  letI : Algebra R S := φ.toAlgebra
  let pkg₀ := IQ.mkOfMod M₀ B₀ hsym hrk1 huni
  have hB₀ : ∀ a b, B₀ (pkg₀.2 a) (pkg₀.2 b) = pkg₀.1.B a b := fun _ _ => rfl
  let d₀ : FD R :=
    { Q := pkg₀.1
      s := pkg₀.2.symm s₀
      m := pkg₀.2.symm m₀
      hm := by
        rcases hm₀ with ⟨z₀, hz₀⟩
        exact ⟨z₀, by rw [← hB₀, ← hB₀, pkg₀.2.apply_symm_apply, pkg₀.2.apply_symm_apply]; exact hz₀⟩ }
  let pkgS := d₀.Q.bcPkg φ
  let eM : S ⊗[R] pkg₀.1.Mod ≃ₗ[S] S ⊗[R] M₀ := pkg₀.2.baseChange R S pkg₀.1.Mod M₀
  have hBeq : ∀ x y : S ⊗[R] pkg₀.1.Mod,
      bcBil φ B₀ (eM x) (eM y) = bcBil φ d₀.Q.B x y := fun x y =>
    TensorProduct.induction_on x (by simp only [map_zero, LinearMap.zero_apply])
      (fun s₁ a => TensorProduct.induction_on y (by simp only [map_zero])
        (fun s₂ b => by
          change bcBil φ B₀ (s₁ ⊗ₜ[R] pkg₀.2 a) (s₂ ⊗ₜ[R] pkg₀.2 b) = _
          rw [bcBil_t, bcBil_t, hB₀])
        (fun u w hu hw => by simp only [map_add, hu, hw]))
      (fun u w hu hw => by simp only [map_add, LinearMap.add_apply, hu, hw])
  refine ⟨⟦d₀⟧, Quotient.sound ⟨{
    e := pkgS.2.trans (eM.trans canE)
    map_B := fun a b => (hBcan (eM (pkgS.2 a)) (eM (pkgS.2 b))).trans (hBeq (pkgS.2 a) (pkgS.2 b))
    map_s := by
      change canE (eM (pkgS.2 (pkgS.2.symm ((1 : S) ⊗ₜ[R] pkg₀.2.symm s₀)))) = d.s
      rw [pkgS.2.apply_symm_apply]
      change canE ((1 : S) ⊗ₜ[R] pkg₀.2 (pkg₀.2.symm s₀)) = d.s
      rw [pkg₀.2.apply_symm_apply]; exact hs
    map_m := ⟨v, by
      change canE (eM (pkgS.2 (pkgS.2.symm ((1 : S) ⊗ₜ[R] pkg₀.2.symm m₀)))) - d.m = _
      rw [pkgS.2.apply_symm_apply]
      change canE ((1 : S) ⊗ₜ[R] pkg₀.2 (pkg₀.2.symm m₀)) - d.m = _
      rw [pkg₀.2.apply_symm_apply]; exact hv⟩ }⟩⟩
theorem af_eff {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (h2 : IsUnit (2 : R))
    (hff : letI : Algebra R S := φ.toAlgebra; Module.FaithfullyFlat R S)
    (x : AF S) (hx : AF.map (inlHom φ) x = AF.map (inrHom φ) x) :
    ∃ x₀ : AF R, AF.map φ x₀ = x := by
  letI : Algebra R S := φ.toAlgebra
  haveI : Module.FaithfullyFlat R S := hff
  refine Quotient.inductionOn x (fun d hd => ?_) hx
  rcases Quotient.exact hd with ⟨θ⟩
  let inl : S →+* (S ⊗[R] S) := inlHom φ
  let inr : S →+* (S ⊗[R] S) := inrHom φ
  let pL := d.Q.bcPkg inl
  let pR := d.Q.bcPkg inr
  let collapseR := co1 φ d.Q.Mod
  have hcollapseR_tmul : ∀ (s₁ s₂ : S) (n : d.Q.Mod), collapseR (@TensorProduct.tmul S _ (S ⊗[R] S) d.Q.Mod _ _ inr.toAlgebra.toModule _
        (s₁ ⊗ₜ[R] s₂) n) = s₁ ⊗ₜ[R] (s₂ • n) := fun _ _ _ => rfl
  have hcollapseR_repr : ∀ z : @TensorProduct S _ (S ⊗[R] S) d.Q.Mod _ _ inr.toAlgebra.toModule _,
      z = ex φ d.Q.Mod (collapseR z) :=
    fun z => (exco φ d.Q.Mod z).symm
  let f₀ : d.Q.Mod →ₗ[R] (S ⊗[R] d.Q.Mod) := descF0 φ d θ
  have hf₀_smul : ∀ (s : S) (n : d.Q.Mod), f₀ (s • n) = s • f₀ n := fun s n => by
    let algL : Algebra S (S ⊗[R] S) := (inlHom φ).toAlgebra
    let tmL := @TensorProduct.tmul S _ (S ⊗[R] S) d.Q.Mod _ _ algL.toModule _
    change collapseR (pR.2 (θ.e (pL.2.symm (tmL 1 (s • n))))) = s • collapseR (pR.2 (θ.e (pL.2.symm (tmL 1 n))))
    letI : Algebra S (S ⊗[R] S) := (inrHom φ).toAlgebra
    have h1 : pR.2 (θ.e (pL.2.symm (tmL 1 (s • n)))) =
        inlHom φ s • pR.2 (θ.e (pL.2.symm (tmL 1 n))) :=
      (congr_arg (fun z => pR.2 (θ.e z)) (insm φ d s n)).trans ((congr_arg pR.2 (θ.e.map_smul (inlHom φ s) _)).trans (pR.2.map_smul (inlHom φ s) _))
    rw [h1]
    exact colesm φ d.Q.Mod s _
  let μN : (S ⊗[R] d.Q.Mod) →ₗ[S] d.Q.Mod := descMuN φ d.Q.Mod
  have hunit : ∀ n : d.Q.Mod, μN (f₀ n) = n := deun φ (by simpa only [map_ofNat] using h2.map φ) d θ
  let mk₁ : d.Q.Mod →ₗ[R] (S ⊗[R] d.Q.Mod) :=
    { toFun := fun n => (1 : S) ⊗ₜ[R] n
      map_add' := fun a b => TensorProduct.tmul_add 1 a b
      map_smul' := fun r a => TensorProduct.tmul_smul r (1 : S) a }
  have hcocycle : ∀ n : d.Q.Mod, f₀.lTensor S (f₀ n) = mk₁.lTensor S (f₀ n) := deco φ h2 d θ
  let δ : d.Q.Mod →ₗ[R] (S ⊗[R] d.Q.Mod) := f₀ - mk₁
  let M₀ : Submodule R d.Q.Mod := LinearMap.ker δ
  let j₀ : M₀ →ₗ[R] d.Q.Mod := M₀.subtype
  have hj₀_inj : Function.Injective (j₀.lTensor S) := Module.Flat.lTensor_preserves_injective_linearMap j₀ Subtype.val_injective
  have hex_ker : Function.Exact (j₀.lTensor S) (δ.lTensor S) := Module.Flat.lTensor_exact S (LinearMap.exact_subtype_ker_map δ)
  have hf₀_range : ∀ n : d.Q.Mod, ∃! z : S ⊗[R] M₀, j₀.lTensor S z = f₀ n := fun n => by
    have hker : f₀ n ∈ LinearMap.ker (δ.lTensor S) := by
      change (f₀ - mk₁).lTensor S (f₀ n) = 0
      rw [LinearMap.lTensor_sub, LinearMap.sub_apply, sub_eq_zero]
      exact hcocycle n
    rcases (LinearMap.exact_iff.mp hex_ker ▸ hker : f₀ n ∈ LinearMap.range (j₀.lTensor S))
      with ⟨z, hz⟩
    exact ⟨z, hz, fun z' hz' => hj₀_inj (hz'.trans hz.symm)⟩
  let jS : (S ⊗[R] M₀) →ₗ[S] (S ⊗[R] d.Q.Mod) :=
    { toFun := j₀.lTensor S
      map_add' := (j₀.lTensor S).map_add
      map_smul' := fun s z => TensorProduct.induction_on z
        (by rw [smul_zero, map_zero, smul_zero])
        (fun s₁ m => by
          simp only [RingHom.id_apply, TensorProduct.smul_tmul', LinearMap.lTensor_tmul])
        (fun a b ha hb => by
          dsimp only [RingHom.id_apply] at ha hb ⊢
          rw [smul_add, map_add, map_add, smul_add, ha, hb]) }
  let can : (S ⊗[R] M₀) →ₗ[S] d.Q.Mod := μN.comp jS
  have hcan_tmul : ∀ (s : S) (m : M₀), can (s ⊗ₜ[R] m) = s • m.1 := fun _ _ => rfl
  let invCan : d.Q.Mod →ₗ[S] (S ⊗[R] M₀) :=
    { toFun := fun n => (hf₀_range n).choose
      map_add' := fun a b => hj₀_inj (by
        have hab := (hf₀_range (a + b)).choose_spec.1
        have ha := (hf₀_range a).choose_spec.1
        have hb := (hf₀_range b).choose_spec.1
        rw [hab, map_add, map_add, ha, hb])
      map_smul' := fun s n => hj₀_inj (by
        have hsm : j₀.lTensor S (s • (hf₀_range n).choose) =
            s • j₀.lTensor S (hf₀_range n).choose :=
          TensorProduct.induction_on (hf₀_range n).choose (by simp)
            (fun s₁ m => by simp [TensorProduct.smul_tmul'])
            (fun a b ha hb => by rw [smul_add, map_add, map_add, smul_add, ha, hb])
        rw [RingHom.id_apply, (hf₀_range (s • n)).choose_spec.1, hsm,
          (hf₀_range n).choose_spec.1, hf₀_smul]) }
  let canEquiv : (S ⊗[R] M₀) ≃ₗ[S] d.Q.Mod :=
    { toLinearMap := can
      invFun := invCan
      left_inv := fun z => hj₀_inj (TensorProduct.induction_on z
        (by change j₀.lTensor S (invCan (can 0)) = j₀.lTensor S 0; simp only [map_zero])
        (fun s m => by
          have hm : f₀ m.1 = (1 : S) ⊗ₜ[R] m.1 := sub_eq_zero.mp m.2
          change j₀.lTensor S (hf₀_range (s • m.1)).choose = s ⊗ₜ[R] m.1
          rw [(hf₀_range (s • m.1)).choose_spec.1, hf₀_smul, hm, TensorProduct.smul_tmul', smul_eq_mul, mul_one])
        (fun a b ha hb => by
          change j₀.lTensor S (invCan (can (a + b))) = j₀.lTensor S (a + b)
          simp only [map_add]; exact congr_arg₂ (· + ·) ha hb))
      right_inv := fun n => by
        change μN (j₀.lTensor S (hf₀_range n).choose) = n
        rw [(hf₀_range n).choose_spec.1, hunit] }
  let algL0 : Algebra S (S ⊗[R] S) := inl.toAlgebra
  let algR0 : Algebra S (S ⊗[R] S) := inr.toAlgebra
  let tmL0 := @TensorProduct.tmul S _ (S ⊗[R] S) d.Q.Mod _ _ algL0.toModule _
  let tmR0 := @TensorProduct.tmul S _ (S ⊗[R] S) d.Q.Mod _ _ algR0.toModule _
  have hθ_M₀ : ∀ m : M₀,
      pR.2 (θ.e (pL.2.symm (tmL0 1 m.1))) = tmR0 1 m.1 := fun m => by
    have hm : f₀ m.1 = (1 : S) ⊗ₜ[R] m.1 := sub_eq_zero.mp m.2
    have hrep : pR.2 (θ.e (pL.2.symm (tmL0 1 m.1))) = ex φ d.Q.Mod (f₀ m.1) := hcollapseR_repr (pR.2 (θ.e (pL.2.symm (tmL0 1 m.1))))
    rw [hm] at hrep; exact hrep
  have hB_eq : ∀ a b : M₀, ∃! r : R, φ r = d.Q.B a.1 b.1 := fun a b => by
    refine farieq (d.Q.B a.1 b.1) ?_
    have hiso : bcBil inr d.Q.B
          (pR.2 (θ.e (pL.2.symm (tmL0 1 a.1)))) (pR.2 (θ.e (pL.2.symm (tmL0 1 b.1)))) =
        bcBil inl d.Q.B
          (pL.2 (pL.2.symm (tmL0 1 a.1))) (pL.2 (pL.2.symm (tmL0 1 b.1))) :=
      θ.map_B (pL.2.symm (tmL0 1 a.1)) (pL.2.symm (tmL0 1 b.1))
    rw [hθ_M₀ a, hθ_M₀ b, pL.2.apply_symm_apply, pL.2.apply_symm_apply, bcBil_t, bcBil_t, one_mul, one_mul, one_mul] at hiso
    exact hiso.symm
  have hφ_inj : Function.Injective φ := fun r₁ r₂ hr =>
    (farieq (φ r₁) (by
      have := RingHom.congr_fun (incoeq φ) r₁
      exact this)).unique rfl hr.symm
  let B₀ : M₀ →ₗ[R] M₀ →ₗ[R] R :=
    { toFun := fun a =>
        { toFun := fun b => (hB_eq a b).choose
          map_add' := fun b₁ b₂ => hφ_inj (by
            rw [map_add, (hB_eq a (b₁ + b₂)).choose_spec.1, (hB_eq a b₁).choose_spec.1, (hB_eq a b₂).choose_spec.1, Submodule.coe_add, map_add])
          map_smul' := fun r b => hφ_inj (by
            dsimp only [RingHom.id_apply]
            rw [smul_eq_mul, map_mul, (hB_eq a (r • b)).choose_spec.1, (hB_eq a b).choose_spec.1]
            change d.Q.B a.1 (φ r • b.1) = φ r * d.Q.B a.1 b.1
            rw [map_smul, smul_eq_mul]) }
      map_add' := fun a₁ a₂ => LinearMap.ext fun b => hφ_inj (by
        change φ ((hB_eq (a₁ + a₂) b).choose) = φ ((hB_eq a₁ b).choose + (hB_eq a₂ b).choose)
        rw [map_add, (hB_eq (a₁ + a₂) b).choose_spec.1, (hB_eq a₁ b).choose_spec.1, (hB_eq a₂ b).choose_spec.1, Submodule.coe_add, map_add, LinearMap.add_apply])
      map_smul' := fun r a => LinearMap.ext fun b => hφ_inj (by
        change φ ((hB_eq (r • a) b).choose) = φ (r * (hB_eq a b).choose)
        rw [map_mul, (hB_eq (r • a) b).choose_spec.1, (hB_eq a b).choose_spec.1]
        change d.Q.B (φ r • a.1) b.1 = φ r * d.Q.B a.1 b.1
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul]) }
  have hB₀ : ∀ a b : M₀, φ (B₀ a b) = d.Q.B a.1 b.1 := fun a b => (hB_eq a b).choose_spec.1
  have hB₀_symm : ∀ a b, B₀ a b = B₀ b a := fun a b =>
    hφ_inj (by rw [hB₀, hB₀, d.Q.symm])
  have hB₀_rank1 : ∀ a b c : M₀, B₀ a b • c = B₀ a c • b := fun a b c =>
    Subtype.ext (by
      change φ (B₀ a b) • c.1 = φ (B₀ a c) • b.1
      rw [hB₀, hB₀, d.Q.rank1])
  have hB₀_can : ∀ u v : S ⊗[R] M₀,
      d.Q.B (canEquiv u) (canEquiv v) = bcBil φ B₀ u v := fun u v =>
    TensorProduct.induction_on u (by simp)
      (fun s₁ a => TensorProduct.induction_on v (by simp)
        (fun s₂ b => by
          change d.Q.B (s₁ • a.1) (s₂ • b.1) = _
          rw [bcBil_t, hB₀ a b, d.Q.B.map_smul, LinearMap.smul_apply,
            (d.Q.B a.1).map_smul, smul_eq_mul, smul_eq_mul]; ring)
        (fun x y hx hy => by simp [map_add, hx, hy]))
      (fun x y hx hy => by simp [map_add, hx, hy])
  have hB₀_unimod : ∃ (k : ℕ) (x y : Fin k → M₀), ∑ i, B₀ (x i) (y i) = 1 := by
    let genSet : Set R := {r : R | ∃ a b : M₀, B₀ a b = r}
    let I : Ideal R := Ideal.span genSet
    have hItop : I = ⊤ := by
      apply faideq (R := R) (S := S) I
      rw [Ideal.eq_top_iff_one]
      have hmem_bc : ∀ u v : S ⊗[R] M₀, bcBil φ B₀ u v ∈ I.map φ := fun u v =>
        TensorProduct.induction_on u (by simp)
          (fun s₁ a => TensorProduct.induction_on v (by simp)
            (fun s₂ b => by
              rw [bcBil_t]
              exact Ideal.mul_mem_left _ (s₁ * s₂)
                (Ideal.mem_map_of_mem φ (Ideal.subset_span ⟨a, b, rfl⟩)))
            (fun x y hx hy => by rw [map_add]; exact Ideal.add_mem _ hx hy))
          (fun x y hx hy => by rw [map_add]; exact Ideal.add_mem _ hx hy)
      rcases d.Q.unimod with ⟨k, x, y, hxy⟩
      rw [← hxy]
      refine Ideal.sum_mem _ fun i _ => ?_
      have := hmem_bc (canEquiv.symm (x i)) (canEquiv.symm (y i))
      rwa [← hB₀_can, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at this
    have h1I : (1 : R) ∈ Submodule.span R genSet := by
      change (1 : R) ∈ I; rw [hItop]; trivial
    rcases Submodule.mem_span_set.mp h1I with ⟨c, hc_sub, hsum⟩
    let eqv : Fin c.support.card ≃ c.support := c.support.equivFin.symm
    have hpair : ∀ i : Fin c.support.card,
        ∃ a b : M₀, B₀ a b = c (eqv i).1 * (eqv i).1 := fun i => by
      rcases hc_sub (eqv i).2 with ⟨a, b, hab⟩
      exact ⟨c (eqv i).1 • a, b, by rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hab]⟩
    choose xf yf hxyf using hpair
    refine ⟨c.support.card, xf, yf, ?_⟩
    simp only [hxyf]
    rw [Fintype.sum_equiv eqv _ (fun x : c.support => c x.1 * x.1) (fun _ => rfl),
      Finset.sum_coe_sort c.support (fun x => c x * x)]
    simpa only [Finsupp.sum, smul_eq_mul, mul_comm] using hsum
  have hs_mem : d.s ∈ M₀ := by
    change f₀ d.s - (1 : S) ⊗ₜ[R] d.s = 0
    rw [sub_eq_zero]
    have hms : pR.2 (θ.e (pL.2.symm (tmL0 1 d.s))) = tmR0 1 d.s := (congr_arg pR.2 θ.map_s).trans (d.bc_s inr)
    change collapseR (pR.2 (θ.e (pL.2.symm (tmL0 1 d.s)))) = (1 : S) ⊗ₜ[R] d.s
    rw [hms]; exact congr_arg ((1 : S) ⊗ₜ[R] ·) (one_smul S d.s)
  let s₀ : M₀ := ⟨d.s, hs_mem⟩
  let y₀ : R := B₀ s₀ s₀
  have hy₀ : φ y₀ = d.Q.B d.s d.s := hB₀ s₀ s₀
  have hm_desc : ∃ (m₀ : M₀) (v : d.Q.Mod), m₀.1 - d.m = φ y₀ • v := demo φ hff d θ M₀ j₀ canEquiv hcan_tmul hθ_M₀ y₀ hy₀
  rcases hm_desc with ⟨m₀, v, hv⟩
  have hm₀ : ∃ z₀ : R, 1 - B₀ m₀ m₀ = y₀ * z₀ := by
    rcases d.hm with ⟨zS, hzS⟩
    refine deex φ hff (1 - B₀ m₀ m₀) y₀ (zS - d.Q.B v (m₀.1 + d.m)) ?_
    have hexp : d.Q.B m₀.1 m₀.1 - d.Q.B d.m d.m = d.Q.B (m₀.1 - d.m) (m₀.1 + d.m) := by
      rw [map_sub, LinearMap.sub_apply, map_add, map_add, d.Q.symm d.m m₀.1]; ring
    have hbv : d.Q.B (m₀.1 - d.m) (m₀.1 + d.m) = φ y₀ * d.Q.B v (m₀.1 + d.m) := by
      rw [hv, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [← hy₀] at hzS
    rw [map_sub, map_one, hB₀]
    linear_combination hzS - hexp - hbv
  exact mkofde φ B₀ hB₀_symm hB₀_rank1 hB₀_unimod s₀ m₀ hm₀ d canEquiv hB₀_can
    (one_smul S d.s) v (by
      have hc : canEquiv ((1 : S) ⊗ₜ[R] m₀) = m₀.1 := one_smul S m₀.1
      rw [hc, ← hy₀, hv])
lemma ff_piAw {R : Type u} [CommRing R] {m : ℕ} (g : Fin m → R) (hg : Ideal.span (Set.range g) = ⊤) :
    Module.FaithfullyFlat R (∀ i : Fin m, Localization.Away (g i)) := by
  haveI : Module.Flat R (∀ i : Fin m, Localization.Away (g i)) := inferInstance
  apply Module.FaithfullyFlat.of_comap_surjective
  intro P
  have hnot : ¬ Set.range g ⊆ (P.asIdeal : Set R) := fun hsub =>
    P.isPrime.ne_top (top_unique (hg ▸ Ideal.span_le.mpr hsub))
  rcases Set.not_subset.mp hnot with ⟨_, ⟨i₀, rfl⟩, hgi₀⟩
  have hdisj : Disjoint (Submonoid.powers (g i₀) : Set R) (P.asIdeal : Set R) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hmem
    exact hgi₀ (P.isPrime.mem_of_pow_mem n hmem)
  let Qid : Ideal (Localization.Away (g i₀)) := Ideal.map (algebraMap R (Localization.Away (g i₀))) P.asIdeal
  have hQp : Qid.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (g i₀))
      (Localization.Away (g i₀)) P.asIdeal P.isPrime hdisj
  let Q : PrimeSpectrum (Localization.Away (g i₀)) := ⟨Qid, hQp⟩
  have hQ : PrimeSpectrum.comap (algebraMap R (Localization.Away (g i₀))) Q = P :=
    PrimeSpectrum.ext (IsLocalization.comap_map_of_isPrime_disjoint
      (Submonoid.powers (g i₀)) (Localization.Away (g i₀)) P.isPrime hdisj)
  let pr : (∀ i : Fin m, Localization.Away (g i)) →+* Localization.Away (g i₀) := Pi.evalRingHom _ i₀
  refine ⟨PrimeSpectrum.comap pr Q, ?_⟩
  rw [← PrimeSpectrum.comap_comp_apply]
  exact hQ
end AffFoldedDescent
section QuadAlgSection
open AlgebraicGeometry
def QA {R : Type u} [CommRing R] (Q : IQ R) : Type u :=
  R × Q.Mod
namespace QA
variable {R : Type u} [CommRing R] {Q : IQ R}
instance : CommRing (QA Q) where
  zero := ((0 : R), (0 : Q.Mod))
  one := ((1 : R), (0 : Q.Mod))
  add x y := (x.1 + y.1, x.2 + y.2)
  neg x := (-x.1, -x.2)
  sub x y := (x.1 - y.1, x.2 - y.2)
  nsmul n x := (n • x.1, n • x.2)
  zsmul n x := (n • x.1, n • x.2)
  mul x y := (x.1 * y.1 + Q.B x.2 y.2, x.1 • y.2 + y.1 • x.2)
  add_assoc a b c := Prod.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := Prod.ext (zero_add _) (zero_add _)
  add_zero a := Prod.ext (add_zero _) (add_zero _)
  add_comm a b := Prod.ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel a := Prod.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg a b := Prod.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero a := Prod.ext (zero_nsmul a.1) (zero_nsmul a.2)
  nsmul_succ n a := Prod.ext (succ_nsmul a.1 n) (succ_nsmul a.2 n)
  zsmul_zero' a := Prod.ext (zero_zsmul a.1) (zero_zsmul a.2)
  zsmul_succ' n a := Prod.ext (SubNegMonoid.zsmul_succ' n a.1) (SubNegMonoid.zsmul_succ' n a.2)
  zsmul_neg' n a := Prod.ext (SubNegMonoid.zsmul_neg' n a.1) (SubNegMonoid.zsmul_neg' n a.2)
  one_mul a := Prod.ext (by change 1 * a.1 + Q.B 0 a.2 = a.1; simp)
    (by change (1 : R) • a.2 + a.1 • (0 : Q.Mod) = a.2; simp)
  mul_one a := Prod.ext (by change a.1 * 1 + Q.B a.2 0 = a.1; simp)
    (by change a.1 • (0 : Q.Mod) + (1 : R) • a.2 = a.2; simp)
  zero_mul a := Prod.ext (by change 0 * a.1 + Q.B 0 a.2 = 0; simp)
    (by change (0 : R) • a.2 + a.1 • (0 : Q.Mod) = 0; simp)
  mul_zero a := Prod.ext (by change a.1 * 0 + Q.B a.2 0 = 0; simp)
    (by change a.1 • (0 : Q.Mod) + (0 : R) • a.2 = 0; simp)
  left_distrib a b c := Prod.ext
    (by change a.1 * (b.1 + c.1) + Q.B a.2 (b.2 + c.2) =
          (a.1 * b.1 + Q.B a.2 b.2) + (a.1 * c.1 + Q.B a.2 c.2)
        rw [map_add]; ring)
    (by change a.1 • (b.2 + c.2) + (b.1 + c.1) • a.2 =
          (a.1 • b.2 + b.1 • a.2) + (a.1 • c.2 + c.1 • a.2)
        rw [smul_add, add_smul]; abel)
  right_distrib a b c := Prod.ext
    (by change (a.1 + b.1) * c.1 + Q.B (a.2 + b.2) c.2 =
          (a.1 * c.1 + Q.B a.2 c.2) + (b.1 * c.1 + Q.B b.2 c.2)
        rw [map_add, LinearMap.add_apply]; ring)
    (by change (a.1 + b.1) • c.2 + c.1 • (a.2 + b.2) =
          (a.1 • c.2 + c.1 • a.2) + (b.1 • c.2 + c.1 • b.2)
        rw [add_smul, smul_add]; abel)
  mul_comm a b := Prod.ext
    (by change a.1 * b.1 + Q.B a.2 b.2 = b.1 * a.1 + Q.B b.2 a.2
        rw [Q.symm a.2 b.2]; ring)
    (by change a.1 • b.2 + b.1 • a.2 = b.1 • a.2 + a.1 • b.2; abel)
  mul_assoc a b c := Prod.ext
    (by change (a.1 * b.1 + Q.B a.2 b.2) * c.1 + Q.B (a.1 • b.2 + b.1 • a.2) c.2 =
          a.1 * (b.1 * c.1 + Q.B b.2 c.2) + Q.B a.2 (b.1 • c.2 + c.1 • b.2)
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        ring)
    (by change (a.1 * b.1 + Q.B a.2 b.2) • c.2 + c.1 • (a.1 • b.2 + b.1 • a.2) =
          a.1 • (b.1 • c.2 + c.1 • b.2) + (b.1 * c.1 + Q.B b.2 c.2) • a.2
        have hrk : Q.B a.2 b.2 • c.2 = Q.B b.2 c.2 • a.2 := by
          rw [Q.symm a.2 b.2]; exact Q.rank1 b.2 a.2 c.2
        simp only [add_smul, smul_add, ← mul_smul, hrk]
        rw [mul_comm c.1 a.1, mul_comm c.1 b.1]; abel)
def ofR (Q : IQ R) : R →+* QA Q where
  toFun r := (r, 0)
  map_one' := rfl
  map_zero' := rfl
  map_add' a b := Prod.ext rfl (add_zero 0).symm
  map_mul' a b := Prod.ext
    (by change a * b = a * b + Q.B 0 0; simp)
    (by change (0 : Q.Mod) = a • 0 + b • 0; simp)
lemma onadco (Q : IQ R) (m : Q.Mod) :
    ((1, m) : QA Q) + ((1, -m) : QA Q) = (2 : QA Q) :=
  (show ((1, m) : QA Q) + ((1, -m) : QA Q) = ofR Q 2 from
    Prod.ext one_add_one_eq_two (add_neg_cancel m)).trans (map_ofNat (ofR Q) 2)
instance : Algebra R (QA Q) := RingHom.toAlgebra (ofR Q)
lemma algebraMap_apply (r : R) : algebraMap R (QA Q) r = ((r, (0 : Q.Mod)) : QA Q) :=
  rfl
lemma alin : Function.Injective (algebraMap R (QA Q)) := fun a b h => by
  rw [algebraMap_apply, algebraMap_apply] at h
  exact (Prod.mk.inj h).1
def inlMod (a : Q.Mod) : QA Q := ((0 : R), a)
lemma eqalad (x : QA Q) :
    x = algebraMap R (QA Q) x.1 + inlMod x.2 :=
  Prod.ext (by rw [algebraMap_apply]; change x.1 = x.1 + 0; simp)
    (by rw [algebraMap_apply]; change x.2 = 0 + x.2; simp)
lemma inmu (a b : Q.Mod) :
    inlMod a * inlMod b = algebraMap R (QA Q) (Q.B a b) :=
  Prod.ext
    (by rw [algebraMap_apply]; change 0 * 0 + Q.B a b = Q.B a b; simp)
    (by rw [algebraMap_apply]; change (0 : R) • b + (0 : R) • a = 0; simp)
lemma inad (a b : Q.Mod) : inlMod (a + b) = inlMod a + inlMod b :=
  Prod.ext (zero_add (0 : R)).symm rfl
lemma ins1 (r : R) (a : Q.Mod) :
    inlMod (r • a) = algebraMap R (QA Q) r * inlMod a :=
  Prod.ext
    (by rw [algebraMap_apply]; change (0 : R) = r * 0 + Q.B 0 a; simp)
    (by rw [algebraMap_apply]; change r • a = r • a + (0 : R) • 0; simp)
def conj (Q : IQ R) : QA Q →+* QA Q where
  toFun x := (x.1, -x.2)
  map_one' := Prod.ext rfl neg_zero
  map_zero' := Prod.ext rfl neg_zero
  map_add' x y := Prod.ext rfl (neg_add _ _)
  map_mul' x y := Prod.ext
    (by change x.1 * y.1 + Q.B x.2 y.2 = x.1 * y.1 + Q.B (-x.2) (-y.2); simp)
    (by change -(x.1 • y.2 + y.1 • x.2) = x.1 • (-y.2) + y.1 • (-x.2); simp [add_comm])
lemma coal (r : R) : conj Q (algebraMap R (QA Q) r) = algebraMap R (QA Q) r := by
  rw [algebraMap_apply]; exact Prod.ext rfl neg_zero
def liftHom {D : Type u} [CommRing D] (h : R →+* D)
    (lam : letI : Algebra R D := h.toAlgebra; Q.Mod →ₗ[R] D)
    (hlam : ∀ a b, (letI : Algebra R D := h.toAlgebra; lam a * lam b = h (Q.B a b))) :
    QA Q →+* D :=
  letI : Algebra R D := h.toAlgebra
  {
  toFun x := h x.1 + lam x.2
  map_one' := by change h 1 + lam 0 = 1; simp
  map_zero' := by change h 0 + lam 0 = 0; simp
  map_add' x y := by
    change h (x.1 + y.1) + lam (x.2 + y.2) = (h x.1 + lam x.2) + (h y.1 + lam y.2)
    rw [map_add, map_add]; ring
  map_mul' x y := by
    letI : Algebra R D := h.toAlgebra
    change h (x.1 * y.1 + Q.B x.2 y.2) + lam (x.1 • y.2 + y.1 • x.2) = (h x.1 + lam x.2) * (h y.1 + lam y.2)
    have hs1 : lam (x.1 • y.2) = h x.1 * lam y.2 := lam.map_smul x.1 y.2
    have hs2 : lam (y.1 • x.2) = h y.1 * lam x.2 := lam.map_smul y.1 x.2
    rw [map_add, map_mul, map_add, hs1, hs2, ← hlam x.2 y.2]; ring }
lemma lico {D : Type u} [CommRing D] (h : R →+* D)
    (lam : letI : Algebra R D := h.toAlgebra; Q.Mod →ₗ[R] D)
    (hlam : ∀ a b, (letI : Algebra R D := h.toAlgebra; lam a * lam b = h (Q.B a b))) :
    (liftHom h lam hlam).comp (algebraMap R (QA Q)) = h := by
  letI : Algebra R D := h.toAlgebra
  ext r; rw [RingHom.comp_apply, algebraMap_apply]
  change h r + lam 0 = h r; simp
lemma liin {D : Type u} [CommRing D] (h : R →+* D)
    (lam : letI : Algebra R D := h.toAlgebra; Q.Mod →ₗ[R] D)
    (hlam : ∀ a b, (letI : Algebra R D := h.toAlgebra; lam a * lam b = h (Q.B a b))) (a : Q.Mod) :
    liftHom h lam hlam (inlMod a) = (letI : Algebra R D := h.toAlgebra; lam a) := by
  letI : Algebra R D := h.toAlgebra
  change h 0 + lam a = lam a; simp
lemma hom_ext {D : Type u} [CommRing D] {ψ₁ ψ₂ : QA Q →+* D} (hR : ψ₁.comp (algebraMap R (QA Q)) = ψ₂.comp (algebraMap R (QA Q)))
    (hM : ∀ a : Q.Mod, ψ₁ (inlMod a) = ψ₂ (inlMod a)) : ψ₁ = ψ₂ := by
  ext x
  rw [eqalad x, map_add, map_add, hM x.2]
  exact congr_arg (· + ψ₂ (inlMod x.2)) (RingHom.congr_fun hR x.1)
lemma is (Q : IQ R) : Algebra.IsIntegral R (QA Q) := ⟨fun x => by
  refine ⟨(Polynomial.X - Polynomial.C x.1) ^ 2 - Polynomial.C (Q.B x.2 x.2), ?_, ?_⟩
  · by_cases htriv : Nontrivial R
    · refine ((Polynomial.monic_X_sub_C x.1).pow 2).sub_of_left ?_
      rw [Polynomial.degree_eq_natDegree ((Polynomial.monic_X_sub_C x.1).pow 2).ne_zero, (Polynomial.monic_X_sub_C x.1).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      exact Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (by omega))
    · haveI : Subsingleton R := not_nontrivial_iff_subsingleton.mp htriv
      exact Subsingleton.elim _ 1
  · rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_C]
    have hsub : x - algebraMap R (QA Q) x.1 = inlMod x.2 := (eq_sub_of_add_eq' (eqalad x).symm).symm
    rw [hsub, sq, inmu, sub_self]⟩
lemma et_fr {S : Type u} [CommRing S] (v : S) (h2v : IsUnit (2 * v)) :
    Algebra.Etale S (S[X] ⧸ Ideal.span ({Polynomial.X ^ 2 - Polynomial.C v} : Set S[X])) := by
  let P : StandardEtalePair S :=
    { f := Polynomial.X ^ 2 - Polynomial.C v
      monic_f := Polynomial.monic_X_pow_sub_C v (by omega)
      g := 1
      cond := by
        let w : S := ↑h2v.unit⁻¹
        have hw : (2 * v) * w = 1 := h2v.mul_val_inv
        refine ⟨Polynomial.C w * Polynomial.X, Polynomial.C (-(2 * w)), 1, ?_⟩
        have hder : Polynomial.derivative (Polynomial.X ^ 2 - Polynomial.C v : S[X]) =
            Polynomial.C 2 * Polynomial.X := by
          rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero]
          simp [Polynomial.C_ofNat]
        rw [hder, pow_one]
        calc Polynomial.C 2 * Polynomial.X * (Polynomial.C w * Polynomial.X) +
              (Polynomial.X ^ 2 - Polynomial.C v) * Polynomial.C (-(2 * w))
            = (Polynomial.C 2 * Polynomial.C w + Polynomial.C (-(2 * w))) * Polynomial.X ^ 2 -
                Polynomial.C v * Polynomial.C (-(2 * w)) := by ring
          _ = Polynomial.C ((2 * v) * w) := by
                have hc2 : (Polynomial.C (2 : S) : S[X]) * Polynomial.C w +
                    Polynomial.C (-(2 * w)) = 0 := by
                  rw [← Polynomial.C_mul, ← Polynomial.C_add, add_neg_cancel, Polynomial.C_0]
                rw [hc2, zero_mul, zero_sub, ← Polynomial.C_mul, ← Polynomial.C_neg]
                exact congr_arg Polynomial.C (by ring)
          _ = 1 := by rw [hw, map_one] }
  let Qring := S[X] ⧸ Ideal.span ({Polynomial.X ^ 2 - Polynomial.C v} : Set S[X])
  let xQ : Qring := Ideal.Quotient.mk _ Polynomial.X
  have hxQ : P.HasMap xQ := by
    refine ⟨?_, ?_⟩
    · change Polynomial.aeval xQ (Polynomial.X ^ 2 - Polynomial.C v) = 0
      have : Polynomial.aeval xQ (Polynomial.X ^ 2 - Polynomial.C v) =
          Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ 2 - Polynomial.C v} : Set S[X]))
            (Polynomial.X ^ 2 - Polynomial.C v) := by
        rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_sub, map_pow]; rfl
      rw [this]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    · change IsUnit (Polynomial.aeval xQ (1 : S[X]))
      rw [map_one]; exact isUnit_one
  let toQ : P.Ring →ₐ[S] Qring := P.lift xQ hxQ
  let fromQ : Qring →ₐ[S] P.Ring :=
    Ideal.Quotient.liftₐ (Ideal.span ({Polynomial.X ^ 2 - Polynomial.C v} : Set S[X]))
      (Polynomial.aeval P.X)
      (by
        intro p hp
        rw [Ideal.mem_span_singleton] at hp
        rcases hp with ⟨q, rfl⟩
        change Polynomial.aeval P.X ((Polynomial.X ^ 2 - Polynomial.C v) * q) = 0
        rw [map_mul, P.hasMap_X.1, zero_mul])
  let eqv : P.Ring ≃ₐ[S] Qring := AlgEquiv.ofAlgHom toQ fromQ
    (by
      apply AlgHom.ext; intro z
      rcases Ideal.Quotient.mk_surjective z with ⟨p, rfl⟩
      have hcomp : (toQ.comp fromQ).comp
          (Ideal.Quotient.mkₐ S (Ideal.span ({Polynomial.X ^ 2 - Polynomial.C v} : Set S[X]))) =
          Ideal.Quotient.mkₐ S (Ideal.span ({Polynomial.X ^ 2 - Polynomial.C v} : Set S[X])) := by
        apply Polynomial.algHom_ext
        change toQ (fromQ xQ) = xQ
        have hf : fromQ xQ = P.X := Polynomial.aeval_X P.X
        rw [hf, P.lift_X]
      exact AlgHom.congr_fun hcomp p)
    (P.hom_ext (by
      change fromQ (toQ P.X) = P.X
      rw [P.lift_X]; exact Polynomial.aeval_X P.X))
  haveI : Algebra.IsStandardEtale S Qring := Algebra.IsStandardEtale.of_equiv eqv
  exact inferInstance
private lemma et_bas {S : Type u} [CommRing S] [Algebra R S] (Q : IQ R) (v : S) (h2v : IsUnit (2 * v)) {k : ℕ} (c : Fin k → S) (y : Fin k → Q.Mod)
    (hgen_sq : (∑ i : Fin k, c i ⊗ₜ[R] inlMod (y i)) ^ 2 = algebraMap S (S ⊗[R] QA Q) v)
    (coord : Q.Mod →ₗ[R] S)
    (hcoord_mul : ∀ a₁ a₂ : Q.Mod, coord a₁ * coord a₂ * v = algebraMap R S (Q.B a₁ a₂))
    (hsum1 : ∑ i : Fin k, c i * coord (y i) = 1)
    (hspan_z : ∀ a : Q.Mod, coord a • (∑ i : Fin k, c i ⊗ₜ[R] inlMod (y i)) = (1 : S) ⊗ₜ[R] inlMod a) :
    Algebra.Etale S (S ⊗[R] QA Q) := by
  let gen : S ⊗[R] QA Q := ∑ i : Fin k, c i ⊗ₜ[R] inlMod (y i)
  let JQ : Ideal S[X] := Ideal.span ({Polynomial.X ^ 2 - Polynomial.C v} : Set S[X])
  let Qring := S[X] ⧸ JQ
  haveI : Algebra.Etale S Qring := et_fr v h2v
  let fromQ : Qring →ₐ[S] (S ⊗[R] QA Q) :=
    Ideal.Quotient.liftₐ JQ (Polynomial.aeval gen) (fun p hp => by
      rcases Ideal.mem_span_singleton.mp hp with ⟨q, rfl⟩
      change Polynomial.aeval gen ((Polynomial.X ^ 2 - Polynomial.C v) * q) = 0
      rw [map_mul, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hgen_sq, sub_self, zero_mul])
  let sToQ : S →+* Qring := (Ideal.Quotient.mk JQ).comp Polynomial.C
  let xQ : Qring := Ideal.Quotient.mk JQ Polynomial.X
  have hxQ_sq : xQ * xQ = sToQ v := by
    rw [← sq]; exact Ideal.Quotient.eq.mpr (Ideal.subset_span rfl)
  have hscQ : ∀ r : R, sToQ (algebraMap R S r) = algebraMap R Qring r := fun r =>
    (IsScalarTower.algebraMap_apply R S Qring r).symm
  let qaHom : QA Q →+* Qring := by
    letI : Module R Qring := (algebraMap R Qring).toAlgebra.toModule
    refine liftHom (algebraMap R Qring)
      { toFun := fun a => sToQ (coord a) * xQ
        map_add' := fun a₁ a₂ => by rw [map_add, map_add, add_mul]
        map_smul' := fun r a => by
          change sToQ (coord (r • a)) * xQ = algebraMap R Qring r * (sToQ (coord a) * xQ)
          rw [coord.map_smul, Algebra.smul_def r (coord a), map_mul, hscQ r, mul_assoc] }
      (fun a₁ a₂ => by
        calc (sToQ (coord a₁) * xQ) * (sToQ (coord a₂) * xQ)
            = sToQ (coord a₁ * coord a₂) * (xQ * xQ) := by rw [map_mul]; ring
          _ = sToQ (coord a₁ * coord a₂ * v) := by rw [hxQ_sq, ← map_mul]
          _ = algebraMap R Qring (Q.B a₁ a₂) := by rw [hcoord_mul, hscQ])
  let qaToQ : QA Q →ₐ[R] Qring :=
    { toRingHom := qaHom
      commutes' := fun r => by
        have h0 : sToQ (coord 0) * xQ = 0 := by rw [map_zero, map_zero]; exact zero_mul xQ
        exact (congr_arg (algebraMap R Qring r + ·) h0).trans (add_zero _) }
  let toQ : (S ⊗[R] QA Q) →ₐ[S] Qring := Algebra.TensorProduct.lift (Algebra.ofId S Qring) qaToQ
      (fun s q => Commute.all ((Algebra.ofId S Qring) s) (qaToQ q))
  have hqa : ∀ a : Q.Mod, qaToQ (inlMod a) = sToQ (coord a) * xQ := fun a => by
    change algebraMap R Qring 0 + sToQ (coord a) * xQ = _; rw [map_zero, zero_add]
  have hto_from : toQ.comp fromQ = AlgHom.id S Qring := by
    apply AlgHom.ext; intro z
    rcases Ideal.Quotient.mk_surjective z with ⟨p, rfl⟩
    refine AlgHom.congr_fun (Polynomial.algHom_ext (?_ : toQ (fromQ xQ) = xQ) : (toQ.comp fromQ).comp (Ideal.Quotient.mkₐ S JQ) = Ideal.Quotient.mkₐ S JQ) p
    have hf : fromQ xQ = gen := Polynomial.aeval_X gen
    have hto_t : ∀ (s : S) (a : Q.Mod), toQ (s ⊗ₜ[R] inlMod a) = sToQ (s * coord a) * xQ :=
      fun s a => by change sToQ s * qaToQ (inlMod a) = _; rw [hqa a, ← mul_assoc, ← map_mul]
    rw [hf, map_sum]
    refine (Finset.sum_congr rfl fun i _ => hto_t (c i) (y i)).trans ?_
    rw [← Finset.sum_mul, ← map_sum, hsum1, map_one]; exact one_mul xQ
  have hfrom_to : fromQ.comp toQ = AlgHom.id S (S ⊗[R] QA Q) := by
    apply Algebra.TensorProduct.ext
    · ext s
    · apply AlgHom.ext; intro z
      rw [eqalad z, map_add, map_add]
      refine congr_arg₂ (· + ·) (by simp only [AlgHom.comp_apply, AlgHom.commutes]) ?_
      change fromQ (toQ ((1 : S) ⊗ₜ[R] inlMod z.2)) = (1 : S) ⊗ₜ[R] inlMod z.2
      have ht : toQ ((1 : S) ⊗ₜ[R] inlMod z.2) = sToQ (coord z.2) * xQ :=
        (congr_arg (· * qaToQ (inlMod z.2)) (map_one sToQ)).trans ((one_mul _).trans (hqa z.2))
      have hfx : fromQ xQ = gen := Polynomial.aeval_X gen
      have hfc : fromQ (sToQ (coord z.2)) = algebraMap S (S ⊗[R] QA Q) (coord z.2) := fromQ.commutes (coord z.2)
      exact (congr_arg fromQ ht).trans ((map_mul fromQ _ _).trans
        ((congr_arg₂ (· * ·) hfc hfx).trans ((Algebra.smul_def (coord z.2) gen).symm.trans (hspan_z z.2))))
  exact Algebra.Etale.of_equiv (AlgEquiv.ofAlgHom fromQ toQ hfrom_to hto_from)
lemma etale (Q : IQ R) (h2 : IsUnit (2 : R)) : Algebra.Etale R (QA Q) := by
  rcases Q.unimod with ⟨k, x, y, hxy⟩
  let b : Fin k → R := fun i => Q.B (x i) (y i)
  have hspan : Ideal.span (Set.range b) = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← hxy]
    exact Ideal.sum_mem _ fun i _ => Ideal.subset_span ⟨i, rfl⟩
  let S : Type u := ∀ i : Fin k, Localization.Away (b i)
  haveI : Module.FaithfullyFlat R S := ff_piAw b hspan
  suffices hEt : Algebra.Etale S (S ⊗[R] QA Q) from Algebra.Etale.of_etale_tensorProduct_of_faithfullyFlat S
  let loc : ∀ i : Fin k, R →+* Localization.Away (b i) := fun i =>
    algebraMap R (Localization.Away (b i))
  let binv : ∀ i : Fin k, Localization.Away (b i) := fun i =>
    ↑(IsLocalization.Away.algebraMap_isUnit (b i) (S := Localization.Away (b i))).unit⁻¹
  have hbinv : ∀ i : Fin k, loc i (b i) * binv i = 1 := fun i =>
    (IsLocalization.Away.algebraMap_isUnit (b i) (S := Localization.Away (b i))).mul_val_inv
  let v : S := fun i => loc i (Q.B (y i) (y i))
  have hv_unit : IsUnit v := by
    refine IsUnit.of_mul_eq_one (fun i => loc i (Q.B (x i) (x i)) * (binv i) ^ 2) (funext fun i => ?_)
    have hcomm : Q.B (x i) (x i) * Q.B (y i) (y i) = (b i) ^ 2 := by
      dsimp only [b]; rw [sq, Q.B_mul_comm (x i) (y i) (x i) (y i)]
    calc loc i (Q.B (y i) (y i)) * (loc i (Q.B (x i) (x i)) * binv i ^ 2)
        = loc i (Q.B (x i) (x i) * Q.B (y i) (y i)) * binv i ^ 2 := by rw [map_mul]; ring
      _ = (loc i (b i) * binv i) ^ 2 := by rw [hcomm, map_pow]; ring
      _ = 1 := by rw [hbinv i, one_pow]
  have h2S : IsUnit (2 : S) := by simpa only [map_ofNat] using h2.map (algebraMap R S)
  let idem : Fin k → S := fun i j => if j = i then 1 else 0
  have hidem_mul : ∀ i₁ i₂ : Fin k, idem i₁ * idem i₂ = if i₁ = i₂ then idem i₁ else 0 := by
    intro i₁ i₂; ext j
    change (if j = i₁ then (1 : Localization.Away (b j)) else 0) * (if j = i₂ then 1 else 0) = _
    by_cases h12 : i₁ = i₂
    · subst h12; rw [if_pos rfl]; by_cases h1 : j = i₁ <;> simp [idem, h1]
    · rw [if_neg h12]
      by_cases h1 : j = i₁
      · rw [if_pos h1, if_neg (show j ≠ i₂ from fun h => h12 (h1.symm.trans h)), mul_zero]; rfl
      · rw [if_neg h1, zero_mul]; rfl
  have hidem_sum : ∀ s : S, ∑ i : Fin k, s * idem i = s := fun s => by
    ext j; rw [Finset.sum_apply]
    have ht : ∀ i : Fin k, (s * idem i) j = if j = i then s j else 0 := fun i => by
      change s j * (if j = i then 1 else 0) = _; split_ifs <;> simp
    simp only [ht, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hgen_sq : (∑ i : Fin k, idem i ⊗ₜ[R] inlMod (y i)) ^ 2 =
      algebraMap S (S ⊗[R] QA Q) v := by
    simp only [sq, Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, inmu, hidem_mul]
    have hdiag : ∑ i : Fin k, ∑ j : Fin k,
        (if j = i then idem j else (0 : S)) ⊗ₜ[R] algebraMap R (QA Q) (Q.B (y j) (y i)) =
        ∑ i : Fin k, (idem i * v) ⊗ₜ[R] (1 : QA Q) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · rw [if_pos rfl]
        have h1 : idem i ⊗ₜ[R] algebraMap R (QA Q) (Q.B (y i) (y i)) =
            (Q.B (y i) (y i) • idem i) ⊗ₜ[R] (1 : QA Q) := by
          rw [TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
        rw [h1]; congr 1; ext j
        rw [Pi.smul_apply, Pi.mul_apply, Algebra.smul_def]
        change loc j (Q.B (y i) (y i)) * idem i j = idem i j * loc j (Q.B (y j) (y j))
        by_cases hji : j = i
        · subst hji; simp [mul_comm]
        · simp [idem, hji]
      · intro j _ hji; rw [if_neg hji, TensorProduct.zero_tmul]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hdiag, ← TensorProduct.sum_tmul,
      show ∑ i : Fin k, idem i * v = v by simpa only [mul_comm _ v] using hidem_sum v]; rfl
  let coord : Q.Mod →ₗ[R] S :=
    { toFun := fun a i => binv i * loc i (Q.B (x i) a)
      map_add' := fun a₁ a₂ => funext fun i => by
        change binv i * loc i (Q.B (x i) (a₁ + a₂)) = binv i * loc i (Q.B (x i) a₁) + binv i * loc i (Q.B (x i) a₂)
        rw [map_add, map_add, mul_add]
      map_smul' := fun r a => funext fun i => by
        have hR : (r • (fun j => binv j * loc j (Q.B (x j) a))) i =
            loc i r * (binv i * loc i (Q.B (x i) a)) := Algebra.smul_def r _
        dsimp only [RingHom.id_apply]; rw [hR, map_smul, smul_eq_mul, map_mul]; ring }
  have hcoord_mul : ∀ a₁ a₂ : Q.Mod, coord a₁ * coord a₂ * v = algebraMap R S (Q.B a₁ a₂) := by
    intro a₁ a₂; ext i
    change (binv i * loc i (Q.B (x i) a₁)) * (binv i * loc i (Q.B (x i) a₂)) * loc i (Q.B (y i) (y i)) = loc i (Q.B a₁ a₂)
    have h1 := Q.B_mul_comm (x i) a₁ (y i) (y i)
    have h2 : Q.B (x i) a₂ * Q.B a₁ (y i) = Q.B (x i) (y i) * Q.B a₂ a₁ := by
      rw [Q.symm a₁ (y i)]; exact Q.B_mul_comm (x i) a₂ (y i) a₁
    calc (binv i * loc i (Q.B (x i) a₁)) * (binv i * loc i (Q.B (x i) a₂)) *
          loc i (Q.B (y i) (y i))
        = binv i ^ 2 * loc i (Q.B (x i) a₂) * loc i (Q.B (x i) a₁ * Q.B (y i) (y i)) := by
            rw [map_mul]; ring
      _ = binv i ^ 2 * loc i (b i) * loc i (Q.B (x i) a₂ * Q.B a₁ (y i)) := by
            rw [h1, map_mul, map_mul]; ring
      _ = (loc i (b i) * binv i) ^ 2 * loc i (Q.B a₁ a₂) := by
            rw [h2, Q.symm a₂ a₁, map_mul]; ring
      _ = loc i (Q.B a₁ a₂) := by rw [hbinv i, one_pow, one_mul]
  have hsum1 : ∑ i : Fin k, idem i * coord (y i) = 1 := funext fun j => by
    rw [Finset.sum_apply, Pi.one_apply]
    have hpt : ∀ i : Fin k, (idem i * coord (y i)) j =
        (if j = i then (1 : Localization.Away (b j)) else 0) *
          (binv j * loc j (Q.B (x j) (y i))) := fun _ => rfl
    simp only [hpt, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact (mul_comm _ _).trans (hbinv j)
  refine et_bas Q v (h2S.mul hv_unit) idem y hgen_sq coord hcoord_mul hsum1 (fun a => ?_)
  rw [Finset.smul_sum]
  have hterm : ∀ i : Fin k, coord a • (idem i ⊗ₜ[R] inlMod (y i)) =
      (idem i * binv) ⊗ₜ[R] inlMod (b i • a) := fun i => by
    rw [TensorProduct.smul_tmul', smul_eq_mul]
    have hci : coord a * idem i = Q.B (x i) a • (idem i * binv) := by
      ext j; rw [Pi.mul_apply, Pi.smul_apply, Pi.mul_apply, Algebra.smul_def]
      by_cases hji : j = i
      · subst hji; dsimp only [coord, idem, loc, LinearMap.coe_mk, AddHom.coe_mk]; rw [if_pos rfl]; ring
      · simp [idem, hji]
    have hrk : Q.B (x i) a • y i = b i • a := Q.rank1 (x i) a (y i)
    have hsm : Q.B (x i) a • inlMod (y i) = inlMod (Q.B (x i) a • y i) := by rw [ins1]; rfl
    rw [hci, TensorProduct.smul_tmul, hsm, hrk]
  have hterm' : ∀ i : Fin k, (idem i * binv) ⊗ₜ[R] inlMod (b i • a) =
      idem i ⊗ₜ[R] inlMod a := fun i => by
    have hsm : inlMod (b i • a) = b i • inlMod a := by rw [ins1]; rfl
    rw [hsm, ← TensorProduct.smul_tmul]
    congr 1; ext j; rw [Pi.smul_apply, Pi.mul_apply, Algebra.smul_def]
    by_cases hji : j = i
    · subst hji; simp only [idem, ↓reduceIte, one_mul]; exact hbinv j
    · simp [idem, hji]
  simp only [hterm, hterm', ← TensorProduct.sum_tmul,
    show ∑ i : Fin k, idem i = 1 by simpa only [one_mul] using hidem_sum 1]
end QA
lemma sp1_top {D : Type u} [CommRing D] (h2 : IsUnit (2 : D)) {δ y z : D} (hrel : 1 - δ ^ 2 = y * z) :
    Ideal.span ({1 + δ, y} : Set D) = ⊤ ↔ ∃ t : D, 1 - δ = y * t := by
  constructor
  · intro htop
    have h1 : (1 : D) ∈ Ideal.span ({1 + δ, y} : Set D) := htop ▸ Submodule.mem_top
    rw [Ideal.mem_span_pair] at h1
    rcases h1 with ⟨c₁, c₂, hc⟩
    refine ⟨c₁ * z + c₂ * (1 - δ), ?_⟩
    calc 1 - δ = (c₁ * (1 + δ) + c₂ * y) * (1 - δ) := by rw [hc, one_mul]
      _ = c₁ * (1 - δ ^ 2) + c₂ * (1 - δ) * y := by ring
      _ = y * (c₁ * z + c₂ * (1 - δ)) := by rw [hrel]; ring
  · rintro ⟨t, ht⟩
    refine Ideal.eq_top_of_isUnit_mem _ ?_ h2
    rw [Ideal.mem_span_pair]
    exact ⟨1, t, by linear_combination -ht⟩
lemma rgsubo {A D : Type u} [CommRing A] [CommRing D] (ψ : A →+* D) (α₁ α₂ : A) :
    Set.range (Spec.map (CommRingCat.ofHom ψ)).base ⊆ ((PrimeSpectrum.basicOpen α₁ ⊔ PrimeSpectrum.basicOpen α₂ : (Spec (CommRingCat.of A)).Opens) : Set (Spec (CommRingCat.of A))) ↔
    Ideal.span ({ψ α₁, ψ α₂} : Set D) = ⊤ := by
  constructor
  · intro hsub
    by_contra hne
    rcases Ideal.exists_le_maximal _ hne with ⟨M, hMmax, hle⟩
    let P : PrimeSpectrum D := ⟨M, hMmax.isPrime⟩
    have hmem := hsub ⟨P, rfl⟩
    change PrimeSpectrum.comap ψ P ∈ (PrimeSpectrum.basicOpen α₁ : Set (PrimeSpectrum A)) ∪
      (PrimeSpectrum.basicOpen α₂ : Set (PrimeSpectrum A)) at hmem
    rcases hmem with h1 | h2
    · exact h1 (hle (Ideal.subset_span (Set.mem_insert _ _)))
    · exact h2 (hle (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  · rintro htop _ ⟨P, rfl⟩
    change PrimeSpectrum.comap ψ P ∈ (PrimeSpectrum.basicOpen α₁ : Set (PrimeSpectrum A)) ∪
      (PrimeSpectrum.basicOpen α₂ : Set (PrimeSpectrum A))
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have h1 : ψ α₁ ∈ P.asIdeal := Classical.not_not.mp hnot.1
    have h2 : ψ α₂ ∈ P.asIdeal := Classical.not_not.mp hnot.2
    have hle : Ideal.span ({ψ α₁, ψ α₂} : Set D) ≤ P.asIdeal :=
      Ideal.span_le.mpr (by rintro _ (rfl | rfl); exacts [h1, h2])
    exact P.isPrime.ne_top (top_unique (by rwa [← htop]))
lemma afathf {R D : Type u} [CommRing R] [CommRing D] (h2 : IsUnit (2 : R)) (d : FD R) (h : R →+* D) (b : D) :
    (∀ ψ₁ ψ₂ : QA d.Q →+* D, (ψ₁.comp (algebraMap R (QA d.Q)) = h ∧
        Ideal.span ({ψ₁ (1, d.m), ψ₁ (d.Q.B d.s d.s, 0)} : Set D) = ⊤ ∧
        ψ₁ (QA.inlMod d.s) = b) →
      (ψ₂.comp (algebraMap R (QA d.Q)) = h ∧
        Ideal.span ({ψ₂ (1, d.m), ψ₂ (d.Q.B d.s d.s, 0)} : Set D) = ⊤ ∧
        ψ₂ (QA.inlMod d.s) = b) → ψ₁ = ψ₂) ∧
    ((∃ ψ : QA d.Q →+* D, ψ.comp (algebraMap R (QA d.Q)) = h ∧
      Ideal.span ({ψ (1, d.m), ψ (d.Q.B d.s d.s, 0)} : Set D) = ⊤ ∧
      ψ (QA.inlMod d.s) = b) ↔
    (AF.map h ⟦d⟧ = ⟦atDat D b⟧)) := by
  letI : Algebra R D := h.toAlgebra
  have h2D : IsUnit (2 : D) := by simpa only [map_ofNat] using h2.map h
  let pkg := d.Q.bcPkg h
  let y₀ : R := d.Q.B d.s d.s
  rcases d.hm with ⟨z₀, hz₀⟩
  have hexIso : ∀ (ψ : QA d.Q →+* D), ψ.comp (algebraMap R (QA d.Q)) = h →
      Ideal.span ({ψ (1, d.m), ψ (y₀, 0)} : Set D) = ⊤ →
      ψ (QA.inlMod d.s) = b →
      ∃ α : FIso (atDat D b) (d.baseChange h), ∀ a : d.Q.Mod, pkg.1.B (α.e ((fQEq D (1 : Dˣ)).symm 1))
            (pkg.2.symm ((1 : D) ⊗ₜ[R] a)) = ψ (QA.inlMod a) :=
    fun ψ hcomp hspan hbs => by
    let k : ℕ := Classical.choose d.Q.unimod
    let x : Fin k → d.Q.Mod := Classical.choose (Classical.choose_spec d.Q.unimod)
    let y : Fin k → d.Q.Mod :=
      Classical.choose (Classical.choose_spec (Classical.choose_spec d.Q.unimod))
    have hxy : ∑ i, d.Q.B (x i) (y i) = 1 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec d.Q.unimod))
    have hψR : ∀ r : R, ψ (algebraMap R (QA d.Q) r) = h r :=
      fun r => RingHom.congr_fun hcomp r
    have hψmul : ∀ a₁ a₂ : d.Q.Mod, ψ (QA.inlMod a₁) * ψ (QA.inlMod a₂) =
        h (d.Q.B a₁ a₂) := fun a₁ a₂ => by
      rw [← map_mul, QA.inmu, hψR]
    let u : D ⊗[R] d.Q.Mod := ∑ i : Fin k, ψ (QA.inlMod (x i)) ⊗ₜ[R] y i
    have hBu : ∀ a : d.Q.Mod, bcBil h d.Q.B u ((1 : D) ⊗ₜ[R] a) =
        ψ (QA.inlMod a) := fun a => by
      simp only [u, map_sum, LinearMap.sum_apply, bcBil_t, mul_one]
      have hlin : ∀ i : Fin k, ψ (QA.inlMod (x i)) * h (d.Q.B (y i) a) =
          ψ (QA.inlMod (d.Q.B (y i) a • x i)) := fun i => by
        rw [QA.ins1, map_mul, hψR, mul_comm]
      simp only [hlin, ← map_sum]
      have hsum : ∑ i : Fin k, QA.inlMod (d.Q.B (y i) a • x i) =
          QA.inlMod (∑ i : Fin k, d.Q.B (y i) a • x i) := by
        let f : d.Q.Mod →+ QA d.Q :=
          { toFun := QA.inlMod, map_zero' := rfl, map_add' := QA.inad }
        exact (map_sum f _ _).symm
      have hyx : ∑ i, d.Q.B (y i) (x i) = 1 := by simpa only [d.Q.symm (y _)] using hxy
      rw [hsum, d.Q.expand hyx a]
    have hBuu : bcBil h d.Q.B u u = 1 := by
      conv_lhs => arg 2; dsimp only [u]
      simp only [map_sum]
      have hterm : ∀ i : Fin k, bcBil h d.Q.B u
          (ψ (QA.inlMod (x i)) ⊗ₜ[R] y i) =
          ψ (QA.inlMod (x i)) * ψ (QA.inlMod (y i)) := fun i => by
        have hsm : ψ (QA.inlMod (x i)) ⊗ₜ[R] y i =
            ψ (QA.inlMod (x i)) • ((1 : D) ⊗ₜ[R] y i) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hsm, map_smul, smul_eq_mul, hBu]
      simp only [hterm, hψmul, ← map_sum, hxy, map_one]
    let eA := fQEq D (1 : Dˣ)
    let uP : pkg.1.Mod := pkg.2.symm u
    let toM : (fQ D (1 : Dˣ)).Mod →ₗ[D] pkg.1.Mod :=
      { toFun := fun c => (eA c) • uP
        map_add' := fun c₁ c₂ => by rw [eA.map_add, add_smul]
        map_smul' := fun s c => by rw [eA.map_smul, RingHom.id_apply, smul_eq_mul, mul_smul] }
    let fromM : pkg.1.Mod →ₗ[D] (fQ D (1 : Dˣ)).Mod :=
      { toFun := fun w => eA.symm (pkg.1.B uP w)
        map_add' := fun w₁ w₂ => by rw [map_add, eA.symm.map_add]
        map_smul' := fun s w => by rw [map_smul]; exact eA.symm.map_smul s (pkg.1.B uP w) }
    have hB_pkg : ∀ w₁ w₂, pkg.1.B w₁ w₂ = bcBil h d.Q.B (pkg.2 w₁) (pkg.2 w₂) :=
      fun _ _ => rfl
    have hBuu_pkg : pkg.1.B uP uP = 1 := by
      change bcBil h d.Q.B (pkg.2 uP) (pkg.2 uP) = 1
      rw [pkg.2.apply_symm_apply, hBuu]
    have hleft : Function.LeftInverse fromM toM := fun c => by
      change eA.symm (pkg.1.B uP (eA c • uP)) = c
      rw [map_smul, hBuu_pkg, smul_eq_mul, mul_one]; exact eA.symm_apply_apply c
    have hright : Function.RightInverse fromM toM := fun w => by
      change eA (eA.symm (pkg.1.B uP w)) • uP = w
      rw [show eA (eA.symm (pkg.1.B uP w)) = pkg.1.B uP w from eA.apply_symm_apply _, pkg.1.rank1 uP w uP, hBuu_pkg, one_smul]
    refine ⟨{ e := { toLinearMap := toM, invFun := fromM, left_inv := hleft, right_inv := hright }
              map_B := fun c₁ c₂ => ?_
              map_s := ?_
              map_m := ?_ }, fun a => by
      change bcBil h d.Q.B (pkg.2 (eA (eA.symm 1) • uP))
        (pkg.2 (pkg.2.symm ((1 : D) ⊗ₜ[R] a))) = ψ (QA.inlMod a)
      rw [show eA (eA.symm 1) = 1 from eA.apply_symm_apply 1, one_smul, pkg.2.apply_symm_apply, pkg.2.apply_symm_apply, hBu a]⟩
    · change pkg.1.B (eA c₁ • uP) (eA c₂ • uP) = (fQ D (1 : Dˣ)).B c₁ c₂
      have hfB : (fQ D (1 : Dˣ)).B c₁ c₂ = eA c₁ * eA c₂ := by
        exact (fQB D (1 : Dˣ) c₁ c₂).trans (by rw [Units.val_one, one_mul])
      rw [(pkg.1.B (eA c₁ • uP)).map_smul, pkg.1.B.map_smul, LinearMap.smul_apply,
        hBuu_pkg, hfB, smul_eq_mul, smul_eq_mul]; ring
    · have hBus : pkg.1.B uP (pkg.2.symm ((1 : D) ⊗ₜ[R] d.s)) = b := by
        change bcBil h d.Q.B (pkg.2 uP) (pkg.2 (pkg.2.symm ((1 : D) ⊗ₜ[R] d.s))) = b
        rw [pkg.2.apply_symm_apply, pkg.2.apply_symm_apply, hBu d.s, hbs]
      have hrk := pkg.1.rank1 uP (pkg.2.symm ((1 : D) ⊗ₜ[R] d.s)) uP
      rw [hBus, hBuu_pkg, one_smul] at hrk
      change eA (eA.symm b) • uP = pkg.2.symm ((1 : D) ⊗ₜ[R] d.s)
      rw [show eA (eA.symm b) = b from eA.apply_symm_apply b]; exact hrk
    ·
      let δ : D := ψ (QA.inlMod d.m)
      have hψ1 : ψ (1, d.m) = 1 + δ := by
        rw [QA.eqalad (1, d.m), map_add, hψR, map_one]
      have hψ2 : ψ (y₀, 0) = h y₀ := by
        rw [← QA.algebraMap_apply, hψR]
      rw [hψ1, hψ2] at hspan
      have hrel : 1 - δ ^ 2 = h y₀ * h z₀ := by
        rw [sq, hψmul d.m d.m, ← map_one h, ← map_sub, hz₀, map_mul]
      rcases (sp1_top h2D hrel).mp hspan with ⟨t, ht⟩
      refine ⟨t • pkg.2.symm u, ?_⟩
      change eA (eA.symm 1) • pkg.2.symm u - pkg.2.symm ((1 : D) ⊗ₜ[R] d.m) = pkg.1.B (pkg.2.symm ((1 : D) ⊗ₜ[R] d.s)) (pkg.2.symm ((1 : D) ⊗ₜ[R] d.s)) • (t • pkg.2.symm u)
      have hBum : pkg.1.B uP (pkg.2.symm ((1 : D) ⊗ₜ[R] d.m)) = δ := by
        change bcBil h d.Q.B (pkg.2 uP) (pkg.2 (pkg.2.symm ((1 : D) ⊗ₜ[R] d.m))) = δ
        rw [pkg.2.apply_symm_apply, pkg.2.apply_symm_apply, hBu d.m]
      have hrk := pkg.1.rank1 uP (pkg.2.symm ((1 : D) ⊗ₜ[R] d.m)) uP
      rw [hBum, hBuu_pkg, one_smul] at hrk
      change eA (eA.symm 1) • uP - pkg.2.symm ((1 : D) ⊗ₜ[R] d.m) = (d.baseChange h).Q.B (d.baseChange h).s (d.baseChange h).s • (t • uP)
      rw [show eA (eA.symm 1) = 1 from eA.apply_symm_apply 1, ← hrk, ← sub_smul, ht, d.bc_Bs h, mul_smul]
  have huniq : ∀ ψ₁ ψ₂ : QA d.Q →+* D, (ψ₁.comp (algebraMap R (QA d.Q)) = h ∧
        Ideal.span ({ψ₁ (1, d.m), ψ₁ (y₀, 0)} : Set D) = ⊤ ∧
        ψ₁ (QA.inlMod d.s) = b) →
      (ψ₂.comp (algebraMap R (QA d.Q)) = h ∧
        Ideal.span ({ψ₂ (1, d.m), ψ₂ (y₀, 0)} : Set D) = ⊤ ∧
        ψ₂ (QA.inlMod d.s) = b) → ψ₁ = ψ₂ := by
    rintro ψ₁ ψ₂ ⟨hc₁, hs₁, hb₁⟩ ⟨hc₂, hs₂, hb₂⟩
    rcases hexIso ψ₁ hc₁ hs₁ hb₁ with ⟨α₁, hα₁⟩
    rcases hexIso ψ₂ hc₂ hs₂ hb₂ with ⟨α₂, hα₂⟩
    have hα : α₁ = α₂ := FIso.eq_of_isUnit_two h2D α₁ α₂
    refine QA.hom_ext (hc₁.trans hc₂.symm) fun a => ?_
    rw [← hα₁ a, ← hα₂ a, hα]
  refine ⟨huniq, ⟨?_, ?_⟩⟩
  · rintro ⟨ψ, hc, hs, hb⟩
    rcases hexIso ψ hc hs hb with ⟨α, _⟩
    exact Quotient.sound ⟨α.symm⟩
  · intro heq
    rcases Quotient.exact heq.symm with ⟨α⟩
    let eA := fQEq D (1 : Dˣ)
    let u₀ : pkg.1.Mod := α.e (eA.symm 1)
    have hu₀_norm : pkg.1.B u₀ u₀ = 1 := by
      have hm := α.map_B (eA.symm 1) (eA.symm 1)
      change pkg.1.B u₀ u₀ = (fQ D (1 : Dˣ)).B (eA.symm 1) (eA.symm 1) at hm
      rw [hm, fQB, show eA (eA.symm 1) = 1 from eA.apply_symm_apply 1]; simp
    let lam : d.Q.Mod →ₗ[R] D :=
      { toFun := fun a => pkg.1.B u₀ (pkg.2.symm ((1 : D) ⊗ₜ[R] a))
        map_add' := fun a₁ a₂ => by rw [TensorProduct.tmul_add, map_add, map_add]
        map_smul' := fun r a => by
          change pkg.1.B u₀ (pkg.2.symm ((1 : D) ⊗ₜ[R] (r • a))) = h r * pkg.1.B u₀ (pkg.2.symm ((1 : D) ⊗ₜ[R] a))
          have hsm : ((1 : D) ⊗ₜ[R] (r • a)) = h r • ((1 : D) ⊗ₜ[R] a) := by
            rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
              smul_eq_mul]; rfl
          rw [hsm, map_smul, map_smul, smul_eq_mul] }
    have hlam : ∀ a₁ a₂ : d.Q.Mod, lam a₁ * lam a₂ = h (d.Q.B a₁ a₂) := fun a₁ a₂ => by
      dsimp only [lam, LinearMap.coe_mk, AddHom.coe_mk]
      rw [pkg.1.B_mul_comm u₀ _ u₀ _, hu₀_norm, one_mul]
      change bcBil h d.Q.B (pkg.2 (pkg.2.symm _)) (pkg.2 (pkg.2.symm _)) = _
      rw [pkg.2.apply_symm_apply, pkg.2.apply_symm_apply, bcBil_t, one_mul, one_mul]
    let ψ : QA d.Q →+* D := QA.liftHom h lam hlam
    have hcomp : ψ.comp (algebraMap R (QA d.Q)) = h := QA.lico h lam hlam
    have hbs : ψ (QA.inlMod d.s) = b := by
      rw [QA.liin]
      change pkg.1.B u₀ (d.baseChange h).s = b
      rw [← α.map_s]; refine (α.map_B (eA.symm 1) (atDat D b).s).trans ?_
      change (fQ D (1 : Dˣ)).B (eA.symm 1) (eA.symm b) = b
      rw [fQB, show eA (eA.symm 1) = 1 from eA.apply_symm_apply 1,
        show eA (eA.symm b) = b from eA.apply_symm_apply b]; simp
    have hspan : Ideal.span ({ψ (1, d.m), ψ (y₀, 0)} : Set D) = ⊤ := by
      have h1 : ψ (1, d.m) = 1 + lam d.m := by
        change h 1 + lam d.m = _; rw [map_one]
      have h2 : ψ (y₀, 0) = h y₀ := by
        change h y₀ + lam 0 = _; rw [map_zero, add_zero]
      rw [h1, h2]
      have hrel : 1 - (lam d.m) ^ 2 = h y₀ * h z₀ := by
        rw [sq, hlam d.m d.m, ← map_one h, ← map_sub, hz₀, map_mul]
      rw [sp1_top h2D hrel]
      rcases α.map_m with ⟨w, hw⟩
      refine ⟨pkg.1.B u₀ w, ?_⟩
      have hB := congr_arg (pkg.1.B u₀) hw
      change pkg.1.B u₀ (u₀ - pkg.2.symm ((1 : D) ⊗ₜ[R] d.m)) = pkg.1.B u₀ ((d.baseChange h).Q.B (d.baseChange h).s (d.baseChange h).s • w) at hB
      have hys : (d.baseChange h).Q.B (d.baseChange h).s (d.baseChange h).s = h y₀ := by
        exact d.bc_Bs h
      rw [map_sub, hu₀_norm, hys] at hB
      exact hB.trans (((pkg.1.B u₀).map_smul (h y₀) w).trans (smul_eq_mul _ _))
    exact ⟨ψ, hcomp, hspan, hbs⟩
lemma afatho {R D : Type u} [CommRing R] [CommRing D] (h2 : IsUnit (2 : R)) (d : FD R) (h : R →+* D) (b : D) :
    (∃! ψ : QA d.Q →+* D, ψ.comp (algebraMap R (QA d.Q)) = h ∧
      Ideal.span ({ψ (1, d.m), ψ (d.Q.B d.s d.s, 0)} : Set D) = ⊤ ∧
      ψ (QA.inlMod d.s) = b) ↔
    (AF.map h ⟦d⟧ = ⟦atDat D b⟧) := by
  rcases afathf h2 d h b with ⟨hu, hiff⟩
  exact ⟨fun ⟨ψ, hp, _⟩ => hiff.mp ⟨ψ, hp⟩,
    fun heq => let ⟨ψ, hp⟩ := hiff.mpr heq; ⟨ψ, hp, fun ψ' h' => hu ψ' ψ h' hp⟩⟩
noncomputable def te {R : Type u} [CommRing R] (Q₁ Q₂ : IQ R) :
    (Q₁.Mod ⊗[R] Q₂.Mod) →ₗ[R] (Q₁.Mod ⊗[R] Q₂.Mod) →ₗ[R] R :=
  TensorProduct.lift
    { toFun := fun a₁ =>
        { toFun := fun a₂ => TensorProduct.lift
            { toFun := fun b₁ => Q₁.B a₁ b₁ • Q₂.B a₂
              map_add' := fun x y => by ext b₂; simp [map_add, add_mul]
              map_smul' := fun r x => by ext b₂; simp [map_smul, mul_assoc] }
          map_add' := fun x y => TensorProduct.ext' fun b₁ b₂ => by
            change Q₁.B a₁ b₁ * Q₂.B (x + y) b₂ = Q₁.B a₁ b₁ * Q₂.B x b₂ + Q₁.B a₁ b₁ * Q₂.B y b₂
            rw [map_add, LinearMap.add_apply, mul_add]
          map_smul' := fun r x => TensorProduct.ext' fun b₁ b₂ => by
            change Q₁.B a₁ b₁ * Q₂.B (r • x) b₂ = r * (Q₁.B a₁ b₁ * Q₂.B x b₂)
            rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring }
      map_add' := fun x y => LinearMap.ext fun a₂ => TensorProduct.ext' fun b₁ b₂ => by
        change Q₁.B (x + y) b₁ * Q₂.B a₂ b₂ = Q₁.B x b₁ * Q₂.B a₂ b₂ + Q₁.B y b₁ * Q₂.B a₂ b₂
        rw [map_add, LinearMap.add_apply, add_mul]
      map_smul' := fun r x => LinearMap.ext fun a₂ => TensorProduct.ext' fun b₁ b₂ => by
        change Q₁.B (r • x) b₁ * Q₂.B a₂ b₂ = r * (Q₁.B x b₁ * Q₂.B a₂ b₂)
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_assoc] }
lemma tetm {R : Type u} [CommRing R] (Q₁ Q₂ : IQ R) (a₁ b₁ : Q₁.Mod) (a₂ b₂ : Q₂.Mod) :
    te Q₁ Q₂ (a₁ ⊗ₜ[R] a₂) (b₁ ⊗ₜ[R] b₂) = Q₁.B a₁ b₁ * Q₂.B a₂ b₂ := rfl
noncomputable def IQ.tensorPkg {R : Type u} [CommRing R] (Q₁ Q₂ : IQ R) :
    Σ Q : IQ R, Q.Mod ≃ₗ[R] (Q₁.Mod ⊗[R] Q₂.Mod) := by
  refine IQ.mkOfMod (Q₁.Mod ⊗[R] Q₂.Mod) (te Q₁ Q₂) ?_ ?_ ?_
  · intro u v
    refine TensorProduct.induction_on u (by simp)
      (fun a₁ a₂ => TensorProduct.induction_on v (by simp)
        (fun b₁ b₂ => by simp only [tetm, Q₁.symm a₁ b₁, Q₂.symm a₂ b₂])
        (fun x y hx hy => by simp [map_add, hx, hy]))
      (fun x y hx hy => by simp [map_add, hx, hy])
  · intro u v w
    refine TensorProduct.induction_on u (by simp)
      (fun a₁ a₂ => TensorProduct.induction_on v (by simp)
        (fun b₁ b₂ => TensorProduct.induction_on w (by simp)
          (fun c₁ c₂ => by
            simp only [tetm]
            calc (Q₁.B a₁ b₁ * Q₂.B a₂ b₂) • (c₁ ⊗ₜ[R] c₂)
                = (Q₁.B a₁ b₁ • c₁) ⊗ₜ[R] (Q₂.B a₂ b₂ • c₂) := by
                    rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, mul_comm]
              _ = (Q₁.B a₁ c₁ • b₁) ⊗ₜ[R] (Q₂.B a₂ c₂ • b₂) := by
                    rw [Q₁.rank1 a₁ b₁ c₁, Q₂.rank1 a₂ b₂ c₂]
              _ = (Q₁.B a₁ c₁ * Q₂.B a₂ c₂) • (b₁ ⊗ₜ[R] b₂) := by
                    rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, mul_comm])
          (fun x y hx hy => by simp [map_add, smul_add, add_smul, hx, hy]))
        (fun x y hx hy => by
          rw [(te Q₁ Q₂ (a₁ ⊗ₜ[R] a₂)).map_add x y, add_smul, smul_add, hx, hy]))
      (fun x y hx hy => by
        have h1 : te Q₁ Q₂ (x + y) v = te Q₁ Q₂ x v + te Q₁ Q₂ y v :=
          by rw [(te Q₁ Q₂).map_add]; rfl
        have h2 : te Q₁ Q₂ (x + y) w = te Q₁ Q₂ x w + te Q₁ Q₂ y w :=
          by rw [(te Q₁ Q₂).map_add]; rfl
        rw [h1, h2, add_smul, add_smul, hx, hy])
  · rcases Q₁.unimod with ⟨k₁, x₁, y₁, h₁⟩
    rcases Q₂.unimod with ⟨k₂, x₂, y₂, h₂⟩
    let eqv : Fin (k₁ * k₂) ≃ Fin k₁ × Fin k₂ := finProdFinEquiv.symm
    refine ⟨k₁ * k₂, fun i => x₁ (eqv i).1 ⊗ₜ[R] x₂ (eqv i).2,
      fun i => y₁ (eqv i).1 ⊗ₜ[R] y₂ (eqv i).2, ?_⟩
    have htm : ∀ i : Fin (k₁ * k₂), te Q₁ Q₂ (x₁ (eqv i).1 ⊗ₜ[R] x₂ (eqv i).2) (y₁ (eqv i).1 ⊗ₜ[R] y₂ (eqv i).2) =
        Q₁.B (x₁ (eqv i).1) (y₁ (eqv i).1) * Q₂.B (x₂ (eqv i).2) (y₂ (eqv i).2) := fun _ => rfl
    simp only [htm]
    rw [Fintype.sum_equiv eqv _ (fun p : Fin k₁ × Fin k₂ =>
      Q₁.B (x₁ p.1) (y₁ p.1) * Q₂.B (x₂ p.2) (y₂ p.2)) (fun _ => rfl),
      Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, h₂, mul_one, h₁]
noncomputable def diagAlg {R : Type u} [CommRing R] (d₁ d₂ : FD R) : Type u :=
  let tpkg := d₁.Q.tensorPkg d₂.Q
  QA tpkg.1 ⧸ Ideal.span
    {z : QA tpkg.1 | ∃ a₂ : d₂.Q.Mod,
      z = QA.inlMod (tpkg.2.symm (d₁.s ⊗ₜ[R] a₂)) -
        algebraMap R (QA tpkg.1) (d₂.Q.B d₂.s a₂)}
noncomputable instance diagAlg_commRing {R : Type u} [CommRing R] (d₁ d₂ : FD R) :
    CommRing (diagAlg d₁ d₂) := by
  unfold diagAlg; infer_instance
noncomputable instance diagAlg_algebra {R : Type u} [CommRing R] (d₁ d₂ : FD R) :
    Algebra R (diagAlg d₁ d₂) := by
  unfold diagAlg; infer_instance
noncomputable def di {R : Type u} [CommRing R] (d₁ d₂ : FD R) : diagAlg d₁ d₂ :=
  let tpkg := d₁.Q.tensorPkg d₂.Q
  1 + Ideal.Quotient.mk _ (QA.inlMod (tpkg.2.symm (d₁.m ⊗ₜ[R] d₂.m)))
noncomputable def di1 {R : Type u} [CommRing R] (d₁ d₂ : FD R) : diagAlg d₁ d₂ :=
  algebraMap R (diagAlg d₁ d₂) (d₂.Q.B d₂.s d₂.s)
private noncomputable def di2 {R D : Type u} [CommRing R] [CommRing D] (h : R →+* D) (Q : IQ R) :
    (letI : Module R D := h.toAlgebra.toModule
     letI : Module R (Q.bcPkg h).1.Mod := Module.compHom (Q.bcPkg h).1.Mod h
     Q.Mod →ₗ[R] (Q.bcPkg h).1.Mod) := by
  letI : Algebra R D := h.toAlgebra
  let p := Q.bcPkg h
  letI : Module R p.1.Mod := Module.compHom p.1.Mod h
  exact
    { toFun := fun a => p.2.symm ((1 : D) ⊗ₜ[R] a)
      map_add' := fun x y => by rw [TensorProduct.tmul_add, LinearEquiv.map_add]
      map_smul' := fun r x => by
        dsimp only [RingHom.id_apply]
        have h1 : ((1 : D) ⊗ₜ[R] (r • x) : D ⊗[R] Q.Mod) = h r • ((1 : D) ⊗ₜ[R] x) := by
          rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul,
            Algebra.smul_def, mul_one, mul_one]; rfl
        exact (congr_arg p.2.symm h1).trans (p.2.symm.map_smul (h r) ((1 : D) ⊗ₜ[R] x)) }
private noncomputable def di3 {R D : Type u} [CommRing R] [CommRing D] (h : R →+* D) (d₁ d₂ : FD R) (α : FIso (d₁.baseChange h) (d₂.baseChange h)) :
    (letI : Algebra R D := h.toAlgebra; (d₁.Q.Mod ⊗[R] d₂.Q.Mod) →ₗ[R] D) := by
  letI : Algebra R D := h.toAlgebra
  letI : Module R (d₁.Q.bcPkg h).1.Mod := Module.compHom _ h
  letI : Module R (d₂.Q.bcPkg h).1.Mod := Module.compHom _ h
  let g₁ : d₁.Q.Mod →ₗ[R] (D ⊗[R] d₂.Q.Mod) :=
    { toFun := fun a₁ => (d₂.Q.bcPkg h).2 (α.e (di2 h d₁.Q a₁))
      map_add' := fun x y =>
        (congr_arg (fun z => (d₂.Q.bcPkg h).2 (α.e z))
          ((di2 h d₁.Q).map_add x y)).trans
        ((congr_arg (d₂.Q.bcPkg h).2 (α.e.map_add _ _)).trans ((d₂.Q.bcPkg h).2.map_add _ _))
      map_smul' := fun r x =>
        (congr_arg (fun z => (d₂.Q.bcPkg h).2 (α.e z))
          ((di2 h d₁.Q).map_smul r x)).trans
        ((congr_arg (d₂.Q.bcPkg h).2 (α.e.map_smul (h r) _)).trans
          ((d₂.Q.bcPkg h).2.map_smul (h r) _)) }
  let B := bcBil h d₂.Q.B
  exact TensorProduct.lift
    { toFun := fun a₁ =>
        { toFun := fun a₂ => B (g₁ a₁) ((1 : D) ⊗ₜ[R] a₂)
          map_add' := fun x y => by rw [TensorProduct.tmul_add, map_add]
          map_smul' := fun r x => by
            dsimp only [RingHom.id_apply]
            have h1 : ((1 : D) ⊗ₜ[R] (r • x) : D ⊗[R] d₂.Q.Mod) = h r • ((1 : D) ⊗ₜ[R] x) := by
              rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul,
                Algebra.smul_def, mul_one, mul_one]; rfl
            rw [h1, (B (g₁ a₁)).map_smul, smul_eq_mul]; rfl }
      map_add' := fun x y => LinearMap.ext fun a₂ => by
        change B (g₁ (x + y)) _ = B (g₁ x) _ + B (g₁ y) _
        rw [g₁.map_add, B.map_add, LinearMap.add_apply]
      map_smul' := fun r x => LinearMap.ext fun a₂ => by
        change B (g₁ (r • x)) _ = h r * B (g₁ x) _
        have hg : g₁ (r • x) = h r • g₁ x := g₁.map_smul r x
        rw [hg, B.map_smul, LinearMap.smul_apply, smul_eq_mul] }
private lemma ditm {R D : Type u} [CommRing R] [CommRing D] (h : R →+* D) (d₁ d₂ : FD R) (α : FIso (d₁.baseChange h) (d₂.baseChange h)) (a₁ : d₁.Q.Mod) (a₂ : d₂.Q.Mod) :
    letI : Algebra R D := h.toAlgebra
    di3 h d₁ d₂ α (a₁ ⊗ₜ[R] a₂) = (d₂.Q.bcPkg h).1.B (α.e ((d₁.Q.bcPkg h).2.symm ((1 : D) ⊗ₜ[R] a₁)))
        ((d₂.Q.bcPkg h).2.symm ((1 : D) ⊗ₜ[R] a₂)) := by
  letI : Algebra R D := h.toAlgebra
  change bcBil h d₂.Q.B _ ((1 : D) ⊗ₜ[R] a₂) = bcBil h d₂.Q.B _ ((d₂.Q.bcPkg h).2 ((d₂.Q.bcPkg h).2.symm _))
  exact congr_arg (bcBil h d₂.Q.B _)
    ((d₂.Q.bcPkg h).2.apply_symm_apply _).symm
private lemma afdgm {R D : Type u} [CommRing R] [CommRing D] (h2D : IsUnit (2 : D)) (d₁ d₂ : FD R) (h : R →+* D) (heq : AF.map h ⟦d₁⟧ = AF.map h ⟦d₂⟧) :
    ∃ ψ : diagAlg d₁ d₂ →+* D, ψ.comp (algebraMap R (diagAlg d₁ d₂)) = h ∧
      Ideal.span ({ψ (di d₁ d₂), ψ (di1 d₁ d₂)} : Set D) = ⊤ := by
  letI : Algebra R D := h.toAlgebra
  let y₁ : R := d₁.Q.B d₁.s d₁.s
  let y₂ : R := d₂.Q.B d₂.s d₂.s
  rcases d₁.hm with ⟨z₁, hz₁⟩
  rcases d₂.hm with ⟨z₂, hz₂⟩
  let tpkg := d₁.Q.tensorPkg d₂.Q
  let relSet : Set (QA tpkg.1) :=
    {z | ∃ a₂ : d₂.Q.Mod,
      z = QA.inlMod (tpkg.2.symm (d₁.s ⊗ₜ[R] a₂)) -
        algebraMap R (QA tpkg.1) (d₂.Q.B d₂.s a₂)}
  let p₁ := d₁.Q.bcPkg h
  let p₂ := d₂.Q.bcPkg h
  rcases Quotient.exact heq with ⟨α⟩
  let lamT : (d₁.Q.Mod ⊗[R] d₂.Q.Mod) →ₗ[R] D := di3 h d₁ d₂ α
  let lam : tpkg.1.Mod →ₗ[R] D := lamT.comp tpkg.2.toLinearMap
  have hlam : ∀ u v : tpkg.1.Mod, lam u * lam v = h (tpkg.1.B u v) := fun u v => by
    change lamT (tpkg.2 u) * lamT (tpkg.2 v) = h (te d₁.Q d₂.Q (tpkg.2 u) (tpkg.2 v))
    refine TensorProduct.induction_on (tpkg.2 u) (by simp)
      (fun a₁ a₂ => TensorProduct.induction_on (tpkg.2 v) (by simp)
        (fun b₁ b₂ => by
          change di3 h d₁ d₂ α (a₁ ⊗ₜ[R] a₂) * di3 h d₁ d₂ α (b₁ ⊗ₜ[R] b₂) = _
          rw [ditm, ditm, tetm, map_mul]
          refine (p₂.1.B_mul_comm _ _ _ _).trans ?_
          have hab := α.map_B (p₁.2.symm ((1 : D) ⊗ₜ[R] a₁)) (p₁.2.symm ((1 : D) ⊗ₜ[R] b₁))
          refine (congr_arg (· * _) hab).trans ?_
          congr 1
          · change bcBil h d₁.Q.B (p₁.2 _) (p₁.2 _) = _; rw [p₁.2.apply_symm_apply, p₁.2.apply_symm_apply, bcBil_t, one_mul, one_mul]
          · change bcBil h d₂.Q.B (p₂.2 _) (p₂.2 _) = _; rw [p₂.2.apply_symm_apply, p₂.2.apply_symm_apply, bcBil_t, one_mul, one_mul])
        (fun x y hx hy => by simp [map_add, mul_add, hx, hy]))
      (fun x y hx hy => by simp [map_add, add_mul, hx, hy])
  let φ : QA tpkg.1 →+* D := QA.liftHom h lam hlam
  have hker : ∀ z ∈ Ideal.span relSet, φ z = 0 := fun z hz => by
    refine Submodule.span_induction ?_ (map_zero φ)
      (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
      (fun c a _ ha => by rw [smul_eq_mul, map_mul, ha, mul_zero]) hz
    rintro _ ⟨a₂, rfl⟩
    rw [map_sub, QA.liin, show φ (algebraMap R (QA tpkg.1) _) = h _ from RingHom.congr_fun (QA.lico h lam hlam) _]
    change di3 h d₁ d₂ α (tpkg.2 (tpkg.2.symm (d₁.s ⊗ₜ[R] a₂))) - _ = 0
    rw [tpkg.2.apply_symm_apply, ditm]
    refine sub_eq_zero.mpr ((congr_arg (fun z => p₂.1.B z _) α.map_s).trans ?_)
    change bcBil h d₂.Q.B (p₂.2 (d₂.baseChange h).s)
      (p₂.2 (p₂.2.symm ((1 : D) ⊗ₜ[R] a₂))) = _
    rw [d₂.bc_s h, p₂.2.apply_symm_apply, bcBil_t, one_mul, one_mul]
  let ψ : diagAlg d₁ d₂ →+* D := Ideal.Quotient.lift (Ideal.span relSet) φ hker
  have hcomp : ψ.comp (algebraMap R (diagAlg d₁ d₂)) = h :=
    RingHom.ext fun r => RingHom.congr_fun (QA.lico h lam hlam) r
  refine ⟨ψ, hcomp, ?_⟩
  let δ : D := lamT (d₁.m ⊗ₜ[R] d₂.m)
  have ha1 : ψ (di d₁ d₂) = 1 + δ := by
    refine (map_add ψ 1 _).trans (congr_arg₂ (· + ·) (map_one ψ) ?_)
    change φ (QA.inlMod (tpkg.2.symm (d₁.m ⊗ₜ[R] d₂.m))) = δ
    rw [QA.liin]
    simp [lam, δ]
  have ha2 : ψ (di1 d₁ d₂) = h y₂ := RingHom.congr_fun hcomp y₂
  rw [ha1, ha2]
  have hy_eq : h y₁ = h y₂ := by
    have := α.map_B (d₁.baseChange h).s (d₁.baseChange h).s
    rw [α.map_s] at this
    have hL' : (d₂.baseChange h).Q.B (d₂.baseChange h).s (d₂.baseChange h).s = h y₂ := d₂.bc_Bs h
    have hR' : (d₁.baseChange h).Q.B (d₁.baseChange h).s (d₁.baseChange h).s = h y₁ := d₁.bc_Bs h
    rw [hL', hR'] at this; exact this.symm
  have hrel : 1 - δ ^ 2 = h y₂ * (h z₁ + h (d₁.Q.B d₁.m d₁.m) * h z₂) := by
    have hδ2 : δ ^ 2 = h (d₁.Q.B d₁.m d₁.m) * h (d₂.Q.B d₂.m d₂.m) := by
      rw [sq]
      have := hlam (tpkg.2.symm (d₁.m ⊗ₜ[R] d₂.m)) (tpkg.2.symm (d₁.m ⊗ₜ[R] d₂.m))
      dsimp only [lam, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at this
      rw [LinearEquiv.apply_symm_apply] at this
      rw [this]
      have htb : tpkg.1.B (tpkg.2.symm (d₁.m ⊗ₜ[R] d₂.m)) (tpkg.2.symm (d₁.m ⊗ₜ[R] d₂.m)) =
          d₁.Q.B d₁.m d₁.m * d₂.Q.B d₂.m d₂.m := by
        have hs : tpkg.2 (tpkg.2.symm (d₁.m ⊗ₜ[R] d₂.m)) = d₁.m ⊗ₜ[R] d₂.m := tpkg.2.apply_symm_apply _
        exact (congr_arg₂ (fun x y => te d₁.Q d₂.Q x y) hs hs).trans (tetm d₁.Q d₂.Q d₁.m d₁.m d₂.m d₂.m)
      rw [htb, map_mul]
    have hm1 : 1 - h (d₁.Q.B d₁.m d₁.m) = h y₂ * h z₁ := by
      rw [← hy_eq, ← map_mul, ← hz₁, map_sub, map_one]
    have hm2 : 1 - h (d₂.Q.B d₂.m d₂.m) = h y₂ * h z₂ := by
      rw [← map_mul, ← hz₂, map_sub, map_one]
    calc 1 - δ ^ 2
        = (1 - h (d₁.Q.B d₁.m d₁.m)) +
            h (d₁.Q.B d₁.m d₁.m) * (1 - h (d₂.Q.B d₂.m d₂.m)) := by rw [hδ2]; ring
      _ = h y₂ * (h z₁ + h (d₁.Q.B d₁.m d₁.m) * h z₂) := by rw [hm1, hm2]; ring
  rw [sp1_top h2D hrel]
  rcases α.map_m with ⟨w, hw⟩
  let m₂' : p₂.1.Mod := p₂.2.symm ((1 : D) ⊗ₜ[R] d₂.m)
  refine ⟨h z₂ - p₂.1.B w m₂', ?_⟩
  have hB := congr_arg (fun v => p₂.1.B v m₂') hw
  have hys : (d₂.baseChange h).Q.B (d₂.baseChange h).s (d₂.baseChange h).s = h y₂ := d₂.bc_Bs h
  have hBm22 : p₂.1.B m₂' m₂' = 1 - h y₂ * h z₂ := by
    change bcBil h d₂.Q.B (p₂.2 m₂') (p₂.2 m₂') = _
    rw [p₂.2.apply_symm_apply, bcBil_t, one_mul, one_mul]
    have hzz := congr_arg h hz₂
    rw [map_sub, map_one, map_mul] at hzz
    exact eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp hzz).symm
  have hBL : p₂.1.B (α.e (d₁.baseChange h).m - (d₂.baseChange h).m) m₂' =
      δ - (1 - h y₂ * h z₂) := by
    have hsub := LinearMap.congr_fun
      (p₂.1.B.map_sub (α.e (d₁.baseChange h).m) (d₂.baseChange h).m) m₂'
    exact hsub.trans (congr_arg₂ (· - ·) (ditm h d₁ d₂ α d₁.m d₂.m).symm hBm22)
  have hBR : p₂.1.B ((d₂.baseChange h).Q.B (d₂.baseChange h).s (d₂.baseChange h).s • w) m₂' =
      h y₂ * p₂.1.B w m₂' := by
    rw [hys]; exact LinearMap.congr_fun (p₂.1.B.map_smul (h y₂) w) m₂'
  rw [hBL, hBR] at hB
  linear_combination -hB
lemma aff_dg {R D : Type u} [CommRing R] [CommRing D] (h2 : IsUnit (2 : R)) (d₁ d₂ : FD R) (h : R →+* D) :
    (∀ ψ₁ ψ₂ : diagAlg d₁ d₂ →+* D, ψ₁.comp (algebraMap R (diagAlg d₁ d₂)) = h →
      Ideal.span ({ψ₁ (di d₁ d₂), ψ₁ (di1 d₁ d₂)} : Set D) = ⊤ →
      ψ₂.comp (algebraMap R (diagAlg d₁ d₂)) = h →
      Ideal.span ({ψ₂ (di d₁ d₂), ψ₂ (di1 d₁ d₂)} : Set D) = ⊤ →
      ψ₁ = ψ₂) ∧
    ((∃ ψ : diagAlg d₁ d₂ →+* D, ψ.comp (algebraMap R (diagAlg d₁ d₂)) = h ∧
        Ideal.span ({ψ (di d₁ d₂), ψ (di1 d₁ d₂)} : Set D) = ⊤) ↔
      AF.map h ⟦d₁⟧ = AF.map h ⟦d₂⟧) := by
  letI : Algebra R D := h.toAlgebra
  have h2D : IsUnit (2 : D) := by simpa only [map_ofNat] using h2.map h
  let tpkg := d₁.Q.tensorPkg d₂.Q
  let relSet : Set (QA tpkg.1) :=
    {z | ∃ a₂ : d₂.Q.Mod, z = QA.inlMod (tpkg.2.symm (d₁.s ⊗ₜ[R] a₂)) -
      algebraMap R (QA tpkg.1) (d₂.Q.B d₂.s a₂)}
  let qmk : QA tpkg.1 →+* diagAlg d₁ d₂ := Ideal.Quotient.mk (Ideal.span relSet)
  let p₁ := d₁.Q.bcPkg h
  let p₂ := d₂.Q.bcPkg h
  let y₁ : R := d₁.Q.B d₁.s d₁.s
  let y₂ : R := d₂.Q.B d₂.s d₂.s
  rcases d₁.hm with ⟨z₁, hz₁⟩
  rcases d₂.hm with ⟨z₂, hz₂⟩
  rcases d₁.Q.unimod with ⟨k₁, x₁, w₁, hxw₁⟩
  rcases d₂.Q.unimod with ⟨k₂, x₂, w₂, hxw₂⟩
  have hexIso : ∀ (ψ : diagAlg d₁ d₂ →+* D), ψ.comp (algebraMap R (diagAlg d₁ d₂)) = h →
      Ideal.span ({ψ (di d₁ d₂), ψ (di1 d₁ d₂)} : Set D) = ⊤ →
      ∃ α : FIso (d₁.baseChange h) (d₂.baseChange h), ∀ (a₁ : d₁.Q.Mod) (a₂ : d₂.Q.Mod), p₂.1.B (α.e (p₁.2.symm ((1 : D) ⊗ₜ[R] a₁))) (p₂.2.symm ((1 : D) ⊗ₜ[R] a₂)) =
            ψ (qmk (QA.inlMod (tpkg.2.symm (a₁ ⊗ₜ[R] a₂)))) :=
    fun ψ hcomp hspan => by
    let φ : QA tpkg.1 →+* D := ψ.comp qmk
    have hφR : ∀ r : R, φ (algebraMap R (QA tpkg.1) r) = h r :=
      fun r => RingHom.congr_fun hcomp r
    let L : (d₁.Q.Mod ⊗[R] d₂.Q.Mod) →ₗ[R] D :=
      { toFun := fun u => φ (QA.inlMod (tpkg.2.symm u))
        map_add' := fun u v => by rw [map_add, QA.inad, map_add]
        map_smul' := fun r u => by
          change φ (QA.inlMod (tpkg.2.symm (r • u))) = h r * _
          rw [map_smul, QA.ins1, map_mul, hφR] }
    have hL_mul : ∀ a₁ b₁ a₂ b₂,
        L (a₁ ⊗ₜ[R] a₂) * L (b₁ ⊗ₜ[R] b₂) = h (d₁.Q.B a₁ b₁) * h (d₂.Q.B a₂ b₂) := by
      intro a₁ b₁ a₂ b₂
      dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← map_mul, QA.inmu, hφR]
      change h (te d₁.Q d₂.Q (tpkg.2 (tpkg.2.symm _)) (tpkg.2 (tpkg.2.symm _))) = _
      rw [tpkg.2.apply_symm_apply, tpkg.2.apply_symm_apply]
      simp [tetm, map_mul]
    have hL_s : ∀ a₂ : d₂.Q.Mod, L (d₁.s ⊗ₜ[R] a₂) = h (d₂.Q.B d₂.s a₂) := fun a₂ => by
      have h0 : qmk (QA.inlMod (tpkg.2.symm (d₁.s ⊗ₜ[R] a₂)) -
          algebraMap R (QA tpkg.1) (d₂.Q.B d₂.s a₂)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨a₂, rfl⟩)
      have := congr_arg ψ h0
      rw [map_sub, map_sub, map_zero] at this
      have hL1 : ψ (qmk (QA.inlMod (tpkg.2.symm (d₁.s ⊗ₜ[R] a₂)))) = L (d₁.s ⊗ₜ[R] a₂) := rfl
      have hL2 : ψ (qmk (algebraMap R (QA tpkg.1) (d₂.Q.B d₂.s a₂))) =
          h (d₂.Q.B d₂.s a₂) := hφR _
      rw [hL1, hL2] at this; exact sub_eq_zero.mp this
    let fR : d₁.Q.Mod →ₗ[R] (D ⊗[R] d₂.Q.Mod) :=
      { toFun := fun a₁ => ∑ j : Fin k₂, L (a₁ ⊗ₜ[R] x₂ j) ⊗ₜ[R] w₂ j
        map_add' := fun a b => by
          simp only [TensorProduct.add_tmul, map_add, ← Finset.sum_add_distrib]
        map_smul' := fun r a => by
          simp only [RingHom.id_apply, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have h1 : (r • a) ⊗ₜ[R] x₂ j = r • (a ⊗ₜ[R] x₂ j) := (TensorProduct.smul_tmul' r a (x₂ j)).symm
          rw [h1, L.map_smul, ← TensorProduct.smul_tmul'] }
    let gR : d₂.Q.Mod →ₗ[R] (D ⊗[R] d₁.Q.Mod) :=
      { toFun := fun a₂ => ∑ i : Fin k₁, L (x₁ i ⊗ₜ[R] a₂) ⊗ₜ[R] w₁ i
        map_add' := fun a b => by
          simp only [TensorProduct.tmul_add, map_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
        map_smul' := fun r a => by
          simp only [RingHom.id_apply, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [TensorProduct.tmul_smul, L.map_smul, ← TensorProduct.smul_tmul'] }
    let fD : (D ⊗[R] d₁.Q.Mod) →ₗ[D] (D ⊗[R] d₂.Q.Mod) := LinearMap.liftBaseChange D fR
    let gD : (D ⊗[R] d₂.Q.Mod) →ₗ[D] (D ⊗[R] d₁.Q.Mod) := LinearMap.liftBaseChange D gR
    have hgf : ∀ u, gD (fD u) = u := fun u =>
      TensorProduct.induction_on u (by simp)
        (fun s a₁ => by
          have hs : s ⊗ₜ[R] a₁ = s • ((1 : D) ⊗ₜ[R] a₁) := by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          rw [hs, map_smul, map_smul]; congr 1
          have hf1 : fD ((1 : D) ⊗ₜ[R] a₁) = ∑ j : Fin k₂, L (a₁ ⊗ₜ[R] x₂ j) ⊗ₜ[R] w₂ j := by
            rw [LinearMap.liftBaseChange_tmul, one_smul]; rfl
          rw [hf1, map_sum]
          have hstep : ∀ j : Fin k₂, LinearMap.liftBaseChange D gR (L (a₁ ⊗ₜ[R] x₂ j) ⊗ₜ[R] w₂ j) =
              ∑ i : Fin k₁, (h (d₁.Q.B a₁ (x₁ i)) * h (d₂.Q.B (x₂ j) (w₂ j))) ⊗ₜ[R] w₁ i := by
            intro j
            rw [LinearMap.liftBaseChange_tmul]
            change L (a₁ ⊗ₜ[R] x₂ j) • (∑ i : Fin k₁, L (x₁ i ⊗ₜ[R] w₂ j) ⊗ₜ[R] w₁ i) = _
            simp only [Finset.smul_sum, TensorProduct.smul_tmul', smul_eq_mul, hL_mul]
          dsimp only [gD, fD]; simp only [hstep]
          rw [Finset.sum_comm]
          have hinner : ∀ i : Fin k₁, ∑ j : Fin k₂, (h (d₁.Q.B a₁ (x₁ i)) * h (d₂.Q.B (x₂ j) (w₂ j))) ⊗ₜ[R] w₁ i =
              (1 : D) ⊗ₜ[R] (d₁.Q.B (x₁ i) a₁ • w₁ i) := fun i => by
            rw [← TensorProduct.sum_tmul, ← Finset.mul_sum, ← map_sum, hxw₂, map_one, mul_one, d₁.Q.symm a₁ (x₁ i), ← TensorProduct.smul_tmul,
              Algebra.smul_def, mul_one]; rfl
          simp only [hinner, ← TensorProduct.tmul_sum]
          exact congr_arg ((1 : D) ⊗ₜ[R] ·) (d₁.Q.expand hxw₁ a₁))
        (fun u v hu hv => by rw [map_add, map_add, hu, hv])
    have hfg : ∀ u, fD (gD u) = u := fun u =>
      TensorProduct.induction_on u (by simp)
        (fun s a₂ => by
          have hs : s ⊗ₜ[R] a₂ = s • ((1 : D) ⊗ₜ[R] a₂) := by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          rw [hs, map_smul, map_smul]; congr 1
          have hg1 : gD ((1 : D) ⊗ₜ[R] a₂) = ∑ i : Fin k₁, L (x₁ i ⊗ₜ[R] a₂) ⊗ₜ[R] w₁ i := by
            rw [LinearMap.liftBaseChange_tmul, one_smul]; rfl
          rw [hg1, map_sum]
          have hstep : ∀ i : Fin k₁, LinearMap.liftBaseChange D fR (L (x₁ i ⊗ₜ[R] a₂) ⊗ₜ[R] w₁ i) =
              ∑ j : Fin k₂, (h (d₁.Q.B (x₁ i) (w₁ i)) * h (d₂.Q.B a₂ (x₂ j))) ⊗ₜ[R] w₂ j := by
            intro i
            rw [LinearMap.liftBaseChange_tmul]
            change L (x₁ i ⊗ₜ[R] a₂) • (∑ j : Fin k₂, L (w₁ i ⊗ₜ[R] x₂ j) ⊗ₜ[R] w₂ j) = _
            simp only [Finset.smul_sum, TensorProduct.smul_tmul', smul_eq_mul, hL_mul]
          dsimp only [gD, fD]; simp only [hstep]
          rw [Finset.sum_comm]
          have hinner : ∀ j : Fin k₂, ∑ i : Fin k₁, (h (d₁.Q.B (x₁ i) (w₁ i)) * h (d₂.Q.B a₂ (x₂ j))) ⊗ₜ[R] w₂ j =
              (1 : D) ⊗ₜ[R] (d₂.Q.B (x₂ j) a₂ • w₂ j) := fun j => by
            rw [← TensorProduct.sum_tmul, ← Finset.sum_mul, ← map_sum, hxw₁, map_one, one_mul, d₂.Q.symm a₂ (x₂ j), ← TensorProduct.smul_tmul,
              Algebra.smul_def, mul_one]; rfl
          simp only [hinner, ← TensorProduct.tmul_sum]
          exact congr_arg ((1 : D) ⊗ₜ[R] ·) (d₂.Q.expand hxw₂ a₂))
        (fun u v hu hv => by rw [map_add, map_add, hu, hv])
    have hBf_pair : ∀ a₁ a₂, bcBil h d₂.Q.B (fD ((1 : D) ⊗ₜ[R] a₁)) ((1 : D) ⊗ₜ[R] a₂) =
        L (a₁ ⊗ₜ[R] a₂) := fun a₁ a₂ => by
      simp only [fD, LinearMap.liftBaseChange_tmul, one_smul, fR, LinearMap.coe_mk, AddHom.coe_mk, map_sum, LinearMap.sum_apply, bcBil_t, mul_one]
      have hlin : ∀ j : Fin k₂, L (a₁ ⊗ₜ[R] x₂ j) * h (d₂.Q.B (w₂ j) a₂) =
          L (a₁ ⊗ₜ[R] (d₂.Q.B (w₂ j) a₂ • x₂ j)) := fun j => by
        rw [TensorProduct.tmul_smul, L.map_smul]
        change L (a₁ ⊗ₜ[R] x₂ j) * h (d₂.Q.B (w₂ j) a₂) = h (d₂.Q.B (w₂ j) a₂) * L (a₁ ⊗ₜ[R] x₂ j)
        exact mul_comm _ _
      simp only [hlin, ← map_sum, ← TensorProduct.tmul_sum]
      rw [show ∑ j : Fin k₂, d₂.Q.B (w₂ j) a₂ • x₂ j = a₂ from
        d₂.Q.expand (by simpa only [d₂.Q.symm (w₂ _)] using hxw₂) a₂]
    let eD : (D ⊗[R] d₁.Q.Mod) ≃ₗ[D] (D ⊗[R] d₂.Q.Mod) :=
      { toLinearMap := fD, invFun := gD, left_inv := hgf, right_inv := hfg }
    refine ⟨{ e := p₁.2.trans (eD.trans p₂.2.symm)
              map_B := fun u v => ?_
              map_s := ?_
              map_m := ?_ }, fun a₁ a₂ => by
      change bcBil h d₂.Q.B
        (p₂.2 (p₂.2.symm (fD (p₁.2 (p₁.2.symm ((1 : D) ⊗ₜ[R] a₁))))))
        (p₂.2 (p₂.2.symm ((1 : D) ⊗ₜ[R] a₂))) = L (a₁ ⊗ₜ[R] a₂)
      rw [p₂.2.apply_symm_apply, p₂.2.apply_symm_apply, p₁.2.apply_symm_apply]
      exact hBf_pair a₁ a₂⟩
    · rw [d₂.baseChange_B h, d₁.baseChange_B h]
      have htr : ∀ w, p₂.2 ((p₁.2.trans (eD.trans p₂.2.symm)) w) = fD (p₁.2 w) :=
        fun _ => p₂.2.apply_symm_apply _
      refine (congr_arg₂ (fun x y => bcBil h d₂.Q.B x y) (htr u) (htr v)).trans ?_
      change bcBil h d₂.Q.B (fD (p₁.2 u)) (fD (p₁.2 v)) = bcBil h d₁.Q.B (p₁.2 u) (p₁.2 v)
      refine TensorProduct.induction_on (p₁.2 u) (by simp)
        (fun s₁ a₁ => TensorProduct.induction_on (p₁.2 v) (by simp)
          (fun s₂ b₁ => by
            have hs1 : s₁ ⊗ₜ[R] a₁ = s₁ • ((1 : D) ⊗ₜ[R] a₁) := by
              rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
            have hs2 : s₂ ⊗ₜ[R] b₁ = s₂ • ((1 : D) ⊗ₜ[R] b₁) := by
              rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
            rw [bcBil_t, hs1, hs2, map_smul, map_smul, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
            congr 1
            have hfa : fD ((1 : D) ⊗ₜ[R] a₁) = ∑ j : Fin k₂, L (a₁ ⊗ₜ[R] x₂ j) ⊗ₜ[R] w₂ j :=
              by dsimp only [fD]; rw [LinearMap.liftBaseChange_tmul, one_smul]; rfl
            have hfb : fD ((1 : D) ⊗ₜ[R] b₁) = ∑ j : Fin k₂, L (b₁ ⊗ₜ[R] x₂ j) ⊗ₜ[R] w₂ j :=
              by dsimp only [fD]; rw [LinearMap.liftBaseChange_tmul, one_smul]; rfl
            refine (congr_arg₂ (fun x y => bcBil h d₂.Q.B x y) hfa hfb).trans ?_
            simp only [map_sum, LinearMap.sum_apply, bcBil_t]
            have hsimp : ∑ j₁ : Fin k₂, ∑ j₂ : Fin k₂, L (a₁ ⊗ₜ[R] x₂ j₁) * L (b₁ ⊗ₜ[R] x₂ j₂) * h (d₂.Q.B (w₂ j₁) (w₂ j₂)) =
                h (d₁.Q.B a₁ b₁) := by
              simp only [hL_mul]
              have hrow : ∀ j₁ : Fin k₂, ∑ j₂ : Fin k₂, h (d₁.Q.B a₁ b₁) * h (d₂.Q.B (x₂ j₁) (x₂ j₂)) * h (d₂.Q.B (w₂ j₁) (w₂ j₂)) =
                  h (d₁.Q.B a₁ b₁) * h (d₂.Q.B (x₂ j₁) (w₂ j₁)) := fun j₁ => by
                have ht : ∀ j₂ : Fin k₂, h (d₁.Q.B a₁ b₁) * h (d₂.Q.B (x₂ j₁) (x₂ j₂)) * h (d₂.Q.B (w₂ j₁) (w₂ j₂)) =
                    h (d₁.Q.B a₁ b₁) * h (d₂.Q.B (x₂ j₁) (d₂.Q.B (w₂ j₁) (w₂ j₂) • x₂ j₂)) := by
                  intro j₂; rw [map_smul, smul_eq_mul, map_mul]; ring
                have hxw₂' : ∑ j, d₂.Q.B (w₂ j) (x₂ j) = 1 := by
                  simpa only [d₂.Q.symm (w₂ _)] using hxw₂
                have hexp : ∑ j₂, d₂.Q.B (w₂ j₁) (w₂ j₂) • x₂ j₂ = w₂ j₁ := by
                  simpa only [d₂.Q.symm (w₂ j₁)] using d₂.Q.expand hxw₂' (w₂ j₁)
                simp only [ht, ← Finset.mul_sum, ← map_sum, hexp]
              simp only [hrow, ← Finset.mul_sum, ← map_sum, hxw₂, map_one, mul_one]
            rw [Finset.sum_comm]; exact hsimp)
          (fun a b ha hb => by simp [map_add, ha, hb]))
        (fun a b ha hb => by simp [map_add, ha, hb])
    · apply p₂.2.injective
      have hL : p₂.2 ((p₁.2.trans (eD.trans p₂.2.symm)) (d₁.baseChange h).s) =
          fD ((1 : D) ⊗ₜ[R] d₁.s) := by
        calc p₂.2 ((p₁.2.trans (eD.trans p₂.2.symm)) (d₁.baseChange h).s)
            = fD (p₁.2 (d₁.baseChange h).s) := p₂.2.apply_symm_apply _
          _ = fD ((1 : D) ⊗ₜ[R] d₁.s) := by rw [d₁.bc_s h]
      refine hL.trans (Eq.trans ?_ (d₂.bc_s h).symm)
      simp only [fD, LinearMap.liftBaseChange_tmul, one_smul, fR, LinearMap.coe_mk, AddHom.coe_mk, hL_s]
      have ht : ∀ j : Fin k₂, h (d₂.Q.B d₂.s (x₂ j)) ⊗ₜ[R] w₂ j =
          (1 : D) ⊗ₜ[R] (d₂.Q.B (x₂ j) d₂.s • w₂ j) := fun j => by
        rw [d₂.Q.symm d₂.s (x₂ j), ← TensorProduct.smul_tmul,
          Algebra.smul_def, mul_one]; rfl
      simp only [ht, ← TensorProduct.tmul_sum]
      exact congr_arg ((1 : D) ⊗ₜ[R] ·) (d₂.Q.expand hxw₂ d₂.s)
    ·
      let δ : D := L (d₁.m ⊗ₜ[R] d₂.m)
      have hy_eq : h y₁ = h y₂ := by
        have hs_eq : fD ((1 : D) ⊗ₜ[R] d₁.s) = (1 : D) ⊗ₜ[R] d₂.s := by
          simp only [fD, LinearMap.liftBaseChange_tmul, one_smul, fR, LinearMap.coe_mk, AddHom.coe_mk, hL_s]
          have ht : ∀ j : Fin k₂, h (d₂.Q.B d₂.s (x₂ j)) ⊗ₜ[R] w₂ j =
              (1 : D) ⊗ₜ[R] (d₂.Q.B (x₂ j) d₂.s • w₂ j) := fun j => by
            rw [d₂.Q.symm d₂.s (x₂ j), ← TensorProduct.smul_tmul,
              Algebra.smul_def, mul_one]; rfl
          simp only [ht, ← TensorProduct.tmul_sum]
          exact congr_arg ((1 : D) ⊗ₜ[R] ·) (d₂.Q.expand hxw₂ d₂.s)
        have h1 := hBf_pair d₁.s d₂.s
        rw [hs_eq, bcBil_t, one_mul, one_mul, hL_s] at h1
        have h2' : h y₁ * h y₂ = h y₂ * h y₂ := by
          have := hL_mul d₁.s d₁.s d₂.s d₂.s
          rw [hL_s] at this; exact this.symm
        calc h y₁ = ∑ j : Fin k₂, h (d₁.Q.B d₁.s d₁.s) * h (d₂.Q.B (x₂ j) (w₂ j)) := by
              rw [← Finset.mul_sum, ← map_sum, hxw₂, map_one, mul_one]
          _ = ∑ j : Fin k₂, L (d₁.s ⊗ₜ[R] x₂ j) * L (d₁.s ⊗ₜ[R] w₂ j) := by
              simp only [hL_mul]
          _ = ∑ j : Fin k₂, h (d₂.Q.B d₂.s (d₂.Q.B d₂.s (w₂ j) • x₂ j)) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [hL_s, hL_s, map_smul, smul_eq_mul, map_mul, mul_comm]
          _ = h y₂ := by
              have : ∑ j : Fin k₂, d₂.Q.B d₂.s (w₂ j) • x₂ j = d₂.s := by
                simpa only [d₂.Q.symm d₂.s (w₂ _)] using
                  d₂.Q.expand (x := w₂) (y := x₂) (by simpa only [d₂.Q.symm (w₂ _)] using hxw₂) d₂.s
              rw [← map_sum, ← map_sum, this]
      have hrel : 1 - δ ^ 2 = h y₂ * (h z₁ + h (d₁.Q.B d₁.m d₁.m) * h z₂) := by
        have hδ2 : δ ^ 2 = h (d₁.Q.B d₁.m d₁.m) * h (d₂.Q.B d₂.m d₂.m) := by
          rw [sq]; exact hL_mul d₁.m d₁.m d₂.m d₂.m
        have hm1 : 1 - h (d₁.Q.B d₁.m d₁.m) = h y₂ * h z₁ := by
          rw [← hy_eq, ← map_mul, ← hz₁, map_sub, map_one]
        have hm2 : 1 - h (d₂.Q.B d₂.m d₂.m) = h y₂ * h z₂ := by
          rw [← map_mul, ← hz₂, map_sub, map_one]
        calc 1 - δ ^ 2
            = (1 - h (d₁.Q.B d₁.m d₁.m)) +
                h (d₁.Q.B d₁.m d₁.m) * (1 - h (d₂.Q.B d₂.m d₂.m)) := by rw [hδ2]; ring
          _ = h y₂ * (h z₁ + h (d₁.Q.B d₁.m d₁.m) * h z₂) := by rw [hm1, hm2]; ring
      have ha1 : ψ (di d₁ d₂) = 1 + δ := by
        exact (map_add ψ 1 _).trans (congr_arg₂ (· + ·) (map_one ψ) rfl)
      have ha2 : ψ (di1 d₁ d₂) = h y₂ := RingHom.congr_fun hcomp y₂
      rw [ha1, ha2] at hspan
      rcases (sp1_top h2D hrel).mp hspan with ⟨t, ht⟩
      let m₁' : p₂.1.Mod := p₂.2.symm (fD ((1 : D) ⊗ₜ[R] d₁.m))
      let m₂' : p₂.1.Mod := p₂.2.symm ((1 : D) ⊗ₜ[R] d₂.m)
      refine ⟨h z₂ • m₁' - t • m₂', ?_⟩
      have hm1_eq : (p₁.2.trans (eD.trans p₂.2.symm)) (d₁.baseChange h).m = m₁' := by
        apply p₂.2.injective
        change p₂.2 (p₂.2.symm (fD (p₁.2 (d₁.baseChange h).m))) = p₂.2 m₁'
        rw [p₂.2.apply_symm_apply, p₂.2.apply_symm_apply, d₁.bc_m h]
      refine (congr_arg (· - m₂') hm1_eq).trans ?_
      have hys : (d₂.baseChange h).Q.B (d₂.baseChange h).s (d₂.baseChange h).s = h y₂ := d₂.bc_Bs h
      have hBm12 : p₂.1.B m₂' m₁' = 1 - h y₂ * t := by
        rw [p₂.1.symm]
        change bcBil h d₂.Q.B (p₂.2 m₁') (p₂.2 m₂') = _
        rw [p₂.2.apply_symm_apply, p₂.2.apply_symm_apply, hBf_pair]
        exact eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp ht).symm
      have hBm22 : p₂.1.B m₂' m₂' = 1 - h y₂ * h z₂ := by
        change bcBil h d₂.Q.B (p₂.2 m₂') (p₂.2 m₂') = _
        rw [p₂.2.apply_symm_apply, bcBil_t, one_mul, one_mul]
        have hzz := congr_arg h hz₂
        rw [map_sub, map_one, map_mul] at hzz
        exact eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp hzz).symm
      have hrk := p₂.1.rank1 m₂' m₁' m₂'
      rw [hBm12, hBm22, sub_smul, sub_smul, one_smul, one_smul] at hrk
      change m₁' - m₂' = (d₂.baseChange h).Q.B (d₂.baseChange h).s (d₂.baseChange h).s • (h z₂ • m₁' - t • m₂')
      rw [hys, smul_sub, ← mul_smul, ← mul_smul]
      have hadd := congr_arg (· + ((h y₂ * h z₂) • m₁' - m₂')) hrk
      have hL' : m₂' - (h y₂ * t) • m₂' + ((h y₂ * h z₂) • m₁' - m₂') =
          (h y₂ * h z₂) • m₁' - (h y₂ * t) • m₂' := by abel
      have hR' : m₁' - (h y₂ * h z₂) • m₁' + ((h y₂ * h z₂) • m₁' - m₂') = m₁' - m₂' := by abel
      rw [hL', hR'] at hadd
      exact hadd.symm
  have huniq : ∀ ψ₁ ψ₂ : diagAlg d₁ d₂ →+* D, ψ₁.comp (algebraMap R (diagAlg d₁ d₂)) = h →
      Ideal.span ({ψ₁ (di d₁ d₂), ψ₁ (di1 d₁ d₂)} : Set D) = ⊤ →
      ψ₂.comp (algebraMap R (diagAlg d₁ d₂)) = h →
      Ideal.span ({ψ₂ (di d₁ d₂), ψ₂ (di1 d₁ d₂)} : Set D) = ⊤ →
      ψ₁ = ψ₂ := by
    intro ψ₁ ψ₂ hc₁ hs₁ hc₂ hs₂
    rcases hexIso ψ₁ hc₁ hs₁ with ⟨α₁, hα₁⟩
    rcases hexIso ψ₂ hc₂ hs₂ with ⟨α₂, hα₂⟩
    have hα : α₁ = α₂ := FIso.eq_of_isUnit_two h2D α₁ α₂
    have hq_eq : ψ₁.comp qmk = ψ₂.comp qmk := by
      refine QA.hom_ext (hc₁.trans hc₂.symm) fun u => ?_
      have hpair : ∀ v : d₁.Q.Mod ⊗[R] d₂.Q.Mod, ψ₁ (qmk (QA.inlMod (tpkg.2.symm v))) =
            ψ₂ (qmk (QA.inlMod (tpkg.2.symm v))) := fun v =>
        TensorProduct.induction_on v
          (by rw [map_zero, show QA.inlMod (0 : tpkg.1.Mod) = 0 from rfl,
                map_zero, map_zero, map_zero])
          (fun a₁ a₂ => by
            change (ψ₁ (qmk _)) = (ψ₂ (qmk _))
            rw [← hα₁ a₁ a₂, ← hα₂ a₁ a₂, hα])
          (fun a b ha hb => by
            rw [map_add, QA.inad, map_add, map_add, map_add, ha, hb])
      change ψ₁ (qmk (QA.inlMod u)) = ψ₂ (qmk (QA.inlMod u))
      simpa only [tpkg.2.symm_apply_apply] using hpair (tpkg.2 u)
    ext z; rcases Ideal.Quotient.mk_surjective z with ⟨w, rfl⟩
    exact RingHom.congr_fun hq_eq w
  refine ⟨huniq, ⟨fun ⟨ψ, hc, hs⟩ => let ⟨α, _⟩ := hexIso ψ hc hs; Quotient.sound ⟨α⟩, afdgm h2D d₁ d₂ h⟩⟩
end QuadAlgSection
section GlobalFoldedSpace
open CategoryTheory AlgebraicGeometry Opposite
noncomputable def piFD {m : ℕ} {R : Fin m → Type u} [∀ i, CommRing (R i)]
    (d : ∀ i : Fin m, FD (R i)) : FD (∀ i : Fin m, R i) := by
  classical
  let P : Type u := ∀ i : Fin m, R i
  let M : Type u := ∀ i : Fin m, (d i).Q.Mod
  let B : M →ₗ[P] M →ₗ[P] P :=
    { toFun := fun a =>
        { toFun := fun b i => (d i).Q.B (a i) (b i)
          map_add' := fun b₁ b₂ => funext fun i => map_add _ _ _
          map_smul' := fun r b => funext fun i => by
            change (d i).Q.B (a i) (r i • b i) = r i * (d i).Q.B (a i) (b i)
            rw [map_smul, smul_eq_mul] }
      map_add' := fun a₁ a₂ => LinearMap.ext fun b => funext fun i => by
        change (d i).Q.B (a₁ i + a₂ i) (b i) = (d i).Q.B (a₁ i) (b i) + (d i).Q.B (a₂ i) (b i)
        rw [map_add, LinearMap.add_apply]
      map_smul' := fun r a => LinearMap.ext fun b => funext fun i => by
        change (d i).Q.B (r i • a i) (b i) = r i * (d i).Q.B (a i) (b i)
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul] }
  have hsym : ∀ a b : M, B a b = B b a := fun a b => funext fun i => (d i).Q.symm (a i) (b i)
  have hrk : ∀ a b c : M, B a b • c = B a c • b := fun a b c =>
    funext fun i => (d i).Q.rank1 (a i) (b i) (c i)
  have huni : ∃ (N : ℕ) (x y : Fin N → M), ∑ l, B (x l) (y l) = 1 := by
    choose kf xf yf hxyf using fun i => (d i).Q.unimod
    let idx := Σ i : Fin m, Fin (kf i)
    let eqv : Fin (Fintype.card idx) ≃ idx := (Fintype.equivFin idx).symm
    let xm : idx → M := fun p j => if h : j = p.1 then h ▸ xf p.1 p.2 else 0
    let ym : idx → M := fun p j => if h : j = p.1 then h ▸ yf p.1 p.2 else 0
    refine ⟨Fintype.card idx, fun l => xm (eqv l), fun l => ym (eqv l), ?_⟩
    ext i
    rw [Finset.sum_apply, Pi.one_apply]
    change ∑ l, (d i).Q.B (xm (eqv l) i) (ym (eqv l) i) = 1
    rw [Fintype.sum_equiv eqv (fun l => (d i).Q.B (xm (eqv l) i) (ym (eqv l) i))
      (fun p : idx => (d i).Q.B (xm p i) (ym p i)) (fun _ => rfl),
      Fintype.sum_sigma]
    rw [Finset.sum_eq_single i]
    · simp only [xm, ym, dif_pos rfl]; exact hxyf i
    · intro j _ hji
      have hij : i ≠ j := hji.symm
      simp [xm, ym, hij]
    · intro h; exact absurd (Finset.mem_univ i) h
  let pkg := IQ.mkOfMod M B hsym hrk huni
  choose zf hzf using fun i => (d i).hm
  exact
    { Q := pkg.1
      s := pkg.2.symm (fun i => (d i).s)
      m := pkg.2.symm (fun i => (d i).m)
      hm := ⟨zf, funext fun i => by
        have hB : ∀ a b, pkg.1.B a b = B (pkg.2 a) (pkg.2 b) := IQ.mkOfMod_B _ _ _ _ _
        change 1 - (pkg.1.B _ _) i = (pkg.1.B _ _) i * zf i
        rw [hB, hB, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
        exact hzf i⟩ }
lemma af_piEv {m : ℕ} {R : Fin m → Type u} [∀ i, CommRing (R i)] (x : ∀ i : Fin m, AF (R i)) :
    ∃ xP : AF (∀ i : Fin m, R i),
      ∀ i : Fin m, AF.map (Pi.evalRingHom R i) xP = x i := by
  classical
  choose df hdf using fun i => Quotient.exists_rep (x i)
  refine ⟨⟦piFD df⟧, fun i₀ => ?_⟩
  rw [← hdf i₀]
  refine Quotient.sound ⟨?_⟩
  let P : Type u := ∀ i : Fin m, R i
  let M : Type u := ∀ i : Fin m, (df i).Q.Mod
  let ev : P →+* R i₀ := Pi.evalRingHom R i₀
  letI : Algebra P (R i₀) := ev.toAlgebra
  let dP := piFD df
  let pkgS := dP.Q.bcPkg ev
  let B : M →ₗ[P] M →ₗ[P] P :=
    { toFun := fun a =>
        { toFun := fun b i => (df i).Q.B (a i) (b i)
          map_add' := fun _ _ => funext fun _ => map_add _ _ _
          map_smul' := fun r b => funext fun i => by
            change (df i).Q.B (a i) (r i • b i) = r i * (df i).Q.B (a i) (b i)
            rw [map_smul, smul_eq_mul] }
      map_add' := fun a₁ a₂ => LinearMap.ext fun b => funext fun i => by
        change (df i).Q.B (a₁ i + a₂ i) (b i) = (df i).Q.B (a₁ i) (b i) + (df i).Q.B (a₂ i) (b i)
        rw [map_add, LinearMap.add_apply]
      map_smul' := fun r a => LinearMap.ext fun b => funext fun i => by
        change (df i).Q.B (r i • a i) (b i) = r i * (df i).Q.B (a i) (b i)
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul] }
  have hex_eP : ∃ eP : dP.Q.Mod ≃ₗ[P] M, (∀ a b, dP.Q.B a b = B (eP a) (eP b)) ∧
      eP dP.s = (fun i => (df i).s) ∧
      eP dP.m = (fun i => (df i).m) := by
    dsimp only [dP, piFD]
    exact ⟨(IQ.mkOfMod M B _ _ _).2, fun _ _ => rfl, LinearEquiv.apply_symm_apply _ _, LinearEquiv.apply_symm_apply _ _⟩
  let eP : dP.Q.Mod ≃ₗ[P] M := Classical.choose hex_eP
  have heP_B := (Classical.choose_spec hex_eP).1
  have heP_s := (Classical.choose_spec hex_eP).2.1
  have heP_m := (Classical.choose_spec hex_eP).2.2
  let toMi : (R i₀ ⊗[P] M) →ₗ[R i₀] (df i₀).Q.Mod :=
    { toFun := TensorProduct.lift (R := P)
        { toFun := fun r =>
            ({ toFun := fun a => r • a i₀
               map_add' := fun a b => smul_add r (a i₀) (b i₀)
               map_smul' := fun p a => by
                 change r • (p i₀ • a i₀) = p i₀ • (r • a i₀)
                 exact smul_comm r (p i₀) (a i₀) } : M →ₗ[P] (df i₀).Q.Mod)
          map_add' := fun r₁ r₂ => LinearMap.ext fun a => add_smul r₁ r₂ (a i₀)
          map_smul' := fun p r => LinearMap.ext fun a => mul_smul (p i₀) r (a i₀) }
      map_add' := map_add _
      map_smul' := fun r z => by
        simp only [RingHom.id_apply]
        refine TensorProduct.induction_on z (by rw [smul_zero, map_zero, smul_zero])
          (fun r₁ a => mul_smul r r₁ (a i₀))
          (fun a b ha hb => by rw [smul_add, map_add, map_add, smul_add, ha, hb]) }
  let sing : (df i₀).Q.Mod → M := fun c j => if h : j = i₀ then h ▸ c else 0
  let fromMi : (df i₀).Q.Mod →ₗ[R i₀] (R i₀ ⊗[P] M) :=
    { toFun := fun c => (1 : R i₀) ⊗ₜ[P] sing c
      map_add' := fun c₁ c₂ => by
        have hs : sing (c₁ + c₂) = sing c₁ + sing c₂ := by
          ext j; rw [Pi.add_apply]; dsimp only [sing]
          by_cases h : j = i₀
          · subst h; simp only [dif_pos]
          · simp only [dif_neg h, add_zero]
        rw [hs, TensorProduct.tmul_add]
      map_smul' := fun r c => by
        let pr : P := fun j => if h : j = i₀ then h ▸ r else 0
        have hs : sing (r • c) = pr • sing c := by
          ext j; change sing (r • c) j = pr j • sing c j; dsimp only [sing, pr]
          by_cases h : j = i₀
          · subst h; simp only [dif_pos]
          · simp only [dif_neg h, smul_zero]
        rw [RingHom.id_apply, hs, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        congr 1; change pr i₀ * 1 = r * 1; dsimp only [pr]; rw [dif_pos rfl] }
  have hleft : Function.LeftInverse fromMi toMi := fun z =>
    TensorProduct.induction_on z (by simp)
      (fun r a => by
        change (1 : R i₀) ⊗ₜ[P] sing (r • a i₀) = r ⊗ₜ[P] a
        let pr : P := fun j => if h : j = i₀ then h ▸ r else 0
        have hsr : sing (r • a i₀) = pr • a := by
          ext j; change sing (r • a i₀) j = pr j • a j; dsimp only [sing, pr]
          by_cases h : j = i₀
          · subst h; simp only [dif_pos]
          · simp only [dif_neg h, zero_smul]
        rw [hsr, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        congr 1; change pr i₀ * 1 = r; dsimp only [pr]; rw [dif_pos rfl, mul_one])
      (fun a b ha hb => by rw [map_add, map_add, ha, hb])
  have hright : Function.RightInverse fromMi toMi := fun c => by
    change (1 : R i₀) • sing c i₀ = c; simp [sing]
  let eMi : (R i₀ ⊗[P] M) ≃ₗ[R i₀] (df i₀).Q.Mod :=
    { toLinearMap := toMi, invFun := fromMi, left_inv := hleft, right_inv := hright }
  refine { e := pkgS.2.trans ((eP.baseChange P (R i₀) dP.Q.Mod M).trans eMi)
           map_B := fun u v => ?_
           map_s := ?_
           map_m := ⟨0, ?_⟩ }
  · change (df i₀).Q.B (toMi ((eP.baseChange P (R i₀) dP.Q.Mod M) (pkgS.2 u)))
      (toMi ((eP.baseChange P (R i₀) dP.Q.Mod M) (pkgS.2 v))) =
      bcBil ev dP.Q.B (pkgS.2 u) (pkgS.2 v)
    refine TensorProduct.induction_on (pkgS.2 u) (by simp)
      (fun r₁ a => TensorProduct.induction_on (pkgS.2 v) (by simp)
        (fun r₂ b => by
          rw [bcBil_t, heP_B]
          change (df i₀).Q.B (r₁ • (eP a) i₀) (r₂ • (eP b) i₀) = r₁ * r₂ * (df i₀).Q.B ((eP a) i₀) ((eP b) i₀)
          rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]; ring)
        (fun a b ha hb => by simp only [map_add, LinearMap.add_apply, ha, hb]))
      (fun a b ha hb => by simp only [map_add, LinearMap.add_apply, ha, hb])
  · change toMi ((eP.baseChange P (R i₀) dP.Q.Mod M) (pkgS.2 (pkgS.2.symm ((1 : R i₀) ⊗ₜ dP.s)))) = (df i₀).s
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.baseChange_tmul]
    change (1 : R i₀) • (eP dP.s) i₀ = (df i₀).s
    rw [heP_s, one_smul]
  · rw [smul_zero, sub_eq_zero]
    change toMi ((eP.baseChange P (R i₀) dP.Q.Mod M) (pkgS.2 (pkgS.2.symm ((1 : R i₀) ⊗ₜ dP.m)))) = (df i₀).m
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.baseChange_tmul]
    change (1 : R i₀) • (eP dP.m) i₀ = (df i₀).m
    rw [heP_m, one_smul]
private lemma picosm {m : ℕ} {R : Fin m → Type u} [∀ i, CommRing (R i)] {M : Type u} [AddCommGroup M] [Module (∀ i, R i) M] (i : Fin m) (sing : R i → ∀ j, R j)
    (hs1 : ∀ (c : ∀ j, R j) (r : R i), sing (c i * r) = c * sing r)
    (hs2 : ∀ r : R i, sing 1 * sing r = sing r)
    (col : (letI := (Pi.evalRingHom R i).toAlgebra; R i ⊗[∀ j, R j] M) →+ M)
    (hcol : letI := (Pi.evalRingHom R i).toAlgebra; ∀ (r : R i) (b : M), col (r ⊗ₜ b) = sing r • b)
    (c : ∀ j, R j)
    (w : (letI := (Pi.evalRingHom R i).toAlgebra; R i ⊗[∀ j, R j] M)) :
    letI := (Pi.evalRingHom R i).toAlgebra
    col (c i • w) = c • (sing 1 • col w) := by
  letI : Algebra (∀ j, R j) (R i) := (Pi.evalRingHom R i).toAlgebra
  refine TensorProduct.induction_on w
    (by rw [smul_zero, col.map_zero, smul_zero, smul_zero])
    (fun r b => by
      rw [TensorProduct.smul_tmul', smul_eq_mul, hcol, hcol, ← mul_smul (sing 1), hs2, ← mul_smul c, hs1])
    (fun u v hu hv => by rw [smul_add, col.map_add, col.map_add, smul_add, smul_add, hu, hv])
private def pi_sing {m : ℕ} {R : Fin m → Type u} [∀ i, CommRing (R i)] (i : Fin m) (r : R i) :
    ∀ j : Fin m, R j := fun j => if hij : j = i then hij ▸ r else 0
private lemma pisiad {m : ℕ} {R : Fin m → Type u} [∀ i, CommRing (R i)] (i : Fin m)
    (a b : R i) : pi_sing i (a + b) = pi_sing i a + pi_sing i b := by
  ext j; rw [Pi.add_apply]; dsimp only [pi_sing]; by_cases hj : j = i
  · subst hj; simp only [dif_pos]
  · rw [dif_neg hj, dif_neg hj, dif_neg hj, add_zero]
private lemma pisimu {m : ℕ} {R : Fin m → Type u} [∀ i, CommRing (R i)] (i : Fin m)
    (p : ∀ j, R j) (r : R i) : pi_sing i (p i * r) = p * pi_sing i r := by
  ext j; rw [Pi.mul_apply]; dsimp only [pi_sing]; by_cases hj : j = i
  · subst hj; simp only [dif_pos]
  · rw [dif_neg hj, dif_neg hj, mul_zero]
private lemma pision {m : ℕ} {R : Fin m → Type u} [∀ i, CommRing (R i)] :
    ∑ i : Fin m, pi_sing (R := R) i 1 = 1 := by
  ext j; rw [Finset.sum_apply]
  have ht : ∀ i : Fin m, pi_sing (R := R) i 1 j = if j = i then 1 else 0 := fun i => by
    dsimp only [pi_sing]; by_cases hj : j = i
    · subst hj; simp
    · rw [dif_neg hj, if_neg hj]
  simp only [ht, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; rfl
private lemma pi_mkFI {m : ℕ} {R : Fin m → Type u} [∀ i, CommRing (R i)] (d₁ d₂ : FD (∀ i : Fin m, R i)) (α : ∀ i : Fin m, FIso (d₁.baseChange (Pi.evalRingHom R i)) (d₂.baseChange (Pi.evalRingHom R i)))
    (col : ∀ i : Fin m,
      (letI := (Pi.evalRingHom R i).toAlgebra; R i ⊗[∀ j, R j] d₂.Q.Mod) →ₗ[∀ j, R j] d₂.Q.Mod)
    (hcol_t : ∀ (i : Fin m) (r : R i) (b : d₂.Q.Mod),
      letI := (Pi.evalRingHom R i).toAlgebra; col i (r ⊗ₜ b) = pi_sing i r • b)
    (fP : d₁.Q.Mod →ₗ[∀ i, R i] d₂.Q.Mod) (gP : d₂.Q.Mod →ₗ[∀ i, R i] d₁.Q.Mod)
    (hgf : Function.LeftInverse gP fP) (hfg : Function.RightInverse gP fP)
    (hproj : ∀ (i : Fin m) (a : d₁.Q.Mod),
      letI := (Pi.evalRingHom R i).toAlgebra
      pi_sing (R := R) i 1 • fP a = col i ((d₂.Q.bcPkg (Pi.evalRingHom R i)).2
        ((α i).e ((d₁.Q.bcPkg (Pi.evalRingHom R i)).2.symm ((1 : R i) ⊗ₜ a)))))
    (htmul : ∀ (i : Fin m) (a : d₁.Q.Mod),
      letI := (Pi.evalRingHom R i).toAlgebra
      ((1 : R i) ⊗ₜ[∀ j, R j] fP a : R i ⊗[∀ j, R j] d₂.Q.Mod) = (d₂.Q.bcPkg (Pi.evalRingHom R i)).2
          ((α i).e ((d₁.Q.bcPkg (Pi.evalRingHom R i)).2.symm ((1 : R i) ⊗ₜ a)))) :
    Nonempty (FIso d₁ d₂) := by
  have hs_sum : ∀ b : d₂.Q.Mod, b = ∑ i : Fin m, pi_sing (R := R) i 1 • b := fun b =>
    (by rw [pision, one_smul] : (∑ i : Fin m, pi_sing (R := R) i 1) • b = b).symm.trans
      (by rw [Finset.sum_smul])
  have hB_i : ∀ (i : Fin m) (u v : d₁.Q.Mod), (d₂.Q.B (fP u) (fP v)) i = (d₁.Q.B u v) i :=
    fun i u v => by
      letI : Algebra (∀ j, R j) (R i) := (Pi.evalRingHom R i).toAlgebra
      let p₁ := d₁.Q.bcPkg (Pi.evalRingHom R i)
      have hm := (α i).map_B (p₁.2.symm ((1 : R i) ⊗ₜ u)) (p₁.2.symm ((1 : R i) ⊗ₜ v))
      have hl : bcBil (Pi.evalRingHom R i) d₂.Q.B
          ((1 : R i) ⊗ₜ fP u) ((1 : R i) ⊗ₜ fP v) = (d₂.Q.B (fP u) (fP v)) i := by
        rw [bcBil_t, one_mul, one_mul]; rfl
      have hr : bcBil (Pi.evalRingHom R i) d₁.Q.B
          (p₁.2 (p₁.2.symm ((1 : R i) ⊗ₜ u))) (p₁.2 (p₁.2.symm ((1 : R i) ⊗ₜ v))) =
          (d₁.Q.B u v) i :=
        (congr_arg₂ (fun x y => bcBil (Pi.evalRingHom R i) d₁.Q.B x y)
          (p₁.2.apply_symm_apply _) (p₁.2.apply_symm_apply _)).trans
          (by rw [bcBil_t, one_mul, one_mul]; rfl)
      exact hl.symm.trans ((congr_arg₂ (fun x y => bcBil _ d₂.Q.B x y)
        (htmul i u).symm (htmul i v).symm).symm.trans (hm.trans hr))
  have hw_all : ∀ i : Fin m, ∃ wi : d₂.Q.Mod,
      pi_sing (R := R) i 1 • (fP d₁.m - d₂.m) = d₂.Q.B d₂.s d₂.s • (pi_sing (R := R) i 1 • wi) := fun i => by
    letI : Algebra (∀ j, R j) (R i) := (Pi.evalRingHom R i).toAlgebra
    rcases (α i).map_m with ⟨wS, hwS⟩
    let p₂i := d₂.Q.bcPkg (Pi.evalRingHom R i)
    refine ⟨col i (p₂i.2 wS), ?_⟩
    have hc1 := leq_ssm p₂i.2 hwS
    rw [d₂.bc_Bs (Pi.evalRingHom R i)] at hc1
    have hc : col i (p₂i.2 ((α i).e (d₁.baseChange (Pi.evalRingHom R i)).m)) - col i (p₂i.2 (d₂.baseChange (Pi.evalRingHom R i)).m) =
        col i ((d₂.Q.B d₂.s d₂.s) i • p₂i.2 wS) :=
      ((col i).map_sub _ _).symm.trans (congr_arg (col i) hc1)
    have hR : col i (p₂i.2 (d₂.baseChange (Pi.evalRingHom R i)).m) = pi_sing (R := R) i 1 • d₂.m := (congr_arg (col i) (d₂.bc_m (Pi.evalRingHom R i))).trans (hcol_t i 1 d₂.m)
    have hs2 : ∀ r : R i, pi_sing (R := R) i 1 * pi_sing (R := R) i r = pi_sing (R := R) i r := fun r =>
      (pisimu i (pi_sing (R := R) i 1) r).symm.trans
        (by change pi_sing i ((if h : i = i then h ▸ (1 : R i) else 0) * r) = _; rw [dif_pos rfl, one_mul])
    have hRHS := picosm i (pi_sing i) (fun c r => pisimu i c r) hs2
      (col i).toAddMonoidHom (hcol_t i) (d₂.Q.B d₂.s d₂.s) (p₂i.2 wS)
    rw [smul_sub, hproj i d₁.m, ← hR]; exact hc.trans hRHS
  choose wf hwf using hw_all
  refine ⟨{
    e := { toLinearMap := fP, invFun := gP, left_inv := hgf, right_inv := hfg }
    map_B := fun u v => funext fun i => hB_i i u v
    map_s := (hs_sum (fP d₁.s)).trans ((Finset.sum_congr rfl fun i _ => by
      rw [hproj i d₁.s]
      letI : Algebra (∀ j, R j) (R i) := (Pi.evalRingHom R i).toAlgebra
      exact (congr_arg (fun z => col i ((d₂.Q.bcPkg (Pi.evalRingHom R i)).2 z))
        (α i).map_s).trans ((congr_arg (col i)
          (d₂.bc_s (Pi.evalRingHom R i))).trans (hcol_t i 1 d₂.s))).trans
      (hs_sum d₂.s).symm)
    map_m := ⟨∑ i : Fin m, pi_sing (R := R) i 1 • wf i, (hs_sum (fP d₁.m - d₂.m)).trans
        ((Finset.sum_congr rfl fun i _ => hwf i).trans Finset.smul_sum.symm)⟩ }⟩
lemma af_pi {m : ℕ} {R : Fin m → Type u} [∀ i, CommRing (R i)] {y₁ y₂ : AF (∀ i : Fin m, R i)} (hy : ∀ i : Fin m, AF.map (Pi.evalRingHom R i) y₁ =
      AF.map (Pi.evalRingHom R i) y₂) : y₁ = y₂ := by
  classical
  refine Quotient.inductionOn₂ y₁ y₂ (fun d₁ d₂ h => ?_) hy
  let P : Type u := ∀ i : Fin m, R i
  let α : ∀ i : Fin m, FIso (d₁.baseChange (Pi.evalRingHom R i))
      (d₂.baseChange (Pi.evalRingHom R i)) := fun i => Classical.choice (Quotient.exact (h i))
  let sing : ∀ i : Fin m, R i → P := pi_sing
  have hsing_add : ∀ i a b, sing i (a + b) = sing i a + sing i b := pisiad
  have hsing_mul : ∀ (i : Fin m) (p : P) (r : R i), sing i (p i * r) = p * sing i r := pisimu
  have hsing_one : ∑ i : Fin m, sing i 1 = (1 : P) := pision
  let collapse : ∀ (N : Type u) [AddCommGroup N] [Module P N] (i : Fin m),
      (letI := (Pi.evalRingHom R i).toAlgebra; R i ⊗[P] N) →ₗ[P] N := fun N _ _ i => by
    letI : Algebra P (R i) := (Pi.evalRingHom R i).toAlgebra
    exact TensorProduct.lift
      { toFun := fun r =>
          { toFun := fun n => sing i r • n
            map_add' := fun a b => smul_add _ a b
            map_smul' := fun p a => smul_comm (sing i r) p a }
        map_add' := fun a b => LinearMap.ext fun n => by
          change sing i (a + b) • n = sing i a • n + sing i b • n; rw [hsing_add, add_smul]
        map_smul' := fun p r => LinearMap.ext fun n => by
          change sing i (p i * r) • n = p • (sing i r • n); rw [hsing_mul, mul_smul] }
  let step : ∀ i : Fin m, d₁.Q.Mod →ₗ[P] d₂.Q.Mod := fun i =>
    { toFun := fun a =>
        letI : Algebra P (R i) := (Pi.evalRingHom R i).toAlgebra
        collapse d₂.Q.Mod i ((d₂.Q.bcPkg (Pi.evalRingHom R i)).2
          ((α i).e ((d₁.Q.bcPkg (Pi.evalRingHom R i)).2.symm ((1 : R i) ⊗ₜ[P] a))))
      map_add' := fun a b => by
        letI : Algebra P (R i) := (Pi.evalRingHom R i).toAlgebra
        let p₁ := d₁.Q.bcPkg (Pi.evalRingHom R i)
        let p₂ := d₂.Q.bcPkg (Pi.evalRingHom R i)
        let f : R i ⊗[P] d₁.Q.Mod →+ d₂.Q.Mod := (collapse d₂.Q.Mod i).toAddMonoidHom.comp
            (p₂.2.toLinearMap.toAddMonoidHom.comp
              ((α i).e.toLinearMap.toAddMonoidHom.comp p₁.2.symm.toLinearMap.toAddMonoidHom))
        change f ((1 : R i) ⊗ₜ[P] (a + b)) = f ((1 : R i) ⊗ₜ[P] a) + f ((1 : R i) ⊗ₜ[P] b)
        rw [TensorProduct.tmul_add, f.map_add]
      map_smul' := fun p a => by
        letI : Algebra P (R i) := (Pi.evalRingHom R i).toAlgebra
        dsimp only [RingHom.id_apply]
        have htm : ((1 : R i) ⊗ₜ[P] (p • a) : R i ⊗[P] d₁.Q.Mod) = p i • ((1 : R i) ⊗ₜ[P] a) :=
          by rw [TensorProduct.tmul_smul]; rfl
        have hcol : ∀ w : R i ⊗[P] d₂.Q.Mod,
            collapse d₂.Q.Mod i (p i • w) = p • collapse d₂.Q.Mod i w := fun w =>
          TensorProduct.induction_on w (by rw [smul_zero, map_zero, smul_zero])
            (fun r b => by
              change sing i (p i * r) • b = p • (sing i r • b); rw [hsing_mul, mul_smul])
            (fun u v hu hv => by rw [smul_add, map_add, map_add, smul_add, hu, hv])
        let p₁ := d₁.Q.bcPkg (Pi.evalRingHom R i)
        let p₂ := d₂.Q.bcPkg (Pi.evalRingHom R i)
        let f : (R i ⊗[P] d₁.Q.Mod) →ₗ[R i] (R i ⊗[P] d₂.Q.Mod) := p₂.2.toLinearMap.comp ((α i).e.toLinearMap.comp p₁.2.symm.toLinearMap)
        change collapse d₂.Q.Mod i (f ((1 : R i) ⊗ₜ[P] (p • a))) = p • collapse d₂.Q.Mod i (f ((1 : R i) ⊗ₜ[P] a))
        rw [htm, f.map_smul, hcol] }
  let invStep : ∀ i : Fin m, d₂.Q.Mod →ₗ[P] d₁.Q.Mod := fun i =>
    { toFun := fun b =>
        letI : Algebra P (R i) := (Pi.evalRingHom R i).toAlgebra
        collapse d₁.Q.Mod i ((d₁.Q.bcPkg (Pi.evalRingHom R i)).2
          ((α i).e.symm ((d₂.Q.bcPkg (Pi.evalRingHom R i)).2.symm ((1 : R i) ⊗ₜ[P] b))))
      map_add' := fun a b => by
        letI : Algebra P (R i) := (Pi.evalRingHom R i).toAlgebra
        let p₁ := d₁.Q.bcPkg (Pi.evalRingHom R i)
        let p₂ := d₂.Q.bcPkg (Pi.evalRingHom R i)
        let f : R i ⊗[P] d₂.Q.Mod →+ d₁.Q.Mod := (collapse d₁.Q.Mod i).toAddMonoidHom.comp
            (p₁.2.toLinearMap.toAddMonoidHom.comp
              ((α i).e.symm.toLinearMap.toAddMonoidHom.comp p₂.2.symm.toLinearMap.toAddMonoidHom))
        change f ((1 : R i) ⊗ₜ[P] (a + b)) = f ((1 : R i) ⊗ₜ[P] a) + f ((1 : R i) ⊗ₜ[P] b)
        rw [TensorProduct.tmul_add, f.map_add]
      map_smul' := fun p b => by
        letI : Algebra P (R i) := (Pi.evalRingHom R i).toAlgebra
        dsimp only [RingHom.id_apply]
        have htm : ((1 : R i) ⊗ₜ[P] (p • b) : R i ⊗[P] d₂.Q.Mod) = p i • ((1 : R i) ⊗ₜ[P] b) :=
          by rw [TensorProduct.tmul_smul]; rfl
        have hcol : ∀ w : R i ⊗[P] d₁.Q.Mod,
            collapse d₁.Q.Mod i (p i • w) = p • collapse d₁.Q.Mod i w := fun w =>
          TensorProduct.induction_on w (by rw [smul_zero, map_zero, smul_zero])
            (fun r a => by
              change sing i (p i * r) • a = p • (sing i r • a); rw [hsing_mul, mul_smul])
            (fun u v hu hv => by rw [smul_add, map_add, map_add, smul_add, hu, hv])
        let p₁ := d₁.Q.bcPkg (Pi.evalRingHom R i)
        let p₂ := d₂.Q.bcPkg (Pi.evalRingHom R i)
        let f : (R i ⊗[P] d₂.Q.Mod) →ₗ[R i] (R i ⊗[P] d₁.Q.Mod) := p₁.2.toLinearMap.comp ((α i).e.symm.toLinearMap.comp p₂.2.symm.toLinearMap)
        change collapse d₁.Q.Mod i (f ((1 : R i) ⊗ₜ[P] (p • b))) = p • collapse d₁.Q.Mod i (f ((1 : R i) ⊗ₜ[P] b))
        rw [htm, f.map_smul, hcol] }
  let fP : d₁.Q.Mod →ₗ[P] d₂.Q.Mod := ∑ i : Fin m, step i
  let gP : d₂.Q.Mod →ₗ[P] d₁.Q.Mod := ∑ i : Fin m, invStep i
  have hsing_orth : ∀ i j : Fin m, i ≠ j → ∀ (r : R i) (r' : R j),
      sing j r' * sing i r = 0 := fun i j hij r r' => by
    ext l; rw [Pi.mul_apply, Pi.zero_apply]; dsimp only [sing, pi_sing]
    by_cases hlj : l = j
    · rw [dif_neg (show l ≠ i from fun h => hij (h.symm.trans hlj)), mul_zero]
    · rw [dif_neg hlj, zero_mul]
  have hcol_tmul : ∀ (N : Type u) [AddCommGroup N] [Module P N] (i : Fin m),
      letI : Algebra P (R i) := (Pi.evalRingHom R i).toAlgebra
      ∀ w : R i ⊗[P] N, (1 : R i) ⊗ₜ[P] collapse N i w = w := fun N _ _ i => by
    letI : Algebra P (R i) := (Pi.evalRingHom R i).toAlgebra
    intro w; refine TensorProduct.induction_on w (by rw [map_zero, TensorProduct.tmul_zero])
      (fun r n => by
        change (1 : R i) ⊗ₜ[P] (sing i r • n) = r ⊗ₜ[P] n
        rw [← TensorProduct.smul_tmul]
        have hs : (sing i r : P) • (1 : R i) = r := by
          change sing i r i * 1 = r; rw [mul_one]; dsimp only [sing, pi_sing]; rw [dif_pos rfl]
        rw [hs])
      (fun u v hu hv => by rw [map_add, TensorProduct.tmul_add, hu, hv])
  have hstep_proj : ∀ (i : Fin m) (a : d₁.Q.Mod),
      sing i 1 • fP a = step i a := fun i a => by
    simp only [fP, LinearMap.sum_apply, Finset.smul_sum]
    rw [Finset.sum_eq_single i]
    · letI : Algebra P (R i) := (Pi.evalRingHom R i).toAlgebra
      have : ∀ w : R i ⊗[P] d₂.Q.Mod,
          sing i 1 • collapse d₂.Q.Mod i w = collapse d₂.Q.Mod i w := fun w =>
        TensorProduct.induction_on w (by rw [map_zero, smul_zero])
          (fun r b => by
            change sing i 1 • (sing i r • b) = sing i r • b
            rw [← mul_smul]
            have hm : sing i 1 * sing i r = sing i r := by
              ext l; rw [Pi.mul_apply]; dsimp only [sing, pi_sing]; by_cases hl : l = i
              · subst hl; simp only [dif_pos, one_mul]
              · simp only [dif_neg hl, zero_mul]
            rw [hm])
          (fun u v hu hv => by rw [map_add, smul_add, hu, hv])
      exact this _
    · intro j _ hji
      letI : Algebra P (R j) := (Pi.evalRingHom R j).toAlgebra
      have : ∀ w : R j ⊗[P] d₂.Q.Mod, sing i 1 • collapse d₂.Q.Mod j w = 0 := fun w =>
        TensorProduct.induction_on w (by rw [map_zero, smul_zero])
          (fun r b => by
            change sing i 1 • (sing j r • b) = 0
            rw [← mul_smul, hsing_orth j i hji r 1, zero_smul])
          (fun u v hu hv => by rw [map_add, smul_add, hu, hv, add_zero])
      exact this _
    · intro h; exact absurd (Finset.mem_univ i) h
  have htmul_fP : ∀ (i : Fin m) (a : d₁.Q.Mod),
      (letI : Algebra P (R i) := (Pi.evalRingHom R i).toAlgebra
       ((1 : R i) ⊗ₜ[P] fP a : R i ⊗[P] d₂.Q.Mod) = (d₂.Q.bcPkg (Pi.evalRingHom R i)).2
           ((α i).e ((d₁.Q.bcPkg (Pi.evalRingHom R i)).2.symm ((1 : R i) ⊗ₜ[P] a)))) :=
    fun i a => by
      letI : Algebra P (R i) := (Pi.evalRingHom R i).toAlgebra
      have h1 : ((1 : R i) ⊗ₜ[P] fP a : R i ⊗[P] d₂.Q.Mod) =
          (1 : R i) ⊗ₜ[P] (sing i 1 • fP a) := by
        rw [← TensorProduct.smul_tmul]
        have hs : (sing i 1 : P) • (1 : R i) = 1 := by
          change sing i 1 i * 1 = 1; dsimp only [sing, pi_sing]; rw [dif_pos rfl, mul_one]
        rw [hs]
      rw [h1, hstep_proj i a]; exact hcol_tmul d₂.Q.Mod i _
  have hgf : Function.LeftInverse gP fP := fun a => by
    simp only [gP, LinearMap.sum_apply]
    have ht : ∀ i : Fin m, invStep i (fP a) = sing i 1 • a := fun i => by
      letI : Algebra P (R i) := (Pi.evalRingHom R i).toAlgebra
      change collapse d₁.Q.Mod i
        ((d₁.Q.bcPkg (Pi.evalRingHom R i)).2 ((α i).e.symm
          ((d₂.Q.bcPkg (Pi.evalRingHom R i)).2.symm ((1 : R i) ⊗ₜ[P] fP a)))) = _
      let p₁ := d₁.Q.bcPkg (Pi.evalRingHom R i)
      let p₂ := d₂.Q.bcPkg (Pi.evalRingHom R i)
      have hmid : p₁.2 ((α i).e.symm (p₂.2.symm ((1 : R i) ⊗ₜ[P] fP a))) = (1 : R i) ⊗ₜ[P] a :=
        (congr_arg (fun z => p₁.2 ((α i).e.symm (p₂.2.symm z))) (htmul_fP i a)).trans
          ((congr_arg (fun z => p₁.2 ((α i).e.symm z)) (p₂.2.symm_apply_apply _)).trans ((congr_arg p₁.2 ((α i).e.symm_apply_apply _)).trans (p₁.2.apply_symm_apply _)))
      exact congr_arg (collapse d₁.Q.Mod i) hmid
    simp only [ht, ← Finset.sum_smul, hsing_one, one_smul]
  have hfg : Function.RightInverse gP fP := fun b => by
    have hsum : ∀ b' : d₂.Q.Mod, b' = ∑ i : Fin m, sing i 1 • b' := fun b' => by
      rw [← Finset.sum_smul, hsing_one, one_smul]
    refine (hsum (fP (gP b))).trans ((Finset.sum_congr rfl fun i _ => ?_).trans (hsum b).symm)
    rw [hstep_proj i (gP b)]
    letI : Algebra P (R i) := (Pi.evalRingHom R i).toAlgebra
    have htg : ((1 : R i) ⊗ₜ[P] gP b : R i ⊗[P] d₁.Q.Mod) = (d₁.Q.bcPkg (Pi.evalRingHom R i)).2
          ((α i).e.symm ((d₂.Q.bcPkg (Pi.evalRingHom R i)).2.symm ((1 : R i) ⊗ₜ[P] b))) := by
      simp only [gP, LinearMap.sum_apply, TensorProduct.tmul_sum]
      rw [Finset.sum_eq_single i]
      · exact hcol_tmul d₁.Q.Mod i _
      · intro j _ hji
        letI algj : Algebra P (R j) := (Pi.evalRingHom R j).toAlgebra
        let algI : Algebra P (R i) := (Pi.evalRingHom R i).toAlgebra
        have : ∀ w : R j ⊗[P] d₁.Q.Mod, @TensorProduct.tmul P _ (R i) d₁.Q.Mod _ _ algI.toModule _ 1 (collapse d₁.Q.Mod j w) =
              0 := fun w =>
          TensorProduct.induction_on w
            (by rw [map_zero]; exact @TensorProduct.tmul_zero P _ (R i) d₁.Q.Mod _ _ algI.toModule _ 1)
            (fun r a => by
              letI := (Pi.evalRingHom R i).toAlgebra
              change (1 : R i) ⊗ₜ[P] (sing j r • a) = 0
              rw [← TensorProduct.smul_tmul]
              have hz : (sing j r : P) • (1 : R i) = 0 := by
                change sing j r i * 1 = 0; dsimp only [sing, pi_sing]; rw [dif_neg hji.symm, zero_mul]
              rw [hz, TensorProduct.zero_tmul])
            (fun u v hu hv => by
              rw [map_add]; letI := (Pi.evalRingHom R i).toAlgebra
              rw [TensorProduct.tmul_add, hu, hv, add_zero])
        exact this _
      · intro h; exact absurd (Finset.mem_univ i) h
    change collapse d₂.Q.Mod i _ = _
    let p₁ := d₁.Q.bcPkg (Pi.evalRingHom R i)
    let p₂ := d₂.Q.bcPkg (Pi.evalRingHom R i)
    have hmid : p₂.2 ((α i).e (p₁.2.symm ((1 : R i) ⊗ₜ[P] gP b))) = (1 : R i) ⊗ₜ[P] b :=
      (congr_arg (fun z => p₂.2 ((α i).e (p₁.2.symm z))) htg).trans
        ((congr_arg (fun z => p₂.2 ((α i).e z)) (p₁.2.symm_apply_apply _)).trans ((congr_arg p₂.2 ((α i).e.apply_symm_apply _)).trans (p₂.2.apply_symm_apply _)))
    exact congr_arg (collapse d₂.Q.Mod i) hmid
  exact Quotient.sound (pi_mkFI d₁ d₂ α (collapse d₂.Q.Mod) (fun _ _ _ => rfl)
    fP gP hgf hfg hstep_proj htmul_fP)
private lemma loidev {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] (x : R) (xinv : Localization.Away x) {B : Type u} [CommRing B] [Algebra R B]
    (L : Localization.Away x →+* B) (hL : ∀ r, L (algebraMap R _ r) = algebraMap R _ r)
    (f : B →+ A) (e : A) (hfe : ∀ b, f b * e = f b)
    (hfm : ∀ b₁ b₂, f (b₁ * b₂) = f b₁ * f b₂)
    (hfa : ∀ r, f (algebraMap R B r) = algebraMap R A r * e)
    (emb : Localization.Away x → A)
    (hemb_inv : ∀ n : ℕ, (algebraMap R A (x ^ n) * e) * emb (xinv ^ n) = e)
    (hemb_mk : ∀ (r : R) (n : ℕ), (algebraMap R A r * e) * emb (xinv ^ n) =
        emb (IsLocalization.mk' (Localization.Away x) r (⟨x ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers x)))
    (a : Localization.Away x) : f (L a) = emb a := by
  rcases IsLocalization.exists_mk'_eq (Submonoid.powers x) a with ⟨r, ⟨_, n, rfl⟩, rfl⟩
  let sn : Submonoid.powers x := ⟨x ^ n, ⟨n, rfl⟩⟩
  have hmk : L (IsLocalization.mk' _ r sn) * algebraMap R B (x ^ n) = algebraMap R B r := by
    rw [← hL (x ^ n), ← map_mul, IsLocalization.mk'_spec, hL]
  have hmul : f (L (IsLocalization.mk' _ r sn)) * (algebraMap R A (x ^ n) * e) =
      algebraMap R A r * e := by
    rw [← hfa, ← hfa, ← hfm, hmk]
  have h1 := congr_arg (fun z => z * emb (xinv ^ n)) hmul
  rw [mul_assoc, hemb_inv n, hfe, hemb_mk r n] at h1
  exact h1
private lemma pire {R : Type u} [CommRing R] {m : ℕ} (g : Fin m → R) :
    let S : Type u := ∀ i : Fin m, Localization.Away (g i)
    let eqv : Fin (m * m) ≃ Fin m × Fin m := finProdFinEquiv.symm
    let T : Type u := ∀ k : Fin (m * m), Localization.Away (g (eqv k).1 * g (eqv k).2)
    ∀ (L₁ : ∀ i j : Fin m, Localization.Away (g i) →+* Localization.Away (g i * g j))
      (L₂ : ∀ i j : Fin m, Localization.Away (g j) →+* Localization.Away (g i * g j)),
      (∀ i j r, L₁ i j (algebraMap R _ r) = algebraMap R _ r) →
      (∀ i j r, L₂ i j (algebraMap R _ r) = algebraMap R _ r) →
      ∀ (ψ : (S ⊗[R] S) →+* T), (∀ (s₁ s₂ : S) (k : Fin (m * m)), ψ (s₁ ⊗ₜ[R] s₂) k = L₁ (eqv k).1 (eqv k).2 (s₁ (eqv k).1) * L₂ (eqv k).1 (eqv k).2 (s₂ (eqv k).2)) →
        ∃ χ : T →+* S ⊗[R] S, χ.comp ψ = RingHom.id (S ⊗[R] S) := by
  intro S eqv T L₁ L₂ hL₁_alg hL₂_alg ψ hψ_tmul
  let φ : R →+* S := algebraMap R S
  let sing : ∀ i : Fin m, Localization.Away (g i) → S :=
    fun i a j => if h : j = i then h ▸ a else 0
  have hsing_mul : ∀ i a b, sing i a * sing i b = sing i (a * b) := fun i a b => by
    ext j; rw [Pi.mul_apply]; dsimp only [sing, pi_sing]; by_cases h : j = i
    · subst h; simp only [dif_pos]
    · simp only [dif_neg h, zero_mul]
  have hsing_orth : ∀ i j, i ≠ j → ∀ a b, sing i a * sing j b = 0 := fun i j hij a b => by
    ext l; rw [Pi.mul_apply, Pi.zero_apply]; dsimp only [sing, pi_sing]; by_cases h : l = i
    · rw [dif_neg (show l ≠ j from fun h2 => hij (h.symm.trans h2)), mul_zero]
    · rw [dif_neg h, zero_mul]
  have hsing_add : ∀ i a b, sing i (a + b) = sing i a + sing i b := fun i a b => by
    ext j; rw [Pi.add_apply]; dsimp only [sing, pi_sing]; by_cases h : j = i
    · subst h; simp only [dif_pos]
    · rw [dif_neg h, dif_neg h, dif_neg h, add_zero]
  have hsing_sum : ∀ s : S, ∑ i : Fin m, sing i (s i) = s := fun s => by
    ext j; rw [Finset.sum_apply]
    have ht : ∀ i, sing i (s i) j = if j = i then s j else 0 := fun i => by
      dsimp only [sing, pi_sing]; by_cases h : j = i
      · subst h; simp
      · rw [dif_neg h, if_neg h]
    simp only [ht, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  let e : Fin (m * m) → S ⊗[R] S := fun k => sing (eqv k).1 1 ⊗ₜ[R] sing (eqv k).2 1
  have he_mul : ∀ k₁ k₂, e k₁ * e k₂ = if k₁ = k₂ then e k₁ else 0 := fun k₁ k₂ => by
    dsimp only [e]; rw [Algebra.TensorProduct.tmul_mul_tmul]
    by_cases hk : k₁ = k₂
    · subst hk; rw [if_pos rfl, hsing_mul, hsing_mul, one_mul, one_mul]
    · rw [if_neg hk]
      have hne : eqv k₁ ≠ eqv k₂ := fun h => hk (eqv.injective h)
      by_cases h1 : (eqv k₁).1 = (eqv k₂).1
      · have h2 : (eqv k₁).2 ≠ (eqv k₂).2 := fun h2 => hne (Prod.ext h1 h2)
        rw [hsing_orth _ _ h2, TensorProduct.tmul_zero]
      · rw [hsing_orth _ _ h1, TensorProduct.zero_tmul]
  have he_one : ∑ k : Fin (m * m), e k = 1 := by
    calc ∑ k : Fin (m * m), e k
        = ∑ p : Fin m × Fin m, sing p.1 1 ⊗ₜ[R] sing p.2 1 :=
            Fintype.sum_equiv eqv _ _ (fun _ => rfl)
      _ = (∑ i : Fin m, sing i ((1 : S) i)) ⊗ₜ[R] (∑ j : Fin m, sing j ((1 : S) j)) := by
            rw [Fintype.sum_prod_type, TensorProduct.sum_tmul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [TensorProduct.tmul_sum]; rfl
      _ = 1 := by rw [hsing_sum (1 : S)]; rfl
  let ginv : ∀ i : Fin m, Localization.Away (g i) := fun i =>
    ↑(IsLocalization.Away.algebraMap_isUnit (g i) (S := Localization.Away (g i))).unit⁻¹
  have hginv : ∀ i, algebraMap R (Localization.Away (g i)) (g i) * ginv i = 1 := fun i =>
    (IsLocalization.Away.algebraMap_isUnit (g i) (S := Localization.Away (g i))).mul_val_inv
  let corner : ∀ k : Fin (m * m), Type u := fun k =>
    { z : S ⊗[R] S // z * e k = z }
  let χk : ∀ k : Fin (m * m),
      { f : Localization.Away (g (eqv k).1 * g (eqv k).2) →+ S ⊗[R] S //
        f 1 = e k ∧ (∀ a b, f (a * b) = f a * f b) ∧
        (∀ r : R, f (algebraMap R _ r) = algebraMap R (S ⊗[R] S) r * e k) } := fun k => by
    let i := (eqv k).1; let j := (eqv k).2
    let C : Type u := { z : S ⊗[R] S // z * e k = z }
    have hek2 : e k * e k = e k := by rw [he_mul, if_pos rfl]
    letI : CommRing C :=
      { zero := ⟨0, zero_mul _⟩
        one := ⟨e k, hek2⟩
        add := fun a b => ⟨a.1 + b.1, by rw [add_mul, a.2, b.2]⟩
        neg := fun a => ⟨-a.1, by rw [neg_mul a.1 (e k), a.2]⟩
        sub := fun a b => ⟨a.1 - b.1, by rw [sub_mul, a.2, b.2]⟩
        mul := fun a b => ⟨a.1 * b.1, by rw [mul_assoc, b.2]⟩
        nsmul := fun n a => ⟨n • a.1, by rw [nsmul_eq_mul, mul_assoc, a.2, ← nsmul_eq_mul]⟩
        zsmul := fun n a => ⟨n • a.1, by rw [zsmul_eq_mul, mul_assoc, a.2, ← zsmul_eq_mul]⟩
        npow := fun n a => Nat.rec ⟨e k, hek2⟩ (fun _ p => ⟨p.1 * a.1, by rw [mul_assoc, a.2]⟩) n
        add_assoc := fun _ _ _ => Subtype.ext (add_assoc _ _ _)
        zero_add := fun _ => Subtype.ext (zero_add _)
        add_zero := fun _ => Subtype.ext (add_zero _)
        add_comm := fun _ _ => Subtype.ext (add_comm _ _)
        neg_add_cancel := fun _ => Subtype.ext (neg_add_cancel _)
        sub_eq_add_neg := fun _ _ => Subtype.ext (sub_eq_add_neg _ _)
        nsmul_zero := fun _ => Subtype.ext (zero_nsmul _)
        nsmul_succ := fun n a => Subtype.ext (succ_nsmul a.1 n)
        zsmul_zero' := fun _ => Subtype.ext (zero_zsmul _)
        zsmul_succ' := fun n a => Subtype.ext (SubNegMonoid.zsmul_succ' n a.1)
        zsmul_neg' := fun n a => Subtype.ext (SubNegMonoid.zsmul_neg' n a.1)
        mul_assoc := fun _ _ _ => Subtype.ext (mul_assoc _ _ _)
        one_mul := fun a => Subtype.ext (by change e k * a.1 = a.1; rw [mul_comm, a.2])
        mul_one := fun a => Subtype.ext a.2
        mul_comm := fun _ _ => Subtype.ext (mul_comm _ _)
        left_distrib := fun _ _ _ => Subtype.ext (mul_add _ _ _)
        right_distrib := fun _ _ _ => Subtype.ext (add_mul _ _ _)
        zero_mul := fun _ => Subtype.ext (zero_mul _)
        mul_zero := fun _ => Subtype.ext (mul_zero _)
        npow_zero := fun _ => rfl
        npow_succ := fun _ _ => rfl }
    let rToC : R →+* C :=
      { toFun := fun r => ⟨algebraMap R (S ⊗[R] S) r * e k, by rw [mul_assoc, hek2]⟩
        map_one' := Subtype.ext (show algebraMap R (S ⊗[R] S) 1 * e k = e k by rw [map_one, one_mul])
        map_zero' := Subtype.ext (show algebraMap R (S ⊗[R] S) 0 * e k = 0 by rw [map_zero, zero_mul])
        map_add' := fun a b => Subtype.ext (show algebraMap R (S ⊗[R] S) (a + b) * e k =
          algebraMap R (S ⊗[R] S) a * e k + algebraMap R (S ⊗[R] S) b * e k by rw [map_add, add_mul])
        map_mul' := fun a b => Subtype.ext (show algebraMap R (S ⊗[R] S) (a * b) * e k =
          (algebraMap R (S ⊗[R] S) a * e k) * (algebraMap R (S ⊗[R] S) b * e k) by
            rw [map_mul, show (algebraMap R (S ⊗[R] S) a * e k) * (algebraMap R (S ⊗[R] S) b * e k) =
              algebraMap R (S ⊗[R] S) a * algebraMap R (S ⊗[R] S) b * (e k * e k) by ring, hek2]) }
    letI : Algebra R C := rToC.toAlgebra
    let invC : C := ⟨sing i (ginv i) ⊗ₜ[R] sing j (ginv j), by
      dsimp only [e]; rw [Algebra.TensorProduct.tmul_mul_tmul, hsing_mul, hsing_mul, mul_one, mul_one]⟩
    have huC : IsUnit (algebraMap R C (g i * g j)) := by
      refine IsUnit.of_mul_eq_one invC (Subtype.ext ?_)
      change (algebraMap R (S ⊗[R] S) (g i * g j) * e k) * (sing i (ginv i) ⊗ₜ[R] sing j (ginv j)) = e k
      have halg : algebraMap R (S ⊗[R] S) (g i * g j) = φ (g i) ⊗ₜ[R] φ (g j) := by
        rw [map_mul]
        change (φ (g i) ⊗ₜ[R] (1 : S)) * (φ (g j) ⊗ₜ[R] (1 : S)) = _
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        have htm : (φ (g i) * φ (g j)) ⊗ₜ[R] (1 : S) = φ (g i) ⊗ₜ[R] φ (g j) := by
          calc (φ (g i) * φ (g j)) ⊗ₜ[R] (1 : S) = (g j • φ (g i)) ⊗ₜ[R] (1 : S) := by
                rw [Algebra.smul_def, mul_comm]
            _ = φ (g i) ⊗ₜ[R] (g j • (1 : S)) := TensorProduct.smul_tmul (g j) _ _
            _ = φ (g i) ⊗ₜ[R] φ (g j) := by rw [Algebra.smul_def, mul_one]
        exact htm
      have hsm : ∀ (l : Fin m) (r : R) (a : Localization.Away (g l)),
          φ r * sing l a = sing l (algebraMap R _ r * a) := fun l r a => by
        ext q; rw [Pi.mul_apply]; dsimp only [sing, pi_sing]; by_cases hq : q = l
        · subst hq; simp only [dif_pos]; rfl
        · rw [dif_neg hq, dif_neg hq, mul_zero]
      dsimp only [e]
      rw [halg, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, hsm, hsm, mul_one, mul_one, hsing_mul, hsing_mul, hginv i, hginv j]
    let liftC : Localization.Away (g i * g j) →+* C := IsLocalization.Away.lift (g i * g j) huC
    exact ⟨{ toFun := fun a => (liftC a).1
             map_zero' := congr_arg Subtype.val liftC.map_zero
             map_add' := fun a b => congr_arg Subtype.val (liftC.map_add a b) },
      congr_arg Subtype.val liftC.map_one,
      fun a b => congr_arg Subtype.val (liftC.map_mul a b),
      fun r => congr_arg Subtype.val (IsLocalization.Away.lift_eq (g i * g j) huC r)⟩
  have hχk_1 : ∀ k, (χk k).1 1 = e k := fun k => (χk k).2.1
  have hχk_m : ∀ k x y, (χk k).1 (x * y) = (χk k).1 x * (χk k).1 y := fun k => (χk k).2.2.1
  have hχk_e : ∀ k a, (χk k).1 a * e k = (χk k).1 a := fun k a => by
    have hm := hχk_m k a 1; rw [mul_one, hχk_1 k] at hm; exact hm.symm
  let χ : T →+* S ⊗[R] S :=
    { toFun := fun t => ∑ k : Fin (m * m), (χk k).1 (t k)
      map_one' := (Finset.sum_congr rfl fun k _ => hχk_1 k).trans he_one
      map_zero' := Finset.sum_eq_zero fun k _ => (χk k).1.map_zero
      map_add' := fun a b =>
        (Finset.sum_congr rfl fun k _ => (χk k).1.map_add (a k) (b k)).trans Finset.sum_add_distrib
      map_mul' := fun a b => by
        change ∑ k, (χk k).1 (a k * b k) = (∑ k, (χk k).1 (a k)) * ∑ k, (χk k).1 (b k)
        simp only [hχk_m, Finset.sum_mul, Finset.mul_sum]
        symm
        refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_eq_single k₁ (fun k₂ _ h21 => ?_)
          (fun h => absurd (Finset.mem_univ k₁) h)
        have h0 : e k₂ * e k₁ = 0 := by rw [he_mul, if_neg h21]
        have hl : (χk k₂).1 (a k₂) = (χk k₂).1 (a k₂) * e k₂ := (hχk_e k₂ (a k₂)).symm
        have hr : (χk k₁).1 (b k₁) = e k₁ * (χk k₁).1 (b k₁) := (hχk_e k₁ (b k₁)).symm.trans (mul_comm _ _)
        calc (χk k₂).1 (a k₂) * (χk k₁).1 (b k₁)
            = ((χk k₂).1 (a k₂) * e k₂) * (e k₁ * (χk k₁).1 (b k₁)) := congr_arg₂ (· * ·) hl hr
          _ = (χk k₂).1 (a k₂) * ((e k₂ * e k₁) * (χk k₁).1 (b k₁)) := by
                rw [mul_assoc, ← mul_assoc (e k₂)]
          _ = 0 := by rw [h0, zero_mul, mul_zero] }
  have hχ_ψ : χ.comp ψ = RingHom.id (S ⊗[R] S) := by
    have hφ_sing : ∀ (i : Fin m) (c : R) (a : Localization.Away (g i)),
        φ c * sing i a = sing i (algebraMap R _ c * a) := fun i c a => by
      ext q; change φ c q * sing i a q = sing i (algebraMap R _ c * a) q
      dsimp only [sing, pi_sing]
      by_cases hq : q = i
      · subst hq; simp only [dif_pos]; rfl
      · simp only [dif_neg hq, mul_zero]
    have hinv_id : ∀ (i : Fin m) (n : ℕ),
        algebraMap R _ (g i ^ n) * ginv i ^ n = 1 := fun i n => by
      rw [map_pow, ← mul_pow, hginv i, one_pow]
    have hmk_id : ∀ (i : Fin m) (r : R) (n : ℕ), algebraMap R _ r * ginv i ^ n = IsLocalization.mk' (Localization.Away (g i)) r
            (⟨g i ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (g i)) := fun i r n => by
      symm
      rw [IsLocalization.mk'_eq_iff_eq_mul, mul_assoc, map_pow, ← mul_pow, mul_comm (ginv i), hginv i, one_pow, mul_one]
    have hχk_L1 : ∀ (k : Fin (m * m)) (a : Localization.Away (g (eqv k).1)),
        (χk k).1 (L₁ (eqv k).1 (eqv k).2 a) = sing (eqv k).1 a ⊗ₜ[R] sing (eqv k).2 1 :=
      fun k => loidev (g (eqv k).1) (ginv (eqv k).1)
        (L₁ (eqv k).1 (eqv k).2) (hL₁_alg (eqv k).1 (eqv k).2)
        (χk k).1 (e k) (hχk_e k) (hχk_m k) (χk k).2.2.2
        (fun a => sing (eqv k).1 a ⊗ₜ[R] sing (eqv k).2 1)
        (fun n => by
          change ((φ (g (eqv k).1 ^ n) ⊗ₜ[R] (1 : S)) * e k) * _ = e k
          dsimp only [e]
          rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, hφ_sing, mul_one, one_mul, hsing_mul, hsing_mul, mul_one, hinv_id])
        (fun r n => by
          change ((φ r ⊗ₜ[R] (1 : S)) * e k) * _ = _
          dsimp only [e]
          rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, hφ_sing, mul_one, one_mul, hsing_mul, hsing_mul, mul_one, hmk_id])
    have halgR : ∀ c : R, algebraMap R (S ⊗[R] S) c = (1 : S) ⊗ₜ[R] φ c := fun c => by
      change φ c ⊗ₜ[R] (1 : S) = (1 : S) ⊗ₜ[R] φ c
      rw [show φ c = c • (1 : S) by rw [Algebra.smul_def, mul_one], TensorProduct.smul_tmul]
    have hχk_L2 : ∀ (k : Fin (m * m)) (b : Localization.Away (g (eqv k).2)),
        (χk k).1 (L₂ (eqv k).1 (eqv k).2 b) = sing (eqv k).1 1 ⊗ₜ[R] sing (eqv k).2 b :=
      fun k => loidev (g (eqv k).2) (ginv (eqv k).2)
        (L₂ (eqv k).1 (eqv k).2) (hL₂_alg (eqv k).1 (eqv k).2)
        (χk k).1 (e k) (hχk_e k) (hχk_m k) (χk k).2.2.2
        (fun b => sing (eqv k).1 1 ⊗ₜ[R] sing (eqv k).2 b)
        (fun n => by
          dsimp only [e]
          rw [halgR, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, hφ_sing, mul_one, hsing_mul, hsing_mul, mul_one, hinv_id])
        (fun r n => by
          dsimp only [e]
          rw [halgR, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, hφ_sing, mul_one, hsing_mul, hsing_mul, mul_one, hmk_id])
    have hχ_apply : ∀ t : T, χ t = ∑ k : Fin (m * m), (χk k).1 (t k) := fun _ => rfl
    refine RingHom.ext fun z => TensorProduct.induction_on z (by rw [map_zero, RingHom.id_apply])
      (fun s₁ s₂ => by
        rw [RingHom.comp_apply, RingHom.id_apply, hχ_apply]
        have ht : ∀ k : Fin (m * m), (χk k).1 (ψ (s₁ ⊗ₜ[R] s₂) k) =
            sing (eqv k).1 (s₁ (eqv k).1) ⊗ₜ[R] sing (eqv k).2 (s₂ (eqv k).2) := fun k => by
          rw [hψ_tmul, (χk k).2.2.1, hχk_L1, hχk_L2, Algebra.TensorProduct.tmul_mul_tmul, hsing_mul, hsing_mul, mul_one, one_mul]
        refine (Finset.sum_congr rfl fun k _ => ht k).trans ?_
        refine (Fintype.sum_equiv eqv _
          (fun p : Fin m × Fin m => sing p.1 (s₁ p.1) ⊗ₜ[R] sing p.2 (s₂ p.2))
          (fun _ => rfl)).trans ?_
        rw [Fintype.sum_prod_type]
        simp only [← TensorProduct.tmul_sum, hsing_sum s₂, ← TensorProduct.sum_tmul, hsing_sum s₁])
      (fun u v hu hv => by
        simp only [RingHom.comp_apply, map_add, RingHom.id_apply] at hu hv ⊢
        rw [hu, hv])
  exact ⟨χ, hχ_ψ⟩
private lemma tealre {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] (alg1 alg2 : Algebra R S) (heq : ∀ r : R, @algebraMap R S _ _ alg2 r = @algebraMap R S _ _ alg1 r)
    (ψ : (letI : Algebra R S := alg1; S ⊗[R] S) →+* T)
    (χ : T →+* (letI : Algebra R S := alg1; S ⊗[R] S))
    (hχψ : χ.comp ψ = RingHom.id _) :
    letI : Algebra R S := alg2
    ∃ (ψ' : (S ⊗[R] S) →+* T) (χ' : T →+* (S ⊗[R] S)), χ'.comp ψ' = RingHom.id _ ∧ ∀ s₁ s₂ : S, ψ' (s₁ ⊗ₜ[R] s₂) =
        ψ (@TensorProduct.tmul R _ S S _ _ alg1.toModule alg1.toModule s₁ s₂) := by
  have ha : alg2 = alg1 := Algebra.algebra_ext _ _ heq
  subst ha
  exact ⟨ψ, χ, hχψ, fun _ _ => rfl⟩
lemma af_glue {R : Type u} [CommRing R] (h2 : IsUnit (2 : R)) {m : ℕ} (g : Fin m → R) (hg : Ideal.span (Set.range g) = ⊤) (xi : ∀ i : Fin m, AF (Localization.Away (g i)))
    (hcompat : ∀ i j : Fin m, AF.map (IsLocalization.Away.lift (g i)
        (isUnit_of_mul_isUnit_left
          (y := algebraMap _ (Localization.Away (g i * g j)) (g j))
          (by rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (g i * g j)))) (xi i) =
      AF.map (IsLocalization.Away.lift (g j)
        (isUnit_of_mul_isUnit_right
          (x := algebraMap _ (Localization.Away (g i * g j)) (g i))
          (by rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (g i * g j)))) (xi j)) :
    ∃! x : AF R, ∀ i : Fin m,
      AF.map (algebraMap R (Localization.Away (g i))) x = xi i := by
  classical
  let S : Type u := ∀ i : Fin m, Localization.Away (g i)
  let φ : R →+* S := algebraMap R S
  have hff : Module.FaithfullyFlat R S := ff_piAw g hg
  have hmod : φ.toAlgebra.toModule = (inferInstance : Module R S) := by
    refine Module.ext' _ _ fun r s => funext fun i => (Algebra.smul_def r (s i)).symm
  have hffφ : @Module.FaithfullyFlat R S _ _ φ.toAlgebra.toModule := hmod ▸ hff
  have huniq : ∀ x₁ x₂ : AF R, (∀ i, AF.map (algebraMap R (Localization.Away (g i))) x₁ =
        AF.map (algebraMap R (Localization.Away (g i))) x₂) → x₁ = x₂ :=
    fun x₁ x₂ h => af_inj φ h2 hffφ (af_pi fun i => by
      rw [AF.map_comp, AF.map_comp]; exact h i)
  rcases af_piEv xi with ⟨xS, hxS⟩
  let eqv : Fin (m * m) ≃ Fin m × Fin m := finProdFinEquiv.symm
  let L₁ : ∀ i j : Fin m, Localization.Away (g i) →+* Localization.Away (g i * g j) := fun i j =>
    IsLocalization.Away.lift (g i) (isUnit_of_mul_isUnit_left
      (y := algebraMap R (Localization.Away (g i * g j)) (g j))
      (by rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (g i * g j)))
  let L₂ : ∀ i j : Fin m, Localization.Away (g j) →+* Localization.Away (g i * g j) := fun i j =>
    IsLocalization.Away.lift (g j) (isUnit_of_mul_isUnit_right
      (x := algebraMap R (Localization.Away (g i * g j)) (g i))
      (by rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (g i * g j)))
  let T : Type u := ∀ k : Fin (m * m), Localization.Away (g (eqv k).1 * g (eqv k).2)
  let ψL : S →ₐ[R] T :=
    { toFun := fun s k => L₁ (eqv k).1 (eqv k).2 (s (eqv k).1)
      map_one' := funext fun _ => map_one _
      map_mul' := fun _ _ => funext fun _ => map_mul _ _ _
      map_zero' := funext fun _ => map_zero _
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      commutes' := fun r => funext fun k => IsLocalization.Away.lift_eq (g (eqv k).1) _ r }
  let ψR : S →ₐ[R] T :=
    { toFun := fun s k => L₂ (eqv k).1 (eqv k).2 (s (eqv k).2)
      map_one' := funext fun _ => map_one _
      map_mul' := fun _ _ => funext fun _ => map_mul _ _ _
      map_zero' := funext fun _ => map_zero _
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      commutes' := fun r => funext fun k => IsLocalization.Away.lift_eq (g (eqv k).2) _ r }
  let ψ : (S ⊗[R] S) →+* T :=
    (Algebra.TensorProduct.lift ψL ψR (fun _ _ => Commute.all _ _)).toRingHom
  rcases pire g L₁ L₂
    (fun i j r => IsLocalization.Away.lift_eq (g i) _ r)
    (fun i j r => IsLocalization.Away.lift_eq (g j) _ r)
    ψ (fun _ _ _ => rfl) with ⟨χ, hχ_ψ⟩
  rcases tealre (inferInstance : Algebra R S) φ.toAlgebra (fun _ => rfl) ψ χ hχ_ψ
    with ⟨ψ', χ', hχ'_ψ', hψ'_tmul⟩
  have hcoc : AF.map (inlHom φ) xS = AF.map (inrHom φ) xS := by
    have hψeq : AF.map ψ' (AF.map (inlHom φ) xS) =
        AF.map ψ' (AF.map (inrHom φ) xS) := by
      refine af_pi fun k => ?_
      rw [AF.map_comp, AF.map_comp, AF.map_comp, AF.map_comp]
      have hLk : ((Pi.evalRingHom _ k).comp ψ').comp (inlHom φ) =
          (L₁ (eqv k).1 (eqv k).2).comp (Pi.evalRingHom _ (eqv k).1) :=
        RingHom.ext fun s => (congr_fun (hψ'_tmul s 1) k).trans
          (by change L₁ _ _ (s _) * L₂ _ _ 1 = L₁ _ _ (s _); rw [map_one, mul_one])
      have hRk : ((Pi.evalRingHom _ k).comp ψ').comp (inrHom φ) =
          (L₂ (eqv k).1 (eqv k).2).comp (Pi.evalRingHom _ (eqv k).2) :=
        RingHom.ext fun s => (congr_fun (hψ'_tmul 1 s) k).trans
          (by change L₁ _ _ 1 * L₂ _ _ (s _) = L₂ _ _ (s _); rw [map_one, one_mul])
      rw [hLk, hRk, ← AF.map_comp, ← AF.map_comp, hxS, hxS]
      exact hcompat (eqv k).1 (eqv k).2
    have := congr_arg (AF.map χ') hψeq
    rwa [AF.map_comp ψ' χ', AF.map_comp ψ' χ', hχ'_ψ', AF.map_id, AF.map_id] at this
  rcases af_eff φ h2 hffφ xS hcoc with ⟨x₀, hx₀⟩
  refine ⟨x₀, fun i => ?_, fun x' hx' => huniq x' x₀ fun i => ?_⟩
  · have := congr_arg (AF.map (Pi.evalRingHom _ i)) hx₀
    rwa [AF.map_comp, hxS] at this
  · rw [hx' i]; have := congr_arg (AF.map (Pi.evalRingHom _ i)) hx₀
    rw [AF.map_comp, hxS] at this; exact this.symm
lemma istwof {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (hff : letI := φ.toAlgebra; Module.FaithfullyFlat R S) (h2S : IsUnit (2 : S)) :
    IsUnit (2 : R) := by
  letI : Algebra R S := φ.toAlgebra
  haveI : Module.FaithfullyFlat R S := hff
  rw [← Ideal.span_singleton_eq_top]
  refine faideq (R := R) (S := S) (Ideal.span ({(2 : R)} : Set R)) ?_
  rw [Ideal.map_span, Set.image_singleton, map_ofNat, Ideal.span_singleton_eq_top]
  exact h2S
def AF2 (R : Type u) [CommRing R] : Type u := Σ _ : PLift (IsUnit (2 : R)), AF R
noncomputable def AF2.map {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (x : AF2 R) : AF2 S :=
  ⟨⟨by simpa only [map_ofNat] using x.1.down.map φ⟩, AF.map φ x.2⟩
lemma AF2.ext_snd {R : Type u} [CommRing R] {x y : AF2 R} (h : x.2 = y.2) :
    x = y := by
  rcases x with ⟨⟨_⟩, x₂⟩; rcases y with ⟨⟨_⟩, y₂⟩; cases h; rfl
@[simp]
lemma AF2.map_id {R : Type u} [CommRing R] (x : AF2 R) :
    AF2.map (RingHom.id R) x = x :=
  AF2.ext_snd (AF.map_id x.2)
lemma AF2.map_comp {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] (φ : R →+* S) (ψ : S →+* T) (x : AF2 R) :
    AF2.map ψ (AF2.map φ x) = AF2.map (ψ.comp φ) x :=
  AF2.ext_snd (AF.map_comp φ ψ x.2)
lemma AF.map_atlas {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (a : R) :
    AF.map φ ⟦atDat R a⟧ = ⟦atDat S (φ a)⟧ := by
  dsimp only [atDat]
  rw [AF.map_free]
  have hu : Units.map φ.toMonoidHom (1 : Rˣ) = (1 : Sˣ) := map_one _
  have h1 : φ 1 = 1 := map_one φ
  congr 1; simp only [hu, h1]
lemma af2_inj {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (hff : letI := φ.toAlgebra; Module.FaithfullyFlat R S) :
    Function.Injective (AF2.map φ) := fun a b hab =>
  AF2.ext_snd (af_inj φ a.1.down hff (congr_arg Sigma.snd hab))
lemma af2_eff {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (hff : letI := φ.toAlgebra; Module.FaithfullyFlat R S)
    (x : AF2 S) (hx : AF2.map (inlHom φ) x = AF2.map (inrHom φ) x) :
    ∃ x₀ : AF2 R, AF2.map φ x₀ = x := by
  have h2 : IsUnit (2 : R) := istwof φ hff x.1.down
  rcases af_eff φ h2 hff x.2 (congr_arg Sigma.snd hx) with ⟨y, hy⟩
  exact ⟨⟨⟨h2⟩, y⟩, AF2.ext_snd hy⟩
lemma afgl {R : Type u} [CommRing R] {m : ℕ} (g : Fin m → R) (hg : Ideal.span (Set.range g) = ⊤) (xi : ∀ i : Fin m, AF2 (Localization.Away (g i))) (hcompat : ∀ i j : Fin m, AF2.map (IsLocalization.Away.lift (g i)
        (isUnit_of_mul_isUnit_left
          (y := algebraMap _ (Localization.Away (g i * g j)) (g j))
          (by rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (g i * g j)))) (xi i) =
      AF2.map (IsLocalization.Away.lift (g j)
        (isUnit_of_mul_isUnit_right
          (x := algebraMap _ (Localization.Away (g i * g j)) (g i))
          (by rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (g i * g j)))) (xi j)) :
    ∃! x : AF2 R, ∀ i : Fin m,
      AF2.map (algebraMap R (Localization.Away (g i))) x = xi i := by
  have h2S : IsUnit (2 : ∀ i : Fin m, Localization.Away (g i)) := by
    choose ui hui using fun i => (xi i).1.down
    exact ⟨{ val := fun i => (ui i).val
             inv := fun i => (ui i).inv
             val_inv := funext fun i => (ui i).val_inv
             inv_val := funext fun i => (ui i).inv_val },
           funext fun i => hui i⟩
  have h2 : IsUnit (2 : R) := istwof
    (algebraMap R (∀ i : Fin m, Localization.Away (g i)))
    (by
      have hm : (algebraMap R (∀ i : Fin m, Localization.Away (g i))).toAlgebra.toModule =
          (inferInstance : Module R (∀ i : Fin m, Localization.Away (g i))) := by
        exact Module.ext' _ _ fun r s => funext fun i => (Algebra.smul_def r (s i)).symm
      exact hm ▸ ff_piAw g hg) h2S
  rcases af_glue h2 g hg (fun i => (xi i).2)
    (fun i j => congr_arg Sigma.snd (hcompat i j)) with ⟨x₀, hx₀, huniq⟩
  exact ⟨⟨⟨h2⟩, x₀⟩, fun i => AF2.ext_snd (hx₀ i),
    fun y hy => AF2.ext_snd (huniq y.2 fun i => congr_arg Sigma.snd (hy i))⟩
lemma af2_eq {R : Type u} [CommRing R] {m : ℕ} (g : Fin m → R) (hg : Ideal.span (Set.range g) = ⊤) {a b : AF2 R} (h : ∀ i : Fin m, AF2.map (algebraMap R (Localization.Away (g i))) a =
      AF2.map (algebraMap R (Localization.Away (g i))) b) : a = b :=
  af2_inj (algebraMap R (∀ i : Fin m, Localization.Away (g i)))
    (by
      have hm : (algebraMap R (∀ i : Fin m, Localization.Away (g i))).toAlgebra.toModule =
          (inferInstance : Module R (∀ i : Fin m, Localization.Away (g i))) :=
        Module.ext' _ _ fun r s => funext fun i => (Algebra.smul_def r (s i)).symm
      exact hm ▸ ff_piAw g hg)
    (AF2.ext_snd (af_pi fun i => by
      have hca : (Pi.evalRingHom (fun j : Fin m => Localization.Away (g j)) i).comp
          (algebraMap R (∀ j : Fin m, Localization.Away (g j))) =
          algebraMap R (Localization.Away (g i)) := RingHom.ext fun _ => rfl
      have hi : ∀ z : AF2 R,
          AF.map (Pi.evalRingHom (fun j => Localization.Away (g j)) i)
            (AF2.map (algebraMap R (∀ j, Localization.Away (g j))) z).2 =
          (AF2.map (algebraMap R (Localization.Away (g i))) z).2 := fun z =>
        (AF.map_comp (algebraMap R (∀ j, Localization.Away (g j)))
          (Pi.evalRingHom _ i) z.2).trans (congr_arg (fun ρ => AF.map ρ z.2) hca)
      rw [hi a, hi b]; exact congr_arg Sigma.snd (h i)))
lemma af2_iso {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S) :
    Function.Bijective (AF2.map e.toRingHom) :=
  ⟨fun a b h => by
    have := congr_arg (AF2.map e.symm.toRingHom) h
    simp only [AF2.map_comp, e.symm_toRingHom_comp_toRingHom, AF2.map_id] at this
    exact this,
   fun b => ⟨AF2.map e.symm.toRingHom b, by
    rw [AF2.map_comp, e.toRingHom_comp_symm_toRingHom, AF2.map_id]⟩⟩
structure FSec (T : Scheme.{u}) : Type u where
  sec : ∀ U : T.affineOpens, AF2 Γ(T, U.1)
  compat : ∀ (U V : T.affineOpens) (h : V.1 ≤ U.1), AF2.map (T.presheaf.map (homOfLE h).op).hom (sec U) = sec V
lemma FSec.ext_sec {T : Scheme.{u}} {s₁ s₂ : FSec T}
    (h : ∀ U : T.affineOpens, s₁.sec U = s₂.sec U) : s₁ = s₂ := by
  cases s₁; cases s₂; simp only [mk.injEq]; exact funext h
noncomputable def toAw {R : Type u} [CommRing R] {T : Scheme.{u}} (f : Spec (CommRingCat.of R) ⟶ T) (U : T.Opens) (r : R) (hr : PrimeSpectrum.basicOpen r ≤ f ⁻¹ᵁ U) :
    Γ(T, U) →+* Localization.Away r :=
  let res : Γ(T, U) →+* Γ(Spec (CommRingCat.of R), PrimeSpectrum.basicOpen r) := (f.app U ≫ (Spec (CommRingCat.of R)).presheaf.map (homOfLE hr).op).hom
  letI : Algebra R Γ(Spec (CommRingCat.of R), PrimeSpectrum.basicOpen r) := StructureSheaf.openAlgebra R (op (PrimeSpectrum.basicOpen r))
  haveI : IsLocalization.Away r Γ(Spec (CommRingCat.of R), PrimeSpectrum.basicOpen r) := StructureSheaf.IsLocalization.to_basicOpen R r
  (IsLocalization.algEquiv (Submonoid.powers r)
    Γ(Spec (CommRingCat.of R), PrimeSpectrum.basicOpen r)
    (Localization.Away r)).toRingHom.comp res
private lemma gSp_top {A B : CommRingCat.{u}} (φ : A ⟶ B) :
    (Scheme.ΓSpecIso A).inv ≫ (Spec.map φ).appTop ≫ (Scheme.ΓSpecIso B).hom = φ := by
  exact (Iso.inv_comp_eq _).mpr (Scheme.SpecΓIdentity.hom.naturality φ)
private lemma spof {A B : CommRingCat.{u}} (g : Spec B ⟶ Spec A) :
    g = Spec.map ((Scheme.ΓSpecIso A).inv ≫ g.appTop ≫ (Scheme.ΓSpecIso B).hom) := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective g
  rw [gSp_top]
private lemma sp_rh_i {A B : Type u} [CommRing A] [CommRing B] {φ₁ φ₂ : A →+* B}
    (h : Spec.map (CommRingCat.ofHom φ₁) = Spec.map (CommRingCat.ofHom φ₂)) : φ₁ = φ₂ := by
  have h1 := congr_arg (fun g => (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ g.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of B)).hom) h
  rw [gSp_top, gSp_top] at h1
  exact congr_arg CommRingCat.Hom.hom h1
private lemma af2_cgr {A B : Type u} [CommRing A] [CommRing B] {ρ₁ ρ₂ : A →+* B} (h : ∀ a, ρ₁ a = ρ₂ a) (x : AF2 A) :
    AF2.map ρ₁ x = AF2.map ρ₂ x :=
  congr_arg (fun ρ => AF2.map ρ x) (RingHom.ext h)
lemma awfr {R : Type u} [CommRing R] {T : Scheme.{u}} (f : Spec (CommRingCat.of R) ⟶ T) (U : T.affineOpens) (r : R) (hr : PrimeSpectrum.basicOpen r ≤ f ⁻¹ᵁ U.1) :
    Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))) ≫ f =
      Spec.map (CommRingCat.ofHom (toAw f U.1 r hr)) ≫ U.2.fromSpec := by
  let L := Localization.Away r
  let ιr : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of R) := Spec.map (CommRingCat.ofHom (algebraMap R L))
  haveI : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
  have hpre_top : ⊤ ≤ ιr ⁻¹ᵁ PrimeSpectrum.basicOpen r := fun P _ hm =>
    P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem P.asIdeal hm
      (IsLocalization.Away.algebraMap_isUnit r))
  have hpre_f : ⊤ ≤ (ιr ≫ f) ⁻¹ᵁ U.1 := fun P _ => hr (hpre_top trivial)
  have hrange : Set.range (ιr ≫ f).base ⊆ Set.range U.2.fromSpec.base := by
    rw [U.2.range_fromSpec]; rintro _ ⟨P, rfl⟩; exact hpre_f trivial
  let lv : Spec (CommRingCat.of L) ⟶ Spec Γ(T, U.1) := IsOpenImmersion.lift U.2.fromSpec (ιr ≫ f) hrange
  have hlv : lv ≫ U.2.fromSpec = ιr ≫ f := IsOpenImmersion.lift_fac _ _ _
  refine hlv.symm.trans ((?_ : lv = Spec.map (CommRingCat.ofHom (toAw f U.1 r hr))) =≫ _)
  refine (spof lv).trans (congr_arg Spec.map ?_)
  letI : Algebra R Γ(Spec (CommRingCat.of R), PrimeSpectrum.basicOpen r) := StructureSheaf.openAlgebra R (op (PrimeSpectrum.basicOpen r))
  haveI : IsLocalization.Away r Γ(Spec (CommRingCat.of R), PrimeSpectrum.basicOpen r) := StructureSheaf.IsLocalization.to_basicOpen R r
  have hιr : ιr.app (PrimeSpectrum.basicOpen r) ≫ (Spec (CommRingCat.of L)).presheaf.map (homOfLE hpre_top).op ≫ (Scheme.ΓSpecIso (CommRingCat.of L)).hom =
      CommRingCat.ofHom (IsLocalization.algEquiv (Submonoid.powers r)
        Γ(Spec (CommRingCat.of R), PrimeSpectrum.basicOpen r) L).toRingHom := by
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers r)
    ext c
    have hcomm := Scheme.Hom.naturality ιr (homOfLE (le_top : PrimeSpectrum.basicOpen r ≤ ⊤)).op
    have htop := gSp_top (CommRingCat.ofHom (algebraMap R L))
    have hrid : (Spec (CommRingCat.of L)).presheaf.map
          ((TopologicalSpace.Opens.map ιr.base).map
            (homOfLE (le_top : PrimeSpectrum.basicOpen r ≤ ⊤))).op ≫
        (Spec (CommRingCat.of L)).presheaf.map (homOfLE hpre_top).op = 𝟙 _ :=
      ((Spec (CommRingCat.of L)).presheaf.map_comp _ _).symm.trans ((Spec (CommRingCat.of L)).presheaf.map_id _)
    have hc1 := (Category.assoc _ _ _).symm.trans ((hcomm =≫ ((Spec (CommRingCat.of L)).presheaf.map (homOfLE hpre_top).op ≫ (Scheme.ΓSpecIso (CommRingCat.of L)).hom)).trans
        ((Category.assoc _ _ _).trans (ιr.appTop ≫= ((Category.assoc _ _ _).symm.trans ((hrid =≫ _).trans (Category.id_comp _))))))
    have h1 := ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫= hc1).trans htop
    exact (ConcreteCategory.congr_hom h1 c).trans ((IsLocalization.algEquiv (Submonoid.powers r) Γ(Spec (CommRingCat.of R), PrimeSpectrum.basicOpen r) L).commutes c).symm
  have hpre_lv : ⊤ ≤ lv ⁻¹ᵁ (U.2.fromSpec ⁻¹ᵁ U.1) := fun P _ => by change (lv ≫ U.2.fromSpec).base P ∈ U.1; rw [hlv]; exact hpre_f trivial
  have hlv_top : (Scheme.ΓSpecIso Γ(T, U.1)).inv ≫ lv.appTop =
      (ιr ≫ f).app U.1 ≫ (Spec (CommRingCat.of L)).presheaf.map (homOfLE hpre_f).op := by
    have h1 : (lv ≫ U.2.fromSpec).app U.1 ≫ (Spec (CommRingCat.of L)).presheaf.map (homOfLE hpre_lv).op =
        (Scheme.ΓSpecIso Γ(T, U.1)).inv ≫ lv.appTop := by
      rw [Scheme.Hom.comp_app, U.2.fromSpec_app_self]
      refine ((Category.assoc _ _ _ =≫ _).trans (Category.assoc _ _ _)).trans ((Scheme.ΓSpecIso Γ(T, U.1)).inv ≫= (Category.assoc _ _ _).trans ?_)
      have hnat := lv.naturality (eqToHom U.2.fromSpec_preimage_self).op =≫ (Spec (CommRingCat.of L)).presheaf.map (homOfLE hpre_lv).op
      have hrid : (Spec (CommRingCat.of L)).presheaf.map
            ((TopologicalSpace.Opens.map lv.base).map (eqToHom U.2.fromSpec_preimage_self).op.unop).op ≫
          (Spec (CommRingCat.of L)).presheaf.map (homOfLE hpre_lv).op = 𝟙 _ :=
        ((Spec (CommRingCat.of L)).presheaf.map_comp _ _).symm.trans ((Spec (CommRingCat.of L)).presheaf.map_id _)
      exact (Category.assoc _ _ _).symm.trans (hnat.trans ((Category.assoc _ _ _).trans ((lv.appTop ≫= hrid).trans (Category.comp_id lv.appTop))))
    have hmc : (Spec (CommRingCat.of L)).presheaf.map
          (eqToHom (by rw [hlv] : (lv ≫ U.2.fromSpec) ⁻¹ᵁ U.1 = (ιr ≫ f) ⁻¹ᵁ U.1)).op ≫
        (Spec (CommRingCat.of L)).presheaf.map (homOfLE hpre_lv).op =
        (Spec (CommRingCat.of L)).presheaf.map (homOfLE hpre_f).op :=
      ((Spec (CommRingCat.of L)).presheaf.map_comp _ (homOfLE hpre_lv).op).symm
    exact h1.symm.trans (((Scheme.Hom.congr_app hlv U.1) =≫ _).trans ((Category.assoc _ _ _).trans ((ιr ≫ f).app U.1 ≫= hmc)))
  rw [reassoc_of% hlv_top, Scheme.Hom.comp_app]
  have hm1 : (Spec (CommRingCat.of L)).presheaf.map (homOfLE hpre_f).op = (Spec (CommRingCat.of L)).presheaf.map
        ((TopologicalSpace.Opens.map ιr.base).map (homOfLE hr).op.unop).op ≫
      (Spec (CommRingCat.of L)).presheaf.map (homOfLE hpre_top).op :=
    ((Spec (CommRingCat.of L)).presheaf.map_comp
      ((TopologicalSpace.Opens.map ιr.base).map (homOfLE hr).op.unop).op (homOfLE hpre_top).op).symm
  have hnat := Scheme.Hom.naturality ιr (homOfLE hr).op
  have hs1 := (ιr.app (f ⁻¹ᵁ U.1) ≫= ((hm1 =≫ (Scheme.ΓSpecIso (CommRingCat.of L)).hom).trans (Category.assoc _ _ _))).trans (Category.assoc _ _ _).symm
  have hs2 := hs1.trans (((hnat.symm =≫ _).trans (Category.assoc _ _ _)).trans ((Spec (CommRingCat.of R)).presheaf.map (homOfLE hr).op ≫= hιr))
  exact (Category.assoc _ _ _).trans ((f.app U.1 ≫= hs2).trans (Category.assoc _ _ _).symm)
lemma toAw_le {R : Type u} [CommRing R] {T : Scheme.{u}} (f : Spec (CommRingCat.of R) ⟶ T) {U V : T.Opens} (hVU : V ≤ U) (r : R) (hr : PrimeSpectrum.basicOpen r ≤ f ⁻¹ᵁ V) :
    (toAw f V r hr).comp (T.presheaf.map (homOfLE hVU).op).hom =
      toAw f U r (hr.trans (Scheme.Hom.preimage_mono f hVU)) := by
  letI : Algebra R Γ(Spec (CommRingCat.of R), PrimeSpectrum.basicOpen r) := StructureSheaf.openAlgebra R (op (PrimeSpectrum.basicOpen r))
  haveI : IsLocalization.Away r Γ(Spec (CommRingCat.of R), PrimeSpectrum.basicOpen r) := StructureSheaf.IsLocalization.to_basicOpen R r
  let eR := (IsLocalization.algEquiv (Submonoid.powers r)
    Γ(Spec (CommRingCat.of R), PrimeSpectrum.basicOpen r) (Localization.Away r)).toRingHom
  have hnat := f.naturality (homOfLE hVU).op =≫ (Spec (CommRingCat.of R)).presheaf.map (homOfLE hr).op
  have hmc : (Spec (CommRingCat.of R)).presheaf.map
        ((TopologicalSpace.Opens.map f.base).map (homOfLE hVU).op.unop).op ≫
      (Spec (CommRingCat.of R)).presheaf.map (homOfLE hr).op =
      (Spec (CommRingCat.of R)).presheaf.map
        (homOfLE (hr.trans (Scheme.Hom.preimage_mono f hVU))).op :=
    ((Spec (CommRingCat.of R)).presheaf.map_comp _ _).symm
  have hnat0 := (Category.assoc _ _ _).symm.trans (hnat.trans ((Category.assoc _ _ _).trans (f.app U ≫= hmc)))
  exact RingHom.ext fun a => congr_arg eR (ConcreteCategory.congr_hom hnat0 a)
lemma tore {R : Type u} [CommRing R] {T : Scheme.{u}} (f : Spec (CommRingCat.of R) ⟶ T) (U : T.Opens) {r₁ r₂ : R} (hr₁ : PrimeSpectrum.basicOpen r₁ ≤ f ⁻¹ᵁ U)
    (hle : PrimeSpectrum.basicOpen r₂ ≤ PrimeSpectrum.basicOpen r₁)
    (hu : IsUnit (algebraMap R (Localization.Away r₂) r₁)) :
    (IsLocalization.Away.lift r₁ hu).comp (toAw f U r₁ hr₁) =
      toAw f U r₂ (hle.trans hr₁) := by
  ext a
  letI alg₁ : Algebra R Γ(Spec (CommRingCat.of R), PrimeSpectrum.basicOpen r₁) := StructureSheaf.openAlgebra R (op (PrimeSpectrum.basicOpen r₁))
  letI alg₂ : Algebra R Γ(Spec (CommRingCat.of R), PrimeSpectrum.basicOpen r₂) := StructureSheaf.openAlgebra R (op (PrimeSpectrum.basicOpen r₂))
  haveI : IsLocalization.Away r₁ Γ(Spec (CommRingCat.of R), PrimeSpectrum.basicOpen r₁) := StructureSheaf.IsLocalization.to_basicOpen R r₁
  haveI : IsLocalization.Away r₂ Γ(Spec (CommRingCat.of R), PrimeSpectrum.basicOpen r₂) := StructureSheaf.IsLocalization.to_basicOpen R r₂
  let e₁ := IsLocalization.algEquiv (Submonoid.powers r₁)
    Γ(Spec (CommRingCat.of R), PrimeSpectrum.basicOpen r₁) (Localization.Away r₁)
  let e₂ := IsLocalization.algEquiv (Submonoid.powers r₂)
    Γ(Spec (CommRingCat.of R), PrimeSpectrum.basicOpen r₂) (Localization.Away r₂)
  let res₁₂ : Γ(Spec (CommRingCat.of R), PrimeSpectrum.basicOpen r₁) →+*
      Γ(Spec (CommRingCat.of R), PrimeSpectrum.basicOpen r₂) :=
    ((Spec (CommRingCat.of R)).presheaf.map (homOfLE hle).op).hom
  have hcomm : (IsLocalization.Away.lift r₁ hu).comp e₁.toRingHom = e₂.toRingHom.comp res₁₂ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers r₁)
    ext c
    have hL : ((IsLocalization.Away.lift r₁ hu).comp e₁.toRingHom) (algebraMap R _ c) =
        algebraMap R (Localization.Away r₂) c :=
      (congr_arg (IsLocalization.Away.lift r₁ hu) (e₁.commutes c)).trans (IsLocalization.Away.lift_eq r₁ hu c)
    have hto : res₁₂ (algebraMap R _ c) = algebraMap R _ c := ConcreteCategory.congr_hom (StructureSheaf.algebraMap_self_map R
        (op (PrimeSpectrum.basicOpen r₂)) (op (PrimeSpectrum.basicOpen r₁)) (homOfLE hle).op) c
    have hR : (e₂.toRingHom.comp res₁₂) (algebraMap R _ c) =
        algebraMap R (Localization.Away r₂) c :=
      (congr_arg e₂ hto).trans (e₂.commutes c)
    exact hL.trans hR.symm
  refine (RingHom.congr_fun hcomm
    ((f.app U ≫ (Spec (CommRingCat.of R)).presheaf.map (homOfLE hr₁).op).hom a)).trans ?_
  have hcomp : (Spec (CommRingCat.of R)).presheaf.map (homOfLE hr₁).op ≫ (Spec (CommRingCat.of R)).presheaf.map (homOfLE hle).op =
      (Spec (CommRingCat.of R)).presheaf.map (homOfLE (hle.trans hr₁)).op :=
    ((Spec (CommRingCat.of R)).presheaf.map_comp _ _).symm
  exact congr_arg e₂.toRingHom (ConcreteCategory.congr_hom (f.app U ≫= hcomp) a)
private lemma sppbal {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (r : R) (c : R) :
    letI : Algebra R Γ(Spec (CommRingCat.of R), PrimeSpectrum.basicOpen r) := StructureSheaf.openAlgebra R (op (PrimeSpectrum.basicOpen r))
    letI : Algebra S Γ(Spec (CommRingCat.of S), PrimeSpectrum.basicOpen (φ r)) := StructureSheaf.openAlgebra S (op (PrimeSpectrum.basicOpen (φ r)))
    (((Spec.map (CommRingCat.ofHom φ)).app (PrimeSpectrum.basicOpen r) ≫ (Spec (CommRingCat.of S)).presheaf.map
        (homOfLE (fun _ hP => hP : PrimeSpectrum.basicOpen (φ r) ≤ (Spec.map (CommRingCat.ofHom φ)) ⁻¹ᵁ PrimeSpectrum.basicOpen r)).op).hom
      (algebraMap R _ c)) = algebraMap S _ (φ c) := by
  have htop : (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (Spec.map (CommRingCat.ofHom φ)).appTop =
      CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (CommRingCat.of S)).inv := by
    rw [← cancel_mono (Scheme.ΓSpecIso (CommRingCat.of S)).hom, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, gSp_top]
  have h1 := Scheme.Hom.naturality (Spec.map (CommRingCat.ofHom φ))
    (homOfLE (le_top : PrimeSpectrum.basicOpen r ≤ ⊤)).op
  have hpre_le : PrimeSpectrum.basicOpen (φ r) ≤
      (Spec.map (CommRingCat.ofHom φ)) ⁻¹ᵁ PrimeSpectrum.basicOpen r := fun _ hP => hP
  have hmid := (Category.assoc _ _ _).symm.trans ((h1 =≫ (Spec (CommRingCat.of S)).presheaf.map (homOfLE hpre_le).op).trans ((Category.assoc _ _ _).trans ((Spec.map (CommRingCat.ofHom φ)).appTop ≫=
        ((Spec (CommRingCat.of S)).presheaf.map_comp _ _).symm)))
  have hall := (Category.assoc _ _ _).trans (((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫= hmid).trans ((Category.assoc _ _ _).symm.trans ((htop =≫ _).trans (Category.assoc _ _ _))))
  exact ConcreteCategory.congr_hom hall c
private lemma spawcm {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (r : R) (a : Γ(Spec (CommRingCat.of R), PrimeSpectrum.basicOpen r)) :
    letI : Algebra R (Localization.Away (φ r)) := ((algebraMap S (Localization.Away (φ r))).comp φ).toAlgebra
    letI : Algebra R Γ(Spec (CommRingCat.of R), PrimeSpectrum.basicOpen r) := StructureSheaf.openAlgebra R (op (PrimeSpectrum.basicOpen r))
    haveI : IsLocalization.Away r Γ(Spec (CommRingCat.of R), PrimeSpectrum.basicOpen r) := StructureSheaf.IsLocalization.to_basicOpen R r
    letI : Algebra S Γ(Spec (CommRingCat.of S), PrimeSpectrum.basicOpen (φ r)) := StructureSheaf.openAlgebra S (op (PrimeSpectrum.basicOpen (φ r)))
    haveI : IsLocalization.Away (φ r) Γ(Spec (CommRingCat.of S), PrimeSpectrum.basicOpen (φ r)) := StructureSheaf.IsLocalization.to_basicOpen S (φ r)
    IsLocalization.Away.lift r
      (show IsUnit (algebraMap R (Localization.Away (φ r)) r) from IsLocalization.Away.algebraMap_isUnit (φ r))
      (IsLocalization.algEquiv (Submonoid.powers r)
        Γ(Spec (CommRingCat.of R), PrimeSpectrum.basicOpen r) (Localization.Away r) a) =
    IsLocalization.algEquiv (Submonoid.powers (φ r))
      Γ(Spec (CommRingCat.of S), PrimeSpectrum.basicOpen (φ r)) (Localization.Away (φ r))
      (((Spec.map (CommRingCat.ofHom φ)).app (PrimeSpectrum.basicOpen r) ≫ (Spec (CommRingCat.of S)).presheaf.map
          (homOfLE (fun _ hP => hP : PrimeSpectrum.basicOpen (φ r) ≤
            (Spec.map (CommRingCat.ofHom φ)) ⁻¹ᵁ PrimeSpectrum.basicOpen r)).op).hom a) := by
  letI : Algebra R (Localization.Away (φ r)) := ((algebraMap S (Localization.Away (φ r))).comp φ).toAlgebra
  have hu : IsUnit (algebraMap R (Localization.Away (φ r)) r) := IsLocalization.Away.algebraMap_isUnit (φ r)
  letI : Algebra R Γ(Spec (CommRingCat.of R), PrimeSpectrum.basicOpen r) := StructureSheaf.openAlgebra R (op (PrimeSpectrum.basicOpen r))
  haveI : IsLocalization.Away r Γ(Spec (CommRingCat.of R), PrimeSpectrum.basicOpen r) := StructureSheaf.IsLocalization.to_basicOpen R r
  letI : Algebra S Γ(Spec (CommRingCat.of S), PrimeSpectrum.basicOpen (φ r)) := StructureSheaf.openAlgebra S (op (PrimeSpectrum.basicOpen (φ r)))
  haveI : IsLocalization.Away (φ r) Γ(Spec (CommRingCat.of S), PrimeSpectrum.basicOpen (φ r)) := StructureSheaf.IsLocalization.to_basicOpen S (φ r)
  let eR := IsLocalization.algEquiv (Submonoid.powers r)
    Γ(Spec (CommRingCat.of R), PrimeSpectrum.basicOpen r) (Localization.Away r)
  let eS := IsLocalization.algEquiv (Submonoid.powers (φ r))
    Γ(Spec (CommRingCat.of S), PrimeSpectrum.basicOpen (φ r)) (Localization.Away (φ r))
  let pb := ((Spec.map (CommRingCat.ofHom φ)).app (PrimeSpectrum.basicOpen r) ≫ (Spec (CommRingCat.of S)).presheaf.map
      (homOfLE (fun _ hP => hP : PrimeSpectrum.basicOpen (φ r) ≤ (Spec.map (CommRingCat.ofHom φ)) ⁻¹ᵁ PrimeSpectrum.basicOpen r)).op).hom
  have hcomm : (IsLocalization.Away.lift r hu).comp eR.toRingHom = eS.toRingHom.comp pb := by
    apply IsLocalization.ringHom_ext (Submonoid.powers r); ext c
    exact ((congr_arg (IsLocalization.Away.lift r hu) (eR.commutes c)).trans (IsLocalization.Away.lift_eq r hu c)).trans ((congr_arg eS (sppbal φ r c)).trans (eS.commutes (φ c))).symm
  exact RingHom.congr_fun hcomm a
private lemma spprre {X Y T : Scheme.{u}} (g : Y ⟶ X) (f : X ⟶ T) (U : T.Opens) (V : X.Opens) (W : Y.Opens) (hr : V ≤ f ⁻¹ᵁ U) (hpre : W ≤ g ⁻¹ᵁ V) (hpreS : W ≤ (g ≫ f) ⁻¹ᵁ U) (a : Γ(T, U)) :
    (g.app V ≫ Y.presheaf.map (homOfLE hpre).op).hom
      ((f.app U ≫ X.presheaf.map (homOfLE hr).op).hom a) =
    ((g ≫ f).app U ≫ Y.presheaf.map (homOfLE hpreS).op).hom a := by
  have hnat := g.naturality (homOfLE hr).op =≫ Y.presheaf.map (homOfLE hpre).op
  have hmc : Y.presheaf.map ((TopologicalSpace.Opens.map g.base).map (homOfLE hr).op.unop).op ≫
      Y.presheaf.map (homOfLE hpre).op = Y.presheaf.map (homOfLE hpreS).op :=
    (Y.presheaf.map_comp _ _).symm
  have hc : (f.app U ≫ X.presheaf.map (homOfLE hr).op) ≫ (g.app V ≫ Y.presheaf.map (homOfLE hpre).op) =
      (g ≫ f).app U ≫ Y.presheaf.map (homOfLE hpreS).op :=
    (Category.assoc _ _ _).trans ((f.app U ≫= ((Category.assoc _ _ _).symm.trans (hnat.trans ((Category.assoc _ _ _).trans (g.app (f ⁻¹ᵁ U) ≫= hmc))))).trans
      ((Category.assoc _ _ _).symm.trans ((Scheme.Hom.comp_app g f U).symm =≫ _)))
  exact ConcreteCategory.congr_hom hc a
lemma toAw_sp {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) {T : Scheme.{u}} (f : Spec (CommRingCat.of R) ⟶ T) (U : T.Opens) (r : R) (hr : PrimeSpectrum.basicOpen r ≤ f ⁻¹ᵁ U) :
    (letI : Algebra R (Localization.Away (φ r)) := ((algebraMap S (Localization.Away (φ r))).comp φ).toAlgebra
     (IsLocalization.Away.lift r
       (show IsUnit (algebraMap R (Localization.Away (φ r)) r) from IsLocalization.Away.algebraMap_isUnit (φ r))).comp (toAw f U r hr)) =
    toAw (Spec.map (CommRingCat.ofHom φ) ≫ f) U (φ r)
      (fun P hP => hr (show (Spec.map (CommRingCat.ofHom φ)).base P ∈ PrimeSpectrum.basicOpen r from hP)) :=
  letI : Algebra S Γ(Spec (CommRingCat.of S), PrimeSpectrum.basicOpen (φ r)) := StructureSheaf.openAlgebra S (op (PrimeSpectrum.basicOpen (φ r)))
  haveI : IsLocalization.Away (φ r) Γ(Spec (CommRingCat.of S), PrimeSpectrum.basicOpen (φ r)) := StructureSheaf.IsLocalization.to_basicOpen S (φ r)
  RingHom.ext fun a => (spawcm φ r
    ((f.app U ≫ (Spec (CommRingCat.of R)).presheaf.map (homOfLE hr).op).hom a)).trans
    (congr_arg (IsLocalization.algEquiv (Submonoid.powers (φ r))
      Γ(Spec (CommRingCat.of S), PrimeSpectrum.basicOpen (φ r)) (Localization.Away (φ r)))
      (spprre (Spec.map (CommRingCat.ofHom φ)) f U
        (PrimeSpectrum.basicOpen r) (PrimeSpectrum.basicOpen (φ r)) hr (fun _ hP => hP) _ a))
lemma fibore {R : Type u} [CommRing R] {ι : Type*} (V : ι → (Spec (CommRingCat.of R)).Opens) (hcov : ⨆ i, V i = ⊤) :
    ∃ (m : ℕ) (r : Fin m → R) (idx : Fin m → ι), Ideal.span (Set.range r) = ⊤ ∧
      ∀ l : Fin m, PrimeSpectrum.basicOpen (r l) ≤ V (idx l) := by
  classical
  have hpoint : ∀ P : PrimeSpectrum R, ∃ (f : R) (i : ι),
      P ∈ PrimeSpectrum.basicOpen f ∧ PrimeSpectrum.basicOpen f ≤ V i := fun P => by
    have hmem : P ∈ ⨆ i, V i := hcov.symm ▸ trivial
    rcases TopologicalSpace.Opens.mem_iSup.mp hmem with ⟨i, hPi⟩
    rcases PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff.mp
      ((V i).isOpen.mem_nhds hPi) with ⟨_, ⟨f, rfl⟩, hPf, hfV⟩
    exact ⟨f, i, hPf, hfV⟩
  choose fr ir hPr hrV using hpoint
  have htop : (Set.univ : Set (PrimeSpectrum R)) ⊆
      ⋃ P : PrimeSpectrum R, (PrimeSpectrum.basicOpen (fr P) : Set (PrimeSpectrum R)) :=
    fun P _ => Set.mem_iUnion.mpr ⟨P, hPr P⟩
  rcases isCompact_univ.elim_finite_subcover _
    (fun P => (PrimeSpectrum.basicOpen (fr P)).isOpen) htop with ⟨F, hF⟩
  let l := F.toList
  refine ⟨l.length, fun k => fr (l.get k), fun k => ir (l.get k), ?_,
    fun k => hrV (l.get k)⟩
  by_contra hne
  rcases Ideal.exists_le_maximal _ hne with ⟨M, hMm, hle⟩
  let PM : PrimeSpectrum R := ⟨M, hMm.isPrime⟩
  rcases Set.mem_iUnion₂.mp (hF (Set.mem_univ PM)) with ⟨P, hPF, hPM⟩
  rcases List.mem_iff_get.mp (Finset.mem_toList.mpr hPF) with ⟨k, rfl⟩
  exact hPM (hle (Ideal.subset_span ⟨k, rfl⟩))
private lemma awdoli {R L B : Type u} [CommRing R] [CommRing L] [CommRing B] [Algebra R L] [Algebra L B] (r : R) [IsLocalization.Away r L] (huB : IsUnit (algebraMap L B (algebraMap R L r)))
    {A : Type u} [CommRing A] (α : A →+* Localization.Away (algebraMap R L r))
    (β : A →+* L)
    (h1 : (letI : Algebra R (Localization.Away (algebraMap R L r)) := ((algebraMap L (Localization.Away (algebraMap R L r))).comp (algebraMap R L)).toAlgebra
           (IsLocalization.Away.lift r
             (show IsUnit (algebraMap R (Localization.Away (algebraMap R L r)) r) from IsLocalization.Away.algebraMap_isUnit (algebraMap R L r))).comp β) = α) :
    (IsLocalization.Away.lift (algebraMap R L r) huB).comp α = (algebraMap L B).comp β := by
  letI : Algebra R (Localization.Away (algebraMap R L r)) := ((algebraMap L (Localization.Away (algebraMap R L r))).comp (algebraMap R L)).toAlgebra
  have hu : IsUnit (algebraMap R (Localization.Away (algebraMap R L r)) r) := IsLocalization.Away.algebraMap_isUnit (algebraMap R L r)
  rw [← h1, ← RingHom.comp_assoc]
  have heq : (IsLocalization.Away.lift (algebraMap R L r) huB).comp (IsLocalization.Away.lift r hu) =
      algebraMap L B := by
    apply IsLocalization.ringHom_ext (Submonoid.powers r); ext c
    exact (congr_arg (IsLocalization.Away.lift (algebraMap R L r) huB)
      (IsLocalization.Away.lift_eq r hu c)).trans
      (IsLocalization.Away.lift_eq (algebraMap R L r) huB (algebraMap R L c))
  rw [heq]
lemma fSawag {R : Type u} [CommRing R] {T : Scheme.{u}} (s : FSec T) (f : Spec (CommRingCat.of R) ⟶ T) (U₁ U₂ : T.affineOpens) (r : R) (h₁ : PrimeSpectrum.basicOpen r ≤ f ⁻¹ᵁ U₁.1)
    (h₂ : PrimeSpectrum.basicOpen r ≤ f ⁻¹ᵁ U₂.1) :
    AF2.map (toAw f U₁.1 r h₁) (s.sec U₁) =
      AF2.map (toAw f U₂.1 r h₂) (s.sec U₂) := by
  let L := Localization.Away r
  let g : Spec (CommRingCat.of L) ⟶ T := Spec.map (CommRingCat.ofHom (algebraMap R L)) ≫ f
  have hg_sub : ∀ P : Spec (CommRingCat.of L), g.base P ∈ (U₁.1 ⊓ U₂.1 : T.Opens) := fun P => by
    have hPr : (Spec.map (CommRingCat.ofHom (algebraMap R L))).base P ∈
        PrimeSpectrum.basicOpen r := fun hmem =>
      P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem
        (IsLocalization.Away.algebraMap_isUnit r))
    exact ⟨h₁ hPr, h₂ hPr⟩
  let SubW := {W : T.affineOpens // W.1 ≤ U₁.1 ⊓ U₂.1}
  have hcov : (⨆ W : SubW, g ⁻¹ᵁ W.1.1) = ⊤ := by
    rw [eq_top_iff]; intro P _
    rcases Scheme.isBasis_affineOpens T |>.exists_subset_of_mem_open (hg_sub P)
      (U₁.1 ⊓ U₂.1).isOpen with ⟨_, ⟨W, hWa, rfl⟩, hPW, hWU⟩
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨W, hWa⟩, hWU⟩, hPW⟩
  rcases fibore (fun W : SubW => g ⁻¹ᵁ W.1.1) hcov
    with ⟨m, t, Wf, htspan, htW⟩
  have heq_k : ∀ k : Fin m, AF2.map (algebraMap L (Localization.Away (t k)))
        (AF2.map (toAw f U₁.1 r h₁) (s.sec U₁)) =
      AF2.map (algebraMap L (Localization.Away (t k)))
        (AF2.map (toAw f U₂.1 r h₂) (s.sec U₂)) := fun k => by
    have hside : ∀ (U : T.affineOpens) (hU : PrimeSpectrum.basicOpen r ≤ f ⁻¹ᵁ U.1)
        (hWU : (Wf k).1.1 ≤ U.1),
        AF2.map (algebraMap L (Localization.Away (t k)))
          (AF2.map (toAw f U.1 r hU) (s.sec U)) =
        AF2.map (toAw g (Wf k).1.1 (t k) (htW k)) (s.sec (Wf k).1) := by
      intro U hU hWU
      rw [← s.compat U (Wf k).1 hWU, AF2.map_comp, AF2.map_comp, toAw_le g hWU (t k) (htW k)]
      refine af2_cgr (fun a => RingHom.congr_fun ?_ a) _
      symm
      have h1 := toAw_sp (algebraMap R L) f U.1 r hU
      have h1u : IsUnit (algebraMap L (Localization.Away (algebraMap R L r)) (algebraMap R L r)) := IsLocalization.Away.algebraMap_isUnit _
      have hrL : IsUnit (algebraMap R L r) := IsLocalization.Away.algebraMap_isUnit r
      have h2 := tore g U.1 (r₁ := algebraMap R L r) (r₂ := t k)
        (fun P hP => hU hP)
        (fun P _ hmem => P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hrL))
        (hrL.map (algebraMap L (Localization.Away (t k))))
      exact h2.symm.trans (awdoli r (hrL.map (algebraMap L (Localization.Away (t k)))) _ _ h1)
    rw [hside U₁ h₁ ((Wf k).2.trans inf_le_left), hside U₂ h₂ ((Wf k).2.trans inf_le_right)]
  exact af2_eq t htspan heq_k
lemma fSeveu {R : Type u} [CommRing R] {T : Scheme.{u}} (s : FSec T) (f : Spec (CommRingCat.of R) ⟶ T) :
    ∃! x : AF2 R, ∀ (U : T.affineOpens) (r : R)
      (hr : PrimeSpectrum.basicOpen r ≤ f ⁻¹ᵁ U.1),
      AF2.map (algebraMap R (Localization.Away r)) x =
        AF2.map (toAw f U.1 r hr) (s.sec U) := by
  have hcov : (⨆ U : T.affineOpens, f ⁻¹ᵁ U.1) = ⊤ := by
    rw [eq_top_iff]; intro P _
    rcases (Scheme.isBasis_affineOpens T).exists_subset_of_mem_open (Set.mem_univ (f.base P))
      isOpen_univ with ⟨_, ⟨U, hUa, rfl⟩, hPU, _⟩
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨U, hUa⟩, hPU⟩
  rcases fibore (fun U : T.affineOpens => f ⁻¹ᵁ U.1) hcov
    with ⟨m, g, Uf, hgspan, hgU⟩
  rcases afgl g hgspan
    (fun i => AF2.map (toAw f (Uf i).1 (g i) (hgU i)) (s.sec (Uf i)))
    (fun i j => by
      rw [AF2.map_comp, AF2.map_comp]
      have hle_i : PrimeSpectrum.basicOpen (g i * g j) ≤ PrimeSpectrum.basicOpen (g i) :=
        fun P hP hgi => hP (Ideal.mul_mem_right (g j) _ hgi)
      have hle_j : PrimeSpectrum.basicOpen (g i * g j) ≤ PrimeSpectrum.basicOpen (g j) :=
        fun P hP hgj => hP (Ideal.mul_mem_left _ (g i) hgj)
      rw [tore f (Uf i).1 (hgU i) hle_i _, tore f (Uf j).1 (hgU j) hle_j _]
      exact fSawag s f (Uf i) (Uf j) (g i * g j)
        (hle_i.trans (hgU i)) (hle_j.trans (hgU j))) with ⟨x, hx, huniq⟩
  refine ⟨x, fun U r hr => ?_, fun y hy => huniq y fun i => hy (Uf i) (g i) (hgU i)⟩
  let L := Localization.Away r
  let gL : Fin m → L := fun i => algebraMap R L (g i)
  have hgL : Ideal.span (Set.range gL) = ⊤ := by
    have : Ideal.span (Set.range gL) = (Ideal.span (Set.range g)).map (algebraMap R L) := by
      rw [Ideal.map_span]; congr 1; ext z; simp [gL]
    rw [this, hgspan, Ideal.map_top]
  suffices hall : ∀ i : Fin m, AF2.map (algebraMap L (Localization.Away (gL i)))
        (AF2.map (algebraMap R L) x) =
      AF2.map (algebraMap L (Localization.Away (gL i)))
        (AF2.map (toAw f U.1 r hr) (s.sec U)) by
    exact af2_eq gL hgL hall
  intro i
  letI algRi : Algebra R (Localization.Away (gL i)) := ((algebraMap L (Localization.Away (gL i))).comp (algebraMap R L)).toAlgebra
  have hrg_u : IsUnit (algebraMap R (Localization.Away (gL i)) (r * g i)) := by
    change IsUnit ((algebraMap L (Localization.Away (gL i))) (algebraMap R L (r * g i)))
    rw [map_mul, map_mul]
    exact ((IsLocalization.Away.algebraMap_isUnit r).map _).mul
      (IsLocalization.Away.algebraMap_isUnit (gL i))
  let ψ : Localization.Away (r * g i) →+* Localization.Away (gL i) := IsLocalization.Away.lift (r * g i) hrg_u
  have hle_r : PrimeSpectrum.basicOpen (r * g i) ≤ PrimeSpectrum.basicOpen r :=
    fun P hP h1 => hP (Ideal.mul_mem_right _ _ h1)
  have hle_g : PrimeSpectrum.basicOpen (r * g i) ≤ PrimeSpectrum.basicOpen (g i) :=
    fun P hP h1 => hP (Ideal.mul_mem_left _ _ h1)
  let ιr : Localization.Away r →+* Localization.Away (r * g i) := IsLocalization.Away.lift r
      (isUnit_of_mul_isUnit_left (y := algebraMap _ (Localization.Away (r * g i)) (g i))
        (by rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (r * g i)))
  let ιg : Localization.Away (g i) →+* Localization.Away (r * g i) := IsLocalization.Away.lift (g i)
      (isUnit_of_mul_isUnit_right (x := algebraMap _ (Localization.Away (r * g i)) r)
        (by rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (r * g i)))
  have hψr : ψ.comp ιr = algebraMap L (Localization.Away (gL i)) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers r)
    ext c; dsimp only [RingHom.comp_apply, ιr, ψ]
    rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]; rfl
  have hψg : (ψ.comp ιg).comp (algebraMap R (Localization.Away (g i))) =
      (algebraMap L (Localization.Away (gL i))).comp (algebraMap R L) := by
    ext c; dsimp only [RingHom.comp_apply, ιg, ψ]
    rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]; rfl
  have hrg := tore f (Uf i).1 (hgU i) hle_g
    (isUnit_of_mul_isUnit_right (x := algebraMap R (Localization.Away (r * g i)) r)
      (by rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (r * g i)))
  have hrr := tore f U.1 hr hle_r
    (isUnit_of_mul_isUnit_left (y := algebraMap R (Localization.Away (r * g i)) (g i))
      (by rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (r * g i)))
  calc AF2.map (algebraMap L (Localization.Away (gL i))) (AF2.map (algebraMap R L) x)
      = AF2.map (ψ.comp ιg) (AF2.map (algebraMap R (Localization.Away (g i))) x) := by
          rw [AF2.map_comp, ← hψg, ← AF2.map_comp]
    _ = AF2.map ψ (AF2.map (toAw f (Uf i).1 (r * g i) (hle_g.trans (hgU i)))
          (s.sec (Uf i))) := by
          rw [hx i, AF2.map_comp, RingHom.comp_assoc, hrg, ← AF2.map_comp]
    _ = AF2.map ψ (AF2.map (toAw f U.1 (r * g i) (hle_r.trans hr))
          (s.sec U)) := by
          rw [fSawag s f (Uf i) U (r * g i) (hle_g.trans (hgU i)) (hle_r.trans hr)]
    _ = AF2.map (algebraMap L (Localization.Away (gL i)))
          (AF2.map (toAw f U.1 r hr) (s.sec U)) := by
          rw [← hrr, ← AF2.map_comp, AF2.map_comp ιr ψ, hψr]
noncomputable def FSec.eval {R : Type u} [CommRing R] {T : Scheme.{u}}
    (s : FSec T) (f : Spec (CommRingCat.of R) ⟶ T) : AF2 R :=
  (fSeveu s f).choose
lemma FSec.eval_spec {R : Type u} [CommRing R] {T : Scheme.{u}} (s : FSec T) (f : Spec (CommRingCat.of R) ⟶ T) (U : T.affineOpens) (r : R) (hr : PrimeSpectrum.basicOpen r ≤ f ⁻¹ᵁ U.1) :
    AF2.map (algebraMap R (Localization.Away r)) (s.eval f) =
      AF2.map (toAw f U.1 r hr) (s.sec U) :=
  (fSeveu s f).choose_spec.1 U r hr
lemma FSec.eval_precomp {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) {T : Scheme.{u}} (s : FSec T) (f : Spec (CommRingCat.of R) ⟶ T) :
    s.eval (Spec.map (CommRingCat.ofHom φ) ≫ f) = AF2.map φ (s.eval f) := by
  symm
  have hcov : (⨆ U : T.affineOpens, f ⁻¹ᵁ U.1) = ⊤ := by
    rw [eq_top_iff]; intro P _
    rcases (Scheme.isBasis_affineOpens T).exists_subset_of_mem_open (Set.mem_univ (f.base P))
      isOpen_univ with ⟨_, ⟨U, hUa, rfl⟩, hPU, _⟩
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨U, hUa⟩, hPU⟩
  rcases fibore (fun U : T.affineOpens => f ⁻¹ᵁ U.1) hcov
    with ⟨m, g, Uf, hgspan, hgU⟩
  let gS : Fin m → S := fun i => φ (g i)
  have hgS : Ideal.span (Set.range gS) = ⊤ := by
    have : Ideal.span (Set.range gS) = (Ideal.span (Set.range g)).map φ := by
      rw [Ideal.map_span]; congr 1; ext z; simp [gS]
    rw [this, hgspan, Ideal.map_top]
  have heq : ∀ i : Fin m, AF2.map (algebraMap S (Localization.Away (gS i))) (AF2.map φ (s.eval f)) = AF2.map (algebraMap S (Localization.Away (gS i)))
        (s.eval (Spec.map (CommRingCat.ofHom φ) ≫ f)) := fun i => by
    rw [s.eval_spec (Spec.map (CommRingCat.ofHom φ) ≫ f) (Uf i) (gS i) (fun P hP => hgU i hP), ← toAw_sp φ f (Uf i).1 (g i) (hgU i), ← AF2.map_comp,
      ← s.eval_spec f (Uf i) (g i) (hgU i), AF2.map_comp, AF2.map_comp]
    exact af2_cgr (fun r => by simp [IsLocalization.Away.lift_eq]; rfl) _
  exact (af2_eq gS hgS fun i => (heq i).symm).symm
lemma FSec.eval_fromSpec {T : Scheme.{u}} (s : FSec T) (U : T.affineOpens) :
    s.eval U.2.fromSpec = s.sec U := by
  have hr1 : PrimeSpectrum.basicOpen (1 : Γ(T, U.1)) ≤ U.2.fromSpec ⁻¹ᵁ U.1 := by
    intro P _
    have hrange : Set.range U.2.fromSpec.base ⊆ (U.1 : Set T) := by
      rw [← U.2.range_fromSpec]
    exact hrange ⟨P, rfl⟩
  have hsp := s.eval_spec U.2.fromSpec U 1 hr1
  have heq : toAw U.2.fromSpec U.1 1 hr1 =
      algebraMap Γ(T, U.1) (Localization.Away (1 : Γ(T, U.1))) := by
    ext a
    dsimp only [toAw, RingHom.comp_apply]
    have happ : (U.2.fromSpec.app U.1 ≫ (Spec (CommRingCat.of Γ(T, U.1))).presheaf.map (homOfLE hr1).op).hom a =
        (StructureSheaf.toOpen Γ(T, U.1) (PrimeSpectrum.basicOpen 1)).hom a := by
      have hfs := U.2.fromSpec_app_self =≫ (Spec Γ(T, U.1)).presheaf.map (homOfLE hr1).op
      have hmc : (Spec Γ(T, U.1)).presheaf.map (eqToHom U.2.fromSpec_preimage_self).op ≫ (Spec Γ(T, U.1)).presheaf.map (homOfLE hr1).op = (Spec Γ(T, U.1)).presheaf.map
            (homOfLE (le_top : PrimeSpectrum.basicOpen (1 : Γ(T, U.1)) ≤ ⊤)).op :=
        ((Spec Γ(T, U.1)).presheaf.map_comp _ _).symm
      rw [Category.assoc, hmc] at hfs
      exact ConcreteCategory.congr_hom hfs a
    letI : Algebra Γ(T, U.1)
        Γ(Spec (CommRingCat.of Γ(T, U.1)), PrimeSpectrum.basicOpen (1 : Γ(T, U.1))) :=
      StructureSheaf.openAlgebra Γ(T, U.1) (op (PrimeSpectrum.basicOpen (1 : Γ(T, U.1))))
    haveI : IsLocalization.Away (1 : Γ(T, U.1))
        Γ(Spec (CommRingCat.of Γ(T, U.1)), PrimeSpectrum.basicOpen (1 : Γ(T, U.1))) :=
      StructureSheaf.IsLocalization.to_basicOpen Γ(T, U.1) (1 : Γ(T, U.1))
    exact (congr_arg _ happ).trans (AlgEquiv.commutes (IsLocalization.algEquiv (Submonoid.powers (1 : Γ(T, U.1)))
        Γ(Spec (CommRingCat.of Γ(T, U.1)), PrimeSpectrum.basicOpen (1 : Γ(T, U.1)))
        (Localization.Away (1 : Γ(T, U.1)))) a)
  rw [heq] at hsp
  have hbij : Function.Bijective (algebraMap Γ(T, U.1) (Localization.Away (1 : Γ(T, U.1)))) := (IsLocalization.atOne Γ(T, U.1) (Localization.Away (1 : Γ(T, U.1)))).bijective
  exact (af2_iso (RingEquiv.ofBijective _ hbij)).1 hsp
noncomputable def FSec.pullback {T₁ T₂ : Scheme.{u}} (f : T₁ ⟶ T₂)
    (s : FSec T₂) : FSec T₁ where
  sec V := s.eval (V.2.fromSpec ≫ f)
  compat V W h := by
    have hfac : Spec.map (T₁.presheaf.map (homOfLE h).op) ≫ V.2.fromSpec = W.2.fromSpec := IsAffineOpen.map_fromSpec V.2 W.2 (homOfLE h).op
    have hp := s.eval_precomp (T₁.presheaf.map (homOfLE h).op).hom (V.2.fromSpec ≫ f)
    rw [CommRingCat.ofHom_hom, ← Category.assoc, hfac] at hp; exact hp.symm
noncomputable def fBig : Scheme.{u}ᵒᵖ ⥤ Type u where
  obj T := FSec T.unop
  map f := TypeCat.ofHom (FSec.pullback f.unop)
  map_id T := by
    ext s; refine FSec.ext_sec fun U => ?_
    change s.eval (U.2.fromSpec ≫ 𝟙 T.unop) = s.sec U
    rw [Category.comp_id, s.eval_fromSpec]
  map_comp {T₃ T₂ T₁} f g := by
    ext s; refine FSec.ext_sec fun W => ?_
    change s.eval (W.2.fromSpec ≫ g.unop ≫ f.unop) = (s.pullback f.unop).eval (W.2.fromSpec ≫ g.unop)
    symm
    refine (fSeveu (s.pullback f.unop) (W.2.fromSpec ≫ g.unop)).unique
      (fSeveu _ _).choose_spec.1 fun V r hr => ?_
    let hWg := W.2.fromSpec ≫ g.unop
    let L := Localization.Away r
    let ιr : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of Γ(T₁.unop, W.1)) := Spec.map (CommRingCat.ofHom (algebraMap _ L))
    have hfactor : ιr ≫ hWg =
        Spec.map (CommRingCat.ofHom (toAw hWg V.1 r hr)) ≫ V.2.fromSpec :=
      awfr hWg V r hr
    calc AF2.map (algebraMap _ L) (s.eval (hWg ≫ f.unop))
        = s.eval (ιr ≫ hWg ≫ f.unop) := (s.eval_precomp _ _).symm
      _ = s.eval (Spec.map (CommRingCat.ofHom (toAw hWg V.1 r hr)) ≫
            (V.2.fromSpec ≫ f.unop)) := by rw [← Category.assoc, hfactor, Category.assoc]
      _ = AF2.map (toAw hWg V.1 r hr) ((s.pullback f.unop).sec V) := s.eval_precomp _ _
noncomputable def fSecEq (R : Type u) [CommRing R] :
    FSec (Spec (CommRingCat.of R)) ≃ AF2 R where
  toFun s := s.eval (𝟙 (Spec (CommRingCat.of R)))
  invFun x :=
    { sec := fun U => AF2.map
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ U.2.fromSpec.appTop ≫ (Scheme.ΓSpecIso Γ(Spec (CommRingCat.of R), U.1)).hom).hom x
      compat := fun U V h => by
        rw [AF2.map_comp]; refine congr_fun (congr_arg AF2.map ?_) x
        have h1 : ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ U.2.fromSpec.appTop ≫ (Scheme.ΓSpecIso Γ(Spec (CommRingCat.of R), U.1)).hom) ≫ (Spec (CommRingCat.of R)).presheaf.map (homOfLE h).op =
            (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ V.2.fromSpec.appTop ≫
            (Scheme.ΓSpecIso Γ(Spec (CommRingCat.of R), V.1)).hom := by
          rw [Category.assoc, Category.assoc, ← gSp_top ((Spec (CommRingCat.of R)).presheaf.map (homOfLE h).op), Iso.hom_inv_id_assoc,
            ← reassoc_of% (Scheme.Hom.comp_appTop (Spec.map ((Spec (CommRingCat.of R)).presheaf.map (homOfLE h).op)) U.2.fromSpec), IsAffineOpen.map_fromSpec U.2 V.2 (homOfLE h).op]
        exact congr_arg CommRingCat.Hom.hom h1 }
  left_inv s := FSec.ext_sec fun U => by
    dsimp only
    let ρ := (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ U.2.fromSpec.appTop ≫ (Scheme.ΓSpecIso Γ(Spec (CommRingCat.of R), U.1)).hom
    have hfac : U.2.fromSpec = Spec.map (CommRingCat.ofHom ρ.hom) ≫ 𝟙 _ := by
      rw [Category.comp_id, CommRingCat.ofHom_hom]; exact spof U.2.fromSpec
    conv_rhs => rw [← s.eval_fromSpec U, hfac]
    exact (s.eval_precomp ρ.hom (𝟙 _)).symm
  right_inv x := by
    let Utop : (Spec (CommRingCat.of R)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
    let mkS : FSec (Spec (CommRingCat.of R)) :=
      { sec := fun U => AF2.map
          ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ U.2.fromSpec.appTop ≫ (Scheme.ΓSpecIso Γ(Spec (CommRingCat.of R), U.1)).hom).hom x
        compat := fun U V h => by
          rw [AF2.map_comp]; refine congr_fun (congr_arg AF2.map ?_) x
          have h1 : ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ U.2.fromSpec.appTop ≫ (Scheme.ΓSpecIso Γ(Spec (CommRingCat.of R), U.1)).hom) ≫ (Spec (CommRingCat.of R)).presheaf.map (homOfLE h).op =
              (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ V.2.fromSpec.appTop ≫
              (Scheme.ΓSpecIso Γ(Spec (CommRingCat.of R), V.1)).hom := by
            rw [Category.assoc, Category.assoc, ← gSp_top ((Spec (CommRingCat.of R)).presheaf.map (homOfLE h).op), Iso.hom_inv_id_assoc,
              ← reassoc_of% (Scheme.Hom.comp_appTop (Spec.map ((Spec (CommRingCat.of R)).presheaf.map (homOfLE h).op)) U.2.fromSpec), IsAffineOpen.map_fromSpec U.2 V.2 (homOfLE h).op]
          exact congr_arg CommRingCat.Hom.hom h1 }
    have h1 : FSec.eval (R := Γ(Spec (CommRingCat.of R), Utop.1)) mkS Utop.2.fromSpec =
        mkS.sec Utop := FSec.eval_fromSpec mkS Utop
    have hfs : Spec.map (Scheme.ΓSpecIso (CommRingCat.of R)).hom ≫ Utop.2.fromSpec =
        𝟙 (Spec (CommRingCat.of R)) := by
      change Spec.map (Scheme.ΓSpecIso (CommRingCat.of R)).hom ≫ (isAffineOpen_top (Spec (CommRingCat.of R))).fromSpec = _
      rw [IsAffineOpen.fromSpec_top, SpecMap_ΓSpecIso_hom]; exact (Spec (CommRingCat.of R)).isoSpec.hom_inv_id
    have hp := FSec.eval_precomp (R := Γ(Spec (CommRingCat.of R), Utop.1)) (S := R)
      (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom mkS Utop.2.fromSpec
    rw [CommRingCat.ofHom_hom, hfs] at hp
    refine hp.trans ((congr_arg (AF2.map _) h1).trans ?_)
    let ρ := (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ Utop.2.fromSpec.appTop ≫ (Scheme.ΓSpecIso Γ(Spec (CommRingCat.of R), Utop.1)).hom
    have hρ : ρ ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom = 𝟙 (CommRingCat.of R) := by
      dsimp only [ρ]
      rw [Category.assoc, Category.assoc, ← gSp_top (Scheme.ΓSpecIso (CommRingCat.of R)).hom, Iso.hom_inv_id_assoc,
        ← reassoc_of% (Scheme.Hom.comp_appTop (Spec.map (Scheme.ΓSpecIso (CommRingCat.of R)).hom)
          Utop.2.fromSpec), hfs, Scheme.Hom.id_appTop, Category.id_comp, Iso.inv_hom_id]
    have hid : ((Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom).comp ρ.hom = RingHom.id R := by
      rw [← CommRingCat.hom_comp, hρ, CommRingCat.hom_id]
    exact (AF2.map_comp ρ.hom (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom x).trans
      (by rw [hid, AF2.map_id])
lemma fSevpb {R : Type u} [CommRing R] {T : Scheme.{u}} (s : FSec T) (f : Spec (CommRingCat.of R) ⟶ T) :
    s.eval f = fSecEq R (s.pullback f) := by
  let Utop : (Spec (CommRingCat.of R)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  have h1 : FSec.eval (R := Γ(Spec (CommRingCat.of R), Utop.1)) (s.pullback f) Utop.2.fromSpec =
      FSec.eval (R := Γ(Spec (CommRingCat.of R), Utop.1)) s (Utop.2.fromSpec ≫ f) :=
    FSec.eval_fromSpec (s.pullback f) Utop
  have hfs : Spec.map (Scheme.ΓSpecIso (CommRingCat.of R)).hom ≫ Utop.2.fromSpec =
      𝟙 (Spec (CommRingCat.of R)) := by
    change Spec.map (Scheme.ΓSpecIso (CommRingCat.of R)).hom ≫ (isAffineOpen_top (Spec (CommRingCat.of R))).fromSpec = _
    rw [IsAffineOpen.fromSpec_top, SpecMap_ΓSpecIso_hom]; exact (Spec (CommRingCat.of R)).isoSpec.hom_inv_id
  let ι : Γ(Spec (CommRingCat.of R), Utop.1) →+* R := (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
  have ha := FSec.eval_precomp (R := Γ(Spec (CommRingCat.of R), Utop.1)) (S := R)
    ι (s.pullback f) Utop.2.fromSpec
  have hb := FSec.eval_precomp (R := Γ(Spec (CommRingCat.of R), Utop.1)) (S := R)
    ι s (Utop.2.fromSpec ≫ f)
  rw [CommRingCat.ofHom_hom, hfs] at ha
  rw [CommRingCat.ofHom_hom, ← Category.assoc, hfs, Category.id_comp] at hb
  exact hb.trans ((congr_arg (AF2.map ι) h1.symm).trans ha.symm)
lemma fSna {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (s : FSec (Spec (CommRingCat.of R))) :
    fSecEq S (s.pullback (Spec.map (CommRingCat.ofHom φ))) =
      AF2.map φ (fSecEq R s) := by
  rw [← fSevpb s (Spec.map (CommRingCat.ofHom φ))]
  have hp := s.eval_precomp φ (𝟙 (Spec (CommRingCat.of R)))
  rw [Category.comp_id] at hp
  exact hp
lemma fBza : Presieve.IsSheaf Scheme.zariskiTopology.{u} fBig.{u} := by
  rw [Scheme.zariskiTopology, Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange]
  intro T S hS x hx
  rcases Scheme.exists_cover_of_mem_pretopology
    hS with ⟨𝒰, rfl⟩
  have hglue_spec : ∀ {R : Type u} [CommRing R] (f : Spec (CommRingCat.of R) ⟶ T),
      ∃! a : AF2 R, ∀ (i : 𝒰.I₀) (r : R) (W : (𝒰.X i).affineOpens)
        (g : Spec (CommRingCat.of (Localization.Away r)) ⟶ 𝒰.X i),
        g ≫ 𝒰.f i = Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))) ≫ f →
        AF2.map (algebraMap R (Localization.Away r)) a =
          (x (𝒰.f i) (Presieve.ofArrows.mk i)).eval g := by
    intro R _ f
    let Idx := Σ i : 𝒰.I₀, (𝒰.X i).affineOpens
    have hcov : (⨆ p : Idx, f ⁻¹ᵁ (𝒰.f p.1 ''ᵁ p.2.1)) = ⊤ := by
      rw [eq_top_iff]; intro P _
      let i := 𝒰.idx (f.base P)
      rcases 𝒰.covers (f.base P) with ⟨y, hy⟩
      rcases (Scheme.isBasis_affineOpens (𝒰.X i)).exists_subset_of_mem_open (Set.mem_univ y)
        isOpen_univ with ⟨_, ⟨W, hWa, rfl⟩, hyW, _⟩
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i, ⟨W, hWa⟩⟩, ⟨y, hyW, hy⟩⟩
    rcases fibore (fun p : Idx => f ⁻¹ᵁ (𝒰.f p.1 ''ᵁ p.2.1)) hcov
      with ⟨m, r, pf, hrspan, hrp⟩
    have hlift : ∀ l : Fin m, ∃ g : Spec (CommRingCat.of (Localization.Away (r l))) ⟶ 𝒰.X (pf l).1, g ≫ 𝒰.f (pf l).1 =
            Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (r l)))) ≫ f := fun l => by
      let i := (pf l).1
      let W := (pf l).2
      have : IsOpenImmersion (𝒰.f i) := 𝒰.map_prop i
      let φl := Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (r l)))) ≫ f
      have hrange : Set.range φl.base ⊆ Set.range (W.1.ι ≫ 𝒰.f i).base := by
        rintro _ ⟨P, rfl⟩
        have hPr : (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (r l))))).base P ∈
            PrimeSpectrum.basicOpen (r l) := fun hm =>
          P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm
            (IsLocalization.Away.algebraMap_isUnit (r l)))
        rcases hrp l hPr with ⟨y, hyW, hy⟩
        exact ⟨⟨y, hyW⟩, hy⟩
      exact ⟨IsOpenImmersion.lift (W.1.ι ≫ 𝒰.f i) φl hrange ≫ W.1.ι,
        by rw [Category.assoc]; exact IsOpenImmersion.lift_fac _ _ _⟩
    choose gl hgl using hlift
    have hcompat_lifts : ∀ {S' : Type u} [CommRing S'] {i₁ i₂ : 𝒰.I₀}
        (g₁ : Spec (CommRingCat.of S') ⟶ 𝒰.X i₁)
        (g₂ : Spec (CommRingCat.of S') ⟶ 𝒰.X i₂),
        g₁ ≫ 𝒰.f i₁ = g₂ ≫ 𝒰.f i₂ →
        (x (𝒰.f i₁) (Presieve.ofArrows.mk i₁)).eval g₁ =
          (x (𝒰.f i₂) (Presieve.ofArrows.mk i₂)).eval g₂ := by
      intro S' _ i₁ i₂ g₁ g₂ h12
      have h1 := hx g₁ g₂ (Presieve.ofArrows.mk i₁) (Presieve.ofArrows.mk i₂) h12
      exact (fSevpb _ g₁).trans ((congr_arg (fSecEq S') h1).trans (fSevpb _ g₂).symm)
    rcases afgl r hrspan
      (fun l => (x (𝒰.f (pf l).1) (Presieve.ofArrows.mk (pf l).1)).eval (gl l))
      (fun l₁ l₂ => by
        let ι₁ : Localization.Away (r l₁) →+* Localization.Away (r l₁ * r l₂) := IsLocalization.Away.lift (r l₁)
          (isUnit_of_mul_isUnit_left (y := algebraMap _ (Localization.Away (r l₁ * r l₂)) (r l₂))
            (by rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (r l₁ * r l₂)))
        let ι₂ : Localization.Away (r l₂) →+* Localization.Away (r l₁ * r l₂) := IsLocalization.Away.lift (r l₂)
          (isUnit_of_mul_isUnit_right (x := algebraMap _ (Localization.Away (r l₁ * r l₂)) (r l₁))
            (by rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (r l₁ * r l₂)))
        refine (FSec.eval_precomp ι₁ (x (𝒰.f (pf l₁).1) (Presieve.ofArrows.mk _))
          (gl l₁)).symm.trans (Eq.trans (hcompat_lifts _ _ ?_)
          (FSec.eval_precomp ι₂ (x (𝒰.f (pf l₂).1) (Presieve.ofArrows.mk _)) (gl l₂)))
        rw [Category.assoc, hgl l₁, Category.assoc, hgl l₂, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
        congr 2; ext c
        simp [ι₁, ι₂, ← CommRingCat.comp_apply, IsLocalization.Away.lift_eq])
      with ⟨a, ha, huniq⟩
    refine ⟨a, fun i r' _ g' hg' => ?_,
      fun b hb => huniq b fun l => hb (pf l).1 (r l) (pf l).2 (gl l) (hgl l)⟩
    let L := Localization.Away r'
    let rL : Fin m → L := fun l => algebraMap R L (r l)
    have hrL : Ideal.span (Set.range rL) = ⊤ := by
      have : Ideal.span (Set.range rL) = (Ideal.span (Set.range r)).map (algebraMap R L) := by
        rw [Ideal.map_span]; congr 1; ext z; simp [rL]
      rw [this, hrspan, Ideal.map_top]
    have hloc : ∀ l : Fin m, AF2.map (algebraMap L (Localization.Away (rL l)))
          (AF2.map (algebraMap R L) a) =
        AF2.map (algebraMap L (Localization.Away (rL l)))
          ((x (𝒰.f i) (Presieve.ofArrows.mk i)).eval g') := fun l => by
      letI : Algebra R (Localization.Away (rL l)) := ((algebraMap L (Localization.Away (rL l))).comp (algebraMap R L)).toAlgebra
      have hu : IsUnit (algebraMap R (Localization.Away (rL l)) (r l)) := IsLocalization.Away.algebraMap_isUnit (rL l)
      let ψ : Localization.Away (r l) →+* Localization.Away (rL l) := IsLocalization.Away.lift (r l) hu
      have hψ : ψ.comp (algebraMap R (Localization.Away (r l))) =
          (algebraMap L (Localization.Away (rL l))).comp (algebraMap R L) := by
        ext c; simp [ψ, IsLocalization.Away.lift_eq]; rfl
      rw [AF2.map_comp, ← hψ, ← AF2.map_comp, ha l]
      refine (FSec.eval_precomp ψ (x (𝒰.f (pf l).1) (Presieve.ofArrows.mk _)) (gl l)).symm.trans (Eq.trans ?_ (FSec.eval_precomp (algebraMap L (Localization.Away (rL l)))
          (x (𝒰.f i) (Presieve.ofArrows.mk i)) g'))
      refine hcompat_lifts _ _ ?_
      rw [Category.assoc, hgl l, Category.assoc, hg', ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hψ]
    exact af2_eq rL hrL hloc
  have hglue_nat : ∀ {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂] (φ : R₁ →+* R₂)
      (f : Spec (CommRingCat.of R₁) ⟶ T),
      AF2.map φ (hglue_spec f).choose =
        (hglue_spec (Spec.map (CommRingCat.ofHom φ) ≫ f)).choose := by
    intro R₁ R₂ _ _ φ f
    let Idx := Σ i : 𝒰.I₀, (𝒰.X i).affineOpens
    have hcov : (⨆ p : Idx, f ⁻¹ᵁ (𝒰.f p.1 ''ᵁ p.2.1)) = ⊤ := by
      rw [eq_top_iff]; intro P _
      let i := 𝒰.idx (f.base P)
      rcases 𝒰.covers (f.base P) with ⟨y, hy⟩
      rcases (Scheme.isBasis_affineOpens (𝒰.X i)).exists_subset_of_mem_open (Set.mem_univ y)
        isOpen_univ with ⟨_, ⟨W, hWa, rfl⟩, hyW, _⟩
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i, ⟨W, hWa⟩⟩, ⟨y, hyW, hy⟩⟩
    rcases fibore (fun p : Idx => f ⁻¹ᵁ (𝒰.f p.1 ''ᵁ p.2.1)) hcov
      with ⟨m, r, pf, hrspan, hrp⟩
    let r₂ : Fin m → R₂ := fun l => φ (r l)
    have hr₂ : Ideal.span (Set.range r₂) = ⊤ := by
      have : Ideal.span (Set.range r₂) = (Ideal.span (Set.range r)).map φ := by
        rw [Ideal.map_span]; congr 1; ext z; simp [r₂]
      rw [this, hrspan, Ideal.map_top]
    have hloc : ∀ l : Fin m, AF2.map (algebraMap R₂ (Localization.Away (r₂ l)))
          (AF2.map φ (hglue_spec f).choose) =
        AF2.map (algebraMap R₂ (Localization.Away (r₂ l)))
          (hglue_spec (Spec.map (CommRingCat.ofHom φ) ≫ f)).choose := fun l => by
      let i := (pf l).1; let W := (pf l).2
      have : IsOpenImmersion (𝒰.f i) := 𝒰.map_prop i
      let φl := Spec.map (CommRingCat.ofHom (algebraMap R₁ (Localization.Away (r l)))) ≫ f
      have hrange : Set.range φl.base ⊆ Set.range (W.1.ι ≫ 𝒰.f i).base := by
        rintro _ ⟨P, rfl⟩
        have hmem : (Spec.map (CommRingCat.ofHom (algebraMap R₁ (Localization.Away (r l))))).base P ∈
            PrimeSpectrum.basicOpen (r l) := fun hm =>
          P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem P.asIdeal hm
            (IsLocalization.Away.algebraMap_isUnit (r l)))
        rcases hrp l hmem with ⟨y, hyW, hy⟩
        exact ⟨⟨y, hyW⟩, hy⟩
      let gl := IsOpenImmersion.lift (W.1.ι ≫ 𝒰.f i) φl hrange ≫ W.1.ι
      have hgl : gl ≫ 𝒰.f i = φl := by rw [Category.assoc]; exact IsOpenImmersion.lift_fac _ _ _
      letI : Algebra R₁ (Localization.Away (r₂ l)) := ((algebraMap R₂ (Localization.Away (r₂ l))).comp φ).toAlgebra
      have hu₂ : IsUnit (algebraMap R₁ (Localization.Away (r₂ l)) (r l)) := IsLocalization.Away.algebraMap_isUnit (r₂ l)
      let ψ : Localization.Away (r l) →+* Localization.Away (r₂ l) := IsLocalization.Away.lift (r l) hu₂
      have hψ : ψ.comp (algebraMap R₁ (Localization.Away (r l))) =
          (algebraMap R₂ (Localization.Away (r₂ l))).comp φ := by
        ext c; simp [ψ, IsLocalization.Away.lift_eq]; rfl
      rw [AF2.map_comp, ← hψ, ← AF2.map_comp, (hglue_spec f).choose_spec.1 i (r l) W gl hgl, (hglue_spec (Spec.map (CommRingCat.ofHom φ) ≫ f)).choose_spec.1 i (r₂ l) W
          (Spec.map (CommRingCat.ofHom ψ) ≫ gl) (by
            rw [Category.assoc, hgl, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hψ, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc])]
      exact (FSec.eval_precomp ψ (x (𝒰.f i) (Presieve.ofArrows.mk i)) gl).symm
    exact af2_eq r₂ hr₂ hloc
  let s₀ : FSec T :=
    { sec := fun U => (hglue_spec U.2.fromSpec).choose
      compat := fun U V h => by
        rw [hglue_nat, CommRingCat.ofHom_hom, IsAffineOpen.map_fromSpec U.2 V.2 (homOfLE h).op] }
  have hs₀_eval : ∀ {R : Type u} [CommRing R] (f : Spec (CommRingCat.of R) ⟶ T),
      s₀.eval f = (hglue_spec f).choose := fun {R} _ f => by
    refine (fSeveu s₀ f).unique (s₀.eval_spec f) fun U r hr => ?_
    rw [hglue_nat]
    have hfac : Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))) ≫ f =
        Spec.map (CommRingCat.ofHom (toAw f U.1 r hr)) ≫ U.2.fromSpec :=
      awfr f U r hr
    rw [hfac, ← hglue_nat]
  refine ⟨s₀, ?_, ?_⟩
  · rintro Y _ ⟨i⟩
    refine FSec.ext_sec fun W => ?_
    change s₀.eval (W.2.fromSpec ≫ 𝒰.f i) = (x (𝒰.f i) (Presieve.ofArrows.mk i)).sec W
    rw [hs₀_eval]
    have h1 := (hglue_spec (W.2.fromSpec ≫ 𝒰.f i)).choose_spec.1 i 1 W
      (Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away 1))) ≫ W.2.fromSpec)
      (by rw [Category.assoc])
    let RW : Type u := Γ(𝒰.X i, W.1)
    let xi : FSec (𝒰.X i) := x (𝒰.f i) (Presieve.ofArrows.mk i)
    have h1' : AF2.map (algebraMap RW (Localization.Away (1 : RW)))
        (hglue_spec (W.2.fromSpec ≫ 𝒰.f i)).choose =
        AF2.map (algebraMap RW (Localization.Away (1 : RW))) (xi.sec W) :=
      h1.trans ((FSec.eval_precomp (R := RW) (S := Localization.Away (1 : RW))
        (algebraMap RW (Localization.Away (1 : RW))) xi W.2.fromSpec).trans
        (congr_arg _ (FSec.eval_fromSpec xi W)))
    have hbij := (IsLocalization.atOne RW (Localization.Away (1 : RW))).bijective
    exact (af2_iso (RingEquiv.ofBijective _ hbij)).1 h1'
  · intro s' hs'
    refine FSec.ext_sec fun U => ?_
    change s'.sec U = (hglue_spec U.2.fromSpec).choose
    refine (hglue_spec U.2.fromSpec).unique (fun i r W g hg => ?_)
      (hglue_spec U.2.fromSpec).choose_spec.1
    rw [← s'.eval_fromSpec U, ← s'.eval_precomp, ← hg, ← hs' (𝒰.f i) (Presieve.ofArrows.mk i)]
    refine (fSevpb s' (g ≫ 𝒰.f i)).trans (Eq.trans ?_ (fSevpb (s'.pullback (𝒰.f i)) g).symm)
    congr 1
    change (fBig.{u}.map (g ≫ 𝒰.f i).op) s' = (fBig.{u}.map g.op ((fBig.{u}.map (𝒰.f i).op) s'))
    rw [op_comp, fBig.{u}.map_comp]; rfl
lemma fBfp : Presieve.IsSheaf Scheme.fpqcTopology fBig.{u} := by
  have : IsZariskiLocalAtSource @Flat := HasRingHomProperty.instIsZariskiLocalAtSource
  refine (AlgebraicGeometry.isSheaf_type_propQCTopology_iff (P := @Flat) fBig.{u}).mpr
    ⟨fBza.{u}, fun {R S} f hflat hsurj => ?_⟩
  rw [Presieve.isSheafFor_singleton]
  have hrflat : f.hom.Flat :=
    (HasRingHomProperty.Spec_iff (P := @Flat)).mp hflat
  have hff : (letI := f.hom.toAlgebra; Module.FaithfullyFlat R S) := by
    letI : Algebra R S := f.hom.toAlgebra
    haveI : Module.Flat R S := hrflat
    apply Module.FaithfullyFlat.of_comap_surjective
    exact hsurj.surj
  intro x hx
  let xS : AF2 S := fSecEq S x
  have hcoc : AF2.map (inlHom f.hom) xS = AF2.map (inrHom f.hom) xS := by
    letI : Algebra R S := f.hom.toAlgebra
    let p₁ : Spec (CommRingCat.of (S ⊗[R] S)) ⟶ Spec S := Spec.map (CommRingCat.ofHom (inlHom f.hom))
    let p₂ : Spec (CommRingCat.of (S ⊗[R] S)) ⟶ Spec S := Spec.map (CommRingCat.ofHom (inrHom f.hom))
    have hcomm : p₁ ≫ Spec.map f = p₂ ≫ Spec.map f := by
      rw [← Spec.map_comp, ← Spec.map_comp]
      exact congr_arg Spec.map (CommRingCat.hom_ext (incoeq f.hom))
    have heq : FSec.pullback p₁ x = FSec.pullback p₂ x := hx p₁ p₂ hcomm
    exact (fSna (inlHom f.hom) x).symm.trans ((congr_arg (fSecEq (S ⊗[R] S)) heq).trans (fSna (inrHom f.hom) x))
  rcases af2_eff f.hom hff xS hcoc with ⟨x₀, hx₀⟩
  refine ⟨(fSecEq R).symm x₀, ?_, ?_⟩
  · apply (fSecEq S).injective
    exact (fSna (R := R) (S := S) f.hom
      ((fSecEq R).symm x₀)).trans
      ((congr_arg (AF2.map f.hom) ((fSecEq R).apply_symm_apply x₀)).trans hx₀)
  · intro y hy
    apply (fSecEq R).injective
    rw [Equiv.apply_symm_apply]
    apply af2_inj f.hom hff
    exact (fSna (R := R) (S := S) f.hom y).symm.trans ((congr_arg (fSecEq S) hy).trans hx₀.symm)
lemma fBf1 : Presieve.IsSheaf Scheme.fppfTopology fBig.{u} :=
  Presieve.isSheaf_of_le _ Scheme.fppfTopology_le_fpqcTopology fBfp.{u}
noncomputable def fPsh : (Over (OMA.S_mo_297115.baseSpec BK.{u}))ᵒᵖ ⥤ Type u :=
  (Over.forget (OMA.S_mo_297115.baseSpec BK.{u})).op ⋙ fBig.{u}
lemma fPsh_sh :
    Presheaf.IsSheaf (Scheme.fppfTopology.over (OMA.S_mo_297115.baseSpec BK.{u}))
      fPsh.{u} := by
  haveI := Scheme.fppfTopology.over_forget_coverPreserving (OMA.S_mo_297115.baseSpec BK.{u})
  haveI := Scheme.fppfTopology.over_forget_compatiblePreserving (OMA.S_mo_297115.baseSpec BK.{u})
  exact (Over.forget (OMA.S_mo_297115.baseSpec BK.{u})).op_comp_isSheaf
    (Scheme.fppfTopology.over _) Scheme.fppfTopology
    ⟨fBig.{u}, (isSheaf_iff_isSheaf_of_type _ _).mpr fBf1.{u}⟩
lemma istwon (T : Over (OMA.S_mo_297115.baseSpec BK.{u})) (U : T.left.Opens) :
    IsUnit (2 : Γ(T.left, U)) := by
  let φ : BK.{u} →+* Γ(T.left, U) :=
    ((Scheme.ΓSpecIso (CommRingCat.of BK.{u})).inv ≫ T.hom.appTop ≫
      T.left.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom
  letI : Algebra BK.{u} Γ(T.left, U) := φ.toAlgebra
  exact twoU Γ(T.left, U)
noncomputable def atSch : Scheme.{u} := Spec (CommRingCat.of BK.{u}[X])
noncomputable def atOv : Over (OMA.S_mo_297115.baseSpec BK.{u}) :=
  OMA.S_mo_297115.specOver BK.{u} BK.{u}[X]
noncomputable def atSec : FSec atSch.{u} :=
  (fSecEq BK.{u}[X]).symm
    ⟨⟨twoU BK.{u}[X]⟩, ⟦atDat BK.{u}[X] Polynomial.X⟧⟩
noncomputable def atNT : yoneda.obj atOv.{u} ⟶ fPsh.{u} :=
  yonedaEquiv.symm atSec.{u}
noncomputable def mkPt (R : Type u) [CommRing R] [Algebra BK.{u} R]
    (x : AF R) : yoneda.obj (OMA.S_mo_297115.specOver BK.{u} R) ⟶ fPsh.{u} :=
  yonedaEquiv.symm ((fSecEq R).symm ⟨⟨twoU R⟩, x⟩)
lemma mkPt_c {R S : Type u} [CommRing R] [CommRing S] [Algebra BK.{u} R] [Algebra BK.{u} S] (φ : R →ₐ[BK.{u}] S) (x : AF R) :
    yoneda.map (OMA.S_mo_297115.specOverMap BK.{u} φ) ≫ mkPt R x =
      mkPt S (AF.map φ.toRingHom x) := by
  apply yonedaEquiv.injective
  rw [← yonedaEquiv_naturality]
  have hR : yonedaEquiv (mkPt R x) =
      (fSecEq R).symm ⟨⟨twoU R⟩, x⟩ := yonedaEquiv.apply_symm_apply _
  have hS : yonedaEquiv (mkPt S (AF.map φ.toRingHom x)) =
      (fSecEq S).symm ⟨⟨twoU S⟩, AF.map φ.toRingHom x⟩ :=
    yonedaEquiv.apply_symm_apply _
  rw [hR, hS]
  apply (fSecEq S).injective
  change fSecEq S (FSec.pullback (Spec.map (CommRingCat.ofHom φ.toRingHom)) _) = _
  exact (fSna φ.toRingHom _).trans ((congr_arg (AF2.map φ.toRingHom) ((fSecEq R).apply_symm_apply _)).trans
      (Eq.trans (AF2.ext_snd rfl) ((fSecEq S).apply_symm_apply _).symm))
private lemma yonaap {C : Type*} [Category C] {G : Cᵒᵖ ⥤ Type u} {X Y : C} (t : yoneda.obj X ⟶ G) (u : Y ⟶ X) :
    t.app (op Y) u = G.map u.op (yonedaEquiv t) := by
  have h : t.app (op Y) (u ≫ 𝟙 X) = G.map u.op (yonedaEquiv t) := ConcreteCategory.congr_hom (t.naturality u.op) (𝟙 X)
  rwa [Category.comp_id] at h
private lemma yosyap {C : Type*} [Category C] {G : Cᵒᵖ ⥤ Type u} {X : C} (a : G.obj (op X)) {Q : Cᵒᵖ} (k : unop Q ⟶ X) :
    (yonedaEquiv.symm a).app Q k = G.map k.op a :=
  (yonaap (yonedaEquiv.symm a) k).trans (congr_arg (G.map k.op) (yonedaEquiv.apply_symm_apply a))
lemma mkPt_i {R : Type u} [CommRing R] [Algebra BK.{u} R]
    {x y : AF R} (h : mkPt R x = mkPt R y) : x = y := by
  have hx : yonedaEquiv (mkPt R x) =
      (fSecEq R).symm ⟨⟨twoU R⟩, x⟩ := yonedaEquiv.apply_symm_apply _
  have hy : yonedaEquiv (mkPt R y) =
      (fSecEq R).symm ⟨⟨twoU R⟩, y⟩ := yonedaEquiv.apply_symm_apply _
  have h1 := hx.symm.trans ((congr_arg yonedaEquiv h).trans hy)
  have h2 := congr_arg (fSecEq R) h1
  have h2' := ((fSecEq R).apply_symm_apply _).symm.trans (h2.trans ((fSecEq R).apply_symm_apply _))
  exact congr_arg Sigma.snd h2'
lemma hotosu {A D : Type u} [CommRing A] [CommRing D] (α₁ α₂ : A) :
    let O : (Spec (CommRingCat.of A)).Opens := PrimeSpectrum.basicOpen α₁ ⊔ PrimeSpectrum.basicOpen α₂
    (∀ k₁ k₂ : Spec (CommRingCat.of D) ⟶ O.toScheme, ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ (k₁ ≫ O.ι).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of D)).hom).hom =
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ (k₂ ≫ O.ι).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of D)).hom).hom → k₁ = k₂) ∧
    (∀ ψ : A →+* D, Ideal.span ({ψ α₁, ψ α₂} : Set D) = ⊤ →
      ∃ k : Spec (CommRingCat.of D) ⟶ O.toScheme,
        k ≫ O.ι = Spec.map (CommRingCat.ofHom ψ)) := by
  intro O
  refine ⟨fun k₁ k₂ h => ?_, fun ψ hsp => ?_⟩
  · apply (cancel_mono O.ι).mp
    rw [spof (k₁ ≫ O.ι), spof (k₂ ≫ O.ι)]
    congr 1; exact CommRingCat.hom_ext h
  · have hrange : Set.range (Spec.map (CommRingCat.ofHom ψ)).base ⊆ Set.range O.ι.base := by
      rw [Scheme.Opens.range_ι]
      exact (rgsubo ψ α₁ α₂).mpr hsp
    exact ⟨IsOpenImmersion.lift O.ι (Spec.map (CommRingCat.ofHom ψ)) hrange, IsOpenImmersion.lift_fac _ _ _⟩
private lemma prisof {C : Type*} [Category C] {P X Y Z : Cᵒᵖ ⥤ Type u} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (happ : ∀ U : Cᵒᵖ, IsPullback (fst.app U) (snd.app U) (f.app U) (g.app U)) :
    IsPullback fst snd f g :=
  { w := NatTrans.ext (funext fun U => (happ U).w)
    isLimit' := ⟨Limits.evaluationJointlyReflectsLimits _ fun U =>
      (Limits.isLimitMapConePullbackConeEquiv _ _).symm (happ U).isLimit⟩ }
private lemma shse {C : Type*} [Category C] {G : Cᵒᵖ ⥤ Type u} {Z : C} {P : Presieve Z} (h : Presieve.IsSheafFor G P) {a b : G.obj (op Z)}
    (hab : ∀ (Y : C) (g : Y ⟶ Z), P g → G.map g.op a = G.map g.op b) : a = b :=
  h.isSeparatedFor (fun _ g _ => G.map g.op b) a b (fun Y g hg => hab Y g hg) (fun _ _ _ => rfl)
lemma f_diag (T : Over (OMA.S_mo_297115.baseSpec BK.{u})) (x y : yoneda.obj T ⟶ fPsh.{u}) :
    ∃ (W : Over (OMA.S_mo_297115.baseSpec BK.{u})) (p : W ⟶ T),
      IsPullback (yoneda.map p) (yoneda.map p ≫ x)
        (Limits.prod.lift x y) (Limits.diag fPsh.{u}) := by
  let sx : FSec T.left := yonedaEquiv x
  let sy : FSec T.left := yonedaEquiv y
  let F : Scheme.{u}ᵒᵖ ⥤ Type u :=
    { obj := fun Z => {h : Z.unop ⟶ T.left // sx.pullback h = sy.pullback h}
      map := fun {Z₁ Z₂} g => TypeCat.ofHom fun p => ⟨g.unop ≫ p.1, by
        have h1 : sx.pullback (g.unop ≫ p.1) = (sx.pullback p.1).pullback g.unop := by
          change (fBig.{u}.map (g.unop ≫ p.1).op) sx =
            (fBig.{u}.map g.unop.op ((fBig.{u}.map p.1.op) sx))
          rw [op_comp, fBig.{u}.map_comp]; rfl
        have h2 : sy.pullback (g.unop ≫ p.1) = (sy.pullback p.1).pullback g.unop := by
          change (fBig.{u}.map (g.unop ≫ p.1).op) sy =
            (fBig.{u}.map g.unop.op ((fBig.{u}.map p.1.op) sy))
          rw [op_comp, fBig.{u}.map_comp]; rfl
        rw [h1, h2, p.2]⟩
      map_id := fun _ => ConcreteCategory.hom_ext _ _ fun p => Subtype.ext (Category.id_comp p.1)
      map_comp := fun _ _ => ConcreteCategory.hom_ext _ _ fun p => Subtype.ext (Category.assoc _ _ _) }
  have hF_sheaf : Presheaf.IsSheaf Scheme.zariskiTopology.{u} F := by
    rw [isSheaf_iff_isSheaf_of_type]
    intro Z S hS fam hfam
    have hT_sh : Presieve.IsSheafFor (yoneda.obj T.left) S.arrows := GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj T.left) S hS
    let famT : Presieve.FamilyOfElements (yoneda.obj T.left) S.arrows := fun _ g hg => (fam g hg).1
    have hfamT : famT.Compatible := fun _ _ _ f₁ f₂ _ _ hg₁ hg₂ hc =>
      congr_arg Subtype.val (hfam f₁ f₂ hg₁ hg₂ hc)
    rcases hT_sh famT hfamT with ⟨h₀, hh₀, huniq⟩
    have heq : sx.pullback h₀ = sy.pullback h₀ := by
      refine shse (fBza.{u} S hS) fun Y g hg => ?_
      change (sx.pullback h₀).pullback g = (sy.pullback h₀).pullback g
      have h1 : (sx.pullback h₀).pullback g = sx.pullback (g ≫ h₀) := by
        change (fBig.{u}.map g.op ((fBig.{u}.map h₀.op) sx)) = (fBig.{u}.map (g ≫ h₀).op) sx
        rw [op_comp, fBig.{u}.map_comp]; rfl
      have h2 : (sy.pullback h₀).pullback g = sy.pullback (g ≫ h₀) := by
        change (fBig.{u}.map g.op ((fBig.{u}.map h₀.op) sy)) = (fBig.{u}.map (g ≫ h₀).op) sy
        rw [op_comp, fBig.{u}.map_comp]; rfl
      have e0 : g ≫ h₀ = (fam g hg).1 := hh₀ g hg
      rw [h1, h2, e0]; exact (fam g hg).2
    exact ⟨⟨h₀, heq⟩, fun _ g hg => Subtype.ext (hh₀ g hg),
      fun q hq => Subtype.ext (huniq q.1 fun _ g hg => congr_arg Subtype.val (hq g hg))⟩
  choose dx hdx using fun U : T.left.affineOpens => Quotient.exists_rep (sx.sec U).2
  choose dy hdy using fun U : T.left.affineOpens => Quotient.exists_rep (sy.sec U).2
  let OU : ∀ U : T.left.affineOpens, (Spec (CommRingCat.of (diagAlg (dx U) (dy U)))).Opens :=
    fun U => PrimeSpectrum.basicOpen (di (dx U) (dy U)) ⊔
      PrimeSpectrum.basicOpen (di1 (dx U) (dy U))
  let WU : T.left.affineOpens → Scheme.{u} := fun U => (OU U).toScheme
  let pU : ∀ U : T.left.affineOpens, WU U ⟶ T.left := fun U =>
    (OU U).ι ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(T.left, U.1) (diagAlg (dx U) (dy U)))) ≫ U.2.fromSpec
  have hpU_aff : ∀ (U : T.left.affineOpens) {D : Type u} [CommRing D]
      (φ : Γ(T.left, U.1) →+* D),
      (∀ l₁ l₂ : Spec (CommRingCat.of D) ⟶ WU U, l₁ ≫ (OU U).ι ≫ Spec.map (CommRingCat.ofHom (algebraMap _ _)) = Spec.map (CommRingCat.ofHom φ) →
        l₂ ≫ (OU U).ι ≫ Spec.map (CommRingCat.ofHom (algebraMap _ _)) = Spec.map (CommRingCat.ofHom φ) → l₁ = l₂) ∧
      (AF.map φ (sx.sec U).2 = AF.map φ (sy.sec U).2 → ∃ l : Spec (CommRingCat.of D) ⟶ WU U, l ≫ (OU U).ι ≫ Spec.map (CommRingCat.ofHom (algebraMap _ _)) =
            Spec.map (CommRingCat.ofHom φ)) := by
    intro U D _ φ
    have h2U := istwon T U.1
    have hiff := aff_dg h2U (dx U) (dy U) φ
    have hsup := hotosu (D := D) (di (dx U) (dy U))
      (di1 (dx U) (dy U))
    let extractHom : (Spec (CommRingCat.of D) ⟶ WU U) → (diagAlg (dx U) (dy U) →+* D) :=
      fun l => ((Scheme.ΓSpecIso (CommRingCat.of (diagAlg (dx U) (dy U)))).inv ≫ (l ≫ (OU U).ι).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of D)).hom).hom
    have hextract : ∀ l : Spec (CommRingCat.of D) ⟶ WU U, l ≫ (OU U).ι = Spec.map (CommRingCat.ofHom (extractHom l)) ∧
        Ideal.span ({extractHom l (di (dx U) (dy U)),
          extractHom l (di1 (dx U) (dy U))} : Set D) = ⊤ := fun l => by
      have hsp : l ≫ (OU U).ι = Spec.map (CommRingCat.ofHom (extractHom l)) := by
        exact spof (l ≫ (OU U).ι)
      refine ⟨hsp, (rgsubo (extractHom l) _ _).mp ?_⟩
      rw [← hsp]
      rintro _ ⟨P, rfl⟩
      exact (Scheme.Opens.range_ι (OU U)) ▸ ⟨l.base P, rfl⟩
    refine ⟨fun l₁ l₂ h₁ h₂ => ?_, fun heq => ?_⟩
    · apply hsup.1
      refine hiff.1 (extractHom l₁) (extractHom l₂) ?_ (hextract l₁).2 ?_ (hextract l₂).2
      · have hc : Spec.map (CommRingCat.ofHom ((extractHom l₁).comp (algebraMap _ _))) =
            Spec.map (CommRingCat.ofHom φ) := by
          rw [CommRingCat.ofHom_comp, Spec.map_comp, ← (hextract l₁).1]; exact h₁
        exact sp_rh_i (hc)
      · have hc : Spec.map (CommRingCat.ofHom ((extractHom l₂).comp (algebraMap _ _))) =
            Spec.map (CommRingCat.ofHom φ) := by
          rw [CommRingCat.ofHom_comp, Spec.map_comp, ← (hextract l₂).1]; exact h₂
        exact sp_rh_i (hc)
    · rw [← hdx U, ← hdy U] at heq
      rcases hiff.2.mpr heq with ⟨ψ, hc, hsp⟩
      rcases hsup.2 ψ hsp with ⟨l, hl⟩
      exact ⟨l, by rw [← Category.assoc, hl, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hc]⟩
  have hpU_eq : ∀ U : T.left.affineOpens, sx.pullback (pU U) = sy.pullback (pU U) := fun U => by
    refine FSec.ext_sec fun V => ?_
    let φ : Γ(T.left, U.1) →+* Γ(WU U, V.1) := ((Scheme.ΓSpecIso Γ(T.left, U.1)).inv ≫ (V.2.fromSpec ≫ (OU U).ι ≫
          Spec.map (CommRingCat.ofHom (algebraMap Γ(T.left, U.1) (diagAlg (dx U) (dy U))))).appTop ≫
        (Scheme.ΓSpecIso Γ(WU U, V.1)).hom).hom
    have hfac : V.2.fromSpec ≫ pU U = Spec.map (CommRingCat.ofHom φ) ≫ U.2.fromSpec := by
      dsimp only [pU]; rw [← Category.assoc, ← Category.assoc]; congr 1
      exact spof _
    change FSec.eval (R := Γ(WU U, V.1)) sx (V.2.fromSpec ≫ pU U) =
      FSec.eval (R := Γ(WU U, V.1)) sy (V.2.fromSpec ≫ pU U)
    have hex := (congr_arg (FSec.eval (R := Γ(WU U, V.1)) sx) hfac).trans
      ((FSec.eval_precomp (R := Γ(T.left, U.1)) (S := Γ(WU U, V.1)) φ sx U.2.fromSpec).trans (congr_arg (AF2.map φ) (FSec.eval_fromSpec sx U)))
    have hey := (congr_arg (FSec.eval (R := Γ(WU U, V.1)) sy) hfac).trans
      ((FSec.eval_precomp (R := Γ(T.left, U.1)) (S := Γ(WU U, V.1)) φ sy U.2.fromSpec).trans (congr_arg (AF2.map φ) (FSec.eval_fromSpec sy U)))
    refine hex.trans (Eq.trans ?_ hey.symm)
    apply AF2.ext_snd
    change AF.map φ (sx.sec U).2 = AF.map φ (sy.sec U).2
    rw [← hdx U, ← hdy U]
    apply (aff_dg (istwon T U.1) (dx U) (dy U) φ).2.mp
    let ψ : diagAlg (dx U) (dy U) →+* Γ(WU U, V.1) := ((Scheme.ΓSpecIso (CommRingCat.of (diagAlg (dx U) (dy U)))).inv ≫ (V.2.fromSpec ≫ (OU U).ι).appTop ≫ (Scheme.ΓSpecIso Γ(WU U, V.1)).hom).hom
    have hsp : V.2.fromSpec ≫ (OU U).ι = Spec.map (CommRingCat.ofHom ψ) := by
      exact spof (V.2.fromSpec ≫ (OU U).ι)
    refine ⟨ψ, ?_, (rgsubo ψ _ _).mp ?_⟩
    · apply sp_rh_i
      rw [CommRingCat.ofHom_comp, Spec.map_comp, ← hsp]
      exact spof _
    · rw [← hsp]; rintro _ ⟨P, rfl⟩
      exact (Scheme.Opens.range_ι (OU U)) ▸ ⟨(V.2.fromSpec).base P, rfl⟩
  have hpU_univ : ∀ (U : T.left.affineOpens) {Z : Scheme.{u}} (h : Z ⟶ T.left),
      (∀ l₁ l₂ : Z ⟶ WU U, l₁ ≫ pU U = h → l₂ ≫ pU U = h → l₁ = l₂) ∧
      (Set.range h.base ⊆ (U.1 : Set T.left) → sx.pullback h = sy.pullback h →
        ∃ l : Z ⟶ WU U, l ≫ pU U = h) := by
    intro U Z h
    have hmono : ∀ {Z' : Scheme.{u}} (l₁ l₂ : Z' ⟶ WU U), l₁ ≫ pU U = l₂ ≫ pU U → l₁ = l₂ := by
      intro Z' l₁ l₂ hl
      refine Z'.affineCover.hom_ext _ _ fun z => ?_
      have h1 : (Z'.affineCover.f z ≫ l₁) ≫ pU U = (Z'.affineCover.f z ≫ l₂) ≫ pU U := by
        simp only [Category.assoc, hl]
      haveI : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
      let gz := (Z'.affineCover.f z ≫ l₁) ≫ (OU U).ι ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(T.left, U.1) (diagAlg (dx U) (dy U))))
      have h2 : gz = (Z'.affineCover.f z ≫ l₂) ≫ (OU U).ι ≫
          Spec.map (CommRingCat.ofHom (algebraMap Γ(T.left, U.1) (diagAlg (dx U) (dy U)))) :=
        (cancel_mono U.2.fromSpec).mp (by simpa only [gz, pU, Category.assoc] using h1)
      let Rz : CommRingCat.{u} := Γ(Z'.affineCover.X z, ⊤)
      let eRz : Z'.affineCover.X z ≅ Spec Rz := (Z'.affineCover.X z).isoSpec
      apply (cancel_epi eRz.inv).mp
      let gz' := eRz.inv ≫ gz
      let φz : Γ(T.left, U.1) →+* Rz := ((Scheme.ΓSpecIso Γ(T.left, U.1)).inv ≫ gz'.appTop ≫ (Scheme.ΓSpecIso Rz).hom).hom
      have hφz : gz' = Spec.map (CommRingCat.ofHom φz) := spof gz'
      exact (hpU_aff U (D := Rz) φz).1
        (eRz.inv ≫ Z'.affineCover.f z ≫ l₁) (eRz.inv ≫ Z'.affineCover.f z ≫ l₂)
        (by simpa only [gz', gz, Category.assoc] using hφz)
        (by simpa only [gz', Category.assoc] using (eRz.inv ≫= h2.symm).trans hφz)
    refine ⟨fun l₁ l₂ h₁ h₂ => hmono l₁ l₂ (h₁.trans h₂.symm), fun hrange heq => ?_⟩
    have hlift_z : ∀ z : Z.affineCover.I₀,
        ∃ lz : Z.affineCover.X z ⟶ WU U, lz ≫ pU U = Z.affineCover.f z ≫ h := fun z => by
      let Rz : CommRingCat.{u} := Γ(Z.affineCover.X z, ⊤)
      let eRz : Z.affineCover.X z ≅ Spec Rz := (Z.affineCover.X z).isoSpec
      let hz : Spec Rz ⟶ T.left := eRz.inv ≫ Z.affineCover.f z ≫ h
      haveI : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
      have hrz : Set.range hz.base ⊆ Set.range U.2.fromSpec.base := by
        rw [U.2.range_fromSpec]; rintro _ ⟨P, rfl⟩; exact hrange ⟨_, rfl⟩
      let m0 : Spec Rz ⟶ Spec Γ(T.left, U.1) := IsOpenImmersion.lift U.2.fromSpec hz hrz
      have hm0 : m0 ≫ U.2.fromSpec = hz := IsOpenImmersion.lift_fac _ _ _
      let φ : Γ(T.left, U.1) →+* Rz := ((Scheme.ΓSpecIso Γ(T.left, U.1)).inv ≫ m0.appTop ≫ (Scheme.ΓSpecIso Rz).hom).hom
      have hφ : Spec.map (CommRingCat.ofHom φ) = m0 := (spof m0).symm
      have heq_φ : AF.map φ (sx.sec U).2 = AF.map φ (sy.sec U).2 := by
        have hpbz : sx.pullback hz = sy.pullback hz := by
          change (fBig.{u}.map ((eRz.inv ≫ Z.affineCover.f z) ≫ h).op) sx =
            (fBig.{u}.map ((eRz.inv ≫ Z.affineCover.f z) ≫ h).op) sy
          rw [op_comp, fBig.{u}.map_comp]
          exact congr_arg (fBig.{u}.map (eRz.inv ≫ Z.affineCover.f z).op) heq
        have h1 : FSec.eval (R := Rz) sx hz = FSec.eval (R := Rz) sy hz :=
          (fSevpb (R := Rz) sx hz).trans ((congr_arg (fSecEq Rz) hpbz).trans
              (fSevpb (R := Rz) sy hz).symm)
        have hex := (congr_arg (FSec.eval (R := Rz) sx) (hm0.symm.trans (hφ ▸ rfl))).trans
          ((FSec.eval_precomp (R := Γ(T.left, U.1)) (S := Rz) φ sx U.2.fromSpec).trans (congr_arg (AF2.map φ) (FSec.eval_fromSpec sx U)))
        have hey := (congr_arg (FSec.eval (R := Rz) sy) (hm0.symm.trans (hφ ▸ rfl))).trans
          ((FSec.eval_precomp (R := Γ(T.left, U.1)) (S := Rz) φ sy U.2.fromSpec).trans (congr_arg (AF2.map φ) (FSec.eval_fromSpec sy U)))
        exact congr_arg Sigma.snd (hex.symm.trans (h1.trans hey))
      rcases (hpU_aff U (D := Rz) φ).2 heq_φ with ⟨lz, hlz⟩
      refine ⟨eRz.hom ≫ lz, ?_⟩
      have hlzp : lz ≫ pU U = hz := by
        change (lz ≫ (OU U).ι ≫ Spec.map _) ≫ U.2.fromSpec = hz
        rw [← Category.assoc lz, Category.assoc lz, hlz, hφ, hm0]
      rw [Category.assoc, hlzp, Iso.hom_inv_id_assoc]
    choose lz hlz using hlift_z
    refine ⟨Z.affineCover.glueMorphisms lz fun z₁ z₂ => hmono _ _ (by
      rw [Category.assoc, Category.assoc, hlz, hlz, ← Category.assoc, ← Category.assoc, Limits.pullback.condition]), ?_⟩
    refine Z.affineCover.hom_ext _ _ fun z => ?_
    rw [← Category.assoc, Z.affineCover.ι_glueMorphisms, hlz]
  let fU : ∀ U : T.left.affineOpens, yoneda.obj (WU U) ⟶ F :=
    fun U => yonedaEquiv.symm ⟨pU U, hpU_eq U⟩
  have hfU : ∀ U : T.left.affineOpens, IsOpenImmersion.presheaf (fU U) := fun U => by
    apply MorphismProperty.relative.of_exists
    intro Z g
    let pg : F.obj (op Z) := yonedaEquiv g
    let V : Z.Opens := pg.1 ⁻¹ᵁ U.1
    have hrange : Set.range (V.ι ≫ pg.1).base ⊆ (U.1 : Set T.left) := by
      rintro _ ⟨q, rfl⟩; exact q.2
    have heqV : sx.pullback (V.ι ≫ pg.1) = sy.pullback (V.ι ≫ pg.1) := (F.map V.ι.op pg).2
    rcases (hpU_univ U (V.ι ≫ pg.1)).2 hrange heqV with ⟨lv, hlv⟩
    refine ⟨V.toScheme, yoneda.map lv, V.ι, ?_, inferInstance⟩
    apply prisof
    intro Q
    rw [CategoryTheory.Limits.Types.isPullback_iff]
    refine ⟨?_, ?_, ?_⟩
    · refine ConcreteCategory.hom_ext _ _ fun k => ?_
      have hL : (yoneda.map lv ≫ fU U).app Q k = F.map (k ≫ lv).op ⟨pU U, hpU_eq U⟩ :=
        yosyap (G := F) ⟨pU U, hpU_eq U⟩ (k ≫ lv)
      have hR : (yoneda.map V.ι ≫ g).app Q k = F.map (k ≫ V.ι).op pg := yonaap g (k ≫ V.ι)
      refine hL.trans (Eq.trans ?_ hR.symm)
      exact Subtype.ext (by change (k ≫ lv) ≫ pU U = (k ≫ V.ι) ≫ pg.1
                            rw [Category.assoc, hlv, Category.assoc])
    · rintro k₁ k₂ ⟨_, h2⟩
      exact (cancel_mono V.ι).mp h2
    · intro k₁ k₂ hk
      have hcomm : k₁ ≫ pU U = k₂ ≫ pg.1 := by
        have h0 := hk; rw [yosyap, yonaap] at h0
        exact congr_arg Subtype.val h0
      have hrk₂ : Set.range k₂.base ⊆ Set.range V.ι.base := by
        rw [Scheme.Opens.range_ι]
        rintro _ ⟨q, rfl⟩
        change (k₂ ≫ pg.1).base q ∈ U.1
        rw [← hcomm]
        have : Set.range (pU U).base ⊆ (U.1 : Set T.left) := by
          rintro _ ⟨w, rfl⟩
          exact (U.2.range_fromSpec ▸ ⟨_, rfl⟩)
        exact this ⟨k₁.base q, rfl⟩
      let q0 := IsOpenImmersion.lift V.ι k₂ hrk₂
      have hq0 : q0 ≫ V.ι = k₂ := IsOpenImmersion.lift_fac _ _ _
      refine ⟨q0, ?_, hq0⟩
      exact (hpU_univ U (k₂ ≫ pg.1)).1 (q0 ≫ lv) k₁
        (by rw [Category.assoc, hlv, ← Category.assoc, hq0]) hcomm
  haveI : Presheaf.IsLocallySurjective Scheme.zariskiTopology.{u} (Limits.Sigma.desc fU) := ⟨by
    intro Z pg
    let 𝒱 : Z.OpenCover := Scheme.Cover.mkOfCovers T.left.affineOpens
      (fun U => (pg.1 ⁻¹ᵁ U.1).toScheme) (fun U => (pg.1 ⁻¹ᵁ U.1).ι)
      (fun z => by
        rcases (Scheme.isBasis_affineOpens T.left).exists_subset_of_mem_open
          (Set.mem_univ (pg.1.base z)) isOpen_univ with ⟨_, ⟨U, hUa, rfl⟩, hzU, _⟩
        exact ⟨⟨U, hUa⟩, ⟨z, hzU⟩, rfl⟩)
      (fun _ => inferInstance)
    refine Scheme.zariskiTopology.{u}.superset_covering ?_ 𝒱.mem_grothendieckTopology
    rintro Y _ ⟨W, gw, _, ⟨U⟩, rfl⟩
    refine Sieve.downward_closed _ ?_ gw
    change (Presheaf.imageSieve (Limits.Sigma.desc fU) pg).arrows (pg.1 ⁻¹ᵁ U.1).ι
    rw [Presheaf.imageSieve_apply]
    rcases (hpU_univ U ((pg.1 ⁻¹ᵁ U.1).ι ≫ pg.1)).2 (by rintro _ ⟨q, rfl⟩; exact q.2)
      (F.map (pg.1 ⁻¹ᵁ U.1).ι.op pg).2 with ⟨lv, hlv⟩
    refine ⟨(Limits.Sigma.ι (fun U => yoneda.obj (WU U)) U).app (op _) lv, ?_⟩
    have := ConcreteCategory.congr_hom ((NatTrans.congr_app (Limits.Sigma.ι_desc fU U)
      (op (pg.1 ⁻¹ᵁ U.1).toScheme))) lv
    rw [NatTrans.comp_app, types_comp_apply] at this
    rw [this, yosyap]
    exact Subtype.ext hlv⟩
  let Fsh : Sheaf Scheme.zariskiTopology.{u} (Type u) := ⟨F, hF_sheaf⟩
  let rep := Scheme.LocalRepresentability.representableBy (F := Fsh) (f := fU) hfU
  let Wsch : Scheme.{u} := (Scheme.LocalRepresentability.glueData (F := Fsh) (f := fU) hfU).glued
  let p_univ : F.obj (op Wsch) := rep.homEquiv (𝟙 Wsch)
  let Wover : Over (OMA.S_mo_297115.baseSpec BK.{u}) := Over.mk (p_univ.1 ≫ T.hom)
  let pover : Wover ⟶ T := Over.homMk p_univ.1 rfl
  refine ⟨Wover, pover, ?_⟩
  apply prisof
  intro Zop
  let Z := Zop.unop
  rw [CategoryTheory.Limits.Types.isPullback_iff]
  have hnat_x : ∀ {A : Over (OMA.S_mo_297115.baseSpec BK.{u})} (u : A ⟶ T),
      x.app (op A) u = sx.pullback u.left := fun u => yonaap x u
  have hnat_y : ∀ {A : Over (OMA.S_mo_297115.baseSpec BK.{u})} (u : A ⟶ T),
      y.app (op A) u = sy.pullback u.left := fun u => yonaap y u
  have hxy_eq : yoneda.map pover ≫ x = yoneda.map pover ≫ y := by
    apply yonedaEquiv.injective
    rw [← yonedaEquiv_naturality, ← yonedaEquiv_naturality]; exact p_univ.2
  have hw_glob : yoneda.map pover ≫ Limits.prod.lift x y =
      (yoneda.map pover ≫ x) ≫ Limits.diag fPsh.{u} := by
    apply Limits.prod.hom_ext <;> simp [Limits.diag, hxy_eq]
  refine ⟨by rw [← NatTrans.comp_app, ← NatTrans.comp_app, hw_glob], ?_, ?_⟩
  · rintro k₁ k₂ ⟨h1, _⟩
    apply Over.OverMorphism.ext
    have hk : k₁.left ≫ p_univ.1 = k₂.left ≫ p_univ.1 := congr_arg CommaMorphism.left h1
    apply rep.homEquiv.injective
    have hr1 : rep.homEquiv k₁.left = F.map k₁.left.op p_univ := (congr_arg rep.homEquiv (Category.comp_id k₁.left).symm).trans (rep.homEquiv_comp k₁.left (𝟙 Wsch))
    have hr2 : rep.homEquiv k₂.left = F.map k₂.left.op p_univ := (congr_arg rep.homEquiv (Category.comp_id k₂.left).symm).trans (rep.homEquiv_comp k₂.left (𝟙 Wsch))
    rw [hr1, hr2]; exact Subtype.ext hk
  · intro hT zF hcomm
    have h1 := congr_arg (fun w => (Limits.prod.fst (X := fPsh.{u}) (Y := fPsh.{u})).app Zop w) hcomm
    have h2 := congr_arg (fun w => (Limits.prod.snd (X := fPsh.{u}) (Y := fPsh.{u})).app Zop w) hcomm
    simp only [Limits.diag, ← types_comp_apply, ← NatTrans.comp_app, Limits.prod.lift_fst, Limits.prod.lift_snd, NatTrans.id_app, types_id_apply] at h1 h2
    have hpb : sx.pullback hT.left = sy.pullback hT.left := by
      rw [← hnat_x hT, ← hnat_y hT]; exact h1.trans h2.symm
    let kleft : Z.left ⟶ Wsch := rep.homEquiv.symm ⟨hT.left, hpb⟩
    have hkleft : kleft ≫ p_univ.1 = hT.left := by
      have : F.map kleft.op p_univ = ⟨hT.left, hpb⟩ := by
        change F.map kleft.op (rep.homEquiv (𝟙 Wsch)) = _
        rw [← rep.homEquiv_comp, Category.comp_id, Equiv.apply_symm_apply]
      exact congr_arg Subtype.val this
    let kover : Z ⟶ Wover := Over.homMk kleft (by
      change kleft ≫ p_univ.1 ≫ T.hom = Z.hom
      rw [← Category.assoc, hkleft]; exact Over.w hT)
    have hkT : kover ≫ pover = hT := Over.OverMorphism.ext hkleft
    refine ⟨kover, hkT, ?_⟩
    change x.app Zop (kover ≫ pover) = zF
    rw [hkT]; exact h1
lemma f_atlas :
    ∃ (U : Over (OMA.S_mo_297115.baseSpec BK.{u})) (p : yoneda.obj U ⟶ fPsh.{u}),
      ∀ (T : Over (OMA.S_mo_297115.baseSpec BK.{u})) (x : yoneda.obj T ⟶ fPsh.{u}),
        ∃ (V : Over (OMA.S_mo_297115.baseSpec BK.{u})) (f : V ⟶ T) (g : V ⟶ U),
          Etale f.left ∧ Surjective f.left ∧
            IsPullback (yoneda.map f) (yoneda.map g) x p := by
  refine ⟨atOv.{u}, atNT, fun T x => ?_⟩
  let sx : FSec T.left := yonedaEquiv x
  let baseHom : ∀ (Z : Scheme.{u}) (hZ : Z ⟶ OMA.S_mo_297115.baseSpec BK.{u}) (U : Z.Opens),
      BK.{u} →+* Γ(Z, U) := fun Z hZ U =>
    ((Scheme.ΓSpecIso (CommRingCat.of BK.{u})).inv ≫ hZ.appTop ≫
      Z.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom
  let F : Scheme.{u}ᵒᵖ ⥤ Type u :=
    { obj := fun Z =>
        {q : (Z.unop ⟶ T.left) × (Z.unop ⟶ atSch.{u}) //
          q.2 ≫ atOv.{u}.hom = q.1 ≫ T.hom ∧
          sx.pullback q.1 = atSec.{u}.pullback q.2}
      map := fun g => TypeCat.ofHom fun q => ⟨(g.unop ≫ q.1.1, g.unop ≫ q.1.2), by
        exact (Category.assoc g.unop q.1.2 _).trans (g.unop ≫= q.2.1), by
        change (fBig.{u}.map (g.unop ≫ q.1.1).op) sx = (fBig.{u}.map (g.unop ≫ q.1.2).op) atSec.{u}
        rw [op_comp, op_comp, fBig.{u}.map_comp, fBig.{u}.map_comp]
        exact congr_arg (fBig.{u}.map g.unop.op) q.2.2⟩
      map_id := fun _ => ConcreteCategory.hom_ext _ _ fun q =>
        Subtype.ext (Prod.ext (Category.id_comp _) (Category.id_comp _))
      map_comp := fun _ _ => ConcreteCategory.hom_ext _ _ fun q =>
        Subtype.ext (Prod.ext (Category.assoc _ _ _) (Category.assoc _ _ _)) }
  have hF_sheaf : Presheaf.IsSheaf Scheme.zariskiTopology.{u} F := by
    rw [isSheaf_iff_isSheaf_of_type]
    intro Z S hS fam hfam
    have hT_sh := (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj T.left)) S hS
    have hA_sh := (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj atSch.{u})) S hS
    have hB_sh := GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
      (yoneda.obj (OMA.S_mo_297115.baseSpec BK.{u})) S hS
    let fam1 : Presieve.FamilyOfElements (yoneda.obj T.left) S.arrows :=
      fun _ g hg => (fam g hg).1.1
    let fam2 : Presieve.FamilyOfElements (yoneda.obj atSch.{u}) S.arrows :=
      fun _ g hg => (fam g hg).1.2
    rcases hT_sh fam1 (fun _ _ _ f₁ f₂ _ _ hg₁ hg₂ hc =>
      congr_arg (fun w => w.1.1) (hfam f₁ f₂ hg₁ hg₂ hc)) with ⟨h₁, hh₁, hu₁⟩
    rcases hA_sh fam2 (fun _ _ _ f₁ f₂ _ _ hg₁ hg₂ hc =>
      congr_arg (fun w => w.1.2) (hfam f₁ f₂ hg₁ hg₂ hc)) with ⟨h₂, hh₂, hu₂⟩
    have hover : h₂ ≫ atOv.{u}.hom = h₁ ≫ T.hom :=
      shse hB_sh fun Y g hg => by
        have e1 : g ≫ h₁ = (fam g hg).1.1 := hh₁ g hg
        have e2 : g ≫ h₂ = (fam g hg).1.2 := hh₂ g hg
        change g ≫ h₂ ≫ atOv.{u}.hom = g ≫ h₁ ≫ T.hom
        exact (Category.assoc g h₂ _).symm.trans ((e2 =≫ _).trans ((fam g hg).2.1.trans ((e1.symm =≫ _).trans (Category.assoc g h₁ _))))
    have hsec : sx.pullback h₁ = atSec.{u}.pullback h₂ :=
      shse (fBza.{u} S hS) fun Y g hg => by
        have e1 : (sx.pullback h₁).pullback g = sx.pullback (g ≫ h₁) := by
          change (fBig.{u}.map g.op ((fBig.{u}.map h₁.op) sx)) = (fBig.{u}.map (g ≫ h₁).op) sx
          rw [op_comp, fBig.{u}.map_comp]; rfl
        have e2 : (atSec.{u}.pullback h₂).pullback g = atSec.{u}.pullback (g ≫ h₂) := by
          change (fBig.{u}.map g.op ((fBig.{u}.map h₂.op) atSec.{u})) =
            (fBig.{u}.map (g ≫ h₂).op) atSec.{u}
          rw [op_comp, fBig.{u}.map_comp]; rfl
        change (sx.pullback h₁).pullback g = (atSec.{u}.pullback h₂).pullback g
        have a1 : g ≫ h₁ = (fam g hg).1.1 := hh₁ g hg
        have a2 : g ≫ h₂ = (fam g hg).1.2 := hh₂ g hg
        rw [e1, e2, a1, a2, (fam g hg).2.2]
    exact ⟨⟨(h₁, h₂), hover, hsec⟩,
      fun _ g hg => Subtype.ext (Prod.ext (hh₁ g hg) (hh₂ g hg)),
      fun q hq => Subtype.ext (Prod.ext
        (hu₁ q.1.1 fun _ g hg => congr_arg (fun w => w.1.1) (hq g hg))
        (hu₂ q.1.2 fun _ g hg => congr_arg (fun w => w.1.2) (hq g hg)))⟩
  choose dU hdU using fun U : T.left.affineOpens => Quotient.exists_rep (sx.sec U).2
  let OU : ∀ U : T.left.affineOpens, (Spec (CommRingCat.of (QA (dU U).Q))).Opens := fun U =>
    PrimeSpectrum.basicOpen ((1, (dU U).m) : QA (dU U).Q) ⊔
      PrimeSpectrum.basicOpen (((dU U).Q.B (dU U).s (dU U).s, 0) : QA (dU U).Q)
  let VU : T.left.affineOpens → Scheme.{u} := fun U => (OU U).toScheme
  let fU_sch : ∀ U : T.left.affineOpens, VU U ⟶ T.left := fun U =>
    (OU U).ι ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(T.left, U.1) (QA (dU U).Q))) ≫ U.2.fromSpec
  let polyHom : ∀ U : T.left.affineOpens, BK.{u}[X] →+* QA (dU U).Q := fun U =>
    Polynomial.eval₂RingHom
      ((algebraMap Γ(T.left, U.1) (QA (dU U).Q)).comp (baseHom T.left T.hom U.1))
      (QA.inlMod (dU U).s)
  let gU_sch : ∀ U : T.left.affineOpens, VU U ⟶ atSch.{u} := fun U =>
    (OU U).ι ≫ Spec.map (CommRingCat.ofHom (polyHom U))
  have hfU_etale : ∀ U : T.left.affineOpens, Etale (fU_sch U) := fun U => by
    have h2U := istwon T U.1
    have hret : (algebraMap Γ(T.left, U.1) (QA (dU U).Q)).Etale := by
      rw [RingHom.etale_algebraMap]; exact QA.etale (dU U).Q h2U
    haveI : Etale (Spec.map (CommRingCat.ofHom (algebraMap Γ(T.left, U.1) (QA (dU U).Q)))) :=
      (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hret
    haveI : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
    dsimp only [fU_sch]; infer_instance
  have hfU_surj : ∀ U : T.left.affineOpens, (U.1 : Set T.left) ⊆ Set.range (fU_sch U).base := by
    intro U t ht
    have h2U := istwon T U.1
    rcases (U.2.range_fromSpec ▸ ht : t ∈ Set.range U.2.fromSpec.base) with ⟨P, rfl⟩
    haveI : Algebra.IsIntegral Γ(T.left, U.1) (QA (dU U).Q) := QA.is (dU U).Q
    haveI : P.asIdeal.IsPrime := P.isPrime
    rcases Ideal.exists_ideal_over_prime_of_isIntegral P.asIdeal
      (⊥ : Ideal (QA (dU U).Q)) (by
        rw [Ideal.comap_bot_of_injective _ QA.alin]; exact bot_le)
      with ⟨Qid, _, hQp, hQover⟩
    let Q : PrimeSpectrum (QA (dU U).Q) := ⟨Qid, hQp⟩
    by_cases h1 : ((1, (dU U).m) : QA (dU U).Q) ∉ Q.asIdeal
    · have hmem : Q ∈ OU U := Or.inl h1
      refine ⟨⟨Q, hmem⟩, ?_⟩
      change U.2.fromSpec.base (PrimeSpectrum.comap (algebraMap _ (QA (dU U).Q)) Q) = U.2.fromSpec.base P
      congr 1; exact PrimeSpectrum.ext hQover
    · have h1' : ((1, (dU U).m) : QA (dU U).Q) ∈ Q.asIdeal := Classical.not_not.mp h1
      let Q' : PrimeSpectrum (QA (dU U).Q) := PrimeSpectrum.comap (QA.conj (dU U).Q) Q
      have hnot' : ((1, (dU U).m) : QA (dU U).Q) ∉ Q'.asIdeal := fun h2' => by
        have h2mem : ((2 : QA (dU U).Q)) ∈ Q.asIdeal := by
          have hs := Q.asIdeal.add_mem h1' h2'
          exact QA.onadco (dU U).Q (dU U).m ▸ hs
        have h2uA : IsUnit (2 : QA (dU U).Q) := by
          simpa only [map_ofNat] using h2U.map (algebraMap Γ(T.left, U.1) (QA (dU U).Q))
        exact Q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h2mem h2uA)
      refine ⟨⟨Q', Or.inl hnot'⟩, ?_⟩
      change U.2.fromSpec.base (PrimeSpectrum.comap (algebraMap _ (QA (dU U).Q)) Q') = U.2.fromSpec.base P
      congr 1; apply PrimeSpectrum.ext
      ext r
      change QA.conj (dU U).Q (algebraMap _ (QA (dU U).Q) r) ∈ Q.asIdeal ↔ r ∈ P.asIdeal
      rw [QA.coal]; exact Ideal.ext_iff.mp hQover r
  have hbase_comm : ∀ U : T.left.affineOpens,
      (polyHom U).comp (algebraMap BK.{u} BK.{u}[X]) =
        (algebraMap Γ(T.left, U.1) (QA (dU U).Q)).comp (baseHom T.left T.hom U.1) := fun U => by
    ext c; simp [polyHom, Polynomial.algebraMap_eq]
  have hbu : ∀ U : T.left.affineOpens,
      U.2.fromSpec ≫ T.hom = Spec.map (CommRingCat.ofHom (baseHom T.left T.hom U.1)) := fun U => by
    refine (spof (U.2.fromSpec ≫ T.hom)).trans ?_
    congr 1; apply CommRingCat.hom_ext; ext c
    have h1 : U.2.fromSpec.appTop ≫ (Scheme.ΓSpecIso Γ(T.left, U.1)).hom =
        T.left.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op := by
      change U.2.fromSpec.app ⊤ ≫ (Scheme.ΓSpecIso Γ(T.left, U.1)).hom = _
      have hid_map : (Spec Γ(T.left, U.1)).presheaf.map
          (homOfLE (le_top : U.2.fromSpec ⁻¹ᵁ ⊤ ≤ ⊤)).op = 𝟙 _ :=
        (Spec Γ(T.left, U.1)).presheaf.map_id (op ⊤)
      have hmid : ((Scheme.ΓSpecIso Γ(T.left, U.1)).inv ≫ (Spec Γ(T.left, U.1)).presheaf.map (homOfLE (le_top : U.2.fromSpec ⁻¹ᵁ ⊤ ≤ ⊤)).op) ≫
          (Scheme.ΓSpecIso Γ(T.left, U.1)).hom = 𝟙 _ :=
        ((((Scheme.ΓSpecIso Γ(T.left, U.1)).inv ≫= hid_map).trans (Category.comp_id _)) =≫ _).trans (Iso.inv_hom_id _)
      exact ((U.2.fromSpec_app_of_le ⊤ le_top) =≫ _).trans ((Category.assoc _ _ _).trans ((T.left.presheaf.map _ ≫= hmid).trans (Category.comp_id _)))
    exact ConcreteCategory.congr_hom (by
      change (Scheme.ΓSpecIso (CommRingCat.of BK.{u})).inv ≫
        (U.2.fromSpec ≫ T.hom).appTop ≫ (Scheme.ΓSpecIso Γ(T.left, U.1)).hom =
        (Scheme.ΓSpecIso (CommRingCat.of BK.{u})).inv ≫
        T.hom.appTop ≫ T.left.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op
      rw [Scheme.Hom.comp_appTop, Category.assoc, h1]) c
  have hU_over : ∀ U : T.left.affineOpens, gU_sch U ≫ atOv.{u}.hom = fU_sch U ≫ T.hom := fun U => by
    dsimp only [gU_sch, fU_sch, atOv, OMA.S_mo_297115.specOver, Over.mk_hom]
    have hmap : Spec.map (CommRingCat.ofHom (polyHom U)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap BK.{u} BK.{u}[X])) =
        Spec.map (CommRingCat.ofHom (algebraMap Γ(T.left, U.1) (QA (dU U).Q))) ≫
        (U.2.fromSpec ≫ T.hom) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hbase_comm U, CommRingCat.ofHom_comp, Spec.map_comp, hbu U]
    change ((OU U).ι ≫ Spec.map (CommRingCat.ofHom (polyHom U))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap BK.{u} BK.{u}[X])) =
      ((OU U).ι ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(T.left, U.1) (QA (dU U).Q))) ≫ U.2.fromSpec) ≫ T.hom
    simp only [Category.assoc]; exact (OU U).ι ≫= hmap
  have hatlas_hom : ∀ (U : T.left.affineOpens) {D : Type u} [CommRing D]
      (φ : Γ(T.left, U.1) →+* D) (g : Spec (CommRingCat.of D) ⟶ atSch.{u}),
      g ≫ atOv.{u}.hom = Spec.map (CommRingCat.ofHom φ) ≫ U.2.fromSpec ≫ T.hom →
      ∃ b : D, g = Spec.map (CommRingCat.ofHom
        (Polynomial.eval₂RingHom (φ.comp (baseHom T.left T.hom U.1)) b)) := by
    intro U D _ φ g hg
    obtain ⟨θc, hθc0⟩ := Spec.map_surjective g
    let θ : BK.{u}[X] →+* D := θc.hom
    have hθ : Spec.map (CommRingCat.ofHom θ) = g := hθc0
    have hθc : θ.comp (algebraMap BK.{u} BK.{u}[X]) = φ.comp (baseHom T.left T.hom U.1) := by
      apply sp_rh_i
      rw [CommRingCat.ofHom_comp, Spec.map_comp, hθ]
      change g ≫ atOv.{u}.hom = _
      rw [hg, CommRingCat.ofHom_comp, Spec.map_comp]
      congr 1
      exact hbu U
    refine ⟨θ Polynomial.X, ?_⟩
    rw [← hθ]; congr 2
    apply Polynomial.ringHom_ext'
    · ext c
      change θ (algebraMap BK.{u} BK.{u}[X] c) = _
      rw [← RingHom.comp_apply, hθc]; simp
    · simp
  have hU_sec : ∀ U : T.left.affineOpens, sx.pullback (fU_sch U) = atSec.{u}.pullback (gU_sch U) := by
    intro U
    refine FSec.ext_sec fun V => ?_
    obtain ⟨ψc, hψc⟩ := Spec.map_surjective (V.2.fromSpec ≫ (OU U).ι)
    let ψ : QA (dU U).Q →+* Γ(VU U, V.1) := ψc.hom
    have hψ : V.2.fromSpec ≫ (OU U).ι = Spec.map (CommRingCat.ofHom ψ) := hψc.symm
    have hsp : Ideal.span ({ψ (1, (dU U).m), ψ ((dU U).Q.B (dU U).s (dU U).s, 0)} :
        Set Γ(VU U, V.1)) = ⊤ :=
      (rgsubo ψ _ _).mp (by
        rw [← hψ]; rintro _ ⟨P, rfl⟩; exact (Scheme.Opens.range_ι (OU U)) ▸ ⟨_, rfl⟩)
    let φ := ψ.comp (algebraMap Γ(T.left, U.1) (QA (dU U).Q))
    have hfV : V.2.fromSpec ≫ fU_sch U = Spec.map (CommRingCat.ofHom φ) ≫ U.2.fromSpec := by
      dsimp only [fU_sch, φ]; rw [← Category.assoc, ← Category.assoc, hψ, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hgV : V.2.fromSpec ≫ gU_sch U = Spec.map (CommRingCat.ofHom (ψ.comp (polyHom U))) := by
      change (V.2.fromSpec ≫ (OU U).ι) ≫ Spec.map (CommRingCat.ofHom (polyHom U)) = _
      rw [hψ, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    change FSec.eval (R := Γ(VU U, V.1)) sx (V.2.fromSpec ≫ fU_sch U) =
      FSec.eval (R := Γ(VU U, V.1)) atSec.{u} (V.2.fromSpec ≫ gU_sch U)
    have hL := (congr_arg (FSec.eval (R := Γ(VU U, V.1)) sx) hfV).trans
      ((FSec.eval_precomp (R := Γ(T.left, U.1)) (S := Γ(VU U, V.1)) _ sx U.2.fromSpec).trans (congr_arg (AF2.map _) (FSec.eval_fromSpec sx U)))
    have hR := (congr_arg (FSec.eval (R := Γ(VU U, V.1)) atSec.{u})
        (hgV.trans (Category.comp_id _).symm)).trans
      (FSec.eval_precomp (R := BK.{u}[X]) (S := Γ(VU U, V.1)) _ atSec.{u} (𝟙 _))
    refine hL.trans (Eq.trans ?_ hR.symm)
    have hat : atSec.{u}.eval (𝟙 atSch.{u}) =
        ⟨⟨twoU BK.{u}[X]⟩, ⟦atDat BK.{u}[X] Polynomial.X⟧⟩ :=
      (fSecEq BK.{u}[X]).apply_symm_apply _
    refine Eq.trans ?_ (congr_arg (AF2.map (ψ.comp (polyHom U))) hat.symm)
    apply AF2.ext_snd
    change AF.map φ (sx.sec U).2 =
      AF.map (ψ.comp (polyHom U)) ⟦atDat BK.{u}[X] Polynomial.X⟧
    rw [← hdU U, AF.map_atlas]
    have hb : (ψ.comp (polyHom U)) Polynomial.X = ψ (QA.inlMod (dU U).s) := by
      simp [polyHom]
    rw [hb]
    exact (afathf (istwon T U.1) (dU U) φ _).2.mp
      ⟨ψ, rfl, hsp, rfl⟩
  have hU_univ : ∀ (U : T.left.affineOpens) {Z : Scheme.{u}}
      (h₁ : Z ⟶ T.left) (h₂ : Z ⟶ atSch.{u}),
      (∀ l₁ l₂ : Z ⟶ VU U, l₁ ≫ fU_sch U = h₁ → l₁ ≫ gU_sch U = h₂ → l₂ ≫ fU_sch U = h₁ → l₂ ≫ gU_sch U = h₂ → l₁ = l₂) ∧
      (Set.range h₁.base ⊆ (U.1 : Set T.left) →
        h₂ ≫ atOv.{u}.hom = h₁ ≫ T.hom →
        sx.pullback h₁ = atSec.{u}.pullback h₂ →
        ∃ l : Z ⟶ VU U, l ≫ fU_sch U = h₁ ∧ l ≫ gU_sch U = h₂) := by
    intro U Z h₁ h₂
    have h2U := istwon T U.1
    have hsup := fun (D : Type u) [CommRing D] =>
      hotosu (A := QA (dU U).Q) (D := D)
        ((1, (dU U).m) : QA (dU U).Q)
        (((dU U).Q.B (dU U).s (dU U).s, 0) : QA (dU U).Q)
    have haff : ∀ {D : Type u} [CommRing D] (φ : Γ(T.left, U.1) →+* D) (b : D),
        AF.map φ ⟦dU U⟧ = ⟦atDat D b⟧ →
        ∃! l : Spec (CommRingCat.of D) ⟶ VU U, l ≫ fU_sch U = Spec.map (CommRingCat.ofHom φ) ≫ U.2.fromSpec ∧ l ≫ gU_sch U = Spec.map (CommRingCat.ofHom
            (Polynomial.eval₂RingHom (φ.comp (baseHom T.left T.hom U.1)) b)) := by
      intro D _ φ b heq
      rcases (afatho h2U (dU U) φ b).mpr heq with ⟨ψ, ⟨hc, hsp, hb⟩, huψ⟩
      rcases (hsup D).2 ψ hsp with ⟨l, hl⟩
      have hpoly_eq : ψ.comp (polyHom U) =
          Polynomial.eval₂RingHom (φ.comp (baseHom T.left T.hom U.1)) b := by
        apply Polynomial.ringHom_ext'
        · ext c
          have hpc : polyHom U (Polynomial.C c) = algebraMap _ _ (baseHom T.left T.hom U.1 c) := by
            simp [polyHom]
          exact (congr_arg ψ hpc).trans ((RingHom.congr_fun hc (baseHom T.left T.hom U.1 c)).trans
            (by change _ = Polynomial.eval₂ _ b (Polynomial.C c); rw [Polynomial.eval₂_C]; rfl))
        · have hpx : polyHom U Polynomial.X = QA.inlMod (dU U).s := by simp [polyHom]
          exact (congr_arg ψ hpx).trans (hb.trans
            (by change _ = Polynomial.eval₂ _ b Polynomial.X; rw [Polynomial.eval₂_X]))
      refine ⟨l, ⟨by dsimp only [fU_sch]; rw [← Category.assoc, ← Category.assoc, hl,
                    ← Spec.map_comp, ← CommRingCat.ofHom_comp, hc],
                  by change (l ≫ (OU U).ι) ≫ Spec.map (CommRingCat.ofHom (polyHom U)) = _
                     rw [hl, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hpoly_eq]⟩, ?_⟩
      rintro l' ⟨hf', hg'⟩
      let ψ' : QA (dU U).Q →+* D := ((Scheme.ΓSpecIso (CommRingCat.of (QA (dU U).Q))).inv ≫ (l' ≫ (OU U).ι).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of D)).hom).hom
      have hψ' : l' ≫ (OU U).ι = Spec.map (CommRingCat.ofHom ψ') := by
        exact spof (l' ≫ (OU U).ι)
      have hc' : ψ'.comp (algebraMap Γ(T.left, U.1) (QA (dU U).Q)) = φ := by
        haveI : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
        have hm : (l' ≫ (OU U).ι) ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(T.left, U.1) (QA (dU U).Q))) =
            Spec.map (CommRingCat.ofHom φ) :=
          (cancel_mono U.2.fromSpec).mp (by simpa only [fU_sch, Category.assoc] using hf')
        rw [hψ', ← Spec.map_comp, ← CommRingCat.ofHom_comp] at hm
        exact sp_rh_i (hm)
      have hsp' : Ideal.span ({ψ' (1, (dU U).m), ψ' ((dU U).Q.B (dU U).s (dU U).s, 0)} : Set D) = ⊤ :=
        (rgsubo ψ' _ _).mp (by
          rw [← hψ']; rintro _ ⟨P, rfl⟩; exact (Scheme.Opens.range_ι (OU U)) ▸ ⟨_, rfl⟩)
      have hb' : ψ' (QA.inlMod (dU U).s) = b := by
        have hga : l' ≫ gU_sch U = (l' ≫ (OU U).ι) ≫ Spec.map (CommRingCat.ofHom (polyHom U)) := (Category.assoc l' (OU U).ι _).symm
        rw [hga, hψ', ← Spec.map_comp, ← CommRingCat.ofHom_comp] at hg'
        have hp := sp_rh_i (hg')
        have := RingHom.congr_fun hp Polynomial.X
        simpa [polyHom] using this
      have heqψ : ψ' = ψ := huψ ψ' ⟨hc', hsp', hb'⟩
      apply (cancel_mono (OU U).ι).mp
      rw [hψ', hl, heqψ]
    have huniqZ : ∀ {Z' : Scheme.{u}} (l₁ l₂ : Z' ⟶ VU U),
        l₁ ≫ fU_sch U = l₂ ≫ fU_sch U → l₁ ≫ gU_sch U = l₂ ≫ gU_sch U → l₁ = l₂ := by
      intro Z' l₁ l₂ hf hg
      refine Z'.affineCover.hom_ext _ _ fun z => ?_
      let Rz : CommRingCat.{u} := Γ(Z'.affineCover.X z, ⊤)
      let eRz : Z'.affineCover.X z ≅ Spec Rz := (Z'.affineCover.X z).isoSpec
      apply (cancel_epi eRz.inv).mp
      let k₁ : Spec (CommRingCat.of Rz) ⟶ VU U := eRz.inv ≫ Z'.affineCover.f z ≫ l₁
      let k₂ : Spec (CommRingCat.of Rz) ⟶ VU U := eRz.inv ≫ Z'.affineCover.f z ≫ l₂
      have hfk : k₁ ≫ fU_sch U = k₂ ≫ fU_sch U := by simp [k₁, k₂, Category.assoc, hf]
      have hgk : k₁ ≫ gU_sch U = k₂ ≫ gU_sch U := by simp [k₁, k₂, Category.assoc, hg]
      let ψ₁ : QA (dU U).Q →+* Rz := ((Scheme.ΓSpecIso (CommRingCat.of (QA (dU U).Q))).inv ≫
        (k₁ ≫ (OU U).ι).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of Rz)).hom).hom
      have hψ₁ : k₁ ≫ (OU U).ι = Spec.map (CommRingCat.ofHom ψ₁) := spof (k₁ ≫ (OU U).ι)
      let algU : Γ(T.left, U.1) →+* QA (dU U).Q := algebraMap Γ(T.left, U.1) (QA (dU U).Q)
      let φ : Γ(T.left, U.1) →+* Rz := ψ₁.comp algU
      let b : Rz := ψ₁ (QA.inlMod (dU U).s)
      let evb := Polynomial.eval₂RingHom (φ.comp (baseHom T.left T.hom U.1)) b
      have h1f : k₁ ≫ fU_sch U = Spec.map (CommRingCat.ofHom φ) ≫ U.2.fromSpec :=
        (Category.assoc k₁ (OU U).ι (Spec.map (CommRingCat.ofHom algU) ≫ U.2.fromSpec)).symm.trans
          ((Category.assoc (k₁ ≫ (OU U).ι) (Spec.map (CommRingCat.ofHom algU)) U.2.fromSpec).symm.trans
            (((hψ₁ =≫ Spec.map (CommRingCat.ofHom algU)).trans
              ((Spec.map_comp (CommRingCat.ofHom algU) (CommRingCat.ofHom ψ₁)).symm.trans
                (congr_arg Spec.map (CommRingCat.ofHom_comp algU ψ₁).symm))) =≫ U.2.fromSpec))
      have h1g : k₁ ≫ gU_sch U = Spec.map (CommRingCat.ofHom evb) := by
        refine (Category.assoc k₁ (OU U).ι (Spec.map (CommRingCat.ofHom (polyHom U)))).symm.trans
          ((hψ₁ =≫ Spec.map (CommRingCat.ofHom (polyHom U))).trans
            ((Spec.map_comp (CommRingCat.ofHom (polyHom U)) (CommRingCat.ofHom ψ₁)).symm.trans
              ((congr_arg Spec.map (CommRingCat.ofHom_comp (polyHom U) ψ₁).symm).trans
                (congr_arg (fun f => Spec.map (CommRingCat.ofHom f)) ?_))))
        apply Polynomial.ringHom_ext'
        · ext c; simp [evb, polyHom, φ, algU]
        · simp [evb, polyHom, b]
      have heq_ab : AF.map φ ⟦dU U⟧ = ⟦atDat Rz b⟧ := by
        have hpb : sx.pullback (k₁ ≫ fU_sch U) = atSec.{u}.pullback (k₁ ≫ gU_sch U) := by
          have hl : sx.pullback (k₁ ≫ fU_sch U) = (sx.pullback (fU_sch U)).pullback k₁ := by
            change (fBig.{u}.map (k₁ ≫ fU_sch U).op) sx = _; rw [op_comp, fBig.{u}.map_comp]; rfl
          have hr : atSec.{u}.pullback (k₁ ≫ gU_sch U) = (atSec.{u}.pullback (gU_sch U)).pullback k₁ := by
            change (fBig.{u}.map (k₁ ≫ gU_sch U).op) atSec.{u} = _; rw [op_comp, fBig.{u}.map_comp]; rfl
          rw [hl, hr, hU_sec U]
        have hs1 : FSec.eval (R := Rz) sx (k₁ ≫ fU_sch U) =
            FSec.eval (R := Rz) atSec.{u} (k₁ ≫ gU_sch U) :=
          (fSevpb (R := Rz) sx _).trans
            ((congr_arg (fSecEq Rz) hpb).trans (fSevpb (R := Rz) atSec.{u} _).symm)
        have hL := (congr_arg (FSec.eval (R := Rz) sx) h1f).trans
          ((FSec.eval_precomp (R := Γ(T.left, U.1)) (S := Rz) φ sx U.2.fromSpec).trans
            (congr_arg (AF2.map φ) (FSec.eval_fromSpec sx U)))
        have hR := (congr_arg (FSec.eval (R := Rz) atSec.{u})
            (h1g.trans (Category.comp_id _).symm)).trans
          ((FSec.eval_precomp (R := BK.{u}[X]) (S := Rz) evb atSec.{u} (𝟙 _)).trans
            (congr_arg (AF2.map evb) ((fSecEq BK.{u}[X]).apply_symm_apply _)))
        have hsnd : AF.map φ (sx.sec U).2 = AF.map evb ⟦atDat BK.{u}[X] Polynomial.X⟧ :=
          congr_arg Sigma.snd (hL.symm.trans (hs1.trans hR))
        rwa [← hdU U, AF.map_atlas, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] at hsnd
      exact (haff (D := Rz) φ b heq_ab).unique ⟨h1f, h1g⟩ ⟨hfk.symm.trans h1f, hgk.symm.trans h1g⟩
    refine ⟨fun l₁ l₂ hf₁ hg₁ hf₂ hg₂ =>
      huniqZ l₁ l₂ (hf₁.trans hf₂.symm) (hg₁.trans hg₂.symm),
      fun hrange hover hsec => ?_⟩
    have hlift_z : ∀ z : Z.affineCover.I₀, ∃ lz : Z.affineCover.X z ⟶ VU U, lz ≫ fU_sch U = Z.affineCover.f z ≫ h₁ ∧
          lz ≫ gU_sch U = Z.affineCover.f z ≫ h₂ := fun z => by
      let Rz : CommRingCat.{u} := Γ(Z.affineCover.X z, ⊤)
      let eRz : Z.affineCover.X z ≅ Spec Rz := (Z.affineCover.X z).isoSpec
      let jz : Spec Rz ⟶ Z := eRz.inv ≫ Z.affineCover.f z
      let h1z : Spec Rz ⟶ T.left := jz ≫ h₁
      let h2z : Spec Rz ⟶ atSch.{u} := jz ≫ h₂
      haveI : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
      have hrz : Set.range h1z.base ⊆ Set.range U.2.fromSpec.base := by
        rw [U.2.range_fromSpec]; rintro _ ⟨P, rfl⟩; exact hrange ⟨_, rfl⟩
      let m0 : Spec Rz ⟶ Spec Γ(T.left, U.1) := IsOpenImmersion.lift U.2.fromSpec h1z hrz
      have hm0 : m0 ≫ U.2.fromSpec = h1z := IsOpenImmersion.lift_fac _ _ _
      let φ : Γ(T.left, U.1) →+* Rz := ((Scheme.ΓSpecIso Γ(T.left, U.1)).inv ≫ m0.appTop ≫ (Scheme.ΓSpecIso Rz).hom).hom
      have hφ : Spec.map (CommRingCat.ofHom φ) = m0 := (spof m0).symm
      rcases hatlas_hom U φ h2z (by
        rw [hφ, ← Category.assoc m0, hm0]
        exact (Category.assoc jz h₂ _).trans (jz ≫= hover)) with ⟨b, hb⟩
      have heq_ab : AF.map φ ⟦dU U⟧ = ⟦atDat Rz b⟧ := by
        have hpb : sx.pullback h1z = atSec.{u}.pullback h2z := by
          have hl : sx.pullback (jz ≫ h₁) = (sx.pullback h₁).pullback jz := by
            change (fBig.{u}.map (jz ≫ h₁).op) sx = _; rw [op_comp, fBig.{u}.map_comp]; rfl
          have hr : atSec.{u}.pullback (jz ≫ h₂) = (atSec.{u}.pullback h₂).pullback jz := by
            change (fBig.{u}.map (jz ≫ h₂).op) atSec.{u} = _
            rw [op_comp, fBig.{u}.map_comp]; rfl
          rw [hl, hr, hsec]
        have hs1 : FSec.eval (R := Rz) sx h1z = FSec.eval (R := Rz) atSec.{u} h2z :=
          (fSevpb (R := Rz) sx h1z).trans ((congr_arg (fSecEq Rz) hpb).trans
              (fSevpb (R := Rz) atSec.{u} h2z).symm)
        let evb := Polynomial.eval₂RingHom (φ.comp (baseHom T.left T.hom U.1)) b
        have h1z_eq : h1z = Spec.map (CommRingCat.ofHom φ) ≫ U.2.fromSpec := hm0.symm.trans (hφ.symm =≫ U.2.fromSpec)
        have hL := (congr_arg (FSec.eval (R := Rz) sx) h1z_eq).trans
          ((FSec.eval_precomp (R := Γ(T.left, U.1)) (S := Rz) φ sx U.2.fromSpec).trans (congr_arg (AF2.map φ) (FSec.eval_fromSpec sx U)))
        have hR := (congr_arg (FSec.eval (R := Rz) atSec.{u})
            (hb.trans (Category.comp_id _).symm)).trans
          ((FSec.eval_precomp (R := BK.{u}[X]) (S := Rz) evb atSec.{u} (𝟙 _)).trans
            (congr_arg (AF2.map evb) ((fSecEq BK.{u}[X]).apply_symm_apply _)))
        have hsnd : AF.map φ (sx.sec U).2 =
            AF.map evb ⟦atDat BK.{u}[X] Polynomial.X⟧ :=
          congr_arg Sigma.snd (hL.symm.trans (hs1.trans hR))
        rwa [← hdU U, AF.map_atlas, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] at hsnd
      rcases (haff (D := Rz) φ b heq_ab).exists with ⟨lz, hlf, hlg⟩
      have hlf' : lz ≫ fU_sch U = h1z := hlf.trans ((hφ =≫ U.2.fromSpec).trans hm0)
      exact ⟨eRz.hom ≫ lz,
        by rw [Category.assoc, hlf']; dsimp only [h1z, jz]; simp only [Category.assoc, Iso.hom_inv_id_assoc],
        by rw [Category.assoc, hlg.trans hb.symm]; dsimp only [h2z, jz]; simp only [Category.assoc, Iso.hom_inv_id_assoc]⟩
    choose lz hlf hlg using hlift_z
    refine ⟨Z.affineCover.glueMorphisms lz fun z₁ z₂ => huniqZ _ _
      (by rw [Category.assoc, Category.assoc, hlf, hlf, ← Category.assoc, ← Category.assoc,
            Limits.pullback.condition])
      (by rw [Category.assoc, Category.assoc, hlg, hlg, ← Category.assoc, ← Category.assoc,
            Limits.pullback.condition]),
      Z.affineCover.hom_ext _ _ fun z => by
        rw [← Category.assoc, Z.affineCover.ι_glueMorphisms, hlf],
      Z.affineCover.hom_ext _ _ fun z => by
        rw [← Category.assoc, Z.affineCover.ι_glueMorphisms, hlg]⟩
  let αU : ∀ U : T.left.affineOpens, yoneda.obj (VU U) ⟶ F :=
    fun U => yonedaEquiv.symm ⟨(fU_sch U, gU_sch U), hU_over U, hU_sec U⟩
  have hαU : ∀ U : T.left.affineOpens, IsOpenImmersion.presheaf (αU U) := fun U => by
    apply MorphismProperty.relative.of_exists
    intro Z g
    let qg : F.obj (op Z) := yonedaEquiv g
    let O : Z.Opens := qg.1.1 ⁻¹ᵁ U.1
    let qO := F.map O.ι.op qg
    rcases (hU_univ U qO.1.1 qO.1.2).2 (by rintro _ ⟨p, rfl⟩; exact p.2) qO.2.1 qO.2.2
      with ⟨lv, hlf, hlg⟩
    refine ⟨O.toScheme, yoneda.map lv, O.ι, ?_, inferInstance⟩
    apply prisof
    intro Q
    rw [CategoryTheory.Limits.Types.isPullback_iff]
    refine ⟨?_, fun k₁ k₂ ⟨_, h2⟩ => (cancel_mono O.ι).mp h2, ?_⟩
    · refine ConcreteCategory.hom_ext _ _ fun k => ?_
      have hL : (yoneda.map lv ≫ αU U).app Q k =
          F.map (k ≫ lv).op ⟨(fU_sch U, gU_sch U), hU_over U, hU_sec U⟩ :=
        yosyap (G := F) ⟨(fU_sch U, gU_sch U), hU_over U, hU_sec U⟩ (k ≫ lv)
      have hR : (yoneda.map O.ι ≫ g).app Q k = F.map (k ≫ O.ι).op qg := yonaap g (k ≫ O.ι)
      refine hL.trans (Eq.trans ?_ hR.symm)
      exact Subtype.ext (Prod.ext
        ((Category.assoc k lv _).trans ((k ≫= hlf).trans (Category.assoc k O.ι qg.1.1).symm))
        ((Category.assoc k lv _).trans ((k ≫= hlg).trans (Category.assoc k O.ι qg.1.2).symm)))
    · intro k₁ k₂ hk
      have hk0 := hk; rw [yosyap, yonaap] at hk0
      have hc1 : k₁ ≫ fU_sch U = k₂ ≫ qg.1.1 := congr_arg (fun w => w.1.1) hk0
      have hc2 : k₁ ≫ gU_sch U = k₂ ≫ qg.1.2 := congr_arg (fun w => w.1.2) hk0
      have hrk₂ : Set.range k₂.base ⊆ Set.range O.ι.base := by
        rw [Scheme.Opens.range_ι]; rintro _ ⟨p, rfl⟩
        change (k₂ ≫ qg.1.1).base p ∈ (U.1 : Set T.left); rw [← hc1, ← U.2.range_fromSpec]
        exact ⟨_, rfl⟩
      let q0 := IsOpenImmersion.lift O.ι k₂ hrk₂
      have hq0 : q0 ≫ O.ι = k₂ := IsOpenImmersion.lift_fac _ _ _
      refine ⟨q0, ?_, hq0⟩
      exact (hU_univ U (k₂ ≫ qg.1.1) (k₂ ≫ qg.1.2)).1 (q0 ≫ lv) k₁
        (by rw [Category.assoc, hlf]; change (q0 ≫ O.ι) ≫ qg.1.1 = _; rw [hq0])
        (by rw [Category.assoc, hlg]; change (q0 ≫ O.ι) ≫ qg.1.2 = _; rw [hq0]) hc1 hc2
  haveI : Presheaf.IsLocallySurjective Scheme.zariskiTopology.{u} (Limits.Sigma.desc αU) := ⟨by
    intro Z qg
    let 𝒱 : Z.OpenCover := Scheme.Cover.mkOfCovers T.left.affineOpens
      (fun U => (qg.1.1 ⁻¹ᵁ U.1).toScheme) (fun U => (qg.1.1 ⁻¹ᵁ U.1).ι)
      (fun z => by
        rcases (Scheme.isBasis_affineOpens T.left).exists_subset_of_mem_open
          (Set.mem_univ (qg.1.1.base z)) isOpen_univ with ⟨_, ⟨U, hUa, rfl⟩, hzU, _⟩
        exact ⟨⟨U, hUa⟩, ⟨z, hzU⟩, rfl⟩)
      (fun _ => inferInstance)
    refine Scheme.zariskiTopology.{u}.superset_covering ?_ 𝒱.mem_grothendieckTopology
    rintro Y _ ⟨W, gw, _, ⟨U⟩, rfl⟩
    refine Sieve.downward_closed _ ?_ gw
    change (Presheaf.imageSieve (Limits.Sigma.desc αU) qg).arrows (qg.1.1 ⁻¹ᵁ U.1).ι
    rw [Presheaf.imageSieve_apply]
    let qO := F.map (qg.1.1 ⁻¹ᵁ U.1).ι.op qg
    rcases (hU_univ U qO.1.1 qO.1.2).2 (by rintro _ ⟨p, rfl⟩; exact p.2) qO.2.1 qO.2.2
      with ⟨lv, hlf, hlg⟩
    refine ⟨(Limits.Sigma.ι (fun U => yoneda.obj (VU U)) U).app (op _) lv, ?_⟩
    have := ConcreteCategory.congr_hom (NatTrans.congr_app (Limits.Sigma.ι_desc αU U)
      (op (qg.1.1 ⁻¹ᵁ U.1).toScheme)) lv
    rw [NatTrans.comp_app, types_comp_apply] at this
    rw [this, yosyap]; exact Subtype.ext (Prod.ext hlf hlg)⟩
  let Fsh : Sheaf Scheme.zariskiTopology.{u} (Type u) := ⟨F, hF_sheaf⟩
  let rep := Scheme.LocalRepresentability.representableBy (F := Fsh) (f := αU) hαU
  let gd := Scheme.LocalRepresentability.glueData (F := Fsh) (f := αU) hαU
  let Vsch : Scheme.{u} := gd.glued
  let u_univ : F.obj (op Vsch) := rep.homEquiv (𝟙 Vsch)
  let f_left : Vsch ⟶ T.left := u_univ.1.1
  let g_left : Vsch ⟶ atSch.{u} := u_univ.1.2
  have hcomp_U : ∀ U : T.left.affineOpens, gd.openCover.f U ≫ f_left = fU_sch U := fun U => by
    have h1 : F.map (gd.openCover.f U).op u_univ = yonedaEquiv (αU U) := by
      change F.map (Scheme.LocalRepresentability.toGlued (F := Fsh) (f := αU) hαU U).op
        (rep.homEquiv (𝟙 Vsch)) = _
      let tg := Scheme.LocalRepresentability.toGlued (F := Fsh) (f := αU) hαU U
      have hr : rep.homEquiv tg = F.map tg.op (rep.homEquiv (𝟙 Vsch)) := (congr_arg rep.homEquiv (Category.comp_id tg).symm).trans (rep.homEquiv_comp tg (𝟙 Vsch))
      exact hr.symm.trans (Scheme.LocalRepresentability.yonedaGluedToSheaf_app_toGlued
        (F := Fsh) (f := αU) hαU (i := U))
    have h2 : yonedaEquiv (αU U) = ⟨(fU_sch U, gU_sch U), hU_over U, hU_sec U⟩ := yonedaEquiv.apply_symm_apply _
    exact congr_arg (fun w => w.1.1) (h1.trans h2)
  have hf_et : Etale f_left := by
    have : IsZariskiLocalAtSource @Etale := HasRingHomProperty.instIsZariskiLocalAtSource
    rw [IsZariskiLocalAtSource.iff_of_openCover (P := @Etale) gd.openCover]
    intro U; rw [hcomp_U U]; exact hfU_etale U
  have hf_surj : Surjective f_left := ⟨fun t => by
    rcases (Scheme.isBasis_affineOpens T.left).exists_subset_of_mem_open (Set.mem_univ t)
      isOpen_univ with ⟨_, ⟨U, hUa, rfl⟩, htU, _⟩
    rcases hfU_surj ⟨U, hUa⟩ htU with ⟨v, hv⟩
    exact ⟨(gd.openCover.f ⟨U, hUa⟩).base v, by
      change (gd.openCover.f ⟨U, hUa⟩ ≫ f_left).base v = t
      rw [hcomp_U]; exact hv⟩⟩
  let Vover : Over (OMA.S_mo_297115.baseSpec BK.{u}) := Over.mk (f_left ≫ T.hom)
  let fover : Vover ⟶ T := Over.homMk f_left rfl
  let gover : Vover ⟶ atOv.{u} := Over.homMk g_left u_univ.2.1
  refine ⟨Vover, fover, gover, hf_et, hf_surj, ?_⟩
  apply prisof
  intro Zop
  let Z := Zop.unop
  rw [CategoryTheory.Limits.Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun k => ?_
    have hL : (yoneda.map fover ≫ x).app Zop k = sx.pullback (k.left ≫ f_left) := yonaap x (k ≫ fover)
    have hR : (yoneda.map gover ≫ atNT).app Zop k =
        (yonedaEquiv atNT).pullback (k.left ≫ g_left) :=
      yonaap atNT (k ≫ gover)
    have ha : yonedaEquiv atNT = atSec.{u} := yonedaEquiv.apply_symm_apply _
    refine hL.trans (Eq.trans ?_ hR.symm)
    rw [ha]; exact (F.map k.left.op u_univ).2.2
  · rintro k₁ k₂ ⟨h1, h2⟩
    apply Over.OverMorphism.ext
    apply rep.homEquiv.injective
    have hr1 : rep.homEquiv k₁.left = F.map k₁.left.op u_univ := (congr_arg rep.homEquiv (Category.comp_id k₁.left).symm).trans (rep.homEquiv_comp k₁.left (𝟙 Vsch))
    have hr2 : rep.homEquiv k₂.left = F.map k₂.left.op u_univ := (congr_arg rep.homEquiv (Category.comp_id k₂.left).symm).trans (rep.homEquiv_comp k₂.left (𝟙 Vsch))
    rw [hr1, hr2]
    exact Subtype.ext (Prod.ext (congr_arg CommaMorphism.left h1) (congr_arg CommaMorphism.left h2))
  · intro hT hA hcomm
    have hover : hA.left ≫ atOv.{u}.hom = hT.left ≫ T.hom :=
      (Over.w hA).trans (Over.w hT).symm
    have hsec : sx.pullback hT.left = atSec.{u}.pullback hA.left := by
      have hc := hcomm; rw [yonaap, yonaap] at hc
      have ha : yonedaEquiv atNT = atSec.{u} := yonedaEquiv.apply_symm_apply _
      rwa [ha] at hc
    let kl : Z.left ⟶ Vsch := rep.homEquiv.symm ⟨(hT.left, hA.left), hover, hsec⟩
    have hkl : F.map kl.op u_univ = ⟨(hT.left, hA.left), hover, hsec⟩ := by
      change F.map kl.op (rep.homEquiv (𝟙 Vsch)) = _
      rw [← rep.homEquiv_comp, Category.comp_id, Equiv.apply_symm_apply]
    have hkf : kl ≫ f_left = hT.left := congr_arg (fun w => w.1.1) hkl
    have hkg : kl ≫ g_left = hA.left := congr_arg (fun w => w.1.2) hkl
    let kover : Z ⟶ Vover := Over.homMk kl (by
      change kl ≫ f_left ≫ T.hom = Z.hom; rw [← Category.assoc, hkf]; exact Over.w hT)
    exact ⟨kover, Over.OverMorphism.ext hkf, Over.OverMorphism.ext hkg⟩
noncomputable def fSpc : OMA.S_mo_297115.AlgebraicSpace BK.{u} where
  presheaf := fPsh.{u}
  isSheaf := fPsh_sh
  diag_representable := f_diag
  exists_etale_atlas := f_atlas
end GlobalFoldedSpace
private lemma fris {R : Type u} [CommRing R] (u₁ u₂ : Units R) (s₁ s₂ m₁ m₂ : R) (hm₁ : ∃ z, 1 - u₁.val * m₁ ^ 2 = u₁.val * s₁ ^ 2 * z) (hm₂ : ∃ z, 1 - u₂.val * m₂ ^ 2 = u₂.val * s₂ ^ 2 * z)
    (hu : u₁.val = u₂.val) (hs : s₁ = s₂)
    (hw : ∃ w : R, m₁ - m₂ = (u₂.val * s₂ * s₂) * w) :
    Nonempty (FIso (fFD R u₁ s₁ m₁ hm₁) (fFD R u₂ s₂ m₂ hm₂)) := by
  let e₁ := fQEq R u₁
  let e₂ := fQEq R u₂
  rcases hw with ⟨w, hw⟩
  refine ⟨{ e := e₁.trans e₂.symm
            map_B := fun a b => ?_
            map_s := e₂.injective ?_
            map_m := ⟨e₂.symm w, e₂.injective ?_⟩ }⟩
  · have h1 : u₂.val * e₂ (e₂.symm (e₁ a)) * e₂ (e₂.symm (e₁ b)) = u₁.val * e₁ a * e₁ b := by
      rw [e₂.apply_symm_apply, e₂.apply_symm_apply, hu]
    exact (fQB R u₂ _ _).trans (h1.trans (fQB R u₁ a b).symm)
  · change e₂ (e₂.symm (e₁ (e₁.symm s₁))) = e₂ (e₂.symm s₂)
    rw [e₂.apply_symm_apply, e₁.apply_symm_apply, e₂.apply_symm_apply, hs]
  · apply leq_ss e₂
    rw [e₂.apply_symm_apply, smul_eq_mul]
    have hL : e₂ ((e₁.trans e₂.symm) (fFD R u₁ s₁ m₁ hm₁).m) = m₁ := (e₂.apply_symm_apply _).trans (e₁.apply_symm_apply m₁)
    have hR : e₂ (fFD R u₂ s₂ m₂ hm₂).m = m₂ := e₂.apply_symm_apply m₂
    have hB : (fFD R u₂ s₂ m₂ hm₂).Q.B (fFD R u₂ s₂ m₂ hm₂).s
        (fFD R u₂ s₂ m₂ hm₂).s = u₂.val * s₂ * s₂ :=
      (fQB R u₂ (e₂.symm s₂) (e₂.symm s₂)).trans
        (by change u₂.val * e₂ (e₂.symm s₂) * e₂ (e₂.symm s₂) = _; rw [e₂.apply_symm_apply])
    exact (congr_arg₂ (· - ·) hL hR).trans (hw.trans (congr_arg (· * w) hB.symm))
private lemma fd_lsq {R : Type u} [CommRing R] [IsLocalRing R] (d : FD R) :
    ∃ r c w : R, d.Q.B d.s d.s = r ^ 2 * w ∧ d.Q.B d.m d.m = c ^ 2 * w := by
  rcases d.Q.unimod with ⟨k, xi, yi, hxyi⟩
  have hex : ∃ i : Fin k, IsUnit (d.Q.B (xi i) (yi i)) := by
    by_contra hall
    have h1 : (1 : R) ∈ IsLocalRing.maximalIdeal R :=
      hxyi ▸ Ideal.sum_mem _ fun i _ => (IsLocalRing.mem_maximalIdeal _).mpr fun hu => hall ⟨i, hu⟩
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  rcases hex with ⟨i₀, hi₀⟩
  let e₀ : d.Q.Mod := yi i₀
  let binv : R := ↑hi₀.unit⁻¹
  have hbas : ∀ a : d.Q.Mod, a = (binv * d.Q.B (xi i₀) a) • e₀ := fun a => by
    rw [mul_smul, d.Q.rank1 (xi i₀) a e₀, ← mul_smul, mul_comm binv, hi₀.mul_val_inv, one_smul]
  have hsq : ∀ a : d.Q.Mod, d.Q.B a a = (binv * d.Q.B (xi i₀) a) ^ 2 * d.Q.B e₀ e₀ := fun a => by
    let ca : R := binv * d.Q.B (xi i₀) a
    calc d.Q.B a a = d.Q.B (ca • e₀) (ca • e₀) :=
            congr_arg₂ (fun x y => d.Q.B x y) (hbas a) (hbas a)
      _ = ca * (d.Q.B e₀ (ca • e₀)) := LinearMap.congr_fun (d.Q.B.map_smul ca e₀) (ca • e₀)
      _ = ca * (ca * d.Q.B e₀ e₀) := congr_arg (ca * ·) ((d.Q.B e₀).map_smul ca e₀)
      _ = ca ^ 2 * d.Q.B e₀ e₀ := by ring
  exact ⟨binv * d.Q.B (xi i₀) d.s, binv * d.Q.B (xi i₀) d.m, d.Q.B e₀ e₀, hsq d.s, hsq d.m⟩
private lemma atDat0 {F : Type u} [Field F] (u₂ : Fˣ) (s₂ m₂ : F) (hm : ∃ z, 1 - u₂.val * m₂ ^ 2 = u₂.val * s₂ ^ 2 * z) (hs₂ : s₂ = 0) (hm_sq : u₂.val * m₂ ^ 2 = 1) :
    Nonempty (FIso (atDat F 0) (fFD F u₂ s₂ m₂ hm)) := by
  have hm_ne : m₂ ≠ 0 := fun h0 => by
    rw [h0, sq, mul_zero, mul_zero] at hm_sq; exact zero_ne_one hm_sq
  let e1 := fQEq F (1 : Fˣ)
  let e2 := fQEq F u₂
  let mulM : F ≃ₗ[F] F :=
    { toFun := fun c => m₂ * c
      invFun := fun c => m₂⁻¹ * c
      left_inv := fun c => by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hm_ne, one_mul]
      right_inv := fun c => by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul]
      map_add' := fun a b => mul_add m₂ a b
      map_smul' := fun r a => by change m₂ * (r * a) = r * (m₂ * a); ring }
  refine ⟨{ e := e1.trans (mulM.trans e2.symm)
            map_B := fun a b => ?_
            map_s := e2.injective ?_
            map_m := ⟨0, ?_⟩ }⟩
  · have hL : u₂.val * e2 (e2.symm (m₂ * e1 a)) * e2 (e2.symm (m₂ * e1 b)) =
        (1 : Fˣ).val * e1 a * e1 b := by
      rw [e2.apply_symm_apply, e2.apply_symm_apply, Units.val_one]
      calc u₂.val * (m₂ * e1 a) * (m₂ * e1 b)
          = (u₂.val * m₂ ^ 2) * e1 a * e1 b := by ring
        _ = 1 * e1 a * e1 b := by rw [hm_sq]
    exact (fQB F u₂ _ _).trans (hL.trans (fQB F (1 : Fˣ) a b).symm)
  · change e2 (e2.symm (m₂ * e1 (e1.symm 0))) = e2 (e2.symm s₂)
    rw [e2.apply_symm_apply, e1.apply_symm_apply, e2.apply_symm_apply, mul_zero, hs₂]
  · rw [smul_zero, sub_eq_zero]
    apply e2.injective
    change e2 (e2.symm (m₂ * e1 (e1.symm 1))) = e2 (e2.symm m₂)
    rw [e2.apply_symm_apply, e1.apply_symm_apply, e2.apply_symm_apply, mul_one]
open CategoryTheory in
private theorem disproof_univ : ¬ (type_of% @OMA.S_mo_297115.main.{u}) := by
  intro hmain
  let twoK : Units FK.{u} := (twoU FK.{u}).unit
  have htwoK : (twoK : FK.{u}) = 2 := rfl
  have hf_hm : ∃ z : FK.{u}, 1 - (twoK : FK.{u}) * 0 ^ 2 = (twoK : FK.{u}) * uK ^ 2 * z := by
    refine ⟨(2 * uK ^ 2)⁻¹, ?_⟩
    have hne : (2 : FK.{u}) * uK ^ 2 ≠ 0 :=
      mul_ne_zero two_ne_zero (pow_ne_zero 2 uKneze)
    rw [htwoK, sq (0 : FK.{u}), mul_zero, mul_zero, sub_zero, mul_inv_cancel₀ hne]
  let dK : FD FK.{u} := fFD FK.{u} twoK uK 0 hf_hm
  let f : CategoryTheory.yoneda.obj (OMA.S_mo_297115.specOver BK.{u} FK.{u}) ⟶
      fSpc.{u}.presheaf := mkPt FK.{u} ⟦dK⟧
  have hms_all : ∀ s : SDVR.{u},
      ∃ m z : s.subalg,
        1 - 2 * m ^ 2 = 2 * (Subalgebra.inclusion s.localA_le uA) ^ 2 * z :=
    fun s => s.ex_isq2
  choose ms zs hms using hms_all
  let twoS : ∀ s : SDVR.{u}, Units s.subalg := fun s => (twoU s.subalg).unit
  let uS : ∀ s : SDVR.{u}, s.subalg := fun s => Subalgebra.inclusion s.localA_le uA
  let dS : ∀ s : SDVR.{u}, FD s.subalg := fun s =>
    fFD s.subalg (twoS s) (uS s) (ms s) ⟨zs s, hms s⟩
  let fs : ∀ s : SDVR.{u},
      CategoryTheory.yoneda.obj (OMA.S_mo_297115.specOver BK.{u} s.subalg) ⟶
        fSpc.{u}.presheaf := fun s => mkPt s.subalg ⟦dS s⟧
  have hfs_res : ∀ s : SDVR.{u},
      CategoryTheory.yoneda.map (OMA.S_mo_297115.specOverMap BK.{u} s.subalg.val) ≫ fs s = f := by
    intro s
    refine (mkPt_c (R := s.subalg) (S := FK.{u}) s.subalg.val ⟦dS s⟧).trans ?_
    congr 1
    dsimp only [dS]
    rw [AF.map_free]
    refine Quotient.sound ⟨?_⟩
    have hu_val : Units.map s.subalg.val.toRingHom.toMonoidHom (twoS s) = twoK :=
      Units.ext rfl
    have hs_val : s.subalg.val (uS s) = uK := by
      change (uA : FK.{u}) = uK; simp [uA, pToA, uK]
    let mK : FK.{u} := s.subalg.val (ms s)
    have hne : (2 : FK.{u}) * uK ^ 2 ≠ 0 :=
      mul_ne_zero two_ne_zero (pow_ne_zero 2 uKneze)
    exact (fris _ twoK _ uK mK 0 _ hf_hm (congr_arg Units.val hu_val) hs_val
      ⟨(2 * uK ^ 2)⁻¹ * mK, by
        rw [sub_zero, htwoK]
        calc mK = (2 * uK ^ 2) * ((2 * uK ^ 2)⁻¹ * mK) := by
              rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
          _ = 2 * uK * uK * ((2 * uK ^ 2)⁻¹ * mK) := by ring⟩).some
  have hsame : ∃ (L : Type u) (hL : Field L) (haL : @Algebra BK.{u} L _ hL.toSemiring)
      (x₀ : CategoryTheory.yoneda.obj (@OMA.S_mo_297115.specOver BK.{u} _ L hL.toCommRing haL) ⟶
        fSpc.{u}.presheaf),
      ∀ s : SDVR.{u},
        @OMA.S_mo_297115.SamePoint BK.{u} _ fSpc.{u} L
          (IsLocalRing.ResidueField s.subalg) hL inferInstance haL inferInstance x₀
          (CategoryTheory.yoneda.map
            (OMA.S_mo_297115.specOverMap BK.{u} (OMA.S_mo_297115.residueAlgHom BK.{u} s.subalg)) ≫
            fs s) := by
    let x₀ := mkPt BK.{u} ⟦atDat BK.{u} 0⟧
    refine ⟨BK.{u}, inferInstance, Algebra.id BK.{u}, x₀, fun s => ?_⟩
    let κ := IsLocalRing.ResidueField s.subalg
    let res : s.subalg →ₐ[BK.{u}] κ := OMA.S_mo_297115.residueAlgHom BK.{u} s.subalg
    refine ⟨κ, inferInstance, inferInstance, Algebra.ofId BK.{u} κ, AlgHom.id BK.{u} κ, ?_⟩
    have h1 := mkPt_c (R := BK.{u}) (S := κ) (Algebra.ofId BK.{u} κ)
      ⟦atDat BK.{u} 0⟧
    have h2 := mkPt_c (R := s.subalg) (S := κ) res ⟦dS s⟧
    have h3 := mkPt_c (R := κ) (S := κ) (AlgHom.id BK.{u} κ)
      (AF.map res.toRingHom ⟦dS s⟧)
    refine h1.trans (Eq.trans ?_ ((yoneda.map _ ≫= h2).trans h3).symm)
    congr 1
    rw [AF.map_atlas, map_zero,
      show (AlgHom.id BK.{u} κ).toRingHom = RingHom.id κ from rfl, AF.map_id]
    dsimp only [dS]
    rw [AF.map_free]
    have hu_res : res (uS s) = 0 := by
      change IsLocalRing.residue s.subalg (uS s) = 0
      rw [IsLocalRing.residue_eq_zero_iff, s.dominates uA, memalo]
      exact evuA
    let mbar : κ := res (ms s)
    have hm_res : 2 * mbar ^ 2 = 1 := by
      have h1 := congr_arg res (hms s)
      simp only [map_sub, map_one, map_mul, map_pow, map_ofNat] at h1
      change 1 - 2 * mbar ^ 2 = 2 * (res (uS s)) ^ 2 * res (zs s) at h1
      rw [hu_res] at h1
      have h0 : (2 : κ) * (0 : κ) ^ 2 * res (zs s) = 0 := by ring
      rw [h0] at h1
      exact (sub_eq_zero.mp h1).symm
    have hu2 : (Units.map res.toRingHom.toMonoidHom (twoS s) : κ) = 2 := map_ofNat res 2
    exact Quotient.sound (atDat0 _ _ _ _ hu_res (by rw [hu2]; exact hm_res))
  rcases hmain BK.{u} FK.{u} fufg locA.{u} lois
    SDVR.{u} (fun s => s.subalg) (fun s => s.isLocalRing) (fun s => s.isIntegrallyClosed)
    (fun s => s.localA_le) (fun s => s.dominates) sDVR_inf
    fSpc.{u} f fs hfs_res hsame with ⟨g, hg⟩
  let xA : AF locA.{u} := (fSecEq locA.{u} (CategoryTheory.yonedaEquiv g)).2
  have hg_pt : g = mkPt locA.{u} xA := by
    apply CategoryTheory.yonedaEquiv.injective
    have hm : yonedaEquiv (mkPt locA.{u} xA) =
        (fSecEq locA.{u}).symm ⟨⟨twoU locA.{u}⟩, xA⟩ :=
      yonedaEquiv.apply_symm_apply _
    refine Eq.trans ?_ hm.symm
    apply (fSecEq locA.{u}).injective
    exact (AF2.ext_snd rfl).trans ((fSecEq locA.{u}).apply_symm_apply _).symm
  have hg' : mkPt FK.{u} (AF.map locA.{u}.val.toRingHom xA) = f :=
    (mkPt_c (R := locA.{u}) (S := FK.{u}) locA.{u}.val xA).symm.trans
      ((yoneda.map _ ≫= hg_pt.symm).trans hg)
  have hresA : AF.map locA.{u}.val.toRingHom xA = ⟦dK⟧ := mkPt_i hg'
  rcases Quotient.exists_rep xA with ⟨dA, hdA⟩
  rw [← hdA] at hresA
  rcases Quotient.exact hresA with ⟨αK⟩
  rcases fd_lsq dA with ⟨r, c, w, hBs, hBm⟩
  have hrw : r ^ 2 * w = 2 * uA ^ 2 := by
    apply Subtype.ext
    have h1 := αK.map_B (dA.baseChange locA.{u}.val.toRingHom).s
      (dA.baseChange locA.{u}.val.toRingHom).s
    rw [αK.map_s] at h1
    have hRHS : (dA.baseChange locA.{u}.val.toRingHom).Q.B
        (dA.baseChange locA.{u}.val.toRingHom).s
        (dA.baseChange locA.{u}.val.toRingHom).s = (dA.Q.B dA.s dA.s).1 := by
      exact dA.bc_Bs locA.{u}.val.toRingHom
    have hLHS : dK.Q.B dK.s dK.s = 2 * uK * uK :=
      (fQB FK.{u} twoK _ _).trans (by
        change (twoK : FK.{u}) * (fQEq FK.{u} twoK)
            ((fQEq FK.{u} twoK).symm uK) *
          (fQEq FK.{u} twoK) ((fQEq FK.{u} twoK).symm uK) = _
        rw [(fQEq FK.{u} twoK).apply_symm_apply, htwoK])
    rw [hRHS, hLHS, hBs] at h1
    have huA_val : (uA : FK.{u}) = uK := by simp [uA, pToA, uK]
    have h2v : (2 * uA ^ 2 : locA.{u}).1 = 2 * uK * uK := by
      change (2 : FK.{u}) * (uA : FK.{u}) ^ 2 = 2 * uK * uK; rw [huA_val]; ring
    exact h1.symm.trans h2v.symm
  rcases dA.hm with ⟨z, hz⟩
  rw [hBm, hBs, hrw] at hz
  exact locA_no r c w z hrw hz
end Mo297115

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297115.main) := Mo297115.disproof_univ
