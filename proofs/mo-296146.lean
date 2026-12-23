import OMAStatements.S_mo_296146

namespace OMA_mo_296146

open OMA.S_mo_296146 Ideal

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]

private lemma exists_pth_root_O (a : O p k) : ∃ b : O p k, b ^ p = a := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hpoly : (Polynomial.X ^ p - Polynomial.C (a : L p k)).natDegree ≠ 0 := by
    rw [Polynomial.natDegree_X_pow_sub_C]
    exact hp.ne'
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (Polynomial.X ^ p - Polynomial.C (a : L p k)) (by
    intro hdeg
    exact hpoly (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq hdeg)))
  have hrp : r ^ p = (a : L p k) := by
    simpa [Polynomial.IsRoot, sub_eq_zero] using hr
  have hr_int_O : IsIntegral (O p k) r := by
    refine ⟨Polynomial.X ^ p - Polynomial.C a, Polynomial.monic_X_pow_sub_C a hp.ne', ?_⟩
    simp [hrp]
  have hr_int_V : IsIntegral (V p k) r :=
    isIntegral_trans (R := V p k) (A := O p k) r hr_int_O
  exact ⟨⟨r, hr_int_V⟩, Subtype.ext hrp⟩

private lemma part1 [IsAlgClosed k] (x : L p k) :
    x ∈ integralClosure (V p k) (L p k) ↔
      ∀ n : ℕ, (minpoly (K p k) x).coeff n ∈ Set.range (algebraMap (V p k) (K p k)) := by
  haveI : PerfectRing k p := PerfectRing.ofSurjective k p fun a => by
    have hp : 0 < p := (Fact.out : p.Prime).pos
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (Polynomial.X ^ p - Polynomial.C a) (by
      intro hdeg
      have hnd : (Polynomial.X ^ p - Polynomial.C a).natDegree = 0 :=
        Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq hdeg)
      rw [Polynomial.natDegree_X_pow_sub_C] at hnd
      exact hp.ne' hnd)
    exact ⟨r, by change r ^ p = a; simpa [Polynomial.IsRoot, sub_eq_zero] using hr⟩
  haveI : IsDiscreteValuationRing (V p k) := inferInstance
  haveI : IsIntegrallyClosed (V p k) := inferInstance
  have hx : IsIntegral (K p k) x := Algebra.IsIntegral.isIntegral x
  constructor
  · intro hmem n
    have hq := minpoly.isIntegrallyClosed_eq_field_fractions (R := V p k) (K := K p k) (L := L p k) hmem
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at hq
    rw [hq, Polynomial.coeff_map]
    exact ⟨(minpoly (V p k) x).coeff n, rfl⟩
  · intro hcoeff
    classical
    let q : Polynomial (V p k) :=
      ∑ i ∈ Finset.range ((minpoly (K p k) x).natDegree + 1),
        Polynomial.monomial i (hcoeff i).choose
    have hq_map : q.map (algebraMap (V p k) (K p k)) = minpoly (K p k) x := by
      ext n
      rw [Polynomial.coeff_map]
      simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, map_sum]
      by_cases hn : n ≤ (minpoly (K p k) x).natDegree
      · rw [Finset.sum_eq_single n]
        · simp only [↓reduceIte]; exact (hcoeff n).choose_spec
        · intro b _ hbn; simp [hbn]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) hnot
      · rw [Finset.sum_eq_zero]
        · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hn)).symm
        · intro b hb
          have hbn : b ≠ n := by
            have := Finset.mem_range.mp hb
            omega
          simp [hbn]
    have hq_monic : q.Monic := by
      have hm : (minpoly (K p k) x).Monic := minpoly.monic hx
      have hinj := IsFractionRing.injective (V p k) (K p k)
      change q.leadingCoeff = 1
      apply hinj
      rw [← Polynomial.leadingCoeff_map_of_injective hinj, hq_map, hm.leadingCoeff, map_one]
    refine ⟨q, hq_monic, ?_⟩
    have hev : Polynomial.aeval x (minpoly (K p k) x) = 0 := minpoly.aeval (K p k) x
    rw [← hq_map] at hev
    rw [Polynomial.aeval_map_algebraMap] at hev
    exact hev

private lemma part2 :
    ∃ e : ModP (C p k) p ≃+* ModP (O p k) p,
      ∀ a : O p k, e (Ideal.Quotient.mk _ (algebraMap (O p k) (C p k) a)) =
        Ideal.Quotient.mk _ a := by
  let f : C p k →+* ModP (O p k) p := (AdicCompletion.evalOneₐ (pIdeal (O p k) p)).toRingHom
  have hsurj : Function.Surjective f := AdicCompletion.evalOneₐ_surjective (pIdeal (O p k) p)
  have hker : RingHom.ker f = pIdeal (C p k) p := by
    have h1 : RingHom.ker f = (pIdeal (O p k) p).map (algebraMap (O p k) (C p k)) :=
      AdicCompletion.ker_evalOneₐ_eq_map (pIdeal (O p k) p) (Submodule.fg_span_singleton _)
    rw [h1]
    simp [pIdeal, Ideal.map_span]
  let e : ModP (C p k) p ≃+* ModP (O p k) p :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  refine ⟨e, fun a => ?_⟩
  change f (algebraMap (O p k) (C p k) a) = Ideal.Quotient.mk (pIdeal (O p k) p) a
  exact AlgHom.commutes (AdicCompletion.evalOneₐ (pIdeal (O p k) p)) a

private lemma frob_surj_modP_C :
    Function.Surjective (frobenius (ModP (C p k) p) p) := by
  obtain ⟨e, he⟩ := part2 p k
  intro y
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (e y)
  obtain ⟨b, hb⟩ := exists_pth_root_O p k a
  refine ⟨Ideal.Quotient.mk _ (algebraMap (O p k) (C p k) b), ?_⟩
  apply e.injective
  change e ((Ideal.Quotient.mk _ (algebraMap (O p k) (C p k) b)) ^ p) = e y
  rw [map_pow, he b, ← map_pow, hb, ha]

private lemma part3 : Function.Surjective (θ p k) :=
  surjective_fontaineTheta (R := C p k) (p := p) (frob_surj_modP_C p k)

private lemma c_p_regular (x : C p k) (hx : (p : C p k) * x = 0) : x = 0 := by
  have hpO : ∀ a : O p k, (p : O p k) * a = 0 → a = 0 := by
    intro a ha
    have haL : (p : L p k) * (a : L p k) = 0 := by exact_mod_cast congrArg Subtype.val ha
    have hpL : (p : L p k) ≠ 0 := by
      have hpV : (p : V p k) ≠ 0 := (WittVector.irreducible (p := p) (k := k)).ne_zero
      have hL : Function.Injective (algebraMap (V p k) (L p k)) := by
        rw [IsScalarTower.algebraMap_eq (V p k) (K p k) (L p k)]
        exact (algebraMap (K p k) (L p k)).injective.comp (IsFractionRing.injective _ _)
      intro h0
      apply hpV
      exact hL (by simpa using h0)
    exact Subtype.ext ((mul_eq_zero.mp haL).resolve_left hpL)
  ext n
  have h1 := congrArg (fun z : C p k => z.val (n + 1)) hx
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x.val (n + 1))
  have hr_mem : (p : O p k) * r ∈ pIdeal (O p k) p ^ (n + 1) := by
    have h0 : Ideal.Quotient.mk (pIdeal (O p k) p ^ (n + 1) • (⊤ : Submodule (O p k) (O p k))) ((p : O p k) * r) = 0 := by
      rw [map_mul, hr]
      exact h1
    rw [Ideal.Quotient.eq_zero_iff_mem, smul_eq_mul, Ideal.mul_top] at h0
    exact h0
  rw [pIdeal, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hr_mem
  rcases hr_mem with ⟨q, hq⟩
  rw [pow_succ'] at hq
  have hreq : r = (p : O p k) ^ n * q := by
    have hsub : (p : O p k) * (r - (p : O p k) ^ n * q) = 0 := by
      rw [mul_sub, ← mul_assoc, hq, sub_self]
    exact sub_eq_zero.mp (hpO _ hsub)
  have hmem_n : r ∈ pIdeal (O p k) p ^ n := by
    rw [pIdeal, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact ⟨q, hreq⟩
  have htrans := x.property (Nat.le_succ n)
  rw [← htrans, ← hr]
  change Ideal.Quotient.mk (pIdeal (O p k) p ^ n • (⊤ : Submodule (O p k) (O p k))) r = 0
  simpa [Ideal.Quotient.eq_zero_iff_mem, smul_eq_mul, Ideal.mul_top] using hmem_n

private lemma s_pow_eq (s : ℕ → O p k) (hs0 : s 0 = p) (hs : ∀ n, s (n + 1) ^ p = s n) :
    ∀ n : ℕ, s n ^ (p ^ n) = p := by
  intro n
  induction n with
  | zero => simpa using hs0
  | succ n ih =>
    rw [pow_succ', pow_mul, hs n, ih]

private lemma pow_p_smodEq {R : Type*} [CommRing R] {a b : R} {k : ℕ} (hk : 1 ≤ k)
    (h : a - b ∈ Ideal.span {(p : R)} ^ k) : a ^ p - b ^ p ∈ Ideal.span {(p : R)} ^ (k + 1) := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h ⊢
  rcases h with ⟨c, hc⟩
  have ha : a = (p : R) ^ k * c + b := by rw [add_comm]; exact eq_add_of_sub_eq' hc
  rw [ha, add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, mul_one, Nat.choose_zero_right, Nat.cast_one, tsub_zero, add_sub_cancel_right]
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
  apply Ideal.sum_mem
  intro i hi
  have hi_lt : i < p := Finset.mem_range.mp hi
  have hp : p.Prime := Fact.out
  by_cases hi0 : i = 0
  · subst hi0
    simp only [Nat.zero_add, pow_one, Nat.choose_one_right]
    have h1 : (p : R) ^ k * c * b ^ (p - 1) * (p : R) = (p : R) ^ (k + 1) * (c * b ^ (p - 1)) := by
      rw [pow_succ]; ring
    rw [h1, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact ⟨_, rfl⟩
  · have hi2 : 2 ≤ i + 1 := by omega
    have h2 : k + 1 ≤ k * (i + 1) := by nlinarith
    rw [mul_pow, ← pow_mul]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h2
    rw [hd, pow_add (p : R)]
    have : (p : R) ^ (k + 1) * (p : R) ^ d * c ^ (i + 1) * b ^ (p - (i + 1)) * (p.choose (i + 1) : R) =
        (p : R) ^ (k + 1) * ((p : R) ^ d * c ^ (i + 1) * b ^ (p - (i + 1)) * (p.choose (i + 1) : R)) := by ring
    rw [this, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact ⟨_, rfl⟩

private lemma pTilt_untilt (s : ℕ → O p k) (hs0 : s 0 = p) (hs : ∀ n, s (n + 1) ^ p = s n) :
    (pTilt p k s hs).untilt = (p : C p k) := by
  rw [IsHausdorff.eq_iff_smodEq (I := pIdeal (C p k) p)]
  intro n
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  let xn : PreTilt (C p k) p := ((frobeniusEquiv (PreTilt (C p k) p) p).symm^[n]) (pTilt p k s hs)
  have hxn_coeff : PreTilt.coeff 0 xn = PreTilt.coeff n (pTilt p k s hs) := by
    simp [xn]
  have hbase : xn.untilt - algebraMap (O p k) (C p k) (s n) ∈ pIdeal (C p k) p ^ 1 := by
    rw [pow_one, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, PreTilt.mk_untilt_eq_coeff_zero, hxn_coeff]
    exact sub_self _
  have hpow : ∀ m, xn.untilt ^ (p ^ m) - (algebraMap (O p k) (C p k) (s n)) ^ (p ^ m) ∈ pIdeal (C p k) p ^ (m + 1) := by
    intro m
    induction m with
    | zero => simpa using hbase
    | succ m ih =>
      rw [pow_succ p m, pow_mul, pow_mul]
      exact pow_p_smodEq p (by omega) ih
  have hfinal := hpow n
  rw [PreTilt.untilt_iterate_frobeniusEquiv_symm_pow, ← map_pow, s_pow_eq p k s hs0 hs n, map_natCast] at hfinal
  exact Ideal.pow_le_pow_right (Nat.le_succ n) hfinal

private lemma dvd_in_PreTilt_of_coeff_zero (s : ℕ → O p k) (hs0 : s 0 = p)
    (hs : ∀ n, s (n + 1) ^ p = s n) (a : PreTilt (C p k) p) (ha0 : PreTilt.coeff 0 a = 0) :
    ∃ q : PreTilt (C p k) p, pTilt p k s hs * q = a := by
  obtain ⟨e, he⟩ := part2 p k
  have hp_ne_L : (p : L p k) ≠ 0 := by
    have hpV : (p : V p k) ≠ 0 := (WittVector.irreducible (p := p) (k := k)).ne_zero
    have hL : Function.Injective (algebraMap (V p k) (L p k)) := by
      rw [IsScalarTower.algebraMap_eq (V p k) (K p k) (L p k)]
      exact (algebraMap (K p k) (L p k)).injective.comp (IsFractionRing.injective _ _)
    intro h0; exact hpV (hL (by simpa using h0))
  have hs_ne_L : ∀ n, (s n : L p k) ≠ 0 := by
    intro n h0
    have hpow : (s n : L p k) ^ (p ^ n) = (p : L p k) := by exact_mod_cast congrArg Subtype.val (s_pow_eq p k s hs0 hs n)
    rw [h0, zero_pow (pow_ne_zero n (Fact.out : p.Prime).ne_zero)] at hpow
    exact hp_ne_L hpow.symm
  -- Lift e (PreTilt.coeff n a) to b n ∈ O p k
  have hlift : ∀ n : ℕ, ∃ b : O p k, Ideal.Quotient.mk (pIdeal (O p k) p) b = e (PreTilt.coeff n a) :=
    fun n => Ideal.Quotient.mk_surjective (e (PreTilt.coeff n a))
  let b : ℕ → O p k := fun n => (hlift n).choose
  have hb : ∀ n, Ideal.Quotient.mk (pIdeal (O p k) p) (b n) = e (PreTilt.coeff n a) :=
    fun n => (hlift n).choose_spec
  -- For each n, s n ∣ b n in O p k
  have hdvd : ∀ n : ℕ, ∃ d : O p k, b n = s n * d := by
    intro n
    have hpow0 : Ideal.Quotient.mk (pIdeal (O p k) p) (b n ^ (p ^ n)) = 0 := by
      rw [map_pow, hb n, ← map_pow]
      have hcoeff : (PreTilt.coeff n a) ^ (p ^ n) = PreTilt.coeff 0 a := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', pow_mul]
          have hstep : (PreTilt.coeff (n + 1) a) ^ p = PreTilt.coeff n a := a.2 n
          rw [hstep, ih]
      rw [hcoeff, ha0, map_zero]
    rw [Ideal.Quotient.eq_zero_iff_mem, pIdeal, Ideal.mem_span_singleton] at hpow0
    rcases hpow0 with ⟨c, hc⟩
    have hdivL : ((b n : L p k) / (s n : L p k)) ^ (p ^ n) = (c : L p k) := by
      rw [div_pow, div_eq_iff (pow_ne_zero _ (hs_ne_L n))]
      have hcL : (b n : L p k) ^ (p ^ n) = (p : L p k) * (c : L p k) := by exact_mod_cast congrArg Subtype.val hc
      have hsL : (s n : L p k) ^ (p ^ n) = (p : L p k) := by exact_mod_cast congrArg Subtype.val (s_pow_eq p k s hs0 hs n)
      rw [hcL, hsL, mul_comm]
    have hintO : IsIntegral (O p k) ((b n : L p k) / (s n : L p k)) := by
      refine ⟨Polynomial.X ^ (p ^ n) - Polynomial.C c,
        Polynomial.monic_X_pow_sub_C c (pow_ne_zero n (Fact.out : p.Prime).ne_zero), ?_⟩
      simp [hdivL]
    have hintV : IsIntegral (V p k) ((b n : L p k) / (s n : L p k)) :=
      isIntegral_trans (R := V p k) (A := O p k) _ hintO
    refine ⟨⟨(b n : L p k) / (s n : L p k), hintV⟩, Subtype.ext ?_⟩
    exact (mul_div_cancel₀ (b n : L p k) (hs_ne_L n)).symm
  let d : ℕ → O p k := fun n => (hdvd n).choose
  have hd : ∀ n, b n = s n * d n := fun n => (hdvd n).choose_spec
  -- Show (d (n + 2) ^ p - d (n + 1)) ^ p ∈ p * O p k for all n, so q n := e.symm (mk (d (n + 1) ^ p)) is in PreTilt!
  have hd_compat : ∀ n : ℕ, Ideal.Quotient.mk (pIdeal (O p k) p) ((d (n + 2) ^ p - d (n + 1)) ^ p) = 0 := by
    intro n
    have hstep : Ideal.Quotient.mk (pIdeal (O p k) p) (b (n + 2) ^ p - b (n + 1)) = 0 := by
      rw [map_sub, map_pow, hb (n + 2), hb (n + 1), ← map_pow]
      have : (PreTilt.coeff (n + 2) a) ^ p = PreTilt.coeff (n + 1) a := a.2 (n + 1)
      rw [this, sub_self]
    rw [Ideal.Quotient.eq_zero_iff_mem, pIdeal, Ideal.mem_span_singleton] at hstep
    rcases hstep with ⟨t, ht⟩
    rw [hd (n + 2), hd (n + 1), mul_pow, hs (n + 1), ← mul_sub] at ht
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hpow_ge : p ≤ p ^ (n + 1) * (p - 1) := by
      have h1 : p ≤ p ^ (n + 1) := by
        rw [pow_succ']
        exact Nat.le_mul_of_pos_right p (pow_pos (Fact.out : p.Prime).pos n)
      exact le_trans h1 (Nat.le_mul_of_pos_right _ (by omega))
    -- In O p k: s (n + 1) ^ p * (d (n + 2) ^ p - d (n + 1)) ^ p = p ^ p * t ^ p = p * (p ^ (p - 1) * t ^ p)
    -- And p ^ (p - 1) = s (n + 1) ^ (p ^ (n + 1) * (p - 1)) = s (n + 1) ^ p * s (n + 1) ^ (p ^ (n + 1) * (p - 1) - p)
    have hpow_p : (p : O p k) ^ p = (p : O p k) * (p : O p k) ^ (p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hs_pow : (p : O p k) ^ (p - 1) =
        s (n + 1) ^ p * s (n + 1) ^ (p ^ (n + 1) * (p - 1) - p) := by
      rw [← pow_add, Nat.add_sub_of_le hpow_ge, pow_mul, s_pow_eq p k s hs0 hs (n + 1)]
    have hmul_eq : s (n + 1) ^ p * (d (n + 2) ^ p - d (n + 1)) ^ p =
        s (n + 1) ^ p * ((p : O p k) * (s (n + 1) ^ (p ^ (n + 1) * (p - 1) - p) * t ^ p)) := by
      calc s (n + 1) ^ p * (d (n + 2) ^ p - d (n + 1)) ^ p
          = (s (n + 1) * (d (n + 2) ^ p - d (n + 1))) ^ p := (mul_pow _ _ p).symm
        _ = ((p : O p k) * t) ^ p := by rw [ht]
        _ = (p : O p k) ^ p * t ^ p := mul_pow _ _ p
        _ = (p : O p k) * (p : O p k) ^ (p - 1) * t ^ p := by rw [hpow_p]
        _ = (p : O p k) * (s (n + 1) ^ p * s (n + 1) ^ (p ^ (n + 1) * (p - 1) - p)) * t ^ p := by rw [hs_pow]
        _ = s (n + 1) ^ p * ((p : O p k) * (s (n + 1) ^ (p ^ (n + 1) * (p - 1) - p) * t ^ p)) := by ring
    have heq_O : (d (n + 2) ^ p - d (n + 1)) ^ p =
        (p : O p k) * (s (n + 1) ^ (p ^ (n + 1) * (p - 1) - p) * t ^ p) := by
      apply Subtype.ext
      have hL := congrArg Subtype.val hmul_eq
      exact mul_left_cancel₀ (pow_ne_zero p (hs_ne_L (n + 1))) (by simpa using hL)
    rw [Ideal.Quotient.eq_zero_iff_mem, pIdeal, Ideal.mem_span_singleton]
    exact ⟨_, heq_O⟩
  let q : PreTilt (C p k) p :=
    ⟨fun n => e.symm (Ideal.Quotient.mk (pIdeal (O p k) p) (d (n + 1) ^ p)), fun n => by
      apply e.injective
      rw [map_pow, e.apply_symm_apply, e.apply_symm_apply]
      have hsub : Ideal.Quotient.mk (pIdeal (O p k) p) (d (n + 2) ^ p) ^ p -
          Ideal.Quotient.mk (pIdeal (O p k) p) (d (n + 1) ^ p) = 0 := by
        rw [map_pow (Ideal.Quotient.mk (pIdeal (O p k) p)) (d (n + 1)), ← sub_pow_char, ← map_sub, ← map_pow]
        exact hd_compat n
      exact sub_eq_zero.mp hsub⟩
  refine ⟨q, ?_⟩
  apply Subtype.ext; funext n
  apply e.injective
  change e (PreTilt.coeff n (pTilt p k s hs) * PreTilt.coeff n q) = e (PreTilt.coeff n a)
  rw [map_mul]
  have h1 : e (PreTilt.coeff n (pTilt p k s hs)) = Ideal.Quotient.mk (pIdeal (O p k) p) (s n) := he (s n)
  have h2 : e (PreTilt.coeff n q) = Ideal.Quotient.mk (pIdeal (O p k) p) (d (n + 1) ^ p) :=
    e.apply_symm_apply _
  rw [h1, h2, ← hs n, ← map_mul, ← mul_pow, ← hd (n + 1), map_pow, hb (n + 1), ← map_pow]
  have : (PreTilt.coeff (n + 1) a) ^ p = PreTilt.coeff n a := a.2 n
  rw [this]

private lemma witt_div_p_of_coeff_zero (w : WittVector p (PreTilt (C p k) p)) (hw : w.coeff 0 = 0) :
    ∃ w' : WittVector p (PreTilt (C p k) p), w = (p : WittVector p (PreTilt (C p k) p)) * w' := by
  haveI : PerfectRing (PreTilt (C p k) p) p := inferInstance
  -- Since w.coeff 0 = 0, w = verschiebung u for u = mk' p (fun n => w.coeff (n + 1))
  let u : WittVector p (PreTilt (C p k) p) := WittVector.mk' (fun n => w.coeff (n + 1))
  have hwu : w = WittVector.verschiebung u := by
    ext n
    cases n with
    | zero => simpa using hw
    | succ n => simp [u]
  -- Since frobenius is surjective on WittVector p (PreTilt (C p k) p), pick w' with frobenius w' = u
  have hfrob_surj : Function.Surjective (WittVector.frobenius (p := p) (R := PreTilt (C p k) p)) := by
    intro v
    refine ⟨WittVector.mk' (fun n => (frobeniusEquiv (PreTilt (C p k) p) p).symm (v.coeff n)), ?_⟩
    ext n
    rw [WittVector.coeff_frobenius_charP]
    exact (frobeniusEquiv (PreTilt (C p k) p) p).apply_symm_apply (v.coeff n)
  obtain ⟨w', hw'⟩ := hfrob_surj u
  refine ⟨w', ?_⟩
  rw [hwu, ← hw', WittVector.verschiebung_frobenius, mul_comm]

private lemma part4 :
    ∃ s : ℕ → O p k, s 0 = p ∧ ∃ hs : ∀ n, s (n + 1) ^ p = s n,
      RingHom.ker (θ p k) = span {ξ p k s hs} ∧
      ∀ N : ℕ, RingHom.ker (θ p k) ^ N = span {(ξ p k s hs) ^ N} := by
  let s : ℕ → O p k := Nat.rec (p : O p k) (fun _ prev => (exists_pth_root_O p k prev).choose)
  have hs0 : s 0 = p := rfl
  have hs : ∀ n, s (n + 1) ^ p = s n := fun n => (exists_pth_root_O p k (s n)).choose_spec
  have hθ_xi : θ p k (ξ p k s hs) = 0 := by
    unfold ξ θ
    rw [map_sub, map_natCast, WittVector.fontaineTheta_teichmuller, pTilt_untilt p k s hs0 hs, sub_self]
  have hstep : ∀ x : WittVector p (PreTilt (C p k) p), θ p k x = 0 →
      ∃ q : PreTilt (C p k) p, ∃ x' : WittVector p (PreTilt (C p k) p),
        θ p k x' = 0 ∧ x = WittVector.teichmuller p q * ξ p k s hs + (p : WittVector p (PreTilt (C p k) p)) * x' := by
    intro x hx
    have hcoeff0 : PreTilt.coeff 0 (x.coeff 0) = 0 := by
      rw [← WittVector.mk_fontaineTheta, hx, map_zero]
    obtain ⟨q, hq⟩ := dvd_in_PreTilt_of_coeff_zero p k s hs0 hs (x.coeff 0) hcoeff0
    let x1 : WittVector p (PreTilt (C p k) p) := x - WittVector.teichmuller p q * ξ p k s hs
    have hx1_coeff0 : x1.coeff 0 = 0 := by
      rw [← WittVector.constantCoeff_apply]
      simp only [x1, ξ, map_sub, map_mul, map_natCast, WittVector.constantCoeff_apply,
        WittVector.teichmuller_coeff_zero]
      rw [CharP.cast_eq_zero (PreTilt (C p k) p) p, sub_zero, mul_comm q, hq, sub_self]
    obtain ⟨x', hx'⟩ := witt_div_p_of_coeff_zero p k x1 hx1_coeff0
    have hθx' : θ p k x' = 0 := by
      apply c_p_regular p k
      have h1 : θ p k x1 = 0 := by
        simp only [x1, map_sub, map_mul, hx, hθ_xi, mul_zero, sub_zero]
      rw [hx', map_mul, map_natCast] at h1
      exact h1
    refine ⟨q, x', hθx', ?_⟩
    have : x = WittVector.teichmuller p q * ξ p k s hs + x1 := by simp [x1]
    rw [this, hx']
  have hker : RingHom.ker (θ p k) = span {ξ p k s hs} := by
    apply le_antisymm
    · intro x hx
      rw [RingHom.mem_ker] at hx
      -- Build sequence (x_n, q_n) by recursion
      let recPair : ℕ → { z : WittVector p (PreTilt (C p k) p) // θ p k z = 0 } :=
        Nat.rec ⟨x, hx⟩ fun _ prev =>
          ⟨(hstep prev.1 prev.2).choose_spec.choose, (hstep prev.1 prev.2).choose_spec.choose_spec.1⟩
      let qSeq : ℕ → PreTilt (C p k) p := fun n => (hstep (recPair n).1 (recPair n).2).choose
      have hrec : ∀ n, (recPair n).1 =
          WittVector.teichmuller p (qSeq n) * ξ p k s hs +
            (p : WittVector p (PreTilt (C p k) p)) * (recPair (n + 1)).1 :=
        fun n => (hstep (recPair n).1 (recPair n).2).choose_spec.choose_spec.2
      let ySeq : ℕ → WittVector p (PreTilt (C p k) p) := fun N =>
        ∑ n ∈ Finset.range N, (p : WittVector p (PreTilt (C p k) p)) ^ n * WittVector.teichmuller p (qSeq n)
      have hx_rem : ∀ N, x - ySeq N * ξ p k s hs = (p : WittVector p (PreTilt (C p k) p)) ^ N * (recPair N).1 := by
        intro N
        induction N with
        | zero => simp [ySeq, recPair]
        | succ N ih =>
          simp only [ySeq, Finset.sum_range_succ, add_mul]
          have h1 : x - (ySeq N * ξ p k s hs + (p : WittVector p (PreTilt (C p k) p)) ^ N *
              WittVector.teichmuller p (qSeq N) * ξ p k s hs) =
              (x - ySeq N * ξ p k s hs) - (p : WittVector p (PreTilt (C p k) p)) ^ N *
              (WittVector.teichmuller p (qSeq N) * ξ p k s hs) := by ring
          rw [h1, ih, hrec N]
          ring
      -- ySeq is p-adically Cauchy in WittVector p (PreTilt (C p k) p)
      let I : Ideal (WittVector p (PreTilt (C p k) p)) := Ideal.span {(p : WittVector p (PreTilt (C p k) p))}
      haveI : IsAdicComplete I (WittVector p (PreTilt (C p k) p)) := inferInstance
      have hcauchy : ∀ {m n : ℕ}, m ≤ n →
          ySeq m ≡ ySeq n [SMOD I ^ m • (⊤ : Submodule (WittVector p (PreTilt (C p k) p)) (WittVector p (PreTilt (C p k) p)))] := by
        intro m n hmn
        rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
        have hdiff : ySeq m - ySeq (m + d) =
            -(∑ j ∈ Finset.range d, (p : WittVector p (PreTilt (C p k) p)) ^ (m + j) *
              WittVector.teichmuller p (qSeq (m + j))) := by
          simp only [ySeq, Finset.sum_range_add, sub_add_eq_sub_sub, sub_self, zero_sub]
        rw [hdiff]
        apply Submodule.neg_mem
        apply Ideal.sum_mem
        intro j _
        rw [pow_add, mul_assoc]
        exact Ideal.mul_mem_right _ _ (by rw [Ideal.span_singleton_pow]; exact Ideal.subset_span rfl)
      obtain ⟨y, hy⟩ := IsPrecomplete.prec (I := I) (M := WittVector p (PreTilt (C p k) p)) inferInstance hcauchy
      have hxy : x = y * ξ p k s hs := by
        rw [IsHausdorff.eq_iff_smodEq (I := I)]
        intro N
        rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
        have hsplit : x - y * ξ p k s hs = (x - ySeq N * ξ p k s hs) + (ySeq N - y) * ξ p k s hs := by ring
        rw [hsplit]
        apply Ideal.add_mem
        · rw [hx_rem N]
          exact Ideal.mul_mem_right _ _ (by rw [Ideal.span_singleton_pow]; exact Ideal.subset_span rfl)
        · have hyN := hy N
          rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hyN
          exact Ideal.mul_mem_right _ _ hyN
      rw [Ideal.mem_span_singleton]
      exact ⟨y, by rw [hxy, mul_comm]⟩
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      exact hθ_xi
  refine ⟨s, hs0, hs, hker, fun N => ?_⟩
  rw [hker, Ideal.span_singleton_pow]

end OMA_mo_296146

theorem OMA.solution : type_of% @OMA.S_mo_296146.main := by
  intro p _ k _ _ _
  exact ⟨OMA_mo_296146.part1 p k, OMA_mo_296146.part2 p k,
    OMA_mo_296146.part3 p k, OMA_mo_296146.part4 p k⟩
