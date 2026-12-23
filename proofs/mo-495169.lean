import OMAStatements.S_mo_495169

open OMA.S_mo_495169

-- ============================================================================
-- Section 1: Prime ideal P_p in ZLoc p hp and projection homs
-- ============================================================================

private lemma p_ne_zero_zloc (p : ℕ) (hp : Nat.Prime p) : (p : ZLoc p hp) ≠ 0 := by
  intro h
  have hq : (p : ℚ) = 0 := congrArg Subtype.val h
  exact hp.ne_zero (Nat.cast_eq_zero.mp hq)

private lemma p_ne_zero_bpstar (p : ℕ) (hp : Nat.Prime p) : (p : BPStar p hp) ≠ 0 := by
  intro h
  have h1 : (MvPolynomial.C (p : ZLoc p hp) : BPStar p hp) = 0 := by
    simpa only [map_natCast] using h
  have h2 := congrArg (MvPolynomial.coeff 0) h1
  rw [MvPolynomial.coeff_C, if_pos rfl, MvPolynomial.coeff_zero] at h2
  exact p_ne_zero_zloc p hp h2

private lemma p_dvd_mul_int (p : ℕ) (hp : Nat.Prime p) {a b : ℤ} (h : (p : ℤ) ∣ a * b) :
    (p : ℤ) ∣ a ∨ (p : ℤ) ∣ b := by
  have hnat : p ∣ a.natAbs * b.natAbs := by
    rw [← Int.natAbs_mul]
    exact Int.ofNat_dvd_left.mp h
  rcases hp.dvd_mul.mp hnat with h1 | h2
  · exact Or.inl (Int.ofNat_dvd_left.mpr h1)
  · exact Or.inr (Int.ofNat_dvd_left.mpr h2)

private lemma p_dvd_num_of_mem_span (p : ℕ) (hp : Nat.Prime p) (q : ZLoc p hp) :
    q ∈ Ideal.span ({(p : ZLoc p hp)} : Set (ZLoc p hp)) ↔ (p : ℤ) ∣ q.1.num := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨r, hr⟩
    have hval : q.1 = (p : ℚ) * r.1 := congrArg Subtype.val hr
    have hmul : q.1.num * (r.1.den : ℤ) = (p : ℤ) * r.1.num * (q.1.den : ℤ) := by
      have hq := q.1.mul_den_eq_num
      have hr' := r.1.mul_den_eq_num
      have hqden : (q.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.1.den_nz
      have hrden : (r.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.1.den_nz
      have hrat : ((q.1.num * (r.1.den : ℤ) : ℤ) : ℚ) =
          (((p : ℤ) * r.1.num * (q.1.den : ℤ) : ℤ) : ℚ) := by
        push_cast
        rw [← hq, ← hr', hval]
        ring
      exact Int.cast_injective hrat
    have hdvd : (p : ℤ) ∣ q.1.num * (r.1.den : ℤ) := ⟨r.1.num * (q.1.den : ℤ), by rw [hmul]; ring⟩
    rcases p_dvd_mul_int p hp hdvd with h1 | h2
    · exact h1
    · exfalso
      exact r.2 (Int.ofNat_dvd.mp h2)
  · rintro ⟨k, hk⟩
    have hmem : (q.1 / (p : ℚ)) ∈ ZLoc p hp := by
      change ¬ p ∣ (q.1 / (p : ℚ)).den
      have hdiv : q.1 / (p : ℚ) = (k : ℚ) / (q.1.den : ℚ) := by
        have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have hq := q.1.mul_den_eq_num
        have hqden : (q.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.1.den_nz
        have hnum : (q.1.num : ℚ) = (p : ℚ) * (k : ℚ) := by exact_mod_cast hk
        rw [div_eq_div_iff hpq hqden, hq, hnum, mul_comm]
      rw [hdiv]
      intro hd
      set r : ℚ := (k : ℚ) / (q.1.den : ℚ)
      have hr : r.num * (q.1.den : ℤ) = k * (r.den : ℤ) := by
        have h1 : r * (r.den : ℚ) = (r.num : ℚ) := r.mul_den_eq_num
        have hqden : (q.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.1.den_nz
        have hrat : ((r.num * (q.1.den : ℤ) : ℤ) : ℚ) = ((k * (r.den : ℤ) : ℤ) : ℚ) := by
          push_cast
          rw [← h1]
          have : r * (q.1.den : ℚ) = (k : ℚ) := div_mul_cancel₀ _ hqden
          calc r * (r.den : ℚ) * (q.1.den : ℚ) = (r * (q.1.den : ℚ)) * (r.den : ℚ) := by ring
            _ = (k : ℚ) * (r.den : ℚ) := by rw [this]
        exact Int.cast_injective hrat
      have hdvd_mul : r.den ∣ r.num.natAbs * q.1.den := by
        have h1 : (r.den : ℤ) ∣ r.num * (q.1.den : ℤ) := ⟨k, by rw [hr, mul_comm]⟩
        have h2 := Int.ofNat_dvd_left.mp h1
        simpa [Int.natAbs_mul] using h2
      have hcop : Nat.Coprime r.den r.num.natAbs := r.reduced.symm
      exact q.2 (dvd_trans hd (hcop.dvd_of_dvd_mul_left hdvd_mul))
    refine ⟨⟨q.1 / (p : ℚ), hmem⟩, ?_⟩
    apply Subtype.ext
    change q.1 = (p : ℚ) * (q.1 / (p : ℚ))
    have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    rw [mul_div_cancel₀ _ hpq]

private lemma zloc_p_ideal_isPrime (p : ℕ) (hp : Nat.Prime p) :
    (Ideal.span ({(p : ZLoc p hp)} : Set (ZLoc p hp))).IsPrime := by
  rw [Ideal.isPrime_iff]
  constructor
  · intro htop
    have h1 : (1 : ZLoc p hp) ∈ Ideal.span ({(p : ZLoc p hp)} : Set (ZLoc p hp)) := by
      rw [htop]; trivial
    rw [p_dvd_num_of_mem_span] at h1
    have h2 : p ∣ 1 := Int.ofNat_dvd.mp (by simpa using h1)
    exact hp.not_dvd_one h2
  · intro a b hab
    rw [p_dvd_num_of_mem_span] at hab
    rw [p_dvd_num_of_mem_span, p_dvd_num_of_mem_span]
    have hmul : (a * b).1.num * ((a.1.den : ℤ) * (b.1.den : ℤ)) =
        a.1.num * b.1.num * ((a * b).1.den : ℤ) := by
      have ha := a.1.mul_den_eq_num
      have hb := b.1.mul_den_eq_num
      have hab' := (a.1 * b.1).mul_den_eq_num
      have hrat : (((a.1 * b.1).num * ((a.1.den : ℤ) * (b.1.den : ℤ)) : ℤ) : ℚ) =
          ((a.1.num * b.1.num * ((a.1 * b.1).den : ℤ) : ℤ) : ℚ) := by
        push_cast
        rw [← ha, ← hb, ← hab']
        ring
      exact Int.cast_injective hrat
    have hdvd : (p : ℤ) ∣ a.1.num * b.1.num * ((a * b).1.den : ℤ) := by
      rw [← hmul]
      exact dvd_mul_of_dvd_left hab _
    rcases p_dvd_mul_int p hp hdvd with h1 | h2
    · exact p_dvd_mul_int p hp h1
    · exfalso
      exact (a * b).2 (Int.ofNat_dvd.mp h2)

-- Projection hom `projK p hp k : BPStar p hp →+* MvPolynomial ℕ (ZLoc p hp ⧸ P_p)` for k ≥ 1
private noncomputable def projK (p : ℕ) (hp : Nat.Prime p) (k : ℕ) :
    BPStar p hp →+* MvPolynomial ℕ (ZLoc p hp ⧸ Ideal.span ({(p : ZLoc p hp)} : Set (ZLoc p hp))) :=
  MvPolynomial.eval₂Hom
    (MvPolynomial.C.comp (Ideal.Quotient.mk (Ideal.span ({(p : ZLoc p hp)} : Set (ZLoc p hp)))))
    (fun j => if j + 1 < k then 0 else MvPolynomial.X j)

private lemma ker_projK_eq_landweberIdeal (p : ℕ) (hp : Nat.Prime p) {k : ℕ} (hk : 1 ≤ k) :
    RingHom.ker (projK p hp k) = landweberIdeal p hp k := by
  let Pp : Ideal (ZLoc p hp) := Ideal.span ({(p : ZLoc p hp)} : Set (ZLoc p hp))
  apply le_antisymm
  · -- ker(projK) ≤ landweberIdeal k
    intro f hf
    rw [RingHom.mem_ker] at hf
    -- Write f = ∑ d ∈ f.support, monomial d (f.coeff d)
    rw [f.as_sum]
    refine Submodule.sum_mem _ fun d hd => ?_
    by_cases hvar : ∃ j : ℕ, j + 1 < k ∧ d j ≠ 0
    · obtain ⟨j, hjk, hdj⟩ := hvar
      -- X j divides monomial d (f.coeff d), and X j = vGen (j + 1) ∈ I_k
      have hv : MvPolynomial.X j ∈ landweberIdeal p hp k :=
        Ideal.subset_span ⟨j + 1, hjk, rfl⟩
      have hfac : MvPolynomial.monomial d (f.coeff d) =
          MvPolynomial.monomial (d - Finsupp.single j 1) (f.coeff d) * MvPolynomial.X j := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
        have hd_eq : d = d - Finsupp.single j 1 + Finsupp.single j 1 := by
          ext m
          rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hm : j = m
          · rw [if_pos hm]; subst hm; omega
          · rw [if_neg hm]; omega
        rw [← hd_eq]
      rw [hfac]
      exact Ideal.mul_mem_left _ _ hv
    · -- No variable < k - 1 appears in d, so coeff d (projK f) = mk (f.coeff d) = 0!
      have hcoeff : MvPolynomial.coeff d (projK p hp k f) = Ideal.Quotient.mk Pp (f.coeff d) := by
        rw [f.as_sum, map_sum, MvPolynomial.coeff_sum]
        rw [Finset.sum_eq_single d]
        · rw [projK, MvPolynomial.eval₂Hom_monomial]
          have hprod : (d.prod fun j e => (if j + 1 < k then (0 : MvPolynomial ℕ (ZLoc p hp ⧸ Pp)) else MvPolynomial.X j) ^ e) =
              MvPolynomial.monomial d 1 := by
            rw [Finsupp.prod]
            have h1 : ∀ j ∈ d.support,
                (if j + 1 < k then (0 : MvPolynomial ℕ (ZLoc p hp ⧸ Pp)) else MvPolynomial.X j) ^ d j =
                (MvPolynomial.X j) ^ d j := by
              intro j hj
              have hne : d j ≠ 0 := Finsupp.mem_support_iff.mp hj
              have hge : ¬ (j + 1 < k) := fun hlt => hvar ⟨j, hlt, hne⟩
              simp [hge]
            rw [Finset.prod_congr rfl h1]
            rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
          rw [hprod]
          simp [MvPolynomial.C_mul_monomial, Pp]
        · intro d' hd' hne
          rw [projK, MvPolynomial.eval₂Hom_monomial]
          by_cases hvar' : ∃ j : ℕ, j + 1 < k ∧ d' j ≠ 0
          · obtain ⟨j, hjk, hdj'⟩ := hvar'
            have hzero : (d'.prod fun i e => (if i + 1 < k then (0 : MvPolynomial ℕ (ZLoc p hp ⧸ Pp)) else MvPolynomial.X i) ^ e) = 0 := by
              rw [Finsupp.prod]
              refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hdj') ?_
              simp [hjk, zero_pow hdj']
            rw [hzero, mul_zero, MvPolynomial.coeff_zero]
          · have hprod : (d'.prod fun j e => (if j + 1 < k then (0 : MvPolynomial ℕ (ZLoc p hp ⧸ Pp)) else MvPolynomial.X j) ^ e) =
                MvPolynomial.monomial d' 1 := by
              rw [Finsupp.prod]
              have h1 : ∀ j ∈ d'.support,
                  (if j + 1 < k then (0 : MvPolynomial ℕ (ZLoc p hp ⧸ Pp)) else MvPolynomial.X j) ^ d' j =
                  (MvPolynomial.X j) ^ d' j := by
                intro j hj
                have hne' : d' j ≠ 0 := Finsupp.mem_support_iff.mp hj
                have hge : ¬ (j + 1 < k) := fun hlt => hvar' ⟨j, hlt, hne'⟩
                simp [hge]
              rw [Finset.prod_congr rfl h1]
              rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
            rw [hprod]
            simp [MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial, hne]
        · intro hnd; exact False.elim (hnd hd)
      rw [hf, MvPolynomial.coeff_zero] at hcoeff
      have hmem : f.coeff d ∈ Pp := Ideal.Quotient.eq_zero_iff_mem.mp hcoeff.symm
      rw [Ideal.mem_span_singleton] at hmem
      rcases hmem with ⟨c, hc⟩
      have hfac : MvPolynomial.monomial d (f.coeff d) =
          MvPolynomial.monomial d c * (p : BPStar p hp) := by
        rw [hc, show (p : BPStar p hp) = MvPolynomial.monomial 0 (p : ZLoc p hp) from by
          rw [MvPolynomial.monomial_zero', map_natCast],
          MvPolynomial.monomial_mul, add_zero, mul_comm]
      rw [hfac]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, hk, rfl⟩)
  · -- landweberIdeal k ≤ ker(projK)
    rw [landweberIdeal, Ideal.span_le]
    rintro _ ⟨j, hj, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    cases j with
    | zero =>
      simp only [vGen, map_natCast]
      have hp0 : (p : ZLoc p hp ⧸ Pp) = 0 := by
        change Ideal.Quotient.mk Pp (p : ZLoc p hp) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span rfl
      rw [show (p : MvPolynomial ℕ (ZLoc p hp ⧸ Pp)) = MvPolynomial.C (p : ZLoc p hp ⧸ Pp) from rfl,
        hp0, map_zero]
    | succ m =>
      have hmk : m + 1 < k := hj
      simp [vGen, projK, hmk]

private lemma landweberIdeal_isPrime (p : ℕ) (hp : Nat.Prime p) (k : ℕ) :
    (landweberIdeal p hp k).IsPrime := by
  cases k with
  | zero =>
    have h0 : landweberIdeal p hp 0 = ⊥ := by
      simp [landweberIdeal]
    rw [h0]
    exact Ideal.isPrime_bot
  | succ m =>
    rw [← ker_projK_eq_landweberIdeal p hp (Nat.succ_pos m)]
    have : (Ideal.span ({(p : ZLoc p hp)} : Set (ZLoc p hp))).IsPrime := zloc_p_ideal_isPrime p hp
    exact RingHom.ker_isPrime (projK p hp (m + 1))

private lemma vGen_not_mem_landweberIdeal (p : ℕ) (hp : Nat.Prime p) (k : ℕ) :
    vGen p hp k ∉ landweberIdeal p hp k := by
  cases k with
  | zero =>
    have h0 : landweberIdeal p hp 0 = ⊥ := by simp [landweberIdeal]
    rw [h0, Ideal.mem_bot]
    exact p_ne_zero_bpstar p hp
  | succ m =>
    rw [← ker_projK_eq_landweberIdeal p hp (Nat.succ_pos m), RingHom.mem_ker]
    have : (Ideal.span ({(p : ZLoc p hp)} : Set (ZLoc p hp))).IsPrime := zloc_p_ideal_isPrime p hp
    have hne : (MvPolynomial.X m : MvPolynomial ℕ (ZLoc p hp ⧸ Ideal.span ({(p : ZLoc p hp)} : Set (ZLoc p hp)))) ≠ 0 :=
      MvPolynomial.X_ne_zero m
    simp [vGen, projK, hne]

private lemma landweberIdeal_strictMono (p : ℕ) (hp : Nat.Prime p) (k : ℕ) :
    landweberIdeal p hp k < landweberIdeal p hp (k + 1) := by
  refine lt_of_le_of_ne (Ideal.span_mono (Set.image_mono (fun x hx => Nat.lt_succ_of_lt hx))) ?_
  intro heq
  have hmem : vGen p hp k ∈ landweberIdeal p hp (k + 1) :=
    Ideal.subset_span ⟨k, Nat.lt_succ_self k, rfl⟩
  rw [← heq] at hmem
  exact vGen_not_mem_landweberIdeal p hp k hmem

private lemma landweberIdeal_invariant (p : ℕ) (hp : Nat.Prime p) (k : ℕ)
    (ηR : BPStar p hp →+* BPBP p hp) (hη : IsLandweberRightUnit p hp ηR) :
    IsInvariantIdeal p hp ηR (landweberIdeal p hp k) := by
  have hle : landweberIdeal p hp k ≤ Ideal.comap ηR (Ideal.map (etaL p hp) (landweberIdeal p hp k)) := by
    rw [landweberIdeal, Ideal.span_le]
    rintro _ ⟨j, hj, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap]
    have hdiff := hη j
    have hjk : j < k := hj
    have hsub : Ideal.map (etaL p hp) (landweberIdeal p hp j) ≤
        Ideal.map (etaL p hp) (landweberIdeal p hp k) :=
      Ideal.map_mono (Ideal.span_mono (Set.image_mono (fun x hx => lt_trans hx hjk)))
    have h1 : etaL p hp (vGen p hp j) ∈ Ideal.map (etaL p hp) (landweberIdeal p hp k) :=
      Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨j, hj, rfl⟩)
    have h2 : ηR (vGen p hp j) - etaL p hp (vGen p hp j) ∈
        Ideal.map (etaL p hp) (landweberIdeal p hp k) := hsub hdiff
    have hadd := Ideal.add_mem _ h2 h1
    rw [sub_add_cancel] at hadd
    exact hadd
  exact fun x hx => hle hx

-- ============================================================================
-- Section 2: Nontrivial Landweber right unit η_R
-- ============================================================================

private lemma part2_etaR (p : ℕ) (hp : Nat.Prime p) :
    ∃ ηR : BPStar p hp →+* BPBP p hp,
      IsLandweberRightUnit p hp ηR ∧
      ηR (vGen p hp 1) = etaL p hp (vGen p hp 1) + etaL p hp (vGen p hp 0) * MvPolynomial.X 0 := by
  let ηR : BPStar p hp →+* BPBP p hp :=
    MvPolynomial.eval₂Hom ((etaL p hp).comp MvPolynomial.C)
      (fun j => if j = 0 then etaL p hp (vGen p hp 1) + etaL p hp (vGen p hp 0) * MvPolynomial.X 0
                else etaL p hp (vGen p hp (j + 1)))
  refine ⟨ηR, ?_, by simp [ηR, vGen]⟩
  intro k
  cases k with
  | zero =>
    simp [ηR, vGen]
  | succ m =>
    cases m with
    | zero =>
      have hsub : ηR (vGen p hp 1) - etaL p hp (vGen p hp 1) =
          etaL p hp (vGen p hp 0) * MvPolynomial.X 0 := by
        simp [ηR, vGen]; ring
      rw [hsub]
      have h0mem : vGen p hp 0 ∈ landweberIdeal p hp 1 :=
        Ideal.subset_span ⟨0, Nat.zero_lt_one, rfl⟩
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ h0mem)
    | succ r =>
      simp [ηR, vGen]

-- ============================================================================
-- Section 3: Canonical strictly increasing Landweber filtration on I_{n+1}
-- ============================================================================

private noncomputable def ideal_step_quot_equiv {R : Type*} [CommRing R]
    (I J K : Ideal R) (v : R) (hvK : v ∈ K) (hvJ : v ∈ J)
    (hIprime : I.IsPrime) (hvI : v ∉ I) (hJ : J = I ⊔ Ideal.span ({v} : Set R)) :
    SubmoduleQuot (Submodule.comap K.subtype I) (Submodule.comap K.subtype J) ≃ₗ[R] (R ⧸ I) := by
  let ψ : R →ₗ[R] ↥(Submodule.comap K.subtype J) :=
    { toFun := fun r => ⟨r • ⟨v, hvK⟩, Submodule.smul_mem _ r hvJ⟩
      map_add' := fun r s => by apply Subtype.ext; apply Subtype.ext; exact add_mul r s v
      map_smul' := fun r s => by apply Subtype.ext; apply Subtype.ext; exact mul_assoc r s v }
  let φ : R →ₗ[R] SubmoduleQuot (Submodule.comap K.subtype I) (Submodule.comap K.subtype J) :=
    (Submodule.mkQ ((Submodule.comap K.subtype I).comap (Submodule.comap K.subtype J).subtype)).comp ψ
  have hsurj : Function.Surjective φ := by
    rintro ⟨⟨⟨x, hxK⟩, hxJ⟩⟩
    have hxJ' : x ∈ I ⊔ Ideal.span ({v} : Set R) := hJ ▸ hxJ
    rw [Submodule.mem_sup] at hxJ'
    rcases hxJ' with ⟨a, ha, b, hb, hab⟩
    rw [Ideal.mem_span_singleton] at hb
    rcases hb with ⟨r, rfl⟩
    refine ⟨r, ?_⟩
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq]
    change r * v - x ∈ I
    have heq : r * v - x = -a := by rw [← hab]; ring
    rw [heq]
    exact Submodule.neg_mem _ ha
  have hker : ∀ r : R, φ r = 0 ↔ r ∈ I := by
    intro r
    change Submodule.Quotient.mk _ = 0 ↔ r ∈ I
    rw [Submodule.Quotient.mk_eq_zero]
    change r * v ∈ I ↔ r ∈ I
    exact ⟨fun h => (hIprime.mem_or_mem h).resolve_right hvI, fun h => Ideal.mul_mem_right _ _ h⟩
  let f : (R ⧸ I) →ₗ[R] SubmoduleQuot (Submodule.comap K.subtype I) (Submodule.comap K.subtype J) :=
    Submodule.liftQ I φ (fun r hr => (hker r).mpr hr)
  have hf_bij : Function.Bijective f := by
    constructor
    · intro x y hxy
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective I x
      obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective I y
      rw [Submodule.Quotient.eq]
      have h0 : φ (r - s) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact hxy
      exact (hker (r - s)).mp h0
    · intro z
      obtain ⟨r, rfl⟩ := hsurj z
      exact ⟨Submodule.Quotient.mk r, rfl⟩
  exact (LinearEquiv.ofBijective f hf_bij).symm

private lemma part3_filtration (p : ℕ) (hp : Nat.Prime p) (n : ℕ) (_hn : 1 ≤ n) :
    ∃ fil : LandweberFiltration p hp (landweberIdeal p hp (n + 1)) (n + 1),
      fil.IsStrictlyIncreasing ∧
      ∀ i : Fin (n + 1), fil.height i = i.val ∧
        ∀ x : landweberIdeal p hp (n + 1),
          x ∈ fil.F i.castSucc ↔ x.1 ∈ landweberIdeal p hp i.val := by
  let I := landweberIdeal p hp
  have hmono_I : ∀ a b, a ≤ b → I a ≤ I b := fun a b hab =>
    Ideal.span_mono (Set.image_mono (fun x hx => lt_of_lt_of_le hx hab))
  let fil : LandweberFiltration p hp (landweberIdeal p hp (n + 1)) (n + 1) := {
    F := fun i => Submodule.comap (landweberIdeal p hp (n + 1)).subtype (I i.val)
    bot_eq := by
      have h0 : I 0 = ⊥ := by simp [I, landweberIdeal]
      ext ⟨x, hx⟩
      change x ∈ I 0 ↔ (⟨x, hx⟩ : landweberIdeal p hp (n + 1)) = 0
      rw [h0, Submodule.mem_bot]
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    top_eq := by
      ext ⟨x, hx⟩
      simp [I]
    mono := fun i j hij x hx => hmono_I i.val j.val hij hx
    height := fun i => i.val
    quotEquiv := fun i => by
      have hvK : vGen p hp i.val ∈ I (n + 1) := Ideal.subset_span ⟨i.val, i.isLt, rfl⟩
      have hvJ : vGen p hp i.val ∈ I (i.val + 1) := Ideal.subset_span ⟨i.val, Nat.lt_succ_self i.val, rfl⟩
      have hdecomp : I (i.val + 1) = I i.val ⊔ Ideal.span ({vGen p hp i.val} : Set (BPStar p hp)) := by
        dsimp only [I, landweberIdeal]
        rw [← Ideal.span_union]
        congr 1
        ext y
        simp only [Set.mem_image, Set.mem_Iio, Set.mem_union, Set.mem_singleton_iff]
        constructor
        · rintro ⟨j, hj, rfl⟩
          by_cases hjeq : j = i.val
          · subst hjeq; exact Or.inr rfl
          · exact Or.inl ⟨j, by omega, rfl⟩
        · rintro (⟨j, hj, rfl⟩ | rfl)
          · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
          · exact ⟨i.val, Nat.lt_succ_self _, rfl⟩
      exact ideal_step_quot_equiv (I i.val) (I (i.val + 1)) (I (n + 1)) (vGen p hp i.val)
        hvK hvJ (landweberIdeal_isPrime p hp i.val) (vGen_not_mem_landweberIdeal p hp i.val) hdecomp
  }
  exact ⟨fil, fun i j hij => hij, fun i => ⟨rfl, fun _ => Iff.rfl⟩⟩

-- ============================================================================
-- Section 4: General obstruction & length-2 splitting
-- ============================================================================

private lemma split_short_exact_free1 {R : Type*} [CommRing R]
    {M : Type*} [AddCommGroup M] [Module R M]
    (N₁ N₂ : Submodule R M) (hle : N₁ ≤ N₂)
    (e : SubmoduleQuot N₁ N₂ ≃ₗ[R] R) :
    Nonempty (↥N₂ ≃ₗ[R] (↥N₁ × R)) := by
  let q : ↥N₂ →ₗ[R] R :=
    e.toLinearMap.comp (Submodule.mkQ (N₁.comap N₂.subtype))
  have hker : ∀ x : ↥N₂, q x = 0 ↔ x.1 ∈ N₁ := by
    intro x
    change e (Submodule.Quotient.mk x) = 0 ↔ x.1 ∈ N₁
    rw [e.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero]
    rfl
  obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective (p := N₁.comap N₂.subtype) (e.symm 1)
  have hqu : q u = 1 := by
    change e (Submodule.Quotient.mk u) = 1
    rw [hu, e.apply_symm_apply]
  refine ⟨{
    toFun := fun x =>
      (⟨x.1 - (q x) • u.1, (hker (x - (q x) • u)).mp (by
        rw [map_sub, map_smul, hqu, smul_eq_mul, mul_one, sub_self])⟩, q x)
    invFun := fun p => ⟨p.1.1, hle p.1.2⟩ + p.2 • u
    left_inv := fun x => by apply Subtype.ext; change (x.1 - (q x) • u.1) + (q x) • u.1 = x.1; abel
    right_inv := fun ⟨⟨y, hy⟩, r⟩ => by
      have hqy : q ⟨y, hle hy⟩ = 0 := (hker ⟨y, hle hy⟩).mpr hy
      have hqyr : q (⟨y, hle hy⟩ + r • u) = r := by
        rw [map_add, map_smul, hqy, hqu, zero_add, smul_eq_mul, mul_one]
      apply Prod.ext
      · apply Subtype.ext; change (y + r • u.1) - q (⟨y, hle hy⟩ + r • u) • u.1 = y
        rw [hqyr]; abel
      · exact hqyr
    map_add' := fun x y => by
      apply Prod.ext
      · apply Subtype.ext
        change (x.1 + y.1) - q (x + y) • u.1 = (x.1 - q x • u.1) + (y.1 - q y • u.1)
        rw [map_add, add_smul]; abel
      · exact map_add q x y
    map_smul' := fun r x => by
      apply Prod.ext
      · apply Subtype.ext
        change r • x.1 - q (r • x) • u.1 = r • (x.1 - q x • u.1)
        rw [map_smul, smul_eq_mul, mul_smul, smul_sub]
      · exact map_smul q r x
  }⟩

private noncomputable def quot_bot_equiv (p : ℕ) (hp : Nat.Prime p) :
    (BPStar p hp ⧸ landweberIdeal p hp 0) ≃ₗ[BPStar p hp] BPStar p hp := by
  have h0 : landweberIdeal p hp 0 = ⊥ := by simp [landweberIdeal]
  exact (Submodule.quotEquivOfEq _ _ h0).trans (Submodule.quotEquivOfEqBot ⊥ rfl)

private lemma not_torsionFree_of_quot_equiv {R : Type*} [CommRing R]
    {M : Type*} [AddCommGroup M] [Module R M]
    (r : R) (I : Ideal R) (hr : r ∈ I) (h1 : (1 : R) ∉ I)
    (N : Submodule R M) (e : ↥N ≃ₗ[R] (R ⧸ I)) :
    ¬ (∀ x : M, r • x = 0 → x = 0) := by
  intro htf
  let q1 : R ⧸ I := Submodule.Quotient.mk 1
  have hq1_ne : q1 ≠ 0 := fun h0 => h1 ((Submodule.Quotient.mk_eq_zero _).mp h0)
  have hq1_tor : r • q1 = 0 := by
    change Submodule.Quotient.mk (r * 1) = 0
    rw [mul_one, Submodule.Quotient.mk_eq_zero]
    exact hr
  let x : ↥N := e.symm q1
  have hx_ne : x.1 ≠ 0 := by
    intro h0
    have hx0 : x = 0 := Subtype.ext h0
    have : q1 = 0 := by
      have := congrArg e hx0
      simpa [x] using this
    exact hq1_ne this
  have hrx : r • x = 0 := by
    apply e.injective
    rw [map_smul, map_zero]
    change r • e (e.symm q1) = 0
    rw [e.apply_symm_apply, hq1_tor]
  exact hx_ne (htf x.1 (congrArg Subtype.val hrx))

private lemma not_pTorsionFree_of_height_pos (p : ℕ) (hp : Nat.Prime p)
    {M : Type*} [AddCommGroup M] [Module (BPStar p hp) M]
    {m : ℕ} (hm : 0 < m) (fil : LandweberFiltration p hp M m)
    (hpos : 1 ≤ fil.height ⟨0, hm⟩) : ¬ IsPTorsionFree p hp M := by
  let i0 : Fin m := ⟨0, hm⟩
  have h1 : (1 : BPStar p hp) ∉ landweberIdeal p hp (fil.height i0) := fun h =>
    (landweberIdeal_isPrime p hp (fil.height i0)).ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)
  have hr : (p : BPStar p hp) ∈ landweberIdeal p hp (fil.height i0) :=
    Ideal.subset_span ⟨0, hpos, rfl⟩
  have hbot : (fil.F i0.castSucc).comap (fil.F i0.succ).subtype = ⊥ := by
    ext ⟨x, hx⟩
    simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_bot]
    have hF0 : fil.F i0.castSucc = ⊥ := fil.bot_eq
    rw [hF0, Submodule.mem_bot]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  let e : ↥(fil.F i0.succ) ≃ₗ[BPStar p hp] (BPStar p hp ⧸ landweberIdeal p hp (fil.height i0)) :=
    (Submodule.quotEquivOfEqBot _ hbot).symm.trans (fil.quotEquiv i0)
  exact not_torsionFree_of_quot_equiv (p : BPStar p hp) (landweberIdeal p hp (fil.height i0))
    hr h1 (fil.F i0.succ) e

private lemma part4_obstruction (p : ℕ) (hp : Nat.Prime p)
    (M : Type) [AddCommGroup M] [Module (BPStar p hp) M]
    (htf : IsPTorsionFree p hp M) (m : ℕ) (fil : LandweberFiltration p hp M m)
    (hrev : fil.IsReverseOrdered) :
    (∀ i : Fin m, fil.height i = 0) ∧
    Nonempty (M ≃ₗ[BPStar p hp] (Fin m → BPStar p hp)) := by
  have hall0 : ∀ i : Fin m, fil.height i = 0 := by
    intro i
    have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have h0 : fil.height ⟨0, hm⟩ = 0 := by
      by_contra hne
      exact not_pTorsionFree_of_height_pos p hp hm fil (by omega) htf
    have hle := hrev ⟨0, hm⟩ i (Nat.zero_le _)
    omega
  refine ⟨hall0, ?_⟩
  -- Prove by induction on k ≤ m that F ⟨k, _⟩ ≃ₗ (Fin k → BPStar p hp)
  have hind : ∀ (k : ℕ) (hk : k ≤ m),
      Nonempty (↥(fil.F ⟨k, Nat.lt_succ_of_le hk⟩) ≃ₗ[BPStar p hp] (Fin k → BPStar p hp)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨{
        toFun := fun _ => Fin.elim0
        invFun := fun _ => 0
        left_inv := fun ⟨x, hx⟩ => by
          ext
          have : x ∈ fil.F 0 := hx
          rw [fil.bot_eq, Submodule.mem_bot] at this
          exact this.symm
        right_inv := fun f => funext fun i => Fin.elim0 i
        map_add' := fun _ _ => funext fun i => Fin.elim0 i
        map_smul' := fun _ _ => funext fun i => Fin.elim0 i
      }⟩
    | succ k ih =>
      intro hk
      obtain ⟨ek⟩ := ih (Nat.le_of_succ_le hk)
      let i : Fin m := ⟨k, hk⟩
      have hle : fil.F i.castSucc ≤ fil.F i.succ := fil.mono (Nat.le_succ k)
      have hq : SubmoduleQuot (fil.F i.castSucc) (fil.F i.succ) ≃ₗ[BPStar p hp] BPStar p hp :=
        (fil.quotEquiv i).trans
          ((Submodule.quotEquivOfEq _ _ (congrArg (landweberIdeal p hp) (hall0 i))).trans
            (quot_bot_equiv p hp))
      obtain ⟨esplit⟩ := split_short_exact_free1 (fil.F i.castSucc) (fil.F i.succ) hle hq
      let efin : ((Fin k → BPStar p hp) × BPStar p hp) ≃ₗ[BPStar p hp] (Fin (k + 1) → BPStar p hp) := {
        toFun := fun ⟨f, r⟩ j => if hj : j.val < k then f ⟨j.val, hj⟩ else r
        invFun := fun g => (fun j => g j.castSucc, g (Fin.last k))
        left_inv := fun ⟨f, r⟩ => by
          apply Prod.ext
          · funext j; simp [j.isLt]
          · simp
        right_inv := fun g => by
          funext j
          by_cases hj : j.val < k
          · simp [hj]
          · have hlast : j = Fin.last k := Fin.ext (by simp; omega)
            subst hlast; simp
        map_add' := fun ⟨f1, r1⟩ ⟨f2, r2⟩ => by
          funext j; by_cases hj : j.val < k <;> simp [hj]
        map_smul' := fun c ⟨f, r⟩ => by
          funext j; by_cases hj : j.val < k <;> simp [hj]
      }
      exact ⟨esplit.trans ((ek.prodCongr (LinearEquiv.refl _ _)).trans efin)⟩
  obtain ⟨em⟩ := hind m (le_refl m)
  have htop : (⊤ : Submodule (BPStar p hp) M) ≃ₗ[BPStar p hp] M := Submodule.topEquiv
  have hFm : fil.F ⟨m, Nat.lt_succ_self m⟩ = ⊤ := fil.top_eq
  exact ⟨(htop.symm.trans (LinearEquiv.ofEq ⊤ _ hFm.symm)).trans em⟩

-- ============================================================================
-- Section 5: Definitive negative answer for I_{n+1} (n ≥ 1)
-- ============================================================================

private lemma part5_negative (p : ℕ) (hp : Nat.Prime p) (n : ℕ) (hn : 1 ≤ n) :
    IsPTorsionFree p hp (landweberIdeal p hp (n + 1)) ∧
    (∀ m : ℕ, IsEmpty (landweberIdeal p hp (n + 1) ≃ₗ[BPStar p hp] (Fin m → BPStar p hp))) ∧
    (∀ (m : ℕ) (fil : LandweberFiltration p hp (landweberIdeal p hp (n + 1)) m),
      ¬ fil.IsReverseOrdered) := by
  have htf : IsPTorsionFree p hp (landweberIdeal p hp (n + 1)) := by
    intro ⟨x, hx⟩ hpx
    apply Subtype.ext
    have hmul : (p : BPStar p hp) * x = 0 := congrArg Subtype.val hpx
    exact (mul_eq_zero.mp hmul).resolve_left (p_ne_zero_bpstar p hp)
  have hnotfree : ∀ m : ℕ, IsEmpty (landweberIdeal p hp (n + 1) ≃ₗ[BPStar p hp] (Fin m → BPStar p hp)) := by
    intro m
    refine ⟨fun e => ?_⟩
    have hp_mem : (p : BPStar p hp) ∈ landweberIdeal p hp (n + 1) :=
      Ideal.subset_span ⟨0, Nat.succ_pos n, rfl⟩
    have hv1_mem : MvPolynomial.X 0 ∈ landweberIdeal p hp (n + 1) :=
      Ideal.subset_span ⟨1, Nat.succ_lt_succ hn, rfl⟩
    cases m with
    | zero =>
      have h0 : (⟨(p : BPStar p hp), hp_mem⟩ : landweberIdeal p hp (n + 1)) = 0 := by
        apply e.injective
        funext i; exact Fin.elim0 i
      have hp0 : (p : BPStar p hp) = 0 := congrArg Subtype.val h0
      exact p_ne_zero_bpstar p hp hp0
    | succ m' =>
      cases m' with
      | zero =>
        -- Rank 1: I_{n+1} is principal, generated by g = e.symm (fun _ => 1)
        let g : landweberIdeal p hp (n + 1) := e.symm (fun _ => 1)
        have hgen : ∀ x : landweberIdeal p hp (n + 1), ∃ r : BPStar p hp, x.1 = r * g.1 := by
          intro x
          refine ⟨e x 0, ?_⟩
          have hx : e x = (e x 0) • (fun _ : Fin 1 => (1 : BPStar p hp)) := by
            funext i; fin_cases i; simp
          have := congrArg e.symm hx
          rw [e.symm_apply_apply, map_smul] at this
          exact congrArg Subtype.val this
        obtain ⟨a, ha⟩ := hgen ⟨(p : BPStar p hp), hp_mem⟩
        obtain ⟨b, hb⟩ := hgen ⟨MvPolynomial.X 0, hv1_mem⟩
        dsimp only at ha hb
        have : (Ideal.span ({(p : ZLoc p hp)} : Set (ZLoc p hp))).IsPrime := zloc_p_ideal_isPrime p hp
        have hg_ne0 : projK p hp 1 g.1 ≠ 0 := by
          intro hg0
          have hX0 : projK p hp 1 (MvPolynomial.X 0) = 0 := by
            rw [hb, map_mul, hg0, mul_zero]
          simp [projK] at hX0
        -- Now evaluate X j ↦ 0 (eval 0 : BPStar →+* ZLoc):
        -- Actually, totalDegree (a * g) = totalDegree p = 0, so g is constant!
        -- Wait: we don't even need totalDegree! Just evaluate `MvPolynomial.eval 0` on `X 0 = b * g`?
        -- No, `MvPolynomial.eval` with `X j ↦ 0` gives `0 = eval 0 b * eval 0 g` and `p = eval 0 a * eval 0 g`.
        -- Wait: if `eval 0 g ≠ 0`, then `eval 0 b = 0`. That doesn't contradict `X 0 = b * g` if `g = 1`!
        -- Why can't `g = 1`? Because `g ∈ I_{n+1}`, so `1 ∉ I_{n+1}`!
        -- And why must `g` be constant? Because `a * g = p` in `MvPolynomial ℕ (ZLoc p hp)`!
        -- Prove: if `a * g = C c` with `c ≠ 0` in `MvPolynomial ℕ (ZLoc p hp)`, then `g = C (g.coeff 0)`!
        -- Wait: we can prove that by `projK`? No, just `MvPolynomial.eval₂Hom` into `Polynomial (ZLoc p hp)` or `coeff`!
        -- Even simpler: in `BPStar`, if `g` had a nonzero coeff at some `d ≠ 0`, pick `j` with `d j ≠ 0`.
        -- Consider `g` as a polynomial in `X j`? Or just `MvPolynomial.degreeOf`?
        -- Let's check: `MvPolynomial.totalDegree` is in `MvPolynomial.Basic`? No, we have `Finsupp`!
        -- Actually: `p = a * g` ⇒ `projK 1 a * projK 1 g = projK 1 p = 0`.
        -- Since `projK 1 g ≠ 0` and codomain is a domain, `projK 1 a = 0`, so `a ∈ I_1 = (p)`!
        -- Write `a = p * a'`. Then `p = p * a' * g`, so `1 = a' * g` (since `BPStar` is a domain and `p ≠ 0`)!
        -- Therefore `1 = a' * g ∈ I_{n+1}` (since `g ∈ I_{n+1}`), contradicting `(I_{n+1}).IsPrime`!!
        have hp_ker : projK p hp 1 (p : BPStar p hp) = 0 := by
          have : (p : BPStar p hp) ∈ RingHom.ker (projK p hp 1) := by
            rw [ker_projK_eq_landweberIdeal p hp (le_refl 1)]
            exact Ideal.subset_span ⟨0, Nat.zero_lt_one, rfl⟩
          exact this
        have ha_ker : projK p hp 1 a = 0 := by
          have hmul : projK p hp 1 a * projK p hp 1 g.1 = 0 := by
            rw [← map_mul, ← ha, hp_ker]
          exact (mul_eq_zero.mp hmul).resolve_right hg_ne0
        have ha_mem : a ∈ landweberIdeal p hp 1 := by
          rw [← ker_projK_eq_landweberIdeal p hp (le_refl 1), RingHom.mem_ker]
          exact ha_ker
        have hI1 : landweberIdeal p hp 1 = Ideal.span ({(p : BPStar p hp)} : Set (BPStar p hp)) := by
          unfold landweberIdeal
          congr 1
          ext y
          simp only [Set.mem_image, Set.mem_Iio, Set.mem_singleton_iff]
          exact ⟨fun ⟨j, hj, hy⟩ => by have hj0 : j = 0 := (by omega); rw [← hy, hj0]; rfl,
                 fun hy => ⟨0, Nat.zero_lt_one, hy.symm⟩⟩
        rw [hI1, Ideal.mem_span_singleton] at ha_mem
        rcases ha_mem with ⟨a', rfl⟩
        have h1 : (p : BPStar p hp) * (a' * g.1) = (p : BPStar p hp) * 1 := by
          rw [mul_one, ← mul_assoc, ← ha]
        have hunit : a' * g.1 = 1 := mul_left_cancel₀ (p_ne_zero_bpstar p hp) h1
        have h1_mem : (1 : BPStar p hp) ∈ landweberIdeal p hp (n + 1) := by
          rw [← hunit]; exact Ideal.mul_mem_left _ a' g.2
        exact (landweberIdeal_isPrime p hp (n + 1)).ne_top (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)
      | succ k =>
        -- Rank m = k + 2 ≥ 2: any two elements x, y of an ideal satisfy x.1 • y = y.1 • x
        let i0 : Fin (k + 2) := ⟨0, Nat.zero_lt_succ _⟩
        let i1 : Fin (k + 2) := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩
        let f0 : Fin (k + 2) → BPStar p hp := fun i => if i = i0 then 1 else 0
        let f1 : Fin (k + 2) → BPStar p hp := fun i => if i = i1 then 1 else 0
        let x := e.symm f0
        let y := e.symm f1
        have hrel : x.1 • y = y.1 • x := by
          apply Subtype.ext; exact mul_comm x.1 y.1
        have hrel' := congrArg e hrel
        rw [map_smul, map_smul, e.apply_symm_apply, e.apply_symm_apply] at hrel'
        have hx0 : x.1 = 0 := by
          have := congrFun hrel' i1
          have hne : i1 ≠ i0 := by
            intro h; have hv := congrArg Fin.val h; simp [i0, i1] at hv
          simpa [f0, f1, hne] using this
        have hx_eq0 : x = 0 := Subtype.ext hx0
        have hf0_eq0 : f0 = 0 := by
          have := congrArg e hx_eq0
          simpa [x] using this
        have : (1 : BPStar p hp) = 0 := by simpa [f0] using congrFun hf0_eq0 i0
        exact one_ne_zero this
  refine ⟨htf, hnotfree, fun m fil hrev => ?_⟩
  obtain ⟨_, ⟨e⟩⟩ := part4_obstruction p hp (landweberIdeal p hp (n + 1)) htf m fil hrev
  exact (hnotfree m).false e

-- ============================================================================
-- Section 6: Length-2 splitting criterion
-- ============================================================================

private lemma part6_splitting (p : ℕ) (hp : Nat.Prime p)
    (M : Type) [AddCommGroup M] [Module (BPStar p hp) M]
    (fil : LandweberFiltration p hp M 2)
    (h0 : fil.height 0 = 1) (h1 : fil.height 1 = 0) :
    Nonempty (M ≃ₗ[BPStar p hp] ((BPStar p hp ⧸ landweberIdeal p hp 1) × BPStar p hp)) ∧
    ¬ IsPTorsionFree p hp M := by
  have hntf : ¬ IsPTorsionFree p hp M :=
    not_pTorsionFree_of_height_pos p hp (by decide) fil (by change 1 ≤ fil.height 0; rw [h0])
  refine ⟨?_, hntf⟩
  have hle : fil.F (1 : Fin 2).castSucc ≤ fil.F (1 : Fin 2).succ := fil.mono (by decide)
  have hq1 : SubmoduleQuot (fil.F (1 : Fin 2).castSucc) (fil.F (1 : Fin 2).succ) ≃ₗ[BPStar p hp]
      BPStar p hp :=
    (fil.quotEquiv 1).trans
      ((Submodule.quotEquivOfEq _ _ (congrArg (landweberIdeal p hp) h1)).trans
        (quot_bot_equiv p hp))
  obtain ⟨esplit⟩ := split_short_exact_free1 _ _ hle hq1
  have hF2 : fil.F (1 : Fin 2).succ = ⊤ := fil.top_eq
  have hF0 : fil.F (0 : Fin 2).castSucc = ⊥ := fil.bot_eq
  have hF1_eq : fil.F (0 : Fin 2).succ = fil.F (1 : Fin 2).castSucc := rfl
  have hF1_quot : ↥(fil.F (0 : Fin 2).succ) ≃ₗ[BPStar p hp]
      SubmoduleQuot (fil.F (0 : Fin 2).castSucc) (fil.F (0 : Fin 2).succ) := by
    have hbot : (fil.F (0 : Fin 2).castSucc).comap (fil.F (0 : Fin 2).succ).subtype = ⊥ := by
      ext ⟨x, hx⟩
      simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_bot]
      rw [hF0, Submodule.mem_bot]
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    exact (Submodule.quotEquivOfEqBot _ hbot).symm
  have hF1_iso : ↥(fil.F (1 : Fin 2).castSucc) ≃ₗ[BPStar p hp]
      (BPStar p hp ⧸ landweberIdeal p hp 1) :=
    (LinearEquiv.ofEq _ _ hF1_eq.symm).trans
      (hF1_quot.trans
        ((fil.quotEquiv 0).trans
          (Submodule.quotEquivOfEq _ _ (congrArg (landweberIdeal p hp) h0))))
  have hM_F2 : M ≃ₗ[BPStar p hp] ↥(fil.F (1 : Fin 2).succ) :=
    Submodule.topEquiv.symm.trans (LinearEquiv.ofEq ⊤ _ hF2.symm)
  exact ⟨hM_F2.trans (esplit.trans (hF1_iso.prodCongr (LinearEquiv.refl _ _)))⟩

-- ============================================================================
-- Main Theorem
-- ============================================================================

theorem OMA.solution : type_of% @OMA.S_mo_495169.main := by
  intro p hp
  refine ⟨?_, part2_etaR p hp, part3_filtration p hp, part4_obstruction p hp,
          part5_negative p hp, part6_splitting p hp⟩
  intro k
  exact ⟨landweberIdeal_isPrime p hp k,
         landweberIdeal_strictMono p hp k,
         landweberIdeal_invariant p hp k⟩
