import OMAStatements.S_mo_123254

open OMA.S_mo_123254

namespace OMA.P_mo_123254

open scoped PowerSeries

abbrev O2 : Type := integralClosure ℤ_[2] ℚ_[2]

noncomputable def eO2 : O2 ≃+* ℤ_[2] :=
  ((Subalgebra.equivOfEq _ _ (IsIntegrallyClosed.integralClosure_eq_bot (R := ℤ_[2]) (K := ℚ_[2]))).trans
    (Algebra.botEquivOfInjective (IsFractionRing.injective ℤ_[2] ℚ_[2]))).toRingEquiv

instance instIsLocalRingO2 : IsLocalRing O2 :=
  haveI : Nontrivial O2 := eO2.surjective.nontrivial
  IsLocalRing.of_surjective' eO2.symm.toRingHom eO2.symm.surjective

instance instIsNoetherianRingO2 : IsNoetherianRing O2 :=
  isNoetherianRing_of_ringEquiv ℤ_[2] eO2.symm

lemma maximalIdeal_map_eO2 :
    (IsLocalRing.maximalIdeal O2).map eO2.toRingHom = IsLocalRing.maximalIdeal ℤ_[2] := by
  have hsurj : Function.Surjective eO2.toRingHom := eO2.surjective
  ext x
  rw [Ideal.mem_map_iff_of_surjective eO2.toRingHom hsurj]
  simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩ hu
    exact hy (by simpa [eO2.symm_apply_apply] using hu.map eO2.symm.toRingHom)
  · intro hx
    refine ⟨eO2.symm x, ?_, eO2.apply_symm_apply x⟩
    intro hu
    exact hx (by simpa [eO2.apply_symm_apply] using hu.map eO2.toRingHom)

instance instIsAdicCompleteO2 : IsAdicComplete (IsLocalRing.maximalIdeal O2) O2 := by
  have h := (IsAdicComplete.congr_ringEquiv (IsLocalRing.maximalIdeal O2) eO2).mp
  change IsAdicComplete ((IsLocalRing.maximalIdeal O2).map eO2.toRingHom) ℤ_[2] → _ at h
  rw [maximalIdeal_map_eO2] at h
  exact h inferInstance

noncomputable def eResO2 : IsLocalRing.ResidueField O2 ≃+* ZMod 2 :=
  (IsLocalRing.ResidueField.mapEquiv eO2).trans PadicInt.residueField

noncomputable def resO2 : O2 →+* ZMod 2 :=
  eResO2.toRingHom.comp (IsLocalRing.residue O2)

lemma resO2_surjective : Function.Surjective resO2 :=
  eResO2.surjective.comp (Ideal.Quotient.mk_surjective)

lemma two_mem_maximalIdeal_cnl (A : CNLObj O2 (ZMod 2) resO2) :
    (2 : A.carrier) ∈ IsLocalRing.maximalIdeal A.carrier := by
  have h1 : A.res (2 : A.carrier) = 0 := by
    have h2 : (2 : A.carrier) = algebraMap O2 A.carrier 2 := (map_ofNat (algebraMap O2 A.carrier) 2).symm
    rw [h2, ← RingHom.comp_apply, show A.res.comp (algebraMap O2 A.carrier) = resO2 from A.res_comp]
    have h3 : resO2 2 = (2 : ZMod 2) := map_ofNat resO2 2
    rw [h3]
    decide
  have h4 : IsLocalRing.residue A.carrier 2 = 0 := by
    apply A.resIso.injective
    simpa [CNLObj.res] using h1
  exact Ideal.Quotient.eq_zero_iff_mem.mp h4

lemma sub_mem_of_res_eq {A : CNLObj O2 (ZMod 2) resO2} {x y : A.carrier}
    (h : A.res x = A.res y) : x - y ∈ IsLocalRing.maximalIdeal A.carrier := by
  have h0 : A.res (x - y) = 0 := by simp [map_sub, h]
  have h1 : IsLocalRing.residue A.carrier (x - y) = 0 := by
    apply A.resIso.injective
    simpa [CNLObj.res] using h0
  exact Ideal.Quotient.eq_zero_iff_mem.mp h1

lemma res_eq_zero_iff_mem_maximalIdeal (A : CNLObj O2 (ZMod 2) resO2) (x : A.carrier) :
    A.res x = 0 ↔ x ∈ IsLocalRing.maximalIdeal A.carrier := by
  constructor
  · intro h
    simpa using sub_mem_of_res_eq (x := x) (y := 0) (by simpa using h)
  · intro hx
    have h0 : IsLocalRing.residue A.carrier x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
    simp [CNLObj.res, h0]

-- PowerSeries O2 as a CNLObj

lemma powerSeries_mem_maximalIdeal_iff (f : PowerSeries O2) :
    f ∈ IsLocalRing.maximalIdeal (PowerSeries O2) ↔
      PowerSeries.constantCoeff f ∈ IsLocalRing.maximalIdeal O2 := by
  simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff]

lemma powerSeries_coeff_mem_pow_of_mem_maximalIdeal_pow :
    ∀ n : ℕ, ∀ f : PowerSeries O2,
      f ∈ (IsLocalRing.maximalIdeal (PowerSeries O2)) ^ n →
      ∀ k : ℕ, PowerSeries.coeff k f ∈ (IsLocalRing.maximalIdeal O2) ^ (n - k)
  | 0, _, _, _ => by simp
  | n + 1, f, hf, k => by
    rw [pow_succ'] at hf
    refine Submodule.mul_induction_on hf ?_ ?_
    · intro g hg h hh
      rw [PowerSeries.coeff_mul]
      refine Ideal.sum_mem _ fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rcases eq_or_ne p.1 0 with h0 | h0
      · have hp2 : p.2 = k := by omega
        rw [h0, hp2]
        have hg0 : PowerSeries.coeff 0 g ∈ IsLocalRing.maximalIdeal O2 := by
          simpa [PowerSeries.coeff_zero_eq_constantCoeff] using
            (powerSeries_mem_maximalIdeal_iff g).mp hg
        have hh0 := powerSeries_coeff_mem_pow_of_mem_maximalIdeal_pow n h hh k
        by_cases hk : k ≤ n
        · have hsub : n + 1 - k = (n - k) + 1 := by omega
          rw [hsub, pow_succ']
          exact Ideal.mul_mem_mul hg0 hh0
        · have hsub : n + 1 - k = 0 := by omega
          rw [hsub, pow_zero, Ideal.one_eq_top]
          trivial
      · have hh0 := powerSeries_coeff_mem_pow_of_mem_maximalIdeal_pow n h hh p.2
        have hle : n + 1 - k ≤ n - p.2 := by omega
        exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right hle hh0)
    · intro x y hx hy
      rw [map_add]
      exact Ideal.add_mem _ hx hy

lemma powerSeries_X_mem_maximalIdeal :
    (PowerSeries.X : PowerSeries O2) ∈ IsLocalRing.maximalIdeal (PowerSeries O2) := by
  rw [powerSeries_mem_maximalIdeal_iff]
  simp

lemma powerSeries_C_mem_maximalIdeal_pow {a : O2} {m : ℕ}
    (ha : a ∈ (IsLocalRing.maximalIdeal O2) ^ m) :
    PowerSeries.C a ∈ (IsLocalRing.maximalIdeal (PowerSeries O2)) ^ m := by
  have hle : (IsLocalRing.maximalIdeal O2).map (PowerSeries.C : O2 →+* PowerSeries O2) ≤
      IsLocalRing.maximalIdeal (PowerSeries O2) := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    simp only [Ideal.mem_comap, powerSeries_mem_maximalIdeal_iff, PowerSeries.constantCoeff_C]
    exact hx
  have hpow : ((IsLocalRing.maximalIdeal O2) ^ m).map (PowerSeries.C : O2 →+* PowerSeries O2) ≤
      (IsLocalRing.maximalIdeal (PowerSeries O2)) ^ m := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono hle m
  exact hpow (Ideal.mem_map_of_mem _ ha)

lemma powerSeries_eq_trunc_add_X_pow_mul (f : PowerSeries O2) :
    ∀ n : ℕ, ∃ g : PowerSeries O2,
      f = (∑ i ∈ Finset.range n, PowerSeries.C (PowerSeries.coeff i f) * PowerSeries.X ^ i) +
        PowerSeries.X ^ n * g
  | 0 => ⟨f, by simp⟩
  | n + 1 => by
    obtain ⟨g, hg⟩ := powerSeries_eq_trunc_add_X_pow_mul f n
    refine ⟨PowerSeries.mk (fun k => PowerSeries.coeff (k + 1) g), ?_⟩
    have hcoeff : PowerSeries.coeff n f = PowerSeries.constantCoeff g := by
      have h1 := congr_arg (PowerSeries.coeff n) hg
      rw [map_add, map_sum] at h1
      have hsum : ∑ i ∈ Finset.range n,
          PowerSeries.coeff n (PowerSeries.C (PowerSeries.coeff i f) * PowerSeries.X ^ i) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_neg (by omega), mul_zero]
      rw [hsum, zero_add, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
        PowerSeries.coeff_zero_eq_constantCoeff] at h1
      exact h1
    have hshift : g = PowerSeries.C (PowerSeries.constantCoeff g) +
        PowerSeries.X * PowerSeries.mk (fun k => PowerSeries.coeff (k + 1) g) := by
      ext k
      cases k with
      | zero => simp
      | succ k => simp [PowerSeries.coeff_succ_X_mul]
    rw [Finset.sum_range_succ, hcoeff]
    nth_rw 1 [hg]
    nth_rw 1 [hshift]
    ring

instance instIsAdicCompletePowerSeriesO2 :
    IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries O2)) (PowerSeries O2) where
  prec' f hf := by
    have hcoeff_cauchy : ∀ k : ℕ,
        ∀ {m n : ℕ}, m ≤ n →
          PowerSeries.coeff k (f (k + m)) ≡ PowerSeries.coeff k (f (k + n))
            [SMOD (IsLocalRing.maximalIdeal O2) ^ m • (⊤ : Submodule O2 O2)] := by
      intro k m n hmn
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← map_sub]
      have hsub : f (k + m) - f (k + n) ∈ (IsLocalRing.maximalIdeal (PowerSeries O2)) ^ (k + m) := by
        have := hf (Nat.add_le_add_left hmn k)
        rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at this
      have := powerSeries_coeff_mem_pow_of_mem_maximalIdeal_pow (k + m) _ hsub k
      rwa [Nat.add_sub_cancel_left] at this
    have hex : ∀ k : ℕ, ∃ a : O2, ∀ m : ℕ,
        PowerSeries.coeff k (f (k + m)) - a ∈ (IsLocalRing.maximalIdeal O2) ^ m := by
      intro k
      obtain ⟨a, ha⟩ := IsPrecomplete.prec' (fun n => PowerSeries.coeff k (f (k + n)))
        (fun hmn => hcoeff_cauchy k hmn)
      refine ⟨a, fun m => ?_⟩
      have := ha m
      rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at this
    choose a ha using hex
    refine ⟨PowerSeries.mk a, fun m => ?_⟩
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    obtain ⟨g, hg⟩ := powerSeries_eq_trunc_add_X_pow_mul (f m - PowerSeries.mk a) m
    rw [hg]
    refine Ideal.add_mem _ ?_ ?_
    · refine Ideal.sum_mem _ fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hci : PowerSeries.coeff i (f m - PowerSeries.mk a) ∈
          (IsLocalRing.maximalIdeal O2) ^ (m - i) := by
        rw [map_sub, PowerSeries.coeff_mk]
        have heq : i + (m - i) = m := by omega
        simpa [heq] using ha i (m - i)
      have h1 : PowerSeries.C (PowerSeries.coeff i (f m - PowerSeries.mk a)) ∈
          (IsLocalRing.maximalIdeal (PowerSeries O2)) ^ (m - i) :=
        powerSeries_C_mem_maximalIdeal_pow hci
      have h2 : (PowerSeries.X : PowerSeries O2) ^ i ∈
          (IsLocalRing.maximalIdeal (PowerSeries O2)) ^ i :=
        Ideal.pow_mem_pow powerSeries_X_mem_maximalIdeal i
      have hmul := Ideal.mul_mem_mul h1 h2
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hi)] at hmul
      exact hmul
    · exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow powerSeries_X_mem_maximalIdeal m)

noncomputable def powerSeriesResHom : PowerSeries O2 →+* ZMod 2 :=
  resO2.comp PowerSeries.constantCoeff

lemma ker_powerSeriesResHom :
    RingHom.ker powerSeriesResHom = IsLocalRing.maximalIdeal (PowerSeries O2) := by
  ext f
  simp only [RingHom.mem_ker, powerSeriesResHom, RingHom.comp_apply,
    powerSeries_mem_maximalIdeal_iff, resO2]
  constructor
  · intro h
    have h1 : IsLocalRing.residue O2 (PowerSeries.constantCoeff f) = 0 := by
      apply eResO2.injective
      simpa using h
    exact Ideal.Quotient.eq_zero_iff_mem.mp h1
  · intro hf
    have h0 : IsLocalRing.residue O2 (PowerSeries.constantCoeff f) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hf
    simp [h0]

lemma powerSeriesResHom_surjective : Function.Surjective powerSeriesResHom :=
  resO2_surjective.comp PowerSeries.constantCoeff_surj

noncomputable def powerSeriesResIso :
    IsLocalRing.ResidueField (PowerSeries O2) ≃+* ZMod 2 :=
  (Ideal.quotEquivOfEq ker_powerSeriesResHom.symm).trans
    (RingHom.quotientKerEquivOfSurjective powerSeriesResHom_surjective)

noncomputable def Robj : CNLObj O2 (ZMod 2) resO2 where
  carrier := PowerSeries O2
  isLocalHom := ⟨fun a ha => by
    exact PowerSeries.isUnit_iff_constantCoeff.mp (by simpa using ha)⟩
  resIso := powerSeriesResIso
  res_comp := by
    ext a
    change RingHom.quotientKerEquivOfSurjective powerSeriesResHom_surjective
        (Ideal.quotEquivOfEq ker_powerSeriesResHom.symm
          (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (PowerSeries O2)) (PowerSeries.C a))) =
        resO2 a
    rw [Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]
    simp [powerSeriesResHom]

noncomputable def R'obj : CNLObj O2 (ZMod 2) resO2 where
  carrier := O2
  algebra := Algebra.id O2
  isLocalHom := ⟨fun _ ha => ha⟩
  resIso := eResO2
  res_comp := rfl

-- Construction of (1 + t)^x for x in ℤ_[2] and t in maximalIdeal A

lemma one_add_pow_two_pow_sub_one_mem (A : CNLObj O2 (ZMod 2) resO2)
    (t : A.carrier) (ht : t ∈ IsLocalRing.maximalIdeal A.carrier) :
    ∀ n : ℕ, (1 + t) ^ (2 ^ n) - 1 ∈ (IsLocalRing.maximalIdeal A.carrier) ^ (n + 1)
  | 0 => by simpa using ht
  | n + 1 => by
    have ih := one_add_pow_two_pow_sub_one_mem A t ht n
    set y := (1 + t) ^ (2 ^ n) - 1
    have hpow : (1 + t) ^ (2 ^ (n + 1)) - 1 = 2 * y + y * y := by
      have h1 : (1 + t) ^ (2 ^ (n + 1)) = ((1 + t) ^ (2 ^ n)) ^ 2 := by
        rw [← pow_mul, ← pow_succ]
      have h2 : (1 + t) ^ (2 ^ n) = 1 + y := by ring
      rw [h1, h2]
      ring
    rw [hpow]
    refine Ideal.add_mem _ ?_ ?_
    · rw [pow_succ']
      exact Ideal.mul_mem_mul (two_mem_maximalIdeal_cnl A) ih
    · have hmul : y * y ∈ (IsLocalRing.maximalIdeal A.carrier) ^ (n + 1 + (n + 1)) := by
        rw [pow_add]
        exact Ideal.mul_mem_mul ih ih
      exact Ideal.pow_le_pow_right (by omega) hmul

lemma pow_sub_one_mem_of_sub_one_mem {R : Type*} [CommRing R] {I : Ideal R} {x : R}
    (hx : x - 1 ∈ I) : ∀ q : ℕ, x ^ q - 1 ∈ I
  | 0 => by simp
  | q + 1 => by
    have ih := pow_sub_one_mem_of_sub_one_mem hx q
    have h : x ^ (q + 1) - 1 = x ^ q * (x - 1) + (x ^ q - 1) := by ring
    rw [h]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx) ih

lemma one_add_pow_sub_mem_of_dvd (A : CNLObj O2 (ZMod 2) resO2)
    (t : A.carrier) (ht : t ∈ IsLocalRing.maximalIdeal A.carrier)
    {n a b : ℕ} (hab : a ≤ b) (hdvd : 2 ^ n ∣ b - a) :
    (1 + t) ^ b - (1 + t) ^ a ∈ (IsLocalRing.maximalIdeal A.carrier) ^ n := by
  obtain ⟨q, hq⟩ := hdvd
  have hb : b = a + 2 ^ n * q := by omega
  rw [hb, pow_add, pow_mul]
  have hfact : (1 + t) ^ a * ((1 + t) ^ (2 ^ n)) ^ q - (1 + t) ^ a =
      (1 + t) ^ a * (((1 + t) ^ (2 ^ n)) ^ q - 1) := by ring
  rw [hfact]
  have h1 := pow_sub_one_mem_of_sub_one_mem (one_add_pow_two_pow_sub_one_mem A t ht n) q
  exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (Nat.le_succ n) h1)

lemma one_add_pow_sub_mem_of_padic_dvd (A : CNLObj O2 (ZMod 2) resO2)
    (t : A.carrier) (ht : t ∈ IsLocalRing.maximalIdeal A.carrier)
    {n a b : ℕ} (hdvd : ((2 : ℤ_[2]) ^ n) ∣ (b : ℤ_[2]) - (a : ℤ_[2])) :
    (1 + t) ^ b - (1 + t) ^ a ∈ (IsLocalRing.maximalIdeal A.carrier) ^ n := by
  have hnat_dvd : ∀ x y : ℕ, x ≤ y → ((2 : ℤ_[2]) ^ n) ∣ (y : ℤ_[2]) - (x : ℤ_[2]) →
      2 ^ n ∣ y - x := by
    intro x y hxy h
    have hcast : ((y - x : ℕ) : ℤ_[2]) = (y : ℤ_[2]) - (x : ℤ_[2]) := Nat.cast_sub hxy
    rw [← hcast] at h
    have h0 : PadicInt.toZModPow n ((y - x : ℕ) : ℤ_[2]) = 0 := by
      obtain ⟨c, hc⟩ := h
      rw [hc, map_mul, map_pow, map_ofNat]
      have h2n : ((2 : ZMod (2 ^ n)) ^ n) = 0 := by
        have hcast2 : ((2 : ZMod (2 ^ n)) ^ n) = ((2 ^ n : ℕ) : ZMod (2 ^ n)) := by
          push_cast; rfl
        rw [hcast2, ZMod.natCast_self]
      rw [h2n, zero_mul]
    rw [map_natCast] at h0
    exact (ZMod.natCast_eq_zero_iff (y - x) (2 ^ n)).mp h0
  rcases le_total a b with hab | hba
  · exact one_add_pow_sub_mem_of_dvd A t ht hab (hnat_dvd a b hab hdvd)
  · have hdvd' : ((2 : ℤ_[2]) ^ n) ∣ (a : ℤ_[2]) - (b : ℤ_[2]) := by
      have : (a : ℤ_[2]) - (b : ℤ_[2]) = -((b : ℤ_[2]) - (a : ℤ_[2])) := by ring
      rw [this]
      exact dvd_neg.mpr hdvd
    have h := one_add_pow_sub_mem_of_dvd A t ht hba (hnat_dvd b a hba hdvd')
    simpa [neg_sub] using Submodule.neg_mem _ h

noncomputable def oneAddPow (A : CNLObj O2 (ZMod 2) resO2)
    (t : A.carrier) (ht : t ∈ IsLocalRing.maximalIdeal A.carrier) (x : ℤ_[2]) : A.carrier :=
  Classical.choose <| IsPrecomplete.prec' (I := IsLocalRing.maximalIdeal A.carrier)
    (fun n => (1 + t) ^ (x.appr n)) (fun {m n} hmn => by
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
      simpa [neg_sub] using Submodule.neg_mem _ (one_add_pow_sub_mem_of_dvd A t ht
        (PadicInt.appr_mono x hmn) (PadicInt.dvd_appr_sub_appr x m n hmn)))

lemma oneAddPow_spec (A : CNLObj O2 (ZMod 2) resO2)
    (t : A.carrier) (ht : t ∈ IsLocalRing.maximalIdeal A.carrier) (x : ℤ_[2]) (n : ℕ) :
    (1 + t) ^ (x.appr n) - oneAddPow A t ht x ∈ (IsLocalRing.maximalIdeal A.carrier) ^ n := by
  have h := Classical.choose_spec (IsPrecomplete.prec' (I := IsLocalRing.maximalIdeal A.carrier)
    (fun n => (1 + t) ^ (x.appr n)) (fun {m n} hmn => by
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
      simpa [neg_sub] using Submodule.neg_mem _ (one_add_pow_sub_mem_of_dvd A t ht
        (PadicInt.appr_mono x hmn) (PadicInt.dvd_appr_sub_appr x m n hmn)))) n
  rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h

lemma eq_of_sub_mem_maximalIdeal_pow {A : CNLObj O2 (ZMod 2) resO2} {x y : A.carrier}
    (h : ∀ n : ℕ, x - y ∈ (IsLocalRing.maximalIdeal A.carrier) ^ n) : x = y := by
  have h0 : x - y = 0 := IsHausdorff.haus' (I := IsLocalRing.maximalIdeal A.carrier) (x - y)
    (fun n => by
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
      exact h n)
  exact sub_eq_zero.mp h0

lemma oneAddPow_natCast (A : CNLObj O2 (ZMod 2) resO2)
    (t : A.carrier) (ht : t ∈ IsLocalRing.maximalIdeal A.carrier) (k : ℕ) :
    oneAddPow A t ht (k : ℤ_[2]) = (1 + t) ^ k := by
  apply eq_of_sub_mem_maximalIdeal_pow
  intro n
  have h1 := Submodule.neg_mem _ (oneAddPow_spec A t ht (k : ℤ_[2]) n)
  rw [neg_sub] at h1
  have hdvd : ((2 : ℤ_[2]) ^ n) ∣ ((k : ℤ_[2]).appr n : ℤ_[2]) - (k : ℤ_[2]) := by
    have hs := Ideal.mem_span_singleton.mp (PadicInt.appr_spec n (k : ℤ_[2]))
    have : ((k : ℤ_[2]).appr n : ℤ_[2]) - (k : ℤ_[2]) = -((k : ℤ_[2]) - ((k : ℤ_[2]).appr n : ℤ_[2])) := by ring
    rw [this]
    exact dvd_neg.mpr hs
  have h2 := one_add_pow_sub_mem_of_padic_dvd A t ht hdvd
  have hsum := Ideal.add_mem _ h1 h2
  simpa [sub_add_sub_cancel] using hsum

lemma oneAddPow_add (A : CNLObj O2 (ZMod 2) resO2)
    (t : A.carrier) (ht : t ∈ IsLocalRing.maximalIdeal A.carrier) (x y : ℤ_[2]) :
    oneAddPow A t ht (x + y) = oneAddPow A t ht x * oneAddPow A t ht y := by
  apply eq_of_sub_mem_maximalIdeal_pow
  intro n
  have hxy := Submodule.neg_mem _ (oneAddPow_spec A t ht (x + y) n)
  rw [neg_sub] at hxy
  have hx := oneAddPow_spec A t ht x n
  have hy := oneAddPow_spec A t ht y n
  have hprod : (1 + t) ^ (x.appr n) * (1 + t) ^ (y.appr n) -
      oneAddPow A t ht x * oneAddPow A t ht y ∈ (IsLocalRing.maximalIdeal A.carrier) ^ n := by
    have heq : (1 + t) ^ (x.appr n) * (1 + t) ^ (y.appr n) -
        oneAddPow A t ht x * oneAddPow A t ht y =
        ((1 + t) ^ (x.appr n) - oneAddPow A t ht x) * (1 + t) ^ (y.appr n) +
        oneAddPow A t ht x * ((1 + t) ^ (y.appr n) - oneAddPow A t ht y) := by ring
    rw [heq]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hx) (Ideal.mul_mem_left _ _ hy)
  have hdvd : ((2 : ℤ_[2]) ^ n) ∣ (((x + y).appr n : ℕ) : ℤ_[2]) -
      (((x.appr n + y.appr n : ℕ) : ℤ_[2])) := by
    have s1 := Ideal.mem_span_singleton.mp (PadicInt.appr_spec n (x + y))
    have s2 := Ideal.mem_span_singleton.mp (PadicInt.appr_spec n x)
    have s3 := Ideal.mem_span_singleton.mp (PadicInt.appr_spec n y)
    have heq : (((x + y).appr n : ℕ) : ℤ_[2]) - (((x.appr n + y.appr n : ℕ) : ℤ_[2])) =
        (x - (x.appr n : ℤ_[2])) + (y - (y.appr n : ℤ_[2])) -
        ((x + y) - ((x + y).appr n : ℤ_[2])) := by push_cast; ring
    rw [heq]
    exact dvd_sub (dvd_add s2 s3) s1
  have hdiff := one_add_pow_sub_mem_of_padic_dvd A t ht hdvd
  rw [pow_add] at hdiff
  have hsum := Ideal.add_mem _ (Ideal.add_mem _ hxy hdiff) hprod
  simpa [sub_add_sub_cancel] using hsum

lemma oneAddPow_res (A : CNLObj O2 (ZMod 2) resO2)
    (t : A.carrier) (ht : t ∈ IsLocalRing.maximalIdeal A.carrier) (x : ℤ_[2]) :
    A.res (oneAddPow A t ht x) = 1 := by
  have h1 := oneAddPow_spec A t ht x 1
  rw [pow_one] at h1
  have hres1 : A.res ((1 + t) ^ (x.appr 1) - oneAddPow A t ht x) = 0 :=
    (res_eq_zero_iff_mem_maximalIdeal A _).mpr h1
  have hrest : A.res t = 0 := (res_eq_zero_iff_mem_maximalIdeal A t).mpr ht
  simp only [map_sub, map_pow, map_add, map_one, hrest, add_zero, one_pow, sub_eq_zero] at hres1
  exact hres1.symm

lemma continuous_oneAddPow (A : CNLObj O2 (ZMod 2) resO2)
    (t : A.carrier) (ht : t ∈ IsLocalRing.maximalIdeal A.carrier) :
    letI : TopologicalSpace A.carrier := (IsLocalRing.maximalIdeal A.carrier).adicTopology
    Continuous (oneAddPow A t ht) := by
  letI : TopologicalSpace A.carrier := (IsLocalRing.maximalIdeal A.carrier).adicTopology
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt,
    ((IsLocalRing.maximalIdeal A.carrier).hasBasis_nhds_adic (oneAddPow A t ht x)).tendsto_right_iff]
  intro n _
  rw [Filter.Eventually, Metric.mem_nhds_iff]
  refine ⟨(2 : ℝ) ^ (-(n : ℤ)), by positivity, fun y hy => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hdvd_xy : ((2 : ℤ_[2]) ^ n) ∣ y - x :=
    Ideal.mem_span_singleton.mp
      ((PadicInt.norm_le_pow_iff_mem_span_pow (y - x) n).mp (le_of_lt hy))
  have hdvd_appr : ((2 : ℤ_[2]) ^ n) ∣ (y.appr n : ℤ_[2]) - (x.appr n : ℤ_[2]) := by
    have s1 := Ideal.mem_span_singleton.mp (PadicInt.appr_spec n y)
    have s2 := Ideal.mem_span_singleton.mp (PadicInt.appr_spec n x)
    have heq : (y.appr n : ℤ_[2]) - (x.appr n : ℤ_[2]) =
        (y - x) - (y - (y.appr n : ℤ_[2])) + (x - (x.appr n : ℤ_[2])) := by ring
    rw [heq]
    exact dvd_add (dvd_sub hdvd_xy s1) s2
  have hsub : oneAddPow A t ht y - oneAddPow A t ht x ∈
      (IsLocalRing.maximalIdeal A.carrier) ^ n := by
    have h1 := Submodule.neg_mem _ (oneAddPow_spec A t ht y n)
    rw [neg_sub] at h1
    have h2 := one_add_pow_sub_mem_of_padic_dvd A t ht hdvd_appr
    have h3 := oneAddPow_spec A t ht x n
    have hsum := Ideal.add_mem _ (Ideal.add_mem _ h1 h2) h3
    simpa [sub_add_sub_cancel] using hsum
  exact ⟨oneAddPow A t ht y - oneAddPow A t ht x, hsub, by ring⟩

noncomputable def scalarGL1 {S : Type*} [CommRing S] (u : Sˣ) :
    Matrix.GeneralLinearGroup (Fin 1) S :=
  Units.map (Matrix.scalar (Fin 1)).toMonoidHom u

noncomputable def oneAddPowLift (A : CNLObj O2 (ZMod 2) resO2)
    (t : A.carrier) (ht : t ∈ IsLocalRing.maximalIdeal A.carrier) :
    Lift (Multiplicative ℤ_[2]) 1 (1 : Multiplicative ℤ_[2] →* Matrix.GeneralLinearGroup (Fin 1) (ZMod 2)) A where
  toMonoidHom :=
    { toFun := fun g =>
        scalarGL1
          { val := oneAddPow A t ht (Multiplicative.toAdd g)
            inv := oneAddPow A t ht (-(Multiplicative.toAdd g))
            val_inv := by
              rw [← oneAddPow_add, add_neg_cancel, ← Nat.cast_zero, oneAddPow_natCast, pow_zero]
            inv_val := by
              rw [← oneAddPow_add, neg_add_cancel, ← Nat.cast_zero, oneAddPow_natCast, pow_zero] }
      map_one' := by
        ext i j
        fin_cases i; fin_cases j
        simp only [scalarGL1, Units.coe_map, MonoidHom.coe_coe, Matrix.scalar_apply,
          toAdd_one, Units.val_one, Matrix.one_apply_eq]
        rw [← Nat.cast_zero, oneAddPow_natCast, pow_zero]
        simp
      map_mul' := fun g h => by
        ext i j
        fin_cases i; fin_cases j
        simp [scalarGL1, oneAddPow_add] }
  continuous_entries := by
    letI : TopologicalSpace A.carrier := (IsLocalRing.maximalIdeal A.carrier).adicTopology
    intro i j
    fin_cases i; fin_cases j
    have hcont : Continuous (fun g : Multiplicative ℤ_[2] => oneAddPow A t ht (Multiplicative.toAdd g)) :=
      (continuous_oneAddPow A t ht).comp (continuous_id : Continuous (Multiplicative.toAdd : Multiplicative ℤ_[2] → ℤ_[2]))
    simpa [scalarGL1] using hcont
  lifts := fun g i j => by
    fin_cases i; fin_cases j
    simpa [scalarGL1] using oneAddPow_res A t ht (Multiplicative.toAdd g)

-- Evaluation hom PowerSeries O2 -> A sending X |-> t

noncomputable def evalPartialSum (A : CNLObj O2 (ZMod 2) resO2) (t : A.carrier)
    (f : PowerSeries O2) (n : ℕ) : A.carrier :=
  ∑ i ∈ Finset.range n, algebraMap O2 A.carrier (PowerSeries.coeff i f) * t ^ i

lemma evalPartialSum_sub_mem (A : CNLObj O2 (ZMod 2) resO2)
    (t : A.carrier) (ht : t ∈ IsLocalRing.maximalIdeal A.carrier)
    (f : PowerSeries O2) {m n : ℕ} (hmn : m ≤ n) :
    evalPartialSum A t f n - evalPartialSum A t f m ∈ (IsLocalRing.maximalIdeal A.carrier) ^ m := by
  unfold evalPartialSum
  rw [← Finset.sum_Ico_eq_sub _ hmn]
  refine Ideal.sum_mem _ fun i hi => ?_
  rw [Finset.mem_Ico] at hi
  exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right hi.1 (Ideal.pow_mem_pow ht i))

noncomputable def evalPowerSeries (A : CNLObj O2 (ZMod 2) resO2)
    (t : A.carrier) (ht : t ∈ IsLocalRing.maximalIdeal A.carrier) (f : PowerSeries O2) : A.carrier :=
  Classical.choose <| IsPrecomplete.prec' (I := IsLocalRing.maximalIdeal A.carrier)
    (evalPartialSum A t f) (fun hmn => by
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
      simpa [neg_sub] using Submodule.neg_mem _ (evalPartialSum_sub_mem A t ht f hmn))

lemma evalPowerSeries_spec (A : CNLObj O2 (ZMod 2) resO2)
    (t : A.carrier) (ht : t ∈ IsLocalRing.maximalIdeal A.carrier)
    (f : PowerSeries O2) (n : ℕ) :
    evalPartialSum A t f n - evalPowerSeries A t ht f ∈
      (IsLocalRing.maximalIdeal A.carrier) ^ n := by
  have h := Classical.choose_spec (IsPrecomplete.prec' (I := IsLocalRing.maximalIdeal A.carrier)
    (evalPartialSum A t f) (fun hmn => by
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
      simpa [neg_sub] using Submodule.neg_mem _ (evalPartialSum_sub_mem A t ht f hmn))) n
  rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h

lemma evalPowerSeries_C (A : CNLObj O2 (ZMod 2) resO2)
    (t : A.carrier) (ht : t ∈ IsLocalRing.maximalIdeal A.carrier) (a : O2) :
    evalPowerSeries A t ht (PowerSeries.C a) = algebraMap O2 A.carrier a := by
  apply eq_of_sub_mem_maximalIdeal_pow
  intro n
  have h1 := Submodule.neg_mem _ (evalPowerSeries_spec A t ht (PowerSeries.C a) (n + 1))
  rw [neg_sub] at h1
  have hps : evalPartialSum A t (PowerSeries.C a) (n + 1) = algebraMap O2 A.carrier a := by
    unfold evalPartialSum
    rw [Finset.sum_range_succ']
    simp
  rw [hps] at h1
  exact Ideal.pow_le_pow_right (Nat.le_succ n) h1

lemma evalPowerSeries_X (A : CNLObj O2 (ZMod 2) resO2)
    (t : A.carrier) (ht : t ∈ IsLocalRing.maximalIdeal A.carrier) :
    evalPowerSeries A t ht PowerSeries.X = t := by
  apply eq_of_sub_mem_maximalIdeal_pow
  intro n
  have h1 := Submodule.neg_mem _ (evalPowerSeries_spec A t ht PowerSeries.X (n + 2))
  rw [neg_sub] at h1
  have hps : evalPartialSum A t PowerSeries.X (n + 2) = t := by
    unfold evalPartialSum
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp [PowerSeries.coeff_X]
  rw [hps] at h1
  exact Ideal.pow_le_pow_right (by omega) h1

lemma evalPowerSeries_add (A : CNLObj O2 (ZMod 2) resO2)
    (t : A.carrier) (ht : t ∈ IsLocalRing.maximalIdeal A.carrier) (f g : PowerSeries O2) :
    evalPowerSeries A t ht (f + g) = evalPowerSeries A t ht f + evalPowerSeries A t ht g := by
  apply eq_of_sub_mem_maximalIdeal_pow
  intro n
  have hfg := Submodule.neg_mem _ (evalPowerSeries_spec A t ht (f + g) n)
  rw [neg_sub] at hfg
  have hf := evalPowerSeries_spec A t ht f n
  have hg := evalPowerSeries_spec A t ht g n
  have hps : evalPartialSum A t (f + g) n = evalPartialSum A t f n + evalPartialSum A t g n := by
    unfold evalPartialSum
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, map_add, add_mul]
  have hsum := Ideal.add_mem _ (Ideal.add_mem _ hfg hf) hg
  rw [hps] at hsum
  have heq : evalPowerSeries A t ht (f + g) - (evalPowerSeries A t ht f + evalPowerSeries A t ht g) =
      evalPowerSeries A t ht (f + g) - (evalPartialSum A t f n + evalPartialSum A t g n) +
      (evalPartialSum A t f n - evalPowerSeries A t ht f) +
      (evalPartialSum A t g n - evalPowerSeries A t ht g) := by ring
  rw [heq]
  exact hsum

lemma evalPartialSum_mul_sub_mem (A : CNLObj O2 (ZMod 2) resO2)
    (t : A.carrier) (ht : t ∈ IsLocalRing.maximalIdeal A.carrier)
    (f g : PowerSeries O2) (n : ℕ) :
    evalPartialSum A t (f * g) n - evalPartialSum A t f n * evalPartialSum A t g n ∈
      (IsLocalRing.maximalIdeal A.carrier) ^ n := by
  unfold evalPartialSum
  rw [Finset.sum_mul_sum]
  have h1 : ∑ k ∈ Finset.range n,
      algebraMap O2 A.carrier (PowerSeries.coeff k (f * g)) * t ^ k =
      ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 + p.2 < n),
        algebraMap O2 A.carrier (PowerSeries.coeff p.1 f) * t ^ p.1 *
        (algebraMap O2 A.carrier (PowerSeries.coeff p.2 g) * t ^ p.2) := by
    have hsplit : ∑ k ∈ Finset.range n,
        algebraMap O2 A.carrier (PowerSeries.coeff k (f * g)) * t ^ k =
        ∑ k ∈ Finset.range n, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          algebraMap O2 A.carrier (PowerSeries.coeff p.1 f) * t ^ p.1 *
          (algebraMap O2 A.carrier (PowerSeries.coeff p.2 g) * t ^ p.2) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [PowerSeries.coeff_mul, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [map_mul, ← hp, pow_add]
      ring
    rw [hsplit, Finset.sum_sigma']
    refine Finset.sum_nbij' (fun x => x.2) (fun p => ⟨p.1 + p.2, p⟩) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal]
      exact ⟨hp.2, trivial⟩
    · intro x hx
      simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hx
      ext
      · exact hx.2
      · rfl
    · intro p _
      rfl
    · intro _ _
      rfl
  rw [h1]
  have hpart := Finset.sum_filter_add_sum_filter_not
    (Finset.range n ×ˢ Finset.range n) (fun p => p.1 + p.2 < n)
    (fun p => algebraMap O2 A.carrier (PowerSeries.coeff p.1 f) * t ^ p.1 *
      (algebraMap O2 A.carrier (PowerSeries.coeff p.2 g) * t ^ p.2))
  have hsub : (∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 + p.2 < n),
      algebraMap O2 A.carrier (PowerSeries.coeff p.1 f) * t ^ p.1 *
      (algebraMap O2 A.carrier (PowerSeries.coeff p.2 g) * t ^ p.2)) -
      (∑ p ∈ Finset.range n ×ˢ Finset.range n,
      algebraMap O2 A.carrier (PowerSeries.coeff p.1 f) * t ^ p.1 *
      (algebraMap O2 A.carrier (PowerSeries.coeff p.2 g) * t ^ p.2)) =
      -(∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p => ¬ p.1 + p.2 < n),
      algebraMap O2 A.carrier (PowerSeries.coeff p.1 f) * t ^ p.1 *
      (algebraMap O2 A.carrier (PowerSeries.coeff p.2 g) * t ^ p.2)) := by
    rw [← hpart]
    ring
  rw [← Finset.sum_product', hsub]
  refine Submodule.neg_mem _ (Ideal.sum_mem _ fun p hp => ?_)
  rw [Finset.mem_filter] at hp
  have hge : n ≤ p.1 + p.2 := by omega
  have heq : algebraMap O2 A.carrier (PowerSeries.coeff p.1 f) * t ^ p.1 *
      (algebraMap O2 A.carrier (PowerSeries.coeff p.2 g) * t ^ p.2) =
      (algebraMap O2 A.carrier (PowerSeries.coeff p.1 f) *
       algebraMap O2 A.carrier (PowerSeries.coeff p.2 g)) * t ^ (p.1 + p.2) := by
    rw [pow_add]; ring
  rw [heq]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right hge (Ideal.pow_mem_pow ht _))

lemma evalPowerSeries_mul (A : CNLObj O2 (ZMod 2) resO2)
    (t : A.carrier) (ht : t ∈ IsLocalRing.maximalIdeal A.carrier) (f g : PowerSeries O2) :
    evalPowerSeries A t ht (f * g) = evalPowerSeries A t ht f * evalPowerSeries A t ht g := by
  apply eq_of_sub_mem_maximalIdeal_pow
  intro n
  have hfg := Submodule.neg_mem _ (evalPowerSeries_spec A t ht (f * g) n)
  rw [neg_sub] at hfg
  have hf := evalPowerSeries_spec A t ht f n
  have hg := evalPowerSeries_spec A t ht g n
  have hmul_ps := evalPartialSum_mul_sub_mem A t ht f g n
  have hprod : evalPartialSum A t f n * evalPartialSum A t g n -
      evalPowerSeries A t ht f * evalPowerSeries A t ht g ∈
      (IsLocalRing.maximalIdeal A.carrier) ^ n := by
    have heq : evalPartialSum A t f n * evalPartialSum A t g n -
        evalPowerSeries A t ht f * evalPowerSeries A t ht g =
        (evalPartialSum A t f n - evalPowerSeries A t ht f) * evalPartialSum A t g n +
        evalPowerSeries A t ht f * (evalPartialSum A t g n - evalPowerSeries A t ht g) := by ring
    rw [heq]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hf) (Ideal.mul_mem_left _ _ hg)
  have hsum := Ideal.add_mem _ (Ideal.add_mem _ hfg hmul_ps) hprod
  simpa [sub_add_sub_cancel] using hsum

noncomputable def evalCNLHom (A : CNLObj O2 (ZMod 2) resO2)
    (t : A.carrier) (ht : t ∈ IsLocalRing.maximalIdeal A.carrier) : CNLHom Robj A :=
  let fAlg : PowerSeries O2 →ₐ[O2] A.carrier :=
    { toFun := evalPowerSeries A t ht
      map_one' := by simpa using evalPowerSeries_C A t ht 1
      map_mul' := evalPowerSeries_mul A t ht
      map_zero' := by simpa using evalPowerSeries_C A t ht 0
      map_add' := evalPowerSeries_add A t ht
      commutes' := fun a => evalPowerSeries_C A t ht a }
  have hres : A.res.comp fAlg.toRingHom = Robj.res := by
    ext f
    simp only [RingHom.comp_apply, fAlg, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    have h1 := evalPowerSeries_spec A t ht f 1
    rw [pow_one] at h1
    have hres0 : A.res (evalPartialSum A t f 1 - evalPowerSeries A t ht f) = 0 :=
      (res_eq_zero_iff_mem_maximalIdeal A _).mpr h1
    have hps1 : evalPartialSum A t f 1 = algebraMap O2 A.carrier (PowerSeries.constantCoeff f) := by
      simp [evalPartialSum]
    rw [hps1, map_sub, sub_eq_zero] at hres0
    rw [← hres0]
    have hA : A.res (algebraMap O2 A.carrier (PowerSeries.constantCoeff f)) =
        resO2 (PowerSeries.constantCoeff f) := by
      rw [← RingHom.comp_apply, show A.res.comp (algebraMap O2 A.carrier) = resO2 from A.res_comp]
    rw [hA]
    rfl
  { toAlgHom := fAlg
    isLocalHom := ⟨fun x hx => by
      by_contra hnu
      have hx_mem : x ∈ IsLocalRing.maximalIdeal Robj.carrier :=
        (IsLocalRing.mem_maximalIdeal x).mpr hnu
      have hres_x : Robj.res x = 0 := (res_eq_zero_iff_mem_maximalIdeal Robj x).mpr hx_mem
      have hres_fx : A.res (fAlg x) = 0 := by
        have hcomp : A.res (fAlg x) = Robj.res x := congr_arg (fun g => g x) hres
        exact hcomp.trans hres_x
      have hfx_mem : fAlg x ∈ IsLocalRing.maximalIdeal A.carrier :=
        (res_eq_zero_iff_mem_maximalIdeal A _).mp hres_fx
      exact ((IsLocalRing.mem_maximalIdeal (fAlg x)).mp hfx_mem) hx⟩
    res_comp := hres }

lemma cnlHom_maps_maximalIdeal_pow {A B : CNLObj O2 (ZMod 2) resO2} (φ : CNLHom A B)
    {x : A.carrier} {n : ℕ} (hx : x ∈ (IsLocalRing.maximalIdeal A.carrier) ^ n) :
    φ.toAlgHom x ∈ (IsLocalRing.maximalIdeal B.carrier) ^ n := by
  have hle : (IsLocalRing.maximalIdeal A.carrier).map φ.toAlgHom.toRingHom ≤
      IsLocalRing.maximalIdeal B.carrier := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    have ha0 : A.res a = 0 := (res_eq_zero_iff_mem_maximalIdeal A a).mpr ha
    have hfa0 : B.res (φ.toAlgHom a) = 0 := by
      have := congr_arg (fun g => g a) φ.res_comp
      simpa using this.trans ha0
    exact (res_eq_zero_iff_mem_maximalIdeal B _).mp hfa0
  have hpow : ((IsLocalRing.maximalIdeal A.carrier) ^ n).map φ.toAlgHom.toRingHom ≤
      (IsLocalRing.maximalIdeal B.carrier) ^ n := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono hle n
  exact hpow (Ideal.mem_map_of_mem _ hx)

-- Proof that Robj represents Lift (Multiplicative ℤ_[2]) 1 1

noncomputable def rhoUniv :
    Lift (Multiplicative ℤ_[2]) 1
      (1 : Multiplicative ℤ_[2] →* Matrix.GeneralLinearGroup (Fin 1) (ZMod 2)) Robj :=
  oneAddPowLift Robj PowerSeries.X powerSeries_X_mem_maximalIdeal

lemma lift_eq_oneAddPow (A : CNLObj O2 (ZMod 2) resO2)
    (ρ : Lift (Multiplicative ℤ_[2]) 1
      (1 : Multiplicative ℤ_[2] →* Matrix.GeneralLinearGroup (Fin 1) (ZMod 2)) A)
    (t : A.carrier) (ht : t ∈ IsLocalRing.maximalIdeal A.carrier)
    (h1 : (ρ.toMonoidHom (Multiplicative.ofAdd 1)).val 0 0 = 1 + t) :
    ∀ x : ℤ_[2], (ρ.toMonoidHom (Multiplicative.ofAdd x)).val 0 0 = oneAddPow A t ht x := by
  intro x
  let : TopologicalSpace A.carrier := (IsLocalRing.maximalIdeal A.carrier).adicTopology
  have : T2Space A.carrier := (IsAdic.isHausdorff_iff (I := IsLocalRing.maximalIdeal A.carrier) rfl).mp inferInstance
  have hcont_ρ : Continuous (fun y : ℤ_[2] => (ρ.toMonoidHom (Multiplicative.ofAdd y)).val 0 0) :=
    ρ.continuous_entries 0 0
  have hcont_pow : Continuous (oneAddPow A t ht) := continuous_oneAddPow A t ht
  have htend : Filter.Tendsto (fun n : ℕ => ((x.appr n : ℕ) : ℤ_[2])) Filter.atTop (nhds x) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    have hnorm : ‖x - (x.appr n : ℤ_[2])‖ ≤ (2 : ℝ) ^ (-(n : ℤ)) :=
      (PadicInt.norm_le_pow_iff_mem_span_pow _ n).mpr (PadicInt.appr_spec n x)
    have hle : (2 : ℝ) ^ (-(n : ℤ)) ≤ (2 : ℝ) ^ (-(N : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have heq : (2 : ℝ) ^ (-(N : ℤ)) = ((2 : ℝ)⁻¹) ^ N := by
      rw [zpow_neg, zpow_natCast, inv_pow]
    linarith
  have hnat : ∀ k : ℕ, (ρ.toMonoidHom (Multiplicative.ofAdd (k : ℤ_[2]))).val 0 0 = (1 + t) ^ k := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.cast_zero, ofAdd_zero, map_one, Units.val_one, Matrix.one_apply_eq, pow_zero]
    | succ k ih =>
      rw [Nat.cast_succ, ofAdd_add, map_mul, Units.val_mul, Matrix.mul_apply,
        Fin.sum_univ_one, ih, h1, pow_succ]
  have hT1 := (hcont_ρ.tendsto x).comp htend
  have hT2 := (hcont_pow.tendsto x).comp htend
  have heq_fn : ((fun y : ℤ_[2] => (ρ.toMonoidHom (Multiplicative.ofAdd y)).val 0 0) ∘
      fun n : ℕ => ((x.appr n : ℕ) : ℤ_[2])) =
      (oneAddPow A t ht ∘ fun n : ℕ => ((x.appr n : ℕ) : ℤ_[2])) := by
    funext n
    simp only [Function.comp_apply, hnat, oneAddPow_natCast]
  rw [heq_fn] at hT1
  exact tendsto_nhds_unique hT1 hT2

lemma represents_Robj :
    Represents (Multiplicative ℤ_[2]) 1
      (1 : Multiplicative ℤ_[2] →* Matrix.GeneralLinearGroup (Fin 1) (ZMod 2)) Robj rhoUniv := by
  intro A ρ
  set t : A.carrier := (ρ.toMonoidHom (Multiplicative.ofAdd 1)).val 0 0 - 1
  have ht : t ∈ IsLocalRing.maximalIdeal A.carrier := by
    apply sub_mem_of_res_eq
    have hl := ρ.lifts (Multiplicative.ofAdd 1) 0 0
    simpa using hl
  have h1 : (ρ.toMonoidHom (Multiplicative.ofAdd 1)).val 0 0 = 1 + t := by ring
  refine ⟨evalCNLHom A t ht, ?_, ?_⟩
  · intro g i j
    fin_cases i; fin_cases j
    let XR : Robj.carrier := PowerSeries.X
    change evalPowerSeries A t ht (oneAddPow Robj XR powerSeries_X_mem_maximalIdeal
      (Multiplicative.toAdd g)) = (ρ.toMonoidHom g).val 0 0
    rw [show g = Multiplicative.ofAdd (Multiplicative.toAdd g) from rfl,
      lift_eq_oneAddPow A ρ t ht h1 (Multiplicative.toAdd g)]
    apply eq_of_sub_mem_maximalIdeal_pow
    intro n
    have hR := oneAddPow_spec Robj XR powerSeries_X_mem_maximalIdeal
      (Multiplicative.toAdd g) n
    have hmap := cnlHom_maps_maximalIdeal_pow (evalCNLHom A t ht) hR
    have hval : (evalCNLHom A t ht).toAlgHom
        ((1 + XR) ^ ((Multiplicative.toAdd g).appr n)) =
        (1 + t) ^ ((Multiplicative.toAdd g).appr n) := by
      rw [map_pow, map_add, map_one]
      congr 1; congr 1
      exact evalPowerSeries_X A t ht
    rw [map_sub, hval] at hmap
    have hA := oneAddPow_spec A t ht (Multiplicative.toAdd g) n
    have hdiff := Ideal.sub_mem _ hA hmap
    have hdiff' : (evalCNLHom A t ht).toAlgHom
        (oneAddPow Robj XR powerSeries_X_mem_maximalIdeal (Multiplicative.toAdd g)) -
        oneAddPow A t ht (Multiplicative.toAdd g) ∈ (IsLocalRing.maximalIdeal A.carrier) ^ n := by
      simpa [sub_sub_sub_cancel_left] using hdiff
    exact hdiff'
  · intro φ hφ
    let XR : Robj.carrier := PowerSeries.X
    have hφX : φ.toAlgHom XR = t := by
      have hpush := hφ (Multiplicative.ofAdd 1) 0 0
      have hr : (rhoUniv.toMonoidHom (Multiplicative.ofAdd 1)).val 0 0 = 1 + XR := by
        simpa [rhoUniv, oneAddPowLift, scalarGL1] using
          oneAddPow_natCast Robj XR powerSeries_X_mem_maximalIdeal 1
      rw [hr, map_add, map_one, h1] at hpush
      exact add_left_cancel hpush
    let φP : PowerSeries O2 →ₐ[O2] A.carrier := φ.toAlgHom
    have hφPX : φP PowerSeries.X = t := hφX
    cases φ with
    | mk φAlg φRes =>
      congr 1
      ext f
      change φP f = evalPowerSeries A t ht f
      apply eq_of_sub_mem_maximalIdeal_pow
      intro n
      obtain ⟨g, hg⟩ := powerSeries_eq_trunc_add_X_pow_mul f n
      have hφf : φP f = evalPartialSum A t f n + t ^ n * φP g := by
        nth_rw 1 [hg]
        simp only [map_add, map_sum, map_mul, map_pow, hφPX, evalPartialSum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have hc : φP (PowerSeries.C (PowerSeries.coeff i f)) =
            algebraMap O2 A.carrier (PowerSeries.coeff i f) := by
          exact φP.commutes (PowerSeries.coeff i f)
        rw [hc]
      have hps := evalPowerSeries_spec A t ht f n
      have htail : t ^ n * φP g ∈ (IsLocalRing.maximalIdeal A.carrier) ^ n :=
        Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow ht n)
      rw [hφf]
      have heq : evalPartialSum A t f n + t ^ n * φP g - evalPowerSeries A t ht f =
          (evalPartialSum A t f n - evalPowerSeries A t ht f) + t ^ n * φP g := by ring
      rw [heq]
      exact Ideal.add_mem _ hps htail

-- Proof that R'obj represents Lift Unit 1 1

noncomputable def rho'Univ :
    Lift Unit 1
      ((1 : Multiplicative ℤ_[2] →* Matrix.GeneralLinearGroup (Fin 1) (ZMod 2)).comp
        (1 : Unit →* Multiplicative ℤ_[2])) R'obj where
  toMonoidHom := 1
  continuous_entries := by
    let : TopologicalSpace R'obj.carrier := (IsLocalRing.maximalIdeal R'obj.carrier).adicTopology
    intro _ _
    exact continuous_const
  lifts := fun _ i j => by
    fin_cases i; fin_cases j
    simp

lemma represents_R'obj :
    Represents Unit 1
      ((1 : Multiplicative ℤ_[2] →* Matrix.GeneralLinearGroup (Fin 1) (ZMod 2)).comp
        (1 : Unit →* Multiplicative ℤ_[2])) R'obj rho'Univ := by
  intro A ρ
  refine ⟨{ toAlgHom := Algebra.ofId O2 A.carrier
            isLocalHom := A.isLocalHom
            res_comp := A.res_comp }, ?_, ?_⟩
  · intro g i j
    fin_cases i; fin_cases j
    have hg : g = 1 := rfl
    rw [hg, map_one, map_one]
    exact map_one (Algebra.ofId O2 A.carrier)
  · intro φ _
    cases φ with
    | mk φAlg φRes =>
      congr 1
      exact AlgHom.ext fun a => φAlg.commutes a

noncomputable def psiHom : CNLHom R'obj Robj where
  toAlgHom := Algebra.ofId O2 (PowerSeries O2)
  isLocalHom := Robj.isLocalHom
  res_comp := Robj.res_comp

-- Proof that PowerSeries O2 is not a finite O2-module

lemma not_module_finite_powerSeries :
    ¬ (@Module.Finite O2 (PowerSeries O2) _ _
        (psiHom.toAlgHom.toRingHom.toAlgebra.toModule)) := by
  classical
  intro hfin
  obtain ⟨S, hS⟩ := hfin.fg_top
  let π : PowerSeries O2 →+* PowerSeries (ZMod 2) := PowerSeries.map resO2
  have hπ_surj : Function.Surjective π := by
    intro g
    refine ⟨PowerSeries.mk (fun n => Classical.choose (resO2_surjective (PowerSeries.coeff n g))), ?_⟩
    ext n
    simp only [π, PowerSeries.coeff_map, PowerSeries.coeff_mk]
    exact Classical.choose_spec (resO2_surjective (PowerSeries.coeff n g))
  have hspan : Submodule.span (ZMod 2) ((S.image π : Finset (PowerSeries (ZMod 2))) : Set (PowerSeries (ZMod 2))) = ⊤ := by
    rw [eq_top_iff]
    intro g _
    obtain ⟨f, rfl⟩ := hπ_surj g
    have hf : f ∈ (@Submodule.span O2 (PowerSeries O2) _ _
        psiHom.toAlgHom.toRingHom.toAlgebra.toModule (S : Set (PowerSeries O2))).carrier := by
      rw [hS]; trivial
    refine @Submodule.span_induction O2 (PowerSeries O2) _ _
        psiHom.toAlgHom.toRingHom.toAlgebra.toModule (S : Set (PowerSeries O2))
        (fun x _ => π x ∈ Submodule.span (ZMod 2)
          ((S.image π : Finset (PowerSeries (ZMod 2))) : Set (PowerSeries (ZMod 2))))
        ?_ ?_ ?_ ?_ f hf
    · intro x hx
      exact Submodule.subset_span (by
        simp only [Finset.coe_image]
        exact Set.mem_image_of_mem π hx)
    · rw [map_zero]
      exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    · intro a x _ hx
      change π (PowerSeries.C a * x) ∈ _
      rw [map_mul]
      have hC : π (PowerSeries.C a) = PowerSeries.C (resO2 a) := by
        ext n
        cases n <;> simp [π]
      rw [hC, ← PowerSeries.smul_eq_C_mul]
      exact Submodule.smul_mem _ _ hx
  have : Module.Finite (ZMod 2) (PowerSeries (ZMod 2)) :=
    Module.Finite.of_fg_top ⟨S.image π, hspan⟩
  let N := Module.finrank (ZMod 2) (PowerSeries (ZMod 2)) + 1
  have hli : LinearIndependent (ZMod 2) (fun i : Fin N => (PowerSeries.X : PowerSeries (ZMod 2)) ^ (i : ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hcoeff := congr_arg (PowerSeries.coeff (i : ℕ)) hg
    rw [map_sum, map_zero] at hcoeff
    have hterm : ∑ j : Fin N, PowerSeries.coeff (i : ℕ) (g j • (PowerSeries.X : PowerSeries (ZMod 2)) ^ (j : ℕ)) = g i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        rw [PowerSeries.coeff_smul, PowerSeries.coeff_X_pow,
          if_neg (fun h => hji (Fin.ext h.symm)), smul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rwa [hterm] at hcoeff
  have hle := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin, N] at hle
  omega

end OMA.P_mo_123254

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_123254.main) := by
  intro hmain
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CompactSpace (Multiplicative ℤ_[2]) := inferInstanceAs (CompactSpace ℤ_[2])
  have : T2Space (Multiplicative ℤ_[2]) := inferInstanceAs (T2Space ℤ_[2])
  have : TotallyDisconnectedSpace (Multiplicative ℤ_[2]) :=
    inferInstanceAs (TotallyDisconnectedSpace ℤ_[2])
  have hfin := @hmain 2 _ ℚ_[2] _ _ _ _ _ OMA.P_mo_123254.instIsLocalRingO2
    (ZMod 2) _ _ OMA.P_mo_123254.eResO2
    Unit (Multiplicative ℤ_[2]) _ _ _ _ _ _ _ _ _ _ _ _
    (1 : Unit →* Multiplicative ℤ_[2])
    continuous_const
    (fun _ _ _ => rfl)
    (by
      have hrange : (1 : Unit →* Multiplicative ℤ_[2]).range = ⊥ := by
        ext x
        simp
      rw [hrange]
      infer_instance)
    1 (by omega)
    (1 : Multiplicative ℤ_[2] →* Matrix.GeneralLinearGroup (Fin 1) (ZMod 2))
    (fun _ _ => continuous_const)
    OMA.P_mo_123254.Robj OMA.P_mo_123254.rhoUniv OMA.P_mo_123254.represents_Robj
    OMA.P_mo_123254.R'obj OMA.P_mo_123254.rho'Univ OMA.P_mo_123254.represents_R'obj
    OMA.P_mo_123254.psiHom
    (fun g' i j => by
      fin_cases i; fin_cases j
      have hg : g' = 1 := rfl
      rw [hg, map_one, map_one, map_one]
      simp)
  exact OMA.P_mo_123254.not_module_finite_powerSeries hfin
