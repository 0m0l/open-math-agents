import OMAStatements.S_mo_447286
import Mathlib

open OMA.S_mo_447286

private lemma isUnit_two_padicInt3 : IsUnit (2 : ℤ_[3]) := by
  by_contra hnu
  have hlt : ‖(2 : ℤ_[3])‖ < 1 := by
    rw [PadicInt.isUnit_iff] at hnu
    exact lt_of_le_of_ne (PadicInt.norm_le_one _) hnu
  have hdvd : ((3 : ℕ) : ℤ_[3]) ∣ 2 := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact fun hu => (ne_of_lt hlt) (PadicInt.isUnit_iff.mp hu)
  have hz : PadicInt.toZModPow 1 (2 : ℤ_[3]) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow 1, Ideal.mem_span_singleton, pow_one]
    exact hdvd
  rw [map_ofNat] at hz
  exact absurd hz (by decide)

private noncomputable def twoUnit3 : ℤ_[3]ˣ := isUnit_two_padicInt3.unit

private lemma two_pow_three_pow (k : ℕ) (hk : 1 ≤ k) :
    ∃ m : ℕ, ¬ 3 ∣ m ∧ 2 ^ (2 * 3 ^ (k - 1)) = 1 + m * 3 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      exact ⟨1, by decide, by norm_num⟩
    · have hk1 : 1 ≤ k := by omega
      obtain ⟨m, hm, heq⟩ := ih hk1
      refine ⟨m + m ^ 2 * 3 ^ k + m ^ 3 * 3 ^ (2 * k - 1), ?_, ?_⟩
      · intro hdvd
        apply hm
        have h1 : 3 ∣ m ^ 2 * 3 ^ k :=
          dvd_mul_of_dvd_right (dvd_pow_self 3 hk0) _
        have h2 : 3 ∣ m ^ 3 * 3 ^ (2 * k - 1) :=
          dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
        have h3 : 3 ∣ m + m ^ 2 * 3 ^ k := by
          simpa using Nat.dvd_sub hdvd h2
        simpa using Nat.dvd_sub h3 h1
      · have hexp : 2 * 3 ^ (k + 1 - 1) = (2 * 3 ^ (k - 1)) * 3 := by
          have hsub : k = (k - 1) + 1 := by omega
          simp only [Nat.add_sub_cancel]
          conv_lhs => rw [hsub, pow_succ]
          ring
        rw [hexp, pow_mul, heq]
        have hk3 : 3 * k = (2 * k - 1) + (k + 1) := by omega
        calc
          (1 + m * 3 ^ k) ^ 3
              = 1 + m * 3 ^ (k + 1) + m ^ 2 * 3 ^ (2 * k + 1) + m ^ 3 * 3 ^ (3 * k) := by
                ring
          _ = 1 + (m + m ^ 2 * 3 ^ k + m ^ 3 * 3 ^ (2 * k - 1)) * 3 ^ (k + 1) := by
                have h2k : 2 * k + 1 = k + (k + 1) := by omega
                rw [h2k, hk3, pow_add, pow_add]
                ring

private lemma twoUnit3_topGen (k : ℕ) (hk : 1 ≤ k) :
    Subgroup.zpowers (Units.map (PadicInt.toZModPow k).toMonoidHom twoUnit3) = ⊤ := by
  let u : (ZMod (3 ^ k))ˣ := Units.map (PadicInt.toZModPow k).toMonoidHom twoUnit3
  have hu_val : (u : ZMod (3 ^ k)) = 2 := by
    change PadicInt.toZModPow k (2 : ℤ_[3]) = 2
    exact map_ofNat _ 2
  have hord_dvd : orderOf u ∣ 2 * 3 ^ (k - 1) := by
    obtain ⟨m, -, heq⟩ := two_pow_three_pow k hk
    refine orderOf_dvd_of_pow_eq_one ?_
    ext
    push_cast
    rw [hu_val]
    have hc : ((2 ^ (2 * 3 ^ (k - 1)) : ℕ) : ZMod (3 ^ k)) =
        ((1 + m * 3 ^ k : ℕ) : ZMod (3 ^ k)) := congrArg Nat.cast heq
    simpa [ZMod.natCast_self] using hc
  have h2_dvd : 2 ∣ orderOf u := by
    by_contra hndvd
    have hcop : Nat.Coprime (orderOf u) 2 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr hndvd).symm
    have hdvd3 : orderOf u ∣ 3 ^ (k - 1) := hcop.dvd_of_dvd_mul_left hord_dvd
    have hpow1 : u ^ (3 ^ (k - 1)) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd3
    have hval1 : (2 : ZMod (3 ^ k)) ^ (3 ^ (k - 1)) = 1 := by
      have := congrArg Units.val hpow1
      simpa [hu_val] using this
    have hdvd_3k : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
    have hmod3 : (2 : ZMod 3) ^ (3 ^ (k - 1)) = 1 := by
      have := congrArg (ZMod.castHom hdvd_3k (ZMod 3)) hval1
      rw [map_pow, map_ofNat, map_one] at this
      exact this
    have hodd : Odd (3 ^ (k - 1)) := Odd.pow (by decide)
    have hneg : (2 : ZMod 3) ^ (3 ^ (k - 1)) = -1 := by
      have h2eq : (2 : ZMod 3) = -1 := by decide
      rw [h2eq, hodd.neg_one_pow]
    rw [hneg] at hmod3
    exact absurd hmod3 (by decide)
  have hord_eq : orderOf u = 2 * 3 ^ (k - 1) := by
    obtain ⟨e, he⟩ := h2_dvd
    have he_dvd : e ∣ 3 ^ (k - 1) := by
      rw [he] at hord_dvd
      exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).mp hord_dvd
    obtain ⟨j, hjle, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp he_dvd
    have hj_eq : j = k - 1 := by
      by_contra hne
      have hjlt : j < k - 1 := lt_of_le_of_ne hjle hne
      have hk2 : 2 ≤ k := by omega
      have hsub_dvd : orderOf u ∣ 2 * 3 ^ (k - 2) := by
        rw [he]
        exact Nat.mul_dvd_mul_left 2 (Nat.pow_dvd_pow 3 (by omega))
      have hpow1 : u ^ (2 * 3 ^ (k - 2)) = 1 := orderOf_dvd_iff_pow_eq_one.mp hsub_dvd
      have hval1 : ((2 ^ (2 * 3 ^ (k - 2)) : ℕ) : ZMod (3 ^ k)) = 1 := by
        have := congrArg Units.val hpow1
        simpa [hu_val] using this
      obtain ⟨m, hm, heq⟩ := two_pow_three_pow (k - 1) (by omega)
      have heq' : 2 ^ (2 * 3 ^ (k - 2)) = 1 + m * 3 ^ (k - 1) := by
        have : k - 1 - 1 = k - 2 := by omega
        rwa [this] at heq
      rw [heq'] at hval1
      have h0 : ((m * 3 ^ (k - 1) : ℕ) : ZMod (3 ^ k)) = 0 := by
        have := congrArg (fun x : ZMod (3 ^ k) => x - 1) hval1
        simpa using this
      rw [ZMod.natCast_eq_zero_iff] at h0
      have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      rw [h3k] at h0
      exact hm ((Nat.mul_dvd_mul_iff_right (pow_pos (by omega : 0 < 3) _)).mp h0)
    rw [he, hj_eq]
  have : NeZero (3 ^ k) := ⟨pow_ne_zero k (by omega)⟩
  have hcard : Nat.card (ZMod (3 ^ k))ˣ = 2 * 3 ^ (k - 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow Nat.prime_three hk]
    ring
  refine Subgroup.eq_top_of_card_eq _ ?_
  rw [Nat.card_zpowers, hord_eq, hcard]

private lemma oneAddXPow_three_two :
    oneAddXPow 3 (2 : ℤ_[3]) = (1 + PowerSeries.X : PowerSeries (ZMod 3)) ^ 2 := by
  ext n
  have happr : (2 : ℤ_[3]).appr (n + 1) = 2 := by
    have hspec : (2 : ℤ_[3]) - ((2 : ℤ_[3]).appr (n + 1) : ℤ_[3]) ∈
        Ideal.span {((3 : ℕ) : ℤ_[3]) ^ (n + 1)} := by
      simpa using PadicInt.appr_spec (n + 1) (2 : ℤ_[3])
    rw [← PadicInt.ker_toZModPow (n + 1), RingHom.mem_ker, map_sub, map_natCast] at hspec
    have hcast : (((2 : ℤ_[3]).appr (n + 1) : ℕ) : ZMod (3 ^ (n + 1))) =
        ((2 : ℕ) : ZMod (3 ^ (n + 1))) := by
      have h0 := (sub_eq_zero.mp hspec).symm
      simpa [map_ofNat] using h0
    have hlt1 : (2 : ℤ_[3]).appr (n + 1) < 3 ^ (n + 1) := PadicInt.appr_lt 2 (n + 1)
    have hlt2 : 2 < 3 ^ (n + 1) := by
      calc 2 < 3 ^ 1 := by norm_num
        _ ≤ 3 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have : NeZero (3 ^ (n + 1)) := ⟨by positivity⟩
    have hv := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
  rw [oneAddXPow, PowerSeries.coeff_mk, happr]
  have hp : (1 + Polynomial.X : Polynomial (ZMod 3)) ^ 2 =
      Polynomial.C 1 + Polynomial.C 2 * Polynomial.X + Polynomial.X ^ 2 := by
    rw [sq]; simp only [mul_add, add_mul, one_mul, mul_one, map_one, map_ofNat]; ring
  have hps : (1 + PowerSeries.X : PowerSeries (ZMod 3)) ^ 2 =
      PowerSeries.C 1 + PowerSeries.C 2 * PowerSeries.X + PowerSeries.X ^ 2 := by
    rw [sq]; simp only [mul_add, add_mul, one_mul, mul_one, map_one, map_ofNat]; ring
  rw [hp, hps]
  match n with
  | 0 => simp [Polynomial.coeff_one, Polynomial.coeff_X_pow]
  | 1 => simp [Polynomial.coeff_one, Polynomial.coeff_X_pow]
  | 2 => simp [Polynomial.coeff_one, Polynomial.coeff_X_pow, PowerSeries.coeff_X_pow]
  | n + 3 => simp [Polynomial.coeff_one, Polynomial.coeff_X_pow, PowerSeries.coeff_X_pow]

private lemma gammaPS_three_two_X :
    gammaPS 3 (2 : ℤ_[3]) PowerSeries.X =
      PowerSeries.C 2 * PowerSeries.X + PowerSeries.X ^ 2 := by
  have hsub : PowerSeries.HasSubst (oneAddXPow 3 (2 : ℤ_[3]) - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by
      rw [oneAddXPow_three_two]; simp)
  rw [gammaPS, PowerSeries.substAlgHom_X hsub, oneAddXPow_three_two]
  rw [sq]; simp only [mul_add, add_mul, one_mul, mul_one, map_ofNat]; ring

private lemma gamma_ofPowerSeries (s : PowerSeries (ZMod 3)) :
    gamma 3 twoUnit3 (HahnSeries.ofPowerSeries ℤ (ZMod 3) s) =
      HahnSeries.ofPowerSeries ℤ (ZMod 3) (gammaPS 3 (2 : ℤ_[3]) s) := by
  change (gamma 3 twoUnit3) (algebraMap (PowerSeries (ZMod 3)) (LaurentSeries (ZMod 3)) s) = _
  unfold gamma
  exact IsFractionRing.lift_algebraMap _ s

private lemma gamma_pi :
    gamma 3 twoUnit3 (HahnSeries.single (1 : ℤ) (1 : ZMod 3)) =
      HahnSeries.single (1 : ℤ) (2 : ZMod 3) + HahnSeries.single (2 : ℤ) (1 : ZMod 3) := by
  have h1 : HahnSeries.single (1 : ℤ) (1 : ZMod 3) =
      HahnSeries.ofPowerSeries ℤ (ZMod 3) PowerSeries.X := (HahnSeries.ofPowerSeries_X).symm
  rw [h1, gamma_ofPowerSeries, gammaPS_three_two_X]
  simp only [map_add, map_mul, map_pow, HahnSeries.ofPowerSeries_C,
    HahnSeries.ofPowerSeries_X, HahnSeries.C_apply, HahnSeries.single_mul_single,
    HahnSeries.single_pow]
  simp

private lemma coeff_powerSeries_cube (g : PowerSeries (ZMod 3)) (k : ℕ) :
    PowerSeries.coeff k (g ^ 3) =
      if 3 ∣ k then PowerSeries.coeff (k / 3) g else 0 := by
  let P : PowerSeries (ZMod 3) :=
    ∑ i ∈ Finset.range (k + 1), PowerSeries.C (PowerSeries.coeff i g) * PowerSeries.X ^ i
  let Q : PowerSeries (ZMod 3) :=
    PowerSeries.mk fun j => PowerSeries.coeff (j + (k + 1)) g
  have hsplit : g = P + PowerSeries.X ^ (k + 1) * Q := by
    ext n
    rw [map_add]
    by_cases hn : n ≤ k
    · have hQ : PowerSeries.coeff n (PowerSeries.X ^ (k + 1) * Q) = 0 := by
        rw [PowerSeries.coeff_X_pow_mul']
        simp [show ¬ (k + 1 ≤ n) by omega]
      rw [hQ, add_zero, map_sum, Finset.sum_eq_single n]
      · simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      · intro i _ hi
        simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, Ne.symm hi]
      · intro hmem
        exact (hmem (Finset.mem_range.mpr (by omega))).elim
    · have hP : PowerSeries.coeff n P = 0 := by
        rw [map_sum]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hlt : i < k + 1 := Finset.mem_range.mp hi
        simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, show n ≠ i by omega]
      rw [hP, zero_add, PowerSeries.coeff_X_pow_mul']
      simp [show k + 1 ≤ n by omega, Q, PowerSeries.coeff_mk,
        Nat.sub_add_cancel (show k + 1 ≤ n by omega)]
  have : CharP (PowerSeries (ZMod 3)) 3 :=
    charP_of_injective_ringHom PowerSeries.C_injective 3
  have hcube : g ^ 3 = P ^ 3 + PowerSeries.X ^ (3 * (k + 1)) * Q ^ 3 := by
    rw [hsplit, add_pow_char (p := 3)]
    ring
  have hQ3 : PowerSeries.coeff k (PowerSeries.X ^ (3 * (k + 1)) * Q ^ 3) = 0 := by
    rw [PowerSeries.coeff_X_pow_mul']
    simp [show ¬ (3 * (k + 1) ≤ k) by omega]
  rw [hcube, map_add, hQ3, add_zero]
  have hP3 : P ^ 3 =
      ∑ i ∈ Finset.range (k + 1),
        PowerSeries.C (PowerSeries.coeff i g) * PowerSeries.X ^ (3 * i) := by
    change (∑ i ∈ Finset.range (k + 1),
      PowerSeries.C (PowerSeries.coeff i g) * PowerSeries.X ^ i) ^ 3 = _
    rw [← frobenius_def (p := 3), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [frobenius_def, mul_pow, ← map_pow, ZMod.pow_card, ← pow_mul, mul_comm i 3]
  rw [hP3, map_sum]
  split_ifs with h3
  · obtain ⟨q, rfl⟩ := h3
    rw [Finset.sum_eq_single q]
    · simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    · intro i _ hi
      simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, show 3 * q ≠ 3 * i by omega]
    · intro hmem
      exact (hmem (Finset.mem_range.mpr (by omega))).elim
  · refine Finset.sum_eq_zero fun i _ => ?_
    simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      show k ≠ 3 * i by intro he; exact h3 ⟨i, he⟩]

private lemma ofPowerSeries_coeff_int (s : PowerSeries (ZMod 3)) (k : ℤ) :
    (HahnSeries.ofPowerSeries ℤ (ZMod 3) s).coeff k =
      if 0 ≤ k then PowerSeries.coeff k.toNat s else 0 := by
  by_cases hk : 0 ≤ k
  · rw [if_pos hk]
    have hnat : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk
    conv_lhs => rw [← hnat]
    rw [HahnSeries.ofPowerSeries_apply_coeff]
  · rw [if_neg hk, HahnSeries.ofPowerSeries_apply]
    refine HahnSeries.embDomain_of_notMem_range ?_
    rintro ⟨j, hj⟩
    change (j : ℤ) = k at hj
    omega

private lemma laurent_bddBelow (f : LaurentSeries (ZMod 3)) : BddBelow f.support := by
  by_cases hne : f.support.Nonempty
  · exact ⟨f.isPWO_support'.isWF.min hne, fun k hk => f.isPWO_support'.isWF.min_le hne hk⟩
  · exact ⟨0, fun k hk => (hne ⟨k, hk⟩).elim⟩

private lemma isPWO_of_bddBelow {s : Set ℤ} (hs : BddBelow s) : s.IsPWO := by
  classical
  obtain ⟨b, hb⟩ := hs
  intro f
  have hex : ∃ k : ℕ, ∃ n : ℕ, ((f n : ℤ) - b).toNat = k := ⟨_, 0, rfl⟩
  obtain ⟨n, hn⟩ := Nat.find_spec hex
  refine ⟨n, n + 1, Nat.lt_succ_self n, ?_⟩
  have hle : Nat.find hex ≤ (((f (n + 1) : ℤ) - b).toNat) := Nat.find_min' hex ⟨n + 1, rfl⟩
  have h1 : b ≤ (f n : ℤ) := hb (f n).property
  have h2 : b ≤ (f (n + 1) : ℤ) := hb (f (n + 1)).property
  change (f n : ℤ) ≤ (f (n + 1) : ℤ)
  omega

private lemma coeff_laurent_cube (f : LaurentSeries (ZMod 3)) (n : ℤ) :
    (f ^ 3).coeff n = if (3 : ℤ) ∣ n then f.coeff (n / 3) else 0 := by
  have hb : BddBelow f.support := laurent_bddBelow f
  obtain ⟨b, hb⟩ := hb
  let m : ℕ := (-b).toNat
  have hm : ∀ k : ℤ, k < -(m : ℤ) → f.coeff k = 0 := by
    intro k hk
    by_contra hne
    have hle : b ≤ k := hb hne
    omega
  let g : PowerSeries (ZMod 3) := PowerSeries.mk fun j => f.coeff ((j : ℤ) - m)
  have hf : f = HahnSeries.single (-(m : ℤ)) 1 * HahnSeries.ofPowerSeries ℤ (ZMod 3) g := by
    ext k
    rw [HahnSeries.coeff_single_mul, one_mul, ofPowerSeries_coeff_int]
    by_cases hk : 0 ≤ k - -(m : ℤ)
    · rw [if_pos hk, PowerSeries.coeff_mk]
      congr 1; omega
    · rw [if_neg hk]
      exact hm k (by omega)
  rw [hf, mul_pow, HahnSeries.single_pow, one_pow, ← map_pow, HahnSeries.coeff_single_mul,
    one_mul, ofPowerSeries_coeff_int]
  have he : n - (3 : ℕ) • -(m : ℤ) = n + 3 * m := by simp
  rw [he]
  by_cases hnn : 0 ≤ n + 3 * m
  · rw [if_pos hnn, coeff_powerSeries_cube]
    by_cases h3 : (3 : ℤ) ∣ n
    · obtain ⟨q, rfl⟩ := h3
      have h3n : 3 ∣ (3 * q + 3 * m).toNat := ⟨(q + m).toNat, by omega⟩
      simp only [h3n, ↓reduceIte, dvd_mul_right, show (3 * q) / 3 = q by omega]
      rw [PowerSeries.coeff_mk]
      congr 1; omega
    · have h3n : ¬ (3 ∣ (n + 3 * m).toNat) := by
        intro ⟨q, hq⟩
        exact h3 ⟨(q : ℤ) - m, by omega⟩
      simp [h3, h3n]
  · rw [if_neg hnn]
    split_ifs with h3
    · rw [← hf]; exact (hm (n / 3) (by omega)).symm
    · rfl

private noncomputable def psi (f : LaurentSeries (ZMod 3)) : LaurentSeries (ZMod 3) where
  coeff q := f.coeff (3 * q) - f.coeff (3 * q + 1) + f.coeff (3 * q + 2)
  isPWO_support' := by
    obtain ⟨b, hb⟩ := laurent_bddBelow f
    refine isPWO_of_bddBelow ⟨b / 3 - 2, fun q hq => ?_⟩
    simp only [Function.mem_support, ne_eq] at hq
    by_contra hlt
    push Not at hlt
    have h0 : f.coeff (3 * q) = 0 := by by_contra h; have := hb h; omega
    have h1 : f.coeff (3 * q + 1) = 0 := by by_contra h; have := hb h; omega
    have h2 : f.coeff (3 * q + 2) = 0 := by by_contra h; have := hb h; omega
    exact hq (by simp [h0, h1, h2])

private lemma psi_coeff (f : LaurentSeries (ZMod 3)) (q : ℤ) :
    (psi f).coeff q = f.coeff (3 * q) - f.coeff (3 * q + 1) + f.coeff (3 * q + 2) := rfl

private lemma psi_sub (f g : LaurentSeries (ZMod 3)) :
    psi (f - g) = psi f - psi g := by
  ext q
  simp only [psi_coeff, HahnSeries.coeff_sub]
  ring

private lemma psi_one : psi 1 = 1 := by
  ext q
  rw [psi_coeff]
  change (HahnSeries.single (0 : ℤ) (1 : ZMod 3)).coeff (3 * q) -
    (HahnSeries.single (0 : ℤ) (1 : ZMod 3)).coeff (3 * q + 1) +
    (HahnSeries.single (0 : ℤ) (1 : ZMod 3)).coeff (3 * q + 2) =
    (HahnSeries.single (0 : ℤ) (1 : ZMod 3)).coeff q
  simp only [HahnSeries.coeff_single]
  by_cases hq : q = 0
  · subst hq; simp
  · have h1 : 3 * q ≠ 0 := by omega
    have h2 : 3 * q + 1 ≠ 0 := by omega
    have h3 : 3 * q + 2 ≠ 0 := by omega
    simp [hq, h1, h2, h3]

private lemma psi_pi : psi (HahnSeries.single (1 : ℤ) (1 : ZMod 3)) = -1 := by
  ext q
  rw [psi_coeff, HahnSeries.coeff_neg]
  change (HahnSeries.single (1 : ℤ) (1 : ZMod 3)).coeff (3 * q) -
    (HahnSeries.single (1 : ℤ) (1 : ZMod 3)).coeff (3 * q + 1) +
    (HahnSeries.single (1 : ℤ) (1 : ZMod 3)).coeff (3 * q + 2) =
    -((HahnSeries.single (0 : ℤ) (1 : ZMod 3)).coeff q)
  simp only [HahnSeries.coeff_single]
  by_cases hq : q = 0
  · subst hq; simp
  · have h1 : 3 * q ≠ 1 := by omega
    have h2 : 3 * q + 1 ≠ 1 := by omega
    have h3 : 3 * q + 2 ≠ 1 := by omega
    simp [hq, h1, h2, h3]

private lemma one_add_pi_sq :
    (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 3)) ^ 2 =
      HahnSeries.single 0 1 + HahnSeries.single 1 2 + HahnSeries.single 2 1 := by
  have h1p : (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 3)) =
      HahnSeries.single 0 1 + HahnSeries.single 1 1 := rfl
  rw [h1p, sq]
  simp only [mul_add, add_mul, HahnSeries.single_mul_single, add_zero, zero_add, one_mul,
    one_add_one_eq_two]
  have h12 : HahnSeries.single (1 : ℤ) (1 : ZMod 3) + HahnSeries.single (1 : ℤ) (1 : ZMod 3) =
      HahnSeries.single (1 : ℤ) (2 : ZMod 3) := by
    rw [← HahnSeries.single_add]; norm_num
  rw [add_assoc, ← add_assoc (HahnSeries.single 1 1), h12, ← add_assoc]

private lemma decomp_coeff (f₀ f₁ f₂ : LaurentSeries (ZMod 3)) (q : ℤ) :
    let π := HahnSeries.single (1 : ℤ) (1 : ZMod 3)
    let g := f₀ ^ 3 + (1 + π) * f₁ ^ 3 + (1 + π) ^ 2 * f₂ ^ 3
    g.coeff (3 * q) = f₀.coeff q + f₁.coeff q + f₂.coeff q ∧
    g.coeff (3 * q + 1) = f₁.coeff q + 2 * f₂.coeff q ∧
    g.coeff (3 * q + 2) = f₂.coeff q := by
  intro π g
  have h1p : (1 + π : LaurentSeries (ZMod 3)) =
      HahnSeries.single 0 1 + HahnSeries.single 1 1 := rfl
  have hc : ∀ n : ℤ, g.coeff n =
      (f₀ ^ 3).coeff n +
      ((f₁ ^ 3).coeff n + (f₁ ^ 3).coeff (n - 1)) +
      ((f₂ ^ 3).coeff n + 2 * (f₂ ^ 3).coeff (n - 1) + (f₂ ^ 3).coeff (n - 2)) := by
    intro n
    change (f₀ ^ 3 + (1 + π) * f₁ ^ 3 + (1 + π) ^ 2 * f₂ ^ 3).coeff n = _
    rw [one_add_pi_sq, h1p]
    simp only [add_mul, HahnSeries.coeff_add, HahnSeries.coeff_single_mul, one_mul, sub_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [hc (3 * q), coeff_laurent_cube, coeff_laurent_cube, coeff_laurent_cube,
      coeff_laurent_cube, coeff_laurent_cube, coeff_laurent_cube]
    simp only [dvd_mul_right, ↓reduceIte, show (3 * q) / 3 = q by omega,
      show ¬ ((3 : ℤ) ∣ 3 * q - 1) by omega,
      show ¬ ((3 : ℤ) ∣ 3 * q - 2) by omega]
    ring
  · rw [hc (3 * q + 1), coeff_laurent_cube, coeff_laurent_cube, coeff_laurent_cube,
      coeff_laurent_cube, coeff_laurent_cube, coeff_laurent_cube]
    simp only [show ¬ ((3 : ℤ) ∣ 3 * q + 1) by omega, ↓reduceIte,
      show (3 * q + 1 - 1) = 3 * q by omega, dvd_mul_right, show (3 * q) / 3 = q by omega,
      show ¬ ((3 : ℤ) ∣ 3 * q + 1 - 2) by omega]
    ring
  · rw [hc (3 * q + 2), coeff_laurent_cube, coeff_laurent_cube, coeff_laurent_cube,
      coeff_laurent_cube, coeff_laurent_cube, coeff_laurent_cube]
    simp only [show ¬ ((3 : ℤ) ∣ 3 * q + 2) by omega, ↓reduceIte,
      show ¬ ((3 : ℤ) ∣ 3 * q + 2 - 1) by omega,
      show (3 * q + 2 - 2) = 3 * q by omega, dvd_mul_right, show (3 * q) / 3 = q by omega]
    ring

private lemma psi_decomp (f₀ f₁ f₂ : LaurentSeries (ZMod 3)) :
    let π := HahnSeries.single (1 : ℤ) (1 : ZMod 3)
    psi (f₀ ^ 3 + (1 + π) * f₁ ^ 3 + (1 + π) ^ 2 * f₂ ^ 3) = f₀ := by
  intro π
  ext q
  rw [psi_coeff]
  obtain ⟨h0, h1, h2⟩ := decomp_coeff f₀ f₁ f₂ q
  rw [h0, h1, h2]
  ring

private lemma exists_decomp (f : LaurentSeries (ZMod 3)) :
    let π := HahnSeries.single (1 : ℤ) (1 : ZMod 3)
    ∃ f₁ f₂ : LaurentSeries (ZMod 3),
      f = (psi f) ^ 3 + (1 + π) * f₁ ^ 3 + (1 + π) ^ 2 * f₂ ^ 3 := by
  intro π
  let f₂ : LaurentSeries (ZMod 3) := {
    coeff := fun q => f.coeff (3 * q + 2)
    isPWO_support' := by
      obtain ⟨b, hb⟩ := laurent_bddBelow f
      refine isPWO_of_bddBelow ⟨b / 3 - 2, fun q hq => ?_⟩
      simp only [Function.mem_support, ne_eq] at hq
      have := hb hq; omega }
  let f₁ : LaurentSeries (ZMod 3) := {
    coeff := fun q => f.coeff (3 * q + 1) - 2 * f.coeff (3 * q + 2)
    isPWO_support' := by
      obtain ⟨b, hb⟩ := laurent_bddBelow f
      refine isPWO_of_bddBelow ⟨b / 3 - 2, fun q hq => ?_⟩
      simp only [Function.mem_support, ne_eq] at hq
      by_contra hlt
      have h1 : f.coeff (3 * q + 1) = 0 := by by_contra h; have := hb h; omega
      have h2 : f.coeff (3 * q + 2) = 0 := by by_contra h; have := hb h; omega
      exact hq (by simp [h1, h2]) }
  refine ⟨f₁, f₂, ?_⟩
  ext n
  let q : ℤ := n / 3
  obtain ⟨h0, h1, h2⟩ := decomp_coeff (psi f) f₁ f₂ q
  have hmod : n = 3 * q ∨ n = 3 * q + 1 ∨ n = 3 * q + 2 := by omega
  rcases hmod with hn | hn | hn
  · rw [hn, h0, psi_coeff]
    change f.coeff (3 * q) =
      (f.coeff (3 * q) - f.coeff (3 * q + 1) + f.coeff (3 * q + 2)) +
      (f.coeff (3 * q + 1) - 2 * f.coeff (3 * q + 2)) + f.coeff (3 * q + 2)
    ring
  · rw [hn, h1]
    change f.coeff (3 * q + 1) =
      (f.coeff (3 * q + 1) - 2 * f.coeff (3 * q + 2)) + 2 * f.coeff (3 * q + 2)
    ring
  · rw [hn, h2]

private lemma psi_comm_gamma (f : LaurentSeries (ZMod 3)) :
    psi (gamma 3 twoUnit3 f) = gamma 3 twoUnit3 (psi f) := by
  let π : LaurentSeries (ZMod 3) := HahnSeries.single 1 1
  obtain ⟨f₁, f₂, hf⟩ := exists_decomp f
  have hgp : gamma 3 twoUnit3 (1 + π) = (1 + π) ^ 2 := by
    rw [map_add, map_one, gamma_pi, one_add_pi_sq]
    change HahnSeries.single (0 : ℤ) (1 : ZMod 3) +
        (HahnSeries.single 1 2 + HahnSeries.single 2 1) = _
    rw [add_assoc]
  have hgp2 : gamma 3 twoUnit3 ((1 + π) ^ 2) = (1 + π) * (1 + π) ^ 3 := by
    rw [map_pow, hgp]; ring
  calc
    psi (gamma 3 twoUnit3 f)
        = psi (gamma 3 twoUnit3 ((psi f) ^ 3 + (1 + π) * f₁ ^ 3 + (1 + π) ^ 2 * f₂ ^ 3)) := by
            rw [← hf]
    _ = psi ((gamma 3 twoUnit3 (psi f)) ^ 3 +
          (1 + π) * ((1 + π) * gamma 3 twoUnit3 f₂) ^ 3 +
          (1 + π) ^ 2 * (gamma 3 twoUnit3 f₁) ^ 3) := by
            congr 1
            simp only [map_add, map_mul, map_pow, hgp, hgp2]
            ring
    _ = gamma 3 twoUnit3 (psi f) := psi_decomp _ _ _

private lemma psi_pole_drop (m : ℕ) (hm : 2 ≤ m) (f : LaurentSeries (ZMod 3))
    (hf : ∀ k : ℤ, k < -(m : ℤ) → f.coeff k = 0) :
    ∀ k : ℤ, k < -((m - 1 : ℕ) : ℤ) → (psi f).coeff k = 0 := by
  intro k hk
  rw [psi_coeff]
  have h0 : f.coeff (3 * k) = 0 := hf _ (by omega)
  have h1 : f.coeff (3 * k + 1) = 0 := hf _ (by omega)
  have h2 : f.coeff (3 * k + 2) = 0 := hf _ (by omega)
  simp [h0, h1, h2]

private lemma psi_iter_pole_le_one (f : LaurentSeries (ZMod 3)) :
    ∃ N : ℕ, ∀ k : ℤ, k < (-1 : ℤ) → (psi^[N] f).coeff k = 0 := by
  obtain ⟨b, hb⟩ := laurent_bddBelow f
  let m : ℕ := max 1 (-b).toNat
  have hm : ∀ k : ℤ, k < -(m : ℤ) → f.coeff k = 0 := by
    intro k hk
    by_contra hne
    have := hb hne; omega
  have hstep : ∀ d : ℕ, ∀ g : LaurentSeries (ZMod 3),
      (∀ k : ℤ, k < -((d + 1 : ℕ) : ℤ) → g.coeff k = 0) →
      ∀ k : ℤ, k < (-1 : ℤ) → (psi^[d] g).coeff k = 0 := by
    intro d
    induction d with
    | zero =>
      intro g hg k hk
      simpa using hg k (by omega)
    | succ d ih =>
      intro g hg k hk
      rw [Function.iterate_succ_apply]
      refine ih (psi g) ?_ k hk
      simpa using psi_pole_drop (d + 2) (by omega) g hg
  refine ⟨m - 1, hstep (m - 1) f ?_⟩
  intro k hk
  exact hm k (by omega)

private lemma gammaPS_coeff_zero (u : PowerSeries (ZMod 3)) :
    PowerSeries.coeff 0 (gammaPS 3 (2 : ℤ_[3]) u) = PowerSeries.coeff 0 u := by
  have hsub : PowerSeries.HasSubst (oneAddXPow 3 (2 : ℤ_[3]) - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by rw [oneAddXPow_three_two]; simp)
  rw [gammaPS, PowerSeries.coe_substAlgHom, PowerSeries.coeff_zero_eq_constantCoeff]
  change MvPowerSeries.constantCoeff (PowerSeries.subst (oneAddXPow 3 (2 : ℤ_[3]) - 1) u) = _
  rw [PowerSeries.constantCoeff_subst hsub]
  have hs0 : PowerSeries.constantCoeff (oneAddXPow 3 (2 : ℤ_[3]) - 1) = 0 := by
    rw [oneAddXPow_three_two]; simp
  rw [finsum_eq_single _ 0]
  · simp [PowerSeries.coeff_zero_eq_constantCoeff]
  · intro d hd
    have : MvPowerSeries.constantCoeff ((oneAddXPow 3 (2 : ℤ_[3]) - 1) ^ d) = 0 := by
      rw [map_pow]
      change (PowerSeries.constantCoeff (oneAddXPow 3 (2 : ℤ_[3]) - 1)) ^ d = 0
      rw [hs0, zero_pow hd]
    simp [this]

private lemma coeff_succ_X_mul_ps (u : PowerSeries (ZMod 3)) (n : ℕ) :
    PowerSeries.coeff (n + 1) (PowerSeries.X * u) = PowerSeries.coeff n u := by
  rw [show PowerSeries.X * u = PowerSeries.X ^ 1 * u by ring, PowerSeries.coeff_X_pow_mul']
  simp

private lemma coeff_C_two_X_mul (u : PowerSeries (ZMod 3)) (n : ℕ) :
    PowerSeries.coeff (n + 1) (2 * PowerSeries.X * u) = 2 * PowerSeries.coeff n u := by
  rw [show (2 : PowerSeries (ZMod 3)) = PowerSeries.C 2 from rfl, mul_assoc,
    PowerSeries.coeff_C_mul, coeff_succ_X_mul_ps]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_447286.main) := by
  intro hmain
  obtain ⟨f, hf⟩ := hmain 3 (by norm_num) twoUnit3 twoUnit3_topGen 1 (by norm_num)
  rw [Nat.cast_one] at hf
  have hgf : gamma 3 twoUnit3 (psi f) - psi f = -1 := by
    have := congrArg psi hf
    rw [psi_sub, psi_comm_gamma, psi_pi] at this
    exact this
  let g : LaurentSeries (ZMod 3) := -psi f
  have hgg : gamma 3 twoUnit3 g - g = 1 := by
    change gamma 3 twoUnit3 (-psi f) - (-psi f) = 1
    rw [map_neg]
    linear_combination -hgf
  obtain ⟨N, hN⟩ := psi_iter_pole_le_one g
  have hiter : ∀ k : ℕ, gamma 3 twoUnit3 (psi^[k] g) - psi^[k] g = 1 := by
    intro k
    induction k with
    | zero => simpa using hgg
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have := congrArg psi ih
      rw [psi_sub, psi_comm_gamma, psi_one] at this
      exact this
  let h : LaurentSeries (ZMod 3) := psi^[N] g
  have hh_eq : gamma 3 twoUnit3 h - h = 1 := hiter N
  let s : PowerSeries (ZMod 3) := PowerSeries.mk fun j => h.coeff ((j : ℤ) - 1)
  have hh_ps : h = HahnSeries.single (-1 : ℤ) (1 : ZMod 3) *
      HahnSeries.ofPowerSeries ℤ (ZMod 3) s := by
    ext k
    rw [HahnSeries.coeff_single_mul, one_mul, ofPowerSeries_coeff_int]
    by_cases hk : -1 ≤ k
    · rw [if_pos (by omega), PowerSeries.coeff_mk]
      congr 1; omega
    · rw [if_neg (by omega)]
      exact hN k (by omega)
  let π : LaurentSeries (ZMod 3) := HahnSeries.single 1 1
  have hpi_eq : π = HahnSeries.ofPowerSeries ℤ (ZMod 3) PowerSeries.X :=
    (HahnSeries.ofPowerSeries_X).symm
  have hgpi_eq : gamma 3 twoUnit3 π =
      HahnSeries.ofPowerSeries ℤ (ZMod 3) (2 * PowerSeries.X + PowerSeries.X ^ 2) := by
    rw [hpi_eq, gamma_ofPowerSeries, gammaPS_three_two_X]
    rfl
  have hmul : π * gamma 3 twoUnit3 π * (gamma 3 twoUnit3 h - h) = π * gamma 3 twoUnit3 π := by
    rw [hh_eq, mul_one]
  have hinv_pi : π * HahnSeries.single (-1 : ℤ) (1 : ZMod 3) = 1 := by
    simp [π, HahnSeries.single_mul_single]
  have hinv_gpi : gamma 3 twoUnit3 π * gamma 3 twoUnit3 (HahnSeries.single (-1 : ℤ) (1 : ZMod 3)) = 1 := by
    rw [← map_mul, hinv_pi, map_one]
  have hps_eq :
      HahnSeries.ofPowerSeries ℤ (ZMod 3) (PowerSeries.X * gammaPS 3 (2 : ℤ_[3]) s -
        (2 * PowerSeries.X + PowerSeries.X ^ 2) * s) =
      HahnSeries.ofPowerSeries ℤ (ZMod 3) (PowerSeries.X * (2 * PowerSeries.X + PowerSeries.X ^ 2)) := by
    have h1 : π * gamma 3 twoUnit3 π * gamma 3 twoUnit3 h =
        HahnSeries.ofPowerSeries ℤ (ZMod 3) (PowerSeries.X * gammaPS 3 (2 : ℤ_[3]) s) := by
      conv_lhs => rw [hh_ps]
      rw [map_mul, show π * gamma 3 twoUnit3 π *
          (gamma 3 twoUnit3 (HahnSeries.single (-1) 1) *
            gamma 3 twoUnit3 (HahnSeries.ofPowerSeries ℤ (ZMod 3) s)) =
          π * (gamma 3 twoUnit3 π * gamma 3 twoUnit3 (HahnSeries.single (-1) 1)) *
            gamma 3 twoUnit3 (HahnSeries.ofPowerSeries ℤ (ZMod 3) s) by ring,
        hinv_gpi, mul_one, gamma_ofPowerSeries, map_mul, ← hpi_eq]
    have h2 : π * gamma 3 twoUnit3 π * h =
        HahnSeries.ofPowerSeries ℤ (ZMod 3) ((2 * PowerSeries.X + PowerSeries.X ^ 2) * s) := by
      conv_lhs => rw [hh_ps]
      rw [show π * gamma 3 twoUnit3 π *
          (HahnSeries.single (-1) 1 * HahnSeries.ofPowerSeries ℤ (ZMod 3) s) =
          gamma 3 twoUnit3 π * (π * HahnSeries.single (-1) 1) *
            HahnSeries.ofPowerSeries ℤ (ZMod 3) s by ring,
        hinv_pi, mul_one, map_mul, ← hgpi_eq]
    have h3 : π * gamma 3 twoUnit3 π =
        HahnSeries.ofPowerSeries ℤ (ZMod 3) (PowerSeries.X * (2 * PowerSeries.X + PowerSeries.X ^ 2)) := by
      rw [map_mul, ← hpi_eq, ← hgpi_eq]
    rw [map_sub, ← h1, ← h2, ← h3, ← mul_sub]
    exact hmul
  have heq_ps :
      PowerSeries.X * gammaPS 3 (2 : ℤ_[3]) s -
        (2 * PowerSeries.X + PowerSeries.X ^ 2) * s =
      PowerSeries.X * (2 * PowerSeries.X + PowerSeries.X ^ 2) :=
    HahnSeries.ofPowerSeries_injective hps_eq
  have hs0 : PowerSeries.coeff 0 s = 0 := by
    have h1 := congrArg (PowerSeries.coeff 1) heq_ps
    rw [map_sub, coeff_succ_X_mul_ps _ 0, gammaPS_coeff_zero, add_mul, map_add,
      coeff_C_two_X_mul _ 0, PowerSeries.coeff_X_pow_mul'] at h1
    simp only [show ¬ (2 ≤ 1) by omega, ↓reduceIte, add_zero] at h1
    have hrhs : PowerSeries.coeff 1
        (PowerSeries.X * (2 * PowerSeries.X + PowerSeries.X ^ 2 : PowerSeries (ZMod 3))) = 0 := by
      rw [coeff_succ_X_mul_ps _ 0, map_add,
        show (2 : PowerSeries (ZMod 3)) = PowerSeries.C (2 : ZMod 3) from rfl,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
      simp
    rw [hrhs] at h1
    linear_combination -h1
  have hc1_gs : PowerSeries.coeff 1 (gammaPS 3 (2 : ℤ_[3]) s) =
      2 * PowerSeries.coeff 1 s := by
    let t : PowerSeries (ZMod 3) := PowerSeries.mk fun j => PowerSeries.coeff (j + 1) s
    have hst : s = PowerSeries.X * t := by
      ext n
      cases n with
      | zero =>
        rw [hs0, show PowerSeries.X * t = PowerSeries.X ^ 1 * t by ring,
          PowerSeries.coeff_X_pow_mul']
        simp
      | succ n =>
        rw [coeff_succ_X_mul_ps]
        simp [t, PowerSeries.coeff_mk]
    rw [hst, map_mul, gammaPS_three_two_X, add_mul, map_add,
      show PowerSeries.C (2 : ZMod 3) * PowerSeries.X * gammaPS 3 (2 : ℤ_[3]) t =
        2 * PowerSeries.X * gammaPS 3 (2 : ℤ_[3]) t from rfl,
      coeff_C_two_X_mul _ 0, gammaPS_coeff_zero, PowerSeries.coeff_X_pow_mul']
    simp [t, PowerSeries.coeff_mk]
  have h2 := congrArg (PowerSeries.coeff 2) heq_ps
  rw [map_sub, coeff_succ_X_mul_ps _ 1, hc1_gs, add_mul, map_add,
    coeff_C_two_X_mul _ 1, PowerSeries.coeff_X_pow_mul'] at h2
  simp only [le_refl, ↓reduceIte, Nat.sub_self, hs0, add_zero, sub_self] at h2
  have hrhs2 : PowerSeries.coeff 2
      (PowerSeries.X * (2 * PowerSeries.X + PowerSeries.X ^ 2 : PowerSeries (ZMod 3))) = 2 := by
    rw [coeff_succ_X_mul_ps _ 1, map_add,
      show (2 : PowerSeries (ZMod 3)) = PowerSeries.C (2 : ZMod 3) from rfl,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
    simp
  rw [hrhs2] at h2
  exact absurd h2 (by decide)
