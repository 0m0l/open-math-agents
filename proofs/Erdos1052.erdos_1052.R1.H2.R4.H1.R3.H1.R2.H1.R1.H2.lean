-- Credit: @longvvy
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3_H1_R2_H1_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
A minimal exponent `2^s * u` with `p ∣ 1 + 2^(2^s * u)` together with `p ∣ 1 + 2^a`
(where `a = v₂(n)` for a unitary perfect number `n`) forces `a = 2^s * v` with `v` odd,
hence `(2^(2^s) + 1) ∣ (1 + 2^a) ∣ 2 * n`, and by oddness `(2^(2^s) + 1) ∣ n`.
-/

namespace Erdos1052FermatDiv

private lemma odd_pow_add_one_dvd (b : ℕ) :
    ∀ k : ℕ, (b + 1) ∣ (b ^ (2 * k + 1) + 1)
  | 0 => by simp
  | k + 1 => by
    have ih := odd_pow_add_one_dvd b k
    rw [← Int.natCast_dvd_natCast] at ih ⊢
    push_cast at ih ⊢
    have hsplit : ((b : ℤ) ^ (2 * (k + 1) + 1) + 1) =
        (b : ℤ) ^ 2 * ((b : ℤ) ^ (2 * k + 1) + 1) - ((b : ℤ) + 1) * ((b : ℤ) - 1) := by ring
    rw [hsplit]
    exact dvd_sub (dvd_mul_of_dvd_right ih _) (dvd_mul_right _ _)

private def unitaryDivisors (n : ℕ) : Finset ℕ :=
  {d ∈ Finset.Icc 1 n | d ∣ n ∧ d.Coprime (n / d)}

private lemma sum_unitaryDivisors_eq_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∑ d ∈ unitaryDivisors n, d = 2 * n := by
  have hpos : 0 < n := hn.2
  have hn_notin : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  have hunion : unitaryDivisors n = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [unitaryDivisors, Erdos1052.properUnitaryDivisors, Finset.mem_insert,
      Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, hle⟩, hdvd, hcop⟩
      by_cases hdn : d = n
      · exact Or.inl hdn
      · exact Or.inr ⟨⟨h1, lt_of_le_of_ne hle hdn⟩, hdvd, hcop⟩
    · rintro (hdn | ⟨⟨h1, hlt⟩, hdvd, hcop⟩)
      · rw [hdn]
        exact ⟨⟨hpos, le_rfl⟩, dvd_refl n, by rw [Nat.div_self hpos]; exact Nat.coprime_one_right n⟩
      · exact ⟨⟨h1, le_of_lt hlt⟩, hdvd, hcop⟩
  rw [hunion, Finset.sum_insert hn_notin, hn.1, two_mul]

private lemma one_add_two_pow_dvd_two_mul {n a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : a = n.factorization 2) (ha_pos : 0 < a) :
    (1 + 2 ^ a) ∣ 2 * n := by
  have hn_pos : 0 < n := hn.2
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have h2a_dvd : 2 ^ a ∣ n := by
    rw [ha]
    exact Nat.ordProj_dvd n 2
  set m := n / 2 ^ a
  have hnm : n = 2 ^ a * m := (Nat.mul_div_cancel' h2a_dvd).symm
  have hm_pos : 0 < m := by
    by_contra h
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h
    rw [hm0, mul_zero] at hnm
    exact hn_ne hnm
  have h2_ndvd_m : ¬ 2 ∣ m := by
    intro h2m
    have h2a1 : 2 ^ (a + 1) ∣ n := by
      rcases h2m with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [hnm, hk, pow_succ]
      ring
    have hle : a + 1 ≤ n.factorization 2 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn_ne).mp h2a1
    omega
  have hcop_2m : Nat.Coprime 2 m :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2_ndvd_m
  have hcop_2am : Nat.Coprime (2 ^ a) m := hcop_2m.pow_left a
  let S₁ : Finset ℕ := unitaryDivisors m
  let S₂ : Finset ℕ := S₁.image (fun d => 2 ^ a * d)
  have h2a_pos : 0 < 2 ^ a := by positivity
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    rcases Finset.mem_image.mp hd2 with ⟨k, _, rfl⟩
    have hdvd_m : 2 ^ a * k ∣ m := (Finset.mem_filter.mp hd1).2.1
    have h2_dvd_2a : 2 ∣ 2 ^ a := dvd_pow_self 2 ha_pos.ne'
    exact h2_ndvd_m (dvd_trans (dvd_mul_of_dvd_left h2_dvd_2a k) hdvd_m)
  have hunion : unitaryDivisors n = S₁ ∪ S₂ := by
    ext d
    simp only [unitaryDivisors, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc,
      S₁, S₂, Finset.mem_image]
    constructor
    · rintro ⟨⟨hd1, hdn⟩, hd_dvd, hd_cop⟩
      by_cases h2d : 2 ∣ d
      · -- Since 2 ∣ d and gcd(d, n/d) = 1, 2 ∤ n/d, hence 2^a ∣ d
        have h2_ndvd_q : ¬ 2 ∣ (n / d) := by
          intro h2q
          have h2g : 2 ∣ Nat.gcd d (n / d) := Nat.dvd_gcd h2d h2q
          rw [hd_cop] at h2g
          omega
        have hcop_2q : Nat.Coprime (2 ^ a) (n / d) :=
          ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2_ndvd_q).pow_left a
        have h2a_dvd_d : 2 ^ a ∣ d := by
          have : 2 ^ a ∣ d * (n / d) := by rwa [Nat.mul_div_cancel' hd_dvd]
          exact hcop_2q.dvd_of_dvd_mul_right this
        obtain ⟨k, rfl⟩ := h2a_dvd_d
        have hk_dvd : k ∣ m := by
          have : 2 ^ a * k ∣ 2 ^ a * m := hnm ▸ hd_dvd
          exact (Nat.mul_dvd_mul_iff_left h2a_pos).mp this
        have hk_pos : 1 ≤ k := by
          by_contra h
          have hk0 : k = 0 := by omega
          rw [hk0, mul_zero] at hd1
          omega
        have hk_le : k ≤ m := Nat.le_of_dvd hm_pos hk_dvd
        have hdiv_eq : n / (2 ^ a * k) = m / k := by
          rw [hnm, Nat.mul_div_mul_left m k h2a_pos]
        have hk_cop : k.Coprime (m / k) := by
          rw [← hdiv_eq]
          exact hd_cop.coprime_mul_left
        exact Or.inr ⟨k, ⟨⟨hk_pos, hk_le⟩, hk_dvd, hk_cop⟩, rfl⟩
      · -- 2 ∤ d, so d is coprime to 2^a and divides m
        have hcop_2ad : Nat.Coprime (2 ^ a) d :=
          ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2d).pow_left a
        have hd_dvd_m : d ∣ m := hcop_2ad.symm.dvd_of_dvd_mul_left (hnm ▸ hd_dvd)
        have hd_le_m : d ≤ m := Nat.le_of_dvd hm_pos hd_dvd_m
        have hdiv_eq : n / d = 2 ^ a * (m / d) := by
          rw [hnm, Nat.mul_div_assoc _ hd_dvd_m]
        have hd_cop_m : d.Coprime (m / d) := by
          rw [hdiv_eq] at hd_cop
          exact hd_cop.coprime_mul_left_right
        exact Or.inl ⟨⟨hd1, hd_le_m⟩, hd_dvd_m, hd_cop_m⟩
    · rintro (⟨⟨hd1, hdm⟩, hd_dvd_m, hd_cop_m⟩ | ⟨k, ⟨⟨hk1, hkm⟩, hk_dvd_m, hk_cop_m⟩, rfl⟩)
      · have hd_dvd_n : d ∣ n := hnm ▸ dvd_mul_of_dvd_right hd_dvd_m (2 ^ a)
        have hdiv_eq : n / d = 2 ^ a * (m / d) := by rw [hnm, Nat.mul_div_assoc _ hd_dvd_m]
        have hcop_d2a : d.Coprime (2 ^ a) := (hcop_2am.coprime_dvd_right hd_dvd_m).symm
        refine ⟨⟨hd1, Nat.le_of_dvd hn_pos hd_dvd_n⟩, hd_dvd_n, ?_⟩
        rw [hdiv_eq]
        exact hcop_d2a.mul_right hd_cop_m
      · have hd_dvd_n : 2 ^ a * k ∣ n := hnm ▸ mul_dvd_mul_left (2 ^ a) hk_dvd_m
        have hdiv_eq : n / (2 ^ a * k) = m / k := by rw [hnm, Nat.mul_div_mul_left m k h2a_pos]
        have hcop_2aq : (2 ^ a).Coprime (m / k) := hcop_2am.coprime_dvd_right (Nat.div_dvd_of_dvd hk_dvd_m)
        refine ⟨⟨Nat.mul_pos h2a_pos hk1, Nat.le_of_dvd hn_pos hd_dvd_n⟩, hd_dvd_n, ?_⟩
        rw [hdiv_eq]
        exact hcop_2aq.mul_left hk_cop_m
  have hsum : 2 * n = (1 + 2 ^ a) * ∑ d ∈ S₁, d := by
    rw [← sum_unitaryDivisors_eq_two_mul hn, hunion, Finset.sum_union hdisj]
    have hS2 : ∑ d ∈ S₂, d = 2 ^ a * ∑ d ∈ S₁, d := by
      rw [Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left h2a_pos h),
        ← Finset.mul_sum]
    rw [hS2]
    ring
  exact ⟨∑ d ∈ S₁, d, hsum⟩

private theorem solve_H2 :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3_H1_R2_H1_R1.H2 := by
  intro n p a s u hn hp hp2 ha hpa hu hpu hmin
  have hp_gt2 : 2 < p := lt_of_le_of_ne hp.two_le hp2.symm
  -- Convert divisibilities into ZMod p equalities
  have hz_pow_eq_neg1 : ∀ k : ℕ, p ∣ 1 + 2 ^ k ↔ (2 : ZMod p) ^ k = -1 := fun k => by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    constructor
    · intro h; linear_combination h
    · intro h; linear_combination h
  have hzu : (2 : ZMod p) ^ (2 ^ s * u) = -1 := (hz_pow_eq_neg1 _).mp hpu
  have hza : (2 : ZMod p) ^ a = -1 := (hz_pow_eq_neg1 _).mp hpa
  -- Euclidean division of a by m = 2^s * u
  set m := 2 ^ s * u
  have hu_pos : 0 < u := by
    rcases hu with ⟨k, rfl⟩
    omega
  have hm_pos : 0 < m := Nat.mul_pos (by positivity) hu_pos
  set q := a / m
  set r := a % m
  have hr_lt : r < m := Nat.mod_lt a hm_pos
  have ha_eq : a = m * q + r := (Nat.div_add_mod a m).symm
  have hza_split : ((-1 : ZMod p) ^ q) * (2 : ZMod p) ^ r = -1 := by
    calc ((-1 : ZMod p) ^ q) * (2 : ZMod p) ^ r
        = ((2 : ZMod p) ^ m) ^ q * (2 : ZMod p) ^ r := by rw [hzu]
      _ = (2 : ZMod p) ^ (m * q + r) := by rw [← pow_mul, ← pow_add]
      _ = (2 : ZMod p) ^ a := by rw [← ha_eq]
      _ = -1 := hza
  have hq_odd : Odd q := by
    by_contra hnot
    rw [Nat.not_odd_iff_even] at hnot
    have hpow : (-1 : ZMod p) ^ q = 1 := hnot.neg_one_pow
    rw [hpow, one_mul] at hza_split
    exact hmin r hr_lt ((hz_pow_eq_neg1 r).mpr hza_split)
  have hr_zero : r = 0 := by
    by_contra hr_ne
    have hpow : (-1 : ZMod p) ^ q = -1 := hq_odd.neg_one_pow
    rw [hpow] at hza_split
    have hxr : (2 : ZMod p) ^ r = 1 := by linear_combination -hza_split
    have hmr_lt : m - r < m := by omega
    have hxmr : (2 : ZMod p) ^ (m - r) = -1 := by
      have h1 : (2 : ZMod p) ^ (m - r) * (2 : ZMod p) ^ r = -1 := by
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt hr_lt), hzu]
      rwa [hxr, mul_one] at h1
    exact hmin (m - r) hmr_lt ((hz_pow_eq_neg1 (m - r)).mpr hxmr)
  -- Hence a = 2^s * v with v = u * q odd
  have hv_odd : Odd (u * q) := hu.mul hq_odd
  have ha_mul : a = 2 ^ s * (u * q) := by
    rw [ha_eq, hr_zero, add_zero]
    simp only [m]
    ring
  -- Step 2: (2^(2^s) + 1) ∣ (1 + 2^a)
  have hdvd1 : (2 ^ (2 ^ s) + 1) ∣ (1 + 2 ^ a) := by
    rcases hv_odd with ⟨k, hk⟩
    rw [ha_mul, hk, pow_mul, add_comm 1]
    exact odd_pow_add_one_dvd (2 ^ (2 ^ s)) k
  -- Step 3: (1 + 2^a) ∣ 2 * n
  have ha_pos : 0 < a := by
    by_contra ha0
    have ha_zero : a = 0 := by omega
    rw [ha_zero] at hpa
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hpa
    omega
  have hdvd2 : (1 + 2 ^ a) ∣ 2 * n := one_add_two_pow_dvd_two_mul hn ha ha_pos
  have hdvd_2n : (2 ^ (2 ^ s) + 1) ∣ 2 * n := dvd_trans hdvd1 hdvd2
  -- Step 4: 2^(2^s) + 1 is odd, hence coprime to 2, so it divides n
  have h2_ndvd : ¬ 2 ∣ (2 ^ (2 ^ s) + 1) := by
    have h2s_pos : 0 < 2 ^ s := by positivity
    have h2_dvd : 2 ∣ 2 ^ (2 ^ s) := dvd_pow_self 2 h2s_pos.ne'
    intro h
    have h1 : 2 ∣ 1 := (Nat.dvd_add_right h2_dvd).mp h
    omega
  have hcop : Nat.Coprime (2 ^ (2 ^ s) + 1) 2 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2_ndvd).symm
  exact hcop.dvd_of_dvd_mul_left hdvd_2n

end Erdos1052FermatDiv

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3_H1_R2_H1_R1.H2 :=
  Erdos1052FermatDiv.solve_H2
