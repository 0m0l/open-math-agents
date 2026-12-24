import OMAStatements.S_mo_288363
import Mathlib

namespace OMA_Helpers

lemma norm_bern (p : ℕ) [Fact p.Prime] (i : ℕ) (hi : i < p - 1) :
    padicNorm p (bernoulli i) ≤ 1 := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    have h := sum_bernoulli (i + 1)
    rw [Finset.sum_range_succ] at h
    have hc : padicNorm p (((i + 1).choose i : ℕ) : ℚ) = 1 := by
      rw [padicNorm.nat_eq_one_iff, Nat.choose_succ_self_right]
      intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    have h1 : padicNorm p (((i + 1).choose i : ℕ) * bernoulli i) ≤ 1 := by
      rw [eq_sub_of_add_eq' h]
      refine padicNorm.sub.trans (max_le ?_ ?_)
      · split_ifs <;> simp
      · refine padicNorm.sum_le' (fun k hk => ?_) zero_le_one
        have hk' := Finset.mem_range.mp hk
        rw [padicNorm.mul]
        exact mul_le_one₀ (padicNorm.of_nat _) (padicNorm.nonneg _) (ih k hk' (by omega))
    rwa [padicNorm.mul, hc, one_mul] at h1

lemma sum_mod (p : ℕ) [Fact p.Prime] :
    (p : ℤ) ∣ (∑ k ∈ Finset.range p, (k : ℤ) ^ (p - 1)) + 1 := by
  have hp := (Fact.out : p.Prime)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  have hm : m ≠ 0 := by rintro rfl; exact hp.ne_one rfl
  rw [Finset.sum_range_succ']
  have : ∀ k ∈ Finset.range m, (((k + 1 : ℕ) : ZMod (m + 1))) ^ (m + 1 - 1) = 1 := by
    intro k hk
    apply ZMod.pow_card_sub_one_eq_one
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have := Nat.le_of_dvd (by omega) hd
    have := Finset.mem_range.mp hk
    omega
  rw [Finset.sum_congr rfl this]
  have h0 : ((m + 1 : ℕ) : ZMod (m + 1)) = 0 := ZMod.natCast_self _
  push_cast at h0
  simp [hm, h0]

lemma norm_pB (p : ℕ) [Fact p.Prime] :
    padicNorm p ((p : ℚ) * bernoulli (p - 1) + 1) < 1 := by
  have hp := (Fact.out : p.Prime)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpn : padicNorm p (p : ℚ) < 1 := padicNorm.padicNorm_p_lt_one_of_prime
  have h := sum_range_pow p (p - 1)
  have e : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
  rw [Finset.sum_range_succ] at h
  have ec : ((p - 1 : ℕ) : ℚ) + 1 = p := by exact_mod_cast e
  have hl : bernoulli (p - 1) * ((p - 1 + 1).choose (p - 1) : ℕ) * (p : ℚ) ^ (p - 1 + 1 - (p - 1)) /
      (((p - 1 : ℕ) : ℚ) + 1) = p * bernoulli (p - 1) := by
    rw [ec, Nat.choose_succ_self_right, e, Nat.sub_sub_self hp.one_le]
    field_simp
  rw [hl] at h
  have h2 : (p : ℚ) * bernoulli (p - 1) + 1 =
      (((∑ k ∈ Finset.range p, (k : ℤ) ^ (p - 1)) + 1 : ℤ) : ℚ) -
      ∑ i ∈ Finset.range (p - 1), bernoulli i * ((p - 1 + 1).choose i : ℕ) *
        (p : ℚ) ^ (p - 1 + 1 - i) / (((p - 1 : ℕ) : ℚ) + 1) := by
    push_cast
    rw [h]; ring
  rw [h2]
  refine padicNorm.sub.trans_lt (max_lt ?_ ?_)
  · exact (padicNorm.int_lt_one_iff _).mpr (sum_mod p)
  · refine padicNorm.sum_lt' (fun k hk => ?_) zero_lt_one
    have hk' := Finset.mem_range.mp hk
    obtain ⟨j, hj⟩ : ∃ j, p - 1 + 1 - k = j + 2 := ⟨p - 2 - k, by omega⟩
    have : bernoulli k * ((p - 1 + 1).choose k : ℕ) *
        (p : ℚ) ^ (p - 1 + 1 - k) / (((p - 1 : ℕ) : ℚ) + 1) =
        bernoulli k * (((p - 1 + 1).choose k * p ^ j : ℕ) : ℚ) * p := by
      rw [ec, hj, div_eq_iff hp0]; push_cast; ring
    rw [this, padicNorm.mul, padicNorm.mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_left (padicNorm.nonneg _) ?_) hpn
    exact mul_le_one₀ (norm_bern p k hk') (padicNorm.nonneg _) (padicNorm.of_nat _)

lemma staudt (p : ℕ) [Fact p.Prime] :
    ¬ (p : ℤ) ∣ (bernoulli (p - 1)).num ∧ p ∣ (bernoulli (p - 1)).den := by
  have hp := (Fact.out : p.Prime)
  have h := norm_pB p
  set B := bernoulli (p - 1)
  have hB : B * B.den = B.num := Rat.mul_den_eq_num B
  have key : (p : ℤ) ∣ p * B.num + B.den := by
    rw [← padicNorm.int_lt_one_iff]
    have : ((p * B.num + B.den : ℤ) : ℚ) = (p * B + 1) * (B.den : ℕ) := by
      push_cast; rw [← hB]; ring
    rw [this, padicNorm.mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (padicNorm.nonneg _) (padicNorm.of_nat _)) h
  have hd : p ∣ B.den := by
    have := (dvd_add_right (Dvd.intro _ rfl)).mp key
    exact_mod_cast this
  refine ⟨fun hn => ?_, hd⟩
  have := Nat.dvd_gcd (Int.natCast_dvd.mp hn) hd
  rw [B.reduced.gcd_eq_one] at this
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

lemma dvd_coeff {R : Type} [CommRing R] (c : R) (f : PowerSeries R) :
    (∀ m, c ∣ PowerSeries.coeff m f) ↔ PowerSeries.C c ∣ f := by
  constructor
  · intro h
    choose g hg using h
    refine ⟨PowerSeries.mk g, ?_⟩
    ext m
    simp [hg]
  · rintro ⟨g, rfl⟩ m
    simp

lemma lift {R : Type} [CommRing R] (p n : ℕ) (hn : 1 ≤ n) (a : R) (h : (p : R) ∣ a - 1) :
    (p : R) ^ n ∣ a ^ (p ^ (n - 1)) - 1 := by
  have := dvd_sub_pow_of_dvd_sub h (n - 1)
  rwa [Nat.sub_add_cancel hn, one_pow] at this

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_288363.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp _
    have := Fact.mk hp
    obtain ⟨h1, h2⟩ := OMA_Helpers.staudt p
    refine ⟨h1, h2, ?_⟩
    obtain ⟨d, hd⟩ := h2
    refine ⟨-2 * ((p - 1 : ℕ) : ℤ) * d, (bernoulli (p - 1)).num, h1, ?_⟩
    have hdq : ((bernoulli (p - 1)).den : ℚ) = p * d := by exact_mod_cast hd
    conv_lhs => rw [← Rat.num_div_den (bernoulli (p - 1))]
    rw [div_div_eq_mul_div, hdq]
    push_cast
    ring
  · intro R _ p hp n hn
    refine ⟨fun a h => OMA_Helpers.lift p n hn a h, fun f h => ?_⟩
    have h' := (OMA_Helpers.dvd_coeff _ _).mp h
    rw [OMA_Helpers.dvd_coeff, map_pow, map_natCast]
    rw [map_natCast] at h'
    exact OMA_Helpers.lift p n hn f h'
  · intro p hp n hn
    have := Fact.mk hp
    have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have hc : Nat.totient (p ^ n) = p ^ (n - 1) * (p - 1) := Nat.totient_prime_pow hp hn
    refine ⟨?_, fun u => ?_⟩
    · rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, hc]
    · rw [← hc]; exact ZMod.pow_totient u
  · intro R _ p n E hE
    have hu : IsUnit E := by
      rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hE]
      exact isUnit_one
    obtain ⟨U, hU⟩ := hu.exists_right_inv
    refine ⟨U, hU, by rw [mul_comm]; exact hU, fun h => ?_⟩
    rw [OMA_Helpers.dvd_coeff] at h ⊢
    have : U - 1 = (E - 1) * (-U) := by linear_combination hU
    rw [this]
    exact Dvd.dvd.mul_right h _
