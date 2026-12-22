import OMAReductions.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R1_H1_R1
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

-- Reduction MathOverflow434111.restricted_prime_number_theorem.variants.even_subsequence.R1.H1.R1.H2.R1 of step MathOverflow434111.restricted_prime_number_theorem.variants.even_subsequence.R1.H1.R1.H2
-- Credit: @JJYYY-JJY

/-! Higher prime powers are negligible; the two hypotheses concern square roots on either side of the upper index. -/

namespace OMA.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R1_H1_R1_H2_R1

open MathOverflow434111 Filter Asymptotics
open scoped Topology Classical

private theorem primeCounting_nth (n : ℕ) :
    Nat.primeCounting (Nat.nth Nat.Prime n) = n + 1 := by
  unfold Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_succ]
  change Nat.primeCounting' (Nat.nth Nat.Prime n) + _ = _
  simp

private theorem nth_prime_upper : ∃ B > (0 : ℝ),
    ∀ᶠ n : ℕ in atTop, (Nat.nth Nat.Prime n : ℝ) ≤
      B * ((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) := by
  let B : ℝ := 2 / Real.log 2
  have hB : 0 < B := by dsimp [B]; positivity
  have hnT : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hpT : Tendsto (fun n : ℕ => (Nat.nth Nat.Prime n : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => by exact_mod_cast (Nat.add_two_le_nth_prime n).trans' (Nat.le_add_right n 2))
      tendsto_natCast_atTop_atTop
  have hlog := Real.isLittleO_log_id_atTop.bound (show 0 < Real.log 2 / 4 by positivity)
  refine ⟨4 * B, by positivity, ?_⟩
  filter_upwards [hpT.eventually hlog, hpT.eventually_ge_atTop 4,
    hnT.eventually_ge_atTop (2 * B)] with n hsmall hlarge hn
  let p : ℝ := Nat.nth Nat.Prime n
  have hp4 : 4 ≤ p := hlarge
  have hp : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have hsmall' : Real.log p ≤ Real.log 2 / 4 * p := by
    simpa [p, Real.norm_eq_abs, abs_of_pos hp, abs_of_pos (Real.log_pos hp1)] using hsmall
  have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogadd : Real.log (p + 1) ≤ p * Real.log 2 / 2 := calc
    Real.log (p + 1) ≤ Real.log (2 * p) := Real.log_le_log (by positivity) (by linarith)
    _ = Real.log 2 + Real.log p := Real.log_mul (by norm_num) hp.ne'
    _ ≤ p * Real.log 2 / 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hp4) hl2.le]
  have hcheb : (p * Real.log 2 - Real.log (p + 1)) / Real.log p ≤ (n : ℝ) + 1 := by
    simpa [p, primeCounting_nth] using Chebyshev.pi_ge (Nat.nth Nat.Prime n)
  have hlogp := Real.log_pos hp1
  have hearly : p ≤ B * ((n : ℝ) + 1) * Real.log p := by
    have hmul := (div_le_iff₀ hlogp).mp hcheb
    dsimp [B]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hl2]
    linarith
  have hl := Real.log_le_rpow_div hp.le (show (0 : ℝ) < 1 / 2 by norm_num)
  have hsq : p ^ (1 / 2 : ℝ) * p ^ (1 / 2 : ℝ) = p := by
    rw [← Real.rpow_add hp, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
  have hrpos := Real.rpow_pos_of_pos hp (1 / 2 : ℝ)
  have hnn : 0 ≤ (n : ℝ) + 1 := by positivity
  have hs : p ^ (1 / 2 : ℝ) ≤ 2 * B * ((n : ℝ) + 1) := by
    apply (mul_le_mul_iff_right₀ hrpos).mp
    rw [hsq]
    calc p ≤ B * ((n : ℝ) + 1) * Real.log p := hearly
      _ ≤ B * ((n : ℝ) + 1) * (p ^ (1 / 2 : ℝ) / (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hl (mul_nonneg hB.le hnn)
      _ = _ := by ring
  have hps : Real.log p ≤ 4 * Real.log ((n : ℝ) + 1) := by
    have hle : 2 * B * ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ (2 : ℕ) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hn) hnn]
    have hrl := Real.log_le_log hrpos (hs.trans hle)
    rw [Real.log_rpow hp, Real.log_pow] at hrl
    norm_num at hrl
    linarith
  calc p ≤ B * ((n : ℝ) + 1) * Real.log p := hearly
    _ ≤ B * ((n : ℝ) + 1) * (4 * Real.log ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hps (mul_nonneg hB.le hnn)
    _ = _ := by ring

private theorem strictMono_S : StrictMono S := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [S, S, Finset.sum_range_succ]
  have := Nat.add_two_le_nth_prime n
  omega

private theorem S_even_lower (k : ℕ) : k ^ 2 ≤ S (2 * k) := by
  have hsub : Finset.Ico k (2 * k) ⊆ Finset.range (2 * k) := by
    intro i hi
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
  calc k ^ 2 = ∑ _i ∈ Finset.Ico k (2 * k), k := by
        simp [Nat.card_Ico, show 2 * k - k = k by omega, pow_two]
    _ ≤ ∑ i ∈ Finset.Ico k (2 * k), Nat.nth Nat.Prime i := by
      apply Finset.sum_le_sum
      intro i hi
      exact (Finset.mem_Ico.mp hi).1.trans (Nat.le_add_right i 2 |>.trans (Nat.add_two_le_nth_prime i))
    _ ≤ S (2 * k) := Finset.sum_le_sum_of_subset hsub

private theorem S_even_growth : ∃ C > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
    (k : ℝ) ^ 2 ≤ (S (2 * k) : ℝ) ∧
    (S (2 * k) : ℝ) ≤ C * (k : ℝ) ^ 2 * Real.log k := by
  obtain ⟨B, hB, hb⟩ := nth_prime_upper
  obtain ⟨N, hN⟩ := eventually_atTop.mp hb
  refine ⟨16 * B, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max N 2)] with k hk
  have hk2 : 2 ≤ k := (le_max_right _ _).trans hk
  have hn : N ≤ 2 * k - 1 := by omega
  have hnum : (↑(2 * k - 1 : ℕ) : ℝ) + 1 = 2 * (k : ℝ) := by
    exact_mod_cast (show 2 * k - 1 + 1 = 2 * k by omega)
  have hlog : Real.log (2 * (k : ℝ)) ≤ 2 * Real.log k := by
    have hreal : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have h := Real.log_le_log (show 0 < 2 * (k : ℝ) by positivity)
      (show 2 * (k : ℝ) ≤ (k : ℝ) ^ (2 : ℕ) by
        nlinarith [mul_nonneg (sub_nonneg.mpr hreal) (Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have hsum : S (2 * k) ≤ (2 * k) * Nat.nth Nat.Prime (2 * k - 1) := by
    unfold S
    calc ∑ i ∈ Finset.range (2 * k), Nat.nth Nat.Prime i
        ≤ ∑ _i ∈ Finset.range (2 * k), Nat.nth Nat.Prime (2 * k - 1) := by
          apply Finset.sum_le_sum
          intro i hi
          exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by
            have := Finset.mem_range.mp hi
            omega)
      _ = _ := by simp
  refine ⟨by exact_mod_cast S_even_lower k, ?_⟩
  have hpn := hN _ hn
  rw [hnum] at hpn
  calc (S (2 * k) : ℝ) ≤ 2 * (k : ℝ) * (Nat.nth Nat.Prime (2 * k - 1) : ℝ) := by
        exact_mod_cast hsum
    _ ≤ 2 * (k : ℝ) * (B * (2 * (k : ℝ)) * Real.log (2 * (k : ℝ))) := by gcongr
    _ ≤ 2 * (k : ℝ) * (B * (2 * (k : ℝ)) * (2 * Real.log k)) := by gcongr
    _ ≤ _ := by
      have hklog : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
      rw [show 2 * (k : ℝ) * (B * (2 * (k : ℝ)) * (2 * Real.log k)) =
        8 * B * (k : ℝ) ^ 2 * Real.log k by ring]
      gcongr
      linarith

private theorem S_even_subpower {d : ℝ} (hd : 0 < d) : ∀ᶠ m : ℕ in atTop,
    (S (2 * m) : ℝ) ≤ (m : ℝ) ^ (2 + d) := by
  obtain ⟨C, hC, hg⟩ := S_even_growth
  have hl := (isLittleO_log_rpow_atTop hd).bound (inv_pos.mpr hC)
  have hl' := tendsto_natCast_atTop_atTop.eventually hl
  filter_upwards [hg, hl', eventually_ge_atTop 2] with m hm hlog hm2
  have hx : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hlog' : Real.log (m : ℝ) ≤ C⁻¹ * (m : ℝ) ^ d := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx.le),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _)] using hlog
  have hcancel : C * Real.log (m : ℝ) ≤ (m : ℝ) ^ d := by
    calc C * Real.log (m : ℝ) ≤ C * (C⁻¹ * (m : ℝ) ^ d) := by gcongr
      _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul]
  calc (S (2 * m) : ℝ) ≤ C * (m : ℝ) ^ 2 * Real.log m := hm.2
    _ = (m : ℝ) ^ 2 * (C * Real.log m) := by ring
    _ ≤ (m : ℝ) ^ 2 * (m : ℝ) ^ d := by gcongr
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity : 0 < (m : ℝ))]
      norm_num

private theorem S_even_coarse : ∀ᶠ m : ℕ in atTop,
    (S (2 * m) : ℝ) ≤ (m : ℝ) ^ (5 / 2 : ℝ) := by
  rw [← show (2 : ℝ) + 1 / 2 = 5 / 2 by norm_num]
  exact S_even_subpower (show (0 : ℝ) < 1 / 2 by norm_num)

private theorem high_power_box {m p a : ℕ} (hm : 2 ≤ m) (hp : 2 ≤ p) (ha : 3 ≤ a)
    (hpow : ((p ^ a : ℕ) : ℝ) ≤ (m : ℝ) ^ (5 / 2 : ℝ)) :
    (p : ℝ) ≤ (m : ℝ) ^ (5 / 6 : ℝ) ∧
      (a : ℝ) ≤ (5 / 2 / Real.log 2) * Real.log m := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hp3a : (p : ℝ) ^ (3 : ℕ) ≤ ((p ^ a : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < p) ha
  have hp3 := hp3a.trans hpow
  have heq : ((m : ℝ) ^ (5 / 6 : ℝ)) ^ (3 : ℕ) = (m : ℝ) ^ (5 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hmpos.le]
    norm_num
  have htwoa : (2 : ℝ) ^ a ≤ ((p ^ a : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_left hp a
  have htwo := htwoa.trans hpow
  have hlog := Real.log_le_log (show 0 < (2 : ℝ) ^ a by positivity) htwo
  rw [Real.log_pow, Real.log_rpow hmpos] at hlog
  refine ⟨le_of_not_gt fun ht => (not_lt_of_ge hp3) ?_, ?_⟩
  · rw [← heq]
    exact pow_lt_pow_left₀ ht (Real.rpow_nonneg hmpos.le _) (by decide)
  · rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
    exact hlog

private theorem higher_count_upper : ∃ K > (0 : ℝ), ∀ᶠ m : ℕ in atTop,
    (((Finset.Icc 1 m).filter
      (fun k => ∃ p a : ℕ, p.Prime ∧ 3 ≤ a ∧ p ^ a = S (2 * k))).card : ℝ) ≤ K * (m : ℝ) ^ (5 / 6 : ℝ) * Real.log m := by
  classical
  let D : ℝ := 5 / 2 / Real.log 2
  have hD : 0 < D := by dsimp [D]; positivity
  have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨2 * (D + (Real.log 2)⁻¹), by positivity, ?_⟩
  filter_upwards [S_even_coarse, eventually_ge_atTop 2] with m hm hm2
  let Q : ℝ := (m : ℝ) ^ (5 / 6 : ℝ)
  let T : ℝ := D * Real.log (m : ℝ)
  let ixs := (Finset.Icc 1 m).filter fun k => ∃ p a : ℕ, p.Prime ∧ 3 ≤ a ∧ p ^ a = S (2 * k)
  let box := (Finset.range (⌊Q⌋₊ + 1)) ×ˢ (Finset.range (⌊T⌋₊ + 1))
  have hi : Function.Injective (fun k : ℕ => S (2 * k)) :=
    strictMono_S.injective.comp (fun a b h => by omega)
  have hsub : ixs.image (fun k => S (2 * k)) ⊆ box.image (fun q => q.1 ^ q.2) := by
    intro n hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hk, p, a, hp, ha, hpa⟩ := Finset.mem_filter.mp hk
    have hkm := (Finset.mem_Icc.mp hk).2
    have hS : (S (2 * k) : ℝ) ≤ (S (2 * m) : ℝ) := by
      exact_mod_cast strictMono_S.monotone (Nat.mul_le_mul_left 2 hkm)
    obtain ⟨hpb, hab⟩ := high_power_box hm2 hp.two_le ha (by simpa [hpa] using hS.trans hm)
    exact Finset.mem_image.mpr ⟨(p, a), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hpb)),
       Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hab))⟩, hpa⟩
  have hc : ((Finset.Icc 1 m).filter
      (fun k => ∃ p a : ℕ, p.Prime ∧ 3 ≤ a ∧ p ^ a = S (2 * k))).card ≤ (⌊Q⌋₊ + 1) * (⌊T⌋₊ + 1) := by
    change ixs.card ≤ _
    rw [← Finset.card_image_of_injective ixs hi]
    calc _ ≤ (box.image (fun q => q.1 ^ q.2)).card := Finset.card_le_card hsub
      _ ≤ box.card := Finset.card_image_le
      _ = _ := by simp [box]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hf : 1 ≤ Q := Real.one_le_rpow hm1 (by norm_num)
  have hlog := (Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ m by exact_mod_cast hm2))
  have hg : 1 ≤ (Real.log 2)⁻¹ * Real.log m := by
    rwa [inv_mul_eq_div, le_div_iff₀ hl2, one_mul]
  have hT : 0 ≤ T := mul_nonneg hD.le (Real.log_nonneg hm1)
  have hQ : (↑⌊Q⌋₊ : ℝ) + 1 ≤ 2 * Q := by linarith [Nat.floor_le (zero_le_one.trans hf)]
  have hT' : (↑⌊T⌋₊ : ℝ) + 1 ≤ (D + (Real.log 2)⁻¹) * Real.log m := by
    rw [add_mul]
    change (↑⌊T⌋₊ : ℝ) + 1 ≤ T + _
    exact add_le_add (Nat.floor_le hT) hg
  calc (((Finset.Icc 1 m).filter
      (fun k => ∃ p a : ℕ, p.Prime ∧ 3 ≤ a ∧ p ^ a = S (2 * k))).card : ℝ) ≤ (↑⌊Q⌋₊ + 1) * (↑⌊T⌋₊ + 1) := by exact_mod_cast hc
    _ ≤ (2 * Q) * ((D + (Real.log 2)⁻¹) * Real.log m) := by gcongr
    _ = _ := by ring

private theorem higher_compare :
    (fun x : ℝ => x ^ (5 / 6 : ℝ) * Real.log x) =o[atTop]
      (fun x => x / Real.log x) := by
  have hlog := (isLittleO_log_rpow_rpow_atTop 2 (show (0 : ℝ) < 1 / 6 by norm_num)).tendsto_div_nhds_zero
  apply (isLittleO_iff_tendsto' ?_).mpr
  · apply hlog.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx' : 0 < x := by linarith
    have hxpow := Real.rpow_pos_of_pos hx' (1 / 6 : ℝ)
    have hxl := Real.log_pos hx
    rw [Real.rpow_two]
    have hprod : x ^ (5 / 6 : ℝ) * x ^ (1 / 6 : ℝ) = x := by
      rw [← Real.rpow_add hx', show (5 / 6 : ℝ) + 1 / 6 = 1 by norm_num, Real.rpow_one]
    field_simp [hx'.ne', hxpow.ne', hxl.ne']
    linear_combination -hprod
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hpos : 0 < x / Real.log x := div_pos (by linarith) (Real.log_pos hx)
    exact fun he => False.elim (hpos.ne' he)

private theorem higher_count_negligible :
    (fun m : ℕ => (((Finset.Icc 1 m).filter
      (fun k => ∃ p a : ℕ, p.Prime ∧ 3 ≤ a ∧ p ^ a = S (2 * k))).card : ℝ)) =o[atTop]
      (fun m => (m : ℝ) / Real.log m) := by
  obtain ⟨K, hK, h⟩ := higher_count_upper
  have hb : (fun m : ℕ => (((Finset.Icc 1 m).filter
      (fun k => ∃ p a : ℕ, p.Prime ∧ 3 ≤ a ∧ p ^ a = S (2 * k))).card : ℝ)) =O[atTop]
      (fun m => (m : ℝ) ^ (5 / 6 : ℝ) * Real.log m) := by
    refine (IsBigOWith.of_bound (c := K) ?_).isBigO
    filter_upwards [h, eventually_ge_atTop 2] with m hm hm2
    have hlog : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
    rwa [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hlog),
      ← mul_assoc]
  exact hb.trans_isLittleO (higher_compare.comp_tendsto tendsto_natCast_atTop_atTop)

private theorem three_way_bound (m : ℕ) :
    ((Finset.Icc 1 m).filter (fun k =>
      IsPrimePow (S (2 * k)) ∧ ¬ (S (2 * k)).Prime ∧ (S (2 * k)) % 3 = 1)).card ≤
      ((Finset.Icc 1 m).filter (fun k => ∃ p : ℕ, p.Prime ∧ p ≤ m ∧ p ^ 2 = S (2 * k))).card +
      ((Finset.Icc 1 m).filter (fun k => ∃ p : ℕ, p.Prime ∧ m < p ∧ p ^ 2 = S (2 * k))).card +
      ((Finset.Icc 1 m).filter
      (fun k => ∃ p a : ℕ, p.Prime ∧ 3 ≤ a ∧ p ^ a = S (2 * k))).card := by
  let I := Finset.Icc 1 m
  let small := I.filter (fun k => ∃ p : ℕ, p.Prime ∧ p ≤ m ∧ p ^ 2 = S (2 * k))
  let large := I.filter (fun k => ∃ p : ℕ, p.Prime ∧ m < p ∧ p ^ 2 = S (2 * k))
  let higher := I.filter (fun k => ∃ p a : ℕ, p.Prime ∧ 3 ≤ a ∧ p ^ a = S (2 * k))
  have hsub : (I.filter (fun k =>
      IsPrimePow (S (2 * k)) ∧ ¬ (S (2 * k)).Prime ∧ (S (2 * k)) % 3 = 1)) ⊆
      small ∪ large ∪ higher := by
    intro k hk
    obtain ⟨hki, hpow, hnonprime, _⟩ := Finset.mem_filter.mp hk
    obtain ⟨p, a, hprime, hapos, hpa⟩ := (isPrimePow_nat_iff _).mp hpow
    by_cases h : 3 ≤ a
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hki, p, a, hprime, h, hpa⟩))
    have ha : a = 2 := by
      by_contra hne
      have ha1 : a = 1 := by omega
      rw [ha1, pow_one] at hpa
      exact hnonprime (hpa ▸ hprime)
    rw [ha] at hpa
    apply Finset.mem_union.mpr
    left
    apply Finset.mem_union.mpr
    by_cases hpm : p ≤ m
    · exact Or.inl (Finset.mem_filter.mpr ⟨hki, p, hprime, hpm, hpa⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hki, p, hprime, lt_of_not_ge hpm, hpa⟩)
  calc _ ≤ (small ∪ large ∪ higher).card := Finset.card_le_card hsub
    _ ≤ (small ∪ large).card + higher.card := Finset.card_union_le _ _
    _ ≤ small.card + large.card + higher.card := Nat.add_le_add_right (Finset.card_union_le _ _) _

/-- The count of square hits whose prime root is at most the upper index. -/
def H1 : Prop :=
  (fun m : ℕ => (((Finset.Icc 1 m).filter
    (fun k => ∃ p : ℕ, p.Prime ∧ p ≤ m ∧ p ^ 2 = S (2 * k))).card : ℝ))
    =o[atTop] (fun m : ℕ => (m : ℝ) / (2 * Real.log m))

/-- The count of square hits whose prime root exceeds the upper index. -/
def H2 : Prop :=
  (fun m : ℕ => (((Finset.Icc 1 m).filter
    (fun k => ∃ p : ℕ, p.Prime ∧ m < p ∧ p ^ 2 = S (2 * k))).card : ℝ))
    =o[atTop] (fun m : ℕ => (m : ℝ) / (2 * Real.log m))

theorem main : H1 → H2 → OMA.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R1_H1_R1.H2 := by
  intro hsmall hlarge
  unfold H1 at hsmall
  unfold H2 at hlarge
  unfold OMA.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R1_H1_R1.H2
  have hhigh : (fun m : ℕ => (((Finset.Icc 1 m).filter
      (fun k => ∃ p a : ℕ, p.Prime ∧ 3 ≤ a ∧ p ^ a = S (2 * k))).card : ℝ)) =o[atTop]
      (fun m : ℕ => (m : ℝ) / (2 * Real.log m)) := by
    refine (higher_count_negligible.const_mul_right (show (1 / 2 : ℝ) ≠ 0 by norm_num)).congr'
      EventuallyEq.rfl ?_
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hm1 : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    have hlog := (Real.log_pos hm1).ne'
    field_simp
  refine (IsBigO.of_bound' (Eventually.of_forall fun m => ?_)).trans_isLittleO ((hsmall.add hlarge).add hhigh)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact (by exact_mod_cast three_way_bound m : (_ : ℝ) ≤ _).trans (Real.le_norm_self _)

end OMA.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R1_H1_R1_H2_R1
