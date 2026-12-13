import OMAReductions.R_Erdos396_erdos_396_R4_H2_R6_H2_R1

-- Proof of Erdos396.erdos_396.R4.H2.R6.H2.R1.H1
-- Credit: @TheBarLab

/-!
# Proof of Medium-Prime `(2/3)^R` Base-`p` Cofactor-Digit Sieve (`R4.H2.R6.H2.R1.H1`)
-/

namespace OMA.R_Erdos396_R4_H2_R6_H2_R1_H1Helper


open Finset
open scoped BigOperators

lemma card_small_digits (p : ℕ) (hp : 3 ≤ p) :
    ∀ R : ℕ,
      ((Finset.range (p ^ R)).filter (fun x => ∀ r < R, 2 * ((x / p ^ r) % p) < p)).card =
        ((p + 1) / 2) ^ R := by
  intro R
  induction R with
  | zero => simp
  | succ R ih =>
    let S := (Finset.range (p ^ R)).filter (fun x => ∀ r < R, 2 * ((x / p ^ r) % p) < p)
    let T := (Finset.range (p ^ (R + 1))).filter
      (fun x => ∀ r < R + 1, 2 * ((x / p ^ r) % p) < p)
    let D := Finset.range ((p + 1) / 2)
    let f : ℕ × ℕ → ℕ := fun dy => dy.1 + p * dy.2
    have hbij : T = (D ×ˢ S).image f := by
      ext x
      simp only [T, D, S, f, Finset.mem_filter, Finset.mem_range, Finset.mem_image,
        Finset.mem_product]
      constructor
      · rintro ⟨hx_lt, hdig⟩
        refine ⟨(x % p, x / p), ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
        · have h0 := hdig 0 (Nat.zero_lt_succ R)
          rw [pow_zero, Nat.div_one] at h0
          omega
        · rw [pow_succ'] at hx_lt
          exact Nat.div_lt_of_lt_mul hx_lt
        · intro r hr
          have hr1 := hdig (r + 1) (Nat.succ_lt_succ hr)
          rwa [pow_succ', ← Nat.div_div_eq_div_mul] at hr1
        · dsimp only; have := Nat.div_add_mod x p; omega
      · rintro ⟨⟨d, y⟩, ⟨hd, hy_lt, hydig⟩, rfl⟩
        have hdp : d < p := by omega
        have hmod : (d + p * y) % p = d := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hdp]
        have hdiv : (d + p * y) / p = y := by
          rw [Nat.add_mul_div_left _ _ (by omega : 0 < p), Nat.div_eq_of_lt hdp, zero_add]
        refine ⟨?_, ?_⟩
        · rw [pow_succ']
          have hy1 : y + 1 ≤ p ^ R := hy_lt
          have hm : p * (y + 1) ≤ p * p ^ R := Nat.mul_le_mul_left p hy1
          dsimp only; nlinarith
        · intro r hr
          cases r with
          | zero =>
            rw [pow_zero, Nat.div_one, hmod]; omega
          | succ r' =>
            rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
            exact hydig r' (Nat.lt_of_succ_lt_succ hr)
    have hinj : Set.InjOn f ((D ×ˢ S : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      rintro ⟨d1, y1⟩ h1 ⟨d2, y2⟩ h2 heq
      have hd1 : d1 < p := by
        have := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_coe.mp h1)).1; omega
      have hd2 : d2 < p := by
        have := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_coe.mp h2)).1; omega
      dsimp [f] at heq
      have hmod1 : (d1 + p * y1) % p = d1 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd1]
      have hmod2 : (d2 + p * y2) % p = d2 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd2]
      have hd_eq : d1 = d2 := by rw [← hmod1, heq, hmod2]
      have hy_eq : y1 = y2 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) (by omega)
      exact Prod.ext hd_eq hy_eq
    change T.card = ((p + 1) / 2) ^ (R + 1)
    rw [hbij, Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range, ih, pow_succ']

lemma mod_pow_div_mod {p R r a : ℕ} (hr : r < R) :
    ((a % p ^ R) / p ^ r) % p = (a / p ^ r) % p := by
  by_cases hp0 : p = 0
  · subst hp0; simp [Nat.zero_pow (by omega : 0 < R)]
  · have hmul : p ^ R = p ^ r * (p * p ^ (R - 1 - r)) := by
      rw [← pow_succ', ← pow_add]
      congr 1; omega
    have ha : a = p ^ R * (a / p ^ R) + a % p ^ R := (Nat.div_add_mod a (p ^ R)).symm
    have hdiv : a / p ^ r = p * (p ^ (R - 1 - r) * (a / p ^ R)) + (a % p ^ R) / p ^ r := by
      have h1 : p ^ R * (a / p ^ R) = p ^ r * (p * (p ^ (R - 1 - r) * (a / p ^ R))) := by
        rw [hmul]; ring
      conv_lhs => rw [ha, h1]
      rw [Nat.mul_add_div (Nat.pos_of_ne_zero (pow_ne_zero r hp0))]
    rw [hdiv, Nat.mul_add_mod]

lemma card_filter_mod_eq_le (T q r : ℕ) :
    ((Finset.range T).filter (fun t => t % q = r)).card ≤ T / q + 1 := by
  let f : ℕ → ℕ := fun t => t / q
  have hinj : Set.InjOn f (((Finset.range T).filter (fun t => t % q = r)) : Set ℕ) := by
    intro a ha b hb hab
    have ha_mod : a % q = r := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
    have hb_mod : b % q = r := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
    have ha_eq := Nat.div_add_mod a q
    have hb_eq := Nat.div_add_mod b q
    change a / q = b / q at hab
    rw [← ha_eq, ← hb_eq, hab, ha_mod, hb_mod]
  have himg : ((Finset.range T).filter (fun t => t % q = r)).image f ⊆ Finset.range (T / q + 1) := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    have htT : t < T := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
    have hle : t / q ≤ T / q := Nat.div_le_div_right htT.le
    exact Finset.mem_range.mpr (by dsimp [f]; omega)
  calc
    ((Finset.range T).filter (fun t => t % q = r)).card
        = (((Finset.range T).filter (fun t => t % q = r)).image f).card :=
          (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (T / q + 1)).card := Finset.card_le_card himg
    _ = T / q + 1 := Finset.card_range _

lemma card_bad_pair_le {T M p R c : ℕ} (hp3 : 3 ≤ p) (hcop : Nat.Coprime M p) (hcM : c < M) :
    ((Finset.range T).filter (fun t =>
      p ∣ M * (t + 1) - c ∧
      ∀ r < R, 2 * (((M * (t + 1) - c) / p ^ (r + 1)) % p) < p)).card ≤
    ((p + 1) / 2) ^ R * (T / p ^ (R + 1) + 1) := by
  let Bset := (Finset.range T).filter (fun t =>
    p ∣ M * (t + 1) - c ∧
    ∀ r < R, 2 * (((M * (t + 1) - c) / p ^ (r + 1)) % p) < p)
  let S := (Finset.range (p ^ R)).filter (fun x => ∀ r < R, 2 * ((x / p ^ r) % p) < p)
  let g : ℕ → ℕ := fun t => ((M * (t + 1) - c) / p) % p ^ R
  have hmaps : ∀ t ∈ Bset, g t ∈ S := by
    intro t ht
    obtain ⟨_, _, hdig⟩ := Finset.mem_filter.mp ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (pow_pos (by omega) R)), ?_⟩
    intro r hr
    dsimp [g]
    rw [mod_pow_div_mod hr, Nat.div_div_eq_div_mul, ← pow_succ']
    exact hdig r hr
  have hfib : ∀ y ∈ S, (Bset.filter (fun t => g t = y)).card ≤ T / p ^ (R + 1) + 1 := by
    intro y _
    by_cases hne : (Bset.filter (fun t => g t = y)).Nonempty
    · obtain ⟨t0, ht0⟩ := hne
      obtain ⟨ht0B, hgt0⟩ := Finset.mem_filter.mp ht0
      have hd0 : p ∣ M * (t0 + 1) - c := (Finset.mem_filter.mp ht0B).2.1
      have hsub : Bset.filter (fun t => g t = y) ⊆
          (Finset.range T).filter (fun t => t % p ^ (R + 1) = t0 % p ^ (R + 1)) := by
        intro t ht
        obtain ⟨htB, hgt⟩ := Finset.mem_filter.mp ht
        obtain ⟨htT, hdt, _⟩ := Finset.mem_filter.mp htB
        refine Finset.mem_filter.mpr ⟨htT, ?_⟩
        have hmod_eq : (M * (t + 1) - c) % p ^ (R + 1) = (M * (t0 + 1) - c) % p ^ (R + 1) := by
          obtain ⟨q1, hq1⟩ := hdt
          obtain ⟨q0, hq0⟩ := hd0
          have h1 : (p * q1) % (p * p ^ R) = p * (q1 % p ^ R) := Nat.mul_mod_mul_left p q1 (p ^ R)
          have h0 : (p * q0) % (p * p ^ R) = p * (q0 % p ^ R) := Nat.mul_mod_mul_left p q0 (p ^ R)
          have hdiv1 : (M * (t + 1) - c) / p = q1 := by
            rw [hq1, Nat.mul_div_cancel_left _ (by omega : 0 < p)]
          have hdiv0 : (M * (t0 + 1) - c) / p = q0 := by
            rw [hq0, Nat.mul_div_cancel_left _ (by omega : 0 < p)]
          have hqeq : q1 % p ^ R = q0 % p ^ R := by
            dsimp [g] at hgt hgt0; rw [← hdiv1, ← hdiv0, hgt, hgt0]
          rw [pow_succ', hq1, hq0, h1, h0, hqeq]
        have hle1 : c ≤ M * (t + 1) := by nlinarith
        have hle0 : c ≤ M * (t0 + 1) := by nlinarith
        have hcong : M * (t + 1) ≡ M * (t0 + 1) [MOD p ^ (R + 1)] := by
          have hbase : M * (t + 1) - c ≡ M * (t0 + 1) - c [MOD p ^ (R + 1)] := hmod_eq
          have hadd := hbase.add_right c
          rwa [Nat.sub_add_cancel hle1, Nat.sub_add_cancel hle0] at hadd
        have hcop_pow : Nat.Coprime M (p ^ (R + 1)) := hcop.pow_right (R + 1)
        have ht1 : t + 1 ≡ t0 + 1 [MOD p ^ (R + 1)] :=
          Nat.ModEq.cancel_left_of_coprime hcop_pow.symm hcong
        exact Nat.ModEq.add_right_cancel' 1 ht1
      exact (Finset.card_le_card hsub).trans (card_filter_mod_eq_le T (p ^ (R + 1)) (t0 % p ^ (R + 1)))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
  have hpart : Bset.card = ∑ y ∈ S, (Bset.filter (fun t => g t = y)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext t; simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun h => ⟨g t, hmaps t h, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
    · intro y1 _ y2 _ hne
      exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
  calc Bset.card
      = ∑ y ∈ S, (Bset.filter (fun t => g t = y)).card := hpart
    _ ≤ ∑ _y ∈ S, (T / p ^ (R + 1) + 1) := Finset.sum_le_sum hfib
    _ = S.card * (T / p ^ (R + 1) + 1) := by simp
    _ = ((p + 1) / 2) ^ R * (T / p ^ (R + 1) + 1) := by rw [card_small_digits p hp3 R]

theorem med_prime_digit_sieve :
    ∀ k B Q Y M : ℕ, ∀ η : ℝ, 0 < η → 2 ≤ B → 2 * k < B → B ≤ Q → Q ≤ Y → k + 1 < M →
      (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
      ∃ T₁ : ℕ, ∀ T : ℕ, T₁ ≤ T →
        ∃ bad_med : Finset ℕ, (bad_med.card : ℝ) ≤ η * (T : ℝ) ∧
          ∀ t < T, t ∉ bad_med → ∀ p : ℕ, p.Prime → Q < p → p ≤ Y →
            let n := M * (t + 1) - 1
            ∀ i ≤ k, p ∣ n - i →
              ∃ s : ℕ, 1 ≤ s ∧ p ≤ 2 * (((n - i) / p ^ s) % p) := by
  intro k B Q Y M η hη hB _ hBQ hQY hM hMp
  let P := (Finset.Ioc Q Y).filter Nat.Prime
  by_cases hPemp : P = ∅
  · refine ⟨0, fun T _ => ⟨∅, by simp; positivity, ?_⟩⟩
    intro t _ _ p hp hQp hpY
    have hmem : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hQp, hpY⟩, hp⟩
    rw [hPemp] at hmem; exact (Finset.notMem_empty _ hmem).elim
  · have hPpos : 0 < P.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hPemp)
    let C : ℝ := ((k + 1) * P.card : ℕ)
    have hCpos : 0 < C := by
      dsimp [C]; exact_mod_cast Nat.mul_pos (Nat.succ_pos k) hPpos
    have htarget_pos : 0 < η / (2 * C) := by positivity
    obtain ⟨R, hR⟩ := exists_pow_lt_of_lt_one htarget_pos (by norm_num : (2 / 3 : ℝ) < 1)
    let T₁ : ℕ := Nat.ceil (2 * C * ((Y : ℝ) ^ R) / η) + 1
    refine ⟨T₁, fun T hT => ?_⟩
    let badPair : ℕ → ℕ → Finset ℕ := fun i p =>
      (Finset.range T).filter (fun t =>
        p ∣ M * (t + 1) - (i + 1) ∧
        ∀ r < R, 2 * (((M * (t + 1) - (i + 1)) / p ^ (r + 1)) % p) < p)
    let bad_med : Finset ℕ := (Finset.range (k + 1)).biUnion (fun i => P.biUnion (fun p => badPair i p))
    refine ⟨bad_med, ?_, ?_⟩
    · have hpair_real : ∀ i ∈ Finset.range (k + 1), ∀ p ∈ P,
          ((badPair i p).card : ℝ) ≤ (2 / 3 : ℝ) ^ R * (T : ℝ) + (Y : ℝ) ^ R := by
        intro i hi p hpP
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hp_mem := Finset.mem_filter.mp hpP
        have hp_prime : p.Prime := hp_mem.2
        have hQp : Q < p := (Finset.mem_Ioc.mp hp_mem.1).1
        have hpY : p ≤ Y := (Finset.mem_Ioc.mp hp_mem.1).2
        have hp3 : 3 ≤ p := by omega
        have hcop : Nat.Coprime M p := by
          refine (hp_prime.coprime_iff_not_dvd.mpr fun hd => ?_).symm
          have := hMp p hp_prime hd; omega
        have hnat := card_bad_pair_le (T := T) (M := M) (p := p) (R := R) (c := i + 1) hp3 hcop (by omega)
        have hreal : ((badPair i p).card : ℝ) ≤
            (((p + 1) / 2 : ℕ) : ℝ) ^ R * (((T / p ^ (R + 1) : ℕ) : ℝ) + 1) := by
          exact_mod_cast hnat
        have hdiv_le : ((T / p ^ (R + 1) : ℕ) : ℝ) ≤ (T : ℝ) / ((p : ℝ) ^ R) := by
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
          have h1 : (T / p ^ (R + 1)) * p ^ R ≤ T := by
            have := Nat.div_mul_le_self T (p ^ (R + 1))
            have hpR : p ^ R ≤ p ^ (R + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ R)
            exact (Nat.mul_le_mul_left _ hpR).trans this
          have h1r : ((T / p ^ (R + 1) : ℕ) : ℝ) * ((p : ℝ) ^ R) ≤ (T : ℝ) := by exact_mod_cast h1
          exact (le_div_iff₀ (pow_pos hp_pos R)).mpr h1r
        have hfrac : (((p + 1) / 2 : ℕ) : ℝ) / (p : ℝ) ≤ 2 / 3 := by
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
          have h32 : 3 * ((p + 1) / 2) ≤ 2 * p := by omega
          have h32r : 3 * (((p + 1) / 2 : ℕ) : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast h32
          rw [div_le_div_iff₀ hp_pos (by norm_num : (0 : ℝ) < 3)]
          linarith
        have hpow_le : (((p + 1) / 2 : ℕ) : ℝ) ^ R / (p : ℝ) ^ R ≤ (2 / 3 : ℝ) ^ R := by
          rw [← div_pow]
          exact pow_le_pow_left₀ (by positivity) hfrac R
        have hY_le : (((p + 1) / 2 : ℕ) : ℝ) ^ R ≤ (Y : ℝ) ^ R := by
          have hle : ((p + 1) / 2 : ℕ) ≤ Y := by omega
          exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hle) R
        have hterm1 : (((p + 1) / 2 : ℕ) : ℝ) ^ R * ((T / p ^ (R + 1) : ℕ) : ℝ) ≤
            (2 / 3 : ℝ) ^ R * (T : ℝ) := by
          calc (((p + 1) / 2 : ℕ) : ℝ) ^ R * ((T / p ^ (R + 1) : ℕ) : ℝ)
              ≤ (((p + 1) / 2 : ℕ) : ℝ) ^ R * ((T : ℝ) / (p : ℝ) ^ R) :=
                mul_le_mul_of_nonneg_left hdiv_le (by positivity)
            _ = ((((p + 1) / 2 : ℕ) : ℝ) ^ R / (p : ℝ) ^ R) * (T : ℝ) := by ring
            _ ≤ (2 / 3 : ℝ) ^ R * (T : ℝ) := mul_le_mul_of_nonneg_right hpow_le (by positivity)
        linarith
      have hcard_nat : bad_med.card ≤
          ∑ i ∈ Finset.range (k + 1), ∑ p ∈ P, (badPair i p).card := by
        calc bad_med.card
            ≤ ∑ i ∈ Finset.range (k + 1), (P.biUnion (fun p => badPair i p)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ i ∈ Finset.range (k + 1), ∑ p ∈ P, (badPair i p).card :=
              Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
      have hcard_real : (bad_med.card : ℝ) ≤
          ∑ i ∈ Finset.range (k + 1), ∑ p ∈ P, ((badPair i p).card : ℝ) := by
        exact_mod_cast hcard_nat
      have hsum_le : ∑ i ∈ Finset.range (k + 1), ∑ p ∈ P, ((badPair i p).card : ℝ) ≤
          C * ((2 / 3 : ℝ) ^ R * (T : ℝ) + (Y : ℝ) ^ R) := by
        calc ∑ i ∈ Finset.range (k + 1), ∑ p ∈ P, ((badPair i p).card : ℝ)
            ≤ ∑ _i ∈ Finset.range (k + 1), ∑ _p ∈ P, ((2 / 3 : ℝ) ^ R * (T : ℝ) + (Y : ℝ) ^ R) :=
              Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun p hp => hpair_real i hi p hp
          _ = ((k + 1 : ℕ) : ℝ) * ((P.card : ℝ) * ((2 / 3 : ℝ) ^ R * (T : ℝ) + (Y : ℝ) ^ R)) := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
          _ = C * ((2 / 3 : ℝ) ^ R * (T : ℝ) + (Y : ℝ) ^ R) := by
              dsimp [C]; rw [Nat.cast_mul]; ring
      have h1 : C * ((2 / 3 : ℝ) ^ R * (T : ℝ)) ≤ (η / 2) * (T : ℝ) := by
        have hCR : C * (2 / 3 : ℝ) ^ R ≤ η / 2 := by
          have := mul_le_mul_of_nonneg_left hR.le hCpos.le
          have hsimp : C * (η / (2 * C)) = η / 2 := by field_simp [hCpos.ne']
          linarith
        have := mul_le_mul_of_nonneg_right hCR (Nat.cast_nonneg (α := ℝ) T)
        linarith
      have h2 : C * (Y : ℝ) ^ R ≤ (η / 2) * (T : ℝ) := by
        have hT_ge : 2 * C * ((Y : ℝ) ^ R) / η ≤ (T : ℝ) := by
          have h1' : 2 * C * ((Y : ℝ) ^ R) / η ≤ (Nat.ceil (2 * C * ((Y : ℝ) ^ R) / η) : ℝ) :=
            Nat.le_ceil _
          have h2' : (Nat.ceil (2 * C * ((Y : ℝ) ^ R) / η) : ℝ) ≤ (T : ℝ) := by
            exact_mod_cast (by omega : Nat.ceil (2 * C * ((Y : ℝ) ^ R) / η) ≤ T)
          exact h1'.trans h2'
        have hm := mul_le_mul_of_nonneg_left hT_ge hη.le
        rw [mul_div_cancel₀ _ hη.ne'] at hm
        linarith
      linarith
    · intro t ht ht_not p hp hQp hpY n i hik hdiv
      have hpP : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hQp, hpY⟩, hp⟩
      have hsub_eq : n - i = M * (t + 1) - (i + 1) := by dsimp [n]; omega
      rw [hsub_eq] at hdiv ⊢
      have hnot_pair : t ∉ badPair i p := fun hmem =>
        ht_not (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega),
          Finset.mem_biUnion.mpr ⟨p, hpP, hmem⟩⟩)
      by_contra hnone
      push Not at hnone
      apply hnot_pair
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, hdiv, fun r _ => ?_⟩
      exact hnone (r + 1) (Nat.succ_pos r)


end OMA.R_Erdos396_R4_H2_R6_H2_R1_H1Helper

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R6_H2_R1.H1 :=
  OMA.R_Erdos396_R4_H2_R6_H2_R1_H1Helper.med_prime_digit_sieve
