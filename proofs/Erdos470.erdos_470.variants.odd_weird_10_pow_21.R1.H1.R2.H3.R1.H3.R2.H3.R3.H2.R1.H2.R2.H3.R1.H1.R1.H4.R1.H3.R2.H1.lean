import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H4_R1_H3_R2
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
Pure zero-search parametric algebraic proof of hypothesis H1 for `p5 = 1231`, `1233 <= p6 < 1281`
with `p6 in {1237, 1279}` and `p6 >= 1281` delegated to hypotheses.

The only remaining odd primes in `[1233, 1281)` are `p6 in {1249, 1259, 1277}`, handled uniformly
via algebraic covering of `[3696, 1140 * 1231 * p6]`, `ResCovers` lifting using `3 * p6` and
`3 * 1231`, `lift_prime_pow` across `p7^e7` and `p8^e8`, and `small_E_subset_sum`.
-/

namespace Erdos470Slice1231From1233To1281

open ArithmeticFunction Finset

private abbrev L0 : ℕ := 3696

/- ### Part 1: Basic powSum, sigma, and pseudoperfectness -/

private def powSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powSum p e * p + 1

private lemma powSum_eq_sum_range (p e : ℕ) :
    powSum p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powSum]
  | succ k ih =>
    rw [powSum, ih, Finset.sum_mul, Finset.sum_range_succ' (n := k + 1)]
    simp only [pow_zero]
    congr 1

private lemma sigma_one_apply_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) = powSum p e := by
  rw [sigma_one_apply, Nat.divisors_prime_pow hp, Finset.sum_map, powSum_eq_sum_range]
  simp

private lemma powSum_pos (p e : ℕ) : 0 < powSum p e := by
  cases e <;> simp [powSum]

private lemma powSum_add_pow (p k : ℕ) :
    powSum p (k + 1) = powSum p k + p ^ (k + 1) := by
  rw [powSum_eq_sum_range, powSum_eq_sum_range, Finset.sum_range_succ]

private lemma pow_le_powSum (p e : ℕ) : p ^ e ≤ powSum p e := by
  rw [powSum_eq_sum_range]
  exact Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_self e))

private lemma powSum_ge_one_add (p e : ℕ) (he : 1 ≤ e) : p + 1 ≤ powSum p e := by
  cases e with
  | zero => omega
  | succ k =>
    rw [powSum_eq_sum_range]
    have h0 : 0 ∈ Finset.range (k + 1 + 1) := Finset.mem_range.mpr (by omega)
    have h1 : 1 ∈ Finset.range (k + 1 + 1) := Finset.mem_range.mpr (by omega)
    have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (k + 1 + 1) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle := Finset.sum_le_sum_of_subset hsub (f := fun i => p ^ i)
    simp at hle
    omega

private lemma powSum_mul_pred_lt (p e : ℕ) (hp : 2 ≤ p) :
    powSum p e * (p - 1) < p * p ^ e := by
  induction e with
  | zero => simp [powSum]; omega
  | succ k ih =>
    rw [powSum]
    have h1 : (powSum p k * p + 1) * (p - 1) = powSum p k * (p - 1) * p + (p - 1) := by ring
    have h2 : powSum p k * (p - 1) + 1 ≤ p * p ^ k := ih
    have h3 : (powSum p k * (p - 1) + 1) * p ≤ p * p ^ k * p := Nat.mul_le_mul_right p h2
    have h4 : p * p ^ (k + 1) = p * p ^ k * p := by ring
    have h5 : (powSum p k * (p - 1) + 1) * p = powSum p k * (p - 1) * p + p := by ring
    omega

private lemma powSum_ratio_le {p e q : ℕ} (hp : p.Prime) (hq2 : 2 ≤ q) (hqp : q ≤ p) :
    powSum p e * (q - 1) ≤ p ^ e * q := by
  have hlt := powSum_mul_pred_lt p e hp.two_le
  have hcross : (q - 1) * p ≤ (p - 1) * q := by
    have h1 : (q - 1) * p + p = q * p := by cases q with | zero => omega | succ q' => simp; ring
    have h2 : (p - 1) * q + q = p * q := by cases p with | zero => have := hp.two_le; omega | succ p' => simp; ring
    nlinarith
  have h1 : powSum p e * (q - 1) * p ≤ p ^ e * q * p := by
    calc powSum p e * (q - 1) * p = powSum p e * ((q - 1) * p) := by ring
      _ ≤ powSum p e * ((p - 1) * q) := Nat.mul_le_mul_left _ hcross
      _ = (powSum p e * (p - 1)) * q := by ring
      _ ≤ (p * p ^ e) * q := Nat.mul_le_mul_right q (le_of_lt hlt)
      _ = p ^ e * q * p := by ring
  exact Nat.le_of_mul_le_mul_right h1 hp.pos

private lemma sigma_eq_properDivisors_add_self {n : ℕ} (hn0 : n ≠ 0) :
    sigma 1 n = n.properDivisors.sum id + n := by
  have hnm : n ∉ n.properDivisors := by simp [Nat.mem_properDivisors]
  rw [sigma_one_apply, ← Nat.insert_self_properDivisors hn0, Finset.sum_insert hnm]
  simp [add_comm]

private lemma abundant_sigma {n : ℕ} (ha : n.Abundant) : 2 * n < sigma 1 n := by
  rw [Nat.Abundant] at ha
  have hn0 : n ≠ 0 := by rintro rfl; simp at ha
  rw [sigma_eq_properDivisors_add_self hn0]
  simp only [id_eq]; omega

private lemma pseudoperfect_of_divisor_sum {n : ℕ} (ha : n.Abundant)
    (hElt : sigma 1 n - 2 * n < n)
    (T : Finset ℕ) (hTsub : T ⊆ n.divisors) (hTsum : T.sum id = sigma 1 n - 2 * n) :
    n.Pseudoperfect := by
  have hn0 : n ≠ 0 := by rw [Nat.Abundant] at ha; rintro rfl; simp at ha
  have hab : 2 * n < sigma 1 n := abundant_sigma ha
  have hsum_pd : n.properDivisors.sum id = sigma 1 n - n := by
    have h := sigma_eq_properDivisors_add_self hn0; omega
  have hTpd : T ⊆ n.properDivisors := by
    intro d hd
    have hd_mem := Nat.mem_divisors.mp (hTsub hd)
    rw [Nat.mem_properDivisors]
    refine ⟨hd_mem.1, ?_⟩
    have hle : d ≤ T.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd
    omega
  refine ⟨Nat.pos_of_ne_zero hn0, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hadd : (n.properDivisors \ T).sum id + T.sum id = n.properDivisors.sum id :=
    Finset.sum_sdiff hTpd
  simp only [id_eq] at hadd hsum_pd hTsum ⊢
  omega

/- ### Part 2: Exact divisor subset sums of 1155 -/

private def ssBits : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let b := ssBits ds
    b ||| (b <<< d)

private lemma ssBits_sound : ∀ (ds : List ℕ), ds.Nodup →
    ∀ t, (ssBits ds).testBit t = true →
      ∃ T ⊆ ds.toFinset, T.sum id = t
  | [], _, t, ht => by
    have ht0 : t = 0 := by
      cases t with
      | zero => rfl
      | succ k =>
        have hlt : 1 < 2 ^ (k + 1) := by
          have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        simp only [ssBits, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt] at ht
        simp at ht
    subst ht0
    exact ⟨∅, Finset.empty_subset _, rfl⟩
  | d :: ds, hnd, t, ht => by
    rw [List.nodup_cons] at hnd
    simp only [ssBits, Nat.testBit_or, Bool.or_eq_true] at ht
    rcases ht with h1 | h2
    · rcases ssBits_sound ds hnd.2 t h1 with ⟨T, hTsub, hTsum⟩
      exact ⟨T, hTsub.trans (by intro x hx; simp [hx]), hTsum⟩
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      rcases ssBits_sound ds hnd.2 (t - d) h2.2 with ⟨T, hTsub, hTsum⟩
      have hd_not : d ∉ T := fun hdT => hnd.1 (List.mem_toFinset.mp (hTsub hdT))
      refine ⟨insert d T, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, List.mem_toFinset, List.mem_cons] at hx ⊢
        rcases hx with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (List.mem_toFinset.mp (hTsub hx'))
      · rw [Finset.sum_insert hd_not, id_eq, hTsum]
        omega

private def divs1155 : List ℕ :=
  [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1155]

private lemma divs1155_nodup : divs1155.Nodup := by decide
private lemma divs1155_dvd : ∀ d ∈ divs1155, d ∣ 1155 := by decide

private def Good1155 (x : ℕ) : Prop :=
  x = 0 ∨ x = 1 ∨ (3 ≤ x ∧ x ≤ 1146) ∨ (1158 ≤ x ∧ x ≤ 2301)

private def check1155Bits : Bool :=
  let b := ssBits divs1155
  (List.range 2302).all (fun x =>
    if x == 0 || x == 1 || (3 ≤ x && x ≤ 1146) || (1158 ≤ x && x ≤ 2301) then b.testBit x else true)

private lemma check1155Bits_ok : check1155Bits = true := by decide +kernel

private lemma good1155_subset_sum {x : ℕ} (hx : Good1155 x) :
    ∃ T ⊆ (1155 : ℕ).divisors, T.sum id = x := by
  have hxlt : x < 2302 := by rcases hx with rfl | rfl | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have h1 := List.all_eq_true.mp check1155Bits_ok x (List.mem_range.mpr hxlt)
  have hcond : (x == 0 || x == 1 || (decide (3 ≤ x) && decide (x ≤ 1146)) ||
      (decide (1158 ≤ x) && decide (x ≤ 2301))) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
    rcases hx with h | h | h | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  rw [hcond] at h1
  simp only [↓reduceIte] at h1
  rcases ssBits_sound divs1155 divs1155_nodup x h1 with ⟨T, hTsub, hTsum⟩
  refine ⟨T, ?_, hTsum⟩
  intro d hd
  exact Nat.mem_divisors.mpr ⟨divs1155_dvd d (List.mem_toFinset.mp (hTsub hd)), by decide⟩

/- ### Part 3: Parametric algebraic covering of [3696, 1140 * 1231 * p6] for p6 in [1249, 1277] -/

private def Covers (a L U : ℕ) : Prop :=
  ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ a.divisors, T.sum id = t

private lemma good_pair_1231 {s : ℕ}
    (hr : s % 1231 ≤ 1146 ∨ 1158 ≤ s % 1231)
    (hq1 : Good1155 (s / 1231))
    (hq2 : 1 ≤ s / 1231 → Good1155 (s / 1231 - 1))
    (hge : 3 ≤ s) :
    ∃ x w, Good1155 x ∧ Good1155 w ∧ w + 1231 * x = s := by
  have hdiv := Nat.div_add_mod s 1231
  have hmod := Nat.mod_lt s (by decide : 0 < 1231)
  by_cases hr2 : s % 1231 = 2
  · have hqpos : 1 ≤ s / 1231 := by omega
    refine ⟨s / 1231 - 1, 1233, hq2 hqpos, Or.inr (Or.inr (Or.inr ⟨by decide, by decide⟩)), ?_⟩
    omega
  · refine ⟨s / 1231, s % 1231, hq1, ?_, by omega⟩
    unfold Good1155; omega

private lemma stepA_2500k {p6 t : ℕ} (hp6_lo : 1249 ≤ p6) (hp6_hi : p6 ≤ 1277)
    (hlo : 3696 ≤ t) (hhi : t ≤ 2500000) :
    ∃ y x w, y ≤ 18 ∧ Good1155 y ∧ Good1155 x ∧ Good1155 w ∧ w + 1231 * x + p6 * y = t := by
  set d := p6 - 1231
  by_cases h1 : t ≤ 4839
  · exact ⟨0, 3, t - 3693, by omega, Or.inl rfl, Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩)),
      Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)), by omega⟩
  · by_cases h2 : t ≤ 4850
    · exact ⟨3, 0, t - 3 * p6, by omega, Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩)), Or.inl rfl,
        Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)), by omega⟩
    · by_cases h3 : t ≤ 4923
      · exact ⟨0, 3, t - 3693, by omega, Or.inl rfl, Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩)),
          Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)), by omega⟩
      · set q0 := t / 1231
        set r0 := t % 1231
        have hdiv := Nat.div_add_mod t 1231
        have hmod := Nat.mod_lt t (by decide : 0 < 1231)
        by_cases hqgap : 1147 ≤ q0 ∧ q0 ≤ 1161
        · set s1 := t - 15 * p6
          set q1 := s1 / 1231
          set r1 := s1 % 1231
          have hdiv1 := Nat.div_add_mod s1 1231
          have hmod1 := Nat.mod_lt s1 (by decide : 0 < 1231)
          by_cases hr1gap : 1147 ≤ r1 ∧ r1 ≤ 1157
          · exact ⟨18, q1 - 3, r1 - 3 * d, by omega, Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩)),
              Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)),
              Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)), by omega⟩
          · rcases good_pair_1231 (s := s1) (by omega)
              (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
              (fun _ => Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))) (by omega) with ⟨x, w, hx, hw, hxw⟩
            exact ⟨15, x, w, by omega, Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩)), hx, hw, by omega⟩
        · by_cases hrgap : 1147 ≤ r0 ∧ r0 ≤ 1157
          · by_cases hq5 : q0 = 5
            · exact ⟨4, 1, r0 - 4 * d, by omega, Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩)),
                Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)), by omega⟩
            · refine ⟨3, q0 - 3, r0 - 3 * d, by omega, Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩)), ?_,
                Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)), by omega⟩
              unfold Good1155; omega
          · have hq1g : Good1155 q0 := by unfold Good1155; omega
            have hq2g : 1 ≤ q0 → Good1155 (q0 - 1) := by intro _; unfold Good1155; omega
            rcases good_pair_1231 (s := t) (by omega) hq1g hq2g (by omega) with ⟨x, w, hx, hw, hxw⟩
            exact ⟨0, x, w, by omega, Or.inl rfl, hx, hw, by omega⟩

private lemma stepA_3200k {p6 t : ℕ} (hp6_lo : 1249 ≤ p6) (hp6_hi : p6 ≤ 1277)
    (hlo : 3696 ≤ t) (hhi : t ≤ 3200000) :
    ∃ y x w, Good1155 y ∧ Good1155 x ∧ Good1155 w ∧ w + 1231 * x + p6 * y = t := by
  by_cases hle : t ≤ 2500000
  · rcases stepA_2500k hp6_lo hp6_hi hlo hle with ⟨y, x, w, _, hy, hx, hw, heq⟩
    exact ⟨y, x, w, hy, hx, hw, heq⟩
  · rcases stepA_2500k hp6_lo hp6_hi (t := t - 600 * p6) (by omega) (by omega) with ⟨y, x, w, hy18, _, hx, hw, heq⟩
    refine ⟨y + 600, x, w, Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)), hx, hw, ?_⟩
    have : p6 * (y + 600) = p6 * y + 600 * p6 := by ring
    omega

private lemma stepB_decomp {p6 t : ℕ} (hp6_lo : 1249 ≤ p6) (hp6_hi : p6 ≤ 1277)
    (hlo : 3696 ≤ t) (hhi : t ≤ 1140 * (1231 * p6)) :
    ∃ z y x w, Good1155 z ∧ Good1155 y ∧ Good1155 x ∧ Good1155 w ∧
      w + 1231 * x + p6 * y + (1231 * p6) * z = t := by
  set P := 1231 * p6
  have hP_lo : 1537519 ≤ P := by dsimp [P]; omega
  have hP_hi : P ≤ 1571987 := by dsimp [P]; omega
  have hP_pos : 0 < P := by omega
  by_cases h1 : t ≤ 3200000
  · rcases stepA_3200k hp6_lo hp6_hi hlo h1 with ⟨y, x, w, hy, hx, hw, heq⟩
    exact ⟨0, y, x, w, Or.inl rfl, hy, hx, hw, by omega⟩
  · by_cases h2 : t ≤ 3200000 + P
    · rcases stepA_3200k hp6_lo hp6_hi (t := t - P) (by omega) (by omega) with ⟨y, x, w, hy, hx, hw, heq⟩
      exact ⟨1, y, x, w, Or.inr (Or.inl rfl), hy, hx, hw, by omega⟩
    · set z := (t - 3696) / P
      set u := t - P * z
      have hdiv : P * z + (t - 3696) % P = t - 3696 := Nat.div_add_mod (t - 3696) P
      have hmod := Nat.mod_lt (t - 3696) hP_pos
      have hz_lo : 3 ≤ z := (Nat.le_div_iff_mul_le hP_pos).mpr (by omega)
      have hz_lt : z < 1140 := (Nat.div_lt_iff_lt_mul hP_pos).mpr (by omega)
      have hz_hi : z ≤ 1146 := by omega
      have hu_lo : 3696 ≤ u := by dsimp [u]; omega
      have hu_hi : u ≤ 3200000 := by dsimp [u]; omega
      rcases stepA_3200k hp6_lo hp6_hi hu_lo hu_hi with ⟨y, x, w, hy, hx, hw, heq⟩
      exact ⟨z, y, x, w, Or.inr (Or.inr (Or.inl ⟨hz_lo, hz_hi⟩)), hy, hx, hw, by omega⟩

private lemma prime_1231 : Nat.Prime 1231 := by norm_num

private lemma base_covers_1155_1231_p6 {p6 : ℕ} (hp6 : p6.Prime)
    (hp6_lo : 1249 ≤ p6) (hp6_hi : p6 ≤ 1277) :
    Covers (1155 * p6 * 1231 ^ 1) L0 (1140 * (1231 * p6)) := by
  have h1231_p : Nat.Prime 1231 := prime_1231
  have hne : 1155 * p6 * 1231 ^ 1 ≠ 0 := by positivity
  have hnot_1231_1155 : ¬ 1231 ∣ 1155 := by decide
  have hnot_p6_1155 : ¬ p6 ∣ 1155 := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
  have hnot_1231_p6 : ¬ 1231 ∣ p6 := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq h1231_p hp6).mp hd; omega
  have hnot_p6_1231 : ¬ p6 ∣ 1231 := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq hp6 h1231_p).mp hd; omega
  intro t hlo hhi
  rcases stepB_decomp hp6_lo hp6_hi hlo hhi with ⟨z, y, x, w, hz, hy, hx, hw, heq⟩
  rcases good1155_subset_sum hw with ⟨Tw, hTw, hTw_s⟩
  rcases good1155_subset_sum hx with ⟨Tx, hTx, hTx_s⟩
  rcases good1155_subset_sum hy with ⟨Ty, hTy, hTy_s⟩
  rcases good1155_subset_sum hz with ⟨Tz, hTz, hTz_s⟩
  set S1 := Tw
  set S2 := Tx.image (1231 * ·)
  set S3 := Ty.image (p6 * ·)
  set S4 := Tz.image ((1231 * p6) * ·)
  have hsub1 : S1 ⊆ (1155 * p6 * 1231 ^ 1).divisors :=
    hTw.trans (Nat.divisors_subset_of_dvd hne ⟨p6 * 1231, by ring⟩)
  have hsub2 : S2 ⊆ (1155 * p6 * 1231 ^ 1).divisors := by
    intro a ha; rcases Finset.mem_image.mp ha with ⟨d, hd, rfl⟩
    rcases (Nat.mem_divisors.mp (hTx hd)).1 with ⟨q, hq⟩
    exact Nat.mem_divisors.mpr ⟨⟨p6 * q, by calc 1155 * p6 * 1231 ^ 1 = (d * q) * p6 * 1231 := by rw [hq]; ring
      _ = (1231 * d) * (p6 * q) := by ring⟩, hne⟩
  have hsub3 : S3 ⊆ (1155 * p6 * 1231 ^ 1).divisors := by
    intro a ha; rcases Finset.mem_image.mp ha with ⟨d, hd, rfl⟩
    rcases (Nat.mem_divisors.mp (hTy hd)).1 with ⟨q, hq⟩
    exact Nat.mem_divisors.mpr ⟨⟨1231 * q, by calc 1155 * p6 * 1231 ^ 1 = (d * q) * p6 * 1231 := by rw [hq]; ring
      _ = (p6 * d) * (1231 * q) := by ring⟩, hne⟩
  have hsub4 : S4 ⊆ (1155 * p6 * 1231 ^ 1).divisors := by
    intro a ha; rcases Finset.mem_image.mp ha with ⟨d, hd, rfl⟩
    rcases (Nat.mem_divisors.mp (hTz hd)).1 with ⟨q, hq⟩
    exact Nat.mem_divisors.mpr ⟨⟨q, by calc 1155 * p6 * 1231 ^ 1 = (d * q) * p6 * 1231 := by rw [hq]; ring
      _ = (1231 * p6 * d) * q := by ring⟩, hne⟩
  have h1231_not_1 : ∀ a ∈ S1, ¬ 1231 ∣ a := fun a ha hd =>
    hnot_1231_1155 (dvd_trans hd (Nat.mem_divisors.mp (hTw ha)).1)
  have hp6_not_1 : ∀ a ∈ S1, ¬ p6 ∣ a := fun a ha hd =>
    hnot_p6_1155 (dvd_trans hd (Nat.mem_divisors.mp (hTw ha)).1)
  have h1231_dvd_2 : ∀ a ∈ S2, 1231 ∣ a := fun a ha => by
    rcases Finset.mem_image.mp ha with ⟨d, _, rfl⟩; exact dvd_mul_right 1231 d
  have hp6_not_2 : ∀ a ∈ S2, ¬ p6 ∣ a := fun a ha hd => by
    rcases Finset.mem_image.mp ha with ⟨d, hdT, rfl⟩
    rcases hp6.dvd_mul.mp hd with h | h
    · exact hnot_p6_1231 h
    · exact hnot_p6_1155 (dvd_trans h (Nat.mem_divisors.mp (hTx hdT)).1)
  have h1231_not_3 : ∀ a ∈ S3, ¬ 1231 ∣ a := fun a ha hd => by
    rcases Finset.mem_image.mp ha with ⟨d, hdT, rfl⟩
    rcases h1231_p.dvd_mul.mp hd with h | h
    · exact hnot_1231_p6 h
    · exact hnot_1231_1155 (dvd_trans h (Nat.mem_divisors.mp (hTy hdT)).1)
  have hp6_dvd_3 : ∀ a ∈ S3, p6 ∣ a := fun a ha => by
    rcases Finset.mem_image.mp ha with ⟨d, _, rfl⟩; exact dvd_mul_right p6 d
  have h1231_dvd_4 : ∀ a ∈ S4, 1231 ∣ a := fun a ha => by
    rcases Finset.mem_image.mp ha with ⟨d, _, rfl⟩; exact ⟨p6 * d, by ring⟩
  have hp6_dvd_4 : ∀ a ∈ S4, p6 ∣ a := fun a ha => by
    rcases Finset.mem_image.mp ha with ⟨d, _, rfl⟩; exact ⟨1231 * d, by ring⟩
  have hd12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun a h1 h2 => h1231_not_1 a h1 (h1231_dvd_2 a h2)
  have hd12_3 : Disjoint (S1 ∪ S2) S3 := Finset.disjoint_left.mpr fun a h12 h3 => by
    rcases Finset.mem_union.mp h12 with h1 | h2
    · exact hp6_not_1 a h1 (hp6_dvd_3 a h3)
    · exact hp6_not_2 a h2 (hp6_dvd_3 a h3)
  have hd123_4 : Disjoint (S1 ∪ S2 ∪ S3) S4 := Finset.disjoint_left.mpr fun a h123 h4 => by
    rcases Finset.mem_union.mp h123 with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · exact h1231_not_1 a h1 (h1231_dvd_4 a h4)
      · exact hp6_not_2 a h2 (hp6_dvd_4 a h4)
    · exact h1231_not_3 a h3 (h1231_dvd_4 a h4)
  refine ⟨S1 ∪ S2 ∪ S3 ∪ S4, Finset.union_subset (Finset.union_subset (Finset.union_subset hsub1 hsub2) hsub3) hsub4, ?_⟩
  rw [Finset.sum_union hd123_4, Finset.sum_union hd12_3, Finset.sum_union hd12]
  have hs2 : S2.sum id = 1231 * x := by
    rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (by decide : 0 < 1231) h)]
    simp only [id_eq] at hTx_s ⊢; rw [← Finset.mul_sum, hTx_s]
  have hs3 : S3.sum id = p6 * y := by
    rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp6.pos h)]
    simp only [id_eq] at hTy_s ⊢; rw [← Finset.mul_sum, hTy_s]
  have hs4 : S4.sum id = (1231 * p6) * z := by
    rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide) hp6.pos) h)]
    simp only [id_eq] at hTz_s ⊢; rw [← Finset.mul_sum, hTz_s]
  rw [hTw_s, hs2, hs3, hs4, heq]

/- ### Part 4: Generic mul_lift_iter and lift_prime_pow -/

private def ResCovers (u p R : ℕ) : Prop :=
  ∀ r < p, ∃ c ≤ R, c % p = r ∧ ∃ T ⊆ u.divisors, T.sum id = c

private lemma resCovers_mono_dvd {u v p R : ℕ} (hv0 : v ≠ 0) (hdvd : u ∣ v)
    (hrc : ResCovers u p R) : ResCovers v p R := by
  intro r hr
  rcases hrc r hr with ⟨c, hcR, hcmod, T, hTsub, hTsum⟩
  exact ⟨c, hcR, hcmod, T, hTsub.trans (Nat.divisors_subset_of_dvd hv0 hdvd), hTsum⟩

private lemma resCovers_1231_of_1155_p6 {p6 : ℕ} (hp6_lo : 1249 ≤ p6) (hp6_hi : p6 ≤ 1277) :
    ResCovers (1155 * p6) 1231 5000 := by
  have hne : 1155 * p6 ≠ 0 := by positivity
  have h3p6_mem : 3 * p6 ∈ (1155 * p6).divisors :=
    Nat.mem_divisors.mpr ⟨⟨385, by ring⟩, hne⟩
  have hnot_3p6 : ¬ 3 * p6 ∣ 1155 := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
  intro r hr
  by_cases hgap : 1147 ≤ r ∧ r ≤ 1157
  · rcases good1155_subset_sum (x := r - 3 * (p6 - 1231)) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))) with ⟨T, hT, hTs⟩
    have hnot : 3 * p6 ∉ T := fun hmem => hnot_3p6 (Nat.mem_divisors.mp (hT hmem)).1
    refine ⟨3 * p6 + (r - 3 * (p6 - 1231)), by omega, by omega, insert (3 * p6) T, ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_insert.mp hd with rfl | hdT
      · exact h3p6_mem
      · exact (Nat.divisors_subset_of_dvd hne (dvd_mul_right 1155 p6)) (hT hdT)
    · rw [Finset.sum_insert hnot, id_eq, hTs]
  · by_cases hr2 : r = 2
    · subst hr2
      rcases good1155_subset_sum (x := 1233) (Or.inr (Or.inr (Or.inr ⟨by decide, by decide⟩))) with ⟨T, hT, hTs⟩
      exact ⟨1233, by omega, by decide, T, hT.trans (Nat.divisors_subset_of_dvd hne (dvd_mul_right 1155 p6)), hTs⟩
    · have hg : Good1155 r := by unfold Good1155; omega
      rcases good1155_subset_sum hg with ⟨T, hT, hTs⟩
      exact ⟨r, by omega, Nat.mod_eq_of_lt hr, T, hT.trans (Nat.divisors_subset_of_dvd hne (dvd_mul_right 1155 p6)), hTs⟩

private lemma resCovers_p6_of_1155_1231 {p6 : ℕ} (hp6_lo : 1249 ≤ p6) (hp6_hi : p6 ≤ 1277) :
    ResCovers (1155 * 1231) p6 5000 := by
  have hne : 1155 * 1231 ≠ 0 := by decide
  have h3_1231_mem : 3 * 1231 ∈ (1155 * 1231).divisors :=
    Nat.mem_divisors.mpr ⟨⟨385, by ring⟩, hne⟩
  have hnot_3_1231 : ¬ 3 * 1231 ∣ 1155 := by decide
  intro r hr
  by_cases hgap : 1147 ≤ r ∧ r ≤ 1157
  · rcases good1155_subset_sum (x := r + 3 * (p6 - 1231)) (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))) with ⟨T, hT, hTs⟩
    have hnot : 3 * 1231 ∉ T := fun hmem => hnot_3_1231 (Nat.mem_divisors.mp (hT hmem)).1
    have hmod : (3 * 1231 + (r + 3 * (p6 - 1231))) % p6 = r := by
      have heq : 3 * 1231 + (r + 3 * (p6 - 1231)) = r + p6 * 3 := by omega
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    refine ⟨3 * 1231 + (r + 3 * (p6 - 1231)), by omega, hmod, insert (3 * 1231) T, ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_insert.mp hd with rfl | hdT
      · exact h3_1231_mem
      · exact (Nat.divisors_subset_of_dvd hne (dvd_mul_right 1155 1231)) (hT hdT)
    · rw [Finset.sum_insert hnot, id_eq, hTs]
  · by_cases hr2 : r = 2
    · subst hr2
      rcases good1155_subset_sum (x := p6 + 2) (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))) with ⟨T, hT, hTs⟩
      have hmod : (p6 + 2) % p6 = 2 := by
        rw [Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      exact ⟨p6 + 2, by omega, hmod, T, hT.trans (Nat.divisors_subset_of_dvd hne (dvd_mul_right 1155 1231)), hTs⟩
    · have hg : Good1155 r := by unfold Good1155; omega
      rcases good1155_subset_sum hg with ⟨T, hT, hTs⟩
      exact ⟨r, by omega, Nat.mod_eq_of_lt hr, T, hT.trans (Nat.divisors_subset_of_dvd hne (dvd_mul_right 1155 1231)), hTs⟩

private lemma mul_lift_step {u p k L U R : ℕ} (hu0 : u ≠ 0) (hp : p.Prime)
    (hcop : u.Coprime p) (hrc : ResCovers u p R)
    (hLU : p * L + R ≤ U)
    (hcov : Covers (u * p ^ k) L U) :
    Covers (u * p ^ (k + 1)) L (p * U) := by
  have hp_pos : 0 < p := hp.pos
  have hup_ne : u * p ^ (k + 1) ≠ 0 := Nat.mul_ne_zero hu0 (pow_ne_zero _ hp.ne_zero)
  intro t hL hU
  by_cases hle : t ≤ U
  · rcases hcov t hL hle with ⟨T, hTsub, hTsum⟩
    exact ⟨T, hTsub.trans (Nat.divisors_subset_of_dvd hup_ne ⟨p, by ring⟩), hTsum⟩
  · push Not at hle
    rcases hrc (t % p) (Nat.mod_lt t hp_pos) with ⟨c, hcR, hcmod, T1, hT1sub, hT1sum⟩
    have hc_le : c ≤ t := by omega
    have hdvd_tc : p ∣ (t - c) := by
      have h1 : t = p * (t / p) + t % p := (Nat.div_add_mod t p).symm
      have h2 : c = p * (c / p) + c % p := (Nat.div_add_mod c p).symm
      refine ⟨t / p - c / p, ?_⟩
      rw [Nat.mul_sub_left_distrib]; omega
    set x := (t - c) / p
    have htx : c + p * x = t := by
      have hmul : p * x = t - c := Nat.mul_div_cancel' hdvd_tc; omega
    have hxL : L ≤ x := Nat.le_of_mul_le_mul_left (by omega : p * L ≤ p * x) hp_pos
    have hxU : x ≤ U := Nat.le_of_mul_le_mul_left (by omega : p * x ≤ p * U) hp_pos
    rcases hcov x hxL hxU with ⟨T2, hT2sub, hT2sum⟩
    set T2' := T2.image (p * ·)
    have hT1_sub' : T1 ⊆ (u * p ^ (k + 1)).divisors :=
      hT1sub.trans (Nat.divisors_subset_of_dvd hup_ne (dvd_mul_right u _))
    have hT2'_sub : T2' ⊆ (u * p ^ (k + 1)).divisors := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨d, hd, rfl⟩
      have hd_dvd : d ∣ u * p ^ k := (Nat.mem_divisors.mp (hT2sub hd)).1
      refine Nat.mem_divisors.mpr ⟨?_, hup_ne⟩
      rcases hd_dvd with ⟨q, hq⟩
      exact ⟨q, by calc u * p ^ (k + 1) = p * (u * p ^ k) := by ring
        _ = p * (d * q) := by rw [hq]
        _ = (p * d) * q := by ring⟩
    have hdisj : Disjoint T1 T2' := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      rcases Finset.mem_image.mp hy2 with ⟨d, _, rfl⟩
      have hy_dvd : p * d ∣ u := (Nat.mem_divisors.mp (hT1sub hy1)).1
      have hp_dvd_u : p ∣ u := dvd_trans (dvd_mul_right p d) hy_dvd
      have h1 : p ∣ Nat.gcd u p := Nat.dvd_gcd hp_dvd_u (dvd_refl p)
      rw [hcop.gcd_eq_one] at h1
      exact hp.not_dvd_one h1
    refine ⟨T1 ∪ T2', Finset.union_subset hT1_sub' hT2'_sub, ?_⟩
    rw [Finset.sum_union hdisj, hT1sum]
    have hsum2 : T2'.sum id = p * x := by
      rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp_pos h)]
      simp only [id_eq] at hT2sum ⊢; rw [← Finset.mul_sum, hT2sum]
    rw [hsum2, htx]

private lemma mul_lift_iter {u p k L U R : ℕ} (hu0 : u ≠ 0) (hp : p.Prime)
    (hcop : u.Coprime p) (hrc : ResCovers u p R)
    (hLU : p * L + R ≤ U)
    (hcov : Covers (u * p ^ k) L U) :
    ∀ j, Covers (u * p ^ (k + j)) L (p ^ j * U) := by
  intro j
  induction j with
  | zero => simpa using hcov
  | succ j ih =>
    have hp1 : 1 ≤ p ^ j := Nat.one_le_pow j p hp.pos
    have hLU' : p * L + R ≤ p ^ j * U := le_trans hLU (Nat.le_mul_of_pos_left U hp1)
    have hstep := mul_lift_step hu0 hp hcop hrc hLU' ih
    have heq1 : u * p ^ (k + (j + 1)) = u * p ^ (k + j + 1) := by ring
    have heq2 : p ^ (j + 1) * U = p * (p ^ j * U) := by ring
    rwa [heq1, heq2]

private lemma lift_prime_pow {a p L SA : ℕ} (ha0 : a ≠ 0) (hp : p.Prime)
    (hcop : a.Coprime p) (hL1 : 1 ≤ L) (hLSA : L ≤ SA)
    (hcond : L * (p + 1) ≤ SA + 1)
    (hcov : Covers a L SA) :
    ∀ e, Covers (a * p ^ e) L (SA * powSum p e) := by
  intro e
  induction e with
  | zero => simpa [powSum] using hcov
  | succ k ih =>
    set M := SA * powSum p k
    set q := p ^ (k + 1)
    have hq_pos : 0 < q := pow_pos hp.pos _
    have hne : a * p ^ (k + 1) ≠ 0 := Nat.mul_ne_zero ha0 (pow_ne_zero _ hp.ne_zero)
    have hgoal_eq : SA * powSum p (k + 1) = M + SA * q := by rw [powSum_add_pow, mul_add]
    rw [hgoal_eq]
    have hLp : L * p ≤ SA := by
      have : L * p + L = L * (p + 1) := by ring
      omega
    have hLqL : q * L + L ≤ M + 1 := by
      cases k with
      | zero =>
        change p ^ 1 * L + L ≤ SA * powSum p 0 + 1
        simp only [pow_one, powSum, mul_one]; linarith
      | succ k' =>
        have hmul : L * p ^ (k' + 2) ≤ SA * p ^ (k' + 1) := by
          calc L * p ^ (k' + 2) = (L * p) * p ^ (k' + 1) := by ring
            _ ≤ SA * p ^ (k' + 1) := Nat.mul_le_mul_right _ hLp
        have hps_ge : p ^ (k' + 1) + 1 ≤ powSum p (k' + 1) := by
          rw [powSum_add_pow]; have := powSum_pos p k'; omega
        have hM_ge : SA * p ^ (k' + 1) + SA ≤ M := by
          calc SA * p ^ (k' + 1) + SA = SA * (p ^ (k' + 1) + 1) := by ring
            _ ≤ SA * powSum p (k' + 1) := Nat.mul_le_mul_left SA hps_ge
        have hqL : q * L = L * p ^ (k' + 2) := by dsimp [q]; ring
        omega
    have hLq : L + q ≤ M + 1 := by
      have : q ≤ q * L := Nat.le_mul_of_pos_right q hL1; omega
    intro t hL hU
    by_cases hle : t ≤ M
    · rcases ih t hL hle with ⟨T, hTsub, hTsum⟩
      exact ⟨T, hTsub.trans (Nat.divisors_subset_of_dvd hne ⟨p, by ring⟩), hTsum⟩
    · push Not at hle
      set x := min SA ((t - L) / q)
      have hx_le_SA : x ≤ SA := min_le_left _ _
      have hx_ge_L : L ≤ x := by
        apply le_min hLSA
        rw [Nat.le_div_iff_mul_le hq_pos]
        have : L * q = q * L := mul_comm L q; omega
      have hqx_le : q * x ≤ t - L := by
        have h1 : x ≤ (t - L) / q := min_le_right _ _
        calc q * x ≤ q * ((t - L) / q) := Nat.mul_le_mul_left q h1
          _ ≤ t - L := Nat.mul_div_le (t - L) q
      have hqx_ge : t - M ≤ q * x := by
        by_cases hcase : SA ≤ (t - L) / q
        · have hx_eq : x = SA := min_eq_left hcase
          rw [hx_eq]; have : q * SA = SA * q := mul_comm q SA; omega
        · push Not at hcase
          have hx_eq : x = (t - L) / q := min_eq_right (le_of_lt hcase)
          rw [hx_eq]
          have hmod := Nat.mod_lt (t - L) hq_pos
          have hdiv := Nat.div_add_mod (t - L) q
          omega
      rcases ih (t - q * x) (by omega) (by omega) with ⟨T1, hT1sub, hT1sum⟩
      rcases hcov x hx_ge_L hx_le_SA with ⟨T2, hT2sub, hT2sum⟩
      set T2' := T2.image (q * ·)
      have hT1_sub' : T1 ⊆ (a * p ^ (k + 1)).divisors :=
        hT1sub.trans (Nat.divisors_subset_of_dvd hne ⟨p, by ring⟩)
      have hT2'_sub : T2' ⊆ (a * p ^ (k + 1)).divisors := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨d, hd, rfl⟩
        have hd_dvd : d ∣ a := (Nat.mem_divisors.mp (hT2sub hd)).1
        refine Nat.mem_divisors.mpr ⟨?_, hne⟩
        rcases hd_dvd with ⟨r, hr⟩
        exact ⟨r, by calc a * p ^ (k + 1) = (d * r) * q := by rw [hr]
          _ = (q * d) * r := by ring⟩
      have hdisj : Disjoint T1 T2' := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        rcases Finset.mem_image.mp hy2 with ⟨d, _, rfl⟩
        have hy_dvd : q * d ∣ a * p ^ k := (Nat.mem_divisors.mp (hT1sub hy1)).1
        have hq_dvd : p ^ (k + 1) ∣ a * p ^ k := dvd_trans (dvd_mul_right q d) hy_dvd
        have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
        have hp_dvd_a : p ∣ a := by
          rcases hq_dvd with ⟨r, hr⟩
          have hr' : p ^ k * a = p ^ k * (p * r) := by
            calc p ^ k * a = a * p ^ k := mul_comm _ _
              _ = p ^ (k + 1) * r := hr
              _ = p ^ k * (p * r) := by ring
          exact ⟨r, Nat.eq_of_mul_eq_mul_left hpk_pos hr'⟩
        have h1 : p ∣ Nat.gcd a p := Nat.dvd_gcd hp_dvd_a (dvd_refl p)
        rw [hcop.gcd_eq_one] at h1
        exact hp.not_dvd_one h1
      refine ⟨T1 ∪ T2', Finset.union_subset hT1_sub' hT2'_sub, ?_⟩
      rw [Finset.sum_union hdisj, hT1sum]
      have hsum2 : T2'.sum id = q * x := by
        rw [Finset.sum_image (fun u _ v _ h => Nat.eq_of_mul_eq_mul_left hq_pos h)]
        simp only [id_eq] at hT2sum ⊢; rw [← Finset.mul_sum, hT2sum]
      rw [hsum2]; omega

/- ### Part 5: Parametric abundancy bounds, small E covering, and main theorem -/

private lemma aux_bounds {e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_ge : 1249 ≤ p6) (h67 : p6 + 2 ≤ p7) (h78 : p7 + 2 ≤ p8)
    (hab : 2 * (1155 * 1231 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) <
           2304 * powSum 1231 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8) :
    p7 ≤ 2025 ∧ p8 ≤ 5334 ∧
      100 * (2304 * powSum 1231 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8) <
      201 * (1155 * 1231 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) := by
  have h1231 : Nat.Prime 1231 := prime_1231
  have r5 := powSum_ratio_le (e := e5) h1231 (by decide) (le_refl 1231)
  have r6 := powSum_ratio_le (e := e6) hp6 (by decide) hp6_ge
  set P := 1155 * 1231 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8
  set S := 2304 * powSum 1231 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8
  have hmul_gen : ∀ q7 q8, 2 ≤ q7 → q7 ≤ p7 → 2 ≤ q8 → q8 ≤ p8 →
      S * (1155 * 1230 * 1248 * (q7 - 1) * (q8 - 1)) ≤ P * (2304 * 1231 * 1249 * q7 * q8) := by
    intro q7 q8 hq7_2 hq7 hq8_2 hq8
    have r7 := powSum_ratio_le (e := e7) hp7 hq7_2 hq7
    have r8 := powSum_ratio_le (e := e8) hp8 hq8_2 hq8
    have hc := Nat.mul_le_mul (Nat.mul_le_mul r5 r6) (Nat.mul_le_mul r7 r8)
    calc S * (1155 * 1230 * 1248 * (q7 - 1) * (q8 - 1))
        = (1155 * 2304) * (((powSum 1231 e5 * (1231 - 1)) * (powSum p6 e6 * (1249 - 1))) *
          ((powSum p7 e7 * (q7 - 1)) * (powSum p8 e8 * (q8 - 1)))) := by dsimp [S]; ring
      _ ≤ (1155 * 2304) * (((1231 ^ e5 * 1231) * (p6 ^ e6 * 1249)) *
          ((p7 ^ e7 * q7) * (p8 ^ e8 * q8))) := Nat.mul_le_mul_left _ hc
      _ = P * (2304 * 1231 * 1249 * q7 * q8) := by dsimp [P]; ring
  have hp7_le : p7 ≤ 2025 := by
    by_contra! hgt
    have hle := hmul_gen 2026 2028 (by decide) (by omega) (by decide) (by omega)
    have hnum : 2304 * 1231 * 1249 * 2026 * 2028 ≤ 2 * (1155 * 1230 * 1248 * (2026 - 1) * (2028 - 1)) := by decide
    have hcontra : S * (1155 * 1230 * 1248 * (2026 - 1) * (2028 - 1)) ≤
        (2 * P) * (1155 * 1230 * 1248 * (2026 - 1) * (2028 - 1)) := by
      calc _ ≤ P * (2304 * 1231 * 1249 * 2026 * 2028) := hle
        _ ≤ P * (2 * (1155 * 1230 * 1248 * (2026 - 1) * (2028 - 1))) := Nat.mul_le_mul_left P hnum
        _ = (2 * P) * (1155 * 1230 * 1248 * (2026 - 1) * (2028 - 1)) := by ring
    have := Nat.le_of_mul_le_mul_right hcontra (by decide)
    omega
  have hp8_le : p8 ≤ 5334 := by
    by_contra! hgt
    have hle := hmul_gen 1251 5335 (by decide) (by omega) (by decide) (by omega)
    have hnum : 2304 * 1231 * 1249 * 1251 * 5335 ≤ 2 * (1155 * 1230 * 1248 * (1251 - 1) * (5335 - 1)) := by decide
    have hcontra : S * (1155 * 1230 * 1248 * (1251 - 1) * (5335 - 1)) ≤
        (2 * P) * (1155 * 1230 * 1248 * (1251 - 1) * (5335 - 1)) := by
      calc _ ≤ P * (2304 * 1231 * 1249 * 1251 * 5335) := hle
        _ ≤ P * (2 * (1155 * 1230 * 1248 * (1251 - 1) * (5335 - 1))) := Nat.mul_le_mul_left P hnum
        _ = (2 * P) * (1155 * 1230 * 1248 * (1251 - 1) * (5335 - 1)) := by ring
    have := Nat.le_of_mul_le_mul_right hcontra (by decide)
    omega
  have h100 : 100 * S < 201 * P := by
    have hle := hmul_gen 1251 1253 (by decide) (by omega) (by decide) (by omega)
    have hnum : 100 * (2304 * 1231 * 1249 * 1251 * 1253) <
        201 * (1155 * 1230 * 1248 * (1251 - 1) * (1253 - 1)) := by decide
    have hPpos : 0 < P := by
      dsimp [P]
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) e5))
        (pow_pos hp6.pos e6)) (pow_pos hp7.pos e7)) (pow_pos hp8.pos e8)
    have hlt : 100 * S * (1155 * 1230 * 1248 * (1251 - 1) * (1253 - 1)) <
        201 * P * (1155 * 1230 * 1248 * (1251 - 1) * (1253 - 1)) := by
      calc 100 * S * (1155 * 1230 * 1248 * (1251 - 1) * (1253 - 1))
          = 100 * (S * (1155 * 1230 * 1248 * (1251 - 1) * (1253 - 1))) := by ring
        _ ≤ 100 * (P * (2304 * 1231 * 1249 * 1251 * 1253)) := Nat.mul_le_mul_left 100 hle
        _ = P * (100 * (2304 * 1231 * 1249 * 1251 * 1253)) := by ring
        _ < P * (201 * (1155 * 1230 * 1248 * (1251 - 1) * (1253 - 1))) := Nat.mul_lt_mul_of_pos_left hnum hPpos
        _ = 201 * P * (1155 * 1230 * 1248 * (1251 - 1) * (1253 - 1)) := by ring
    exact Nat.lt_of_mul_lt_mul_right hlt
  exact ⟨hp7_le, hp8_le, h100⟩

private lemma sigma_1155 : sigma 1 1155 = 2304 := by
  have h1155 : (1155 : ℕ) = 3 * 5 * 7 * 11 := by norm_num
  rw [h1155,
    (isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by norm_num : Nat.Coprime (3 * 5 * 7) 11),
    (isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by norm_num : Nat.Coprime (3 * 5) 7),
    (isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by norm_num : Nat.Coprime 3 5)]
  decide

private lemma small_E_subset_sum {n E p6 p7 : ℕ} (hn0 : n ≠ 0)
    (h1155 : 1155 ∣ n) (h1231 : 1231 ∣ n) (hp6_dvd : p6 ∣ n) (hp7_dvd : p7 ∣ n)
    (hp6_cases : p6 = 1249 ∨ p6 = 1259 ∨ p6 = 1277)
    (h67 : p6 + 2 ≤ p7) (hp7_hi : p7 ≤ 2025)
    (hE_lt : E < 3696) (hE_mod12 : E % 12 = 6) :
    ∃ T ⊆ n.divisors, T.sum id = E := by
  have h1231_mem : 1231 ∈ n.divisors := Nat.mem_divisors.mpr ⟨h1231, hn0⟩
  have hp6_mem : p6 ∈ n.divisors := Nat.mem_divisors.mpr ⟨hp6_dvd, hn0⟩
  have hp7_mem : p7 ∈ n.divisors := Nat.mem_divisors.mpr ⟨hp7_dvd, hn0⟩
  have hnot_1231_1155 : ¬ 1231 ∣ 1155 := by decide
  have hnot_p6_1155 : ¬ p6 ∣ 1155 := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
  have hnot_p7_1155 : ¬ p7 ∣ 1155 := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
  by_cases hE1 : E ≤ 2301
  · have hE_good : Good1155 E := by unfold Good1155; omega
    rcases good1155_subset_sum hE_good with ⟨T, hT, hTs⟩
    exact ⟨T, hT.trans (Nat.divisors_subset_of_dvd hn0 h1155), hTs⟩
  · by_cases hE2 : E ≤ 3532
    · by_cases hgap : 2378 ≤ E ∧ E ≤ 2388
      · have hgood : Good1155 (E - p7) := by unfold Good1155; omega
        rcases good1155_subset_sum hgood with ⟨T, hT, hTs⟩
        have hnot : p7 ∉ T := fun hm => hnot_p7_1155 (Nat.mem_divisors.mp (hT hm)).1
        refine ⟨insert p7 T, ?_, ?_⟩
        · intro d hd
          rcases Finset.mem_insert.mp hd with rfl | hdT
          · exact hp7_mem
          · exact (Nat.divisors_subset_of_dvd hn0 h1155) (hT hdT)
        · rw [Finset.sum_insert hnot, id_eq, hTs]; omega
      · have hgood : Good1155 (E - 1231) := by unfold Good1155; omega
        rcases good1155_subset_sum hgood with ⟨T, hT, hTs⟩
        have hnot : 1231 ∉ T := fun hm => hnot_1231_1155 (Nat.mem_divisors.mp (hT hm)).1
        refine ⟨insert 1231 T, ?_, ?_⟩
        · intro d hd
          rcases Finset.mem_insert.mp hd with rfl | hdT
          · exact h1231_mem
          · exact (Nat.divisors_subset_of_dvd hn0 h1155) (hT hdT)
        · rw [Finset.sum_insert hnot, id_eq, hTs]; omega
    · by_cases hgap56 : 1147 ≤ E - 1231 - p6 ∧ E - 1231 - p6 ≤ 1157
      · by_cases hE7 : E - p7 ≤ 2301
        · have hgood : Good1155 (E - p7) := by unfold Good1155; omega
          rcases good1155_subset_sum hgood with ⟨T, hT, hTs⟩
          have hnot : p7 ∉ T := fun hm => hnot_p7_1155 (Nat.mem_divisors.mp (hT hm)).1
          refine ⟨insert p7 T, ?_, ?_⟩
          · intro d hd
            rcases Finset.mem_insert.mp hd with rfl | hdT
            · exact hp7_mem
            · exact (Nat.divisors_subset_of_dvd hn0 h1155) (hT hdT)
          · rw [Finset.sum_insert hnot, id_eq, hTs]; omega
        · by_cases hgap7 : 2378 ≤ E - p7 ∧ E - p7 ≤ 2388
          · have hgood : Good1155 (E - p7 - p6) := by unfold Good1155; omega
            rcases good1155_subset_sum hgood with ⟨T, hT, hTs⟩
            have hnot1 : p6 ∉ T := fun hm => hnot_p6_1155 (Nat.mem_divisors.mp (hT hm)).1
            have hnot2 : p7 ∉ insert p6 T := by
              intro hm; rcases Finset.mem_insert.mp hm with h | h
              · omega
              · exact hnot_p7_1155 (Nat.mem_divisors.mp (hT h)).1
            refine ⟨insert p7 (insert p6 T), ?_, ?_⟩
            · intro d hd
              rcases Finset.mem_insert.mp hd with rfl | hd1
              · exact hp7_mem
              · rcases Finset.mem_insert.mp hd1 with rfl | hdT
                · exact hp6_mem
                · exact (Nat.divisors_subset_of_dvd hn0 h1155) (hT hdT)
            · rw [Finset.sum_insert hnot2, Finset.sum_insert hnot1, id_eq, id_eq, hTs]; omega
          · have hgood : Good1155 (E - p7 - 1231) := by unfold Good1155; omega
            rcases good1155_subset_sum hgood with ⟨T, hT, hTs⟩
            have hnot1 : 1231 ∉ T := fun hm => hnot_1231_1155 (Nat.mem_divisors.mp (hT hm)).1
            have hnot2 : p7 ∉ insert 1231 T := by
              intro hm; rcases Finset.mem_insert.mp hm with h | h
              · omega
              · exact hnot_p7_1155 (Nat.mem_divisors.mp (hT h)).1
            refine ⟨insert p7 (insert 1231 T), ?_, ?_⟩
            · intro d hd
              rcases Finset.mem_insert.mp hd with rfl | hd1
              · exact hp7_mem
              · rcases Finset.mem_insert.mp hd1 with rfl | hdT
                · exact h1231_mem
                · exact (Nat.divisors_subset_of_dvd hn0 h1155) (hT hdT)
            · rw [Finset.sum_insert hnot2, Finset.sum_insert hnot1, id_eq, id_eq, hTs]; omega
      · have hgood : Good1155 (E - 1231 - p6) := by unfold Good1155; omega
        rcases good1155_subset_sum hgood with ⟨T, hT, hTs⟩
        have hnot1 : p6 ∉ T := fun hm => hnot_p6_1155 (Nat.mem_divisors.mp (hT hm)).1
        have hnot2 : 1231 ∉ insert p6 T := by
          intro hm; rcases Finset.mem_insert.mp hm with h | h
          · omega
          · exact hnot_1231_1155 (Nat.mem_divisors.mp (hT h)).1
        refine ⟨insert 1231 (insert p6 T), ?_, ?_⟩
        · intro d hd
          rcases Finset.mem_insert.mp hd with rfl | hd1
          · exact h1231_mem
          · rcases Finset.mem_insert.mp hd1 with rfl | hdT
            · exact hp6_mem
            · exact (Nat.divisors_subset_of_dvd hn0 h1155) (hT hdT)
        · rw [Finset.sum_insert hnot2, Finset.sum_insert hnot1, id_eq, id_eq, hTs]; omega

private theorem solve_case {e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (he5 : 1 ≤ e5) (hp6 : p6.Prime) (hp6_odd : Odd p6) (he6 : 0 < e6)
    (hp6_cases : p6 = 1249 ∨ p6 = 1259 ∨ p6 = 1277)
    (hp7 : p7.Prime) (hp7_odd : Odd p7) (he7 : 0 < e7) (h67 : p6 + 2 ≤ p7)
    (hp8 : p8.Prime) (hp8_odd : Odd p8) (_he8 : 0 < e8) (h78 : p7 + 2 ≤ p8)
    (hweird : (1155 * 1231 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8).Weird) : False := by
  have hp6_lo : 1249 ≤ p6 := by omega
  have hp6_hi : p6 ≤ 1277 := by omega
  set n := 1155 * 1231 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8
  rcases hweird with ⟨hab_n, hnot_pp⟩
  have h1231_p : Nat.Prime 1231 := prime_1231
  have cop_p : ∀ q r : ℕ, q.Prime → r.Prime → q ≠ r → q.Coprime r :=
    fun q r hq hr hne => hq.coprime_iff_not_dvd.mpr fun hd => hne ((Nat.prime_dvd_prime_iff_eq hq hr).mp hd)
  have hcop_1155 : ∀ p : ℕ, p.Prime → 12 < p → (1155 : ℕ).Coprime p := by
    intro p hp h12
    have h1155 : (1155 : ℕ) = 3 * 5 * 7 * 11 := by decide
    rw [h1155]
    exact (((cop_p 3 p (by decide) hp (by omega)).mul_left (cop_p 5 p (by decide) hp (by omega))).mul_left
      (cop_p 7 p (by decide) hp (by omega))).mul_left (cop_p 11 p (by decide) hp (by omega))
  have hcop5 : (1155 : ℕ).Coprime (1231 ^ e5) := (hcop_1155 1231 h1231_p (by decide)).pow_right e5
  have hcop6 : (1155 * 1231 ^ e5).Coprime (p6 ^ e6) :=
    ((hcop_1155 p6 hp6 (by omega)).mul_left ((cop_p 1231 p6 h1231_p hp6 (by omega)).pow_left e5)).pow_right e6
  have hcop7 : (1155 * 1231 ^ e5 * p6 ^ e6).Coprime (p7 ^ e7) :=
    (((hcop_1155 p7 hp7 (by omega)).mul_left ((cop_p 1231 p7 h1231_p hp7 (by omega)).pow_left e5)).mul_left
      ((cop_p p6 p7 hp6 hp7 (by omega)).pow_left e6)).pow_right e7
  have hcop8 : (1155 * 1231 ^ e5 * p6 ^ e6 * p7 ^ e7).Coprime (p8 ^ e8) :=
    ((((hcop_1155 p8 hp8 (by omega)).mul_left ((cop_p 1231 p8 h1231_p hp8 (by omega)).pow_left e5)).mul_left
      ((cop_p p6 p8 hp6 hp8 (by omega)).pow_left e6)).mul_left
      ((cop_p p7 p8 hp7 hp8 (by omega)).pow_left e7)).pow_right e8
  have hsig_n : sigma 1 n = 2304 * powSum 1231 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 := by
    dsimp [n]
    rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop8,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop7,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop6,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop5,
      sigma_1155, sigma_one_apply_prime_pow h1231_p, sigma_one_apply_prime_pow hp6,
      sigma_one_apply_prime_pow hp7, sigma_one_apply_prime_pow hp8]
  have hab_s : 2 * n < sigma 1 n := abundant_sigma hab_n
  have hab_exp : 2 * (1155 * 1231 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) <
      2304 * powSum 1231 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 := by
    rwa [hsig_n] at hab_s
  have ⟨hp7_le, hp8_le, h100⟩ := aux_bounds hp6 hp7 hp8 hp6_lo h67 h78 hab_exp
  set E := sigma 1 n - 2 * n
  have hE_lt_n : E < n := by
    have : 100 * sigma 1 n < 201 * n := by rw [hsig_n]; exact h100
    dsimp [E]; omega
  have hE_100 : 100 * E < n := by
    have : 100 * sigma 1 n < 201 * n := by rw [hsig_n]; exact h100
    dsimp [E]; omega
  have hpp : n.Pseudoperfect := by
    by_cases hE_big : L0 ≤ E
    · set SA0 := 1140 * (1231 * p6)
      have hSA0_lo : 1752771660 ≤ SA0 := by dsimp [SA0]; omega
      have hcop_1155_p6_1231 : (1155 * p6).Coprime 1231 :=
        (hcop_1155 1231 h1231_p (by decide)).mul_left (cop_p p6 1231 hp6 h1231_p (by omega))
      have hcov5 : Covers (1155 * 1231 ^ e5 * p6 ^ 1) L0 (1231 ^ (e5 - 1) * SA0) := by
        have h := mul_lift_iter (by positivity : 1155 * p6 ≠ 0) h1231_p hcop_1155_p6_1231
          (resCovers_1231_of_1155_p6 hp6_lo hp6_hi) (by dsimp [L0]; omega)
          (base_covers_1155_1231_p6 hp6 hp6_lo hp6_hi) (e5 - 1)
        have h1e : 1 + (e5 - 1) = e5 := by omega
        rw [h1e] at h
        have heq : 1155 * p6 * 1231 ^ e5 = 1155 * 1231 ^ e5 * p6 ^ 1 := by ring
        rwa [heq] at h
      have hne5 : 1155 * 1231 ^ e5 ≠ 0 := by positivity
      have hcop_u5_p6 : (1155 * 1231 ^ e5).Coprime p6 :=
        (hcop_1155 p6 hp6 (by omega)).mul_left ((cop_p 1231 p6 h1231_p hp6 (by omega)).pow_left e5)
      have hrc_p6 : ResCovers (1155 * 1231 ^ e5) p6 5000 := by
        have hdvd : 1155 * 1231 ∣ 1155 * 1231 ^ e5 :=
          Nat.mul_dvd_mul_left 1155 ⟨1231 ^ (e5 - 1), by
            calc 1231 ^ e5 = 1231 ^ (1 + (e5 - 1)) := by congr 1; omega
              _ = 1231 * 1231 ^ (e5 - 1) := by ring⟩
        exact resCovers_mono_dvd hne5 hdvd (resCovers_p6_of_1155_1231 hp6_lo hp6_hi)
      have hSA5_ge : SA0 ≤ 1231 ^ (e5 - 1) * SA0 :=
        Nat.le_mul_of_pos_left SA0 (pow_pos (by decide : 0 < 1231) _)
      have hLU6 : p6 * L0 + 5000 ≤ 1231 ^ (e5 - 1) * SA0 := by dsimp [L0]; omega
      have hcov6 : Covers (1155 * 1231 ^ e5 * p6 ^ e6) L0 (p6 ^ (e6 - 1) * (1231 ^ (e5 - 1) * SA0)) := by
        have h := mul_lift_iter hne5 hp6 hcop_u5_p6 hrc_p6 hLU6 hcov5 (e6 - 1)
        have h1e : 1 + (e6 - 1) = e6 := by omega
        rwa [h1e] at h
      set SA6 := p6 ^ (e6 - 1) * (1231 ^ (e5 - 1) * SA0)
      have hSA6_ge : SA0 ≤ SA6 :=
        le_trans hSA5_ge (Nat.le_mul_of_pos_left _ (pow_pos hp6.pos _))
      have ha6 : 1155 * 1231 ^ e5 * p6 ^ e6 ≠ 0 :=
        Nat.mul_ne_zero hne5 (pow_ne_zero e6 hp6.ne_zero)
      have hcop7_1 : (1155 * 1231 ^ e5 * p6 ^ e6).Coprime p7 :=
        ((hcop_1155 p7 hp7 (by omega)).mul_left ((cop_p 1231 p7 h1231_p hp7 (by omega)).pow_left e5)).mul_left
          ((cop_p p6 p7 hp6 hp7 (by omega)).pow_left e6)
      have hcov7 := lift_prime_pow ha6 hp7 hcop7_1 (by decide)
        (by dsimp [L0]; omega)
        (by dsimp [L0]; omega) hcov6 e7
      set SA7 := SA6 * powSum p7 e7
      have hsig7_ge : 1252 ≤ powSum p7 e7 := by
        have := powSum_ge_one_add p7 e7 he7; omega
      have hSA7_ge : 2194470118320 ≤ SA7 := by
        calc 2194470118320 = 1752771660 * 1252 := by decide
          _ ≤ SA6 * powSum p7 e7 := Nat.mul_le_mul (le_trans hSA0_lo hSA6_ge) hsig7_ge
      have ha7 : 1155 * 1231 ^ e5 * p6 ^ e6 * p7 ^ e7 ≠ 0 :=
        Nat.mul_ne_zero ha6 (pow_ne_zero e7 hp7.ne_zero)
      have hcop8_1 : (1155 * 1231 ^ e5 * p6 ^ e6 * p7 ^ e7).Coprime p8 :=
        (((hcop_1155 p8 hp8 (by omega)).mul_left ((cop_p 1231 p8 h1231_p hp8 (by omega)).pow_left e5)).mul_left
          ((cop_p p6 p8 hp6 hp8 (by omega)).pow_left e6)).mul_left
          ((cop_p p7 p8 hp7 hp8 (by omega)).pow_left e7)
      have hcov8 := lift_prime_pow ha7 hp8 hcop8_1 (by decide)
        (by dsimp [L0]; omega)
        (by dsimp [L0]; omega) hcov7 e8
      have hn_le : n ≤ 2 * (SA7 * powSum p8 e8) := by
        have h1231_pow : 1231 ^ e5 = 1231 * 1231 ^ (e5 - 1) := by
          calc 1231 ^ e5 = 1231 ^ (1 + (e5 - 1)) := by congr 1; omega
            _ = 1231 * 1231 ^ (e5 - 1) := by ring
        have hp6_pow : p6 ^ e6 = p6 * p6 ^ (e6 - 1) := by
          calc p6 ^ e6 = p6 ^ (1 + (e6 - 1)) := by congr 1; omega
            _ = p6 * p6 ^ (e6 - 1) := by ring
        have hcoeff : 1155 * 1231 * p6 ≤ 2 * SA0 := by dsimp [SA0]; omega
        have hp7_le_s := pow_le_powSum p7 e7
        have hp8_le_s := pow_le_powSum p8 e8
        calc n = (1155 * 1231 * p6) * (1231 ^ (e5 - 1) * p6 ^ (e6 - 1)) * (p7 ^ e7 * p8 ^ e8) := by
              dsimp [n]; rw [h1231_pow, hp6_pow]; ring
          _ ≤ (2 * SA0) * (1231 ^ (e5 - 1) * p6 ^ (e6 - 1)) * (powSum p7 e7 * powSum p8 e8) :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ hcoeff) (Nat.mul_le_mul hp7_le_s hp8_le_s)
          _ = 2 * (SA7 * powSum p8 e8) := by dsimp [SA7, SA6]; ring
      have hE_le_SA : E ≤ SA7 * powSum p8 e8 := by omega
      rcases hcov8 E hE_big hE_le_SA with ⟨T, hTsub, hTsum⟩
      exact pseudoperfect_of_divisor_sum hab_n hE_lt_n T hTsub hTsum
    · have hE_lt : E < 3696 := Nat.lt_of_not_ge hE_big
      have hn_odd : Odd n := by
        have h1 : Odd (1155 * 1231 ^ e5) := (by decide : Odd 1155).mul ((by decide : Odd 1231).pow)
        exact ((h1.mul hp6_odd.pow).mul hp7_odd.pow).mul hp8_odd.pow
      have h4_sig : 4 ∣ sigma 1 n := by
        rw [hsig_n]
        exact ⟨576 * powSum 1231 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8, by ring⟩
      have h3_sig : 3 ∣ sigma 1 n := by
        rw [hsig_n]
        exact ⟨768 * powSum 1231 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8, by ring⟩
      have h3_n : 3 ∣ n := by
        dsimp [n]; exact ⟨385 * 1231 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8, by ring⟩
      have h3_E : 3 ∣ E := Nat.dvd_sub h3_sig (dvd_mul_of_dvd_right h3_n 2)
      have hE_mod4 : E % 4 = 2 := by
        rcases hn_odd with ⟨k, hk⟩
        rcases h4_sig with ⟨q, hq⟩
        dsimp [E]; omega
      have hE_mod12 : E % 12 = 6 := by
        rcases h3_E with ⟨k, hk⟩
        omega
      have hn0 : n ≠ 0 := by
        dsimp [n]
        exact Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero (by decide)
          (pow_ne_zero e5 h1231_p.ne_zero)) (pow_ne_zero e6 hp6.ne_zero))
          (pow_ne_zero e7 hp7.ne_zero)) (pow_ne_zero e8 hp8.ne_zero)
      have h1155_dvd : 1155 ∣ n := by
        dsimp [n]; exact ⟨1231 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8, by ring⟩
      have h1231_dvd : 1231 ∣ n := by
        dsimp [n]
        have h1 : 1231 ∣ 1231 ^ e5 := dvd_pow_self 1231 (Nat.ne_of_gt he5)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 1155) _) _) _
      have hp6_dvd : p6 ∣ n := by
        dsimp [n]
        have h1 : p6 ∣ p6 ^ e6 := dvd_pow_self p6 (Nat.ne_of_gt he6)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 _) _) _
      have hp7_dvd : p7 ∣ n := by
        dsimp [n]
        have h1 : p7 ∣ p7 ^ e7 := dvd_pow_self p7 (Nat.ne_of_gt he7)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 _) _
      rcases small_E_subset_sum hn0 h1155_dvd h1231_dvd hp6_dvd hp7_dvd
        hp6_cases h67 hp7_le hE_lt hE_mod12 with ⟨T, hT, hTs⟩
      exact pseudoperfect_of_divisor_sum hab_n hE_lt_n T hT hTs
  exact hnot_pp hpp

private lemma forall2_append_singleton {α β : Type*} {R : α → β → Prop}
    {l1 : List α} {l2 : List β} {a : α} {b : β}
    (h : List.Forall₂ R l1 l2) (hab : R a b) :
    List.Forall₂ R (l1 ++ [a]) (l2 ++ [b]) := by
  induction h with
  | nil => exact List.Forall₂.cons hab List.Forall₂.nil
  | cons h1 _ ih => exact List.Forall₂.cons h1 ih

private theorem main_solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H4_R1_H3_R2.H1 := by
  intro ⟨h1237, h1279, h1281⟩ xs ys ⟨hxs, hys_fold, hys_len⟩ hpw n0 hlt hweird hdef
  rcases ys with _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | _⟩⟩⟩ <;> simp at hys_len
  simp only [List.foldr_cons, List.foldr_nil] at hys_fold
  rcases hys_fold with ⟨hp6_ge, hgt2, hp6, hp6_odd, he6_pos, hrest⟩
  by_cases h1281_le : 1281 ≤ y1.1
  · exact h1281 xs [y1, y2, y3] ⟨hxs, ⟨h1281_le, hgt2, hp6, hp6_odd, he6_pos, hrest⟩, rfl⟩ hpw hlt hweird hdef
  · by_cases hy1_1237 : y1.1 = 1237
    · have hxs' : List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
          x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
          [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1231,1,false),(1237,1,false)] (xs ++ [y1]) :=
        forall2_append_singleton hxs ⟨hp6, hy1_1237.symm, he6_pos, by intro h; cases h⟩
      have hrest' : ([y2, y3].foldr (fun x rest cutoff =>
          cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
          (fun _ : ℕ => True) 1239) := by rw [hy1_1237] at hrest; exact hrest
      have happ : (xs ++ [y1]) ++ [y2, y3] = xs ++ [y1, y2, y3] := by simp
      have hpw' : (∀ x ∈ (xs ++ [y1]) ++ [y2, y3], x.1.Prime) ∧
          ((xs ++ [y1]) ++ [y2, y3]).Pairwise (fun x y => x.1 < y.1) := by rw [happ]; exact hpw
      have hn_eq : (((xs ++ [y1]) ++ [y2, y3]).map fun (p, e) => p ^ e).prod = n0 := by rw [happ]
      exact h1237 (xs ++ [y1]) [y2, y3] ⟨hxs', hrest', rfl⟩ hpw'
        (hn_eq ▸ hlt) (hn_eq ▸ hweird) (hn_eq ▸ hdef)
    · by_cases hy1_1279 : y1.1 = 1279
      · have hxs' : List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
            x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
            [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1231,1,false),(1279,1,false)] (xs ++ [y1]) :=
          forall2_append_singleton hxs ⟨hp6, hy1_1279.symm, he6_pos, by intro h; cases h⟩
        have hrest' : ([y2, y3].foldr (fun x rest cutoff =>
            cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
            (fun _ : ℕ => True) 1281) := by rw [hy1_1279] at hrest; exact hrest
        have happ : (xs ++ [y1]) ++ [y2, y3] = xs ++ [y1, y2, y3] := by simp
        have hpw' : (∀ x ∈ (xs ++ [y1]) ++ [y2, y3], x.1.Prime) ∧
            ((xs ++ [y1]) ++ [y2, y3]).Pairwise (fun x y => x.1 < y.1) := by rw [happ]; exact hpw
        have hn_eq : (((xs ++ [y1]) ++ [y2, y3]).map fun (p, e) => p ^ e).prod = n0 := by rw [happ]
        exact h1279 (xs ++ [y1]) [y2, y3] ⟨hxs', hrest', rfl⟩ hpw'
          (hn_eq ▸ hlt) (hn_eq ▸ hweird) (hn_eq ▸ hdef)
      · have hp6_cases : y1.1 = 1249 ∨ y1.1 = 1259 ∨ y1.1 = 1277 := by
          rcases hp6_odd with ⟨k, hk⟩
          have hcand : y1.1 = 1233 ∨ y1.1 = 1235 ∨ y1.1 = 1239 ∨ y1.1 = 1241 ∨
              y1.1 = 1243 ∨ y1.1 = 1245 ∨ y1.1 = 1247 ∨ y1.1 = 1249 ∨
              y1.1 = 1251 ∨ y1.1 = 1253 ∨ y1.1 = 1255 ∨ y1.1 = 1257 ∨
              y1.1 = 1259 ∨ y1.1 = 1261 ∨ y1.1 = 1263 ∨ y1.1 = 1265 ∨
              y1.1 = 1267 ∨ y1.1 = 1269 ∨ y1.1 = 1271 ∨ y1.1 = 1273 ∨
              y1.1 = 1275 ∨ y1.1 = 1277 := by omega
          rcases hcand with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
          · rw [h] at hp6; rcases hp6.eq_one_or_self_of_dvd 3 ⟨411, rfl⟩ with h1 | h1 <;> omega
          · rw [h] at hp6; rcases hp6.eq_one_or_self_of_dvd 5 ⟨247, rfl⟩ with h1 | h1 <;> omega
          · rw [h] at hp6; rcases hp6.eq_one_or_self_of_dvd 3 ⟨413, rfl⟩ with h1 | h1 <;> omega
          · rw [h] at hp6; rcases hp6.eq_one_or_self_of_dvd 17 ⟨73, rfl⟩ with h1 | h1 <;> omega
          · rw [h] at hp6; rcases hp6.eq_one_or_self_of_dvd 11 ⟨113, rfl⟩ with h1 | h1 <;> omega
          · rw [h] at hp6; rcases hp6.eq_one_or_self_of_dvd 3 ⟨415, rfl⟩ with h1 | h1 <;> omega
          · rw [h] at hp6; rcases hp6.eq_one_or_self_of_dvd 29 ⟨43, rfl⟩ with h1 | h1 <;> omega
          · exact Or.inl h
          · rw [h] at hp6; rcases hp6.eq_one_or_self_of_dvd 3 ⟨417, rfl⟩ with h1 | h1 <;> omega
          · rw [h] at hp6; rcases hp6.eq_one_or_self_of_dvd 7 ⟨179, rfl⟩ with h1 | h1 <;> omega
          · rw [h] at hp6; rcases hp6.eq_one_or_self_of_dvd 5 ⟨251, rfl⟩ with h1 | h1 <;> omega
          · rw [h] at hp6; rcases hp6.eq_one_or_self_of_dvd 3 ⟨419, rfl⟩ with h1 | h1 <;> omega
          · exact Or.inr (Or.inl h)
          · rw [h] at hp6; rcases hp6.eq_one_or_self_of_dvd 13 ⟨97, rfl⟩ with h1 | h1 <;> omega
          · rw [h] at hp6; rcases hp6.eq_one_or_self_of_dvd 3 ⟨421, rfl⟩ with h1 | h1 <;> omega
          · rw [h] at hp6; rcases hp6.eq_one_or_self_of_dvd 5 ⟨253, rfl⟩ with h1 | h1 <;> omega
          · rw [h] at hp6; rcases hp6.eq_one_or_self_of_dvd 7 ⟨181, rfl⟩ with h1 | h1 <;> omega
          · rw [h] at hp6; rcases hp6.eq_one_or_self_of_dvd 3 ⟨423, rfl⟩ with h1 | h1 <;> omega
          · rw [h] at hp6; rcases hp6.eq_one_or_self_of_dvd 31 ⟨41, rfl⟩ with h1 | h1 <;> omega
          · rw [h] at hp6; rcases hp6.eq_one_or_self_of_dvd 19 ⟨67, rfl⟩ with h1 | h1 <;> omega
          · rw [h] at hp6; rcases hp6.eq_one_or_self_of_dvd 3 ⟨425, rfl⟩ with h1 | h1 <;> omega
          · exact Or.inr (Or.inr h)
        rcases xs with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | _⟩⟩⟩⟩⟩ <;> simp at hxs
        rcases hxs with ⟨h1, h2, h3, h4, h5⟩
        rcases h1 with ⟨_, hx1_p, _, he1⟩
        rcases h2 with ⟨_, hx2_p, _, he2⟩
        rcases h3 with ⟨_, hx3_p, _, he3⟩
        rcases h4 with ⟨_, hx4_p, _, he4⟩
        rcases h5 with ⟨_, hx5_p, he5⟩
        rcases hrest with ⟨h67, _, hp7, hp7_odd, he7_pos, h78, _, hp8, hp8_odd, he8_pos, _⟩
        have hn_eq : n0 = 1155 * 1231 ^ x5.2 * y1.1 ^ y1.2 * y2.1 ^ y2.2 * y3.1 ^ y3.2 := by
          dsimp only [n0]
          simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
            List.prod_nil, ← hx1_p, ← hx2_p, ← hx3_p, ← hx4_p, ← hx5_p, ← he1, ← he2, ← he3, ← he4]
          ring
        rw [hn_eq] at hweird
        exact solve_case he5 hp6 hp6_odd he6_pos hp6_cases
          hp7 hp7_odd he7_pos h67 hp8 hp8_odd he8_pos h78 hweird

end Erdos470Slice1231From1233To1281

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H4_R1_H3_R2.H1 :=
  Erdos470Slice1231From1233To1281.main_solution
