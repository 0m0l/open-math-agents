import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H4_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
Pure zero-search parametric algebraic proof of hypothesis H2 for `1471 <= p5 < 1487`
(`closes [3, 5, 7, 11] 1471 1487 4 (10 ^ 21)`).

The only primes in `[1471, 1487)` are `p5 in {1471, 1481, 1483}`. Abundancy immediately gives
`p6 <= 1560`, `p7 <= 1610`, `p8 <= 1775`, and `100 * sigma(n) < 201 * n`. To avoid the twin-prime
gap `p6 - p5 = 2` at `(1481, 1483)` uniformly, we build the algebraic covering base on `(p5, p7)`
(where `p7 - p5 >= 4` always!), lift `p5^e5` and `p7^e7` via `ResCovers` (`R = 6500`), lift
`p6^e6` and `p8^e8` via `lift_prime_pow`, and handle `E < 3 * p5 + 3` via `small_E_subset_sum`.
-/

namespace Erdos470Range1471To1487

open ArithmeticFunction Finset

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

/- ### Part 3: Parametric algebraic covering of [3*p5 + 3, 1140 * p5 * q] for 1471 <= p5 <= 1483, p5 + 4 <= q <= 1610 -/

private def Covers (a L U : ℕ) : Prop :=
  ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ a.divisors, T.sum id = t

private lemma good_pair_p5 {p5 s : ℕ} (hp5_lo : 1471 ≤ p5) (hp5_hi : p5 ≤ 1483)
    (hr : s % p5 ≤ 1146 ∨ 1158 ≤ s % p5)
    (hq1 : Good1155 (s / p5))
    (hq2 : 1 ≤ s / p5 → Good1155 (s / p5 - 1))
    (hge : 3 ≤ s) :
    ∃ x w, Good1155 x ∧ Good1155 w ∧ w + p5 * x = s := by
  have hp5_pos : 0 < p5 := by omega
  have hdiv : p5 * (s / p5) + s % p5 = s := Nat.div_add_mod s p5
  have hmod : s % p5 < p5 := Nat.mod_lt s hp5_pos
  by_cases hr2 : s % p5 = 2
  · have hqpos : 1 ≤ s / p5 := by
      cases hq : s / p5 with
      | zero => rw [hq, mul_zero, zero_add] at hdiv; omega
      | succ _ => omega
    refine ⟨s / p5 - 1, p5 + 2, hq2 hqpos, Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)), ?_⟩
    have hmul : p5 * (s / p5 - 1) + p5 = p5 * (s / p5) := by
      cases h : s / p5 with
      | zero => omega
      | succ k => simp [Nat.mul_succ]
    omega
  · refine ⟨s / p5, s % p5, hq1, ?_, by omega⟩
    unfold Good1155; omega

private lemma stepA_2600k {p5 q t : ℕ}
    (hp5_lo : 1471 ≤ p5) (hp5_hi : p5 ≤ 1483)
    (hq_lo : p5 + 4 ≤ q) (hq_hi : q ≤ 1610)
    (hlo : 3 * p5 + 3 ≤ t) (hhi : t ≤ 2600000) :
    ∃ y x w, y ≤ 18 ∧ Good1155 y ∧ Good1155 x ∧ Good1155 w ∧ w + p5 * x + q * y = t := by
  have hp5_pos : 0 < p5 := by omega
  set d := q - p5
  have hd_lo : 4 ≤ d := by omega
  have hd_hi : d ≤ 139 := by omega
  by_cases h1 : t ≤ 3 * p5 + 1146
  · exact ⟨0, 3, t - 3 * p5, by omega, Or.inl rfl, Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩)),
      Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)), by omega⟩
  · by_cases h2 : t ≤ 3 * p5 + 1157
    · exact ⟨3, 0, t - 3 * q, by omega, Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩)), Or.inl rfl,
        Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)), by omega⟩
    · by_cases h3 : t ≤ 4 * p5 - 1
      · exact ⟨0, 3, t - 3 * p5, by omega, Or.inl rfl, Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩)),
          Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)), by omega⟩
      · set q0 := t / p5
        set r0 := t % p5
        have hdiv : p5 * q0 + r0 = t := Nat.div_add_mod t p5
        have hmod : r0 < p5 := Nat.mod_lt t hp5_pos
        have hq0_ge : 4 ≤ q0 := (Nat.le_div_iff_mul_le hp5_pos).mpr (by omega)
        have hq0_lt : q0 < 1768 := (Nat.div_lt_iff_lt_mul hp5_pos).mpr (by omega)
        by_cases hqgap : 1147 ≤ q0 ∧ q0 ≤ 1161
        · set s1 := t - 15 * q
          have ht_lo : 1130 * p5 + 15 * q ≤ t := by
            have h1 : 1147 * p5 ≤ p5 * q0 := by nlinarith only [hqgap.1]
            omega
          have ht_hi : t < 1147 * p5 + 15 * q := by
            have h1 : p5 * q0 ≤ 1161 * p5 := by nlinarith only [hqgap.2]
            omega
          have hs1_ge : 1130 * p5 ≤ s1 := by omega
          have hs1_lt : s1 < 1147 * p5 := by omega
          set q1 := s1 / p5
          set r1 := s1 % p5
          have hdiv1 : p5 * q1 + r1 = s1 := Nat.div_add_mod s1 p5
          have hmod1 : r1 < p5 := Nat.mod_lt s1 hp5_pos
          have hq1_ge : 1130 ≤ q1 := (Nat.le_div_iff_mul_le hp5_pos).mpr hs1_ge
          have hq1_lt : q1 < 1147 := (Nat.div_lt_iff_lt_mul hp5_pos).mpr hs1_lt
          by_cases hr1gap : 1147 ≤ r1 ∧ r1 ≤ 1157
          · refine ⟨18, q1 - 3, r1 - 3 * d, by omega,
              Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩)),
              Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)),
              Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)), ?_⟩
            have hmul : p5 * (q1 - 3) + 3 * p5 = p5 * q1 := by
              have : q1 = (q1 - 3) + 3 := by omega
              conv_rhs => rw [this]
              rw [mul_add]; ring
            omega
          · rcases good_pair_p5 hp5_lo hp5_hi (s := s1) (by omega)
              (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
              (fun _ => Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))) (by omega) with ⟨x, w, hx, hw, hxw⟩
            exact ⟨15, x, w, by omega, Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩)), hx, hw, by omega⟩
        · by_cases hrgap : 1147 ≤ r0 ∧ r0 ≤ 1157
          · by_cases hq5 : q0 = 5
            · refine ⟨4, 1, r0 - 4 * d, by omega,
                Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩)),
                Or.inr (Or.inl rfl),
                Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)), ?_⟩
              rw [hq5] at hdiv; omega
            · refine ⟨3, q0 - 3, r0 - 3 * d, by omega,
                Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩)), ?_,
                Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)), ?_⟩
              · unfold Good1155; omega
              · have hmul : p5 * (q0 - 3) + 3 * p5 = p5 * q0 := by
                  have : q0 = (q0 - 3) + 3 := by omega
                  conv_rhs => rw [this]
                  rw [mul_add]; ring
                omega
          · have hq1g : Good1155 q0 := by unfold Good1155; omega
            have hq2g : 1 ≤ q0 → Good1155 (q0 - 1) := by intro _; unfold Good1155; omega
            rcases good_pair_p5 hp5_lo hp5_hi (s := t) (by omega) hq1g hq2g (by omega) with ⟨x, w, hx, hw, hxw⟩
            exact ⟨0, x, w, by omega, Or.inl rfl, hx, hw, by omega⟩

private lemma stepA_4800k {p5 q t : ℕ}
    (hp5_lo : 1471 ≤ p5) (hp5_hi : p5 ≤ 1483)
    (hq_lo : p5 + 4 ≤ q) (hq_hi : q ≤ 1610)
    (hlo : 3 * p5 + 3 ≤ t) (hhi : t ≤ 4800000) :
    ∃ y x w, Good1155 y ∧ Good1155 x ∧ Good1155 w ∧ w + p5 * x + q * y = t := by
  by_cases hle : t ≤ 2600000
  · rcases stepA_2600k hp5_lo hp5_hi hq_lo hq_hi hlo hle with ⟨y, x, w, _, hy, hx, hw, heq⟩
    exact ⟨y, x, w, hy, hx, hw, heq⟩
  · rcases stepA_2600k hp5_lo hp5_hi hq_lo hq_hi (t := t - 1550 * q) (by omega) (by omega) with
      ⟨y, x, w, hy18, _, hx, hw, heq⟩
    refine ⟨y + 1550, x, w, Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)), hx, hw, ?_⟩
    have : q * (y + 1550) = q * y + 1550 * q := by ring
    omega

private lemma stepB_decomp {p5 q t : ℕ}
    (hp5_lo : 1471 ≤ p5) (hp5_hi : p5 ≤ 1483)
    (hq_lo : p5 + 4 ≤ q) (hq_hi : q ≤ 1610)
    (hlo : 3 * p5 + 3 ≤ t) (hhi : t ≤ 1140 * (p5 * q)) :
    ∃ z y x w, Good1155 z ∧ Good1155 y ∧ Good1155 x ∧ Good1155 w ∧
      w + p5 * x + q * y + (p5 * q) * z = t := by
  set P := p5 * q
  have hP_lo : 2169725 ≤ P := by dsimp [P]; nlinarith
  have hP_hi : P ≤ 2390850 := by dsimp [P]; nlinarith
  have hP_pos : 0 < P := by omega
  by_cases h1 : t ≤ 4800000
  · rcases stepA_4800k hp5_lo hp5_hi hq_lo hq_hi hlo h1 with ⟨y, x, w, hy, hx, hw, heq⟩
    exact ⟨0, y, x, w, Or.inl rfl, hy, hx, hw, by omega⟩
  · by_cases h2 : t ≤ 4800000 + P
    · rcases stepA_4800k hp5_lo hp5_hi hq_lo hq_hi (t := t - P) (by omega) (by omega) with ⟨y, x, w, hy, hx, hw, heq⟩
      exact ⟨1, y, x, w, Or.inr (Or.inl rfl), hy, hx, hw, by omega⟩
    · set z := (t - (3 * p5 + 3)) / P
      set u := t - P * z
      have hdiv : P * z + (t - (3 * p5 + 3)) % P = t - (3 * p5 + 3) := Nat.div_add_mod (t - (3 * p5 + 3)) P
      have hmod := Nat.mod_lt (t - (3 * p5 + 3)) hP_pos
      have hz_lo : 3 ≤ z := (Nat.le_div_iff_mul_le hP_pos).mpr (by omega)
      have hz_lt : z < 1140 := (Nat.div_lt_iff_lt_mul hP_pos).mpr (by omega)
      have hz_hi : z ≤ 1146 := by omega
      have hu_lo : 3 * p5 + 3 ≤ u := by dsimp [u]; omega
      have hu_hi : u ≤ 4800000 := by dsimp [u]; omega
      rcases stepA_4800k hp5_lo hp5_hi hq_lo hq_hi hu_lo hu_hi with ⟨y, x, w, hy, hx, hw, heq⟩
      exact ⟨z, y, x, w, Or.inr (Or.inr (Or.inl ⟨hz_lo, hz_hi⟩)), hy, hx, hw, by omega⟩

private lemma base_covers_1155_p5_q {p5 q : ℕ} (hp5 : p5.Prime) (hq : q.Prime)
    (hp5_lo : 1471 ≤ p5) (hp5_hi : p5 ≤ 1483)
    (hq_lo : p5 + 4 ≤ q) (hq_hi : q ≤ 1610) :
    Covers (1155 * q * p5 ^ 1) (3 * p5 + 3) (1140 * (p5 * q)) := by
  have hne : 1155 * q * p5 ^ 1 ≠ 0 := by
    have : 0 < q := by omega
    have : 0 < p5 := by omega
    positivity
  have hnot_p5_1155 : ¬ p5 ∣ 1155 := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
  have hnot_q_1155 : ¬ q ∣ 1155 := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
  have hnot_p5_q : ¬ p5 ∣ q := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq hp5 hq).mp hd; omega
  have hnot_q_p5 : ¬ q ∣ p5 := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq hq hp5).mp hd; omega
  intro t hlo hhi
  rcases stepB_decomp hp5_lo hp5_hi hq_lo hq_hi hlo hhi with ⟨z, y, x, w, hz, hy, hx, hw, heq⟩
  rcases good1155_subset_sum hw with ⟨Tw, hTw, hTw_s⟩
  rcases good1155_subset_sum hx with ⟨Tx, hTx, hTx_s⟩
  rcases good1155_subset_sum hy with ⟨Ty, hTy, hTy_s⟩
  rcases good1155_subset_sum hz with ⟨Tz, hTz, hTz_s⟩
  set S1 := Tw
  set S2 := Tx.image (p5 * ·)
  set S3 := Ty.image (q * ·)
  set S4 := Tz.image ((p5 * q) * ·)
  have hsub1 : S1 ⊆ (1155 * q * p5 ^ 1).divisors :=
    hTw.trans (Nat.divisors_subset_of_dvd hne ⟨q * p5, by ring⟩)
  have hsub2 : S2 ⊆ (1155 * q * p5 ^ 1).divisors := by
    intro a ha; rcases Finset.mem_image.mp ha with ⟨d, hd, rfl⟩
    rcases (Nat.mem_divisors.mp (hTx hd)).1 with ⟨r, hr⟩
    exact Nat.mem_divisors.mpr ⟨⟨q * r, by calc 1155 * q * p5 ^ 1 = (d * r) * q * p5 := by rw [hr]; ring
      _ = (p5 * d) * (q * r) := by ring⟩, hne⟩
  have hsub3 : S3 ⊆ (1155 * q * p5 ^ 1).divisors := by
    intro a ha; rcases Finset.mem_image.mp ha with ⟨d, hd, rfl⟩
    rcases (Nat.mem_divisors.mp (hTy hd)).1 with ⟨r, hr⟩
    exact Nat.mem_divisors.mpr ⟨⟨p5 * r, by calc 1155 * q * p5 ^ 1 = (d * r) * q * p5 := by rw [hr]; ring
      _ = (q * d) * (p5 * r) := by ring⟩, hne⟩
  have hsub4 : S4 ⊆ (1155 * q * p5 ^ 1).divisors := by
    intro a ha; rcases Finset.mem_image.mp ha with ⟨d, hd, rfl⟩
    rcases (Nat.mem_divisors.mp (hTz hd)).1 with ⟨r, hr⟩
    exact Nat.mem_divisors.mpr ⟨⟨r, by calc 1155 * q * p5 ^ 1 = (d * r) * q * p5 := by rw [hr]; ring
      _ = (p5 * q * d) * r := by ring⟩, hne⟩
  have hp5_not_1 : ∀ a ∈ S1, ¬ p5 ∣ a := fun a ha hd =>
    hnot_p5_1155 (dvd_trans hd (Nat.mem_divisors.mp (hTw ha)).1)
  have hq_not_1 : ∀ a ∈ S1, ¬ q ∣ a := fun a ha hd =>
    hnot_q_1155 (dvd_trans hd (Nat.mem_divisors.mp (hTw ha)).1)
  have hp5_dvd_2 : ∀ a ∈ S2, p5 ∣ a := fun a ha => by
    rcases Finset.mem_image.mp ha with ⟨d, _, rfl⟩; exact dvd_mul_right p5 d
  have hq_not_2 : ∀ a ∈ S2, ¬ q ∣ a := fun a ha hd => by
    rcases Finset.mem_image.mp ha with ⟨d, hdT, rfl⟩
    rcases hq.dvd_mul.mp hd with h | h
    · exact hnot_q_p5 h
    · exact hnot_q_1155 (dvd_trans h (Nat.mem_divisors.mp (hTx hdT)).1)
  have hp5_not_3 : ∀ a ∈ S3, ¬ p5 ∣ a := fun a ha hd => by
    rcases Finset.mem_image.mp ha with ⟨d, hdT, rfl⟩
    rcases hp5.dvd_mul.mp hd with h | h
    · exact hnot_p5_q h
    · exact hnot_p5_1155 (dvd_trans h (Nat.mem_divisors.mp (hTy hdT)).1)
  have hq_dvd_3 : ∀ a ∈ S3, q ∣ a := fun a ha => by
    rcases Finset.mem_image.mp ha with ⟨d, _, rfl⟩; exact dvd_mul_right q d
  have hp5_dvd_4 : ∀ a ∈ S4, p5 ∣ a := fun a ha => by
    rcases Finset.mem_image.mp ha with ⟨d, _, rfl⟩; exact ⟨q * d, by ring⟩
  have hq_dvd_4 : ∀ a ∈ S4, q ∣ a := fun a ha => by
    rcases Finset.mem_image.mp ha with ⟨d, _, rfl⟩; exact ⟨p5 * d, by ring⟩
  have hd12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun a h1 h2 => hp5_not_1 a h1 (hp5_dvd_2 a h2)
  have hd12_3 : Disjoint (S1 ∪ S2) S3 := Finset.disjoint_left.mpr fun a h12 h3 => by
    rcases Finset.mem_union.mp h12 with h1 | h2
    · exact hq_not_1 a h1 (hq_dvd_3 a h3)
    · exact hq_not_2 a h2 (hq_dvd_3 a h3)
  have hd123_4 : Disjoint (S1 ∪ S2 ∪ S3) S4 := Finset.disjoint_left.mpr fun a h123 h4 => by
    rcases Finset.mem_union.mp h123 with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · exact hp5_not_1 a h1 (hp5_dvd_4 a h4)
      · exact hq_not_2 a h2 (hq_dvd_4 a h4)
    · exact hp5_not_3 a h3 (hp5_dvd_4 a h4)
  refine ⟨S1 ∪ S2 ∪ S3 ∪ S4, Finset.union_subset (Finset.union_subset (Finset.union_subset hsub1 hsub2) hsub3) hsub4, ?_⟩
  rw [Finset.sum_union hd123_4, Finset.sum_union hd12_3, Finset.sum_union hd12]
  have hs2 : S2.sum id = p5 * x := by
    rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp5.pos h)]
    simp only [id_eq] at hTx_s ⊢; rw [← Finset.mul_sum, hTx_s]
  have hs3 : S3.sum id = q * y := by
    rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hq.pos h)]
    simp only [id_eq] at hTy_s ⊢; rw [← Finset.mul_sum, hTy_s]
  have hs4 : S4.sum id = (p5 * q) * z := by
    rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp5.pos hq.pos) h)]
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

private lemma resCovers_p5_of_1155_q {p5 q : ℕ}
    (hp5_lo : 1471 ≤ p5) (hp5_hi : p5 ≤ 1483) (hq_lo : p5 + 4 ≤ q) (hq_hi : q ≤ 1610) :
    ResCovers (1155 * q) p5 6500 := by
  have hne : 1155 * q ≠ 0 := by
    have : 0 < q := by omega
    positivity
  have h3q_mem : 3 * q ∈ (1155 * q).divisors :=
    Nat.mem_divisors.mpr ⟨⟨385, by ring⟩, hne⟩
  have hnot_3q : ¬ 3 * q ∣ 1155 := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
  intro r hr
  by_cases hgap : 1147 ≤ r ∧ r ≤ 1157
  · rcases good1155_subset_sum (x := r - 3 * (q - p5)) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))) with ⟨T, hT, hTs⟩
    have hnot : 3 * q ∉ T := fun hmem => hnot_3q (Nat.mem_divisors.mp (hT hmem)).1
    have hmod : (3 * q + (r - 3 * (q - p5))) % p5 = r := by
      have heq : 3 * q + (r - 3 * (q - p5)) = r + p5 * 3 := by omega
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    refine ⟨3 * q + (r - 3 * (q - p5)), by omega, hmod, insert (3 * q) T, ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_insert.mp hd with rfl | hdT
      · exact h3q_mem
      · exact (Nat.divisors_subset_of_dvd hne (dvd_mul_right 1155 q)) (hT hdT)
    · rw [Finset.sum_insert hnot, id_eq, hTs]
  · by_cases hr2 : r = 2
    · subst hr2
      rcases good1155_subset_sum (x := p5 + 2) (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))) with ⟨T, hT, hTs⟩
      have hmod : (p5 + 2) % p5 = 2 := by
        rw [Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      exact ⟨p5 + 2, by omega, hmod, T, hT.trans (Nat.divisors_subset_of_dvd hne (dvd_mul_right 1155 q)), hTs⟩
    · have hg : Good1155 r := by unfold Good1155; omega
      rcases good1155_subset_sum hg with ⟨T, hT, hTs⟩
      exact ⟨r, by omega, Nat.mod_eq_of_lt hr, T, hT.trans (Nat.divisors_subset_of_dvd hne (dvd_mul_right 1155 q)), hTs⟩

private lemma resCovers_q_of_1155_p5 {p5 q : ℕ}
    (hp5_lo : 1471 ≤ p5) (hp5_hi : p5 ≤ 1483) (hq_lo : p5 + 4 ≤ q) (hq_hi : q ≤ 1610) :
    ResCovers (1155 * p5) q 6500 := by
  have hne : 1155 * p5 ≠ 0 := by
    have : 0 < p5 := by omega
    positivity
  have h3p5_mem : 3 * p5 ∈ (1155 * p5).divisors :=
    Nat.mem_divisors.mpr ⟨⟨385, by ring⟩, hne⟩
  have hnot_3p5 : ¬ 3 * p5 ∣ 1155 := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
  intro r hr
  by_cases hgap : 1147 ≤ r ∧ r ≤ 1157
  · rcases good1155_subset_sum (x := r + 3 * (q - p5)) (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))) with ⟨T, hT, hTs⟩
    have hnot : 3 * p5 ∉ T := fun hmem => hnot_3p5 (Nat.mem_divisors.mp (hT hmem)).1
    have hmod : (3 * p5 + (r + 3 * (q - p5))) % q = r := by
      have heq : 3 * p5 + (r + 3 * (q - p5)) = r + q * 3 := by omega
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    refine ⟨3 * p5 + (r + 3 * (q - p5)), by omega, hmod, insert (3 * p5) T, ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_insert.mp hd with rfl | hdT
      · exact h3p5_mem
      · exact (Nat.divisors_subset_of_dvd hne (dvd_mul_right 1155 p5)) (hT hdT)
    · rw [Finset.sum_insert hnot, id_eq, hTs]
  · by_cases hr2 : r = 2
    · subst hr2
      rcases good1155_subset_sum (x := q + 2) (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))) with ⟨T, hT, hTs⟩
      have hmod : (q + 2) % q = 2 := by
        rw [Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      exact ⟨q + 2, by omega, hmod, T, hT.trans (Nat.divisors_subset_of_dvd hne (dvd_mul_right 1155 p5)), hTs⟩
    · have hg : Good1155 r := by unfold Good1155; omega
      rcases good1155_subset_sum hg with ⟨T, hT, hTs⟩
      exact ⟨r, by omega, Nat.mod_eq_of_lt hr, T, hT.trans (Nat.divisors_subset_of_dvd hne (dvd_mul_right 1155 p5)), hTs⟩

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
      rcases hd_dvd with ⟨r, hr⟩
      exact ⟨r, by calc u * p ^ (k + 1) = p * (u * p ^ k) := by ring
        _ = p * (d * r) := by rw [hr]
        _ = (p * d) * r := by ring⟩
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

private lemma aux_bounds {p5 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp5_ge : 1471 ≤ p5) (h56 : p5 + 2 ≤ p6) (h67 : p6 + 2 ≤ p7) (h78 : p7 + 2 ≤ p8)
    (hab : 2 * (1155 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) <
           2304 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8) :
    p6 ≤ 1560 ∧ p7 ≤ 1610 ∧ p8 ≤ 1775 ∧
      100 * (2304 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8) <
      201 * (1155 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) := by
  have r5 := powSum_ratio_le (e := e5) hp5 (by decide) hp5_ge
  set P := 1155 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8
  set S := 2304 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8
  have hmul_gen : ∀ q6 q7 q8, 2 ≤ q6 → q6 ≤ p6 → 2 ≤ q7 → q7 ≤ p7 → 2 ≤ q8 → q8 ≤ p8 →
      S * (1155 * 1470 * (q6 - 1) * (q7 - 1) * (q8 - 1)) ≤ P * (2304 * 1471 * q6 * q7 * q8) := by
    intro q6 q7 q8 hq6_2 hq6 hq7_2 hq7 hq8_2 hq8
    have r6 := powSum_ratio_le (e := e6) hp6 hq6_2 hq6
    have r7 := powSum_ratio_le (e := e7) hp7 hq7_2 hq7
    have r8 := powSum_ratio_le (e := e8) hp8 hq8_2 hq8
    have hc := Nat.mul_le_mul (Nat.mul_le_mul r5 r6) (Nat.mul_le_mul r7 r8)
    calc S * (1155 * 1470 * (q6 - 1) * (q7 - 1) * (q8 - 1))
        = (1155 * 2304) * (((powSum p5 e5 * (1471 - 1)) * (powSum p6 e6 * (q6 - 1))) *
          ((powSum p7 e7 * (q7 - 1)) * (powSum p8 e8 * (q8 - 1)))) := by dsimp [S]; ring
      _ ≤ (1155 * 2304) * (((p5 ^ e5 * 1471) * (p6 ^ e6 * q6)) *
          ((p7 ^ e7 * q7) * (p8 ^ e8 * q8))) := Nat.mul_le_mul_left _ hc
      _ = P * (2304 * 1471 * q6 * q7 * q8) := by dsimp [P]; ring
  have hp6_le : p6 ≤ 1560 := by
    by_contra! hgt
    have hle := hmul_gen 1561 1563 1565 (by decide) (by omega) (by decide) (by omega) (by decide) (by omega)
    have hnum : 2304 * 1471 * 1561 * 1563 * 1565 ≤
        2 * (1155 * 1470 * (1561 - 1) * (1563 - 1) * (1565 - 1)) := by decide
    have hcontra : S * (1155 * 1470 * (1561 - 1) * (1563 - 1) * (1565 - 1)) ≤
        (2 * P) * (1155 * 1470 * (1561 - 1) * (1563 - 1) * (1565 - 1)) := by
      calc _ ≤ P * (2304 * 1471 * 1561 * 1563 * 1565) := hle
        _ ≤ P * (2 * (1155 * 1470 * (1561 - 1) * (1563 - 1) * (1565 - 1))) := Nat.mul_le_mul_left P hnum
        _ = (2 * P) * (1155 * 1470 * (1561 - 1) * (1563 - 1) * (1565 - 1)) := by ring
    have := Nat.le_of_mul_le_mul_right hcontra (by decide)
    omega
  have hp7_le : p7 ≤ 1610 := by
    by_contra! hgt
    have hle := hmul_gen 1473 1611 1613 (by decide) (by omega) (by decide) (by omega) (by decide) (by omega)
    have hnum : 2304 * 1471 * 1473 * 1611 * 1613 ≤
        2 * (1155 * 1470 * (1473 - 1) * (1611 - 1) * (1613 - 1)) := by decide
    have hcontra : S * (1155 * 1470 * (1473 - 1) * (1611 - 1) * (1613 - 1)) ≤
        (2 * P) * (1155 * 1470 * (1473 - 1) * (1611 - 1) * (1613 - 1)) := by
      calc _ ≤ P * (2304 * 1471 * 1473 * 1611 * 1613) := hle
        _ ≤ P * (2 * (1155 * 1470 * (1473 - 1) * (1611 - 1) * (1613 - 1))) := Nat.mul_le_mul_left P hnum
        _ = (2 * P) * (1155 * 1470 * (1473 - 1) * (1611 - 1) * (1613 - 1)) := by ring
    have := Nat.le_of_mul_le_mul_right hcontra (by decide)
    omega
  have hp8_le : p8 ≤ 1775 := by
    by_contra! hgt
    have hle := hmul_gen 1473 1475 1776 (by decide) (by omega) (by decide) (by omega) (by decide) (by omega)
    have hnum : 2304 * 1471 * 1473 * 1475 * 1776 ≤
        2 * (1155 * 1470 * (1473 - 1) * (1475 - 1) * (1776 - 1)) := by decide
    have hcontra : S * (1155 * 1470 * (1473 - 1) * (1475 - 1) * (1776 - 1)) ≤
        (2 * P) * (1155 * 1470 * (1473 - 1) * (1475 - 1) * (1776 - 1)) := by
      calc _ ≤ P * (2304 * 1471 * 1473 * 1475 * 1776) := hle
        _ ≤ P * (2 * (1155 * 1470 * (1473 - 1) * (1475 - 1) * (1776 - 1))) := Nat.mul_le_mul_left P hnum
        _ = (2 * P) * (1155 * 1470 * (1473 - 1) * (1475 - 1) * (1776 - 1)) := by ring
    have := Nat.le_of_mul_le_mul_right hcontra (by decide)
    omega
  have h100 : 100 * S < 201 * P := by
    have hle := hmul_gen 1473 1475 1477 (by decide) (by omega) (by decide) (by omega) (by decide) (by omega)
    have hnum : 100 * (2304 * 1471 * 1473 * 1475 * 1477) <
        201 * (1155 * 1470 * (1473 - 1) * (1475 - 1) * (1477 - 1)) := by decide
    have hPpos : 0 < P := by
      dsimp [P]
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hp5.pos e5))
        (pow_pos hp6.pos e6)) (pow_pos hp7.pos e7)) (pow_pos hp8.pos e8)
    have hlt : 100 * S * (1155 * 1470 * (1473 - 1) * (1475 - 1) * (1477 - 1)) <
        201 * P * (1155 * 1470 * (1473 - 1) * (1475 - 1) * (1477 - 1)) := by
      calc 100 * S * (1155 * 1470 * (1473 - 1) * (1475 - 1) * (1477 - 1))
          = 100 * (S * (1155 * 1470 * (1473 - 1) * (1475 - 1) * (1477 - 1))) := by ring
        _ ≤ 100 * (P * (2304 * 1471 * 1473 * 1475 * 1477)) := Nat.mul_le_mul_left 100 hle
        _ = P * (100 * (2304 * 1471 * 1473 * 1475 * 1477)) := by ring
        _ < P * (201 * (1155 * 1470 * (1473 - 1) * (1475 - 1) * (1477 - 1))) := Nat.mul_lt_mul_of_pos_left hnum hPpos
        _ = 201 * P * (1155 * 1470 * (1473 - 1) * (1475 - 1) * (1477 - 1)) := by ring
    exact Nat.lt_of_mul_lt_mul_right hlt
  exact ⟨hp6_le, hp7_le, hp8_le, h100⟩

private lemma sigma_1155 : sigma 1 1155 = 2304 := by
  have h1155 : (1155 : ℕ) = 3 * 5 * 7 * 11 := by norm_num
  rw [h1155,
    (isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by norm_num : Nat.Coprime (3 * 5 * 7) 11),
    (isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by norm_num : Nat.Coprime (3 * 5) 7),
    (isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by norm_num : Nat.Coprime 3 5)]
  decide

private lemma small_E_subset_sum {n E p5 p6 p8 : ℕ} (hn0 : n ≠ 0)
    (h1155 : 1155 ∣ n) (hp5_dvd : p5 ∣ n) (hp6_dvd : p6 ∣ n) (hp8_dvd : p8 ∣ n)
    (hcases : (p5 = 1471 ∧ 1481 ≤ p6) ∨
              (p5 = 1481 ∧ (p6 = 1483 ∨ 1487 ≤ p6) ∧ 1489 ≤ p8) ∨
              (p5 = 1483 ∧ 1487 ≤ p6))
    (hp6_hi : p6 ≤ 1560) (h68 : p6 + 4 ≤ p8) (hp8_hi : p8 ≤ 1775)
    (hE_lt : E < 3 * p5 + 3) (hE_mod12 : E % 12 = 6) :
    ∃ T ⊆ n.divisors, T.sum id = E := by
  have hp5_mem : p5 ∈ n.divisors := Nat.mem_divisors.mpr ⟨hp5_dvd, hn0⟩
  have hp6_mem : p6 ∈ n.divisors := Nat.mem_divisors.mpr ⟨hp6_dvd, hn0⟩
  have hp8_mem : p8 ∈ n.divisors := Nat.mem_divisors.mpr ⟨hp8_dvd, hn0⟩
  have hnot_p5_1155 : ¬ p5 ∣ 1155 := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
  have hnot_p6_1155 : ¬ p6 ∣ 1155 := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
  have hnot_p8_1155 : ¬ p8 ∣ 1155 := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
  by_cases hE1 : E ≤ 2301
  · have hE_good : Good1155 E := by unfold Good1155; omega
    rcases good1155_subset_sum hE_good with ⟨T, hT, hTs⟩
    exact ⟨T, hT.trans (Nat.divisors_subset_of_dvd hn0 h1155), hTs⟩
  · by_cases hE2 : E ≤ p5 + 2301
    · by_cases hgap : p5 + 1147 ≤ E ∧ E ≤ p5 + 1157
      · have hgood : Good1155 (E - p8) := by unfold Good1155; omega
        rcases good1155_subset_sum hgood with ⟨T, hT, hTs⟩
        have hnot : p8 ∉ T := fun hm => hnot_p8_1155 (Nat.mem_divisors.mp (hT hm)).1
        refine ⟨insert p8 T, ?_, ?_⟩
        · intro d hd
          rcases Finset.mem_insert.mp hd with rfl | hdT
          · exact hp8_mem
          · exact (Nat.divisors_subset_of_dvd hn0 h1155) (hT hdT)
        · rw [Finset.sum_insert hnot, id_eq, hTs]; omega
      · have hgood : Good1155 (E - p5) := by unfold Good1155; omega
        rcases good1155_subset_sum hgood with ⟨T, hT, hTs⟩
        have hnot : p5 ∉ T := fun hm => hnot_p5_1155 (Nat.mem_divisors.mp (hT hm)).1
        refine ⟨insert p5 T, ?_, ?_⟩
        · intro d hd
          rcases Finset.mem_insert.mp hd with rfl | hdT
          · exact hp5_mem
          · exact (Nat.divisors_subset_of_dvd hn0 h1155) (hT hdT)
        · rw [Finset.sum_insert hnot, id_eq, hTs]; omega
    · by_cases hgap56 : 1147 ≤ E - p5 - p6 ∧ E - p5 - p6 ≤ 1157
      · by_cases hE8 : E - p8 ≤ 2301
        · have hgood : Good1155 (E - p8) := by unfold Good1155; omega
          rcases good1155_subset_sum hgood with ⟨T, hT, hTs⟩
          have hnot : p8 ∉ T := fun hm => hnot_p8_1155 (Nat.mem_divisors.mp (hT hm)).1
          refine ⟨insert p8 T, ?_, ?_⟩
          · intro d hd
            rcases Finset.mem_insert.mp hd with rfl | hdT
            · exact hp8_mem
            · exact (Nat.divisors_subset_of_dvd hn0 h1155) (hT hdT)
          · rw [Finset.sum_insert hnot, id_eq, hTs]; omega
        · by_cases hgap8 : p5 + 1147 ≤ E - p8 ∧ E - p8 ≤ p5 + 1157
          · have hgood : Good1155 (E - p8 - p6) := by unfold Good1155; omega
            rcases good1155_subset_sum hgood with ⟨T, hT, hTs⟩
            have hnot1 : p6 ∉ T := fun hm => hnot_p6_1155 (Nat.mem_divisors.mp (hT hm)).1
            have hnot2 : p8 ∉ insert p6 T := by
              intro hm; rcases Finset.mem_insert.mp hm with h | h
              · omega
              · exact hnot_p8_1155 (Nat.mem_divisors.mp (hT h)).1
            refine ⟨insert p8 (insert p6 T), ?_, ?_⟩
            · intro d hd
              rcases Finset.mem_insert.mp hd with rfl | hd1
              · exact hp8_mem
              · rcases Finset.mem_insert.mp hd1 with rfl | hdT
                · exact hp6_mem
                · exact (Nat.divisors_subset_of_dvd hn0 h1155) (hT hdT)
            · rw [Finset.sum_insert hnot2, Finset.sum_insert hnot1, id_eq, id_eq, hTs]; omega
          · have hgood : Good1155 (E - p8 - p5) := by unfold Good1155; omega
            rcases good1155_subset_sum hgood with ⟨T, hT, hTs⟩
            have hnot1 : p5 ∉ T := fun hm => hnot_p5_1155 (Nat.mem_divisors.mp (hT hm)).1
            have hnot2 : p8 ∉ insert p5 T := by
              intro hm; rcases Finset.mem_insert.mp hm with h | h
              · omega
              · exact hnot_p8_1155 (Nat.mem_divisors.mp (hT h)).1
            refine ⟨insert p8 (insert p5 T), ?_, ?_⟩
            · intro d hd
              rcases Finset.mem_insert.mp hd with rfl | hd1
              · exact hp8_mem
              · rcases Finset.mem_insert.mp hd1 with rfl | hdT
                · exact hp5_mem
                · exact (Nat.divisors_subset_of_dvd hn0 h1155) (hT hdT)
            · rw [Finset.sum_insert hnot2, Finset.sum_insert hnot1, id_eq, id_eq, hTs]; omega
      · have hgood : Good1155 (E - p5 - p6) := by unfold Good1155; omega
        rcases good1155_subset_sum hgood with ⟨T, hT, hTs⟩
        have hnot1 : p6 ∉ T := fun hm => hnot_p6_1155 (Nat.mem_divisors.mp (hT hm)).1
        have hnot2 : p5 ∉ insert p6 T := by
          intro hm; rcases Finset.mem_insert.mp hm with h | h
          · omega
          · exact hnot_p5_1155 (Nat.mem_divisors.mp (hT h)).1
        refine ⟨insert p5 (insert p6 T), ?_, ?_⟩
        · intro d hd
          rcases Finset.mem_insert.mp hd with rfl | hd1
          · exact hp5_mem
          · rcases Finset.mem_insert.mp hd1 with rfl | hdT
            · exact hp6_mem
            · exact (Nat.divisors_subset_of_dvd hn0 h1155) (hT hdT)
        · rw [Finset.sum_insert hnot2, Finset.sum_insert hnot1, id_eq, id_eq, hTs]; omega

private theorem solve_case {p5 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hp5 : p5.Prime) (hp5_odd : Odd p5) (he5 : 0 < e5)
    (hp6 : p6.Prime) (hp6_odd : Odd p6) (he6 : 0 < e6) (h56 : p5 + 2 ≤ p6)
    (hp7 : p7.Prime) (hp7_odd : Odd p7) (he7 : 0 < e7) (h67 : p6 + 2 ≤ p7)
    (hp8 : p8.Prime) (hp8_odd : Odd p8) (_he8 : 0 < e8) (h78 : p7 + 2 ≤ p8)
    (hcases : (p5 = 1471 ∧ 1481 ≤ p6) ∨
              (p5 = 1481 ∧ (p6 = 1483 ∨ 1487 ≤ p6) ∧ 1489 ≤ p8) ∨
              (p5 = 1483 ∧ 1487 ≤ p6))
    (hweird : (1155 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8).Weird) : False := by
  have hp5_lo : 1471 ≤ p5 := by omega
  have hp5_hi : p5 ≤ 1483 := by omega
  set n := 1155 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8
  rcases hweird with ⟨hab_n, hnot_pp⟩
  have cop_p : ∀ q r : ℕ, q.Prime → r.Prime → q ≠ r → q.Coprime r :=
    fun q r hq hr hne => hq.coprime_iff_not_dvd.mpr fun hd => hne ((Nat.prime_dvd_prime_iff_eq hq hr).mp hd)
  have hcop_1155 : ∀ p : ℕ, p.Prime → 12 < p → (1155 : ℕ).Coprime p := by
    intro p hp h12
    have h1155 : (1155 : ℕ) = 3 * 5 * 7 * 11 := by decide
    rw [h1155]
    exact (((cop_p 3 p (by decide) hp (by omega)).mul_left (cop_p 5 p (by decide) hp (by omega))).mul_left
      (cop_p 7 p (by decide) hp (by omega))).mul_left (cop_p 11 p (by decide) hp (by omega))
  have hcop5 : (1155 : ℕ).Coprime (p5 ^ e5) := (hcop_1155 p5 hp5 (by omega)).pow_right e5
  have hcop6 : (1155 * p5 ^ e5).Coprime (p6 ^ e6) :=
    ((hcop_1155 p6 hp6 (by omega)).mul_left ((cop_p p5 p6 hp5 hp6 (by omega)).pow_left e5)).pow_right e6
  have hcop7 : (1155 * p5 ^ e5 * p6 ^ e6).Coprime (p7 ^ e7) :=
    (((hcop_1155 p7 hp7 (by omega)).mul_left ((cop_p p5 p7 hp5 hp7 (by omega)).pow_left e5)).mul_left
      ((cop_p p6 p7 hp6 hp7 (by omega)).pow_left e6)).pow_right e7
  have hcop8 : (1155 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7).Coprime (p8 ^ e8) :=
    ((((hcop_1155 p8 hp8 (by omega)).mul_left ((cop_p p5 p8 hp5 hp8 (by omega)).pow_left e5)).mul_left
      ((cop_p p6 p8 hp6 hp8 (by omega)).pow_left e6)).mul_left
      ((cop_p p7 p8 hp7 hp8 (by omega)).pow_left e7)).pow_right e8
  have hsig_n : sigma 1 n = 2304 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 := by
    dsimp [n]
    rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop8,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop7,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop6,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop5,
      sigma_1155, sigma_one_apply_prime_pow hp5, sigma_one_apply_prime_pow hp6,
      sigma_one_apply_prime_pow hp7, sigma_one_apply_prime_pow hp8]
  have hab_s : 2 * n < sigma 1 n := abundant_sigma hab_n
  have hab_exp : 2 * (1155 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) <
      2304 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 := by
    rwa [hsig_n] at hab_s
  have ⟨hp6_le, hp7_le, hp8_le, h100⟩ := aux_bounds hp5 hp6 hp7 hp8 hp5_lo h56 h67 h78 hab_exp
  set E := sigma 1 n - 2 * n
  have hE_lt_n : E < n := by
    have : 100 * sigma 1 n < 201 * n := by rw [hsig_n]; exact h100
    dsimp [E]; omega
  have hE_100 : 100 * E < n := by
    have : 100 * sigma 1 n < 201 * n := by rw [hsig_n]; exact h100
    dsimp [E]; omega
  set L0 := 3 * p5 + 3
  have hpp : n.Pseudoperfect := by
    by_cases hE_big : L0 ≤ E
    · set SA0 := 1140 * (p5 * p7)
      have hSA0_lo : 2473486500 ≤ SA0 := by
        dsimp [SA0]; nlinarith only [hp5_lo, h56, h67]
      have hcop_1155_p7_p5 : (1155 * p7).Coprime p5 :=
        (hcop_1155 p5 hp5 (by omega)).mul_left (cop_p p7 p5 hp7 hp5 (by omega))
      have hne_1155_p7 : 1155 * p7 ≠ 0 := Nat.mul_ne_zero (by decide) hp7.ne_zero
      have hLU5 : p5 * L0 + 6500 ≤ SA0 := by
        have : p5 * (3 * p5 + 3) + 6500 ≤ 2473486500 := by nlinarith only [hp5_hi]
        dsimp [L0]; omega
      have hcov5 : Covers (1155 * p5 ^ e5 * p7 ^ 1) L0 (p5 ^ (e5 - 1) * SA0) := by
        have h := mul_lift_iter hne_1155_p7 hp5 hcop_1155_p7_p5
          (resCovers_p5_of_1155_q hp5_lo hp5_hi (by omega) hp7_le) hLU5
          (base_covers_1155_p5_q hp5 hp7 hp5_lo hp5_hi (by omega) hp7_le) (e5 - 1)
        have h1e : 1 + (e5 - 1) = e5 := by omega
        rw [h1e] at h
        have heq : 1155 * p7 * p5 ^ e5 = 1155 * p5 ^ e5 * p7 ^ 1 := by ring
        rwa [heq] at h
      have hne5 : 1155 * p5 ^ e5 ≠ 0 := Nat.mul_ne_zero (by decide) (pow_ne_zero e5 hp5.ne_zero)
      have hcop_u5_p7 : (1155 * p5 ^ e5).Coprime p7 :=
        (hcop_1155 p7 hp7 (by omega)).mul_left ((cop_p p5 p7 hp5 hp7 (by omega)).pow_left e5)
      have hrc_p7 : ResCovers (1155 * p5 ^ e5) p7 6500 := by
        have hdvd : 1155 * p5 ∣ 1155 * p5 ^ e5 :=
          Nat.mul_dvd_mul_left 1155 ⟨p5 ^ (e5 - 1), by
            calc p5 ^ e5 = p5 ^ (1 + (e5 - 1)) := by congr 1; omega
              _ = p5 * p5 ^ (e5 - 1) := by ring⟩
        exact resCovers_mono_dvd hne5 hdvd (resCovers_q_of_1155_p5 hp5_lo hp5_hi (by omega) hp7_le)
      have hSA5_ge : SA0 ≤ p5 ^ (e5 - 1) * SA0 :=
        Nat.le_mul_of_pos_left SA0 (pow_pos hp5.pos _)
      have hLU7 : p7 * L0 + 6500 ≤ p5 ^ (e5 - 1) * SA0 := by
        have : p7 * (3 * p5 + 3) + 6500 ≤ 2473486500 := by nlinarith only [hp5_hi, hp7_le]
        dsimp [L0]; omega
      have hcov7 : Covers (1155 * p5 ^ e5 * p7 ^ e7) L0 (p7 ^ (e7 - 1) * (p5 ^ (e5 - 1) * SA0)) := by
        have h := mul_lift_iter hne5 hp7 hcop_u5_p7 hrc_p7 hLU7 hcov5 (e7 - 1)
        have h1e : 1 + (e7 - 1) = e7 := by omega
        rwa [h1e] at h
      set SA7 := p7 ^ (e7 - 1) * (p5 ^ (e5 - 1) * SA0)
      have hSA7_ge : SA0 ≤ SA7 :=
        le_trans hSA5_ge (Nat.le_mul_of_pos_left _ (pow_pos hp7.pos _))
      have ha7 : 1155 * p5 ^ e5 * p7 ^ e7 ≠ 0 :=
        Nat.mul_ne_zero hne5 (pow_ne_zero e7 hp7.ne_zero)
      have hcop6_1 : (1155 * p5 ^ e5 * p7 ^ e7).Coprime p6 :=
        ((hcop_1155 p6 hp6 (by omega)).mul_left ((cop_p p5 p6 hp5 hp6 (by omega)).pow_left e5)).mul_left
          ((cop_p p7 p6 hp7 hp6 (by omega)).pow_left e7)
      have hcond6 : L0 * (p6 + 1) ≤ SA7 + 1 := by
        have : (3 * p5 + 3) * (p6 + 1) ≤ 2473486500 := by nlinarith only [hp5_hi, hp6_le]
        dsimp [L0]; omega
      have hcov6 := lift_prime_pow ha7 hp6 hcop6_1 (by dsimp [L0]; omega)
        (by dsimp [L0]; omega) hcond6 hcov7 e6
      set SA6 := SA7 * powSum p6 e6
      have hSA6_ge : SA0 ≤ SA6 :=
        le_trans hSA7_ge (Nat.le_mul_of_pos_right SA7 (powSum_pos p6 e6))
      have ha6 : 1155 * p5 ^ e5 * p7 ^ e7 * p6 ^ e6 ≠ 0 :=
        Nat.mul_ne_zero ha7 (pow_ne_zero e6 hp6.ne_zero)
      have hcop8_1 : (1155 * p5 ^ e5 * p7 ^ e7 * p6 ^ e6).Coprime p8 :=
        (((hcop_1155 p8 hp8 (by omega)).mul_left ((cop_p p5 p8 hp5 hp8 (by omega)).pow_left e5)).mul_left
          ((cop_p p7 p8 hp7 hp8 (by omega)).pow_left e7)).mul_left
          ((cop_p p6 p8 hp6 hp8 (by omega)).pow_left e6)
      have hcond8 : L0 * (p8 + 1) ≤ SA6 + 1 := by
        have : (3 * p5 + 3) * (p8 + 1) ≤ 2473486500 := by nlinarith only [hp5_hi, hp8_le]
        dsimp [L0]; omega
      have hcov8 := lift_prime_pow ha6 hp8 hcop8_1 (by dsimp [L0]; omega)
        (by dsimp [L0]; omega) hcond8 hcov6 e8
      have hneq : 1155 * p5 ^ e5 * p7 ^ e7 * p6 ^ e6 * p8 ^ e8 = n := by dsimp [n]; ring
      rw [hneq] at hcov8
      have hn_le : n ≤ 2 * (SA6 * powSum p8 e8) := by
        have hp5_pow : p5 ^ e5 = p5 * p5 ^ (e5 - 1) := by
          calc p5 ^ e5 = p5 ^ (1 + (e5 - 1)) := by congr 1; omega
            _ = p5 * p5 ^ (e5 - 1) := by ring
        have hp7_pow : p7 ^ e7 = p7 * p7 ^ (e7 - 1) := by
          calc p7 ^ e7 = p7 ^ (1 + (e7 - 1)) := by congr 1; omega
            _ = p7 * p7 ^ (e7 - 1) := by ring
        have hcoeff : 1155 * p5 * p7 ≤ 2 * SA0 := by
          calc 1155 * p5 * p7 = 1155 * (p5 * p7) := by ring
            _ ≤ 2280 * (p5 * p7) := Nat.mul_le_mul_right _ (by decide)
            _ = 2 * SA0 := by dsimp [SA0]; ring
        have hp6_le_s := pow_le_powSum p6 e6
        have hp8_le_s := pow_le_powSum p8 e8
        calc n = (1155 * p5 * p7) * (p5 ^ (e5 - 1) * p7 ^ (e7 - 1)) * (p6 ^ e6 * p8 ^ e8) := by
              dsimp [n]; rw [hp5_pow, hp7_pow]; ring
          _ ≤ (2 * SA0) * (p5 ^ (e5 - 1) * p7 ^ (e7 - 1)) * (powSum p6 e6 * powSum p8 e8) :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ hcoeff) (Nat.mul_le_mul hp6_le_s hp8_le_s)
          _ = 2 * (SA6 * powSum p8 e8) := by dsimp [SA6, SA7]; ring
      have hE_le_SA : E ≤ SA6 * powSum p8 e8 := by omega
      rcases hcov8 E hE_big hE_le_SA with ⟨T, hTsub, hTsum⟩
      exact pseudoperfect_of_divisor_sum hab_n hE_lt_n T hTsub hTsum
    · have hE_lt : E < 3 * p5 + 3 := Nat.lt_of_not_ge hE_big
      have hn_odd : Odd n := by
        have h1 : Odd (1155 * p5 ^ e5) := (by decide : Odd 1155).mul hp5_odd.pow
        exact ((h1.mul hp6_odd.pow).mul hp7_odd.pow).mul hp8_odd.pow
      have h4_sig : 4 ∣ sigma 1 n := by
        rw [hsig_n]
        exact ⟨576 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8, by ring⟩
      have h3_sig : 3 ∣ sigma 1 n := by
        rw [hsig_n]
        exact ⟨768 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8, by ring⟩
      have h3_n : 3 ∣ n := by
        dsimp [n]; exact ⟨385 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8, by ring⟩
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
          (pow_ne_zero e5 hp5.ne_zero)) (pow_ne_zero e6 hp6.ne_zero))
          (pow_ne_zero e7 hp7.ne_zero)) (pow_ne_zero e8 hp8.ne_zero)
      have h1155_dvd : 1155 ∣ n := by
        dsimp [n]; exact ⟨p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8, by ring⟩
      have hp5_dvd : p5 ∣ n := by
        dsimp [n]
        have h1 : p5 ∣ p5 ^ e5 := dvd_pow_self p5 (Nat.ne_of_gt he5)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 1155) _) _) _
      have hp6_dvd : p6 ∣ n := by
        dsimp [n]
        have h1 : p6 ∣ p6 ^ e6 := dvd_pow_self p6 (Nat.ne_of_gt he6)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 _) _) _
      have hp8_dvd : p8 ∣ n := by
        dsimp [n]
        have h1 : p8 ∣ p8 ^ e8 := dvd_pow_self p8 (Nat.ne_of_gt _he8)
        exact dvd_mul_of_dvd_right h1 _
      rcases small_E_subset_sum hn0 h1155_dvd hp5_dvd hp6_dvd hp8_dvd
        hcases hp6_le (by omega) hp8_le hE_lt hE_mod12 with ⟨T, hT, hTs⟩
      exact pseudoperfect_of_divisor_sum hab_n hE_lt_n T hT hTs
  exact hnot_pp hpp

private lemma not_prime_1473 : ¬ Nat.Prime 1473 := fun h => by
  rcases h.eq_one_or_self_of_dvd 3 ⟨491, rfl⟩ with h1 | h1 <;> omega
private lemma not_prime_1475 : ¬ Nat.Prime 1475 := fun h => by
  rcases h.eq_one_or_self_of_dvd 5 ⟨295, rfl⟩ with h1 | h1 <;> omega
private lemma not_prime_1477 : ¬ Nat.Prime 1477 := fun h => by
  rcases h.eq_one_or_self_of_dvd 7 ⟨211, rfl⟩ with h1 | h1 <;> omega
private lemma not_prime_1479 : ¬ Nat.Prime 1479 := fun h => by
  rcases h.eq_one_or_self_of_dvd 3 ⟨493, rfl⟩ with h1 | h1 <;> omega
private lemma not_prime_1485 : ¬ Nat.Prime 1485 := fun h => by
  rcases h.eq_one_or_self_of_dvd 3 ⟨495, rfl⟩ with h1 | h1 <;> omega

private theorem main_solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H4_R1.H2]
  intro xs ys hup ⟨hxs, hys_fold, hys_len⟩ _hpw _hlt hweird _hdef
  rcases ys with _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | _⟩⟩⟩⟩ <;> simp at hys_len
  simp only [List.foldr_cons, List.foldr_nil] at hys_fold
  rcases hys_fold with ⟨hp5_ge, _, hp5, hp5_odd, he5_pos, h56, _, hp6, hp6_odd, he6_pos,
    h67, _, hp7, hp7_odd, he7_pos, h78, _, hp8, hp8_odd, he8_pos, _⟩
  have hp5_lt : y1.1 < 1487 := by
    rcases hup with h0 | hlt_up
    · omega
    · exact hlt_up y1 rfl
  rcases xs with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩ <;> simp at hxs
  rcases hxs with ⟨h1, h2, h3, h4⟩
  rcases h1 with ⟨_, hx1_p, _, he1⟩
  rcases h2 with ⟨_, hx2_p, _, he2⟩
  rcases h3 with ⟨_, hx3_p, _, he3⟩
  rcases h4 with ⟨_, hx4_p, _, he4⟩
  have hp5_cases : y1.1 = 1471 ∨ y1.1 = 1481 ∨ y1.1 = 1483 := by
    rcases hp5_odd with ⟨k, hk⟩
    have hcand : y1.1 = 1471 ∨ y1.1 = 1473 ∨ y1.1 = 1475 ∨ y1.1 = 1477 ∨
        y1.1 = 1479 ∨ y1.1 = 1481 ∨ y1.1 = 1483 ∨ y1.1 = 1485 := by omega
    rcases hcand with h | h | h | h | h | h | h | h
    · exact Or.inl h
    · exact absurd (h ▸ hp5) not_prime_1473
    · exact absurd (h ▸ hp5) not_prime_1475
    · exact absurd (h ▸ hp5) not_prime_1477
    · exact absurd (h ▸ hp5) not_prime_1479
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact absurd (h ▸ hp5) not_prime_1485
  have hcases : (y1.1 = 1471 ∧ 1481 ≤ y2.1) ∨
      (y1.1 = 1481 ∧ (y2.1 = 1483 ∨ 1487 ≤ y2.1) ∧ 1489 ≤ y4.1) ∨
      (y1.1 = 1483 ∧ 1487 ≤ y2.1) := by
    rcases hp5_cases with h5 | h5 | h5
    · left
      refine ⟨h5, ?_⟩
      by_contra! hlt6
      rcases hp6_odd with ⟨k, hk⟩
      have hcand : y2.1 = 1473 ∨ y2.1 = 1475 ∨ y2.1 = 1477 ∨ y2.1 = 1479 := by omega
      rcases hcand with h | h | h | h
      · exact not_prime_1473 (h ▸ hp6)
      · exact not_prime_1475 (h ▸ hp6)
      · exact not_prime_1477 (h ▸ hp6)
      · exact not_prime_1479 (h ▸ hp6)
    · right; left
      refine ⟨h5, ?_, ?_⟩
      · rcases hp6_odd with ⟨k, hk⟩
        by_cases h1485 : y2.1 = 1485
        · exact absurd (h1485 ▸ hp6) not_prime_1485
        · omega
      · rcases hp7_odd with ⟨k7, hk7⟩
        by_cases h1485 : y3.1 = 1485
        · exact absurd (h1485 ▸ hp7) not_prime_1485
        · omega
    · right; right
      refine ⟨h5, ?_⟩
      rcases hp6_odd with ⟨k, hk⟩
      by_cases h1485 : y2.1 = 1485
      · exact absurd (h1485 ▸ hp6) not_prime_1485
      · omega
  have hn_eq : (List.map (fun x => x.1 ^ x.2) ([x1, x2, x3, x4] ++ [y1, y2, y3, y4])).prod =
      1155 * y1.1 ^ y1.2 * y2.1 ^ y2.2 * y3.1 ^ y3.2 * y4.1 ^ y4.2 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, ← hx1_p, ← hx2_p, ← hx3_p, ← hx4_p, ← he1, ← he2, ← he3, ← he4]
    ring
  rw [hn_eq] at hweird
  exact solve_case hp5 hp5_odd he5_pos hp6 hp6_odd he6_pos h56
    hp7 hp7_odd he7_pos h67 hp8 hp8_odd he8_pos h78 hcases hweird

end Erdos470Range1471To1487

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H4_R1.H2 :=
  Erdos470Range1471To1487.main_solution
