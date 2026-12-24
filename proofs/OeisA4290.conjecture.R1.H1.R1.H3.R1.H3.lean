import OMAReductions.R_OeisA4290_conjecture_R1_H1_R1_H3_R1

-- Every n below 10^k - 1 dividing 10^(k+1) - 1 has a positive 0/1 multiple below the repunit with 9k digits (k at least 8).
-- Original proof (no external source): stack the digits of a multiple of n whose top nine digits avoid 9; such a
-- multiple exists by a union bound, because multiplying by 10 modulo 10^(k+1) - 1 rotates the digits.
-- A slice of the open question on OEIS A004290, not the question itself.

namespace OMA.A4290next
open Finset

lemma digits01 (L : ℕ) : ∀ f : ℕ → ℕ, (∀ i, f i ≤ 1) →
    ∀ d ∈ Nat.digits 10 (∑ i ∈ range L, f i * 10 ^ i), d = 0 ∨ d = 1 := by
  induction L with
  | zero => simp
  | succ L ih =>
    intro f hf d hd
    simp_rw [sum_range_succ', pow_succ, ← mul_assoc, ← sum_mul, pow_zero, mul_one, add_comm,
      mul_comm _ 10] at hd
    by_cases h : f 0 = 0 ∧ ∑ i ∈ range L, f (i + 1) * 10 ^ i = 0
    · simp [h] at hd
    rw [Nat.digits_add 10 (by norm_num) _ _ (by linarith [hf 0]) (not_and_or.1 h)] at hd
    rcases List.mem_cons.1 hd with rfl | hd
    · have := hf 0; omega
    · exact ih _ (fun i => hf _) d hd

lemma geom10 (L : ℕ) : ∑ i ∈ range L, 10 ^ i = (10 ^ L - 1) / 9 := by
  have := Nat.geomSum_eq (m := 10) (by norm_num) L
  simpa using this

lemma nine_mul_geom10 (L : ℕ) : 9 * ∑ i ∈ range L, 10 ^ i = 10 ^ L - 1 := by
  rw [geom10]
  exact Nat.mul_div_cancel' (by simpa using Nat.sub_one_dvd_pow_sub_one 10 L)

lemma lt_repunit (L : ℕ) (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) (i0 : ℕ) (hi0 : i0 < L)
    (h0 : f i0 = 0) : ∑ i ∈ range L, f i * 10 ^ i < (10 ^ L - 1) / 9 := by
  rw [← geom10]
  apply sum_lt_sum
  · intro i _
    calc f i * 10 ^ i ≤ 1 * 10 ^ i := Nat.mul_le_mul_right _ (hf i)
      _ = 10 ^ i := one_mul _
  · exact ⟨i0, mem_range.mpr hi0, by rw [h0, zero_mul]; positivity⟩

lemma digit_expansion (n : ℕ) : ∀ t, ∑ j ∈ range t, (n / 10 ^ j % 10) * 10 ^ j = n % 10 ^ t := by
  intro t
  induction t with
  | zero => simp [Nat.mod_one]
  | succ t ih => rw [sum_range_succ, ih, pow_succ, Nat.mod_mul]; ring

/-- Stacking coefficient: position `i = j + t r` is used when `r` is below digit `j` of `x`. -/
def stk (x t i : ℕ) : ℕ := if i / t < x / 10 ^ (i % t) % 10 then 1 else 0

lemma stk_le (x t i : ℕ) : stk x t i ≤ 1 := by
  unfold stk; split_ifs <;> omega

lemma stk_block (x t : ℕ) (ht0 : 0 < t) (R j : ℕ) (hj : j < t) :
    stk x t (t * R + j) = if R < x / 10 ^ j % 10 then 1 else 0 := by
  have e1 : (t * R + j) / t = R := by
    rw [Nat.mul_add_div ht0, Nat.div_eq_of_lt hj, add_zero]
  have e2 : (t * R + j) % t = j := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  unfold stk; rw [e1, e2]

/-- The stacked number is congruent to `x` modulo `10^t - 1`. -/
lemma stk_cong (x t : ℕ) (ht0 : 0 < t) (hx : x < 10 ^ t) :
    ∑ i ∈ range (9 * t), stk x t i * 10 ^ i ≡ x [MOD 10 ^ t - 1] := by
  have hpow : 10 ≤ 10 ^ t := by
    calc 10 = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ t := Nat.pow_le_pow_right (by norm_num) ht0
  have hd10 : ∀ j, x / 10 ^ j % 10 < 10 := fun j => Nat.mod_lt _ (by norm_num)
  have hblock : ∀ R, ∑ i ∈ range (t * R), stk x t i * 10 ^ i
      ≡ ∑ j ∈ range t, min (x / 10 ^ j % 10) R * 10 ^ j [MOD 10 ^ t - 1] := by
    intro R
    induction R with
    | zero => simp [Nat.ModEq]
    | succ R ih =>
      have h10 : 10 ^ t ≡ 1 [MOD 10 ^ t - 1] :=
        ((Nat.modEq_iff_dvd' (by omega : 1 ≤ 10 ^ t)).2 (dvd_refl _)).symm
      have hb : ∑ j ∈ range t, stk x t (t * R + j) * 10 ^ (t * R + j)
          = (∑ j ∈ range t, (if R < x / 10 ^ j % 10 then 1 else 0) * 10 ^ j) * (10 ^ t) ^ R := by
        rw [sum_mul]
        apply sum_congr rfl
        intro j hj
        rw [stk_block x t ht0 R j (mem_range.mp hj), pow_add, pow_mul]; ring
      rw [Nat.mul_succ, sum_range_add, hb]
      have hstep : ∑ j ∈ range t, min (x / 10 ^ j % 10) (R + 1) * 10 ^ j
          = ∑ j ∈ range t, min (x / 10 ^ j % 10) R * 10 ^ j
            + ∑ j ∈ range t, (if R < x / 10 ^ j % 10 then 1 else 0) * 10 ^ j := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro j _
        rw [← add_mul]
        congr 1
        split_ifs with h <;> omega
      rw [hstep]
      refine Nat.ModEq.add ih ?_
      have := Nat.ModEq.mul_left
        (∑ j ∈ range t, (if R < x / 10 ^ j % 10 then 1 else 0) * 10 ^ j) (h10.pow R)
      simpa using this
  have h9 := hblock 9
  have hT9 : ∑ j ∈ range t, min (x / 10 ^ j % 10) 9 * 10 ^ j = x := by
    calc ∑ j ∈ range t, min (x / 10 ^ j % 10) 9 * 10 ^ j
        = ∑ j ∈ range t, (x / 10 ^ j % 10) * 10 ^ j := by
          apply sum_congr rfl; intro j _
          rw [Nat.min_eq_left (by have := hd10 j; omega)]
      _ = x % 10 ^ t := digit_expansion x t
      _ = x := Nat.mod_eq_of_lt hx
  rw [hT9, mul_comm t 9] at h9
  exact h9

lemma rot (t x s p : ℕ) (hx : x + 1 < 10 ^ t) (h : p + s < t) :
    10 ^ s * x % (10 ^ t - 1) / 10 ^ (p + s) % 10 = x / 10 ^ p % 10 := by
  obtain ⟨u, rfl⟩ : ∃ u, t = s + (p + 1 + u) := ⟨t - s - p - 1, by omega⟩
  obtain ⟨a, b, hb, rfl⟩ : ∃ a b, b < 10 ^ (p + 1 + u) ∧ x = 10 ^ (p + 1 + u) * a + b :=
    ⟨_, _, Nat.mod_lt _ (by positivity), (Nat.div_add_mod _ _).symm⟩
  rw [pow_add 10 s, pow_add 10 p s] at *
  have hA : 0 < 10 ^ s := by positivity
  generalize 10 ^ s = A at *
  have ha : a < A := by nlinarith
  rw [show 10 ^ (p + 1 + u) = 10 ^ p * (10 * 10 ^ u) by ring] at *
  set B := 10 ^ p * (10 * 10 ^ u)
  have hT : 1 ≤ A * B := by omega
  have hy : a + A * b + 1 < A * B := by
    rcases (by omega : a + 1 < A ∨ a + 1 = A) with h | rfl
    · nlinarith [Nat.mul_le_mul_left A (show b + 1 ≤ B by omega)]
    · nlinarith [Nat.mul_le_mul_left (a+1) (show b + 2 ≤ B by nlinarith)]
  rw [show A * (B * a + b) = (A * B - 1) * a + (a + A * b) by zify [hT]; ring,
    Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : a + A * b < _), mul_comm (10 ^ p), ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ hA, Nat.div_eq_of_lt ha, zero_add, mul_assoc, Nat.mul_add_div (by positivity)]
  rw [mul_assoc]; omega

lemma good_exists (k n : ℕ) (hk : 8 ≤ k) (hn : 0 < n) (hlt : n < 10 ^ k - 1)
    (hdvd : n ∣ 10 ^ (k + 1) - 1) :
    ∃ x, 0 < x ∧ x < 10 ^ (k + 1) - 1 ∧ n ∣ x ∧
      ∀ p, k - 8 ≤ p → p ≤ k → x / 10 ^ p % 10 ≤ 8 := by
  obtain ⟨T, hT⟩ : ∃ T, T = 10 ^ (k + 1) - 1 := ⟨_, rfl⟩
  rw [← hT] at hdvd ⊢
  obtain ⟨D, hD⟩ := id hdvd
  have h10 : 10 ^ (k + 1) = 10 * 10 ^ k := by ring
  set q := (10 ^ k - 1) / n with hq
  let M := (Ico 1 D).image (· * n)
  let bad := fun p => M.filter (fun x => x / 10 ^ p % 10 = 9)
  have hM : ∀ j < D, j * n < T := fun j hj => by nlinarith
  have hbad : ∀ p ≤ k, (bad p).card ≤ q := fun p hp => by
    refine (card_le_card (t := (Icc 1 q).image fun c => 10 ^ (p + 1) * (T - c * n) % T) ?_).trans
      (card_image_le.trans (by simp))
    intro x hx
    simp only [bad, M, mem_filter, mem_image, mem_Ico] at hx
    obtain ⟨⟨j, ⟨-, hj⟩, rfl⟩, h9⟩ := hx
    have hr := rot (k + 1) (j * n) (k - p) p (by have := hM j hj; omega) (by omega)
    rw [show p + (k - p) = k by omega, h9, ← hT] at hr
    have hy : 10 ^ (k - p) * (j * n) % T < T := Nat.mod_lt _ (by omega)
    have hy9 : 9 * 10 ^ k ≤ 10 ^ (k - p) * (j * n) % T :=
      (Nat.le_div_iff_mul_le (by positivity)).1 (by have := Nat.mod_le (10 ^ (k - p) * (j * n) % T / 10 ^ k) 10; omega)
    obtain ⟨c, hc⟩ := Nat.dvd_sub hdvd ((Nat.dvd_mod_iff hdvd).2
      (dvd_mul_of_dvd_right (dvd_mul_left n j) (10 ^ (k - p))))
    refine mem_image.2 ⟨c, mem_Icc.2 ⟨Nat.pos_of_ne_zero (by rintro rfl; omega),
      (Nat.le_div_iff_mul_le hn).2 (by rw [mul_comm, ← hc]; omega)⟩, ?_⟩
    rw [mul_comm c, ← hc, Nat.sub_sub_self hy.le, Nat.mul_mod_mod, ← mul_assoc, ← pow_add,
      show p + 1 + (k - p) = k + 1 by omega, show 10 ^ (k + 1) = T + 1 by omega, add_mul, one_mul,
      Nat.mul_add_mod, Nat.mod_eq_of_lt (hM j hj)]
  have hU : ((Icc (k - 8) k).biUnion bad).card < M.card := by
    rw [card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_right hn h), Nat.card_Ico]
    refine card_biUnion_le.trans_lt ((sum_le_sum fun p hp => hbad p (mem_Icc.1 hp).2).trans_lt ?_)
    rw [sum_const, Nat.card_Icc, smul_eq_mul, show k + 1 - (k - 8) = 9 by omega]
    by_contra hc
    have := Nat.div_mul_le_self (10 ^ k - 1) n
    rw [← hq] at this
    nlinarith [Nat.mul_le_mul_left n (show D ≤ 9 * q + 1 by omega), show q * n + 1 ≤ 10 ^ k by omega,
      show T + 1 = 10 * 10 ^ k by omega, show n + 2 ≤ 10 ^ k by omega]
  obtain ⟨x, hxM, hxU⟩ := exists_mem_notMem_of_card_lt_card hU
  obtain ⟨j, hj, rfl⟩ := mem_image.1 hxM
  rw [mem_Ico] at hj
  refine ⟨j * n, Nat.mul_pos (by omega) hn, hM j hj.2, dvd_mul_left _ _, fun p h1 h2 => ?_⟩
  by_contra h
  exact hxU (mem_biUnion.2 ⟨p, mem_Icc.2 ⟨h1, h2⟩, mem_filter.2 ⟨hxM, by omega⟩⟩)

theorem sliceC (k n : ℕ) (hk : 8 ≤ k) (hn : 0 < n) (hlt : n < 10 ^ k - 1)
    (hdvd : n ∣ 10 ^ (k + 1) - 1) :
    ∃ m < (10 ^ (9 * k) - 1) / 9, 0 < m ∧ n ∣ m ∧ ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1 := by
  by_cases h9 : n ∣ 111111111
  · exact ⟨111111111, (by norm_num : 111111111 < (10 ^ 72 - 1) / 9).trans_le (Nat.div_le_div_right
      (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) (by omega)) 1)), by norm_num, h9, by norm_num⟩
  obtain ⟨x, hx0, hxT, hnx, hgood⟩ := good_exists k n hk hn hlt hdvd
  have hcong := stk_cong x (k + 1) (by omega) (by omega)
  rw [← sum_subset (range_mono (by omega : 9 * k ≤ 9 * (k + 1))) fun i hi hni => by
    simp only [mem_range, not_lt] at hi hni
    have e : i / (k + 1) = 8 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have := Nat.div_add_mod i (k + 1)
    rw [e] at this
    have := hgood (i % (k + 1)) (by omega) (by omega)
    rw [stk, e, if_neg (by omega), zero_mul]] at hcong
  refine ⟨_, ?_, Nat.pos_of_ne_zero fun h => ?_, (Nat.modEq_zero_iff_dvd).1
    ((hcong.of_dvd hdvd).trans ((Nat.modEq_zero_iff_dvd).2 hnx)), digits01 _ _ (stk_le x (k + 1))⟩
  · by_contra hnot
    have hall : ∀ i, i < 9 * k → stk x (k + 1) i = 1 := fun i hi => by
      by_contra h1
      exact hnot (lt_repunit _ _ (stk_le x (k + 1)) i hi (by have := stk_le x (k + 1) i; omega))
    have hd : ∀ j ≤ k, x / 10 ^ j % 10 + (if k - 8 ≤ j then 1 else 0) = 9 := fun j hj => by
      have := Nat.mod_lt (x / 10 ^ j) (show 0 < 10 by norm_num)
      have h7 := hall ((k + 1) * 7 + j) (by omega)
      rw [stk_block x (k + 1) (by omega) _ j (by omega)] at h7
      split_ifs at h7 ⊢ with h
      · have := hgood j h hj; omega
      · have h8 := hall ((k + 1) * 8 + j) (by omega)
        rw [stk_block x (k + 1) (by omega) _ j (by omega)] at h8
        split_ifs at h8; omega
    have hxe := digit_expansion x (k + 1)
    rw [Nat.mod_eq_of_lt (by omega)] at hxe
    have : x + 111111111 * 10 ^ (k - 8) = 10 ^ (k + 1) - 1 := by
      rw [← nine_mul_geom10, ← hxe, mul_sum, show 111111111 * 10 ^ (k - 8) =
        ∑ j ∈ range (k + 1), if k - 8 ≤ j then 10 ^ j else 0 by
          rw [show k + 1 = k - 8 + 9 by omega, sum_range_add, sum_eq_zero fun j hj => if_neg (by
            simp at hj; omega)]; simp [sum_range_succ, pow_add]; ring,
        ← sum_add_distrib]
      exact sum_congr rfl fun j hj => by
        have := hd j (by simp at hj; omega); split_ifs at this ⊢ <;> rw [← this] <;> ring
    exact h9 ((Nat.Coprime.pow_right _ (Nat.Coprime.coprime_dvd_left hdvd
      (Nat.Coprime.coprime_dvd_right (dvd_pow_self 10 (by omega))
        ((Nat.coprime_self_sub_left (Nat.one_le_pow _ _ (by norm_num))).2 (Nat.coprime_one_left _))))).dvd_of_dvd_mul_right
      (by rw [← Nat.sub_eq_of_eq_add' this.symm]; exact Nat.dvd_sub hdvd hnx))
  · rw [h] at hcong
    simp [Nat.ModEq, Nat.mod_eq_of_lt hxT] at hcong
    omega

end OMA.A4290next

theorem OMA.solution : OMA.R_OeisA4290_conjecture_R1_H1_R1_H3_R1.H3 := by
  intro k n hk hn hlt hdvd
  exact OMA.A4290next.sliceC k n hk hn hlt hdvd
