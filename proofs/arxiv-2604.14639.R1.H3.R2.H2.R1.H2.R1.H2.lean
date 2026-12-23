import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `arxiv-2604.14639.R1.H3.R2.H2.R1.H2.R1.H2`

We prove for all `l ≥ 1`, `k ≥ 1` that
`(∑ i ≤ k, C(3k, i)^l) * (∑ i ≤ k + 1, C(k + 1, i)^l) ≠ (∑ i ≤ k + 1, C(3k, i)^l) * (∑ i ≤ k, C(k, i)^l)`.

* `l = 1`: `B(k, 1) = 2^k` reduces a tie to `∑ i ≤ k, C(3k, i) = C(3k, k + 1)`, impossible by
  finite checks for `k ≤ 4` and a geometric prefix induction proving `<` for `k ≥ 5`.
* `l ≥ 2`: the LHS is strictly larger. Two-point HM–AM / power-convexity regrouping gives
  `B(k + 1, l) ≥ 2 * (2(k + 1)/(k + 2))^(l - 1) * B(k, l)` (and Vandermonde gives `(4k + 2)/(k + 1)`
  for `l = 2`), while a Bernoulli lower bound on `C(3k, k - j)/C(3k, k)` and a closed-form
  telescoping bound on `∑ (3j^2 - j) q^j` lower-bound `A(k, l) / C(3k, k)^l`.
-/

namespace OMAProof.Arxiv260414639H2

open Finset

private lemma case_l1 (k : ℕ) (hk : 1 ≤ k) :
    (∑ i ∈ range (k + 1), (3 * k).choose i) * (∑ i ∈ range (k + 2), (k + 1).choose i) ≠
      (∑ i ∈ range (k + 2), (3 * k).choose i) * (∑ i ∈ range (k + 1), k.choose i) := by
  by_cases hsmall : k ≤ 4
  · interval_cases k <;> decide
  have hk5 : 5 ≤ k := by omega
  have hpre : ∀ j ≤ k - 3, (k + 4) * ∑ i ∈ range (j + 1), (3 * k).choose i ≤ (2 * k + 3) * (3 * k).choose j := by
    intro j; induction j with
    | zero => intro _; simp; omega
    | succ j ih =>
      intro hj; have hprev := ih (by omega); rw [Finset.sum_range_succ, mul_add]
      have hch := Nat.choose_succ_right_eq (3 * k) j
      have h1 : (2 * k + 3) * (j + 1) ≤ (k - 1) * (3 * k - j) := by
        have hjz : (j : ℤ) + 1 ≤ (k : ℤ) - 3 := by omega
        have hkz : (5 : ℤ) ≤ (k : ℤ) := by omega
        zify [show 1 ≤ k by omega, show j ≤ 3 * k by omega]
        nlinarith
      have h2 : (2 * k + 3) * (3 * k).choose j * (j + 1) ≤ (k - 1) * (3 * k).choose (j + 1) * (j + 1) :=
        calc _ = (2 * k + 3) * (j + 1) * (3 * k).choose j := by ring
          _ ≤ (k - 1) * (3 * k - j) * (3 * k).choose j := Nat.mul_le_mul_right _ h1
          _ = (k - 1) * ((3 * k).choose j * (3 * k - j)) := by ring
          _ = (k - 1) * ((3 * k).choose (j + 1) * (j + 1)) := by rw [← hch]
          _ = _ := by ring
      have := Nat.le_of_mul_le_mul_right h2 (Nat.succ_pos j)
      have : (k - 1) + (k + 4) = 2 * k + 3 := by omega
      nlinarith
  rw [Nat.sum_range_choose, Nat.sum_range_choose, Finset.sum_range_succ _ (k + 1), pow_succ]
  intro heq
  have hsum_eq : ∑ i ∈ range (k + 1), (3 * k).choose i = (3 * k).choose (k + 1) := by
    have : 0 < 2 ^ k := by positivity
    nlinarith
  have hp := hpre (k - 3) le_rfl
  have hc0 := Nat.choose_succ_right_eq (3 * k) (k - 3)
  have hc1 := Nat.choose_succ_right_eq (3 * k) (k - 2)
  have hc2 := Nat.choose_succ_right_eq (3 * k) (k - 1)
  have hc3 := Nat.choose_succ_right_eq (3 * k) k
  rw [show k - 3 + 1 = k - 2 by omega, show 3 * k - (k - 3) = 2 * k + 3 by omega] at hc0
  rw [show k - 2 + 1 = k - 1 by omega, show 3 * k - (k - 2) = 2 * k + 2 by omega] at hc1
  rw [show k - 1 + 1 = k by omega, show 3 * k - (k - 1) = 2 * k + 1 by omega] at hc2
  rw [show 3 * k - k = 2 * k by omega] at hc3
  have hsplit : ∑ i ∈ range (k + 1), (3 * k).choose i =
      ∑ i ∈ range (k - 3 + 1), (3 * k).choose i + (3 * k).choose (k - 2) +
        (3 * k).choose (k - 1) + (3 * k).choose k := by
    rw [show k + 1 = (k - 2) + 1 + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, show k - 3 + 1 = k - 2 by omega, show k - 2 + 1 = k - 1 by omega,
      show k - 2 + 2 = k by omega]
  have hm0 : (k + 4) * ∑ i ∈ range (k - 3 + 1), (3 * k).choose i ≤ (k - 2) * (3 * k).choose (k - 2) := by
    rw [Nat.mul_comm (2 * k + 3)] at hp; rw [← hc0] at hp; linarith
  have hm1 : (k + 4) * (∑ i ∈ range (k - 3 + 1), (3 * k).choose i + (3 * k).choose (k - 2)) ≤
      (k - 1) * (3 * k).choose (k - 1) := by
    have hk_eq1 : (k - 2) + (k + 4) = 2 * k + 2 := by omega
    have : (k + 4) * (∑ i ∈ range (k - 3 + 1), (3 * k).choose i + (3 * k).choose (k - 2)) ≤
        (2 * k + 2) * (3 * k).choose (k - 2) := by nlinarith
    rw [Nat.mul_comm (2 * k + 2)] at this; rw [← hc1] at this; linarith
  have hm2 : (k + 4) * (∑ i ∈ range (k - 3 + 1), (3 * k).choose i + (3 * k).choose (k - 2) +
      (3 * k).choose (k - 1)) ≤ (2 * k + 3) * (3 * k).choose (k - 1) := by
    have hk_eq2 : (k - 1) + (k + 4) = 2 * k + 3 := by omega
    nlinarith
  have hm3 : (k + 4) * (2 * k + 1) * (∑ i ∈ range (k - 3 + 1), (3 * k).choose i +
      (3 * k).choose (k - 2) + (3 * k).choose (k - 1)) ≤ (2 * k + 3) * k * (3 * k).choose k :=
    calc _ = (2 * k + 1) * ((k + 4) * (∑ i ∈ range (k - 3 + 1), (3 * k).choose i +
              (3 * k).choose (k - 2) + (3 * k).choose (k - 1))) := by ring
      _ ≤ (2 * k + 1) * ((2 * k + 3) * (3 * k).choose (k - 1)) := Nat.mul_le_mul_left _ hm2
      _ = (2 * k + 3) * ((3 * k).choose (k - 1) * (2 * k + 1)) := by ring
      _ = (2 * k + 3) * ((3 * k).choose k * k) := by rw [← hc2]
      _ = _ := by ring
  have hlt := Nat.mul_lt_mul_of_pos_right (show (2 * k + 3) * k * (k + 1) +
    (k + 4) * (2 * k + 1) * (k + 1) < (k + 4) * (2 * k + 1) * (2 * k) by nlinarith)
    (Nat.choose_pos (show k ≤ 3 * k by omega))
  have hm4 : (k + 4) * (2 * k + 1) * (2 * k) * (3 * k).choose k =
      (k + 4) * (2 * k + 1) * (k + 1) * (3 * k).choose (k + 1) := by
    calc _ = (k + 4) * (2 * k + 1) * ((3 * k).choose k * (2 * k)) := by ring
      _ = (k + 4) * (2 * k + 1) * ((3 * k).choose (k + 1) * (k + 1)) := by rw [← hc3]
      _ = _ := by ring
  rw [hsplit] at hsum_eq
  have hm3' := Nat.mul_le_mul_right (k + 1) hm3
  have hsum' : (k + 4) * (2 * k + 1) * (k + 1) * (3 * k).choose (k + 1) =
      (k + 4) * (2 * k + 1) * (∑ i ∈ range (k - 3 + 1), (3 * k).choose i +
        (3 * k).choose (k - 2) + (3 * k).choose (k - 1)) * (k + 1) +
      (k + 4) * (2 * k + 1) * (k + 1) * (3 * k).choose k := by
    rw [← hsum_eq]; ring
  linarith

private lemma ne_of_ratio_gt {l k : ℕ} {L : ℝ}
    (hB : L * ∑ i ∈ range (k + 1), (k.choose i : ℝ) ^ l ≤ ∑ i ∈ range (k + 2), ((k + 1).choose i : ℝ) ^ l)
    (hA : ((3 * k).choose k : ℝ) ^ l * (2 * (k : ℝ) / ((k : ℝ) + 1)) ^ l <
      (L - 1) * ∑ i ∈ range (k + 1), ((3 * k).choose i : ℝ) ^ l) :
    (∑ i ∈ range (k + 1), ((3 * k).choose i) ^ l) * (∑ i ∈ range (k + 2), ((k + 1).choose i) ^ l) ≠
      (∑ i ∈ range (k + 2), ((3 * k).choose i) ^ l) * (∑ i ∈ range (k + 1), (k.choose i) ^ l) := by
  intro heq
  have hreal : (∑ i ∈ range (k + 1), ((3 * k).choose i : ℝ) ^ l) *
        (∑ i ∈ range (k + 2), ((k + 1).choose i : ℝ) ^ l) =
      (∑ i ∈ range (k + 2), ((3 * k).choose i : ℝ) ^ l) *
        (∑ i ∈ range (k + 1), (k.choose i : ℝ) ^ l) := by exact_mod_cast heq
  have hBpos : 0 < ∑ i ∈ range (k + 1), (k.choose i : ℝ) ^ l :=
    Finset.sum_pos (fun i hi => pow_pos (Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))) l)
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
  have hAnn : 0 ≤ ∑ i ∈ range (k + 1), ((3 * k).choose i : ℝ) ^ l := Finset.sum_nonneg fun _ _ => by positivity
  have hch : ((3 * k).choose (k + 1) : ℝ) = ((3 * k).choose k : ℝ) * (2 * (k : ℝ) / ((k : ℝ) + 1)) := by
    have h := Nat.choose_succ_right_eq (3 * k) k; rw [show 3 * k - k = 2 * k by omega] at h
    have hR : ((3 * k).choose (k + 1) : ℝ) * ((k : ℝ) + 1) = ((3 * k).choose k : ℝ) * (2 * (k : ℝ)) := by exact_mod_cast h
    field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]; linarith
  have h1 := mul_le_mul_of_nonneg_left hB hAnn
  rw [Finset.sum_range_succ (fun i => ((3 * k).choose i : ℝ) ^ l) (k + 1), add_mul, hch, mul_pow] at hreal
  linarith [mul_lt_mul_of_pos_right hA hBpos]

private lemma jensen_choose_pow_sum (l k : ℕ) (hl : 1 ≤ l) :
    2 * (2 * ((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ (l - 1) * ∑ i ∈ range (k + 1), ((k.choose i : ℝ) ^ l) ≤
      ∑ j ∈ range (k + 2), (((k + 1).choose j : ℝ) ^ l) := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h2pt : ∀ {u v : ℝ}, 0 < u → 0 < v → 2 * (2 / (u + v)) ^ (l - 1) ≤ (1 / u) ^ (l - 1) + (1 / v) ^ (l - 1) := by
    intro u v hu hv
    have hpow : ∀ (m : ℕ) {x y : ℝ}, 0 ≤ x → 0 ≤ y → ((x + y) / 2) ^ m ≤ (x ^ m + y ^ m) / 2 := by
      intro m x y hx hy; induction m with
      | zero => norm_num
      | succ m ih =>
        rw [pow_succ, pow_succ, pow_succ]
        have hcheb : 0 ≤ (x ^ m - y ^ m) * (x - y) := by
          rcases le_total x y with h | h
          · have := pow_le_pow_left₀ hx h m; nlinarith
          · have := pow_le_pow_left₀ hy h m; nlinarith
        nlinarith [mul_le_mul_of_nonneg_right ih (show 0 ≤ (x + y) / 2 by linarith)]
    have hhm : 2 / (u + v) ≤ (1 / u + 1 / v) / 2 := by
      have : (1 / u + 1 / v) / 2 - 2 / (u + v) = (u - v) ^ 2 / (2 * u * v * (u + v)) := by
        field_simp [hu.ne', hv.ne', (by linarith : u + v ≠ 0)]; ring
      linarith [show 0 ≤ (u - v) ^ 2 / (2 * u * v * (u + v)) by positivity]
    linarith [pow_le_pow_left₀ (by positivity) hhm (l - 1),
      hpow (l - 1) (by positivity : (0 : ℝ) ≤ 1 / u) (by positivity : (0 : ℝ) ≤ 1 / v)]
  have hsplit : ∑ j ∈ range (k + 2), (((k + 1).choose j : ℝ) ^ l) =
      ∑ i ∈ range (k + 1), ((((k + 1 - i : ℕ) : ℝ) / ((k : ℝ) + 1)) * (((k + 1).choose i : ℝ) ^ l) +
        (((i + 1 : ℕ) : ℝ) / ((k : ℝ) + 1)) * (((k + 1).choose (i + 1) : ℝ) ^ l)) := by
    have h1 : ∑ j ∈ range (k + 2), (((k + 1).choose j : ℝ) ^ l) =
        ∑ j ∈ range (k + 2), (((k + 1 - j : ℕ) : ℝ) / ((k : ℝ) + 1) * (((k + 1).choose j : ℝ) ^ l)) +
        ∑ j ∈ range (k + 2), ((j : ℝ) / ((k : ℝ) + 1) * (((k + 1).choose j : ℝ) ^ l)) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j hj => ?_
      rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]; push_cast; field_simp [hk1.ne']; ring
    rw [h1, Finset.sum_range_succ _ (k + 1), Nat.sub_self, Nat.cast_zero, zero_div, zero_mul, add_zero,
      Finset.sum_range_succ' _ (k + 1), Nat.cast_zero, zero_div, zero_mul, add_zero, ← Finset.sum_add_distrib]
  rw [hsplit, Finset.mul_sum]; refine Finset.sum_le_sum fun i hi => ?_
  have hile : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  let u : ℝ := ((k + 1 - i : ℕ) : ℝ) / ((k : ℝ) + 1); let v : ℝ := ((i + 1 : ℕ) : ℝ) / ((k : ℝ) + 1)
  have hu : 0 < u := div_pos (by exact_mod_cast (by omega : 0 < k + 1 - i)) hk1
  have hv : 0 < v := div_pos (by exact_mod_cast Nat.succ_pos i) hk1
  have huv : 2 / (u + v) = 2 * ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
    have huv_add : u + v = ((k : ℝ) + 2) / ((k : ℝ) + 1) := by
      dsimp only [u, v]; rw [Nat.cast_sub (by omega : i ≤ k + 1)]; push_cast
      field_simp [hk1.ne']; ring
    rw [huv_add, div_div_eq_mul_div]
  have hc1 : ((k + 1).choose i : ℝ) = (k.choose i : ℝ) * (1 / u) := by
    have hnat : (k.choose i : ℝ) * ((k : ℝ) + 1) = ((k + 1).choose i : ℝ) * ((k + 1 - i : ℕ) : ℝ) := by exact_mod_cast Nat.choose_mul_succ_eq k i
    have hp : (0 : ℝ) < ((k + 1 - i : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + 1 - i)
    dsimp only [u]; field_simp [hk1.ne', hp.ne']; linarith
  have hc2 : ((k + 1).choose (i + 1) : ℝ) = (k.choose i : ℝ) * (1 / v) := by
    have hnat : ((k : ℝ) + 1) * (k.choose i : ℝ) = ((k + 1).choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_one_mul_choose_eq k i
    have hp : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i
    dsimp only [v]; field_simp [hk1.ne', hp.ne']; linarith
  have hl1 : l = (l - 1) + 1 := by omega
  have ht1 : u * ((k + 1).choose i : ℝ) ^ l = (k.choose i : ℝ) ^ l * (1 / u) ^ (l - 1) := by
    rw [hc1, mul_pow, show (1 / u) ^ l = (1 / u) ^ (l - 1) * (1 / u) by conv_lhs => rw [hl1, pow_succ]]
    field_simp [hu.ne']
  have ht2 : v * ((k + 1).choose (i + 1) : ℝ) ^ l = (k.choose i : ℝ) ^ l * (1 / v) ^ (l - 1) := by
    rw [hc2, mul_pow, show (1 / v) ^ l = (1 / v) ^ (l - 1) * (1 / v) by conv_lhs => rw [hl1, pow_succ]]
    field_simp [hv.ne']
  change 2 * (2 * ((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ (l - 1) * (k.choose i : ℝ) ^ l ≤
    u * ((k + 1).choose i : ℝ) ^ l + v * ((k + 1).choose (i + 1) : ℝ) ^ l
  rw [ht1, ht2, ← mul_add, ← huv, mul_comm _ ((k.choose i : ℝ) ^ l)]
  exact mul_le_mul_of_nonneg_left (h2pt hu hv) (by positivity)

private lemma bernoulli_sub {u : ℝ} (_hu0 : 0 ≤ u) (hu1 : u ≤ 1) (l : ℕ) : 1 - (l : ℝ) * u ≤ (1 - u) ^ l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ]; push_cast
    have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu1
    nlinarith [mul_le_mul_of_nonneg_right ih h1u, mul_nonneg (Nat.cast_nonneg l) (sq_nonneg u)]

private lemma three_sq_sub_nn (m : ℕ) : (0 : ℝ) ≤ 3 * (m : ℝ) ^ 2 - (m : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith

private lemma sum_choose_3k_pow_ge (l k : ℕ) (hl : 1 ≤ l) (hk : 1 ≤ k) :
    let q : ℝ := (2 : ℝ)⁻¹ ^ l
    ((3 * k).choose k : ℝ) ^ l *
        ((1 - q ^ (k + 1)) / (1 - q) - (l : ℝ) * q * (1 + 2 * q) / (2 * (k : ℝ) * (1 - q) ^ 3)) ≤
      ∑ i ∈ range (k + 1), ((3 * k).choose i : ℝ) ^ l := by
  intro q
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub : ∀ j ≤ k, ((3 * k).choose k : ℝ) * (1 - (3 * (j : ℝ) ^ 2 - (j : ℝ)) / (4 * (k : ℝ))) ≤
      (2 : ℝ) ^ j * ((3 * k).choose (k - j) : ℝ) := by
    intro j; induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj; have hjle : j ≤ k := by omega
      have hch_nat : (3 * k).choose (k - j) * (k - j) = (3 * k).choose (k - (j + 1)) * (2 * k + 1 + j) := by
        have h := Nat.choose_succ_right_eq (3 * k) (k - (j + 1))
        rwa [show k - (j + 1) + 1 = k - j by omega, show 3 * k - (k - (j + 1)) = 2 * k + 1 + j by omega] at h
      have hch : ((3 * k).choose (k - j) : ℝ) * ((k : ℝ) - (j : ℝ)) =
          ((3 * k).choose (k - (j + 1)) : ℝ) * (2 * (k : ℝ) + 1 + (j : ℝ)) := by
        have hcast : ((3 * k).choose (k - j) : ℝ) * ((k - j : ℕ) : ℝ) =
            ((3 * k).choose (k - (j + 1)) : ℝ) * ((2 * k + 1 + j : ℕ) : ℝ) := by exact_mod_cast hch_nat
        rw [Nat.cast_sub hjle] at hcast; push_cast at hcast; exact hcast
      have hden_pos : (0 : ℝ) < 2 * (k : ℝ) + 1 + (j : ℝ) := by positivity
      have hr_nn : 0 ≤ 2 * ((k : ℝ) - (j : ℝ)) / (2 * (k : ℝ) + 1 + (j : ℝ)) :=
        div_nonneg (by have : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hjle; linarith) hden_pos.le
      have hr_ge : 1 - (3 * (j : ℝ) + 1) / (2 * (k : ℝ)) ≤ 2 * ((k : ℝ) - (j : ℝ)) / (2 * (k : ℝ) + 1 + (j : ℝ)) := by
        rw [show 2 * ((k : ℝ) - (j : ℝ)) / (2 * (k : ℝ) + 1 + (j : ℝ)) =
          1 - (3 * (j : ℝ) + 1) / (2 * (k : ℝ) + 1 + (j : ℝ)) by field_simp [hden_pos.ne']; ring]
        linarith [div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 3 * (j : ℝ) + 1) (by positivity) (by linarith : 2 * (k : ℝ) ≤ 2 * (k : ℝ) + 1 + (j : ℝ))]
      have hstep_eq : (2 : ℝ) ^ (j + 1) * ((3 * k).choose (k - (j + 1)) : ℝ) =
          (2 * ((k : ℝ) - (j : ℝ)) / (2 * (k : ℝ) + 1 + (j : ℝ))) * ((2 : ℝ) ^ j * ((3 * k).choose (k - j) : ℝ)) := by
        rw [pow_succ]; field_simp [hden_pos.ne']; linarith
      by_cases hneg : 1 - (3 * (j : ℝ) ^ 2 - (j : ℝ)) / (4 * (k : ℝ)) ≤ 0
      · have hdiff : (3 * ((j + 1 : ℕ) : ℝ) ^ 2 - ((j + 1 : ℕ) : ℝ)) / (4 * (k : ℝ)) -
            (3 * (j : ℝ) ^ 2 - (j : ℝ)) / (4 * (k : ℝ)) = (6 * (j : ℝ) + 2) / (4 * (k : ℝ)) := by
          push_cast; field_simp [hk_pos.ne']; ring
        have hneg' : 1 - (3 * ((j + 1 : ℕ) : ℝ) ^ 2 - ((j + 1 : ℕ) : ℝ)) / (4 * (k : ℝ)) ≤ 0 := by
          linarith [show 0 ≤ (6 * (j : ℝ) + 2) / (4 * (k : ℝ)) by positivity]
        exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg').trans (by positivity)
      · have h1 := mul_le_mul_of_nonneg_right hr_ge (by linarith : 0 ≤ 1 - (3 * (j : ℝ) ^ 2 - (j : ℝ)) / (4 * (k : ℝ)))
        have h2 : (1 - (3 * (j : ℝ) + 1) / (2 * (k : ℝ))) * (1 - (3 * (j : ℝ) ^ 2 - (j : ℝ)) / (4 * (k : ℝ))) -
            (1 - (3 * ((j + 1 : ℕ) : ℝ) ^ 2 - ((j + 1 : ℕ) : ℝ)) / (4 * (k : ℝ))) =
            ((3 * (j : ℝ) + 1) / (2 * (k : ℝ))) * ((3 * (j : ℝ) ^ 2 - (j : ℝ)) / (4 * (k : ℝ))) := by
          push_cast; field_simp [hk_pos.ne']; ring
        have hprod : 1 - (3 * ((j + 1 : ℕ) : ℝ) ^ 2 - ((j + 1 : ℕ) : ℝ)) / (4 * (k : ℝ)) ≤
            (2 * ((k : ℝ) - (j : ℝ)) / (2 * (k : ℝ) + 1 + (j : ℝ))) *
              (1 - (3 * (j : ℝ) ^ 2 - (j : ℝ)) / (4 * (k : ℝ))) := by
          linarith [mul_nonneg (show 0 ≤ (3 * (j : ℝ) + 1) / (2 * (k : ℝ)) by positivity)
            (div_nonneg (three_sq_sub_nn j) (show (0 : ℝ) ≤ 4 * (k : ℝ) by positivity))]
        rw [hstep_eq]
        calc ((3 * k).choose k : ℝ) * (1 - (3 * ((j + 1 : ℕ) : ℝ) ^ 2 - ((j + 1 : ℕ) : ℝ)) / (4 * (k : ℝ)))
            ≤ (2 * ((k : ℝ) - (j : ℝ)) / (2 * (k : ℝ) + 1 + (j : ℝ))) *
                (((3 * k).choose k : ℝ) * (1 - (3 * (j : ℝ) ^ 2 - (j : ℝ)) / (4 * (k : ℝ)))) := by
              nlinarith [mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg ((3 * k).choose k))]
          _ ≤ _ := mul_le_mul_of_nonneg_left (ih hjle) hr_nn
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    have : q ≤ (2 : ℝ)⁻¹ ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hl
    norm_num at this; linarith
  rw [← Finset.sum_range_reflect (fun i => ((3 * k).choose i : ℝ) ^ l) (k + 1)]
  have hterm : ∀ j ∈ range (k + 1),
      ((3 * k).choose k : ℝ) ^ l * (q ^ j - (l : ℝ) / (4 * (k : ℝ)) * ((3 * (j : ℝ) ^ 2 - (j : ℝ)) * q ^ j)) ≤
        ((3 * k).choose (k - j) : ℝ) ^ l := fun j hj => by
    have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hu0 : 0 ≤ (3 * (j : ℝ) ^ 2 - (j : ℝ)) / (4 * (k : ℝ)) := div_nonneg (three_sq_sub_nn j) (by positivity)
    rw [show q ^ j - (l : ℝ) / (4 * (k : ℝ)) * ((3 * (j : ℝ) ^ 2 - (j : ℝ)) * q ^ j) =
      q ^ j * (1 - (l : ℝ) * ((3 * (j : ℝ) ^ 2 - (j : ℝ)) / (4 * (k : ℝ)))) by ring]
    by_cases hu1 : (3 * (j : ℝ) ^ 2 - (j : ℝ)) / (4 * (k : ℝ)) ≤ 1
    · have hpow := pow_le_pow_left₀ (mul_nonneg (by positivity) (by linarith)) (hsub j hjle) l
      rw [mul_pow, mul_pow] at hpow
      have hqpow : q ^ j * ((2 : ℝ) ^ j) ^ l = 1 := by
        dsimp only [q]; rw [← pow_mul, ← pow_mul, mul_comm l j, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bernoulli_sub hu0 hu1 l) (pow_nonneg hq0 j))
        (pow_nonneg (Nat.cast_nonneg ((3 * k).choose k)) l)
      have h2 := mul_le_mul_of_nonneg_left hpow (pow_nonneg hq0 j)
      have hre : q ^ j * (((2 : ℝ) ^ j) ^ l * ((3 * k).choose (k - j) : ℝ) ^ l) = ((3 * k).choose (k - j) : ℝ) ^ l := by
        rw [← mul_assoc, hqpow, one_mul]
      linarith
    · have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hq0 j) (by nlinarith))).trans (by positivity)
  have hsum := Finset.sum_le_sum hterm
  simp only [Nat.add_sub_cancel]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, geom_sum_eq hq1.ne,
    show (q ^ (k + 1) - 1) / (q - 1) = (1 - q ^ (k + 1)) / (1 - q) by
      field_simp [(by linarith : q - 1 ≠ 0), (by linarith : 1 - q ≠ 0)]; ring] at hsum
  have hpoly : ∑ j ∈ range (k + 1), (3 * (j : ℝ) ^ 2 - (j : ℝ)) * q ^ j ≤ 2 * q * (1 + 2 * q) / (1 - q) ^ 3 := by
    have hid : (1 - q) ^ 3 * ∑ j ∈ range (k + 1), (3 * (j : ℝ) ^ 2 - (j : ℝ)) * q ^ j =
        2 * q * (1 + 2 * q) -
          ((3 * (k : ℝ) ^ 2 - (k : ℝ)) * (1 - q) ^ 2 + 6 * (k : ℝ) * (1 - q) + 2 + 4 * q) * q ^ (k + 1) := by
      clear hsum hterm hsub hk_pos hk; induction k with
      | zero => simp; ring
      | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
    have hR : 0 ≤ ((3 * (k : ℝ) ^ 2 - (k : ℝ)) * (1 - q) ^ 2 + 6 * (k : ℝ) * (1 - q) + 2 + 4 * q) * q ^ (k + 1) :=
      mul_nonneg (by nlinarith [sq_nonneg (1 - q), three_sq_sub_nn k]) (pow_nonneg hq0 _)
    rw [le_div_iff₀ (pow_pos (by linarith : 0 < 1 - q) 3)]; linarith
  have hmp : (l : ℝ) / (4 * (k : ℝ)) * (∑ j ∈ range (k + 1), (3 * (j : ℝ) ^ 2 - (j : ℝ)) * q ^ j) ≤
      (l : ℝ) * q * (1 + 2 * q) / (2 * (k : ℝ) * (1 - q) ^ 3) := by
    linarith [mul_le_mul_of_nonneg_left hpoly (show 0 ≤ (l : ℝ) / (4 * (k : ℝ)) by positivity),
      show (l : ℝ) / (4 * (k : ℝ)) * (2 * q * (1 + 2 * q) / (1 - q) ^ 3) =
        (l : ℝ) * q * (1 + 2 * q) / (2 * (k : ℝ) * (1 - q) ^ 3) by
          field_simp [hk_pos.ne', (by linarith : 1 - q ≠ 0)]; ring]
  exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans hsum

private lemma case_l2 (k : ℕ) (hk : 1 ≤ k) :
    (∑ i ∈ range (k + 1), ((3 * k).choose i) ^ 2) * (∑ i ∈ range (k + 2), ((k + 1).choose i) ^ 2) ≠
      (∑ i ∈ range (k + 2), ((3 * k).choose i) ^ 2) * (∑ i ∈ range (k + 1), (k.choose i) ^ 2) := by
  by_cases hk1 : k = 1
  · subst hk1; decide
  have hk2 : 2 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB : ((4 * (k : ℝ) + 2) / ((k : ℝ) + 1)) * ∑ i ∈ range (k + 1), (k.choose i : ℝ) ^ 2 ≤
      ∑ i ∈ range (k + 2), ((k + 1).choose i : ℝ) ^ 2 := by
    have ha := Nat.add_one_mul_choose_eq (2 * k + 1) k
    have hb := Nat.choose_mul_succ_eq (2 * k) k; rw [show 2 * k + 1 - k = k + 1 by omega] at hb
    have hc : (2 * (k + 1)).choose (k + 1) * (k + 1) * (k + 1) = (2 * (2 * k + 1) * (2 * k).choose k) * (k + 1) :=
      calc (2 * (k + 1)).choose (k + 1) * (k + 1) * (k + 1)
          = ((2 * k + 1 + 1).choose (k + 1) * (k + 1)) * (k + 1) := by rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
        _ = ((2 * k + 1 + 1) * (2 * k + 1).choose k) * (k + 1) := by rw [← ha]
        _ = (2 * k + 2) * ((2 * k + 1).choose k * (k + 1)) := by ring
        _ = (2 * k + 2) * ((2 * k).choose k * (2 * k + 1)) := by rw [← hb]
        _ = _ := by ring
    have hvrR : 2 * (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) =
        ((2 * (k + 1)).choose (k + 1) : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast (Nat.mul_right_cancel (Nat.succ_pos k) hc).symm
    have hv1 : ∑ i ∈ range (k + 1), (k.choose i : ℝ) ^ 2 = ((2 * k).choose k : ℝ) := by exact_mod_cast Nat.sum_range_choose_sq k
    have hv2 : ∑ i ∈ range (k + 2), ((k + 1).choose i : ℝ) ^ 2 = ((2 * (k + 1)).choose (k + 1) : ℝ) := by exact_mod_cast Nat.sum_range_choose_sq (k + 1)
    rw [hv1, hv2]; exact le_of_eq (by field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]; linarith)
  refine ne_of_ratio_gt hB ?_
  have h4pow_gen : ∀ n : ℕ, 1 ≤ n → 4 * n ≤ 4 ^ n := fun n hn => by
    induction n, hn using Nat.le_induction with | base => norm_num | succ m hm ih => rw [pow_succ]; nlinarith
  have h4pow : 4 * k ≤ 4 ^ k := h4pow_gen k hk
  have hq_le : ((2 : ℝ)⁻¹ ^ 2) ^ (k + 1) ≤ 1 / (16 * (k : ℝ)) := by
    rw [show (2 : ℝ)⁻¹ ^ 2 = (4 : ℝ)⁻¹ by norm_num, pow_succ, inv_pow,
      show (1 : ℝ) / (16 * (k : ℝ)) = (4 * (k : ℝ))⁻¹ * (4 : ℝ)⁻¹ by ring]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (by exact_mod_cast h4pow)) (by norm_num)
  have hA : ((3 * k).choose k : ℝ) ^ 2 * (4 / 3 - 35 / (36 * (k : ℝ))) ≤ ∑ i ∈ range (k + 1), ((3 * k).choose i : ℝ) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans (sum_choose_3k_pow_ge 2 k (by omega) hk)
    have hq_le' : ((1 : ℝ) / 4) ^ (k + 1) ≤ 1 / (16 * (k : ℝ)) := by
      simpa only [show ((2 : ℝ)⁻¹ ^ 2) = (1 : ℝ) / 4 by norm_num] using hq_le
    norm_num
    have hdiv : (1 - ((1 : ℝ) / 4) ^ (k + 1)) / (3 / 4) - 3 / 4 / (2 * (k : ℝ) * (27 / 64)) =
        4 / 3 - 4 / 3 * ((1 : ℝ) / 4) ^ (k + 1) - 8 / (9 * (k : ℝ)) := by
      field_simp [hk_pos.ne']; ring
    have hcomb : 4 / 3 * (1 / (16 * (k : ℝ))) + 8 / (9 * (k : ℝ)) = 35 / (36 * (k : ℝ)) := by
      field_simp [hk_pos.ne']; ring
    linarith [hq_le', hdiv, hcomb]
  have hLsub : (4 * (k : ℝ) + 2) / ((k : ℝ) + 1) - 1 = (3 * (k : ℝ) + 1) / ((k : ℝ) + 1) := by
    field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]; ring
  have hstrict : (2 * (k : ℝ) / ((k : ℝ) + 1)) ^ 2 < (3 * (k : ℝ) + 1) / ((k : ℝ) + 1) * (4 / 3 - 35 / (36 * (k : ℝ))) := by
    rw [← sub_pos, show (3 * (k : ℝ) + 1) / ((k : ℝ) + 1) * (4 / 3 - 35 / (36 * (k : ℝ))) -
        (2 * (k : ℝ) / ((k : ℝ) + 1)) ^ 2 =
      (87 * (k : ℝ) ^ 2 - 92 * (k : ℝ) - 35) / (36 * (k : ℝ) * ((k : ℝ) + 1) ^ 2) by
      field_simp [hk_pos.ne', (by positivity : (k : ℝ) + 1 ≠ 0)]; ring]
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    exact div_pos (by nlinarith) (by positivity)
  have hCpos : 0 < ((3 * k).choose k : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) 2
  rw [hLsub]
  linarith [mul_lt_mul_of_pos_left hstrict hCpos, mul_le_mul_of_nonneg_left hA (show 0 ≤ (3 * (k : ℝ) + 1) / ((k : ℝ) + 1) by positivity)]

private lemma case_l3_ge_large (l k : ℕ) (hl : 3 ≤ l) (hk : 1 ≤ k)
    (h1term : ¬ ((l = 3 ∧ k ≤ 5) ∨ (4 ≤ l ∧ k < l))) :
    let q : ℝ := (2 : ℝ)⁻¹ ^ l
    ((3 * k).choose k : ℝ) ^ l * ((k : ℝ) / ((k : ℝ) + 1)) ^ l <
      ((((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ (l - 1) - q) * ∑ i ∈ range (k + 1), ((3 * k).choose i : ℝ) ^ l := by
  intro q
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  have hCpos : 0 < ((3 * k).choose k : ℝ) ^ l := pow_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) l
  have hq0 : 0 ≤ q := by positivity
  have hq_pos : 0 < q := by positivity
  have hq2l : q * (2 : ℝ) ^ l = 1 := by dsimp only [q]; rw [inv_pow, inv_mul_cancel₀ (by positivity)]
  have hu_le : ((k : ℝ) / ((k : ℝ) + 1)) ^ (l - 1) ≤ (((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ (l - 1) := by
    refine pow_le_pow_left₀ (by positivity) ?_ (l - 1)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hkl' : l ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  have hq_le8 : q ≤ 1 / 8 := by
    have : q ≤ (2 : ℝ)⁻¹ ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hl
    norm_num at this; exact this
  have hA_sim : ((3 * k).choose k : ℝ) ^ l * ((1 - q ^ (k + 1)) / (1 - q) - (l : ℝ) * q / (k : ℝ)) ≤
      ∑ i ∈ range (k + 1), ((3 * k).choose i : ℝ) ^ l := by
    have hcoef1 : (1 + 2 * q) / (2 * (1 - q) ^ 3) ≤ 1 := by
      rw [div_le_one (by nlinarith [pow_pos (by linarith : 0 < 1 - q) 3])]
      have : (7 / 8 : ℝ) ^ 3 ≤ (1 - q) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      norm_num at this; nlinarith
    have herr : (l : ℝ) * q * (1 + 2 * q) / (2 * (k : ℝ) * (1 - q) ^ 3) ≤ (l : ℝ) * q / (k : ℝ) := by
      rw [show (l : ℝ) * q * (1 + 2 * q) / (2 * (k : ℝ) * (1 - q) ^ 3) =
          ((l : ℝ) * q / (k : ℝ)) * ((1 + 2 * q) / (2 * (1 - q) ^ 3)) by
            field_simp [hk_pos.ne', (by linarith : 1 - q ≠ 0)]]
      exact mul_le_of_le_one_right (by positivity) hcoef1
    have hge := sum_choose_3k_pow_ge l k (by omega) hk
    change ((3 * k).choose k : ℝ) ^ l *
        ((1 - q ^ (k + 1)) / (1 - q) - (l : ℝ) * q * (1 + 2 * q) / (2 * (k : ℝ) * (1 - q) ^ 3)) ≤ _ at hge
    exact (mul_le_mul_of_nonneg_left (by linarith) hCpos.le).trans hge
  let u : ℝ := ((k : ℝ) / ((k : ℝ) + 1)) ^ (l - 1)
  have hfrac : (k : ℝ) / ((k : ℝ) + 1) = 1 - 1 / ((k : ℝ) + 1) := by field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]; ring
  have hu_lb : 1 - ((l - 1 : ℕ) : ℝ) / ((k : ℝ) + 1) ≤ u := by
    dsimp only [u]; rw [hfrac]
    simpa [div_eq_mul_inv] using bernoulli_sub (by positivity : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1))
      ((div_le_one (by positivity)).mpr (by linarith)) (l - 1)
  have h1_sub_ul : 1 - u * ((k : ℝ) / ((k : ℝ) + 1)) ≤ (l : ℝ) / ((k : ℝ) + 1) := by
    rw [show u * ((k : ℝ) / ((k : ℝ) + 1)) = (1 - 1 / ((k : ℝ) + 1)) ^ l by
      dsimp only [u]; rw [hfrac]; conv_rhs => rw [show l = (l - 1) + 1 by omega, pow_succ]]
    linarith [bernoulli_sub (by positivity : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1))
      ((div_le_one (by positivity)).mpr (by linarith)) l,
      show (l : ℝ) * (1 / ((k : ℝ) + 1)) = (l : ℝ) / ((k : ℝ) + 1) by ring]
  have hqk : q ^ k ≤ 1 / (8 * ((k : ℝ) + 1)) := by
    have h8pow_gen : ∀ n : ℕ, 2 ≤ n → 8 * (n + 1) ≤ 8 ^ n := fun n hn => by
      induction n, hn using Nat.le_induction with | base => norm_num | succ m hm ih => rw [pow_succ]; nlinarith
    have h8pow : 8 * (k + 1) ≤ 8 ^ k := h8pow_gen k hk2
    refine (pow_le_pow_left₀ hq0 hq_le8 k).trans ?_
    rw [one_div, inv_pow, one_div]; exact inv_anti₀ (by positivity) (by exact_mod_cast h8pow)
  have hkey : q * ((l : ℝ) + u * (1 / 8 + (l : ℝ) * ((k : ℝ) + 1) / (k : ℝ))) < u := by
    have hu_pos : 0 < u := by positivity
    by_cases hl3 : l = 3
    · subst hl3
      have hk6R : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 6 ≤ k)
      have hqval : q = 1 / 8 := by dsimp only [q]; norm_num
      have hu57 : (5 / 7 : ℝ) ≤ u := by
        have hu' : 1 - 2 / ((k : ℝ) + 1) ≤ u := by simpa using hu_lb
        linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num) (by linarith : (7 : ℝ) ≤ (k : ℝ) + 1)]
      have hkdiv : ((k : ℝ) + 1) / (k : ℝ) ≤ 7 / 6 := by rw [div_le_div_iff₀ hk_pos (by norm_num)]; linarith
      have h3k : ((3 : ℕ) : ℝ) * ((k : ℝ) + 1) / (k : ℝ) ≤ 7 / 2 := by
        rw [mul_div_assoc]; push_cast; linarith
      rw [hqval]; push_cast; nlinarith
    · have hl4 : 4 ≤ l := by omega
      have hkdiv : ((k : ℝ) + 1) / (k : ℝ) ≤ 5 / 4 := by
        have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 4 ≤ k)
        rw [div_le_div_iff₀ hk_pos (by norm_num)]; linarith
      have hu2 : 2 / ((l : ℝ) + 1) ≤ u := by
        have h1 : ((l - 1 : ℕ) : ℝ) / ((k : ℝ) + 1) ≤ ((l : ℝ) - 1) / ((l : ℝ) + 1) := by
          rw [Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one]
          exact div_le_div_of_nonneg_left (by have : (4 : ℝ) ≤ (l : ℝ) := Nat.cast_le.mpr hl4; linarith)
            (by positivity) (by have : (l : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hkl'; linarith)
        linarith [show 1 - ((l : ℝ) - 1) / ((l : ℝ) + 1) = 2 / ((l : ℝ) + 1) by field_simp [(by positivity : (l : ℝ) + 1 ≠ 0)]; ring]
      have h2pow_gen : ∀ m : ℕ, 4 ≤ m → 4 * (m : ℝ) ^ 2 + 14 * (m : ℝ) + 1 < 8 * (2 : ℝ) ^ m := fun m hm => by
        induction m, hm using Nat.le_induction with
        | base => norm_num
        | succ m hm ih =>
          rw [pow_succ (2 : ℝ) m]; push_cast
          have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          nlinarith
      have h2pow : 4 * (l : ℝ) ^ 2 + 14 * (l : ℝ) + 1 < 8 * (2 : ℝ) ^ l := h2pow_gen l hl4
      have hmul_u : (l : ℝ) + u * (1 / 8 + (l : ℝ) * ((k : ℝ) + 1) / (k : ℝ)) < u * (2 : ℝ) ^ l := by
        have h1 : (l : ℝ) ≤ u * ((l : ℝ) * ((l : ℝ) + 1) / 2) := by
          have := mul_le_mul_of_nonneg_right hu2 (show 0 ≤ (l : ℝ) * ((l : ℝ) + 1) / 2 by positivity)
          linarith [show 2 / ((l : ℝ) + 1) * ((l : ℝ) * ((l : ℝ) + 1) / 2) = (l : ℝ) by field_simp [(by positivity : (l : ℝ) + 1 ≠ 0)]]
        have h3 : (l : ℝ) * ((k : ℝ) + 1) / (k : ℝ) ≤ (l : ℝ) * (5 / 4) := by
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hkdiv hl_pos.le
        nlinarith [mul_lt_mul_of_pos_left h2pow hu_pos]
      have := mul_lt_mul_of_pos_left hmul_u hq_pos
      rwa [← mul_assoc, mul_comm q u, mul_assoc, hq2l, mul_one] at this
  have hstrict : u * ((k : ℝ) / ((k : ℝ) + 1)) < (u - q) * ((1 - q ^ (k + 1)) / (1 - q) - (l : ℝ) * q / (k : ℝ)) := by
    have h1q : 0 < 1 - q := by linarith
    rw [← mul_lt_mul_iff_left₀ h1q, mul_comm _ (1 - q), mul_comm _ (1 - q)]
    have hid : (1 - q) * ((u - q) * ((1 - q ^ (k + 1)) / (1 - q) - (l : ℝ) * q / (k : ℝ))) -
          (1 - q) * (u * ((k : ℝ) / ((k : ℝ) + 1))) =
        (u / ((k : ℝ) + 1) - q * (1 - u * ((k : ℝ) / ((k : ℝ) + 1))) - u * q * q ^ k - u * q * (l : ℝ) / (k : ℝ)) +
        (q ^ (k + 2) + q ^ 2 * (1 - q) * (l : ℝ) / (k : ℝ) + u * q ^ 2 * (l : ℝ) / (k : ℝ)) := by
      field_simp [h1q.ne', hk_pos.ne', (by positivity : (k : ℝ) + 1 ≠ 0)]
      rw [pow_succ q (k + 1), pow_succ q k]; ring
    have hextra : 0 ≤ q ^ (k + 2) + q ^ 2 * (1 - q) * (l : ℝ) / (k : ℝ) + u * q ^ 2 * (l : ℝ) / (k : ℝ) := by positivity
    have hkey_div := div_lt_div_of_pos_right hkey (by positivity : (0 : ℝ) < (k : ℝ) + 1)
    rw [show q * ((l : ℝ) + u * (1 / 8 + (l : ℝ) * ((k : ℝ) + 1) / (k : ℝ))) / ((k : ℝ) + 1) =
      q * ((l : ℝ) / ((k : ℝ) + 1)) + u * q * (1 / (8 * ((k : ℝ) + 1))) + u * q * (l : ℝ) / (k : ℝ) by
      field_simp [hk_pos.ne', (by positivity : (k : ℝ) + 1 ≠ 0)]; ring] at hkey_div
    have h1_mul := mul_le_mul_of_nonneg_left h1_sub_ul hq0
    have hqk_mul := mul_le_mul_of_nonneg_left hqk (show 0 ≤ u * q by positivity)
    linarith only [hid, hextra, hkey_div, h1_mul, hqk_mul]
  have huq_nn : 0 ≤ u - q := by
    have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (by omega : 1 ≤ l)
    have hterm_nn : 0 ≤ u * (1 / 8 + (l : ℝ) * ((k : ℝ) + 1) / (k : ℝ)) := by positivity
    nlinarith only [hkey, hq0, hl1, hterm_nn]
  have hlb_nn : 0 ≤ (1 - q ^ (k + 1)) / (1 - q) - (l : ℝ) * q / (k : ℝ) := by
    by_contra hneg
    have hneg' : (1 - q ^ (k + 1)) / (1 - q) - (l : ℝ) * q / (k : ℝ) ≤ 0 := by linarith only [hneg]
    have hnp := mul_nonpos_of_nonneg_of_nonpos huq_nn hneg'
    have hpos_lhs : 0 ≤ u * ((k : ℝ) / ((k : ℝ) + 1)) := by positivity
    linarith only [hstrict, hnp, hpos_lhs]
  have h1 := mul_le_mul_of_nonneg_right (show u - q ≤ (((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ (l - 1) - q by linarith only [hu_le]) hlb_nn
  have h2 := mul_le_mul_of_nonneg_left hA_sim (show 0 ≤ (((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ (l - 1) - q by linarith only [hu_le, huq_nn])
  rw [show ((k : ℝ) / ((k : ℝ) + 1)) ^ l = u * ((k : ℝ) / ((k : ℝ) + 1)) by
    dsimp only [u]; conv_lhs => rw [show l = (l - 1) + 1 by omega, pow_succ]]
  calc ((3 * k).choose k : ℝ) ^ l * (u * ((k : ℝ) / ((k : ℝ) + 1)))
      < ((3 * k).choose k : ℝ) ^ l *
          ((((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ (l - 1) - q) *
          ((1 - q ^ (k + 1)) / (1 - q) - (l : ℝ) * q / (k : ℝ)) := by
        rw [mul_assoc]; exact mul_lt_mul_of_pos_left (hstrict.trans_le h1) hCpos
    _ = ((((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ (l - 1) - q) *
          (((3 * k).choose k : ℝ) ^ l * ((1 - q ^ (k + 1)) / (1 - q) - (l : ℝ) * q / (k : ℝ))) := by ring
    _ ≤ ((((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ (l - 1) - q) *
          ∑ i ∈ range (k + 1), ((3 * k).choose i : ℝ) ^ l := h2

private lemma case_l3_ge (l k : ℕ) (hl : 3 ≤ l) (hk : 1 ≤ k) :
    (∑ i ∈ range (k + 1), ((3 * k).choose i) ^ l) * (∑ i ∈ range (k + 2), ((k + 1).choose i) ^ l) ≠
      (∑ i ∈ range (k + 2), ((3 * k).choose i) ^ l) * (∑ i ∈ range (k + 1), (k.choose i) ^ l) := by
  refine ne_of_ratio_gt (jensen_choose_pow_sum l k (by omega)) ?_
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  have hCpos : 0 < ((3 * k).choose k : ℝ) ^ l := pow_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) l
  let q : ℝ := (2 : ℝ)⁻¹ ^ l
  have hq0 : 0 ≤ q := by positivity
  have hq_pos : 0 < q := by positivity
  have hq2l : q * (2 : ℝ) ^ l = 1 := by dsimp only [q]; rw [inv_pow, inv_mul_cancel₀ (by positivity)]
  rw [← mul_lt_mul_iff_left₀ hq_pos]
  have hL2 : q * ((2 * (2 * ((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ (l - 1) - 1) *
        ∑ i ∈ range (k + 1), ((3 * k).choose i : ℝ) ^ l) =
      ((((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ (l - 1) - q) * ∑ i ∈ range (k + 1), ((3 * k).choose i : ℝ) ^ l := by
    have : q * (2 * (2 * ((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ (l - 1) - 1) =
        (((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ (l - 1) - q := by
      rw [show 2 * ((k : ℝ) + 1) / ((k : ℝ) + 2) = 2 * (((k : ℝ) + 1) / ((k : ℝ) + 2)) by ring,
        mul_pow, ← mul_assoc, ← pow_succ', show l - 1 + 1 = l by omega, mul_sub, mul_one, ← mul_assoc, hq2l, one_mul]
    rw [← mul_assoc, this]
  have hR2 : q * (((3 * k).choose k : ℝ) ^ l * (2 * (k : ℝ) / ((k : ℝ) + 1)) ^ l) =
      ((3 * k).choose k : ℝ) ^ l * ((k : ℝ) / ((k : ℝ) + 1)) ^ l := by
    have : q * (2 * (k : ℝ) / ((k : ℝ) + 1)) ^ l = ((k : ℝ) / ((k : ℝ) + 1)) ^ l := by
      rw [show 2 * (k : ℝ) / ((k : ℝ) + 1) = 2 * ((k : ℝ) / ((k : ℝ) + 1)) by ring, mul_pow, ← mul_assoc, hq2l, one_mul]
    rw [← this]; ring
  rw [mul_comm _ q, mul_comm _ q, hL2, hR2]
  have hu_le : ((k : ℝ) / ((k : ℝ) + 1)) ^ (l - 1) ≤ (((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ (l - 1) := by
    refine pow_le_pow_left₀ (by positivity) ?_ (l - 1)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  by_cases h1term : (l = 3 ∧ k ≤ 5) ∨ (4 ≤ l ∧ k < l)
  · have hA1 : ((3 * k).choose k : ℝ) ^ l ≤ ∑ i ∈ range (k + 1), ((3 * k).choose i : ℝ) ^ l :=
      Finset.single_le_sum (f := fun i => ((3 * k).choose i : ℝ) ^ l) (fun _ _ => by positivity)
        (Finset.mem_range.mpr (lt_add_one k))
    have hlt_one : ((k : ℝ) / ((k : ℝ) + 1)) ^ l < (((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ (l - 1) - q := by
      rcases h1term with ⟨rfl, hk5⟩ | ⟨hl4, hkl⟩
      · dsimp only [q]; interval_cases k <;> norm_num
      · by_cases hk1 : k = 1
        · subst hk1
          have h1 : (2 : ℝ)⁻¹ ^ (l - 1) < (2 / 3 : ℝ) ^ (l - 1) := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
          have h2 : (2 : ℝ)⁻¹ ^ (l - 1) = 2 * q := by
            dsimp only [q]
            conv_rhs => rw [show l = (l - 1) + 1 by omega, pow_succ]
            ring
          rw [show (((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) + 1)) ^ l = q by dsimp only [q]; norm_num,
            show (((1 : ℕ) : ℝ) + 1) / (((1 : ℕ) : ℝ) + 2) = 2 / 3 by norm_num]; linarith
        · have hdiff : ((k : ℝ) / ((k : ℝ) + 1)) ^ (l - 1) - ((k : ℝ) / ((k : ℝ) + 1)) ^ l =
              ((k : ℝ) / ((k : ℝ) + 1)) ^ (l - 1) / ((k : ℝ) + 1) := by
            conv_lhs => rhs; rw [show l = (l - 1) + 1 by omega, pow_succ]
            field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]; ring
          have h23 : (2 / 3 : ℝ) ^ (l - 1) ≤ ((k : ℝ) / ((k : ℝ) + 1)) ^ (l - 1) := by
            refine pow_le_pow_left₀ (by norm_num) ?_ (l - 1)
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]
            have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
            linarith
          have hdiv := div_le_div₀ (by positivity) h23 (by positivity : (0 : ℝ) < (k : ℝ) + 1)
            (by exact_mod_cast (by omega : k + 1 ≤ l) : (k : ℝ) + 1 ≤ (l : ℝ))
          have hgt_gen : ∀ m : ℕ, 4 ≤ m → (m : ℝ) < 2 * (4 / 3 : ℝ) ^ (m - 1) := fun m hm => by
            induction m, hm using Nat.le_induction with
            | base => norm_num
            | succ m hm ih =>
              rw [show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ]
              have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
              push_cast; nlinarith
          have hgt : (l : ℝ) < 2 * (4 / 3 : ℝ) ^ (l - 1) := hgt_gen l hl4
          have hql : q < (2 / 3 : ℝ) ^ (l - 1) / (l : ℝ) := by
            rw [lt_div_iff₀ hl_pos]
            have hpow_eq : (2 / 3 : ℝ) ^ (l - 1) = q * (2 * (4 / 3 : ℝ) ^ (l - 1)) := by
              dsimp only [q]
              conv_rhs => arg 1; rw [show l = (l - 1) + 1 by omega, pow_succ]
              rw [show (4 / 3 : ℝ) = 2 * (2 / 3) by norm_num, mul_pow]
              have : (2 : ℝ)⁻¹ ^ (l - 1) * 2 ^ (l - 1) = 1 := by
                rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
              calc (2 / 3 : ℝ) ^ (l - 1)
                  = 1 * (2 / 3 : ℝ) ^ (l - 1) := (one_mul _).symm
                _ = ((2 : ℝ)⁻¹ ^ (l - 1) * 2 ^ (l - 1)) * (2 / 3 : ℝ) ^ (l - 1) := by rw [this]
                _ = (2 : ℝ)⁻¹ ^ (l - 1) * (2 : ℝ)⁻¹ * (2 * (2 ^ (l - 1) * (2 / 3 : ℝ) ^ (l - 1))) := by ring
            rw [hpow_eq]; exact mul_lt_mul_of_pos_left hgt hq_pos
          linarith
    have hrhs_nn : 0 ≤ (((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ (l - 1) - q := by
      linarith [pow_nonneg (show 0 ≤ (k : ℝ) / ((k : ℝ) + 1) by positivity) l]
    exact (mul_lt_mul_of_pos_left hlt_one hCpos).trans_le
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hA1 hrhs_nn)
  · exact case_l3_ge_large l k hl hk h1term

end OMAProof.Arxiv260414639H2

theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1.H2 := by
  intro l k hl hk
  rcases (show l = 1 ∨ l = 2 ∨ 3 ≤ l by omega) with rfl | rfl | hl3
  · simpa using OMAProof.Arxiv260414639H2.case_l1 k hk
  · exact OMAProof.Arxiv260414639H2.case_l2 k hk
  · exact OMAProof.Arxiv260414639H2.case_l3_ge l k hl3 hk
