import OMAStatements.S_oeis_a059777
import Mathlib

namespace OMA.P_oeis_a059777
open PowerSeries OMA.S_oeis_a059777

noncomputable abbrev y : PowerSeries ℚ := -PowerSeries.X

def tri (m : ℕ) : ℕ := m * (m - 1) / 2

lemma tri_succ (m : ℕ) : tri (m + 1) = tri m + m := by
  unfold tri
  rcases m with _ | m
  · simp
  · simp only [Nat.add_sub_cancel]
    have : (m + 1 + 1) * (m + 1) = m * (m + 1) + 2 * (m + 1) := by ring
    rw [this, Nat.add_mul_div_left _ _ (by norm_num), Nat.mul_comm (m+1) m]

noncomputable def P (M k : ℕ) : PowerSeries ℚ :=
  ∑ m ∈ Finset.range M, y ^ (tri m + m * k) * (1 - y ^ (m + 1))

noncomputable def E (M k : ℕ) : PowerSeries ℚ :=
  -(y ^ (tri M + M * k) * (1 - y ^ M) * (1 - y ^ (M + 1)))

lemma P_rec (M k : ℕ) :
    P M k - (1 + y ^ k) * P M (k + 1) + y ^ (k + 2) * P M (k + 2) = E M k := by
  induction M with
  | zero => simp [P, E]
  | succ M ih =>
    simp only [P, Finset.sum_range_succ, E] at ih ⊢
    rw [tri_succ]
    linear_combination ih

end OMA.P_oeis_a059777

namespace OMA.P_oeis_a059777
open PowerSeries OMA.S_oeis_a059777

lemma cc_y_pow (e : ℕ) : constantCoeff (y ^ e) = if e = 0 then 1 else 0 := by
  rcases e with _ | e
  · simp
  · simp [map_pow]

lemma X_dvd_y_pow (e : ℕ) : (X : PowerSeries ℚ) ^ e ∣ y ^ e :=
  pow_dvd_pow_of_dvd (by simp) e

lemma q_const (d k : ℕ) : constantCoeff (q (k + 1) d) = 1 := by
  induction d generalizing k with
  | zero => simp [q]
  | succ d ih => simp [q, map_pow]

lemma q_ne (d k : ℕ) : constantCoeff (q (k + 1) d) ≠ 0 := by simp [q_const]

lemma P_const (M k : ℕ) (hM : 1 ≤ M) : constantCoeff (P M (k + 1)) = 1 := by
  induction M with
  | zero => omega
  | succ M ih =>
    rcases Nat.eq_zero_or_pos M with rfl | hpos
    · simp [P, tri, map_pow]
    · rw [P, Finset.sum_range_succ, map_add, ← P, ih hpos, map_mul, cc_y_pow,
        if_neg (by positivity)]
      simp

lemma P_ne (M k : ℕ) (hM : 1 ≤ M) : constantCoeff (P M (k + 1)) ≠ 0 := by
  simp [P_const M k hM]

lemma E_dvd (M k N : ℕ) (h : N ≤ tri M) : (X : PowerSeries ℚ) ^ N ∣ E M k := by
  unfold E
  rw [dvd_neg, mul_assoc]
  exact Dvd.dvd.mul_right ((pow_dvd_pow _ (by omega)).trans (X_dvd_y_pow _)) _

lemma approx (M N : ℕ) (hM : 1 ≤ M) (hN : N ≤ tri M) :
    ∀ d, d ≤ N → ∀ k, (X : PowerSeries ℚ) ^ d ∣ q k d - P M k * (P M (k + 1))⁻¹ := by
  intro d
  induction d with
  | zero => intros; simp
  | succ d ih =>
    intro hd k
    obtain ⟨c, hc⟩ := ih (by omega) (k + 1)
    rw [show k + 1 + 1 = k + 2 from rfl] at hc
    obtain ⟨e, he⟩ := (E_dvd M k (d + 1) (by omega))
    have h1 : q (k + 1) d * (q (k + 1) d)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (q_ne d k)
    have h2 : P M (k + 1) * (P M (k + 1))⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (P_ne M k hM)
    have h3 : P M (k + 2) * (P M (k + 2))⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (P_ne M (k + 1) hM)
    have hr := P_rec M k
    refine ⟨-(y ^ (k + 1) * (q (k + 1) d)⁻¹ * (P M (k + 1))⁻¹ * P M (k + 2) * c)
      - e * (P M (k + 1))⁻¹, ?_⟩
    simp only [q]
    linear_combination (-(P M (k + 1))⁻¹) * hr - (1 + y ^ k) * h2 - (P M (k + 1))⁻¹ * he
      - (y ^ (k + 1) * X * (q (k + 1) d)⁻¹ * (P M (k + 1))⁻¹ * P M (k + 2)) * hc
      - y ^ (k + 2) * (P M (k + 1))⁻¹ * P M (k + 2) * h1
      + y ^ (k + 2) * (q (k + 1) d)⁻¹ * P M (k + 2) * (P M (k + 2))⁻¹ * h2
      + y ^ (k + 2) * (q (k + 1) d)⁻¹ * h3

end OMA.P_oeis_a059777

namespace OMA.P_oeis_a059777
open PowerSeries OMA.S_oeis_a059777

noncomputable def f (i : ℕ) : PowerSeries ℚ :=
  if i = 1 then 1 else if i % 2 = 0 then (1 - X ^ i)⁻¹ else 1 + X ^ i

noncomputable def G (K : ℕ) : PowerSeries ℚ := ∏ i ∈ Finset.range K, f (i + 1)

lemma ways_even (k n : ℕ) (hk : (k + 1) % 2 = 0) (hn : k + 1 ≤ n) :
    ways (k + 1) n = ways k n + ways (k + 1) (n - (k + 1)) := by
  have h1 : k + 1 ≠ 1 := by omega
  simp only [ways, h1, hk, if_false, if_true]
  rw [Nat.div_eq_sub_div (by omega) hn, Finset.sum_range_succ']
  simp only [zero_mul, Nat.sub_zero]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  rw [Nat.sub_sub]
  congr 1
  ring

lemma ways_even_lt (k n : ℕ) (hk : (k + 1) % 2 = 0) (hn : n < k + 1) :
    ways (k + 1) n = ways k n := by
  have h1 : k + 1 ≠ 1 := by omega
  simp only [ways, h1, hk, if_false, if_true]
  rw [Nat.div_eq_of_lt hn]
  simp

lemma one_sub_X_pow_mul_inv (i : ℕ) (hi : 1 ≤ i) :
    (1 - X ^ i : PowerSeries ℚ) * (1 - X ^ i)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    simp [map_pow])

lemma coeff_G (K : ℕ) : ∀ n, coeff n (G K) = (ways K n : ℚ) := by
  induction K with
  | zero =>
    intro n
    simp only [G, Finset.prod_range_zero, ways]
    rw [coeff_one]
    split_ifs <;> simp
  | succ k ih =>
    have hG : G (k + 1) = G k * f (k + 1) := by simp [G, Finset.prod_range_succ]
    by_cases h1 : k + 1 = 1
    · intro n
      rw [hG, f, if_pos h1, mul_one, ih]
      simp [ways, h1]
    by_cases h2 : (k + 1) % 2 = 0
    · -- G (k+1) * (1 - X^(k+1)) = G k
      have hm : G (k + 1) * (1 - X ^ (k + 1)) = G k := by
        rw [hG, f, if_neg h1, if_pos h2, mul_assoc, mul_comm _ (1 - X ^ (k + 1)),
          one_sub_X_pow_mul_inv _ (by omega), mul_one]
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ihn =>
        have hc := congrArg (coeff n) hm
        rw [mul_sub, mul_one, map_sub, ih] at hc
        by_cases hn : k + 1 ≤ n
        · rw [ways_even k n h2 hn, Nat.cast_add, ← ihn (n - (k + 1)) (by omega), ← hc]
          rw [coeff_mul_X_pow', if_pos hn]
          ring
        · rw [ways_even_lt k n h2 (by omega), ← hc, coeff_mul_X_pow', if_neg hn]
          ring
    · intro n
      rw [hG, f, if_neg h1, if_neg h2, mul_add, mul_one, map_add, coeff_mul_X_pow', ih]
      simp only [ways, h1, h2, if_false]
      split_ifs <;> simp [ih]

end OMA.P_oeis_a059777

namespace OMA.P_oeis_a059777
open PowerSeries OMA.S_oeis_a059777

lemma f_sub_one (i : ℕ) (hi : 1 ≤ i) : (X : PowerSeries ℚ) ^ i ∣ f i - 1 := by
  unfold f
  split_ifs with h1 h2
  · simp
  · refine ⟨(1 - X ^ i)⁻¹, ?_⟩
    linear_combination one_sub_X_pow_mul_inv i hi
  · simp

lemma G_trunc (n : ℕ) : ∀ j, (X : PowerSeries ℚ) ^ (n + 1) ∣ G (n + j) - G n := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have h : G (n + (j + 1)) - G n = G (n + j) * (f (n + j + 1) - 1) + (G (n + j) - G n) := by
      simp only [G, ← add_assoc, Finset.prod_range_succ]
      ring
    rw [h]
    refine dvd_add (Dvd.dvd.mul_left ((pow_dvd_pow _ (by omega)).trans (f_sub_one _ (by omega))) _) ih

lemma P_one (M : ℕ) : P M 1 = 1 - y ^ tri (M + 1) := by
  induction M with
  | zero => simp [P, tri]
  | succ M ih =>
    rw [P, Finset.sum_range_succ, ← P, ih, tri_succ (M + 1), tri_succ M]
    ring

lemma P_diff (M : ℕ) : P M 0 - P M 1 =
    (1 - y) * (∑ m ∈ Finset.range M, y ^ tri (m + 1)) - y ^ tri M + y ^ tri (M + 1) := by
  induction M with
  | zero => simp [P, tri]
  | succ M ih =>
    simp only [P, Finset.sum_range_succ] at ih ⊢
    rw [tri_succ (M + 1), tri_succ M] at *
    linear_combination ih

lemma mk_eq {N : ℕ} {a b : PowerSeries ℚ} (h : (X : PowerSeries ℚ) ^ N ∣ a - b) :
    Ideal.Quotient.mk (Ideal.span {(X : PowerSeries ℚ) ^ N}) a =
      Ideal.Quotient.mk (Ideal.span {(X : PowerSeries ℚ) ^ N}) b :=
  Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr h)

lemma tri_ge (n : ℕ) : n + 1 ≤ tri (n + 2) := by
  unfold tri
  rw [Nat.le_div_iff_mul_le (by norm_num), show n + 2 - 1 = n + 1 by omega]
  nlinarith

theorem main_of_gauss
    (hG : ∀ N, (X : PowerSeries ℚ) ^ N ∣
      (1 + X) * (∑ m ∈ Finset.range N, (-X) ^ tri (m + 1)) * G N - 1) :
    ∀ n : ℕ, (a n : ℚ) = PowerSeries.coeff n ((q 0 (n + 1) - 1)⁻¹) := by
  intro n
  have hu0 : constantCoeff (q 0 (n + 1) - 1) ≠ 0 := by
    simp [q, map_pow]
  set N := n + 1
  set M := n + 2
  have hM : 1 ≤ M := by omega
  have hNM : N ≤ tri M := tri_ge n
  set π := Ideal.Quotient.mk (Ideal.span {(X : PowerSeries ℚ) ^ N})
  set s := (1 + X) * (∑ m ∈ Finset.range N, (-X : PowerSeries ℚ) ^ tri (m + 1))
  set u := q 0 N - 1
  have hu : constantCoeff u ≠ 0 := hu0
  have hA : π (q 0 N) = π (P M 0 * (P M 1)⁻¹) := mk_eq (approx M N hM hNM N le_rfl 0)
  have hB : π (P M 0 - P M 1) = π s := by
    apply mk_eq
    rw [P_diff, show M = N + 1 from rfl, Finset.sum_range_succ]
    have e1 : (X : PowerSeries ℚ) ^ N ∣ y ^ tri (N + 1) :=
      (pow_dvd_pow _ (by omega)).trans (X_dvd_y_pow _)
    have e2 : (X : PowerSeries ℚ) ^ N ∣ y ^ tri (N + 1 + 1) :=
      (pow_dvd_pow _ (by have := tri_succ (N + 1); omega)).trans (X_dvd_y_pow _)
    have : (1 - y) * (∑ m ∈ Finset.range N, y ^ tri (m + 1) + y ^ tri (N + 1)) - y ^ tri (N + 1)
        + y ^ tri (N + 1 + 1) - s = (-y) * y ^ tri (N + 1) + y ^ tri (N + 1 + 1) := by
      simp only [s]; ring
    rw [this]
    exact dvd_add (Dvd.dvd.mul_left e1 _) e2
  have hC : π (P M 1) = 1 := by
    rw [← map_one π]
    apply mk_eq
    rw [P_one]
    have : (1 : PowerSeries ℚ) - y ^ tri (M + 1) - 1 = -(y ^ tri (M + 1)) := by ring
    rw [this, dvd_neg]
    exact (pow_dvd_pow _ (by have := tri_succ M; omega)).trans (X_dvd_y_pow _)
  have hD : π s * π (G N) = 1 := by
    rw [← map_mul, ← map_one π]; exact mk_eq (hG N)
  have hE1 : π u * π u⁻¹ = 1 := by
    rw [← map_mul, PowerSeries.mul_inv_cancel _ hu, map_one]
  have hE2 : π (P M 1) * π (P M 1)⁻¹ = 1 := by
    rw [← map_mul, PowerSeries.mul_inv_cancel _ (P_ne M 0 hM), map_one]
  have hfin : π u⁻¹ = π (G N) := by
    have hu' : π u = π (q 0 N) - 1 := by simp [u]
    rw [map_mul] at hA
    rw [map_sub] at hB
    linear_combination -(π u⁻¹) * hD + π (G N) * hE1 - π (G N) * π u⁻¹ * (hu' + hA + hB + hC
      + π (P M 0) * hE2 - π (P M 0) * π (P M 1)⁻¹ * hC)
  have h1 : (X : PowerSeries ℚ) ^ N ∣ u⁻¹ - G N :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hfin)
  have h2 := G_trunc n 1
  have h3 : (X : PowerSeries ℚ) ^ (n + 1) ∣ u⁻¹ - G n := by
    have : u⁻¹ - G n = (u⁻¹ - G N) + (G (n + 1) - G n) := by ring
    rw [this]; exact dvd_add h1 h2
  have h4 := (PowerSeries.X_pow_dvd_iff.mp h3) n (by omega)
  rw [map_sub, sub_eq_zero] at h4
  rw [h4, coeff_G]
  rfl

end OMA.P_oeis_a059777

namespace OMA.P_oeis_a059777
open PowerSeries OMA.S_oeis_a059777

noncomputable def D (s : ℕ) : PowerSeries ℚ := ∏ j ∈ Finset.range s, (1 - y ^ (2 * j + 1))
noncomputable def B (s : ℕ) : PowerSeries ℚ := ∏ j ∈ Finset.range s, (1 - y ^ (2 * j + 2))
noncomputable def c (s : ℕ) : PowerSeries ℚ := D s * (B s)⁻¹
noncomputable def L (n : ℕ) : PowerSeries ℚ := ∑ s ∈ Finset.range (2 * n), y ^ tri (s + 1)
noncomputable def T (n : ℕ) : PowerSeries ℚ :=
  ∑ s ∈ Finset.range n, y ^ (s * (2 * n + 1)) * c s

lemma B_const (s : ℕ) : constantCoeff (B s) = 1 := by
  induction s with
  | zero => simp [B]
  | succ s ih =>
    rw [B, Finset.prod_range_succ, map_mul, ← B, ih]
    simp [map_pow]

lemma B_inv (s : ℕ) : B s * (B s)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp [B_const])

lemma c_succ (s : ℕ) : c (s + 1) * (1 - y ^ (2 * s + 2)) = c s * (1 - y ^ (2 * s + 1)) := by
  have h1 := B_inv (s + 1)
  have h2 := B_inv s
  have hB : B (s + 1) = B s * (1 - y ^ (2 * s + 2)) := by simp [B, Finset.prod_range_succ]
  have hD : D (s + 1) = D s * (1 - y ^ (2 * s + 1)) := by simp [D, Finset.prod_range_succ]
  simp only [c]
  rw [hD]
  rw [hB] at h1 ⊢
  linear_combination (D s * (1 - y ^ (2 * s + 1)) * (B s)⁻¹) * h1
    - (D s * (1 - y ^ (2 * s + 1)) * (B s * (1 - y ^ (2 * s + 2)))⁻¹ * (1 - y ^ (2 * s + 2))) * h2

lemma tele (n k : ℕ) :
    (1 - y ^ (2 * n + 2)) * (∑ s ∈ Finset.range k, y ^ (s * (2 * n + 1)) * y ^ (2 * s) * c s)
      - (1 - y ^ (2 * n + 1)) * (∑ s ∈ Finset.range k, y ^ (s * (2 * n + 1)) * c s)
      = y ^ (k * (2 * n + 1)) * c k * (1 - y ^ (2 * k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Finset.sum_range_succ]
    have := c_succ k
    linear_combination ih - y ^ (k * (2 * n + 1)) * y ^ (2 * n + 1) * this

lemma tri_odd (n : ℕ) : tri (2 * n + 1) = n * (2 * n + 1) := by
  unfold tri
  rw [show 2 * n + 1 - 1 = 2 * n by omega, show (2 * n + 1) * (2 * n) = 2 * (n * (2 * n + 1)) by ring]
  omega

lemma shanks (n : ℕ) : D n * L n = B n * T n := by
  induction n with
  | zero => simp [D, L, B, T]
  | succ n ih =>
    have hL : L (n + 1) = L n + y ^ (n * (2 * n + 1)) + y ^ ((n + 1) * (2 * n + 1)) := by
      simp only [L, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ]
      rw [show 2 * n + 1 + 1 = 2 * n + 2 by ring, tri_succ (2 * n + 1), tri_odd]
      congr 2
      ring
    have hT : T (n + 1) = (∑ s ∈ Finset.range n, y ^ (s * (2 * n + 1)) * y ^ (2 * s) * c s)
        + y ^ (n * (2 * n + 1)) * y ^ (2 * n) * c n := by
      simp only [T, Finset.sum_range_succ]
      congr 1
      · apply Finset.sum_congr rfl
        intro s _
        rw [← pow_add]
        ring_nf
      · rw [← pow_add]
        ring_nf
    have hB : B (n + 1) = B n * (1 - y ^ (2 * n + 2)) := by simp [B, Finset.prod_range_succ]
    have hD : D (n + 1) = D n * (1 - y ^ (2 * n + 1)) := by simp [D, Finset.prod_range_succ]
    have hBc : B n * c n = D n := by
      simp only [c]
      linear_combination D n * B_inv n
    have ht := tele n n
    rw [hL, hT, hB, hD]
    simp only [T] at ih
    linear_combination (1 - y ^ (2 * n + 1)) * ih - B n * ht
      - (y ^ (n * (2 * n + 1)) * (1 - y ^ (2 * n) + (1 - y ^ (2 * n + 2)) * y ^ (2 * n))) * hBc

end OMA.P_oeis_a059777

namespace OMA.P_oeis_a059777
open PowerSeries OMA.S_oeis_a059777

lemma y_odd (j : ℕ) : y ^ (2 * j + 1) = -(X : PowerSeries ℚ) ^ (2 * j + 1) := by
  rw [Odd.neg_pow ⟨j, rfl⟩]

lemma y_even (j : ℕ) : y ^ (2 * j + 2) = (X : PowerSeries ℚ) ^ (2 * j + 2) := by
  rw [Even.neg_pow ⟨j + 1, by ring⟩]

lemma G_B (K : ℕ) : G (2 * K + 1) * B K * (1 + X) = D (K + 1) := by
  induction K with
  | zero => simp [G, B, D, f]
  | succ K ih =>
    have hG : G (2 * (K + 1) + 1) = G (2 * K + 1) * f (2 * K + 2) * f (2 * K + 3) := by
      simp only [G, show 2 * (K + 1) + 1 = 2 * K + 1 + 1 + 1 by ring, Finset.prod_range_succ]
    have hB : B (K + 1) = B K * (1 - y ^ (2 * K + 2)) := by simp [B, Finset.prod_range_succ]
    have hD : D (K + 1 + 1) = D (K + 1) * (1 - y ^ (2 * (K + 1) + 1)) := by
      simp [D, Finset.prod_range_succ]
    have h2 : f (2 * K + 2) = (1 - X ^ (2 * K + 2))⁻¹ := by
      simp only [f]; rw [if_neg (by omega), if_pos (by omega)]
    have h3 : f (2 * K + 3) = 1 + X ^ (2 * K + 3) := by
      simp only [f]; rw [if_neg (by omega), if_neg (by omega)]
    have hi := one_sub_X_pow_mul_inv (2 * K + 2) (by omega)
    rw [hG, hB, hD, h2, h3, y_even, ← ih, show 2 * (K + 1) + 1 = 2 * (K + 1) + 1 from rfl,
      y_odd (K + 1)]
    rw [show 2 * (K + 1) + 1 = 2 * K + 3 by ring]
    linear_combination (G (2 * K + 1) * B K * (1 + X) * (1 + X ^ (2 * K + 3))) * hi

lemma T_one (N : ℕ) : (X : PowerSeries ℚ) ^ N ∣ T N - 1 := by
  rcases N with _ | N
  · simp
  · rw [T, Finset.sum_range_succ']
    have hc0 : c 0 = 1 := by simp [c, D, B]
    simp only [zero_mul, pow_zero, one_mul, hc0, add_sub_cancel_right]
    apply Finset.dvd_sum
    intro s _
    exact Dvd.dvd.mul_right ((pow_dvd_pow _ (by nlinarith)).trans (X_dvd_y_pow _)) _

lemma tri_ge' (k : ℕ) : k ≤ tri (k + 1) := by rw [tri_succ]; omega

lemma L_trunc (N : ℕ) :
    (X : PowerSeries ℚ) ^ N ∣ L N - ∑ m ∈ Finset.range N, y ^ tri (m + 1) := by
  rw [L, two_mul, Finset.sum_range_add, add_sub_cancel_left]
  apply Finset.dvd_sum
  intro s _
  exact (pow_dvd_pow _ (by have := tri_ge' (N + s); omega)).trans (X_dvd_y_pow _)

theorem gauss (N : ℕ) : (X : PowerSeries ℚ) ^ N ∣
    (1 + X) * (∑ m ∈ Finset.range N, (-X) ^ tri (m + 1)) * G N - 1 := by
  set π := Ideal.Quotient.mk (Ideal.span {(X : PowerSeries ℚ) ^ N})
  set S := ∑ m ∈ Finset.range N, y ^ tri (m + 1)
  have ht : π (T N) = π 1 := mk_eq (T_one N)
  have hl : π (L N) = π S := mk_eq (L_trunc N)
  have hsh := congrArg π (shanks N)
  have hgb := congrArg π (G_B N)
  have hD : π (D (N + 1)) = π (D N) := by
    apply mk_eq
    have : D (N + 1) - D N = -(D N * y ^ (2 * N + 1)) := by
      simp only [D, Finset.prod_range_succ]; ring
    rw [this, dvd_neg]
    exact Dvd.dvd.mul_left ((pow_dvd_pow _ (by omega)).trans (X_dvd_y_pow _)) _
  have hg : π (G (2 * N + 1)) = π (G N) := by
    apply mk_eq
    have := G_trunc N (N + 1)
    rw [show N + (N + 1) = 2 * N + 1 by ring] at this
    exact (pow_dvd_pow _ (by omega)).trans this
  have hbi := congrArg π (B_inv N)
  simp only [map_mul, map_add, map_one] at hsh hgb hbi ht
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq.mp
  simp only [map_mul, map_add, map_one]
  linear_combination -(1 + π X) * π S * π (G N) * hbi
    - π S * π (B N)⁻¹ * (1 + π X) * π (B N) * hg + π S * π (B N)⁻¹ * hgb
    + π S * π (B N)⁻¹ * hD + π (B N)⁻¹ * hsh - π (B N)⁻¹ * π (D N) * hl
    + π (B N)⁻¹ * π (B N) * ht + hbi

end OMA.P_oeis_a059777

theorem OMA.solution : type_of% @OMA.S_oeis_a059777.main :=
  OMA.P_oeis_a059777.main_of_gauss OMA.P_oeis_a059777.gauss
