import OMAReductions.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-! The lower side of the hexagon limit from Moore-density seeds and the doubling decoration. -/

namespace OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

open Filter SimpleGraph
open scoped Classical Topology

/-- Moore-density seeds without triangles, quadrilaterals and hexagons at every large order. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∃ H : SimpleGraph (Fin N),
    H.CliqueFree 3 ∧ (cycleGraph 4).Free H ∧ (cycleGraph 6).Free H ∧
    (1/2 - ε) * (N : ℝ) ^ (4/3 : ℝ) ≤ (H.edgeFinset.card : ℝ)

/-- Doubling m vertices of a seed on N vertices keeps it hexagon-free and almost doubles its edges. -/
def H2 : Prop :=
  ∀ (N : ℕ) (H : SimpleGraph (Fin N)), H.CliqueFree 3 → (cycleGraph 4).Free H →
    (cycleGraph 6).Free H → ∀ m : ℕ, m ≤ N →
    (H.edgeFinset.card : ℝ) * (2 - (((N : ℝ) - m) / N) ^ 2) ≤
      (extremalNumber (N + m) (cycleGraph 6) : ℝ)

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro hS hD
  show ∀ a : ℝ, a < 3 * (Real.sqrt 5 - 2) / (Real.sqrt 5 - 1) ^ (4/3 : ℝ) → ∀ᶠ k : ℕ in atTop,
    a < (extremalNumber (2*k^3) (cycleGraph 6) : ℝ) / ((2*k^3 : ℕ) : ℝ) ^ (4/3 : ℝ)
  intro a ha
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have ht := Real.sqrt_nonneg 5
  generalize Real.sqrt 5 = s at *
  have s1 : (22/10 : ℝ) < s := by nlinarith
  have s2 : s < (23/10 : ℝ) := by nlinarith
  have R1 : (1 : ℝ) ≤ (s - 1) ^ (4/3 : ℝ) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  generalize hR : (s - 1) ^ (4/3 : ℝ) = R at *
  have Rpos : 0 < R := by linarith
  have gpos : 0 < 3 * (s - 2) / R - a := by linarith
  generalize hg : 3 * (s - 2) / R - a = g at *
  have epos : 0 < min (g/12) (1/4) := lt_min (by linarith) (by norm_num)
  have ele1 : min (g/12) (1/4) ≤ g/12 := min_le_left _ _
  have ele2 : min (g/12) (1/4) ≤ 1/4 := min_le_right _ _
  have hSε := hS _ epos
  generalize min (g/12) (1/4) = ε at *
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hSε
  filter_upwards [eventually_ge_atTop (max (max N0 2) (⌈12/g⌉₊ + 1))] with k hk
  have k1 : N0 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have k2 : 2 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have k3 : ⌈12/g⌉₊ + 1 ≤ k := le_trans (le_max_right _ _) hk
  have kc : k ≤ k^3 := Nat.le_self_pow (by norm_num) k
  have k8 : 8 ≤ k^3 := by
    calc 8 = 2^3 := by norm_num
      _ ≤ k^3 := Nat.pow_le_pow_left k2 3
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 2*k^3 := ⟨_, rfl⟩
  rw [← hn]
  have n16 : 16 ≤ n := by omega
  have nk : 2 * k ≤ n := by omega
  have nr16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n16
  have kR : ((k:ℕ) : ℝ) * 2 ≤ (n : ℝ) := by exact_mod_cast (by omega : k * 2 ≤ n)
  have ng : 12 / g < (n : ℝ) := by
    have h1 : 12 / g ≤ (⌈12/g⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈12/g⌉₊ : ℝ)) + 1 ≤ (k : ℝ) := by exact_mod_cast k3
    have h3 : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg _
    linarith
  have N0R : (N0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast k1
  generalize hx : (n : ℝ) = x at *
  have xpos : 0 < x := by linarith
  -- the seed order
  have rpos : 0 < s - 1 := by linarith
  have hc1 : x / (s - 1) ≤ (⌈x / (s - 1)⌉₊ : ℝ) := Nat.le_ceil _
  have hc2 : (⌈x / (s - 1)⌉₊ : ℝ) < x / (s - 1) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg xpos.le rpos.le)
  generalize hNdef : ⌈x / (s - 1)⌉₊ = N at *
  have q1 : x ≤ (s - 1) * N := by
    have := (div_le_iff₀ rpos).1 hc1
    linarith
  have q2 : (s - 1) * N < x + (s - 1) := by
    have := mul_lt_mul_of_pos_left hc2 rpos
    rw [mul_add, mul_div_cancel₀ _ rpos.ne', mul_one] at this
    exact this
  have NR_lt : (N : ℝ) < x := by
    by_contra hcon
    have hcon' : x ≤ (N : ℝ) := not_lt.mp hcon
    have p1 := mul_le_mul_of_nonneg_left hcon' rpos.le
    have p2 : (2/10 : ℝ) * x ≤ (s - 2) * x := mul_le_mul_of_nonneg_right (by linarith) xpos.le
    have p3 : (s - 1) * x = (s - 2) * x + x := by ring
    linarith
  have NR_ge : x ≤ 2 * (N : ℝ) := by
    have p1 : (s - 1) * (N : ℝ) ≤ 2 * (N : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    linarith
  have Nn : N ≤ n := by
    have : (N : ℝ) < (n : ℝ) := by rw [hx]; exact NR_lt
    exact_mod_cast this.le
  have NN0 : N0 ≤ N := by
    have : (N0 : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨H, h3, h4, h6, he⟩ := hN0 N NN0
  have mN : n - N ≤ N := by
    have : (n : ℝ) ≤ 2 * (N : ℝ) := by rw [hx]; exact NR_ge
    have : n ≤ 2 * N := by exact_mod_cast this
    omega
  have dec := hD N H h3 h4 h6 (n - N) mN
  have eqn : N + (n - N) = n := by omega
  rw [eqn, Nat.cast_sub Nn, hx] at dec
  generalize (H.edgeFinset.card : ℝ) = e at *
  generalize (extremalNumber n (cycleGraph 6) : ℝ) = X at *
  have Npos : (0 : ℝ) < N := by linarith
  generalize hy : (N : ℝ) = y at *
  -- w = (y - (x - y)) / y
  have wdef : (y - (x - y)) / y = 2 - x / y := by
    field_simp
    ring
  rw [wdef] at dec
  have t_le : x / y ≤ s - 1 := by
    rw [div_le_iff₀ Npos]
    linarith
  have t_ge : s - 1 - 4 / x ≤ x / y := by
    rw [le_div_iff₀ Npos]
    have h4x : 4 / x ≤ 1 / 4 := by
      rw [div_le_iff₀ xpos]
      linarith
    have h4x0 : 0 < 4 / x := by positivity
    have e1 : (4 / x) * x = 4 := div_mul_cancel₀ _ xpos.ne'
    have e2 : (s - 1 - 4 / x) * y = (s - 1) * y - (4 / x) * y := by ring
    have e3 : (4 / x) * x ≤ (4 / x) * (2 * y) := by
      apply mul_le_mul_of_nonneg_left NR_ge h4x0.le
    have e4 : (4 / x) * (2 * y) = 2 * ((4 / x) * y) := by ring
    linarith
  have d4 : 4 / x ≤ 1 / 4 := by
    rw [div_le_iff₀ xpos]
    linarith
  have d0 : 0 < 4 / x := by positivity
  generalize hδ : 4 / x = δ at *
  generalize ht' : x / y = t at *
  have wsq : (2 - t) ^ 2 ≤ (3 - s) ^ 2 + 3 * δ := by
    have a1 : 0 ≤ 2 - t := by linarith
    have a2 : 2 - t ≤ 3 - s + δ := by linarith
    have a3 : (2 - t) ^ 2 ≤ (3 - s + δ) ^ 2 := by
      apply pow_le_pow_left₀ a1 a2
    have a4 : δ * (2 * (3 - s) + δ) ≤ δ * 3 := mul_le_mul_of_nonneg_left (by linarith) d0.le
    have a5 : (3 - s + δ) ^ 2 = (3 - s) ^ 2 + δ * (2 * (3 - s) + δ) := by ring
    linarith
  have Qdef : 6 * (s - 2) - 3 * δ ≤ 2 - (2 - t) ^ 2 := by
    have e9 : (3 - s) ^ 2 = 9 - 6 * s + s ^ 2 := by ring
    linarith
  have Qpos : 0 < 6 * (s - 2) - 3 * δ := by linarith
  have half : 0 < 1/2 - ε := by linarith
  have ypow : (x / (s - 1)) ^ (4/3 : ℝ) ≤ y ^ (4/3 : ℝ) := by
    apply Real.rpow_le_rpow (div_nonneg xpos.le rpos.le) _ (by norm_num)
    rw [div_le_iff₀ rpos]
    linarith
  rw [Real.div_rpow xpos.le rpos.le, hR] at ypow
  have Ppos : 0 < x ^ (4/3 : ℝ) := Real.rpow_pos_of_pos xpos _
  generalize x ^ (4/3 : ℝ) = P at *
  generalize y ^ (4/3 : ℝ) = Y at *
  have epos' : 0 ≤ e := le_trans (mul_nonneg half.le (le_trans (div_nonneg Ppos.le Rpos.le) ypow)) he
  have b1 : (1/2 - ε) * (P / R) * (6 * (s - 2) - 3 * δ) ≤ X := by
    calc (1/2 - ε) * (P / R) * (6 * (s - 2) - 3 * δ)
        ≤ (1/2 - ε) * Y * (6 * (s - 2) - 3 * δ) := by
          apply mul_le_mul_of_nonneg_right _ Qpos.le
          exact mul_le_mul_of_nonneg_left ypow half.le
      _ ≤ e * (6 * (s - 2) - 3 * δ) := mul_le_mul_of_nonneg_right he Qpos.le
      _ ≤ e * (2 - (2 - t) ^ 2) := mul_le_mul_of_nonneg_left Qdef epos'
      _ ≤ X := dec
  rw [lt_div_iff₀ Ppos]
  have b2 : a * R < (1/2 - ε) * (6 * (s - 2) - 3 * δ) := by
    have gR : g ≤ g * R := le_mul_of_one_le_right gpos.le R1
    have aR : a * R = 3 * (s - 2) - g * R := by
      rw [← hg]
      field_simp
      ring
    have dg : 3 * δ < g := by
      rw [← hδ]
      have : 12 / g < x := ng
      rw [div_lt_iff₀ gpos] at this
      have e1 : (4 / x) * x = 4 := div_mul_cancel₀ _ xpos.ne'
      by_contra hcon
      have hcon' : g ≤ 3 * (4 / x) := not_lt.mp hcon
      have p1 := mul_le_mul_of_nonneg_right hcon' xpos.le
      have p2 : 3 * (4 / x) * x = 3 * ((4 / x) * x) := by ring
      have p3 : x * g = g * x := mul_comm _ _
      linarith
    have m1 : 0 ≤ ε * δ := by positivity
    have m2 : ε * (s - 2) ≤ ε * (3/10) := mul_le_mul_of_nonneg_left (by linarith) epos.le
    have ex : (1/2 - ε) * (6 * (s - 2) - 3 * δ)
        = 3 * (s - 2) - (3/2) * δ - 6 * (ε * (s - 2)) + 3 * (ε * δ) := by ring
    rw [aR, ex]
    linarith
  have b3 : a * P = (a * R) * (P / R) := by
    field_simp
  rw [b3]
  have PR : 0 < P / R := div_pos Ppos Rpos
  calc a * R * (P / R) < (1/2 - ε) * (6 * (s - 2) - 3 * δ) * (P / R) :=
        mul_lt_mul_of_pos_right b2 PR
    _ = (1/2 - ε) * (P / R) * (6 * (s - 2) - 3 * δ) := by ring
    _ ≤ X := b1

end OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
