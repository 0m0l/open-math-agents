import OMAReductions.R_Erdos940_erdos_940_variants_three_cubes_R2

-- Proof of step H1 of reductions/Erdos940.erdos_940.variants.three_cubes.R2.lean
-- (reduction by @bigdegenenergy). Our own counting argument: below m^3 every base
-- is less than m, so at most 2 m^2 numbers below m^3 have either form; with
-- k^3 <= n < (k+1)^3 the count below n is at most 8 k^2 <= (8/k) n.

namespace OMA.P_Erdos940_three_cubes_R2_H1

open Filter Topology

def S : Set ℕ := {n : ℕ | ∃ a b : ℕ, n = a ^ 3 + b ^ 3 ∨ n = a ^ 3 + a ^ 3 + b ^ 3}

theorem base_lt {x n m a : ℕ} (hx : a ^ 3 ≤ x) (hxn : x < n) (h : n ≤ m ^ 3) : a < m := by
  by_contra hc
  push_neg at hc
  have : m ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left hc 3
  omega

theorem count_le (n m : ℕ) (h : n ≤ m ^ 3) : (S ∩ Set.Iio n).ncard ≤ 2 * m ^ 2 := by
  classical
  let P : Finset (ℕ × ℕ) := Finset.range m ×ˢ Finset.range m
  let F : Finset ℕ := (P.image (fun p => p.1 ^ 3 + p.2 ^ 3)) ∪
    (P.image (fun p => p.1 ^ 3 + p.1 ^ 3 + p.2 ^ 3))
  have hsub : S ∩ Set.Iio n ⊆ (F : Set ℕ) := by
    rintro x ⟨⟨a, b, hx | hx⟩, hxn⟩
    · simp only [Set.mem_Iio] at hxn
      have ha : a < m := base_lt (x := x) (by omega) hxn h
      have hb : b < m := base_lt (x := x) (by omega) hxn h
      simp only [F, P, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
        Finset.mem_coe, Finset.mem_product, Finset.mem_range, Prod.exists]
      exact Or.inl ⟨a, b, ⟨ha, hb⟩, hx.symm⟩
    · simp only [Set.mem_Iio] at hxn
      have ha : a < m := base_lt (x := x) (by omega) hxn h
      have hb : b < m := base_lt (x := x) (by omega) hxn h
      simp only [F, P, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
        Finset.mem_coe, Finset.mem_product, Finset.mem_range, Prod.exists]
      exact Or.inr ⟨a, b, ⟨ha, hb⟩, hx.symm⟩
  have hP : P.card = m * m := by simp [P]
  calc (S ∩ Set.Iio n).ncard ≤ (F : Set ℕ).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet F)
    _ = F.card := Set.ncard_coe_finset F
    _ ≤ P.card + P.card :=
      (Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le Finset.card_image_le)
    _ = 2 * m ^ 2 := by rw [hP]; ring

theorem dens : S.HasDensity 0 := by
  simp only [Set.HasDensity, Set.partialDensity, Set.inter_univ, Set.univ_inter,
    Set.ncard_Iio_nat]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (8 / ε)
  refine ⟨(K + 1) ^ 3, fun n hn => ?_⟩
  have hex : ∃ j : ℕ, n < (j + 1) ^ 3 := ⟨n, by have := Nat.le_self_pow (n := 3) (by norm_num) (n + 1); omega⟩
  classical
  let k := Nat.find hex
  have hk : n < (k + 1) ^ 3 := Nat.find_spec hex
  have hkK : K + 1 ≤ k := by
    by_contra hc
    push_neg at hc
    have : (k + 1) ^ 3 ≤ (K + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have hk3 : k ^ 3 ≤ n := by
    have hmin := Nat.find_min hex (show k - 1 < k by omega)
    push_neg at hmin
    have : k - 1 + 1 = k := by omega
    rw [this] at hmin
    exact hmin
  have hc := count_le n (k + 1) hk.le
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hKk : (K : ℝ) + 1 ≤ k := by exact_mod_cast hkK
  have hn3 : (k : ℝ) ^ 3 ≤ n := by exact_mod_cast hk3
  have hcR : ((S ∩ Set.Iio n).ncard : ℝ) ≤ 2 * ((k : ℝ) + 1) ^ 2 := by exact_mod_cast hc
  have hKe : 8 < ((K : ℝ) + 1) * ε := by
    have h1 : 8 / ε * ε = 8 := div_mul_cancel₀ 8 hε.ne'
    nlinarith
  have hnpos : (0 : ℝ) < n := by
    have : (0 : ℝ) < (k : ℝ) ^ 3 := by positivity
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hnpos]
  have e1 : 2 * ((k : ℝ) + 1) ^ 2 ≤ 8 * (k : ℝ) ^ 2 := by nlinarith
  have e2 : 8 * (k : ℝ) ^ 2 < ((K : ℝ) + 1) * ε * (k : ℝ) ^ 2 := by
    have : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
    nlinarith
  have e3 : ((K : ℝ) + 1) * ε * (k : ℝ) ^ 2 ≤ ε * (k : ℝ) ^ 3 := by
    have : (0 : ℝ) ≤ ε * (k : ℝ) ^ 2 := by positivity
    nlinarith
  have e4 : ε * (k : ℝ) ^ 3 ≤ ε * n := by
    exact mul_le_mul_of_nonneg_left hn3 hε.le
  linarith

end OMA.P_Erdos940_three_cubes_R2_H1

theorem OMA.solution : OMA.R_Erdos940_erdos_940_variants_three_cubes_R2.H1 :=
  OMA.P_Erdos940_three_cubes_R2_H1.dens
