import OMAStatements.S_mo_346628

-- Problem: mo-346628 (statement written in this run, statements/mo-346628.lean)
-- Credit: @julianibarz

open Finset OMA.S_mo_346628
open scoped BigOperators

section

private theorem load_moment (m N : ℕ) (b : Fin m) :
    (∑ a : Fin N → Fin m, (1 / 2 : ℝ) ^ load a b) = ((m : ℝ) - 1 / 2) ^ N := by
  classical
  let w : Fin m → ℝ := fun x => if x = b then 1 / 2 else 1
  have hw (a : Fin N → Fin m) : (∏ i : Fin N, w (a i)) = (1 / 2 : ℝ) ^ load a b := by
    simp [w, load, Finset.prod_ite]
  have hw' (x : Fin m) : w x = 1 - (if x = b then (1 / 2 : ℝ) else 0) := by
    by_cases h : x = b <;> norm_num [w, h]
  have hsum : (∑ x : Fin m, w x) = (m : ℝ) - 1 / 2 := by
    rw [show (∑ x : Fin m, w x) = ∑ x : Fin m, (1 - (if x = b then (1 / 2 : ℝ) else 0)) from
      sum_congr rfl fun x _ => hw' x]
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, Fintype.sum_ite_eq']
  simp_rw [← hw, ← Fintype.sum_pow w N, hsum]

private theorem failed_outcome_weight {m k r N : ℕ} (hk : k ≤ m)
    (a : Fin N → Fin m) (ha : ¬ k ≤ occupied r a) :
    (↑(m - k + 1) : ℝ) ≤ (2 : ℝ) ^ (r - 1) * ∑ b : Fin m, (1 / 2 : ℝ) ^ load a b := by
  classical
  let B : Finset (Fin m) := univ.filter fun b => ¬ r ≤ load a b
  have hpartition : occupied r a + B.card = m := by
    simpa [occupied, B] using
      (card_filter_add_card_filter_not (s := univ) (fun b : Fin m => r ≤ load a b))
  have hcard : m - k + 1 ≤ B.card := by omega
  have hpoint (b : Fin m) (hb : b ∈ B) :
      (1 : ℝ) ≤ (2 : ℝ) ^ (r - 1) * (1 / 2 : ℝ) ^ load a b := by
    have hlt : ¬ r ≤ load a b := (mem_filter.mp hb).2
    have hle : load a b ≤ r - 1 := by omega
    calc
      1 = (2 : ℝ) ^ (r - 1) * (1 / 2 : ℝ) ^ (r - 1) := by
        rw [← mul_pow]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hle) (by positivity)
  calc
    _ ≤ (B.card : ℝ) := by exact_mod_cast hcard
    _ = ∑ _b ∈ B, (1 : ℝ) := by simp
    _ ≤ ∑ b ∈ B, ((2 : ℝ) ^ (r - 1) * (1 / 2 : ℝ) ^ load a b) :=
      sum_le_sum hpoint
    _ ≤ ∑ b : Fin m, ((2 : ℝ) ^ (r - 1) * (1 / 2 : ℝ) ^ load a b) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
    _ = _ := (mul_sum ..).symm

private theorem occupancy_exp_bound {m N : ℕ} {d c δ : ℝ} (hm : 0 < m)
    (hd : 0 < d) (hc : 0 < c) (hδ : 0 < δ)
    (hN : 2 * (m : ℝ) * Real.log (((m : ℝ) * c) / (d * δ)) ≤ N) :
    (m : ℝ) * c * ((m : ℝ) - 1 / 2) ^ N ≤ d * δ * (m : ℝ) ^ N := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm2 : 0 < (2 : ℝ) * m := by positivity
  let x : ℝ := (m : ℝ) * c / (d * δ)
  let q : ℝ := 1 - 1 / (2 * (m : ℝ))
  have hx : 0 < x := by dsimp [x]; positivity
  have hq : 0 ≤ q := by
    dsimp [q]
    apply sub_nonneg.mpr
    rw [div_le_iff₀ hm2]
    linarith
  have hq_exp : q ≤ Real.exp (-(1 / (2 * (m : ℝ)))) := by
    simpa [q, sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(1 / (2 * (m : ℝ))))
  have hexponent : Real.log x ≤ (N : ℝ) / (2 * (m : ℝ)) := by
    apply (le_div_iff₀ hm2).2
    change 2 * (m : ℝ) * Real.log x ≤ (N : ℝ) at hN
    simpa only [mul_comm (Real.log x)] using hN
  have hpow : q ^ N ≤ Real.exp (-Real.log x) := by
    calc
      q ^ N ≤ Real.exp (-(1 / (2 * (m : ℝ)))) ^ N := pow_le_pow_left₀ hq hq_exp _
      _ = Real.exp (-((N : ℝ) / (2 * (m : ℝ)))) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      _ ≤ _ := Real.exp_le_exp.mpr (neg_le_neg hexponent)
  have hbase : (m : ℝ) - 1 / 2 = (m : ℝ) * q := by
    dsimp [q]
    field_simp
  calc
    _ = ((m : ℝ) * c * (m : ℝ) ^ N) * q ^ N := by rw [hbase, mul_pow]; ring
    _ ≤ ((m : ℝ) * c * (m : ℝ) ^ N) * Real.exp (-Real.log x) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by
      rw [Real.exp_neg, Real.exp_log hx]
      dsimp [x]
      field_simp

end

theorem OMA.solution : type_of% @OMA.S_mo_346628.main := by
  classical
  intro m k r δ hm hk hδ _ N hN
  let S : Finset (Fin N → Fin m) := univ.filter fun a => k ≤ occupied r a
  let F : Finset (Fin N → Fin m) := univ.filter fun a => ¬ k ≤ occupied r a
  let d : ℝ := ↑(m - k + 1)
  let c : ℝ := 2 ^ (r - 1)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hd : 0 < d := by dsimp [d]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hcard : S.card + F.card = m ^ N := by
    simpa [S, F, Fintype.card_fun] using
      (card_filter_add_card_filter_not (s := univ) (fun a : Fin N → Fin m => k ≤ occupied r a))
  have hpartition : (S.card : ℝ) + (F.card : ℝ) = (m : ℝ) ^ N := by
    exact_mod_cast hcard
  have hsum : d * (F.card : ℝ) ≤ (m : ℝ) * c * ((m : ℝ) - 1 / 2) ^ N := by
    calc
      _ = ∑ _a ∈ F, d := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ a ∈ F, c * ∑ b : Fin m, (1 / 2 : ℝ) ^ load a b := by
        apply sum_le_sum
        intro a ha
        exact failed_outcome_weight hk a (mem_filter.mp ha).2
      _ ≤ ∑ a : Fin N → Fin m, c * ∑ b : Fin m, (1 / 2 : ℝ) ^ load a b := by
        apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
        intro a _ _
        positivity
      _ = _ := by
        rw [← mul_sum, sum_comm]
        simp_rw [load_moment]
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have hlog : 2 * (m : ℝ) * Real.log ((m : ℝ) * c / (d * δ)) ≤ (N : ℝ) := by
    have hN' : (sufficientThrows m k r δ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact (Nat.le_ceil _).trans hN'
  have hfail : (F.card : ℝ) ≤ δ * (m : ℝ) ^ N := by
    apply (mul_le_mul_iff_right₀ hd).mp
    rw [← mul_assoc]
    exact hsum.trans (occupancy_exp_bound hm hd hc hδ hlog)
  change 1 - δ ≤ (S.card : ℝ) / (m : ℝ) ^ N
  apply (le_div_iff₀ (pow_pos hm' N)).2
  rw [sub_mul, one_mul]
  linarith
