import OMAStatements.S_mo_369865

open OMA.S_mo_369865 Nat Finset Real
open scoped BigOperators

private theorem weighted (A : ℝ) (a : ℕ → ℂ) (hA : 0 ≤ A)
    (ha : ∀ n : ℕ, (∑ d ∈ Icc 1 n, ‖a d‖) ≤ A * Real.sqrt n) :
    ∀ n : ℕ, 1 ≤ n →
      (∑ d ∈ Icc 1 n, ‖a d‖ * (d : ℝ) ^ (-3/4 : ℝ)) ≤
        A * (1 + ∑' d : ℕ, (d : ℝ) ^ (-5/4 : ℝ)) := by
  intro n hn
  let g : ℕ → ℝ := fun d => if d = 0 then 0 else ‖a d‖
  let f : ℕ → ℝ := fun d => (d : ℝ) ^ (-3/4 : ℝ)
  have hg : ∀ k : ℕ, 1 ≤ k →
      (∑ d ∈ range (k+1), g d) = ∑ d ∈ Icc 1 k, ‖a d‖ := by
    intro k hk
    rw [← Ico_zero_eq_range, sum_eq_sum_Ico_succ_bot (by omega : 0 < k+1)]
    simp only [g, if_pos rfl, zero_add]
    rw [Ico_add_one_right_eq_Icc]
    apply sum_congr rfl
    intro d hd
    have : d ≠ 0 := by have := Finset.mem_Icc.mp hd; omega
    simp [this]
  have hgpos : ∀ k, 0 ≤ ∑ d ∈ range k, g d := by
    intro k
    apply sum_nonneg
    intro d hd
    dsimp [g]
    split <;> positivity
  have hsum : Summable (fun d : ℕ => (d : ℝ) ^ (-5/4 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hdiff (d : ℕ) (hd : 1 ≤ d) :
      f d - f (d+1) ≤ (d : ℝ) ^ (-7/4 : ℝ) ∧ 0 ≤ f d - f (d+1) := by
    have hd' : (0 : ℝ) < d := by positivity
    have ht : (1 : ℝ) ≤ ((d : ℝ)+1)/d := by
      rw [le_div_iff₀ hd']; linarith
    have h := rpow_le_rpow_of_exponent_le ht (by norm_num : (-1 : ℝ) ≤ -3/4)
    rw [div_rpow (by positivity) hd'.le (-1), div_rpow (by positivity) hd'.le (-3/4), rpow_neg_one, rpow_neg_one, inv_div_inv] at h
    push_cast
    constructor
    · have hp : 0 < (d : ℝ) ^ (-3/4 : ℝ) := rpow_pos_of_pos hd' _
      have hq : 0 < (d : ℝ) + 1 := by positivity
      have hh' : (d : ℝ) * (d : ℝ) ^ (-3/4 : ℝ) ≤
          ((d : ℝ)+1) * ((d : ℝ)+1) ^ (-3/4 : ℝ) := by
        simpa [mul_comm] using (div_le_div_iff₀ hq hp).mp h
      have he : (d : ℝ) ^ (-7/4 : ℝ) = (d : ℝ) ^ (-3/4 : ℝ) / d := by
        rw [← rpow_sub_one hd'.ne']; norm_num
      rw [he]
      dsimp [f]
      push_cast
      apply (le_div_iff₀ hd').mpr
      nlinarith [rpow_le_rpow_of_nonpos hd' (by linarith : (d : ℝ) ≤ (d : ℝ)+1) (by norm_num : (-3/4 : ℝ) ≤ 0)]
    · dsimp [f]
      push_cast
      exact sub_nonneg.mpr (rpow_le_rpow_of_nonpos hd' (by linarith) (by norm_num))
  have hprod (d : ℕ) (hd : 1 ≤ d) :
      (f d - f (d+1)) * (∑ i ∈ range (d+1), g i) ≤ A * (d : ℝ) ^ (-5/4 : ℝ) := by
    calc
      _ ≤ (d : ℝ) ^ (-7/4 : ℝ) * (A * Real.sqrt d) :=
        mul_le_mul (hdiff d hd).1 (by rw [hg d hd]; exact ha d)
          (hgpos _) (by positivity)
      _ = _ := by
        rw [sqrt_eq_rpow, mul_left_comm, ← rpow_add (by positivity : (0 : ℝ) < d)]
        norm_num
  have hlast : f n * (∑ i ∈ range (n+1), g i) ≤ A := by
    calc
      _ ≤ f n * (A * Real.sqrt n) := mul_le_mul_of_nonneg_left (by rw [hg n hn]; exact ha n) (by dsimp [f]; positivity)
      _ = A * (n : ℝ) ^ (-1/4 : ℝ) := by
        dsimp [f]
        rw [sqrt_eq_rpow, mul_left_comm, ← rpow_add (by positivity : (0 : ℝ) < n)]
        norm_num
      _ ≤ A := by
        simpa using mul_le_mul_of_nonneg_left (rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by norm_num : (-1/4 : ℝ) ≤ 0)) hA
  have hparts := sum_Ico_by_parts f g (by omega : 1 < n+1)
  have hg0 : g 0 = 0 := by simp [g]
  simp only [smul_eq_mul, add_sub_cancel, range_one, sum_singleton, hg0, mul_zero, sub_zero] at hparts
  have heq : (∑ d ∈ Icc 1 n, ‖a d‖ * f d) = ∑ d ∈ Ico 1 (n+1), f d * g d := by
    rw [Ico_add_one_right_eq_Icc]
    apply sum_congr rfl
    intro d hd
    have : d ≠ 0 := by have := Finset.mem_Icc.mp hd; omega
    simp [g, this, mul_comm]
  change (∑ d ∈ Icc 1 n, ‖a d‖ * f d) ≤ _
  rw [heq, hparts]
  have hs : (∑ d ∈ Ico 1 n, (f d - f (d+1)) * (∑ i ∈ range (d+1), g i)) ≤ A * ∑' d : ℕ, (d : ℝ) ^ (-5/4 : ℝ) := by
    calc
      _ ≤ ∑ d ∈ Ico 1 n, A * (d : ℝ) ^ (-5/4 : ℝ) :=
        sum_le_sum fun d hd => hprod d (Finset.mem_Ico.mp hd).1
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ (fun _ _ => by positivity)) hA
  have hneg (d : ℕ) : (f (d+1) - f d) * (∑ i ∈ range (d+1), g i) = -( (f d - f (d+1)) * (∑ i ∈ range (d+1), g i)) := by ring
  simp_rw [hneg, sum_neg_distrib, sub_neg_eq_add]
  simp only [Nat.add_sub_cancel] at *
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_369865.main := by
  intro c hc
  let e : ℝ := 1 / (4*c)
  have he : 0 < e := by dsimp [e]; positivity
  have hl : 0 < Real.log 2 := log_pos (by norm_num)
  let C : ℝ := 1 + 1 / (e * Real.log 2)
  have hC : 0 < C := by dsimp [C]; positivity
  let T : ℝ := 1 + ∑' d : ℕ, (d : ℝ) ^ (-5/4 : ℝ)
  have hT : 0 < T := by
    dsimp [T]
    have : 0 ≤ ∑' d : ℕ, (d : ℝ) ^ (-5/4 : ℝ) := tsum_nonneg (fun _ => by positivity)
    linarith
  refine ⟨C ^ c * T, by positivity, ?_⟩
  intro A B a F hA hB ha hF x hx
  have hx' : 0 < x := by linarith
  have hL : 0 < Real.log (2*x) := log_pos (by linarith)
  have hscale : 0 ≤ scale c x := by unfold scale; exact div_nonneg hx'.le (rpow_nonneg hL.le _)
  have hp (d : ℕ) (hd : d ∈ Icc 1 ⌊x⌋₊) :
      scale c (x/d) ≤ C ^ c * scale c x * (d : ℝ) ^ (-3/4 : ℝ) := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (Finset.mem_Icc.mp hd).1
    have hd0 : (0 : ℝ) < d := by linarith
    have hdx : (d : ℝ) ≤ x := (Nat.cast_le.mpr (Finset.mem_Icc.mp hd).2).trans (floor_le hx'.le)
    have ht : 1 ≤ x / (d : ℝ) := (le_div_iff₀ hd0).mpr (by simpa using hdx)
    have hlt : Real.log 2 ≤ Real.log (2*(x/d)) := log_le_log (by norm_num) (by linarith)
    have hlt0 : 0 < Real.log (2*(x/d)) := hl.trans_le hlt
    have hde : 1 ≤ (d : ℝ) ^ e := one_le_rpow hd1 he.le
    have hlog : Real.log (2*x) = Real.log (2*(x/d)) + Real.log d := by
      rw [← log_mul (by positivity) hd0.ne']
      congr 1
      field_simp
    have hld := log_le_rpow_div hd0.le he
    have hcL : 1/e ≤ (1/(e*Real.log 2)) * Real.log (2*(x/d)) := by
      calc
        1/e = (1/(e*Real.log 2)) * Real.log 2 := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hlt (by positivity)
    have hineq : Real.log (2*x) ≤ C * (d : ℝ)^e * Real.log (2*(x/d)) := by
      rw [hlog]
      dsimp [C]
      rw [div_eq_mul_inv] at hld
      have h1 := mul_le_mul_of_nonneg_left hcL (rpow_nonneg hd0.le e)
      rw [div_eq_mul_inv] at h1
      have h2 := mul_le_mul_of_nonneg_right hde hlt0.le
      nlinarith
    have hpow := rpow_le_rpow hL.le hineq (by linarith : 0 ≤ c)
    rw [mul_rpow (by positivity) hlt0.le, mul_rpow hC.le (by positivity), ← rpow_mul hd0.le] at hpow
    have hec : e*c = 1/4 := by dsimp [e]; field_simp; <;> ring
    rw [hec] at hpow
    have heq : (d : ℝ) * (d : ℝ)^(-3/4 : ℝ) = (d : ℝ)^(1/4 : ℝ) := by
      nth_rw 1 [← rpow_one (d : ℝ)]
      rw [← rpow_add hd0]
      norm_num
    change (x/d) / Real.log (2*(x/d))^c ≤ C^c * (x / Real.log (2*x)^c) * (d : ℝ)^(-3/4 : ℝ)
    have h1 : 0 < Real.log (2*x) ^ c := rpow_pos_of_pos hL _
    have h2 : 0 < Real.log (2*(x/d)) ^ c := rpow_pos_of_pos hlt0 _
    apply (div_le_iff₀ h2).mpr
    apply (div_le_iff₀ hd0).mpr
    calc
      x = Real.log (2*x)^c * (x / Real.log (2*x)^c) := by rw [mul_comm, div_mul_cancel₀ _ h1.ne']
      _ ≤ (C^c * (d : ℝ)^(1/4 : ℝ) * Real.log (2*(x/d))^c) * (x / Real.log (2*x)^c) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = _ := by rw [← heq]; ring
  unfold S_mo_369865.convolution
  calc
    _ ≤ ∑ d ∈ Icc 1 ⌊x⌋₊, ‖a d * F (x/d)‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ Icc 1 ⌊x⌋₊, (B*C^c*scale c x) * (‖a d‖ * (d : ℝ)^(-3/4 : ℝ)) := by
      apply sum_le_sum
      intro d hd
      have hd0 : (0 : ℝ) < d := by exact_mod_cast (Finset.mem_Icc.mp hd).1
      have hdx : (d : ℝ) ≤ x := (Nat.cast_le.mpr (Finset.mem_Icc.mp hd).2).trans (floor_le hx'.le)
      rw [norm_mul]
      calc
        _ ≤ ‖a d‖ * (B * scale c (x/d)) := mul_le_mul_of_nonneg_left (hF _ ((le_div_iff₀ hd0).mpr (by simpa using hdx))) (norm_nonneg _)
        _ ≤ ‖a d‖ * (B * (C^c * scale c x * (d : ℝ)^(-3/4 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hp d hd) hB) (norm_nonneg _)
        _ = _ := by ring
    _ ≤ (B*C^c*scale c x) * (A*T) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (weighted A a hA ha _ ((one_le_floor_iff x).mpr (by linarith))) (mul_nonneg (mul_nonneg hB (rpow_nonneg hC.le _)) hscale)
    _ = _ := by ring
