import OMAStatements.S_arxiv_2508_17672
import Mathlib

open OMA.S_arxiv_2508_17672 Cardinal

theorem OMA.solution : type_of% @OMA.S_arxiv_2508_17672.main := by
  have h1_le_cont : aleph 1 ≤ (2 : Cardinal.{0}) ^ aleph0 := by
    have hlt : aleph0 < (2 : Cardinal.{0}) ^ aleph0 := cantor aleph0
    rw [show aleph 1 = Order.succ aleph0 from by rw [← Cardinal.succ_aleph0]]
    exact Order.succ_le_of_lt hlt
  have hcont_inf : aleph0 ≤ (2 : Cardinal.{0}) ^ aleph0 := (cantor aleph0).le
  refine ⟨?_, ?_⟩
  · intro κ hκ
    have h2_le : (2 : Cardinal.{0}) ^ aleph0 ≤ κ ^ aleph0 := power_le_power_right hκ
    have h1_le : aleph 1 ≤ κ ^ aleph0 := h1_le_cont.trans h2_le
    have hinf : aleph0 ≤ κ ^ aleph0 := hcont_inf.trans h2_le
    have hmul : aleph 1 * κ ^ aleph0 = κ ^ aleph0 := by
      apply le_antisymm
      · calc aleph 1 * κ ^ aleph0
            ≤ κ ^ aleph0 * κ ^ aleph0 := mul_le_mul' h1_le (le_refl _)
          _ = κ ^ aleph0 := mul_eq_self hinf
      · calc κ ^ aleph0 = 1 * κ ^ aleph0 := (one_mul _).symm
          _ ≤ aleph 1 * κ ^ aleph0 :=
              mul_le_mul' (one_le_aleph0.trans (aleph0_le_aleph 1)) (le_refl _)
    have hpow : (κ ^ aleph0) ^ aleph0 = κ ^ aleph0 := by
      rw [← power_mul, mul_eq_self (le_refl aleph0)]
    have hκ_le : κ ≤ κ ^ aleph0 := by
      calc κ = κ ^ (1 : Cardinal.{0}) := (power_one κ).symm
        _ ≤ κ ^ aleph0 := power_le_power_left (by
              have : (0 : Cardinal.{0}) < 2 := by norm_num
              exact ne_of_gt (this.trans_le hκ)) one_le_aleph0
    have hκ_mul : κ * aleph 1 ≤ κ ^ aleph0 := by
      calc κ * aleph 1
          ≤ κ ^ aleph0 * κ ^ aleph0 := mul_le_mul' hκ_le h1_le
        _ = κ ^ aleph0 := mul_eq_self hinf
    have hsucc : Order.succ (κ * aleph 1) ≤ Order.succ (κ ^ aleph0) :=
      Order.succ_le_succ hκ_mul
    have hcof : aleph0 < (κ ^ aleph0).ord.cof :=
      lt_cof_ord_power (le_refl aleph0) ((by norm_num : (1 : Cardinal.{0}) < 2).trans_le hκ)
    exact ⟨h1_le_cont, h2_le, hmul, hpow, hκ_mul, hsucc, hcof, Order.lt_succ _⟩
  · intro κ X ι M hκ hι hM
    have h1_le : aleph 1 ≤ κ ^ aleph0 := h1_le_cont.trans (power_le_power_right hκ)
    have hinf : aleph0 ≤ κ ^ aleph0 := hcont_inf.trans (power_le_power_right hκ)
    have hsum : #(⋃ i : ι, M i) ≤ Cardinal.sum (fun i : ι => #(M i)) :=
      mk_iUnion_le_sum_mk
    calc #(⋃ i : ι, M i)
        ≤ Cardinal.sum (fun i : ι => #(M i)) := hsum
      _ ≤ Cardinal.sum (fun _ : ι => κ ^ aleph0) := sum_le_sum _ _ hM
      _ = #ι * κ ^ aleph0 := by rw [sum_const, lift_id, lift_id]
      _ ≤ aleph 1 * κ ^ aleph0 := mul_le_mul' hι (le_refl _)
      _ ≤ κ ^ aleph0 * κ ^ aleph0 := mul_le_mul' h1_le (le_refl _)
      _ = κ ^ aleph0 := mul_eq_self hinf
