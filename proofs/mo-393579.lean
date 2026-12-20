import OMAStatements.S_mo_393579
import Mathlib

-- Problem: mo-393579
-- Upstream: https://mathoverflow.net/questions/393579
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_393579
open Real Finset Filter Chebyshev OMA.S_mo_393579
open ArithmeticFunction (vonMangoldt vonMangoldt_sum vonMangoldt_nonneg)

lemma lower (n : ℕ) (hn : 1 ≤ n) :
    log n - 1 ≤ ∑ i ∈ range (n+1), vonMangoldt i / i := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  apply (mul_le_mul_iff_right₀ hn').mp
  calc
    _ ≤ log (n.factorial : ℝ) := by
      have h := Stirling.le_log_factorial_stirling (show n ≠ 0 by omega)
      nlinarith [log_nonneg (show 1 ≤ (n : ℝ) by exact_mod_cast hn),
        log_nonneg (show 1 ≤ 2 * Real.pi by linarith [Real.pi_gt_three])]
    _ = ∑ j ∈ range n, ∑ i ∈ range (n+1), if i ∣ j+1 then vonMangoldt i else 0 := by
      rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod, Real.log_prod (by
        intro i hi
        positivity)]
      apply sum_congr rfl
      intro j hj
      rw [← sum_filter, ← vonMangoldt_sum]
      congr 1
      ext i
      simp only [Nat.mem_divisors, mem_filter, mem_range]
      exact ⟨fun h => ⟨by have := Nat.le_of_dvd (Nat.succ_pos j) h.1
                          simp at hj
                          omega, h.1⟩, fun h => ⟨h.2, by omega⟩⟩
    _ ≤ _ := by
      rw [sum_comm, mul_sum]
      apply sum_le_sum
      intro i hi
      rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.card_multiples]
      calc
        _ ≤ ((n : ℝ) / i) * vonMangoldt i :=
          mul_le_mul_of_nonneg_right Nat.cast_div_le vonMangoldt_nonneg
        _ = _ := by ring

noncomputable def f (i : ℕ) := vonMangoldt i + if i.Prime then (1:ℝ)/100 else 0
noncomputable def F (n : ℕ) := ∑ i ∈ range (n+1), f i
noncomputable def W (n : ℕ) := ∑ i ∈ range (n+1), f i / i

lemma impossible (h : ∀ᶠ n : ℕ in atTop, F n ≤ n) : False := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop 1))
  let C := W N - F N / N - log N
  have hw (n : ℕ) (hn : N ≤ n) : W n - F n / n ≤ C + log n := by
    induction n, hn using Nat.le_induction with
    | base => unfold C; linarith
    | succ n hn ih =>
      obtain ⟨b,t⟩ := hN n hn
      have x : 0 < (n : ℝ) := by exact_mod_cast t
      have y : 0 < (n : ℝ)+1 := by positivity
      have L := Real.one_sub_inv_le_log_of_pos (div_pos y x)
      rw [Real.log_div y.ne' x.ne', inv_div] at L
      have d := mul_le_mul_of_nonneg_right (show F n / n ≤ 1 by
        rw [div_le_iff₀ x]; simpa using b) (show 0 ≤ 1 - (n : ℝ) / (n+1) by
          exact sub_nonneg.mpr ((div_le_iff₀ y).mpr (by linarith)))
      rw [show F n / n * (1 - (n : ℝ) / (n+1)) =
        F n / n - F n / ((n : ℝ)+1) by field_simp] at d
      unfold W F at *
      rw [sum_range_succ, sum_range_succ (f := f), add_div, Nat.cast_succ]
      linarith
  apply not_summable_one_div_on_primes
  let g := {p : ℕ | p.Prime}.indicator (fun i => (1:ℝ) / i)
  have hg (i : ℕ) : 0 ≤ g i := by simp [g, Set.indicator]; split <;> positivity
  apply summable_of_sum_le (c := 100 * (C + 2)) hg
  intro u
  let n := N + u.sup id
  have hn : N ≤ n := by unfold n; omega
  obtain ⟨b,t⟩ := hN n hn
  have x : 0 < (n : ℝ) := by exact_mod_cast t
  have e : W n = (∑ i ∈ range (n+1), vonMangoldt i / i) +
      (∑ i ∈ range (n+1), g i) / 100 := by
    rw [sum_div, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    simp [f, g, Set.indicator, add_div]
    split <;> ring
  have s : u ⊆ range (n+1) := by
    intro i hi
    have hu : i ≤ u.sup id := le_sup (f := id) hi
    simp only [mem_range, n]
    omega
  refine (sum_le_sum_of_subset_of_nonneg s (fun i _ _ => hg i)).trans ?_
  have d : F n / n ≤ 1 := by rw [div_le_iff₀ x]; simpa using b
  linarith [hw n hn, lower n t]

lemma est (h : type_of% @OMA.S_mo_393579.main) :
    ∀ᶠ x : ℝ in atTop, |(⌊x⌋₊.primesLE.card : ℝ) - x / log x| ≤
      1/100 * x / (log x)^2 := by
  obtain ⟨B,_,hb⟩ := h 2 (by norm_num)
  obtain ⟨X,hX⟩ := hb 1 one_pos (1/100) (by norm_num)
  filter_upwards [eventually_ge_atTop X, eventually_ge_atTop (2:ℝ),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_ge_atTop 1),
    (isLittleO_log_rpow_rpow_atTop B (show (0:ℝ) < 1/2 by norm_num)).bound one_pos]
    with x hx hx2 hl hr
  have lp := log_pos (show 1 < x by linarith)
  have he : 1 ≤ √x * log x ^ (-B) := by
    rw [rpow_neg lp.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul, sqrt_eq_rpow]
    simpa only [one_mul, Real.norm_eq_abs, abs_of_pos (rpow_pos_of_pos lp B),
      abs_of_pos (rpow_pos_of_pos (show 0 < x by linarith) (1/2))] using hr
  change 1 ≤ log (log x) at hl
  have e := hX x hx {1} (by simpa using hl) (by simpa using he)
    (fun _ => 0) (fun _ => x) (by simp [hx2])
  norm_cast at e
  simpa [err, count, Nat.mod_one, Real.rpow_two] using e

lemma gap (x : ℝ) (hx : 2 ≤ x) :
    theta x + (⌊x/2⌋₊.primesLE.card : ℝ) * log 2 ≤
      (⌊x⌋₊.primesLE.card : ℝ) * log x := by
  have s : ⌊x/2⌋₊.primesLE ⊆ ⌊x⌋₊.primesLE :=
    Nat.primesLE_mono (Nat.floor_mono (by linarith))
  rw [theta_eq_sum_primesLE, ← nsmul_eq_mul, ← sum_const, ← nsmul_eq_mul, ← sum_const]
  rw [← le_sub_iff_add_le', ← sum_sub_distrib]
  have hp (p : ℕ) (h : p ∈ ⌊x⌋₊.primesLE) : 0 < (p:ℝ) := by
    exact_mod_cast (Nat.mem_primesLE.mp h).2.pos
  refine le_trans (b := ∑ p ∈ ⌊x/2⌋₊.primesLE, (log x - log p)) ?_ ?_
  · apply sum_le_sum
    intro p h
    have d := (Nat.le_floor_iff (show 0 ≤ x/2 by linarith)).mp (Nat.mem_primesLE.mp h).1
    rw [le_sub_iff_add_le, ← log_mul (by norm_num) (hp p (s h)).ne']
    exact log_le_log (by have := hp p (s h); positivity) (by linarith)
  · apply sum_le_sum_of_subset_of_nonneg s
    intro p h _
    exact sub_nonneg.mpr (log_le_log (hp p h)
      ((Nat.le_floor_iff (by linarith : 0 ≤ x)).mp (Nat.mem_primesLE.mp h).1))

lemma bounds (h : type_of% @OMA.S_mo_393579.main) :
    ∀ᶠ x : ℝ in atTop,
      x * 9/10 ≤ (⌊x⌋₊.primesLE.card : ℝ) * log x ∧
      (⌊x⌋₊.primesLE.card : ℝ) * log x ≤ x + 1/100 * x / log x := by
  filter_upwards [est h, eventually_ge_atTop (1:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with x he hx hl
  have lp : 0 < log x := by linarith
  have e := mul_le_mul_of_nonneg_right he lp.le
  rw [← abs_of_pos lp, ← abs_mul, sub_mul, abs_of_pos lp, div_mul_cancel₀ _ lp.ne',
    show 1/100*x/log x^2 * log x = 1/100*x/log x by field_simp] at e
  have d : 1/100*x/log x ≤ 1/100*x := div_le_self (by have : 0 < x := (by linarith); positivity) hl
  constructor <;> linarith [(abs_le.mp e).1, (abs_le.mp e).2]

lemma total (h : type_of% @OMA.S_mo_393579.main) :
    ∀ᶠ x : ℝ in atTop, psi x + (⌊x⌋₊.primesLE.card : ℝ) / 100 ≤ x := by
  filter_upwards [bounds h, (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2)).eventually
    (bounds h), eventually_ge_atTop (4:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    (isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ) < 1/2 by norm_num)).bound
      (show (0:ℝ) < 1/100 by norm_num)] with x a b hx hl hr
  simp only [id_eq] at b
  have xp : 0 < x := by linarith
  have lp : 0 < log x := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, rpow_two, ← sqrt_eq_rpow,
    abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sqrt_nonneg _)] at hr
  have r := mul_le_mul_of_nonneg_left hr (sqrt_nonneg x)
  have ss := Real.sq_sqrt xp.le
  have c := mul_le_mul_of_nonneg_right
    (log_le_log (show 0 < x/2 by positivity) (show x/2 ≤ x by linarith))
    (Nat.cast_nonneg (α := ℝ) ⌊x/2⌋₊.primesLE.card)
  have d := mul_le_mul_of_nonneg_left (show 1/2 ≤ log 2 by linarith [log_two_gt_d9])
    (Nat.cast_nonneg (α := ℝ) ⌊x/2⌋₊.primesLE.card)
  have u := a.2
  have v := mul_le_mul_of_nonneg_right u lp.le
  rw [add_mul, div_mul_cancel₀ _ lp.ne'] at v
  have w : 1/100*x/log x ≤ 1/100*x := div_le_self (by positivity) hl
  apply (mul_le_mul_iff_left₀ lp).mp
  linarith only [mul_le_mul_of_nonneg_right (gap x (by linarith)) lp.le,
    mul_le_mul_of_nonneg_right (psi_sub_theta_le (x := x) (by linarith)) lp.le,
    mul_le_mul_of_nonneg_right d lp.le, b.1, c, r, ss, u, v, w, xp]

end OMA.Aux_mo_393579

open OMA.Aux_mo_393579 Finset Filter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393579.main) := by
  intro h
  apply impossible
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (total h)] with n hn
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast] at hn
  have e : Icc 0 n = range (n+1) := by ext; simp
  rw [e] at hn
  unfold F f
  rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
  change _ + (n.primesLE.card : ℝ) * (1/100) ≤ _
  linarith
