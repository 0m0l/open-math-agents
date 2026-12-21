import OMAReductions.R_oeis_a211200_R1_H2_R1
import Mathlib
open Real Filter Topology

/- Elementary numerical enclosures for the five levels in @Eloitor's reduction.
   https://github.com/lefttosolve2/open-math-agents/blob/5fbe4e48b8ab080eb99b81801425a9b25f7e10c8/reductions/oeis-a211200.R1.H2.R1.lean (via LTS Wiki)
   Compare two corrected harmonic sequences, then use Taylor bounds and powering. -/

private lemma increment (x : ℝ) (hx : 0 < x) :
    let d := 1/(x+1) - 1/(2*(x+1)) + 1/(12*(x+1)^2) + 1/(2*x) - 1/(12*x^2)
    d ≤ log (x+1) - log x ∧
    log (x+1) - log x ≤ d + 1/(40*x^4) - 1/(40*(x+1)^4) := by
  dsimp
  have ha : 0 ≤ 1/(2*x+1) := by positivity
  have hb : 1/(2*x+1) < 1 := by rw [div_lt_iff₀ (by positivity)]; linarith
  have hl := sum_range_le_log_div ha hb 2
  have hu := log_div_le_sum_range_add ha hb 2
  have he : (1+1/(2*x+1))/(1-1/(2*x+1)) = (x+1)/x := by
    have hp := sub_pos.mpr hb
    field_simp
    ring
  rw [he, log_div (by positivity) hx.ne'] at hl hu
  norm_num [Finset.sum_range_succ] at hl hu
  have ht : 1 - (1/(2*x+1))^2 = 4*x*(x+1)/(2*x+1)^2 := by field_simp; ring
  norm_num at ht
  rw [ht] at hu
  have a := mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 2)
  have b := mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)
  rw [← mul_assoc, show (2:ℝ)*(1/2) = 1 by norm_num, one_mul] at a b
  constructor
  · refine le_trans ?_ a
    field_simp
    rw [← sub_nonneg]
    ring_nf
    positivity
  · refine le_trans b ?_
    field_simp
    rw [← sub_nonneg]
    ring_nf
    positivity

set_option maxHeartbeats 1000000 in
private lemma h32 : (harmonic 32 : ℝ) = 586061125622639 / 144403552893600 := by
  norm_num [harmonic, Finset.sum_range_succ]

private noncomputable def approxG (n : ℕ) : ℝ :=
  eulerMascheroniSeq' n - 1/(2*n) + 1/(12*(n:ℝ)^2)

private lemma gamma_bounds :
    0.577215647 ≤ eulerMascheroniConstant ∧ eulerMascheroniConstant ≤ 0.577215675 := by
  have lim (a : ℝ) (ha : 0 < a) (k : ℕ) (hk : k ≠ 0) :
      Tendsto (fun n : ℕ => 1/(a*(n:ℝ)^k)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp
      (((tendsto_pow_atTop hk).comp tendsto_natCast_atTop_atTop).const_mul_atTop ha)
  have tu : Tendsto approxG atTop (𝓝 eulerMascheroniConstant) := by
    unfold approxG
    simpa only [pow_one, sub_zero, add_zero] using (tendsto_eulerMascheroniSeq'.sub
      (lim 2 (by norm_num) 1 (by decide))).add (lim 12 (by norm_num) 2 (by decide))
  have tl := tu.sub (lim 40 (by norm_num) 4 (by decide))
  rw [sub_zero] at tl
  have h : ∀ n : ℕ, 32 ≤ n →
      0.577215647 ≤ approxG n - 1/(40*(n:ℝ)^4) ∧ approxG n ≤ 0.577215675 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have he : log 32 = 5 * log 2 := by
        convert log_pow 2 5 using 1 <;> norm_num
      norm_num [approxG, eulerMascheroniSeq', h32, he]
      constructor <;> linarith [log_two_gt_d9, log_two_lt_d9]
    | succ n hn ih =>
      have hn' : n ≠ 0 := by omega
      have hi := increment n (by positivity)
      simp only [approxG, eulerMascheroniSeq', if_neg hn', if_neg (Nat.succ_ne_zero n),
        harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast,
        Nat.cast_succ, Rat.cast_one, one_div] at hi ih ⊢
      constructor <;> linarith [hi.1, hi.2]
  exact ⟨ge_of_tendsto tl ((eventually_ge_atTop 32).mono fun n hn => (h n hn).1),
    le_of_tendsto tu ((eventually_ge_atTop 32).mono fun n hn => (h n hn).2)⟩

private noncomputable def poly (x : ℝ) :=
  ∑ i ∈ Finset.range 12, x ^ i / i.factorial

private lemma small_exp {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    |exp x - poly x| ≤ 1/10^12 := by
  have h := Real.exp_bound (show |x| ≤ 1 by rw [abs_of_nonneg hx]; linarith)
    (show 0 < 12 by decide)
  rw [abs_of_nonneg hx] at h
  refine h.trans ?_
  calc
    _ ≤ (1/2 : ℝ)^12 * ((↑(Nat.succ 12) : ℝ) / (↑(Nat.factorial 12) * ↑(12 : ℕ))) := by gcongr
    _ ≤ _ := by norm_num [Nat.factorial]

private lemma lower {x y a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 32) (h : a ≤ x)
    (hb : 0 ≤ b) (hp : b ≤ poly (a/64) - 1/10^12) (hy : y ≤ b^64) : y ≤ exp x := by
  have he := (abs_le.mp (small_exp (x := a/64) (by positivity) (by linarith))).1
  refine hy.trans ((pow_le_pow_left₀ hb (show b ≤ exp (a/64) by linarith) 64).trans ?_)
  rw [← exp_nat_mul, exp_le_exp]
  norm_num
  linarith

private lemma upper {x y a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 32) (h : x ≤ a)
    (hp : poly (a/64) + 1/10^12 ≤ b) (hy : b^64 ≤ y) : exp x ≤ y := by
  have he := (abs_le.mp (small_exp (x := a/64) (by positivity) (by linarith))).2
  refine le_trans ?_ ((pow_le_pow_left₀ (exp_pos _).le (show exp (a/64) ≤ b by linarith) 64).trans hy)
  rw [← exp_nat_mul, exp_le_exp]
  norm_num
  linarith

private lemma eg : 1.781072385 ≤ exp eulerMascheroniConstant ∧
    exp eulerMascheroniConstant ≤ 1.781072437 := by
  constructor
  · refine lower (b := 1.009059788160) ?_ ?_ gamma_bounds.1 ?_ ?_ ?_ <;>
      norm_num [poly, Finset.sum_range_succ, Nat.factorial]
  · refine upper (b := 1.009059788606) ?_ ?_ gamma_bounds.2 ?_ ?_ <;>
      norm_num [poly, Finset.sum_range_succ, Nat.factorial]
-- Level 2
set_option maxHeartbeats 1200000 in
private lemma level2 :
    exp (exp (2 / exp eulerMascheroniConstant) - eulerMascheroniConstant) ∈
      Set.Icc (12 : ℝ) 13 := by
  constructor
  · have h : 2 / 1.781072437 ≤ 2 / exp eulerMascheroniConstant := by
      gcongr
      exact eg.2
    have hi : 2.496597750 + 0.577215675 ≤ exp (2 / exp eulerMascheroniConstant) := by
      refine lower (b := 1.0177004370570) ?_ ?_ h ?_ ?_ ?_ <;>
        norm_num [poly, Finset.sum_range_succ, Nat.factorial]
    refine lower (a := 2.496597750) (b := 1.0397801949864) ?_ ?_ (by linarith [gamma_bounds.2]) ?_ ?_ ?_ <;>
      norm_num [poly, Finset.sum_range_succ, Nat.factorial]
  · have h : 2 / exp eulerMascheroniConstant ≤ 2 / 1.781072385 := by
      gcongr
      exact eg.1
    have hi : exp (2 / exp eulerMascheroniConstant) ≤ 2.496597918 + 0.577215647 := by
      refine upper (b := 1.0177004375843) ?_ ?_ h ?_ ?_ <;>
        norm_num [poly, Finset.sum_range_succ, Nat.factorial]
    refine upper (a := 2.496597918) (b := 1.0397801977218) ?_ ?_ (by linarith [gamma_bounds.1]) ?_ ?_ <;>
      norm_num [poly, Finset.sum_range_succ, Nat.factorial]

-- Level 3
set_option maxHeartbeats 1200000 in
private lemma level3 :
    exp (exp (3 / exp eulerMascheroniConstant) - eulerMascheroniConstant) ∈
      Set.Icc (120 : ℝ) 130 := by
  constructor
  · have h : 3 / 1.781072437 ≤ 3 / exp eulerMascheroniConstant := by
      gcongr
      exact eg.2
    have hi : 4.811884508 + 0.577215675 ≤ exp (3 / exp eulerMascheroniConstant) := by
      refine lower (b := 1.0266678008167) ?_ ?_ h ?_ ?_ ?_ <;>
        norm_num [poly, Finset.sum_range_succ, Nat.factorial]
    refine lower (a := 4.811884508) (b := 1.0780843276360) ?_ ?_ (by linarith [gamma_bounds.2]) ?_ ?_ ?_ <;>
      norm_num [poly, Finset.sum_range_succ, Nat.factorial]
  · have h : 3 / exp eulerMascheroniConstant ≤ 3 / 1.781072385 := by
      gcongr
      exact eg.1
    have hi : exp (3 / exp eulerMascheroniConstant) ≤ 4.811884841 + 0.577215647 := by
      refine upper (b := 1.0266678016116) ?_ ?_ h ?_ ?_ <;>
        norm_num [poly, Finset.sum_range_succ, Nat.factorial]
    refine upper (a := 4.811884841) (b := 1.0780843332514) ?_ ?_ (by linarith [gamma_bounds.1]) ?_ ?_ <;>
      norm_num [poly, Finset.sum_range_succ, Nat.factorial]

-- Level 4
set_option maxHeartbeats 1200000 in
private lemma level4 :
    exp (exp (4 / exp eulerMascheroniConstant) - eulerMascheroniConstant) ∈
      Set.Icc (7000 : ℝ) 7500 := by
  constructor
  · have h : 4 / 1.781072437 ≤ 4 / exp eulerMascheroniConstant := by
      gcongr
      exact eg.2
    have hi : 8.871113398 + 0.577215675 ≤ exp (4 / exp eulerMascheroniConstant) := by
      refine lower (b := 1.0357141795890) ?_ ?_ h ?_ ?_ ?_ <;>
        norm_num [poly, Finset.sum_range_succ, Nat.factorial]
    refine lower (a := 8.871113398) (b := 1.1486773463338) ?_ ?_ (by linarith [gamma_bounds.2]) ?_ ?_ ?_ <;>
      norm_num [poly, Finset.sum_range_succ, Nat.factorial]
  · have h : 4 / exp eulerMascheroniConstant ≤ 4 / 1.781072385 := by
      gcongr
      exact eg.1
    have hi : exp (4 / exp eulerMascheroniConstant) ≤ 8.871114085 + 0.577215647 := by
      refine upper (b := 1.0357141806561) ?_ ?_ h ?_ ?_ <;>
        norm_num [poly, Finset.sum_range_succ, Nat.factorial]
    refine upper (a := 8.871114085) (b := 1.1486773586701) ?_ ?_ (by linarith [gamma_bounds.1]) ?_ ?_ <;>
      norm_num [poly, Finset.sum_range_succ, Nat.factorial]

-- Level 5
set_option maxHeartbeats 1200000 in
private lemma level5 :
    exp (exp (5 / exp eulerMascheroniConstant) - eulerMascheroniConstant) ∈
      Set.Icc (8760000 : ℝ) 8810000 := by
  constructor
  · have h : 5 / 1.781072437 ≤ 5 / exp eulerMascheroniConstant := by
      gcongr
      exact eg.2
    have hi : 15.987872963 + 0.577215675 ≤ exp (5 / exp eulerMascheroniConstant) := by
      refine lower (b := 1.0448402696066) ?_ ?_ h ?_ ?_ ?_ <;>
        norm_num [poly, Finset.sum_range_succ, Nat.factorial]
    refine lower (a := 15.987872963) (b := 1.2837821362386) ?_ ?_ (by linarith [gamma_bounds.2]) ?_ ?_ ?_ <;>
      norm_num [poly, Finset.sum_range_succ, Nat.factorial]
  · have h : 5 / exp eulerMascheroniConstant ≤ 5 / 1.781072385 := by
      gcongr
      exact eg.1
    have hi : exp (5 / exp eulerMascheroniConstant) ≤ 15.987874389 + 0.577215647 := by
      refine upper (b := 1.0448402709507) ?_ ?_ h ?_ ?_ <;>
        norm_num [poly, Finset.sum_range_succ, Nat.factorial]
    refine upper (a := 15.987874389) (b := 1.2837821648488) ?_ ?_ (by linarith [gamma_bounds.1]) ?_ ?_ <;>
      norm_num [poly, Finset.sum_range_succ, Nat.factorial]

-- Level 6
set_option maxHeartbeats 1200000 in
private lemma level6 :
    exp (exp (6 / exp eulerMascheroniConstant) - eulerMascheroniConstant) ∈
      Set.Icc (2302880000000 : ℝ) 2302910000000 := by
  constructor
  · have h : 6 / 1.781072437 ≤ 6 / exp eulerMascheroniConstant := by
      gcongr
      exact eg.2
    have hi : 28.465185300 + 0.577215675 ≤ exp (6 / exp eulerMascheroniConstant) := by
      refine lower (b := 1.0540467732370) ?_ ?_ h ?_ ?_ ?_ <;>
        norm_num [poly, Finset.sum_range_succ, Nat.factorial]
    refine lower (a := 28.465185300) (b := 1.5601290158513) ?_ ?_ (by linarith [gamma_bounds.2]) ?_ ?_ ?_ <;>
      norm_num [poly, Finset.sum_range_succ, Nat.factorial]
  · have h : 6 / exp eulerMascheroniConstant ≤ 6 / 1.781072385 := by
      gcongr
      exact eg.1
    have hi : exp (6 / exp eulerMascheroniConstant) ≤ 28.465188225 + 0.577215647 := by
      refine upper (b := 1.0540467748628) ?_ ?_ h ?_ ?_ <;>
        norm_num [poly, Finset.sum_range_succ, Nat.factorial]
    refine upper (a := 28.465188225) (b := 1.5601290871601) ?_ ?_ (by linarith [gamma_bounds.1]) ?_ ?_ <;>
      norm_num [poly, Finset.sum_range_succ, Nat.factorial]

theorem OMA.solution : OMA.R_oeis_a211200_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a211200_R1_H2_R1.H1
  norm_num only [Nat.cast_ofNat]
  exact ⟨level2, level3, level4, level5, level6⟩
