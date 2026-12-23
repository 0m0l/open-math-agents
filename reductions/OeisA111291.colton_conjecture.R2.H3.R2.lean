import OMAReductions.R_OeisA111291_colton_conjecture_R2

/-!
The counting function is constant between successive primes. For the lower
estimate the limiting point is the next prime, approached from the left.
For the upper estimate it is the last prime or the initial threshold 60184.
The two children are inequalities on the indexed sequence of primes.
-/

namespace OMA.R_OeisA111291_colton_conjecture_R2_H3_R2

private lemma log_three {x : ℝ} (hx : 5393 ≤ x) : 3 ≤ Real.log x := by
  have l := Real.log_le_log (by norm_num : (0:ℝ) < 2^5)
    (show (2:ℝ)^5 ≤ x by norm_num; linarith)
  rw [Real.log_pow] at l
  norm_num1 at l
  have two := Real.log_two_gt_d9
  norm_num1 at two
  linarith

private lemma frac_mono {x y c : ℝ} (hc : c ≤ 11/10)
    (hx : 5393 ≤ x) (hxy : x ≤ y) :
    x / (Real.log x-c) ≤ y / (Real.log y-c) := by
  have xp : 0 < x := by linarith
  have yp : 0 < y := by linarith
  have lx := log_three hx
  have ly := log_three (hx.trans hxy)
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  have diff := Real.log_le_sub_one_of_pos (div_pos yp xp)
  rw [Real.log_div yp.ne' xp.ne'] at diff
  have upper : (Real.log y - Real.log x + 1)*x ≤ y := by
    apply (le_div_iff₀ xp).mp
    linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ Real.log x-c-1 by linarith)]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
/-- Count all candidates surviving trial division by the factors of 245!. -/
private theorem survivors : (List.range 60185).countP (fun n =>
    if n ≤ 245 then decide n.Prime else decide (n.Coprime (Nat.factorial 245))) = 6076 := by
  decide +kernel

private theorem boundary_count : Nat.primeCounting 60184 ≤ 6076 := by
  rw [← survivors]
  change (List.range 60185).countP (fun n => decide n.Prime) ≤ _
  apply List.countP_mono_left
  intro n _ hprime
  have hp : n.Prime := of_decide_eq_true hprime
  by_cases hn : n ≤ 245
  · simp [hn, hp]
  · simp only [if_neg hn, decide_eq_true_eq]
    exact hp.coprime_factorial_of_lt (Nat.lt_of_not_ge hn)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem boundary_log :
    Real.log 60184 ≤ (60184:ℝ)/6076 + 11/10 := by
  apply (Real.log_le_iff_le_exp (by norm_num)).mpr
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 40)
  norm_num [Finset.sum_range_succ, Nat.factorial_succ]

/-- The next prime must have enough earlier primes for the lower estimate. -/
def H1 : Prop :=
  ∀ k : ℕ, let p := Nat.nth Nat.Prime k
    5393 < p → (p : ℝ) ≤ (k : ℝ) * (Real.log p - 1)

/-- The count at each prime past the initial threshold satisfies the upper estimate. -/
def H2 : Prop :=
  ∀ k : ℕ, let p := Nat.nth Nat.Prime k
    60184 ≤ p → ((k+1 : ℕ) : ℝ) * (Real.log p - 11/10) ≤ p

theorem main : H1 → H2 → OMA.R_OeisA111291_colton_conjecture_R2.H3 := by
  intro low high
  constructor
  · intro x hx
    let n := ⌊x⌋₊
    let k := Nat.primeCounting n
    let p := Nat.nth Nat.Prime k
    have next : n+1 ≤ p := Nat.le_nth_count Nat.infinite_setOfPred_prime (n+1)
    have xn : x < (n : ℝ)+1 := Nat.lt_floor_add_one x
    have xp : x < (p:ℝ) := xn.trans_le (by exact_mod_cast next)
    have pbig : 5393 < p := by exact_mod_cast (show (5393:ℝ)<p by linarith)
    have lhs := low k pbig
    have l := log_three (show (5393:ℝ) ≤ p by linarith)
    have bound : (p:ℝ)/(Real.log p-1) ≤ k :=
      (div_le_iff₀ (by linarith)).mpr lhs
    exact (frac_mono (c:=1) (by norm_num) hx xp.le).trans bound
  · intro x hx
    let n := ⌊x⌋₊
    have nx : (n:ℝ) ≤ x := Nat.floor_le (by linarith)
    have hn : 60184 ≤ n := (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hx)
    have nonzero : n.primeCounting ≠ 0 := by
      intro h
      have := Nat.primeCounting_eq_zero_iff.mp h
      omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero nonzero
    let p := Nat.nth Nat.Prime k
    have pn : p ≤ n := by
      have cnt : k < Nat.count Nat.Prime (n+1) := by change k < n.primeCounting; omega
      exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count cnt)
    change (n.primeCounting:ℝ) ≤ _
    by_cases hbig : 60184 ≤ p
    · rw [hk]
      have xp : (p:ℝ) ≤ x := (by exact_mod_cast pn : (p:ℝ) ≤ n).trans nx
      have lp := log_three (show (5393:ℝ) ≤ p by exact_mod_cast (show 5393 ≤ p by omega))
      have ub : ((k+1:ℕ):ℝ) ≤ p / (Real.log p - 11/10) :=
        (le_div_iff₀ (by linarith)).mpr (high k hbig)
      exact ub.trans (frac_mono (by norm_num)
        (by exact_mod_cast (show 5393 ≤ p by omega)) xp)
    · have prev : p < 60184+1 := by omega
      have kk : k < Nat.count Nat.Prime (60184+1) :=
        (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).mpr prev
      change k < Nat.primeCounting 60184 at kk
      have limit := kk.trans_le boundary_count
      have lecount : (n.primeCounting:ℝ) ≤ 6076 := by exact_mod_cast (show n.primeCounting ≤ 6076 by omega)
      have lb := log_three (by norm_num : (5393:ℝ) ≤ 60184)
      have endpoint : (6076:ℝ) ≤ 60184/(Real.log 60184-11/10) := by
        apply (le_div_iff₀ (by linarith)).mpr
        linarith [boundary_log]
      exact lecount.trans (endpoint.trans (frac_mono (by norm_num) (by norm_num) hx))

end OMA.R_OeisA111291_colton_conjecture_R2_H3_R2
