import OMAReductions.R_oeis_a215647_R1

-- Credit: @vavo
-- Chebyshev bounds give at least 100 * 4^j primes in decimal block j+1.
open Finset Real Chebyshev

namespace DecimalBlocks

private def count (i : ℕ) :=
  ((Ico (5 * 10^(i+1)) (5 * 10^(i+2))).filter Nat.Prime).card

private theorem log_bound (j : ℕ) {x : ℝ} (hx : 0 < x)
    (hu : x ≤ 4900 * 10^j + 1) : log x ≤ (13 + 4 * (j : ℝ)) * log 2 := by
  have ha : (1:ℝ) ≤ 10^j := one_le_pow₀ (by norm_num)
  have hb : (10:ℝ)^j ≤ (2^4)^j := by gcongr; norm_num
  have h : x ≤ (2:ℝ)^(13 + 4*j) := by
    rw [pow_add, pow_mul]
    linarith
  simpa only [Real.log_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
    Real.log_le_log hx h

private theorem growth (j : ℕ) : (4:ℝ)^j * (13 + 4 * (j : ℝ)) ≤ 13 * 10^j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    push_cast
    rw [pow_succ, pow_succ]
    nlinarith [show 0 ≤ (4:ℝ)^j * (j:ℝ) by positivity, show 0 ≤ (4:ℝ)^j by positivity]

-- Only primes between 500 and 4900 times the scale are needed.
private theorem block (j : ℕ) : 100 * 4^j ≤ count (j+1) := by
  let M := 500 * 10^j
  let N := 4900 * 10^j
  let A := (Ioc 0 M).filter Nat.Prime
  let B := (Ioc 0 N).filter Nat.Prime
  have hM : (M : ℝ) = 500 * 10^j := by simp [M]
  have hN : (N : ℝ) = 4900 * 10^j := by simp [N]
  have sub : A ⊆ B := by
    intro p hp
    simp only [A, B, mem_filter, mem_Ioc, M, N] at *
    exact ⟨⟨hp.1.1, by omega⟩, hp.2⟩
  have bound : (B \ A).card ≤ count (j+1) := by
    apply card_le_card
    intro p hp
    simp only [mem_sdiff, A, B, mem_filter, mem_Ioc, M, N] at hp
    have hm : 500 * 10^j < p := lt_of_not_ge (fun h => hp.2 ⟨⟨hp.1.1.1, h⟩, hp.1.2⟩)
    have pos : 0 < 10^j := by positivity
    simp only [mem_filter, mem_Ico, pow_succ]
    exact ⟨by omega, hp.1.2⟩
  have upper : theta (N:ℝ) ≤ theta (M:ℝ) + (count (j+1):ℝ) * log N := by
    simp only [theta, Nat.floor_natCast]
    change (∑ p ∈ B, log (p:ℝ)) ≤ (∑ p ∈ A, log (p:ℝ)) + _
    rw [← sum_sdiff sub, add_comm]
    apply add_le_add_right
    calc
      _ ≤ ∑ _p ∈ B \ A, log (N:ℝ) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hp0, hpn⟩ := mem_Ioc.mp (mem_filter.mp (mem_sdiff.mp hp).1).1
        exact log_le_log (by exact_mod_cast hp0) (by exact_mod_cast hpn)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast bound)
          (log_nonneg (by rw [hN]; exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))))
  have lower := theta_ge N
  have small := theta_le_log4_mul_x (show 0 ≤ (M:ℝ) by positivity)
  rw [show (4:ℝ) = 2^2 by norm_num, log_pow] at small
  norm_num at small
  have key := lower.trans (upper.trans (add_le_add_left small _))
  rw [hN,hM] at key
  by_contra! h
  have hc : (count (j+1):ℝ) < 100 * 4^j := by exact_mod_cast h
  have hs : √((4900:ℝ)*10^j) ≤ 70 * 4^j := by
    rw [sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, ← pow_mul, mul_comm j, pow_mul]
    have hpow : (10:ℝ)^j ≤ (4^2)^j := by gcongr; norm_num
    linarith
  have hp := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hlog := log_bound j (x := 4900*10^j) (by positivity) (by linarith)
  have hlog' := log_bound j (x := 4900*10^j+1) (by positivity) le_rfl
  have hsize : 1 + 2 * √((4900:ℝ)*10^j) + count (j+1) ≤ 241 * (4:ℝ)^j := by
    linarith [show (1:ℝ) ≤ 4^j from one_le_pow₀ (by norm_num)]
  have he := mul_le_mul_of_nonneg_right hlog
    (show 0 ≤ 2 * √((4900:ℝ)*10^j) + count (j+1) by positivity)
  have hf := mul_le_mul_of_nonneg_right hsize
    (show 0 ≤ (13 + 4 * (j:ℝ)) * log 2 by positivity)
  have hg := mul_le_mul_of_nonneg_right (growth j) hp.le
  linarith only [key, he, hf, hg, hlog', show 0 < (10:ℝ)^j * log 2 by positivity]

private def tri (n : ℕ) := (n+2)*(n+3)/2

private theorem nextTri (n : ℕ) : tri (n+1) = tri n + (n+3) := by
  unfold tri
  have e : (n+1+2)*(n+1+3) = (n+2)*(n+3) + 2*(n+3) := by ring
  omega

private theorem first : 4 ≤ count 0 := by
  have s : ({53,59,61,67} : Finset ℕ) ⊆
      ((Ico (5 * 10^(0+1)) (5 * 10^(0+2))).filter Nat.Prime) := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> decide
  exact le_trans (by decide : 4 ≤ ({53,59,61,67} : Finset ℕ).card) (card_le_card s)

private theorem stepBound (n : ℕ) (hn : 4 ≤ n) :
    4 * 10^((n+7)/5) ≤ count n := by
  have e : 10^(n/2) ≤ 4^n := calc
    _ ≤ (4^2)^(n/2) := Nat.pow_le_pow_left (by decide) _
    _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have f : 10^((n+7)/5) ≤ 10^(n/2) := Nat.pow_le_pow_right (by decide) (by omega)
  have h := block (n-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
  have p : 4^n = 4^(n-1)*4 := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  omega

private theorem baseCase (f : ℕ → ℕ) (h0 : 4 ≤ f 0)
    (h : ∀ j : ℕ, 100 * 4^j ≤ f (j+1)) :
    4 * tri 4 ^ 2 * 10^((tri 4+4)/5) < ∏ i ∈ range 4, f i := by
  rw [prod_range_succ, prod_range_succ, prod_range_succ, prod_range_succ, prod_range_zero]
  have hb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul_left 1 h0) (h 0)) (h 1)) (h 2)
  exact lt_of_lt_of_le (by decide) hb

private theorem grow (n : ℕ) (hn : 4 ≤ n) :
    4 * tri n ^ 2 * 10^((tri n+4)/5) < ∏ i ∈ range n, count i := by
  induction n, hn using Nat.le_induction with
  | base => exact baseCase count first block
  | succ n hn ih =>
    have h : n+3 ≤ tri n := by
      unfold tri
      have := Nat.mul_le_mul_right (n+3) (show 2 ≤ n+2 by omega)
      omega
    have hs : tri (n+1) ≤ 2 * tri n := by rw [nextTri]; omega
    have he : (tri (n+1)+4)/5 ≤ (tri n+4)/5 + (n+7)/5 := by rw [nextTri]; omega
    rw [prod_range_succ]
    calc
      _ ≤ 4 * (2 * tri n)^2 * 10^((tri n+4)/5 + (n+7)/5) := by gcongr; norm_num
      _ = 4 * tri n ^ 2 * 10^((tri n+4)/5) * (4 * 10^((n+7)/5)) := by rw [pow_add]; ring
      _ < (∏ i ∈ range n, count i) * (4 * 10^((n+7)/5)) :=
        Nat.mul_lt_mul_of_pos_right ih (by positivity)
      _ ≤ _ := Nat.mul_le_mul_left _ (stepBound n hn)

end DecimalBlocks

theorem OMA.solution : OMA.R_oeis_a215647_R1.H1 := DecimalBlocks.grow
