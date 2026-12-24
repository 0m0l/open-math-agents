import OMAReductions.R_oeis_a307213_R1

-- Reduction oeis-a307213.R1.H2.R2 of step oeis-a307213.R1.H2
-- Credit: @connoranderson

/-!
# A one-sided fourth moment at dyadic lengths

An empty block of length at least 2h forces h overlapping intervals of length h
with small von Mangoldt mass. The higher prime powers cost at most h/4 in each.
The moment only charges intervals whose mass falls below half their length.
-/

namespace OMA.R_oeis_a307213_R1_H2_R2

open Finset Chebyshev
open OMA.S_oeis_a307213 (start)

/-- For each exponent at least two, at most one power can occur in this window. -/
def H1 : Prop :=
  ∀ x h D : ℕ, 2 ≤ x → h^2 ≤ x → x+h ≤ 2^D →
    (∀ p : ℕ, x < p → p ≤ x+h → ¬p.Prime) →
    Chebyshev.psi (↑(x+h : ℕ)) - Chebyshev.psi (x : ℝ) ≤
      Real.log (↑(x+h : ℕ)) * ∑ d ∈ Finset.Icc 2 D, (d : ℝ)⁻¹

/-- A fourth-moment estimate on the low side of the distribution of prime-power mass. -/
def H2 : Prop :=
  ∀ k : ℕ, 7 ≤ k → let h : ℕ := 2^k
    (∑ x ∈ Ico (h^2) (8*h^2),
      (max (2*(h : ℝ) - 4*(Chebyshev.psi (↑(x+h : ℕ)) - Chebyshev.psi (x : ℝ))) 0)^4)
        < (h : ℝ)^5

theorem reciprocals (k : ℕ) (hk : 7 ≤ k) :
    (∑ d ∈ Icc 2 (2*k+3), (d : ℝ)⁻¹) ≤ (k : ℝ)/2 - 1 := by
  induction k, hk using Nat.le_induction with
  | base =>
    norm_num [show 2*7+3 = 17 by decide, sum_Icc_succ_top]
  | succ k hk ih =>
    rw [show 2*k.succ+3 = (2*k+3)+1+1 by omega,
      sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega)]
    have aux (n : ℕ) (hn : 4 ≤ n) : (n : ℝ)⁻¹ ≤ (1:ℝ)/4 := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
    have g := aux (2*k+3+1+1) (by omega)
    have h := aux (2*k+3+1) (by omega)
    rw [Nat.cast_succ k]
    linarith only [ih,g,h]

theorem budget (k : ℕ) (hk : 7 ≤ k) :
    ((2*k+3 : ℕ) : ℝ) * (7/10) * ((k : ℝ)/2-1) ≤ (↑(2^k : ℕ) : ℝ)/4 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hr : (7:ℝ) ≤ k := by exact_mod_cast hk
    push_cast at ih ⊢
    rw [pow_succ]
    nlinarith [sq_nonneg ((k : ℝ)-7)]

theorem short (h₁ : H1) (k x : ℕ) (hk : 7 ≤ k)
    (hx : (2^k)^2 ≤ x) (hu : x+2^k ≤ 8*(2^k)^2)
    (empty : ∀ p : ℕ, x < p → p ≤ x+2^k → ¬p.Prime) :
    Chebyshev.psi (↑(x+2^k : ℕ)) - Chebyshev.psi (x : ℝ) ≤ (↑(2^k : ℕ) : ℝ)/4 := by
  have he : x+2^k ≤ 2^(2*k+3) := by
    rw [pow_add,mul_comm 2 k,pow_mul]
    simpa only [show (2:ℕ)^3 = 8 by decide,mul_comm 8] using hu
  have hx' : 2 ≤ x := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    nlinarith
  have hl : Real.log (↑(x+2^k : ℕ)) ≤ ((2*k+3 : ℕ):ℝ)*(7/10) := by
    have l := Real.log_le_log (show (0:ℝ) < ↑(x+2^k : ℕ) by positivity)
      (show (↑(x+2^k : ℕ) : ℝ) ≤ (2:ℝ)^(2*k+3) by exact_mod_cast he)
    rw [Real.log_pow] at l
    exact l.trans (mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9])
      (Nat.cast_nonneg _))
  exact (h₁ x _ _ hx' hx he empty).trans ((mul_le_mul hl (reciprocals k hk)
    (sum_nonneg fun _ _ => by positivity) (by positivity)).trans (budget k hk))

theorem block_eq (j : ℕ) : 2*(start j - 1) = j*(j+5) := by
  simp only [start, Nat.add_sub_cancel_left]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ]
    nlinarith

theorem main : H1 → H2 → OMA.R_oeis_a307213_R1.H2 := by
  intro h₁ h₂ j hj
  let k := Nat.log 2 ((j+3)/2)
  let h : ℕ := 2^k
  let a := start j - 1
  have hmin : 2*h ≤ j+3 := by
    have h0 : (j+3)/2 ≠ 0 := by omega
    have hle : h ≤ (j+3)/2 := Nat.pow_log_le_self 2 h0
    omega
  have hmax : j+3 < 4*h := by
    have lt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ((j+3)/2)
    change (j+3)/2 < 2^(k+1) at lt
    rw [pow_succ] at lt
    unfold h
    omega
  have hk : 7 ≤ k := by
    by_contra! bad
    have hh : h ≤ 2^6 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have ha : 2*a = j*(j+5) := block_eq j
  have lower : h^2 ≤ a := by
    nlinarith [Nat.mul_le_mul hmin hmin]
  have upper : a + 2*h ≤ 8*h^2 := by
    have u : j+4 ≤ 4*h := hmax
    nlinarith [Nat.mul_le_mul u u]
  have starta : start j = a + 1 := by
    have hs : 1 ≤ start j := by unfold start; omega
    unfold a
    omega
  by_contra! bad
  let f (x : ℕ) : ℝ :=
    (max (2*(h : ℝ) - 4*(Chebyshev.psi (↑(x+h : ℕ)) - Chebyshev.psi (x : ℝ))) 0)^4
  have sub : Ico a (a+h) ⊆ Ico (h^2) (8*h^2) := by
    intro x hx
    rw [mem_Ico] at hx ⊢
    omega
  have window (x : ℕ) (hx : x ∈ Ico a (a+h)) : (h : ℝ)^4 ≤ f x := by
    rw [mem_Ico] at hx
    have low : h^2 ≤ x := by omega
    have high : x+h ≤ 8*h^2 := by omega
    have e : ∀ p : ℕ, x < p → p ≤ x+h → ¬p.Prime := by
      intro p pl pu hp
      have b := bad p hp (by omega)
      omega
    have small : Chebyshev.psi (↑(x+h : ℕ)) - Chebyshev.psi (x : ℝ) ≤ (h : ℝ)/4 :=
      short h₁ k x hk low high e
    exact pow_le_pow_left₀ (Nat.cast_nonneg h) (le_max_of_le_left (by linarith only [small])) 4
  apply not_le_of_gt (h₂ k hk)
  calc
    (h : ℝ)^5 = ∑ _ ∈ Ico a (a+h), (h : ℝ)^4 := by
      rw [sum_const,Nat.card_Ico,Nat.add_sub_cancel_left,nsmul_eq_mul,pow_succ']
    _ ≤ ∑ x ∈ Ico a (a+h), f x := sum_le_sum window
    _ ≤ ∑ x ∈ Ico (h^2) (8*h^2), f x :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by unfold f; positivity)

end OMA.R_oeis_a307213_R1_H2_R2
