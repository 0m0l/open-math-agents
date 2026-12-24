import OMAReductions.R_oeis_a367479_R2
import Mathlib

/-!
# Prime counts along the A367479 orbit

The least prime at or above a threshold has exactly the same number of primes
strictly below it as the threshold itself. Consequently every step, up to the
square threshold, consumes only the primes in a square-root-length interval.
Counting integers coprime to a chosen modulus bounds this number without a
prime-gap estimate. Chebyshev's inequality gives an explicit lower bound
on the number of steps needed to cross the square threshold.

Credit: @sknowledge1
-/

namespace OMA.R_oeis_a367479_R2_H1_R1

open OMA.S_oeis_a367479 Function
open scoped Nat.Prime

/-- Every growing excursion eventually takes a value outside the growing class. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 1000 ≤ p → p%6 = 5 →
  ∃ k : ℕ, (step^[k] p)%6 ≠ 5

/-- Each finite excursion longer than the square-root time bound ends within
the prime-count budget for some modulus. -/
def H2 : Prop := ∀ p k : ℕ, p.Prime → 1000 ≤ p → p%6 = 5 →
  p.sqrt < k → (step^[k] p)%6 ≠ 5 → (∀ j < k, (step^[j] p)%6 = 5) →
  ∃ w : ℕ, 0 < w ∧ w < p ∧
    Nat.primeCounting' p + k*(w.totient*((p-1)/w+1)) < Nat.primeCounting ((p-1)^2)

theorem rank_nextPrime (x : ℕ) : Nat.primeCounting' (nextPrime x) = Nat.primeCounting' x := by
  apply Nat.le_antisymm _ (Nat.monotone_primeCounting' (OMA.R_oeis_a367479_R2.nextPrime_spec x).2)
  by_contra! h
  obtain ⟨q,⟨hx,hq⟩,hprime⟩ := Nat.exists_of_count_lt_count h
  exact hq.not_ge (Nat.sInf_le (show q ∈ {p : ℕ | p.Prime ∧ x ≤ p} from ⟨hprime,hx⟩))

/-- The prime-count increment in a square-root window, even when the next prime
lies well beyond the end of that window. The parameter p sets the square threshold. -/
theorem step_rank {p w q : ℕ} (hp : 3 ≤ p) (hw : 0 < w) (hwp : w < p)
    (hq : q.Prime) (hle : q ≤ (p-1)^2) :
    Nat.primeCounting' (step q) ≤ Nat.primeCounting' (max p q) +
      w.totient*((p-1)/w+1) := by
  have hs := OMA.R_oeis_a367479_R2.ceilSqrt_lt_of_le_sq hp hle
  have hmx : w < max p q := lt_of_lt_of_le hwp (le_max_left _ _)
  by_cases h : q%6 = 5
  · rw [step,if_pos h,rank_nextPrime]
    apply le_trans (Nat.monotone_primeCounting' (show q+ceilSqrt q ≤ max p q+(p-1) by
      have := le_max_right p q
      omega))
    exact Nat.primeCounting'_add_le (Nat.ne_of_gt hw) hmx _
  · rw [step,if_neg h]
    have hv := (OMA.R_oeis_a367479_R2.prevPrime_spec (OMA.R_oeis_a367479_R2.ceilSqrt_ge_two hq)).2
    have hm : prevPrime (ceilSqrt q) ≤ max p q := le_trans (by omega : _ ≤ p) (le_max_left _ _)
    exact le_trans (Nat.monotone_primeCounting' hm) (Nat.le_add_right _ _)

theorem clipped_rank {p w : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (hw : 0 < w)
    (hwp : w < p) (k : ℕ) :
    Nat.primeCounting' (min (step^[k] p) ((p-1)^2+1)) ≤
      Nat.primeCounting' p + k*(w.totient*((p-1)/w+1)) := by
  induction k with
  | zero =>
    simpa using Nat.monotone_primeCounting' (min_le_left p ((p-1)^2+1))
  | succ k ih =>
    let q := step^[k] p
    let R := (p-1)^2
    let B := w.totient*((p-1)/w+1)
    change Nat.primeCounting' (min q (R+1)) ≤ Nat.primeCounting' p+k*B at ih
    rw [iterate_succ_apply']
    change Nat.primeCounting' (min (step q) (R+1)) ≤ Nat.primeCounting' p+(k+1)*B
    rw [Nat.succ_mul]
    by_cases h : q ≤ R
    · rw [min_eq_left (by omega)] at ih
      have hmq : Nat.primeCounting' (max p q) ≤ Nat.primeCounting' p+k*B := by
        rcases le_total p q with he | he
        · simpa [max_eq_right he] using ih
        · rw [max_eq_left he]; omega
      have hstep : Nat.primeCounting' (step q) ≤ Nat.primeCounting' (max p q)+B :=
        step_rank h3 hw hwp (OMA.R_oeis_a367479_R2.iterate_prime hp k) h
      exact le_trans (Nat.monotone_primeCounting' (min_le_left _ _)) (by omega)
    · rw [min_eq_right (by omega)] at ih
      exact le_trans (Nat.monotone_primeCounting' (min_le_right _ _)) (by omega)

theorem crossing_cost {p w : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (hw : 0 < w)
    (hwp : w < p) {k : ℕ} (hcross : (p-1)^2 < step^[k] p) :
    Nat.primeCounting ((p-1)^2) ≤ Nat.primeCounting' p + k*(w.totient*((p-1)/w+1)) := by
  have h := clipped_rank hp h3 hw hwp k
  rwa [min_eq_right (by omega)] at h

/-- A completely explicit real bound, valid for every orbit crossing, with any
positive modulus w smaller than the starting prime. -/
theorem crossing_log_bound {p w : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (hw : 0 < w)
    (hwp : w < p) {k : ℕ} (hcross : (p-1)^2 < step^[k] p) :
    (((p-1)^2 : ℕ) : ℝ)*Real.log 2 - Real.log (((p-1)^2 : ℕ)+1 : ℝ) ≤
      (Nat.primeCounting' p + k*(w.totient*((p-1)/w+1)) : ℕ) * Real.log (((p-1)^2 : ℕ) : ℝ) := by
  let R := (p-1)^2
  have hx : 1 < p-1 := by omega
  have hR : 1 < R := one_lt_pow₀ hx (by decide : (2 : ℕ) ≠ 0)
  have hlog : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast hR)
  have hc := (div_le_iff₀ hlog).mp (Chebyshev.pi_ge R)
  apply hc.trans
  apply mul_le_mul_of_nonneg_right _ hlog.le
  exact_mod_cast crossing_cost hp h3 hw hwp hcross

/-- Exhausting even the modulus-two budget takes order p/log(p) steps.
Any b with p ≤ 2^b gives an entirely integral lower bound. -/
theorem binary_budget {p k b : ℕ} (h3 : 3 ≤ p) (hb : p ≤ 2^b)
    (hcost : Nat.primeCounting ((p-1)^2) ≤ Nat.primeCounting' p +
      k*((2 : ℕ).totient*((p-1)/2+1))) : p-1 ≤ 2*b*(k+2) := by
  let d := p-1
  let R := d^2
  have hd : 1 < d := by dsimp [d]; omega
  have hr : 1 < R := one_lt_pow₀ hd (by decide : (2 : ℕ) ≠ 0)
  have hRpos : 0 < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have lr := (div_le_iff₀ (Real.log_pos (by exact_mod_cast hr : (1 : ℝ) < R))).mp
    (Chebyshev.pi_ge R)
  have hprime : Nat.primeCounting' p ≤ p := Nat.count_le Nat.Prime
  have hd2 : d/2+1 ≤ d := by omega
  have hu : Nat.primeCounting R + 1 ≤ d*(k+2) := by
    have hm := Nat.mul_le_mul_left k hd2
    change Nat.primeCounting R ≤ Nat.primeCounting' p + k*((2 : ℕ).totient*(d/2+1)) at hcost
    norm_num at hcost
    have hp : p ≤ d+1 := by dsimp [d]; omega
    nlinarith
  have hpow : R+1 ≤ (2^b)^2 := by
    have h : d+1 = p := by dsimp [d]; omega
    change d^2+1 ≤ _
    calc d^2+1 ≤ (d+1)^2 := by nlinarith
         _ = p^2 := by rw [h]
         _ ≤ (2^b)^2 := Nat.pow_le_pow_left hb _
  have hlog : Real.log ((R : ℝ)+1) ≤ (2*(b : ℝ))*Real.log 2 := by
    have he : (R : ℝ)+1 ≤ ((2 : ℝ)^b)^2 := by exact_mod_cast hpow
    have he' := Real.log_le_log (by positivity) he
    rw [Real.log_pow,Real.log_pow] at he'
    convert he' using 1
    push_cast
    ring
  have hlogR : Real.log R ≤ (2*(b : ℝ))*Real.log 2 :=
    (Real.log_le_log hRpos (by linarith : (R : ℝ) ≤ R+1)).trans hlog
  have hL : 0 ≤ 2*(b : ℝ)*Real.log 2 := by positivity
  have num : (R : ℝ)*Real.log 2 ≤ (d*(k+2) : ℕ)*(2*(b : ℝ)*Real.log 2) := by
    calc (R : ℝ)*Real.log 2 ≤ Nat.primeCounting R*Real.log R + Real.log ((R : ℝ)+1) := by linarith
         _ ≤ Nat.primeCounting R*(2*(b : ℝ)*Real.log 2) + (2*(b : ℝ)*Real.log 2) :=
           add_le_add (mul_le_mul_of_nonneg_left hlogR (by positivity)) hlog
         _ = ((Nat.primeCounting R+1 : ℕ) : ℝ)*(2*(b : ℝ)*Real.log 2) := by push_cast; ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hu) hL
  have nd : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hc : (d : ℝ) * (d*Real.log 2) ≤ (2*(b : ℝ)*(k+2))*(d*Real.log 2) := by
    dsimp [R] at num
    push_cast at num
    nlinarith only [num]
  have small := (mul_le_mul_iff_left₀ (show (0:ℝ) < d*Real.log 2 by positivity)).mp hc
  exact_mod_cast small

theorem binary_crossing {p k b : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (hb : p ≤ 2^b)
    (hc : (p-1)^2 < step^[k] p) : p-1 ≤ 2*b*(k+2) :=
  binary_budget h3 hb (crossing_cost hp h3 (by decide : 0 < 2) (by omega) hc)

private theorem dyadic_estimate (m : ℕ) (hm : 10 ≤ m) : (2*(m+1)+4)^2 ≤ 2^m := by
  induction m,hm using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [pow_succ 2 j]
    exact le_trans (by nlinarith : (2*(j+1+1)+4)^2 ≤ (2*(j+1)+4)^2*2)
      (Nat.mul_le_mul_right 2 ih)

theorem sqrt_time_budget {p k : ℕ} (hp : 1000 ≤ p) (hk : k ≤ p.sqrt) :
    Nat.primeCounting' p + k*((2 : ℕ).totient*((p-1)/2+1)) < Nat.primeCounting ((p-1)^2) := by
  have ex : ∃ b : ℕ, p ≤ 2^b ∧ (2*b+4)^2 ≤ p := by
    by_cases h : p < 1024
    · exact ⟨10,by norm_num; omega,by norm_num; omega⟩
    · have hz : p ≠ 0 := by omega
      have hj : 10 ≤ p.log2 := (Nat.le_log2 hz).mpr (by norm_num; omega)
      exact ⟨p.log2+1,Nat.lt_log2_self.le,(dyadic_estimate _ hj).trans (Nat.log2_self_le hz)⟩
  obtain ⟨b,hb,hs⟩ := ex
  have hbs : 2*b+4 ≤ p.sqrt := Nat.le_sqrt.mpr (by simpa [pow_two] using hs)
  have hss := Nat.sqrt_le p
  have a := Nat.mul_le_mul_right (p.sqrt+2) hbs
  have c := Nat.mul_le_mul_left (2*b) (Nat.add_le_add_right hk 2)
  by_contra! hcost
  have bad := binary_budget (by omega : 3 ≤ p) hb hcost
  have pred : p-1+1 = p := by omega
  nlinarith

/-- Every orbit remains below the square threshold for its first floor(sqrt(p)) steps. -/
theorem short_orbit_bound {p k : ℕ} (hp : p.Prime) (hlarge : 1000 ≤ p) (hk : k ≤ p.sqrt) :
    step^[k] p ≤ (p-1)^2 := by
  by_contra! hc
  exact (sqrt_time_budget hlarge hk).not_ge
    (crossing_cost hp (by omega) (by decide : 0 < 2) (by omega) hc)


theorem main : H1 → H2 → OMA.R_oeis_a367479_R2.H1 := by
  intro h1 h2 p hp hlarge hres
  let ex := h1 p hp hlarge hres
  let k := Nat.find ex
  have hstop : (step^[k] p)%6 ≠ 5 := Nat.find_spec ex
  have first (j : ℕ) (hj : j < k) : (step^[j] p)%6 = 5 := by
    by_contra he
    exact (Nat.not_le_of_lt hj) (Nat.find_min' ex he)
  refine ⟨k,hstop,?_⟩
  by_cases hs : k ≤ p.sqrt
  · exact short_orbit_bound hp hlarge hs
  obtain ⟨w,hw,hwp,hr⟩ := h2 p k hp hlarge hres (by omega) hstop first
  by_contra! hcross
  exact hr.not_ge (crossing_cost hp (by omega) hw hwp hcross)

end OMA.R_oeis_a367479_R2_H1_R1

