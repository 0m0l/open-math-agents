import OMAStatements.S_arxiv_2005_03619

-- Problem: arxiv-2005.03619
-- Upstream: formal-conjectures :0 (declaration OMA.S_arxiv_2005_03619.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace A2005_03619

def pent (k : ℕ) : ℕ := k * (3*k+1) / 2

def count (u : ℕ) : ℕ := 1 + u*(u+9)/30

def shifted (s n : ℕ) : ℤ := if s ≤ n then (count (n-s) : ℤ) else 0

def digit (j n : ℕ) : ℤ := shifted (pent j) n - shifted (pent j + 2*j+1) n

def tailValue (k : ℕ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | d+1, n => digit k n - tailValue (k+1) d n

def alternating (k n : ℕ) : ℤ :=
  ∑ j ∈ Finset.Ico k (n+1), (-1:ℤ)^(j-k) * digit j n

theorem pent_succ (j : ℕ) : pent (j+1) = pent j + 3*j+2 := by
  unfold pent
  rw [show (j+1)*(3*(j+1)+1) = j*(3*j+1)+(3*j+2)*2 by ring]
  omega

theorem pent_twice (j : ℕ) : 2*pent j = j*(3*j+1) := by
  induction j with
  | zero => decide
  | succ j ih => rw [pent_succ]; nlinarith

theorem pent_mono : Monotone pent :=
  monotone_nat_of_le_succ (by intro j; rw [pent_succ]; omega)

theorem pent_ge (j : ℕ) : j ≤ pent j := by
  induction j with
  | zero => decide
  | succ j ih => rw [pent_succ]; omega

theorem pent_window (n : ℕ) : ∃ t, pent t ≤ n ∧ n < pent (t+1) := by
  induction n with
  | zero => exact ⟨0, by decide, by decide⟩
  | succ n ih =>
    obtain ⟨t, ht, hu⟩ := ih
    by_cases h : n+1 < pent (t+1)
    · exact ⟨t, by omega, h⟩
    · exact ⟨t+1, by omega, by rw [pent_succ (t+1)]; omega⟩

theorem digit_nonneg (j n : ℕ) : 0 ≤ digit j n := by
  unfold digit shifted
  split_ifs with h1 h2 h3
  · have hc : count (n-(pent j+2*j+1)) ≤ count (n-pent j) := by
      unfold count
      gcongr <;> omega
    exact sub_nonneg.mpr (by exact_mod_cast hc)
  · simp
  · omega
  · simp

theorem digit_zero (j n : ℕ) (h : n < pent j) : digit j n = 0 := by
  simp [digit, shifted, show ¬pent j ≤ n by omega,
    show ¬pent j + 2*j+1 ≤ n by omega]

private def corr (u : ℕ) : ℤ := 30 - ((u*(u+9)%30 : ℕ) : ℤ)

private theorem corr_bounds (u : ℕ) : 1 ≤ corr u ∧ corr u ≤ 30 := by
  unfold corr
  omega

private theorem count_formula (u : ℕ) :
    30*(count u:ℤ) = (u:ℤ)^2+9*u+corr u := by
  have h := Nat.mod_add_div (u*(u+9)) 30
  have hh := congrArg (fun a : ℕ => (a:ℤ)) h
  unfold count corr
  push_cast at hh ⊢
  nlinarith

private def g (j n : ℕ) : ℤ := (j:ℤ)*(2*n+11-3*(j:ℤ)^2)

private theorem digit_identity (j n : ℕ) (h : pent j+2*j+1 ≤ n) :
    30*digit j n = g j n + g (j+1) n +
      (corr (n-pent j) - corr (n-(pent j+2*j+1))) := by
  have ha : pent j ≤ n := by omega
  have hp : 2*(pent j:ℤ) = (j:ℤ)*(3*j+1) := by exact_mod_cast pent_twice j
  have c1 := count_formula (n - pent j)
  have c2 := count_formula (n - (pent j+2*j+1))
  rw [Nat.cast_sub ha] at c1
  rw [Nat.cast_sub h] at c2
  simp only [digit, shifted, if_pos ha, if_pos h, g]
  push_cast at c2 ⊢
  linear_combination c1 - c2 - (2*(j:ℤ)+1)*hp

private theorem digit_error (j n : ℕ) (h : pent j+2*j+1 ≤ n) :
    |30*digit j n - g j n - g (j+1) n| ≤ 29 := by
  rw [digit_identity j n h, abs_le]
  have h1 := corr_bounds (n-pent j)
  have h2 := corr_bounds (n-(pent j+2*j+1))
  omega

private theorem boundary_bound (t h : ℕ) (ht : 30 ≤ t) (hh : h ≤ 3*t+1) :
    |30*digit t (pent t+h) - g t (pent t+h)| ≤ 2*(t:ℤ)^2+2*t+21 := by
  have hp : 2*(pent t:ℤ) = (t:ℤ)*(3*t+1) := by exact_mod_cast pent_twice t
  have ht' : (30:ℤ) ≤ t := by exact_mod_cast ht
  have hh' : (h:ℤ) ≤ 3*t+1 := by exact_mod_cast hh
  have hg : g t (pent t+h) = (t:ℤ)*(t+2*h+11) := by
    unfold g
    push_cast
    linear_combination (t:ℤ)*hp
  by_cases small : h ≤ 2*t
  · have hs : (h:ℤ) ≤ 2*t := by exact_mod_cast small
    have hd : digit t (pent t+h) = (count h:ℤ) := by
      simp [digit, shifted, show ¬pent t+2*t+1 ≤ pent t+h by omega]
    rw [hd, hg, count_formula, abs_le]
    have hc := corr_bounds h
    constructor
    · nlinarith [sq_nonneg (2*((h:ℤ)-t)+9)]
    · nlinarith [mul_nonneg (show 0 ≤ (h:ℤ) by positivity)
          (show 0 ≤ (2:ℤ)*t-h by omega),
          mul_nonneg (show 0 ≤ (t:ℤ)-30 by omega) (show 0 ≤ (t:ℤ) by positivity)]
  · have hs : 2*(t:ℤ)+1 ≤ h := by omega
    have hid := digit_identity t (pent t+h) (by omega)
    have hg' : g (t+1) (pent t+h) = ((t:ℤ)+1)*(2*h-5*t+8) := by
      unfold g
      push_cast
      linear_combination ((t:ℤ)+1)*hp
    rw [hid, hg', abs_le]
    have hc1 := corr_bounds (pent t+h-pent t)
    have hc2 := corr_bounds (pent t+h-(pent t+2*t+1))
    have hl : -(t:ℤ)+10 ≤ 2*h-5*t+8 := by omega
    have hu : (2:ℤ)*h-5*t+8 ≤ t+10 := by omega
    have hmult := mul_nonneg (show 0 ≤ (t:ℤ)-30 by omega) (show 0 ≤ (t:ℤ) by positivity)
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ (t:ℤ)+1 by positivity)]
    · nlinarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ (t:ℤ)+1 by positivity)]

private theorem g_lower (t h k : ℕ) (hk : 1 ≤ k) (hkt : k < t) :
    3*(t:ℤ)^2+t+8 ≤ g k (pent t+h) := by
  have hp : 2*(pent t:ℤ) = (t:ℤ)*(3*t+1) := by exact_mod_cast pent_twice t
  have hkt' : (k:ℤ)+1 ≤ t := by omega
  have hk' : (1:ℤ) ≤ k := by omega
  have hs : (k:ℤ)^2+k+1 ≤ (t:ℤ)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ (t:ℤ)-k-1 by omega)
                            (show 0 ≤ (t:ℤ)+k+1 by positivity)]
  have hpos : 0 ≤ (2:ℤ)*(pent t+h)+11-3*((k:ℤ)^2+k+1) := by nlinarith
  have hlo := mul_nonneg (show 0 ≤ (k:ℤ)-1 by omega) hpos
  unfold g
  push_cast
  nlinarith

private theorem tail_bound (d k t h : ℕ) (hd : k+d=t) (ht : 30 ≤ t) (hh : h ≤ 3*t+1) :
    |30*tailValue k (d+1) (pent t+h)-g k (pent t+h)| ≤
       2*(t:ℤ)^2+2*t+21+29*d := by
  induction d generalizing k with
  | zero =>
    simp only [Nat.add_zero] at hd
    subst k
    simpa [tailValue] using boundary_bound t h ht hh
  | succ d ih =>
    have hk : k+1 ≤ t := by omega
    have hf : pent k+2*k+1 ≤ pent t+h := by
      have hx := pent_mono hk
      rw [pent_succ] at hx
      omega
    have he := digit_error k (pent t+h) hf
    have hv := ih (k+1) (by omega)
    rw [abs_le] at he hv ⊢
    rw [tailValue]
    push_cast
    constructor <;> linarith [he.1,he.2,hv.1,hv.2]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
private theorem small_certificate (t : Fin 30) :
    ∀ h : Fin (3*t.val+2), ∀ k : Fin t.val,
      0 ≤ tailValue (k.val+1) (t.val-k.val) (pent t.val+h.val) := by
  fin_cases t <;> decide +kernel

private theorem tail_window_nonneg (k t h : ℕ) (hk : 1 ≤ k) (hkt : k ≤ t)
    (hh : h ≤ 3*t+1) : 0 ≤ tailValue k (t+1-k) (pent t+h) := by
  by_cases eq : k = t
  · subst k
    simpa [show t+1-t=1 by omega, tailValue] using digit_nonneg t (pent t+h)
  by_cases ht : t < 30
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    have hx := small_certificate ⟨t,ht⟩ ⟨h,by change h < 3*t+2; omega⟩
        ⟨j,by change j < t; omega⟩
    simpa [show t+1-(j+1) = t-j by omega] using hx
  · have hb := tail_bound (t-k) k t h (by omega) (by omega) hh
    have hg := g_lower t h k hk (by omega)
    have ht' : 30 ≤ (t:ℤ) := by omega
    have hk' : 1 ≤ (k:ℤ) := by omega
    rw [abs_le] at hb
    rw [Nat.cast_sub hkt] at hb
    rw [show t+1-k = t-k+1 by omega]
    nlinarith [hb.1, mul_nonneg (show 0 ≤ (t:ℤ)-30 by omega)
                                 (show 0 ≤ (t:ℤ) by positivity)]

private theorem tail_sum (d k n : ℕ) : tailValue k d n =
    ∑ j ∈ Finset.Ico k (k+d), (-1:ℤ)^(j-k) * digit j n := by
  induction d generalizing k with
  | zero => simp [tailValue]
  | succ d ih =>
    rw [tailValue, ih (k+1), show k+(d+1)=k+1+d by omega]
    rw [← Finset.insert_Ico_add_one_left_eq_Ico (show k < k+1+d by omega)]
    rw [Finset.sum_insert (by simp)]
    simp only [Nat.sub_self, pow_zero, one_mul]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := (Finset.mem_Ico.mp hj).1
    rw [show j-k = (j-(k+1))+1 by omega, pow_succ]
    ring

theorem alternating_nonneg (k n : ℕ) (hk : 1 ≤ k) : 0 ≤ alternating k n := by
  obtain ⟨t, ht, hu⟩ := pent_window n
  unfold alternating
  by_cases hkt : k ≤ t
  · have htn : t ≤ n := le_trans (pent_ge t) ht
    have hh : n-pent t ≤ 3*t+1 := by rw [pent_succ] at hu; omega
    have hw := tail_window_nonneg k t (n-pent t) hk hkt hh
    rw [show pent t+(n-pent t)=n by omega, tail_sum,
        show k+(t+1-k)=t+1 by omega] at hw
    have ext : (∑ j ∈ Finset.Ico k (n+1), (-1:ℤ)^(j-k) * digit j n) =
          ∑ j ∈ Finset.Ico k (t+1), (-1:ℤ)^(j-k) * digit j n := by
      symm
      apply Finset.sum_subset
      · apply Finset.Ico_subset_Ico <;> omega
      · intro j hj hnot
        have h1 := Finset.mem_Ico.mp hj
        have h2 : t+1 ≤ j := by
          by_contra! q
          exact hnot (Finset.mem_Ico.mpr ⟨h1.1,q⟩)
        simp [digit_zero j n (lt_of_lt_of_le hu (pent_mono h2))]
    rwa [ext]
  · have hz : (∑ j ∈ Finset.Ico k (n+1), (-1:ℤ)^(j-k) * digit j n)=0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have h1 := (Finset.mem_Ico.mp hj).1
      simp [digit_zero j n (lt_of_lt_of_le hu (pent_mono (by omega)))]
    simp [hz]

open PowerSeries

noncomputable def three : PowerSeries ℚ := PowerSeries.mk (fun n => (count n : ℚ))

theorem count_period (n : ℕ) : count (n+15) = count n + n+12 := by
  unfold count
  rw [show (n+15)*(n+15+9) = n*(n+9)+(n+12)*30 by ring]
  omega

private def differences (n : ℕ) : ℤ :=
  (count (n+9):ℤ) - count (n+8) - count (n+6) - count (n+4) +
    count (n+5) + count (n+3) + count (n+1) - count n

private theorem differences_period (n : ℕ) : differences (n+15) = differences n := by
  unfold differences
  simp only [show n+15+9=n+9+15 by omega,
    show n+15+8=n+8+15 by omega,
    show n+15+6=n+6+15 by omega,
    show n+15+4=n+4+15 by omega,
    show n+15+5=n+5+15 by omega,
    show n+15+3=n+3+15 by omega,
    show n+15+1=n+1+15 by omega, count_period]
  push_cast
  ring

private theorem differences_zero (n : ℕ) : differences n = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 15
    · interval_cases n <;> decide
    · rw [show n = (n-15)+15 by omega, differences_period]
      exact ih _ (by omega)

theorem three_inv :
    (1-X)*(1-X^3)*(1-X^5)*three = (1 : PowerSeries ℚ) := by
  have he : (1-X)*(1-X^3)*(1-X^5)*three =
      three-X^1*three-X^3*three-X^5*three+X^4*three+X^6*three+X^8*three-X^9*three := by ring
  rw [he]
  ext n
  simp only [map_add, map_sub, coeff_X_pow_mul', three, coeff_mk, coeff_one]
  by_cases hn : n < 9
  · interval_cases n <;> norm_num [count]
  · obtain ⟨a, rfl⟩ : ∃ a, n=a+9 := ⟨n-9, by omega⟩
    simp only [if_pos (show 1 ≤ a+9 by omega),
      if_pos (show 3 ≤ a+9 by omega),
      if_pos (show 5 ≤ a+9 by omega),
      if_pos (show 4 ≤ a+9 by omega),
      if_pos (show 6 ≤ a+9 by omega),
      if_pos (show 8 ≤ a+9 by omega),
      if_pos (show 9 ≤ a+9 by omega),
      if_neg (show a+9 ≠ 0 by omega),
      show a+9-1=a+8 by omega,
      show a+9-3=a+6 by omega,
      show a+9-5=a+4 by omega,
      show a+9-4=a+5 by omega,
      show a+9-6=a+3 by omega,
      show a+9-8=a+1 by omega,
      show a+9-9=a by omega]
    have hz := congrArg (fun z : ℤ => (z : ℚ)) (differences_zero a)
    simpa only [differences, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_zero] using hz

theorem coeff_three_shift (s n : ℕ) :
    PowerSeries.coeff n ((X : PowerSeries ℚ)^s*three) = (shifted s n : ℚ) := by
  by_cases hs : s ≤ n <;> simp [coeff_X_pow_mul', three, shifted, hs]

end A2005_03619

namespace A2005_03619
open PowerSeries Finset
open OMA.S_arxiv_2005_03619

abbrev Series := PowerSeries ℚ
noncomputable abbrev cutIdeal (m : ℕ) := Ideal.span ({(X : Series) ^ (m+1)} : Set Series)
abbrev Cut (m : ℕ) := Series ⧸ cutIdeal m
noncomputable abbrev proj (m : ℕ) := Ideal.Quotient.mk (cutIdeal m)
noncomputable def x (m : ℕ) : Cut m := proj m X
noncomputable def v (m i : ℕ) : Cut m := proj m ((1 - (X : Series)^i)⁻¹)
noncomputable def u (m n : ℕ) : Cut m := proj m (qpochInv n)

theorem power_zero (m e : ℕ) (h : m < e) : (x m)^e = 0 := by
  unfold x
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact pow_dvd_pow _ h

theorem coeff_agree (m : ℕ) {a b : Series} (h : proj m a = proj m b) :
    coeff m a = coeff m b := by
  have h' := Ideal.Quotient.eq.mp h
  have hd : (X : Series)^(m+1) ∣ a-b := Ideal.mem_span_singleton.mp h'
  have hc := PowerSeries.X_pow_dvd_iff.mp hd m (by omega)
  simpa using sub_eq_zero.mp (by simpa only [map_sub] using hc)

theorem v_cancel (m i : ℕ) (h : 0 < i) : (1 - (x m)^i) * v m i = 1 := by
  have hz : constantCoeff (1 - (X : Series)^i) ≠ 0 := by simp [Nat.ne_of_gt h]
  simpa [x, v] using congrArg (proj m) (PowerSeries.mul_inv_cancel _ hz)

theorem u_zero (m : ℕ) : u m 0 = 1 := by simp [u,qpochInv]
theorem u_succ (m n : ℕ) : u m (n+1) = u m n * v m (n+1) := by
  simp [u,qpochInv,v,Finset.prod_Icc_succ_top]
theorem u_pred (m n : ℕ) : u m (n+1) * (1-(x m)^(n+1)) = u m n := by
  rw [u_succ, mul_assoc, mul_comm (v m _), v_cancel _ _ (by omega), mul_one]

noncomputable def weight (m b r : ℕ) := (x m)^(b*r) * u m r
noncomputable def seriesF (m b : ℕ) := ∑ r ∈ range (m+1), weight m b r

theorem sum_shift {R : Type*} [AddCommMonoid R] (m : ℕ) (f : ℕ → R)
    (h : f (m+1) = 0) : (∑ r ∈ range (m+1), f r) = f 0 + ∑ r ∈ range (m+1), f (r+1) := by
  have he := Finset.sum_range_succ' f (m+1)
  rw [Finset.sum_range_succ, h, add_zero] at he
  simpa [add_comm] using he

theorem weight_high (m b r : ℕ) (hb : 0 < b) (hr : m < r) : weight m b r = 0 := by
  rw [weight, power_zero, zero_mul]
  nlinarith

theorem seriesF_rec (m b : ℕ) (hb : 0 < b) :
    (1-(x m)^b) * seriesF m b = seriesF m (b+1) := by
  have hw (r : ℕ) : weight m b r - weight m (b+1) r =
      if r=0 then 0 else (x m)^b * weight m b (r-1) := by
    cases r with
    | zero => simp [weight]
    | succ r =>
      simp only [Nat.succ_ne_zero, if_false, Nat.succ_sub_one]
      simp only [weight, Nat.add_mul, one_mul, pow_add]
      rw [show b*(r+1)=b+b*r by ring, pow_add]
      rw [← u_pred m r]
      ring
  have ht : (x m)^b * weight m b m = 0 := by
    rw [weight, ← mul_assoc, ← pow_add, power_zero, zero_mul]
    nlinarith
  have hs : seriesF m b - seriesF m (b+1) = (x m)^b * seriesF m b := by
    unfold seriesF
    rw [← Finset.sum_sub_distrib, Finset.sum_range_succ']
    simp only [hw, if_pos, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, add_zero]
    rw [Finset.mul_sum, Finset.sum_range_succ]
    simp [ht]
  linear_combination hs

theorem normalizedF (m k : ℕ) : u m k * seriesF m (k+1) = seriesF m 1 := by
  induction k with
  | zero => simp [u_zero]
  | succ k ih =>
    rw [← seriesF_rec m (k+1) (by omega), ← mul_assoc, u_pred, ih]

theorem highF (m b : ℕ) (hb : m < b) : seriesF m b = 1 := by
  unfold seriesF
  rw [Finset.sum_range_succ']
  have hz (r : ℕ) : weight m b (r+1) = 0 := by
    rw [weight, power_zero, zero_mul]
    nlinarith
  simp only [hz, sum_const_zero, zero_add]
  simp [weight,u_zero]

theorem drop_gauss (m r K : ℕ) :
    u m (r+K) * (∏ i ∈ range K, (1-(x m)^(r+K-i))) = u m r := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.prod_range_succ']
    simp only [Nat.add_succ, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    rw [← ih]
    simp only [Nat.succ_eq_add_one]
    linear_combination (∏ i ∈ range K, (1-(x m)^(r+K-i))) * u_pred m (r+K)

noncomputable def term (m k r : ℕ) :=
  (x m)^(k.choose 2 + (k+1)*(k+r)) * u m r * v m (k+r) * u m (k-1)
noncomputable def rowS (m k : ℕ) := ∑ r ∈ range (m+1), term m k r

theorem term_eq (m k r : ℕ) (hk : 0 < k) :
    proj m ((X : Series)^(k.choose 2+(k+1)*(k+r)) * qpochInv (k+r) *
      gauss (k+r-1) (k-1)) = term m k r := by
  obtain ⟨K,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  simp only [gauss, map_mul, map_pow, map_prod, map_sub, map_one, Nat.succ_sub_one]
  rw [← map_prod (proj m) (fun i : ℕ => (1-(X : Series)^i)⁻¹) (Icc 1 K)]
  change (x m)^_ * u m (K+1+r) *
    ((∏ i ∈ range K, (1-(x m)^((K+1+r-1)-i))) * u m K) = _
  simp only [term, Nat.succ_sub_one]
  rw [show K+1+r-1=r+K by omega, show K+1+r=r+K+1 by omega, u_succ]
  simp only [Nat.succ_eq_add_one]
  linear_combination (x m)^((K+1).choose 2+(K+1+1)*(r+K+1)) * v m (r+K+1) * u m K * drop_gauss m r K

theorem term_high (m k r : ℕ) (hr : m < k+r) : term m k r = 0 := by
  unfold term
  rw [power_zero]
  · simp
  · nlinarith

theorem original_row (m k : ℕ) (hk : 0 < k) : proj m (S k m) = rowS m k := by
  unfold S rowS
  rw [map_sum, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp_rw [term_eq m k _ hk]
  apply Finset.sum_subset_zero_on_sdiff
  · apply Finset.range_mono
    omega
  · intro i hi
    simp only [mem_sdiff, mem_range] at hi
    exact term_high m k i (by omega)
  · simp

noncomputable def paired (m k r : ℕ) :=
  (x m)^(k.choose 2+(k+1)*k) * u m k * weight m (k+1) r *
    (1-(x m)^k+(x m)^(k+r))

theorem choose_step (k : ℕ) :
    (k+1).choose 2 + (k+2)*(k+1) = k.choose 2 + (k+1)*k + (3*k+2) := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right]
  ring

theorem pair_at_zero (m k : ℕ) (hk : 0 < k) : term m k 0 = paired m k 0 := by
  obtain ⟨K,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  simp [term, paired, weight, u_zero, u_succ, mul_comm, mul_assoc]

theorem pair_at_succ (m k r : ℕ) (hk : 0 < k) :
    term m k (r+1) + term m (k+1) r = paired m k (r+1) := by
  have h1 : u m (k-1) = u m k * (1-(x m)^k) := by
    obtain ⟨K,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    exact (u_pred m K).symm
  have e1 : k.choose 2+(k+1)*(k+(r+1)) =
      (k.choose 2+(k+1)*k)+(k+1)*(r+1) := by ring
  have e2 : (k+1).choose 2+(k+1+1)*(k+1+r) =
      ((k.choose 2+(k+1)*k)+(k+1)*(r+1))+(k+k+(r+1)) := by
    have h := choose_step k
    nlinarith
  have hz := v_cancel m (k+(r+1)) (by omega)
  rw [pow_add] at hz
  unfold term paired weight
  rw [e1,e2, show k+1+r=k+(r+1) by omega, h1, ← u_pred m r]
  simp only [Nat.add_sub_cancel,pow_add] at *
  linear_combination (x m)^(k.choose 2) * (x m)^((k+1)*k) * (x m)^((k+1)*(r+1)) *
    u m (r+1) * u m k * (1-(x m)^k+(x m)^k*(x m)^(r+1)) * hz

theorem rows_pair (m k : ℕ) (hk : 0 < k) :
    rowS m k + rowS m (k+1) =
      (x m)^(k.choose 2+(k+1)*k) * (1-(x m)^(2*k+1)) * seriesF m 1 := by
  have hadd : rowS m k + rowS m (k+1) = ∑ r ∈ range (m+1), paired m k r := by
    unfold rowS
    rw [Finset.sum_range_succ' (term m k), Finset.sum_range_succ (term m (k+1)),
      term_high m (k+1) m (by omega), add_zero, add_right_comm, ← Finset.sum_add_distrib,
      Finset.sum_range_succ' (paired m k), pair_at_zero m k hk]
    simp only [pair_at_succ m k _ hk]
  rw [hadd]
  have he (r : ℕ) : paired m k r =
      (x m)^(k.choose 2+(k+1)*k) * u m k *
       ((1-(x m)^k)*weight m (k+1) r+(x m)^k*weight m (k+2) r) := by
    simp only [paired, weight, show (k+2)*r=(k+1)*r+r by ring, pow_add]
    ring
  simp_rw [he]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  change _ * _ * ((1-_) * seriesF m (k+1) + _ * seriesF m (k+2)) = _
  rw [← seriesF_rec m (k+1) (by omega), ← normalizedF m k,
    show 2*k+1=k+(k+1) by omega, pow_add]
  ring

noncomputable def geom (i : ℕ) : Series := (1-X^i)⁻¹

theorem geom_cancel (i : ℕ) (hi : 0 < i) : (1-(X : Series)^i)*geom i = 1 := by
  apply PowerSeries.mul_inv_cancel
  simp [Nat.ne_of_gt hi]

theorem geom_nonneg (i : ℕ) (hi : 0 < i) (n : ℕ) : 0 ≤ coeff n (geom i) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h := congrArg (coeff n) (geom_cancel i hi)
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', coeff_one] at h
    by_cases hle : i ≤ n
    · rw [if_pos hle] at h
      have hh := ih (n-i) (by omega)
      split_ifs at h <;> linarith
    · rw [if_neg hle, sub_zero] at h
      split_ifs at h <;> linarith

noncomputable def odds (m t : ℕ) := ∏ j ∈ range t, v m (2*j+1)
noncomputable def rest (t : ℕ) : Series := ∏ j ∈ range t, geom (2*(j+3)+1)

theorem mul_nonneg_coeff {a b : Series} (ha : ∀ n, 0 ≤ coeff n a) (hb : ∀ n, 0 ≤ coeff n b) :
    ∀ n, 0 ≤ coeff n (a*b) := by
  intro n
  rw [coeff_mul]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (ha _) (hb _)

theorem rest_nonneg (t n : ℕ) : 0 ≤ coeff n (rest t) := by
  induction t generalizing n with
  | zero => simp [rest,coeff_one]; split <;> norm_num
  | succ t ih =>
    rw [rest, Finset.prod_range_succ]
    exact mul_nonneg_coeff ih (geom_nonneg _ (by omega)) n

theorem even_step (m t : ℕ) : proj m (E (t+1)) = proj m (E t)*(1-(x m)^(2*(t+1))) := by
  simp [E, Finset.prod_Icc_succ_top, x]

theorem separate_even (m t : ℕ) : proj m (E t)*u m (2*t) = odds m t := by
  induction t with
  | zero => simp [E,u_zero,odds]
  | succ t ih =>
    rw [even_step, show 2*(t+1)=2*t+1+1 by omega, u_succ m (2*t+1), u_succ m (2*t)]
    unfold odds at *
    rw [Finset.prod_range_succ, ← ih]
    linear_combination (proj m (E t)) * u m (2*t) * v m (2*t+1) * v_cancel m (2*t+1+1) (by omega)

theorem even_stable (m t : ℕ) : proj m (E (m+t)) = proj m (E m) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← Nat.add_assoc, even_step, power_zero m _ (by omega), sub_zero, mul_one, ih]

theorem full_odd (m : ℕ) : proj m (E m)*seriesF m 1 = odds m (m+3) := by
  have h := normalizedF m (2*(m+3))
  rw [highF _ _ (by omega), mul_one] at h
  rw [← h, ← even_stable m 3, separate_even]

theorem odds_rest (m t : ℕ) :
    odds m (t+3) = odds m 3 * proj m (rest t) := by
  induction t with
  | zero => simp [rest]
  | succ t ih =>
    change odds m ((t+3)+1) = _
    have ho : odds m ((t+3)+1) = odds m (t+3)*v m (2*(t+3)+1) := by
      unfold odds
      rw [Finset.prod_range_succ]
    rw [ho, ih]
    simp [rest, Finset.prod_range_succ, v, geom, mul_assoc]

noncomputable def positiveTail (k : ℕ) : Series := PowerSeries.mk fun n => (alternating k n : ℚ)

theorem alternating_step (k n : ℕ) :
    alternating k n + alternating (k+1) n = digit k n := by
  by_cases hk : k ≤ n
  · unfold alternating
    rw [Finset.sum_eq_sum_Ico_succ_bot (show k < n+1 by omega)]
    simp only [Nat.sub_self,pow_zero,one_mul,add_assoc]
    have hz : (∑ j ∈ Ico (k+1) (n+1), (-1:ℤ)^(j-k)*digit j n) +
        (∑ j ∈ Ico (k+1) (n+1), (-1:ℤ)^(j-(k+1))*digit j n) = 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro j hj
      have h := (Finset.mem_Ico.mp hj).1
      rw [show j-k=(j-(k+1))+1 by omega, pow_succ]
      ring
    linarith
  · have hz := digit_zero k n (lt_of_lt_of_le (by omega) (pent_ge k))
    simp [alternating, Finset.Ico_eq_empty_of_le (show n+1≤k by omega),
      Finset.Ico_eq_empty_of_le (show n+1≤k+1 by omega), hz]

theorem tail_step (k : ℕ) : positiveTail k + positiveTail (k+1) =
    ((X : Series)^(pent k) - X^(pent k+2*k+1)) * three := by
  ext n
  rw [sub_mul, map_sub, map_add, coeff_three_shift, coeff_three_shift]
  simp only [positiveTail, PowerSeries.coeff_mk]
  exact_mod_cast alternating_step k n

theorem tail_high (m k : ℕ) (hk : m < k) : proj m (positiveTail k) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply Ideal.mem_span_singleton.mpr
  apply PowerSeries.X_pow_dvd_iff.mpr
  intro n hn
  simp [positiveTail,alternating,Finset.Ico_eq_empty_of_le (show n+1≤k by omega)]

theorem base_pent (k : ℕ) : k.choose 2+(k+1)*k = pent k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pent_succ, ← ih]
    exact choose_step k

theorem odd_three (m : ℕ) (ht : (1-(X : Series))*(1-X^3)*(1-X^5)*three = 1) :
    odds m 3 = proj m three := by
  have h1 : (1-(X : Series))*geom 1=1 := by simpa using geom_cancel 1 (by decide)
  have hh : three = geom 1 * geom 3 * geom 5 := by
    calc
      three = three*((1-X)*geom 1)*((1-X^3)*geom 3)*((1-X^5)*geom 5) := by
        rw [h1,geom_cancel 3 (by decide),geom_cancel 5 (by decide)]; ring
      _ = ((1-X)*(1-X^3)*(1-X^5)*three)*(geom 1*geom 3*geom 5) := by ring
      _ = _ := by rw [ht,one_mul]
  rw [hh]
  simp [odds, Finset.prod_range_succ, v, geom]

theorem positive_relation (m k : ℕ) (hk : 0 < k)
    (ht : (1-(X : Series))*(1-X^3)*(1-X^5)*three = 1) :
    proj m (E m) * rowS m k = proj m (rest m * positiveTail k) := by
  by_cases hmk : m < k
  · rw [← original_row _ _ hk]
    simp [S, Finset.Icc_eq_empty_of_lt hmk, tail_high m k hmk]
  · have ih := positive_relation m (k+1) (by omega) ht
    have he : proj m (E m)*rowS m k + proj m (E m)*rowS m (k+1) =
        proj m (rest m*positiveTail k) + proj m (rest m*positiveTail (k+1)) := by
      calc
        _ = ((x m)^(pent k) - (x m)^(pent k+2*k+1)) * (proj m (E m)*seriesF m 1) := by
          rw [← mul_add, rows_pair _ _ hk, base_pent]
          simp only [pow_add]
          ring
        _ = proj m (rest m*(positiveTail k+positiveTail (k+1))) := by
          rw [full_odd, odds_rest, odd_three _ ht, tail_step]
          simp only [map_mul, map_sub, map_pow, x]
          ring
        _ = _ := by rw [mul_add,map_add]
    linear_combination he - ih
termination_by m+1-k
decreasing_by omega

theorem all_coefficients (ht : (1-(X : Series))*(1-X^3)*(1-X^5)*three = 1)
    (ha : ∀ k n : ℕ, 1 ≤ k → 0 ≤ alternating k n)
    (k : ℕ) (hk : 1 ≤ k) (m : ℕ) : 0 ≤ coeff m (E m*S k m) := by
  have he : proj m (E m*S k m) = proj m (rest m*positiveTail k) := by
    rw [map_mul, original_row _ _ hk, positive_relation _ _ hk ht, map_mul]
  rw [coeff_agree m he]
  apply mul_nonneg_coeff (rest_nonneg m)
  intro n
  simp only [positiveTail,PowerSeries.coeff_mk]
  exact_mod_cast ha k n hk

end A2005_03619

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_03619.main :=
  A2005_03619.all_coefficients A2005_03619.three_inv A2005_03619.alternating_nonneg
