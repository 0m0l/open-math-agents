import OMAStatements.S_oeis_a325695

/-!
For fixed u and v, the gaps between the parts give n = 3u + 2v + 6 + w
with w ≥ 0. The excluded equality gives n = 4u + 2v + 6.
Subtract the generating functions of these two counts and take the
coefficient of degree k + 10 to obtain the recurrence.
The fixed-u count follows the original proof of A325695.
-/

namespace OMA.P_a325695
open OMA.S_oeis_a325695 PowerSeries

def A' (n u : ℕ) : ℕ := (n - (3*u+5) + 1)/2
def B' (n u : ℕ) : ℕ := if n % 2 = 0 ∧ 4*u+6 ≤ n then 1 else 0

lemma allowed_iff (n u v : ℕ) :
    allowed n u v = true ↔ 3*u+2*v+5 < n ∧ n ≠ 4*u+2*v+6 := by
  simp only [allowed, decide_eq_true_eq]
  omega

lemma card_eq (n u : ℕ) :
    ((Finset.range (n+1)).filter (fun v => allowed n u v)).card + B' n u = A' n u := by
  unfold A' B'
  split_ifs with h
  · have hs : (Finset.range (n+1)).filter (fun v => allowed n u v) =
        (Finset.range ((n - (3*u+5) + 1)/2)).erase ((n - (4*u+6))/2) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase, allowed_iff]
      omega
    have hm : (n - (4*u+6))/2 ∈ Finset.range ((n - (3*u+5) + 1)/2) := by
      simp only [Finset.mem_range]; omega
    rw [hs, Finset.card_erase_of_mem hm, Finset.card_range]
    omega
  · have hs : (Finset.range (n+1)).filter (fun v => allowed n u v) =
        Finset.range ((n - (3*u+5) + 1)/2) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_range, allowed_iff]
      omega
    rw [hs, Finset.card_range, add_zero]

def layers (d : ℕ) (f : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ u ∈ Finset.range (n+1), if d*u ≤ n then f (n-d*u) else 0

private theorem layers_eq (d : ℕ) (f : ℕ → ℚ) (hd : 0 < d) (n : ℕ) :
    layers d f n = ∑ u ∈ Finset.range (n/d+1), f (n-d*u) := by
  have h : (Finset.range (n+1)).filter (fun u => d*u ≤ n) = Finset.range (n/d+1) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
      Nat.mul_comm d u, ← Nat.le_div_iff_mul_le hd]
    exact and_iff_right_of_imp (fun hu => hu.trans (Nat.div_le_self n d))
  rw [layers, ← Finset.sum_filter, h]

theorem layers_add (d : ℕ) (f : ℕ → ℚ) (hd : 0 < d) (n : ℕ) :
    layers d f (n+d) = f (n+d) + layers d f n := by
  rw [layers_eq d f hd, layers_eq d f hd, Nat.add_div_right n hd, Finset.sum_range_succ']
  simp only [Nat.mul_zero, Nat.sub_zero, Nat.mul_succ, Nat.add_sub_add_right]
  exact add_comm _ _

theorem layers_series (d : ℕ) (f : ℕ → ℚ) (hd : 0 < d) :
    (1 - PowerSeries.X^d) * mk (layers d f) = mk f := by
  apply PowerSeries.ext
  intro n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
  simp only [PowerSeries.coeff_mk]
  by_cases h : d ≤ n
  · have step := layers_add d f hd (n-d)
    rw [Nat.sub_add_cancel h] at step
    rw [if_pos h, step, add_sub_cancel_right]
  · rw [if_neg h, sub_zero, layers_eq d f hd, Nat.div_eq_of_lt (by omega)]
    simp

def fa (n : ℕ) : ℚ := (((n - 5 + 1) / 2 : ℕ) : ℚ)
def fb (n : ℕ) : ℚ := if n % 2 = 0 ∧ 6 ≤ n then 1 else 0

private lemma coeff_difference (f : ℕ → ℚ) (h n : ℕ) :
    coeff n ((1 - X ^ h) * mk f) = f n - (if h ≤ n then f (n - h) else 0) := by
  simp only [sub_mul, one_mul, map_sub, coeff_mk, coeff_X_pow_mul']

lemma fa_difference : (1 - X) * mk fa = mk fb := by
  ext n
  rw [← pow_one (X : PowerSeries ℚ), coeff_difference, coeff_mk]
  cases n with
  | zero => norm_num [fa, fb]
  | succ n =>
    rw [if_pos (by omega), Nat.succ_sub_one, sub_eq_iff_eq_add]
    unfold fa fb
    split_ifs <;> norm_cast <;> omega

lemma fb_series : (1 - X ^ 2) * mk fb = (X ^ 6 : PowerSeries ℚ) := by
  ext n
  rw [coeff_difference, coeff_X_pow]
  unfold fb
  split_ifs <;> norm_num <;> omega

lemma fa_series : ((1 - X) * (1 - X ^ 2)) * mk fa = (X ^ 6 : PowerSeries ℚ) := by
  rw [mul_comm (1 - X) (1 - X ^ 2), mul_assoc, fa_difference, fb_series]

lemma sorted_layers : series = mk (layers 3 fa) - mk (layers 4 fb) := by
  ext n
  simp only [map_sub, series, coeff_mk, term, Nat.cast_sum, layers,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro u _
  have ha : (A' n u : ℚ) = if 3*u ≤ n then fa (n-3*u) else 0 := by
    split_ifs <;> simp only [A', fa] <;> norm_cast
    omega
  have hb : (B' n u : ℚ) = if 4*u ≤ n then fb (n-4*u) else 0 := by
    unfold B' fb
    split_ifs <;> norm_num <;> omega
  rw [← ha, ← hb]
  exact eq_sub_of_add_eq (by exact_mod_cast card_eq n u)

lemma sorted_series :
    ((1-X)^3*(1+X)^2*(1+X^2)*(1+X+X^2))*series = (X^7*(1+X+2*X^2) : PowerSeries ℚ) := by
  let A := mk (layers 3 fa)
  let B := mk (layers 4 fb)
  have ha : ((1-X)*(1-X^2)*(1-X^3)) * A = X^6 := by
    rw [mul_assoc, show (1-X^3)*A = PowerSeries.mk fa from layers_series 3 fa (by decide),
      fa_series]
  have hb : ((1-X^2)*(1-X^4)) * B = X^6 := by
    rw [mul_assoc, show (1-X^4)*B = PowerSeries.mk fb from layers_series 4 fb (by decide),
      fb_series]
  rw [sorted_layers]
  change _ * (A - B) = _
  calc
    _ = (1+X)*(1+X^2) * (((1-X)*(1-X^2)*(1-X^3))*A) -
          (1-X^3) * (((1-X^2)*(1-X^4))*B) := by ring
    _ = _ := by rw [ha, hb]; ring

/-- Extract the coefficient of degree `k + 10` from the generating function identity. -/
theorem recurrence_of_series (f : ℕ → ℕ)
    (h : ((1-X)^3 * (1+X)^2 * (1+X^2) * (1+X+X^2)) *
      mk (fun n => (f n : ℚ)) = X^7 * (1+X+2*X^2)) :
    ∀ k : ℕ, f (k+10) + f (k+5) + f (k+4) + f (k+3) =
      f (k+8) + f (k+7) + f (k+6) + f (k+1) := by
  let G : PowerSeries ℚ := mk (fun n => (f n : ℚ))
  change _ * G = _ at h
  have expanded : G + X^5*G + X^6*G + X^7*G =
      X^2*G + X^3*G + X^4*G + X^9*G +
      (X^7 + X^8 + (2 : ℕ) • X^9) := by
    simp only [nsmul_eq_mul]
    linear_combination h
  intro k
  have hc := congrArg (coeff (R := ℚ) (k+10)) expanded
  simp only [map_add, map_nsmul] at hc
  simp (disch := omega) [coeff_X_pow_mul', Nat.add_sub_assoc, G] at hc
  exact_mod_cast hc

end OMA.P_a325695

theorem OMA.solution : type_of% @OMA.S_oeis_a325695.main :=
  ⟨OMA.P_a325695.recurrence_of_series OMA.S_oeis_a325695.term OMA.P_a325695.sorted_series,
    OMA.P_a325695.sorted_series⟩
