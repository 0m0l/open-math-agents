import OMAReductions.R_Erdos542_erdos_542_variants_only_two_R2_H1_R1_H2_R1
import Mathlib

-- Agent: claude
-- Model: claude-opus-5-6

/-!
The sum over the fixed pool without the condition on p is called T n.
Passing from n to n + 6 changes T by an explicit rational function, bounded by
(3/4) (1/n - 1/(n+6)) in absolute value. So T n + 3/(4n) decreases and T n - 3/(4n)
increases along steps of 6, and six base values give 4/11 ≤ T n ≤ 10/11.
For p = 7 the omitted multiples of 7 are exactly (1/7) T (n/7).
-/

namespace E542Pool

private theorem up0 (t : ℚ) (ht : 0 ≤ t) :
    0 ≤ 3/4*(1/(6*t+12)-1/(6*t+18)) - (1/(6*t+13)+1/(6*t+15)+1/(6*t+17)-(1/(2*t+5)+1/(2*t+6))/2) := by
  have h : 3/4*(1/(6*t+12)-1/(6*t+18)) - (1/(6*t+13)+1/(6*t+15)+1/(6*t+17)-(1/(2*t+5)+1/(2*t+6))/2) =
      (150660*t^0 + 229284*t^1 + 130968*t^2 + 33264*t^3 + 3168*t^4) /
      (4*((6*t+12)*(6*t+18)*(6*t+13)*(6*t+15)*(6*t+17)*(2*t+5)*(2*t+6))) := by
    field_simp
    ring
  rw [h]
  positivity

private theorem lo0 (t : ℚ) (ht : 0 ≤ t) :
    0 ≤ 3/4*(1/(6*t+12)-1/(6*t+18)) + (1/(6*t+13)+1/(6*t+15)+1/(6*t+17)-(1/(2*t+5)+1/(2*t+6))/2) := by
  have h : 3/4*(1/(6*t+12)-1/(6*t+18)) + (1/(6*t+13)+1/(6*t+15)+1/(6*t+17)-(1/(2*t+5)+1/(2*t+6))/2) =
      (3429540*t^0 + 6744276*t^1 + 5284584*t^2 + 2062800*t^3 + 401184*t^4 + 31104*t^5) /
      (4*((6*t+12)*(6*t+18)*(6*t+13)*(6*t+15)*(6*t+17)*(2*t+5)*(2*t+6))) := by
    field_simp
    ring
  rw [h]
  positivity

private theorem up1 (t : ℚ) (ht : 0 ≤ t) :
    0 ≤ 3/4*(1/(6*t+13)-1/(6*t+19)) - (1/(6*t+15)+1/(6*t+17)+1/(6*t+19)-(1/(2*t+5)+1/(2*t+6))/2) := by
  have h : 3/4*(1/(6*t+13)-1/(6*t+19)) - (1/(6*t+15)+1/(6*t+17)+1/(6*t+19)-(1/(2*t+5)+1/(2*t+6))/2) =
      (3364710*t^0 + 6109624*t^1 + 4426336*t^2 + 1599456*t^3 + 288288*t^4 + 20736*t^5) /
      (4*((6*t+13)*(6*t+19)*(6*t+15)*(6*t+17)*(6*t+19)*(2*t+5)*(2*t+6))) := by
    field_simp
    ring
  rw [h]
  positivity

private theorem lo1 (t : ℚ) (ht : 0 ≤ t) :
    0 ≤ 3/4*(1/(6*t+13)-1/(6*t+19)) + (1/(6*t+15)+1/(6*t+17)+1/(6*t+19)-(1/(2*t+5)+1/(2*t+6))/2) := by
  have h : 3/4*(1/(6*t+13)-1/(6*t+19)) + (1/(6*t+15)+1/(6*t+17)+1/(6*t+19)-(1/(2*t+5)+1/(2*t+6))/2) =
      (1867890*t^0 + 3319856*t^1 + 2355200*t^2 + 833568*t^3 + 147168*t^4 + 10368*t^5) /
      (4*((6*t+13)*(6*t+19)*(6*t+15)*(6*t+17)*(6*t+19)*(2*t+5)*(2*t+6))) := by
    field_simp
    ring
  rw [h]
  positivity

private theorem up2 (t : ℚ) (ht : 0 ≤ t) :
    0 ≤ 3/4*(1/(6*t+14)-1/(6*t+20)) - (1/(6*t+15)+1/(6*t+17)+1/(6*t+19)-(1/(2*t+5)+1/(2*t+6))/2) := by
  have h : 3/4*(1/(6*t+14)-1/(6*t+20)) - (1/(6*t+15)+1/(6*t+17)+1/(6*t+19)-(1/(2*t+5)+1/(2*t+6))/2) =
      (3464700*t^0 + 6254620*t^1 + 4505176*t^2 + 1618512*t^3 + 290016*t^4 + 20736*t^5) /
      (4*((6*t+14)*(6*t+20)*(6*t+15)*(6*t+17)*(6*t+19)*(2*t+5)*(2*t+6))) := by
    field_simp
    ring
  rw [h]
  positivity

private theorem lo2 (t : ℚ) (ht : 0 ≤ t) :
    0 ≤ 3/4*(1/(6*t+14)-1/(6*t+20)) + (1/(6*t+15)+1/(6*t+17)+1/(6*t+19)-(1/(2*t+5)+1/(2*t+6))/2) := by
  have h : 3/4*(1/(6*t+14)-1/(6*t+20)) + (1/(6*t+15)+1/(6*t+17)+1/(6*t+19)-(1/(2*t+5)+1/(2*t+6))/2) =
      (1767900*t^0 + 3174860*t^1 + 2276360*t^2 + 814512*t^3 + 145440*t^4 + 10368*t^5) /
      (4*((6*t+14)*(6*t+20)*(6*t+15)*(6*t+17)*(6*t+19)*(2*t+5)*(2*t+6))) := by
    field_simp
    ring
  rw [h]
  positivity

private theorem up3 (t : ℚ) (ht : 0 ≤ t) :
    0 ≤ 3/4*(1/(6*t+15)-1/(6*t+21)) - (1/(6*t+17)+1/(6*t+19)+1/(6*t+21)-(1/(2*t+6)+1/(2*t+7))/2) := by
  have h : 3/4*(1/(6*t+15)-1/(6*t+21)) - (1/(6*t+17)+1/(6*t+19)+1/(6*t+21)-(1/(2*t+6)+1/(2*t+7))/2) =
      (3580038*t^0 + 5577264*t^1 + 3470976*t^2 + 1078560*t^3 + 167328*t^4 + 10368*t^5) /
      (4*((6*t+15)*(6*t+21)*(6*t+17)*(6*t+19)*(6*t+21)*(2*t+6)*(2*t+7))) := by
    field_simp
    ring
  rw [h]
  positivity

private theorem lo3 (t : ℚ) (ht : 0 ≤ t) :
    0 ≤ 3/4*(1/(6*t+15)-1/(6*t+21)) + (1/(6*t+17)+1/(6*t+19)+1/(6*t+21)-(1/(2*t+6)+1/(2*t+7))/2) := by
  have h : 3/4*(1/(6*t+15)-1/(6*t+21)) + (1/(6*t+17)+1/(6*t+19)+1/(6*t+21)-(1/(2*t+6)+1/(2*t+7))/2) =
      (6675858*t^0 + 10560312*t^1 + 6668064*t^2 + 2100960*t^3 + 330336*t^4 + 20736*t^5) /
      (4*((6*t+15)*(6*t+21)*(6*t+17)*(6*t+19)*(6*t+21)*(2*t+6)*(2*t+7))) := by
    field_simp
    ring
  rw [h]
  positivity

private theorem up4 (t : ℚ) (ht : 0 ≤ t) :
    0 ≤ 3/4*(1/(6*t+16)-1/(6*t+22)) - (1/(6*t+17)+1/(6*t+19)+1/(6*t+21)-(1/(2*t+6)+1/(2*t+7))/2) := by
  have h : 3/4*(1/(6*t+16)-1/(6*t+22)) - (1/(6*t+17)+1/(6*t+19)+1/(6*t+21)-(1/(2*t+6)+1/(2*t+7))/2) =
      (3398220*t^0 + 5350316*t^1 + 3364696*t^2 + 1056432*t^3 + 165600*t^4 + 10368*t^5) /
      (4*((6*t+16)*(6*t+22)*(6*t+17)*(6*t+19)*(6*t+21)*(2*t+6)*(2*t+7))) := by
    field_simp
    ring
  rw [h]
  positivity

private theorem lo4 (t : ℚ) (ht : 0 ≤ t) :
    0 ≤ 3/4*(1/(6*t+16)-1/(6*t+22)) + (1/(6*t+17)+1/(6*t+19)+1/(6*t+21)-(1/(2*t+6)+1/(2*t+7))/2) := by
  have h : 3/4*(1/(6*t+16)-1/(6*t+22)) + (1/(6*t+17)+1/(6*t+19)+1/(6*t+21)-(1/(2*t+6)+1/(2*t+7))/2) =
      (6857676*t^0 + 10787260*t^1 + 6774344*t^2 + 2123088*t^3 + 332064*t^4 + 20736*t^5) /
      (4*((6*t+16)*(6*t+22)*(6*t+17)*(6*t+19)*(6*t+21)*(2*t+6)*(2*t+7))) := by
    field_simp
    ring
  rw [h]
  positivity

private theorem up5 (t : ℚ) (ht : 0 ≤ t) :
    0 ≤ 3/4*(1/(6*t+17)-1/(6*t+23)) - (1/(6*t+19)+1/(6*t+21)+1/(6*t+23)-(1/(2*t+6)+1/(2*t+7))/2) := by
  have h : 3/4*(1/(6*t+17)-1/(6*t+23)) - (1/(6*t+19)+1/(6*t+21)+1/(6*t+23)-(1/(2*t+6)+1/(2*t+7))/2) =
      (13588722*t^0 + 20223656*t^1 + 12014032*t^2 + 3561216*t^3 + 526752*t^4 + 31104*t^5) /
      (4*((6*t+17)*(6*t+23)*(6*t+19)*(6*t+21)*(6*t+23)*(2*t+6)*(2*t+7))) := by
    field_simp
    ring
  rw [h]
  positivity

private theorem lo5 (t : ℚ) (ht : 0 ≤ t) :
    0 ≤ 3/4*(1/(6*t+17)-1/(6*t+23)) + (1/(6*t+19)+1/(6*t+21)+1/(6*t+23)-(1/(2*t+6)+1/(2*t+7))/2) := by
  have h : 3/4*(1/(6*t+17)-1/(6*t+23)) + (1/(6*t+19)+1/(6*t+21)+1/(6*t+23)-(1/(2*t+6)+1/(2*t+7))/2) =
      (286902*t^0 + 331984*t^1 + 144176*t^2 + 27840*t^3 + 2016*t^4) /
      (4*((6*t+17)*(6*t+23)*(6*t+19)*(6*t+21)*(6*t+23)*(2*t+6)*(2*t+7))) := by
    field_simp
    ring
  rw [h]
  positivity

/-- The pool without the condition on p. -/
def S (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun m => n < 3 * m ∧ (2 ∣ m → 3 * (m / 2) ≤ n))

def T (n : ℕ) : ℚ := ∑ m ∈ S n, (1 : ℚ) / m

theorem mem_S (n m : ℕ) :
    m ∈ S n ↔ (1 ≤ m ∧ m ≤ n) ∧ n < 3 * m ∧ (2 ∣ m → 3 * (m / 2) ≤ n) := by
  simp [S]

theorem step_set (n a o : ℕ) (hn : 12 ≤ n) (ha : a = n / 3) (ho : o = n + 1 + n % 2) :
    insert (a + 1) (insert (a + 2) (S (n + 6))) =
      insert o (insert (o + 2) (insert (o + 4)
        (insert (2 * (a + 1)) (insert (2 * (a + 2)) (S n))))) := by
  ext m
  simp only [Finset.mem_insert, mem_S]
  omega

theorem step_sum (n a o : ℕ) (hn : 12 ≤ n) (ha : a = n / 3) (ho : o = n + 1 + n % 2) :
    T (n + 6) - T n = 1 / (o : ℚ) + 1 / ((o : ℚ) + 2) + 1 / ((o : ℚ) + 4)
      - (1 / ((a : ℚ) + 1) + 1 / ((a : ℚ) + 2)) / 2 := by
  have h := congrArg (fun s : Finset ℕ => ∑ m ∈ s, (1 : ℚ) / m) (step_set n a o hn ha ho)
  rw [Finset.sum_insert (by simp only [Finset.mem_insert, mem_S]; omega),
    Finset.sum_insert (by simp only [mem_S]; omega),
    Finset.sum_insert (by simp only [Finset.mem_insert, mem_S]; omega),
    Finset.sum_insert (by simp only [Finset.mem_insert, mem_S]; omega),
    Finset.sum_insert (by simp only [Finset.mem_insert, mem_S]; omega),
    Finset.sum_insert (by simp only [Finset.mem_insert, mem_S]; omega),
    Finset.sum_insert (by simp only [mem_S]; omega)] at h
  change _ + (_ + T (n + 6)) = _ + (_ + (_ + (_ + (_ + T n)))) at h
  push_cast at h
  have e1 : 1 / (2 * ((a : ℚ) + 1)) = 1 / ((a : ℚ) + 1) / 2 := by
    rw [mul_comm, div_div]
  have e2 : 1 / (2 * ((a : ℚ) + 2)) = 1 / ((a : ℚ) + 2) / 2 := by
    rw [mul_comm, div_div]
  rw [e1, e2] at h
  linarith

theorem step_bound (n : ℕ) (hn : 12 ≤ n) :
    T (n + 6) - T n ≤ 3 / 4 * (1 / (n : ℚ) - 1 / ((n : ℚ) + 6)) ∧
    -(3 / 4 * (1 / (n : ℚ) - 1 / ((n : ℚ) + 6))) ≤ T (n + 6) - T n := by
  obtain ⟨t, r, hr, rfl⟩ : ∃ t r : ℕ, r < 6 ∧ n = 6 * t + 12 + r :=
    ⟨(n - 12) / 6, (n - 12) % 6, by omega, by omega⟩
  have ht : (0 : ℚ) ≤ t := by positivity
  interval_cases r
  · have h := step_sum (6 * t + 12 + 0) (2 * t + 4) (6 * t + 13) (by omega) (by omega) (by omega)
    have hu := up0 t ht
    have hl := lo0 t ht
    rw [h]
    push_cast
    ring_nf at hu hl ⊢
    constructor <;> linarith
  · have h := step_sum (6 * t + 12 + 1) (2 * t + 4) (6 * t + 15) (by omega) (by omega) (by omega)
    have hu := up1 t ht
    have hl := lo1 t ht
    rw [h]
    push_cast
    ring_nf at hu hl ⊢
    constructor <;> linarith
  · have h := step_sum (6 * t + 12 + 2) (2 * t + 4) (6 * t + 15) (by omega) (by omega) (by omega)
    have hu := up2 t ht
    have hl := lo2 t ht
    rw [h]
    push_cast
    ring_nf at hu hl ⊢
    constructor <;> linarith
  · have h := step_sum (6 * t + 12 + 3) (2 * t + 5) (6 * t + 17) (by omega) (by omega) (by omega)
    have hu := up3 t ht
    have hl := lo3 t ht
    rw [h]
    push_cast
    ring_nf at hu hl ⊢
    constructor <;> linarith
  · have h := step_sum (6 * t + 12 + 4) (2 * t + 5) (6 * t + 17) (by omega) (by omega) (by omega)
    have hu := up4 t ht
    have hl := lo4 t ht
    rw [h]
    push_cast
    ring_nf at hu hl ⊢
    constructor <;> linarith
  · have h := step_sum (6 * t + 12 + 5) (2 * t + 5) (6 * t + 19) (by omega) (by omega) (by omega)
    have hu := up5 t ht
    have hl := lo5 t ht
    rw [h]
    push_cast
    ring_nf at hu hl ⊢
    constructor <;> linarith

theorem upper (k r : ℕ) (hr : r < 6) :
    T (120 + r + 6 * k) + 3 / 4 * (1 / ((120 + r + 6 * k : ℕ) : ℚ)) ≤ 10 / 11 := by
  induction k with
  | zero =>
    have h : ∀ r ∈ Finset.range 6,
        T (120 + r + 6 * 0) + 3 / 4 * (1 / ((120 + r + 6 * 0 : ℕ) : ℚ)) ≤ 10 / 11 := by
      decide +kernel
    exact h r (Finset.mem_range.mpr hr)
  | succ k ih =>
    have h := (step_bound (120 + r + 6 * k) (by omega)).1
    have e : 120 + r + 6 * (k + 1) = 120 + r + 6 * k + 6 := by ring
    rw [e]
    generalize 120 + r + 6 * k = n at *
    push_cast at *
    linarith

theorem lower (k r : ℕ) (hr : r < 6) :
    4 / 11 ≤ T (12 + r + 6 * k) - 3 / 4 * (1 / ((12 + r + 6 * k : ℕ) : ℚ)) := by
  induction k with
  | zero =>
    have h : ∀ r ∈ Finset.range 6,
        4 / 11 ≤ T (12 + r + 6 * 0) - 3 / 4 * (1 / ((12 + r + 6 * 0 : ℕ) : ℚ)) := by
      decide +kernel
    exact h r (Finset.mem_range.mpr hr)
  | succ k ih =>
    have h := (step_bound (12 + r + 6 * k) (by omega)).2
    have e : 12 + r + 6 * (k + 1) = 12 + r + 6 * k + 6 := by ring
    rw [e]
    generalize 12 + r + 6 * k = n at *
    push_cast at *
    linarith

theorem T_le (n : ℕ) (hn : 120 ≤ n) : T n ≤ 10 / 11 := by
  have h := upper ((n - 120) / 6) ((n - 120) % 6) (by omega)
  rw [show 120 + (n - 120) % 6 + 6 * ((n - 120) / 6) = n by omega] at h
  have : (0 : ℚ) ≤ 3 / 4 * (1 / (n : ℚ)) := by positivity
  linarith

theorem le_T (n : ℕ) (hn : 12 ≤ n) : 4 / 11 ≤ T n := by
  have h := lower ((n - 12) / 6) ((n - 12) % 6) (by omega)
  rw [show 12 + (n - 12) % 6 + 6 * ((n - 12) / 6) = n by omega] at h
  have : (0 : ℚ) ≤ 3 / 4 * (1 / (n : ℚ)) := by positivity
  linarith

/-- The filtered sum of the statement, in ℚ. -/
def W (n p : ℕ) : ℚ := ∑ m ∈ (Finset.Icc 1 n).filter
  (fun m => n < 3 * m ∧ ¬ p ∣ m ∧ (2 ∣ m → 3 * (m / 2) ≤ n)), (1 : ℚ) / m

theorem W_le (n p : ℕ) : W n p ≤ T n := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro m hm
    simp only [Finset.mem_filter] at hm
    exact Finset.mem_filter.mpr ⟨hm.1, hm.2.1, hm.2.2.2⟩
  · intros
    positivity

theorem multiples (n : ℕ) :
    ∑ m ∈ (S n).filter (fun m => 7 ∣ m), (1 : ℚ) / m = 1 / 7 * T (n / 7) := by
  rw [T, Finset.mul_sum]
  refine Finset.sum_nbij' (fun m => m / 7) (fun m => 7 * m) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, mem_S] at hm ⊢
    omega
  · intro m hm
    simp only [Finset.mem_filter, mem_S] at hm ⊢
    omega
  · intro m hm
    simp only [Finset.mem_filter] at hm
    omega
  · intro m hm
    omega
  · intro m hm
    obtain ⟨c, rfl⟩ := (Finset.mem_filter.mp hm).2
    rw [Nat.mul_div_cancel_left c (by norm_num)]
    push_cast
    rw [div_mul_div_comm, one_mul]

theorem W_seven (n : ℕ) : W n 7 = T n - 1 / 7 * T (n / 7) := by
  have h := Finset.sum_filter_add_sum_filter_not (S n) (fun m => 7 ∣ m) (fun m => (1 : ℚ) / m)
  rw [multiples] at h
  have e : (S n).filter (fun m => ¬ 7 ∣ m) = (Finset.Icc 1 n).filter
      (fun m => n < 3 * m ∧ ¬ 7 ∣ m ∧ (2 ∣ m → 3 * (m / 2) ≤ n)) := by
    ext m
    simp only [Finset.mem_filter, S]
    tauto
  rw [e] at h
  change _ + W n 7 = T n at h
  linarith

theorem small : ∀ n ∈ Finset.Icc 49 119, 1 / 7 + W n 7 ≤ 1 := by
  decide +kernel

theorem bound (n p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (hn : p * p ≤ n) :
    1 / (p : ℚ) + W n p ≤ 1 := by
  by_cases h : 11 ≤ p
  · have h1 := (W_le n p).trans (T_le n (by nlinarith))
    have h2 : 1 / (p : ℚ) ≤ 1 / 11 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h)
    linarith
  · have : p = 7 := by
      interval_cases p <;> first | rfl | (exfalso; revert hp; norm_num)
    subst this
    push_cast
    by_cases hs : n ≤ 119
    · exact small n (Finset.mem_Icc.mpr ⟨by omega, hs⟩)
    · have h1 := T_le n (by omega)
      have h2 := le_T (n / 7) (by omega)
      rw [W_seven]
      linarith

end E542Pool

theorem OMA.solution : OMA.R_Erdos542_erdos_542_variants_only_two_R2_H1_R1_H2_R1.H1 := by
  intro n p hp h7 hn _
  have h := E542Pool.bound n p hp h7 hn
  unfold E542Pool.W at h
  have h2 := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at h2
  exact h2
