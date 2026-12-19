import OMAStatements.S_mo_108875

open OMA.S_mo_108875
open Finset
namespace OMA.P_mo_108875

def E (n : ℕ) (f : ℕ → ℚ) : ℚ :=
  ∑ i ∈ range (n+1), ((n.choose i : ℚ) / 2^n) * f i

lemma E_succ (n : ℕ) (f : ℕ → ℚ) :
    E (n+1) f = E n (fun i => (f i + f (i+1))/2) := by
  unfold E
  simp only [pow_succ, div_mul_eq_mul_div, ← sum_div]
  rw [show (∑ i ∈ range (n+1+1), (↑((n+1).choose i) : ℚ) * f i) =
    (∑ i ∈ range (n+1), (↑(n.choose i) : ℚ) * f i) +
    ∑ i ∈ range (n+1), (↑(n.choose i) : ℚ) * f (i+1) from
      Finset.sum_choose_succ_mul (fun i _ => f i) n]
  rw [← sum_add_distrib]
  rw [sum_div, sum_div]
  apply sum_congr rfl
  intro i hi
  field_simp
  <;> ring

lemma E_mono (n : ℕ) (f g : ℕ → ℚ) (h : ∀ i, f i ≤ g i) :
    E n f ≤ E n g := by
  apply sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left (h i) (by positivity)

lemma E_zero (f : ℕ → ℚ) : E 0 f = f 0 := by simp [E]

def T (k d y : ℕ) : ℚ := E d (fun z => if y+z ≤ k then 1 else 0)

lemma T_succ (k d y : ℕ) :
    T k (d+1) y = (T k d y + T k d (y+1))/2 := by
  unfold T
  rw [E_succ]
  unfold E
  rw [← sum_add_distrib, sum_div]
  apply sum_congr rfl
  intro i hi
  dsimp only
  rw [show y+(i+1) = y+1+i by omega]
  ring

lemma T_tail (k d y : ℕ) :
    T k d y = ∑ z ∈ range (k+1-y), ((d.choose z : ℚ) / 2^d) := by
  unfold T E
  by_cases h : k+1-y ≤ d+1
  · calc
      _ = ∑ i ∈ range (k+1-y), ((d.choose i : ℚ) / 2^d) * (if y+i ≤ k then 1 else 0) := by
        symm
        apply sum_subset (range_subset_range.mpr h)
        intro i hi hn
        have hh : ¬ y+i ≤ k := by
          simp only [mem_range] at hn
          omega
        simp [hh]
      _ = _ := by
        apply sum_congr rfl
        intro i hi
        have := mem_range.mp hi
        simp [show y+i ≤ k by omega]
  · calc
      _ = ∑ i ∈ range (d+1), ((d.choose i : ℚ) / 2^d) := by
        apply sum_congr rfl
        intro i hi
        have := mem_range.mp hi
        simp [show y+i ≤ k by omega]
      _ = _ := by
        apply sum_subset (range_subset_range.mpr (by omega))
        intro i hi hn
        have hh : d < i := by
          simp only [mem_range] at hn
          omega
        simp [Nat.choose_eq_zero_of_lt hh]

def F (k x d : ℕ) : ℚ := E x (fun y => (T k d y)^2)

lemma F_step (k x d : ℕ) :
    F k (x+1) d - F k x (d+1) =
      E x (fun y => (T k d y - T k d (y+1))^2/4) := by
  unfold F
  rw [E_succ]
  simp only [T_succ, E, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  ring

lemma F_conv (k x d : ℕ) :
    F k (x+1) (d+1) - F k x (d+2) ≤
    F k (x+2) d - F k (x+1) (d+1) := by
  rw [F_step k x (d+1), F_step k (x+1) d, E_succ]
  apply E_mono
  intro i
  simp only [T_succ]
  nlinarith [sq_nonneg (T k d i - 2*T k d (i+1) + T k d (i+1+1))]

lemma chord (q : ℕ → ℚ) (n : ℕ) (h0 : q 0 = 0) (hn : q n = 0)
    (hc : ∀ i, i+2 ≤ n → q (i+1)-q i ≤ q (i+2)-q (i+1)) :
    ∀ x ≤ n, q x ≤ 0 := by
  have hstep : ∀ i, i+1 ≤ n → 0 < q (i+1) → q i < q (i+1) := by
    intro i
    induction i with
    | zero => simp [h0]
    | succ i ih =>
      intro hi hp
      by_cases h : q (i+1) ≤ 0
      · linarith
      · have h' := ih (by omega) (lt_of_not_ge h)
        have h'' := hc i (by omega)
        linarith
  have hprop : ∀ i, i ≤ n → 0 < q i → i < n → 0 < q (i+1) := by
    intro i hi hp hil
    cases i with
    | zero => simp [h0] at hp
    | succ i =>
      have := hstep i (by omega) hp
      have := hc i (by omega)
      linarith
  intro x hx
  by_contra! hp
  have hreach : ∀ j, x+j ≤ n → 0 < q (x+j) := by
    intro j
    induction j with
    | zero => intro _; simpa using hp
    | succ j ih =>
      intro hj
      exact hprop (x+j) (by omega) (ih (by omega)) (by omega)
  have hh := hreach (n-x) (by omega)
  rw [show x+(n-x)=n by omega, hn] at hh
  exact (lt_irrefl 0) hh

lemma half (k : ℕ) : T k (2*k+1) 0 = 1/2 := by
  rw [T_tail, Nat.sub_zero, ← sum_div]
  have h := congrArg (fun n : ℕ => (n : ℚ)) (Nat.sum_range_choose_halfway k)
  push_cast at h
  rw [h, pow_succ, pow_mul]
  rw [show (2:ℚ)^2 = 4 by norm_num]
  field_simp

end OMA.P_mo_108875
open OMA.P_mo_108875

theorem OMA.solution : type_of% @OMA.S_mo_108875.main := by
  intro k x hx
  let n := 2*k+1
  have hleft : F k 0 n = 1/4 := by
    rw [F, E_zero, half]
    norm_num
  have hright : F k n 0 = 1/2 := by
    unfold F
    have h : ∀ y, (T k 0 y)^2 = (if y ≤ k then (1:ℚ) else 0) := by
      intro y
      simp only [T, E_zero, Nat.add_zero]
      split <;> norm_num
    simp_rw [h]
    simpa [T, n] using half k
  let q : ℕ → ℚ := fun i => F k i (n-i) - (1/4)*(1+(i:ℚ)/n)
  have h0 : q 0 = 0 := by simp [q, hleft]
  have hn : q n = 0 := by
    have hn' : (n:ℚ) ≠ 0 := by dsimp [n]; positivity
    simp [q, hright, hn']
    norm_num
  have hc : ∀ i, i+2 ≤ n → q (i+1)-q i ≤ q (i+2)-q (i+1) := by
    intro i hi
    have h := F_conv k i (n-(i+2))
    rw [show n-(i+2)+1 = n-(i+1) by omega,
        show n-(i+2)+2 = n-i by omega] at h
    dsimp [q]
    push_cast
    simp only [add_div]
    rw [show (2:ℚ)/(n:ℚ) = 1/(n:ℚ) + 1/(n:ℚ) by ring]
    linarith
  have hh := chord q n h0 hn hc x (by dsimp [n]; omega)
  dsimp [q] at hh
  unfold F E at hh
  simp_rw [T_tail] at hh
  dsimp [n] at hh
  push_cast at hh
  linarith
