import OMAReductions.R_mo_462360_R1
import Mathlib

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-astra)

/-! The quadratic discriminant for the large-block partition polynomial.
Write `b n = Bell(n) / n!`. After cancelling the binomial factors, two blocks of
sizes `r` and `s` contribute the inequality `2 b(n) b(n-r-s) ≤ b(n-r) b(n-s)`.
Log-concavity makes it enough to check the smallest possible pair of block sizes.
The log-concavity argument comes from the merged parent reduction's
`BellShape.bell_central`, which uses it locally at the boundary.

For thresholds `j ≥ 150`, truncating the normalized Bell recurrence at degree 36
shows that the reciprocal ratio increases by a factor of at least `201/200`
over each shift by `j`. Multiplying `j` such factors supplies the required 2.
For smaller thresholds, an exact Bell table checks the central inequality for
`9 ≤ n ≤ 449`. The remaining indices satisfy the original inequality directly. -/

namespace BellWindow
open Finset

def b (n : ℕ) : ℚ := (n.bell : ℚ) / n.factorial
def c (k : ℕ) : ℚ := ((k-1).factorial : ℚ)⁻¹
def a (n i : ℕ) : ℚ := if i≤n then b (n-i) else 0

theorem bell_pos (n : ℕ) : 0<n.bell := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.bell_succ]
    have h := Finset.single_le_sum (s:=Finset.Iic n)
      (f:=fun i => n.choose i*(n-i).bell) (fun i _ => Nat.zero_le _) (a:=0) (by simp)
    simp at h
    omega

theorem b_pos (n : ℕ) : 0 < b n := by
  dsimp only [b]
  have := bell_pos n
  positivity

theorem total_next (n : ℕ) :
    ∑ i ∈ range (n+1), c (i+1)*a n i = (n+1)*b (n+1) := by
  have fac : (n.factorial:ℚ)≠0 := by positivity
  apply (mul_left_inj' fac).mp
  rw [Finset.sum_mul]
  calc
    ∑ i ∈ range (n+1), c (i+1)*a n i*n.factorial =
        ∑ i ∈ range (n+1), (n.choose i:ℚ)*(n-i).bell := by
      apply sum_congr rfl
      intro i hi
      have le : i≤n := by simpa [Nat.lt_succ_iff] using mem_range.mp hi
      have eq : (n.choose i:ℚ)*i.factorial*(n-i).factorial=n.factorial := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial le
      simp only [a,if_pos le,b,c,Nat.add_sub_cancel]
      rw [←eq]
      field_simp
    _ = (n+1)*b (n+1)*n.factorial := by
      dsimp only [b]
      rw [Nat.bell_succ,←Nat.range_succ_eq_Iic,Nat.factorial_succ]
      push_cast
      field_simp

theorem total (n : ℕ) :
    ∑ i ∈ range (n+1), c i*a n i = (n+1)*b n := by
  cases n with
  | zero => simp [a,b,c]
  | succ n =>
    rw [Finset.sum_range_succ']
    have eq : ∑ i ∈ range (n+1), c (i+1)*a (n+1) (i+1) =
        ∑ i ∈ range (n+1), c (i+1)*a n i := by simp [a]
    rw [eq,total_next]
    simp [a,c]
    ring

set_option maxHeartbeats 1250000 in
theorem ratio_antitone : Antitone fun n => b (n+1)/b n := by
  have compare_sum (S : Finset ℕ) (c d u v : ℕ→ℚ)
      (h : ∀i∈S, ∀j∈S, 0 ≤ (d i*c j-c i*d j)*(u i*v j-v i*u j)) :
      (∑i∈S,c i*u i)*(∑i∈S,d i*v i) ≤ (∑i∈S,d i*u i)*(∑i∈S,c i*v i) := by
    have pos : 0 ≤ ∑i∈S,∑j∈S, (d i*c j-c i*d j)*(u i*v j-v i*u j) :=
      sum_nonneg fun i hi => sum_nonneg fun j hj => h i hi j hj
    have expand (i j : ℕ) :
        (d i*c j-c i*d j)*(u i*v j-v i*u j) =
          (d i*u i)*(c j*v j) - (c i*u i)*(d j*v j) +
          (c i*v i)*(d j*u j) - (d i*v i)*(c j*u j) := by ring
    simp only [expand,sum_sub_distrib,sum_add_distrib,←mul_sum,←sum_mul] at pos
    linarith only [pos]

  have c_order {i j : ℕ} (le : i≤j) : c i*c (j+1) ≤ c (i+1)*c j := by
    have pos (i : ℕ) : 0<c i := by dsimp only [c]; positivity
    have step (i : ℕ) : c (i+1) = c i / max (i:ℚ) 1 := by
      cases i with
      | zero => norm_num [c]
      | succ i =>
        rw [max_eq_left (by norm_cast; omega : (1:ℚ) ≤ ((i+1:ℕ):ℚ))]
        simp only [c,Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
        rw [mul_inv_rev,div_eq_mul_inv]
    rw [step i,step j]
    have mn : max (i:ℚ) 1 ≤ max (j:ℚ) 1 := max_le_max_right 1 (by exact_mod_cast le)
    have pi : 0 < max (i:ℚ) 1 := lt_max_of_lt_right (by norm_num)
    have pj : 0 < max (j:ℚ) 1 := lt_max_of_lt_right (by norm_num)
    field_simp
    nlinarith only [mul_nonneg (mul_nonneg (pos i).le (pos j).le) (sub_nonneg.mpr mn)]

  have a_order {n i j : ℕ} (le : i≤j)
      (ih : ∀m, m<n → b (m+2)/b (m+1) ≤ b (m+1)/b m) :
      a (n+1) i*a n j ≤ a n i*a (n+1) j := by
    by_cases hj : j≤n
    · have hi : i≤n := le.trans hj
      have ant (x y : ℕ) (xy : x≤y) (yn : y≤n) :
          b (y+1)/b y ≤ b (x+1)/b x := by
        induction y with
        | zero =>
          have eq : x=0 := by omega
          simp [eq]
        | succ y h =>
          by_cases eq : x=y+1
          · subst x; rfl
          · exact (ih y (by omega)).trans (h (by omega) (by omega))
      have comp := (div_le_div_iff₀ (b_pos _) (b_pos _)).mp
        (ant (n-j) (n-i) (by omega) (by omega))
      simp [a,hi,hj,show i≤n+1 by omega,show j≤n+1 by omega,
        show n+1-i=n-i+1 by omega,show n+1-j=n-j+1 by omega,mul_comm] at *
      exact comp
    · have nonneg (k l : ℕ) : 0≤a k l := by dsimp only [a]; split <;> simp [le_of_lt (b_pos _)]
      rw [show a n j=0 by simp [a,hj],mul_zero]
      exact mul_nonneg (nonneg _ _) (nonneg _ _)

  have ratio_step (n : ℕ) : b (n+2)/b (n+1) ≤ b (n+1)/b n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have term {i j : ℕ} (ij : i≤j) :
          0 ≤ (c (i+1)*c j-c i*c (j+1))*(a n i*a (n+1) j-a (n+1) i*a n j) :=
        mul_nonneg (sub_nonneg.mpr (c_order ij)) (sub_nonneg.mpr (a_order ij ih))
      have comp := compare_sum (range (n+2)) c (fun i => c (i+1)) (a n) (a (n+1)) (by
        intro i _ j _
        rcases le_total i j with pos|neg
        · exact term pos
        · nlinarith only [term neg])
      have prev (f : ℕ→ℚ) : ∑ i ∈ range (n+2), f i*a n i = ∑ i ∈ range (n+1), f i*a n i := by
        rw [sum_range_succ]
        simp [a]
      rw [prev c,prev (fun i=>c (i+1)),total n,total (n+1),total_next n,total_next (n+1)] at comp
      apply (div_le_div_iff₀ (b_pos _) (b_pos _)).mpr
      push_cast at comp
      have h : 0 < ((n:ℚ)+1)*((n:ℚ)+1+1) := by positivity
      apply (mul_le_mul_iff_right₀ h).mp
      nlinarith only [comp]

  exact antitone_nat_of_succ_le ratio_step

def Q (n : ℕ) : ℚ := b n / b (n+1)

theorem Q_pos (n : ℕ) : 0 < Q n := div_pos (b_pos _) (b_pos _)

theorem Q_mono : Monotone Q := by
  intro i j hij
  have h := (div_le_div_iff₀ (b_pos _) (b_pos _)).mp (ratio_antitone hij)
  exact (div_le_div_iff₀ (b_pos _) (b_pos _)).mpr (by linarith only [h])

theorem ratio_product (x k : ℕ) :
    b x / b (x+k) = ∏ i ∈ range k, Q (x+i) := by
  induction k with
  | zero => simp [(b_pos x).ne']
  | succ k ih =>
    rw [prod_range_succ, ← ih, Q, ← Nat.add_assoc]
    field_simp [(b_pos _).ne']

theorem interval_mono (x y k : ℕ) (h : x ≤ y) :
    b x / b (x+k) ≤ b y / b (y+k) := by
  rw [ratio_product, ratio_product]
  exact prod_le_prod (fun _ _ => (Q_pos _).le) (fun _ _ => Q_mono (by omega))

theorem ratio_bounds (n i : ℕ) (h : i ≤ n) :
    Q (n-i) ^ (i+1) ≤ b (n-i) / b (n+1) ∧
    b (n-i) / b (n+1) ≤ Q n ^ (i+1) := by
  rw [show n+1 = (n-i)+(i+1) by omega, ratio_product]
  constructor
  · simpa using (prod_le_prod (s:=range (i+1)) (f:=fun _ => Q (n-i))
      (g:=fun t => Q (n-i+t)) (fun _ _ => (Q_pos _).le)
      (fun t _ => Q_mono (by omega)))
  · simpa using (prod_le_prod (s:=range (i+1)) (f:=fun t => Q (n-i+t))
      (g:=fun _ => Q n) (fun _ _ => (Q_pos _).le)
      (fun t ht => Q_mono (by have := mem_range.mp ht; omega)))

theorem recurrence (n : ℕ) :
    ∑ i ∈ range (n+1), (b (n-i) / b (n+1)) / i.factorial = (n:ℚ)+1 := by
  apply (mul_left_inj' (b_pos (n+1)).ne').mp
  rw [sum_mul, ← total_next]
  apply sum_congr rfl
  intro i hi
  have h : i ≤ n := by have := mem_range.mp hi; omega
  simp only [c, a, if_pos h, Nat.add_sub_cancel]
  field_simp [(b_pos _).ne']

/-- Each reciprocal ratio bounds a truncated exponential sum at a later index. -/
theorem trunc_lower (x K : ℕ) :
    ∑ i ∈ range (K+1), Q x ^ (i+1) / i.factorial ≤ (x+K:ℕ)+1 := by
  calc
    _ ≤ ∑ i ∈ range (K+1), (b (x+K-i) / b (x+K+1)) / i.factorial := by
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (pow_le_pow_left₀ (Q_pos _).le (Q_mono (by omega : x ≤ x+K-i)) _).trans
        (ratio_bounds (x+K) i (by omega)).1
    _ ≤ ∑ i ∈ range (x+K+1), (b (x+K-i) / b (x+K+1)) / i.factorial := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      intro i _ _
      exact div_nonneg (div_nonneg (b_pos _).le (b_pos _).le) (by positivity)
    _ = _ := recurrence _

theorem one_term (n k : ℕ) :
    Q n^(k+1)/k.factorial ≤ (n+k:ℕ)+1 := by
  let f (i : ℕ) : ℚ := Q n^(i+1)/i.factorial
  have nn (i : ℕ) : 0 ≤ f i := div_nonneg (pow_nonneg (Q_pos n).le _) (by positivity)
  have h : f k ≤ ∑ i ∈ range (k+1), f i :=
    single_le_sum (s:=range (k+1)) (f:=f) (fun i _ => nn i) (self_mem_range_succ k)
  exact h.trans (trunc_lower n k)

theorem Q_le_ten (n : ℕ) (hn : n ≤ 17420) : Q n ≤ 10 := by
  have h := one_term n 8
  by_contra! hq
  have hp := pow_lt_pow_left₀ hq (by norm_num : (0:ℚ) ≤ 10) (by decide : 9 ≠ 0)
  norm_num [Nat.factorial] at h hp
  have hn' : (n:ℚ) ≤ 17420 := by exact_mod_cast hn
  linarith

theorem exp_tail (i : ℕ) (hi : 36 ≤ i) :
    (10:ℚ)^(i+1)/i.factorial ≤ 1/20000 := by
  induction i, hi using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ i hi ih =>
    refine le_trans ?_ ih
    rw [pow_succ 10 (i+1), Nat.factorial_succ]
    push_cast
    have h : (10:ℚ) ≤ i+1 := by exact_mod_cast (show 10 ≤ i+1 by omega)
    have hpos : (0:ℚ) < i+1 := by positivity
    field_simp
    exact h

def expTerm (q : ℚ) (i : ℕ) := q^(i+1)/(i.factorial:ℚ)

theorem upper_total (n : ℕ) :
    (n:ℚ)+1 ≤ ∑ i ∈ range (n+1), expTerm (Q n) i := by
  calc
    _ = ∑ i ∈ range (n+1), (b (n-i)/b (n+1))/i.factorial := (recurrence n).symm
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      have hm := mem_range.mp hi
      exact div_le_div_of_nonneg_right (ratio_bounds n i (by omega)).2 (by positivity)

theorem tail_term (n i : ℕ) (hi : 36 ≤ i) (hn : n ≤ 17420) :
    expTerm (Q n) i ≤ 1/20000 := by
  calc
    _ ≤ (10:ℚ)^(i+1)/i.factorial := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Q_pos n).le (Q_le_ten n hn) _) (by positivity)
    _ ≤ _ := exp_tail i hi

theorem upper_tail (n K N : ℕ) (hK : 36 ≤ K) (hN : N ≤ 20000) (hn : n ≤ 17420) :
    ∑ i ∈ range N, expTerm (Q n) (K+i) ≤ 1 := by
  calc
    _ ≤ ∑ _i ∈ range N, (1/20000:ℚ) := by
      exact sum_le_sum (fun i _ => tail_term n (K+i) (by omega) hn)
    _ ≤ 1 := by
      simp only [sum_const, card_range, nsmul_eq_mul]
      have hN' : (N:ℚ) ≤ 20000 := by exact_mod_cast hN
      linarith

theorem split_sum (f : ℕ → ℚ) (K N : ℕ) (hk : K ≤ N) :
    ∑ i ∈ range N, f i = (∑ i ∈ range K, f i) + ∑ i ∈ range (N-K), f (K+i) := by
  calc
    _ = ∑ i ∈ range (K+(N-K)), f i := by rw [Nat.add_sub_of_le hk]
    _ = _ := sum_range_add f K (N-K)

theorem upper_cut (n K : ℕ) (lo : 36 ≤ K) (mid : K ≤ n+1) (hi : n ≤ 17420) :
    (n:ℚ)+1 ≤ (∑ i ∈ range K, expTerm (Q n) i) + 1 := by
  have count : n+1-K ≤ 20000 := (Nat.sub_le ..).trans
    ((Nat.succ_le_succ hi).trans (by decide))
  calc
    _ ≤ _ := upper_total n
    _ = _ := split_sum (expTerm (Q n)) K (n+1) mid
    _ ≤ _ := add_le_add (le_refl (∑ i ∈ range K, expTerm (Q n) i))
      (upper_tail n K (n+1-K) lo count hi)

theorem trunc_upper (n : ℕ) (lo : 36 ≤ n) (hi : n ≤ 17420) :
    (n:ℚ)+1 ≤ (∑ i ∈ range 37, Q n ^ (i+1) / i.factorial) + 1 :=
  upper_cut n 37 (by decide) (by omega) hi

/-- Increasing the index by at least half its size separates successive ratios.
The tail beyond degree 36 costs at most one throughout the required range. -/
theorem ratio_growth (x j : ℕ) (hj : 150 ≤ j) (hx : x ≤ 2*j) (hn : x+j ≤ 17420) :
    (201/200:ℚ) * Q x ≤ Q (x+j) := by
  by_contra! h
  have terms : ∑ i ∈ range 37, Q (x+j) ^ (i+1) / i.factorial ≤
      (5/4:ℚ) * ∑ i ∈ range 37, Q x ^ (i+1) / i.factorial := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have e : i+1 ≤ 37 := mem_range.mp hi
    have sc : (201/200:ℚ)^(i+1) ≤ 5/4 := by
      refine (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 201/200) e).trans ?_
      norm_num
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc
      _ ≤ ((201/200:ℚ)*Q x)^(i+1) := pow_le_pow_left₀ (Q_pos _).le h.le _
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right sc (pow_nonneg (Q_pos _).le _)
  have ub := trunc_upper (x+j) (by omega) hn
  have lb := mul_le_mul_of_nonneg_left (trunc_lower x 36) (by norm_num : (0:ℚ) ≤ 5/4)
  have hh : (x:ℚ) ≤ 2*j := by exact_mod_cast hx
  have hj' : (150:ℚ) ≤ j := by exact_mod_cast hj
  push_cast at ub lb
  linarith

theorem large_gap (n j : ℕ) (hj : 150 ≤ j) (lo : 2*j ≤ n) (hi : n < 3*j)
    (hn : n ≤ 17420) :
    2*b n*b (n-j-j) ≤ b (n-j)^2 := by
  let u := n-j-j
  have mid : u+j = n-j := by dsimp [u]; omega
  have top : (n-j)+j = n := by omega
  have h : ∏ i ∈ range j, ((201/200:ℚ)*Q (u+i)) ≤ ∏ i ∈ range j, Q (n-j+i) := by
    apply prod_le_prod
    · intro i _
      exact mul_nonneg (by norm_num) (Q_pos _).le
    · intro i hmem
      have hm := mem_range.mp hmem
      rw [show n-j+i = u+i+j by omega]
      exact ratio_growth _ _ hj (by omega) (by omega)
  rw [prod_mul_distrib, prod_const, card_range, ← ratio_product, ← ratio_product, mid, top] at h
  have pow_bound : (2:ℚ) ≤ (201/200:ℚ)^j :=
    (show (2:ℚ) ≤ (201/200:ℚ)^150 by norm_num).trans (pow_le_pow_right₀ (by norm_num) hj)
  have h' := (mul_le_mul_of_nonneg_right pow_bound (div_nonneg (b_pos u).le (b_pos _).le)).trans h
  rw [← mul_div_assoc, div_le_div_iff₀ (b_pos _) (b_pos _)] at h'
  change 2*b n*b u ≤ _
  nlinarith only [h']

/-- Evaluate one Bell recurrence from prior values and update the binomial
coefficient by its exact multiplicative recurrence. -/
def row (n : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | v :: vs, i, c => c*v + row n vs (i+1) (c*(n-i)/(i+1))

theorem row_eq (n : ℕ) (xs : List ℕ) (i : ℕ) :
    row n xs i (n.choose i) =
      ∑ t ∈ range xs.length, n.choose (i+t) * xs.getD t 0 := by
  induction xs generalizing i with
  | nil => simp [row]
  | cons v xs ih =>
    have step : n.choose i*(n-i)/(i+1) = n.choose (i+1) := by
      rw [← Nat.choose_succ_right_eq]
      simp
    rw [row, step, ih, List.length_cons, sum_range_succ']
    simp [List.getD, Nat.add_comm, Nat.add_left_comm]

def tab : ℕ → List ℕ
  | 0 => [1]
  | n+1 =>
    let xs := tab n
    row n xs 0 1 :: xs

theorem tab_spec (n : ℕ) :
    (tab n).length = n+1 ∧ ∀ i ≤ n, (tab n).getD i 0 = (n-i).bell := by
  induction n with
  | zero =>
    constructor
    · rfl
    · intro i hi
      have : i = 0 := by omega
      simp [this, tab]
  | succ n ih =>
    obtain ⟨len, vals⟩ := ih
    constructor
    · simp [tab, len]
    · intro i hi
      cases i with
      | zero =>
        change row n (tab n) 0 1 = (n+1-0).bell
        nth_rw 1 [← Nat.choose_zero_right n]
        rw [row_eq, len, Nat.sub_zero, Nat.bell_succ,
          ← Nat.range_succ_eq_Iic]
        apply sum_congr rfl
        intro t ht
        rw [Nat.zero_add, vals t (by have := mem_range.mp ht; omega)]
      | succ i =>
        change (tab n).getD i 0 = (n+1-(i+1)).bell
        simpa using vals i (by omega)

def smallCheck (xs : List ℕ) (n : ℕ) : Bool :=
  let k := n/3+1
  let B (i : ℕ) := xs.getD (449-i) 0
  decide (2*B n*B (n-k-k)*(n-k).factorial^2 ≤
    B (n-k)^2*n.factorial*(n-k-k).factorial)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
theorem checked : (List.range 441).all (fun i => smallCheck (tab 449) (9+i)) = true := by
  decide +kernel

theorem small_gap (n : ℕ) (lo : 9 ≤ n) (hi : n ≤ 449) :
    let k := n/3+1
    2*b n*b (n-k-k) ≤ b (n-k)^2 := by
  let k := n/3+1
  have check := List.all_eq_true.mp checked (n-9) (List.mem_range.mpr (by omega))
  rw [show 9+(n-9)=n by omega] at check
  have val (i : ℕ) (h : i ≤ 449) : (tab 449).getD (449-i) 0 = i.bell := by
    simpa [show 449-(449-i)=i by omega] using (tab_spec 449).2 (449-i) (by omega)
  let B (i : ℕ) := (tab 449).getD (449-i) 0
  have nat : 2*B n*B (n-k-k)*(n-k).factorial^2 ≤
      B (n-k)^2*n.factorial*(n-k-k).factorial := of_decide_eq_true check
  dsimp only [B] at nat
  rw [val n hi, val (n-k-k) (by omega), val (n-k) (by omega)] at nat
  change 2*b n*b (n-k-k) ≤ b (n-k)^2
  simp only [b]
  field_simp
  rw [mul_comm (n.factorial * (n-k-k).factorial : ℚ), ← mul_assoc]
  exact_mod_cast nat

/-- Monotonicity of the ratios lets either marked block grow. -/
theorem extend_left (n r s r' : ℕ) (h : r ≤ r') (space : r'+s ≤ n)
    (base : 2*b n*b (n-r-s) ≤ b (n-r)*b (n-s)) :
    2*b n*b (n-r'-s) ≤ b (n-r')*b (n-s) := by
  have cmp := interval_mono (n-r'-s) (n-r-s) s (by omega)
  rw [show n-r'-s+s = n-r' by omega, show n-r-s+s = n-r by omega] at cmp
  have hb : (2*b n)*(b (n-r-s)/b (n-r)) ≤ b (n-s) := by
    rw [← mul_div_assoc, div_le_iff₀ (b_pos _)]
    nlinarith only [base]
  have h' := (mul_le_mul_of_nonneg_left cmp (mul_nonneg (by norm_num : (0:ℚ) ≤ 2)
    (b_pos n).le)).trans hb
  rw [← mul_div_assoc, div_le_iff₀ (b_pos _)] at h'
  nlinarith only [h']

theorem extend_gap (n k r s : ℕ) (hr : k ≤ r) (hs : k ≤ s) (space : r+s ≤ n)
    (base : 2*b n*b (n-k-k) ≤ b (n-k)^2) :
    2*b n*b (n-r-s) ≤ b (n-r)*b (n-s) := by
  rw [pow_two] at base
  have h := extend_left n k k r hr (by omega) base
  rw [show n-r-k = n-k-r by omega, mul_comm (b (n-r)) (b (n-k))] at h
  have h' := extend_left n k r s hs (by omega) h
  rwa [show n-s-r = n-r-s by omega, mul_comm (b (n-s)) (b (n-r))] at h'

theorem choose_form (n k : ℕ) (hk : k ≤ n) :
    (n.choose k : ℚ) = n.factorial / ((k.factorial:ℚ)*(n-k).factorial) := by
  apply (eq_div_iff (by positivity)).mpr
  rw [← mul_assoc]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk

theorem bell_form (n : ℕ) : (n.bell : ℚ) = b n*n.factorial := by
  simp [b, Nat.factorial_ne_zero]

theorem term (n r s : ℕ) (h : r+s ≤ n)
    (gap : 2*b n*b (n-r-s) ≤ b (n-r)*b (n-s)) :
    2*n.bell*(n.choose r * ((n-r).choose s * (n-r-s).bell)) ≤
      (n.choose r*(n-r).bell)*(n.choose s*(n-s).bell) := by
  have comp := mul_le_mul_of_nonneg_right gap
    (show (0:ℚ) ≤ (n.factorial:ℚ)^2/((r.factorial:ℚ)*s.factorial) by positivity)
  suffices hh : 2*(n.bell:ℚ)*((n.choose r:ℚ) * (((n-r).choose s:ℚ) * (n-r-s).bell)) ≤
      ((n.choose r:ℚ)*(n-r).bell)*((n.choose s:ℚ)*(n-s).bell) by exact_mod_cast hh
  rw [choose_form n r (by omega), choose_form (n-r) s (by omega), choose_form n s (by omega),
    bell_form n, bell_form (n-r-s), bell_form (n-r), bell_form (n-s)]
  calc
    _ = (2*b n*b (n-r-s))*((n.factorial:ℚ)^2/((r.factorial:ℚ)*s.factorial)) := by
      field_simp
    _ ≤ _ := comp
    _ = _ := by
      field_simp

def one (j m : ℕ) := ∑ r ∈ Icc j m, m.choose r*(m-r).bell

theorem assemble (n j : ℕ)
    (bound : ∀ r s, j ≤ r → j ≤ s → r+s ≤ n →
      2*n.bell*(n.choose r * ((n-r).choose s * (n-r-s).bell)) ≤
        (n.choose r*(n-r).bell)*(n.choose s*(n-s).bell)) :
    2*n.bell*(∑ r ∈ Icc j n, n.choose r * one j (n-r)) ≤ (one j n)^2 := by
  rw [mul_sum, pow_two]
  conv_rhs => lhs; unfold one
  rw [sum_mul]
  apply sum_le_sum
  intro r hr
  calc
    _ = ∑ s ∈ Icc j (n-r), 2*n.bell*(n.choose r * ((n-r).choose s * (n-r-s).bell)) := by
      simp only [one, mul_sum]
    _ ≤ ∑ s ∈ Icc j (n-r), (n.choose r*(n-r).bell)*(n.choose s*(n-s).bell) := by
      apply sum_le_sum
      intro s hs
      exact bound r s (mem_Icc.mp hr).1 (mem_Icc.mp hs).1 (by
        have := (mem_Icc.mp hr).2
        have := (mem_Icc.mp hs).2
        omega)
    _ ≤ ∑ s ∈ Icc j n, (n.choose r*(n-r).bell)*(n.choose s*(n-s).bell) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro s hs
        exact mem_Icc.mpr ⟨(mem_Icc.mp hs).1, (mem_Icc.mp hs).2.trans (Nat.sub_le ..)⟩
      · intros
        exact Nat.zero_le _
    _ = _ := (mul_sum ..).symm

end BellWindow

/-- The discriminant of the quadratic marked-block polynomial is nonnegative. -/
theorem OMA.solution : OMA.R_mo_462360_R1.H1 := by
  intro n j hj cap lo hi
  change 2*n.bell*(∑ r ∈ Finset.Icc j n, n.choose r * BellWindow.one j (n-r)) ≤
    (BellWindow.one j n)^2
  by_cases tiny : n < 9
  · have jbound : j ≤ 3 := by omega
    interval_cases n <;> interval_cases j <;> first | omega | decide +kernel
  apply BellWindow.assemble
  intro r s hr hs space
  apply BellWindow.term n r s space
  by_cases large : 150 ≤ j
  · apply BellWindow.extend_gap n j r s hr hs space
    exact BellWindow.large_gap n j large (by omega) hi (by omega)
  · let k := n/3+1
    have hk : k ≤ j := by dsimp [k]; omega
    apply BellWindow.extend_gap n k r s (hk.trans hr) (hk.trans hs) space
    exact BellWindow.small_gap n (by omega) (by omega)
