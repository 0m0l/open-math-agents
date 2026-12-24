import OMAReductions.R_oeis_a364969_R1

-- Reduction oeis-a364969.R1.H2.R3 of step oeis-a364969.R1.H2
-- Credit: @Cameron-Lyons

namespace OMA.R_oeis_a364969_R1_H2_R3

open OMA.S_oeis_a364969

/-!
# Recurrence via two large visit counts

If a row (label x) has occurred d times, its even occurrences force
returns to 1 at the ranks j for which a j = 1. Its odd occurrences are
the only possible losses. We sum this transfer for two different rows.
Neither row has to be fixed as the prefix grows. The two estimates below
are conjectural. They would imply the explicit bound n ≤ 2 ^ count(1,n).
-/

/-- The product of the two largest counts is at least n^(3/2). -/
def H1 : Prop :=
  ∀ n : ℕ, 1048576 ≤ n → ∃ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ x ≠ y ∧
    n^3 ≤ ((pre n).count x * (pre n).count y)^2

/-- Among the pairs giving the largest product, one has at most
log base 4 of n odd occurrences in total. Offset j indexes position j+1. -/
def H2 : Prop :=
  ∀ n : ℕ, 1048576 ≤ n → ∃ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ x ≠ y ∧
    (∀ u v : ℕ, 1 ≤ u → 1 ≤ v → u ≠ v →
      (pre n).count u * (pre n).count v ≤ (pre n).count x * (pre n).count y) ∧
    4 ^ (((Finset.range n).filter fun j => j % 2 = 0 ∧ a (j+1) = x).card +
         ((Finset.range n).filter fun j => j % 2 = 0 ∧ a (j+1) = y).card) ≤ n

/- The sequence lemmas from appended through rank_monotone are by ordinarybob.
Source: https://github.com/lefttosolve2/open-math-agents/blob/6f5130b116ac57848c03638bc517d732efdeb23b/reductions/oeis-a364969.R1.H2.R1.lean -/

theorem appended (index : ℕ) : ∃ value, pre (index + 1) = pre index ++ [value] := by
  rcases Nat.eq_zero_or_pos index with rfl | positive
  · exact ⟨1, rfl⟩
  · simp only [pre, if_neg (Nat.ne_of_gt positive)]
    split <;> exact ⟨_, rfl⟩

theorem prefix_size (index : ℕ) : (pre index).length = index := by
  induction index with
  | zero => rfl
  | succ index ih =>
    obtain ⟨value, step⟩ := appended index
    simp [step, ih]

theorem appended_value {index value : ℕ} (step : pre (index + 1) = pre index ++ [value]) :
    a (index + 1) = value := by
  rw [a, step, Nat.add_sub_cancel, List.getD_append_right _ _ _ _ (by simp [prefix_size])]
  simp [prefix_size]

theorem prefix_step (index : ℕ) : pre (index + 1) = pre index ++ [a (index + 1)] := by
  obtain ⟨value, step⟩ := appended index
  rwa [appended_value step]

theorem prefix_list (index : ℕ) : pre index = (List.range index).map (fun offset => a (offset + 1)) := by
  induction index with
  | zero => rfl
  | succ index ih => rw [prefix_step, ih, List.range_succ, List.map_append]; rfl

theorem prefix_member {position index : ℕ} (positive : 0 < position) (bounded : position ≤ index) :
    a position ∈ pre index := by
  rw [prefix_list]
  exact List.mem_map.mpr ⟨position - 1, List.mem_range.mpr (by omega), by congr 1; omega⟩

theorem previous_value {index : ℕ} (positive : 0 < index) : (pre index).getLastD 0 = a index := by
  obtain ⟨before, rfl⟩ : ∃ before, index = before + 1 := ⟨index - 1, by omega⟩
  rw [prefix_step]; simp

theorem even_lookup {index : ℕ} (positive : 0 < index) (even : (index + 1) % 2 = 0)
    (lower : 0 < a index) (upper : a index ≤ index) : a (index + 1) = a (a index) := by
  have step : pre (index + 1) = pre index ++ [(pre index).getD ((pre index).getLastD 0 - 1) 0] := by
    simp only [pre, if_neg (Nat.ne_of_gt positive), if_pos even]
  rw [appended_value step, previous_value positive, prefix_list]
  have offset : a index - 1 < index := by omega
  simp [List.getD_eq_getElem?_getD, offset, Nat.sub_add_cancel (by omega : 1 ≤ a index)]

theorem odd_rank {index : ℕ} (positive : 0 < index) (odd : (index + 1) % 2 = 1) :
    a (index + 1) = (pre index).count (a index) := by
  have step : pre (index + 1) = pre index ++ [(pre index).count ((pre index).getLastD 0)] := by
    simp only [pre, if_neg (Nat.ne_of_gt positive), if_neg (by omega : (index + 1) % 2 ≠ 0)]
  rw [appended_value step, previous_value positive]

theorem bounds (index : ℕ) (positive : 0 < index) :
    0 < a index ∧ a index ≤ max 1 (index - 1) := by
  induction index using Nat.strong_induction_on with
  | _ index ih =>
    rcases (show index = 1 ∨ 2 ≤ index by omega) with rfl | larger
    · decide
    obtain ⟨before, rfl⟩ : ∃ before, index = before + 1 := ⟨index - 1, by omega⟩
    obtain ⟨lower, upper⟩ := ih before (by omega) (by omega)
    have upper' : a before ≤ before := by omega
    by_cases even : (before + 1) % 2 = 0
    · rw [even_lookup (by omega) even lower upper']
      obtain ⟨pl, pu⟩ := ih (a before) (by omega) lower
      exact ⟨pl, by omega⟩
    · rw [odd_rank (by omega) (by omega)]
      have upperCount := List.count_le_length (l := pre before) (a := a before)
      rw [prefix_size] at upperCount
      exact ⟨List.count_pos_iff.mpr (prefix_member (by omega) le_rfl), by omega⟩

theorem read_even {index : ℕ} (positive : 0 < index) (even : (index + 1) % 2 = 0) :
    a (index + 1) = a (a index) := by
  obtain ⟨lower, upper⟩ := bounds index positive
  exact even_lookup positive even lower (by omega)

theorem rank_step (index label : ℕ) : (pre (index + 1)).count label =
    (pre index).count label + if a (index + 1) = label then 1 else 0 := by
  rw [prefix_step, List.count_append]
  by_cases equal : a (index + 1) = label <;> simp [equal]

theorem rank_monotone (label : ℕ) : Monotone (fun index => (pre index).count label) := by
  apply monotone_nat_of_le_succ
  intro index
  rw [rank_step]; omega

theorem odd_incr (i x : ℕ) :
    ((Finset.range (i+1)).filter fun j => j%2=0 ∧ a (j+1)=x).card =
      ((Finset.range i).filter fun j => j%2=0 ∧ a (j+1)=x).card +
      if i%2=0 ∧ a (i+1)=x then 1 else 0 := by
  rw [Finset.range_add_one,Finset.filter_insert]
  split_ifs <;> simp

theorem charge (i x : ℕ) :
    (pre ((pre (i+1)).count x)).count 1 ≤
      (pre ((pre i).count x)).count 1 +
        (if i%2=0 ∧ a (i+1)=x then 1 else 0) +
        (if a (i+1)=x ∧ a (i+3)=1 then 1 else 0) := by
  by_cases h : a (i+1)=x
  · rw [rank_step i x,if_pos h,rank_step]
    by_cases hi : i%2=0
    · rw [if_pos (And.intro hi h)]
      split_ifs <;> omega
    have ha : a (i+3) = a ((pre i).count x + 1) := by
      rw [read_even (index:=i+2) (by omega) (by omega),
        odd_rank (index:=i+1) (by omega) (by omega),h,rank_step,if_pos h]
    rw [ha]
    simp only [h, true_and]
    omega
  · rw [rank_step i x,if_neg h,Nat.add_zero]
    omega

/-- The two rows force distinct visits to 1. The initial 1 is extra. -/
theorem two_rows (n : ℕ) {x y : ℕ} (hne : x≠y) :
    1 + (pre ((pre n).count x)).count 1 + (pre ((pre n).count y)).count 1 ≤
    (pre (n+2)).count 1 +
      (((Finset.range n).filter fun j => j%2=0 ∧ a (j+1)=x).card +
       ((Finset.range n).filter fun j => j%2=0 ∧ a (j+1)=y).card) := by
  induction n with
  | zero => simp [pre, a]
  | succ i ih =>
    have hx := charge i x
    have hy := charge i y
    have pay :
        (if a (i+1)=x ∧ a (i+3)=1 then 1 else 0) +
        (if a (i+1)=y ∧ a (i+3)=1 then 1 else 0) ≤
        (if a (i+3)=1 then 1 else 0) := by
      split_ifs <;> omega
    rw [odd_incr,odd_incr,show i.succ+2=i+2+1 by omega,rank_step (i+2) 1,
      show i+2+1=i+3 by omega]
    omega

theorem two_products {n r s p q ones loss : ℕ} (hn : 2 ≤ n)
    (supply : n^3 ≤ (r*s)^2) (cost : 4^loss ≤ n)
    (fr : r ≤ 2^p) (fs : s ≤ 2^q)
    (transfer : 1+p+q ≤ ones+loss) :
    n+2 ≤ 2^ones := by
  have h : 2*(r*s) ≤ 2^ones * 2^loss := by
    calc
      _ ≤ 2*(2^p*2^q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul fr fs)
      _ = 2^(1+p+q) := by rw [pow_add,pow_add,pow_one,mul_assoc]
      _ ≤ 2^(ones+loss) := Nat.pow_le_pow_right (by decide) transfer
      _ = _ := pow_add _ _ _
  have bound : (2*n)^2*n ≤ (2^ones)^2*n := by
    calc
      _ = 4*n^3 := by ring
      _ ≤ 4*(r*s)^2 := Nat.mul_le_mul_left _ supply
      _ = (2*(r*s))^2 := by ring
      _ ≤ (2^ones*2^loss)^2 := Nat.pow_le_pow_left h 2
      _ = (2^ones)^2*4^loss := by
        rw [mul_pow,←pow_mul 2 loss 2,Nat.mul_comm loss,pow_mul 2 2 loss,show (2:ℕ)^2=4 by decide]
      _ ≤ _ := Nat.mul_le_mul_left _ cost
  have hsquare := Nat.le_of_mul_le_mul_right bound (by omega)
  have htwice : 2*n ≤ 2^ones := by
    by_contra! hf
    have := Nat.pow_lt_pow_left hf (by decide : 2≠0)
    omega
  omega

set_option maxRecDepth 25000 in
set_option maxHeartbeats 2000000 in
theorem first_ones : 21 ≤ (pre 162).count 1 := by
  decide +kernel

theorem small_bound {n : ℕ} (h : n ≤ 1048577) :
    n ≤ 2 ^ (pre n).count 1 := by
  have use_start (k q : ℕ) (hk : k ≤ n) (hq : q ≤ (pre k).count 1) (ht : n ≤ 2^q) :
      n ≤ 2 ^ (pre n).count 1 :=
    ht.trans (Nat.pow_le_pow_right (by decide) (hq.trans (rank_monotone 1 hk)))
  by_cases h1 : 162 ≤ n
  · exact use_start 162 21 h1 first_ones (by omega)
  by_cases h2 : 32 ≤ n
  · exact use_start 32 8 h2 (by decide +kernel) (by omega)
  by_cases h3 : 10 ≤ n
  · exact use_start 10 5 h3 (by decide +kernel) (by omega)
  by_cases h4 : 8 ≤ n
  · exact use_start 8 4 h4 (by decide +kernel) (by omega)
  by_cases h5 : 4 ≤ n
  · exact use_start 4 3 h5 (by decide +kernel) (by omega)
  by_cases h6 : 2 ≤ n
  · exact use_start 2 2 h6 (by decide +kernel) (by omega)
  exact use_start 0 0 (by omega) (by omega) (by omega)

/-- The two estimates imply a logarithmic lower bound, without any
assumption about which label realizes the maximum from one n to the next. -/
theorem ones_grow (supply : H1) (loss : H2) (n : ℕ) :
    n ≤ 2 ^ (pre n).count 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n ≤ 1048577
    · exact small_bound h
    obtain ⟨k,rfl⟩ : ∃ k : ℕ, n=k+2 := ⟨n-2,by omega⟩
    have large : 1048576 ≤ k := by omega
    obtain ⟨u,v,hu,hv,hne,wide⟩ := supply k large
    obtain ⟨x,y,_,_,ne,top,low⟩ := loss k large
    have mainbound := wide.trans (Nat.pow_le_pow_left (top u v hu hv hne) 2)
    have hl (z : ℕ) : (pre k).count z < k+2 := by
      have hz := List.count_le_length (l := pre k) (a := z)
      rw [prefix_size] at hz
      omega
    exact two_products (by omega) mainbound low (ih _ (hl x)) (ih _ (hl y)) (two_rows k ne)

theorem main : H1 → H2 → OMA.R_oeis_a364969_R1.H2 := by
  intro supply loss
  unfold OMA.R_oeis_a364969_R1.H2
  intro finite
  obtain ⟨b,hb⟩ := finite.bddAbove
  have const : ∀ t : ℕ, (pre (b+t)).count 1 = (pre b).count 1 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      have hx : a (b+t+1) ≠ 1 := by
        intro ha
        have bound : b+t+1 ≤ b := hb (show b+t+1 ∈ {n : ℕ | a n=1} from ha)
        omega
      rw [← Nat.add_assoc,rank_step,if_neg hx,Nat.add_zero,ih]
  have bad := ones_grow supply loss (b+(2^(pre b).count 1+1))
  rw [const] at bad
  omega

end OMA.R_oeis_a364969_R1_H2_R3
