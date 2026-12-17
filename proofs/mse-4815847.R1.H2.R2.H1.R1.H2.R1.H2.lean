import OMAReductions.R_mse_4815847_R1_H2_R2_H1_R1_H2_R1

-- Basic row identities adapted from the canonical small-row proof by YOHSUKE-TAKAHASHI.

namespace PascalFiniteLeaf

open Finset OMA.S_mse_4815847

def mass (n : ℕ) (u v d : ℤ) : ℕ :=
  ∑ p ∈ (entries n).filter (fun p => u*(p.1:ℤ)+v*p.2 ≤ d), Nat.choose p.1 p.2

def total (n : ℕ) := 2^(n+1) - 2*(n+1)

def row (r : ℕ) (u v d : ℤ) : ℕ :=
  ∑ k ∈ Ioc 0 (r-1), if u*(r:ℤ)+v*k ≤ d then Nat.choose r k else 0

theorem mass_rows (n : ℕ) (u v d : ℤ) :
    mass n u v d = ∑ r ∈ range (n+1), row r u v d := by
  unfold mass entries row
  rw [sum_filter, sum_filter, sum_product]
  refine sum_congr rfl fun r hr => ?_
  rw [mem_range] at hr
  have he : ((range (n+1)).filter (fun k => 1 ≤ k ∧ k+1 ≤ r)) = Ioc 0 (r-1) := by
    ext k
    simp only [mem_filter, mem_range, mem_Ioc]
    omega
  rw [← he, sum_filter]

theorem mass_zero (u v d : ℤ) : mass 0 u v d = 0 := by simp [mass, entries]

theorem mass_succ (n : ℕ) (u v d : ℤ) :
    mass (n+1) u v d = mass n u v d + row (n+1) u v d := by
  simp only [mass_rows, sum_range_succ _ (n+1)]

def rowPrefix (r k : ℕ) := ∑ x ∈ Ioc 0 k, r.choose x

theorem rowPrefix_zero (r : ℕ) : rowPrefix r 0 = 0 := by simp [rowPrefix]
theorem rowPrefix_step (r k : ℕ) : rowPrefix r (k+1) = rowPrefix r k + r.choose (k+1) := by
  exact sum_Ioc_succ_top (a := 0) (b := k) (by omega) _

theorem full_row (n : ℕ) : rowPrefix (n+1) n + 2 = 2^(n+1) := by
  have h := Nat.sum_range_choose (n+1)
  rw [sum_range_succ] at h
  have hh : ∑ x ∈ range (n+1), (n+1).choose x = 1 + rowPrefix (n+1) n := by
    have he : range (n+1) = insert 0 (Ioc 0 n) := by ext x; simp
    rw [he,
      sum_insert (by simp), Nat.choose_zero_right, rowPrefix]
  rw [hh,Nat.choose_self] at h
  omega

theorem total_eq (n : ℕ) : mass n 0 0 0 = total n := by
  induction n with
  | zero => simp [mass_zero,total]
  | succ n ih =>
    rw [mass_succ, ih]
    have h : row (n+1) 0 0 0 = rowPrefix (n+1) n := by simp [row,rowPrefix]
    rw [h]
    have h₁ := full_row n
    have h₂ : n+1 ≤ 2^n := Nat.lt_two_pow_self (n := n)
    unfold total
    rw [pow_succ 2 (n+1),pow_succ 2 n]
    omega

theorem complement (n : ℕ) (u v d : ℤ) :
    mass n u v d + mass n (-u) (-v) (-d-1) = total n := by
  rw [← total_eq, mass_rows, mass_rows, mass_rows, ← sum_add_distrib]
  refine sum_congr rfl fun r hr => ?_
  unfold row
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  simp only [neg_mul, zero_mul, zero_add, le_refl, if_true]
  split_ifs <;> omega


/-- A short prefix evaluation that produces successive binomial coefficients by division. -/
def prefixTerms (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | t + 1, k, c => c + prefixTerms r t (k+1) (c * (r-k) / (k+1))

theorem prefixTerms_eq (r t k : ℕ) :
    prefixTerms r t k (r.choose k) = ∑ i ∈ range t, r.choose (k+i) := by
  induction t generalizing k with
  | zero => simp [prefixTerms]
  | succ t ih =>
      rw [sum_range_succ', prefixTerms, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (by omega), ih]
      simp only [Nat.add_zero]
      rw [Nat.add_comm]
      congr 1
      apply sum_congr rfl
      intro i _
      congr 1
      omega

lemma prefix_range (r k : ℕ) : rowPrefix r k = ∑ i ∈ range k, r.choose (1+i) := by
  unfold rowPrefix
  rw [show Ioc 0 k = Ico 1 (k+1) from by ext i; simp; omega, sum_Ico_eq_sum_range]
  simp

lemma prefix_split (r i j : ℕ) (h : i ≤ j) :
    rowPrefix r j = rowPrefix r i + ∑ k ∈ range (j-i), r.choose (i+1+k) := by
  simp only [prefix_range]
  conv_lhs => rw [show j = i+(j-i) by omega, sum_range_add]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [Nat.add_left_comm, Nat.add_assoc]

lemma even_half (m : ℕ) :
    (∑ i ∈ range m, (2*m).choose i) = ((2:ℕ)^(2*m) - (2*m).choose m)/2 := by
  let f := fun i => (2*m).choose i
  have reflected : (∑ i ∈ range m, f (m+1+i)) = ∑ i ∈ range m, f i := by
    refine (sum_range_reflect (fun j => f (m+1+j)) m).symm.trans ?_
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    dsimp [f]
    rw [show m+1+(m-1-i)=2*m-i by omega, Nat.choose_symm (by omega)]
  have total := Nat.sum_range_choose (2*m)
  change (∑ i ∈ range (2*m+1), f i) = _ at total
  rw [show 2*m+1=m+1+m by omega, sum_range_add, sum_range_succ, reflected] at total
  dsimp only [f] at total
  omega

lemma rangePrefix_plus (r k : ℕ) :
    (∑ i ∈ range (k+1), r.choose i) = 1+rowPrefix r k := by
  rw [sum_range_succ', prefix_range]
  simp [Nat.add_comm]

lemma prefix_base (r : ℕ) (hr : 1 ≤ r) :
    rowPrefix r ((r-1)/2) =
      (((1 <<< r) - (if r%2=0 then r.choose (r/2) else 0))/2) - 1 := by
  obtain ⟨m, rfl | rfl⟩ : ∃ m : ℕ, r=2*m ∨ r=2*m+1 := ⟨r/2, by omega⟩
  · have hmid : (2*m-1)/2+1=m := by omega
    have h := rangePrefix_plus (2*m) ((2*m-1)/2)
    rw [hmid, even_half] at h
    simp only [Nat.shiftLeft_eq, one_mul, show (2*m:ℕ)/2=m by omega,
      show (2*m:ℕ)%2=0 by omega, if_true]
    omega
  · have hmid : (2*m+1-1)/2=m := by omega
    have h := rangePrefix_plus (2*m+1) m
    rw [Nat.sum_range_choose_halfway] at h
    have hp : (2:ℕ)^(2*m+1) = 4^m * 2 := by rw [pow_succ, pow_mul]; rfl
    simp only [hmid, Nat.shiftLeft_eq, one_mul, hp, show (2*m+1)%2 ≠ 0 by omega, if_false,
      Nat.sub_zero, Nat.mul_div_cancel _ (by decide : 0 < 2)]
    omega

/-- Evaluate only the coefficients between the row midpoint and the cut. -/
def fastPrefix (r k : ℕ) : ℕ :=
  if r = 0 then 0 else
    let mid := (r-1)/2
    let initial := (((1 <<< r) - (if r%2=0 then Nat.fast_choose r (r/2) else 0))/2) - 1
    if k ≤ mid then
      initial - prefixTerms r (mid-k) (k+1) (Nat.fast_choose r (k+1))
    else
      initial + prefixTerms r (k-mid) (mid+1) (Nat.fast_choose r (mid+1))

theorem fastPrefix_eq (r k : ℕ) : fastPrefix r k = rowPrefix r k := by
  by_cases hr : r = 0
  · subst r
    simp only [fastPrefix, if_true, rowPrefix]
    symm
    exact sum_eq_zero fun k hk => Nat.choose_eq_zero_of_lt (mem_Ioc.mp hk).1
  have hR : 1 ≤ r := by omega
  unfold fastPrefix
  simp only [hr, if_false, Nat.fast_choose, ← Nat.choose_eq_descFactorial_div_factorial]
  rw [← prefix_base r hR]
  split_ifs with hk
  · rw [prefixTerms_eq]
    have hp := prefix_split r k ((r-1)/2) hk
    omega
  · rw [prefixTerms_eq]
    symm
    exact prefix_split r ((r-1)/2) k (by omega)

def offsetLo (j : ℕ) : ℕ := 7*j/3

def offsetHi (j : ℕ) : ℕ := if j = 0 then 0 else if j = 1 then 2 else (5*j-1)/2

def pref (n j h : ℕ) : ℕ := min (n-j-1) (n/2-3+h)

def massAt (n : ℕ) (offset : ℕ → ℕ) : ℕ :=
  ((List.range 24).map fun j => fastPrefix (n-j) (pref n j (offset j))).sum

def half (n : ℕ) : ℕ := (1 <<< n)-(n+1)

def totalEval (n : ℕ) : ℕ := (1 <<< (n+1)) - 2*(n+1)

lemma totalEval_eq (n : ℕ) : totalEval n = total n := by
  simp [totalEval, total, Nat.shiftLeft_eq]

lemma total_half (n : ℕ) : total n = 2 * half n := by
  have h := Nat.lt_two_pow_self (n := n)
  simp only [total, half, Nat.shiftLeft_eq, one_mul, pow_succ]
  omega

lemma massAt_eq (n : ℕ) (offset : ℕ → ℕ) :
    massAt n offset = ∑ j ∈ range 24, rowPrefix (n-j) (pref n j (offset j)) := by
  unfold massAt
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  simp only [fastPrefix_eq]

end PascalFiniteLeaf

namespace PascalFiniteLeaf

open Finset OMA.S_mse_4815847

lemma mass_le_total (n : ℕ) (a b d : ℤ) : mass n a b d ≤ total n := by
  rw [← total_eq]
  unfold mass
  simp only [zero_mul, zero_add, le_refl, filter_true]
  exact sum_le_sum_of_subset (filter_subset _ _)

set_option maxHeartbeats 8000000 in
lemma massTop (n : ℕ) (a b d : ℤ) (hn : 24 ≤ n) :
    mass n a b d = mass (n-24) a b d + ∑ j ∈ range 24, row (n-j) a b d := by
  let f := fun r => row r a b d
  have hsum : (∑ r ∈ range (n+1), f r) =
      (∑ r ∈ range (n-24+1), f r) + (∑ j ∈ range 24, f ((n-24+1)+j)) := by
    simpa only [show n-24+1+24=n+1 by omega] using sum_range_add f (n-24+1) 24
  have reflected : (∑ j ∈ range 24, f ((n-24+1)+j)) = ∑ j ∈ range 24, f (n-j) :=
    (sum_range_reflect (fun j => f ((n-24+1)+j)) 24).symm.trans <|
      sum_congr rfl fun j hj => congrArg f (by rw [mem_range] at hj; omega)
  simp only [mass_rows]
  exact hsum.trans (congrArg ((∑ r ∈ range (n-24+1), f r) + ·) reflected)

lemma rowLower {r t : ℕ} {a b d : ℤ} (ht : t ≤ r-1)
    (hc : ∀ k : ℕ, k ≤ t → a * r + b * k ≤ d) : rowPrefix r t ≤ row r a b d := by
  unfold rowPrefix row
  calc
    _ = ∑ k ∈ Ioc 0 t, (if a * r + b * k ≤ d then r.choose k else 0) := by
      apply sum_congr rfl
      intro k hk
      rw [if_pos (hc k (mem_Ioc.mp hk).2)]
    _ ≤ _ := sum_le_sum_of_subset (Ioc_subset_Ioc_right ht)

lemma rowUpper {r t : ℕ} {a b d : ℤ}
    (hc : ∀ k : ℕ, k ≤ r-1 → a * r + b * k ≤ d → k ≤ t) :
    row r a b d ≤ rowPrefix r t := by
  unfold rowPrefix row
  rw [← sum_filter]
  apply sum_le_sum_of_subset
  intro k hk
  obtain ⟨h, hc'⟩ := mem_filter.mp hk
  exact mem_Ioc.mpr ⟨(mem_Ioc.mp h).1, hc k (mem_Ioc.mp h).2 hc'⟩

def delta (n : ℕ) (a b d : ℤ) : ℤ := d-a*n-b*((n:ℤ)/2-3)

lemma lowerBound (n : ℕ) (a b d : ℤ) (hn : 24 ≤ n) (hb : 0 < b)
    (offset : ℕ → ℕ) (H : ∀ j : ℕ, j < 24 → b * offset j ≤ a*j + delta n a b d) :
    massAt n offset ≤ mass n a b d := by
  rw [massAt_eq, massTop n a b d hn]
  apply le_trans _ (Nat.le_add_left _ _)
  refine sum_le_sum fun j hj => ?_
  have hj' := mem_range.mp hj
  have hcast : ((n-j : ℕ) : ℤ) = (n:ℤ)-j := Nat.cast_sub (by omega)
  have hm : ((n/2-3 : ℕ) : ℤ) = (n:ℤ)/2-3 := by omega
  refine rowLower (min_le_left _ _) fun k hk => ?_
  have hk' : (k:ℤ) ≤ (n:ℤ)/2-3 + offset j := by
    have h' := hk.trans (min_le_right _ _)
    have h'' : (k:ℤ) ≤ ((n/2-3 : ℕ):ℤ) + (offset j:ℤ) := by exact_mod_cast h'
    rw [hm] at h''
    exact h''
  have hb' := mul_le_mul_of_nonneg_left hk' hb.le
  have h := H j hj'
  unfold delta at h
  rw [hcast]
  nlinarith only [hb', h]

lemma upperBound (n : ℕ) (a b d : ℤ) (hn : 24 ≤ n) (hb : 0 < b)
    (offset : ℕ → ℕ) (H : ∀ j : ℕ, j < 24 → a*j + delta n a b d < b * ((offset j:ℤ)+1)) :
    mass n a b d ≤ massAt n offset + totalEval (n-24) := by
  rw [massAt_eq, massTop n a b d hn, totalEval_eq, add_comm _ (total _)]
  refine Nat.add_le_add (mass_le_total _ _ _ _) (sum_le_sum fun j hj => ?_)
  have hj' := mem_range.mp hj
  have hcast : ((n-j : ℕ) : ℤ) = (n:ℤ)-j := Nat.cast_sub (by omega)
  have hm : ((n/2-3 : ℕ) : ℤ) = (n:ℤ)/2-3 := by omega
  refine rowUpper fun k hk hcut => le_min hk ?_
  by_contra! hlarge
  have hk' : (n:ℤ)/2-3 + offset j + 1 ≤ k := by omega
  have hb' := mul_le_mul_of_nonneg_left hk' hb.le
  have h := H j hj'
  unfold delta at h
  rw [hcast] at hcut
  nlinarith only [hb', h, hcut]

lemma noBalanced (n : ℕ) (a b d : ℤ) (h : mass n a b d ≠ half n) :
    (∑ p ∈ (entries n).filter (fun p => d < a*(p.1:ℤ)+b*p.2), p.1.choose p.2) ≠
      ∑ p ∈ (entries n).filter (fun p => a*(p.1:ℤ)+b*p.2 ≤ d), p.1.choose p.2 := by
  have htotal := complement n a b d
  rw [total_half] at htotal
  have hneg : mass n (-a) (-b) (-d-1) =
      ∑ p ∈ (entries n).filter (fun p => d < a*(p.1:ℤ)+b*p.2), p.1.choose p.2 := by
    unfold mass
    congr 1
    ext p
    simp only [mem_filter, neg_mul]
    apply and_congr_right
    intro _
    omega
  rw [hneg] at htotal
  intro he
  change _ = mass n a b d at he
  omega

end PascalFiniteLeaf

namespace PascalFiniteLeaf

def profile0 (j : ℕ) : ℕ := [0, 2, 4, 7, 9, 12, 14, 17, 19, 22, 24, 27, 29, 32, 34, 37, 39, 42, 44, 47, 49, 52, 54, 57].getD j 0

def profile1 (j : ℕ) : ℕ := [0, 2, 4, 7, 9, 11, 14, 16, 19, 21, 23, 26, 28, 31, 33, 35, 38, 40, 43, 45, 47, 50, 52, 55].getD j 0

def profile2 (j : ℕ) : ℕ := [0, 2, 4, 7, 9, 12, 14, 16, 19, 21, 24, 26, 29, 31, 33, 36, 38, 41, 43, 46, 48, 50, 53, 55].getD j 0

def profile3 (j : ℕ) : ℕ := [0, 2, 4, 7, 9, 12, 14, 17, 19, 21, 24, 26, 29, 31, 34, 36, 39, 41, 43, 46, 48, 51, 53, 56].getD j 0

def profile4 (j : ℕ) : ℕ := [0, 2, 4, 7, 9, 12, 14, 17, 19, 22, 24, 26, 29, 31, 34, 36, 39, 41, 43, 46, 48, 51, 53, 56].getD j 0

def profile5 (j : ℕ) : ℕ := [0, 2, 4, 7, 9, 12, 14, 17, 19, 21, 24, 26, 29, 31, 33, 36, 38, 41, 43, 45, 48, 50, 53, 55].getD j 0

def profile6 (j : ℕ) : ℕ := [0, 2, 4, 7, 9, 12, 14, 16, 19, 21, 23, 26, 28, 30, 33, 35, 37, 40, 42, 44, 47, 49, 51, 54].getD j 0

def profile7 (j : ℕ) : ℕ := [0, 2, 4, 7, 9, 11, 14, 16, 18, 21, 23, 26, 28, 30, 33, 35, 37, 40, 42, 45, 47, 49, 52, 54].getD j 0

def profile8 (j : ℕ) : ℕ := [0, 2, 4, 7, 9, 11, 14, 16, 19, 21, 23, 26, 28, 30, 33, 35, 37, 40, 42, 44, 47, 49, 51, 54].getD j 0

def profile9 (j : ℕ) : ℕ := [0, 2, 4, 7, 9, 11, 14, 16, 18, 21, 23, 25, 28, 30, 32, 35, 37, 39, 42, 44, 46, 49, 51, 53].getD j 0

lemma geo0 (a b δ : ℤ) (hb : 0 < b) (hSlope : 7*b ≤ 3*a)
    (hDelta : 0 ≤ δ) (_hCap : δ+2*a < 5*b) :
    ∀ j : ℕ, j < 24 → a*j+δ < b*((profile0 j:ℤ)+1) := by
  intro j hj
  interval_cases j <;> norm_num [profile0, List.getD] <;> linarith only [hb, hSlope, hDelta, _hCap]

lemma geo1 (a b δ : ℤ) (hb : 0 < b) (hSlope : 7*b ≤ 3*a)
    (hDelta : 0 ≤ δ) (_hCap : δ+2*a < 5*b) (_h0 : 5*a+δ < 12*b) :
    ∀ j : ℕ, j < 24 → a*j+δ < b*((profile1 j:ℤ)+1) := by
  intro j hj
  interval_cases j <;> norm_num [profile1, List.getD] <;> linarith only [hb, hSlope, hDelta, _hCap, _h0]

lemma geo2 (a b δ : ℤ) (hb : 0 < b) (hSlope : 7*b ≤ 3*a)
    (hDelta : 0 ≤ δ) (_hCap : δ+2*a < 5*b) (_h0 : 12*b ≤ 5*a+δ) (_h1 : 7*a+δ < 17*b) :
    ∀ j : ℕ, j < 24 → a*j+δ < b*((profile2 j:ℤ)+1) := by
  intro j hj
  interval_cases j <;> norm_num [profile2, List.getD] <;> linarith only [hb, hSlope, hDelta, _hCap, _h0, _h1]

lemma geo3 (a b δ : ℤ) (hb : 0 < b) (hSlope : 7*b ≤ 3*a)
    (hDelta : 0 ≤ δ) (_hCap : δ+2*a < 5*b) (_h0 : 12*b ≤ 5*a+δ) (_h1 : 17*b ≤ 7*a+δ) (_h2 : 9*a+δ < 22*b) :
    ∀ j : ℕ, j < 24 → a*j+δ < b*((profile3 j:ℤ)+1) := by
  intro j hj
  interval_cases j <;> norm_num [profile3, List.getD] <;> linarith only [hb, hSlope, hDelta, _hCap, _h0, _h1, _h2]

lemma geo4 (a b δ : ℤ) (hb : 0 < b) (hSlope : 7*b ≤ 3*a)
    (hDelta : 0 ≤ δ) (_hCap : δ+2*a < 5*b) (_h0 : 12*b ≤ 5*a+δ) (_h1 : 17*b ≤ 7*a+δ) (_h2 : 22*b ≤ 9*a+δ) :
    ∀ j : ℕ, j < 24 → b*profile4 j ≤ a*j+δ := by
  intro j hj
  interval_cases j <;> norm_num [profile4, List.getD] <;> linarith only [hb, hSlope, hDelta, _hCap, _h0, _h1, _h2]

lemma geo5 (a b δ : ℤ) (hb : 0 < b) (hSlope : 7*b ≤ 3*a)
    (hDelta : 0 ≤ δ) (_hCap : δ+2*a < 5*b) (_h0 : 12*b ≤ 5*a+δ) (_h1 : 17*b ≤ 7*a+δ) :
    ∀ j : ℕ, j < 24 → b*profile5 j ≤ a*j+δ := by
  intro j hj
  interval_cases j <;> norm_num [profile5, List.getD] <;> linarith only [hb, hSlope, hDelta, _hCap, _h0, _h1]

lemma geo6 (a b δ : ℤ) (hb : 0 < b) (hSlope : 7*b ≤ 3*a)
    (hDelta : 0 ≤ δ) (_hCap : δ+2*a < 5*b) (_h0 : 12*b ≤ 5*a+δ) :
    ∀ j : ℕ, j < 24 → b*profile6 j ≤ a*j+δ := by
  intro j hj
  interval_cases j <;> norm_num [profile6, List.getD] <;> linarith only [hb, hSlope, hDelta, _hCap, _h0]

lemma geo7 (a b δ : ℤ) (hb : 0 < b) (hSlope : 7*b ≤ 3*a)
    (hDelta : 0 ≤ δ) (_hCap : δ+2*a < 5*b) (_h0 : 5*a+δ < 12*b) (_h1 : 8*a+δ < 19*b) :
    ∀ j : ℕ, j < 24 → a*j+δ < b*((profile7 j:ℤ)+1) := by
  intro j hj
  interval_cases j <;> norm_num [profile7, List.getD] <;> linarith only [hb, hSlope, hDelta, _hCap, _h0, _h1]

lemma geo8 (a b δ : ℤ) (hb : 0 < b) (hSlope : 7*b ≤ 3*a)
    (hDelta : 0 ≤ δ) (_hCap : δ+2*a < 5*b) (_h0 : 5*a+δ < 12*b) (_h1 : 19*b ≤ 8*a+δ) :
    ∀ j : ℕ, j < 24 → b*profile8 j ≤ a*j+δ := by
  intro j hj
  interval_cases j <;> norm_num [profile8, List.getD] <;> linarith only [hb, hSlope, hDelta, _hCap, _h0, _h1]

lemma geo9 (a b δ : ℤ) (hb : 0 < b) (hSlope : 7*b ≤ 3*a)
    (hDelta : 0 ≤ δ) (_hCap : δ+2*a < 5*b) :
    ∀ j : ℕ, j < 24 → b*profile9 j ≤ a*j+δ := by
  intro j hj
  interval_cases j <;> norm_num [profile9, List.getD] <;> linarith only [hb, hSlope, hDelta, _hCap]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
lemma test0_0Chunk0 (m : ℕ) (hmlo : 151 ≤ m) (hmhi : m ≤ 158) :
    massAt (2*m) profile0 + totalEval (2*m-24) < half (2*m) := by
  interval_cases m <;> decide

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
lemma test0_0Chunk1 (m : ℕ) (hmlo : 159 ≤ m) (hmhi : m ≤ 166) :
    massAt (2*m) profile0 + totalEval (2*m-24) < half (2*m) := by
  interval_cases m <;> decide

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
lemma test0_0Chunk2 (m : ℕ) (hmlo : 167 ≤ m) (hmhi : m ≤ 174) :
    massAt (2*m) profile0 + totalEval (2*m-24) < half (2*m) := by
  interval_cases m <;> decide

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
lemma test0_0Chunk3 (m : ℕ) (hmlo : 175 ≤ m) (hmhi : m ≤ 182) :
    massAt (2*m) profile0 + totalEval (2*m-24) < half (2*m) := by
  interval_cases m <;> decide

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
lemma test0_0Chunk4 (m : ℕ) (hmlo : 183 ≤ m) (hmhi : m ≤ 190) :
    massAt (2*m) profile0 + totalEval (2*m-24) < half (2*m) := by
  interval_cases m <;> decide

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
lemma test0_0Chunk5 (m : ℕ) (hmlo : 191 ≤ m) (hmhi : m ≤ 198) :
    massAt (2*m) profile0 + totalEval (2*m-24) < half (2*m) := by
  interval_cases m <;> decide

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
lemma test0_0Chunk6 (m : ℕ) (hmlo : 199 ≤ m) (hmhi : m ≤ 206) :
    massAt (2*m) profile0 + totalEval (2*m-24) < half (2*m) := by
  interval_cases m <;> decide

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
lemma test0_0Chunk7 (m : ℕ) (hmlo : 207 ≤ m) (hmhi : m ≤ 209) :
    massAt (2*m) profile0 + totalEval (2*m-24) < half (2*m) := by
  interval_cases m <;> decide

lemma test0_0 (m : ℕ) (hmlo : 151 ≤ m) (hmhi : m ≤ 209) :
    massAt (2*m) profile0 + totalEval (2*m-24) < half (2*m) := by
  by_cases upper0 : m ≤ 158
  · exact test0_0Chunk0 m (by omega) upper0
  ·
    by_cases upper1 : m ≤ 166
    · exact test0_0Chunk1 m (by omega) upper1
    ·
      by_cases upper2 : m ≤ 174
      · exact test0_0Chunk2 m (by omega) upper2
      ·
        by_cases upper3 : m ≤ 182
        · exact test0_0Chunk3 m (by omega) upper3
        ·
          by_cases upper4 : m ≤ 190
          · exact test0_0Chunk4 m (by omega) upper4
          ·
            by_cases upper5 : m ≤ 198
            · exact test0_0Chunk5 m (by omega) upper5
            ·
              by_cases upper6 : m ≤ 206
              · exact test0_0Chunk6 m (by omega) upper6
              ·
                exact test0_0Chunk7 m (by omega) hmhi

lemma run0 (m : ℕ) (hmlo : 151 ≤ m) (hmhi : m ≤ 209)
    (a b d : ℤ) (hb : 0 < b) (hSlope : 7*b ≤ 3*a)
    (hDelta : 0 ≤ delta (2*m) a b d) (hCap : delta (2*m) a b d + 2*a < 5*b) :
    mass (2*m) a b d ≠ half (2*m) := by
  have hn : 24 ≤ 2*m := by omega
  exact ne_of_lt ((upperBound (2*m) a b d hn hb profile0 (geo0 a b (delta (2*m) a b d) hb hSlope hDelta hCap)).trans_lt (test0_0 m hmlo hmhi))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
lemma test1_1 (m : ℕ) (hmlo : 210 ≤ m) (hmhi : m ≤ 210) :
    massAt (2*m) profile1 + totalEval (2*m-24) < half (2*m) := by
  interval_cases m
  decide

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
lemma test1_2 (m : ℕ) (hmlo : 210 ≤ m) (hmhi : m ≤ 210) :
    massAt (2*m) profile2 + totalEval (2*m-24) < half (2*m) := by
  interval_cases m
  decide

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
lemma test1_3 (m : ℕ) (hmlo : 210 ≤ m) (hmhi : m ≤ 210) :
    massAt (2*m) profile3 + totalEval (2*m-24) < half (2*m) := by
  interval_cases m
  decide

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
lemma test1_4 (m : ℕ) (hmlo : 210 ≤ m) (hmhi : m ≤ 210) :
    half (2*m) < massAt (2*m) profile4 := by
  interval_cases m
  decide

lemma run1 (m : ℕ) (hmlo : 210 ≤ m) (hmhi : m ≤ 210)
    (a b d : ℤ) (hb : 0 < b) (hSlope : 7*b ≤ 3*a)
    (hDelta : 0 ≤ delta (2*m) a b d) (hCap : delta (2*m) a b d + 2*a < 5*b) :
    mass (2*m) a b d ≠ half (2*m) := by
  have hn : 24 ≤ 2*m := by omega
  by_cases branch0 : 5*a+delta (2*m) a b d < 12*b
  · exact ne_of_lt ((upperBound (2*m) a b d hn hb profile1 (geo1 a b (delta (2*m) a b d) hb hSlope hDelta hCap branch0)).trans_lt (test1_1 m hmlo hmhi))
  · have branch0' := le_of_not_gt branch0
    by_cases branch1 : 7*a+delta (2*m) a b d < 17*b
    · exact ne_of_lt ((upperBound (2*m) a b d hn hb profile2 (geo2 a b (delta (2*m) a b d) hb hSlope hDelta hCap branch0' branch1)).trans_lt (test1_2 m hmlo hmhi))
    · have branch1' := le_of_not_gt branch1
      by_cases branch2 : 9*a+delta (2*m) a b d < 22*b
      · exact ne_of_lt ((upperBound (2*m) a b d hn hb profile3 (geo3 a b (delta (2*m) a b d) hb hSlope hDelta hCap branch0' branch1' branch2)).trans_lt (test1_3 m hmlo hmhi))
      · have branch2' := le_of_not_gt branch2
        exact ne_of_gt ((test1_4 m hmlo hmhi).trans_le (lowerBound (2*m) a b d hn hb profile4 (geo4 a b (delta (2*m) a b d) hb hSlope hDelta hCap branch0' branch1' branch2')))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
lemma test2_1 (m : ℕ) (hmlo : 211 ≤ m) (hmhi : m ≤ 211) :
    massAt (2*m) profile1 + totalEval (2*m-24) < half (2*m) := by
  interval_cases m
  decide

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
lemma test2_2 (m : ℕ) (hmlo : 211 ≤ m) (hmhi : m ≤ 211) :
    massAt (2*m) profile2 + totalEval (2*m-24) < half (2*m) := by
  interval_cases m
  decide

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
lemma test2_5 (m : ℕ) (hmlo : 211 ≤ m) (hmhi : m ≤ 211) :
    half (2*m) < massAt (2*m) profile5 := by
  interval_cases m
  decide

lemma run2 (m : ℕ) (hmlo : 211 ≤ m) (hmhi : m ≤ 211)
    (a b d : ℤ) (hb : 0 < b) (hSlope : 7*b ≤ 3*a)
    (hDelta : 0 ≤ delta (2*m) a b d) (hCap : delta (2*m) a b d + 2*a < 5*b) :
    mass (2*m) a b d ≠ half (2*m) := by
  have hn : 24 ≤ 2*m := by omega
  by_cases branch0 : 5*a+delta (2*m) a b d < 12*b
  · exact ne_of_lt ((upperBound (2*m) a b d hn hb profile1 (geo1 a b (delta (2*m) a b d) hb hSlope hDelta hCap branch0)).trans_lt (test2_1 m hmlo hmhi))
  · have branch0' := le_of_not_gt branch0
    by_cases branch1 : 7*a+delta (2*m) a b d < 17*b
    · exact ne_of_lt ((upperBound (2*m) a b d hn hb profile2 (geo2 a b (delta (2*m) a b d) hb hSlope hDelta hCap branch0' branch1)).trans_lt (test2_2 m hmlo hmhi))
    · have branch1' := le_of_not_gt branch1
      exact ne_of_gt ((test2_5 m hmlo hmhi).trans_le (lowerBound (2*m) a b d hn hb profile5 (geo5 a b (delta (2*m) a b d) hb hSlope hDelta hCap branch0' branch1')))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
lemma test3_1Chunk0 (m : ℕ) (hmlo : 212 ≤ m) (hmhi : m ≤ 219) :
    massAt (2*m) profile1 + totalEval (2*m-24) < half (2*m) := by
  interval_cases m <;> decide

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
lemma test3_1Chunk1 (m : ℕ) (hmlo : 220 ≤ m) (hmhi : m ≤ 227) :
    massAt (2*m) profile1 + totalEval (2*m-24) < half (2*m) := by
  interval_cases m <;> decide

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
lemma test3_1Chunk2 (m : ℕ) (hmlo : 228 ≤ m) (hmhi : m ≤ 228) :
    massAt (2*m) profile1 + totalEval (2*m-24) < half (2*m) := by
  interval_cases m
  decide

lemma test3_1 (m : ℕ) (hmlo : 212 ≤ m) (hmhi : m ≤ 228) :
    massAt (2*m) profile1 + totalEval (2*m-24) < half (2*m) := by
  by_cases upper0 : m ≤ 219
  · exact test3_1Chunk0 m (by omega) upper0
  ·
    by_cases upper1 : m ≤ 227
    · exact test3_1Chunk1 m (by omega) upper1
    ·
      exact test3_1Chunk2 m (by omega) hmhi

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
lemma test3_6Chunk0 (m : ℕ) (hmlo : 212 ≤ m) (hmhi : m ≤ 219) :
    half (2*m) < massAt (2*m) profile6 := by
  interval_cases m <;> decide

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
lemma test3_6Chunk1 (m : ℕ) (hmlo : 220 ≤ m) (hmhi : m ≤ 227) :
    half (2*m) < massAt (2*m) profile6 := by
  interval_cases m <;> decide

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
lemma test3_6Chunk2 (m : ℕ) (hmlo : 228 ≤ m) (hmhi : m ≤ 228) :
    half (2*m) < massAt (2*m) profile6 := by
  interval_cases m
  decide

lemma test3_6 (m : ℕ) (hmlo : 212 ≤ m) (hmhi : m ≤ 228) :
    half (2*m) < massAt (2*m) profile6 := by
  by_cases upper0 : m ≤ 219
  · exact test3_6Chunk0 m (by omega) upper0
  ·
    by_cases upper1 : m ≤ 227
    · exact test3_6Chunk1 m (by omega) upper1
    ·
      exact test3_6Chunk2 m (by omega) hmhi

lemma run3 (m : ℕ) (hmlo : 212 ≤ m) (hmhi : m ≤ 228)
    (a b d : ℤ) (hb : 0 < b) (hSlope : 7*b ≤ 3*a)
    (hDelta : 0 ≤ delta (2*m) a b d) (hCap : delta (2*m) a b d + 2*a < 5*b) :
    mass (2*m) a b d ≠ half (2*m) := by
  have hn : 24 ≤ 2*m := by omega
  by_cases branch0 : 5*a+delta (2*m) a b d < 12*b
  · exact ne_of_lt ((upperBound (2*m) a b d hn hb profile1 (geo1 a b (delta (2*m) a b d) hb hSlope hDelta hCap branch0)).trans_lt (test3_1 m hmlo hmhi))
  · have branch0' := le_of_not_gt branch0
    exact ne_of_gt ((test3_6 m hmlo hmhi).trans_le (lowerBound (2*m) a b d hn hb profile6 (geo6 a b (delta (2*m) a b d) hb hSlope hDelta hCap branch0')))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
lemma test4_7 (m : ℕ) (hmlo : 229 ≤ m) (hmhi : m ≤ 229) :
    massAt (2*m) profile7 + totalEval (2*m-24) < half (2*m) := by
  interval_cases m
  decide

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
lemma test4_8 (m : ℕ) (hmlo : 229 ≤ m) (hmhi : m ≤ 229) :
    half (2*m) < massAt (2*m) profile8 := by
  interval_cases m
  decide

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
lemma test4_6 (m : ℕ) (hmlo : 229 ≤ m) (hmhi : m ≤ 229) :
    half (2*m) < massAt (2*m) profile6 := by
  interval_cases m
  decide

lemma run4 (m : ℕ) (hmlo : 229 ≤ m) (hmhi : m ≤ 229)
    (a b d : ℤ) (hb : 0 < b) (hSlope : 7*b ≤ 3*a)
    (hDelta : 0 ≤ delta (2*m) a b d) (hCap : delta (2*m) a b d + 2*a < 5*b) :
    mass (2*m) a b d ≠ half (2*m) := by
  have hn : 24 ≤ 2*m := by omega
  by_cases branch0 : 5*a+delta (2*m) a b d < 12*b
  · by_cases branch1 : 8*a+delta (2*m) a b d < 19*b
    · exact ne_of_lt ((upperBound (2*m) a b d hn hb profile7 (geo7 a b (delta (2*m) a b d) hb hSlope hDelta hCap branch0 branch1)).trans_lt (test4_7 m hmlo hmhi))
    · have branch1' := le_of_not_gt branch1
      exact ne_of_gt ((test4_8 m hmlo hmhi).trans_le (lowerBound (2*m) a b d hn hb profile8 (geo8 a b (delta (2*m) a b d) hb hSlope hDelta hCap branch0 branch1')))
  · have branch0' := le_of_not_gt branch0
    exact ne_of_gt ((test4_6 m hmlo hmhi).trans_le (lowerBound (2*m) a b d hn hb profile6 (geo6 a b (delta (2*m) a b d) hb hSlope hDelta hCap branch0')))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
lemma test5_9Chunk0 (m : ℕ) (hmlo : 230 ≤ m) (hmhi : m ≤ 237) :
    half (2*m) < massAt (2*m) profile9 := by
  interval_cases m <;> decide

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
lemma test5_9Chunk1 (m : ℕ) (hmlo : 238 ≤ m) (hmhi : m ≤ 245) :
    half (2*m) < massAt (2*m) profile9 := by
  interval_cases m <;> decide

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
lemma test5_9Chunk2 (m : ℕ) (hmlo : 246 ≤ m) (hmhi : m ≤ 253) :
    half (2*m) < massAt (2*m) profile9 := by
  interval_cases m <;> decide

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
lemma test5_9Chunk3 (m : ℕ) (hmlo : 254 ≤ m) (hmhi : m ≤ 261) :
    half (2*m) < massAt (2*m) profile9 := by
  interval_cases m <;> decide

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
lemma test5_9Chunk4 (m : ℕ) (hmlo : 262 ≤ m) (hmhi : m ≤ 269) :
    half (2*m) < massAt (2*m) profile9 := by
  interval_cases m <;> decide

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
lemma test5_9Chunk5 (m : ℕ) (hmlo : 270 ≤ m) (hmhi : m ≤ 277) :
    half (2*m) < massAt (2*m) profile9 := by
  interval_cases m <;> decide

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
lemma test5_9Chunk6 (m : ℕ) (hmlo : 278 ≤ m) (hmhi : m ≤ 285) :
    half (2*m) < massAt (2*m) profile9 := by
  interval_cases m <;> decide

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
lemma test5_9Chunk7 (m : ℕ) (hmlo : 286 ≤ m) (hmhi : m ≤ 293) :
    half (2*m) < massAt (2*m) profile9 := by
  interval_cases m <;> decide

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
lemma test5_9Chunk8 (m : ℕ) (hmlo : 294 ≤ m) (hmhi : m ≤ 301) :
    half (2*m) < massAt (2*m) profile9 := by
  interval_cases m <;> decide

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
lemma test5_9Chunk9 (m : ℕ) (hmlo : 302 ≤ m) (hmhi : m ≤ 309) :
    half (2*m) < massAt (2*m) profile9 := by
  interval_cases m <;> decide

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
lemma test5_9Chunk10 (m : ℕ) (hmlo : 310 ≤ m) (hmhi : m ≤ 317) :
    half (2*m) < massAt (2*m) profile9 := by
  interval_cases m <;> decide

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
lemma test5_9Chunk11 (m : ℕ) (hmlo : 318 ≤ m) (hmhi : m ≤ 325) :
    half (2*m) < massAt (2*m) profile9 := by
  interval_cases m <;> decide

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
lemma test5_9Chunk12 (m : ℕ) (hmlo : 326 ≤ m) (hmhi : m ≤ 333) :
    half (2*m) < massAt (2*m) profile9 := by
  interval_cases m <;> decide

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
lemma test5_9Chunk13 (m : ℕ) (hmlo : 334 ≤ m) (hmhi : m ≤ 341) :
    half (2*m) < massAt (2*m) profile9 := by
  interval_cases m <;> decide

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
lemma test5_9Chunk14 (m : ℕ) (hmlo : 342 ≤ m) (hmhi : m ≤ 349) :
    half (2*m) < massAt (2*m) profile9 := by
  interval_cases m <;> decide

lemma test5_9 (m : ℕ) (hmlo : 230 ≤ m) (hmhi : m ≤ 349) :
    half (2*m) < massAt (2*m) profile9 := by
  by_cases upper0 : m ≤ 237
  · exact test5_9Chunk0 m (by omega) upper0
  ·
    by_cases upper1 : m ≤ 245
    · exact test5_9Chunk1 m (by omega) upper1
    ·
      by_cases upper2 : m ≤ 253
      · exact test5_9Chunk2 m (by omega) upper2
      ·
        by_cases upper3 : m ≤ 261
        · exact test5_9Chunk3 m (by omega) upper3
        ·
          by_cases upper4 : m ≤ 269
          · exact test5_9Chunk4 m (by omega) upper4
          ·
            by_cases upper5 : m ≤ 277
            · exact test5_9Chunk5 m (by omega) upper5
            ·
              by_cases upper6 : m ≤ 285
              · exact test5_9Chunk6 m (by omega) upper6
              ·
                by_cases upper7 : m ≤ 293
                · exact test5_9Chunk7 m (by omega) upper7
                ·
                  by_cases upper8 : m ≤ 301
                  · exact test5_9Chunk8 m (by omega) upper8
                  ·
                    by_cases upper9 : m ≤ 309
                    · exact test5_9Chunk9 m (by omega) upper9
                    ·
                      by_cases upper10 : m ≤ 317
                      · exact test5_9Chunk10 m (by omega) upper10
                      ·
                        by_cases upper11 : m ≤ 325
                        · exact test5_9Chunk11 m (by omega) upper11
                        ·
                          by_cases upper12 : m ≤ 333
                          · exact test5_9Chunk12 m (by omega) upper12
                          ·
                            by_cases upper13 : m ≤ 341
                            · exact test5_9Chunk13 m (by omega) upper13
                            ·
                              exact test5_9Chunk14 m (by omega) hmhi

lemma run5 (m : ℕ) (hmlo : 230 ≤ m) (hmhi : m ≤ 349)
    (a b d : ℤ) (hb : 0 < b) (hSlope : 7*b ≤ 3*a)
    (hDelta : 0 ≤ delta (2*m) a b d) (hCap : delta (2*m) a b d + 2*a < 5*b) :
    mass (2*m) a b d ≠ half (2*m) := by
  have hn : 24 ≤ 2*m := by omega
  exact ne_of_gt ((test5_9 m hmlo hmhi).trans_le (lowerBound (2*m) a b d hn hb profile9 (geo9 a b (delta (2*m) a b d) hb hSlope hDelta hCap)))

lemma finiteBand (m : ℕ) (hL : 151 ≤ m) (hU : m ≤ 349)
    (a b d : ℤ) (hb : 0 < b) (hSlope : 7*b ≤ 3*a)
    (hDelta : 0 ≤ delta (2*m) a b d) (hCap : delta (2*m) a b d + 2*a < 5*b) :
    mass (2*m) a b d ≠ half (2*m) := by
  by_cases upper0 : m ≤ 209
  · exact run0 m (by omega) upper0 a b d hb hSlope hDelta hCap
  ·
    by_cases upper1 : m ≤ 210
    · exact run1 m (by omega) upper1 a b d hb hSlope hDelta hCap
    ·
      by_cases upper2 : m ≤ 211
      · exact run2 m (by omega) upper2 a b d hb hSlope hDelta hCap
      ·
        by_cases upper3 : m ≤ 228
        · exact run3 m (by omega) upper3 a b d hb hSlope hDelta hCap
        ·
          by_cases upper4 : m ≤ 229
          · exact run4 m (by omega) upper4 a b d hb hSlope hDelta hCap
          · exact run5 m (by omega) hU a b d hb hSlope hDelta hCap
end PascalFiniteLeaf

open PascalFiniteLeaf

theorem OMA.solution : OMA.R_mse_4815847_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro n hn he a b d _ hb _ _ _ _ _ _ _ _ _ hLower hUpper hSlope hnMax
  let m := n / 2
  have hm : n = 2*m := by dsimp [m]; omega
  have hL : 151 ≤ m := by omega
  have hU : m ≤ 349 := by omega
  have hFloor : 0 ≤ delta n a b d := by
    unfold delta
    linarith only [hLower]
  have hCap : delta n a b d + 2*a < 5*b := by
    unfold delta
    nlinarith only [hUpper]
  apply noBalanced n a b d
  rw [hm]
  exact finiteBand m hL hU a b d hb hSlope (hm ▸ hFloor) (hm ▸ hCap)
