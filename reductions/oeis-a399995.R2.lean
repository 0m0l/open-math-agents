import OMAStatements.S_oeis_a399995
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Find

-- Reduction oeis-a399995.R2 of Weinstein's earlier-pair-counting sequence
-- Credit: @Qwert-ly

/-!
# OEIS A399995, a shifted multiplicity criterion for the exclusion of 5 and 9

Source: https://oeis.org/A399995 (Joshua B. Weinstein). Statement by @max-otc.
The prefix certificate and pair-count updates adapt the R1 proof by
@aleksandralekseev78140-star (PR #122828). The positive-part shift idea
comes from @Cameron-Lyons, desk note #2925223.

At the first crossing of x > 54, the last old term p is followed by R ≥ x.
Translate the histogram of all old terms (including zeros) by d = x - p.
The unmatched multiplicities b i count the copies at i left after pairing
with the copies at i + d. We separate their total mass and their ordered
collisions. No estimates on record height or distinct support are assumed.
-/

namespace OMA.R_oeis_a399995_R2
open OMA.S_oeis_a399995 Finset

/-- At most three unmatched copies per four units of record height. -/
def H1 : Prop :=
  let t := fun k : ℕ => (lists k).getLast?.getD 0
  ∀ k x : ℕ, 54 < x → (∀ j ≤ k, t j < x) → x ≤ t (k+1) →
    let b := fun i : ℕ => (lists k).count i - (lists k).count (i + (x - t k))
    4 * (∑ i ∈ range (t k + 1), b i) ≤ 3 * t (k+1)

/-- Ordered pairs of distinct unmatched copies at the same value.
The bound 36 = 2 * (2 * 7 + 4) counts both cross terms, each with at most seven unordered pairs and four diagonal entries. -/
def H2 : Prop :=
  let t := fun k : ℕ => (lists k).getLast?.getD 0
  ∀ k x : ℕ, 54 < x → (∀ j ≤ k, t j < x) → x ≤ t (k+1) →
    let b := fun i : ℕ => (lists k).count i - (lists k).count (i + (x - t k))
    4 * ((∑ i ∈ range (t k + 1), b i * (b i - 1)) + 36) < 5 * t (k+1)

/-- Compare two products by charging losses to the two unmatched fibres. -/
theorem loss_product (a b u v : ℕ) :
    2 * (a * b) ≤ ((a - u)^2 + 2 * (a * v)) + ((b - v)^2 + 2 * (b * u)) := by
  have h₁ : a * b ≤ ((a-u)+u) * b := Nat.mul_le_mul_right _ (by omega)
  have h₂ : (a-u) * b ≤ (a-u) * ((b-v)+v) := Nat.mul_le_mul_left _ (by omega)
  have h₃ : (a-u) * v ≤ a * v := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have am (m n : ℕ) : 2 * (m*n) ≤ m^2 + n^2 := by
    rcases le_total m n with h | h
    · obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith
    · obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith
  linarith only [h₁,h₂,h₃,am (a-u) (b-v)]

/-- The shift comparison is valid for any histogram, even off the sequence.
Reflect i about p/2 so that both cross terms are bounded by the same convolution. -/
theorem shift_bound (c : ℕ → ℕ) (p d : ℕ) :
    let b := fun i : ℕ => c i - c (i+d)
    (∑ i ∈ range (p+1), c i * c (p-i)) ≤
      (∑ i ∈ range (p+1), b i) + (∑ i ∈ range (p+1), b i * (b i - 1)) +
      2 * (∑ i ∈ range (p+d+1), c i * c (p+d-i)) := by
  intro b
  let f := fun i : ℕ => b i ^ 2 + 2 * (c i * c (p+d-i))
  have h : (∑ i ∈ range (p+1), 2 * (c i * c (p-i))) ≤
      ∑ i ∈ range (p+1), (f i + f (p-i)) := by
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    dsimp only [f,b]
    rw [show p+d-i = (p-i)+d by omega, show p+d-(p-i) = i+d by omega]
    exact loss_product (c i) (c (p-i)) (c (i+d)) (c ((p-i)+d))
  have hr : (∑ i ∈ range (p+1), f (p-i)) = ∑ i ∈ range (p+1), f i :=
    sum_range_reflect f (p+1)
  rw [← mul_sum, sum_add_distrib, hr] at h
  have mono : (∑ i ∈ range (p+1), c i * c (p+d-i)) ≤
      ∑ i ∈ range (p+d+1), c i * c (p+d-i) :=
    sum_le_sum_of_subset (range_mono (by omega))
  have sq (m : ℕ) : m ^ 2 = m + m * (m - 1) := by
    cases m with
    | zero => rfl
    | succ m => rw [Nat.succ_sub_one]; ring
  have hf : (∑ i ∈ range (p+1), f i) =
      (∑ i ∈ range (p+1), b i) + (∑ i ∈ range (p+1), b i * (b i - 1)) +
      2 * (∑ i ∈ range (p+1), c i * c (p+d-i)) := by
    simp only [f, sq, sum_add_distrib, mul_sum]
  rw [hf] at h
  omega

/-- Inserting a value contributes a row, a column, and a possible diagonal
entry. Thus the ordered convolution counts the unordered pairs twice and
the diagonal once. -/
theorem ordered_count (ways : List ℕ → ℕ → ℕ)
    (empty : ∀ t, ways [] t = 0)
    (snoc : ∀ l x t, ways (l ++ [x]) t =
      ways l t + l.countP (fun i => decide (i+x=t))) (l : List ℕ) (t : ℕ) :
    (∑ i ∈ range (t+1), l.count i * l.count (t-i)) =
      2 * ways l t + if t%2 = 0 then l.count (t/2) else 0 := by
  induction l using List.reverseRecOn with
  | nil => simp [empty]
  | append_singleton l x ih =>
    let e := fun i : ℕ => if x = i then 1 else (0 : ℕ)
    have add (i : ℕ) : (l ++ [x]).count i = l.count i + e i := by
      simp only [List.count_append, List.count_singleton, beq_iff_eq, e]
    have row : (∑ i ∈ range (t+1), e i * l.count (t-i)) =
        l.countP (fun i => decide (i+x=t)) := by
      simp only [e, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_range, Nat.lt_succ_iff]
      by_cases hx : x ≤ t
      · rw [if_pos hx, List.count_eq_countP]
        apply List.countP_congr
        intro i _
        simp only [beq_iff_eq,decide_eq_true_eq]
        omega
      · rw [if_neg hx]
        simp [show (fun i : ℕ => decide (i+x=t)) = (fun _ => false) by
          funext i; simp [show i+x ≠ t by omega]]
    have col : (∑ i ∈ range (t+1), e (t-i) * l.count i) =
        l.countP (fun i => decide (i+x=t)) := by
      rw [← row, ← sum_range_reflect (fun i => e i * l.count (t-i)) (t+1)]
      apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      rw [Nat.add_sub_cancel, Nat.sub_sub_self (by omega)]
    have diag : (∑ i ∈ range (t+1), e i * e (t-i)) =
        if t%2 = 0 then e (t/2) else 0 := by
      simp only [e, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_range]
      split_ifs <;> omega
    have expand (i : ℕ) :
        (l ++ [x]).count i * (l ++ [x]).count (t-i) =
        l.count i * l.count (t-i) + e i * l.count (t-i) +
        e (t-i) * l.count i + e i * e (t-i) := by
      rw [add,add]; ring
    simp only [expand, sum_add_distrib]
    rw [ih, row, col, diag, snoc, add]
    split <;> omega

/-- Even if the diagonal value is repeated, seven unordered pairs allow
at most eighteen ordered pairs, since the diagonal count squares into the sum. -/
theorem few_pairs (l : List ℕ) (t n : ℕ) (hn : n ≤ 7)
    (he : (∑ i ∈ range (t+1), l.count i * l.count (t-i)) =
      2*n + if t%2 = 0 then l.count (t/2) else 0) :
    (∑ i ∈ range (t+1), l.count i * l.count (t-i)) ≤ 18 := by
  by_cases ht : t%2 = 0
  · have hh : l.count (t/2) * l.count (t - t/2) ≤
        ∑ i ∈ range (t+1), l.count i * l.count (t-i) :=
      single_le_sum (f := fun i => l.count i * l.count (t-i))
        (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega : t/2 < t+1))
    rw [if_pos ht] at he
    rw [show t - t/2 = t/2 by omega, he] at hh
    have h4 : l.count (t/2) ≤ 4 := by
      by_contra! h
      nlinarith
    omega
  · rw [if_neg ht] at he
    omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a399995.main := by
  intro mass collisions
  let pairs (l : List ℕ) (t : ℕ) : Finset (ℕ × ℕ) :=
    (range l.length ×ˢ range l.length).filter fun p =>
      p.1 < p.2 ∧ l.getD p.1 0 + l.getD p.2 0 = t

  let ways (l : List ℕ) (t : ℕ) := (pairs l t).card

  let col (l : List ℕ) (x t : ℕ) : Finset ℕ :=
    (range l.length).filter fun i => l.getD i 0 + x = t

  have old_get {l : List ℕ} (r : List ℕ) {i : ℕ} (hi : i < l.length) :
      (l ++ r).getD i 0 = l.getD i 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

  have last_get (l : List ℕ) (x : ℕ) :
      (l ++ [x]).getD l.length 0 = x := by
    simp [List.getD_eq_getElem?_getD]

  have mem_pairs {l : List ℕ} {t i j : ℕ} :
      (i,j) ∈ pairs l t ↔ i < j ∧ j < l.length ∧ l.getD i 0 + l.getD j 0 = t := by
    simp only [pairs, mem_filter, mem_product, mem_range]
    omega

  /- Appending a term preserves old pairs and adds precisely one column. -/
  have ways_snoc (l : List ℕ) (x t : ℕ) :
      ways (l ++ [x]) t = ways l t + (col l x t).card := by
    let C := col l x t ×ˢ ({l.length} : Finset ℕ)
    have hc (i j : ℕ) : (i,j) ∈ C ↔ (i < l.length ∧ l.getD i 0 + x = t) ∧ j = l.length := by
      simp [C, col, eq_comm]
    have he : pairs (l ++ [x]) t = pairs l t ∪ C := by
      ext ⟨i,j⟩
      simp only [mem_union, mem_pairs, hc, List.length_append, List.length_singleton]
      constructor
      · rintro ⟨hij,hj,hs⟩
        by_cases h : j < l.length
        · exact Or.inl ⟨hij,h,by simpa only [old_get _ (hij.trans h),old_get _ h] using hs⟩
        · have h' : j = l.length := by omega
          subst j
          exact Or.inr ⟨⟨hij,by simpa only [old_get _ hij,last_get] using hs⟩,rfl⟩
      · rintro (⟨hij,hj,hs⟩ | ⟨⟨hi,hs⟩,rfl⟩)
        · exact ⟨hij,by omega,by simpa only [old_get _ (hij.trans hj),old_get _ hj] using hs⟩
        · exact ⟨hi,by omega,by simpa only [old_get _ hi,last_get] using hs⟩
    have hd : Disjoint (pairs l t) C := by
      apply Finset.disjoint_left.mpr
      rintro ⟨i,j⟩ hp hq
      have := (mem_pairs.mp hp).2.1
      have := ((hc i j).mp hq).2
      omega
    simp only [ways, he, Finset.card_union_of_disjoint hd, C, Finset.card_product,
      Finset.card_singleton, Nat.mul_one]

  let v (i : ℕ) : ℕ := (lists i).getLast?.getD 0

  have len (i : ℕ) : (lists i).length = i+1 := by
    induction i with
    | zero => rfl
    | succ i ih => simp [lists, ih]

  have next_v (i : ℕ) : v (i+1) = next (lists i) := by
    simp [v,lists]

  have succ_ways (i : ℕ) : v (i+1) = ways (lists i) (v i) := next_v i

  have a_eq (i : ℕ) : a (i+1) = v i := by
    cases i with
    | zero => rfl
    | succ i =>
      simp only [a, Nat.add_sub_cancel, next_v, lists]
      rw [← len i, last_get]

  have hist_snoc (i : ℕ) : lists (i+1) = lists i ++ [v (i+1)] := by
    rw [next_v]; rfl

  have ways_mono (t : ℕ) : Monotone fun i => ways (lists i) t := by
    apply monotone_nat_of_le_succ
    intro i
    rw [hist_snoc, ways_snoc]
    omega

  have zero_head (i : ℕ) : (lists (i+1)).getD 0 0 = 0 ∧ (lists (i+1)).getD 1 0 = 0 := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [hist_snoc]
      have h := len (i+1)
      simpa only [old_get _ (show 0 < (lists (i+1)).length by omega),
        old_get _ (show 1 < (lists (i+1)).length by omega)] using ih

  have two_zeros (i x : ℕ) : 2 ≤ (col (lists (i+1)) x x).card := by
    have hz := zero_head i
    have le : ({0,1} : Finset ℕ) ⊆ col (lists (i+1)) x x := by
      intro y hy
      simp only [mem_insert,mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact mem_filter.mpr ⟨mem_range.mpr (by rw [len]; omega), by rw [hz.1,Nat.zero_add]⟩
      · exact mem_filter.mpr ⟨mem_range.mpr (by rw [len]; omega), by rw [hz.2,Nat.zero_add]⟩
    exact le_trans (by decide : 2 ≤ ({0,1} : Finset ℕ).card) (card_le_card le)

  have col_count (l : List ℕ) (x t : ℕ) :
      (col l x t).card = l.countP (fun d => decide (d+x=t)) := by
    have hr : (List.range l.length).toFinset = range l.length := by ext; simp
    have hl : (List.range l.length).map (fun i => l.getD i 0) = l := by
      apply List.ext_getElem
      · simp
      · intro i h₁ h₂
        simp [List.getD_eq_getElem?_getD,h₂]
    have hc := congrArg (List.countP (fun d : ℕ => decide (d+x=t))) hl
    dsimp only [col]
    rw [←hr,List.Nodup.card_eq_countP (List.nodup_range)]
    simpa only [List.countP_map,Function.comp_def] using hc

  have ordered (l : List ℕ) (t : ℕ) :
      (∑ i ∈ range (t+1), l.count i * l.count (t-i)) =
        2 * ways l t + if t%2 = 0 then l.count (t/2) else 0 := by
    apply ordered_count ways (fun _ => rfl)
    intro s x y
    rw [ways_snoc, col_count]

  /- In the prefix ending at p, the convolution at p counts at least
  2R ordered pairs. If x has at most seven old representations then the
  shifted bound forces at least 2R - 36 for the sum of squares of the unmatched counts. -/
  have crossing (k x : ℕ) (hx : 54 < x) (before : ∀ j ≤ k, v j < x)
      (after : x ≤ v (k+1)) : 8 ≤ ways (lists k) x := by
    by_contra! few
    have hm := mass k x hx before after
    have hc := collisions k x hx before after
    let c := fun i : ℕ => (lists k).count i
    let b := fun i : ℕ => c i - c (i + (x - v k))
    change 4 * (∑ i ∈ range (v k + 1), b i) ≤ 3 * v (k+1) at hm
    change 4 * ((∑ i ∈ range (v k + 1), b i * (b i - 1)) + 36) < 5 * v (k+1) at hc
    have hsmall : (∑ i ∈ range (x+1), c i * c (x-i)) ≤ 18 :=
      few_pairs _ _ _ (by omega : ways (lists k) x ≤ 7) (ordered (lists k) x)
    have hbig : 2 * v (k+1) ≤ ∑ i ∈ range (v k+1), c i * c (v k-i) := by
      unfold c
      rw [ordered, succ_ways]
      exact Nat.le_add_right _ _
    have bound := shift_bound c (v k) (x - v k)
    change (∑ i ∈ range (v k+1), c i * c (v k-i)) ≤
      (∑ i ∈ range (v k+1), b i) + (∑ i ∈ range (v k+1), b i * (b i - 1)) +
      2 * (∑ i ∈ range (v k + (x - v k) + 1), c i * c (v k + (x - v k) - i)) at bound
    rw [Nat.add_sub_of_le (before k le_rfl).le] at bound
    omega

  /- Every x above the certified band already has eight pairs in the
  prefix strictly before its first crossing, hence before any visit to x. -/
  have covered (j : ℕ) (hx : 54 < v j) : 8 ≤ ways (lists (j-1)) (v j) := by
    classical
    have ex : ∃ r, v j ≤ v r := ⟨j, le_rfl⟩
    have hle : Nat.find ex ≤ j := Nat.find_min' ex (le_refl (v j))
    have hr : v j ≤ v (Nat.find ex) := Nat.find_spec ex
    have hpos : 0 < Nat.find ex := by
      by_contra! he
      rw [show Nat.find ex = 0 by omega, show v 0 = 0 by rfl] at hr
      omega
    have hbefore (i : ℕ) (hi : i ≤ Nat.find ex - 1) : v i < v j :=
      Nat.lt_of_not_ge (Nat.find_min ex (show i < Nat.find ex by omega))
    have he := crossing (Nat.find ex - 1) (v j) hx hbefore (by
      rw [Nat.sub_add_cancel hpos]; exact hr)
    exact he.trans (ways_mono _ (by omega : Nat.find ex - 1 ≤ j-1))

  /- Pair count in a reversed prefix, executable using only equality and lists. -/
  let fast (t : ℕ) (r : List ℕ) : ℕ :=
    List.rec (motive := fun _ : List ℕ => ℕ) 0
      (fun x s acc => acc + s.countP (fun d => decide (d+x=t))) r

  have fast_correct (t : ℕ) (r : List ℕ) : fast t r = ways r.reverse t := by
    induction r with
    | nil => rfl
    | cons x r ih =>
      change fast t r + _ = ways (x::r).reverse t
      simp only [List.reverse_cons,ways_snoc,col_count,List.countP_reverse,ih]

  /- Validate proposed terms from the recurrence; the input is not assumed correct. -/
  let valid (r xs : List ℕ) : Bool :=
    List.rec (motive := fun _ : List ℕ => List ℕ → Bool) (fun _ => true)
      (fun x _ more p => (x == fast (p.reverse.getLast?.getD 0) p) && more (x::p)) xs r

  have valid_sound (tail r : List ℕ) (i : ℕ) (hr : r.reverse = lists i)
      (h : valid r tail = true) : r.reverse ++ tail = lists (i+tail.length) := by
    induction tail generalizing r i with
    | nil => simp [hr]
    | cons x xs ih =>
      obtain ⟨hx,hs⟩ := Bool.and_eq_true_iff.mp h
      have hx' : x = next (lists i) := by
        change (x == fast _ r) = true at hx
        rw [beq_iff_eq,fast_correct,hr] at hx
        exact hx
      have hn : (x::r).reverse = lists (i+1) := by simp [List.reverse_cons,hr,hx',lists]
      have he := ih (x::r) (i+1) hn hs
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
        Nat.add_right_comm i 1 xs.length,Nat.add_assoc] using he

  /- A finite set of old representations gives a permanent lower bound, not
  just a bound on the index of a possible counterexample. -/
  have buffered {i m : ℕ} (him : m < i) (hi : 2 ≤ i) :
      ways (lists m) (v i) + 2 ≤ v (i+1) := by
    obtain ⟨k,rfl⟩ : ∃ k : ℕ, i = k+1+1 := ⟨i-2,by omega⟩
    have hm : ways (lists m) (v (k+1+1)) ≤ ways (lists (k+1)) (v (k+1+1)) :=
      ways_mono _ (by omega : m ≤ k+1)
    have hc := two_zeros k (v (k+1+1))
    rw [succ_ways (k+1+1),hist_snoc (k+1),ways_snoc]
    omega

  let sample : List ℕ := [
      0,1,2,2,4,3,4,6,6,8,7,6,10,11,6,12,
      13,10,15,8,14,18,14,20,16,19,13,13,15,17,21,26,
      18,22,22,24,27,22,26,30,28,37,20,26,36,27,27]

  have checkpoint : [0] ++ sample = lists 47 := by
    exact valid_sound sample [0] 0 rfl (by decide)

  have sample9 : ∀ i : Fin 55, 6 ≤ i.val → 8 ≤ fast i.val ([0] ++ sample).reverse := by
    decide

  /- A 9 cannot follow a predecessor between 6 and 54 after the checkpoint. -/
  have guard9 (i : ℕ) (hi : 48 ≤ i) (hl : 6 ≤ v i) (hu : v i ≤ 54) : 10 ≤ v (i+1) := by
    have hr := sample9 ⟨v i, by omega⟩ hl
    change 8 ≤ fast (v i) ([0] ++ sample).reverse at hr
    rw [fast_correct,List.reverse_reverse,checkpoint] at hr
    have h := buffered (i:=i) (m:=47) (by omega) (by omega)
    omega

  /- The prefix ends with 27; the following term (the 49th) is 29. -/
  have start_val : v 48 = 29 := by
    rw [show 48 = 47+1 by decide,succ_ways]
    unfold v
    rw [← checkpoint]
    have h : fast (([0] ++ sample).getLast?.getD 0) ([0] ++ sample).reverse = 29 := by decide
    simpa only [fast_correct,List.reverse_reverse] using h

  have old_mem {i j : ℕ} (h : i ≤ j) : v i ∈ lists j := by
    induction j, h using Nat.le_induction with
    | base => cases i with
              | zero => decide
              | succ n => rw [hist_snoc n]; simp
    | succ j h ih => rw [hist_snoc j]; exact List.mem_append_left _ ih

  have prefix_info {i : ℕ} (hi : i ≤ 47) :
      v i ≤ 37 ∧ v i ≠ 5 ∧ v i ≠ 9 := by
    have hm := old_mem hi
    rw [← checkpoint] at hm
    have hg : ([0] ++ sample).all (fun x => decide (x ≤ 37 ∧ x ≠ 5 ∧ x ≠ 9)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hg _ hm)

  /- After the checkpoint, a predecessor in the certified band has
  eight old pairs. Larger predecessors have the crossing certificate.
  Appending the predecessor itself adds the two zero pairs. -/
  have tail (i : ℕ) (hi : 48 ≤ i) : 10 ≤ v i := by
    induction i, hi using Nat.le_induction with
    | base => rw [start_val]; decide
    | succ i hi ih =>
      by_cases h : v i ≤ 54
      · exact guard9 i hi (by omega) h
      · have old := covered i (by omega)
        have grow := buffered (i:=i) (m:=i-1) (by omega) (by omega)
        omega

  intro n hn
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = i+1 := ⟨n-1, by omega⟩
  rw [a_eq]
  by_cases hi : i ≤ 47
  · exact (prefix_info hi).2
  · have h := tail i (by omega)
    omega

end OMA.R_oeis_a399995_R2
