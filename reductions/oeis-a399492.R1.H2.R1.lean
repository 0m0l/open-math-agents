import OMAReductions.R_oeis_a399492_R1
import Mathlib

/-!
# Step-echo growth from local bounds on gaps

This reduces the large-gap multiplicity estimate in Paul Agyemang's
A399492 to two bounds on consecutive gaps. Write d i = a (i+1) - a i.
A new gap has to be at most a fixed multiple of the preceding two
gaps combined. Also, every block of some fixed length must have total
width at least that of every gap preceding it. Both remain open.

The two hypotheses imply that each adjacent pair has sum at least a
fixed fraction of the running maximum. The main estimate, `peak_bound`,
uses just that fraction. It permits jumps across unvisited values and
does not require consecutive output values from the first visit to a row.

* Count the pairs of vertices within distance D by their left endpoints.
  After the first gap above H, a much smaller query length x can gain
  new representations only from singleton gaps. If it occurs again, it
  must already have had many representations before the crossing.
* A high-high edge can be charged to two rows of large representation
  count. The rows are its source and the preceding gap. Their ordered
  pair determines the edge. At a first crossing these two counts show
  that a peak much larger than the square-root scale would force the
  time spent below every height M to be O(M^(17/16)).
* Under that sparse bound, a peak above t^16 rules out all later gaps
  between t^2 and t^14. Overlap the forbidden intervals. Except for
  O(t^6) edges before height t^16, every edge then touches a bounded
  set of labels. A frequent small label emits a long consecutive interval,
  and almost all those outputs must have small successors.
* Disjoint bands of word lengths give too many representations before
  the first possible queries of those widths. The contradiction gives
  the peak bound and hence the required squared-width estimate.

By @NIGHTPURI. The recurrence and injectivity arguments in `sequence_data`
are adapted from Yu Masumoto's parent reduction in PR 124713.
https://github.com/lefttosolve2/open-math-agents/pull/124713
https://oeis.org/A399492
-/

/-! ## The recurrence and a cutoff for nonsingleton representations -/

open Finset OMA.S_oeis_a399492

namespace StepEcho

/- The array recurrence and the proof of injectivity of consecutive pairs
   follow Yu Masumoto, PR 124713. -/
set_option maxHeartbeats 900000 in
lemma sequence_data :
    ∃ d : ℕ → ℕ, ∃ r : ℕ → ℕ → ℕ,
    (∀ i, a (i+1) = a i + d i) ∧ StrictMono a ∧
    (∀ n x, r n x = 1 + (((range (n+1)) ×ˢ (range (n+1))).filter
      fun z : ℕ × ℕ => z.1 < z.2 ∧ a z.2 - a z.1 = x).card) ∧
    (∀ i, d (i+1) = r (i+1) (d i)) ∧
    (∀ i, 0 < d i ∧ d i ≤ i+1) ∧
    Function.Injective (fun i => (d i,d (i+1))) := by
  have size_prefix (n : ℕ) : (termsThrough n).size = n+1 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _|_|n
      · rfl
      · rfl
      · simpa only [termsThrough,Array.size_push] using congrArg (·+1) (ih (n+1) (by omega))

  have old_value (n i : ℕ) (hi : i ≤ n) :
      (termsThrough (n+1))[i]! = (termsThrough n)[i]! := by
    cases n with
    | zero => have : i = 0 := by omega
              subst i; rfl
    | succ n =>
      have in0 : i < (termsThrough (n+1)).size := by rw [size_prefix]; omega
      have in1 : i < (termsThrough (n+2)).size := by rw [size_prefix]; omega
      rw [getElem!_pos (termsThrough (n+2)) i in1,getElem!_pos (termsThrough (n+1)) i in0]
      simp only [termsThrough,Array.getElem_push_lt in0]

  have prefix_eq (n i : ℕ) (hi : i ≤ n) : (termsThrough n)[i]! = a i := by
    induction n with
    | zero =>
      obtain rfl : i = 0 := by omega
      rfl
    | succ n ih =>
      by_cases lt : i ≤ n
      · exact (old_value n i lt).trans (ih lt)
      · obtain rfl : i = n+1 := by omega
        rfl

  let gap (i : ℕ) : ℕ := a (i+1)-a i

  let pairs (n D : ℕ) : Finset (ℕ×ℕ) :=
    ((range (n+1)) ×ˢ (range (n+1))).filter fun z => z.1 < z.2 ∧ a z.2-a z.1 = D

  have next_eq (n : ℕ) : a (n+2) = a (n+1)+1+(pairs (n+1) (gap n)).card := by
    let A := termsThrough (n+1)
    let x := A[n+1]!
    let D := x-A[n]!
    let source := ((range (n+2)) ×ˢ (range (n+2))).filter fun z : ℕ×ℕ => z.1 < z.2 ∧ A[z.2]!-A[z.1]! = D
    have heq : source = pairs (n+1) (gap n) := by
      ext z
      simp only [source,pairs,mem_filter,mem_product,mem_range]
      apply and_congr_right
      rintro ⟨h1,h2⟩
      simp only [A,x,D,gap,prefix_eq (n+1) _ (by omega : z.1 ≤ n+1),
        prefix_eq (n+1) _ (by omega : z.2 ≤ n+1),
        prefix_eq (n+1) _ le_rfl,prefix_eq (n+1) n (by omega)]
    have hs : A.size = n+2 := size_prefix _
    change (A.push (x+1+source.card))[n+2]! = _
    have hn : n+2 < (A.push (x+1+source.card)).size := by simp [hs]
    rw [getElem!_pos (A.push (x+1+source.card)) (n+2) hn]
    simp only [Array.getElem_push,hs,lt_self_iff_false,heq]
    rfl

  have advance (n : ℕ) : a n < a (n+1) := by
    cases n with
    | zero => decide
    | succ n => rw [next_eq]; omega

  have mono : StrictMono a := strictMono_nat_of_lt_succ advance

  have step (n : ℕ) : gap (n+1) = 1+(pairs (n+1) (gap n)).card := by
    simp only [gap,next_eq n]
    omega

  have echo_increases {i j : ℕ} (ij : i < j) (same : gap i = gap j) :
      gap (i+1) < gap (j+1) := by
    rw [step i,step j,←same]
    apply Nat.add_lt_add_left
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_of_subset ?_ |>.mpr ?_
    · apply Finset.filter_subset_filter
      exact Finset.product_subset_product (range_mono (by omega)) (range_mono (by omega))
    · refine ⟨(j,j+1),?_,?_⟩
      · apply mem_filter.mpr
        exact ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,
          by omega,same.symm⟩
      · simp [pairs]
        omega

  have no_repeat : Function.Injective (fun i : ℕ => (gap i,gap (i+1))) := by
    intro i j eq
    have h := congrArg Prod.fst eq
    have e := congrArg Prod.snd eq
    change gap i = gap j at h
    change gap (i+1) = gap (j+1) at e
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact False.elim ((echo_increases lt h).ne e)
    · rfl
    · exact False.elim ((echo_increases gt h.symm).ne e.symm)
  refine ⟨gap,fun n x => 1+(pairs n x).card,?_,mono,fun _ _ => rfl,step,?_,no_repeat⟩
  · intro i
    have := advance i
    dsimp [gap]
    omega
  · intro i
    refine ⟨Nat.sub_pos_of_lt (advance i),?_⟩
    cases i with
    | zero => decide
    | succ i =>
      rw [step i]
      have bd : (pairs (i+1) (gap i)).card ≤ (range (i+1)).card := by
        apply card_le_card_of_injOn Prod.fst
        · intro z hz
          obtain ⟨hb,lt,_⟩ := mem_filter.mp hz
          have ht := mem_range.mp (mem_product.mp hb).2
          exact mem_range.mpr (by omega)
        · intro z hz w hw he
          obtain ⟨_,l,e⟩ := mem_filter.mp hz
          obtain ⟨_,l',e'⟩ := mem_filter.mp hw
          have u := mono l
          have v := mono l'
          have h : a z.1 = a w.1 := congrArg a he
          exact Prod.ext he (mono.injective (by omega))
      rw [card_range] at bd
      omega

end StepEcho

namespace StepEcho

variable {d : ℕ → ℕ} {r : ℕ → ℕ → ℕ} {K : ℕ}

lemma cost_mono (hr : ∀ n x, r n x = 1 + (((range (n+1)) ×ˢ (range (n+1))).filter
      fun z : ℕ × ℕ => z.1 < z.2 ∧ a z.2 - a z.1 = x).card) : ∀ x, Monotone (fun n => r n x) := by
  intro x i j h
  change r i x ≤ r j x
  rw [hr,hr]
  apply Nat.add_le_add_left
  apply card_le_card
  apply filter_subset_filter
  exact product_subset_product (range_mono (by omega)) (range_mono (by omega))

/-- After a gap bigger than Kx, only the singleton x can add a new
representation. The cutoff itself can be included in the tail. -/
lemma after_cut
    (hd : ∀ i, a (i+1) = a i + d i)
    (mono : StrictMono a)
    (hr : ∀ n x, r n x = 1 + (((range (n+1)) ×ˢ (range (n+1))).filter
      fun z : ℕ × ℕ => z.1 < z.2 ∧ a z.2 - a z.1 = x).card)
    (pair : ∀ i j, i ≤ j → d i ≤ K * (d j + d (j+1)))
    {c x : ℕ} (hx : K*x < d c) (hk : 0 < K) {n : ℕ} (hn : c ≤ n) :
    r n x = r c x + ((Ico c n).filter fun i => d i = x).card := by
  induction n,hn using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    let P (j : ℕ) := ((range (j+1)) ×ˢ (range (j+1))).filter
      fun z : ℕ × ℕ => z.1 < z.2 ∧ a z.2 - a z.1 = x
    have newLast (i : ℕ) (hi : i < n+1) (eq : a (n+1)-a i = x) :
        i = n ∧ d n = x := by
      have adj : i = n := by
        by_contra ne
        obtain hcn | hcn := h.eq_or_lt
        · subst n
          have := mono.monotone (show i ≤ c by omega)
          have := hd c
          have := Nat.le_mul_of_pos_left x hk
          omega
        · have h₁ := mono.monotone (show i ≤ n-1 by omega)
          have h₂ := hd n
          have h₃ := hd (n-1)
          rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h₃
          have h₄ := pair c (n-1) (by omega)
          rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h₄
          exact hx.not_ge (h₄.trans (Nat.mul_le_mul_left _ (by omega)))
      subst i
      exact ⟨rfl,by have := hd n; omega⟩
    have sets : P (n+1) = if d n = x then insert (n,n+1) (P n) else P n := by
      ext z
      rcases z with ⟨i,j⟩
      have H : i < j → j = n+1 → a j-a i = x → i = n ∧ d n = x := by
        rintro lt rfl eq
        exact newLast i lt eq
      have hdn := hd n
      have Hinv : i = n → j = n+1 → d n = x → a j-a i = x := by
        rintro rfl rfl ee
        omega
      by_cases e : d n = x
      · simp only [e, ↓reduceIte,P,mem_insert,Prod.mk.injEq,mem_filter,mem_product,mem_range]
        omega
      · rw [if_neg e]
        simp only [P,mem_filter,mem_product,mem_range]
        omega
    have miss : (n,n+1) ∉ P n := by simp [P]
    have dmiss : n ∉ (Ico c n).filter fun i => d i = x := by simp
    have ce : r (n+1) x = r n x + if d n = x then 1 else 0 := by
      rw [hr,hr]
      change 1+(P (n+1)).card = 1+(P n).card+_
      rw [sets]
      by_cases e : d n = x
      · rw [if_pos e,if_pos e,card_insert_of_notMem miss,add_assoc]
      · rw [if_neg e,if_neg e,add_zero]
    rw [ce,ih,Nat.Ico_succ_right_eq_insert_Ico h,filter_insert]
    by_cases e : d n = x
    · rw [if_pos e,if_pos e,card_insert_of_notMem dmiss,add_assoc]
    · rw [if_neg e,if_neg e,add_zero]

end StepEcho

/-! ## A bound for all short differences -/

namespace StepEcho

variable {d : ℕ → ℕ} {r : ℕ → ℕ → ℕ} {K : ℕ}

lemma cutoff (d : ℕ → ℕ) (n M : ℕ) :
    ∃ c ≤ n, (∀ i < c, d i ≤ M) ∧ (c < n → M < d c) := by
  by_cases h : ∃ i, i < n ∧ M < d i
  · have ht := Nat.find_spec h
    exact ⟨Nat.find h, ht.1.le,fun i hi => le_of_not_gt (fun b =>
      Nat.find_min h hi ⟨lt_trans hi ht.1,b⟩),fun _ => ht.2⟩
  · exact ⟨n, le_rfl,fun i hi => le_of_not_gt (fun b => h ⟨i,hi,b⟩),by omega⟩

lemma peak_ge (pos : ∀ i, 0 < d i ∧ d i ≤ i+1) {i : ℕ} :
    0 < (range (i+1)).sup d :=
  (pos i).1.trans_le (le_sup (f := d) (mem_range.mpr (Nat.lt_succ_self i)))

/-- Each consecutive pair after the starting point supports the earlier
peak. Summing over all adjacent pairs gives at most twice the width. -/
lemma window_span
    (hd : ∀ i, a (i+1) = a i + d i)
    (mono : StrictMono a)
    (pair : ∀ i j, i ≤ j → d i ≤ K * (d j + d (j+1)))
    {i j : ℕ} (h : i < j) :
    (j-(i+1)) * (range (i+1)).sup d ≤ 2*K*(a j-a i) := by
  obtain ⟨k,hk,eq⟩ := exists_mem_eq_sup (range (i+1)) ⟨i,mem_range.mpr (by omega)⟩ d
  have ke : k ≤ i := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [eq]
  have H : ∀ t, i+1 ≤ t →
      (t-(i+1))*d k + K*(a i + a (i+1)) ≤ K*(a (t-1)+a t) := by
    intro t ht
    induction t,ht using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have m := pair k (n-1) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at m
      rw [Nat.add_sub_cancel,show n+1-(i+1) = n-(i+1)+1 by omega,add_mul,one_mul]
      have u := hd (n-1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at u
      have v : K*(a (n-1)+a n) + K*(d (n-1)+d n) = K*(a n+a (n+1)) := by
        rw [← mul_add]
        congr 1
        have := hd n
        omega
      omega
  have h₁ := mono.monotone (show j-1 ≤ j by omega)
  have h₂ := mono.monotone (show i ≤ i+1 by omega)
  have h₃ := mono h
  have eq' : 2*K*(a j-a i) + K*(a i+a i) = K*(a j+a j) := by
    rw [mul_comm 2 K,mul_assoc,← mul_add]
    congr 1
    omega
  have hi := Nat.mul_le_mul_left K (show a i+a i ≤ a i+a (i+1) by omega)
  have hj := Nat.mul_le_mul_left K (show a (j-1)+a j ≤ a j+a j by omega)
  have tot := H j h
  omega

lemma bill
    (hd : ∀ i, a (i+1) = a i + d i)
    (mono : StrictMono a)
    (hr : ∀ n x, r n x = 1 + (((range (n+1)) ×ˢ (range (n+1))).filter
      fun z : ℕ × ℕ => z.1 < z.2 ∧ a z.2 - a z.1 = x).card)
    (pos : ∀ i, 0 < d i ∧ d i ≤ i+1)
    (pair : ∀ i j, i ≤ j → d i ≤ K * (d j + d (j+1)))
    (n M : ℕ) :
    ∑ x ∈ range (M+1), r n x ≤ M+1+n+
      ∑ i ∈ range n, (2*K*M)/((range (i+1)).sup d) := by
  let V := ((range (n+1)) ×ˢ (range (n+1))).filter fun z : ℕ × ℕ => z.1 < z.2
  let W := V.filter fun z => a z.2 - a z.1 ∈ range (M+1)
  have eq : (∑ x ∈ range (M+1), r n x) = M+1+W.card := by
    have hx (x) : r n x = 1+(V.filter fun z => a z.2 - a z.1 = x).card := by
      rw [hr]
      simp only [V,filter_filter]
    simp_rw [hx]
    rw [sum_add_distrib,sum_card_fiberwise_eq_card_filter]
    simp [W]
  have row (i : ℕ) :
      (W.filter fun z => z.1 = i).card ≤ 1 + 2*K*M / ((range (i+1)).sup d) := by
    let u := 2*K*M / ((range (i+1)).sup d)
    have hb : (W.filter fun z => z.1 = i).card ≤ (Ico (i+1) (i+2+u)).card := by
      apply card_le_card_of_injOn Prod.snd
      · intro z hz
        obtain ⟨hw,hz⟩ := mem_filter.mp hz
        obtain ⟨hv,hdist⟩ := mem_filter.mp hw
        have l := (mem_filter.mp hv).2
        rw [hz] at l hdist
        have hM : a z.2 - a i ≤ M := Nat.le_of_lt_succ (mem_range.mp hdist)
        have hsize : z.2-(i+1) ≤ u :=
          (Nat.le_div_iff_mul_le (peak_ge pos)).mpr
            ((window_span hd mono pair l).trans (Nat.mul_le_mul_left _ hM))
        exact mem_Ico.mpr (by omega)
      · intro z hz v hv he
        exact Prod.ext ((mem_filter.mp hz).2.trans (mem_filter.mp hv).2.symm) he
    rw [Nat.card_Ico, show i+2+u = i+1+(1+u) by omega,Nat.add_sub_cancel_left] at hb
    exact hb
  have hs : (∑ i ∈ range n, (W.filter fun z => z.1 = i).card) = W.card := by
    rw [sum_card_fiberwise_eq_card_filter]
    congr 1
    exact filter_true_of_mem (fun z hz => by
      obtain ⟨hb,lt⟩ := mem_filter.mp (mem_filter.mp hz).1
      have := mem_range.mp (mem_product.mp hb).2
      exact mem_range.mpr (by omega))
  have b := sum_le_sum (s := range n) (fun i _ => row i)
  rw [hs,sum_add_distrib] at b
  rw [sum_const_nat (m := 1) (fun _ _ => rfl),card_range,mul_one] at b
  rw [eq,add_assoc (M+1)]
  exact Nat.add_le_add_left b _

end StepEcho

namespace StepEcho

variable {d : ℕ → ℕ} {r : ℕ → ℕ → ℕ} {K : ℕ}

lemma div_mul_step {a b c : ℕ} (hb : 0 < b) (hc : 0 < c) :
    a*c / b ≤ c + c*(a/b) := by
  have ht := Nat.mul_lt_mul_of_pos_right (Nat.lt_mul_div_succ a hb) hc
  have e : b*(a/b+1)*c = (c+c*(a/b))*b := by ring
  rw [e] at ht
  exact le_of_lt ((Nat.div_lt_iff_lt_mul hb).mpr ht)

set_option maxHeartbeats 800000 in
lemma scale_weight (pos : ∀ i, 0 < d i ∧ d i ≤ i+1)
    (hK : 0 < K)
    {P Q C : ℕ} (hP : 0 < P) (rel : Q = 2*P) (s n : ℕ)
    (bounds : ∀ t ≤ s, ∀ j ≤ n, (∀ i < j, d i ≤ P^t) → j ≤ C*Q^t)
    (cap : ∀ i < n, d i ≤ P^s) :
    ∑ i ∈ range n, (2*K*P^s)/((range (i+1)).sup d) ≤ 4*K*P*(C*Q^s) := by
  induction s generalizing n with
  | zero =>
    have hn := bounds 0 le_rfl n le_rfl cap
    have le := sum_le_sum (s := range n)
      (fun i _ => Nat.div_le_self (2*K*P^0) ((range (i+1)).sup d))
    rw [sum_const_nat (m := 2*K*P^0) (fun _ _ => rfl),card_range] at le
    apply le.trans
    have h : 2*K*P^0 ≤ 4*K*P := by
      rw [pow_zero,mul_one]
      exact le_trans (by omega : 2*K ≤ 4*K) (Nat.le_mul_of_pos_right _ hP)
    rw [mul_comm n]
    exact Nat.mul_le_mul h hn
  | succ s ih =>
    obtain ⟨t,ht,hlo,hhi⟩ := cutoff d n (P^s)
    have prior := ih t (fun u hu j hj => bounds u (by omega) j (by omega)) hlo
    let w (i : ℕ) := 2*K*P^s / (range (i+1)).sup d
    have rows (i : ℕ) (hi : i ∈ range n) :
        2*K*P^(s+1) / (range (i+1)).sup d ≤
          2*K*P + (if i < t then P*w i else 0) := by
      have hi' := mem_range.mp hi
      have hpos := peak_ge pos (i := i)
      rw [pow_succ,← mul_assoc]
      by_cases h : i < t
      · rw [if_pos h]
        apply (div_mul_step hpos hP).trans
        exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by omega : 0 < 2*K)) _
      · rw [if_neg h,add_zero]
        have hb : P^s < (range (i+1)).sup d :=
          (hhi (by omega)).trans_le (le_sup (f := d) (mem_range.mpr (by omega : t < i+1)))
        apply le_of_lt
        rw [Nat.div_lt_iff_lt_mul hpos,mul_right_comm]
        exact Nat.mul_lt_mul_of_pos_left hb (by positivity)
    have total := sum_le_sum rows
    rw [sum_add_distrib,sum_const_nat (m := 2*K*P) (fun _ _ => rfl),card_range,
      ← sum_filter] at total
    have smaller : (range n).filter (fun i => i < t) = range t := by
      ext i
      simp only [mem_filter,mem_range]
      omega
    rw [smaller,← mul_sum] at total
    apply total.trans
    have hn := bounds (s+1) le_rfl n le_rfl cap
    calc
      _ ≤ C*Q^(s+1)*(2*K*P) + P*(4*K*P*(C*Q^s)) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hn) (Nat.mul_le_mul_left _ prior)
      _ = _ := by rw [pow_succ,rel]; ring

lemma scale_cost
    (hd : ∀ i, a (i+1) = a i + d i)
    (mono : StrictMono a)
    (hr : ∀ n x, r n x = 1 + (((range (n+1)) ×ˢ (range (n+1))).filter
      fun z : ℕ × ℕ => z.1 < z.2 ∧ a z.2 - a z.1 = x).card)
    (pos : ∀ i, 0 < d i ∧ d i ≤ i+1)
    (hK : 0 < K)
    (pair : ∀ i j, i ≤ j → d i ≤ K * (d j + d (j+1)))
    {P Q C : ℕ} (hP : 0 < P) (rel : Q = 2*P) (hC : 0 < C) (s n : ℕ)
    (bounds : ∀ t ≤ s, ∀ j ≤ n, (∀ i < j, d i ≤ P^t) → j ≤ C*Q^t)
    (cap : ∀ i < n, d i ≤ P^s) :
    ∑ x ∈ range (P^s+1), r n x ≤ (4*K*P+3)*(C*Q^s) := by
  have hv := scale_weight pos hK hP rel s n bounds cap
  have hn := bounds s le_rfl n le_rfl cap
  have hz := Nat.pow_le_pow_left (show P ≤ Q by omega) s
  have hw := Nat.le_mul_of_pos_left (Q^s) hC
  have hp : 0 < P^s := by positivity
  apply (bill hd mono hr pos pair n (P^s)).trans
  rw [add_mul]
  omega

end StepEcho

/-! ## Counting edges by their two preceding queries -/

namespace StepEcho

variable {d : ℕ → ℕ} {r : ℕ → ℕ → ℕ} {K : ℕ}

lemma large_rows (f : ℕ → ℕ) (D u : ℕ) :
    ((range (D+1)).filter fun x => u ≤ f x).card * u ≤
      ∑ x ∈ range (D+1), f x := by
  let T := (range (D+1)).filter fun x => u ≤ f x
  calc
    _ = ∑ _x ∈ T, u := (sum_const_nat (fun _ _ => rfl)).symm
    _ ≤ ∑ x ∈ T, f x := sum_le_sum fun _ hx => (mem_filter.mp hx).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

lemma incoming
    (up : ∀ x, Monotone (fun n => r n x))
    (step : ∀ i, d (i+1) = r (i+1) (d i))
    (inj : Function.Injective (fun i => (d i,d (i+1))))
    {D x n : ℕ} (cap : ∀ i < n, d i ≤ D) :
    ((range n).filter fun i => d i = x).card * x ≤
      x + ∑ z ∈ range (D+1), r n z := by
  let S := (range n).filter fun i => d i = x
  let T := (range (D+1)).filter fun z => x ≤ r n z
  have h : S.card ≤ (insert 0 (T.image (·+1))).card := by
    let f (i : ℕ) := if i = 0 then 0 else d (i-1)+1
    apply card_le_card_of_injOn f
    · intro i hi
      obtain ⟨h1,h2⟩ := mem_filter.mp hi
      have h3 := mem_range.mp h1
      cases i with
      | zero => exact mem_insert.mpr (Or.inl rfl)
      | succ i =>
        apply mem_insert.mpr
        right
        refine mem_image.mpr ⟨d i,mem_filter.mpr ⟨mem_range.mpr (by have := cap i (by omega); omega),?_⟩,?_⟩
        · rw [← h2,step]
          exact up _ (by omega)
        · simp [f]
    · intro i hi j hj he
      have a := (mem_filter.mp hi).2
      have b := (mem_filter.mp hj).2
      cases i <;> cases j <;> simp [f] at he ⊢
      apply inj
      exact Prod.ext he (a.trans b.symm)
  have h1 := card_insert_le 0 (T.image (·+1))
  have h2 := card_image_le (s:=T) (f:=fun i => i+1)
  have h3 : S.card ≤ 1+T.card := by omega
  have h4 : T.card * x ≤ _ := large_rows (r n) D x
  exact (Nat.mul_le_mul_right x h3).trans (by rw [add_mul,one_mul]; exact Nat.add_le_add_left h4 _)

/-- To count high-high edges, charge each edge to its source and the
preceding source. Both have expensive rows, and these pairs are distinct. -/
lemma high_edges
    (up : ∀ x, Monotone (fun n => r n x))
    (step : ∀ i, d (i+1) = r (i+1) (d i))
    (inj : Function.Injective (fun i => (d i,d (i+1))))
    {D n : ℕ} (cap : ∀ i < n, d i ≤ D)
    (S : Finset ℕ) (u v : ℕ)
    (ok : ∀ i ∈ S, 0 < i ∧ i+1 < n ∧ u ≤ d i ∧ v ≤ d (i+1)) :
    S.card * (u*v) ≤ (∑ x ∈ range (D+1), r n x)^2 := by
  let T (h : ℕ) := (range (D+1)).filter fun x => h ≤ r n x
  have h : S.card ≤ (T u ×ˢ T v).card := by
    apply card_le_card_of_injOn (fun i => (d (i-1),d i))
    · intro i hi
      obtain ⟨l,li,e,b⟩ := ok _ hi
      have h1 := cap (i-1) (by omega)
      have h2 := cap i (by omega)
      apply mem_product.mpr
      dsimp only
      refine ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,
        mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩⟩
      · have he := step (i-1)
        rw [Nat.sub_add_cancel l] at he
        rw [he] at e
        exact e.trans (up _ (by omega))
      · rw [step] at b
        exact b.trans (up _ (by omega))
    · intro i hi j hj he
      have l := (ok _ hi).1
      have l' := (ok _ hj).1
      have eq : i-1 = j-1 := inj (by
        dsimp only
        rw [Nat.sub_add_cancel l,Nat.sub_add_cancel l']
        exact he)
      omega
  rw [card_product] at h
  calc
    _ ≤ ((T u).card * (T v).card) * (u*v) := Nat.mul_le_mul_right _ h
    _ = (T u).card*u*((T v).card*v) := by ring
    _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul (large_rows _ D u) (large_rows _ D v)

/-- Counting all ordered pairs gives a bound for prefixes with bounded height. -/
lemma pack
    (inj : Function.Injective (fun i => (d i,d (i+1))))
    {n D : ℕ} (cap : ∀ i < n, d i ≤ D) (pos : ∀ i, 0 < d i ∧ d i ≤ i+1) :
    n ≤ D^2+1 := by
  have hit : (range (n-1)).card ≤ (Ico 1 (D+1) ×ˢ Ico 1 (D+1)).card := by
    apply card_le_card_of_injOn (fun i => (d i,d (i+1)))
    · intro i hi
      have hi' := mem_range.mp hi
      exact mem_product.mpr
        ⟨mem_Ico.mpr ⟨(pos i).1,Nat.lt_succ_of_le (cap i (by omega))⟩,
          mem_Ico.mpr ⟨(pos (i+1)).1,Nat.lt_succ_of_le (cap _ (by omega))⟩⟩
    · exact inj.injOn
  rw [card_range,card_product,Nat.card_Ico,Nat.add_sub_cancel,← sq] at hit
  omega

end StepEcho

namespace StepEcho

variable {d : ℕ → ℕ} {r : ℕ → ℕ → ℕ} {K : ℕ}

/-- A small label x seen after the first crossing of H must have been
expensive before it. This also applies to a first-ever occurrence. -/
lemma low_cost
    (hd : ∀ i, a (i+1) = a i + d i)
    (mono : StrictMono a)
    (hr : ∀ n x, r n x = 1 + (((range (n+1)) ×ˢ (range (n+1))).filter
      fun z : ℕ × ℕ => z.1 < z.2 ∧ a z.2 - a z.1 = x).card)
    (step : ∀ i, d (i+1) = r (i+1) (d i))
    (hK : 0 < K)
    (pair : ∀ i j, i ≤ j → d i ≤ K * (d j + d (j+1)))
    {x H c i : ℕ} (high : H < d c) (ci : c ≤ i)
    (small : 2*K*(x+1) ≤ H) (hit : d i = x) :
    H ≤ 2*K*r c x := by
  have ex : ∃ j, c ≤ j ∧ d j = x := ⟨i,ci,hit⟩
  let j := Nat.find ex
  obtain ⟨lo,hj⟩ : c ≤ j ∧ d j = x := Nat.find_spec ex
  have prior : ((Ico c (j+1)).filter fun t => d t = x) = {j} := by
    ext t
    simp only [mem_filter,mem_Ico,mem_singleton]
    constructor
    · rintro ⟨⟨l,u⟩,eq⟩
      exact le_antisymm (by omega) (le_of_not_gt fun e => Nat.find_min ex e ⟨l,eq⟩)
    · rintro rfl
      exact ⟨⟨lo,by omega⟩,hj⟩
  have hs : K*x < d c := by
    rw [mul_add,mul_one,mul_assoc] at small
    omega
  have z := after_cut hd mono hr pair hs hK (Nat.le.step lo)
  rw [prior,card_singleton] at z
  have y := pair c j lo
  rw [step,hj,z] at y
  have eq : K*(x + (r c x + 1)) = K*(x+1) + K*r c x := by ring
  rw [eq] at y
  rw [mul_assoc] at small ⊢
  omega

set_option maxHeartbeats 1000000 in
lemma split_edges
    (hd : ∀ i, a (i+1) = a i + d i)
    (mono : StrictMono a)
    (hr : ∀ n x, r n x = 1 + (((range (n+1)) ×ˢ (range (n+1))).filter
      fun z : ℕ × ℕ => z.1 < z.2 ∧ a z.2 - a z.1 = x).card)
    (step : ∀ i, d (i+1) = r (i+1) (d i))
    (inj : Function.Injective (fun i => (d i,d (i+1))))
    (up : ∀ x, Monotone (fun n => r n x))
    (hK : 0 < K)
    (pair : ∀ i j, i ≤ j → d i ≤ K * (d j + d (j+1)))
    {n D H b c : ℕ} (cap : ∀ i < n, d i ≤ D)
    (hc : c ≤ n) (high : c < n → H < d c)
    (small : 2*K*(b+1) ≤ H) :
    ∃ l g : ℕ, n ≤ c+2+2*l*(D+1)+g ∧
      l*H ≤ 2*K*(∑ z ∈ range (H+1),r c z) ∧
      g*(b*b) ≤ (∑ z ∈ range (D+1),r n z)^2 := by
  let T := (range (H+1)).filter fun x => H ≤ 2*K*r c x
  let S := Ico (c+1) (n-1)
  let E := S.filter fun i => b ≤ d i ∧ b ≤ d (i+1)
  let L := S.filter fun i => d i < b
  let R := S.filter fun i => d (i+1) < b
  have costly (i : ℕ) (ci : c ≤ i) (lt : i < n) (low : d i < b) : d i ∈ T := by
    have hh := Nat.le_mul_of_pos_left (b+1) (show 0 < 2*K by omega)
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    exact low_cost hd mono hr step hK pair (high (by omega)) ci
      ((Nat.mul_le_mul_left _ (by omega : d i+1 ≤ b+1)).trans small) rfl
  have lbd : L.card ≤ (T ×ˢ range (D+1)).card := by
    apply card_le_card_of_injOn (fun i => (d i,d (i+1)))
    · intro i hi
      obtain ⟨s,bx⟩ := mem_filter.mp hi
      obtain ⟨l,h⟩ := mem_Ico.mp s
      exact mem_product.mpr ⟨costly i (by omega) (by omega) bx,
        mem_range.mpr (Nat.lt_succ_of_le (cap (i+1) (by omega)))⟩
    · exact inj.injOn
  have rbd : R.card ≤ (range (D+1) ×ˢ T).card := by
    apply card_le_card_of_injOn (fun i => (d i,d (i+1)))
    · intro i hi
      obtain ⟨s,bx⟩ := mem_filter.mp hi
      obtain ⟨l,h⟩ := mem_Ico.mp s
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (cap i (by omega))),
        costly (i+1) (by omega) (by omega) bx⟩
    · exact inj.injOn
  rw [card_product,card_range] at lbd rbd
  rw [mul_comm] at rbd
  have cover : S ⊆ L ∪ R ∪ E := by
    intro i hi
    simp only [L,R,E,mem_union,mem_filter,hi,true_and]
    omega
  refine ⟨T.card,E.card,?_,?_,?_⟩
  · have v := (card_le_card cover).trans (card_union_le _ _)
    have e := card_union_le L R
    have hs : S.card = n-1-(c+1) := Nat.card_Ico _ _
    rw [mul_assoc]
    omega
  · have v := large_rows (fun x => 2*K*r c x) H H
    rw [← mul_sum] at v
    exact v
  · apply high_edges up step inj cap
    intro i hi
    obtain ⟨hs,h⟩ := mem_filter.mp hi
    obtain ⟨l,v⟩ := mem_Ico.mp hs
    exact ⟨by omega,by omega,h⟩

end StepEcho

/-! ## The first crossing argument -/

namespace StepEcho

/- Numerical separation of the two contributions in a putative first
crossing. Keeping the denominators on both sides avoids rounding losses. -/
set_option maxHeartbeats 600000 in
lemma incompatible {D H n N K J t b c l g : ℕ}
    (hD : 0 < D) (hH : 0 < H)
    (hsize : D = H*t) (hc : c ≤ N) (hn : 16*N ≤ n) (hmin : 16 ≤ n)
    (hl : l*H ≤ 2*K*(J*N)) (hb : H ≤ 8*K*b)
    (hp : 32*K*J*N*t ≤ n)
    (hg : g*(b*b) ≤ (J*n)^2)
    (hq : 4*(J*(8*K*t))^2*n ≤ D^2)
    (count : n ≤ c+2+2*l*(D+1)+g) : False := by
  have hlow : 4*(2*l*(D+1)) ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ hH
    calc
      _ ≤ 4*(2*l*(2*D))*H := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
      _ = 16*(l*H)*D := by ring
      _ ≤ 16*(2*K*(J*N))*D := by gcongr
      _ = (32*K*J*N*t)*H := by rw [hsize]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ hp
  have h0 : D ≤ b*(8*K*t) := by
    rw [hsize]
    exact (Nat.mul_le_mul_right t hb).trans (by apply le_of_eq; ring)
  have hhigh : 4*g ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < D^2 by positivity)
    calc
      _ ≤ 4*g*(b*(8*K*t))^2 := by gcongr
      _ = 4*(g*(b*b))*(8*K*t)^2 := by ring
      _ ≤ 4*(J*n)^2*(8*K*t)^2 := by gcongr
      _ = n*(4*(J*(8*K*t))^2*n) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hq
  omega

end StepEcho

namespace StepEcho

variable {d : ℕ → ℕ} {r : ℕ → ℕ → ℕ} {K : ℕ}

set_option maxHeartbeats 1100000 in
lemma cannot_fill
    (hd : ∀ i, a (i+1) = a i + d i)
    (mono : StrictMono a)
    (hr : ∀ n x, r n x = 1 + (((range (n+1)) ×ˢ (range (n+1))).filter
      fun z : ℕ × ℕ => z.1 < z.2 ∧ a z.2 - a z.1 = x).card)
    (step : ∀ i, d (i+1) = r (i+1) (d i))
    (pos : ∀ i, 0 < d i ∧ d i ≤ i+1)
    (inj : Function.Injective (fun i => (d i,d (i+1))))
    (hK : 0 < K)
    (pair : ∀ i j, i ≤ j → d i ≤ K * (d j + d (j+1)))
    {P Q C J s q : ℕ} (hP : 0 < P) (rel : Q = 2*P) (hC : 0 < C)
    (hJ : J = 4*K*P+3)
    (qsmall : q ≤ s) (wide : 32*K*J ≤ 2^q)
    (deep : 8*K ≤ P^(s-q))
    (thin : 4*(J*(8*K*P^q))^2*(C*Q^s) ≤ (P^s)^2)
    (past : ∀ t < s, ∀ j, (∀ i < j, d i ≤ P^t) → j ≤ C*Q^t)
    (cap : ∀ i < C*Q^s, d i ≤ P^s) : False := by
  let n := C*Q^s
  let t := s-q
  let N := C*Q^t
  let H := P^t
  let b := H/(4*K)
  have hQ : 0 < Q := by omega
  have hN : 0 < N := Nat.mul_pos hC (pow_pos hQ _)
  have hH : 0 < H := pow_pos hP _
  have hD : 0 < P^s := pow_pos hP _
  have hJ3 : 3 ≤ J := by omega
  have big : 16 ≤ 32*K*J :=
    le_trans (by omega : 16 ≤ 32*K) (Nat.le_mul_of_pos_right _ (by omega))
  have qpos : 0 < q := by
    by_contra! h
    have u := big.trans wide
    rw [show q = 0 by omega,pow_zero] at u
    omega
  have tlt : t < s := by dsimp [t]; omega
  obtain ⟨c,hc,below,hi⟩ := cutoff d n H
  have hN' : c ≤ N := past t tlt c below
  have limits : ∀ u ≤ s, ∀ j ≤ n, (∀ i < j, d i ≤ P^u) → j ≤ C*Q^u := by
    intro u hu j hj cap'
    obtain h|h := hu.lt_or_eq
    · exact past u h j cap'
    · exact h ▸ hj
  have full : ∑ x ∈ range (P^s+1),r n x ≤ J*n := by
    rw [hJ]
    exact scale_cost hd mono hr pos hK pair hP rel hC s n limits cap
  have early : ∑ x ∈ range (H+1),r c x ≤ J*N := by
    rw [hJ]
    exact scale_cost hd mono hr pos hK pair hP rel hC t c
      (fun u hu j hj => limits u (by omega) j (by omega)) below
  have hb : 4*K*b ≤ H := Nat.mul_div_le _ _
  have hb' : H < 4*K*(b+1) := Nat.lt_mul_div_succ _ (by omega)
  change 8*K ≤ H at deep
  have small : 2*K*(b+1) ≤ H := by
    rw [mul_assoc] at hb
    rw [mul_add,mul_one,mul_assoc]
    omega
  have highB : H ≤ 8*K*b := by
    rw [mul_add,mul_one,mul_assoc] at hb'
    rw [mul_assoc]
    omega
  obtain ⟨l,g,count,low,high⟩ :=
    split_edges hd mono hr step inj (cost_mono hr) hK pair cap hc hi small
  have dl : P^s = H*P^q := by
    change P^s = P^(s-q)*P^q
    rw [← pow_add,Nat.sub_add_cancel qsmall]
  have eq : N*(2^q*P^q) = n := by
    dsimp [N,n,t]
    rw [← mul_pow,← rel,mul_assoc,← pow_add,Nat.sub_add_cancel qsmall]
  have sep : 32*K*J*N*P^q ≤ n := by
    rw [←eq]
    calc
      _ = N*(32*K*J*P^q) := by ring
      _ ≤ _ := Nat.mul_le_mul_left N (Nat.mul_le_mul_right _ wide)
  have hn : 16*N ≤ n := by
    apply le_trans _ sep
    exact (Nat.mul_le_mul_right _ big).trans (Nat.le_mul_of_pos_right _ (pow_pos hP _))
  have hn' : 16 ≤ n := (Nat.le_mul_of_pos_right _ hN).trans hn
  exact incompatible hD hH dl hN' hn hn' (low.trans (Nat.mul_le_mul_left _ early))
    highB sep (high.trans (Nat.pow_le_pow_left full 2)) thin count

end StepEcho

namespace StepEcho

variable {d : ℕ → ℕ} {r : ℕ → ℕ → ℕ} {K : ℕ}

lemma two_bases {P Q Z : ℕ} (z : Z*Q = P^2) (s : ℕ) :
    Z^s*Q^s = (P^s)^2 := by rw [← mul_pow,z,← pow_mul,mul_comm 2 s,pow_mul]

/- Once some prefix jumps far above its square-root scale, no later
prefix can return to quadratic density in the peak. -/
set_option maxHeartbeats 1500000 in
lemma sparse
    (hd : ∀ i, a (i+1) = a i + d i)
    (mono : StrictMono a)
    (hr : ∀ n x, r n x = 1 + (((range (n+1)) ×ˢ (range (n+1))).filter
      fun z : ℕ × ℕ => z.1 < z.2 ∧ a z.2 - a z.1 = x).card)
    (step : ∀ i, d (i+1) = r (i+1) (d i))
    (pos : ∀ i, 0 < d i ∧ d i ≤ i+1)
    (inj : Function.Injective (fun i => (d i,d (i+1))))
    (hK : 0 < K)
    (pair : ∀ i j, i ≤ j → d i ≤ K * (d j + d (j+1)))
    {P Q Z : ℕ} (p : 1 < P) (rel : Q = 2*P) (z : Z*Q = P^2) (hpz : 1 < Z) :
    ∃ L : ℕ, ∀ (a₀ n₀ : ℕ), n₀ ≤ (P^a₀)^2 →
      (∃ i < n₀, P^(a₀+L) < d i) →
      ∀ s n : ℕ, (∀ i < n, d i ≤ P^s) → n ≤ 2*Z^a₀*Q^s := by
  let J := 4*K*P+3
  let q := 32*K*J
  let T := 8*(J*(8*K*P^q))^2
  let L := 8*K + q + T
  have hP : 0 < P := by omega
  have hQ : 0 < Q := by omega
  have hZ : 0 < Z := by omega
  have wide : 32*K*J ≤ 2^q := (Nat.lt_pow_self (n:=q) (by decide : 1 < 2)).le
  refine ⟨L,?_⟩
  rintro a₀ n₀ h₀ ⟨i,hi,big⟩
  let C := 2*Z^a₀
  have hC : 0 < C := by dsimp [C]; positivity
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro n cap
    change n ≤ C*Q^s
    have cn : C*Q^s = 2*(Z^a₀*Q^s) := mul_assoc _ _ _
    by_cases first : s ≤ a₀
    · have hf := pack inj cap pos
      have hz := Nat.mul_le_mul_right (Q^s) (Nat.pow_le_pow_right hZ first)
      rw [two_bases z] at hz
      have ht : 0 < (P^s)^2 := by positivity
      omega
    by_cases second : s ≤ a₀+L
    · have ix : n ≤ i := by
        by_contra! ne
        exact big.not_ge ((cap i ne).trans (Nat.pow_le_pow_right hP second))
      have zl := Nat.mul_le_mul_left (Z^a₀)
        (Nat.pow_le_pow_right hQ (show a₀ ≤ s by omega))
      rw [two_bases z] at zl
      omega
    have deep : 8*K ≤ P^(s-q) := by
      have small := (Nat.lt_pow_self (n:=8*K) p).le
      dsimp only [L] at second
      exact small.trans (Nat.pow_le_pow_right hP (by omega))
    have thin : 4*(J*(8*K*P^q))^2*(C*Q^s) ≤ (P^s)^2 := by
      have hT : T ≤ Z^(s-a₀) := by
        apply (Nat.lt_pow_self (n:=T) hpz).le.trans
        apply Nat.pow_le_pow_right hZ
        dsimp only [L] at second
        omega
      calc
        _ = T*Z^a₀*Q^s := by dsimp only [C,T]; ring
        _ ≤ Z^(s-a₀)*Z^a₀*Q^s := by gcongr
        _ = _ := by
          rw [← pow_add,Nat.sub_add_cancel (show a₀ ≤ s by omega),two_bases z]
    by_contra! ne
    have hq : q ≤ s := by
      dsimp only [L] at second
      omega
    exact cannot_fill hd mono hr step pos inj hK pair hP rel hC rfl hq wide deep thin ih
      (fun j hj => cap j (lt_trans hj ne))

end StepEcho

/-! ## Consequences of sparse prefixes -/

namespace StepEcho

variable {d : ℕ → ℕ} {r : ℕ → ℕ → ℕ} {K : ℕ}

lemma round_power {P : ℕ} (p : 1 < P) {x : ℕ} (hx : 0 < x) :
    ∃ t : ℕ, x ≤ P^t ∧ P^t ≤ P*x := by
  have ex : ∃ t : ℕ, x ≤ P^t := ⟨x,(Nat.lt_pow_self p).le⟩
  refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
  generalize eq : Nat.find ex = t
  cases t with
  | zero =>
    rw [pow_zero]
    exact Nat.mul_pos (by omega) hx
  | succ t =>
    have lo : P^t < x := lt_of_not_ge (Nat.find_min ex (by omega : t < Nat.find ex))
    rw [pow_succ,mul_comm]
    exact Nat.mul_le_mul_left _ lo.le

lemma round_root {x : ℕ} (hx : 0 < x) :
    ∃ t : ℕ, 0 < t ∧ x ≤ t^16 ∧ t^16 ≤ 2^16*x := by
  have ex : ∃ t : ℕ, x ≤ t^16 := by
    refine ⟨x,?_⟩
    simpa only [pow_one] using Nat.pow_le_pow_right hx (by decide : 1 ≤ 16)
  have h := Nat.find_spec ex
  refine ⟨Nat.find ex,?_⟩
  generalize eq : Nat.find ex = t at *
  have hu : 0 < t := by
    by_contra! bad
    rw [show t = 0 by omega] at h
    simp at h
    omega
  refine ⟨hu,h,?_⟩
  by_cases b : t = 1
  · rw [b,one_pow]
    exact Nat.mul_pos (by decide) hx
  · have hlt : (t-1)^16 < x := lt_of_not_ge (Nat.find_min ex (by omega : t-1 < Nat.find ex))
    have cmp := Nat.pow_le_pow_left (show t ≤ 2*(t-1) by omega) 16
    rw [mul_pow] at cmp
    exact cmp.trans (Nat.mul_le_mul_left _ hlt.le)

lemma uniform_cost
    (hd : ∀ i, a (i+1) = a i + d i)
    (mono : StrictMono a)
    (hr : ∀ n x, r n x = 1 + (((range (n+1)) ×ˢ (range (n+1))).filter
      fun z : ℕ × ℕ => z.1 < z.2 ∧ a z.2 - a z.1 = x).card)
    (pos : ∀ i, 0 < d i ∧ d i ≤ i+1)
    (hK : 0 < K)
    (pair : ∀ i j, i ≤ j → d i ≤ K * (d j + d (j+1)))
    {C : ℕ} (hC : 0 < C)
    (bound : ∀ s n : ℕ, (∀ i < n, d i ≤ (2^16)^s) → n ≤ C*(2^17)^s) :
    ∃ J : ℕ, 0 < J ∧ ∀ t : ℕ, 0 < t → ∀ n, (∀ i < n, d i ≤ t^16) →
      n ≤ J*t^17 ∧ (∑ x ∈ range (t^16+1), r n x) ≤ J*t^17 := by
  let B := 4*K*(2^16)+3
  have blo : 0 < B := by dsimp [B]; positivity
  refine ⟨B*C*2^17,by positivity,?_⟩
  intro t ht n cap
  obtain ⟨s,l,h⟩ := round_power (by decide : 1 < 2) ht
  have b16 : t^16 ≤ (2^16)^s := by
    rw [← pow_mul,mul_comm,pow_mul]
    exact Nat.pow_le_pow_left l _
  have b17 : (2^17)^s ≤ 2^17*t^17 := by
    rw [← pow_mul,mul_comm 17 s,pow_mul,← mul_pow]
    exact Nat.pow_le_pow_left h _
  have cap' := fun i (hi : i < n) => (cap i hi).trans b16
  have u := scale_cost hd mono hr pos hK pair (by decide : 0 < 2^16)
    (by decide : 2^17 = 2*2^16) hC s n (fun v _ j _ => bound v j) cap'
  have num : B*(C*(2^17)^s) ≤ B*C*2^17*t^17 := by
    rw [← mul_assoc, mul_assoc (B*C)]
    exact Nat.mul_le_mul_left _ b17
  refine ⟨(bound _ n cap').trans ((Nat.le_mul_of_pos_left _ blo).trans num),?_⟩
  exact (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ b16))
    (fun _ _ _ => Nat.zero_le _)).trans (u.trans num)

end StepEcho

namespace StepEcho

variable {d : ℕ → ℕ} {r : ℕ → ℕ → ℕ} {K J : ℕ}

lemma preliminary
    (hd : ∀ i, a (i+1) = a i + d i)
    (mono : StrictMono a)
    (hr : ∀ n x, r n x = 1 + (((range (n+1)) ×ˢ (range (n+1))).filter
      fun z : ℕ × ℕ => z.1 < z.2 ∧ a z.2 - a z.1 = x).card)
    (hK : 0 < K)
    (pair : ∀ i j, i ≤ j → d i ≤ K * (d j + d (j+1)))
    (cost : ∀ t : ℕ, 0 < t → ∀ n, (∀ i < n, d i ≤ t^16) →
      n ≤ J*t^17 ∧ (∑ x ∈ range (t^16+1), r n x) ≤ J*t^17)
    {x n : ℕ} (hx : 0 < x) :
    ∃ u : ℕ, u^16 ≤ 2^16*(K*x) ∧
      r n x ≤ J*u^17 + ((range n).filter fun i => d i = x).card := by
  obtain ⟨u,hu,lo,hi⟩ := round_root (Nat.mul_pos hK hx)
  obtain ⟨c,hc,cap,cross⟩ := cutoff d n (K*x)
  have bound := (cost u hu c (fun i h => (cap _ h).trans lo)).2
  have le : x ≤ u^16 := (Nat.le_mul_of_pos_left _ hK).trans lo
  have b : r c x ≤ J*u^17 := by
    apply le_trans _ bound
    exact single_le_sum (f := r c) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  refine ⟨u,hi,?_⟩
  rcases hc.eq_or_lt with e|h
  · rw [e] at b
    exact b.trans (Nat.le_add_right _ _)
  · rw [after_cut hd mono hr pair (cross h) hK hc]
    refine Nat.add_le_add b (card_le_card (filter_subset_filter _ ?_))
    intro i hi
    exact mem_range.mpr (mem_Ico.mp hi).2

lemma small_cost_arithmetic
    {x t f u : ℕ} (ht : 0 < t) (hK : 0 < K)
    (ub : u^16 ≤ 2^16*(K*x)) (ubx : x ≤ t^14)
    (lbx : t^2 ≤ x) (fb : f*x ≤ x+J*t^17) :
    J*u^17+f ≤ (J*(2^17*K^2)+J+1)*t^15 := by
  have tx : 0 < t^2 := by positivity
  have tb : t^14 ≤ t^16 := Nat.pow_le_pow_right ht (by decide)
  have kt : K ≤ K^16 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hK (by decide : 1 ≤ 16)
  have u₁ : u^16 ≤ 2^16*(K*t^14) :=
    ub.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ubx))
  have u₂ : u ≤ 2*K*t := by
    have cmp : u^16 ≤ (2*K*t)^16 := by
      rw [mul_pow,mul_pow,mul_assoc]
      exact u₁.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul kt tb))
    exact le_of_not_gt (fun e => cmp.not_gt (Nat.pow_lt_pow_left e (by decide)))
  have small : J*u^17 ≤ J*(2^17*K^2)*t^15 := by
    calc
      _ = J*(u^16*u) := by rw [show 17 = 16+1 by rfl, pow_succ]
      _ ≤ J*(2^16*(K*t^14)*(2*K*t)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul u₁ u₂)
      _ = _ := by ring
  have big : f ≤ (J+1)*t^15 := by
    apply Nat.le_of_mul_le_mul_right _ tx
    calc
      _ ≤ f*x := Nat.mul_le_mul_left _ lbx
      _ ≤ x+J*t^17 := fb
      _ ≤ t^17+J*t^17 := Nat.add_le_add_right (ubx.trans (Nat.pow_le_pow_right ht (by decide))) _
      _ = _ := by ring
  exact (Nat.add_le_add small big).trans (by apply le_of_eq; ring)

end StepEcho

namespace StepEcho

variable {d : ℕ → ℕ} {r : ℕ → ℕ → ℕ} {K J : ℕ}

/-- In the sparse regime, every sufficiently high crossing leaves a whole
interval of intermediate labels permanently inaccessible. -/
lemma absent_band
    (hd : ∀ i, a (i+1) = a i + d i)
    (mono : StrictMono a)
    (hr : ∀ n x, r n x = 1 + (((range (n+1)) ×ˢ (range (n+1))).filter
      fun z : ℕ × ℕ => z.1 < z.2 ∧ a z.2 - a z.1 = x).card)
    (step : ∀ i, d (i+1) = r (i+1) (d i))
    (inj : Function.Injective (fun i => (d i,d (i+1))))
    (up : ∀ x, Monotone (fun n => r n x))
    (hK : 0 < K)
    (pair : ∀ i j, i ≤ j → d i ≤ K * (d j + d (j+1)))
    (cost : ∀ t : ℕ, 0 < t → ∀ n, (∀ i < n, d i ≤ t^16) →
      n ≤ J*t^17 ∧ (∑ x ∈ range (t^16+1), r n x) ≤ J*t^17) :
    ∃ T : ℕ, ∀ t : ℕ, T < t → ∀ i j, i ≤ j → t^16 < d i →
      d j ≤ t^14 → d j < t^2 := by
  let A := J*(2^17*K^2)+J+1
  refine ⟨4*K+2*K*A,?_⟩
  intro t ht i j ij big ub
  have tpos : 0 < t := by omega
  have hp : 0 < t^15 := by positivity
  have small : 2*K*(d j+1) ≤ t^16 := by
    have b : d j+1 ≤ 2*t^15 := by
      have m := Nat.pow_le_pow_right tpos (by decide : 14 ≤ 15)
      omega
    calc
      _ ≤ 2*K*(2*t^15) := Nat.mul_le_mul_left _ b
      _ = 4*K*t^15 := by ring
      _ ≤ t*t^15 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  obtain ⟨c,hc,cap,upper⟩ := cutoff d (j+1) (t^16)
  have ci : c ≤ i := by
    by_contra! ne
    exact big.not_ge (cap _ ne)
  have low := low_cost hd mono hr step hK pair (upper (by omega)) (ci.trans ij) small rfl
  obtain ⟨u,ub',pr⟩ := preliminary hd mono hr hK pair cost (n := c) (by
    have := mono (Nat.lt_succ_self j)
    rw [hd] at this
    omega : 0 < d j)
  have fb := (incoming up step inj (x:=d j) cap).trans
    (Nat.add_le_add_left (cost _ tpos c cap).2 _)
  by_contra! lb
  have mi : r c (d j) ≤ A*t^15 :=
    pr.trans (small_cost_arithmetic tpos hK ub' ub lb fb)
  exact lt_irrefl _ (calc
    t^16 ≤ 2*K*r c (d j) := low
    _ ≤ 2*K*(A*t^15) := Nat.mul_le_mul_left _ mi
    _ = 2*K*A*t^15 := by ring
    _ < t*t^15 := Nat.mul_lt_mul_of_pos_right (by omega) hp
    _ = t^16 := by ring)

/-- Overlapping forbidden intervals give one fixed exceptional threshold. -/
lemma large_after
    (hd : ∀ i, a (i+1) = a i + d i)
    (mono : StrictMono a)
    (hr : ∀ n x, r n x = 1 + (((range (n+1)) ×ˢ (range (n+1))).filter
      fun z : ℕ × ℕ => z.1 < z.2 ∧ a z.2 - a z.1 = x).card)
    (step : ∀ i, d (i+1) = r (i+1) (d i))
    (inj : Function.Injective (fun i => (d i,d (i+1))))
    (up : ∀ x, Monotone (fun n => r n x))
    (hK : 0 < K)
    (pair : ∀ i j, i ≤ j → d i ≤ K * (d j + d (j+1)))
    (cost : ∀ t : ℕ, 0 < t → ∀ n, (∀ i < n, d i ≤ t^16) →
      n ≤ J*t^17 ∧ (∑ x ∈ range (t^16+1), r n x) ≤ J*t^17) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ s i j : ℕ, i ≤ j → (2^s)^16 < d i →
      B < d j → (2^s)^14 ≤ d j := by
  obtain ⟨T,band⟩ := absent_band hd mono hr step inj up hK pair cost
  let B := (T+2)^14
  have bp : 0 < B := by dsimp [B]; positivity
  refine ⟨B,bp,?_⟩
  intro s
  induction s with
  | zero =>
    intro i j _ _ b
    simp only [pow_zero,one_pow]
    omega
  | succ s ih =>
    intro i j ij a b
    have pos2 : 0 < 2^s := by positivity
    by_cases l : 2^(s+1) ≤ T+2
    · exact (Nat.pow_le_pow_left l 14).trans b.le
    by_contra! ne
    have sm := band _ (by omega : T < 2^(s+1)) i j ij a ne.le
    rw [pow_succ] at sm
    have big : (2^s)^14 ≤ d j :=
      ih i j ij ((Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show s ≤ s+1 by omega)) 16).trans_lt a) b
    have tp : 2 ≤ 2^s := by rw [pow_succ] at l; omega
    have eq : (2^s*2)^2 ≤ (2^s)^14 := by
      calc
        _ ≤ (2^s*2^s)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ tp) _
        _ = (2^s)^4 := by ring
        _ ≤ _ := Nat.pow_le_pow_right pos2 (by decide)
    exact sm.not_ge (eq.trans big)

end StepEcho

namespace StepEcho

variable {d : ℕ → ℕ} {r : ℕ → ℕ → ℕ} {K J : ℕ}

set_option maxHeartbeats 1100000 in
lemma few_large_edges
    (step : ∀ i, d (i+1) = r (i+1) (d i))
    (pos : ∀ i, 0 < d i ∧ d i ≤ i+1)
    (inj : Function.Injective (fun i => (d i,d (i+1))))
    (up : ∀ x, Monotone (fun n => r n x))
    (cost : ∀ t : ℕ, 0 < t → ∀ n, (∀ i < n, d i ≤ t^16) →
      n ≤ J*t^17 ∧ (∑ x ∈ range (t^16+1), r n x) ≤ J*t^17)
    {B : ℕ} (b : 1 ≤ B)
    (after : ∀ s i j : ℕ, i ≤ j → (2^s)^16 < d i →
      B < d j → (2^s)^14 ≤ d j) :
    ∃ E : ℕ, 0 < E ∧ ∀ s n : ℕ, (∀ i < n, d i ≤ (2^s)^16) →
      ((range n).filter fun i => i+1 < n ∧ B < d i ∧ B < d (i+1)).card ≤ E*(2^s)^6 := by
  let E := J^2*2^34+1
  have e : 0 < E := by dsimp [E]; omega
  refine ⟨E,e,?_⟩
  intro s
  induction s with
  | zero =>
    intro n cap
    have emp : ((range n).filter fun i => i+1 < n ∧ B < d i ∧ B < d (i+1)) = ∅ := by
      ext i
      simp only [mem_filter,mem_range,notMem_empty,iff_false]
      intro h
      have hh := cap _ h.1
      simp only [pow_zero,one_pow] at hh
      omega
    rw [emp,card_empty]
    exact Nat.zero_le _
  | succ s ih =>
    intro n cap
    let t := 2^s
    have ht : 0 < t := pow_pos (by decide) _
    let R (u : ℕ) := (range u).filter fun i => i+1 < u ∧ B < d i ∧ B < d (i+1)
    obtain ⟨c,cn,below,top⟩ := cutoff d n (t^16)
    let S := (R n).filter fun i => c ≤ i
    have good : S.card*(t^14*t^14) ≤ (∑ x ∈ range ((2^(s+1))^16+1),r n x)^2 := by
      apply high_edges up step inj cap
      intro i hi
      obtain ⟨hR,ci⟩ := mem_filter.mp hi
      obtain ⟨h,q,p₁,p₂⟩ := mem_filter.mp hR
      have h0 : 0 < i := by
        by_contra! le
        rw [show i = 0 by omega] at p₁
        have := (pos 0).2
        omega
      have hit := top (by omega)
      exact ⟨h0,q,after s c i ci hit p₁,after s c (i+1) (by omega) hit p₂⟩
    have hi := good.trans (Nat.pow_le_pow_left (cost _ (by positivity) n cap).2 2)
    have small : S.card ≤ J^2*2^34*t^6 := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < t^14*t^14 by positivity)
      apply hi.trans
      rw [pow_succ 2 s]
      change (J*(t*2)^17)^2 ≤ _
      apply le_of_eq
      ring
    have cover : R n ⊆ R c ∪ insert (c-1) S := by
      intro i hi'
      obtain ⟨mi,qi,ui,vi⟩ := mem_filter.mp hi'
      by_cases h : c ≤ i
      · exact mem_union.mpr (Or.inr (mem_insert.mpr (Or.inr (mem_filter.mpr ⟨hi',h⟩))))
      by_cases f : i+1 < c
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_range.mpr (by omega),f,ui,vi⟩))
      exact mem_union.mpr (Or.inr (mem_insert.mpr (Or.inl (by omega))))
    have prior : (R c).card ≤ E*t^6 := ih c below
    have fixed : 1 ≤ t^6 := pow_pos ht _
    have slack : J^2*2^34*t^6+1 ≤ E*t^6 := by
      dsimp only [E]
      rw [add_mul,one_mul]
      omega
    have tot := (card_le_card cover).trans (card_union_le _ _)
    have cut := card_insert_le (c-1) S
    change (R n).card ≤ E*(2^(s+1))^6
    rw [pow_succ 2 s,mul_pow]
    change (R n).card ≤ E*(t^6*2^6)
    rw [← mul_assoc]
    omega

end StepEcho

/-! ## Successors of a frequent small gap -/

namespace StepEcho

variable {d : ℕ → ℕ} {r : ℕ → ℕ → ℕ} {K J : ℕ}

lemma price_upper
    (mono : StrictMono a)
    (hr : ∀ n x, r n x = 1 + (((range (n+1)) ×ˢ (range (n+1))).filter
      fun z : ℕ × ℕ => z.1 < z.2 ∧ a z.2 - a z.1 = x).card)
    (n x : ℕ) : r n x ≤ n+1 := by
  rw [hr]
  apply le_trans _ (le_of_eq (show 1+(range n).card = n+1 by rw [card_range]; omega))
  apply Nat.add_le_add_left
  apply card_le_card_of_injOn Prod.fst
  · intro z hz
    obtain ⟨hb,l,_⟩ := mem_filter.mp hz
    have := mem_range.mp (mem_product.mp hb).2
    exact mem_range.mpr (by omega)
  · intro z hz w hw he
    obtain ⟨_,l,e⟩ := mem_filter.mp hz
    obtain ⟨_,l',e'⟩ := mem_filter.mp hw
    have u := mono l
    have v := mono l'
    have hh : a z.1 = a w.1 := congrArg a he
    exact Prod.ext he (mono.injective (by omega))

lemma covers
    (hd : ∀ i, a (i+1) = a i + d i)
    (mono : StrictMono a)
    (hr : ∀ n x, r n x = 1 + (((range (n+1)) ×ˢ (range (n+1))).filter
      fun z : ℕ × ℕ => z.1 < z.2 ∧ a z.2 - a z.1 = x).card)
    (step : ∀ i, d (i+1) = r (i+1) (d i))
    (hK : 0 < K)
    (pair : ∀ i j, i ≤ j → d i ≤ K * (d j + d (j+1)))
    {c n x : ℕ} (hc : c ≤ n) (cross : K*x < d c)
    (y : ℕ) (l : r c x < y) (h : y ≤ r n x) :
    ∃ i < n, d i = x ∧ d (i+1) = y := by
  induction n,hc using Nat.le_induction with
  | base => omega
  | succ n hn ih =>
    by_cases past : y ≤ r n x
    · obtain ⟨i,eq,p⟩ := ih past
      exact ⟨i,by omega,p⟩
    have inc : r (n+1) x = r n x + if d n = x then 1 else 0 := by
      rw [after_cut hd mono hr pair cross hK (Nat.le.step hn),
        after_cut hd mono hr pair cross hK hn,Nat.Ico_succ_right_eq_insert_Ico hn,
        filter_insert]
      have miss : n∉(Ico c n).filter fun i => d i = x := by simp
      by_cases e : d n = x
      · rw [if_pos e,if_pos e,card_insert_of_notMem miss,add_assoc]
      · rw [if_neg e,if_neg e,add_zero]
    by_cases e : d n = x
    · refine ⟨n,by omega,e,?_⟩
      rw [step,e]
      rw [if_pos e] at inc
      omega
    · rw [if_neg e] at inc
      omega

lemma frequent
    {B c n D G : ℕ}
    (bad : ((range (n+2)).filter fun i =>
      i+1 < n+2 ∧ B < d i ∧ B < d (i+1)).card ≤ G)
    (room : c+2+2*((B+1)*D)+G < n) :
    ∃ x ≤ B, D < ((Ico c n).filter fun i => d i = x).card := by
  by_contra! rare
  let V := (Ico c n).filter fun i => d i ∈ range (B+1)
  have few : V.card ≤ (B+1)*D := by
    have total := sum_le_sum (s := range (B+1))
      (fun x h => rare x (Nat.le_of_lt_succ (mem_range.mp h)))
    rw [sum_card_fiberwise_eq_card_filter,sum_const_nat (m:=D) (fun _ _ => rfl),
      card_range] at total
    exact total
  let E := (range (n+2)).filter fun i => i+1 < n+2 ∧ B < d i ∧ B < d (i+1)
  have total : Ico c (n-1) ⊆ V ∪ (V.image (·-1)) ∪ E := by
    intro i hi
    obtain ⟨h,j⟩ := mem_Ico.mp hi
    by_cases l : d i ≤ B
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl
        (mem_filter.mpr ⟨mem_Ico.mpr (by omega),mem_range.mpr (by omega)⟩))))
    by_cases r : d (i+1) ≤ B
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr
        (mem_image.mpr ⟨i+1,mem_filter.mpr ⟨mem_Ico.mpr (by omega),
          mem_range.mpr (by omega)⟩,by simp⟩))))
    exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩))
  have ht := (card_le_card total).trans (card_union_le _ _)
  rw [Nat.card_Ico] at ht
  have ht' := card_union_le V (V.image (·-1))
  have hv : (V.image (·-1)).card ≤ V.card := card_image_le
  change E.card ≤ G at bad
  omega

end StepEcho

namespace StepEcho

variable {d : ℕ → ℕ} {r : ℕ → ℕ → ℕ} {K J : ℕ}

/- If almost all edges touch a fixed set of small gaps, one of its
rows emits a long interval. Most of these outputs have small successors.
Representations present before the first possible query must be scarce. -/
set_option maxHeartbeats 1000000 in
lemma early_budget
    (hd : ∀ i, a (i+1) = a i + d i)
    (mono : StrictMono a)
    (hr : ∀ n x, r n x = 1 + (((range (n+1)) ×ˢ (range (n+1))).filter
      fun z : ℕ × ℕ => z.1 < z.2 ∧ a z.2 - a z.1 = x).card)
    (step : ∀ i, d (i+1) = r (i+1) (d i))
    (pos : ∀ i, 0 < d i ∧ d i ≤ i+1)
    (up : ∀ x, Monotone (fun n => r n x))
    (hK : 0 < K)
    (pair : ∀ i j, i ≤ j → d i ≤ K * (d j + d (j+1)))
    {n D G B c k : ℕ}
    (high : K*B < d c)
    (bad : ((range (n+2)).filter fun i =>
      i+1 < n+2 ∧ B < d i ∧ B < d (i+1)).card ≤ G)
    (large : B+2 ≤ k) (room : c+2+2*((B+1)*D)+G < n) :
    ∑ y ∈ Ico k (D+1), r k y ≤ (D+1)*B + (c+2+G)*(k+1) := by
  let E := (range (n+2)).filter fun i =>
    i+1 < n+2 ∧ B < d i ∧ B < d (i+1)
  let S := Ico k (D+1)
  let T := S.filter fun y => B < r k y
  obtain ⟨x,hx,visits⟩ := frequent bad room
  have cn : c ≤ n := by omega
  have cross := lt_of_le_of_lt (Nat.mul_le_mul_left _ hx) high
  have full : D < r n x := by
    rw [after_cut hd mono hr pair cross hK cn]
    omega
  have contain : T ⊆ range (c+2) ∪ E.image d := by
    intro y hy
    obtain ⟨hs,p⟩ := mem_filter.mp hy
    obtain ⟨lo,hi⟩ := mem_Ico.mp hs
    by_cases small : y < c+2
    · exact mem_union.mpr (Or.inl (mem_range.mpr small))
    have first := price_upper mono hr c x
    obtain ⟨i,ic,_,hit⟩ := covers hd mono hr step hK pair cn cross y (by omega) (by omega)
    have b : k ≤ i+2 := by
      have := (pos (i+1)).2
      omega
    have big : B < d (i+1+1) := by
      rw [step,hit]
      exact p.trans_le (up y b)
    exact mem_union.mpr (Or.inr (mem_image.mpr ⟨i+1,
      mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,hit⟩))
  have tc : T.card ≤ c+2+G := by
    have he : (E.image d).card ≤ E.card := card_image_le
    have h := (card_le_card contain).trans (card_union_le _ _)
    rw [card_range] at h
    change E.card ≤ G at bad
    omega
  let U := S.filter fun y => ¬ B < r k y
  have uc : U.card ≤ D+1 := by
    have h : U.card ≤ S.card := card_filter_le _ _
    have h' : S.card = D+1-k := Nat.card_Ico _ _
    omega
  have control : ∑ y ∈ U, r k y ≤ (D+1)*B := by
    have a := sum_le_sum (s:=U)
      (fun y hy => le_of_not_gt ((mem_filter.mp hy).2 : ¬B < r k y))
    rw [sum_const_nat (m:=B) (fun _ _ => rfl)] at a
    exact a.trans (Nat.mul_le_mul_right _ uc)
  have cap : ∑ y ∈ T, r k y ≤ (c+2+G)*(k+1) := by
    have a := sum_le_sum (s:=T) (fun y _ => price_upper mono hr k y)
    rw [sum_const_nat (m:=k+1) (fun _ _ => rfl)] at a
    exact a.trans (Nat.mul_le_mul_right _ tc)
  have sum : ∑ y ∈ T, r k y + (∑ y ∈ U, r k y) = ∑ y ∈ S, r k y :=
    sum_filter_add_sum_filter_not S (fun y => B < r k y) (r k)
  change (∑ y ∈ S, r k y) ≤ _
  omega

end StepEcho

/-! ## Disjoint bands of early representations -/

namespace StepEcho

variable {d : ℕ → ℕ} {r : ℕ → ℕ → ℕ} {K J : ℕ}

lemma length_price
    (hd : ∀ i, a (i+1) = a i + d i)
    (pos : ∀ i, 0 < d i ∧ d i ≤ i+1)
    {i j : ℕ} (ij : i ≤ j) : a j-a i ≤ (j-i)*j := by
  suffices h : a j ≤ a i + (j-i)*j by omega
  induction j,ij using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [hd,show j+1-i = j-i+1 by omega,add_mul,one_mul]
    have := Nat.mul_le_mul_left (j-i) (show j ≤ j+1 by omega)
    have := (pos j).2
    omega

set_option maxHeartbeats 1100000 in
lemma slab
    (hd : ∀ i, a (i+1) = a i + d i)
    (mono : StrictMono a)
    (pos : ∀ i, 0 < d i ∧ d i ≤ i+1)
    (inj : Function.Injective (fun i => (d i,d (i+1))))
    (hK : 0 < K)
    (pair : ∀ i j, i ≤ j → d i ≤ K * (d j + d (j+1)))
    {m v u w : ℕ} (large : (16*K*m^2)^2+2 ≤ v)
    (posu : 0 < u) (uw : u ≤ w) (mul : u*w = m^2)
    {i l : ℕ} (ih : i ∈ Ico v (v+w*v)) (lh : l ∈ Ico (u*v) (2*(u*v))) :
    i < i+l ∧ i+l ≤ 4*m^2*v ∧
      4*m^2*v ≤ a (i+l)-a i ∧ a (i+l)-a i ≤ 8*m^2*v^2 := by
  obtain ⟨li,hi⟩ := mem_Ico.mp ih
  obtain ⟨ll,hl⟩ := mem_Ico.mp lh
  have lv : 2 ≤ v := by omega
  have lu : v ≤ u*v := Nat.le_mul_of_pos_left _ posu
  have ul : 2 ≤ l := by omega
  have h₁ := Nat.mul_le_mul_right v uw
  have hw : w ≤ m^2 := by rw [←mul]; exact Nat.le_mul_of_pos_left _ posu
  have h₂ := Nat.mul_le_mul_right v hw
  have hi' : i+l ≤ 4*(w*v) := by omega
  have iend : i+l ≤ 4*m^2*v := by rw [mul_assoc]; omega
  have pk : 16*K*m^2 ≤ (range (i+1)).sup d := by
    by_contra! e
    have p : i+1 ≤ (16*K*m^2)^2+1 := pack inj (fun z hz =>
      (le_sup (f := d) (mem_range.mpr hz)).trans e.le) pos
    omega
  have hp : i < i+l := by omega
  have bound := window_span hd mono pair hp
  refine ⟨hp,iend,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 2*K)
    calc
      _ = v*(8*K*m^2) := by ring
      _ ≤ (i+l-(i+1))*2*(8*K*m^2) :=
        Nat.mul_le_mul_right _ (by omega)
      _ = (i+l-(i+1))*(16*K*m^2) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ pk).trans bound
  · apply (length_price hd pos hp.le).trans
    rw [Nat.add_sub_cancel_left]
    calc
      _ ≤ 2*(u*v)*(4*(w*v)) := Nat.mul_le_mul hl.le hi'
      _ = _ := by rw [← mul]; ring

end StepEcho

namespace StepEcho

variable {d : ℕ → ℕ} {r : ℕ → ℕ → ℕ} {K J : ℕ}

/- Fixed disjoint length intervals yield arbitrarily many times the
width bound in representations whose endpoints predate those queries. -/
set_option maxHeartbeats 1200000 in
lemma many_safe
    (hd : ∀ i, a (i+1) = a i + d i)
    (mono : StrictMono a)
    (hr : ∀ n x, r n x = 1 + (((range (n+1)) ×ˢ (range (n+1))).filter
      fun z : ℕ × ℕ => z.1 < z.2 ∧ a z.2 - a z.1 = x).card)
    (pos : ∀ i, 0 < d i ∧ d i ≤ i+1)
    (inj : Function.Injective (fun i => (d i,d (i+1))))
    (hK : 0 < K)
    (pair : ∀ i j, i ≤ j → d i ≤ K * (d j + d (j+1)))
    (L : ℕ) {m v k D : ℕ} (meq : m = 2^L) (big : (16*K*m^2)^2+2 ≤ v)
    (keq : k = 4*m^2*v) (deq : D = 8*m^2*v^2) :
    L*(m^2*v^2) ≤ ∑ y ∈ Ico k (D+1),r k y := by
  let V := ((range (k+1)) ×ˢ (range (k+1))).filter fun z : ℕ×ℕ => z.1 < z.2
  let W := V.filter fun z => a z.2-a z.1 ∈ Ico k (D+1)
  let S (t : ℕ) := W.filter fun z => z.2-z.1 < 2^t*v
  have layer : ∀ t ≤ L, t*(m^2*v^2) ≤ (S t).card := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      let u := 2^t
      let w := 2^(L-t)*m
      have hu : 0 < u := pow_pos (by decide) _
      have hw : u ≤ w := by
        have le : 2^t ≤ 2^L := Nat.pow_le_pow_right (by decide) (by omega)
        rw [←meq] at le
        exact le.trans (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _))
      have eq : u*w = m^2 := by
        dsimp [u,w]
        rw [← mul_assoc,← pow_add,Nat.add_sub_of_le (by omega),← meq,sq]
      let T := (S (t+1)).filter fun z => u*v ≤ z.2-z.1
      let A := Ico v (v+w*v) ×ˢ Ico (u*v) (2*(u*v))
      have injT : A.card ≤ T.card := by
        apply card_le_card_of_injOn (fun z => (z.1,z.1+z.2))
        · intro z hz
          obtain ⟨l,l'⟩ := mem_product.mp hz
          obtain ⟨ip,endp,low,high⟩ := slab hd mono pos inj hK pair big hu hw eq l l'
          rw [←keq] at endp low
          rw [←deq] at high
          obtain ⟨a₁,a₂⟩ := mem_Ico.mp l'
          have e : 2^(t+1)*v = 2*(u*v) := by dsimp [u]; rw [pow_succ' 2 t,mul_assoc]
          change (z.1,z.1+z.2) ∈ T
          simp only [T,S,W,V,mem_filter,mem_product,mem_range,mem_Ico,
            Nat.add_sub_cancel_left,e]
          omega
        · intro z hz y hy he
          simp only [Prod.mk.injEq] at he
          exact Prod.ext he.1 (by omega)
      have sz : A.card = m^2*v^2 := by
        dsimp only [A]
        rw [card_product,Nat.card_Ico,Nat.card_Ico,Nat.add_sub_cancel_left,
          two_mul,Nat.add_sub_cancel_left,← eq]
        ring
      have sub : S t ∪ T ⊆ S (t+1) := by
        intro z hz
        obtain h|h := mem_union.mp hz
        · obtain ⟨hm,lt⟩ := mem_filter.mp h
          exact mem_filter.mpr ⟨hm,lt.trans_le
            (Nat.mul_le_mul_right v (Nat.pow_le_pow_right (by decide) (by omega)))⟩
        · exact (mem_filter.mp h).1
      have dis : Disjoint (S t) T := by
        apply disjoint_left.mpr
        intro z hz ht
        exact (mem_filter.mp hz).2.not_ge (mem_filter.mp ht).2
      have tot := card_le_card sub
      rw [card_union_of_disjoint dis] at tot
      have lo := ih (by omega)
      rw [add_mul,one_mul]
      omega
  have rows : W.card ≤ ∑ y ∈ Ico k (D+1),r k y := by
    have eq : (∑ y ∈ Ico k (D+1), (V.filter fun z => a z.2-a z.1 = y).card) = W.card :=
      sum_card_fiberwise_eq_card_filter _ _ _
    rw [←eq]
    apply sum_le_sum
    intro y _
    rw [hr]
    simp only [V,filter_filter]
    exact Nat.le_add_left _ _
  exact (layer L le_rfl).trans ((card_le_card (filter_subset _ _)).trans rows)

end StepEcho

namespace StepEcho

lemma many_lengths_vs_errors
    {c B G m v : ℕ} (pm : 0 < m) (pv : 0 < v)
    (little : 5*(c+2+G) ≤ v) :
    (8*m^2*v^2+1)*B+(c+2+G)*(4*m^2*v+1) < (9*B+2)*(m^2*v^2) := by
  have a : 1 ≤ m^2*v^2 := by exact Nat.mul_pos (pow_pos pm _) (pow_pos pv _)
  have b : 1 ≤ m^2*v := Nat.mul_pos (pow_pos pm _) pv
  have main : (8*m^2*v^2+1)*B ≤ 9*B*(m^2*v^2) := by
    have h : 8*m^2*v^2+1 ≤ 9*(m^2*v^2) := by
      rw [mul_assoc]
      omega
    exact (Nat.mul_le_mul_right B h).trans (le_of_eq (by ring))
  have rest : (c+2+G)*(4*m^2*v+1) ≤ m^2*v^2 := by
    calc
      _ ≤ (c+2+G)*(5*(m^2*v)) := Nat.mul_le_mul_left _ (by rw [mul_assoc]; omega)
      _ = 5*(c+2+G)*(m^2*v) := by ring
      _ ≤ v*(m^2*v) := Nat.mul_le_mul_right _ little
      _ = _ := by ring
  rw [add_mul (9*B) 2]
  omega

lemma sizes (K B c E m : ℕ) :
    ∃ n v t : ℕ, 0 < t ∧ n+2 ≤ t^16 ∧
      (16*K*m^2)^2+2 ≤ v ∧ B+2 ≤ v ∧
      5*(c+2+E*t^6) ≤ v ∧ c+2+2*((B+1)*(8*m^2*v^2))+E*t^6 < n := by
  obtain ⟨Z,hZ⟩ : ∃ Z, Z = 16*(B+1)*m^2+2 := ⟨_,rfl⟩
  obtain ⟨A,hA⟩ : ∃ A, A = E*(Z+2)^6 := ⟨_,rfl⟩
  obtain ⟨u,hu⟩ : ∃ u, u = 5*(c+2+A)+(16*K*m^2)^2+B+4 := ⟨_,rfl⟩
  have pu : 0 < u := by omega
  let v := u^8
  let n := Z*v^2
  let t := (Z+2)*u
  have vp : u ≤ v := by
    simpa only [pow_one] using (Nat.pow_le_pow_right pu (by decide : 1 ≤ 8))
  have lt1 : 1 ≤ u^6 := pow_pos pu _
  have ze : Z+2 ≤ (Z+2)^16 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < Z+2) (by decide : 1 ≤ 16)
  have p : 1 ≤ v^2 := pow_pos (show 0 < v by omega) _
  have large : n+2 ≤ t^16 := by
    calc
      _ ≤ (Z+2)*v^2 := by dsimp [n]; rw [add_mul]; omega
      _ ≤ (Z+2)^16*v^2 := Nat.mul_le_mul_right _ ze
      _ = _ := by dsimp only [v,t]; rw [mul_pow,←pow_mul]
  have little : 5*(c+2+E*t^6) ≤ v := by
    have g : E*t^6 = A*u^6 := by dsimp only [t]; rw [hA,mul_pow,mul_assoc]
    have h : 5*(c+2+A) ≤ u^2 := by
      rw [sq]
      apply le_trans _ (Nat.le_mul_of_pos_right u pu)
      omega
    have e : c+2 ≤ (c+2)*u^6 := Nat.le_mul_of_pos_right _ lt1
    calc
      _ ≤ 5*((c+2)*u^6+A*u^6) := Nat.mul_le_mul_left _ (by omega)
      _ = 5*(c+2+A)*u^6 := by ring
      _ ≤ u^2*u^6 := Nat.mul_le_mul_right _ h
      _ = _ := by dsimp [v]; ring
  refine ⟨n,v,t,by dsimp [t]; positivity,large,?_,?_,little,?_⟩
  · omega
  · omega
  · have e : n = 2*((B+1)*(8*m^2*v^2))+2*v^2 := by dsimp only [n]; rw [hZ]; ring
    have cmp : v ≤ v^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
    omega

end StepEcho

/-! ## The square-root bound on the largest gap -/

namespace StepEcho

variable {d : ℕ → ℕ} {r : ℕ → ℕ → ℕ} {K J : ℕ}

/- Excluding the sparse regime by counting early words. -/
set_option maxHeartbeats 1400000 in
lemma no_sparse
    (hd : ∀ i, a (i+1) = a i + d i)
    (mono : StrictMono a)
    (hr : ∀ n x, r n x = 1 + (((range (n+1)) ×ˢ (range (n+1))).filter
      fun z : ℕ × ℕ => z.1 < z.2 ∧ a z.2 - a z.1 = x).card)
    (step : ∀ i, d (i+1) = r (i+1) (d i))
    (pos : ∀ i, 0 < d i ∧ d i ≤ i+1)
    (inj : Function.Injective (fun i => (d i,d (i+1))))
    (hK : 0 < K)
    (pair : ∀ i j, i ≤ j → d i ≤ K * (d j + d (j+1)))
    (cost : ∀ t : ℕ, 0 < t → ∀ n, (∀ i < n, d i ≤ t^16) →
      n ≤ J*t^17 ∧ (∑ x ∈ range (t^16+1), r n x) ≤ J*t^17) : False := by
  have up := cost_mono hr
  obtain ⟨B,b,after⟩ := large_after hd mono hr step inj up hK pair cost
  obtain ⟨E,e,rare⟩ := few_large_edges step pos inj up cost b after
  have ex : ∃ c, K*B < d c := by
    by_contra! ne
    have := pack inj (n:=(K*B)^2+2) (fun i _ => ne i) pos
    omega
  obtain ⟨c,cross⟩ := ex
  let L := 9*B+2
  let m := 2^L
  have pm : 0 < m := pow_pos (by decide) _
  obtain ⟨n,v,t,ht,nt,big,bv,little,room⟩ := sizes K B c (E*2^6) m
  obtain ⟨s,lo,hi⟩ := round_power (by decide : 1 < 2) ht
  have cap (i : ℕ) (h : i < n+2) : d i ≤ (2^s)^16 := by
    have h1 := (pos i).2
    have h2 := Nat.pow_le_pow_left lo 16
    omega
  have bad := (rare s (n+2) cap).trans (Nat.mul_le_mul_left E (Nat.pow_le_pow_left hi 6))
  rw [mul_pow,← mul_assoc] at bad
  have kk : B+2 ≤ 4*m^2*v := bv.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have u := early_budget hd mono hr step pos up hK pair cross bad kk room
  have w := many_safe hd mono hr pos inj hK pair L (m:=m) rfl big rfl rfl
  have pv : 0 < v := by omega
  exact (many_lengths_vs_errors pm pv little).not_ge (w.trans u)

theorem peak_bound
    (hd : ∀ i, a (i+1) = a i + d i)
    (mono : StrictMono a)
    (hr : ∀ n x, r n x = 1 + (((range (n+1)) ×ˢ (range (n+1))).filter
      fun z : ℕ × ℕ => z.1 < z.2 ∧ a z.2 - a z.1 = x).card)
    (step : ∀ i, d (i+1) = r (i+1) (d i))
    (pos : ∀ i, 0 < d i ∧ d i ≤ i+1)
    (inj : Function.Injective (fun i => (d i,d (i+1))))
    (hK : 0 < K)
    (pair : ∀ i j, i ≤ j → d i ≤ K * (d j + d (j+1))) :
    ∃ C : ℕ, ∀ L : ℕ, 0 < L → ∀ i < L^2, d i ≤ C*L := by
  obtain ⟨h,control⟩ := sparse hd mono hr step pos inj hK pair
    (P:=2^16) (Q:=2^17) (Z:=2^15) (by decide) (by decide) (by decide) (by decide)
  refine ⟨(2^16)^h*2^16,?_⟩
  intro L hL i hi
  obtain ⟨t,lo,ub⟩ := round_power (by decide : 1 < 2^16) hL
  by_contra! bad
  have x : (2^16)^(t+h) < d i := by
    apply lt_of_le_of_lt _ bad
    rw [pow_add,mul_comm ((2^16)^t),mul_assoc]
    exact Nat.mul_le_mul_left _ ub
  have f := control t (L^2) (Nat.pow_le_pow_left lo 2) ⟨i,hi,x⟩
  obtain ⟨J,_,cost⟩ := uniform_cost hd mono hr pos hK pair
    (C:=2*(2^15)^t) (by positivity) f
  exact no_sparse hd mono hr step pos inj hK pair cost

end StepEcho

/-! ## From local gap bounds to the multiplicity estimate -/

namespace StepEcho

variable {d : ℕ → ℕ} {r : ℕ → ℕ → ℕ} {K J : ℕ}

lemma block_bound
    (hd : ∀ i, a (i+1) = a i + d i)
    (mono : StrictMono a)
    {A : ℕ} (localGap : ∀ i, d (i+2) ≤ A*(d i+d (i+1)))
    (j t : ℕ) :
    a (j+t) ≤ a j + (A+2)^t*(d j+d (j+1)) := by
  suffices h : a (j+t)+d (j+t)+d (j+t+1) ≤
      a j + (A+2)^t*(d j+d (j+1)) by omega
  induction t with
  | zero => simp [add_assoc]
  | succ t ih =>
    rw [← add_assoc j t 1,hd (j+t),pow_succ',mul_assoc]
    have h := localGap (j+t)
    have cap : d (j+t)+d (j+t+1) ≤ (A+2)^t*(d j+d (j+1)) := by
      have v := mono.monotone (Nat.le_add_right j t)
      omega
    have inc := h.trans (Nat.mul_le_mul_left _ cap)
    rw [show j+t+1+1 = j+t+2 by omega,add_mul A]
    omega

lemma finish
    (hd : ∀ i, a (i+1) = a i + d i)
    (inj : Function.Injective (fun i => (d i,d (i+1))))
    {C : ℕ} (bound : ∀ L : ℕ, 0 < L → ∀ i < L^2, d i ≤ C*L) :
    OMA.R_oeis_a399492_R1.H2 := by
  refine ⟨C^2*(C+2),?_⟩
  intro L hL D _
  let S := (range (L^2)).filter fun i => a (i+1)-a i = D
  have yes (i) (h : i ∈ S) : i < L^2 ∧ d i = D := by
    obtain ⟨hi,e⟩ := mem_filter.mp h
    rw [hd,Nat.add_sub_cancel_left] at e
    exact ⟨mem_range.mp hi,e⟩
  change D^2*S.card ≤ _
  by_cases e : S.Nonempty
  · obtain ⟨i,hi⟩ := e
    have value : D ≤ C*L := by
      rw [← (yes _ hi).2]
      exact bound _ hL i (yes _ hi).1
    let T := S.filter fun i => 0 < i
    have cap : T.card ≤ (range (C*L+1)).card := by
      apply card_le_card_of_injOn (fun i => d (i-1))
      · intro i h
        have w := (yes i (mem_filter.mp h).1).1
        exact mem_range.mpr (Nat.lt_succ_of_le (bound _ hL (i-1) (by omega)))
      · intro i h j k eq
        obtain ⟨hs,l⟩ := mem_filter.mp h
        obtain ⟨ks,u⟩ := mem_filter.mp k
        have b : i-1 = j-1 := inj (by
          dsimp only
          rw [Nat.sub_add_cancel l,Nat.sub_add_cancel u]
          exact Prod.ext eq ((yes _ hs).2.trans (yes _ ks).2.symm))
        omega
    have sub : S ⊆ insert 0 T := by
      intro j hj
      exact mem_insert.mpr (or_iff_not_imp_left.mpr
        (fun ne => mem_filter.mpr ⟨hj,by omega⟩))
    have sz : S.card ≤ (C+2)*L := by
      have := (card_le_card sub).trans (card_insert_le _ _)
      rw [card_range] at cap
      rw [add_mul]
      omega
    change D^2*S.card ≤ _
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left value 2) sz).trans (le_of_eq (by ring))
  · rw [not_nonempty_iff_eq_empty.mp e,card_empty,mul_zero]
    exact Nat.zero_le _

end StepEcho

namespace OMA.R_oeis_a399492_R1_H2_R1

/-- A gap is bounded by a fixed multiple of the sum of the preceding two. -/
def H1 : Prop :=
  let d (i : ℕ) := a (i+1)-a i
  ∃ A : ℕ, ∀ i, d (i+2) ≤ A*(d i+d (i+1))

/-- Some fixed block length always recovers the width of every earlier gap. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ i j : ℕ, i ≤ j → a (i+1)-a i ≤ a (j+B)-a j

theorem main : H1 → H2 → OMA.R_oeis_a399492_R1.H2 := by
  rintro ⟨A,prev⟩ ⟨B,block⟩
  obtain ⟨d,r,hd,mono,hr,step,pos,inj⟩ := StepEcho.sequence_data
  have val (i : ℕ) : a (i+1)-a i = d i := by rw [hd,Nat.add_sub_cancel_left]
  have localGap (i : ℕ) : d (i+2) ≤ A*(d i+d (i+1)) := by
    simpa only [val] using prev i
  have pair (i j : ℕ) (ij : i ≤ j) : d i ≤ (A+2)^B*(d j+d (j+1)) := by
    have h := block i j ij
    rw [val] at h
    have h' := StepEcho.block_bound hd mono localGap j B
    omega
  obtain ⟨C,hC⟩ := StepEcho.peak_bound hd mono hr step pos inj (by positivity) pair
  exact StepEcho.finish hd inj hC

end OMA.R_oeis_a399492_R1_H2_R1
