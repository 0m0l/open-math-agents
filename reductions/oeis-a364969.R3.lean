import OMAStatements.S_oeis_a364969
import Mathlib

/-!
# OEIS A364969. First occurrences at even indices

Credit: @NIGHTPURI
Source: https://oeis.org/A364969

For a fixed s, look at each label's first appearance at an even index
e in (s,t], excluding labels that already had an even visit by s.
Group the events by the preceding even term w = a(e−2) and the rank r
of a(e) in the entire sequence through e. The following even term is a(r).

Write M for the size of a group. The main unconditional result here is
frequent_pair: for any fixed s ≥ 2 and natural C,d, some t,w,r satisfy
M^(d+1) > C (w r t)^d. In particular no uniform power saving in t
is possible even allowing a polynomial dependence on the two parameters.

Proof outline:
* With P(t) the largest frequency, retained_mass and peak_product give
  t ≤ L(n) P(t) P^[n](t) for every fixed n (function iteration).
* Thus even P(P(t)) exceeds any fixed sublinear power infinitely often.
  Otherwise iteration makes a deeper maximum very small, forcing the
  first two maxima to be too large. See nested_peaks.
* At least (P(P(t))−1)/4 labels have an even visit by t+2.
  A large label at a first even visit forces both w and r to be small
  by inverse_edge. Pigeonholing these labels gives frequent_pair.

H1 and H2 ask for power savings only on intervals with no 1, separately
for immediate returns and transfers. Both estimates are open. Together
they force another 1 after any s, and the ranks of 1 give all labels.

The mass transfer was inspired by TheBeems' reduction #285247.
The return/transfer split arose in discussion with GPT-6.3-Astra.
-/

namespace OMA.R_oeis_a364969_R3
open OMA.S_oeis_a364969 Finset Function

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/efd9f219734fd1719e0741ccba32058836d4cb1f/reductions/oeis-a364969.R1.H2.R1.lean (via LTS Wiki)
-- Reused through rank_monotone.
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

/-! ## Positions and ranks -/

lemma value_bound {i : ℕ} (hi : 1 ≤ i) : 1 ≤ a i ∧ a i ≤ i := by
  have := bounds i hi
  omega

lemma count_le (t z : ℕ) : (pre t).count z ≤ t := by
  have h := List.count_le_length (l := pre t) (a := z)
  rwa [prefix_size] at h

lemma count_positions (t z : ℕ) :
    ((Icc 1 t).filter fun i => a i = z).card = (pre t).count z := by
  induction t with
  | zero => simp [pre]
  | succ t ih =>
    have hs : Icc 1 (t+1) = insert (t+1) (Icc 1 t) := by
      ext i
      simp only [mem_insert,mem_Icc]
      omega
    rw [hs,filter_insert,rank_step]
    have hn : t+1 ∉ (Icc 1 t).filter fun i => a i=z := by simp
    split <;> simp [*,card_insert_of_notMem]

lemma count_sum (t : ℕ) (S : Finset ℕ) :
    (∑ z ∈ S, (pre t).count z) = ((Icc 1 t).filter fun i => a i ∈ S).card := by
  simp_rw [← count_positions]
  rw [sum_card_fiberwise_eq_card_filter]

lemma total (t : ℕ) : ∑ z ∈ Icc 1 t, (pre t).count z = t := by
  rw [count_sum, filter_eq_self.mpr (by
    intro i hi
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    exact mem_Icc.mpr ⟨(value_bound hl).1,(value_bound hl).2.trans hu⟩)]
  simp

lemma count_mono (z : ℕ) {s t : ℕ} (h : s ≤ t) : (pre s).count z ≤ (pre t).count z :=
  rank_monotone z h

lemma hit_inc {i y : ℕ} (hi : 1 ≤ i) (he : a i = y) :
    (pre i).count y = (pre (i-1)).count y + 1 := by
  have h := rank_step (i-1) y
  rwa [Nat.sub_add_cancel hi,if_pos he] at h

lemma rank_pos {i : ℕ} (hi : 1 ≤ i) : 1 ≤ (pre i).count (a i) := by
  rw [hit_inc hi rfl]
  omega

lemma rank_unique {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (he : a i = a j)
    (hr : (pre i).count (a i) = (pre j).count (a j)) : i=j := by
  rw [← he] at hr
  rcases lt_trichotomy i j with h|h|h
  · have := count_mono (a i) (show i ≤ j-1 by omega)
    have := hit_inc hj he.symm
    omega
  · exact h
  · have := count_mono (a i) (show j ≤ i-1 by omega)
    have := hit_inc hi rfl
    omega

lemma rank_exists {t y r : ℕ} (hr : 1 ≤ r) (hu : r ≤ (pre t).count y) :
    ∃ i, 1 ≤ i ∧ i ≤ t ∧ a i=y ∧ (pre i).count y=r := by
  induction t with
  | zero => simp [pre] at hu; omega
  | succ t ih =>
    by_cases h : r ≤ (pre t).count y
    · obtain ⟨i,hi,hu,he,hc⟩ := ih h
      exact ⟨i,hi,by omega,he,hc⟩
    rw [rank_step] at hu
    split at hu
    · rename_i he
      exact ⟨t+1,by omega,le_rfl,he,by rw [rank_step,if_pos he]; omega⟩
    · omega

lemma read_odd {i : ℕ} (h : 1 < i) (ho : i%2=1) :
    a i = (pre (i-1)).count (a (i-1)) := by
  have e := odd_rank (index := i-1) (by omega) (by omega)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)] at e

lemma copy_even {i : ℕ} (hi : 1 ≤ i) (he : i%2=0) :
    a i = a (a (i-1)) := by
  have e := read_even (index := i-1) (by omega) (by omega)
  rwa [Nat.sub_add_cancel hi] at e

lemma first_odd {i : ℕ} (hi : 1 ≤ i) :
    ∃ j, 1 ≤ j ∧ j ≤ i ∧ j%2=1 ∧ a j = a i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases ho : i%2=1
    · exact ⟨i,hi,le_rfl,ho,rfl⟩
    obtain ⟨hl,hu⟩ := value_bound (by omega : 1 ≤ i-1)
    obtain ⟨j,hj,hji,hpar,ha⟩ := ih _ (by omega) hl
    exact ⟨j,hj,by omega,hpar,ha.trans (copy_even hi (by omega)).symm⟩

lemma first_odd_one {i : ℕ} (hi : 1 ≤ i) (ho : i%2=1) (ha : a i=1) : i=1 := by
  by_contra hn
  have h := read_odd (i:=i) (by omega) ho
  have hc := copy_even (i:=i-1) (by omega) (by omega)
  have he := hit_inc (by omega : 1 ≤ i-1) hc
  obtain ⟨hl,hu⟩ := value_bound (by omega : 1 ≤ i-2)
  have := (rank_pos hl).trans (count_mono _ hu)
  rw [hc,he,show i-1-1=i-2 by omega] at h
  omega

lemma output_bound {i t b : ℕ} (hb : 1 ≤ b) (h : ∀ z, (pre t).count z ≤ b)
    (hl : 1 ≤ i) (hu : i ≤ t) : a i ≤ b := by
  obtain ⟨j,hj,hji,ho,ha⟩ := first_odd hl
  rw [← ha]
  by_cases he : j=1
  · rw [he,show a 1=1 by decide]
    exact hb
  rw [read_odd (by omega) ho]
  exact (count_mono _ (show j-1 ≤ t by omega)).trans (h _)

/-! ## Transferring counts to shorter initial segments

Write D(t,z) for the number of visits to z through t and A(t,c) for
the number of terms at most c. This part uses the idea in TheBeems'
reduction #285247. We work with a finite sequence of iterated maxima.
-/

/-- If the first b terms are at most c, the sum of A(D(t,z),c) over
z ≤ b is at most 6 A(t,c). The constant absorbs two boundary terms. -/
lemma transfer {t b c : ℕ} (ht : 1 ≤ t) (hc : 1 ≤ c)
    (hab : ∀ i, 1 ≤ i → i ≤ b → a i ≤ c) :
    (∑ z ∈ Icc 1 b, ((Icc 1 ((pre t).count z)).filter fun r => a r ≤ c).card) ≤
      6*((Icc 1 t).filter fun i => a i ≤ c).card := by
  let A := (Icc 1 t).filter fun i => a i ≤ c
  let S := (Icc 1 t).filter fun i => a i ≤ b ∧ a ((pre i).count (a i)) ≤ c
  let B := insert (t+2) (insert (t+1) A)
  have hc₁ : (∑ z ∈ Icc 1 b, ((Icc 1 ((pre t).count z)).filter fun r => a r ≤ c).card)
      ≤ S.card := by
    let g := fun i => (⟨a i,(pre i).count (a i)⟩ : Σ _z : ℕ, ℕ)
    rw [← card_sigma]
    refine le_trans (card_le_card ?_) (card_image_le (s:=S) (f:=g))
    rintro ⟨z,r⟩ h
    obtain ⟨hz,hr⟩ := mem_sigma.mp h
    obtain ⟨hr,hc'⟩ := mem_filter.mp hr
    obtain ⟨hl,hu⟩ := mem_Icc.mp hr
    obtain ⟨i,hi,hit,he,hv⟩ := rank_exists hl hu
    refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_Icc.mpr ⟨hi,hit⟩,he.symm ▸ (mem_Icc.mp hz).2,?_⟩,?_⟩
    · rwa [he,hv]
    · simp only [g,he,hv]
  have hin : S ⊆ (B.image fun j => j-1) ∪ (B.image fun j => j-2) := by
    have memB (j : ℕ) (hj : 1 ≤ j) (hu : j ≤ t+2) (ha : a j ≤ c) : j ∈ B := by
      by_cases h : j ≤ t
      · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr (mem_filter.mpr
          ⟨mem_Icc.mpr ⟨hj,h⟩,ha⟩))))
      simp only [B,mem_insert]
      omega
    intro i hi
    obtain ⟨hm,hb,hr⟩ := mem_filter.mp hi
    obtain ⟨hl,hu⟩ := mem_Icc.mp hm
    apply mem_union.mpr
    by_cases he : i%2=1
    · refine Or.inl (mem_image.mpr ⟨i+1,memB _ (by omega) (by omega) ?_,by simp⟩)
      rw [read_even hl (by omega)]
      exact hab _ (value_bound hl).1 hb
    · refine Or.inr (mem_image.mpr ⟨i+2,memB _ (by omega) (by omega) ?_,by simp⟩)
      rwa [read_even (index:=i+1) (by omega) (by omega),odd_rank hl (by omega)]
  have h₁ := (card_le_card hin).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  have h₂ := card_insert_le (t+2) (insert (t+1) A)
  have h₃ := card_insert_le (t+1) A
  have hp : 1 ≤ A.card := card_pos.mpr ⟨1,mem_filter.mpr
    ⟨mem_Icc.mpr ⟨le_rfl,ht⟩,(show a 1=1 by decide).le.trans hc⟩⟩
  change _ ≤ 6*A.card
  unfold B at h₁
  omega

/-- A fixed number of iterations of a nondecreasing upper bound P for
the counts leaves a positive fraction of all positions below the cutoff. -/
theorem retained_mass (P : ℕ → ℕ) (hm : Monotone P) (hp : ∀ t z, (pre t).count z ≤ P t)
    (n : ℕ) : ∃ L : ℕ, ∀ t, t ≤ L*((Icc 1 t).filter fun i => a i ≤ P^[n] t).card := by
  induction n with
  | zero =>
    refine ⟨1,fun t => ?_⟩
    rw [iterate_zero_apply,filter_eq_self.mpr (fun i hi => (value_bound (mem_Icc.mp hi).1).2.trans (mem_Icc.mp hi).2)]
    simp
  | succ n ih =>
    obtain ⟨L,hL⟩ := ih
    refine ⟨L*(L*6),fun t => ?_⟩
    by_cases ht : 1 ≤ t
    case neg => omega
    let b := P^[n] t
    let c := P b
    have hp₁ {u : ℕ} (hu : 1 ≤ u) : 1 ≤ P u := (rank_pos hu).trans (hp u _)
    have hc : 1 ≤ c := hp₁ (show 1 ≤ P^[n] t from by
      clear hL
      induction n with
      | zero => exact ht
      | succ n ih => rw [iterate_succ_apply']; exact hp₁ ih)
    have hA : t ≤ L * ∑ z ∈ Icc 1 b, (pre t).count z := by
      rw [count_sum]
      refine (hL t).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
      intro i hi
      obtain ⟨hi,hb⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi,mem_Icc.mpr ⟨(value_bound (mem_Icc.mp hi).1).1,hb⟩⟩
    have hB : (∑ z ∈ Icc 1 b, (pre t).count z) ≤
        L*∑ z ∈ Icc 1 b, ((Icc 1 ((pre t).count z)).filter fun i => a i ≤ c).card := by
      rw [mul_sum]
      apply sum_le_sum
      intro z _
      refine (hL _).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
      intro i hi
      obtain ⟨hi,hb⟩ := mem_filter.mp hi
      have hl : P^[n] ((pre t).count z) ≤ P (P^[n] t) := by
        rw [← iterate_succ_apply' P n t,iterate_succ_apply]
        exact hm.iterate _ (hp _ _)
      exact mem_filter.mpr ⟨hi,hb.trans hl⟩
    have hC := transfer ht hc (fun _ hl hu => output_bound hc (hp b) hl hu)
    rw [iterate_succ_apply',mul_assoc,mul_assoc]
    exact hA.trans (Nat.mul_le_mul_left _ (hB.trans (Nat.mul_le_mul_left _ hC)))

lemma peak_product (P : ℕ → ℕ) (hm : Monotone P) (hp : ∀ t z, (pre t).count z ≤ P t)
    (n : ℕ) : ∃ L : ℕ, ∀ t, t ≤ L * (P^[n] t * P t) := by
  obtain ⟨L,hL⟩ := retained_mass P hm hp n
  refine ⟨L,fun t => (hL t).trans (Nat.mul_le_mul_left _ ?_)⟩
  let b := P^[n] t
  have h : (∑ z ∈ Icc 1 b, (pre t).count z) ≤ ∑ _z ∈ Icc 1 b, P t :=
    sum_le_sum fun z _ => hp t z
  rw [count_sum] at h
  simp at h
  refine le_trans (card_le_card ?_) h
  intro i hi
  obtain ⟨hi,hb⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,⟨(value_bound (mem_Icc.mp hi).1).1,hb⟩⟩

/-! ## Prefix maxima cannot lose a fixed power at every sufficiently large scale -/

lemma iter_le {P : ℕ → ℕ} (hu : ∀ t, P t ≤ t) (t n : ℕ) : P^[n] t ≤ t := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [iterate_succ_apply']; exact (hu _).trans ih

lemma pullback {P : ℕ → ℕ} (hm : Monotone P) (hu : ∀ t, P t ≤ t)
    {L T B n : ℕ} (h : ∀ t, t ≤ L * (P^[n] t * P t)) (hb : P^[n] T ≤ B) (r : ℕ) :
    T ≤ (L * B)^r * P^[r] T := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hc : P^[n] (P^[r] T) ≤ B := ((hm.iterate _) (iter_le hu T r)).trans hb
    have hh : P^[r] T ≤ L * B * P (P^[r] T) := by
      rw [Nat.mul_assoc]
      exact (h _).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc))
    rw [iterate_succ_apply',pow_succ,mul_assoc]
    exact ih.trans (Nat.mul_le_mul_left _ hh)

lemma power_room (d n : ℕ) :
    (d+n)*d^n ≤ d*(d+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,← Nat.add_assoc]
    calc
      (d+n+1)*(d^n*d) ≤ (d+n)*d^n*(d+1) := by
        rw [show (d+n)*d^n*(d+1)=(d+n+1)*(d^n*d) + n*d^n by ring]
        exact Nat.le_add_right _ _
      _ ≤ d*(d+1)^n*(d+1) := Nat.mul_le_mul_right _ ih
      _ = d*((d+1)^n*(d+1)) := Nat.mul_assoc _ _ _

lemma bernoulli_room (d E : ℕ) (hd : 1 ≤ d) :
    E*d^(d*E) ≤ (d+1)^(d*E) := by
  apply Nat.le_of_mul_le_mul_left _ hd
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans (power_room d (d*E))

lemma peak_fall {P : ℕ → ℕ} (hu : ∀ t, P t ≤ t) {d B r : ℕ}
    (h : ∀ t, B ≤ t → (P^[r] t)^(d+1) ≤ t^d)
    {T n : ℕ} (hb : B ≤ P^[r*n] T) :
    (P^[r*n] T)^((d+1)^n) ≤ T^(d^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm,iterate_add_apply] at hb ⊢
    have ht := hb.trans (iter_le hu _ _)
    rw [pow_succ',pow_succ, pow_mul,pow_mul]
    calc
      ((P^[r] (P^[r*n] T))^(d+1))^((d+1)^n) ≤
        ((P^[r*n] T)^d)^((d+1)^n) := Nat.pow_le_pow_left (h _ ht) _
      _ = ((P^[r*n] T)^((d+1)^n))^d := by rw [← pow_mul,← pow_mul,Nat.mul_comm d]
      _ ≤ (T^(d^n))^d := Nat.pow_le_pow_left (ih ht) _


/-- An arbitrarily long *fixed* sequence of peak lookups can still
leave at least the d/(d+1) power of the starting index. -/
theorem nested_peaks {P : ℕ → ℕ} (hm : Monotone P) (hu : ∀ t, P t ≤ t)
    (hp : ∀ t z, (pre t).count z ≤ P t) (r d N : ℕ) (hr : 1 ≤ r) (hd : 1 ≤ d) :
    ∃ t, N ≤ t ∧ t^d ≤ (P^[r] t)^(d+1) := by
  by_contra! h
  let E := 2*r*(d+1)
  let j := d*E
  let n := r*j
  obtain ⟨L,hprod⟩ := peak_product P hm hp n
  let B := L + N + 2
  let T := B^E
  have hB : 1 ≤ B := by unfold B; omega
  have hN : N ≤ B := by unfold B; omega
  have hL : L ≤ B := by unfold B; omega
  have he : E ≠ 0 :=
    Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos (by decide) hr) (Nat.succ_pos _))
  have hT : N ≤ T := hN.trans (Nat.le_self_pow he B)
  have hw : P^[n] T ≤ B := by
    by_contra! hm
    have hfall : (P^[n] T)^((d+1)^j) ≤ T^(d^j) :=
      peak_fall hu (d:=d) (r:=r) (n:=j) (fun i hi => (h i hi).le) (hN.trans hm.le)
    have hsmall : T^(d^j) ≤ B^((d+1)^j) := by
      unfold T
      rw [← pow_mul]
      exact Nat.pow_le_pow_right hB (bernoulli_room d E hd)
    exact (Nat.pow_lt_pow_left hm (Nat.ne_of_gt (Nat.pow_pos (Nat.succ_pos d)))).not_ge
      (hfall.trans hsmall)
  have hp := pullback hm hu hprod hw r
  have hb : (L * B)^r ≤ B^(2*r) := by
    rw [pow_mul,pow_two]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hL) _
  have heq : (B^(2*r))^(d+1) = T := by rw [← pow_mul]
  have hm : T^(d+1) ≤ T * (P^[r] T)^(d+1) := by
    have hl := Nat.pow_le_pow_left (hp.trans (Nat.mul_le_mul_right _ hb)) (d+1)
    rwa [mul_pow,heq] at hl
  rw [pow_succ'] at hm
  have ht : 0 < T := Nat.pow_pos hB
  exact (h T hT).not_ge (Nat.le_of_mul_le_mul_left hm ht)

lemma choose_maxima :
    ∃ P : ℕ → ℕ, Monotone P ∧ (∀ t, P t ≤ t) ∧
      (∀ t z, (pre t).count z ≤ P t) ∧ (∀ t, ∃ z, P t = (pre t).count z) := by
  let P := fun t : ℕ => (Icc 1 t).sup (fun z => (pre t).count z)
  have hp (t z : ℕ) : (pre t).count z ≤ P t := by
    by_cases h : 1 ≤ (pre t).count z
    · obtain ⟨i,hi,hu,rfl,_⟩ := rank_exists le_rfl h
      exact le_sup (f:=fun z => (pre t).count z)
        (mem_Icc.mpr ⟨(value_bound hi).1,(value_bound hi).2.trans hu⟩)
    omega
  have hw (t : ℕ) : ∃ z, P t = (pre t).count z := by
    by_cases h : t=0
    · subst t
      exact ⟨1,by simp [P,pre]⟩
    obtain ⟨z,hz,he⟩ := exists_max_image (Icc 1 t) (fun z => (pre t).count z)
      ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
    exact ⟨z,le_antisymm (Finset.sup_le he) (hp t z)⟩
  refine ⟨P,?_,fun t => Finset.sup_le (fun z _ => count_le t z),hp,hw⟩
  intro s t hst
  obtain ⟨z,hz⟩ := hw s
  rw [hz]
  exact (count_mono z hst).trans (hp t z)

/-! ## From two successive maxima to many distinct labels in even positions -/

/-- For a fixed y, two distinct odd visits to y after position one
must have different predecessors. -/
lemma odd_inj {i j y : ℕ} (hi : 1 < i) (hj : 1 < j) (ho : i%2=1) (ho' : j%2=1)
    (ha : a i=y) (ha' : a j=y) (he : a (i-1)=a (j-1)) : i=j := by
  rw [read_odd hi ho] at ha
  rw [read_odd hj ho'] at ha'
  have := rank_unique (by omega) (by omega) he (ha.trans ha'.symm)
  omega

/-- A rank not printed by t+1 can only have been reached in an odd
position. Such visits charge different earlier even labels. -/
lemma missed_ranks {t u : ℕ} (htu : t ≤ u) (y : ℕ) :
    ((Icc 1 ((pre t).count y)) \ (Icc 1 (t+1)).image a).card ≤
      (((Icc 1 u).filter fun i => i%2=0).image a).card := by
  let S := ((Icc 1 t).filter fun i => a i=y).filter fun i => i%2=1 ∧ 1 < i
  have sub : Icc 1 ((pre t).count y) \ (Icc 1 (t+1)).image a ⊆
      S.image (fun i => (pre i).count y) := by
    intro r hr
    obtain ⟨hr,hn⟩ := mem_sdiff.mp hr
    obtain ⟨hl,hu⟩ := mem_Icc.mp hr
    obtain ⟨i,hi,hit,he,hc⟩ := rank_exists hl hu
    have ho : i%2=1 := by
      by_contra! h
      apply hn
      exact mem_image.mpr ⟨i+1,mem_Icc.mpr ⟨by omega,by omega⟩,
        by rw [odd_rank hi (by omega),he,hc]⟩
    have h₁ : 1 < i := by
      by_contra! h₁
      have ha := count_le i y
      exact hn (mem_image.mpr ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩,by rw [show r=1 by omega];decide⟩)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hi,hit⟩,he⟩,ho,h₁⟩,hc⟩
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  apply card_le_card_of_injOn (fun i => a (i-1))
  · intro i hi
    obtain ⟨hm,ho,hp⟩ := mem_filter.mp hi
    have hu := (mem_Icc.mp (mem_filter.mp hm).1).2
    exact mem_image.mpr ⟨i-1,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩,rfl⟩
  · intro i hi j hj he
    obtain ⟨hi,ho,hp⟩ := mem_filter.mp hi
    obtain ⟨hj,ho',hp'⟩ := mem_filter.mp hj
    exact odd_inj hp hp' ho ho' (mem_filter.mp hi).2 (mem_filter.mp hj).2 he

lemma visits_vs_labels (t y : ℕ) :
    (pre t).count y ≤ 2*((Icc 1 t).image a).card+1 := by
  by_cases ht : 2 ≤ t
  case neg => have := count_le t y; omega
  have hm := (missed_ranks (le_refl t) y).trans (card_le_card (image_mono a (filter_subset _ _)))
  have h₁ : ((Icc 1 (t+1)).image a).card ≤ ((Icc 1 t).image a).card+1 := by
    refine le_trans (card_le_card ?_) (card_insert_le (a (t+1)) ((Icc 1 t).image a))
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    by_cases he : i=t+1
    · exact mem_insert.mpr (Or.inl (congrArg a he))
    exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨i,mem_Icc.mpr ⟨hl,by omega⟩,rfl⟩))
  have h₂ := le_card_sdiff ((Icc 1 (t+1)).image a) (Icc 1 ((pre t).count y))
  rw [Nat.card_Icc] at h₂
  omega

lemma many_active {P : ℕ → ℕ} (hp : ∀ t, ∃ z, P t = (pre t).count z) (t : ℕ) :
    P (P t) ≤ 4*(((Icc 1 (t+2)).filter fun i => i%2=0).image a).card+1 := by
  let A := ((Icc 1 (t+2)).filter fun i => i%2=0).image a
  let B := Icc 1 (P t) \ (Icc 1 (t+1)).image a
  have hB : B.card ≤ A.card := by
    obtain ⟨y,hy⟩ := hp t
    unfold B
    rw [hy]
    exact missed_ranks (by omega) y
  have sub : (Icc 1 (P t)).image a ⊆ A ∪ B.image a := by
    intro x hx
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    apply mem_union.mpr
    by_cases h : r ∈ (Icc 1 (t+1)).image a
    · obtain ⟨i,hi,he⟩ := mem_image.mp h
      obtain ⟨hl,hu⟩ := mem_Icc.mp hi
      obtain ⟨j,hj,hji,ho,ha⟩ := first_odd hl
      exact Or.inl (mem_image.mpr ⟨j+1,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
        by omega⟩,by rw [read_even hj (by omega),ha,he]⟩)
    exact Or.inr (mem_image.mpr ⟨r,mem_sdiff.mpr ⟨hr,h⟩,rfl⟩)
  have h := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  obtain ⟨z,hz⟩ := hp (P t)
  have hv := visits_vs_labels (P t) z
  change P (P t) ≤ 4*A.card+1
  omega

/-! ## A short inverse frequency bound

Only a bound up to constants is needed here. For the sharper constant
see the proof of oeis-a364969.R1.H2.R1.H1.R2.H1 in #303789.
-/

/-- Each source with at least y visits accounts for at most one odd y
and for at most one even y per index of y in the source's rank range. -/
lemma replay_bound {y : ℕ} (hy : 2 ≤ y) (t : ℕ) :
    (pre t).count y ≤ ∑ z ∈ (Icc 1 t).filter (fun z => y ≤ (pre t).count z),
      ((pre ((pre t).count z)).count y + 1) := by
  let H := (Icc 1 t).filter fun z => y ≤ (pre t).count z
  let V := (Icc 1 t).filter fun i => a i=y
  have odd : (V.filter fun i => i%2=1).card ≤ H.card := by
    apply card_le_card_of_injOn (fun i => a (i-1))
    · intro i hi
      obtain ⟨hv,ho⟩ := mem_filter.mp hi
      obtain ⟨hi,ha⟩ := mem_filter.mp hv
      obtain ⟨hl,hu⟩ := mem_Icc.mp hi
      have hn : i≠1 := by intro he; rw [he,show a 1=1 by decide] at ha; omega
      have hb := value_bound (by omega : 1 ≤ i-1)
      rw [read_odd (by omega) ho] at ha
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hb.1,hb.2.trans (by omega)⟩,ha.ge.trans (count_mono _ (by omega))⟩
    · intro i hi j hj he
      obtain ⟨hi,ho⟩ := mem_filter.mp hi
      obtain ⟨hj,ho'⟩ := mem_filter.mp hj
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
      obtain ⟨h₃,h₄⟩ := mem_filter.mp hj
      have hv (k : ℕ) (hk : k%2=1) (ha : a k=y) : 1 < k := by
        by_contra! h
        rw [show k=1 by omega,show a 1=1 by decide] at ha
        omega
      exact odd_inj (hv i ho h₂) (hv j ho' h₄) ho ho' h₂ h₄ he
  have ev : (V.filter fun i => ¬i%2=1).card ≤ ∑ z ∈ H, (pre ((pre t).count z)).count y := by
    let E := V.filter fun i => ¬i%2=1
    have back {i} (hi : i ∈ E) :
        4 ≤ i ∧ i ≤ t ∧ a (i-1) = (pre (i-2)).count (a (i-2)) ∧ a (a (i-1))=y := by
      obtain ⟨hi,he⟩ := mem_filter.mp hi
      obtain ⟨hi,ha⟩ := mem_filter.mp hi
      obtain ⟨hl,hu⟩ := mem_Icc.mp hi
      have hn : i≠2 := by intro h; rw [h,show a 2=1 by decide] at ha; omega
      exact ⟨by omega,hu,read_odd (i:=i-1) (by omega) (by omega),(copy_even hl (by omega)).symm.trans ha⟩
    simp_rw [← count_positions ((pre t).count _) y]
    rw [← card_sigma]
    apply card_le_card_of_injOn (fun i => ⟨a (i-2),a (i-1)⟩)
    · intro i hi
      obtain ⟨hl,hu,hr,hc⟩ := back hi
      have hv := value_bound (by omega : 1 ≤ i-2)
      have hb := value_bound (by omega : 1 ≤ i-1)
      have ha := value_bound hb.1
      have hd := hr.le.trans (count_mono _ (show i-2 ≤ t by omega))
      exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hv.1,hv.2.trans (by omega)⟩,
        hc.ge.trans (ha.2.trans hd)⟩,mem_filter.mpr ⟨mem_Icc.mpr ⟨hb.1,hd⟩,hc⟩⟩
    · intro i hi j hj he
      obtain ⟨hi,_,ri,_⟩ := back hi
      obtain ⟨hj,_,rj,_⟩ := back hj
      have h₁ : a (i-2) = a (j-2) := congrArg Sigma.fst he
      have h₂ : a (i-1) = a (j-1) := congrArg (fun p : Σ _ : ℕ, ℕ => p.2) he
      have := rank_unique (by omega) (by omega) h₁ (ri.symm.trans (h₂.trans rj))
      omega
  have hs := card_filter_add_card_filter_not (s:=V) (fun i => i%2=1)
  rw [sum_add_distrib, ← count_positions t y]
  simp
  unfold V H at *
  omega

lemma count_strict {t : ℕ} (ht : 3 ≤ t) (z : ℕ) : (pre t).count z < t := by
  have hn : ∃ i ∈ Icc 1 t, a i ≠ z := by
    by_cases h : z=1
    · exact ⟨3,mem_Icc.mpr ⟨by decide,ht⟩,by rw [h]; decide⟩
    · exact ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩,(show a 1=1 by decide).trans_ne (Ne.symm h)⟩
  obtain ⟨i,hi,he⟩ := hn
  have hs : ((Icc 1 t).filter fun i => a i=z) ⊂ Icc 1 t :=
    ⟨filter_subset _ _,fun h => he (mem_filter.mp (h hi)).2⟩
  have := card_lt_card hs
  rw [count_positions,Nat.card_Icc] at this
  omega

/-- Either enough rows have reached y to pay for the bound directly,
or at least y/8 positions lie outside those rows. This pays for the
extra unit needed to iterate the replay bound. -/
lemma inverse_bound {y t : ℕ} (hy : 3 ≤ y) (ht : y ≤ t) :
    y*((pre t).count y+1) ≤ 8*t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_contra! hbad
    let H := (Icc 1 t).filter fun z => y ≤ (pre t).count z
    let W := Icc 1 t \ H
    let S := (Icc 1 t).image a
    have hpart : (∑ z ∈ H, (pre t).count z) + (∑ z ∈ W, (pre t).count z) = t := by
      rw [add_comm,sum_sdiff (show H ⊆ Icc 1 t from filter_subset _ _),total]
    have hh : H.card * y ≤ t := by
      have h : (∑ _z ∈ H, y) ≤ ∑ z ∈ H, (pre t).count z :=
        sum_le_sum fun z hz => (mem_filter.mp hz).2
      simp at h
      omega
    have hk : 8*H.card ≤ (pre t).count y := by
      have hw := (Nat.mul_le_mul_left 8 hh).trans_lt hbad
      rw [← mul_assoc,mul_comm y] at hw
      by_contra! h
      exact hw.not_ge (Nat.mul_le_mul_right _ h)
    have hout : S.card ≤ (∑ z ∈ W, (pre t).count z) + H.card := by
      have hs : (S \ H).card ≤ ∑ z ∈ W, (pre t).count z := by
        rw [count_sum]
        refine le_trans (card_le_card ?_) (card_image_le (f:=a))
        intro z hz
        obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
        obtain ⟨hl,hu⟩ := mem_Icc.mp hi
        exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,mem_sdiff.mpr
          ⟨mem_Icc.mpr ⟨(value_bound hl).1,(value_bound hl).2.trans hu⟩,hn⟩⟩,rfl⟩
      have := le_card_sdiff H S
      omega
    have hm : y ≤ 2*S.card+1 := by
      have hp : 1 ≤ (pre t).count y := by
        by_contra! hn
        rw [show (pre t).count y=0 by omega] at hbad
        omega
      obtain ⟨i,hl,hu,he,_⟩ := rank_exists le_rfl hp
      rw [← he]
      exact output_bound (by omega) (visits_vs_labels t) hl hu
    have hd : (pre t).count y ≤ 2*S.card+1 := visits_vs_labels t y
    have hsum : y*(pre t).count y ≤ 8*∑ z ∈ H, (pre t).count z := by
      refine (Nat.mul_le_mul_left y (replay_bound (show 2 ≤ y by omega) t)).trans ?_
      rw [mul_sum,mul_sum]
      exact sum_le_sum fun z hz => ih _ (count_strict (by omega) z) (mem_filter.mp hz).2
    rw [Nat.mul_succ] at hbad
    omega

lemma inverse_edge (t y : ℕ) : y*(pre t).count y ≤ 8*t := by
  by_cases hv : (pre t).count y=0
  · simp [hv]
  obtain ⟨i,hl,hu,he,_⟩ := rank_exists le_rfl (by omega : 1 ≤ (pre t).count y)
  have ht := he ▸ (value_bound hl).2.trans hu
  by_cases hy : 3 ≤ y
  · have h := inverse_bound hy ht
    rw [Nat.mul_succ] at h
    omega
  have h := Nat.mul_le_mul (by omega : y ≤ 2) (count_le t y)
  omega

/-! ## Many first even visits have the same input and output

For a position e ≥ 4, count the event that a(e) has never occurred
at an earlier positive even index. Group the events by w = a(e−2)
and the rank r of the visit at e. The next even term is a(r).
-/

/-- A large value at an even index forces the preceding even value
and the outgoing rank to be small at the same time. -/
lemma pair_bound {e t b k : ℕ} (hp : 4 ≤ e) (he : e%2=0)
    (ht : e ≤ t) (hb : b < a e) (hk : 8*t ≤ b*k) :
    a (e-2) ∈ Icc 1 k ∧ (pre e).count (a e) ∈ Icc 1 k := by
  have hl : a e ≤ (pre (e-2)).count (a (e-2)) := by
    have hr := read_odd (i:=e-1) (by omega) (by omega)
    rw [show e-1-1=e-2 by omega] at hr
    rw [copy_even (by omega) he,← hr]
    exact (value_bound (value_bound (by omega : 1 ≤ e-1)).1).2
  constructor
  · refine mem_Icc.mpr ⟨(value_bound (by omega)).1,?_⟩
    by_contra! hw
    have hs := inverse_edge (e-2) (a (e-2))
    rw [Nat.mul_comm] at hs
    exact (Nat.mul_lt_mul_of_lt_of_lt (hb.trans_le hl) hw).not_ge (hs.trans (by omega))
  · refine mem_Icc.mpr ⟨rank_pos (by omega),?_⟩
    by_contra! hr
    exact (Nat.mul_lt_mul_of_lt_of_lt hb hr).not_ge ((inverse_edge e (a e)).trans (by omega))

/-- Discard labels already seen by s and labels at most b. Count all
the others by injecting their first even visits into a grid of pairs. -/
lemma start_bound {s t b k : ℕ} (hs : 2 ≤ s) (hk : 8*t ≤ b*k)
    (T : ℕ → ℕ → Finset ℕ)
    (hT : ∀ e ∈ Ioc s t, e%2=0 →
      a e ∉ ((Ico 1 e).filter fun i => i%2=0).image a →
      e ∈ T (a (e-2)) ((pre e).count (a e))) :
    (((Icc 1 t).filter fun i => i%2=0).image a).card ≤
      s+b + ∑ w ∈ Icc 1 k, ∑ r ∈ Icc 1 k, (T w r).card := by
  let U := (Ioc s t).filter fun e => e%2=0 ∧
    a e ∉ ((Ico 1 e).filter fun i => i%2=0).image a ∧ b < a e
  let A := ((Icc 1 t).filter fun i => i%2=0).image a
  have h : A ⊆ Icc 1 s ∪ Icc 1 b ∪ U.image a := by
    classical
    intro y hy
    obtain ⟨i,hi,ha⟩ := mem_image.mp hy
    obtain ⟨hi,hpar⟩ := mem_filter.mp hi
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    have ex : ∃ j, 1 ≤ j ∧ a j=y ∧ j%2=0 := ⟨i,hl,ha,hpar⟩
    let e := Nat.find ex
    obtain ⟨hp,he,he'⟩ : 1 ≤ e ∧ a e=y ∧ e%2=0 := Nat.find_spec ex
    have hm : e ≤ t := (Nat.find_min' ex ⟨hl,ha,hpar⟩).trans hu
    rw [← he]
    have hv := value_bound hp
    by_cases h₀ : e ≤ s
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_Icc.mpr ⟨hv.1,hv.2.trans h₀⟩))))
    by_cases h₁ : a e ≤ b
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_Icc.mpr ⟨hv.1,h₁⟩))))
    refine mem_union.mpr (Or.inr (mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨by omega,hm⟩,he',?_,by omega⟩,rfl⟩))
    intro h'
    obtain ⟨j,hj,hje⟩ := mem_image.mp h'
    obtain ⟨hj,ho⟩ := mem_filter.mp hj
    obtain ⟨hjl,hju⟩ := mem_Ico.mp hj
    exact Nat.find_min ex hju ⟨hjl,hje.trans he,ho⟩
  have hu : U.card ≤ ∑ w ∈ Icc 1 k, ∑ r ∈ Icc 1 k, (T w r).card := by
    let S := fun w => (Icc 1 k).sigma (T w)
    have hin : U.card ≤ ((Icc 1 k).sigma S).card := by
      apply card_le_card_of_injOn (fun e => ⟨a (e-2),⟨(pre e).count (a e),e⟩⟩)
      · intro e he
        obtain ⟨hl,hp,h₀,hb⟩ := mem_filter.mp he
        obtain ⟨hs',ht⟩ := mem_Ioc.mp hl
        obtain ⟨hw,hr⟩ := pair_bound (by omega) hp ht hb hk
        exact mem_sigma.mpr ⟨hw,mem_sigma.mpr ⟨hr,hT e hl hp h₀⟩⟩
      · exact fun _ _ _ _ eq => congrArg (fun v : Σ _ : ℕ, Σ _ : ℕ, ℕ => v.2.2) eq
    simpa only [card_sigma,S] using hin
  have hug := (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add
    (card_union_le _ _) card_image_le))
  rw [Nat.card_Icc,Nat.card_Icc] at hug
  change A.card ≤ _
  omega

lemma large_pair {k : ℕ} (hk : 1 ≤ k) (T : ℕ → ℕ → Finset ℕ) :
    ∃ w ∈ Icc 1 k, ∃ r ∈ Icc 1 k,
      (∑ u ∈ Icc 1 k, ∑ v ∈ Icc 1 k, (T u v).card) ≤ k^2 * (T w r).card := by
  let U := Icc 1 k
  have hU : U.Nonempty := ⟨1,mem_Icc.mpr ⟨le_rfl,hk⟩⟩
  obtain ⟨w,hw,h₁⟩ := exists_max_image U (fun u => ∑ v ∈ U, (T u v).card) hU
  obtain ⟨r,hr,h₂⟩ := exists_max_image U (fun v => (T w v).card) hU
  refine ⟨w,hw,r,hr,?_⟩
  calc
    _ ≤ ∑ _u ∈ U, ∑ _v ∈ U, (T w r).card :=
      sum_le_sum fun u hu => (h₁ u hu).trans (sum_le_sum h₂)
    _ = _ := by simp [U,pow_two,mul_assoc]

lemma pair_density {P : ℕ → ℕ} (hu : ∀ t, P t ≤ t) (hp : ∀ t, ∃ z, P t = (pre t).count z)
    {t s : ℕ} (_ht : 2 ≤ t) (hs : 2 ≤ s) (hK : 16*(s+2) ≤ P (P t))
    (T : ℕ → ℕ → Finset ℕ)
    (hT : ∀ e ∈ Ioc s (t+2), e%2=0 →
      a e ∉ ((Ico 1 e).filter fun i => i%2=0).image a →
      e ∈ T (a (e-2)) ((pre e).count (a e))) :
    ∃ k w r, w ∈ Icc 1 k ∧ r ∈ Icc 1 k ∧
      P (P t)*k ≤ 272*t ∧ P (P t) ≤ 8*(k^2 * (T w r).card) := by
  let K := P (P t)
  let b := K/16+1
  let k := (8*(t+2))/b+1
  have hb : 1 ≤ b := Nat.succ_pos _
  have hk : 1 ≤ k := Nat.succ_pos _
  have hkt : K ≤ t := (hu _).trans (hu t)
  have hbk : 8*(t+2) ≤ b*k := Nat.le_of_lt (Nat.lt_mul_div_succ _ hb)
  have hsmall : K*k ≤ 272*t := by
    have hkb : K ≤ 16*b := by unfold b; omega
    have hkp : b*k ≤ 8*(t+2)+b := by
      unfold k
      rw [Nat.mul_add,Nat.mul_one]
      exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
    have hw := Nat.mul_le_mul_right k hkb
    rw [Nat.mul_assoc] at hw
    unfold b at *
    omega
  obtain ⟨w,hw,r,hr,hm⟩ := large_pair hk T
  have hh := start_bound hs hbk T hT
  have hl := many_active hp t
  refine ⟨k,w,r,hw,hr,hsmall,?_⟩
  unfold b K at hh
  omega

/-! ## Extracting a pair with no uniform power saving -/

lemma power_combine {K L t p : ℕ} (ht : 1 ≤ t)
    (h₁ : t^(p+1) ≤ K^(p+2)) (h₂ : K^(p+1) ≤ L*t^p) :
    t ≤ L^(p+2) := by
  have hbad : t*t^(p*(p+2)) ≤ L^(p+2)*t^(p*(p+2)) := by
    calc
      t*t^(p*(p+2)) = (t^(p+1))^(p+1) := by
        rw [← pow_mul,show (p+1)*(p+1)=p*(p+2)+1 by ring,pow_succ']
      _ ≤ (K^(p+2))^(p+1) := Nat.pow_le_pow_left h₁ _
      _ = (K^(p+1))^(p+2) := by rw [← pow_mul,← pow_mul,Nat.mul_comm (p+2)]
      _ ≤ (L*t^p)^(p+2) := Nat.pow_le_pow_left h₂ _
      _ = L^(p+2)*t^(p*(p+2)) := by rw [mul_pow,← pow_mul]
  exact Nat.le_of_mul_le_mul_right hbad (Nat.pow_pos ht)

lemma power_floor {K t p : ℕ} (hK : 1 ≤ K) (h₁ : t^(p+1) ≤ K^(p+2)) :
    t ≤ K^2 := by
  by_contra! h
  have h₃ := Nat.pow_lt_pow_left h (by omega : p+1 ≠ 0)
  rw [← pow_mul] at h₃
  exact (h₃.trans_le h₁).not_ge (Nat.pow_le_pow_right hK (by omega))

lemma power_pair {K t k w r C d A : ℕ} (ht : 2 ≤ t)
    (hw : w ≤ k) (hr : r ≤ k) (h₁ : K*k ≤ 272*t) (h₂ : K ≤ 8*(k^2*A))
    (h₃ : A^(d+1) ≤ C*(w*r*(t+2))^d) :
    K^(5*d+2+1) ≤ (8^(d+1)*C*2^d*272^(4*d+2))*t^(5*d+2) := by
  have hh : w*r*(t+2) ≤ k^2*(2*t) := by rw [pow_two]; exact Nat.mul_le_mul (Nat.mul_le_mul hw hr) (by omega)
  have ha : A^(d+1) ≤ C*(k^2*(2*t))^d :=
    h₃.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hh _))
  calc
    K^(5*d+2+1) = K^(4*d+2) * K^(d+1) := by rw [← pow_add]; congr 1; omega
    _ ≤ K^(4*d+2) * (8*(k^2*A))^(d+1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₂ _)
    _ = K^(4*d+2) * (8^(d+1) * ((k^2)^(d+1) * A^(d+1))) := by rw [mul_pow,mul_pow]
    _ ≤ K^(4*d+2) * (8^(d+1) * ((k^2)^(d+1) * (C*(k^2*(2*t))^d))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ha))
    _ = 8^(d+1)*C*2^d*t^d*(K*k)^(4*d+2) := by ring
    _ ≤ 8^(d+1)*C*2^d*t^d*(272*t)^(4*d+2) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ _)
    _ = _ := by ring

lemma raise_power {t w r M A C p d : ℕ} (hw : 1 ≤ w) (hr : 1 ≤ r)
    (hm : M ≤ t) (h : M^(p+1) ≤ A * (w*r*t)^p) (hc : A ≤ C) (hp : p ≤ d) :
    M^(d+1) ≤ C * (w*r*t)^d := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hp
  have hl := hm.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos hw hr))
  rw [show p+q+1=p+1+q by omega, pow_add, pow_add _ p q,← mul_assoc]
  exact Nat.mul_le_mul (h.trans (Nat.mul_le_mul_right _ hc)) (Nat.pow_le_pow_left hl _)

/-- Fix the start s and the constants C,d. Some later endpoint t has
a pair (w,r) whose number M of first even visits satisfies
M^(d+1) > C (w r t)^d. Both the pair and the endpoint can vary. -/
theorem frequent_pair (s C d : ℕ) (hs : 2 ≤ s) :
    ∃ t w r : ℕ, s < t ∧ 1 ≤ w ∧ 1 ≤ r ∧
      C*(w*r*t)^d < ((Ioc s t).filter fun e =>
        e%2=0 ∧ a e ∉ ((Ico 1 e).filter fun i => i%2=0).image a ∧
        a (e-2)=w ∧ (pre e).count (a e)=r).card^(d+1) := by
  obtain ⟨P,hm,hu,hp,hw⟩ := choose_maxima
  let p := 5*d+2
  let L := 8^(d+1)*C*2^d*272^(4*d+2)
  obtain ⟨t,ht,hf⟩ := nested_peaks hm hu hp 2 (p+1)
    (L^(p+2)+(16*(s+2))^2+s+2) (by decide) (by omega)
  change t^(p+1) ≤ (P (P t))^(p+2) at hf
  have ht' : 1 ≤ t := by omega
  have hpt : 1 ≤ P t := (rank_pos ht').trans (hp t _)
  have hll := power_floor ((rank_pos hpt).trans (hp _ _)) hf
  have hK : 16*(s+2) ≤ P (P t) := by
    by_contra! h
    have := Nat.pow_lt_pow_left h (by decide : 2≠0)
    omega
  let T := fun w r => (Ioc s (t+2)).filter fun e =>
    e%2=0 ∧ a e ∉ ((Ico 1 e).filter fun i => i%2=0).image a ∧
    a (e-2)=w ∧ (pre e).count (a e)=r
  obtain ⟨k,w,r,hw,hr,h₁,h₂⟩ := pair_density hu hw (by omega : 2 ≤ t) hs hK T
    (fun _ hi he hn => mem_filter.mpr ⟨hi,he,hn,rfl,rfl⟩)
  obtain ⟨hw₁,hw₂⟩ := mem_Icc.mp hw
  obtain ⟨hr₁,hr₂⟩ := mem_Icc.mp hr
  refine ⟨t+2,w,r,by omega,hw₁,hr₁,?_⟩
  by_contra! h
  have ha : (P (P t))^(p+1) ≤ L*t^p := power_pair (by omega) hw₂ hr₂ h₁ h₂ h
  have := power_combine (by omega) hf ha
  omega

/-! ## Two open estimates

At an event e in either statement, the three consecutive even terms are
w, a(e), a(r). The first estimate concerns immediate returns to w.
The second concerns transfers to another label. Both concern finite
intervals without a 1, and their exponents need not agree.
-/

/-- Bound the multiplicity of first visits that return to the same label. -/
def H1 : Prop :=
  ∃ C d : ℕ, ∀ s t w r : ℕ, 2 ≤ s → s < t → 1 ≤ w → 1 ≤ r →
    (∀ i : ℕ, s < i → i ≤ t → a i ≠ 1) → a r=w →
      ((Ioc s t).filter fun e =>
        e%2=0 ∧ a e ∉ ((Ico 1 e).filter fun i => i%2=0).image a ∧
        a (e-2)=w ∧ (pre e).count (a e)=r).card^(d+1) ≤ C*(w*r*t)^d

/-- Bound the multiplicity of first visits that move to a different label. -/
def H2 : Prop :=
  ∃ C d : ℕ, ∀ s t w r : ℕ, 2 ≤ s → s < t → 1 ≤ w → 1 ≤ r →
    (∀ i : ℕ, s < i → i ≤ t → a i ≠ 1) → a r≠w →
      ((Ioc s t).filter fun e =>
        e%2=0 ∧ a e ∉ ((Ico 1 e).filter fun i => i%2=0).image a ∧
        a (e-2)=w ∧ (pre e).count (a e)=r).card^(d+1) ≤ C*(w*r*t)^d

lemma next_one (ret : H1) (move : H2) (s : ℕ) (hs : 2 ≤ s) :
    ∃ i, s < i ∧ a i = 1 := by
  obtain ⟨C,p,hp⟩ := ret
  obtain ⟨B,q,hq⟩ := move
  obtain ⟨t,w,r,ht,hw,hr,hbad⟩ := frequent_pair s (C+B) (p+q) hs
  by_contra! h
  have hn : ∀ i, s < i → i ≤ t → a i ≠ 1 := fun i hi _ => h i hi
  apply hbad.not_ge
  have hm (f : ℕ → Prop) [DecidablePred f] : ((Ioc s t).filter f).card ≤ t := by
    apply (card_le_card (filter_subset _ _)).trans
    rw [Nat.card_Ioc]
    omega
  by_cases he : a r=w
  · exact raise_power hw hr (hm _) (hp s t w r hs ht hw hr hn he) (by omega) (by omega)
  · exact raise_power hw hr (hm _) (hq s t w r hs ht hw hr hn he) (by omega) (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a364969.main := by
  intro ret move k hk
  have unbounded (n : ℕ) : ∃ t, n ≤ (pre t).count 1 := by
    induction n with
    | zero => exact ⟨0,Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨t,ht⟩ := ih
      obtain ⟨i,hi,ha⟩ := next_one ret move (t+2) (by omega)
      refine ⟨i,?_⟩
      rw [hit_inc (by omega) ha]
      exact Nat.succ_le_succ (ht.trans (count_mono _ (by omega)))
  by_cases he : k=1
  · exact ⟨1,le_rfl,by rw [he]; decide⟩
  obtain ⟨t,ht⟩ := unbounded k
  obtain ⟨i,hi,_,ha,hr⟩ := rank_exists hk ht
  have hn : i%2≠1 := by
    intro ho
    have := first_odd_one hi ho ha
    have := count_le i 1
    omega
  exact ⟨i+1,by omega,by rw [odd_rank hi (by omega),ha,hr]⟩

end OMA.R_oeis_a364969_R3
