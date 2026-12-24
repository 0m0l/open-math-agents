import OMAStatements.S_oeis_a055176

/-!
# A055176 via counting reports over time

Write N(t) for the number of distinct labels. Each source reports a
given frequency at most once. In a window of L stages the new sources
can make at most L reports each. A cutoff halfway across the population
increase then shows N(k²) ≤ 1 + 10k³, unconditionally.

Consider the labels larger than N(t). The first hypothesis asks for
their cumulative population to exceed every multiple of k³ by suitably
chosen square times k². The second bounds their average number of reports.

Subtracting the age of a label from its count removes the one mandatory
copy per stage, leaving the number of reports, including the initial
seed as one report. If m never occurs, each label can spend at most m
stages with only one report. This contradicts the two hypotheses.
-/

namespace OMA.R_oeis_a055176_R2

open OMA.S_oeis_a055176 Finset

/-- The cumulative number of labels above N(t) has unbounded ratio to
1 + k³ along square times. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K * (1+k^3) < ∑ t ∈ range (k*k),
    ((stage t).toFinset.filter fun x => (stage t).toFinset.card < x).card

/-- Above N(t), the total number of reports is at most three halves of
the population plus a bounded error. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ t : ℕ,
    let U := (stage t).toFinset.filter fun x => (stage t).toFinset.card < x
    2*(∑ x ∈ U, ((stage t).count x - (t - sInf {j : ℕ | x ∈ stage j}))) ≤ 3*U.card+C

lemma persists {i j x : ℕ} (le : i ≤ j) (hx : x ∈ stage i) : x ∈ stage j := by
  induction j, le using Nat.le_induction with
  | base => exact hx
  | succ j _ ih => rw [stage]; exact List.mem_append_left _ ih

lemma nested {i j : ℕ} (le : i ≤ j) : (stage i).toFinset ⊆ (stage j).toFinset := by
  intro x hx
  exact List.mem_toFinset.mpr (persists le (List.mem_toFinset.mp hx))

lemma step (t x : ℕ) (hx : x ∈ stage t) :
    (stage t).count x < (stage (t+1)).count x := by
  have mem : x ∈ nextSegment (stage t) :=
    List.mem_flatMap.mpr ⟨x,List.mem_eraseDups.mpr hx,by simp⟩
  rw [stage, List.count_append]
  exact Nat.lt_add_of_pos_right (List.count_pos_iff.mpr mem)

lemma slope {i j x : ℕ} (le : i ≤ j) (hx : x ∈ stage i) :
    (stage i).count x + (j-i) ≤ (stage j).count x := by
  induction j, le using Nat.le_induction with
  | base => simp
  | succ j ij ih =>
    have h := step j x (persists ij hx)
    omega

lemma reported (t x : ℕ) (hx : x ∈ stage t) : (stage t).count x ∈ stage (t+1) := by
  rw [stage, List.mem_append]
  exact Or.inr (List.mem_flatMap.mpr ⟨x,List.mem_eraseDups.mpr hx,by simp⟩)

lemma lifetime (m : ℕ) (hm : 0 < m) (miss : ∀ j, m ∉ stage j)
    (t x : ℕ) (hx : x ∈ stage t)
    (low : (stage t).count x = t - sInf {j : ℕ | x ∈ stage j} + 1) :
    t < sInf {j : ℕ | x ∈ stage j} + m := by
  let b := sInf {j : ℕ | x ∈ stage j}
  have birth : x ∈ stage b := Nat.sInf_mem (s := {j : ℕ | x ∈ stage j}) ⟨t,hx⟩
  change (stage t).count x = t-b+1 at low
  change t < b+m
  by_contra! late
  let j := b+m-1
  have bj : b ≤ j := by unfold j; omega
  have jt : j ≤ t := by unfold j; omega
  have hj := persists bj birth
  have pos := List.count_pos_iff.mpr birth
  have sl := slope bj birth
  have sr := slope jt hj
  have eq : (stage j).count x = m := by unfold j at *; omega
  exact miss (j+1) (eq ▸ reported j x hj)

lemma sum_lifetimes (S N : ℕ → ℕ) (mono : Monotone N) (m : ℕ)
    (small : ∀ t, S t ≤ N t) (old : ∀ t, m ≤ t → S t + N (t-m) ≤ N t)
    (T : ℕ) : ∑ t ∈ range T, S t ≤ m * N T := by
  have aux (k : ℕ) : (∑ t ∈ range k, S t) + ∑ t ∈ range (k-m), N t ≤ ∑ t ∈ range k, N t := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, sum_range_succ N k]
      by_cases h : m ≤ k
      · rw [show k+1-m = k-m+1 by omega, sum_range_succ]
        have := old k h
        omega
      · rw [show k+1-m = k-m by omega]
        have := small k
        omega
  have tail : (∑ t ∈ range (T-(T-m)), N (T-m+t)) ≤ m * N T := by
    calc
      _ ≤ ∑ _t ∈ range (T-(T-m)), N T := by
        apply sum_le_sum
        intro t ht
        have := mem_range.mp ht
        exact mono (by omega)
      _ = (T-(T-m))*N T := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have h := aux T
  have eq := sum_range_add N (T-m) (T-(T-m))
  rw [show T-m+(T-(T-m)) = T by omega] at eq
  omega

lemma lifetime_bound (m : ℕ) (hm : 0 < m) (miss : ∀ j, m ∉ stage j) (T : ℕ) :
    (∑ t ∈ range T, ((stage t).toFinset.filter fun x =>
      (stage t).count x = t - sInf {j : ℕ | x ∈ stage j} + 1).card) ≤
    m * (stage T).toFinset.card := by
  let N := fun t => (stage t).toFinset.card
  let U := fun t => (stage t).toFinset.filter fun x =>
    (stage t).count x = t - sInf {j : ℕ | x ∈ stage j} + 1
  have mono : Monotone N := fun _ _ le => card_le_card (nested le)
  have small (t : ℕ) : (U t).card ≤ N t := card_le_card (filter_subset _ _)
  have old (t : ℕ) (ht : m ≤ t) : (U t).card + N (t-m) ≤ N t := by
    have sub : U t ⊆ (stage t).toFinset \ (stage (t-m)).toFinset := by
      intro x hx
      obtain ⟨mem,low⟩ := mem_filter.mp hx
      refine mem_sdiff.mpr ⟨mem,?_⟩
      intro h
      have early := Nat.sInf_le (s := {j : ℕ | x ∈ stage j})
        (show t-m ∈ {j : ℕ | x ∈ stage j} from List.mem_toFinset.mp h)
      have late := lifetime m hm miss t x (List.mem_toFinset.mp mem) low
      omega
    have bound := card_le_card sub
    have inc := nested (show t-m ≤ t by omega)
    rw [card_sdiff_of_subset inc] at bound
    have := card_le_card inc
    unfold N
    omega
  exact sum_lifetimes (fun t => (U t).card) N mono m small old T

lemma distinct_list (l : List ℕ) : l.eraseDups.Nodup := by
  generalize eq : l.length = n
  induction n using Nat.strong_induction_on generalizing l with
  | h n ih =>
    cases l with
    | nil => simp
    | cons a l =>
      rw [List.eraseDups_cons,List.nodup_cons]
      refine ⟨by simp,ih _ ?_ _ rfl⟩
      rw [← eq, List.length_cons]
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)

lemma extends_list {i j : ℕ} (le : i ≤ j) :
    (stage i).eraseDups <+: (stage j).eraseDups := by
  induction j, le using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ j _ ih =>
    apply ih.trans
    rw [stage,List.eraseDups_append]
    exact ⟨_,rfl⟩

lemma positive (t x : ℕ) (hx : x ∈ stage t) : 1 ≤ x := by
  induction t generalizing x with
  | zero => simp [stage] at hx; omega
  | succ t ih =>
    rw [stage, List.mem_append] at hx
    rcases hx with old | new
    · exact ih x old
    obtain ⟨y,hy,hx⟩ := List.mem_flatMap.mp new
    have mem := List.mem_eraseDups.mp hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ih _ mem
    · exact List.count_pos_iff.mpr mem

/-- The first n reports of the seed have distinct values. -/
lemma long_enough (n : ℕ) : n ≤ (stage n).eraseDups.length := by
  let g := fun i => (stage i).count 2
  have seed (t : ℕ) : 2 ∈ stage t := persists (Nat.zero_le t) (by simp [stage])
  have inc : StrictMono g := strictMono_nat_of_lt_succ (fun t => step t _ (seed t))
  have sub : (range n).image g ⊆ (stage n).eraseDups.toFinset := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    exact List.mem_toFinset.mpr (List.mem_eraseDups.mpr
      (persists (Nat.succ_le_of_lt (mem_range.mp ht)) (reported _ _ (seed t))))
  have h := card_le_card sub
  rwa [card_image_of_injective _ inc.injective, card_range,
    List.toFinset_card_of_nodup (distinct_list _)] at h

lemma read_at (t i : ℕ) (hi : i < (stage t).eraseDups.length) :
    a (i+1) = (stage t).eraseDups[i] := by
  let S := {j : ℕ | i < (stage j).eraseDups.length}
  have mem : t ∈ S := hi
  have ok : i < (stage (sInf S)).eraseDups.length := Nat.sInf_mem ⟨t,mem⟩
  change (stage (sInf S)).eraseDups.getD i 0 = _
  rw [List.getD_eq_getElem _ _ ok]
  exact (extends_list (Nat.sInf_le mem)).getElem ok

lemma into : Set.MapsTo a (Set.Ici 1) (Set.Ici 1) := by
  rintro (_ | i) hi
  · exact False.elim (Nat.not_succ_le_zero _ hi)
  rw [read_at (i+1) i (long_enough _)]
  exact positive _ _ (List.mem_eraseDups.mp (List.getElem_mem _))

lemma injects : Set.InjOn a (Set.Ici 1) := by
  intro i hi j hj eq
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt (show 0 < i from hi))
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt (show 0 < j from hj))
  let t := i+j+1
  have len := long_enough t
  rw [read_at t i (by unfold t at *; omega), read_at t j (by unfold t at *; omega)] at eq
  exact congrArg Nat.succ ((distinct_list (stage t)).getElem_inj_iff.mp eq)


lemma extra_count (l : List ℕ) (x : ℕ) :
    (nextSegment l).count x ≤ 1 + (l.toFinset.filter fun y => l.count y = x).card := by
  have split (r : List ℕ) :
      (r.flatMap fun y => [y,l.count y]).count x =
        r.count x + (r.filter fun y => l.count y == x).length := by
    induction r with
    | nil => simp
    | cons y r ih =>
      simp only [List.flatMap_cons,List.count_append,List.count_cons,List.count_nil,
        List.filter_cons,ih]
      split_ifs <;> simp <;> omega
  have seteq : l.eraseDups.toFinset = l.toFinset := by ext; simp
  have card := List.toFinset_card_of_nodup
    ((distinct_list l).filter (fun y => l.count y == x))
  simp only [List.toFinset_filter,seteq,beq_iff_eq] at card
  rw [nextSegment,split,card]
  exact Nat.add_le_add_right (List.nodup_iff_count.mp (distinct_list l) x) _

/-- Count each source at most once for each label it reports. -/
lemma count_bound (t x : ℕ) :
    (stage t).count x ≤ t+1 + ((stage t).toFinset.filter fun y =>
      ∃ i < t, y ∈ stage i ∧ (stage i).count y = x).card := by
  classical
  induction t with
  | zero =>
    have h := List.nodup_iff_count.mp (show (stage 0).Nodup by simp [stage]) x
    exact h.trans (Nat.le_add_right _ _)
  | succ t ih =>
    let U := (stage t).toFinset.filter fun y => ∃ i < t, y ∈ stage i ∧ (stage i).count y = x
    let V := (stage t).toFinset.filter fun y => (stage t).count y = x
    let W := (stage (t+1)).toFinset.filter fun y =>
      ∃ i < t+1, y ∈ stage i ∧ (stage i).count y = x
    have dis : Disjoint U V := by
      apply Finset.disjoint_left.mpr
      intro y hy hv
      obtain ⟨_,i,lt,mi,eq⟩ := mem_filter.mp hy
      have e := (mem_filter.mp hv).2
      have h := slope lt.le mi
      omega
    have sub : U ∪ V ⊆ W := by
      intro y hy
      rcases mem_union.mp hy with hu | hv
      · obtain ⟨mem,i,lt,hi⟩ := mem_filter.mp hu
        exact mem_filter.mpr ⟨nested (Nat.le_succ t) mem, i, by omega, hi⟩
      · obtain ⟨mem,eq⟩ := mem_filter.mp hv
        exact mem_filter.mpr ⟨nested (Nat.le_succ t) mem,t,by omega,List.mem_toFinset.mp mem,eq⟩
    have card := card_le_card sub
    rw [card_union_of_disjoint dis] at card
    change (stage t).count x ≤ t+1 + U.card at ih
    have add : (nextSegment (stage t)).count x ≤ 1 + V.card := extra_count _ _
    change (stage (t+1)).count x ≤ t+1+1 + W.card
    rw [stage,List.count_append]
    omega

lemma upper_count (t x : ℕ) :
    (stage t).count x ≤ t+1 + (stage t).toFinset.card :=
  (count_bound t x).trans (Nat.add_le_add_left (card_filter_le _ _) _)

/-- At most L reports per recent source in a window of L stages. -/
lemma window_mass (s L : ℕ) (U : Finset ℕ) :
    ∑ x ∈ U, (stage (s+L)).count x ≤
    U.card * (s+L+1+(stage s).toFinset.card) +
    ((stage (s+L)).toFinset \ (stage s).toFinset).card * L := by
  classical
  let R := (stage (s+L)).toFinset \ (stage s).toFinset
  let B := fun y => (range L).image (fun j => (stage (s+j)).count y)
  have bound (x : ℕ) : (stage (s+L)).count x ≤
      s+L+1+(stage s).toFinset.card + ∑ y ∈ R, if x ∈ B y then 1 else 0 := by
    rw [sum_boole,Nat.cast_id,add_assoc]
    apply (count_bound _ _).trans
    apply Nat.add_le_add_left
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro y hy
    obtain ⟨mem,i,lt,hi,eq⟩ := mem_filter.mp hy
    by_cases old : y ∈ (stage s).toFinset
    · exact mem_union_left _ old
    have ge : s ≤ i := by
      by_contra! h
      exact old (List.mem_toFinset.mpr (persists h.le hi))
    exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem,old⟩,
      mem_image.mpr ⟨i-s,mem_range.mpr (by omega),by rw [Nat.add_sub_of_le ge,eq]⟩⟩)
  refine (sum_le_sum (s := U) fun x _ => bound x).trans ?_
  rw [sum_add_distrib,sum_const,smul_eq_mul,sum_comm]
  apply Nat.add_le_add_left
  change _ ≤ R.card*L
  rw [← smul_eq_mul]
  apply sum_le_card_nsmul
  intro y _
  rw [sum_boole,Nat.cast_id]
  refine (card_le_card (show (U.filter fun x => x ∈ B y) ⊆ B y from
    fun _ h => (mem_filter.mp h).2)).trans ?_
  exact card_image_le.trans (card_range L).le

lemma origin (t x : ℕ) (hx : x ∈ stage t) (gt : 2 < x) :
    ∃ i < t, ∃ y ∈ stage i, (stage i).count y = x := by
  induction t with
  | zero => simp [stage] at hx; omega
  | succ t ih =>
    have from_old (h : x ∈ stage t) : ∃ i < t+1, ∃ y ∈ stage i, (stage i).count y = x := by
      obtain ⟨i,hi,rest⟩ := ih h
      exact ⟨i,by omega,rest⟩
    rw [stage,List.mem_append] at hx
    rcases hx with old | new
    · exact from_old old
    obtain ⟨y,hy,he⟩ := List.mem_flatMap.mp new
    have h := List.mem_eraseDups.mp hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | eq
    · exact from_old h
    · exact ⟨t,by omega,y,h,eq.symm⟩

/-- All large values were generated by large sources. -/
lemma large_labels (s L J : ℕ) (hJ : s+L+2+(stage s).toFinset.card ≤ J) :
    (stage (s+L)).toFinset.card ≤ J +
      L*((stage (s+L)).toFinset.filter fun y => J < (stage (s+L)).count y).card := by
  let U := (stage (s+L)).toFinset.filter fun y => J < (stage (s+L)).count y
  let V := (range L ×ˢ U).image (fun p => (stage (s+p.1)).count p.2)
  have sub : (stage (s+L)).toFinset ⊆ Icc 1 J ∪ V := by
    intro x hx
    have mem := List.mem_toFinset.mp hx
    by_cases small : x ≤ J
    · exact mem_union_left _ (mem_Icc.mpr ⟨positive _ _ mem,small⟩)
    obtain ⟨i,hi,y,hy,eq⟩ := origin _ _ mem (by omega)
    have ge : s ≤ i := by
      by_contra! lt
      have := upper_count i y
      have h := card_le_card (nested lt.le)
      omega
    have yU : y ∈ U := by
      have := slope hi.le hy
      exact mem_filter.mpr ⟨List.mem_toFinset.mpr (persists hi.le hy),by omega⟩
    refine mem_union_right _ (mem_image.mpr ⟨(i-s,y),
      mem_product.mpr ⟨mem_range.mpr (by omega),yU⟩,?_⟩)
    change (stage (s+(i-s))).count y = x
    rwa [Nat.add_sub_of_le ge]
  have hV : V.card ≤ L*U.card := by
    have eq : (range L ×ˢ U).card = L*U.card := by simp
    exact card_image_le.trans eq.le
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (by simp) hV))

/-- Use a cutoff half the population increase above the old upper bound.
At most twice the window length many sources can exceed this cutoff. -/
lemma window_growth (s L : ℕ) : (stage (s+L)).toFinset.card ≤
    (stage s).toFinset.card + 2*(s+L+2) + 4*L*L := by
  let R := ((stage (s+L)).toFinset \ (stage s).toFinset).card
  let J := s+L+2+(stage s).toFinset.card+R/2
  let U := (stage (s+L)).toFinset.filter fun y => J < (stage (s+L)).count y
  have high : U.card * J ≤ ∑ x ∈ U, (stage (s+L)).count x := by
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum fun x hx => (mem_filter.mp hx).2.le
  have tot := high.trans (window_mass s L U)
  change U.card * J ≤ U.card * (s+L+1+(stage s).toFinset.card) + R * L at tot
  have cut : U.card ≤ 2*L := by
    by_contra! lt
    have h : U.card * (R/2+1) > R*L := by
      have h' : R ≤ 2*(R/2+1) := by omega
      nlinarith [Nat.mul_le_mul_right L h', Nat.mul_lt_mul_of_pos_right lt
        (show 0 < R/2+1 by omega)]
    unfold J at tot
    nlinarith
  have pop : (stage (s+L)).toFinset.card ≤ J + L*U.card :=
    large_labels s L J (by unfold J; omega)
  have eq : R + (stage s).toFinset.card = (stage (s+L)).toFinset.card :=
    card_sdiff_add_card_eq_card (nested (by omega))
  unfold J at pop
  have twice : 4*L*L = 2*(2*L*L) := by ring
  have h : L*U.card ≤ 2*L*L := by nlinarith [Nat.mul_le_mul_left L cut]
  omega

/-- A uniform subquadratic bound, without either growth hypothesis. -/
lemma square_bound (k : ℕ) : (stage (k*k)).toFinset.card ≤ 1+10*k^3 := by
  have aux (j : ℕ) (hj : j ≤ k) : (stage (j*k)).toFinset.card ≤ 1+10*j*k*k := by
    induction j with
    | zero => simp [stage]
    | succ j ih =>
      have jk := Nat.mul_le_mul_right k hj
      have hk : 1 ≤ k*k := Nat.mul_pos (by omega) (by omega)
      rw [Nat.succ_mul] at jk ⊢
      have w := window_growth (j*k) k
      nlinarith [ih (by omega)]
  exact (aux k le_rfl).trans (by apply le_of_eq; ring)

lemma covered (many : H1) (few : H2) (m : ℕ) (hm : 0 < m) :
    ∃ t, m ∈ stage t := by
  by_contra! miss
  let N := fun t => (stage t).toFinset.card
  let age := fun t x => t - sInf {j : ℕ | x ∈ stage j}
  let U := fun t => (stage t).toFinset.filter fun x => N t < x
  let S := fun t => (stage t).toFinset.filter fun x => (stage t).count x = age t x + 1
  obtain ⟨C,hC⟩ := few
  have local_bound (t : ℕ) : (U t).card ≤ 2*(S t).card+C := by
    let D := fun x => (stage t).count x - age t x
    have count (x : ℕ) (hx : x ∈ U t) :
        2 ≤ D x + (if x ∈ S t then 1 else 0) := by
      have mem := (mem_filter.mp hx).1
      let b := sInf {j : ℕ | x ∈ stage j}
      have hb : b ≤ t := Nat.sInf_le (s := {j : ℕ | x ∈ stage j})
        (show t ∈ {j : ℕ | x ∈ stage j} from List.mem_toFinset.mp mem)
      have birth : x ∈ stage b := Nat.sInf_mem (s := {j : ℕ | x ∈ stage j})
        ⟨t,List.mem_toFinset.mp mem⟩
      have pos := List.count_pos_iff.mpr birth
      have h : (stage b).count x + age t x ≤ (stage t).count x := slope hb birth
      have iff : x ∈ S t ↔ (stage t).count x = age t x + 1 := by
        simp only [S,mem_filter,mem,true_and]
      unfold D
      rw [if_congr iff rfl rfl]
      split <;> omega
    have lower := sum_le_sum (s := U t) count
    rw [sum_const,smul_eq_mul,sum_add_distrib,sum_boole,Nat.cast_id] at lower
    have sub := card_le_card (show ((U t).filter fun x => x ∈ S t) ⊆ S t from
      fun x hx => (mem_filter.mp hx).2)
    have upper : 2*(∑ x ∈ U t, D x) ≤ 3*(U t).card+C := hC t
    omega
  obtain ⟨k,hk⟩ := many (20*m+C)
  have sum := sum_le_sum (s := range (k*k)) fun t _ => local_bound t
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,card_range] at sum
  have lim : (∑ t ∈ range (k*k), (S t).card) ≤ m*(1+10*k^3) :=
    (lifetime_bound m hm miss _).trans (Nat.mul_le_mul_left _ (square_bound k))
  have sq : k*k ≤ 1+k^3 := by
    cases k with
    | zero => simp
    | succ k => nlinarith [Nat.zero_le (k^3)]
  change (20*m+C)*(1+k^3) < ∑ t ∈ range (k*k), (U t).card at hk
  nlinarith [Nat.mul_le_mul_right C sq]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a055176.main := by
  intro many few
  refine ⟨into,injects,?_⟩
  intro x hx
  obtain ⟨t,ht⟩ := covered many few x hx
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp (List.mem_eraseDups.mpr ht)
  exact ⟨i+1, Nat.succ_pos _, (read_at t i hi).trans eq⟩

end OMA.R_oeis_a055176_R2
