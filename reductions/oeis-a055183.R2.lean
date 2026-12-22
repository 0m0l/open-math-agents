import OMAStatements.S_oeis_a055183
import Mathlib

/-!
For any label x, integrate its positive lead over all other frequencies
(with a floor of five). If m is missing, the competition catches every
record within m steps. Summing these overlapping constraints charges
each increase of the competing maximum at most m times.

Source https://oeis.org/A055183 (statement by @jsnider3).
The frequency lemmas through shadow adapt @istamenkovic's seed-four proof
https://github.com/lefttosolve2/open-math-agents/blob/91579942f5eaac752cad4b42c53a8268cb63bc9d/reductions/oeis-a055180.R3.lean
-/
namespace OMA.R_oeis_a055183_R2
open OMA.S_oeis_a055183 Finset

def H1 : Prop :=
  let f (x t : ℕ) := (stage t).count x
  let r (x t : ℕ) := max 5 (((stage t).toFinset.erase x).sup fun y => f y t)
  ∀ x T m : ℕ, 0 < m → m ∉ stage (T+1) →
    (∑ t ∈ range T, (f x t - r x t)) ≤ m * max (f x T) (r x T)

def H2 : Prop :=
  let f (x t : ℕ) := (stage t).count x
  let r (x t : ℕ) := max 5 (((stage t).toFinset.erase x).sup fun y => f y t)
  ∀ C : ℕ, ∃ x T : ℕ,
    C * max (f x T) (r x T) < ∑ t ∈ range T, (f x t - r x t)


lemma support_mono {j k : ℕ} (h : j ≤ k) :
    (stage j).toFinset ⊆ (stage k).toFinset := by
  induction k, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ k _ ih =>
    intro x hx
    rw [List.mem_toFinset, stage]
    exact List.mem_append_left _ (List.mem_toFinset.mp (ih hx))

lemma count_rise {t x : ℕ} (hx : x ∈ stage t) :
    (stage t).count x < (stage (t+1)).count x := by
  rw [stage, List.count_append]
  exact Nat.lt_add_of_pos_right (List.count_pos_iff.mpr
    (List.mem_flatMap.mpr ⟨x, List.mem_eraseDups.mpr hx, by simp⟩))

lemma count_growth {a b x : ℕ} (ha : x ∈ stage a) (hab : a ≤ b) :
    (stage a).count x + (b-a) ≤ (stage b).count x := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    have hh := count_rise (List.mem_toFinset.mp (support_mono hb (List.mem_toFinset.mpr ha)))
    omega

lemma count_mono {a b : ℕ} (hab : a ≤ b) (x : ℕ) :
    (stage a).count x ≤ (stage b).count x := by
  by_cases h : x ∈ stage a
  · exact le_trans (Nat.le_add_right _ _) (count_growth h hab)
  · simp [List.count_eq_zero.mpr h]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/oeis-a055180.R1.lean#L53-L60 (via LTS Wiki)
lemma count_occurs (k v m : ℕ) (hm : 0 < m) (he : (stage k).count v = m) :
    m ∈ stage (k + 1) := by
  have hv : v ∈ (stage k).eraseDups := by
    rw [List.mem_eraseDups]
    exact List.count_pos_iff.mp (he.symm ▸ hm)
  rw [stage]
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨v, hv, by simp [he]⟩

/-- A label other than the seed was previously printed as a frequency. -/
lemma origin {u v : ℕ} (hv : v ∈ stage u) :
    v = 5 ∨ ∃ j < u, ∃ x ∈ stage j, (stage j).count x = v := by
  induction u with
  | zero => simpa [stage] using hv
  | succ u ih =>
    have old (h : v ∈ stage u) :
        v = 5 ∨ ∃ j < u+1, ∃ x ∈ stage j, (stage j).count x = v := by
      rcases ih h with h4 | ⟨j, hj, h⟩
      · exact Or.inl h4
      · exact Or.inr ⟨j, by omega, h⟩
    rw [stage, List.mem_append] at hv
    rcases hv with h | h
    · exact old h
    · obtain ⟨x, hx, e⟩ := List.mem_flatMap.mp h
      rw [List.mem_eraseDups] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at e
      rcases e with rfl | e
      · exact old hx
      · exact Or.inr ⟨u, by omega, x, hx, e.symm⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/oeis-a055171.R1.lean#L11-L27 (via LTS Wiki)
private lemma unique_labels (xs : List ℕ) : xs.eraseDups.Nodup := by
  have aux (l acc : List ℕ) (ha : acc.Nodup) :
      (List.eraseDupsBy.loop (· == ·) l acc).Nodup := by
    induction l generalizing acc with
    | nil => simpa [List.eraseDupsBy.loop] using ha
    | cons x l ih =>
      simp only [List.eraseDupsBy.loop]
      split
      · exact ih _ ha
      · rename_i hn
        apply ih
        apply List.nodup_cons.mpr
        refine ⟨?_,ha⟩
        intro hx
        have h : acc.any (x == ·) = true := List.any_eq_true.mpr ⟨x,hx,by simp⟩
        simp_all
  exact aux xs [] (by simp)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/oeis-a055171.R1.lean#L29-L42 (via LTS Wiki)
private theorem segment_count (xs : List ℕ) (v : ℕ) :
    (nextSegment xs).count v =
      (if v ∈ xs then 1 else 0) + (xs.eraseDups.map xs.count).count v := by
  have aux (ls : List ℕ) :
      (ls.flatMap (fun x => [x,xs.count x])).count v =
        ls.count v + (ls.map xs.count).count v := by
    induction ls with
    | nil => simp
    | cons x ls ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons,
        List.count_cons, ih]
      omega
  rw [nextSegment, aux, (unique_labels xs).count]
  simp only [List.mem_eraseDups]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/oeis-a055171.R1.lean#L44-L47 (via LTS Wiki)
private theorem stage_count (n v : ℕ) :
    (stage (n+1)).count v = (stage n).count v +
      (if v ∈ stage n then 1 else 0) + ((stage n).eraseDups.map (stage n).count).count v := by
  rw [stage,List.count_append,segment_count,Nat.add_assoc]

lemma report_count (xs : List ℕ) (x : ℕ) :
    (xs.eraseDups.map xs.count).count x =
      (xs.toFinset.filter fun y => xs.count y = x).card := by
  let p (y : ℕ) := decide (xs.count y = x)
  have counts (l : List ℕ) : (l.map xs.count).count x = (l.filter p).length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      rw [List.map_cons,List.count_cons, List.filter_cons, ih]
      by_cases h : xs.count y = x <;> simp [p,h]
  have words : xs.eraseDups.toFinset = xs.toFinset := by
    ext y
    simp only [List.mem_toFinset, List.mem_eraseDups]
  rw [counts, ← List.toFinset_card_of_nodup ((unique_labels xs).filter p),
    List.toFinset_filter, words]
  simp only [p,decide_eq_true_eq]

/-- Every positive number printed before a stage is below the current record,
apart from the initial 5. -/
lemma fresh_peak {v t : ℕ} (high : 5 < v)
    (top : ∀ z ∈ stage t, (stage t).count z ≤ v) : v ∉ stage t := by
  intro hv
  rcases origin hv with eq | ⟨j,hj,z,hz,hrep⟩
  · omega
  have up := count_growth hz hj.le
  have bd := top z (List.mem_toFinset.mp (support_mono hj.le (List.mem_toFinset.mpr hz)))
  omega

/-- A single label reports a specified value at most once. -/
lemma one_report (z v T : ℕ) :
    (∑ j ∈ range T, if z ∈ stage j ∧ (stage j).count z = v then 1 else 0 : ℕ) ≤ 1 := by
  rw [← card_filter]
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨hzi, ei⟩ := (mem_filter.mp hi).2
  obtain ⟨hzj, ej⟩ := (mem_filter.mp hj).2
  rcases le_total i j with hij | hji
  · have := count_growth hzi hij
    omega
  · have := count_growth hzj hji
    omega

/-- Before a new record's birth there were no copies, and between its birth
and stage t+d there are exactly d-1 copies from first entries of pairs. -/
lemma record_count {v t : ℕ} (fresh : v ∉ stage t) (born : v ∈ stage (t+1))
    (d : ℕ) (hd : 0 < d) :
    (stage (t+d)).count v = d-1 +
      ∑ j ∈ range (t+d), ((stage j).toFinset.filter fun z => (stage j).count z = v).card := by
  let reports (j : ℕ) := ((stage j).toFinset.filter fun z => (stage j).count z = v).card
  have before (j : ℕ) (hj : j ≤ t) : (stage j).count v = ∑ k ∈ range j, reports k := by
    induction j with
    | zero =>
      have hv : v ∉ stage 0 := fun h => fresh (List.mem_toFinset.mp
        (support_mono (Nat.zero_le _) (List.mem_toFinset.mpr h)))
      simp [List.count_eq_zero.mpr hv]
    | succ j ih =>
      have hv : v ∉ stage j := fun h => fresh (List.mem_toFinset.mp
        (support_mono (by omega : j ≤ t) (List.mem_toFinset.mpr h)))
      rw [stage_count, report_count, if_neg hv, ih (by omega), add_zero, sum_range_succ]
  change (stage (t+d)).count v = d-1 + ∑ j ∈ range (t+d), reports j
  induction d, hd using Nat.le_induction with
  | base =>
    rw [stage_count, report_count, if_neg fresh, add_zero, before t le_rfl,
      sum_range_succ, Nat.sub_self, zero_add]
  | succ d hd ih =>
    have active := List.mem_toFinset.mp (support_mono (by omega : t+1 ≤ t+d)
      (List.mem_toFinset.mpr born))
    rw [← Nat.add_assoc, stage_count, report_count, if_pos active, ih, sum_range_succ]
    dsimp [reports]
    omega

lemma few_sources {x y T v : ℕ}
    (others : ∀ z ∈ stage T, z ≠ x → z ≠ y → (stage T).count z < v) :
    (∑ j ∈ range T, ((stage j).toFinset.filter fun z => (stage j).count z = v).card) ≤ 2 := by
  let f (z j : ℕ) := if z ∈ stage j ∧ (stage j).count z = v then 1 else 0
  have per (j : ℕ) (hj : j ∈ range T) : ((stage j).toFinset.filter fun z => (stage j).count z = v).card ≤ f x j + f y j := by
    let P (z : ℕ) := z ∈ stage j ∧ (stage j).count z = v
    have sub : ((stage j).toFinset.filter fun z => (stage j).count z = v) ⊆
        ({x} : Finset ℕ).filter P ∪ ({y} : Finset ℕ).filter P := by
      intro z hz
      obtain ⟨hzj, he⟩ := mem_filter.mp hz
      have hp : P z := ⟨List.mem_toFinset.mp hzj, he⟩
      by_cases hzx : z = x
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_singleton.mpr hzx, hp⟩)
      by_cases hzy : z = y
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_singleton.mpr hzy, hp⟩)
      have l := (mem_range.mp hj).le
      have := others z (List.mem_toFinset.mp (support_mono l hzj)) hzx hzy
      exact False.elim (this.not_ge (he.symm.trans_le (count_mono l z)))
    refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
    simp only [card_filter, sum_singleton, P, f, le_refl]
  have h := sum_le_sum per
  rw [sum_add_distrib] at h
  have lo : (∑ j ∈ range T, f x j) ≤ 1 := one_report x v T
  have hi : (∑ j ∈ range T, f y j) ≤ 1 := one_report y v T
  omega

/-- If no third label reaches the current record within d rounds, omission
of d+1 requires the runner-up to reproduce the record exactly d rounds later. -/
lemma shadow {d t x y : ℕ} (hd : 0 < d) (miss : d+1 ∉ stage (t+1+(d+1)))
    (high : 5 < (stage t).count x)
    (top : ∀ z ∈ stage t, (stage t).count z ≤ (stage t).count x)
    (others : ∀ z ∈ stage (t+d), z ≠ x → z ≠ y →
      (stage (t+d)).count z < (stage t).count x) :
    (stage (t+d)).count y = (stage t).count x := by
  let v := (stage t).count x
  have fresh := fresh_peak high top
  have born := count_occurs t x v (by dsimp [v]; omega) rfl
  have lo := count_growth born (by omega : t+1 ≤ t+d)
  have init := List.count_pos_iff.mpr born
  have cap := few_sources others
  have budget := record_count (v := v) fresh born d hd
  have avoid {n : ℕ} (hn : n ≤ t+d+1) : (stage n).count v ≠ d+1 := by
    intro eq
    exact miss (List.mem_toFinset.mp (support_mono (by omega : n+1 ≤ t+1+(d+1))
      (List.mem_toFinset.mpr (count_occurs n v (d+1) (by omega) eq))))
  have now := avoid (by omega : t+d ≤ t+d+1)
  have later := avoid (by omega : t+d+1 ≤ t+d+1)
  have present := List.mem_toFinset.mp (support_mono (by omega : t+1 ≤ t+d)
    (List.mem_toFinset.mpr born))
  have pos : 0 < ((stage (t+d)).toFinset.filter fun z => (stage (t+d)).count z = v).card := by
    rw [stage_count, report_count, if_pos present] at later
    change (∑ j ∈ range (t+d), ((stage j).toFinset.filter fun z => (stage j).count z = v).card) ≤ 2 at cap
    omega
  obtain ⟨z,hz⟩ := card_pos.mp pos
  obtain ⟨hz,he⟩ := mem_filter.mp hz
  have hx := List.count_pos_iff.mp (by omega : 0 < (stage t).count x)
  have grow := count_growth hx (Nat.le_add_right t d)
  have neq : z ≠ x := by
    intro eq
    rw [eq] at he
    dsimp [v] at he
    omega
  by_cases e : z = y
  · exact e ▸ he
  · exact False.elim ((others z (List.mem_toFinset.mp hz) neq e).ne he)

lemma area (f g : ℕ → ℕ) (T m : ℕ) (hg : Monotone g)
    (h : ∀ t < T, f t ≤ g (t+m)) :
    (∑ t ∈ range T, (f t - g t)) ≤ m * g (T+m) := by
  have a : (∑ t ∈ range T, (f t - g t)) + (∑ t ∈ range T, g t) ≤
      ∑ t ∈ range T, g (m+t) := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro t ht
    have := h t (mem_range.mp ht)
    have h' := hg (Nat.le_add_right t m)
    rw [Nat.add_comm m t]
    omega
  have b : (∑ t ∈ range m, g (T+t)) ≤ m * g (T+m) := by
    simpa using (sum_le_card_nsmul (range m) (fun t => g (T+t)) (g (T+m))
      (fun t ht => hg (Nat.add_le_add_left (mem_range.mp ht).le T)))
  have e := sum_range_add g m T
  rw [Nat.add_comm m T, sum_range_add] at e
  omega

theorem gap_bound : H1 := by
  intro x T m hm miss
  let f (t : ℕ) := (stage t).count x
  let r (t : ℕ) := max 5 (((stage t).toFinset.erase x).sup fun y => (stage t).count y)
  let B := max (f T) (r T)
  let g (t : ℕ) := if t ≤ T then r t else B
  have other {t z : ℕ} (hz : z ∈ stage t) (hne : z ≠ x) :
      (stage t).count z ≤ r t :=
    le_trans (le_sup (f := fun y => (stage t).count y)
      (mem_erase.mpr ⟨hne, List.mem_toFinset.mpr hz⟩)) (le_max_right _ _)
  have hr : Monotone r := by
    intro i j hij
    apply max_le (le_max_left _ _)
    apply Finset.sup_le
    intro z hz
    obtain ⟨ne, mem⟩ := mem_erase.mp hz
    exact (count_mono hij z).trans (other (List.mem_toFinset.mp (support_mono hij mem)) ne)
  have hg : Monotone g := by
    intro i j hij
    dsimp [g]
    split_ifs with hi hj hj
    · exact hr hij
    · exact (hr hi).trans (le_max_right _ _)
    · omega
    · exact le_rfl
  have catchup (t : ℕ) (ht : t < T) : f t ≤ g (t+m) := by
    dsimp [g]
    split
    next h =>
      by_contra! hbad
      have high : 5 < (stage t).count x := lt_of_le_of_lt (le_max_left _ _) hbad
      have hx := List.count_pos_iff.mp (by omega : 0 < (stage t).count x)
      have late : m ∉ stage (t+m+1) := fun he =>
        miss (List.mem_toFinset.mp (support_mono (by omega : t+m+1 ≤ T+1)
          (List.mem_toFinset.mpr he)))
      cases m with
      | zero => omega
      | succ d =>
        by_cases hd : d = 0
        · subst d
          have first : 1 ∈ stage 1 := by decide
          exact late (List.mem_toFinset.mp (support_mono (by omega : 1 ≤ t+1+1)
            (List.mem_toFinset.mpr first)))
        have top : ∀ z ∈ stage t, (stage t).count z ≤ (stage t).count x := by
          intro z hz
          by_cases e : z = x
          · exact e.symm ▸ le_rfl
          exact ((other hz e).trans (hr (Nat.le_add_right t (d+1)))).trans hbad.le
        have eq := shadow (t := t) (x := x) (y := x) (d := d) (by omega)
          (by rw [show t+1+(d+1) = t+(d+1)+1 by omega]; exact late) high top
          (fun z hz ne _ => lt_of_le_of_lt ((other hz ne).trans (hr (by omega))) hbad)
        have := count_growth hx (Nat.le_add_right t d)
        omega
    next => exact (count_mono ht.le x).trans (le_max_left _ _)
  have a := area f g T m hg catchup
  have last : g (T+m) = B := if_neg (by omega)
  rw [last] at a
  refine le_trans (le_of_eq (sum_congr rfl ?_)) a
  intro t ht
  simp only [g, if_pos (mem_range.mp ht).le]
  rfl

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a055183.main := by
  intro bound growth m hm
  obtain ⟨x,T,h⟩ := growth m
  refine ⟨T+1, ?_⟩
  by_contra miss
  exact h.not_ge (bound x T m hm miss)

end OMA.R_oeis_a055183_R2
