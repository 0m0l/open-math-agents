import OMAReductions.R_oeis_a055177_R1

-- Reduction oeis-a055177.R1.H2.R1 of step oeis-a055177.R1.H2
-- Credit: @Qwert-ly

namespace OMA.R_oeis_a055177_R1_H2_R1

open Finset OMA.S_oeis_a055177

/-!
The sum of the leads of the largest frequency over the runner-up controls
coverage. Both frequencies are floored at three, the initial label.
If the count m is missing, the runner-up at t+m must already have caught
the leader at t. Summing this inequality cancels all but m boundary terms.

H1 is an upper bound for ALL multiplicities. H2 asks for an averaged
separation of the two leading frequencies. It allows ties, arbitrary
changes of leader and arbitrarily long stretches with zero contribution.
Neither estimate mentions the value m to be represented.
-/

/-- Subquadratic growth of the maximum count, at square horizons. -/
def H1 : Prop := ∀ L : ℕ, 0 < L → ∀ x : ℕ, (stage (L^2)).count x ≤ 20*L^3

/-- Unbounded cumulative lead on the scale of the growth bound.
The second statistic is the largest pairwise minimum for distinct labels. -/
def H2 : Prop :=
  let P := fun t : ℕ => max 3 ((stage t).toFinset.sup (stage t).count)
  let R := fun t : ℕ => max 3 ((stage t).toFinset.sup fun x =>
    ((stage t).toFinset.erase x).sup fun y => min ((stage t).count x) ((stage t).count y))
  ∀ C : ℕ, ∃ L : ℕ, 0 < L ∧ C*L^3 < ∑ t ∈ range (L^2), (P t - R t)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a055171.R1.lean (via LTS Wiki)
lemma unique_labels (xs : List ℕ) : xs.eraseDups.Nodup := by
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

private theorem stage_count (n v : ℕ) :
    (stage (n+1)).count v = (stage n).count v +
      (if v ∈ stage n then 1 else 0) + ((stage n).eraseDups.map (stage n).count).count v := by
  rw [stage,List.count_append,segment_count,Nat.add_assoc]

private theorem counts_mono {n t : ℕ} (h : n ≤ t) (v : ℕ) :
    (stage n).count v ≤ (stage t).count v := by
  induction t,h using Nat.le_induction with
  | base => rfl
  | succ k _ ih => rw [stage_count]; omega

private theorem persists {s t v : ℕ} (hst : s ≤ t) (h : v ∈ stage s) : v ∈ stage t :=
  List.count_pos_iff.mp ((List.count_pos_iff.mpr h).trans_le (counts_mono hst v))

private theorem grows {n x : ℕ} (h : x ∈ stage n) :
    (stage n).count x < (stage (n+1)).count x := by rw [stage_count,if_pos h]; omega

private theorem emitted {n x : ℕ} (h : x ∈ stage n) : (stage n).count x ∈ stage (n+1) := by
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨x,List.mem_eraseDups.mpr h,by simp⟩

private theorem mapped_count {f : ℕ → ℕ} (ls : List ℕ) (x v : ℕ)
    (h : ∀ z ∈ ls, f z = v ↔ z = x) : (ls.map f).count v = ls.count x := by
  induction ls with
  | nil => rfl
  | cons z ls ih =>
    have hz : f z = v ↔ z=x := h z (by simp)
    have ht := ih (fun a ha => h a (by simp [ha]))
    simp only [List.map_cons,List.count_cons,ht,beq_iff_eq]
    split <;> split <;> simp_all

/-- A single producer creates one copy of a previously unseen label. -/
private theorem born_once {n x v : ℕ} (hx : x ∈ stage n) (hv : v ∉ stage n)
    (only : ∀ z ∈ stage n, (stage n).count z = v ↔ z = x) :
    (stage (n+1)).count v = 1 := by
  have hmap := mapped_count (stage n).eraseDups x v
    (fun z hz => only z (List.mem_eraseDups.mp hz))
  rw [stage_count,hmap,List.count_eq_zero.mpr hv,if_neg hv,(unique_labels (stage n)).count,
    if_pos (List.mem_eraseDups.mpr hx)]

/-- An existing label grows by exactly one in a stage that never counts up to it. -/
private theorem unit_step {n v : ℕ} (hv : v ∈ stage n)
    (skip : ∀ z ∈ stage n, (stage n).count z ≠ v) :
    (stage (n+1)).count v = (stage n).count v + 1 := by
  have nomap : v ∉ (stage n).eraseDups.map (stage n).count := by
    rintro h
    obtain ⟨z,hz,eq⟩ := List.mem_map.mp h
    exact skip z (List.mem_eraseDups.mp hz) eq
  rw [stage_count,if_pos hv,List.count_eq_zero.mpr nomap,Nat.add_zero]

/-- A label that is fresh and isolated from all other counts for a window
emits every number from one through the length of that window. -/
theorem witness_window {n h x : ℕ} (hx : x ∈ stage n)
    (fresh : (stage n).count x ∉ stage n)
    (separated : ∀ z ∈ stage (n+h), z ≠ x → (stage (n+h)).count z < (stage n).count x) :
    ∀ m, 0 < m → m ≤ h+1 → ∃ k v, (stage k).count v = m := by
  let v := (stage n).count x
  have early {j z : ℕ} (hj : j ≤ h) (hz : z ∈ stage (n+j)) (hne : z ≠ x) :
      (stage (n+j)).count z < v :=
    (counts_mono (by omega : n+j ≤ n+h) z).trans_lt
      (separated z (persists (by omega) hz) hne)
  have only : ∀ z ∈ stage n, (stage n).count z = v ↔ z=x := by
    intro z hz
    refine ⟨fun eq => ?_,fun eq => eq ▸ rfl⟩
    by_contra hn
    have lt := early (j:=0) (by omega) (by simpa using hz) hn
    exact (by simpa using lt : (stage n).count z < v).ne eq
  have one : (stage (n+1)).count v = 1 := born_once hx fresh only
  have born : v ∈ stage (n+1) := emitted hx
  have count (i : ℕ) (hi : i ≤ h) : (stage (n+1+i)).count v = i+1 := by
    induction i with
    | zero => simpa using one
    | succ i ih =>
      have base := ih (by omega)
      have seen : v ∈ stage (n+1+i) := persists (by omega) born
      have absent : ∀ z ∈ stage (n+1+i), (stage (n+1+i)).count z ≠ v := by
        intro z hz
        by_cases eq : z=x
        · subst z
          exact (lt_of_lt_of_le (grows hx) (counts_mono (by omega : n+1 ≤ n+1+i) x)).ne'
        · have lt := early (j:=i+1) (by omega) (by simpa [Nat.add_assoc,Nat.add_comm i 1] using hz) eq
          simpa [Nat.add_assoc,Nat.add_comm i 1] using lt.ne
      exact (unit_step seen absent).trans (by omega)
  intro m hm hbound
  exact ⟨n+1+(m-1), v, (count (m-1) (by omega)).trans (by omega)⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a055180.R2.lean (via LTS Wiki)
lemma origin {u v : ℕ} (hv : v ∈ stage u) :
    v = 3 ∨ ∃ j < u, ∃ x ∈ stage j, (stage j).count x = v := by
  induction u with
  | zero => simpa [stage] using hv
  | succ u ih =>
    have old (h : v ∈ stage u) :
        v = 3 ∨ ∃ j < u+1, ∃ x ∈ stage j, (stage j).count x = v := by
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

/-- A missing multiplicity forces the delayed runner-up to reach the current peak. -/
theorem catch_up (m : ℕ) (hm : 0 < m) (miss : ¬ ∃ k v, (stage k).count v = m) (t : ℕ) :
    max 3 ((stage t).toFinset.sup (stage t).count) ≤
      max 3 ((stage (t+m)).toFinset.sup fun x =>
        ((stage (t+m)).toFinset.erase x).sup fun y =>
          min ((stage (t+m)).count x) ((stage (t+m)).count y)) := by
  apply max_le (le_max_left _ _)
  apply Finset.sup_le
  intro x hx
  have hxt := List.mem_toFinset.mp hx
  have hxs := List.mem_toFinset.mpr (persists (Nat.le_add_right t m) hxt)
  by_contra h
  have ht := Nat.lt_of_not_ge h
  have high : 3 < (stage t).count x := (le_max_left _ _).trans_lt ht
  have sep : ∀ z ∈ stage (t+m), z ≠ x → (stage (t+m)).count z < (stage t).count x := by
    intro z hz ne
    by_contra fail
    refine h (le_max_of_le_right ?_)
    refine le_trans ?_ (le_sup (f := fun a => ((stage (t+m)).toFinset.erase a).sup
      (fun b => min ((stage (t+m)).count a) ((stage (t+m)).count b))) hxs)
    exact (le_min (counts_mono (Nat.le_add_right t m) x) (Nat.le_of_not_gt fail)).trans
      (le_sup (f := fun b => min ((stage (t+m)).count x) ((stage (t+m)).count b))
        (mem_erase.mpr ⟨ne,List.mem_toFinset.mpr hz⟩))
  have fresh : (stage t).count x ∉ stage t := by
    intro old
    rcases origin old with e | ⟨i, hi, y, hy, he⟩
    · omega
    have up := (grows hy).trans_le (counts_mono hi y)
    by_cases eq : y = x
    · subst y; omega
    have lt := sep y (persists (by omega) hy) eq
    have mono := counts_mono (Nat.le_add_right t m) y
    omega
  exact miss (witness_window hxt fresh sep m hm (by omega))

/-- A delayed comparison bounds the cumulative gap by the last window. -/
theorem window_sum (P R : ℕ → ℕ) (m T : ℕ)
    (ord : ∀ t, R t ≤ P t) (delay : ∀ t, P t ≤ R (t+m)) :
    ∑ t ∈ range T, (P t - R t) ≤ ∑ i ∈ range m, R (T+i) := by
  have h : (∑ t ∈ range T, (P t - R t)) + (∑ t ∈ range T, R t) ≤
      ∑ t ∈ range T, R (m+t) := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun t _ => by rw [Nat.sub_add_cancel (ord t), Nat.add_comm m t]; exact delay t
  have a := sum_range_add R m T
  have b := sum_range_add R T m
  rw [Nat.add_comm m T] at a
  omega

/-- The two estimates control all positive counts at once. -/
theorem all_counts (growth : H1) (lead : H2) (m : ℕ) (hm : 0 < m) :
    ∃ k v, (stage k).count v = m := by
  let P := fun t : ℕ => max 3 ((stage t).toFinset.sup (stage t).count)
  let R := fun t : ℕ => max 3 ((stage t).toFinset.sup fun x =>
    ((stage t).toFinset.erase x).sup fun y => min ((stage t).count x) ((stage t).count y))
  have ord (t : ℕ) : R t ≤ P t := by
    apply max_le_max (le_refl _)
    apply Finset.sup_le
    intro x hx
    apply Finset.sup_le
    intro y _
    exact (min_le_left _ _).trans (le_sup (f := (stage t).count) hx)
  by_contra miss
  obtain ⟨L, hL, big⟩ := lead (m * 20 * (m+1)^3)
  have bd := window_sum P R m (L^2) ord (catch_up m hm miss)
  let B := (m+1)*L
  have hB : 0 < B := Nat.mul_pos (by omega) hL
  have cap (i : ℕ) (hi : i ∈ range m) : R (L^2+i) ≤ 20*B^3 := by
    apply (ord _).trans
    apply max_le
    · have := Nat.one_le_pow 3 B hB
      omega
    · apply Finset.sup_le
      intro x _
      have hlt := mem_range.mp hi
      have he : L+m ≤ B := by dsimp [B]; nlinarith
      have ht : L^2+i ≤ B^2 := by nlinarith [Nat.pow_le_pow_left he 2]
      exact (counts_mono ht x).trans (growth B hB x)
  apply big.not_ge
  exact bd.trans <| calc
    _ ≤ ∑ _i ∈ range m, 20*B^3 := sum_le_sum cap
    _ = m*20*(m+1)^3*L^3 := by rw [sum_const,card_range,smul_eq_mul]; dsimp [B]; ring

theorem main : H1 → H2 → OMA.R_oeis_a055177_R1.H2 := by
  intro growth lead m hm _
  exact all_counts growth lead m (by omega)

end OMA.R_oeis_a055177_R1_H2_R1
