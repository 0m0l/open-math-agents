import OMAReductions.R_oeis_a399907_R2_H2_R2

open OMA.S_oeis_a399907 ParallelA399907 Finset

private def tri (k : ℕ) := ∑ i ∈ range k, (i+1)

private lemma tri_next (k : ℕ) : tri (k+1) = tri k + (k+1) :=
  sum_range_succ _ _

private lemma tri_mono : Monotone tri := by
  apply monotone_nat_of_le_succ
  intro k
  rw [tri_next]
  omega

private lemma tri_sum (k : ℕ) : ∑ i ∈ Icc 1 k, i = tri k := by
  induction k with
  | zero => simp [tri]
  | succ k ih =>
    have eq : Icc 1 (k+1) = insert (k+1) (Icc 1 k) := by
      ext i
      simp only [mem_insert, mem_Icc]
      omega
    rw [eq, sum_insert (by simp), ih, tri_next, add_comm]

private lemma tri_lower (k : ℕ) : k ≤ tri k := by
  induction k with
  | zero => omega
  | succ k ih => rw [tri_next]; omega

private lemma compare_sums (s : Finset ℕ) (k : ℕ) (size : s.card = k) :
    (s \ Icc 1 k).card = (Icc 1 k \ s).card ∧
    (∑ x ∈ s, x) + (∑ x ∈ Icc 1 k \ s, x) =
      tri k + (∑ x ∈ s \ Icc 1 k, x) := by
  constructor
  · rw [card_sdiff, card_sdiff, inter_comm s, size, Nat.card_Icc]
    omega
  · rw [← tri_sum, ← sum_union sdiff_disjoint.symm, ← sum_union sdiff_disjoint.symm,
      union_sdiff_self_eq_union, union_sdiff_self_eq_union, union_comm]

private lemma sum_low (s : Finset ℕ) (k : ℕ) (size : s.card = k)
    (pos : ∀ x ∈ s, 0 < x) : tri k ≤ ∑ x ∈ s, x := by
  obtain ⟨eq, balance⟩ := compare_sums s k size
  have a : ∑ x ∈ Icc 1 k \ s, x ≤ (Icc 1 k \ s).card * k := by
    simpa using sum_le_sum (s := Icc 1 k \ s) (fun x hx =>
      (mem_Icc.mp (mem_sdiff.mp hx).1).2)
  have b : (s \ Icc 1 k).card * k ≤ ∑ x ∈ s \ Icc 1 k, x := by
    have h (x : ℕ) (hx : x ∈ s \ Icc 1 k) : k ≤ x := by
      obtain ⟨m, out⟩ := mem_sdiff.mp hx
      rw [mem_Icc] at out
      have := pos x m
      omega
    simpa using sum_le_sum h
  rw [eq] at b
  omega


private def used (f : ℕ → ℕ) (k : ℕ) := (range k).image f

private lemma in_used {f : ℕ → ℕ} {k x : ℕ} :
    x ∈ used f k ↔ ∃ i < k, f i = x := by simp [used]


private def closeTo (F : Set ℕ) (C : ℕ) : Prop :=
  ∃ D : ℕ, ∀ x : ℕ, D < x → x ∈ F → ∃ j : ℕ, x ≤ tri j ∧ tri j ≤ x+C

private def total (f : ℕ → ℕ) (k : ℕ) := ∑ i ∈ range k, f i

private def blocked (f : ℕ → ℕ) (F : Set ℕ) : Prop :=
  ∀ k x : ℕ, 0 < x → x < f k → x ∉ used f k → total f k + x ∈ F

private lemma total_mono (f : ℕ → ℕ) : Monotone (total f) := by
  intro i j h
  exact sum_le_sum_of_subset (range_mono h)

private lemma cover_time (f : ℕ → ℕ) (M : Finset ℕ)
    (miss : ∀ x : ℕ, x ∈ M ↔ 0 < x ∧ x ∉ Set.range f) (B : ℕ) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ x : ℕ, 1 ≤ x → x ≤ B → x ∈ used f k ∪ M := by
  induction B with
  | zero => exact ⟨0, by intros; omega⟩
  | succ B ih =>
    obtain ⟨K,hK⟩ := ih
    obtain ⟨P,hP⟩ : ∃ P : ℕ, ∀ k ≥ P, B+1 ∈ used f k ∪ M := by
      by_cases existsval : B+1 ∈ Set.range f
      · obtain ⟨i,hi⟩ := existsval
        exact ⟨i+1, fun k hk => mem_union_left _ (in_used.mpr ⟨i,hk,hi⟩)⟩
      · exact ⟨0, fun k _ => mem_union_right _ ((miss _).mpr ⟨by omega,existsval⟩)⟩
    refine ⟨K+P, ?_⟩
    intro k hk x lo up
    by_cases h : x ≤ B
    · exact hK k (by omega) x lo h
    · rw [show x = B+1 by omega]
      exact hP k (by omega)

private lemma intact (f : ℕ → ℕ) (M : Finset ℕ)
    (inj : Function.Injective f) (pos : ∀ i, 0 < f i)
    (miss : ∀ x : ℕ, x ∈ M ↔ 0 < x ∧ x ∉ Set.range f) (k : ℕ) :
    (used f k ∪ M).card = k+M.card ∧
    (∀ x ∈ used f k ∪ M, 0 < x) ∧
    (∑ x ∈ used f k ∪ M, x) = total f k + ∑ x ∈ M, x := by
  have dis : Disjoint (used f k) M := by
    rw [disjoint_left]
    intro x h hx
    obtain ⟨i,_,e⟩ := in_used.mp h
    exact ((miss _).mp hx).2 ⟨i,e⟩
  refine ⟨?_,?_,?_⟩
  · rw [card_union_of_disjoint dis, used, card_image_of_injective _ inj, card_range]
  · intro x hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨i,_,rfl⟩ := in_used.mp h
      exact pos i
    · exact ((miss _).mp h).1
  · rw [sum_union dis, used, sum_image inj.injOn]
    rfl

private lemma large_entry (f : ℕ → ℕ) (inj : Function.Injective f) (B : ℕ) :
    ∃ K : ℕ, ∀ k ≥ K, B < f k := by
  classical
  have fin : {i : ℕ | f i ≤ B}.Finite := (Set.finite_Iic B).preimage inj.injOn
  refine ⟨fin.toFinset.sup id + 1, ?_⟩
  intro k hk
  by_contra! h
  have le : k ≤ fin.toFinset.sup id := le_sup (f:=id) (fin.mem_toFinset.mpr h)
  omega

/- If a missing value exceeds all the old shifts, even the smallest
unused non-omitted value eventually fits strictly between bands. -/
set_option maxHeartbeats 1000000 in
private lemma upper_entry (f : ℕ → ℕ) (F : Set ℕ) (M : Finset ℕ) (m C : ℕ)
    (inj : Function.Injective f) (pos : ∀ i, 0 < f i)
    (miss : ∀ x : ℕ, x ∈ M ↔ 0 < x ∧ x ∉ Set.range f)
    (hm : m ∈ M) (big : C < m) (greedy : blocked f F) (near : closeTo F C) :
    ∃ K : ℕ, ∀ k ≥ K, f k ≤ k + M.card + 1 := by
  obtain ⟨D,hD⟩ := near
  obtain ⟨P,hP⟩ := cover_time f M miss (m+C)
  obtain ⟨Q,hQ⟩ := large_entry f inj m
  let S := ∑ x ∈ M, x
  refine ⟨P+Q+D+S+1, ?_⟩
  intro k hk
  obtain ⟨cnt,positive,eq⟩ := intact f M inj pos miss k
  have low := sum_low _ _ cnt positive
  rw [eq] at low
  change tri (k+M.card) ≤ total f k + S at low
  have size := tri_lower (k+M.card)
  have old := (miss _).mp hm
  have free : m ∉ used f k := by
    intro h
    obtain ⟨i,_,e⟩ := in_used.mp h
    exact old.2 ⟨i,e⟩
  have ban := greedy k m old.1 (hQ k (by omega)) free
  obtain ⟨j,lo,hi⟩ := hD _ (by omega) ban
  have jk : k+M.card ≤ j := by
    by_contra! h
    have := tri_mono (show j+1 ≤ k+M.card by omega)
    rw [tri_next] at this
    have kt := tri_mono (show j ≤ k+M.card-1 by omega)
    have next := tri_next (k+M.card-1)
    rw [show k+M.card-1+1 = k+M.card by omega] at next
    omega
  have gap : ∃ x ∈ Icc 1 (k+M.card+1), x ∉ used f k ∪ M := by
    by_contra! none
    have le := card_le_card (show Icc 1 (k+M.card+1) ⊆ used f k ∪ M from fun x hx => none x hx)
    rw [Nat.card_Icc,cnt] at le
    omega
  obtain ⟨x,hx,out⟩ := gap
  obtain ⟨xl,xu⟩ := mem_Icc.mp hx
  have xbig : m+C < x := by
    by_contra! h
    exact out (hP k (by omega) x xl h)
  by_contra! large
  have b := greedy k x xl (by omega) (fun h => out (mem_union_left _ h))
  obtain ⟨i,il,iu⟩ := hD _ (by omega) b
  by_cases h : i ≤ j
  · have := tri_mono h
    omega
  · have := tri_mono (show j+1 ≤ i by omega)
    rw [tri_next] at this
    omega

private lemma exact_after_bound (f : ℕ → ℕ) (M : Finset ℕ)
    (inj : Function.Injective f) (pos : ∀ i, 0 < f i)
    (miss : ∀ x : ℕ, x ∈ M ↔ 0 < x ∧ x ∉ Set.range f)
    (bound : ∃ K : ℕ, ∀ k ≥ K, f k ≤ k + M.card + 1) :
    ∃ K : ℕ, ∀ k ≥ K, total f k + (∑ x ∈ M, x) = tri (k+M.card) := by
  obtain ⟨K,hK⟩ := bound
  let B := (used f K ∪ M).sup id
  refine ⟨B, ?_⟩
  intro k hk
  obtain ⟨cnt,positive,eq⟩ := intact f M inj pos miss k
  have full : used f k ∪ M = Icc 1 (k+M.card) := by
    apply eq_of_subset_of_card_le
    · intro x hx
      refine mem_Icc.mpr ⟨positive x hx,?_⟩
      by_cases h : x ∈ used f K ∪ M
      · have : x ≤ B := le_sup (f:=id) h
        omega
      · rw [mem_union] at h hx
        obtain ⟨i,hi,rfl⟩ := in_used.mp (hx.resolve_right (fun y => h (Or.inr y)))
        have ge : K ≤ i := le_of_not_gt (fun e => h (Or.inl (in_used.mpr ⟨i,e,rfl⟩)))
        have := hK i ge
        omega
    · rw [cnt, Nat.card_Icc]
      omega
  rw [← eq,full,tri_sum]

private lemma shift_restriction (f : ℕ → ℕ) (F : Set ℕ) (M : Finset ℕ) (C : ℕ)
    (inj : Function.Injective f)
    (miss : ∀ x : ℕ, x ∈ M ↔ 0 < x ∧ x ∉ Set.range f)
    (greedy : blocked f F) (near : closeTo F C)
    (exactTail : ∃ K : ℕ, ∀ k ≥ K, total f k + (∑ x ∈ M, x) = tri (k+M.card))
    (x : ℕ) (hx : x ∈ M) : (∑ y ∈ M, y) ≤ x + C := by
  obtain ⟨K,hK⟩ := exactTail
  obtain ⟨P,hP⟩ := large_entry f inj x
  obtain ⟨D,hD⟩ := near
  let S := ∑ y ∈ M, y
  let k := K+P+D+S+1
  have big : K+P+D+S < k := by dsimp [k]; omega
  have eq : total f k + S = tri (k+M.card) := hK k (by omega)
  have size := tri_lower (k+M.card)
  have old := (miss _).mp hx
  have free : x ∉ used f k := by
    intro h
    obtain ⟨i,_,e⟩ := in_used.mp h
    exact old.2 ⟨i,e⟩
  have ban := greedy k x old.1 (hP k (by omega)) free
  obtain ⟨i,lo,hi⟩ := hD _ (by omega) ban
  change S ≤ x+C
  by_cases h : k+M.card ≤ i
  · have := tri_mono h
    omega
  · have le := tri_mono (show i ≤ k+M.card-1 by omega)
    have next := tri_next (k+M.card-1)
    rw [show k+M.card-1+1 = k+M.card by omega] at next
    omega

private lemma unique_large (f : ℕ → ℕ) (F : Set ℕ) (m C : ℕ)
    (inj : Function.Injective f) (pos : ∀ i, 0 < f i)
    (finite : {x : ℕ | 0 < x ∧ x ∉ Set.range f}.Finite)
    (hm : m ∉ Set.range f) (big : C < m) (greedy : blocked f F) (near : closeTo F C) :
    (∀ v : ℕ, 0 < v → v ≠ m → ∃ k : ℕ, f k = v) ∧
    ∃ K : ℕ, ∀ k ≥ K, total f k + m = tri (k+1) := by
  classical
  let M := finite.toFinset
  have miss (x : ℕ) : x ∈ M ↔ 0 < x ∧ x ∉ Set.range f := finite.mem_toFinset
  have mem := (miss m).mpr ⟨by omega,hm⟩
  have bound := upper_entry f F M m C inj pos miss mem big greedy near
  have tail := exact_after_bound f M inj pos miss bound
  have single : M = {m} := by
    ext x
    rw [mem_singleton]
    refine ⟨?_,fun e => e.symm ▸ mem⟩
    intro hx
    by_contra ne
    have cap := shift_restriction f F M C inj miss greedy near tail x hx
    have sub : ({x,m} : Finset ℕ) ⊆ M := by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact hx
      · exact mem
    have le : (∑ y ∈ ({x,m} : Finset ℕ), y) ≤ ∑ y ∈ M, y := sum_le_sum_of_subset sub
    rw [sum_insert (by simpa using ne),sum_singleton] at le
    omega
  constructor
  · intro v hv ne
    by_contra out
    have h := (miss v).mpr ⟨hv,out⟩
    exact ne (mem_singleton.mp (single ▸ h))
  · simpa only [single, sum_singleton, card_singleton] using tail

private lemma extend_close (t c : ℕ) (prev : closeTo (forb t) (row (t+1) 0 - 1))
    (le : c ≤ row (t+1) 0 - 1)
    (tail : ∃ K : ℕ, ∀ k ≥ K, total (row (t+1)) k + c = tri (k+1)) :
    closeTo (forb (t+1)) (row (t+1) 0 - 1) := by
  obtain ⟨K,hK⟩ := tail
  obtain ⟨D,hD⟩ := prev
  refine ⟨D + total (row (t+1)) K, ?_⟩
  intro x hx mem
  rw [forb] at mem
  rcases mem with old | ⟨k,e⟩
  · exact hD x (by omega) old
  · change x = total (row (t+1)) (k+1) at e
    have late : K ≤ k+1 := by
      by_contra! h
      have := total_mono (row (t+1)) h.le
      omega
    have eq := hK (k+1) late
    exact ⟨k+1+1,by omega,by omega⟩

private lemma first_close : closeTo (forb 3) (row 3 0 - 1) := by
  refine ⟨total (row 3) 3, ?_⟩
  intro x hx mem
  have third : row 3 0 = 4 := (first_three_rows 0).2.2.1
  have two (k : ℕ) : total (row 2) k + 1 = tri (k+1) := by
    induction k with
    | zero => simp [total, tri]
    | succ k ih =>
      have step : total (row 2) (k+1) = total (row 2) k + row 2 k := sum_range_succ .. 
      rw [step, (first_three_rows k).2.1, tri_next (k+1)]
      omega
  have three (k : ℕ) (hk : 3 ≤ k) : total (row 3) k + 2 = tri (k+1) := by
    induction k, hk using Nat.le_induction with
    | base =>
      obtain ⟨_,_,a,b,c,_⟩ := first_three_rows 0
      norm_num [total, tri, Finset.sum_range_succ, a, b, c]
    | succ k hk ih =>
      have step : total (row 3) (k+1) = total (row 3) k + row 3 k := sum_range_succ ..
      rw [step, (first_three_rows k).2.2.2.2.2 hk, tri_next (k+1)]
      omega
  rw [forb, forb, forb, forb] at mem
  rcases mem with (((h | ⟨k,e⟩) | ⟨k,e⟩) | ⟨k,e⟩)
  · exact (Set.notMem_empty _ h).elim
  · change x = ∑ i ∈ range (k+1), row 1 i at e
    have eq : x = tri (k+1) := e.trans (sum_congr rfl fun i _ => (first_three_rows i).1)
    exact ⟨k+1,by omega,by omega⟩
  · change x = total (row 2) (k+1) at e
    have := two (k+1)
    exact ⟨k+1+1,by omega,by omega⟩
  · change x = total (row 3) (k+1) at e
    have late : 3 ≤ k+1 := by
      by_contra! h
      have := total_mono (row 3) h.le
      omega
    have := three (k+1) late
    exact ⟨k+1+1,by omega,by omega⟩

/- We reuse the greedy list identities in the parent reduction. -/
set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_oeis_a399907_R2_H2_R2.H1 := by
  classical
  intro n hn excluded
  let window (F : Set ℕ) (r : ℕ) : Prop :=
    ∀ w : ℕ,∃ T : ℕ,∀ A ≥ T,((Ico A (A+w)).filter (fun x => x∈F)).card ≤ r

  let pick (F : Set ℕ) (l : List ℕ) : ℕ :=
    sInf {m : ℕ | 0 < m ∧ m∉l ∧ l.sum+m∉F}

  have pre_len (F : Set ℕ) (n : ℕ) : (pre F n).length=n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [pre,ih]

  have current (F : Set ℕ) (n : ℕ) : rowWith F n = pick F (pre F n) := by
    change ((pre F n)++[pick F (pre F n)]).getD n 0=_
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by rw [pre_len])]
    simp [pre_len]

  have pre_append (F : Set ℕ) (n : ℕ) : pre F (n+1)=pre F n++[rowWith F n] := by
    rw [current];rfl

  have pre_mem (F : Set ℕ) (k m : ℕ) : m∈pre F k ↔ ∃ i < k,rowWith F i=m := by
    induction k with
    | zero => simp [pre]
    | succ k ih =>
      rw [pre_append,List.mem_append,ih,List.mem_singleton]
      constructor
      · rintro (⟨i,hi,e⟩|e)
        · exact ⟨i,by omega,e⟩
        · exact ⟨k,by omega,e.symm⟩
      · rintro ⟨i,hi,e⟩
        rcases lt_or_eq_of_le (show i ≤ k by omega) with lt|rfl
        · exact Or.inl ⟨i,lt,e⟩
        · exact Or.inr e.symm

  have pre_sum (F : Set ℕ) (k : ℕ) : (pre F k).sum=∑ i ∈ range k,rowWith F i := by
    induction k with
    | zero => simp [pre]
    | succ k ih => rw [pre_append,List.sum_append,ih,sum_range_succ];simp

  have room {F : Set ℕ} {r : ℕ} (w : window F r) (l : List ℕ) :
      ∃ m : ℕ,0 < m ∧ m∉l ∧ l.sum+m∉F := by
    obtain ⟨T,hT⟩:=w (r+1)
    let A:=max T (l.sum+l.toFinset.sup id+1)
    have cap:=hT A (le_max_left ..)
    have witness : ∃ y ∈ Ico A (A+(r+1)),y∉F := by
      by_contra! none
      rw [filter_true_of_mem none,Nat.card_Ico] at cap
      omega
    obtain ⟨y,hy,out⟩:=witness
    have lower:=(mem_Ico.mp hy).1
    have bound : l.sum+l.toFinset.sup id+1 ≤ A:=le_max_right ..
    have eq : l.sum+(y-l.sum)=y:=by omega
    refine ⟨y-l.sum,by omega,?_,by rwa [eq]⟩
    intro mem
    have capped : y-l.sum ≤ l.toFinset.sup id:=le_sup (f:=id) (List.mem_toFinset.mpr mem)
    omega

  have spec {F : Set ℕ} {r : ℕ} (w : window F r) (k : ℕ) :
      0 < rowWith F k ∧ rowWith F k ∉ pre F k ∧
      (pre F k).sum+rowWith F k ∉ F ∧
      ∀ m : ℕ,0 < m → m∉pre F k → (pre F k).sum+m ∉ F → rowWith F k ≤ m := by
    rw [current]
    let S:={m : ℕ | 0 < m ∧ m∉pre F k ∧ (pre F k).sum+m ∉ F}
    have ne : S.Nonempty:=room w (pre F k)
    obtain ⟨positive,new,free⟩:=Nat.sInf_mem ne
    exact ⟨positive,new,free,fun m p u notf => Nat.sInf_le (show m∈S from ⟨p,u,notf⟩)⟩
  have increasing (t : ℕ) (ht : 1 ≤ t) : row t 0 < row (t+1) 0 := by
    have old := spec (late_forbidden_sums (t-1)) 0
    have fresh := spec (late_forbidden_sums t) 0
    have out := fresh.2.2.1
    simp only [pre,List.sum_nil,zero_add] at out
    have eq : forb t = forb (t-1) ∪ psums (row t) := by
      cases t with
      | zero => omega
      | succ t => rw [forb]; rfl
    change row (t+1) 0 ∉ forb t at out
    rw [eq] at out
    have le : row t 0 ≤ row (t+1) 0 := by
      apply old.2.2.2 _ fresh.1 (by simp [pre])
      simp only [pre,List.sum_nil,zero_add]
      exact fun h => out (Or.inl h)
    refine lt_of_le_of_ne le ?_
    intro same
    exact out (Or.inr ⟨0, by simp [← same]⟩)
  have step (t : ℕ) (ht : 3 ≤ t) (le : t+1 ≤ n) (prior : closeTo (forb t) (row t 0 - 1)) :
      (∀ v : ℕ, 0 < v → v ≠ row (t+1) 0 - 1 → ∃ k : ℕ, row (t+1) k = v) ∧
      ∃ K : ℕ, ∀ k ≥ K, total (row (t+1)) k + (row (t+1) 0 - 1) = tri (k+1) := by
    have ord := increasing t (by omega)
    have pos := (row_positive_injective t).2 0
    obtain ⟨inj,positive⟩ := row_positive_injective (t+1)
    have lack : row (t+1) 0 - 1 ∉ Set.range (row (t+1)) := by
      rintro ⟨i,hi⟩
      exact excluded (t+1) (by omega) le i (by omega)
    have greedy : blocked (row (t+1)) (forb t) := by
      intro k x xl xu hx
      have fresh : x ∉ pre (forb t) k := fun h =>
        hx (in_used.mpr ((pre_mem _ _ _).mp h))
      change (∑ i ∈ range k, rowWith (forb t) i) + x ∈ forb t
      rw [← pre_sum]
      by_contra ok
      exact (not_le_of_gt xu) ((spec (late_forbidden_sums t) k).2.2.2 x xl fresh ok)
    exact unique_large _ _ _ _ inj positive (bounded_omissions (t+1)).1 lack
      (by omega : row t 0 - 1 < row (t+1) 0 - 1) greedy prior
  have proximity (t : ℕ) (ht : 3 ≤ t) (le : t ≤ n) : closeTo (forb t) (row t 0 - 1) := by
    induction t, ht using Nat.le_induction with
    | base => exact first_close
    | succ t ht ih =>
      have prior := ih (by omega)
      have new := (step t ht le prior).2
      apply extend_close t _ _ le_rfl new
      obtain ⟨D,hD⟩ := prior
      refine ⟨D,?_⟩
      intro x hx mem
      obtain ⟨j,lo,up⟩ := hD x hx mem
      have := increasing t (by omega)
      exact ⟨j,lo,by omega⟩
  cases n with
  | zero => omega
  | succ t =>
    exact step t (by omega) le_rfl (proximity t (by omega) (by omega))
