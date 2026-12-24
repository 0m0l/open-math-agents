import OMAReductions.R_oeis_a399907_R2_H2_R2_H2_R1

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

private def used (f : ℕ → ℕ) (k : ℕ) := (range k).image f

private lemma in_used {f : ℕ → ℕ} {k x : ℕ} :
    x ∈ used f k ↔ ∃ i < k, f i = x := by simp [used]


private def total (f : ℕ → ℕ) (k : ℕ) := ∑ i ∈ range k, f i

private def blocked (f : ℕ → ℕ) (F : Set ℕ) : Prop :=
  ∀ k x : ℕ, 0 < x → x < f k → x ∉ used f k → total f k + x ∈ F

private lemma total_mono (f : ℕ → ℕ) : Monotone (total f) := by
  intro i j h
  exact sum_le_sum_of_subset (range_mono h)

private lemma first_close : ∀ x : ℕ, total (row 3) 3 < x → x ∈ forb 3 → ∃ j : ℕ, x ≤ tri j ∧ tri j ≤ x+(row 3 0 - 1) := by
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


private lemma triangles_forbidden (t k : ℕ) (ht : 1 ≤ t) (hk : 0 < k) :
    tri k ∈ forb t := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [forb]
    by_cases h : 1 ≤ t
    · exact Or.inl (ih h)
    · have eq : t = 0 := by omega
      subst t
      right
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      refine ⟨j, ?_⟩
      change tri (j+1) = ∑ i ∈ range (j+1), row 1 i
      exact sum_congr rfl fun i _ => (first_three_rows i).1.symm


private def band (n : ℕ) : Prop :=
  ∀ x : ℕ, tri (row n 0) < x → x ∈ forb n →
    ∃ j : ℕ, x ≤ tri j ∧ tri j ≤ x + (row n 0 - 1)

private lemma base_band : band 3 := by
  intro x hx mem
  obtain ⟨_,_,a,b,c,_⟩ := first_three_rows 0
  have eq : total (row 3) 3 = 8 := by
    norm_num [total, Finset.sum_range_succ, a,b,c]
  have e : tri (row 3 0) = 10 := by norm_num [tri, Finset.sum_range_succ,a]
  exact first_close x (by omega) mem

private lemma safe {t b j x : ℕ} (ht : band t) (inc : row t 0 < b)
    (hj : b ≤ j) (eq : x + (b-1) = tri j) : x ∉ forb t := by
  have positive := (row_positive_injective t).2 0
  have before := tri_next (j-1)
  rw [show j-1+1 = j by omega] at before
  have lt : tri (j-1) < x := by omega
  have gt := (tri_mono (show row t 0 ≤ j-1 by omega)).trans_lt lt
  intro mem
  obtain ⟨i,lo,up⟩ := ht x gt mem
  by_cases h : j ≤ i
  · have := tri_mono h
    omega
  · have := tri_mono (show i ≤ j-1 by omega)
    omega

private lemma complete_set (A : Finset ℕ) (b : ℕ) (small : A ⊆ Icc 1 b)
    (sz : A.card+1 = b) :
    ∃ x ∈ Icc 1 b, x ∉ A ∧ insert x A = Icc 1 b := by
  obtain ⟨x,hx,out⟩ : ∃ x ∈ Icc 1 b, x ∉ A := by
    by_contra! h
    have := card_le_card (show Icc 1 b ⊆ A from fun y hy => h y hy)
    rw [Nat.card_Icc] at this
    omega
  refine ⟨x,hx,out,eq_of_subset_of_card_le (insert_subset hx small) ?_⟩
  rw [card_insert_of_notMem out, Nat.card_Icc]
  omega

/- One small value remains. Adding it gives exactly the safe sum at
triangular index b. Greediness cannot go beyond that value. -/
set_option maxHeartbeats 900000 in
private lemma finish_set (t b : ℕ) (f : ℕ → ℕ) (big : 4 ≤ b) (init : f 0 = b)
    (inj : Function.Injective f) (pos : ∀ i, 0 < f i)
    (greedy : blocked f (forb t)) (ht : band t) (inc : row t 0 < b)
    (cap : ∀ k : ℕ, 0 < k → k+2 < b → f k + 1 < b) :
    (∀ v : ℕ, v ∈ used f (b-1) ↔ 0 < v ∧ v ≤ b ∧ v ≠ b-1) ∧
    total f (b-1) + (b-1) = tri b := by
  let A := used f (b-2)
  have size (k : ℕ) : (used f k).card = k := by
    rw [used,card_image_of_injective _ inj, card_range]
  have data (x : ℕ) (hx : x ∈ A) : 0 < x ∧ x ≤ b ∧ x ≠ b-1 := by
    obtain ⟨i,hi,rfl⟩ := in_used.mp hx
    have := pos i
    by_cases h : i = 0
    · subst i; omega
    · have h' := cap i (by omega) (by omega)
      omega
  have out : b-1 ∉ A := fun h => (data _ h).2.2 rfl
  have sub : A ⊆ Icc 1 b := fun y hy =>
    mem_Icc.mpr ⟨(data y hy).1,(data y hy).2.1⟩
  have sz : (insert (b-1) A).card+1 = b := by
    rw [card_insert_of_notMem out]
    change (used f (b-2)).card+1+1 = b
    rw [size]
    omega
  obtain ⟨x,hx,free,full⟩ := complete_set _ b
    (insert_subset (mem_Icc.mpr ⟨by omega,by omega⟩) sub) sz
  have lt : x < b-1 := by
    obtain ⟨xl,xu⟩ := mem_Icc.mp hx
    have eb : b ∈ A := in_used.mpr ⟨0,by omega,init⟩
    have a : x ≠ b := fun e => free (mem_insert_of_mem (e.symm ▸ eb))
    have c : x ≠ b-1 := fun e => free (mem_insert.mpr (Or.inl e))
    omega
  have eq : total f (b-2) + x + (b-1) = tri b := by
    have sum := tri_sum b
    rw [← full,sum_insert free,sum_insert out] at sum
    have e : (∑ i ∈ A, i) = total f (b-2) := by
      rw [show A = (range (b-2)).image f by rfl, sum_image inj.injOn]; rfl
    omega
  have le : f (b-2) ≤ x := by
    by_contra! h
    exact safe ht inc le_rfl eq (greedy _ _ (mem_Icc.mp hx).1 h
      (fun he => free (mem_insert_of_mem he)))
  have picked : f (b-2) = x := by
    have h : f (b-2) ∈ insert x (insert (b-1) A) := by
      rw [full]
      exact mem_Icc.mpr ⟨pos _,by omega⟩
    simp only [mem_insert] at h
    rcases h with e|e|h
    · exact e
    · omega
    · obtain ⟨i,hi,e⟩ := in_used.mp h
      have := inj e
      omega
  have next : used f (b-1) = insert x A := by
    rw [show b-1 = b-2+1 by omega, used,range_add_one,image_insert,picked]
    rfl
  constructor
  · intro v
    rw [next]
    constructor
    · intro h
      rcases mem_insert.mp h with e|h
      · subst v
        have := mem_Icc.mp hx
        omega
      · exact data _ h
    · rintro ⟨p,q,d⟩
      have h := mem_Icc.mpr (show 1 ≤ v ∧ v ≤ b from ⟨p,q⟩)
      rw [← full,mem_insert,mem_insert] at h
      exact mem_insert.mpr (h.imp_right fun h' => h'.resolve_left d)
  · have step : total f (b-1) = total f (b-2) + f (b-2) := by
      rw [show b-1 = b-2+1 by omega]
      exact sum_range_succ f (b-2)
    rw [step,picked]
    exact eq
/- We reuse the greedy list identities in the parent reduction. -/
set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_oeis_a399907_R2_H2_R2_H2_R1.H1 := by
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

  have firstBig (t : ℕ) (ht : 3 ≤ t) : 4 ≤ row t 0 := by
    induction t, ht using Nat.le_induction with
    | base => exact (first_three_rows 0).2.2.1.ge
    | succ t ht ih => exact ih.trans (increasing t (by omega)).le
  have step (t : ℕ) (ht : 3 ≤ t) (le : t+1 ≤ n) (prior : band t) :
      band (t+1) ∧ (∀ k : ℕ, row (t+1) k + 1 ≠ row (t+1) 0) ∧
        ∀ k : ℕ, row (t+1) 0 ≤ k+1 → row (t+1) k = k+2 := by
    let b := row (t+1) 0
    have big : 4 ≤ b := firstBig _ (by omega)
    have inc : row t 0 < b := increasing t (by omega)
    obtain ⟨inj,positive⟩ := row_positive_injective (t+1)
    have greedy : blocked (row (t+1)) (forb t) := by
      intro k x xl xu hx
      have fresh : x ∉ pre (forb t) k := fun h =>
        hx (in_used.mpr ((pre_mem _ _ _).mp h))
      change (∑ i ∈ range k, rowWith (forb t) i) + x ∈ forb t
      rw [← pre_sum]
      by_contra ok
      exact (not_le_of_gt xu) ((spec (late_forbidden_sums t) k).2.2.2 x xl fresh ok)
    obtain ⟨full,eq⟩ := finish_set t b _ big rfl inj positive greedy prior inc
      (excluded (t+1) (by omega) le)
    have tail : ∀ k ≥ b-1, row (t+1) k = k+2 := by
      apply tail_certificate (t+1) (b-1) (b-1) (by omega)
      · intro j hj
        exact triangles_forbidden t (j+1) (by omega) (by omega)
      · intro j hj x h
        exact safe prior inc (by omega : b ≤ j+2) h
      · intro v
        change v ∈ pre (forb t) (b-1) ↔ _
        rw [pre_mem, show b-1+1 = b by omega]
        exact in_used.symm.trans (full v)
      · change (pre (forb t) (b-1)).sum + (b-1) = tri (b-1+1)
        rw [pre_sum,show b-1+1 = b by omega]
        exact eq
    have sums (k : ℕ) (hk : b-1 ≤ k) :
        total (row (t+1)) k + (b-1) = tri (k+1) := by
      induction k, hk using Nat.le_induction with
      | base => rwa [show b-1+1 = b by omega]
      | succ k hk ih =>
        have next : total (row (t+1)) (k+1) = total (row (t+1)) k + row (t+1) k :=
          sum_range_succ .. 
        rw [next,tail k hk,tri_next (k+1)]
        omega
    refine ⟨?_,?_,fun k hk => tail k (by change b ≤ k+1 at hk; omega)⟩
    · intro x hx mem
      change tri b < x at hx
      rw [forb] at mem
      rcases mem with old | ⟨i,e⟩
      · obtain ⟨j,lo,up⟩ := prior x ((tri_mono inc.le).trans_lt hx) old
        exact ⟨j,lo,up.trans (Nat.add_le_add_left (Nat.sub_le_sub_right inc.le 1) _)⟩
      · change x = total (row (t+1)) (i+1) at e
        have late : b-1 ≤ i+1 := by
          by_contra! h
          have := total_mono (row (t+1)) h.le
          omega
        have sum := sums _ late
        refine ⟨i+1+1,by omega,?_⟩
        change _ ≤ x+(b-1)
        omega
    · intro k
      change row (t+1) k + 1 ≠ b
      by_cases h : b-1 ≤ k
      · rw [tail k h]
        omega
      · have := ((full _).mp (in_used.mpr ⟨k,by omega,rfl⟩)).2.2
        omega
  have earlier (t : ℕ) (ht : 3 ≤ t) (le : t ≤ n) : band t := by
    induction t, ht using Nat.le_induction with
    | base => exact base_band
    | succ t ht ih => exact (step t ht le (ih (by omega))).1
  cases n with
  | zero => omega
  | succ t => exact (step t (by omega) le_rfl (earlier t (by omega) (by omega))).2
