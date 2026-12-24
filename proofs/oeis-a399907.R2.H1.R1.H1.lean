import OMAReductions.R_oeis_a399907_R2_H1_R1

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

private lemma sum_high (s : Finset ℕ) (k C : ℕ) (size : s.card = k)
    (cap : ∀ x ∈ s, x ≤ k+C) (cover : ∀ x : ℕ, 1 ≤ x → x+C ≤ k → x ∈ s) :
    ∑ x ∈ s, x ≤ tri k + 2*C*C := by
  obtain ⟨eq, balance⟩ := compare_sums s k size
  have incl : Icc 1 k \ s ⊆ Icc (k-C+1) k := by
    intro x hx
    obtain ⟨m,out⟩ := mem_sdiff.mp hx
    obtain ⟨lo,hi⟩ := mem_Icc.mp m
    have := mt (cover x lo) out
    rw [mem_Icc]
    omega
  have count := card_le_card incl
  rw [Nat.card_Icc] at count
  have small : (Icc 1 k \ s).card ≤ C := by omega
  have a : (Icc 1 k \ s).card * (k-C) ≤ ∑ x ∈ Icc 1 k \ s, x := by
    have h (x : ℕ) (hx : x ∈ Icc 1 k \ s) : k-C ≤ x :=
      Nat.le_of_succ_le (mem_Icc.mp (incl hx)).1
    simpa using sum_le_sum h
  have b : ∑ x ∈ s \ Icc 1 k, x ≤ (s \ Icc 1 k).card * (k+C) := by
    simpa using sum_le_sum (s := s \ Icc 1 k) (fun x hx => cap x (mem_sdiff.mp hx).1)
  rw [eq] at b
  have h := Nat.mul_le_mul_left (Icc 1 k \ s).card (show k+C ≤ k-C+2*C by omega)
  rw [Nat.mul_add _ (k-C)] at h
  have t := Nat.mul_le_mul_right (2*C) small
  rw [Nat.mul_comm C (2*C)] at t
  omega

/-- A jump over the next record value leaves a blocked interval. The
triangular gaps force nearly every candidate in the interval to be used. -/
private lemma no_jump (s : Finset ℕ) (k N C : ℕ)
    (size : s.card = k) (large : 2*C*C + 3*C + 2 < k)
    (low : tri k < ∑ x ∈ s, x) (cap : ∀ x ∈ s, x ≤ N)
    (small : ∀ x : ℕ, 1 ≤ x → x ≤ 2*C+1 → x ∈ s)
    (skip : ∀ x : ℕ, 1 ≤ x → x ≤ N+1 → x ∉ s →
      ∃ j : ℕ, (∑ y ∈ s, y) + x ≤ tri j ∧ tri j ≤ (∑ y ∈ s, y) + x + C)
    (nk : k ≤ N) : False := by
  obtain ⟨j, jl, ju⟩ := skip (N+1) (by omega) le_rfl (fun h => by have := cap _ h; omega)
  have jk : k+2 ≤ j := by
    by_contra! h
    have := tri_mono (show j ≤ k+1 by omega)
    rw [tri_next] at this
    omega
  have band : Icc (N-k+C+1) (N-C) ⊆ s := by
    intro x hx
    obtain ⟨xl,xu⟩ := mem_Icc.mp hx
    by_contra out
    obtain ⟨i, il, iu⟩ := skip x (by omega) (by omega) out
    by_cases h : j ≤ i
    · have := tri_mono h
      omega
    · have gap := tri_mono (show i ≤ j-1 by omega)
      have next := tri_next (j-1)
      rw [show j-1+1 = j by omega] at next
      omega
  have tight : N ≤ k+C := by
    by_contra! h
    have left : Icc 1 (2*C+1) ⊆ s := fun x hx =>
      small x (mem_Icc.mp hx).1 (mem_Icc.mp hx).2
    have dis : Disjoint (Icc 1 (2*C+1)) (Icc (N-k+C+1) (N-C)) := by
      rw [disjoint_left]
      intro x hx hy
      rw [mem_Icc] at hx hy
      omega
    have cnt := card_le_card (union_subset left band)
    rw [card_union_of_disjoint dis, Nat.card_Icc, Nat.card_Icc] at cnt
    omega
  have high := sum_high s k C size (fun x hx => (cap x hx).trans tight) (by
    intro x xl xu
    by_cases h : x ≤ 2*C+1
    · exact small x xl h
    · exact band (mem_Icc.mpr ⟨by omega, by omega⟩))
  have far := tri_mono jk
  rw [tri_next, tri_next] at far
  omega

private def used (f : ℕ → ℕ) (k : ℕ) := (range k).image f

private lemma in_used {f : ℕ → ℕ} {k x : ℕ} :
    x ∈ used f k ↔ ∃ i < k, f i = x := by simp [used]

private lemma cover_time {f : ℕ → ℕ} (all : ∀ x : ℕ, 0 < x → ∃ k, f k = x) (B : ℕ) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ x : ℕ, 1 ≤ x → x ≤ B → x ∈ used f k := by
  induction B with
  | zero => exact ⟨0, by intros; omega⟩
  | succ B ih =>
    obtain ⟨K,hK⟩ := ih
    obtain ⟨i,hi⟩ := all (B+1) (by omega)
    refine ⟨K+i+1, ?_⟩
    intro k hk x lo up
    by_cases h : x ≤ B
    · exact hK k (by omega) x lo h
    · exact in_used.mpr ⟨i,by omega,by omega⟩

private lemma omission (f : ℕ → ℕ) (C : ℕ) (inj : Function.Injective f)
    (pos : ∀ i, 0 < f i)
    (strict : ∀ k : ℕ, 0 < k → tri k < ∑ y ∈ used f k, y)
    (blocked : ∀ k : ℕ, C < k → ∀ x : ℕ, 1 ≤ x → x < f k → x ∉ used f k →
      ∃ j : ℕ, (∑ y ∈ used f k, y) + x ≤ tri j ∧ tri j ≤ (∑ y ∈ used f k, y) + x + C) :
    ∃ m : ℕ, 0 < m ∧ ∀ k : ℕ, f k ≠ m := by
  classical
  by_contra! all
  have size (k : ℕ) : (used f k).card = k := by
    rw [used, card_image_of_injective _ inj, card_range]
  have positive (k x : ℕ) (h : x ∈ used f k) : 0 < x := by
    obtain ⟨i, _, rfl⟩ := in_used.mp h
    exact pos i
  obtain ⟨K,hK⟩ := cover_time all (2*C+1)
  let L := K + 2*C*C + 3*C + 3
  let B := (used f L).sup id
  obtain ⟨P,hP⟩ := cover_time all B
  let q := P + L + 1
  have diff : used f q ≠ Icc 1 q := by
    intro eq
    have h := strict q (by dsimp [q]; omega)
    rw [eq,tri_sum] at h
    omega
  have hole : ∃ y : ℕ, 1 ≤ y ∧ y ≤ q ∧ y ∉ used f q := by
    by_contra! hh
    apply diff
    symm
    apply eq_of_subset_of_card_le
    · intro x hx
      exact hh x (mem_Icc.mp hx).1 (mem_Icc.mp hx).2
    · rw [size, Nat.card_Icc]
      omega
  obtain ⟨y,yl,yu,out⟩ := hole
  have yb : B < y := by
    by_contra! h
    exact out (hP q (by dsimp [q]; omega) y yl h)
  have above : ∃ k, k < q ∧ y < f k := by
    by_contra! h
    apply diff
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, ih, rfl⟩ := in_used.mp hx
      exact mem_Icc.mpr ⟨pos i,(h i ih).trans yu⟩
    · rw [size, Nat.card_Icc]
      omega
  let k := Nat.find above
  have h := Nat.find_spec above
  change k < q ∧ y < f k at h
  have late : L ≤ k := by
    by_contra! early
    have b : f k ≤ B := le_sup (f := id) (in_used.mpr ⟨k,early,rfl⟩ : f k ∈ used f L)
    omega
  have big : 2*C*C + 3*C + 2 < k := by dsimp [L] at late; omega
  have cap (x : ℕ) (hx : x ∈ used f k) : x ≤ y-1 := by
    obtain ⟨i,ih,rfl⟩ := in_used.mp hx
    have ne : f i ≠ y := fun eq => out (in_used.mpr ⟨i,by omega,eq⟩)
    by_contra! lt
    exact Nat.find_min above ih ⟨by omega,by omega⟩
  have sub : used f k ⊆ Icc 1 (y-1) := fun x hx => mem_Icc.mpr ⟨positive k x hx,cap x hx⟩
  have cnt := card_le_card sub
  rw [size,Nat.card_Icc] at cnt
  apply no_jump (used f k) k (y-1) C (size k) big (strict k (by omega)) cap
  · exact hK k (by dsimp [L] at late; omega)
  · intro x lo up hx
    exact blocked k (by omega) x lo (by omega) hx
  · omega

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

/- Apply the general jump obstruction to the greedy choices. The preliminary
list identities are the ones used to establish the basic facts in R2. -/
set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_oeis_a399907_R2_H1_R1.H1 := by
  classical
  let close (t : ℕ) : Prop := ∃ C : ℕ, ∀ x : ℕ, C < x → x ∈ forb t →
    ∃ j : ℕ, x ≤ tri j ∧ tri j ≤ x+C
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
  have eventually_large {f : ℕ → ℕ} (inj : Function.Injective f) (w : ℕ) :
      ∃ K : ℕ,∀ n ≥ K,w < f n := by
    classical
    have fin : {j : ℕ | f j ≤ w}.Finite:=(Set.finite_Iic w).preimage inj.injOn
    let b:=fin.toFinset.sup id
    refine ⟨b+1,fun n hn => ?_⟩
    by_contra! ne
    have cap : n ≤ b:=le_sup (f:=id) (fin.mem_toFinset.mpr ne)
    omega


  have exists_missed (n : ℕ) (hn : 2 ≤ n) (near : close (n-1)) :
      ∃ m : ℕ, 0 < m ∧ ∀ k : ℕ, row n k ≠ m := by
    obtain ⟨C,hC⟩ := near
    let F := forb (n-1)
    have wf : window F (n-1) := late_forbidden_sums (n-1)
    obtain ⟨inj,pos⟩ := row_positive_injective n
    have eq (k : ℕ) : (∑ y ∈ used (row n) k, y) = (pre F k).sum := by
      rw [used, sum_image inj.injOn, pre_sum]
      rfl
    have low (k : ℕ) : tri k ≤ ∑ y ∈ used (row n) k, y := by
      apply sum_low
      · rw [used, card_image_of_injective _ inj, card_range]
      · intro x hx
        obtain ⟨i,_,rfl⟩ := in_used.mp hx
        exact pos i
    apply omission (row n) C inj pos
    · intro k hk
      refine lt_of_le_of_ne (low k) ?_
      intro heq
      have mem := triangles_forbidden (n-1) k (by omega) hk
      rw [heq,eq] at mem
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      change (pre F (j+1)).sum ∈ F at mem
      rw [pre_append, List.sum_append, List.sum_singleton] at mem
      exact (spec wf j).2.2.1 mem
    · intro k hk x hx lt out
      have fresh : x ∉ pre F k := fun mem => out (in_used.mpr ((pre_mem F k x).mp mem))
      have banned : (pre F k).sum + x ∈ F := by
        by_contra notin
        exact (not_le_of_gt lt) ((spec wf k).2.2.2 x hx fresh notin)
      have cap := (tri_lower k).trans (low k)
      rw [eq] at cap ⊢
      exact hC _ (by omega) banned
  have all_close (t : ℕ) : close t := by
    induction t with
    | zero =>
      refine ⟨0, ?_⟩
      intro x _ hx
      simp [forb] at hx
    | succ t ih =>
      by_cases first : t = 0
      · subst t
        refine ⟨0, ?_⟩
        intro x _ hx
        rw [forb] at hx
        rcases hx with hx | ⟨j,rfl⟩
        · simp [forb] at hx
        · have e : (∑ i ∈ range (j+1), row 1 i) = tri (j+1) :=
            sum_congr rfl fun i _ => (first_three_rows i).1
          refine ⟨j+1, ?_, ?_⟩
          · exact e.le
          · exact e.ge
      obtain ⟨m, hm, missing⟩ := exists_missed (t+1) (by omega) ih
      obtain ⟨C,hC⟩ := ih
      obtain ⟨K,hK⟩ := eventually_large (row_positive_injective (t+1)).1 m
      let F := forb t
      have wf : window F t := late_forbidden_sums t
      let D := (pre F K).sum + C + m
      refine ⟨D, ?_⟩
      intro x hx mem
      have big : C + m ≤ D := by dsimp [D]; omega
      rw [forb] at mem
      rcases mem with prev | ⟨i,hi⟩
      · obtain ⟨j,lo,up⟩ := hC x (by omega) prev
        exact ⟨j,lo,by omega⟩
      · have val : x = (pre F (i+1)).sum := hi.trans (pre_sum F (i+1)).symm
        have late : K ≤ i+1 := by
          by_contra! h
          have le : (pre F (i+1)).sum ≤ (pre F K).sum := by
            rw [pre_sum, pre_sum]
            exact sum_le_sum_of_subset (range_mono h.le)
          dsimp [D] at hx
          omega
        have blocked : x+m ∈ F := by
          rw [val]
          by_contra ok
          have unused : m ∉ pre F (i+1) := by
            intro old
            obtain ⟨a, _, eq⟩ := (pre_mem F (i+1) m).mp old
            exact missing a eq
          exact (not_le_of_gt (hK (i+1) late)) ((spec wf (i+1)).2.2.2 m hm unused ok)
        obtain ⟨j,lo,up⟩ := hC (x+m) (by omega) blocked
        exact ⟨j,by omega,by omega⟩
  intro n hn
  exact exists_missed n hn (all_close (n-1))
