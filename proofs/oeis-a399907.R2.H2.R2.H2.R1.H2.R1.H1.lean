import OMAReductions.R_oeis_a399907_R2_H2_R2_H2_R1_H2_R1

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


private def total (f : ℕ → ℕ) (k : ℕ) := ∑ i ∈ range k, f i


private lemma prefix_cost (f : ℕ → ℕ) (inj : Function.Injective f)
    (pos : ∀ i, 0 < f i) (i : ℕ) :
    f 0 + tri i ≤ total f (i+1) := by
  let g : ℕ → ℕ := fun j => f (j+1)
  have ginj : Function.Injective g := fun a b eq => Nat.add_right_cancel (inj eq)
  have size : (used g i).card = i := by
    rw [used,card_image_of_injective _ ginj,card_range]
  have low := sum_low _ _ size (by
    intro x hx
    obtain ⟨j,_,rfl⟩ := in_used.mp hx
    exact pos _)
  rw [used,sum_image ginj.injOn] at low
  rw [total,Finset.sum_range_succ',add_comm]
  exact Nat.add_le_add_right low _

/- A later first entry cannot be used as a partial sum in the current row.
If the greedy choice jumps over it, the difference must have been used. -/
private lemma crossing (f g : ℕ → ℕ) (inj : Function.Injective f)
    (mono : StrictMono g)
    (jump : ∀ k j : ℕ, total f k < g j → g j ≤ total f k + f k →
      g j - total f k ∈ used f k)
    (i a : ℕ) (start : total f (i+1) < g a) :
    total f (i+1) + min (f (i+1)) (f 0 - 1) < g (a+i) := by
  by_contra! h
  have maps : Set.MapsTo (fun j => g (a+j) - total f (i+1)) (range (i+1))
      ((used f (i+1)).erase (f 0)) := by
    intro j hj
    have le : j ≤ i := Nat.le_of_lt_succ (mem_range.mp hj)
    have lo := start.trans_le (mono.monotone (Nat.le_add_right a j))
    have hi := (mono.monotone (Nat.add_le_add_left le a)).trans h
    have mx : g (a+j) ≤ total f (i+1) + f (i+1) :=
      hi.trans (Nat.add_le_add_left (min_le_left _ _) _)
    have my : g (a+j) ≤ total f (i+1) + (f 0 - 1) :=
      hi.trans (Nat.add_le_add_left (min_le_right _ _) _)
    have ne : g (a+j) - total f (i+1) ≠ f 0 := by omega
    exact mem_erase.mpr ⟨ne,jump (i+1) (a+j) lo mx⟩
  have one : Set.InjOn (fun j => g (a+j) - total f (i+1)) (range (i+1)) := by
    intro j _ k _ e
    have lo := start.trans_le (mono.monotone (Nat.le_add_right a j))
    have lo' := start.trans_le (mono.monotone (Nat.le_add_right a k))
    have eq : g (a+j) = g (a+k) := by dsimp at e; omega
    exact Nat.add_left_cancel (mono.injective eq)
  have sz := card_le_card_of_injOn _ maps one
  have mem : f 0 ∈ used f (i+1) := in_used.mpr ⟨0,by omega,rfl⟩
  rw [card_range,card_erase_of_mem mem,used,card_image_of_injective _ inj,card_range] at sz
  omega

private lemma advance (f g : ℕ → ℕ) (inj : Function.Injective f)
    (mono : StrictMono g) (start : f 0 < g 0)
    (jump : ∀ k j : ℕ, total f k < g j → g j ≤ total f k + f k →
      g j - total f k ∈ used f k)
    (i : ℕ) (small : ∀ k : ℕ, 0 < k → k < i+1 → f k + 1 < f 0) :
    total f (i+1) + min (f (i+1)) (f 0 - 1) < g (tri i) := by
  induction i with
  | zero =>
    have le : total f 1 < g 0 := by simpa [total] using start
    exact crossing f g inj mono jump 0 0 le
  | succ i ih =>
    have h := ih (fun k a b => small k a (by omega))
    have low := small (i+1) (by omega) (by omega)
    rw [min_eq_left (by omega : f (i+1) ≤ f 0 - 1)] at h
    have eq : total f (i+1+1) = total f (i+1) + f (i+1) := sum_range_succ ..
    rw [tri_next]
    exact crossing f g inj mono jump (i+1) (tri i) (by rwa [eq])

private lemma forb_le {a b : ℕ} (h : a ≤ b) : forb a ⊆ forb b := by
  induction b,h using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ b hb ih =>
    rw [forb]
    exact Set.Subset.trans ih Set.subset_union_left

/- We reuse the greedy list identities in the parent reduction. -/
set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_oeis_a399907_R2_H2_R2_H2_R1_H2_R1.H1 := by
  classical
  intro n k hn hk small escaped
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

  let f := row n
  let g (j : ℕ) := row (n+1+j) 0
  have mono : StrictMono g := by
    apply strictMono_nat_of_lt_succ
    intro j
    exact increasing (n+1+j) (by omega)
  have first : f 0 < g 0 := increasing n hn
  obtain ⟨inj,pos⟩ := row_positive_injective n
  have jump (k j : ℕ) (lo : total f k < g j) (hi : g j ≤ total f k + f k) :
      g j - total f k ∈ used f k := by
    have new : g j ∉ forb (n+j) := by
      have out := (spec (late_forbidden_sums (n+j)) 0).2.2.1
      simp only [pre,List.sum_nil,zero_add] at out
      dsimp [g]
      rw [show n+1+j = n+j+1 by omega]
      exact out
    have old : g j ∉ forb (n-1) := fun h => new (forb_le (by omega) h)
    have diff : g j ≠ total f k + f k := by
      intro eq
      apply new
      apply forb_le (show n ≤ n+j by omega)
      have union : forb n = forb (n-1) ∪ psums f := by
        dsimp [f]
        cases n with
        | zero => omega
        | succ n => rw [forb];rfl
      rw [union]
      exact Or.inr ⟨k,by rw [sum_range_succ];exact eq⟩
    by_contra out
    have fresh : g j - total f k ∉ pre (forb (n-1)) k :=
      fun h => out (in_used.mpr ((pre_mem _ _ _).mp h))
    have ok : (pre (forb (n-1)) k).sum + (g j - total f k) ∉ forb (n-1) := by
      rw [pre_sum]
      change total f k + (g j - total f k) ∉ forb (n-1)
      rwa [Nat.add_sub_of_le lo.le]
    have le : f k ≤ g j - total f k :=
      (spec (late_forbidden_sums (n-1)) k).2.2.2 _ (by omega) fresh ok
    omega
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have upper := advance f g inj mono first jump i small
  have lower := prefix_cost f inj pos i
  change f 0 ≤ f (i+1) + 1 at escaped
  change 2 * f 0 + tri i ≤ g (tri i)
  have b : 0 < f 0 := pos _
  omega
