import OMAReductions.R_oeis_a399907_R2_H2_R1

open OMA.S_oeis_a399907 Finset ParallelA399907
open scoped BigOperators Classical

/- The certificate checker and triangular tail representation are adapted from
ParallelA399907.barrycade_facts in the parent reduction. The greedy prefixes
below were generated for the registered construction and checked in the kernel. -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_oeis_a399907_R2_H2_R1.H1 := by
  classical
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

  have forbid_window (n : ℕ) : window (forb n) n := late_forbidden_sums n

  have force_candidate {F : Set ℕ} {r : ℕ} (w : window F r) (k c : ℕ)
      (positive : 0 < c) (new : ∀ j < k,rowWith F j ≠ c) (free : (pre F k).sum+c∉F)
      (least : ∀ v : ℕ,0 < v → v < c → (∃ j < k,rowWith F j=v) ∨ (pre F k).sum+v∈F) :
      rowWith F k=c := by
    obtain ⟨p,u,ok,low⟩:=spec w k
    have ub:=low c positive (fun h => by obtain ⟨j,lt,e⟩:=(pre_mem F k c).mp h;exact new j lt e) free
    rcases lt_or_eq_of_le ub with lt|eq
    · rcases least _ p lt with used|notok
      · exact False.elim (u ((pre_mem F k _).mpr used))
      · exact False.elim (ok notok)
    · exact eq

  let tri (k : ℕ) : ℕ:=∑ i ∈ range k, (i+1)

  have tri_step (k : ℕ) : tri (k+1)=tri k+(k+1):=sum_range_succ (fun i : ℕ => i+1) k

  have tri_mono : StrictMono tri:=strictMono_nat_of_lt_succ (fun i => by rw [tri_step];omega)

  have first_row (k : ℕ) : rowWith (forb 0) k = k + 1 := (first_three_rows k).1

  have forbid_one (x : ℕ) : x∈forb 1 ↔ ∃ j : ℕ,x=tri (j+1) := by
    change x∈forb 0 ∪ psums (rowWith (forb 0)) ↔ _
    rw [show forb 0 ∪ psums (rowWith (forb 0))=psums (rowWith (forb 0)) from Set.empty_union _]
    change (∃ k : ℕ,x=∑ i ∈ range (k+1),rowWith (forb 0) i) ↔ _
    simp only [first_row,tri]
  let triangleFast (n : ℕ) := n*(n+1)/2

  have twice_tri (n : ℕ) : 2*tri n=n*(n+1) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [tri_step];nlinarith

  have tri_fast (n : ℕ) : tri n=triangleFast n := by
    unfold triangleFast
    rw [←twice_tri]
    omega

  let triIndex (x : ℕ) := ((8*x+1).sqrt-1)/2

  have triIndex_exact (j : ℕ) : triIndex (tri j)=j := by
    have twice:=twice_tri j
    have eq : 8*tri j+1=(2*j+1)^2:=by nlinarith
    simp only [triIndex,eq,Nat.sqrt_eq']
    omega

  let rayHit (x : ℕ) (t : ℕ × ℕ) : Bool :=
    let j:=triIndex (x+t.1)
    decide (t.2 ≤ j) && (triangleFast j == x+t.1)

  have ray_iff (x d b : ℕ) : rayHit x (d,b)=true ↔ ∃ j ≥ b,x+d=tri j := by
    simp only [rayHit,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    constructor
    · rintro ⟨ge,eq⟩;exact ⟨_,ge,by rw [tri_fast,eq]⟩
    · rintro ⟨j,ge,eq⟩
      rw [eq,triIndex_exact,←tri_fast]
      exact ⟨ge,rfl⟩

  let mask (E : List ℕ) (D : List (ℕ × ℕ)) (x : ℕ) : Bool :=
    E.contains x || D.any (rayHit x)

  have mask_iff (E : List ℕ) (D : List (ℕ × ℕ)) (x : ℕ) : mask E D x=true ↔
      x∈E ∨ ∃ p∈D,∃ j ≥ p.2,x+p.1=tri j := by
    simp only [mask,Bool.or_eq_true,List.contains_iff_mem,List.any_eq_true]
    constructor
    · rintro (hit|⟨⟨d,b⟩,mem,ray⟩)
      · exact Or.inl hit
      · exact Or.inr ⟨_,mem,(ray_iff _ _ _).mp ray⟩
    · rintro (hit|⟨⟨d,b⟩,mem,ray⟩)
      · exact Or.inl hit
      · exact Or.inr ⟨_,mem,(ray_iff _ _ _).mpr ray⟩

  let tailCheck (E : List ℕ) (D : List (ℕ×ℕ)) (L : List ℕ) (m : ℕ) : Bool :=
    let K:=L.length
    decide (0 < m ∧ m≤K+1) && (L.sum+m == triangleFast (K+1)) &&
    L.all (fun v => decide (0<v ∧ v≤K+1 ∧ v≠m)) &&
    (List.range (K+2)).all (fun v => v==0 || v==m || L.contains v) &&
    E.all (fun x => decide (x+m<triangleFast (K+2))) &&
    D.all (fun p => decide (p.1≤K+1 ∧ p.1≠m))

  let prefixTotals (L : List ℕ) := (List.range L.length).map (fun j => (L.take (j+1)).sum)

  have profile_step (n : ℕ) (E : List ℕ) (D : List (ℕ×ℕ))
      (faith : ∀ x,mask E D x=true ↔ x∈forb n)
      (triangle_row : (0,1)∈D) (L : List ℕ) (m : ℕ)
      (pfx : ∀ k ≤ L.length,pre (forb n) k=L.take k) (ct : tailCheck E D L m=true) :
      (∀ x,mask (E++prefixTotals L) ((m,L.length+2)::D) x=true ↔ x∈forb (n+1)) ∧
      (∀ k ≤ L.length,pre (forb n) k=L.take k) ∧
      (∀ j ≥ L.length,rowWith (forb n) j=j+2) ∧
      (∀ v : ℕ,(0<v ∧ ∀ j,rowWith (forb n) j≠v) ↔ v=m) := by
    have full : pre (forb n) L.length=L:=by simpa using pfx _ le_rfl
    simp only [tailCheck,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at ct
    obtain ⟨⟨⟨⟨⟨⟨small,ts⟩,e_sum⟩,contained⟩,cover⟩,efar⟩,dfar⟩:=ct
    have sum0 : (pre (forb n) L.length).sum+m=tri (L.length+1):=by rwa [full,tri_fast]
    have seen (v : ℕ) : v∈pre (forb n) L.length ↔ 0<v ∧ v≤L.length+1 ∧ v≠m := by
      rw [full]
      constructor
      · intro mem;exact contained v mem
      · rintro ⟨positive,less,ne⟩
        have test:=cover v (List.mem_range.mpr (by omega))
        simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at test
        rcases test with (e|e)|e
        · omega
        · contradiction
        · exact e
    have tail : ∀ j ≥ L.length,rowWith (forb n) j=j+2 := by
      apply tail_certificate (n+1) L.length m ts _ _ seen sum0
      · intro j _
        apply (faith _).mp
        apply (mask_iff ..).mpr
        exact Or.inr ⟨(0,1),triangle_row,j+1,by omega,by simp [tri]⟩
      · intro j hj x eq hit
        change x + m = tri (j + 2) at eq
        have hmask:=(mask_iff ..).mp ((faith _).mpr hit)
        rcases hmask with e|⟨⟨d,b⟩,mem,t,_,e⟩
        · have early:=efar x e
          rw [←tri_fast] at early
          have :=tri_mono.monotone (show L.length+2 ≤ j+2 by omega)
          omega
        · obtain ⟨maxd,diff⟩:=dfar _ mem
          change d≤L.length+1 at maxd
          change d≠m at diff
          change x+d=tri t at e
          have low : j+2 ≤ t := by
            by_contra! less
            have cap:=tri_mono.monotone (show t ≤ j+1 by omega)
            have step:=tri_step (j+1)
            change tri (j+2)=tri (j+1)+(j+2) at step
            omega
          have hi : t ≤ j+2 := by
            by_contra! greater
            have cap:=tri_mono.monotone (show j+3 ≤ t by omega)
            have step:=tri_step (j+2)
            change tri (j+3)=tri (j+2)+(j+3) at step
            omega
          obtain rfl : t=j+2:=by omega
          omega
    have total (j : ℕ) (hj : L.length ≤ j) : (pre (forb n) j).sum+m=tri (j+1) := by
      induction j,hj using Nat.le_induction with
      | base => exact sum0
      | succ j hj ih => rw [pre_append,List.sum_append,List.sum_singleton,tail _ hj,tri_step (j+1)];omega
    refine ⟨?_,pfx,tail,?_⟩
    · intro x
      change _ ↔ x∈forb n ∪ psums (rowWith (forb n))
      rw [Set.mem_union,←faith,mask_iff,mask_iff]
      simp only [List.mem_append,List.mem_cons] 
      have part : x∈psums (rowWith (forb n)) ↔ x∈prefixTotals L ∨
          ∃ j ≥ L.length+2,x+m=tri j := by
        constructor
        · rintro ⟨i,ei⟩
          rw [←pre_sum] at ei
          by_cases short : i<L.length
          · left;apply List.mem_map.mpr;refine ⟨i,List.mem_range.mpr short,?_⟩
            rw [←pfx (i+1) (by omega)];exact ei.symm
          · right;refine ⟨i+2,by omega,?_⟩
            rw [ei];exact total (i+1) (by omega)
        · rintro (h|⟨j,hj,eq⟩)
          · obtain ⟨i,mem,eq⟩:=List.mem_map.mp h
            have smalli:=List.mem_range.mp mem
            refine ⟨i,?_⟩
            rw [←pre_sum,pfx _ (by omega)];exact eq.symm
          · refine ⟨j-2,?_⟩
            rw [←pre_sum]
            have ht:=total (j-2+1) (by omega)
            rw [show j-2+1+1=j by omega] at ht
            omega
      rw [part]
      constructor
      · rintro ((h|h)|⟨p,(rfl|h),j,ge,eq⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨j,ge,eq⟩)
        · exact Or.inl (Or.inr ⟨_,h,j,ge,eq⟩)
      · rintro ((h|h)|(h|⟨j,ge,eq⟩))
        · exact Or.inl (Or.inl h)
        · obtain ⟨p,mem,j,ge,eq⟩:=h;exact Or.inr ⟨p,Or.inr mem,j,ge,eq⟩
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨_,Or.inl rfl,j,ge,eq⟩
    · intro v
      constructor
      · rintro ⟨pos,absent⟩
        by_contra diff
        by_cases size : v ≤ L.length+1
        · obtain ⟨i,_,eq⟩:=(pre_mem _ _ _).mp ((seen v).mpr ⟨pos,size,diff⟩)
          exact absent i eq
        · have miss:=absent (v-2)
          rw [tail _ (by omega)] at miss;omega
      · intro same;subst v
        refine ⟨small,fun j eq => ?_⟩
        by_cases short : j<L.length
        · exact ((seen m).mp ((pre_mem _ _ _).mpr ⟨j,short,eq⟩)).2.2 rfl
        · rw [tail _ (by omega)] at eq;omega

  let encBits (l : List ℕ) : ℕ := l.foldr (fun x r => 2^x ||| r) 0

  have bits_mem (l : List ℕ) (v : ℕ) : (encBits l).testBit v=true ↔ v∈l := by
    induction l with
    | nil => simp [encBits]
    | cons h t ih =>
      change (2^h ||| encBits t).testBit v=true ↔ _
      simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih,List.mem_cons]
      tauto

  let checkStep (b : ℕ→Bool) (bs s : ℕ) (z : ℕ×List ℕ) : Bool :=
    let v:=z.1
    let lower:=2^v-1
    decide (0<v) && !bs.testBit v && !b (s+v) &&
    z.2.all (fun q => b (s+q)) && ((((bs ||| encBits z.2 ||| 1) &&& lower)) == lower)

  let runSteps (b : ℕ→Bool) (c : List (ℕ×List ℕ)) (bs s : ℕ) : Bool :=
    c.foldr (fun pair rest u a => checkStep b u a pair && rest (u ||| 2^pair.1) (a+pair.1))
      (fun _ _ => true) bs s

  have run_correct (F : Set ℕ) {r : ℕ} (w : window F r) (b : ℕ→Bool)
      (faith : ∀ x,b x=true ↔ x∈F) (c : List (ℕ×List ℕ)) (ok : runSteps b c 0 0=true) :
      ∀ k ≤ c.length,pre F k=(c.map Prod.fst).take k := by
    have go (C : List (ℕ×List ℕ)) (k bs s : ℕ) (hs : (pre F k).sum=s)
        (hu : ∀ v,bs.testBit v=true ↔ v∈pre F k) (h : runSteps b C bs s=true) :
        ∀ i ≤ C.length,pre F (k+i)=pre F k ++ (C.map Prod.fst).take i := by
      induction C generalizing k bs s with
      | nil => simp
      | cons item rest ih =>
        rcases item with ⟨v,Z⟩
        change (checkStep b bs s (v,Z) && runSteps b rest (bs ||| 2^v) (s+v))=true at h
        rw [Bool.and_eq_true] at h
        obtain ⟨first,remaining⟩:=h
        simp only [checkStep,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.all_eq_true,beq_iff_eq] at first
        obtain ⟨⟨⟨⟨pos,fresh⟩,free⟩,bad⟩,cover⟩:=first
        have value : rowWith F k=v := by
          apply force_candidate w k v pos
          · intro j lt e
            have yes:=(hu v).mpr ((pre_mem _ _ _).mpr ⟨j,lt,e⟩)
            rw [fresh] at yes;contradiction
          · rw [hs];intro e;have yes:=(faith _).mpr e;rw [free] at yes;contradiction
          · intro q qp qv
            have bit:=congrArg (fun u : ℕ => u.testBit q) cover
            simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow_sub_one,decide_eq_true qv,
              Bool.and_true,Bool.or_eq_true,bits_mem,Nat.testBit_one_eq_true_iff_self_eq_zero] at bit
            rcases bit with (used|skip)|zero
            · exact Or.inl ((pre_mem _ _ _).mp ((hu _).mp used))
            · right;rw [hs];exact (faith _).mp (bad q skip)
            · omega
        have next : pre F (k+1)=pre F k++[v]:=by rw [pre_append,value]
        have nhs : (pre F (k+1)).sum=s+v:=by simp [next,hs]
        have nhu (u : ℕ) : (bs ||| 2^v).testBit u=true ↔ u∈pre F (k+1) := by
          rw [next]
          simp only [Nat.testBit_or,Bool.or_eq_true,hu,Nat.testBit_two_pow,decide_eq_true_eq,
            List.mem_append,List.mem_singleton];tauto
        intro i hi;cases i with
        | zero => simp
        | succ i =>
          have recu:=ih (k+1) _ _ nhs nhu remaining i (by simpa using hi)
          rw [show k+(i+1)=(k+1)+i by omega,recu,next]
          simp
    intro k hk
    simpa [pre] using go c 0 0 0 rfl (by simp [pre]) ok k hk

  let maskBits (E : ℕ) (D : List (ℕ×ℕ)) (x : ℕ) : Bool := E.testBit x || D.any (rayHit x)

  have bits_equiv (E : List ℕ) (D : List (ℕ×ℕ)) (b : ℕ) (hb : b=encBits E) (x : ℕ) :
      maskBits b D x=true ↔ mask E D x=true := by
    simp only [hb,maskBits,mask,Bool.or_eq_true,List.contains_iff_mem,bits_mem]

  have base : ∀ x,mask [] [(0,1)] x=true ↔ x∈forb 1 := by
    intro x;rw [mask_iff,forbid_one]
    simp only [List.not_mem_nil,false_or,List.mem_singleton]
    constructor
    · rintro ⟨_,rfl,j,lower,eq⟩
      change 1 ≤ j at lower
      change x+0=tri j at eq
      exact ⟨j-1,by simpa [show j-1+1=j by omega] using eq⟩
    · rintro ⟨j,eq⟩;exact ⟨(0,1),rfl,j+1,Nat.le_add_left 1 j,by simpa using eq⟩

  have complete (n m : ℕ) (first : row n 0 = m + 1)
      (omitted : ∀ v : ℕ, (0 < v ∧ ∀ k, row n k ≠ v) ↔ v = m) :
      (1 < row n 0 ∧ ∀ k : ℕ, row n k ≠ row n 0 - 1) ∧
        ∀ v : ℕ, 0 < v → v ≠ row n 0 - 1 → ∃ k : ℕ, row n k = v := by
    have alone := (omitted m).mpr rfl
    have he : row n 0 - 1 = m := by omega
    rw [he]
    refine ⟨⟨by omega, alone.2⟩, ?_⟩
    intro v hv hne
    by_contra! none
    exact hne ((omitted v).mp ⟨hv, none⟩)

  let e2 : List ℕ := []
  let d2 : List (ℕ × ℕ) := [(0,1)]
  let c2 : List (ℕ × List ℕ) := [
      (2, [1])
  ]
  let l2 : List ℕ := c2.map Prod.fst
  let b2 : ℕ := 0x0
  have bits2 : b2 = encBits e2 := by decide +kernel
  have faith2 : ∀ x, maskBits b2 d2 x = true ↔ x ∈ forb 1 :=
    fun x => (bits_equiv e2 d2 b2 bits2 x).trans (base x)
  have checked2 := run_correct _ (forbid_window 1) (maskBits b2 d2) faith2 c2 (by decide +kernel)
  have p2 := profile_step 1 e2 d2 (by exact base) (by decide +kernel)
    l2 1 (by exact checked2) (by decide +kernel)
  let e3 : List ℕ := e2 ++ prefixTotals l2
  let d3 : List (ℕ × ℕ) := (1, l2.length + 2) :: d2
  let c3 : List (ℕ × List ℕ) := [
      (4, [1,2,3]), (3, [1,2]), (1, [])
  ]
  let l3 : List ℕ := c3.map Prod.fst
  let b3 : ℕ := 0x4
  have bits3 : b3 = encBits e3 := by decide +kernel
  have faith3 : ∀ x, maskBits b3 d3 x = true ↔ x ∈ forb 2 :=
    fun x => (bits_equiv e3 d3 b3 bits3 x).trans (p2.1 x)
  have checked3 := run_correct _ (forbid_window 2) (maskBits b3 d3) faith3 c3 (by decide +kernel)
  have p3 := profile_step 2 e3 d3 (by exact p2.1) (by decide +kernel)
    l3 2 (by exact checked3) (by decide +kernel)
  let e4 : List ℕ := e3 ++ prefixTotals l3
  let d4 : List (ℕ × ℕ) := (2, l3.length + 2) :: d3
  let c4 : List (ℕ × List ℕ) := [
      (11, [1,2,3,4,5,6,7,8,9,10]), (1, []), (4, [2,3]), (2, []), (5, [3]), (6, [3]), (3, []), (7, []), (8, []),
      (9, [])
  ]
  let l4 : List ℕ := c4.map Prod.fst
  let b4 : ℕ := 0x194
  have bits4 : b4 = encBits e4 := by decide +kernel
  have faith4 : ∀ x, maskBits b4 d4 x = true ↔ x ∈ forb 3 :=
    fun x => (bits_equiv e4 d4 b4 bits4 x).trans (p3.1 x)
  have checked4 := run_correct _ (forbid_window 3) (maskBits b4 d4) faith4 c4 (by decide +kernel)
  have p4 := profile_step 3 e4 d4 (by exact p3.1) (by decide +kernel)
    l4 10 (by exact checked4) (by decide +kernel)
  let e5 : List ℕ := e4 ++ prefixTotals l4
  let d5 : List (ℕ × ℕ) := (10, l4.length + 2) :: d4
  let c5 : List (ℕ × List ℕ) := [
      (17, [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]), (5, [1,2,3,4]), (2, [1]), (1, []), (6, [3,4]), (7, [3,4]), (3, []), (8, [4]), (9, [4]),
      (4, []), (10, []), (11, []), (13, [12]), (12, []), (14, []), (15, [])
  ]
  let l5 : List ℕ := c5.map Prod.fst
  let b5 : ℕ := 0x100808120851994
  have bits5 : b5 = encBits e5 := by decide +kernel
  have faith5 : ∀ x, maskBits b5 d5 x = true ↔ x ∈ forb 4 :=
    fun x => (bits_equiv e5 d5 b5 bits5 x).trans (p4.1 x)
  have checked5 := run_correct _ (forbid_window 4) (maskBits b5 d5) faith5 c5 (by decide +kernel)
  have p5 := profile_step 4 e5 d5 (by exact p4.1) (by decide +kernel)
    l5 16 (by exact checked5) (by decide +kernel)
  let e6 : List ℕ := e5 ++ prefixTotals l5
  let d6 : List (ℕ × ℕ) := (16, l5.length + 2) :: d5
  let c6 : List (ℕ × List ℕ) := [
      (30, [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29]), (3, [1,2]), (4, [1,2]), (5, [1,2]), (6, [1,2]), (2, [1]), (1, []), (8, [7]), (10, [7,9]),
      (11, [7,9]), (7, []), (12, [9]), (13, [9]), (9, []), (17, [14,15,16]), (16, [14,15]), (14, []), (15, []),
      (18, []), (19, []), (20, []), (21, []), (22, []), (23, []), (24, []), (25, []), (26, []),
      (27, []), (28, [])
  ]
  let l6 : List ℕ := c6.map Prod.fst
  let b6 : ℕ := 0x2000400100100080100450282c1a3c71994
  have bits6 : b6 = encBits e6 := by decide +kernel
  have faith6 : ∀ x, maskBits b6 d6 x = true ↔ x ∈ forb 5 :=
    fun x => (bits_equiv e6 d6 b6 bits6 x).trans (p5.1 x)
  have checked6 := run_correct _ (forbid_window 5) (maskBits b6 d6) faith6 c6 (by decide +kernel)
  have p6 := profile_step 5 e6 d6 (by exact p5.1) (by decide +kernel)
    l6 29 (by exact checked6) (by decide +kernel)
  let e7 : List ℕ := e6 ++ prefixTotals l6
  let d7 : List (ℕ × ℕ) := (29, l6.length + 2) :: d6
  let c7 : List (ℕ × List ℕ) := [
      (40, [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39]), (6, [1,2,3,4,5]), (11, [1,2,3,4,5,7,8,9,10]), (3, [1,2]), (1, []), (2, []), (4, []), (7, [5]), (5, []),
      (9, [8]), (10, [8]), (8, []), (17, [12,13,14,15,16]), (16, [12,13,14,15]), (18, [12,13,14,15]), (15, [12,13,14]), (12, []), (13, []),
      (14, []), (21, [19,20]), (22, [19,20]), (19, []), (20, []), (23, []), (24, []), (25, []), (26, []),
      (27, []), (28, []), (29, []), (30, []), (31, []), (32, []), (34, [33]), (33, []), (35, []),
      (36, []), (37, []), (38, [])
  ]
  let l7 : List ℕ := c7.map Prod.fst
  let b7 : ℕ := 0x10000001000000200000080000040000040000080000200001000010000200008001000400060006011009008901204d0f86e3e3c71994
  have bits7 : b7 = encBits e7 := by decide +kernel
  have faith7 : ∀ x, maskBits b7 d7 x = true ↔ x ∈ forb 6 :=
    fun x => (bits_equiv e7 d7 b7 bits7 x).trans (p6.1 x)
  have checked7 := run_correct _ (forbid_window 6) (maskBits b7 d7) faith7 c7 (by decide +kernel)
  have p7 := profile_step 6 e7 d7 (by exact p6.1) (by decide +kernel)
    l7 39 (by exact checked7) (by decide +kernel)
  let e8 : List ℕ := e7 ++ prefixTotals l7
  let d8 : List (ℕ × ℕ) := (39, l7.length + 2) :: d7
  let c8 : List (ℕ × List ℕ) := [
      (52, [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51]), (18, [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]), (1, []), (2, []), (9, [3,4,5,6,7,8]), (3, []), (7, [4,5,6]), (5, [4]), (4, []),
      (6, []), (8, []), (10, []), (15, [11,12,13,14]), (16, [11,12,13,14]), (11, []), (12, []), (13, []), (14, []),
      (17, []), (19, []), (20, []), (23, [21,22]), (22, [21]), (21, []), (24, []), (27, [25,26]), (28, [25,26]),
      (25, []), (26, []), (29, []), (30, []), (31, []), (32, []), (33, []), (34, []), (35, []),
      (36, []), (37, []), (38, []), (40, [39]), (39, []), (41, []), (42, []), (43, []), (45, [44]),
      (44, []), (46, []), (47, []), (48, []), (49, []), (50, [])
  ]
  let l8 : List ℕ := c8.map Prod.fst
  let b8 : ℕ := 0x20000000008000000004000000004000000008000000040000000100000001000000020000000800000040100004010000802000200800100400100400200802002040010100100802200180110024000e000e01140d01898528ff0fc7e3e3c71994
  have bits8 : b8 = encBits e8 := by decide +kernel
  have faith8 : ∀ x, maskBits b8 d8 x = true ↔ x ∈ forb 7 :=
    fun x => (bits_equiv e8 d8 b8 bits8 x).trans (p7.1 x)
  have checked8 := run_correct _ (forbid_window 7) (maskBits b8 d8) faith8 c8 (by decide +kernel)
  have p8 := profile_step 7 e8 d8 (by exact p7.1) (by decide +kernel)
    l8 51 (by exact checked8) (by decide +kernel)
  let e9 : List ℕ := e8 ++ prefixTotals l8
  let d9 : List (ℕ × ℕ) := (51, l8.length + 2) :: d8
  let c9 : List (ℕ × List ℕ) := [
      (75, [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74]), (9, [1,2,3,4,5,6,7,8]), (2, [1]), (7, [1,3,4,5,6]), (1, []), (6, [3,4,5]), (11, [3,4,5,8,10]), (3, []), (10, [4,5,8]),
      (4, []), (5, []), (8, []), (17, [12,13,14,15,16]), (15, [12,13,14]), (12, []), (13, []), (14, []), (16, []),
      (18, []), (19, []), (21, [20]), (22, [20]), (23, [20]), (25, [20,24]), (24, [20]), (20, []), (26, []),
      (27, []), (28, []), (29, []), (30, []), (31, []), (32, []), (33, []), (35, [34]), (34, []),
      (37, [36]), (40, [36,38,39]), (39, [36,38]), (36, []), (38, []), (42, [41]), (41, []), (43, []), (45, [44]),
      (44, []), (46, []), (47, []), (48, []), (49, []), (50, []), (51, []), (52, []), (53, []),
      (54, []), (55, []), (56, []), (57, []), (58, []), (59, []), (60, []), (61, []), (62, []),
      (63, []), (64, []), (65, []), (66, []), (67, []), (68, []), (69, []), (70, []), (71, []),
      (72, []), (73, [])
  ]
  let l9 : List ℕ := c9.map Prod.fst
  let b9 : ℕ := 0x800000000000200000000000100000000000100000000000200000000000800000000008000000000040000000000800000000020000000001000000000200000000020020000008008000004004000004004000008008000020040000100100001001000020020000800800040040110004018000802800200900100500100c00202802006040050100900842210188118034001e002e091c2f11ad87e8ff1fc7e3e3c71994
  have bits9 : b9 = encBits e9 := by decide +kernel
  have faith9 : ∀ x, maskBits b9 d9 x = true ↔ x ∈ forb 8 :=
    fun x => (bits_equiv e9 d9 b9 bits9 x).trans (p8.1 x)
  have checked9 := run_correct _ (forbid_window 8) (maskBits b9 d9) faith9 c9 (by decide +kernel)
  have p9 := profile_step 8 e9 d9 (by exact p8.1) (by decide +kernel)
    l9 74 (by exact checked9) (by decide +kernel)
  let e10 : List ℕ := e9 ++ prefixTotals l9
  let d10 : List (ℕ × ℕ) := (74, l9.length + 2) :: d9
  let c10 : List (ℕ × List ℕ) := [
      (102, [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101]), (7, [1,2,3,4,5,6]), (4, [1,2,3]), (3, [1,2]), (1, []), (10, [2,5,6,8,9]), (2, []), (13, [5,6,8,9,11,12]), (5, []),
      (12, [6,8,9,11]), (6, []), (11, [8,9]), (15, [8,9,14]), (8, []), (14, [9]), (9, []), (16, []), (17, []),
      (22, [18,19,20,21]), (18, []), (19, []), (20, []), (23, [21]), (25, [21,24]), (21, []), (24, []), (27, [26]),
      (28, [26]), (26, []), (29, []), (30, []), (31, []), (33, [32]), (32, []), (34, []), (35, []),
      (36, []), (37, []), (38, []), (39, []), (40, []), (41, []), (42, []), (43, []), (44, []),
      (46, [45]), (45, []), (47, []), (48, []), (50, [49]), (51, [49]), (49, []), (52, []), (53, []),
      (54, []), (55, []), (56, []), (57, []), (58, []), (59, []), (60, []), (61, []), (62, []),
      (63, []), (65, [64]), (64, []), (66, []), (67, []), (68, []), (70, [69]), (69, []), (71, []),
      (72, []), (73, []), (74, []), (76, [75]), (75, []), (77, []), (78, []), (79, []), (80, []),
      (81, []), (82, []), (83, []), (84, []), (85, []), (86, []), (87, []), (88, []), (89, []),
      (90, []), (91, []), (92, []), (93, []), (94, []), (95, []), (96, []), (97, []), (98, []),
      (99, []), (100, [])
  ]
  let l10 : List ℕ := c10.map Prod.fst
  let b10 : ℕ := 0x10000000000000000008000000000000000008000000000000000010000000000000000040000000000000000200000000000000002000000000000000040000000000000001000000000000000080000000000000008000000000000001000000000000000400000000000000200000000000000200000000000000400000000000001000000000000008000000000000080000000000001000000000000040000000000002000000000000200000000000040000080000010000020000008000010000008000010000010000020000040000080000400000800002000004000040000080002000002000080000100020000020020000002006000000800c00000400600000400c0000080180000200c0000100900001011000020420000820800042040110404018100803800201900100d00101c00206802026040450110901842610388318074003e213e0d9c3f71fd8fe8ff1fc7e3e3c71994
  have bits10 : b10 = encBits e10 := by decide +kernel
  have faith10 : ∀ x, maskBits b10 d10 x = true ↔ x ∈ forb 9 :=
    fun x => (bits_equiv e10 d10 b10 bits10 x).trans (p9.1 x)
  have checked10 := run_correct _ (forbid_window 9) (maskBits b10 d10) faith10 c10 (by decide +kernel)
  have p10 := profile_step 9 e10 d10 (by exact p9.1) (by decide +kernel)
    l10 101 (by exact checked10) (by decide +kernel)
  let e11 : List ℕ := e10 ++ prefixTotals l10
  let d11 : List (ℕ × ℕ) := (101, l10.length + 2) :: d10
  let c11 : List (ℕ × List ℕ) := [
      (130, [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129]), (1, []), (13, [2,3,4,5,6,7,8,9,10,11,12]), (2, []), (3, []), (11, [4,5,6,7,8,9,10]), (4, []), (14, [5,6,7,8,9,10,12]), (8, [5,6,7]),
      (7, [5,6]), (9, [5,6]), (5, []), (10, [6]), (16, [6,12,15]), (6, []), (17, [12,15]), (12, []), (19, [15,18]),
      (15, []), (18, []), (22, [20,21]), (21, [20]), (20, []), (26, [23,24,25]), (28, [23,24,25,27]), (23, []), (24, []),
      (25, []), (29, [27]), (27, []), (31, [30]), (30, []), (32, []), (33, []), (35, [34]), (34, []),
      (36, []), (38, [37]), (37, []), (39, []), (40, []), (41, []), (45, [42,43,44]), (42, []), (43, []),
      (44, []), (46, []), (47, []), (48, []), (49, []), (50, []), (52, [51]), (51, []), (53, []),
      (55, [54]), (54, []), (56, []), (57, []), (58, []), (59, []), (60, []), (61, []), (62, []),
      (63, []), (66, [64,65]), (67, [64,65]), (64, []), (65, []), (68, []), (69, []), (70, []), (71, []),
      (72, []), (73, []), (74, []), (75, []), (76, []), (77, []), (79, [78]), (78, []), (80, []),
      (81, []), (82, []), (84, [83]), (83, []), (85, []), (86, []), (87, []), (88, []), (90, [89]),
      (89, []), (91, []), (92, []), (93, []), (94, []), (95, []), (96, []), (97, []), (98, []),
      (99, []), (100, []), (101, []), (102, []), (103, []), (104, []), (105, []), (106, []), (107, []),
      (108, []), (109, []), (110, []), (111, []), (112, []), (113, []), (115, [114]), (114, []), (116, []),
      (117, []), (118, []), (119, []), (120, []), (121, []), (122, []), (123, []), (124, []), (125, []),
      (126, []), (127, []), (128, [])
  ]
  let l11 : List ℕ := c11.map Prod.fst
  let b11 : ℕ := 0x10000000000000000000000001000000000000000000000000200000000000000000000000080000000000000000000000040000000000000000000000040000000000000000000000080000000000000000000000200000000000000000000001000000000000000000000010000000000000000000000200000000000000000000008000000000000000000000400000000000000000000040000000000000000000008000000000000000000002000000000000000000001000000000000000000001000000000000000000002000000000000000000008000000000000000000040000000000000000000400000000000000000008000000000000000000200000000000000000010000000000000000002000000000000000000200000000000000000080000010000000000040000008000000000040000008000000000080000010000000000400000040000000001000000200000000010000002000000000200000040000000008000001000000000800000080000000040000008000000008000001000000002000000400000001000000200000001000000200000002000000400000008000001000000040000008000000400000080000008000001000000200000040000010000002000001000000200000800000040000180000010000060000008000050000008000090000010000420000040001080000400010800002000204000040008080002000402000080040100020008020020002002006001000800c01000400602000400c0800080188000200c4000100980001013000020520000860800046040110c04018900807800203900104d00141c00a068220260c0454110d03842e1838931a0f4087e23be3fbc7f71fd8fe8ff1fc7e3e3c71994
  have bits11 : b11 = encBits e11 := by decide +kernel
  have faith11 : ∀ x, maskBits b11 d11 x = true ↔ x ∈ forb 10 :=
    fun x => (bits_equiv e11 d11 b11 bits11 x).trans (p10.1 x)
  have checked11 := run_correct _ (forbid_window 10) (maskBits b11 d11) faith11 c11 (by decide +kernel)
  have p11 := profile_step 10 e11 d11 (by exact p10.1) (by decide +kernel)
    l11 129 (by exact checked11) (by decide +kernel)
  let e12 : List ℕ := e11 ++ prefixTotals l11
  let d12 : List (ℕ × ℕ) := (129, l11.length + 2) :: d11
  let c12 : List (ℕ × List ℕ) := [
      (132, [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131]), (13, [1,2,3,4,5,6,7,8,9,10,11,12]), (3, [1,2]), (2, [1]), (12, [1,4,5,6,7,8,9,10,11]), (1, []), (14, [4,5,6,7,8,9,10,11]), (4, []), (6, [5]),
      (8, [5,7]), (9, [5,7]), (10, [5,7]), (5, []), (7, []), (15, [11]), (16, [11]), (21, [11,17,18,19,20]), (11, []),
      (22, [17,18,19,20]), (18, [17]), (17, []), (20, [19]), (19, []), (25, [23,24]), (28, [23,24,26,27]), (23, []), (24, []),
      (26, []), (30, [27,29]), (29, [27]), (27, []), (35, [31,32,33,34]), (36, [31,32,33,34]), (31, []), (34, [32,33]), (32, []),
      (33, []), (37, []), (38, []), (39, []), (40, []), (41, []), (44, [42,43]), (45, [42,43]), (42, []),
      (43, []), (46, []), (47, []), (48, []), (49, []), (50, []), (51, []), (52, []), (53, []),
      (54, []), (56, [55]), (57, [55]), (55, []), (58, []), (60, [59]), (59, []), (61, []), (62, []),
      (63, []), (65, [64]), (67, [64,66]), (68, [64,66]), (64, []), (66, []), (69, []), (70, []), (71, []),
      (72, []), (73, []), (74, []), (75, []), (76, []), (77, []), (78, []), (80, [79]), (79, []),
      (81, []), (82, []), (83, []), (85, [84]), (84, []), (86, []), (87, []), (88, []), (89, []),
      (91, [90]), (90, []), (92, []), (93, []), (94, []), (95, []), (96, []), (97, []), (98, []),
      (99, []), (100, []), (101, []), (102, []), (103, []), (104, []), (105, []), (106, []), (107, []),
      (108, []), (109, []), (110, []), (111, []), (112, []), (113, []), (114, []), (116, [115]), (115, []),
      (117, []), (118, []), (119, []), (120, []), (121, []), (122, []), (123, []), (124, []), (125, []),
      (126, []), (127, []), (128, []), (130, [129]), (129, [])
  ]
  let l12 : List ℕ := c12.map Prod.fst
  let b12 : ℕ := 0x40000000000000000000000000000000400000000000000000000000000000008000000000000000000000000000000200000000000000000000000000000010000000000000000000000000000001000000000000000000000000000000200000000000000000000000000000080000000000000000000000000000040000000000000000000000000000040000000000000000000000000000080000000000000000000000000000200000000000000000000000000001000000000000000000000000000010000000000000000000000000000400000000000000000000000000008000000000000000000000000000400000000000000000000000000040000000000000000000000000008000000000000000000000000002000000000000000000000000001000000000000000000000000001000000000000000000000000002000000000000000000000000008000000000000000000000000040000000000000000000000000400000000000000000000000008000000000000000000000000200000000000000000000000010000001000000000000000001000000100000000000000000200000020000000000000000080000008000000000000000040000004000000000000000040000004000000000000000080000008000000000000000200000020000000000000001000000100000000000000010000001000000000000000200000020000000000000010000000800000000000000400000040000000000000040000004000000000000008000000800000000000002000000200000000000001000000100000000000002000000100000000000002000000200000000000008000000800000000000040000004000000000000400000040000000000010000000800000000000200000020000000000010000001000000000001000000200000000000200000020000000000080000008000001000040000004000000800040000004000000800080000008000001000200000040000004001000000100000020010000001000000200800000020000004080000000800000101000000080000008040000004000000808000000800000102000000200000041000000100000021000000100000022000000200000048000000800000140000004000000c000000400000180000008000003000000200000140000010000022000001000002200000800000840000180000410000060000408000050000808000090002010000420020040001080400400010810002000204080040008084002000402400080040180020008060020002012006001010800c01040400602080400c0840080188400200c50001009a0001017000020720000960800146040310c0403890080f800283900504d01141c40a0e8221261c045c310d238c6e3878d31b1f42d7e2fbe3fbc7f71fd8fe8ff1fc7e3e3c71994
  have bits12 : b12 = encBits e12 := by decide +kernel
  have faith12 : ∀ x, maskBits b12 d12 x = true ↔ x ∈ forb 11 :=
    fun x => (bits_equiv e12 d12 b12 bits12 x).trans (p11.1 x)
  have checked12 := run_correct _ (forbid_window 11) (maskBits b12 d12) faith12 c12 (by decide +kernel)
  have p12 := profile_step 11 e12 d12 (by exact p11.1) (by decide +kernel)
    l12 131 (by exact checked12) (by decide +kernel)
  let e13 : List ℕ := e12 ++ prefixTotals l12
  let d13 : List (ℕ × ℕ) := (131, l12.length + 2) :: d12
  let c13 : List (ℕ × List ℕ) := [
      (166, [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165]), (9, [1,2,3,4,5,6,7,8]), (7, [1,2,3,4,5,6]), (14, [1,2,3,4,5,6,8,10,11,12,13]), (20, [1,2,3,4,5,6,8,10,11,12,13,15,16,17,18,19]), (2, [1]), (6, [1,3,4,5]), (1, []), (10, [3,4,5,8]),
      (12, [3,4,5,8,11]), (3, []), (8, [4,5]), (5, [4]), (4, []), (13, [11]), (11, []), (19, [15,16,17,18]), (16, [15]),
      (17, [15]), (15, []), (26, [18,21,22,23,24,25]), (18, []), (21, []), (22, []), (23, []), (24, []), (27, [25]),
      (25, []), (28, []), (32, [29,30,31]), (29, []), (34, [30,31,33]), (31, [30]), (30, []), (33, []), (36, [35]),
      (39, [35,37,38]), (40, [35,37,38]), (35, []), (37, []), (38, []), (41, []), (42, []), (44, [43]), (45, [43]),
      (43, []), (46, []), (47, []), (48, []), (49, []), (50, []), (51, []), (52, []), (53, []),
      (57, [54,55,56]), (54, []), (55, []), (56, []), (58, []), (59, []), (60, []), (61, []), (62, []),
      (65, [63,64]), (64, [63]), (63, []), (66, []), (67, []), (68, []), (69, []), (70, []), (71, []),
      (72, []), (73, []), (74, []), (75, []), (76, []), (77, []), (79, [78]), (78, []), (80, []),
      (81, []), (84, [82,83]), (85, [82,83]), (82, []), (83, []), (86, []), (87, []), (88, []), (89, []),
      (90, []), (91, []), (92, []), (93, []), (94, []), (95, []), (97, [96]), (96, []), (98, []),
      (99, []), (100, []), (102, [101]), (101, []), (103, []), (104, []), (105, []), (106, []), (108, [107]),
      (107, []), (109, []), (110, []), (111, []), (112, []), (113, []), (114, []), (115, []), (116, []),
      (117, []), (118, []), (119, []), (120, []), (121, []), (122, []), (123, []), (124, []), (125, []),
      (126, []), (127, []), (128, []), (129, []), (130, []), (131, []), (133, [132]), (132, []), (134, []),
      (135, []), (136, []), (137, []), (138, []), (139, []), (140, []), (141, []), (142, []), (143, []),
      (144, []), (145, []), (147, [146]), (149, [146,148]), (146, []), (148, []), (150, []), (151, []), (152, []),
      (153, []), (154, []), (155, []), (156, []), (157, []), (158, []), (159, []), (160, []), (161, []),
      (162, []), (163, []), (164, [])
  ]
  let l13 : List ℕ := c13.map Prod.fst
  let b13 : ℕ := 0x8000000000000000000000000000000040000000000000000000000000000000140000000000000000000000000000001400000000000000000000000000000028000000000000000000000000000000a00000000000000000000000000000050000000000000000000000000000005000000000000000000000000000000a00000000000000000000000000000280000000000000000000000000000140000000000000000000000000000140000000000000000000000000000280000000000000000000000000000a00000000000000000000000000005000000000000000000000000000090000000000000000000000000000c0000000000000000000000000002800000000000000000000000000140000000000000000000000000014000000000000000000000000002800000000000000000000000000a00000000000000000000000000500000000000000000000000000500000000000000000000000000a000000000000000000000000028000000000000000000000000140000000000000000000000001400000000000000000000000028000000000000000000000000a00000000000000000000000050000001000000000000000005000000100000000000000000a00000020000000000000000280000008000000000000000140000004000000000000000140000004000000000000000280000008000000000000000a0000002000000000000000500000010000000000000005000000100000000000000120000002000000000000003000000080000000000000140000004000000000000014000000400000000000002800000080000000000000a00000020000000000000900000010000000000000600000010000000000000a000000200000000000028000000800000000000140000004000000000002400000040000000000030000000800000000000a00000020000000000050000001000000000005000000200000000000a00000020000000000280000008000001000140000004000000800140000004000000800280000008000001000a0000004000000400500000010000002011000000100000021080000002000000418000000080000010300000008000000814000000400000082800000080000010a00000020000004500000010000002900000010000002a000000200000068000000800000540000004000002c00000040000038000000800000b00000020000054000001000006200000100000a20000080000284000018000141000006000140800005000280800009000a0100004201200400010844004000108300020002042800400080940020004034000800403800200080e0020002052006001210800c0304040060a080400d0840080198400200c7000100da0001037000020f20000b60800346040710c0407890082f800683904504f01149c40a2e8621263c047c314da78d6eb8faf31bdf47f7e3fbe3fbc7f71fd8fe8ff1fc7e3e3c71994
  have bits13 : b13 = encBits e13 := by decide +kernel
  have faith13 : ∀ x, maskBits b13 d13 x = true ↔ x ∈ forb 12 :=
    fun x => (bits_equiv e13 d13 b13 bits13 x).trans (p12.1 x)
  have checked13 := run_correct _ (forbid_window 12) (maskBits b13 d13) faith13 c13 (by decide +kernel)
  have p13 := profile_step 12 e13 d13 (by exact p12.1) (by decide +kernel)
    l13 165 (by exact checked13) (by decide +kernel)
  have result13 := complete 13 165 (by
    have first := p13.2.1 1 (by decide +kernel)
    rw [show 1 = 0 + 1 from rfl, pre_append] at first
    change [row 13 0] = [166] at first
    exact (List.cons.inj first).1) p13.2.2.2
  let e14 : List ℕ := e13 ++ prefixTotals l13
  let d14 : List (ℕ × ℕ) := (165, l13.length + 2) :: d13
  let c14 : List (ℕ × List ℕ) := [
      (203, [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202]), (2, [1]), (22, [1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]), (7, [1,3,4,5,6]), (10, [1,3,4,5,6,8,9]), (1, []), (3, []), (11, [4,5,6,8,9]), (5, [4]),
      (6, [4]), (9, [4,8]), (13, [4,8,12]), (4, []), (8, []), (14, [12]), (15, [12]), (12, []), (16, []),
      (25, [17,18,19,20,21,23,24]), (26, [17,18,19,20,21,23,24]), (17, []), (18, []), (19, []), (23, [20,21]), (24, [20,21]), (20, []), (21, []),
      (27, []), (28, []), (29, []), (31, [30]), (35, [30,32,33,34]), (30, []), (32, []), (33, []), (38, [34,36,37]),
      (40, [34,36,37,39]), (37, [34,36]), (39, [34,36]), (34, []), (36, []), (41, []), (42, []), (43, []), (44, []),
      (45, []), (46, []), (47, []), (50, [48,49]), (51, [48,49]), (49, [48]), (48, []), (52, []), (53, []),
      (54, []), (55, []), (56, []), (57, []), (59, [58]), (58, []), (60, []), (62, [61]), (61, []),
      (63, []), (64, []), (66, [65]), (67, [65]), (65, []), (68, []), (70, [69]), (71, [69]), (72, [69]),
      (73, [69]), (69, []), (74, []), (75, []), (76, []), (77, []), (78, []), (79, []), (80, []),
      (81, []), (82, []), (83, []), (84, []), (85, []), (86, []), (87, []), (88, []), (89, []),
      (90, []), (91, []), (92, []), (93, []), (94, []), (95, []), (96, []), (97, []), (98, []),
      (99, []), (101, [100]), (103, [100,102]), (100, []), (102, []), (104, []), (106, [105]), (105, []), (107, []),
      (109, [108]), (108, []), (110, []), (111, []), (112, []), (113, []), (114, []), (115, []), (116, []),
      (117, []), (118, []), (119, []), (120, []), (121, []), (122, []), (123, []), (124, []), (125, []),
      (126, []), (127, []), (128, []), (129, []), (130, []), (131, []), (132, []), (133, []), (134, []),
      (135, []), (136, []), (138, [137]), (137, []), (139, []), (140, []), (141, []), (142, []), (143, []),
      (144, []), (145, []), (146, []), (147, []), (148, []), (149, []), (150, []), (151, []), (152, []),
      (153, []), (154, []), (155, []), (156, []), (157, []), (158, []), (159, []), (160, []), (161, []),
      (162, []), (163, []), (164, []), (165, []), (166, []), (167, []), (168, []), (169, []), (170, []),
      (171, []), (172, []), (173, []), (174, []), (175, []), (176, []), (177, []), (178, []), (179, []),
      (180, []), (181, []), (182, []), (183, []), (184, []), (185, []), (186, []), (187, []), (188, []),
      (189, []), (190, []), (191, []), (192, []), (193, []), (194, []), (195, []), (196, []), (197, []),
      (198, []), (199, []), (200, []), (201, [])
  ]
  let l14 : List ℕ := c14.map Prod.fst
  let b14 : ℕ := 0x1000000000000000000000000000000000000000010000000000000000000000000000000000000000200000000000000000000000000000000000000008000000000000000000000000000000000000000400000000000000000000000000000000000000040000000000000000000000000000000000000008000000000000000000000000000000000000002000000000000000000000000000000000000001000000000000000000000000000000000000001000000000000000000000000000000000000002000000000000000000000000000000000000008000000000000000000000000000000000000040000000000000000000000000000000000000400000000000000000000000000000000000008000000000000000000000000000000000000200000000000000000000000000000000000020000000000000000000000000000000000008000000000000000000000000000000000000400000000000000000000000000000000000080000000000000000000000000000000000040000000000000000000000000000000000040000000000000000000000000000000000080000000000000000000000000000000000200000000000000000000000000000000001000000000000000000000000000000000010000000000000000000000000000000000200000000000000000000000000000000008000000000000000000000000000000000400000000000000000000000000000000040000000000000000000000000000000008000000000000000000000000000000002000000000000000000000000000000002000000000000000000000000000000001000000000000000000000000000000002000000008000000000000000000000008000000040000000000000000000000040000000140000000000000000000000400000001400000000000000000000008000000028000000000000000000000200000000a00000000000000000000010000000050000000000000000000001000000005000000000000000000000200000000a00000000000000000000080000000280000000000000000000040000000140000000000000000000040000000140000000000000000000080000000280000000000000000000200000000a00000000000000000001000000005000000000000000000010000000090000000000000000000200000000c0000000000000000000800000002800000000000000000040000000140000000000000000004000000014000000000000000000800000002800000000000000000200000000a00000000000000000100000000500000000000000000200000000500000000000000000200000000a000000000000000008000000028000000000000000040000000140000000000000000400000001400000000000000008000000028000000000000000400000000a00000000000000010000000050000001000000001000000005000000100000000200000000a00000020000000080000000280000008000000080000000140000004000000040000000140000004000000080000000280000008000000200000000a0000002000000100000000500000010000001000000005000000100000020000000120000002000000800000003000000080000040000000140000004000004000000014000000400000800000002800000080000200000000a00000020000400000000900000010001000000000600000010000800000000a000000200008000000028000000800040000000140000004000400000002400000040010000000030000000800200000000a00000020010000000050000001001000000005000000200200000000a00000020080000000280000008040001000140000004040000800140000004080000800280000008200001000a0000004100000400500000011000002011000000120000021080000002800000418000000180000010300000018000000814000000c00000082800000280000010a00000120000004500000110000002900000210000002a000008200000068000080800000540001004000002c00040040000038000200800000b00010020000054001001000006200200100000a20080080000284040018000141040006000140880005000280a00009000a050000420120240001084402400010830082000204284040008095002000403c000800413800200081e0020002072006001230800c0314040060e080400d88400801b8400201c7000101da00011370000a0f20010b60810346060710c84078d0083f800687904d04f4114dc40aae9621ae7c4c7cb17df78d6fb8fefb1fdf47f7e3fbe3fbc7f71fd8fe8ff1fc7e3e3c71994
  have bits14 : b14 = encBits e14 := by decide +kernel
  have faith14 : ∀ x, maskBits b14 d14 x = true ↔ x ∈ forb 13 :=
    fun x => (bits_equiv e14 d14 b14 bits14 x).trans (p13.1 x)
  have checked14 := run_correct _ (forbid_window 13) (maskBits b14 d14) faith14 c14 (by decide +kernel)
  have p14 := profile_step 13 e14 d14 (by exact p13.1) (by decide +kernel)
    l14 202 (by exact checked14) (by decide +kernel)
  have result14 := complete 14 202 (by
    have first := p14.2.1 1 (by decide +kernel)
    rw [show 1 = 0 + 1 from rfl, pre_append] at first
    change [row 14 0] = [203] at first
    exact (List.cons.inj first).1) p14.2.2.2
  let e15 : List ℕ := e14 ++ prefixTotals l14
  let d15 : List (ℕ × ℕ) := (202, l14.length + 2) :: d14
  let c15 : List (ℕ × List ℕ) := [
      (236, [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235]), (13, [1,2,3,4,5,6,7,8,9,10,11,12]), (20, [1,2,3,4,5,6,7,8,9,10,11,12,14,15,16,17,18,19]), (2, [1]), (1, []), (9, [3,4,5,6,7,8]), (7, [3,4,5,6]), (6, [3,4,5]), (3, []),
      (4, []), (11, [5,8,10]), (5, []), (10, [8]), (12, [8]), (8, []), (17, [14,15,16]), (23, [14,15,16,18,19,21,22]), (14, []),
      (15, []), (24, [16,18,19,21,22]), (16, []), (18, []), (19, []), (21, []), (25, [22]), (30, [22,26,27,28,29]), (22, []),
      (26, []), (27, []), (28, []), (35, [29,31,32,33,34]), (29, []), (31, []), (33, [32]), (38, [32,34,36,37]), (32, []),
      (34, []), (36, []), (37, []), (39, []), (40, []), (41, []), (42, []), (43, []), (44, []),
      (45, []), (46, []), (47, []), (48, []), (49, []), (51, [50]), (50, []), (56, [52,53,54,55]), (57, [52,53,54,55]),
      (52, []), (53, []), (54, []), (58, [55]), (55, []), (60, [59]), (59, []), (61, []), (62, []),
      (63, []), (64, []), (65, []), (66, []), (67, []), (68, []), (70, [69]), (69, []), (71, []),
      (72, []), (73, []), (74, []), (76, [75]), (75, []), (79, [77,78]), (77, []), (78, []), (81, [80]),
      (80, []), (83, [82]), (82, []), (84, []), (85, []), (86, []), (87, []), (88, []), (89, []),
      (90, []), (91, []), (92, []), (93, []), (94, []), (95, []), (96, []), (97, []), (98, []),
      (99, []), (100, []), (101, []), (102, []), (104, [103]), (103, []), (106, [105]), (105, []), (107, []),
      (108, []), (109, []), (110, []), (111, []), (112, []), (113, []), (114, []), (115, []), (116, []),
      (119, [117,118]), (120, [117,118]), (117, []), (118, []), (121, []), (122, []), (123, []), (124, []), (125, []),
      (126, []), (127, []), (128, []), (129, []), (130, []), (132, [131]), (131, []), (133, []), (134, []),
      (135, []), (137, [136]), (136, []), (138, []), (139, []), (140, []), (141, []), (143, [142]), (142, []),
      (144, []), (145, []), (146, []), (147, []), (148, []), (149, []), (150, []), (151, []), (152, []),
      (153, []), (154, []), (155, []), (156, []), (157, []), (158, []), (159, []), (160, []), (161, []),
      (162, []), (163, []), (164, []), (165, []), (166, []), (168, [167]), (167, []), (169, []), (170, []),
      (171, []), (172, []), (173, []), (174, []), (175, []), (176, []), (177, []), (178, []), (179, []),
      (180, []), (182, [181]), (184, [181,183]), (181, []), (183, []), (185, []), (186, []), (187, []), (188, []),
      (189, []), (190, []), (191, []), (192, []), (193, []), (194, []), (195, []), (196, []), (197, []),
      (198, []), (200, [199]), (199, []), (201, []), (202, []), (203, []), (204, []), (205, []), (206, []),
      (207, []), (208, []), (209, []), (210, []), (211, []), (212, []), (213, []), (214, []), (215, []),
      (216, []), (217, []), (218, []), (219, []), (220, []), (221, []), (222, []), (223, []), (224, []),
      (225, []), (226, []), (227, []), (228, []), (229, []), (230, []), (231, []), (232, []), (233, []),
      (234, [])
  ]
  let l15 : List ℕ := c15.map Prod.fst
  let b15 : ℕ := 0x10000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000080000000000000000000000000000000000000000000010000000000000000000000000000000000000000000004000000000000000000000000000000000000000000002000000000000000000000000000000000000000000002000000000000000000000000000000000000000000004000000000000000000000000000000000000000000010000000000000000000000000000000000000000000080000000000000000000000000000000000000000000800000000000000000000000000000000000000000010000000000000000000000000000000000000000000400000000000000000000000000000000000000000020000000000000000000000000000000000000000002000000000000000000000000000000000000000000400000000000000000000000000000000000000000100000000000000000000000000000000000000000080000000000000000000000000000000000000000080000000000000000000000000000000000000000100000000000000000000000000000000000000000400000000000000000000000000000000000000002000000001000000000000000000000000000000020000000010000000000000000000000000000000400000000200000000000000000000000000000010000000008000000000000000000000000000000800000000400000000000000000000000000000080000000040000000000000000000000000000010000000008000000000000000000000000000004000000002000000000000000000000000000002000000001000000000000000000000000000002000000001000000000000000000000000000004000000002000000000000000000000000000010000000008000000000000000000000000000080000000040000000000000000000000000000800000000400000000000000000000000000010000000008000000000000000000000000000400000000200000000000000000000000000020000000020000000000000000000000000002000000008000000000000000000000000000400000000400000000000000000000000000100000000080000000000000000000000000080000000040000000000000000000000000080000000040000000000000000000000000100000000080000000000000000000000000400000000200000000000000000000000002000000001000000000000000000000000020000000010000000000000000000000000400000000200000000000000000000000020000000008000000000000000000000000800000000400000000000000000000000080000000040000000000000000000000010000000008000000000000000000000004000000002000000000000000000000002000000002000000000000000000000002000000001000000000000000000000004000000002000000008000000000000010000000008000000040000000000000080000000040000000140000000000000800000000400000001400000000000010000000008000000028000000000000400000000200000000a00000000000020000000010000000050000000000002000000001000000005000000000000400000000200000000a00000000000100000000080000000280000000000080000000040000000140000000000080000000040000000140000000000100000000080000000280000000000400000000200000000a00000000002000000001000000005000000000020000000010000000090000000000400000000200000000c0000000001000000000800000002800000000080000000040000000140000000008000000004000000014000000001000000000800000002800000000400000000200000000a00000000400000000100000000500000000200000000200000000500000000400000000200000000a000000020000000008000000028000000080000000040000000140000000800000000400000001400000020000000008000000028000002000000000400000000a00000040000000010000000050000003000000001000000005000000500000000200000000a00000120000000080000000280000088000000080000000140000084000000040000000140000104000000080000000280000408000000200000000a0000202000000100000000500002010000001000000005000040100000020000000120001002000000800000003000080080000040000000140008004000004000000014001000400000800000002800400080000200000000a00200020000400000000900200010001000000000600400010000800000000a010000200008000000028080000800040000000140800004000400000002410000040010000000030400000800200000000a20000020010000000052000001001000000005400000200200000000b00000020080000000a80000008040001000540000004040000800540000004080000800a80000008200001002a0000004100000402500000011000002111000000120000023080000002800000498000000180000018300000018000001814000000c00000882800000280000210a00000120000204500000110000802900000210001002a000008200080068000080800800540001004010002c00040040400038000200820000b00010022000054001003000006200201100000a20080280000284040098000141040106000140880405000280a02009000a05020042012024400108440250001083008a00020428c0400080b5002000407c000800433800200083e00200020f2006001630800c0714040070e080400f88400805b8400221c7000301da00411372000a2f20012b608143460e0712c84178d0087f8006a7906d06f4154dd41bae9e25befc5f7cf1fdf78fefb8fefb1fdf47f7e3fbe3fbc7f71fd8fe8ff1fc7e3e3c71994
  have bits15 : b15 = encBits e15 := by decide +kernel
  have faith15 : ∀ x, maskBits b15 d15 x = true ↔ x ∈ forb 14 :=
    fun x => (bits_equiv e15 d15 b15 bits15 x).trans (p14.1 x)
  have checked15 := run_correct _ (forbid_window 14) (maskBits b15 d15) faith15 c15 (by decide +kernel)
  have p15 := profile_step 14 e15 d15 (by exact p14.1) (by decide +kernel)
    l15 235 (by exact checked15) (by decide +kernel)
  have result15 := complete 15 235 (by
    have first := p15.2.1 1 (by decide +kernel)
    rw [show 1 = 0 + 1 from rfl, pre_append] at first
    change [row 15 0] = [236] at first
    exact (List.cons.inj first).1) p15.2.2.2
  let e16 : List ℕ := e15 ++ prefixTotals l15
  let d16 : List (ℕ × ℕ) := (235, l15.length + 2) :: d15
  let c16 : List (ℕ × List ℕ) := [
      (282, [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281]), (21, [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]), (2, [1]), (8, [1,3,4,5,6,7]), (6, [1,3,4,5]), (3, [1]), (10, [1,4,5,7,9]), (4, [1]), (1, []),
      (7, [5]), (9, [5]), (14, [5,11,12,13]), (5, []), (16, [11,12,13,15]), (11, []), (12, []), (13, []), (15, []),
      (18, [17]), (19, [17]), (22, [17,20]), (17, []), (20, []), (23, []), (24, []), (25, []), (27, [26]),
      (26, []), (28, []), (29, []), (30, []), (36, [31,32,33,34,35]), (31, []), (32, []), (33, []), (37, [34,35]),
      (38, [34,35]), (40, [34,35,39]), (34, []), (35, []), (39, []), (41, []), (42, []), (44, [43]), (43, []),
      (46, [45]), (45, []), (47, []), (49, [48]), (48, []), (51, [50]), (50, []), (53, [52]), (52, []),
      (54, []), (55, []), (56, []), (57, []), (59, [58]), (58, []), (60, []), (61, []), (62, []),
      (63, []), (64, []), (65, []), (66, []), (68, [67]), (69, [67]), (67, []), (70, []), (71, []),
      (73, [72]), (72, []), (74, []), (75, []), (76, []), (77, []), (80, [78,79]), (79, [78]), (78, []),
      (81, []), (82, []), (83, []), (84, []), (85, []), (86, []), (87, []), (88, []), (89, []),
      (90, []), (91, []), (93, [92]), (92, []), (94, []), (95, []), (96, []), (97, []), (98, []),
      (99, []), (100, []), (101, []), (102, []), (103, []), (104, []), (106, [105]), (105, []), (107, []),
      (108, []), (110, [109]), (109, []), (111, []), (112, []), (113, []), (114, []), (116, [115]), (115, []),
      (117, []), (118, []), (119, []), (120, []), (121, []), (122, []), (123, []), (124, []), (125, []),
      (126, []), (127, []), (128, []), (129, []), (130, []), (131, []), (132, []), (133, []), (134, []),
      (136, [135]), (135, []), (137, []), (138, []), (139, []), (142, [140,141]), (143, [140,141]), (140, []), (141, []),
      (144, []), (145, []), (146, []), (147, []), (148, []), (149, []), (150, []), (151, []), (152, []),
      (153, []), (155, [154]), (154, []), (156, []), (157, []), (158, []), (160, [159]), (159, []), (161, []),
      (162, []), (163, []), (164, []), (166, [165]), (165, []), (167, []), (168, []), (169, []), (170, []),
      (171, []), (172, []), (173, []), (174, []), (175, []), (176, []), (177, []), (178, []), (179, []),
      (180, []), (181, []), (182, []), (183, []), (184, []), (185, []), (186, []), (187, []), (188, []),
      (189, []), (191, [190]), (190, []), (192, []), (193, []), (194, []), (195, []), (196, []), (197, []),
      (198, []), (199, []), (200, []), (201, []), (202, []), (203, []), (205, [204]), (207, [204,206]), (204, []),
      (206, []), (208, []), (209, []), (210, []), (211, []), (212, []), (213, []), (214, []), (215, []),
      (216, []), (217, []), (218, []), (219, []), (220, []), (221, []), (223, [222]), (222, []), (224, []),
      (225, []), (226, []), (227, []), (228, []), (229, []), (230, []), (231, []), (232, []), (233, []),
      (234, []), (235, []), (236, []), (237, []), (238, []), (239, []), (240, []), (241, []), (242, []),
      (243, []), (244, []), (245, []), (246, []), (247, []), (248, []), (249, []), (250, []), (251, []),
      (252, []), (253, []), (254, []), (255, []), (256, []), (258, [257]), (257, []), (259, []), (260, []),
      (261, []), (262, []), (263, []), (264, []), (265, []), (266, []), (267, []), (268, []), (269, []),
      (270, []), (271, []), (272, []), (273, []), (274, []), (275, []), (276, []), (277, []), (278, []),
      (279, []), (280, [])
  ]
  let l16 : List ℕ := c16.map Prod.fst
  let b16 : ℕ := 0x80000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000002000000010000000000000000000000000000000000000000010000000080000000000000000000000000000000000000000200000000800000000000000000000000000000000000000002000000010000000000000000000000000000000000000000080000000400000000000000000000000000000000000000004000000020000000000000000000000000000000000000000400000002000000000000000000000000000000000000000080000000400000000000000000000000000000000000000020000000100000000000000000000000000000000000000010000000080000000000000000000000000000000000000010000000080000000000000000000000000000000000000020000000100000000000000000000000000000000000000080000000400000000000000000000000000000000000000400000002000000000000000000000000000000000000004000000020000000000000000000000000000000000000080000000400000000000000000000000000000000000002000000010000000000000000000000000000000000000100000000800000000000000000000000000000000000020000000080000000000000000000000000000000000010000000010000000000000000000000000000000000001000000004000000000000000000000000000000000000400000002000000000000000000000000000000000000400000002000000000000000000000000000000000000800000004000000000000000000000000000000000002000000010000000000000000000000000000000000010000000080000000000000000000000000000000000100000000800000000000000000000000000000000002000000010000000000000000000000000000000000080000000400000000000000000000000000000000004000000020000000000000000000000000000000000400000002000000000000000000000000000000000080000000400000000000000000000000000000000020000000100000000000000000000000000000000010000000080000000000000000000000000000000020000000080000000000000000000000000000000020000000100000000000000000000000000000000080000000400000000000000000000000000000000400000002000000001000000000000000000000004000000020000000010000000000000000000000080000000400000000200000000000000000000002000000010000000008000000000000000000000100000000800000000400000000000000000000010000000080000000040000000000000000000002000000010000000008000000000000000000000800000004000000002000000000000000000000400000002000000001000000000000000000000400000002000000001000000000000000000000800000004000000002000000000000000000002000000010000000008000000000000000000010000000080000000040000000000000000000100000000800000000400000000000000000002000000010000000008000000000000000000080000000400000000200000000000000000004000000020000000020000000000000000000400000002000000008000000000000000000080000000400000000400000000000000000020000000100000000080000000000000000010000000080000000040000000000000000010000000080000000040000000000000000040000000100000000080000000000000000080000000400000000200000000000000000400000002000000001000000000000000004000000020000000010000000000000000080000000400000000200000000000000002000000020000000008000000000000000200000000800000000400000000000000010000000080000000040000000000000002000000010000000008000000000000000800000004000000002000000000000000400000002000000002000000000000000800000002000000001000000000000000800000004000000002000000008000002000000010000000008000000040000010000000080000000040000000140000100000000800000000400000001400002000000010000000008000000028000080000000400000000200000000a00004000000020000000010000000050000400000002000000001000000005000080000000400000000200000000a00020000000100000000080000000280010000000080000000040000000140040000000080000000040000000140200000000100000000080000000280200000000400000000200000000a00400000002000000001000000005004000000020000000010000000090080000000400000000200000000c0200000001000000000800000002810000000080000000040000000141000000008000000004000000014200000001000000000800000002880000000400000000200000000a40000000400000000100000000540000000200000000200000000580000000400000000200000000e0000000200000000080000000380000000800000000400000003400000008000000004000000034000000200000000080000000a8000002000000000400000004a00000040000000010000000450000003000000001000000085000000500000000200000020a00000120000000080000010280000088000000080000010140000084000000040000020140000104000000080000080280000408000000200000400a0000202000000100000400500002010000001000008005000040100000020000200120001002000000800010003000080080000040001000140008004000004000200014001000400000800080002800400080000200040000a00200020000400040000900200010001000100000600400010000800200000a010000200008020000028080000800040100000140800004000404000002410000040010200000030400000800204000000a20000020010800000052000001001080000005400000200220000000b00000020090000000a80000008050001000540000004060000800540000004180000800a80000008600001002a0000004500000402500000019000002111000000320000023080000012800000498000001180000018300000218000001814000080c00000882800040280000210a00080120000204500080110000802901000210001002a0400082000800690000808008005c000100401000ac00040040400078000200820000f00010022000154001003000026200201100010a20080280010284040098020141040106080140880405400280a0200d000a050200c2012024402108440250101083008a10020428c0600080b5012000407c100800433c00200087e00200021f2006001e30800c17140400f0e080401f88400905b8402221c7080301fa004113f2000a6f20032b60c143560e1712c85178f008ff8007a790ed86fc175dd63fbebe3fbefc7f7df1fdf78fefb8fefb1fdf47f7e3fbe3fbc7f71fd8fe8ff1fc7e3e3c71994
  have bits16 : b16 = encBits e16 := by decide +kernel
  have faith16 : ∀ x, maskBits b16 d16 x = true ↔ x ∈ forb 15 :=
    fun x => (bits_equiv e16 d16 b16 bits16 x).trans (p15.1 x)
  have checked16 := run_correct _ (forbid_window 15) (maskBits b16 d16) faith16 c16 (by decide +kernel)
  have p16 := profile_step 15 e16 d16 (by exact p15.1) (by decide +kernel)
    l16 281 (by exact checked16) (by decide +kernel)
  have result16 := complete 16 281 (by
    have first := p16.2.1 1 (by decide +kernel)
    rw [show 1 = 0 + 1 from rfl, pre_append] at first
    change [row 16 0] = [282] at first
    exact (List.cons.inj first).1) p16.2.2.2
  let e17 : List ℕ := e16 ++ prefixTotals l16
  let d17 : List (ℕ × ℕ) := (281, l16.length + 2) :: d16
  let c17 : List (ℕ × List ℕ) := [
      (321, [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,300,301,302,303,304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319,320]), (17, [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]), (10, [1,2,3,4,5,6,7,8,9]), (6, [1,2,3,4,5]), (5, [1,2,3,4]), (1, []), (9, [2,3,4,7,8]), (2, []), (3, []),
      (15, [4,7,8,11,12,13,14]), (4, []), (20, [7,8,11,12,13,14,16,18,19]), (7, []), (8, []), (13, [11,12]), (11, []), (18, [12,14,16]), (21, [12,14,16,19]),
      (12, []), (19, [14,16]), (24, [14,16,22,23]), (16, [14]), (14, []), (23, [22]), (22, []), (25, []), (27, [26]),
      (35, [26,28,29,30,31,32,33,34]), (29, [26,28]), (26, []), (31, [28,30]), (30, [28]), (28, []), (32, []), (34, [33]), (38, [33,36,37]),
      (36, [33]), (37, [33]), (33, []), (39, []), (40, []), (43, [41,42]), (47, [41,42,44,45,46]), (45, [41,42,44]), (44, [41,42]),
      (41, []), (42, []), (46, []), (48, []), (49, []), (52, [50,51]), (50, []), (51, []), (53, []),
      (54, []), (55, []), (56, []), (57, []), (58, []), (60, [59]), (59, []), (63, [61,62]), (61, []),
      (62, []), (64, []), (65, []), (66, []), (68, [67]), (67, []), (70, [69]), (69, []), (72, [71]),
      (71, []), (73, []), (74, []), (75, []), (78, [76,77]), (76, []), (79, [77]), (77, []), (80, []),
      (81, []), (82, []), (83, []), (85, [84]), (86, [84]), (84, []), (87, []), (88, []), (89, []),
      (90, []), (91, []), (92, []), (94, [93]), (96, [93,95]), (93, []), (95, []), (97, []), (98, []),
      (99, []), (100, []), (101, []), (102, []), (104, [103]), (103, []), (106, [105]), (105, []), (107, []),
      (108, []), (109, []), (110, []), (111, []), (112, []), (113, []), (114, []), (115, []), (116, []),
      (118, [117]), (119, [117]), (117, []), (120, []), (121, []), (123, [122]), (122, []), (124, []), (125, []),
      (126, []), (127, []), (128, []), (129, []), (130, []), (131, []), (132, []), (133, []), (134, []),
      (135, []), (136, []), (137, []), (138, []), (139, []), (140, []), (141, []), (142, []), (143, []),
      (144, []), (145, []), (146, []), (147, []), (149, [148]), (148, []), (150, []), (151, []), (152, []),
      (153, []), (155, [154]), (154, []), (156, []), (157, []), (158, []), (160, [159]), (162, [159,161]), (159, []),
      (161, []), (163, []), (165, [164]), (164, []), (166, []), (168, [167]), (167, []), (169, []), (170, []),
      (171, []), (172, []), (173, []), (174, []), (175, []), (176, []), (177, []), (178, []), (179, []),
      (180, []), (181, []), (182, []), (183, []), (184, []), (185, []), (186, []), (187, []), (188, []),
      (189, []), (190, []), (191, []), (192, []), (193, []), (194, []), (195, []), (197, [196]), (196, []),
      (198, []), (199, []), (200, []), (201, []), (202, []), (203, []), (204, []), (205, []), (206, []),
      (207, []), (208, []), (209, []), (210, []), (211, []), (212, []), (213, []), (214, []), (215, []),
      (216, []), (217, []), (218, []), (219, []), (220, []), (221, []), (222, []), (223, []), (224, []),
      (225, []), (226, []), (227, []), (228, []), (229, []), (230, []), (231, []), (232, []), (233, []),
      (234, []), (235, []), (236, []), (237, []), (238, []), (239, []), (240, []), (241, []), (242, []),
      (243, []), (244, []), (245, []), (246, []), (247, []), (248, []), (249, []), (250, []), (251, []),
      (252, []), (253, []), (254, []), (255, []), (256, []), (257, []), (258, []), (259, []), (261, [260]),
      (260, []), (262, []), (263, []), (264, []), (265, []), (266, []), (267, []), (268, []), (269, []),
      (270, []), (271, []), (272, []), (273, []), (274, []), (275, []), (276, []), (277, []), (278, []),
      (279, []), (280, []), (281, []), (282, []), (283, []), (284, []), (285, []), (286, []), (287, []),
      (288, []), (289, []), (290, []), (291, []), (292, []), (293, []), (294, []), (295, []), (296, []),
      (297, []), (298, []), (299, []), (300, []), (301, []), (302, []), (303, []), (304, []), (305, []),
      (306, []), (307, []), (308, []), (309, []), (310, []), (311, []), (312, []), (313, []), (314, []),
      (315, []), (316, []), (317, []), (318, []), (319, [])
  ]
  let l17 : List ℕ := c17.map Prod.fst
  let b17 : ℕ := 0x40000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000020000000000080000000000000000000000000000000000000000000000800000000002000000000000000000000000000000000000000000000040000000000100000000000000000000000000000000000000000000004000000000010000000000000000000000000000000000000000000000800000000002000000000000000000000000000000000000000000000200000000000800000000000000000000000000000000000000000000100000000000400000000000000000000000000000000000000000000100000000000400000000000000000000000000000000000000000000200000000000800000000000000000000000000000000000000000000800000000002000000000000000000000000000000000000000000004000000000010000000000000000000000000000000000000000000040000000000100000000000000000000000000000000000000000001000000000002000000000000000000000000000000000000000000020000000000080000000000000000000000000000000000000000001000000000004000000000000000000000000000000000000000000100000000000400000000000000000000000000000000000000000020000000000080000000000000000000000000000000000000000008000000000020000000000000000000000000000000000000000004000000000010000000000000000000000000000000000000000004000000000010000000000000000000000000000000000000000008000000000020000000000000000000000000000000000000000020000000000080000000000000000000000000000000000000000100000000000400000000000000000000000000000000000000001000000000004000000000000000000000000000000000000000020000000000080000000000000000000000000000000000000000800000000002000000000000000000000000000000000000000040000000000100000000000000000000000000000000000000004000000000010000000000000000000000000000000000000001000000000002000000000000000000000000000000000000001000000000000800000000000000000000000000000000000000200000000000400000000000000000000000000000000000000100000000000400000000000000000000000000000000000000200000000000800000000000000000000000000000000000000800000000002000000010000000000000000000000000000004000000000010000000080000000000000000000000000000040000000000200000000800000000000000000000000000000800000000002000000010000000000000000000000000000020000000000080000000400000000000000000000000000001000000000004000000020000000000000000000000000000100000000000400000002000000000000000000000000000020000000000080000000400000000000000000000000000008000000000020000000100000000000000000000000000004000000000010000000080000000000000000000000000004000000000010000000080000000000000000000000000010000000000020000000100000000000000000000000000020000000000080000000400000000000000000000000000100000000000400000002000000000000000000000000001000000000004000000020000000000000000000000000020000000000080000000400000000000000000000000000800000000002000000010000000000000000000000000040000000000100000000800000000000000000000000004000000000020000000080000000000000000000000000800000000010000000010000000000000000000000000200000000001000000004000000000000000000000000100000000000400000002000000000000000000000000100000000000400000002000000000000000000000000200000000000800000004000000000000000000000000800000000002000000010000000000000000000000004000000000010000000080000000000000000000000040000000000100000000800000000000000000000000800000000002000000010000000000000000000000020000000000080000000400000000000000000000001000000000004000000020000000000000000000000100000000000400000002000000000000000000000020000000000080000000400000000000000000000008000000000020000000100000000000000000000004000000000010000000080000000000000000000004000000000020000000080000000000000000000008000000000020000000100000000000000000000040000000000080000000400000000000000000000100000000000400000002000000001000000000001000000000004000000020000000010000000000020000000000080000000400000000200000000000800000000002000000010000000008000000000040000000000100000000800000000400000000008000000000010000000080000000040000000000800000000002000000010000000008000000000200000000000800000004000000002000000000100000000000400000002000000001000000000100000000000400000002000000001000000000400000000000800000004000000002000000000800000000002000000010000000008000000004000000000010000000080000000040000000040000000000100000000800000000400000000800000000002000000010000000008000000020000000000080000000400000000200000001000000000004000000020000000020000000100000000000400000002000000008000000020000000000080000000400000000400000008000000000020000000100000000080000004000000000010000000080000000040000004000000000010000000080000000040000020000000000040000000100000000080000200000000000080000000400000000200000400000000000400000002000000001000001000000000004000000020000000010000020000000000080000000400000000200000800000000002000000020000000008000040000000000200000000800000000400008000000000010000000080000000040000800000000002000000010000000008000200000000000800000004000000002000100000000000400000002000000002000100000000000800000002000000001000200000000000800000004000000002000800008000002000000010000000008004000040000010000000080000000040040000140000100000000800000000400800001400002000000010000000008020000028000080000000400000000201000000a00004000000020000000010100000050000400000002000000001020000005000080000000400000000208000000a000200000001000000000840000002800100000000800000000440000001400400000000800000000480000001402000000001000000000a0000000280200000000400000000300000000a00400000002000000003000000005004000000020000000030000000090080000000400000000a00000000c0200000001000000004800000002810000000080000000440000000141000000008000000084000000014200000001000000040800000002880000000400000010200000000a40000000400000010100000000540000000200000020200000000580000000400000100200000000e0000000200000040080000000380000000800000400400000003400000008000008004000000034000000200000200080000000a8000002000001000400000004a00000040000100010000000450000003000020001000000085000000500008000200000020a00000120004000080000010280000088004000080000010140000084008000040000020140000104020000080000080280000408200000200000400a0000202100000100000400500002012000001000008005000040180000020000200120001006000000800010003000080480000040001000140008084000004000200014001020400000800080002800410080000200040000a00210020000400040000900220010001000100000600480010000800200000a014000200008020000028180000800040100000142800004000404000002430000040010200000031400000800204000000b2000002001080000007200000100108000000d400000200220000008b00000020090000004a80000008050001008540000004060000820540000004180000c00a80000008600003002a0000004500002402500000019000082111000000320004023080000012800400498000001180080018300000218020001814000080c10000882800040290000210a00080160000204500080190000802901000610001002a0400482000800690008808008005c002100401000ac02040040400078100200820000f4001002200015c00100300002e200201100014a20080280018284040098060141040106180140880407400280a0202d000a050208c2012024442108440258101083018a10020468c0600080f5012000417c1008004b3c00200487e00204021f200e001e30808c17140600f0e090401f89400905f8402229c7080701fa044113fa000aef20432b61c143760e1f12d851f8f809ff810fa7b0fdb7fc5f7dfe3fbefe3fbefc7f7df1fdf78fefb8fefb1fdf47f7e3fbe3fbc7f71fd8fe8ff1fc7e3e3c71994
  have bits17 : b17 = encBits e17 := by decide +kernel
  have faith17 : ∀ x, maskBits b17 d17 x = true ↔ x ∈ forb 16 :=
    fun x => (bits_equiv e17 d17 b17 bits17 x).trans (p16.1 x)
  have checked17 := run_correct _ (forbid_window 16) (maskBits b17 d17) faith17 c17 (by decide +kernel)
  have p17 := profile_step 16 e17 d17 (by exact p16.1) (by decide +kernel)
    l17 320 (by exact checked17) (by decide +kernel)
  have result17 := complete 17 320 (by
    have first := p17.2.1 1 (by decide +kernel)
    rw [show 1 = 0 + 1 from rfl, pre_append] at first
    change [row 17 0] = [321] at first
    exact (List.cons.inj first).1) p17.2.2.2
  let e18 : List ℕ := e17 ++ prefixTotals l17
  let d18 : List (ℕ × ℕ) := (320, l17.length + 2) :: d17
  let c18 : List (ℕ × List ℕ) := [
      (370, [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,300,301,302,303,304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319,320,321,322,323,324,325,326,327,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,343,344,345,346,347,348,349,350,351,352,353,354,355,356,357,358,359,360,361,362,363,364,365,366,367,368,369]), (3, [1,2]), (2, [1]), (17, [1,4,5,6,7,8,9,10,11,12,13,14,15,16]), (5, [1,4]), (1, []), (16, [4,6,7,8,9,10,11,12,13,14,15]), (7, [4,6]), (9, [4,6,8]),
      (12, [4,6,8,10,11]), (6, [4]), (11, [4,8,10]), (10, [4,8]), (4, []), (15, [8,13,14]), (13, [8]), (19, [8,14,18]), (14, [8]),
      (8, []), (21, [18,20]), (20, [18]), (22, [18]), (18, []), (25, [23,24]), (27, [23,24,26]), (34, [23,24,26,28,29,30,31,32,33]), (26, [23,24]),
      (23, []), (28, [24]), (29, [24]), (24, []), (30, []), (31, []), (32, []), (33, []), (35, []),
      (38, [36,37]), (36, []), (37, []), (39, []), (40, []), (42, [41]), (47, [41,43,44,45,46]), (43, [41]), (44, [41]),
      (45, [41]), (41, []), (46, []), (49, [48]), (52, [48,50,51]), (48, []), (50, []), (51, []), (54, [53]),
      (53, []), (55, []), (57, [56]), (58, [56]), (56, []), (59, []), (60, []), (61, []), (62, []),
      (64, [63]), (63, []), (65, []), (68, [66,67]), (66, []), (67, []), (69, []), (70, []), (72, [71]),
      (71, []), (74, [73]), (73, []), (75, []), (76, []), (77, []), (79, [78]), (78, []), (80, []),
      (81, []), (83, [82]), (82, []), (84, []), (85, []), (86, []), (88, [87]), (87, []), (89, []),
      (91, [90]), (90, []), (92, []), (93, []), (95, [94]), (94, []), (96, []), (97, []), (98, []),
      (99, []), (100, []), (101, []), (102, []), (103, []), (104, []), (105, []), (106, []), (107, []),
      (108, []), (109, []), (110, []), (111, []), (112, []), (113, []), (114, []), (115, []), (116, []),
      (117, []), (118, []), (119, []), (120, []), (121, []), (125, [122,123,124]), (122, []), (123, []), (124, []),
      (126, []), (127, []), (128, []), (129, []), (130, []), (132, [131]), (131, []), (134, [133]), (133, []),
      (135, []), (136, []), (137, []), (138, []), (139, []), (140, []), (141, []), (142, []), (143, []),
      (144, []), (145, []), (147, [146]), (146, []), (148, []), (149, []), (150, []), (151, []), (152, []),
      (153, []), (154, []), (156, [155]), (155, []), (157, []), (158, []), (159, []), (160, []), (161, []),
      (162, []), (163, []), (164, []), (166, [165]), (167, [165]), (165, []), (168, []), (169, []), (170, []),
      (171, []), (172, []), (173, []), (174, []), (175, []), (176, []), (177, []), (178, []), (179, []),
      (180, []), (181, []), (182, []), (183, []), (186, [184,185]), (187, [184,185]), (184, []), (185, []), (188, []),
      (189, []), (190, []), (191, []), (192, []), (193, []), (194, []), (195, []), (196, []), (197, []),
      (199, [198]), (198, []), (200, []), (201, []), (202, []), (204, [203]), (203, []), (205, []), (206, []),
      (207, []), (208, []), (210, [209]), (209, []), (211, []), (212, []), (213, []), (214, []), (215, []),
      (216, []), (217, []), (218, []), (219, []), (220, []), (221, []), (222, []), (223, []), (224, []),
      (225, []), (226, []), (227, []), (228, []), (229, []), (230, []), (231, []), (232, []), (233, []),
      (235, [234]), (234, []), (236, []), (237, []), (238, []), (239, []), (240, []), (241, []), (242, []),
      (243, []), (244, []), (245, []), (246, []), (247, []), (249, [248]), (251, [248,250]), (248, []), (250, []),
      (252, []), (253, []), (254, []), (255, []), (256, []), (257, []), (258, []), (259, []), (260, []),
      (261, []), (262, []), (263, []), (264, []), (265, []), (267, [266]), (266, []), (268, []), (269, []),
      (270, []), (271, []), (272, []), (273, []), (274, []), (275, []), (276, []), (277, []), (278, []),
      (279, []), (280, []), (281, []), (282, []), (283, []), (284, []), (285, []), (286, []), (287, []),
      (288, []), (289, []), (290, []), (291, []), (292, []), (293, []), (294, []), (295, []), (296, []),
      (297, []), (298, []), (299, []), (300, []), (302, [301]), (301, []), (303, []), (304, []), (305, []),
      (306, []), (307, []), (308, []), (309, []), (310, []), (311, []), (312, []), (313, []), (314, []),
      (315, []), (316, []), (317, []), (318, []), (319, []), (320, []), (321, []), (322, []), (323, []),
      (325, [324]), (324, []), (326, []), (327, []), (328, []), (329, []), (330, []), (331, []), (332, []),
      (333, []), (334, []), (335, []), (336, []), (337, []), (338, []), (339, []), (340, []), (341, []),
      (342, []), (343, []), (344, []), (345, []), (346, []), (347, []), (348, []), (349, []), (350, []),
      (351, []), (352, []), (353, []), (354, []), (355, []), (356, []), (357, []), (358, []), (359, []),
      (360, []), (361, []), (362, []), (363, []), (364, []), (365, []), (366, []), (367, []), (368, [])
  ]
  let l18 : List ℕ := c18.map Prod.fst
  let b18 : ℕ := 0x200000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000200000000040000000000000000000000000000000000000000000000000000000000020000000004000000000000000000000000000000000000000000000000000000000004000000000800000000000000000000000000000000000000000000000000000000001000000000200000000000000000000000000000000000000000000000000000000000800000000100000000000000000000000000000000000000000000000000000000000800000000100000000000000000000000000000000000000000000000000000000001000000000200000000000000000000000000000000000000000000000000000000004000000000800000000000000000000000000000000000000000000000000000000020000000004000000000000000000000000000000000000000000000000000000000200000000040000000000000000000000000000000000000000000000000000000004000000000800000000000000000000000000000000000000000000000000000000100000000020000000000000000000000000000000000000000000000000000000008000000001000000000000000000000000000000000000000000000000000000000800000000100000000000000000000000000000000000000000000000000000000100000000020000000000000000000000000000000000000000000000000000000040000000008000000000000000000000000000000000000000000000000000000020000000004000000000000000000000000000000000000000000000000000000020000000004000000000000000000000000000000000000000000000000000000040000000008000000000000000000000000000000000000000000000000000000100000000020000000000000000000000000000000000000000000000000000001000000000100000000000000000000000000000000000000000000000000000008000000001000000000000000000000000000000000000000000000000000000100000000020000000000000000000000000000000000000000000000000000004000000001000000000000000000000000000000000000000000000000000000200000000040000000000000000000000000000000000000000000000000000020000000004000000000000000000000000000000000000000000000000000004000000000800000000000000000000000000000000000000000000000000001000000000200000000000000000000000000000000000000000000000000000800000000100000000000000000000000000000000000000000000000000000800000000100000000000000000000000000000000000000000000000000001000000000200000000000000000000000000000000000000000000000000004000000000800000000000000000000000000000000000000000000000000020000000004000000000000000000000000000000000000000000000000000200000000040000000000000000000000000000000000000000000000000004000000000800000000000000000000000000000000000000000000000000100000000020000000000000000000000000000000000000000000000000008000000001000000000000000000000000000000000000000000000000000800000000100000000000000000000000000000000000000000000000000100000000020000000000000000000000000000000000000000000000000040000000008000000000000000000000000000000000000000000000000020000000004000000000000000000000000000000000000000000000000020000000004000000000000000000000000000000000000000000000000040000000008000000000000000000000000000000000000000000000000100000000020000000000000000000000000000000000000000000000000800000000100000000000000000000000000000000000000000000000008000000001000000000000000000000000000000000000000000000000100000000020000000000080000000000000000000000000000000000004000000000800000000002000000000000000000000000000000000000200000000040000000000100000000000000000000000000000000000020000000004000000000010000000000000000000000000000000000004000000000800000000002000000000000000000000000000000000001000000000200000000000800000000000000000000000000000000000800000000100000000000400000000000000000000000000000000000800000000100000000000400000000000000000000000000000000001000000000200000000000800000000000000000000000000000000004000000000800000000002000000000000000000000000000000000020000000004000000000010000000000000000000000000000000000200000000040000000000100000000000000000000000000000000004000000001000000000002000000000000000000000000000000000100000000020000000000080000000000000000000000000000000008000000001000000000004000000000000000000000000000000000800000000100000000000400000000000000000000000000000000100000000020000000000080000000000000000000000000000000040000000008000000000020000000000000000000000000000000020000000004000000000010000000000000000000000000000000020000000004000000000010000000000000000000000000000000040000000008000000000020000000000000000000000000000000100000000020000000000080000000000000000000000000000000800000000100000000000400000000000000000000000000000008000000001000000000004000000000000000000000000000000100000000020000000000080000000000000000000000000000004000000000800000000002000000000000000000000000000000200000000040000000000100000000000000000000000000000020000000004000000000010000000000000000000000000000004000000001000000000002000000000000000000000000000001000000001000000000000800000000000000000000000000000800000000200000000000400000000000000000000000000000800000000100000000000400000000000000000000000000001000000000200000000000800000000000000000000000000004000000000800000000002000000010000000000000000000020000000004000000000010000000080000000000000000000200000000040000000000200000000800000000000000000004000000000800000000002000000010000000000000000000100000000020000000000080000000400000000000000000010000000001000000000004000000020000000000000000000800000000100000000000400000002000000000000000000100000000020000000000080000000400000000000000000040000000008000000000020000000100000000000000000020000000004000000000010000000080000000000000000020000000004000000000010000000080000000000000000040000000010000000000020000000100000000000000000100000000020000000000080000000400000000000000000800000000100000000000400000002000000000000000008000000001000000000004000000020000000000000000100000000020000000000080000000400000000000000004000000000800000000002000000010000000000000000200000000040000000000100000000800000000000000020000000004000000000020000000080000000000000004000000000800000000010000000010000000000000001000000000200000000001000000004000000000000000800000000100000000000400000002000000000000000800000000100000000000400000002000000000000001000000000200000000000800000004000000000000004000000000800000000002000000010000000000000020000000004000000000010000000080000000000000200000000040000000000100000000800000000000004000000000800000000002000000010000000000000100000000020000000000080000000400000000000008000000001000000000004000000020000000000000800000000100000000000400000002000000000000100000000020000000000080000000400000000000040000000008000000000020000000100000000000020000000004000000000010000000080000000000040000000004000000000020000000080000000000040000000008000000000020000000100000000000100000000040000000000080000000400000000001000000000100000000000400000002000000001008000000001000000000004000000020000000010100000000020000000000080000000400000000208000000000800000000002000000010000000009000000000040000000000100000000800000000440000000008000000000010000000080000000044000000000800000000002000000010000000009000000000200000000000800000004000000002800000000100000000000400000002000000001800000000100000000000400000002000000003000000000400000000000800000004000000006000000000800000000002000000010000000028000000004000000000010000000080000000240000000040000000000100000000800000004400000000800000000002000000010000000108000000020000000000080000000400000010200000001000000000004000000020000000820000000100000000000400000002000000108000000020000000000080000000400000040400000008000000000020000000100000020080000004000000000010000000080000020040000004000000000010000000080000040040000020000000000040000000100000100080000200000000000080000000400000800200000400000000000400000002000008001000001000000000004000000020000100010000020000000000080000000400004000200000800000000002000000020000200008000040000000000200000000800020000400008000000000010000000080004000040000800000000002000000010001000008000200000000000800000004000800002000100000000000400000002000800002000100000000000800000002001000001000200000000000800000004004000002000800008000002000000010020000008004000040000010000000080200000040040000140000100000000804000000400800001400002000000010100000008020000028000080000000408000000201000000a00004000000020800000010100000050000400000002200000001020000005000080000000440000000208000000a000200000001200000000840000002800100000000a00000000440000001400400000001800000000480000001402000000003000000000a0000000280200000000c00000000300000000a0040000000a000000003000000005004000000120000000030000000090080000004400000000a00000000c0200000021000000004800000002810000002080000000440000000141000000408000000084000000014200000101000000040800000002880000080400000010200000000a40000080400000010100000000540000100200000020200000000580000800400000100200000000e0000200200000040080000000380004000800000400400000003400040008000008004000000034001000200000200080000000a8008002000001000400000004a00800040000100010000000450100003000020001000000085040000500008000200000020a200001200040000800000102c0000088004000080000010340000084008000040000020340000104020000080000080a80000408200000200000408a00002021000001000004105000020120000010000084050000401800000200002201200010060000008000120030000804800000400014001400080840000040006000140010204000008001800028004100800002000c0000a00210020000400140000900220010001000500000600480010000802200000a014000200008220000028180000800050100000142800004000604000002430000040030200000031400000800a04000000b2000002011080000007200000104108000000d400000220220000008b00000060090000004a80000048050001008540000204060000820540000804180000c00a80010008600003002a0010004500002402500400019000082111020000320004023082000012800400498800001180080018700000218020001894000080c10000982800040290000310a00080160000604500080190002802901000610021002a0400482040800690008809008005c002100c01000ac02041040400078100600820000f4005002200015c02100300002e220201100014aa008028001a28404009816014104010718014088040f400280a0203d000a05020ac201202446210844025c101083038a10020478c0600081f5012000457c1008014b3c00210487e01204021f600e001eb0808c37140601f0e090403f89400d05f8422229cf080711fa444153fa004aef2843ab61c543770e3f13d953f8f82bff85afbff1fdf7fc7f7dfe3fbefe3fbefc7f7df1fdf78fefb8fefb1fdf47f7e3fbe3fbc7f71fd8fe8ff1fc7e3e3c71994
  have bits18 : b18 = encBits e18 := by decide +kernel
  have faith18 : ∀ x, maskBits b18 d18 x = true ↔ x ∈ forb 17 :=
    fun x => (bits_equiv e18 d18 b18 bits18 x).trans (p17.1 x)
  have checked18 := run_correct _ (forbid_window 17) (maskBits b18 d18) faith18 c18 (by decide +kernel)
  have p18 := profile_step 17 e18 d18 (by exact p17.1) (by decide +kernel)
    l18 369 (by exact checked18) (by decide +kernel)
  have result18 := complete 18 369 (by
    have first := p18.2.1 1 (by decide +kernel)
    rw [show 1 = 0 + 1 from rfl, pre_append] at first
    change [row 18 0] = [370] at first
    exact (List.cons.inj first).1) p18.2.2.2
  let e19 : List ℕ := e18 ++ prefixTotals l18
  let d19 : List (ℕ × ℕ) := (369, l18.length + 2) :: d18
  let c19 : List (ℕ × List ℕ) := [
      (394, [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,300,301,302,303,304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319,320,321,322,323,324,325,326,327,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,343,344,345,346,347,348,349,350,351,352,353,354,355,356,357,358,359,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,391,392,393]), (1, []), (20, [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]), (2, []), (5, [3,4]), (9, [3,4,6,7,8]), (12, [3,4,6,7,8,10,11]), (7, [3,4,6]), (21, [3,4,6,8,10,11,13,14,15,16,17,18,19]),
      (6, [3,4]), (13, [3,4,8,10,11]), (10, [3,4,8]), (4, [3]), (3, []), (14, [8,11]), (8, []), (18, [11,15,16,17]), (17, [11,15,16]),
      (11, []), (15, []), (16, []), (19, []), (24, [22,23]), (27, [22,23,25,26]), (34, [22,23,25,26,28,29,30,31,32,33]), (28, [22,23,25,26]), (31, [22,23,25,26,29,30]),
      (23, [22]), (25, [22]), (30, [22,26,29]), (33, [22,26,29,32]), (26, [22]), (22, []), (29, []), (38, [32,35,36,37]), (35, [32]),
      (37, [32,36]), (36, [32]), (32, []), (42, [39,40,41]), (39, []), (40, []), (43, [41]), (41, []), (44, []),
      (49, [45,46,47,48]), (45, []), (47, [46]), (46, []), (48, []), (50, []), (51, []), (52, []), (53, []),
      (54, []), (55, []), (56, []), (57, []), (58, []), (59, []), (60, []), (61, []), (62, []),
      (63, []), (64, []), (65, []), (66, []), (68, [67]), (67, []), (69, []), (70, []), (71, []),
      (73, [72]), (72, []), (75, [74]), (74, []), (78, [76,77]), (76, []), (77, []), (80, [79]), (79, []),
      (81, []), (82, []), (83, []), (84, []), (85, []), (89, [86,87,88]), (86, []), (87, []), (88, []),
      (90, []), (91, []), (92, []), (93, []), (95, [94]), (94, []), (97, [96]), (96, []), (98, []),
      (99, []), (101, [100]), (100, []), (102, []), (103, []), (104, []), (105, []), (106, []), (107, []),
      (108, []), (109, []), (110, []), (112, [111]), (111, []), (113, []), (114, []), (115, []), (116, []),
      (117, []), (118, []), (119, []), (120, []), (121, []), (122, []), (123, []), (124, []), (125, []),
      (126, []), (127, []), (128, []), (129, []), (133, [130,131,132]), (130, []), (131, []), (132, []), (134, []),
      (135, []), (136, []), (137, []), (138, []), (140, [139]), (139, []), (141, []), (142, []), (143, []),
      (144, []), (145, []), (146, []), (147, []), (148, []), (149, []), (150, []), (151, []), (152, []),
      (153, []), (155, [154]), (154, []), (156, []), (158, [157]), (157, []), (159, []), (160, []), (161, []),
      (162, []), (164, [163]), (163, []), (165, []), (166, []), (167, []), (168, []), (169, []), (170, []),
      (171, []), (172, []), (174, [173]), (173, []), (175, []), (176, []), (177, []), (178, []), (179, []),
      (180, []), (181, []), (182, []), (183, []), (184, []), (185, []), (186, []), (187, []), (188, []),
      (189, []), (191, [190]), (190, []), (192, []), (193, []), (194, []), (195, []), (198, [196,197]), (199, [196,197]),
      (196, []), (197, []), (200, []), (201, []), (202, []), (203, []), (204, []), (205, []), (206, []),
      (207, []), (208, []), (209, []), (211, [210]), (210, []), (212, []), (213, []), (214, []), (216, [215]),
      (215, []), (217, []), (218, []), (219, []), (220, []), (222, [221]), (221, []), (223, []), (224, []),
      (225, []), (226, []), (227, []), (228, []), (229, []), (230, []), (231, []), (232, []), (233, []),
      (234, []), (235, []), (236, []), (237, []), (238, []), (239, []), (240, []), (241, []), (242, []),
      (243, []), (244, []), (245, []), (247, [246]), (246, []), (248, []), (249, []), (250, []), (251, []),
      (252, []), (253, []), (254, []), (255, []), (256, []), (257, []), (258, []), (259, []), (261, [260]),
      (263, [260,262]), (260, []), (262, []), (264, []), (265, []), (266, []), (267, []), (268, []), (269, []),
      (270, []), (271, []), (272, []), (273, []), (274, []), (275, []), (276, []), (277, []), (279, [278]),
      (278, []), (280, []), (281, []), (282, []), (283, []), (284, []), (285, []), (286, []), (287, []),
      (288, []), (289, []), (290, []), (291, []), (292, []), (293, []), (294, []), (295, []), (296, []),
      (297, []), (298, []), (299, []), (300, []), (301, []), (302, []), (303, []), (304, []), (305, []),
      (306, []), (307, []), (308, []), (309, []), (310, []), (311, []), (312, []), (314, [313]), (313, []),
      (315, []), (316, []), (317, []), (318, []), (319, []), (320, []), (321, []), (322, []), (323, []),
      (324, []), (325, []), (326, []), (327, []), (328, []), (329, []), (330, []), (331, []), (332, []),
      (333, []), (334, []), (335, []), (337, [336]), (336, []), (338, []), (339, []), (340, []), (341, []),
      (342, []), (343, []), (344, []), (345, []), (346, []), (347, []), (348, []), (349, []), (350, []),
      (351, []), (352, []), (353, []), (354, []), (355, []), (356, []), (357, []), (358, []), (359, []),
      (360, []), (361, []), (362, []), (363, []), (364, []), (365, []), (366, []), (367, []), (368, []),
      (369, []), (370, []), (371, []), (372, []), (373, []), (374, []), (375, []), (376, []), (377, []),
      (378, []), (379, []), (381, [380]), (380, []), (382, []), (383, []), (384, []), (385, []), (386, []),
      (387, []), (388, []), (389, []), (390, []), (391, []), (392, [])
  ]
  let l19 : List ℕ := c19.map Prod.fst
  let b19 : ℕ := 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000004000000000002000000000000000000000000000000000000000000000000000000000000000000080000000000040000000000000000000000000000000000000000000000000000000000000000002000000000001000000000000000000000000000000000000000000000000000000000000000000100000000000080000000000000000000000000000000000000000000000000000000000000000010000000000008000000000000000000000000000000000000000000000000000000000000000002000000000001000000000000000000000000000000000000000000000000000000000000000000800000000000400000000000000000000000000000000000000000000000000000000000000000400000000000200000000000000000000000000000000000000000000000000000000000000000400000000000200000000000000000000000000000000000000000000000000000000000000000800000000000400000000000000000000000000000000000000000000000000000000000000002000000000001000000000000000000000000000000000000000000000000000000000000000010000000000008000000000000000000000000000000000000000000000000000000000000000100000000000080000000000000000000000000000000000000000000000000000000000000002000000000001000000000000000000000000000000000000000000000000000000000000000080000000000040000000000000000000000000000000000000000000000000000000000000004000000000002000000000000000000000000000000000000000000000000000000000000000400000000000200000000000000000000000000000000000000000000000000000000000000080000000000040000000000000000000000000000000000000000000000000000000000000040000000000010000000000000000000000000000000000000000000000000000000000000010000000000008000000000000000000000000000000000000000000000000000000000000010000000000008000000000000000000000000000000000000000000000000000000000000020000000000010000000000000000000000000000000000000000000000000000000000000080000000000040000000000000000000000000000000000000000000000000000000000000400000000000200000000000000000000000000000000000000000000000000000000000004000000000002000000000000000000000000000000000000000000000000000000000000080000000000040000000000000000000000000000000000000000000000000000000000002000000000001000000000000000000000000000000000000000000000000000000000000100000000000080000000000000000000000000000000000000000000000000000000000010000000000008000000000000000000000000000000000000000000000000000000000002000000000001000000000000000000000000000000000000000000000000000000000000800000000000400000000000000000000000000000000000000000000000000000000000400000000000200000000000000000000000000000000000000000000000000000000000400000000000200000000000000000000000000000000000000000000000000000000000800000000000400000000000000000000000000000000000000000000000000000000002000000000001000000000000000000000000000000000000000000000000000000000010000000000008000000000000000000000000000000000000000000000000000000000100000000000080000000000000000000000000000000000000000000000000000000002000000000001000000000000000000000000000000000000000000000000000000000080000000000040000000000000000000000000000000000000000000000000000000004000000000002000000000400000000000000000000000000000000000000000000000400000000000200000000040000000000000000000000000000000000000000000000080000000000040000000008000000000000000000000000000000000000000000000020000000000010000000002000000000000000000000000000000000000000000000010000000000008000000001000000000000000000000000000000000000000000000010000000000008000000001000000000000000000000000000000000000000000000020000000000010000000002000000000000000000000000000000000000000000000080000000000040000000008000000000000000000000000000000000000000000000400000000000200000000040000000000000000000000000000000000000000000004000000000002000000000400000000000000000000000000000000000000000000080000000000040000000008000000000000000000000000000000000000000000002000000000001000000000200000000000000000000000000000000000000000000100000000000080000000010000000000000000000000000000000000000000000010000000000008000000001000000000000000000000000000000000000000000004000000000001000000000200000000000000000000000000000000000000000000800000000000400000000080000000000000000000000000000000000000000000400000000000200000000040000000000000000000000000000000000000000000400000000000200000000040000000000000000000000000000000000000000000800000000000400000000080000000000000000000000000000000000000000002000000000001000000000200000000000000000000000000000000000000000010000000000010000000001000000000000000000000000000000000000000000100000000000080000000010000000000000000000000000000000000000000002000000000001000000000200000000000000000000000000000000000000000080000000000040000000010000000000000000000000000000000000000000004000000000002000000000400000000000000000000000000000000000000000400000000000200000000040000000000000000000000000000000000000000080000000000040000000008000000000000000000000000000000000000000020000000000010000000002000000000000000000000000000000000000000010000000000008000000001000000000000000000000000000000000000000010000000000008000000001000000000000000000000000000000000000000040000000000010000000002000000000000000000000000000000000000000400000000000040000000008000000000000000000000000000000000000000800000000000200000000040000000000000000000000000000000000000004000000000002000000000400000000000000000000000000000000000000080000000000040000000008000000000000000000000000000000000000002000000000001000000000200000000000000000000000000000000000000100000000000080000000010000000000000000000000000000000000000010000000000008000000001000000000000000000000000000000000000002000000000001000000000200000000000000000000000000000000000000800000000000400000000080000000000000000000000000000000000000400000000000200000000040000000000000000000000000000000000000400000000000200000000040000000000000000000000000000000000000800000000000400000000080000000000000000000000000000000000002000000000001000000000200000000000000000000000000000000000010000000000008000000001000000000000000000000000000000000000100000000000080000000010000000000000000000000000000000000004000000000001000000000200000000000800000000000000000000000080000000000040000000008000000000020000000000000000000000004000000000002000000000400000000001000000000000000000000000400000000000200000000040000000000100000000000000000000000080000000000040000000008000000000020000000000000000000000020000000000010000000002000000000008000000000000000000000010000000000008000000001000000000004000000000000000000000010000000000008000000001000000000004000000000000000000000020000000000010000000002000000000008000000000000000000000080000000000040000000008000000000020000000000000000000000400000000000200000000040000000000100000000000000000000004000000000002000000000400000000001000000000000000000000080000000000040000000010000000000020000000000000000000002000000000001000000000200000000000800000000000000000000100000000000080000000010000000000040000000000000000000010000000000008000000001000000000004000000000000000000002000000000001000000000200000000000800000000000000000000800000000000400000000080000000000200000000000000000000400000000000200000000040000000000100000000000000000000400000000000200000000040000000000100000000000000000000800000000000400000000080000000000200000000000000000002000000000001000000000200000000000800000000000000000010000000000008000000001000000000004000000000000000000100000000000080000000010000000000040000000000000000002000000000001000000000200000000000800000000000000000100000000000040000000008000000000020000000000000000004000000000002000000000400000000001000000000000000000400000000000200000000040000000000100000000000000000080000000000040000000010000000000020000000000000000020000000000010000000010000000000008000000000000000010000000000008000000002000000000004000000000000000020000000000008000000001000000000004000000000000000020000000000010000000002000000000008000000000000000080000000000040000000008000000000020000000100000000400000000000200000000040000000000100000000800000004000000000002000000000400000000002000000008000000100000000000040000000008000000000020000000100000002000000000001000000000200000000000800000004000000100000000000100000000010000000000040000000200000010000000000008000000001000000000004000000020000002000000000001000000000200000000000800000004000000800000000000400000000080000000000200000001000000400000000000200000000040000000000100000000800000400000000000200000000040000000000100000000800000800000000000400000000100000000000200000001000002000000000001000000000200000000000800000004000010000000000008000000001000000000004000000020000100000000000080000000010000000000040000000200008000000000001000000000200000000000800000004000800000000000040000000008000000000020000000100010000000000002000000000400000000001000000008000400000000000200000000040000000000200000000800080000000000040000000008000000000100000000100020000000000010000000002000000000010000000040010000000000008000000001000000000004000000020010000000000008000000001000000000004000000020020000000000010000000002000000000008000000040080000000000040000000008000000000020000000100400000000000200000000040000000000100000000804000000000002000000000400000000001000000008080000000000040000000008000000000020000000102000000000001000000000200000000000800000004100000000000080000000010000000000040000000210000000000008000000001000000000004000000022000000000001000000000200000000000800000004800000000000400000000080000000000200000001400000000000200000000040000000000100000000c0000000000040000000004000000000020000000280000000000040000000008000000000020000000500000000000100000000040000000000080000001400000000001000000000100000000000400000012000000001008000000001000000000004000000220000000010100000000020000000000080000008400000000208000000000800000000002000000410000000009000000000040000000000100000040800000000440000000008000000000010000008080000000044000000000800000000002000002010000000009000000000200000000000800001004000000002800000000100000000000400002002000000001800000000100000000000400002002000000003000000000400000000000800008004000000006000000000800000000002000040010000000028000000004000000000010000400080000000240000000040000000000100008000800000004400000000800000000002000200010000000108000000020000000000080010000400000010200000001000000000004001000020000000820000000100000000000400400002000000108000000020000000000080080000400000040400000008000000000020040000100000020080000004000000000010040000080000020040000004000000000010080000080000040040000020000000000040200000100000100080000200000000000081000000400000800200000400000000000410000002000008001000001000000000004200000020000100010000020000000000088000000400004000200000800000000002400000020000200008000040000000000240000000800020000400008000000000018000000080004000040000800000000006000000010001000008000200000000001800000004000800002000100000000002400000002000800002000100000000002800000002001000001000200000000008800000004004000002000800008000042000000010020000008004000040000410000000080200000040040000140008100000000804000000400800001400202000000010100000008020000028020080000000408000000201000000a04004000000020800000010100000051000400000002200000001020000005080080000000440000000208000000a400200000001200000000840000002c00100000000a00000000440000001c00400000001800000000480000003402000000003000000000a0000001280200000000c00000000300000010a0040000000a000000003000000205004000000120000000030000008090080000004400000000a00000400c0200000021000000004800004002810000002080000000440000800141000000408000000084000200014200000101000000040800100002880000080400000010200100000a40000080400000010100200000540000100200000020200800000580000800400000100204000000e0000200200000040084000000380004000800000400480000003400040008000008006000000034001000200000200180000000a8008002000001001400000004a00800040000100210000000450100003000020081000000085040000500008040200000020a200001200040400800000102c0000088004100080000010340000084008200040000020340000104021000080000080a80000408210000200000408a00002021400001000004105000020128000010000084050000401c000002000022012000100e000000800012003000080c800000400014001400082840000040006000140011204000008001800028005100800002000c0000a00610020000400140000900a20010001000500000604480010000802200000a414000200008220000038180000800050100000342800004000604000012430000040030200001031400000800a04000200b2000002011080010007200000104108004000d400000220220080008b00000060090080004a800000480502010085400002040610008205400008041a0000c00a80010008e00003002a0010004d00002402500400059000082111020008320004023082000812800400498800201180080018700100218020001894100080c10000982a00040290000312a0008016000060c500080190002842901000610021802a0400482044800690008809108005c002100e01000ac02041840400078100e00820000f400d002200015c06100300002e32020110001caa008028005a28404009856014104010f18014088041f400280a0243d000a05060ac201202c46210844425c101087038a10021478c0600281f5012100457c1108014b3e0021048fe0120c021f604e001eb4808c3f140603f0e09040bf89401d05f84a222bcf080f11fac44157fe005aef2a43bb61e743f71e7f17db57f8fe3bff8fefbff1fdf7fc7f7dfe3fbefe3fbefc7f7df1fdf78fefb8fefb1fdf47f7e3fbe3fbc7f71fd8fe8ff1fc7e3e3c71994
  have bits19 : b19 = encBits e19 := by decide +kernel
  have faith19 : ∀ x, maskBits b19 d19 x = true ↔ x ∈ forb 18 :=
    fun x => (bits_equiv e19 d19 b19 bits19 x).trans (p18.1 x)
  have checked19 := run_correct _ (forbid_window 18) (maskBits b19 d19) faith19 c19 (by decide +kernel)
  have p19 := profile_step 18 e19 d19 (by exact p18.1) (by decide +kernel)
    l19 393 (by exact checked19) (by decide +kernel)
  have result19 := complete 19 393 (by
    have first := p19.2.1 1 (by decide +kernel)
    rw [show 1 = 0 + 1 from rfl, pre_append] at first
    change [row 19 0] = [394] at first
    exact (List.cons.inj first).1) p19.2.2.2
  let e20 : List ℕ := e19 ++ prefixTotals l19
  let d20 : List (ℕ × ℕ) := (393, l19.length + 2) :: d19
  let c20 : List (ℕ × List ℕ) := [
      (444, [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,300,301,302,303,304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319,320,321,322,323,324,325,326,327,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,343,344,345,346,347,348,349,350,351,352,353,354,355,356,357,358,359,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,391,392,393,394,395,396,397,398,399,400,401,402,403,404,405,406,407,408,409,410,411,412,413,414,415,416,417,418,419,420,421,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,437,438,439,440,441,442,443]), (7, [1,2,3,4,5,6]), (11, [1,2,3,4,5,6,8,9,10]), (10, [1,2,3,4,5,6,8,9]), (6, [1,2,3,4,5]), (1, []), (4, [2,3]), (14, [2,3,5,8,9,12,13]), (5, [2,3]),
      (21, [2,3,8,9,12,13,15,16,17,18,19,20]), (2, []), (18, [3,8,9,12,13,15,16,17]), (9, [3,8]), (3, []), (19, [8,12,13,15,16,17]), (12, [8]), (22, [8,13,15,16,17,20]), (8, []),
      (23, [13,15,16,17,20]), (13, []), (25, [15,16,17,20,24]), (15, []), (24, [16,17,20]), (28, [16,17,20,26,27]), (27, [16,17,20,26]), (16, []), (20, [17]),
      (33, [17,26,29,30,31,32]), (26, [17]), (17, []), (32, [29,30,31]), (34, [29,30,31]), (30, [29]), (29, []), (31, []), (36, [35]),
      (39, [35,37,38]), (37, [35]), (38, [35]), (44, [35,40,41,42,43]), (35, []), (41, [40]), (42, [40]), (43, [40]), (45, [40]),
      (40, []), (47, [46]), (46, []), (48, []), (54, [49,50,51,52,53]), (49, []), (50, []), (51, []), (52, []),
      (53, []), (55, []), (56, []), (57, []), (60, [58,59]), (58, []), (59, []), (61, []), (62, []),
      (63, []), (64, []), (66, [65]), (65, []), (68, [67]), (67, []), (69, []), (71, [70]), (70, []),
      (73, [72]), (74, [72]), (72, []), (75, []), (77, [76]), (78, [76]), (76, []), (80, [79]), (79, []),
      (81, []), (82, []), (85, [83,84]), (83, []), (84, []), (88, [86,87]), (86, []), (87, []), (90, [89]),
      (89, []), (91, []), (92, []), (93, []), (94, []), (95, []), (97, [96]), (96, []), (98, []),
      (99, []), (100, []), (101, []), (103, [102]), (102, []), (104, []), (105, []), (107, [106]), (106, []),
      (108, []), (112, [109,110,111]), (109, []), (110, []), (111, []), (113, []), (114, []), (115, []), (116, []),
      (117, []), (118, []), (120, [119]), (119, []), (122, [121]), (123, [121]), (121, []), (124, []), (125, []),
      (126, []), (128, [127]), (127, []), (129, []), (130, []), (131, []), (132, []), (133, []), (134, []),
      (135, []), (136, []), (137, []), (138, []), (139, []), (140, []), (141, []), (142, []), (143, []),
      (144, []), (145, []), (147, [146]), (146, []), (148, []), (149, []), (150, []), (151, []), (152, []),
      (153, []), (154, []), (155, []), (156, []), (157, []), (158, []), (160, [159]), (159, []), (162, [161]),
      (161, []), (164, [163]), (163, []), (165, []), (166, []), (167, []), (168, []), (169, []), (170, []),
      (171, []), (172, []), (173, []), (174, []), (175, []), (176, []), (177, []), (178, []), (179, []),
      (180, []), (181, []), (182, []), (183, []), (184, []), (185, []), (186, []), (187, []), (188, []),
      (190, [189]), (189, []), (191, []), (192, []), (193, []), (194, []), (195, []), (196, []), (197, []),
      (198, []), (199, []), (200, []), (202, [201]), (201, []), (203, []), (204, []), (205, []), (206, []),
      (208, [207]), (207, []), (209, []), (210, []), (211, []), (212, []), (213, []), (214, []), (215, []),
      (216, []), (217, []), (218, []), (219, []), (220, []), (223, [221,222]), (224, [221,222]), (221, []), (222, []),
      (225, []), (226, []), (227, []), (228, []), (229, []), (230, []), (231, []), (232, []), (233, []),
      (234, []), (236, [235]), (235, []), (237, []), (238, []), (239, []), (241, [240]), (240, []), (242, []),
      (243, []), (244, []), (245, []), (247, [246]), (246, []), (248, []), (249, []), (250, []), (251, []),
      (252, []), (253, []), (254, []), (255, []), (256, []), (257, []), (258, []), (259, []), (260, []),
      (261, []), (262, []), (263, []), (264, []), (265, []), (266, []), (267, []), (268, []), (269, []),
      (270, []), (272, [271]), (271, []), (273, []), (274, []), (275, []), (276, []), (277, []), (278, []),
      (279, []), (280, []), (281, []), (282, []), (283, []), (284, []), (286, [285]), (288, [285,287]), (285, []),
      (287, []), (289, []), (290, []), (291, []), (292, []), (293, []), (294, []), (295, []), (296, []),
      (297, []), (298, []), (299, []), (300, []), (301, []), (302, []), (304, [303]), (303, []), (305, []),
      (306, []), (307, []), (308, []), (309, []), (310, []), (311, []), (312, []), (313, []), (314, []),
      (315, []), (316, []), (317, []), (318, []), (319, []), (320, []), (321, []), (322, []), (323, []),
      (324, []), (325, []), (326, []), (327, []), (328, []), (329, []), (330, []), (331, []), (332, []),
      (333, []), (334, []), (335, []), (336, []), (337, []), (339, [338]), (338, []), (340, []), (341, []),
      (342, []), (343, []), (344, []), (345, []), (346, []), (347, []), (348, []), (349, []), (350, []),
      (351, []), (352, []), (353, []), (354, []), (355, []), (356, []), (357, []), (358, []), (359, []),
      (360, []), (362, [361]), (361, []), (363, []), (364, []), (365, []), (366, []), (367, []), (368, []),
      (369, []), (370, []), (371, []), (372, []), (373, []), (374, []), (375, []), (376, []), (377, []),
      (378, []), (379, []), (380, []), (381, []), (382, []), (383, []), (384, []), (385, []), (386, []),
      (387, []), (388, []), (389, []), (390, []), (391, []), (392, []), (393, []), (394, []), (395, []),
      (396, []), (397, []), (398, []), (399, []), (400, []), (401, []), (402, []), (403, []), (404, []),
      (406, [405]), (405, []), (407, []), (408, []), (409, []), (410, []), (411, []), (412, []), (413, []),
      (414, []), (415, []), (416, []), (418, [417]), (417, []), (419, []), (420, []), (421, []), (422, []),
      (423, []), (424, []), (425, []), (426, []), (427, []), (428, []), (429, []), (430, []), (431, []),
      (432, []), (433, []), (434, []), (435, []), (436, []), (437, []), (438, []), (439, []), (440, []),
      (441, []), (442, [])
  ]
  let l20 : List ℕ := c20.map Prod.fst
  let b20 : ℕ := 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000400000000000000000000000000000000000000000000000000000000000000000000000000000000000004000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000080000000000000000000000000000000000000000000000000000000000000000000000000000000000002000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000100000000000000000000000000000000000000000000000000000000000000000000000000000000000010000010000000000000000000000000000000000000000000000000000000000000000000000000000000000002000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000800000000000000000000000000000000000000000000000000000000000000000000000000000000000400000400000000000000000000000000000000000000000000000000000000000000000000000000000000000400000400000000000000000000000000000000000000000000000000000000000000000000000000000000000800000800000000000000000000000000000000000000000000000000000000000000000000000000000000002000002000000000000000000000000000000000000000000000000000000000000000000000000000000000010000010000000000000000000000000000000000000000000000000000000000000000000000000000000000100000100000000000000000000000000000000000000000000000000000000000000000000000000000000002000002000000000000000000000000000000000000000000000000000000000000000000000000000000000080000080000000000000000000000000000000000000000000000000000000000000000000000000000000004000004000000000000000000000000000000000000000000000000000000000000000000000000000000000400000400000000000000000000000000000000000000000000000000000000000000000000000000000000080000080000000000000000000000000000000000000000000000000000000000000000000000000000000020000020000000000000000000000000000000000000000000000000000000000000000000000000000000010000010000000000000000000000000000000000000000000000000000000000000000000000000000000010000010000000000000000000000000000000000000000000000000000000000000000000000000000000020000020000000000000000000000000000000000000000000000000000000000000000000000000000000080000080000000000000000000000000000000000000000000000000000000000000000000000000000000400000400000000000000000000000000000000000000000000000000000000000000000000000000000004000004000000000000000000000000000000000000000000000000000000000000000000000000000000080000080000000000000000000000000000000000000000000000000000000000000000000000000000002000002000000000000000000000000000000000000000000000000000000000000000000000000000000100000100000000000000000000000000000000000000000000000000000000000000000000000000000010000010000000000000000000000000000000000000000000000000000000000000000000000000000002000002000000000000000000000000000000000000000000000000000000000000000000000000000000800000800000000000000000000000000000000000000000000000000000000000000000000000000000800000400000000000000000000000000000000000000000000000000000000000000000000000000000400000400000000000000000000000000000000000000000000000000000000000000000000000000000800000800000000000000000000000000000000000000000000000000000000000000000000000000002000002000000000000000000000000000000000000000000000000000000000000000000000000000010000010000000000000000000000000000000000000000000000000000000000000000000000000000100000100000000000000000000000000000000000000000000000000000000000000000000000000002000002000000000000000000000000000000000000000000000000000000000000000000000000000080000080000000000000000000000000000000000000000000000000000000000000000000000000004000004000000000000000000000000000000000000000000000000000000000000000000000000000400000400000000000000000000000000000000000000000000000000000000000000000000000000080000080000000000000000000000000000000000000000000000000000000000000000000000000020000020000000000000000000000000000000000000000000000000000000000000000000000000010000020000000000000000000000000000000000000000000000000000000000000000000000000010000010000000000000000000000000000000000000000000000000000000000000000000000000020000020000000000000000000000000000000000000000000000000000000000000000000000000080000080000000000000000000000000000000000000000000000000000000000000000000000000400000400000000000000000000000000000000000000000000000000000000000000000000000004000004000000000002000000000000000000000000000000000000000000000000000000000000080000080000000000040000000000000000000000000000000000000000000000000000000000002000002000000000001000000000000000000000000000000000000000000000000000000000000100000100000000000080000000000000000000000000000000000000000000000000000000000010000010000000000008000000000000000000000000000000000000000000000000000000000002000002000000000001000000000000000000000000000000000000000000000000000000000001000000800000000000400000000000000000000000000000000000000000000000000000000000400000400000000000200000000000000000000000000000000000000000000000000000000000400000400000000000200000000000000000000000000000000000000000000000000000000000800000800000000000400000000000000000000000000000000000000000000000000000000002000002000000000001000000000000000000000000000000000000000000000000000000000010000010000000000008000000000000000000000000000000000000000000000000000000000100000100000000000080000000000000000000000000000000000000000000000000000000002000002000000000001000000000000000000000000000000000000000000000000000000000080000080000000000040000000000000000000000000000000000000000000000000000000004000004000000000002000000000000000000000000000000000000000000000000000000000400000400000000000200000000000000000000000000000000000000000000000000000000080000080000000000040000000000000000000000000000000000000000000000000000000020000040000000000010000000000000000000000000000000000000000000000000000000010000010000000000008000000000000000000000000000000000000000000000000000000010000010000000000008000000000000000000000000000000000000000000000000000000020000020000000000010000000000000000000000000000000000000000000000000000000080000080000000000040000000000000000000000000000000000000000000000000000000400000400000000000200000000000000000000000000000000000000000000000000000004000004000000000002000000000000000000000000000000000000000000000000000000080000080000000000040000000000000000000000000000000000000000000000000000002000002000000000001000000000000000000000000000000000000000000000000000000100000100000000000080000000000000000000000000000000000000000000000000000010000010000000000008000000000000000000000000000000000000000000000000000002000002000000000001000000000000000000000000000000000000000000000000000000800000800000000000400000000000000000000000000000000000000000000000000000400000400000000000200000000000000000000000000000000000000000000000000000400000400000000000200000000000000000000000000000000000000000000000000000800000800000000000400000000000000000000000000000000000000000000000000002000002000000000001000000000000000000000000000000000000000000000000000010000010000000000008000000000000000000000000000000000000000000000000000100000100000000000080000000000000000000000000000000000000000000000000002000002000000000001000000000000000000000000000000000000000000000000000080000080000000000040000000000000000000000000000000000000000000000000004000004000000000002000000000400000000000000000000000000000000000000000400000400000000000200000000040000000000000000000000000000000000000000100000080000000000040000000008000000000000000000000000000000000000000020000020000000000010000000002000000000000000000000000000000000000000010000010000000000008000000001000000000000000000000000000000000000000010000010000000000008000000001000000000000000000000000000000000000000020000020000000000010000000002000000000000000000000000000000000000000080000080000000000040000000008000000000000000000000000000000000000000400000400000000000200000000040000000000000000000000000000000000000004000004000000000002000000000400000000000000000000000000000000000000080000080000000000040000000008000000000000000000000000000000000000002000002000000000001000000000200000000000000000000000000000000000000100000100000000000080000000010000000000000000000000000000000000000010000010000000000008000000001000000000000000000000000000000000000002000004000000000001000000000200000000000000000000000000000000000000800000800000000000400000000080000000000000000000000000000000000000400000400000000000200000000040000000000000000000000000000000000000400000400000000000200000000040000000000000000000000000000000000001000000800000000000400000000080000000000000000000000000000000000010000002000000000001000000000200000000000000000000000000000000000020000010000000000010000000001000000000000000000000000000000000000100000100000000000080000000010000000000000000000000000000000000002000002000000000001000000000200000000000000000000000000000000000080000080000000000040000000010000000000000000000000000000000000004000004000000000002000000000400000000000000000000000000000000000400000400000000000200000000040000000000000000000000000000000000080000080000000000040000000008000000000000000000000000000000000020000020000000000010000000002000000000000000000000000000000000010000010000000000008000000001000000000000000000000000000000000010000010000000000008000000001000000000000000000000000000000000020000040000000000010000000002000000000000000000000000000000000080000400000000000040000000008000000000000000000000000000000000400000800000000000200000000040000000000000000000000000000000004000004000000000002000000000400000000000000000000000000000000100000080000000000040000000008000000000000000000000000000000002000002000000000001000000000200000000000000000000000000000000100000100000000000080000000010000000000000000000000000000000010000010000000000008000000001000000000000000000000000000000002000002000000000001000000000200000000000000000000000000000000800000800000000000400000000080000000000000000000000000000000400000400000000000200000000040000000000000000000000000000000400000400000000000200000000040000000000000000000000000000000800000800000000000400000000080000000000000000000000000000002000002000000000001000000000200000000000000000000000000000010000010000000000008000000001000000000000000000000000000000100000100000000000080000000010000000000000000000000000000002000004000000000001000000000200000000000800000000000000000080000080000000000040000000008000000000020000000000000000004000004000000000002000000000400000000001000000000000000000400000400000000000200000000040000000000100000000000000000080000080000000000040000000008000000000020000000000000000020000020000000000010000000002000000000008000000000000000010000010000000000008000000001000000000004000000000000000010000010000000000008000000001000000000004000000000000000020000020000000000010000000002000000000008000000000000000080000080000000000040000000008000000000020000000000000000400000400000000000200000000040000000000100000000000000004000004000000000002000000000400000000001000000000000000080000080000000000040000000010000000000020000000000000004000002000000000001000000000200000000000800000000000000100000100000000000080000000010000000000040000000000000010000010000000000008000000001000000000004000000000000002000002000000000001000000000200000000000800000000000000800000800000000000400000000080000000000200000000000000400000400000000000200000000040000000000100000000000000800000400000000000200000000040000000000100000000000000800000800000000000400000000080000000000200000000000002000002000000000001000000000200000000000800000000000010000010000000000008000000001000000000004000000000000100000100000000000080000000010000000000040000000000004000002000000000001000000000200000000000800000000000080000100000000000040000000008000000000020000000000004000004000000000002000000000400000000001000000000000400000400000000000200000000040000000000100000000000080000080000000000040000000010000000000020000000000020000020000000000010000000010000000000008000000000010000010000000000008000000002000000000004000000000010000020000000000008000000001000000000004000000000020000020000000000010000000002000000000008000000000080000080000000000040000000008000000000020000000100400000400000000000200000000040000000000100000000804000004000000000002000000000400000000002000000008200000100000000000040000000008000000000020000000120000002000000000001000000000200000000000800000004400000100000000000100000000010000000000040000000210000010000000000008000000001000000000004000000022000002000000000001000000000200000000000800000004800000800000000000400000000080000000000200000001400000400000000000200000000040000000000100000000c00000400000000000200000000040000000000100000001800000800000000000400000000100000000000200000003000002000000000001000000000200000000000800000014000010000000000008000000001000000000004000000120000100000000000080000000010000000000040000002200008000000000001000000000200000000000800000084000800000000000040000000008000000000020000004100010000000000002000000000400000000001000000408000400000000000200000000040000000000200000080800080000000000040000000008000000000100000020100020000000000010000000002000000000010000010040010000000000008000000001000000000004000010020010000000000008000000001000000000004000020020020000000000010000000002000000000008000080040080000000000040000000008000000000020000400100400000000000200000000040000000000100004000804000000000002000000000400000000001000080008080000000000040000000008000000000020004000102000000000001000000000200000000000800100004100000000000080000000010000000000040010000210000000000008000000001000000000004002000022000000000001000000000200000000000800800004800000000000400000000080000000000200400001400000000000200000000040000000000100400000c0000000000040000000004000000000020080000280000000000040000000008000000000020200000500000000000100000000040000000000081000001400000000001000000000100000000000420000012000000001008000000001000000000004200000220000000010100000000020000000000088000008400000000208000000000800000000002400000410000000009000000000040000000000140000040800000000440000000008000000000018000008080000000044000000000800000000006000002010000000009000000000200000000001800001004000000002800000000100000000001400002002000000001800000000100000000004400002002000000003000000000400000000008800008004000000006000000000800000000042000040010000000028000000004000000000410000400080000000240000000040000000008100008000800000004400000000800000000202000200010000000108000000020000000010080010000400000010200000001000000001004001000020000000820000000100000000200400400002000000108000000020000000080080080000400000040400000008000000040020040000100000020080000004000000040010040000080000020040000004000000080010080000080000040040000020000000200040200000100000100080000200000001000081000000400000800200000400000020000410000002000008001000001000000200004200000020000100010000020000008000088000000400004000200000800000400002400000020000200008000040000040000240000000800020000400008000008000018000000080004000040000800002000006000000010001000008000200002000001800000004000800002000100004000002400000002000800002000100010000002800000002001000001000200008000008800000004004000002000800048000042000000010020000008004000440000410000000080200000040040008140008100000000804000000400800201400202000000010100000008020010028020080000000408000000201001000a04004000000020800000010100200051000400000002200000001020080005080080000000440000000208040000a400200000001200000000840400002c00100000000a00000000440800001c00400000001800000000482000003402000000003000000000a1000001280200000000c00000000310000010a0040000000a000000003200000205004000000120000000038000008090080000004400000000e00000400c020000002100000000c800004002810000002080000000c40000800141000000408000000284000200014200000101000000140800100002880000080400000110200100000a40000080400000210100200000540000100200000820200800000580000800400004100204000000e0000200200004040084000000380004000800080400480000003400040008002008006000000034001000200200200180000000a8008002001001001400000004a00800040200100210000000450100003080020081000000085040000580008040200000020a200001600040400800000102c0000188004100080000010340000284008200040000020340001104021000080000080a80010408210000200000408a00202021400001000004105008020128000010000084050800401c000002000022013000100e000000800012007000080c800000400014003400082840000040006001140011204000008001801028005100800002000c0200a00610020000400140800900a20010001000504000604480010000802280000a414000200008228000038180000800050500000342800004000644000012430000040031200001031400000800e04000200b200000201908001000720000010c108004000d400000260220080008b000000e0090080004a800002480502010085400012040610008205400208041a0000c00a80210008e00003002a0810004d00002402540400059000082115020008320004023882000812800400698800201180080118700100218020101894100080c10200982a00040290800312a0008016400060c5000801d0002842901000e10021802a0402482044800690108809108005c102100e01000ae020418404000f8100e00820080f400d002220015c06100340002e32020310001caa008128005a28405009856014184010f18015088041f401280a0243d200a05060aca01202c4e21084442dc101087078a100214f8c0600283f5012110457c5108015b3e00210c8fe0122c021f704e003eb4808c7f140607f0e09041bf89403d05f86a222fcf0c0f19fbc441d7fe207aefbb43fb63ef43f75eff1fdf7ff8fefbff8fefbff1fdf7fc7f7dfe3fbefe3fbefc7f7df1fdf78fefb8fefb1fdf47f7e3fbe3fbc7f71fd8fe8ff1fc7e3e3c71994
  have bits20 : b20 = encBits e20 := by decide +kernel
  have faith20 : ∀ x, maskBits b20 d20 x = true ↔ x ∈ forb 19 :=
    fun x => (bits_equiv e20 d20 b20 bits20 x).trans (p19.1 x)
  have checked20 := run_correct _ (forbid_window 19) (maskBits b20 d20) faith20 c20 (by decide +kernel)
  have p20 := profile_step 19 e20 d20 (by exact p19.1) (by decide +kernel)
    l20 443 (by exact checked20) (by decide +kernel)
  have result20 := complete 20 443 (by
    have first := p20.2.1 1 (by decide +kernel)
    rw [show 1 = 0 + 1 from rfl, pre_append] at first
    change [row 20 0] = [444] at first
    exact (List.cons.inj first).1) p20.2.2.2
  intro n h₁ h₂
  interval_cases n <;> first | exact result13 | exact result14 | exact result15 | exact result16 | exact result17 | exact result18 | exact result19 | exact result20
