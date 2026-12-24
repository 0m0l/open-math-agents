import OMAReductions.R_oeis_a399908_R3

-- Agent: codex
-- Model: gpt-6.2-astra

-- Construction and initial rows adapted from oeis-a399907.R2.
-- Credit: @HilbertsProgram42

noncomputable section
namespace Local399907
open Finset
/-- The first `k` terms of the greedy row avoiding the forbidden partial sums `F`. -/
noncomputable def pre (F : Set ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    let l := pre F k
    l ++ [sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ l.sum + m ∉ F}]

/-- The greedy row avoiding `F`, as a sequence indexed from 0. -/
noncomputable def rowWith (F : Set ℕ) (k : ℕ) : ℕ := (pre F (k + 1)).getD k 0

/-- The set of partial sums `r 0 + ... + r k` (`k ≥ 0`) of a sequence `r`. -/
def psums (r : ℕ → ℕ) : Set ℕ := {s : ℕ | ∃ k : ℕ, s = ∑ i ∈ Finset.range (k + 1), r i}

/-- All partial sums occurring in rows `1, ..., n`. -/
noncomputable def forb : ℕ → Set ℕ
  | 0 => ∅
  | n + 1 => forb n ∪ psums (rowWith (forb n))

/-- The `n`-th row (`n ≥ 1`) of the greedy infinite quasi-barrycade. -/
noncomputable def row (n : ℕ) : ℕ → ℕ := rowWith (forb (n - 1))


set_option maxHeartbeats 4000000 in
private theorem initial :
    OMA.S_oeis_a399908.greedy (fun r => row (r+1)) ∧
    row 2 0 = 2 ∧ row 3 0 = 4 ∧ row 3 1 = 3 ∧ row 3 2 = 1 := by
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

  have row_inj {F : Set ℕ} {r : ℕ} (w : window F r) : Function.Injective (rowWith F) := by
    have diff (i j : ℕ) (lt : i < j) : rowWith F i ≠ rowWith F j := by
      intro same
      exact (spec w j).2.1 ((pre_mem F j _).mpr ⟨i,lt,same⟩)
    intro i j same
    rcases lt_trichotomy i j with lt|e|gt
    · exact False.elim (diff i j lt same)
    · exact e
    · exact False.elim (diff j i gt same.symm)

  have eventually_large {f : ℕ → ℕ} (inj : Function.Injective f) (w : ℕ) :
      ∃ K : ℕ,∀ n ≥ K,w < f n := by
    classical
    have fin : {j : ℕ | f j ≤ w}.Finite:=(Set.finite_Iic w).preimage inj.injOn
    let b:=fin.toFinset.sup id
    refine ⟨b+1,fun n hn => ?_⟩
    by_contra! ne
    have cap : n ≤ b:=le_sup (f:=id) (fin.mem_toFinset.mpr ne)
    omega

  have ps_window {f : ℕ → ℕ} (inj : Function.Injective f) : window (psums f) 1 := by
    classical
    intro W
    obtain ⟨K,hK⟩:=eventually_large inj W
    let P:=fun n : ℕ => ∑ i ∈ range n,f i
    have mono : Monotone P := by
      apply monotone_nat_of_le_succ
      intro n
      change _ ≤ ∑ i ∈ range (n+1),f i
      rw [sum_range_succ];exact Nat.le_add_right .. 
    refine ⟨P (K+1)+1,fun A lo => ?_⟩
    apply Finset.card_le_one.mpr
    have no (x y : ℕ) (hx : x ∈ (Ico A (A+W)).filter (fun x => x∈psums f))
        (hy : y ∈ (Ico A (A+W)).filter (fun x => x∈psums f)) : ¬x < y := by
      intro xy
      rcases mem_filter.mp hx with ⟨in1,⟨i,ex⟩⟩
      rcases mem_filter.mp hy with ⟨in2,⟨j,ey⟩⟩
      change x=P (i+1) at ex
      change y=P (j+1) at ey
      have xi:=(mem_Ico.mp in1).1
      have upper:=(mem_Ico.mp in2).2
      have ij : i < j := by
        by_contra! ne
        have : P (j+1) ≤ P (i+1):=mono (by omega)
        omega
      have big : K ≤ i+1:=by
        by_contra! small
        have := mono (show i+1 ≤ K+1 by omega)
        omega
      have gap:=hK (i+1) big
      have add : P (i+2)=P (i+1)+f (i+1):=sum_range_succ f (i+1)
      have least:=mono (show i+2 ≤ j+1 by omega)
      omega
    intro x hx y hy
    exact le_antisymm (le_of_not_gt (no y x hy hx)) (le_of_not_gt (no x y hx hy))

  have union_window {F G : Set ℕ} {r t : ℕ} (fw : window F r) (gw : window G t) :
      window (F∪G) (r+t) := by
    intro W
    obtain ⟨K,h⟩:=fw W
    obtain ⟨L,k⟩:=gw W
    refine ⟨max K L,fun A lo => ?_⟩
    let fset:=(Ico A (A+W)).filter (fun x => x∈F)
    let gset:=(Ico A (A+W)).filter (fun x => x∈G)
    have ub : (fset∪gset).card ≤ r+t:=(card_union_le fset gset).trans (Nat.add_le_add (h _ ((le_max_left ..).trans lo)) (k _ ((le_max_right ..).trans lo)))
    apply (card_le_card ?_).trans ub
    intro x hx
    simp only [mem_filter,Set.mem_union] at hx
    obtain ⟨iv,infg⟩:=hx
    rcases infg with inf|ing
    · exact mem_union_left _ (mem_filter.mpr ⟨iv,inf⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨iv,ing⟩)

  have forbid_window (n : ℕ) : window (forb n) n := by
    induction n with
    | zero => intro W;exact ⟨0,fun _ _ => by simp [forb]⟩
    | succ n ih => exact union_window ih (ps_window (row_inj ih))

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

  have first_row (k : ℕ) : rowWith (forb 0) k=k+1 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      apply force_candidate (forbid_window 0) k (k+1) (by omega)
      · intro j lt
        rw [ih j lt];omega
      · simp [forb]
      · intro v positive small
        left
        exact ⟨v-1,by omega,by rw [ih _ (by omega)];omega⟩

  have forbid_one (x : ℕ) : x∈forb 1 ↔ ∃ j : ℕ,x=tri (j+1) := by
    change x∈forb 0 ∪ psums (rowWith (forb 0)) ↔ _
    rw [show forb 0 ∪ psums (rowWith (forb 0))=psums (rowWith (forb 0)) from Set.empty_union _]
    change (∃ k : ℕ,x=∑ i ∈ range (k+1),rowWith (forb 0) i) ↔ _
    simp only [first_row,tri]

  have no_tri_between {j x : ℕ} (lo : tri j < x) (hi : x < tri (j+1)) : x∉forb 1 := by
    intro hit
    obtain ⟨i,eq⟩:=(forbid_one x).mp hit
    by_cases l : i+1 ≤ j
    · have:=tri_mono.monotone l;omega
    · have h : tri (j+1) ≤ tri (i+1):=tri_mono.monotone (by omega)
      omega

  have second_row (k : ℕ) : rowWith (forb 1) k=k+2 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have pfx_eq : (pre (forb 1) k).sum+1=tri (k+1) := by
        rw [pre_sum,tri_step]
        have eq : (∑ j ∈ range k,rowWith (forb 1) j)=∑ j ∈ range k,((j+1)+1) :=
          sum_congr rfl (fun j hj => ih j (mem_range.mp hj))
        rw [eq,sum_add_distrib,sum_const,card_range]
        change tri k+k*1+1=tri k+(k+1)
        omega
      apply force_candidate (forbid_window 1) k (k+2) (by omega)
      · intro j lt
        rw [ih j lt];omega
      · apply no_tri_between (j:=k+1)
        · omega
        · rw [tri_step (k+1)];omega
      · intro v pos small
        by_cases one : v=1
        · right;rw [one,forbid_one];exact ⟨k,pfx_eq⟩
        · left;exact ⟨v-2,by omega,by rw [ih _ (by omega)];omega⟩

  have forbid_two (x : ℕ) : x∈forb 2 ↔
      (∃ j : ℕ,x=tri (j+1)) ∨ ∃ j : ℕ,x+1=tri (j+2) := by
    change x∈forb 1 ∪ psums (rowWith (forb 1)) ↔ _
    rw [Set.mem_union,forbid_one]
    apply or_congr_right
    change (∃ j : ℕ,x=∑ i ∈ range (j+1),rowWith (forb 1) i) ↔ _
    have total (j : ℕ) : (∑ i ∈ range j,rowWith (forb 1) i)+1=tri (j+1) := by
      rw [tri_step]
      have eq : (∑ i ∈ range j,rowWith (forb 1) i)=∑ i ∈ range j,((i+1)+1) :=
        sum_congr rfl (fun i _ => second_row i)
      rw [eq,sum_add_distrib,sum_const,card_range]
      change tri j+j*1+1=tri j+(j+1)
      omega
    constructor <;> rintro ⟨j,e⟩ <;> refine ⟨j,?_⟩
    · have h : (∑ i ∈ range (j+1),rowWith (forb 1) i)+1=tri (j+2):=total (j+1)
      omega
    · have h : (∑ i ∈ range (j+1),rowWith (forb 1) i)+1=tri (j+2):=total (j+1)
      omega

  have no_two_between {j x : ℕ} (lo : tri j < x) (hi : x+1 < tri (j+1)) : x∉forb 2 := by
    have absent : x∉forb 1:=no_tri_between lo (by omega)
    have after : x+1∉forb 1:=no_tri_between (by omega) hi
    intro hit
    rcases (forbid_two x).mp hit with tri1|⟨i,e⟩
    · exact absent ((forbid_one x).mpr tri1)
    · exact after ((forbid_one _).mpr ⟨i+1,e⟩)

  have third_start : rowWith (forb 2) 0=4 ∧ rowWith (forb 2) 1=3 ∧ rowWith (forb 2) 2=1 := by
    have bad1 : 1∈forb 2:=(forbid_two _).mpr (Or.inl ⟨0,by decide⟩)
    have bad2 : 2∈forb 2:=(forbid_two _).mpr (Or.inr ⟨0,by decide⟩)
    have bad3 : 3∈forb 2:=(forbid_two _).mpr (Or.inl ⟨1,by decide⟩)
    have bad5 : 5∈forb 2:=(forbid_two _).mpr (Or.inr ⟨1,by decide⟩)
    have bad6 : 6∈forb 2:=(forbid_two _).mpr (Or.inl ⟨2,by decide⟩)
    have ok4 : 4∉forb 2:=no_two_between (j:=2) (by decide) (by decide)
    have ok7 : 7∉forb 2:=no_two_between (j:=3) (by decide) (by decide)
    have ok8 : 8∉forb 2:=no_two_between (j:=3) (by decide) (by decide)
    have e0 : rowWith (forb 2) 0=4 := by
      apply force_candidate (forbid_window 2) 0 4 (by decide) (by omega) ok4
      intro v pos lt
      right
      simp only [pre,List.sum_nil,Nat.zero_add]
      interval_cases v <;> assumption
    have pre1 : pre (forb 2) 1=[4]:=by rw [show 1=0+1 from rfl,pre_append,e0];rfl
    have e1 : rowWith (forb 2) 1=3 := by
      apply force_candidate (forbid_window 2) 1 3 (by decide)
      · intro j hj
        have : j=0:=by omega
        simp [this,e0]
      · simpa [pre1] using ok7
      · intro v pos lt
        right;rw [pre1];interval_cases v <;> assumption
    have pre2 : pre (forb 2) 2=[4,3]:=by rw [show 2=1+1 from rfl,pre_append,pre1,e1];rfl
    refine ⟨e0,e1,?_⟩
    apply force_candidate (forbid_window 2) 2 1 (by decide)
    · intro j hj;interval_cases j <;> simp [e0,e1]
    · simpa [pre2] using ok8
    · omega

  have F (n y : ℕ) : y ∈ forb n ↔ ∃ s < n, ∃ t > 0, y = ∑ i ∈ range t, row (s+1) i := by
    induction n with
    | zero => simp [forb]
    | succ n ih =>
      rw [forb,Set.mem_union,ih]
      constructor
      · rintro (⟨s,hs,t,ht,e⟩|⟨j,hj⟩)
        · exact ⟨s,by omega,t,ht,e⟩
        · exact ⟨n,by omega,j+1,by omega,hj⟩
      · rintro ⟨s,hs,t,ht,e⟩
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hs) with v|v
        · exact Or.inl ⟨s,v,t,ht,e⟩
        subst s
        obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
        exact Or.inr ⟨j,e⟩

  have g : OMA.S_oeis_a399908.greedy (fun r => row (r+1)) := by
    intro r k
    obtain ⟨hp,hn,hf,hl⟩ := spec (forbid_window r) k
    have E (m : ℕ) :
        OMA.S_oeis_a399908.allowed (fun r => row (r+1)) r k m ↔
          0 < m ∧ m ∉ pre (forb r) k ∧ (pre (forb r) k).sum + m ∉ forb r := by
      have M : m ∈ pre (forb r) k ↔ ∃ i < k, row (r+1) i = m := pre_mem (forb r) k m
      rw [pre_sum]
      change (0 < m ∧ (∀ j < k, row (r+1) j ≠ m) ∧
        ∀ s < r, ∀ j : ℕ, 0 < j →
          (∑ i ∈ range k, row (r+1) i) + m ≠ ∑ i ∈ range j, row (s+1) i) ↔
        0 < m ∧ m ∉ pre (forb r) k ∧ (∑ i ∈ range k, row (r+1) i) + m ∉ forb r
      rw [M, F]
      simp only [not_exists, not_and]
    refine ⟨(E _).mpr ⟨hp,hn,hf⟩, ?_⟩
    intro m hm
    obtain ⟨hm,hm',hm''⟩ := (E m).mp hm
    exact hl m hm hm' hm''
  have e : row 2 0 = 2 := second_row 0
  exact ⟨g, e, third_start⟩

end Local399907

theorem OMA.solution : OMA.R_oeis_a399908_R3.H1 := by
  obtain ⟨g,e,f,h,i⟩ := Local399907.initial
  exact ⟨(fun r => Local399907.row (r+1)), g, e, f, h, i⟩

