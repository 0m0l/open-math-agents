import OMAStatements.S_mo_71320

namespace OMA.P71320

open OMA.S_mo_71320

private def U : Code
  | 0 => .read 2
  | 1 => .sub 0
  | 2 => .zero 20
  | 3 => .read 0
  | 4 => .add 0
  | 5 => .add 10
  | 6 => .write 4
  | 7 => .load 4
  | 8 => .write 5
  | 9 => .read 4
  | 10 => .add 9
  | 11 => .write 4
  | 12 => .load 4
  | 13 => .write 6
  | 14 => .add 3
  | 15 => .write 7
  | 16 => .read 0
  | 17 => .add 9
  | 18 => .write 0
  | 19 => .indirect 5
  | 20 => .read 1
  | 21 => .halt
  | 22 => .read 6
  | 23 => .write 1
  | 24 => .jump 0
  | 25 => .load 7
  | 26 => .write 1
  | 27 => .jump 0
  | 28 => .read 1
  | 29 => .store 7
  | 30 => .jump 0
  | 31 => .load 7
  | 32 => .add 3
  | 33 => .write 8
  | 34 => .load 8
  | 35 => .write 1
  | 36 => .jump 0
  | 37 => .load 7
  | 38 => .add 3
  | 39 => .write 8
  | 40 => .read 1
  | 41 => .store 8
  | 42 => .jump 0
  | 43 => .load 7
  | 44 => .add 1
  | 45 => .write 1
  | 46 => .jump 0
  | 47 => .load 7
  | 48 => .write 8
  | 49 => .read 1
  | 50 => .sub 8
  | 51 => .write 1
  | 52 => .jump 0
  | 53 => .read 6
  | 54 => .write 0
  | 55 => .jump 0
  | 56 => .read 1
  | 57 => .zero 53
  | 58 => .jump 0
  | 59 => .load 7
  | 60 => .write 0
  | 61 => .jump 0
  | _ => .halt

private def handler : Ins → ℕ
  | .halt => 20
  | .lit _ => 22
  | .read _ => 25
  | .write _ => 28
  | .load _ => 31
  | .store _ => 37
  | .add _ => 43
  | .sub _ => 47
  | .jump _ => 53
  | .zero _ => 56
  | .indirect _ => 59

private def arg : Ins → ℕ
  | .halt => 0
  | .lit k | .read k | .write k | .load k | .store k | .add k
  | .sub k | .jump k | .zero k | .indirect k => k

private def cell (i : ℕ) := i+i+16

private def prefixWords (p : List Ins) :=
  List.ofFn fun i : Fin (cell p.length) =>
    if i.val < 16 then
      if i.val=2 then p.length else if i.val=3 then cell p.length else
      if i.val=9 then 1 else if i.val=10 then 16 else 0
    else
      let op := codeOf p ((i.val-16)/2)
      if (i.val-16)%2=0 then handler op else arg op

private structure Banks (p : List Ins) (x m : Mem) : Prop where
  len : m 2=p.length
  base : m 3=cell p.length
  one : m 9=1
  offset : m 10=16
  instr : ∀ i < p.length, m (cell i) = handler (codeOf p i)
  operand : ∀ i < p.length, m (cell i+1) = arg (codeOf p i)
  data : ∀ i, m (i+cell p.length)=x i

private lemma init_mem (p : List Ins) (x : Mem) :
    let m := paired (prefixWords p) x
    m 0=0 ∧ m 1=0 ∧ Banks p x m := by
  dsimp only
  have pref : (prefixWords p).length = cell p.length := by simp [prefixWords]
  have loadat (i) (h : i < cell p.length) :
      paired (prefixWords p) x i = (prefixWords p)[i]'(pref ▸ h) := by simp [paired,pref,h]
  have tmp (i) (h : i<16) : paired (prefixWords p) x i =
      (if i=2 then p.length else if i=3 then cell p.length else if i=9 then 1 else
        if i=10 then 16 else 0) := by
    rw [loadat i (by dsimp [cell]; omega)]
    simp [prefixWords,h]
  refine ⟨(tmp 0 (by decide)).trans rfl,(tmp 1 (by decide)).trans rfl,
    (tmp 2 (by decide)).trans rfl,(tmp 3 (by decide)).trans rfl,
    (tmp 9 (by decide)).trans rfl,(tmp 10 (by decide)).trans rfl,?_,?_,?_⟩
  · intro i hi
    rw [loadat (cell i) (by dsimp [cell]; omega)]
    have hl : ¬cell i < 16 := by dsimp [cell]; omega
    have he : (cell i-16)/2=i := by dsimp [cell]; omega
    have hm : (cell i-16)%2=0 := by dsimp [cell]; omega
    simp [prefixWords,hl,he,hm]
  · intro i hi
    rw [loadat (cell i+1) (by dsimp [cell]; omega)]
    have hl : ¬cell i+1 < 16 := by dsimp [cell]; omega
    have he : (cell i-15)/2=i := by dsimp [cell]; omega
    have hm : (cell i-15)%2≠0 := by dsimp [cell]; omega
    simp [prefixWords,hl,he,hm]
  · intro i
    simp [paired,pref]

private lemma Banks.tmp {p x m} (h : Banks p x m) (i z : ℕ)
    (hi : i<9 ∧ i≠2 ∧ i≠3) : Banks p x (put m i z) := by
  rcases h with ⟨a,b,c,d,e,f,g⟩
  constructor
  · simpa [put, show 2≠i by omega] using a
  · simpa [put, show 3≠i by omega] using b
  · simpa [put, show 9≠i by omega] using c
  · simpa [put, show 10≠i by omega] using d
  · intro j hj
    simpa [put,show cell j ≠ i by dsimp [cell]; omega] using e j hj
  · intro j hj
    simpa [put,show cell j+1 ≠ i by dsimp [cell]; omega] using f j hj
  · intro j
    simpa [put,show j+cell p.length ≠ i by dsimp [cell]; omega] using g j

private lemma Banks.poke {p x m} (h : Banks p x m) (i z : ℕ) :
    Banks p (put x i z) (put m (i+cell p.length) z) := by
  obtain ⟨a,b,c,d,e,f,g⟩ := h
  constructor
  · simpa [put,show 2≠i+cell p.length by dsimp [cell]; omega] using a
  · simpa [put,show 3≠i+cell p.length by dsimp [cell]; omega] using b
  · simpa [put,show 9≠i+cell p.length by dsimp [cell]; omega] using c
  · simpa [put,show 10≠i+cell p.length by dsimp [cell]; omega] using d
  · intro j hj
    simpa [put,show cell j ≠ i+cell p.length by dsimp [cell]; omega] using e j hj
  · intro j hj
    simpa [put,show cell j+1 ≠ i+cell p.length by dsimp [cell]; omega] using f j hj
  · intro j
    simp [put,g]

private structure Aligned (p : List Ins) (s h : State) : Prop where
  loop : h.pc=0
  pc : h.mem 0=s.pc
  acc : h.mem 1=s.acc
  banks : Banks p s.mem h.mem

private lemma run_add (P : Code) (s : State) (i j : ℕ) :
    run P s (i+j) = run P (run P s i) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (step P) ih

private def front (p : List Ins) (m : Mem) (i : ℕ) (op : Ins) :=
  let m := put m 4 (cell i)
  let m := put m 5 (handler op)
  let m := put m 4 (cell i+1)
  let m := put m 6 (arg op)
  let m := put m 7 (arg op+cell p.length)
  put m 0 (i+1)

private lemma dispatch {p : List Ins} {s h : State} (ha : Aligned p s h) (hi : s.pc<p.length) :
    run U h 20 = ⟨handler (codeOf p s.pc), s.pc+1, front p h.mem s.pc (codeOf p s.pc)⟩ := by
  have ho := ha.banks.instr _ hi
  have hv := ha.banks.operand _ hi
  have hsub : ¬p.length-s.pc=0 := by omega
  have hn (k : ℕ) (hk : k < 16) : cell s.pc ≠ k := by dsimp [cell]; omega
  have hn' (k : ℕ) (hk : k < 16) : cell s.pc+1 ≠ k := by dsimp [cell]; omega
  simp (disch := decide) [run,step,U,ha.loop,ha.pc,ha.banks.len,hsub,
    ha.banks.one,ha.banks.offset,ha.banks.base,front,put,show s.pc+s.pc+16 = cell s.pc by rfl,hn,hn',ho,hv]


private structure Ready (p : List Ins) (s : State) (op : Ins) (m : Mem) : Prop where
  pc : m 0=s.pc+1
  acc : m 1=s.acc
  raw : m 6=arg op
  address : m 7=arg op+cell p.length
  banks : Banks p s.mem m

private lemma ready {p s h} (ha : Aligned p s h) (op : Ins) :
    Ready p s op (front p h.mem s.pc op) := by
  constructor
  · simp [front,put]
  · simp [front,put,ha.acc]
  · simp [front,put]
  · simp [front,put]
  · exact ((((((ha.banks.tmp _ _ (by decide)).tmp _ _ (by decide)).tmp _ _ (by decide)).tmp _ _
      (by decide)).tmp _ _ (by decide)).tmp _ _ (by decide))

private lemma read_self (m : Mem) (k z) : put m k z k = z := by simp [put]
private lemma read_other (m : Mem) (k z j) (h : j≠k) : put m k z j = m j := by simp [put,h]

set_option maxHeartbeats 2200000 in
private lemma handle {p s op m} (r : Ready p s op m) (hn : op≠.halt) :
    ∃ k : ℕ, k ≤ 6 ∧ Aligned p (step (fun _ => op) s) (run U ⟨handler op,s.pc+1,m⟩ k) := by
  have hbase (i j : ℕ) (hj : j<16) : j≠i+cell p.length := by dsimp [cell]; omega
  have hrev (i j : ℕ) (hj : j<16) : i+cell p.length≠j := (hbase i j hj).symm
  obtain ⟨h0,h1,h6,h7,b⟩ := r
  cases op
  case halt => exact (hn rfl).elim
  case' lit i => refine ⟨3,by decide,?_⟩
  case' read i => refine ⟨3,by decide,?_⟩
  case' write i => refine ⟨3,by decide,?_⟩
  case' load i => refine ⟨6,by decide,?_⟩
  case' store i => refine ⟨6,by decide,?_⟩
  case' add i => refine ⟨4,by decide,?_⟩
  case' sub i => refine ⟨6,by decide,?_⟩
  case' jump i => refine ⟨3,by decide,?_⟩
  case' indirect i => refine ⟨3,by decide,?_⟩
  case' zero i =>
    refine ⟨if s.acc=0 then 5 else 3,by split <;> decide,?_⟩
    split
  all_goals
    simp only [arg] at h6 h7
    constructor <;>
      simp (disch := first | decide | omega) [handler,run,step,U,b.base,b.data,
        read_self,read_other, *] <;>
      try rw [read_other _ _ _ _ (hrev _ _ (by decide)),b.data]
  all_goals
      first
      | assumption
      | exact Nat.add_comm _ _
      | repeat' first | apply Banks.tmp _ _ _ (by decide) | apply Banks.poke
        exact b

private lemma simulate {p : List Ins} {s h} (ha : Aligned p s h)
    (hn : ¬halted (codeOf p) s) :
    ∃ k : ℕ, 0<k ∧ k≤26 ∧ Aligned p (step (codeOf p) s) (run U h k) := by
  have hi : s.pc < p.length := by
    by_contra! he
    exact hn (by simp [halted,codeOf,List.getElem?_eq_none he])
  let op := codeOf p s.pc
  obtain ⟨k,hk,hs⟩ := handle (ready ha op) hn
  refine ⟨20+k,by omega,by omega,?_⟩
  rw [run_add,dispatch ha hi]
  have same : step (fun _ => op) s = step (codeOf p) s := by rfl
  simpa only [same,op] using hs

private lemma terminal {p : List Ins} {s h} (ha : Aligned p s h)
    (hs : halted (codeOf p) s) :
    ∃ k ≤ 21, halted U (run U h k) ∧ (run U h k).acc=s.acc ∧
      ∀ j, (run U h k).mem (cell p.length+j)=s.mem j := by
  by_cases hi : s.pc<p.length
  · refine ⟨21,by decide,?_⟩
    rw [show 21=20+1 by decide,run_add,dispatch ha hi]
    have b := ready ha (codeOf p s.pc)
    have he : codeOf p s.pc = .halt := hs
    rw [he] at b ⊢
    simp [handler,run,step,U,halted,b.acc]
    intro j; simpa [Nat.add_comm] using b.banks.data j
  · have hz : p.length-s.pc=0 := by omega
    refine ⟨4,by decide,?_⟩
    simp [run,step,U,halted,ha.loop,ha.pc,ha.acc,ha.banks.len,hz]
    intro j; simpa [Nat.add_comm] using ha.banks.data j


private lemma stable {P : Code} {s : State} (h : halted P s) (t : ℕ) : run P s t=s := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [run,ih,step,show P s.pc=.halt from h]

private lemma later {P : Code} {s : State} {j i : ℕ} (hj : j ≤ i)
    (h : halted P (run P s j)) : run P s i = run P s j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [run_add,stable h]

private lemma prefix_sim {p : List Ins} {s h} (ha : Aligned p s h) (t : ℕ)
    (hn : ∀ j < t, ¬halted (codeOf p) (run (codeOf p) s j)) :
    ∃ k, t≤k ∧ k≤26*t ∧ Aligned p (run (codeOf p) s t) (run U h k) := by
  induction t with
  | zero => exact ⟨0,le_rfl,by decide,ha⟩
  | succ t ih =>
    obtain ⟨k,hk,ht,ha'⟩ := ih (fun j hj => hn j (by omega))
    obtain ⟨d,hd,hbound,he⟩ := simulate ha' (hn t (by omega))
    exact ⟨k+d,by omega,by omega,by simpa only [run_add,run] using he⟩

private lemma finish_sim {p : List Ins} {s h} (ha : Aligned p s h) (t : ℕ)
    (ht : halted (codeOf p) (run (codeOf p) s t)) :
    ∃ j ≤ 26*(t+1), halted U (run U h j) ∧ (run U h j).acc=(run (codeOf p) s t).acc ∧
      ∀ i, (run U h j).mem (cell p.length+i)=(run (codeOf p) s t).mem i := by
  classical
  have ex : ∃ i, halted (codeOf p) (run (codeOf p) s i) := ⟨t,ht⟩
  have hj := Nat.find_spec ex
  have hjt := Nat.find_min' ex ht
  obtain ⟨k,hk,hb,ha'⟩ := prefix_sim ha (Nat.find ex) (fun i hi => Nat.find_min ex hi)
  obtain ⟨d,hd,stop,acc,data⟩ := terminal ha' hj
  refine ⟨k+d,by omega,?_⟩
  rw [run_add,later hjt hj]
  exact ⟨stop,acc,data⟩

private lemma reflects {p : List Ins} {s h} (ha : Aligned p s h)
    (stop : ∃ j, halted U (run U h j)) : ∃ t, halted (codeOf p) (run (codeOf p) s t) := by
  by_contra! hn
  obtain ⟨j,hj⟩ := stop
  obtain ⟨k,hjk,-,ha'⟩ := prefix_sim ha j (fun i _ => hn i)
  have he := later hjk hj
  have hpc := ha'.loop
  rw [he] at hpc
  exact (show U 0 ≠ .halt by decide) (hpc ▸ hj)

end OMA.P71320

open OMA.S_mo_71320 OMA.P71320

theorem OMA.solution : type_of% @OMA.S_mo_71320.main := by
  refine ⟨U,62,26,?_,?_⟩
  · intro i hi
    have : i=i-62+62 := by omega
    rw [this]; rfl
  · intro p
    refine ⟨prefixWords p,fun x => ?_⟩
    dsimp only
    obtain ⟨hp,ha,hb⟩ := init_mem p x
    have start : Aligned p (initial x) (initial (paired (prefixWords p) x)) := ⟨rfl,hp,ha,hb⟩
    have hlen : (prefixWords p).length=cell p.length := by simp [prefixWords]
    refine ⟨⟨?_,reflects start⟩,?_⟩
    · rintro ⟨t,ht⟩
      obtain ⟨j,-,hj,-⟩ := finish_sim start t ht
      exact ⟨j,hj⟩
    · intro t ht
      rw [hlen]
      exact finish_sim start t ht



