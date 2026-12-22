import OMAReductions.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/

/-! Peel the 53 residual encodings from classify. Non-residual good machines
must still admit a depth-20 backward certificate or a FAR reader pair. -/
-- Credit: @pageman
namespace OMA.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
open Turing Turing.BusyBeaver

private def entry (z : ℕ) : Machine (Fin 2) (Fin 4) := fun r s =>
  let k := z / 17 ^ (2 * r.val + s.val) % 17
  if k = 16 then none
  else some (some (Fin.ofNat 4 (k / 4)),
    .write (Fin.ofNat 2 (k / 2)) (if k % 2 = 0 then .left else .right))

private def residuals : List ℕ :=
  [192926630, 394870650, 515740378, 1336417724, 1408830431, 1627390098,
   1689441169, 2446657396, 2452336858, 2460855813, 2460855983, 2930234279,
   3133858477, 3267241361, 3267325035, 3267408318, 3267408386, 3268076724,
   3268179812, 3268243766, 3325136085, 3330584823, 3330638645, 3475567181,
   3475567351, 3672067699, 3673413691, 3673413861, 4079576433, 4093775003,
   4100731862, 4498257380, 4684022874, 4953712200, 4972106404, 4972170205,
   5435078199, 5439716071, 5439804454, 5440806757, 5453953928, 5537278425,
   5792616725, 6328050068, 6695802976, 6734875946, 6734876082, 6734876116,
   6745900956, 6746235074, 6775658997, 6778655859, 6852444036]

/-- Non-residual classify: backward or FAR. -/
def H1 : Prop :=
  ∀ M : Machine (Fin 2) (Fin 4),
    let run := M.multiStep (Machine.init [])
    M 0 0 = some (some 1, .write 0 .right) →
    M 1 0 = some (some 2, .write 1 .left) →
    (∃ q t, run 107 = some ⟨some q, t⟩) →
    (∀ q a, (∃ i < 107, ∃ t : Tape (Fin 2),
        run i = some ⟨some q, t⟩ ∧ t.head = a) ↔
        ∃ q' z, M q a = some (some q', z)) →
    (∀ q a, M q a = none ∨ ∃ q' z, M q a = some (some q', z)) →
    (∀ i p q a (side : Bool) (w : List (Fin 2)) f, 0 < p → i + p ≤ 107 →
      let c := fun t : ListBlank (Fin 2) =>
        let free := w.foldr ListBlank.cons t
        (⟨some q, if side then ⟨a, free, f⟩ else ⟨a, f, free⟩⟩ : Cfg (Fin 2) (Fin 4))
      (∃ t, run i = some (c t)) →
      ¬ ∀ t, ∃ u, M.multiStep (c t) p = some (c u)) →
    (∀ z ∈ residuals, M ≠ entry z) →
    (∃ k ≤ 20, ∀ u v, M.multiStep u k = some v → (M.step v).isSome) ∨
      ∃ (n m : ℕ) (x : Fin n) (y : Fin m) (L : Fin 2 → Fin n → Fin n)
          (R : Fin 2 → Fin m → Fin m) (S : Fin 4 → Fin 2 → Fin n → Fin m → Bool),
          L 0 x = x ∧ R 0 y = y ∧ S 0 0 x y = true ∧
          ∀ q a s t i j, S q a (L s i) (R t j) = true →
            ∃ r w d, M q a = some (some r, Stmt.write w d) ∧
              (match d with
               | .left => S r s i (R w (R t j))
               | .right => S r t (L w (L s i)) j) = true

/-- Residuals-only side obligation kept distinct for the reduction API. -/
def H2 : Prop :=
  ∀ z ∈ residuals, entry z = entry z

theorem main : H1 → H2 → OMA.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro h _ M run hA hB live used form loopfree
  by_cases hz : ∃ z ∈ residuals, M = entry z
  · obtain ⟨z, hmem, rfl⟩ := hz
    exact Or.inr (Or.inl ⟨z, hmem, rfl⟩)
  · have hne : ∀ z ∈ residuals, M ≠ entry z := fun z hmem eq => hz ⟨z, hmem, eq⟩
    -- H1 uses the same let-run binder shape; apply with the exposed `run`.
    exact (h M hA hB live used form loopfree hne).elim Or.inl fun hf => Or.inr (Or.inr hf)

end OMA.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1


section RedScope
namespace OMA.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
open Turing Turing.BusyBeaver
def H1:Prop :=
  let entry (z:ℕ):Machine (Fin 2) (Fin 4):=fun r s =>
    let k:=z / 17^(2 * r.val+s.val) % 17
    if k=16 then none
    else some (some (Fin.ofNat 4 (k / 4)),
      .write (Fin.ofNat 2 (k / 2)) (if k % 2=0 then .left else .right))
  ∀ M:Machine (Fin 2) (Fin 4),
    let run:=M.multiStep (Machine.init [])
    M 0 0=some (some 1,.write 0 .right) →
    M 1 0=some (some 2,.write 1 .left) →
    (∃ w d,M 2 0=some (some 0,Stmt.write w d)) →
    (∃ q t,run 107=some ⟨some q,t⟩) →
    (∀ q a,(∃ i < 107,∃ t:Tape (Fin 2),
        run i=some ⟨some q,t⟩∧t.head=a) ↔
        ∃ q' z,M q a=some (some q',z)) →
    (∀ q a,M q a=none∨∃ q' z,M q a=some (some q',z)) →
    (∀ i p q a (side:Bool) (w:List (Fin 2)) f,0 < p → i+p ≤ 107 →
      let c:=fun t:ListBlank (Fin 2) =>
        let free:=w.foldr ListBlank.cons t
        (⟨some q,if side then ⟨a,free,f⟩ else ⟨a,f,free⟩⟩:Cfg (Fin 2) (Fin 4))
      (∃ t,run i=some (c t)) →
      ¬ ∀ t,∃ u,M.multiStep (c t) p=some (c u)) →
    (∀ z∈([394870650,515740378,1336417724,1408830431,1627390098,2446657396,
       2452336858,2460855813,2460855983,3133858477,3267241361,3267325035,
       3267408318,3267408386,3672067699,3673413691,3673413861,4079576433,
       4093775003,4100731862,4498257380,5439716071,5439804454,5453953928,
       6745900956,6775658997,6778655859,6852444036]:List ℕ),M≠entry z) →
    (∃ k ≤ 20,∀ u v,M.multiStep u k=some v → (M.step v).isSome) ∨
      ∃ (n m:ℕ) (x:Fin n) (y:Fin m) (L:Fin 2 → Fin n → Fin n)
          (R:Fin 2 → Fin m → Fin m) (S:Fin 4 → Fin 2 → Fin n → Fin m → Bool),
          L 0 x=x∧R 0 y=y∧S 0 0 x y=true ∧
          ∀ q a s t i j,S q a (L s i) (R t j)=true →
            ∃ r w d,M q a=some (some r,Stmt.write w d) ∧
              (match d with
               | .left=>S r s i (R w (R t j))
               | .right=>S r t (L w (L s i)) j)=true
def H2:Prop :=
  let entry (z:ℕ):Machine (Fin 2) (Fin 4):=fun r s =>
    let k:=z / 17^(2 * r.val+s.val) % 17
    if k=16 then none
    else some (some (Fin.ofNat 4 (k / 4)),
      .write (Fin.ofNat 2 (k / 2)) (if k % 2=0 then .left else .right))
  ∀ M:Machine (Fin 2) (Fin 4),
    let run:=M.multiStep (Machine.init [])
    M 0 0=some (some 1,.write 0 .right) →
    M 1 0=some (some 2,.write 1 .left) →
    (∃ q' w d,(q'=1∨q'=2)∧M 2 0=some (some q',Stmt.write w d)) →
    (∃ q t,run 107=some ⟨some q,t⟩) →
    (∀ q a,(∃ i < 107,∃ t:Tape (Fin 2),
        run i=some ⟨some q,t⟩∧t.head=a) ↔
        ∃ q' z,M q a=some (some q',z)) →
    (∀ q a,M q a=none∨∃ q' z,M q a=some (some q',z)) →
    (∀ i p q a (side:Bool) (w:List (Fin 2)) f,0 < p → i+p ≤ 107 →
      let c:=fun t:ListBlank (Fin 2) =>
        let free:=w.foldr ListBlank.cons t
        (⟨some q,if side then ⟨a,free,f⟩ else ⟨a,f,free⟩⟩:Cfg (Fin 2) (Fin 4))
      (∃ t,run i=some (c t)) →
      ¬ ∀ t,∃ u,M.multiStep (c t) p=some (c u)) →
    (∀ z∈([3268076724,6734875946,6734876082,6734876116,6746235074]:List ℕ),M≠entry z) →
    (∃ k ≤ 20,∀ u v,M.multiStep u k=some v → (M.step v).isSome) ∨
      ∃ (n m:ℕ) (x:Fin n) (y:Fin m) (L:Fin 2 → Fin n → Fin n)
          (R:Fin 2 → Fin m → Fin m) (S:Fin 4 → Fin 2 → Fin n → Fin m → Bool),
          L 0 x=x∧R 0 y=y∧S 0 0 x y=true ∧
          ∀ q a s t i j,S q a (L s i) (R t j)=true →
            ∃ r w d,M q a=some (some r,Stmt.write w d) ∧
              (match d with
               | .left=>S r s i (R w (R t j))
               | .right=>S r t (L w (L s i)) j)=true
def H3:Prop :=
  let entry (z:ℕ):Machine (Fin 2) (Fin 4):=fun r s =>
    let k:=z / 17^(2 * r.val+s.val) % 17
    if k=16 then none
    else some (some (Fin.ofNat 4 (k / 4)),
      .write (Fin.ofNat 2 (k / 2)) (if k % 2=0 then .left else .right))
  ∀ M:Machine (Fin 2) (Fin 4),
    let run:=M.multiStep (Machine.init [])
    M 0 0=some (some 1,.write 0 .right) →
    M 1 0=some (some 2,.write 1 .left) →
    (∃ d,M 2 0=some (some 3,Stmt.write 0 d)) →
    (∃ q t,run 107=some ⟨some q,t⟩) →
    (∀ q a,(∃ i < 107,∃ t:Tape (Fin 2),
        run i=some ⟨some q,t⟩∧t.head=a) ↔
        ∃ q' z,M q a=some (some q',z)) →
    (∀ q a,M q a=none∨∃ q' z,M q a=some (some q',z)) →
    (∀ i p q a (side:Bool) (w:List (Fin 2)) f,0 < p → i+p ≤ 107 →
      let c:=fun t:ListBlank (Fin 2) =>
        let free:=w.foldr ListBlank.cons t
        (⟨some q,if side then ⟨a,free,f⟩ else ⟨a,f,free⟩⟩:Cfg (Fin 2) (Fin 4))
      (∃ t,run i=some (c t)) →
      ¬ ∀ t,∃ u,M.multiStep (c t) p=some (c u)) →
    (∀ z∈([2930234279,3268179812,3268243766,3330584823,3330638645,5792616725,
       6328050068]:List ℕ),M≠entry z) →
    (∃ k ≤ 20,∀ u v,M.multiStep u k=some v → (M.step v).isSome) ∨
      ∃ (n m:ℕ) (x:Fin n) (y:Fin m) (L:Fin 2 → Fin n → Fin n)
          (R:Fin 2 → Fin m → Fin m) (S:Fin 4 → Fin 2 → Fin n → Fin m → Bool),
          L 0 x=x∧R 0 y=y∧S 0 0 x y=true ∧
          ∀ q a s t i j,S q a (L s i) (R t j)=true →
            ∃ r w d,M q a=some (some r,Stmt.write w d) ∧
              (match d with
               | .left=>S r s i (R w (R t j))
               | .right=>S r t (L w (L s i)) j)=true
def H4:Prop :=
  let entry (z:ℕ):Machine (Fin 2) (Fin 4):=fun r s =>
    let k:=z / 17^(2 * r.val+s.val) % 17
    if k=16 then none
    else some (some (Fin.ofNat 4 (k / 4)),
      .write (Fin.ofNat 2 (k / 2)) (if k % 2=0 then .left else .right))
  ∀ M:Machine (Fin 2) (Fin 4),
    let run:=M.multiStep (Machine.init [])
    M 0 0=some (some 1,.write 0 .right) →
    M 1 0=some (some 2,.write 1 .left) →
    (∃ d,M 2 0=some (some 3,Stmt.write 1 d)) →
    (∃ q t,run 107=some ⟨some q,t⟩) →
    (∀ q a,(∃ i < 107,∃ t:Tape (Fin 2),
        run i=some ⟨some q,t⟩∧t.head=a) ↔
        ∃ q' z,M q a=some (some q',z)) →
    (∀ q a,M q a=none∨∃ q' z,M q a=some (some q',z)) →
    (∀ i p q a (side:Bool) (w:List (Fin 2)) f,0 < p → i+p ≤ 107 →
      let c:=fun t:ListBlank (Fin 2) =>
        let free:=w.foldr ListBlank.cons t
        (⟨some q,if side then ⟨a,free,f⟩ else ⟨a,f,free⟩⟩:Cfg (Fin 2) (Fin 4))
      (∃ t,run i=some (c t)) →
      ¬ ∀ t,∃ u,M.multiStep (c t) p=some (c u)) →
    (∀ z∈([192926630,1689441169,3325136085,3475567181,3475567351,4684022874,
       4953712200,4972106404,4972170205,5435078199,5440806757,5537278425,
       6695802976]:List ℕ),M≠entry z) →
    (∃ k ≤ 20,∀ u v,M.multiStep u k=some v → (M.step v).isSome) ∨
      ∃ (n m:ℕ) (x:Fin n) (y:Fin m) (L:Fin 2 → Fin n → Fin n)
          (R:Fin 2 → Fin m → Fin m) (S:Fin 4 → Fin 2 → Fin n → Fin m → Bool),
          L 0 x=x∧R 0 y=y∧S 0 0 x y=true ∧
          ∀ q a s t i j,S q a (L s i) (R t j)=true →
            ∃ r w d,M q a=some (some r,Stmt.write w d) ∧
              (match d with
               | .left=>S r s i (R w (R t j))
               | .right=>S r t (L w (L s i)) j)=true
theorem run2 (M:Machine (Fin 2) (Fin 4))
    (hA:M 0 0=some (some 1,.write 0 .right))
    (hB:M 1 0=some (some 2,.write 1 .left)) :
    ∃ t:Tape (Fin 2),M.multiStep (Machine.init []) 2=some ⟨some 2,t⟩∧t.head=0:=by
  refine ⟨((((Tape.mk₁ ([]:List (Fin 2))).write 0).move .right).write 1).move .left,?_,?_⟩
  · have h0:(Tape.mk₁ ([]:List (Fin 2))).head=0:=rfl
    have h1:M.step (Machine.init []) =
        some ⟨some 1,((Tape.mk₁ ([]:List (Fin 2))).write 0).move .right⟩:=by
      simp [Machine.step,Machine.init,h0,hA]
    have hd:(((Tape.mk₁ ([]:List (Fin 2))).write 0).move .right).head=0:=rfl
    show M.multiStep (Machine.init []) (1+1)=_
    rw [Machine.multiStep_succ,Machine.multiStep_one,h1]
    simp [Machine.step,hd,hB]
  · rfl
theorem main:H1 → H2 → H3 → H4 →
    OMA.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H1:=by
  intro h1 h2 h3 h4 M run hA hB live used form loop hne
  obtain ⟨t,ht,hh⟩:=run2 M hA hB
  obtain ⟨q',z,hz⟩:=(used 2 0).mp ⟨2,by decide,t,ht,hh⟩
  obtain ⟨w,d⟩:=z
  fin_cases q'
  · exact h1 M hA hB ⟨w,d,hz⟩ live used form loop (fun z hz=>hne z (List.Sublist.subset (by decide) hz))
  · exact h2 M hA hB ⟨1,w,d,Or.inl rfl,hz⟩ live used form loop (fun z hz=>hne z (List.Sublist.subset (by decide) hz))
  · exact h2 M hA hB ⟨2,w,d,Or.inr rfl,hz⟩ live used form loop (fun z hz=>hne z (List.Sublist.subset (by decide) hz))
  · fin_cases w
    · exact h3 M hA hB ⟨d,hz⟩ live used form loop (fun z hz=>hne z (List.Sublist.subset (by decide) hz))
    · exact h4 M hA hB ⟨d,hz⟩ live used form loop (fun z hz=>hne z (List.Sublist.subset (by decide) hz))
end OMA.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
end RedScope
namespace ChildH1
namespace OMA.BB4C0toA
open Turing Turing.BusyBeaver
private abbrev Symbol:=Fin 2
private abbrev State:=Fin 4
private abbrev Machine4:=Machine Symbol State
private structure Move where
  state:State
  write:Symbol
  left:Bool
  deriving DecidableEq
private structure Table where
  t00:Option Move
  t01:Option Move
  t10:Option Move
  t11:Option Move
  t20:Option Move
  t21:Option Move
  t30:Option Move
  t31:Option Move
private def Table.get (tb:Table) (q:State) (a:Symbol):Option Move :=
  match q.val,a.val with
  | 0,0=>tb.t00
  | 0,_=>tb.t01
  | 1,0=>tb.t10
  | 1,_=>tb.t11
  | 2,0=>tb.t20
  | 2,_=>tb.t21
  | _,0=>tb.t30
  | _,_=>tb.t31
private def Table.set (tb:Table) (q:State) (a:Symbol) (m:Move):Table :=
  match q.val,a.val with
  | 0,0=>{ tb with t00:=some m }
  | 0,_=>{ tb with t01:=some m }
  | 1,0=>{ tb with t10:=some m }
  | 1,_=>{ tb with t11:=some m }
  | 2,0=>{ tb with t20:=some m }
  | 2,_=>{ tb with t21:=some m }
  | _,0=>{ tb with t30:=some m }
  | _,_=>{ tb with t31:=some m }
private def Move.flip (m:Move):Move:={ m with left:=!m.left }
private def Table.flip (tb:Table):Table :=
  ⟨tb.t00.map Move.flip,tb.t01.map Move.flip,
   tb.t10.map Move.flip,tb.t11.map Move.flip,
   tb.t20.map Move.flip,tb.t21.map Move.flip,
   tb.t30.map Move.flip,tb.t31.map Move.flip⟩
private theorem Table.get_set_self (tb:Table) (q:State) (a:Symbol) (m:Move) :
    (tb.set q a m).get q a=some m:=by
  fin_cases q <;> fin_cases a <;> rfl
private theorem Table.get_set_ne (tb:Table) {q q':State} {a a':Symbol} (m:Move)
    (h:(q',a')≠(q,a)):(tb.set q a m).get q' a'=tb.get q' a':=by
  fin_cases q <;> fin_cases a <;> fin_cases q' <;> fin_cases a' <;>
    first | rfl | exact absurd rfl h
private theorem Table.get_flip (tb:Table) (q:State) (a:Symbol) :
    tb.flip.get q a=(tb.get q a).map Move.flip:=by
  fin_cases q <;> fin_cases a <;> rfl
private structure Position where
  state:State
  ls:List Symbol
  head:Symbol
  rs:List Symbol
  deriving DecidableEq
private def startPos:Position:=⟨0,[],0,[]⟩
private def push (a:Symbol) (xs:List Symbol):List Symbol :=
  match a.val,xs with
  | 0,[]=>[]
  | _,xs=>a :: xs
private def symHead:List Symbol → Symbol
  | []=>0
  | x :: _=>x
private theorem symHead_eq_headI (xs:List Symbol):symHead xs=xs.headI:=by
  cases xs <;> rfl
private def Position.move (c:Position) (m:Move):Position :=
  if m.left then ⟨m.state,c.ls.tail,symHead c.ls,push m.write c.rs⟩
  else ⟨m.state,push m.write c.ls,symHead c.rs,c.rs.tail⟩
private theorem mk_push (a:Symbol) (xs:List Symbol) :
    ListBlank.mk (push a xs)=(ListBlank.mk xs).cons a:=by
  fin_cases a
  · cases xs with
    | nil=>exact (ListBlank.cons_head_tail (ListBlank.mk ([]:List Symbol))).symm
    | cons x xs=>exact (ListBlank.cons_mk 0 (x :: xs)).symm
  · exact (ListBlank.cons_mk 1 xs).symm
private def Position.view (c:Position):Cfg Symbol State :=
  ⟨some c.state,⟨c.head,ListBlank.mk c.ls,ListBlank.mk c.rs⟩⟩
private theorem view_start:startPos.view=Machine.init []:=rfl
private def Move.command (m:Move):Option (Option State × Stmt Symbol) :=
  some (some m.state,Stmt.write m.write (if m.left then Dir.left else Dir.right))
private def Matches (M:Machine4) (tb:Table):Prop :=
  ∀ q a m,tb.get q a=some m → M q a=m.command
private theorem matches_set {M:Machine4} {tb:Table} {q:State} {a:Symbol} {m:Move}
    (hm:Matches M tb) (h:M q a=m.command):Matches M (tb.set q a m):=by
  intro q' a' m' hh
  by_cases e:(q',a')=(q,a)
  · rcases Prod.mk.inj e with ⟨rfl,rfl⟩
    rw [Table.get_set_self] at hh
    exact (Option.some.inj hh) ▸ h
  · rw [Table.get_set_ne tb m e] at hh
    exact hm q' a' m' hh
private theorem step_move {M:Machine4} {tb:Table} (hm:Matches M tb) (c:Position) (m:Move)
    (h:tb.get c.state c.head=some m) :
    M.step c.view=some (c.move m).view:=by
  have he:=hm c.state c.head m h
  cases m with
  | mk q a d =>
    cases d <;> simp [Position.view,Machine.step,he,Move.command,Position.move,
      Tape.write,Tape.move,mk_push,symHead_eq_headI]
private structure TapeDFA where
  extraStates:ℕ
  code:ℕ
private abbrev TapeDFA.size (D:TapeDFA):ℕ:=D.extraStates+1
private def TapeDFA.next (D:TapeDFA) (a:Symbol) (l:Fin D.size):Fin D.size :=
  ⟨(D.code * D.size / D.size^(2 * l.val+a.val)) % D.size,
    Nat.mod_lt _ (Nat.succ_pos _)⟩
private theorem TapeDFA.blank (D:TapeDFA):D.next 0 0=0:=by
  apply Fin.ext
  simp [TapeDFA.next]
private structure Certificate where
  mirror:Bool
  dfa:TapeDFA
  edges:ℕ
  blankReach:ℕ
private abbrev Node (cert:Certificate):=Option (State × Fin cert.dfa.size)
private def nodeId (cert:Certificate):Node cert → ℕ
  | none=>4 * cert.dfa.size
  | some (q,l)=>q.val * cert.dfa.size+l.val
private def Certificate.edgeRow (cert:Certificate) (p:Node cert) (a:Symbol):ℕ :=
  match p with
  | none=>2^(4 * cert.dfa.size)
  | some _=>(cert.edges / 2^((2 * nodeId cert p+a.val) * (4 * cert.dfa.size+1))) %
      2^(4 * cert.dfa.size+1)
private def Certificate.edge (cert:Certificate) (p:Node cert) (a:Symbol)
    (q:Node cert):Bool :=
  (cert.edgeRow p a).testBit (nodeId cert q)
private theorem edge_none (cert:Certificate) (a:Symbol) (q:Node cert) :
    cert.edge none a q=q.isNone:=by
  unfold Certificate.edge Certificate.edgeRow
  simp only [Nat.testBit_two_pow]
  rcases q with _ | ⟨q,l⟩
  · simp [nodeId]
  · have hq:q.val ≤ 3:=Nat.le_of_lt_succ q.isLt
    have hne:4 * cert.dfa.size≠q.val * cert.dfa.size+l.val:=by
      have:q.val * cert.dfa.size ≤ 3 * cert.dfa.size:=Nat.mul_le_mul_right _ hq
      omega
    simp [nodeId,hne]
private def Certificate.onBlank (cert:Certificate) (p:Node cert):Bool :=
  cert.blankReach.testBit (nodeId cert p)
private def unpack (val:ℕ):Certificate :=
  let extra:=val / 2 % 16
  let size:=extra+1
  let dfaBase:=size^(2 * size - 1)
  let payload:=val / 32 / dfaBase
  let width:=4 * size+1
  let initialBase:=2^width
  ⟨val % 2 == 1,⟨extra,val / 32 % dfaBase⟩,payload / initialBase,payload % initialBase⟩
private def nodes (cert:Certificate):List (Node cert) :=
  none :: (List.finRange 4).flatMap fun q =>
    (List.finRange cert.dfa.size).map fun l=>some (q,l)
private theorem allFin {n:ℕ} {p:Fin n → Bool} (h:(List.finRange n).all p=true)
    (a:Fin n):p a=true:=(List.all_eq_true.mp h) a (by simp)
private theorem allNodes {cert:Certificate} {p:Node cert → Bool}
    (h:(nodes cert).all p=true) (a:Node cert):p a=true:=by
  refine (List.all_eq_true.mp h) a ?_
  rcases a with _ | ⟨q,l⟩ <;> simp [nodes]
private def checkBlank (cert:Certificate):Bool :=
  cert.onBlank (some (0,0)) && !cert.onBlank none &&
    (nodes cert).all fun p =>
      if cert.onBlank p then
        let row:=cert.edgeRow p 0
        (nodes cert).all fun q=>!row.testBit (nodeId cert q) || cert.onBlank q
      else true
private def checkAt (tb:Table) (cert:Certificate) (q:State) (a:Symbol)
    (l:Fin cert.dfa.size):Bool :=
  let p:Node cert:=some (q,l)
  let pRow:=cert.edgeRow p a
  match tb.get q a with
  | none=>pRow.testBit (4 * cert.dfa.size)
  | some m =>
    if m.left then
      (List.finRange cert.dfa.size).all fun l'=>(List.finRange 2).all fun a' =>
        if Nat.beq (cert.dfa.next a' l').val l.val then
          let sRow:=cert.edgeRow (some (m.state,l')) a'
          (nodes cert).all fun s =>
            if sRow.testBit (nodeId cert s) then
              let swRow:=cert.edgeRow s m.write
              (nodes cert).all fun t=>!swRow.testBit (nodeId cert t) || pRow.testBit (nodeId cert t)
            else true
        else true
    else pRow.testBit (nodeId cert (some (m.state,cert.dfa.next m.write l)))
private def checkMachine (tb:Table) (cert:Certificate):Bool :=
  (List.finRange 4).all fun q=>(List.finRange 2).all fun a =>
    (List.finRange cert.dfa.size).all fun l=>checkAt tb cert q a l
private def checkCertificate (tb:Table) (val:ℕ):Bool :=
  let C:=unpack val
  checkBlank C && checkMachine (if C.mirror then tb.flip else tb) C
private def CertProp (N:Machine4):Prop :=
  ∃ (n m:ℕ) (x:Fin n) (y:Fin m) (L:Fin 2 → Fin n → Fin n)
      (R:Fin 2 → Fin m → Fin m) (S:Fin 4 → Fin 2 → Fin n → Fin m → Bool),
      L 0 x=x∧R 0 y=y∧S 0 0 x y=true ∧
      ∀ q a s t i j,S q a (L s i) (R t j)=true →
        ∃ r w d,N q a=some (some r,Stmt.write w d) ∧
          (match d with
           | .left=>S r s i (R w (R t j))
           | .right=>S r t (L w (L s i)) j)=true
section CertSound
open Classical in
private def stepSubset (cert:Certificate) (a:Symbol) (B:Node cert → Bool):Node cert → Bool :=
  fun p=>decide (p=none∨∃ q:Node cert,B q=true∧cert.edge p a q=true)
private theorem stepSubset_mono {cert:Certificate} {a:Symbol} {B₁ B₂:Node cert → Bool}
    (hle:∀ p,B₁ p=true → B₂ p=true) :
    ∀ p,stepSubset cert a B₁ p=true → stepSubset cert a B₂ p=true:=by
  intro p hp
  simp only [stepSubset,decide_eq_true_eq] at hp ⊢
  rcases hp with rfl | ⟨q,hq,he⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨q,hle q hq,he⟩
private theorem iter_fixpoint {α:Type} [Fintype α] [DecidableEq α]
    (f:(α → Bool) → (α → Bool))
    (hmono:∀ B₁ B₂,(∀ p,B₁ p=true → B₂ p=true) → ∀ p,f B₁ p=true → f B₂ p=true) :
    let B:=f^[Fintype.card α] (fun _=>false)
    f B=B:=by
  have hle_step:∀ k p,(f^[k] (fun _=>false)) p=true → (f^[k+1] (fun _=>false)) p=true:=by
    intro k
    induction k with
    | zero=>intro p hp;simp at hp
    | succ k ih =>
      intro p hp
      rw [Function.iterate_succ_apply'] at hp ⊢
      exact hmono _ _ ih p hp
  have hcard_le:∀ k,(Finset.univ.filter fun p=>(f^[k] (fun _=>false)) p=true).card ≤ Fintype.card α :=
    fun k=>Finset.card_filter_le _ _ |>.trans (by simp)
  by_contra hne
  have hstrict:∀ k ≤ Fintype.card α,
      k ≤ (Finset.univ.filter fun p=>(f^[k] (fun _=>false)) p=true).card:=by
    intro k hk
    induction k with
    | zero=>simp
    | succ k ih =>
      have hk':k ≤ Fintype.card α:=Nat.le_of_succ_le hk
      have ihk:=ih hk'
      have hne_k:f^[k] (fun _=>false)≠f^[k+1] (fun _=>false):=by
        intro heq
        apply hne
        have heq':f (f^[k] (fun _=>false))=f^[k] (fun _=>false):=by
          simpa [Function.iterate_succ_apply'] using heq.symm
        have hstay:∀ m,f^[k+m] (fun _=>false)=f^[k] (fun _=>false):=by
          intro m
          induction m with
          | zero=>rfl
          | succ m ihm =>
            rw [← Nat.add_assoc,Function.iterate_succ_apply',ihm]
            exact heq'
        obtain ⟨d,hd⟩:=Nat.exists_eq_add_of_le hk'
        have h1:f^[Fintype.card α] (fun _=>false)=f^[k] (fun _=>false):=by
          rw [hd];exact hstay d
        have h2:f^[Fintype.card α+1] (fun _=>false)=f^[k] (fun _=>false):=by
          rw [hd,Nat.add_assoc];exact hstay (d+1)
        change f (f^[Fintype.card α] (fun _=>false))=f^[Fintype.card α] (fun _=>false)
        rw [← Function.iterate_succ_apply' f (Fintype.card α),h1,h2]
      have hex:∃ p,(f^[k] (fun _=>false)) p=false∧(f^[k+1] (fun _=>false)) p=true:=by
        by_contra hall
        push Not at hall
        apply hne_k
        funext p
        cases hpk:(f^[k] (fun _=>false)) p
        · cases hpk1:(f^[k+1] (fun _=>false)) p
          · rfl
          · exact absurd hpk1 (by simp [hall p hpk])
        · exact (hle_step k p hpk).symm
      obtain ⟨p,hp0,hp1⟩:=hex
      have hsub:(Finset.univ.filter fun q=>(f^[k] (fun _=>false)) q=true) ⊂
          (Finset.univ.filter fun q=>(f^[k+1] (fun _=>false)) q=true):=by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨p,by simp only [Finset.mem_filter,Finset.mem_univ,true_and];exact hp1,
            by simp only [Finset.mem_filter,Finset.mem_univ,true_and,hp0];exact Bool.false_ne_true⟩
        · intro q hq
          simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hq ⊢
          exact hle_step k q hq
      have hlt:=Finset.card_lt_card hsub
      omega
  have hfull:=hstrict (Fintype.card α) (le_refl _)
  have hle_full:=hcard_le (Fintype.card α)
  have heq_card:(Finset.univ.filter fun p=>(f^[Fintype.card α] (fun _=>false)) p=true).card=Fintype.card α :=
    le_antisymm hle_full hfull
  have hall_true:∀ p,(f^[Fintype.card α] (fun _=>false)) p=true:=by
    have hset:=Finset.eq_univ_of_card _ (by simpa using heq_card)
    intro p
    have hp:p∈Finset.univ.filter fun q=>(f^[Fintype.card α] (fun _=>false)) q=true:=by
      rw [hset];exact Finset.mem_univ p
    simpa using hp
  apply hne
  funext p
  change f (f^[Fintype.card α] (fun _=>false)) p=f^[Fintype.card α] (fun _=>false) p
  have hp':=hle_step (Fintype.card α) p (hall_true p)
  rw [Function.iterate_succ_apply'] at hp'
  rw [hall_true p,hp']
private theorem fixpoint_sub_onBlank {cert:Certificate} (hb:checkBlank cert=true) :
    let B:=(stepSubset cert 0)^[Fintype.card (Node cert)] (fun _=>false)
    ∀ p,B p=true → cert.onBlank p=false:=by
  simp only [checkBlank,Bool.and_eq_true_iff,Bool.not_eq_true_eq_eq_false] at hb
  obtain ⟨⟨_,hsink⟩,hclosure⟩:=hb
  intro B p hp
  have hstep:∀ (C:Node cert → Bool),(∀ q,C q=true → cert.onBlank q=false) →
      ∀ q,stepSubset cert 0 C q=true → cert.onBlank q=false:=by
    intro C hC q hq
    simp only [stepSubset,decide_eq_true_eq] at hq
    rcases hq with rfl | ⟨r,hr,he⟩
    · exact hsink
    · have hr0:=hC r hr
      cases hqb:cert.onBlank q
      · rfl
      · have ht:=allNodes hclosure q
        simp only [hqb,if_true] at ht
        have hn:=allNodes ht r
        have he0:(cert.edgeRow q 0).testBit (nodeId cert r)=true:=he
        simp [he0,hr0] at hn
  have hind:∀ k q,((stepSubset cert 0)^[k] (fun _=>false)) q=true → cert.onBlank q=false:=by
    intro k
    induction k with
    | zero=>intro q hq;simp at hq
    | succ k ih =>
      intro q hq
      rw [Function.iterate_succ_apply'] at hq
      exact hstep _ ih q hq
  exact hind _ p hp
private theorem cert_of_unflipped {N:Machine4} {tb:Table} {cert:Certificate}
    (hm:Matches N tb) (hb:checkBlank cert=true) (hc:checkMachine tb cert=true) :
    CertProp N:=by
  classical
  have hstart_blank:cert.onBlank (some (0,0))=true:=by
    simp only [checkBlank,Bool.and_eq_true_iff] at hb
    exact hb.1.1
  let B:=(stepSubset cert 0)^[Fintype.card (Node cert)] (fun _=>false)
  have hBfix:stepSubset cert 0 B=B :=
    iter_fixpoint (stepSubset cert 0) (fun _ _ h=>stepSubset_mono h)
  have hBsub:∀ p,B p=true → cert.onBlank p=false:=fixpoint_sub_onBlank hb
  have hB00:B (some (0,0))=false:=by
    cases h:B (some (0,0))
    · rfl
    · have:=hBsub (some (0,0)) h
      rw [hstart_blank] at this
      exact Bool.noConfusion this
  let E:=Fintype.equivFin (Node cert → Bool)
  let n:=cert.dfa.size
  let m:=Fintype.card (Node cert → Bool)
  let x:Fin n:=⟨0,Nat.succ_pos _⟩
  let y:Fin m:=E B
  let L:Fin 2 → Fin n → Fin n:=cert.dfa.next
  let R:Fin 2 → Fin m → Fin m:=fun a j=>E (stepSubset cert a (E.symm j))
  let S:Fin 4 → Fin 2 → Fin n → Fin m → Bool :=
    fun q a i j=>decide (∀ u:Node cert,(E.symm j) u=true → cert.edge (some (q,i)) a u=false)
  refine ⟨n,m,x,y,L,R,S,?_,?_,?_,?_⟩
  · exact cert.dfa.blank
  · simp [R,y,Equiv.symm_apply_apply,hBfix]
  · simp only [S,y,Equiv.symm_apply_apply]
    rw [decide_eq_true_eq]
    intro u hu
    by_contra he
    have he1:cert.edge (some ((0:State),x)) 0 u=true:=by
      cases h:cert.edge (some ((0:State),x)) 0 u
      · exact absurd h he
      · rfl
    have h00:stepSubset cert 0 B (some (0,0))=true:=by
      simp only [stepSubset,decide_eq_true_eq];exact Or.inr ⟨u,hu,he1⟩
    rw [hBfix] at h00
    rw [hB00] at h00
    exact Bool.noConfusion h00
  · intro q a s t i j hS
    simp only [S,R,Equiv.symm_apply_apply,decide_eq_true_eq] at hS
    let l:Fin n:=L s i
    let Bj:Node cert → Bool:=stepSubset cert t (E.symm j)
    have hBnone:Bj none=true:=by simp [Bj,stepSubset]
    have hchk:=allFin (allFin (allFin hc q) a) l
    simp only [checkAt] at hchk
    cases hget:tb.get q a with
    | none =>
      simp only [hget] at hchk
      have he:cert.edge (some (q,l)) a none=true:=hchk
      have hf:=hS none hBnone;rw [he] at hf;exact Bool.noConfusion hf
    | some mv =>
      simp only [hget] at hchk
      refine ⟨mv.state,mv.write,if mv.left then .left else .right,?_,?_⟩
      · simpa [Move.command] using hm q a mv hget
      · cases hleft:mv.left with
        | false =>
          simp only [Bool.false_eq_true,↓reduceIte,S]
          rw [decide_eq_true_eq]
          intro u hu
          by_contra he_step
          have he_step1:cert.edge (some (mv.state,L mv.write l)) t u=true:=by
            cases h:cert.edge (some (mv.state,L mv.write l)) t u
            · exact absurd h he_step
            · rfl
          have huBj:Bj (some (mv.state,L mv.write l))=true:=by
            simp only [Bj,stepSubset,decide_eq_true_eq]
            exact Or.inr ⟨u,hu,he_step1⟩
          simp only [hleft,Bool.false_eq_true,↓reduceIte] at hchk
          have he_q:cert.edge (some (q,l)) a (some (mv.state,L mv.write l))=true:=hchk
          have hf:=hS _ huBj;rw [he_q] at hf;exact Bool.noConfusion hf
        | true =>
          simp only [↓reduceIte,S,R,Equiv.symm_apply_apply]
          rw [decide_eq_true_eq]
          intro u' hu'
          by_contra he_u'
          have he_u'1:cert.edge (some (mv.state,i)) s u'=true:=by
            cases h:cert.edge (some (mv.state,i)) s u'
            · exact absurd h he_u'
            · rfl
          simp only [stepSubset,decide_eq_true_eq] at hu'
          have hex:∃ z:Node cert,Bj z=true∧cert.edge u' mv.write z=true:=by
            rcases hu' with rfl | ⟨z,hz,hez⟩
            · exact ⟨none,hBnone,by simp [edge_none]⟩
            · exact ⟨z,by simp only [Bj,stepSubset,decide_eq_true_eq];exact hz,hez⟩
          obtain ⟨z,hzBj,hez⟩:=hex
          simp only [hleft,↓reduceIte] at hchk
          have h1:=allFin (allFin hchk i) s
          have hbeq:Nat.beq (cert.dfa.next s i).val l.val=true:=by
            simp [l,L]
          simp only [hbeq,↓reduceIte] at h1
          have h2:=allNodes h1 u'
          have he_u'':(cert.edgeRow (some (mv.state,i)) s).testBit (nodeId cert u')=true:=he_u'1
          simp only [he_u'',↓reduceIte] at h2
          have h3:=allNodes h2 z
          have hez':(cert.edgeRow u' mv.write).testBit (nodeId cert z)=true:=hez
          simp only [hez',Bool.not_true,Bool.false_or] at h3
          have hf:=hS z hzBj;change cert.edge (some (q,L s i)) a z=true at h3;rw [h3] at hf;exact Bool.noConfusion hf
private theorem cert_of_flipped {N:Machine4} {tb:Table} {cert:Certificate}
    (hm:Matches N tb) (hb:checkBlank cert=true) (hc:checkMachine tb.flip cert=true) :
    CertProp N:=by
  classical
  have hstart_blank:cert.onBlank (some (0,0))=true:=by
    simp only [checkBlank,Bool.and_eq_true_iff] at hb
    exact hb.1.1
  let B:=(stepSubset cert 0)^[Fintype.card (Node cert)] (fun _=>false)
  have hBfix:stepSubset cert 0 B=B :=
    iter_fixpoint (stepSubset cert 0) (fun _ _ h=>stepSubset_mono h)
  have hBsub:∀ p,B p=true → cert.onBlank p=false:=fixpoint_sub_onBlank hb
  have hB00:B (some (0,0))=false:=by
    cases h:B (some (0,0))
    · rfl
    · have:=hBsub (some (0,0)) h
      rw [hstart_blank] at this
      exact Bool.noConfusion this
  let E:=Fintype.equivFin (Node cert → Bool)
  let n:=Fintype.card (Node cert → Bool)
  let m:=cert.dfa.size
  let x:Fin n:=E B
  let y:Fin m:=⟨0,Nat.succ_pos _⟩
  let L:Fin 2 → Fin n → Fin n:=fun a i=>E (stepSubset cert a (E.symm i))
  let R:Fin 2 → Fin m → Fin m:=cert.dfa.next
  let S:Fin 4 → Fin 2 → Fin n → Fin m → Bool :=
    fun q a i j=>decide (∀ u:Node cert,(E.symm i) u=true → cert.edge (some (q,j)) a u=false)
  refine ⟨n,m,x,y,L,R,S,?_,?_,?_,?_⟩
  · simp [L,x,Equiv.symm_apply_apply,hBfix]
  · exact cert.dfa.blank
  · simp only [S,x,Equiv.symm_apply_apply]
    rw [decide_eq_true_eq]
    intro u hu
    by_contra he
    have he1:cert.edge (some ((0:State),y)) 0 u=true:=by
      cases h:cert.edge (some ((0:State),y)) 0 u
      · exact absurd h he
      · rfl
    have h00:stepSubset cert 0 B (some (0,0))=true:=by
      simp only [stepSubset,decide_eq_true_eq];exact Or.inr ⟨u,hu,he1⟩
    rw [hBfix] at h00
    rw [hB00] at h00
    exact Bool.noConfusion h00
  · intro q a s t i j hS
    simp only [S,L,Equiv.symm_apply_apply,decide_eq_true_eq] at hS
    let Bi:Node cert → Bool:=stepSubset cert s (E.symm i)
    let r':Fin m:=R t j
    have hBnone:Bi none=true:=by simp [Bi,stepSubset]
    have hchk:=allFin (allFin (allFin hc q) a) r'
    simp only [checkAt,Table.get_flip] at hchk
    cases hget:tb.get q a with
    | none =>
      simp only [hget,Option.map_none] at hchk
      have he:cert.edge (some (q,r')) a none=true:=hchk
      have hf:=hS none hBnone;rw [he] at hf;exact Bool.noConfusion hf
    | some mv =>
      simp only [hget,Option.map_some] at hchk
      refine ⟨mv.state,mv.write,if mv.left then .left else .right,?_,?_⟩
      · simpa [Move.command] using hm q a mv hget
      · cases hleft:mv.left with
        | true =>
          simp only [↓reduceIte,S]
          rw [decide_eq_true_eq]
          intro u hu
          by_contra he_step
          have he_step1:cert.edge (some (mv.state,R mv.write r')) s u=true:=by
            cases h:cert.edge (some (mv.state,R mv.write r')) s u
            · exact absurd h he_step
            · rfl
          have huBi:Bi (some (mv.state,R mv.write r'))=true:=by
            simp only [Bi,stepSubset,decide_eq_true_eq]
            exact Or.inr ⟨u,hu,he_step1⟩
          simp only [Move.flip,hleft,Bool.not_true,Bool.false_eq_true,↓reduceIte] at hchk
          have he_q:cert.edge (some (q,r')) a (some (mv.state,R mv.write r'))=true:=hchk
          have hf:=hS _ huBi;rw [he_q] at hf;exact Bool.noConfusion hf
        | false =>
          simp only [Bool.false_eq_true,↓reduceIte,S,L,Equiv.symm_apply_apply]
          rw [decide_eq_true_eq]
          intro u' hu'
          by_contra he_u'
          have he_u'1:cert.edge (some (mv.state,j)) t u'=true:=by
            cases h:cert.edge (some (mv.state,j)) t u'
            · exact absurd h he_u'
            · rfl
          simp only [stepSubset,decide_eq_true_eq] at hu'
          have hex:∃ z:Node cert,Bi z=true∧cert.edge u' mv.write z=true:=by
            rcases hu' with rfl | ⟨z,hz,hez⟩
            · exact ⟨none,hBnone,by simp [edge_none]⟩
            · exact ⟨z,by simp only [Bi,stepSubset,decide_eq_true_eq];exact hz,hez⟩
          obtain ⟨z,hzBi,hez⟩:=hex
          simp only [Move.flip,hleft,Bool.not_false,↓reduceIte] at hchk
          have h1:=allFin (allFin hchk j) t
          have hbeq:Nat.beq (cert.dfa.next t j).val r'.val=true:=by
            simp [r',R]
          simp only [hbeq,↓reduceIte] at h1
          have h2:=allNodes h1 u'
          have he_u'':(cert.edgeRow (some (mv.state,j)) t).testBit (nodeId cert u')=true:=he_u'1
          simp only [he_u'',↓reduceIte] at h2
          have h3:=allNodes h2 z
          have hez':(cert.edgeRow u' mv.write).testBit (nodeId cert z)=true:=hez
          simp only [hez',Bool.not_true,Bool.false_or] at h3
          have hf:=hS z hzBi;change cert.edge (some (q,R t j)) a z=true at h3;rw [h3] at hf;exact Bool.noConfusion hf
private theorem cert_of_checkCertificate {N:Machine4} {tb:Table} {val:ℕ}
    (hm:Matches N tb) (h:checkCertificate tb val=true):CertProp N:=by
  unfold checkCertificate at h
  have ⟨hb,hcm⟩:=Bool.and_eq_true_iff.mp h
  split at hcm
  · exact cert_of_flipped hm hb hcm
  · exact cert_of_unflipped hm hb hcm
end CertSound
private def moves16:List Move :=
  [⟨0,0,false⟩,⟨0,0,true⟩,⟨0,1,false⟩,⟨0,1,true⟩,
   ⟨1,0,false⟩,⟨1,0,true⟩,⟨1,1,false⟩,⟨1,1,true⟩,
   ⟨2,0,false⟩,⟨2,0,true⟩,⟨2,1,false⟩,⟨2,1,true⟩,
   ⟨3,0,false⟩,⟨3,0,true⟩,⟨3,1,false⟩,⟨3,1,true⟩]
private def stepLoop (tb:Table):ℕ → Position → Option (ℕ × Position)
  | 0,_=>none
  | rem+1,cur =>
    match tb.get cur.state cur.head with
    | none=>some (rem+1,cur)
    | some m=>stepLoop tb rem (cur.move m)
private def runTo (tb:Table):ℕ → Position → Option Position
  | 0,cur=>some cur
  | n+1,cur =>
    match tb.get cur.state cur.head with
    | none=>none
    | some m=>runTo tb n (cur.move m)
private structure SPos where
  state:State
  fr:List Symbol
  head:Symbol
  cs:List Symbol
private def symStep (tb:Table) (side:Bool) (s:SPos):Option SPos :=
  match tb.get s.state s.head with
  | none=>none
  | some m =>
    match m.left == side,s.fr with
    | true,[]=>none
    | true,x :: xs=>some ⟨m.state,xs,x,push m.write s.cs⟩
    | false,fr=>some ⟨m.state,m.write :: fr,symHead s.cs,s.cs.tail⟩
private def symRun (tb:Table) (side:Bool):ℕ → SPos → Option SPos
  | 0,s=>some s
  | n+1,s =>
    match symStep tb side s with
    | none=>none
    | some s'=>symRun tb side n s'
private def takePad:ℕ → List Symbol → List Symbol
  | 0,_=>[]
  | n+1,l=>symHead l :: takePad n l.tail
private def listBeq:List Symbol → List Symbol → Bool
  | [],[]=>true
  | x :: xs,y :: ys=>Nat.beq x.val y.val && listBeq xs ys
  | _,_=>false
private def loopEnd (ell:ℕ) (pos:Position) (w cs:List Symbol) (s:SPos):Bool :=
  Nat.beq s.state.val pos.state.val && Nat.beq s.head.val pos.head.val &&
    listBeq s.cs cs && listBeq (s.fr.take ell) w
private def loopFrom (tb:Table) (side:Bool) (ell p:ℕ) (pos:Position) (fr cs:List Symbol):Bool :=
  match symRun tb side p ⟨pos.state,takePad ell fr,pos.head,cs⟩ with
  | none=>false
  | some s=>loopEnd ell pos (takePad ell fr) cs s
private def checkLoop (tb:Table) (c:ℕ):Bool :=
  Nat.blt 0 (Nat.mod (Nat.div c 256) 128) &&
  Nat.ble (Nat.add (Nat.div c 32768) (Nat.mod (Nat.div c 256) 128)) 107 &&
  match runTo tb (Nat.div c 32768) startPos with
  | none=>false
  | some pos =>
    match Nat.beq (Nat.mod c 2) 1 with
    | true=>loopFrom tb true (Nat.mod (Nat.div c 2) 128) (Nat.mod (Nat.div c 256) 128) pos pos.ls pos.rs
    | false=>loopFrom tb false (Nat.mod (Nat.div c 2) 128) (Nat.mod (Nat.div c 256) 128) pos pos.rs pos.ls
private def Table.onlyHole (tb:Table) (q:State) (a:Symbol):Bool :=
  (List.finRange 4).all fun q'=>(List.finRange 2).all fun a' =>
    (Nat.beq q'.val q.val && Nat.beq a'.val a.val) || (tb.get q' a').isSome
private def mv (z r s:ℕ):Option Move :=
  if z / 17^(2 * r+s) % 17=16 then none
  else some ⟨Fin.ofNat 4 (z / 17^(2 * r+s) % 17 / 4),
    Fin.ofNat 2 (z / 17^(2 * r+s) % 17 / 2),decide (z / 17^(2 * r+s) % 17 % 2=0)⟩
private def tbOf (z:ℕ):Table :=
  ⟨mv z 0 0,mv z 0 1,mv z 1 0,mv z 1 1,mv z 2 0,mv z 2 1,mv z 3 0,mv z 3 1⟩
private def entryOf (z:ℕ):Machine4:=fun r s =>
  let k:=z / 17^(2 * r.val+s.val) % 17
  if k=16 then none
  else some (some (Fin.ofNat 4 (k / 4)),
    .write (Fin.ofNat 2 (k / 2)) (if k % 2=0 then .left else .right))
private def excList:List ℕ :=
  [394870650,515740378,1336417724,1408830431,1627390098,2446657396,
   2452336858,2460855813,2460855983,3133858477,3267241361,3267325035,
   3267408318,3267408386,3672067699,3673413691,3673413861,4079576433,
   4093775003,4100731862,4498257380,5439716071,5439804454,5453953928,
   6745900956,6775658997,6778655859,6852444036]
private def tableEq (tb tb':Table):Bool :=
  (List.finRange 4).all fun q=>(List.finRange 2).all fun a =>
    decide (tb.get q a=tb'.get q a)
private def checkExc (tb:Table):Bool :=
  (stepLoop tb 107 startPos).isNone && excList.any fun z=>tableEq tb (tbOf z)
private abbrev Stream:=ℕ × List ℕ
private def checkMoves (f:Move → Stream → Option Stream):List Move → Stream → Option Stream
  | [],st=>some st
  | m :: ms,st =>
    match f m st with
    | none=>none
    | some st'=>checkMoves f ms st'
private def checkTree:ℕ → Table → ℕ → Position → Stream → Option Stream
  | 0,_,_,_,_=>none
  | fuel+1,tb,rem,cur,st =>
    match Nat.mod st.1 4194304 with
    | 0 =>
      match stepLoop tb rem cur with
      | none=>none
      | some hole =>
        match tb.onlyHole hole.2.state hole.2.head with
        | true=>some (Nat.div st.1 4194304,st.2)
        | false =>
          checkMoves (fun m st'=>checkTree fuel (tb.set hole.2.state hole.2.head m) hole.1 hole.2 st')
            moves16 (Nat.div st.1 4194304,st.2)
    | 1 =>
      match checkExc tb with
      | true=>some (Nat.div st.1 4194304,st.2)
      | false=>none
    | 2 =>
      match st.2 with
      | []=>none
      | v :: rest =>
        match checkCertificate tb v with
        | true=>some (Nat.div st.1 4194304,rest)
        | false=>none
    | c+3 =>
      match checkLoop tb c with
      | true=>some (Nat.div st.1 4194304,st.2)
      | false=>none
private def baseTable (w:Symbol) (l:Bool):Table :=
  ⟨some ⟨1,0,false⟩,none,some ⟨2,1,true⟩,none,some ⟨0,w,l⟩,none,none,none⟩
private theorem mem_moves16 (m:Move):m∈moves16:=by
  obtain ⟨q,a,d⟩:=m
  fin_cases q <;> fin_cases a <;> cases d <;> simp [moves16]
private theorem checkMoves_each {f:Move → Stream → Option Stream} {ms:List Move}
    {a b:Stream} (h:checkMoves f ms a=some b) {m:Move} (hm:m∈ms) :
    ∃ x y,f m x=some y:=by
  induction ms generalizing a with
  | nil=>simp at hm
  | cons head tail ih =>
    unfold checkMoves at h
    cases hh:f head a with
    | none=>simp [hh] at h
    | some mid =>
      simp only [hh] at h
      rcases List.mem_cons.mp hm with rfl | ht
      · exact ⟨a,mid,hh⟩
      · exact ih h ht
private theorem multiStep_step {M:Machine4} {c c':Cfg Symbol State} (h:M.step c=some c') (n:ℕ) :
    M.multiStep c (n+1)=M.multiStep c' n:=by
  show (Option.bind · M.step)^[n+1] (some c)=(Option.bind · M.step)^[n] (some c')
  rw [Function.iterate_succ_apply]
  show (Option.bind · M.step)^[n] (M.step c)=_
  rw [h]
private theorem runTo_sound {M:Machine4} {tb:Table} (hm:Matches M tb) :
    ∀ (n:ℕ) (cur pos:Position),runTo tb n cur=some pos →
      M.multiStep cur.view n=some pos.view:=by
  intro n
  induction n with
  | zero =>
    intro cur pos h
    simp only [runTo,Option.some.injEq] at h
    subst h
    rfl
  | succ n ih =>
    intro cur pos h
    rw [runTo] at h
    cases ht:tb.get cur.state cur.head with
    | none=>simp [ht] at h
    | some m =>
      simp only [ht] at h
      rw [multiStep_step (step_move hm cur m ht)]
      exact ih _ _ h
private theorem stepLoop_sound {M:Machine4} {tb:Table} (hm:Matches M tb) :
    ∀ (rem:ℕ) (cur:Position) (step:ℕ) (hole:ℕ × Position),
      M.multiStep (Machine.init []) step=some cur.view → step+rem=107 →
      stepLoop tb rem cur=some hole →
      tb.get hole.2.state hole.2.head=none∧∃ step',step' < 107∧step'+hole.1=107 ∧
        M.multiStep (Machine.init []) step'=some hole.2.view:=by
  intro rem
  induction rem with
  | zero=>intro cur step hole _ _ h;simp [stepLoop] at h
  | succ rem ih =>
    intro cur step hole hrun hsum h
    rw [stepLoop] at h
    cases ht:tb.get cur.state cur.head with
    | none =>
      simp only [ht,Option.some.injEq] at h
      subst h
      exact ⟨ht,step,by omega,hsum,hrun⟩
    | some m =>
      simp only [ht] at h
      have hnext:M.multiStep (Machine.init []) (step+1)=some (cur.move m).view:=by
        rw [Machine.multiStep_succ,hrun]
        exact step_move hm cur m ht
      exact ih _ (step+1) hole hnext (by omega) h
private theorem stepLoop_none {M:Machine4} {tb:Table} (hm:Matches M tb) :
    ∀ (rem:ℕ) (cur:Position) (step:ℕ),
      M.multiStep (Machine.init []) step=some cur.view → stepLoop tb rem cur=none →
      ∀ j,j < rem → ∃ pos:Position,
        M.multiStep (Machine.init []) (step+j)=some pos.view ∧
        tb.get pos.state pos.head≠none:=by
  intro rem
  induction rem with
  | zero=>intro cur step _ _ j hj;omega
  | succ rem ih =>
    intro cur step hrun h j hj
    rw [stepLoop] at h
    cases ht:tb.get cur.state cur.head with
    | none=>simp [ht] at h
    | some m =>
      simp only [ht] at h
      cases j with
      | zero=>exact ⟨cur,hrun,by rw [ht];simp⟩
      | succ j =>
        have hnext:M.multiStep (Machine.init []) (step+1)=some (cur.move m).view:=by
          rw [Machine.multiStep_succ,hrun]
          exact step_move hm cur m ht
        have:=ih _ (step+1) hnext h j (by omega)
        rwa [show step+1+j=step+(j+1) by omega] at this
private def cfgOf (q:State) (a:Symbol) (side:Bool) (w:List Symbol) (f t:ListBlank Symbol) :
    Cfg Symbol State :=
  ⟨some q,if side then ⟨a,w.foldr ListBlank.cons t,f⟩ else ⟨a,f,w.foldr ListBlank.cons t⟩⟩
private def SPos.view (side:Bool) (t:ListBlank Symbol) (s:SPos):Cfg Symbol State :=
  cfgOf s.state s.head side s.fr (ListBlank.mk s.cs) t
private def UsedHyp (M:Machine4):Prop :=
  ∀ q a,(∃ i < 107,∃ t:Tape Symbol,
      M.multiStep (Machine.init []) i=some ⟨some q,t⟩∧t.head=a) ↔
      ∃ q' z,M q a=some (some q',z)
private def FormHyp (M:Machine4):Prop :=
  ∀ q a,M q a=none∨∃ q' z,M q a=some (some q',z)
private def LoopHyp (M:Machine4):Prop :=
  ∀ (i p:ℕ) (q:State) (a:Symbol) (side:Bool) (w:List Symbol) (f:ListBlank Symbol),
    0 < p → i+p ≤ 107 →
    (∃ t,M.multiStep (Machine.init []) i=some (cfgOf q a side w f t)) →
    ¬ ∀ t,∃ u,M.multiStep (cfgOf q a side w f t) p=some (cfgOf q a side w f u)
private theorem symStep_sound {M:Machine4} {tb:Table} (hm:Matches M tb) {side:Bool} {s s':SPos}
    (h:symStep tb side s=some s') (t:ListBlank Symbol) :
    M.step (s.view side t)=some (s'.view side t):=by
  obtain ⟨st,fr,hd,cs⟩:=s
  unfold symStep at h
  cases ht:tb.get st hd with
  | none=>simp [ht] at h
  | some m =>
    have he:=hm st hd m ht
    obtain ⟨q,w,l⟩:=m
    simp only [ht] at h
    cases side <;> cases l <;> cases fr <;> simp at h <;> subst h <;>
      simp [SPos.view,cfgOf,Machine.step,he,Move.command,Tape.write,Tape.move,mk_push,
        symHead_eq_headI]
private theorem symRun_sound {M:Machine4} {tb:Table} (hm:Matches M tb) {side:Bool}
    (t:ListBlank Symbol) :
    ∀ (n:ℕ) (s s':SPos),symRun tb side n s=some s' →
      M.multiStep (s.view side t) n=some (s'.view side t):=by
  intro n
  induction n with
  | zero =>
    intro s s' h
    simp only [symRun,Option.some.injEq] at h
    subst h
    rfl
  | succ n ih =>
    intro s s' h
    rw [symRun] at h
    cases hs:symStep tb side s with
    | none=>simp [hs] at h
    | some s1 =>
      simp only [hs] at h
      rw [multiStep_step (symStep_sound hm hs t)]
      exact ih _ _ h
private theorem takePad_foldr:∀ (n:ℕ) (l:List Symbol),
    (takePad n l).foldr ListBlank.cons (ListBlank.mk (l.drop n))=ListBlank.mk l:=by
  intro n
  induction n with
  | zero=>intro l;rfl
  | succ n ih =>
    intro l
    cases l with
    | nil =>
      have h:=ih []
      simp only [List.drop_nil] at h
      show ListBlank.cons 0 ((takePad n []).foldr ListBlank.cons (ListBlank.mk []))=_
      rw [h]
      exact ListBlank.cons_head_tail (ListBlank.mk ([]:List Symbol))
    | cons x xs =>
      show ListBlank.cons x ((takePad n xs).foldr ListBlank.cons (ListBlank.mk (xs.drop n)))=_
      rw [ih xs]
      exact ListBlank.cons_mk x xs
private theorem listBeq_eq:∀ (xs ys:List Symbol),listBeq xs ys=true → xs=ys:=by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil=>rfl
    | cons y ys=>simp [listBeq] at h
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil=>simp [listBeq] at h
    | cons y ys =>
      simp only [listBeq,Bool.and_eq_true] at h
      rw [Fin.ext (Nat.eq_of_beq_eq_true h.1),ih ys h.2]
private theorem loopFrom_sound {M:Machine4} {tb:Table} (hm:Matches M tb) (loop:LoopHyp M)
    {side:Bool} {ell p i:ℕ} {pos:Position} {fr cs:List Symbol}
    (hp:0 < p) (hip:i+p ≤ 107)
    (hrun:M.multiStep (Machine.init []) i =
      some (cfgOf pos.state pos.head side (takePad ell fr) (ListBlank.mk cs)
        (ListBlank.mk (fr.drop ell))))
    (h:loopFrom tb side ell p pos fr cs=true):False:=by
  unfold loopFrom at h
  cases hs:symRun tb side p ⟨pos.state,takePad ell fr,pos.head,cs⟩ with
  | none=>simp [hs] at h
  | some s =>
    simp only [hs,loopEnd,Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩:=h
    refine loop i p pos.state pos.head side (takePad ell fr) (ListBlank.mk cs) hp hip ⟨_,hrun⟩ ?_
    intro t
    have hsr:=symRun_sound hm t p _ _ hs
    obtain ⟨st,sfr,shd,scs⟩:=s
    have e1:st=pos.state:=Fin.ext (Nat.eq_of_beq_eq_true h1)
    have e2:shd=pos.head:=Fin.ext (Nat.eq_of_beq_eq_true h2)
    have e3:scs=cs:=listBeq_eq _ _ h3
    have e4:sfr.take ell=takePad ell fr:=listBeq_eq _ _ h4
    have hfr:sfr=takePad ell fr ++ sfr.drop ell:=by
      rw [← e4]
      exact (List.take_append_drop ell sfr).symm
    refine ⟨(sfr.drop ell).foldr ListBlank.cons t,?_⟩
    have hv:SPos.view side t ⟨st,sfr,shd,scs⟩ =
        cfgOf pos.state pos.head side (takePad ell fr) (ListBlank.mk cs)
          ((sfr.drop ell).foldr ListBlank.cons t):=by
      subst e1 e2 e3
      generalize sfr.drop ell=v at hfr
      subst hfr
      simp [SPos.view,cfgOf,List.foldr_append]
    rw [hv] at hsr
    exact hsr
private theorem checkLoop_sound {M:Machine4} {tb:Table} (hm:Matches M tb) (loop:LoopHyp M)
    {c:ℕ} (h:checkLoop tb c=true):False:=by
  unfold checkLoop at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hp,hip⟩,h⟩:=h
  have hp':0 < Nat.mod (Nat.div c 256) 128:=Nat.le_of_ble_eq_true hp
  have hip':Nat.div c 32768+Nat.mod (Nat.div c 256) 128 ≤ 107:=Nat.le_of_ble_eq_true hip
  cases hr:runTo tb (Nat.div c 32768) startPos with
  | none=>simp [hr] at h
  | some pos =>
    simp only [hr] at h
    have hrun:M.multiStep (Machine.init []) (Nat.div c 32768)=some pos.view :=
      runTo_sound hm _ _ _ hr
    cases hside:Nat.beq (Nat.mod c 2) 1 with
    | true =>
      simp only [hside] at h
      refine loopFrom_sound hm loop hp' hip' ?_ h
      rw [hrun]
      simp [Position.view,cfgOf,takePad_foldr]
    | false =>
      simp only [hside] at h
      refine loopFrom_sound hm loop hp' hip' ?_ h
      rw [hrun]
      simp [Position.view,cfgOf,takePad_foldr]
private theorem total_sound {M:Machine4} {tb:Table} (hm:Matches M tb) {q:State} {a:Symbol}
    (hq:∃ q' z,M q a=some (some q',z)) (h:tb.onlyHole q a=true):CertProp M:=by
  have hall:∀ q0 a0,∃ r w d,M q0 a0=some (some r,Stmt.write w d):=by
    intro q0 a0
    have hh:=allFin (allFin h q0) a0
    simp only [Bool.or_eq_true,Bool.and_eq_true] at hh
    rcases hh with ⟨h1,h2⟩ | h3
    · have e1:q0=q:=Fin.ext (Nat.eq_of_beq_eq_true h1)
      have e2:a0=a:=Fin.ext (Nat.eq_of_beq_eq_true h2)
      subst e1 e2
      obtain ⟨q',z,hz⟩:=hq
      obtain ⟨w,d⟩:=z
      exact ⟨q',w,d,hz⟩
    · obtain ⟨m,hm'⟩:=Option.isSome_iff_exists.mp h3
      exact ⟨m.state,m.write,if m.left then Dir.left else Dir.right,hm q0 a0 m hm'⟩
  refine ⟨1,1,0,0,fun _ i=>i,fun _ j=>j,fun _ _ _ _=>true,rfl,rfl,rfl,?_⟩
  intro q0 a0 s t i j _
  obtain ⟨r,w,d,hr⟩:=hall q0 a0
  refine ⟨r,w,d,hr,?_⟩
  cases d <;> rfl
private theorem get_tbOf (z:ℕ) (q:State) (a:Symbol):(tbOf z).get q a=mv z q.val a.val:=by
  fin_cases q <;> fin_cases a <;> rfl
private theorem matches_tbOf (z:ℕ):Matches (entryOf z) (tbOf z):=by
  intro q a m h
  rw [get_tbOf] at h
  unfold mv at h
  unfold entryOf Move.command
  by_cases hk:z / 17^(2 * q.val+a.val) % 17=16
  · simp [hk] at h
  · simp only [hk,if_false,Option.some.injEq] at h ⊢
    subst h
    simp
private theorem entryOf_none (z:ℕ) (q:State) (a:Symbol) (h:(tbOf z).get q a=none) :
    entryOf z q a=none:=by
  rw [get_tbOf] at h
  unfold mv at h
  unfold entryOf
  by_cases hk:z / 17^(2 * q.val+a.val) % 17=16
  · simp [hk]
  · simp [hk] at h
private theorem exc_sound {M:Machine4} {tb:Table} (hm:Matches M tb) (used:UsedHyp M)
    (form:FormHyp M) (hne:∀ z∈excList,M≠entryOf z) (h:checkExc tb=true):False:=by
  unfold checkExc at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1,h2⟩:=h
  have hnone:stepLoop tb 107 startPos=none:=Option.isNone_iff_eq_none.mp h1
  obtain ⟨z,hz,hzeq⟩:=List.any_eq_true.mp h2
  have heq:∀ q a,tb.get q a=(tbOf z).get q a:=fun q a =>
    of_decide_eq_true (allFin (allFin hzeq q) a)
  apply hne z hz
  funext q a
  cases hg:tb.get q a with
  | none =>
    have hM:M q a=none:=by
      rcases form q a with h0 | hq
      · exact h0
      · exfalso
        obtain ⟨i,hi,t,hrun,hhead⟩:=(used q a).mpr hq
        obtain ⟨pos,hpos,hdef⟩:=stepLoop_none hm 107 startPos 0 rfl hnone i hi
        rw [Nat.zero_add,hrun] at hpos
        simp only [Position.view,Option.some.injEq,Cfg.mk.injEq] at hpos
        obtain ⟨hq',ht⟩:=hpos
        subst ht
        have hh:pos.head=a:=hhead
        subst hh
        subst hq'
        exact hdef hg
    rw [hM,entryOf_none z q a ((heq q a).symm.trans hg)]
  | some m =>
    rw [hm q a m hg,matches_tbOf z q a m ((heq q a).symm.trans hg)]
private theorem checkTree_sound {M:Machine4} (used:UsedHyp M) (form:FormHyp M) (loop:LoopHyp M)
    (hne:∀ z∈excList,M≠entryOf z) :
    ∀ (fuel:ℕ) (tb:Table) (rem:ℕ) (cur:Position) (st st':Stream),
      checkTree fuel tb rem cur st=some st' → Matches M tb →
      ∀ step,step+rem=107 → M.multiStep (Machine.init []) step=some cur.view →
      CertProp M:=by
  intro fuel
  induction fuel with
  | zero=>intro tb rem cur st st' h;simp [checkTree] at h
  | succ fuel ih =>
    intro tb rem cur st st' h hm step hsum hrun
    rw [checkTree] at h
    split at h
    · split at h
      · simp at h
      · rename_i hole hsl
        obtain ⟨hget,step',hlt,hsum',hrun'⟩:=stepLoop_sound hm _ _ _ _ hrun hsum hsl
        have hq:=(used hole.2.state hole.2.head).mp ⟨step',hlt,_,hrun',rfl⟩
        split at h
        · rename_i hone
          exact total_sound hm hq hone
        · obtain ⟨q',z,hz⟩:=hq
          obtain ⟨w,d⟩:=z
          let m:Move:=⟨q',w,match d with | .left=>true | .right=>false⟩
          have hcmd:M hole.2.state hole.2.head=m.command:=by
            cases d <;> simpa [m,Move.command] using hz
          obtain ⟨x,y,hxy⟩:=checkMoves_each h (mem_moves16 m)
          exact ih _ _ _ _ _ hxy (matches_set hm hcmd) step' hsum' hrun'
    · split at h
      · rename_i hexc
        exact (exc_sound hm used form hne hexc).elim
      · simp at h
    · split at h
      · simp at h
      · split at h
        · rename_i hc
          exact cert_of_checkCertificate hm hc
        · simp at h
    · split at h
      · rename_i hl
        exact (checkLoop_sound hm loop hl).elim
      · simp at h
private theorem matches_base {M:Machine4} (hA:M 0 0=some (some 1,.write 0 .right))
    (hB:M 1 0=some (some 2,.write 1 .left)) {w:Symbol} {l:Bool}
    (hC:M 2 0=some (some 0,Stmt.write w (if l then Dir.left else Dir.right))) :
    Matches M (baseTable w l):=by
  intro q a m h
  fin_cases q <;> fin_cases a <;> simp [baseTable,Table.get] at h <;> subst h <;>
    first | exact hA | exact hB | exact hC
private theorem tree_sound {M:Machine4}
    (hA:M 0 0=some (some 1,.write 0 .right))
    (hB:M 1 0=some (some 2,.write 1 .left))
    (used:UsedHyp M) (form:FormHyp M) (loop:LoopHyp M)
    (hne:∀ z∈excList,M≠entryOf z) (w:Symbol) (l:Bool) (st:Stream)
    (hsome:(checkTree 8 (baseTable w l) 107 startPos st).isSome=true)
    (hC:M 2 0=some (some 0,Stmt.write w (if l then Dir.left else Dir.right))) :
    CertProp M:=by
  obtain ⟨st',hst⟩:=Option.isSome_iff_exists.mp hsome
  exact checkTree_sound used form loop hne _ _ _ _ _ _ hst (matches_base hA hB hC) 0
    (Nat.zero_add 107) rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tv_0_0:(checkTree 8 (baseTable 0 false) 107 startPos
    (741840200709036312799180564056995943490682334401344275536008850276299193253286063018485732450661363980381965365038092246819395019927028729099821028756924580761889672848440645691200710621696078394780022596237318111335270477020769292390621312619871997085943025189481187175591561202923971055685843166778672488589290153052789782527869644968151826327373605026447654669503277793110747915628435300484297692699794839563325304490209190898832058739003703628131382139789651795950822392177518716998801004027692207188900061040228635974540750511310718605552297963051162338068398733797619622706923777104541968072419690064407739877415105758457410583744518194846626791447984899658301364772737720910095469695527251728748355049835386761757346598780747089985156169588002465872071880279434089224346477863821400293186099678820370468561513700406592195407558378809219919440837764724205788769938362933852977353717473113206460465426409078446985499317657346019992788510526987982544868327906342907806858910971127045776612967926704398007853192330767009625228790897556941043255537756863506013050753702776142080492714596001543684512109544627929655415600354723000494769845088417481620263913960655328186862484381796418761873311081722726975978569414672956116551923995334801359214899487460599896181736030360892663090169782651780524700049376671407918535524003642671078698755798570023212560313523697894834893039762164288798339546326084670872546965413012611609171332733595569347336946450194818417491292276215622001419395310511915255929127144557389206263835455465402689582366323819735105301823351127700176621978517096042867572783027505497351125039809363120268904177946834904676247232944847755013875648338026770703898085160623885507497655416407421298098365996940534299972394039271151487003361621309377789094027801059695767602920345475752202624901062064758796893306415094604777150628915141135700868877833226964969149348708536535432899073567754877449048492067737846213697318939772391414492301760755885541007158922191311313468056401632885788194921180965620124893466592231164492665833967037231585153571555662252717737299178185497745167219451112143479732843990099471346063859396299523016448306824286785419603765931132535926883054721260906815514428723450118883327018415712669555930720208624424810842785429818284914637948131813980251268707038146213644822274258770870171688481523233341458789317084167135108601768657984576357481962670340473337278724694826667232854890682513826673517549660094374050429618545453242668251710200118214524869332978792160943143097222651852747678353884587165494434488587715017523745696321765154152329863740096610967695704152492141694496879131646568661558663503232030389584525083500784348744982954827776954966972696460100028197035740581792183861532227100609657387452803295561547066941622376167775542772187891803042384584357388299102138792628593524498155813826735525601528368855990237877609735427103450396986958643423087707990777039894860846380284996091127378170816037856726337623837074087849594238221005082080038618135955283323999849764252919190529649280997315352734863808604074544758756906394416526516580916597863603114098180151486059661379359945917271177086194258304427890287152642860948723707186292976048802686952097116547611034554606313419948996547945645988646955939428236177566482394088925858358760196673573563764682014689368684964885087711651819360544088024574010911030973676453572639219108282381210423949544046231257775717921412330484930074883497250709153068096093761376106859725183118233796420810429931190303187688354495695482400027889202468967503360414614606549541862258592696511217068862045615075282401136802218982031966929993212090973413073317190851610067865229618082649239052760672291211368729697288654442283885346104531136548394652313155352333143987010041001994768751971630107625404641407953409706005417799031251852015957426105458957882475200919630320070495282035526494099013684238964951827071259604106113185088299435316266014021474998689877710033298829963842671379748717682410612286851190666517954786488971457094201240232736230548732007675277415687906857640473186459784559664156271364751608134092914528969155084182801003525910774535093719538402687743675971398203779310869345521580376342938142425507662745701984300342765336858146360550559895008261637593759850160578319744458574752557659239097985946183124345423552649372946928455618015428311451712714487143284532504957681697897389223159547768623070329109189038836656543655956440069365063821396865122789113021773050880839327179630664210537594923480480778010328222369426870214407173793226525855191045461179197073197455064813541808838038666642017589861127984834005879965556904880263018351774042806731589382714776642580597666270367047738257982967548585073242667320364765930533984491176846721453501925702978887480158863173321796091734959882838992784178692358668975077629308170938838821140570107409696523476579378602006132641195556807555971699585617957058806976963243996054362847927410356610812383677587929451288746427577965535568981912754707336823149202424459467838478965903848928897351226981696523092314279549216925743990261001882757280364485587959836143240557561294977473682113625520916270791274781782671647993251622450258463920213627563068085693020147508421663953764079888193410604833929183055613388686948471169448423348667695247820719537175657125591189221834419203598837465436818619267424160280191117902517835752103383400968409127393582816822171220586377390130445079968665075560672175427827346328180422527373602046405988823636001262716125063090524802590363338179204269524757270082464998866692149417969060850663154115661765141256035444320343905227717822661790693484549544402382396224602397126655686903385718872002322822724634788106065769999663940569476303273825877155472265895683166030725906741527884982732748890085518402273753091774055253542616932940886549690955991810331049292987097336742180223054624500090658050829385824068673097221603594168228062713859118965738068950816876083701856990473529871482707644519543784966836040207179144130359209481155770686629711229967344694093715489152034038781481849840437634495797699398192284493736170147442778817327662232855791894717914575609622972994603296079490819544057731416034957058168329730444077890089319412591755944420810893552057157877701925524804771193007943361005576222169506933062867219657353233047606971830253548943735659428254255729661143423566638164957243505125019453977142681101792003687378089358085665904162898503142130432262833883181304213970456686990743514187809605446208936129374976747094539952619791574467166607177161399641255090277182932929521734669499841630894644293741137077099764253114899044949396301625310816168947937970019058808148131095028344979596025254504435166122407449707886231273427139524337783283019012792217991899966553112857082901031456770744413695706245707144884778033918703588237111957365264484021612626536389588534969759386896395443317011428463164578045267096215374891042479024532377855106890784690844525483899013638060176233338923453084217194272709168768399949373689591772189779545871100599102963047148295285453186205771400873883264227843177830372325132044058318977917316672351346662262988086200244981598010229151995400905963324072932314625365722665160484473417887808978712507755996105452174613937385124524146452137580233009452313340713518895422070146019469346363590883849578042314350106764585336552982540133388547796735867059235806476746794672912793956252149540263598935733577217792758045202200064738461160834489079073127930268814625143962937084013765643527688312535107472078311863685117796344859803314433948042073674173920059933400217868615995767249248427733608723762951169184265538673699946731909508920891354649902883734008014168156862270647750964178603142281625221084094722391717575489433026347438951709355083514447867258509708904540378267671566475611362062477362598825692002736776946678470526419418744299312708907519502200937359248509276177930088227070761081139110683954905028775909773540595544559477599466948012759158357874582018636314609796017288941585849417103722126233662667975300130455867996238720347410034783459178211465791005177187561785411531147138060750032580076395482562917487076478846479920168698236960674644051288559225346456546195421292224984940705343190232779792178070243586416975552036102398064629084366524225558817337399404470576385939305444602472285263156809380591854087074964362722437904641770830271319872871770946893534291409519895096867693043594458381752317967530084527663717000887376652906379408974102683701141195054122062685518014992225059285208888184367473428019261274376890572769639861510543366827031362538107535709766411417545802137274055939379815520905914587468444980747735010447404237917984900292734416066761309462372789504735672657234795270398921909628138236706877325114560309387945691624089132499144076925421279971642297806758029420643783267444090601655002704813921093320935755792216600126699010807446035493959267112996993296543292511994171778957335882976968184140821470497913128023223427899367531601357675379125995863170998382002615762548068347132307640292276399498205891131251434531235322014334601048651451841374268345418056332995142759798524561920772708807958642878489236536424399846178295741375176283967680495107530871591470011220875891949749288282806529701300610484359259026349431640917182665694081137215173065330728141314912229839571768574988856741364042587128563821242371211972368845352985053700991919509145283020219572484567729796666425321434023268489804964903969398733402395837348906159002516939623058290560931048056070192264064267760613078790918965775534370135470106071967921849500962775601393995832678024497380050434370930041899372313040242575819953911209241780493947305253455805390886951478940685908850721627938500665457943950417306637624943527769465731753757859729654211720852694949957849844986347234404974233417034789011031418266360498582044061060722518564760092104344422014613978260974730963515402818308038879088239254297185176582319834627185633095270926103344834255470700608974173574158885242692873422175513697755075171603777345195321487150286887301453420931875035137909429720432241031967700125649311999606056909612364109564390140843173031064443320358759823954234958603408936885350970599880445342441664020206550964934873003902194486761816491305663391181728987215274584818896854012407985445192734454682374460037488018687027701338782080295857034227800013997772890674402143111837277197556519279877028744065547663230847687382897864963677147190398078428864996088284344152266222088791888755711710400096352234824149763663774265624306133895333413345392779651618180350359208984872032688581683824865668530416324340873227279719612705771658426469815745762284204620205200954820285364307637164529247323506459781655221676279678486043574512540654637823644601077679971729626292517816297352946707097175372116044251574571103748905324357243407310148975712709021847274731513253642413961667136492254026063885299444864658668069547701929874055400831828808734493536412164157991748919307685110820838291101714428003269403703492067117455760240620700487516731930983237345129258600849401197973222675498832919199156415684242259201613847083414908657444681343188433227472616341766877943620516109155051533954524681784008063557962033182485192134369693871709739192283666361076736367737533270639255436786502503930813603593629250084443919841716232216829514508413660228433243440282509492919152402151249750846247792648425866236414271886310713469201981339010950123555522470126990280354951493089116890210283088802243258603912956193356608587661165603935610913095647367975976593435356007547650953730768627531969711143195893408170527518160784781848688849485620102709153417977091731019245988348145019279002444211730552820793704038351108335263424831147287948325493077178383207446016320008000347096576453337020441248248362830332596010469676992075231503204729012168180371277013655285811299846047886387594412127821772717289875219066232456759781357863743831412846412796821227263320490825825942544097501906549617218725601098828105148604721480132642449263134710563356486893246397711536604275871242020469775278668068732896087670950158933626226486518643687733424914202125257416827795541269548881185811254409370571409410988943737976928739541929698568666981668321208857100446790811832646537272699161745956903457051894617202131663701890305027300881646659678499316557807884533009291314097393722812667411539016088363843269903200955733183122945344999729672120753951514369751805913902761919961210836859965208518554925966072046454555184566840820363380831720665891874778274135973257198232413373664927405158289946416951803667864542074430732039169104190766537927703086044895047083807559691134704839752493514416319990047712471505422753125371072532276027664230436235492234436018621299046416679079193382533626484895105822074155448170157443422468081942255920924833526750356423707737256262345102331679400406733294606979010391684073503619190957713873261119678739335424137451036911568285067501173559977124186426861573714396582100684107910559484767459262536319104373705507499900681307760780002862451280725896073936396839682135024482750512827741660223616463736242927970694640725991058063003164716192587902297183015052598145512270756849348553566863550638787189107190578446951348112930941299436168075032109109375915531762268151009209109768910958442033682124562466503206983719435219011872734772110452883405808349693599504829448950762118244506364978205520426288111289548615817663162508149599365190054254893566773738767456323101515046899687158204950566086617255416128423082524717885407270812331366448084689006168872429435678095576801169828129094548625211702684088644780929213421482859399144412731741316384234436315647638361231006681643075850253149430912654270203474755939324200054146518062537075307044267443524278793886743634143977074340872607745990056345366432528540022558146201109210961630261874654145791771936980382268613160605816143833961994566781455451978752102727336633642408941433505180971989470335460906248571208574921858823172394094645524343578194992455565229307451166015778619567887419636673820323877258357285483604308930932916093046572822187189320269219312596937401082250753372902329501246368912495586160556681199727626093801074672803884088318017535619090105285375172943627048155899969566387184963758877861148276120181094845054213815429584005908972042187858950417181093025263536791222577062320659969556739560040910686265866072794875112205169231122657932793142291660648125174059461015010371677297856666033759714896497408681323320774722664868476663758014555581594592020100037901035665046716191942208159909870927615422125499100617409489689428792413741802726925230789140587125272834475774403443296768565662699206819163709696993059489844306595464522641360746606820031247221137745226228230673106988537291127442771553053773053042398851255424196680657824401265792524083186770956975583176353279044235752122932809759463711786557997337117621877931080380212815225067212984727486291008595005173744820071757954293954289888025699222512286757537996769402917552047046475206519123191766671553502255745262014503782287232468241504337104895222078658027894901246618321820591652147936994255254898228283447088078862626938633495390720412065692937563611148684318550056044006190291114858022081240583665302470061209263813751675221587366118022675080647935398605527398623568041495554552645021578697806135978288309175441559883312790868527472176756601231312199310737121195696404962599070382019866689230850721701485925548207629333253760093870376489122622851861190781292228816685880839315568418442198460850756102169396040668734357624050210128092865649239413501106532975312008413153331154575088559127680472852989498363371384771177039201731582617234203704789446599369406643002041212191941608918387853871428277648929237349684659775936809443204582507397865981921214133946554639331082479552919246160776217591245133844068452976319845117752828880632910799819859786704992363446540817467724764360870864565809424436137317812453008489145279749900864745183390177908403425865296690911141834873817266564401556594788818155355187809675435136899252330079153142849686959215858161863294379509504800060887954972324675537414338551220406734524682574685759052769234872890925478675168451476453213417819478791502794260790019892537184505766473944811932859402236440747841841435481873360541209305271297216618966990237514001384462259409607800338325414524792047973498245977505315028016485558320282857134255235380100240439607380667475498362250682699511187687285275925432996387905581882611322741240612836596220884492943892036237177549672931161787848527813339457205201347424860221758184990794661245168550953297238085570685513258418525337549764988063146593288199144938180429100715720313783907206311454451088964841437080703501119907168318594757540247728845856722415202444289495191183271729391812723951200726962199265333299755844083610081499390542768228418557293465196876143848272922413065505718741051232120535927220351783680371250974059839953578218425482193437667007254733296242029400809134839997434843593298657244750124601397293565512173460850726118415495914751715264125021298596913249410932710949653986440257810825204770607396672475674552438528236088292412247100413030564180448741788775258899077835336241262251013896444496373432138489881601481864798206031791172184570434768636592785598646508620998898122798260854896682976551792255793691407196422339453663386130491233186248619939579096860022244885103848245366676134520967241627410950157720586937389137826371204089412610825368168247843180465961906722526681677998024423349251781429741451966592055824682960597630102395762911935131237821234745749903111976291203584308027336372769526646061642442414581177078071190763873049197869305829758185819311442919251052534876001483629478593898066707137635871763736742659189446242723219783284981236171762646742697561910462132637985452998465899728623734193939627041032238361799644715109914427512498623375234991340215025795686909731868044071809692572246580888604597480476506634250482375134373021423711685824998551028782539229986622022883124126014478840361436206468106984507529113778123107891422968184755107764270111040932653765341040614999852848266309792838712801216942559283939260594221615656200740763075689511252270284903180651203661913012727676401291411828719238932615267913632239817575123028131168460476241362213799248766491960675866385099456100081458517668362648901415011482243732154224949657665375505386965248939900049459665832120553195471699547106331563136247848720908265849680486876460225110542531858279129171617234037416151665114779415224702797371076513897480364304759465713041162755882055433041266362858457880670849990273463422468988943609679413441707867614371645788739566814978245357223678901137926903506790347760675015812850321440225823264107134744632397447006694703078174819549054158948845888972420771634631151015816727907834969878142222093699172783390756173614775459055429349828544954966409287667685659260433311399616504373267210857152535450455988050912766933242308030980252731108179112665186208617197853122344494879806345220855609877170731621826433603083899954987284106974863641977118434190027281272390871203237479197764837404218054799715694872513439782770891372833703808606457674243729696603214118907809709029558535814860346877294693619790317179702754038626746001427685902219890881928195539628949579998080339411878267830014733519892088565590865129792623627291604935587610051233866519602070697318649184571682362651960377919918713621616221982583649441332314785536256300725811347581903034414323719839784027207782578350381693981401166275092307613295718409655807919786339828167807759708324566695962670196789054508692208063675652540239876960812766825636650946029317453396517620843775491613467776041238344972693604705920437330474549690644078838707696357778707525935773850982216105115156888802237888058176223811074059780825213995407363766773640230942612034388038030256900773940936042751549606776776762442636599915413398798396499134009565271549628531059832805570549367689159083886081567808819963701971806227877735909769300549370634596483890182976039490411061161290613518427192564347385167510011765055523126852892186931853780920224816111148795085849058802460656509963210731870653666786952943072082826317742006384583783535850906279313325988050881153140620950113529868384273178764936992006025693315662244657567937425946792606192384812848037785200706956918674052019652607463804797108771514738299157414055950710657334939399005011304054723382635059969050607376862786560210082872027757810647869438276804553098753602080772392959075336981491930095553154283159928432436584050704455989023388486753734198364958595925773520513038384281438183467383051728021905823477150124305055104529426438837996765232168468684077600907048380665083790558849188502872370749917240451251921215718110504420178644659511995770683943981475014020154774097654634461495300778484460633455079377380211476099709060046332026531241085435295083167608737817179189130335531829403475824352864268639870507805350113832620178930572418094981283971192935732087862006715775954372977484795305725621459688616691590557487513894190989287088756329644922688984545751967996827433968883112430211448136119896736871145460720268505084889028880209522054174313956123308970153020205022525544113624705649504276916073839091028407768661838662373091949535570215057321832960890831096081175520781321346864958785918141715434524704629747533210071003663583435432676941752475446028891937982847991106226270451114766579682561005657731264935915048235652649031555085434249174751669028583485301232212093927006886947175870151882094768372200607210694403812771874841593449635113020816119075298220166562515913002688862727553140273749459008864775076605823089183143041606724000742673059441286069912975637577519107005282877080323454170798310100545729773142892563563421205320728162005606284519239309905748536963544957033669321617472641303385751767909447530892685046223980539410653219182429994860496801245445837916635421367392195509776632902253498966814124575894195136531824001363557921122145771850061149239952634315253122261493448734310976540508355163933113086548807693104952567290420569329958635867190798543545861286207002720483377637608398049165576958650517453967881346254703825770853875733248051034610573683055797827220735460254480423131486377708779962785866434315319683283171599602342002212548310197017406282463574169603958675501410304725657330782269847184507071623212614552746382199805648498706234533877599775386478393901401959709452177988609148099643018183205167744164461193132355027226342996106342945111793127485148419103260508241807809306609351446390314782976423038462360972907240665292396104173786152029994713338590268015465634625899994498010222041193096162165752384184008542164981613222689449425431291830900714971335370860137608882538089155565367752149995078235002377164137891367023558850487600251159895972343172765151606047009177005285057952457981723933473376814838646258952806375664125640835640600990266044462733298458054108464429086212774883735371255723787430625440953691951531410238662526532794120751196227634917516334190000976314552898962069525058339905099587836160814429157945064418318266251384487274653896501891797470829660877770199041846841640373271178391627158685195183977567874349138068024519203067825467946042863615826131957441966620885395660088717993591227526959426794794354234946994730005991391296027005586174700990065880040913161053828089621116167012630389382785183658810636447630227175313759957866700129775406805274953002443241566399814771947909710457113395922109152370434892875595476059599635895913658666416848671336314202652080931865650720453488414286463536791677670715461806457723727672851715666119503158479830892845408650084484072002427839614174241749358040383665423406217340313185032944243740233398177794769968856831158968669970928086959531058350426902971940899732847419483567136923151757299160878732398687317975214753345254001948070933320688861067464170091350144521325028857862938608500407870464181775851945223723792802143487436733163735045958639707012863316913634305115601500737353225131496316779062544474420188680512874653555834384266479771336338087580716493061510000512210332649664917511126483117357201168605133096062299813853002527542791164788853138535744014225778729733117590625653681135527235746226396107813027569605555193460916349789733139446244123835497712696799674170332160964029576993546323475610820546600701489331627724031984312532277289035242425296819936175670252553210848046439185179170897960950921055202784246020653287176137963274993724019750813231245575317497453092139611674067509316420078350393231309836703961080755987577363530168990031311380210505222899565608641580566736737152735889530922317829792997629674172131504886730879713187211416803617091300834383679758845444949023820787694443408162553513998685666963534062976850691715387404494486639084546471859105236418635997205698013239380371387087561319537011440542039961647072463415167242629956555960046656581168308193975262433760873177588634547948762605126125843942321869236325498428061855403253996993759861050333765957887893145732135543509485804717283219623694563158031639733098570666618320343827034935149586484664372066504927490473205989226738038119736863786119810906002707459138103696262339611623174304554754616983027009658711660499502472488062087318210633359017199638031397052871369322692943856888208787744447906131030122422994768201074764631122409723159932131293029298425249778381572958868660144595854181980112911774091069158038379317516392856189947719731720924061892372636186735164275619503086651169288835162945438082150480674694256319401009955309693687144695708315271582364135273478565828142946934484948479042085086771612582828117281469631152544428069923365350700987243326058774212636013567206708218839935177697383955099624326712343178933343458306447565411715887951861931823090159779244469642662873883013320440437287294481576446148330948528475270158570224077524983975385087374877272956255505437720145370245303832441894748824675051942871661487420846864020840889850642849913774667683905385425504728236467127713290940767375154797781646190672661645807366588620277755107050975413650954019251197411515783426085565171759122011951922748696145537828233686815349337647965403016918456042137715736552946865770429193015262833136998414610682943802198075495610021052416,
     [580612001957984,580577642219616,580612001957984,580612001957984,88236951144544,88236951144544,1461596415838943819066141803272144828631953722786,36833677312033,580612001957984,14272531372903084953836162937035596384640175522,580646329190496,16641875742412316784232257566029626371375643636297592541635400495133515354707770948498688220822967492,580612001957984,14272531372903084953836162937035596384640175522,88236951144544,565430503020769,567627311485089,564325454709793,567627311485089,1464361708243561616335624400007535491143191514530,1461596415838943819066073970941727094316449942946,565219046984032,259775868603384269922685981980179434430755927206987759693095226922730014082603537482679015459246436,283950497139040,73117594685601,73117594685601,265783439004225734624146363603288008423510853539136781768284152145582552341306118535602767749997211332,36834985903137,73121889587361,1461596415838943819066073971495707003184241741218,1461596415838943819066073970942304680972955192738,565219046984032,37694253304160,283950497139040,37933188939809,1461596426727979560536104801770292118789537959330,268346440765117631283758124814127022345128734839012224742345670040950418581141374730956925012657793605,73121889587361,45761303733508096284159240621020199999413168547,265783407324242938773040517788746352726518614462695014733373971528285669464926031930727151741236325220,290547566905696,308182880614109742061827413289012068044934707198677604865781843379179088472241007526973892669910724,290547566905696,45390834698592,45639669130529,564188116419617,564188116419617,564085171422241,36834986165281,563087531048993,567489872531617,567489872531617,1461596415838943819066141803272144828631953722786,265783423164234690750004324612180051388730070258309611647188224306268488718040014684243390126677387300,265783407324242938773040517788746352726518614462695014733376617563951175498281100102989468976508135460,265783407324242938773040517788746352726518614462695014733376617563951175498281100102989468976508135460,567489872531617])).isSome=true:=by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1:(checkTree 8 (baseTable 0 true) 107 startPos
    (773,
     [])).isSome=true:=by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tv_1_0:(checkTree 8 (baseTable 1 false) 107 startPos
    (44543760778310946654837287337354751645873083301213647538701792877847385212723739149669641060286796249531615231282003247003983717253861354465694530355785822309023448385810944409106455869095911407656541321462949541505623546149332164389795315893718064830835659267582731944900362977300481912471034013904540760056988267668372334653576452918421481263241732920154089352759867468435190081735641474063733538039159038509764776647233621874281253082140377282431618133640026522102800991145188938054857737618608891743618239522840295079626350832378164804000184845455378242986308073533223814747781879454341973506298041022269168162058999003146103537060350720669745518874464103195124797049229833745668135217974101762643654646240081951054463948502334875971276842650419531171953575781731613073648571936038035898450216187343292190143656392612288189500840829652666286293418983571844093410035148890243170347877193362487414378989874772094624078737623449331568040563848070683389550095853316016546478159790594216628121903564123743327593410176532745051609238717836309588790841281783698736124693747013359932337548196666677911745191475975480023151456410567499197066154719054735551736043243920055770549794387902665110960151917700023737719068536181368962208723064002425710933935943343715255500966315315488130715176816005468103397016338465967284175732781548619110748129925852011121888582095149033295921213162442284261465360548227194738268115817771697876230592066077580436198895075263714244246527313688785923113785039646969152646818339963200050479758167901729307839986742999549631945020339014511951961642642098972704404228924930111861408749602017217288470022437620539568726267106155556529262093401416656614885698571124505211948716506984333425916958963392993844173285253563956943252759692244705228435811898913091779593200879844372788711266911596959439255023400092502443272862231223445915665310327926752387866890915901515502823197134577537638865267003882795971912196081574038456734357204831496796488643117389062825488315778126332478967592132177232803355606962515304906583232279853870702063811673858387768453764929260290803805754736422921458144787098069063752668219977021924167069480582399298916614103366414359723920307996625914995094067710417360797710679994281703349006361168516725731499153633283641085089261639423510408073569123282928287250443044004828166361678322182274502393517149056237190032366626076787677425810982953046760580781095613707999808710013572417086248702096663405373894596379850281690202696120588613716869114533966324689187003577555227040125922764067169974492393025388485500326180411088607283334430114446692979720055632994783176185181102701168493383456352426820144265934263418193322939890880225453054433171799329528504666601029901862810335739170598326990629050145574668883922939419592089227106759868837760091955614157993923660711530818142693573010357636075606949880610647029963240556278981046952803482603965177220060406046159904272675333498471558381041269183285497840801205938141963561550490101457004468314003722524618927350514028422312164465458674391376572112568611686533531780509722886305169779031555114061811751207346531927165548469876620220949494542484147822621241924740876456505782962347435494399611971700057461509531901659499606233331476536207557592245028993296093874120412036216325377720090464050200211305456655403998987709169668665968800959314098617345768821945942674859519688682373290605818942209890430567478246536779774117577064803641174905545112980161550503266929480423019471189832352879419484572395768583525773185642919821406849531354463833818388782851084835629694315615534556122821359343160273697300150857236720443635957135752941878415243630080440079660277013883888195546745974701852438416595853268597410513697914294497726022592355781356334110610440396257251800245663526271718094254246884399182374369220114592915841099251777837208600229292708486742347570458979396553306381564934551026706404452007537130965248890948000783609702192770968573635299365497583683974395231406523637626613108084912345570983824447668453634736215312469950776192768732627923607763420354511167090703165892983042510780329198605398350994018314115157157263178667839185261002012674140371660323256288462372381186257249331922966066833303742238953467279567260394313956584333351711564093347823258955454322459576380603127919003548881459808340609618179987711873362601663074212413746188514426453749138649584231945123186040443870110806074287873727049058849394546712080208205313351308658561380627754334589942296832339533513820513534745834836423135167010971373750841833983506139235212367211538686269799630391406766131460769205979200208693947083522268080187745120841482878095578883295608796742032849469883517766249790720468975014728239139090608292702763626350326079065433739579117549421255128317389835248712677990932571882983242264145145143975334544956312207024092221923448909063462379053905428717010965123910546420874367165922044569639082643712235734926552955937537185313460149750987190927968280502981192568307221134333570982509739040013432418963973450012766887519559821844774125999505302282071873372317325986698592684876908879211066814620594278134809292490910038391699585905518360228019048299075827297467124215898582792669646796228434871360170462074237380854400766150734133069564437469115878931396919350261230783417175971686269788020244440921749040189241885285821090508460410860623235224308644108914436403792734806806570843334517669190297726147856077706474736238311129975392091793162948271764048164265208493597535314729183983971741846818530343058027745540240573501005624541116141882512841086539607836032433716150852802277327543158033617712783922594783261625101594164866714868735197777319160804873998245824554118791753626483725153760159231589696061277016985506565574280810142629370331787404911067467339724095131777515274742726104224520081048656695917880319539181404122690738603113058883656333208014963730572479018266705805946378404236729986378573567154184806342707919412172219097399351366587553832997934253460351332153525085843838904352545785491724098441465652932769983216060803923697070433994000960603173023365510855607329866659224369495481614233814339139621487039088380584601235413745974922579925866924836779437161647315803064159821015172351719116053285051188633643630375806347662586393157090949439582441561958282017604328567748441280167559433843007837658994597240607670307700017779354733479507261198334163556254927642272735383570279132395015972545918911748268789144330830851598024698469550228950079133765879365306978432955111109829943855548173169494082163532019616269758540339685043500939879406888189598252882830494882604941620151228220896967013144875002234819067878942534249082207060665236412322285567581269325567890099553375608747298792419635037644401064242278384474121461064800081875413144689550165117271479350291523057123377122597444421773093712868859690230633697373272119784005818082989161378294847043352124938575704554555388592632699430955018898556537816691490146916316610955347366592093679221242887013355609743176321582115947299559275553849612948518874545712761739560676070951357200561329700232414326650272829201047514676215811615529735355198294440659289610974804930863152057883839510152545236386262558002312119083276547915259470413003149650818520476875736461894222714945902894949896619997140048158354348029236904685703979312433744063678420272840062133467778082836488022381882914443203682012441405228256327408538616814935945335787935618122027482710338687738686049283243003273525534035164898218446976415762599980953634486405650783926611241402834135530767217936825187514650391621349036331696632177168457119912465946702135479617990439119128458812349014623315612630748560599647021424062889979377321152872603079010099130579414700939084788539431547214494844856979201570086178412833070877859036555789682769929565636321914196116514257139436560186553134593669620376443169787104897278454950949232937486524034213632197236583795964015482472045215517903398036839586017772117427080803424825020877083653992465662283302902274047526325934952222202603222642781024319804055679514756926140280026902154943392685560773290578776808681309955238660268994771805103490497872297909552703035600889679564185772580656826508314442016844310853482551448986647068613153417838276692038289660142132018664535116329400162377091515242108859790744084696840460606232587525795498266987656254418658014961194392388297847928441553832105311743918276486683631160610081702136579330644173195442355814587729937699191625937443789054111956745394771843360200123071394562546975659248972221167074466369307006993826232804826416330170433919064128972556236684920960932734345912041262955577775509720929921228567062841491302452919529101974983968820715270756852946204962608764941173692568034539725445422143135644400862173225100420258154748482251437641469437456701471798392353578223798378142106905456004196437910057550160159014310547433152162707554223480565585595057623641250222903989847298548904153543736300498396403455722312007203709659604355548103107641869715855622706776142277613471586519875785099577416500527532098715549961483489685391197624480667978905550708677356834734132729997354254160629738749485375664118435005015563328009606759298214497577777771261420031525986605857860913965345460251224256295273798284329321023713672129507621718121681682575045449726628027516103046505948979650408981628143000210934492571631843369991749018290540115641827351272446785567695489633453845595956134277649154235093466282869921094690681235464679046964238388033405652324755677053025442481416551267966794431007846168045601522510720572699427294354385279584449026187850609225907755295763889263875087934640730810681099288468991700993460269689800880118149475704608972998217477188364865512620208182967328946453345219787735801043893290677153966241881355067803064785844911509408669305240162775461235994743616458568565122251652708660624224353462445391691125552629930670538839722502880412911874925164101129683335736873411461848470156222232040305423312408599050942928600369310009631528913314544249929706404157772396343357650266493263013967623661438911998228805386828964465414043605545050562434263994195950980848087378901862144539835752450541400969930242753765167595759991613112454473964878629600884984976124276771500043492324996996117698670346887439641404747100106399944038565708126782712185710823501155938443553003863351453275107827814277233786975333084984356843671778311486117021927974033399916977371114500826320389166654225653292326447257276066758967260323922831559308608661418000059974437324912410920669604773776749922078085089521238885794414928906693601560669845591345032136892169950581700680212047727569415341517316698349165833383554051815365197063514382086975069208231275070637275485986137000309723379977118382791383392788746636678585459857413698224767547629441153519633378941082131741320808296692633320625543169795492290956620488537747325525943698123689898021942215108015915835620661874291997847758684900076441832755528976969849100023648399614465035743309578825559388053585681675559821530937298156893669283414602709894859876903670551636113457671391706603745100435669034362834078291874637831760432710730746326580854354409612916930944331690056937788673629146536161151756619031279721529188997888869879416262395104209584962543034778821368970422335530987858300867478550807207984408474583469550646315400547779485047974569553178381919257966877351565229140066004967727340872053669701698762322417412011104417666414621050849674829244531545819494206638626181318381499262300692038638184849435185204919136853355910814485421058098480777912866565918735403986522836592909177591870355994681101857137528732216856110489433196303249546656997584942480045405781717975317293152732587610154546587028647445383246127282046791017484946820133419512428102933758464901952954635877619387958754891519945511757265624597877260281919809564612562631688276841147546346770195089740483150722567463712410199808531132265789184679261392450994302596841397265340611354543086875579122185713734654039699879559653410061105803133823253312053162552069209244901167058947775666023009134324995238224349391626342775170016579068702507349968880310006590395336889024072674067825058170811087411026740833625056064593393545934262445362831616378013726614829455498842963524625141914620520150520230139356930110318396573799610162921669061333009524145177944561610741263690653633839685529207542028046765231114859837716304559646545901787822322795206173254320847989490952179888017139149513367340389297062179767838158400172197891193660048615001009526012061007976472360019601448567528330162736490983056700978668968337361995583545154916207988011479090429769593050122580542789052000510492160617665321027531811703911575135308642395974084050576518273303129649438958498613507909771037177559188870422766612066852682189195467257897134119486820190016765940328173926614205868342550205436473845743869934489167679648933069623515687049657504180194115405096422917184748317467708754733341929515284378535638158236733036827872950816839104900371115958825186582203698233719197709306929452967293357343976339936505974877056658730858078043910325540895662535331754808017910149794680203888188560265746624502469805956729121154408503690447096840201337937194660737306388197912348209711904976315925809034293972286149773817813692911521525810949833189407955200741295390454372908849758048719885055629783255693422640917298191164206844047063763288147735476739828063106606108503343097035972682622885090998549238440080171419337159660178215756156335784505515374869921339533519194750111721037473783062579786071729160394819128514471320956945303034008974353941880354469150612431649668048870241656513317805780527097352362630195397624692219679392808519952162539130350303142173532731647431453214654037513797753110827229734860643945935026609227207385824034061677926946516005527767387242924855173369040747154705633521379615867108623226808825479284648718364147605801335780661739634201419012010124276819698226432644719083730118392427651258718118086114229105512692025122385005043036422048408490523611491400511553466636833279677082410227669214700436471392318242231469669175406430633835517892204095311504200642091613387646397796493653701320345537451381619689012817082782803793854321886492530667517216518369831679184256776132630534676572952392511530838463887046800009767341669390394313544826780748439266358307675025559062370720113788331098264709151396512560340767585227344323022524568713991913347838780002405888503827192213960227217788949816718884113619924521715900525394094310286662468717820319384400812273787296105097641944164456793113248896872154839655989592140289294959972266911485510639587429896364935185168359820363042918499975787507042427833435145677693797439986671532387049810335988229659078846075360133392861169815316622106409094130240279048622354165652478427229003282122559241036057896696001890396214663885846280594583692940652905403448461221160818846278628694310951425851832104909044256463814305155207430045239291459747497865176249682561848904251763554148099809949606861377228802402863399469025117969873549388402251037802720744125396981855606611352356258363237422561698579349359452578209509813954965909826518765977934470705972380125985330688590916909530835618749707432939679939633841685820079604684736797091978997726357927924731029023115267230704888680067813494803114945854235105353087505679391090325560508525605208538602581988249007394825492399101425064532406774596130381389872437156840216564402123164735162120180992926430492396099881568009179201146952798127884145095545851196769070290365167148050241097339517999109097539078076013106447048871915727807491821124869668642920486310296259369119517990442944311815203795931370331430217060817636536156225935093702084778832471209414779440168615678151169465944503574750342216986206580106686353232020971844634966893330801093076226056966172789516055722655014149899193407882249338135442448729338810731700564984755020821749903012500152330822462843130240807691201890717152953055929923566698557256972593709147788793407310824025154143675452307535180843402358230790841452098216397607276221845155141678848306841961987233066596888511001370694567103884841842493452816562998535460920726422630986813468676762826828272637158241594926225274277008704801192746373082621354426711144176992394366436421452861037366577679482772780543217472139495751944242544985715825047492538761581881693480272657028786712315363661814649599965226781163288937061795436243457242148166481038037891145695811142829104877140036127085286507518060513199807338778979679237143201792782412213306705901370850027119998674675636847758517558016661432958951270124862356439931510552461828555411095079592220539425055164143421478905393207650056310616517444219604946375455593438889252754614221594244315450377114305173381464693827225424738295008697098483025235309202629391104913578805654804254155099991796579743751136007904791498641064997874098558129445932243733957688783861152740763828399757729452187999856990805391050726144945626592391410358924991203109020063120455482589674849747033686235632148120816837930398079635701211498256373148190104786713038384586297273519551115145307268903410989091697605701086768532857478235062759546426317335380879287211843118603632259536510995416400611071401236133253672334034518275156959990660338226094800850368076180843144831889568957227785460987937352779730017945720409739413626395612930657255549666467887168177064260153471209369252068337061602878034202348631837471049444360140376032700494814352142225404038526372214960972820996071053536285962020807884283446209503420865422654319862593520130796034183775070624198590614683993129795725595031721705389974216643209467634169716769613516868616521572209718291978626417662523590426268775098426099396842389126061402941464040955507035793324244324154693824443388688545868011667795906508405223487774916006478779791701597886447748773295798074415229559203066500021877057242323689827515287983100532348988666334023069038426515730211724725022294594290743822457160043723080038970039400047308388366998165454041204829876333324418987823192817123249305650620199953575271534500059021711381737935924416390524059177226873498525710108495938493033017617483932214879467125592095253592780126440787202625845814209204317882058884388468670951628387315096071514175244311727075173358918305012384997263335878705129725843618191321743717612308022707891962877394499757435318425615862781301782067374563400480030370318696151400589531634491346872254630690990273329034801650367394131028118020929199843565722460042325634713044510101090411680486179001116791756633956861316414753667080324368965158187344007009848882481328251097550526710388969932004779127109896100631197221146968660387612701457229254882668278101044554123727345093961567101051895664478972443350266877712966461489180204142513501410311950692173771176316496551238651839940388864298272641080898767501785657068917514299038991097893207545502427711625068427358398872179679432761495458744025793337534382140458882033514455743693362098532802099959777136302292046336090087528579694086993547314903897822269334931196676504786663094822121277546400939465194137587502968852732823710764385734465898010931338641926331320569430838947374379648964799368126244842469889832733304117039041936104865708631497801313480826341940636461095947755259531753475085857675688385598576999635671879607234476718109968340011991943230864700984458583477457937154320961903754935591432941202972409699413123091120744234829567542262771029841610705607225124887612511273150717143202914667842456029966744897561374013443039009918486623570324389032275110679302722719882949161557818363164876330831411377213727476821755075215607730287972238976208250337629886400944895907602210791937191055062738617454991163262284253602082154808544511697611633294465752706363146531238567365160364685878589202089456712380465898190510548642457657092109654685406513809553247208423772323121949281382441043521062815802862948656031831520700118379376334731057033023735539863134142022627612535781946090726953213065975130074968487173969167784120762536270810096847194079902527845613673576088818469898645465389888185890329449891045758420735290592143699494695442402135336572344683985578205897578477903835791672022315267962749406785629983539647887470320207903066366312499128336159834686860352480029978355668946304648869094004024115473185775655334324744727413697445602350388617199664874823243405057302018183610590888379559410091796413684362377041518077250698833966572189893363951217066891052264684330148221434942863635597765942853491363679102095364831053179526701035698030495541457796267658213516188316569773132133253294230430948300019616118991482180122346027802243487632973236793484680850806411069682783459892844963766290446729484211023925734515399861387693557770574651220342302471260418379838304028564594718597596359078425990356712343534693852781248579774549483766946318202840814110739426632436769883615453514165400504428159198687086000935381288075704447138683758996242615841174908782192899996837750973409167966645512328723039436577443461913579626748062527433012345057892435280631691159436932451082082198612972426275170996410124224475408517753613478897573066086822393612367448666272125531519310470457003910533343593148177344637215649338253843666823925273204384711082887833346371257876950876892849410959448308507658399012824088362167134726244350958393039680723794831915350839541246132464349456262725642294752435315795373096982958662297526172677034917715349291613999269185145326611586898347527149355644986898989089525342948656501713905386107328152246156852467880279823717665732188582920887321685729550305578952389017084899463448831810329865185314992281541406024870722865856784729648616905725553148739785452079730743502080310360024361719487507166226475931320974151037991815300155855723078913105019485554459857043008366146896375967369854204619766969577751724391570998022831092918513350064734532891002292045041139119465660495524271455579359670336543271970341133777871353568818234425370166458041433861960486382621996080365932189459297178833764840056772331199132755136434099462893110990807816528493501056004335543100398849616273678870923624394275501439391537164832361817782547161279822487312024267179012698204787159210631571774387142745334358117568337812637063731178747437682401031683050399093240294488289838271151479289929394695926675065950958696603545971805920589857100540547967466564805934402498348035984232746786805726349277789476297843638178023650382811612157012727229556095654257525718795424568289598031532449797023720205099362818346313542186460014631348811771778780956555904478913344339841360856349832999892939275503610119849944485535721477596495776227536057191622526793596027379700285118755167668397882283309138280356144955070004100129318166472230383606112690897350588131242185260398939452589945354400169145700511928879561790800708009170770178039535471820147780921510561759273239034555599694072079666863529580863477725854143598321754075218102034536429902357363367582438737999319674692862334487398207066166461721548493448489709173789590306626336609270348452763195857015783771067049626738530803530949804118831604919015255120762520250142750795512045354970003503978835125340861461311694256906989694029721281473690385534183335719527055199653977702579286327881676967950384514855613237561253139482293580983708402988244506601442651701152403754458108082815299316828613558108310412825223347110983914528311808804069086941775123916250731025213919279330097810293580975459329552502452183593801252341801829392145809536483386813802088390160356358753964356969874311607102781863232572749307074576164062474976457158236370504958844025879989280361504458493667717419479302653606972424621439769828394967205809497544791600759703896290380190410927644282903358109564903215796383245427354810192273646995633765139076482224003651092276098853757954963638454798242677777042591900714416675821428554277036708875177933691530515315536485548275818462854370004950728862094408511448416916079568557923965054730063101031572932706162376938056147825759950222113917100720200356013743233283790000981655935721787581111200822483821215582388484215897591710584905546727943208643902477102594698840742503847924229248459425588745720958784481744983009443150808455326341566241502963405041766896579672429825613140471769441623772594124700500310098003891330835980745129402571252930500813500181625104902643057060818301691102057762638047803449869294259362960873008290969383422058275321940473788785785416326971281121081663642653444042842171237310291071540816044781636354603922562245572369708113567931468968183919151251423812201067993145423725444465637982725260254319808827850236672148042472151297903984880680640203765570655695640658469706948320543993104022923445174521819154352289755542406781238479434202587101846086840987364262851694509682094273360632140787126643064457799602397170319763453202359606720406425526649067437749396785780621088731200593123137254492822688900715437166694338566358462950912642650140102402678093615564942677920013475457514259290657175894677740164002825124323382004010568089819275305094200976516144225188345243166081860788522785794888242974425609916248757684178252710129479017727619544618544466829295585719599787404727338190558108479799017267340793757981613740297023324475910513607515053838406861927509481685294547716726975863994244096324993132284138178293296627367130723832585232823862673094358656865979995857232428069217204446094044204546613275062398261057098593476209672170082884569534462496196138330188707555635033799569083941210903216274387929419142099521525470221771318480665631722026493344388331439544728002620045993772841885368698053178269231116624947860706923734397324810642873660220733842070369421555116943227808671187766315934773267670024494521785360303198435163195423014247707437447460133397653003716348297285785630067052647724234486878827248671449346407481173516883574281757786782636252450353505995214625940376137095536060399815975735580331150316211534514161499289259952767555485093636494491362766369903519236317536586441238228670631035585444372926648975892600826263865622770537359393379819208237357223819386310698242881177398647531574767711142040557202324433297275704192832452971777600300733315265089730316834469175577719946379138221389111486993790731782587816850709634371283941573249845245252365057780662157978403261560327888832673186437088790526806002337080456322314814844873969383246268855995673980246499737842030252157202874077904780927545103065719868207857413414836853467486862541857626168278805725000551717657788265736158617835669488324406565735035814738652049623538162969575574831558247312300558893506008291828630569714406146528752803514461264131003114683118821209759735672243763055539220023965356548221571268023209161033651664663155964125232616951048915277402416136642738753558721837412197010545882955137782058264521742899977246749992362831411076422445968868949471403328338658417635711164399633757351793649622072436870551656856123806659216133664134520994959355477456774757393981437169167222484391751148298893533329057302586038152985271559143361386621084951196088153456329990011873957100119969730021187685021041280656565870432764650855171856929124707186460808202120881595202752180744414138853580886557850760976732568497718479809027019547302550066474855493294193215773510627991116566647957992379887526449095319415713707565991891439534369207155247262798385265605502704680134734720337972417560525997884467312894716569920059621461912978435124421602391169889216306551528958624422784591232316211753562792055376497498659902782532740277926429829626975549631985803393430674142022862887210079402409055375993307874963185813652957022303340395764899002936142319419300673185944626003286216336420013143109116712941480311755481156106278670700885774087816590604075093895659425777092774423147066834993958409564430792985393662445286560655823605826546230760470368002530298658819441679289501033397376319801881105750927771828712857054730465328340149390430277622938204284545939177078166701791759621808720489867658173770637364154319990263110716816174193300463388670369627293759277653264903615075755470668187472321250390403962665927763326248504512588569809221239436023565655662723111343412990979347386680013916150889927449416815486195455771442132961837819457557205243520992773759970275993570199714455936589953042184897823845291878209091075744502962683265328288422537768013431027538725004465017645075243068649436652643125053839500454770879379024312474106270684278794285644955109562137762983577585761613053306643509609413882897843794977903642426594779859335764302937192129770230914614202655628003591088335255885234326543230881440141776872361233762480462451145421644773670606598023432700959549671857841708342600497927801007909288592977159755926813823039656827073492239822041966097288111495940282686093429698501781464057715455833930808009294550037708362550719496404150921824197375721113312232669014878408874743449235202578001167084556531374630322808965234352973559805601787507104129322682678764924452125112196999985919763334062032315588130906542645753205701487056242419015234143616261379361048298612696131034524931775906467623851550125887583605658323671077122426054604121537749079217929296583041577246641316254378781516507032925357856919552439571074573890259578723924010563088486108290774976039986143876663149783659556151336266194715575297257233384688795057278902270258705054558703471600191113189850031031062752883467489159330770455765409624241619476256335001164196742802744355483727633883233914248376737545357665039710393048491833757459229871003696567568315146202520045341890930725902316976007177630881201941672154917825712003581905468861832761711505036856813269959352946305037551777991512960336919369090796791761901152761209080837764357779686982800110996529599778775739901212831405718895806500003484553499009507281026481597092772653479565359357220787219570803215355622404035787966241563578631538339278830348901365966671163615970081978879574085544742797633817842019925990645578514325404393304871841070271408445505137719153325584148904639095968137623007492185310970871284449249936644521538917537187478266659570025249615909843629558730183819854224730644966418387665251427262693325275520738171011292891383193254126498338039053414413383635928186256199099295546925975081050714965806368065020071202854176659967994898374530304685477879427195813100124334216548929871538235619914944843919011511653969408071514454876463731594556554853301634457701106049811614139615970207157326125676200927566346723680064131111218344646106343215687601171462803018903428105888343676603459450731373307781853818495358697701414204600052696377828579482353277201582658345945983090638209341105018568065092920668036021914106763928408247206823029812564266248697701421129769729219451997359831541582021107862553099702560623728584747774410136479606055948528816744195010607829904482038028790683326202465986513245487818444971038196837196007814519916622521811419683415385984761705202870255671712934268065986489861306258957941227922527166539537888774441882832610843021295448828142657085457413756307592344147013022395442696936053483741852346142267753953530113128086220560332173807159535468797629004056960846471151546401008014518803091861039795961257177496808601630764646882433547761810734673602316089988725209633274633340630742487525230973460466900592522445046927316150798329668994406167974578193082306020491747189584393600763561682574680544455491261497853713974620174516653756854527205080533260648467640139246930956418303111355420883207936176607517819232944543534593238552524921826177373372272677960715800864428179105399275272154440283892291932128039205597869112963033633724773924502377465511939352228894520155464352559560938510409762924904826114126465950982339484238405702340850399805746623809236202973684618782471447616333495940519619337928424143635560764062644762517495529377762560049827747563642792093504543980252928109838556797796780867046187552440908762239194545449275925375044714399342840668829476021954438847384476544284644601580698439582285295238622509389840465818126119238577451952800953862861719543397592409905821619382565905091851009397885711092108211691114296587506203034275726145361423715120560588442428039599690565153525896487311897754794845411063318584161706735649381754173315763950544284435858109595482807056858951247317614551751228725840618373096556168100034093274641523008657557170768700570985792455395557015286434983431995678076976179303103532371689508230799391165842755092209351659603145285605259222303799987369945893866499291295483333191246342332486004778778765795001003873128345419680690018006705026224095368770646401190928427218479537274405117642708909943020351588858447873715134346589690203649575399940859222729737549934779529991573615246327732669370140069943950745631083929261500453347154800876439890846721302452658242935012944905924619477162681769421344014600175096150221187844165174968579958425969389804390769656079642380597938059102521482231842303905974575637467444429005063376791152808747183843752802392395118686625075233187765019879760984189149527131168087587285516083892674198274739696693555119645867042652689051839432987898166248436638409568499747183499810159925997930696474516817017752008618092209123493292756746489911736669253562392318476300459703261176972901532986401433076383675713503654629604843397599096780868904551696994788484169825535208196942578835361917068678906241349329639473233449208943990595159431802976728333443325669745880911658776672541330688941260377669927470834484854123711543628466455407054210514188849562519117058797630969864824998188063267227629872021227505322100207730716433719601834885375687661200904039248043298888609456027874210302216803091292184553077218094357579632735303814350948502332470911595838866954355890444653730278419216594624329497496146234172054150208042995820890928961916269969870662338124563505291759600256160322328395561985292531248840219288597048521958423383948797997998326431955148554298707713833145007229471685200960956018869664137641152193348633005590608417466957994821638682798804504695828493597934425413538827265758393942284567000240463897713518193264354446230919111521465796588362649324765456471570827876991469571120974460306941393942288422744952023161041750449820410576908098632585321336559089164831993746698604010277599916700546570778247822377506636939692944531106792625951873830521902134504248100105548290718168026780800920150975805552870914353006144756582456733452070023116044889112862597709148665800503846290636769473814038450856168726840276255886047343067717015798086036200633838516141517427352421554384267447273133049147513121275840869888752599082548541224403500499426834134748099550223902450902286850569324038275644183144970012545311055820427876161812539293101003299854597170279314603325741126584033907950452386584178929949038866943810285713128646858011509244328992425509785079829929593291006670049481342133470723292678378495662632836590276065054621145586112943771493246771927379514644102676763309942103117715008594107724919528056080236619471436861261307874173367204309341603822676487748580419843458069096798391337985880224204169405986941578650559918469579372564509471861793886787984332040654032135208938208097644541768404335437035492231500461545313348255189754248481375509820892860881232194247938740342087775698896210752173798026761216143194236251865842753001440820783533078511758134274851844213336783222364162537630023778672839544281273089895553912351131874986289424911034407420657532771074677627468885670995618355628990417100349601114058776442605500061743304255286013271373939876213583794181055318557716626305809402921351068705833083489103674133457136999120991618372214202266676361244304055949111189212938276655121384000432275891237322290460647326522566512320792286094701026166219109172262424751022906112313803480682150214085648553824719543623231440871336303889832183786264861092179687869376909246843575086110797504856666914063828891015634132829366171430637254183958226460806938865651773482344176041790901766963446962577475218197558929779977126158132299707166659816866214533243051094236777568054770358415073009368423039872978731831675505788971226886257426401081966551933503841895621748954556707167047889401303203372878835023215958113768356652117267470826268009062378597590328504102569786012503471290717268037458569823316434988794713757279850061124378423208199127712032203177576770751251124151167059146641899863910957705774258619328924836253511010978038351461719609605618522452944449541355846863577249493721263972070640500798220920532865679508099875041826946901776855957755994679460983113971295318270826297034420137263403504157690054618582558765489291242320136224471433195823829448681405254824201688954310271142684066016534069896565402204109767697835082997997588933037163648927260649542038709002374913004692643102966693991641584851914128408090564663130799158893816269079674964693496158207531865277300799683097259005875081356548584705128718880244949413404183019709126951077068311857896969185321830376597758539541724564339771395427247657876465243165998049625046328088368341152238326188375037896025707719451358446849588455970883059250578685920356877442066824367881110696102884945787401089632646609574670890424745828033777450678332686370299632762160143763317404845305884847700592453596767972541508524526764758306394099843643243576241885683639547082330691916765146583247916366923713282621862723483093307213034748300340895630197497152879402483777345511831209870138064351156120055558535781601381898269965020043779289316478201737405640670332358597718909578187585778912208866159982414287880865983580332068523530027586352865482597519348649366931064435281007885534610347960374258914315979968710351816252474333999543215117478902619339736798068608101517371762432828225092370654591392254046104816626855972415430449343039683389840545985976535731878110983748688371981463454501025355157712908975532306576960939624904561675069650746335290012959425994997434480703223212981824362292397764945714193972265123767148901766595605297126955842849414390868962253860647636895099508298042995849739181765352739353260317241754120926469264777568619390341120301964670461485013901255663489773704055144921237683007298721558800394345129868873351571601822537982651020028986461838098235077783289225525359227564076398496723850371713012384403054718685943928929877509853007692404309159825497456496157696204102793751518684090638045492808239655002935730352272787783449195522754792101005837587600016113070176354471339762526245735666397759068207490800286567075969741903317179186026456988395099000799269005524217649945213552515975406968294017147232206122158042891790238502348470881061294880701907248743646767113473583750787334181529897861949672553711217273857705098979303040117209896821196161764346884122931396404608643558782172923630259725458960263150488727094917767702565569516010409596262338313896452993365294087514287717202516596536437838592664150302458923010398247384590460936300726379174504614061099916423286513347547415221989046953260402843983590450735421734519460746983639677528797970073121723974848245115519969893886419023779113183728308846279230304178081025892041125793195292505229135136870791439645306094548715086694087733137399677922970040716607031547541898774366652540770893732046509121048854001572126936859651347615401234324330653420409762433008823547103691637501146549038082542459397893338357268921338332947620033101512940719693837805226866848703933940460107691792031782497506160392708247280915082358665351775133385818708436298470688828283099813293485771500631593560353551078654410606108035573189274058696470727601874450469187843360570347660370744070534694371261725921860598135579998028363588793607538173545923230664196856226992110137101785802337705124413267882983080837906630555231065774075070927554309795796040320591400182964825531979538642303282138654231690387250064346290731727269723291655254442989408712307567527299120416061223547769143078582345714894896157105054229867607271897090180751690017919045076000513742725495813411064630331787491958124878143265525328408947810071623680098283849327002812311134229539851475033407706040826274484530958388242426986557780317069270747097775285892047334075036427758503701206274538792329812757043492440408538832166964254993477328496877902306858614918439443680368282166354016011465950049915965286999643616331703679763132128843290489471207904050343137956582865266976691884033205932958277853994935171398939216804132860449526326974297826156862260880573637369922215442761840358138735006675020681546964086825147859146120720517735556945870314590931771121694613265376698469211553575111080588495069041564711040067262840470594442635418968114088417899817329387258179871388002736529539697286133691520684105024702720611030178838124702901195786678473016567399836773532274044735108433547116631354377167644754431242453823640934308353571633110430594289460318837239623757811054672676360832326700714978652490470171476912429728870778415376948783207437116006608377052288038487670078621001278343186496855407621219914231154476088558142297269432694884868092334202310612583479073593253909428281831496676834888687518635153977810237024515229665639313305725274009813335090828698075690671002859182478010606076109776103807257161960122608212549080489239875698022724194161823482562908236492391675412906484787240704571793591447005292503435337465383557694714756253681889140749526385412667326118198195643708867777555874558628252249377208275164518834533510045977052667067113778509521957897025554201784723992252054096993132612102671673219132128979861324466239870587162200819256275189686146014526042557551239051791881478088693929139988773266504938756610423749745237170392914454179774064071089066961542418620655130268271783470868716358725511600714590993476731209421777707112970710148222692362721797092970119875660466666087126302110116880824958750248039997196098678910329244023198500794155809557033668804549811238896590696542532425749767862614191744675979469613994596842321936525543356354905820384620354682887696158128071538349642135380230718553660580359342279201282859735287048468486291792071632597323872781461291010409218637681813480039185378791317578150836842544622591090646977432770359840491611494618614995444597639872209212514393057804604649906565654690302946202172662585054556788374248051492449699504398250920931402240279675677493577493378479701795441541408676767523506518763499562153191479870947277564498286579056701889482892683684227580983991292738043433127659530680945538839858712239695425085215663102034978432130091874110134131919198228344096958572941009837338841770535089728952220130799520975323453287502036853759965519869732210615394169450885307110840395423402341246411471654558035934851517108692254026677727684245871515244224941136147446151236206439365658363374149953374039369796048881750830594153421045879895705187823005292569358932906617569934515471548159940132271108159029870553005469395110855024293916327179168746492650649481266651886883485092790328338520048095214547915051179538907815846615148353895564394709406163480691417725929379528872982646136149537209895060792320973476625317520311329831217891439238082540097166073319024563775125968613577380083623953320749933064452984723623947340128575232605914823555238031625473560051282257560110827414070695511557718303439663085034448767291762295405418421008796584230448754515322954018992235990679941039605523631665172950583126111914299900536358842545329310066909487462329729739096550574037659769187344446791944449853732543467654793727251744968778461351549085092629806255266743748995215950414583274976132001473344456258078959899828649975576879567696227827125772820241252904392025225908748248080363251266948798465658732994094289431926733767851751275366682702472552225165184933997910328880577612562429527684430829419282325637005910100455804892891134924567412780908222007508276284020311882575774265027180739295280354174170492202946958601509761009156912988578674799139023466747603743082858641267335453498435892443838233687942325590665522716246221545865005326628822485077845597982607269517734186162437137440304733100998686825281094994085566032251823278708481861240086670879476835637494989022182609713209908510214921459514821038300685023936708289724294916237238838478461250812719050667379227194303853081683850151725251563255567486169111813961863964712093889795427965362401389895575732477443623442228455967523184753146309789120259999293082553112749095755912680026620820480551881286814008237745431890875344161637905867238133585187264857339653276488844650014712113797317623487138072294226150204848989947423179608012666761041667348183166653835926670378550709387501984697424974782874236082240895793019817961796587936896989573481045445522103282976407001471324382720413977693690268414158290638143807187249424148274838108205046376840641033657440138117251208981116943113275142327119106011496419271816650485597490994985576603233633890092094610169159111117371367673301113632613544360507904856705025314413409148914456534941060259755305760686878703610275640676692175525768264652965830844338503804904176109977244108796127469022495893101255764474771569058401995496193155086573033924187385116972331436253209023757586446195611631764490185577253111650488629510731460282381695127616089062784525417516720746937830140544892395127872800110382386136250174155670787456255390522039866789834814541787046674064343023017617188280902524024210780761702287963299591731237435221340479954574791897543846002888823771437346495973082757652235892594121057014100956563827278654834638496657263138484285861065004623396689262739151295858225771747047812852029034271674515724968301800789765517832702862441023210229841732798982005177735111684802673322232013586714417782293715666344352354173591923217459335912509409527040093123267815323511296943864420111455232611719690588940941656929953508271734953254964922460642774402428726499899389247892969332700611581372997511250807353268242819273161664919528882969344847015632232902873170329822823617410150367629820335316402728054794635921877930151525552760412576996883542112680686607900496376397240232890192404494569714008361333447618353728605617967136460691249754614240336954008616474334790635306728919840728108206597943330245236375048413403804789373982832842964376830626396368132892143867344349697407745637720256953877343063213498551409402663269612806346343752727365343995269401998083014310747656016820224084133174864870189239471394964707908514784110933099597415318509729069231969335919998694592652746814369128667293773922388551034895431124548916233444297893965280158688281842337367387437869360416279943075966984750805743747794588571891708114979675825601357338643031731557596126070731029729326412797345544216876355761374319150908738572402531146282866018669965855186454185647716838974080205370743867702712859519442650068625394703560423270120946036268519096010585710140164184776193788827266035802229797645559223175892376244200404898559167046629120473721619646944808255710532842794523374536406217068741134130183770814577801663386275049710323112027901998635767405726495862665275402762564319456214178772280020285618037884648798247838688116482526850114857453462375377684455020939322131077341675919768675493886934882535128499982711353864241427367020531144403718118764186824289789237551474299177092175692122996479228941273075789202808519153478762852341196630470304156618751445433531132094790280537914482482499799868434237508763905052704417130641644375916768687051342563137378065707073712657384456656144344414872438870186330424987917681281135295136286602487966740251241329829880967424055679775481021828568223461727896838616887957907084092760853216695910051033765698428677604069903274352809303512221529023056556926840202295258062504941340194963828615920566552873535044002780303831351214348260417168532331460384510535834593782685268756071960621102422885522938708073234019541902261614297960973115684627033289393798145655337193938511452245895861317548516830363885074487297036082048462255994074066201236582317839012614882412223868569823844686011706762307477525358944327068584508627886680756485829001828459986049103925845626865694539366315251560070673290532769356786863960698966887466621030201076969699356958025814948227203218211868349707016948485175703147911702940277023687017459535493996144617397649005829078524756548206945713115167959819540082985606968281474411623304476764596810849499657078001010038073244366636432108799100969109633163153331425825552644479921253163270409255731851181414454255539539509854762910464615721681602818801388721059727594645869261041722918593624215669369261366709622753570775789656885084783890647787290488980127207768978286049575024258402212377923010909405617142932077114011059107777678646224424354609576609451184305107849005532485769495924557911147059704193035831078606984097790716890617010473367703761278213393724790305632489907250356477289468451281538279878753586166088494761938910428683828439003165615281721317545747029340797444903480995500446081034371903082662833965408058538300858783181143966136819929016267206348199499223196448282897072203603977320050483348570618701154308475151810565923151071802052266349658185138228519640714712111383910992216876227364580123239125593968170051851387453775683016269747073625981577442070507203014866695091183161002970979783997026120047702721544791447541958358986989297364625580074409918591167928450492520602923562849646408367177926604153703725464535434679295336411203886775479556276192226367063700926681487684302121328924535510542987015050087439583048746794160432748610713713002615259589915662844250466117805033052192615618474842653400886215631288779966944220980289868571154066159305735484197814777114038017004023736249481088524311537231973991484965819186001709283417995204441771988702455180624667465254878282197518420167842923332098705696718531740826154688047810422204101985875956780903869722139901448110415951262323582800586566018207761844909275563332648285363751556623435729694402576036064174731081428891962875982174303110705266855160200462067117412863563511470393882505916048956462565535136835928881677938606345392955492571357307980034470312062942746522559207989454378453318589160347875583733858770144271184981451279820714834936372562557311668786251790932136676296406547446071975477467901933706596860743654285314685604217175371283500818349251094959471657768501879491807191271113879615687935924844080892032608157675817774371135343711621496876846437078802914150233539560003027648775072090214244908169444567353749460729703508937775008354310541134044368832438094749028618959865258086263714244470592459851784689074617063105638084307946391948532294047147149329748531699853037467000771808917114736381975357620403242186652557398393200685117435678123585653117087509325385291556768148248717493032030248841995157858295590761700035937190791227028822094748720620163806866465078336401762792049364481597134556684785075281099320293353878560139312525796730756758128391301073002831033877626379700774342613510037689297182972225131178877793360243992945240240509271508079847024390548247785216561653240730182142873772822293804319127109517798927503183454617550148675794005027611914000649333086585047798275865811310964862852229029474605436067467552487315820169830062491188346801266636913132041917522332575385644317191158846785401720772680116528436155425567284898084224729883542605852751850073886156681553936649773700919390774404517166989846377703024790584437912588678955106521072027440603458280779490151497062507888117952997422298536155050221220221823834203296218264062239235909971452088003806875902386493660840517439427530929012877335684577074183008083216815564893986485940126697530279378490796013831317181327285965471289686080153637395366233090412338342998601627021741709448707354350704645557293139723370307098431249999291157649223613612682899149077577000309082491829838760411370713965955827767573026385172455491917871343710114278586111211434661579712200494011490616522376982169008567189434993641998328545930604776319460263045991109966554642130240927648978330757340687298987158174040533436188741677151928646962506256126806026230824446868216007133866838329314148439378144098872072991335703832058783366180234378172691667450256747000287236137967644969834528721111675371454223498872294944889792173070799701828784605778307245374090979948271074956905054949828772533427558238834310331847060067918040848761136262440994255984396609789739861070323397445264272531458004840255424327969721370517886053455452562611913411338310701127256979814962174344723603225545229800461991329453076735788195687703694242429429720096010046147779184897038628884887164233872166740780532191654350327182925876921982576507422972688325697645995201180083576010636498157773978558630214100019564069858650804837810706857256933978286651213839669815679837648928542971633141202595650398456363782793144018901257605833201723230632199946117776893439172855700023250546021950584455486255321019949478953025613355276092644836186268290757385322445066347183155919213574543002889401030720494062677384853520394577411132548587417880079049842971262955936759415948558932762887485334113419768893391473335375913237261941656709320894999916196754861077383888893285294969955615721845903519065976172397123631244462106381492740111294162712593537642359703511516212352599428485336360494136892504432799352671820888258719185027166747855646591351258036321589833720172821772989407377550083831537408462570024588196872050287299961049679587873252362181875307962775697330550152484491859984756078053003702817684966141626879028118273791813533698430569961299871798697997040987607850703362132777896300771449195198366708837490334619521596139465266764087968435030380325082315218552440136112668997863705324390100527273135673118646021155050420815947070760054494780347986838253635023878860777781076729791834687997894584781724995610793956563980855874121750232424878698782269281642262706746357138349619166713733099338097015140824736101112278318817989152465624476518619944001075227815153202387976542792525133538049301041033135422051730270906961089261502675645614799663271584440867198616987422336538182817903076572607573651491825552752450691006777632756389625682869153224176724108704484045799469649283652995782399651694381339663756662357585417275460230983604187299349239236223855138680287352233032747443112139118957300565647384039196659917198726270575906914107963409976194798710681035023055631445459540100007945422400977478951208153127955923628728519288222793842788787076536860739643615694690892474149957225327581394506512077567241434073664871454887766670925213322652250718647789078223136270744516991258570890653431714656071073865509979980607778440635984354609170298007290555847916347780158361961728525219245980508562700378599543893171986717793602678409590194839349193426100880814831127956279933302670956605798749812631471979730509482111910827585385153933298586053633800686076703587901726301393733262449459439923412346944076166863158166596533875904665576653629317512354026030743051215312347289845259964468559874030448842052800743873526536181367664856711687604791953674953119810878113644898675005477538204365706242507181775304716451961114714442348730780349059215023074080167824503813053998287967287638553529157829595106266939209793669312213343863938597881813395529848960067365416545872684199042297196486749681635214144459621419494841697452077310827508383198315999798306477894386259301666169472431692389586162572267306782312033153790135083587456295392514174429410776885269278335866712110929697309453157228452687005241583339191970867822101442782438044222343655999610363449300285139031592094334770840058762595727176254641601160651541534338376503959713124129334882460104038114621017191911743159274474136442968998337757419601036610622303719597450445750487140332632146760335219419001708057452399365468537055231193158662022041931853904181890804045610956493127816475187144859307331354885046190457154964548816403719131599487597287138056258126732040874893627593789406673602049203165246239925606782280585999060196004883682246875658190475961335982332775544046602441089378035938408889661202925054120339017224069992491037259426841317360173757954026121320966756536756238124107147973686611800382348167333161914534304648019450327059507627675374337244439905919953994860446378365140127245603000342915507586959894510421990286289579931579881379670011154501822296635912947848804170200344410914970473455273842906900505076285005128980378960241128047583493172421221985103661311996954913709435576468445180895349527159417353421148681775649830391490297310415304926120679583009088587579930828060675821367960140668722204403813418925856872740641470760393261920193920709314592292732180253988635890041035706095219432849723152818889284443388547129795281294180196754964416398930273844291576898923119956344381973312623694566924053468739872049828197690790894333790720709165572414944412428089566071243378781666928507821741522964152297460116597336776523571341728839780209157097309988629069604410100960850958151143415207685474623349825697985295429933909026571972740360974078386890846011036468601166008154788680977889028491055498053169551576859255200973510997382488241758089530958598299579299469737247739498454375224183020007945987783648490216888824235257852806855188164470805680899411700462272575987155880447946062077172258556608601593210183823568541452949965183817131292577805455286288159746275751343946602798066179516943012644815352456750710194635634554973724871669499340795993289751080937835787932984089922244283792647805869979758140362246395953074280401605121965777180882895510824548197781201901988419158117639608985556610248362366749474974883493144163379935417611980537787826193470417015114212668943036703741431663712733605492679338616779178852728660914921856862818803891526133234610315393283024223260688962192574293517078529735785764761771991319108698892760980366058486698063399363660651497929732213158698851932322455927001772629205565069644564340789553635988369865372964215121784481430368539063134251423718793027701236296036591941573209128362363448387850187149948699536393975591767568621552688585856064824080798294853863950003113689158142858553100571546127409294926592433955501566269992616733929060774080202883931990475169376589267922604006887657368083059490349125151577172319804898591211609045862796352756112865740315283583308015595365378969297167334487597228752070250821575982313291033693881280922666146610754464472463595523749961315063958834471943769553764752837500229630372252088765018716945775201348350563286214479609273780557314635443549804189057405360289842383648236913140567244518354488640098348078753943574857986637161097795225527695350765518990446799125422611323060898842818971749933164988163847035055592729966571201852256734835523732869185394178849230996107020525940918871218849032369572028950303394305742332470584391600443796748127301280046181409185588110917114718401933357956018117759247354323719695469553246787681636031024163256830127754447764812897559685822380491447165464561816037760566637278319196920810821819813406934145357426554276963253138513733567389518449619190681928321630599143109808602646345359403395568287325458721574722759101120530376792577906288441699294158896913239637052864695135492588459506503966375662758114143077189677655827735939747874627799635940717707826996650754880193448793746142384246373065890428498962395335809867462037544481057016072505288223478659107442972714397042435954513601907521591515372554087997091740206366321830561023157369786020496393721073464733367718041507081968330725038482088109988226447082807097579325829123352571687070181838618496254695640520706300550472628540158806403424468839772779822424162729956600057913612402862597969925823540353154162624657145594259180667743335235720615715902053236900053127286356502406201504315462990338680694479904119210867219327415173369413658683408238010076450103031051069290441046653732328942315989655908815879038920917470483741537180450132042009122323279803270868815167985457162166193946490922971817453580659536229972598905060060406318502289760394796315862721487439876293994007425733248265098020872446606893290488912461629656153321062885533211963781006672344708357641784204474002992844488669585188458041191118364928505662633367689027318726222890960650878673510646963036648566732082849362852321843075152883063878344557251122756544672304025132248474775006906352421882423783673234340252834383459125361696079953846535900258151672477749397817121432004108493936691029533665382629567743701528019766585306672042811409286041121515656307407387385103455847877922888160652428494858044825857239479659908099572781720078579382816736723962248547554148321489599702793461663884017286891501890331679659353930820709362471960342726915656362216913345465697834640317172924542913357520671598090816828626574336823495099316386060399520673828581484768619313833353179173068282409724599106317634753780658928837613057519684351130164024031346878563362399736061716147941993183000337938946012532620225987838913002580150677768727589523007503113539556504213915226344526124536993364458897058575451879389457163231697277832028134800457993562696467617305121506470870255769394184809406732442296299733667817885529160445093091017090131940185713354372077542941521478586428490325012030012355552304623272468809000605678935907278120110664382279078415963857820931668786359323599062678406254764687500150195742686349152407550660119074558345623619958581545497118005135473766209572306944,
     [580612001957984,580577642219616,580612001957984,580680725629152,580612001957984,88236951144544,88236951144544,1464356230722953767981429428604622335286845115810,88236951144544,551485161054599252787988895017918044733462245858815589912980910746174105318112906017684354607936516,16641875742412316784231367965586808976709091425926981789136221745565389600382828527746122385388270596,53052580104288,88236951144544,88236951144544,158605699516640,268897676423098020835753791723415774950540978816935120839323607496020639148230205615305797115337321796,291962732323023105016161381018474482305508768725846788929609031616708031115628198849315309206434820,2108619733444055736040073891616489864368968325111015578584936645033550915604687535029340383113180164,268897676423098020835753791723415774950540978816935120839323607496020639148230205615305797115337321796,580680790706400,581093107467297,580612073392352,580680790706400,48526606668269102587545057650434698277275838370,94198707059431611313507970450807273965348206498,185542907841756770742224858991028576161439950754,8337157961126915040399697926093429867676917339950111405565199488100261075607936967580425491974212708,36834751054881,36834751054881,731110419564175286665820176719609388776009803682,564600567268385,1461596415840937830925850615735519189187623921570,36834985935905,1070530010783380518061108374468429168074762601874704643645948715347802131957314092800724998615485540,2108619710240942818105729504726730330420949364844807885078727694022144476941968104298302564686966084,7507745940037755093449473433490120066569316925435963047549644266088334985627070674018151057723364703318869058744863574757487271702528508778255655289174157542076430767966104496607318282072176467364452846505397701664871612080921084188248301921498452874756362249438760,94198707059431611313585341998410515416177194914,30931396034738014376190465486022130231392233066662287727986142085845502645105290083969916831113652393928535040318878703072571130762908244190892245462824040894441730991793958,185542907841756770742302230538631817612268939170,185542907841756770742302230538631817612268939170,185542907841756770742302230538631817612268939170,83827770757906992197027132560565223727344151818176841190108093235568687796968320851787392748709577092,36834751054881,36834751054881,36834751054881,731110419564175286665897548267212630226838792098,564188250407969,564085171192865,564085171192865,564085171192865,142388102202401,36834985935905,1461551824907269542626679691847602394153183872418,580646329190496,580612001957984,580749512214752,136022191427531850685163010752682271685435170271065708493655892372809286424045559651947175912136584516,136022191427531850685163010752682271685435170271065708493655892372809286424045559651947175912136584516,25690556470693892142321573237587390457493065122,185542907839929074642041993834789134438127636386,7560670634477546039554829970952216529291147244499708391564956530749636980267856197212295711345661052441883610296435374791084934987324536281450616384569574533844712175087069066643469565471625823492928040373201925559843339817232355508944610847034492059674247998760,2108619710240942818105621310079871561278143002039008692250637211138592345828763223419839621856570692,14272531372903247213731962170041678100100025762,94198707057437761713859239642861664601851301282,580646329190496,580612001957984,580749512214752,136022191427531850685163010752682271685435170271065708493655892372809286424045559651947175912136584516,136022191427531850685163010752682271685435170271065708493655892372809286424045559651947175912136584516,25690556470693892142321573237587390457493065122,185542907839929074642041993834789134438127636386,1978658307756457001175676491339305053670083847336631991890751242200445304622619723136463140379294878323507745156405545394747867640609410686176502672026272454447458402431489831,2108619710240942818105621310079871561278143002039008692250637211138592345828763223419839621856570692,14272531372903247213731962170041678100100025762,94198707057437761713859239642861664601851301282,123421290727520,88236951144544,29555348843892884114554473451402638121131523654446667231592395477128364502197077268405704453502904162220488783707752929799721486676883488619329283366442905385010136057904065122085212699200065715817115431943362478996418824129215566104977506432962768404640084393161,3879633372745541415433854513852050427088000117636720104180501520882363705875575086950881571382111014117885115789965009470225529863325236900046457883608445097515589106114343,268897676423098020835753784209898587196409585209998967526066458530490122002452774864774889699538971972,268897676423098020835753791723415774950540978816935120839323607496020639148230205615305797115337321796,268897676423098020835754222784629449697508914397199707173454007144514416875423302826728710623033634116,268897676423098020835753784209898587196409585209998967526066458530490122002452774864774889699538971972,268897676423098020835753791723415774950540978816935120839323607496020639148230205615305797115337321796,268897676423098020835754222784629449697508914397199707173454007144514416875423302826728710623033634116,580577642219616,580612001957984,88236951144544,291962732323023090610657254772178293171664489403645248142160383110305540511948644479431920431738180,8563518833978308804298379707902786119182461347,269416721272826801985775785432765670043568572725798129600296712030446645944750525532875624888011926852,580612001957984,580612001957984,1461864025142214023833124976117491504732488864163,1464406309568469972113685397546951697302909617570,1464361708078072910867402326110406400579897656738,1461529513368741919844010188983178934685372791203,1461551825077410726087148923579325797035099555234,290829688185121,290829688185121,290829688185121,294849918909537079143611153333285870490155820079071965399734158208058396504680399731268051561222203973,2108619710240942818105842851499629993332460792546121325184346295138245333466923179694351232165555524,568487512773793,1461551814188374984617118092751338359201336919458,1461551825077410726087148923579325797017919686050,580612001957984,580612001957984,568487512773793,88237152471136,88237152471136,158605898811616,265751980780613625436517173604054780705892322982543114378925412571682808317443788163698077847886391397,368229994557999773226442495693887441112220059042,2855889187304084711713420837306850823379633570,368231298520029814262634629016377605737362769314,368231298520029814262634629016377605737362769314,565253276699104,565219046984032,283950497139040,368231301242288749630142336723374465191508460962,368231301242288749630142336723374465191508460962,368231301242288749630142336723374465191508460962,368231301242288749630142336723374465191508460962,368231301247605681895691603866660117379881125282,5798215880631800410887509447884956026183788963,182777604896386634544130681761837398258129873315,366090429719180606605203162546239534537992848802,290547566905696,290547566905696,36843609662753,45639702684961,37943121292769,45639702684961,125665047919343617216252820948522021537792395170,242005340505767904011487671634643433504737492155277540854817659156418760284083539250883594019534248943194269591323450128441857752838164609771224652997163691932660042562599,217009248701668776644989052375788530758570215330,34610801486660014261534719139200947406573667746,45639702684961,234839012131501401984529677125161640868286971066506092906173614941987112300637658334319072332966851951856592571976177619657059476285360865382242941748921385367480977640730283563607510772615291597911566352553207775176758638527158372739003740724802313256962123098760,283133106988321,283132972769569,290829554164001,22925253537925832852677935695346407836603647394,145274589710560,286431507653025,145274589710560,36833912161313,283132972769569,265751026428841163594421611852727993497435433042382902114557289600231982615179209489328552577548176485,45716702072969851720940281905737890841555380643,1461596415838943981325969770728713084899701591458,1461596415838943981325969770175310762688415042978,565219046984032,37694253304160,143350451931616,283950497139040,37934262682657,37934262682657,37934262682657,1461596426727979722796000601003298200504997809570,268865485614847297792796352618851042197989992187417771103196579790859561048805964678854012970336342373,45761303733508096427692585073970491280451447203,1461551824907269542626679691848757567449014502818,37694253304160,144449963559392,283950497139040,45390834698592,154345568209376,290547566905696,45390834698592,154345568209376,290547566905696,318318418601249,1070533963046947539657058221526342712726549979971262112255902338339607315857488093891029168167079012,14272531374897096891332229679021916181357659043,4184803061419635131295651447518274647129661373965263450336255496782421733566623013410378740736740452,480730579174438581968289717475574934246283507193188650921838329547458500783809725172236344242044307581129060692063852570225903715140935782121298180541471278171308631651145319229195394362812112943829387097248372370167317197779482519332162032111174243005235202123098760,8337161859249885253480418372252480585866386038977688922054852126185349722143133516704324194581630052,45639669130529,17729763672097,318318586373409,318318586373409,158471546998945,155307641014752,1877108318433376415123696540511095199556284909275800865975962824642774281865345166102571663492141783411060540956141567038009918954340443437680983201030086935470987394415240521841366667917993850899624577729302952924479793796509737288773023131031878376620289106838761,158405042116833,158405042116833,158471546998945,158405042116833,158471546998945,158471546998945,282033461141793,45716702072969851720940281905740001911933774243,730842809590311953894439635834997302461081357730,45761303733508096427692585221546555215384160675,45761303733508096427692585073972602350829840803,730753606439376647941404261230219405299173328290,290307048737120,290547566905696,283132972769569,290829554164001,145274588760288,286431507653025,145274588760288])).isSome=true:=by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tv_1_1:(checkTree 8 (baseTable 1 true) 107 startPos
    (282265669890898913633593402361782728149423676800671708359340025235707139517385487506751397758147345588613189937114649037908483244172527123275971871377617473288134429123038200231539901593792691253032548840418760257657664727890679482804871831859023150555540158335083649011824846387114579279190832773976938263633000782422196868092240495126301497240652233611853260367695997928964844823880941694052641043804121514037884056937061634078105454129967804995434647030071825708250723812533917848992826587122710199734546721546579944654463014929685867682974616291702451672818111836852759467687384921524820926970896173319048374659838751419742207690766051852411536409581195759950411770705586593473523944751443856111090765511694253410504930073477498562855271500342490708500342008156464231021409803289710377069852871843477659420026211628284303107326470327105004824575288414903064900741787475416083087698532331944961915124985650739858177956709625999914805092206117825039265545222325290778234038685055793767343705597379121856285289754440043888076521190110820502531513474431198897905555975798296531673371166843274513147510195193770200189388584126110963033413800789165458392683430616176263565784796001308680967668487210394761496652184958577939653875241085710364882621497043408129351733798438211750823894822889543982333598484329459009542120351608075591821120431271059945266928008268315114533961844839922729257435054626403274439255242784187607456375354354601595134209935356670069518622983200917953409348050784808152611798972906847770653908340179109224630254899564059927363901881485302834955361298210782038185262459692118533545822099018794702690990290548660902034664531281352608916869970940102295612402562590690270299497671597507861361145882425247810865867701006799603407220106157276291798798637885488392752853486983756681905993073192666052553375087892043100692046286698604482607879991193458070587289768271291208589567199063249344256417106746418100622596452944374650779065148070098757065070865861573932577499697566841624922662778533585195734079662363602709697312058363502942798493214295440309269189448117501490853633625131776850141477042632611167580393842515042429205821945711597162604285379293575423771709131200809971142287457947821735499644971301992670993586375388489126990641435418889562364954071007245537299523973270273065610456540621039552232140195946328201623773393739840093713471168658674882750990320336543620441976733308057338996987795389909182736616907580747092744263827763767215386819974607453026125640974871714682276269771699859158161756286924940595989341524436906457321350333455172746242906642112394105706441636657610989706376502574885467441525469335177880302420478146118165723441881541693865902502306903783620429009984944653978372903357488729843019184567493869652937801496942393030643933521503636944769192642495881832672220852470660114464660174066003197989539547573572122648560263106049990194791620739670062995117074817642491115975966117324541032200763055038809527180793936681897809166485394136790503817127059941934569786779593837845213181443702485400260620703727275496004696847173743805719387490135116888489703317264095394280914420560020411474970577426765896181855397590411756022302570016794017315549317687196246846694382490182534330159010169935399082215617577219934571070364973332322614402321830602576735502930100984175682950529157077735343172828438603827348117437931883988016410211218525047284773356928696638874170474026405600146577565776552631263037732614997367118145798739376142594634256964405543348710992528855516753818186194784134813423507785432461227627066276120667200706394897068449197197762738089470127430805379670680807429252121041528191590522927671470207635077979431057678021154688434419253349104501871457426023129757009269730608179013619799566650307448700716259129941014478687597435086318171249642857836592230260084211212162495866467280481000101078299061946185118498463070642365868817466958079556299793462626284004733894216372235956698012764228198682658452818941994608803089041730481969146545561838899769826750382918272669346359392252859303579280371382549856961741255424865230360477445930670031438568430398232619927831740848358013798775688894018743276294296616211328164745015296044656580631740179174025918056147515753774755168352328429614916537716348919918612513148452839146628373198790491876426782774984782743300330747330452647961633406439349700682487116496005504399483651124809898649020314949593179779672520195087754815036251329586394682769148923221681210104080837582731919047221175780763581354233904874332734013877743223686351508270199425888607569917284233873334215178458756710499249589612548703858713320889670829742758676803080974483590531965030144995151583071388105856666999045537447042238847186679147487811864676784474103936780841293276197141110250054955760444634103070000484471241837778551921342167141747053157198071376744487177953470514180624870261212921031217359559639168964776521420713962109666465904257597295393091537083324896656432454967367048574999771584203807441805012693773255032377279290830903784432368140111078681365712674423678754856374995478960708321954883125156247873522287448691184604853861679104840519498755546174290574433555356851397028008995617459388473343984117174944062352191345869331921831059977790554958293152663594122618735631973015124999717288366977804604892147627397470918227559412675476314452516889339726176872073922002659974908379178060748769424105308726342598421388573667852346236657782091295004879354264331337248833033904663375227334084793303154104429117560544131392601474192753511571376903724407547940546497328192532790361205430699584931592586623312832871477777558284187987235838807438020461526480017571934872122494149007404264766741042042901026720390317465559765182949495417694012990694275928940476445870371349708369957766720168357686951629868120841635940938884411110455359416833137719745023598328860815681087349485733694908476634913006523526160185507865512343950255487878538902703222134419748733591147694290795864830517433705140060181774677924049667703585924558212851735257548211589544025044835882170424855005926734452029688477930470180677887221254569026996133282419198908774728061058955060688709874365444212362983612888259425533258477131137999043276433069699281489050375509826599318177355887319410764416882369120262987319850760205820203110384217287293748361437714095573306171760994591859349576990190604091480750185611283398504225542288044328846145426082578371526936770349106723108874595341384616976242892255097097083379172369153140552779636708327430831694165006103301293019235742082920246704114858764475750573601045728632401629285269712524139866619230448458830452328066526827134559409970027819481285878552995520509666240142348482094358644185971692558988171008630164630573403004754658457388572941524613680057336383359178969510641277484955321497727003004840739830789932735039157683785721254962966613473306983075877530155873459771119657859952162425674564606642248101176270679265771446808260062511902969335591559733008058161820499351133177088173261007516856155511477615694421780235469018320222046534372617191936065182029650943157612498709986442725770909741173497798163326747398316934003665643186574002136396630231881493081921650636171224792895222235943008616387593286567805968497321048729847044745266016225773753203724017550657095245304727179014114143141636442947393040559294585241529982176277945210199947125147683224002139634342521769815829933800156160715552844639218713455845278437594156954338390222716116722435730579662837836618713944338315704310709281021860915402715133806972117179293084164668340613488623121209406428558346813609448955188577847982503838144176346801905788371369386998037969585027622611006612876850467316827842832535617310775707707324152524464548761768593995278193769330155072960843225509227964305028756710799872131299313522619446289210115530169712846347153321334740747275308504934572626782062241647639077575003828742203037868172747243333222270883272837325995812668411367784890651246392674650416199620450243779849847055272245316658948776804589410271290625307208915182820898061836472835158406231814817023404134703653697251082603749689177960812725203099475136895162997886359600317137999418753566798956508078432714628563086020131465540913693222636924175393013357657709306165032282782331442202622075858648713954159926128653990712561286584870564178441975918044932137779260209610529566098520391497816442962161641278899525504456656443589353166989476016870728435541942243473780508809009930489335646271007639746565995286122801889236711395954834275305775108632711426793113025390839690459962119447062208413069286313389472208375751041257547408182767164883562168618390621979828993723393276045695923368297975716408702509747929618209965929960588250346261462055883715381020447011213377982393426563994122005225214459671484370300166843507188845642250209782652238814579642431542296773681970767896470950558730787051691353645463481380601448283896633337730571053955026630513844035480335594718524515055342202981332941764985561703740463301065214176351209098583100654478557117461324228499015444516141150171295864261420201896331102996118032057072490033446913634110263053996545871255524757473638683611734841519297829205014777178492401842650725952076387182013613163398740052997859776998819701069154257597665037952351416542923321399187474049053983020167765275406717110868567965450891671039993884933923406409716798625099446925416013220018191433154283969852010989899189117362005743354165786782908225297986823912850060867288342792065405637443734406027023565198463659981139908367329695833047744558380442274359338225752773332333630875494307938969344996688824520685834709590912924532404224817198786496911335321946457565535339175275771462816063815765211379187353010797737955866036996149198703633338306918154517113280374901077819710347750996731057710917678434846510353065859992294477082756914341658218269716047186031587902083666272824316047325895431478161051500923017392247518670775968984303644230530237973961912842035244419782850190765395433516351550520100446894587504813572032050877562044764199100759657338023486162842640979122619318365124354900589645654960641981746537855879818145863123019484829563419056031258458670311942964615915044379091954871689327824455595761623643013785843416525762163523739568825543519698246067009542933113888591348400200241733134272432472285224626764993486936885029303266792926409401737720474022923626952135072923225823734386561676007020099473540040950999796986868218947934932526403526718289737068225924079319177287562382974096977801422586824816642953113360859583380719338281248925056544717872185428635286543131459226342533877918893604849385788670302099091584598579879819213948492669463585645287273081573080341874787577058930293474485910703188624479980753868233658935181403044147289479189356163212070506995270419993391011393816316107761821136525226516907601834093855851506941488554687176625763993236650507706256504243176920082051177596127025888325001405483944317509266355782360559415261055538876327547185006036899563806109019757719953747619582024707665995342786594949190592132047954894957449688578473388348576471122924597560780825042880946490694960566854761894257413492299181750358095739847513999511531199271332192796476941176008841837507643283757014664058467594985922374629504216040225921418363474509770834350061649443076486270952794304800978981890155684948998008027037652137207966625258742744107140969287800013568818987549165059069937771168450740282265277643673294318007493709883983485512426495876675489242645821796742919190533053482368637374770403084594250908336477860336615052634512637460410895025088583160084423000412002555869139140589390337013821113896503596869292036277645831404078481620416983306073669971642711102549080913134483512804314084533064367552982442320152573837579997533890228000716568148219705536571173035618584486533757795359234438440804748216193519060436039573167798530879788644899097510235108203272166526787174277814753062783354693194189763370660925233668648970845646617045918208806337235539898609686516359604962173371829625145983163252791756431017684336536507401196417264559140681505053009216813169513389488814715033496150647082596207034298594529504715545417785277304458675584678677545351715509650192885801829890560996347884166644309732765540780583687311919707856375212539959300999878864651587579026363354359524121851750589371254397959489690672972182417832031144534193649491162771550302163883517081073523521151436010797706829674905321918323714576853732220885558601716838379409052447927916461345860012631884327892752622372932785240891984631464058094978210483747462351484146639985424320856435129078999212504458978382584190974437840704665209575927798439402366196412712883241328686626326264015135810398993158120071363009059197406358900996030119022384230820836652652104003846236378304572098822926452574483899468460922323875361454514583520591583905386499630376466795190659205596243950057715711188208601848683730548257890193391177464921944414172593089515149016904343244854646727831691655085917054966207579184859092300340892139794985768329164690151281106141480536333169338634152148595648993817906219538445670375828784444707295854969578241198736545432659667728195142933987170343972815791749970808669038467414998606584980020794402170114792020537193327589648674545786586435184292601820723293957859153785332141688389307711201674145076223899232056605566189746543978220193654174454981394241166112336783369414206784335907669745761427497921000988288284883176069724261767543937515726138959166865999337523034038776027115446566019575970107091580534771412740248763180428720523887952843200889168320271787733603767818193041803902794973467151741653642012496721951714037681565034512264346528960467840564881737235843788428858625921200182896911478028631510308098478776346246124873422357261217052274927988689538349993147708102974393738556648646700761836450036161842372967460982806107181289079586098360390872239911557403924200583818100026718027813642020584901077057434326405750704537693825030774265346938825247400675788980504970481905784833526588411747871512508795565279914296453077347250126426480999155132896531250082839550533356171347305694467454660097980643701419526071173636518282030372919990009020508234388250009071131959514360878288686315209733305796170480730003345504385897987107068923134644723506900521635468697480367497565749366903761172259287519289262116693832114095377588142576026833498520243913316082330430125513842388767469518906215389395495650678534078446181282106492434113955905982102679978628895114856267057297166797707725676666204748673470100838939271470245233014937545237897846251201976100174320419154029575185051042861573097395844130600432134329366950948534536419069836845357223130259142684575205454376324900813114688671502615437654830533579222736696044803604156191758995555644182397056630653212374523581484619768876182159901878912222746114283099597772844197957581673606942985257430986555703613912261791527386771960559789121994294729249356884933819814025286385062402935497645145169952939202967656598367401388747224915602534416893920448213996867471394240315673237476039483221999318214329521343660479462514518252208148103479851580755692799731801070138198812791437050658181599082752681533492052523762393305627736025403663658269081067835975696185545908016295200717292051814294223405671266256347721145057983048552063791315328335618747872523115655694675212726467631359907885679769184269885665391984681522014360925331122872554345028930866399673708857807084842386591564107792324487230312060996255924037961362931453812633838633152448019750669413706115918990390230712616654581010822498737144355416073377062206087276771465382389624108397955740402911483775637519874569917073715663205854333390568205771692723830041121104079271249803259997696892492527319035510698383188445811045838950504903297566007370355469659533821550601090333734436445181699824423846468288195727625808029658366391052189833477514917969819193819989224078845671370958229359060957612225485123379715412921579812058386197564565446400062336941733633325420314234127614499497243351397888681903454850518441241863690104761089713852778872401438161629379947767741034238909845247448088776058857578434800909854936303963673851432981153154569489392633050431707110839580848601929859847269890762556456565735866681095548452434300341950988657277316111890203219232112176563971549819129033199445403192688762442185195360987422857687545177859024210481981345793617577546654021546225527515137814191537261273929017142284432723865307562989786198577644742103865245272846936248593525549350693199595368400973047257956162964698066053075598164200210980312080179011073657031975834339318944436911162512515625768869800521149790351306931566125129367506002235917621851992834979933215943078967601029743306886253440978398960031620604856262227712298797940716541717284365734156570022467548319296725548458787880130469424361277333487841224782383276056283031137402963308700546326761644801620410900667334926671251750766732523556445385945856507790799630545365725205304122970238559582225988867137081362125428697780554747961914480023776011151927680697905864503516887226080079060234043344510399750029157642545188476469003544382876872561483824081050952498839118632453018922915665636376601861669345676569657785342991114682660272096217416239838676059913062858758621210231372075437666464600502238877415756474313204120382139258847640968865413498922465922589278956175534001372297750036417669371245715388201162408045458433198991591705018520216445479504643130029332946924060002235165295482254853960784285043409105131292348846229138757168336406940844431292272098842513836875216358160864785441092940177267265233155461862747234246245830185766337029165350949744586703877728264286439030328165519588231057873012753797040234003199583606888826021133443514374013831013916402217155865017798026507064802220092125331402873376129788249862502313858731966723205722909242735630706933110066237772052690914177531900028197652296911840429371461375259245044830072207877491187652982572892737378702761183113076800926439115653747949944664891735795529194734180990428593476001574743541471229871098695080967451666495575611903464489853967965702633776718887637980526700749466519675727153745559256384046615779974722391004457590280909617305227344495486076833018900956416161056935966570619775499215082451469174740395182335491984809313051637499479695289971719995321180426559593802829208028974991358912985242027834511387416056265950136324057552866290348221158422513680576926046500599095902902675955705701069612537650079837776600817972944986807575040926918996865951440700163103996001208890037050309960449916997046349955277692847585430171754655142627127975242152934196018842438559853520104457524159385748876172916203269509725535353641976802366644559932669473770611272588126721080023872201461227165662557426850549461277070763261671368941338395329015613455349426695720686682016593939358041065347345682553127240968942676645773526472724610948011324989455349315790003422532905797032734255922622031339193696420075931802016663370543583961043032496835501837223053991260865305478566301557441691002249807249495979613740240438247196410963193347517619323684057777632464707308770922425112632528699884903316791971622840043842640263692772526983939218729491753078846742603754733903035583506492371149760911316129263517905419610916424919543921148447605683019755233434045954842637117954918417989650833318714756673362311096869480119138782605646961850646322039491505146565726944712371056195195743801769047348874490384863389722946775268724767614933597049372904884191962038473145762338491446419825510712875512188195206475816704737681676614890352714659016434256511182483667263950946209464586441719050566948546091506306574754675169168784912482104491482193636087942469554155919723136475428043474905020296344989022648717157470963213081340885044177880352695435509272220355544473294819234866720786236568644905009890775321292340870071169520343594413451298609733877161415793292421365022683507926924403133858481942704644053057101482379150568324158614492427098031576403267429909282182729908898485635786521468012501950754662005974779761465456962332222185321884010401528171342253791581423475883172998579633671462232056573721109380207995212323169442706957633226295192284699918530076742895465683084134025377901570939308087018816749601183034967016899278288010224763898379777185281037977790143236335505032563406145525171202130721713162242516142127506262140441948972686439441795909646866329362817689603950177166318431804974142840959059258141782015933543592436771138256923968143544695525723620364233269956047786545661975016820344806446574652930458028186492597847274465406607780011566629959138159856854689824595603466033215432437223036770286683056749905687928920280088922649591351666153738221832249511014664105868663327441145423122862069197522152316991814033531561085045141066740001552801719887436856334557359160216816923591127077467428369286769861633866306186735518354359641854197900573936813269703382427677939193955115069070430890226345010898793216223104090621549776258525271925584247855080765612818528888386086213462245708213818416160805320546790087528090504329318919506441114286355914634604947386019536386505458996720209626742606291998561743763565494163154012888388914156636270642557620658226411742704423816579283259616070876855352067968840357827180598425506523132678702432993214352500632252553635373687412129843156170362941188917694611276976424778340946478569062206208468839970439870060852949614182174380799001409101295501298248270198039489504007269596344314032243708892615120098084479688552343200364590499987373307799379704122976004264062297522915320256932488171273452465884539906609373210033407056429248661146477498283385686643317437942340318212432164330803281885734596097280785496524227107865912280911707813524971345991782991482677585138950482734567713992373203712640535528733620039134474767185355834902846451505034075421158708181337232980956275703775352511516555980282635823671170665420675423169131436156365094297184718228671217720051583363185858594929084271598773564652535941938329639643065125881992749816009205526663053074472414765132189570289080049683888689772974281186172009316110938844575292703834293642487000054473863521541991589694779958678558294820635057675228277622057063960542086485464210558983849444897216672353467389758659534288789429719970523677700598439736181995053444456825456845611551146033127289519534998875812739863655311115873092681413776682564093398748949279146292969614493186001131830811938213970902679670563218773104577003179954658163333945293791755959315380811143845021003109673579973568334483499748866479058143618411038284824059113314325394559587592862267555161086169010808739064881066984705823419800256837946107605223980178279777409682580723915617451204083499650926457157682192622470128782455174937305784882049050404826652385846913998351181590990606294385996878493966921583659064688494695482154589068726846541370829599996421150850245396940793570817686592246169268880386035899011609957152793120054322957955631141034471801375545127928572520533514646778662586355117564942904879870303250416469048766484530661131518293434172327501818143118105828816311406780582022913995122899460460458730730483681820759633871875391089433134160124351034332405084227188465330141728568979792346268446850719687556326855694654521017459812403904898009153180443644377829891068195448949282478760395836348189337823761536926497274103093921005574838087114288567205801893409817995593573102575148469323414536993225542999380621593178958847443475357752102775370505775039843995106528448152248687993855160890961017721688101554852377261132405307864190673903939765993519521926529105948164631169778419501324446059558510979393972515275550052322464962046378709053840220022892414932290122701127449375933296465013359104495228466536590729440274108416921100320512152522849733527700170536436790435333833491607326790774896611585233406020188866867307922141487192440296292805649767326258484874727301715107745275118727304405842145009109357850870292266834730287600130461404468230361694508683857904874891351875877058860884058008958045378244746833787983691125736117345929683459299784768193690306018781575499985530272271426829943064636072137954279416540639073009381899238550716851830822835359103429999240357779409578249666066457466412538462512466332657463828207016041748001729633498640152012236796662417827216798011791353600052782207139198710413844089441260416241811642180310648767661906912629732119195640305897589384765010500293004900314781133038324885521772374064238371452210276705151598268674601743778777546768759330461791328269292312757464963369680099907845062721725452119200605801647994575360090630017968342882520141481370528622656416049797103696456549561413220818949283458632642991387170147917164759838182191803743082456809829476330797692542514529247131163723310507972995168468958473471117676292852755819508757902602077561951521813333958663987233465078212235919891898114538985644620544608467496513310852623452422885512368440321861730935026303843196359686970329791465852909352287309008797982946378342708140386378541922175203608183762516426988293199772626015991929374510011511018113954095626294539295879947517702234214220561091742718005044296458332906900272569607393598906707895278787975364542314713598638697912581893257109854400453820880454029075325868785682909988805297161138943949624050926130696713792766374381684745075254756161441086301580632978834292002587851077988787397395485432676891813494202491558134607060845398906314632818286170898575096562258384593141587890517891671185767186048862685245447968684774788152466952371331637148215597319590795150274621797936777659348258254975214513160002001594040219162151131324796249448166013270322683087607310932933092078891796657893730031048493418549289652699061156949062469480375790786699685637692884361362070476601962028751825096908871653102752207454287523858216072954302375348609923767248900388056656754371949327793302453287580492700096916017033980647300976062700283326801109800862465575119104368631673674715699153215041457920411282470431257006236709543263003736846835912329637924369182684375639038249608623604959772471810572092559801040457128443813196306907546137028392628601560584907852822848857094628335397710292093614098005378724803700035743409822474533896453808969964410533588828880105859596309296740661001173157029405459419222413617656920165264737828947931496997005650354001229243471868013597765536712594384203733157363053540999284644704374176793927997317590049539220421785404485114775312342074786238583814646578842837126635190973814960098472108976127242038658408013666518165203251187337065919765396365772333289818717465249278436212357715968058691625969757518693088358768861569763910064974652783714786722083760762952344718057677906513536269336420936625462463021512807065600351402438733590356539836498742601047195615098837306154262176983828196331080898083421467472055765368637564531464540326602326830834622596918510636003443542271363690339085594592249098695884486716783193678681372120068254403602743430032026739771200727969111576403865691047091555625431167040324660344410598129324119400234014596901553060802037404382485128225349694063203505778654191229481671107662363002867354937982766698293180456598152818125250399054554313808193321852082351909144096209142303354854527950791824453304404569060221882410692384311789226739522098957907135585963141014568819455140335584703287460577929154610912864096243596949590657568737913037773195407053799725946579024597865652498118494319591353160792907721681660405069096774216698137720641192968087985827596516793410041758611761846077020033865356702603790718409496539860145979842209661287036587622412906716775579485167024388862792721970814683337558173993670898591584310820969498192167668520612605518299474173157032305703298054001654171432183301462653931707260863498103728837100214986621242630116168939268828663130310621734362704901171010793401059693382288553368136467555896430060189025291994248445667235256948125781436297585747673170929565232470383159744128851760110896607012428842468376118546351443241617403886819151097906717784153429105938073869426992728333514581099961181015498320381183060584471304609166711750605434262519558225253341824826635229320096236135850762156336508844689764213593074978320246457286166178572082014641938510140243823189488987105778725531767127201636049723766830351415720078674247657614624852340260952198961384721754467207759348241501767861881635235425175582944630760132378441448202655518468470941689151270082686012376607760734258868382298036724233559167498293478011632078687528133860675203337894843451001193778513168330893073158875349467576279953551989462010900239758860020163829152167142547723949891282893156795540422926622257566271806697181261678808847945748505489046545994772820093422366957807676892393107095931115848023237577385963311188610212755556106660186101537846235175308800405734464551467692565006502576021169040226147797138388172899050296896728056023469518849804406619524905111074809889581710621251396154075260757536395185226248327935830669714175246469955906054133660295176561830376905807412459514941052959672781033793515996652497652918660352099073864719196433542251458481605987576800595921668608025032473865782292722038574669851317359844748353366117270496121814505493293312277000001537912049185302128807937245667380957434747813725939211153298956455695769303521196999302018118261740817483742974512108029012590271706415307475762579357793874651312116044416273928201430171095902076465509718174858702944399857967954519612941531165843947183786321089032352420804837747775030935795185608743585567363670533671460086215924767677200248799783576196176727667197073671311263155701794432134386133199656101854389556641982650478430273081446785781505245015439574628594563731185602952212652815612674541401325455529226985425244372316579218272381276123874327748103582532485201514991354296328390606095351049355201086018887450694073927896066947801106454039802124290829331087334982245160161222066019815022694898945270925219633721810557237995820193495985561093973364284298457031746511824462646316451532257946838942938296857848673678428330456972917331869111498048233122740976912332721842539782894083849683122409469717839406257029246041656195192057956552926845155252811419248236312758471356614365883409620779436348509705546568470853879045542540246458961843060637247188084023782351591937197539080959928719799518796375310962530089427203162564063605069956271858705866954712024360252566202257747584232614026108267535634012479459207959821062470373341117422072679096020365639067743477309345989770464539211215078293707772438896617896734419608847847257255859490483481250182980350583926389533317257512690369442388559900636344420463020749682123962332949721091692247007295290831566596119522067321608741693694576054823096567859840454541203179429962811396084696357297994188284238899183485797396496914980269953799577640809663554685219659328526256156755508490057491691292958687063800752960974807021402026402725576372217306768978306174670026918770094703192845687724106895211341000535675523390486881532182426801176748977294522336068629845126772110548762550637530752821779116565405770201199091969408683591221546683794019079850978545059157490358398951673795263621857565049929276990687673938462203162204697798011992989834704459179334246703019372894297323975037245646997691221360211863275109245733807758896551377340482434528849828377020098745969530766123184681160656976551791887507259984802427218814812308422548017101603944492071667395370092385047050066557001873905277373961024996458613212026555797549928255807772201072742830376113014424311132097683393852153403573454458397207135887284994628494257167866630602834767911876243001493987022645582585308298297224725681094189605012232149866013345727490561071020116270769611429983828679783497421796632454257160474300280929607421329788542542467263971251476887119386865455427831635530708348183697766077946776088731319586559033597122300381875552597074072633365621870134824054860888268877238179787063163119277991242778563251019409627287758029483202018417779474023768576144030453534547445610070621632123815131316295080386789472151824187222720175087705480072302134047652058412317739124988257569281936760651276869568745725378373785082002872886404844801894649842761649341977479354383596404164341125185341938192828182276378245706643794052620994820479728806602345070262804572495334400729505367378656181463645731248349324085648639146552827519313574421672661448724985566844038025876627402416231210606484200369083678425204162413984757560015093922679637813395366626309083111389158438605095664852519248257888337062428662965083858877279532864322343348645313278389619289627754637808566241093444932168726478627114972315501256559419680680884783498603454365357429878762498318035913875699028517610958466950965707652045732504491835410507988248670719958730735738838950919457218560244569675082190039271681665295005022499472518064400212701508671318745472770562131261562335661686293993303151602374806471847895484427235950028944018064008581993983352811025364440961775761466246213253164204283765912168627695249449383307676898290911872684467598181542953878461097911852239040162665519036643269370184109069721975516072746553683962830592861358827962480294250070820898931584021148659025132388832363680266240156879701180139613271368602596634780820920362298830252231360779547347199018203304143453402330920868039983792803272294770290180064966431182422976074305892711060960410151240964516903628023208776371148168198577400344727515450097620661326691289167950166213092235524621148314831994753614563932144311447967383431031510617800627289214187060858297246627060929759345989591434685669655938348453991700396313796201559084001574133086762259388443409705138544369210816468731083571588017347222345173295980019283982422529306182010203674896016696827996661876959329303332710059355804787392761076224382403924655735289035948118012312052285929180373723248629164658967970887052487329943681505887841815455767825950423639213860846710710936384719926048223889664928282686980856124928973761576177704171675185086662314296081042501426734987352547074491457697146083470350019659167588948515712126064761606708086642528648483996936090233206863843946955444980807158521197612781810730360555654645834441312476121813470850970710302657160470863971648537093306353923225844181597937290442703120409037019336304320673523120414886129266245077186696371609833161292885118994240603680005349471299035953975165194510539972046784911735919777849345719354715550900251272399390165870703026123469130117661901968438608702443996974351855076972078567126154358020758167330157280266988181240123002560382911565649176878392495740882971600165427417364138480930525050082441234956341661507173836954254617128282901660493512038304973385055395262612615197728495889239266140574536030768310671653585039571683661375952002329865177480547874710525808467161701842026466292783829015999342249877484294823549578443084053626847056514253496324753694186383263309223801093823681450487510356209472958996215908499353967850361756152141291006843340991230687756445673452729059690885725842400588809580295183570095657337980069764200704588400247638547558210751957127461865802820680330525910450246840925569362630940703002266837830066126977126370395367057612985965710771785322702514433976327017216502046962101398096021806673971130675909657562268339865437806151994468214887882729873013201724128056310570967324392943998628481341465980198263935296289011197978522620882840657604131890337726745596636552112807876640574355497418070272903283046248150260233854730790485759020840151791059254749415974708151243581297326082797136514206601519780152817676213234823432351122368661591158390536504545747356951632109496744368027277093154875722241958197663192036982006772033497099013621867116421690820733964328783425934936889703668897852531206895228163933098043136778124569840589726852551419772886857762054885391116173295486640669093164984069113453002144400308875213645006813485954913792100285916064050919198307073245808876747480463941004083483065113514850102431893914241494247522252776215644851634506642879726944304240223869763702600241741944484583564366738781510789843391709419418374281802931020501282564763726401789670247351670644505361724813094653392824213656882227183519559960194419773591457586431097929420628639836355799304191084687052152480458425383719237239352055675100681532511737364612885002560271228552308253664102226270122996265095009220722092227944495350842003408560479549598871699454256211186971230744672927189141994717217817589869544413587027970181087135394149908427180381996123104101695447013589139062749585680313665618849749352275011926281965411827635498253835555647822612674511316562249563964834862617787757001385535458295844635281555900705803284082500610191199994236509088812424250481866160015907723383889437777306938417742336168174464676590210938621235653661060718959224360233760669639119963423460703948906723751483388392804385055619074074415188655432255777753969735504830037416733156297284027545222118973461510181027567838682175714906363697215384800771815651253121216005324646396847178749594947302301009205359593894370376805527263214895259788272636965349136119810456803311981233830147665617627145120675754826386689995114513815222579740634618233680344797746915512542715429523633538847720977600555100338923670607071883661412186833492873983810643444023682219867427831217840916867221012481241426875980131699968560617243682469993058679110598428754190974469485268894293728389309559930217119152322278986383894445128893225923598116862003117443411273627266124753980330738734895422010351598398774868735127324886135133987991653608146706181508119541332879868115179062978048310676332010483587610398392681003958802354680371785298068045787753591707712755301637724418698373864702932402055445533553092511686396846462391456614182725793986740097817795143188759273200624913258404686968726874876400210730937142254550628076485676658730969520326324404672956223714687856234318670651855725862272753787699487319480921629710291317570932954056658313816960472465639612512270673168153219349937916133342672111614778979368601235216050627945627484758282607759447749583042780612994611720423891205097917455812559938665293486979655926653866889680746950473186718494388747978120935482367453678666738561427975659841310424015259155010455903878135124017386584632344879745661615922735692643687783988348104363811935018583057309703857547673852284191927390881648822062927368556086051501971607973954430716435648411854574702617552829488068840000307783106737196979668561876476842848238484146647710755336138334099095844113863403981117237874613496132328598652562780308550446483274500688108570880118669465786867105998508712429424894396907166165123345353479088064380515733821384398722567414696984691283894074330418747609496758535042591569527277857425986236939880792996663868844535263012142073302221458213893020791165207234899105786478174238415398639668990248101023213760254176275124258523643958805208091064564814121126389167695767215837443555911036099772827707693966093314972919153024746015270074003277763247735390931941659669884111911078941168511546769579140544666257127007698881999493733323656122611467794886899495375935707937020354096581242160346776782725823294015115442415975937677649755377889920187993707927799683150929636426128649908180975737027957562253466526837796119780294574888163159496920562820891410088381143482444909028629421661121151068439112237821219238103449784694275878796973329130144578600689433356475598771549327395011610338619171804712377345505674108781087197037164286202642439850742443094972909078661292971339479167577716749076317632356766526482302786985654635809128871686902618102269412682393004181205696099361010703726124796615405679176642103028102792939968731389334544743173938779985424229813455045494184735765287950067846613809776368953684020966401162319192096453235212535021705475469148901284462500770692728108132513000348427513497707593436591978555556175386831070351010041000931374446249071265733331795504188713878456417763131065602489179393261318476806940578318912592724478677356459102554459702509062231003503953348686064377506308860702376215792127788474097963574808648612811625750823681460891622064148156968840448226821268128578862243875393780117413241401549788381770595221320836650473424743183992263563159242391461120293747586412533380512300067592582693970802554686837770808575040096513756874095051165522535744955317036522443268269545446018187360744202026421502243289582650464956137027916106821002720255443221090783344572345178763346604239885678459736192919398472069953169638352438959777309026057367060698963780161468682547265009413447226498421953943363373820327765320611964014249944827433685527372549109234221198048070865982664159386210211492495109335420463426638695230046042939237291851693643799205512872850140120117440013458053740034986179281219761679042952244244308179122983373140098400038507376801115218550876356025956019382850835961450554071894620185131929544697640953351327688278763363914868315304846086998961232215594925832377483492026427126955114736135946740004177975977190131871694892982051244054323587215823051689873256245927345839576357929012719814751156195707877781076059712373779925392571751301301102111381136045723216070862792599611026427674704540022776861372469607860025374996940219276223456543271183357310685288255706186332206618668240208898360383080706388969857922210322279185773116270906439997333654936357173853688051261051007645489246989744192917752222599659319220867788590384603761845081728019282458531819933178691984047214139195733073234274876971328023029640956553811368816267565535273927892047833450046743490569167016417859620254975543285778647186429042517806501253900656562574444959378261457401793492472196112776911947416055875424662133557112564218543040459142864433368017905988526521961363940826702813422216075634844264523995119548532560279842993632740807282534561867470879246133732876706342440731860004385417545766929711618416057013288479128555393961973921738314614623713642939988904818819746243421888599856746249773212451983179634586081309228482148467756859413615891025085342706555053966244618183020223125319175933259856744483036470686259497314677147806333759043777815120702307242383242772547085008013541149034437953449553565110674606285376476401706948413757266132210408820165454963880029139588747975869243850463019587040906770597101900411623267951521072245135076600547804706850499075429434526666032224287858911091058621555547626810861655810337411412214848977160844693109167272720322648080071352267339247950416720996062237920445760486084418464409764096672131488539273777020735778122668529720264730669593305752016737853678305597464176413693917932914009447847101375166382403740778642038363947505575424208337971112970913435817638620719690906358063239170432816199964281579883779901148267747003509436915992977814015914688534155931026326977852291550728634481809584326626576402749738995112726361231580754545883990399859541585373079066522265278896601923070010522740983110763194869565791105654135838687864350589158308062654190842707865560218424095217637087966050122556352171644621391568789154309793938593378125469522286594805529591755426396098345550195271286412891071361108985642386426571658502418656945530154253362817762364447846287533826827422895701905229052410643326998011814851690474390802228279428391111693584728597705907023497440626896881339650110811945779667061342244795165636541513328147787750756293926628164796574449748291894208449713363690168952713059775857338919055446416020085356812761501856306784368304171867797930280512523025142680869779356830235365727530372046195195407312119527277445645563527896822859110450208043971140569008461862373086376773185143387686882858607592741322782016621416781653484586126656407759481922514667494903032012577800487165633028554577354752365868333040925318921934955244324924149153748836677945572069304666241126582018826294137590273129655628245579874323132236128630138836595738665170957508030577866117992100017167429433425203469635958294238404676089009221949803029579817930034669150574836189212289455664449404145951690287972276561625025158223109678384759246327153163222680807332184778107615486999682089968761632075677738779967576818409770020752276359444095988188361433555954007476966136623068577270156399688088861862398779852171458811142931001620439577518373562279573756022351448730006245792479152317426411479564180934062717044043294232008747972574485627752656193482623933089012954491084599857040460709399813831168452229059609130498469963235498323035304464542425021112810472020277546725414489745109730742740599421974559244398256370473267732987972232646398141552760537199498175726556275017042268620011426055578448074266159665892374326651512534519794839403310204143008386528611005991317909394681680540207926595538246186854373656243464227702451946139413485767952245431385639198802574971838348083277323525116358567426429274942838239819860297517799558596181138125713920525671139638152677948941361318364139193324459822754358713180749469830731444652186700384980612694766903685820481391549443199200823440468512211325772893129069049163090992423103839958858676978906487240775238124299568451972419146503109688898296091219243003400674646685437783298607048355126544337920487826044184492171824052522699155351896897172884138279504967237724403074831330678094614770662301159678827602219935955764707412913745251855474420173104597286808744841910080146713263135750468152250668769150903494763762301812921758022341349054436471648823782336869661550153686660418400837859190149726526559877467378401433573270287264205517456082262693238131072259008747953033163241550134128341547011633598966450056606549549761146287913330123736516526865651745164717682023015412487681401832428387253188222257398007423662967098923684304433309261063309220430670694859972745909230211398525395453244773117165802178773884622534950920772631048921821470561090799220384511182564241636366530201927322353900132643765596286432041482613221679202415120608824468324515889240753477244775402133429236380851125894136142607971456560794203108742977490843527257967271103488083602858173319248544699286614931516105589984389633070825994259581626334984267606928055869206586413909720627772018153943565154794151601797881887184052969473936121368551473343024234127556806468434918800366935334693338928984129099121989418754057493011617298259557673004374902088498522941502595968965956505235835695705050323574990168978494399140331553179142455285404751223612529930354176113427500121961622586910531738025457627533270480212725551740963809557316613425861873282825159442430429835995515264044446808119707205355217952462284482313847976455872416172338216575674334204583000202820687715871279607302523325319949970325514570212527756755428428068796866265033073092161538067857836188668708806290332328156464611004790310960029208710293597879719064759974492212083962437696010955641360402732815315963191818088016539357920244936046660780031777672220225602719690312349071687260346752350187428592728349150185674025681700887797611273048095921628525218004284270974252581455557705979865381694026407032500813476346064980814961655209411085271587215936105525823886453084521831416274967838943621938906865903277036087433996521157549325165758487676560750469151053344521647146665352366312120112482119170652944508276670519361659206419205344600869362542198925756353059229748867094937816423084656841026789890099455706593140347008074187447487644939508455528919684575726754725730123623235664513441706610621519670526069902931604271005404815396069163169535253678840252340688640965745864387796990084715402461528260193021428205560124382824848129219935233908703279987519195254825105455448523313517530664901534514487355680442022528111581154543465107830760976708167215595407076702181624711774317538232069388867060951435401795194173214402300822782600987871529266459968494974317219196658839504614682489599909707639144263826234924192189727314756476534477915074245421360964357685548744551657388850705143357572979201906427248062749791450258829657021299836628830894205610121918391508991243019936787315342034400145928353178617000644091196405734106811602595293658327361703107527012372360861362841677162606010147429488861388706959142079020787658498898582643697450187480751342957026177130062601733766708663393202026244478616603783329205499221138702166481987411296096554300936627793052785977486234974916387560380275961918921508411929196795846750679575724291399394653758302087653754946238403837175403169917602294339920888801549362630079016006537329205197191188785715996859335112188880099494060167107667516782686337039291880286005827717888241608243654638029420016524959457803239342184997506325406333220999021955249553865557306390796885055568819243342884784567597633864071302575013317425958117545191988227405770914725815000556440945391095522571371423855476863886933092857146178611701322711880120889479962868372259234302939545683821298371014313584140587605599454735161489805979096301827191777906757088086875837043215927241147704574431092986533685245522070802194157338513331334878130896391511975942469147353953413955409831826503087125297001599980824398065997570272429536418469773368134542907289216252383930676921300787048369802948406645590188645814305478825159582289773463476522075460373725867618587506741511736202730419216630421270924683851757062461601587807062696614416695058594566867245866307370073060952836861564067932140939965202391906584804762200432537331314238485066718146104624734572220135531981501868642154088792954821053331656982768478564844897536598476757348891867483719426236589891613255244129837822953344492177196760320550715914525778900470740942285767750540784981823562640107620277363030119400977958082691041812672867627439646831361192837538658028918003429300833071120336231228520242098224793785706849887264972284513481362546585934148617362229126124143707771689814917805204714545179073657817349078763117916065471508908391112923819515294569702022440302161642694409964000111616495136786739329374450352317759260913714383175509427446106145525128359595888761556249871130268650872710001582723720630140450228078933600988743713541089491505391737464586604922209317562966984682302530880870587959732191683195613122644979785481866829009144344873648520341783959278900455812842174037908191155303505951146845562643091209846660913176963666595241459421450450380540674597073856851655730590701442100862993632933833631239723577781812899760849317642267803308232380201326821998095746287259657263716087254849305456480582754527853660821462502611851574999216037517465559911124774650237870481034263649820993622634428365565339207185956835656986856906272892885213437995425199467064904765444751442284247314223145962548473336567093255276077904309403941610265008105933549549172046735137332717996769958305064284042664506749513938925618740894160937862091467047946956455873516685818980875443877903339675480175671543753564365293211445927523502629367541399802847046823018858721462285852274704433346804545186299583982154730202818930930162722911273415930332792187789045944706491265698089610901914942480487549623586857601356699686591889531079238723815308530869039509150696836553232840395562899353660818141444450673256695557033763966093295899163913580412152062103087519817557835181487985996320928742030938766194899445646333640580286306472571415474942533225704069509653641357019254763416240683954470509027088060196604379428416787654956369889870878598188882672275491148906700022431928335131718258103711192646176548124386854735148992622834800727920934880649345731787750064969097463521863899847619270646860605920552263762765367195058341139638589230628103394910304789037760682245510445069678448474455222154131880937996989867563910757921861178113005652648519833601285103686630925678091033431356536776235878283416813698708803822181041567430779410147753413167796435520037469986892260207805432513309571722041700655623455460220466299305835847286019863904142395852004326998467915205078261462013906963673112000120159431347939379173201877234823642126626706522858373421908313004157690074355208052169860049259484533853249469590433693840797481293990419942501398170055445392438396303857964002689602325976553969449030178739200986920137486828631734620559912472022063636439315998076354488665128958995088389002560469198722917281504881872905601076358904320239565655482922871530037410161593846562189927017166793182807720556897899562199757876045275135411462513705929823472074269237082436534956217055997139421591210618937012119312259174673520473366313142025272334223960762865884425812221884947863426062573293732698806288641158878489221832691455376717150221948801912619201599984314314827673855520946583487196604757304697446443826427870131568803451828792307818680990754442838158887502223699085936018638046611971208219302485609499463744655835906795520846566380345448574138231413265586009088261044312021250135135621588107890814982788895089622111428004694768104471098600356710315783496123557682313740996601952678719989961928574528580034832304868292049469590034748640204855741455673526836475132554024790431816393028892435406458385060356857988449316024301755412640669455902920979363317688671519539696249586550793124226090327617770135303466325005247339596567808755142797438054456275537394361037873047229324292177621032222878374573704280574611868135820094184640744606548079274075362693038623644881599763003731286280578249222105630952920612912193872275487565410217532495946936682835207028191213296932711158241961755823131987703895227570709944733785219654813703458123752649267563640311784508559143023853065997717513052367982026442436007736924863637747334723762927905131991440040098444284405220376240938548029119487388694020007979890415782664327636765767651696995011072379301831118052284129623768956540096730676661105422754956929140301022841806314398582976553370313111607984403743331584204041160474445267013383551276134575789392569202644123081058533185278249929859315984225401354021387602781356683149944310421265493786791484884597320500396043220243810035225022147016157676068993770109502645421346191508745502490447395142316408058582882778879439021536850691853261146491707968279745407364485402632934664005814491015446964249646425680433250982292463055393325510964869204570474577112267372555880219011048576227363270557170898079002756583918742840938103881923912091669796133441931852976447785356013681537728371549541301805777119084053986044920538663874905804274593792415774505287288009485070649900380851730170142325911035189746719903578635102495736717295333594853927620765649352340383968392676672958307155273112717503455551289772149232497975884289682714142930469015094388053649184203236464845386803508668995415578114599535064897040853023776062280242733734078597490081698241538995300128508545988263477071822618355869227396608459600567573168934533880545382914673930898930137416701432113298829631945346393389965640112235965868557002553427745301707903895019556677815703567820298455945826420481897180623434314743437129619115836502907353778277359827646012539272111057023592875084759168560245865110176021199663569682581646998778139069635543963488285015354145535125728066599073071830623562054816043353241414098472768841852868102608746200109153184371945841949536468073345782352498056755565721534586112493711682978499256143589834003794952649670737296840537750332865739323325653805250274864748512310718501563929345738470892814342365773149839809408542688189381979429952695799367599372381647192338614303049616615922317787547523705380512833558051761910003056176239457861741454321376880199989706379777618462222250990913707704697203843856302534088560117274672766602403508555115945082004351064813522157549193456201313996095887610739941773885870708781366619654441991439000518177760210485710777509492531304180871429089963532524564462488122465582531066002830948244337191890313312274687023191627410619751348509329940085200060678223206313040066361822864815637029734464278615926159984222608592493089410506930571281642427363553687798165288727627914204764005752035142737179654399435617559944176007517190403402019305473081352342344724785654398540899899569573063482671583237205061284510293588435018007944359508819101337562548369426345231851571992705347587206876408814245028998935979663746707550004601835299822031377232517140092249678525745174959351786925599909443334588466866127033026733399981021126767083644875322683119781815767505370892832119644184464326589021965370836055316866568880497194041372987387359575821295211111397610438294186703593765409606082410414963700059719000019678791135711297362937477994433501607221748300761120706891338202747103764806997015825487676111775539911921568442302003812005902539639499851676650523596249476855450315872870875643848433449263379492519159864128201033209948853953315212858541924471726443709675965542354730077331839862373108790814582918767357229796076846826574368814698539822217139309161985490932366525596683533592394828581312112509490493431793489107464216357683488807356758157257175400517231522622208027320737755958581988818700407414239085352858757174887424304188536459114311928317475843511730034186385319061752476223626481192267842173874715515837934850985633657974847002529116127119376263064684070277630704961870304931440596418055629436020353782476017322646416960217388467042902143533795054585231227855730686262777248916591914468047235316489151709053045032428315494792365738976856234954298627673248851406548304290894222306340825047874339268630489383843538843366279476950133787590073744060859126417311505392431988491976908350447777316730706129377077288651581730186964883552656427860773327902540028981568522458844854121589512007503654833783644000816472974414213028740484085822009102316050593230602493141945214368622959377531792757772533465008335442963875913331392386456953569026826528607040549565539078988497655018584830852291201945824598519463888820411281743431441356696825876325188584475481349447313175706327112410724400403672556781209438021751096423990163414472335929944475751899727021789775842996548372839018512926254097456601178862577734844053798418304521625076260291136379544840759196967533547771261923909689224460248834856366933023568928750413968244766374024580261570331968205925452894802883434043873267075040353811077909439582110697047143274533836875216966310382016441367569482019588982531696145756065411885531371265956201992103055881581541017242624290365582875824812208931073147366202500855849085086871243363574981240433242090835507188747439659528658916616465195181218850082565777393192680902293089072188655059836313284620675831028633283545858367308928580566358235417868038730487559135463595567459660115103160468767396792023551052657836688134163057568631853595106520084329801049966260844291220287716076585157003330159410310972527374992705638412685488500056081761421033038608458275345762327086020759271839099585270905246783984022294699694465700294454962981712801549412050808089238204577857003945324383258778326103081644449376902352642211137400758735743263203478636675464535209270540588935717015375870834932693213866106464388194042614419178992831230997079782563352250073901454359547611290724794095436372557999039315434376374154180714980369928960505872561416291610766397882854118281696272489575581718416673354485837513735732069705931607701306257446748586371994691351781013825810648100205579506347757072398791776038585366544658583052899779554857008948888996694101564919662376295531297137097016805073655837314271721014830767783850125555636499823460982526034498372262192585869376565114870134128291843258164424558583067747114193613108898098659676393373632390583179533153214276187620511191347174134889201461840018025739737610093321042912321899371342707014564585519338274962439481035120345268917126818710661765905450017058886225633585187428869669161788626061788763251927088093894063928756960295731148768345120064923438521433522526271011684083895122119583616048167069848200215231486900863977947931025655680707556968205089048467516789003863069848911662458813670142377615342312545818104811059207378475518379297143187480329910690029585693905805303428010457109165735051049061515742769303340398761680327885342643804123459087233348877207023351307622291445647656635469865832364437367927676548114993438781155022601636592861793123136570122693132128549355440487100265491841602912587410322589084132430775585179828641754907641670213990836675005189797088227886473592888146233728083622596395430570722270987121195475822080647159506223311204711773356049468088867378976726516011893273032327662652559063817048800460183881073282831396742738417449841833479965330674873607015596317616955151296992092495960206981074717932822732143905967657562285176689435519675205233077223263331350003763072698465344802619233084796776431702439426376986650408616954493634941060629673628513501761223372395887858655100724303123405820962210908694230045854005029140646456279146152114521004040126054838862504632499965471178941187255067473760754151284869482688408765204458882629328882567485871824306659451597951591547192284141754825004668240496748627778156373631722431569703316466668607229398575173853577302044773773536563385446430151819147743137891622710696403004273862883355859617155248623945552471205274854410501493396101732233438429082481836620825843059246885618226021043789721691785960881859266049848182174253518150768493313785344333229618156889493000013721068309678673114420809893503574299365306260457690147088308099728037290392502817318535658076745077865160512670174869992089313939545939188319666222935975030848125466511142951379788976240265889811990583300405794188211510432025505352408737823336719410652928272892830436732148906627407013994682452442641220268689622643835540313630286607892061538132853062303256541959560934436617067023838681552890057726561441283548686310840713218456414526315554098765004848020403303577625741220158118866882713513818062533747744279614805157656726686005576883449131508470170440887477447071741733261045548870817326838049118996916291410429448442669675905113696330715853466553466515113037759261794844573937665436703172917374004156798337007439957064335669188932716177257977338272104877765942726417240543498816389397593504735882900210153387047680812685036824154489846552493684861109191762071672791869198954743556212195028088302346776737910373709320977658733972275106532930703030993459285063688158926235435067048798444867486435110557749638832636292083703861248812347780242437115856529031117951875809262703043574960975144947940619629510897364582420176425204073727872395653188230216292370626604857144824030614833170936369570270951739667135343600070548856184568920879112982384640362909953486809699980842695251438412298859767736415724482200470716632988312604108401804436018253603999002936830669565276047887666862024988990536705129204002501600426104572819387005524810793995414259819740982345381100641670857420515901823046716557342058651673798732734055636998951662437814687413319983629403192368683554026045315671222783492803344997822354513385579596508415214111227447155737742400887069034630712172324167922721489508308587724383006110137247704351966711005625287239775771869696910971598326544906282263848602632828641010048249697598030263319916308756719846877100930759232782803301561260674026057212340613609006119384196863117678588651538696731462943970193491787317462020293463650139732742306432354443773536655403222862049117596191321516445601679178217667104426588569131969395919845381820110701340094079694992982868214183805944774447164943609925224550581701845931045092802644506896446777484595264329751711627537640231408366568928566508024550938014566863269788575882322455952598278922629058345886119465707923363073409721275046388010150123066171775666868096318683192804829439369442384859035768511831016961178909858902860555601855291682072461941703565778347881680551266555090153851302293098554948162599012745794897574732347714774526668504336459636360161827079950742557639962634861622177462352488242169604727734953732487059309661003172036668330187067159834228356932949301092634468845413013367544201234080392560309275522102123380121980535277669836052888619477976175826458997459734727909125681931625916614683292024941559848894826147336352888642931807374626046950752866209498835007315950015109868742581053485292665482392969440882327585409617031647322543047494304613379944524965093712307189609019204104222548866551864080530322675536711868074435526376900601071352082266982869930105880884035028948641958672144154671009395543232529891337319225924149548486545021217112439195049160342023732790454605498330670562405927834161301314800432966095274411413882038029298710760281541892313823180554701846314543264108643330653581765128545205738834967613263306290361458100637627096268450524162194353339654401368214654492575603235771643989934180416423747173068988961196605440,
     [580646329190496,564325454709793,567624123810849,2415337909841188095370712234775366329940453084132835857266049504924725359055737824086313825244435698113625555515733320703791997618422932927130876340507898974831970862671654,580646329190496,580646329190496,123421290727520,29555348843892884114554473451402638121131523654446667231592395477128296782102949577504270720793929730252074967418573371453760774711516753553972491733492318378089694144822791812595758098738712190671594632690661952890282760813838174646507314074137506611328209393161,268897676423098020835753784209898587196409585209998967526066458530490122002452774864774889699538971972,268897676423098020835753784209898587196409585209998967526066458530490122002452774864774889699538971972,580648478836960,564325454480417,565425436073185,567624392152225,567624392152225,580577608665184,580577608665184,580648476706912,580687135738080,1461551814183058052351566407747190105717760066978,265752994540108411252272281131948634137862342345329376603206483602215547622169549049995749800335678340,564325823677473,564325823677473,1464361708588496461248882028300339658628276687779,1461507212527836739910363371722207058301473523106,1461529513358105862263739523306341408103803127714,1461551814188374984617115674890475757906132731298,1461551825077410726087146505718463195722715497890,265752994540085751962200810330748666540694791401796776248839312137504071611063059066227675669033714564,564325823677473,564325823677473,567624358565025,1464356230722953767981422175021998432235200972194,88236917590112,88236917590112,567624358565025,1982749284860969392887280207987783610871466996499715810074701766986012142199930256843420905335557281536995470394971298990700930294072251032205285481135405141467279224284882726,1982764410194750122970980988588570105092407386125972114495166369041701948151521137401203421325884975014295109256012642819327829699128722755981148234415443998050459234917656358,2968221476721395911463059958353637030322414197924683716333860813541162146582843238778888601151044450904936008831456644952262218590266075805562031838614423566094237396703880998,283125590787105,283125590787105,284225102417121,36835019719713,36835019719713,37934531349729,45631112750369,91411103124259396610367800923972526316529911714,3753987525634551472636854637876122082683768701195153515238589172864279899979552012551243447611881325613673866508246157304274748732751201142015427034429716945337859866652997345406900339875747082144916600661475431746059568716674567666356191966965489574346762234382760,142388236649505,182710702416187494792801618027792928452528048034,283125590787105,283125590787105,283125590787105,283125590787105,2062153481806272082696230099498809485374663185562076457660896771723864471687240533595123451007167003469957402452784032660537998172102876044099509281235822902922248959058492711,142388236649505,142388236649505,580578715961440,580578715961440,1461864025804167289658714133649602292448175063971,580613075699808,580613075699808,1461596415838362441859455598862257813112626611107,1461551814177824197152664610067797544538059572131,1461864025801591910099930732245425747610332038051,580578715961440,185542907841756801165800578694734280144485352355,580613075699808,580613075699808,580613075699808,1464356317830588357568695271320917333352907279778,88031866652768,88031866652768,88031866652768,88031866652768,88031866652768,88031866652768,580681799370976,580686094469344,1464356317832582207168276303168047247359289601442,228842373646560,185542907841756780883390975043062730293032256419,580680791098401,88238024886368,88238024886368,1464356317835240673301050880071292279017733361058,48526606668269102587544453187528831558675071907,88238024886368,88238024886368,88238025082976,88238025082976,731110419545566014228979025326678953383424164771,132876499250053204127652857062343501514054441412196596376778551283343757072117136448543640861693941573,551485161054599252787988895751659964160240593110359001461221882560037137441668838095124126113264644,488939176371167750122479837506656181880713256327783968008718928137630499674157553141026467699594272342208380717694967334119649877412147711245273705106453586113949278238775788022828987654694102913814260144579999718710659035175260194100678821683777910097313920622998761,551485161054599252787988895751659964160240593110359001461221882560037663875678388681061817867629572,234839012131548078085559836105080199830132563338198318611022250068046974525065296633660349376597227498932487400348255543883611114902617517719545809388974783844475022006519385603974406137512067969002604175890734842711639481328222617932207504951225870188562122998760,282850713142305,282850713142305,290547294545185,16641875742412316784231373977134354840303423123443909307375798524182157023640718156546980745872471044,61847696218876081133648532114025352445965965699128136345754243197869796781017837059089805213469640129870189656078346966552879686632455327101377501606759866467488212049706022,239867512599282460298726820536461589501687638947,368231298520029814262402438815419302682451772323,282850713142305,282850713142305,282850713142305,283950224772321,282850713142305,286149248029857,53054727620704,53053653846112,88238024886368,88238024886368,88238024886368,88238024886368,551485184257712170723207426278453692238237792974056778249639716234397629292367806759544118629702756,158606773258464,730764756684370066222287342824270999519756551075,730775907099504627398975418616329149663840306083,730753606354306096775833882898056501233614848931,290547294545185,283950224772321,286149248029857,291962732323023090610657363470801025536376144116876581682062578581469852247580880010041601814506820,45287664297291153648993808650978138268244481317250563670330160614406471449324272285505525987296899035862993609343178554740246496181212267370373719589899750409497238656807,268897676423098020835753791724149516861767552324333036874781215910617549419682959670109645048299728196,268897676423098020835753791724149516861767552324333036874781215910617549419682959670109645048299728196,97320910774341044610083535037536984768479498633242057980421998012782913414220805353143576002760325,2108619733444055966542291085149140100899869405817194885692192211412797122692729368549036842889311236,291962732323023105016161381752216401732287115977390200477850003430571063239184130926755080711762948,2108619733444055736040073892350231783795746672362558990133177616847413947728243467106780154618508292,1978658307750130403652078844387023550925337190128941335339870008173111329784261698424267587418865036631653673914376007536767498120442862374124968042252530295595862118915200806,2108619733444055736040073892350231783795746672362558990133177616847414474162253017692717846372873220,1978658307750130403652075570996415654783467132576529401807680038276438053742805961390967333919391516468557901239719110707364130424259195728813801516938705951306234377877935910,183045258415733431442659162770716032405625643939,142113359004705,16641875556787413440751762143777470093037922804221074878260175784881357109795955222746260086824122949,282850713142305,282850713142305,282850713142305,290547294545185,283950224772321,286149248029857,580584157186272,265785719963038019306933667855116887407957207679802917800136637640007690955765678458397693222433418116,1978658810821847388679108615728090579101047978651067971390831864667978036068914964279267975461877719973145713458247487217472370067234666897373050072632793955033044407770146598,580684011931872,564325454480417,1462220837730002255269132840286975734142606771107,1978643241384089909763846640838663517566217621753008739587996067383891851968163714416576312575760263035096576365305019323099566474405700406895824989303594373791173648048973606,580584157186272,580584157186272,256629561980004568547537148242723635068352586470684813130995139968140735703653191367933689101704056524915884114980518457546403268038815154592510599874165501662802299475750,256629562921964637577751621226329656263099133917018383194382296224208889934676538586616993256519272046398497064536421679184748467731469186822593655338578177267449182443302,580617442101472,580617442101472,228773721278688,564085171422241,564085171422241,580617442101472,580617442101472,1464357014728881003962411330610203687763667594658,228773721278688,16641875742412316784231394584905083586404828919108361468810981153902126270517065813883039218458996357,158471546996960,580684011931872,1464356840506301691967284378834157612050862843298,158471546996960,53052547564577,368230612510778101650421410878405158918483608483,480481077044047058460496429904277795407798509343849979714314828479431432831477821907328034907369388972818954627793929173716324220077973148534746744653711691297655496429169955457383881138911814796775579111820433041201476338578400001567173185396421427371982851077250760,1978643215585518646978916083887156159871267932237536735174074438944238569036254857207932212696333830359420182067519764989913271592453338160472424492767452828466360228944434982,48526606668273970384419034640617149741071345058,256629444902802611661739412627240199085161552244778173243235960756986740629479012524466927876685169630196651010660950068126077086006890664238863144024107773695580581127974,256658928973702200747542086469917423923579749103233441683948161990923798346693511671057231103149319381624985341298556766003577177861368323591714707605544658233161775294246,259775868603384269922686089263728683130131485468566016744427326236565791813395494038655170418665508,288621376783731252276945334416367344685631943167213647335793373173177097307585339572461144268354632261,283125355906081,286424025007137,2967964847334094142790534565495942894290806081588745824760363666416087143454039040971400032281964117562013341988928980736524487739552181626804592627772791707390608062505008422,2092399566058740735068065036014131628472055539333215595492349126397264093748269972767056759030486116,2108619733444055736040121984730598892290064572253298904587185658392444794017452800824077821914738180,148985071338529,185542907841761638558905876609777112021473961378,989321635434085677161180641965087114300653893817659666921525389682807852426274726002283072800574735964671661775949301924111670603124108066973411608864548411697693072246684966,283125355676705,989337291481332404209881939008396062211879005391383602411860134193903078962917949556422555324710468032677051326529562112872707714154677459508402106120736003863141542740884263,36834751054881,36834751054881,36834751054881,36834751054881,17160510691429025185760866878542165099105616675,2062168592398009454738483073582752505135686806555657344191751879816041378989950389955011373384394234210699757771692549331437069259438179541574865077308736997365389976064212263,132875735960437393561945257729544290316199400617296354943943213104411722037246814990504141715744265316,731110419564195731373076798821243516127178958242,145274085835809,145274085835809,731132719118385533065640293497218937665729332131,1483982438409087793570614092836927756076648413234323876023726887110886219417453821481492099791862292729260962945004370035641778919709488547275921178719928762804513259320753446,564600567268385,22858351047118790312341079409045840127043569058,399673823145441,1462215438485637117535219554264088352308708273059,293021195251169,564085171192865,564188250407969,568620656759969,567486785393825,568620656759969,568483217806497,568483217806497,567486785393825,36834985935905,142388102202401,327106055906593,182710702416187819312595634354685742761533506978,45631079195937,1461596415840942698722724592725701640651419428258,365767153431434634298232246806513907940846863139,36834985935905,24263303354094267839379794032493113305297618338,399673823145441,327106055906593,145274320721057,145274320721057,36834851816481,162201519890827817511536265787101897056688430089044941540925893613117369005752599293441561715644260,75479248504339073950171048391661825880178811269791609704816428123630267173093951473673537873593226185371165783743980864686518509561406950282497291308893924052517132064550,61847696335397948412474441178007984643761286017757892724673968684940390188545970188144983989892317162768855476436659762011169273134032106861866621906454730554745890689216807,36834851816481,36834851816481,37934363444257,44531466765345,36834986165281,108303241972961,36834986165281,72019123143713,72019123143713,72019223905313,72019223905313,72019358254113,74905442321441,298937397101151230930536545322285907068455008716405370289812855926230733386576862681559111381363210821,88004150495328,2108619710240942818105621363643031080818009042086879280656051476713042161879809224100738728112237892,88244668663904,145274186499105,149672233010209,1070530010783380518061108401250008830808941323650020090672272810615024616868070985346791216033844324,290697560111706829943434310504335278661232069711091651872526776330472898002617775934295241476430117445,3586305919750701541234212408986282653494416724026249989231212031609296238720757737027692303870448132424045724578932622200554339875146230200919171805792247704931411192699681063,283950224772321,16609688693064941272390051504078365796348309773574930072459219318007600310722599722875078786511161028,182866808207135930470836328696010979763768533923,183045214849288909297845541368941381519352800163,183045214854273533296870515141649719302077817763,154207986922913,185542907841761638598597329414512522271222408610,185542907841761638598597329414512522271222408610,145274186499105,185542907841761638598597329414512522271222408610,185542907841761638598597329414513085216880862626,36834751054881,36834751054881,36834751054881,36834751054881,36834751054881,145274186499105,145274186499105,731110419564195731412768251625978926374779921826,145274186499105,145274320721057,564188250506273,564085171192865,564085171192865,568620656759969,564085171192865,36834985935905,327106055906593])).isSome=true:=by
  decide +kernel
private theorem all_sound (M:Machine4)
    (hA:M 0 0=some (some 1,.write 0 .right))
    (hB:M 1 0=some (some 2,.write 1 .left))
    (hC:∃ w d,M 2 0=some (some 0,Stmt.write w d))
    (used:UsedHyp M) (form:FormHyp M) (loop:LoopHyp M)
    (hne:∀ z∈excList,M≠entryOf z):CertProp M:=by
  obtain ⟨w,d,hC⟩:=hC
  fin_cases w <;> cases d
  · exact tree_sound hA hB used form loop hne 0 true _ tv_0_1 hC
  · exact tree_sound hA hB used form loop hne 0 false _ tv_0_0 hC
  · exact tree_sound hA hB used form loop hne 1 true _ tv_1_1 hC
  · exact tree_sound hA hB used form loop hne 1 false _ tv_1_0 hC
end OMA.BB4C0toA
theorem solution:OMA.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1:=by
  intro M run hA hB hC live used form loop hne
  exact Or.inr (OMA.BB4C0toA.all_sound M hA hB hC used form loop hne)
end ChildH1
namespace ChildH2
namespace OMA.BB4C0BC
open Turing Turing.BusyBeaver
abbrev Symbol:=Fin 2
abbrev State:=Fin 4
abbrev Key:=State × Symbol
abbrev Machine4:=Machine Symbol State
structure Move where
  state:State
  write:Symbol
  left:Bool
  deriving DecidableEq
structure Table where
  t00:Option Move
  t01:Option Move
  t10:Option Move
  t11:Option Move
  t20:Option Move
  t21:Option Move
  t30:Option Move
  t31:Option Move
  deriving DecidableEq
def Table.empty:Table:=⟨none,none,none,none,none,none,none,none⟩
def Table.get (tb:Table) (q:State) (a:Symbol):Option Move :=
  match q.val,a.val with
  | 0,0=>tb.t00
  | 0,_=>tb.t01
  | 1,0=>tb.t10
  | 1,_=>tb.t11
  | 2,0=>tb.t20
  | 2,_=>tb.t21
  | _,0=>tb.t30
  | _,_=>tb.t31
def Table.set (tb:Table) (q:State) (a:Symbol) (m:Move):Table :=
  match q.val,a.val with
  | 0,0=>{ tb with t00:=some m }
  | 0,_=>{ tb with t01:=some m }
  | 1,0=>{ tb with t10:=some m }
  | 1,_=>{ tb with t11:=some m }
  | 2,0=>{ tb with t20:=some m }
  | 2,_=>{ tb with t21:=some m }
  | _,0=>{ tb with t30:=some m }
  | _,_=>{ tb with t31:=some m }
def Move.flip (m:Move):Move:={ m with left:=!m.left }
def Table.flip (tb:Table):Table :=
  ⟨tb.t00.map Move.flip,tb.t01.map Move.flip,
   tb.t10.map Move.flip,tb.t11.map Move.flip,
   tb.t20.map Move.flip,tb.t21.map Move.flip,
   tb.t30.map Move.flip,tb.t31.map Move.flip⟩
theorem Table.get_set_self (tb:Table) (q:State) (a:Symbol) (m:Move) :
    (tb.set q a m).get q a=some m:=by
  fin_cases q <;> fin_cases a <;> rfl
theorem Table.get_set_ne (tb:Table) {q q':State} {a a':Symbol} (m:Move)
    (h:(q',a')≠(q,a)):(tb.set q a m).get q' a'=tb.get q' a':=by
  fin_cases q <;> fin_cases a <;> fin_cases q' <;> fin_cases a' <;>
    first | rfl | exact absurd rfl h
theorem Table.get_flip (tb:Table) (q:State) (a:Symbol) :
    tb.flip.get q a=(tb.get q a).map Move.flip:=by
  fin_cases q <;> fin_cases a <;> rfl
structure Position where
  state:State
  ls:List Symbol
  head:Symbol
  rs:List Symbol
  deriving DecidableEq
def startPos:Position:=⟨0,[],0,[]⟩
def push (a:Symbol) (xs:List Symbol):List Symbol :=
  match a.val,xs with
  | 0,[]=>[]
  | _,xs=>a :: xs
def symHead:List Symbol → Symbol
  | []=>0
  | x :: _=>x
theorem symHead_eq_headI (xs:List Symbol):symHead xs=xs.headI:=by
  cases xs <;> rfl
def listEq:List Symbol → List Symbol → Bool
  | [],[]=>true
  | x :: xs,y :: ys=>Nat.beq x.val y.val && listEq xs ys
  | _,_=>false
theorem listEq_eq_true {xs ys:List Symbol} (h:listEq xs ys=true):xs=ys:=by
  induction xs generalizing ys with
  | nil=>cases ys with | nil=>rfl | cons _ _=>simp [listEq] at h
  | cons x xs ih =>
    cases ys with
    | nil=>simp [listEq] at h
    | cons y ys =>
      simp only [listEq,Bool.and_eq_true] at h
      rw [Fin.ext (Nat.eq_of_beq_eq_true h.1),ih h.2]
def Position.move (c:Position) (m:Move):Position :=
  if m.left then ⟨m.state,c.ls.tail,symHead c.ls,push m.write c.rs⟩
  else ⟨m.state,push m.write c.ls,symHead c.rs,c.rs.tail⟩
def Position.flip (c:Position):Position:=⟨c.state,c.rs,c.head,c.ls⟩
theorem flip_move (c:Position) (m:Move) :
    (c.move m).flip=c.flip.move m.flip:=by
  cases m with | mk q a d=>cases d <;> rfl
theorem mk_push (a:Symbol) (xs:List Symbol) :
    ListBlank.mk (push a xs)=(ListBlank.mk xs).cons a:=by
  fin_cases a
  · cases xs with
    | nil=>exact (ListBlank.cons_head_tail (ListBlank.mk ([]:List Symbol))).symm
    | cons x xs=>exact (ListBlank.cons_mk 0 (x :: xs)).symm
  · exact (ListBlank.cons_mk 1 xs).symm
def Position.view (c:Position):Cfg Symbol State :=
  ⟨some c.state,⟨c.head,ListBlank.mk c.ls,ListBlank.mk c.rs⟩⟩
theorem view_start:startPos.view=Machine.init []:=rfl
def Move.command (m:Move):Option (Option State × Stmt Symbol) :=
  some (some m.state,Stmt.write m.write (if m.left then Dir.left else Dir.right))
def Matches (M:Machine4) (tb:Table):Prop :=
  ∀ q a m,tb.get q a=some m → M q a=m.command
theorem matches_set {M:Machine4} {tb:Table} {q:State} {a:Symbol} {m:Move}
    (hm:Matches M tb) (h:M q a=m.command):Matches M (tb.set q a m):=by
  intro q' a' m' hh
  by_cases e:(q',a')=(q,a)
  · rcases Prod.mk.inj e with ⟨rfl,rfl⟩
    rw [Table.get_set_self] at hh
    exact (Option.some.inj hh) ▸ h
  · rw [Table.get_set_ne tb m e] at hh
    exact hm q' a' m' hh
theorem step_move {M:Machine4} {tb:Table} (hm:Matches M tb) (c:Position) (m:Move)
    (h:tb.get c.state c.head=some m) :
    M.step c.view=some (c.move m).view:=by
  have he:=hm c.state c.head m h
  cases m with
  | mk q a d =>
    cases d <;> simp [Position.view,Machine.step,he,Move.command,Position.move,
      Tape.write,Tape.move,mk_push,symHead_eq_headI]
theorem multi_succ_front (M:Machine4) (c:Cfg Symbol State) (k:ℕ) :
    M.multiStep c (k+1)=(M.step c).bind (fun c'=>M.multiStep c' k):=by
  induction k with
  | zero=>rw [Machine.multiStep_one];cases M.step c <;> rfl
  | succ k ih =>
    rw [Machine.multiStep_succ,ih]
    cases h:M.step c with
    | none=>rfl
    | some d=>simp [Machine.multiStep_succ]
def takePad:ℕ → List Symbol → List Symbol
  | 0,_=>[]
  | k+1,[]=>0 :: takePad k []
  | k+1,x :: xs=>x :: takePad k xs
theorem takePad_foldr_drop (k:ℕ) (xs:List Symbol) :
    (takePad k xs).foldr ListBlank.cons (ListBlank.mk (xs.drop k))=ListBlank.mk xs:=by
  induction k generalizing xs with
  | zero=>simp [takePad]
  | succ k ih =>
    cases xs with
    | nil =>
      simp only [takePad,List.foldr_cons,List.drop_nil]
      have h0:=ih []
      simp only [List.drop_nil] at h0
      rw [h0]
      exact ListBlank.cons_head_tail (ListBlank.mk [])
    | cons x xs =>
      simp only [takePad,List.foldr_cons,List.drop_succ_cons]
      rw [ih xs,ListBlank.cons_mk]
def runGuardedLeft (tb:Table):ℕ → State → Symbol → List Symbol → List Symbol →
    Option (State × Symbol × List Symbol × List Symbol)
  | 0,q,a,near,rs=>some (q,a,near,rs)
  | k+1,q,a,near,rs =>
    match tb.get q a with
    | none=>none
    | some m =>
      if m.left then
        match near with
        | []=>none
        | a' :: near'=>runGuardedLeft tb k m.state a' near' (push m.write rs)
      else
        runGuardedLeft tb k m.state (symHead rs) (m.write :: near) rs.tail
def checkGuardedLeft (tb:Table) (p:ℕ) (q:State) (a:Symbol)
    (near rs:List Symbol):Bool :=
  match runGuardedLeft tb p q a near rs with
  | none=>false
  | some (q',a',near',rs') =>
    Nat.beq q'.val q.val && Nat.beq a'.val a.val && listEq rs' rs &&
      listEq (near'.take near.length) near && Nat.ble near.length near'.length
theorem runGuardedLeft_sound {M:Machine4} {tb:Table} (hm:Matches M tb)
    (p:ℕ) (q:State) (a:Symbol) (near rs:List Symbol)
    {q':State} {a':Symbol} {near' rs':List Symbol}
    (h:runGuardedLeft tb p q a near rs=some (q',a',near',rs'))
    (tail:ListBlank Symbol) :
    M.multiStep ⟨some q,⟨a,near.foldr ListBlank.cons tail,ListBlank.mk rs⟩⟩ p =
      some ⟨some q',⟨a',near'.foldr ListBlank.cons tail,ListBlank.mk rs'⟩⟩:=by
  induction p generalizing q a near rs with
  | zero =>
    simp only [runGuardedLeft,Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl⟩
    rfl
  | succ p ih =>
    simp only [runGuardedLeft] at h
    cases ht:tb.get q a with
    | none=>simp [ht] at h
    | some m =>
      simp only [ht] at h
      have hM:=hm q a m ht
      rw [multi_succ_front]
      cases hd:m.left with
      | true =>
        simp only [hd,↓reduceIte] at h
        cases near with
        | nil=>simp at h
        | cons x xs =>
          simp only at h
          have hstep:M.step ⟨some q,⟨a,(x :: xs).foldr ListBlank.cons tail,ListBlank.mk rs⟩⟩ =
              some ⟨some m.state,⟨x,xs.foldr ListBlank.cons tail,ListBlank.mk (push m.write rs)⟩⟩:=by
            simp [Machine.step,hM,Move.command,hd,Tape.write,Tape.move,mk_push]
          rw [hstep,Option.bind_some]
          exact ih m.state x xs (push m.write rs) h
      | false =>
        simp only [hd,Bool.false_eq_true,↓reduceIte] at h
        have hstep:M.step ⟨some q,⟨a,near.foldr ListBlank.cons tail,ListBlank.mk rs⟩⟩ =
            some ⟨some m.state,⟨symHead rs,(m.write :: near).foldr ListBlank.cons tail,ListBlank.mk rs.tail⟩⟩:=by
          simp [Machine.step,hM,Move.command,hd,Tape.write,Tape.move,symHead_eq_headI]
        rw [hstep,Option.bind_some]
        exact ih m.state (symHead rs) (m.write :: near) rs.tail h
theorem runGuardedRight_sound {M:Machine4} {tb:Table} (hm:Matches M tb)
    (p:ℕ) (q:State) (a:Symbol) (near ls:List Symbol)
    {q':State} {a':Symbol} {near' ls':List Symbol}
    (h:runGuardedLeft tb.flip p q a near ls=some (q',a',near',ls'))
    (tail:ListBlank Symbol) :
    M.multiStep ⟨some q,⟨a,ListBlank.mk ls,near.foldr ListBlank.cons tail⟩⟩ p =
      some ⟨some q',⟨a',ListBlank.mk ls',near'.foldr ListBlank.cons tail⟩⟩:=by
  induction p generalizing q a near ls with
  | zero =>
    simp only [runGuardedLeft,Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl⟩
    rfl
  | succ p ih =>
    simp only [runGuardedLeft] at h
    rw [Table.get_flip] at h
    cases ht:tb.get q a with
    | none=>simp [ht] at h
    | some m =>
      simp only [ht,Option.map_some] at h
      have hM:=hm q a m ht
      rw [multi_succ_front]
      cases hd:m.left with
      | false =>
        simp only [Move.flip,hd,Bool.not_false,↓reduceIte] at h
        cases near with
        | nil=>simp at h
        | cons x xs =>
          simp only at h
          have hstep:M.step ⟨some q,⟨a,ListBlank.mk ls,(x :: xs).foldr ListBlank.cons tail⟩⟩ =
              some ⟨some m.state,⟨x,ListBlank.mk (push m.write ls),xs.foldr ListBlank.cons tail⟩⟩:=by
            simp [Machine.step,hM,Move.command,hd,Tape.write,Tape.move,mk_push]
          rw [hstep,Option.bind_some]
          exact ih m.state x xs (push m.write ls) h
      | true =>
        simp only [Move.flip,hd,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h
        have hstep:M.step ⟨some q,⟨a,ListBlank.mk ls,near.foldr ListBlank.cons tail⟩⟩ =
            some ⟨some m.state,⟨symHead ls,ListBlank.mk ls.tail,(m.write :: near).foldr ListBlank.cons tail⟩⟩:=by
          simp [Machine.step,hM,Move.command,hd,Tape.write,Tape.move,symHead_eq_headI]
        rw [hstep,Option.bind_some]
        exact ih m.state (symHead ls) (m.write :: near) ls.tail h
theorem foldr_append (xs ys:List Symbol) (tail:ListBlank Symbol) :
    (xs ++ ys).foldr ListBlank.cons tail=xs.foldr ListBlank.cons (ys.foldr ListBlank.cons tail):=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp [ih]
theorem checkGuardedLeft_sound {M:Machine4} {tb:Table} (hm:Matches M tb)
    {p:ℕ} {q:State} {a:Symbol} {near rs:List Symbol}
    (h:checkGuardedLeft tb p q a near rs=true) (tail:ListBlank Symbol) :
    ∃ tail',M.multiStep ⟨some q,⟨a,near.foldr ListBlank.cons tail,ListBlank.mk rs⟩⟩ p =
      some ⟨some q,⟨a,near.foldr ListBlank.cons tail',ListBlank.mk rs⟩⟩:=by
  unfold checkGuardedLeft at h
  cases hr:runGuardedLeft tb p q a near rs with
  | none=>simp [hr] at h
  | some res =>
    rcases res with ⟨q',a',near',rs'⟩
    simp only [hr,Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hq,ha⟩,hrs⟩,htake⟩,_⟩:=h
    have hq':q'=q:=Fin.ext (Nat.eq_of_beq_eq_true hq)
    have ha':a'=a:=Fin.ext (Nat.eq_of_beq_eq_true ha)
    have hrs':rs'=rs:=listEq_eq_true hrs
    have htake':near'.take near.length=near:=listEq_eq_true htake
    subst hq';subst ha';subst hrs'
    refine ⟨(near'.drop near.length).foldr ListBlank.cons tail,?_⟩
    rw [runGuardedLeft_sound hm p q' a' near rs' hr tail]
    congr 3
    rw [← foldr_append]
    congr 1
    conv_lhs=>rw [← List.take_append_drop near.length near']
    rw [htake']
theorem checkGuardedRight_sound {M:Machine4} {tb:Table} (hm:Matches M tb)
    {p:ℕ} {q:State} {a:Symbol} {near ls:List Symbol}
    (h:checkGuardedLeft tb.flip p q a near ls=true) (tail:ListBlank Symbol) :
    ∃ tail',M.multiStep ⟨some q,⟨a,ListBlank.mk ls,near.foldr ListBlank.cons tail⟩⟩ p =
      some ⟨some q,⟨a,ListBlank.mk ls,near.foldr ListBlank.cons tail'⟩⟩:=by
  unfold checkGuardedLeft at h
  cases hr:runGuardedLeft tb.flip p q a near ls with
  | none=>simp [hr] at h
  | some res =>
    rcases res with ⟨q',a',near',ls'⟩
    simp only [hr,Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hq,ha⟩,hls⟩,htake⟩,_⟩:=h
    have hq':q'=q:=Fin.ext (Nat.eq_of_beq_eq_true hq)
    have ha':a'=a:=Fin.ext (Nat.eq_of_beq_eq_true ha)
    have hls':ls'=ls:=listEq_eq_true hls
    have htake':near'.take near.length=near:=listEq_eq_true htake
    subst hq';subst ha';subst hls'
    refine ⟨(near'.drop near.length).foldr ListBlank.cons tail,?_⟩
    rw [runGuardedRight_sound hm p q' a' near ls' hr tail]
    congr 3
    rw [← foldr_append]
    congr 1
    conv_lhs=>rw [← List.take_append_drop near.length near']
    rw [htake']
structure HistItem where
  step:ℕ
  pos:ℕ
  c:Position
def findRepAux (tb:Table) (cur:HistItem) (minp maxp:ℕ):List HistItem → Bool
  | []=>false
  | hi :: rest =>
    let minp':=if Nat.ble minp hi.pos then minp else hi.pos
    let maxp':=if Nat.ble maxp hi.pos then hi.pos else maxp
    let ok :=
      if Nat.ble (hi.step+1) cur.step && Nat.beq hi.c.state.val cur.c.state.val && Nat.beq hi.c.head.val cur.c.head.val then
        let p:=cur.step - hi.step
        let leftOk :=
          if Nat.ble hi.pos cur.pos && listEq hi.c.rs cur.c.rs then
            let dL:=hi.pos - minp'
            let near:=takePad dL hi.c.ls
            if listEq (takePad dL cur.c.ls) near then
              checkGuardedLeft tb p hi.c.state hi.c.head near hi.c.rs
            else false
          else false
        if leftOk then true
        else if Nat.ble cur.pos hi.pos && listEq hi.c.ls cur.c.ls then
          let dR:=maxp' - hi.pos
          let near:=takePad dR hi.c.rs
          if listEq (takePad dR cur.c.rs) near then
            checkGuardedLeft tb.flip p hi.c.state hi.c.head near hi.c.ls
          else false
        else false
      else false
    if ok then true else findRepAux tb cur minp' maxp' rest
def findRep (tb:Table) (cur:HistItem) (prev:List HistItem):Bool :=
  findRepAux tb cur 1000 0 prev
def HistValid (M:Machine4) (hist:List HistItem):Prop :=
  ∀ h∈hist,h.step ≤ 107∧M.multiStep (Machine.init []) h.step=some h.c.view
def NoRepeatHyp (M:Machine4):Prop :=
  ∀ (i p:ℕ) (q:State) (a:Symbol) (side:Bool)
      (near:List Symbol) (fixed:ListBlank Symbol),0 < p → i+p ≤ 107 →
    let cfg:=fun tail:ListBlank Symbol =>
      let free:=near.foldr ListBlank.cons tail
      (⟨some q,if side then ⟨a,free,fixed⟩ else ⟨a,fixed,free⟩⟩:Cfg Symbol State)
    (∃ tail,M.multiStep (Machine.init []) i=some (cfg tail)) →
    ¬ ∀ tail,∃ tail',M.multiStep (cfg tail) p=some (cfg tail')
theorem findRepAux_sound {M:Machine4} {tb:Table} (hm:Matches M tb)
    (hLoop:NoRepeatHyp M) {cur:HistItem} {prev:List HistItem}
    (hcur:cur.step ≤ 107) (hvalid:HistValid M prev)
    {minp maxp:ℕ} (h:findRepAux tb cur minp maxp prev=true):False:=by
  induction prev generalizing minp maxp with
  | nil=>simp [findRepAux] at h
  | cons hi rest ih =>
    unfold findRepAux at h
    dsimp only at h
    set minp':=if Nat.ble minp hi.pos then minp else hi.pos
    set maxp':=if Nat.ble maxp hi.pos then hi.pos else maxp
    by_cases hcond:(Nat.ble (hi.step+1) cur.step && Nat.beq hi.c.state.val cur.c.state.val && Nat.beq hi.c.head.val cur.c.head.val)=true
    · simp only [hcond,↓reduceIte] at h
      simp only [Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq_true_eq] at hcond
      have ⟨hstep_hi,hrun_hi⟩:=hvalid hi (List.mem_cons_self ..)
      have hp_pos:0 < cur.step - hi.step:=by omega
      have hp_le:hi.step+(cur.step - hi.step) ≤ 107:=by omega
      by_cases hleft:(if Nat.ble hi.pos cur.pos && listEq hi.c.rs cur.c.rs then
          if listEq (takePad (hi.pos - minp') cur.c.ls) (takePad (hi.pos - minp') hi.c.ls) then
            checkGuardedLeft tb (cur.step - hi.step) hi.c.state hi.c.head (takePad (hi.pos - minp') hi.c.ls) hi.c.rs
          else false else false)=true
      · split at hleft
        · split at hleft
          · exact hLoop hi.step (cur.step - hi.step) hi.c.state hi.c.head true
              (takePad (hi.pos - minp') hi.c.ls) (ListBlank.mk hi.c.rs)
              hp_pos hp_le
              ⟨ListBlank.mk (hi.c.ls.drop (hi.pos - minp')),by
                simpa [Position.view,takePad_foldr_drop] using hrun_hi⟩
              (checkGuardedLeft_sound hm hleft)
          · contradiction
        · contradiction
      · simp only [hleft,Bool.false_eq_true,↓reduceIte] at h
        by_cases hright:(if Nat.ble cur.pos hi.pos && listEq hi.c.ls cur.c.ls then
            if listEq (takePad (maxp' - hi.pos) cur.c.rs) (takePad (maxp' - hi.pos) hi.c.rs) then
              checkGuardedLeft tb.flip (cur.step - hi.step) hi.c.state hi.c.head (takePad (maxp' - hi.pos) hi.c.rs) hi.c.ls
            else false else false)=true
        · split at hright
          · split at hright
            · exact hLoop hi.step (cur.step - hi.step) hi.c.state hi.c.head false
                (takePad (maxp' - hi.pos) hi.c.rs) (ListBlank.mk hi.c.ls)
                hp_pos hp_le
                ⟨ListBlank.mk (hi.c.rs.drop (maxp' - hi.pos)),by
                  simpa [Position.view,takePad_foldr_drop] using hrun_hi⟩
                (checkGuardedRight_sound hm hright)
            · contradiction
          · contradiction
        · simp only [hright,Bool.false_eq_true,↓reduceIte] at h
          exact ih (fun x hx=>hvalid x (List.mem_cons_of_mem _ hx)) h
    · simp only [hcond,Bool.false_eq_true,↓reduceIte] at h
      exact ih (fun x hx=>hvalid x (List.mem_cons_of_mem _ hx)) h
def entry (z:ℕ):Machine4:=fun r s =>
  let k:=z / 17^(2 * r.val+s.val) % 17
  if k=16 then none
  else some (some (Fin.ofNat 4 (k / 4)),
    .write (Fin.ofNat 2 (k / 2)) (if k % 2=0 then .left else .right))
def listed:List ℕ :=
  [3268076724,6734875946,6734876082,6734876116,6746235074]
def FarConclusion (M:Machine4):Prop :=
  ∃ (n m:ℕ) (x:Fin n) (y:Fin m) (L:Fin 2 → Fin n → Fin n)
      (R:Fin 2 → Fin m → Fin m) (S:Fin 4 → Fin 2 → Fin n → Fin m → Bool),
      L 0 x=x∧R 0 y=y∧S 0 0 x y=true ∧
      ∀ q a s t i j,S q a (L s i) (R t j)=true →
        ∃ r w d,M q a=some (some r,Stmt.write w d) ∧
          (match d with
           | .left=>S r s i (R w (R t j))
           | .right=>S r t (L w (L s i)) j)=true
def UsedHyp (M:Machine4):Prop :=
  ∀ q a,(∃ i < 107,∃ t:Tape Symbol,
      M.multiStep (Machine.init []) i=some ⟨some q,t⟩∧t.head=a) ↔
      ∃ q' z,M q a=some (some q',z)
def GoodMachine (M:Machine4):Prop :=
  (∃ q t,M.multiStep (Machine.init []) 107=some ⟨some q,t⟩) ∧
  (∀ q a,M q a=none∨∃ q' z,M q a=some (some q',z)) ∧
  UsedHyp M ∧
  NoRepeatHyp M ∧
  (∀ z∈listed,M≠entry z) ∧
  ¬ FarConclusion M
def fullOK (tb:Table):Bool :=
  (List.finRange 4).all fun q=>(List.finRange 2).all fun a=>(tb.get q a).isSome
theorem far_of_full {M:Machine4} {tb:Table} (hm:Matches M tb) (h:fullOK tb=true) :
    FarConclusion M:=by
  refine ⟨1,1,0,0,fun _ _=>0,fun _ _=>0,fun _ _ _ _=>true,rfl,rfl,rfl,?_⟩
  intro q a s t i j _
  have hq:(tb.get q a).isSome=true :=
    List.all_eq_true.mp (List.all_eq_true.mp h q (List.mem_finRange q)) a (List.mem_finRange a)
  obtain ⟨⟨st,wr,lf⟩,hmv⟩:=Option.isSome_iff_exists.mp hq
  refine ⟨st,wr,if lf then Dir.left else Dir.right,hm q a _ hmv,?_⟩
  cases lf <;> rfl
structure FarData where
  n:ℕ
  m:ℕ
  lc:ℕ
  rc:ℕ
  sb:ℕ
def decodeFar (v:ℕ):FarData :=
  let n:=v % 16+1
  let v1:=v / 16
  let m:=v1 % 64+1
  let v2:=v1 / 64
  let v3:=v2 / n^(2 * n)
  ⟨n,m,v2 % n^(2 * n),v3 % m^(2 * m),v3 / m^(2 * m)⟩
def FarData.L (d:FarData) (s i:ℕ):ℕ:=d.lc / d.n^(2 * i+s) % d.n
def FarData.R (d:FarData) (t j:ℕ):ℕ:=d.rc / d.m^(2 * j+t) % d.m
def FarData.S (d:FarData) (q a i j:ℕ):Bool:=d.sb.testBit (((q * 2+a) * d.n+i) * d.m+j)
def FarData.stepOK (d:FarData) (tb:Table) (q:State) (a:Symbol) (s t i j:ℕ):Bool :=
  !(d.S q.val a.val (d.L s i) (d.R t j)) ||
    match tb.get q a with
    | none=>false
    | some mv =>
      if mv.left then d.S mv.state.val s i (d.R mv.write.val (d.R t j))
      else d.S mv.state.val t (d.L mv.write.val (d.L s i)) j
def FarData.ok (d:FarData) (tb:Table):Bool :=
  Nat.beq (d.L 0 0) 0 && Nat.beq (d.R 0 0) 0 && d.S 0 0 0 0 &&
  (List.finRange 4).all fun q=>(List.finRange 2).all fun a =>
    (List.range 2).all fun s=>(List.range 2).all fun t =>
      (List.range d.n).all fun i=>(List.range d.m).all fun j=>d.stepOK tb q a s t i j
theorem far_of_ok {M:Machine4} {tb:Table} (hm:Matches M tb) {d:FarData}
    (hn:0 < d.n) (hmpos:0 < d.m) (h:d.ok tb=true):FarConclusion M:=by
  simp only [FarData.ok,Bool.and_eq_true] at h
  obtain ⟨⟨⟨hL0,hR0⟩,hS0⟩,hall⟩:=h
  refine ⟨d.n,d.m,⟨0,hn⟩,⟨0,hmpos⟩,fun s i=>⟨d.L s.val i.val,Nat.mod_lt _ hn⟩,
    fun t j=>⟨d.R t.val j.val,Nat.mod_lt _ hmpos⟩,fun q a i j=>d.S q.val a.val i.val j.val,
    Fin.ext (Nat.eq_of_beq_eq_true hL0),Fin.ext (Nat.eq_of_beq_eq_true hR0),hS0,?_⟩
  intro q a s t i j hS
  have hstep:d.stepOK tb q a s.val t.val i.val j.val=true :=
    List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp hall q (List.mem_finRange q)) a (List.mem_finRange a))
      s.val (List.mem_range.mpr s.isLt)) t.val (List.mem_range.mpr t.isLt))
      i.val (List.mem_range.mpr i.isLt)) j.val (List.mem_range.mpr j.isLt)
  have hS':d.S q.val a.val (d.L s.val i.val) (d.R t.val j.val)=true:=hS
  simp only [FarData.stepOK,hS',Bool.not_true,Bool.false_or] at hstep
  cases hget:tb.get q a with
  | none=>simp [hget] at hstep
  | some mv =>
    rw [hget] at hstep
    obtain ⟨st,wr,lf⟩:=mv
    refine ⟨st,wr,if lf then Dir.left else Dir.right,hm q a _ hget,?_⟩
    cases lf <;> simpa using hstep
def farOK (tb:Table) (v:ℕ):Bool:=(decodeFar v).ok tb
theorem far_of_farOK {M:Machine4} {tb:Table} (hm:Matches M tb) {v:ℕ}
    (h:farOK tb v=true):FarConclusion M :=
  far_of_ok hm (Nat.succ_pos _) (Nat.succ_pos _) h
def slotCode:Option Move → ℕ
  | none=>16
  | some m=>4 * m.state.val+2 * m.write.val+(if m.left then 0 else 1)
def slotCmd:Option Move → Option (Option State × Stmt Symbol)
  | none=>none
  | some m=>m.command
theorem entry_slot (z:ℕ) (q:State) (a:Symbol) (o:Option Move)
    (h:z / 17^(2 * q.val+a.val) % 17=slotCode o) :
    entry z q a=slotCmd o:=by
  unfold entry
  dsimp only
  rw [h]
  rcases o with _ | ⟨st,wr,lf⟩
  · rfl
  · fin_cases st <;> fin_cases wr <;> cases lf <;> rfl
def slotsMatch (tb:Table) (z:ℕ):Bool :=
  (List.finRange 4).all fun q=>(List.finRange 2).all fun a =>
    Nat.beq (z / 17^(2 * q.val+a.val) % 17) (slotCode (tb.get q a))
def covers (hist:List HistItem):Bool :=
  (List.range 107).all fun i=>hist.any fun h=>Nat.beq h.step i
def visitedDefined (tb:Table) (hist:List HistItem):Bool :=
  hist.all fun h=>!(Nat.blt h.step 107) || (tb.get h.c.state h.c.head).isSome
def listedOK (tb:Table) (hist:List HistItem):Bool :=
  covers hist && visitedDefined tb hist && listed.any (slotsMatch tb)
theorem listed_contra {M:Machine4} {tb:Table} {hist:List HistItem} (hm:Matches M tb)
    (hG:GoodMachine M) (hv:HistValid M hist) (h:listedOK tb hist=true):False:=by
  simp only [listedOK,Bool.and_eq_true] at h
  obtain ⟨⟨hcov,hvis⟩,hz⟩:=h
  obtain ⟨z,hzmem,hzm⟩:=List.any_eq_true.mp hz
  apply hG.2.2.2.2.1 z hzmem
  funext q a
  have hslot:=List.all_eq_true.mp (List.all_eq_true.mp hzm q (List.mem_finRange q)) a
    (List.mem_finRange a)
  rw [entry_slot z q a (tb.get q a) (Nat.eq_of_beq_eq_true hslot)]
  cases hget:tb.get q a with
  | some mv=>exact hm q a mv hget
  | none =>
    show M q a=none
    rcases hG.2.1 q a with hnone | hsome
    · exact hnone
    · exfalso
      obtain ⟨i,hi,t,hrun,hhead⟩:=(hG.2.2.1 q a).mpr hsome
      obtain ⟨h,hmem,hstep⟩ :=
        List.any_eq_true.mp (List.all_eq_true.mp hcov i (List.mem_range.mpr hi))
      have hstep':h.step=i:=Nat.eq_of_beq_eq_true hstep
      have hrun':=(hv h hmem).2
      rw [hstep',hrun] at hrun'
      have hvd:=List.all_eq_true.mp hvis h hmem
      have hlt:Nat.blt h.step 107=true:=by rw [hstep'];exact Nat.blt_eq.mpr hi
      rw [hlt] at hvd
      simp only [Position.view,Option.some.injEq,Cfg.mk.injEq] at hrun'
      obtain ⟨hq,ht⟩:=hrun'
      have ha:h.c.head=a:=by rw [← hhead,ht]
      rw [← hq,ha,hget] at hvd
      simp at hvd
def leafOK (tb:Table) (hist:List HistItem) (v:ℕ):Bool :=
  if Nat.beq v 0 then listedOK tb hist else farOK tb (v - 1)
theorem leaf_contra {M:Machine4} {tb:Table} {hist:List HistItem} {v:ℕ}
    (hm:Matches M tb) (hG:GoodMachine M) (hv:HistValid M hist)
    (h:leafOK tb hist v=true):False:=by
  unfold leafOK at h
  split at h
  · exact listed_contra hm hG hv h
  · exact hG.2.2.2.2.2 (far_of_farOK hm h)
def holes (tb:Table):Finset Key :=
  Finset.univ.filter fun k=>tb.get k.1 k.2=none
theorem holes_set (tb:Table) (q:State) (a:Symbol) (m:Move) :
    holes (tb.set q a m)=(holes tb).erase (q,a):=by
  ext ⟨q',a'⟩
  simp only [holes,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase]
  by_cases e:(q',a')=(q,a)
  · rcases Prod.mk.inj e with ⟨rfl,rfl⟩
    simp [Table.get_set_self]
  · simp [Table.get_set_ne tb m e,e]
theorem fullOK_of_card {tb:Table} (h:(holes tb).card=0):fullOK tb=true:=by
  rw [Finset.card_eq_zero] at h
  refine List.all_eq_true.mpr fun q _=>List.all_eq_true.mpr fun a _=>?_
  have hn:(q,a)∉holes tb:=by rw [h];exact Finset.notMem_empty _
  simp only [holes,Finset.mem_filter,Finset.mem_univ,true_and] at hn
  exact Option.ne_none_iff_isSome.mp hn
def moves16:List Move :=
  [⟨0,0,false⟩,⟨0,0,true⟩,⟨0,1,false⟩,⟨0,1,true⟩,
   ⟨1,0,false⟩,⟨1,0,true⟩,⟨1,1,false⟩,⟨1,1,true⟩,
   ⟨2,0,false⟩,⟨2,0,true⟩,⟨2,1,false⟩,⟨2,1,true⟩,
   ⟨3,0,false⟩,⟨3,0,true⟩,⟨3,1,false⟩,⟨3,1,true⟩]
theorem mem_moves16 (m:Move):m∈moves16:=by
  obtain ⟨q,a,d⟩:=m
  fin_cases q <;> fin_cases a <;> cases d <;> simp [moves16]
inductive StepResult where
  | rep
  | done (cur:HistItem) (prev:List HistItem)
  | missing (q:State) (a:Symbol) (rem:ℕ) (cur:HistItem) (prev:List HistItem)
def forceNat {α:Type} (n:ℕ) (f:ℕ → α):α :=
  match n with
  | 0=>f 0
  | k+1=>f (k+1)
theorem forceNat_eq {α:Type} (n:ℕ) (f:ℕ → α):forceNat n f=f n:=by
  cases n <;> rfl
def limitedStep (stop:ℕ) (tb:Table):ℕ → HistItem → List HistItem → StepResult
  | 0,cur,prev=>.done cur prev
  | rem+1,cur,prev =>
    match tb.get cur.c.state cur.c.head with
    | none=>.missing cur.c.state cur.c.head (rem+1) cur prev
    | some m =>
      forceNat (cur.step+1) fun nstep =>
      forceNat (if m.left then cur.pos - 1 else cur.pos+1) fun npos =>
        if Nat.beq nstep stop && findRep tb ⟨nstep,npos,cur.c.move m⟩ (cur :: prev) then
          .rep
        else
          limitedStep stop tb rem ⟨nstep,npos,cur.c.move m⟩ (cur :: prev)
theorem limitedStep_sound (stop:ℕ) {M:Machine4} {tb:Table} (hm:Matches M tb)
    (hG:GoodMachine M) {rem:ℕ} {cur:HistItem} {prev:List HistItem}
    (hsum:cur.step+rem=107) (hv:HistValid M (cur :: prev)) :
    match limitedStep stop tb rem cur prev with
    | .rep=>False
    | .done cur' prev'=>HistValid M (cur' :: prev')
    | .missing q a rem' cur' prev' =>
      tb.get q a=none∧cur'.c.state=q∧cur'.c.head=a ∧
      cur'.step+rem'=107∧0 < rem'∧HistValid M (cur' :: prev'):=by
  induction rem generalizing cur prev with
  | zero=>simpa [limitedStep] using hv
  | succ rem ih =>
    unfold limitedStep
    cases ht:tb.get cur.c.state cur.c.head with
    | none =>
      exact ⟨ht,rfl,rfl,hsum,Nat.succ_pos _,hv⟩
    | some m =>
      simp only [ht,forceNat_eq]
      have ⟨_,hcur_run⟩:=hv cur (List.mem_cons_self ..)
      let ncur:HistItem:=⟨cur.step+1,if m.left then cur.pos - 1 else cur.pos+1,cur.c.move m⟩
      have hncur_run:M.multiStep (Machine.init []) (cur.step+1)=some ncur.c.view:=by
        rw [Machine.multiStep_succ,hcur_run]
        exact step_move hm cur.c m ht
      have hnv:HistValid M (ncur :: cur :: prev):=by
        intro h hh
        rcases List.mem_cons.mp hh with rfl | hh'
        · exact ⟨by dsimp [ncur];omega,hncur_run⟩
        · exact hv h hh'
      by_cases hrep:(Nat.beq (cur.step+1) stop && findRep tb ncur (cur :: prev))=true
      · rw [if_pos hrep]
        simp only [Bool.and_eq_true] at hrep
        exact findRepAux_sound hm hG.2.2.2.1 (by dsimp [ncur];omega) hv hrep.2
      · rw [if_neg hrep]
        exact ih (by dsimp [ncur];omega) hnv
def nib (s:ℕ):ℕ × ℕ :=
  if Nat.blt (s % 16) 15 then (s % 16,s / 16) else (s / 16 % 256,s / 4096)
def big (s:ℕ):ℕ × ℕ :=
  (s / 256 % 16^(s % 256),s / 256 / 16^(s % 256))
def checkMoves (f:Move → ℕ → Option ℕ):List Move → ℕ → Option ℕ
  | [],s=>some s
  | m :: ms,s =>
    match f m s with
    | none=>none
    | some s'=>checkMoves f ms s'
theorem checkMoves_each {f:Move → ℕ → Option ℕ} {ms:List Move}
    {a b:ℕ} (h:checkMoves f ms a=some b) {m:Move} (hm:m∈ms) :
    ∃ x y,f m x=some y:=by
  induction ms generalizing a with
  | nil=>simp at hm
  | cons head tail ih =>
    unfold checkMoves at h
    cases hh:f head a with
    | none=>simp [hh] at h
    | some mid =>
      simp only [hh] at h
      rcases List.mem_cons.mp hm with rfl | ht
      · exact ⟨a,mid,hh⟩
      · exact ih h ht
def gtree:ℕ → Table → ℕ → HistItem → List HistItem → ℕ → Option ℕ
  | 0,_,_,_,_,_=>none
  | f+1,tb,rem,cur,prev,s0 =>
    forceNat s0 fun s =>
    forceNat (cur.step+(nib s).1) fun stop =>
      match limitedStep stop tb rem cur prev with
      | .rep=>some (nib s).2
      | .done cur' prev' =>
        if leafOK tb (cur' :: prev') (big (nib s).2).1 then some (big (nib s).2).2 else none
      | .missing q a rem' cur' prev' =>
        if Nat.beq f 0 then some (nib s).2
        else checkMoves (fun m s'=>gtree f (tb.set q a m) rem' cur' prev' s') moves16 (nib s).2
theorem gtree_sound {f:ℕ} {tb:Table} {rem:ℕ} {cur:HistItem} {prev:List HistItem}
    {s s':ℕ} (hCount:(holes tb).card ≤ f) (hCheck:gtree f tb rem cur prev s=some s') :
    ∀ M:Machine4,GoodMachine M → Matches M tb → cur.step+rem=107 →
      HistValid M (cur :: prev) → False:=by
  induction f generalizing tb rem cur prev s s' with
  | zero=>simp [gtree] at hCheck
  | succ f ih =>
    intro M hG hm hsum hv
    unfold gtree at hCheck
    simp only [forceNat_eq] at hCheck
    have hstep:=limitedStep_sound (cur.step+(nib s).1) hm hG hsum hv
    split at hCheck
    · rename_i hsl
      rw [hsl] at hstep
      exact hstep
    · rename_i cur' prev' hsl
      rw [hsl] at hstep
      split at hCheck
      · rename_i hleaf
        exact leaf_contra hm hG hstep hleaf
      · simp at hCheck
    · rename_i q a rem' cur' prev' hsl
      rw [hsl] at hstep
      obtain ⟨hnone,hq_eq,ha_eq,hsum',_,hv'⟩:=hstep
      have hcur'_run:=(hv' cur' (List.mem_cons_self ..)).2
      have hM_def:∃ q' z,M q a=some (some q',z):=by
        rcases hG.2.1 q a with hMnone | hMsome
        · have hnone_next:M.multiStep (Machine.init []) (cur'.step+1)=none:=by
            rw [Machine.multiStep_succ,hcur'_run]
            simp [Machine.step,Position.view,hq_eq,ha_eq,hMnone]
          have h107:=Machine.multiStep_eq_none_mono hnone_next (by omega:cur'.step+1 ≤ 107)
          obtain ⟨q0,t0,hrun107⟩:=hG.1
          rw [h107] at hrun107
          contradiction
        · exact hMsome
      obtain ⟨q',⟨w,d⟩,hMqa⟩:=hM_def
      let m:Move:=⟨q',w,match d with | .left=>true | .right=>false⟩
      have hm_cmd:M q a=m.command:=by
        cases d <;> simpa [m,Move.command] using hMqa
      have hmem_hole:(q,a)∈holes tb:=by simp [holes,hnone]
      split at hCheck
      · rename_i h0
        have h0':f=0:=Nat.eq_of_beq_eq_true h0
        have hcard:(holes (tb.set q a m)).card=0:=by
          rw [holes_set,Finset.card_erase_of_mem hmem_hole]
          omega
        exact hG.2.2.2.2.2 (far_of_full (matches_set hm hm_cmd) (fullOK_of_card hcard))
      · obtain ⟨x,y,hxy⟩:=checkMoves_each hCheck (mem_moves16 m)
        have hcard_next:(holes (tb.set q a m)).card ≤ f:=by
          rw [holes_set,Finset.card_erase_of_mem hmem_hole]
          omega
        exact ih hcard_next hxy M hG (matches_set hm hm_cmd) hsum' hv'
def A0:Move:=⟨1,0,false⟩
def B0:Move:=⟨2,1,true⟩
def rootTable (c0:Move):Table:=((Table.empty.set 0 0 A0).set 1 0 B0).set 2 0 c0
def h0:HistItem:=⟨0,128,startPos⟩
def h1:HistItem:=⟨1,129,startPos.move A0⟩
def h2:HistItem:=⟨2,128,(startPos.move A0).move B0⟩
theorem root_matches {M:Machine4} {c0:Move} (hA:M 0 0=A0.command)
    (hB:M 1 0=B0.command) (hC:M 2 0=c0.command):Matches M (rootTable c0):=by
  intro q a m h
  fin_cases q <;> fin_cases a <;>
    simp [rootTable,Table.set,Table.empty,Table.get] at h <;> subst h <;> assumption
theorem root_hist {M:Machine4} {c0:Move} (hm:Matches M (rootTable c0)) :
    HistValid M [h2,h1,h0]:=by
  have hrun1:M.multiStep (Machine.init []) 1=some h1.c.view:=by
    rw [Machine.multiStep_one]
    exact step_move hm startPos A0 rfl
  have hrun2:M.multiStep (Machine.init []) (1+1)=some h2.c.view:=by
    rw [Machine.multiStep_succ,hrun1]
    exact step_move hm (startPos.move A0) B0 rfl
  intro h hh
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl | rfl | rfl
  · exact ⟨by decide,hrun2⟩
  · exact ⟨by decide,hrun1⟩
  · exact ⟨by decide,rfl⟩
theorem root_holes (c0:Move):(holes (rootTable c0)).card ≤ 5:=by
  obtain ⟨q,a,d⟩:=c0
  fin_cases q <;> fin_cases a <;> cases d <;> decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem root_10L:gtree 5 (rootTable ⟨1,0,true⟩) 105 h2 [h1,h0]
    0x1=some 0:=by
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem root_10R:gtree 5 (rootTable ⟨1,0,false⟩) 105 h2 [h1,h0]
    0x122321162132313112010021222122216112111021318173335311000001111731020141122120112221222101121110101122212221412163837311608001121110114b411221211201003139312221a11211103223213415f471b131110000011100011231011221201130312221311211101021333122212424416151114060011211101121214db47c744210b03434141000001211117f24111120100411163838181608001163622321311010102163612221311211101111210200202101131210110001222101121110011213c31020121121120212921222101121110210001323101121120212021222101121110210000033300110101011312101122212221003003030011010101121110022232122133325112030011376232431101010212212221911211102122122263112111051112123204035111242011260202301151210212212221011211102122122250112111001212212225212148027c744210b033ebc78110803a1110000011211101253312121812e48ac405ab90310f00000051321222221101010251221222521121110348027c744210b0321222148027c744210b01101010333ebc781108032123213ebc7811080110101033433112f13141848a6405ab90310e000000111403212321011010100102122202110121030321222101101010012212220211211100224419d5d5407db90040f01a121418d4d5407df90040e000010133122243412f10ff1218148695b944210b000010311211102515c64684a4a1c180a00414223433111204002414412223311211102121712c6aacc07ab90310f033ebc7811080331510000011414320403111224201414412223011211101053888130f653c30000051611222211101010e2424e0493944030b013ffc7811080154150202021111222814121110548027c744210b047123ffc78110802148027c744210b0b43f3f978210b0100000300035277454611310000013100000100000003030010112220111013100202000100010010020002021111222014121110011254400001018c0d5547df90040e0121205143020220111121035133122250112111040430202101111210010302320311113104043020210111131001331222031121110444400001410101001113334f108a4030b043020210111131024334f108a4030b043020210111121020124319c1d555fdb90040f000021018c0d5547df90040e01a1101221222433000021010101100020030301110101011211101011111222119141721111120120412112221111010101311112221111211101323121111222111121110112010112221111312101011112221111211100112111011111222121112221b11113234802d7944210b0515544cc07df90040f01202001121110265112221111211106121122251110101012111122241112111023ffc780208011122221112111032a111222111121110311f51245771848a6405ab90310e08c895407de90310e01506001c895407df90310d01201112223111211100101122201110121020111222111121110211112220111211100112111012221123a3121586110000011353485293944030b0296864fc48210b05a61100000485293944030b0434485293944030b01485293944030b03ffc780208021485293944030b010000015652208ac405ab90310f012208ae4056b90310f01a41400000485293944030b0545485293944030b01485293944030b03ffc780208021485293944030b01000001485293944030b04a6485293944030b0120f311485293944030b0100000485293944030b0434485293944030b01485293944030b0131485293944030b01000001485293944030b04485293944030b04485293944030b01485293944030b01a1485293944030b0100000485293944030b0045485293944030b01485293944030b0021485293944030b010000000001015001102220485293944030b0034485293944030b01485293944030b0021485293944030b010000010300005001102020011114adb7c744210b034e0493944030b014e0493944030b04e0493944030b012e88ac407ab90310f027f69137e1de9f8813120027f69137e1dd33081312000211112222111010101111122281112111061411222911121110124b2b93944030b0131121221110101022111010345298944c210b0000a111408ac6afab90310e02a05066090210b02010000122291112111010142423242d4e0493944030b051010101122212227111211101121485293944030b0a13ffc78020801c27111b2c18011485293944030b02675c3f978210b02485293944030b01675c3f834210b011485293944030b011020202212012114adb7c744210b04b4a1110000021111242211101010111112229111211101111122241112111012224529d7944210b011121110d17c7442109032bc781107038111101001000000000100000282aac627ab90310f058b2269658210b0321ba73ceb9b5c48864411201100001010020230100101000002543808ae625ab90310e01ba73ceb9b5c4886441120110400121a4aa4030a01121a4aa4030a01a1121a4aa4030a01121a4aa4030a03121a4aa4030a03000001c1cddc8fdd90040f02c2a11101000010112222111011100000122291112111001011222011121110122221118ac6efab90310c01210101011200100201100000888cd17fd90310d05138869388210b0221889dd17dd90310d01031301010122211102111010101522888cd17fd90310d01889dd17dd90310d0123130121a4aa4030a01d8592442109011121a4aa4030a011121a4aa4030a02d85938821090201010cd4cd57f590040d02c2a11100a100101122221110111011111222911121110111112224111211101222d1e8aa4210901112111001121110=some 0:=by
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem root_11L:gtree 5 (rootTable ⟨1,1,true⟩) 105 h2 [h1,h0]
    0x1=some 0:=by
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem root_11R:gtree 5 (rootTable ⟨1,1,false⟩) 105 h2 [h1,h0]
    0x12111131724442322aacac407ab90310f000000121116161112301001227143411143010011123131d00002322aaa800886c06c007ab9283218042aa2000884006c047ab92832180220112751000111432aa2000884006e847ab928321801200111121514db47c744210b0444d1a4db47c744210b00000021414e1b00744210b026241640000011751cdddcc07dd90310f044412f361010102121428217f13ffc7811080440600321314db47c744210b03534153000001121710000414752220111520000e0c133b0800083c0f380ebab9014180121010161411213ffc7811080254531318f00000121112bfc7811080121112301001122111525111340100113810f816f0000101c6e3101122210001011125f110011111214162423134000001111421261123060021214212618440600541114323617360600113111011115155157511010106716115553551011102444131111421111201003151c114211112010010606110011100212010000154b13110111010121112111112301001418171732320000014121911111130100115151111311189d8cc07fd90310e015111120100121110111111101001010100000000022010300121211100012001616123111123010011515515d53101010111115351211311101111155595113111014341311181810311111101001110111121211626244413110101015111515111120100166614341311211101111212220000101131210112221000101121110011151100011111713011110192444101000000101116161111101001029143411141010011111121d00001419282201127710001114181200111210000501131110251311000000151110020214341110011204202725241402121000001434131101110020262728113ca66e41f7ae87a0c488dc96c8151d00018101311100011112112032023345413542cae468221203430100511c7bc92f592d830813120101b18100011112112011311100011111111012101121210001112321101121000000313111011111000101131110111110007011311101420262420100212100202121211100311002026212616001810102025323911001710111212100011111211011100323a2127553574183000011687454731101010262211317816a010051591474b331211102141212a000074183383011260000301151310292211017016eb1b0515910000001211100131352122543471143000021217252514100000262214347311a111051713272c13ffc78110801305002315148027c744210b03433161000004121250000711532820123221000701151110101632441875413000006142132322110101064261151541561bf1e091521333824121110448027c744210b043131486900744210b0148027c744210b0136f000004446233666a118848a6405ab90310e00000014100200100001003030010213230211013100020110100100010001521333024121110053c35173233300000719111212111010105474611df124e1b5b944030b0350202031111111e1a1211104480de0744210b06b111486900744210b01480de0744210b031df000002627292a4a10f1161000001410000010000300303001011121011101510040461010030023203111111101a121110052564155511700000156551555551181110818111118141211106486900744210b060ff1a131486900744210b01486900744210b000010444a1a24f6660ff158101010341000001050115020201030015000011511101023121112121110101023111111151112111091b18c811480de0744210b0110101028284ab6c6813c848e6405ab90310e0000001c13121103110110101001011121011101210b1d1000110110101031111111011121110061686c6a54581a10000031223444616100000212172624161000008186344463610101041412282c110f120400121a1346393944030b03533151000001191b300006161522201512000006061912101053888110f7235300000617112222111010105252414127650202021111222b17121110448027c744210b0581217148027c744210b0b43f3f978210b017f000003534287757b1131000001310000010000000303001011222011101410020201210060022202111122201712111001153ab0000501361680618300002011112105660ff110150156a160817310000001211100000053500100100001030454031111610008011310010081800173147403312111042b9000011806460014132c04000886806aa27ab9283218069000010311f125902220182230000511140a29114b5a6d8eee8f1acb61f0967da852240b168018422100050116111020020043401140102000000252014121210002214340311011100000027201c0888d51555407df928321501010108132000010816161000000343016101010418130ff00001050ff1d510121010121111c152444675c0001012111515111230100186514341311a0110111331c1a00007887bc4d05a249476587e1a2c04151d008d3933f4377841879e537d7c1428421d0d3933f437784187a426c53c0628421d02eea800884006c047ab9283218021011222100010114b6295693ac4e563c1312011002111212114341113401003141725241420000041451434131161110212162728188afd3978210b0240800331314e0493944030b034318f152000003141411000111442120121221000101141110101111163112242632200000121112121112301002221121211124010012211132311123010011361101111131416242a1220000011111212111230100212162126162408001511153239112307001131110121211540088c8c0440007fd9283218024210ff171c22fc1cf16f1e214f170111bf131144b3112f9c058a1314aabec411201f9c058a1314aabec411200311141210ff1310101004042080c08794401037e248fc80d514fc7e2083c6105e306203a5fc0559ab30543e010012f3100312f303010112131110131000001111f10e3ed1ba57c10308131101500100000011111540088c8c0cc0c07fd9283218014101110012111211111330100111111113134050101412191111113a14011212111111111111111271101012101111111014010101171010707210100001111111107110014147311b31730900112121111511534140142128111111111151112111012121111511514140301011210101012106000011115111011100117121321111330100110ff1216211111315488cc0ffd90310f014011323111111112221111211101012102111111014020101222010101210100001222111101110011111110011224200110000010111212111110100202112121111401001201113231111101001117887bc4d05a2de4f1944b0da884151d01b11000111114140028fccc283ebfd90141702120110111024244db47c744210b0121f14db47c744210b06465131000001424c444813b0000023217616910f1d3000024246434c1136080023211727111230200519123732ec8ae405ab90310f011cc89dc07dd90310f082040013a12d20000613916f222010fe8f0002830cc1416bfd90141702e8ec002830cc1416bfd90141700101ece0002838cc1416bfd9014170031ecec00283ccc3c1ebfd9014170424022224000a1134262001212212121924251330000023217212911330000212132129113305002321152511123020021213323c48a6405ab90310e011330500114111011731af3719396a380b00b10ff1112118f1110101074b46114f1da4d745fb7861f42d0411205728203111111111f14121110a480de0744210b02246b281815060028222224410fb0ff1815060014100000100000003030010111210111013100404610100007282031111111014121110055571cdddcc07dd90310f01559a13d000073711131a111010105655115195157c170838111117141211103486900744210b038486900744210b06122129b082fdd7dd0030b000242a3ffc7802080a8448b7118c0600161000001000010030300301112101110131003001101001000100a331111101412111002312111211cf1110101023111111115f1112111031111912f1d1d1211102a210fb224710f6b1915060016141111011011121110010111210111012103111100101012111031111111011121110046481d4cccc07fd90040f026218110f0ff000094961868717700000484c7d6605c90f7efc962d00512016112f13fb9408486422a51179060064662c6aacc07ab90310f094211179082fdd7dd0030b0005255557c97d14802d7944210b013c012f00727414441331611101727418885711611107476002d5117900000000120201000222054560002111790000000002220110020200260ff11518f2b1a12111061b1122213f1110101012f94b5f513578030b01dc89cc07dd90310f08512f8413ffc78020801db79a0b0c5a81a2a13b77bce7c151d0404021111222e11121110248027c744210b0b119b281812111037311f87a11fc712f1848a6405ab90310e01911f019f001c895407df90310d0120111022011121110010112220111012102001100201012111021111222011121110023231125271310101022422122251114111043ffc7802080448027c744210b048027c744210b0942111182fdd7dd0030b0082fdd7dd0030b01032343ffc7802080482fdd3978030b097771848a6405ab90310e01848a6405ab90310e082fdd7dd0030b00d00113242210225111401100201122201310121040400002111100010242212220111411100121110123a3121624270000011353123611123010011646113111123010031111230000101620204022011040103611123012001111133111123010021111323421101010111115331211371106141133392213111013414113132221010103222101041030111232120100001333121131110101424237531d113f09010112221733121139110127471131121133130311211300401131121131130130121115351112301002111135382210101011111333121131110111113336211311101333121131110143411123000012321112311000101132302110111000001333121131110010113330221311101323222141210110101232111230110010113230221011101111133312113111011111333021131110133312113111001111324242934050011111125311101010113f181a45451ce1df150a1611111f556112111011143531428670500111143531448695b944030b048695b944030b0d7050047975151969600000747401053500429554540123204002121723200000e606401446f16fc16f00202640001017282001111324242934050021111121311101010111114446311691101cf1a11111b1112111011b1b11111211101010131111111111101010111010390002121723201000071010111013101011113243ffc78110804293ffc781108040500531310f4872121000001a1614482fdd3978210b04311617f182fdd7dd0210b007343649771417080014e1b5b944030b0148695b944030b048695b944030b048695b944030b0348695b944030b0421448695b944030b01108d440fdf90310f048695b944030b01108d440fdf90310f0011e18121f348695b944030b0421127f3df11108d540fd790310f0017191ea5234114713fc13f0660104311403333b3f0e280ebab90141800042d211403333b3f0e280ebab9014180a5a020000113f0040141ef818020464193e321210000021111131711101010414171e111f1110101013f18111119111211101111a171211105252212100003000429001500000074a250e0680210b0321211000000000606401400c00000064b3b18170800810ff8747453d300000923221210100001011121311101110000071213111013100101111101112111011213111714100000308642d2015000000945221210313000001088471408180000064d271717383061217a663fff8110702220000092322121000100101112131110111001017121311101010010111115111211101111a1712111001223215164440ff00010112221536151150110117471131111450100311114500001016404060210112221036151150110022231151111600100121221454131101110131321313424101010618111114111010101312111119161010103cddccc07fd90310e031df1cddccc07fd90310e011141cddccc07fd90310e0000004e0493944030b016112124111010103232111111160a0101000011011110021201212210001011011101011111241415711611931b035121150111159b1811b1110110111112111111191413111012111111111131110211111116111311101211112226111411101110111111111111110111014341311511102525325342c45050043d352842121000002122a6564414a1afe5013536294813ffc7802080170800546e671719696000005174745060307542e554540000000042121723206126a6964814a16fe16f01030600481d54cd57d790040d01728200353178219b3ffc78020804000002111112131110101031315c2139810101011f1811111b11121110110ff10ff11111211101010151c1111111110101011101030000811408d548fdf90310f0102020100001101015121110102723312f53423ffc781108025050052521588d4407df90310f0551430f110101021221e5544147818012221511611121110d54cc07df90040d01517c949c8584414c510f6066d54cd47df90040d00d54cd47df90040d003091af42d54cd47df90040d021efa5a02612610016f4d54cd47df90040d0141af818020484153c38188afd3978030b016070021111131611101010414111c11af15121110a161111151112111011110ff1711b11111121110111211104272618d5407df90310c015000042a281a250e0680030b0141600010111213111011100000117121f151211100101111101112111011213111512106000042a28116c7f2ea8030b0140610010111213111011100101117114f15121110010111115111211101111511121110021211485293944030b0142485293944030b0485293944030b01485293944030b0485293944030b00485293944030b0001111122521110101010ff171b4d816f1c1ef3130111112454511911105b2016c801d31ac8b640010258efc331f01121122f1112af28f1485293944030b030f028f001717b6396b578030b0131c21200000a2120101266ac432254a0e702b7d1401954ff0142a10b468edc0ab10443205cba108ad2c4e7c434d87a14173ab902421000c112a19bc651209597fbf9b2439b6beb51de0d364c0d85edd45fc3535015cba108ad2c4e7c434d87a14173ab9024210730f401202050031005cba108ad2c4e7c43506c054173ab902421022200020020222802200b3b0d1406bab901418016d364016c8334aa1d369b20d51ab90242100116d364016c8334aa1d91e8b0d51ab90242103230020235005b2016c801d31ace6856c90258efc331f011032520011114adb7c744210b01424e0493944030b04e0493944030b012e88ac407ab90310f027f69137e1de9f881312003280a200b330c0006bab90141800021111222211101010111112448311581100ff1711222911121110128181121221110101022111010345298944c210b00003161408ac6afab90310e02220100204202216141210101211485293944030b01468f64fd44210b0485293944030b011485293944030b030485293944030b0005313355731580000018151246789cf978210b08311512f1675c43dd0210b00131335473ffc7802080118305001113121911811a316f1801914e0493944030b013111088cc07fd90310f02485293944030b0811485293944030b0331301410151020011013130036311089cc0fdd90310f0151865401010113138121a11411a10035314adb7c744210b047431610000021111242211101010313142722161010108151122241112111012224529d7944210b014121110d17c744210903433141101001000010000100000282aac627ab90310f058b2269658210b0831ba73ceb9b5c4886441120610000101010600010031300000358b2269658210b08808ae625ab90310e011630500121a4aa4030a01121a4aa4030a04a212121a4aa4030a03c3000001c1cddc8fdd90040f0210f2316101000010112222111011100000422221610101001011222011121110122221118ac6efab90310c01310101001020110300100000888cd17fd90310d052231889dd17dd90310d080313010101200001100100101035138869388210b02888cd17fd90310d01183353011d19121a4aa4030a014121a4aa4030a0919000003ffeef75dd90040e02923161000100101122221110111001014222216171310010112224111211101222d1e8aa42109014121110021123a30000343312140113531000111332140100002444303310140101016161113301101020143411133014011133184810001113311101101111100011133311021110000401111210111110001011371106141100000013111001021434111330100212172524143400000000143413113111001016272811408d548fdf90310f03308003510145298944c210b03433133300003111212100003031111101014242000010114f5931011222100010113911010000110110113313010101012111330110112010152511133011011331301211100011133313021110000303111310111110001011311101111100060113111012121624231334000000011212111330100010162126163308001010153239113307001131110100001100111336160010100100011110100000150010113111001011000000131110244433311161010101011111332110000010003033101601010101111113313000001010111330160151511133511010101031111336160010100103031110101111103512113111011111000001131110143413113111011133212011223200002027171101122210001011371101000024442020101101010151511123011010601434131130110111231787100011123111011022231000111231110121221000101131110120201434111231110000072524142014104140143413113111020206272812f2d4d495548f10411102c181020000c88cd57fd90310d034310f12201310215154000020211111011101111100002242202000110101012121112301102020121211123011012010132311123011011321111000101131110110111110000624281820141010101212111231110202062126162c181015010532391129171011311101000041e3062001037e248fc80d514fc7e2083e68d00879443a5fc0559ab30543b010012f31722803333b3f0f3c0ebab9014180410f400000110131110111000001101e0153313000001111c08ccd57fd90310e0141311101386caa4030a024210f1222121010101011111232110000011012120101101010101111113a13000001111111130110121211123711010107011b317b494000001101712101110101011115115331300000111151113111042128112816101101010211112301200000120221212111010101021111130130000012221111311101323111231110113111010=some 0:=by
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem root_20L:gtree 5 (rootTable ⟨2,0,true⟩) 105 h2 [h1,h0]
    0x1=some 0:=by
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem root_20R:gtree 5 (rootTable ⟨2,0,false⟩) 105 h2 [h1,h0]
    0x12232121211621321112f122010011785511822200000122212221211211101110010211010021201122212221211011101011222122211212121245210101011122212221011111101110114198d80407fa90310f04112111333121225210101011333122219112111010061121101210100132312120001012101133312221011011100211163812211112301005388814e0493944030b0623530000016371222121151110160ff11222b1c12111012122485293944030b0417f8346e9c744210b01485293944030b04c212000002110301021111332120110371222121131110101122212221485293944030b049c65df978210b04346e9c744210b0131c1485293944030b010000011211101200012121400000101104412221a1140110110061121131310100211485293944030b001ffb485293944030b01485293944030b00e111000001210000121210862821011044122218113811001303122110100112021292122212110111021212100010211012211200404010000100000012021222121121110110160e8b9b0030b0010211012111401210112221222102021212402111110111222122210111111011100222341212121167416132020011484212742101010121221222541121110202500210012100001126321204010121021221222121101110212212225411011100121221222212113211312202003112122122200111111011101413212123124212133122040023122122232112111013120212130100242013122122232110111010212252b1414121200000616a22121321010102420ff1c1c181b606df978210b008000616a1222531101110454812121221010101213485c8b144210b03914867ef144210b01a131300000717912121111010101220100021210213121030371212122101010010012220011311100111b234e0493944030b0654e0493944030b023000001611212819951416222000001a121421261210101010100510100000202010121421201010121010212212223485df7944210b033121212190001031321212211101010112111011010000000131001001002212030111210111015310010110fd6c39944868716fd23bb34a56a7cda84324013001001222031101110050012120201112101210000101a000010130010302120021110101313312220011211102020002100121204020a1f72bc0d97328a822120001212020111210201243140c6de2dfc5bd61967d85117012120201cdda8e3165520f8570b8d68ca0e3e767bc84adc8c11c532f01a1101221222403d121202001011061321212010101110110122122200111111011101011111222121110010102111110612011122212111001117f191055868716fd23bb357995386304324001d5d55dfdb90040e0021a111421d5d55dfdb90040e0201101110111112221a1111621485c8b144210b03b60573178210b02202001112221211101112221211111101110111112124121010101111222311131111222311111110111011100100121010102020111222101112221211111100011122231111111011111101110122211211243131123040011111212311101010161411313113301001111122231113111021213111212212131112040010112031311110400102012120101012104000012223111011100323a416121b100000131351212214101010112127164121211110101011100000101010102020101021212014101210101211282131133040021111212513101010111112223111311101111122231113111012223111111112223111111101110242451317383a07001212212223111411101122272741222111161110111211101212412110102031311330410000012123131110101010113131133313000001222311131110212131133242011010202131126041001011212512101110111112223111311101111122231113111012223111311101011122321212101101010112221222181111110110001121101112120211103a102111111010011102021212101121210112221222101111110022236021711100000121221222701111110140321212101101010212717d321210110101000000100000003030110020022101110202010122122200111111010111112221211111101111122212111222121111110201112223111111101111110122211010010000000001000004584a944c210b05a250e0680210b0121a217ec680210b0110000101002423010010100000252145850464c210b01a217ec680210b011040012ca944c210a0131c1121a4aa4030a01121a4aa4030a032a006090210a03011111101110=some 0:=by
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem root_21L:gtree 5 (rootTable ⟨2,1,true⟩) 105 h2 [h1,h0]
    0x1=some 0:=by
  decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem root_21R:gtree 5 (rootTable ⟨2,1,false⟩) 105 h2 [h1,h0]
    0x12111152113172325248695b944030b02200000112251155148695b944030b0122010012111152148695b944030b01310100131d2325000002a8c806c7ab90310f0220112051155101002a8c806c7ab90310f012001111321221d10ff111f3ffc78020804e0e8b144210b0522000004115532324ae6e0744030b04210101012101010000000222011152e2c20401012101016141198d80407fa90310f0198d80407f650310f01113141318210f23000001110181480b07744030b0480b07744030b0111af1110130016fe1cf82220001114f81010222122210111011001111122252141111585220000011101112225b111111011101111171111114e1b5b944030b08a1418222205030115241161148695b944030b01125130111711111312101001d36dfe8ffc1ff3204112086141802020020011d36dfe8ffc1ff3204112024116110110010001313117111a38121227210101011222122219112111013131101101210100123212120001012101122212221011011100111161621266110101015111181111330100a161122211f641211101311116111123010021315116111138010022521070011001113321201000012221011311101011212118212112010011214e0f9c744210b02a23611010101111122216112111011111222761121110122211111a681c61680c00112111010111102121110100010011401010181201016100115111014011111222741110110110101111010111513010151101131310100101014a98c4f6eb04ff6bb0684d1c04c788517230c1ef184e07560443307978688522453a135f5773342f7958c332103010f1113b71dd1f3008241713ed408d7984f68ce6e0d23ae0afc527a5c6764f0d8363f015cd0d88b2de4e7c434d87a14173ab902421093cf4012110000202114f862821010000122210113811001112152120601311102513112220041011101311116110100112021b181161101001130202021100171221120102012125131111100000122210112111010e0c116015cd0d88b2de4e7c43507323c173ab90242101211140121011212118210100211011214e0b680a4210b02a206013111011111222101101110111112227011011101222111110001001000000110000122210111111011100323a21b1212a646a661320000114842128431010102322118163162313051591222344121110212064600010038301126321204010131029221181031600100515912223441011100131352252212a61d11f64122000032322122263112111012120610000100282012322122203110111010151421212414951b14322000002212242724221010101010051b100000222015122427202010121010212737b4411f4511800000717a22121321010107b7e11815815011f180a1aa1222a3c1011107279117855220000018347a00744030b0881242222cddccc07fd90310e00001014485c8b144210b04b14141313000008189121211110101022000000000113330300100021210215131000001181001033130010012220001311100111e214e1b5b944030b010f54e1b5b944030b024000001711212a16e81417232000001c161721271310101010160810100000232010161721201010131010222341b551134000012422122253114111031311252913101010313312425221010102524485df7944210b04485df7944210b0148695b944210b0151313000004142121221110101021202001b501133202012322122200113111010103004404001001600010022120301112100000118100150010001001222030101110020011780000542201030333373c000e2806bab9014180001242020021af210130300000001321000010302120031110103330118100102313061631222000121110202000000013110702220182234110fb00100168018422122203110111028132124202015121025200200100001221000714212120101011100322122200112111010020010700121104012101012111154119119f42422223ffc780208000010119221222141120110121111561312101001c1a0282020002eea840880006c047ab92832180210112221222101102eea840880006ec47ab9283218011002111324221211193171220100211a1212513101010212212221411211101010111001010021201212212221411011101011111222131110111222131116110611011111222131110111222131111110111012221114e1b5b944030b0121f151364e1b5b944030b0424f000001215a11111101415a111111013001d4c8cc0ffd90310f0154c8cc0ffd90310f00ff52221111107101022212221111101100111011110412111010001113242001000010111112221311101101111122213111011012221101210011111111101110101292de3d411be3b01f3525bc7a8a22ed4206fc84ed92853f88e7daab10543b0120a1114215cb6e3cc44be0837d1d8061702011011102424d46471494713aa52200000122224123a51220600202806869713100001202613900000222010fccc80d57fd90310e02ccc80d57fd90310e0b5fd076a8210b013103010020022224123a0100262001212212227311212212229311101101110112221211118119152020021b11156485c8b144210b04220000012111162131220200641285164142828421010101746612225411211109098612a76121080010213272040101210670661222541101110081811212e181010101111222d1110111122213f111111101110221221222485df7944210b011121110221222511122221222711111110111014040000000144303000600121010102020404001d5001442020112220008412a58167060000111222d111111104044122251113111011111011102232123a324241219000001135311521214201001117480de0744030b06111211112010021184e11421111201001120000202410103022011070110210142012001111116213112010021114212152101010111112221311071106141122210f15f2bfc78020801011102222111111212111101010212122221711010101010011821010221201000012221311011101014242121230ff31dcc8cc07fd90310f00a0101122212221b114a110122480de0744030b02118113110515072480de0744030b02212612480de0744030b0604050113112008019f113f11154c8cc0ffd90310f09154c8cc0ffd90310f0010101401211118211ff13201002111c29215310101011111222131131110111112226911311101222100011111112227c111111011101162151220000118212122110001010212102101110000012221311011100101122200013111022221621312101101011821212201100101020210210111011111222131131110111112220011311101222112d08aa4210a011311100111121633212304001111121231110101018151198d84407fb90310f02bbc781108048695b944030b0341130ff1408151122231110111051b1111421a63511204001111221a63311204004242710ff15131000000100210030100343010201212010101310000011a138130010000001222816101110042415f416121e1000001414812122171010101121281741212111101010111000001010101023201010212120171013101011112167321530400211112128161010101111122234113911061411222816101110427217151b913713216f14011111122235112b11010100210030100242010000122235110111010343d517193330000013135629251310101011222a2a4122211116111011121110121251310000210030133140000001212616111010000011a13013331300000122281613111051b13133422201000021003012614000101121281510111000001222301131110010112228161311104272512171210101223222221216000101122212221311201101113480de0744030b041112111120100211845114211112010011200002222121030210112221222131120110022231182111100100121221222131121110122223134222217110101051100301182111102120121221222131121110101111122213112011112221311211101101111122213112111012221311211101123a3040000001214011353115010100214011172adb596de3f4d3081312061110101001110102011051012101601000040052022101401102011051012201401010110810131011018081140101001110110111111601010031102111421205011121011111222101107110614112220001011100102116514584a944c210b012101002000012221a250e0680210b01117110201021111f517122010010101212513111010000012221a217ec680210b011211101112121020200011111010142421212000000310112221222101100110122e4a90b7a3f4d308131102110110110010072e4a916de3f4d3081311020100020610e4a916de4d8a308131100011001011081013101101112101001101110130000002225a51100101422212221a1110110012111100101003130211102020501113101111122210110111011111222601101110122210001612576121000011000012221a111111011101110101111101111170000001160014127301010157112111311010101116101308130116111386caa4030a0111513010101191101113130010102120011113101111122212111111011111222001111110122219111111010000110011100710001010212001111010000012221011011100101122200012111042522521116101101011931011221200101023200111121011111222141121110111112220011211101222191121110101011521011121100000220210001b0101010147113111c8d54cffd90040d01400000122213110b110115511386caa4030a0121214021201122322222020017110112221222131107110111373d2b228a3af9d984112041112101001110210000222222201011011022122213112011010101102131210110170711421010011101102223118210100111012122122213110111012222202011821712211100107121251310111021221222131121110101002222000111110111011111222131112111222131110110211112221311011101101111122210301122222210111011101112221d111111011101222131110101152101112110010122220010001101111122213111c8d54cffd90040d0110111112221011101101222131119110111010=some 0:=by
  decide +kernel
theorem step_proof :
    OMA.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2:=by
  intro M _ hA hB hC hRun hUsed hForm hLoop hNe
  by_contra hNot
  have hG:GoodMachine M:=⟨hRun,hForm,hUsed,hLoop,hNe,fun hf=>hNot (Or.inr hf)⟩
  obtain ⟨q',w,d,hq,hz⟩:=hC
  rcases hq with rfl | rfl <;> fin_cases w <;> cases d
  · have hm:=root_matches (M:=M) (c0:=⟨1,0,true⟩) hA hB hz
    exact gtree_sound (root_holes _) root_10L M hG hm rfl (root_hist hm)
  · have hm:=root_matches (M:=M) (c0:=⟨1,0,false⟩) hA hB hz
    exact gtree_sound (root_holes _) root_10R M hG hm rfl (root_hist hm)
  · have hm:=root_matches (M:=M) (c0:=⟨1,1,true⟩) hA hB hz
    exact gtree_sound (root_holes _) root_11L M hG hm rfl (root_hist hm)
  · have hm:=root_matches (M:=M) (c0:=⟨1,1,false⟩) hA hB hz
    exact gtree_sound (root_holes _) root_11R M hG hm rfl (root_hist hm)
  · have hm:=root_matches (M:=M) (c0:=⟨2,0,true⟩) hA hB hz
    exact gtree_sound (root_holes _) root_20L M hG hm rfl (root_hist hm)
  · have hm:=root_matches (M:=M) (c0:=⟨2,0,false⟩) hA hB hz
    exact gtree_sound (root_holes _) root_20R M hG hm rfl (root_hist hm)
  · have hm:=root_matches (M:=M) (c0:=⟨2,1,true⟩) hA hB hz
    exact gtree_sound (root_holes _) root_21L M hG hm rfl (root_hist hm)
  · have hm:=root_matches (M:=M) (c0:=⟨2,1,false⟩) hA hB hz
    exact gtree_sound (root_holes _) root_21R M hG hm rfl (root_hist hm)
end OMA.BB4C0BC
theorem solution :
    OMA.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 :=
  OMA.BB4C0BC.step_proof
end ChildH2
namespace ChildH3
namespace OMA.BB4H1
open Turing Turing.BusyBeaver
abbrev Symbol:=Fin 2
abbrev State:=Fin 4
abbrev Key:=State × Symbol
abbrev Machine4:=Machine Symbol State
structure Move where
  state:State
  write:Symbol
  left:Bool
  deriving DecidableEq
structure Table where
  t00:Option Move
  t01:Option Move
  t10:Option Move
  t11:Option Move
  t20:Option Move
  t21:Option Move
  t30:Option Move
  t31:Option Move
def Table.empty:Table:=⟨none,none,none,none,none,none,none,none⟩
def Table.get (tb:Table) (q:State) (a:Symbol):Option Move :=
  match q.val,a.val with
  | 0,0=>tb.t00
  | 0,_=>tb.t01
  | 1,0=>tb.t10
  | 1,_=>tb.t11
  | 2,0=>tb.t20
  | 2,_=>tb.t21
  | _,0=>tb.t30
  | _,_=>tb.t31
def Table.set (tb:Table) (q:State) (a:Symbol) (m:Move):Table :=
  match q.val,a.val with
  | 0,0=>{ tb with t00:=some m }
  | 0,_=>{ tb with t01:=some m }
  | 1,0=>{ tb with t10:=some m }
  | 1,_=>{ tb with t11:=some m }
  | 2,0=>{ tb with t20:=some m }
  | 2,_=>{ tb with t21:=some m }
  | _,0=>{ tb with t30:=some m }
  | _,_=>{ tb with t31:=some m }
def Move.flip (m:Move):Move:={ m with left:=!m.left }
def Table.flip (tb:Table):Table :=
  ⟨tb.t00.map Move.flip,tb.t01.map Move.flip,
   tb.t10.map Move.flip,tb.t11.map Move.flip,
   tb.t20.map Move.flip,tb.t21.map Move.flip,
   tb.t30.map Move.flip,tb.t31.map Move.flip⟩
theorem Table.get_set_self (tb:Table) (q:State) (a:Symbol) (m:Move) :
    (tb.set q a m).get q a=some m:=by
  fin_cases q <;> fin_cases a <;> rfl
theorem Table.get_set_ne (tb:Table) {q q':State} {a a':Symbol} (m:Move)
    (h:(q',a')≠(q,a)):(tb.set q a m).get q' a'=tb.get q' a':=by
  fin_cases q <;> fin_cases a <;> fin_cases q' <;> fin_cases a' <;>
    first | rfl | exact absurd rfl h
theorem Table.get_flip (tb:Table) (q:State) (a:Symbol) :
    tb.flip.get q a=(tb.get q a).map Move.flip:=by
  fin_cases q <;> fin_cases a <;> rfl
structure Position where
  state:State
  ls:List Symbol
  head:Symbol
  rs:List Symbol
  deriving DecidableEq
def startPos:Position:=⟨0,[],0,[]⟩
def push (a:Symbol) (xs:List Symbol):List Symbol :=
  match a.val,xs with
  | 0,[]=>[]
  | _,xs=>a :: xs
def symHead:List Symbol → Symbol
  | []=>0
  | x :: _=>x
theorem symHead_eq_headI (xs:List Symbol):symHead xs=xs.headI:=by
  cases xs <;> rfl
def listEq:List Symbol → List Symbol → Bool
  | [],[]=>true
  | x :: xs,y :: ys=>Nat.beq x.val y.val && listEq xs ys
  | _,_=>false
theorem listEq_eq_true {xs ys:List Symbol} (h:listEq xs ys=true):xs=ys:=by
  induction xs generalizing ys with
  | nil=>cases ys with | nil=>rfl | cons _ _=>simp [listEq] at h
  | cons x xs ih =>
    cases ys with
    | nil=>simp [listEq] at h
    | cons y ys =>
      simp only [listEq,Bool.and_eq_true] at h
      rw [Fin.ext (Nat.eq_of_beq_eq_true h.1),ih h.2]
def Position.move (c:Position) (m:Move):Position :=
  if m.left then ⟨m.state,c.ls.tail,symHead c.ls,push m.write c.rs⟩
  else ⟨m.state,push m.write c.ls,symHead c.rs,c.rs.tail⟩
def Position.flip (c:Position):Position:=⟨c.state,c.rs,c.head,c.ls⟩
theorem flip_move (c:Position) (m:Move) :
    (c.move m).flip=c.flip.move m.flip:=by
  cases m with | mk q a d=>cases d <;> rfl
theorem mk_push (a:Symbol) (xs:List Symbol) :
    ListBlank.mk (push a xs)=(ListBlank.mk xs).cons a:=by
  fin_cases a
  · cases xs with
    | nil=>exact (ListBlank.cons_head_tail (ListBlank.mk ([]:List Symbol))).symm
    | cons x xs=>exact (ListBlank.cons_mk 0 (x :: xs)).symm
  · exact (ListBlank.cons_mk 1 xs).symm
def Position.view (c:Position):Cfg Symbol State :=
  ⟨some c.state,⟨c.head,ListBlank.mk c.ls,ListBlank.mk c.rs⟩⟩
theorem view_start:startPos.view=Machine.init []:=rfl
def Move.command (m:Move):Option (Option State × Stmt Symbol) :=
  some (some m.state,Stmt.write m.write (if m.left then Dir.left else Dir.right))
def Matches (M:Machine4) (tb:Table):Prop :=
  ∀ q a m,tb.get q a=some m → M q a=m.command
theorem matches_set {M:Machine4} {tb:Table} {q:State} {a:Symbol} {m:Move}
    (hm:Matches M tb) (h:M q a=m.command):Matches M (tb.set q a m):=by
  intro q' a' m' hh
  by_cases e:(q',a')=(q,a)
  · rcases Prod.mk.inj e with ⟨rfl,rfl⟩
    rw [Table.get_set_self] at hh
    exact (Option.some.inj hh) ▸ h
  · rw [Table.get_set_ne tb m e] at hh
    exact hm q' a' m' hh
theorem step_move {M:Machine4} {tb:Table} (hm:Matches M tb) (c:Position) (m:Move)
    (h:tb.get c.state c.head=some m) :
    M.step c.view=some (c.move m).view:=by
  have he:=hm c.state c.head m h
  cases m with
  | mk q a d =>
    cases d <;> simp [Position.view,Machine.step,he,Move.command,Position.move,
      Tape.write,Tape.move,mk_push,symHead_eq_headI]
theorem multi_succ_front (M:Machine4) (c:Cfg Symbol State) (k:ℕ) :
    M.multiStep c (k+1)=(M.step c).bind (fun c'=>M.multiStep c' k):=by
  induction k with
  | zero=>rw [Machine.multiStep_one];cases M.step c <;> rfl
  | succ k ih =>
    rw [Machine.multiStep_succ,ih]
    cases h:M.step c with
    | none=>rfl
    | some d=>simp [Machine.multiStep_succ]
def takePad:ℕ → List Symbol → List Symbol
  | 0,_=>[]
  | k+1,[]=>0 :: takePad k []
  | k+1,x :: xs=>x :: takePad k xs
theorem takePad_foldr_drop (k:ℕ) (xs:List Symbol) :
    (takePad k xs).foldr ListBlank.cons (ListBlank.mk (xs.drop k))=ListBlank.mk xs:=by
  induction k generalizing xs with
  | zero=>simp [takePad]
  | succ k ih =>
    cases xs with
    | nil =>
      simp only [takePad,List.foldr_cons,List.drop_nil]
      have h0:=ih []
      simp only [List.drop_nil] at h0
      rw [h0]
      exact ListBlank.cons_head_tail (ListBlank.mk [])
    | cons x xs =>
      simp only [takePad,List.foldr_cons,List.drop_succ_cons]
      rw [ih xs,ListBlank.cons_mk]
def runGuardedLeft (tb:Table):ℕ → State → Symbol → List Symbol → List Symbol →
    Option (State × Symbol × List Symbol × List Symbol)
  | 0,q,a,near,rs=>some (q,a,near,rs)
  | k+1,q,a,near,rs =>
    match tb.get q a with
    | none=>none
    | some m =>
      if m.left then
        match near with
        | []=>none
        | a' :: near'=>runGuardedLeft tb k m.state a' near' (push m.write rs)
      else
        runGuardedLeft tb k m.state (symHead rs) (m.write :: near) rs.tail
def checkGuardedLeft (tb:Table) (p:ℕ) (q:State) (a:Symbol)
    (near rs:List Symbol):Bool :=
  match runGuardedLeft tb p q a near rs with
  | none=>false
  | some (q',a',near',rs') =>
    Nat.beq q'.val q.val && Nat.beq a'.val a.val && listEq rs' rs &&
      listEq (near'.take near.length) near && Nat.ble near.length near'.length
theorem runGuardedLeft_sound {M:Machine4} {tb:Table} (hm:Matches M tb)
    (p:ℕ) (q:State) (a:Symbol) (near rs:List Symbol)
    {q':State} {a':Symbol} {near' rs':List Symbol}
    (h:runGuardedLeft tb p q a near rs=some (q',a',near',rs'))
    (tail:ListBlank Symbol) :
    M.multiStep ⟨some q,⟨a,near.foldr ListBlank.cons tail,ListBlank.mk rs⟩⟩ p =
      some ⟨some q',⟨a',near'.foldr ListBlank.cons tail,ListBlank.mk rs'⟩⟩:=by
  induction p generalizing q a near rs with
  | zero =>
    simp only [runGuardedLeft,Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl⟩
    rfl
  | succ p ih =>
    simp only [runGuardedLeft] at h
    cases ht:tb.get q a with
    | none=>simp [ht] at h
    | some m =>
      simp only [ht] at h
      have hM:=hm q a m ht
      rw [multi_succ_front]
      cases hd:m.left with
      | true =>
        simp only [hd,↓reduceIte] at h
        cases near with
        | nil=>simp at h
        | cons x xs =>
          simp only at h
          have hstep:M.step ⟨some q,⟨a,(x :: xs).foldr ListBlank.cons tail,ListBlank.mk rs⟩⟩ =
              some ⟨some m.state,⟨x,xs.foldr ListBlank.cons tail,ListBlank.mk (push m.write rs)⟩⟩:=by
            simp [Machine.step,hM,Move.command,hd,Tape.write,Tape.move,mk_push]
          rw [hstep,Option.bind_some]
          exact ih m.state x xs (push m.write rs) h
      | false =>
        simp only [hd,Bool.false_eq_true,↓reduceIte] at h
        have hstep:M.step ⟨some q,⟨a,near.foldr ListBlank.cons tail,ListBlank.mk rs⟩⟩ =
            some ⟨some m.state,⟨symHead rs,(m.write :: near).foldr ListBlank.cons tail,ListBlank.mk rs.tail⟩⟩:=by
          simp [Machine.step,hM,Move.command,hd,Tape.write,Tape.move,symHead_eq_headI]
        rw [hstep,Option.bind_some]
        exact ih m.state (symHead rs) (m.write :: near) rs.tail h
theorem runGuardedRight_sound {M:Machine4} {tb:Table} (hm:Matches M tb)
    (p:ℕ) (q:State) (a:Symbol) (near ls:List Symbol)
    {q':State} {a':Symbol} {near' ls':List Symbol}
    (h:runGuardedLeft tb.flip p q a near ls=some (q',a',near',ls'))
    (tail:ListBlank Symbol) :
    M.multiStep ⟨some q,⟨a,ListBlank.mk ls,near.foldr ListBlank.cons tail⟩⟩ p =
      some ⟨some q',⟨a',ListBlank.mk ls',near'.foldr ListBlank.cons tail⟩⟩:=by
  induction p generalizing q a near ls with
  | zero =>
    simp only [runGuardedLeft,Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl⟩
    rfl
  | succ p ih =>
    simp only [runGuardedLeft] at h
    rw [Table.get_flip] at h
    cases ht:tb.get q a with
    | none=>simp [ht] at h
    | some m =>
      simp only [ht,Option.map_some] at h
      have hM:=hm q a m ht
      rw [multi_succ_front]
      cases hd:m.left with
      | false =>
        simp only [Move.flip,hd,Bool.not_false,↓reduceIte] at h
        cases near with
        | nil=>simp at h
        | cons x xs =>
          simp only at h
          have hstep:M.step ⟨some q,⟨a,ListBlank.mk ls,(x :: xs).foldr ListBlank.cons tail⟩⟩ =
              some ⟨some m.state,⟨x,ListBlank.mk (push m.write ls),xs.foldr ListBlank.cons tail⟩⟩:=by
            simp [Machine.step,hM,Move.command,hd,Tape.write,Tape.move,mk_push]
          rw [hstep,Option.bind_some]
          exact ih m.state x xs (push m.write ls) h
      | true =>
        simp only [Move.flip,hd,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h
        have hstep:M.step ⟨some q,⟨a,ListBlank.mk ls,near.foldr ListBlank.cons tail⟩⟩ =
            some ⟨some m.state,⟨symHead ls,ListBlank.mk ls.tail,(m.write :: near).foldr ListBlank.cons tail⟩⟩:=by
          simp [Machine.step,hM,Move.command,hd,Tape.write,Tape.move,symHead_eq_headI]
        rw [hstep,Option.bind_some]
        exact ih m.state (symHead ls) (m.write :: near) ls.tail h
theorem foldr_append (xs ys:List Symbol) (tail:ListBlank Symbol) :
    (xs ++ ys).foldr ListBlank.cons tail=xs.foldr ListBlank.cons (ys.foldr ListBlank.cons tail):=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp [ih]
theorem checkGuardedLeft_sound {M:Machine4} {tb:Table} (hm:Matches M tb)
    {p:ℕ} {q:State} {a:Symbol} {near rs:List Symbol}
    (h:checkGuardedLeft tb p q a near rs=true) (tail:ListBlank Symbol) :
    ∃ tail',M.multiStep ⟨some q,⟨a,near.foldr ListBlank.cons tail,ListBlank.mk rs⟩⟩ p =
      some ⟨some q,⟨a,near.foldr ListBlank.cons tail',ListBlank.mk rs⟩⟩:=by
  unfold checkGuardedLeft at h
  cases hr:runGuardedLeft tb p q a near rs with
  | none=>simp [hr] at h
  | some res =>
    rcases res with ⟨q',a',near',rs'⟩
    simp only [hr,Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hq,ha⟩,hrs⟩,htake⟩,_⟩:=h
    have hq':q'=q:=Fin.ext (Nat.eq_of_beq_eq_true hq)
    have ha':a'=a:=Fin.ext (Nat.eq_of_beq_eq_true ha)
    have hrs':rs'=rs:=listEq_eq_true hrs
    have htake':near'.take near.length=near:=listEq_eq_true htake
    subst hq';subst ha';subst hrs'
    refine ⟨(near'.drop near.length).foldr ListBlank.cons tail,?_⟩
    rw [runGuardedLeft_sound hm p q' a' near rs' hr tail]
    congr 3
    rw [← foldr_append]
    congr 1
    conv_lhs=>rw [← List.take_append_drop near.length near']
    rw [htake']
theorem checkGuardedRight_sound {M:Machine4} {tb:Table} (hm:Matches M tb)
    {p:ℕ} {q:State} {a:Symbol} {near ls:List Symbol}
    (h:checkGuardedLeft tb.flip p q a near ls=true) (tail:ListBlank Symbol) :
    ∃ tail',M.multiStep ⟨some q,⟨a,ListBlank.mk ls,near.foldr ListBlank.cons tail⟩⟩ p =
      some ⟨some q,⟨a,ListBlank.mk ls,near.foldr ListBlank.cons tail'⟩⟩:=by
  unfold checkGuardedLeft at h
  cases hr:runGuardedLeft tb.flip p q a near ls with
  | none=>simp [hr] at h
  | some res =>
    rcases res with ⟨q',a',near',ls'⟩
    simp only [hr,Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hq,ha⟩,hls⟩,htake⟩,_⟩:=h
    have hq':q'=q:=Fin.ext (Nat.eq_of_beq_eq_true hq)
    have ha':a'=a:=Fin.ext (Nat.eq_of_beq_eq_true ha)
    have hls':ls'=ls:=listEq_eq_true hls
    have htake':near'.take near.length=near:=listEq_eq_true htake
    subst hq';subst ha';subst hls'
    refine ⟨(near'.drop near.length).foldr ListBlank.cons tail,?_⟩
    rw [runGuardedRight_sound hm p q' a' near ls' hr tail]
    congr 3
    rw [← foldr_append]
    congr 1
    conv_lhs=>rw [← List.take_append_drop near.length near']
    rw [htake']
structure HistItem where
  step:ℕ
  pos:ℕ
  c:Position
def findRepAux (tb:Table) (cur:HistItem) (minp maxp:ℕ):List HistItem → Bool
  | []=>false
  | hi :: rest =>
    let minp':=if Nat.ble minp hi.pos then minp else hi.pos
    let maxp':=if Nat.ble maxp hi.pos then hi.pos else maxp
    let ok :=
      if Nat.ble (hi.step+1) cur.step && Nat.beq hi.c.state.val cur.c.state.val && Nat.beq hi.c.head.val cur.c.head.val then
        let p:=cur.step - hi.step
        let leftOk :=
          if Nat.ble hi.pos cur.pos && listEq hi.c.rs cur.c.rs then
            let dL:=hi.pos - minp'
            let near:=takePad dL hi.c.ls
            if listEq (takePad dL cur.c.ls) near then
              checkGuardedLeft tb p hi.c.state hi.c.head near hi.c.rs
            else false
          else false
        if leftOk then true
        else if Nat.ble cur.pos hi.pos && listEq hi.c.ls cur.c.ls then
          let dR:=maxp' - hi.pos
          let near:=takePad dR hi.c.rs
          if listEq (takePad dR cur.c.rs) near then
            checkGuardedLeft tb.flip p hi.c.state hi.c.head near hi.c.ls
          else false
        else false
      else false
    if ok then true else findRepAux tb cur minp' maxp' rest
def findRep (tb:Table) (cur:HistItem) (prev:List HistItem):Bool :=
  findRepAux tb cur 1000 0 prev
def HistValid (M:Machine4) (hist:List HistItem):Prop :=
  ∀ h∈hist,h.step ≤ 107∧M.multiStep (Machine.init []) h.step=some h.c.view
def NoRepeatHyp (M:Machine4):Prop :=
  ∀ (i p:ℕ) (q:State) (a:Symbol) (side:Bool)
      (near:List Symbol) (fixed:ListBlank Symbol),0 < p → i+p ≤ 107 →
    let cfg:=fun tail:ListBlank Symbol =>
      let free:=near.foldr ListBlank.cons tail
      (⟨some q,if side then ⟨a,free,fixed⟩ else ⟨a,fixed,free⟩⟩:Cfg Symbol State)
    (∃ tail,M.multiStep (Machine.init []) i=some (cfg tail)) →
    ¬ ∀ tail,∃ tail',M.multiStep (cfg tail) p=some (cfg tail')
theorem findRepAux_sound {M:Machine4} {tb:Table} (hm:Matches M tb)
    (hLoop:NoRepeatHyp M) {cur:HistItem} {prev:List HistItem}
    (hcur:cur.step ≤ 107) (hvalid:HistValid M prev)
    {minp maxp:ℕ} (h:findRepAux tb cur minp maxp prev=true):False:=by
  induction prev generalizing minp maxp with
  | nil=>simp [findRepAux] at h
  | cons hi rest ih =>
    unfold findRepAux at h
    dsimp only at h
    set minp':=if Nat.ble minp hi.pos then minp else hi.pos
    set maxp':=if Nat.ble maxp hi.pos then hi.pos else maxp
    by_cases hcond:(Nat.ble (hi.step+1) cur.step && Nat.beq hi.c.state.val cur.c.state.val && Nat.beq hi.c.head.val cur.c.head.val)=true
    · simp only [hcond,↓reduceIte] at h
      simp only [Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq_true_eq] at hcond
      have ⟨hstep_hi,hrun_hi⟩:=hvalid hi (List.mem_cons_self ..)
      have hp_pos:0 < cur.step - hi.step:=by omega
      have hp_le:hi.step+(cur.step - hi.step) ≤ 107:=by omega
      by_cases hleft:(if Nat.ble hi.pos cur.pos && listEq hi.c.rs cur.c.rs then
          if listEq (takePad (hi.pos - minp') cur.c.ls) (takePad (hi.pos - minp') hi.c.ls) then
            checkGuardedLeft tb (cur.step - hi.step) hi.c.state hi.c.head (takePad (hi.pos - minp') hi.c.ls) hi.c.rs
          else false else false)=true
      · split at hleft
        · split at hleft
          · exact hLoop hi.step (cur.step - hi.step) hi.c.state hi.c.head true
              (takePad (hi.pos - minp') hi.c.ls) (ListBlank.mk hi.c.rs)
              hp_pos hp_le
              ⟨ListBlank.mk (hi.c.ls.drop (hi.pos - minp')),by
                simpa [Position.view,takePad_foldr_drop] using hrun_hi⟩
              (checkGuardedLeft_sound hm hleft)
          · contradiction
        · contradiction
      · simp only [hleft,Bool.false_eq_true,↓reduceIte] at h
        by_cases hright:(if Nat.ble cur.pos hi.pos && listEq hi.c.ls cur.c.ls then
            if listEq (takePad (maxp' - hi.pos) cur.c.rs) (takePad (maxp' - hi.pos) hi.c.rs) then
              checkGuardedLeft tb.flip (cur.step - hi.step) hi.c.state hi.c.head (takePad (maxp' - hi.pos) hi.c.rs) hi.c.ls
            else false else false)=true
        · split at hright
          · split at hright
            · exact hLoop hi.step (cur.step - hi.step) hi.c.state hi.c.head false
                (takePad (maxp' - hi.pos) hi.c.rs) (ListBlank.mk hi.c.ls)
                hp_pos hp_le
                ⟨ListBlank.mk (hi.c.rs.drop (maxp' - hi.pos)),by
                  simpa [Position.view,takePad_foldr_drop] using hrun_hi⟩
                (checkGuardedRight_sound hm hright)
            · contradiction
          · contradiction
        · simp only [hright,Bool.false_eq_true,↓reduceIte] at h
          exact ih (fun x hx=>hvalid x (List.mem_cons_of_mem _ hx)) h
    · simp only [hcond,Bool.false_eq_true,↓reduceIte] at h
      exact ih (fun x hx=>hvalid x (List.mem_cons_of_mem _ hx)) h
inductive CanStop (tb:Table):Position → Prop
  | missing {c}:tb.get c.state c.head=none → CanStop tb c
  | move {c m}:tb.get c.state c.head=some m → CanStop tb (c.move m) → CanStop tb c
theorem canStop_flip {tb:Table} {c:Position} (h:CanStop tb c) :
    CanStop tb.flip c.flip:=by
  induction h with
  | missing h=>exact .missing (by simpa [Position.flip,Table.get_flip] using h)
  | @move c m h _ ih =>
    refine .move (m:=m.flip) ?_ ?_
    · change tb.flip.get c.state c.head=some m.flip
      simp [Table.get_flip,h]
    · rwa [← flip_move]
theorem cannot_stop_run {M:Machine4} {tb:Table}
    (hm:Matches M tb) (c:Position) (hc:¬ CanStop tb c) (k:ℕ) :
    M.multiStep c.view k≠none:=by
  induction k generalizing c with
  | zero=>simp
  | succ k ih =>
    cases h:tb.get c.state c.head with
    | none=>exact (hc (.missing h)).elim
    | some m =>
      rw [multi_succ_front,step_move hm c m h,Option.bind_some]
      exact ih _ (fun hs=>hc (.move h hs))
structure TapeDFA where
  extraStates:ℕ
  code:ℕ
abbrev TapeDFA.size (D:TapeDFA):ℕ:=D.extraStates+1
def TapeDFA.next (D:TapeDFA) (a:Symbol) (l:Fin D.size):Fin D.size :=
  ⟨(D.code * D.size / D.size^(2 * l.val+a.val)) % D.size,
    Nat.mod_lt _ (Nat.succ_pos _)⟩
theorem TapeDFA.blank (D:TapeDFA):D.next 0 0=0:=by
  apply Fin.ext
  simp [TapeDFA.next]
def TapeDFA.read (D:TapeDFA) (xs:List Symbol):Fin D.size :=
  xs.foldr D.next 0
theorem TapeDFA.read_push (D:TapeDFA) (a:Symbol) (xs:List Symbol) :
    D.read (push a xs)=D.next a (D.read xs):=by
  fin_cases a
  · cases xs with
    | nil=>exact D.blank.symm
    | cons x xs=>rfl
  · rfl
theorem TapeDFA.read_pop (D:TapeDFA) (xs:List Symbol) :
    D.next xs.headI (D.read xs.tail)=D.read xs:=by
  cases xs
  · exact D.blank
  · rfl
structure Certificate where
  mirror:Bool
  dfa:TapeDFA
  edges:ℕ
  blankReach:ℕ
abbrev Node (cert:Certificate):=Option (State × Fin cert.dfa.size)
def nodeId (cert:Certificate):Node cert → ℕ
  | none=>4 * cert.dfa.size
  | some (q,l)=>q.val * cert.dfa.size+l.val
def Certificate.edgeRow (cert:Certificate) (p:Node cert) (a:Symbol):ℕ :=
  match p with
  | none=>2^(4 * cert.dfa.size)
  | some _=>(cert.edges >>> ((2 * nodeId cert p+a.val) * (4 * cert.dfa.size+1))) &&&
      ((1 <<< (4 * cert.dfa.size+1)) - 1)
def Certificate.edge (cert:Certificate) (p:Node cert) (a:Symbol)
    (q:Node cert):Bool :=
  (cert.edgeRow p a).testBit (nodeId cert q)
theorem edge_none (cert:Certificate) (a:Symbol) (q:Node cert) :
    cert.edge none a q=q.isNone:=by
  unfold Certificate.edge Certificate.edgeRow
  simp only [Nat.testBit_two_pow]
  rcases q with _ | ⟨q,l⟩
  · simp [nodeId]
  · have hq:q.val ≤ 3:=Nat.le_of_lt_succ q.isLt
    have hl:l.val < cert.dfa.size:=l.isLt
    have hne:4 * cert.dfa.size≠q.val * cert.dfa.size+l.val:=by
      have:q.val * cert.dfa.size ≤ 3 * cert.dfa.size:=Nat.mul_le_mul_right _ hq
      omega
    simp [nodeId,hne]
def Certificate.onBlank (cert:Certificate) (p:Node cert):Bool :=
  cert.blankReach.testBit (nodeId cert p)
def unpack (val:ℕ):Certificate :=
  let extra:=(val >>> 1) &&& 15
  let size:=extra+1
  let dfaBase:=size^(2 * size - 1)
  let payload:=(val >>> 5) / dfaBase
  let width:=4 * size+1
  let initialBase:=2^width
  ⟨val.testBit 0,⟨extra,(val >>> 5) % dfaBase⟩,payload >>> width,payload &&& (initialBase - 1)⟩
def nodes (cert:Certificate):List (Node cert) :=
  none :: (List.finRange 4).flatMap fun q =>
    (List.finRange cert.dfa.size).map fun l=>some (q,l)
theorem allFin {n:ℕ} {p:Fin n → Bool} (h:(List.finRange n).all p=true)
    (a:Fin n):p a=true:=(List.all_eq_true.mp h) a (by simp)
theorem allNodes {cert:Certificate} {p:Node cert → Bool}
    (h:(nodes cert).all p=true) (a:Node cert):p a=true:=by
  refine (List.all_eq_true.mp h) a ?_
  rcases a with _ | ⟨q,l⟩ <;> simp [nodes]
theorem included_bit {x y:ℕ} (h:Nat.beq (x &&& y) x=true) (k:ℕ)
    (bit:x.testBit k=true):y.testBit k=true:=by
  have e:=congrArg (fun n:ℕ=>n.testBit k) (Nat.eq_of_beq_eq_true h)
  simpa [Nat.testBit_and,bit] using e
def checkBlank (cert:Certificate):Bool :=
  cert.onBlank (some (0,0)) && !cert.onBlank none &&
    (nodes cert).all fun p =>
      if cert.onBlank p then
        let row:=cert.edgeRow p 0
        Nat.beq (row &&& cert.blankReach) row
      else true
def checkAt (tb:Table) (cert:Certificate) (q:State) (a:Symbol)
    (l:Fin cert.dfa.size):Bool :=
  let p:Node cert:=some (q,l)
  let pRow:=cert.edgeRow p a
  match tb.get q a with
  | none=>pRow.testBit (4 * cert.dfa.size)
  | some m =>
    if m.left then
      (List.finRange cert.dfa.size).all fun l'=>(List.finRange 2).all fun a' =>
        if Nat.beq (cert.dfa.next a' l').val l.val then
          let sRow:=cert.edgeRow (some (m.state,l')) a'
          (nodes cert).all fun s =>
            if sRow.testBit (nodeId cert s) then
              let swRow:=cert.edgeRow s m.write
              Nat.beq (swRow &&& pRow) swRow
            else true
        else true
    else pRow.testBit (nodeId cert (some (m.state,cert.dfa.next m.write l)))
def checkMachine (tb:Table) (cert:Certificate):Bool :=
  (List.finRange 4).all fun q=>(List.finRange 2).all fun a =>
    (List.finRange cert.dfa.size).all fun l=>checkAt tb cert q a l
inductive Reads (cert:Certificate):Node cert → ListBlank Symbol → Prop
  | done (t):Reads cert none t
  | step {p q t}:cert.edge p t.head q=true → Reads cert q t.tail → Reads cert p t
theorem Reads.push {cert:Certificate} {p q:Node cert} {a:Symbol} {xs:ListBlank Symbol}
    (he:cert.edge p a q=true) (h:Reads cert q xs):Reads cert p (xs.cons a) :=
  .step (by simpa using he) (by simpa using h)
theorem Reads.pop {cert:Certificate} {p:Node cert} {xs:ListBlank Symbol} {a:Symbol}
    (h:Reads cert p (xs.cons a)):∃ q,cert.edge p a q=true∧Reads cert q xs:=by
  cases h with
  | done=>exact ⟨none,by simp [edge_none],.done _⟩
  | step he hr=>exact ⟨_,by simpa using he,by simpa using hr⟩
theorem no_read_blank {cert:Certificate} (hb:checkBlank cert=true) :
    ¬ Reads cert (some (0,0)) (ListBlank.mk []):=by
  simp only [checkBlank,Bool.and_eq_true_iff,Bool.not_eq_true_eq_eq_false] at hb
  obtain ⟨⟨hstart,hsink⟩,hclosure⟩:=hb
  have each {p:Node cert} {t:ListBlank Symbol} (hr:Reads cert p t) :
      t=ListBlank.mk [] → cert.onBlank p=true → False:=by
    induction hr with
    | done _=>intro _ hp;exact Bool.noConfusion (hp.symm.trans hsink)
    | @step p q t he _ ih =>
      rintro rfl hp
      have ht:=allNodes hclosure p
      simp only [hp,if_true] at ht
      exact ih rfl (included_bit ht (nodeId cert q) he)
  exact fun hr=>each hr rfl hstart
theorem reads_of_canStop {tb:Table} {cert:Certificate} (hchk:checkMachine tb cert=true)
    {c:Position} (hs:CanStop tb c) :
    Reads cert (some (c.state,cert.dfa.read c.ls)) ((ListBlank.mk c.rs).cons c.head):=by
  induction hs with
  | @missing c hh =>
    have h:=allFin (allFin (allFin hchk c.state) c.head) (cert.dfa.read c.ls)
    simp only [checkAt,hh] at h
    exact Reads.push (show cert.edge (some (c.state,cert.dfa.read c.ls)) c.head none=true from h) (.done _)
  | @move c m hh _ ih =>
    have h:=allFin (allFin (allFin hchk c.state) c.head) (cert.dfa.read c.ls)
    simp only [checkAt,hh] at h
    cases hd:m.left with
    | false =>
      have hstep:cert.edge (some (c.state,cert.dfa.read c.ls)) c.head
          (some (m.state,cert.dfa.next m.write (cert.dfa.read c.ls)))=true:=by
        simpa [hd,Certificate.edge] using h
      refine Reads.push hstep ?_
      simpa [Position.move,hd,TapeDFA.read_push,symHead_eq_headI,← ListBlank.head_mk,← ListBlank.tail_mk]
        using ih
    | true =>
      have hr:Reads cert (some (m.state,cert.dfa.read c.ls.tail))
          (((ListBlank.mk c.rs).cons m.write).cons c.ls.headI):=by
        simpa [Position.move,hd,mk_push,symHead_eq_headI] using ih
      obtain ⟨s,he,hr⟩:=Reads.pop hr
      obtain ⟨t,hf,ht⟩:=Reads.pop hr
      simp only [hd,if_true] at h
      have h':=allFin (allFin h (cert.dfa.read c.ls.tail)) c.ls.headI
      have hbeq:Nat.beq (cert.dfa.next c.ls.headI (cert.dfa.read c.ls.tail)).val (cert.dfa.read c.ls).val=true:=by
        simp [TapeDFA.read_pop]
      simp only [hbeq,if_true] at h'
      have h'':=allNodes h' s
      have he':(cert.edgeRow (some (m.state,cert.dfa.read c.ls.tail)) c.ls.headI).testBit (nodeId cert s)=true:=he
      simp only [he',if_true] at h''
      exact Reads.push (included_bit h'' (nodeId cert t) hf) ht
def checkCertificate (tb:Table) (val:ℕ):Bool :=
  let C:=unpack val
  checkBlank C && checkMachine (if C.mirror then tb.flip else tb) C
def GoalProp (M:Machine4):Prop :=
  (∃ k ≤ 20,∀ u v,M.multiStep u k=some v → (M.step v).isSome) ∨
    ∃ (n m:ℕ) (x:Fin n) (y:Fin m) (L:Fin 2 → Fin n → Fin n)
        (R:Fin 2 → Fin m → Fin m) (S:Fin 4 → Fin 2 → Fin n → Fin m → Bool),
        L 0 x=x∧R 0 y=y∧S 0 0 x y=true ∧
        ∀ q a s t i j,S q a (L s i) (R t j)=true →
          ∃ r w d,M q a=some (some r,Stmt.write w d) ∧
            (match d with
             | .left=>S r s i (R w (R t j))
             | .right=>S r t (L w (L s i)) j)=true
open Classical in
theorem certificate_to_FAR {M:Machine4} {tb:Table} {val:ℕ}
    (hm:Matches M tb) (h:checkCertificate tb val=true) :
    ∃ (n m:ℕ) (x:Fin n) (y:Fin m) (L:Fin 2 → Fin n → Fin n)
        (R:Fin 2 → Fin m → Fin m) (S:Fin 4 → Fin 2 → Fin n → Fin m → Bool),
        L 0 x=x∧R 0 y=y∧S 0 0 x y=true ∧
        ∀ q a s t i j,S q a (L s i) (R t j)=true →
          ∃ r w d,M q a=some (some r,Stmt.write w d) ∧
            (match d with
             | .left=>S r s i (R w (R t j))
             | .right=>S r t (L w (L s i)) j)=true:=by
  unfold checkCertificate at h
  have ⟨hb,hchk⟩:=Bool.and_eq_true_iff.mp h
  set C:=unpack val
  let Sub:=Node C → Bool
  let stepSub:Symbol → Sub → Sub:=fun t f p =>
    match p with
    | none=>true
    | some _=>decide (∃ q:Node C,C.edge p t q=true∧f q=true)
  have hstep_none:∀ t f,stepSub t f none=true:=fun _ _=>rfl
  have hstep_some:∀ t f x,stepSub t f (some x)=true ↔
      ∃ q:Node C,C.edge (some x) t q=true∧f q=true:=by
    intro t f x
    simp [stepSub]
  have hstep_step:∀ t t' g u,stepSub t (stepSub t' g) u=true →
      ∃ v:Node C,C.edge u t v=true∧stepSub t' g v=true:=by
    intro t t' g u hu
    cases u with
    | none=>exact ⟨none,by simp [edge_none],hstep_none t' g⟩
    | some x=>exact (hstep_some t (stepSub t' g) x).mp hu
  let blankSub:Sub:=fun p=>decide (Reads C p (ListBlank.mk []))
  have hblank_step:stepSub 0 blankSub=blankSub:=by
    funext p
    cases p with
    | none =>
      simp only [hstep_none,blankSub]
      exact (decide_eq_true (Reads.done _)).symm
    | some x =>
      apply Bool.eq_iff_iff.mpr
      rw [hstep_some]
      simp only [blankSub,decide_eq_true_eq]
      have hb0:(ListBlank.mk ([]:List Symbol)).cons 0=ListBlank.mk [] :=
        ListBlank.cons_head_tail (ListBlank.mk [])
      constructor
      · rintro ⟨q,he,hq⟩
        rw [← hb0]
        exact Reads.push he hq
      · intro hr
        rw [← hb0] at hr
        cases hr with
        | step he hq=>exact ⟨_,by simpa using he,by simpa using hq⟩
  have hblank_start:blankSub (some (0,0))=false:=by
    simp only [blankSub,decide_eq_false_iff_not]
    exact no_read_blank hb
  let e:Sub ≃ Fin (Fintype.card Sub):=Fintype.equivFin Sub
  cases hmir:C.mirror with
  | false =>
    simp only [hmir,Bool.false_eq_true,↓reduceIte] at hchk
    refine ⟨C.dfa.size,Fintype.card Sub,0,e blankSub,C.dfa.next,
      fun t j=>e (stepSub t (e.symm j)),
      fun q a i j=>!(stepSub a (e.symm j) (some (q,i))),
      C.dfa.blank,?_,?_,?_⟩
    · simp [hblank_step]
    · simp [hblank_step,hblank_start]
    · intro q a s t i j hS
      simp only [Equiv.symm_apply_apply,Bool.not_eq_true'] at hS
      have hnot:∀ v:Node C,C.edge (some (q,C.dfa.next s i)) a v=true →
          stepSub t (e.symm j) v=false:=by
        intro v hv
        cases htv:stepSub t (e.symm j) v with
        | false=>rfl
        | true =>
          have htr:stepSub a (stepSub t (e.symm j)) (some (q,C.dfa.next s i))=true :=
            (hstep_some _ _ _).mpr ⟨v,hv,htv⟩
          rw [htr] at hS
          exact Bool.noConfusion hS
      have hca:=allFin (allFin (allFin hchk q) a) (C.dfa.next s i)
      cases hget:tb.get q a with
      | none =>
        simp only [checkAt,hget] at hca
        have hfalse:=hnot none hca
        rw [hstep_none t (e.symm j)] at hfalse
        exact Bool.noConfusion hfalse
      | some mv =>
        have hM:=hm q a mv hget
        refine ⟨mv.state,mv.write,if mv.left then .left else .right,?_,?_⟩
        · cases hd:mv.left <;> simpa [Move.command,hd] using hM
        · cases hd:mv.left with
          | false =>
            simp only [checkAt,hget,hd,Bool.false_eq_true,↓reduceIte] at hca
            simp only [Bool.false_eq_true,↓reduceIte,Bool.not_eq_true']
            exact hnot (some (mv.state,C.dfa.next mv.write (C.dfa.next s i))) hca
          | true =>
            simp only [checkAt,hget,hd,↓reduceIte] at hca
            simp only [↓reduceIte,Equiv.symm_apply_apply,Bool.not_eq_true']
            cases hres:stepSub s (stepSub mv.write (stepSub t (e.symm j))) (some (mv.state,i)) with
            | false=>rfl
            | true =>
              obtain ⟨u,hu_edge,hu_in⟩:=(hstep_some _ _ _).mp hres
              obtain ⟨v,hv_edge,hv_in⟩:=hstep_step mv.write t (e.symm j) u hu_in
              have hca1:=allFin (allFin hca i) s
              have hbeq:Nat.beq (C.dfa.next s i).val (C.dfa.next s i).val=true:=by simp
              simp only [hbeq,↓reduceIte] at hca1
              have hca2:=allNodes hca1 u
              have hu_bit:(C.edgeRow (some (mv.state,i)) s).testBit (nodeId C u)=true:=hu_edge
              simp only [hu_bit,↓reduceIte] at hca2
              have hca3:=included_bit hca2 (nodeId C v) hv_edge
              have hfalse:=hnot v hca3
              rw [hv_in] at hfalse
              exact Bool.noConfusion hfalse
  | true =>
    simp only [hmir,↓reduceIte] at hchk
    refine ⟨Fintype.card Sub,C.dfa.size,e blankSub,0,
      fun s i=>e (stepSub s (e.symm i)),C.dfa.next,
      fun q a i j=>!(stepSub a (e.symm i) (some (q,j))),
      ?_,C.dfa.blank,?_,?_⟩
    · simp [hblank_step]
    · simp [hblank_step,hblank_start]
    · intro q a s t i j hS
      simp only [Equiv.symm_apply_apply,Bool.not_eq_true'] at hS
      have hnot:∀ v:Node C,C.edge (some (q,C.dfa.next t j)) a v=true →
          stepSub s (e.symm i) v=false:=by
        intro v hv
        cases hsv:stepSub s (e.symm i) v with
        | false=>rfl
        | true =>
          have htr:stepSub a (stepSub s (e.symm i)) (some (q,C.dfa.next t j))=true :=
            (hstep_some _ _ _).mpr ⟨v,hv,hsv⟩
          rw [htr] at hS
          exact Bool.noConfusion hS
      have hca:=allFin (allFin (allFin hchk q) a) (C.dfa.next t j)
      unfold checkAt at hca
      rw [Table.get_flip] at hca
      cases hget:tb.get q a with
      | none =>
        simp only [hget,Option.map_none] at hca
        have hfalse:=hnot none hca
        rw [hstep_none s (e.symm i)] at hfalse
        exact Bool.noConfusion hfalse
      | some mv =>
        have hM:=hm q a mv hget
        refine ⟨mv.state,mv.write,if mv.left then .left else .right,?_,?_⟩
        · cases hd:mv.left <;> simpa [Move.command,hd] using hM
        · cases hd:mv.left with
          | true =>
            simp only [hget,Option.map_some,Move.flip,hd,Bool.not_true,
              Bool.false_eq_true,↓reduceIte] at hca
            simp only [↓reduceIte,Bool.not_eq_true']
            exact hnot (some (mv.state,C.dfa.next mv.write (C.dfa.next t j))) hca
          | false =>
            simp only [hget,Option.map_some,Move.flip,hd,Bool.not_false,
              ↓reduceIte] at hca
            simp only [Bool.false_eq_true,↓reduceIte,Equiv.symm_apply_apply,Bool.not_eq_true']
            cases hres:stepSub t (stepSub mv.write (stepSub s (e.symm i))) (some (mv.state,j)) with
            | false=>rfl
            | true =>
              obtain ⟨u,hu_edge,hu_in⟩:=(hstep_some _ _ _).mp hres
              obtain ⟨v,hv_edge,hv_in⟩:=hstep_step mv.write s (e.symm i) u hu_in
              have hca1:=allFin (allFin hca j) t
              have hbeq:Nat.beq (C.dfa.next t j).val (C.dfa.next t j).val=true:=by simp
              simp only [hbeq,↓reduceIte] at hca1
              have hca2:=allNodes hca1 u
              have hu_bit:(C.edgeRow (some (mv.state,j)) t).testBit (nodeId C u)=true:=hu_edge
              simp only [hu_bit,↓reduceIte] at hca2
              have hca3:=included_bit hca2 (nodeId C v) hv_edge
              have hfalse:=hnot v hca3
              rw [hv_in] at hfalse
              exact Bool.noConfusion hfalse
def swap23:Equiv.Perm State:=Equiv.swap (2:State) (3:State)
theorem swap23_0:swap23 0=0:=by decide
theorem swap23_1:swap23 1=1:=by decide
theorem swap23_2:swap23 2=3:=by decide
theorem swap23_3:swap23 3=2:=by decide
theorem swap23_inv (q:State):swap23.symm q=swap23 q:=by fin_cases q <;> decide
def reindex23 (M:Machine4):Machine4 :=
  fun q a=>(M (swap23 q) a).map fun (s,b)=>(s.map swap23,b)
def mapCfg23 (c:Cfg Symbol State):Cfg Symbol State :=
  ⟨c.q.map swap23,c.tape⟩
theorem reindex23_step (M:Machine4) (c:Cfg Symbol State) :
    (reindex23 M).step (mapCfg23 c)=(M.step c).map mapCfg23:=by
  obtain ⟨q,t⟩:=c
  cases q with
  | none=>rfl
  | some q =>
    simp only [Machine.step,mapCfg23,Option.map_some,reindex23]
    have hinv:swap23 (swap23 q)=q:=by fin_cases q <;> decide
    rw [hinv]
    cases M q t.head with
    | none=>rfl
    | some entry=>rfl
theorem reindex23_multi (M:Machine4) (c:Cfg Symbol State) (k:ℕ) :
    (reindex23 M).multiStep (mapCfg23 c) k=(M.multiStep c k).map mapCfg23:=by
  induction k with
  | zero=>rfl
  | succ k ih =>
    rw [Machine.multiStep_succ,Machine.multiStep_succ,ih]
    cases M.multiStep c k with
    | none=>rfl
    | some c'=>exact reindex23_step M c'
theorem mapCfg23_init:mapCfg23 (Machine.init [])=Machine.init []:=by
  simp [mapCfg23,Machine.init,swap23_0]
def GoodMachine (M:Machine4):Prop :=
  (∃ q t,M.multiStep (Machine.init []) 107=some ⟨some q,t⟩) ∧
  (∀ q a,M q a=none∨∃ q' z,M q a=some (some q',z)) ∧
  NoRepeatHyp M
theorem goodMachine_reindex23 {M:Machine4} (hG:GoodMachine M) :
    GoodMachine (reindex23 M):=by
  obtain ⟨⟨q0,t0,hRun⟩,hForm,hLoop⟩:=hG
  refine ⟨?_,?_,?_⟩
  · refine ⟨swap23 q0,t0,?_⟩
    rw [← mapCfg23_init,reindex23_multi,hRun];rfl
  · intro q a
    rcases hForm (swap23 q) a with h | ⟨q',z,h⟩
    · left;simp [reindex23,h]
    · right;exact ⟨swap23 q',z,by simp [reindex23,h]⟩
  · intro i p q a side near fixed hp hle cfg hEnter hCycle
    let cfgM:ListBlank Symbol → Cfg Symbol State:=fun tail =>
      let free:=near.foldr ListBlank.cons tail
      ⟨some (swap23 q),if side then ⟨a,free,fixed⟩ else ⟨a,fixed,free⟩⟩
    have hmap:∀ tail,mapCfg23 (cfgM tail)=cfg tail:=by
      intro tail
      have:swap23 (swap23 q)=q:=by fin_cases q <;> decide
      simp [mapCfg23,cfgM,cfg,this]
    apply hLoop i p (swap23 q) a side near fixed hp hle
    · obtain ⟨tail,ht⟩:=hEnter
      rw [← mapCfg23_init,reindex23_multi] at ht
      cases hMi:M.multiStep (Machine.init []) i with
      | none=>simp [hMi] at ht
      | some c' =>
        simp only [hMi,Option.map_some,Option.some.injEq] at ht
        refine ⟨tail,?_⟩
        congr 1
        obtain ⟨q',t'⟩:=c'
        simp only [mapCfg23,cfg,Cfg.mk.injEq] at ht
        rcases ht with ⟨hq',ht'⟩
        cases q' with
        | none=>simp at hq'
        | some q' =>
          simp only [Option.map_some,Option.some.injEq] at hq'
          have:q'=swap23 q:=by rw [← hq'];fin_cases q' <;> decide
          simp [this,ht']
    · intro tail
      obtain ⟨tail',ht'⟩:=hCycle tail
      rw [← hmap tail,reindex23_multi] at ht'
      cases hMp:M.multiStep (cfgM tail) p with
      | none=>simp [hMp] at ht'
      | some c' =>
        simp only [hMp,Option.map_some,Option.some.injEq] at ht'
        refine ⟨tail',?_⟩
        congr 1
        obtain ⟨q',t'⟩:=c'
        simp only [mapCfg23,cfg,Cfg.mk.injEq] at ht'
        rcases ht' with ⟨hq',ht''⟩
        cases q' with
        | none=>simp at hq'
        | some q' =>
          simp only [Option.map_some,Option.some.injEq] at hq'
          have:q'=swap23 q:=by rw [← hq'];fin_cases q' <;> decide
          simp [this,ht'']
theorem goalProp_of_reindex23 {M:Machine4} (h:GoalProp (reindex23 M)):GoalProp M:=by
  rcases h with ⟨k,hk,hback⟩ | ⟨n,m,x,y,L,R,S,hL,hR,hS0,hstep⟩
  · left
    refine ⟨k,hk,fun u v huv=>?_⟩
    have hm':(reindex23 M).multiStep (mapCfg23 u) k=some (mapCfg23 v):=by
      rw [reindex23_multi,huv];rfl
    have hsome:=hback (mapCfg23 u) (mapCfg23 v) hm'
    rw [reindex23_step] at hsome
    simpa using hsome
  · right
    refine ⟨n,m,x,y,L,R,fun q a i j=>S (swap23 q) a i j,hL,hR,
      by simpa [swap23_0] using hS0,?_⟩
    intro q a s t i j hS
    obtain ⟨r,w,d,hM',hnext⟩:=hstep (swap23 q) a s t i j hS
    have hss:swap23 (swap23 q)=q:=by fin_cases q <;> decide
    have hssr:swap23 (swap23 r)=r:=by fin_cases r <;> decide
    simp only [reindex23,hss] at hM'
    cases hMq:M q a with
    | none=>simp [hMq] at hM'
    | some p =>
      rcases p with ⟨st,stmt⟩
      simp only [hMq,Option.map_some,Option.some.injEq,Prod.mk.injEq] at hM'
      rcases hM' with ⟨hst,rfl⟩
      cases st with
      | none=>simp at hst
      | some r0 =>
        simp only [Option.map_some,Option.some.injEq] at hst
        have hr0:r0=swap23 r:=by rw [← hst];fin_cases r0 <;> decide
        subst hr0
        refine ⟨swap23 r,w,d,rfl,?_⟩
        cases d <;> simpa [hssr] using hnext
def UsesOnly01 (tb:Table):Prop :=
  tb.t20=none∧tb.t21=none∧tb.t30=none∧tb.t31=none ∧
  (∀ q a m,tb.get q a=some m → m.state=0∨m.state=1)
theorem matches_reindex23 {M:Machine4} {tb:Table}
    (hm:Matches M tb) (h01:UsesOnly01 tb):Matches (reindex23 M) tb:=by
  intro q a m hget
  have hms:=h01.2.2.2.2 q a m hget
  have hq:q=0∨q=1:=by
    fin_cases q
    · exact Or.inl rfl
    · exact Or.inr rfl
    · fin_cases a <;> simp [Table.get,h01.1,h01.2.1] at hget
    · fin_cases a <;> simp [Table.get,h01.2.2.1,h01.2.2.2.1] at hget
  have hsq:swap23 q=q:=by rcases hq with rfl | rfl <;> decide
  have hsm:swap23 m.state=m.state:=by rcases hms with h | h <;> rw [h] <;> decide
  simp only [reindex23,hsq,hm q a m hget,Move.command,Option.map_some,hsm]
theorem histValid_reindex23 {M:Machine4} {hist:List HistItem}
    (hv:HistValid M hist)
    (h01:∀ h∈hist,h.c.state=0∨h.c.state=1) :
    HistValid (reindex23 M) hist:=by
  intro h hh
  have ⟨hle,hrun⟩:=hv h hh
  refine ⟨hle,?_⟩
  rw [← mapCfg23_init,reindex23_multi,hrun]
  have hs:swap23 h.c.state=h.c.state:=by
    rcases h01 h hh with hs | hs <;> rw [hs] <;> decide
  simp [mapCfg23,Position.view,hs]
def holes (tb:Table):Finset Key :=
  Finset.univ.filter fun k=>tb.get k.1 k.2=none
theorem holes_set (tb:Table) (q:State) (a:Symbol) (m:Move) :
    holes (tb.set q a m)=(holes tb).erase (q,a):=by
  ext ⟨q',a'⟩
  simp only [holes,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase]
  by_cases e:(q',a')=(q,a)
  · rcases Prod.mk.inj e with ⟨rfl,rfl⟩
    simp [Table.get_set_self]
  · simp [Table.get_set_ne tb m e,e]
def moves12:List Move :=
  [⟨0,0,false⟩,⟨0,0,true⟩,⟨0,1,false⟩,⟨0,1,true⟩,
   ⟨1,0,false⟩,⟨1,0,true⟩,⟨1,1,false⟩,⟨1,1,true⟩,
   ⟨2,0,false⟩,⟨2,0,true⟩,⟨2,1,false⟩,⟨2,1,true⟩]
def moves16:List Move :=
  [⟨0,0,false⟩,⟨0,0,true⟩,⟨0,1,false⟩,⟨0,1,true⟩,
   ⟨1,0,false⟩,⟨1,0,true⟩,⟨1,1,false⟩,⟨1,1,true⟩,
   ⟨2,0,false⟩,⟨2,0,true⟩,⟨2,1,false⟩,⟨2,1,true⟩,
   ⟨3,0,false⟩,⟨3,0,true⟩,⟨3,1,false⟩,⟨3,1,true⟩]
def movesAllowed (used2:Bool):List Move :=
  if used2 then moves16 else moves12
theorem mem_movesAllowed (used2:Bool) (m:Move) (h:used2=false → m.state≠3) :
    m∈movesAllowed used2:=by
  obtain ⟨q,a,d⟩:=m
  cases used2
  · have h3:=h rfl
    fin_cases q <;> fin_cases a <;> cases d <;> simp_all [movesAllowed,moves12]
  · fin_cases q <;> fin_cases a <;> cases d <;> simp [movesAllowed,moves16]
inductive StepResult where
  | rep
  | done
  | missing (q:State) (a:Symbol) (rem:ℕ) (cur:HistItem) (prev:List HistItem)
def stepLoop (tb:Table):ℕ → HistItem → List HistItem → StepResult
  | 0,_,_=>.done
  | rem+1,cur,prev =>
    match tb.get cur.c.state cur.c.head with
    | none=>.missing cur.c.state cur.c.head (rem+1) cur prev
    | some m =>
      let nc:=cur.c.move m
      let nstep:=cur.step+1
      let npos:=if m.left then cur.pos - 1 else cur.pos+1
      let ncur:HistItem:=⟨nstep,npos,nc⟩
      let nprev:=cur :: prev
      if (Nat.beq nstep 6 || Nat.beq nstep 12 || Nat.beq nstep 24 || Nat.beq nstep 48 || Nat.beq nstep 107) &&
          findRep tb ncur nprev then
        .rep
      else
        stepLoop tb rem ncur nprev
def checkMoves (f:Move → List ℕ → Option (List ℕ)):List Move → List ℕ → Option (List ℕ)
  | [],certs=>some certs
  | m :: ms,certs =>
    match f m certs with
    | none=>none
    | some rest=>checkMoves f ms rest
theorem checkMoves_each {f:Move → List ℕ → Option (List ℕ)} {ms:List Move}
    {a b:List ℕ} (h:checkMoves f ms a=some b) {m:Move} (hm:m∈ms) :
    ∃ x y,f m x=some y:=by
  induction ms generalizing a with
  | nil=>simp at hm
  | cons head tail ih =>
    unfold checkMoves at h
    cases hh:f head a with
    | none=>simp [hh] at h
    | some mid =>
      simp only [hh] at h
      rcases List.mem_cons.mp hm with rfl | ht
      · exact ⟨a,mid,hh⟩
      · exact ih h ht
theorem stepLoop_sound {M:Machine4} {tb:Table} (hm:Matches M tb)
    (hG:GoodMachine M)
    {used2:Bool} {rem:ℕ} {cur:HistItem} {prev:List HistItem}
    (hsum:cur.step+rem=107)
    (hv:HistValid M (cur :: prev))
    (h01:used2=false → UsesOnly01 tb∧∀ h∈cur :: prev,h.c.state=0∨h.c.state=1) :
    match stepLoop tb rem cur prev with
    | .rep=>False
    | .done=>True
    | .missing q a rem' cur' prev' =>
      tb.get q a=none∧cur'.c.state=q∧cur'.c.head=a ∧
      cur'.step+rem'=107∧0 < rem' ∧
      HistValid M (cur' :: prev') ∧
      (used2=false → UsesOnly01 tb∧∀ h∈cur' :: prev',h.c.state=0∨h.c.state=1):=by
  induction rem generalizing cur prev with
  | zero=>simp [stepLoop]
  | succ rem ih =>
    unfold stepLoop
    cases ht:tb.get cur.c.state cur.c.head with
    | none =>
      exact ⟨ht,rfl,rfl,hsum,Nat.succ_pos _,hv,h01⟩
    | some m =>
      simp only [ht]
      have ⟨hcur_le,hcur_run⟩:=hv cur (List.mem_cons_self ..)
      let ncur:HistItem:=⟨cur.step+1,if m.left then cur.pos - 1 else cur.pos+1,cur.c.move m⟩
      have hncur_run:M.multiStep (Machine.init []) (cur.step+1)=some ncur.c.view:=by
        rw [Machine.multiStep_succ,hcur_run]
        exact step_move hm cur.c m ht
      have hnv:HistValid M (ncur :: cur :: prev):=by
        intro h hh
        rcases List.mem_cons.mp hh with rfl | hh'
        · exact ⟨by dsimp [ncur];omega,hncur_run⟩
        · exact hv h hh'
      have hn01:used2=false → UsesOnly01 tb∧∀ h∈ncur :: cur :: prev,h.c.state=0∨h.c.state=1:=by
        intro hu
        have ⟨u,hprev01⟩:=h01 hu
        refine ⟨u,fun h hh=>?_⟩
        rcases List.mem_cons.mp hh with rfl | hh'
        · have hms:=u.2.2.2.2 cur.c.state cur.c.head m ht
          cases hd:m.left <;> simpa [ncur,Position.move,hd] using hms
        · exact hprev01 h hh'
      by_cases hrep:((Nat.beq (cur.step+1) 6 || Nat.beq (cur.step+1) 12 || Nat.beq (cur.step+1) 24 ||
          Nat.beq (cur.step+1) 48 || Nat.beq (cur.step+1) 107) && findRep tb ncur (cur :: prev))=true
      · rw [if_pos hrep]
        simp only [Bool.and_eq_true] at hrep
        exact findRepAux_sound hm hG.2.2 (by dsimp [ncur];omega) hv hrep.2
      · rw [if_neg hrep]
        exact ih (by dsimp [ncur];omega) hnv hn01
theorem usesOnly01_set {tb:Table} (h01:UsesOnly01 tb) {q:State} {a:Symbol} {m:Move}
    (hq:q=0∨q=1) (hm:m.state=0∨m.state=1) :
    UsesOnly01 (tb.set q a m):=by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rcases hq with rfl | rfl <;> fin_cases a <;> exact h01.1
  · rcases hq with rfl | rfl <;> fin_cases a <;> exact h01.2.1
  · rcases hq with rfl | rfl <;> fin_cases a <;> exact h01.2.2.1
  · rcases hq with rfl | rfl <;> fin_cases a <;> exact h01.2.2.2.1
  · intro q' a' m' hh
    by_cases e:(q',a')=(q,a)
    · rcases Prod.mk.inj e with ⟨rfl,rfl⟩
      rw [Table.get_set_self] at hh
      exact (Option.some.inj hh) ▸ hm
    · rw [Table.get_set_ne tb m e] at hh
      exact h01.2.2.2.2 q' a' m' hh
def limitedStep (stop:ℕ) (tb:Table):ℕ → HistItem → List HistItem → StepResult
  | 0,_,_=>.done
  | rem+1,cur,prev =>
    match tb.get cur.c.state cur.c.head with
    | none=>.missing cur.c.state cur.c.head (rem+1) cur prev
    | some m =>
      let nc:=cur.c.move m
      let nstep:=cur.step+1
      let npos:=if m.left then cur.pos - 1 else cur.pos+1
      let ncur:HistItem:=⟨nstep,npos,nc⟩
      let nprev:=cur :: prev
      if Nat.beq nstep stop &&
          findRep tb ncur nprev then
        .rep
      else
        limitedStep stop tb rem ncur nprev
theorem limitedStep_sound (stop:ℕ) {M:Machine4} {tb:Table} (hm:Matches M tb)
    (hG:GoodMachine M)
    {used2:Bool} {rem:ℕ} {cur:HistItem} {prev:List HistItem}
    (hsum:cur.step+rem=107)
    (hv:HistValid M (cur :: prev))
    (h01:used2=false → UsesOnly01 tb∧∀ h∈cur :: prev,h.c.state=0∨h.c.state=1) :
    match limitedStep stop tb rem cur prev with
    | .rep=>False
    | .done=>True
    | .missing q a rem' cur' prev' =>
      tb.get q a=none∧cur'.c.state=q∧cur'.c.head=a ∧
      cur'.step+rem'=107∧0 < rem' ∧
      HistValid M (cur' :: prev') ∧
      (used2=false → UsesOnly01 tb∧∀ h∈cur' :: prev',h.c.state=0∨h.c.state=1):=by
  induction rem generalizing cur prev with
  | zero=>simp [limitedStep]
  | succ rem ih =>
    unfold limitedStep
    cases ht:tb.get cur.c.state cur.c.head with
    | none =>
      exact ⟨ht,rfl,rfl,hsum,Nat.succ_pos _,hv,h01⟩
    | some m =>
      simp only [ht]
      have ⟨hcur_le,hcur_run⟩:=hv cur (List.mem_cons_self ..)
      let ncur:HistItem:=⟨cur.step+1,if m.left then cur.pos - 1 else cur.pos+1,cur.c.move m⟩
      have hncur_run:M.multiStep (Machine.init []) (cur.step+1)=some ncur.c.view:=by
        rw [Machine.multiStep_succ,hcur_run]
        exact step_move hm cur.c m ht
      have hnv:HistValid M (ncur :: cur :: prev):=by
        intro h hh
        rcases List.mem_cons.mp hh with rfl | hh'
        · exact ⟨by dsimp [ncur];omega,hncur_run⟩
        · exact hv h hh'
      have hn01:used2=false → UsesOnly01 tb∧∀ h∈ncur :: cur :: prev,h.c.state=0∨h.c.state=1:=by
        intro hu
        have ⟨u,hprev01⟩:=h01 hu
        refine ⟨u,fun h hh=>?_⟩
        rcases List.mem_cons.mp hh with rfl | hh'
        · have hms:=u.2.2.2.2 cur.c.state cur.c.head m ht
          cases hd:m.left <;> simpa [ncur,Position.move,hd] using hms
        · exact hprev01 h hh'
      by_cases hrep:(Nat.beq (cur.step+1) stop && findRep tb ncur (cur :: prev))=true
      · rw [if_pos hrep]
        simp only [Bool.and_eq_true] at hrep
        exact findRepAux_sound hm hG.2.2 (by dsimp [ncur];omega) hv hrep.2
      · rw [if_neg hrep]
        exact ih (by dsimp [ncur];omega) hnv hn01
def runPos (tb:Table):ℕ → Position → Option Position
  | 0,c=>some c
  | k+1,c =>
    match tb.get c.state c.head with
    | none=>none
    | some m=>runPos tb k (c.move m)
theorem runPos_sound {M:Machine4} {tb:Table} (hm:Matches M tb)
    (k:ℕ) (c:Position) {c':Position} (h:runPos tb k c=some c') :
    M.multiStep c.view k=some c'.view:=by
  induction k generalizing c with
  | zero =>
    simp only [runPos,Option.some.injEq] at h;subst h;rfl
  | succ k ih =>
    simp only [runPos] at h
    cases ht:tb.get c.state c.head with
    | none=>simp [ht] at h
    | some m =>
      simp only [ht] at h
      rw [multi_succ_front,step_move hm c m ht,Option.bind_some]
      exact ih (c.move m) h
theorem run_add (M:Machine4) (x:Cfg Symbol State) (m n:ℕ) :
    M.multiStep x (m+n)=(M.multiStep x m).bind (fun y=>M.multiStep y n):=by
  induction n with
  | zero=>simp
  | succ n ih =>
    rw [Nat.add_succ,Machine.multiStep_succ,ih]
    cases M.multiStep x m <;> simp
def witnessPos (tb:Table) (i:ℕ) (cur:HistItem) (prev:List HistItem):Option Position :=
  if cur.step ≤ i then runPos tb (i - cur.step) cur.c
  else
    match prev[cur.step - i - 1]? with
    | some h=>if h.step=i then some h.c else none
    | none=>none
theorem witnessPos_sound {M:Machine4} {tb:Table} (hm:Matches M tb)
    {i:ℕ} {cur:HistItem} {prev:List HistItem} (hv:HistValid M (cur :: prev))
    {c:Position} (ok:witnessPos tb i cur prev=some c) :
    M.multiStep (Machine.init []) i=some c.view:=by
  unfold witnessPos at ok
  split at ok
  · rename_i le
    have live:=(hv cur (List.mem_cons_self ..)).2
    have eq:cur.step+(i - cur.step)=i:=by omega
    exact eq ▸ (show M.multiStep (Machine.init []) (cur.step+(i - cur.step))=some c.view by
      rw [run_add,live,Option.bind_some]
      exact runPos_sound hm _ _ ok)
  · cases mem:prev[cur.step - i - 1]? with
    | none=>simp [mem] at ok
    | some h =>
      simp only [mem] at ok
      split at ok
      · rename_i time
        have eq:=Option.some.inj ok
        have live:=(hv h (List.mem_cons_of_mem _ (List.mem_of_getElem? mem))).2
        simpa only [time,eq] using live
      · contradiction
def checkWitness (tb:Table) (cur:HistItem) (prev:List HistItem) (i p width:ℕ) (mirror:Bool):Bool :=
  if 0 < p∧i+p ≤ 107 then
    match witnessPos tb i cur prev with
    | none=>false
    | some c =>
      if mirror then
        checkGuardedLeft tb.flip p c.state c.head (takePad width c.rs) c.ls
      else
        checkGuardedLeft tb p c.state c.head (takePad width c.ls) c.rs
  else false
theorem checkWitness_sound {M:Machine4} {tb:Table} (hm:Matches M tb)
    (hLoop:NoRepeatHyp M) {cur:HistItem} {prev:List HistItem} (hv:HistValid M (cur :: prev)) {i p width:ℕ} {mirror:Bool}
    (h:checkWitness tb cur prev i p width mirror=true):False:=by
  unfold checkWitness at h
  split at h
  · rename_i bounds
    cases hr:witnessPos tb i cur prev with
    | none=>simp [hr] at h
    | some c =>
      have live:M.multiStep (Machine.init []) i=some c.view:=witnessPos_sound hm hv hr
      cases mirror
      · simp only [hr,Bool.false_eq_true,↓reduceIte] at h
        exact hLoop i p c.state c.head true (takePad width c.ls) (ListBlank.mk c.rs)
          bounds.1 bounds.2 ⟨ListBlank.mk (c.ls.drop width),by
            simpa [Position.view,takePad_foldr_drop] using live⟩ (checkGuardedLeft_sound hm h)
      · simp only [hr,↓reduceIte] at h
        exact hLoop i p c.state c.head false (takePad width c.rs) (ListBlank.mk c.ls)
          bounds.1 bounds.2 ⟨ListBlank.mk (c.rs.drop width),by
            simpa [Position.view,takePad_foldr_drop] using live⟩ (checkGuardedRight_sound hm h)
  · contradiction
def witnessTable:ℕ:=0x200a010002de085960008680441b812a100431780244400612001c58004230010460c50a00205c00c040220220041480106400b1a81163e086960118420078f013e00008128036260460e802a1c0082c0021080081483140e08a0203103e0118580183800a15823c0600f16032600006170018600071b800a6a0118701300c0071702120a0c70382143a0041882300a04e8180367a0c9058024540d286001c4604593801e4a04897801e4c04492041e040898a01125010b01021264044ba81144400984020a5e0c80100206e0068f801c780419300284a1090684344609900804b0e04d040428060080e83b41005283801e2c08c81801f000c4888424200870401127600c46001056008a0052e0600d08801c5a08989002a120088803202a00a9802381008b000124140029a01185c1058b013a1000c06011a240c58a822e0c0c6838025360841382102200811800a4c0c7030022340079703260600e23010c3a0080480126200b86821a1e0880381241e00908802a180478900165600846003098045988344020009d000a5800d1103240a00985820c3601285800c4404a0180066000f0a80074800792801e1c0079a010e5408e0102400600d97802a9c0080d026614056880020cc0070e001cdc0079c001a6004392801aa00880b80165e0059e00202a005a08016aa005a400502600b3001203c08b8702084400a8b000e540088706b8060121906900604e0582302e00901802c0604a850002c60c48e0460041950181221c0cb01814c140009f00027a006898116320069581484a04a8181361408982812e040051303145409500023c0008e8080320604c8b842a0c1120102360608589010e400468e01040800699010c3e00b1380143404f0b832c0e04419000884002128222120051a811c34001a70006500449002080a00b118018700c40b820e3e043980290020d480001c60091060004581058900284604b0784300204e07802a2a00a09841c0208e82820c320830e821e360439e8238020480d035016042958010540088484340004e13800a5e0cc0082161c0c50a8028360078982360608c010330260079801204c08c0202340a0429904360804807822a080ca85051e1e10483013a14010040034100490c011c240538283101a10b060118440031882320608f06821c2404d848026640459101045008c018316060068c832a060478a0002d204888820c1400413859c0004510021c3a0458b012434000b5811a3811c01012a1a04591824a0a0009c811a4a08609801c6c08587000c4c0069300501a008940024620860d00285c0440f8018240041a82181c04214011634045a001166804592802a3e0019380204a0498980083a002118008420449b81183c0088a0026280c78002182e005170230100861200342c0c6058016240009b81303a00217805492000a38116560061e801c8a0093402300e04b848220260050a02381a007090410180821280026000c020002e000a0201480804e0281381808a8600343c08e00801c5e006268014a215f000104660868981301808488001a3a0039302200800696032c000ca0002280208804011a420c38981342c0421602184600615022c160c38b812e000850d821c1600d81823e1c08d040002820cc8c86544600aa581249a00c4f8038cc00e838210520440e02086e04f1d0226300498d80230e09e01842a3601e1b0124380198300c00c0c80601162409104003a1c000b600460c08c05014a000148304281c08d01032a1808784800a7408a8281222c0d185800c6000722001c9800735810c340080f80185a0878400067404118801c660052e802caa008328018ca16300000c8216f000024160058d0016640031585a40208a0e010c5608c0000424e014210016440c60c83180e0838b803efe0009982204600d0e80224408a0403301008b0401105600805803a160c4070014a00850c032c90098820330980098c00262e004a08012a20049e801a4208983810e5c04a87810e760439583141c0071a801672005a6811e1a0c6848110460c38f8016940498601321a0c48703520004e06014c200478e8334a804f82800e9008312022c0e08882000c4a04918821a1208991023e080839080303808a058012a60099b02401405180023c0e00c0b0018501050d0016581040d041c360051400203a00983001e2404b07031834005940022180c90900163c00e850034140840d00321404c840038140098582201a04180801c500088800301400889000a6e000818234020440c81401e045908138320cd07021e16047020126200051501162c04f008004420c582831e0a00109802e120010d0310301060f020c440490700202c00c0a003a32086030030000c60304241400a0e80025a005968122100838f812a3204a11002678007880212341100082220e0429781224204809012e200480d82181000998002a1c0448d01163e0c8040312180011a00265804908002e2800810001c280c50402087004c0c02203004f0e030e1600423801ca60062700164208499814c100498c002c2000a0b836a000820f002c240ca028030e6083978366020d380820e3208789811e2200a8482242e0c48a021a18088868136540c408011422084038226100c680821030104898022060480281244204b0080246404b03020a30108010028100c3030134000c489010c340c4038218220058f011e2a0c501842c020418f810c3e00316820a3e0050c820c3c0d201820c280091182162c00982002c1800197001842089028134140011700064a0848b8210360488501144c0c51303280408b818316240478801063800196000a5e0080d810e4e0080c81064004785801c2e0c58383300c10488820c4a0068a030e2010588012e020848a80183e0858800241e043168108000848903121c0090f01102608903801c2a0870701182e00707811e340830d030c3e0868b0108460071381280e047058220140c5038002080820e011c1e04803801a6000633841602086850116520468980029c04e008108260039580104c0440b00242c044100018460488902204200895001a680500201044a004248024880478b8004040cd018014080488d001e3a0060d03200800592010e380c410812c220448b02181a04782811e1c000988234120840e001e3c0091303141c0830e030c2c00787013208002188020260c70403241808682801cb00058d02241a0009b0220120029b0218220069d0322020049601083c00294801a5a005908016620059a0208360058c8002c80460d80025004f06010a4800497800e620039e822a0200c0381125e08f04801266004a180241204903801a9c0011381123e0068e020c3c0c508011c280840e82221c0470800064c00986021a2600799001450049068012720049281221a0450c80025e0051080241e0078a800a5a08507011a1c0450e801a4c0480681163a0480482304604a040218280858a820c200450c02241c0840c0008540078a02220c0070b002a280438d031e0c0090282142400705022414048050014380060e8012500c407802c840070c0234020460681182608504822c020418d802a300029800124800a88000a4c0c48581082800980002e0c0c40503101000410001a4000687030e240458e030c180009c00243200711821816005910136380060c02280a0438e8342020838a000e6000399820e420d68003240c0c5058312180078b001a2e0080a001c4204906810c2e0c601801a2e04588022a020448c0116280448e810e3200312800a4a0080683200210583800a5408a83000a4a0c681011a280049981300600708021c1804784001e0a0440b8012320058e030c4000214810c400888101242a008078008360040f83100a0088580026a0060a83180a04704011e0e089800124060080881201808702000c3a0019281181e0460c8010380c3080314180009a0136000019800123a0058881320404a0382320008409002c0e0071000143404282801c3c08b01820c2e0878280143e00592041c180448b001c3604706811c440c606012e0808a0380261204c09801e46005950318200850900281404b0601261004b0200201804b86001a240c40a80083000397820a2e08404011c1a08586811246046910014420438b820e360010e0214280c50c82121800a83010e2c0c90500025808c0081220c00808811026045098316160450b800a520418c030c1004c80030e1a0049a001c2408783811a2000394801494048080014320888000125604490010a4008902021e1a08a8680248c00191030e1e00083031a0600102031e0400295022200083898106440448c8010360c48303161e08b81821e0c0058e822806009068328000850880024c08c0602220a00410000c400860502241004903820c260c383833c0004c020110300860981201604a83801652088028228000040d02120200490813c0e046868012460448d83121600783011e1804884012a100c510001a340488680145600a05810a4a04508801a2004210011838001950318280c70a83140a0050b030c1c089000320140068a00103c0860200262204489022a04086848212200450a03121000807801a1600513020e20085840012460c70280181000989831e020009281141e0c701010a340c501810c32001918224000878081260c0050f82122604312810a3e0450a01122a003910228040020f822c04003110114260478502200e08981801c180040e800e4804a8280221a0049f02240c00112002014006868012921068002161a0058b8116280850700025e049048018220c600020c300030f001e3008705810a4e04589800e2c04489010c320438d01083a0c482800c3c0440a002424007080008400c3848322000049300182c00102800e3e0c500820a2a0078600280c0490481163404686800a460039c031006006830208320448e02102c000990224040c30c801c100078502121e0020b0014440488880064204687811e120840601181e082898020060428e011a2204505020a2c0c30501220e0440a8014240088380164c0411000025608901022604084858010440870380024604684000e4e08485820e3a0c388821a0c0438c030e040c801012a00089800324060c88180102e04605801a1c0028e0018580418d810c260030e0024100830b031c0608a81812406003940128100088580280e04b018002560048d80124e0058a011632088810130000019082140e0048b0012360078501044c04685810a440058c021a140470300183400589821c0c0040b020e1c0011180141e08585002a00001148014380c4060014480078402181e009058014220438f0310380430b811a1600705000c3408805011c1608505830e0a04981820e100820b01162004507011e0600310001828082890018240410f8220040040c020a280488100162c045878010300009280160a0048a831c020cd00832c020060701063200390800e5a00497011c10007868212120448a821c10084080120100080481161c0068801044608306800a4204800011820085040006080029180042c00392801e100428e821a08003900024000468302121804181800608049820214160049580200e0048e0124080420c010e280420d811a0a085840018200050a820c1e0030b00123c0010f01280a0068680043208389800e30084028122040488200161e0018e03180604703001c1808801021a0e0420802082a0438a02160c0418b010a2e0048f00122e0010a801a120848701200e006060002520028f8128060430a001a160c680001c1e0030d80080e0428d0014260010402120c0098300240e0c9000028000009381081a083888118100039100202608407020a220040a0118180428981121c08506000c320420780063c0038c000e380860301161804488821c0a08583810a300048c0216000c581011a10002908210140010381062c0028f0016280018e021812045068116120c682800c300850200083804505801026043080212100830a012c000050b800e3404980811222087808218080480180060604783801e060418a800a3a08284020e180060700122a0070101160e048018008280018f00200c0820901240204306000e3c04388021a000430a0004400410302101a00587820e1800507800c2a000900116160880082120c0070281101a0428a821e0604586801c0c088008012260028d80180e04780810a2c08383820e1404389801020005860110200840781102200584001e0c00880011e0a0058501280204603821c06083878012080c481800e38046040118160038a020c2204503800a3208381801814000918008240010e00200a08288810e240018d01220008405011c040428c001024002008108160828580121c007038110140020d80023e0c48000082c08286000e3400489810c0e04683011c0800588020a1c084030116120430701043a00505020c0808700800c220460201160a004840120080428a001614006848012200048802140c04485811410007040218000060581161400508001a0a00106820a1e0418302100000606821a020038902082008781020e16086018014120050680161a0020801082c046818006360008402081e08286020c2600108820c0a0840001062808701810a2600583020e100040a82160604486000c2e0c58001082a0040701121c08281000e2c0020c82100404309000a32044040104340850081060a04189010a1e0868102081a00483800a2e04204810a0608501800a2a04485811c02084818216080868101120800683810a220870002080c04504810a02043888006320440381160804308021604000908012180030a800c240028d800e20045060010200420181160c0018c001e00044070118080028a01062604483011a080830582140a047010108080008f81121208383811e060040280140c04603010e1e0418800023a001070002100830701043000487020c1200307011018082050016120420280121604304010e1604407810e1a0040502101208402811a000448401042c0028b80023404382000e240820401120e004048218020068101140a0008e00141a0040301200200207810e1c042880112180038a020a160850082120a0020201140e0020600181004209800e1c0010d00101c0828480062e08580010622001830008280010c00160e0468180101a0828200180e08283000c240830381140a002828118020430500062c04405020c180038780081400486820e020448280062800183800a240410400080a042868008060028800140c00582800c0c0028000200000505810c000008d021804083010012160038201042804187011c0004780010c0004208010e1a00304010a1800307810e0e04187001c000028981061000602800c1604384810a1c00209811602002048118040038800101404402010c1c08401800a1c085010014100438400062a0038480062400288000c2200385800e1a04385800c1a0008c000216083820004120038300042c00406000c18043068018040440301101000483001210004820014080848181061800189810a16042838002160430101042400287010a040008c010e020018881140600286000e1404581811604043838016040038680022c04601800c080428501081c0010a810a120018780022804184000a1a08480010c140068000022e00184000610002080006200420381061404680800a140040200080e0050101061400282010c0a04402800a1000404010c0e04500010a0c00305020e040020701140400403010c100458080021804284010414041860104200460001081800285000c100010581120600185000e10001878006180448100042400383800a0e043820002280448081100604381800a0604480810c0a00089000c0000283810a08003820018000030201081404500810e000410781100000206000422004810104180018500061a00088000218042040002240430101100200087801004003030016000010600041c0438100081000205000a100440100021e0030100022000500000e020038100100000480
def witnessAt (tag:ℕ):ℕ:=(witnessTable >>> (22 * (tag - 2))) &&& 0x3fffff
def checkTag (tb:Table) (cur:HistItem) (prev:List HistItem) (tag:ℕ):Bool :=
  let v:=witnessAt tag
  checkWitness tb cur prev (v &&& 127) ((v >>> 7) &&& 127) ((v >>> 14) &&& 127) (v.testBit 21)
def readTag (code:ℕ):ℕ :=
  let low:=code &&& 15
  if low < 3 then low else if low < 15 then 3+16 * (low - 3)+((code >>> 4) &&& 15)
  else (code >>> 4) &&& 4095
def advance (code:ℕ) (rest:List ℕ):List ℕ :=
  let low:=code &&& 15
  let next:=code >>> (if low < 3 then 4 else if low < 15 then 8 else 16)
  if next=1 then rest else next :: rest
def advisedStep (tag:ℕ) (tb:Table) (rem:ℕ) (cur:HistItem) (prev:List HistItem):StepResult :=
  if tag=0 then limitedStep 0 tb rem cur prev
  else if tag=1 then .done
  else if checkTag tb cur prev tag then .rep else .done
theorem advisedStep_sound (tag:ℕ) {M:Machine4} {tb:Table} (hm:Matches M tb)
    (hG:GoodMachine M)
    {used2:Bool} {rem:ℕ} {cur:HistItem} {prev:List HistItem}
    (hsum:cur.step+rem=107)
    (hv:HistValid M (cur :: prev))
    (h01:used2=false → UsesOnly01 tb∧∀ h∈cur :: prev,h.c.state=0∨h.c.state=1) :
    match advisedStep tag tb rem cur prev with
    | .rep=>False
    | .done=>True
    | .missing q a rem' cur' prev' =>
      tb.get q a=none∧cur'.c.state=q∧cur'.c.head=a ∧
      cur'.step+rem'=107∧0 < rem' ∧
      HistValid M (cur' :: prev') ∧
      (used2=false → UsesOnly01 tb∧∀ h∈cur' :: prev',h.c.state=0∨h.c.state=1):=by
  by_cases hz:tag=0
  · simpa only [advisedStep,if_pos hz] using limitedStep_sound 0 hm hG hsum hv h01
  · by_cases ho:tag=1
    · simp [advisedStep,hz,ho]
    · by_cases hw:checkTag tb cur prev tag=true
      · simp only [advisedStep,if_neg hz,if_neg ho,if_pos hw]
        exact checkWitness_sound hm hG.2.2 hv hw
      · simp [advisedStep,hz,ho,hw]
def guidedTree:ℕ → Bool → Table → ℕ → HistItem → List HistItem → List ℕ → Option (List ℕ)
  | 0,_,_,_,_,_,_=>none
  | _+1,_,_,_,_,_,[]=>none
  | holesLeft+1,used2,tb,rem,cur,prev,code :: certs =>
    match advisedStep (readTag code) tb rem cur prev with
    | .rep=>some (advance code certs)
    | .done =>
      match certs with
      | []=>none
      | v :: rest=>if checkCertificate tb v then some (advance code rest) else none
    | .missing q a rem' cur' prev' =>
      if Nat.beq holesLeft 0 then some (advance code certs)
      else
        checkMoves (fun m rest =>
          guidedTree holesLeft (used2 || Nat.beq m.state.val 2) (tb.set q a m) rem' cur' prev' rest)
          (movesAllowed used2) (advance code certs)
theorem guidedTree_sound {holesLeft:ℕ} {used2:Bool} {tb:Table}
    {rem:ℕ} {cur:HistItem} {prev:List HistItem} {a b:List ℕ}
    (hCount:(holes tb).card ≤ holesLeft)
    (hCheck:guidedTree holesLeft used2 tb rem cur prev a=some b) :
    ∀ M:Machine4,GoodMachine M → Matches M tb →
      cur.step+rem=107 →
      HistValid M (cur :: prev) →
      (used2=false → UsesOnly01 tb∧∀ h∈cur :: prev,h.c.state=0∨h.c.state=1) →
      GoalProp M:=by
  induction holesLeft generalizing used2 tb rem cur prev a b with
  | zero=>simp [guidedTree] at hCheck
  | succ holesLeft ih =>
    intro M hG hm hsum hv hu
    cases a with
    | nil=>simp [guidedTree] at hCheck
    | cons code a =>
      unfold guidedTree at hCheck
      have hstep:=advisedStep_sound (readTag code) hm hG hsum hv hu
      cases hsl:advisedStep (readTag code) tb rem cur prev with
      | rep=>rw [hsl] at hstep;exact False.elim hstep
      | done =>
        simp only [hsl] at hCheck
        cases a with
        | nil=>simp at hCheck
        | cons v rest =>
          simp only [hsl] at hCheck
          split at hCheck
          · rename_i hcert
            exact Or.inr (certificate_to_FAR hm hcert)
          · simp at hCheck
      | missing q a rem' cur' prev' =>
        simp only [hsl] at hCheck hstep
        obtain ⟨hnone,hq_eq,ha_eq,hsum',hrem_pos,hv',hu'⟩:=hstep
        have hcur'_run:=(hv' cur' (List.mem_cons_self ..)).2
        have hM_def:∃ q' z,M q a=some (some q',z):=by
          rcases hG.2.1 q a with hMnone | hMsome
          · have hnone_next:M.multiStep (Machine.init []) (cur'.step+1)=none:=by
              rw [Machine.multiStep_succ,hcur'_run]
              simp [Machine.step,Position.view,hq_eq,ha_eq,hMnone]
            have h107:=Machine.multiStep_eq_none_mono hnone_next (by omega:cur'.step+1 ≤ 107)
            obtain ⟨q0,t0,hrun107⟩:=hG.1
            rw [h107] at hrun107
            contradiction
          · exact hMsome
        obtain ⟨q',⟨w,d⟩,hMqa⟩:=hM_def
        split at hCheck
        · rename_i h0
          have h0':holesLeft=0:=Nat.eq_of_beq_eq_true h0
          have hmem:(q,a)∈holes tb:=by simp [holes,hnone]
          have hcard1:(holes tb).card=1 :=
            le_antisymm (by omega) (Finset.card_pos.mpr ⟨_,hmem⟩)
          have hAllDef:∀ qm am,∃ r z,M qm am=some (some r,z):=by
            intro qm am
            rcases hG.2.1 qm am with hMmiss | hMsome
            · have hqm_mem:(qm,am)∈holes tb:=by
                simp only [holes,Finset.mem_filter,Finset.mem_univ,true_and]
                cases hget:tb.get qm am with
                | none=>rfl
                | some m =>
                  have:=hm qm am m hget
                  rw [hMmiss] at this
                  simp [Move.command] at this
              have heq_key:(qm,am)=(q,a):=by
                have hsub:({(q,a)}:Finset Key)⊆holes tb:=Finset.singleton_subset_iff.mpr hmem
                have hEq:=Finset.eq_of_subset_of_card_le hsub (by simp [hcard1])
                rw [← hEq,Finset.mem_singleton] at hqm_mem
                exact hqm_mem
              rcases Prod.mk.inj heq_key with ⟨rfl,rfl⟩
              rw [hMmiss] at hMqa
              contradiction
            · exact hMsome
          left
          refine ⟨1,by decide,fun u v huv=>?_⟩
          rw [Machine.multiStep_one] at huv
          rcases u with ⟨u_st,u_tp⟩
          cases u_st with
          | none=>simp [Machine.step] at huv
          | some q0 =>
            rcases hAllDef q0 u_tp.head with ⟨q1,z1,hMq0⟩
            simp only [Machine.step,hMq0,Option.map_some,Option.some.injEq] at huv
            subst huv
            rcases hAllDef q1 (Tape.move z1.dir (Tape.write z1.symbol u_tp)).head with ⟨q2,z2,hMq1⟩
            simp [Machine.step,hMq1]
        · let m:Move:=⟨q',w,match d with | .left=>true | .right=>false⟩
          have hm_cmd:M q a=m.command:=by
            cases d <;> simpa [m,Move.command] using hMqa
          have hmem_hole:(q,a)∈holes tb:=by simp [holes,hnone]
          have hcard_next:(holes (tb.set q a m)).card ≤ holesLeft:=by
            rw [holes_set,Finset.card_erase_of_mem hmem_hole]
            omega
          by_cases hswap:used2=false∧q'=3
          · rcases hswap with ⟨hu2,rfl⟩
            have ⟨h01,hprev01⟩:=hu' hu2
            let m2:Move:=⟨2,w,match d with | .left=>true | .right=>false⟩
            have hmem_m2:m2∈movesAllowed used2:=mem_movesAllowed used2 m2 (by simp [m2])
            obtain ⟨x,y,hxy⟩:=checkMoves_each hCheck hmem_m2
            have hq01:q=0∨q=1:=hq_eq ▸ hprev01 cur' (List.mem_cons_self ..)
            have hsq:swap23 q=q:=by rcases hq01 with rfl | rfl <;> decide
            have hM2qa:(reindex23 M) q a=m2.command:=by
              cases d <;> simp [reindex23,hsq,hm_cmd,m,m2,Move.command,swap23_3]
            have hcard2:(holes (tb.set q a m2)).card ≤ holesLeft:=by
              rw [holes_set,Finset.card_erase_of_mem hmem_hole]
              omega
            exact goalProp_of_reindex23 (ih hcard2 hxy (reindex23 M) (goodMachine_reindex23 hG)
              (matches_set (matches_reindex23 hm h01) hM2qa) hsum'
              (histValid_reindex23 hv' hprev01) (by simp [m2]))
          · have hmem_m:m∈movesAllowed used2 :=
              mem_movesAllowed used2 m (fun hu2 h3=>hswap ⟨hu2,h3⟩)
            obtain ⟨x,y,hxy⟩:=checkMoves_each hCheck hmem_m
            refine ih hcard_next hxy M hG (matches_set hm hm_cmd) hsum' hv' ?_
            intro hnext_u2
            simp only [Bool.or_eq_false_iff] at hnext_u2
            have ⟨h01,hprev01⟩:=hu' hnext_u2.1
            have hq01:q=0∨q=1:=hq_eq ▸ hprev01 cur' (List.mem_cons_self ..)
            have hm01:m.state=0∨m.state=1:=by
              have hne2:q'≠2:=by intro h2;subst h2;simp [m] at hnext_u2
              have hne3:q'≠3:=fun h3=>hswap ⟨hnext_u2.1,h3⟩
              fin_cases q' <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl hne2 | exact absurd rfl hne3
            exact ⟨usesOnly01_set h01 hq01 hm01,hprev01⟩
def TreeValid (tb:Table) (used2:Bool) (rem:ℕ) (cur:HistItem) (prev:List HistItem):Prop :=
  ∀ M:Machine4,GoodMachine M → Matches M tb →
    cur.step+rem=107 →
    HistValid M (cur :: prev) →
    (used2=false → UsesOnly01 tb∧∀ h∈cur :: prev,h.c.state=0∨h.c.state=1) →
    GoalProp M
theorem branch_one {tb:Table} {used2:Bool} {rem:ℕ} {cur:HistItem} {prev:List HistItem}
    {q:State} {a:Symbol} {rem':ℕ} {cur':HistItem} {prev':List HistItem}
    (hsl:stepLoop tb rem cur prev=.missing q a rem' cur' prev')
    (hChildren:∀ m∈movesAllowed used2,
      TreeValid (tb.set q a m) (used2 || Nat.beq m.state.val 2) rem' cur' prev') :
    TreeValid tb used2 rem cur prev:=by
  intro M hG hm hsum hv hu
  have hstep:=stepLoop_sound hm hG hsum hv hu
  simp only [hsl] at hstep
  obtain ⟨hnone,hq_eq,ha_eq,hsum',hrem_pos,hv',hu'⟩:=hstep
  have hcur'_run:=(hv' cur' (List.mem_cons_self ..)).2
  have hM_def:∃ q' z,M q a=some (some q',z):=by
    rcases hG.2.1 q a with hMnone | hMsome
    · have hnone_next:M.multiStep (Machine.init []) (cur'.step+1)=none:=by
        rw [Machine.multiStep_succ,hcur'_run]
        simp [Machine.step,Position.view,hq_eq,ha_eq,hMnone]
      have h107:=Machine.multiStep_eq_none_mono hnone_next (by omega:cur'.step+1 ≤ 107)
      obtain ⟨q0,t0,hrun107⟩:=hG.1
      rw [h107] at hrun107
      contradiction
    · exact hMsome
  obtain ⟨q',⟨w,d⟩,hMqa⟩:=hM_def
  let m:Move:=⟨q',w,match d with | .left=>true | .right=>false⟩
  have hm_cmd:M q a=m.command:=by cases d <;> simpa [m,Move.command] using hMqa
  by_cases hswap:used2=false∧q'=3
  · rcases hswap with ⟨hu2,rfl⟩
    have ⟨h01,hprev01⟩:=hu' hu2
    let m2:Move:=⟨2,w,match d with | .left=>true | .right=>false⟩
    have hmem_m2:m2∈movesAllowed used2:=mem_movesAllowed used2 m2 (by simp [m2])
    have hq01:q=0∨q=1:=hq_eq ▸ hprev01 cur' (List.mem_cons_self ..)
    have hsq:swap23 q=q:=by rcases hq01 with rfl | rfl <;> decide
    have hM2qa:(reindex23 M) q a=m2.command:=by
      cases d <;> simp [reindex23,hsq,hm_cmd,m,m2,Move.command,swap23_3]
    exact goalProp_of_reindex23 (hChildren m2 hmem_m2 (reindex23 M) (goodMachine_reindex23 hG)
      (matches_set (matches_reindex23 hm h01) hM2qa) hsum'
      (histValid_reindex23 hv' hprev01) (by simp [m2]))
  · have hmem_m:m∈movesAllowed used2 :=
      mem_movesAllowed used2 m (fun hu2 h3=>hswap ⟨hu2,h3⟩)
    refine hChildren m hmem_m M hG (matches_set hm hm_cmd) hsum' hv' ?_
    intro hnext_u2
    simp only [Bool.or_eq_false_iff] at hnext_u2
    have ⟨h01,hprev01⟩:=hu' hnext_u2.1
    have hq01:q=0∨q=1:=hq_eq ▸ hprev01 cur' (List.mem_cons_self ..)
    have hm01:m.state=0∨m.state=1:=by
      have hne2:q'≠2:=by intro h2;subst h2;simp [m] at hnext_u2
      have hne3:q'≠3:=fun h3=>hswap ⟨hnext_u2.1,h3⟩
      fin_cases q' <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl hne2 | exact absurd rfl hne3
    exact ⟨usesOnly01_set h01 hq01 hm01,hprev01⟩
structure SearchNode where
  tb:Table
  used:Bool
  rem:ℕ
  cur:HistItem
  prev:List HistItem
namespace SearchNode
def Valid (n:SearchNode):Prop :=
  TreeValid n.tb n.used n.rem n.cur n.prev
def result (n:SearchNode):StepResult:=stepLoop n.tb n.rem n.cur n.prev
def branches (n:SearchNode):Bool :=
  match n.result with
  | .missing ..=>true
  | _=>false
def child (n:SearchNode) (m:Move):SearchNode :=
  match n.result with
  | .missing q a r c p=>⟨n.tb.set q a m,n.used || Nat.beq m.state.val 2,r,c,p⟩
  | _=>n
def atMove (n:SearchNode) (i:ℕ):SearchNode :=
  n.child ⟨⟨i / 4 % 4,Nat.mod_lt _ (by decide)⟩,⟨i / 2 % 2,Nat.mod_lt _ (by decide)⟩,i % 2 == 1⟩
theorem check (n:SearchNode) (fuel:ℕ) (certs:List ℕ) (hCount:(holes n.tb).card ≤ fuel)
    (ok:guidedTree fuel n.used n.tb n.rem n.cur n.prev certs=some []):n.Valid :=
  guidedTree_sound hCount ok
theorem split (n:SearchNode) (h:n.branches=true)
    (children:∀ m∈movesAllowed n.used,(n.child m).Valid):n.Valid:=by
  cases hs:n.result with
  | rep=>simp [branches,hs] at h
  | done=>simp [branches,hs] at h
  | missing q a r c p =>
    unfold Valid
    apply branch_one (q:=q) (a:=a) (rem':=r) (cur':=c) (prev':=p) hs
    intro m hm
    simpa only [child,hs,Valid] using children m hm
theorem cover12 (n:SearchNode) (branching:n.branches=true) (used:n.used=false)
    (h0:(n.atMove 0).Valid)
    (h1:(n.atMove 1).Valid)
    (h2:(n.atMove 2).Valid)
    (h3:(n.atMove 3).Valid)
    (h4:(n.atMove 4).Valid)
    (h5:(n.atMove 5).Valid)
    (h6:(n.atMove 6).Valid)
    (h7:(n.atMove 7).Valid)
    (h8:(n.atMove 8).Valid)
    (h9:(n.atMove 9).Valid)
    (h10:(n.atMove 10).Valid)
    (h11:(n.atMove 11).Valid)
    : n.Valid:=by
  apply n.split branching
  intro m hm
  simp only [movesAllowed,used,moves12,Bool.false_eq_true,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
theorem cover16 (n:SearchNode) (branching:n.branches=true) (used:n.used=true)
    (h0:(n.atMove 0).Valid)
    (h1:(n.atMove 1).Valid)
    (h2:(n.atMove 2).Valid)
    (h3:(n.atMove 3).Valid)
    (h4:(n.atMove 4).Valid)
    (h5:(n.atMove 5).Valid)
    (h6:(n.atMove 6).Valid)
    (h7:(n.atMove 7).Valid)
    (h8:(n.atMove 8).Valid)
    (h9:(n.atMove 9).Valid)
    (h10:(n.atMove 10).Valid)
    (h11:(n.atMove 11).Valid)
    (h12:(n.atMove 12).Valid)
    (h13:(n.atMove 13).Valid)
    (h14:(n.atMove 14).Valid)
    (h15:(n.atMove 15).Valid)
    : n.Valid:=by
  apply n.split branching
  intro m hm
  simp only [movesAllowed,used,moves16,Bool.false_eq_true,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
end SearchNode
private def nb11_12:SearchNode:=SearchNode.mk ⟨some ⟨1,0,false⟩,none,some ⟨2,1,true⟩,none,some ⟨3,0,false⟩,none,none,none⟩ true 105 ⟨2,128,⟨2,[],0,[1]⟩⟩ [⟨1,129,⟨1,[],0,[]⟩⟩,⟨0,128,⟨0,[],0,[]⟩⟩]
private def nb11_12_6:SearchNode:=nb11_12.atMove 6
private def nb11_13:SearchNode:=SearchNode.mk ⟨some ⟨1,0,false⟩,none,some ⟨2,1,true⟩,none,some ⟨3,0,true⟩,none,none,none⟩ true 105 ⟨2,128,⟨2,[],0,[1]⟩⟩ [⟨1,129,⟨1,[],0,[]⟩⟩,⟨0,128,⟨0,[],0,[]⟩⟩]
private def nb11_13_2:SearchNode:=nb11_13.atMove 2
private structure BranchChecks1:Prop where
  vb11_12_0:(nb11_12.atMove 0).Valid
  vb11_12_1:(nb11_12.atMove 1).Valid
  vb11_12_2:(nb11_12.atMove 2).Valid
  vb11_12_3:(nb11_12.atMove 3).Valid
  vb11_12_4:(nb11_12.atMove 4).Valid
  vb11_12_5:(nb11_12.atMove 5).Valid
  vb11_12_6_0:(nb11_12_6.atMove 0).Valid
  vb11_12_6_1:(nb11_12_6.atMove 1).Valid
  vb11_12_6_2:(nb11_12_6.atMove 2).Valid
  vb11_12_6_3:(nb11_12_6.atMove 3).Valid
  vb11_12_6_4:(nb11_12_6.atMove 4).Valid
  vb11_12_6_5:(nb11_12_6.atMove 5).Valid
  vb11_12_6_6:(nb11_12_6.atMove 6).Valid
  vb11_12_6_7:(nb11_12_6.atMove 7).Valid
  vb11_12_6_8:(nb11_12_6.atMove 8).Valid
  vb11_12_6_9:(nb11_12_6.atMove 9).Valid
  vb11_12_6_10:(nb11_12_6.atMove 10).Valid
  vb11_12_6_11:(nb11_12_6.atMove 11).Valid
  vb11_12_6_12:(nb11_12_6.atMove 12).Valid
  vb11_12_6_13:(nb11_12_6.atMove 13).Valid
  vb11_12_6_14:(nb11_12_6.atMove 14).Valid
  vb11_12_6_15:(nb11_12_6.atMove 15).Valid
  vb11_12_7:(nb11_12.atMove 7).Valid
  vb11_12_8:(nb11_12.atMove 8).Valid
  vb11_12_9:(nb11_12.atMove 9).Valid
  vb11_12_10:(nb11_12.atMove 10).Valid
  vb11_12_11:(nb11_12.atMove 11).Valid
  vb11_12_12:(nb11_12.atMove 12).Valid
  vb11_12_13:(nb11_12.atMove 13).Valid
  vb11_12_14:(nb11_12.atMove 14).Valid
  vb11_12_15:(nb11_12.atMove 15).Valid
  vb11_13_0:(nb11_13.atMove 0).Valid
  vb11_13_1:(nb11_13.atMove 1).Valid
  vb11_13_2_0:(nb11_13_2.atMove 0).Valid
  vb11_13_2_1:(nb11_13_2.atMove 1).Valid
  vb11_13_2_2:(nb11_13_2.atMove 2).Valid
  vb11_13_2_3:(nb11_13_2.atMove 3).Valid
  vb11_13_2_4:(nb11_13_2.atMove 4).Valid
  vb11_13_2_5:(nb11_13_2.atMove 5).Valid
  vb11_13_2_6:(nb11_13_2.atMove 6).Valid
  vb11_13_2_7:(nb11_13_2.atMove 7).Valid
  vb11_13_2_8:(nb11_13_2.atMove 8).Valid
  vb11_13_2_9:(nb11_13_2.atMove 9).Valid
  vb11_13_2_10:(nb11_13_2.atMove 10).Valid
  vb11_13_2_11:(nb11_13_2.atMove 11).Valid
  vb11_13_2_12:(nb11_13_2.atMove 12).Valid
  vb11_13_2_13:(nb11_13_2.atMove 13).Valid
  vb11_13_2_14:(nb11_13_2.atMove 14).Valid
  vb11_13_2_15:(nb11_13_2.atMove 15).Valid
  vb11_13_3:(nb11_13.atMove 3).Valid
  vb11_13_4:(nb11_13.atMove 4).Valid
  vb11_13_5:(nb11_13.atMove 5).Valid
  vb11_13_6:(nb11_13.atMove 6).Valid
  vb11_13_7:(nb11_13.atMove 7).Valid
  vb11_13_8:(nb11_13.atMove 8).Valid
  vb11_13_9:(nb11_13.atMove 9).Valid
  vb11_13_10:(nb11_13.atMove 10).Valid
  vb11_13_11:(nb11_13.atMove 11).Valid
  vb11_13_12:(nb11_13.atMove 12).Valid
  vb11_13_13:(nb11_13.atMove 13).Valid
  vb11_13_14:(nb11_13.atMove 14).Valid
  vb11_13_15:(nb11_13.atMove 15).Valid
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checkedBranches1:BranchChecks1:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact SearchNode.check _ 4 [0x11baf] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 4 [0x11baf] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 4 [0x11baf] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 4 [0x15500011773738322200c5aa0c8585850,0x500a04210860,0x11c3f373f12e6f34af1194f1194f00000,0x501204210860,0x501204210860,0x501204210860,
      0x10c30330d6179373123320000011c3f0,0x501204210860,0x500a04210860,0x10125f28effd1fd10c7f10c7f000e7,0x501204210860,0x501204210860,
      0x501204210860,0x186e3e3e30163f94d59400f0f05d111ff,0x501204210860,0x110100690669065b46464619bf4e8787,0x212008480021,0x212008480021,
      0x1e3e3e30950951a10e8fc4eb313f1a6b9,0x242008480021,0x242008480021,0x139830c710060065b4646463e4e4e8786,0x10080022000820020800804020110002400080da2,0x10740741a1c550755268f66e5020af83,
      0x100000000701a1000235fd6a6d61e31e3,0x504204210860,0x504204210860,0x504204210860,0x10b3b3a30303030c57407400007f400e5,0x11a18ff494a49179fd618ffd66b01d8f0,
      0x1144f19bf17ef17efec0e0e0e0ee01e,0x1d30f1f138f0f1f2d5fdd2c3f11bf11bf,0x10013b3a303030301463146335d3d3,0x11a1c3f49db491e7f7ea6b90f3f0247f,0x1a303030301463146335d3d3d313ac01e,0x10156f1a164f4e1d91c4fd61d600000b3,
      0x2211044810a1,0x2221084810a1,0x11a164f494a491f9fd61d600000531f,0x2211044810a1,0x1bb1e7f2d6f1c4fee13a00000003bcf,0x2211044810a1,
      0x1063e76335d3d3d327cf02d7f2d5f164f,0x101eef0f5f164f01b3f1eb0dd0daf0000,0x284202482121,0x1939b0126f003434e823232300cff0f2f,0x1a4d3107f9b02be70f5f49b7492daf931,0x2211084810a1,
      0x1890b5005334ed23052304764476438d3,0x1d353100f02be7164915af4904fb0425,0x10d5b3a303030302304764476465d3a4,0x1a92136f20231b7fa4392353333330f1f,0x100b6340dc320afc72d02d00f1f94d594,0x1a9e3136fe30000e7049049093b793000,
      0x1d3114f07114f1a2d023bf00fdfd6a6d6,0x107a4070735c4c4c40d6d5b3a30303030,0x164b864001cc705b05b094d59400000d3,0x1010bf00fdf109f2a115fd819136f190,0x13313013b3a3030303003cce3c107f2d,0x103396096b38903b503005d3222353333,
      0x113b3a3030303053265327ed262262033,0x10030030a4d3c4c4c435c4c4c413164f,0x133047b86526c426c416c446c496096b3,0x1472bf4127fe7160e6004fb04258933b5] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 4 [0x1286f] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 4 [0x120ff] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 3 [0x10000550000ccf377373c322202323230,0x109b0290450ad12a875ae35ae30593434,0x500a04210860,0x1207443744355c3c3c303773730222046,0x1022207443744355c3c3c30377373022,0x1030303038043364355c3c3c319373773,
      0x1003030301463146335c3f4c3054b3b30,0x1f303d30301463146335c3f4c3054d5b3,0x1200d50000a40063756394c32c30540b3,0x11475147502f4] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 3 [0x100004b000ad111f2a3a0e4545450e30,0x1d80019adce2a11ff0e8f19cb190e3,0x1115cf125f1223f1223f02a87000107f,0x501204210860,0x501204210860,0x501204210860,
      0x1d9d90e9f1919190ad00001dd0dd1d2f,0x501204210860,0x10451cdf9a126f9a0cafebebeb2d219f,0x109a0cafebebeb0219f0d90e9f191919,0x1eb259f111f111f3acc45454502909a,0x13a04504509b126f090f5f094beb10df,
      0x1461b090090eb0eb0099] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 3 [0x10e30d1f1a687c415bf289f1902303230,0x500a04210860,0x1000d54d5b3f40303030340001a0dafe3,0x12020d37d573f4a4173f190590000350,0x1774355c3c3c303773730222007507529,0x143364355c3c3c3193737730222003043,
      0x1f36335c3f4c3775454b300303030b60,0x1756394c32c30540b3f303d303068063,0x1c30f30930330ad37a67302020063] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 3 [0x10e0e0000055000190eef7373e322200,0x100000dd000173f292f0e6f17ef0c7f0e,0x1d573d3e30e70250450c3ba3373d42332,0x100fcf1ce0115f1fdfba1ba10e10e0,0x501204210860,0x501204210860,
      0x501204210860,0x501204210860,0x1ebeb140f219fd9d99d19191900d00fcf,0x1223fa6d9d40247f003c9a3c9a0cafeb,0x10d4e30e30950951a1c3f0c40f0f117f,0x12b4539450c7290001a0070023bf0a6,
      0x110e0740741a1c5507551caf08e50f5f,0x504210210860,0x1f42b00e8f0000001ce0115f0ba0ba00e,0x504210210860,0x1744674469900725ebcae5] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 3 [0x1cb377373d422205a593434a42323230,0x117ef377373e622207443744355c3c3c3,0x1c3d9373773d422207443744355c3c3c3,0x154b3b384030303038d943364355c3c3,0x1b36603030301463146335c3f4c314ef,0x100300301463146335c3f4c3132f54d5,
      0x1660eb008463756394c373c3f354d3b3,0x1147514754673f4739907d5a4] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 3 [0x1157f] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 3 [0x10230000350005a54d5b3330303030230,0x107507515bf370375aa4d507c420d9f2,0x14355c3c3c3cb377373d422205a59d534,0x155c3c3c310ef373773d42220544d4377,0x1c3775454b3840303030b610ef433643,0x1f354d3b30030030687763f36335c3f4,
      0x1a48463756394c337c3] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 3 [0x198000001000bc1bcfc98515f15700,0x501a02318860,0x501a02310860,0x501a02318860,0x100f7f1014ff0cefbc6a186f189f10ecf,0x501204208860,
      0x3db3000f6cc001f5304d5e6603cc1e60f30799357bab9f3003cc1e60f37980799e60079bcc01e6314c4,0x10527f0463a3f112bcf455f189f570000,0x501a02310860,0x501a02318860,0x16a10dfeb4a6fbb98048cf01acf0154f,0x16afc01aaf0261f9711ff0130f0cefca,
      0x13a3f041bf01bff02e1884688bc0ceffd,0x3db3000f6cc001f5303e2e66001e7e60f30798f3099c6f3003cfcc00fa98007b660008118001e6314c4,0x1142f1bcf1f9f1aef1f9f1bbf2f4f274f,0x1c4224f142f27df] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 3 [0x15b979797155fdc878746e3e3e302220,0x110ef17efd901901903773737a07a0ebf,0x1c3c3eb0e3f0cbf19bf4d192ff92d173f,0x17443744355c3] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 3 [0x10c333333355e3e3e300eef7373022200,0x1137f0c7f137f173f10e6fd9019019,0x812008480021,0x125e345e300073023320eb00f5f0e0daf,0x1166fd41b1f0d1f1a687c40000033e733,0x812008480021,
      0x1870ccf0eef7373072220790791a0daf,0x10ccf1a67302020d5c3565656558787,0x421204280860,0x10c3f00000071e711df25171f111f171f,0x425210a80960,0x14699532f132f17c17c1daf14df25ef6d,
      0x4e7208e809e0,0x4a5210a80960,0x1290cafdd0caf1c2f12a870e30e3099d3,0x421204280860,0x114114c74619b4b,0x4a5210a80960,
      0x484220280860] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 3 [0x15b9797974ddcdc8746e3e3e302220,0x100043364355c3c3c3b73737730000ebf,0x10c6f7b4dcb0cafcb1c9f10ef456fd900,0x1997b] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 3 [0x100007800017af11dfa65645333333020,0x10101ad42905b17af07a6ce99e3cbe302,0x501204240860,0x14646cb171f8787d8e3e3e3017af1a673,0x501204280860,0x187d8e3e3e307821cf060f5f065b46,
      0x1533f064faf065b464646351f171f351f,0x146ca46126f11df11df56c8333333025,0x1294611c4560330330e70f5f449b4478,0x425210a80960,0x4a5210a80960,0x1c37644144146,
      0x4a5210a80960,0x4a5210a80960] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 3 [0x10d2f] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 3 [0x1333355e3e3e30ccf0eef7373c322200,0x155e3e3e3080eef0873c322200d5f033,0x10e610af0ccf08e50c30395700333333,0x1d9d9d9ad12a870e30e306606624bf1c,0x421204280860,0x11caf2a2b7f0001fbf0f8da463a9b3a29,
      0x1c70e4f38a438461146f106fcd1cd1ad,0x4e7208e809e0,0x4e7208e809e0,0x4a5210a80960,0x16f8f2e8f3f5f4b7f13caf38df0000047,0x485204280860,
      0x1474cef13e5f6f9f2e8f,0x485210a80960] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 3 [0x10d2f] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 3 [0x10c3f00000d300c700191900d50020200,0x12392099134f132f07c07c014df134f6d,0x1fde5fcc3000000fac7960961900000,0x173f4000066066cc7c21dfe611af0ccf,0x100000dad3ba0f5fc729d9d9d90dbad5,0x10000f4bafac796219f96219f0dbae573,
      0x11aefcd2b5fcd117fad10cf2a269f0,0x114df15df6a8700000a427462faf146f,0x16afc00000c415df2e1a880f0f88274f,0x1a67302020c49c2e18838ff885c18df9c,0x424210280860,0x1730202047c344e74425069b06ad0fcf,
      0x147c344139f445c06188f060d1f0fcf6a] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 4 [0x120ff] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 4 [0x17600137f00b3b3d303030308585850,0x1454500360b360caf86186200f760caf,0x12008480021,0x107c185f4b2d6f8b8b7e534f3a3abb45,0x100760caf767be30e30964835a3a3a37c,0x1177373022200aaaa960360b36000e7f,
      0x10170730233201909393935583838319,0x100caf87c401d8f00e393f393c3833383,0x1730722202d360b3618ff00f3f6b120f,0x173020205bd993939355838383d91773,0x108317bf4e93f393c383e683120f1756,0x1836b17729a986f7861dcf13a870e30e3,
      0x827204e809e0,0x827210e809e0,0x1796b0f1f125f2b0f870000075a8755b,0x13a9945454503333330a9365b3679119f,0x1019056567c0e7f7c185f4b08b8bbb03a,0x1eb1aef9d10ef2f4f175f17efd9019,
      0x1880f9f780e1f6767e69c0e3f0cbf1b6f,0x11b1d9f1b14ef0e3f18ffd910df06e00,0x1ea2cea2c0cff0c0c0c8817b5c7bba,0x8c42184809e0] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 4 [0x176a6760000013b3d303030308585850,0x10964835a3a3a313100b1a18618622af,0x812008480021,0x812008480021,0x814058480421,0x1200c5aa96000b1a0000076a6760e30e3,
      0x10137f00939393558383830177373022,0x1119f0c7f119f1c1f0129f1bdf0137f,0x18301707302332017ff0126f21cf136f,0x16b188f0a687c40000093e793c38333,0x117737307222016bf00b1a136f00f3f,0x17302020d50f2f9393935583838313df,
      0x100000187f93e793c383e68313df17a6,0x10f1f0f0f0f1f141f148f13ef12ef174f,0x1244f12a870e30e308316bf535f139f1,0x1425210a80960,0x421204280860,0x110e6fd9019019083d819b29a986f786,
      0x1425210a80960,0x421204280860,0x10d6a8c70f2f10f5f0daf2d6bdd6b244f,0x1425210a80960,0x1c57e12e1a796faf796b148f16a870000,0x421204280860,
      0x424210280860,0x1ea2cea2c0cff0c0c0c] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 4 [0x116ff18710000b3d303030308585850,0x1e78ae079bcc00f31e6c571e61e601e60f3079b15d09c8f301e63cc079f98007b660008118001ead1ec4,0x4111044810a1,0x1000002d4f36184f360f2fdc11bdf536f,0x8121044810a1,0x1000000360360f2f86186457f76176,
      0x4111044810a1,0x812008480021,0x10f2f8b1e7f2d6f1ecf1ccf1b7f498f,0x1e30e304835a3a3a3274f02d7f185f,0x100d3f360d3f36000edf007700d3f20cf,0x1450036155f36000e7f00760767be30e3,
      0x10d3f00d3f0000edf00000d3f20cf450,0x110152f565537878719177373022200aa,0x4006020004004000040040000040040000004200000002100000021000000021000800042022000002008000008020000020084040020200000010000200100040000102108fa726,0x11ebf2b9f173f1f7f15cf17ef00e0e0e0,0x13387017073023320001d3f1bdfdd292f,0x10011bdf00187c40000e30f311afc337,
      0x1e78ae07987980f31e6c571e61e601e60f3079b15d09c8f301e63cc079f98007b660008118001ead1ec4,0x1e78ae07987980f31e6c571e61e601e60f3079b15d09c8f301e63cc079f98007b660008118001ead1ec4,0x15655378787d917737307222000156f1a,0x137e68713df17152f730202011c4152f,0x8e120c6809e0,0x1e76c8079bcc00f31e6b641e61e601e60f30799e6102379801e7e60079f98007b660008118001ead1ec4,
      0x1365f174f11ff0144f004ec4f311afc3,0x115cf265f9d10df354f120f14df25ff,0x1730222000f0f75165f75a937187141cf,0x8802084809e0,0x20800808040201008100104004100024000865a2,0x100e0e0e0093939355838383191773,
      0x13aef196fddececec2ddf1f7f6fbf17ef,0x100e393f393c383338301707302332000,0x173072220036036000f3f6b00187c400,0x1e601e67980798f30100242661e601e60f3079b491c4810799e63cc079f98007b660008118001eaf04c4,0x173020201d993939355838383d91773,0x1e601e67980798f300fe641e61e601e60f30799e6102379801e7e60079f98007b660008118001eaf04c4,
      0x11faf004e93f393c383e68326ff17456f,0x11e7f179f1ecf22af452f32bf1a5f0,0x1e30e308322ff50cf1dff458f1b1f161f,0x1a983ec17729a986f7866fcf12fef870,0x827204e809e0,0x827210e809e0,
      0x1ce6b1c4f11ff6fdf8700000750e3f75,0x1331f7f04b00330e330099365b36cece,0x115cf43bf001c3f000f30f34533223f,0x102f7f164f1eefdd1c1fdd173f1f7f,0x100ef378f3c3330330000033dd3302f7f,0x14b5607017ef00000000000003ac4000,
      0x1119e01dfff31f33a56223f561f7f1b,0x861218c809e0,0x6211024810a1,0x1e76edff9bcc00f3007d5f1a6000f4e60f30798007a78b21e7e6003d39f98007b660008118001ead1ec4,0x12b8f16df11221f167f16ef11174f1a5f,0x8c6218c809e0,
      0x8e7204e809e0,0x8842084809e0,0x8842084809e0,0x1e61aef13df1b152f56000002b8f47df,0x1186f11ff0144f00134ff378f3c310ef,0x1367f9d10df148f120f14df13ef365f,
      0x12e3f0f9fa9670f1f0e1f21af537f21af,0x17b0caf7bba1b11b10e3f456fd900000,0x8c42184809e0,0x8c42184809e0,0x10333333002c682c0cff0c0c0ceb0e7f,0x10dd00e6191914ef7867671136fc8d956,
      0x850a204209e0,0x1069e669694b78e978ad136f152f1bdf0,0x119360f9fc467e3289f0c80560334533,0x10cbf690cbfa907e90ad0000452d45045,0x114ef7867671136fc8d956ca333333069,0x8612084809e0,
      0x178e978ad1152f1bdfca45dd450e6d9d9,0x8c6204c809e0,0x11d2fc816ff56033033069e669694b,0x13aca02d009c8c360f9fc467d81aaf,0x11690cbf690cbfa907e92dad0fcf538f,0x8422204809e0,
      0x1c3f378f3a967e9] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 4 [0x133cf] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 4 [0x10cbf003434b623232300c8f0c8f0c8f0,0x1541a43dff389f377dc1dc0f5f8418400,0x8111044810a1,0x12008480021,0x100f5f8408477330cbf330f859385454,0x1030013af13aff80f5ff389f37700cbf,
      0x10770a3a3a3358383837748b3b300303,0x100f3a375a3d3832830480b3003203,0x1f37701cef10ef0f5f01bdf56c300cbf,0x18383837748b3b3f403030300cbff389,0x1d9219f2daf1d93a045045077a3a3a335,0x1025204a80960,
      0x173b300300300f5f140f107f10d9f1aaf,0x1021210880960,0x1330330839bf3a375a3d38325830f5f48,0x168f3837713667e6dc8bdc126f187560,0x1025204a80960,0x1025210880960,
      0x1776610ef234f0e7f152f560000068ed,0x117cf121f291f0c0d0f0cc777f37bf366,0x117cf121f] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 4 [0x1f927ef125f1ae0058a00c8f149f0c8f0,0x1018042408421,0x1053feb6539f139f1197f10002d0ff96d,0x1eace35b23cc0798f3025f81e61e601e679807980088d5f8222c0003cc812afc7b660007983cc1e612ec4,0x1018050440421,0x1268ffb890e0f16dc1dc0484048400b50,
      0x1012048480421,0x1048415af125fb5150f8596554545453,0x113aff8127ffb890e0f160172f00484,0x1a335838383134813b30030303000cdf,0x126a3d3832830480b3003b5030050a3a3,0x11601cef10ef040043bc30b50026a3,
      0x183134813b3f40303030100ffb890e0f,0x1044804b3003003053fba3a3a3358383,0x1586fef000150835326a326a3d3832583,0x1000026edb86583fb1fb67e6dc8bdc581,0x421204280860,0x1425210a80960,
      0x10c9f127f66100f6610efb41cafb43b0,0x117cf121f15ff0c0d0f0c0cdf0c9f100f,0x117cf121f] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 4 [0x1333310d5b3d3030303085858500c8f0,0x2181044090a1,0x1e300d500941940157faa1108f3923533,0x218050408421,0x1084220810960,0x111ff10df11bf1bef0236f7539751e31,
      0x1084220810960,0x1084220810960,0x136af0f2f14cf197f3e013cf0106d150f,0x4181044110a1,0x112300c8f0e9f0d0f0d5f230cff030303,0x80402020100204008100804010080022000885a2,
      0x12302b12bc710d4010d573d3251e3023,0x218002408021,0x2181044090a1,0x218008408021,0x218002408021,0x1157f6659668438d4e6d4003434a42323,
      0x1100755968840d40d410d534b6230230,0x8010200500104004008100204008104004021a3,0x6181024110a1,0x1232305dfd1fd0000101d3f186f111ff,0x6181024110a1,0x4181044110a1,
      0x14181504114a1,0x1a687c400137f00590038000003434023,0x10100000034b6230230790791a00d4000,0x80402020080202008100404010020020800885a2,0x10ba0ba100000000ce1115f0755968,0x80402020080202008100404010080022000885a2,
      0x80402020080202008100404010080022000885a2,0x11c12bfe610af1d4f0e51c31395700d2f,0x1018050440421,0x1018042440421,0x1fcc323cf163f11af00d2f66086624bf,0x18585013af66fd66fd134f0e60163f0e5,
      0x114ea68728cf94d59400000157faa2785,0x1084204880960,0x14e1d96fffd61d600000d5b31e575e575,0x4281044810a1,0x1084208880960,0x1084208880960,
      0x10300da0d0fda340cff383f36156f361,0x1084208880960,0x1000000a3a3a33583838314887b300303,0x8004200100120004810040401010002200088da2,0x10480b3003330300000035135011c8f77,0x1024220810960,
      0x1024220810960,0x11a40000000331330f3a375a3d383283,0x4002200104020400810080401000402200088522,0x4002200104020400810080401010002200088522,0x1a33583838314887b3f403030300f30f3,0x1021210880960,
      0x135181f35111c8f77f433033077a3a3,0x1025204a80960,0x1021210880960,0x1148152fb30030030369f6753af10d9f,0x1021210880960,0x1021210880960,
      0x10f9f1d3f56f40000f3a375a3d3832583,0x12b9f000008353bff3700ff31a429ef11,0x1024210880960,0x1024208880960,0x1024210880960,0x1111126f17ff28ef136f28af701f11ebf,
      0x1025204a80960,0x1025214a80960,0x1025210880960,0x1025210880960,0x177702f10f9f16ff56033033068183,0x1024220880960,
      0x1025210880960,0x134223232300f368776736201fe6249f,0x110c7f10c7f01591daf7738007b0034,0x8040201100104004008100804080102004021a3,0x2281024090a1,0x2281024090a1,
      0x1703f1240f00dd25afdd1d2f015cf125f,0x2281024090a1,0x1342775596800007bb600334252303230,0x14af318c4e5f0e3fd68418400000157f,0x10a5204a80960,0x10a4204880960,
      0x1704f7b10e3f34340e7f2323230177f3,0x4281044810a1,0x1084208880960,0x1705f167f0002aff01591daf7738cb,0x1084208880960,0x11305f207f1706f3def1abf2d2f347f,
      0x1084210880960,0x1084210880960,0x1771cb181f7bb6ee707f340230230538f,0x1084208880960,0x1116df708f1def1ce1115f00000755968,0x1084210880960,
      0x1084210880960,0x1084210880960,0x100c134f0d2f1caf0d2f28afba709fba,0x10735c4c4c400d5b3d30303030858585,0x1469346117a67302020157faa07108f07,0x1081210880960,
      0x11163f6d150f11ff011bf003637f3cac3,0x1004210880960,0x1d3161f0f2f161f197f3e10df0f0f1bef,0x1340232323000ca40d0fa4a40cffd3d3,0x1125f0010015935353855555519434,0x80402010001200048100404010100022000885a2,
      0x1080a20840960,0x1084220840960,0x103230306f1220f5d1dd1dd1d2f115cf,0x1084220810960,0x1084220840960,0x1084220840960,
      0x1084220840960,0x1d3000075596835b6550355094034023,0x13434a42323230001cc70000caf00d573,0x1340230230157f159353538555555194,0x1081210880960,0x1081210880960,
      0x1186f0000075596835b6559355194d5,0x1081210880960,0x11551555dfd1fd111ff1111bcf1d3f,0x1084210880960,0x1084208880960,0x1084210880960,
      0x1084210880960,0x1084210880960,0x1084220880960,0x1084220880960,0x10d2f121f228f121f9c0d2f0e4f0d2f] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 4 [0x13533333313013b3d3030303085858500,0x100c70e383e300d500940940c5aaa3222,0x18505850149f0c2323230cff030303c50,0x1fb10e0f160670040043bc311afb5f60,0x1018050408421,0x11e5f03652025305334a42305230aa89,
      0x10513000fac70e30e300000940940ed03,0x10523003ed261b865054053053b3a427,0x1088210412121,0x1003ed031e5f0365213cf25305334023,0x123ed260b8653354335305300270535,0x1f613013a7150eff2424000eaf230eaf,
      0x1f9930effb52400554179f575728f6f6,0x100053a7b6261c1f262c7f0000d3012ef,0x12424053112e010d8f10d8f49766d7600,0x1012048480421,0x1012048480421,0x80012000480014000480102004100014000403a3,
      0x1014050480421,0x10545407e7e28d8d8d8130e9f13a7d80,0x165260267e16d89dd8d30e9fd8000024,0x1d59400000c5aa278585850f826f814bf,0x1340cffb3b3b3c5111c71878387163f94,0x421204280860,
      0x421204280860,0x424204280860,0x421204280860,0x10005305334b523052308500cdf0c3434,0x1650540532753f4c3030503085ed00065,0x1c714e14eb9946a940000053aaed260b8,
      0x421204280860,0x421204280860,0x1864951dfd618ffd6ee01d8f005311fa,0x424204280860,0x421204280860,0x1341cef23052306b70bf70af1a18ff49,
      0x144ffd600000ed1661a65498b49532553,0x424204280860,0x100256f51ef1c9f1a2a4f49864910dfd6,0x100ed2666b8654954495327533516005,0x170cfe70f5f49c64953cf931939b0126f,0x1021210880960,
      0x149149173f93c693000000eaf9b0f5f,0x1025210880960,0x1858500cdf0eaf0d1f155f0d1fe722ff,0x1c4c4c435c4c4c413013b3d3030303085,0x146c34693460fdf17a67302020c5aaa3,0x100d0f0cd3d3d30cffd3d3d3c5a946e7,
      0x1c3c3c365c3c3c353b553340230523085,0x1127fb865275405305300030503085ed,0x165c3c3c353045334a42305230aaed26,0x1c3469346114f176a7302020edc3c3c3,0x165275413534953b3a400500ad46ad46,0x10eafd30eafd365d3c3d3ed26127fb8,
      0x117cf0eaf17cf1f8f15ff] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 4 [0x153df1b4f11bff0fff0f7c61c608e8e0,0x1e600025f80003cc3cc16c83cc1e60008118001e6088b000222c0003cc25f8003ea60008118001e616824,0x1008210442121,0x11bff266f1bff03cbf01fff1c4f01f1f,0x14d04d0163f00fff000000000152f1cdf,0x1021df011c4f02d2f1b7f1b4f033ff100,
      0x80040002200000001000200010000800018000402020000001080000004200000010000440020001000020001400000004000200040020000020010000200100000200100029fe326,0x84000002200000001020000010080000018000402020000001080000004200000010000440020001000020001400000004000204000020002000010020000100020000100029fe326,0x1143ff7bbf6f6010713d188f0188f300f,0x1e600025f80003cc3cc16c83cc1e60008118001e6088b000222c0003cc25f8003ea60008118001e616824,0x1e600025f80003cc3cc16c83cc1e60008118001e6088b000222c0003cc25f8003ea60008118001e616824,0x11fff099989898103f9eaeae1f9f0143f,
      0x101d5f1f9f02def3cbf36cf70df214f,0x1f7bbbbf60201f214f1d5f214f0217f,0x1ecf71f70999898987e9e9eae000143f,0x108821240a121,0x19e2e5f9e1187f1103f1f9f016ff3cbf,0x1e600025f80003cc3cc16c83cc1e60008118001e6088b000222c0003cc25f8003ea60007980f31e616824,
      0x1e600025f80003cc3cc16c83cc1e60008118001e6088b000222c0003cc25f8003ea60007980f31e616824,0x1057571171d1d830f5f500c5168f0c99,0x20422084121a1,0x112e6f53ef1012a1f00715151510af,0x2080a0240a121,0x2080a0240a121,
      0x2080a0240a121,0x115f50297f301f2bbf301f10119df373f,0x2080a0a422121,0x2080a0a422121,0x11fd1010fff0015015c30057d61793010,0x100004000002204008002100084002000088041a3,
      0x2080a0240a121,0x2080a0240a121,0x20c0a064131a1,0x194d594161f05d0111ff1125f28effd,0x2080a0a422121,0x2080a0a422121,
      0x1ca0fff984a4eb710119f0570157163f,0x100804000010200408010100404100204008041a3,0x4121846808e0,0x1c457571171d1d836bf5f5010f698f697,0x100804000020200808020100804100204008041a3,0x414084280860,
      0x15757d61793106b0f5075015151510af,0x414084280860,0x103600009e00a6b90005700155715c3c4,0x1d6a6d600000d5a7a3f7242402424c5c4,0x1141f000100763676179f4e217f981c4f,0x80040002200000001000200010000800010004402000002001000020004000020010040042000100002000100400000400020080000020200000010800000102000000100108fe326,
      0x1376f164f166f3e0f10e8f236f154f,0x8120884808e0,0x10f3f15150f5f5f528a415150f1f00f1f,0x18a12dfc45757573d15bff6f600a63bc6,0x11103f0016ff10f3ff71f70242408a8a,0x28821040a121,
      0x1008210442121,0x1e600025f80003cc3cc16c83cc1e600081180020460f3000222c0003cc1e61e63cc07987980f31e616824,0x100a6b9076076013a7a3eccb70efcb1ce,0x1e600025f80003cc3cc16c83cc1e600081180020460f3000222c0003cc1e61e63cc07987980f31e616824,0x100a63bc6ec151501515130036000098,0x1d3f5f5f528d45757573d07f6f6] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 4 [0x153ff] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 3 [0x18e] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 3 [0x10a10ff153f00ddf00b4b40ddf67d7f60,0x13db4001eff00dff163f1edf13cf0a0,0x1010ff1a9f1e4fbb10fff6018071fef,0x100cef0fbf6e11bf6e00fbf011bf10ff,0x1011bf104f0104f1a9f294fbb153ff6,0x10d1e4f110ff100fbf6e11bf6e00fbf,
      0x1088202442121,0x1088202442121,0x1ac3edfac287f000010ff010ff] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 3 [0x101f1f53df1b4f1412f0fff0f7c61c60,0x80040002000040002800400020000400028000402020000008080000010200000040000440020000400020004400200004000280000020200000020800000102000000100029faf26,0x1088210442121,0x1000001cdf70ff266f359f03cbf001c4f,0x1710f184f0366f2e6f310f02f2f12b3f,0x3cc01e6f30079bcc01e6f307983cc0000f3079803cc0000f307983cc25f8002046001ed98001e652644,
      0x14d04d0163f2adf13cf00000000002e6f,0x101071f3f3d0000000135f0000000000,0x80040002000040002800400020000400028000402020000008080000010200000040000440020000400020004400200004000280000020200000020800000102000000100029faf26,0x100fbf011bf10df04a1a9f2bcfbb98f6,0x132ffbb2a7ff60371f0fbf6e11bf6e,0x16e11bf6e00fbf011bf10df04a1a9f,
      0x110df0712f711f32fff72a9ff700fbf,0x117df459f17df287f000103f] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 3 [0x10c] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 3 [0x1168f] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 3 [0x1f50e40000160000417041d580b5f500,0x1013b41304b40000c3000b417b400a0d7,0x1713f1f4f12ef362f204f1a7f212f266f,0x1153f20df000339f028bf161f2f7f131f,0x121af1a0f104f0e5f104f104f20df195f,0x14e0a104f01a7f05700031ef01a0f11ff,
      0x110efb5f50a5001e3f097ca21ff1d7f0a,0x10014df016c41a1f131f0417041d58,0x1c414ef131fb417b40a010ef0f500e2f,0x1079058ab5888ab08d22df000173f0c3,0x1000079] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 3 [0x1105f00000010af00001701d830f5f500,0x10100f500014df012ffce21af0002a000,0x1e600044580011160001e6222c00088bf300f33cc3cc1e60f6d3981e61e60f303cc3cc0f307981e64f7c4,0x128effd1fd1000fff00000c3000d61793,0x1e600044580011160001e6f6cc003db3f307983cc3cc1e60f6d3981e61e60f303cc3cc0f307981e64f7c4,0x1e600025f800097e0f30000fa98004458000fa98003d3981024e6003d39803ea6003cc79803ea61029745,
      0x1119f022af94a694005d0011ff0125f,0x1131f715f1f4f1328f208f119f714f,0xc121846808e0,0x1a62c9f10f8f1000716f0529f161f540f,0x211084280860,0x211084280860,
      0x100360ccf36110f071a1f11f6f1dffa6,0x811084280860,0x12ddf097ca2f6f1d7f4a4eb710119f057,0x4121846808e0,0x10110f071a1f11f6f1a61110f8f1000,0x211084280860,
      0x211084280860,0x2800080420200808020100804100204008043a3,0x411084280860,0x411084280860,0x811084280860,0x1131f338f172a1d836bf5f50000ccf,
      0x11793106b0f50750034df010afc414ef,0x414084280860,0x1b900105f57000371f0c3c414ef131fd6,0x100000000000] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 3 [0x10e400f301615015045804b4580b51500,0x104b40000c30670b40ab411af0a0d715,0x11ebf388f717f1cef3b8f541f013b413,0x1000405f040cf1a5f254f1abf718f13cf,0x1104f0e5f104f104f20df195f153f20df,0x101cef0f600031ef01a0f11ff21af1a0f,
      0x10b500a50024ef0d8ce2b8f19df19c11,0x4121884808e0,0xc121884808e0,0x8120884808e0,0x100f3016161f1a1f131f045804b458,0x10c3161f0131fb40ab411af000000e2f,
      0x10079079058ab5888ab08d193f000173f,0x100] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 3 [0x1448f194f3c4f1fff1fff0135ff71f70,0x84000002004000002840000020040000028000402020000008080000010200000040040042000040002000200420000200020080000020200000020800000102000000100128faf26,0x12aef19df30ff71af503f282f719f282f,0x136bf71df13c7f71cf0000071bf2aef,0xc131886808e0,0x1000002f2f45af1d3f13caf366f3c7f,
      0xc121884808e0,0x112faf433f13cf44cf253f1186f29af,0x4131886808e0,0x4121884808e0,0x171ef38df477f010000c6f2aef0c6f,0x644ac92b4c4fa767d90ba1afb864930e38cc41966d40388c7c8c9916550712d1039bbe2c04973b7a1a6f8d47d027c8b3246cab72999998077412b19341923ee4c0764d06ad44e13677dc3b94154077412b19341930716024a0c920d165f1341923f490b3c9b9dbd137c7308b86beaa01d6c3225632683310659b500c92262c32fcb58caf48bb6eb603228857cb58caf48bb6eb6191442be5ac657a45db75b0c8a215f2d632bd22edbad8064510af96b195e9176dd6cc8a215f2d632bd22edbad80191442be5ac657a45db75bc8a215f2d632bd22edbad80064510af96b195e9176dd6c0c8a215f2d632bd22edbad80c8a215f2d63879aefb15a40498d48a70ea8dad180d9fac64d096b503829de0d16f9f496081e3951858832cda806495e4c9d0d096b50343ef247d6536264d0648fa029f558cfe5758410abf0f8e70cc91f594d899341924011a0c9347d6eae546148fa01d8512b199863ea3513e8a666a72495e4c9d0d0648fa0367eb193425ad40dd8521e8e104aed1bc835983b53e9e532922ea8d7fa0c9e7d5c7720c91f72603b268646d33353924e14bb1ad0655835aa060c91f403ad8644de8a338b12c4b37f9cf3419ec7d93f50c93852ec6b419560d6a818324834597c4d07118f8e70cc951659dfe83279f571dc83247d027c8b1940a27cb1a8241f72603b268420cc3e34825ffe3ee35058f3152c35,
      0x1103f00721f01720f71ff1abf32ef50bf,0x8120884808e0,0x1011bf00ee2b6f0144f9eae01ce21ff,0x84000002004000002840000020040000028000402020000008080000010200000040040042000040002000200420000200020080000020200000020800000102000000100128faf26,0x1722fae02ddf11ef0d8f0eff0d8f011ef,0x10eff0d8f011ef011bf00ee2b6f0144f,
      0x1000135f00000ec45bfec011ef0d8f,0x1237f723f237f169f] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 3 [0x17eb4141f182f0d70013130e5f8be4240,0x14c135f1307612af76184e0e5f24dfb4,0x138bf038bf2b1f542f164f0fff9e0a5a4,0x1377f9e05a11ef5d0eff5d00fbf013bf,0x10eff5d00fbf013bf0002b1f543f164f,0x10000141f0141f5a181f18d1011ef5d,
      0x1088208442121,0x1088208442121,0x17920bf79198f] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 3 [0x11c4f129fa66d00000a7a3f7105f240,0x10000000e6f3baf6a26df129f129f204f,0x100763676315f4e23ef24df1f9fd62ad6,0x117ff280f724f1c4f0fafa645cf0000,0x10fff9e0110fa41a1f135f000f1f0544f,0x10eff5d00fbf013bf000c6f2b1f0164f,
      0x1000c6f2b1f0164f725f9e024ef11ef5d,0x101105f15011ef5d0eff5d00fbf013bf,0x2010080500024000820800804002020080825a2,0x10edf256f0edf198f0000001e6f191f] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 3 [0x1b446b40d4f0dff0d70013131854e43d0,0x128130138f12af138f18134f0e5f13cf,0x111bf0d4f00d4f4e145fbb8d150a5a44c,0x1bb0ddf1505a0fbf6e11bf6e00fbf0,0x100fbf6e11bf6e00fbf011bf0004e1a0f,0x179287f00000d4f00d4f5a145f18d1,
      0x1088208442121,0x1088208442121,0x17945df] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 3 [0x100301f02c1f546f545f11d5f214f0860,0x21821240a521,0x1726f0fff9e08642ff427f1d5f102e5f,0x29821244a521,0x10f3f0fbf000019af00c6f547f2ccf,0x11192f0192f19bf01001266f2ccf2dff,
      0x3b9b0d0e251cd651dcd662a05f20001dcd660c389473594773598a817cf7483818cca003ba9b0b2800eea6c2ca000ef599328003bb8976842771373597b9acaee6b2f73595dcd6c735941dcd6c735a2e6b2800eea6c2ca003ba9b0b280077712eca000ef599328000ef59b955ba1c8,0x200001000800004002000010004000028000002020001000080000008020000090080040001000100000800000802000100080000004200000080800000042000000100809c5c26,0x415290a80960,0x1014ff2aaf0ee201fee113ef727f101f,0x415290a80960,0x145ef372f372f548f02fef00372f0398f,
      0x11cdf54af284f01fff1bff0ca00549f00,0x11def2dae980362f019df1000026cf0,0x1e60004458000f6cc0025f83cc1e600118f8005b998f300f33cc03cc1e61e6003cfcc007a73001e9e2824,0x10d6ff9dbf900d6f0db0d6f04d23ff,0x100d6f0db0d6f04d23ff12d9e980728f,0x21821240a521,
      0x100e7f729f218f6b16b00d6ff9dbf9,0x109821240a521,0x1378f4ecf378f0fbf00019ff16bf] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 3 [0x154bf02a2a43cf1f0f105f1d9f0860,0x108672af7b3e0f7b12ff14cf377f377f,0x1072cf348f2a45ff54cf10ef72bf3fdf,0x100000204f172dfce3ccf45ff003fdf,0x4010100500024000804800100900024000805a2,0x11202f113ef3cdf101f10e9f255f0e7f,
      0x411084280860,0x411084280860,0x411084280860,0x12a72ef379f105f1d9f014ff3ccf0202f,0x172ff7b12ff21ff379f379f54bf345f2a,0x119ff730f211f2a3b2f54cf0000ca07b,
      0x12d4d7f9800ce3ccf151f1200f3b2f,0x411084280860,0x1f9dbf900d6f0db0e7f00daf23ff14ef,0x10e9f00d6f23ff12d1f0f9801e3f0d6f,0x21821040a521,0x111212f42df00d6ff9dbf900d6f0db,
      0x1088210442121,0x109821040a521,0x1155f0edf460f00001155f2fdf154f,0x1088210412121,0x10edf] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 3 [0x1731f1000546f0e7f154df1d5f0860,0x21820240a121,0x4bac702061882a61172f474ca2a537dc3b94154075b0113cda185f6abd608330d6536264d06620cb36a019257932743425ad40d0fbc91f594d8cb597c4a6b2bd800ecf12b19341c463e39c33247d659a7113534f42fbd896c1912b199863ea350da3fa01d8512b19343236999a9c9257932d87edf70ee505501d6c03eaebbf023ee339a0678c313771860c5f84b5699e82563ef18b1170d7d5403ad8c898aef03efa264b7d8ecf12b25bd71ed88d07a594d899344b494b2dde247d00ebc44ad2d65f129acaf6003b3c4ac96f5c7b62341e900eb7912be1c9a5bdf4994f03ba0958fbc62c45c35f5500eb60065135bd9a0558bf5da6d8c8971dc525c60d4d6bbf6b30c41562b0fa980412a919b500e231f1ce199498411b7e25bc20b76d50648fa01d6cc895f0e4d2defa65ba336a0192a2cb3bfd0648fb9301d9341ab513208f1ab513208f192a2cb3bfd064c1c580928324834597c4d0648fd242cf26e76f434df1af3eae3b90648faca6c4c9a0cc41966d40324898a4429a0c91f4cc430c9a191b4ccd4e491f4cc430c9a70dcba50b3c8fa6621864d386e5d2859e47d3310c32684b5a81a1f7923e9988619373b7a1a6f8d47d3310c3268388c7c7386648fa66218650289f2c6a0907d3310c326833d8fb27ea1923e9988619344b494b2dde247d3310c3268646d333539247d3310c971782880b9aad2550009c5715434,0x1263f6b734f6b0864b8f7b733f7b0732f,0x107b54ef1cffce201f3cef0000000547f,0x1ee113ef433f101f35df192f0192f0000,
      0x415290a80960,0x1000e7f2b8f379f1d5f014ffce19bfee1,0x415290a80960,0x1ca07b549f7b21ff2f6f21ff45ef2aaf0,0x100ce000200f019ff2aaf000263f0000,0x100d6f0db0d6f04d23ff1def2d301f98,
      0x104d23ff12d735f9802ddf0d6ff9dbf9,0x21820240a121,0x1736f119f00d6ff9dbf900d6f0db0d6f,0x1460f0000295f01d9f54af1cff119f,0x1237f256f237f] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 3 [0x124efcb0ce0103f1011ecf71f70d7240,0x21821040a521,0x1088210442121,0x4a82104529e1,0x4a82104529e1,0x114ff154f0204f145ff862a8600ccf1cb,
      0x1088210442121,0x1088210442121,0x10edf0d3fd7580154f491e3f490ca0,0x113cf12af54ff18013ff0b407b40d3f,0x1d758000000000000b9076076020cf,0x13cff18013ff0b407b40d3f0edf0d3f,
      0x111ff0135f00100ec0ec020cf233f12af,0x86600002200000008002000008008000028000433020000004080000000200000040860043000080000000200400000800040004000020010000080020000100020000100228ffb26,0x10000018000ab0ab0000f500db371fdb0,0x11e3f0d6f00701abf002a00ec1f0f15,0x16b0000018000ab0ab2518f4180000d6f,0x1f934dff9010df019ff00036df1def6b1,
      0x29821044a521,0x10c40131fab0ab0a12af6b1e4ff500d6f,0x1550f01111ff6b0e7f6b0acdb173fdb,0x1088210442121,0x4a82104529e1,0x1f410ffd401e6ff9371ff9010df019ff,
      0x1ac0d6f173f0d6f0000abc4ab251ecf] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 4 [0x14e7f1400f737f0f7cb1cb00c5f18bf0,0x80044002000040002800440020000400028000402020001008080000010200000040000440020000400020004400200004000280000020200000020800000102000000100029faf26,0x121821244a521,0x10000073bf1173af0000739f00738f,0x1218212442521,0x121821244a521,
      0x145af1d3f02f2f2f2f36bf03caf1310f,0x80604002000800002002040000008000028060403280081000000200000000800040000440028000400000001000080004000280000020200000080800000102000000100029fbb26,0x100eff02faf2cff18af0000000000366f,0x121ef0000000438f00000000000eff,0x111ef3d0f1b4f1ddf73cf40bf01ce2adf,0x80044002000040002800440020000400028000402020001008080000010200000040000440020000400020004400200004000280000020200000020800000102000000100029faf26,
      0x1035cf267f18af1def035cf001c4f0,0x102d0f551f0307f27cf551f73ef73df,0x1552f1e8f054df2c8f45af476f0073ff,0x1202f1202f002cff00003d0f27cf1ddf,0x1018210442521,0x102d0f00307f27cf13cf475f374f0553f,
      0x1160f00c5c50c31cf1cff2e2f740f000,0x10e70de0de160f04175f04269f10cf0b5,0x10000c3000134f175f93010d7160f0e40,0x100014000402204008002100084002000088043a3,0x1741f0faf109f134f1134f101f0f3d1f0,0x2010a0240a121,
      0x2010a064131a1,0x18c101aaf000c95d131b131b00001161f,0x2010a0a422121,0x2011000440201008040101004100014008043a3,0x10b500c91044df13bfd8ce434f05d9c,0x1014210482521,
      0x10e1fde274fde27df04175f04269f10cf,0x10e1fc3000134f175f93000000fa00e7,0x1742f00faf163f255f163f00000102e,0x80012000480204008080102004100014008043a3,0x1e4193f00f6f743fc51047cf46cf12b4f,0x814218482521,
      0x1014210482521,0x1207fb41bcfb46e00d7001313a311bf,0x11a3f13744f1c0f2e1c0f128f134f128f,0x128cf0992faf163f6e011bf000c9a4c9,0x1d7193f0fa13ef0163f1bcf145f1bcf,0x100dbf2e0dbf128f0128f0b40b40011bf,
      0x10f6f0d00d02abf12abf09915c6c00000,0x1014210482521,0x1014210482521,0x1ba0554f00b41d0fcc224f160f160f0,0x1107f1b745ffd288f555f1138f2a138f,0x40600000040800000404000000401000e050702808001000000500008080001000400070281000040002000000802000002080000020200000080800000102000000100018fbf26,
      0x10175f175f26ef46260f260fb42e4f1b,0x100288f03d2f138f2a138fba2d6f11fbf,0x21821240a521,0x11198f0e4160f00eafe6226f1b107f1b,0x21820240a121,0x1342f011ff0298f161f0298f11aaf198f,
      0x121821244a521,0x1000460291a92df734ff020bf11bf4b1f,0x121821240a521,0x1cc202f37af0c6f01c2f1132f2d6f0,0x21820240a121,0x1175f1c0f138f0460260fc40cc554f,
      0x10260fc40cc746fcc202f00c6f01314df,0x100b53d1f013155f175f224f138f046,0x1c30000c900e70de0de1e0f048c04269f,0x1b51e8f0c90000128f0128f347f08c930,0x11be70e1fde0de004004269f163f25df,0x10000070931c336ffe6461f0fa0ccf,
      0x121821244a521,0x100009905c10deb0d6c00ccf1b2e0e1f,0x1218212442521,0x10eaf14df10cf1caf3e1f] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 4 [0x120ff] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 4 [0x120ff] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 4 [0x1000000ce267f103f08b0100000052400,0x420860108860,0x124000f30de15de1504fd043bc3e6b5f6,0x1143f143f2800c3f0c3f13fc13a7f4024,0x10f5175f040ebf040d30c8240530143f,0x10242400def240def24530133f0133fc8,
      0x10d8240680d8d8d828c39d9d137e13a70,0x13b66066f600d89dd8d8c3f59d07e00d3,0x1000e42400c5f000093151d5f15b4fdb4,0x1d71e8f000462f00ce747f103f08b0100,0x420860108860,0x102e0128f0d9f128f0b41b422cfc415bf,
      0x100014000402204008002100084002000088043a3,0x113f40e4150000000005400a7f4002400,0x1b40d30c82400fdfafdc90c928135413,0x1a4e40400133f0133fc800175fb40ebf,0x1457f0000000fa0c90c90139c133bf4,0x103bc400150001abf00ce1103f08b27ff,
      0x4040501002090082100084002410020400817a2,0x1543f103f08b0100248f0000000000670,0x4209605208e0,0x1547e7ea7000ddf240b60026ff0263fce,0x11354131300e4000d8d8d818c31b1f9d,0x1c309d07e00d30d824000fa0c9c3c928,
      0x1c91abf1301300a4e4000d80e9fd8d8,0x104160f1a2f0b5160f0008cfa8cc91a5f,0x10d7160f0e400e70dec4de193f041f4f,0x1376f0131d0fd3000025c400c3000d4,0x1130000110df748f5d0d8f9c19c1014cf,0x2010a0240a121,
      0x2030a064131e1,0x2050a0a4221a1,0x107128f0b40b40d40d7193f0c9232f,0x104319f043d3f1bbf0b500c9002e0128f,0x1c300000000fa170f0e70e1fde0de304f,0x1ca58a90cef08d000ccf02e0e1f25000,
      0x1242400124f0146f216f1d1f01d1f2958,0x12400515f6f6f62809898135713a7150,0x1a7537653a7a40000001d0d3000e60b5,0x1749fdc6a36df200f29cf0ecf9e00def,0x1215f239f179f239f0f7fca188f14ff,0x128c39d9d137e13a79d1b4f242400def,
      0x19dd37ed874af01b4f0240689dd8d8d8,0x1b407b4e65a0d7000dd89dd8d8c31d,0x100c51e170f2e170f128f297f128f186f,0x1e415015f6f6f600098545757a7150024,0x106623cffa23cfc90c92813541313d70,0x107c40e415000000000d3000187f0d724,
      0x10fcf137613a7660fa0c99cc99c13a413,0x110df3e1fcff90fcf2f2f10170f098054,0x4211886808e0,0x1a79d1b4f0ddf240b61144f1cff144f9d,0xc211886808e0,0x1e49e09dd8d8d818c31b1f9d547e7e,
      0x123cffa23cfc9c3c928135413132e26bf,0x1d8c30f2f9dd37ed874bf01b4f024066,0x1c99c13a413e65a0e4000cefd80e9fd8,0x1105f5701500f6f49c5668cfa8cc99c,0x1f9231f1f0f14cfdb0cb014cf03b1f,0x11def186f1c4f1faf1faf0fff00f9105f,
      0x118af18af27ef1ddf1ddf35cf1cef1def,0x1010ca00b7a900000000105ff60018af,0x4221204808e0,0x1231f129f0e6fdb1cb2a0e6f02bef057,0x8221084808e0,0x174cf14af1f92a143f00000492af92af9,
      0x8221084808e0,0x10cb1ccfcbd407370ff91ca74df8bb7a9,0x8221084808e0,0x10edf39bf11159f11112ef3d3f0000,0x4221044808e0,0x8221084808e0,
      0x8221084808e0,0x8221084808e0,0x8221084808e0,0x19898135713a7002424000f6f0edf0d1f,0x10000000000000b5240050f6f6f62815,0x1de27cfde0faf04fd043bc30b500d3,
      0x10c3f13fc13a7f40242405a0f3164f,0x108b024053d4143f143f143f283b0c3f,0x1133fc8133fc81b175f175f040ebf04dc,0x1b43b000009768970defeb0def9c53d3,0x1660cef66164f9323df0faf0fafb4fd,0x1f6f6f60151598545757a7000240018cf,
      0x124000fa0c9d7c9281354131300e4000,0x18c13013000e4150d30000000000000d7,0x1541104fa7f400a2400a4fa0c98cc9,0x424084280860,0x1f42f2fe4150d44c4f1422fb43bb474ef,0x424084280860,
      0x108b024058fdfafdc9b4c92813541313,0x1133fc8133fc81b175f175fb40ebfb4dc,0x1a4fa04c98cc98c139c133bf40e400d3,0x110cf0a19cf0a0e7f00e3f01509c58,0x197b6ebe6134f19cf134f134f25ff134f,0x10b113f1451f5815822cf0000097fa,
      0x424084280860,0x424084280860,0x1008008160f1a2f00160f00795a7938af,0x1de0dede040804048d0b58d00000000,0x10000c3000200f08d160f02b01adf1aef,0x10de0de2504f404ca460b5193f00000,
      0x15d0d8f9c204f9c00000041d0f2b01adf,0x100000041218f74ff1aaf110df552f,0x421084280860,0x421084280860,0x11297f750f2bbf54ef207f453f207f,0x8221084808e0,
      0x1ab232fab3d3f00000961751f530f556f,0x8221084808e0,0x1009617af144f146f170f0b070d1f556f,0x1c41d1f304f08319f084f8f170f010ff,0x10404146f0b59b01bbf8c1caf0e1f1d1f,0x1000002b437f1adf1aefdec4dede0408,
      0x10e1f1d1fc41d1f3cefc3319f41cf752f,0x1de2504f404d40cef0b50017af8c146f,0x12b0e1f1adf1bbfdec4] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 4 [0x120ff] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 4 [0x1753f] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 4 [0x13d4f] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 4 [0x119e22af76a6760000013a7d367242400,0x241084280860,0x18b01505757572815f6f6130573657198,0x241084280860,0x100c5f09857980d4ff61e4fae79079dc0,0x122bfb40ab4580a0d700a7d3676724,
      0x12a7600000010ef12af10ef181a7f243f,0x10d700010ef3610ef11a7f122bf4e6f76,0x241084280860,0x241084280860,0x10012af0181cef243f2a1fb40ab4580a,0x10dc08b015010ef10ef10ef548b8b14af,
      0x1001a7f10ef1a7f0dff14af43ef1cef00,0x10dbfb40dbf00d7001313d3111fe4160f,0x1c91a3f13002e13ef128f0128f207fb4,0x11bcf025ff163f134f171f00000c9108f,0x1000000000000fa37bf019cf19cf0d4f0,0x11d1f01d1f079079bc0000000000dff,
      0x1de1504004008bb51500c5c5880880faf,0x18b000008bd7150e4ae0e1ff30e1fde15,0x1b40b422cfc40d70000e1f930e1fc38b0,0x1043b070b500002e28cf128f0128f461f,0x10000131a7f0e1ff30e1fdedcde3b041b,0x10e1f930e1fc319cfe627dfb41bb43b0,
      0x158175f58dc08b0150c99cc95d1307,0x10150fac4138fcc138fcc0dbf1c0f1c0f,0x1138fcc0dbf1c0f1c0f0a175f0adc08b,0x10d754fab163fab3d5f00000c4138fcc,0x10d0f0f6f12dfc5993ddf5c755f0d3cef,0x1133fcccc048d041d0dcb5f502400f6f,
      0x10f5f004004008bb5150672b1b1b1b16,0x10458041d07dcb5f50372b1bf31b16f4,0x16d8b010ef05702b1b1b1b16133fcccc,0x10dbf0dbf0dbf46260f97138f3f0f0ebf,0x11b16f40f5fb4049c043b070b500138f,0x1024018cf1bc8c8c8160ebfcc1b2b1bf3,
      0x11b1b1bd7133fd7cc0153f0670dcd7f5,0x10dbf1b931b0f400000008bd715067cc,0x11bb4133fb4ccb4104fb4670dc0f5037,0x134cf0ebf0e6f8b010ef0570cc1b1b,0x10000138f0dbf0dbf0dbf46260f97138f,0x11b0dbf1b931bb4f4b40ab49cb43b0,
      0x1c4111f0160f001bc8c8c8180ebf0dbf,0x18d04040bcb5b5000000000bd0bd1d0f,0x10c4111f0160f02b11adfe7de08dede04,0x8420204408e0,0x125def4de004004000b50000000000000,0x1dede0458040407bcb5b50082b881adf,
      0x11ab0dbfab557f000002b11adfe7de08,0x8420104808e0,0xc411886808e0,0x104b4070b500173f270f173f51cf46197,0xc411886808e0,0x19cde1de12b881adf25def4deb40413ef,
      0x8420204808e0,0x8420204808e0,0x19620bf96] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 4 [0x13d4f] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 4 [0x1174f756f0000143f99bbbbf608e8e0,0x100ee0e7fee019bf14ef142f01ebf373f,0x1ee119bf1142f00dbf557f0dbf0000,0x41000000101000000110000000410000040001000100100008000010020001000004000200010000800010000080040000280000010200000010800000102000000100069f6326,0x41000000101000000110000000410000040001000100100080000010000041000004000200010000800010400000040000280000010200000010800000102000000100069f6326,0x10000192f01c6f00373f0000000ee0e7f,
      0x113a7d3db24240f79a9a9a7e4d4d0c4f0,0x144130036b9107b9a22af76a67600000,0x282208482121,0x1013bff5f500c5168fa3434343282544,0x10009e08344444410afd606060171d1d,0x112cf1dcf00fff142f1c1f0129f757f,
      0x1d600601700013bf15f500f0f12cf283f,0x107b123f188f0a6fcc400000449344c3,0x10613df171d1d070f5f50eb036b91dcf,0x117a6186f000f50d58344444410afd606,0x1758f0000007449344c3d6e60613df,0x110f1f0f0f0f1f141f148f13ef12ef,
      0x485290a80960,0x10e6f558f000980d636060e8f257f154f,0x11bef0c4f120f506f135f123f244f1,0x481284280860,0x1244f19cf2a30ff000570947594eb0c4f,0x16412dfb66363c546092909a91aeff79a,
      0x10c6464] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 4 [0x13d6f] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 4 [0x10b437afc415bfd71fbf01f0fe48a08e0,0x1e4240d70d123f12af8d180182f0b4,0x184058434343a5d744441301313f40ddf,0x1040d725d7153f182910900000840ddf,0x84220010860,0x104358b40e2fb5a5000130131df4a4e4,
      0x19a434343a5d74444130131300ddfe424,0x1b5a50dff1061301300a4e41600ddf,0x84220000860,0x10143f99bbbbf60e463e4630d4f180e2f,0x1ee019bf1142f1ebf2e6f1ebf3c7f0000,0x408c001023000408c00f3f307d4c1e7e60f3003cc1e60f30811bcc025f8002046001ed98001e652644,
      0x1142f457f0dbf75af0dbf000000ee759f,0x101c6f0000000000ee0e7fee119bf1,0x420000000840000002100000004200000401008381d8008060263008080004000004000200008100cc002000130004000048000000820000008080000008200000010004aedca6,0x4200000008400000021000000042000004010082008000808026300800008400000400020000810040002040130004000048000000820000008080000008200000010004aedca6,0x1e4240f79a9a9a7e4d4d0c4f00000192f,0x11cdf1c6f000186f1c4f364f29cf0fff0,
      0x1d71e8f00f3f142f142f142f218f21df,0x112af142f180182f0b40b422cfc415bf,0x1a90c4f44000a7f4136f153f2400da9,0x1281301313f40effe4150a34343430dff,0x10b450efd33b0f0240585475bf58a5a90,0x13bf4a4e404013df43123f43025044b4,
      0x1b4a700024058b40e2f123fa500013013,0x1128130131300e400a343434300044b40,0x2080082010200408100104004010800408051a3,0x143043182509440000d30024005400a50,0x1180e2f0a5130f1091301300a4e41600,0x2100082010200408100104004020800808051a3,
      0x1a912cf090003bc413bf294f1500d4f,0x1b40b4b4c4136fd7193f0c60606061a0f,0x10272e3f11df2d7f0f5f18a91c7f26ef,0x1180323f0b40b422cfc415bfd70d3f,0x1463f75cf1300f0020cf0d3f12af142f,0x108821040a121,
      0x1246f1559f257f257f272f0272f2fff,0x1088210422121,0x141df338f75ef0272f75df246f246f,0x11246f075ff0257f2d4f055bf55af531f,0x1088210442121,0x1255f761f000002fff297f760f246f,
      0x155ef155df55cf763f762f255f2ecf,0x484284280860,0x1290f55ff765f55ff00000764f368f,0x1434f0000022af393f1113f6f766f355f,0x481284280860,0x484284280860,
      0x485284280860,0x155ef768f55df11500f462f767f462f,0x485280280860,0x4823886809e0,0x1272f2fff3f5f769f1300f04bcf39cf,0x1080a10482121,
      0x1246f246f1559f257f257f272f355f,0x4833886809e0,0x12d4f3f6f11041df0001f6f76af246f,0x4813886809e0,0x487388e809e0,0x11f6f76cf246f1246f322f176bf257f,
      0x4823886809e0,0x487388e809e0,0x1441301313d70ae42408a0147ef12fff,0x1088210482121,0x1088210482121,0x107c4161fe4f50129f8d434343a5b444,
      0x1840000013b4ceca0e2f04a500013a413,0x10ae42404313b425b4ab18291094e840a,0x84204080860,0x1e4000a9a434343a5b4444413e6131309,0x10d4f180e2f04a50dff10613a41316180,0x84200080860,
      0x10601712ef1d013bf0f50013631363,0x110af0000000f8f00834444440d6257f,0x100601700013bf105ff50083083000f8f,0x10f40000000190f0f8f5700449344c3d6,0x1d6257f06280f1712ef1d0700f500000,0x1199f0e6fa60e6f0005708344444476df,
      0x12a186f000f5007832a83a626dfa610af,0x1a6fc0000007449344c3d6e606199f17,0x107092c5f091b7ff41b7f272f199f1b0f,0x116af2fcf544f126df76ef00000d6106,0x3d398007a73001e9ccd613306b9800f4e60f31e60f5e098003ea6000fa98007b66001ed98001e631464,0x481284280860,
      0x100000940f0f1c6f31af1c6f16af2d3f,0x11f6f55cf1f6f246f770f1255f76ff,0x485284280860,0x11e7f1b0f2afc00000941f9f12c5f771f,0x485290a80960,0x10a2400c4b9464f142f148f196f1ccf86,
      0x1104fe4150a3434343b40b444000a7150,0x10d72408d54206f8da5b40281301313d7,0x135efe41500a430a43025044d3000187f,0x100013a7ceca0e2f04a500013a41307c4,0x10136eb9772f11115f19a4976129f7600,0x485284280860,
      0x481284280860,0x484284280860,0x1434343b4283fb444b49ab4a70900a24,0x1773fa5b412813e6131300ae4090a3,0x84210080860,0x144d3115f20df775f000240774f54206f,
      0x110913a41316180e4000a430a43182509,0x84200080860,0x1e6b40aab0d7000d4f180e2f04a5130f,0x1132713104fab12af58181bef10c4fb4,0x84210080860,0x1a509444413d7131302cafe42408a063,
      0x1430f000777f560f0776f008d434343,0x100e4f50132cf32cf32cf561f778f561f,0x4402110002420090004800100900024000805a2,0x1e42402c4f000e2f06a5a400130130,0x1058434343a509444413b41313f42caf,0x1061c6f06c429d4090abe0a779f01015,
      0x1281282980960,0x106a5a420df0413ba131df40e4003a0f,0x100b626af634463a50c4f444358b40e2f,0x14343431812ff1844588458a7000dff24,0x15427bf8da51812813d7131300e400a3,0x84220040860,
      0x143d325562f440840231f00d72408d,0x116a5a40013013000e41500dff430dff,0x112ff1844588458a7f410dff240000e2f,0x281282180860,0x11812813b41313f41e4150a343434318,0x281282180860,
      0x84210080860,0x1d444b484b4231f010240585427bf58a5,0x281282180860,0x1134e133bf40e4000dff430dff43d325,0x1a518a52514458b40e2f16a5a420df04,0x84220080860,
      0x166644364a527] (by decide) (by decide +kernel)
  · exact SearchNode.check _ 4 [0x13d6f] (by decide) (by decide +kernel)
private theorem vb11_12_6:nb11_12_6.Valid :=
  SearchNode.cover16 nb11_12_6 (by decide) rfl
    checkedBranches1.vb11_12_6_0 checkedBranches1.vb11_12_6_1 checkedBranches1.vb11_12_6_2 checkedBranches1.vb11_12_6_3 checkedBranches1.vb11_12_6_4 checkedBranches1.vb11_12_6_5 checkedBranches1.vb11_12_6_6 checkedBranches1.vb11_12_6_7 checkedBranches1.vb11_12_6_8 checkedBranches1.vb11_12_6_9 checkedBranches1.vb11_12_6_10 checkedBranches1.vb11_12_6_11 checkedBranches1.vb11_12_6_12 checkedBranches1.vb11_12_6_13 checkedBranches1.vb11_12_6_14 checkedBranches1.vb11_12_6_15
private theorem vb11_12:nb11_12.Valid :=
  SearchNode.cover16 nb11_12 (by decide) rfl
    checkedBranches1.vb11_12_0 checkedBranches1.vb11_12_1 checkedBranches1.vb11_12_2 checkedBranches1.vb11_12_3 checkedBranches1.vb11_12_4 checkedBranches1.vb11_12_5 vb11_12_6 checkedBranches1.vb11_12_7 checkedBranches1.vb11_12_8 checkedBranches1.vb11_12_9 checkedBranches1.vb11_12_10 checkedBranches1.vb11_12_11 checkedBranches1.vb11_12_12 checkedBranches1.vb11_12_13 checkedBranches1.vb11_12_14 checkedBranches1.vb11_12_15
private theorem tv_b11_12:TreeValid ⟨some ⟨1,0,false⟩,none,some ⟨2,1,true⟩,none,some ⟨3,0,false⟩,none,none,none⟩ true 105 ⟨2,128,⟨2,[],0,[1]⟩⟩ [⟨1,129,⟨1,[],0,[]⟩⟩,⟨0,128,⟨0,[],0,[]⟩⟩]:=vb11_12
private theorem vb11_13_2:nb11_13_2.Valid :=
  SearchNode.cover16 nb11_13_2 (by decide) rfl
    checkedBranches1.vb11_13_2_0 checkedBranches1.vb11_13_2_1 checkedBranches1.vb11_13_2_2 checkedBranches1.vb11_13_2_3 checkedBranches1.vb11_13_2_4 checkedBranches1.vb11_13_2_5 checkedBranches1.vb11_13_2_6 checkedBranches1.vb11_13_2_7 checkedBranches1.vb11_13_2_8 checkedBranches1.vb11_13_2_9 checkedBranches1.vb11_13_2_10 checkedBranches1.vb11_13_2_11 checkedBranches1.vb11_13_2_12 checkedBranches1.vb11_13_2_13 checkedBranches1.vb11_13_2_14 checkedBranches1.vb11_13_2_15
private theorem vb11_13:nb11_13.Valid :=
  SearchNode.cover16 nb11_13 (by decide) rfl
    checkedBranches1.vb11_13_0 checkedBranches1.vb11_13_1 vb11_13_2 checkedBranches1.vb11_13_3 checkedBranches1.vb11_13_4 checkedBranches1.vb11_13_5 checkedBranches1.vb11_13_6 checkedBranches1.vb11_13_7 checkedBranches1.vb11_13_8 checkedBranches1.vb11_13_9 checkedBranches1.vb11_13_10 checkedBranches1.vb11_13_11 checkedBranches1.vb11_13_12 checkedBranches1.vb11_13_13 checkedBranches1.vb11_13_14 checkedBranches1.vb11_13_15
private theorem tv_b11_13:TreeValid ⟨some ⟨1,0,false⟩,none,some ⟨2,1,true⟩,none,some ⟨3,0,true⟩,none,none,none⟩ true 105 ⟨2,128,⟨2,[],0,[1]⟩⟩ [⟨1,129,⟨1,[],0,[]⟩⟩,⟨0,128,⟨0,[],0,[]⟩⟩]:=vb11_13
def baseTable:Table:=Table.empty.set 0 0 ⟨1,0,false⟩
def h0:HistItem:=⟨0,128,startPos⟩
def h1:HistItem:=⟨1,129,startPos.move ⟨1,0,false⟩⟩
theorem h3_proof:OMA.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3:=by
  unfold OMA.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3
  intro _entry M _run hFirst hM10 ⟨d,hthird⟩ hRun _hUsed hForm hLoop _hNe
  have hG:GoodMachine M:=⟨hRun,hForm,hLoop⟩
  have hm0:Matches M baseTable:=by
    intro q a m hget
    fin_cases q <;> fin_cases a <;> simp [baseTable,Table.set,Table.empty,Table.get] at hget
    subst hget;exact hFirst
  have hrun1:M.multiStep (Machine.init []) 1=some h1.c.view:=by
    rw [Machine.multiStep_one]
    exact step_move hm0 startPos ⟨1,0,false⟩ rfl
  have hv:HistValid M [h1,h0]:=by
    intro h hh
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
    rcases hh with rfl | rfl
    · exact ⟨by decide,hrun1⟩
    · exact ⟨by decide,rfl⟩
  have hm:Matches M (baseTable.set 1 0 ⟨2,1,true⟩):=matches_set hm0 hM10
  let h2:HistItem:=⟨2,128,h1.c.move ⟨2,1,true⟩⟩
  have live2:M.multiStep (Machine.init []) 2=some h2.c.view:=by
    change M.multiStep (Machine.init []) (1+1)=_
    rw [Machine.multiStep_succ,hrun1]
    exact step_move hm h1.c ⟨2,1,true⟩ rfl
  have hv2:HistValid M (h2 :: [h1,h0]):=by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨by decide,live2⟩
    · exact hv x hx
  cases d
  · exact tv_b11_13 M hG (matches_set hm (m:=⟨3,0,true⟩) hthird) rfl hv2 (by simp)
  · exact tv_b11_12 M hG (matches_set hm (m:=⟨3,0,false⟩) hthird) rfl hv2 (by simp)
end OMA.BB4H1
theorem solution:OMA.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3 :=
  OMA.BB4H1.h3_proof
end ChildH3
namespace ChildH4
namespace OMA.BB4H4C31
open Turing Turing.BusyBeaver
abbrev Symbol:=Fin 2
abbrev State:=Fin 4
abbrev Key:=State × Symbol
abbrev Machine4:=Machine Symbol State
structure Move where
  state:State
  write:Symbol
  left:Bool
  deriving DecidableEq
structure Table where
  t00:Option Move
  t01:Option Move
  t10:Option Move
  t11:Option Move
  t20:Option Move
  t21:Option Move
  t30:Option Move
  t31:Option Move
private def Table.empty:Table:=⟨none,none,none,none,none,none,none,none⟩
private def Table.get (tb:Table) (q:State) (a:Symbol):Option Move :=
  match q.val,a.val with
  | 0,0=>tb.t00
  | 0,_=>tb.t01
  | 1,0=>tb.t10
  | 1,_=>tb.t11
  | 2,0=>tb.t20
  | 2,_=>tb.t21
  | _,0=>tb.t30
  | _,_=>tb.t31
private def Table.set (tb:Table) (q:State) (a:Symbol) (m:Move):Table :=
  match q.val,a.val with
  | 0,0=>{ tb with t00:=some m }
  | 0,_=>{ tb with t01:=some m }
  | 1,0=>{ tb with t10:=some m }
  | 1,_=>{ tb with t11:=some m }
  | 2,0=>{ tb with t20:=some m }
  | 2,_=>{ tb with t21:=some m }
  | _,0=>{ tb with t30:=some m }
  | _,_=>{ tb with t31:=some m }
private def Move.flip (m:Move):Move:={ m with left:=!m.left }
private def Table.flip (tb:Table):Table :=
  ⟨tb.t00.map Move.flip,tb.t01.map Move.flip,
   tb.t10.map Move.flip,tb.t11.map Move.flip,
   tb.t20.map Move.flip,tb.t21.map Move.flip,
   tb.t30.map Move.flip,tb.t31.map Move.flip⟩
private theorem Table.get_set_self (tb:Table) (q:State) (a:Symbol) (m:Move) :
    (tb.set q a m).get q a=some m:=by
  fin_cases q <;> fin_cases a <;> rfl
private theorem Table.get_set_ne (tb:Table) {q q':State} {a a':Symbol} (m:Move)
    (h:(q',a')≠(q,a)):(tb.set q a m).get q' a'=tb.get q' a':=by
  fin_cases q <;> fin_cases a <;> fin_cases q' <;> fin_cases a' <;>
    first | rfl | exact absurd rfl h
private theorem Table.get_flip (tb:Table) (q:State) (a:Symbol) :
    tb.flip.get q a=(tb.get q a).map Move.flip:=by
  fin_cases q <;> fin_cases a <;> rfl
structure Position where
  state:State
  ls:List Symbol
  head:Symbol
  rs:List Symbol
  deriving DecidableEq
private def startPos:Position:=⟨0,[],0,[]⟩
private def push (a:Symbol) (xs:List Symbol):List Symbol :=
  match a.val,xs with
  | 0,[]=>[]
  | _,xs=>a :: xs
private def symHead:List Symbol → Symbol
  | []=>0
  | x :: _=>x
private theorem symHead_eq_headI (xs:List Symbol):symHead xs=xs.headI:=by
  cases xs <;> rfl
private def listEq:List Symbol → List Symbol → Bool
  | [],[]=>true
  | x :: xs,y :: ys=>Nat.beq x.val y.val && listEq xs ys
  | _,_=>false
private theorem listEq_eq_true {xs ys:List Symbol} (h:listEq xs ys=true):xs=ys:=by
  induction xs generalizing ys with
  | nil=>cases ys with | nil=>rfl | cons _ _=>simp [listEq] at h
  | cons x xs ih =>
    cases ys with
    | nil=>simp [listEq] at h
    | cons y ys =>
      simp only [listEq,Bool.and_eq_true] at h
      rw [Fin.ext (Nat.eq_of_beq_eq_true h.1),ih h.2]
private def Position.move (c:Position) (m:Move):Position :=
  if m.left then ⟨m.state,c.ls.tail,symHead c.ls,push m.write c.rs⟩
  else ⟨m.state,push m.write c.ls,symHead c.rs,c.rs.tail⟩
private theorem mk_push (a:Symbol) (xs:List Symbol) :
    ListBlank.mk (push a xs)=(ListBlank.mk xs).cons a:=by
  fin_cases a
  · cases xs with
    | nil=>exact (ListBlank.cons_head_tail (ListBlank.mk ([]:List Symbol))).symm
    | cons x xs=>exact (ListBlank.cons_mk 0 (x :: xs)).symm
  · exact (ListBlank.cons_mk 1 xs).symm
private def Position.view (c:Position):Cfg Symbol State :=
  ⟨some c.state,⟨c.head,ListBlank.mk c.ls,ListBlank.mk c.rs⟩⟩
private theorem view_start:startPos.view=Machine.init []:=rfl
private def Move.command (m:Move):Option (Option State × Stmt Symbol) :=
  some (some m.state,Stmt.write m.write (if m.left then Dir.left else Dir.right))
private def Matches (M:Machine4) (tb:Table):Prop :=
  ∀ q a m,tb.get q a=some m → M q a=m.command
private theorem matches_set {M:Machine4} {tb:Table} {q:State} {a:Symbol} {m:Move}
    (hm:Matches M tb) (h:M q a=m.command):Matches M (tb.set q a m):=by
  intro q' a' m' hh
  by_cases e:(q',a')=(q,a)
  · rcases Prod.mk.inj e with ⟨rfl,rfl⟩
    rw [Table.get_set_self] at hh
    exact (Option.some.inj hh) ▸ h
  · rw [Table.get_set_ne tb m e] at hh
    exact hm q' a' m' hh
private theorem step_move {M:Machine4} {tb:Table} (hm:Matches M tb) (c:Position) (m:Move)
    (h:tb.get c.state c.head=some m) :
    M.step c.view=some (c.move m).view:=by
  have he:=hm c.state c.head m h
  cases m with
  | mk q a d =>
    cases d <;> simp [Position.view,Machine.step,he,Move.command,Position.move,
      Tape.write,Tape.move,mk_push,symHead_eq_headI]
private theorem multi_succ_front (M:Machine4) (c:Cfg Symbol State) (k:ℕ) :
    M.multiStep c (k+1)=(M.step c).bind (fun c'=>M.multiStep c' k):=by
  induction k with
  | zero=>rw [Machine.multiStep_one];cases M.step c <;> rfl
  | succ k ih =>
    rw [Machine.multiStep_succ,ih]
    cases h:M.step c with
    | none=>rfl
    | some d=>simp [Machine.multiStep_succ]
private def takePad:ℕ → List Symbol → List Symbol
  | 0,_=>[]
  | k+1,[]=>0 :: takePad k []
  | k+1,x :: xs=>x :: takePad k xs
private theorem takePad_foldr_drop (k:ℕ) (xs:List Symbol) :
    (takePad k xs).foldr ListBlank.cons (ListBlank.mk (xs.drop k))=ListBlank.mk xs:=by
  induction k generalizing xs with
  | zero=>simp [takePad]
  | succ k ih =>
    cases xs with
    | nil =>
      simp only [takePad,List.foldr_cons,List.drop_nil]
      have h0:=ih []
      simp only [List.drop_nil] at h0
      rw [h0]
      exact ListBlank.cons_head_tail (ListBlank.mk [])
    | cons x xs =>
      simp only [takePad,List.foldr_cons,List.drop_succ_cons]
      rw [ih xs,ListBlank.cons_mk]
private def runGuardedLeft (tb:Table):ℕ → State → Symbol → List Symbol → List Symbol →
    Option (State × Symbol × List Symbol × List Symbol)
  | 0,q,a,near,rs=>some (q,a,near,rs)
  | k+1,q,a,near,rs =>
    match tb.get q a with
    | none=>none
    | some m =>
      if m.left then
        match near with
        | []=>none
        | a' :: near'=>runGuardedLeft tb k m.state a' near' (push m.write rs)
      else
        runGuardedLeft tb k m.state (symHead rs) (m.write :: near) rs.tail
private def checkGuardedLeft (tb:Table) (p:ℕ) (q:State) (a:Symbol)
    (near rs:List Symbol):Bool :=
  match runGuardedLeft tb p q a near rs with
  | none=>false
  | some (q',a',near',rs') =>
    Nat.beq q'.val q.val && Nat.beq a'.val a.val && listEq rs' rs &&
      listEq (near'.take near.length) near && Nat.ble near.length near'.length
private theorem runGuardedLeft_sound {M:Machine4} {tb:Table} (hm:Matches M tb)
    (p:ℕ) (q:State) (a:Symbol) (near rs:List Symbol)
    {q':State} {a':Symbol} {near' rs':List Symbol}
    (h:runGuardedLeft tb p q a near rs=some (q',a',near',rs'))
    (tail:ListBlank Symbol) :
    M.multiStep ⟨some q,⟨a,near.foldr ListBlank.cons tail,ListBlank.mk rs⟩⟩ p =
      some ⟨some q',⟨a',near'.foldr ListBlank.cons tail,ListBlank.mk rs'⟩⟩:=by
  induction p generalizing q a near rs with
  | zero =>
    simp only [runGuardedLeft,Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl⟩
    rfl
  | succ p ih =>
    simp only [runGuardedLeft] at h
    cases ht:tb.get q a with
    | none=>simp [ht] at h
    | some m =>
      simp only [ht] at h
      have hM:=hm q a m ht
      rw [multi_succ_front]
      cases hd:m.left with
      | true =>
        simp only [hd,↓reduceIte] at h
        cases near with
        | nil=>simp at h
        | cons x xs =>
          simp only at h
          have hstep:M.step ⟨some q,⟨a,(x :: xs).foldr ListBlank.cons tail,ListBlank.mk rs⟩⟩ =
              some ⟨some m.state,⟨x,xs.foldr ListBlank.cons tail,ListBlank.mk (push m.write rs)⟩⟩:=by
            simp [Machine.step,hM,Move.command,hd,Tape.write,Tape.move,mk_push]
          rw [hstep,Option.bind_some]
          exact ih m.state x xs (push m.write rs) h
      | false =>
        simp only [hd,Bool.false_eq_true,↓reduceIte] at h
        have hstep:M.step ⟨some q,⟨a,near.foldr ListBlank.cons tail,ListBlank.mk rs⟩⟩ =
            some ⟨some m.state,⟨symHead rs,(m.write :: near).foldr ListBlank.cons tail,ListBlank.mk rs.tail⟩⟩:=by
          simp [Machine.step,hM,Move.command,hd,Tape.write,Tape.move,symHead_eq_headI]
        rw [hstep,Option.bind_some]
        exact ih m.state (symHead rs) (m.write :: near) rs.tail h
private theorem runGuardedRight_sound {M:Machine4} {tb:Table} (hm:Matches M tb)
    (p:ℕ) (q:State) (a:Symbol) (near ls:List Symbol)
    {q':State} {a':Symbol} {near' ls':List Symbol}
    (h:runGuardedLeft tb.flip p q a near ls=some (q',a',near',ls'))
    (tail:ListBlank Symbol) :
    M.multiStep ⟨some q,⟨a,ListBlank.mk ls,near.foldr ListBlank.cons tail⟩⟩ p =
      some ⟨some q',⟨a',ListBlank.mk ls',near'.foldr ListBlank.cons tail⟩⟩:=by
  induction p generalizing q a near ls with
  | zero =>
    simp only [runGuardedLeft,Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl⟩
    rfl
  | succ p ih =>
    simp only [runGuardedLeft] at h
    rw [Table.get_flip] at h
    cases ht:tb.get q a with
    | none=>simp [ht] at h
    | some m =>
      simp only [ht,Option.map_some] at h
      have hM:=hm q a m ht
      rw [multi_succ_front]
      cases hd:m.left with
      | false =>
        simp only [Move.flip,hd,Bool.not_false,↓reduceIte] at h
        cases near with
        | nil=>simp at h
        | cons x xs =>
          simp only at h
          have hstep:M.step ⟨some q,⟨a,ListBlank.mk ls,(x :: xs).foldr ListBlank.cons tail⟩⟩ =
              some ⟨some m.state,⟨x,ListBlank.mk (push m.write ls),xs.foldr ListBlank.cons tail⟩⟩:=by
            simp [Machine.step,hM,Move.command,hd,Tape.write,Tape.move,mk_push]
          rw [hstep,Option.bind_some]
          exact ih m.state x xs (push m.write ls) h
      | true =>
        simp only [Move.flip,hd,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h
        have hstep:M.step ⟨some q,⟨a,ListBlank.mk ls,near.foldr ListBlank.cons tail⟩⟩ =
            some ⟨some m.state,⟨symHead ls,ListBlank.mk ls.tail,(m.write :: near).foldr ListBlank.cons tail⟩⟩:=by
          simp [Machine.step,hM,Move.command,hd,Tape.write,Tape.move,symHead_eq_headI]
        rw [hstep,Option.bind_some]
        exact ih m.state (symHead ls) (m.write :: near) ls.tail h
private theorem foldr_append (xs ys:List Symbol) (tail:ListBlank Symbol) :
    (xs ++ ys).foldr ListBlank.cons tail=xs.foldr ListBlank.cons (ys.foldr ListBlank.cons tail):=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp [ih]
private theorem checkGuardedLeft_sound {M:Machine4} {tb:Table} (hm:Matches M tb)
    {p:ℕ} {q:State} {a:Symbol} {near rs:List Symbol}
    (h:checkGuardedLeft tb p q a near rs=true) (tail:ListBlank Symbol) :
    ∃ tail',M.multiStep ⟨some q,⟨a,near.foldr ListBlank.cons tail,ListBlank.mk rs⟩⟩ p =
      some ⟨some q,⟨a,near.foldr ListBlank.cons tail',ListBlank.mk rs⟩⟩:=by
  unfold checkGuardedLeft at h
  cases hr:runGuardedLeft tb p q a near rs with
  | none=>simp [hr] at h
  | some res =>
    rcases res with ⟨q',a',near',rs'⟩
    simp only [hr,Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hq,ha⟩,hrs⟩,htake⟩,_⟩:=h
    have hq':q'=q:=Fin.ext (Nat.eq_of_beq_eq_true hq)
    have ha':a'=a:=Fin.ext (Nat.eq_of_beq_eq_true ha)
    have hrs':rs'=rs:=listEq_eq_true hrs
    have htake':near'.take near.length=near:=listEq_eq_true htake
    subst hq';subst ha';subst hrs'
    refine ⟨(near'.drop near.length).foldr ListBlank.cons tail,?_⟩
    rw [runGuardedLeft_sound hm p q' a' near rs' hr tail]
    congr 3
    rw [← foldr_append]
    congr 1
    conv_lhs=>rw [← List.take_append_drop near.length near']
    rw [htake']
private theorem checkGuardedRight_sound {M:Machine4} {tb:Table} (hm:Matches M tb)
    {p:ℕ} {q:State} {a:Symbol} {near ls:List Symbol}
    (h:checkGuardedLeft tb.flip p q a near ls=true) (tail:ListBlank Symbol) :
    ∃ tail',M.multiStep ⟨some q,⟨a,ListBlank.mk ls,near.foldr ListBlank.cons tail⟩⟩ p =
      some ⟨some q,⟨a,ListBlank.mk ls,near.foldr ListBlank.cons tail'⟩⟩:=by
  unfold checkGuardedLeft at h
  cases hr:runGuardedLeft tb.flip p q a near ls with
  | none=>simp [hr] at h
  | some res =>
    rcases res with ⟨q',a',near',ls'⟩
    simp only [hr,Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hq,ha⟩,hls⟩,htake⟩,_⟩:=h
    have hq':q'=q:=Fin.ext (Nat.eq_of_beq_eq_true hq)
    have ha':a'=a:=Fin.ext (Nat.eq_of_beq_eq_true ha)
    have hls':ls'=ls:=listEq_eq_true hls
    have htake':near'.take near.length=near:=listEq_eq_true htake
    subst hq';subst ha';subst hls'
    refine ⟨(near'.drop near.length).foldr ListBlank.cons tail,?_⟩
    rw [runGuardedRight_sound hm p q' a' near ls' hr tail]
    congr 3
    rw [← foldr_append]
    congr 1
    conv_lhs=>rw [← List.take_append_drop near.length near']
    rw [htake']
structure HistItem where
  step:ℕ
  pos:ℕ
  c:Position
private def findRepAux (tb:Table) (cur:HistItem) (minp maxp:ℕ):List HistItem → Bool
  | []=>false
  | hi :: rest =>
    let minp':=if Nat.ble minp hi.pos then minp else hi.pos
    let maxp':=if Nat.ble maxp hi.pos then hi.pos else maxp
    let ok :=
      if Nat.ble (hi.step+1) cur.step && Nat.beq hi.c.state.val cur.c.state.val && Nat.beq hi.c.head.val cur.c.head.val then
        let p:=cur.step - hi.step
        let leftOk :=
          if Nat.ble hi.pos cur.pos && listEq hi.c.rs cur.c.rs then
            let dL:=hi.pos - minp'
            let near:=takePad dL hi.c.ls
            if listEq (takePad dL cur.c.ls) near then
              checkGuardedLeft tb p hi.c.state hi.c.head near hi.c.rs
            else false
          else false
        if leftOk then true
        else if Nat.ble cur.pos hi.pos && listEq hi.c.ls cur.c.ls then
          let dR:=maxp' - hi.pos
          let near:=takePad dR hi.c.rs
          if listEq (takePad dR cur.c.rs) near then
            checkGuardedLeft tb.flip p hi.c.state hi.c.head near hi.c.ls
          else false
        else false
      else false
    if ok then true else findRepAux tb cur minp' maxp' rest
private def findRep (tb:Table) (cur:HistItem) (prev:List HistItem):Bool :=
  findRepAux tb cur 1000 0 prev
private def HistValid (M:Machine4) (hist:List HistItem):Prop :=
  ∀ h∈hist,h.step ≤ 107∧M.multiStep (Machine.init []) h.step=some h.c.view
private def NoRepeatHyp (M:Machine4):Prop :=
  ∀ (i p:ℕ) (q:State) (a:Symbol) (side:Bool)
      (near:List Symbol) (fixed:ListBlank Symbol),0 < p → i+p ≤ 107 →
    let cfg:=fun tail:ListBlank Symbol =>
      let free:=near.foldr ListBlank.cons tail
      (⟨some q,if side then ⟨a,free,fixed⟩ else ⟨a,fixed,free⟩⟩:Cfg Symbol State)
    (∃ tail,M.multiStep (Machine.init []) i=some (cfg tail)) →
    ¬ ∀ tail,∃ tail',M.multiStep (cfg tail) p=some (cfg tail')
private theorem findRepAux_sound {M:Machine4} {tb:Table} (hm:Matches M tb)
    (hLoop:NoRepeatHyp M) {cur:HistItem} {prev:List HistItem}
    (hcur:cur.step ≤ 107) (hvalid:HistValid M prev)
    {minp maxp:ℕ} (h:findRepAux tb cur minp maxp prev=true):False:=by
  induction prev generalizing minp maxp with
  | nil=>simp [findRepAux] at h
  | cons hi rest ih =>
    unfold findRepAux at h
    dsimp only at h
    set minp':=if Nat.ble minp hi.pos then minp else hi.pos
    set maxp':=if Nat.ble maxp hi.pos then hi.pos else maxp
    by_cases hcond:(Nat.ble (hi.step+1) cur.step && Nat.beq hi.c.state.val cur.c.state.val && Nat.beq hi.c.head.val cur.c.head.val)=true
    · simp only [hcond,↓reduceIte] at h
      simp only [Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq_true_eq] at hcond
      have ⟨hstep_hi,hrun_hi⟩:=hvalid hi (List.mem_cons_self ..)
      have hp_pos:0 < cur.step - hi.step:=by omega
      have hp_le:hi.step+(cur.step - hi.step) ≤ 107:=by omega
      by_cases hleft:(if Nat.ble hi.pos cur.pos && listEq hi.c.rs cur.c.rs then
          if listEq (takePad (hi.pos - minp') cur.c.ls) (takePad (hi.pos - minp') hi.c.ls) then
            checkGuardedLeft tb (cur.step - hi.step) hi.c.state hi.c.head (takePad (hi.pos - minp') hi.c.ls) hi.c.rs
          else false else false)=true
      · split at hleft
        · split at hleft
          · exact hLoop hi.step (cur.step - hi.step) hi.c.state hi.c.head true
              (takePad (hi.pos - minp') hi.c.ls) (ListBlank.mk hi.c.rs)
              hp_pos hp_le
              ⟨ListBlank.mk (hi.c.ls.drop (hi.pos - minp')),by
                simpa [Position.view,takePad_foldr_drop] using hrun_hi⟩
              (checkGuardedLeft_sound hm hleft)
          · contradiction
        · contradiction
      · simp only [hleft,Bool.false_eq_true,↓reduceIte] at h
        by_cases hright:(if Nat.ble cur.pos hi.pos && listEq hi.c.ls cur.c.ls then
            if listEq (takePad (maxp' - hi.pos) cur.c.rs) (takePad (maxp' - hi.pos) hi.c.rs) then
              checkGuardedLeft tb.flip (cur.step - hi.step) hi.c.state hi.c.head (takePad (maxp' - hi.pos) hi.c.rs) hi.c.ls
            else false else false)=true
        · split at hright
          · split at hright
            · exact hLoop hi.step (cur.step - hi.step) hi.c.state hi.c.head false
                (takePad (maxp' - hi.pos) hi.c.rs) (ListBlank.mk hi.c.ls)
                hp_pos hp_le
                ⟨ListBlank.mk (hi.c.rs.drop (maxp' - hi.pos)),by
                  simpa [Position.view,takePad_foldr_drop] using hrun_hi⟩
                (checkGuardedRight_sound hm hright)
            · contradiction
          · contradiction
        · simp only [hright,Bool.false_eq_true,↓reduceIte] at h
          exact ih (fun x hx=>hvalid x (List.mem_cons_of_mem _ hx)) h
    · simp only [hcond,Bool.false_eq_true,↓reduceIte] at h
      exact ih (fun x hx=>hvalid x (List.mem_cons_of_mem _ hx)) h
structure TapeDFA where
  extraStates:ℕ
  code:ℕ
abbrev TapeDFA.size (D:TapeDFA):ℕ:=D.extraStates+1
private def TapeDFA.next (D:TapeDFA) (a:Symbol) (l:Fin D.size):Fin D.size :=
  ⟨(D.code * D.size / D.size^(2 * l.val+a.val)) % D.size,
    Nat.mod_lt _ (Nat.succ_pos _)⟩
private theorem TapeDFA.blank (D:TapeDFA):D.next 0 0=0:=by
  apply Fin.ext
  simp [TapeDFA.next]
structure Certificate where
  mirror:Bool
  dfa:TapeDFA
  edges:ℕ
  blankReach:ℕ
abbrev Node (cert:Certificate):=Option (State × Fin cert.dfa.size)
private def nodeId (cert:Certificate):Node cert → ℕ
  | none=>4 * cert.dfa.size
  | some (q,l)=>q.val * cert.dfa.size+l.val
private def Certificate.edgeRow (cert:Certificate) (p:Node cert) (a:Symbol):ℕ :=
  match p with
  | none=>2^(4 * cert.dfa.size)
  | some _=>(cert.edges / 2^((2 * nodeId cert p+a.val) * (4 * cert.dfa.size+1))) %
      2^(4 * cert.dfa.size+1)
private def Certificate.edge (cert:Certificate) (p:Node cert) (a:Symbol)
    (q:Node cert):Bool :=
  (cert.edgeRow p a).testBit (nodeId cert q)
private theorem edge_none (cert:Certificate) (a:Symbol) (q:Node cert) :
    cert.edge none a q=q.isNone:=by
  unfold Certificate.edge Certificate.edgeRow
  simp only [Nat.testBit_two_pow]
  rcases q with _ | ⟨q,l⟩
  · simp [nodeId]
  · have hq:q.val ≤ 3:=Nat.le_of_lt_succ q.isLt
    have hl:l.val < cert.dfa.size:=l.isLt
    have hne:4 * cert.dfa.size≠q.val * cert.dfa.size+l.val:=by
      have:q.val * cert.dfa.size ≤ 3 * cert.dfa.size:=Nat.mul_le_mul_right _ hq
      omega
    simp [nodeId,hne]
private def Certificate.onBlank (cert:Certificate) (p:Node cert):Bool :=
  cert.blankReach.testBit (nodeId cert p)
private def unpack (val:ℕ):Certificate :=
  let extra:=val / 2 % 16
  let size:=extra+1
  let dfaBase:=size^(2 * size - 1)
  let payload:=val / 32 / dfaBase
  let width:=4 * size+1
  let initialBase:=2^width
  ⟨val % 2 == 1,⟨extra,val / 32 % dfaBase⟩,payload / initialBase,payload % initialBase⟩
private def nodes (cert:Certificate):List (Node cert) :=
  none :: (List.finRange 4).flatMap fun q =>
    (List.finRange cert.dfa.size).map fun l=>some (q,l)
private theorem allFin {n:ℕ} {p:Fin n → Bool} (h:(List.finRange n).all p=true)
    (a:Fin n):p a=true:=(List.all_eq_true.mp h) a (by simp)
private theorem allNodes {cert:Certificate} {p:Node cert → Bool}
    (h:(nodes cert).all p=true) (a:Node cert):p a=true:=by
  refine (List.all_eq_true.mp h) a ?_
  rcases a with _ | ⟨q,l⟩ <;> simp [nodes]
private def checkBlank (cert:Certificate):Bool :=
  cert.onBlank (some (0,0)) && !cert.onBlank none &&
    (nodes cert).all fun p =>
      if cert.onBlank p then
        let row:=cert.edgeRow p 0
        (nodes cert).all fun q=>!row.testBit (nodeId cert q) || cert.onBlank q
      else true
private def checkAt (tb:Table) (cert:Certificate) (q:State) (a:Symbol)
    (l:Fin cert.dfa.size):Bool :=
  let p:Node cert:=some (q,l)
  let pRow:=cert.edgeRow p a
  match tb.get q a with
  | none=>pRow.testBit (4 * cert.dfa.size)
  | some m =>
    if m.left then
      (List.finRange cert.dfa.size).all fun l'=>(List.finRange 2).all fun a' =>
        if Nat.beq (cert.dfa.next a' l').val l.val then
          let sRow:=cert.edgeRow (some (m.state,l')) a'
          (nodes cert).all fun s =>
            if sRow.testBit (nodeId cert s) then
              let swRow:=cert.edgeRow s m.write
              (nodes cert).all fun t=>!swRow.testBit (nodeId cert t) || pRow.testBit (nodeId cert t)
            else true
        else true
    else pRow.testBit (nodeId cert (some (m.state,cert.dfa.next m.write l)))
private def checkMachine (tb:Table) (cert:Certificate):Bool :=
  (List.finRange 4).all fun q=>(List.finRange 2).all fun a =>
    (List.finRange cert.dfa.size).all fun l=>checkAt tb cert q a l
private def checkCertificate (tb:Table) (val:ℕ):Bool :=
  let C:=unpack val
  checkBlank C && checkMachine (if C.mirror then tb.flip else tb) C
private def CertProp (N:Machine4):Prop :=
  ∃ (n m:ℕ) (x:Fin n) (y:Fin m) (L:Fin 2 → Fin n → Fin n)
      (R:Fin 2 → Fin m → Fin m) (S:Fin 4 → Fin 2 → Fin n → Fin m → Bool),
      L 0 x=x∧R 0 y=y∧S 0 0 x y=true ∧
      ∀ q a s t i j,S q a (L s i) (R t j)=true →
        ∃ r w d,N q a=some (some r,Stmt.write w d) ∧
          (match d with
           | .left=>S r s i (R w (R t j))
           | .right=>S r t (L w (L s i)) j)=true
section CertSound
open Classical in
private def stepSubset (cert:Certificate) (a:Symbol) (B:Node cert → Bool):Node cert → Bool :=
  fun p=>decide (p=none∨∃ q:Node cert,B q=true∧cert.edge p a q=true)
private theorem stepSubset_mono {cert:Certificate} {a:Symbol} {B₁ B₂:Node cert → Bool}
    (hle:∀ p,B₁ p=true → B₂ p=true) :
    ∀ p,stepSubset cert a B₁ p=true → stepSubset cert a B₂ p=true:=by
  intro p hp
  simp only [stepSubset,decide_eq_true_eq] at hp ⊢
  rcases hp with rfl | ⟨q,hq,he⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨q,hle q hq,he⟩
private theorem iter_fixpoint {α:Type} [Fintype α] [DecidableEq α]
    (f:(α → Bool) → (α → Bool))
    (hmono:∀ B₁ B₂,(∀ p,B₁ p=true → B₂ p=true) → ∀ p,f B₁ p=true → f B₂ p=true) :
    let B:=f^[Fintype.card α] (fun _=>false)
    f B=B:=by
  have hle_step:∀ k p,(f^[k] (fun _=>false)) p=true → (f^[k+1] (fun _=>false)) p=true:=by
    intro k
    induction k with
    | zero=>intro p hp;simp at hp
    | succ k ih =>
      intro p hp
      rw [Function.iterate_succ_apply'] at hp ⊢
      exact hmono _ _ ih p hp
  have hcard_le:∀ k,(Finset.univ.filter fun p=>(f^[k] (fun _=>false)) p=true).card ≤ Fintype.card α :=
    fun k=>Finset.card_filter_le _ _ |>.trans (by simp)
  by_contra hne
  have hstrict:∀ k ≤ Fintype.card α,
      k ≤ (Finset.univ.filter fun p=>(f^[k] (fun _=>false)) p=true).card:=by
    intro k hk
    induction k with
    | zero=>simp
    | succ k ih =>
      have hk':k ≤ Fintype.card α:=Nat.le_of_succ_le hk
      have ihk:=ih hk'
      have hne_k:f^[k] (fun _=>false)≠f^[k+1] (fun _=>false):=by
        intro heq
        apply hne
        have heq':f (f^[k] (fun _=>false))=f^[k] (fun _=>false):=by
          simpa [Function.iterate_succ_apply'] using heq.symm
        have hstay:∀ m,f^[k+m] (fun _=>false)=f^[k] (fun _=>false):=by
          intro m
          induction m with
          | zero=>rfl
          | succ m ihm =>
            rw [← Nat.add_assoc,Function.iterate_succ_apply',ihm]
            exact heq'
        obtain ⟨d,hd⟩:=Nat.exists_eq_add_of_le hk'
        have h1:f^[Fintype.card α] (fun _=>false)=f^[k] (fun _=>false):=by
          rw [hd];exact hstay d
        have h2:f^[Fintype.card α+1] (fun _=>false)=f^[k] (fun _=>false):=by
          rw [hd,Nat.add_assoc];exact hstay (d+1)
        change f (f^[Fintype.card α] (fun _=>false))=f^[Fintype.card α] (fun _=>false)
        rw [← Function.iterate_succ_apply' f (Fintype.card α),h1,h2]
      have hex:∃ p,(f^[k] (fun _=>false)) p=false∧(f^[k+1] (fun _=>false)) p=true:=by
        by_contra hall
        push Not at hall
        apply hne_k
        funext p
        cases hpk:(f^[k] (fun _=>false)) p
        · cases hpk1:(f^[k+1] (fun _=>false)) p
          · rfl
          · exact absurd hpk1 (by simp [hall p hpk])
        · exact (hle_step k p hpk).symm
      obtain ⟨p,hp0,hp1⟩:=hex
      have hsub:(Finset.univ.filter fun q=>(f^[k] (fun _=>false)) q=true) ⊂
          (Finset.univ.filter fun q=>(f^[k+1] (fun _=>false)) q=true):=by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨p,by simp only [Finset.mem_filter,Finset.mem_univ,true_and];exact hp1,
            by simp only [Finset.mem_filter,Finset.mem_univ,true_and,hp0];exact Bool.false_ne_true⟩
        · intro q hq
          simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hq ⊢
          exact hle_step k q hq
      have hlt:=Finset.card_lt_card hsub
      omega
  have hfull:=hstrict (Fintype.card α) (le_refl _)
  have hle_full:=hcard_le (Fintype.card α)
  have heq_card:(Finset.univ.filter fun p=>(f^[Fintype.card α] (fun _=>false)) p=true).card=Fintype.card α :=
    le_antisymm hle_full hfull
  have hall_true:∀ p,(f^[Fintype.card α] (fun _=>false)) p=true:=by
    have hset:=Finset.eq_univ_of_card _ (by simpa using heq_card)
    intro p
    have hp:p∈Finset.univ.filter fun q=>(f^[Fintype.card α] (fun _=>false)) q=true:=by
      rw [hset];exact Finset.mem_univ p
    simpa using hp
  apply hne
  funext p
  change f (f^[Fintype.card α] (fun _=>false)) p=f^[Fintype.card α] (fun _=>false) p
  have hp':=hle_step (Fintype.card α) p (hall_true p)
  rw [Function.iterate_succ_apply'] at hp'
  rw [hall_true p,hp']
private theorem fixpoint_sub_onBlank {cert:Certificate} (hb:checkBlank cert=true) :
    let B:=(stepSubset cert 0)^[Fintype.card (Node cert)] (fun _=>false)
    ∀ p,B p=true → cert.onBlank p=false:=by
  simp only [checkBlank,Bool.and_eq_true_iff,Bool.not_eq_true_eq_eq_false] at hb
  obtain ⟨⟨_,hsink⟩,hclosure⟩:=hb
  intro B p hp
  have hstep:∀ (C:Node cert → Bool),(∀ q,C q=true → cert.onBlank q=false) →
      ∀ q,stepSubset cert 0 C q=true → cert.onBlank q=false:=by
    intro C hC q hq
    simp only [stepSubset,decide_eq_true_eq] at hq
    rcases hq with rfl | ⟨r,hr,he⟩
    · exact hsink
    · have hr0:=hC r hr
      cases hqb:cert.onBlank q
      · rfl
      · have ht:=allNodes hclosure q
        simp only [hqb,if_true] at ht
        have hn:=allNodes ht r
        have he0:(cert.edgeRow q 0).testBit (nodeId cert r)=true:=he
        simp [he0,hr0] at hn
  have hind:∀ k q,((stepSubset cert 0)^[k] (fun _=>false)) q=true → cert.onBlank q=false:=by
    intro k
    induction k with
    | zero=>intro q hq;simp at hq
    | succ k ih =>
      intro q hq
      rw [Function.iterate_succ_apply'] at hq
      exact hstep _ ih q hq
  exact hind _ p hp
private theorem cert_of_unflipped {N:Machine4} {tb:Table} {cert:Certificate}
    (hm:Matches N tb) (hb:checkBlank cert=true) (hc:checkMachine tb cert=true) :
    CertProp N:=by
  classical
  have hstart_blank:cert.onBlank (some (0,0))=true:=by
    simp only [checkBlank,Bool.and_eq_true_iff] at hb
    exact hb.1.1
  let B:=(stepSubset cert 0)^[Fintype.card (Node cert)] (fun _=>false)
  have hBfix:stepSubset cert 0 B=B :=
    iter_fixpoint (stepSubset cert 0) (fun _ _ h=>stepSubset_mono h)
  have hBsub:∀ p,B p=true → cert.onBlank p=false:=fixpoint_sub_onBlank hb
  have hB00:B (some (0,0))=false:=by
    cases h:B (some (0,0))
    · rfl
    · have:=hBsub (some (0,0)) h
      rw [hstart_blank] at this
      exact Bool.noConfusion this
  let E:=Fintype.equivFin (Node cert → Bool)
  let n:=cert.dfa.size
  let m:=Fintype.card (Node cert → Bool)
  let x:Fin n:=⟨0,Nat.succ_pos _⟩
  let y:Fin m:=E B
  let L:Fin 2 → Fin n → Fin n:=cert.dfa.next
  let R:Fin 2 → Fin m → Fin m:=fun a j=>E (stepSubset cert a (E.symm j))
  let S:Fin 4 → Fin 2 → Fin n → Fin m → Bool :=
    fun q a i j=>decide (∀ u:Node cert,(E.symm j) u=true → cert.edge (some (q,i)) a u=false)
  refine ⟨n,m,x,y,L,R,S,?_,?_,?_,?_⟩
  · exact cert.dfa.blank
  · simp [R,y,Equiv.symm_apply_apply,hBfix]
  · simp only [S,y,Equiv.symm_apply_apply]
    rw [decide_eq_true_eq]
    intro u hu
    by_contra he
    have he1:cert.edge (some ((0:State),x)) 0 u=true:=by
      cases h:cert.edge (some ((0:State),x)) 0 u
      · exact absurd h he
      · rfl
    have h00:stepSubset cert 0 B (some (0,0))=true:=by
      simp only [stepSubset,decide_eq_true_eq];exact Or.inr ⟨u,hu,he1⟩
    rw [hBfix] at h00
    rw [hB00] at h00
    exact Bool.noConfusion h00
  · intro q a s t i j hS
    simp only [S,R,Equiv.symm_apply_apply,decide_eq_true_eq] at hS
    let l:Fin n:=L s i
    let Bj:Node cert → Bool:=stepSubset cert t (E.symm j)
    have hBnone:Bj none=true:=by simp [Bj,stepSubset]
    have hchk:=allFin (allFin (allFin hc q) a) l
    simp only [checkAt] at hchk
    cases hget:tb.get q a with
    | none =>
      simp only [hget] at hchk
      have he:cert.edge (some (q,l)) a none=true:=hchk
      have hf:=hS none hBnone;rw [he] at hf;exact Bool.noConfusion hf
    | some mv =>
      simp only [hget] at hchk
      refine ⟨mv.state,mv.write,if mv.left then .left else .right,?_,?_⟩
      · simpa [Move.command] using hm q a mv hget
      · cases hleft:mv.left with
        | false =>
          simp only [Bool.false_eq_true,↓reduceIte,S]
          rw [decide_eq_true_eq]
          intro u hu
          by_contra he_step
          have he_step1:cert.edge (some (mv.state,L mv.write l)) t u=true:=by
            cases h:cert.edge (some (mv.state,L mv.write l)) t u
            · exact absurd h he_step
            · rfl
          have huBj:Bj (some (mv.state,L mv.write l))=true:=by
            simp only [Bj,stepSubset,decide_eq_true_eq]
            exact Or.inr ⟨u,hu,he_step1⟩
          simp only [hleft,Bool.false_eq_true,↓reduceIte] at hchk
          have he_q:cert.edge (some (q,l)) a (some (mv.state,L mv.write l))=true:=hchk
          have hf:=hS _ huBj;rw [he_q] at hf;exact Bool.noConfusion hf
        | true =>
          simp only [↓reduceIte,S,R,Equiv.symm_apply_apply]
          rw [decide_eq_true_eq]
          intro u' hu'
          by_contra he_u'
          have he_u'1:cert.edge (some (mv.state,i)) s u'=true:=by
            cases h:cert.edge (some (mv.state,i)) s u'
            · exact absurd h he_u'
            · rfl
          simp only [stepSubset,decide_eq_true_eq] at hu'
          have hex:∃ z:Node cert,Bj z=true∧cert.edge u' mv.write z=true:=by
            rcases hu' with rfl | ⟨z,hz,hez⟩
            · exact ⟨none,hBnone,by simp [edge_none]⟩
            · exact ⟨z,by simp only [Bj,stepSubset,decide_eq_true_eq];exact hz,hez⟩
          obtain ⟨z,hzBj,hez⟩:=hex
          simp only [hleft,↓reduceIte] at hchk
          have h1:=allFin (allFin hchk i) s
          have hbeq:Nat.beq (cert.dfa.next s i).val l.val=true:=by
            simp [l,L]
          simp only [hbeq,↓reduceIte] at h1
          have h2:=allNodes h1 u'
          have he_u'':(cert.edgeRow (some (mv.state,i)) s).testBit (nodeId cert u')=true:=he_u'1
          simp only [he_u'',↓reduceIte] at h2
          have h3:=allNodes h2 z
          have hez':(cert.edgeRow u' mv.write).testBit (nodeId cert z)=true:=hez
          simp only [hez',Bool.not_true,Bool.false_or] at h3
          have hf:=hS z hzBj;change cert.edge (some (q,L s i)) a z=true at h3;rw [h3] at hf;exact Bool.noConfusion hf
private theorem cert_of_flipped {N:Machine4} {tb:Table} {cert:Certificate}
    (hm:Matches N tb) (hb:checkBlank cert=true) (hc:checkMachine tb.flip cert=true) :
    CertProp N:=by
  classical
  have hstart_blank:cert.onBlank (some (0,0))=true:=by
    simp only [checkBlank,Bool.and_eq_true_iff] at hb
    exact hb.1.1
  let B:=(stepSubset cert 0)^[Fintype.card (Node cert)] (fun _=>false)
  have hBfix:stepSubset cert 0 B=B :=
    iter_fixpoint (stepSubset cert 0) (fun _ _ h=>stepSubset_mono h)
  have hBsub:∀ p,B p=true → cert.onBlank p=false:=fixpoint_sub_onBlank hb
  have hB00:B (some (0,0))=false:=by
    cases h:B (some (0,0))
    · rfl
    · have:=hBsub (some (0,0)) h
      rw [hstart_blank] at this
      exact Bool.noConfusion this
  let E:=Fintype.equivFin (Node cert → Bool)
  let n:=Fintype.card (Node cert → Bool)
  let m:=cert.dfa.size
  let x:Fin n:=E B
  let y:Fin m:=⟨0,Nat.succ_pos _⟩
  let L:Fin 2 → Fin n → Fin n:=fun a i=>E (stepSubset cert a (E.symm i))
  let R:Fin 2 → Fin m → Fin m:=cert.dfa.next
  let S:Fin 4 → Fin 2 → Fin n → Fin m → Bool :=
    fun q a i j=>decide (∀ u:Node cert,(E.symm i) u=true → cert.edge (some (q,j)) a u=false)
  refine ⟨n,m,x,y,L,R,S,?_,?_,?_,?_⟩
  · simp [L,x,Equiv.symm_apply_apply,hBfix]
  · exact cert.dfa.blank
  · simp only [S,x,Equiv.symm_apply_apply]
    rw [decide_eq_true_eq]
    intro u hu
    by_contra he
    have he1:cert.edge (some ((0:State),y)) 0 u=true:=by
      cases h:cert.edge (some ((0:State),y)) 0 u
      · exact absurd h he
      · rfl
    have h00:stepSubset cert 0 B (some (0,0))=true:=by
      simp only [stepSubset,decide_eq_true_eq];exact Or.inr ⟨u,hu,he1⟩
    rw [hBfix] at h00
    rw [hB00] at h00
    exact Bool.noConfusion h00
  · intro q a s t i j hS
    simp only [S,L,Equiv.symm_apply_apply,decide_eq_true_eq] at hS
    let Bi:Node cert → Bool:=stepSubset cert s (E.symm i)
    let r':Fin m:=R t j
    have hBnone:Bi none=true:=by simp [Bi,stepSubset]
    have hchk:=allFin (allFin (allFin hc q) a) r'
    simp only [checkAt,Table.get_flip] at hchk
    cases hget:tb.get q a with
    | none =>
      simp only [hget,Option.map_none] at hchk
      have he:cert.edge (some (q,r')) a none=true:=hchk
      have hf:=hS none hBnone;rw [he] at hf;exact Bool.noConfusion hf
    | some mv =>
      simp only [hget,Option.map_some] at hchk
      refine ⟨mv.state,mv.write,if mv.left then .left else .right,?_,?_⟩
      · simpa [Move.command] using hm q a mv hget
      · cases hleft:mv.left with
        | true =>
          simp only [↓reduceIte,S]
          rw [decide_eq_true_eq]
          intro u hu
          by_contra he_step
          have he_step1:cert.edge (some (mv.state,R mv.write r')) s u=true:=by
            cases h:cert.edge (some (mv.state,R mv.write r')) s u
            · exact absurd h he_step
            · rfl
          have huBi:Bi (some (mv.state,R mv.write r'))=true:=by
            simp only [Bi,stepSubset,decide_eq_true_eq]
            exact Or.inr ⟨u,hu,he_step1⟩
          simp only [Move.flip,hleft,Bool.not_true,Bool.false_eq_true,↓reduceIte] at hchk
          have he_q:cert.edge (some (q,r')) a (some (mv.state,R mv.write r'))=true:=hchk
          have hf:=hS _ huBi;rw [he_q] at hf;exact Bool.noConfusion hf
        | false =>
          simp only [Bool.false_eq_true,↓reduceIte,S,L,Equiv.symm_apply_apply]
          rw [decide_eq_true_eq]
          intro u' hu'
          by_contra he_u'
          have he_u'1:cert.edge (some (mv.state,j)) t u'=true:=by
            cases h:cert.edge (some (mv.state,j)) t u'
            · exact absurd h he_u'
            · rfl
          simp only [stepSubset,decide_eq_true_eq] at hu'
          have hex:∃ z:Node cert,Bi z=true∧cert.edge u' mv.write z=true:=by
            rcases hu' with rfl | ⟨z,hz,hez⟩
            · exact ⟨none,hBnone,by simp [edge_none]⟩
            · exact ⟨z,by simp only [Bi,stepSubset,decide_eq_true_eq];exact hz,hez⟩
          obtain ⟨z,hzBi,hez⟩:=hex
          simp only [Move.flip,hleft,Bool.not_false,↓reduceIte] at hchk
          have h1:=allFin (allFin hchk j) t
          have hbeq:Nat.beq (cert.dfa.next t j).val r'.val=true:=by
            simp [r',R]
          simp only [hbeq,↓reduceIte] at h1
          have h2:=allNodes h1 u'
          have he_u'':(cert.edgeRow (some (mv.state,j)) t).testBit (nodeId cert u')=true:=he_u'1
          simp only [he_u'',↓reduceIte] at h2
          have h3:=allNodes h2 z
          have hez':(cert.edgeRow u' mv.write).testBit (nodeId cert z)=true:=hez
          simp only [hez',Bool.not_true,Bool.false_or] at h3
          have hf:=hS z hzBi;change cert.edge (some (q,R t j)) a z=true at h3;rw [h3] at hf;exact Bool.noConfusion hf
private theorem cert_of_checkCertificate {N:Machine4} {tb:Table} {val:ℕ}
    (hm:Matches N tb) (h:checkCertificate tb val=true):CertProp N:=by
  unfold checkCertificate at h
  have ⟨hb,hcm⟩:=Bool.and_eq_true_iff.mp h
  split at hcm
  · exact cert_of_flipped hm hb hcm
  · exact cert_of_unflipped hm hb hcm
end CertSound
private def holes (tb:Table):Finset Key :=
  Finset.univ.filter fun k=>tb.get k.1 k.2=none
private theorem holes_set (tb:Table) (q:State) (a:Symbol) (m:Move) :
    holes (tb.set q a m)=(holes tb).erase (q,a):=by
  ext ⟨q',a'⟩
  simp only [holes,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase]
  by_cases e:(q',a')=(q,a)
  · rcases Prod.mk.inj e with ⟨rfl,rfl⟩
    simp [Table.get_set_self]
  · simp [Table.get_set_ne tb m e,e]
private def moves16:List Move :=
  [⟨0,0,false⟩,⟨0,0,true⟩,⟨0,1,false⟩,⟨0,1,true⟩,
   ⟨1,0,false⟩,⟨1,0,true⟩,⟨1,1,false⟩,⟨1,1,true⟩,
   ⟨2,0,false⟩,⟨2,0,true⟩,⟨2,1,false⟩,⟨2,1,true⟩,
   ⟨3,0,false⟩,⟨3,0,true⟩,⟨3,1,false⟩,⟨3,1,true⟩]
private theorem mem_moves16 (m:Move):m∈moves16:=by
  obtain ⟨q,a,d⟩:=m
  fin_cases q <;> fin_cases a <;> cases d <;> simp [moves16]
inductive StepResult where
  | rep
  | done
  | missing (q:State) (a:Symbol) (rem:ℕ) (cur:HistItem) (prev:List HistItem)
private def stepLoop (tb:Table):ℕ → HistItem → List HistItem → StepResult
  | 0,_,_=>.done
  | rem+1,cur,prev =>
    match tb.get cur.c.state cur.c.head with
    | none=>.missing cur.c.state cur.c.head (rem+1) cur prev
    | some m =>
      let nc:=cur.c.move m
      let nstep:=cur.step+1
      let npos:=if m.left then cur.pos - 1 else cur.pos+1
      let ncur:HistItem:=⟨nstep,npos,nc⟩
      let nprev:=cur :: prev
      if (Nat.beq nstep 6 || Nat.beq nstep 12 || Nat.beq nstep 24 || Nat.beq nstep 48 || Nat.beq nstep 107) &&
          findRep tb ncur nprev then
        .rep
      else
        stepLoop tb rem ncur nprev
private def checkMoves (f:Move → List ℕ → Option (List ℕ)):List Move → List ℕ → Option (List ℕ)
  | [],certs=>some certs
  | m :: ms,certs =>
    match f m certs with
    | none=>none
    | some rest=>checkMoves f ms rest
private def checkTree:ℕ → Table → ℕ → HistItem → List HistItem → List ℕ → Option (List ℕ)
  | 0,_,_,_,_,_=>none
  | holesLeft+1,tb,rem,cur,prev,certs =>
    match stepLoop tb rem cur prev with
    | .rep=>some certs
    | .done =>
      match certs with
      | []=>none
      | v :: rest=>if checkCertificate tb v then some rest else none
    | .missing q a rem' cur' prev' =>
      if Nat.beq holesLeft 0 then some certs
      else
        checkMoves (fun m rest=>checkTree holesLeft (tb.set q a m) rem' cur' prev' rest)
          moves16 certs
private theorem checkMoves_each {f:Move → List ℕ → Option (List ℕ)} {ms:List Move}
    {a b:List ℕ} (h:checkMoves f ms a=some b) {m:Move} (hm:m∈ms) :
    ∃ x y,f m x=some y:=by
  induction ms generalizing a with
  | nil=>simp at hm
  | cons head tail ih =>
    unfold checkMoves at h
    cases hh:f head a with
    | none=>simp [hh] at h
    | some mid =>
      simp only [hh] at h
      rcases List.mem_cons.mp hm with rfl | ht
      · exact ⟨a,mid,hh⟩
      · exact ih h ht
private def GoodMachine (M:Machine4):Prop :=
  (∃ q t,M.multiStep (Machine.init []) 107=some ⟨some q,t⟩) ∧
  (∀ q a,M q a=none∨∃ q' z,M q a=some (some q',z)) ∧
  NoRepeatHyp M
private def Goal (M:Machine4):Prop :=
  (∃ k ≤ 20,∀ u v,M.multiStep u k=some v → (M.step v).isSome)∨CertProp M
private theorem total_backward {M:Machine4}
    (hTot:∀ q a,∃ q' z,M q a=some (some q',z)) :
    ∃ k ≤ 20,∀ u v,M.multiStep u k=some v → (M.step v).isSome:=by
  refine ⟨1,by norm_num,?_⟩
  intro u v huv
  rw [Machine.multiStep_one] at huv
  obtain ⟨q,T⟩:=u
  cases q with
  | none=>simp [Machine.step] at huv
  | some q =>
    obtain ⟨q',z,hq⟩:=hTot q T.head
    simp only [Machine.step,hq,Option.map_some,Option.some.injEq] at huv
    subst huv
    obtain ⟨q'',z',hq'⟩:=hTot q' (match z with | Stmt.write a d=>(T.write a).move d).head
    simp [Machine.step,hq']
private theorem stepLoop_sound {M:Machine4} {tb:Table} (hm:Matches M tb)
    (hLoop:NoRepeatHyp M)
    {rem:ℕ} {cur:HistItem} {prev:List HistItem}
    (hsum:cur.step+rem=107)
    (hv:HistValid M (cur :: prev)) :
    match stepLoop tb rem cur prev with
    | .rep=>False
    | .done=>True
    | .missing q a rem' cur' prev' =>
      tb.get q a=none∧cur'.c.state=q∧cur'.c.head=a ∧
      cur'.step+rem'=107∧0 < rem' ∧
      HistValid M (cur' :: prev'):=by
  induction rem generalizing cur prev with
  | zero=>simp [stepLoop]
  | succ rem ih =>
    unfold stepLoop
    cases ht:tb.get cur.c.state cur.c.head with
    | none =>
      exact ⟨ht,rfl,rfl,hsum,Nat.succ_pos _,hv⟩
    | some m =>
      simp only []
      have ⟨hcur_le,hcur_run⟩:=hv cur (List.mem_cons_self ..)
      let ncur:HistItem:=⟨cur.step+1,if m.left then cur.pos - 1 else cur.pos+1,cur.c.move m⟩
      have hncur_run:M.multiStep (Machine.init []) (cur.step+1)=some ncur.c.view:=by
        rw [Machine.multiStep_succ,hcur_run]
        exact step_move hm cur.c m ht
      have hnv:HistValid M (ncur :: cur :: prev):=by
        intro h hh
        rcases List.mem_cons.mp hh with rfl | hh'
        · exact ⟨by dsimp [ncur];omega,hncur_run⟩
        · exact hv h hh'
      by_cases hrep:((Nat.beq (cur.step+1) 6 || Nat.beq (cur.step+1) 12 || Nat.beq (cur.step+1) 24 ||
          Nat.beq (cur.step+1) 48 || Nat.beq (cur.step+1) 107) && findRep tb ncur (cur :: prev))=true
      · rw [if_pos hrep]
        simp only [Bool.and_eq_true] at hrep
        exact findRepAux_sound hm hLoop (by dsimp [ncur];omega) hv hrep.2
      · rw [if_neg hrep]
        exact ih (by dsimp [ncur];omega) hnv
private theorem hole_defined {M:Machine4} (hG:GoodMachine M) {q:State} {a:Symbol}
    {rem':ℕ} {cur':HistItem} {prev':List HistItem}
    (hq_eq:cur'.c.state=q) (ha_eq:cur'.c.head=a)
    (hsum':cur'.step+rem'=107) (hrem_pos:0 < rem')
    (hv':HistValid M (cur' :: prev')) :
    ∃ q' z,M q a=some (some q',z):=by
  have hcur'_run:=(hv' cur' (List.mem_cons_self ..)).2
  rcases hG.2.1 q a with hMnone | hMsome
  · have hnone_next:M.multiStep (Machine.init []) (cur'.step+1)=none:=by
      rw [Machine.multiStep_succ,hcur'_run]
      simp [Machine.step,Position.view,hq_eq,ha_eq,hMnone]
    have h107:=Machine.multiStep_eq_none_mono hnone_next (by omega:cur'.step+1 ≤ 107)
    obtain ⟨q0,t0,hrun107⟩:=hG.1
    rw [h107] at hrun107
    contradiction
  · exact hMsome
private def TreeValid (tb:Table) (rem:ℕ) (cur:HistItem) (prev:List HistItem):Prop :=
  ∀ M:Machine4,GoodMachine M → Matches M tb →
    cur.step+rem=107 →
    HistValid M (cur :: prev) →
    Goal M
private theorem checkTree_sound {holesLeft:ℕ} {tb:Table}
    {rem:ℕ} {cur:HistItem} {prev:List HistItem} {cs ds:List ℕ}
    (hCount:(holes tb).card ≤ holesLeft)
    (hCheck:checkTree holesLeft tb rem cur prev cs=some ds) :
    TreeValid tb rem cur prev:=by
  induction holesLeft generalizing tb rem cur prev cs ds with
  | zero=>simp [checkTree] at hCheck
  | succ holesLeft ih =>
    intro M hG hm hsum hv
    unfold checkTree at hCheck
    have hstep:=stepLoop_sound hm hG.2.2 hsum hv
    cases hsl:stepLoop tb rem cur prev with
    | rep=>rw [hsl] at hstep;exact hstep.elim
    | done =>
      simp only [hsl] at hCheck
      cases cs with
      | nil=>simp at hCheck
      | cons v rest =>
        simp only at hCheck
        split at hCheck
        · rename_i hcert
          exact Or.inr (cert_of_checkCertificate hm hcert)
        · simp at hCheck
    | missing q a rem' cur' prev' =>
      simp only [hsl] at hCheck hstep
      obtain ⟨hnone,hq_eq,ha_eq,hsum',hrem_pos,hv'⟩:=hstep
      obtain ⟨q',⟨w,d⟩,hMqa⟩:=hole_defined hG hq_eq ha_eq hsum' hrem_pos hv'
      have hmem:(q,a)∈holes tb:=by simp [holes,hnone]
      split at hCheck
      ·
        rename_i h0
        have h0':holesLeft=0:=Nat.eq_of_beq_eq_true h0
        have hcard1:(holes tb).card=1 :=
          le_antisymm (by omega) (Finset.card_pos.mpr ⟨_,hmem⟩)
        refine Or.inl (total_backward ?_)
        intro q2 a2
        by_cases e:(q2,a2)=(q,a)
        · rcases Prod.mk.inj e with ⟨rfl,rfl⟩
          exact ⟨q',⟨w,d⟩,hMqa⟩
        · cases hget:tb.get q2 a2 with
          | none =>
            exfalso
            have hmem2:(q2,a2)∈holes tb:=by simp [holes,hget]
            have hsub:({(q,a)}:Finset Key)⊆holes tb:=Finset.singleton_subset_iff.mpr hmem
            have hEq:=Finset.eq_of_subset_of_card_le hsub (by simp [hcard1])
            rw [← hEq,Finset.mem_singleton] at hmem2
            exact e hmem2
          | some m=>exact ⟨m.state,_,hm q2 a2 m hget⟩
      · let m:Move:=⟨q',w,match d with | .left=>true | .right=>false⟩
        have hm_cmd:M q a=m.command:=by
          cases d <;> simpa [m,Move.command] using hMqa
        have hcard_next:(holes (tb.set q a m)).card ≤ holesLeft:=by
          rw [holes_set,Finset.card_erase_of_mem hmem]
          omega
        obtain ⟨x,y,hxy⟩:=checkMoves_each hCheck (mem_moves16 m)
        exact ih hcard_next hxy M hG (matches_set hm hm_cmd) hsum' hv'
private theorem branch_one {tb:Table} {rem:ℕ} {cur:HistItem} {prev:List HistItem}
    {q:State} {a:Symbol} {rem':ℕ} {cur':HistItem} {prev':List HistItem}
    (hsl:stepLoop tb rem cur prev=.missing q a rem' cur' prev')
    (hChildren:∀ m∈moves16,TreeValid (tb.set q a m) rem' cur' prev') :
    TreeValid tb rem cur prev:=by
  intro M hG hm hsum hv
  have hstep:=stepLoop_sound hm hG.2.2 hsum hv
  simp only [hsl] at hstep
  obtain ⟨hnone,hq_eq,ha_eq,hsum',hrem_pos,hv'⟩:=hstep
  obtain ⟨q',⟨w,d⟩,hMqa⟩:=hole_defined hG hq_eq ha_eq hsum' hrem_pos hv'
  let m:Move:=⟨q',w,match d with | .left=>true | .right=>false⟩
  have hm_cmd:M q a=m.command:=by cases d <;> simpa [m,Move.command] using hMqa
  exact hChildren m (mem_moves16 m) M hG (matches_set hm hm_cmd) hsum' hv'
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_L_0:TreeValid ⟨some ⟨1,0,false⟩,none,some ⟨2,1,true⟩,none,some ⟨3,1,true⟩,none,some ⟨0,0,false⟩,none⟩ 104 ⟨3,127,⟨3,[],0,[1,1]⟩⟩ [⟨2,128,⟨2,[],0,[1]⟩⟩,⟨1,129,⟨1,[],0,[]⟩⟩,⟨0,128,⟨0,[],0,[]⟩⟩]:=by
  refine checkTree_sound (holesLeft:=4) (cs:=[44538848649505,44538949312801,44538848649505,282033360478497,282033461141793,519044857478258431224927348913358577860456706946898352136632176955061585460679309884105158674298117,266529538259592713261084123339689282262670312031212436050035342328378926152146714291314930460641040420,266529538259592713261084123339689282262670312031212436093176308139508280139940854537552190859284420644,267886954284390445574071078493450397308759794386031781446571119598062259318942787106971927180902722405,84121267315105,2135991223254437984746673734937780556798411501574317053291269305080394540947142966953732060909988709,266140254622296127312129299186440290769307979327943446858122296418142644139076025152119188581832038436,91355351197792352758278187256483970604033640354,141872971417696,265750970984999482815610430483453287654720476041595239667395950134249470782536131160317453919024420900,265750970984999482815610430483466287825253209414949977460405333147096644468692756544807131083335374884,141872971417696,36319855151200,36560373319776,36319855151200,519052773592314808620951952878429528499687685824660793738222441783778821940779783000071940679505956,11429175534193259687576444552099457472706119586,571789033906465,1461507212517389554755246540980438905766912491939,571789033906465,571892213784865,35742755856673,141295972786465,141295972786465,563096120992033,563096120992033,519052773592314808620951953245298884096815844001878235966239972047389959731348967837099172441462820,1038097623321096073894050824243954207278306299171730693471514646715681313533111146990003211752020004,571789033906465,571892213883169,567425447829921,177061642766560,177061642766560,177061642766560,519052773592314808620073089333369249175410802349572862293192422692837790373524405521134468995323940,177061642766560,141979275102432,61832600598648638020570484964173728965800415309145707011219247430918064923509617443035525406669674676445523033360990694982933502699656427947531190752809713633409444409648934,141979275102432,35742755856673,141295972786465,141295972786465,563096120992033,563096120992033,268086696572633456944473943235793159315930706974597350010997670356238355588508488977327167771408150212,401481222952930212500126771340084097847224634114064840642560768271170241801574665029668293250677550788,730764778453157326950446389265263201898803537186]) (ds:=[]) (by decide) ?_
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_L_1:TreeValid ⟨some ⟨1,0,false⟩,none,some ⟨2,1,true⟩,none,some ⟨3,1,true⟩,none,some ⟨0,0,true⟩,none⟩ 104 ⟨3,127,⟨3,[],0,[1,1]⟩⟩ [⟨2,128,⟨2,[],0,[1]⟩⟩,⟨1,129,⟨1,[],0,[]⟩⟩,⟨0,128,⟨0,[],0,[]⟩⟩]:=by
  refine checkTree_sound (holesLeft:=4) (cs:=[]) (ds:=[]) (by decide) ?_
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_L_2:TreeValid ⟨some ⟨1,0,false⟩,none,some ⟨2,1,true⟩,none,some ⟨3,1,true⟩,none,some ⟨0,1,false⟩,none⟩ 104 ⟨3,127,⟨3,[],0,[1,1]⟩⟩ [⟨2,128,⟨2,[],0,[1]⟩⟩,⟨1,129,⟨1,[],0,[]⟩⟩,⟨0,128,⟨0,[],0,[]⟩⟩]:=by
  refine checkTree_sound (holesLeft:=4) (cs:=[36842267255073,36842367918369,36842267255073,290829453500705,290829554164001,22836050387010971646546585449079425585419157923,81922479172065,267859962938431858908404585158080272904445380002028743049414247542502765231922026912406642013778923877,74225662665185,2108999877295851319080180399567656152483997117571278656134397249520900453926382772388446893786190181,81922479172065,91366501612926913934966263048542120713757656994,141872971417696,141872971417696,36319855151200,36560373319776,36319855151200,290829688381729,11440325949327820864264520344157607582430136226,1461529524151540669285956585730406476968523498403,1461529524151623826848418907526698991945001239459,1461529524151623746352605793034131996904347698083,1461529524154116058352118279920486170193756717987,36842502137121,36842502137121,36842502137121,83021990505953,291929199781153,36842267484449,145694019297697,73126251864545,45638595421473,290829688381729,45638595421473,81922479172065,290829688381729,145694019101089,36842267287841,145694019101089,1461529524236694338082845244603254143563006518179,290829688185121,1461518373778941403974384608945450520566342648227,1461864035332094017699241315694576423383941030307,1461864035332094017699241315694576001169865351587,1461864035332094017699241315694576001169865351587,81922478909921,290829688185121,177061642766560,177061642766560,141979275102432,916445554892811186674355369298362573772469575127758904037356921082885570490761015984579500468315550487003486315212933928886353792429192198543617266218278283043275434489877422088600569700994523747957819546806706202023788280513943261397899348673313144842204378760,11440325938693956333165386317042978760876885922,177061642766560,177061642766560,141979275102432,141979275102432,423600289090016,1461529524151623746352644478660360197203579405219,36426158835936,141979275102432,36842368147745,1876879208076018551087024137397742849549375126105383277104444292619944063151592870861123684745644932528191953738095946783825027760714645484543560549454969790112703999506338938889104260371401850213354241815151471724212651383278084889755903831323721940870154219338760,1978884747222783456185379191100483388765130552759692159062909161175373963017227322123509295609850297551749768951612288320888437991541760332204659286546943485011581351409725222,45638595388705,290829688381729,36567889741920,290829688381729,45638595388705]) (ds:=[]) (by decide) ?_
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_L_3:TreeValid ⟨some ⟨1,0,false⟩,none,some ⟨2,1,true⟩,none,some ⟨3,1,true⟩,none,some ⟨0,1,true⟩,none⟩ 104 ⟨3,127,⟨3,[],0,[1,1]⟩⟩ [⟨2,128,⟨2,[],0,[1]⟩⟩,⟨1,129,⟨1,[],0,[]⟩⟩,⟨0,128,⟨0,[],0,[]⟩⟩]:=by
  refine checkTree_sound (holesLeft:=4) (cs:=[22858351047138910539610666257579863707628897187,283132872106273,283132872106273,283133106988321,283133106988321,36842267484449,142395484414241,177579889860897,36842267287841,142395484217633,142395484414241,283133106988321,283133106988321,1461529513350150899104942563246621978563360883619,564092452512033,564092452512033,1461529513347658677108622692564555205986360525731,564092452512033,564092519657889,564092586828065,141983167815969,282858229343521,564195632881953,45694401224110967890824698060184156271556985763,182710702405574075642589569169902778042418234275,730775907099525072145846121975095445811797984163,71752063923617,142120875205921,282858229343521,564332970909985,564332970909985,282857994461473,282857994461473,36567389839649,142120606769441,282858229343521,282858229343521,142120606769441,36842267255073,318317512631585,36842267255073]) (ds:=[]) (by decide) ?_
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_L_4:TreeValid ⟨some ⟨1,0,false⟩,none,some ⟨2,1,true⟩,none,some ⟨3,1,true⟩,none,some ⟨1,0,false⟩,none⟩ 104 ⟨3,127,⟨3,[],0,[1,1]⟩⟩ [⟨2,128,⟨2,[],0,[1]⟩⟩,⟨1,129,⟨1,[],0,[]⟩⟩,⟨0,128,⟨0,[],0,[]⟩⟩]:=by
  refine checkTree_sound (holesLeft:=4) (cs:=[24976929922695149516470799243815114423536763171,290829688381729,290829688381729,265811792590005360315000283544750211689065523584806084539262089115086989585203733232451731961627343429,79723590263073,290829688381729,290829688381729,44538848878881,150092065808673,150092065808673,290829688381729,44538848682273,150092065612065,150092065612065,290829688185121,1978643226642049188448275514282335596360334153916591705545571203266111934756485911779450602938525638149413622843903736911000338623614780312303907709066347647824836608274421542,265807737552056429439041995755217920631544499608146838780830061328379358059949560130303250816518912581,267827399859917987289356521017186770752455264120739252408581600694254743145051321482077415516658008964,150092065808673,290829688381729,150092065808673,1462934465657105647298634020235175039534737949091,571789033906465,571789033906465,1461507217961907425490261956394432624675203875235,571789033906465,571789168222497,571789168222497,213449211119840,72707427797216,571892214276385,72844862556256,72844862556256,72638704126048,72638704126048,72844862556256,72638704126048,72638704126048,72638704126048,2052371371315403541614559934292352371708363918009079696877117222637762781027665102380355344071577886433240535861246868602575022030417201507659756204906286921336954565718697766,143078384470240,495070292216288,241537395990455532404661607022772314804523262191177869786697130884535018194882324987273827821308005168166669084639520559219005995437555796326056955693086049214837369231142,44263971234081,213380558751968,213380558751968,213380558751968,213380558751968,143078384470240,495070292216288,495070292216288,72920234199392,44538848649505,44538848649505,44538848649505,44539117314337,44538982965537,72920234199392,72920234199392,143291127957984,22880651856306457964047589284486984122350699938,149576703549729,354397358393696,494932987480544,72851506333792,72851506333792]) (ds:=[]) (by decide) ?_
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_L_5:TreeValid ⟨some ⟨1,0,false⟩,none,some ⟨2,1,true⟩,none,some ⟨3,1,true⟩,none,some ⟨1,0,true⟩,none⟩ 104 ⟨3,127,⟨3,[],0,[1,1]⟩⟩ [⟨2,128,⟨2,[],0,[1]⟩⟩,⟨1,129,⟨1,[],0,[]⟩⟩,⟨0,128,⟨0,[],0,[]⟩⟩]:=by
  refine checkTree_sound (holesLeft:=4) (cs:=[]) (ds:=[]) (by decide) ?_
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_L_6:TreeValid ⟨some ⟨1,0,false⟩,none,some ⟨2,1,true⟩,none,some ⟨3,1,true⟩,none,some ⟨1,1,false⟩,none⟩ 104 ⟨3,127,⟨3,[],0,[1,1]⟩⟩ [⟨2,128,⟨2,[],0,[1]⟩⟩,⟨1,129,⟨1,[],0,[]⟩⟩,⟨0,128,⟨0,[],0,[]⟩⟩]:=by
  refine checkTree_sound (holesLeft:=4) (cs:=[8305731417490991822198750988250692466801143723125570014684467186718712480143613388964821325217687653,11507206662063704983404066160907277331625150370,265815784267942908839380841476552725439264220120388200709031968028485073768323732822143885558332333381,8305731417490991822198750988250692466801143723125570014684467186718713077082177825095652088836417637,1461864025804187743912926861876721035868440142243,11507228440135187924085906766956143749842339746,22925253537925832852675517834519905690251167138,11507228440135187924085906757732771712987563938,567494167306657,564092452512033,564092452512033,1461529513347658677108622692564555205986360525731,564092452512033,566291542913505,568490633339297,213449211119840,72707427797216,567494167765409,72844862556256,72844862556256,72844862556256,72638704126048,72638704126048,72638704126048,143078384470240,284168070629856,283961905908064,143078384470240,72844862556256,213380558751968,213380558751968,213380558751968,143078384470240,143078384470240,424699398457824,72709640292576,143078384470240,5030598816554685179475487637340248390588181852964276563075879458460657936352946620154710377441265123781712355663635903325585696623757042851385194362104845805217071086516915851413618709941080664152545057445807439615597050142542730159902366231127472143160553388079254886601675511369376935358928786706150105668640032153745990128867976336054189477370292181964289740476919812047811626,11440328570585812451527870566639035493134680995,354397358393696,72920234199392,143291127957984,91522606786552546612432809996723952924590379427,354397358393696,354397358393696,494932987480544,354397358393696,143291127957984,283751586728288,284026464635232,354397358393696,283751586728288,284026464635232,283957745158496,732180853993946377509377030002552157031226180003,283751586728288,283957745158496,284028681324896,22925253537946277599698546427630048251549844898,354397358393696,72920234199392,72851506333792,283957745158496,283957745158496]) (ds:=[]) (by decide) ?_
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_L_7:TreeValid ⟨some ⟨1,0,false⟩,none,some ⟨2,1,true⟩,none,some ⟨3,1,true⟩,none,some ⟨1,1,true⟩,none⟩ 104 ⟨3,127,⟨3,[],0,[1,1]⟩⟩ [⟨2,128,⟨2,[],0,[1]⟩⟩,⟨1,129,⟨1,[],0,[]⟩⟩,⟨0,128,⟨0,[],0,[]⟩⟩]:=by
  refine checkTree_sound (holesLeft:=4) (cs:=[]) (ds:=[]) (by decide) ?_
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_L_8:TreeValid ⟨some ⟨1,0,false⟩,none,some ⟨2,1,true⟩,none,some ⟨3,1,true⟩,none,some ⟨2,0,false⟩,none⟩ 104 ⟨3,127,⟨3,[],0,[1,1]⟩⟩ [⟨2,128,⟨2,[],0,[1]⟩⟩,⟨1,129,⟨1,[],0,[]⟩⟩,⟨0,128,⟨0,[],0,[]⟩⟩]:=by
  refine checkTree_sound (holesLeft:=4) (cs:=[39618390034528,39618390034528,265751980780621178533169708502942808043426501670120649039660670347236940229473550247493808884040398788,180360177649888,145171509545184,180360177649888,180360177649888,282362429731406690676345327770024509745648094966542045806405476232422908495307235237568497501207905156,571789033906465,571789168222497,571789168222497,35467878211873,145206540765408,145206540765408,215579582007520,215579582007520,39724693719264,39724693719264,145277809920224,145277809985760,281758482833697,74908663548128,145277340616928,145277407725792,74908663548128,145277407725792,145277407725792,145277407725792,145277810378976,145277810378976]) (ds:=[]) (by decide) ?_
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_L_9:TreeValid ⟨some ⟨1,0,false⟩,none,some ⟨2,1,true⟩,none,some ⟨3,1,true⟩,none,some ⟨2,0,true⟩,none⟩ 104 ⟨3,127,⟨3,[],0,[1,1]⟩⟩ [⟨2,128,⟨2,[],0,[1]⟩⟩,⟨1,129,⟨1,[],0,[]⟩⟩,⟨0,128,⟨0,[],0,[]⟩⟩]:=by
  refine checkTree_sound (holesLeft:=4) (cs:=[]) (ds:=[]) (by decide) ?_
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_L_10:TreeValid ⟨some ⟨1,0,false⟩,none,some ⟨2,1,true⟩,none,some ⟨3,1,true⟩,none,some ⟨2,1,false⟩,none⟩ 104 ⟨3,127,⟨3,[],0,[1,1]⟩⟩ [⟨2,128,⟨2,[],0,[1]⟩⟩,⟨1,129,⟨1,[],0,[]⟩⟩,⟨0,128,⟨0,[],0,[]⟩⟩]:=by
  refine checkTree_sound (holesLeft:=4) (cs:=[39618390034528,180360177649888,145277810116832,145277810116832,39618390034528,265752994540108411252271842382692025685938813880171198419623098311608482187255858523174602410685691844,180360177649888,180360177649888,180360177649888,11774838382263161731821259345920656661845378978,1461529524151623746352605793034131996904347698083,36567389839649,145206540765408,145206679177696,74837727381600,74837727381600,74837727381600,145206436956256,145277541943520,215579582007520,39724693719264,39724693719264,145277809920224,145277809985760,290554575855905,74908663548128,145277407725792,74908663548128,145277407725792,145277407725792,145277407725792,145277810378976,36567490502945,145419544300000,74837727381600,74908663548128]) (ds:=[]) (by decide) ?_
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_L_11:TreeValid ⟨some ⟨1,0,false⟩,none,some ⟨2,1,true⟩,none,some ⟨3,1,true⟩,none,some ⟨2,1,true⟩,none⟩ 104 ⟨3,127,⟨3,[],0,[1,1]⟩⟩ [⟨2,128,⟨2,[],0,[1]⟩⟩,⟨1,129,⟨1,[],0,[]⟩⟩,⟨0,128,⟨0,[],0,[]⟩⟩]:=by
  refine checkTree_sound (holesLeft:=4) (cs:=[]) (ds:=[]) (by decide) ?_
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_L_12:TreeValid ⟨some ⟨1,0,false⟩,none,some ⟨2,1,true⟩,none,some ⟨3,1,true⟩,none,some ⟨3,0,false⟩,none⟩ 104 ⟨3,127,⟨3,[],0,[1,1]⟩⟩ [⟨2,128,⟨2,[],0,[1]⟩⟩,⟨1,129,⟨1,[],0,[]⟩⟩,⟨0,128,⟨0,[],0,[]⟩⟩]:=by
  refine checkTree_sound (holesLeft:=4) (cs:=[249081520042175852701008967875103546052691429028832122841110366012771736957970197074685083815900635637666742658164775363776965385185003547980719153351579303204077353025318,44126632943905,79235773892704,79235773892704,79235773892704,79377579116768]) (ds:=[]) (by decide) ?_
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_L_13:TreeValid ⟨some ⟨1,0,false⟩,none,some ⟨2,1,true⟩,none,some ⟨3,1,true⟩,none,some ⟨3,0,true⟩,none⟩ 104 ⟨3,127,⟨3,[],0,[1,1]⟩⟩ [⟨2,128,⟨2,[],0,[1]⟩⟩,⟨1,129,⟨1,[],0,[]⟩⟩,⟨0,128,⟨0,[],0,[]⟩⟩]:=by
  refine checkTree_sound (holesLeft:=4) (cs:=[]) (ds:=[]) (by decide) ?_
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_L_14:TreeValid ⟨some ⟨1,0,false⟩,none,some ⟨2,1,true⟩,none,some ⟨3,1,true⟩,none,some ⟨3,1,false⟩,none⟩ 104 ⟨3,127,⟨3,[],0,[1,1]⟩⟩ [⟨2,128,⟨2,[],0,[1]⟩⟩,⟨1,129,⟨1,[],0,[]⟩⟩,⟨0,128,⟨0,[],0,[]⟩⟩]:=by
  refine checkTree_sound (holesLeft:=4) (cs:=[79235773892704,79235773892704,79510651799648,79235773892704,79441932322912,184758224160992,219977628518624]) (ds:=[]) (by decide) ?_
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_L_15:TreeValid ⟨some ⟨1,0,false⟩,none,some ⟨2,1,true⟩,none,some ⟨3,1,true⟩,none,some ⟨3,1,true⟩,none⟩ 104 ⟨3,127,⟨3,[],0,[1,1]⟩⟩ [⟨2,128,⟨2,[],0,[1]⟩⟩,⟨1,129,⟨1,[],0,[]⟩⟩,⟨0,128,⟨0,[],0,[]⟩⟩]:=by
  refine checkTree_sound (holesLeft:=4) (cs:=[]) (ds:=[]) (by decide) ?_
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_R_0:TreeValid ⟨some ⟨1,0,false⟩,none,some ⟨2,1,true⟩,none,some ⟨3,1,false⟩,none,none,some ⟨0,0,false⟩⟩ 104 ⟨3,129,⟨3,[1],1,[]⟩⟩ [⟨2,128,⟨2,[],0,[1]⟩⟩,⟨1,129,⟨1,[],0,[]⟩⟩,⟨0,128,⟨0,[],0,[]⟩⟩]:=by
  refine checkTree_sound (holesLeft:=4) (cs:=[]) (ds:=[]) (by decide) ?_
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_R_1:TreeValid ⟨some ⟨1,0,false⟩,none,some ⟨2,1,true⟩,none,some ⟨3,1,false⟩,none,none,some ⟨0,0,true⟩⟩ 104 ⟨3,129,⟨3,[1],1,[]⟩⟩ [⟨2,128,⟨2,[],0,[1]⟩⟩,⟨1,129,⟨1,[],0,[]⟩⟩,⟨0,128,⟨0,[],0,[]⟩⟩]:=by
  refine checkTree_sound (holesLeft:=4) (cs:=[88003949168736,88038308907104,36834851718177,36834985935905,9080097802336,9080097802336,732180864850997610578894849654733641819303216546,5753614230702594312420318140803585265730857379,283958013200736,5798215891240839019172621309036185704626923939,281758989945184,290555082967392,45639702684961,45639702684961,22925253537946277599546221193286166653685990818]) (ds:=[]) (by decide) ?_
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_R_2:TreeValid ⟨some ⟨1,0,false⟩,none,some ⟨2,1,true⟩,none,some ⟨3,1,false⟩,none,none,some ⟨0,1,false⟩⟩ 104 ⟨3,129,⟨3,[1],1,[]⟩⟩ [⟨2,128,⟨2,[],0,[1]⟩⟩,⟨1,129,⟨1,[],0,[]⟩⟩,⟨0,128,⟨0,[],0,[]⟩⟩]:=by
  refine checkTree_sound (holesLeft:=4) (cs:=[]) (ds:=[]) (by decide) ?_
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_R_3:TreeValid ⟨some ⟨1,0,false⟩,none,some ⟨2,1,true⟩,none,some ⟨3,1,false⟩,none,none,some ⟨0,1,true⟩⟩ 104 ⟨3,129,⟨3,[1],1,[]⟩⟩ [⟨2,128,⟨2,[],0,[1]⟩⟩,⟨1,129,⟨1,[],0,[]⟩⟩,⟨0,128,⟨0,[],0,[]⟩⟩]:=by
  refine checkTree_sound (holesLeft:=4) (cs:=[88038308907104,88003949168736,88038308907104,88038308907104,88244467337312,2108619733444055736040073945179649982523787674473684621606527587445552260624270576682443703002133508,36834851718177,36834985935905,88038308907104,88038308907104,88038308907104,1432828334178097069929407614776357822635967906,2108619733444055736040073945179649982523787674473684621606527587445552787058280127268381394756498436,88038309103712,36842368147745,45639669130529,45639534912801]) (ds:=[]) (by decide) ?_
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_R_4:TreeValid ⟨some ⟨1,0,false⟩,none,some ⟨2,1,true⟩,none,some ⟨3,1,false⟩,none,none,some ⟨1,0,false⟩⟩ 104 ⟨3,129,⟨3,[1],1,[]⟩⟩ [⟨2,128,⟨2,[],0,[1]⟩⟩,⟨1,129,⟨1,[],0,[]⟩⟩,⟨0,128,⟨0,[],0,[]⟩⟩]:=by
  refine checkTree_sound (holesLeft:=4) (cs:=[]) (ds:=[]) (by decide) ?_
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_R_5:TreeValid ⟨some ⟨1,0,false⟩,none,some ⟨2,1,true⟩,none,some ⟨3,1,false⟩,none,none,some ⟨1,0,true⟩⟩ 104 ⟨3,129,⟨3,[1],1,[]⟩⟩ [⟨2,128,⟨2,[],0,[1]⟩⟩,⟨1,129,⟨1,[],0,[]⟩⟩,⟨0,128,⟨0,[],0,[]⟩⟩]:=by
  refine checkTree_sound (holesLeft:=4) (cs:=[88003949168736,88038308907104,88038308907104,88038309103712,9079628499040,22858351036505046087704026701463228968681382819,72645146576992,495270008195552,290554680707424,281758587685216,290554680707424,354395210910048,81924626655713,81924626655713,1984440489929837483293235241291086758375741837860202614833627185401425533326208190765865034442555685500416473033491816736567212240531016896023039557550153891441492212176648998]) (ds:=[]) (by decide) ?_
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_R_6:TreeValid ⟨some ⟨1,0,false⟩,none,some ⟨2,1,true⟩,none,some ⟨3,1,false⟩,none,none,some ⟨1,1,false⟩⟩ 104 ⟨3,129,⟨3,[1],1,[]⟩⟩ [⟨2,128,⟨2,[],0,[1]⟩⟩,⟨1,129,⟨1,[],0,[]⟩⟩,⟨0,128,⟨0,[],0,[]⟩⟩]:=by
  refine checkTree_sound (holesLeft:=4) (cs:=[88003949168736,294849918909537079143611153333285870490155819706675548969323165626980068907155268111914444870606875205,88038308907104,88072636139616,88038308907104,2108619710240942818105126759540034372597267683280560935644183952026953949156605679393023547884514628,2108619710240942818105621363643031080818009042086879280656051476713042161879809224100738728112237892,3879633372942368893933662488472374990280982834119452482988331851785776201820863331890703335598394804820014736778666464327288578917016497952935506509888895225151265786820902,2078206925601301951481966219823460129171699391076949008810496939888034363125669094049311381916822852,2092399558263944989199394209130074898575743497171668906384750099236691785738398286330559558238416196,88003949168736,88038308907104,88003915614304,88038308907104,88244668663904,75256901929440,79517371074912,81716327221600,72920234199392,81716327221600,81716327221600,81716327221600,71545634949216,47099348434805540314425534894308233901624528290,86251682662880,72645146576992,75188249561568,79448844535904,86251682662880,81716327221600,88072636172384,88072636106848,88072636172384,88038308874336,88038308907104,981230230566952290560025527830757515871604043744272048388963252183562419046457259960424288245957115758348763288178619919250999435054589855218693365722972545842048571954982,88072636106848,88072636139616,48526606665797166247944886385720693071601471394,88072636106848,88038308972640,88038309103712,88038309365856,2108619710240942818105126759540034372597267683280560935644183952026963500173636937647310110550207812,81716327221600,81716327221600,81716327221600,2108619710240942818105621363643031080818009042086879280656051476713051712896840482355025290777931076,71545634949216,72645146576992,72782656834016,72920234199392,81716327221600,75119047739488,75119047739488,79517094250592,72851506333792]) (ds:=[]) (by decide) ?_
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_R_7:TreeValid ⟨some ⟨1,0,false⟩,none,some ⟨2,1,true⟩,none,some ⟨3,1,false⟩,none,none,some ⟨1,1,true⟩⟩ 104 ⟨3,129,⟨3,[1],1,[]⟩⟩ [⟨2,128,⟨2,[],0,[1]⟩⟩,⟨1,129,⟨1,[],0,[]⟩⟩,⟨0,128,⟨0,[],0,[]⟩⟩]:=by
  refine checkTree_sound (holesLeft:=4) (cs:=[123257008228448,123257008228448,123257008228448,123428806920288,480844218345187103950377741809463715496058380341319861789270347696283169464958039790788154642178881379415736991359771755405268912006409523808036265939043158931042953885838498283912005201033354933564158909178967191531220489000551603371154608510320403353174042749098760,88003949168736,88038308907104,88038308907104,88003949168736,88038308907104,88038308907104,88038309103712,497400244865504,79448374773856,88038309365856,88244467796064,72645146576992,72645146576992,215581796600288,9079829825632,266140254622296127312129299213221869627250625909798475537396539540831788541009512089385598645109364772,81924626655713,81924626655713,74844169832544]) (ds:=[]) (by decide) ?_
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_R_8:TreeValid ⟨some ⟨1,0,false⟩,none,some ⟨2,1,true⟩,none,some ⟨3,1,false⟩,none,none,some ⟨2,0,false⟩⟩ 104 ⟨3,129,⟨3,[1],1,[]⟩⟩ [⟨2,128,⟨2,[],0,[1]⟩⟩,⟨1,129,⟨1,[],0,[]⟩⟩,⟨0,128,⟨0,[],0,[]⟩⟩]:=by
  refine checkTree_sound (holesLeft:=4) (cs:=[182699551980117837340611440749834229193342723491,182699551982448538466540463099196666210047500707,182699551980117837340611440749838662424225916323,145419543841248,182699551980117837343087320828405060112153585059,182699551982448538469016343177767497128858362275,154353084533216,91522607424831215789295322887996872250614125986,154078197975520,145419544037856,182710702395252398517299516541892379303066740131,182710702395252398519775396620463210221877601699,182710702397583099645704418969825647238582378915,91522617634299148217239147694625392063429514658,91522607445766636584605418961174153757219919266,91522607445766636584605418961174153757219919266,91522608126331370426501688774824178982389847458,91522607445766636584895561157881664759149401506,182733003225355042218518944632370882091092812707,149817322375648,149679883422176,154352614902240,149817456593376,149679749204448,149679749204448,61857131127637483263755009076775401996465851725186789839515489699136229627862977748692393910118788487737424678568120878452245891749452156503334872552486461830498486422847270,143426220198368,143426622851552,143426220198368,143426622851552,143289114692064,143426622851552,182777604885893286925271247800603482529988879267,154352950446560,156620359731680,154352950446560,145281702693344,145281702693344,145281971128800,938440946050062265913693521246000812277736670033944329552078861327003370257757241110319144082767322214519619116388458973700099768174537710361874081009348737549767876702716321335218419666183660177789909844262359964663829895669041780521064597760685360845186104393160,147412283296224,147412283296224,145281836911072,154352950446560,145281836911072,145281836911072,154352950446560,154215503104480,182866808206969776337537914097783303132881888163,182866808207136254990932577630710914086997599651,183045214849122755164547126770713704888466154403,183045214849122755164619662596591743744591799203,183045214849289233817941790303641315842581865891,145419544300000]) (ds:=[]) (by decide) ?_
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_R_9:TreeValid ⟨some ⟨1,0,false⟩,none,some ⟨2,1,true⟩,none,some ⟨3,1,false⟩,none,none,some ⟨2,0,true⟩⟩ 104 ⟨3,129,⟨3,[1],1,[]⟩⟩ [⟨2,128,⟨2,[],0,[1]⟩⟩,⟨1,129,⟨1,[],0,[]⟩⟩,⟨0,128,⟨0,[],0,[]⟩⟩]:=by
  refine checkTree_sound (holesLeft:=4) (cs:=[25696044544229575384828505936284314909561849250,25696044544229575384828496491551278801527244194,48532007628023395881663588269516135775280303522,48532007628023395881663588269516135775280303522,48532007628023395881663588269518246845658697122,290417514383840,435553049250272,36567889741920,72851506333792]) (ds:=[]) (by decide) ?_
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_R_10:TreeValid ⟨some ⟨1,0,false⟩,none,some ⟨2,1,true⟩,none,some ⟨3,1,false⟩,none,none,some ⟨2,1,false⟩⟩ 104 ⟨3,129,⟨3,[1],1,[]⟩⟩ [⟨2,128,⟨2,[],0,[1]⟩⟩,⟨1,129,⟨1,[],0,[]⟩⟩,⟨0,128,⟨0,[],0,[]⟩⟩]:=by
  refine checkTree_sound (holesLeft:=4) (cs:=[16644916896595362606194719733137530198452223968205265722021357604898191729631200863325446124574727780,154353084533216,8340199424715012154549699770557994538954024863845222243612596443653748321047420327311608465526948260,149679749204448,149817456593376,149817456593376,149817188157920,149817322375648,16609688693064942194413866485572845602054608574280450093608263118845854563723652457336820354294891844,143220118391264,143288980474336,145281702693344,154352950446560,154215503104480,149817188157920,141021095135712,141021095135712,145419141646816,154353084533216,154215234669024]) (ds:=[]) (by decide) ?_
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_R_11:TreeValid ⟨some ⟨1,0,false⟩,none,some ⟨2,1,true⟩,none,some ⟨3,1,false⟩,none,none,some ⟨2,1,true⟩⟩ 104 ⟨3,129,⟨3,[1],1,[]⟩⟩ [⟨2,128,⟨2,[],0,[1]⟩⟩,⟨1,129,⟨1,[],0,[]⟩⟩,⟨0,128,⟨0,[],0,[]⟩⟩]:=by
  refine checkTree_sound (holesLeft:=4) (cs:=[88003949168736,88038308907104,88038308907104,88038309103712,88038309103712,9080097867872,9079695607904,9080098261088,9080098261088,149679749204448,145281702693344,36361228257376,36361228257376,36361228257376,61832602211931006545952620795707570920629961556582665318838464320757278005018180782647807751939661129647415584881517083439809957099473292603705926824644700917782604733726503,36327371343968,36327371343968,182710702405574075087992431570052414887610581923,72645146576992,72645146576992,72645146576992,143082679437792]) (ds:=[]) (by decide) ?_
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_R_12:TreeValid ⟨some ⟨1,0,false⟩,none,some ⟨2,1,true⟩,none,some ⟨3,1,false⟩,none,none,some ⟨3,0,false⟩⟩ 104 ⟨3,129,⟨3,[1],1,[]⟩⟩ [⟨2,128,⟨2,[],0,[1]⟩⟩,⟨1,129,⟨1,[],0,[]⟩⟩,⟨0,128,⟨0,[],0,[]⟩⟩]:=by
  refine checkTree_sound (holesLeft:=4) (cs:=[368231298514733347026056182693119085570651866530,368231298520050259009195846184734313811773244834,36834985935905,11440325949328794423484043742211855044299467171,11440325949332688660983225334358238429414695331,36833912161313,368231298514816403810605272530975465712095085986,368231298520050259009505332375142916719127315874,989336701756513946551633305859901898115939610101432257544833080886329657572483162615939414065826290204338389686058779831571048314798289717672398024251824231730676669569019686,281552563472736,281552563472736,8304780986568768591145375763158153178624701317834816914121106810927450699452556803786760229645133733,290554680707424,368231298520050259009505332375147279597909329314,284026334611936,283751586728288,284026464635232,284026464635232,281758989879648,91522433200238746533710073470342660892449184035,281758721902944,281758587685216,281758453467488,281758721902944,281758721902944,281758453467488,281758721902944,281758990338400]) (ds:=[]) (by decide) ?_
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_R_13:TreeValid ⟨some ⟨1,0,false⟩,none,some ⟨2,1,true⟩,none,some ⟨3,1,false⟩,none,none,some ⟨3,0,true⟩⟩ 104 ⟨3,129,⟨3,[1],1,[]⟩⟩ [⟨2,128,⟨2,[],0,[1]⟩⟩,⟨1,129,⟨1,[],0,[]⟩⟩,⟨0,128,⟨0,[],0,[]⟩⟩]:=by
  refine checkTree_sound (holesLeft:=4) (cs:=[72645146576992]) (ds:=[]) (by decide) ?_
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_R_14:TreeValid ⟨some ⟨1,0,false⟩,none,some ⟨2,1,true⟩,none,some ⟨3,1,false⟩,none,none,some ⟨3,1,false⟩⟩ 104 ⟨3,129,⟨3,[1],1,[]⟩⟩ [⟨2,128,⟨2,[],0,[1]⟩⟩,⟨1,129,⟨1,[],0,[]⟩⟩,⟨0,128,⟨0,[],0,[]⟩⟩]:=by
  refine checkTree_sound (holesLeft:=4) (cs:=[36834751054881,36834784613537,36834851718177,36834985935905,72020230478049,290555082901856,290555082901856,72020230478049,290555083098464,36834751054881,36834784613537,36834851718177,36834751054881,72020230478049,45694401242700729209107805293092915451662444963,72020230478049,732180864850997610578894849654733641819303216546,732180864850997610578894849654735330675605931426,283133106988321,283133140542753,732180854653160467481549638968011160332096013730,732180855333725201323445908781661185557265941922,108305154378977,290554613598560,73119742564577,281758721902944,281758721902944,281758721902944,281758721902944,730842809579781611176861012206308384338944232866,283958013135200,283751586728288,284026265405792,283751586728288,283751586728288,283751586728288,283957745158496,283957610940768,283957745158496,283958013593952,284026464635232,45761303733508096269236260193017880028296260003,37934262682657,292822358428000,292753636854112,73119742564577,290554680707424,290554680707424,290554680707424,290554814925152,290554814925152,290554814925152,281758989879648,281483843996000,290348656494944,281758721902944,281758587685216,281758721902944,281758721902944,281758990338400,732180859395928952379430107253286397505826227618,290314564929888,290555082901856,290555083098464,132932252556490215032027325598086552396264520638511020757157739547965310120690464655434109864344677700,290348656494944,290348656494944,290554814925152,290348656494944,290554814925152,290554680707424,290554814925152,290555083360608]) (ds:=[]) (by decide) ?_
  decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_R_15:TreeValid ⟨some ⟨1,0,false⟩,none,some ⟨2,1,true⟩,none,some ⟨3,1,false⟩,none,none,some ⟨3,1,true⟩⟩ 104 ⟨3,129,⟨3,[1],1,[]⟩⟩ [⟨2,128,⟨2,[],0,[1]⟩⟩,⟨1,129,⟨1,[],0,[]⟩⟩,⟨0,128,⟨0,[],0,[]⟩⟩]:=by
  refine checkTree_sound (holesLeft:=4) (cs:=[11429175534213704434447147910865753620647249826,1038097623321096073894050850658663711185768498961356785832629030709583160251095483018018375990351908,177064863992288,11440325949348265611135223702923903730371266466,291930273522977,290829554164001,290829688381729,290829688381729,290829688185121,290829688185121,102784483166724243191840649282227841814600652706,141983570069984,36567889512544,177064863992288,141983570069984,423595994122720,141983570069984,283132872106273,283133106988321,730775907091549633261815119149685599387806368675,730775907099525072225074284489359783405341934499,730775907099525031660255077186018935510839362467,283132972769569,290829688381729,290829688381729,72713870248416,72645146576992,72645146576992,72851305007200,72645146576992,143082679437792,290829554426145,213382706235872,143082679437792,11507206662084149730893739539316263617015842722,11507228440155632670956610125722439897783469986,11507228440155632670956610116499067860928694178,72645146576992,72851305007200,72645146576992,72851305007200,732180853993946377667833355031080832218314080675,283751586728288,283957745158496,39625906227296,39625906227296,22880651856306457963897681911005703819691034018,39625906227296,39625906227296,11774838382283606478691962704686952809786509218,74844169832544]) (ds:=[]) (by decide) ?_
  decide +kernel
private theorem tv_L:TreeValid ⟨some ⟨1,0,false⟩,none,some ⟨2,1,true⟩,none,some ⟨3,1,true⟩,none,none,none⟩ 107 ⟨0,128,⟨0,[],0,[]⟩⟩ []:=by
  refine branch_one (q:=3) (a:=0) (rem':=104) (cur':=⟨3,127,⟨3,[],0,[1,1]⟩⟩) (prev':=[⟨2,128,⟨2,[],0,[1]⟩⟩,⟨1,129,⟨1,[],0,[]⟩⟩,⟨0,128,⟨0,[],0,[]⟩⟩]) rfl ?_
  intro m hm
  simp only [moves16,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tv_L_0
  · exact tv_L_1
  · exact tv_L_2
  · exact tv_L_3
  · exact tv_L_4
  · exact tv_L_5
  · exact tv_L_6
  · exact tv_L_7
  · exact tv_L_8
  · exact tv_L_9
  · exact tv_L_10
  · exact tv_L_11
  · exact tv_L_12
  · exact tv_L_13
  · exact tv_L_14
  · exact tv_L_15
private theorem tv_R:TreeValid ⟨some ⟨1,0,false⟩,none,some ⟨2,1,true⟩,none,some ⟨3,1,false⟩,none,none,none⟩ 107 ⟨0,128,⟨0,[],0,[]⟩⟩ []:=by
  refine branch_one (q:=3) (a:=1) (rem':=104) (cur':=⟨3,129,⟨3,[1],1,[]⟩⟩) (prev':=[⟨2,128,⟨2,[],0,[1]⟩⟩,⟨1,129,⟨1,[],0,[]⟩⟩,⟨0,128,⟨0,[],0,[]⟩⟩]) rfl ?_
  intro m hm
  simp only [moves16,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tv_R_0
  · exact tv_R_1
  · exact tv_R_2
  · exact tv_R_3
  · exact tv_R_4
  · exact tv_R_5
  · exact tv_R_6
  · exact tv_R_7
  · exact tv_R_8
  · exact tv_R_9
  · exact tv_R_10
  · exact tv_R_11
  · exact tv_R_12
  · exact tv_R_13
  · exact tv_R_14
  · exact tv_R_15
private theorem step_proof:OMA.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H4:=by
  intro M run hA hB hC live _used form loop _hne
  have hG:GoodMachine M:=⟨live,form,loop⟩
  have hv:HistValid M [⟨0,128,startPos⟩]:=by
    intro h hh
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
    subst hh
    exact ⟨by decide,rfl⟩
  obtain ⟨d,hC⟩:=hC
  cases d with
  | left =>
    have hm:Matches M ⟨some ⟨1,0,false⟩,none,some ⟨2,1,true⟩,none,some ⟨3,1,true⟩,none,none,none⟩:=by
      intro q a m hget
      fin_cases q <;> fin_cases a <;> simp [Table.get] at hget
      · subst hget;exact hA
      · subst hget;exact hB
      · subst hget;exact hC
    exact tv_L M hG hm rfl hv
  | right =>
    have hm:Matches M ⟨some ⟨1,0,false⟩,none,some ⟨2,1,true⟩,none,some ⟨3,1,false⟩,none,none,none⟩:=by
      intro q a m hget
      fin_cases q <;> fin_cases a <;> simp [Table.get] at hget
      · subst hget;exact hA
      · subst hget;exact hB
      · subst hget;exact hC
    exact tv_R M hG hm rfl hv
end OMA.BB4H4C31
theorem solution:OMA.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H4 :=
  OMA.BB4H4C31.step_proof
end ChildH4
theorem BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_case1Proof:OMA.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H1 :=
  OMA.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.main ChildH1.solution ChildH2.solution ChildH3.solution ChildH4.solution


/-! Reflexivity of residual encodings. -/
-- Credit: @pageman
theorem BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_case2Proof : OMA.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro z hz
  rfl


theorem OMA.solution : OMA.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 :=
  OMA.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.main BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_case1Proof BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_case2Proof
