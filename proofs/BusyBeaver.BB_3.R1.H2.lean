import OMAReductions.R_BusyBeaver_BB_3_R1

/-! Step BusyBeaver.BB_3.R1.H2: zero-certificate kernel upper bound BB(3) ≤ 21. -/

namespace BB3Bound

open Turing Turing.BusyBeaver

private inductive St where
  | s0 | s1 | s2
  deriving BEq, DecidableEq

private instance : Inhabited St := ⟨.s0⟩

private def stEquivFin3 : St ≃ Fin 3 where
  toFun | .s0 => 0 | .s1 => 1 | .s2 => 2
  invFun | ⟨0, _⟩ => .s0 | ⟨1, _⟩ => .s1 | ⟨2, _⟩ => .s2
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro ⟨_ | _ | _ | _, h⟩ <;> first | rfl | omega

private instance : Fintype St := Fintype.ofEquiv (Fin 3) stEquivFin3.symm

private lemma card_st : Fintype.card St = 3 := by
  simpa using Fintype.card_congr stEquivFin3

private structure Act where
  w : Bool
  r : Bool
  ns : St
  deriving BEq

private structure Table where
  t00 : Option Act := none
  t01 : Option Act := none
  t10 : Option Act := none
  t11 : Option Act := none
  t20 : Option Act := none
  t21 : Option Act := none

private def Table.get (m : Table) : St → Bool → Option Act
  | .s0, false => m.t00 | .s0, true => m.t01
  | .s1, false => m.t10 | .s1, true => m.t11
  | .s2, false => m.t20 | .s2, true => m.t21

private def Table.set (m : Table) : St → Bool → Act → Table
  | .s0, false, a => { m with t00 := some a }
  | .s0, true,  a => { m with t01 := some a }
  | .s1, false, a => { m with t10 := some a }
  | .s1, true,  a => { m with t11 := some a }
  | .s2, false, a => { m with t20 := some a }
  | .s2, true,  a => { m with t21 := some a }

private def consT : Bool → List Bool → List Bool
  | false, [] => []
  | b, l => b :: l

private structure Pos where
  st : St
  ls : List Bool
  hd : Bool
  rs : List Bool
  deriving BEq

private def Pos.step (m : Table) (p : Pos) : Option Pos :=
  match m.get p.st p.hd with
  | none => none
  | some a =>
    if a.r then
      match p.rs with
      | [] => some ⟨a.ns, consT a.w p.ls, false, []⟩
      | b :: bs => some ⟨a.ns, consT a.w p.ls, b, bs⟩
    else
      match p.ls with
      | [] => some ⟨a.ns, [], false, consT a.w p.rs⟩
      | b :: bs => some ⟨a.ns, bs, b, consT a.w p.rs⟩

private def memB [BEq α] (a : α) : List α → Bool
  | [] => false
  | x :: xs => if a == x then true else memB a xs

-- Decider 1: 8-bit monotone 1-bit tape mask
private structure M1 where
  (r00 r01 r10 r11 r20 r21 l1 r1 : Bool)
  deriving BEq

private def M1.get (x : M1) : St → Bool → Bool
  | .s0, false => x.r00 | .s0, true => x.r01
  | .s1, false => x.r10 | .s1, true => x.r11
  | .s2, false => x.r20 | .s2, true => x.r21

private def M1.add (x : M1) : St → Bool → M1
  | .s0, false => { x with r00 := true } | .s0, true => { x with r01 := true }
  | .s1, false => { x with r10 := true } | .s1, true => { x with r11 := true }
  | .s2, false => { x with r20 := true } | .s2, true => { x with r21 := true }

private def M1.stepOne (m : Table) (st : St) (hd : Bool) (x : M1) : Option M1 :=
  if x.get st hd then
    match m.get st hd with
    | none => none
    | some a =>
      let x1 := if a.r then { x with l1 := x.l1 || a.w } else { x with r1 := x.r1 || a.w }
      let x2 := x1.add a.ns false
      let flag := if a.r then x.r1 else x.l1
      some (if flag then x2.add a.ns true else x2)
  else some x

private def M1.step (m : Table) (x : M1) : Option M1 :=
  match M1.stepOne m .s0 false x with
  | none => none
  | some x => match M1.stepOne m .s0 true x with
  | none => none
  | some x => match M1.stepOne m .s1 false x with
  | none => none
  | some x => match M1.stepOne m .s1 true x with
  | none => none
  | some x => match M1.stepOne m .s2 false x with
  | none => none
  | some x => M1.stepOne m .s2 true x

private def mask1Loop (m : Table) : Nat → M1 → Bool
  | 0, _ => false
  | n + 1, x =>
    match M1.step m x with
    | none => false
    | some x' => if x' == x then true else mask1Loop m n x'

private def mask1 (m : Table) : Bool :=
  mask1Loop m 9 ⟨true, false, false, false, false, false, false, false⟩

-- Decider 2: monotone 2-bit cell reachability
private structure M2Cfg where
  st : St
  (side b0 b1 : Bool)
  deriving BEq

private structure M2 where
  reach : List M2Cfg
  (l01 l10 l11 r01 r10 r11 : Bool)
  deriving BEq

private def M2.addL (x : M2) : Bool → Bool → M2
  | false, false => x
  | false, true  => { x with l01 := true }
  | true,  false => { x with l10 := true }
  | true,  true  => { x with l11 := true }

private def M2.addR (x : M2) : Bool → Bool → M2
  | false, false => x
  | false, true  => { x with r01 := true }
  | true,  false => { x with r10 := true }
  | true,  true  => { x with r11 := true }

private def M2.addC (c : M2Cfg) (x : M2) : M2 :=
  if memB c x.reach then x else { x with reach := c :: x.reach }

private def M2.addAll (ns : St) (side f01 f10 f11 : Bool) (x : M2) : M2 :=
  let x := x.addC ⟨ns, side, false, false⟩
  let x := if f01 then x.addC ⟨ns, side, false, true⟩ else x
  let x := if f10 then x.addC ⟨ns, side, true, false⟩ else x
  if f11 then x.addC ⟨ns, side, true, true⟩ else x

private def M2.stepOne (m : Table) (c : M2Cfg) (x : M2) : Option M2 :=
  let hd := if c.side then c.b1 else c.b0
  match m.get c.st hd with
  | none => none
  | some a =>
    let nb0 := if c.side then c.b0 else a.w
    let nb1 := if c.side then a.w else c.b1
    match c.side, a.r with
    | false, true  => some (x.addC ⟨a.ns, true, nb0, nb1⟩)
    | true,  false => some (x.addC ⟨a.ns, false, nb0, nb1⟩)
    | true,  true  => some ((x.addL nb0 nb1).addAll a.ns false x.r01 x.r10 x.r11)
    | false, false => some ((x.addR nb0 nb1).addAll a.ns true x.l01 x.l10 x.l11)

private def M2.stepList (m : Table) : List M2Cfg → M2 → Option M2
  | [], x => some x
  | c :: cs, x =>
    match M2.stepOne m c x with
    | none => none
    | some x' => M2.stepList m cs x'

private def cell2Loop (m : Table) : Nat → M2 → Bool
  | 0, _ => false
  | n + 1, x =>
    match M2.stepList m x.reach x with
    | none => false
    | some x' => if x' == x then true else cell2Loop m n x'

private def cell2 (m : Table) (side : Bool) : Bool :=
  cell2Loop m 31 ⟨[⟨.s0, side, false, false⟩], false, false, false, false, false, false⟩

-- Decider 3: Depth-5 backward unreachability
private structure PCfg where
  st : St
  ls : List (Option Bool)
  hd : Option Bool
  rs : List (Option Bool)

private def noTrue : List (Option Bool) → Bool
  | [] => true
  | some true :: _ => false
  | _ :: xs => noTrue xs

private def PCfg.matchesInit (p : PCfg) : Bool :=
  match p.st, p.hd with
  | .s0, some true => false
  | .s0, _ => noTrue p.ls && noTrue p.rs
  | _, _ => false

private def PCfg.predsOne (m : Table) (ps : St) (psym : Bool) (p : PCfg) (acc : List PCfg) : List PCfg :=
  match m.get ps psym with
  | none => acc
  | some a =>
    if a.ns == p.st then
      if a.r then
        match p.ls with
        | [] => ⟨ps, [], some psym, p.hd :: p.rs⟩ :: acc
        | none :: tl => ⟨ps, tl, some psym, p.hd :: p.rs⟩ :: acc
        | some b :: tl => if b == a.w then ⟨ps, tl, some psym, p.hd :: p.rs⟩ :: acc else acc
      else
        match p.rs with
        | [] => ⟨ps, p.hd :: p.ls, some psym, []⟩ :: acc
        | none :: tl => ⟨ps, p.hd :: p.ls, some psym, tl⟩ :: acc
        | some b :: tl => if b == a.w then ⟨ps, p.hd :: p.ls, some psym, tl⟩ :: acc else acc
    else acc

private def PCfg.predsAll (m : Table) : List PCfg → List PCfg → List PCfg
  | [], acc => acc
  | p :: ps, acc =>
    let acc := PCfg.predsOne m .s0 false p acc
    let acc := PCfg.predsOne m .s0 true p acc
    let acc := PCfg.predsOne m .s1 false p acc
    let acc := PCfg.predsOne m .s1 true p acc
    let acc := PCfg.predsOne m .s2 false p acc
    let acc := PCfg.predsOne m .s2 true p acc
    PCfg.predsAll m ps acc

private def backLoop (m : Table) : Nat → List PCfg → Bool
  | _, [] => true
  | 0, _ => false
  | n + 1, fs =>
    if fs.length > 80 || fs.any PCfg.matchesInit then false
    else backLoop m n (PCfg.predsAll m fs [])

private def addIfNone (m : Table) (st : St) (b : Bool) (acc : List PCfg) : List PCfg :=
  match m.get st b with
  | none => ⟨st, [], some b, []⟩ :: acc
  | some _ => acc

private def backward5 (m : Table) : Bool :=
  let fs := addIfNone m .s0 false (addIfNone m .s0 true (addIfNone m .s1 false
    (addIfNone m .s1 true (addIfNone m .s2 false (addIfNone m .s2 true [])))))
  backLoop m 5 fs

-- Decider 4: Exact cycler + 1-pass prefix-preserving TC_R / TC_L
private def matchPref : Nat → List Bool → List Bool → Bool
  | 0, _, _ => true
  | k + 1, a :: ps, b :: ls => if a == b then matchPref k ps ls else false
  | k + 1, false :: ps, [] => matchPref k ps []
  | _ + 1, _, _ => false

private def tc1R (m : Table) (st0 : St) (ls0 : List Bool) (hd0 : Bool) :
    Nat → St → List Bool → List Bool → Bool → List Bool → Nat → Bool
  | 0, _, _, _, _, _, _ => false
  | n + 1, st, pref, rest, hd, rs, k =>
    match m.get st hd with
    | none => false
    | some a =>
      let (nst, npref, nrest, nhd, nrs, nk) :=
        if a.r then
          match rs with
          | [] => (a.ns, a.w :: pref, rest, false, [], k)
          | b :: bs => (a.ns, a.w :: pref, rest, b, bs, k)
        else
          let rs' := consT a.w rs
          match pref with
          | b :: bs => (a.ns, bs, rest, b, rs', k)
          | [] => match rest with
            | b :: bs => (a.ns, [], bs, b, rs', k + 1)
            | [] => (a.ns, [], [], false, rs', k + 1)
      if nst == st0 && nhd == hd0 && nrs.isEmpty && matchPref nk npref ls0 then true
      else tc1R m st0 ls0 hd0 n nst npref nrest nhd nrs nk

private def tc1L (m : Table) (st0 : St) (hd0 : Bool) (rs0 : List Bool) :
    Nat → St → List Bool → Bool → List Bool → List Bool → Nat → Bool
  | 0, _, _, _, _, _, _ => false
  | n + 1, st, ls, hd, pref, rest, k =>
    match m.get st hd with
    | none => false
    | some a =>
      let (nst, nls, nhd, npref, nrest, nk) :=
        if !a.r then
          match ls with
          | [] => (a.ns, [], false, a.w :: pref, rest, k)
          | b :: bs => (a.ns, bs, b, a.w :: pref, rest, k)
        else
          let ls' := consT a.w ls
          match pref with
          | b :: bs => (a.ns, ls', b, bs, rest, k)
          | [] => match rest with
            | b :: bs => (a.ns, ls', b, [], bs, k + 1)
            | [] => (a.ns, ls', false, [], [], k + 1)
      if nst == st0 && nhd == hd0 && nls.isEmpty && matchPref nk npref rs0 then true
      else tc1L m st0 hd0 rs0 n nst nls nhd npref nrest nk

private def runHist (m : Table) : Nat → Pos → List Pos → Option (Pos × List Pos)
  | 0, p, acc => some (p, acc)
  | n + 1, p, acc =>
    match p.step m with
    | none => none
    | some nxt => runHist m n nxt (p :: acc)

private def fastTC (m : Table) (maxP : Nat) : Nat → Nat → List Pos → Bool
  | 0, 0, _ => false
  | _, _, [] => false
  | cr, cl, p :: ps =>
    let okR := match cr, p.rs with
      | _ + 1, [] => tc1R m p.st p.ls p.hd maxP p.st [] p.ls p.hd [] 0
      | _, _ => false
    if okR then true
    else
      let okL := match cl, p.ls with
        | _ + 1, [] => tc1L m p.st p.hd p.rs maxP p.st [] p.hd [] p.rs 0
        | _, _ => false
      if okL then true
      else
        let cr' := if p.rs.isEmpty && cr > 0 then cr - 1 else cr
        let cl' := if p.ls.isEmpty && cl > 0 then cl - 1 else cl
        fastTC m maxP cr' cl' ps

private def cycleOrTC (m : Table) : Bool :=
  match runHist m 14 ⟨.s0, [], false, []⟩ [] with
  | none => false
  | some (p14, h14) =>
    if memB p14 h14 then true
    else if fastTC m 8 1 1 (p14 :: h14) then true
    else match runHist m 46 p14 (p14 :: h14) with
      | none => false
      | some (p60, h60) =>
        if memB p60 h60 then true
        else fastTC m 35 4 4 (p60 :: h60)

-- Decider 5: Parity-preserving 2-bit ordered CTL
private inductive Seg where
  | one (b : Bool)
  | rep (a b : Bool)
  deriving BEq

private def dropZ : List Seg → List Seg
  | [] => []
  | s :: ss =>
    match dropZ ss with
    | [] => match s with
      | .one false | .rep false false => []
      | _ => [s]
    | ss' => s :: ss'

private def mergePass : List Seg → List Seg
  | .rep a b :: .rep c d :: ss =>
    if a == c && b == d then .rep a b :: mergePass ss
    else .rep a b :: mergePass (.rep c d :: ss)
  | .one a :: .one b :: .rep c d :: ss =>
    if a == c && b == d then .rep a b :: mergePass ss
    else .one a :: mergePass (.one b :: .rep c d :: ss)
  | .rep a b :: .one c :: .one d :: ss =>
    if a == c && b == d then .rep a b :: mergePass ss
    else .rep a b :: mergePass (.one c :: .one d :: ss)
  | .one a :: .one b :: .one c :: .one d :: ss =>
    if a == c && b == d then .rep a b :: mergePass ss
    else .one a :: mergePass (.one b :: .one c :: .one d :: ss)
  | s :: ss => s :: mergePass ss
  | [] => []

private def normH (h : List Seg) : List Seg :=
  dropZ (mergePass (mergePass (dropZ h)))

private def pushH (w : Bool) (h : List Seg) : List Seg :=
  normH (.one w :: h)

private structure CTLState where
  st : St
  hd : Bool
  ls : List Seg
  rs : List Seg
  deriving BEq

private def addState (c : CTLState) (vis q : List CTLState) : List CTLState × List CTLState :=
  if memB c vis then (vis, q) else (c :: vis, c :: q)

private def ctlLoop (m : Table) : Nat → List CTLState → List CTLState → Bool
  | _, _, [] => true
  | 0, _, _ => false
  | n + 1, vis, c :: q =>
    if vis.length > 300 then false
    else match m.get c.st c.hd with
    | none => false
    | some a =>
      if a.r then
        let nl := pushH a.w c.ls
        if nl.length > 6 then false
        else match c.rs with
        | [] =>
          let (vis, q) := addState ⟨a.ns, false, nl, []⟩ vis q
          ctlLoop m n vis q
        | .one b :: hs =>
          let (vis, q) := addState ⟨a.ns, b, nl, hs⟩ vis q
          ctlLoop m n vis q
        | .rep x y :: hs =>
          let (vis, q) := addState ⟨a.ns, x, nl, normH (.one y :: .rep x y :: hs)⟩ vis q
          let (vis, q) := addState ⟨a.ns, x, nl, normH (.one y :: hs)⟩ vis q
          ctlLoop m n vis q
      else
        let nr := pushH a.w c.rs
        if nr.length > 6 then false
        else match c.ls with
        | [] =>
          let (vis, q) := addState ⟨a.ns, false, [], nr⟩ vis q
          ctlLoop m n vis q
        | .one b :: hs =>
          let (vis, q) := addState ⟨a.ns, b, hs, nr⟩ vis q
          ctlLoop m n vis q
        | .rep x y :: hs =>
          let (vis, q) := addState ⟨a.ns, x, normH (.one y :: .rep x y :: hs), nr⟩ vis q
          let (vis, q) := addState ⟨a.ns, x, normH (.one y :: hs), nr⟩ vis q
          ctlLoop m n vis q

private def parityCTL (m : Table) : Bool :=
  let init : CTLState := ⟨.s0, false, [], []⟩
  ctlLoop m 350 [init] [init]

private def nonHalting (m : Table) : Bool :=
  mask1 m || cycleOrTC m || cell2 m false || cell2 m true || parityCTL m || backward5 m

private def findUnassigned (m : Table) : Nat → Pos → Option (Nat × Pos)
  | 0, _ => none
  | n + 1, p =>
    match m.get p.st p.hd with
    | none => some (n + 1, p)
    | some _ =>
      match p.step m with
      | none => none
      | some nxt => findUnassigned m n nxt

private def tnfCheck : Nat → Table → Nat → Pos → Bool
  | 0, m, rem, p =>
    match findUnassigned m rem p with
    | some _ => true
    | none => nonHalting m
  | fuel + 1, m, rem, p =>
    match findUnassigned m rem p with
    | none => nonHalting m
    | some (rem', p') =>
      let st := p'.st; let hd := p'.hd
      let go (a : Act) : Bool :=
        let m' := m.set st hd a
        match p'.step m' with
        | none => false
        | some nxt => tnfCheck fuel m' (rem' - 1) nxt
      go ⟨false, false, .s0⟩ && go ⟨false, true, .s0⟩ &&
      go ⟨true,  false, .s0⟩ && go ⟨true,  true, .s0⟩ &&
      go ⟨false, false, .s1⟩ && go ⟨false, true, .s1⟩ &&
      go ⟨true,  false, .s1⟩ && go ⟨true,  true, .s1⟩ &&
      go ⟨false, false, .s2⟩ && go ⟨false, true, .s2⟩ &&
      go ⟨true,  false, .s2⟩ && go ⟨true,  true, .s2⟩

-- =============================================================================
-- Soundness proofs
-- =============================================================================

private lemma st_default : (default : St) = .s0 := rfl

private lemma st_beq_eq {a b : St} : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

private lemma st_ibeq_eq {a b : St} : instBEqSt.beq a b = true ↔ a = b := st_beq_eq

private instance : LawfulBEq St where
  eq_of_beq h := st_beq_eq.mp h
  rfl := by intro a; exact st_beq_eq.mpr rfl

private lemma list_beq_eq [BEq α] [LawfulBEq α] {l1 l2 : List α} :
    l1.beq l2 = true ↔ l1 = l2 := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> simp [List.beq]
  | cons x xs ih => cases l2 <;> simp [List.beq, ih]

private lemma act_beq_eq {a b : Act} : (a == b) = true ↔ a = b := by
  rcases a with ⟨w1, r1, x1⟩; rcases b with ⟨w2, r2, x2⟩
  simp [BEq.beq, instBEqAct.beq, st_ibeq_eq]

private instance : LawfulBEq Act where
  eq_of_beq h := act_beq_eq.mp h
  rfl := by intro a; exact act_beq_eq.mpr rfl

private lemma m1_beq_eq {a b : M1} : (a == b) = true ↔ a = b := by
  rcases a with ⟨a1,a2,a3,a4,a5,a6,a7,a8⟩; rcases b with ⟨b1,b2,b3,b4,b5,b6,b7,b8⟩
  simp [BEq.beq, instBEqM1.beq]

private instance : LawfulBEq M1 where
  eq_of_beq h := m1_beq_eq.mp h
  rfl := by intro a; exact m1_beq_eq.mpr rfl

private lemma m2cfg_beq_eq {a b : M2Cfg} : (a == b) = true ↔ a = b := by
  rcases a with ⟨q1, x1, y1, z1⟩; rcases b with ⟨q2, x2, y2, z2⟩
  simp [BEq.beq, instBEqM2Cfg.beq, st_ibeq_eq]

private instance : LawfulBEq M2Cfg where
  eq_of_beq h := m2cfg_beq_eq.mp h
  rfl := by intro a; exact m2cfg_beq_eq.mpr rfl

private lemma m2_beq_eq {a b : M2} : (a == b) = true ↔ a = b := by
  rcases a with ⟨r1,a1,a2,a3,a4,a5,a6⟩; rcases b with ⟨r2,b1,b2,b3,b4,b5,b6⟩
  simp [BEq.beq, instBEqM2.beq, list_beq_eq]

private instance : LawfulBEq M2 where
  eq_of_beq h := m2_beq_eq.mp h
  rfl := by intro a; exact m2_beq_eq.mpr rfl

private lemma pos_beq_eq {a b : Pos} : (a == b) = true ↔ a = b := by
  rcases a with ⟨q1, l1, h1, r1⟩; rcases b with ⟨q2, l2, h2, r2⟩
  simp [BEq.beq, instBEqPos.beq, st_ibeq_eq, list_beq_eq]

private instance : LawfulBEq Pos where
  eq_of_beq h := pos_beq_eq.mp h
  rfl := by intro a; exact pos_beq_eq.mpr rfl

private lemma seg_beq_eq {a b : Seg} : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> simp [BEq.beq, instBEqSeg.beq]

private instance : LawfulBEq Seg where
  eq_of_beq h := seg_beq_eq.mp h
  rfl := by intro a; exact seg_beq_eq.mpr rfl

private lemma ctl_beq_eq {a b : CTLState} : (a == b) = true ↔ a = b := by
  rcases a with ⟨q1, h1, l1, r1⟩; rcases b with ⟨q2, h2, l2, r2⟩
  simp [BEq.beq, instBEqCTLState.beq, st_ibeq_eq, list_beq_eq]

private instance : LawfulBEq CTLState where
  eq_of_beq h := ctl_beq_eq.mp h
  rfl := by intro a; exact ctl_beq_eq.mpr rfl

private lemma memB_iff [BEq α] [LawfulBEq α] {a : α} {l : List α} :
    memB a l = true ↔ a ∈ l := by
  induction l with
  | nil => simp [memB]
  | cons x xs ih =>
    simp only [memB, List.mem_cons]
    split_ifs with h
    · simp [eq_of_beq h]
    · rw [ih]; constructor
      · exact Or.inr
      · rintro (rfl | hm)
        · simp at h
        · exact hm

private lemma cons_false_nil : (ListBlank.mk [] : ListBlank Bool).cons false = ListBlank.mk [] :=
  Quotient.sound' (Or.inr ⟨1, rfl⟩)

private lemma mk_consT (w : Bool) (l : List Bool) :
    ListBlank.mk (consT w l) = (ListBlank.mk l).cons w := by
  cases w <;> cases l <;> try rfl
  exact cons_false_nil.symm

private def Pos.toCfg (p : Pos) : Cfg Bool St :=
  ⟨some p.st, ⟨p.hd, ListBlank.mk p.ls, ListBlank.mk p.rs⟩⟩

private def Matches (m : Table) (M : Machine Bool St) : Prop :=
  ∀ st hd a, m.get st hd = some a →
    M st hd = some (some a.ns, Stmt.write a.w (if a.r then .right else .left))

private lemma pos_step_sound {m : Table} {M : Machine Bool St} (hM : Matches m M)
    {p p' : Pos} (hs : p.step m = some p') : M.step p.toCfg = some p'.toCfg := by
  unfold Pos.step at hs
  cases hg : m.get p.st p.hd with
  | none => rw [hg] at hs; simp at hs
  | some a =>
    rw [hg] at hs; dsimp only at hs
    have hact := hM p.st p.hd a hg
    cases hr : a.r <;> rw [hr] at hs hact
    · simp only [Bool.false_eq_true, ↓reduceIte] at hs hact
      cases hl : p.ls with
      | nil =>
        rw [hl] at hs; simp only [Option.some.injEq] at hs; subst hs
        simp [Pos.toCfg, Machine.step, hact, Tape.write, Tape.move, hl, mk_consT]
      | cons b bs =>
        rw [hl] at hs; simp only [Option.some.injEq] at hs; subst hs
        simp [Pos.toCfg, Machine.step, hact, Tape.write, Tape.move, hl, mk_consT]
    · simp only [↓reduceIte] at hs hact
      cases hrl : p.rs with
      | nil =>
        rw [hrl] at hs; simp only [Option.some.injEq] at hs; subst hs
        simp [Pos.toCfg, Machine.step, hact, Tape.write, Tape.move, hrl, mk_consT]
      | cons b bs =>
        rw [hrl] at hs; simp only [Option.some.injEq] at hs; subst hs
        simp [Pos.toCfg, Machine.step, hact, Tape.write, Tape.move, hrl, mk_consT]

private lemma multiStep_add (M : Machine Bool St) (c : Cfg Bool St) (a b : ℕ) :
    M.multiStep c (a + b) = (M.multiStep c a).bind (fun c' => M.multiStep c' b) := by
  induction b with
  | zero => cases M.multiStep c a <;> rfl
  | succ b ih =>
    rw [← Nat.add_assoc, Machine.multiStep_succ, ih]
    cases M.multiStep c a <;> simp [Machine.multiStep_succ]

private lemma not_isHalting_of_inv (M : Machine Bool St) (Inv : Cfg Bool St → Prop)
    (h0 : Inv (Machine.init []))
    (hs : ∀ c, Inv c → ∃ c', M.step c = some c' ∧ Inv c') : ¬ M.IsHalting := by
  rw [Machine.not_isHalting_iff_forall_isSome_multiStep]
  have hrec : ∀ n, ∃ c, M.multiStep (Machine.init []) n = some c ∧ Inv c := by
    intro n
    induction n with
    | zero => exact ⟨Machine.init [], rfl, h0⟩
    | succ n ih =>
      obtain ⟨c, hc, hi⟩ := ih
      obtain ⟨c', hc', hi'⟩ := hs c hi
      exact ⟨c', by rw [Machine.multiStep_succ, hc]; simpa using hc', hi'⟩
  intro n
  obtain ⟨c, hc, _⟩ := hrec (n + 1)
  rw [hc]; rfl

private lemma init_eq_pos : (Machine.init [] : Cfg Bool St) = Pos.toCfg ⟨.s0, [], false, []⟩ := by
  rfl

-- Soundness 1: mask1
private def M1.Le (x y : M1) : Prop :=
  (∀ st hd, x.get st hd = true → y.get st hd = true) ∧
  (x.l1 = true → y.l1 = true) ∧ (x.r1 = true → y.r1 = true)

private lemma m1_add_le (x : M1) (st : St) (hd : Bool) : M1.Le x (x.add st hd) := by
  cases st <;> cases hd <;> refine ⟨fun s b h => ?_, id, id⟩ <;>
    (cases s <;> cases b <;> simp only [M1.get, M1.add] at h ⊢ <;> first | rfl | exact h)

private lemma m1_add_self (x : M1) (st : St) (hd : Bool) : (x.add st hd).get st hd = true := by
  cases st <;> cases hd <;> rfl

private lemma m1_le_trans {x y z : M1} (h1 : M1.Le x y) (h2 : M1.Le y z) : M1.Le x z :=
  ⟨fun s b h => h2.1 s b (h1.1 s b h), fun h => h2.2.1 (h1.2.1 h), fun h => h2.2.2 (h1.2.2 h)⟩

private lemma m1_stepOne_le {m : Table} {st : St} {hd : Bool} {x y : M1}
    (h : M1.stepOne m st hd x = some y) : M1.Le x y := by
  unfold M1.stepOne at h
  split_ifs at h with hg
  · cases hm : m.get st hd with
    | none => rw [hm] at h; simp at h
    | some a =>
      rw [hm] at h; dsimp only at h; simp only [Option.some.injEq] at h; subst h
      let x1 := if a.r then { x with l1 := x.l1 || a.w } else { x with r1 := x.r1 || a.w }
      let x2 := x1.add a.ns false
      have h1 : M1.Le x x1 := by
        dsimp only [x1]; cases a.r <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
          refine ⟨fun s b hb => ?_, ?_, ?_⟩
        · cases s <;> cases b <;> exact hb
        · exact id
        · intro h; simp [h]
        · cases s <;> cases b <;> exact hb
        · intro h; simp [h]
        · exact id
      have h2 : M1.Le x1 x2 := m1_add_le x1 a.ns false
      have h3 : M1.Le x2 (if (if a.r then x.r1 else x.l1) then x2.add a.ns true else x2) := by
        cases (if a.r then x.r1 else x.l1)
        · exact ⟨fun _ _ h => h, id, id⟩
        · exact m1_add_le x2 a.ns true
      exact m1_le_trans h1 (m1_le_trans h2 h3)
  · simp only [Option.some.injEq] at h; subst h; exact ⟨fun _ _ h => h, id, id⟩

private lemma m1_stepOne_closed {m : Table} {st : St} {hd : Bool} {x y : M1}
    (h : M1.stepOne m st hd x = some y) (hle : M1.Le y x) (hg : x.get st hd = true) :
    ∃ a, m.get st hd = some a ∧
      (a.r = true → (a.w = true → x.l1 = true) ∧ x.get a.ns false = true ∧ (x.r1 = true → x.get a.ns true = true)) ∧
      (a.r = false → (a.w = true → x.r1 = true) ∧ x.get a.ns false = true ∧ (x.l1 = true → x.get a.ns true = true)) := by
  unfold M1.stepOne at h
  simp only [hg, ↓reduceIte] at h
  cases hm : m.get st hd with
  | none => rw [hm] at h; simp at h
  | some a =>
    rw [hm] at h; dsimp only at h; simp only [Option.some.injEq] at h; subst h
    refine ⟨a, rfl, fun hr => ?_, fun hr => ?_⟩
    · simp only [hr, ↓reduceIte] at hle
      let x1 : M1 := { x with l1 := x.l1 || a.w }
      let x2 := x1.add a.ns false
      have h23 : M1.Le x2 (if x.r1 then x2.add a.ns true else x2) := by
        split_ifs
        · exact m1_add_le x2 a.ns true
        · exact ⟨fun _ _ h => h, id, id⟩
      have hx2x : M1.Le x2 x := m1_le_trans h23 hle
      have hx1x : M1.Le x1 x := m1_le_trans (m1_add_le x1 a.ns false) hx2x
      refine ⟨fun hw => hx1x.2.1 (by simp [x1, hw]), hx2x.1 a.ns false (m1_add_self x1 a.ns false),
        fun hr1 => hle.1 a.ns true (by simp [hr1, m1_add_self])⟩
    · simp only [hr, Bool.false_eq_true, ↓reduceIte] at hle
      let x1 : M1 := { x with r1 := x.r1 || a.w }
      let x2 := x1.add a.ns false
      have h23 : M1.Le x2 (if x.l1 then x2.add a.ns true else x2) := by
        split_ifs
        · exact m1_add_le x2 a.ns true
        · exact ⟨fun _ _ h => h, id, id⟩
      have hx2x : M1.Le x2 x := m1_le_trans h23 hle
      have hx1x : M1.Le x1 x := m1_le_trans (m1_add_le x1 a.ns false) hx2x
      refine ⟨fun hw => hx1x.2.2 (by simp [x1, hw]), hx2x.1 a.ns false (m1_add_self x1 a.ns false),
        fun hl1 => hle.1 a.ns true (by simp [hl1, m1_add_self])⟩

private lemma m1_step_le {m : Table} {x y : M1} (h : M1.step m x = some y) : M1.Le x y := by
  unfold M1.step at h
  cases h1 : M1.stepOne m .s0 false x with | none => simp [h1] at h | some x1 =>
  rw [h1] at h; dsimp only at h
  cases h2 : M1.stepOne m .s0 true x1 with | none => simp [h2] at h | some x2 =>
  rw [h2] at h; dsimp only at h
  cases h3 : M1.stepOne m .s1 false x2 with | none => simp [h3] at h | some x3 =>
  rw [h3] at h; dsimp only at h
  cases h4 : M1.stepOne m .s1 true x3 with | none => simp [h4] at h | some x4 =>
  rw [h4] at h; dsimp only at h
  cases h5 : M1.stepOne m .s2 false x4 with | none => simp [h5] at h | some x5 =>
  rw [h5] at h; dsimp only at h
  exact m1_le_trans (m1_stepOne_le h1) (m1_le_trans (m1_stepOne_le h2)
    (m1_le_trans (m1_stepOne_le h3) (m1_le_trans (m1_stepOne_le h4)
    (m1_le_trans (m1_stepOne_le h5) (m1_stepOne_le h)))))

private lemma m1_eq_of_le {u v : M1} (hu : M1.Le u v) (hv : M1.Le v u) : u = v := by
  rcases u with ⟨a1,a2,a3,a4,a5,a6,a7,a8⟩; rcases v with ⟨b1,b2,b3,b4,b5,b6,b7,b8⟩
  have e1 : a1 = b1 := Bool.eq_iff_iff.mpr ⟨hu.1 .s0 false, hv.1 .s0 false⟩
  have e2 : a2 = b2 := Bool.eq_iff_iff.mpr ⟨hu.1 .s0 true,  hv.1 .s0 true⟩
  have e3 : a3 = b3 := Bool.eq_iff_iff.mpr ⟨hu.1 .s1 false, hv.1 .s1 false⟩
  have e4 : a4 = b4 := Bool.eq_iff_iff.mpr ⟨hu.1 .s1 true,  hv.1 .s1 true⟩
  have e5 : a5 = b5 := Bool.eq_iff_iff.mpr ⟨hu.1 .s2 false, hv.1 .s2 false⟩
  have e6 : a6 = b6 := Bool.eq_iff_iff.mpr ⟨hu.1 .s2 true,  hv.1 .s2 true⟩
  have e7 : a7 = b7 := Bool.eq_iff_iff.mpr ⟨hu.2.1, hv.2.1⟩
  have e8 : a8 = b8 := Bool.eq_iff_iff.mpr ⟨hu.2.2, hv.2.2⟩
  subst e1; subst e2; subst e3; subst e4; subst e5; subst e6; subst e7; subst e8; rfl

private lemma m1_fix_closed {m : Table} {x : M1} (hf : M1.step m x = some x)
    (st : St) (hd : Bool) (hg : x.get st hd = true) :
    ∃ a, m.get st hd = some a ∧
      (a.r = true → (a.w = true → x.l1 = true) ∧ x.get a.ns false = true ∧ (x.r1 = true → x.get a.ns true = true)) ∧
      (a.r = false → (a.w = true → x.r1 = true) ∧ x.get a.ns false = true ∧ (x.l1 = true → x.get a.ns true = true)) := by
  unfold M1.step at hf
  cases h1 : M1.stepOne m .s0 false x with | none => simp [h1] at hf | some x1 =>
  rw [h1] at hf; dsimp only at hf
  cases h2 : M1.stepOne m .s0 true x1 with | none => simp [h2] at hf | some x2 =>
  rw [h2] at hf; dsimp only at hf
  cases h3 : M1.stepOne m .s1 false x2 with | none => simp [h3] at hf | some x3 =>
  rw [h3] at hf; dsimp only at hf
  cases h4 : M1.stepOne m .s1 true x3 with | none => simp [h4] at hf | some x4 =>
  rw [h4] at hf; dsimp only at hf
  cases h5 : M1.stepOne m .s2 false x4 with | none => simp [h5] at hf | some x5 =>
  rw [h5] at hf; dsimp only at hf
  have l1 := m1_stepOne_le h1; have l2 := m1_stepOne_le h2; have l3 := m1_stepOne_le h3
  have l4 := m1_stepOne_le h4; have l5 := m1_stepOne_le h5; have l6 := m1_stepOne_le hf
  have e1 : x1 = x := m1_eq_of_le (m1_le_trans l2 (m1_le_trans l3 (m1_le_trans l4 (m1_le_trans l5 l6)))) l1
  subst x1
  have e2 : x2 = x := m1_eq_of_le (m1_le_trans l3 (m1_le_trans l4 (m1_le_trans l5 l6))) l2
  subst x2
  have e3 : x3 = x := m1_eq_of_le (m1_le_trans l4 (m1_le_trans l5 l6)) l3
  subst x3
  have e4 : x4 = x := m1_eq_of_le (m1_le_trans l5 l6) l4
  subst x4
  have e5 : x5 = x := m1_eq_of_le l6 l5
  subst x5
  cases st <;> cases hd
  · exact m1_stepOne_closed h1 ⟨fun _ _ h => h, id, id⟩ hg
  · exact m1_stepOne_closed h2 ⟨fun _ _ h => h, id, id⟩ hg
  · exact m1_stepOne_closed h3 ⟨fun _ _ h => h, id, id⟩ hg
  · exact m1_stepOne_closed h4 ⟨fun _ _ h => h, id, id⟩ hg
  · exact m1_stepOne_closed h5 ⟨fun _ _ h => h, id, id⟩ hg
  · exact m1_stepOne_closed hf ⟨fun _ _ h => h, id, id⟩ hg

private lemma mask1Loop_fix {m : Table} : ∀ n x, x.r00 = true → mask1Loop m n x = true →
    ∃ y, y.r00 = true ∧ M1.step m y = some y
  | 0, _, _, h => by simp [mask1Loop] at h
  | n + 1, x, hr, h => by
    unfold mask1Loop at h
    cases hs : M1.step m x with
    | none => rw [hs] at h; simp at h
    | some x' =>
      rw [hs] at h; dsimp only at h
      split_ifs at h with heq
      · rw [eq_of_beq heq] at hs; exact ⟨x, hr, hs⟩
      · exact mask1Loop_fix n x' ((m1_step_le hs).1 .s0 false hr) h

private lemma mask1_sound {m : Table} {M : Machine Bool St} (hM : Matches m M)
    (h : mask1 m = true) : ¬ M.IsHalting := by
  obtain ⟨x, hx0, hfix⟩ := mask1Loop_fix 9 _ rfl h
  apply not_isHalting_of_inv M (fun c => ∃ st, c.q = some st ∧ x.get st c.tape.head = true ∧
    (x.l1 = false → c.tape.left = ListBlank.mk []) ∧ (x.r1 = false → c.tape.right = ListBlank.mk []))
  · exact ⟨.s0, rfl, hx0, fun _ => rfl, fun _ => rfl⟩
  · rintro ⟨q, ⟨hd, L, R⟩⟩ ⟨st, rfl, hget, hL, hR⟩
    dsimp only at hget hL hR
    obtain ⟨a, ha, hRight, hLeft⟩ := m1_fix_closed hfix st hd hget
    have hm := hM st hd a ha
    cases hr : a.r
    · obtain ⟨hw, h0, h1⟩ := hLeft hr
      refine ⟨⟨some a.ns, ⟨L.head, L.tail, R.cons a.w⟩⟩, ?_, a.ns, rfl, ?_, ?_, ?_⟩
      · simp [Machine.step, hm, hr, Tape.write, Tape.move]
      · dsimp only; cases hhd : L.head
        · exact h0
        · cases hl1 : x.l1
          · have := hL hl1; rw [this] at hhd; simp at hhd
          · exact h1 hl1
      · dsimp only; intro hl1; rw [hL hl1]; rfl
      · dsimp only; intro hr1
        have hwf : a.w = false := by
          cases haw : a.w with
          | false => rfl
          | true => exact absurd (hw haw) (by simp [hr1])
        rw [hR hr1, hwf]; exact cons_false_nil
    · obtain ⟨hw, h0, h1⟩ := hRight hr
      refine ⟨⟨some a.ns, ⟨R.head, L.cons a.w, R.tail⟩⟩, ?_, a.ns, rfl, ?_, ?_, ?_⟩
      · simp [Machine.step, hm, hr, Tape.write, Tape.move]
      · dsimp only; cases hhd : R.head
        · exact h0
        · cases hr1 : x.r1
          · have := hR hr1; rw [this] at hhd; simp at hhd
          · exact h1 hr1
      · dsimp only; intro hl1
        have hwf : a.w = false := by
          cases haw : a.w with
          | false => rfl
          | true => exact absurd (hw haw) (by simp [hl1])
        rw [hL hl1, hwf]; exact cons_false_nil
      · dsimp only; intro hr1; rw [hR hr1]; rfl

-- Soundness 2: cell2
private def M2.Le (x y : M2) : Prop :=
  (∀ c ∈ x.reach, c ∈ y.reach) ∧
  (x.l01 = true → y.l01 = true) ∧ (x.l10 = true → y.l10 = true) ∧ (x.l11 = true → y.l11 = true) ∧
  (x.r01 = true → y.r01 = true) ∧ (x.r10 = true → y.r10 = true) ∧ (x.r11 = true → y.r11 = true)

private lemma m2_le_refl (x : M2) : M2.Le x x :=
  ⟨fun _ h => h, id, id, id, id, id, id⟩

private lemma m2_le_trans {x y z : M2} (h1 : M2.Le x y) (h2 : M2.Le y z) : M2.Le x z :=
  ⟨fun c h => h2.1 c (h1.1 c h), fun h => h2.2.1 (h1.2.1 h), fun h => h2.2.2.1 (h1.2.2.1 h),
   fun h => h2.2.2.2.1 (h1.2.2.2.1 h), fun h => h2.2.2.2.2.1 (h1.2.2.2.2.1 h),
   fun h => h2.2.2.2.2.2.1 (h1.2.2.2.2.2.1 h), fun h => h2.2.2.2.2.2.2 (h1.2.2.2.2.2.2 h)⟩

private lemma m2_addC_le (c : M2Cfg) (x : M2) : M2.Le x (x.addC c) := by
  unfold M2.addC; split_ifs <;> refine ⟨fun d hd => ?_, id, id, id, id, id, id⟩
  · exact hd
  · exact List.mem_cons_of_mem c hd

private lemma m2_addC_mem (c : M2Cfg) (x : M2) : c ∈ (x.addC c).reach := by
  unfold M2.addC; split_ifs with h
  · exact memB_iff.mp h
  · exact List.mem_cons_self

private lemma m2_addL_le (x : M2) (a b : Bool) : M2.Le x (x.addL a b) := by
  cases a <;> cases b <;> refine ⟨fun _ h => h, ?_, ?_, ?_, id, id, id⟩ <;> simp [M2.addL]

private lemma m2_addR_le (x : M2) (a b : Bool) : M2.Le x (x.addR a b) := by
  cases a <;> cases b <;> refine ⟨fun _ h => h, id, id, id, ?_, ?_, ?_⟩ <;> simp [M2.addR]

private lemma m2_addAll_le (ns : St) (side f01 f10 f11 : Bool) (x : M2) :
    M2.Le x (x.addAll ns side f01 f10 f11) := by
  unfold M2.addAll
  let x0 := x.addC ⟨ns, side, false, false⟩
  let x1 := if f01 then x0.addC ⟨ns, side, false, true⟩ else x0
  let x2 := if f10 then x1.addC ⟨ns, side, true, false⟩ else x1
  let x3 := if f11 then x2.addC ⟨ns, side, true, true⟩ else x2
  have h0 : M2.Le x x0 := m2_addC_le _ _
  have h1 : M2.Le x0 x1 := by dsimp only [x1]; split_ifs <;> [exact m2_addC_le _ _; exact m2_le_refl _]
  have h2 : M2.Le x1 x2 := by dsimp only [x2]; split_ifs <;> [exact m2_addC_le _ _; exact m2_le_refl _]
  have h3 : M2.Le x2 x3 := by dsimp only [x3]; split_ifs <;> [exact m2_addC_le _ _; exact m2_le_refl _]
  exact m2_le_trans h0 (m2_le_trans h1 (m2_le_trans h2 h3))

private lemma m2_addAll_mem (ns : St) (side f01 f10 f11 : Bool) (x : M2) (b0 b1 : Bool)
    (hb : (b0 = false ∧ b1 = false) ∨ (b0 = false ∧ b1 = true ∧ f01 = true) ∨
          (b0 = true ∧ b1 = false ∧ f10 = true) ∨ (b0 = true ∧ b1 = true ∧ f11 = true)) :
    ⟨ns, side, b0, b1⟩ ∈ (x.addAll ns side f01 f10 f11).reach := by
  unfold M2.addAll
  let x0 := x.addC ⟨ns, side, false, false⟩
  let x1 := if f01 then x0.addC ⟨ns, side, false, true⟩ else x0
  let x2 := if f10 then x1.addC ⟨ns, side, true, false⟩ else x1
  let x3 := if f11 then x2.addC ⟨ns, side, true, true⟩ else x2
  have h1 : M2.Le x0 x1 := by dsimp only [x1]; split_ifs <;> [exact m2_addC_le _ _; exact m2_le_refl _]
  have h2 : M2.Le x1 x2 := by dsimp only [x2]; split_ifs <;> [exact m2_addC_le _ _; exact m2_le_refl _]
  have h3 : M2.Le x2 x3 := by dsimp only [x3]; split_ifs <;> [exact m2_addC_le _ _; exact m2_le_refl _]
  rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩
  · exact h3.1 _ (h2.1 _ (h1.1 _ (m2_addC_mem _ x)))
  · have hm : ⟨ns, side, false, true⟩ ∈ x1.reach := by dsimp only [x1]; simp only [h, ↓reduceIte]; exact m2_addC_mem _ x0
    exact h3.1 _ (h2.1 _ hm)
  · have hm : ⟨ns, side, true, false⟩ ∈ x2.reach := by dsimp only [x2]; simp only [h, ↓reduceIte]; exact m2_addC_mem _ x1
    exact h3.1 _ hm
  · dsimp only [x3]; simp only [h, ↓reduceIte]; exact m2_addC_mem _ x2

private lemma m2_stepOne_le {m : Table} {c : M2Cfg} {x y : M2}
    (h : M2.stepOne m c x = some y) : M2.Le x y := by
  unfold M2.stepOne at h; dsimp only at h
  cases hm : m.get c.st (if c.side then c.b1 else c.b0) with
  | none => rw [hm] at h; simp at h
  | some a =>
    rw [hm] at h; dsimp only at h
    cases hs : c.side <;> cases hr : a.r <;> rw [hs, hr] at h <;>
      dsimp only at h <;> simp only [Option.some.injEq] at h <;> subst h
    · exact m2_le_trans (m2_addR_le _ _ _) (m2_addAll_le _ _ _ _ _ _)
    · exact m2_addC_le _ _
    · exact m2_addC_le _ _
    · exact m2_le_trans (m2_addL_le _ _ _) (m2_addAll_le _ _ _ _ _ _)

private lemma m2_stepList_le {m : Table} : ∀ cs {x y : M2}, M2.stepList m cs x = some y → M2.Le x y
  | [], _, _, h => by simp [M2.stepList] at h; subst h; exact m2_le_refl _
  | c :: cs, x, y, h => by
    unfold M2.stepList at h
    cases h1 : M2.stepOne m c x with
    | none => rw [h1] at h; simp at h
    | some x' => rw [h1] at h; dsimp only at h; exact m2_le_trans (m2_stepOne_le h1) (m2_stepList_le cs h)

private lemma m2_stepList_mem {m : Table} : ∀ cs {x y : M2}, M2.stepList m cs x = some y →
    ∀ c ∈ cs, ∃ u v, M2.Le x u ∧ M2.stepOne m c u = some v ∧ M2.Le v y
  | [], _, _, _, _, hc => by simp at hc
  | c :: cs, x, y, h, d, hd => by
    unfold M2.stepList at h
    cases h1 : M2.stepOne m c x with
    | none => rw [h1] at h; simp at h
    | some x' =>
      rw [h1] at h; dsimp only at h
      rcases List.mem_cons.mp hd with rfl | hmem
      · exact ⟨x, x', m2_le_refl x, h1, m2_stepList_le cs h⟩
      · obtain ⟨u, v, hlu, huv, hvy⟩ := m2_stepList_mem cs h d hmem
        exact ⟨u, v, m2_le_trans (m2_stepOne_le h1) hlu, huv, hvy⟩

private lemma cell2Loop_fix {m : Table} {c0 : M2Cfg} :
    ∀ n x, c0 ∈ x.reach → cell2Loop m n x = true →
      ∃ y, c0 ∈ y.reach ∧ M2.stepList m y.reach y = some y
  | 0, _, _, h => by simp [cell2Loop] at h
  | n + 1, x, hc0, h => by
    unfold cell2Loop at h
    cases hs : M2.stepList m x.reach x with
    | none => rw [hs] at h; simp at h
    | some x' =>
      rw [hs] at h; dsimp only at h
      split_ifs at h with heq
      · rw [eq_of_beq heq] at hs; exact ⟨x, hc0, hs⟩
      · exact cell2Loop_fix n x' ((m2_stepList_le x.reach hs).1 c0 hc0) h

private def PairOk (f01 f10 f11 : Bool) (b0 b1 : Bool) : Prop :=
  (b0 = false ∧ b1 = false) ∨ (b0 = false ∧ b1 = true ∧ f01 = true) ∨
  (b0 = true ∧ b1 = false ∧ f10 = true) ∨ (b0 = true ∧ b1 = true ∧ f11 = true)

private inductive GoodR (f01 f10 f11 : Bool) : ListBlank Bool → Prop
  | nil : GoodR f01 f10 f11 (ListBlank.mk [])
  | cons (b0 b1 : Bool) (l : ListBlank Bool) :
      PairOk f01 f10 f11 b0 b1 → GoodR f01 f10 f11 l → GoodR f01 f10 f11 ((l.cons b1).cons b0)

private inductive GoodL (f01 f10 f11 : Bool) : ListBlank Bool → Prop
  | nil : GoodL f01 f10 f11 (ListBlank.mk [])
  | cons (b0 b1 : Bool) (l : ListBlank Bool) :
      PairOk f01 f10 f11 b0 b1 → GoodL f01 f10 f11 l → GoodL f01 f10 f11 ((l.cons b0).cons b1)

private lemma cell2_sound {m : Table} {M : Machine Bool St} (hM : Matches m M)
    {side : Bool} (h : cell2 m side = true) : ¬ M.IsHalting := by
  obtain ⟨y, hy0, hfix⟩ := cell2Loop_fix 31 _ (List.mem_cons_self) h
  have mkBlank : (ListBlank.mk [] : ListBlank Bool).cons false = ListBlank.mk [] :=
    Quotient.sound' (Or.inr ⟨1, rfl⟩)
  let Inv (cfg : Cfg Bool St) : Prop :=
    ∃ c ∈ y.reach, cfg.q = some c.st ∧
      (c.side = false → cfg.tape.head = c.b0 ∧ GoodL y.l01 y.l10 y.l11 cfg.tape.left ∧
        ∃ R, cfg.tape.right = R.cons c.b1 ∧ GoodR y.r01 y.r10 y.r11 R) ∧
      (c.side = true → cfg.tape.head = c.b1 ∧ GoodR y.r01 y.r10 y.r11 cfg.tape.right ∧
        ∃ L, cfg.tape.left = L.cons c.b0 ∧ GoodL y.l01 y.l10 y.l11 L)
  apply not_isHalting_of_inv M Inv
  · refine ⟨⟨.s0, side, false, false⟩, hy0, rfl, fun _ => ?_, fun _ => ?_⟩
    · exact ⟨rfl, .nil, ListBlank.mk [], mkBlank.symm, .nil⟩
    · exact ⟨rfl, .nil, ListBlank.mk [], mkBlank.symm, .nil⟩
  · rintro ⟨q, ⟨hd, L, R⟩⟩ ⟨c, hc, rfl, hF, hT⟩
    obtain ⟨u, v, hyu, huv, hvy⟩ := m2_stepList_mem y.reach hfix c hc
    unfold M2.stepOne at huv; dsimp only at huv
    cases hm : m.get c.st (if c.side then c.b1 else c.b0) with
    | none => rw [hm] at huv; simp at huv
    | some a =>
      rw [hm] at huv; dsimp only at huv
      have hact := hM c.st (if c.side then c.b1 else c.b0) a hm
      cases hsd : c.side <;> cases hr : a.r
      · -- side = false, move left (cross into L)
        obtain ⟨rfl, hGL, R', rfl, hGR⟩ := hF hsd
        rw [hsd] at hact; simp only [Bool.false_eq_true, ↓reduceIte] at hact
        rw [hsd, hr] at huv; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at huv
        subst huv
        have hpR : PairOk y.r01 y.r10 y.r11 a.w c.b1 := by
          have hadd := (m2_addAll_le a.ns true u.l01 u.l10 u.l11 (u.addR a.w c.b1))
          cases haw : a.w <;> cases hcb : c.b1
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, rfl, hvy.2.2.2.2.1 (hadd.2.2.2.2.1 (by simp [M2.addR, haw, hcb]))⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hvy.2.2.2.2.2.1 (hadd.2.2.2.2.2.1 (by simp [M2.addR, haw, hcb]))⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hvy.2.2.2.2.2.2 (hadd.2.2.2.2.2.2 (by simp [M2.addR, haw, hcb]))⟩))
        have hGR' : GoodR y.r01 y.r10 y.r11 ((R'.cons c.b1).cons a.w) := .cons a.w c.b1 R' hpR hGR
        cases hGL with
        | nil =>
          have hmem : ⟨a.ns, true, false, false⟩ ∈ y.reach :=
            hvy.1 _ (m2_addAll_mem a.ns true u.l01 u.l10 u.l11 _ false false (Or.inl ⟨rfl, rfl⟩))
          refine ⟨⟨some a.ns, ⟨false, ListBlank.mk [], (R'.cons c.b1).cons a.w⟩⟩, ?_,
            ⟨a.ns, true, false, false⟩, hmem, rfl, fun h => by simp at h, fun _ =>
            ⟨rfl, hGR', ListBlank.mk [], mkBlank.symm, .nil⟩⟩
          simp only [Machine.step, hact, hr, Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq,
            Cfg.mk.injEq, Tape.write, Tape.move, Tape.mk.injEq, true_and, and_true]
          exact ⟨rfl, rfl⟩
        | cons b0 b1 L' hpL hGL' =>
          have hpLu : PairOk u.l01 u.l10 u.l11 b0 b1 := by
            rcases hpL with ⟨rfl, rfl⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr (Or.inl ⟨rfl, rfl, hyu.2.1 h⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hyu.2.2.1 h⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hyu.2.2.2.1 h⟩))
          have hmem : ⟨a.ns, true, b0, b1⟩ ∈ y.reach :=
            hvy.1 _ (m2_addAll_mem a.ns true u.l01 u.l10 u.l11 _ b0 b1 hpLu)
          refine ⟨⟨some a.ns, ⟨b1, L'.cons b0, (R'.cons c.b1).cons a.w⟩⟩, ?_,
            ⟨a.ns, true, b0, b1⟩, hmem, rfl, fun h => by simp at h, fun _ =>
            ⟨rfl, hGR', L', rfl, hGL'⟩⟩
          simp only [Machine.step, hact, hr, Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq,
            Cfg.mk.injEq, Tape.write, Tape.move, Tape.mk.injEq, true_and, and_true]
          exact ⟨ListBlank.head_cons b1 (L'.cons b0), ListBlank.tail_cons b1 (L'.cons b0)⟩
      · -- side = false, move right (stay in cell)
        obtain ⟨rfl, hGL, R', rfl, hGR⟩ := hF hsd
        rw [hsd] at hact; simp only [Bool.false_eq_true, ↓reduceIte] at hact
        rw [hsd, hr] at huv; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at huv
        subst huv
        have hmem : ⟨a.ns, true, a.w, c.b1⟩ ∈ y.reach := hvy.1 _ (m2_addC_mem _ u)
        refine ⟨⟨some a.ns, ⟨c.b1, L.cons a.w, R'⟩⟩, ?_,
          ⟨a.ns, true, a.w, c.b1⟩, hmem, rfl, fun h => by simp at h, fun _ =>
          ⟨rfl, hGR, L, rfl, hGL⟩⟩
        simp [Machine.step, hact, hr, Tape.write, Tape.move]
      · -- side = true, move left (stay in cell)
        obtain ⟨rfl, hGR, L', rfl, hGL⟩ := hT hsd
        rw [hsd] at hact; simp only [↓reduceIte] at hact
        rw [hsd, hr] at huv; simp only [↓reduceIte, Option.some.injEq] at huv
        subst huv
        have hmem : ⟨a.ns, false, c.b0, a.w⟩ ∈ y.reach := hvy.1 _ (m2_addC_mem _ u)
        refine ⟨⟨some a.ns, ⟨c.b0, L', R.cons a.w⟩⟩, ?_,
          ⟨a.ns, false, c.b0, a.w⟩, hmem, rfl, fun _ =>
          ⟨rfl, hGL, R, rfl, hGR⟩, fun h => by simp at h⟩
        simp [Machine.step, hact, hr, Tape.write, Tape.move]
      · -- side = true, move right (cross into R)
        obtain ⟨rfl, hGR, L', rfl, hGL⟩ := hT hsd
        rw [hsd] at hact; simp only [↓reduceIte] at hact
        rw [hsd, hr] at huv; simp only [↓reduceIte, Option.some.injEq] at huv
        subst huv
        have hpL : PairOk y.l01 y.l10 y.l11 c.b0 a.w := by
          have hadd := (m2_addAll_le a.ns false u.r01 u.r10 u.r11 (u.addL c.b0 a.w))
          cases hcb : c.b0 <;> cases haw : a.w
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, rfl, hvy.2.1 (hadd.2.1 (by simp [M2.addL, hcb, haw]))⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hvy.2.2.1 (hadd.2.2.1 (by simp [M2.addL, hcb, haw]))⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hvy.2.2.2.1 (hadd.2.2.2.1 (by simp [M2.addL, hcb, haw]))⟩))
        have hGL' : GoodL y.l01 y.l10 y.l11 ((L'.cons c.b0).cons a.w) := .cons c.b0 a.w L' hpL hGL
        cases hGR with
        | nil =>
          have hmem : ⟨a.ns, false, false, false⟩ ∈ y.reach :=
            hvy.1 _ (m2_addAll_mem a.ns false u.r01 u.r10 u.r11 _ false false (Or.inl ⟨rfl, rfl⟩))
          refine ⟨⟨some a.ns, ⟨false, (L'.cons c.b0).cons a.w, ListBlank.mk []⟩⟩, ?_,
            ⟨a.ns, false, false, false⟩, hmem, rfl, fun _ =>
            ⟨rfl, hGL', ListBlank.mk [], mkBlank.symm, .nil⟩, fun h => by simp at h⟩
          simp only [Machine.step, hact, hr, ↓reduceIte, Option.map_some, Option.some.injEq,
            Cfg.mk.injEq, Tape.write, Tape.move, Tape.mk.injEq, true_and]
          exact ⟨rfl, rfl⟩
        | cons b0 b1 R' hpR hGR' =>
          have hpRu : PairOk u.r01 u.r10 u.r11 b0 b1 := by
            rcases hpR with ⟨rfl, rfl⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr (Or.inl ⟨rfl, rfl, hyu.2.2.2.2.1 h⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hyu.2.2.2.2.2.1 h⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hyu.2.2.2.2.2.2 h⟩))
          have hmem : ⟨a.ns, false, b0, b1⟩ ∈ y.reach :=
            hvy.1 _ (m2_addAll_mem a.ns false u.r01 u.r10 u.r11 _ b0 b1 hpRu)
          refine ⟨⟨some a.ns, ⟨b0, (L'.cons c.b0).cons a.w, R'.cons b1⟩⟩, ?_,
            ⟨a.ns, false, b0, b1⟩, hmem, rfl, fun _ =>
            ⟨rfl, hGL', R', rfl, hGR'⟩, fun h => by simp at h⟩
          simp only [Machine.step, hact, hr, ↓reduceIte, Option.map_some, Option.some.injEq,
            Cfg.mk.injEq, Tape.write, Tape.move, Tape.mk.injEq, true_and]
          exact ⟨ListBlank.head_cons b0 (R'.cons b1), ListBlank.tail_cons b0 (R'.cons b1)⟩

-- Soundness 3: backward5
private def MatchOpt : Option Bool → Bool → Prop
  | none, _ => True
  | some b, b' => b = b'

private def MatchPat : List (Option Bool) → ListBlank Bool → Prop
  | [], _ => True
  | o :: os, l => MatchOpt o l.head ∧ MatchPat os l.tail

private def MatchPCfg (p : PCfg) (c : Cfg Bool St) : Prop :=
  c.q = some p.st ∧ MatchOpt p.hd c.tape.head ∧ MatchPat p.ls c.tape.left ∧ MatchPat p.rs c.tape.right

private lemma matchPat_blank_of_noTrue : ∀ l, MatchPat l (ListBlank.mk []) → noTrue l = true
  | [], _ => rfl
  | none :: xs, ⟨_, h⟩ => matchPat_blank_of_noTrue xs h
  | some false :: xs, ⟨_, h⟩ => matchPat_blank_of_noTrue xs h
  | some true :: _, ⟨h, _⟩ => by simp [MatchOpt] at h

private lemma matchesInit_of_match {p : PCfg} (hm : MatchPCfg p (Machine.init [])) :
    p.matchesInit = true := by
  rcases hm with ⟨hq, hhd, hls, hrs⟩
  simp only [Machine.init, Option.some.injEq] at hq
  have hst : p.st = .s0 := hq.symm
  have h1 := matchPat_blank_of_noTrue p.ls hls
  have h2 := matchPat_blank_of_noTrue p.rs hrs
  unfold PCfg.matchesInit
  rw [hst]
  cases hph : p.hd with
  | none => simp [h1, h2]
  | some b => cases b with
    | false => simp [h1, h2]
    | true => rw [hph] at hhd; simp [MatchOpt, Machine.init, Tape.mk₁, Tape.mk₂, Tape.mk'] at hhd

private lemma predsOne_sound {m : Table} {M : Machine Bool St} (hM : Matches m M)
    {ps : St} {psym : Bool} {a : Act} (hget : m.get ps psym = some a)
    {L R : ListBlank Bool} {c' : Cfg Bool St}
    (hstep : M.step ⟨some ps, ⟨psym, L, R⟩⟩ = some c')
    {p : PCfg} (hm : MatchPCfg p c') (acc : List PCfg) :
    ∃ q ∈ PCfg.predsOne m ps psym p acc, MatchPCfg q ⟨some ps, ⟨psym, L, R⟩⟩ := by
  have hact := hM ps psym a hget
  simp only [Machine.step, hact, Option.map_some, Option.some.injEq] at hstep
  subst hstep
  rcases hm with ⟨hq, hhd, hls, hrs⟩
  simp only [Option.some.injEq] at hq
  unfold PCfg.predsOne
  rw [hget]; dsimp only
  rw [show (a.ns == p.st) = true from st_beq_eq.mpr hq]
  simp only [↓reduceIte]
  cases hr : a.r
  · simp only [hr, Bool.false_eq_true, ↓reduceIte, Tape.write, Tape.move] at hhd hls hrs ⊢
    cases hpr : p.rs with
    | nil => exact ⟨_, List.mem_cons_self, rfl, rfl, ⟨hhd, hls⟩, trivial⟩
    | cons o tl =>
      rw [hpr] at hrs; rcases hrs with ⟨ho, htl⟩
      simp only [ListBlank.head_cons, ListBlank.tail_cons] at ho htl
      cases o with
      | none => exact ⟨_, List.mem_cons_self, rfl, rfl, ⟨hhd, hls⟩, htl⟩
      | some b =>
        have hba : b = a.w := ho
        simp only [hba, beq_self_eq_true, ↓reduceIte]
        exact ⟨_, List.mem_cons_self, rfl, rfl, ⟨hhd, hls⟩, htl⟩
  · simp only [hr, ↓reduceIte, Tape.write, Tape.move] at hhd hls hrs ⊢
    cases hpl : p.ls with
    | nil => exact ⟨_, List.mem_cons_self, rfl, rfl, trivial, ⟨hhd, hrs⟩⟩
    | cons o tl =>
      rw [hpl] at hls; rcases hls with ⟨ho, htl⟩
      simp only [ListBlank.head_cons, ListBlank.tail_cons] at ho htl
      cases o with
      | none => exact ⟨_, List.mem_cons_self, rfl, rfl, htl, ⟨hhd, hrs⟩⟩
      | some b =>
        have hba : b = a.w := ho
        simp only [hba, beq_self_eq_true, ↓reduceIte]
        exact ⟨_, List.mem_cons_self, rfl, rfl, htl, ⟨hhd, hrs⟩⟩

private lemma predsOne_subset (m : Table) (ps : St) (psym : Bool) (p : PCfg) (acc : List PCfg) :
    ∀ x ∈ acc, x ∈ PCfg.predsOne m ps psym p acc := by
  intro x hx; unfold PCfg.predsOne
  cases m.get ps psym with
  | none => exact hx
  | some a =>
    dsimp only; split_ifs with h1 h2
    · cases p.ls with
      | nil => exact List.mem_cons_of_mem _ hx
      | cons o tl => cases o with
        | none => exact List.mem_cons_of_mem _ hx
        | some b => dsimp only; split_ifs <;> [exact List.mem_cons_of_mem _ hx; exact hx]
    · cases p.rs with
      | nil => exact List.mem_cons_of_mem _ hx
      | cons o tl => cases o with
        | none => exact List.mem_cons_of_mem _ hx
        | some b => dsimp only; split_ifs <;> [exact List.mem_cons_of_mem _ hx; exact hx]
    · exact hx

private lemma predsAll_subset (m : Table) : ∀ fs acc x, x ∈ acc → x ∈ PCfg.predsAll m fs acc
  | [], _, _, hx => hx
  | p :: ps, acc, x, hx =>
    predsAll_subset m ps _ x (predsOne_subset m .s2 true p _ x (predsOne_subset m .s2 false p _ x
      (predsOne_subset m .s1 true p _ x (predsOne_subset m .s1 false p _ x
      (predsOne_subset m .s0 true p _ x (predsOne_subset m .s0 false p acc x hx))))))

private lemma predsAll_sound {m : Table} {M : Machine Bool St} (hM : Matches m M)
    {ps : St} {psym : Bool} {a : Act} (hget : m.get ps psym = some a)
    {L R : ListBlank Bool} {c' : Cfg Bool St}
    (hstep : M.step ⟨some ps, ⟨psym, L, R⟩⟩ = some c') :
    ∀ fs acc, (∃ p ∈ fs, MatchPCfg p c') →
      ∃ q ∈ PCfg.predsAll m fs acc, MatchPCfg q ⟨some ps, ⟨psym, L, R⟩⟩
  | [], _, ⟨_, hp, _⟩ => by simp at hp
  | p :: ps', acc, ⟨p0, hp0, hm0⟩ => by
    rcases List.mem_cons.mp hp0 with rfl | hmem
    · cases ps <;> cases psym
      · obtain ⟨q, hq, hmq⟩ := predsOne_sound hM hget hstep hm0 acc
        exact ⟨q, predsAll_subset m ps' _ q (predsOne_subset _ _ _ _ _ q (predsOne_subset _ _ _ _ _ q
          (predsOne_subset _ _ _ _ _ q (predsOne_subset _ _ _ _ _ q (predsOne_subset _ _ _ _ _ q hq))))), hmq⟩
      · obtain ⟨q, hq, hmq⟩ := predsOne_sound hM hget hstep hm0 _
        exact ⟨q, predsAll_subset m ps' _ q (predsOne_subset _ _ _ _ _ q (predsOne_subset _ _ _ _ _ q
          (predsOne_subset _ _ _ _ _ q (predsOne_subset _ _ _ _ _ q hq)))), hmq⟩
      · obtain ⟨q, hq, hmq⟩ := predsOne_sound hM hget hstep hm0 _
        exact ⟨q, predsAll_subset m ps' _ q (predsOne_subset _ _ _ _ _ q (predsOne_subset _ _ _ _ _ q
          (predsOne_subset _ _ _ _ _ q hq))), hmq⟩
      · obtain ⟨q, hq, hmq⟩ := predsOne_sound hM hget hstep hm0 _
        exact ⟨q, predsAll_subset m ps' _ q (predsOne_subset _ _ _ _ _ q (predsOne_subset _ _ _ _ _ q hq)), hmq⟩
      · obtain ⟨q, hq, hmq⟩ := predsOne_sound hM hget hstep hm0 _
        exact ⟨q, predsAll_subset m ps' _ q (predsOne_subset _ _ _ _ _ q hq), hmq⟩
      · obtain ⟨q, hq, hmq⟩ := predsOne_sound hM hget hstep hm0 _
        exact ⟨q, predsAll_subset m ps' _ q hq, hmq⟩
    · exact predsAll_sound hM hget hstep ps' _ ⟨p0, hmem, hm0⟩

private lemma backLoop_sound {m : Table} {M : Machine Bool St} (hM : Matches m M) :
    ∀ d fs, backLoop m d fs = true →
      ∀ k c, M.multiStep (Machine.init []) k = some c →
        (∀ j < k, ∀ st T, M.multiStep (Machine.init []) j = some ⟨some st, T⟩ →
          (m.get st T.head).isSome = true) →
        ¬ ∃ p ∈ fs, MatchPCfg p c
  | _, [], _, _, _, _, _, ⟨_, hp, _⟩ => by simp at hp
  | 0, _ :: _, h, _, _, _, _, _ => by simp [backLoop] at h
  | d + 1, f :: fs, h, k, c, hk, hprev, ⟨p, hp, hmp⟩ => by
    unfold backLoop at h
    split_ifs at h with hbad
    have hnoInit : ∀ p ∈ f :: fs, p.matchesInit = false := by
      intro x hx
      cases hmi : x.matchesInit
      · rfl
      · exfalso; apply hbad
        simp only [Bool.or_eq_true, List.any_eq_true]
        exact Or.inr ⟨x, hx, hmi⟩
    cases k with
    | zero =>
      simp only [Machine.multiStep_zero, Option.some.injEq] at hk
      subst hk
      exact absurd (matchesInit_of_match hmp) (by simp [hnoInit p hp])
    | succ k =>
      rw [Machine.multiStep_succ] at hk
      cases hck : M.multiStep (Machine.init []) k with
      | none => rw [hck] at hk; simp at hk
      | some c0 =>
        rw [hck] at hk; simp only [Option.bind_some] at hk
        rcases c0 with ⟨q0, ⟨hd0, L0, R0⟩⟩
        cases q0 with
        | none => simp [Machine.step] at hk
        | some st0 =>
          have hdef := hprev k (Nat.lt_succ_self k) st0 ⟨hd0, L0, R0⟩ hck
          cases hget : m.get st0 hd0 with
          | none => simp [hget] at hdef
          | some a =>
            have hnext := predsAll_sound hM hget hk (f :: fs) [] ⟨p, hp, hmp⟩
            exact backLoop_sound hM d _ h k _ hck (fun j hj => hprev j (Nat.lt_succ_of_lt hj)) hnext

private lemma mem_addIfNone_self {m : Table} {st : St} {b : Bool} (hg : m.get st b = none) (acc : List PCfg) :
    ⟨st, [], some b, []⟩ ∈ addIfNone m st b acc := by
  simp [addIfNone, hg]

private lemma mem_addIfNone_of {m : Table} {st : St} {b : Bool} {acc : List PCfg} {x : PCfg}
    (hx : x ∈ acc) : x ∈ addIfNone m st b acc := by
  unfold addIfNone; cases m.get st b <;> [exact List.mem_cons_of_mem _ hx; exact hx]

private lemma backward5_sound {m : Table} {M : Machine Bool St} (hM : Matches m M)
    (h : backward5 m = true) : ¬ M.IsHalting := by
  have hnever : ∀ k, ∃ st T, M.multiStep (Machine.init []) k = some ⟨some st, T⟩ ∧
      (m.get st T.head).isSome = true := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have hprev : ∀ j < k, ∀ st T, M.multiStep (Machine.init []) j = some ⟨some st, T⟩ →
          (m.get st T.head).isSome = true := by
        intro j hj st T hjt
        obtain ⟨st', T', h', hs'⟩ := ih j hj
        rw [hjt] at h'; simp only [Option.some.injEq, Cfg.mk.injEq, Option.some.injEq] at h'
        rcases h' with ⟨rfl, rfl⟩; exact hs'
      have hex : ∃ st T, M.multiStep (Machine.init []) k = some ⟨some st, T⟩ := by
        cases k with
        | zero => exact ⟨.s0, Tape.mk₁ [], rfl⟩
        | succ k =>
          obtain ⟨st0, T0, h0, hs0⟩ := ih k (Nat.lt_succ_self k)
          cases hg : m.get st0 T0.head with
          | none => simp [hg] at hs0
          | some a =>
            have hm := hM st0 T0.head a hg
            exact ⟨a.ns, (T0.write a.w).move (if a.r then .right else .left),
              by rw [Machine.multiStep_succ, h0]; simp [Machine.step, hm]⟩
      obtain ⟨st, T, hst⟩ := hex
      refine ⟨st, T, hst, ?_⟩
      cases hg : m.get st T.head with
      | some _ => rfl
      | none =>
        exfalso
        apply backLoop_sound hM 5 _ h k ⟨some st, T⟩ hst hprev
        refine ⟨⟨st, [], some T.head, []⟩, ?_, rfl, rfl, trivial, trivial⟩
        cases st <;> cases hhd : T.head <;> rw [hhd] at hg
        · exact mem_addIfNone_self hg _
        · exact mem_addIfNone_of (mem_addIfNone_self hg _)
        · exact mem_addIfNone_of (mem_addIfNone_of (mem_addIfNone_self hg _))
        · exact mem_addIfNone_of (mem_addIfNone_of (mem_addIfNone_of (mem_addIfNone_self hg _)))
        · exact mem_addIfNone_of (mem_addIfNone_of (mem_addIfNone_of (mem_addIfNone_of (mem_addIfNone_self hg _))))
        · exact mem_addIfNone_of (mem_addIfNone_of (mem_addIfNone_of (mem_addIfNone_of (mem_addIfNone_of (mem_addIfNone_self hg _)))))
  rw [Machine.not_isHalting_iff_forall_isSome_multiStep]
  intro n
  obtain ⟨st, T, hst, _⟩ := hnever (n + 1)
  rw [hst]; rfl

-- Soundness 4: cycleOrTC
private def appendLB : List Bool → ListBlank Bool → ListBlank Bool
  | [], t => t
  | b :: bs, t => (appendLB bs t).cons b

private lemma appendLB_mk (l r : List Bool) :
    appendLB l (ListBlank.mk r) = ListBlank.mk (l ++ r) := by
  induction l with
  | nil => rfl
  | cons b bs ih => simp [appendLB, ih]

private lemma appendLB_append (l1 l2 : List Bool) (t : ListBlank Bool) :
    appendLB (l1 ++ l2) t = appendLB l1 (appendLB l2 t) := by
  induction l1 with
  | nil => rfl
  | cons b bs ih => simp [appendLB, ih]

private lemma appendLB_blank (k : ℕ) :
    appendLB (List.replicate k false) (ListBlank.mk []) = ListBlank.mk [] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, appendLB, ih]
    exact Quotient.sound' (Or.inr ⟨1, rfl⟩)

private lemma matchPref_split : ∀ k pref ls0, matchPref k pref ls0 = true →
    ∃ extra, pref = (ls0.take k ++ List.replicate (k - ls0.length) false) ++ extra
  | 0, pref, _, _ => ⟨pref, by simp⟩
  | k + 1, [], _, h => by simp [matchPref] at h
  | k + 1, a :: ps, [], h => by
    cases a
    · simp only [matchPref] at h
      obtain ⟨extra, he⟩ := matchPref_split k ps [] h
      exact ⟨extra, by simp [he, List.replicate_succ]⟩
    · simp [matchPref] at h
  | k + 1, a :: ps, b :: ls, h => by
    unfold matchPref at h
    split_ifs at h with hab
    have := eq_of_beq hab; subst this
    obtain ⟨extra, he⟩ := matchPref_split k ps ls h
    exact ⟨extra, by simp [he]⟩

-- Clean generalized helper for tc1R / tc1L
private lemma tc1R_gen {m : Table} {M : Machine Bool St} (hM : Matches m M)
    (st0 : St) (ls0 : List Bool) (hd0 : Bool) :
    ∀ n st pref rest hd rs k d0,
      ls0.drop k = rest →
      (∀ tail : ListBlank Bool,
        M.multiStep ⟨some st0, ⟨hd0, appendLB (ls0.take k ++ List.replicate (k - ls0.length) false) tail, ListBlank.mk []⟩⟩ d0 =
        some ⟨some st, ⟨hd, appendLB pref tail, ListBlank.mk rs⟩⟩) →
      tc1R m st0 ls0 hd0 n st pref rest hd rs k = true →
      ∃ p > 0, ∃ k' extra,
        ∀ tail : ListBlank Bool,
          M.multiStep ⟨some st0, ⟨hd0, appendLB (ls0.take k' ++ List.replicate (k' - ls0.length) false) tail, ListBlank.mk []⟩⟩ p =
          some ⟨some st0, ⟨hd0, appendLB (ls0.take k' ++ List.replicate (k' - ls0.length) false) (appendLB extra tail), ListBlank.mk []⟩⟩
  | 0, _, _, _, _, _, _, _, _, _, h => by simp [tc1R] at h
  | n + 1, st, pref, rest, hd, rs, k, d0, hdrop, hinv, h => by
    unfold tc1R at h
    cases hg : m.get st hd with
    | none => rw [hg] at h; simp at h
    | some a =>
      rw [hg] at h
      have hact := hM st hd a hg
      let prefK (j : ℕ) := ls0.take j ++ List.replicate (j - ls0.length) false
      have step_from (tail : ListBlank Bool) :
          M.multiStep ⟨some st0, ⟨hd0, appendLB (prefK k) tail, ListBlank.mk []⟩⟩ (d0 + 1) =
          some ⟨some a.ns, (⟨hd, appendLB pref tail, ListBlank.mk rs⟩ : Tape Bool).write a.w |>.move (if a.r then .right else .left)⟩ := by
        rw [Machine.multiStep_succ, hinv tail]; simp [Machine.step, hact]
      have mkBlank : (ListBlank.mk [] : ListBlank Bool).cons false = ListBlank.mk [] :=
        Quotient.sound' (Or.inr ⟨1, rfl⟩)
      -- Analyze cases on a.r, rs, pref, rest
      cases hr : a.r
      · -- a.r = false (move left)
        simp only [hr, Bool.false_eq_true, ↓reduceIte] at h step_from
        cases hpr : pref with
        | cons b bs =>
          simp only [hpr] at h step_from
          have hinv' : ∀ tail : ListBlank Bool,
              M.multiStep ⟨some st0, ⟨hd0, appendLB (prefK k) tail, ListBlank.mk []⟩⟩ (d0 + 1) =
              some ⟨some a.ns, ⟨b, appendLB bs tail, ListBlank.mk (consT a.w rs)⟩⟩ := by
            intro tail; rw [step_from tail]; simp [Tape.write, Tape.move, appendLB, mk_consT]
          split_ifs at h with hdone
          · simp only [Bool.and_eq_true, List.isEmpty_iff] at hdone
            rcases hdone with ⟨⟨⟨hst, hhd⟩, hrsE⟩, hmp⟩
            obtain ⟨extra, he⟩ := matchPref_split k bs ls0 hmp
            refine ⟨d0 + 1, Nat.succ_pos d0, k, extra, fun tail => ?_⟩
            rw [hinv' tail, eq_of_beq hst, eq_of_beq hhd, hrsE, he, appendLB_append]
          · exact tc1R_gen hM st0 ls0 hd0 n a.ns bs rest b (consT a.w rs) k (d0 + 1) hdrop hinv' h
        | nil =>
          simp only [hpr] at h step_from
          cases hre : rest with
          | cons b bs =>
            simp only [hre] at h
            have hlt : k < ls0.length := by
              by_contra hge; push Not at hge
              have := List.drop_eq_nil_of_le hge; rw [hdrop, hre] at this; simp at this
            have htk : ls0.take (k + 1) = ls0.take k ++ [b] := by
              have h2 : ls0[k]'hlt = b := by
                have h' : (ls0.drop k)[0]'(by rw [hdrop, hre]; simp) = b := by simp [hdrop, hre]
                simpa [List.getElem_drop] using h'
              rw [List.take_add_one, List.getElem?_eq_getElem hlt, h2]; simp
            have hpk : prefK (k + 1) = prefK k ++ [b] := by
              simp [prefK, htk, Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt), Nat.sub_eq_zero_of_le (Nat.succ_le_of_lt hlt)]
            have hdrop' : ls0.drop (k + 1) = bs := by
              rw [← List.tail_drop, hdrop, hre]; rfl
            have hinv' : ∀ tail : ListBlank Bool,
                M.multiStep ⟨some st0, ⟨hd0, appendLB (prefK (k + 1)) tail, ListBlank.mk []⟩⟩ (d0 + 1) =
                some ⟨some a.ns, ⟨b, appendLB [] tail, ListBlank.mk (consT a.w rs)⟩⟩ := by
              intro tail
              rw [hpk, appendLB_append, step_from (appendLB [b] tail)]
              simp [Tape.write, Tape.move, appendLB, mk_consT]
            split_ifs at h with hdone
            · simp only [Bool.and_eq_true, List.isEmpty_iff] at hdone
              rcases hdone with ⟨⟨⟨hst, hhd⟩, hrsE⟩, hmp⟩
              obtain ⟨extra, he⟩ := matchPref_split (k + 1) [] ls0 hmp
              refine ⟨d0 + 1, Nat.succ_pos d0, k + 1, extra, fun tail => ?_⟩
              dsimp only [prefK] at hinv'
              rw [hinv' tail, eq_of_beq hst, eq_of_beq hhd, hrsE, he, appendLB_append]
            · exact tc1R_gen hM st0 ls0 hd0 n a.ns [] bs b (consT a.w rs) (k + 1) (d0 + 1) hdrop' hinv' h
          | nil =>
            simp only [hre] at h
            have hge : ls0.length ≤ k := by
              rw [← List.drop_eq_nil_iff, hdrop, hre]
            have hpk : prefK (k + 1) = prefK k ++ [false] := by
              simp [prefK, List.take_of_length_le hge, List.take_of_length_le (Nat.le_succ_of_le hge),
                show k + 1 - ls0.length = (k - ls0.length) + 1 by omega, List.replicate_succ', List.append_assoc]
            have hdrop' : ls0.drop (k + 1) = [] := List.drop_eq_nil_of_le (Nat.le_succ_of_le hge)
            have hinv' : ∀ tail : ListBlank Bool,
                M.multiStep ⟨some st0, ⟨hd0, appendLB (prefK (k + 1)) tail, ListBlank.mk []⟩⟩ (d0 + 1) =
                some ⟨some a.ns, ⟨false, appendLB [] tail, ListBlank.mk (consT a.w rs)⟩⟩ := by
              intro tail
              rw [hpk, appendLB_append, step_from (appendLB [false] tail)]
              simp [Tape.write, Tape.move, appendLB, mk_consT]
            split_ifs at h with hdone
            · simp only [Bool.and_eq_true, List.isEmpty_iff] at hdone
              rcases hdone with ⟨⟨⟨hst, hhd⟩, hrsE⟩, hmp⟩
              have hhd' : hd0 = false := (eq_of_beq hhd).symm
              obtain ⟨extra, he⟩ := matchPref_split (k + 1) [] ls0 hmp
              refine ⟨d0 + 1, Nat.succ_pos d0, k + 1, extra, fun tail => ?_⟩
              dsimp only [prefK] at hinv'
              rw [hhd'] at hinv' ⊢
              rw [hinv' tail, eq_of_beq hst, hrsE, he, appendLB_append]
            · exact tc1R_gen hM st0 ls0 hd0 n a.ns [] [] false (consT a.w rs) (k + 1) (d0 + 1) hdrop' hinv' h
      · -- a.r = true (move right)
        simp only [hr, ↓reduceIte] at h step_from
        cases hrs : rs with
        | nil =>
          simp only [hrs] at h step_from
          have hinv' : ∀ tail : ListBlank Bool,
              M.multiStep ⟨some st0, ⟨hd0, appendLB (prefK k) tail, ListBlank.mk []⟩⟩ (d0 + 1) =
              some ⟨some a.ns, ⟨false, appendLB (a.w :: pref) tail, ListBlank.mk []⟩⟩ := by
            intro tail; rw [step_from tail]; simp [Tape.write, Tape.move, appendLB]
          split_ifs at h with hdone
          · simp only [Bool.and_eq_true, List.isEmpty_iff] at hdone
            rcases hdone with ⟨⟨⟨hst, hhd⟩, _⟩, hmp⟩
            have hhd' : hd0 = false := (eq_of_beq hhd).symm
            obtain ⟨extra, he⟩ := matchPref_split k (a.w :: pref) ls0 hmp
            refine ⟨d0 + 1, Nat.succ_pos d0, k, extra, fun tail => ?_⟩
            dsimp only [prefK] at hinv'
            rw [hhd'] at hinv' ⊢
            rw [hinv' tail, eq_of_beq hst, he, appendLB_append]
          · exact tc1R_gen hM st0 ls0 hd0 n a.ns (a.w :: pref) rest false [] k (d0 + 1) hdrop hinv' h
        | cons b bs =>
          simp only [hrs] at h step_from
          have hinv' : ∀ tail : ListBlank Bool,
              M.multiStep ⟨some st0, ⟨hd0, appendLB (prefK k) tail, ListBlank.mk []⟩⟩ (d0 + 1) =
              some ⟨some a.ns, ⟨b, appendLB (a.w :: pref) tail, ListBlank.mk bs⟩⟩ := by
            intro tail; rw [step_from tail]; simp [Tape.write, Tape.move, appendLB]
          split_ifs at h with hdone
          · simp only [Bool.and_eq_true, List.isEmpty_iff] at hdone
            rcases hdone with ⟨⟨⟨hst, hhd⟩, hrsE⟩, hmp⟩
            obtain ⟨extra, he⟩ := matchPref_split k (a.w :: pref) ls0 hmp
            refine ⟨d0 + 1, Nat.succ_pos d0, k, extra, fun tail => ?_⟩
            dsimp only [prefK] at hinv'
            rw [hinv' tail, eq_of_beq hst, eq_of_beq hhd, hrsE, he, appendLB_append]
          · exact tc1R_gen hM st0 ls0 hd0 n a.ns (a.w :: pref) rest b bs k (d0 + 1) hdrop hinv' h

private lemma tc1L_gen {m : Table} {M : Machine Bool St} (hM : Matches m M)
    (st0 : St) (hd0 : Bool) (rs0 : List Bool) :
    ∀ n st ls hd pref rest k d0,
      rs0.drop k = rest →
      (∀ tail : ListBlank Bool,
        M.multiStep ⟨some st0, ⟨hd0, ListBlank.mk [], appendLB (rs0.take k ++ List.replicate (k - rs0.length) false) tail⟩⟩ d0 =
        some ⟨some st, ⟨hd, ListBlank.mk ls, appendLB pref tail⟩⟩) →
      tc1L m st0 hd0 rs0 n st ls hd pref rest k = true →
      ∃ p > 0, ∃ k' extra,
        ∀ tail : ListBlank Bool,
          M.multiStep ⟨some st0, ⟨hd0, ListBlank.mk [], appendLB (rs0.take k' ++ List.replicate (k' - rs0.length) false) tail⟩⟩ p =
          some ⟨some st0, ⟨hd0, ListBlank.mk [], appendLB (rs0.take k' ++ List.replicate (k' - rs0.length) false) (appendLB extra tail)⟩⟩
  | 0, _, _, _, _, _, _, _, _, _, h => by simp [tc1L] at h
  | n + 1, st, ls, hd, pref, rest, k, d0, hdrop, hinv, h => by
    unfold tc1L at h
    cases hg : m.get st hd with
    | none => rw [hg] at h; simp at h
    | some a =>
      rw [hg] at h
      have hact := hM st hd a hg
      let prefK (j : ℕ) := rs0.take j ++ List.replicate (j - rs0.length) false
      have step_from (tail : ListBlank Bool) :
          M.multiStep ⟨some st0, ⟨hd0, ListBlank.mk [], appendLB (prefK k) tail⟩⟩ (d0 + 1) =
          some ⟨some a.ns, (⟨hd, ListBlank.mk ls, appendLB pref tail⟩ : Tape Bool).write a.w |>.move (if a.r then .right else .left)⟩ := by
        rw [Machine.multiStep_succ, hinv tail]; simp [Machine.step, hact]
      cases hr : a.r
      · -- a.r = false (move left: push to pref, pop from ls)
        simp only [hr, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at h step_from
        cases hls : ls with
        | nil =>
          simp only [hls] at h step_from
          have hinv' : ∀ tail : ListBlank Bool,
              M.multiStep ⟨some st0, ⟨hd0, ListBlank.mk [], appendLB (prefK k) tail⟩⟩ (d0 + 1) =
              some ⟨some a.ns, ⟨false, ListBlank.mk [], appendLB (a.w :: pref) tail⟩⟩ := by
            intro tail; rw [step_from tail]; simp [Tape.write, Tape.move, appendLB]
          split_ifs at h with hdone
          · simp only [Bool.and_eq_true, List.isEmpty_iff] at hdone
            rcases hdone with ⟨⟨⟨hst, hhd⟩, _⟩, hmp⟩
            have hhd' : hd0 = false := (eq_of_beq hhd).symm
            obtain ⟨extra, he⟩ := matchPref_split k (a.w :: pref) rs0 hmp
            refine ⟨d0 + 1, Nat.succ_pos d0, k, extra, fun tail => ?_⟩
            dsimp only [prefK] at hinv'
            rw [hhd'] at hinv' ⊢
            rw [hinv' tail, eq_of_beq hst, he, appendLB_append]
          · exact tc1L_gen hM st0 hd0 rs0 n a.ns [] false (a.w :: pref) rest k (d0 + 1) hdrop hinv' h
        | cons b bs =>
          simp only [hls] at h step_from
          have hinv' : ∀ tail : ListBlank Bool,
              M.multiStep ⟨some st0, ⟨hd0, ListBlank.mk [], appendLB (prefK k) tail⟩⟩ (d0 + 1) =
              some ⟨some a.ns, ⟨b, ListBlank.mk bs, appendLB (a.w :: pref) tail⟩⟩ := by
            intro tail; rw [step_from tail]; simp [Tape.write, Tape.move, appendLB]
          split_ifs at h with hdone
          · simp only [Bool.and_eq_true, List.isEmpty_iff] at hdone
            rcases hdone with ⟨⟨⟨hst, hhd⟩, hlsE⟩, hmp⟩
            obtain ⟨extra, he⟩ := matchPref_split k (a.w :: pref) rs0 hmp
            refine ⟨d0 + 1, Nat.succ_pos d0, k, extra, fun tail => ?_⟩
            dsimp only [prefK] at hinv'
            rw [hinv' tail, eq_of_beq hst, eq_of_beq hhd, hlsE, he, appendLB_append]
          · exact tc1L_gen hM st0 hd0 rs0 n a.ns bs b (a.w :: pref) rest k (d0 + 1) hdrop hinv' h
      · -- a.r = true (move right: pop from pref/rest, push to ls)
        simp only [hr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h step_from
        cases hpr : pref with
        | cons b bs =>
          simp only [hpr] at h step_from
          have hinv' : ∀ tail : ListBlank Bool,
              M.multiStep ⟨some st0, ⟨hd0, ListBlank.mk [], appendLB (prefK k) tail⟩⟩ (d0 + 1) =
              some ⟨some a.ns, ⟨b, ListBlank.mk (consT a.w ls), appendLB bs tail⟩⟩ := by
            intro tail; rw [step_from tail]; simp [Tape.write, Tape.move, appendLB, mk_consT]
          split_ifs at h with hdone
          · simp only [Bool.and_eq_true, List.isEmpty_iff] at hdone
            rcases hdone with ⟨⟨⟨hst, hhd⟩, hlsE⟩, hmp⟩
            obtain ⟨extra, he⟩ := matchPref_split k bs rs0 hmp
            refine ⟨d0 + 1, Nat.succ_pos d0, k, extra, fun tail => ?_⟩
            rw [hinv' tail, eq_of_beq hst, eq_of_beq hhd, hlsE, he, appendLB_append]
          · exact tc1L_gen hM st0 hd0 rs0 n a.ns (consT a.w ls) b bs rest k (d0 + 1) hdrop hinv' h
        | nil =>
          simp only [hpr] at h step_from
          cases hre : rest with
          | cons b bs =>
            simp only [hre] at h
            have hlt : k < rs0.length := by
              by_contra hge; push Not at hge
              have := List.drop_eq_nil_of_le hge; rw [hdrop, hre] at this; simp at this
            have htk : rs0.take (k + 1) = rs0.take k ++ [b] := by
              have h2 : rs0[k]'hlt = b := by
                have h' : (rs0.drop k)[0]'(by rw [hdrop, hre]; simp) = b := by simp [hdrop, hre]
                simpa [List.getElem_drop] using h'
              rw [List.take_add_one, List.getElem?_eq_getElem hlt, h2]; simp
            have hpk : prefK (k + 1) = prefK k ++ [b] := by
              simp [prefK, htk, Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt), Nat.sub_eq_zero_of_le (Nat.succ_le_of_lt hlt)]
            have hdrop' : rs0.drop (k + 1) = bs := by
              rw [← List.tail_drop, hdrop, hre]; rfl
            have hinv' : ∀ tail : ListBlank Bool,
                M.multiStep ⟨some st0, ⟨hd0, ListBlank.mk [], appendLB (prefK (k + 1)) tail⟩⟩ (d0 + 1) =
                some ⟨some a.ns, ⟨b, ListBlank.mk (consT a.w ls), appendLB [] tail⟩⟩ := by
              intro tail
              rw [hpk, appendLB_append, step_from (appendLB [b] tail)]
              simp [Tape.write, Tape.move, appendLB, mk_consT]
            split_ifs at h with hdone
            · simp only [Bool.and_eq_true, List.isEmpty_iff] at hdone
              rcases hdone with ⟨⟨⟨hst, hhd⟩, hlsE⟩, hmp⟩
              obtain ⟨extra, he⟩ := matchPref_split (k + 1) [] rs0 hmp
              refine ⟨d0 + 1, Nat.succ_pos d0, k + 1, extra, fun tail => ?_⟩
              dsimp only [prefK] at hinv'
              rw [hinv' tail, eq_of_beq hst, eq_of_beq hhd, hlsE, he, appendLB_append]
            · exact tc1L_gen hM st0 hd0 rs0 n a.ns (consT a.w ls) b [] bs (k + 1) (d0 + 1) hdrop' hinv' h
          | nil =>
            simp only [hre] at h
            have hge : rs0.length ≤ k := by rw [← List.drop_eq_nil_iff, hdrop, hre]
            have hpk : prefK (k + 1) = prefK k ++ [false] := by
              simp [prefK, List.take_of_length_le hge, List.take_of_length_le (Nat.le_succ_of_le hge),
                show k + 1 - rs0.length = (k - rs0.length) + 1 by omega, List.replicate_succ', List.append_assoc]
            have hdrop' : rs0.drop (k + 1) = [] := List.drop_eq_nil_of_le (Nat.le_succ_of_le hge)
            have hinv' : ∀ tail : ListBlank Bool,
                M.multiStep ⟨some st0, ⟨hd0, ListBlank.mk [], appendLB (prefK (k + 1)) tail⟩⟩ (d0 + 1) =
                some ⟨some a.ns, ⟨false, ListBlank.mk (consT a.w ls), appendLB [] tail⟩⟩ := by
              intro tail
              rw [hpk, appendLB_append, step_from (appendLB [false] tail)]
              simp [Tape.write, Tape.move, appendLB, mk_consT]
            split_ifs at h with hdone
            · simp only [Bool.and_eq_true, List.isEmpty_iff] at hdone
              rcases hdone with ⟨⟨⟨hst, hhd⟩, hlsE⟩, hmp⟩
              have hhd' : hd0 = false := (eq_of_beq hhd).symm
              obtain ⟨extra, he⟩ := matchPref_split (k + 1) [] rs0 hmp
              refine ⟨d0 + 1, Nat.succ_pos d0, k + 1, extra, fun tail => ?_⟩
              dsimp only [prefK] at hinv'
              rw [hhd'] at hinv' ⊢
              rw [hinv' tail, eq_of_beq hst, hlsE, he, appendLB_append]
            · exact tc1L_gen hM st0 hd0 rs0 n a.ns (consT a.w ls) false [] [] (k + 1) (d0 + 1) hdrop' hinv' h

private lemma not_isHalting_of_multi_loop {M : Machine Bool St} {P : Cfg Bool St → Prop}
    {t0 : ℕ} {c0 : Cfg Bool St} (hreach : M.multiStep (Machine.init []) t0 = some c0) (hc0 : P c0)
    (hstep : ∀ c, P c → ∃ p > 0, ∃ c', M.multiStep c p = some c' ∧ P c') : ¬ M.IsHalting := by
  have hinf : ∀ N, ∃ k ≥ N, (M.multiStep (Machine.init []) k).isSome = true := by
    intro N
    have aux : ∀ r, ∃ t ≥ r, ∃ c, M.multiStep c0 t = some c ∧ P c := by
      intro r
      induction r with
      | zero => exact ⟨0, le_rfl, c0, rfl, hc0⟩
      | succ r ih =>
        obtain ⟨t, ht, c, hct, hPc⟩ := ih
        obtain ⟨p, hp, c', hcp, hPc'⟩ := hstep c hPc
        refine ⟨t + p, by omega, c', ?_, hPc'⟩
        rw [multiStep_add, hct]; exact hcp
    obtain ⟨t, ht, c, hct, _⟩ := aux N
    refine ⟨t0 + t, by omega, ?_⟩
    rw [multiStep_add, hreach]; simp [hct]
  rw [Machine.not_isHalting_iff_forall_isSome_multiStep]
  intro n
  obtain ⟨k, hk, hsome⟩ := hinf (n + 1)
  cases hms : M.multiStep (Machine.init []) (n + 1) with
  | some _ => rfl
  | none =>
    have := Machine.multiStep_eq_none_mono hms hk
    rw [this] at hsome; simp at hsome

private lemma runHist_sound {m : Table} {M : Machine Bool St} (hM : Matches m M) :
    ∀ n p acc t p' acc',
      M.multiStep (Machine.init []) t = some p.toCfg →
      (∀ q ∈ acc, ∃ j < t, M.multiStep (Machine.init []) j = some q.toCfg) →
      runHist m n p acc = some (p', acc') →
      M.multiStep (Machine.init []) (t + n) = some p'.toCfg ∧
      (∀ q ∈ acc', ∃ j < t + n, M.multiStep (Machine.init []) j = some q.toCfg)
  | 0, p, acc, t, p', acc', ht, hacc, h => by
    simp [runHist] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨ht, hacc⟩
  | n + 1, p, acc, t, p', acc', ht, hacc, h => by
    unfold runHist at h
    cases hs : p.step m with
    | none => rw [hs] at h; simp at h
    | some nxt =>
      rw [hs] at h
      have ht1 : M.multiStep (Machine.init []) (t + 1) = some nxt.toCfg := by
        rw [Machine.multiStep_succ, ht]; exact pos_step_sound hM hs
      have hacc1 : ∀ q ∈ p :: acc, ∃ j < t + 1, M.multiStep (Machine.init []) j = some q.toCfg := by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hm
        · exact ⟨t, Nat.lt_succ_self t, ht⟩
        · obtain ⟨j, hj, hmj⟩ := hacc q hm; exact ⟨j, Nat.lt_succ_of_lt hj, hmj⟩
      have := runHist_sound hM n nxt (p :: acc) (t + 1) p' acc' ht1 hacc1 h
      rwa [show t + 1 + n = t + (n + 1) by omega] at this

private lemma fastTC_sound {m : Table} {M : Machine Bool St} (hM : Matches m M)
    (maxP : ℕ) : ∀ cr cl hist,
      (∀ p ∈ hist, ∃ t, M.multiStep (Machine.init []) t = some p.toCfg) →
      fastTC m maxP cr cl hist = true → ¬ M.IsHalting
  | 0, 0, _, _, h => by simp [fastTC] at h
  | 0, _ + 1, [], _, h => by simp [fastTC] at h
  | _ + 1, _, [], _, h => by simp [fastTC] at h
  | cr, cl, p :: ps, hreach, h => by
    have hps : ∀ q ∈ ps, ∃ t, M.multiStep (Machine.init []) t = some q.toCfg :=
      fun q hq => hreach q (List.mem_cons_of_mem p hq)
    have hp0 := hreach p List.mem_cons_self
    cases hne : (cr == 0 && cl == 0) with
    | true =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hne
      rcases hne with ⟨rfl, rfl⟩; simp [fastTC] at h
    | false =>
      have hunf : fastTC m maxP cr cl (p :: ps) =
          (let okR := match cr, p.rs with
            | _ + 1, [] => tc1R m p.st p.ls p.hd maxP p.st [] p.ls p.hd [] 0
            | _, _ => false
          if okR then true
          else
            let okL := match cl, p.ls with
              | _ + 1, [] => tc1L m p.st p.hd p.rs maxP p.st [] p.hd [] p.rs 0
              | _, _ => false
            if okL then true
            else
              let cr' := if p.rs.isEmpty && cr > 0 then cr - 1 else cr
              let cl' := if p.ls.isEmpty && cl > 0 then cl - 1 else cl
              fastTC m maxP cr' cl' ps) := by
        cases cr <;> cases cl <;> try rfl
        simp at hne
      rw [hunf] at h; dsimp only at h
      split_ifs at h with hR hL
      · cases cr with
        | zero => simp at hR
        | succ cr' =>
          cases hrs : p.rs with
          | cons _ _ => simp [hrs] at hR
          | nil =>
            simp only [hrs] at hR
            obtain ⟨t0, ht0⟩ := hp0
            obtain ⟨per, hper, k', extra, hloop⟩ :=
              tc1R_gen hM p.st p.ls p.hd maxP p.st [] p.ls p.hd [] 0 0 (by simp) (fun _ => by simp) hR
            have hstart : ListBlank.mk p.ls = appendLB (p.ls.take k' ++ List.replicate (k' - p.ls.length) false) (ListBlank.mk (p.ls.drop k')) := by
              rw [appendLB_append]
              by_cases hle : k' ≤ p.ls.length
              · rw [Nat.sub_eq_zero_of_le hle]; simp [appendLB_mk]
              · have hgt : p.ls.length ≤ k' := by omega
                rw [List.drop_eq_nil_of_le hgt, appendLB_blank, appendLB_mk, List.append_nil, List.take_of_length_le hgt]
            rw [Pos.toCfg, hrs, hstart] at ht0
            exact not_isHalting_of_multi_loop (P := fun c => ∃ tail : ListBlank Bool,
              c = ⟨some p.st, ⟨p.hd, appendLB (p.ls.take k' ++ List.replicate (k' - p.ls.length) false) tail, ListBlank.mk []⟩⟩)
              ht0 ⟨ListBlank.mk (p.ls.drop k'), rfl⟩
              (fun c ⟨tail, hc⟩ => ⟨per, hper, _, by rw [hc]; exact hloop tail, ⟨appendLB extra tail, rfl⟩⟩)
      · cases cl with
        | zero => simp at hL
        | succ cl' =>
          cases hls : p.ls with
          | cons _ _ => simp [hls] at hL
          | nil =>
            simp only [hls] at hL
            obtain ⟨t0, ht0⟩ := hp0
            obtain ⟨per, hper, k', extra, hloop⟩ :=
              tc1L_gen hM p.st p.hd p.rs maxP p.st [] p.hd [] p.rs 0 0 (by simp) (fun _ => by simp) hL
            have hstart : ListBlank.mk p.rs = appendLB (p.rs.take k' ++ List.replicate (k' - p.rs.length) false) (ListBlank.mk (p.rs.drop k')) := by
              rw [appendLB_append]
              by_cases hle : k' ≤ p.rs.length
              · rw [Nat.sub_eq_zero_of_le hle]; simp [appendLB_mk]
              · have hgt : p.rs.length ≤ k' := by omega
                rw [List.drop_eq_nil_of_le hgt, appendLB_blank, appendLB_mk, List.append_nil, List.take_of_length_le hgt]
            rw [Pos.toCfg, hls, hstart] at ht0
            exact not_isHalting_of_multi_loop (P := fun c => ∃ tail : ListBlank Bool,
              c = ⟨some p.st, ⟨p.hd, ListBlank.mk [], appendLB (p.rs.take k' ++ List.replicate (k' - p.rs.length) false) tail⟩⟩)
              ht0 ⟨ListBlank.mk (p.rs.drop k'), rfl⟩
              (fun c ⟨tail, hc⟩ => ⟨per, hper, _, by rw [hc]; exact hloop tail, ⟨appendLB extra tail, rfl⟩⟩)
      all_goals exact fastTC_sound hM maxP _ _ ps hps h

private lemma cycler_sound {M : Machine Bool St} {t1 t2 : ℕ} {c : Cfg Bool St}
    (hlt : t1 < t2) (h1 : M.multiStep (Machine.init []) t1 = some c)
    (h2 : M.multiStep (Machine.init []) t2 = some c) : ¬ M.IsHalting := by
  have hper : M.multiStep c (t2 - t1) = some c := by
    have hadd : t1 + (t2 - t1) = t2 := by omega
    rw [← hadd, multiStep_add, h1] at h2
    exact h2
  exact not_isHalting_of_multi_loop (P := fun x => x = c) h1 rfl
    (fun x hx => by subst x; exact ⟨t2 - t1, by omega, c, hper, rfl⟩)

private lemma cycleOrTC_sound {m : Table} {M : Machine Bool St} (hM : Matches m M)
    (h : cycleOrTC m = true) : ¬ M.IsHalting := by
  unfold cycleOrTC at h
  cases h1 : runHist m 14 ⟨.s0, [], false, []⟩ [] with
  | none => rw [h1] at h; simp at h
  | some r14 =>
    rcases r14 with ⟨p14, h14⟩
    rw [h1] at h; dsimp only at h
    obtain ⟨hp14, hacc14⟩ := runHist_sound hM 14 _ [] 0 p14 h14 (by rw [Machine.multiStep_zero, init_eq_pos]) (by simp) h1
    split_ifs at h with hc1 htc1
    · obtain ⟨j, hj, hmj⟩ := hacc14 p14 (memB_iff.mp hc1)
      exact cycler_sound hj hmj hp14
    · refine fastTC_sound hM 8 1 1 (p14 :: h14) ?_ htc1
      intro q hq; rcases List.mem_cons.mp hq with rfl | hm
      · exact ⟨14, hp14⟩
      · obtain ⟨j, _, hmj⟩ := hacc14 q hm; exact ⟨j, hmj⟩
    · cases h2 : runHist m 46 p14 (p14 :: h14) with
      | none => rw [h2] at h; simp at h
      | some r60 =>
        rcases r60 with ⟨p60, h60⟩
        rw [h2] at h; dsimp only at h
        have hacc14' : ∀ q ∈ p14 :: h14, ∃ j < 15, M.multiStep (Machine.init []) j = some q.toCfg := by
          intro q hq; rcases List.mem_cons.mp hq with rfl | hm
          · exact ⟨14, by omega, hp14⟩
          · obtain ⟨j, hj, hmj⟩ := hacc14 q hm; exact ⟨j, by omega, hmj⟩
        have hstep46 : M.multiStep (Machine.init []) 60 = some p60.toCfg ∧
            ∀ q ∈ h60, ∃ j < 60, M.multiStep (Machine.init []) j = some q.toCfg := by
          unfold runHist at h2
          cases hs15 : p14.step m with
          | none => rw [hs15] at h2; simp at h2
          | some p15 =>
            rw [hs15] at h2; dsimp only at h2
            have hp15 : M.multiStep (Machine.init []) 15 = some p15.toCfg := by
              rw [Machine.multiStep_succ, hp14]; exact pos_step_sound hM hs15
            have hacc15 : ∀ q ∈ p14 :: p14 :: h14, ∃ j < 15, M.multiStep (Machine.init []) j = some q.toCfg := by
              intro q hq; rcases List.mem_cons.mp hq with rfl | hm
              · exact ⟨14, by omega, hp14⟩
              · exact hacc14' q hm
            exact runHist_sound hM 45 p15 (p14 :: p14 :: h14) 15 p60 h60 hp15 hacc15 h2
        split_ifs at h with hc2
        · obtain ⟨j, hj, hmj⟩ := hstep46.2 p60 (memB_iff.mp hc2)
          exact cycler_sound hj hmj hstep46.1
        · refine fastTC_sound hM 35 4 4 (p60 :: h60) ?_ h
          intro q hq; rcases List.mem_cons.mp hq with rfl | hm
          · exact ⟨60, hstep46.1⟩
          · obtain ⟨j, _, hmj⟩ := hstep46.2 q hm; exact ⟨j, hmj⟩

-- Soundness 5: parityCTL
private inductive MatchH : List Seg → ListBlank Bool → Prop
  | nil : MatchH [] (ListBlank.mk [])
  | one (b : Bool) (hs : List Seg) (l : ListBlank Bool) :
      MatchH hs l → MatchH (.one b :: hs) (l.cons b)
  | rep1 (a b : Bool) (hs : List Seg) (l : ListBlank Bool) :
      MatchH hs l → MatchH (.rep a b :: hs) ((l.cons b).cons a)
  | repS (a b : Bool) (hs : List Seg) (l : ListBlank Bool) :
      MatchH (.rep a b :: hs) l → MatchH (.rep a b :: hs) ((l.cons b).cons a)

private lemma matchH_dropZ {h : List Seg} {l : ListBlank Bool} (hm : MatchH h l) :
    MatchH (dropZ h) l := by
  induction hm with
  | nil => exact .nil
  | one b hs l' _ ih =>
    unfold dropZ
    cases hdz : dropZ hs with
    | cons d ds => rw [hdz] at ih; exact .one b _ _ ih
    | nil =>
      rw [hdz] at ih; cases ih
      cases b
      · rw [cons_false_nil]; exact .nil
      · exact .one true [] _ .nil
  | rep1 a b hs l' _ ih =>
    unfold dropZ
    cases hdz : dropZ hs with
    | cons d ds => rw [hdz] at ih; exact .rep1 a b _ _ ih
    | nil =>
      rw [hdz] at ih; cases ih
      cases a <;> cases b
      · rw [cons_false_nil, cons_false_nil]; exact .nil
      · exact .rep1 false true [] _ .nil
      · exact .rep1 true false [] _ .nil
      · exact .rep1 true true [] _ .nil
  | repS a b hs l' _ ih =>
    unfold dropZ at ih ⊢
    cases hdz : dropZ hs with
    | cons d ds => rw [hdz] at ih; exact .repS a b _ _ ih
    | nil =>
      rw [hdz] at ih
      cases a <;> cases b
      · cases ih; rw [cons_false_nil, cons_false_nil]; exact .nil
      · exact .repS false true [] _ ih
      · exact .repS true false [] _ ih
      · exact .repS true true [] _ ih

private lemma matchH_rep_append {a b : Bool} {hs1 hs2 : List Seg}
    (hstep : ∀ l, MatchH hs1 l → MatchH hs2 l) :
    ∀ l, MatchH (.rep a b :: hs1) l → MatchH (.rep a b :: hs2) l := by
  intro l h
  generalize heq : (Seg.rep a b :: hs1) = xs at h
  induction h with
  | nil => simp at heq
  | one => simp at heq
  | rep1 _ _ _ l' h' =>
    cases heq; exact .rep1 a b hs2 l' (hstep l' h')
  | repS _ _ _ l' _ ih =>
    cases heq; exact .repS a b hs2 l' (ih rfl)

private lemma matchH_rep_merge {a b : Bool} {hs : List Seg} :
    ∀ l, MatchH (.rep a b :: .rep a b :: hs) l → MatchH (.rep a b :: hs) l := by
  intro l h
  generalize heq : (Seg.rep a b :: Seg.rep a b :: hs) = xs at h
  induction h with
  | nil => simp at heq
  | one => simp at heq
  | rep1 _ _ _ l' h' =>
    cases heq; exact .repS a b hs l' h'
  | repS _ _ _ l' _ ih =>
    cases heq; exact .repS a b hs l' (ih rfl)

private lemma matchH_rep_one_one {a b : Bool} {hs : List Seg} :
    ∀ l, MatchH (.rep a b :: .one a :: .one b :: hs) l → MatchH (.rep a b :: hs) l := by
  intro l h
  generalize heq : (Seg.rep a b :: Seg.one a :: Seg.one b :: hs) = xs at h
  induction h with
  | nil => simp at heq
  | one => simp at heq
  | rep1 _ _ _ l' h' =>
    cases heq
    cases h' with | one _ _ l1 h1 =>
    cases h1 with | one _ _ l2 h2 =>
    exact .repS a b hs _ (.rep1 a b hs l2 h2)
  | repS _ _ _ l' _ ih =>
    cases heq; exact .repS a b hs l' (ih rfl)

private lemma matchH_mergePass_aux : ∀ n h, h.length ≤ n → ∀ l, MatchH h l → MatchH (mergePass h) l
  | _, [], _, _, hm => hm
  | 0, _ :: _, hlen, _, _ => by simp at hlen
  | n + 1, s :: ss, hlen, l, hm => by
    have stepTail : ∀ (hs : List Seg) (l' : ListBlank Bool), hs.length ≤ n → MatchH hs l' → MatchH (mergePass hs) l' :=
      fun hs l' hl => matchH_mergePass_aux n hs hl l'
    have hss : ss.length ≤ n := by simp at hlen; omega
    have consCase : MatchH (s :: mergePass ss) l := by
      cases hm with
      | one b _ l' h' => exact .one b _ _ (stepTail ss l' hss h')
      | rep1 a b _ l' h' => exact .rep1 a b _ _ (stepTail ss l' hss h')
      | repS a b _ l' h' => exact matchH_rep_append (fun l'' => stepTail ss l'' hss) _ (.repS a b ss l' h')
    cases s with
    | rep a b =>
      cases ss with
      | nil => exact consCase
      | cons s1 ss1 =>
        cases s1 with
        | rep c d =>
          unfold mergePass; split_ifs with hcd
          · simp only [Bool.and_eq_true] at hcd
            rw [eq_of_beq hcd.1, eq_of_beq hcd.2] at hm ⊢
            exact matchH_rep_append (fun l' => stepTail ss1 l' (by simp at hlen; omega)) l (matchH_rep_merge l hm)
          · exact matchH_rep_append (fun l' => stepTail (.rep c d :: ss1) l' (by simp at hlen; omega)) l hm
        | one c =>
          cases ss1 with
          | nil => exact consCase
          | cons s2 ss2 =>
            cases s2 with
            | rep _ _ => exact consCase
            | one d =>
              unfold mergePass; split_ifs with hcd
              · simp only [Bool.and_eq_true] at hcd
                rw [eq_of_beq hcd.1, eq_of_beq hcd.2] at hm ⊢
                exact matchH_rep_append (fun l' => stepTail ss2 l' (by simp at hlen; omega)) l (matchH_rep_one_one l hm)
              · exact matchH_rep_append (fun l' => stepTail (.one c :: .one d :: ss2) l' (by simp at hlen; omega)) l hm
    | one a =>
      cases ss with
      | nil => exact consCase
      | cons s1 ss1 =>
        cases s1 with
        | rep _ _ => exact consCase
        | one b =>
          cases ss1 with
          | nil => exact consCase
          | cons s2 ss2 =>
            cases s2 with
            | rep c d =>
              unfold mergePass; split_ifs with hcd
              · simp only [Bool.and_eq_true] at hcd
                rw [eq_of_beq hcd.1, eq_of_beq hcd.2] at hm ⊢
                cases hm with | one _ _ l1 h1 =>
                cases h1 with | one _ _ l2 h2 =>
                exact matchH_rep_append (fun l' => stepTail ss2 l' (by simp at hlen; omega)) _ (.repS c d ss2 l2 h2)
              · cases hm with | one _ _ l1 h1 => exact .one a _ _ (stepTail (.one b :: .rep c d :: ss2) l1 (by simp at hlen; omega) h1)
            | one c =>
              cases ss2 with
              | nil => exact consCase
              | cons s3 ss3 =>
                cases s3 with
                | rep _ _ => exact consCase
                | one d =>
                  unfold mergePass; split_ifs with hcd
                  · simp only [Bool.and_eq_true] at hcd
                    rw [eq_of_beq hcd.1, eq_of_beq hcd.2] at hm ⊢
                    cases hm with | one _ _ l1 h1 =>
                    cases h1 with | one _ _ l2 h2 =>
                    cases h2 with | one _ _ l3 h3 =>
                    cases h3 with | one _ _ l4 h4 =>
                    exact .repS c d _ _ (.rep1 c d _ l4 (stepTail ss3 l4 (by simp at hlen; omega) h4))
                  · cases hm with | one _ _ l1 h1 => exact .one a _ _ (stepTail (.one b :: .one c :: .one d :: ss3) l1 (by simp at hlen; omega) h1)

private lemma matchH_mergePass (h : List Seg) (l : ListBlank Bool) (hm : MatchH h l) :
    MatchH (mergePass h) l :=
  matchH_mergePass_aux h.length h le_rfl l hm

private lemma matchH_normH {h : List Seg} {l : ListBlank Bool} (hm : MatchH h l) :
    MatchH (normH h) l :=
  matchH_dropZ (matchH_mergePass _ _ (matchH_mergePass _ _ (matchH_dropZ hm)))

private def MatchCTL (c : CTLState) (cfg : Cfg Bool St) : Prop :=
  cfg.q = some c.st ∧ cfg.tape.head = c.hd ∧ MatchH c.ls cfg.tape.left ∧ MatchH c.rs cfg.tape.right

private def ClosedCTL (m : Table) (vis q : List CTLState) : Prop :=
  ∀ c ∈ vis, c ∉ q →
    ∃ a, m.get c.st c.hd = some a ∧
      (a.r = true → match c.rs with
        | [] => ⟨a.ns, false, pushH a.w c.ls, []⟩ ∈ vis
        | .one b :: hs => ⟨a.ns, b, pushH a.w c.ls, hs⟩ ∈ vis
        | .rep x y :: hs =>
            ⟨a.ns, x, pushH a.w c.ls, normH (.one y :: .rep x y :: hs)⟩ ∈ vis ∧
            ⟨a.ns, x, pushH a.w c.ls, normH (.one y :: hs)⟩ ∈ vis) ∧
      (a.r = false → match c.ls with
        | [] => ⟨a.ns, false, [], pushH a.w c.rs⟩ ∈ vis
        | .one b :: hs => ⟨a.ns, b, hs, pushH a.w c.rs⟩ ∈ vis
        | .rep x y :: hs =>
            ⟨a.ns, x, normH (.one y :: .rep x y :: hs), pushH a.w c.rs⟩ ∈ vis ∧
            ⟨a.ns, x, normH (.one y :: hs), pushH a.w c.rs⟩ ∈ vis)

private lemma closedCTL_step {m : Table} {vis q vis' q' : List CTLState} {c : CTLState} {a : Act}
    (hg : m.get c.st c.hd = some a)
    (hcl : ClosedCTL m vis (c :: q))
    (hsub : ∀ x ∈ vis, x ∈ vis')
    (hqsub : ∀ x ∈ q, x ∈ q')
    (hfresh : ∀ x ∈ vis', x ∉ vis → x ∈ q')
    (hcsucc :
      (a.r = true → match c.rs with
        | [] => ⟨a.ns, false, pushH a.w c.ls, []⟩ ∈ vis'
        | .one b :: hs => ⟨a.ns, b, pushH a.w c.ls, hs⟩ ∈ vis'
        | .rep x y :: hs =>
            ⟨a.ns, x, pushH a.w c.ls, normH (.one y :: .rep x y :: hs)⟩ ∈ vis' ∧
            ⟨a.ns, x, pushH a.w c.ls, normH (.one y :: hs)⟩ ∈ vis') ∧
      (a.r = false → match c.ls with
        | [] => ⟨a.ns, false, [], pushH a.w c.rs⟩ ∈ vis'
        | .one b :: hs => ⟨a.ns, b, hs, pushH a.w c.rs⟩ ∈ vis'
        | .rep x y :: hs =>
            ⟨a.ns, x, normH (.one y :: .rep x y :: hs), pushH a.w c.rs⟩ ∈ vis' ∧
            ⟨a.ns, x, normH (.one y :: hs), pushH a.w c.rs⟩ ∈ vis')) :
    ClosedCTL m vis' q' := by
  intro x hx hnq
  by_cases hxv : x ∈ vis
  · by_cases hxc : x = c
    · subst hxc; exact ⟨a, hg, hcsucc⟩
    · have hnq0 : x ∉ c :: q := fun hm => by
        rcases List.mem_cons.mp hm with rfl | hq
        · exact hxc rfl
        · exact hnq (hqsub x hq)
      obtain ⟨a', ha', hR, hL⟩ := hcl x hxv hnq0
      refine ⟨a', ha', fun hr => ?_, fun hr => ?_⟩
      · have := hR hr; cases hrs : x.rs with
        | nil => rw [hrs] at this; exact hsub _ this
        | cons s hs => rw [hrs] at this; cases s with
          | one b => exact hsub _ this
          | rep u v => exact ⟨hsub _ this.1, hsub _ this.2⟩
      · have := hL hr; cases hls : x.ls with
        | nil => rw [hls] at this; exact hsub _ this
        | cons s hs => rw [hls] at this; cases s with
          | one b => exact hsub _ this
          | rep u v => exact ⟨hsub _ this.1, hsub _ this.2⟩
  · exact absurd (hfresh x hx hxv) hnq

private lemma addState_ok (d : CTLState) (vis q : List CTLState) :
    let r := addState d vis q
    d ∈ r.1 ∧ (∀ x ∈ vis, x ∈ r.1) ∧ (∀ x ∈ q, x ∈ r.2) ∧ (∀ x ∈ r.1, x ∉ vis → x ∈ r.2) := by
  unfold addState; split_ifs with hm
  · exact ⟨memB_iff.mp hm, fun _ h => h, fun _ h => h, fun x hx hnv => absurd hx hnv⟩
  · exact ⟨List.mem_cons_self, fun _ h => List.mem_cons_of_mem _ h,
      fun _ h => List.mem_cons_of_mem _ h,
      fun x hx hnv => by rcases List.mem_cons.mp hx with rfl | h; exact List.mem_cons_self; exact absurd h hnv⟩

private lemma ctlLoop_ok {m : Table} {c0 : CTLState} :
    ∀ n vis q, c0 ∈ vis → ClosedCTL m vis q → ctlLoop m n vis q = true →
      ∃ vis', c0 ∈ vis' ∧ ClosedCTL m vis' []
  | _, vis, [], hc0, hcl, _ => ⟨vis, hc0, hcl⟩
  | 0, _, _ :: _, _, _, h => by simp [ctlLoop] at h
  | n + 1, vis, c :: q, hc0, hcl, h => by
    unfold ctlLoop at h
    by_cases hlen : vis.length > 300
    · simp [hlen] at h
    simp only [hlen, ↓reduceIte] at h
    cases hg : m.get c.st c.hd with
    | none => rw [hg] at h; simp at h
    | some a =>
      rw [hg] at h
      cases hr : a.r <;> simp only [hr, Bool.false_eq_true, ↓reduceIte] at h
      · by_cases hnr : (pushH a.w c.rs).length > 6
        · simp [hnr] at h
        simp only [hnr, ↓reduceIte] at h
        cases hls : c.ls with
        | nil =>
          simp only [hls] at h
          have ha := addState_ok ⟨a.ns, false, [], pushH a.w c.rs⟩ vis q
          exact ctlLoop_ok n _ _ (ha.2.1 c0 hc0)
            (closedCTL_step hg hcl ha.2.1 ha.2.2.1 ha.2.2.2 ⟨fun h => by simp [hr] at h, fun _ => by simp [hls]; exact ha.1⟩) h
        | cons s hs =>
          cases s with
          | one b =>
            simp only [hls] at h
            have ha := addState_ok ⟨a.ns, b, hs, pushH a.w c.rs⟩ vis q
            exact ctlLoop_ok n _ _ (ha.2.1 c0 hc0)
              (closedCTL_step hg hcl ha.2.1 ha.2.2.1 ha.2.2.2 ⟨fun h => by simp [hr] at h, fun _ => by simp [hls]; exact ha.1⟩) h
          | rep x y =>
            simp only [hls] at h
            let r1 := addState ⟨a.ns, x, normH (.one y :: .rep x y :: hs), pushH a.w c.rs⟩ vis q
            have ha1 := addState_ok ⟨a.ns, x, normH (.one y :: .rep x y :: hs), pushH a.w c.rs⟩ vis q
            have ha2 := addState_ok ⟨a.ns, x, normH (.one y :: hs), pushH a.w c.rs⟩ r1.1 r1.2
            have hsub : ∀ z ∈ vis, z ∈ (addState ⟨a.ns, x, normH (.one y :: hs), pushH a.w c.rs⟩ r1.1 r1.2).1 :=
              fun z hz => ha2.2.1 z (ha1.2.1 z hz)
            have hqsub : ∀ z ∈ q, z ∈ (addState ⟨a.ns, x, normH (.one y :: hs), pushH a.w c.rs⟩ r1.1 r1.2).2 :=
              fun z hz => ha2.2.2.1 z (ha1.2.2.1 z hz)
            have hfr : ∀ z ∈ (addState ⟨a.ns, x, normH (.one y :: hs), pushH a.w c.rs⟩ r1.1 r1.2).1,
                z ∉ vis → z ∈ (addState ⟨a.ns, x, normH (.one y :: hs), pushH a.w c.rs⟩ r1.1 r1.2).2 := fun z hz hnv => by
              by_cases hz1 : z ∈ r1.1
              · exact ha2.2.2.1 z (ha1.2.2.2 z hz1 hnv)
              · exact ha2.2.2.2 z hz hz1
            exact ctlLoop_ok n _ _ (hsub c0 hc0)
              (closedCTL_step hg hcl hsub hqsub hfr ⟨fun h => by simp [hr] at h, fun _ => by simp [hls]; exact ⟨ha2.2.1 _ ha1.1, ha2.1⟩⟩) h
      · by_cases hnl : (pushH a.w c.ls).length > 6
        · simp [hnl] at h
        simp only [hnl, ↓reduceIte] at h
        cases hrs : c.rs with
        | nil =>
          simp only [hrs] at h
          have ha := addState_ok ⟨a.ns, false, pushH a.w c.ls, []⟩ vis q
          exact ctlLoop_ok n _ _ (ha.2.1 c0 hc0)
            (closedCTL_step hg hcl ha.2.1 ha.2.2.1 ha.2.2.2 ⟨fun _ => by simp [hrs]; exact ha.1, fun h => by simp [hr] at h⟩) h
        | cons s hs =>
          cases s with
          | one b =>
            simp only [hrs] at h
            have ha := addState_ok ⟨a.ns, b, pushH a.w c.ls, hs⟩ vis q
            exact ctlLoop_ok n _ _ (ha.2.1 c0 hc0)
              (closedCTL_step hg hcl ha.2.1 ha.2.2.1 ha.2.2.2 ⟨fun _ => by simp [hrs]; exact ha.1, fun h => by simp [hr] at h⟩) h
          | rep x y =>
            simp only [hrs] at h
            let r1 := addState ⟨a.ns, x, pushH a.w c.ls, normH (.one y :: .rep x y :: hs)⟩ vis q
            have ha1 := addState_ok ⟨a.ns, x, pushH a.w c.ls, normH (.one y :: .rep x y :: hs)⟩ vis q
            have ha2 := addState_ok ⟨a.ns, x, pushH a.w c.ls, normH (.one y :: hs)⟩ r1.1 r1.2
            have hsub : ∀ z ∈ vis, z ∈ (addState ⟨a.ns, x, pushH a.w c.ls, normH (.one y :: hs)⟩ r1.1 r1.2).1 :=
              fun z hz => ha2.2.1 z (ha1.2.1 z hz)
            have hqsub : ∀ z ∈ q, z ∈ (addState ⟨a.ns, x, pushH a.w c.ls, normH (.one y :: hs)⟩ r1.1 r1.2).2 :=
              fun z hz => ha2.2.2.1 z (ha1.2.2.1 z hz)
            have hfr : ∀ z ∈ (addState ⟨a.ns, x, pushH a.w c.ls, normH (.one y :: hs)⟩ r1.1 r1.2).1,
                z ∉ vis → z ∈ (addState ⟨a.ns, x, pushH a.w c.ls, normH (.one y :: hs)⟩ r1.1 r1.2).2 := fun z hz hnv => by
              by_cases hz1 : z ∈ r1.1
              · exact ha2.2.2.1 z (ha1.2.2.2 z hz1 hnv)
              · exact ha2.2.2.2 z hz hz1
            exact ctlLoop_ok n _ _ (hsub c0 hc0)
              (closedCTL_step hg hcl hsub hqsub hfr ⟨fun _ => by simp [hrs]; exact ⟨ha2.2.1 _ ha1.1, ha2.1⟩, fun h => by simp [hr] at h⟩) h

private lemma parityCTL_sound {m : Table} {M : Machine Bool St} (hM : Matches m M)
    (h : parityCTL m = true) : ¬ M.IsHalting := by
  obtain ⟨vis, hinit, hcl⟩ := ctlLoop_ok 350 [⟨.s0, false, [], []⟩] [⟨.s0, false, [], []⟩]
    List.mem_cons_self (fun _ hx hnq => absurd hx hnq) h
  apply not_isHalting_of_inv M (fun cfg => ∃ c ∈ vis, MatchCTL c cfg)
  · exact ⟨⟨.s0, false, [], []⟩, hinit, rfl, rfl, .nil, .nil⟩
  · rintro ⟨q, ⟨hd, L, R⟩⟩ ⟨⟨cst, chd, cls, crs⟩, hc, hq, hhd, hL, hR⟩
    dsimp only at hq hhd hL hR
    subst hq; subst hd
    obtain ⟨a, hg, hRight, hLeft⟩ := hcl ⟨cst, chd, cls, crs⟩ hc (by simp)
    have hact := hM cst chd a hg
    cases hr : a.r
    · have hmem := hLeft hr
      have hR' : MatchH (pushH a.w crs) (R.cons a.w) := matchH_normH (.one a.w crs R hR)
      cases hL with
      | nil =>
        exact ⟨⟨some a.ns, ⟨false, ListBlank.mk [], R.cons a.w⟩⟩,
          by simp only [Machine.step, hact, hr, Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq,
            Cfg.mk.injEq, Tape.write, Tape.move, Tape.mk.injEq, true_and, and_true]; exact ⟨rfl, rfl⟩,
          ⟨a.ns, false, [], pushH a.w crs⟩, hmem, rfl, rfl, .nil, hR'⟩
      | one b hs L' hL' =>
        exact ⟨⟨some a.ns, ⟨b, L', R.cons a.w⟩⟩,
          by simp only [Machine.step, hact, hr, Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq,
            Cfg.mk.injEq, Tape.write, Tape.move, Tape.mk.injEq, true_and, and_true]
             exact ⟨ListBlank.head_cons b L', ListBlank.tail_cons b L'⟩,
          ⟨a.ns, b, hs, pushH a.w crs⟩, hmem, rfl, rfl, hL', hR'⟩
      | rep1 x y hs L' hL' =>
        exact ⟨⟨some a.ns, ⟨x, L'.cons y, R.cons a.w⟩⟩,
          by simp only [Machine.step, hact, hr, Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq,
            Cfg.mk.injEq, Tape.write, Tape.move, Tape.mk.injEq, true_and, and_true]
             exact ⟨ListBlank.head_cons x (L'.cons y), ListBlank.tail_cons x (L'.cons y)⟩,
          ⟨a.ns, x, normH (.one y :: hs), pushH a.w crs⟩, hmem.2, rfl, rfl,
          matchH_normH (.one y hs L' hL'), hR'⟩
      | repS x y hs L' hL' =>
        exact ⟨⟨some a.ns, ⟨x, L'.cons y, R.cons a.w⟩⟩,
          by simp only [Machine.step, hact, hr, Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq,
            Cfg.mk.injEq, Tape.write, Tape.move, Tape.mk.injEq, true_and, and_true]
             exact ⟨ListBlank.head_cons x (L'.cons y), ListBlank.tail_cons x (L'.cons y)⟩,
          ⟨a.ns, x, normH (.one y :: .rep x y :: hs), pushH a.w crs⟩, hmem.1, rfl, rfl,
          matchH_normH (.one y (.rep x y :: hs) L' hL'), hR'⟩
    · have hmem := hRight hr
      have hL' : MatchH (pushH a.w cls) (L.cons a.w) := matchH_normH (.one a.w cls L hL)
      cases hR with
      | nil =>
        exact ⟨⟨some a.ns, ⟨false, L.cons a.w, ListBlank.mk []⟩⟩,
          by simp only [Machine.step, hact, hr, ↓reduceIte, Option.map_some, Option.some.injEq,
            Cfg.mk.injEq, Tape.write, Tape.move, Tape.mk.injEq, true_and]; exact ⟨rfl, rfl⟩,
          ⟨a.ns, false, pushH a.w cls, []⟩, hmem, rfl, rfl, hL', .nil⟩
      | one b hs R' hR' =>
        exact ⟨⟨some a.ns, ⟨b, L.cons a.w, R'⟩⟩,
          by simp only [Machine.step, hact, hr, ↓reduceIte, Option.map_some, Option.some.injEq,
            Cfg.mk.injEq, Tape.write, Tape.move, Tape.mk.injEq, true_and]
             exact ⟨ListBlank.head_cons b R', ListBlank.tail_cons b R'⟩,
          ⟨a.ns, b, pushH a.w cls, hs⟩, hmem, rfl, rfl, hL', hR'⟩
      | rep1 x y hs R' hR' =>
        exact ⟨⟨some a.ns, ⟨x, L.cons a.w, R'.cons y⟩⟩,
          by simp only [Machine.step, hact, hr, ↓reduceIte, Option.map_some, Option.some.injEq,
            Cfg.mk.injEq, Tape.write, Tape.move, Tape.mk.injEq, true_and]
             exact ⟨ListBlank.head_cons x (R'.cons y), ListBlank.tail_cons x (R'.cons y)⟩,
          ⟨a.ns, x, pushH a.w cls, normH (.one y :: hs)⟩, hmem.2, rfl, rfl,
          hL', matchH_normH (.one y hs R' hR')⟩
      | repS x y hs R' hR' =>
        exact ⟨⟨some a.ns, ⟨x, L.cons a.w, R'.cons y⟩⟩,
          by simp only [Machine.step, hact, hr, ↓reduceIte, Option.map_some, Option.some.injEq,
            Cfg.mk.injEq, Tape.write, Tape.move, Tape.mk.injEq, true_and]
             exact ⟨ListBlank.head_cons x (R'.cons y), ListBlank.tail_cons x (R'.cons y)⟩,
          ⟨a.ns, x, pushH a.w cls, normH (.one y :: .rep x y :: hs)⟩, hmem.1, rfl, rfl,
          hL', matchH_normH (.one y (.rep x y :: hs) R' hR')⟩

private lemma nonHalting_sound {m : Table} {M : Machine Bool St} (hM : Matches m M)
    (h : nonHalting m = true) : ¬ M.IsHalting := by
  unfold nonHalting at h
  simp only [Bool.or_eq_true] at h
  rcases h with (((((h | h) | h) | h) | h) | h)
  · exact mask1_sound hM h
  · exact cycleOrTC_sound hM h
  · exact cell2_sound hM h
  · exact cell2_sound hM h
  · exact parityCTL_sound hM h
  · exact backward5_sound hM h

-- Soundness of TNF search + 6th-transition pruning
private def numUnassigned (m : Table) : ℕ :=
  (if m.t00.isNone then 1 else 0) + (if m.t01.isNone then 1 else 0) +
  (if m.t10.isNone then 1 else 0) + (if m.t11.isNone then 1 else 0) +
  (if m.t20.isNone then 1 else 0) + (if m.t21.isNone then 1 else 0)

private lemma set_numUnassigned {m : Table} {st : St} {hd : Bool} {a : Act}
    (hnone : m.get st hd = none) : numUnassigned (m.set st hd a) + 1 = numUnassigned m := by
  cases st <;> cases hd <;> simp [Table.get, Table.set, numUnassigned] at hnone ⊢ <;>
    simp [hnone] <;> omega

private lemma matches_set {m : Table} {M : Machine Bool St} (hM : Matches m M)
    {st : St} {hd : Bool} {a : Act}
    (hact : M st hd = some (some a.ns, Stmt.write a.w (if a.r then .right else .left))) :
    Matches (m.set st hd a) M := by
  intro s b c hc
  cases st <;> cases hd <;> cases s <;> cases b <;>
    simp [Table.set, Table.get] at hc ⊢
  all_goals first | (subst hc; exact hact) | exact hM _ _ _ hc

private lemma all_defined_not_halting {m : Table} {M : Machine Bool St} (hM : Matches m M)
    (h0 : numUnassigned m = 0) : ¬ M.IsHalting := by
  apply Machine.not_isHalting_of_forall_isSome
  intro st hd
  have hne : m.get st hd ≠ none := by
    cases st <;> cases hd <;> simp [numUnassigned, Table.get] at h0 ⊢ <;>
      intro hc <;> simp [hc] at h0
  cases hg : m.get st hd with
  | none => exact absurd hg hne
  | some a => exact ⟨a.ns, Stmt.write a.w (if a.r then .right else .left), hM st hd a hg⟩

private lemma findUnassigned_sound {m : Table} {M : Machine Bool St} (hM : Matches m M) :
    ∀ rem p t rem' p',
      M.multiStep (Machine.init []) t = some p.toCfg →
      findUnassigned m rem p = some (rem', p') →
      1 ≤ rem' ∧ rem' ≤ rem ∧ m.get p'.st p'.hd = none ∧
      M.multiStep (Machine.init []) (t + (rem - rem')) = some p'.toCfg
  | 0, _, _, _, _, _, h => by simp [findUnassigned] at h
  | n + 1, p, t, rem', p', ht, h => by
    unfold findUnassigned at h
    cases hg : m.get p.st p.hd with
    | none =>
      rw [hg] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨by omega, le_rfl, hg, by simpa using ht⟩
    | some a =>
      rw [hg] at h
      cases hs : p.step m with
      | none => rw [hs] at h; simp at h
      | some nxt =>
        rw [hs] at h
        have ht1 : M.multiStep (Machine.init []) (t + 1) = some nxt.toCfg := by
          rw [Machine.multiStep_succ, ht]; exact pos_step_sound hM hs
        obtain ⟨h1, h2, h3, h4⟩ := findUnassigned_sound hM n nxt (t + 1) rem' p' ht1 h
        refine ⟨h1, by omega, h3, ?_⟩
        rwa [show t + 1 + (n - rem') = t + (n + 1 - rem') by omega] at h4

private lemma tnfCheck_sound {M : Machine Bool St} :
    ∀ fuel m rem p t,
      t + rem = 21 →
      numUnassigned m = fuel + 1 →
      Matches m M →
      M.multiStep (Machine.init []) t = some p.toCfg →
      tnfCheck fuel m rem p = true →
      M.HaltsAfter (Machine.init []) 21 ∨ ¬ M.IsHalting
  | 0, m, rem, p, t, hsum, hnum, hM, ht, h => by
    unfold tnfCheck at h
    cases hf : findUnassigned m rem p with
    | none => rw [hf] at h; exact Or.inr (nonHalting_sound hM h)
    | some rp =>
      rcases rp with ⟨rem', p'⟩
      obtain ⟨hge1, hle, hnone, hreach⟩ := findUnassigned_sound hM rem p t rem' p' ht hf
      have htle : t + (rem - rem') ≤ 20 := by omega
      cases hact : M p'.st p'.hd with
      | none =>
        left
        have hnone1 : M.multiStep (Machine.init []) (t + (rem - rem') + 1) = none := by
          rw [Machine.multiStep_succ, hreach]; simp [Pos.toCfg, Machine.step, hact]
        exact Machine.multiStep_eq_none_mono hnone1 (by omega)
      | some qa =>
        rcases qa with ⟨q', stmt⟩
        cases q' with
        | none =>
          left
          have hnone2 : M.multiStep (Machine.init []) (t + (rem - rem') + 2) = none := by
            rw [Machine.multiStep_succ, Machine.multiStep_succ, hreach]
            simp [Pos.toCfg, Machine.step, hact]
          exact Machine.multiStep_eq_none_mono hnone2 (by omega)
        | some ns =>
          right
          rcases stmt with ⟨w, d⟩
          let a : Act := ⟨w, match d with | .right => true | .left => false, ns⟩
          have ha : M p'.st p'.hd = some (some a.ns, Stmt.write a.w (if a.r then .right else .left)) := by
            cases d <;> exact hact
          have hM' := matches_set hM ha
          have h0 : numUnassigned (m.set p'.st p'.hd a) = 0 := by
            have := set_numUnassigned (a := a) hnone; omega
          exact all_defined_not_halting hM' h0
  | fuel + 1, m, rem, p, t, hsum, hnum, hM, ht, h => by
    unfold tnfCheck at h
    cases hf : findUnassigned m rem p with
    | none => rw [hf] at h; exact Or.inr (nonHalting_sound hM h)
    | some rp =>
      rcases rp with ⟨rem', p'⟩
      rw [hf] at h
      obtain ⟨hge1, hle, hnone, hreach⟩ := findUnassigned_sound hM rem p t rem' p' ht hf
      have htle : t + (rem - rem') ≤ 20 := by omega
      cases hact : M p'.st p'.hd with
      | none =>
        left
        have hnone1 : M.multiStep (Machine.init []) (t + (rem - rem') + 1) = none := by
          rw [Machine.multiStep_succ, hreach]; simp [Pos.toCfg, Machine.step, hact]
        exact Machine.multiStep_eq_none_mono hnone1 (by omega)
      | some qa =>
        rcases qa with ⟨q', stmt⟩
        cases q' with
        | none =>
          left
          have hnone2 : M.multiStep (Machine.init []) (t + (rem - rem') + 2) = none := by
            rw [Machine.multiStep_succ, Machine.multiStep_succ, hreach]
            simp [Pos.toCfg, Machine.step, hact]
          exact Machine.multiStep_eq_none_mono hnone2 (by omega)
        | some ns =>
          rcases stmt with ⟨w, d⟩
          let a : Act := ⟨w, match d with | .right => true | .left => false, ns⟩
          have ha : M p'.st p'.hd = some (some a.ns, Stmt.write a.w (if a.r then .right else .left)) := by
            cases d <;> exact hact
          have hM' := matches_set hM ha
          have hnum' : numUnassigned (m.set p'.st p'.hd a) = fuel + 1 := by
            have := set_numUnassigned (a := a) hnone; omega
          have hgo : (match p'.step (m.set p'.st p'.hd a) with
              | none => false
              | some nxt => tnfCheck fuel (m.set p'.st p'.hd a) (rem' - 1) nxt) = true := by
            simp only [Bool.and_eq_true] at h
            rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩, g8⟩, g9⟩, g10⟩, g11⟩, g12⟩
            cases ns <;> cases w <;> cases d <;> assumption
          cases hst : p'.step (m.set p'.st p'.hd a) with
          | none => rw [hst] at hgo; simp at hgo
          | some nxt =>
            rw [hst] at hgo
            have hreach1 : M.multiStep (Machine.init []) (t + (rem - rem') + 1) = some nxt.toCfg := by
              rw [Machine.multiStep_succ, hreach]; exact pos_step_sound hM' hst
            exact tnfCheck_sound fuel (m.set p'.st p'.hd a) (rem' - 1) nxt (t + (rem - rem') + 1)
              (by omega) hnum' hM' hreach1 hgo

-- =============================================================================
-- Normalization & First-step symmetry
-- =============================================================================

private def flipDir : Dir → Dir | .left => .right | .right => .left

private def flipTape (T : Tape Bool) : Tape Bool := ⟨T.head, T.right, T.left⟩

private def flipCfg (c : Cfg Bool St) : Cfg Bool St := ⟨c.q, flipTape c.tape⟩

private def mirrorM (M : Machine Bool St) : Machine Bool St :=
  fun st b => (M st b).map fun ⟨q', s⟩ => ⟨q', Stmt.write s.symbol (flipDir s.dir)⟩

private lemma mirrorM_step (M : Machine Bool St) (c : Cfg Bool St) :
    (mirrorM M).step (flipCfg c) = (M.step c).map flipCfg := by
  rcases c with ⟨q, ⟨hd, L, R⟩⟩
  cases q with
  | none => rfl
  | some st =>
    simp only [Machine.step, mirrorM, flipCfg, flipTape, Option.map_map]
    cases M st hd with
    | none => rfl
    | some qa => rcases qa with ⟨q', ⟨w, d⟩⟩; cases d <;> rfl

private lemma mirrorM_multiStep (M : Machine Bool St) (n : ℕ) :
    (mirrorM M).multiStep (Machine.init []) n = (M.multiStep (Machine.init []) n).map flipCfg := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Machine.multiStep_succ, Machine.multiStep_succ, ih]
    cases M.multiStep (Machine.init []) n with
    | none => rfl
    | some c => exact mirrorM_step M c

private def swap12 : St → St | .s0 => .s0 | .s1 => .s2 | .s2 => .s1

private lemma swap12_invol (s : St) : swap12 (swap12 s) = s := by cases s <;> rfl

private def conjM (M : Machine Bool St) : Machine Bool St :=
  fun st b => (M (swap12 st) b).map fun ⟨q', s⟩ => ⟨q'.map swap12, s⟩

private def conjCfg (c : Cfg Bool St) : Cfg Bool St := ⟨c.q.map swap12, c.tape⟩

private lemma conjM_step (M : Machine Bool St) (c : Cfg Bool St) :
    (conjM M).step (conjCfg c) = (M.step c).map conjCfg := by
  rcases c with ⟨q, T⟩
  cases q with
  | none => rfl
  | some st =>
    simp only [Machine.step, conjM, conjCfg, Option.map_some, swap12_invol, Option.map_map]
    cases M st T.head with
    | none => rfl
    | some qa => rcases qa with ⟨q', ⟨w, d⟩⟩; rfl

private lemma conjM_multiStep (M : Machine Bool St) (n : ℕ) :
    (conjM M).multiStep (Machine.init []) n = (M.multiStep (Machine.init []) n).map conjCfg := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Machine.multiStep_succ, Machine.multiStep_succ, ih]
    cases M.multiStep (Machine.init []) n with
    | none => rfl
    | some c => exact conjM_step M c

private lemma self_loop_not_halting {M : Machine Bool St} {w : Bool} {d : Dir}
    (h00 : M .s0 false = some (some .s0, Stmt.write w d)) : ¬ M.IsHalting := by
  cases d
  · apply not_isHalting_of_inv M (fun c => c.q = some .s0 ∧ c.tape.head = false ∧ c.tape.left = ListBlank.mk [])
    · exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨q, ⟨hd, L, R⟩⟩ ⟨rfl, rfl, rfl⟩
      exact ⟨⟨some .s0, ⟨false, ListBlank.mk [], R.cons w⟩⟩,
        by simp [Machine.step, h00, Tape.write, Tape.move], rfl, rfl, rfl⟩
  · apply not_isHalting_of_inv M (fun c => c.q = some .s0 ∧ c.tape.head = false ∧ c.tape.right = ListBlank.mk [])
    · exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨q, ⟨hd, L, R⟩⟩ ⟨rfl, rfl, rfl⟩
      exact ⟨⟨some .s0, ⟨false, L.cons w, ListBlank.mk []⟩⟩,
        by simp [Machine.step, h00, Tape.write, Tape.move], rfl, rfl, rfl⟩

private lemma ok0 : tnfCheck 4 { t00 := some ⟨false, true, .s1⟩ } 20 ⟨.s1, [], false, []⟩ = true := by
  decide +kernel

private lemma ok1 : tnfCheck 4 { t00 := some ⟨true, true, .s1⟩ } 20 ⟨.s1, [true], false, []⟩ = true := by
  decide +kernel

private lemma bound_right_s1 (M : Machine Bool St) {w : Bool}
    (h00 : M .s0 false = some (some .s1, Stmt.write w .right)) :
    M.HaltsAfter (Machine.init []) 21 ∨ ¬ M.IsHalting := by
  cases w
  · have hM : Matches { t00 := some ⟨false, true, .s1⟩ } M := by
      intro st hd a hg; cases st <;> cases hd <;> simp [Table.get] at hg
      subst hg; exact h00
    have h1 : M.multiStep (Machine.init []) 1 = some (Pos.toCfg ⟨.s1, [], false, []⟩) := by
      have mkFalse : (ListBlank.mk [false] : ListBlank Bool) = ListBlank.mk [] :=
        Quotient.sound' (Or.inr ⟨1, rfl⟩)
      rw [Machine.multiStep_one]
      simp [Machine.init, Machine.step, h00, st_default, Tape.mk₁, Tape.mk₂, Tape.mk', Tape.write, Tape.move, Pos.toCfg, mkFalse]
    exact tnfCheck_sound 4 _ 20 _ 1 rfl rfl hM h1 ok0
  · have hM : Matches { t00 := some ⟨true, true, .s1⟩ } M := by
      intro st hd a hg; cases st <;> cases hd <;> simp [Table.get] at hg
      subst hg; exact h00
    have h1 : M.multiStep (Machine.init []) 1 = some (Pos.toCfg ⟨.s1, [true], false, []⟩) := by
      rw [Machine.multiStep_one]
      simp [Machine.init, Machine.step, h00, st_default, Tape.mk₁, Tape.mk₂, Tape.mk', Tape.write, Tape.move, Pos.toCfg]
    exact tnfCheck_sound 4 _ 20 _ 1 rfl rfl hM h1 ok1

private lemma bound_all (M : Machine Bool St) :
    M.HaltsAfter (Machine.init []) 21 ∨ ¬ M.IsHalting := by
  cases h00 : M .s0 false with
  | none =>
    left
    have h1 : M.multiStep (Machine.init []) 1 = none := by
      rw [Machine.multiStep_one]; simp [Machine.init, Machine.step, h00, st_default, Tape.mk₁, Tape.mk₂, Tape.mk']
    exact Machine.multiStep_eq_none_mono h1 (by omega)
  | some qa =>
    rcases qa with ⟨q', ⟨w, d⟩⟩
    cases q' with
    | none =>
      left
      have h2 : M.multiStep (Machine.init []) 2 = none := by
        rw [Machine.multiStep_succ, Machine.multiStep_one]
        simp [Machine.init, Machine.step, h00, st_default, Tape.mk₁, Tape.mk₂, Tape.mk']
      exact Machine.multiStep_eq_none_mono h2 (by omega)
    | some ns =>
      cases ns with
      | s0 => exact Or.inr (self_loop_not_halting h00)
      | s1 =>
        cases d with
        | right => exact bound_right_s1 M h00
        | left =>
          have hm00 : (mirrorM M) .s0 false = some (some .s1, Stmt.write w .right) := by
            simp [mirrorM, h00, flipDir]
          rcases bound_right_s1 (mirrorM M) hm00 with hH | hNH
          · left; simp only [Machine.HaltsAfter, mirrorM_multiStep, Option.map_eq_none_iff] at hH; exact hH
          · right; intro hI; apply hNH
            rw [Machine.isHalting_iff_exists_haltsAt] at hI ⊢
            obtain ⟨k, hk⟩ := hI; exact ⟨k, by rw [Machine.HaltsAfter, mirrorM_multiStep, hk]; rfl⟩
      | s2 =>
        have hc00 : (conjM M) .s0 false = some (some .s1, Stmt.write w d) := by
          simp [conjM, swap12, h00]
        cases d with
        | right =>
          rcases bound_right_s1 (conjM M) hc00 with hH | hNH
          · left; simp only [Machine.HaltsAfter, conjM_multiStep, Option.map_eq_none_iff] at hH; exact hH
          · right; intro hI; apply hNH
            rw [Machine.isHalting_iff_exists_haltsAt] at hI ⊢
            obtain ⟨k, hk⟩ := hI; exact ⟨k, by rw [Machine.HaltsAfter, conjM_multiStep, hk]; rfl⟩
        | left =>
          have hmc00 : (mirrorM (conjM M)) .s0 false = some (some .s1, Stmt.write w .right) := by
            simp [mirrorM, hc00, flipDir]
          rcases bound_right_s1 (mirrorM (conjM M)) hmc00 with hH | hNH
          · left; simp only [Machine.HaltsAfter, mirrorM_multiStep, conjM_multiStep, Option.map_eq_none_iff] at hH; exact hH
          · right; intro hI; apply hNH
            rw [Machine.isHalting_iff_exists_haltsAt] at hI ⊢
            obtain ⟨k, hk⟩ := hI; exact ⟨k, by rw [Machine.HaltsAfter, mirrorM_multiStep, conjM_multiStep, hk]; rfl⟩

private lemma normalize_cand (C : BusyBeaver.Candidate 3) :
    ∃ M : Machine Bool St, M.IsHalting ∧ M.haltingNumber = C.M.haltingNumber := by
  classical
  let := C.Γ_fintype; let := C.Γ_inhabited
  let := C.Λ_fintype; let := C.Λ_inhabited
  obtain ⟨eΓ0⟩ := Fintype.truncEquivOfCardEq (by simp [C.Γ_card] : Fintype.card C.Γ = Fintype.card Bool)
  obtain ⟨eΛ0⟩ := Fintype.truncEquivOfCardEq (by simp [C.Λ_card, card_st] : Fintype.card C.Λ = Fintype.card St)
  let eΓ : C.Γ ≃ Bool := eΓ0.trans (Equiv.swap (eΓ0 default) false)
  let eΛ : C.Λ ≃ St := eΛ0.trans (Equiv.swap (eΛ0 default) .s0)
  have hΓ0 : eΓ default = false := by simp [eΓ]
  have hΛ0 : eΛ default = .s0 := by simp [eΛ]
  let mapLB (l : ListBlank C.Γ) : ListBlank Bool :=
    l.liftOn (fun xs => ListBlank.mk (xs.map eΓ)) (by
      rintro a b ⟨i, rfl⟩
      exact Quotient.sound' (Or.inl ⟨i, by simp [List.map_replicate, hΓ0]⟩))
  have mapLB_head (l : ListBlank C.Γ) : (mapLB l).head = eΓ l.head := by
    refine Quotient.inductionOn' l fun xs => ?_
    cases xs
    · exact hΓ0.symm
    · rfl
  have mapLB_tail (l : ListBlank C.Γ) : (mapLB l).tail = mapLB l.tail := by
    refine Quotient.inductionOn' l fun xs => ?_
    cases xs <;> rfl
  have mapLB_cons (a : C.Γ) (l : ListBlank C.Γ) : (mapLB l).cons (eΓ a) = mapLB (l.cons a) := by
    refine Quotient.inductionOn' l fun xs => rfl
  let mapCfg (c : Cfg C.Γ C.Λ) : Cfg Bool St :=
    ⟨c.q.map eΛ, ⟨eΓ c.tape.head, mapLB c.tape.left, mapLB c.tape.right⟩⟩
  let M : Machine Bool St := fun st b =>
    (C.M (eΛ.symm st) (eΓ.symm b)).map fun ⟨q', s⟩ =>
      ⟨q'.map eΛ, Stmt.write (eΓ s.symbol) s.dir⟩
  have hstep (c : Cfg C.Γ C.Λ) : M.step (mapCfg c) = (C.M.step c).map mapCfg := by
    rcases c with ⟨q, ⟨hd, L, R⟩⟩
    cases q with
    | none => rfl
    | some st =>
      simp only [Machine.step, M, mapCfg, Option.map_some, Equiv.symm_apply_apply, Option.map_map]
      cases C.M st hd with
      | none => rfl
      | some qa =>
        rcases qa with ⟨q', ⟨w, d⟩⟩
        cases d <;> simp [Tape.write, Tape.move, mapLB_head, mapLB_tail, mapLB_cons]
  have hms (n : ℕ) : M.multiStep (Machine.init []) n = (C.M.multiStep (Machine.init []) n).map mapCfg := by
    induction n with
    | zero => simp [Machine.init, mapCfg, hΛ0, hΓ0, st_default, Tape.mk₁, Tape.mk₂, Tape.mk', mapLB]; rfl
    | succ n ih =>
      rw [Machine.multiStep_succ, Machine.multiStep_succ, ih]
      cases C.M.multiStep (Machine.init []) n with
      | none => rfl
      | some c => exact hstep c
  have hH (k : ℕ) : M.HaltsAfter (Machine.init []) k ↔ C.M.HaltsAfter (Machine.init []) k := by
    rw [Machine.HaltsAfter, Machine.HaltsAfter, hms, Option.map_eq_none_iff]
  refine ⟨M, ?_, ?_⟩
  · rw [Machine.isHalting_iff_exists_haltsAt]
    obtain ⟨k, hk⟩ := (Machine.isHalting_iff_exists_haltsAt _).mp C.M_isHalting
    exact ⟨k, (hH k).mpr hk⟩
  · simp [Machine.haltingNumber, hH]

end BB3Bound

theorem OMA.solution : OMA.R_BusyBeaver_BB_3_R1.H2 := by
  intro C k hk
  obtain ⟨M, hM, hEq⟩ := BB3Bound.normalize_cand C
  rcases BB3Bound.bound_all M with hH | hNH
  · have hle : M.haltingNumber ≤ (21 : ℕ) := sInf_le ⟨21, hH, rfl⟩
    rw [hEq, hk] at hle
    exact_mod_cast hle
  · exact (hNH hM).elim
