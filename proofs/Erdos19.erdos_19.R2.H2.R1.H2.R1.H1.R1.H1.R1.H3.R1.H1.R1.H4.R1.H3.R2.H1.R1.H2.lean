import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R2_H1_R1

-- Reused by lts-wiki: OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R2_H1_R1.H2 states the same proposition as OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2,
-- solved in proofs/Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H3.R1.H1.R1.H2.lean (LTS 94e2497). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/94e24970f23ea3dd51eaf0be3196f2c03c2e599f/proofs/Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H3.R1.H1.R1.H2.lean (via LTS Wiki)

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H3.R1.H1.R1.H2`

Closes all 5 hard support-size profiles (`prof ∈ hardProfs5`, 166 `(s_c, v_c)` configs)
for `n = 13, χ'(L₃) = 6, |W| = 12` via exact per-vertex `V10` tracking (`hard5_ok : decide +kernel`)
and its soundness proof using the matching-matroid lex-maximizer from `E19N13H3H1Shared`.
-/

namespace E19N13H3H1Hard


private abbrev minCost6 (s : ℕ) : ℕ :=
  match s with
  | 3 => 2 | 4 => 5 | 5 => 9 | 6 => 4 | 7 => 7
  | 8 => 10 | 9 => 6 | 10 => 9 | 11 => 12 | 12 => 8
  | _ => 99

private abbrev minHb6 (s : ℕ) : ℕ :=
  match s with
  | 3 => 2 | 4 => 6 | 5 => 10 | 6 => 4 | 7 => 8
  | 8 => 12 | 9 => 6 | 10 => 10 | 11 => 14 | 12 => 8
  | _ => 99

private abbrev minSharp6 (s : ℕ) : ℕ :=
  match s with
  | 3 => 3 | 4 => 6 | 5 => 10 | 6 => 6 | 7 => 9
  | 8 => 12 | 9 => 9 | 10 => 12 | 11 => 15 | 12 => 12
  | _ => 99

private abbrev maxVc6 (s : ℕ) : ℕ :=
  match s with
  | 3 => 1 | 4 => 0 | 5 => 0 | 6 => 6 | 7 => 3
  | 8 => 3 | 9 => 9 | 10 => 6 | 11 => 6 | 12 => 12
  | _ => 0

private abbrev maxV10Both (prof : List ℕ) : ℕ :=
  let lb1 := (prof.map minHb6).sum
  let lb2 := (prof.map minSharp6).sum
  let hCap := Nat.min 12 (prof.map maxVc6).sum
  let sSum := prof.sum
  (List.range (hCap + 1)).foldl (fun best h =>
    if lb1 ≤ h + (12 - h) * (11 - h) / 2 &&
       lb2 ≤ 2 * h + (12 - h) * (11 - h) / 2 &&
       4 * h + sSum ≤ 60 then h else best) 0

private def insDesc (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if y ≤ x then x :: y :: ys else y :: insDesc x ys

private abbrev sortNatDesc (l : List ℕ) : List ℕ :=
  l.foldl (fun acc x => insDesc x acc) []

private abbrev hardProfs5 : List (List ℕ) :=
  [[6, 6, 6, 6, 3, 3], [7, 6, 6, 6, 3, 3], [9, 6, 6, 6, 3, 3], [6, 6, 6, 6, 4, 3], [6, 6, 6, 6, 6, 3]]

/- ============================================================================
   SECTION 1: PURE COMPUTABLE `Bool` PER-`v_c` CHECKER (BEFORE `Classical`)
   ============================================================================ -/

private def insertDedup {α : Type} [BEq α] (x : α) (xs : List α) : List α :=
  if xs.elem x then xs else x :: xs

private def top2Sum (ds : List ℕ) : ℕ :=
  let p := ds.foldl (fun (ab : ℕ × ℕ) d =>
    if ab.1 ≤ d then (d, ab.1) else if ab.2 ≤ d then (ab.1, d) else ab) (0, 0)
  p.1 + p.2

private def pairOk (n q : ℕ) (ds : List ℕ) : Bool :=
  if ds.length < 2 then true else top2Sum ds + q ≤ n

private def repNat (x : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => x :: repNat x k

private abbrev OneSt := ℕ × ℕ × ℕ × List ℕ

private def subsetsLe {α : Type} : List α → ℕ → List (List α)
  | [], _ => [[]]
  | _, 0 => [[]]
  | x :: xs, k + 1 =>
      subsetsLe xs (k + 1) ++ (subsetsLe xs k).map (fun l => x :: l)

private def insAsc (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insAsc x ys

private def sortNatAsc (l : List ℕ) : List ℕ :=
  l.foldl (fun acc x => insAsc x acc) []

private def canonVm (vs : List ℕ) (vm : List ℕ) : List ℕ :=
  match vs with
  | [] => []
  | cnt :: rest =>
      sortNatAsc (vm.take cnt) ++ canonVm rest (vm.drop cnt)

private def mkBlkList (vs : List ℕ) (c : ℕ) : List ℕ :=
  match vs with
  | [] => []
  | cnt :: rest => repNat c cnt ++ mkBlkList rest (c + 1)

private def incVm (vm : List ℕ) (idxs : List ℕ) : List ℕ :=
  (List.range vm.length).map (fun i =>
    vm.getD i 0 + (if idxs.elem i then 1 else 0))

private def oneStepAct (order vs blk : List ℕ) (s0Max c mode mMax : ℕ) (noV9 : Bool)
    (st : OneSt) (clAct s1Act s2Act : ℕ) : Option (List OneSt) :=
  let (cl, s1l, s2l, vm) := st
  let s := order.getD c 3
  let n := 13 - s
  let duC := (12 - c) - s
  let dLo := 8 - s
  let h := vm.length
  let buckets := (List.range h).foldl (fun (tri : List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ)) i =>
    let bi := blk.getD i 0
    if bi == c then tri
    else
      let availBefore := (List.range c).foldl (fun acc j => if bi != j then acc + 1 else acc) 0
      let mi := vm.getD i 0
      let hits := availBefore - mi
      if 10 - hits ≤ 6 then tri
      else
        let bonus := if order.getD bi 0 ≤ s + 2 then 1 else 0
        let degI := (10 - hits) + bonus - s
        if mi ≥ 2 then ((i, degI) :: tri.1, tri.2.1, tri.2.2)
        else if mi == 1 then (tri.1, (i, degI) :: tri.2.1, tri.2.2)
        else (tri.1, tri.2.1, (i, degI) :: tri.2.2)) ([], [], [])
  let cV10 := buckets.1
  let s1V10 := buckets.2.1
  let s2V10 := buckets.2.2
  let ctot := 1 + clAct + cV10.length
  let dC0 := if clAct > 0 then Nat.min duC dLo else duC
  let dCmin := cV10.foldl (fun acc p => Nat.min acc p.2) dC0
  if ctot > dCmin then none
  else
    let s2Use := if c ≤ 4 then s2V10 else []
    let dMinUnm := (s1V10 ++ s2Use).foldl (fun acc p => Nat.min acc p.2) dLo
    let totUb :=
      if c == 0 then
        if s == 4 || s == 3 then 1
        else if s == 9 then (if s0Max == 9 && vs.getD c 0 < h then 0 else 2)
        else if s == 7 then 2
        else if s == 6 then 1
        else 3
      else if c == 1 && s == 6 then 1
      else if dMinUnm ≥ 1 then
        Nat.min (n - 2) (if n < 2 * dMinUnm + 2 then 1 else n - 2 * dMinUnm)
      else n - 2
    let clStay := if noV9 then cl - clAct else cl
    let s1Stay := if noV9 then s1l - s1Act else s1l
    let s2Stay := if noV9 then s2l - s2Act else s2l
    let s3lCap := mMax - (cl + s1l + s2l)
    let hvCnt := (vm.filter (fun m => m == 2)).length
    let k46c4 := c == 4 && s == 3 && order.getD 5 99 ≤ 5
    let finish (m1 m2 : List (ℕ × ℕ)) (q1l : ℕ) (qAll : ℕ) (dsAll : List ℕ) (acc : List OneSt) : List OneSt :=
      let vm1 := incVm vm (m1.map Prod.fst)
      let vm2 := canonVm vs (incVm vm1 (m2.map Prod.fst))
      if c ≥ 4 then
        let ns1 := if noV9 then s1Stay else s1l - q1l
        insertDedup (clStay + q1l, ns1, 0, vm2) acc
      else
        let rem2 := totUb - qAll
        (List.range (Nat.min s2Act rem2 + 1)).foldl (fun a4 q2l =>
          let dsF := dsAll ++ repNat dLo q2l
          if !pairOk n (qAll + q2l) dsF then a4
          else
            let q3l := if c ≤ 2 then Nat.min s3lCap (rem2 - q2l) else 0
            let ns1 := (if noV9 then s1Stay else s1l - q1l) + q2l
            let ns2 := (if noV9 then s2Stay else s2l - q2l) + q3l
            insertDedup (clStay + q1l, ns1, ns2, vm2) a4) acc
    if mode == 0 then
      let pS1H := ctot + s1V10.length
      (subsetsLe s1V10 totUb).foldl (fun accOpt m1 =>
        match accOpt with
        | none => none
        | some acc1 =>
          let q1H := m1.length
          if m1.any (fun p => p.2 + q1H > pS1H) then some acc1
          else if c == 5 && s == 3 && q1H ≥ 2 && s1V10.length < 6 then some acc1
          else
            let dsH := m1.map Prod.snd
            if !pairOk n q1H dsH then some acc1
            else if hvCnt + q1H > 1 then none
            else
              let pS2H := pS1H + s2Use.length
              let acc2 := (subsetsLe s2Use (totUb - q1H)).foldl (fun a2 m2 =>
                let qH := q1H + m2.length
                if m2.any (fun p => p.2 + qH > pS2H) then a2
                else if k46c4 && m2.length ≥ 2 && s2Use.length < 6 then a2
                else
                  let ds12 := dsH ++ m2.map Prod.snd
                  if !pairOk n qH ds12 then a2
                  else
                    let pS1l := pS2H + s1Act
                    (List.range (Nat.min s1Act (totUb - qH) + 1)).foldl (fun a3 q1l =>
                      let q1 := qH + q1l
                      if q1l ≥ 1 && dLo + q1 > pS1l then a3
                      else
                        let ds123 := ds12 ++ repNat dLo q1l
                        if !pairOk n q1 ds123 then a3
                        else finish m1 m2 q1l q1 ds123 a3) a2) acc1
              some acc2) (some [])
    else if mode == 1 then
      let pS1H := ctot + s1V10.length
      (subsetsLe s1V10 totUb).foldl (fun accOpt m1 =>
        match accOpt with
        | none => none
        | some acc1 =>
          let q1H := m1.length
          if m1.any (fun p => p.2 + q1H > pS1H) then some acc1
          else if c == 5 && s == 3 && q1H ≥ 2 && s1V10.length < 6 then some acc1
          else
            let dsH := m1.map Prod.snd
            if !pairOk n q1H dsH then some acc1
            else if hvCnt + q1H > 1 then none
            else
              let pS1l := pS1H + s1Act
              let acc2 := (List.range (Nat.min s1Act (totUb - q1H) + 1)).foldl (fun a2 q1l =>
                let q1 := q1H + q1l
                if q1l ≥ 1 && dLo + q1 > pS1l then a2
                else
                  let ds1 := dsH ++ repNat dLo q1l
                  if !pairOk n q1 ds1 then a2
                  else
                    let pS2H := pS1l + s2Use.length
                    (subsetsLe s2Use (totUb - q1)).foldl (fun a3 m2 =>
                      let qH := q1 + m2.length
                      if m2.any (fun p => p.2 + qH > pS2H) then a3
                      else if k46c4 && m2.length ≥ 2 && s2Use.length < 6 then a3
                      else
                        let ds12 := ds1 ++ m2.map Prod.snd
                        if !pairOk n qH ds12 then a3
                        else finish m1 m2 q1l qH ds12 a3) a2) acc1
              some acc2) (some [])
    else
      let pS1l := ctot + s1Act
      (List.range (Nat.min s1Act totUb + 1)).foldl (fun accOpt q1l =>
        match accOpt with
        | none => none
        | some acc1 =>
          if q1l ≥ 1 && dLo + q1l > pS1l then some acc1
          else
            let ds0 := repNat dLo q1l
            if !pairOk n q1l ds0 then some acc1
            else
              let pS1H := pS1l + s1V10.length
              (subsetsLe s1V10 (totUb - q1l)).foldl (fun accOpt2 m1 =>
                match accOpt2 with
                | none => none
                | some acc2 =>
                  let q1H := m1.length
                  let q1 := q1l + q1H
                  if m1.any (fun p => p.2 + q1 > pS1H) then some acc2
                  else if c == 5 && s == 3 && q1H ≥ 2 && s1V10.length < 6 then some acc2
                  else
                    let ds1 := ds0 ++ m1.map Prod.snd
                    if !pairOk n q1 ds1 then some acc2
                    else if hvCnt + q1H > 1 then none
                    else
                      let pS2H := pS1H + s2Use.length
                      let acc3 := (subsetsLe s2Use (totUb - q1)).foldl (fun a3 m2 =>
                        let qH := q1 + m2.length
                        if m2.any (fun p => p.2 + qH > pS2H) then a3
                        else if k46c4 && m2.length ≥ 2 && s2Use.length < 6 then a3
                        else
                          let ds12 := ds1 ++ m2.map Prod.snd
                          if !pairOk n qH ds12 then a3
                          else finish m1 m2 q1l qH ds12 a3) acc2
                      some acc3) (some acc1)) (some [])

private def oneStepSt (order vs blk : List ℕ) (s0Max c mode mMax : ℕ) (noV9 : Bool) (st : OneSt) : Option (List OneSt) :=
  let (cl, s1l, s2l, _) := st
  if !noV9 then
    oneStepAct order vs blk s0Max c mode mMax false st cl s1l s2l
  else
    let clOpts := if c == 5 then [cl] else List.range (cl + 1)
    let s1Opts := if c == 5 then [0] else List.range (s1l + 1)
    let s2Opts := if c ≥ 4 then [0] else List.range (s2l + 1)
    clOpts.foldl (fun a1 clA =>
      s1Opts.foldl (fun a2 s1A =>
        s2Opts.foldl (fun a3 s2A =>
          match a3 with
          | none => none
          | some acc =>
            match oneStepAct order vs blk s0Max c mode mMax true st clA s1A s2A with
            | none => none
            | some nxt => some (nxt.foldl (fun a x => insertDedup x a) acc)) a2) a1) (some [])

private def stHash (st : OneSt) : ℕ :=
  let (cl, s1l, s2l, vm) := st
  cl + 13 * s1l + 169 * s2l + 37 * vm.foldl (fun a x => a * 3 + x) 0

private inductive BitTrie (α : Type)
  | empty : BitTrie α
  | leaf (xs : List α) : BitTrie α
  | node (l r : BitTrie α) : BitTrie α

private def BitTrie.insert : ℕ → ℕ → OneSt → BitTrie OneSt → BitTrie OneSt
  | 0, _, x, .empty => .leaf [x]
  | 0, _, x, .leaf xs => .leaf (insertDedup x xs)
  | 0, _, _, .node l r => .node l r
  | d + 1, k, x, .empty =>
      if k % 2 == 0 then .node (.insert d (k / 2) x .empty) .empty
      else .node .empty (.insert d (k / 2) x .empty)
  | _ + 1, _, _, .leaf xs => .leaf xs
  | d + 1, k, x, .node l r =>
      if k % 2 == 0 then .node (.insert d (k / 2) x l) r
      else .node l (.insert d (k / 2) x r)

private def BitTrie.ofList (xs : List OneSt) : BitTrie OneSt :=
  xs.foldl (fun t x => t.insert 7 (stHash x) x) .empty

private def BitTrie.foldOpt (f : OneSt → Option (List OneSt)) : BitTrie OneSt → BitTrie OneSt → Option (BitTrie OneSt)
  | .empty, acc => some acc
  | .leaf xs, acc =>
      xs.foldl (fun (accOpt : Option (BitTrie OneSt)) st =>
        match accOpt with
        | none => none
        | some t =>
          match f st with
          | none => none
          | some nxt => some (nxt.foldl (fun (t' : BitTrie OneSt) x => t'.insert 7 (stHash x) x) t)) (some acc)
  | .node l r, acc =>
      match l.foldOpt f acc with
      | none => none
      | some acc1 => r.foldOpt f acc1

private def BitTrie.allSome (f : OneSt → Option (List OneSt)) : BitTrie OneSt → Bool
  | .empty => true
  | .leaf xs => xs.all (fun st => (f st).isSome)
  | .node l r => l.allSome f && r.allSome f

private def runOneLoop (order vs blk : List ℕ) (s0Max mMax : ℕ) (noV9 : Bool) (modes : List ℕ) :
    ℕ → ℕ → BitTrie OneSt → Bool
  | 0, _, _ => true
  | 1, c, states =>
      states.allSome (oneStepSt order vs blk s0Max c (modes.getD c 0) mMax noV9)
  | rem + 2, c, states =>
      match states.foldOpt (oneStepSt order vs blk s0Max c (modes.getD c 0) mMax noV9) .empty with
      | none => false
      | some nxt => runOneLoop order vs blk s0Max mMax noV9 modes (rem + 1) (c + 1) nxt

private def runOne (order vs : List ℕ) (s0Max mMax : ℕ) (noV9 : Bool) (modes : List ℕ) : Bool :=
  let h := vs.sum
  runOneLoop order vs (mkBlkList vs 0) s0Max mMax noV9 modes 6 0 (BitTrie.ofList [(0, 0, 0, repNat 0 h)])

private def insSvDesc (x : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [x]
  | y :: ys => if y.1 < x.1 || (y.1 == x.1 && y.2 < x.2) then x :: y :: ys else y :: insSvDesc x ys

private def sortSvDesc (l : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  l.foldl (fun acc x => insSvDesc x acc) []

private def insSvAscV (x : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [x]
  | y :: ys => if y.1 < x.1 || (y.1 == x.1 && x.2 < y.2) then x :: y :: ys else y :: insSvAscV x ys

private def sortSvAscV (l : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  l.foldl (fun acc x => insSvAscV x acc) []

private def svSixKey (p : ℕ × ℕ) : ℕ := if p.1 == 6 then 0 else 1

private def insSvSixFirst (x : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [x]
  | y :: ys =>
      let kx := svSixKey x; let ky := svSixKey y
      if kx < ky || (kx == ky && (y.1 < x.1 || (y.1 == x.1 && x.2 < y.2))) then x :: y :: ys
      else y :: insSvSixFirst x ys

private def sortSvSixFirst (l : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  l.foldl (fun acc x => insSvSixFirst x acc) []

private def swap23 {α : Type} : List α → List α
  | [a, b, c, d, e, f] => [a, b, d, c, e, f]
  | l => l

private def genSvRec : List ℕ → ℕ → List (ℕ × ℕ) → List (List (ℕ × ℕ))
  | [], _, cur => [sortSvDesc cur]
  | sc :: rest, remH, cur =>
      (List.range (Nat.min remH (maxVc6 sc) + 1)).foldl (fun res v =>
        (genSvRec rest (remH - v) ((sc, v) :: cur)).foldl (fun a x => insertDedup x a) res) []

private def hardSvPass (prof : List ℕ) (sv : List (ℕ × ℕ)) : Bool :=
  let s0 := prof.headD 0
  let c1 := sortSvAscV sv
  let c2 := sortSvDesc sv
  let c5 := swap23 (sortSvSixFirst sv)
  if prof == [6, 6, 6, 6, 6, 3] then
    let h := (sv.map Prod.snd).sum
    let mMax := (60 - 4 * h - prof.sum) / 3
    let sp1 : List (ℕ × ℕ) := [(6, 0), (6, 0), (6, 2), (6, 1), (6, 0), (3, 1)]
    let ok0 := runOne (c1.map Prod.fst) (c1.map Prod.snd) s0 mMax true [0, 0, 0, 0, 0, 0]
    let ok1 := runOne (c1.map Prod.fst) (c1.map Prod.snd) s0 mMax true [1, 1, 1, 1, 1, 1]
    let ok2 := runOne (c2.map Prod.fst) (c2.map Prod.snd) s0 mMax true [1, 1, 1, 1, 1, 1]
    let ok3 := runOne (c2.map Prod.fst) (c2.map Prod.snd) s0 mMax true [0, 0, 2, 2, 0, 0]
    let ok4 := (sv == [(6, 2), (6, 1), (6, 0), (6, 0), (6, 0), (3, 1)]) &&
      runOne (sp1.map Prod.fst) (sp1.map Prod.snd) s0 mMax true [0, 0, 0, 2, 0, 0]
    ok0 || ok1 || ok2 || ok3 || ok4
  else
    let m0 := [0, 0, 0, 0, 0, 0]
    let m1 := [1, 1, 1, 1, 1, 1]
    runOne (c1.map Prod.fst) (c1.map Prod.snd) s0 12 false m0 ||
    runOne (c2.map Prod.fst) (c2.map Prod.snd) s0 12 false m0 ||
    runOne (c5.map Prod.fst) (c5.map Prod.snd) s0 12 false m0 ||
    runOne (c1.map Prod.fst) (c1.map Prod.snd) s0 12 false m1 ||
    runOne (c2.map Prod.fst) (c2.map Prod.snd) s0 12 false m1

private lemma list_all_split_at {α : Type} (l : List α) (p : α → Bool) (a b : ℕ)
    (h1 : ((l.drop a).take b).all p = true)
    (h2 : (l.drop (a + b)).all p = true) : (l.drop a).all p = true := by
  rw [← List.take_append_drop b (l.drop a), List.all_append, h1, List.drop_drop, h2]; rfl

private lemma hard5_ok_p0_0 : (((genSvRec [6, 6, 6, 6, 3, 3] (maxV10Both [6, 6, 6, 6, 3, 3]) []).drop 0).take 10).all (hardSvPass [6, 6, 6, 6, 3, 3]) = true := by decide +kernel
private lemma hard5_ok_p0_1 : (((genSvRec [6, 6, 6, 6, 3, 3] (maxV10Both [6, 6, 6, 6, 3, 3]) []).drop 10).take 10).all (hardSvPass [6, 6, 6, 6, 3, 3]) = true := by decide +kernel
private lemma hard5_ok_p0_2 : (((genSvRec [6, 6, 6, 6, 3, 3] (maxV10Both [6, 6, 6, 6, 3, 3]) []).drop 20).take 10).all (hardSvPass [6, 6, 6, 6, 3, 3]) = true := by decide +kernel
private lemma hard5_ok_p0_3 : ((genSvRec [6, 6, 6, 6, 3, 3] (maxV10Both [6, 6, 6, 6, 3, 3]) []).drop 30).all (hardSvPass [6, 6, 6, 6, 3, 3]) = true := by decide +kernel

private lemma hard5_ok_p1_0 : (((genSvRec [7, 6, 6, 6, 3, 3] (maxV10Both [7, 6, 6, 6, 3, 3]) []).drop 0).take 9).all (hardSvPass [7, 6, 6, 6, 3, 3]) = true := by decide +kernel
private lemma hard5_ok_p1_1 : (((genSvRec [7, 6, 6, 6, 3, 3] (maxV10Both [7, 6, 6, 6, 3, 3]) []).drop 9).take 9).all (hardSvPass [7, 6, 6, 6, 3, 3]) = true := by decide +kernel
private lemma hard5_ok_p1_2 : (((genSvRec [7, 6, 6, 6, 3, 3] (maxV10Both [7, 6, 6, 6, 3, 3]) []).drop 18).take 9).all (hardSvPass [7, 6, 6, 6, 3, 3]) = true := by decide +kernel
private lemma hard5_ok_p1_3 : (((genSvRec [7, 6, 6, 6, 3, 3] (maxV10Both [7, 6, 6, 6, 3, 3]) []).drop 27).take 9).all (hardSvPass [7, 6, 6, 6, 3, 3]) = true := by decide +kernel
private lemma hard5_ok_p1_4 : ((genSvRec [7, 6, 6, 6, 3, 3] (maxV10Both [7, 6, 6, 6, 3, 3]) []).drop 36).all (hardSvPass [7, 6, 6, 6, 3, 3]) = true := by decide +kernel

private lemma hard5_ok_p2_0 : (((genSvRec [9, 6, 6, 6, 3, 3] (maxV10Both [9, 6, 6, 6, 3, 3]) []).drop 0).take 16).all (hardSvPass [9, 6, 6, 6, 3, 3]) = true := by decide +kernel
private lemma hard5_ok_p2_1 : (((genSvRec [9, 6, 6, 6, 3, 3] (maxV10Both [9, 6, 6, 6, 3, 3]) []).drop 16).take 16).all (hardSvPass [9, 6, 6, 6, 3, 3]) = true := by decide +kernel
private lemma hard5_ok_p2_2 : ((genSvRec [9, 6, 6, 6, 3, 3] (maxV10Both [9, 6, 6, 6, 3, 3]) []).drop 32).all (hardSvPass [9, 6, 6, 6, 3, 3]) = true := by decide +kernel

private lemma hard5_ok_p3 : (genSvRec [6, 6, 6, 6, 4, 3] (maxV10Both [6, 6, 6, 6, 4, 3]) []).all (hardSvPass [6, 6, 6, 6, 4, 3]) = true := by decide +kernel

private lemma hard5_ok_p4_0 : (((genSvRec [6, 6, 6, 6, 6, 3] (maxV10Both [6, 6, 6, 6, 6, 3]) []).drop 0).take 5).all (hardSvPass [6, 6, 6, 6, 6, 3]) = true := by decide +kernel
private lemma hard5_ok_p4_1 : (((genSvRec [6, 6, 6, 6, 6, 3] (maxV10Both [6, 6, 6, 6, 6, 3]) []).drop 5).take 5).all (hardSvPass [6, 6, 6, 6, 6, 3]) = true := by decide +kernel
private lemma hard5_ok_p4_2 : (((genSvRec [6, 6, 6, 6, 6, 3] (maxV10Both [6, 6, 6, 6, 6, 3]) []).drop 10).take 5).all (hardSvPass [6, 6, 6, 6, 6, 3]) = true := by decide +kernel
private lemma hard5_ok_p4_3 : ((genSvRec [6, 6, 6, 6, 6, 3] (maxV10Both [6, 6, 6, 6, 6, 3]) []).drop 15).all (hardSvPass [6, 6, 6, 6, 6, 3]) = true := by decide +kernel

private lemma hard5_ok :
    hardProfs5.all (fun p => (genSvRec p (maxV10Both p) []).all (hardSvPass p)) = true := by
  have hp0 : (genSvRec [6, 6, 6, 6, 3, 3] (maxV10Both [6, 6, 6, 6, 3, 3]) []).all (hardSvPass [6, 6, 6, 6, 3, 3]) = true :=
    list_all_split_at _ _ 0 10 hard5_ok_p0_0 (list_all_split_at _ _ 10 10 hard5_ok_p0_1 (list_all_split_at _ _ 20 10 hard5_ok_p0_2 hard5_ok_p0_3))
  have hp1 : (genSvRec [7, 6, 6, 6, 3, 3] (maxV10Both [7, 6, 6, 6, 3, 3]) []).all (hardSvPass [7, 6, 6, 6, 3, 3]) = true :=
    list_all_split_at _ _ 0 9 hard5_ok_p1_0 (list_all_split_at _ _ 9 9 hard5_ok_p1_1 (list_all_split_at _ _ 18 9 hard5_ok_p1_2 (list_all_split_at _ _ 27 9 hard5_ok_p1_3 hard5_ok_p1_4)))
  have hp2 : (genSvRec [9, 6, 6, 6, 3, 3] (maxV10Both [9, 6, 6, 6, 3, 3]) []).all (hardSvPass [9, 6, 6, 6, 3, 3]) = true :=
    list_all_split_at _ _ 0 16 hard5_ok_p2_0 (list_all_split_at _ _ 16 16 hard5_ok_p2_1 hard5_ok_p2_2)
  have hp4 : (genSvRec [6, 6, 6, 6, 6, 3] (maxV10Both [6, 6, 6, 6, 6, 3]) []).all (hardSvPass [6, 6, 6, 6, 6, 3]) = true :=
    list_all_split_at _ _ 0 5 hard5_ok_p4_0 (list_all_split_at _ _ 5 5 hard5_ok_p4_1 (list_all_split_at _ _ 10 5 hard5_ok_p4_2 hard5_ok_p4_3))
  dsimp only [hardProfs5]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨hp0, hp1, hp2, hard5_ok_p3, hp4⟩

private lemma mem_insertDedup {α : Type} [BEq α] [LawfulBEq α] (x y : α) (xs : List α) :
    x ∈ insertDedup y xs ↔ x = y ∨ x ∈ xs := by
  dsimp only [insertDedup]
  split_ifs with h
  · have hy : y ∈ xs := List.mem_of_elem_eq_true h
    exact ⟨Or.inr, fun h1 => h1.elim (· ▸ hy) id⟩
  · simp

private lemma foldl_insertDedup_mem {α : Type} [BEq α] [LawfulBEq α]
    (l acc : List α) (x : α) :
    x ∈ l.foldl (fun a y => insertDedup y a) acc ↔ x ∈ acc ∨ x ∈ l := by
  induction l generalizing acc with
  | nil => simp
  | cons y ys ih =>
      simp only [List.foldl_cons, List.mem_cons]
      rw [ih, mem_insertDedup]
      exact ⟨fun h => h.elim (fun h1 => h1.elim (Or.inr ∘ Or.inl) Or.inl) (Or.inr ∘ Or.inr),
        fun h => h.elim (Or.inl ∘ Or.inr) (fun h1 => h1.elim (Or.inl ∘ Or.inl) Or.inr)⟩

private lemma foldl_opt_spec_gen {α β : Type} {step : Option (List α) → β → Option (List α)}
    {l : List β} {acc res : List α}
    (hres : l.foldl step (some acc) = some res)
    (hnone : ∀ b, step none b = none)
    (hmono : ∀ a b a', step (some a) b = some a' → ∀ x ∈ a, x ∈ a') :
    (∀ x ∈ acc, x ∈ res) ∧ (∀ b ∈ l, ∃ a a', step (some a) b = some a' ∧ ∀ x ∈ a', x ∈ res) := by
  have hfold_none : ∀ (xs : List β), xs.foldl step none = none := by
    intro xs; induction xs with | nil => rfl | cons y ys ih => simp only [List.foldl_cons, hnone]; exact ih
  induction l generalizing acc with
  | nil =>
      simp only [List.foldl_nil, Option.some.injEq] at hres; subst hres
      exact ⟨fun _ h => h, fun _ h => by cases h⟩
  | cons y ys ih =>
      simp only [List.foldl_cons] at hres
      cases hg : step (some acc) y with
      | none => rw [hg, hfold_none] at hres; cases hres
      | some a1 =>
          rw [hg] at hres
          obtain ⟨h1, h2⟩ := ih (acc := a1) hres
          refine ⟨fun x hx => h1 x (hmono acc y a1 hg x hx), fun b hb => ?_⟩
          rcases List.mem_cons.mp hb with rfl | hys
          · exact ⟨acc, a1, hg, h1⟩
          · exact h2 b hys

private lemma foldl3_opt_spec_one
    (l1 l2 l3 : List ℕ) (f : ℕ → ℕ → ℕ → Option (List OneSt)) (res : List OneSt)
    (hres : l1.foldl (fun (a1 : Option (List OneSt)) x1 =>
      l2.foldl (fun (a2 : Option (List OneSt)) x2 =>
        l3.foldl (fun (a3 : Option (List OneSt)) x3 =>
          match a3 with
          | none => none
          | some acc =>
            match f x1 x2 x3 with
            | none => none
            | some nxt => some (nxt.foldl (fun a y => insertDedup y a) acc)) a2) a1) (some []) = some res)
    (x1 x2 x3 : ℕ) (h1 : x1 ∈ l1) (h2 : x2 ∈ l2) (h3 : x3 ∈ l3) :
    ∃ nxt, f x1 x2 x3 = some nxt ∧ ∀ y ∈ nxt, y ∈ res := by
  have hstep3_none : ∀ (xs : List ℕ) a b, xs.foldl (fun (a3 : Option (List OneSt)) z =>
      match a3 with
      | none => none
      | some acc =>
        match f a b z with
        | none => none
        | some nxt => some (nxt.foldl (fun u y => insertDedup y u) acc)) none = none := fun xs a b => by
    induction xs with | nil => rfl | cons _ _ ih => exact ih
  have hstep2_none : ∀ (xs : List ℕ) a, xs.foldl (fun (a2 : Option (List OneSt)) b =>
      l3.foldl (fun (a3 : Option (List OneSt)) z =>
        match a3 with
        | none => none
        | some acc =>
          match f a b z with
          | none => none
          | some nxt => some (nxt.foldl (fun u y => insertDedup y u) acc)) a2) none = none := fun xs a => by
    induction xs with | nil => rfl | cons b _ ih => simp only [List.foldl_cons, hstep3_none l3]; exact ih
  obtain ⟨_, h1_ex⟩ := foldl_opt_spec_gen hres (hstep2_none l2) fun a b a' h =>
    (foldl_opt_spec_gen h (hstep3_none l3 b) fun a2 b2 a2' h2 =>
      (foldl_opt_spec_gen h2 (fun _ => rfl) fun a3 b3 a3' h3 => by
        cases hf : f b b2 b3 with
        | none => rw [hf] at h3; cases h3
        | some nxt => rw [hf] at h3; cases h3; exact fun y hy => (foldl_insertDedup_mem nxt a3 y).mpr (Or.inl hy)).1).1
  obtain ⟨b0, b1, hb1, hb1_sub⟩ := h1_ex x1 h1
  obtain ⟨_, h2_ex⟩ := foldl_opt_spec_gen hb1 (hstep3_none l3 x1) fun a2 b2 a2' h2 =>
    (foldl_opt_spec_gen h2 (fun _ => rfl) fun a3 b3 a3' h3 => by
      cases hf : f x1 b2 b3 with
      | none => rw [hf] at h3; cases h3
      | some nxt => rw [hf] at h3; cases h3; exact fun y hy => (foldl_insertDedup_mem nxt a3 y).mpr (Or.inl hy)).1
  obtain ⟨d0, d1, hd1, hd1_sub⟩ := h2_ex x2 h2
  obtain ⟨_, h3_ex⟩ := foldl_opt_spec_gen hd1 (fun _ => rfl) fun a3 b3 a3' h3 => by
    cases hf : f x1 x2 b3 with
    | none => rw [hf] at h3; cases h3
    | some nxt => rw [hf] at h3; cases h3; exact fun y hy => (foldl_insertDedup_mem nxt a3 y).mpr (Or.inl hy)
  obtain ⟨e0, e1, he1, he1_sub⟩ := h3_ex x3 h3
  cases hf : f x1 x2 x3 with
  | none => rw [hf] at he1; cases he1
  | some nxt =>
      rw [hf] at he1; cases he1
      exact ⟨nxt, rfl, fun y hy => hb1_sub y (hd1_sub y (he1_sub y ((foldl_insertDedup_mem nxt e0 y).mpr (Or.inr hy))))⟩

private def BitTrie.mem {α : Type} (x : α) : BitTrie α → Prop
  | .empty => False
  | .leaf xs => x ∈ xs
  | .node l r => l.mem x ∨ r.mem x

private def BitTrie.HasDepth {α : Type} : ℕ → BitTrie α → Prop
  | _, .empty => True
  | 0, .leaf _ => True
  | _ + 1, .leaf _ => False
  | 0, .node _ _ => False
  | d + 1, .node l r => l.HasDepth d ∧ r.HasDepth d

private lemma BitTrie.hasDepth_empty (d : ℕ) : (BitTrie.empty : BitTrie OneSt).HasDepth d := by
  cases d <;> trivial

private lemma BitTrie.insert_spec (d k : ℕ) (x : OneSt) (t : BitTrie OneSt) (hd : t.HasDepth d) :
    (t.insert d k x).HasDepth d ∧ (t.insert d k x).mem x ∧ ∀ y, t.mem y → (t.insert d k x).mem y := by
  induction d generalizing k t with
  | zero =>
      cases t with
      | empty => exact ⟨trivial, List.mem_cons_self .., fun _ h => h.elim⟩
      | leaf xs =>
          exact ⟨trivial, (mem_insertDedup x x xs).mpr (Or.inl rfl),
            fun y hy => (mem_insertDedup y x xs).mpr (Or.inr hy)⟩
      | node _ _ => exact hd.elim
  | succ d ih =>
      cases t with
      | empty =>
          dsimp only [BitTrie.insert]
          by_cases h0 : (k % 2 == 0) = true
          · rw [if_pos h0]
            obtain ⟨hd1, hx1, _⟩ := ih (k / 2) .empty (BitTrie.hasDepth_empty d)
            exact ⟨⟨hd1, BitTrie.hasDepth_empty d⟩, Or.inl hx1, fun _ h => h.elim⟩
          · rw [if_neg h0]
            obtain ⟨hd1, hx1, _⟩ := ih (k / 2) .empty (BitTrie.hasDepth_empty d)
            exact ⟨⟨BitTrie.hasDepth_empty d, hd1⟩, Or.inr hx1, fun _ h => h.elim⟩
      | leaf _ => exact hd.elim
      | node l r =>
          obtain ⟨hdl, hdr⟩ := hd
          dsimp only [BitTrie.insert]
          by_cases h0 : (k % 2 == 0) = true
          · rw [if_pos h0]
            obtain ⟨hd1, hx1, hm1⟩ := ih (k / 2) l hdl
            exact ⟨⟨hd1, hdr⟩, Or.inl hx1, fun y hy => hy.elim (fun h => Or.inl (hm1 y h)) Or.inr⟩
          · rw [if_neg h0]
            obtain ⟨hd1, hx1, hm1⟩ := ih (k / 2) r hdr
            exact ⟨⟨hdl, hd1⟩, Or.inr hx1, fun y hy => hy.elim Or.inl (fun h => Or.inr (hm1 y h))⟩

private lemma BitTrie.foldl_insert_spec (xs : List OneSt) (t : BitTrie OneSt) (hd : t.HasDepth 7) :
    (xs.foldl (fun (t' : BitTrie OneSt) x => t'.insert 7 (stHash x) x) t).HasDepth 7 ∧
    (∀ y, t.mem y → (xs.foldl (fun (t' : BitTrie OneSt) x => t'.insert 7 (stHash x) x) t).mem y) ∧
    (∀ y ∈ xs, (xs.foldl (fun (t' : BitTrie OneSt) x => t'.insert 7 (stHash x) x) t).mem y) := by
  induction xs generalizing t with
  | nil => exact ⟨hd, fun _ h => h, fun _ h => by cases h⟩
  | cons x xs ih =>
      simp only [List.foldl_cons]
      obtain ⟨hd1, hx1, hm1⟩ := BitTrie.insert_spec 7 (stHash x) x t hd
      obtain ⟨hd2, hm2, hxs⟩ := ih (t.insert 7 (stHash x) x) hd1
      exact ⟨hd2, fun y hy => hm2 y (hm1 y hy), fun y hy =>
        (List.mem_cons.mp hy).elim (fun h => h ▸ hm2 x hx1) (hxs y)⟩

private lemma BitTrie.ofList_spec (xs : List OneSt) :
    (BitTrie.ofList xs).HasDepth 7 ∧ ∀ x ∈ xs, (BitTrie.ofList xs).mem x := by
  obtain ⟨hd, _, hm⟩ := BitTrie.foldl_insert_spec xs .empty trivial
  exact ⟨hd, hm⟩

private lemma BitTrie.foldOpt_spec (f : OneSt → Option (List OneSt))
    (t acc res : BitTrie OneSt) (hd : acc.HasDepth 7) (hres : t.foldOpt f acc = some res) :
    res.HasDepth 7 ∧ (∀ y, acc.mem y → res.mem y) ∧
    (∀ st, t.mem st → ∃ nxt, f st = some nxt ∧ ∀ y ∈ nxt, res.mem y) := by
  induction t generalizing acc res with
  | empty =>
      dsimp only [BitTrie.foldOpt] at hres; cases hres
      exact ⟨hd, fun _ h => h, fun _ h => h.elim⟩
  | leaf xs =>
      dsimp only [BitTrie.foldOpt] at hres
      have hnone : ∀ (ys : List OneSt), ys.foldl (fun (accOpt : Option (BitTrie OneSt)) st =>
          match accOpt with
          | none => none
          | some t =>
            match f st with
            | none => none
            | some nxt => some (nxt.foldl (fun (t' : BitTrie OneSt) x => t'.insert 7 (stHash x) x) t)) none = none := fun ys => by
        induction ys with | nil => rfl | cons _ _ ih => exact ih
      have hleaf : ∀ (ys : List OneSt) (a r : BitTrie OneSt), a.HasDepth 7 →
          ys.foldl (fun (accOpt : Option (BitTrie OneSt)) st =>
            match accOpt with
            | none => none
            | some t =>
              match f st with
              | none => none
              | some nxt => some (nxt.foldl (fun (t' : BitTrie OneSt) x => t'.insert 7 (stHash x) x) t)) (some a) = some r →
          r.HasDepth 7 ∧ (∀ y, a.mem y → r.mem y) ∧
          (∀ st ∈ ys, ∃ nxt, f st = some nxt ∧ ∀ y ∈ nxt, r.mem y) := fun ys => by
        induction ys with
        | nil =>
            intro a r hda hr; cases hr
            exact ⟨hda, fun _ h => h, fun _ h => by cases h⟩
        | cons z zs ihz =>
            intro a r hda hr
            simp only [List.foldl_cons] at hr
            cases hfz : f z with
            | none => rw [hfz, hnone] at hr; cases hr
            | some nxt =>
                rw [hfz] at hr
                obtain ⟨hd1, hm1, hnxt1⟩ := BitTrie.foldl_insert_spec nxt a hda
                obtain ⟨hdr, hmr, hzs⟩ := ihz _ r hd1 hr
                refine ⟨hdr, fun y hy => hmr y (hm1 y hy), fun st hst => ?_⟩
                rcases List.mem_cons.mp hst with rfl | hst'
                · exact ⟨nxt, hfz, fun y hy => hmr y (hnxt1 y hy)⟩
                · exact hzs st hst'
      exact hleaf xs acc res hd hres
  | node l r ihl ihr =>
      dsimp only [BitTrie.foldOpt] at hres
      cases hl : l.foldOpt f acc with
      | none => rw [hl] at hres; cases hres
      | some acc1 =>
          rw [hl] at hres
          obtain ⟨hd1, hm1, hex1⟩ := ihl acc acc1 hd hl
          obtain ⟨hd2, hm2, hex2⟩ := ihr acc1 res hd1 hres
          refine ⟨hd2, fun y hy => hm2 y (hm1 y hy), fun st hst => ?_⟩
          rcases hst with hstl | hstr
          · obtain ⟨nxt, hf, hmem⟩ := hex1 st hstl
            exact ⟨nxt, hf, fun y hy => hm2 y (hmem y hy)⟩
          · exact hex2 st hstr

private lemma BitTrie.allSome_spec (f : OneSt → Option (List OneSt))
    (t : BitTrie OneSt) (hall : t.allSome f = true) (st : OneSt) (hmem : t.mem st) :
    ∃ nxt, f st = some nxt := by
  induction t with
  | empty => exact hmem.elim
  | leaf xs =>
      exact Option.isSome_iff_exists.mp (List.all_eq_true.mp hall st hmem)
  | node l r ihl ihr =>
      dsimp only [BitTrie.allSome] at hall
      rw [Bool.and_eq_true] at hall
      exact hmem.elim (ihl hall.1) (ihr hall.2)

/- ============================================================================
   SECTION 2: LIST, PERMUTATION & COMPUTABLE HELPER LEMMAS
   ============================================================================ -/

open Finset
open scoped Classical

noncomputable section

private lemma card_sdiff_sub {α : Type*} [DecidableEq α] {s t : Finset α} (h : s ⊆ t) :
    (t \ s).card = t.card - s.card := by
  have := Finset.card_sdiff_add_card_eq_card h; omega

private abbrev L3 (L : Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) := L.filter fun b => 3 ≤ b.card
private abbrev L2 (L : Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) := L.filter fun e => e.card = 2
private abbrev Wset (L : Finset (Finset (Fin 13))) : Finset (Fin 13) := (L3 L).biUnion id
private abbrev deg2 (L : Finset (Finset (Fin 13))) (v : Fin 13) : ℕ := ((L2 L).filter fun e => v ∈ e).card
private abbrev V10 (L : Finset (Finset (Fin 13))) : Finset (Fin 13) := Finset.univ.filter fun v => deg2 L v = 10
private abbrev V9 (L : Finset (Finset (Fin 13))) : Finset (Fin 13) := Finset.univ.filter fun v => deg2 L v = 9
private abbrev V8 (L : Finset (Finset (Fin 13))) : Finset (Fin 13) := Finset.univ.filter fun v => deg2 L v = 8
private abbrev Mset (L : Finset (Finset (Fin 13))) : Finset (Fin 13) := V9 L ∪ V8 L
private abbrev tVert (L : Finset (Finset (Fin 13))) (v : Fin 13) : ℕ := ((L3 L).filter fun b => v ∈ b).card
private abbrev wVert (L : Finset (Finset (Fin 13))) (v : Fin 13) : ℕ := ∑ b ∈ (L3 L).filter (fun b => v ∈ b), (b.card - 2)
private abbrev colorClass (L : Finset (Finset (Fin 13))) (c3 : ↑(L3 L) → Fin 6) (c : Fin 6) : Finset (Finset (Fin 13)) :=
  (L3 L).filter fun b => ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ = c
private abbrev supp (L : Finset (Finset (Fin 13))) (c3 : ↑(L3 L) → Fin 6) (c : Fin 6) : Finset (Fin 13) :=
  (colorClass L c3 c).biUnion id
private abbrev blockCost (b : Finset (Fin 13)) : ℕ := b.card * (b.card - 1) / 2 - 1
private abbrev colorCost (L : Finset (Finset (Fin 13))) (c3 : ↑(L3 L) → Fin 6) (c : Fin 6) : ℕ :=
  ∑ b ∈ colorClass L c3 c, blockCost b
private abbrev Compat (L : Finset (Finset (Fin 13))) (c3 : ↑(L3 L) → Fin 6) (N : Fin 6 → Finset (Finset (Fin 13))) : Prop :=
  (∀ c, N c ⊆ L2 L) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
  (∀ c, ∀ e ∈ N c, Disjoint e (supp L c3 c)) ∧ (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂))
private abbrev remEdges (L : Finset (Finset (Fin 13))) (N : Fin 6 → Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) :=
  L2 L \ Finset.univ.biUnion N
private abbrev degR (L : Finset (Finset (Fin 13))) (N : Fin 6 → Finset (Finset (Fin 13))) (v : Fin 13) : ℕ :=
  ((remEdges L N).filter fun e => v ∈ e).card
private abbrev hitsN (N : Fin 6 → Finset (Finset (Fin 13))) (v : Fin 13) : ℕ :=
  (Finset.univ.filter fun c : Fin 6 => ∃ e ∈ N c, v ∈ e).card
private abbrev usedCols (L : Finset (Finset (Fin 13))) (c3 : ↑(L3 L) → Fin 6) (N : Fin 6 → Finset (Finset (Fin 13))) (v : Fin 13) : Finset (Fin 6) :=
  Finset.univ.filter fun c => v ∈ supp L c3 c ∨ ∃ e ∈ N c, v ∈ e
private abbrev freeCols (L : Finset (Finset (Fin 13))) (c3 : ↑(L3 L) → Fin 6) (N : Fin 6 → Finset (Finset (Fin 13))) (v : Fin 13) : Finset (Fin 6) :=
  Finset.univ \ usedCols L c3 N v
private abbrev T7 (L : Finset (Finset (Fin 13))) (N : Fin 6 → Finset (Finset (Fin 13))) : Finset (Fin 13) :=
  Finset.univ.filter fun v => degR L N v = 7
private abbrev Hset (L : Finset (Finset (Fin 13))) (c3 : ↑(L3 L) → Fin 6) (N : Fin 6 → Finset (Finset (Fin 13))) : Finset (Fin 13) :=
  (T7 L N).filter fun v => (freeCols L c3 N v).card ≤ 2
private abbrev IsMatchOn (E : Finset (Finset (Fin 13))) (V : Finset (Fin 13)) (M : Finset (Finset (Fin 13))) : Prop :=
  M ⊆ E ∧ (∀ e ∈ M, e ⊆ V) ∧ (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)
private abbrev mVerts (M : Finset (Finset (Fin 13))) : Finset (Fin 13) := M.biUnion id
private abbrev gDeg (E : Finset (Finset (Fin 13))) (V : Finset (Fin 13)) (v : Fin 13) : ℕ :=
  (V.filter fun w => ({v, w} : Finset (Fin 13)) ∈ E).card
private abbrev lexScore {k : ℕ} (Ps : Fin k → Finset (Fin 13)) (M : Finset (Finset (Fin 13))) : ℕ :=
  M.card * 14 ^ k + ∑ i : Fin k, (mVerts M ∩ Ps i).card * 14 ^ (k - 1 - i.1)

private lemma deg2_add_sum_L3 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) (v : Fin 13) :
    deg2 L v + ∑ b ∈ (L3 L).filter (fun b => v ∈ b), (b.card - 1) = 12 :=
  E19N13H3H1Shared.deg2_add_sum_L3 L hsize hlin hcov v

private lemma exists_unique_not_mem_W (L : Finset (Finset (Fin 13)))
    (hW12 : (Wset L).card = 12) :
    ∃ u : Fin 13, u ∉ Wset L ∧ Finset.univ \ Wset L = {u} :=
  E19N13H3H1Shared.exists_unique_not_mem_W L hW12

private lemma edge_of_not_mem_W (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {u v : Fin 13} (hu : u ∉ Wset L) (huv : u ≠ v) :
    ({u, v} : Finset (Fin 13)) ∈ L2 L :=
  E19N13H3H1Shared.edge_of_not_mem_W L hsize hcov hu huv

private lemma deg2_not_mem_W (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {u : Fin 13} (hu : u ∉ Wset L) : deg2 L u = 12 :=
  E19N13H3H1Shared.deg2_not_mem_W L hsize hlin hcov hu

private lemma tVert_pos_of_mem_W (L : Finset (Finset (Fin 13))) {v : Fin 13}
    (hv : v ∈ Wset L) : 1 ≤ tVert L v :=
  E19N13H3H1Shared.tVert_pos_of_mem_W L hv

private lemma tVert_le_wVert (L : Finset (Finset (Fin 13))) (v : Fin 13) :
    tVert L v ≤ wVert L v :=
  E19N13H3H1Shared.tVert_le_wVert L v

private lemma mem_supp_iff (L : Finset (Finset (Fin 13))) (c3 : ↑(L3 L) → Fin 6)
    (c : Fin 6) (v : Fin 13) :
    v ∈ supp L c3 c ↔ ∃ A : ↑(L3 L), v ∈ A.1 ∧ c3 A = c :=
  E19N13H3H1Shared.mem_supp_iff L c3 c v

private lemma supp_subset_W (L : Finset (Finset (Fin 13))) (c3 : ↑(L3 L) → Fin 6) (c : Fin 6) :
    supp L c3 c ⊆ Wset L :=
  E19N13H3H1Shared.supp_subset_W L c3 c

private lemma card_supp_eq_sum (L : Finset (Finset (Fin 13)))
    (c3 : ↑(L3 L) → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) (c : Fin 6) :
    (supp L c3 c).card = ∑ b ∈ colorClass L c3 c, b.card :=
  E19N13H3H1Shared.card_supp_eq_sum L c3 hc3 c

private lemma degR_add_hits (L : Finset (Finset (Fin 13))) (c3 : ↑(L3 L) → Fin 6)
    (N : Fin 6 → Finset (Finset (Fin 13))) (hC : Compat L c3 N) (v : Fin 13) :
    degR L N v + hitsN N v = deg2 L v :=
  E19N13H3H1Shared.degR_add_hits L c3 N hC v

private lemma degR_exact_identity (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (c3 : ↑(L3 L) → Fin 6) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (N : Fin 6 → Finset (Finset (Fin 13))) (hC : Compat L c3 N) (v : Fin 13) :
    degR L N v + wVert L v = 6 + (freeCols L c3 N v).card :=
  E19N13H3H1Shared.degR_exact_identity L hsize hlin hcov c3 hc3 N hC v

private lemma supp_card_bounds (L : Finset (Finset (Fin 13))) (hW12 : (Wset L).card = 12)
    (hno5 : ¬ ∃ c3 : ↑(L3 L) → Fin 5, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c3 : ↑(L3 L) → Fin 6) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) (c : Fin 6) :
    3 ≤ (supp L c3 c).card ∧ (supp L c3 c).card ≤ 12 :=
  E19N13H3H1Shared.supp_card_bounds L hW12 hno5 c3 hc3 c

private lemma color_table_bounds (L : Finset (Finset (Fin 13)))
    (hle5 : ∀ b ∈ L, b.card ≤ 5) (hW12 : (Wset L).card = 12)
    (hno5 : ¬ ∃ c3 : ↑(L3 L) → Fin 5, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c3 : ↑(L3 L) → Fin 6) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) (c : Fin 6) :
    minCost6 (supp L c3 c).card ≤ colorCost L c3 c ∧
    minHb6 (supp L c3 c).card ≤ ∑ b ∈ colorClass L c3 c, (if b.card = 3 then 2 else b.card * (b.card - 1) / 2) ∧
    minSharp6 (supp L c3 c).card ≤ ∑ b ∈ colorClass L c3 c, (b.card * (b.card - 1) / 2) ∧
    (3 * ((colorClass L c3 c).filter fun b => b.card = 3).card ≤
      if (supp L c3 c).card = 3 then 3 else maxVc6 (supp L c3 c).card) :=
  E19N13H3H1Shared.color_table_bounds L hle5 hW12 hno5 c3 hc3 c

private lemma sum_colorCost_le_23 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h55 : 55 ≤ L.card) (c3 : ↑(L3 L) → Fin 6) :
    ∑ c : Fin 6, colorCost L c3 c ≤ 23 :=
  E19N13H3H1Shared.sum_colorCost_le_23 L hsize hlin hcov h55 c3

private lemma unique_block_of_deg2_ge_9 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {v : Fin 13} (hvW : v ∈ Wset L) (hd9 : 9 ≤ deg2 L v) :
    ∃ B ∈ L3 L, v ∈ B ∧ (∀ B' ∈ L3 L, v ∈ B' → B' = B) ∧
      (deg2 L v = 10 → B.card = 3) ∧ (deg2 L v = 9 → B.card = 4) :=
  E19N13H3H1Shared.unique_block_of_deg2_ge_9 L hsize hlin hcov hvW hd9

private lemma V10_subset_W (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) :
    V10 L ⊆ Wset L :=
  E19N13H3H1Shared.V10_subset_W L hsize hlin hcov

private lemma Mset_subset_W (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) :
    Mset L ⊆ Wset L :=
  E19N13H3H1Shared.Mset_subset_W L hsize hlin hcov

private lemma max_vc_bound (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5) (hW12 : (Wset L).card = 12)
    (hno5 : ¬ ∃ c3 : ↑(L3 L) → Fin 5, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c3 : ↑(L3 L) → Fin 6) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) (c : Fin 6) :
    (V10 L ∩ supp L c3 c).card ≤ maxVc6 (supp L c3 c).card :=
  E19N13H3H1Shared.max_vc_bound L hsize hlin hcov hle5 hW12 hno5 c3 hc3 c

private lemma sum_supp_V10_M_bound (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hW12 : (Wset L).card = 12)
    (c3 : ↑(L3 L) → Fin 6) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    4 * (V10 L).card + 3 * (Mset L).card + ∑ c : Fin 6, (supp L c3 c).card ≤ 60 :=
  E19N13H3H1Shared.sum_supp_V10_M_bound L hsize hlin hcov hW12 c3 hc3

private lemma sharp_and_hb_V10_bounds (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hW12 : (Wset L).card = 12) :
    (∑ b ∈ L3 L, (if b.card = 3 then 2 else b.card * (b.card - 1) / 2)) ≤
      (V10 L).card + (12 - (V10 L).card) * (11 - (V10 L).card) / 2 ∧
    (∑ b ∈ L3 L, (b.card * (b.card - 1) / 2)) ≤
      2 * (V10 L).card + (12 - (V10 L).card) * (11 - (V10 L).card) / 2 :=
  E19N13H3H1Shared.sharp_and_hb_V10_bounds L hsize hlin hcov hW12

private lemma max_sq_move_block (L : Finset (Finset (Fin 13)))
    (c3 : ↑(L3 L) → Fin 6) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hmax : ∀ c3' : ↑(L3 L) → Fin 6,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B) →
      ∑ c : Fin 6, (supp L c3' c).card ^ 2 ≤ ∑ c : Fin 6, (supp L c3 c).card ^ 2)
    (A : ↑(L3 L)) (c : Fin 6) (hc_ne : c ≠ c3 A) (hdj : Disjoint A.1 (supp L c3 c)) :
    (supp L c3 c).card + A.1.card ≤ (supp L c3 (c3 A)).card :=
  E19N13H3H1Shared.max_sq_move_block L c3 hc3 hmax A c hc_ne hdj

private lemma max_sq_bonus_v10 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (c3 : ↑(L3 L) → Fin 6) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hmax : ∀ c3' : ↑(L3 L) → Fin 6,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B) →
      ∑ c : Fin 6, (supp L c3' c).card ^ 2 ≤ ∑ c : Fin 6, (supp L c3 c).card ^ 2)
    {v : Fin 13} (hv10 : v ∈ V10 L) (B : ↑(L3 L)) (hvB : v ∈ B.1)
    (c : Fin 6) (hc_ne : c ≠ c3 B) (hle : (supp L c3 (c3 B)).card ≤ (supp L c3 c).card + 2) :
    (B.1 ∩ supp L c3 c).Nonempty :=
  E19N13H3H1Shared.max_sq_bonus_v10 L hsize hlin hcov c3 hc3 hmax hv10 B hvB c hc_ne hle

private lemma max_sq_s9_c0 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hW12 : (Wset L).card = 12) (u : Fin 13) (hu_notW : u ∉ Wset L)
    (c3 : ↑(L3 L) → Fin 6) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hmax : ∀ c3' : ↑(L3 L) → Fin 6,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B) →
      ∑ c : Fin 6, (supp L c3' c).card ^ 2 ≤ ∑ c : Fin 6, (supp L c3 c).card ^ 2)
    (c0 : Fin 6) (hs9 : (supp L c3 c0).card = 9) (hs_max : ∀ k : Fin 6, (supp L c3 k).card ≤ 9)
    {a : Fin 13} (ha10 : a ∈ V10 L) (ha_notS : a ∉ supp L c3 c0) :
    ∃ e₁ e₂ : Finset (Fin 13), e₁ ∈ L2 L ∧ e₂ ∈ L2 L ∧
      Disjoint e₁ e₂ ∧ Disjoint e₁ (supp L c3 c0) ∧ Disjoint e₂ (supp L c3 c0) :=
  E19N13H3H1Shared.max_sq_s9_c0 L hsize hlin hcov hW12 u hu_notW c3 hc3 hmax c0 hs9 hs_max ha10 ha_notS

private lemma mVerts_subset {E : Finset (Finset (Fin 13))} {V : Finset (Fin 13)} {M : Finset (Finset (Fin 13))}
    (hM : IsMatchOn E V M) : mVerts M ⊆ V :=
  E19N13H3H1Shared.mVerts_subset hM

private lemma card_mVerts {E : Finset (Finset (Fin 13))} (hE2 : ∀ e ∈ E, e.card = 2)
    {V : Finset (Fin 13)} {M : Finset (Finset (Fin 13))} (hM : IsMatchOn E V M) :
    (mVerts M).card = 2 * M.card :=
  E19N13H3H1Shared.card_mVerts hE2 hM

private lemma exists_lex_max_matching {k : ℕ} (E : Finset (Finset (Fin 13))) (V : Finset (Fin 13))
    (Ps : Fin k → Finset (Fin 13)) :
    ∃ M : Finset (Finset (Fin 13)), IsMatchOn E V M ∧
      ∀ M', IsMatchOn E V M' → lexScore Ps M' ≤ lexScore Ps M :=
  E19N13H3H1Shared.exists_lex_max_matching E V Ps

private lemma lex_max_card {k : ℕ} {E : Finset (Finset (Fin 13))} {V : Finset (Fin 13)}
    {Ps : Fin k → Finset (Fin 13)} {M : Finset (Finset (Fin 13))}
    (hmax : ∀ M', IsMatchOn E V M' → lexScore Ps M' ≤ lexScore Ps M)
    {M' : Finset (Finset (Fin 13))} (hM' : IsMatchOn E V M') : M'.card ≤ M.card :=
  E19N13H3H1Shared.lex_max_card hmax hM'

private lemma lex_prefix_deg_le {k : ℕ} {E : Finset (Finset (Fin 13))}
    (hE2 : ∀ e ∈ E, e.card = 2) {V : Finset (Fin 13)} {Ps : Fin k → Finset (Fin 13)}
    (hMono : ∀ i j : Fin k, i.1 ≤ j.1 → Ps i ⊆ Ps j)
    (hPsub : ∀ i : Fin k, Ps i ⊆ V)
    {M : Finset (Finset (Fin 13))} (hM : IsMatchOn E V M)
    (hmax : ∀ M', IsMatchOn E V M' → lexScore Ps M' ≤ lexScore Ps M)
    (j : Fin k) {x : Fin 13} (hx : x ∈ Ps j \ mVerts M) :
    gDeg E V x + (Ps j \ mVerts M).card ≤ (Ps j).card :=
  E19N13H3H1Shared.lex_prefix_deg_le hE2 hMono hPsub hM hmax j hx

private lemma lex_prefix_all_matched {k : ℕ} {E : Finset (Finset (Fin 13))}
    (hE2 : ∀ e ∈ E, e.card = 2) {V : Finset (Fin 13)} {Ps : Fin (k + 1) → Finset (Fin 13)}
    (hMono : ∀ i j : Fin (k + 1), i.1 ≤ j.1 → Ps i ⊆ Ps j)
    (hPsub : ∀ i : Fin (k + 1), Ps i ⊆ V)
    {M : Finset (Finset (Fin 13))} (hM : IsMatchOn E V M)
    (hmax : ∀ M', IsMatchOn E V M' → lexScore Ps M' ≤ lexScore Ps M)
    (hdeg : ∀ x ∈ Ps 0, (Ps 0).card ≤ gDeg E V x) :
    Ps 0 ⊆ mVerts M :=
  E19N13H3H1Shared.lex_prefix_all_matched hE2 hMono hPsub hM hmax hdeg

private lemma lex_pair_deg_le {k : ℕ} {E : Finset (Finset (Fin 13))}
    (hE2 : ∀ e ∈ E, e.card = 2) {V : Finset (Fin 13)} {Ps : Fin k → Finset (Fin 13)}
    {M : Finset (Finset (Fin 13))} (hM : IsMatchOn E V M)
    (hmax : ∀ M', IsMatchOn E V M' → lexScore Ps M' ≤ lexScore Ps M)
    {x y : Fin 13} (hx : x ∈ V \ mVerts M) (hy : y ∈ V \ mVerts M) (hxy : x ≠ y) :
    gDeg E V x + gDeg E V y + (V \ mVerts M).card ≤ V.card :=
  E19N13H3H1Shared.lex_pair_deg_le hE2 hM hmax hx hy hxy

private lemma lex_k46_low_deg {k : ℕ} {E : Finset (Finset (Fin 13))}
    (hE2 : ∀ e ∈ E, e.card = 2) {V : Finset (Fin 13)} (hV10 : V.card = 10)
    {Ps : Fin k → Finset (Fin 13)}
    (hMono : ∀ i j : Fin k, i.1 ≤ j.1 → Ps i ⊆ Ps j)
    (hPsub : ∀ i : Fin k, Ps i ⊆ V)
    {M : Finset (Finset (Fin 13))} (hM : IsMatchOn E V M)
    (hmax : ∀ M', IsMatchOn E V M' → lexScore Ps M' ≤ lexScore Ps M)
    (j : Fin k) {x y : Fin 13} (hx : x ∈ Ps j \ mVerts M) (hy : y ∈ Ps j \ mVerts M) (hxy : x ≠ y)
    (hdx : 4 ≤ gDeg E V x) (hdy : 4 ≤ gDeg E V y) :
    (∃ I : Finset (Fin 13), I ⊆ Ps j ∧ I.card = 6 ∧
      (∀ a ∈ I, ∀ b ∈ I, ({a, b} : Finset (Fin 13)) ∉ E) ∧
      (∀ v ∈ I, gDeg E V v ≤ 4)) ∨
    (∃ S : Finset (Fin 13), S ⊆ Ps j ∧ 8 ≤ S.card ∧
      (∀ v ∈ S, gDeg E V v ≤ 4)) :=
  E19N13H3H1Shared.lex_k46_low_deg hE2 hV10 hMono hPsub hM hmax j hx hy hxy hdx hdy

private lemma lex_matroid_max {k : ℕ} {E : Finset (Finset (Fin 13))}
    (hE2 : ∀ e ∈ E, e.card = 2) {V : Finset (Fin 13)} {Ps : Fin k → Finset (Fin 13)}
    (hMono : ∀ i j : Fin k, i.1 ≤ j.1 → Ps i ⊆ Ps j)
    (hPsub : ∀ i : Fin k, Ps i ⊆ V)
    {M : Finset (Finset (Fin 13))} (hM : IsMatchOn E V M)
    (hmax : ∀ M', IsMatchOn E V M' → lexScore Ps M' ≤ lexScore Ps M)
    (j : Fin k) {M' : Finset (Finset (Fin 13))} (hM' : IsMatchOn E V M') :
    (mVerts M' ∩ Ps j).card ≤ (mVerts M ∩ Ps j).card :=
  E19N13H3H1Shared.lex_matroid_max hE2 hMono hPsub hM hmax j hM'

private lemma no5_in_Vc_of_s67 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h55 : 55 ≤ L.card) (hle5 : ∀ a ∈ L, a.card ≤ 5) (hW12 : (Wset L).card = 12)
    (hno5 : ¬ ∃ c3 : ↑(L3 L) → Fin 5, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c3 : ↑(L3 L) → Fin 6) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hmax : ∀ c3' : ↑(L3 L) → Fin 6, (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B) →
      ∑ c : Fin 6, (supp L c3' c).card ^ 2 ≤ ∑ c : Fin 6, (supp L c3 c).card ^ 2)
    (c : Fin 6) (hs67 : (supp L c3 c).card = 6 ∨ (supp L c3 c).card = 7) :
    ∀ b ∈ L3 L, b ⊆ Finset.univ \ supp L c3 c → b.card ≤ 4 :=
  E19N13H3H1Shared.no5_in_Vc_of_s67 L hsize hlin hcov h55 hle5 hW12 hno5 c3 hc3 hmax c hs67

private lemma s6_match_bound (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ a ∈ L, a.card ≤ 5)
    {u : Fin 13} (hu_notW : u ∉ Wset L)
    {S : Finset (Fin 13)} (hS_subW : S ⊆ Wset L) (hS6 : S.card = 6)
    {N_prev : Finset (Finset (Fin 13))} (hNsub : N_prev ⊆ L2 L)
    (hNmatch : ∀ e₁ ∈ N_prev, ∀ e₂ ∈ N_prev, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hno5V : ∀ b ∈ L3 L, b ⊆ Finset.univ \ S → b.card ≤ 4) :
    let V := Finset.univ \ S
    let E := L2 L \ N_prev
    let T := V.filter fun v => 8 ≤ (E.filter fun e => v ∈ e).card
    ∃ M' : Finset (Finset (Fin 13)), IsMatchOn E V M' ∧ (T \ mVerts M').card ≤ 1 :=
  E19N13H3H1Shared.s6_match_bound L hsize hlin hcov hle5 hu_notW hS_subW hS6 hNsub hNmatch hno5V

private lemma s7_c0_match_bound (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ a ∈ L, a.card ≤ 5)
    {u : Fin 13} (hu_notW : u ∉ Wset L)
    {S : Finset (Fin 13)} (hS_subW : S ⊆ Wset L) (hS7 : S.card = 7)
    (hno5V : ∀ b ∈ L3 L, b ⊆ Finset.univ \ S → b.card ≤ 4)
    {k : ℕ} {Ps : Fin k → Finset (Fin 13)}
    {M : Finset (Finset (Fin 13))} (hM : IsMatchOn (L2 L) (Finset.univ \ S) M)
    (hmax : ∀ M', IsMatchOn (L2 L) (Finset.univ \ S) M' → lexScore Ps M' ≤ lexScore Ps M) :
    ((Finset.univ \ S |>.filter fun v => 8 ≤ deg2 L v) \ mVerts M).card ≤ 2 :=
  E19N13H3H1Shared.s7_c0_match_bound L hsize hlin hcov hle5 hu_notW hS_subW hS7 hno5V hM hmax

private lemma foldl_list_mono {α β : Type} (f : List α → β → List α)
    (hmono : ∀ a b x, x ∈ a → x ∈ f a b) (l : List β) (acc : List α) (x : α) (hx : x ∈ acc) :
    x ∈ l.foldl f acc := by
  induction l generalizing acc with
  | nil => exact hx
  | cons b bs ih => exact ih (f acc b) (hmono acc b x hx)

private lemma foldl_list_hit {α β : Type} (f : List α → β → List α)
    (hmono : ∀ a b x, x ∈ a → x ∈ f a b) (l : List β) (acc : List α) (b : β) (hb : b ∈ l)
    (x : α) (hstep : ∀ a, x ∈ f a b) : x ∈ l.foldl f acc := by
  induction l generalizing acc with
  | nil => cases hb
  | cons y ys ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hb with rfl | hys
      · exact foldl_list_mono f hmono ys (f acc b) x (hstep acc)
      · exact ih (f acc y) hys

private lemma foldl_opt_none {α β : Type} (g : List α → β → Option (List α)) (l : List β) :
    l.foldl (fun accOpt b => match accOpt with | none => none | some a => g a b) none = none := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact ih

private lemma foldl_opt_spec {α β : Type} (g : List α → β → Option (List α))
    (hmono : ∀ a b a', g a b = some a' → ∀ x ∈ a, x ∈ a')
    (l : List β) (acc res : List α)
    (hres : l.foldl (fun accOpt b => match accOpt with | none => none | some a => g a b) (some acc) = some res) :
    (∀ x ∈ acc, x ∈ res) ∧
    (∀ b ∈ l, ∃ a a', g a b = some a' ∧ ∀ x ∈ a', x ∈ res) := by
  induction l generalizing acc with
  | nil =>
      simp only [List.foldl_nil, Option.some.injEq] at hres; subst hres
      exact ⟨fun _ h => h, fun _ h => by cases h⟩
  | cons y ys ih =>
      simp only [List.foldl_cons] at hres
      cases hg : g acc y with
      | none => rw [hg, foldl_opt_none] at hres; cases hres
      | some a1 =>
          rw [hg] at hres
          obtain ⟨h1, h2⟩ := ih (acc := a1) hres
          refine ⟨fun x hx => h1 x (hmono acc y a1 hg x hx), fun b hb => ?_⟩
          rcases List.mem_cons.mp hb with rfl | hys
          · exact ⟨acc, a1, hg, h1⟩
          · exact h2 b hys

private lemma foldl_list_mono' {α β : Type} {f : List α → β → List α} {l : List β} {acc : List α} {x : α}
    (hx : x ∈ acc) (hmono : ∀ a b x, x ∈ a → x ∈ f a b) : x ∈ l.foldl f acc :=
  foldl_list_mono f hmono l acc x hx

private lemma foldl_list_hit' {α β : Type} {f : List α → β → List α} {l : List β} {acc : List α} {x : α}
    (b : β) (hb : b ∈ l) (hmono : ∀ a b x, x ∈ a → x ∈ f a b) (hstep : ∀ a, x ∈ f a b) : x ∈ l.foldl f acc :=
  foldl_list_hit f hmono l acc b hb x hstep

private lemma mem_ite_both {α : Type} {c : Prop} [Decidable c] {a b : List α} {x : α}
    (ha : x ∈ a) (hb : x ∈ b) : x ∈ if c then a else b := by
  by_cases h : c <;> simp [h, ha, hb]

private lemma ite_some_eq_some {α : Type} {c : Prop} [Decidable c] {a a' : List α} {b : Option (List α)}
    (h : (if c then some a else b) = some a')
    (hb : b = some a' → ∀ x ∈ a, x ∈ a') : ∀ x ∈ a, x ∈ a' := by
  by_cases hc : c
  · simp [hc] at h; subst h; exact fun _ hx => hx
  · simp [hc] at h; exact hb h

private lemma ite_none_eq_some {α : Type} {c : Prop} [Decidable c] {a' : List α} {b : Option (List α)}
    (h : (if c then none else b) = some a') : b = some a' := by
  by_cases hc : c
  · simp [hc] at h
  · simpa [hc] using h

private lemma some_eq_some_mono {α : Type} {a b a' : List α}
    (h : some b = some a') (h1 : ∀ x ∈ a, x ∈ b) : ∀ x ∈ a, x ∈ a' := by
  cases h; exact h1

private abbrev oneBuckets (order blk : List ℕ) (c s h : ℕ) (vm : List ℕ) :
    List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ) :=
  (List.range h).foldl (fun (tri : List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ)) i =>
    let bi := blk.getD i 0
    if bi == c then tri
    else
      let availBefore := (List.range c).foldl (fun acc j => if bi != j then acc + 1 else acc) 0
      let mi := vm.getD i 0
      let hits := availBefore - mi
      if 10 - hits ≤ 6 then tri
      else
        let bonus := if order.getD bi 0 ≤ s + 2 then 1 else 0
        let degI := (10 - hits) + bonus - s
        if mi ≥ 2 then ((i, degI) :: tri.1, tri.2.1, tri.2.2)
        else if mi == 1 then (tri.1, (i, degI) :: tri.2.1, tri.2.2)
        else (tri.1, tri.2.1, (i, degI) :: tri.2.2)) ([], [], [])

private abbrev oneTotUb (vs : List ℕ) (s0Max c s h dMinUnm : ℕ) : ℕ :=
  let n := 13 - s
  if c == 0 then
    if s == 4 || s == 3 then 1
    else if s == 9 then (if s0Max == 9 && vs.getD c 0 < h then 0 else 2)
    else if s == 7 then 2
    else if s == 6 then 1
    else 3
  else if c == 1 && s == 6 then 1
  else if dMinUnm ≥ 1 then
    Nat.min (n - 2) (if n < 2 * dMinUnm + 2 then 1 else n - 2 * dMinUnm)
  else n - 2

private abbrev oneNextSt (vs : List ℕ) (c mMax : ℕ) (noV9 : Bool) (cl s1l s2l : ℕ) (vm : List ℕ)
    (clAct s1Act s2Act totUb : ℕ) (m1 m2 : List (ℕ × ℕ)) (q1l q2l : ℕ) : OneSt :=
  let vm1 := incVm vm (m1.map Prod.fst)
  let vm2 := canonVm vs (incVm vm1 (m2.map Prod.fst))
  let clStay := if noV9 then cl - clAct else cl
  let s1Stay := if noV9 then s1l - s1Act else s1l
  let s2Stay := if noV9 then s2l - s2Act else s2l
  let s3lCap := mMax - (cl + s1l + s2l)
  let q3l := if c ≤ 2 then Nat.min s3lCap ((totUb - (m1.length + m2.length + q1l)) - q2l) else 0
  if c ≥ 4 then (clStay + q1l, if noV9 then s1Stay else s1l - q1l, 0, vm2)
  else (clStay + q1l, (if noV9 then s1Stay else s1l - q1l) + q2l, (if noV9 then s2Stay else s2l - q2l) + q3l, vm2)

private lemma oneStepAct_ctot_le (order vs blk : List ℕ) (s0Max c mode mMax s h : ℕ) (noV9 : Bool)
    (cl s1l s2l : ℕ) (vm : List ℕ) (clAct s1Act s2Act : ℕ) (nxtAct : List OneSt)
    (hact : oneStepAct order vs blk s0Max c mode mMax noV9 (cl, s1l, s2l, vm) clAct s1Act s2Act = some nxtAct)
    (hs : order.getD c 3 = s) (hh : vm.length = h) :
    let cV10 := (oneBuckets order blk c s h vm).1
    let dC0 := if clAct > 0 then Nat.min ((12 - c) - s) (8 - s) else (12 - c) - s
    1 + clAct + cV10.length ≤ cV10.foldl (fun acc p => Nat.min acc p.2) dC0 := by
  dsimp only [oneStepAct] at hact
  rw [hs, hh] at hact
  dsimp only
  by_contra hgt
  rw [if_pos (Nat.lt_of_not_ge hgt)] at hact
  cases hact

private lemma oneFinish_mem (vs : List ℕ) (c s mMax : ℕ) (noV9 : Bool) (cl s1l s2l : ℕ) (vm : List ℕ)
    (clAct s1Act s2Act totUb : ℕ) (m1 m2 : List (ℕ × ℕ)) (q1l q2l qAll : ℕ) (dsAll : List ℕ) (acc : List OneSt)
    (hqAll : qAll = m1.length + m2.length + q1l)
    (hq2l_le : c < 4 → q2l ≤ s2Act) (hsum_ub : qAll + q2l ≤ totUb)
    (hpairF : c < 4 → pairOk (13 - s) (qAll + q2l) (dsAll ++ repNat (8 - s) q2l) = true) :
    let vm1 := incVm vm (m1.map Prod.fst)
    let vm2 := canonVm vs (incVm vm1 (m2.map Prod.fst))
    let clStay := if noV9 then cl - clAct else cl
    let s1Stay := if noV9 then s1l - s1Act else s1l
    let s2Stay := if noV9 then s2l - s2Act else s2l
    let s3lCap := mMax - (cl + s1l + s2l)
    oneNextSt vs c mMax noV9 cl s1l s2l vm clAct s1Act s2Act totUb m1 m2 q1l q2l ∈
      (if c ≥ 4 then insertDedup (clStay + q1l, if noV9 then s1Stay else s1l - q1l, 0, vm2) acc
       else (List.range (Nat.min s2Act (totUb - qAll) + 1)).foldl (fun a4 q2l' =>
         let dsF := dsAll ++ repNat (8 - s) q2l'
         if !pairOk (13 - s) (qAll + q2l') dsF then a4
         else
           let q3l' := if c ≤ 2 then Nat.min s3lCap ((totUb - qAll) - q2l') else 0
           let ns1 := (if noV9 then s1Stay else s1l - q1l) + q2l'
           let ns2 := (if noV9 then s2Stay else s2l - q2l') + q3l'
           insertDedup (clStay + q1l, ns1, ns2, vm2) a4) acc) := by
  dsimp only [oneNextSt]
  by_cases hc4 : c ≥ 4
  · rw [if_pos hc4, if_pos hc4]
    exact (mem_insertDedup _ _ _).mpr (Or.inl rfl)
  · rw [if_neg hc4, if_neg hc4]
    have hq2l_le' := hq2l_le (by omega)
    apply foldl_list_hit' q2l (List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_min.mpr ⟨hq2l_le', by omega⟩)))
    · exact fun a4 _ z hz => mem_ite_both hz ((mem_insertDedup _ _ _).mpr (Or.inr hz))
    · intro a4; try dsimp only
      rw [if_neg (by rw [hpairF (by omega)]; decide), hqAll]; try dsimp only
      exact (mem_insertDedup _ _ _).mpr (Or.inl rfl)

private abbrev oneS2 (order blk : List ℕ) (c s h : ℕ) (vm : List ℕ) : List (ℕ × ℕ) :=
  if c ≤ 4 then (oneBuckets order blk c s h vm).2.2 else []

private abbrev oneUb (order vs blk : List ℕ) (s0Max c s h : ℕ) (vm : List ℕ) : ℕ :=
  oneTotUb vs s0Max c s h (((oneBuckets order blk c s h vm).2.1 ++ oneS2 order blk c s h vm).foldl (fun acc p => Nat.min acc p.2) (8 - s))

private lemma oneStepAct_mode0_mem (order vs blk : List ℕ) (s0Max c mode mMax s h : ℕ) (noV9 : Bool)
    (cl s1l s2l : ℕ) (vm : List ℕ) (clAct s1Act s2Act : ℕ) (nxtAct : List OneSt)
    (hact : oneStepAct order vs blk s0Max c mode mMax noV9 (cl, s1l, s2l, vm) clAct s1Act s2Act = some nxtAct)
    (hs : order.getD c 3 = s) (hh : vm.length = h) (hm0 : mode = 0)
    (m1 m2 : List (ℕ × ℕ)) (q1l q2l : ℕ)
    (hm1_in : m1 ∈ subsetsLe (oneBuckets order blk c s h vm).2.1 (oneUb order vs blk s0Max c s h vm))
    (hm2_in : m2 ∈ subsetsLe (oneS2 order blk c s h vm) (oneUb order vs blk s0Max c s h vm - m1.length))
    (hq1l_le : q1l ≤ s1Act) (hq2l_le : c < 4 → q2l ≤ s2Act)
    (hsum_ub : m1.length + m2.length + q1l + q2l ≤ oneUb order vs blk s0Max c s h vm)
    (hm1_any : m1.any (fun p => decide (p.2 + m1.length > (1 + clAct + (oneBuckets order blk c s h vm).1.length) + (oneBuckets order blk c s h vm).2.1.length)) = false)
    (hk46_c5 : ¬ (c = 5 ∧ s = 3 ∧ m1.length ≥ 2 ∧ (oneBuckets order blk c s h vm).2.1.length < 6))
    (hpair_m1 : pairOk (13 - s) m1.length (m1.map Prod.snd) = true)
    (hm2_any : m2.any (fun p => decide (p.2 + (m1.length + m2.length) > (1 + clAct + (oneBuckets order blk c s h vm).1.length) + (oneBuckets order blk c s h vm).2.1.length + (oneS2 order blk c s h vm).length)) = false)
    (hk46_c4 : ¬ (c = 4 ∧ s = 3 ∧ order.getD 5 99 ≤ 5 ∧ m2.length ≥ 2 ∧ (oneS2 order blk c s h vm).length < 6))
    (hpair_m12 : pairOk (13 - s) (m1.length + m2.length) (m1.map Prod.snd ++ m2.map Prod.snd) = true)
    (hP3_ok : ¬ (q1l ≥ 1 ∧ (8 - s) + (m1.length + m2.length + q1l) > (1 + clAct + (oneBuckets order blk c s h vm).1.length) + (oneBuckets order blk c s h vm).2.1.length + (oneS2 order blk c s h vm).length + s1Act))
    (hpair_m12l : pairOk (13 - s) (m1.length + m2.length + q1l) (m1.map Prod.snd ++ m2.map Prod.snd ++ repNat (8 - s) q1l) = true)
    (hpair_m12ll : pairOk (13 - s) (m1.length + m2.length + q1l + q2l) (m1.map Prod.snd ++ m2.map Prod.snd ++ repNat (8 - s) q1l ++ repNat (8 - s) q2l) = true) :
    (vm.filter (fun m => m == 2)).length + m1.length ≤ 1 ∧
      oneNextSt vs c mMax noV9 cl s1l s2l vm clAct s1Act s2Act (oneUb order vs blk s0Max c s h vm) m1 m2 q1l q2l ∈ nxtAct := by
  have hctot := oneStepAct_ctot_le order vs blk s0Max c mode mMax s h noV9 cl s1l s2l vm clAct s1Act s2Act nxtAct hact hs hh
  dsimp only [oneStepAct] at hact
  rw [hs, hh, if_neg (Nat.not_lt.mpr hctot), if_pos (by simp [hm0])] at hact
  obtain ⟨_, hm1_ex⟩ := foldl_opt_spec_gen hact (fun _ => rfl) fun a1 m1' a1' h1 =>
    ite_some_eq_some h1 fun h1 => ite_some_eq_some h1 fun h1 => ite_some_eq_some h1 fun h1 =>
      some_eq_some_mono (ite_none_eq_some h1) fun x hx =>
        foldl_list_mono' hx fun a2 _ x hx =>
          mem_ite_both hx (mem_ite_both hx (mem_ite_both hx
            (foldl_list_mono' hx fun a3 _ y hy =>
              mem_ite_both hy (mem_ite_both hy
                (mem_ite_both ((mem_insertDedup _ _ _).mpr (Or.inr hy))
                  (foldl_list_mono' hy fun a4 _ z hz =>
                    mem_ite_both hz ((mem_insertDedup _ _ _).mpr (Or.inr hz))))))))
  obtain ⟨a1, a1', ha1', hsub1⟩ := hm1_ex m1 hm1_in
  dsimp only at ha1'
  rw [if_neg (by rw [hm1_any]; decide),
    if_neg (by rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, decide_eq_true_eq, decide_eq_true_eq]; rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact hk46_c5 ⟨h1, h2, h3, h4⟩),
    if_neg (by rw [hpair_m1]; decide)] at ha1'
  have hhv1 : (vm.filter (fun m => m == 2)).length + m1.length ≤ 1 := by
    by_contra hgt; rw [if_pos (Nat.lt_of_not_ge hgt)] at ha1'; cases ha1'
  rw [if_neg (Nat.not_lt.mpr hhv1)] at ha1'; cases ha1'
  refine ⟨hhv1, hsub1 _ ?_⟩
  apply foldl_list_hit' m2 hm2_in
  · exact fun a2 _ x hx =>
      mem_ite_both hx (mem_ite_both hx (mem_ite_both hx
        (foldl_list_mono' hx fun a3 _ y hy =>
          mem_ite_both hy (mem_ite_both hy
            (mem_ite_both ((mem_insertDedup _ _ _).mpr (Or.inr hy))
              (foldl_list_mono' hy fun a4 _ z hz =>
                mem_ite_both hz ((mem_insertDedup _ _ _).mpr (Or.inr hz))))))))
  · intro a2; try dsimp only
    rw [if_neg (by rw [hm2_any]; decide),
      if_neg (by rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]; rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩; exact hk46_c4 ⟨h1, h2, h3, h4, h5⟩),
      if_neg (by rw [hpair_m12]; decide)]
    apply foldl_list_hit' q1l (List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_min.mpr ⟨hq1l_le,
      Nat.le_sub_of_add_le (Nat.le_trans (by omega) hsum_ub)⟩)))
    · exact fun a3 _ y hy =>
        mem_ite_both hy (mem_ite_both hy
          (mem_ite_both ((mem_insertDedup _ _ _).mpr (Or.inr hy))
            (foldl_list_mono' hy fun a4 _ z hz =>
              mem_ite_both hz ((mem_insertDedup _ _ _).mpr (Or.inr hz)))))
    · intro a3; try dsimp only
      rw [if_neg (by rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact hP3_ok),
        if_neg (by rw [hpair_m12l]; decide)]
      exact oneFinish_mem vs c s mMax noV9 cl s1l s2l vm clAct s1Act s2Act (oneUb order vs blk s0Max c s h vm) m1 m2 q1l q2l
        (m1.length + m2.length + q1l) (m1.map Prod.snd ++ m2.map Prod.snd ++ repNat (8 - s) q1l) a3 rfl hq2l_le hsum_ub (fun _ => hpair_m12ll)

private lemma oneStepAct_mode1_mem (order vs blk : List ℕ) (s0Max c mode mMax s h : ℕ) (noV9 : Bool)
    (cl s1l s2l : ℕ) (vm : List ℕ) (clAct s1Act s2Act : ℕ) (nxtAct : List OneSt)
    (hact : oneStepAct order vs blk s0Max c mode mMax noV9 (cl, s1l, s2l, vm) clAct s1Act s2Act = some nxtAct)
    (hs : order.getD c 3 = s) (hh : vm.length = h) (hm1 : mode = 1)
    (m1 m2 : List (ℕ × ℕ)) (q1l q2l : ℕ)
    (hm1_in : m1 ∈ subsetsLe (oneBuckets order blk c s h vm).2.1 (oneUb order vs blk s0Max c s h vm))
    (hm2_in : m2 ∈ subsetsLe (oneS2 order blk c s h vm) (oneUb order vs blk s0Max c s h vm - (m1.length + q1l)))
    (hq1l_le : q1l ≤ s1Act) (hq2l_le : c < 4 → q2l ≤ s2Act)
    (hsum_ub : m1.length + m2.length + q1l + q2l ≤ oneUb order vs blk s0Max c s h vm)
    (hm1_any : m1.any (fun p => decide (p.2 + m1.length > (1 + clAct + (oneBuckets order blk c s h vm).1.length) + (oneBuckets order blk c s h vm).2.1.length)) = false)
    (hk46_c5 : ¬ (c = 5 ∧ s = 3 ∧ m1.length ≥ 2 ∧ (oneBuckets order blk c s h vm).2.1.length < 6))
    (hpair_m1 : pairOk (13 - s) m1.length (m1.map Prod.snd) = true)
    (hP2_ok : ¬ (q1l ≥ 1 ∧ (8 - s) + (m1.length + q1l) > (1 + clAct + (oneBuckets order blk c s h vm).1.length) + (oneBuckets order blk c s h vm).2.1.length + s1Act))
    (hpair_m1l : pairOk (13 - s) (m1.length + q1l) (m1.map Prod.snd ++ repNat (8 - s) q1l) = true)
    (hm2_any : m2.any (fun p => decide (p.2 + (m1.length + q1l + m2.length) > (1 + clAct + (oneBuckets order blk c s h vm).1.length) + (oneBuckets order blk c s h vm).2.1.length + s1Act + (oneS2 order blk c s h vm).length)) = false)
    (hk46_c4 : ¬ (c = 4 ∧ s = 3 ∧ order.getD 5 99 ≤ 5 ∧ m2.length ≥ 2 ∧ (oneS2 order blk c s h vm).length < 6))
    (hpair_m1l2 : pairOk (13 - s) (m1.length + q1l + m2.length) (m1.map Prod.snd ++ repNat (8 - s) q1l ++ m2.map Prod.snd) = true)
    (hpair_m1l2l : pairOk (13 - s) (m1.length + q1l + m2.length + q2l) (m1.map Prod.snd ++ repNat (8 - s) q1l ++ m2.map Prod.snd ++ repNat (8 - s) q2l) = true) :
    (vm.filter (fun m => m == 2)).length + m1.length ≤ 1 ∧
      oneNextSt vs c mMax noV9 cl s1l s2l vm clAct s1Act s2Act (oneUb order vs blk s0Max c s h vm) m1 m2 q1l q2l ∈ nxtAct := by
  have hctot := oneStepAct_ctot_le order vs blk s0Max c mode mMax s h noV9 cl s1l s2l vm clAct s1Act s2Act nxtAct hact hs hh
  dsimp only [oneStepAct] at hact
  rw [hs, hh, if_neg (Nat.not_lt.mpr hctot), if_neg (by simp [hm1]), if_pos (by simp [hm1])] at hact
  obtain ⟨_, hm1_ex⟩ := foldl_opt_spec_gen hact (fun _ => rfl) fun a1 m1' a1' h1 =>
    ite_some_eq_some h1 fun h1 => ite_some_eq_some h1 fun h1 => ite_some_eq_some h1 fun h1 =>
      some_eq_some_mono (ite_none_eq_some h1) fun x hx =>
        foldl_list_mono' hx fun a2 _ x hx =>
          mem_ite_both hx (mem_ite_both hx
            (foldl_list_mono' hx fun a3 _ y hy =>
              mem_ite_both hy (mem_ite_both hy (mem_ite_both hy
                (mem_ite_both ((mem_insertDedup _ _ _).mpr (Or.inr hy))
                  (foldl_list_mono' hy fun a4 _ z hz =>
                    mem_ite_both hz ((mem_insertDedup _ _ _).mpr (Or.inr hz))))))))
  obtain ⟨a1, a1', ha1', hsub1⟩ := hm1_ex m1 hm1_in
  dsimp only at ha1'
  rw [if_neg (by rw [hm1_any]; decide),
    if_neg (by rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, decide_eq_true_eq, decide_eq_true_eq]; rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact hk46_c5 ⟨h1, h2, h3, h4⟩),
    if_neg (by rw [hpair_m1]; decide)] at ha1'
  have hhv1 : (vm.filter (fun m => m == 2)).length + m1.length ≤ 1 := by
    by_contra hgt; rw [if_pos (Nat.lt_of_not_ge hgt)] at ha1'; cases ha1'
  rw [if_neg (Nat.not_lt.mpr hhv1)] at ha1'; cases ha1'
  refine ⟨hhv1, hsub1 _ ?_⟩
  apply foldl_list_hit' q1l (List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_min.mpr ⟨hq1l_le,
    Nat.le_sub_of_add_le (Nat.le_trans (by omega) hsum_ub)⟩)))
  · exact fun a2 _ x hx =>
      mem_ite_both hx (mem_ite_both hx
        (foldl_list_mono' hx fun a3 _ y hy =>
          mem_ite_both hy (mem_ite_both hy (mem_ite_both hy
            (mem_ite_both ((mem_insertDedup _ _ _).mpr (Or.inr hy))
              (foldl_list_mono' hy fun a4 _ z hz =>
                mem_ite_both hz ((mem_insertDedup _ _ _).mpr (Or.inr hz))))))))
  · intro a2; try dsimp only
    rw [if_neg (by rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact hP2_ok),
      if_neg (by rw [hpair_m1l]; decide)]
    apply foldl_list_hit' m2 hm2_in
    · exact fun a3 _ y hy =>
        mem_ite_both hy (mem_ite_both hy (mem_ite_both hy
          (mem_ite_both ((mem_insertDedup _ _ _).mpr (Or.inr hy))
            (foldl_list_mono' hy fun a4 _ z hz =>
              mem_ite_both hz ((mem_insertDedup _ _ _).mpr (Or.inr hz))))))
    · intro a3; try dsimp only
      rw [if_neg (by rw [hm2_any]; decide),
        if_neg (by rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]; rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩; exact hk46_c4 ⟨h1, h2, h3, h4, h5⟩),
        if_neg (by rw [hpair_m1l2]; decide)]
      exact oneFinish_mem vs c s mMax noV9 cl s1l s2l vm clAct s1Act s2Act (oneUb order vs blk s0Max c s h vm) m1 m2 q1l q2l
        (m1.length + q1l + m2.length) (m1.map Prod.snd ++ repNat (8 - s) q1l ++ m2.map Prod.snd) a3 (by omega) hq2l_le (Nat.le_trans (by omega) hsum_ub) (fun _ => hpair_m1l2l)

private lemma oneStepAct_mode2_mem (order vs blk : List ℕ) (s0Max c mode mMax s h : ℕ) (noV9 : Bool)
    (cl s1l s2l : ℕ) (vm : List ℕ) (clAct s1Act s2Act : ℕ) (nxtAct : List OneSt)
    (hact : oneStepAct order vs blk s0Max c mode mMax noV9 (cl, s1l, s2l, vm) clAct s1Act s2Act = some nxtAct)
    (hs : order.getD c 3 = s) (hh : vm.length = h) (hm0 : mode ≠ 0) (hm1 : mode ≠ 1)
    (m1 m2 : List (ℕ × ℕ)) (q1l q2l : ℕ)
    (hm1_in : m1 ∈ subsetsLe (oneBuckets order blk c s h vm).2.1 (oneUb order vs blk s0Max c s h vm - q1l))
    (hm2_in : m2 ∈ subsetsLe (oneS2 order blk c s h vm) (oneUb order vs blk s0Max c s h vm - (q1l + m1.length)))
    (hq1l_le : q1l ≤ s1Act) (hq2l_le : c < 4 → q2l ≤ s2Act)
    (hsum_ub : m1.length + m2.length + q1l + q2l ≤ oneUb order vs blk s0Max c s h vm)
    (hP1_ok : ¬ (q1l ≥ 1 ∧ (8 - s) + q1l > (1 + clAct + (oneBuckets order blk c s h vm).1.length) + s1Act))
    (hpair_l : pairOk (13 - s) q1l (repNat (8 - s) q1l) = true)
    (hm1_any : m1.any (fun p => decide (p.2 + (q1l + m1.length) > (1 + clAct + (oneBuckets order blk c s h vm).1.length) + s1Act + (oneBuckets order blk c s h vm).2.1.length)) = false)
    (hk46_c5 : ¬ (c = 5 ∧ s = 3 ∧ m1.length ≥ 2 ∧ (oneBuckets order blk c s h vm).2.1.length < 6))
    (hpair_l1 : pairOk (13 - s) (q1l + m1.length) (repNat (8 - s) q1l ++ m1.map Prod.snd) = true)
    (hm2_any : m2.any (fun p => decide (p.2 + (q1l + m1.length + m2.length) > (1 + clAct + (oneBuckets order blk c s h vm).1.length) + s1Act + (oneBuckets order blk c s h vm).2.1.length + (oneS2 order blk c s h vm).length)) = false)
    (hk46_c4 : ¬ (c = 4 ∧ s = 3 ∧ order.getD 5 99 ≤ 5 ∧ m2.length ≥ 2 ∧ (oneS2 order blk c s h vm).length < 6))
    (hpair_l12 : pairOk (13 - s) (q1l + m1.length + m2.length) (repNat (8 - s) q1l ++ m1.map Prod.snd ++ m2.map Prod.snd) = true)
    (hpair_l12l : pairOk (13 - s) (q1l + m1.length + m2.length + q2l) (repNat (8 - s) q1l ++ m1.map Prod.snd ++ m2.map Prod.snd ++ repNat (8 - s) q2l) = true) :
    (vm.filter (fun m => m == 2)).length + m1.length ≤ 1 ∧
      oneNextSt vs c mMax noV9 cl s1l s2l vm clAct s1Act s2Act (oneUb order vs blk s0Max c s h vm) m1 m2 q1l q2l ∈ nxtAct := by
  have hctot := oneStepAct_ctot_le order vs blk s0Max c mode mMax s h noV9 cl s1l s2l vm clAct s1Act s2Act nxtAct hact hs hh
  dsimp only [oneStepAct] at hact
  rw [hs, hh, if_neg (Nat.not_lt.mpr hctot), if_neg (by simp [hm0]), if_neg (by simp [hm1])] at hact
  obtain ⟨_, hq1_ex⟩ := foldl_opt_spec_gen hact (fun _ => rfl) fun a1 q1l' a1' h1 =>
    ite_some_eq_some h1 fun h1 => ite_some_eq_some h1 fun h1 =>
      (foldl_opt_spec_gen h1 (fun _ => rfl) fun a2 m1' a2' h2 =>
        ite_some_eq_some h2 fun h2 => ite_some_eq_some h2 fun h2 => ite_some_eq_some h2 fun h2 =>
          some_eq_some_mono (ite_none_eq_some h2) fun x hx =>
            foldl_list_mono' hx fun a3 _ x hx =>
              mem_ite_both hx (mem_ite_both hx (mem_ite_both hx
                (mem_ite_both ((mem_insertDedup _ _ _).mpr (Or.inr hx))
                  (foldl_list_mono' hx fun a4 _ y hy =>
                    mem_ite_both hy ((mem_insertDedup _ _ _).mpr (Or.inr hy))))))).1
  obtain ⟨a1, a1', ha1', hsub1⟩ := hq1_ex q1l (List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_min.mpr ⟨hq1l_le,
    Nat.le_trans (by omega) hsum_ub⟩)))
  dsimp only at ha1'
  rw [if_neg (by rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact hP1_ok),
    if_neg (by rw [hpair_l]; decide)] at ha1'
  obtain ⟨_, hm1_ex⟩ := foldl_opt_spec_gen ha1' (fun _ => rfl) fun a2 m1' a2' h2 =>
    ite_some_eq_some h2 fun h2 => ite_some_eq_some h2 fun h2 => ite_some_eq_some h2 fun h2 =>
      some_eq_some_mono (ite_none_eq_some h2) fun x hx =>
        foldl_list_mono' hx fun a3 _ x hx =>
          mem_ite_both hx (mem_ite_both hx (mem_ite_both hx
            (mem_ite_both ((mem_insertDedup _ _ _).mpr (Or.inr hx))
              (foldl_list_mono' hx fun a4 _ y hy =>
                mem_ite_both hy ((mem_insertDedup _ _ _).mpr (Or.inr hy))))))
  obtain ⟨a2, a2', ha2', hsub2⟩ := hm1_ex m1 hm1_in
  dsimp only at ha2'
  rw [if_neg (by rw [hm1_any]; decide),
    if_neg (by rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, decide_eq_true_eq, decide_eq_true_eq]; rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact hk46_c5 ⟨h1, h2, h3, h4⟩),
    if_neg (by rw [hpair_l1]; decide)] at ha2'
  have hhv1 : (vm.filter (fun m => m == 2)).length + m1.length ≤ 1 := by
    by_contra hgt; rw [if_pos (Nat.lt_of_not_ge hgt)] at ha2'; cases ha2'
  rw [if_neg (Nat.not_lt.mpr hhv1)] at ha2'; cases ha2'
  refine ⟨hhv1, hsub1 _ (hsub2 _ ?_)⟩
  apply foldl_list_hit' m2 hm2_in
  · exact fun a3 _ y hy =>
      mem_ite_both hy (mem_ite_both hy (mem_ite_both hy
        (mem_ite_both ((mem_insertDedup _ _ _).mpr (Or.inr hy))
          (foldl_list_mono' hy fun a4 _ z hz =>
            mem_ite_both hz ((mem_insertDedup _ _ _).mpr (Or.inr hz))))))
  · intro a3; try dsimp only
    rw [if_neg (by rw [hm2_any]; decide),
      if_neg (by rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]; rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩; exact hk46_c4 ⟨h1, h2, h3, h4, h5⟩),
      if_neg (by rw [hpair_l12]; decide)]
    exact oneFinish_mem vs c s mMax noV9 cl s1l s2l vm clAct s1Act s2Act (oneUb order vs blk s0Max c s h vm) m1 m2 q1l q2l
      (q1l + m1.length + m2.length) (repNat (8 - s) q1l ++ m1.map Prod.snd ++ m2.map Prod.snd) a3 (by omega) hq2l_le (Nat.le_trans (by omega) hsum_ub) (fun _ => hpair_l12l)

private lemma length_repNat (x k : ℕ) : (repNat x k).length = k := by
  induction k with
  | zero => rfl
  | succ m ih => simp [repNat, ih]

private lemma mem_repNat (x k y : ℕ) : y ∈ repNat x k ↔ 0 < k ∧ y = x := by
  induction k with
  | zero => simp [repNat]
  | succ m ih =>
      simp only [repNat, List.mem_cons, ih]
      exact ⟨fun h => h.elim (fun rfl => ⟨Nat.succ_pos _, rfl⟩) (fun ⟨_, rfl⟩ => ⟨Nat.succ_pos _, rfl⟩),
        fun ⟨_, rfl⟩ => Or.inl rfl⟩

private lemma top2Sum_pair_le (ds : List ℕ) (M : ℕ)
    (hpair : ∀ i j : Fin ds.length, i ≠ j → ds[i] + ds[j] ≤ M) :
    2 ≤ ds.length → top2Sum ds ≤ M := by
  let step : (ℕ × ℕ) → ℕ → (ℕ × ℕ) := fun ab d =>
    if ab.1 ≤ d then (d, ab.1) else if ab.2 ≤ d then (ab.1, d) else ab
  have hinv : ∀ (l : List ℕ),
      (∀ hl1 : l.length = 1, (l.foldl step (0, 0)).1 = l[0]'(by omega) ∧ (l.foldl step (0, 0)).2 = 0) ∧
      (2 ≤ l.length → ∃ i j : Fin l.length, i ≠ j ∧
        (l.foldl step (0, 0)).1 = l[i] ∧ (l.foldl step (0, 0)).2 = l[j]) := by
    intro l
    induction l using List.reverseRecOn with
    | nil => simp
    | append_singleton l d ih =>
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        set ab := l.foldl step (0, 0)
        constructor
        · intro hlen
          have hln : l = [] := by simpa using hlen
          subst hln; simp [ab, step]
        · intro hlen
          by_cases hl1 : l.length = 1
          · obtain ⟨ha, hb⟩ := ih.1 hl1
            dsimp only [step]; split_ifs with h1 h2
            · refine ⟨⟨l.length, by simp⟩, ⟨0, by simp⟩, by intro h; have : l.length = 0 := congrArg Fin.val h; omega, by simp, ?_⟩
              simp [ha, List.getElem_append_left (by omega : 0 < l.length)]
            · refine ⟨⟨0, by simp⟩, ⟨l.length, by simp⟩, by intro h; have : 0 = l.length := congrArg Fin.val h; omega, ?_, by simp⟩
              simp [ha, List.getElem_append_left (by omega : 0 < l.length)]
            · omega
          · have hl2 : 2 ≤ l.length := by simp at hlen; omega
            obtain ⟨i, j, hij, hi, hj⟩ := ih.2 hl2
            dsimp only [step]; split_ifs with h1 h2
            · refine ⟨⟨l.length, by simp⟩, ⟨i.1, by simp⟩, by intro h; have : l.length = i.1 := congrArg Fin.val h; omega, by simp, ?_⟩
              simp [hi, List.getElem_append_left i.2]
            · refine ⟨⟨i.1, by simp⟩, ⟨l.length, by simp⟩, by intro h; have : i.1 = l.length := congrArg Fin.val h; omega, ?_, by simp⟩
              simp [hi, List.getElem_append_left i.2]
            · refine ⟨⟨i.1, by simp⟩, ⟨j.1, by simp⟩, by intro h; exact hij (Fin.ext (Fin.mk.inj h)), ?_, ?_⟩
              simp [hi, List.getElem_append_left i.2]; simp [hj, List.getElem_append_left j.2]
  intro h2
  obtain ⟨i, j, hij, hi, hj⟩ := (hinv ds).2 h2
  dsimp only [top2Sum]; rw [hi, hj]; exact hpair i j hij

private lemma pairOk_of_le (n q : ℕ) (ds : List ℕ)
    (hpair : ∀ i j : Fin ds.length, i ≠ j → ds[i] + ds[j] + q ≤ n) :
    pairOk n q ds = true := by
  dsimp only [pairOk]
  split_ifs with hlt
  · rfl
  · simp only [decide_eq_true_eq]
    have h2 : 2 ≤ ds.length := by omega
    have hle := top2Sum_pair_le ds (n - q) (fun i j hij => by have := hpair i j hij; omega) h2
    have hq : q ≤ n := by have := hpair ⟨0, by omega⟩ ⟨1, by omega⟩ (by intro h; have : (0 : ℕ) = 1 := congrArg Fin.val h; omega); omega
    omega

private lemma top2Sum_perm {l₁ l₂ : List ℕ} (hp : l₁.Perm l₂) : top2Sum l₁ = top2Sum l₂ := by
  let step : (ℕ × ℕ) → ℕ → (ℕ × ℕ) := fun ab d =>
    if ab.1 ≤ d then (d, ab.1) else if ab.2 ≤ d then (ab.1, d) else ab
  have hge : ∀ (ab : ℕ × ℕ) d, ab.2 ≤ ab.1 → (step ab d).2 ≤ (step ab d).1 := fun ⟨a, b⟩ d h => by
    dsimp only [step]; split_ifs <;> omega
  have hcomm : ∀ (ab : ℕ × ℕ) x y, ab.2 ≤ ab.1 → step (step ab x) y = step (step ab y) x := fun ⟨a, b⟩ x y h => by
    dsimp only [step]; split_ifs <;> first | rfl | (exfalso; omega) | (congr 1 <;> omega)
  have hfold : ∀ {xs ys : List ℕ}, xs.Perm ys → ∀ ab : ℕ × ℕ, ab.2 ≤ ab.1 → xs.foldl step ab = ys.foldl step ab := by
    intro xs ys h; induction h with
    | nil => intro _ _; rfl
    | cons x _ ih => intro ab hab; simp only [List.foldl_cons]; exact ih (step ab x) (hge ab x hab)
    | swap x y l => intro ab hab; simp only [List.foldl_cons]; rw [hcomm ab y x hab]
    | trans _ _ ih1 ih2 => intro ab hab; exact (ih1 ab hab).trans (ih2 ab hab)
  dsimp only [top2Sum]
  have heq := hfold hp (0, 0) (le_refl 0)
  dsimp only [step] at heq; rw [heq]

private lemma pairOk_perm (n q : ℕ) {l₁ l₂ : List ℕ} (hp : l₁.Perm l₂) :
    pairOk n q l₁ = pairOk n q l₂ := by
  dsimp only [pairOk]; rw [hp.length_eq, top2Sum_perm hp]

private lemma mem_subsetsLe_of_filter {α : Type} (l : List α) (p : α → Bool) (k : ℕ)
    (hlen : (l.filter p).length ≤ k) : l.filter p ∈ subsetsLe l k := by
  induction l generalizing k with
  | nil => simp [subsetsLe]
  | cons x xs ih =>
      cases k with
      | zero =>
          have hemp : (x :: xs).filter p = [] := List.eq_nil_of_length_eq_zero (by omega)
          simp [subsetsLe, hemp]
      | succ m =>
          dsimp only [subsetsLe]; rw [List.filter_cons]
          cases hpx : p x
          · simp only [Bool.false_eq_true, ite_false]
            exact List.mem_append_left _ (ih (m + 1) (by simpa [hpx] using hlen))
          · simp only [ite_true]
            exact List.mem_append_right _ (List.mem_map.mpr ⟨xs.filter p,
              ih m (by simp [hpx] at hlen; omega), rfl⟩)

private lemma perm_sortNatAsc (l : List ℕ) : (sortNatAsc l).Perm l := by
  have hins : ∀ x ys, (insAsc x ys).Perm (x :: ys) := fun x ys => by
    induction ys with
    | nil => exact List.Perm.refl _
    | cons y ys ih =>
        dsimp only [insAsc]; split_ifs
        · exact List.Perm.refl _
        · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)
  have hfold : ∀ (xs acc : List ℕ), (xs.foldl (fun a x => insAsc x a) acc).Perm (xs ++ acc) := fun xs => by
    induction xs with
    | nil => intro _; exact List.Perm.refl _
    | cons x xs ih =>
        intro acc; simp only [List.foldl_cons]
        exact (ih (insAsc x acc)).trans ((List.Perm.append_left xs (hins x acc)).trans List.perm_middle)
  simpa [sortNatAsc] using hfold l []

private lemma perm_equiv {α : Type} {l₁ l₂ : List α} (hp : l₁.Perm l₂) :
    ∃ σ : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length, l₁[i] = l₂[σ i] := by
  induction hp with
  | nil => exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | @cons x l₁ l₂ _ ih =>
      obtain ⟨σ, hσ⟩ := ih
      let τ : Fin (l₁.length + 1) ≃ Fin (l₂.length + 1) :=
        { toFun := fun i => Fin.cases 0 (fun j => (σ j).succ) i
          invFun := fun i => Fin.cases 0 (fun j => (σ.symm j).succ) i
          left_inv := fun i => by refine Fin.cases ?_ (fun j => ?_) i <;> simp
          right_inv := fun i => by refine Fin.cases ?_ (fun j => ?_) i <;> simp }
      refine ⟨τ, fun i => ?_⟩
      refine Fin.cases rfl (fun j => by simpa [τ] using hσ j) i
  | @swap x y l =>
      let τ : Fin (l.length + 2) ≃ Fin (l.length + 2) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
      refine ⟨τ, fun i => ?_⟩
      rcases i with ⟨_ | _ | m, hm⟩
      · change y = (x :: y :: l)[(τ ⟨0, hm⟩).1]'(τ ⟨0, hm⟩).2
        have h0 : τ ⟨0, hm⟩ = ⟨1, by omega⟩ := Equiv.swap_apply_left _ _
        rw [h0]; rfl
      · change x = (x :: y :: l)[(τ ⟨1, hm⟩).1]'(τ ⟨1, hm⟩).2
        have h1 : τ ⟨1, hm⟩ = ⟨0, by omega⟩ := Equiv.swap_apply_right _ _
        rw [h1]; rfl
      · change l[m]'(by simpa using hm) = (x :: y :: l)[(τ ⟨m + 2, hm⟩).1]'(τ ⟨m + 2, hm⟩).2
        have hfix : τ ⟨m + 2, hm⟩ = ⟨m + 2, hm⟩ :=
          Equiv.swap_apply_of_ne_of_ne (fun h => by simp at h) (fun h => by simp at h)
        rw [hfix]; rfl
  | trans _ _ ih1 ih2 =>
      obtain ⟨σ1, h1⟩ := ih1; obtain ⟨σ2, h2⟩ := ih2
      exact ⟨σ1.trans σ2, fun i => (h1 i).trans (h2 (σ1 i))⟩

private lemma length_mkBlkList (vs : List ℕ) (c : ℕ) : (mkBlkList vs c).length = vs.sum := by
  induction vs generalizing c with
  | nil => rfl
  | cons cnt rest ih => simp [mkBlkList, length_repNat, ih]

private lemma length_canonVm (vs vm : List ℕ) (hlen : vm.length = vs.sum) :
    (canonVm vs vm).length = vm.length := by
  induction vs generalizing vm with
  | nil =>
      have hnil : vm = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil; rfl
  | cons cnt rest ih =>
      simp only [List.sum_cons] at hlen
      dsimp only [canonVm]
      rw [List.length_append, (perm_sortNatAsc _).length_eq, ih (vm.drop cnt) (by simp; omega)]
      simp; omega

/-- `canonVm vs vm` is a block-preserving permutation of `vm` (assuming `vm.length = vs.sum`)! -/
private lemma canonVm_block_perm (vs : List ℕ) (c0 : ℕ) (vm : List ℕ) (hlen : vm.length = vs.sum) :
    (canonVm vs vm).length = vm.length ∧
    ∃ σ : Fin (canonVm vs vm).length ≃ Fin vm.length,
      (∀ i, (canonVm vs vm)[i] = vm[σ i]) ∧
      (∀ i, (mkBlkList vs c0)[i.1]'(by rw [length_mkBlkList, ← hlen]; exact i.2.trans_eq (length_canonVm vs vm hlen)) =
            (mkBlkList vs c0)[(σ i).1]'(by rw [length_mkBlkList, ← hlen]; exact (σ i).2)) := by
  induction vs generalizing c0 vm with
  | nil =>
      have hnil : vm = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil; exact ⟨rfl, Equiv.refl _, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | cons cnt rest ih =>
      simp only [List.sum_cons] at hlen
      dsimp only [canonVm]
      have htake_len : (vm.take cnt).length = cnt := by simp; omega
      have hdrop_len : (vm.drop cnt).length = rest.sum := by simp; omega
      have hp1 : (sortNatAsc (vm.take cnt)).Perm (vm.take cnt) := perm_sortNatAsc _
      obtain ⟨σ1, hσ1⟩ := perm_equiv hp1
      obtain ⟨hlen2, σ2, hσ2, hblk2⟩ := ih (c0 + 1) (vm.drop cnt) hdrop_len
      have hlen1 : (sortNatAsc (vm.take cnt)).length = cnt := by rw [hp1.length_eq, htake_len]
      have htot_len : (sortNatAsc (vm.take cnt) ++ canonVm rest (vm.drop cnt)).length = vm.length := by
        rw [List.length_append, hlen1, hlen2, hdrop_len, hlen]
      let L1 := sortNatAsc (vm.take cnt)
      let L2 := canonVm rest (vm.drop cnt)
      have hL1 : L1.length = cnt := hlen1
      have hL2_eq : L2.length = (canonVm rest (vm.drop cnt)).length := rfl
      have hL2 : L2.length = rest.sum := hlen2.trans hdrop_len
      have hL12 : (L1 ++ L2).length = vm.length := htot_len
      have hlenA : (L1 ++ L2).length = cnt + L2.length := by rw [List.length_append, hL1]
      have hsub_lt : ∀ i : Fin (L1 ++ L2).length, ¬ i.1 < cnt → i.1 - cnt < L2.length := fun i hi => by have := i.2; omega
      let σ : Fin (L1 ++ L2).length ≃ Fin vm.length :=
        { toFun := fun i =>
            if hi : i.1 < cnt then ⟨(σ1 ⟨i.1, hlen1.symm ▸ hi⟩).1, by have := (σ1 ⟨i.1, hlen1.symm ▸ hi⟩).2; omega⟩
            else ⟨cnt + (σ2 ⟨i.1 - cnt, hsub_lt i hi⟩).1,
              by have := (σ2 ⟨i.1 - cnt, hsub_lt i hi⟩).2; omega⟩
          invFun := fun j =>
            if hj : j.1 < cnt then ⟨(σ1.symm ⟨j.1, htake_len.symm ▸ hj⟩).1,
              by have := (σ1.symm ⟨j.1, htake_len.symm ▸ hj⟩).2; omega⟩
            else ⟨cnt + (σ2.symm ⟨j.1 - cnt, by have := j.2; omega⟩).1,
              by have := (σ2.symm ⟨j.1 - cnt, by have := j.2; omega⟩).2; omega⟩
          left_inv := fun i => by
            dsimp only; split_ifs with hi h1 h2
            · apply Fin.ext; dsimp; exact congrArg Fin.val (σ1.symm_apply_apply _)
            · exfalso; have := (σ1 ⟨i.1, hlen1.symm ▸ hi⟩).2; dsimp only at h1; omega
            · exfalso; dsimp only at h2; omega
            · apply Fin.ext; dsimp
              have hsub : cnt + (σ2 ⟨i.1 - cnt, hsub_lt i hi⟩).1 - cnt =
                  (σ2 ⟨i.1 - cnt, hsub_lt i hi⟩).1 := by omega
              have hinv := congrArg Fin.val (σ2.symm_apply_apply ⟨i.1 - cnt, hsub_lt i hi⟩)
              dsimp at hinv; simp only [hsub, hinv]; omega
          right_inv := fun j => by
            dsimp only; split_ifs with hj h1 h2
            · apply Fin.ext; dsimp; exact congrArg Fin.val (σ1.apply_symm_apply _)
            · exfalso; have := (σ1.symm ⟨j.1, htake_len.symm ▸ hj⟩).2; dsimp only at h1; omega
            · exfalso; dsimp only at h2; omega
            · apply Fin.ext; dsimp
              have hsub : cnt + (σ2.symm ⟨j.1 - cnt, by have := j.2; omega⟩).1 - cnt =
                  (σ2.symm ⟨j.1 - cnt, by have := j.2; omega⟩).1 := by omega
              have hinv := congrArg Fin.val (σ2.apply_symm_apply ⟨j.1 - cnt, by have := j.2; omega⟩)
              dsimp at hinv; simp only [hsub, hinv]; omega }
      have hσ_lt : ∀ i : Fin (L1 ++ L2).length, (hi : i.1 < cnt) →
          σ i = ⟨(σ1 ⟨i.1, hlen1.symm ▸ hi⟩).1, by have := (σ1 ⟨i.1, hlen1.symm ▸ hi⟩).2; omega⟩ := fun i hi => by
        show (if h : i.1 < cnt then _ else _) = _; rw [dif_pos hi]
      have hσ_ge : ∀ i : Fin (L1 ++ L2).length, (hi : ¬ i.1 < cnt) →
          σ i = ⟨cnt + (σ2 ⟨i.1 - cnt, hsub_lt i hi⟩).1,
            by have := (σ2 ⟨i.1 - cnt, hsub_lt i hi⟩).2; omega⟩ := fun i hi => by
        show (if h : i.1 < cnt then _ else _) = _; rw [dif_neg hi]
      have hrep_len : (repNat c0 cnt ++ mkBlkList rest (c0 + 1)).length = cnt + rest.sum := by
        rw [List.length_append, length_repNat, length_mkBlkList]
      refine ⟨htot_len, σ, fun i => ?_, fun i => ?_⟩
      · change (L1 ++ L2)[i.1]'i.2 = vm[(σ i).1]'(σ i).2
        by_cases hi : i.1 < cnt
        · rw [hσ_lt i hi]; dsimp only
          rw [List.getElem_append_left (by dsimp only [L1]; omega)]
          exact (hσ1 ⟨i.1, hlen1.symm ▸ hi⟩).trans List.getElem_take
        · rw [hσ_ge i hi]; dsimp only
          rw [List.getElem_append_right (by dsimp only [L1]; omega)]
          have h2 : L2[i.1 - cnt]'(hsub_lt i hi) = vm[cnt + (σ2 ⟨i.1 - cnt, hsub_lt i hi⟩).1]'(by have := (σ2 ⟨i.1 - cnt, hsub_lt i hi⟩).2; omega) :=
            (hσ2 ⟨i.1 - cnt, hsub_lt i hi⟩).trans List.getElem_drop
          have hidx : i.1 - L1.length = i.1 - cnt := by dsimp only [L1]; omega
          simpa only [hidx] using h2
      · change (repNat c0 cnt ++ mkBlkList rest (c0 + 1))[i.1]'(by have := i.2; omega) =
          (repNat c0 cnt ++ mkBlkList rest (c0 + 1))[(σ i).1]'(by have := (σ i).2; omega)
        by_cases hi : i.1 < cnt
        · have hσv : (σ i).1 = (σ1 ⟨i.1, hlen1.symm ▸ hi⟩).1 := congrArg Fin.val (hσ_lt i hi)
          simp only [hσv]
          have h1 : (repNat c0 cnt ++ mkBlkList rest (c0 + 1))[i.1]'(by omega) = c0 := by
            rw [List.getElem_append_left (by rw [length_repNat]; exact hi)]
            exact ((mem_repNat c0 cnt _).mp (List.getElem_mem _)).2
          have h2 : (repNat c0 cnt ++ mkBlkList rest (c0 + 1))[(σ1 ⟨i.1, hlen1.symm ▸ hi⟩).1]'(by have := (σ1 ⟨i.1, hlen1.symm ▸ hi⟩).2; omega) = c0 := by
            rw [List.getElem_append_left (by rw [length_repNat]; have := (σ1 ⟨i.1, hlen1.symm ▸ hi⟩).2; omega)]
            exact ((mem_repNat c0 cnt _).mp (List.getElem_mem _)).2
          exact h1.trans h2.symm
        · have hσv : (σ i).1 = cnt + (σ2 ⟨i.1 - cnt, hsub_lt i hi⟩).1 := congrArg Fin.val (hσ_ge i hi)
          simp only [hσv]
          rw [List.getElem_append_right (by rw [length_repNat]; omega),
            List.getElem_append_right (by rw [length_repNat]; omega)]
          simp only [length_repNat, Nat.add_sub_cancel_left]
          exact hblk2 ⟨i.1 - cnt, hsub_lt i hi⟩

private lemma perm_sortSvDesc (l : List (ℕ × ℕ)) : (sortSvDesc l).Perm l := by
  have hins : ∀ x ys, (insSvDesc x ys).Perm (x :: ys) := fun x ys => by
    induction ys with
    | nil => exact List.Perm.refl _
    | cons y ys ih =>
        dsimp only [insSvDesc]; split_ifs
        · exact List.Perm.refl _
        · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)
  have hfold : ∀ (xs acc : List (ℕ × ℕ)), (xs.foldl (fun a x => insSvDesc x a) acc).Perm (xs ++ acc) := fun xs => by
    induction xs with
    | nil => intro _; exact List.Perm.refl _
    | cons x xs ih =>
        intro acc; simp only [List.foldl_cons]
        exact (ih (insSvDesc x acc)).trans ((List.Perm.append_left xs (hins x acc)).trans List.perm_middle)
  simpa [sortSvDesc] using hfold l []

private lemma perm_sortSvAscV (l : List (ℕ × ℕ)) : (sortSvAscV l).Perm l := by
  have hins : ∀ x ys, (insSvAscV x ys).Perm (x :: ys) := fun x ys => by
    induction ys with
    | nil => exact List.Perm.refl _
    | cons y ys ih =>
        dsimp only [insSvAscV]; split_ifs
        · exact List.Perm.refl _
        · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)
  have hfold : ∀ (xs acc : List (ℕ × ℕ)), (xs.foldl (fun a x => insSvAscV x a) acc).Perm (xs ++ acc) := fun xs => by
    induction xs with
    | nil => intro _; exact List.Perm.refl _
    | cons x xs ih =>
        intro acc; simp only [List.foldl_cons]
        exact (ih (insSvAscV x acc)).trans ((List.Perm.append_left xs (hins x acc)).trans List.perm_middle)
  simpa [sortSvAscV] using hfold l []

private lemma perm_sortSvSixFirst (l : List (ℕ × ℕ)) : (sortSvSixFirst l).Perm l := by
  have hins : ∀ x ys, (insSvSixFirst x ys).Perm (x :: ys) := fun x ys => by
    induction ys with
    | nil => exact List.Perm.refl _
    | cons y ys ih =>
        dsimp only [insSvSixFirst]; split_ifs
        · exact List.Perm.refl _
        · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)
  have hfold : ∀ (xs acc : List (ℕ × ℕ)), (xs.foldl (fun a x => insSvSixFirst x a) acc).Perm (xs ++ acc) := fun xs => by
    induction xs with
    | nil => intro _; exact List.Perm.refl _
    | cons x xs ih =>
        intro acc; simp only [List.foldl_cons]
        exact (ih (insSvSixFirst x acc)).trans ((List.Perm.append_left xs (hins x acc)).trans List.perm_middle)
  simpa [sortSvSixFirst] using hfold l []

private lemma perm_swap23 {α : Type} (l : List α) : (swap23 l).Perm l := by
  match l with
  | [a, b, c, d, e, f] =>
      dsimp only [swap23]
      exact List.Perm.cons a (List.Perm.cons b (List.Perm.swap c d [e, f]))
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      exact List.Perm.refl _

private lemma mem_genSvRec (ss : List ℕ) (remH : ℕ) (cur pairs : List (ℕ × ℕ))
    (hss : pairs.map Prod.fst = ss) (hsum : (pairs.map Prod.snd).sum ≤ remH)
    (hvc : ∀ p ∈ pairs, p.2 ≤ maxVc6 p.1) :
    sortSvDesc (pairs.reverse ++ cur) ∈ genSvRec ss remH cur := by
  induction ss generalizing remH cur pairs with
  | nil =>
      have hnil : pairs = [] := List.eq_nil_of_length_eq_zero (by have := congrArg List.length hss; simpa using this)
      subst hnil; simp [genSvRec]
  | cons sc rest ih =>
      cases pairs with
      | nil => simp at hss
      | cons p prest =>
          simp only [List.map_cons, List.cons.injEq] at hss
          obtain ⟨hp1, hrest⟩ := hss
          have hp2_le : p.2 ≤ Nat.min remH (maxVc6 sc) :=
            Nat.le_min.mpr ⟨by simp at hsum; omega, hp1 ▸ hvc p (List.mem_cons_self ..)⟩
          have hgoal : sortSvDesc ((p :: prest).reverse ++ cur) = sortSvDesc (prest.reverse ++ ((sc, p.2) :: cur)) := by
            cases p with | mk a b => dsimp at hp1; subst hp1; simp [List.reverse_cons, List.append_assoc]
          rw [hgoal]; dsimp only [genSvRec]
          refine foldl_list_hit (fun res v => (genSvRec rest (remH - v) ((sc, v) :: cur)).foldl (fun a x => insertDedup x a) res)
            (fun a b x hx => (foldl_insertDedup_mem _ a x).mpr (Or.inl hx))
            (List.range (Nat.min remH (maxVc6 sc) + 1)) [] p.2 (List.mem_range.mpr (Nat.lt_succ_of_le hp2_le)) _ fun a => ?_
          exact (foldl_insertDedup_mem _ a _).mpr (Or.inr (ih (remH - p.2) ((sc, p.2) :: cur) prest hrest
            (by simp at hsum; omega) (fun q hq => hvc q (List.mem_cons_of_mem _ hq))))

private lemma sortSvDesc_perm_eq {l₁ l₂ : List (ℕ × ℕ)} (hp : l₁.Perm l₂) :
    sortSvDesc l₁ = sortSvDesc l₂ := by
  have hrel : ∀ (xs : List (ℕ × ℕ)), (sortSvDesc xs).Pairwise (fun x y => y.1 < x.1 ∨ (y.1 = x.1 ∧ y.2 ≤ x.2)) := by
    have hins : ∀ (x : ℕ × ℕ) (ys : List (ℕ × ℕ)), ys.Pairwise (fun a b => b.1 < a.1 ∨ (b.1 = a.1 ∧ b.2 ≤ a.2)) →
        (insSvDesc x ys).Pairwise (fun a b => b.1 < a.1 ∨ (b.1 = a.1 ∧ b.2 ≤ a.2)) := fun x ys => by
      induction ys with
      | nil => intro _; exact List.pairwise_singleton _ _
      | cons y ys ih =>
          intro hpw; obtain ⟨hy, hys⟩ := List.pairwise_cons.mp hpw
          dsimp only [insSvDesc]; split_ifs with hxy
          · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, hpw⟩
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hxy
            rcases List.mem_cons.mp hz with rfl | hzm
            · rcases hxy with h | ⟨h1, h2⟩; exact Or.inl h; exact Or.inr ⟨h1, le_of_lt h2⟩
            · rcases hy z hzm with h | ⟨h1, h2⟩ <;> rcases hxy with h' | ⟨h1', h2'⟩ <;> omega
          · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih hys⟩
            have hzm : z ∈ x :: ys := by
              have hperm : ∀ xs : List (ℕ × ℕ), (insSvDesc x xs).Perm (x :: xs) := fun xs => by
                induction xs with
                | nil => exact List.Perm.refl _
                | cons w ws ihw =>
                    dsimp only [insSvDesc]; split_ifs; exact List.Perm.refl _
                    exact (List.Perm.cons w ihw).trans (List.Perm.swap x w ws)
              exact (hperm ys).subset hz
            rcases List.mem_cons.mp hzm with rfl | hz'
            · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_and, not_lt] at hxy
              by_cases h1 : z.1 < y.1; exact Or.inl h1
              have heq : z.1 = y.1 := by omega
              exact Or.inr ⟨heq, hxy.2 heq.symm⟩
            · exact hy z hz'
    have hfold : ∀ (xs acc : List (ℕ × ℕ)), acc.Pairwise (fun a b => b.1 < a.1 ∨ (b.1 = a.1 ∧ b.2 ≤ a.2)) →
        (xs.foldl (fun a x => insSvDesc x a) acc).Pairwise (fun a b => b.1 < a.1 ∨ (b.1 = a.1 ∧ b.2 ≤ a.2)) := fun xs => by
      induction xs with
      | nil => intro acc h; exact h
      | cons x xs ih => intro acc h; exact ih (insSvDesc x acc) (hins x acc h)
    intro xs; simpa [sortSvDesc] using hfold xs [] List.Pairwise.nil
  have hperm : (sortSvDesc l₁).Perm (sortSvDesc l₂) := (perm_sortSvDesc l₁).trans (hp.trans (perm_sortSvDesc l₂).symm)
  exact List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => by
    cases a; cases b; dsimp at h1 h2; ext <;> omega) (hrel l₁) (hrel l₂) hperm

private lemma sortNatDesc_perm_sorted (l : List ℕ) :
    (sortNatDesc l).Perm l ∧ (sortNatDesc l).Pairwise (· ≥ ·) := by
  have hins : ∀ x ys, (insDesc x ys).Perm (x :: ys) ∧ (ys.Pairwise (· ≥ ·) → (insDesc x ys).Pairwise (· ≥ ·)) := fun x ys => by
    induction ys with
    | nil => exact ⟨List.Perm.refl _, fun _ => List.pairwise_singleton _ _⟩
    | cons y ys ih =>
        dsimp only [insDesc]; split_ifs with hxy
        · refine ⟨List.Perm.refl _, fun hp => ?_⟩
          obtain ⟨hy_ge, _⟩ := List.pairwise_cons.mp hp
          exact List.pairwise_cons.mpr ⟨fun z hz => (List.mem_cons.mp hz).elim (· ▸ hxy) (fun hzm => le_trans (hy_ge z hzm) hxy), hp⟩
        · refine ⟨(List.Perm.cons y ih.1).trans (List.Perm.swap x y ys), fun hp => ?_⟩
          obtain ⟨hy_ge, hys_p⟩ := List.pairwise_cons.mp hp
          exact List.pairwise_cons.mpr ⟨fun z hz => (List.mem_cons.mp (ih.1.subset hz)).elim (fun rfl => by omega) (hy_ge z), ih.2 hys_p⟩
  have hfold : ∀ (xs acc : List ℕ), acc.Pairwise (· ≥ ·) →
      (xs.foldl (fun a x => insDesc x a) acc).Perm (xs ++ acc) ∧ (xs.foldl (fun a x => insDesc x a) acc).Pairwise (· ≥ ·) := fun xs => by
    induction xs with
    | nil => intro acc h; exact ⟨List.Perm.refl _, h⟩
    | cons x xs ih =>
        intro acc h; obtain ⟨hp, hs⟩ := ih (insDesc x acc) ((hins x acc).2 h)
        exact ⟨hp.trans ((List.Perm.append_left xs (hins x acc).1).trans List.perm_middle), hs⟩
  simpa [sortNatDesc] using hfold l [] List.Pairwise.nil

private lemma card_V10_le_maxV10Both (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5) (hW12 : (Wset L).card = 12)
    (hno5 : ¬ ∃ c3 : ↑(L3 L) → Fin 5, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c3 : ↑(L3 L) → Fin 6) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (ord : Fin 6 ≃ Fin 6) :
    (V10 L).card ≤ maxV10Both (List.ofFn fun i : Fin 6 => (supp L c3 (ord i)).card) := by
  set prof := List.ofFn fun i : Fin 6 => (supp L c3 (ord i)).card
  have hsum_eq : ∀ g : ℕ → ℕ, (prof.map g).sum = ∑ c : Fin 6, g (supp L c3 c).card := fun g => by
    dsimp only [prof]; rw [List.map_ofFn, List.sum_ofFn]
    exact Equiv.sum_comp ord (fun c => g (supp L c3 c).card)
  have hprof_sum : prof.sum = ∑ c : Fin 6, (supp L c3 c).card := by simpa using hsum_eq id
  have hpart_L3 : ∀ f : Finset (Fin 13) → ℕ, ∑ c : Fin 6, ∑ b ∈ colorClass L c3 c, f b = ∑ b ∈ L3 L, f b := fun f => by
    rw [← Finset.sum_biUnion]
    · congr 1; ext b; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, colorClass, Finset.mem_filter]
      exact ⟨fun ⟨_, hb, _⟩ => hb, fun hb => ⟨c3 ⟨b, Finset.mem_filter.mpr hb⟩, hb, hb, rfl⟩⟩
    · intro c₁ _ c₂ _ hne; refine Finset.disjoint_left.mpr fun b h1 h2 => ?_
      obtain ⟨_, hb1, hc1⟩ := Finset.mem_filter.mp h1; obtain ⟨_, hb2, hc2⟩ := Finset.mem_filter.mp h2
      exact hne (hc1.symm.trans hc2)
  have hhb_lb : (prof.map minHb6).sum ≤ (V10 L).card + (12 - (V10 L).card) * (11 - (V10 L).card) / 2 := by
    rw [hsum_eq]
    have h1 := (sharp_and_hb_V10_bounds L hsize hlin hcov hW12).1; rw [← hpart_L3] at h1
    exact (Finset.sum_le_sum fun c _ => (color_table_bounds L hle5 hW12 hno5 c3 hc3 c).2.1).trans h1
  have hsh_lb : (prof.map minSharp6).sum ≤ 2 * (V10 L).card + (12 - (V10 L).card) * (11 - (V10 L).card) / 2 := by
    rw [hsum_eq]
    have h1 := (sharp_and_hb_V10_bounds L hsize hlin hcov hW12).2; rw [← hpart_L3] at h1
    exact (Finset.sum_le_sum fun c _ => (color_table_bounds L hle5 hW12 hno5 c3 hc3 c).2.2.1).trans h1
  have h4h : 4 * (V10 L).card + prof.sum ≤ 60 := by
    rw [hprof_sum]; have := sum_supp_V10_M_bound L hsize hlin hcov hW12 c3 hc3; omega
  have hV10_le12 : (V10 L).card ≤ 12 := by have := Finset.card_le_card (V10_subset_W L hsize hlin hcov); omega
  have hV10_le_vc : (V10 L).card ≤ (prof.map maxVc6).sum := by
    rw [hsum_eq]
    have hpart : (V10 L).card = ∑ c : Fin 6, (V10 L ∩ supp L c3 c).card := by
      have hbi : Finset.univ.biUnion (fun c : Fin 6 => V10 L ∩ supp L c3 c) = V10 L := by
        ext v; rw [Finset.mem_biUnion]
        constructor
        · rintro ⟨_, _, hv⟩; exact (Finset.mem_inter.mp hv).1
        · intro hv
          obtain ⟨b, hbL, hvb⟩ := Finset.mem_biUnion.mp (V10_subset_W L hsize hlin hcov hv)
          exact ⟨c3 ⟨b, hbL⟩, Finset.mem_univ _, Finset.mem_inter.mpr ⟨hv, (mem_supp_iff L c3 _ v).mpr ⟨⟨b, hbL⟩, hvb, rfl⟩⟩⟩
      have hpd : ((Finset.univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint (fun c => V10 L ∩ supp L c3 c) := by
        intro c₁ _ c₂ _ hne; refine Finset.disjoint_left.mpr fun v h1 h2 => ?_
        have hd10 : deg2 L v = 10 := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).1).2
        obtain ⟨B, _, _, huniq, _, _⟩ := unique_block_of_deg2_ge_9 L hsize hlin hcov (V10_subset_W L hsize hlin hcov (Finset.mem_inter.mp h1).1) (by omega)
        obtain ⟨A1, hv1, hc1⟩ := (mem_supp_iff L c3 c₁ v).mp (Finset.mem_inter.mp h1).2
        obtain ⟨A2, hv2, hc2⟩ := (mem_supp_iff L c3 c₂ v).mp (Finset.mem_inter.mp h2).2
        exact hne (hc1.symm.trans ((Subtype.ext ((huniq A1.1 A1.2 hv1).trans (huniq A2.1 A2.2 hv2).symm)) ▸ hc2))
      calc (V10 L).card = (Finset.univ.biUnion fun c : Fin 6 => V10 L ∩ supp L c3 c).card := by rw [hbi]
        _ = ∑ c : Fin 6, (V10 L ∩ supp L c3 c).card := Finset.card_biUnion hpd
    rw [hpart]; exact Finset.sum_le_sum fun c _ => max_vc_bound L hsize hlin hcov hle5 hW12 hno5 c3 hc3 c
  dsimp only [maxV10Both]
  set p : ℕ → Bool := fun h =>
    (prof.map minHb6).sum ≤ h + (12 - h) * (11 - h) / 2 &&
    (prof.map minSharp6).sum ≤ 2 * h + (12 - h) * (11 - h) / 2 &&
    4 * h + prof.sum ≤ 60
  have hrange_ge : ∀ (m : ℕ), ∀ h < m, p h = true →
      h ≤ (List.range m).foldl (fun best k => if p k then k else best) 0 := fun m => by
    induction m with
    | zero => intro h hh; omega
    | succ r ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        intro h hh hph
        by_cases hhr : h = r; subst hhr; rw [if_pos hph]
        have hle := ih h (by omega) hph; split_ifs <;> omega
  exact hrange_ge (Nat.min 12 (prof.map maxVc6).sum + 1) (V10 L).card
    (Nat.lt_succ_of_le (Nat.le_min.mpr ⟨hV10_le12, hV10_le_vc⟩)) (by dsimp only [p]; simp [hhb_lb, hsh_lb, h4h])

/- ============================================================================
   SECTION 3: SOUNDNESS OF `runOne` (`one_sound`) & `OMA.solution`
   ============================================================================ -/

/-- When every color has `s_c ∈ {3, 6}`, every block of `L3 L` has size 3, so `V9 L = ∅`
and every `v ∈ Mset L` has `deg2 L v = 8` and `tVert L v = 2`! -/
private lemma noV9_of_s36 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (c3 : ↑(L3 L) → Fin 6) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hs36 : ∀ c : Fin 6, (supp L c3 c).card = 3 ∨ (supp L c3 c).card = 6) :
    (∀ b ∈ L3 L, b.card = 3) ∧ V9 L = ∅ ∧ (∀ v ∈ Mset L, deg2 L v = 8 ∧ tVert L v = 2) := by
  have hall3 : ∀ b ∈ L3 L, b.card = 3 := fun b hbL => by
    have h3 : 3 ≤ b.card := (Finset.mem_filter.mp hbL).2
    have h5 := hle5 b (Finset.mem_filter.mp hbL).1
    by_contra hne
    have hge4 : 4 ≤ b.card := by omega
    set c := c3 ⟨b, hbL⟩
    have hbc : b ∈ colorClass L c3 c := Finset.mem_filter.mpr ⟨hbL, hbL, rfl⟩
    have hcs := card_supp_eq_sum L c3 hc3 c
    rw [← Finset.add_sum_erase _ Finset.card hbc] at hcs
    have hrem0 : ((colorClass L c3 c).erase b).card = 0 := by
      by_contra hpos
      obtain ⟨b', hb'⟩ := Finset.card_pos.mp (by omega : 0 < ((colorClass L c3 c).erase b).card)
      have hb'3 : 3 ≤ b'.card := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb')).1).2
      have hge3 : 3 ≤ ∑ x ∈ (colorClass L c3 c).erase b, x.card :=
        hb'3.trans (Finset.single_le_sum (f := fun x : Finset (Fin 13) => x.card) (fun _ _ => Nat.zero_le _) hb')
      rcases hs36 c with h3c | h6c <;> omega
    have hemp : (colorClass L c3 c).erase b = ∅ := Finset.card_eq_zero.mp hrem0
    rw [hemp, Finset.sum_empty, add_zero] at hcs
    rcases hs36 c with h3c | h6c <;> omega
  have hV9 : V9 L = ∅ := by
    ext v; simp only [V9, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro hd9
    have hsum := deg2_add_sum_L3 L hsize hlin hcov v
    rw [Finset.sum_congr rfl fun b hb => by rw [hall3 b (Finset.mem_filter.mp hb).1],
      Finset.sum_const, smul_eq_mul] at hsum; omega
  refine ⟨hall3, hV9, fun v hvM => ?_⟩
  have hd8 : deg2 L v = 8 := by
    rcases Finset.mem_union.mp hvM with h9 | h8
    · rw [hV9] at h9; exact (Finset.notMem_empty _ h9).elim
    · exact (Finset.mem_filter.mp h8).2
  have hsum := deg2_add_sum_L3 L hsize hlin hcov v
  rw [Finset.sum_congr rfl fun b hb => by rw [hall3 b (Finset.mem_filter.mp hb).1],
    Finset.sum_const, smul_eq_mul] at hsum
  exact ⟨hd8, by dsimp only [tVert]; omega⟩

private def OneInv (L : Finset (Finset (Fin 13))) (u : Fin 13)
    (c3 : ↑(L3 L) → Fin 6) (ord : Fin 6 ≃ Fin 6) (mMax : ℕ) (noV9 : Bool)
    (h : ℕ) (blkFin : Fin h → Fin 6)
    (missBefore : (Fin 6 → Finset (Finset (Fin 13))) → ℕ → Fin 13 → ℕ)
    (remAvail : ℕ → Fin 13 → ℕ)
    (c : ℕ) (N : Fin 6 → Finset (Finset (Fin 13)))
    (Clo S1lo S2lo : Finset (Fin 13)) (st : OneSt) : Prop :=
  let (cl, s1l, s2l, vm) := st
  Compat L c3 N ∧
  (∀ j : Fin 6, c ≤ j.1 → N (ord j) = ∅) ∧
  (∀ j : Fin 6, j.1 < c → ∃ e ∈ N (ord j), u ∈ e) ∧
  Clo ⊆ Mset L ∧ S1lo ⊆ Mset L ∧ S2lo ⊆ Mset L ∧
  Disjoint Clo S1lo ∧ Disjoint Clo S2lo ∧ Disjoint S1lo S2lo ∧
  Clo.card = cl ∧ S1lo.card = s1l ∧ (c < 4 → S2lo.card ≤ s2l) ∧
  (noV9 = false → ∀ v ∈ Mset L, 8 ≤ degR L N v →
    missBefore N c v ≤ 3 ∧
    (v ∈ Clo → missBefore N c v = 3) ∧
    (v ∈ S1lo → missBefore N c v = 2) ∧
    (v ∈ S2lo → missBefore N c v = 1) ∧
    (v ∉ Clo → c < 6 → missBefore N c v ≤ 2) ∧
    (v ∉ Clo → v ∉ S1lo → c < 5 → missBefore N c v ≤ 1) ∧
    (v ∉ Clo → v ∉ S1lo → v ∉ S2lo → c < 4 → missBefore N c v = 0)) ∧
  (noV9 = true →
    cl + s1l + s2l ≤ mMax ∧
    Clo = ((Mset L).filter fun v => 8 ≤ degR L N v ∧ remAvail c v = 1) ∧
    S1lo = ((Mset L).filter fun v => 8 ≤ degR L N v ∧ remAvail c v = 2) ∧
    S2lo = (if c < 4 then (Mset L).filter fun v => 8 ≤ degR L N v ∧ remAvail c v = 3 else ∅) ∧
    ∀ v ∈ Mset L, 8 ≤ degR L N v → 1 ≤ remAvail c v) ∧
  vm.length = h ∧
  (∃ vOf : Fin h ≃ V10 L,
    (∀ i : Fin h, (vOf i).1 ∈ supp L c3 (ord (blkFin i))) ∧
    (∀ i : Fin h,
      ((c ≤ 4 ∨ (c = 5 ∧ (blkFin i).1 ≠ 5)) → vm.getD i.1 0 = missBefore N c (vOf i).1) ∧
      ((vm.getD i.1 0 = 0 ∧ missBefore N c (vOf i).1 ≤ 1) ∨ vm.getD i.1 0 = missBefore N c (vOf i).1))) ∧
  (∀ v ∈ V10 L, missBefore N c v ≤ 2) ∧
  ((V10 L).filter fun v => missBefore N c v = 2).card ≤ 1

set_option maxHeartbeats 8000000 in
/-- Soundness of `runOne` for any color ordering `ord : Fin 6 ≃ Fin 6` with all `s_c ≤ s0Max ≤ 9`! -/
private lemma one_sound (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h55 : 55 ≤ L.card) (hle5 : ∀ b ∈ L, b.card ≤ 5) (hW12 : (Wset L).card = 12)
    (u : Fin 13) (hu_notW : u ∉ Wset L)
    (hno5 : ¬ ∃ c3 : ↑(L3 L) → Fin 5, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c3 : ↑(L3 L) → Fin 6) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hmax : ∀ c3' : ↑(L3 L) → Fin 6, (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B) →
      ∑ c : Fin 6, (supp L c3' c).card ^ 2 ≤ ∑ c : Fin 6, (supp L c3 c).card ^ 2)
    (ord : Fin 6 ≃ Fin 6) (s0Max mMax : ℕ) (noV9 : Bool) (modes : List ℕ)
    (hs_le_s0 : ∀ i : Fin 6, (supp L c3 (ord i)).card ≤ s0Max) (hs0_le9 : s0Max ≤ 9)
    (hmMax : (Mset L).card ≤ mMax)
    (hnoV9_spec : noV9 = true → ∀ v ∈ Mset L, deg2 L v = 8 ∧ tVert L v = 2)
    (hok : runOne (List.ofFn fun i : Fin 6 => (supp L c3 (ord i)).card)
      (List.ofFn fun i : Fin 6 => (V10 L ∩ supp L c3 (ord i)).card) s0Max mMax noV9 modes = true) :
    ∃ N : Fin 6 → Finset (Finset (Fin 13)),
      Compat L c3 N ∧ (∀ v : Fin 13, degR L N v ≤ 7) ∧ (Hset L c3 N).card ≤ 1 ∧
      (u ∈ T7 L N → (Finset.univ.filter fun c : Fin 6 => 4 ≤ (supp L c3 c).card).card ≤ 3) := by
  set order := List.ofFn fun i : Fin 6 => (supp L c3 (ord i)).card
  set vs := List.ofFn fun i : Fin 6 => (V10 L ∩ supp L c3 (ord i)).card
  set h := vs.sum
  set blk := mkBlkList vs 0
  have hE2_L2 : ∀ e ∈ L2 L, e.card = 2 := fun e he => (Finset.mem_filter.mp he).2
  have hV10_subW := V10_subset_W L hsize hlin hcov
  have hM_subW := Mset_subset_W L hsize hlin hcov
  have hV10_M_dj : Disjoint (V10 L) (Mset L) := Finset.disjoint_left.mpr fun v h1 h2 => by
    have := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_union.mp h2 with h | h <;> have := (Finset.mem_filter.mp h).2 <;> omega
  have hs_ge3 : ∀ i : Fin 6, 3 ≤ (supp L c3 (ord i)).card := fun i => (supp_card_bounds L hW12 hno5 c3 hc3 (ord i)).1
  have horder_get : ∀ i : Fin 6, order.getD i.1 3 = (supp L c3 (ord i)).card := fun i => by
    dsimp only [order]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.2), Option.getD_some, List.getElem_ofFn]
  have horder_get0 : ∀ i : Fin 6, order.getD i.1 0 = (supp L c3 (ord i)).card := fun i => by
    dsimp only [order]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.2), Option.getD_some, List.getElem_ofFn]
  have horder_get99 : ∀ i : Fin 6, order.getD i.1 99 = (supp L c3 (ord i)).card := fun i => by
    dsimp only [order]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.2), Option.getD_some, List.getElem_ofFn]
  have hvs_get : ∀ i : Fin 6, vs.getD i.1 0 = (V10 L ∩ supp L c3 (ord i)).card := fun i => by
    dsimp only [vs]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.2), Option.getD_some, List.getElem_ofFn]
  have hV10_uniq : ∀ v ∈ V10 L, ∃! j : Fin 6, v ∈ supp L c3 (ord j) := fun v hv => by
    have hd10 : deg2 L v = 10 := (Finset.mem_filter.mp hv).2
    obtain ⟨B, hBL, hvB, huniq, _, _⟩ := unique_block_of_deg2_ge_9 L hsize hlin hcov (hV10_subW hv) (by omega)
    refine ⟨ord.symm (c3 ⟨B, hBL⟩), by dsimp only; rw [Equiv.apply_symm_apply]; exact (mem_supp_iff L c3 _ v).mpr ⟨⟨B, hBL⟩, hvB, rfl⟩,
      fun j hj => by
        obtain ⟨A, hvA, hAc⟩ := (mem_supp_iff L c3 (ord j) v).mp hj
        have hAB : A = ⟨B, hBL⟩ := Subtype.ext (huniq A.1 A.2 hvA)
        rw [hAB] at hAc; exact ord.injective (by rw [Equiv.apply_symm_apply, hAc])⟩
  have hV10_card : (V10 L).card = h := by
    dsimp only [h, vs]; rw [List.sum_ofFn]
    have hbi : Finset.univ.biUnion (fun i : Fin 6 => V10 L ∩ supp L c3 (ord i)) = V10 L := by
      ext v; rw [Finset.mem_biUnion]
      exact ⟨fun ⟨_, _, hv⟩ => (Finset.mem_inter.mp hv).1, fun hv => by
        obtain ⟨j, hj, _⟩ := hV10_uniq v hv
        exact ⟨j, Finset.mem_univ _, Finset.mem_inter.mpr ⟨hv, hj⟩⟩⟩
    have hpd : ((Finset.univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint (fun i => V10 L ∩ supp L c3 (ord i)) :=
      fun i₁ _ i₂ _ hne => Finset.disjoint_left.mpr fun v h1 h2 =>
        hne (((hV10_uniq v (Finset.mem_inter.mp h1).1).unique (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2))
    calc (V10 L).card = (Finset.univ.biUnion fun i : Fin 6 => V10 L ∩ supp L c3 (ord i)).card := by rw [hbi]
      _ = ∑ i : Fin 6, (V10 L ∩ supp L c3 (ord i)).card := Finset.card_biUnion hpd
  have hblk_len : blk.length = h := length_mkBlkList vs 0
  have hblk_lt6 : ∀ i : Fin h, blk.getD i.1 0 < 6 := fun i => by
    have hi_lt : i.1 < blk.length := by omega
    have hmem : blk[i.1]'hi_lt ∈ blk := List.getElem_mem _
    have hlt : ∀ (l : List ℕ) (k : ℕ), ∀ x ∈ mkBlkList l k, k ≤ x ∧ x < k + l.length := fun l => by
      induction l with
      | nil => intro _ _ hx; cases hx
      | cons cnt rest ih =>
          intro k x hx; simp only [mkBlkList, List.mem_append, mem_repNat, List.length_cons] at hx ⊢
          rcases hx with ⟨_, rfl⟩ | hx'
          · omega
          · have := ih (k + 1) x hx'; omega
    have h1 := hlt vs 0 _ hmem
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt, Option.getD_some]
    have hlen6 : vs.length = 6 := List.length_ofFn; omega
  let blkFin (i : Fin h) : Fin 6 := ⟨blk.getD i.1 0, hblk_lt6 i⟩
  -- Build initial block-aligned bijection vOf0 : Fin h ≃ V10 L!
  have hex_vOf0 : ∃ vOf : Fin h ≃ V10 L, ∀ i : Fin h, (vOf i).1 ∈ supp L c3 (ord (blkFin i)) := by
    have hcnt_blk : ∀ j : Fin 6, (Finset.univ.filter fun i : Fin h => blkFin i = j).card = (V10 L ∩ supp L c3 (ord j)).card := fun j => by
      have hcnt : ∀ (l : List ℕ) (k x : ℕ), (mkBlkList l k).count x = if k ≤ x ∧ x < k + l.length then l.getD (x - k) 0 else 0 := fun l => by
        induction l with
        | nil => intro k x; simp [mkBlkList]
        | cons cnt rest ih =>
            intro k x; simp only [mkBlkList, List.count_append, ih, List.length_cons]
            have hrep : (repNat k cnt).count x = if x = k then cnt else 0 := by
              induction cnt with
              | zero => simp [repNat]
              | succ m ihm =>
                  dsimp only [repNat]; rw [List.count_cons, ihm]
                  by_cases hxk : x = k; subst hxk; simp; simp [beq_false_of_ne (Ne.symm hxk), hxk]
            rw [hrep]
            by_cases hxk : x = k
            · subst hxk; simp
            · rw [if_neg hxk, Nat.zero_add]
              by_cases hlt : k + 1 ≤ x ∧ x < k + 1 + rest.length
              · rw [if_pos hlt, if_pos (by omega)]
                have : x - k = (x - (k + 1)) + 1 := by omega
                rw [this]; rfl
              · rw [if_neg hlt, if_neg (by omega)]
      have h1 : (Finset.univ.filter fun i : Fin h => blkFin i = j).card = blk.count j.1 := by
        -- Direct proof via hcount_fin:
        have hcount_fin : ∀ (l : List ℕ) (a : ℕ), l.count a = (Finset.univ.filter fun i : Fin l.length => l[i] = a).card := fun l a => by
          induction l with
          | nil => simp
          | cons x xs ih =>
              rw [List.count_cons, Finset.card_filter]
              change _ = ∑ i : Fin (xs.length + 1), if (x :: xs)[i] = a then 1 else 0
              rw [Fin.sum_univ_succ]
              have htail : (∑ i : Fin xs.length, if (x :: xs)[i.succ] = a then 1 else 0) = xs.count a := by
                rw [ih, Finset.card_filter]; rfl
              rw [htail]; change _ = (if x = a then 1 else 0) + xs.count a
              by_cases hxa : x = a
              · subst hxa; simp [Nat.add_comm]
              · simp [beq_false_of_ne hxa, hxa]
        rw [hcount_fin blk j.1]
        exact Finset.card_bij (fun i _ => ⟨i.1, hblk_len.symm ▸ i.2⟩) (fun i hi => by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have h := congrArg Fin.val (Finset.mem_filter.mp hi).2
          dsimp only [blkFin] at h
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hblk_len.symm ▸ i.2), Option.getD_some] at h
          exact h)
          (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := blk.length)) h))
          (fun i hi => ⟨⟨i.1, hblk_len ▸ i.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by
            dsimp only [blkFin]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2, Option.getD_some]
            exact (Finset.mem_filter.mp hi).2)⟩, Fin.ext rfl⟩)
      rw [h1, hcnt vs 0 j.1, if_pos (by simp [vs, j.2]), Nat.sub_zero, hvs_get j]
    -- Piece together bijections per color j : Fin 6!
    let e_j (j : Fin 6) : {i : Fin h // blkFin i = j} ≃ {v : Fin 13 // v ∈ V10 L ∩ supp L c3 (ord j)} :=
      (Fintype.equivFin _).trans ((finCongr (by
        rw [Fintype.card_subtype, Fintype.card_subtype, hcnt_blk j, Finset.filter_mem_eq_inter, Finset.univ_inter])).trans (Fintype.equivFin _).symm)
    let toF : Fin h → V10 L := fun i =>
      ⟨(e_j (blkFin i) ⟨i, rfl⟩).1, (Finset.mem_inter.mp (e_j (blkFin i) ⟨i, rfl⟩).2).1⟩
    let invF : V10 L → Fin h := fun v =>
      let j := Classical.choose (hV10_uniq v.1 v.2)
      have hj := (Classical.choose_spec (hV10_uniq v.1 v.2)).1
      ((e_j j).symm ⟨v.1, Finset.mem_inter.mpr ⟨v.2, hj⟩⟩).1
    refine ⟨{ toFun := toF, invFun := invF, left_inv := fun i => ?_, right_inv := fun v => ?_ }, fun i =>
      (Finset.mem_inter.mp (e_j (blkFin i) ⟨i, rfl⟩).2).2⟩
    · dsimp only [invF, toF]
      have hj_eq : Classical.choose (hV10_uniq (e_j (blkFin i) ⟨i, rfl⟩).1 (Finset.mem_inter.mp (e_j (blkFin i) ⟨i, rfl⟩).2).1) = blkFin i :=
        ((Classical.choose_spec (hV10_uniq (e_j (blkFin i) ⟨i, rfl⟩).1 (Finset.mem_inter.mp (e_j (blkFin i) ⟨i, rfl⟩).2).1)).2 (blkFin i) (Finset.mem_inter.mp (e_j (blkFin i) ⟨i, rfl⟩).2).2).symm
      generalize_proofs hp1
      have hcast : ∀ (j1 j2 : Fin 6) (h : j1 = j2) (y : Fin 13) (h1 : y ∈ V10 L ∩ supp L c3 (ord j1)) (h2 : y ∈ V10 L ∩ supp L c3 (ord j2)),
          ((e_j j1).symm ⟨y, h1⟩).1 = ((e_j j2).symm ⟨y, h2⟩).1 := by
        rintro j1 _ rfl y h1 h2; rfl
      rw [hcast _ _ hj_eq _ _ (e_j (blkFin i) ⟨i, rfl⟩).2, Equiv.symm_apply_apply]
    · dsimp only [toF, invF]
      set j := Classical.choose (hV10_uniq v.1 v.2)
      have hj := (Classical.choose_spec (hV10_uniq v.1 v.2)).1
      set p := (e_j j).symm ⟨v.1, Finset.mem_inter.mpr ⟨v.2, hj⟩⟩
      apply Subtype.ext; dsimp only
      have hcast2 : ∀ (j' : Fin 6) (q : {i : Fin h // blkFin i = j'}), (e_j (blkFin q.1) ⟨q.1, rfl⟩).1 = (e_j j' q).1 := by
        rintro j' ⟨i, rfl⟩; rfl
      rw [hcast2 j p, Equiv.apply_symm_apply]
  -- Helper: missBefore, hitsBefore, availBefore (since all s_c ≤ 9 < 12, NO color has s = 12!)
  let missBefore (N : Fin 6 → Finset (Finset (Fin 13))) (c : ℕ) (v : Fin 13) : ℕ :=
    (Finset.univ.filter fun j : Fin 6 => j.1 < c ∧ v ∉ supp L c3 (ord j) ∧ ¬ ∃ e ∈ N (ord j), v ∈ e).card
  let hitsBefore (N : Fin 6 → Finset (Finset (Fin 13))) (c : ℕ) (v : Fin 13) : ℕ :=
    (Finset.univ.filter fun j : Fin 6 => j.1 < c ∧ ∃ e ∈ N (ord j), v ∈ e).card
  let availBefore (c : ℕ) (v : Fin 13) : ℕ :=
    (Finset.univ.filter fun j : Fin 6 => j.1 < c ∧ v ∉ supp L c3 (ord j)).card
  let remAvail (c : ℕ) (v : Fin 13) : ℕ :=
    (Finset.univ.filter fun j : Fin 6 => c ≤ j.1 ∧ v ∉ supp L c3 (ord j)).card
  have hhits_eq_before : ∀ (N : Fin 6 → Finset (Finset (Fin 13))) (c : ℕ),
      (∀ j : Fin 6, c ≤ j.1 → N (ord j) = ∅) → ∀ v, hitsN N v = hitsBefore N c v := fun N c hzero v => by
    dsimp only [hitsN, hitsBefore]
    refine Finset.card_bij (fun x _ => ord.symm x) (fun x hx => ?_) (fun _ _ _ _ h => ord.symm.injective h) (fun j hj => ?_)
    · obtain ⟨_, e, he, hve⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, e, by rwa [Equiv.apply_symm_apply], hve⟩
      by_contra hge; push Not at hge
      have hx0 : N x = ∅ := by rw [← Equiv.apply_symm_apply ord x]; exact hzero (ord.symm x) hge
      rw [hx0] at he; exact Finset.notMem_empty _ he
    · obtain ⟨_, _, e, he, hve⟩ := Finset.mem_filter.mp hj
      exact ⟨ord j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, hve⟩, Equiv.symm_apply_apply ord j⟩
  have hhits_add_miss : ∀ (N : Fin 6 → Finset (Finset (Fin 13))) (hC : Compat L c3 N) (c : ℕ) (v : Fin 13),
      hitsBefore N c v + missBefore N c v = availBefore c v := fun N hC c v => by
    dsimp only [hitsBefore, missBefore, availBefore]
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun j h1 h2 =>
      (Finset.mem_filter.mp h2).2.2.2 (Finset.mem_filter.mp h1).2.2)]
    congr 1; ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.elim (fun ⟨hjc, e, he, hve⟩ => ⟨hjc, fun hs => Finset.disjoint_left.mp (hC.2.2.1 _ e he) hve hs⟩)
        (fun ⟨hjc, hns, _⟩ => ⟨hjc, hns⟩),
      fun ⟨hjc, hns⟩ => if hex : ∃ e ∈ N (ord j), v ∈ e then Or.inl ⟨hjc, hex⟩ else Or.inr ⟨hjc, hns, hex⟩⟩
  have havail_V10_eq : ∀ (c : ℕ) (hc : c ≤ 6) (bi : Fin 6) (v : Fin 13),
      v ∈ V10 L → v ∈ supp L c3 (ord bi) →
      availBefore c v = (List.range c).foldl (fun acc j => if bi.1 != j then acc + 1 else acc) 0 := fun c hc bi v hv10 hvs => by
    have hfold : ∀ m (hm : m ≤ 6), (List.range m).foldl (fun acc j => if bi.1 != j then acc + 1 else acc) 0 =
        (Finset.univ.filter fun j : Fin 6 => j.1 < m ∧ j ≠ bi).card := fun m => by
      induction m with
      | zero => intro _; simp
      | succ r ih =>
          intro hr
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
          have hpart : (Finset.univ.filter fun j : Fin 6 => j.1 < r + 1 ∧ j ≠ bi) =
              (Finset.univ.filter fun j : Fin 6 => j.1 < r ∧ j ≠ bi) ∪ (if bi.1 ≠ r then {⟨r, by omega⟩} else ∅) := by
            ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            split_ifs with hne
            · simp only [Finset.mem_singleton]
              exact ⟨fun ⟨h1, h2⟩ => if hlt : j.1 < r then Or.inl ⟨hlt, h2⟩ else Or.inr (Fin.ext (by dsimp; omega)),
                fun h => h.elim (fun ⟨h1, h2⟩ => ⟨by omega, h2⟩) (fun h => h ▸ ⟨Nat.lt_succ_self r, fun h' => hne (congrArg Fin.val h').symm⟩)⟩
            · simp only [Finset.notMem_empty, or_false]
              exact ⟨fun ⟨h1, h2⟩ => ⟨by by_contra hge; exact h2 (Fin.ext (by omega)), h2⟩, fun ⟨h1, h2⟩ => ⟨by omega, h2⟩⟩
          rw [hpart]
          by_cases hne : bi.1 ≠ r
          · rw [if_pos (by simp [hne]), if_pos hne, Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr (by simp)), Finset.card_singleton]
          · rw [if_neg (by simp [hne]), if_neg hne, Finset.union_empty]
    rw [hfold c hc]; dsimp only [availBefore]; congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, hns⟩ => ⟨h1, fun h => hns (h ▸ hvs)⟩,
      fun ⟨h1, hne⟩ => ⟨h1, fun hs => hne ((hV10_uniq v hv10).unique hs hvs)⟩⟩
  -- Helper: gDeg lower bounds!
  have hgDeg_ge_rem : ∀ (N : Fin 6 → Finset (Finset (Fin 13))) (c : Fin 6) (v : Fin 13),
      degR L N v - (supp L c3 c).card ≤ gDeg (remEdges L N) (Finset.univ \ supp L c3 c) v := fun N c v => by
    have hE2 : ∀ e ∈ remEdges L N, e.card = 2 := fun e he => hE2_L2 e (Finset.mem_sdiff.mp he).1
    have hbij : degR L N v = (Finset.univ.filter fun w : Fin 13 => ({v, w} : Finset (Fin 13)) ∈ remEdges L N).card := by
      dsimp only [degR]
      symm
      refine Finset.card_bij (fun w _ => ({v, w} : Finset (Fin 13)))
        (fun w hw => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).2, Finset.mem_insert_self _ _⟩)
        (fun w₁ hw₁ w₂ hw₂ heq => by
          have h1 := hE2 {v, w₁} (Finset.mem_filter.mp hw₁).2
          have hne1 : v ≠ w₁ := fun h => by rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at h1; omega
          have hm : w₁ ∈ ({v, w₂} : Finset (Fin 13)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          exact hm.resolve_left hne1.symm)
        (fun e he => by
          obtain ⟨heR, hve⟩ := Finset.mem_filter.mp he
          obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp (hE2 e heR)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hve
          rcases hve with rfl | rfl
          · exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heR⟩, rfl⟩
          · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [Finset.pair_comm]⟩, Finset.pair_comm _ _⟩)
    have hsplit : (Finset.univ.filter fun w : Fin 13 => ({v, w} : Finset (Fin 13)) ∈ remEdges L N).card =
        gDeg (remEdges L N) (Finset.univ \ supp L c3 c) v +
        ((supp L c3 c).filter fun w => ({v, w} : Finset (Fin 13)) ∈ remEdges L N).card := by
      dsimp only [gDeg]
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter Finset.sdiff_disjoint)]
      congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact ⟨fun hw => if h : w ∈ supp L c3 c then Or.inr ⟨h, hw⟩ else Or.inl ⟨h, hw⟩,
        fun hw => hw.elim And.right And.right⟩
    have hle : ((supp L c3 c).filter fun w => ({v, w} : Finset (Fin 13)) ∈ remEdges L N).card ≤ (supp L c3 c).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    omega
  have hgDeg_V10_bonus : ∀ (N : Fin 6 → Finset (Finset (Fin 13))) (bi cF : Fin 6) (v : Fin 13),
      v ∈ V10 L → v ∈ supp L c3 (ord bi) → bi ≠ cF →
      (supp L c3 (ord bi)).card ≤ (supp L c3 (ord cF)).card + 2 →
      degR L N v + 1 - (supp L c3 (ord cF)).card ≤ gDeg (remEdges L N) (Finset.univ \ supp L c3 (ord cF)) v := by
    intro N bi cF v hv10 hvs hne hle
    have hd10 : deg2 L v = 10 := (Finset.mem_filter.mp hv10).2
    obtain ⟨B, hBL, hvB, _, hB3, _⟩ := unique_block_of_deg2_ge_9 L hsize hlin hcov (hV10_subW hv10) (by omega)
    have hBc : c3 ⟨B, hBL⟩ = ord bi := by
      have hv_in : v ∈ supp L c3 (c3 ⟨B, hBL⟩) := (mem_supp_iff L c3 _ v).mpr ⟨⟨B, hBL⟩, hvB, rfl⟩
      have := (hV10_uniq v hv10).unique (by rwa [Equiv.apply_symm_apply] : v ∈ supp L c3 (ord (ord.symm (c3 ⟨B, hBL⟩)))) hvs
      rw [← this, Equiv.apply_symm_apply]
    have hBint : (B ∩ supp L c3 (ord cF)).Nonempty := by
      by_contra hemp
      have hdj : Disjoint B (supp L c3 (ord cF)) := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hemp)
      have hmv := max_sq_move_block L c3 hc3 hmax ⟨B, hBL⟩ (ord cF) (fun h => hne (ord.injective (hBc.symm.trans h.symm))) hdj
      rw [hBc, hB3 hd10] at hmv; omega
    obtain ⟨w0, hw0⟩ := hBint; obtain ⟨hw0B, hw0S⟩ := Finset.mem_inter.mp hw0
    have hvns : v ∉ supp L c3 (ord cF) := fun hs => hne ((hV10_uniq v hv10).unique hvs hs)
    have hnotR : ({v, w0} : Finset (Fin 13)) ∉ remEdges L N := fun hmem => by
      have hL2 := (Finset.mem_sdiff.mp hmem).1
      have hvw_ne : v ≠ w0 := fun h => hvns (h ▸ hw0S)
      have hne_b : B ≠ {v, w0} := fun h => by have := hB3 hd10; rw [h, Finset.card_pair hvw_ne] at this; omega
      have hsub : ({v, w0} : Finset (Fin 13)) ⊆ B ∩ {v, w0} := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl; exact Finset.mem_inter.mpr ⟨hvB, Finset.mem_insert_self _ _⟩
        exact Finset.mem_inter.mpr ⟨hw0B, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      have := hlin B (Finset.mem_filter.mp hBL).1 {v, w0} (Finset.mem_filter.mp hL2).1 hne_b
      have := Finset.card_le_card hsub; rw [Finset.card_pair hvw_ne] at this; omega
    have hE2 : ∀ e ∈ remEdges L N, e.card = 2 := fun e he => hE2_L2 e (Finset.mem_sdiff.mp he).1
    have hbij : degR L N v = (Finset.univ.filter fun w : Fin 13 => ({v, w} : Finset (Fin 13)) ∈ remEdges L N).card := by
      dsimp only [degR]
      symm
      refine Finset.card_bij (fun w _ => ({v, w} : Finset (Fin 13)))
        (fun w hw => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).2, Finset.mem_insert_self _ _⟩)
        (fun w₁ hw₁ w₂ hw₂ heq => by
          have h1 := hE2 {v, w₁} (Finset.mem_filter.mp hw₁).2
          have hne1 : v ≠ w₁ := fun h => by rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at h1; omega
          have hm : w₁ ∈ ({v, w₂} : Finset (Fin 13)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          exact hm.resolve_left hne1.symm)
        (fun e he => by
          obtain ⟨heR, hve⟩ := Finset.mem_filter.mp he
          obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp (hE2 e heR)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hve
          rcases hve with rfl | rfl
          · exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heR⟩, rfl⟩
          · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [Finset.pair_comm]⟩, Finset.pair_comm _ _⟩)
    have hsplit : (Finset.univ.filter fun w : Fin 13 => ({v, w} : Finset (Fin 13)) ∈ remEdges L N).card =
        gDeg (remEdges L N) (Finset.univ \ supp L c3 (ord cF)) v +
        ((supp L c3 (ord cF)).filter fun w => ({v, w} : Finset (Fin 13)) ∈ remEdges L N).card := by
      dsimp only [gDeg]
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter Finset.sdiff_disjoint)]
      congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact ⟨fun hw => if h : w ∈ supp L c3 (ord cF) then Or.inr ⟨h, hw⟩ else Or.inl ⟨h, hw⟩,
        fun hw => hw.elim And.right And.right⟩
    have hsub : (supp L c3 (ord cF)).filter (fun w => ({v, w} : Finset (Fin 13)) ∈ remEdges L N) ⊆ (supp L c3 (ord cF)).erase w0 :=
      fun w hw => Finset.mem_erase.mpr ⟨fun h => hnotR (h ▸ (Finset.mem_filter.mp hw).2), (Finset.mem_filter.mp hw).1⟩
    have hle' := (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hw0S])
    have hSpos : 1 ≤ (supp L c3 (ord cF)).card := Finset.card_pos.mpr ⟨w0, hw0S⟩
    omega
  -- Main induction on remaining steps 6 - c!
  have hloop : ∀ (rem : ℕ) (c : ℕ) (hc : c + rem = 6) (states : BitTrie OneSt),
      runOneLoop order vs blk s0Max mMax noV9 modes rem c states = true →
      (∃ N Clo S1lo S2lo st, states.mem st ∧ OneInv L u c3 ord mMax noV9 h blkFin missBefore remAvail c N Clo S1lo S2lo st) →
      ∃ N Clo S1lo S2lo st, OneInv L u c3 ord mMax noV9 h blkFin missBefore remAvail 6 N Clo S1lo S2lo st := by
    intro rem
    induction rem with
    | zero =>
        intro c hc states _ hex
        have hc6 : c = 6 := by omega
        subst hc6; obtain ⟨N, Clo, S1lo, S2lo, st, _, hinv⟩ := hex
        exact ⟨N, Clo, S1lo, S2lo, st, hinv⟩
    | succ r ih =>
        intro c hc states hrun hex
        have hc6 : c < 6 := by omega
        obtain ⟨N, Clo, S1lo, S2lo, st, hst_mem, hinv⟩ := hex
        have hstep_trie : ∃ nxt_st, oneStepSt order vs blk s0Max c (modes.getD c 0) mMax noV9 st = some nxt_st ∧
            ∃ nxtStates : BitTrie OneSt, runOneLoop order vs blk s0Max mMax noV9 modes r (c + 1) nxtStates = true ∧
              ∀ st' ∈ nxt_st, nxtStates.mem st' := by
          cases r with
          | zero =>
              obtain ⟨nxt_st, hst_res⟩ := BitTrie.allSome_spec _ states hrun st hst_mem
              exact ⟨nxt_st, hst_res, BitTrie.ofList nxt_st, rfl, (BitTrie.ofList_spec nxt_st).2⟩
          | succ r' =>
              dsimp only [runOneLoop] at hrun
              cases hres : states.foldOpt (oneStepSt order vs blk s0Max c (modes.getD c 0) mMax noV9) .empty with
              | none => rw [hres] at hrun; cases hrun
              | some nxtStates =>
                  rw [hres] at hrun
                  obtain ⟨_, _, hmem_ex⟩ := BitTrie.foldOpt_spec _ states .empty nxtStates trivial hres
                  obtain ⟨nxt_st, hst_res, hnxt_in⟩ := hmem_ex st hst_mem
                  exact ⟨nxt_st, hst_res, nxtStates, hrun, hnxt_in⟩
        obtain ⟨nxt_st, hst_res, nxtStates, hrun', hnxt_in⟩ := hstep_trie
        ·
                rcases st with ⟨cl, s1l, s2l, vm⟩
                dsimp only [OneInv] at hinv
                obtain ⟨hC, hzero, hu_hit, hClo_M, hS1lo_M, hS2lo_M, hdj_C1, hdj_C2, hdj_12,
                  hClo_c, hS1lo_c, hS2lo_c, hnoV9_F, hnoV9_T, hvm_len, ⟨vOf, hvOf_blk, hvOf_m⟩, hV10_le2, hHv_le1⟩ := hinv
                let cF : Fin 6 := ⟨c, hc6⟩
                set s := (supp L c3 (ord cF)).card
                set n := 13 - s
                set Vc := Finset.univ \ supp L c3 (ord cF)
                set Ec := remEdges L N
                set Mrem := (Mset L).filter fun v => 8 ≤ degR L N v
                -- Choose exact (clAct, s1Act, s2Act) and extract `oneStepAct ... = some nxtAct` with `nxtAct ⊆ nxt_st`!
                set clAct := if noV9 then (Clo ∩ Vc).card else cl
                set s1Act := if noV9 then (S1lo ∩ Vc).card else s1l
                set s2Act := if noV9 then (S2lo ∩ Vc).card else s2l
                have hact_ex : ∃ nxtAct, oneStepAct order vs blk s0Max c (modes.getD c 0) mMax noV9 (cl, s1l, s2l, vm) clAct s1Act s2Act = some nxtAct ∧
                    ∀ x ∈ nxtAct, x ∈ nxt_st := by
                  dsimp only [oneStepSt] at hst_res
                  by_cases hnv : noV9 = false
                  · rw [hnv] at hst_res; simp only [Bool.not_false, ite_true] at hst_res
                    exact ⟨nxt_st, by simpa [clAct, s1Act, s2Act, hnv] using hst_res, fun _ h => h⟩
                  · have hnvt : noV9 = true := Bool.eq_true_of_not_eq_false hnv
                    rw [hnvt] at hst_res; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hst_res
                    obtain ⟨hsum_le, hClo_eq, hS1_eq, hS2_eq, _⟩ := hnoV9_T hnvt
                    have hclA_in : clAct ∈ (if c == 5 then [cl] else List.range (cl + 1)) := by
                      dsimp only [clAct]; rw [if_pos hnvt]
                      by_cases hc5 : c = 5
                      · rw [if_pos (by simp [hc5]), List.mem_singleton, ← hClo_c]
                        congr 1; apply Finset.inter_eq_left.mpr; intro v hv
                        rw [hClo_eq] at hv; have hrem1 := (Finset.mem_filter.mp hv).2.2
                        obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < remAvail c v)
                        have hjc : j = cF := Fin.ext (by have := (Finset.mem_filter.mp hj).2.1; have := j.2; dsimp [cF]; omega)
                        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjc ▸ (Finset.mem_filter.mp hj).2.2⟩
                      · rw [if_neg (by simp [hc5]), List.mem_range]
                        have := Finset.card_le_card (Finset.inter_subset_left (s₁ := Clo) (s₂ := Vc)); omega
                    have hs1A_in : s1Act ∈ (if c == 5 then [0] else List.range (s1l + 1)) := by
                      dsimp only [s1Act]; rw [if_pos hnvt]
                      by_cases hc5 : c = 5
                      · rw [if_pos (by simp [hc5]), List.mem_singleton]
                        refine Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun v hv => ?_)
                        have hv1 := (Finset.mem_inter.mp hv).1; rw [hS1_eq] at hv1
                        have hrem2 := (Finset.mem_filter.mp hv1).2.2
                        have hle1 : remAvail c v ≤ 1 := by
                          have hsub : Finset.univ.filter (fun j : Fin 6 => c ≤ j.1 ∧ v ∉ supp L c3 (ord j)) ⊆ {cF} := fun j hj =>
                            Finset.mem_singleton.mpr (Fin.ext (by have := (Finset.mem_filter.mp hj).2.1; have := j.2; dsimp [cF]; omega))
                          exact (Finset.card_le_card hsub).trans (by simp)
                        omega
                      · rw [if_neg (by simp [hc5]), List.mem_range]
                        have := Finset.card_le_card (Finset.inter_subset_left (s₁ := S1lo) (s₂ := Vc)); omega
                    have hs2A_in : s2Act ∈ (if c ≥ 4 then [0] else List.range (s2l + 1)) := by
                      dsimp only [s2Act]; rw [if_pos hnvt]
                      by_cases hc4 : c ≥ 4
                      · rw [if_pos hc4, List.mem_singleton, hS2_eq, if_neg (by omega)]; simp
                      · rw [if_neg hc4, List.mem_range]
                        have h1 := Finset.card_le_card (Finset.inter_subset_left (s₁ := S2lo) (s₂ := Vc))
                        have h2 := hS2lo_c (by omega); omega
                    -- Unwrap the 3 nested Option foldls in oneStepSt via `foldl3_opt_spec`!
                    rw [hnvt]
                    by_cases hc4 : c ≥ 4
                    · rw [if_pos hc4] at hst_res hs2A_in
                      by_cases hc5 : c = 5
                      · rw [if_pos (beq_iff_eq.mpr hc5), if_pos (beq_iff_eq.mpr hc5)] at hst_res
                        rw [if_pos (beq_iff_eq.mpr hc5)] at hclA_in hs1A_in
                        exact foldl3_opt_spec_one [cl] [0] [0]
                          (oneStepAct order vs blk s0Max c (modes.getD c 0) mMax true (cl, s1l, s2l, vm))
                          nxt_st hst_res clAct s1Act s2Act hclA_in hs1A_in hs2A_in
                      · rw [if_neg (mt beq_iff_eq.mp hc5), if_neg (mt beq_iff_eq.mp hc5)] at hst_res
                        rw [if_neg (mt beq_iff_eq.mp hc5)] at hclA_in hs1A_in
                        exact foldl3_opt_spec_one (List.range (cl + 1)) (List.range (s1l + 1)) [0]
                          (oneStepAct order vs blk s0Max c (modes.getD c 0) mMax true (cl, s1l, s2l, vm))
                          nxt_st hst_res clAct s1Act s2Act hclA_in hs1A_in hs2A_in
                    · have hc5 : c ≠ 5 := by omega
                      rw [if_neg hc4] at hst_res hs2A_in
                      rw [if_neg (mt beq_iff_eq.mp hc5), if_neg (mt beq_iff_eq.mp hc5)] at hst_res
                      rw [if_neg (mt beq_iff_eq.mp hc5)] at hclA_in hs1A_in
                      exact foldl3_opt_spec_one (List.range (cl + 1)) (List.range (s1l + 1)) (List.range (s2l + 1))
                        (oneStepAct order vs blk s0Max c (modes.getD c 0) mMax true (cl, s1l, s2l, vm))
                        nxt_st hst_res clAct s1Act s2Act hclA_in hs1A_in hs2A_in
                obtain ⟨nxtAct, hact, hnxtAct_sub⟩ := hact_ex
                refine ih (c + 1) (by omega) nxtStates hrun' ?_
                -- Now build the lex-max matching M on (Ec, Vc) (keeping `hact` folded until needed)!
                have hE2_c : ∀ e ∈ Ec, e.card = 2 := fun e he => hE2_L2 e (Finset.mem_sdiff.mp he).1
                have hVc_card : Vc.card = n := by rw [card_sdiff_sub (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
                have hgDeg_c : ∀ v : Fin 13, degR L N v - s ≤ gDeg Ec Vc v := fun v => hgDeg_ge_rem N (ord cF) v
                have huVc : u ∈ Vc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hu_notW (supp_subset_W L c3 _ h)⟩
                -- Characterize the 3 V10 buckets built by the foldl over List.range h!
                let activeCond (i : ℕ) : Bool :=
                  if hi : i < h then
                    let bi := blkFin ⟨i, hi⟩
                    let av := (List.range c).foldl (fun acc j => if bi.1 != j then acc + 1 else acc) 0
                    let mi := vm.getD i 0
                    bi.1 != c && decide (6 < 10 - (av - mi))
                  else false
                let degOfIdx (i : ℕ) : ℕ :=
                  if hi : i < h then
                    let bi := blkFin ⟨i, hi⟩
                    let av := (List.range c).foldl (fun acc j => if bi.1 != j then acc + 1 else acc) 0
                    let mi := vm.getD i 0
                    let bonus := if order.getD bi.1 0 ≤ s + 2 then 1 else 0
                    (10 - (av - mi)) + bonus - s
                  else 0
                set buckets := (List.range h).foldl (fun (tri : List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ)) i =>
                  let bi := blk.getD i 0
                  if bi == c then tri
                  else
                    let availBefore := (List.range c).foldl (fun acc j => if bi != j then acc + 1 else acc) 0
                    let mi := vm.getD i 0
                    let hits := availBefore - mi
                    if 10 - hits ≤ 6 then tri
                    else
                      let bonus := if order.getD bi 0 ≤ s + 2 then 1 else 0
                      let degI := (10 - hits) + bonus - s
                      if mi ≥ 2 then ((i, degI) :: tri.1, tri.2.1, tri.2.2)
                      else if mi == 1 then (tri.1, (i, degI) :: tri.2.1, tri.2.2)
                      else (tri.1, tri.2.1, (i, degI) :: tri.2.2)) ([], [], [])
                set cV10 := buckets.1
                set s1V10 := buckets.2.1
                set s2V10 := buckets.2.2
                -- Prove exact membership, Nodup on Prod.fst, and degree correctness of cV10, s1V10, s2V10!
                have hbuck_spec :
                    (∀ p ∈ cV10, p.1 < h ∧ activeCond p.1 = true ∧ vm.getD p.1 0 ≥ 2 ∧ p.2 = degOfIdx p.1) ∧
                    (∀ p ∈ s1V10, p.1 < h ∧ activeCond p.1 = true ∧ vm.getD p.1 0 = 1 ∧ p.2 = degOfIdx p.1) ∧
                    (∀ p ∈ s2V10, p.1 < h ∧ activeCond p.1 = true ∧ vm.getD p.1 0 = 0 ∧ p.2 = degOfIdx p.1) ∧
                    (∀ i : Fin h, activeCond i.1 = true →
                      (vm.getD i.1 0 ≥ 2 → (i.1, degOfIdx i.1) ∈ cV10) ∧
                      (vm.getD i.1 0 = 1 → (i.1, degOfIdx i.1) ∈ s1V10) ∧
                      (vm.getD i.1 0 = 0 → (i.1, degOfIdx i.1) ∈ s2V10)) ∧
                    (cV10.map Prod.fst).Nodup ∧ (s1V10.map Prod.fst).Nodup ∧ (s2V10.map Prod.fst).Nodup := by
                  have hrec : ∀ m (hm : m ≤ h),
                      let tri := (List.range m).foldl (fun (tri : List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ)) i =>
                        let bi := blk.getD i 0
                        if bi == c then tri
                        else
                          let availBefore := (List.range c).foldl (fun acc j => if bi != j then acc + 1 else acc) 0
                          let mi := vm.getD i 0
                          let hits := availBefore - mi
                          if 10 - hits ≤ 6 then tri
                          else
                            let bonus := if order.getD bi 0 ≤ s + 2 then 1 else 0
                            let degI := (10 - hits) + bonus - s
                            if mi ≥ 2 then ((i, degI) :: tri.1, tri.2.1, tri.2.2)
                            else if mi == 1 then (tri.1, (i, degI) :: tri.2.1, tri.2.2)
                            else (tri.1, tri.2.1, (i, degI) :: tri.2.2)) ([], [], [])
                      (∀ p ∈ tri.1, p.1 < m ∧ p.1 < h ∧ activeCond p.1 = true ∧ vm.getD p.1 0 ≥ 2 ∧ p.2 = degOfIdx p.1) ∧
                      (∀ p ∈ tri.2.1, p.1 < m ∧ p.1 < h ∧ activeCond p.1 = true ∧ vm.getD p.1 0 = 1 ∧ p.2 = degOfIdx p.1) ∧
                      (∀ p ∈ tri.2.2, p.1 < m ∧ p.1 < h ∧ activeCond p.1 = true ∧ vm.getD p.1 0 = 0 ∧ p.2 = degOfIdx p.1) ∧
                      (∀ i (hi : i < m), activeCond i = true →
                        (vm.getD i 0 ≥ 2 → (i, degOfIdx i) ∈ tri.1) ∧
                        (vm.getD i 0 = 1 → (i, degOfIdx i) ∈ tri.2.1) ∧
                        (vm.getD i 0 = 0 → (i, degOfIdx i) ∈ tri.2.2)) ∧
                      (tri.1.map Prod.fst).Nodup ∧ (tri.2.1.map Prod.fst).Nodup ∧ (tri.2.2.map Prod.fst).Nodup := fun m => by
                    induction m with
                    | zero => intro _; simp
                    | succ r ihr =>
                        intro hr
                        obtain ⟨h1, h2, h3, h4, hn1, hn2, hn3⟩ := ihr (by omega)
                        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
                        dsimp only
                        have hrh : r < h := by omega
                        by_cases hbic : blk.getD r 0 = c
                        · rw [if_pos (beq_iff_eq.mpr hbic)]
                          have hactF : activeCond r = false := by
                            dsimp only [activeCond]; rw [dif_pos hrh]; dsimp only [blkFin]
                            rw [Bool.and_eq_false_iff]; left; exact Bool.eq_false_iff.mpr fun ht => (bne_iff_ne.mp ht) hbic
                          exact ⟨fun p hp => ⟨by have := (h1 p hp).1; omega, (h1 p hp).2⟩,
                            fun p hp => ⟨by have := (h2 p hp).1; omega, (h2 p hp).2⟩,
                            fun p hp => ⟨by have := (h3 p hp).1; omega, (h3 p hp).2⟩,
                            fun i hi hact => if hir : i = r then by subst hir; rw [hactF] at hact; cases hact else h4 i (by omega) hact,
                            hn1, hn2, hn3⟩
                        · rw [if_neg (mt beq_iff_eq.mp hbic)]
                          set av := (List.range c).foldl (fun acc j => if blk.getD r 0 != j then acc + 1 else acc) 0
                          set mi := vm.getD r 0
                          by_cases h6 : 10 - (av - mi) ≤ 6
                          · rw [if_pos h6]
                            have hactF : activeCond r = false := by
                              dsimp only [activeCond]; rw [dif_pos hrh]; dsimp only [blkFin]
                              rw [Bool.and_eq_false_iff]; right; exact decide_eq_false_iff_not.mpr (by omega)
                            exact ⟨fun p hp => ⟨by have := (h1 p hp).1; omega, (h1 p hp).2⟩,
                              fun p hp => ⟨by have := (h2 p hp).1; omega, (h2 p hp).2⟩,
                              fun p hp => ⟨by have := (h3 p hp).1; omega, (h3 p hp).2⟩,
                              fun i hi hact => if hir : i = r then by subst hir; rw [hactF] at hact; cases hact else h4 i (by omega) hact,
                              hn1, hn2, hn3⟩
                          · rw [if_neg h6]
                            have hactT : activeCond r = true := by
                              dsimp only [activeCond]; rw [dif_pos hrh]; dsimp only [blkFin]
                              rw [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]; exact ⟨hbic, by omega⟩
                            have hdeg_r : degOfIdx r = (10 - (av - mi)) + (if order.getD (blk.getD r 0) 0 ≤ s + 2 then 1 else 0) - s := by
                              dsimp only [degOfIdx]; rw [dif_pos hrh]
                            have hnr1 : r ∉ (List.map Prod.fst _) := fun hm => by
                              obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm; have := (h1 p hp).1; omega
                            have hnr2 : r ∉ (List.map Prod.fst _) := fun hm => by
                              obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm; have := (h2 p hp).1; omega
                            have hnr3 : r ∉ (List.map Prod.fst _) := fun hm => by
                              obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm; have := (h3 p hp).1; omega
                            by_cases hm2 : mi ≥ 2
                            · rw [if_pos hm2]
                              refine ⟨fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ ⟨Nat.lt_succ_self r, hrh, hactT, hm2, hdeg_r.symm⟩)
                                  (fun hp' => ⟨by have := (h1 p hp').1; omega, (h1 p hp').2⟩),
                                fun p hp => ⟨by have := (h2 p hp).1; omega, (h2 p hp).2⟩,
                                fun p hp => ⟨by have := (h3 p hp).1; omega, (h3 p hp).2⟩,
                                fun i hi hact => if hir : i = r then by
                                  subst hir; refine ⟨fun _ => List.mem_cons.mpr (Or.inl (by rw [hdeg_r])), fun h => by omega, fun h => by omega⟩
                                else ⟨fun h => List.mem_cons_of_mem _ ((h4 i (by omega) hact).1 h), (h4 i (by omega) hact).2.1, (h4 i (by omega) hact).2.2⟩,
                                List.nodup_cons.mpr ⟨hnr1, hn1⟩, hn2, hn3⟩
                            · rw [if_neg hm2]
                              by_cases hm1 : mi = 1
                              · rw [if_pos (by simp [hm1])]
                                refine ⟨fun p hp => ⟨by have := (h1 p hp).1; omega, (h1 p hp).2⟩,
                                  fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ ⟨Nat.lt_succ_self r, hrh, hactT, hm1, hdeg_r.symm⟩)
                                    (fun hp' => ⟨by have := (h2 p hp').1; omega, (h2 p hp').2⟩),
                                  fun p hp => ⟨by have := (h3 p hp).1; omega, (h3 p hp).2⟩,
                                  fun i hi hact => if hir : i = r then by
                                    subst hir; refine ⟨fun h => by omega, fun _ => List.mem_cons.mpr (Or.inl (by rw [hdeg_r])), fun h => by omega⟩
                                  else ⟨(h4 i (by omega) hact).1, fun h => List.mem_cons_of_mem _ ((h4 i (by omega) hact).2.1 h), (h4 i (by omega) hact).2.2⟩,
                                  hn1, List.nodup_cons.mpr ⟨hnr2, hn2⟩, hn3⟩
                              · rw [if_neg (by simp [hm1])]
                                have hm0 : mi = 0 := by omega
                                refine ⟨fun p hp => ⟨by have := (h1 p hp).1; omega, (h1 p hp).2⟩,
                                  fun p hp => ⟨by have := (h2 p hp).1; omega, (h2 p hp).2⟩,
                                  fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ ⟨Nat.lt_succ_self r, hrh, hactT, hm0, hdeg_r.symm⟩)
                                    (fun hp' => ⟨by have := (h3 p hp').1; omega, (h3 p hp').2⟩),
                                  fun i hi hact => if hir : i = r then by
                                    subst hir; refine ⟨fun h => by omega, fun h => by omega, fun _ => List.mem_cons.mpr (Or.inl (by rw [hdeg_r]))⟩
                                  else ⟨(h4 i (by omega) hact).1, (h4 i (by omega) hact).2.1, fun h => List.mem_cons_of_mem _ ((h4 i (by omega) hact).2.2 h)⟩,
                                  hn1, hn2, List.nodup_cons.mpr ⟨hnr3, hn3⟩⟩
                  obtain ⟨h1, h2, h3, h4, hn1, hn2, hn3⟩ := hrec h le_rfl
                  exact ⟨fun p hp => (h1 p hp).2, fun p hp => (h2 p hp).2, fun p hp => (h3 p hp).2, fun i => h4 i.1 i.2, hn1, hn2, hn3⟩
                -- Degree lower bound for every active V10 index i: degOfIdx i ≤ gDeg Ec Vc (vOf i).1!
                have hdegI_le : ∀ i : Fin h, activeCond i.1 = true → degOfIdx i.1 ≤ gDeg Ec Vc (vOf i).1 := fun i hact => by
                  dsimp only [activeCond] at hact; rw [dif_pos i.2] at hact
                  rw [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hact
                  have hne_c : blkFin i ≠ cF := fun h => hact.1 (congrArg Fin.val h)
                  have hv10 := (vOf i).2
                  have hvs_i := hvOf_blk i
                  have hd10 : deg2 L (vOf i).1 = 10 := (Finset.mem_filter.mp hv10).2
                  have hav_eq := havail_V10_eq c (by omega) (blkFin i) (vOf i).1 hv10 hvs_i
                  have h1 := degR_add_hits L c3 N hC (vOf i).1
                  rw [hd10, hhits_eq_before N c hzero (vOf i).1] at h1
                  have h2 := hhits_add_miss N hC c (vOf i).1
                  have hm_eq := (hvOf_m i).1 (by by_cases h5 : c = 5; right; exact ⟨h5, fun h => hne_c (Fin.ext (by dsimp [cF]; omega))⟩; left; omega)
                  set av_i := (List.range c).foldl (fun acc j => if (blkFin i).1 != j then acc + 1 else acc) 0
                  have hdegR_eq : degR L N (vOf i).1 = 10 - (av_i - vm.getD i.1 0) := by omega
                  have hdegOf_eq : degOfIdx i.1 = (10 - (av_i - vm.getD i.1 0)) + (if order.getD (blkFin i).1 0 ≤ s + 2 then 1 else 0) - s := by
                    dsimp only [degOfIdx]; rw [dif_pos i.2]
                  rw [hdegOf_eq]
                  by_cases hbon : order.getD (blkFin i).1 0 ≤ s + 2
                  · rw [if_pos hbon]
                    have hbon_le : (supp L c3 (ord (blkFin i))).card ≤ (supp L c3 (ord cF)).card + 2 := by
                      rwa [horder_get0 (blkFin i)] at hbon
                    have hbon_deg : degR L N (vOf i).1 + 1 - s ≤ gDeg Ec Vc (vOf i).1 := hgDeg_V10_bonus N (blkFin i) cF (vOf i).1 hv10 hvs_i hne_c hbon_le
                    omega
                  · rw [if_neg hbon]
                    have := hgDeg_c (vOf i).1; omega
                -- Map buckets into Finsets of Fin 13 inside Vc!
                let toFinset (l : List (ℕ × ℕ)) (hl : ∀ p ∈ l, p.1 < h) : Finset (Fin 13) :=
                  (l.attach.map fun p => (vOf ⟨p.1.1, hl p.1 p.2⟩).1).toFinset
                have hcV10_hl : ∀ p ∈ cV10, p.1 < h := fun p hp => (hbuck_spec.1 p hp).1
                have hs1V10_hl : ∀ p ∈ s1V10, p.1 < h := fun p hp => (hbuck_spec.2.1 p hp).1
                have hs2V10_hl : ∀ p ∈ s2V10, p.1 < h := fun p hp => (hbuck_spec.2.2.1 p hp).1
                set cV10S := toFinset cV10 hcV10_hl
                set s1V10S := toFinset s1V10 hs1V10_hl
                set s2V10S := toFinset s2V10 hs2V10_hl
                set s2Use := if c ≤ 4 then s2V10 else []
                set s2UseS := if c ≤ 4 then s2V10S else ∅
                have htoF_card : ∀ (l : List (ℕ × ℕ)) (hl : ∀ p ∈ l, p.1 < h), (l.map Prod.fst).Nodup → (toFinset l hl).card = l.length := fun l hl hnd => by
                  dsimp only [toFinset]
                  rw [List.toFinset_card_of_nodup, List.length_map, List.length_attach]
                  refine List.Nodup.map_on (fun a _ b _ heq => ?_) (List.nodup_attach.mpr (List.Nodup.of_map Prod.fst hnd))
                  have := vOf.injective (Subtype.ext heq)
                  have hf : a.1.1 = b.1.1 := congrArg Fin.val this
                  have hnd_idx : ∀ {xs : List (ℕ × ℕ)}, (xs.map Prod.fst).Nodup → ∀ p ∈ xs, ∀ q ∈ xs, p.1 = q.1 → p = q := fun {xs} h => by
                    induction xs with
                    | nil => intro _ hp; cases hp
                    | cons x xr ihx =>
                        obtain ⟨hx, hxr⟩ := List.nodup_cons.mp h
                        intro p hp q hq hpq
                        rcases List.mem_cons.mp hp with rfl | hpr <;> rcases List.mem_cons.mp hq with rfl | hqr
                        · rfl
                        · exfalso; exact hx (List.mem_map.mpr ⟨q, hqr, hpq.symm⟩)
                        · exfalso; exact hx (List.mem_map.mpr ⟨p, hpr, hpq⟩)
                        · exact ihx hxr p hpr q hqr hpq
                  exact Subtype.ext (hnd_idx hnd a.1 a.2 b.1 b.2 hf)
                have htoF_mem : ∀ (l : List (ℕ × ℕ)) (hl : ∀ p ∈ l, p.1 < h) (v : Fin 13),
                    v ∈ toFinset l hl ↔ ∃ p ∈ l, ∃ hi : p.1 < h, (vOf ⟨p.1, hi⟩).1 = v := fun l hl v => by
                  dsimp only [toFinset]; simp only [List.mem_toFinset, List.mem_map, List.mem_attach, true_and, Subtype.exists]
                  exact ⟨fun ⟨p, hp, h⟩ => ⟨p, hp, hl p hp, h⟩, fun ⟨p, hp, _, h⟩ => ⟨p, hp, h⟩⟩
                have hmem_c : ∀ v : Fin 13, v ∈ cV10S ↔ ∃ p ∈ cV10, ∃ hi : p.1 < h, (vOf ⟨p.1, hi⟩).1 = v := htoF_mem cV10 hcV10_hl
                have hmem_s1 : ∀ v : Fin 13, v ∈ s1V10S ↔ ∃ p ∈ s1V10, ∃ hi : p.1 < h, (vOf ⟨p.1, hi⟩).1 = v := htoF_mem s1V10 hs1V10_hl
                have hmem_s2 : ∀ v : Fin 13, v ∈ s2V10S ↔ ∃ p ∈ s2V10, ∃ hi : p.1 < h, (vOf ⟨p.1, hi⟩).1 = v := htoF_mem s2V10 hs2V10_hl
                have hbuck_sub_Vc : ∀ (l : List (ℕ × ℕ)) (hl : ∀ p ∈ l, p.1 < h),
                    (∀ p ∈ l, activeCond p.1 = true) → toFinset l hl ⊆ Vc := fun l hl hact v hv => by
                  obtain ⟨p, hp, hi, rfl⟩ := (htoF_mem l hl v).mp hv
                  have ha := hact p hp; dsimp only [activeCond] at ha; rw [dif_pos hi] at ha
                  rw [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at ha
                  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hs => ha.1 (congrArg Fin.val ((hV10_uniq _ (vOf ⟨p.1, hi⟩).2).unique (hvOf_blk ⟨p.1, hi⟩) hs))⟩
                have hcV10_sub_Vc : cV10S ⊆ Vc := hbuck_sub_Vc cV10 hcV10_hl (fun p hp => (hbuck_spec.1 p hp).2.1)
                have hs1V10_sub_Vc : s1V10S ⊆ Vc := hbuck_sub_Vc s1V10 hs1V10_hl (fun p hp => (hbuck_spec.2.1 p hp).2.1)
                have hs2V10_sub_Vc : s2V10S ⊆ Vc := hbuck_sub_Vc s2V10 hs2V10_hl (fun p hp => (hbuck_spec.2.2.1 p hp).2.1)
                have hcV10_card : cV10S.card = cV10.length := htoF_card cV10 hcV10_hl hbuck_spec.2.2.2.2.1
                have hs1V10_card : s1V10S.card = s1V10.length := htoF_card s1V10 hs1V10_hl hbuck_spec.2.2.2.2.2.1
                have hs2V10_card : s2V10S.card = s2V10.length := htoF_card s2V10 hs2V10_hl hbuck_spec.2.2.2.2.2.2
                -- Check ctot ≤ dCmin (since hact = some nxtAct)!
                set duC := (12 - c) - s
                set dLo := 8 - s
                set ctot := 1 + clAct + cV10.length
                set dC0 := if clAct > 0 then Nat.min duC dLo else duC
                set dCmin := cV10.foldl (fun acc p => Nat.min acc p.2) dC0
                have hctot_le : ctot ≤ dCmin :=
                  oneStepAct_ctot_le order vs blk s0Max c (modes.getD c 0) mMax s h noV9 cl s1l s2l vm clAct s1Act s2Act nxtAct hact (horder_get cF) hvm_len
                have hdCmin_le : dCmin ≤ dC0 ∧ ∀ p ∈ cV10, dCmin ≤ p.2 := by
                  have hfold_min : ∀ (l : List (ℕ × ℕ)) (init : ℕ),
                      l.foldl (fun acc p => Nat.min acc p.2) init ≤ init ∧
                      ∀ p ∈ l, l.foldl (fun acc p => Nat.min acc p.2) init ≤ p.2 := fun l => by
                    induction l with
                    | nil => intro init; exact ⟨le_rfl, fun _ h => by cases h⟩
                    | cons x xs ihx =>
                        intro init; simp only [List.foldl_cons]
                        obtain ⟨h1, h2⟩ := ihx (Nat.min init x.2)
                        exact ⟨h1.trans (Nat.min_le_left _ _), fun p hp =>
                          (List.mem_cons.mp hp).elim (fun h => h ▸ h1.trans (Nat.min_le_right _ _)) (h2 p)⟩
                  exact hfold_min cV10 dC0
                -- Build the 5-level nested priority chain Ps : Fin 5 → Finset (Fin 13) according to mode := modes.getD c 0!
                set mode := modes.getD c 0
                set Call := insert u ((Mrem ∩ Clo) ∩ Vc ∪ cV10S)
                let Ps : Fin 5 → Finset (Fin 13) := fun i =>
                  match i.1 with
                  | 0 => Call
                  | 1 => if mode == 0 || mode == 1 then Call ∪ s1V10S else Call ∪ ((Mrem ∩ S1lo) ∩ Vc)
                  | 2 => if mode == 0 then Call ∪ s1V10S ∪ s2UseS else Call ∪ s1V10S ∪ ((Mrem ∩ S1lo) ∩ Vc)
                  | 3 => Call ∪ s1V10S ∪ s2UseS ∪ ((Mrem ∩ S1lo) ∩ Vc)
                  | _ => insert u (cV10S ∪ s1V10S ∪ s2UseS ∪ (Mrem ∩ Vc))
                have hPs0 : Ps 0 = Call := rfl
                have hPs1 : Ps 1 = (if mode == 0 || mode == 1 then Call ∪ s1V10S else Call ∪ ((Mrem ∩ S1lo) ∩ Vc)) := rfl
                have hPs2 : Ps 2 = (if mode == 0 then Call ∪ s1V10S ∪ s2UseS else Call ∪ s1V10S ∪ ((Mrem ∩ S1lo) ∩ Vc)) := rfl
                have hPs3 : Ps 3 = Call ∪ s1V10S ∪ s2UseS ∪ ((Mrem ∩ S1lo) ∩ Vc) := rfl
                have hPs4 : Ps 4 = insert u (cV10S ∪ s1V10S ∪ s2UseS ∪ (Mrem ∩ Vc)) := rfl
                have hPsub : ∀ i : Fin 5, Ps i ⊆ Vc := fun i => by
                  have hCall : Call ⊆ Vc := Finset.insert_subset huVc (Finset.union_subset Finset.inter_subset_right hcV10_sub_Vc)
                  have hs2U : s2UseS ⊆ Vc := by dsimp only [s2UseS]; split_ifs; exact hs2V10_sub_Vc; exact Finset.empty_subset _
                  have h0 : Ps 0 ⊆ Vc := by rw [hPs0]; exact hCall
                  have h1 : Ps 1 ⊆ Vc := by
                    rw [hPs1]; split_ifs
                    · exact Finset.union_subset hCall hs1V10_sub_Vc
                    · exact Finset.union_subset hCall Finset.inter_subset_right
                  have h2 : Ps 2 ⊆ Vc := by
                    rw [hPs2]; split_ifs
                    · exact Finset.union_subset (Finset.union_subset hCall hs1V10_sub_Vc) hs2U
                    · exact Finset.union_subset (Finset.union_subset hCall hs1V10_sub_Vc) Finset.inter_subset_right
                  have h3 : Ps 3 ⊆ Vc := by rw [hPs3]; exact Finset.union_subset (Finset.union_subset (Finset.union_subset hCall hs1V10_sub_Vc) hs2U) Finset.inter_subset_right
                  have h4 : Ps 4 ⊆ Vc := by rw [hPs4]; exact Finset.insert_subset huVc (Finset.union_subset (Finset.union_subset (Finset.union_subset hcV10_sub_Vc hs1V10_sub_Vc) hs2U) Finset.inter_subset_right)
                  fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4
                have hMono : ∀ i j : Fin 5, i.1 ≤ j.1 → Ps i ⊆ Ps j := fun i j hij => by
                  have hsub34 : Ps 3 ⊆ Ps 4 := by
                    rw [hPs3, hPs4]; dsimp only [Call]
                    refine Finset.union_subset (Finset.union_subset (Finset.union_subset ?_
                      (Finset.subset_union_right.trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans (Finset.subset_insert _ _)))))
                      (Finset.subset_union_right.trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))))
                      ((Finset.inter_subset_inter_right Finset.inter_subset_left).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _)))
                    exact Finset.insert_subset_insert u (Finset.union_subset
                      ((Finset.inter_subset_inter_right Finset.inter_subset_left).trans Finset.subset_union_right)
                      (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)))
                  have h01 : Ps 0 ⊆ Ps 1 := by rw [hPs0, hPs1]; split_ifs <;> exact Finset.subset_union_left
                  have h12 : Ps 1 ⊆ Ps 2 := by
                    rw [hPs1, hPs2]; split_ifs with h1 h2 h2
                    · exact Finset.subset_union_left
                    · exact Finset.subset_union_left
                    · simp only [Bool.or_eq_true, beq_iff_eq] at h1 h2; omega
                    · exact Finset.union_subset (Finset.subset_union_left.trans Finset.subset_union_left) Finset.subset_union_right
                  have h23 : Ps 2 ⊆ Ps 3 := by
                    rw [hPs2, hPs3]; split_ifs
                    · exact Finset.subset_union_left
                    · exact Finset.union_subset (Finset.union_subset (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
                        (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left))) Finset.subset_union_right
                  fin_cases i <;> fin_cases j <;> dsimp only at hij ⊢ <;> (try omega) <;> first
                    | exact Finset.Subset.rfl
                    | exact h01 | exact h12 | exact h23 | exact hsub34
                    | exact h01.trans h12 | exact h12.trans h23 | exact h23.trans hsub34
                    | exact (h01.trans h12).trans h23 | exact (h12.trans h23).trans hsub34
                    | exact ((h01.trans h12).trans h23).trans hsub34
                -- Pick lex-max matching M on (Ec, Vc)!
                obtain ⟨M, hM, hMmax⟩ := exists_lex_max_matching Ec Vc Ps
                -- Degree bounds for u and Mrem!
                have hdegR_u : degR L N u = 12 - c := by
                  have h1 := degR_add_hits L c3 N hC u
                  have h2 := deg2_not_mem_W L hsize hlin hcov hu_notW
                  rw [hhits_eq_before N c hzero u] at h1
                  have hh : hitsBefore N c u = c := by
                    dsimp only [hitsBefore]
                    have heq : (Finset.univ.filter fun j : Fin 6 => j.1 < c ∧ ∃ e ∈ N (ord j), u ∈ e) =
                        Finset.univ.filter fun j : Fin 6 => j.1 < c := by
                      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                      exact ⟨And.left, fun h => ⟨h, hu_hit j h⟩⟩
                    rw [heq]
                    exact (Finset.card_bij (fun j _ => j.1) (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
                      (fun _ _ _ _ h => Fin.ext h) (fun a ha => ⟨⟨a, by have := Finset.mem_range.mp ha; omega⟩,
                        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)).trans (Finset.card_range c)
                  omega
                have hdu_ge : duC ≤ gDeg Ec Vc u := by have := hgDeg_c u; rw [hdegR_u] at this; exact this
                have hdM_ge : ∀ v ∈ Mrem, dLo ≤ gDeg Ec Vc v := fun v hv => by
                  have := (Finset.mem_filter.mp hv).2; have := hgDeg_c v; dsimp only [dLo]; omega
                -- Prove Ps 0 = Call ⊆ mVerts M!
                have hP0_card : (Ps 0).card ≤ ctot := by
                  have h1 : (Ps 0).card ≤ 1 + ((Mrem ∩ Clo) ∩ Vc).card + cV10S.card := by
                    rw [hPs0]; dsimp only [Call]
                    exact (Finset.card_insert_le _ _).trans (by have := Finset.card_union_le ((Mrem ∩ Clo) ∩ Vc) cV10S; omega)
                  have hclA_ge : ((Mrem ∩ Clo) ∩ Vc).card ≤ clAct := by
                    dsimp only [clAct]; split_ifs
                    · exact Finset.card_le_card (Finset.inter_subset_inter_right Finset.inter_subset_right)
                    · exact (Finset.card_le_card (Finset.inter_subset_left.trans Finset.inter_subset_right)).trans (by omega)
                  omega
                have hP0_matched : Ps 0 ⊆ mVerts M := by
                  refine lex_prefix_all_matched hE2_c hMono hPsub hM hMmax fun v hv => ?_
                  rw [hPs0] at hv; dsimp only [Call] at hv; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter] at hv
                  rcases hv with rfl | ⟨⟨hvM, hvClo⟩, hvVc⟩ | hvC
                  · have : dCmin ≤ duC := hdCmin_le.1.trans (by dsimp only [dC0]; split_ifs; exact Nat.min_le_left _ _; exact le_rfl)
                    omega
                  · have hcl_pos : clAct > 0 := by
                      dsimp only [clAct]; split_ifs
                      · exact Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hvClo, hvVc⟩⟩
                      · have := Finset.card_pos.mpr ⟨v, hvClo⟩; omega
                    have : dCmin ≤ dLo := hdCmin_le.1.trans (by dsimp only [dC0]; rw [if_pos hcl_pos]; exact Nat.min_le_right _ _)
                    have := hdM_ge v hvM; omega
                  · obtain ⟨p, hp, hi, rfl⟩ := (hmem_c v).mp hvC
                    have hs := hbuck_spec.1 p hp
                    have h1 := hdCmin_le.2 p hp
                    have h2 := hdegI_le ⟨p.1, hi⟩ hs.2.1
                    rw [← hs.2.2.2] at h2; omega
                -- Define actual unmatched subsets & list witnesses m1, m2!
                let m1 := s1V10.filter fun p => if hi : p.1 < h then decide ((vOf ⟨p.1, hi⟩).1 ∉ mVerts M) else false
                let m2 := s2Use.filter fun p => if hi : p.1 < h then decide ((vOf ⟨p.1, hi⟩).1 ∉ mVerts M) else false
                set unm1v := s1V10S \ mVerts M
                set unm2v := s2UseS \ mVerts M
                set unm1l := ((Mrem ∩ S1lo) ∩ Vc) \ mVerts M
                set unm2l := ((Mrem ∩ S2lo) ∩ Vc) \ mVerts M
                set unm3l := ((Mrem \ (Clo ∪ S1lo ∪ S2lo)) ∩ Vc) \ mVerts M
                set q1H := m1.length
                set q2H := m2.length
                set q1l := unm1l.card
                set q2l := unm2l.card
                set q3l_real := unm3l.card
                have hm1_card : q1H = unm1v.card := by
                  have hm1_hl : ∀ p ∈ m1, p.1 < h := fun p hp => (hbuck_spec.2.1 p (List.mem_of_mem_filter hp)).1
                  have hbij : unm1v = toFinset m1 hm1_hl := by
                    ext v; rw [htoF_mem]; simp only [unm1v, Finset.mem_sdiff, hmem_s1, m1, List.mem_filter]
                    constructor
                    · rintro ⟨⟨p, hp, hi, rfl⟩, hvnM⟩
                      exact ⟨p, ⟨hp, by rw [dif_pos hi]; simp [hvnM]⟩, hi, rfl⟩
                    · rintro ⟨p, ⟨hp, hcond⟩, hi, rfl⟩
                      rw [dif_pos hi, decide_eq_true_eq] at hcond
                      exact ⟨⟨p, hp, hi, rfl⟩, hcond⟩
                  have hm1_nd0 : (m1.map Prod.fst).Nodup := by
                    dsimp only [m1]
                    exact List.Nodup.sublist (List.Sublist.map Prod.fst List.filter_sublist) hbuck_spec.2.2.2.2.2.1
                  exact (htoF_card m1 hm1_hl hm1_nd0).symm.trans (congrArg Finset.card hbij.symm)
                have hm2_card : q2H = unm2v.card := by
                  by_cases hc4 : c ≤ 4
                  · have hm2_hl : ∀ p ∈ m2, p.1 < h := fun p hp => (hbuck_spec.2.2.1 p (by dsimp only [m2, s2Use] at hp; rw [if_pos hc4] at hp; exact List.mem_of_mem_filter hp)).1
                    have hbij : unm2v = toFinset m2 hm2_hl := by
                      ext v; rw [htoF_mem]; simp only [unm2v, s2UseS, if_pos hc4, Finset.mem_sdiff, hmem_s2, m2, s2Use, List.mem_filter]
                      constructor
                      · rintro ⟨⟨p, hp, hi, rfl⟩, hvnM⟩; exact ⟨p, ⟨hp, by rw [dif_pos hi]; simp [hvnM]⟩, hi, rfl⟩
                      · rintro ⟨p, ⟨hp, hcond⟩, hi, rfl⟩; rw [dif_pos hi, decide_eq_true_eq] at hcond; exact ⟨⟨p, hp, hi, rfl⟩, hcond⟩
                    have hm2_nd0 : (m2.map Prod.fst).Nodup := by
                      have hnd : (s2Use.map Prod.fst).Nodup := by dsimp only [s2Use]; rw [if_pos hc4]; exact hbuck_spec.2.2.2.2.2.2
                      dsimp only [m2]
                      exact List.Nodup.sublist (List.Sublist.map Prod.fst List.filter_sublist) hnd
                    exact (htoF_card m2 hm2_hl hm2_nd0).symm.trans (congrArg Finset.card hbij.symm)
                  · dsimp only [q2H, m2, unm2v, s2Use, s2UseS]; rw [if_neg hc4, if_neg hc4]; simp
                -- Pairwise disjointness of unm1v, unm2v, unm1l, unm2l, unm3l!
                have hdj_unm :
                    Disjoint unm1v unm2v ∧ Disjoint unm1v unm1l ∧ Disjoint unm1v unm2l ∧ Disjoint unm1v unm3l ∧
                    Disjoint unm2v unm1l ∧ Disjoint unm2v unm2l ∧ Disjoint unm2v unm3l ∧
                    Disjoint unm1l unm2l ∧ Disjoint unm1l unm3l ∧ Disjoint unm2l unm3l := by
                  have h1v_spec : ∀ v ∈ unm1v, v ∈ V10 L ∧ missBefore N c v = 1 := fun v hv => by
                    obtain ⟨p, hp, hi, rfl⟩ := (hmem_s1 v).mp (Finset.mem_sdiff.mp hv).1
                    have ha := (hbuck_spec.2.1 p hp).2.1; dsimp only [activeCond] at ha; rw [dif_pos hi] at ha
                    rw [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at ha
                    exact ⟨(vOf ⟨p.1, hi⟩).2, ((hvOf_m ⟨p.1, hi⟩).1 (by by_cases h5 : c = 5; right; exact ⟨h5, by omega⟩; left; omega)).symm.trans (hbuck_spec.2.1 p hp).2.2.1⟩
                  have h2v_spec : ∀ v ∈ unm2v, v ∈ V10 L ∧ missBefore N c v = 0 := fun v hv => by
                    have h := (Finset.mem_sdiff.mp hv).1; dsimp only [s2UseS] at h; split_ifs at h
                    · obtain ⟨p, hp, hi, rfl⟩ := (hmem_s2 v).mp h
                      have ha := (hbuck_spec.2.2.1 p hp).2.1; dsimp only [activeCond] at ha; rw [dif_pos hi] at ha
                      rw [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at ha
                      exact ⟨(vOf ⟨p.1, hi⟩).2, ((hvOf_m ⟨p.1, hi⟩).1 (by by_cases h5 : c = 5; right; exact ⟨h5, by omega⟩; left; omega)).symm.trans (hbuck_spec.2.2.1 p hp).2.2.1⟩
                    · exact (Finset.notMem_empty _ h).elim
                  have h1l_spec : ∀ v ∈ unm1l, v ∈ Mset L ∧ v ∈ S1lo := fun v hv =>
                    ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1).1).1,
                     (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1).2⟩
                  have h2l_spec : ∀ v ∈ unm2l, v ∈ Mset L ∧ v ∈ S2lo := fun v hv =>
                    ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1).1).1,
                     (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1).2⟩
                  have h3l_spec : ∀ v ∈ unm3l, v ∈ Mset L ∧ v ∉ S1lo ∧ v ∉ S2lo := fun v hv =>
                    ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1).1).1,
                     fun h1 => (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1).2 (Finset.mem_union_left _ (Finset.mem_union_right _ h1)),
                     fun h2 => (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1).2 (Finset.mem_union_right _ h2)⟩
                  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                  all_goals refine Finset.disjoint_left.mpr fun v h1 h2 => ?_
                  · have := (h1v_spec v h1).2; have := (h2v_spec v h2).2; omega
                  · exact Finset.disjoint_left.mp hV10_M_dj (h1v_spec v h1).1 (h1l_spec v h2).1
                  · exact Finset.disjoint_left.mp hV10_M_dj (h1v_spec v h1).1 (h2l_spec v h2).1
                  · exact Finset.disjoint_left.mp hV10_M_dj (h1v_spec v h1).1 (h3l_spec v h2).1
                  · exact Finset.disjoint_left.mp hV10_M_dj (h2v_spec v h1).1 (h1l_spec v h2).1
                  · exact Finset.disjoint_left.mp hV10_M_dj (h2v_spec v h1).1 (h2l_spec v h2).1
                  · exact Finset.disjoint_left.mp hV10_M_dj (h2v_spec v h1).1 (h3l_spec v h2).1
                  · exact Finset.disjoint_left.mp hdj_12 (h1l_spec v h1).2 (h2l_spec v h2).2
                  · exact (h3l_spec v h2).2.1 (h1l_spec v h1).2
                  · exact (h3l_spec v h2).2.2 (h2l_spec v h1).2
                -- Bound `T_unm := Ps 4 \ mVerts M` by `totUb`!
                set T_unm := Ps 4 \ mVerts M
                have hsum5_le_T : q1H + q2H + q1l + q2l + q3l_real ≤ T_unm.card := by
                  rw [hm1_card, hm2_card]
                  set U5 := unm1v ∪ unm2v ∪ unm1l ∪ unm2l ∪ unm3l
                  have hsub : U5 ⊆ T_unm := fun v hv => by
                    simp only [U5, Finset.mem_union] at hv
                    have hvnM : v ∉ mVerts M := by rcases hv with (((h | h) | h) | h) | h <;> exact (Finset.mem_sdiff.mp h).2
                    refine Finset.mem_sdiff.mpr ⟨?_, hvnM⟩
                    rw [hPs4]; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter]
                    rcases hv with (((h | h) | h) | h) | h
                    · exact Or.inr (Or.inl (Or.inl (Or.inr (Finset.mem_sdiff.mp h).1)))
                    · exact Or.inr (Or.inl (Or.inr (Finset.mem_sdiff.mp h).1))
                    · exact Or.inr (Or.inr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp h).1).1).1, (Finset.mem_inter.mp (Finset.mem_sdiff.mp h).1).2⟩)
                    · exact Or.inr (Or.inr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp h).1).1).1, (Finset.mem_inter.mp (Finset.mem_sdiff.mp h).1).2⟩)
                    · exact Or.inr (Or.inr ⟨(Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp h).1).1).1, (Finset.mem_inter.mp (Finset.mem_sdiff.mp h).1).2⟩)
                  have hc5 : U5.card = unm1v.card + unm2v.card + q1l + q2l + q3l_real := by
                    dsimp only [U5]
                    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdj_unm.2.2.2.1, hdj_unm.2.2.2.2.2.2.1⟩, hdj_unm.2.2.2.2.2.2.2.2.1⟩, hdj_unm.2.2.2.2.2.2.2.2.2⟩),
                      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdj_unm.2.2.1, hdj_unm.2.2.2.2.2.1⟩, hdj_unm.2.2.2.2.2.2.2.1⟩),
                      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdj_unm.2.1, hdj_unm.2.2.2.2.1⟩),
                      Finset.card_union_of_disjoint hdj_unm.1]
                  exact hc5 ▸ Finset.card_le_card hsub
                set dMinUnm := (s1V10 ++ s2Use).foldl (fun acc p => Nat.min acc p.2) dLo
                set totUb :=
                  if c == 0 then
                    if s == 4 || s == 3 then 1
                    else if s == 9 then (if s0Max == 9 && vs.getD c 0 < h then 0 else 2)
                    else if s == 7 then 2
                    else if s == 6 then 1
                    else 3
                  else if c == 1 && s == 6 then 1
                  else if dMinUnm ≥ 1 then
                    Nat.min (n - 2) (if n < 2 * dMinUnm + 2 then 1 else n - 2 * dMinUnm)
                  else n - 2
                have hT_le_totUb : T_unm.card ≤ totUb := by
                  have hM_ge1 : 1 ≤ M.card := by
                    have hu_inM : u ∈ mVerts M := hP0_matched (Finset.mem_insert_self _ _)
                    obtain ⟨e, heM, _⟩ := Finset.mem_biUnion.mp hu_inM
                    exact Finset.card_pos.mpr ⟨e, heM⟩
                  have hV_le_n2 : (Vc \ mVerts M).card ≤ n - 2 := by
                    have h1 := card_mVerts hE2_c hM; have h2 := Finset.card_sdiff_add_card_eq_card (mVerts_subset hM); omega
                  have hT_le_V : T_unm.card ≤ (Vc \ mVerts M).card :=
                    Finset.card_le_card (Finset.sdiff_subset_sdiff (hPsub 4) (Finset.Subset.refl _))
                  have hEc_c0 : c = 0 → Ec = L2 L := fun hc0 => by
                    have hbi : Finset.univ.biUnion N = ∅ := by
                      ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_exists]
                      intro x he; have := hzero (ord.symm x) (by omega); rw [Equiv.apply_symm_apply] at this; rw [this] at he; exact Finset.notMem_empty _ he
                    dsimp only [Ec, remEdges]; rw [hbi, Finset.sdiff_empty]
                  have hEc_c1 : c ≤ 1 → ∀ e₁ ∈ Finset.univ.biUnion N, ∀ e₂ ∈ Finset.univ.biUnion N, e₁ ≠ e₂ → Disjoint e₁ e₂ := fun hc1 e₁ h1 e₂ h2 hne => by
                    obtain ⟨x₁, _, h1x⟩ := Finset.mem_biUnion.mp h1; obtain ⟨x₂, _, h2x⟩ := Finset.mem_biUnion.mp h2
                    have hj1 : (ord.symm x₁).1 < c := by by_contra hge; rw [← Equiv.apply_symm_apply ord x₁, hzero _ (by omega)] at h1x; exact Finset.notMem_empty _ h1x
                    have hj2 : (ord.symm x₂).1 < c := by by_contra hge; rw [← Equiv.apply_symm_apply ord x₂, hzero _ (by omega)] at h2x; exact Finset.notMem_empty _ h2x
                    have heq : x₁ = x₂ := ord.symm.injective (Fin.ext (by omega))
                    exact hC.2.1 x₁ e₁ h1x e₂ (heq ▸ h2x) hne
                  have hs6_ub : c ≤ 1 → s = 6 → T_unm.card ≤ 1 := fun hc1 hs6 => by
                    have hno5V := no5_in_Vc_of_s67 L hsize hlin hcov h55 hle5 hW12 hno5 c3 hc3 hmax (ord cF) (Or.inl hs6)
                    have hNsub : Finset.univ.biUnion N ⊆ L2 L := Finset.biUnion_subset.mpr fun x _ => hC.1 x
                    obtain ⟨M', hM', hM'1⟩ := s6_match_bound L hsize hlin hcov hle5 hu_notW (supp_subset_W L c3 _) hs6 hNsub (hEc_c1 hc1) hno5V
                    have hP4_sub : Ps 4 ⊆ Vc.filter fun v => 8 ≤ (Ec.filter fun e => v ∈ e).card := fun v hv => by
                      have hvVc := hPsub 4 hv; refine Finset.mem_filter.mpr ⟨hvVc, ?_⟩
                      rw [hPs4] at hv; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter] at hv
                      rcases hv with hvu | (((hvC | hv1) | hv2) | ⟨hvM, _⟩)
                      · rw [hvu]; change 8 ≤ degR L N u; omega
                      · obtain ⟨p, hp, hi, rfl⟩ := (hmem_c v).mp hvC
                        have := degR_add_hits L c3 N hC (vOf ⟨p.1, hi⟩).1; have hd10 := (Finset.mem_filter.mp (vOf ⟨p.1, hi⟩).2).2
                        rw [hhits_eq_before N c hzero] at this
                        have hh : hitsBefore N c (vOf ⟨p.1, hi⟩).1 ≤ 1 := (Finset.card_le_card fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩).trans (by
                          rw [show (Finset.univ.filter fun j : Fin 6 => j.1 < c).card = c from
                            (Finset.card_bij (fun j _ => j.1) (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
                              (fun _ _ _ _ h => Fin.ext h) (fun a ha => ⟨⟨a, by have := Finset.mem_range.mp ha; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)).trans (Finset.card_range c)]; omega)
                        change 8 ≤ degR L N _; omega
                      · obtain ⟨p, hp, hi, rfl⟩ := (hmem_s1 v).mp hv1
                        have := degR_add_hits L c3 N hC (vOf ⟨p.1, hi⟩).1; have hd10 := (Finset.mem_filter.mp (vOf ⟨p.1, hi⟩).2).2
                        rw [hhits_eq_before N c hzero] at this
                        have hh : hitsBefore N c (vOf ⟨p.1, hi⟩).1 ≤ 1 := (Finset.card_le_card fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩).trans (by
                          rw [show (Finset.univ.filter fun j : Fin 6 => j.1 < c).card = c from
                            (Finset.card_bij (fun j _ => j.1) (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
                              (fun _ _ _ _ h => Fin.ext h) (fun a ha => ⟨⟨a, by have := Finset.mem_range.mp ha; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)).trans (Finset.card_range c)]; omega)
                        change 8 ≤ degR L N _; omega
                      · dsimp only [s2UseS] at hv2; split_ifs at hv2
                        · obtain ⟨p, hp, hi, rfl⟩ := (hmem_s2 v).mp hv2
                          have := degR_add_hits L c3 N hC (vOf ⟨p.1, hi⟩).1; have hd10 := (Finset.mem_filter.mp (vOf ⟨p.1, hi⟩).2).2
                          rw [hhits_eq_before N c hzero] at this
                          have hh : hitsBefore N c (vOf ⟨p.1, hi⟩).1 ≤ 1 := (Finset.card_le_card fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩).trans (by
                            rw [show (Finset.univ.filter fun j : Fin 6 => j.1 < c).card = c from
                              (Finset.card_bij (fun j _ => j.1) (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
                                (fun _ _ _ _ h => Fin.ext h) (fun a ha => ⟨⟨a, by have := Finset.mem_range.mp ha; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)).trans (Finset.card_range c)]; omega)
                          change 8 ≤ degR L N _; omega
                        · exact (Finset.notMem_empty _ hv2).elim
                      · exact (Finset.mem_filter.mp hvM).2
                    have hmat := lex_matroid_max hE2_c hMono hPsub hM hMmax 4 hM'
                    have hsp1 := Finset.card_sdiff_add_card_inter (Ps 4) (mVerts M)
                    have hsp2 := Finset.card_sdiff_add_card_inter (Ps 4) (mVerts M')
                    rw [Finset.inter_comm] at hsp1 hsp2
                    have hle_sdiff := Finset.card_le_card (Finset.sdiff_subset_sdiff hP4_sub (Finset.Subset.refl (mVerts M')))
                    dsimp only [Vc, Ec, remEdges] at hle_sdiff; dsimp only [T_unm]; omega
                  -- Every v ∈ T_unm has dMinUnm ≤ gDeg Ec Vc v (since u and cV10S are in Ps 0 ⊆ mVerts M!)!
                  have hdMin_le : dMinUnm ≤ dLo ∧ ∀ p ∈ s1V10 ++ s2Use, dMinUnm ≤ p.2 := by
                    have hfm : ∀ (l : List (ℕ × ℕ)) (init : ℕ), l.foldl (fun acc p => Nat.min acc p.2) init ≤ init ∧
                        ∀ p ∈ l, l.foldl (fun acc p => Nat.min acc p.2) init ≤ p.2 := fun l => by
                      induction l with
                      | nil => intro init; exact ⟨le_rfl, fun _ h => by cases h⟩
                      | cons x xs ihx =>
                          intro init; simp only [List.foldl_cons]
                          obtain ⟨h1, h2⟩ := ihx (Nat.min init x.2)
                          exact ⟨h1.trans (Nat.min_le_left _ _), fun p hp =>
                            (List.mem_cons.mp hp).elim (fun h => h ▸ h1.trans (Nat.min_le_right _ _)) (h2 p)⟩
                    exact hfm (s1V10 ++ s2Use) dLo
                  have hTunm_deg : ∀ v ∈ T_unm, dMinUnm ≤ gDeg Ec Vc v := fun v hv => by
                    obtain ⟨hv4, hvnM⟩ := Finset.mem_sdiff.mp hv
                    rw [hPs4] at hv4; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter] at hv4
                    rcases hv4 with rfl | (((hvC | hv1) | hv2) | ⟨hvM, _⟩)
                    · exact (hvnM (hP0_matched (Finset.mem_insert_self _ _))).elim
                    · exact (hvnM (hP0_matched (Finset.mem_insert_of_mem (Finset.mem_union_right _ hvC)))).elim
                    · obtain ⟨p, hp, hi, rfl⟩ := (hmem_s1 v).mp hv1
                      have h1 := hdMin_le.2 p (List.mem_append_left _ hp)
                      have h2 := hdegI_le ⟨p.1, hi⟩ (hbuck_spec.2.1 p hp).2.1
                      rw [← (hbuck_spec.2.1 p hp).2.2.2] at h2; omega
                    · dsimp only [s2UseS] at hv2; split_ifs at hv2 with hc4
                      · obtain ⟨p, hp, hi, rfl⟩ := (hmem_s2 v).mp hv2
                        have h1 := hdMin_le.2 p (List.mem_append_right _ (by dsimp only [s2Use]; rwa [if_pos hc4]))
                        have h2 := hdegI_le ⟨p.1, hi⟩ (hbuck_spec.2.2.1 p hp).2.1
                        rw [← (hbuck_spec.2.2.1 p hp).2.2.2] at h2; omega
                      · exact (Finset.notMem_empty _ hv2).elim
                    · have := hdM_ge v hvM; omega
                  dsimp only [totUb]
                  by_cases hc0 : c = 0
                  · simp only [hc0, beq_self_eq_true, ite_true]
                    have hEc0 := hEc_c0 hc0
                    by_cases hs43 : s = 4 ∨ s = 3
                    · rw [if_pos (by rcases hs43 with h | h <;> simp [h])]
                      by_contra hgt; push Not at hgt
                      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
                      have hdeg_dLo : ∀ v ∈ T_unm, dLo ≤ gDeg Ec Vc v := fun v hv => by
                        obtain ⟨hv4, hvnM⟩ := Finset.mem_sdiff.mp hv
                        have hd8 : 8 ≤ degR L N v := by
                          rw [hPs4] at hv4; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter] at hv4
                          rcases hv4 with rfl | (((hvC | hv1) | hv2) | ⟨hvM, _⟩)
                          · omega
                          · obtain ⟨p, _, hi, rfl⟩ := (hmem_c v).mp hvC
                            have := degR_add_hits L c3 N hC (vOf ⟨p.1, hi⟩).1; have hd10 := (Finset.mem_filter.mp (vOf ⟨p.1, hi⟩).2).2
                            rw [hhits_eq_before N c hzero, hc0] at this; simp [hitsBefore] at this; omega
                          · obtain ⟨p, _, hi, rfl⟩ := (hmem_s1 v).mp hv1
                            have := degR_add_hits L c3 N hC (vOf ⟨p.1, hi⟩).1; have hd10 := (Finset.mem_filter.mp (vOf ⟨p.1, hi⟩).2).2
                            rw [hhits_eq_before N c hzero, hc0] at this; simp [hitsBefore] at this; omega
                          · dsimp only [s2UseS] at hv2; split_ifs at hv2
                            · obtain ⟨p, _, hi, rfl⟩ := (hmem_s2 v).mp hv2
                              have := degR_add_hits L c3 N hC (vOf ⟨p.1, hi⟩).1; have hd10 := (Finset.mem_filter.mp (vOf ⟨p.1, hi⟩).2).2
                              rw [hhits_eq_before N c hzero, hc0] at this; simp [hitsBefore] at this; omega
                            · exact (Finset.notMem_empty _ hv2).elim
                          · exact (Finset.mem_filter.mp hvM).2
                        have := hgDeg_c v; dsimp only [dLo]; omega
                      have hp := lex_pair_deg_le hE2_c hM hMmax
                        (Finset.mem_sdiff.mpr ⟨hPsub 4 (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩)
                        (Finset.mem_sdiff.mpr ⟨hPsub 4 (Finset.mem_sdiff.mp hy).1, (Finset.mem_sdiff.mp hy).2⟩) hxy
                      have := hdeg_dLo x hx; have := hdeg_dLo y hy
                      rcases hs43 with hs | hs <;> (dsimp only [dLo] at *; omega)
                    · rw [if_neg (by simp only [Bool.or_eq_true, beq_iff_eq]; rintro (h | h) <;> exact hs43 (by omega))]
                      by_cases hs9 : s = 9
                      · rw [if_pos (by simp [hs9])]
                        split_ifs with h9v
                        · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h9v
                          have hlt : (V10 L ∩ supp L c3 (ord cF)).card < (V10 L).card := by
                            rw [hV10_card, ← hvs_get cF]; simpa [cF, hc0] using h9v.2
                          have hne : (V10 L \ supp L c3 (ord cF)).Nonempty := Finset.card_pos.mp (by
                            have := Finset.card_sdiff_add_card_inter (V10 L) (supp L c3 (ord cF)); omega)
                          obtain ⟨v0, hv0⟩ := hne
                          obtain ⟨e₁, e₂, he1L2, he2L2, hdj12, hdj1S, hdj2S⟩ :=
                            max_sq_s9_c0 L hsize hlin hcov hW12 u hu_notW c3 hc3 hmax (ord cF) hs9
                              (fun x => by have := hs_le_s0 (ord.symm x); rw [Equiv.apply_symm_apply] at this; omega)
                              (Finset.mem_sdiff.mp hv0).1 (Finset.mem_sdiff.mp hv0).2
                          have he12_ne : e₁ ≠ e₂ := fun h => by
                            subst h
                            obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hE2_L2 e₁ he1L2]; omega : 0 < e₁.card)
                            exact Finset.disjoint_left.mp hdj12 hx hx
                          have hM2_on : IsMatchOn Ec Vc {e₁, e₂} := ⟨fun e he => by
                            rw [hEc0]; simp only [Finset.mem_insert, Finset.mem_singleton] at he
                            rcases he with rfl | rfl; exact he1L2; exact he2L2,
                            fun e he z hz => by
                              simp only [Finset.mem_insert, Finset.mem_singleton] at he
                              rcases he with rfl | rfl
                              · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hdj1S hz⟩
                              · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hdj2S hz⟩,
                            fun a ha b hb hne => by
                              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
                              rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
                              · exact (hne rfl).elim
                              · exact hdj12
                              · exact hdj12.symm
                              · exact (hne rfl).elim⟩
                          have hM_ge2 : 2 ≤ M.card := by
                            have := lex_max_card hMmax hM2_on; rw [Finset.card_pair he12_ne] at this; exact this
                          have h1 := card_mVerts hE2_c hM; have h2 := Finset.card_sdiff_add_card_eq_card (mVerts_subset hM); omega
                        · omega
                      · rw [if_neg (by simp [hs9])]
                        by_cases hs7 : s = 7
                        · rw [if_pos (by simp [hs7])]
                          have hno5V := no5_in_Vc_of_s67 L hsize hlin hcov h55 hle5 hW12 hno5 c3 hc3 hmax (ord cF) (Or.inr hs7)
                          have hM0 : IsMatchOn (L2 L) Vc M := hEc0 ▸ hM
                          have hmax0 : ∀ M', IsMatchOn (L2 L) Vc M' → lexScore Ps M' ≤ lexScore Ps M := fun M' hM' => hMmax M' (hEc0.symm ▸ hM')
                          have hbd7 := s7_c0_match_bound L hsize hlin hcov hle5 hu_notW (supp_subset_W L c3 _) hs7 hno5V hM0 hmax0
                          have hsub7 : Ps 4 ⊆ Vc.filter fun v => 8 ≤ deg2 L v := fun v hv => by
                            refine Finset.mem_filter.mpr ⟨hPsub 4 hv, ?_⟩
                            rw [hPs4] at hv; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter] at hv
                            rcases hv with rfl | (((hvC | hv1) | hv2) | ⟨hvM, _⟩)
                            · have := deg2_not_mem_W L hsize hlin hcov hu_notW; omega
                            · obtain ⟨p, _, hi, rfl⟩ := (hmem_c v).mp hvC; have := (Finset.mem_filter.mp (vOf ⟨p.1, hi⟩).2).2; omega
                            · obtain ⟨p, _, hi, rfl⟩ := (hmem_s1 v).mp hv1; have := (Finset.mem_filter.mp (vOf ⟨p.1, hi⟩).2).2; omega
                            · dsimp only [s2UseS] at hv2; split_ifs at hv2
                              · obtain ⟨p, _, hi, rfl⟩ := (hmem_s2 v).mp hv2; have := (Finset.mem_filter.mp (vOf ⟨p.1, hi⟩).2).2; omega
                              · exact (Finset.notMem_empty _ hv2).elim
                            · have := (Finset.mem_filter.mp hvM).2; have := degR_add_hits L c3 N hC v; omega
                          exact (Finset.card_le_card (Finset.sdiff_subset_sdiff hsub7 (Finset.Subset.refl _))).trans hbd7
                        · rw [if_neg (by simp [hs7])]
                          by_cases hs6 : s = 6
                          · rw [if_pos (by simp [hs6])]; exact hs6_ub (by omega) hs6
                          · rw [if_neg (by simp [hs6])]
                            -- Remaining s ∈ {5, 8} (since s ≤ 9): if s = 8, n = 5 so n - 2 = 3; if s = 5, dLo = 3, n = 8 => ≤ 2 ≤ 3!
                            have hs_le9 := (hs_le_s0 cF).trans hs0_le9
                            by_cases hs8 : s = 8
                            · omega
                            · have hs5 : s = 5 := by have := hs_ge3 cF; omega
                              by_contra hgt; push Not at hgt
                              obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < T_unm.card)
                              have hdx : 3 ≤ gDeg Ec Vc x := by
                                have hd8 : 8 ≤ degR L N x := by
                                  have hx4 := (Finset.mem_sdiff.mp hx).1
                                  rw [hPs4] at hx4; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter] at hx4
                                  rcases hx4 with rfl | (((hvC | hv1) | hv2) | ⟨hvM, _⟩)
                                  · omega
                                  · obtain ⟨p, _, hi, rfl⟩ := (hmem_c x).mp hvC
                                    have := degR_add_hits L c3 N hC (vOf ⟨p.1, hi⟩).1; have hd10 := (Finset.mem_filter.mp (vOf ⟨p.1, hi⟩).2).2
                                    rw [hhits_eq_before N c hzero, hc0] at this; simp [hitsBefore] at this; omega
                                  · obtain ⟨p, _, hi, rfl⟩ := (hmem_s1 x).mp hv1
                                    have := degR_add_hits L c3 N hC (vOf ⟨p.1, hi⟩).1; have hd10 := (Finset.mem_filter.mp (vOf ⟨p.1, hi⟩).2).2
                                    rw [hhits_eq_before N c hzero, hc0] at this; simp [hitsBefore] at this; omega
                                  · dsimp only [s2UseS] at hv2; split_ifs at hv2
                                    · obtain ⟨p, _, hi, rfl⟩ := (hmem_s2 x).mp hv2
                                      have := degR_add_hits L c3 N hC (vOf ⟨p.1, hi⟩).1; have hd10 := (Finset.mem_filter.mp (vOf ⟨p.1, hi⟩).2).2
                                      rw [hhits_eq_before N c hzero, hc0] at this; simp [hitsBefore] at this; omega
                                    · exact (Finset.notMem_empty _ hv2).elim
                                  · exact (Finset.mem_filter.mp hvM).2
                                have := hgDeg_c x; omega
                              have hdy : 3 ≤ gDeg Ec Vc y := by
                                have hd8 : 8 ≤ degR L N y := by
                                  have hy4 := (Finset.mem_sdiff.mp hy).1
                                  rw [hPs4] at hy4; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter] at hy4
                                  rcases hy4 with rfl | (((hvC | hv1) | hv2) | ⟨hvM, _⟩)
                                  · omega
                                  · obtain ⟨p, _, hi, rfl⟩ := (hmem_c y).mp hvC
                                    have := degR_add_hits L c3 N hC (vOf ⟨p.1, hi⟩).1; have hd10 := (Finset.mem_filter.mp (vOf ⟨p.1, hi⟩).2).2
                                    rw [hhits_eq_before N c hzero, hc0] at this; simp [hitsBefore] at this; omega
                                  · obtain ⟨p, _, hi, rfl⟩ := (hmem_s1 y).mp hv1
                                    have := degR_add_hits L c3 N hC (vOf ⟨p.1, hi⟩).1; have hd10 := (Finset.mem_filter.mp (vOf ⟨p.1, hi⟩).2).2
                                    rw [hhits_eq_before N c hzero, hc0] at this; simp [hitsBefore] at this; omega
                                  · dsimp only [s2UseS] at hv2; split_ifs at hv2
                                    · obtain ⟨p, _, hi, rfl⟩ := (hmem_s2 y).mp hv2
                                      have := degR_add_hits L c3 N hC (vOf ⟨p.1, hi⟩).1; have hd10 := (Finset.mem_filter.mp (vOf ⟨p.1, hi⟩).2).2
                                      rw [hhits_eq_before N c hzero, hc0] at this; simp [hitsBefore] at this; omega
                                    · exact (Finset.notMem_empty _ hv2).elim
                                  · exact (Finset.mem_filter.mp hvM).2
                                have := hgDeg_c y; omega
                              have hp := lex_pair_deg_le hE2_c hM hMmax
                                (Finset.mem_sdiff.mpr ⟨hPsub 4 (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩)
                                (Finset.mem_sdiff.mpr ⟨hPsub 4 (Finset.mem_sdiff.mp hy).1, (Finset.mem_sdiff.mp hy).2⟩) hxy
                              omega
                  · rw [if_neg (by simp [hc0])]
                    by_cases hc16 : c = 1 ∧ s = 6
                    · rw [if_pos (by simp [hc16])]; exact hs6_ub (by omega) hc16.2
                    · rw [if_neg (by simp only [Bool.and_eq_true, beq_iff_eq]; rintro ⟨h1, h2⟩; exact hc16 ⟨h1, h2⟩)]
                      by_cases hd1 : dMinUnm ≥ 1
                      · rw [if_pos hd1]
                        refine Nat.le_min.mpr ⟨hT_le_V.trans hV_le_n2, ?_⟩
                        by_cases h1 : T_unm.card ≤ 1
                        · split_ifs <;> omega
                        · push Not at h1
                          obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h1
                          have hp := lex_pair_deg_le hE2_c hM hMmax
                            (Finset.mem_sdiff.mpr ⟨hPsub 4 (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩)
                            (Finset.mem_sdiff.mpr ⟨hPsub 4 (Finset.mem_sdiff.mp hy).1, (Finset.mem_sdiff.mp hy).2⟩) hxy
                          have := hTunm_deg x hx; have := hTunm_deg y hy
                          split_ifs <;> omega
                      · rw [if_neg hd1]; exact hT_le_V.trans hV_le_n2
                -- Helper: `pairOk` from list of pairs `l` + repNat blocks!
                have hpair_mixed : ∀ (ps : List (ℕ × ℕ)) (hps : ∀ p ∈ ps, ∃ hi : p.1 < h, (vOf ⟨p.1, hi⟩).1 ∈ Vc \ mVerts M ∧ p.2 ≤ gDeg Ec Vc (vOf ⟨p.1, hi⟩).1)
                    (hps_nd : (ps.map Prod.fst).Nodup)
                    (ms : List (Finset (Fin 13) × ℕ))
                    (hms_pw : ms.Pairwise (fun a b => Disjoint a.1 b.1))
                    (hms_ok : ∀ b ∈ ms, b.1 ⊆ Vc \ mVerts M ∧ (∀ v ∈ b.1, v ∈ Mset L ∧ b.2 ≤ gDeg Ec Vc v))
                    (q : ℕ) (hqle : q ≤ (Vc \ mVerts M).card),
                    pairOk n q (ps.map Prod.snd ++ ms.flatMap fun b => repNat b.2 b.1.card) = true := by
                  intro ps hps hps_nd ms hms_pw hms_ok q hqle
                  -- Build injection from Fin (ms.flatMap ...).length into Mset ∩ (Vc \ mVerts M)!
                  have hbuild_m : ∀ (bs : List (Finset (Fin 13) × ℕ)),
                      bs.Pairwise (fun a b => Disjoint a.1 b.1) →
                      (∀ b ∈ bs, b.1 ⊆ Vc \ mVerts M ∧ (∀ v ∈ b.1, v ∈ Mset L ∧ b.2 ≤ gDeg Ec Vc v)) →
                      ∃ f : Fin (bs.flatMap fun b => repNat b.2 b.1.card).length → Fin 13,
                        Function.Injective f ∧
                        ∀ i, f i ∈ Vc \ mVerts M ∧ f i ∈ Mset L ∧ (bs.flatMap fun b => repNat b.2 b.1.card)[i] ≤ gDeg Ec Vc (f i) ∧
                          ∃ b ∈ bs, f i ∈ b.1 := fun bs => by
                    induction bs with
                    | nil => intro _ _; exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
                    | cons b rest ihb =>
                        intro hpw hok
                        obtain ⟨hbdj, hpw_r⟩ := List.pairwise_cons.mp hpw
                        obtain ⟨fr, hfr_inj, hfr_ok⟩ := ihb hpw_r fun x hx => hok x (List.mem_cons_of_mem _ hx)
                        have hb_ok := hok b (List.mem_cons_self ..)
                        let eb : Fin b.1.card ≃ b.1 := b.1.equivFin.symm
                        let l1 := repNat b.2 b.1.card
                        let l2 := rest.flatMap fun x => repNat x.2 x.1.card
                        have hl1 : l1.length = b.1.card := length_repNat b.2 b.1.card
                        have hl2 : l2.length = (rest.flatMap fun x => repNat x.2 x.1.card).length := rfl
                        have hlen_app : (l1 ++ l2).length = l1.length + l2.length := List.length_append
                        change ∃ f : Fin (l1 ++ l2).length → Fin 13,
                          Function.Injective f ∧
                          ∀ i, f i ∈ Vc \ mVerts M ∧ f i ∈ Mset L ∧ (l1 ++ l2)[i] ≤ gDeg Ec Vc (f i) ∧
                            ∃ b' ∈ b :: rest, f i ∈ b'.1
                        let f : Fin (l1 ++ l2).length → Fin 13 := fun i =>
                          if hi : i.1 < l1.length then (eb ⟨i.1, hl1 ▸ hi⟩).1
                          else fr ⟨i.1 - l1.length, by have := i.2; omega⟩
                        refine ⟨f, fun i j heq => ?_, fun i => ?_⟩
                        · dsimp only [f] at heq; split_ifs at heq with hi hj hj
                          · have h1 := eb.injective (Subtype.ext heq); have h2 := congrArg Fin.val h1; exact Fin.ext h2
                          · exfalso; obtain ⟨x, hx, hfx⟩ := (hfr_ok ⟨j.1 - l1.length, by have := j.2; omega⟩).2.2.2
                            exact Finset.disjoint_left.mp (hbdj x hx) (eb ⟨i.1, hl1 ▸ hi⟩).2 (heq ▸ hfx)
                          · exfalso; obtain ⟨x, hx, hfx⟩ := (hfr_ok ⟨i.1 - l1.length, by have := i.2; omega⟩).2.2.2
                            exact Finset.disjoint_left.mp (hbdj x hx) (eb ⟨j.1, hl1 ▸ hj⟩).2 (heq.symm ▸ hfx)
                          · have := congrArg Fin.val (hfr_inj heq); dsimp at this; exact Fin.ext (by omega)
                        · dsimp only [f]; split_ifs with hi
                          · have hm : (l1 ++ l2)[i] = b.2 := by
                              change (l1 ++ l2)[i.1]'i.2 = b.2
                              rw [List.getElem_append_left hi]
                              exact ((mem_repNat b.2 b.1.card _).mp (List.getElem_mem hi)).2
                            rw [hm]
                            exact ⟨hb_ok.1 (eb ⟨i.1, hl1 ▸ hi⟩).2, (hb_ok.2 _ (eb ⟨i.1, hl1 ▸ hi⟩).2).1,
                              (hb_ok.2 _ (eb ⟨i.1, hl1 ▸ hi⟩).2).2, b, List.mem_cons_self .., (eb ⟨i.1, hl1 ▸ hi⟩).2⟩
                          · have hm : (l1 ++ l2)[i] = l2[(⟨i.1 - l1.length, by have := i.2; omega⟩ : Fin l2.length)] := by
                              change (l1 ++ l2)[i.1]'i.2 = l2[i.1 - l1.length]'(by have := i.2; omega)
                              exact List.getElem_append_right (by omega)
                            rw [hm]
                            obtain ⟨h1, h2, h3, x, hx, h4⟩ := hfr_ok ⟨i.1 - l1.length, by have := i.2; omega⟩
                            exact ⟨h1, h2, h3, x, List.mem_cons_of_mem _ hx, h4⟩
                  obtain ⟨fm, hfm_inj, hfm_ok⟩ := hbuild_m ms hms_pw hms_ok
                  let l1 := ps.map Prod.snd
                  let l2 := ms.flatMap fun b => repNat b.2 b.1.card
                  have hl1 : l1.length = ps.length := List.length_map ..
                  have hl2 : l2.length = (ms.flatMap fun b => repNat b.2 b.1.card).length := rfl
                  have hlen_app2 : (l1 ++ l2).length = l1.length + l2.length := List.length_append
                  let f : Fin (l1 ++ l2).length → Fin 13 := fun i =>
                    if hi : i.1 < l1.length then
                      let p := ps[i.1]'(hl1 ▸ hi)
                      (vOf ⟨p.1, (hps p (List.getElem_mem _)).1⟩).1
                    else fm ⟨i.1 - l1.length, by have := i.2; omega⟩
                  have hf_inj : Function.Injective f := fun i j heq => by
                    dsimp only [f] at heq; split_ifs at heq with hi hj hj
                    · have h1 := congrArg Fin.val (vOf.injective (Subtype.ext heq)); dsimp at h1
                      have hnd_get := List.nodup_iff_injective_getElem.mp hps_nd
                      have h2 : (⟨i.1, by rw [List.length_map]; exact hl1 ▸ hi⟩ : Fin (ps.map Prod.fst).length) =
                          ⟨j.1, by rw [List.length_map]; exact hl1 ▸ hj⟩ := hnd_get (by simpa using h1)
                      have h3 := congrArg Fin.val h2; exact Fin.ext h3
                    · exfalso
                      exact Finset.disjoint_left.mp hV10_M_dj (vOf _).2
                        (heq ▸ (hfm_ok ⟨j.1 - l1.length, by have := j.2; omega⟩).2.1)
                    · exfalso
                      exact Finset.disjoint_left.mp hV10_M_dj (vOf _).2
                        (heq.symm ▸ (hfm_ok ⟨i.1 - l1.length, by have := i.2; omega⟩).2.1)
                    · have := congrArg Fin.val (hfm_inj heq); dsimp at this; exact Fin.ext (by omega)
                  have hf_ok : ∀ i, f i ∈ Vc \ mVerts M ∧ (l1 ++ l2)[i] ≤ gDeg Ec Vc (f i) := fun i => by
                    dsimp only [f]; split_ifs with hi
                    · have hm : (l1 ++ l2)[i] = (ps[i.1]'(hl1 ▸ hi)).2 := by
                        change (l1 ++ l2)[i.1]'i.2 = (ps[i.1]'(hl1 ▸ hi)).2
                        rw [List.getElem_append_left hi, List.getElem_map]
                      rw [hm]
                      have hs := (hps (ps[i.1]'(hl1 ▸ hi)) (List.getElem_mem _)).2
                      exact hs
                    · have hm : (l1 ++ l2)[i] = l2[(⟨i.1 - l1.length, by have := i.2; omega⟩ : Fin l2.length)] := by
                        change (l1 ++ l2)[i.1]'i.2 = l2[i.1 - l1.length]'(by have := i.2; omega)
                        exact List.getElem_append_right (by omega)
                      rw [hm]
                      have hs := hfm_ok ⟨i.1 - l1.length, by have := i.2; omega⟩
                      exact ⟨hs.1, hs.2.2.1⟩
                  refine pairOk_of_le n q (l1 ++ l2) fun i j hij => ?_
                  have hi := hf_ok i; have hj := hf_ok j
                  have hp := lex_pair_deg_le hE2_c hM hMmax hi.1 hj.1 (fun h => hij (hf_inj h))
                  omega
                -- Verify k46 bounds at c = 5, s = 3 and c = 4, s = 3!
                have hk46_c5 : ¬ (c = 5 ∧ s = 3 ∧ q1H ≥ 2 ∧ s1V10.length < 6) := fun ⟨hc5, hs3, hq2, hs1lt⟩ => by
                  rw [hm1_card] at hq2
                  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < unm1v.card)
                  have hV10_card' : Vc.card = 10 := by omega
                  have hdeg4_1v : ∀ v ∈ unm1v, 4 ≤ gDeg Ec Vc v := fun v hv => by
                    obtain ⟨p, hp, hi, rfl⟩ := (hmem_s1 v).mp (Finset.mem_sdiff.mp hv).1
                    have hs := hbuck_spec.2.1 p hp
                    have h1 := hdegI_le ⟨p.1, hi⟩ hs.2.1
                    have ha := hs.2.1; dsimp only [activeCond] at ha; rw [dif_pos hi] at ha
                    have hne_c : (blkFin ⟨p.1, hi⟩).1 ≠ 5 := by rw [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at ha; omega
                    have hav4 : (List.range c).foldl (fun acc j => if (blkFin ⟨p.1, hi⟩).1 != j then acc + 1 else acc) 0 = 4 := by
                      rw [← havail_V10_eq c (by omega) (blkFin ⟨p.1, hi⟩) (vOf ⟨p.1, hi⟩).1 (vOf ⟨p.1, hi⟩).2 (hvOf_blk ⟨p.1, hi⟩)]
                      dsimp only [availBefore]
                      have heq : (Finset.univ.filter fun j : Fin 6 => j.1 < c ∧ (vOf ⟨p.1, hi⟩).1 ∉ supp L c3 (ord j)) =
                          (Finset.univ.erase cF).erase (blkFin ⟨p.1, hi⟩) := by
                        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase]
                        exact ⟨fun ⟨h1, hns⟩ => ⟨fun h => hns (h ▸ hvOf_blk ⟨p.1, hi⟩), fun h => by have := congrArg Fin.val h; dsimp [cF] at this; omega⟩,
                          fun ⟨h1, h2⟩ => ⟨by have := j.2; have : j.1 ≠ 5 := fun h => h2 (Fin.ext (by dsimp [cF]; omega)); omega,
                            fun hs => h1 ((hV10_uniq _ (vOf ⟨p.1, hi⟩).2).unique hs (hvOf_blk ⟨p.1, hi⟩))⟩⟩
                      rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨fun h => hne_c (by have := congrArg Fin.val h; dsimp [cF] at this; omega), Finset.mem_univ _⟩),
                        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
                    dsimp only [degOfIdx] at h1; rw [dif_pos hi, hav4, hs.2.2.1] at h1; omega
                  -- Notice Ps 2 contains s1V10S in ALL 3 modes! And every v ∈ Ps 2 \ (insert u s1V10S) has gDeg ≥ 5!
                  -- Wait: if mode = 0, Ps 1 = Call ∪ s1V10S (no s2UseS!). If mode = 1, Ps 1 = Call ∪ s1V10S! If mode = 2, Ps 2 = Call ∪ s1V10S ∪ (Mrem ∩ S1lo ∩ Vc)!
                  -- In fact, at c = 5, s2UseS = ∅ anyway! So Ps 3 = Call ∪ s1V10S ∪ (Mrem ∩ S1lo ∩ Vc) for ALL modes!
                  have hlow_in : ∀ v ∈ Ps 3, gDeg Ec Vc v ≤ 4 → v = u ∨ v ∈ s1V10S := by
                    intro v hv hd4
                    rw [hPs3] at hv; dsimp only [Call, s2UseS] at hv; rw [if_neg (by omega : ¬ c ≤ 4)] at hv
                    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_inter, Finset.notMem_empty, or_false] at hv
                    rcases hv with (((rfl | (⟨⟨hvM, _⟩, _⟩ | hvC)) | hv1) | ⟨⟨hvM, _⟩, _⟩)
                    · exact Or.inl rfl
                    · exfalso; have := hdM_ge v hvM; dsimp only [dLo] at this; omega
                    · exfalso
                      obtain ⟨p, hp, hi, rfl⟩ := (hmem_c v).mp hvC
                      have hs := hbuck_spec.1 p hp
                      have h1 := hdegI_le ⟨p.1, hi⟩ hs.2.1
                      have ha := hs.2.1; dsimp only [activeCond] at ha; rw [dif_pos hi] at ha
                      have hne_c : (blkFin ⟨p.1, hi⟩).1 ≠ 5 := by rw [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at ha; omega
                      have hav4 : (List.range c).foldl (fun acc j => if (blkFin ⟨p.1, hi⟩).1 != j then acc + 1 else acc) 0 = 4 := by
                        rw [← havail_V10_eq c (by omega) (blkFin ⟨p.1, hi⟩) (vOf ⟨p.1, hi⟩).1 (vOf ⟨p.1, hi⟩).2 (hvOf_blk ⟨p.1, hi⟩)]
                        dsimp only [availBefore]
                        have heq : (Finset.univ.filter fun j : Fin 6 => j.1 < c ∧ (vOf ⟨p.1, hi⟩).1 ∉ supp L c3 (ord j)) =
                            (Finset.univ.erase cF).erase (blkFin ⟨p.1, hi⟩) := by
                          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase]
                          exact ⟨fun ⟨h1, hns⟩ => ⟨fun h => hns (h ▸ hvOf_blk ⟨p.1, hi⟩), fun h => by have := congrArg Fin.val h; dsimp [cF] at this; omega⟩,
                            fun ⟨h1, h2⟩ => ⟨by have := j.2; have : j.1 ≠ 5 := fun h => h2 (Fin.ext (by dsimp [cF]; omega)); omega,
                              fun hs => h1 ((hV10_uniq _ (vOf ⟨p.1, hi⟩).2).unique hs (hvOf_blk ⟨p.1, hi⟩))⟩⟩
                        rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨fun h => hne_c (by have := congrArg Fin.val h; dsimp [cF] at this; omega), Finset.mem_univ _⟩),
                          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
                      dsimp only [degOfIdx] at h1; rw [dif_pos hi, hav4] at h1; have := hs.2.2.1; omega
                    · exact Or.inr hv1
                    · exfalso; have := hdM_ge v hvM; dsimp only [dLo] at this; omega
                  have hxP3 : x ∈ Ps 3 \ mVerts M := Finset.mem_sdiff.mpr ⟨by rw [hPs3]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mp hx).1)), (Finset.mem_sdiff.mp hx).2⟩
                  have hyP3 : y ∈ Ps 3 \ mVerts M := Finset.mem_sdiff.mpr ⟨by rw [hPs3]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mp hy).1)), (Finset.mem_sdiff.mp hy).2⟩
                  rcases lex_k46_low_deg hE2_c hV10_card' hMono hPsub hM hMmax 3 hxP3 hyP3 hxy (hdeg4_1v x hx) (hdeg4_1v y hy) with
                      ⟨I, hIP3, hI6, hIind, hIdeg4⟩ | ⟨S8, hSP3, hS8, hSdeg4⟩
                  · have hI_er_sub : I.erase u ⊆ s1V10S := fun v hv =>
                      (hlow_in v (hIP3 (Finset.mem_of_mem_erase hv)) (hIdeg4 v (Finset.mem_of_mem_erase hv))).resolve_left (Finset.mem_erase.mp hv).1
                    have hI_er_blk : ∀ v ∈ I.erase u, ∃ B ∈ L3 L, B.card = 3 ∧ v ∈ B ∧ B ⊆ I.erase u := fun v hv => by
                      obtain ⟨p, hp, hi, rfl⟩ := (hmem_s1 v).mp (hI_er_sub hv)
                      have hv10 := (vOf ⟨p.1, hi⟩).2
                      have hd10 : deg2 L (vOf ⟨p.1, hi⟩).1 = 10 := (Finset.mem_filter.mp hv10).2
                      obtain ⟨B, hBL, hvB, _, hB3, _⟩ := unique_block_of_deg2_ge_9 L hsize hlin hcov (hV10_subW hv10) (by omega)
                      have h1 := degR_add_hits L c3 N hC (vOf ⟨p.1, hi⟩).1
                      rw [hd10, hhits_eq_before N c hzero] at h1
                      have h2 := hhits_add_miss N hC c (vOf ⟨p.1, hi⟩).1
                      have hne_c : blkFin ⟨p.1, hi⟩ ≠ cF := fun h => by
                        have ha := (hbuck_spec.2.1 p hp).2.1; dsimp only [activeCond] at ha; rw [dif_pos hi] at ha
                        rw [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at ha; exact ha.1 (congrArg Fin.val h)
                      have hm1 := ((hvOf_m ⟨p.1, hi⟩).1 (by by_cases h5 : c = 5; right; exact ⟨h5, fun h => hne_c (Fin.ext (by dsimp [cF]; omega))⟩; left; omega)).symm.trans (hbuck_spec.2.1 p hp).2.2.1
                      have hav4 : availBefore c (vOf ⟨p.1, hi⟩).1 ≤ 4 := by
                        have hsub : Finset.univ.filter (fun j : Fin 6 => j.1 < c ∧ (vOf ⟨p.1, hi⟩).1 ∉ supp L c3 (ord j)) ⊆
                            (Finset.univ.erase cF).erase (blkFin ⟨p.1, hi⟩) := fun j hj =>
                          Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp hj).2.2 (h ▸ hvOf_blk ⟨p.1, hi⟩),
                            Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [cF] at this; have := (Finset.mem_filter.mp hj).2.1; omega, Finset.mem_univ _⟩⟩
                        exact (Finset.card_le_card hsub).trans (by
                          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_c, Finset.mem_univ _⟩),
                            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin])
                      have hB_sub_I : B ⊆ I := fun w hwB => by
                        by_contra hwI
                        have hw_ne : w ≠ (vOf ⟨p.1, hi⟩).1 := fun h => hwI (h ▸ Finset.mem_of_mem_erase hv)
                        have hnotL2 : ({(vOf ⟨p.1, hi⟩).1, w} : Finset (Fin 13)) ∉ L2 L := fun hL2 => by
                          have hne_b : B ≠ {(vOf ⟨p.1, hi⟩).1, w} := fun h => by have := hB3 hd10; rw [h, Finset.card_pair hw_ne.symm] at this; omega
                          have hsub2 : ({(vOf ⟨p.1, hi⟩).1, w} : Finset (Fin 13)) ⊆ B ∩ {(vOf ⟨p.1, hi⟩).1, w} := fun z hz => by
                            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                            rcases hz with rfl | rfl; exact Finset.mem_inter.mpr ⟨hvB, Finset.mem_insert_self _ _⟩
                            exact Finset.mem_inter.mpr ⟨hwB, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
                          have := hlin B (Finset.mem_filter.mp hBL).1 _ (Finset.mem_filter.mp hL2).1 hne_b
                          have := Finset.card_le_card hsub2; rw [Finset.card_pair hw_ne.symm] at this; omega
                        have hnbr_le6 : degR L N (vOf ⟨p.1, hi⟩).1 ≤ 6 := by
                          have hsub_n : (Finset.univ.filter fun z : Fin 13 => ({(vOf ⟨p.1, hi⟩).1, z} : Finset (Fin 13)) ∈ Ec) ⊆ (Finset.univ \ I).erase w := fun z hz => by
                            have hvz := (Finset.mem_filter.mp hz).2
                            exact Finset.mem_erase.mpr ⟨fun h => hnotL2 (Finset.mem_sdiff.mp (h ▸ hvz)).1,
                              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hzI => hIind _ (Finset.mem_of_mem_erase hv) z hzI hvz⟩⟩
                          have hbij : degR L N (vOf ⟨p.1, hi⟩).1 = (Finset.univ.filter fun z : Fin 13 => ({(vOf ⟨p.1, hi⟩).1, z} : Finset (Fin 13)) ∈ Ec).card := by
                            dsimp only [degR]
                            symm
                            refine Finset.card_bij (fun z _ => ({(vOf ⟨p.1, hi⟩).1, z} : Finset (Fin 13)))
                              (fun z hz => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).2, Finset.mem_insert_self _ _⟩)
                              (fun z₁ hz₁ z₂ hz₂ heq => by
                                have h1 := hE2_c {(vOf ⟨p.1, hi⟩).1, z₁} (Finset.mem_filter.mp hz₁).2
                                have hne1 : (vOf ⟨p.1, hi⟩).1 ≠ z₁ := fun h => by rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at h1; omega
                                have hm : z₁ ∈ ({(vOf ⟨p.1, hi⟩).1, z₂} : Finset (Fin 13)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
                                simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                                exact hm.resolve_left hne1.symm)
                              (fun e he => by
                                obtain ⟨heR, hve⟩ := Finset.mem_filter.mp he
                                obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp (hE2_c e heR)
                                simp only [Finset.mem_insert, Finset.mem_singleton] at hve
                                rcases hve with rfl | rfl
                                · exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heR⟩, rfl⟩
                                · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [Finset.pair_comm]⟩, Finset.pair_comm _ _⟩)
                          rw [hbij]
                          exact (Finset.card_le_card hsub_n).trans (by
                            rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwI⟩),
                              card_sdiff_sub (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hI6])
                        omega
                      exact ⟨B, hBL, hB3 hd10, hvB, fun w hwB => Finset.mem_erase.mpr ⟨fun h => hu_notW (Finset.mem_biUnion.mpr ⟨B, hBL, h ▸ hwB⟩), hB_sub_I hwB⟩⟩
                    set Bs := (L3 L).filter fun B => B.card = 3 ∧ B ⊆ I.erase u
                    have hBs_eq : Bs.biUnion id = I.erase u := by
                      ext v; simp only [Finset.mem_biUnion, id, Bs, Finset.mem_filter]
                      exact ⟨fun ⟨B, ⟨_, _, hsub⟩, hvB⟩ => hsub hvB,
                        fun hv => by obtain ⟨B, hBL, hB3, hvB, hsub⟩ := hI_er_blk v hv; exact ⟨B, ⟨Finset.mem_filter.mp hBL, hB3, hsub⟩, hvB⟩⟩
                    have hBs_pd : (Bs : Set (Finset (Fin 13))).PairwiseDisjoint id := fun B₁ h1 B₂ h2 hne =>
                      Finset.disjoint_left.mpr fun v hv1 hv2 => by
                        obtain ⟨p, _, hi, rfl⟩ := (hmem_s1 v).mp (hI_er_sub ((Finset.mem_filter.mp h1).2.2 hv1))
                        have hd10 : deg2 L (vOf ⟨p.1, hi⟩).1 = 10 := (Finset.mem_filter.mp (vOf ⟨p.1, hi⟩).2).2
                        obtain ⟨_, _, _, huniq, _, _⟩ := unique_block_of_deg2_ge_9 L hsize hlin hcov (hV10_subW (vOf ⟨p.1, hi⟩).2) (by omega)
                        exact hne ((huniq B₁ (Finset.mem_filter.mp h1).1 hv1).trans (huniq B₂ (Finset.mem_filter.mp h2).1 hv2).symm)
                    have hdiv3 : (I.erase u).card = 3 * Bs.card := by
                      rw [← hBs_eq, Finset.card_biUnion hBs_pd,
                        Finset.sum_congr rfl fun B hB => (Finset.mem_filter.mp hB).2.1, Finset.sum_const, smul_eq_mul, mul_comm]
                    have h6le : 6 ≤ (I.erase u).card := by
                      by_cases huI : u ∈ I; rw [Finset.card_erase_of_mem huI, hI6] at hdiv3; omega
                      rw [Finset.erase_eq_of_notMem huI, hI6]
                    have := Finset.card_le_card hI_er_sub; omega
                  · have hsub : S8.erase u ⊆ s1V10S := fun v hv =>
                      (hlow_in v (hSP3 (Finset.mem_of_mem_erase hv)) (hSdeg4 v (Finset.mem_of_mem_erase hv))).resolve_left (Finset.mem_erase.mp hv).1
                    have h7 : 7 ≤ (S8.erase u).card := by
                      by_cases huS : u ∈ S8; rw [Finset.card_erase_of_mem huS]; omega
                      rw [Finset.erase_eq_of_notMem huS]; omega
                    have := Finset.card_le_card hsub; omega
                have hk46_c4 : ¬ (c = 4 ∧ s = 3 ∧ order.getD 5 99 ≤ 5 ∧ q2H ≥ 2 ∧ s2Use.length < 6) := fun ⟨hc4, hs3, ho5, hq2, hs2lt⟩ => by
                  rw [hm2_card] at hq2
                  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < unm2v.card)
                  have hV10_card' : Vc.card = 10 := by omega
                  have hdeg4_2v : ∀ v ∈ unm2v, 4 ≤ gDeg Ec Vc v := fun v hv => by
                    have hv2 := (Finset.mem_sdiff.mp hv).1; dsimp only [s2UseS] at hv2; rw [if_pos (by omega)] at hv2
                    obtain ⟨p, hp, hi, rfl⟩ := (hmem_s2 v).mp hv2
                    have hs := hbuck_spec.2.2.1 p hp
                    have h1 := hdegI_le ⟨p.1, hi⟩ hs.2.1
                    have ha := hs.2.1; dsimp only [activeCond] at ha; rw [dif_pos hi] at ha
                    rw [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at ha
                    dsimp only [degOfIdx] at h1; rw [dif_pos hi] at h1; omega
                  have hlow_in : ∀ v ∈ Ps 3, gDeg Ec Vc v ≤ 4 → v ∈ s2UseS := fun v hv hd4 => by
                    rw [hPs3] at hv; dsimp only [Call] at hv
                    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_inter] at hv
                    rcases hv with (((rfl | (⟨⟨hvM, _⟩, _⟩ | hvC)) | hv1) | hv2) | ⟨⟨hvM, _⟩, _⟩
                    · exfalso; dsimp only [duC] at hdu_ge; omega
                    · exfalso; have := hdM_ge v hvM; dsimp only [dLo] at this; omega
                    · exfalso
                      obtain ⟨p, hp, hi, rfl⟩ := (hmem_c v).mp hvC
                      have hs := hbuck_spec.1 p hp
                      have h1 := hdegI_le ⟨p.1, hi⟩ hs.2.1
                      have hav_le4 : (List.range c).foldl (fun acc j => if (blkFin ⟨p.1, hi⟩).1 != j then acc + 1 else acc) 0 ≤ 4 := by
                        rw [← havail_V10_eq c (by omega) (blkFin ⟨p.1, hi⟩) (vOf ⟨p.1, hi⟩).1 (vOf ⟨p.1, hi⟩).2 (hvOf_blk ⟨p.1, hi⟩)]
                        exact (Finset.card_le_card fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩).trans (by
                          rw [show (Finset.univ.filter fun j : Fin 6 => j.1 < c).card = c from
                            (Finset.card_bij (fun j _ => j.1) (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
                              (fun _ _ _ _ h => Fin.ext h) (fun a ha => ⟨⟨a, by have := Finset.mem_range.mp ha; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)).trans (Finset.card_range c)]; omega)
                      dsimp only [degOfIdx] at h1; rw [dif_pos hi] at h1; have := hs.2.2.1; omega
                    · exfalso
                      obtain ⟨p, hp, hi, rfl⟩ := (hmem_s1 v).mp hv1
                      have hs := hbuck_spec.2.1 p hp
                      have h1 := hdegI_le ⟨p.1, hi⟩ hs.2.1
                      have ha := hs.2.1; dsimp only [activeCond] at ha; rw [dif_pos hi] at ha
                      have hne4 : (blkFin ⟨p.1, hi⟩).1 ≠ 4 := by rw [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at ha; omega
                      by_cases hbi5 : (blkFin ⟨p.1, hi⟩).1 = 5
                      · have hbon5 : order.getD (blkFin ⟨p.1, hi⟩).1 0 ≤ s + 2 := by
                          rw [hbi5, horder_get0 ⟨5, by omega⟩]; rw [horder_get99 ⟨5, by omega⟩] at ho5; omega
                        have hav_le4 : (List.range c).foldl (fun acc j => if (blkFin ⟨p.1, hi⟩).1 != j then acc + 1 else acc) 0 ≤ 4 := by
                          rw [← havail_V10_eq c (by omega) (blkFin ⟨p.1, hi⟩) (vOf ⟨p.1, hi⟩).1 (vOf ⟨p.1, hi⟩).2 (hvOf_blk ⟨p.1, hi⟩)]
                          exact (Finset.card_le_card fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩).trans (by
                            rw [show (Finset.univ.filter fun j : Fin 6 => j.1 < c).card = c from
                              (Finset.card_bij (fun j _ => j.1) (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
                                (fun _ _ _ _ h => Fin.ext h) (fun a ha => ⟨⟨a, by have := Finset.mem_range.mp ha; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)).trans (Finset.card_range c)]; omega)
                        dsimp only [degOfIdx] at h1; rw [dif_pos hi, if_pos hbon5, hs.2.2.1] at h1; omega
                      · have hbi_lt4 : (blkFin ⟨p.1, hi⟩).1 < 4 := by have := (blkFin ⟨p.1, hi⟩).2; omega
                        have hav_le3 : (List.range c).foldl (fun acc j => if (blkFin ⟨p.1, hi⟩).1 != j then acc + 1 else acc) 0 ≤ 3 := by
                          rw [← havail_V10_eq c (by omega) (blkFin ⟨p.1, hi⟩) (vOf ⟨p.1, hi⟩).1 (vOf ⟨p.1, hi⟩).2 (hvOf_blk ⟨p.1, hi⟩)]
                          have hsub : Finset.univ.filter (fun j : Fin 6 => j.1 < c ∧ (vOf ⟨p.1, hi⟩).1 ∉ supp L c3 (ord j)) ⊆
                              (Finset.univ.filter fun j : Fin 6 => j.1 < c).erase (blkFin ⟨p.1, hi⟩) := fun j hj =>
                            Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp hj).2.2 (h ▸ hvOf_blk ⟨p.1, hi⟩),
                              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩⟩
                          have hbij : (Finset.univ.filter fun j : Fin 6 => j.1 < c).card = c :=
                            (Finset.card_bij (fun j _ => j.1) (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
                              (fun _ _ _ _ h => Fin.ext h) (fun a ha => ⟨⟨a, by have := Finset.mem_range.mp ha; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)).trans (Finset.card_range c)
                          exact (Finset.card_le_card hsub).trans (by
                            rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩), hbij]; omega)
                        dsimp only [degOfIdx] at h1; rw [dif_pos hi, hs.2.2.1] at h1; omega
                    · exact hv2
                    · exfalso; have := hdM_ge v hvM; dsimp only [dLo] at this; omega
                  have hxP3 : x ∈ Ps 3 \ mVerts M := Finset.mem_sdiff.mpr ⟨by rw [hPs3]; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mp hx).1), (Finset.mem_sdiff.mp hx).2⟩
                  have hyP3 : y ∈ Ps 3 \ mVerts M := Finset.mem_sdiff.mpr ⟨by rw [hPs3]; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mp hy).1), (Finset.mem_sdiff.mp hy).2⟩
                  have hs2_card : s2UseS.card = s2Use.length := by dsimp only [s2UseS, s2Use]; rw [if_pos (by omega), if_pos (by omega)]; exact hs2V10_card
                  rcases lex_k46_low_deg hE2_c hV10_card' hMono hPsub hM hMmax 3 hxP3 hyP3 hxy (hdeg4_2v x hx) (hdeg4_2v y hy) with
                      ⟨I, hIP3, hI6, _, hIdeg4⟩ | ⟨S8, hSP3, hS8, hSdeg4⟩
                  · have := Finset.card_le_card fun v hv => hlow_in v (hIP3 hv) (hIdeg4 v hv); omega
                  · have := Finset.card_le_card fun v hv => hlow_in v (hSP3 hv) (hSdeg4 v hv); omega
                -- Compute next state `ns` and prove `hvCnt + q1H ≤ 1` and `ns ∈ nxtAct` across all 3 modes!
                set clStay := if noV9 then cl - clAct else cl
                set s1Stay := if noV9 then s1l - s1Act else s1l
                set s2Stay := if noV9 then s2l - s2Act else s2l
                set s3lCap := mMax - (cl + s1l + s2l)
                set hvCnt := (vm.filter (fun m => m == 2)).length
                set vm1 := incVm vm (m1.map Prod.fst)
                set vm12 := incVm vm1 (m2.map Prod.fst)
                set vm2 := canonVm vs vm12
                set q3l := if c ≤ 2 then Nat.min s3lCap ((totUb - (q1H + q2H + q1l)) - q2l) else 0
                set ns : OneSt :=
                  if c ≥ 4 then (clStay + q1l, if noV9 then s1Stay else s1l - q1l, 0, vm2)
                  else (clStay + q1l, (if noV9 then s1Stay else s1l - q1l) + q2l, (if noV9 then s2Stay else s2l - q2l) + q3l, vm2)
                -- Common helpers for m1, m2, unm1l, unm2l!
                have hm1_ok : ∀ p ∈ m1, ∃ hi : p.1 < h, (vOf ⟨p.1, hi⟩).1 ∈ Vc \ mVerts M ∧ p.2 ≤ gDeg Ec Vc (vOf ⟨p.1, hi⟩).1 := fun p hp => by
                  obtain ⟨hp1, hcond⟩ := List.mem_filter.mp hp
                  have hs := hbuck_spec.2.1 p hp1; obtain ⟨hi, hact, _, hdeg⟩ := hs
                  rw [dif_pos hi, decide_eq_true_eq] at hcond
                  have hvVc : (vOf ⟨p.1, hi⟩).1 ∈ Vc := hs1V10_sub_Vc ((hmem_s1 _).mpr ⟨p, hp1, hi, rfl⟩)
                  exact ⟨hi, Finset.mem_sdiff.mpr ⟨hvVc, hcond⟩, hdeg ▸ hdegI_le ⟨p.1, hi⟩ hact⟩
                have hm2_ok : ∀ p ∈ m2, ∃ hi : p.1 < h, (vOf ⟨p.1, hi⟩).1 ∈ Vc \ mVerts M ∧ p.2 ≤ gDeg Ec Vc (vOf ⟨p.1, hi⟩).1 := fun p hp => by
                  obtain ⟨hp2, hcond⟩ := List.mem_filter.mp hp
                  have hc4 : c ≤ 4 := by by_contra hgt; dsimp only [s2Use] at hp2; rw [if_neg hgt] at hp2; cases hp2
                  have hp2' : p ∈ s2V10 := by dsimp only [s2Use] at hp2; rwa [if_pos hc4] at hp2
                  have hs := hbuck_spec.2.2.1 p hp2'; obtain ⟨hi, hact, _, hdeg⟩ := hs
                  rw [dif_pos hi, decide_eq_true_eq] at hcond
                  have hvVc : (vOf ⟨p.1, hi⟩).1 ∈ Vc := hs2V10_sub_Vc ((hmem_s2 _).mpr ⟨p, hp2', hi, rfl⟩)
                  exact ⟨hi, Finset.mem_sdiff.mpr ⟨hvVc, hcond⟩, hdeg ▸ hdegI_le ⟨p.1, hi⟩ hact⟩
                have hm1_nd : (m1.map Prod.fst).Nodup := List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) hbuck_spec.2.2.2.2.2.1
                have hm2_nd : (m2.map Prod.fst).Nodup := by
                  by_cases hc4 : c ≤ 4
                  · have hnd : (s2Use.map Prod.fst).Nodup := by dsimp only [s2Use]; rw [if_pos hc4]; exact hbuck_spec.2.2.2.2.2.2
                    exact List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) hnd
                  · dsimp only [m2, s2Use]; rw [if_neg hc4]; simp
                have hm12_nd : ((m1 ++ m2).map Prod.fst).Nodup := by
                  rw [List.map_append, List.nodup_append]
                  refine ⟨hm1_nd, hm2_nd, fun a ha b hb heq => ?_⟩
                  subst heq
                  obtain ⟨p1, hp1, rfl⟩ := List.mem_map.mp ha
                  obtain ⟨p2, hp2, hp2eq⟩ := List.mem_map.mp hb
                  have h1 := (hbuck_spec.2.1 p1 (List.mem_of_mem_filter hp1)).2.2.1
                  have hc4 : c ≤ 4 := by by_contra hgt; have := List.mem_of_mem_filter hp2; dsimp only [s2Use] at this; rw [if_neg hgt] at this; cases this
                  have h2 := (hbuck_spec.2.2.1 p2 (by have := List.mem_of_mem_filter hp2; dsimp only [s2Use] at this; rwa [if_pos hc4] at this)).2.2.1
                  rw [hp2eq] at h2; omega
                have hblk_1l : unm1l ⊆ Vc \ mVerts M ∧ ∀ v ∈ unm1l, v ∈ Mset L ∧ dLo ≤ gDeg Ec Vc v :=
                  ⟨fun v hv => Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).2, (Finset.mem_sdiff.mp hv).2⟩,
                   fun v hv => ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1).1).1,
                     hdM_ge v (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1).1⟩⟩
                have hblk_2l : unm2l ⊆ Vc \ mVerts M ∧ ∀ v ∈ unm2l, v ∈ Mset L ∧ dLo ≤ gDeg Ec Vc v :=
                  ⟨fun v hv => Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).2, (Finset.mem_sdiff.mp hv).2⟩,
                   fun v hv => ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1).1).1,
                     hdM_ge v (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1).1⟩⟩
                have hq1l_le_s1A : q1l ≤ s1Act := by
                  dsimp only [q1l, unm1l, s1Act]; split_ifs
                  · exact Finset.card_le_card (Finset.sdiff_subset.trans (Finset.inter_subset_inter_right Finset.inter_subset_right))
                  · exact (Finset.card_le_card (Finset.sdiff_subset.trans (Finset.inter_subset_left.trans Finset.inter_subset_right))).trans (by omega)
                have hq2l_le_s2A : c < 4 → q2l ≤ s2Act := fun hc4 => by
                  dsimp only [q2l, unm2l, s2Act]; split_ifs
                  · exact Finset.card_le_card (Finset.sdiff_subset.trans (Finset.inter_subset_inter_right Finset.inter_subset_right))
                  · exact (Finset.card_le_card (Finset.sdiff_subset.trans (Finset.inter_subset_left.trans Finset.inter_subset_right))).trans (hS2lo_c hc4)
                have hVc_unm_ge : q1H + q2H + q1l + q2l ≤ (Vc \ mVerts M).card :=
                  le_trans (by omega) (hsum5_le_T.trans (Finset.card_le_card (Finset.sdiff_subset_sdiff (hPsub 4) (Finset.Subset.refl _))))
                -- Prove BOTH `hvCnt + q1H ≤ 1` AND `ns ∈ nxtAct` across mode = 0, mode = 1, mode ≥ 2!
                have hP3_unm_eq : Ps 3 \ mVerts M = unm1v ∪ unm2v ∪ unm1l := by
                  ext v; simp only [hPs3, Finset.mem_sdiff, Finset.mem_union, unm1v, unm2v, unm1l]
                  constructor
                  · rintro ⟨((hC | h1) | h2) | h1l, hvnM⟩
                    · exact (hvnM (hP0_matched hC)).elim
                    · exact Or.inl (Or.inl ⟨h1, hvnM⟩)
                    · exact Or.inl (Or.inr ⟨h2, hvnM⟩)
                    · exact Or.inr ⟨h1l, hvnM⟩
                  · rintro ((⟨h1, hvnM⟩ | ⟨h2, hvnM⟩) | ⟨h1l, hvnM⟩)
                    · exact ⟨Or.inl (Or.inl (Or.inr h1)), hvnM⟩
                    · exact ⟨Or.inl (Or.inr h2), hvnM⟩
                    · exact ⟨Or.inr h1l, hvnM⟩
                have hP3_unm_card : (Ps 3 \ mVerts M).card = q1H + q2H + q1l := by
                  rw [hP3_unm_eq, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdj_unm.2.1, hdj_unm.2.2.2.2.1⟩),
                    Finset.card_union_of_disjoint hdj_unm.1, hm1_card, hm2_card]
                have hP3_card_le : (Ps 3).card ≤ ctot + s1V10.length + s2Use.length + s1Act := by
                  have h1 : (Ps 3).card ≤ (Ps 0).card + s1V10S.card + s2UseS.card + ((Mrem ∩ S1lo) ∩ Vc).card := by
                    rw [hPs3, hPs0]
                    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
                      (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
                  have hs2c : s2UseS.card = s2Use.length := by dsimp only [s2UseS, s2Use]; split_ifs; exact hs2V10_card; rfl
                  have hs1Ac : ((Mrem ∩ S1lo) ∩ Vc).card ≤ s1Act := by
                    dsimp only [s1Act]; split_ifs
                    · exact Finset.card_le_card (Finset.inter_subset_inter_right Finset.inter_subset_right)
                    · exact (Finset.card_le_card (Finset.inter_subset_left.trans Finset.inter_subset_right)).trans (by omega)
                  omega
                have hstep_res : hvCnt + q1H ≤ 1 ∧ ns ∈ nxtAct := by
                  have hpair_m1 : pairOk n q1H (m1.map Prod.snd) = true := by
                    simpa using hpair_mixed m1 hm1_ok hm1_nd [] List.Pairwise.nil (fun _ h => by cases h) q1H (by omega)
                  have hpair_m12 : pairOk n (q1H + q2H) (m1.map Prod.snd ++ m2.map Prod.snd) = true := by
                    have h := hpair_mixed (m1 ++ m2) (fun p hp => (List.mem_append.mp hp).elim (hm1_ok p) (hm2_ok p))
                      hm12_nd [] List.Pairwise.nil (fun _ h => by cases h) (q1H + q2H) (by omega)
                    simpa [List.map_append] using h
                  have hpair_m12l : pairOk n (q1H + q2H + q1l) (m1.map Prod.snd ++ m2.map Prod.snd ++ repNat dLo q1l) = true := by
                    have h := hpair_mixed (m1 ++ m2) (fun p hp => (List.mem_append.mp hp).elim (hm1_ok p) (hm2_ok p))
                      hm12_nd [(unm1l, dLo)] (List.pairwise_singleton _ _) (fun b hb => by simp at hb; subst hb; exact hblk_1l) (q1H + q2H + q1l) (by omega)
                    simpa [List.map_append] using h
                  have hpair_m12ll : pairOk n (q1H + q2H + q1l + q2l) (m1.map Prod.snd ++ m2.map Prod.snd ++ repNat dLo q1l ++ repNat dLo q2l) = true := by
                    have h := hpair_mixed (m1 ++ m2) (fun p hp => (List.mem_append.mp hp).elim (hm1_ok p) (hm2_ok p))
                      hm12_nd [(unm1l, dLo), (unm2l, dLo)] (by simp [List.pairwise_cons, hdj_unm.2.2.2.2.2.2.2.1])
                      (fun b hb => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl; exact hblk_1l; exact hblk_2l)
                      (q1H + q2H + q1l + q2l) (by omega)
                    simpa [List.map_append, List.append_assoc] using h
                  -- Mode 0 vs Mode 1 vs Mode 2 (delegated to extracted `oneStepAct_mode*_mem` lemmas)!
                  by_cases hm0 : mode = 0
                  · have hP1_unm_eq : Ps 1 \ mVerts M = unm1v := by
                      ext v; rw [hPs1, if_pos (by simp [hm0])]; simp only [Finset.mem_sdiff, Finset.mem_union, unm1v]
                      exact ⟨fun ⟨h, hvnM⟩ => ⟨h.resolve_left fun hC => hvnM (hP0_matched hC), hvnM⟩, fun ⟨h1, hvnM⟩ => ⟨Or.inr h1, hvnM⟩⟩
                    have hP1_card : (Ps 1).card ≤ ctot + s1V10.length := by
                      rw [hPs1]; rw [if_pos (by simp [hm0]), ← hPs0]; exact (Finset.card_union_le _ _).trans (by omega)
                    have hP2_unm_eq : Ps 2 \ mVerts M = unm1v ∪ unm2v := by
                      ext v; rw [hPs2, if_pos (by simp [hm0])]; simp only [Finset.mem_sdiff, Finset.mem_union, unm1v, unm2v]
                      exact ⟨fun ⟨h, hvnM⟩ => h.elim (fun h1 => Or.inl ⟨h1.resolve_left fun hC => hvnM (hP0_matched hC), hvnM⟩) (fun h2 => Or.inr ⟨h2, hvnM⟩),
                        fun h => h.elim (fun ⟨h1, hvnM⟩ => ⟨Or.inl (Or.inr h1), hvnM⟩) (fun ⟨h2, hvnM⟩ => ⟨Or.inr h2, hvnM⟩)⟩
                    have hP2_card : (Ps 2).card ≤ ctot + s1V10.length + s2Use.length := by
                      rw [hPs2]; rw [if_pos (by simp [hm0]), ← hPs0]
                      have hs2c : s2UseS.card = s2Use.length := by dsimp only [s2UseS, s2Use]; split_ifs; exact hs2V10_card; rfl
                      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _) |>.trans (by omega)
                    have hm1_any : m1.any (fun p => decide (p.2 + q1H > ctot + s1V10.length)) = false := by
                      rw [List.any_eq_false]; intro p hp; simp only [decide_eq_true_eq, not_lt]
                      obtain ⟨hi, hvm, hdeg⟩ := hm1_ok p hp
                      have hpx := lex_prefix_deg_le hE2_c hMono hPsub hM hMmax 1
                        (by rw [hP1_unm_eq]; exact Finset.mem_sdiff.mpr ⟨(hmem_s1 _).mpr ⟨p, List.mem_of_mem_filter hp, hi, rfl⟩, (Finset.mem_sdiff.mp hvm).2⟩)
                      rw [hP1_unm_eq, ← hm1_card] at hpx; omega
                    have hm2_any : m2.any (fun p => decide (p.2 + (q1H + q2H) > ctot + s1V10.length + s2Use.length)) = false := by
                      rw [List.any_eq_false]; intro p hp; simp only [decide_eq_true_eq, not_lt]
                      obtain ⟨hi, hvm, hdeg⟩ := hm2_ok p hp
                      have hc4 : c ≤ 4 := by by_contra hgt; have := List.mem_of_mem_filter hp; dsimp only [s2Use] at this; rw [if_neg hgt] at this; cases this
                      have hv2 : (vOf ⟨p.1, hi⟩).1 ∈ s2UseS := by
                        dsimp only [s2UseS]; rw [if_pos hc4]; exact (hmem_s2 _).mpr ⟨p, by have := List.mem_of_mem_filter hp; dsimp only [s2Use] at this; rwa [if_pos hc4] at this, hi, rfl⟩
                      have hpx := lex_prefix_deg_le hE2_c hMono hPsub hM hMmax 2
                        (by rw [hP2_unm_eq]; exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv2, (Finset.mem_sdiff.mp hvm).2⟩))
                      rw [hP2_unm_eq, Finset.card_union_of_disjoint hdj_unm.1, ← hm1_card, ← hm2_card] at hpx; omega
                    have hP3_ok : ¬ (q1l ≥ 1 ∧ dLo + (q1H + q2H + q1l) > ctot + s1V10.length + s2Use.length + s1Act) := fun ⟨hq1, hgt⟩ => by
                      obtain ⟨v, hv⟩ := Finset.card_pos.mp hq1
                      have hpx := lex_prefix_deg_le hE2_c hMono hPsub hM hMmax 3 (by rw [hP3_unm_eq]; exact Finset.mem_union_right _ hv)
                      rw [hP3_unm_card] at hpx; have := (hblk_1l.2 v hv).2; omega
                    exact oneStepAct_mode0_mem order vs blk s0Max c mode mMax s h noV9 cl s1l s2l vm clAct s1Act s2Act nxtAct
                      hact (horder_get cF) hvm_len hm0 m1 m2 q1l q2l
                      (mem_subsetsLe_of_filter s1V10 _ totUb (show q1H ≤ totUb by omega))
                      (mem_subsetsLe_of_filter s2Use _ (totUb - q1H) (show q2H ≤ totUb - q1H by omega))
                      hq1l_le_s1A hq2l_le_s2A (show q1H + q2H + q1l + q2l ≤ totUb by omega)
                      hm1_any hk46_c5 hpair_m1 hm2_any hk46_c4 hpair_m12 hP3_ok hpair_m12l hpair_m12ll
                  · by_cases hm1 : mode = 1
                    · have hP1_unm_eq : Ps 1 \ mVerts M = unm1v := by
                        ext v; rw [hPs1, if_pos (by simp [hm1])]; simp only [Finset.mem_sdiff, Finset.mem_union, unm1v]
                        exact ⟨fun ⟨h, hvnM⟩ => ⟨h.resolve_left fun hC => hvnM (hP0_matched hC), hvnM⟩, fun ⟨h1, hvnM⟩ => ⟨Or.inr h1, hvnM⟩⟩
                      have hP1_card : (Ps 1).card ≤ ctot + s1V10.length := by
                        rw [hPs1]; rw [if_pos (by simp [hm1]), ← hPs0]; exact (Finset.card_union_le _ _).trans (by omega)
                      have hP2_unm_eq : Ps 2 \ mVerts M = unm1v ∪ unm1l := by
                        ext v; rw [hPs2, if_neg (by simp [hm1])]; simp only [Finset.mem_sdiff, Finset.mem_union, unm1v, unm1l]
                        exact ⟨fun ⟨h, hvnM⟩ => h.elim (fun h1 => Or.inl ⟨h1.resolve_left fun hC => hvnM (hP0_matched hC), hvnM⟩) (fun h2 => Or.inr ⟨h2, hvnM⟩),
                          fun h => h.elim (fun ⟨h1, hvnM⟩ => ⟨Or.inl (Or.inr h1), hvnM⟩) (fun ⟨h2, hvnM⟩ => ⟨Or.inr h2, hvnM⟩)⟩
                      have hP2_card : (Ps 2).card ≤ ctot + s1V10.length + s1Act := by
                        rw [hPs2]; rw [if_neg (by simp [hm1]), ← hPs0]
                        have hs1Ac : ((Mrem ∩ S1lo) ∩ Vc).card ≤ s1Act := by
                          dsimp only [s1Act]; split_ifs
                          · exact Finset.card_le_card (Finset.inter_subset_inter_right Finset.inter_subset_right)
                          · exact (Finset.card_le_card (Finset.inter_subset_left.trans Finset.inter_subset_right)).trans (by omega)
                        exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _) |>.trans (by omega)
                      have hm1_any : m1.any (fun p => decide (p.2 + q1H > ctot + s1V10.length)) = false := by
                        rw [List.any_eq_false]; intro p hp; simp only [decide_eq_true_eq, not_lt]
                        obtain ⟨hi, hvm, hdeg⟩ := hm1_ok p hp
                        have hpx := lex_prefix_deg_le hE2_c hMono hPsub hM hMmax 1
                          (by rw [hP1_unm_eq]; exact Finset.mem_sdiff.mpr ⟨(hmem_s1 _).mpr ⟨p, List.mem_of_mem_filter hp, hi, rfl⟩, (Finset.mem_sdiff.mp hvm).2⟩)
                        rw [hP1_unm_eq, ← hm1_card] at hpx; omega
                      have hP2_ok : ¬ (q1l ≥ 1 ∧ dLo + (q1H + q1l) > ctot + s1V10.length + s1Act) := fun ⟨hq1, hgt⟩ => by
                        obtain ⟨v, hv⟩ := Finset.card_pos.mp hq1
                        have hpx := lex_prefix_deg_le hE2_c hMono hPsub hM hMmax 2 (by rw [hP2_unm_eq]; exact Finset.mem_union_right _ hv)
                        rw [hP2_unm_eq, Finset.card_union_of_disjoint hdj_unm.2.1, ← hm1_card] at hpx; have := (hblk_1l.2 v hv).2; omega
                      have hm2_any : m2.any (fun p => decide (p.2 + (q1H + q1l + q2H) > ctot + s1V10.length + s1Act + s2Use.length)) = false := by
                        rw [List.any_eq_false]; intro p hp; simp only [decide_eq_true_eq, not_lt]
                        obtain ⟨hi, hvm, hdeg⟩ := hm2_ok p hp
                        have hc4 : c ≤ 4 := by by_contra hgt; have := List.mem_of_mem_filter hp; dsimp only [s2Use] at this; rw [if_neg hgt] at this; cases this
                        have hv2 : (vOf ⟨p.1, hi⟩).1 ∈ s2UseS := by
                          dsimp only [s2UseS]; rw [if_pos hc4]; exact (hmem_s2 _).mpr ⟨p, by have := List.mem_of_mem_filter hp; dsimp only [s2Use] at this; rwa [if_pos hc4] at this, hi, rfl⟩
                        have hpx := lex_prefix_deg_le hE2_c hMono hPsub hM hMmax 3
                          (by rw [hP3_unm_eq]; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv2, (Finset.mem_sdiff.mp hvm).2⟩)))
                        rw [hP3_unm_card] at hpx; omega
                      have hpair_m1l : pairOk n (q1H + q1l) (m1.map Prod.snd ++ repNat dLo q1l) = true := by
                        simpa using hpair_mixed m1 hm1_ok hm1_nd [(unm1l, dLo)] (List.pairwise_singleton _ _)
                          (fun b hb => by simp at hb; subst hb; exact hblk_1l) (q1H + q1l) (by omega)
                      have hpair_m1l2 : pairOk n (q1H + q1l + q2H) (m1.map Prod.snd ++ repNat dLo q1l ++ m2.map Prod.snd) = true := by
                        have hperm_ds : (m1.map Prod.snd ++ repNat dLo q1l ++ m2.map Prod.snd).Perm (m1.map Prod.snd ++ m2.map Prod.snd ++ repNat dLo q1l) := by
                          simp only [List.append_assoc]; exact List.Perm.append_left _ List.perm_append_comm
                        rw [pairOk_perm n (q1H + q1l + q2H) hperm_ds, show q1H + q1l + q2H = q1H + q2H + q1l by omega]
                        exact hpair_m12l
                      have hpair_m1l2l : pairOk n (q1H + q1l + q2H + q2l) (m1.map Prod.snd ++ repNat dLo q1l ++ m2.map Prod.snd ++ repNat dLo q2l) = true := by
                        have hperm_ds : (m1.map Prod.snd ++ repNat dLo q1l ++ m2.map Prod.snd ++ repNat dLo q2l).Perm
                            (m1.map Prod.snd ++ m2.map Prod.snd ++ repNat dLo q1l ++ repNat dLo q2l) := by
                          apply List.Perm.append_right
                          simp only [List.append_assoc]; exact List.Perm.append_left _ List.perm_append_comm
                        rw [pairOk_perm n (q1H + q1l + q2H + q2l) hperm_ds, show q1H + q1l + q2H + q2l = q1H + q2H + q1l + q2l by omega]
                        exact hpair_m12ll
                      exact oneStepAct_mode1_mem order vs blk s0Max c mode mMax s h noV9 cl s1l s2l vm clAct s1Act s2Act nxtAct
                        hact (horder_get cF) hvm_len hm1 m1 m2 q1l q2l
                        (mem_subsetsLe_of_filter s1V10 _ totUb (show q1H ≤ totUb by omega))
                        (mem_subsetsLe_of_filter s2Use _ (totUb - (q1H + q1l)) (show q2H ≤ totUb - (q1H + q1l) by omega))
                        hq1l_le_s1A hq2l_le_s2A (show q1H + q2H + q1l + q2l ≤ totUb by omega)
                        hm1_any hk46_c5 hpair_m1 hP2_ok hpair_m1l hm2_any hk46_c4 hpair_m1l2 hpair_m1l2l
                    · have hne01 : (mode == 0 || mode == 1) = false := by simp [hm0, hm1]
                      have hP1_unm_eq : Ps 1 \ mVerts M = unm1l := by
                        ext v; rw [hPs1, if_neg (by simp [hne01])]; simp only [Finset.mem_sdiff, Finset.mem_union, unm1l]
                        exact ⟨fun ⟨h, hvnM⟩ => ⟨h.resolve_left fun hC => hvnM (hP0_matched hC), hvnM⟩, fun ⟨h1, hvnM⟩ => ⟨Or.inr h1, hvnM⟩⟩
                      have hP1_card : (Ps 1).card ≤ ctot + s1Act := by
                        rw [hPs1]; rw [if_neg (by simp [hne01]), ← hPs0]
                        have hs1Ac : ((Mrem ∩ S1lo) ∩ Vc).card ≤ s1Act := by
                          dsimp only [s1Act]; split_ifs
                          · exact Finset.card_le_card (Finset.inter_subset_inter_right Finset.inter_subset_right)
                          · exact (Finset.card_le_card (Finset.inter_subset_left.trans Finset.inter_subset_right)).trans (by omega)
                        exact (Finset.card_union_le _ _).trans (by omega)
                      have hP2_unm_eq : Ps 2 \ mVerts M = unm1v ∪ unm1l := by
                        ext v; rw [hPs2, if_neg (by simp [hm0])]; simp only [Finset.mem_sdiff, Finset.mem_union, unm1v, unm1l]
                        exact ⟨fun ⟨h, hvnM⟩ => h.elim (fun h1 => Or.inl ⟨h1.resolve_left fun hC => hvnM (hP0_matched hC), hvnM⟩) (fun h2 => Or.inr ⟨h2, hvnM⟩),
                          fun h => h.elim (fun ⟨h1, hvnM⟩ => ⟨Or.inl (Or.inr h1), hvnM⟩) (fun ⟨h2, hvnM⟩ => ⟨Or.inr h2, hvnM⟩)⟩
                      have hP2_card : (Ps 2).card ≤ ctot + s1Act + s1V10.length := by
                        rw [hPs2]; rw [if_neg (by simp [hm0]), ← hPs0]
                        have hs1Ac : ((Mrem ∩ S1lo) ∩ Vc).card ≤ s1Act := by
                          dsimp only [s1Act]; split_ifs
                          · exact Finset.card_le_card (Finset.inter_subset_inter_right Finset.inter_subset_right)
                          · exact (Finset.card_le_card (Finset.inter_subset_left.trans Finset.inter_subset_right)).trans (by omega)
                        exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _) |>.trans (by omega)
                      have hP1_ok : ¬ (q1l ≥ 1 ∧ dLo + q1l > ctot + s1Act) := fun ⟨hq1, hgt⟩ => by
                        obtain ⟨v, hv⟩ := Finset.card_pos.mp hq1
                        have hpx := lex_prefix_deg_le hE2_c hMono hPsub hM hMmax 1 (by rw [hP1_unm_eq]; exact hv)
                        rw [hP1_unm_eq] at hpx; have := (hblk_1l.2 v hv).2; omega
                      have hm1_any : m1.any (fun p => decide (p.2 + (q1l + q1H) > ctot + s1Act + s1V10.length)) = false := by
                        rw [List.any_eq_false]; intro p hp; simp only [decide_eq_true_eq, not_lt]
                        obtain ⟨hi, hvm, hdeg⟩ := hm1_ok p hp
                        have hpx := lex_prefix_deg_le hE2_c hMono hPsub hM hMmax 2
                          (by rw [hP2_unm_eq]; exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨(hmem_s1 _).mpr ⟨p, List.mem_of_mem_filter hp, hi, rfl⟩, (Finset.mem_sdiff.mp hvm).2⟩))
                        rw [hP2_unm_eq, Finset.card_union_of_disjoint hdj_unm.2.1, ← hm1_card] at hpx; omega
                      have hm2_any : m2.any (fun p => decide (p.2 + (q1l + q1H + q2H) > ctot + s1Act + s1V10.length + s2Use.length)) = false := by
                        rw [List.any_eq_false]; intro p hp; simp only [decide_eq_true_eq, not_lt]
                        obtain ⟨hi, hvm, hdeg⟩ := hm2_ok p hp
                        have hc4 : c ≤ 4 := by by_contra hgt; have := List.mem_of_mem_filter hp; dsimp only [s2Use] at this; rw [if_neg hgt] at this; cases this
                        have hv2 : (vOf ⟨p.1, hi⟩).1 ∈ s2UseS := by
                          dsimp only [s2UseS]; rw [if_pos hc4]; exact (hmem_s2 _).mpr ⟨p, by have := List.mem_of_mem_filter hp; dsimp only [s2Use] at this; rwa [if_pos hc4] at this, hi, rfl⟩
                        have hpx := lex_prefix_deg_le hE2_c hMono hPsub hM hMmax 3
                          (by rw [hP3_unm_eq]; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv2, (Finset.mem_sdiff.mp hvm).2⟩)))
                        rw [hP3_unm_card] at hpx; omega
                      have hpair_l : pairOk n q1l (repNat dLo q1l) = true := by
                        simpa using hpair_mixed [] (fun _ h => by cases h) List.nodup_nil [(unm1l, dLo)] (List.pairwise_singleton _ _)
                          (fun b hb => by simp at hb; subst hb; exact hblk_1l) q1l (by omega)
                      have hpair_l1 : pairOk n (q1l + q1H) (repNat dLo q1l ++ m1.map Prod.snd) = true := by
                        have h1 : pairOk n (q1H + q1l) (m1.map Prod.snd ++ repNat dLo q1l) = true := by
                          simpa using hpair_mixed m1 hm1_ok hm1_nd [(unm1l, dLo)] (List.pairwise_singleton _ _)
                            (fun b hb => by simp at hb; subst hb; exact hblk_1l) (q1H + q1l) (by omega)
                        rw [pairOk_perm n (q1l + q1H) List.perm_append_comm, show q1l + q1H = q1H + q1l by omega]
                        exact h1
                      have hpair_l12 : pairOk n (q1l + q1H + q2H) (repNat dLo q1l ++ m1.map Prod.snd ++ m2.map Prod.snd) = true := by
                        have hperm_ds : (repNat dLo q1l ++ m1.map Prod.snd ++ m2.map Prod.snd).Perm (m1.map Prod.snd ++ m2.map Prod.snd ++ repNat dLo q1l) := by
                          rw [List.append_assoc]; exact List.perm_append_comm
                        rw [pairOk_perm n (q1l + q1H + q2H) hperm_ds, show q1l + q1H + q2H = q1H + q2H + q1l by omega]
                        exact hpair_m12l
                      have hpair_l12l : pairOk n (q1l + q1H + q2H + q2l) (repNat dLo q1l ++ m1.map Prod.snd ++ m2.map Prod.snd ++ repNat dLo q2l) = true := by
                        have hperm_ds : (repNat dLo q1l ++ m1.map Prod.snd ++ m2.map Prod.snd ++ repNat dLo q2l).Perm
                            (m1.map Prod.snd ++ m2.map Prod.snd ++ repNat dLo q1l ++ repNat dLo q2l) := by
                          apply List.Perm.append_right; rw [List.append_assoc]; exact List.perm_append_comm
                        rw [pairOk_perm n (q1l + q1H + q2H + q2l) hperm_ds, show q1l + q1H + q2H + q2l = q1H + q2H + q1l + q2l by omega]
                        exact hpair_m12ll
                      exact oneStepAct_mode2_mem order vs blk s0Max c mode mMax s h noV9 cl s1l s2l vm clAct s1Act s2Act nxtAct
                        hact (horder_get cF) hvm_len hm0 hm1 m1 m2 q1l q2l
                        (mem_subsetsLe_of_filter s1V10 _ (totUb - q1l) (show q1H ≤ totUb - q1l by omega))
                        (mem_subsetsLe_of_filter s2Use _ (totUb - (q1l + q1H)) (show q2H ≤ totUb - (q1l + q1H) by omega))
                        hq1l_le_s1A hq2l_le_s2A (show q1H + q2H + q1l + q2l ≤ totUb by omega)
                        hP1_ok hpair_l hm1_any hk46_c5 hpair_l1 hm2_any hk46_c4 hpair_l12 hpair_l12l
                clear hact
                -- Define N', Clo', S1lo', S2lo' and verify InvOne (c + 1)!
                let N' : Fin 6 → Finset (Finset (Fin 13)) := fun x => if x = ord cF then M else N x
                set Clo' := if noV9 then (Clo \ Vc) ∪ unm1l else Clo ∪ unm1l
                set S1lo' := if c ≥ 4 then (if noV9 then S1lo \ Vc else S1lo \ unm1l)
                             else (if noV9 then S1lo \ Vc else S1lo \ unm1l) ∪ unm2l
                set S2lo' := if c ≥ 4 then ∅
                             else (if noV9 then S2lo \ Vc else S2lo \ unm2l) ∪ (if c ≤ 2 then unm3l else ∅)
                refine ⟨N', Clo', S1lo', S2lo', ns, hnxt_in ns (hnxtAct_sub ns hstep_res.2), ?_⟩
                -- Verify Compat L c3 N', hzero', hu_hit'!
                have hC' : Compat L c3 N' := by
                  refine ⟨fun x => by dsimp only [N']; split_ifs; exact hM.1.trans Finset.sdiff_subset; exact hC.1 x,
                    fun x e₁ h1 e₂ h2 hne => by dsimp only [N'] at h1 h2; split_ifs at h1 h2; exact hM.2.2 e₁ h1 e₂ h2 hne; exact hC.2.1 x e₁ h1 e₂ h2 hne,
                    fun x e he => by
                      dsimp only [N'] at he; split_ifs at he with hx
                      · exact Finset.disjoint_left.mpr fun v hv hvs => (Finset.mem_sdiff.mp (hM.2.1 e he hv)).2 (hx ▸ hvs)
                      · exact hC.2.2.1 x e he,
                    fun x y hxy => by
                      dsimp only [N']; split_ifs with hx hy
                      · exact (hxy (hx.trans hy.symm)).elim
                      · exact Finset.disjoint_left.mpr fun e h1 h2 => (Finset.mem_sdiff.mp (hM.1 h1)).2 (Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ _, h2⟩)
                      · exact Finset.disjoint_right.mpr fun e h2 h1 => (Finset.mem_sdiff.mp (hM.1 h2)).2 (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, h1⟩)
                      · exact hC.2.2.2 x y hxy⟩
                have hzero' : ∀ j : Fin 6, c + 1 ≤ j.1 → N' (ord j) = ∅ := fun j hj => by
                  dsimp only [N']; rw [if_neg (fun h => by have := congrArg Fin.val (ord.injective h); dsimp [cF] at this; omega)]
                  exact hzero j (by omega)
                have hu_hit' : ∀ j : Fin 6, j.1 < c + 1 → ∃ e ∈ N' (ord j), u ∈ e := fun j hj => by
                  by_cases hjc : j.1 < c
                  · obtain ⟨e, he, hue⟩ := hu_hit j hjc
                    exact ⟨e, by dsimp only [N']; rw [if_neg (fun h => by have := congrArg Fin.val (ord.injective h); dsimp [cF] at this; omega)]; exact he, hue⟩
                  · have heq : j = cF := Fin.ext (by dsimp [cF]; omega); subst heq
                    obtain ⟨e, heM, hue⟩ := Finset.mem_biUnion.mp (hP0_matched (Finset.mem_insert_self _ _))
                    exact ⟨e, by dsimp only [N']; rw [if_pos rfl]; exact heM, hue⟩
                have hbi' : Finset.univ.biUnion N' = (Finset.univ.biUnion N) ∪ M := by
                  ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, N']
                  constructor
                  · rintro ⟨x, hx⟩; split_ifs at hx with hxe; exact Or.inr hx; exact Or.inl ⟨x, hx⟩
                  · rintro (⟨x, hx⟩ | heM)
                    · by_cases hxe : x = ord cF
                      · subst hxe; rw [hzero cF le_rfl] at hx; exact (Finset.notMem_empty _ hx).elim
                      · exact ⟨x, by rwa [if_neg hxe]⟩
                    · exact ⟨ord cF, by rwa [if_pos rfl]⟩
                have hbi_dj : Disjoint (Finset.univ.biUnion N) M := Finset.disjoint_right.mpr fun e heM heN => (Finset.mem_sdiff.mp (hM.1 heM)).2 heN
                have hdegR'_eq : ∀ v : Fin 13, degR L N' v + (if v ∈ mVerts M then 1 else 0) = degR L N v := fun v => by
                  have h1 := degR_add_hits L c3 N hC v; have h2 := degR_add_hits L c3 N' hC' v
                  have hhits : hitsN N' v = hitsN N v + (if v ∈ mVerts M then 1 else 0) := by
                    dsimp only [hitsN]
                    have hpart : (Finset.univ.filter fun x : Fin 6 => ∃ e ∈ N' x, v ∈ e) =
                        (Finset.univ.filter fun x : Fin 6 => ∃ e ∈ N x, v ∈ e) ∪ (if v ∈ mVerts M then {ord cF} else ∅) := by
                      ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, N']
                      by_cases hx : x = ord cF
                      · subst hx; simp only [ite_true]
                        have hnotN : ¬ ∃ e ∈ N (ord cF), v ∈ e := fun ⟨e, he, _⟩ => by rw [hzero cF le_rfl] at he; exact Finset.notMem_empty _ he
                        by_cases hvM : v ∈ mVerts M
                        · rw [if_pos hvM, Finset.mem_singleton]; simp only [or_true, iff_true]
                          exact Finset.mem_biUnion.mp hvM
                        · rw [if_neg hvM]; simp only [Finset.notMem_empty, or_false]
                          exact ⟨fun h => (hvM (Finset.mem_biUnion.mpr h)).elim, hnotN.elim⟩
                      · rw [if_neg hx]
                        by_cases hvM : v ∈ mVerts M
                        · rw [if_pos hvM, Finset.mem_singleton]; simp [hx]
                        · rw [if_neg hvM]; simp
                    rw [hpart]
                    have hnotmem : ord cF ∉ Finset.univ.filter (fun x : Fin 6 => ∃ e ∈ N x, v ∈ e) := by
                      intro h; obtain ⟨e, he, _⟩ := (Finset.mem_filter.mp h).2; rw [hzero cF le_rfl] at he; exact Finset.notMem_empty _ he
                    by_cases hvM : v ∈ mVerts M
                    · rw [if_pos hvM, if_pos hvM, Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hnotmem), Finset.card_singleton]
                    · rw [if_neg hvM, if_neg hvM, Finset.union_empty, add_zero]
                  omega
                have hmiss_step : ∀ v : Fin 13, missBefore N' (c + 1) v = missBefore N c v + (if v ∈ Vc \ mVerts M then 1 else 0) := fun v => by
                  have hprev : (Finset.univ.filter fun j : Fin 6 => j.1 < c ∧ v ∉ supp L c3 (ord j) ∧ ¬ ∃ e ∈ N' (ord j), v ∈ e) =
                      Finset.univ.filter fun j : Fin 6 => j.1 < c ∧ v ∉ supp L c3 (ord j) ∧ ¬ ∃ e ∈ N (ord j), v ∈ e := by
                    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                    have hne : j.1 < c → ord j ≠ ord cF := fun hj h => by have := congrArg Fin.val (ord.injective h); dsimp [cF] at this; omega
                    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, by dsimp only [N'] at h3; rwa [if_neg (hne h1)] at h3⟩,
                      fun ⟨h1, h2, h3⟩ => ⟨h1, h2, by dsimp only [N']; rwa [if_neg (hne h1)]⟩⟩
                  have hpart : (Finset.univ.filter fun j : Fin 6 => j.1 < c + 1 ∧ v ∉ supp L c3 (ord j) ∧ ¬ ∃ e ∈ N' (ord j), v ∈ e) =
                      (Finset.univ.filter fun j : Fin 6 => j.1 < c ∧ v ∉ supp L c3 (ord j) ∧ ¬ ∃ e ∈ N' (ord j), v ∈ e) ∪
                      (if v ∈ Vc \ mVerts M then {cF} else ∅) := by
                    ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
                    by_cases hvm : v ∈ Vc \ mVerts M
                    · rw [if_pos hvm, Finset.mem_singleton]
                      exact ⟨fun ⟨h1, h2, h3⟩ => if hlt : j.1 < c then Or.inl ⟨hlt, h2, h3⟩ else Or.inr (Fin.ext (by dsimp [cF]; omega)),
                        fun h => h.elim (fun ⟨h1, h2, h3⟩ => ⟨by omega, h2, h3⟩) (fun h => h ▸ ⟨Nat.lt_succ_self c, (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvm).1).2,
                          fun ⟨e, he, hve⟩ => by dsimp only [N'] at he; rw [if_pos rfl] at he; exact (Finset.mem_sdiff.mp hvm).2 (Finset.mem_biUnion.mpr ⟨e, he, hve⟩)⟩)⟩
                    · rw [if_neg hvm]; simp only [Finset.notMem_empty, or_false]
                      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨by
                          by_contra hge; have hjc : j = cF := Fin.ext (by dsimp [cF]; omega); subst hjc
                          apply hvm; refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2⟩, fun hvM => ?_⟩
                          obtain ⟨e, heM, hve⟩ := Finset.mem_biUnion.mp hvM
                          exact h3 ⟨e, by dsimp only [N']; rw [if_pos rfl]; exact heM, hve⟩, h2, h3⟩,
                        fun ⟨h1, h2, h3⟩ => ⟨by omega, h2, h3⟩⟩
                  dsimp only [missBefore]; rw [hpart, hprev]
                  by_cases hvm : v ∈ Vc \ mVerts M
                  · rw [if_pos hvm, if_pos hvm, Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr (by simp [cF])), Finset.card_singleton]
                  · rw [if_neg hvm, if_neg hvm, Finset.union_empty, add_zero]
                have hremAvail_step : ∀ v : Fin 13, remAvail c v = remAvail (c + 1) v + (if v ∈ Vc then 1 else 0) := fun v => by
                  dsimp only [remAvail]
                  have hpart : (Finset.univ.filter fun j : Fin 6 => c ≤ j.1 ∧ v ∉ supp L c3 (ord j)) =
                      (Finset.univ.filter fun j : Fin 6 => c + 1 ≤ j.1 ∧ v ∉ supp L c3 (ord j)) ∪
                      (if v ∈ Vc then {cF} else ∅) := by
                    ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
                    by_cases hvVc : v ∈ Vc
                    · rw [if_pos hvVc, Finset.mem_singleton]
                      exact ⟨fun ⟨h1, h2⟩ => if hgt : c + 1 ≤ j.1 then Or.inl ⟨hgt, h2⟩ else Or.inr (Fin.ext (by dsimp [cF]; omega)),
                        fun h => h.elim (fun ⟨h1, h2⟩ => ⟨by omega, h2⟩) (fun h => h ▸ ⟨le_rfl, (Finset.mem_sdiff.mp hvVc).2⟩)⟩
                    · rw [if_neg hvVc]; simp only [Finset.notMem_empty, or_false]
                      exact ⟨fun ⟨h1, h2⟩ => ⟨by
                          by_contra hlt; have hjc : j = cF := Fin.ext (by dsimp [cF]; omega); subst hjc
                          exact hvVc (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2⟩), h2⟩,
                        fun ⟨h1, h2⟩ => ⟨by omega, h2⟩⟩
                  rw [hpart]
                  by_cases hvVc : v ∈ Vc
                  · rw [if_pos hvVc, if_pos hvVc, Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr (by simp [cF])), Finset.card_singleton]
                  · rw [if_neg hvVc, if_neg hvVc, Finset.union_empty, add_zero]
                -- Subsets & pairwise disjointness of Clo', S1lo', S2lo'!
                have hunm1l_sub_S1 : unm1l ⊆ S1lo := Finset.sdiff_subset.trans (Finset.inter_subset_left.trans Finset.inter_subset_right)
                have hunm2l_sub_S2 : unm2l ⊆ S2lo := Finset.sdiff_subset.trans (Finset.inter_subset_left.trans Finset.inter_subset_right)
                have hunm3l_sub_M : unm3l ⊆ Mset L := Finset.sdiff_subset.trans (Finset.inter_subset_left.trans (Finset.sdiff_subset.trans (Finset.filter_subset _ _)))
                have hClo'_M : Clo' ⊆ Mset L := by
                  dsimp only [Clo']; split_ifs <;> exact Finset.union_subset (by first | exact Finset.sdiff_subset.trans hClo_M | exact hClo_M) (hunm1l_sub_S1.trans hS1lo_M)
                have hS1lo'_M : S1lo' ⊆ Mset L := by
                  dsimp only [S1lo']; split_ifs <;> first | exact Finset.sdiff_subset.trans hS1lo_M | exact Finset.union_subset (Finset.sdiff_subset.trans hS1lo_M) (hunm2l_sub_S2.trans hS2lo_M)
                have hS2lo'_M : S2lo' ⊆ Mset L := by
                  dsimp only [S2lo']; split_ifs
                  · exact Finset.empty_subset _
                  · exact Finset.union_subset (Finset.sdiff_subset.trans hS2lo_M) hunm3l_sub_M
                  · exact Finset.union_subset (Finset.sdiff_subset.trans hS2lo_M) (Finset.empty_subset _)
                  · exact Finset.union_subset (Finset.sdiff_subset.trans hS2lo_M) hunm3l_sub_M
                  · exact Finset.union_subset (Finset.sdiff_subset.trans hS2lo_M) (Finset.empty_subset _)
                have hdj'_C1 : Disjoint Clo' S1lo' := Finset.disjoint_left.mpr fun v h1 h2 => by
                  dsimp only [Clo', S1lo'] at h1 h2
                  have h1' : v ∈ Clo ∨ v ∈ unm1l := by split_ifs at h1 <;> (rcases Finset.mem_union.mp h1 with h | h; exact Or.inl (by first | exact (Finset.mem_sdiff.mp h).1 | exact h); exact Or.inr h)
                  have h2' : (if noV9 then v ∈ S1lo \ Vc else v ∈ S1lo \ unm1l) ∨ v ∈ unm2l := by
                    by_cases hc4 : c ≥ 4 <;> by_cases hnv : noV9 = true
                    · rw [if_pos hc4, if_pos hnv] at h2; exact Or.inl (by rw [if_pos hnv]; exact h2)
                    · rw [if_pos hc4, if_neg hnv] at h2; exact Or.inl (by rw [if_neg hnv]; exact h2)
                    · rw [if_neg hc4, if_pos hnv] at h2; rcases Finset.mem_union.mp h2 with h | h; exact Or.inl (by rw [if_pos hnv]; exact h); exact Or.inr h
                    · rw [if_neg hc4, if_neg hnv] at h2; rcases Finset.mem_union.mp h2 with h | h; exact Or.inl (by rw [if_neg hnv]; exact h); exact Or.inr h
                  rcases h1' with hC | hu1 <;> rcases h2' with hS1 | hu2
                  · split_ifs at hS1
                    · exact Finset.disjoint_left.mp hdj_C1 hC (Finset.mem_sdiff.mp hS1).1
                    · exact Finset.disjoint_left.mp hdj_C1 hC (Finset.mem_sdiff.mp hS1).1
                  · exact Finset.disjoint_left.mp hdj_C2 hC (hunm2l_sub_S2 hu2)
                  · split_ifs at hS1
                    · exact (Finset.mem_sdiff.mp hS1).2 (Finset.mem_inter.mp (Finset.mem_sdiff.mp hu1).1).2
                    · exact (Finset.mem_sdiff.mp hS1).2 hu1
                  · exact Finset.disjoint_left.mp hdj_12 (hunm1l_sub_S1 hu1) (hunm2l_sub_S2 hu2)
                have hdj'_C2 : Disjoint Clo' S2lo' := Finset.disjoint_left.mpr fun v h1 h2 => by
                  dsimp only [Clo', S2lo'] at h1 h2
                  have h1' : v ∈ Clo ∨ v ∈ unm1l := by split_ifs at h1 <;> (rcases Finset.mem_union.mp h1 with h | h; exact Or.inl (by first | exact (Finset.mem_sdiff.mp h).1 | exact h); exact Or.inr h)
                  by_cases hc4 : c ≥ 4
                  · rw [if_pos hc4] at h2; exact Finset.notMem_empty _ h2
                  · rw [if_neg hc4] at h2
                    rcases Finset.mem_union.mp h2 with hS2 | hu3
                    · have hvS2 : v ∈ S2lo := by split_ifs at hS2 <;> exact (Finset.mem_sdiff.mp hS2).1
                      rcases h1' with hC | hu1
                      · exact Finset.disjoint_left.mp hdj_C2 hC hvS2
                      · exact Finset.disjoint_left.mp hdj_12 (hunm1l_sub_S1 hu1) hvS2
                    · by_cases hc2 : c ≤ 2
                      · rw [if_pos hc2] at hu3
                        have hnotU := (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hu3).1).1).2
                        rcases h1' with hC | hu1
                        · exact hnotU (Finset.mem_union_left _ (Finset.mem_union_left _ hC))
                        · exact hnotU (Finset.mem_union_left _ (Finset.mem_union_right _ (hunm1l_sub_S1 hu1)))
                      · rw [if_neg hc2] at hu3; exact Finset.notMem_empty _ hu3
                have hdj'_12 : Disjoint S1lo' S2lo' := Finset.disjoint_left.mpr fun v h1 h2 => by
                  dsimp only [S1lo', S2lo'] at h1 h2
                  by_cases hc4 : c ≥ 4
                  · rw [if_pos hc4] at h2; exact Finset.notMem_empty _ h2
                  · rw [if_neg hc4] at h1 h2
                    rcases Finset.mem_union.mp h1 with hS1 | hu2 <;> rcases Finset.mem_union.mp h2 with hS2 | hu3
                    · have hvS1 : v ∈ S1lo := by split_ifs at hS1 <;> exact (Finset.mem_sdiff.mp hS1).1
                      have hvS2 : v ∈ S2lo := by split_ifs at hS2 <;> exact (Finset.mem_sdiff.mp hS2).1
                      exact Finset.disjoint_left.mp hdj_12 hvS1 hvS2
                    · have hvS1 : v ∈ S1lo := by split_ifs at hS1 <;> exact (Finset.mem_sdiff.mp hS1).1
                      split_ifs at hu3
                      · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hu3).1).1).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hvS1))
                      · exact Finset.notMem_empty _ hu3
                    · split_ifs at hS2
                      · exact (Finset.mem_sdiff.mp hS2).2 (Finset.mem_inter.mp (Finset.mem_sdiff.mp hu2).1).2
                      · exact (Finset.mem_sdiff.mp hS2).2 hu2
                    · split_ifs at hu3
                      · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hu3).1).1).2 (Finset.mem_union_right _ (hunm2l_sub_S2 hu2))
                      · exact Finset.notMem_empty _ hu3
                -- Cardinalities of Clo', S1lo', S2lo'!
                have hClo'_c : Clo'.card = clStay + q1l := by
                  dsimp only [Clo', clStay, clAct]; by_cases hnv : noV9 = true
                  · rw [if_pos hnv, if_pos hnv, if_pos hnv]
                    rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left Finset.sdiff_subset (Finset.disjoint_of_subset_right hunm1l_sub_S1 hdj_C1))]
                    have := Finset.card_sdiff_add_card_inter Clo Vc; omega
                  · rw [if_neg hnv, if_neg hnv]
                    rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right hunm1l_sub_S1 hdj_C1), hClo_c]
                have hS1lo'_c : S1lo'.card = if c ≥ 4 then (if noV9 then s1Stay else s1l - q1l) else (if noV9 then s1Stay else s1l - q1l) + q2l := by
                  dsimp only [S1lo', s1Stay, s1Act]; by_cases hc4 : c ≥ 4 <;> by_cases hnv : noV9 = true
                  · rw [if_pos hc4, if_pos hc4]; simp only [hnv, ite_true]
                    have := Finset.card_sdiff_add_card_inter S1lo Vc; omega
                  · rw [if_pos hc4, if_pos hc4, if_neg hnv, if_neg hnv, card_sdiff_sub hunm1l_sub_S1, hS1lo_c]
                  · rw [if_neg hc4, if_neg hc4]; simp only [hnv, ite_true]
                    rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left Finset.sdiff_subset (Finset.disjoint_of_subset_right hunm2l_sub_S2 hdj_12))]
                    have := Finset.card_sdiff_add_card_inter S1lo Vc; omega
                  · rw [if_neg hc4, if_neg hc4, if_neg hnv, if_neg hnv]
                    rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left Finset.sdiff_subset (Finset.disjoint_of_subset_right hunm2l_sub_S2 hdj_12)),
                      card_sdiff_sub hunm1l_sub_S1, hS1lo_c]
                have hS2lo'_c : c + 1 < 4 → S2lo'.card ≤ (if noV9 then s2Stay else s2l - q2l) + q3l := fun hc3 => by
                  dsimp only [S2lo', s2Stay, s2Act]; rw [if_neg (show ¬ c ≥ 4 by omega), if_pos (show c ≤ 2 by omega)]
                  have h4_le_mMax : Clo.card + S1lo.card + S2lo.card + q3l_real ≤ mMax := by
                    have hdj3 : Disjoint (Clo ∪ S1lo ∪ S2lo) unm3l := Finset.disjoint_right.mpr fun v hv3 hU =>
                      (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv3).1).1).2 hU
                    have hsubM : (Clo ∪ S1lo ∪ S2lo) ∪ unm3l ⊆ Mset L :=
                      Finset.union_subset (Finset.union_subset (Finset.union_subset hClo_M hS1lo_M) hS2lo_M) hunm3l_sub_M
                    have hcU : ((Clo ∪ S1lo ∪ S2lo) ∪ unm3l).card = Clo.card + S1lo.card + S2lo.card + q3l_real := by
                      rw [Finset.card_union_of_disjoint hdj3,
                        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdj_C2, hdj_12⟩),
                        Finset.card_union_of_disjoint hdj_C1]
                    exact (hcU ▸ Finset.card_le_card hsubM).trans hmMax
                  have hq3_eq : q3l = Nat.min s3lCap ((totUb - (q1H + q2H + q1l)) - q2l) := by dsimp only [q3l]; rw [if_pos (by omega)]
                  have hS2_le := hS2lo_c (by omega)
                  by_cases hnv : noV9 = true
                  · simp only [hnv, ite_true]
                    have hdj : Disjoint (S2lo \ Vc) unm3l := Finset.disjoint_right.mpr fun v hv3 hv2 =>
                      (Finset.mem_sdiff.mp hv2).2 (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv3).1).2
                    rw [Finset.card_union_of_disjoint hdj]
                    have hs2_sp := Finset.card_sdiff_add_card_inter S2lo Vc
                    rw [hq3_eq]
                    have hle_m : (S2lo \ Vc).card + q3l_real - (s2l - (S2lo ∩ Vc).card) ≤ s3lCap.min ((totUb - (q1H + q2H + q1l)) - q2l) :=
                      Nat.le_min.mpr ⟨by dsimp only [s3lCap]; omega, by omega⟩
                    omega
                  · rw [if_neg hnv, if_neg hnv]
                    have hdj : Disjoint (S2lo \ unm2l) unm3l := Finset.disjoint_right.mpr fun v hv3 hv2 =>
                      (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv3).1).1).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp hv2).1)
                    rw [Finset.card_union_of_disjoint hdj, card_sdiff_sub hunm2l_sub_S2]
                    have hq2l_le : q2l ≤ S2lo.card := Finset.card_le_card hunm2l_sub_S2
                    rw [hq3_eq]
                    have hle_m : S2lo.card - q2l + q3l_real - (s2l - q2l) ≤ s3lCap.min ((totUb - (q1H + q2H + q1l)) - q2l) :=
                      Nat.le_min.mpr ⟨by dsimp only [s3lCap]; omega, by omega⟩
                    omega
                -- Verify `hnoV9_F'` (when noV9 = false)!
                have hnoV9_F' : noV9 = false → ∀ v ∈ Mset L, 8 ≤ degR L N' v →
                    missBefore N' (c + 1) v ≤ 3 ∧
                    (v ∈ Clo' → missBefore N' (c + 1) v = 3) ∧
                    (v ∈ S1lo' → missBefore N' (c + 1) v = 2) ∧
                    (v ∈ S2lo' → missBefore N' (c + 1) v = 1) ∧
                    (v ∉ Clo' → c + 1 < 6 → missBefore N' (c + 1) v ≤ 2) ∧
                    (v ∉ Clo' → v ∉ S1lo' → c + 1 < 5 → missBefore N' (c + 1) v ≤ 1) ∧
                    (v ∉ Clo' → v ∉ S1lo' → v ∉ S2lo' → c + 1 < 4 → missBefore N' (c + 1) v = 0) := fun hnf v hvM hd8' => by
                  have hd8 : 8 ≤ degR L N v := by have := hdegR'_eq v; omega
                  have hvMr : v ∈ Mrem := Finset.mem_filter.mpr ⟨hvM, hd8⟩
                  obtain ⟨hm3, hmC, hmS1, hmS2, hnotC, hnotC1, hnotC12⟩ := hnoV9_F hnf v hvM hd8
                  have hstep := hmiss_step v
                  have hnotClo_unm : v ∈ Clo → v ∉ Vc \ mVerts M := fun hvC hvm =>
                    (Finset.mem_sdiff.mp hvm).2 (hP0_matched (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hvMr, hvC⟩, (Finset.mem_sdiff.mp hvm).1⟩))))
                  have hmiss_le3' : missBefore N' (c + 1) v ≤ 3 := by
                    by_cases hvm : v ∈ Vc \ mVerts M
                    · have hnotC' : v ∉ Clo := fun hvC => hnotClo_unm hvC hvm
                      have := hnotC hnotC' hc6; rw [if_pos hvm] at hstep; omega
                    · rw [if_neg hvm] at hstep; omega
                  have hvC' : v ∈ Clo' ↔ v ∈ Clo ∨ v ∈ unm1l := by dsimp only [Clo']; rw [if_neg (by simp [hnf]), Finset.mem_union]
                  have hvS1' : v ∈ S1lo' ↔ (v ∈ S1lo ∧ v ∉ unm1l) ∨ (¬ c ≥ 4 ∧ v ∈ unm2l) := by
                    dsimp only [S1lo']; by_cases hc4 : c ≥ 4
                    · rw [if_pos hc4, if_neg (by simp [hnf]), Finset.mem_sdiff]; simp [hc4]
                    · rw [if_neg hc4, if_neg (by simp [hnf]), Finset.mem_union, Finset.mem_sdiff]; simp [hc4]
                  have hvS2' : v ∈ S2lo' ↔ ¬ c ≥ 4 ∧ ((v ∈ S2lo ∧ v ∉ unm2l) ∨ (c ≤ 2 ∧ v ∈ unm3l)) := by
                    dsimp only [S2lo']; by_cases hc4 : c ≥ 4
                    · rw [if_pos hc4]; simp [hc4]
                    · rw [if_neg hc4, if_neg (by simp [hnf]), Finset.mem_union, Finset.mem_sdiff]
                      by_cases hc2 : c ≤ 2; rw [if_pos hc2]; simp [hc4, hc2]; rw [if_neg hc2]; simp [hc4, hc2]
                  refine ⟨hmiss_le3', fun hv => ?_, fun hv => ?_, fun hv => ?_, fun hnC hc5 => ?_, fun hnC hn1 hc4 => ?_, fun hnC hn1 hn2 hc3 => ?_⟩
                  · rcases hvC'.mp hv with h1 | h2
                    · rw [if_neg (hnotClo_unm h1)] at hstep; have := hmC h1; omega
                    · have hvm : v ∈ Vc \ mVerts M := Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp h2).1).2, (Finset.mem_sdiff.mp h2).2⟩
                      rw [if_pos hvm] at hstep; have := hmS1 (hunm1l_sub_S1 h2); omega
                  · rcases hvS1'.mp hv with ⟨h1, hnot1⟩ | ⟨_, h2⟩
                    · have hnotm : v ∉ Vc \ mVerts M := fun hvm => hnot1 (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hvMr, h1⟩, (Finset.mem_sdiff.mp hvm).1⟩, (Finset.mem_sdiff.mp hvm).2⟩)
                      rw [if_neg hnotm] at hstep; have := hmS1 h1; omega
                    · have hvm : v ∈ Vc \ mVerts M := Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp h2).1).2, (Finset.mem_sdiff.mp h2).2⟩
                      rw [if_pos hvm] at hstep; have := hmS2 (hunm2l_sub_S2 h2); omega
                  · rcases (hvS2'.mp hv).2 with ⟨h1, hnot2⟩ | ⟨hc2, h2⟩
                    · have hnotm : v ∉ Vc \ mVerts M := fun hvm => hnot2 (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hvMr, h1⟩, (Finset.mem_sdiff.mp hvm).1⟩, (Finset.mem_sdiff.mp hvm).2⟩)
                      rw [if_neg hnotm] at hstep; have := hmS2 h1; omega
                    · have hvm : v ∈ Vc \ mVerts M := Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp h2).1).2, (Finset.mem_sdiff.mp h2).2⟩
                      have hnotU := (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp h2).1).1).2
                      have hm0 := hnotC12 (fun h => hnotU (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
                        (fun h => hnotU (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
                        (fun h => hnotU (Finset.mem_union_right _ h)) (by omega)
                      rw [if_pos hvm] at hstep; omega
                  · have hnC0 : v ∉ Clo := fun h => hnC (hvC'.mpr (Or.inl h))
                    have hnu1 : v ∉ unm1l := fun h => hnC (hvC'.mpr (Or.inr h))
                    by_cases hvm : v ∈ Vc \ mVerts M
                    · have hnS1 : v ∉ S1lo := fun h1 => hnu1 (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hvMr, h1⟩, (Finset.mem_sdiff.mp hvm).1⟩, (Finset.mem_sdiff.mp hvm).2⟩)
                      have := hnotC1 hnC0 hnS1 (by omega); rw [if_pos hvm] at hstep; omega
                    · have := hnotC hnC0 hc6; rw [if_neg hvm] at hstep; omega
                  · have hnC0 : v ∉ Clo := fun h => hnC (hvC'.mpr (Or.inl h))
                    have hnS1 : v ∉ S1lo := fun h1 => by
                      by_cases hvm : v ∈ Vc \ mVerts M
                      · exact hnC (hvC'.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hvMr, h1⟩, (Finset.mem_sdiff.mp hvm).1⟩, (Finset.mem_sdiff.mp hvm).2⟩)))
                      · exact hn1 (hvS1'.mpr (Or.inl ⟨h1, fun hu => hvm (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp hu).1).2, (Finset.mem_sdiff.mp hu).2⟩)⟩))
                    by_cases hvm : v ∈ Vc \ mVerts M
                    · have hnS2 : v ∉ S2lo := fun h2 => hn1 (hvS1'.mpr (Or.inr ⟨by omega, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hvMr, h2⟩, (Finset.mem_sdiff.mp hvm).1⟩, (Finset.mem_sdiff.mp hvm).2⟩⟩))
                      have := hnotC12 hnC0 hnS1 hnS2 (by omega); rw [if_pos hvm] at hstep; omega
                    · have := hnotC1 hnC0 hnS1 (by omega); rw [if_neg hvm] at hstep; omega
                  · have hnC0 : v ∉ Clo := fun h => hnC (hvC'.mpr (Or.inl h))
                    have hnS1 : v ∉ S1lo := fun h1 => by
                      by_cases hvm : v ∈ Vc \ mVerts M
                      · exact hnC (hvC'.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hvMr, h1⟩, (Finset.mem_sdiff.mp hvm).1⟩, (Finset.mem_sdiff.mp hvm).2⟩)))
                      · exact hn1 (hvS1'.mpr (Or.inl ⟨h1, fun hu => hvm (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp hu).1).2, (Finset.mem_sdiff.mp hu).2⟩)⟩))
                    have hnS2 : v ∉ S2lo := fun h2 => by
                      by_cases hvm : v ∈ Vc \ mVerts M
                      · exact hn1 (hvS1'.mpr (Or.inr ⟨by omega, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hvMr, h2⟩, (Finset.mem_sdiff.mp hvm).1⟩, (Finset.mem_sdiff.mp hvm).2⟩⟩))
                      · exact hn2 (hvS2'.mpr ⟨by omega, Or.inl ⟨h2, fun hu => hvm (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp hu).1).2, (Finset.mem_sdiff.mp hu).2⟩)⟩⟩)
                    have hnotm : v ∉ Vc \ mVerts M := fun hvm =>
                      hn2 (hvS2'.mpr ⟨by omega, Or.inr ⟨by omega, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hvMr, fun hU => by
                        simp only [Finset.mem_union] at hU; rcases hU with (h | h) | h; exact hnC0 h; exact hnS1 h; exact hnS2 h⟩,
                        (Finset.mem_sdiff.mp hvm).1⟩, (Finset.mem_sdiff.mp hvm).2⟩⟩⟩)
                    have := hnotC12 hnC0 hnS1 hnS2 (by omega); rw [if_neg hnotm] at hstep; omega
                -- Verify `hnoV9_T'` (when noV9 = true)!
                have hnoV9_T' : noV9 = true →
                    (if c ≥ 4 then (clStay + q1l) + s1Stay + 0 else (clStay + q1l) + (s1Stay + q2l) + (s2Stay + q3l)) ≤ mMax ∧
                    Clo' = ((Mset L).filter fun v => 8 ≤ degR L N' v ∧ remAvail (c + 1) v = 1) ∧
                    S1lo' = ((Mset L).filter fun v => 8 ≤ degR L N' v ∧ remAvail (c + 1) v = 2) ∧
                    S2lo' = (if c + 1 < 4 then (Mset L).filter fun v => 8 ≤ degR L N' v ∧ remAvail (c + 1) v = 3 else ∅) ∧
                    ∀ v ∈ Mset L, 8 ≤ degR L N' v → 1 ≤ remAvail (c + 1) v := fun hnt => by
                  obtain ⟨hsum_le, hClo_eq, hS1_eq, hS2_eq, hrem_ge1⟩ := hnoV9_T hnt
                  have hM_deg8 : ∀ v ∈ Mset L, deg2 L v = 8 ∧ tVert L v = 2 := hnoV9_spec hnt
                  have hM_degR_le8 : ∀ v ∈ Mset L, degR L N v ≤ 8 := fun v hv => by
                    have := degR_add_hits L c3 N hC v; have := (hM_deg8 v hv).1; omega
                  have hM_stay_iff : ∀ v ∈ Mset L, (8 ≤ degR L N' v ↔ 8 ≤ degR L N v ∧ v ∉ mVerts M) := fun v hv => by
                    have h1 := hdegR'_eq v; have h2 := hM_degR_le8 v hv
                    by_cases hvM : v ∈ mVerts M
                    · rw [if_pos hvM] at h1; exact ⟨fun h => by omega, fun ⟨_, hnot⟩ => (hnot hvM).elim⟩
                    · rw [if_neg hvM] at h1; exact ⟨fun h => ⟨by omega, hvM⟩, fun ⟨h, _⟩ => by omega⟩
                  have hrem_le4 : ∀ v ∈ Mset L, remAvail c v ≤ 4 := fun v hv => by
                    have ht2 := (hM_deg8 v hv).2
                    have hsupp_card : (Finset.univ.filter fun j : Fin 6 => v ∈ supp L c3 (ord j)).card = 2 := by
                      have hbij : (Finset.univ.filter fun j : Fin 6 => v ∈ supp L c3 (ord j)).card = ((L3 L).filter fun b => v ∈ b).card := by
                        symm
                        refine Finset.card_bij (fun b hb => ord.symm (c3 ⟨b, (Finset.mem_filter.mp hb).1⟩))
                          (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                            rw [Equiv.apply_symm_apply]; exact (mem_supp_iff L c3 _ v).mpr ⟨⟨b, (Finset.mem_filter.mp hb).1⟩, (Finset.mem_filter.mp hb).2, rfl⟩⟩)
                          (fun b₁ h1 b₂ h2 heq => by
                            have hc_eq : c3 ⟨b₁, (Finset.mem_filter.mp h1).1⟩ = c3 ⟨b₂, (Finset.mem_filter.mp h2).1⟩ := ord.symm.injective heq
                            by_contra hne
                            exact hc3 ⟨b₁, (Finset.mem_filter.mp h1).1⟩ ⟨b₂, (Finset.mem_filter.mp h2).1⟩
                              (fun h => hne (congrArg Subtype.val h)) ⟨v, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩⟩ hc_eq)
                          (fun j hj => by
                            obtain ⟨A, hvA, hAc⟩ := (mem_supp_iff L c3 (ord j) v).mp (Finset.mem_filter.mp hj).2
                            exact ⟨A.1, Finset.mem_filter.mpr ⟨A.2, hvA⟩, by rw [hAc, Equiv.symm_apply_apply]⟩)
                      rw [hbij]; exact ht2
                    have hsub : (Finset.univ.filter fun j : Fin 6 => c ≤ j.1 ∧ v ∉ supp L c3 (ord j)) ⊆
                        Finset.univ \ (Finset.univ.filter fun j : Fin 6 => v ∈ supp L c3 (ord j)) := fun j hj =>
                      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => (Finset.mem_filter.mp hj).2.2 (Finset.mem_filter.mp h).2⟩
                    exact (Finset.card_le_card hsub).trans (by rw [card_sdiff_sub (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hsupp_card])
                  have hsum_le' : (if c ≥ 4 then (clStay + q1l) + s1Stay + 0 else (clStay + q1l) + (s1Stay + q2l) + (s2Stay + q3l)) ≤ mMax := by
                    dsimp only [clStay, s1Stay, s2Stay, clAct, s1Act, s2Act, q3l, s3lCap]
                    simp only [hnt, ite_true]
                    have hq1_le : q1l ≤ (S1lo ∩ Vc).card := by have := hq1l_le_s1A; dsimp only [s1Act] at this; rwa [if_pos hnt] at this
                    have hcl_le : (Clo ∩ Vc).card ≤ cl := (Finset.card_le_card Finset.inter_subset_left).trans (le_of_eq hClo_c)
                    have hs1_le : (S1lo ∩ Vc).card ≤ s1l := (Finset.card_le_card Finset.inter_subset_left).trans (le_of_eq hS1lo_c)
                    by_cases hc4 : c ≥ 4
                    · rw [if_pos hc4]; omega
                    · rw [if_neg hc4]
                      have hq2_le : q2l ≤ (S2lo ∩ Vc).card := by have := hq2l_le_s2A (by omega); dsimp only [s2Act] at this; rwa [if_pos hnt] at this
                      have hs2_le : (S2lo ∩ Vc).card ≤ s2l := (Finset.card_le_card Finset.inter_subset_left).trans (hS2lo_c (by omega))
                      have hmin_le : Nat.min (mMax - (cl + s1l + s2l)) ((totUb - (q1H + q2H + q1l)) - q2l) ≤ mMax - (cl + s1l + s2l) := Nat.min_le_left _ _
                      split_ifs <;> omega
                  have hClo'_eq : Clo' = ((Mset L).filter fun v => 8 ≤ degR L N' v ∧ remAvail (c + 1) v = 1) := by
                    dsimp only [Clo']; rw [if_pos hnt]; ext v
                    constructor
                    · intro hv
                      rcases Finset.mem_union.mp hv with hv1 | hv2
                      · obtain ⟨hvC, hvnotVc⟩ := Finset.mem_sdiff.mp hv1
                        rw [hClo_eq] at hvC; obtain ⟨hvM, hd8, hr1⟩ := Finset.mem_filter.mp hvC
                        have hvnM : v ∉ mVerts M := fun hm => hvnotVc (mVerts_subset hM hm)
                        have hst := hremAvail_step v; rw [if_neg hvnotVc] at hst
                        exact Finset.mem_filter.mpr ⟨hvM, (hM_stay_iff v hvM).mpr ⟨hd8, hvnM⟩, by omega⟩
                      · obtain ⟨hv2a, hvnM⟩ := Finset.mem_sdiff.mp hv2
                        obtain ⟨hv2b, hvVc⟩ := Finset.mem_inter.mp hv2a
                        obtain ⟨hvMr, hvS1⟩ := Finset.mem_inter.mp hv2b
                        obtain ⟨hvM, hd8⟩ := Finset.mem_filter.mp hvMr
                        rw [hS1_eq] at hvS1; obtain ⟨_, _, hr2⟩ := Finset.mem_filter.mp hvS1
                        have hst := hremAvail_step v; rw [if_pos hvVc] at hst
                        exact Finset.mem_filter.mpr ⟨hvM, (hM_stay_iff v hvM).mpr ⟨hd8, hvnM⟩, by omega⟩
                    · intro hv
                      obtain ⟨hvM, hd8', hr1'⟩ := Finset.mem_filter.mp hv
                      obtain ⟨hd8, hvnM⟩ := (hM_stay_iff v hvM).mp hd8'
                      have hst := hremAvail_step v
                      by_cases hvVc : v ∈ Vc
                      · rw [if_pos hvVc] at hst
                        exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hvM, hd8⟩, by rw [hS1_eq]; exact Finset.mem_filter.mpr ⟨hvM, hd8, by omega⟩⟩, hvVc⟩, hvnM⟩)
                      · rw [if_neg hvVc] at hst
                        exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨by rw [hClo_eq]; exact Finset.mem_filter.mpr ⟨hvM, hd8, by omega⟩, hvVc⟩)
                  have hS1lo'_eq : S1lo' = ((Mset L).filter fun v => 8 ≤ degR L N' v ∧ remAvail (c + 1) v = 2) := by
                    dsimp only [S1lo']; ext v
                    by_cases hc4 : c ≥ 4
                    · rw [if_pos hc4, if_pos hnt]
                      have hle1 : remAvail (c + 1) v ≤ 1 := by
                        have hsub : Finset.univ.filter (fun j : Fin 6 => c + 1 ≤ j.1 ∧ v ∉ supp L c3 (ord j)) ⊆
                            Finset.univ.filter fun j : Fin 6 => 5 ≤ j.1 := fun j hj =>
                          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hj).2.1; omega⟩
                        have hc1 : (Finset.univ.filter fun j : Fin 6 => 5 ≤ j.1).card ≤ 1 := by
                          have heq : (Finset.univ.filter fun j : Fin 6 => 5 ≤ j.1) = {⟨5, by omega⟩} := by
                            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                            exact ⟨fun h => Fin.ext (by have := j.2; dsimp; omega), fun h => h ▸ le_rfl⟩
                          rw [heq, Finset.card_singleton]
                        exact (Finset.card_le_card hsub).trans hc1
                      rw [Finset.mem_sdiff, Finset.mem_filter]
                      constructor
                      · rintro ⟨hvS1, hvnotVc⟩
                        rw [hS1_eq] at hvS1; obtain ⟨_, _, hr2⟩ := Finset.mem_filter.mp hvS1
                        have hst := hremAvail_step v; rw [if_neg hvnotVc] at hst; omega
                      · rintro ⟨_, _, hr2⟩; omega
                    · rw [if_neg hc4, if_pos hnt]
                      constructor
                      · intro hv
                        rcases Finset.mem_union.mp hv with hv1 | hv2
                        · obtain ⟨hvS1, hvnotVc⟩ := Finset.mem_sdiff.mp hv1
                          rw [hS1_eq] at hvS1; obtain ⟨hvM, hd8, hr2⟩ := Finset.mem_filter.mp hvS1
                          have hvnM : v ∉ mVerts M := fun hm => hvnotVc (mVerts_subset hM hm)
                          have hst := hremAvail_step v; rw [if_neg hvnotVc] at hst
                          exact Finset.mem_filter.mpr ⟨hvM, (hM_stay_iff v hvM).mpr ⟨hd8, hvnM⟩, by omega⟩
                        · obtain ⟨hv2a, hvnM⟩ := Finset.mem_sdiff.mp hv2
                          obtain ⟨hv2b, hvVc⟩ := Finset.mem_inter.mp hv2a
                          obtain ⟨hvMr, hvS2⟩ := Finset.mem_inter.mp hv2b
                          obtain ⟨hvM, hd8⟩ := Finset.mem_filter.mp hvMr
                          rw [hS2_eq, if_pos (by omega)] at hvS2; obtain ⟨_, _, hr3⟩ := Finset.mem_filter.mp hvS2
                          have hst := hremAvail_step v; rw [if_pos hvVc] at hst
                          exact Finset.mem_filter.mpr ⟨hvM, (hM_stay_iff v hvM).mpr ⟨hd8, hvnM⟩, by omega⟩
                      · intro hv
                        obtain ⟨hvM, hd8', hr2'⟩ := Finset.mem_filter.mp hv
                        obtain ⟨hd8, hvnM⟩ := (hM_stay_iff v hvM).mp hd8'
                        have hst := hremAvail_step v
                        by_cases hvVc : v ∈ Vc
                        · rw [if_pos hvVc] at hst
                          exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hvM, hd8⟩, by rw [hS2_eq, if_pos (by omega)]; exact Finset.mem_filter.mpr ⟨hvM, hd8, by omega⟩⟩, hvVc⟩, hvnM⟩)
                        · rw [if_neg hvVc] at hst
                          exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨by rw [hS1_eq]; exact Finset.mem_filter.mpr ⟨hvM, hd8, by omega⟩, hvVc⟩)
                  have hS2lo'_eq : S2lo' = (if c + 1 < 4 then (Mset L).filter fun v => 8 ≤ degR L N' v ∧ remAvail (c + 1) v = 3 else ∅) := by
                    dsimp only [S2lo']
                    by_cases hc4 : c ≥ 4
                    · rw [if_pos hc4, if_neg (by omega)]
                    · rw [if_neg hc4, if_pos hnt]
                      by_cases hc2 : c ≤ 2
                      · rw [if_pos hc2, if_pos (by omega)]; ext v
                        constructor
                        · intro hv
                          rcases Finset.mem_union.mp hv with hv1 | hv2
                          · obtain ⟨hvS2, hvnotVc⟩ := Finset.mem_sdiff.mp hv1
                            rw [hS2_eq, if_pos (by omega)] at hvS2; obtain ⟨hvM, hd8, hr3⟩ := Finset.mem_filter.mp hvS2
                            have hvnM : v ∉ mVerts M := fun hm => hvnotVc (mVerts_subset hM hm)
                            have hst := hremAvail_step v; rw [if_neg hvnotVc] at hst
                            exact Finset.mem_filter.mpr ⟨hvM, (hM_stay_iff v hvM).mpr ⟨hd8, hvnM⟩, by omega⟩
                          · obtain ⟨hv2a, hvnM⟩ := Finset.mem_sdiff.mp hv2
                            obtain ⟨hv2b, hvVc⟩ := Finset.mem_inter.mp hv2a
                            obtain ⟨hvMr, hnotU⟩ := Finset.mem_sdiff.mp hv2b
                            obtain ⟨hvM, hd8⟩ := Finset.mem_filter.mp hvMr
                            have hr_ge1 := hrem_ge1 v hvM hd8
                            have hr_le4 := hrem_le4 v hvM
                            have hne1 : remAvail c v ≠ 1 := fun h => hnotU (Finset.mem_union_left _ (Finset.mem_union_left _ (by rw [hClo_eq]; exact Finset.mem_filter.mpr ⟨hvM, hd8, h⟩)))
                            have hne2 : remAvail c v ≠ 2 := fun h => hnotU (Finset.mem_union_left _ (Finset.mem_union_right _ (by rw [hS1_eq]; exact Finset.mem_filter.mpr ⟨hvM, hd8, h⟩)))
                            have hne3 : remAvail c v ≠ 3 := fun h => hnotU (Finset.mem_union_right _ (by rw [hS2_eq, if_pos (by omega)]; exact Finset.mem_filter.mpr ⟨hvM, hd8, h⟩))
                            have hst := hremAvail_step v; rw [if_pos hvVc] at hst
                            exact Finset.mem_filter.mpr ⟨hvM, (hM_stay_iff v hvM).mpr ⟨hd8, hvnM⟩, by omega⟩
                        · intro hv
                          obtain ⟨hvM, hd8', hr3'⟩ := Finset.mem_filter.mp hv
                          obtain ⟨hd8, hvnM⟩ := (hM_stay_iff v hvM).mp hd8'
                          have hst := hremAvail_step v
                          by_cases hvVc : v ∈ Vc
                          · rw [if_pos hvVc] at hst
                            refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hvM, hd8⟩, fun hU => ?_⟩, hvVc⟩, hvnM⟩)
                            simp only [Finset.mem_union] at hU
                            rcases hU with (h1 | h2) | h3
                            · rw [hClo_eq] at h1; have := (Finset.mem_filter.mp h1).2.2; omega
                            · rw [hS1_eq] at h2; have := (Finset.mem_filter.mp h2).2.2; omega
                            · rw [hS2_eq, if_pos (by omega)] at h3; have := (Finset.mem_filter.mp h3).2.2; omega
                          · rw [if_neg hvVc] at hst
                            exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨by rw [hS2_eq, if_pos (by omega)]; exact Finset.mem_filter.mpr ⟨hvM, hd8, by omega⟩, hvVc⟩)
                      · rw [if_neg hc2, if_neg (by omega), Finset.union_empty]
                        -- Here c = 3, so c + 1 = 4, and every v ∈ S2lo has remAvail 3 v = 3 ⇒ v ∉ supp 3 ⇒ v ∈ Vc!
                        refine Finset.eq_empty_of_forall_notMem fun v hv => ?_
                        obtain ⟨hvS2, hvnotVc⟩ := Finset.mem_sdiff.mp hv
                        rw [hS2_eq, if_pos (by omega)] at hvS2; have hr3 := (Finset.mem_filter.mp hvS2).2.2
                        have hle2 : remAvail (c + 1) v ≤ 2 := by
                          have hsub : Finset.univ.filter (fun j : Fin 6 => c + 1 ≤ j.1 ∧ v ∉ supp L c3 (ord j)) ⊆
                              ({⟨4, by omega⟩, ⟨5, by omega⟩} : Finset (Fin 6)) := fun j hj => by
                            have := (Finset.mem_filter.mp hj).2.1; have := j.2
                            simp only [Finset.mem_insert, Finset.mem_singleton]
                            by_cases h4 : j.1 = 4; left; exact Fin.ext h4; right; exact Fin.ext (by dsimp; omega)
                          exact (Finset.card_le_card hsub).trans Finset.card_le_two
                        have hst := hremAvail_step v; rw [if_neg hvnotVc] at hst; omega
                  have hrem_ge1' : ∀ v ∈ Mset L, 8 ≤ degR L N' v → 1 ≤ remAvail (c + 1) v := fun v hvM hd8' => by
                    obtain ⟨hd8, hvnM⟩ := (hM_stay_iff v hvM).mp hd8'
                    have hr1 := hrem_ge1 v hvM hd8
                    have hst := hremAvail_step v
                    by_cases hvVc : v ∈ Vc
                    · rw [if_pos hvVc] at hst
                      by_contra hlt
                      have hr1_eq : remAvail c v = 1 := by omega
                      have hvClo : v ∈ Clo := by rw [hClo_eq]; exact Finset.mem_filter.mpr ⟨hvM, hd8, hr1_eq⟩
                      exact hvnM (hP0_matched (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hvM, hd8⟩, hvClo⟩, hvVc⟩))))
                    · rw [if_neg hvVc] at hst; omega
                  exact ⟨hsum_le', hClo'_eq, hS1lo'_eq, hS2lo'_eq, hrem_ge1'⟩
                -- Verify exact V10 tracking: `vm2.length = h`, `∃ vOf'`, `missBefore ≤ 2`, `|miss=2| ≤ 1`!
                have hinc_len : ∀ l idxs, (incVm l idxs).length = l.length := fun l idxs => by simp [incVm]
                have hinc_getD : ∀ l idxs i, i < l.length → (incVm l idxs).getD i 0 = l.getD i 0 + (if idxs.elem i then 1 else 0) := fun l idxs i hi => by
                  simp [incVm, List.getD_eq_getElem?_getD, hi]
                have hvm1_len : vm1.length = h := (hinc_len vm _).trans hvm_len
                have hvm12_len : vm12.length = h := (hinc_len vm1 _).trans hvm1_len
                obtain ⟨hvm2_len', σ, hσ_val, hσ_blk⟩ := canonVm_block_perm vs 0 vm12 hvm12_len
                have hvm2_len : vm2.length = h := hvm2_len'.trans hvm12_len
                have hvm12_spec : ∀ i : Fin h,
                    ((c + 1 ≤ 4 ∨ (c + 1 = 5 ∧ (blkFin i).1 ≠ 5)) → vm12.getD i.1 0 = missBefore N' (c + 1) (vOf i).1) ∧
                    ((vm12.getD i.1 0 = 0 ∧ missBefore N' (c + 1) (vOf i).1 ≤ 1) ∨ vm12.getD i.1 0 = missBefore N' (c + 1) (vOf i).1) := fun i => by
                  have h1 : vm12.getD i.1 0 = vm.getD i.1 0 + (if (m1.map Prod.fst).elem i.1 then 1 else 0) + (if (m2.map Prod.fst).elem i.1 then 1 else 0) := by
                    dsimp only [vm12, vm1]; rw [hinc_getD _ _ i.1 (hvm1_len.symm ▸ i.2), hinc_getD _ _ i.1 (hvm_len.symm ▸ i.2)]
                  have hst := hmiss_step (vOf i).1
                  have hm1_iff : (m1.map Prod.fst).elem i.1 = true ↔ (vOf i).1 ∈ unm1v := by
                    rw [show (m1.map Prod.fst).elem i.1 = true ↔ i.1 ∈ m1.map Prod.fst by simp, List.mem_map]
                    constructor
                    · rintro ⟨p, hp, hpi⟩
                      obtain ⟨hi, hvm, _⟩ := hm1_ok p hp
                      have hpeq : (⟨p.1, hi⟩ : Fin h) = i := Fin.ext hpi
                      rw [← hpeq]; exact Finset.mem_sdiff.mpr ⟨(hmem_s1 _).mpr ⟨p, List.mem_of_mem_filter hp, hi, rfl⟩, (Finset.mem_sdiff.mp hvm).2⟩
                    · intro hu1
                      obtain ⟨p, hp, hi, hveq⟩ := (hmem_s1 _).mp (Finset.mem_sdiff.mp hu1).1
                      have hpi : p.1 = i.1 := congrArg Fin.val (vOf.injective (Subtype.ext hveq))
                      exact ⟨p, List.mem_filter.mpr ⟨hp, by rw [dif_pos hi]; simp [hveq, (Finset.mem_sdiff.mp hu1).2]⟩, hpi⟩
                  have hm2_iff : (m2.map Prod.fst).elem i.1 = true ↔ (vOf i).1 ∈ unm2v := by
                    rw [show (m2.map Prod.fst).elem i.1 = true ↔ i.1 ∈ m2.map Prod.fst by simp, List.mem_map]
                    constructor
                    · rintro ⟨p, hp, hpi⟩
                      obtain ⟨hi, hvm, _⟩ := hm2_ok p hp
                      have hc4 : c ≤ 4 := by by_contra hgt; have := List.mem_of_mem_filter hp; dsimp only [s2Use] at this; rw [if_neg hgt] at this; cases this
                      have hpeq : (⟨p.1, hi⟩ : Fin h) = i := Fin.ext hpi
                      rw [← hpeq]; refine Finset.mem_sdiff.mpr ⟨?_, (Finset.mem_sdiff.mp hvm).2⟩
                      dsimp only [s2UseS]; rw [if_pos hc4]; exact (hmem_s2 _).mpr ⟨p, by have := List.mem_of_mem_filter hp; dsimp only [s2Use] at this; rwa [if_pos hc4] at this, hi, rfl⟩
                    · intro hu2
                      have h2s := (Finset.mem_sdiff.mp hu2).1; dsimp only [s2UseS] at h2s
                      by_cases hc4 : c ≤ 4
                      · rw [if_pos hc4] at h2s
                        obtain ⟨p, hp, hi, hveq⟩ := (hmem_s2 _).mp h2s
                        have hpi : p.1 = i.1 := congrArg Fin.val (vOf.injective (Subtype.ext hveq))
                        exact ⟨p, List.mem_filter.mpr ⟨by dsimp only [s2Use]; rwa [if_pos hc4], by rw [dif_pos hi]; simp [hveq, (Finset.mem_sdiff.mp hu2).2]⟩, hpi⟩
                      · rw [if_neg hc4] at h2s; exact (Finset.notMem_empty _ h2s).elim
                  by_cases hbi_c : (blkFin i).1 = c
                  · have hnotVc : (vOf i).1 ∉ Vc := fun h => (Finset.mem_sdiff.mp h).2 (by have : blkFin i = cF := Fin.ext hbi_c; rw [← this]; exact hvOf_blk i)
                    have hnotm : (vOf i).1 ∉ Vc \ mVerts M := fun h => hnotVc (Finset.mem_sdiff.mp h).1
                    have hnot1 : (m1.map Prod.fst).elem i.1 = false := by
                      cases he : (m1.map Prod.fst).elem i.1; rfl
                      exact (hnotVc (hs1V10_sub_Vc (Finset.mem_sdiff.mp (hm1_iff.mp he)).1)).elim
                    have hnot2 : (m2.map Prod.fst).elem i.1 = false := by
                      cases he : (m2.map Prod.fst).elem i.1; rfl
                      have h2s := (Finset.mem_sdiff.mp (hm2_iff.mp he)).1
                      dsimp only [s2UseS] at h2s; split_ifs at h2s; exact (hnotVc (hs2V10_sub_Vc h2s)).elim; exact (Finset.notMem_empty _ h2s).elim
                    rw [hnot1, hnot2] at h1; rw [if_neg hnotm] at hst
                    simp only [Bool.false_eq_true, ite_false, add_zero] at h1
                    exact ⟨fun hcond => by have hpre := (hvOf_m i).1 (Or.inl (by omega)); omega,
                      by rcases (hvOf_m i).2 with ⟨h0, hle⟩ | heq <;> omega⟩
                  · have hvm_eq := (hvOf_m i).1 (by by_cases h5 : c = 5; right; exact ⟨h5, by omega⟩; left; omega)
                    have hvVc : (vOf i).1 ∈ Vc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hs =>
                      hbi_c (congrArg Fin.val ((hV10_uniq _ (vOf i).2).unique (hvOf_blk i) hs))⟩
                    by_cases hvM : (vOf i).1 ∈ mVerts M
                    · have hnotm : (vOf i).1 ∉ Vc \ mVerts M := fun h => (Finset.mem_sdiff.mp h).2 hvM
                      have hnot1 : (m1.map Prod.fst).elem i.1 = false := by cases he : (m1.map Prod.fst).elem i.1; rfl; exact ((Finset.mem_sdiff.mp (hm1_iff.mp he)).2 hvM).elim
                      have hnot2 : (m2.map Prod.fst).elem i.1 = false := by cases he : (m2.map Prod.fst).elem i.1; rfl; exact ((Finset.mem_sdiff.mp (hm2_iff.mp he)).2 hvM).elim
                      rw [hnot1, hnot2] at h1; rw [if_neg hnotm] at hst; simp only [Bool.false_eq_true, ite_false, add_zero] at h1
                      exact ⟨fun _ => by omega, Or.inr (by omega)⟩
                    · have hvm' : (vOf i).1 ∈ Vc \ mVerts M := Finset.mem_sdiff.mpr ⟨hvVc, hvM⟩
                      rw [if_pos hvm'] at hst
                      have hle2 := hV10_le2 (vOf i).1 (vOf i).2
                      have hav_eq := havail_V10_eq c (by omega) (blkFin i) (vOf i).1 (vOf i).2 (hvOf_blk i)
                      have hav_le4 : availBefore c (vOf i).1 ≤ 4 := by
                        have hsub : Finset.univ.filter (fun j : Fin 6 => j.1 < c ∧ (vOf i).1 ∉ supp L c3 (ord j)) ⊆
                            (Finset.univ.erase cF).erase (blkFin i) := fun j hj =>
                          Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp hj).2.2 (h ▸ hvOf_blk i),
                            Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [cF] at this; have := (Finset.mem_filter.mp hj).2.1; omega, Finset.mem_univ _⟩⟩
                        exact (Finset.card_le_card hsub).trans (by
                          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨fun h => hbi_c (congrArg Fin.val h), Finset.mem_univ _⟩),
                            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin])
                      by_cases hm2_eq : missBefore N c (vOf i).1 = 2
                      · exfalso
                        have hact_i : activeCond i.1 = true := by
                          dsimp only [activeCond]; rw [dif_pos i.2, show (⟨i.1, i.2⟩ : Fin h) = i from rfl, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
                          exact ⟨hbi_c, by omega⟩
                        have hp := (hbuck_spec.2.2.2.1 i hact_i).1 (by omega)
                        exact hvM (hP0_matched (Finset.mem_insert_of_mem (Finset.mem_union_right _
                          ((hmem_c _).mpr ⟨(i.1, degOfIdx i.1), hp, i.2, rfl⟩))))
                      · by_cases hm1_eq : missBefore N c (vOf i).1 = 1
                        · have hact_i : activeCond i.1 = true := by
                            dsimp only [activeCond]; rw [dif_pos i.2, show (⟨i.1, i.2⟩ : Fin h) = i from rfl, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
                            exact ⟨hbi_c, by omega⟩
                          have hp := (hbuck_spec.2.2.2.1 i hact_i).2.1 (by omega)
                          have hu1 : (vOf i).1 ∈ unm1v := Finset.mem_sdiff.mpr ⟨(hmem_s1 _).mpr ⟨(i.1, degOfIdx i.1), hp, i.2, rfl⟩, hvM⟩
                          have he1 : (m1.map Prod.fst).elem i.1 = true := hm1_iff.mpr hu1
                          have he2 : (m2.map Prod.fst).elem i.1 = false := by cases he : (m2.map Prod.fst).elem i.1; rfl; exact (Finset.disjoint_left.mp hdj_unm.1 hu1 (hm2_iff.mp he)).elim
                          rw [he1, he2] at h1; simp only [ite_true, Bool.false_eq_true, ite_false, add_zero] at h1
                          exact ⟨fun _ => by omega, Or.inr (by omega)⟩
                        · have hm0_eq : missBefore N c (vOf i).1 = 0 := by omega
                          have he1 : (m1.map Prod.fst).elem i.1 = false := by
                            cases he : (m1.map Prod.fst).elem i.1; rfl
                            have hu1 := hm1_iff.mp he
                            obtain ⟨p, hp, hi, hveq⟩ := (hmem_s1 _).mp (Finset.mem_sdiff.mp hu1).1
                            have hpi : (⟨p.1, hi⟩ : Fin h) = i := vOf.injective (Subtype.ext hveq)
                            have := (hbuck_spec.2.1 p hp).2.2.1; rw [show p.1 = i.1 from congrArg Fin.val hpi] at this; omega
                          by_cases hact2 : activeCond i.1 = true ∧ c ≤ 4
                          · have hp := (hbuck_spec.2.2.2.1 i hact2.1).2.2 (by omega)
                            have hu2 : (vOf i).1 ∈ unm2v := Finset.mem_sdiff.mpr ⟨by dsimp only [s2UseS]; rw [if_pos hact2.2]; exact (hmem_s2 _).mpr ⟨(i.1, degOfIdx i.1), hp, i.2, rfl⟩, hvM⟩
                            have he2 : (m2.map Prod.fst).elem i.1 = true := hm2_iff.mpr hu2
                            rw [he1, he2] at h1; simp only [Bool.false_eq_true, ite_false, ite_true, add_zero] at h1
                            exact ⟨fun _ => by omega, Or.inr (by omega)⟩
                          · have he2 : (m2.map Prod.fst).elem i.1 = false := by
                              cases he : (m2.map Prod.fst).elem i.1; rfl
                              have hu2 := hm2_iff.mp he
                              have h2s := (Finset.mem_sdiff.mp hu2).1; dsimp only [s2UseS] at h2s
                              by_cases hc4 : c ≤ 4
                              · rw [if_pos hc4] at h2s
                                obtain ⟨p, hp, hi, hveq⟩ := (hmem_s2 _).mp h2s
                                have hpi : (⟨p.1, hi⟩ : Fin h) = i := vOf.injective (Subtype.ext hveq)
                                exact (hact2 ⟨(show p.1 = i.1 from congrArg Fin.val hpi) ▸ (hbuck_spec.2.2.1 p hp).2.1, hc4⟩).elim
                              · rw [if_neg hc4] at h2s; exact (Finset.notMem_empty _ h2s).elim
                            rw [he1, he2] at h1; simp only [Bool.false_eq_true, ite_false, add_zero] at h1
                            refine ⟨fun hcond => ?_, Or.inl ⟨by omega, by omega⟩⟩
                            exfalso
                            have hc4 : c ≤ 4 := by omega
                            have hact_f : activeCond i.1 = false := by cases ha : activeCond i.1; rfl; exact (hact2 ⟨ha, hc4⟩).elim
                            dsimp only [activeCond] at hact_f; rw [dif_pos i.2, show (⟨i.1, i.2⟩ : Fin h) = i from rfl] at hact_f
                            rw [Bool.and_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, not_lt] at hact_f
                            rcases hact_f with h | h
                            · exact hbi_c h
                            · have hav4 : availBefore c (vOf i).1 = 4 := by omega
                              have hc_ge4 : c = 4 := by
                                have hle_c : availBefore c (vOf i).1 ≤ c := by
                                  have hsub : Finset.univ.filter (fun j : Fin 6 => j.1 < c ∧ (vOf i).1 ∉ supp L c3 (ord j)) ⊆
                                      Finset.univ.filter fun j : Fin 6 => j.1 < c := fun j hj =>
                                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩
                                  have hbij : (Finset.univ.filter fun j : Fin 6 => j.1 < c).card = c :=
                                    (Finset.card_bij (fun j _ => j.1) (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
                                      (fun _ _ _ _ h => Fin.ext h) (fun a ha => ⟨⟨a, by have := Finset.mem_range.mp ha; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)).trans (Finset.card_range c)
                                  exact (Finset.card_le_card hsub).trans (le_of_eq hbij)
                                omega
                              have hbi5 : (blkFin i).1 = 5 := by
                                by_contra hne5
                                have hbi_lt4 : (blkFin i).1 < 4 := by have := (blkFin i).2; omega
                                have hsub : Finset.univ.filter (fun j : Fin 6 => j.1 < c ∧ (vOf i).1 ∉ supp L c3 (ord j)) ⊆
                                    (Finset.univ.filter fun j : Fin 6 => j.1 < c).erase (blkFin i) := fun j hj =>
                                  Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp hj).2.2 (h ▸ hvOf_blk i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩⟩
                                have hbij : (Finset.univ.filter fun j : Fin 6 => j.1 < c).card = c :=
                                  (Finset.card_bij (fun j _ => j.1) (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
                                    (fun _ _ _ _ h => Fin.ext h) (fun a ha => ⟨⟨a, by have := Finset.mem_range.mp ha; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)).trans (Finset.card_range c)
                                have hle3 := Finset.card_le_card hsub
                                rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩), hbij] at hle3
                                dsimp only [availBefore] at hav4; omega
                              rcases hcond with hle4 | ⟨_, hne5⟩ <;> omega
                let σ' : Fin h ≃ Fin h := (finCongr hvm2_len.symm).trans (σ.trans (finCongr hvm12_len))
                let vOf' : Fin h ≃ V10 L := σ'.trans vOf
                have hσ'_blk : ∀ i : Fin h, blkFin (σ' i) = blkFin i := fun i => Fin.ext (by
                  have h1 := hσ_blk ⟨i.1, hvm2_len.symm ▸ i.2⟩
                  have hval : (σ' i).1 = (σ ⟨i.1, hvm2_len.symm ▸ i.2⟩).1 := rfl
                  dsimp only [blkFin]
                  rw [hval, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem (by have := (σ ⟨i.1, hvm2_len.symm ▸ i.2⟩).2; omega),
                    List.getElem?_eq_getElem (hblk_len.symm ▸ i.2), Option.getD_some, Option.getD_some]
                  exact h1.symm)
                have hσ'_val : ∀ i : Fin h, vm2.getD i.1 0 = vm12.getD (σ' i).1 0 := fun i => by
                  have h1 := hσ_val ⟨i.1, hvm2_len.symm ▸ i.2⟩
                  have hval : (σ' i).1 = (σ ⟨i.1, hvm2_len.symm ▸ i.2⟩).1 := rfl
                  rw [hval, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem (hvm2_len.symm ▸ i.2),
                    List.getElem?_eq_getElem (σ ⟨i.1, hvm2_len.symm ▸ i.2⟩).2, Option.getD_some, Option.getD_some]
                  exact h1
                have hvOf'_spec : (∀ i : Fin h, (vOf' i).1 ∈ supp L c3 (ord (blkFin i))) ∧
                    (∀ i : Fin h,
                      ((c + 1 ≤ 4 ∨ (c + 1 = 5 ∧ (blkFin i).1 ≠ 5)) → vm2.getD i.1 0 = missBefore N' (c + 1) (vOf' i).1) ∧
                      ((vm2.getD i.1 0 = 0 ∧ missBefore N' (c + 1) (vOf' i).1 ≤ 1) ∨ vm2.getD i.1 0 = missBefore N' (c + 1) (vOf' i).1)) := by
                  refine ⟨fun i => hσ'_blk i ▸ hvOf_blk (σ' i), fun i => ?_⟩
                  rw [hσ'_val i, ← hσ'_blk i]; exact hvm12_spec (σ' i)
                have hV10_le2' : ∀ v ∈ V10 L, missBefore N' (c + 1) v ≤ 2 := fun v hv10 => by
                  have hst := hmiss_step v; have hle2 := hV10_le2 v hv10
                  by_cases hvm' : v ∈ Vc \ mVerts M
                  · rw [if_pos hvm'] at hst
                    by_contra hgt
                    have hm2_eq : missBefore N c v = 2 := by omega
                    set i := vOf.symm ⟨v, hv10⟩
                    have hvi : (vOf i).1 = v := congrArg Subtype.val (Equiv.apply_symm_apply vOf ⟨v, hv10⟩)
                    have hbi_ne : (blkFin i).1 ≠ c := fun h =>
                      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvm').1).2 (by have : blkFin i = cF := Fin.ext h; rw [← this, ← hvi]; exact hvOf_blk i)
                    have hvm_eq := (hvOf_m i).1 (by by_cases h5 : c = 5; right; exact ⟨h5, by omega⟩; left; omega); rw [hvi] at hvm_eq
                    have hav_eq := havail_V10_eq c (by omega) (blkFin i) (vOf i).1 (vOf i).2 (hvOf_blk i)
                    have hav_le4 : availBefore c (vOf i).1 ≤ 4 := by
                      have hsub : Finset.univ.filter (fun j : Fin 6 => j.1 < c ∧ (vOf i).1 ∉ supp L c3 (ord j)) ⊆
                          (Finset.univ.erase cF).erase (blkFin i) := fun j hj =>
                        Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp hj).2.2 (h ▸ hvOf_blk i),
                          Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [cF] at this; have := (Finset.mem_filter.mp hj).2.1; omega, Finset.mem_univ _⟩⟩
                      exact (Finset.card_le_card hsub).trans (by
                        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨fun h => hbi_ne (congrArg Fin.val h), Finset.mem_univ _⟩),
                          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin])
                    have hact_i : activeCond i.1 = true := by
                      dsimp only [activeCond]; rw [dif_pos i.2, show (⟨i.1, i.2⟩ : Fin h) = i from rfl, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
                      exact ⟨hbi_ne, by omega⟩
                    have hp := (hbuck_spec.2.2.2.1 i hact_i).1 (by omega)
                    exact (Finset.mem_sdiff.mp hvm').2 (hP0_matched (Finset.mem_insert_of_mem (Finset.mem_union_right _
                      ((hmem_c _).mpr ⟨(i.1, degOfIdx i.1), hp, i.2, hvi⟩))))
                  · rw [if_neg hvm'] at hst; omega
                have hHv_le1' : ((V10 L).filter fun v => missBefore N' (c + 1) v = 2).card ≤ 1 := by
                  have hvCnt_eq : hvCnt = ((V10 L).filter fun v => missBefore N c v = 2).card := by
                    have hlist_f : ∀ (l : List ℕ), (l.filter fun m => m == 2).length = (Finset.univ.filter fun i : Fin l.length => l[i] = 2).card := fun l => by
                      induction l with
                      | nil => simp
                      | cons x xs ih =>
                          rw [List.filter_cons, Finset.card_filter]
                          change _ = ∑ i : Fin (xs.length + 1), if (x :: xs)[i] = 2 then 1 else 0
                          rw [Fin.sum_univ_succ]
                          have htail : (∑ i : Fin xs.length, if (x :: xs)[i.succ] = 2 then 1 else 0) = (xs.filter fun m => m == 2).length := by
                            rw [ih, Finset.card_filter]; rfl
                          rw [htail]; by_cases hx : x = 2
                          · subst hx; simp [Nat.add_comm]
                          · simp [beq_false_of_ne hx, hx]
                    dsimp only [hvCnt]; rw [hlist_f vm]
                    refine Finset.card_bij (fun i _ => (vOf ⟨i.1, hvm_len ▸ i.2⟩).1) (fun i hi => ?_)
                      (fun _ _ _ _ heq => Fin.ext (congrArg (Fin.val (n := h)) (vOf.injective (Subtype.ext heq)))) (fun v hv => ?_)
                    · have hget : vm.getD i.1 0 = 2 := by
                        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2] using (Finset.mem_filter.mp hi).2
                      have hm2 : missBefore N c (vOf ⟨i.1, hvm_len ▸ i.2⟩).1 = 2 := by
                        rcases (hvOf_m ⟨i.1, hvm_len ▸ i.2⟩).2 with ⟨h0, _⟩ | heq <;> (dsimp only at *; omega)
                      exact Finset.mem_filter.mpr ⟨(vOf ⟨i.1, hvm_len ▸ i.2⟩).2, hm2⟩
                    · obtain ⟨hv10, hm2⟩ := Finset.mem_filter.mp hv
                      set idx := vOf.symm ⟨v, hv10⟩
                      have hvi : (vOf idx).1 = v := congrArg Subtype.val (Equiv.apply_symm_apply vOf ⟨v, hv10⟩)
                      have hget : vm.getD idx.1 0 = 2 := by rcases (hvOf_m idx).2 with ⟨_, hle⟩ | heq <;> (rw [hvi] at *; omega)
                      have hidx_lt : idx.1 < vm.length := hvm_len.symm ▸ idx.2
                      refine ⟨⟨idx.1, hidx_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some] at hget
                        exact hget⟩, hvi⟩
                  have hsub : ((V10 L).filter fun v => missBefore N' (c + 1) v = 2) ⊆
                      ((V10 L).filter fun v => missBefore N c v = 2) ∪ unm1v := fun v hv => by
                    obtain ⟨hv10, hm2'⟩ := Finset.mem_filter.mp hv
                    have hst := hmiss_step v
                    by_cases hvm' : v ∈ Vc \ mVerts M
                    · rw [if_pos hvm'] at hst
                      have hm1 : missBefore N c v = 1 := by omega
                      set i := vOf.symm ⟨v, hv10⟩
                      have hvi : (vOf i).1 = v := congrArg Subtype.val (Equiv.apply_symm_apply vOf ⟨v, hv10⟩)
                      have hbi_ne : (blkFin i).1 ≠ c := fun h =>
                        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvm').1).2 (by have : blkFin i = cF := Fin.ext h; rw [← this, ← hvi]; exact hvOf_blk i)
                      have hvm_eq := (hvOf_m i).1 (by by_cases h5 : c = 5; right; exact ⟨h5, by omega⟩; left; omega); rw [hvi] at hvm_eq
                      have hav_eq := havail_V10_eq c (by omega) (blkFin i) (vOf i).1 (vOf i).2 (hvOf_blk i)
                      have hav_le4 : availBefore c (vOf i).1 ≤ 4 := by
                        have hsub' : Finset.univ.filter (fun j : Fin 6 => j.1 < c ∧ (vOf i).1 ∉ supp L c3 (ord j)) ⊆
                            (Finset.univ.erase cF).erase (blkFin i) := fun j hj =>
                          Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp hj).2.2 (h ▸ hvOf_blk i),
                            Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [cF] at this; have := (Finset.mem_filter.mp hj).2.1; omega, Finset.mem_univ _⟩⟩
                        exact (Finset.card_le_card hsub').trans (by
                          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨fun h => hbi_ne (congrArg Fin.val h), Finset.mem_univ _⟩),
                            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin])
                      have hact_i : activeCond i.1 = true := by
                        dsimp only [activeCond]; rw [dif_pos i.2, show (⟨i.1, i.2⟩ : Fin h) = i from rfl, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
                        exact ⟨hbi_ne, by omega⟩
                      have hp := (hbuck_spec.2.2.2.1 i hact_i).2.1 (by omega)
                      exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨(hmem_s1 _).mpr ⟨(i.1, degOfIdx i.1), hp, i.2, hvi⟩, (Finset.mem_sdiff.mp hvm').2⟩)
                    · rw [if_neg hvm'] at hst
                      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv10, by omega⟩)
                  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
                  have h2 := hstep_res.1; omega
                -- Assemble OneInv (c + 1) N' Clo' S1lo' S2lo' ns!
                dsimp only [OneInv, ns]
                by_cases hc4 : c ≥ 4
                · rw [if_pos hc4]
                  refine ⟨hC', hzero', hu_hit', hClo'_M, hS1lo'_M, hS2lo'_M, hdj'_C1, hdj'_C2, hdj'_12,
                    hClo'_c, by rw [hS1lo'_c, if_pos hc4], fun h => by omega, hnoV9_F',
                    fun hnt => by have := hnoV9_T' hnt; rw [if_pos hc4] at this; dsimp only; rw [if_pos hnt]; exact this,
                    hvm2_len, ⟨vOf', hvOf'_spec.1, hvOf'_spec.2⟩, hV10_le2', hHv_le1'⟩
                · rw [if_neg hc4]
                  refine ⟨hC', hzero', hu_hit', hClo'_M, hS1lo'_M, hS2lo'_M, hdj'_C1, hdj'_C2, hdj'_12,
                    hClo'_c, by rw [hS1lo'_c, if_neg hc4], hS2lo'_c, hnoV9_F',
                    fun hnt => by have := hnoV9_T' hnt; rw [if_neg hc4] at this; dsimp only; rw [if_pos hnt, if_pos hnt]; exact this,
                    hvm2_len, ⟨vOf', hvOf'_spec.1, hvOf'_spec.2⟩, hV10_le2', hHv_le1'⟩
  -- Initial state at c = 0 & final extraction at c = 6!
  obtain ⟨vOf0, hvOf0_blk⟩ := hex_vOf0
  have hinit : OneInv L u c3 ord mMax noV9 h blkFin missBefore remAvail 0 (fun _ => ∅) ∅ ∅ ∅ (0, 0, 0, repNat 0 h) := by
    dsimp only [OneInv]
    refine ⟨⟨fun _ => Finset.empty_subset _, fun _ _ h => (Finset.notMem_empty _ h).elim,
      fun _ _ h => (Finset.notMem_empty _ h).elim, fun _ _ _ => Finset.disjoint_empty_left _⟩,
      fun _ _ => rfl, fun _ hj => by omega,
      Finset.empty_subset _, Finset.empty_subset _, Finset.empty_subset _,
      Finset.disjoint_empty_left _, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _,
      rfl, rfl, fun _ => Nat.zero_le _,
      fun _ _ _ _ => ⟨by simp [missBefore], fun h => (Finset.notMem_empty _ h).elim, fun h => (Finset.notMem_empty _ h).elim,
        fun h => (Finset.notMem_empty _ h).elim, fun _ _ => by simp [missBefore],
        fun _ _ _ => by simp [missBefore], fun _ _ _ _ => by simp [missBefore]⟩,
      fun hnt => ?_,
      length_repNat 0 h,
      ⟨vOf0, hvOf0_blk, fun i => by
        have hget : (repNat 0 h).getD i.1 0 = 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [length_repNat]; exact i.2), Option.getD_some]
          exact ((mem_repNat 0 h _).mp (List.getElem_mem _)).2
        rw [hget]; simp [missBefore]⟩,
      fun _ _ => by simp [missBefore], by simp [missBefore]⟩
    -- noV9 = true at c = 0: every v ∈ Mset L has remAvail 0 v = 4!
    have hrem0 : ∀ v ∈ Mset L, remAvail 0 v = 4 := fun v hv => by
      have ht2 := (hnoV9_spec hnt v hv).2
      have hsupp_card : (Finset.univ.filter fun j : Fin 6 => v ∈ supp L c3 (ord j)).card = 2 := by
        have hbij : (Finset.univ.filter fun j : Fin 6 => v ∈ supp L c3 (ord j)).card = ((L3 L).filter fun b => v ∈ b).card := by
          symm
          refine Finset.card_bij (fun b hb => ord.symm (c3 ⟨b, (Finset.mem_filter.mp hb).1⟩))
            (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [Equiv.apply_symm_apply]; exact (mem_supp_iff L c3 _ v).mpr ⟨⟨b, (Finset.mem_filter.mp hb).1⟩, (Finset.mem_filter.mp hb).2, rfl⟩⟩)
            (fun b₁ h1 b₂ h2 heq => by
              have hc_eq : c3 ⟨b₁, (Finset.mem_filter.mp h1).1⟩ = c3 ⟨b₂, (Finset.mem_filter.mp h2).1⟩ := ord.symm.injective heq
              by_contra hne
              exact hc3 ⟨b₁, (Finset.mem_filter.mp h1).1⟩ ⟨b₂, (Finset.mem_filter.mp h2).1⟩
                (fun h => hne (congrArg Subtype.val h)) ⟨v, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩⟩ hc_eq)
            (fun j hj => by
              obtain ⟨A, hvA, hAc⟩ := (mem_supp_iff L c3 (ord j) v).mp (Finset.mem_filter.mp hj).2
              exact ⟨A.1, Finset.mem_filter.mpr ⟨A.2, hvA⟩, by rw [hAc, Equiv.symm_apply_apply]⟩)
        rw [hbij]; exact ht2
      have hsp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 6))) (p := fun j => v ∈ supp L c3 (ord j))
      rw [Finset.card_univ, Fintype.card_fin, hsupp_card] at hsp
      have heq : (Finset.univ.filter fun j : Fin 6 => 0 ≤ j.1 ∧ v ∉ supp L c3 (ord j)) =
          Finset.univ.filter fun j : Fin 6 => v ∉ supp L c3 (ord j) := by ext j; simp
      dsimp only [remAvail]; rw [heq]; omega
    refine ⟨Nat.zero_le _, ?_, ?_, ?_, fun v hv _ => by rw [hrem0 v hv]; omega⟩
    · exact (Finset.eq_empty_of_forall_notMem fun v hv => by have := hrem0 v (Finset.mem_filter.mp hv).1; have := (Finset.mem_filter.mp hv).2.2; omega).symm
    · exact (Finset.eq_empty_of_forall_notMem fun v hv => by have := hrem0 v (Finset.mem_filter.mp hv).1; have := (Finset.mem_filter.mp hv).2.2; omega).symm
    · rw [if_pos (by omega)]; exact (Finset.eq_empty_of_forall_notMem fun v hv => by have := hrem0 v (Finset.mem_filter.mp hv).1; have := (Finset.mem_filter.mp hv).2.2; omega).symm
  obtain ⟨N, Clo, S1lo, S2lo, st, hinv6⟩ :=
    hloop 6 0 rfl (BitTrie.ofList [(0, 0, 0, repNat 0 h)]) hok ⟨_, _, _, _, _, (BitTrie.ofList_spec _).2 _ (List.mem_cons_self ..), hinit⟩
  dsimp only [OneInv] at hinv6
  obtain ⟨hC, _, hu_hit6, _, _, _, _, _, _, _, _, _, hnoV9_F6, hnoV9_T6, _, _, hV10_le2, hHv_le1⟩ := hinv6
  -- Extract final (Compat, degR ≤ 7, |Hset| ≤ 1, hu_cond) from InvOne 6!
  have hfree_eq_missW : ∀ v ∈ Wset L, (freeCols L c3 N v).card = missBefore N 6 v := fun v hvW => by
    dsimp only [freeCols, usedCols, missBefore]
    refine Finset.card_bij (fun x _ => ord.symm x) (fun x hx => ?_) (fun _ _ _ _ h => ord.symm.injective h) (fun j hj => ?_)
    · obtain ⟨_, hnotU⟩ := Finset.mem_sdiff.mp hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnotU
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ord.symm x).2,
        by rw [Equiv.apply_symm_apply]; exact hnotU.1, by rw [Equiv.apply_symm_apply]; exact hnotU.2⟩
    · obtain ⟨_, _, hns, hne⟩ := Finset.mem_filter.mp hj
      exact ⟨ord j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or]; exact ⟨hns, hne⟩⟩, Equiv.symm_apply_apply ord j⟩
  have hdegR_u : degR L N u = 6 := by
    have h1 := degR_add_hits L c3 N hC u
    have h2 := deg2_not_mem_W L hsize hlin hcov hu_notW
    have h6 : hitsN N u = 6 := by
      have hbij : hitsN N u = (Finset.univ.filter fun j : Fin 6 => ∃ e ∈ N (ord j), u ∈ e).card :=
        Finset.card_bij (fun x _ => ord.symm x) (fun x hx => by
          obtain ⟨_, e, he, hue⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, by rwa [Equiv.apply_symm_apply], hue⟩)
          (fun _ _ _ _ h => ord.symm.injective h)
          (fun j hj => ⟨ord j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, Equiv.symm_apply_apply ord j⟩)
      rw [hbij, show (Finset.univ.filter fun j : Fin 6 => ∃ e ∈ N (ord j), u ∈ e) = Finset.univ by
        ext j; simp [hu_hit6 j j.2], Finset.card_univ, Fintype.card_fin]
    omega
  have hdegR_le7 : ∀ v : Fin 13, degR L N v ≤ 7 := fun v => by
    by_cases hvu : v = u
    · subst hvu; omega
    · have hvW : v ∈ Wset L := by
        obtain ⟨u', _, hu's⟩ := exists_unique_not_mem_W L hW12
        have hu'eq : u' = u := (Finset.mem_singleton.mp (hu's ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu_notW⟩)).symm
        by_contra hnotW
        exact hvu (Finset.mem_singleton.mp (hu'eq ▸ hu's ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotW⟩))
      have hid := degR_exact_identity L hsize hlin hcov c3 hc3 N hC v
      rw [hfree_eq_missW v hvW] at hid
      by_cases hv10 : v ∈ V10 L
      · have hw1 : 1 ≤ wVert L v := (tVert_pos_of_mem_W L hvW).trans (tVert_le_wVert L v)
        have hm2 := hV10_le2 v hv10; omega
      · by_cases hvM : v ∈ Mset L
        · by_contra hgt; push Not at hgt
          by_cases hnv : noV9 = true
          · have h1 := (hnoV9_T6 hnv).2.2.2.2 v hvM hgt
            have h0 : remAvail 6 v = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun j hj => by have := (Finset.mem_filter.mp hj).2.1; have := j.2; omega)
            omega
          · have hnf : noV9 = false := Bool.eq_false_iff.mpr hnv
            have hm3 := (hnoV9_F6 hnf v hvM hgt).1
            have hw2 : 2 ≤ wVert L v := by
              have hsum := deg2_add_sum_L3 L hsize hlin hcov v
              have hd9 : deg2 L v ≤ 9 := by rcases Finset.mem_union.mp hvM with h | h <;> have := (Finset.mem_filter.mp h).2 <;> omega
              have h1 : ∑ b ∈ (L3 L).filter (fun b => v ∈ b), (b.card - 1) = wVert L v + tVert L v := by
                dsimp only [wVert, tVert]
                rw [show ((L3 L).filter fun b => v ∈ b).card = ∑ _b ∈ (L3 L).filter (fun b => v ∈ b), 1 by simp, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun b hb => by have := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2; omega
              have htw := tVert_le_wVert L v; omega
            omega
        · have hd7 : deg2 L v ≤ 7 := by
            have hsum := deg2_add_sum_L3 L hsize hlin hcov v
            obtain ⟨b, hb⟩ := Finset.card_pos.mp (tVert_pos_of_mem_W L hvW)
            have hb3 : 3 ≤ b.card := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
            have hge2 : 2 ≤ ∑ x ∈ (L3 L).filter (fun x => v ∈ x), (x.card - 1) :=
              le_trans (by omega) (Finset.single_le_sum (f := fun x : Finset (Fin 13) => x.card - 1) (fun _ _ => Nat.zero_le _) hb)
            have hne10 : deg2 L v ≠ 10 := fun h => hv10 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have hne9 : deg2 L v ≠ 9 := fun h => hvM (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
            have hne8 : deg2 L v ≠ 8 := fun h => hvM (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
            omega
          have := degR_add_hits L c3 N hC v; omega
  have hH_le1 : (Hset L c3 N).card ≤ 1 := by
    have hsub : Hset L c3 N ⊆ (V10 L).filter fun v => missBefore N 6 v = 2 := fun v hv => by
      obtain ⟨hvT7, hfr2⟩ := Finset.mem_filter.mp hv
      have hd7 : degR L N v = 7 := (Finset.mem_filter.mp hvT7).2
      have hvu : v ≠ u := fun h => by subst h; omega
      have hvW : v ∈ Wset L := by
        obtain ⟨u', _, hu's⟩ := exists_unique_not_mem_W L hW12
        have hu'eq : u' = u := (Finset.mem_singleton.mp (hu's ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu_notW⟩)).symm
        by_contra hnotW
        exact hvu (Finset.mem_singleton.mp (hu'eq ▸ hu's ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotW⟩))
      have hid := degR_exact_identity L hsize hlin hcov c3 hc3 N hC v
      rw [hfree_eq_missW v hvW] at hid hfr2
      have hw1 : wVert L v = 1 := by have := tVert_pos_of_mem_W L hvW; have := tVert_le_wVert L v; omega
      have ht1 : tVert L v = 1 := by have := tVert_pos_of_mem_W L hvW; have := tVert_le_wVert L v; omega
      have hd10 : deg2 L v = 10 := by
        have hsum := deg2_add_sum_L3 L hsize hlin hcov v
        have h1 : ∑ b ∈ (L3 L).filter (fun b => v ∈ b), (b.card - 1) = wVert L v + tVert L v := by
          dsimp only [wVert, tVert]
          rw [show ((L3 L).filter fun b => v ∈ b).card = ∑ _b ∈ (L3 L).filter (fun b => v ∈ b), 1 by simp, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun b hb => by have := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2; omega
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd10⟩, by omega⟩
    exact (Finset.card_le_card hsub).trans hHv_le1
  have hu_cond : u ∈ T7 L N → (Finset.univ.filter fun c : Fin 6 => 4 ≤ (supp L c3 c).card).card ≤ 3 := fun huT7 => by
    have := (Finset.mem_filter.mp huT7).2; omega
  exact ⟨N, hC, hdegR_le7, hH_le1, hu_cond⟩

set_option maxHeartbeats 2000000 in
theorem solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R2_H1_R1.H2 := by
  intro L _L3 _L2 _W hsize hlin hcov h55 _ _ hle5 hW12 u hu_notW hno5 c3 _supp hc3 hmax hhard
  obtain ⟨ord0, hprof_hard⟩ := hhard
  set prof := List.ofFn fun i : Fin 6 => (supp L c3 (ord0 i)).card
  have hsort : prof.Pairwise (· ≥ ·) := by
    have h := List.mem_cons.mp hprof_hard
    rcases h with h | h; rw [h]; simp
    rcases List.mem_cons.mp h with h | h; rw [h]; simp
    rcases List.mem_cons.mp h with h | h; rw [h]; simp
    rcases List.mem_cons.mp h with h | h; rw [h]; simp
    rcases List.mem_cons.mp h with h | h; rw [h]; simp; cases h
  -- Every hard profile has s0 ≤ 9!
  have hs0_le9 : prof.headD 0 ≤ 9 := by
    have h := List.mem_cons.mp hprof_hard
    rcases h with h | h; rw [h]; simp
    rcases List.mem_cons.mp h with h | h; rw [h]; simp
    rcases List.mem_cons.mp h with h | h; rw [h]; simp
    rcases List.mem_cons.mp h with h | h; rw [h]; simp
    rcases List.mem_cons.mp h with h | h; rw [h]; simp; cases h
  have hs_le_s0 : ∀ c : Fin 6, (supp L c3 c).card ≤ prof.headD 0 := fun c => by
    have hmem : (supp L c3 c).card ∈ prof := List.mem_ofFn.mpr ⟨ord0.symm c, by rw [Equiv.apply_symm_apply]⟩
    cases hpe : prof with
    | nil => rw [hpe] at hmem; cases hmem
    | cons a as =>
        rw [hpe] at hmem hsort
        rcases List.mem_cons.mp hmem with rfl | h'
        · exact le_rfl
        · exact (List.pairwise_cons.mp hsort).1 _ h'
  -- Build pairs0 and prove sv := sortSvDesc pairs0 ∈ genSvRec prof (maxV10Both prof) []!
  set pairs0 : List (ℕ × ℕ) := List.ofFn fun i : Fin 6 => ((supp L c3 (ord0 i)).card, (V10 L ∩ supp L c3 (ord0 i)).card)
  set sv := sortSvDesc pairs0
  have hpairs0_fst : pairs0.map Prod.fst = prof := by simp [pairs0, prof]
  have hV10_uniq : ∀ v ∈ V10 L, ∃! c : Fin 6, v ∈ supp L c3 c := fun v hv => by
    have hd10 : deg2 L v = 10 := (Finset.mem_filter.mp hv).2
    obtain ⟨B, hBL, hvB, huniq, _, _⟩ := unique_block_of_deg2_ge_9 L hsize hlin hcov (V10_subset_W L hsize hlin hcov hv) (by omega)
    refine ⟨c3 ⟨B, hBL⟩, (mem_supp_iff L c3 _ v).mpr ⟨⟨B, hBL⟩, hvB, rfl⟩, fun c hc => ?_⟩
    obtain ⟨A, hvA, hAc⟩ := (mem_supp_iff L c3 c v).mp hc
    exact hAc.symm.trans (congrArg c3 (Subtype.ext (huniq A.1 A.2 hvA)))
  have hpairs0_snd_sum : (pairs0.map Prod.snd).sum = (V10 L).card := by
    simp only [pairs0, List.map_ofFn, Function.comp_def, List.sum_ofFn]
    have hbi : Finset.univ.biUnion (fun i : Fin 6 => V10 L ∩ supp L c3 (ord0 i)) = V10 L := by
      ext v; rw [Finset.mem_biUnion]
      exact ⟨fun ⟨_, _, hv⟩ => (Finset.mem_inter.mp hv).1, fun hv => by
        obtain ⟨c, hc, _⟩ := hV10_uniq v hv
        exact ⟨ord0.symm c, Finset.mem_univ _, Finset.mem_inter.mpr ⟨hv, by rwa [Equiv.apply_symm_apply]⟩⟩⟩
    have hpd : ((Finset.univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint (fun i => V10 L ∩ supp L c3 (ord0 i)) :=
      fun i₁ _ i₂ _ hne => Finset.disjoint_left.mpr fun v h1 h2 =>
        hne (ord0.injective ((hV10_uniq v (Finset.mem_inter.mp h1).1).unique (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2))
    calc ∑ i : Fin 6, (V10 L ∩ supp L c3 (ord0 i)).card = (Finset.univ.biUnion fun i : Fin 6 => V10 L ∩ supp L c3 (ord0 i)).card := (Finset.card_biUnion hpd).symm
      _ = (V10 L).card := by rw [hbi]
  have hV10_le_max : (V10 L).card ≤ maxV10Both prof :=
    card_V10_le_maxV10Both L hsize hlin hcov hle5 hW12 hno5 c3 hc3 ord0
  have hpairs0_vc : ∀ p ∈ pairs0, p.2 ≤ maxVc6 p.1 := fun p hp => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact max_vc_bound L hsize hlin hcov hle5 hW12 hno5 c3 hc3 (ord0 i)
  have hsv_mem : sv ∈ genSvRec prof (maxV10Both prof) [] := by
    have h1 := mem_genSvRec prof (maxV10Both prof) [] pairs0 hpairs0_fst (by rw [hpairs0_snd_sum]; exact hV10_le_max) hpairs0_vc
    rw [List.append_nil] at h1
    have hpe : sv = sortSvDesc pairs0.reverse := sortSvDesc_perm_eq (List.reverse_perm pairs0).symm
    rwa [hpe]
  have hpass : hardSvPass prof sv = true :=
    List.all_eq_true.mp (List.all_eq_true.mp hard5_ok prof hprof_hard) sv hsv_mem
  -- Helper: from any `cand : List (ℕ × ℕ)` with `cand.Perm pairs0`, build `ord : Fin 6 ≃ Fin 6` matching `cand`!
  have hrun_of_perm : ∀ (cand : List (ℕ × ℕ)) (hperm : cand.Perm pairs0) (mMax : ℕ) (noV9 : Bool) (modes : List ℕ),
      (Mset L).card ≤ mMax →
      (noV9 = true → ∀ v ∈ Mset L, deg2 L v = 8 ∧ tVert L v = 2) →
      runOne (cand.map Prod.fst) (cand.map Prod.snd) (prof.headD 0) mMax noV9 modes = true →
      ∃ N : Fin 6 → Finset (Finset (Fin 13)),
        Compat L c3 N ∧ (∀ v : Fin 13, degR L N v ≤ 7) ∧ (Hset L c3 N).card ≤ 1 ∧
        (u ∈ T7 L N → (Finset.univ.filter fun c : Fin 6 => 4 ≤ (supp L c3 c).card).card ≤ 3) := by
    intro cand hperm mMax noV9 modes hmMax hnoV9 hok_c
    have hclen : cand.length = 6 := by rw [hperm.length_eq]; simp [pairs0]
    obtain ⟨σ, hσ⟩ := perm_equiv hperm
    let ord : Fin 6 ≃ Fin 6 := ((finCongr hclen.symm).trans (σ.trans (finCongr (by simp [pairs0])))).trans ord0
    have hord_f : List.ofFn (fun i : Fin 6 => (supp L c3 (ord i)).card) = cand.map Prod.fst := by
      apply List.ext_getElem (by simp [hclen])
      intro i h1 h2
      have hget := hσ ⟨i, hclen.symm ▸ (by simp at h1; exact h1)⟩
      simp only [List.getElem_ofFn, List.getElem_map]
      have hpair_eq : cand[i]'(hclen.symm ▸ (by simp at h1; exact h1)) = ((supp L c3 (ord ⟨i, by simp at h1; exact h1⟩)).card,
          (V10 L ∩ supp L c3 (ord ⟨i, by simp at h1; exact h1⟩)).card) :=
        hget.trans (by
          change (List.ofFn fun j : Fin 6 => ((supp L c3 (ord0 j)).card, (V10 L ∩ supp L c3 (ord0 j)).card))[(σ ⟨i, _⟩).1]'(σ ⟨i, _⟩).2 = _
          rw [List.getElem_ofFn]; rfl)
      exact (congrArg Prod.fst hpair_eq).symm
    have hord_v : List.ofFn (fun i : Fin 6 => (V10 L ∩ supp L c3 (ord i)).card) = cand.map Prod.snd := by
      apply List.ext_getElem (by simp [hclen])
      intro i h1 h2
      have hget := hσ ⟨i, hclen.symm ▸ (by simp at h1; exact h1)⟩
      simp only [List.getElem_ofFn, List.getElem_map]
      have hpair_eq : cand[i]'(hclen.symm ▸ (by simp at h1; exact h1)) = ((supp L c3 (ord ⟨i, by simp at h1; exact h1⟩)).card,
          (V10 L ∩ supp L c3 (ord ⟨i, by simp at h1; exact h1⟩)).card) :=
        hget.trans (by
          change (List.ofFn fun j : Fin 6 => ((supp L c3 (ord0 j)).card, (V10 L ∩ supp L c3 (ord0 j)).card))[(σ ⟨i, _⟩).1]'(σ ⟨i, _⟩).2 = _
          rw [List.getElem_ofFn]; rfl)
      exact (congrArg Prod.snd hpair_eq).symm
    exact one_sound L hsize hlin hcov h55 hle5 hW12 u hu_notW hno5 c3 hc3 hmax ord (prof.headD 0) mMax noV9 modes
      (fun i => hs_le_s0 (ord i)) hs0_le9 hmMax hnoV9 (by rw [hord_f, hord_v]; exact hok_c)
  -- Dispatch on `hardSvPass prof sv = true`!
  dsimp only [hardSvPass] at hpass
  have hsv_perm : sv.Perm pairs0 := perm_sortSvDesc pairs0
  have hc1_perm : (sortSvAscV sv).Perm pairs0 := (perm_sortSvAscV sv).trans hsv_perm
  have hc2_perm : (sortSvDesc sv).Perm pairs0 := (perm_sortSvDesc sv).trans hsv_perm
  have hc5_perm : (swap23 (sortSvSixFirst sv)).Perm pairs0 := (perm_swap23 _).trans ((perm_sortSvSixFirst sv).trans hsv_perm)
  by_cases h666663 : prof = [6, 6, 6, 6, 6, 3]
  · rw [if_pos (by simp [h666663])] at hpass
    have hs36 : ∀ c : Fin 6, (supp L c3 c).card = 3 ∨ (supp L c3 c).card = 6 := fun c => by
      have hmem : (supp L c3 c).card ∈ prof := List.mem_ofFn.mpr ⟨ord0.symm c, by rw [Equiv.apply_symm_apply]⟩
      rw [h666663] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; omega
    obtain ⟨hall3, _, hM_spec⟩ := noV9_of_s36 L hsize hlin hcov hle5 c3 hc3 hs36
    have hmMax_bd : (Mset L).card ≤ (60 - 4 * (sv.map Prod.snd).sum - prof.sum) / 3 := by
      have hsum_sv : (sv.map Prod.snd).sum = (V10 L).card := by
        rw [(hsv_perm.map Prod.snd).sum_eq, hpairs0_snd_sum]
      rw [hsum_sv]
      have hprof_sum : prof.sum = ∑ v ∈ Wset L, tVert L v := by
        have h1 : prof.sum = ∑ c : Fin 6, (supp L c3 c).card := by
          dsimp only [prof]; rw [List.sum_ofFn]; exact Equiv.sum_comp ord0 (fun c => (supp L c3 c).card)
        rw [h1, Finset.sum_congr rfl fun c _ => card_supp_eq_sum L c3 hc3 c]
        have hpart : (∑ c : Fin 6, ∑ b ∈ colorClass L c3 c, b.card) = ∑ b ∈ L3 L, b.card := by
          have hun : Finset.univ.biUnion (fun c : Fin 6 => colorClass L c3 c) = L3 L := by
            ext b; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, colorClass, Finset.mem_filter]
            exact ⟨fun ⟨_, hb, _⟩ => hb, fun hb => ⟨c3 ⟨b, Finset.mem_filter.mpr hb⟩, hb, hb, rfl⟩⟩
          rw [← hun, Finset.sum_biUnion]
          intro c₁ _ c₂ _ hne; exact Finset.disjoint_left.mpr fun b h1 h2 => by
            obtain ⟨_, _, hc1⟩ := Finset.mem_filter.mp h1; obtain ⟨_, _, hc2⟩ := Finset.mem_filter.mp h2
            exact hne (hc1.symm.trans hc2)
        rw [hpart]
        have hdbl : ∑ b ∈ L3 L, b.card = ∑ v ∈ Wset L, ((L3 L).filter fun b => v ∈ b).card := by
          calc ∑ b ∈ L3 L, b.card = ∑ b ∈ L3 L, ∑ v ∈ Wset L, if v ∈ b then 1 else 0 := Finset.sum_congr rfl fun b hb => by
                rw [Finset.sum_boole, Nat.cast_id]
                congr 1; ext v; simp only [Finset.mem_filter]
                exact ⟨fun hvb => ⟨Finset.mem_biUnion.mpr ⟨b, hb, hvb⟩, hvb⟩, And.right⟩
            _ = ∑ v ∈ Wset L, ∑ b ∈ L3 L, if v ∈ b then 1 else 0 := Finset.sum_comm
            _ = ∑ v ∈ Wset L, ((L3 L).filter fun b => v ∈ b).card := Finset.sum_congr rfl fun v _ => by
                rw [Finset.sum_boole, Nat.cast_id]
        exact hdbl
      have ht_le5 : ∀ v ∈ Wset L, tVert L v ≤ 5 := fun v hvW => by
        have hsum := deg2_add_sum_L3 L hsize hlin hcov v
        have h2t : ∑ b ∈ (L3 L).filter (fun b => v ∈ b), (b.card - 1) = 2 * tVert L v := by
          dsimp only [tVert]; rw [Finset.sum_congr rfl fun b hb => show b.card - 1 = 2 by rw [hall3 b (Finset.mem_filter.mp hb).1], Finset.sum_const, smul_eq_mul, mul_comm]
        have hpos : 1 ≤ deg2 L v := Finset.card_pos.mpr ⟨{u, v}, Finset.mem_filter.mpr ⟨edge_of_not_mem_W L hsize hcov hu_notW (fun h => hu_notW (h ▸ hvW)), Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩
        omega
      have ht_V10 : ∀ v ∈ V10 L, tVert L v = 1 := fun v hv10 => by
        have hd10 := (Finset.mem_filter.mp hv10).2
        have hsum := deg2_add_sum_L3 L hsize hlin hcov v
        have h2t : ∑ b ∈ (L3 L).filter (fun b => v ∈ b), (b.card - 1) = 2 * tVert L v := by
          dsimp only [tVert]; rw [Finset.sum_congr rfl fun b hb => show b.card - 1 = 2 by rw [hall3 b (Finset.mem_filter.mp hb).1], Finset.sum_const, smul_eq_mul, mul_comm]
        omega
      have hdjVM : Disjoint (V10 L) (Mset L) := Finset.disjoint_left.mpr fun v h1 h2 => by
        have := (Finset.mem_filter.mp h1).2
        rcases Finset.mem_union.mp h2 with h | h <;> have := (Finset.mem_filter.mp h).2 <;> omega
      have hsubW : V10 L ∪ Mset L ⊆ Wset L := Finset.union_subset (V10_subset_W L hsize hlin hcov) (Mset_subset_W L hsize hlin hcov)
      have hsum5 : ∑ v ∈ Wset L, (5 - tVert L v) + ∑ v ∈ Wset L, tVert L v = 60 := by
        rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun v hv => Nat.sub_add_cancel (ht_le5 v hv),
          Finset.sum_const, smul_eq_mul, hW12]
      have hle_sum : 4 * (V10 L).card + 3 * (Mset L).card ≤ ∑ v ∈ Wset L, (5 - tVert L v) := by
        calc 4 * (V10 L).card + 3 * (Mset L).card
            = ∑ v ∈ V10 L, (5 - tVert L v) + ∑ v ∈ Mset L, (5 - tVert L v) := by
                have hs1 : ∑ v ∈ V10 L, (5 - tVert L v) = 4 * (V10 L).card := by
                  rw [Finset.sum_congr rfl fun v hv => show 5 - tVert L v = 4 by rw [ht_V10 v hv], Finset.sum_const, smul_eq_mul, mul_comm]
                have hs2 : ∑ v ∈ Mset L, (5 - tVert L v) = 3 * (Mset L).card := by
                  rw [Finset.sum_congr rfl fun v hv => show 5 - tVert L v = 3 by rw [(hM_spec v hv).2], Finset.sum_const, smul_eq_mul, mul_comm]
                rw [hs1, hs2]
          _ = ∑ v ∈ V10 L ∪ Mset L, (5 - tVert L v) := (Finset.sum_union hdjVM).symm
          _ ≤ ∑ v ∈ Wset L, (5 - tVert L v) := Finset.sum_le_sum_of_subset hsubW
      omega
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hpass
    rcases hpass with (((h0 | h1) | h2) | h3) | ⟨hsp_eq, h4⟩
    · exact hrun_of_perm _ hc1_perm _ true _ hmMax_bd (fun _ => hM_spec) h0
    · exact hrun_of_perm _ hc1_perm _ true _ hmMax_bd (fun _ => hM_spec) h1
    · exact hrun_of_perm _ hc2_perm _ true _ hmMax_bd (fun _ => hM_spec) h2
    · exact hrun_of_perm _ hc2_perm _ true _ hmMax_bd (fun _ => hM_spec) h3
    · have hsp_perm : ([(6, 0), (6, 0), (6, 2), (6, 1), (6, 0), (3, 1)] : List (ℕ × ℕ)).Perm pairs0 := by
        have h1 : ([(6, 0), (6, 0), (6, 2), (6, 1), (6, 0), (3, 1)] : List (ℕ × ℕ)).Perm [(6, 2), (6, 1), (6, 0), (6, 0), (6, 0), (3, 1)] := by
          rw [List.perm_iff_count]; intro x; simp [List.count_cons]; omega
        exact (hsp_eq ▸ h1).trans hsv_perm
      exact hrun_of_perm _ hsp_perm _ true _ hmMax_bd (fun _ => hM_spec) h4
  · rw [if_neg (by simp [h666663])] at hpass
    have hmMax12 : (Mset L).card ≤ 12 := (Finset.card_le_card (Mset_subset_W L hsize hlin hcov)).trans (le_of_eq hW12)
    simp only [Bool.or_eq_true] at hpass
    rcases hpass with (((h0 | h1) | h2) | h3) | h4
    · exact hrun_of_perm _ hc1_perm 12 false _ hmMax12 (fun h => by cases h) h0
    · exact hrun_of_perm _ hc2_perm 12 false _ hmMax12 (fun h => by cases h) h1
    · exact hrun_of_perm _ hc5_perm 12 false _ hmMax12 (fun h => by cases h) h2
    · exact hrun_of_perm _ hc1_perm 12 false _ hmMax12 (fun h => by cases h) h3
    · exact hrun_of_perm _ hc2_perm 12 false _ hmMax12 (fun h => by cases h) h4

end

end E19N13H3H1Hard

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R2_H1_R1.H2 :=
  E19N13H3H1Hard.solution
