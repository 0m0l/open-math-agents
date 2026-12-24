import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace TCEng
open Finset
private def sumNat (n : ℕ) (f : ℕ→ ℕ) : ℕ :=
  (List.range n).foldl (fun acc j=>acc+f j) 0
private def pGPN (allowB pairGB : ℕ→ Bool) (c : ℕ) : ℕ :=
  let bef:=sumNat c fun j=>if allowB j then 1 else 0
  let befPG:=sumNat c fun j=>if allowB j&&pairGB j then 1 else 0
  if pairGB c then bef - befPG else (bef - befPG)+min 1 befPG
private def k6CH (szs6 ws6 n4s6 : ℕ→ ℕ) (a b s : ℕ) : Bool :=
  if Nat.beq a b then false
  else if Nat.ble 2 (szs6 a) then Nat.blt (ws6 a) (ws6 b+s)
  else
    ((List.range 6).any fun d =>
      !Nat.beq d a&&!Nat.beq d b&&Nat.ble 2 (szs6 d) &&
      ((Nat.blt (n4s6 d) (szs6 d)&&Nat.blt (3*(ws6 d - 3)) (s*ws6 b)) ||
       (Nat.blt 0 (n4s6 d)&&Nat.blt (4*(ws6 d - 4)) (s*ws6 b)))) ||
    (Nat.beq s 4&&Nat.ble 2 (szs6 b)&&Nat.blt (n4s6 b) (szs6 b)&&Nat.blt 3 (ws6 b))
private structure TCM where
  (mAll d3 d4 nd : ℕ)
  (isS : Bool)
private inductive TCSC where
  | infeas (lam : List ℕ)
  | bcpen (sLam mu : ℕ) (lam : List ℕ)
private inductive TCCC where
  | univ (sLam : ℕ) (lam : List ℕ)
  | split (subs : List (ℕ × TCSC))
private structure TCR where
  (tm : TCM)
  (ap : ℕ)
  (ps : ℕ)
  (xs : List ℕ)
private def tcPow2 : ℕ→ ℕ
  | 0=>1 | 1=>2 | 2=>4 | 3=>8 | 4=>16 | 5=>32 | _=>64
private def tcPow16 : ℕ→ ℕ
  | 0=>1 | 1=>16 | 2=>256 | 3=>4096 | 4=>65536 | _=>1048576
private def tcBit (m c : ℕ) : Bool:=Nat.beq ((m / tcPow2 c) % 2) 1
private def TCR.cAllow (t : TCR) (c : ℕ) : Bool:=Nat.beq ((t.ap / tcPow2 c) % 2) 1
private def TCR.cPairG (t : TCR) (c : ℕ) : Bool:=Nat.beq (((t.ap / 64) / tcPow2 c) % 2) 1
private def TCR.cPrev (t : TCR) (c : ℕ) : ℕ:=(t.ps / tcPow16 c) % 16
private def TCR.cSc (t : TCR) (c : ℕ) : ℕ:=((t.ps / 16777216) / tcPow16 c) % 16
private def TCR.cX (t : TCR) (c : ℕ) : ℕ:=t.xs.getD c 0
private def tME (a b : TCM) : Bool :=
  Nat.beq a.mAll b.mAll&&Nat.beq a.d3 b.d3&&Nat.beq a.d4 b.d4&&Nat.beq a.nd b.nd&&(a.isS==b.isS)
private def tRMT : List TCR→ List TCM→ Bool
  | [],[]=>true
  | r :: rs,t :: ts=>tME r.tm t&&tRMT rs ts
  | _,_=>false
private inductive TCBC where
  | noVs
  | empty
  | infeas (lam : List ℕ)
  | flow (D : ℕ) (rows : List TCR)
      (hInf : List (ℕ × List ℕ)) (cHucInf : List (ℕ × List ℕ))
      (caps : List (ℕ × TCCC))
private inductive TCMC where
  | w12m0
  | single (br : TCBC)
  | splitO10 (subs : List (ℕ × TCBC))
private def tLk {α : Type} (k : ℕ) : List (ℕ × α)→ Option α
  | []=>none
  | (k',v) :: rest=>if Nat.beq k k' then some v else tLk k rest
private def tcPair (kTot p : ℕ) : ℕ × ℕ :=
  if Nat.beq kTot 6 then
    match p with
    | 0=>(0,1) | 1=>(0,2) | 2=>(0,3) | 3=>(0,4) | 4=>(0,5)
    | 5=>(1,2) | 6=>(1,3) | 7=>(1,4) | 8=>(1,5)
    | 9=>(2,3) | 10=>(2,4) | 11=>(2,5)
    | 12=>(3,4) | 13=>(3,5) | _=>(4,5)
  else
    match p with
    | 0=>(0,1) | 1=>(0,2) | 2=>(0,3) | 3=>(0,4) | 4=>(0,5) | 5=>(0,6)
    | 6=>(1,2) | 7=>(1,3) | 8=>(1,4) | 9=>(1,5) | 10=>(1,6)
    | 11=>(2,3) | 12=>(2,4) | 13=>(2,5) | 14=>(2,6)
    | 15=>(3,4) | 16=>(3,5) | 17=>(3,6)
    | 18=>(4,5) | 19=>(4,6) | _=>(5,6)
private def tCH (kTot hitMode : ℕ) (szs ws n4s : ℕ→ ℕ) (a b s : ℕ) : Bool :=
  if Nat.beq a b then false
  else match hitMode with
    | 0 =>
      if Nat.beq kTot 6 then k6CH szs ws n4s a b s
      else Nat.beq (szs a) 1||Nat.blt (ws a) (ws b+s)
    | 1=>Nat.beq (szs a) 1||Nat.blt (ws a) (ws b+s)
    | 2=>Nat.beq b 0||Nat.beq b 1||(Nat.beq s 4&&Nat.beq b 5)
    | _=>Nat.beq b 0||Nat.beq b 5||(Nat.beq s 4&&Nat.beq b 1)
private def tAH (kTot hitMode : ℕ) (szs ws n4s : ℕ→ ℕ) (a b : ℕ) : Bool :=
  (!Nat.blt (n4s a) (szs a)||tCH kTot hitMode szs ws n4s a b 3) &&
  (!Nat.blt 0 (n4s a)||tCH kTot hitMode szs ws n4s a b 4)
private def tPH (kTot hitMode : ℕ) (szs ws n4s : ℕ→ ℕ) (c1 c2 : ℕ) : ℕ :=
  let lb0:=ws c1+ws c2 - 13
  let lb1:=if tAH kTot hitMode szs ws n4s c1 c2 then max lb0 (szs c1) else lb0
  if tAH kTot hitMode szs ws n4s c2 c1 then max lb1 (szs c2) else lb1
private def tHS (kTot hitMode : ℕ) (szs ws n4s : ℕ→ ℕ) (c : ℕ) : ℕ :=
  sumNat kTot fun cp=>if Nat.beq cp c then 0 else tPH kTot hitMode szs ws n4s c cp
private def tPC (kTot mask : ℕ) : ℕ :=
  sumNat kTot fun c=>if Nat.testBit mask c then 1 else 0
private def tRk (kTot d2 sl in0 : ℕ) : ℕ :=
  if Nat.beq kTot 6 then
    match d2 with
    | 12=>0
    | 10=>if Nat.beq sl 1 then 1 else if Nat.beq in0 0 then 2 else 3
    | 9=>if Nat.beq sl 1 then 4 else if Nat.beq in0 0 then 5 else 6
    | 8=>if Nat.beq sl 1 then 7 else if Nat.beq in0 0 then 8 else 9
    | 7=>if Nat.beq sl 1 then 9 else 10
    | _=>10
  else
    match d2 with
    | 12=>0
    | 10=>if Nat.beq sl 1 then 1 else if Nat.beq in0 0 then 2 else 3
    | 9=>if Nat.beq sl 1 then 4 else if Nat.beq in0 0 then 5 else 6
    | 8=>if Nat.beq sl 1 then 7 else if Nat.beq in0 0 then 8 else 9
    | 7=>if Nat.beq sl 1 then 10 else 11
    | 6=>if Nat.beq sl 1 then 11 else 12
    | _=>12
private def tD4F (kTot : ℕ) (szs n4s : ℕ→ ℕ) (mask d4 : ℕ) : Bool :=
  let cols:=(List.range kTot).filter fun c=>Nat.testBit mask c
  match d4 with
  | 0=>cols.all fun c=>Nat.blt (n4s c) (szs c)
  | 1=>cols.any fun c=>Nat.blt 0 (n4s c)&&cols.all fun cp=>Nat.beq cp c||Nat.blt (n4s cp) (szs cp)
  | 2=>cols.all fun c=>Nat.blt 0 (n4s c)
  | _=>false
private def tVP (kTot : ℕ) (szs ws n4s : ℕ→ ℕ) (m : ℕ) (o10c : Option ℕ) : Bool :=
  let maxM:=if Nat.beq kTot 6 then 9 else 11
  let d3Lim:=if Nat.beq kTot 6 then 2 else 3
  let nMasks:=if Nat.beq kTot 6 then 64 else 128
  Nat.blt m maxM &&
  (List.range nMasks).any fun mask =>
    let d3:=tPC kTot mask
    Nat.ble d3 d3Lim &&
    (List.range kTot).all (fun c=>!(Nat.beq (ws c) 13&&!Nat.testBit mask c)) &&
    let sl:=if Nat.testBit mask (kTot - 1) then 1 else 0
    let in0:=if Nat.testBit mask 0 then 1 else 0
    !(Nat.beq kTot 7&&Nat.beq d3 3&&Nat.beq sl 0) &&
    (match o10c with | none=>true | some cs=>Nat.beq mask (2 ^ cs)) &&
    (if Nat.beq kTot 7&&Nat.beq d3 3 then [0] else List.range (d3+1)).any fun d4 =>
      tD4F kTot szs n4s mask d4 &&
      Nat.beq (tRk kTot (12 - 2*d3 - d4) sl in0) m
private def tGT (kTot : ℕ) (szs ws n4s : ℕ→ ℕ) (m : ℕ) (o10c : Option ℕ) (aSS : Bool) :
    List TCM :=
  let maxM:=if Nat.beq kTot 6 then 9 else 11
  let hasStar:=Nat.blt m maxM
  let d3Lim:=if Nat.beq kTot 6 then 2 else 3
  let nMasks:=if Nat.beq kTot 6 then 64 else 128
  let w0skipMode:=Nat.beq (ws 0) 12 &&
    (Nat.beq m 0||Nat.beq m 1||Nat.beq m 2||Nat.beq m 4||Nat.beq m 5||Nat.beq m 8)
  (List.range nMasks).flatMap fun mask =>
    let d3:=tPC kTot mask
    if Nat.blt d3Lim d3 then []
    else if (List.range kTot).any (fun c=>Nat.beq (ws c) 13&&!Nat.testBit mask c) then []
    else
      let sl:=if Nat.testBit mask (kTot - 1) then 1 else 0
      let in0:=if Nat.testBit mask 0 then 1 else 0
      if Nat.beq kTot 7&&Nat.beq d3 3&&Nat.beq sl 0 then []
      else
        let d4s:=if Nat.beq kTot 7&&Nat.beq d3 3 then [0] else List.range (d3+1)
        d4s.flatMap fun d4 =>
          if !tD4F kTot szs n4s mask d4 then []
          else
            let d2:=12 - 2*d3 - d4
            let rk:=tRk kTot d2 sl in0
            if Nat.blt rk m||Nat.blt maxM rk then []
            else
              let baseRem:=if Nat.beq kTot 6 then (if Nat.beq sl 0 then 7 else 6)
                             else (if Nat.beq sl 0 then 6 else 5)
              if hasStar&&Nat.beq rk m then
                [false,true].flatMap fun isS =>
                  if Nat.beq m 0&&!isS then []
                  else if isS&&(match o10c with | none=>false | some cs=>!Nat.beq mask (2 ^ cs)) then []
                  else if !isS&&w0skipMode&&Nat.beq in0 0 then []
                  else
                    let bonus:=if isS&&(Nat.beq sl 1||aSS) then 1 else 0
                    let nd:=d2 - (baseRem+bonus)
                    if Nat.blt 0 nd then [⟨mask,d3,d4,nd,isS⟩] else []
              else
                if w0skipMode&&Nat.beq in0 0 then []
                else
                  let nd:=d2 - baseRem
                  if Nat.blt 0 nd then [⟨mask,d3,d4,nd,false⟩] else []
private def tAv (kTot hitMode : ℕ) (szs ws n4s : ℕ→ ℕ) (m : ℕ) (o10c : Option ℕ)
    (t : TCM) (c : ℕ) : ℕ :=
  let cols:=(List.range kTot).filter fun f=>Nat.testBit t.mAll f
  let bon :=
    if Nat.beq t.d4 0 then
      (cols.filter fun f=>tCH kTot hitMode szs ws n4s f c 3).length
    else if Nat.beq t.d4 t.d3 then
      (cols.filter fun f=>tCH kTot hitMode szs ws n4s f c 4).length
    else
      let opts:=cols.filter fun cb =>
        Nat.blt 0 (n4s cb)&&cols.all fun cp=>Nat.beq cp cb||Nat.blt (n4s cp) (szs cp)
      opts.foldl (fun acc cb =>
        let cur:=(cols.filter fun f=>tCH kTot hitMode szs ws n4s f c (if Nat.beq f cb then 4 else 3)).length
        min acc cur) 100
  let d2:=12 - 2*t.d3 - t.d4
  let val0:=d2+bon - ws c
  let sl0:=!Nat.testBit t.mAll (kTot - 1)
  let val1 :=
    if Nat.beq m 0&&!t.isS then max val0 1
    else if (Nat.beq m 1||Nat.beq m 4)&&sl0 then max val0 1
    else val0
  match o10c with
  | none=>val1
  | some cs=>if !Nat.testBit t.mAll cs&&!Nat.beq c cs then max val1 1 else val1
private def tBA (kTot n4 : ℕ) (hSV : Bool) (r : ℕ) (t : TCM) : ℕ × ℕ :=
  let offP:=10+5*kTot
  let nPairs:=if Nat.beq kTot 6 then 15 else 21
  let offS:=offP+4*nPairs
  if Nat.blt r 10 then
    match r with
    | 0=>(1,0)
    | 1=>(t.d3,0)
    | 2=>(t.d4,0)
    | 3=>(6,t.d3)
    | 4=>(12,2*t.d3+t.d4)
    | 5=>if Nat.ble t.d4 1 then (1,0) else (0,0)
    | 6=>if Nat.beq t.d4 0 then (1,0) else (0,0)
    | 7=>((if Nat.beq t.d4 1 then 1 else 0)+(if Nat.beq t.d4 0 then 2 else 0),0)
    | 8 =>
      if Nat.beq n4 3 then (if Nat.beq t.d4 1 then 1 else 0,0)
      else ((if Nat.beq t.d4 1 then 1 else 0)+(if Nat.beq t.d4 0 then 3 else 0),0)
    | _=>if Nat.beq t.d4 2 then (1,0) else (0,0)
  else if Nat.blt r offP then
    let c:=(r - 10) / 5
    let sub:=(r - 10) % 5
    let ic:=tcBit t.mAll c
    match sub with
    | 0=>if ic then (1,0) else (0,0)
    | 1=>if ic then (0,0) else (1,0)
    | 2=>if ic&&Nat.beq t.d4 0 then (1,0) else (0,0)
    | 3=>if ic&&((Nat.beq t.d3 1&&Nat.beq t.d4 1)||(Nat.beq t.d3 2&&Nat.beq t.d4 2)) then (1,0) else (0,0)
    | _=>if ic then (6,t.d3) else (0,0)
  else if Nat.blt r offS then
    let p:=(r - offP) / 4
    let sub:=(r - offP) % 4
    let (c1,c2):=tcPair kTot p
    let i1:=tcBit t.mAll c1
    let i2:=tcBit t.mAll c2
    match sub with
    | 0=>if i1&&i2 then (1,0) else (0,0)
    | 1=>if (!i1)&&(!i2) then (1,0) else (0,0)
    | 2=>if i1&&(!i2) then (1,0) else (0,0)
    | _=>if (!i1)&&i2 then (1,0) else (0,0)
  else if Nat.beq r offS then
    if hSV&&t.isS then (1,0) else (0,0)
  else if Nat.beq r (offS+1) then
    if hSV&&t.isS then (0,1) else (0,0)
  else (0,0)
private def tBB (kTot hitMode L3c n4 : ℕ) (szs ws n4s : ℕ→ ℕ) (hSV : Bool) (r : ℕ) : ℕ × ℕ :=
  let offP:=10+5*kTot
  let nPairs:=if Nat.beq kTot 6 then 15 else 21
  let offS:=offP+4*nPairs
  if Nat.blt r 10 then
    match r with
    | 0=>(13,0)
    | 1=>(3*L3c+n4,0)
    | 2=>(4*n4,0)
    | 3=>(78,3*L3c+n4)
    | 4=>(156,6*L3c+6*n4)
    | 5=>(12,0)
    | 6=>(if Nat.beq n4 3 then 4 else 3,0)
    | 7=>(if Nat.beq n4 3 then 15 else 12,0)
    | 8=>(if Nat.beq n4 3 then 10 else 13,0)
    | _=>(if Nat.beq n4 3 then 3 else 6,0)
  else if Nat.blt r offP then
    let c:=(r - 10) / 5
    let sub:=(r - 10) % 5
    match sub with
    | 0=>(ws c,0)
    | 1=>(13,ws c)
    | 2=>(3*(szs c - n4s c),0)
    | 3=>(4*n4s c,0)
    | _=>(5*ws c,tHS kTot hitMode szs ws n4s c)
  else if Nat.blt r offS then
    let p:=(r - offP) / 4
    let sub:=(r - offP) % 4
    let (c1,c2):=tcPair kTot p
    let hlb:=tPH kTot hitMode szs ws n4s c1 c2
    match sub with
    | 0=>(szs c1*szs c2,0)
    | 1=>(13+szs c1*szs c2,ws c1+ws c2)
    | 2=>(ws c1,hlb)
    | _=>(ws c2,hlb)
  else if Nat.beq r offS then
    (if hSV then 1 else 0,0)
  else if Nat.beq r (offS+1) then
    (0,if hSV then 1 else 0)
  else (0,0)
private def tEA (kTot n4 : ℕ) (hSV : Bool) (c r : ℕ) (t : TCM) : ℕ × ℕ :=
  let nR0:=if Nat.beq kTot 6 then 102 else 131
  if Nat.blt r nR0 then tBA kTot n4 hSV r t
  else match r - nR0 with
    | 0=>(1,0)
    | 1=>(0,1)
    | 2=>(0,2*t.d3)
    | 3=>(0,4*t.d3)
    | 4=>(0,6*t.d3)
    | 5=>(2*t.d3+t.d4,0)
    | 6=>if tcBit t.mAll c then (0,0) else (1,0)
    | 7=>if tcBit t.mAll c then (0,0) else (0,1)
    | _=>(0,0)
private def tDL (f : ℕ→ ℕ × ℕ) : List ℕ→ ℕ→ ℕ→ ℕ × ℕ
  | [],ap,an=>(ap,an)
  | p :: rs,ap,an =>
    match f (p % 256) with
    | (fp,fn)=>tDL f rs (ap+(p / 256)*fp) (an+(p / 256)*fn)
private def tB0M (kTot hitMode L3c n4 : ℕ) (szs ws n4s : ℕ→ ℕ) (b0 : List (ℕ × ℕ)) : Bool :=
  let nBase:=if Nat.beq kTot 6 then 100 else 129
  Nat.beq b0.length nBase &&
  (List.range nBase).all fun r =>
    let ab:=b0.getD r (0,0)
    let ex:=tBB kTot hitMode L3c n4 szs ws n4s false r
    Nat.beq ab.1 ex.1&&Nat.beq ab.2 ex.2
private def tEBF (nR0 L3c n4 : ℕ) (hSV : Bool) (minU H uc : ℕ)
    (b0 : List (ℕ × ℕ)) (r : ℕ) : ℕ × ℕ :=
  if Nat.blt r (nR0 - 2) then b0.getD r (0,0)
  else if Nat.beq r (nR0 - 2) then (if hSV then 1 else 0,0)
  else if Nat.beq r (nR0 - 1) then (0,if hSV then 1 else 0)
  else match r - nR0 with
    | 0=>(13 - H,0)
    | 1=>(0,13 - H)
    | 2=>(H*(H - 1),4*L3c+2*n4)
    | 3=>(H*(H - 1),6*L3c+4*n4)
    | 4=>(H*(H - 1),6*L3c+6*n4)
    | 5=>(6*L3c+6*n4,minU*H)
    | 6=>(uc,0)
    | 7=>(0,uc)
    | _=>(0,0)
private def cIR (kTot nR0 L3c n4 : ℕ)
    (hSV : Bool) (minU H uc c : ℕ) (b0 : List (ℕ × ℕ))
    (rows : List TCR) (lam : List ℕ) : Bool :=
  match lam with
  | []=>false
  | _ :: _ =>
    match tDL (tEBF nR0 L3c n4 hSV minU H uc b0) lam 0 0 with
    | (bp,bn) =>
      Nat.ble (bp+1) bn &&
      rows.all fun t =>
        match tDL (fun r=>tEA kTot n4 hSV c r t.tm) lam 0 0 with
        | (ap,an)=>Nat.ble an ap
private def cIF (kTot nR0 L3c n4 : ℕ)
    (hSV : Bool) (minU H uc c : ℕ) (b0 : List (ℕ × ℕ))
    (types : List TCM) (lam : List ℕ) : Bool :=
  match lam with
  | []=>false
  | _ :: _ =>
    match tDL (tEBF nR0 L3c n4 hSV minU H uc b0) lam 0 0 with
    | (bp,bn) =>
      Nat.ble (bp+1) bn &&
      types.all fun t =>
        match tDL (fun r=>tEA kTot n4 hSV c r t) lam 0 0 with
        | (ap,an)=>Nat.ble an ap
private def cUF (kTot nR0 n4 : ℕ) (hSV : Bool) (D c b sLam : ℕ)
    (b0 : List (ℕ × ℕ)) (rows : List TCR) (lam : List ℕ) : Bool :=
  Nat.blt 0 sLam &&
  lam.all (fun p=>Nat.blt (p % 256) nR0) &&
  match tDL (tEBF nR0 0 0 hSV 0 0 0 b0) lam 0 0 with
  | (bp,bn) =>
    Nat.ble bp (bn+sLam*D*b) &&
    rows.all fun t =>
      match tDL (fun r=>tBA kTot n4 hSV r t.tm) lam 0 0 with
      | (ap,an) =>
        let lhs:=if t.cAllow c&&Nat.ble (t.cSc c) b then sLam*t.cX c else 0
        Nat.ble (lhs+an) ap
private def cBF (kTot nR0 L3c n4 : ℕ) (hSV : Bool) (minU : ℕ)
    (D c b H uc sLam mu : ℕ) (b0 : List (ℕ × ℕ))
    (rows : List TCR) (lam : List ℕ) : Bool :=
  Nat.blt 0 sLam &&
  match tDL (tEBF nR0 L3c n4 hSV minU H uc b0) lam 0 0 with
  | (bp,bn) =>
    Nat.ble (bp+mu*(H*(H - 1))) (bn+sLam*D*b+mu*(6*L3c+6*n4)) &&
    rows.all fun t =>
      match tDL (fun r=>tEA kTot n4 hSV c r t.tm) lam 0 0 with
      | (ap,an) =>
        let pen:=if Nat.blt 0 mu then mu*(4*t.tm.d3+2*t.tm.d4) else 0
        let lhs :=
          if t.cAllow c&&Nat.ble (t.cSc c) b then
            let sX:=sLam*t.cX c
            if Nat.blt 0 mu then sX - mu*(uc - 1 - b - t.cPrev c) else sX
          else 0
        Nat.ble (lhs+pen+an) ap
private def cBr (kTot hitMode L3c n4 : ℕ) (szs ws n4s : ℕ→ ℕ)
    (m : ℕ) (o10c : Option ℕ) (aSS : Bool) (b0 : List (ℕ × ℕ)) (br : TCBC) : Bool :=
  let mAct:=kTot - 1
  let maxM:=if Nat.beq kTot 6 then 9 else 11
  let hasStar:=Nat.blt m maxM
  let hSV:=hasStar&&!(Nat.beq kTot 6&&Nat.beq m 8&&aSS)
  let minU:=if Nat.beq kTot 6 then (if Nat.beq m 8&&aSS then 4 else 5) else 6
  let nR0:=if Nat.beq kTot 6 then 102 else 131
  match br with
  | .noVs=>hasStar&&!tVP kTot szs ws n4s m o10c
  | .empty=>(tGT kTot szs ws n4s m o10c aSS).isEmpty
  | .infeas lam =>
    lam.all (fun p=>Nat.blt (p % 256) nR0) &&
    cIF kTot nR0 L3c n4 hSV minU 0 0 0 b0
      (tGT kTot szs ws n4s m o10c aSS) lam
  | .flow D rows hInf cHucInf caps =>
    Nat.blt 0 D &&
    tRMT rows (tGT kTot szs ws n4s m o10c aSS) &&
    rows.all (fun t =>
      Nat.ble (D*t.tm.nd) (sumNat mAct fun c=>t.cX c) &&
      Nat.ble (sumNat mAct fun c=>if t.cPairG c then t.cX c else 0) D &&
      (List.range mAct).all fun c =>
        Nat.ble (t.cX c) D &&
        if t.cAllow c then
          let av:=tAv kTot hitMode szs ws n4s m o10c t.tm c
          let pr:=min (t.tm.nd - 1) (pGPN t.cAllow t.cPairG c)
          !Nat.testBit t.tm.mAll c &&
          Nat.beq (t.cPrev c) pr &&
          Nat.blt pr av &&
          Nat.beq (t.cSc c) (av - pr)
        else
          Nat.beq (t.cX c) 0) &&
    hInf.all (fun p =>
      let H:=p.1;let lam:=p.2
      lam.all (fun q=>Nat.blt (q % 256) (nR0+6)) &&
      cIR kTot nR0 L3c n4 hSV minU H 0 0 b0 rows lam) &&
    cHucInf.all (fun p =>
      let key:=p.1;let lam:=p.2
      let c:=key / 256;let H:=(key % 256) / 16;let uc:=key % 16
      cIR kTot nR0 L3c n4 hSV minU H uc c b0 rows lam) &&
    (List.range mAct).all fun c =>
      let u:=13 - ws c
      (List.range u).all fun b =>
        if Nat.blt 0 b&&!(Nat.beq (u % 2) 0&&Nat.beq b (u - 1)) then
          if rows.all (fun t=>!(t.cAllow c&&Nat.ble (t.cSc c) b)) then
            true
          else
            match tLk (c*16+b) caps with
            | none=>false
            | some (.univ sLam lam) =>
              cUF kTot nR0 n4 hSV D c b sLam b0 rows lam
            | some (.split subs) =>
              (List.range 14).all fun H =>
                match tLk H hInf with
                | some _=>true
                | none =>
                  let ucMax:=min (13 - H) u
                  (List.range (ucMax+1)).all fun uc =>
                    if Nat.blt b uc then
                      match tLk (c*256+H*16+uc) cHucInf with
                      | some _=>true
                      | none =>
                        match tLk (H*16+uc) subs with
                        | none=>false
                        | some (.infeas lam) =>
                          cIR kTot nR0 L3c n4 hSV minU H uc c b0 rows lam
                        | some (.bcpen sLam mu lam) =>
                          cBF kTot nR0 L3c n4 hSV minU D c b H uc sLam mu b0 rows lam
                    else true
        else true
private def cMd (kTot hitMode L3c n4 : ℕ) (szs ws n4s : ℕ→ ℕ)
    (m : ℕ) (aSS : Bool) (b0 : List (ℕ × ℕ)) (mc : TCMC) : Bool :=
  match mc with
  | .w12m0 =>
    Nat.beq m 0&&Nat.beq hitMode 0 &&
    Nat.beq (szs 0) 4&&Nat.beq (ws 0) 12 &&
    Nat.beq (szs 1) 4&&Nat.beq (ws 1) 12 &&
    Nat.ble (ws (kTot - 1)) 4 &&
    if Nat.beq kTot 6 then
      Nat.beq (szs 5) 1&&Nat.ble (ws 3) 4&&Nat.ble (ws 4) 4&&Nat.ble (ws 2) 8 &&
      (Nat.ble 8 (ws 2) ||
       Nat.ble 8 (ws 2+ws 3 - szs 2*szs 3) ||
       Nat.ble 8 (ws 2+ws 3+ws 4 - szs 2*szs 3 - szs 2*szs 4 - szs 3*szs 4))
    else
      Nat.beq (szs 2) 1&&Nat.beq (ws 2) 4 &&
      Nat.beq (szs 3) 1&&Nat.beq (ws 3) 4 &&
      Nat.beq (szs 4) 1&&Nat.beq (ws 4) 4 &&
      Nat.ble (ws 5) 4&&Nat.beq (ws 6) 3
  | .single br =>
    cBr kTot hitMode L3c n4 szs ws n4s m none aSS b0 br
  | .splitO10 subs =>
    (Nat.beq m 2||Nat.beq m 3||Nat.beq m 5||Nat.beq m 6) &&
    let cands:=if Nat.beq m 3||Nat.beq m 6 then [0] else (List.range (kTot - 2)).map (·+1)
    cands.all fun cs =>
      match tLk cs subs with
      | none=>false
      | some br=>cBr kTot hitMode L3c n4 szs ws n4s m (some cs) aSS b0 br
private def cPr (kTot hitMode L3c n4 : ℕ) (szs ws n4s : ℕ→ ℕ)
    (b0 : List (ℕ × ℕ)) (modes : List TCMC) : Bool :=
  let nM:=if Nat.beq kTot 6 then 10 else 12
  let aSS:=Nat.blt (ws (kTot - 1)) (13 - (kTot - 1))
  tB0M kTot hitMode L3c n4 szs ws n4s b0 &&
  Nat.beq modes.length nM &&
  (List.range nM).all fun m =>
    cMd kTot hitMode L3c n4 szs ws n4s m aSS b0 (modes.getD m (.single .empty))
private def tcValidWs : List ℕ:=[13,12,11,10,9,8,7,6,4,3]
private def tCRL (L3lo n4 lo hi : ℕ) (excl targets : List ℕ) :
    ℕ→ ℕ→ ℕ→ ℕ→ ℕ→ ℕ→ Bool
  | 0,_,sumSz,sumN4,code,_ =>
    if Nat.ble L3lo sumSz&&Nat.ble sumSz 13&&Nat.beq sumN4 n4 then
      if Nat.ble lo code&&Nat.blt code hi&&!(excl.any fun e=>Nat.beq e code) then
        targets.any fun t=>Nat.beq t code
      else true
    else true
  | rem+1,lastW,sumSz,sumN4,code,mult =>
    if Nat.blt 13 (sumSz+rem+1)||Nat.blt n4 sumN4 then true
    else
      tcValidWs.all fun w =>
        if Nat.ble w lastW then
          tCRL L3lo n4 lo hi excl targets rem w
            (sumSz+w / 3) (sumN4+w % 3) (code+w*mult) (mult*16)
        else true
private def tcCheckRange (k L3lo n4 lo hi : ℕ) (excl targets : List ℕ) : Bool :=
  tCRL L3lo n4 lo hi excl targets k 13 0 0 0 1
private def tcMoveIdx (k clIdx c : ℕ) : ℕ :=
  if Nat.blt c clIdx then c
  else if Nat.beq c (k - 1) then clIdx
  else c+1
private def tcMatchStats (k code clIdx L3c : ℕ) (szs ws n4s : ℕ→ ℕ) : Bool :=
  Nat.beq (sumNat k fun i=>((code / 16 ^ i) % 16) / 3) L3c &&
  (List.range k).all fun c =>
    let orig:=tcMoveIdx k clIdx c
    let w:=(code / 16 ^ orig) % 16
    Nat.beq (w / 3) (szs c)&&Nat.beq w (ws c)&&Nat.beq (w % 3) (n4s c)
private abbrev R:=TCR.mk
private abbrev M:=TCM.mk
private abbrev Bi:=TCSC.infeas
private abbrev Bp:=TCSC.bcpen
private abbrev Cu:=TCCC.univ
private abbrev Cs:=TCCC.split
private abbrev Bn:=TCBC.noVs
private abbrev Be:=TCBC.empty
private abbrev Bf:=TCBC.infeas
private abbrev Bl:=TCBC.flow
private abbrev Mw:=TCMC.w12m0
private abbrev Ms:=TCMC.single
private abbrev Mo:=TCMC.splitO10
open scoped Classical
private abbrev B13:=Finset (Fin 13)
private lemma stM (E : Finset B13) (hE2 : ∀ e∈E,e.card=2) :
    ∀ (r : ℕ) (f : Fin r→ Fin 13),
      Function.Injective f →
      (∀ i : Fin r,i.1+1≤ (E.filter fun e=>f i∈e).card) →
      ∃ M⊆E,(∀ e₁∈M,∀ e₂∈M,e₁≠e₂→ Disjoint e₁ e₂)∧
        ∀ i : Fin r,∃ e∈M,f i∈e:=by
  intro r
  induction r with
  | zero =>
    intro f _ _
    exact ⟨∅,empty_subset E,fun _ h=>absurd h (notMem_empty _),fun i=>Fin.elim0 i⟩
  | succ r ih =>
    intro f hfinj hdeg
    let f' : Fin r→ Fin 13:=fun i=>f ⟨i.1,by omega⟩
    have hf'inj : Function.Injective f':=fun i j hij=>Fin.ext (Fin.mk.inj (hfinj hij))
    obtain ⟨M0,hM0E,hM0match,hM0cov⟩:=ih f' hf'inj fun i=>hdeg ⟨i.1,by omega⟩
    let A' : B13:=univ.image f'
    have hA'card : A'.card=r:=by rw [card_image_of_injective _ hf'inj,card_univ,Fintype.card_fin]
    let M' : Finset B13:=M0.filter fun e=>(e∩A').Nonempty
    have hM'E : M'⊆E:=(filter_subset _ M0).trans hM0E
    have hM'match : ∀ e₁∈M',∀ e₂∈M',e₁≠e₂→ Disjoint e₁ e₂:=fun e₁ h1 e₂ h2 =>
      hM0match e₁ (mem_filter.mp h1).1 e₂ (mem_filter.mp h2).1
    have hM'cov : ∀ u∈A',∃ e∈M',u∈e:=fun u hu=>by
      obtain ⟨i,_,rfl⟩:=mem_image.mp hu
      obtain ⟨e,heM0,hfe⟩:=hM0cov i
      exact ⟨e,mem_filter.mpr ⟨heM0,⟨f' i,mem_inter.mpr ⟨hfe,mem_image_of_mem f' (mem_univ i)⟩⟩⟩,hfe⟩
    let v : Fin 13:=f ⟨r,by omega⟩
    by_cases hvcov : ∃ e∈M',v∈e
    · refine ⟨M',hM'E,hM'match,fun i=>?_⟩
      by_cases hi : i.1 < r
      · exact hM'cov (f' ⟨i.1,hi⟩) (mem_image_of_mem f' (mem_univ _))
      · have hfeq : f i=v:=congrArg f (Fin.ext (by have:=i.2;change i.1=r;omega))
        rw [hfeq];exact hvcov
    · push Not at hvcov
      let badPart (e : B13) : B13:=if e⊆A' then e else e \ A'
      let BAD : B13:=M'.biUnion badPart
      have hbad_le : BAD.card≤ r:=by
        have h1 : BAD.card≤ ∑ e∈M',(badPart e).card:=card_biUnion_le
        have h2 : ∑ e∈M',(badPart e).card=∑ e∈M',(e∩A').card:=by
          refine sum_congr rfl fun e he=>?_
          have he2 : e.card=2:=hE2 e (hM'E he)
          have hpos : 1≤ (e∩A').card:=card_pos.mpr (mem_filter.mp he).2
          have hsplit : (e∩A').card+(e \ A').card=e.card:=card_inter_add_card_sdiff e A'
          dsimp only [badPart]
          split_ifs with hsub
          · rw [inter_eq_left.mpr hsub]
          · have hlt : (e∩A').card < 2:=by
              by_contra hge
              have heq : e∩A'=e:=eq_of_subset_of_card_le inter_subset_left (by omega)
              exact hsub (heq ▸ inter_subset_right)
            omega
        have hpw : (M' : Set B13).PairwiseDisjoint (fun e=>e∩A'):=fun e₁ h1 e₂ h2 hne =>
          (hM'match e₁ h1 e₂ h2 hne).mono inter_subset_left inter_subset_left
        have hsubA : M'.biUnion (fun e=>e∩A')⊆A':=biUnion_subset.mpr fun _ _=>inter_subset_right
        have h3 : ∑ e∈M',(e∩A').card≤ r:=by
          rw [← card_biUnion hpw]
          exact (card_le_card hsubA).trans (le_of_eq hA'card)
        omega
      let Ev:=E.filter fun e=>v∈e
      let Nv : B13:=Ev.biUnion fun e=>e.erase v
      have hNv_card : Nv.card=Ev.card:=by
        have hpw : (Ev : Set B13).PairwiseDisjoint (fun e=>e.erase v):=fun e₁ h1 e₂ h2 hne =>
          disjoint_left.mpr fun w hw1 hw2=>by
            have he1:=hE2 e₁ (mem_filter.mp h1).1
            have he2:=hE2 e₂ (mem_filter.mp h2).1
            have hvw : v≠w:=(mem_erase.mp hw1).1.symm
            have h1eq : e₁={v,w}:=(eq_of_subset_of_card_le
              (insert_subset (mem_filter.mp h1).2 (singleton_subset_iff.mpr (mem_erase.mp hw1).2))
              (by rw [card_pair hvw,he1])).symm
            have h2eq : e₂={v,w}:=(eq_of_subset_of_card_le
              (insert_subset (mem_filter.mp h2).2 (singleton_subset_iff.mpr (mem_erase.mp hw2).2))
              (by rw [card_pair hvw,he2])).symm
            exact hne (h1eq.trans h2eq.symm)
        rw [card_biUnion hpw]
        calc ∑ e∈Ev,(e.erase v).card
            = ∑ _e∈Ev,1:=sum_congr rfl fun e he=>by
                rw [card_erase_of_mem (mem_filter.mp he).2,hE2 e (mem_filter.mp he).1]
          _=Ev.card:=by simp
      have hNv_ge : r+1≤ Nv.card:=by rw [hNv_card];exact hdeg ⟨r,by omega⟩
      have hex_w : ∃ w∈Nv,w∉BAD:=by
        by_contra hall;push Not at hall
        have:=card_le_card (show Nv⊆BAD from hall);omega
      obtain ⟨w,hwNv,hwnotBAD⟩:=hex_w
      obtain ⟨evw,hevw_Ev,hw_er⟩:=mem_biUnion.mp hwNv
      have hevw_E : evw∈E:=(mem_filter.mp hevw_Ev).1
      have hv_evw : v∈evw:=(mem_filter.mp hevw_Ev).2
      have hvw_ne : v≠w:=(mem_erase.mp hw_er).1.symm
      have hw_evw : w∈evw:=(mem_erase.mp hw_er).2
      have hevw_eq : evw={v,w}:=(eq_of_subset_of_card_le
        (insert_subset hv_evw (singleton_subset_iff.mpr hw_evw))
        (by rw [card_pair hvw_ne,hE2 evw hevw_E])).symm
      have hvw_E : ({v,w} : B13)∈E:=hevw_eq ▸ hevw_E
      by_cases hwM' : ∃ e0∈M',w∈e0
      · obtain ⟨e0,he0M',hwe0⟩:=hwM'
        have hnot_sub : ¬ (e0⊆A'):=fun hsub =>
          hwnotBAD (mem_biUnion.mpr ⟨e0,he0M',by dsimp only [badPart];rw [if_pos hsub];exact hwe0⟩)
        have hwA' : w∈A':=by
          by_contra hwnotA'
          exact hwnotBAD (mem_biUnion.mpr ⟨e0,he0M',by
            dsimp only [badPart];rw [if_neg hnot_sub];exact mem_sdiff.mpr ⟨hwe0,hwnotA'⟩⟩)
        let M : Finset B13:=insert ({v,w} : B13) (M'.erase e0)
        have hME : M⊆E:=insert_subset hvw_E ((erase_subset _ _).trans hM'E)
        have hdisj_new : ∀ e∈M'.erase e0,Disjoint ({v,w} : B13) e:=fun e he =>
          disjoint_left.mpr fun x hx hxe=>by
            simp only [mem_insert,mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hvcov e (mem_of_mem_erase he) hxe
            · exact disjoint_left.mp (hM'match e0 he0M' e (mem_of_mem_erase he) (mem_erase.mp he).1.symm) hwe0 hxe
        have hMmatch : ∀ e₁∈M,∀ e₂∈M,e₁≠e₂→ Disjoint e₁ e₂:=fun e₁ h1 e₂ h2 hne=>by
          rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
          · exact absurd rfl hne
          · exact hdisj_new e₂ h2'
          · exact (hdisj_new e₁ h1').symm
          · exact hM'match e₁ (mem_of_mem_erase h1') e₂ (mem_of_mem_erase h2') hne
        refine ⟨M,hME,hMmatch,fun i=>?_⟩
        by_cases hi : i.1 < r
        · let u:=f' ⟨i.1,hi⟩
          have huA' : u∈A':=mem_image_of_mem f' (mem_univ _)
          by_cases huw : u=w
          · exact ⟨{v,w},mem_insert_self _ _,by change u∈{v,w};rw [huw];simp⟩
          · obtain ⟨e,heM',hue⟩:=hM'cov u huA'
            have hene0 : e≠e0:=fun heq=>by
              subst heq
              have hpair : ({u,w} : B13)⊆e:=insert_subset hue (singleton_subset_iff.mpr hwe0)
              have he_eq : e={u,w}:=(eq_of_subset_of_card_le hpair (by rw [card_pair huw,hE2 e (hM'E heM')])).symm
              exact hnot_sub (he_eq ▸ insert_subset huA' (singleton_subset_iff.mpr hwA'))
            exact ⟨e,mem_insert_of_mem (mem_erase.mpr ⟨hene0,heM'⟩),hue⟩
        · have hfeq : f i=v:=congrArg f (Fin.ext (by have:=i.2;change i.1=r;omega))
          exact ⟨{v,w},mem_insert_self _ _,hfeq ▸ mem_insert_self v {w}⟩
      · push Not at hwM'
        let M : Finset B13:=insert ({v,w} : B13) M'
        have hME : M⊆E:=insert_subset hvw_E hM'E
        have hdisj_new : ∀ e∈M',Disjoint ({v,w} : B13) e:=fun e he =>
          disjoint_left.mpr fun x hx hxe=>by
            simp only [mem_insert,mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hvcov e he hxe
            · exact hwM' e he hxe
        have hMmatch : ∀ e₁∈M,∀ e₂∈M,e₁≠e₂→ Disjoint e₁ e₂:=fun e₁ h1 e₂ h2 hne=>by
          rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
          · exact absurd rfl hne
          · exact hdisj_new e₂ h2'
          · exact (hdisj_new e₁ h1').symm
          · exact hM'match e₁ h1' e₂ h2' hne
        refine ⟨M,hME,hMmatch,fun i=>?_⟩
        by_cases hi : i.1 < r
        · obtain ⟨e,heM',hfe⟩:=hM'cov (f' ⟨i.1,hi⟩) (mem_image_of_mem f' (mem_univ _))
          exact ⟨e,mem_insert_of_mem heM',hfe⟩
        · have hfeq : f i=v:=congrArg f (Fin.ext (by have:=i.2;change i.1=r;omega))
          exact ⟨{v,w},mem_insert_self _ _,hfeq ▸ mem_insert_self v {w}⟩
private lemma star_acyclic (E : Finset B13) (hE2 : ∀ e∈E,e.card=2)
    (T : B13) (s : Fin 13)
    (hstar : ∀ e∈E,e⊆T→ s∈e) :
    ∀ B⊆T,B.Nonempty→ ∃ x∈B,(E.filter fun e=>x∈e∧e⊆B).card≤ 1:=by
  intro B hBT ⟨y,hyB⟩
  by_cases hex : ∃ x∈B,x≠s
  · obtain ⟨x,hxB,hxs⟩:=hex
    refine ⟨x,hxB,?_⟩
    have hsub : (E.filter fun e=>x∈e∧e⊆B)⊆{{x,s}}:=by
      intro e he
      obtain ⟨heE,hxe,heB⟩:=mem_filter.mp he
      have hse : s∈e:=hstar e heE (heB.trans hBT)
      exact mem_singleton.mpr (eq_of_subset_of_card_le
        (insert_subset hxe (singleton_subset_iff.mpr hse))
        (by rw [card_pair hxs,hE2 e heE])).symm
    exact (card_le_card hsub).trans (by simp)
  · push Not at hex
    refine ⟨y,hyB,?_⟩
    have hB1 : B.card≤ 1:=(card_le_card (show B⊆{s} from fun z hz=>mem_singleton.mpr (hex z hz))).trans (by simp)
    have h0 : (E.filter fun e=>y∈e∧e⊆B).card=0:=by
      rw [card_eq_zero,eq_empty_iff_forall_notMem]
      intro e he
      have:=(card_le_card (mem_filter.mp he).2.2).trans hB1
      rw [hE2 e (mem_filter.mp he).1] at this;omega
    omega
private lemma eMP : ∀ (k : ℕ) (f : Fin k→ ℕ),
    ∃ e : Fin k ≃ Fin k,∀ i j : Fin k,i≤ j→ f (e i)≤ f (e j)
  | 0,_=>⟨Equiv.refl _,fun i=>Fin.elim0 i⟩
  | k+1,f=>by
    obtain ⟨cmin,_,hmin⟩:=Finset.exists_min_image univ f Finset.univ_nonempty
    obtain ⟨e',he'⟩:=eMP k (fun i=>f (cmin.succAbove i))
    let toFun : Fin (k+1)→ Fin (k+1):=Fin.cases cmin (fun i=>cmin.succAbove (e' i))
    have hinj : Function.Injective toFun:=fun a b hab=>by
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero=>rfl
        | succ j=>simp only [toFun,Fin.cases_zero,Fin.cases_succ] at hab;exact absurd hab.symm (Fin.succAbove_ne cmin (e' j))
      | succ i =>
        cases b using Fin.cases with
        | zero=>simp only [toFun,Fin.cases_zero,Fin.cases_succ] at hab;exact absurd hab (Fin.succAbove_ne cmin (e' i))
        | succ j=>simp only [toFun,Fin.cases_succ] at hab;exact congrArg Fin.succ (e'.injective (Fin.succAbove_right_injective hab))
    refine ⟨Equiv.ofBijective toFun (Finite.injective_iff_bijective.mp hinj),fun i j hij=>?_⟩
    cases i using Fin.cases with
    | zero=>simp only [Equiv.ofBijective_apply,toFun,Fin.cases_zero];exact hmin (toFun j) (mem_univ _)
    | succ i' =>
      cases j using Fin.cases with
      | zero=>exact absurd hij (by simp)
      | succ j'=>simp only [Equiv.ofBijective_apply,toFun,Fin.cases_succ];exact he' i' j' (Fin.succ_le_succ_iff.mp hij)
private lemma exists_staircase_enum (At : B13) (score : Fin 13→ ℕ)
    (hcnt : ∀ b : ℕ,(At.filter fun v=>score v≤ b).card≤ b) :
    ∃ (r : ℕ) (f : Fin r→ Fin 13),
      Function.Injective f∧At=univ.image f∧
      ∀ i : Fin r,i.1+1≤ score (f i):=by
  let e0 : Fin At.card ≃ ↑At:=(Fintype.equivFinOfCardEq (Fintype.card_coe At)).symm
  obtain ⟨perm,hmono⟩:=eMP At.card (fun i=>score (e0 i).1)
  let f : Fin At.card→ Fin 13:=fun i=>(e0 (perm i)).1
  have hf_inj : Function.Injective f:=fun i j hij=>perm.injective (e0.injective (Subtype.ext hij))
  have hf_img : At=univ.image f:=by
    ext v;simp only [mem_image,mem_univ,true_and,f]
    exact ⟨fun hv=>⟨perm.symm (e0.symm ⟨v,hv⟩),by simp⟩,fun ⟨i,hi⟩=>hi ▸ (e0 (perm i)).2⟩
  refine ⟨At.card,f,hf_inj,hf_img,fun i=>?_⟩
  by_contra hlt
  have hle : score (f i)≤ i.1:=by omega
  let sub : B13:=(univ.filter fun j : Fin At.card=>j.1≤ i.1).image f
  have hsub_le : sub⊆At.filter fun v=>score v≤ i.1:=by
    intro v hv;obtain ⟨j,hj,rfl⟩:=mem_image.mp hv
    exact mem_filter.mpr ⟨(e0 (perm j)).2,(hmono j i (mem_filter.mp hj).2).trans hle⟩
  have hcard_sub : sub.card=i.1+1:=by
    rw [card_image_of_injective _ hf_inj]
    refine (card_bij (fun j hj=>(⟨j.1,by have:=(mem_filter.mp hj).2;omega⟩ : Fin (i.1+1)))
      (fun _ _=>mem_univ _)
      (fun a _ b _ h=>Fin.ext (Fin.mk.inj h))
      (fun x _=>⟨⟨x.1,by have:=x.2;have:=i.2;omega⟩,
        mem_filter.mpr ⟨mem_univ _,show x.1≤ i.1 by have:=x.2;omega⟩,Fin.ext rfl⟩)).trans
      (by rw [card_univ,Fintype.card_fin])
  have:=(card_le_card hsub_le).trans (hcnt i.1);omega
set_option maxHeartbeats 800000 in
private lemma cKS1 (L : Finset B13)
    (hMcore : ∃ M⊆L,(∀ a∈L.filter fun b=>3≤ b.card,a∈M)∧
      (∀ a∈M,13≤ ((M.erase a).filter fun b=>(a∩b).Nonempty).card)∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b=>3≤ b.card)→ Fin k) (N : Fin k→ Finset B13),
        (∀ A B,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)∧
        (∀ c,∀ e₁∈N c,∀ e₂∈N c,e₁≠e₂→ Disjoint e₁ e₂)∧
        (∀ A e,e∈N (c3 A)→ Disjoint A.1 e)∧
        (∀ v,k+((M.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N).card≤ 13)∧
        ∀ B,B⊆univ.filter (fun v =>
            k+((M.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N).card=13) →
          B.Nonempty →
          ∃ x∈B,(((M.filter fun e=>e.card=2) \ univ.biUnion N).filter
            fun e=>x∈e∧e⊆B).card≤ 1)
    (k : ℕ) (hk : k≤ 12)
    (c3 : ↑(L.filter fun b=>3≤ b.card)→ Fin k)
    (hc3 : ∀ A B,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)
    (c_last : Fin k) (s0 : Fin 13)
    (N0 : Fin k→ Finset B13)
    (_hN0_sub : ∀ c,N0 c⊆L.filter fun e=>e.card=2)
    (hN0_match : ∀ c,∀ e₁∈N0 c,∀ e₂∈N0 c,e₁≠e₂→ Disjoint e₁ e₂)
    (hN0_disjB : ∀ A : ↑(L.filter fun b=>3≤ b.card),∀ e∈N0 (c3 A),Disjoint A.1 e)
    (hN0_last : N0 c_last=∅)
    (hrem_all : ∀ v : Fin 13,((L.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N0).card≤ 13 - k)
    (hrem_Slast : ∀ A : ↑(L.filter fun b=>3≤ b.card),c3 A=c_last→ ∀ v∈A.1,v≠s0 →
      ((L.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N0).card≤ 12 - k) :
    False:=by
  let L3:=L.filter fun b=>3≤ b.card
  let L2:=L.filter fun e=>e.card=2
  let rem0 (v : Fin 13) : ℕ:=((L.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N0).card
  let Slast : B13:=univ.filter fun v=>∃ A : ↑L3,c3 A=c_last∧v∈A.1
  let T0 : B13:=univ.filter fun v=>v∉Slast∧rem0 v=13 - k
  let Eavail : Finset B13:=(L2 \ univ.biUnion N0).filter fun e=>e⊆T0
  let IsMatch (Mset : Finset B13) : Prop :=
    Mset⊆Eavail∧∀ e₁∈Mset,∀ e₂∈Mset,e₁≠e₂→ Disjoint e₁ e₂
  have hQ_ex : ∃ m,∃ Mset,IsMatch Mset∧Mset.card=m :=
    ⟨0,∅,⟨empty_subset _,fun _ h=>(notMem_empty _ h).elim⟩,rfl⟩
  have hQ_bd : ∀ m,(∃ Mset,IsMatch Mset∧Mset.card=m)→ m≤ Eavail.card:=by
    rintro m ⟨Mset,⟨hsub,_⟩,rfl⟩;exact card_le_card hsub
  have hmax : ∃ Mlast,IsMatch Mlast∧∀ M',IsMatch M'→ M'.card≤ Mlast.card:=by
    let S:=(range (Eavail.card+1)).filter fun m=>∃ Mset,IsMatch Mset∧Mset.card=m
    have hSne : S.Nonempty:=by
      obtain ⟨m,hm⟩:=hQ_ex
      exact ⟨m,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hQ_bd m hm)),hm⟩⟩
    obtain ⟨mmax,hmmaxS,hmmax_ge⟩:=Finset.exists_max_image S id hSne
    obtain ⟨Mlast,hML,hMcard⟩:=(mem_filter.mp hmmaxS).2
    refine ⟨Mlast,hML,fun M' hM'=>?_⟩
    have hm' : M'.card∈S :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hQ_bd _ ⟨M',hM',rfl⟩)),M',hM',rfl⟩
    have:=hmmax_ge _ hm';dsimp only [id] at this;omega
  obtain ⟨Mlast,⟨hMl_sub,hMl_match⟩,hMl_max⟩:=hmax
  let N : Fin k→ Finset B13:=fun c=>if c=c_last then Mlast else N0 c
  have hN_bi : univ.biUnion N=univ.biUnion N0∪Mlast:=by
    ext e;simp only [mem_biUnion,mem_univ,true_and,mem_union,N]
    constructor
    · rintro ⟨c,hc⟩;split_ifs at hc with hcl
      · exact Or.inr hc
      · exact Or.inl ⟨c,hc⟩
    · rintro (⟨c,hc⟩ | he)
      · by_cases hcl : c=c_last
        · subst hcl;rw [hN0_last] at hc;exact absurd hc (notMem_empty _)
        · exact ⟨c,by rw [if_neg hcl];exact hc⟩
      · exact ⟨c_last,by rw [if_pos rfl];exact he⟩
  have hN_match : ∀ c,∀ e₁∈N c,∀ e₂∈N c,e₁≠e₂→ Disjoint e₁ e₂:=by
    intro c e₁ h1 e₂ h2 hne;dsimp only [N] at h1 h2;split_ifs at h1 h2
    · exact hMl_match e₁ h1 e₂ h2 hne
    · exact hN0_match c e₁ h1 e₂ h2 hne
  have hN_disjB : ∀ A : ↑L3,∀ e∈N (c3 A),Disjoint A.1 e:=by
    intro A e he;dsimp only [N] at he;split_ifs at he with hcl
    · refine disjoint_right.mpr fun v hve hvA=>?_
      have hvT0 : v∈T0:=(mem_filter.mp (hMl_sub he)).2 hve
      exact (mem_filter.mp hvT0).2.1 (mem_filter.mpr ⟨mem_univ _,A,hcl,hvA⟩)
    · exact hN0_disjB A e he
  obtain ⟨M,hML,_,_,hnoMAF⟩:=hMcore
  have hM_le0 : ∀ v : Fin 13,
      ((M.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N).card≤ rem0 v:=fun v=>by
    rw [hN_bi]
    exact card_le_card (sdiff_subset_sdiff (filter_subset_filter _ hML) subset_union_left)
  apply hnoMAF
  refine ⟨k,c3,N,hc3,hN_match,hN_disjB,fun v=>?_,?_⟩
  · have h1:=hM_le0 v;have h2:=hrem_all v;dsimp only [rem0] at h1;omega
  · let Tset:=univ.filter fun v : Fin 13 =>
      k+((M.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N).card=13
    refine star_acyclic ((M.filter fun e=>e.card=2) \ univ.biUnion N)
      (fun e he=>(mem_filter.mp (mem_sdiff.mp he).1).2) Tset s0 ?_
    intro e he heT
    by_contra hs0not
    have heM2:=(mem_sdiff.mp he).1
    have henotN:=(mem_sdiff.mp he).2
    rw [hN_bi] at henotN
    have henotN0 : e∉univ.biUnion N0:=fun h=>henotN (mem_union_left _ h)
    have henotMl : e∉Mlast:=fun h=>henotN (mem_union_right _ h)
    have heL2 : e∈L2:=mem_filter.mpr ⟨hML (mem_filter.mp heM2).1,(mem_filter.mp heM2).2⟩
    have he_sub_T0 : e⊆T0:=by
      intro v hve
      have hvT : v∈Tset:=heT hve
      have h13:=(mem_filter.mp hvT).2
      have hvs0 : v≠s0:=fun h=>hs0not (h ▸ hve)
      have hrem0_eq : rem0 v=13 - k:=by
        have h1:=hM_le0 v;have h2:=hrem_all v;dsimp only [rem0] at h1 ⊢;omega
      refine mem_filter.mpr ⟨mem_univ _,?_,hrem0_eq⟩
      intro hvSl
      obtain ⟨A,hAc,hvA⟩:=(mem_filter.mp hvSl).2
      have:=hrem_Slast A hAc v hvA hvs0
      change rem0 v≤ 12 - k at this;omega
    have he_av : e∈Eavail:=mem_filter.mpr ⟨mem_sdiff.mpr ⟨heL2,henotN0⟩,he_sub_T0⟩
    have he_disj_Ml : ∀ e'∈Mlast,Disjoint e e':=by
      intro e' he'
      refine disjoint_left.mpr fun v hve hve'=>?_
      have hvT : v∈Tset:=heT hve
      have h13:=(mem_filter.mp hvT).2
      have he'L2 : e'∈L2:=(mem_sdiff.mp (mem_filter.mp (hMl_sub he')).1).1
      have he'notN0 : e'∉univ.biUnion N0:=(mem_sdiff.mp (mem_filter.mp (hMl_sub he')).1).2
      have hEv_in : e'∈(L.filter fun f=>f.card=2∧v∈f) \ univ.biUnion N0 :=
        mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp he'L2).1,(mem_filter.mp he'L2).2,hve'⟩,he'notN0⟩
      have hEv_not : e'∉(M.filter fun f=>f.card=2∧v∈f) \ univ.biUnion N:=by
        intro hh;exact (mem_sdiff.mp hh).2 (by rw [hN_bi];exact mem_union_right _ he')
      have hssub : ((M.filter fun f=>f.card=2∧v∈f) \ univ.biUnion N) ⊂
          ((L.filter fun f=>f.card=2∧v∈f) \ univ.biUnion N0):=by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,fun h=>hEv_not (h ▸ hEv_in)⟩
        rw [hN_bi];exact sdiff_subset_sdiff (filter_subset_filter _ hML) subset_union_left
      have hlt:=card_lt_card hssub
      have:=hrem_all v;omega
    have hM' : IsMatch (insert e Mlast):=by
      refine ⟨insert_subset he_av hMl_sub,fun e1 h1 e2 h2 hne=>?_⟩
      rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
      · exact absurd rfl hne
      · exact he_disj_Ml e2 h2'
      · exact (he_disj_Ml e1 h1').symm
      · exact hMl_match e1 h1' e2 h2' hne
    have hle:=hMl_max (insert e Mlast) hM'
    rw [card_insert_of_notMem henotMl] at hle;omega
set_option maxHeartbeats 800000 in
private lemma cKSS (L : Finset B13)
    (hMcore : ∃ M⊆L,(∀ a∈L.filter fun b=>3≤ b.card,a∈M)∧
      (∀ a∈M,13≤ ((M.erase a).filter fun b=>(a∩b).Nonempty).card)∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b=>3≤ b.card)→ Fin k) (N : Fin k→ Finset B13),
        (∀ A B,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)∧
        (∀ c,∀ e₁∈N c,∀ e₂∈N c,e₁≠e₂→ Disjoint e₁ e₂)∧
        (∀ A e,e∈N (c3 A)→ Disjoint A.1 e)∧
        (∀ v,k+((M.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N).card≤ 13)∧
        ∀ B,B⊆univ.filter (fun v =>
            k+((M.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N).card=13) →
          B.Nonempty →
          ∃ x∈B,(((M.filter fun e=>e.card=2) \ univ.biUnion N).filter
            fun e=>x∈e∧e⊆B).card≤ 1)
    (k : ℕ) (hk : k≤ 12)
    (c3 : ↑(L.filter fun b=>3≤ b.card)→ Fin k)
    (hc3 : ∀ A B,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)
    (c_last : Fin k) (s : Fin 13)
    (hs_not : ∀ A : ↑(L.filter fun b=>3≤ b.card),c3 A=c_last→ s∉A.1)
    (hSl_lt : (univ.filter fun v : Fin 13 =>
      ∃ A : ↑(L.filter fun b=>3≤ b.card),c3 A=c_last∧v∈A.1).card < 14 - k)
    (N0 : Fin k→ Finset B13)
    (hN0_sub : ∀ c,N0 c⊆L.filter fun e=>e.card=2)
    (hN0_match : ∀ c,∀ e₁∈N0 c,∀ e₂∈N0 c,e₁≠e₂→ Disjoint e₁ e₂)
    (hN0_disjB : ∀ A : ↑(L.filter fun b=>3≤ b.card),∀ e∈N0 (c3 A),Disjoint A.1 e)
    (hN0_last : N0 c_last=∅)
    (hrem_s : ((L.filter fun e=>e.card=2∧s∈e) \ univ.biUnion N0).card≤ 14 - k)
    (hrem_other : ∀ v : Fin 13,v≠s →
      ((L.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N0).card≤ 13 - k)
    (hrem_Slast : ∀ A : ↑(L.filter fun b=>3≤ b.card),c3 A=c_last→ ∀ v∈A.1,
      ((L.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N0).card≤ 12 - k) :
    False:=by
  let L3:=L.filter fun b=>3≤ b.card
  let L2:=L.filter fun e=>e.card=2
  let rem0 (v : Fin 13) : ℕ:=((L.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N0).card
  by_cases hs13 : rem0 s≤ 13 - k
  · exact cKS1 L hMcore k hk c3 hc3 c_last s N0
      hN0_sub hN0_match hN0_disjB hN0_last
      (fun v=>by by_cases hvs : v=s;subst hvs;exact hs13;exact hrem_other v hvs)
      (fun A hAc v hv _=>hrem_Slast A hAc v hv)
  · have hs14 : rem0 s=14 - k:=by dsimp only [rem0] at hs13 ⊢;omega
    let Slast : B13:=univ.filter fun v=>∃ A : ↑L3,c3 A=c_last∧v∈A.1
    have hs_not_Sl : s∉Slast:=fun h=>by
      obtain ⟨A,hAc,hsA⟩:=(mem_filter.mp h).2;exact hs_not A hAc hsA
    let Evs : Finset B13:=(L.filter fun e=>e.card=2∧s∈e) \ univ.biUnion N0
    have hex_e0 : ∃ e0∈Evs,Disjoint e0 Slast:=by
      by_contra hno
      push Not at hno
      have hhas : ∀ e∈Evs,∃ u∈Slast,u∈e:=fun e he=>by
        obtain ⟨u,hu1,hu2⟩:=not_disjoint_iff.mp (hno e he)
        exact ⟨u,hu2,hu1⟩
      have hinj : Set.InjOn (fun e=>if he : e∈Evs then (hhas e he).choose else s) (Evs : Set B13):=by
        intro e1 h1 e2 h2 heq
        have h1' : e1∈Evs:=Finset.mem_coe.mp h1
        have h2' : e2∈Evs:=Finset.mem_coe.mp h2
        dsimp only at heq
        rw [dif_pos h1',dif_pos h2'] at heq
        set u:=(hhas e1 h1').choose
        have huSl : u∈Slast:=(hhas e1 h1').choose_spec.1
        have hu1 : u∈e1:=(hhas e1 h1').choose_spec.2
        have hu2 : u∈e2:=heq ▸ (hhas e2 h2').choose_spec.2
        have hus : u≠s:=fun h=>hs_not_Sl (h ▸ huSl)
        have h1f:=mem_filter.mp (mem_sdiff.mp h1').1
        have h2f:=mem_filter.mp (mem_sdiff.mp h2').1
        have hpair : ∀ e : B13,e.card=2→ s∈e→ u∈e→ e={s,u}:=fun e hec hse hue =>
          eq_of_subset_of_card_le
            (insert_subset hse (singleton_subset_iff.mpr hue))
            (by rw [card_pair hus.symm];omega) |>.symm
        exact (hpair e1 h1f.2.1 h1f.2.2 hu1).trans (hpair e2 h2f.2.1 h2f.2.2 hu2).symm
      have himg : Evs.image (fun e=>if he : e∈Evs then (hhas e he).choose else s)⊆Slast:=by
        intro u hu
        obtain ⟨e,he,rfl⟩:=mem_image.mp hu
        rw [dif_pos he];exact (hhas e he).choose_spec.1
      have hc1:=card_image_of_injOn hinj
      have hc2:=card_le_card himg
      have hEvs : Evs.card=14 - k:=hs14
      change Slast.card < 14 - k at hSl_lt
      omega
    obtain ⟨e0,he0_Evs,he0_disj_Sl⟩:=hex_e0
    have he0_L2 : e0∈L2:=mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp he0_Evs).1).1,
      (mem_filter.mp (mem_sdiff.mp he0_Evs).1).2.1⟩
    have he0_s : s∈e0:=(mem_filter.mp (mem_sdiff.mp he0_Evs).1).2.2
    have he0_notN0 : e0∉univ.biUnion N0:=(mem_sdiff.mp he0_Evs).2
    let T0 : B13:=univ.filter fun v=>v∉Slast∧v∉e0∧rem0 v=13 - k
    let Eavail : Finset B13:=(L2 \ univ.biUnion N0).filter fun e=>e⊆T0
    let IsMatch (Mset : Finset B13) : Prop :=
      Mset⊆Eavail∧∀ e₁∈Mset,∀ e₂∈Mset,e₁≠e₂→ Disjoint e₁ e₂
    have hQ_ex : ∃ m,∃ Mset,IsMatch Mset∧Mset.card=m :=
      ⟨0,∅,⟨empty_subset _,fun _ h=>(notMem_empty _ h).elim⟩,rfl⟩
    have hQ_bd : ∀ m,(∃ Mset,IsMatch Mset∧Mset.card=m)→ m≤ Eavail.card:=by
      rintro m ⟨Mset,⟨hsub,_⟩,rfl⟩;exact card_le_card hsub
    have hmax : ∃ Mrest,IsMatch Mrest∧∀ M',IsMatch M'→ M'.card≤ Mrest.card:=by
      let S:=(range (Eavail.card+1)).filter fun m=>∃ Mset,IsMatch Mset∧Mset.card=m
      have hSne : S.Nonempty:=by
        obtain ⟨m,hm⟩:=hQ_ex
        exact ⟨m,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hQ_bd m hm)),hm⟩⟩
      obtain ⟨mmax,hmmaxS,hmmax_ge⟩:=Finset.exists_max_image S id hSne
      obtain ⟨Mrest,hMR,_⟩:=(mem_filter.mp hmmaxS).2
      refine ⟨Mrest,hMR,fun M' hM'=>?_⟩
      have hm' : M'.card∈S :=
        mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hQ_bd _ ⟨M',hM',rfl⟩)),M',hM',rfl⟩
      have:=hmmax_ge _ hm';dsimp only [id] at this;omega
    obtain ⟨Mrest,⟨hMr_sub,hMr_match⟩,hMr_max⟩:=hmax
    have he0_disj_Mr : ∀ e∈Mrest,Disjoint e0 e:=fun e he =>
      disjoint_right.mpr fun v hve hve0=>(mem_filter.mp ((mem_filter.mp (hMr_sub he)).2 hve)).2.2.1 hve0
    let Mlast : Finset B13:=insert e0 Mrest
    let N : Fin k→ Finset B13:=fun c=>if c=c_last then Mlast else N0 c
    have hN_bi : univ.biUnion N=univ.biUnion N0∪Mlast:=by
      ext e;simp only [mem_biUnion,mem_univ,true_and,mem_union,N]
      constructor
      · rintro ⟨c,hc⟩;split_ifs at hc with hcl
        · exact Or.inr hc
        · exact Or.inl ⟨c,hc⟩
      · rintro (⟨c,hc⟩ | he)
        · by_cases hcl : c=c_last
          · subst hcl;rw [hN0_last] at hc;exact absurd hc (notMem_empty _)
          · exact ⟨c,by rw [if_neg hcl];exact hc⟩
        · exact ⟨c_last,by rw [if_pos rfl];exact he⟩
    have hN_match : ∀ c,∀ e₁∈N c,∀ e₂∈N c,e₁≠e₂→ Disjoint e₁ e₂:=by
      intro c e₁ h1 e₂ h2 hne;dsimp only [N] at h1 h2;split_ifs at h1 h2
      · rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
        · exact absurd rfl hne
        · exact he0_disj_Mr e₂ h2'
        · exact (he0_disj_Mr e₁ h1').symm
        · exact hMr_match e₁ h1' e₂ h2' hne
      · exact hN0_match c e₁ h1 e₂ h2 hne
    have hN_disjB : ∀ A : ↑L3,∀ e∈N (c3 A),Disjoint A.1 e:=by
      intro A e he;dsimp only [N] at he;split_ifs at he with hcl
      · rcases mem_insert.mp he with rfl | he'
        · exact disjoint_right.mpr fun v hve0 hvA =>
            disjoint_left.mp he0_disj_Sl hve0 (mem_filter.mpr ⟨mem_univ _,A,hcl,hvA⟩)
        · exact disjoint_right.mpr fun v hve hvA =>
            (mem_filter.mp ((mem_filter.mp (hMr_sub he')).2 hve)).2.1
              (mem_filter.mpr ⟨mem_univ _,A,hcl,hvA⟩)
      · exact hN0_disjB A e he
    obtain ⟨M,hML,_,_,hnoMAF⟩:=hMcore
    have hM_le0 : ∀ v : Fin 13,
        ((M.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N).card≤ rem0 v:=fun v=>by
      rw [hN_bi]
      exact card_le_card (sdiff_subset_sdiff (filter_subset_filter _ hML) subset_union_left)
    have hM_lt_e0 : ∀ v∈e0,
        ((M.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N).card < rem0 v:=by
      intro v hve0
      have hEv_in : e0∈(L.filter fun f=>f.card=2∧v∈f) \ univ.biUnion N0 :=
        mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp he0_L2).1,(mem_filter.mp he0_L2).2,hve0⟩,he0_notN0⟩
      have hEv_not : e0∉(M.filter fun f=>f.card=2∧v∈f) \ univ.biUnion N:=fun hh =>
        (mem_sdiff.mp hh).2 (by rw [hN_bi];exact mem_union_right _ (mem_insert_self _ _))
      refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_,fun h=>hEv_not (h ▸ hEv_in)⟩)
      rw [hN_bi];exact sdiff_subset_sdiff (filter_subset_filter _ hML) subset_union_left
    apply hnoMAF
    refine ⟨k,c3,N,hc3,hN_match,hN_disjB,fun v=>?_,?_⟩
    · by_cases hvs : v=s
      · rw [hvs];have hlt:=hM_lt_e0 s he0_s;dsimp only [rem0] at hlt;omega
      · have h1:=hM_le0 v;have h2:=hrem_other v hvs;dsimp only [rem0] at h1;omega
    · let Tset:=univ.filter fun v : Fin 13 =>
        k+((M.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N).card=13
      refine star_acyclic ((M.filter fun e=>e.card=2) \ univ.biUnion N)
        (fun e he=>(mem_filter.mp (mem_sdiff.mp he).1).2) Tset s ?_
      intro e he heT
      by_contra hsnot
      have heM2:=(mem_sdiff.mp he).1
      have henotN:=(mem_sdiff.mp he).2
      rw [hN_bi] at henotN
      have henotN0 : e∉univ.biUnion N0:=fun h=>henotN (mem_union_left _ h)
      have henotMr : e∉Mrest:=fun h=>henotN (mem_union_right _ (mem_insert_of_mem h))
      have heL2 : e∈L2:=mem_filter.mpr ⟨hML (mem_filter.mp heM2).1,(mem_filter.mp heM2).2⟩
      have he_sub_T0 : e⊆T0:=by
        intro v hve
        have hvT : v∈Tset:=heT hve
        have h13:=(mem_filter.mp hvT).2
        have hvs : v≠s:=fun h=>hsnot (h ▸ hve)
        have hrem0_eq : rem0 v=13 - k:=by
          have h1:=hM_le0 v;have h2:=hrem_other v hvs;dsimp only [rem0] at h1 ⊢;omega
        refine mem_filter.mpr ⟨mem_univ _,?_,?_,hrem0_eq⟩
        · intro hvSl
          obtain ⟨A,hAc,hvA⟩:=(mem_filter.mp hvSl).2
          have:=hrem_Slast A hAc v hvA;change rem0 v≤ 12 - k at this;omega
        · intro hve0
          have hlt:=hM_lt_e0 v hve0;omega
      have he_av : e∈Eavail:=mem_filter.mpr ⟨mem_sdiff.mpr ⟨heL2,henotN0⟩,he_sub_T0⟩
      have he_disj_Mr : ∀ e'∈Mrest,Disjoint e e':=by
        intro e' he'
        refine disjoint_left.mpr fun v hve hve'=>?_
        have hvT : v∈Tset:=heT hve
        have h13:=(mem_filter.mp hvT).2
        have hvs : v≠s:=fun h=>hsnot (h ▸ hve)
        have he'L2 : e'∈L2:=(mem_sdiff.mp (mem_filter.mp (hMr_sub he')).1).1
        have he'notN0 : e'∉univ.biUnion N0:=(mem_sdiff.mp (mem_filter.mp (hMr_sub he')).1).2
        have hEv_in : e'∈(L.filter fun f=>f.card=2∧v∈f) \ univ.biUnion N0 :=
          mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp he'L2).1,(mem_filter.mp he'L2).2,hve'⟩,he'notN0⟩
        have hEv_not : e'∉(M.filter fun f=>f.card=2∧v∈f) \ univ.biUnion N:=fun hh =>
          (mem_sdiff.mp hh).2 (by rw [hN_bi];exact mem_union_right _ (mem_insert_of_mem he'))
        have hssub : ((M.filter fun f=>f.card=2∧v∈f) \ univ.biUnion N) ⊂
            ((L.filter fun f=>f.card=2∧v∈f) \ univ.biUnion N0):=by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,fun h=>hEv_not (h ▸ hEv_in)⟩
          rw [hN_bi];exact sdiff_subset_sdiff (filter_subset_filter _ hML) subset_union_left
        have hlt:=card_lt_card hssub
        have h2:=hrem_other v hvs;omega
      have hM' : IsMatch (insert e Mrest):=by
        refine ⟨insert_subset he_av hMr_sub,fun e1 h1 e2 h2 hne=>?_⟩
        rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
        · exact absurd rfl hne
        · exact he_disj_Mr e2 h2'
        · exact (he_disj_Mr e1 h1').symm
        · exact hMr_match e1 h1' e2 h2' hne
      have hle:=hMr_max (insert e Mrest) hM'
      rw [card_insert_of_notMem henotMr] at hle;omega
private lemma staircase_matching_even (E : Finset B13) (hE2 : ∀ e∈E,e.card=2)
    (U : B13) (hUeven : U.card % 2=0) (hEU : ∀ e∈E,e⊆U)
    (r : ℕ) (f : Fin r→ Fin 13) (hfinj : Function.Injective f) (hfU : ∀ i,f i∈U)
    (hdeg : ∀ i : Fin r,i.1+1 < U.card→ i.1+1≤ (E.filter fun e=>f i∈e).card) :
    ∃ M⊆E,(∀ e₁∈M,∀ e₂∈M,e₁≠e₂→ Disjoint e₁ e₂)∧
      ∀ i : Fin r,∃ e∈M,f i∈e:=by
  have hr_le : r≤ U.card:=by
    have hsub : univ.image f⊆U:=image_subset_iff.mpr fun i _=>hfU i
    have hcard:=card_le_card hsub
    rw [card_image_of_injective _ hfinj,card_univ,Fintype.card_fin] at hcard
    exact hcard
  by_cases hlt : r < U.card
  · exact stM E hE2 r f hfinj fun i=>hdeg i (by omega)
  · have hreq : r=U.card:=by omega
    cases r with
    | zero =>
      exact ⟨∅,empty_subset E,fun _ h=>absurd h (notMem_empty _),fun i=>Fin.elim0 i⟩
    | succ q =>
      let f' : Fin q→ Fin 13:=fun i=>f ⟨i.1,by omega⟩
      have hf'inj : Function.Injective f':=fun i j hij=>Fin.ext (Fin.mk.inj (hfinj hij))
      obtain ⟨M,hME,hMmatch,hMcov⟩ :=
        stM E hE2 q f' hf'inj fun i=>hdeg ⟨i.1,by omega⟩ (show i.1+1 < U.card by have:=i.2;omega)
      have hM_sub_U : M.biUnion id⊆U:=biUnion_subset.mpr fun e he=>hEU e (hME he)
      have hpw : (M : Set B13).PairwiseDisjoint id:=fun e₁ h1 e₂ h2 hne=>hMmatch e₁ h1 e₂ h2 hne
      have hM_card : (M.biUnion id).card=2*M.card:=by
        rw [card_biUnion hpw]
        calc ∑ e∈M,e.card=∑ _e∈M,2:=sum_congr rfl fun e he=>hE2 e (hME he)
          _=2*M.card:=by rw [sum_const,smul_eq_mul,mul_comm]
      have himg_sub : univ.image f'⊆M.biUnion id:=by
        intro v hv
        obtain ⟨i,_,rfl⟩:=mem_image.mp hv
        obtain ⟨e,heM,hfe⟩:=hMcov i
        exact mem_biUnion.mpr ⟨e,heM,hfe⟩
      have hq_le : q≤ (M.biUnion id).card:=by
        have hc:=card_le_card himg_sub
        rw [card_image_of_injective _ hf'inj,card_univ,Fintype.card_fin] at hc
        exact hc
      have hle_U : (M.biUnion id).card≤ U.card:=card_le_card hM_sub_U
      have heq_card : (M.biUnion id).card=U.card:=by omega
      have heq_U : M.biUnion id=U:=eq_of_subset_of_card_le hM_sub_U (le_of_eq heq_card.symm)
      refine ⟨M,hME,hMmatch,fun i=>?_⟩
      have hmem : f i∈M.biUnion id:=heq_U.symm ▸ hfU i
      obtain ⟨e,heM,hfe⟩:=mem_biUnion.mp hmem
      exact ⟨e,heM,hfe⟩
private lemma eSEe (At U : B13) (score : Fin 13→ ℕ)
    (hAtU : At⊆U) (hUeven : U.card % 2=0)
    (hcnt : ∀ b : ℕ,b+1 < U.card→ (At.filter fun v=>score v≤ b).card≤ b) :
    ∃ (r : ℕ) (f : Fin r→ Fin 13),
      Function.Injective f∧At=univ.image f∧
      ∀ i : Fin r,min (i.1+1) (U.card - 1)≤ score (f i):=by
  let e0 : Fin At.card ≃ ↑At:=(Fintype.equivFinOfCardEq (Fintype.card_coe At)).symm
  obtain ⟨perm,hmono⟩:=eMP At.card (fun i=>score (e0 i).1)
  let f : Fin At.card→ Fin 13:=fun i=>(e0 (perm i)).1
  have hf_inj : Function.Injective f:=fun i j hij=>perm.injective (e0.injective (Subtype.ext hij))
  have hf_img : At=univ.image f:=by
    ext v;simp only [mem_image,mem_univ,true_and,f]
    exact ⟨fun hv=>⟨perm.symm (e0.symm ⟨v,hv⟩),by simp⟩,fun ⟨i,hi⟩=>hi ▸ (e0 (perm i)).2⟩
  have hAt_le_U : At.card≤ U.card:=card_le_card hAtU
  have hstep : ∀ i : Fin At.card,i.1+1 < U.card→ i.1+1≤ score (f i):=fun i hiU=>by
    by_contra hlt
    have hle : score (f i)≤ i.1:=by omega
    let sub : B13:=(univ.filter fun j : Fin At.card=>j.1≤ i.1).image f
    have hsub_le : sub⊆At.filter fun v=>score v≤ i.1:=by
      intro v hv;obtain ⟨j,hj,rfl⟩:=mem_image.mp hv
      exact mem_filter.mpr ⟨(e0 (perm j)).2,(hmono j i (mem_filter.mp hj).2).trans hle⟩
    have hcard_sub : sub.card=i.1+1:=by
      rw [card_image_of_injective _ hf_inj]
      refine (card_bij (fun j hj=>(⟨j.1,by have:=(mem_filter.mp hj).2;omega⟩ : Fin (i.1+1)))
        (fun _ _=>mem_univ _)
        (fun a _ b _ h=>Fin.ext (Fin.mk.inj h))
        (fun x _=>⟨⟨x.1,by have:=x.2;have:=i.2;omega⟩,
          mem_filter.mpr ⟨mem_univ _,show x.1≤ i.1 by have:=x.2;omega⟩,Fin.ext rfl⟩)).trans
        (by rw [card_univ,Fintype.card_fin])
    have:=(card_le_card hsub_le).trans (hcnt i.1 hiU);omega
  refine ⟨At.card,f,hf_inj,hf_img,fun i=>?_⟩
  by_cases hiU : i.1+1 < U.card
  · have:=hstep i hiU;omega
  · have hi_eq : i.1+1=U.card:=by have:=i.2;omega
    have hU2 : 2≤ U.card:=by omega
    let i' : Fin At.card:=⟨U.card - 2,by have:=i.2;omega⟩
    have hle_i : i'≤ i:=show i'.1≤ i.1 by dsimp only [i'];omega
    have h1 : score (f i')≤ score (f i):=hmono i' i hle_i
    have h2 : i'.1+1≤ score (f i'):=hstep i' (by dsimp only [i'];omega)
    dsimp only [i'] at h1 h2;omega
private lemma bPDFE (L : Finset B13)
    {k m : ℕ} (S : Fin k→ B13)
    (cols : Fin m→ Fin k) (hcols_inj : Function.Injective cols)
    (need : Fin 13→ ℕ)
    (A : Fin m→ B13)
    (hA_disj : ∀ t : Fin m,Disjoint (A t) (S (cols t)))
    (hneed : ∀ v : Fin 13,need v≤ (univ.filter fun t : Fin m=>v∈A t).card)
    (hstair : ∀ t : Fin m,∃ (r : ℕ) (f : Fin r→ Fin 13),
      Function.Injective f∧A t=univ.image f∧
      ∀ i : Fin r,
        (if (univ \ S (cols t)).card % 2=0
          then min (i.1+1) ((univ \ S (cols t)).card - 1)
          else i.1+1)+min
          (univ.filter fun t' : Fin m=>t'.1 < t.1∧f i∉S (cols t')).card
          (need (f i) - 1 - (univ.filter fun t' : Fin m=>t.1 < t'.1∧f i∈A t').card) ≤
          ((L.filter fun e=>e.card=2∧f i∈e).filter fun e=>Disjoint e (S (cols t))).card) :
    ∃ N0 : Fin k→ Finset B13,
      (∀ c,N0 c⊆L.filter fun e=>e.card=2)∧
      (∀ c,∀ e₁∈N0 c,∀ e₂∈N0 c,e₁≠e₂→ Disjoint e₁ e₂)∧
      (∀ c,∀ e∈N0 c,Disjoint e (S c))∧
      (∀ c₁ c₂,c₁≠c₂→ Disjoint (N0 c₁) (N0 c₂))∧
      (∀ c,(∀ i,cols i≠c)→ N0 c=∅)∧
      (∀ v : Fin 13,need v ≤
        ((L.filter fun e=>e.card=2∧v∈e)∩univ.biUnion N0).card):=by
  let L2:=L.filter fun e=>e.card=2
  suffices hstep : ∀ (s : ℕ) (hs : s≤ m),
      ∃ M : Fin s→ Finset B13,
        (∀ i : Fin s,M i⊆L2)∧
        (∀ i : Fin s,∀ e₁∈M i,∀ e₂∈M i,e₁≠e₂→ Disjoint e₁ e₂)∧
        (∀ i : Fin s,∀ e∈M i,Disjoint e (S (cols ⟨i.1,lt_of_lt_of_le i.2 hs⟩)))∧
        (∀ i j : Fin s,i≠j→ Disjoint (M i) (M j))∧
        (∀ v : Fin 13,
          need v - (univ.filter fun t' : Fin m=>s≤ t'.1∧v∈A t').card ≤
          ((L.filter fun e=>e.card=2∧v∈e)∩univ.biUnion M).card) by
    obtain ⟨M,hsub,hmatch,hdisjS,hpdisj,hcov⟩:=hstep m le_rfl
    let N0 : Fin k→ Finset B13:=fun c =>
      if h : ∃ i : Fin m,cols i=c then M h.choose else ∅
    have hN0_eq : ∀ i : Fin m,N0 (cols i)=M i:=fun i=>by
      have hex : ∃ j : Fin m,cols j=cols i:=⟨i,rfl⟩
      simp only [N0,dif_pos hex]
      exact congrArg M (hcols_inj hex.choose_spec)
    have hbi_eq : univ.biUnion N0=univ.biUnion M:=by
      ext e;simp only [mem_biUnion,mem_univ,true_and]
      constructor
      · rintro ⟨c,hc⟩;dsimp only [N0] at hc;split_ifs at hc with hex
        · exact ⟨hex.choose,hc⟩
        · exact absurd hc (notMem_empty e)
      · rintro ⟨i,hi⟩;exact ⟨cols i,by rw [hN0_eq i];exact hi⟩
    refine ⟨N0,?_,?_,?_,?_,?_,?_⟩
    · intro c;dsimp only [N0];split_ifs with hex;exact hsub hex.choose;exact empty_subset _
    · intro c;dsimp only [N0];split_ifs with hex;exact hmatch hex.choose;exact fun _ h=>absurd h (notMem_empty _)
    · intro c e he;dsimp only [N0] at he;split_ifs at he with hex
      · rw [← hex.choose_spec];exact hdisjS hex.choose e he
      · exact absurd he (notMem_empty e)
    · intro c₁ c₂ hne;dsimp only [N0];split_ifs with h1 h2 h3
      · exact hpdisj h1.choose h2.choose (fun heq=>hne (h1.choose_spec.symm.trans (heq ▸ h2.choose_spec)))
      · exact disjoint_empty_right _
      · exact disjoint_empty_left _
      · exact disjoint_empty_left _
    · intro c hc;dsimp only [N0];rw [dif_neg (fun ⟨i,hi⟩=>hc i hi)]
    · intro v;rw [hbi_eq]
      have h0 : (univ.filter fun t' : Fin m=>m≤ t'.1∧v∈A t').card=0:=by
        rw [card_eq_zero,eq_empty_iff_forall_notMem]
        intro t ht;have:=(mem_filter.mp ht).2.1;omega
      have hc:=hcov v;rw [h0,Nat.sub_zero] at hc;exact hc
  intro s
  induction s with
  | zero =>
    intro _
    refine ⟨fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,
      fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,fun v=>?_⟩
    have hfilt : (univ.filter fun t' : Fin m=>0≤ t'.1∧v∈A t') =
        (univ.filter fun t' : Fin m=>v∈A t'):=by ext t';simp
    rw [hfilt];have:=hneed v;omega
  | succ s ih =>
    intro hsm
    obtain ⟨M,hsub,hmatch,hdisjS,hpdisj,hcov⟩:=ih (Nat.le_of_succ_le hsm)
    let t : Fin m:=⟨s,hsm⟩
    let U : B13:=univ \ S (cols t)
    let usedE : Finset B13:=univ.biUnion M
    let mdegPrev (v : Fin 13) : ℕ:=((L.filter fun e=>e.card=2∧v∈e)∩usedE).card
    let fut (v : Fin 13) : ℕ:=(univ.filter fun t' : Fin m=>t.1 < t'.1∧v∈A t').card
    let Eavail : Finset B13:=(L2 \ usedE).filter fun e=>Disjoint e (S (cols t))
    have hEavail2 : ∀ e∈Eavail,e.card=2:=fun e he =>
      (mem_filter.mp (mem_sdiff.mp (mem_filter.mp he).1).1).2
    have hEavailU : ∀ e∈Eavail,e⊆U:=fun e he x hx =>
      mem_sdiff.mpr ⟨mem_univ x,disjoint_left.mp (mem_filter.mp he).2 hx⟩
    have hmdeg_le_pf : ∀ v : Fin 13,
        mdegPrev v≤ (univ.filter fun t' : Fin m=>t'.1 < t.1∧v∉S (cols t')).card:=by
      intro v
      let Ev:=(L.filter fun e=>e.card=2∧v∈e)∩usedE
      let Tv:=univ.filter fun t' : Fin m=>t'.1 < t.1∧v∉S (cols t')
      have hex_col : ∀ e∈Ev,∃ i : Fin s,e∈M i:=fun e he=>by
        obtain ⟨i,_,hi⟩:=mem_biUnion.mp (mem_inter.mp he).2;exact ⟨i,hi⟩
      let g : B13→ Fin m:=fun e =>
        if h : e∈Ev then ⟨(hex_col e h).choose.1,by omega⟩ else t
      have hg_maps : ∀ e∈Ev,g e∈Tv:=fun e he=>by
        simp only [g,dif_pos he,Tv,mem_filter,mem_univ,true_and]
        refine ⟨(hex_col e he).choose.2,fun hvS=>?_⟩
        exact disjoint_left.mp (hdisjS (hex_col e he).choose e (hex_col e he).choose_spec)
          (mem_filter.mp (mem_inter.mp he).1).2.2 hvS
      have hg_inj : Set.InjOn g Ev:=fun e₁ h1 e₂ h2 hge=>by
        dsimp only [g] at hge;rw [dif_pos (mem_coe.mp h1),dif_pos (mem_coe.mp h2)] at hge
        have hi_eq : (hex_col e₁ (mem_coe.mp h1)).choose=(hex_col e₂ (mem_coe.mp h2)).choose :=
          Fin.ext (Fin.mk.inj hge)
        by_contra hne
        have hdj:=hmatch (hex_col e₁ (mem_coe.mp h1)).choose e₁ (hex_col e₁ (mem_coe.mp h1)).choose_spec e₂
          (hi_eq ▸ (hex_col e₂ (mem_coe.mp h2)).choose_spec) hne
        exact disjoint_left.mp hdj (mem_filter.mp (mem_inter.mp (mem_coe.mp h1)).1).2.2
          (mem_filter.mp (mem_inter.mp (mem_coe.mp h2)).1).2.2
      exact card_le_card_of_injOn g hg_maps hg_inj
    obtain ⟨r,f,hfinj,hAf,hfdeg⟩:=hstair t
    have hfU : ∀ i : Fin r,f i∈U:=fun i =>
      mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp (hA_disj t) (hAf ▸ mem_image_of_mem f (mem_univ i))⟩
    let Iact : Finset (Fin r):=univ.filter fun i : Fin r=>mdegPrev (f i)+fut (f i) < need (f i)
    let emb : Fin Iact.card ↪o Fin r:=Iact.orderEmbOfFin rfl
    let fAct : Fin Iact.card→ Fin 13:=fun j=>f (emb j)
    have hfAct_inj : Function.Injective fAct:=hfinj.comp emb.injective
    have hfAct_U : ∀ j : Fin Iact.card,fAct j∈U:=fun j=>hfU (emb j)
    have hdeg_core : ∀ j : Fin Iact.card,
        (if U.card % 2=0 then min ((emb j).1+1) (U.card - 1) else (emb j).1+1) ≤
        (Eavail.filter fun e=>fAct j∈e).card:=by
      intro j
      have hmemI : emb j∈Iact:=orderEmbOfFin_mem Iact rfl j
      have hact : mdegPrev (f (emb j))+fut (f (emb j)) < need (f (emb j)):=(mem_filter.mp hmemI).2
      have hle_pf:=hmdeg_le_pf (f (emb j))
      have hdeg_all:=hfdeg (emb j)
      let v:=f (emb j)
      let AllAvail:=(L.filter fun e=>e.card=2∧v∈e).filter fun e=>Disjoint e (S (cols t))
      have hsub_av : AllAvail \ ((L.filter fun e=>e.card=2∧v∈e)∩usedE)⊆Eavail.filter fun e=>v∈e:=by
        intro e he
        obtain ⟨heA,henotU⟩:=mem_sdiff.mp he
        obtain ⟨he2v,hdj⟩:=mem_filter.mp heA
        obtain ⟨heL,hec2,hve⟩:=mem_filter.mp he2v
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨heL,hec2⟩,
          fun hu=>henotU (mem_inter.mpr ⟨he2v,hu⟩)⟩,hdj⟩,hve⟩
      have hc1 : AllAvail.card≤ (AllAvail \ ((L.filter fun e=>e.card=2∧v∈e)∩usedE)).card+mdegPrev v:=by
        have hsu : AllAvail⊆(AllAvail \ ((L.filter fun e=>e.card=2∧v∈e)∩usedE)) ∪
            ((L.filter fun e=>e.card=2∧v∈e)∩usedE):=fun e he=>by
          by_cases h : e∈(L.filter fun e=>e.card=2∧v∈e)∩usedE
          · exact mem_union_right _ h
          · exact mem_union_left _ (mem_sdiff.mpr ⟨he,h⟩)
        exact (card_le_card hsu).trans (card_union_le _ _)
      have hc2' : (AllAvail \ ((L.filter fun e=>e.card=2∧v∈e)∩usedE)).card ≤
          (Eavail.filter fun e=>fAct j∈e).card:=by
        convert card_le_card hsub_av using 2
      change (if U.card % 2=0 then min ((emb j).1+1) (U.card - 1) else (emb j).1+1) +
        min _ (need v - 1 - fut v)≤ AllAvail.card at hdeg_all
      change mdegPrev v+fut v < need v at hact
      change mdegPrev v≤ _ at hle_pf
      omega
    have hj_le_emb : ∀ j : Fin Iact.card,j.1≤ (emb j).1:=by
      have hmono : ∀ n : ℕ,∀ (a : Fin Iact.card),a.1=n→ a.1≤ (emb a).1:=by
        intro n
        induction n with
        | zero=>intro a ha;omega
        | succ n ihn =>
          intro a ha
          let a' : Fin Iact.card:=⟨n,by omega⟩
          have h1:=ihn a' rfl
          have h2 : emb a' < emb a:=emb.strictMono (by change n < a.1;omega)
          change n≤ (emb a').1 at h1;change (emb a').1 < (emb a).1 at h2;omega
      exact fun j=>hmono j.1 j rfl
    have hex_Mnew : ∃ Mnew⊆Eavail,
        (∀ e₁∈Mnew,∀ e₂∈Mnew,e₁≠e₂→ Disjoint e₁ e₂)∧
        ∀ j : Fin Iact.card,∃ e∈Mnew,fAct j∈e:=by
      by_cases hUeven : U.card % 2=0
      · refine staircase_matching_even Eavail hEavail2 U hUeven hEavailU Iact.card fAct hfAct_inj hfAct_U fun j hjU=>?_
        have h1:=hdeg_core j
        rw [if_pos hUeven] at h1
        have h2:=hj_le_emb j
        omega
      · refine stM Eavail hEavail2 Iact.card fAct hfAct_inj fun j=>?_
        have h1:=hdeg_core j
        rw [if_neg hUeven] at h1
        have h2:=hj_le_emb j
        omega
    obtain ⟨Mnew,hMnewE,hMnew_match,hMnew_cov⟩:=hex_Mnew
    let M' : Fin (s+1)→ Finset B13:=fun i =>
      if h : i.1 < s then M ⟨i.1,h⟩ else Mnew
    have hM'bi : univ.biUnion M'=usedE∪Mnew:=by
      ext e;simp only [mem_biUnion,mem_univ,true_and,mem_union,usedE]
      constructor
      · rintro ⟨i,hi⟩;dsimp only [M'] at hi;split_ifs at hi with h
        · exact Or.inl ⟨⟨i.1,h⟩,hi⟩
        · exact Or.inr hi
      · rintro (⟨i,hi⟩ | hi)
        · exact ⟨⟨i.1,by omega⟩,by simp [M',i.2,hi]⟩
        · exact ⟨⟨s,by omega⟩,by simp [M',hi]⟩
    have hMnew_disj_used : Disjoint Mnew usedE:=disjoint_left.mpr fun e h1 h2 =>
      (mem_sdiff.mp (mem_filter.mp (hMnewE h1)).1).2 h2
    refine ⟨M',?_,?_,?_,?_,?_⟩
    · intro i;dsimp only [M'];split_ifs with h
      · exact hsub ⟨i.1,h⟩
      · exact hMnewE.trans ((filter_subset _ _).trans sdiff_subset)
    · intro i;dsimp only [M'];split_ifs with h
      · exact hmatch ⟨i.1,h⟩
      · exact hMnew_match
    · intro i e he;dsimp only [M'] at he;split_ifs at he with h
      · exact hdisjS ⟨i.1,h⟩ e he
      · have hti : (⟨i.1,lt_of_lt_of_le i.2 hsm⟩ : Fin m)=t:=Fin.ext (by have:=i.2;change i.1=s;omega)
        rw [hti];exact (mem_filter.mp (hMnewE he)).2
    · intro i j hij;dsimp only [M'];split_ifs with hi hj hj
      · exact hpdisj ⟨i.1,hi⟩ ⟨j.1,hj⟩ (fun h=>hij (Fin.ext (Fin.mk.inj h)))
      · exact disjoint_left.mpr fun e h1 h2 =>
          disjoint_right.mp hMnew_disj_used (mem_biUnion.mpr ⟨⟨i.1,hi⟩,mem_univ _,h1⟩) h2
      · exact disjoint_left.mpr fun e h1 h2 =>
          disjoint_right.mp hMnew_disj_used (mem_biUnion.mpr ⟨⟨j.1,hj⟩,mem_univ _,h2⟩) h1
      · exact absurd (Fin.ext (by omega)) hij
    · intro v
      rw [hM'bi]
      have hfut_rel : (univ.filter fun t' : Fin m=>s≤ t'.1∧v∈A t').card =
          (if v∈A t then 1 else 0)+fut v:=by
        have hdisj_f : Disjoint (if v∈A t then ({t} : Finset (Fin m)) else ∅)
            (univ.filter fun t' : Fin m=>t.1 < t'.1∧v∈A t'):=by
          split_ifs
          · refine disjoint_left.mpr fun x h1 h2=>?_
            rw [mem_singleton.mp h1] at h2;have:=(mem_filter.mp h2).2.1;omega
          · exact disjoint_empty_left _
        have hun : (univ.filter fun t' : Fin m=>s≤ t'.1∧v∈A t') =
            (if v∈A t then ({t} : Finset (Fin m)) else ∅) ∪
            (univ.filter fun t' : Fin m=>t.1 < t'.1∧v∈A t'):=by
          ext t';simp only [mem_filter,mem_univ,true_and,mem_union]
          by_cases ht' : t'=t
          · subst ht';split_ifs with hv <;> simp [t,hv]
          · have hne : t'.1≠s:=fun h=>ht' (Fin.ext h)
            split_ifs <;> simp [t,ht'] <;> omega
        rw [hun,card_union_of_disjoint hdisj_f]
        split_ifs <;> simp [fut]
      have hcov_prev:=hcov v
      rw [hfut_rel] at hcov_prev
      have hfilt_eq : (univ.filter fun t' : Fin m=>s+1≤ t'.1∧v∈A t').card=fut v:=rfl
      rw [hfilt_eq]
      have hmono : mdegPrev v≤ ((L.filter fun e=>e.card=2∧v∈e)∩(usedE∪Mnew)).card :=
        card_le_card (inter_subset_inter_left subset_union_left)
      by_cases hvA : v∈A t
      · rw [if_pos hvA] at hcov_prev
        by_cases hact : mdegPrev v+fut v < need v
        · obtain ⟨i,_,rfl⟩:=mem_image.mp (hAf ▸ hvA)
          have hiI : i∈Iact:=mem_filter.mpr ⟨mem_univ i,hact⟩
          have hex_j : ∃ j : Fin Iact.card,emb j=i:=by
            have:=Finset.range_orderEmbOfFin Iact rfl
            have hm : i∈Set.range emb:=by rw [this];exact hiI
            exact hm
          obtain ⟨j,hj⟩:=hex_j
          obtain ⟨e,heMnew,hve⟩:=hMnew_cov j
          dsimp only [fAct] at hve;rw [hj] at hve
          have heL2v : e∈L.filter fun e=>e.card=2∧f i∈e:=by
            have heL2:=(mem_sdiff.mp (mem_filter.mp (hMnewE heMnew)).1).1
            exact mem_filter.mpr ⟨(mem_filter.mp heL2).1,(mem_filter.mp heL2).2,hve⟩
          have he_not_prev : e∉(L.filter fun e=>e.card=2∧f i∈e)∩usedE:=fun h =>
            disjoint_left.mp hMnew_disj_used heMnew (mem_inter.mp h).2
          have hsub_ins : insert e ((L.filter fun e=>e.card=2∧f i∈e)∩usedE) ⊆
              (L.filter fun e=>e.card=2∧f i∈e)∩(usedE∪Mnew) :=
            insert_subset (mem_inter.mpr ⟨heL2v,mem_union_right _ heMnew⟩)
              (inter_subset_inter_left subset_union_left)
          have hinc:=card_le_card hsub_ins
          rw [card_insert_of_notMem he_not_prev] at hinc
          change mdegPrev (f i)+1≤ _ at hinc
          change need (f i) - fut (f i)≤ _
          change need (f i) - (1+fut (f i))≤ mdegPrev (f i) at hcov_prev
          omega
        · omega
      · rw [if_neg hvA] at hcov_prev
        change need v - (0+fut v)≤ mdegPrev v at hcov_prev
        omega
private def ResEdge {N : ℕ} (cap f : Fin N→ Fin N→ ℕ) (u v : Fin N) : Prop :=
  f u v < cap u v∨0 < f v u
private def nFl {N : ℕ} (f : Fin N→ Fin N→ ℕ) (x : Fin N) : ℤ :=
  (∑ y : Fin N,(f x y : ℤ)) - (∑ y : Fin N,(f y x : ℤ))
private noncomputable def augOne {N : ℕ} (cap f : Fin N→ Fin N→ ℕ) (u v : Fin N) :
    Fin N→ Fin N→ ℕ :=
  if f u v < cap u v then
    fun a b=>if a=u∧b=v then f a b+1 else f a b
  else
    fun a b=>if a=v∧b=u then f a b - 1 else f a b
private lemma augOne_le {N : ℕ} (cap f : Fin N→ Fin N→ ℕ) (hcap : ∀ a b,f a b≤ cap a b)
    (u v : Fin N) (a b : Fin N) : augOne cap f u v a b≤ cap a b:=by
  dsimp only [augOne]
  by_cases hlt : f u v < cap u v
  · rw [if_pos hlt];split_ifs with h2
    · rcases h2 with ⟨rfl,rfl⟩;omega
    · exact hcap a b
  · rw [if_neg hlt];split_ifs
    · have:=hcap a b;omega
    · exact hcap a b
private lemma augOne_eq_other {N : ℕ} (cap f : Fin N→ Fin N→ ℕ) (u v a b : Fin N)
    (h1 : ¬ (a=u∧b=v)) (h2 : ¬ (a=v∧b=u)) :
    augOne cap f u v a b=f a b:=by
  dsimp only [augOne]
  by_cases hlt : f u v < cap u v
  · rw [if_pos hlt];rw [if_neg h1]
  · rw [if_neg hlt];rw [if_neg h2]
private lemma augOne_netFlow {N : ℕ} (cap f : Fin N→ Fin N→ ℕ)
    (u v : Fin N) (huv : ResEdge cap f u v) (x : Fin N) :
    nFl (augOne cap f u v) x =
      nFl f x+(if x=u then (1 : ℤ) else 0) - (if x=v then (1 : ℤ) else 0):=by
  dsimp only [augOne,nFl]
  by_cases hlt : f u v < cap u v
  · rw [if_pos hlt]
    have hsum1 : ∑ y : Fin N,((if x=u∧y=v then f x y+1 else f x y : ℕ) : ℤ) =
        (∑ y : Fin N,(f x y : ℤ))+(if x=u then 1 else 0):=by
      have h1 : ∀ y : Fin N,((if x=u∧y=v then f x y+1 else f x y : ℕ) : ℤ) =
          (f x y : ℤ)+(if x=u∧y=v then 1 else 0):=fun y=>by
        split_ifs <;> push_cast <;> omega
      rw [sum_congr rfl fun y _=>h1 y,sum_add_distrib]
      congr 1;by_cases hxu : x=u
      · subst hxu;simp
      · simp [hxu]
    have hsum2 : ∑ y : Fin N,((if y=u∧x=v then f y x+1 else f y x : ℕ) : ℤ) =
        (∑ y : Fin N,(f y x : ℤ))+(if x=v then 1 else 0):=by
      have h1 : ∀ y : Fin N,((if y=u∧x=v then f y x+1 else f y x : ℕ) : ℤ) =
          (f y x : ℤ)+(if y=u∧x=v then 1 else 0):=fun y=>by
        split_ifs <;> push_cast <;> omega
      rw [sum_congr rfl fun y _=>h1 y,sum_add_distrib]
      congr 1;by_cases hxv : x=v
      · subst hxv;simp
      · simp [hxv]
    rw [hsum1,hsum2];ring
  · rw [if_neg hlt]
    have hpos : 0 < f v u:=huv.resolve_left hlt
    have hsum1 : ∑ y : Fin N,((if x=v∧y=u then f x y - 1 else f x y : ℕ) : ℤ) =
        (∑ y : Fin N,(f x y : ℤ)) - (if x=v then 1 else 0):=by
      have h1 : ∀ y : Fin N,((if x=v∧y=u then f x y - 1 else f x y : ℕ) : ℤ) =
          (f x y : ℤ) - (if x=v∧y=u then 1 else 0):=fun y=>by
        split_ifs with h
        · rcases h with ⟨rfl,rfl⟩;omega
        · omega
      rw [sum_congr rfl fun y _=>h1 y,sum_sub_distrib]
      congr 1;by_cases hxv : x=v
      · subst hxv;simp
      · simp [hxv]
    have hsum2 : ∑ y : Fin N,((if y=v∧x=u then f y x - 1 else f y x : ℕ) : ℤ) =
        (∑ y : Fin N,(f y x : ℤ)) - (if x=u then 1 else 0):=by
      have h1 : ∀ y : Fin N,((if y=v∧x=u then f y x - 1 else f y x : ℕ) : ℤ) =
          (f y x : ℤ) - (if y=v∧x=u then 1 else 0):=fun y=>by
        split_ifs with h
        · rcases h with ⟨rfl,rfl⟩;omega
        · omega
      rw [sum_congr rfl fun y _=>h1 y,sum_sub_distrib]
      congr 1;by_cases hxu : x=u
      · subst hxu;simp
      · simp [hxu]
    rw [hsum1,hsum2];ring
private noncomputable def augPath {N : ℕ} (cap f : Fin N→ Fin N→ ℕ) :
    List (Fin N)→ (Fin N→ Fin N→ ℕ)
  | []=>f
  | [_]=>f
  | u :: v :: rest=>augPath cap (augOne cap f u v) (v :: rest)
private def IRP {N : ℕ} (cap f : Fin N→ Fin N→ ℕ) : List (Fin N)→ Prop
  | []=>False
  | [_]=>True
  | u :: v :: rest=>ResEdge cap f u v∧IRP cap f (v :: rest)
private lemma isResPath_augOne_tail {N : ℕ} (cap f : Fin N→ Fin N→ ℕ)
    (u v : Fin N) (rest : List (Fin N)) (hnd : (u :: v :: rest).Nodup)
    (hp : IRP cap f (v :: rest)) :
    IRP cap (augOne cap f u v) (v :: rest):=by
  have hu_notin : u∉v :: rest:=(List.nodup_cons.mp hnd).1
  suffices h : ∀ (l : List (Fin N)),u∉l→ IRP cap f l→ IRP cap (augOne cap f u v) l from
    h (v :: rest) hu_notin hp
  intro l
  induction l with
  | nil=>intro _ h;exact h
  | cons a t ih =>
    cases t with
    | nil=>intro _ _;trivial
    | cons b t' =>
      intro hnu ⟨hab,hrest⟩
      have hau : a≠u:=fun h=>hnu (h ▸ List.mem_cons_self)
      have hbu : b≠u:=fun h=>hnu (List.mem_cons_of_mem _ (h ▸ List.mem_cons_self))
      have hab' : ResEdge cap (augOne cap f u v) a b:=by
        dsimp only [ResEdge] at hab ⊢
        rw [augOne_eq_other cap f u v a b (fun h=>hau h.1) (fun h=>hbu h.2),
            augOne_eq_other cap f u v b a (fun h=>hbu h.1) (fun h=>hau h.2)]
        exact hab
      exact ⟨hab',ih (fun h=>hnu (List.mem_cons_of_mem _ h)) hrest⟩
private lemma augPath_spec {N : ℕ} (cap : Fin N→ Fin N→ ℕ) :
    ∀ (p : List (Fin N)) (f : Fin N→ Fin N→ ℕ) (a b : Fin N),
      (∀ x y,f x y≤ cap x y) →
      p.Nodup→ IRP cap f p→ p.head?=some a→ p.getLast?=some b →
      (∀ x y,augPath cap f p x y≤ cap x y)∧
      ∀ x : Fin N,nFl (augPath cap f p) x =
        nFl f x+(if x=a then (1 : ℤ) else 0) - (if x=b then (1 : ℤ) else 0):=by
  intro p
  induction p with
  | nil=>intro _ _ _ _ _ hp;cases hp
  | cons u t ih =>
    cases t with
    | nil =>
      intro f a b hcap _ _ hhd hlt
      simp only [List.head?_cons,Option.some.injEq] at hhd
      simp only [List.getLast?_singleton,Option.some.injEq] at hlt
      subst hhd;subst hlt
      exact ⟨hcap,fun x=>by dsimp only [augPath];ring⟩
    | cons v rest =>
      intro f a b hcap hnd ⟨huv,hrest⟩ hhd hlt
      simp only [List.head?_cons,Option.some.injEq] at hhd
      subst hhd
      have hlt' : (v :: rest).getLast?=some b:=by simpa [List.getLast?_cons_cons] using hlt
      have hcap1:=augOne_le cap f hcap u v
      have hnd1 : (v :: rest).Nodup:=(List.nodup_cons.mp hnd).2
      have hrest1:=isResPath_augOne_tail cap f u v rest hnd hrest
      obtain ⟨hcap2,hnet2⟩:=ih (augOne cap f u v) v b hcap1 hnd1 hrest1 rfl hlt'
      refine ⟨hcap2,fun x=>?_⟩
      dsimp only [augPath];rw [hnet2 x,augOne_netFlow cap f u v huv x];ring
private lemma exists_nodup_resPath {N : ℕ} (cap f : Fin N→ Fin N→ ℕ) (a b : Fin N)
    (hex : ∃ p : List (Fin N),IRP cap f p∧p.head?=some a∧p.getLast?=some b) :
    ∃ p : List (Fin N),p.Nodup∧IRP cap f p∧p.head?=some a∧p.getLast?=some b:=by
  have hexn : ∃ n : ℕ,∃ p : List (Fin N),p.length=n∧IRP cap f p∧
      p.head?=some a∧p.getLast?=some b :=
    let ⟨p,hp⟩:=hex;⟨p.length,p,rfl,hp⟩
  obtain ⟨p,hlen,hres,hhd,hlt⟩:=Nat.find_spec hexn
  refine ⟨p,?_,hres,hhd,hlt⟩
  by_contra hdup
  have hsplit : ∃ (l₁ l₂ l₃ : List (Fin N)) (x : Fin N),p=l₁ ++ x :: l₂ ++ x :: l₃:=by
    clear hlen hres hhd hlt hex hexn
    induction p with
    | nil=>exact absurd List.nodup_nil hdup
    | cons y ys ih =>
      rw [List.nodup_cons] at hdup;push Not at hdup
      by_cases hy : y∈ys
      · obtain ⟨l₂,l₃,rfl⟩:=List.append_of_mem hy;exact ⟨[],l₂,l₃,y,rfl⟩
      · obtain ⟨l₁,l₂,l₃,x,rfl⟩:=ih (hdup hy);exact ⟨y :: l₁,l₂,l₃,x,rfl⟩
  obtain ⟨l₁,l₂,l₃,x,rfl⟩:=hsplit
  let p':=l₁ ++ x :: l₃
  have hlen_lt : p'.length < (l₁ ++ x :: l₂ ++ x :: l₃).length:=by
    simp only [p',List.length_append,List.length_cons];omega
  have hres_app : ∀ (u v : List (Fin N)) (z : Fin N),
      IRP cap f (u ++ z :: v)→ IRP cap f (u ++ [z])∧IRP cap f (z :: v):=by
    intro u
    induction u with
    | nil=>intro v z h;exact ⟨trivial,h⟩
    | cons w ws ih =>
      intro v z h
      cases ws with
      | nil=>rcases h with ⟨hwz,hzv⟩;exact ⟨⟨hwz,trivial⟩,hzv⟩
      | cons w2 ws2 =>
        rcases h with ⟨hww2,hrest⟩
        obtain ⟨h1,h2⟩:=ih v z hrest;exact ⟨⟨hww2,h1⟩,h2⟩
  have hres_join : ∀ (u v : List (Fin N)) (z : Fin N),
      IRP cap f (u ++ [z])→ IRP cap f (z :: v)→ IRP cap f (u ++ z :: v):=by
    intro u
    induction u with
    | nil=>intro v z _ h;exact h
    | cons w ws ih =>
      intro v z h1 h2
      cases ws with
      | nil=>rcases h1 with ⟨hwz,_⟩;exact ⟨hwz,h2⟩
      | cons w2 ws2=>rcases h1 with ⟨hww2,h1'⟩;exact ⟨hww2,ih v z h1' h2⟩
  have h12:=hres_app l₁ (l₂ ++ x :: l₃) x (by simpa [List.append_assoc] using hres)
  have h3:=(hres_app (x :: l₂) l₃ x (by simpa [List.append_assoc] using h12.2)).2
  have hres' : IRP cap f p':=hres_join l₁ l₃ x h12.1 h3
  have hhd' : p'.head?=some a:=by
    cases l₁ with
    | nil=>simp only [p',List.nil_append,List.head?_cons] at hhd ⊢;exact hhd
    | cons w ws=>simp only [p',List.cons_append,List.head?_cons] at hhd ⊢;exact hhd
  have hlt' : p'.getLast?=some b:=by
    have hne1 : (x :: l₃)≠[]:=List.cons_ne_nil _ _
    have h1 : (l₁ ++ x :: l₂ ++ x :: l₃).getLast?=(x :: l₃).getLast?:=by
      rw [show l₁ ++ x :: l₂ ++ x :: l₃=(l₁ ++ x :: l₂) ++ x :: l₃ by simp [List.append_assoc],
          List.getLast?_append_of_ne_nil _ hne1]
    rw [List.getLast?_append_of_ne_nil _ hne1,← h1,hlt]
  have hmin:=Nat.find_min' hexn ⟨p',rfl,hres',hhd',hlt'⟩
  omega
private lemma ffFC {N : ℕ} (cap : Fin N→ Fin N→ ℕ)
    (src sink : Fin N) (hne : src≠sink) (T : ℕ) :
    (∃ f : Fin N→ Fin N→ ℕ,
      (∀ u v,f u v≤ cap u v)∧
      (∀ x,x≠src→ x≠sink→ nFl f x=0)∧
      (T : ℤ)≤ nFl f src)∨
    (∃ S : Finset (Fin N),src∈S∧sink∉S∧
      ∑ u∈S,∑ v∈univ \ S,cap u v < T):=by
  let Valid (f : Fin N→ Fin N→ ℕ) : Prop :=
    (∀ u v,f u v≤ cap u v)∧(∀ x,x≠src→ x≠sink→ nFl f x=0)
  let M : ℕ:=∑ y : Fin N,cap src y
  have hval_le : ∀ f,Valid f→ nFl f src≤ (M : ℤ):=fun f ⟨hcap,_⟩=>by
    have h1 : ∑ y : Fin N,(f src y : ℤ)≤ ∑ y : Fin N,(cap src y : ℤ) :=
      sum_le_sum fun y _=>Int.ofNat_le.mpr (hcap src y)
    have h2 : (0 : ℤ)≤ ∑ y : Fin N,(f y src : ℤ):=sum_nonneg fun y _=>Int.natCast_nonneg _
    dsimp only [nFl,M];push_cast;omega
  have h0 : Valid (fun _ _=>0) :=
    ⟨fun _ _=>Nat.zero_le _,fun _ _ _=>by simp [nFl]⟩
  have hdef_ex : ∃ d : ℕ,∃ f,Valid f∧(M : ℤ) - nFl f src=(d : ℤ) :=
    ⟨M,fun _ _=>0,h0,by simp [nFl]⟩
  obtain ⟨f,hVf,hf_min⟩:=Nat.find_spec hdef_ex
  by_cases hreach : ∃ p : List (Fin N),IRP cap f p∧p.head?=some src∧p.getLast?=some sink
  · exfalso
    obtain ⟨p,hnd,hres,hhd,hlt⟩:=exists_nodup_resPath cap f src sink hreach
    obtain ⟨hcap',hnet'⟩:=augPath_spec cap p f src sink hVf.1 hnd hres hhd hlt
    have hVf' : Valid (augPath cap f p):=⟨hcap',fun x hxs hxt=>by
      rw [hnet' x,if_neg hxs,if_neg hxt,hVf.2 x hxs hxt];ring⟩
    have hsrc' : nFl (augPath cap f p) src=nFl f src+1:=by
      rw [hnet' src,if_pos rfl,if_neg hne];ring
    have hleM:=hval_le _ hVf'
    have hd'_eq : (M : ℤ) - nFl (augPath cap f p) src=((Nat.find hdef_ex - 1 : ℕ) : ℤ):=by
      have hpos : 1≤ Nat.find hdef_ex:=by omega
      omega
    have hmin:=Nat.find_min' hdef_ex ⟨augPath cap f p,hVf',hd'_eq⟩
    omega
  · let S : Finset (Fin N):=univ.filter fun x =>
      ∃ p : List (Fin N),IRP cap f p∧p.head?=some src∧p.getLast?=some x
    have hsrcS : src∈S:=mem_filter.mpr ⟨mem_univ _,[src],trivial,rfl,rfl⟩
    have hsinkS : sink∉S:=fun hs=>hreach (mem_filter.mp hs).2
    have hcut_eq : ∀ u∈S,∀ v∈univ \ S,f u v=cap u v∧f v u=0:=fun u hu v hv=>by
      have hv_not : v∉S:=(mem_sdiff.mp hv).2
      have hno : ¬ ResEdge cap f u v:=fun huv=>by
        obtain ⟨p,hres,hhd,hlt⟩:=(mem_filter.mp hu).2
        have hres_ext : ∀ (l : List (Fin N)),IRP cap f l→ l.getLast?=some u →
            IRP cap f (l ++ [v]):=by
          intro l
          induction l with
          | nil=>intro h;cases h
          | cons a t ih =>
            cases t with
            | nil =>
              intro _ hl;simp only [List.getLast?_singleton,Option.some.injEq] at hl
              subst hl;exact ⟨huv,trivial⟩
            | cons b t' =>
              intro ⟨hab,ht⟩ hl
              exact ⟨hab,ih ht (by simpa [List.getLast?_cons_cons] using hl)⟩
        have hhd_ext : (p ++ [v]).head?=some src:=by
          cases p with
          | nil=>cases hres
          | cons a t=>simpa using hhd
        have hlt_ext : (p ++ [v]).getLast?=some v:=by
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)];rfl
        exact hv_not (mem_filter.mpr ⟨mem_univ _,p ++ [v],hres_ext p hres hlt,hhd_ext,hlt_ext⟩)
      dsimp only [ResEdge] at hno;push Not at hno
      have hle:=hVf.1 u v;omega
    have hsum_lhs : ∑ x∈S,nFl f x=nFl f src:=by
      rw [← add_sum_erase S (nFl f) hsrcS]
      have h0s : ∑ x∈S.erase src,nFl f x=0 :=
        sum_eq_zero fun x hx=>hVf.2 x (mem_erase.mp hx).1 (fun h=>hsinkS (h ▸ (mem_erase.mp hx).2))
      rw [h0s,add_zero]
    have hsum_rhs : ∑ x∈S,nFl f x =
        ∑ u∈S,∑ v∈univ \ S,(cap u v : ℤ):=by
      have h1 : ∑ x∈S,nFl f x =
          (∑ x∈S,∑ y∈S,(f x y : ℤ)+∑ x∈S,∑ y∈univ \ S,(f x y : ℤ)) -
          (∑ x∈S,∑ y∈S,(f y x : ℤ)+∑ x∈S,∑ y∈univ \ S,(f y x : ℤ)):=by
        dsimp only [nFl];rw [sum_sub_distrib];congr 1
        · rw [← sum_add_distrib];refine sum_congr rfl fun x _=>?_
          rw [← sum_union disjoint_sdiff,union_sdiff_of_subset (subset_univ S)]
        · rw [← sum_add_distrib];refine sum_congr rfl fun x _=>?_
          rw [← sum_union disjoint_sdiff,union_sdiff_of_subset (subset_univ S)]
      have hswap : ∑ x∈S,∑ y∈S,(f y x : ℤ)=∑ x∈S,∑ y∈S,(f x y : ℤ):=sum_comm
      rw [h1,hswap]
      have hzero : ∑ x∈S,∑ y∈univ \ S,(f y x : ℤ)=0 :=
        sum_eq_zero fun x hx=>sum_eq_zero fun y hy=>by rw [(hcut_eq x hx y hy).2];rfl
      have hcap_s : ∑ x∈S,∑ y∈univ \ S,(f x y : ℤ) =
          ∑ x∈S,∑ y∈univ \ S,(cap x y : ℤ) :=
        sum_congr rfl fun x hx=>sum_congr rfl fun y hy=>by rw [(hcut_eq x hx y hy).1]
      rw [hzero,hcap_s];ring
    by_cases hT : (T : ℤ)≤ nFl f src
    · exact Or.inl ⟨f,hVf.1,hVf.2,hT⟩
    · refine Or.inr ⟨S,hsrcS,hsinkS,?_⟩
      have hcast : ((∑ u∈S,∑ v∈univ \ S,cap u v : ℕ) : ℤ)=nFl f src:=by
        push_cast;rw [← hsum_rhs,hsum_lhs]
      omega
private def cumCap {m : ℕ} (evenFree : Fin m→ ℕ) (c : Fin m) (b : ℕ) : ℕ :=
  b+if 0 < evenFree c∧evenFree c≤ b then 1 else 0
private def sinkCap {m : ℕ} (evenFree : Fin m→ ℕ) (c : Fin m) (k : Fin 13) : ℕ :=
  if 0 < evenFree c∧k.1+1=evenFree c then 2 else 1
private lemma sSCe {m : ℕ} (evenFree : Fin m→ ℕ) (c : Fin m) (b : ℕ) (hb : b≤ 13) :
    ∑ k∈univ.filter (fun k : Fin 13=>k.1 < b),sinkCap evenFree c k=cumCap evenFree c b:=by
  let F:=univ.filter fun k : Fin 13=>k.1 < b
  have hFcard : F.card=b:=by
    rw [← card_image_of_injective _ Fin.val_injective]
    have heq : F.image Fin.val=range b:=by
      ext n;simp only [F,mem_image,mem_filter,mem_univ,true_and,mem_range]
      exact ⟨fun ⟨k,hk,hkn⟩=>by omega,fun hn=>⟨⟨n,by omega⟩,hn,rfl⟩⟩
    rw [heq,card_range]
  have h1 : ∀ k∈F,sinkCap evenFree c k=1+if 0 < evenFree c∧k.1+1=evenFree c then 1 else 0:=fun k _=>by
    dsimp only [sinkCap];split_ifs <;> omega
  rw [sum_congr rfl h1,sum_add_distrib,sum_const,smul_eq_mul,mul_one,hFcard]
  dsimp only [cumCap];congr 1
  by_cases h : 0 < evenFree c∧evenFree c≤ b
  · rw [if_pos h]
    let k0 : Fin 13:=⟨evenFree c - 1,by omega⟩
    have hk0F : k0∈F:=mem_filter.mpr ⟨mem_univ _,by dsimp only [k0];omega⟩
    rw [← add_sum_erase F _ hk0F]
    have h0 : ∑ k∈F.erase k0,(if 0 < evenFree c∧k.1+1=evenFree c then 1 else 0)=0 :=
      sum_eq_zero fun k hk=>by
        rw [if_neg];rintro ⟨_,heq⟩
        exact (mem_erase.mp hk).1 (Fin.ext (by dsimp only [k0];omega))
    rw [h0,add_zero,if_pos ⟨h.1,by dsimp only [k0];omega⟩]
  · rw [if_neg h]
    exact sum_eq_zero fun k hk=>by
      have hkb : k.1 < b:=(mem_filter.mp hk).2
      rw [if_neg];rintro ⟨hpos,heq⟩;exact h ⟨hpos,by omega⟩
set_option maxHeartbeats 800000 in
private lemma eSSPS {m : ℕ} (need : Fin 13→ ℕ)
    (forb : Fin 13→ Finset (Fin m))
    (pairG : Fin 13→ Finset (Fin m))
    (sc : Fin 13→ Fin m→ ℕ)
    (evenFree : Fin m→ ℕ)
    (hcut : ∀ b : Fin m→ ℕ,(∀ c,b c≤ 13) →
      ∑ v : Fin 13,(need v -
        ((univ.filter fun c : Fin m=>c∉pairG v∧c∉forb v∧b c < min 13 (sc v c)).card +
         min 1 (univ.filter fun c : Fin m=>c∈pairG v∧c∉forb v∧b c < min 13 (sc v c)).card)) ≤
      ∑ c : Fin m,cumCap evenFree c (b c)) :
    ∃ Sch : Fin 13→ Finset (Fin m),
      (∀ v : Fin 13,(Sch v).card=need v)∧
      (∀ v : Fin 13,Disjoint (Sch v) (forb v))∧
      (∀ v : Fin 13,(Sch v∩pairG v).card≤ 1)∧
      (∀ c : Fin m,∀ b : ℕ,
        ((univ.filter fun v : Fin 13=>c∈Sch v).filter fun v=>sc v c≤ b).card ≤
          cumCap evenFree c b):=by
  let N:=28+13*m
  let src : Fin N:=⟨0,by omega⟩
  let sink : Fin N:=⟨1,by omega⟩
  let vNode (v : Fin 13) : Fin N:=⟨2+v.1,by omega⟩
  let gNode (v : Fin 13) : Fin N:=⟨15+v.1,by omega⟩
  let cNode (c : Fin m) (k : Fin 13) : Fin N:=⟨28+13*c.1+k.1,by
    have:=c.2;have:=k.2;dsimp only [N];nlinarith⟩
  let T : ℕ:=∑ v : Fin 13,need v
  let cap' : Fin N→ Fin N→ ℕ:=fun x y =>
    if h0 : x.1=0∧2≤ y.1∧y.1 < 15 then
      need ⟨y.1 - 2,by have:=h0.2.2;omega⟩
    else if hvg : 2≤ x.1∧x.1 < 15∧y.1=x.1+13 then
      1
    else if h1 : 2≤ x.1∧x.1 < 15∧28≤ y.1 then
      let v : Fin 13:=⟨x.1 - 2,by omega⟩
      let c : Fin m:=⟨(y.1 - 28) / 13,by
        have hy:=y.2;have hy28:=h1.2.2;dsimp only [N] at hy
        exact Nat.div_lt_of_lt_mul (by omega)⟩
      let k : ℕ:=(y.1 - 28) % 13
      if c∉pairG v∧c∉forb v∧1≤ sc v c∧k+1=min 13 (sc v c) then 1 else 0
    else if h2 : 15≤ x.1∧x.1 < 28∧28≤ y.1 then
      let v : Fin 13:=⟨x.1 - 15,by omega⟩
      let c : Fin m:=⟨(y.1 - 28) / 13,by
        have hy:=y.2;have hy28:=h2.2.2;dsimp only [N] at hy
        exact Nat.div_lt_of_lt_mul (by omega)⟩
      let k : ℕ:=(y.1 - 28) % 13
      if c∈pairG v∧c∉forb v∧1≤ sc v c∧k+1=min 13 (sc v c) then 1 else 0
    else if 28≤ x.1∧28≤ y.1∧(x.1 - 28) / 13=(y.1 - 28) / 13∧x.1=y.1+1 then
      T+1
    else if hcs : 28≤ x.1∧y.1=1 then
      let c : Fin m:=⟨(x.1 - 28) / 13,by
        have hx:=x.2;have hx28:=hcs.1;dsimp only [N] at hx
        exact Nat.div_lt_of_lt_mul (by omega)⟩
      let k : Fin 13:=⟨(x.1 - 28) % 13,Nat.mod_lt _ (by omega)⟩
      sinkCap evenFree c k
    else 0
  have hcap_src_v : ∀ v : Fin 13,cap' src (vNode v)=need v:=fun v=>by
    dsimp only [cap',src,vNode];rw [dif_pos (by omega)];congr 1;apply Fin.ext;simp
  have hcap_src_other : ∀ y : Fin N,(∀ v : Fin 13,y≠vNode v)→ cap' src y=0:=fun y hy=>by
    dsimp only [cap',src]
    by_cases h0 : 0=0∧2≤ y.1∧y.1 < 15
    · exfalso;exact hy ⟨y.1 - 2,by omega⟩ (Fin.ext (by dsimp only [vNode];omega))
    · rw [dif_neg h0,dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),if_neg (by omega),dif_neg (by omega)]
  have hcap_vg : ∀ v : Fin 13,cap' (vNode v) (gNode v)=1:=fun v=>by
    dsimp only [cap',vNode,gNode];rw [dif_neg (by omega),dif_pos (by omega)]
  have hcap_vc : ∀ (v : Fin 13) (c : Fin m) (k : Fin 13),
      cap' (vNode v) (cNode c k) =
        if c∉pairG v∧c∉forb v∧1≤ sc v c∧k.1+1=min 13 (sc v c) then 1 else 0:=by
    intro v c k
    dsimp only [cap',vNode,cNode]
    rw [dif_neg (by omega),dif_neg (by omega),dif_pos (by omega)]
    have hdiv : (28+13*c.1+k.1 - 28) / 13=c.1:=by
      have : 28+13*c.1+k.1 - 28=k.1+13*c.1:=by omega
      rw [this,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt k.2,zero_add]
    have hmod : (28+13*c.1+k.1 - 28) % 13=k.1:=by
      have : 28+13*c.1+k.1 - 28=k.1+13*c.1:=by omega
      rw [this,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt k.2]
    have hv_eq : (⟨2+v.1 - 2,by omega⟩ : Fin 13)=v:=Fin.ext (by simp)
    have hc_eq : (⟨(28+13*c.1+k.1 - 28) / 13,by
      have hc2:=c.2;have hk2:=k.2;exact Nat.div_lt_of_lt_mul (by omega)⟩ : Fin m)=c:=Fin.ext hdiv
    simp only [hv_eq,hc_eq,hmod]
  have hcap_gc : ∀ (v : Fin 13) (c : Fin m) (k : Fin 13),
      cap' (gNode v) (cNode c k) =
        if c∈pairG v∧c∉forb v∧1≤ sc v c∧k.1+1=min 13 (sc v c) then 1 else 0:=by
    intro v c k
    dsimp only [cap',gNode,cNode]
    rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_pos (by omega)]
    have hdiv : (28+13*c.1+k.1 - 28) / 13=c.1:=by
      have : 28+13*c.1+k.1 - 28=k.1+13*c.1:=by omega
      rw [this,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt k.2,zero_add]
    have hmod : (28+13*c.1+k.1 - 28) % 13=k.1:=by
      have : 28+13*c.1+k.1 - 28=k.1+13*c.1:=by omega
      rw [this,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt k.2]
    have hv_eq : (⟨15+v.1 - 15,by omega⟩ : Fin 13)=v:=Fin.ext (by simp)
    have hc_eq : (⟨(28+13*c.1+k.1 - 28) / 13,by
      have hc2:=c.2;have hk2:=k.2;exact Nat.div_lt_of_lt_mul (by omega)⟩ : Fin m)=c:=Fin.ext hdiv
    simp only [hv_eq,hc_eq,hmod]
  have hcap_chain : ∀ (c : Fin m) (k : ℕ) (hk : k+1 < 13),
      cap' (cNode c ⟨k+1,hk⟩) (cNode c ⟨k,by omega⟩)=T+1:=fun c k hk=>by
    dsimp only [cap',cNode]
    rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),if_pos]
    have h1 : (28+13*c.1+(k+1) - 28) / 13=c.1:=by
      have : 28+13*c.1+(k+1) - 28=(k+1)+13*c.1:=by omega
      rw [this,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hk,zero_add]
    have h2 : (28+13*c.1+k - 28) / 13=c.1:=by
      have : 28+13*c.1+k - 28=k+13*c.1:=by omega
      rw [this,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt (by omega),zero_add]
    exact ⟨by omega,by omega,h1.trans h2.symm,by omega⟩
  have hcap_csink : ∀ (c : Fin m) (k : Fin 13),cap' (cNode c k) sink=sinkCap evenFree c k:=fun c k=>by
    dsimp only [cap',cNode,sink]
    rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),if_neg (by omega),dif_pos (by omega)]
    have hdiv : (28+13*c.1+k.1 - 28) / 13=c.1:=by
      have : 28+13*c.1+k.1 - 28=k.1+13*c.1:=by omega
      rw [this,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt k.2,zero_add]
    have hmod : (28+13*c.1+k.1 - 28) % 13=k.1:=by
      have : 28+13*c.1+k.1 - 28=k.1+13*c.1:=by omega
      rw [this,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt k.2]
    have hc_eq : (⟨(28+13*c.1+k.1 - 28) / 13,by
      have hc2:=c.2;have hk2:=k.2;exact Nat.div_lt_of_lt_mul (by omega)⟩ : Fin m)=c:=Fin.ext hdiv
    have hk_eq : (⟨(28+13*c.1+k.1 - 28) % 13,Nat.mod_lt _ (by omega)⟩ : Fin 13)=k:=Fin.ext hmod
    simp only [hc_eq,hk_eq]
  have hvNode_inj : Function.Injective vNode:=fun a b h=>Fin.ext (by
    have:=congrArg Fin.val h;dsimp only [vNode] at this;omega)
  have hgNode_inj : Function.Injective gNode:=fun a b h=>Fin.ext (by
    have:=congrArg Fin.val h;dsimp only [gNode] at this;omega)
  have hcNode_inj : ∀ c1 k1 c2 k2,cNode c1 k1=cNode c2 k2→ c1=c2∧k1=k2:=fun c1 k1 c2 k2 h=>by
    have hv:=congrArg Fin.val h;dsimp only [cNode] at hv
    have h1 : 13*c1.1+k1.1=13*c2.1+k2.1:=by omega
    have hc : c1.1=c2.1:=by
      have:=congrArg (· / 13) h1
      rw [show 13*c1.1+k1.1=k1.1+13*c1.1 by omega,
          show 13*c2.1+k2.1=k2.1+13*c2.1 by omega,
          Nat.add_mul_div_left _ _ (by omega),Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt k1.2,Nat.div_eq_of_lt k2.2] at this;omega
    exact ⟨Fin.ext hc,Fin.ext (by omega)⟩
  have hne_ss : src≠sink:=fun h=>by have:=congrArg Fin.val h;dsimp only [src,sink] at this;omega
  rcases ffFC cap' src sink hne_ss T with ⟨f,hf_cap,hf_cons,hf_val⟩ | ⟨S,hsrcS,hsinkS,hcut_lt⟩
  ·
    have hsum_src : ∑ y : Fin N,cap' src y=T:=by
      let Vset : Finset (Fin N):=univ.image vNode
      rw [← sum_subset (subset_univ Vset) (fun y _ hy=>hcap_src_other y fun v hv=>hy (mem_image.mpr ⟨v,mem_univ v,hv.symm⟩))]
      rw [sum_image (fun a _ b _ h=>hvNode_inj h)]
      exact sum_congr rfl fun v _=>hcap_src_v v
    have hsrc_f : ∀ v : Fin 13,f src (vNode v)=need v:=fun v=>by
      have h1 : ∑ y : Fin N,f src y≤ T:=(sum_le_sum fun y _=>hf_cap src y).trans hsum_src.le
      have h2 : (T : ℤ)≤ ∑ y : Fin N,(f src y : ℤ):=by
        have h3 : (0 : ℤ)≤ ∑ y : Fin N,(f y src : ℤ):=sum_nonneg fun y _=>Int.natCast_nonneg _
        dsimp only [nFl] at hf_val;omega
      have hsum_eq : ∑ y : Fin N,f src y=∑ y : Fin N,cap' src y:=by
        have h2' : T≤ ∑ y : Fin N,f src y:=by exact_mod_cast h2
        omega
      by_contra hne
      have hlt : f src (vNode v) < cap' src (vNode v):=by
        have:=hf_cap src (vNode v);rw [hcap_src_v v] at this ⊢;omega
      have hstrict : ∑ y : Fin N,f src y < ∑ y : Fin N,cap' src y :=
        sum_lt_sum (fun y _=>hf_cap src y) ⟨vNode v,mem_univ _,hlt⟩
      omega
    have hvin_zero : ∀ v : Fin 13,∀ x : Fin N,x≠src→ f x (vNode v)=0:=fun v x hxs=>by
      have hc0 : cap' x (vNode v)=0:=by
        dsimp only [cap',vNode];split_ifs with h1 h2 h3 h4 h5 h6
        · exfalso;exact hxs (Fin.ext h1.1)
        all_goals omega
      have:=hf_cap x (vNode v);omega
    have hgin_zero : ∀ v : Fin 13,∀ x : Fin N,x≠vNode v→ f x (gNode v)=0:=fun v x hxv=>by
      have hc0 : cap' x (gNode v)=0:=by
        dsimp only [cap',gNode];split_ifs with h1 h2 h3 h4 h5 h6
        · omega
        · exfalso;exact hxv (Fin.ext (by dsimp only [vNode];omega))
        all_goals omega
      have:=hf_cap x (gNode v);omega
    have hvout_zero : ∀ v : Fin 13,∀ y : Fin N,y≠gNode v→ y.1 < 28→ f (vNode v) y=0:=fun v y hyg hy=>by
      have hc0 : cap' (vNode v) y=0:=by
        dsimp only [cap',vNode];split_ifs with h1 h2 h3 h4 h5 h6
        · omega
        · exfalso;exact hyg (Fin.ext (by dsimp only [gNode];omega))
        all_goals omega
      have:=hf_cap (vNode v) y;omega
    have hgout_zero : ∀ v : Fin 13,∀ y : Fin N,y.1 < 28→ f (gNode v) y=0:=fun v y hy=>by
      have hc0 : cap' (gNode v) y=0:=by dsimp only [cap',gNode];split_ifs <;> omega
      have:=hf_cap (gNode v) y;omega
    let SchV (v : Fin 13) : Finset (Fin m) :=
      univ.filter fun c : Fin m=>∃ k : Fin 13,f (vNode v) (cNode c k)=1
    let SchG (v : Fin 13) : Finset (Fin m) :=
      univ.filter fun c : Fin m=>∃ k : Fin 13,f (gNode v) (cNode c k)=1
    let Sch (v : Fin 13) : Finset (Fin m):=SchV v∪SchG v
    have hf_vc_le1 : ∀ v c k,f (vNode v) (cNode c k)≤ 1:=fun v c k=>by
      have:=hf_cap (vNode v) (cNode c k);rw [hcap_vc] at this;split_ifs at this <;> omega
    have hf_gc_le1 : ∀ v c k,f (gNode v) (cNode c k)≤ 1:=fun v c k=>by
      have:=hf_cap (gNode v) (cNode c k);rw [hcap_gc] at this;split_ifs at this <;> omega
    have hf_vc_uniq : ∀ v c k,f (vNode v) (cNode c k)=1 →
        c∉pairG v∧c∉forb v∧1≤ sc v c∧k.1+1=min 13 (sc v c):=fun v c k h1=>by
      have:=hf_cap (vNode v) (cNode c k);rw [hcap_vc] at this;split_ifs at this with hc
      · exact hc
      · omega
    have hf_gc_uniq : ∀ v c k,f (gNode v) (cNode c k)=1 →
        c∈pairG v∧c∉forb v∧1≤ sc v c∧k.1+1=min 13 (sc v c):=fun v c k h1=>by
      have:=hf_cap (gNode v) (cNode c k);rw [hcap_gc] at this;split_ifs at this with hc
      · exact hc
      · omega
    have hdisj_VG : ∀ v,Disjoint (SchV v) (SchG v):=fun v=>disjoint_left.mpr fun c h1 h2=>by
      obtain ⟨k1,hk1⟩:=(mem_filter.mp h1).2
      obtain ⟨k2,hk2⟩:=(mem_filter.mp h2).2
      exact (hf_vc_uniq v c k1 hk1).1 (hf_gc_uniq v c k2 hk2).1
    have hSch_disj : ∀ v,Disjoint (Sch v) (forb v):=fun v=>disjoint_left.mpr fun c hc=>by
      rcases mem_union.mp hc with h1 | h2
      · obtain ⟨k,hk⟩:=(mem_filter.mp h1).2;exact (hf_vc_uniq v c k hk).2.1
      · obtain ⟨k,hk⟩:=(mem_filter.mp h2).2;exact (hf_gc_uniq v c k hk).2.1
    have hSch_inter_pair : ∀ v,Sch v∩pairG v=SchG v:=fun v=>by
      ext c;simp only [Sch,mem_inter,mem_union]
      constructor
      · rintro ⟨h1 | h2,hp⟩
        · obtain ⟨k,hk⟩:=(mem_filter.mp h1).2;exact absurd hp (hf_vc_uniq v c k hk).1
        · exact h2
      · intro h2;obtain ⟨k,hk⟩:=(mem_filter.mp h2).2
        exact ⟨Or.inr h2,(hf_gc_uniq v c k hk).1⟩
    let Cset : Finset (Fin N):=univ.biUnion fun c : Fin m=>univ.image (cNode c)
    have hCset_mem : ∀ y : Fin N,28≤ y.1→ y∈Cset:=fun y hy =>
      mem_biUnion.mpr ⟨⟨(y.1 - 28) / 13,by
          have:=y.2;dsimp only [N] at this;exact Nat.div_lt_of_lt_mul (by omega)⟩,
        mem_univ _,mem_image.mpr ⟨⟨(y.1 - 28) % 13,Nat.mod_lt _ (by omega)⟩,mem_univ _,
        Fin.ext (by dsimp only [cNode];have:=Nat.div_add_mod (y.1 - 28) 13;omega)⟩⟩
    have hCset_disj : ∀ c1 c2 : Fin m,c1≠c2 →
        Disjoint (univ.image (cNode c1)) (univ.image (cNode c2)):=fun c1 c2 hne =>
      disjoint_left.mpr fun y h1 h2=>by
        obtain ⟨k1,_,rfl⟩:=mem_image.mp h1;obtain ⟨k2,_,heq⟩:=mem_image.mp h2
        exact hne (hcNode_inj c2 k2 c1 k1 heq).1.symm
    have hG_eq_fvg : ∀ v : Fin 13,(SchG v).card=f (vNode v) (gNode v):=fun v=>by
      have hg_ne1 : gNode v≠src:=fun h=>by have:=congrArg Fin.val h;dsimp only [gNode,src] at this;omega
      have hg_ne2 : gNode v≠sink:=fun h=>by have:=congrArg Fin.val h;dsimp only [gNode,sink] at this;omega
      have hcons:=hf_cons (gNode v) hg_ne1 hg_ne2
      dsimp only [nFl] at hcons
      have hin : ∑ y : Fin N,f y (gNode v)=f (vNode v) (gNode v):=by
        rw [← add_sum_erase univ (fun y=>f y (gNode v)) (mem_univ (vNode v))]
        have h0 : ∑ y∈univ.erase (vNode v),f y (gNode v)=0 :=
          sum_eq_zero fun y hy=>hgin_zero v y (mem_erase.mp hy).1
        rw [h0,add_zero]
      have hout : ∑ y : Fin N,f (gNode v) y=(SchG v).card:=by
        rw [← sum_subset (subset_univ Cset) (fun y _ hy=>hgout_zero v y (by
          by_contra hge;push Not at hge;exact hy (hCset_mem y hge)))]
        rw [sum_biUnion fun c1 _ c2 _ hne=>hCset_disj c1 c2 hne]
        have hper_c : ∀ c : Fin m,∑ y∈univ.image (cNode c),f (gNode v) y =
            if c∈SchG v then 1 else 0:=fun c=>by
          rw [sum_image (fun k1 _ k2 _ h=>(hcNode_inj c k1 c k2 h).2)]
          by_cases hc : c∈SchG v
          · rw [if_pos hc]
            obtain ⟨k0,hk0⟩:=(mem_filter.mp hc).2
            rw [← add_sum_erase univ (fun k=>f (gNode v) (cNode c k)) (mem_univ k0),hk0]
            have h0 : ∑ k∈univ.erase k0,f (gNode v) (cNode c k)=0 :=
              sum_eq_zero fun k hk=>by
                have hle:=hf_gc_le1 v c k;by_contra hnz
                have h1 : f (gNode v) (cNode c k)=1:=by omega
                have:=(hf_gc_uniq v c k h1).2.2.2;have:=(hf_gc_uniq v c k0 hk0).2.2.2
                exact (mem_erase.mp hk).1 (Fin.ext (by omega))
            rw [h0,add_zero]
          · rw [if_neg hc];refine sum_eq_zero fun k _=>?_
            have hle:=hf_gc_le1 v c k;by_contra hnz
            exact hc (mem_filter.mpr ⟨mem_univ c,k,by omega⟩)
        rw [sum_congr rfl fun c _=>hper_c c,sum_boole,Nat.cast_id]
        congr 1;ext c;simp
      have hcons_nat : ∑ y : Fin N,f (gNode v) y=∑ y : Fin N,f y (gNode v):=by
        have h1 : ((∑ y : Fin N,f (gNode v) y : ℕ) : ℤ)=((∑ y : Fin N,f y (gNode v) : ℕ) : ℤ):=by
          push_cast;omega
        exact_mod_cast h1
      omega
    have hSch_pair : ∀ v : Fin 13,(Sch v∩pairG v).card≤ 1:=fun v=>by
      rw [hSch_inter_pair v,hG_eq_fvg v]
      have:=hf_cap (vNode v) (gNode v);rw [hcap_vg v] at this;exact this
    have hSch_card : ∀ v : Fin 13,(Sch v).card=need v:=fun v=>by
      have hv_ne1 : vNode v≠src:=fun h=>by have:=congrArg Fin.val h;dsimp only [vNode,src] at this;omega
      have hv_ne2 : vNode v≠sink:=fun h=>by have:=congrArg Fin.val h;dsimp only [vNode,sink] at this;omega
      have hcons:=hf_cons (vNode v) hv_ne1 hv_ne2
      dsimp only [nFl] at hcons
      have hin : ∑ y : Fin N,f y (vNode v)=need v:=by
        rw [← add_sum_erase univ (fun y=>f y (vNode v)) (mem_univ src),hsrc_f v]
        have h0 : ∑ y∈univ.erase src,f y (vNode v)=0 :=
          sum_eq_zero fun y hy=>hvin_zero v y (mem_erase.mp hy).1
        rw [h0,add_zero]
      have hg_not_C : gNode v∉Cset:=fun h=>by
        obtain ⟨c,_,hk⟩:=mem_biUnion.mp h;obtain ⟨k,_,heq⟩:=mem_image.mp hk
        have:=congrArg Fin.val heq;dsimp only [gNode,cNode] at this;omega
      have hout : ∑ y : Fin N,f (vNode v) y=(SchV v).card+f (vNode v) (gNode v):=by
        let Uv : Finset (Fin N):=insert (gNode v) Cset
        rw [← sum_subset (subset_univ Uv) (fun y _ hy=>hvout_zero v y
          (fun h=>hy (h ▸ mem_insert_self _ _))
          (by by_contra hge;push Not at hge;exact hy (mem_insert_of_mem (hCset_mem y hge))))]
        rw [sum_insert hg_not_C,add_comm]
        congr 1
        rw [sum_biUnion fun c1 _ c2 _ hne=>hCset_disj c1 c2 hne]
        have hper_c : ∀ c : Fin m,∑ y∈univ.image (cNode c),f (vNode v) y =
            if c∈SchV v then 1 else 0:=fun c=>by
          rw [sum_image (fun k1 _ k2 _ h=>(hcNode_inj c k1 c k2 h).2)]
          by_cases hc : c∈SchV v
          · rw [if_pos hc]
            obtain ⟨k0,hk0⟩:=(mem_filter.mp hc).2
            rw [← add_sum_erase univ (fun k=>f (vNode v) (cNode c k)) (mem_univ k0),hk0]
            have h0 : ∑ k∈univ.erase k0,f (vNode v) (cNode c k)=0 :=
              sum_eq_zero fun k hk=>by
                have hle:=hf_vc_le1 v c k;by_contra hnz
                have h1 : f (vNode v) (cNode c k)=1:=by omega
                have:=(hf_vc_uniq v c k h1).2.2.2;have:=(hf_vc_uniq v c k0 hk0).2.2.2
                exact (mem_erase.mp hk).1 (Fin.ext (by omega))
            rw [h0,add_zero]
          · rw [if_neg hc];refine sum_eq_zero fun k _=>?_
            have hle:=hf_vc_le1 v c k;by_contra hnz
            exact hc (mem_filter.mpr ⟨mem_univ c,k,by omega⟩)
        rw [sum_congr rfl fun c _=>hper_c c,sum_boole,Nat.cast_id]
        congr 1;ext c;simp
      have hcons_nat : ∑ y : Fin N,f (vNode v) y=∑ y : Fin N,f y (vNode v):=by
        have h1 : ((∑ y : Fin N,f (vNode v) y : ℕ) : ℤ)=((∑ y : Fin N,f y (vNode v) : ℕ) : ℤ):=by
          push_cast;omega
        exact_mod_cast h1
      rw [card_union_of_disjoint (hdisj_VG v),hG_eq_fvg v];omega
    have hstair : ∀ c : Fin m,∀ b : ℕ,
        ((univ.filter fun v : Fin 13=>c∈Sch v).filter fun v=>sc v c≤ b).card ≤
          cumCap evenFree c b:=by
      intro c b
      by_cases hb13 : 13≤ b
      · have hle13 : ((univ.filter fun v : Fin 13=>c∈Sch v).filter fun v=>sc v c≤ b).card≤ 13 :=
          (card_le_univ _).trans (by rw [Fintype.card_fin])
        dsimp only [cumCap];omega
      · let B : Finset (Fin N):=(univ.filter fun k : Fin 13=>k.1 < b).image (cNode c)
        have hB_cons : ∑ x∈B,nFl f x=0:=sum_eq_zero fun x hx=>by
          obtain ⟨k,_,rfl⟩:=mem_image.mp hx
          exact hf_cons (cNode c k)
            (fun h=>by have:=congrArg Fin.val h;dsimp only [cNode,src] at this;omega)
            (fun h=>by have:=congrArg Fin.val h;dsimp only [cNode,sink] at this;omega)
        have hB_bal : ∑ x∈B,∑ y∈univ \ B,f x y=∑ x∈B,∑ y∈univ \ B,f y x:=by
          have h1 : (0 : ℤ)=(∑ x∈B,∑ y∈univ \ B,(f x y : ℤ)) -
              (∑ x∈B,∑ y∈univ \ B,(f y x : ℤ)):=by
            rw [← hB_cons]
            have hsp : ∑ x∈B,nFl f x =
                (∑ x∈B,∑ y∈B,(f x y : ℤ)+∑ x∈B,∑ y∈univ \ B,(f x y : ℤ)) -
                (∑ x∈B,∑ y∈B,(f y x : ℤ)+∑ x∈B,∑ y∈univ \ B,(f y x : ℤ)):=by
              dsimp only [nFl];rw [sum_sub_distrib];congr 1
              · rw [← sum_add_distrib];refine sum_congr rfl fun x _=>?_
                rw [← sum_union disjoint_sdiff,union_sdiff_of_subset (subset_univ B)]
              · rw [← sum_add_distrib];refine sum_congr rfl fun x _=>?_
                rw [← sum_union disjoint_sdiff,union_sdiff_of_subset (subset_univ B)]
            have hsw : ∑ x∈B,∑ y∈B,(f y x : ℤ)=∑ x∈B,∑ y∈B,(f x y : ℤ):=sum_comm
            rw [hsp,hsw];ring
          have h2 : ((∑ x∈B,∑ y∈univ \ B,f x y : ℕ) : ℤ) =
              ((∑ x∈B,∑ y∈univ \ B,f y x : ℕ) : ℤ):=by push_cast;omega
          exact_mod_cast h2
        have hBout_le : ∑ x∈B,∑ y∈univ \ B,f x y≤ cumCap evenFree c b:=by
          have hper_x : ∀ k∈univ.filter (fun k : Fin 13=>k.1 < b),
              ∑ y∈univ \ B,f (cNode c k) y≤ sinkCap evenFree c k:=fun k hk=>by
            have hkb : k.1 < b:=(mem_filter.mp hk).2
            have hsink_in : sink∈univ \ B:=mem_sdiff.mpr ⟨mem_univ _,fun hs=>by
              obtain ⟨k',_,heq⟩:=mem_image.mp hs
              have:=congrArg Fin.val heq;dsimp only [cNode,sink] at this;omega⟩
            rw [← add_sum_erase _ _ hsink_in]
            have h0 : ∑ y∈(univ \ B).erase sink,f (cNode c k) y=0 :=
              sum_eq_zero fun y hy=>by
                have hy_ns : y≠sink:=(mem_erase.mp hy).1
                have hy_nB : y∉B:=(mem_sdiff.mp (mem_erase.mp hy).2).2
                have hc0 : cap' (cNode c k) y=0:=by
                  dsimp only [cap',cNode]
                  rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega)]
                  split_ifs with h3 h4
                  · exfalso
                    have hdiv : (28+13*c.1+k.1 - 28) / 13=c.1:=by
                      have : 28+13*c.1+k.1 - 28=k.1+13*c.1:=by omega
                      rw [this,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt k.2,zero_add]
                    have hy28 : 28≤ y.1:=h3.2.1
                    have hydiv : (y.1 - 28) / 13=c.1:=h3.2.2.1.symm.trans hdiv
                    have hysucc : 28+13*c.1+k.1=y.1+1:=h3.2.2.2
                    have hymod:=Nat.div_add_mod (y.1 - 28) 13
                    have hk_pos : 0 < k.1:=by omega
                    exact hy_nB (mem_image.mpr ⟨⟨k.1 - 1,by omega⟩,
                      mem_filter.mpr ⟨mem_univ _,by show k.1 - 1 < b;omega⟩,
                      Fin.ext (by dsimp only [cNode];omega)⟩)
                  · exact absurd (Fin.ext h4.2) hy_ns
                  · rfl
                have:=hf_cap (cNode c k) y;omega
            rw [h0,add_zero]
            have:=hf_cap (cNode c k) sink;rw [hcap_csink] at this;exact this
          rw [sum_image (fun k1 _ k2 _ h=>(hcNode_inj c k1 c k2 h).2)]
          calc ∑ k∈univ.filter (fun k : Fin 13=>k.1 < b),∑ y∈univ \ B,f (cNode c k) y
              ≤ ∑ k∈univ.filter (fun k : Fin 13=>k.1 < b),sinkCap evenFree c k:=sum_le_sum hper_x
            _=cumCap evenFree c b:=sSCe evenFree c b (by omega)
        let Good:=(univ.filter fun v : Fin 13=>c∈Sch v).filter fun v=>sc v c≤ b
        let GoodV:=Good.filter fun v=>c∈SchV v
        let GoodG:=Good.filter fun v=>c∈SchG v
        have hdisj_gvg : Disjoint GoodV GoodG:=disjoint_left.mpr fun v h1 h2 =>
          disjoint_left.mp (hdisj_VG v) (mem_filter.mp h1).2 (mem_filter.mp h2).2
        have hunion_gvg : GoodV∪GoodG=Good:=by
          ext v;simp only [GoodV,GoodG,mem_union,mem_filter]
          constructor
          · rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
          · intro h
            rcases mem_union.mp (mem_filter.mp (mem_filter.mp h).1).2 with h1 | h2
            · exact Or.inl ⟨h,h1⟩
            · exact Or.inr ⟨h,h2⟩
        have hBin_ge : Good.card≤ ∑ x∈B,∑ y∈univ \ B,f y x:=by
          rw [sum_comm,← hunion_gvg,card_union_of_disjoint hdisj_gvg]
          have hsubV : GoodV.image vNode⊆univ \ B:=fun y hy=>by
            obtain ⟨v,_,rfl⟩:=mem_image.mp hy
            exact mem_sdiff.mpr ⟨mem_univ _,fun hB=>by
              obtain ⟨k,_,heq⟩:=mem_image.mp hB
              have:=congrArg Fin.val heq;dsimp only [vNode,cNode] at this;omega⟩
          have hsubG : GoodG.image gNode⊆univ \ B:=fun y hy=>by
            obtain ⟨v,_,rfl⟩:=mem_image.mp hy
            exact mem_sdiff.mpr ⟨mem_univ _,fun hB=>by
              obtain ⟨k,_,heq⟩:=mem_image.mp hB
              have:=congrArg Fin.val heq;dsimp only [gNode,cNode] at this;omega⟩
          have hdisj_img : Disjoint (GoodV.image vNode) (GoodG.image gNode) :=
            disjoint_left.mpr fun y h1 h2=>by
              obtain ⟨v1,_,rfl⟩:=mem_image.mp h1;obtain ⟨v2,_,heq⟩:=mem_image.mp h2
              have:=congrArg Fin.val heq;dsimp only [vNode,gNode] at this;omega
          have h1 : (∑ y∈GoodV.image vNode,∑ x∈B,f y x)+(∑ y∈GoodG.image gNode,∑ x∈B,f y x) ≤
              ∑ y∈univ \ B,∑ x∈B,f y x:=by
            rw [← sum_union hdisj_img]
            exact sum_le_sum_of_subset (union_subset hsubV hsubG)
          have h2V : GoodV.card≤ ∑ y∈GoodV.image vNode,∑ x∈B,f y x:=by
            rw [sum_image (fun a _ b _ h=>hvNode_inj h)]
            calc GoodV.card=∑ _v∈GoodV,1:=by simp
              _≤ ∑ v∈GoodV,∑ x∈B,f (vNode v) x:=sum_le_sum fun v hv=>by
                have hscb : sc v c≤ b:=(mem_filter.mp (mem_filter.mp hv).1).2
                obtain ⟨k,hk⟩:=(mem_filter.mp (mem_filter.mp hv).2).2
                have hk_eq:=(hf_vc_uniq v c k hk).2.2.2
                have hk_lt : k.1 < b:=by omega
                have hckB : cNode c k∈B:=mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hk_lt⟩,rfl⟩
                calc 1=f (vNode v) (cNode c k):=hk.symm
                  _≤ ∑ x∈B,f (vNode v) x:=single_le_sum (fun _ _=>Nat.zero_le _) hckB
          have h2G : GoodG.card≤ ∑ y∈GoodG.image gNode,∑ x∈B,f y x:=by
            rw [sum_image (fun a _ b _ h=>hgNode_inj h)]
            calc GoodG.card=∑ _v∈GoodG,1:=by simp
              _≤ ∑ v∈GoodG,∑ x∈B,f (gNode v) x:=sum_le_sum fun v hv=>by
                have hscb : sc v c≤ b:=(mem_filter.mp (mem_filter.mp hv).1).2
                obtain ⟨k,hk⟩:=(mem_filter.mp (mem_filter.mp hv).2).2
                have hk_eq:=(hf_gc_uniq v c k hk).2.2.2
                have hk_lt : k.1 < b:=by omega
                have hckB : cNode c k∈B:=mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hk_lt⟩,rfl⟩
                calc 1=f (gNode v) (cNode c k):=hk.symm
                  _≤ ∑ x∈B,f (gNode v) x:=single_le_sum (fun _ _=>Nat.zero_le _) hckB
          omega
        exact hBin_ge.trans (hB_bal.symm.trans_le hBout_le)
    exact ⟨Sch,hSch_card,hSch_disj,hSch_pair,hstair⟩
  ·
    exfalso
    have hdown : ∀ (c : Fin m) (k : ℕ) (hk : k+1 < 13),
        cNode c ⟨k+1,hk⟩∈S→ cNode c ⟨k,by omega⟩∈S:=fun c k hk hmem=>by
      by_contra hnot
      have hcross : T+1≤ ∑ u∈S,∑ v∈univ \ S,cap' u v:=by
        calc T+1=cap' (cNode c ⟨k+1,hk⟩) (cNode c ⟨k,by omega⟩):=(hcap_chain c k hk).symm
          _≤ ∑ v∈univ \ S,cap' (cNode c ⟨k+1,hk⟩) v :=
              single_le_sum (fun _ _=>Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,hnot⟩)
          _≤ ∑ u∈S,∑ v∈univ \ S,cap' u v :=
              single_le_sum (f:=fun u=>∑ v∈univ \ S,cap' u v) (fun _ _=>Nat.zero_le _) hmem
      omega
    have hprefix : ∀ (c : Fin m) (k1 k2 : Fin 13),k1.1≤ k2.1→ cNode c k2∈S→ cNode c k1∈S:=by
      intro c k1 k2 hle h2
      obtain ⟨d,hd⟩:=Nat.exists_eq_add_of_le hle
      induction d generalizing k1 k2 with
      | zero=>have : k1=k2:=Fin.ext (by omega);subst this;exact h2
      | succ d ih =>
        have hk' : k1.1+d+1 < 13:=by omega
        have hstep : cNode c ⟨k1.1+d,by omega⟩∈S :=
          hdown c (k1.1+d) hk' (by convert h2 using 2;apply Fin.ext;simp;omega)
        exact ih k1 ⟨k1.1+d,by omega⟩ (by simp) hstep (by simp)
    let b (c : Fin m) : ℕ:=(univ.filter fun k : Fin 13=>cNode c k∈S).card
    have hb_le13 : ∀ c,b c≤ 13:=fun c=>(card_le_univ _).trans (by rw [Fintype.card_fin])
    have hb_iff : ∀ (c : Fin m) (k : Fin 13),cNode c k∈S↔k.1 < b c:=fun c k=>by
      constructor
      · intro hmem
        have hsub : (univ.filter fun j : Fin 13=>j.1≤ k.1) ⊆
            univ.filter fun j : Fin 13=>cNode c j∈S:=fun j hj =>
          mem_filter.mpr ⟨mem_univ _,hprefix c j k (mem_filter.mp hj).2 hmem⟩
        have hcard : (univ.filter fun j : Fin 13=>j.1≤ k.1).card=k.1+1:=by
          rw [← card_image_of_injective _ Fin.val_injective]
          have heq : (univ.filter fun j : Fin 13=>j.1≤ k.1).image Fin.val=range (k.1+1):=by
            ext n;simp only [mem_image,mem_filter,mem_univ,true_and,mem_range]
            exact ⟨fun ⟨j,hj,hjn⟩=>by omega,fun hn=>⟨⟨n,by omega⟩,by simp;omega,rfl⟩⟩
          rw [heq,card_range]
        have:=card_le_card hsub;dsimp only [b];omega
      · intro hlt
        by_contra hnot
        have hsub : (univ.filter fun j : Fin 13=>cNode c j∈S) ⊆
            univ.filter fun j : Fin 13=>j.1 < k.1:=fun j hj=>by
          refine mem_filter.mpr ⟨mem_univ _,?_⟩
          by_contra hge
          exact hnot (hprefix c k j (by omega) (mem_filter.mp hj).2)
        have hcard : (univ.filter fun j : Fin 13=>j.1 < k.1).card=k.1:=by
          rw [← card_image_of_injective _ Fin.val_injective]
          have heq : (univ.filter fun j : Fin 13=>j.1 < k.1).image Fin.val=range k.1:=by
            ext n;simp only [mem_image,mem_filter,mem_univ,true_and,mem_range]
            exact ⟨fun ⟨j,hj,hjn⟩=>by omega,fun hn=>⟨⟨n,by omega⟩,hn,rfl⟩⟩
          rw [heq,card_range]
        have:=card_le_card hsub;dsimp only [b] at hlt;omega
    let X : Finset (Fin 13):=univ.filter fun v : Fin 13=>vNode v∈S
    let XG : Finset (Fin 13):=X.filter fun v : Fin 13=>gNode v∈S
    let S_src : Finset (Fin N):={src}
    let S_v : Finset (Fin N):=X.image vNode
    let S_g : Finset (Fin N):=XG.image gNode
    let S_c : Finset (Fin N):=univ.biUnion fun c : Fin m =>
      (univ.filter fun k : Fin 13=>cNode c k∈S).image (cNode c)
    have hdisj_sv : Disjoint S_src S_v:=disjoint_singleton_left.mpr fun h=>by
      obtain ⟨v,_,heq⟩:=mem_image.mp h;have:=congrArg Fin.val heq;dsimp only [src,vNode] at this;omega
    have hdisj_sg : Disjoint S_src S_g:=disjoint_singleton_left.mpr fun h=>by
      obtain ⟨v,_,heq⟩:=mem_image.mp h;have:=congrArg Fin.val heq;dsimp only [src,gNode] at this;omega
    have hdisj_sc : Disjoint S_src S_c:=disjoint_singleton_left.mpr fun h=>by
      obtain ⟨c,_,hk⟩:=mem_biUnion.mp h;obtain ⟨k,_,heq⟩:=mem_image.mp hk
      have:=congrArg Fin.val heq;dsimp only [src,cNode] at this;omega
    have hdisj_vg : Disjoint S_v S_g:=disjoint_left.mpr fun x h1 h2=>by
      obtain ⟨v1,_,rfl⟩:=mem_image.mp h1;obtain ⟨v2,_,heq⟩:=mem_image.mp h2
      have:=congrArg Fin.val heq;dsimp only [vNode,gNode] at this;omega
    have hdisj_vc : Disjoint S_v S_c:=disjoint_left.mpr fun x h1 h2=>by
      obtain ⟨v,_,rfl⟩:=mem_image.mp h1;obtain ⟨c,_,hk⟩:=mem_biUnion.mp h2
      obtain ⟨k,_,heq⟩:=mem_image.mp hk
      have:=congrArg Fin.val heq;dsimp only [vNode,cNode] at this;omega
    have hdisj_gc : Disjoint S_g S_c:=disjoint_left.mpr fun x h1 h2=>by
      obtain ⟨v,_,rfl⟩:=mem_image.mp h1;obtain ⟨c,_,hk⟩:=mem_biUnion.mp h2
      obtain ⟨k,_,heq⟩:=mem_image.mp hk
      have:=congrArg Fin.val heq;dsimp only [gNode,cNode] at this;omega
    have hsubS : S_src∪S_v∪S_g∪S_c⊆S :=
      union_subset (union_subset (union_subset (singleton_subset_iff.mpr hsrcS)
        (fun x hx=>by obtain ⟨v,hv,rfl⟩:=mem_image.mp hx;exact (mem_filter.mp hv).2))
        (fun x hx=>by obtain ⟨v,hv,rfl⟩:=mem_image.mp hx;exact (mem_filter.mp hv).2))
        (biUnion_subset.mpr fun c _ x hx=>by obtain ⟨k,hk,rfl⟩:=mem_image.mp hx;exact (mem_filter.mp hk).2)
    have hcut_lb : (∑ u∈S_src,∑ v∈univ \ S,cap' u v) +
        (∑ u∈S_v,∑ v∈univ \ S,cap' u v) +
        (∑ u∈S_g,∑ v∈univ \ S,cap' u v) +
        (∑ u∈S_c,∑ v∈univ \ S,cap' u v)≤ ∑ u∈S,∑ v∈univ \ S,cap' u v:=by
      rw [← sum_union hdisj_sv,← sum_union (disjoint_union_left.mpr ⟨hdisj_sg,hdisj_vg⟩),
          ← sum_union (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hdisj_sc,hdisj_vc⟩,hdisj_gc⟩)]
      exact sum_le_sum_of_subset hsubS
    have hT1 : ∑ v∈univ \ X,need v≤ ∑ u∈S_src,∑ y∈univ \ S,cap' u y:=by
      rw [sum_singleton]
      have hsub : (univ \ X).image vNode⊆univ \ S:=fun y hy=>by
        obtain ⟨v,hv,rfl⟩:=mem_image.mp hy
        exact mem_sdiff.mpr ⟨mem_univ _,fun hs=>(mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ _,hs⟩)⟩
      calc ∑ v∈univ \ X,need v
          = ∑ y∈(univ \ X).image vNode,cap' src y:=by
            rw [sum_image (fun a _ b _ h=>hvNode_inj h)];exact sum_congr rfl fun v _=>(hcap_src_v v).symm
        _≤ ∑ y∈univ \ S,cap' src y:=sum_le_sum_of_subset hsub
    have hT2 : ∑ v∈X,
        ((univ.filter fun c : Fin m=>c∉pairG v∧c∉forb v∧b c < min 13 (sc v c)).card +
         min 1 (univ.filter fun c : Fin m=>c∈pairG v∧c∉forb v∧b c < min 13 (sc v c)).card) ≤
        (∑ u∈S_v,∑ y∈univ \ S,cap' u y)+(∑ u∈S_g,∑ y∈univ \ S,cap' u y):=by
      rw [sum_image (fun a _ b _ h=>hvNode_inj h),sum_image (fun a _ b _ h=>hgNode_inj h)]
      have hXg_rewrite : ∑ v∈XG,∑ y∈univ \ S,cap' (gNode v) y =
          ∑ v∈X,if gNode v∈S then ∑ y∈univ \ S,cap' (gNode v) y else 0:=by
        dsimp only [XG];rw [sum_filter]
      rw [hXg_rewrite,← sum_add_distrib]
      refine sum_le_sum fun v _=>?_
      let Cv0:=univ.filter fun c : Fin m=>c∉pairG v∧c∉forb v∧b c < min 13 (sc v c)
      let Cv1:=univ.filter fun c : Fin m=>c∈pairG v∧c∉forb v∧b c < min 13 (sc v c)
      let f_k (c : Fin m) : Fin N :=
        if h : 1≤ sc v c then cNode c ⟨min 13 (sc v c) - 1,by omega⟩ else src
      have hfk_inj0 : Set.InjOn f_k (Cv0 : Set (Fin m)):=fun c1 h1 c2 h2 heq=>by
        have h1' : 1≤ sc v c1:=by have:=(mem_filter.mp (mem_coe.mp h1)).2.2.2;omega
        have h2' : 1≤ sc v c2:=by have:=(mem_filter.mp (mem_coe.mp h2)).2.2.2;omega
        dsimp only [f_k] at heq;rw [dif_pos h1',dif_pos h2'] at heq
        exact (hcNode_inj _ _ _ _ heq).1
      have hfk_sub0 : Cv0.image f_k⊆univ \ S:=fun y hy=>by
        obtain ⟨c,hc,rfl⟩:=mem_image.mp hy
        have hlt:=(mem_filter.mp hc).2.2.2
        have h1 : 1≤ sc v c:=by omega
        dsimp only [f_k];rw [dif_pos h1]
        refine mem_sdiff.mpr ⟨mem_univ _,fun hmem=>?_⟩
        have:=(hb_iff c ⟨min 13 (sc v c) - 1,by omega⟩).mp hmem
        simp at this;omega
      have hV0_le : Cv0.card≤ ∑ y∈Cv0.image f_k,cap' (vNode v) y:=by
        rw [← card_image_of_injOn hfk_inj0]
        calc (Cv0.image f_k).card=∑ _y∈Cv0.image f_k,1:=by simp
          _≤ ∑ y∈Cv0.image f_k,cap' (vNode v) y:=sum_le_sum fun y hy=>by
              obtain ⟨c,hc,rfl⟩:=mem_image.mp hy
              have ⟨hnp,hnf,hlt⟩:=(mem_filter.mp hc).2
              have h1 : 1≤ sc v c:=by omega
              dsimp only [f_k];rw [dif_pos h1,hcap_vc,if_pos ⟨hnp,hnf,h1,by simp;omega⟩]
      by_cases hgS : gNode v∈S
      · rw [if_pos hgS]
        have hv_part : Cv0.card≤ ∑ y∈univ \ S,cap' (vNode v) y :=
          hV0_le.trans (sum_le_sum_of_subset hfk_sub0)
        have hg_part : min 1 Cv1.card≤ ∑ y∈univ \ S,cap' (gNode v) y:=by
          by_cases hne1 : Cv1.Nonempty
          · obtain ⟨c,hc⟩:=hne1
            have ⟨hp,hnf,hlt⟩:=(mem_filter.mp hc).2
            have h1 : 1≤ sc v c:=by omega
            have hmem_sdiff : f_k c∈univ \ S:=by
              dsimp only [f_k];rw [dif_pos h1]
              refine mem_sdiff.mpr ⟨mem_univ _,fun hmem=>?_⟩
              have:=(hb_iff c ⟨min 13 (sc v c) - 1,by omega⟩).mp hmem
              simp at this;omega
            have hcap1 : cap' (gNode v) (f_k c)=1:=by
              dsimp only [f_k];rw [dif_pos h1,hcap_gc,if_pos ⟨hp,hnf,h1,by simp;omega⟩]
            have hle : 1≤ ∑ y∈univ \ S,cap' (gNode v) y:=by
              rw [← hcap1];exact single_le_sum (fun _ _=>Nat.zero_le _) hmem_sdiff
            omega
          · rw [not_nonempty_iff_eq_empty.mp hne1];simp
        dsimp only [Cv0,Cv1] at hv_part hg_part;omega
      · rw [if_neg hgS,add_zero]
        have hg_not_img : gNode v∉Cv0.image f_k:=fun h=>by
          obtain ⟨c,hc,heq⟩:=mem_image.mp h
          have h1 : 1≤ sc v c:=by have:=(mem_filter.mp hc).2.2.2;omega
          dsimp only [f_k] at heq;rw [dif_pos h1] at heq
          have:=congrArg Fin.val heq;dsimp only [gNode,cNode] at this;omega
        have hsub_ins : insert (gNode v) (Cv0.image f_k)⊆univ \ S :=
          insert_subset (mem_sdiff.mpr ⟨mem_univ _,hgS⟩) hfk_sub0
        have hsum_ins : 1+Cv0.card≤ ∑ y∈univ \ S,cap' (vNode v) y:=by
          calc 1+Cv0.card
              ≤ cap' (vNode v) (gNode v)+∑ y∈Cv0.image f_k,cap' (vNode v) y:=by
                rw [hcap_vg v];omega
            _=∑ y∈insert (gNode v) (Cv0.image f_k),cap' (vNode v) y:=(sum_insert hg_not_img).symm
            _≤ ∑ y∈univ \ S,cap' (vNode v) y:=sum_le_sum_of_subset hsub_ins
        dsimp only [Cv0] at hsum_ins;omega
    have hT3 : ∑ c : Fin m,cumCap evenFree c (b c)≤ ∑ u∈S_c,∑ y∈univ \ S,cap' u y:=by
      rw [sum_biUnion (fun c1 _ c2 _ hne=>disjoint_left.mpr fun y h1 h2=>by
        obtain ⟨k1,_,rfl⟩:=mem_image.mp h1;obtain ⟨k2,_,heq⟩:=mem_image.mp h2
        exact hne (hcNode_inj c2 k2 c1 k1 heq).1.symm)]
      refine sum_le_sum fun c _=>?_
      rw [sum_image (fun k1 _ k2 _ h=>(hcNode_inj c k1 c k2 h).2)]
      have hfilt_eq : (univ.filter fun k : Fin 13=>cNode c k∈S) =
          (univ.filter fun k : Fin 13=>k.1 < b c):=by
        ext k;simp only [mem_filter,mem_univ,true_and];exact hb_iff c k
      rw [hfilt_eq,← sSCe evenFree c (b c) (hb_le13 c)]
      refine sum_le_sum fun k _=>?_
      calc sinkCap evenFree c k=cap' (cNode c k) sink:=(hcap_csink c k).symm
        _≤ ∑ y∈univ \ S,cap' (cNode c k) y :=
            single_le_sum (fun _ _=>Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,hsinkS⟩)
    have hT_split : ∑ v∈univ \ X,need v+∑ v∈X,need v=T:=by
      dsimp only [T];rw [← sum_union disjoint_sdiff.symm,union_comm,union_sdiff_of_subset (subset_univ X)]
    have hcut_b:=hcut b hb_le13
    have hX_le : ∑ v∈X,(need v -
        ((univ.filter fun c : Fin m=>c∉pairG v∧c∉forb v∧b c < min 13 (sc v c)).card +
         min 1 (univ.filter fun c : Fin m=>c∈pairG v∧c∉forb v∧b c < min 13 (sc v c)).card)) ≤
        ∑ v : Fin 13,(need v -
        ((univ.filter fun c : Fin m=>c∉pairG v∧c∉forb v∧b c < min 13 (sc v c)).card +
         min 1 (univ.filter fun c : Fin m=>c∈pairG v∧c∉forb v∧b c < min 13 (sc v c)).card)) :=
      sum_le_sum_of_subset (subset_univ X)
    have hsub_ineq : ∑ v∈X,need v ≤
        ∑ v∈X,(need v -
          ((univ.filter fun c : Fin m=>c∉pairG v∧c∉forb v∧b c < min 13 (sc v c)).card +
           min 1 (univ.filter fun c : Fin m=>c∈pairG v∧c∉forb v∧b c < min 13 (sc v c)).card)) +
        ∑ v∈X,
          ((univ.filter fun c : Fin m=>c∉pairG v∧c∉forb v∧b c < min 13 (sc v c)).card +
           min 1 (univ.filter fun c : Fin m=>c∈pairG v∧c∉forb v∧b c < min 13 (sc v c)).card):=by
      rw [← sum_add_distrib];exact sum_le_sum fun v _=>by omega
    omega
private lemma eSSPIF {m : ℕ} (need : Fin 13→ ℕ)
    (forb : Fin 13→ Finset (Fin m))
    (pairG : Fin 13→ Finset (Fin m))
    (sc : Fin 13→ Fin m→ ℕ)
    (evenFree : Fin m→ ℕ)
    (D : ℕ) (hD : 0 < D) (X : Fin 13→ Fin m→ ℕ)
    (hX_le : ∀ v c,X v c≤ D)
    (hX_forb : ∀ v c,c∈forb v→ X v c=0)
    (hX_pair : ∀ v,∑ c∈pairG v,X v c≤ D)
    (hX_dem : ∀ v,D*need v≤ ∑ c : Fin m,X v c)
    (hX_cap : ∀ c : Fin m,∀ b : ℕ,b≤ 13 →
      ∑ v∈univ.filter (fun v : Fin 13=>min 13 (sc v c)≤ b),X v c≤ D*cumCap evenFree c b) :
    ∃ Sch : Fin 13→ Finset (Fin m),
      (∀ v : Fin 13,(Sch v).card=need v)∧
      (∀ v : Fin 13,Disjoint (Sch v) (forb v))∧
      (∀ v : Fin 13,(Sch v∩pairG v).card≤ 1)∧
      (∀ c : Fin m,∀ b : ℕ,
        ((univ.filter fun v : Fin 13=>c∈Sch v).filter fun v=>sc v c≤ b).card ≤
          cumCap evenFree c b):=by
  refine eSSPS need forb pairG sc evenFree fun b hb=>?_
  suffices hmul : D*∑ v : Fin 13,(need v -
      ((univ.filter fun c : Fin m=>c∉pairG v∧c∉forb v∧b c < min 13 (sc v c)).card +
       min 1 (univ.filter fun c : Fin m=>c∈pairG v∧c∉forb v∧b c < min 13 (sc v c)).card)) ≤
      D*∑ c : Fin m,cumCap evenFree c (b c) from Nat.le_of_mul_le_mul_left hmul hD
  rw [mul_sum,mul_sum]
  have hper_v : ∀ v : Fin 13,
      D*(need v -
        ((univ.filter fun c : Fin m=>c∉pairG v∧c∉forb v∧b c < min 13 (sc v c)).card +
         min 1 (univ.filter fun c : Fin m=>c∈pairG v∧c∉forb v∧b c < min 13 (sc v c)).card)) ≤
      ∑ c : Fin m,(if min 13 (sc v c)≤ b c then X v c else 0):=fun v=>by
    let G0:=univ.filter fun c : Fin m=>c∉pairG v∧c∉forb v∧b c < min 13 (sc v c)
    let G1:=univ.filter fun c : Fin m=>c∈pairG v∧c∉forb v∧b c < min 13 (sc v c)
    have hdisj : Disjoint G0 G1:=disjoint_left.mpr fun c h0 h1=>(mem_filter.mp h0).2.1 (mem_filter.mp h1).2.1
    have hsplit : ∑ c : Fin m,X v c ≤
        (∑ c∈G0,X v c)+(∑ c∈G1,X v c)+∑ c : Fin m,(if min 13 (sc v c)≤ b c then X v c else 0):=by
      rw [← sum_union hdisj,← sum_filter,
          ← sum_filter_add_sum_filter_not univ (fun c : Fin m=>min 13 (sc v c)≤ b c) (fun c=>X v c),
          add_comm]
      refine Nat.add_le_add_right ?_ _
      calc ∑ c∈univ.filter (fun c : Fin m=>¬ min 13 (sc v c)≤ b c),X v c
          = ∑ c∈G0∪G1,X v c:=by
            symm;refine sum_subset ?_ ?_
            · intro c hc
              rcases mem_union.mp hc with h0 | h1
              · exact mem_filter.mpr ⟨mem_univ _,Nat.not_le.mpr (mem_filter.mp h0).2.2.2⟩
              · exact mem_filter.mpr ⟨mem_univ _,Nat.not_le.mpr (mem_filter.mp h1).2.2.2⟩
            · intro c hc hng
              have hlt : b c < min 13 (sc v c):=Nat.lt_of_not_ge (mem_filter.mp hc).2
              by_contra hne
              have hcf : c∉forb v:=fun h=>hne (hX_forb v c h)
              by_cases hp : c∈pairG v
              · exact hng (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hp,hcf,hlt⟩))
              · exact hng (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hp,hcf,hlt⟩))
        _≤ ∑ c∈G0∪G1,X v c:=le_rfl
    have hG0_le : ∑ c∈G0,X v c≤ D*G0.card:=by
      calc ∑ c∈G0,X v c≤ ∑ _c∈G0,D:=sum_le_sum fun c _=>hX_le v c
        _=D*G0.card:=by rw [sum_const,smul_eq_mul,mul_comm]
    have hG1_le : ∑ c∈G1,X v c≤ D*min 1 G1.card:=by
      by_cases hne : G1.Nonempty
      · have hpos : 1≤ G1.card:=card_pos.mpr hne
        have hmin1 : min 1 G1.card=1:=min_eq_left hpos
        rw [hmin1,mul_one]
        have hsub : G1⊆pairG v:=fun c hc=>(mem_filter.mp hc).2.1
        exact (sum_le_sum_of_subset hsub).trans (hX_pair v)
      · rw [not_nonempty_iff_eq_empty.mp hne];simp
    have hdem:=hX_dem v
    rw [Nat.mul_sub_left_distrib,mul_add]
    dsimp only [G0,G1] at hG0_le hG1_le hsplit
    omega
  calc ∑ v : Fin 13,D*(need v -
        ((univ.filter fun c : Fin m=>c∉pairG v∧c∉forb v∧b c < min 13 (sc v c)).card +
         min 1 (univ.filter fun c : Fin m=>c∈pairG v∧c∉forb v∧b c < min 13 (sc v c)).card))
      ≤ ∑ v : Fin 13,∑ c : Fin m,(if min 13 (sc v c)≤ b c then X v c else 0):=sum_le_sum fun v _=>hper_v v
    _=∑ c : Fin m,∑ v : Fin 13,(if min 13 (sc v c)≤ b c then X v c else 0):=sum_comm
    _≤ ∑ c : Fin m,D*cumCap evenFree c (b c):=sum_le_sum fun c _=>by
        rw [← sum_filter];exact hX_cap c (b c) (hb c)
private def nL2R (L : Finset B13) (v w : Fin 13) : Prop :=
  v≠w∧∀ e∈L,e.card=2→ ¬(v∈e∧w∈e)
private lemma nL2i (L : Finset B13)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    {v w : Fin 13} :
    nL2R L v w↔v≠w∧∃ b∈L.filter fun b=>3≤ b.card,v∈b∧w∈b:=by
  constructor
  · rintro ⟨hne,hno2⟩
    refine ⟨hne,?_⟩
    obtain ⟨b,hbL,hvb,hwb⟩:=hcov v w hne
    have hge2:=hsize b hbL
    have hne2 : b.card≠2:=fun h2=>hno2 b hbL h2 ⟨hvb,hwb⟩
    exact ⟨b,mem_filter.mpr ⟨hbL,by omega⟩,hvb,hwb⟩
  · rintro ⟨hne,b,hb3,hvb,hwb⟩
    refine ⟨hne,fun e heL he2 ⟨hve,hwe⟩=>?_⟩
    obtain ⟨hbL,hge3⟩:=mem_filter.mp hb3
    have hne_be : b≠e:=fun h=>by subst h;omega
    have hsub : ({v,w} : B13)⊆b∩e:=fun x hx=>by
      rcases mem_insert.mp hx with rfl | hx'
      · exact mem_inter.mpr ⟨hvb,hve⟩
      · rw [mem_singleton.mp hx'];exact mem_inter.mpr ⟨hwb,hwe⟩
    have hc:=card_le_card hsub
    rw [card_pair hne] at hc
    have:=hlin b hbL e heL hne_be
    omega
private lemma cNL2f (L : Finset B13)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (hb4 : ∀ b∈L,b.card≤ 4)
    (v : Fin 13) :
    (univ.filter fun w : Fin 13=>nL2R L v w).card =
      2*((L.filter fun b=>3≤ b.card).filter fun b=>v∈b).card +
      ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card:=by
  let L3:=L.filter fun b=>3≤ b.card
  let L4:=L.filter fun b=>b.card=4
  let Bv:=L3.filter fun b=>v∈b
  have hEq : (univ.filter fun w : Fin 13=>nL2R L v w)=Bv.biUnion (fun b=>b.erase v):=by
    ext w
    simp only [mem_filter,mem_univ,true_and,mem_biUnion,mem_erase,Bv,L3]
    rw [nL2i L hsize hlin hcov]
    constructor
    · rintro ⟨hne,b,hb3,hvb,hwb⟩
      exact ⟨b,⟨mem_filter.mp hb3,hvb⟩,hne.symm,hwb⟩
    · rintro ⟨b,⟨hb3,hvb⟩,hne,hwb⟩
      exact ⟨hne.symm,b,mem_filter.mpr hb3,hvb,hwb⟩
  rw [hEq,card_biUnion]
  · have hsum : ∑ b∈Bv,(b.erase v).card=∑ b∈Bv,(2+if b.card=4 then 1 else 0):=by
      refine sum_congr rfl fun b hb=>?_
      obtain ⟨hb3,hvb⟩:=mem_filter.mp hb
      obtain ⟨hbL,hge3⟩:=mem_filter.mp hb3
      have hle4:=hb4 b hbL
      rw [card_erase_of_mem hvb]
      split_ifs <;> omega
    rw [hsum,sum_add_distrib,sum_const,smul_eq_mul,mul_comm,sum_boole]
    congr 1
    have hf : (Bv.filter fun b=>b.card=4)=L4.filter fun b=>v∈b:=by
      ext b;simp only [Bv,L3,L4,mem_filter]
      constructor
      · rintro ⟨⟨⟨hbL,_⟩,hvb⟩,h4⟩;exact ⟨⟨hbL,h4⟩,hvb⟩
      · rintro ⟨⟨hbL,h4⟩,hvb⟩;exact ⟨⟨⟨hbL,by omega⟩,hvb⟩,h4⟩
    rw [hf];rfl
  · intro b1 h1 b2 h2 hne
    refine disjoint_left.mpr fun w hw1 hw2=>?_
    obtain ⟨hb1_3,hv1⟩:=mem_filter.mp h1
    obtain ⟨hb2_3,hv2⟩:=mem_filter.mp h2
    obtain ⟨hwne,hwb1⟩:=mem_erase.mp hw1
    obtain ⟨_,hwb2⟩:=mem_erase.mp hw2
    have hsub : ({v,w} : B13)⊆b1∩b2:=fun x hx=>by
      rcases mem_insert.mp hx with rfl | hx'
      · exact mem_inter.mpr ⟨hv1,hv2⟩
      · rw [mem_singleton.mp hx'];exact mem_inter.mpr ⟨hwb1,hwb2⟩
    have hc:=card_le_card hsub
    rw [card_pair hwne.symm] at hc
    have:=hlin b1 (mem_filter.mp hb1_3).1 b2 (mem_filter.mp hb2_3).1 hne
    omega
private lemma sum_nonL2Rel_all (L : Finset B13)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (hb4 : ∀ b∈L,b.card≤ 4) :
    ∑ v : Fin 13,(univ.filter fun w : Fin 13=>nL2R L v w).card =
      6*(L.filter fun b=>3≤ b.card).card+6*(L.filter fun b=>b.card=4).card:=by
  let L3:=L.filter fun b=>3≤ b.card
  let L4:=L.filter fun b=>b.card=4
  have h1 : ∑ v : Fin 13,(univ.filter fun w : Fin 13=>nL2R L v w).card =
      2*(∑ v : Fin 13,(L3.filter fun b=>v∈b).card) +
      ∑ v : Fin 13,(L4.filter fun b=>v∈b).card:=by
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun v _=>cNL2f L hsize hlin hcov hb4 v
  rw [h1]
  have hsum_deg : ∀ S : Finset B13,∑ v : Fin 13,(S.filter fun b=>v∈b).card=∑ b∈S,b.card:=fun S=>by
    calc ∑ v : Fin 13,(S.filter fun b=>v∈b).card
        = ∑ v : Fin 13,∑ b∈S,(if v∈b then 1 else 0):=sum_congr rfl fun v _=>by rw [sum_boole];rfl
      _=∑ b∈S,∑ v : Fin 13,(if v∈b then 1 else 0):=sum_comm
      _=∑ b∈S,b.card:=sum_congr rfl fun b _=>by rw [sum_boole];simp
  rw [hsum_deg L3,hsum_deg L4]
  have hL3_sum : ∑ b∈L3,b.card=3*L3.card+L4.card:=by
    have hsplit : ∑ b∈L3,b.card=∑ b∈L3,(3+if b.card=4 then 1 else 0):=by
      refine sum_congr rfl fun b hb=>?_
      obtain ⟨hbL,hge3⟩:=mem_filter.mp hb
      have hle4:=hb4 b hbL
      split_ifs <;> omega
    rw [hsplit,sum_add_distrib,sum_const,smul_eq_mul,mul_comm,sum_boole]
    congr 1
    have hf : L3.filter (fun b=>b.card=4)=L4:=by
      ext b;simp only [L3,L4,mem_filter]
      exact ⟨fun ⟨⟨hbL,_⟩,h4⟩=>⟨hbL,h4⟩,fun ⟨hbL,h4⟩=>⟨⟨hbL,by omega⟩,h4⟩⟩
    rw [hf];rfl
  have hL4_sum : ∑ b∈L4,b.card=4*L4.card:=by
    calc ∑ b∈L4,b.card=∑ _b∈L4,4:=sum_congr rfl fun b hb=>(mem_filter.mp hb).2
      _=4*L4.card:=by rw [sum_const,smul_eq_mul,mul_comm]
  rw [hL3_sum,hL4_sum];dsimp only [L3,L4];omega
private theorem bcOPB (L : Finset B13)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (hb4 : ∀ b∈L,b.card≤ 4)
    (Vact : B13) :
    let L3:=L.filter fun b=>3≤ b.card
    let L4:=L.filter fun b=>b.card=4
    let H:=13 - Vact.card
    ∑ v∈Vact,(Vact.filter fun w=>nL2R L v w).card+(6*L3.card+6*L4.card) ≤
      ∑ v∈Vact,(4*(L3.filter fun b=>v∈b).card+2*(L4.filter fun b=>v∈b).card) +
        H*(H - 1):=by
  intro L3 L4 H
  let Hset : B13:=univ \ Vact
  have hH_card : Hset.card=H:=by
    rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin]
  have hsym : ∀ v w : Fin 13,nL2R L v w↔nL2R L w v:=fun v w=>by
    constructor <;> rintro ⟨hne,h⟩ <;> exact ⟨hne.symm,fun e heL he2 ⟨h1,h2⟩=>h e heL he2 ⟨h2,h1⟩⟩
  let P_AA:=∑ v∈Vact,(Vact.filter fun w=>nL2R L v w).card
  let P_AH:=∑ v∈Vact,(Hset.filter fun w=>nL2R L v w).card
  let P_HA:=∑ v∈Hset,(Vact.filter fun w=>nL2R L v w).card
  let P_HH:=∑ v∈Hset,(Hset.filter fun w=>nL2R L v w).card
  have hpart_w : ∀ v : Fin 13,
      (univ.filter fun w : Fin 13=>nL2R L v w).card =
      (Vact.filter fun w=>nL2R L v w).card+(Hset.filter fun w=>nL2R L v w).card:=fun v=>by
    have hu : (univ : B13)=Vact∪Hset:=by ext x;simp [Hset]
    have hdj : Disjoint Vact Hset:=disjoint_sdiff_self_right
    rw [hu,filter_union,card_union_of_disjoint (hdj.mono (filter_subset _ _) (filter_subset _ _))]
  have htot : P_AA+P_AH+P_HA+P_HH=6*L3.card+6*L4.card:=by
    have h1:=sum_nonL2Rel_all L hsize hlin hcov hb4
    have hu : (univ : B13)=Vact∪Hset:=by ext x;simp [Hset]
    have hdj : Disjoint Vact Hset:=disjoint_sdiff_self_right
    have h1' : (∑ v∈Vact,(univ.filter fun w : Fin 13=>nL2R L v w).card) +
        (∑ v∈Hset,(univ.filter fun w : Fin 13=>nL2R L v w).card) =
        6*L3.card+6*L4.card:=by
      rw [← sum_union hdj,← hu];exact h1
    have hA : ∑ v∈Vact,(univ.filter fun w : Fin 13=>nL2R L v w).card=P_AA+P_AH:=by
      rw [← sum_add_distrib];exact sum_congr rfl fun v _=>hpart_w v
    have hH : ∑ v∈Hset,(univ.filter fun w : Fin 13=>nL2R L v w).card=P_HA+P_HH:=by
      rw [← sum_add_distrib];exact sum_congr rfl fun v _=>hpart_w v
    omega
  have hAH_eq : P_AH=P_HA:=by
    calc P_AH=∑ v∈Vact,∑ w∈Hset,(if nL2R L v w then 1 else 0) :=
            sum_congr rfl fun v _=>by rw [sum_boole];rfl
      _=∑ w∈Hset,∑ v∈Vact,(if nL2R L v w then 1 else 0):=sum_comm
      _=∑ w∈Hset,∑ v∈Vact,(if nL2R L w v then 1 else 0) :=
            sum_congr rfl fun w _=>sum_congr rfl fun v _=>by simp [hsym v w]
      _=P_HA:=sum_congr rfl fun w _=>by rw [sum_boole];rfl
  have hsumA : P_AA+P_AH =
      ∑ v∈Vact,(2*(L3.filter fun b=>v∈b).card+(L4.filter fun b=>v∈b).card):=by
    calc P_AA+P_AH=∑ v∈Vact,(univ.filter fun w=>nL2R L v w).card:=by
            rw [← sum_add_distrib];exact sum_congr rfl fun v _=>(hpart_w v).symm
      _=∑ v∈Vact,(2*(L3.filter fun b=>v∈b).card+(L4.filter fun b=>v∈b).card) :=
            sum_congr rfl fun v _=>cNL2f L hsize hlin hcov hb4 v
  have hHH_le : P_HH≤ H*(H - 1):=by
    calc P_HH=∑ v∈Hset,(Hset.filter fun w=>nL2R L v w).card:=rfl
      _≤ ∑ v∈Hset,(Hset.erase v).card:=sum_le_sum fun v _=>card_le_card fun w hw=>by
            obtain ⟨hwH,hne,_⟩:=mem_filter.mp hw
            exact mem_erase.mpr ⟨hne.symm,hwH⟩
      _=∑ _v∈Hset,(H - 1):=sum_congr rfl fun v hv=>by rw [card_erase_of_mem hv,hH_card]
      _=H*(H - 1):=by rw [sum_const,smul_eq_mul,hH_card]
  have h2sum : 2*(P_AA+P_AH) =
      ∑ v∈Vact,(4*(L3.filter fun b=>v∈b).card+2*(L4.filter fun b=>v∈b).card):=by
    rw [hsumA,mul_sum];exact sum_congr rfl fun v _=>by omega
  change P_AA+(6*L3.card+6*L4.card)≤ _
  omega
private def sDot (lam : List (ℕ × ℕ)) (f : ℕ→ ℤ) : ℤ :=
  lam.foldl (fun acc p=>acc+(p.2 : ℤ)*f p.1) 0
private lemma sDfs (lam : List (ℕ × ℕ)) (f : ℕ→ ℤ) (init : ℤ) :
    lam.foldl (fun acc p=>acc+(p.2 : ℤ)*f p.1) init=init+sDot lam f:=by
  induction lam generalizing init with
  | nil=>simp [sDot]
  | cons p rs ih =>
    simp only [List.foldl_cons,sDot]
    rw [ih,ih (0+(p.2 : ℤ)*f p.1)]
    ring
private lemma sparseDot_sum {α : Type*} (S : Finset α) (lam : List (ℕ × ℕ)) (g : ℕ→ α→ ℤ) :
    ∑ x∈S,sDot lam (fun r=>g r x)=sDot lam (fun r=>∑ x∈S,g r x):=by
  induction lam with
  | nil=>simp [sDot]
  | cons p rs ih =>
    simp only [sDot,List.foldl_cons,zero_add]
    have hL : ∀ x∈S,rs.foldl (fun acc q=>acc+(q.2 : ℤ)*g q.1 x) ((p.2 : ℤ)*g p.1 x) =
        (p.2 : ℤ)*g p.1 x+sDot rs (fun r=>g r x):=fun x _ =>
      sDfs rs (fun r=>g r x) ((p.2 : ℤ)*g p.1 x)
    rw [sum_congr rfl hL,sum_add_distrib,← mul_sum,ih]
    rw [sDfs rs (fun r=>∑ x∈S,g r x) ((p.2 : ℤ)*∑ x∈S,g p.1 x)]
private lemma sparseDot_le (lam : List (ℕ × ℕ)) (f g : ℕ→ ℤ) (h : ∀ r,f r≤ g r) :
    sDot lam f≤ sDot lam g:=by
  induction lam with
  | nil=>simp [sDot]
  | cons p rs ih =>
    simp only [sDot,List.foldl_cons,zero_add]
    rw [sDfs,sDfs]
    have hp : (p.2 : ℤ)*f p.1≤ (p.2 : ℤ)*g p.1 :=
      mul_le_mul_of_nonneg_left (h p.1) (Int.natCast_nonneg p.2)
    linarith
private theorem fDBC
    (Vact Ac : B13) (hAc_sub : Ac⊆Vact)
    (ty : Fin 13→ ℕ)
    (X : ℕ→ ℕ) (df : ℕ→ ℕ) (d3v d4v : ℕ→ ℕ)
    (D b L3c L4c H : ℕ)
    (hPAA : ∑ v∈Ac,df (ty v)+(6*L3c+6*L4c) ≤
      ∑ v∈Vact,(4*d3v (ty v)+2*d4v (ty v))+H*(H - 1))
    (rowA : ℕ→ ℕ→ ℤ) (rowB : ℕ→ ℤ)
    (hrows : ∀ r : ℕ,∑ v∈Vact,rowA r (ty v)≤ rowB r)
    (S_lam mu : ℕ) (hS : 0 < S_lam) (lam : List (ℕ × ℕ))
    (hcol_in : ∀ v∈Ac,
      ((S_lam*X (ty v) - mu*df (ty v) : ℕ) : ℤ) +
        (mu : ℤ)*((4*d3v (ty v)+2*d4v (ty v) : ℕ) : ℤ) ≤
        sDot lam (fun r=>rowA r (ty v)))
    (hcol_out : ∀ v∈Vact,v∉Ac →
      (mu : ℤ)*((4*d3v (ty v)+2*d4v (ty v) : ℕ) : ℤ) ≤
        sDot lam (fun r=>rowA r (ty v)))
    (hrhs : sDot lam rowB+(mu : ℤ)*((H*(H - 1) : ℕ) : ℤ) ≤
      ((S_lam*D*b : ℕ) : ℤ)+(mu : ℤ)*((6*L3c+6*L4c : ℕ) : ℤ)) :
    ∑ v∈Ac,X (ty v)≤ D*b:=by
  suffices hmul : S_lam*∑ v∈Ac,X (ty v)≤ S_lam*(D*b) from
    Nat.le_of_mul_le_mul_left hmul hS
  have h1 : S_lam*∑ v∈Ac,X (ty v) ≤
      (∑ v∈Ac,(S_lam*X (ty v) - mu*df (ty v)))+mu*∑ v∈Ac,df (ty v):=by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun v _=>by omega
  have h2 : ((∑ v∈Ac,(S_lam*X (ty v) - mu*df (ty v)) : ℕ) : ℤ) +
      (mu : ℤ)*((∑ v∈Vact,(4*d3v (ty v)+2*d4v (ty v)) : ℕ) : ℤ) ≤
      sDot lam rowB:=by
    have hsplit : ∑ v∈Vact,((if v∈Ac then (S_lam*X (ty v) - mu*df (ty v) : ℕ) else 0 : ℤ) +
          (mu : ℤ)*((4*d3v (ty v)+2*d4v (ty v) : ℕ) : ℤ)) ≤
        ∑ v∈Vact,sDot lam (fun r=>rowA r (ty v)):=by
      refine sum_le_sum fun v hv=>?_
      by_cases hva : v∈Ac
      · simp only [if_pos hva];exact hcol_in v hva
      · simp only [if_neg hva,zero_add];exact hcol_out v hv hva
    have hA_eq : ∑ v∈Vact,(if v∈Ac then ((S_lam*X (ty v) - mu*df (ty v) : ℕ) : ℤ) else 0) =
        ((∑ v∈Ac,(S_lam*X (ty v) - mu*df (ty v)) : ℕ) : ℤ):=by
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hAc_sub,Nat.cast_sum]
    have hM_eq : ∑ v∈Vact,(mu : ℤ)*((4*d3v (ty v)+2*d4v (ty v) : ℕ) : ℤ) =
        (mu : ℤ)*((∑ v∈Vact,(4*d3v (ty v)+2*d4v (ty v)) : ℕ) : ℤ):=by
      rw [← mul_sum,← Nat.cast_sum]
    rw [sum_add_distrib,hA_eq,hM_eq] at hsplit
    calc _≤ ∑ v∈Vact,sDot lam (fun r=>rowA r (ty v)):=hsplit
      _=sDot lam (fun r=>∑ v∈Vact,rowA r (ty v)):=sparseDot_sum Vact lam (fun r v=>rowA r (ty v))
      _≤ sDot lam rowB:=sparseDot_le lam _ _ hrows
  have hPAA_z : ((∑ v∈Ac,df (ty v) : ℕ) : ℤ)+((6*L3c+6*L4c : ℕ) : ℤ) ≤
      ((∑ v∈Vact,(4*d3v (ty v)+2*d4v (ty v)) : ℕ) : ℤ)+((H*(H - 1) : ℕ) : ℤ):=by
    exact_mod_cast hPAA
  have h1_z : ((S_lam*∑ v∈Ac,X (ty v) : ℕ) : ℤ) ≤
      ((∑ v∈Ac,(S_lam*X (ty v) - mu*df (ty v)) : ℕ) : ℤ) +
      (mu : ℤ)*((∑ v∈Ac,df (ty v) : ℕ) : ℤ):=by
    exact_mod_cast h1
  have hmu_nn : (0 : ℤ)≤ (mu : ℤ):=Int.natCast_nonneg mu
  have hPAA_mul:=mul_le_mul_of_nonneg_left hPAA_z hmu_nn
  have hfin_z : ((S_lam*∑ v∈Ac,X (ty v) : ℕ) : ℤ)≤ ((S_lam*(D*b) : ℕ) : ℤ):=by
    have hcast : ((S_lam*D*b : ℕ) : ℤ)=((S_lam*(D*b) : ℕ) : ℤ):=by
      rw [Nat.mul_assoc]
    linarith
  exact_mod_cast hfin_z
private theorem fDI
    (Vact : B13) (ty : Fin 13→ ℕ)
    (rowA : ℕ→ ℕ→ ℤ) (rowB : ℕ→ ℤ)
    (hrows : ∀ r : ℕ,∑ v∈Vact,rowA r (ty v)≤ rowB r)
    (lam : List (ℕ × ℕ))
    (hcol : ∀ v∈Vact,0≤ sDot lam (fun r=>rowA r (ty v)))
    (hrhs : sDot lam rowB < 0) :
    False:=by
  have h1 : (0 : ℤ)≤ ∑ v∈Vact,sDot lam (fun r=>rowA r (ty v)) :=
    sum_nonneg fun v hv=>hcol v hv
  have h2 : ∑ v∈Vact,sDot lam (fun r=>rowA r (ty v))≤ sDot lam rowB:=by
    rw [sparseDot_sum Vact lam (fun r v=>rowA r (ty v))]
    exact sparseDot_le lam _ _ hrows
  linarith
private def cS {L3 : Finset B13} {k : ℕ} (c3 : ↑L3→ Fin k) (c : Fin k) : B13 :=
  univ.filter fun v : Fin 13=>∃ A : ↑L3,c3 A=c∧v∈A.1
private lemma mcS {L3 : Finset B13} {k : ℕ} {c3 : ↑L3→ Fin k} {c : Fin k} {v : Fin 13} :
    v∈cS c3 c↔∃ A : ↑L3,c3 A=c∧v∈A.1:=by
  simp [cS]
private lemma sNEq (n : ℕ) (f : ℕ→ ℕ) :
    sumNat n f=∑ i : Fin n,f i.1:=by
  induction n with
  | zero=>simp [sumNat]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [← ih]
    unfold sumNat
    rw [List.range_succ,List.foldl_append]
    simp
private def pGPB {m : ℕ} (allow pairG : Finset (Fin m)) (c : Fin m) : ℕ :=
  let bef:=(allow.filter fun j=>j.1 < c.1).card
  let befPG:=(allow.filter fun j=>j.1 < c.1∧j∈pairG).card
  if c∈pairG then bef - befPG else (bef - befPG)+min 1 befPG
private lemma future_slack_pairgroup {m : ℕ} (Sch allow pairG : Finset (Fin m)) (nd : ℕ) (c : Fin m)
    (hsub : Sch⊆allow) (hcard : Sch.card=nd) (hpg : (Sch∩pairG).card≤ 1) (hc : c∈Sch) :
    nd - 1 - (Sch.filter fun j=>c.1 < j.1).card≤ min (nd - 1) (pGPB allow pairG c):=by
  let Slt:=Sch.filter fun j=>j.1 < c.1
  let Sgt:=Sch.filter fun j=>c.1 < j.1
  have hpart_Sch : Slt.card+1+Sgt.card=Sch.card:=by
    have hdj1 : Disjoint Slt {c}:=disjoint_left.mpr fun j h1 h2=>by
      have:=(mem_filter.mp h1).2;rw [mem_singleton.mp h2] at this;omega
    have hdj2 : Disjoint (Slt∪{c}) Sgt:=disjoint_left.mpr fun j h1 h2=>by
      have hgt:=(mem_filter.mp h2).2
      rcases mem_union.mp h1 with hlt | heq
      · have:=(mem_filter.mp hlt).2;omega
      · rw [mem_singleton.mp heq] at hgt;omega
    have hu : (Slt∪{c})∪Sgt=Sch:=by
      ext j;simp only [Slt,Sgt,mem_union,mem_filter,mem_singleton]
      constructor
      · rintro ((⟨hj,_⟩ | rfl) | ⟨hj,_⟩);exact hj;exact hc;exact hj
      · intro hj
        rcases lt_trichotomy j.1 c.1 with h1 | h2 | h3
        · exact Or.inl (Or.inl ⟨hj,h1⟩)
        · exact Or.inl (Or.inr (Fin.ext h2))
        · exact Or.inr ⟨hj,h3⟩
    rw [← hu,card_union_of_disjoint hdj2,card_union_of_disjoint hdj1,card_singleton]
  have hSlt_eq : nd - 1 - Sgt.card=Slt.card:=by omega
  rw [hSlt_eq]
  refine le_min (by omega) ?_
  have hpart_lt : (Slt \ pairG).card+(Slt∩pairG).card=Slt.card:=by
    rw [← card_union_of_disjoint (disjoint_sdiff_inter _ _),sdiff_union_inter]
  have hA_part : (allow.filter fun j=>j.1 < c.1∧j∉pairG).card +
      (allow.filter fun j=>j.1 < c.1∧j∈pairG).card =
      (allow.filter fun j=>j.1 < c.1).card:=by
    have hd : Disjoint (allow.filter fun j=>j.1 < c.1∧j∉pairG)
        (allow.filter fun j=>j.1 < c.1∧j∈pairG) :=
      disjoint_left.mpr fun j h1 h2=>(mem_filter.mp h1).2.2 (mem_filter.mp h2).2.2
    rw [← card_union_of_disjoint hd];congr 1
    ext j;simp only [mem_union,mem_filter];tauto
  have h1 : (Slt \ pairG).card≤ (allow.filter fun j=>j.1 < c.1∧j∉pairG).card :=
    card_le_card fun j hj=>by
      have hjS:=(mem_sdiff.mp hj).1;have hjnp:=(mem_sdiff.mp hj).2
      exact mem_filter.mpr ⟨hsub (mem_filter.mp hjS).1,(mem_filter.mp hjS).2,hjnp⟩
  dsimp only [pGPB]
  split_ifs with hcpg
  · have h2 : (Slt∩pairG).card=0:=by
      rw [card_eq_zero,eq_empty_iff_forall_notMem]
      intro j hj
      have hjlt : j.1 < c.1:=(mem_filter.mp (mem_inter.mp hj).1).2
      have hne : j≠c:=fun h=>by rw [h] at hjlt;omega
      have hsub2 : ({j,c} : Finset (Fin m))⊆Sch∩pairG :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp hj).1).1,(mem_inter.mp hj).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hc,hcpg⟩))
      have:=(card_pair hne).symm ▸ card_le_card hsub2;omega
    omega
  · have h2a : (Slt∩pairG).card≤ 1 :=
      (card_le_card fun j hj=>mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp hj).1).1,(mem_inter.mp hj).2⟩).trans hpg
    have h2b : (Slt∩pairG).card≤ (allow.filter fun j=>j.1 < c.1∧j∈pairG).card :=
      card_le_card fun j hj=>mem_filter.mpr ⟨hsub (mem_filter.mp (mem_inter.mp hj).1).1,
        (mem_filter.mp (mem_inter.mp hj).1).2,(mem_inter.mp hj).2⟩
    omega
private def cFT (m nTF D : ℕ) (ndv : ℕ→ ℕ)
    (allowB pairGB : ℕ→ ℕ→ Bool) (avfT prevT scT XT : ℕ→ ℕ→ ℕ) : Bool :=
  Nat.blt 0 D &&
  (List.range nTF).all fun i =>
    Nat.ble (D*ndv i) (sumNat m (fun c=>XT i c)) &&
    Nat.ble (sumNat m (fun c=>if pairGB i c then XT i c else 0)) D &&
    (List.range m).all fun c =>
      Nat.ble (XT i c) D &&
      if allowB i c then
        Nat.blt 0 (scT i c) &&
        Nat.ble (scT i c+prevT i c) (avfT i c) &&
        Nat.beq (prevT i c) (min (ndv i - 1) (pGPN (allowB i) (pairGB i) c))
      else
        Nat.beq (XT i c) 0&&Nat.beq (scT i c) 0
private lemma degI13 (L : Finset B13)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (hb4 : ∀ b∈L,b.card≤ 4) (v : Fin 13) :
    (L.filter fun e=>e.card=2∧v∈e).card +
    2*((L.filter fun b=>3≤ b.card).filter fun b=>v∈b).card +
    ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card=12:=by
  let Lv:=L.filter fun b=>v∈b
  have hpart : univ.erase v=Lv.biUnion fun b=>b.erase v:=by
    ext u
    simp only [mem_erase,mem_univ,and_true,mem_biUnion,Lv,mem_filter]
    constructor
    · intro huv
      obtain ⟨e,heL,hve,hue⟩:=hcov v u huv.symm
      exact ⟨e,⟨heL,hve⟩,huv,hue⟩
    · rintro ⟨e,_,huv,_⟩;exact huv
  have hdisj : (Lv : Set B13).PairwiseDisjoint (fun b=>b.erase v):=by
    intro a ha b hb hab
    show Disjoint _ _;rw [Finset.disjoint_left]
    intro u hua hub
    have huv : u≠v:=(mem_erase.mp hua).1
    have hsub : ({v,u} : B13)⊆a∩b :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2,(mem_filter.mp hb).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hua).2,(mem_erase.mp hub).2⟩))
    have hc:=card_le_card hsub;rw [card_pair huv.symm] at hc
    have:=hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab
    omega
  have hsum12 : ∑ b∈Lv,(b.card - 1)=12:=by
    have h1:=congrArg Finset.card hpart
    rw [card_erase_of_mem (mem_univ v),card_univ,Fintype.card_fin,card_biUnion hdisj] at h1
    rw [show (12 : ℕ)=13 - 1 by rfl,h1]
    exact sum_congr rfl fun b hb=>(card_erase_of_mem (mem_filter.mp hb).2).symm
  have hsplit : ∑ b∈Lv,(b.card - 1) =
      (Lv.filter fun b=>b.card=2).card +
      2*(Lv.filter fun b=>3≤ b.card).card +
      (Lv.filter fun b=>b.card=4).card:=by
    have hpt : ∀ b∈Lv,b.card - 1 =
        (if b.card=2 then 1 else 0) +
        (if 3≤ b.card then 2 else 0) +
        (if b.card=4 then 1 else 0):=fun b hb=>by
      have h2:=hsize b (mem_filter.mp hb).1
      have h4:=hb4 b (mem_filter.mp hb).1
      split_ifs <;> omega
    rw [sum_congr rfl hpt,sum_add_distrib,sum_add_distrib]
    have h1 : ∑ b∈Lv,(if b.card=2 then 1 else 0)=(Lv.filter fun b=>b.card=2).card:=by
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    have h2 : ∑ b∈Lv,(if 3≤ b.card then 2 else 0)=2*(Lv.filter fun b=>3≤ b.card).card:=by
      rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
    have h3 : ∑ b∈Lv,(if b.card=4 then 1 else 0)=(Lv.filter fun b=>b.card=4).card:=by
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    rw [h1,h2,h3]
  have heq2 : Lv.filter (fun b=>b.card=2)=L.filter fun e=>e.card=2∧v∈e:=by
    ext b;simp [Lv];tauto
  have heq3 : Lv.filter (fun b=>3≤ b.card)=(L.filter fun b=>3≤ b.card).filter fun b=>v∈b:=by
    ext b;simp [Lv];tauto
  have heq4 : Lv.filter (fun b=>b.card=4)=(L.filter fun b=>b.card=4).filter fun b=>v∈b:=by
    ext b;simp [Lv];tauto
  rw [← heq2,← heq3,← heq4];omega
set_option maxHeartbeats 1200000 in
private theorem cDFTC (L : Finset B13)
    (hMcore : ∃ M⊆L,(∀ a∈L.filter fun b=>3≤ b.card,a∈M)∧
      (∀ a∈M,13≤ ((M.erase a).filter fun b=>(a∩b).Nonempty).card)∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b=>3≤ b.card)→ Fin k) (N : Fin k→ Finset B13),
        (∀ A B,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)∧
        (∀ c,∀ e₁∈N c,∀ e₂∈N c,e₁≠e₂→ Disjoint e₁ e₂)∧
        (∀ A e,e∈N (c3 A)→ Disjoint A.1 e)∧
        (∀ v,k+((M.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N).card≤ 13)∧
        ∀ B,B⊆univ.filter (fun v =>
            k+((M.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N).card=13) →
          B.Nonempty →
          ∃ x∈B,(((M.filter fun e=>e.card=2) \ univ.biUnion N).filter
            fun e=>x∈e∧e⊆B).card≤ 1)
    (m : ℕ) (hm_le : m+1≤ 12) (aSS : Bool)
    (c3 : ↑(L.filter fun b=>3≤ b.card)→ Fin (m+1))
    (hc3 : ∀ A B,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)
    (cAct : Fin m→ Fin (m+1)) (hcAct_inj : Function.Injective cAct)
    (c_last : Fin (m+1)) (hcAct_ne : ∀ i : Fin m,cAct i≠c_last)
    (ws : Fin m→ ℕ) (hws : ∀ c : Fin m,(cS c3 (cAct c)).card=ws c)
    (hSl_lt : aSS=true→ (cS c3 c_last).card < 13 - m)
    (vstar : Option (Fin 13)) (Vact : B13)
    (nTF D : ℕ) (ty : Fin 13→ ℕ) (hty_lt : ∀ v∈Vact,ty v < nTF)
    (ndv : ℕ→ ℕ) (allowB pairGB : ℕ→ ℕ→ Bool) (avfT prevT scT XT : ℕ→ ℕ→ ℕ)
    (hFlow : cFT m nTF D ndv allowB pairGB avfT prevT scT XT=true)
    (hnd_Vact : ∀ v∈Vact,
      (L.filter fun e=>e.card=2∧v∈e).card - ndv (ty v) ≤
        if vstar=some v then
          (if v∈cS c3 c_last then 12 - m else (if aSS then 13 - m else 12 - m))
        else (if v∈cS c3 c_last then 11 - m else 12 - m))
    (hnd_out : ∀ v : Fin 13,v∉Vact →
      (L.filter fun e=>e.card=2∧v∈e).card ≤
        if vstar=some v then
          (if v∈cS c3 c_last then 12 - m else (if aSS then 13 - m else 12 - m))
        else (if v∈cS c3 c_last then 11 - m else 12 - m))
    (hallow_disj : ∀ v∈Vact,∀ c : Fin m,allowB (ty v) c.1=true→ v∉cS c3 (cAct c))
    (havf : ∀ v∈Vact,∀ c : Fin m,allowB (ty v) c.1=true →
      avfT (ty v) c.1≤ (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS c3 (cAct c))).card)
    (hcap : ∀ c : Fin m,∀ b : ℕ,1≤ b→ b < 13 - ws c →
      ¬ ((13 - ws c) % 2=0∧b=13 - ws c - 1) →
      ∑ v∈Vact.filter (fun v=>allowB (ty v) c.1=true∧
        (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS c3 (cAct c))).card -
          prevT (ty v) c.1≤ b),
        XT (ty v) c.1≤ D*b) :
    False:=by
  let Slast : B13:=cS c3 c_last
  let d2 (v : Fin 13) : ℕ:=(L.filter fun e=>e.card=2∧v∈e).card
  let avail (v : Fin 13) (c : Fin m) : ℕ :=
    (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS c3 (cAct c))).card
  unfold cFT at hFlow
  simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,List.all_eq_true,List.mem_range] at hFlow
  obtain ⟨hDpos,hFlow_i⟩:=hFlow
  let need (v : Fin 13) : ℕ:=if v∈Vact then ndv (ty v) else 0
  let allow (v : Fin 13) : Finset (Fin m) :=
    univ.filter fun c : Fin m=>v∈Vact∧allowB (ty v) c.1=true
  let forb (v : Fin 13) : Finset (Fin m):=univ \ allow v
  let pairG (v : Fin 13) : Finset (Fin m) :=
    univ.filter fun c : Fin m=>v∈Vact∧pairGB (ty v) c.1=true
  let sc (v : Fin 13) (c : Fin m) : ℕ :=
    if v∈Vact∧allowB (ty v) c.1=true then avail v c - prevT (ty v) c.1 else 0
  let X (v : Fin 13) (c : Fin m) : ℕ:=if v∈Vact then XT (ty v) c.1 else 0
  let evenFree (c : Fin m) : ℕ:=if (13 - ws c) % 2=0 then 13 - ws c - 1 else 0
  have hX_le : ∀ v c,X v c≤ D:=fun v c=>by
    dsimp only [X];split_ifs with hv
    · exact ((hFlow_i (ty v) (hty_lt v hv)).2 c.1 c.2).1
    · omega
  have hX_forb : ∀ v c,c∈forb v→ X v c=0:=fun v c hc=>by
    dsimp only [X];split_ifs with hv
    · have hna : allowB (ty v) c.1=false:=by
        have hnot : c∉allow v:=(mem_sdiff.mp hc).2
        cases h : allowB (ty v) c.1
        · rfl
        · exfalso;exact hnot (mem_filter.mpr ⟨mem_univ _,hv,h⟩)
      have hc0:=((hFlow_i (ty v) (hty_lt v hv)).2 c.1 c.2).2
      rw [hna] at hc0
      simp only [Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Nat.beq_eq] at hc0
      exact hc0.1
    · rfl
  have hX_pair : ∀ v,∑ c∈pairG v,X v c≤ D:=fun v=>by
    by_cases hv : v∈Vact
    · have h1:=(hFlow_i (ty v) (hty_lt v hv)).1.2
      rw [sNEq] at h1
      have hEq : ∑ c∈pairG v,X v c=∑ c : Fin m,if pairGB (ty v) c.1=true then XT (ty v) c.1 else 0:=by
        symm;rw [← sum_filter]
        refine sum_congr ?_ fun c _=>by dsimp only [X];rw [if_pos hv]
        ext c;simp [pairG,hv]
      rw [hEq];exact h1
    · have hemp : pairG v=∅:=eq_empty_iff_forall_notMem.mpr fun c hc=>hv (mem_filter.mp hc).2.1
      rw [hemp,sum_empty];omega
  have hX_dem : ∀ v,D*need v≤ ∑ c : Fin m,X v c:=fun v=>by
    by_cases hv : v∈Vact
    · have h1:=(hFlow_i (ty v) (hty_lt v hv)).1.1
      rw [sNEq] at h1
      dsimp only [need,X];rw [if_pos hv];simpa [hv] using h1
    · dsimp only [need];rw [if_neg hv,mul_zero];exact Nat.zero_le _
  have hX_cap : ∀ c : Fin m,∀ b : ℕ,b≤ 13 →
      ∑ v∈univ.filter (fun v : Fin 13=>min 13 (sc v c)≤ b),X v c ≤
        D*cumCap evenFree c b:=fun c b hb13=>by
    let Fset:=univ.filter fun v : Fin 13=>min 13 (sc v c)≤ b
    let Fsub:=Vact.filter fun v : Fin 13=>allowB (ty v) c.1=true∧min 13 (avail v c - prevT (ty v) c.1)≤ b
    have hsum_eq : ∑ v∈Fset,X v c=∑ v∈Fsub,XT (ty v) c.1:=by
      have h1 : ∑ v∈Fset,X v c=∑ v∈Fset.filter (fun v=>v∈Vact∧allowB (ty v) c.1=true),X v c:=by
        symm;refine sum_subset (filter_subset _ _) fun v hvF hnot=>?_
        by_cases hv : v∈Vact
        · have hna : allowB (ty v) c.1=false:=by
            cases h : allowB (ty v) c.1;rfl;exact absurd (mem_filter.mpr ⟨hvF,hv,h⟩) hnot
          have hc0:=((hFlow_i (ty v) (hty_lt v hv)).2 c.1 c.2).2
          rw [hna] at hc0
          simp only [Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Nat.beq_eq] at hc0
          dsimp only [X];rw [if_pos hv];exact hc0.1
        · dsimp only [X];rw [if_neg hv]
      rw [h1]
      refine sum_congr ?_ fun v hv=>by dsimp only [X];rw [if_pos (mem_filter.mp hv).1]
      ext v;simp only [Fset,Fsub,mem_filter,mem_univ,true_and];constructor
      · rintro ⟨hsc,hv,hal⟩;refine ⟨hv,hal,?_⟩;dsimp only [sc] at hsc;rw [if_pos ⟨hv,hal⟩] at hsc;exact hsc
      · rintro ⟨hv,hal,hsc⟩;refine ⟨?_,hv,hal⟩;dsimp only [sc];rw [if_pos ⟨hv,hal⟩];exact hsc
    rw [hsum_eq]
    by_cases hb0 : b=0
    · subst hb0
      have hemp : Fsub=∅:=eq_empty_iff_forall_notMem.mpr fun v hv=>by
        obtain ⟨hvA,hal,hle0⟩:=mem_filter.mp hv
        have hc0:=((hFlow_i (ty v) (hty_lt v hvA)).2 c.1 c.2).2
        rw [hal] at hc0
        simp only [↓reduceIte,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,Nat.beq_eq] at hc0
        have hav:=havf v hvA c hal;dsimp only [avail] at hle0;omega
      rw [hemp,sum_empty];exact Nat.zero_le _
    · have hb_ge1 : 1≤ b:=Nat.pos_of_ne_zero hb0
      have hcard_Fsub : Fsub.card≤ 13 - ws c:=by
        have hsub : Fsub⊆univ \ cS c3 (cAct c):=fun v hv=>by
          obtain ⟨hvA,hal,_⟩:=mem_filter.mp hv
          exact mem_sdiff.mpr ⟨mem_univ _,hallow_disj v hvA c hal⟩
        calc Fsub.card≤ (univ \ cS c3 (cAct c)).card:=card_le_card hsub
          _=13 - ws c:=by rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,hws c]
      have htriv : ∑ v∈Fsub,XT (ty v) c.1≤ D*(13 - ws c):=by
        calc ∑ v∈Fsub,XT (ty v) c.1
            ≤ ∑ _v∈Fsub,D:=sum_le_sum fun v hv=>((hFlow_i (ty v) (hty_lt v (mem_filter.mp hv).1)).2 c.1 c.2).1
          _=D*Fsub.card:=by rw [sum_const,smul_eq_mul,mul_comm]
          _≤ D*(13 - ws c):=Nat.mul_le_mul_left D hcard_Fsub
      by_cases hge : 13 - ws c≤ b
      · exact htriv.trans (Nat.mul_le_mul_left D (by dsimp only [cumCap];omega))
      · have hlt : b < 13 - ws c:=by omega
        by_cases hev_skip : (13 - ws c) % 2=0∧b=13 - ws c - 1
        · have hcc : cumCap evenFree c b=13 - ws c:=by
            have h1:=hev_skip.1;have h2:=hev_skip.2;dsimp only [cumCap,evenFree];split_ifs <;> omega
          rw [hcc];exact htriv
        · have hcc : b≤ cumCap evenFree c b:=by dsimp only [cumCap];split_ifs <;> omega
          have hFsub_eq : Fsub=Vact.filter (fun v=>allowB (ty v) c.1=true∧avail v c - prevT (ty v) c.1≤ b):=by
            ext v;simp only [Fsub,mem_filter]
            exact ⟨fun ⟨h1,h2,h3⟩=>⟨h1,h2,by omega⟩,fun ⟨h1,h2,h3⟩=>⟨h1,h2,by omega⟩⟩
          rw [hFsub_eq]
          exact (hcap c b hb_ge1 hlt hev_skip).trans (Nat.mul_le_mul_left D hcc)
  obtain ⟨Sch,hSch_card,hSch_disj,hSch_pg,hSch_cap⟩ :=
    eSSPIF need forb pairG sc evenFree D hDpos X
      hX_le hX_forb hX_pair hX_dem hX_cap
  have hSch_allow : ∀ v,Sch v⊆allow v:=fun v c hc=>by
    have hnf : c∉forb v:=disjoint_left.mp (hSch_disj v) hc
    by_contra hna;exact hnf (mem_sdiff.mpr ⟨mem_univ _,hna⟩)
  let A (c : Fin m) : B13:=univ.filter fun v : Fin 13=>c∈Sch v
  have hsc_le_dyn : ∀ (c : Fin m) (v : Fin 13),c∈Sch v →
      0 < sc v c∧
      sc v c≤ avail v c - min (univ.filter fun t' : Fin m=>t'.1 < c.1∧v∉cS c3 (cAct t')).card
        (need v - 1 - (univ.filter fun t' : Fin m=>c.1 < t'.1∧v∈A t').card):=fun c v hcSch=>by
    have hcal : c∈allow v:=hSch_allow v hcSch
    have hvA : v∈Vact:=(mem_filter.mp hcal).2.1
    have halc : allowB (ty v) c.1=true:=(mem_filter.mp hcal).2.2
    have hfc:=((hFlow_i (ty v) (hty_lt v hvA)).2 c.1 c.2).2
    rw [halc] at hfc
    simp only [↓reduceIte,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,Nat.beq_eq] at hfc
    obtain ⟨⟨hsc_pos,hsc_prev_le⟩,hprev_eq⟩:=hfc
    have hsc_val : sc v c=avail v c - prevT (ty v) c.1:=by dsimp only [sc];rw [if_pos ⟨hvA,halc⟩]
    have hav:=havf v hvA c halc
    refine ⟨by rw [hsc_val];dsimp only [avail];omega,?_⟩
    have hfut:=future_slack_pairgroup (Sch v) (allow v) (pairG v) (need v) c
      (hSch_allow v) (hSch_card v) (hSch_pg v) hcSch
    have hfut_eq : (Sch v).filter (fun j : Fin m=>c.1 < j.1) =
        univ.filter fun t' : Fin m=>c.1 < t'.1∧v∈A t':=by
      ext j;simp only [A,mem_filter,mem_univ,true_and,and_comm]
    rw [hfut_eq] at hfut
    have hbef_eq : ((allow v).filter fun j : Fin m=>j.1 < c.1).card =
        sumNat c.1 fun j=>if allowB (ty v) j then 1 else 0:=by
      rw [sNEq,← sum_filter,sum_const,smul_eq_mul,mul_one]
      refine card_bij (fun j hj=>(⟨j.1,(mem_filter.mp hj).2⟩ : Fin c.1)) ?_ ?_ ?_
      · intro j hj;exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_filter.mp hj).1).2.2⟩
      · intro a _ b _ h;exact Fin.ext (Fin.mk.inj h)
      · intro j hj;exact ⟨⟨j.1,by have:=j.2;have:=c.2;omega⟩,
          mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hvA,(mem_filter.mp hj).2⟩,j.2⟩,Fin.ext rfl⟩
    have hbefPG_eq : ((allow v).filter fun j : Fin m=>j.1 < c.1∧j∈pairG v).card =
        sumNat c.1 fun j=>if allowB (ty v) j&&pairGB (ty v) j then 1 else 0:=by
      rw [sNEq,← sum_filter,sum_const,smul_eq_mul,mul_one]
      refine card_bij (fun j hj=>(⟨j.1,(mem_filter.mp hj).2.1⟩ : Fin c.1)) ?_ ?_ ?_
      · intro j hj;exact mem_filter.mpr ⟨mem_univ _,Bool.and_eq_true_iff.mpr
          ⟨(mem_filter.mp (mem_filter.mp hj).1).2.2,(mem_filter.mp (mem_filter.mp hj).2.2).2.2⟩⟩
      · intro a _ b _ h;exact Fin.ext (Fin.mk.inj h)
      · intro j hj
        have hba:=Bool.and_eq_true_iff.mp (mem_filter.mp hj).2
        exact ⟨⟨j.1,by have:=j.2;have:=c.2;omega⟩,
          mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hvA,hba.1⟩,j.2,mem_filter.mpr ⟨mem_univ _,hvA,hba.2⟩⟩,Fin.ext rfl⟩
    have hpg_iff : c∈pairG v↔pairGB (ty v) c.1=true:=by simp [pairG,hvA]
    have hprev_match : prevT (ty v) c.1=min (need v - 1) (pGPB (allow v) (pairG v) c):=by
      rw [hprev_eq];dsimp only [need,pGPN,pGPB];rw [if_pos hvA,hbef_eq,hbefPG_eq]
      by_cases hpg : pairGB (ty v) c.1=true
      · rw [if_pos hpg,if_pos (hpg_iff.mpr hpg)]
      · rw [if_neg hpg,if_neg (fun h=>hpg (hpg_iff.mp h))]
    have hmin_le : min (univ.filter fun t' : Fin m=>t'.1 < c.1∧v∉cS c3 (cAct t')).card
        (need v - 1 - (univ.filter fun t' : Fin m=>c.1 < t'.1∧v∈A t').card) ≤
        prevT (ty v) c.1:=by
      rw [hprev_match];exact (min_le_right _ _).trans hfut
    rw [hsc_val];dsimp only [avail] at hav ⊢;omega
  have hprec:=bPDFE L (cS c3) cAct hcAct_inj need A
    (fun c=>disjoint_left.mpr fun v hvA hvS=>by
      have hcal:=hSch_allow v (mem_filter.mp hvA).2
      exact hallow_disj v (mem_filter.mp hcal).2.1 c (mem_filter.mp hcal).2.2 hvS)
    (fun v=>by
      have : (univ.filter fun c : Fin m=>v∈A c)=Sch v:=by ext c;simp [A]
      rw [this,hSch_card v])
    (fun c=>by
      let U:=univ \ cS c3 (cAct c)
      have hU_card : U.card=13 - ws c:=by rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,hws c]
      have hAU : A c⊆U:=fun v hv=>mem_sdiff.mpr ⟨mem_univ _,fun hvS=>by
        have hcal:=hSch_allow v (mem_filter.mp hv).2
        exact hallow_disj v (mem_filter.mp hcal).2.1 c (mem_filter.mp hcal).2.2 hvS⟩
      by_cases hUev : U.card % 2=0
      · refine eSEe (A c) U (fun v=>sc v c) hAU hUev (fun b hb=>by
          have h1:=hSch_cap c b;have hblt : b < 13 - ws c - 1:=by rw [hU_card] at hb;omega
          have hev_c : (13 - ws c) % 2=0:=hU_card ▸ hUev
          simp only [evenFree,cumCap,hev_c,ite_true] at h1;split_ifs at h1 <;> omega)
          |>.imp fun r ⟨f,hfi,hAf,hfsc⟩=>⟨f,hfi,hAf,fun j=>by
            have hfjA : f j∈A c:=hAf ▸ mem_image.mpr ⟨j,mem_univ _,rfl⟩
            have h1:=hfsc j;have ⟨hpos,hdyn⟩:=hsc_le_dyn c (f j) (mem_filter.mp hfjA).2
            rw [if_pos hUev]
            have hav_eq : ((L.filter fun e=>e.card=2∧f j∈e).filter fun e=>Disjoint e (cS c3 (cAct c))).card =
                avail (f j) c:=by dsimp only [avail];apply congrArg Finset.card;ext e;simp only [mem_filter,and_assoc]
            rw [hav_eq]
            have hle_sub:=h1.trans hdyn
            have hmin_pos : 0 < min (j.1+1) (U.card - 1):=by have:=card_pos.mpr ⟨f j,hAU hfjA⟩;omega
            exact (fun a b d (ha : 0 < a) (h : a≤ d - b)=>(by omega : a+b≤ d)) _ _ _ hmin_pos hle_sub⟩
      · refine exists_staircase_enum (A c) (fun v=>sc v c) (fun b=>by
          have h1:=hSch_cap c b;have hnev_c : ¬ (13 - ws c) % 2=0:=hU_card ▸ hUev
          simp only [evenFree,cumCap,hnev_c,ite_false] at h1;split_ifs at h1 <;> omega)
          |>.imp fun r ⟨f,hfi,hAf,hfsc⟩=>⟨f,hfi,hAf,fun j=>by
            have hfjA : f j∈A c:=hAf ▸ mem_image.mpr ⟨j,mem_univ _,rfl⟩
            have h1:=hfsc j;have ⟨_,hdyn⟩:=hsc_le_dyn c (f j) (mem_filter.mp hfjA).2
            rw [if_neg hUev]
            have hav_eq : ((L.filter fun e=>e.card=2∧f j∈e).filter fun e=>Disjoint e (cS c3 (cAct c))).card =
                avail (f j) c:=by dsimp only [avail];apply congrArg Finset.card;ext e;simp only [mem_filter,and_assoc]
            rw [hav_eq]
            exact (fun a b d (ha : 0 < a) (h : a≤ d - b)=>(by omega : a+b≤ d)) _ _ _ (Nat.succ_pos j.1) (h1.trans hdyn)⟩)
  obtain ⟨N0,hN0_sub,hN0_match,hN0_disjS,_,hN0_empty,hN0_cov⟩:=hprec
  have hN0_last : N0 c_last=∅:=hN0_empty c_last fun i=>hcAct_ne i
  have hN0_disjB : ∀ A : ↑(L.filter fun b=>3≤ b.card),∀ e∈N0 (c3 A),Disjoint A.1 e:=fun A e he =>
    (hN0_disjS (c3 A) e he).symm.mono_left (fun x hx=>mcS.mpr ⟨A,rfl,hx⟩)
  have hrem_le : ∀ v : Fin 13,((L.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N0).card ≤
      d2 v - need v:=fun v=>by
    have hc:=hN0_cov v
    have hpart : ((L.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N0).card +
        ((L.filter fun e=>e.card=2∧v∈e)∩univ.biUnion N0).card=d2 v:=by
      rw [← card_union_of_disjoint (disjoint_sdiff_inter _ _),sdiff_union_inter]
    omega
  have hrem_bound : ∀ v : Fin 13,((L.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N0).card ≤
      if vstar=some v then
        (if v∈Slast then 12 - m else (if aSS then 13 - m else 12 - m))
      else (if v∈Slast then 11 - m else 12 - m):=fun v=>by
    have h1:=hrem_le v
    by_cases hvA : v∈Vact
    · have h2:=hnd_Vact v hvA;dsimp only [need,d2,Slast] at h1 h2 ⊢;rw [if_pos hvA] at h1;exact h1.trans h2
    · have h2:=hnd_out v hvA;dsimp only [need,d2,Slast] at h1 h2 ⊢;rw [if_neg hvA,Nat.sub_zero] at h1;exact h1.trans h2
  cases hvs : vstar with
  | none =>
    exact cKS1 L hMcore (m+1) (by omega) c3 hc3 c_last (0 : Fin 13) N0
      hN0_sub hN0_match hN0_disjB hN0_last
      (fun v=>by have h:=hrem_bound v;rw [hvs,if_neg (by simp)] at h;split_ifs at h <;> omega)
      (fun A hAc v hv _=>by
        have h:=hrem_bound v;have hsl : v∈Slast:=mcS.mpr ⟨A,hAc,hv⟩
        rw [hvs,if_neg (by simp),if_pos hsl] at h;omega)
  | some s =>
    by_cases hsSl : s∈Slast
    · exact cKS1 L hMcore (m+1) (by omega) c3 hc3 c_last s N0
        hN0_sub hN0_match hN0_disjB hN0_last
        (fun v=>by
          have h:=hrem_bound v;rw [hvs] at h
          by_cases hvs' : v=s
          · subst hvs';rw [if_pos rfl,if_pos hsSl] at h;omega
          · rw [if_neg (by simp [Ne.symm hvs'])] at h;split_ifs at h <;> omega)
        (fun A hAc v hv hvs'=>by
          have h:=hrem_bound v;have hsl : v∈Slast:=mcS.mpr ⟨A,hAc,hv⟩
          rw [hvs,if_neg (by simp [Ne.symm hvs']),if_pos hsl] at h;omega)
    · by_cases ha : aSS=true
      · exact cKSS L hMcore (m+1) (by omega) c3 hc3 c_last s
          (fun A hAc hsA=>hsSl (mcS.mpr ⟨A,hAc,hsA⟩))
          (by
            have heq : (univ.filter fun v : Fin 13 =>
                ∃ A : ↑(L.filter fun b=>3≤ b.card),c3 A=c_last∧v∈A.1)=Slast:=by
              ext v;simp only [mem_filter,mem_univ,true_and,Slast,mcS]
            rw [heq];have:=hSl_lt ha;dsimp only [Slast] at *;omega)
          N0 hN0_sub hN0_match hN0_disjB hN0_last
          (by have h:=hrem_bound s;rw [hvs,if_pos rfl,if_neg hsSl,ha] at h;simpa using h)
          (fun v hvs'=>by
            have h:=hrem_bound v;rw [hvs,if_neg (by simp [Ne.symm hvs'])] at h;split_ifs at h <;> omega)
          (fun A hAc v hv=>by
            have h:=hrem_bound v;have hsl : v∈Slast:=mcS.mpr ⟨A,hAc,hv⟩
            have hvs' : v≠s:=fun h=>hsSl (h ▸ hsl)
            rw [hvs,if_neg (by simp [Ne.symm hvs']),if_pos hsl] at h;omega)
      · have haf : aSS=false:=Bool.eq_false_iff.mpr ha
        exact cKS1 L hMcore (m+1) (by omega) c3 hc3 c_last (0 : Fin 13) N0
          hN0_sub hN0_match hN0_disjB hN0_last
          (fun v=>by
            have h:=hrem_bound v;rw [hvs,haf] at h
            by_cases hvs' : v=s
            · subst hvs';rw [if_pos rfl,if_neg hsSl] at h;simpa using h
            · rw [if_neg (by simp [Ne.symm hvs'])] at h;split_ifs at h <;> omega)
          (fun A hAc v hv _=>by
            have h:=hrem_bound v;have hsl : v∈Slast:=mcS.mpr ⟨A,hAc,hv⟩
            have hvs' : v≠s:=fun h=>hsSl (h ▸ hsl)
            rw [hvs,if_neg (by simp [Ne.symm hvs']),if_pos hsl] at h;omega)
set_option maxHeartbeats 600000 in
private theorem hL3b (L : Finset B13)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (hb4 : ∀ b∈L,b.card≤ 4)
    (Vact : B13) (q : ℕ) :
    let L3:=L.filter fun b=>3≤ b.card
    let L4:=L.filter fun b=>b.card=4
    let H:=13 - Vact.card
    2*q*(3*L3.card+L4.card) ≤
      q*(q+1)*L3.card+2*q*∑ v∈Vact,(L3.filter fun b=>v∈b).card+H*(H - 1):=by
  intro L3 L4 H
  let Hset : B13:=univ \ Vact
  have hH_card : Hset.card=H:=by rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin]
  have htot_d3 : ∑ v∈Vact,(L3.filter fun b=>v∈b).card +
      ∑ v∈Hset,(L3.filter fun b=>v∈b).card=3*L3.card+L4.card:=by
    have hu : (univ : B13)=Vact∪Hset:=by ext x;simp [Hset]
    rw [← sum_union disjoint_sdiff_self_right,← hu]
    have hsum_deg : ∑ v : Fin 13,(L3.filter fun b=>v∈b).card=∑ b∈L3,b.card:=by
      calc ∑ v : Fin 13,(L3.filter fun b=>v∈b).card
          = ∑ v : Fin 13,∑ b∈L3,(if v∈b then 1 else 0):=sum_congr rfl fun v _=>by rw [sum_boole];rfl
        _=∑ b∈L3,∑ v : Fin 13,(if v∈b then 1 else 0):=sum_comm
        _=∑ b∈L3,b.card:=sum_congr rfl fun b _=>by rw [sum_boole];simp
    rw [hsum_deg]
    have hsplit : ∑ b∈L3,b.card=∑ b∈L3,(3+if b.card=4 then 1 else 0):=by
      refine sum_congr rfl fun b hb=>?_
      have:=(mem_filter.mp hb).2;have:=hb4 b (mem_filter.mp hb).1;split_ifs <;> omega
    rw [hsplit,sum_add_distrib,sum_const,smul_eq_mul,mul_comm,sum_boole]
    congr 1;apply congrArg Finset.card;ext b;simp only [L3,L4,mem_filter]
    exact ⟨fun ⟨⟨hL,_⟩,h4⟩=>⟨hL,h4⟩,fun ⟨hL,h4⟩=>⟨⟨hL,by omega⟩,h4⟩⟩
  have hH_d3 : ∑ v∈Hset,(L3.filter fun b=>v∈b).card=∑ b∈L3,(b∩Hset).card:=by
    calc ∑ v∈Hset,(L3.filter fun b=>v∈b).card
        = ∑ v∈Hset,∑ b∈L3,(if v∈b then 1 else 0):=sum_congr rfl fun v _=>by rw [sum_boole];rfl
      _=∑ b∈L3,∑ v∈Hset,(if v∈b then 1 else 0):=sum_comm
      _=∑ b∈L3,(b∩Hset).card:=sum_congr rfl fun b _=>by
            rw [sum_boole];apply congrArg Finset.card;ext v;simp [and_comm]
  have hquad : 2*q*∑ b∈L3,(b∩Hset).card ≤
      q*(q+1)*L3.card+∑ b∈L3,(b∩Hset).card*((b∩Hset).card - 1):=by
    have hqL3 : q*(q+1)*L3.card=∑ _b∈L3,q*(q+1):=by rw [sum_const,smul_eq_mul,mul_comm]
    rw [mul_sum,hqL3,← sum_add_distrib]
    refine sum_le_sum fun b _=>?_
    rcases (b∩Hset).card with _ | t
    · simp
    · simp only [Nat.add_sub_cancel]
      by_cases h : t+1≤ q
      · nlinarith
      · nlinarith
  have hP_HH : ∑ b∈L3,(b∩Hset).card*((b∩Hset).card - 1)≤ H*(H - 1):=by
    have hper_v : ∀ v∈Hset,
        (Hset.filter fun w=>nL2R L v w).card =
          ∑ b∈L3,(if v∈b then (b∩Hset).card - 1 else 0):=fun v hvH=>by
      let Bv:=L3.filter fun b=>v∈b
      have hEq : (Hset.filter fun w=>nL2R L v w)=Bv.biUnion (fun b=>(b∩Hset).erase v):=by
        ext w;simp only [mem_filter,mem_biUnion,mem_erase,mem_inter,Bv,L3]
        rw [nL2i L hsize hlin hcov];constructor
        · rintro ⟨hwH,hne,b,hb3,hvb,hwb⟩;exact ⟨b,⟨mem_filter.mp hb3,hvb⟩,hne.symm,hwb,hwH⟩
        · rintro ⟨b,⟨hb3,hvb⟩,hne,hwb,hwH⟩;exact ⟨hwH,hne.symm,b,mem_filter.mpr hb3,hvb,hwb⟩
      rw [hEq,card_biUnion]
      · rw [← sum_filter];exact sum_congr rfl fun b hb=>card_erase_of_mem (mem_inter.mpr ⟨(mem_filter.mp hb).2,hvH⟩)
      · intro b1 h1 b2 h2 hne
        refine disjoint_left.mpr fun w hw1 hw2=>?_
        have hsub : ({v,w} : B13)⊆b1∩b2:=fun x hx=>by
          rcases mem_insert.mp hx with rfl | hx'
          · exact mem_inter.mpr ⟨(mem_filter.mp h1).2,(mem_filter.mp h2).2⟩
          · rw [mem_singleton.mp hx'];exact mem_inter.mpr ⟨(mem_inter.mp (mem_erase.mp hw1).2).1,(mem_inter.mp (mem_erase.mp hw2).2).1⟩
        have hc:=(card_le_card hsub).trans (hlin b1 (mem_filter.mp (mem_filter.mp h1).1).1 b2 (mem_filter.mp (mem_filter.mp h2).1).1 hne)
        rw [card_pair (mem_erase.mp hw1).1.symm] at hc;omega
    have hsum_eq : ∑ v∈Hset,(Hset.filter fun w=>nL2R L v w).card =
        ∑ b∈L3,(b∩Hset).card*((b∩Hset).card - 1):=by
      calc ∑ v∈Hset,(Hset.filter fun w=>nL2R L v w).card
          = ∑ v∈Hset,∑ b∈L3,(if v∈b then (b∩Hset).card - 1 else 0):=sum_congr rfl fun v hv=>hper_v v hv
        _=∑ b∈L3,∑ v∈Hset,(if v∈b then (b∩Hset).card - 1 else 0):=sum_comm
        _=∑ b∈L3,(b∩Hset).card*((b∩Hset).card - 1):=sum_congr rfl fun b _=>by
              rw [← sum_filter,sum_const,smul_eq_mul];congr 1;apply congrArg Finset.card;ext v;simp [and_comm]
    rw [← hsum_eq]
    calc ∑ v∈Hset,(Hset.filter fun w=>nL2R L v w).card
        ≤ ∑ v∈Hset,(Hset.erase v).card:=sum_le_sum fun v _=>card_le_card fun w hw=>by
            obtain ⟨hwH,hne,_⟩:=mem_filter.mp hw;exact mem_erase.mpr ⟨hne.symm,hwH⟩
      _=∑ _v∈Hset,(H - 1):=sum_congr rfl fun v hv=>by rw [card_erase_of_mem hv,hH_card]
      _=H*(H - 1):=by rw [sum_const,smul_eq_mul,hH_card]
  have hmul : 2*q*∑ v∈Vact,(L3.filter fun b=>v∈b).card +
      2*q*∑ v∈Hset,(L3.filter fun b=>v∈b).card=2*q*(3*L3.card+L4.card):=by
    rw [← Nat.mul_add,htot_d3]
  rw [← hH_d3] at hquad
  omega
set_option maxHeartbeats 600000 in
private lemma tc_d4_master (L : Finset B13)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (n4 : ℕ) (hn4_eq : (L.filter fun b=>b.card=4).card=n4)
    (hn4_ge3 : 3≤ n4) (hn4_le4 : n4≤ 4)
    (hno34 : ¬ ∃ b₁∈L,∃ b₂∈L,∃ b₃∈L,
      b₁.card=4∧b₂.card=4∧b₃.card=4∧Disjoint b₁ b₂∧Disjoint b₁ b₃∧Disjoint b₂ b₃)
    (Vact : B13) :
    let d4:=fun v : Fin 13=>((L.filter fun b=>b.card=4).filter fun b=>v∈b).card
    (Vact.filter fun v=>d4 v≤ 1).card≤ 12∧
    (Vact.filter fun v=>d4 v=0).card≤ (if n4=3 then 4 else 3)∧
    (∑ v∈Vact,((if d4 v=1 then 1 else 0)+2*(if d4 v=0 then 1 else 0)))≤ (if n4=3 then 15 else 12)∧
    (if n4=3 then (Vact.filter fun v=>d4 v=1).card
     else ∑ v∈Vact,((if d4 v=1 then 1 else 0)+3*(if d4 v=0 then 1 else 0)))≤ (if n4=3 then 10 else 13)∧
    (Vact.filter fun v=>d4 v=2).card≤ (if n4=3 then 3 else 6):=by
  intro d4
  let L4:=L.filter fun b=>b.card=4
  let c (k : ℕ) : ℕ:=(univ.filter fun v : Fin 13=>d4 v=k).card
  have hd4_le : ∀ v : Fin 13,d4 v≤ n4:=fun v=>(card_le_card (filter_subset _ _)).trans hn4_eq.le
  have hsum_c : c 0+c 1+c 2+c 3+c 4=13:=by
    have hp : ∑ k∈range 5,c k=(univ : B13).card:=by
      have:=card_eq_sum_card_fiberwise (f:=d4) (s:=(univ : B13))
        (t:=range 5) (fun v _=>mem_range.mpr (by have:=hd4_le v;omega))
      exact this.symm
    rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,
        Finset.sum_range_one,card_univ,Fintype.card_fin] at hp
    exact hp
  have hc4_zero : n4=3→ c 4=0:=fun h3=>by
    rw [card_eq_zero,eq_empty_iff_forall_notMem];intro v hv
    have:=hd4_le v;have:=(mem_filter.mp hv).2;omega
  have hsum_d4 : c 1+2*c 2+3*c 3+4*c 4=4*n4:=by
    have h1 : ∑ v : Fin 13,d4 v=∑ b∈L4,b.card:=by
      calc ∑ v : Fin 13,d4 v
          = ∑ v : Fin 13,∑ b∈L4,(if v∈b then 1 else 0):=sum_congr rfl fun v _=>by rw [sum_boole];rfl
        _=∑ b∈L4,∑ v : Fin 13,(if v∈b then 1 else 0):=sum_comm
        _=∑ b∈L4,b.card:=sum_congr rfl fun b _=>by rw [sum_boole];simp
    have h2 : ∑ b∈L4,b.card=4*n4:=by
      rw [sum_congr rfl fun b hb=>(mem_filter.mp hb).2,sum_const,smul_eq_mul,mul_comm,hn4_eq]
    have h3 : ∑ v : Fin 13,d4 v=c 1+2*c 2+3*c 3+4*c 4:=by
      have hfib:=Finset.sum_fiberwise_of_maps_to (s:=(univ : B13)) (t:=range 5)
        (g:=d4) (f:=d4) (fun v _=>mem_range.mpr (by have:=hd4_le v;omega))
      rw [← hfib,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,
          Finset.sum_range_one]
      have hconst : ∀ k,∑ v∈univ.filter (fun v : Fin 13=>d4 v=k),d4 v=k*c k:=fun k=>by
        rw [sum_congr rfl fun v hv=>(mem_filter.mp hv).2,sum_const,smul_eq_mul,mul_comm]
      rw [hconst 0,hconst 1,hconst 2,hconst 3,hconst 4];ring
    omega
  have hsum_pair : 2*c 2+6*c 3+12*c 4≤ n4*(n4 - 1):=by
    have h1 : ∑ v : Fin 13,d4 v*(d4 v - 1)=∑ A∈L4,∑ B∈L4.erase A,(A∩B).card:=by
      have hstep : ∀ v : Fin 13,d4 v*(d4 v - 1) =
          ∑ A∈L4,∑ B∈L4.erase A,(if v∈A∩B then 1 else 0):=fun v=>by
        have ha : ∑ A∈L4,∑ B∈L4.erase A,(if v∈A∩B then 1 else 0) =
            ∑ A∈L4.filter (fun b=>v∈b),((L4.filter fun b=>v∈b).erase A).card:=by
          have h0 : ∑ A∈L4,∑ B∈L4.erase A,(if v∈A∩B then 1 else 0) =
              ∑ A∈L4,if v∈A then ∑ B∈L4.erase A,(if v∈B then 1 else 0) else 0 :=
            sum_congr rfl fun A _=>by
              by_cases hvA : v∈A
              · rw [if_pos hvA];exact sum_congr rfl fun B _=>by simp [mem_inter,hvA]
              · rw [if_neg hvA];exact sum_eq_zero fun B _=>by simp [mem_inter,hvA]
          rw [h0,← sum_filter];refine sum_congr rfl fun A _=>?_
          rw [← sum_filter,sum_const,smul_eq_mul,mul_one];apply congrArg Finset.card;ext B
          simp only [mem_filter,mem_erase];tauto
        rw [ha,sum_congr rfl fun A hA=>card_erase_of_mem hA,sum_const,smul_eq_mul]
      rw [sum_congr rfl fun v _=>hstep v,sum_comm]
      refine sum_congr rfl fun A _=>?_
      rw [sum_comm];refine sum_congr rfl fun B _=>?_
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one];congr 1;ext v;simp
    have hle : ∑ A∈L4,∑ B∈L4.erase A,(A∩B).card≤ n4*(n4 - 1):=by
      calc ∑ A∈L4,∑ B∈L4.erase A,(A∩B).card
          ≤ ∑ A∈L4,∑ _B∈L4.erase A,1:=sum_le_sum fun A hA=>sum_le_sum fun B hB =>
              hlin A (mem_filter.mp hA).1 B (mem_filter.mp (mem_of_mem_erase hB)).1 (ne_of_mem_erase hB).symm
        _=∑ A∈L4,(L4.erase A).card:=sum_congr rfl fun A _=>by rw [sum_const,smul_eq_mul,mul_one]
        _=∑ _A∈L4,(n4 - 1):=sum_congr rfl fun A hA=>by rw [card_erase_of_mem hA,hn4_eq]
        _=n4*(n4 - 1):=by rw [sum_const,smul_eq_mul,hn4_eq]
    have hfib:=Finset.sum_fiberwise_of_maps_to (s:=(univ : B13)) (t:=range 5)
      (g:=d4) (f:=fun v=>d4 v*(d4 v - 1)) (fun v _=>mem_range.mpr (by have:=hd4_le v;omega))
    rw [← hfib,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,
        Finset.sum_range_one] at h1
    have hconst : ∀ k,∑ v∈univ.filter (fun v : Fin 13=>d4 v=k),d4 v*(d4 v - 1)=k*(k - 1)*c k:=fun k=>by
      rw [sum_congr rfl fun v hv=>by rw [(mem_filter.mp hv).2],sum_const,smul_eq_mul,mul_comm]
    rw [hconst 0,hconst 1,hconst 2,hconst 3,hconst 4] at h1
    omega
  have hge1 : 1≤ c 2+c 3+c 4:=by
    by_contra h0
    have hle1 : ∀ v : Fin 13,d4 v≤ 1:=fun v=>by
      by_contra hgt
      have hv_in : d4 v=2∨d4 v=3∨d4 v=4:=by have:=hd4_le v;omega
      rcases hv_in with h2 | h3 | h4
      · have : 0 < c 2:=card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,h2⟩⟩;omega
      · have : 0 < c 3:=card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,h3⟩⟩;omega
      · have : 0 < c 4:=card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,h4⟩⟩;omega
    obtain ⟨S,hSsub,hScard⟩:=exists_subset_card_eq (show 3≤ L4.card by dsimp only [L4];omega)
    obtain ⟨b1,b2,b3,h12,h13,h23,hSeq⟩:=card_eq_three.mp hScard
    have hb1 : b1∈L4:=hSsub (hSeq ▸ by simp)
    have hb2 : b2∈L4:=hSsub (hSeq ▸ by simp)
    have hb3 : b3∈L4:=hSsub (hSeq ▸ by simp)
    have hdisj : ∀ A∈L4,∀ B∈L4,A≠B→ Disjoint A B:=fun A hA B hB hne =>
      disjoint_left.mpr fun v hvA hvB=>by
        have h2 : ({A,B} : Finset B13)⊆L4.filter fun b=>v∈b:=by
          intro x hx;rcases mem_insert.mp hx with rfl | hx'
          · exact mem_filter.mpr ⟨hA,hvA⟩
          · rw [mem_singleton.mp hx'];exact mem_filter.mpr ⟨hB,hvB⟩
        have hc:=card_le_card h2;rw [card_pair hne] at hc;have:=hle1 v;dsimp only [d4,L4] at *;omega
    exact hno34 ⟨b1,(mem_filter.mp hb1).1,b2,(mem_filter.mp hb2).1,b3,(mem_filter.mp hb3).1,
      (mem_filter.mp hb1).2,(mem_filter.mp hb2).2,(mem_filter.mp hb3).2,
      hdisj b1 hb1 b2 hb2 h12,hdisj b1 hb1 b3 hb3 h13,hdisj b2 hb2 b3 hb3 h23⟩
  have hsub_le : ∀ (P : Fin 13→ Prop),(Vact.filter P).card≤ (univ.filter P).card :=
    fun P=>card_le_card fun v hv=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
  have hc01 : (univ.filter fun v : Fin 13=>d4 v≤ 1).card=c 0+c 1:=by
    rw [← card_union_of_disjoint (disjoint_left.mpr fun v h0 h1=>by have:=(mem_filter.mp h0).2;have:=(mem_filter.mp h1).2;omega)]
    congr 1;ext v;simp only [mem_filter,mem_union,mem_univ,true_and];omega
  have hsum_lin : ∀ a b : ℕ,
      ∑ v∈Vact,(a*(if d4 v=1 then 1 else 0)+b*(if d4 v=0 then 1 else 0))≤ a*c 1+b*c 0:=fun a b=>by
    calc _≤ ∑ v : Fin 13,(a*(if d4 v=1 then 1 else 0)+b*(if d4 v=0 then 1 else 0)) :=
            sum_le_sum_of_subset (subset_univ Vact)
      _=a*c 1+b*c 0:=by
            rw [sum_add_distrib,← mul_sum,← mul_sum,sum_boole,sum_boole];rfl
  have hpair_lin : 2*c 2+6*c 3+12*c 4≤ if n4=3 then 6 else 12:=by
    split_ifs with h3
    · subst h3;exact hsum_pair
    · have h4 : n4=4:=by omega
      subst h4;exact hsum_pair
  refine ⟨?_,?_,?_,?_,?_⟩
  · have hsub : (Vact.filter fun v=>d4 v≤ 1).card≤ (univ.filter fun v : Fin 13=>d4 v≤ 1).card :=
      card_le_card fun v hv=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
    omega
  · have hsub : (Vact.filter fun v=>d4 v=0).card≤ c 0 :=
      card_le_card fun v hv=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
    split_ifs at hpair_lin ⊢ with h3
    · have:=hc4_zero h3;omega
    · omega
  · have h1:=hsum_lin 1 2;simp only [one_mul] at h1
    split_ifs at hpair_lin ⊢ with h3
    · have:=hc4_zero h3;omega
    · omega
  · split_ifs at hpair_lin ⊢ with h3
    · have hsub : (Vact.filter fun v=>d4 v=1).card≤ c 1 :=
        card_le_card fun v hv=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
      have:=hc4_zero h3;omega
    · have h1:=hsum_lin 1 3;simp only [one_mul] at h1;omega
  · have hsub : (Vact.filter fun v=>d4 v=2).card≤ c 2 :=
      card_le_card fun v hv=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
    split_ifs at hpair_lin ⊢ with h3
    · have:=hc4_zero h3;omega
    · omega
private lemma tc_sum_6_sub_d3 (L : Finset B13)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (hb4 : ∀ b∈L,b.card≤ 4) (Vact : B13) :
    let L3:=L.filter fun b=>3≤ b.card
    let L4:=L.filter fun b=>b.card=4
    ∑ v∈Vact,(6 - (L3.filter fun b=>v∈b).card)≤ 78 - (3*L3.card+L4.card):=by
  intro L3 L4
  have hd3_le6 : ∀ v : Fin 13,(L3.filter fun b=>v∈b).card≤ 6:=fun v=>by
    have:=degI13 L hsize hlin hcov hb4 v;dsimp only [L3] at *;omega
  have hsum_d3 : ∑ v : Fin 13,(L3.filter fun b=>v∈b).card=3*L3.card+L4.card:=by
    have h1 : ∑ v : Fin 13,(L3.filter fun b=>v∈b).card=∑ b∈L3,b.card:=by
      calc _=∑ v : Fin 13,∑ b∈L3,(if v∈b then 1 else 0):=sum_congr rfl fun v _=>by rw [sum_boole];rfl
        _=∑ b∈L3,∑ v : Fin 13,(if v∈b then 1 else 0):=sum_comm
        _=∑ b∈L3,b.card:=sum_congr rfl fun b _=>by rw [sum_boole];simp
    rw [h1]
    have hpt : ∀ b∈L3,b.card=3+if b.card=4 then 1 else 0:=fun b hb=>by
      have:=(mem_filter.mp hb).2;have:=hb4 b (mem_filter.mp hb).1;split_ifs <;> omega
    rw [sum_congr rfl hpt,sum_add_distrib,sum_const,smul_eq_mul,mul_comm,sum_boole]
    congr 1;apply congrArg Finset.card;ext b;simp only [L3,L4,mem_filter]
    exact ⟨fun ⟨⟨hL,_⟩,h4⟩=>⟨hL,h4⟩,fun ⟨hL,h4⟩=>⟨⟨hL,by omega⟩,h4⟩⟩
  have hsub : ∑ v∈Vact,(6 - (L3.filter fun b=>v∈b).card) ≤
      ∑ v : Fin 13,(6 - (L3.filter fun b=>v∈b).card):=sum_le_sum_of_subset (subset_univ Vact)
  have htot : ∑ v : Fin 13,(6 - (L3.filter fun b=>v∈b).card) +
      ∑ v : Fin 13,(L3.filter fun b=>v∈b).card=78:=by
    rw [← sum_add_distrib]
    calc _=∑ _v : Fin 13,6:=sum_congr rfl fun v _=>by have:=hd3_le6 v;omega
      _=78:=by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  omega
private lemma tc_sum_2d3_d4 (L : Finset B13)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (hb4 : ∀ b∈L,b.card≤ 4) (Vact : B13) :
    let L3:=L.filter fun b=>3≤ b.card
    let L4:=L.filter fun b=>b.card=4
    let d3:=fun v : Fin 13=>(L3.filter fun b=>v∈b).card
    let d4:=fun v : Fin 13=>(L4.filter fun b=>v∈b).card
    (∑ v : Fin 13,(2*d3 v+d4 v)=6*L3.card+6*L4.card)∧
    (∑ v∈Vact,(12 - 2*d3 v - d4 v)≤ 156 - (6*L3.card+6*L4.card)):=by
  intro L3 L4 d3 d4
  have hsum_d3 : ∑ v : Fin 13,d3 v=3*L3.card+L4.card:=by
    have h1 : ∑ v : Fin 13,d3 v=∑ b∈L3,b.card:=by
      calc _=∑ v : Fin 13,∑ b∈L3,(if v∈b then 1 else 0):=sum_congr rfl fun v _=>by rw [sum_boole];rfl
        _=∑ b∈L3,∑ v : Fin 13,(if v∈b then 1 else 0):=sum_comm
        _=∑ b∈L3,b.card:=sum_congr rfl fun b _=>by rw [sum_boole];simp
    rw [h1]
    have hpt : ∀ b∈L3,b.card=3+if b.card=4 then 1 else 0:=fun b hb=>by
      have:=(mem_filter.mp hb).2;have:=hb4 b (mem_filter.mp hb).1;split_ifs <;> omega
    rw [sum_congr rfl hpt,sum_add_distrib,sum_const,smul_eq_mul,mul_comm,sum_boole]
    congr 1;apply congrArg Finset.card;ext b;simp only [L3,L4,mem_filter]
    exact ⟨fun ⟨⟨hL,_⟩,h4⟩=>⟨hL,h4⟩,fun ⟨hL,h4⟩=>⟨⟨hL,by omega⟩,h4⟩⟩
  have hsum_d4 : ∑ v : Fin 13,d4 v=4*L4.card:=by
    calc ∑ v : Fin 13,d4 v
        = ∑ v : Fin 13,∑ b∈L4,(if v∈b then 1 else 0):=sum_congr rfl fun v _=>by rw [sum_boole];rfl
      _=∑ b∈L4,∑ v : Fin 13,(if v∈b then 1 else 0):=sum_comm
      _=∑ b∈L4,b.card:=sum_congr rfl fun b _=>by rw [sum_boole];simp
      _=4*L4.card:=by rw [sum_congr rfl fun b hb=>(mem_filter.mp hb).2,sum_const,smul_eq_mul,mul_comm]
  have htot : ∑ v : Fin 13,(2*d3 v+d4 v)=6*L3.card+6*L4.card:=by
    rw [sum_add_distrib,← mul_sum,hsum_d3,hsum_d4];omega
  refine ⟨htot,?_⟩
  have hle12 : ∀ v : Fin 13,2*d3 v+d4 v≤ 12:=fun v=>by
    have:=degI13 L hsize hlin hcov hb4 v;dsimp only [d3,d4,L3,L4] at *;omega
  have hsub : ∑ v∈Vact,(12 - 2*d3 v - d4 v)≤ ∑ v : Fin 13,(12 - 2*d3 v - d4 v) :=
    sum_le_sum_of_subset (subset_univ Vact)
  have h156 : ∑ v : Fin 13,(12 - 2*d3 v - d4 v)+∑ v : Fin 13,(2*d3 v+d4 v)=156:=by
    rw [← sum_add_distrib]
    calc _=∑ _v : Fin 13,12:=sum_congr rfl fun v _=>by have:=hle12 v;omega
      _=156:=by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  omega
private lemma tS234 (L : Finset B13)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (hb4 : ∀ b∈L,b.card≤ 4) (Vact : B13) (minU : ℕ)
    (hminU : ∀ u : Fin 13,u∉Vact →
      minU≤ 2*((L.filter fun b=>3≤ b.card).filter fun b=>u∈b).card +
        ((L.filter fun b=>b.card=4).filter fun b=>u∈b).card) :
    let L3:=L.filter fun b=>3≤ b.card
    let L4:=L.filter fun b=>b.card=4
    ∑ v∈Vact,(2*(L3.filter fun b=>v∈b).card+(L4.filter fun b=>v∈b).card) +
      minU*(13 - Vact.card)≤ 6*L3.card+6*L4.card:=by
  intro L3 L4
  let Hset : B13:=univ \ Vact
  have hH_card : Hset.card=13 - Vact.card:=by rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin]
  have htot:=(tc_sum_2d3_d4 L hsize hlin hcov hb4 Vact).1
  have hu : (univ : B13)=Vact∪Hset:=by ext x;simp [Hset]
  rw [hu,sum_union disjoint_sdiff_self_right] at htot
  have hH_ge : minU*(13 - Vact.card)≤ ∑ u∈Hset,(2*(L3.filter fun b=>u∈b).card+(L4.filter fun b=>u∈b).card):=by
    calc minU*(13 - Vact.card)=∑ _u∈Hset,minU:=by rw [sum_const,smul_eq_mul,mul_comm,hH_card]
      _≤ _:=sum_le_sum fun u hu=>hminU u (mem_sdiff.mp hu).2
  dsimp only [L3,L4] at htot hH_ge ⊢
  omega
private def cWtK {L3 : Finset B13} {k : ℕ} (f : ↑L3→ Fin k) (c : Fin k) : ℕ :=
  ∑ B∈univ.filter (fun B : ↑L3=>f B=c),B.1.card
private def cSzK {L3 : Finset B13} {k : ℕ} (f : ↑L3→ Fin k) (c : Fin k) : ℕ :=
  (univ.filter fun B : ↑L3=>f B=c).card
private def cN4K {L3 : Finset B13} {k : ℕ} (f : ↑L3→ Fin k) (c : Fin k) : ℕ :=
  (univ.filter fun B : ↑L3=>f B=c∧B.1.card=4).card
private lemma cScWK {L3 : Finset B13} {k : ℕ}
    (f : ↑L3→ Fin k) (hf : ∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ f A≠f B) (c : Fin k) :
    (cS f c).card=cWtK f c:=by
  let cls:=univ.filter fun B : ↑L3=>f B=c
  have hdisj : (cls : Set (↑L3)).PairwiseDisjoint (fun B=>B.1):=fun B₁ h1 B₂ h2 hne=>by
    show Disjoint B₁.1 B₂.1;rw [disjoint_iff_inter_eq_empty];by_contra hne'
    exact hf B₁ B₂ hne (Finset.nonempty_iff_ne_empty.mpr hne') ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)
  have heq : cS f c=cls.biUnion fun B=>B.1:=by ext v;simp [mcS,cls]
  rw [heq,card_biUnion hdisj];rfl
private lemma tCN34 (L : Finset B13) {k : ℕ}
    (hb4 : ∀ b∈L,b.card≤ 4)
    (f : ↑(L.filter fun b=>3≤ b.card)→ Fin k)
    (hf : ∀ A B,A≠B→ (A.1∩B.1).Nonempty→ f A≠f B)
    (Vact : B13) (c : Fin k) :
    let L3:=L.filter fun b=>3≤ b.card
    let d3:=fun v : Fin 13=>(L3.filter fun b=>v∈b).card
    let d4:=fun v : Fin 13=>((L.filter fun b=>b.card=4).filter fun b=>v∈b).card
    (Vact.filter fun v=>v∈cS f c∧d4 v=0).card≤ 3*(cSzK f c - cN4K f c)∧
    (Vact.filter fun v=>v∈cS f c∧((d3 v=1∧d4 v=1)∨(d3 v=2∧d4 v=2))).card≤ 4*cN4K f c:=by
  intro L3 d3 d4
  let cls3:=univ.filter fun B : ↑L3=>f B=c∧B.1.card=3
  let cls4:=univ.filter fun B : ↑L3=>f B=c∧B.1.card=4
  have hcls3_card : cls3.card=cSzK f c - cN4K f c:=by
    have hu : (univ.filter fun B : ↑L3=>f B=c)=cls3∪cls4:=by
      ext B;simp only [cls3,cls4,mem_filter,mem_union,mem_univ,true_and];constructor
      · intro hfc;have h3:=(mem_filter.mp B.2).2;have h4:=hb4 B.1 (mem_filter.mp B.2).1
        rcases (by omega : B.1.card=3∨B.1.card=4) with h | h <;> [exact Or.inl ⟨hfc,h⟩;exact Or.inr ⟨hfc,h⟩]
      · rintro (⟨hfc,_⟩ | ⟨hfc,_⟩) <;> exact hfc
    have hdj : Disjoint cls3 cls4:=disjoint_left.mpr fun B h3 h4=>by
      have:=(mem_filter.mp h3).2.2;have:=(mem_filter.mp h4).2.2;omega
    have hsz : cSzK f c=cls3.card+cN4K f c:=by
      dsimp only [cSzK,cN4K];rw [hu,card_union_of_disjoint hdj]
    omega
  constructor
  · have hsub : (Vact.filter fun v=>v∈cS f c∧d4 v=0)⊆cls3.biUnion fun B=>B.1:=by
      intro v hv
      obtain ⟨_,hvS,hd40⟩:=mem_filter.mp hv
      obtain ⟨B,hBc,hvB⟩:=mcS.mp hvS
      have hB3 : B.1.card=3:=by
        have h3:=(mem_filter.mp B.2).2;have h4:=hb4 B.1 (mem_filter.mp B.2).1
        by_contra hne3
        have hB4 : B.1.card=4:=by omega
        have : 0 < d4 v:=card_pos.mpr ⟨B.1,mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp B.2).1,hB4⟩,hvB⟩⟩
        omega
      exact mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨mem_univ _,hBc,hB3⟩,hvB⟩
    calc _≤ (cls3.biUnion fun B=>B.1).card:=card_le_card hsub
      _≤ ∑ B∈cls3,B.1.card:=card_biUnion_le
      _=∑ _B∈cls3,3:=sum_congr rfl fun B hB=>(mem_filter.mp hB).2.2
      _=3*(cSzK f c - cN4K f c):=by rw [sum_const,smul_eq_mul,mul_comm,hcls3_card]
  · have hsub : (Vact.filter fun v=>v∈cS f c∧((d3 v=1∧d4 v=1)∨(d3 v=2∧d4 v=2))) ⊆
        cls4.biUnion fun B=>B.1:=by
      intro v hv
      obtain ⟨_,hvS,hor⟩:=mem_filter.mp hv
      obtain ⟨B,hBc,hvB⟩:=mcS.mp hvS
      have hB4 : B.1.card=4:=by
        have hd3_eq_d4 : d3 v=d4 v:=by rcases hor with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> omega
        have hsub43 : ((L.filter fun b=>b.card=4).filter fun b=>v∈b)⊆L3.filter fun b=>v∈b :=
          fun b hb=>mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hb).1).1,by have:=(mem_filter.mp (mem_filter.mp hb).1).2;omega⟩,(mem_filter.mp hb).2⟩
        have heq43:=eq_of_subset_of_card_le hsub43 (by dsimp only [d3,d4] at hd3_eq_d4;omega)
        have hBm : B.1∈(L.filter fun b=>b.card=4).filter fun b=>v∈b :=
          heq43.symm ▸ mem_filter.mpr ⟨B.2,hvB⟩
        exact (mem_filter.mp (mem_filter.mp hBm).1).2
      exact mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨mem_univ _,hBc,hB4⟩,hvB⟩
    calc _≤ (cls4.biUnion fun B=>B.1).card:=card_le_card hsub
      _≤ ∑ B∈cls4,B.1.card:=card_biUnion_le
      _=∑ _B∈cls4,4:=sum_congr rfl fun B hB=>(mem_filter.mp hB).2.2
      _=4*cN4K f c:=by rw [sum_const,smul_eq_mul,mul_comm];rfl
private lemma tPR (L : Finset B13) {k : ℕ}
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (f : ↑(L.filter fun b=>3≤ b.card)→ Fin k)
    (hf : ∀ A B,A≠B→ (A.1∩B.1).Nonempty→ f A≠f B)
    (Vact : B13) (c1 c2 : Fin k) (hne : c1≠c2) (hlb : ℕ)
    (hhlb : hlb≤ (cS f c1∩cS f c2).card) :
    (Vact.filter fun v=>v∈cS f c1∧v∈cS f c2).card≤ cSzK f c1*cSzK f c2∧
    (Vact.filter fun v=>v∉cS f c1∧v∉cS f c2).card ≤
      13 - cWtK f c1 - cWtK f c2+cSzK f c1*cSzK f c2∧
    (Vact.filter fun v=>v∈cS f c1∧v∉cS f c2).card≤ cWtK f c1 - hlb∧
    (Vact.filter fun v=>v∉cS f c1∧v∈cS f c2).card≤ cWtK f c2 - hlb:=by
  let L3:=L.filter fun b=>3≤ b.card
  have hw1:=cScWK f hf c1
  have hw2:=cScWK f hf c2
  have hinter_le : (cS f c1∩cS f c2).card≤ cSzK f c1*cSzK f c2:=by
    let C1:=univ.filter fun A : ↑L3=>f A=c1
    let C2:=univ.filter fun B : ↑L3=>f B=c2
    have hsub : cS f c1∩cS f c2⊆C1.biUnion fun A=>C2.biUnion fun B=>A.1∩B.1:=by
      intro v hv
      obtain ⟨A,hA,hvA⟩:=mcS.mp (mem_inter.mp hv).1
      obtain ⟨B,hB,hvB⟩:=mcS.mp (mem_inter.mp hv).2
      exact mem_biUnion.mpr ⟨A,mem_filter.mpr ⟨mem_univ _,hA⟩,
        mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨mem_univ _,hB⟩,mem_inter.mpr ⟨hvA,hvB⟩⟩⟩
    calc (cS f c1∩cS f c2).card
        ≤ (C1.biUnion fun A=>C2.biUnion fun B=>A.1∩B.1).card:=card_le_card hsub
      _≤ ∑ A∈C1,(C2.biUnion fun B=>A.1∩B.1).card:=card_biUnion_le
      _≤ ∑ A∈C1,∑ B∈C2,(A.1∩B.1).card:=sum_le_sum fun A _=>card_biUnion_le
      _≤ ∑ _A∈C1,∑ _B∈C2,1:=sum_le_sum fun A hA=>sum_le_sum fun B hB=>by
            have hAB : A.1≠B.1:=fun heq=>hne ((mem_filter.mp hA).2.symm.trans ((congrArg f (Subtype.ext heq)).trans (mem_filter.mp hB).2))
            exact hlin A.1 (mem_filter.mp A.2).1 B.1 (mem_filter.mp B.2).1 hAB
      _=C1.card*C2.card:=by rw [sum_congr rfl fun _ _=>by rw [sum_const,smul_eq_mul,mul_one],sum_const,smul_eq_mul]
  refine ⟨?_,?_,?_,?_⟩
  · exact (card_le_card fun v hv=>mem_inter.mpr (mem_filter.mp hv).2).trans hinter_le
  · have hsub : (Vact.filter fun v=>v∉cS f c1∧v∉cS f c2) ⊆
        univ \ (cS f c1∪cS f c2):=fun v hv =>
      mem_sdiff.mpr ⟨mem_univ _,by simp [(mem_filter.mp hv).2.1,(mem_filter.mp hv).2.2]⟩
    have hun:=card_union_add_card_inter (cS f c1) (cS f c2)
    have hsd : (univ \ (cS f c1∪cS f c2)).card=13 - (cS f c1∪cS f c2).card:=by
      rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin]
    have hle:=card_le_card hsub
    omega
  · have hsub : (Vact.filter fun v=>v∈cS f c1∧v∉cS f c2) ⊆
        cS f c1 \ (cS f c1∩cS f c2):=fun v hv =>
      mem_sdiff.mpr ⟨(mem_filter.mp hv).2.1,fun h=>(mem_filter.mp hv).2.2 (mem_inter.mp h).2⟩
    have hle:=card_le_card hsub
    rw [card_sdiff,inter_eq_left.mpr inter_subset_left,hw1] at hle;omega
  · have hsub : (Vact.filter fun v=>v∉cS f c1∧v∈cS f c2) ⊆
        cS f c2 \ (cS f c1∩cS f c2):=fun v hv =>
      mem_sdiff.mpr ⟨(mem_filter.mp hv).2.2,fun h=>(mem_filter.mp hv).2.1 (mem_inter.mp h).1⟩
    have hle:=card_le_card hsub
    rw [card_sdiff,inter_eq_left.mpr inter_subset_right,hw2] at hle;omega
private lemma tCDR (L : Finset B13) {k : ℕ}
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (hb4 : ∀ b∈L,b.card≤ 4)
    (f : ↑(L.filter fun b=>3≤ b.card)→ Fin k)
    (hf : ∀ A B,A≠B→ (A.1∩B.1).Nonempty→ f A≠f B)
    (Vact : B13) (c : Fin k) (hlb : Fin k→ ℕ)
    (hhlb : ∀ c' : Fin k,c'≠c→ hlb c'≤ (cS f c∩cS f c').card) :
    let L3:=L.filter fun b=>3≤ b.card
    ∑ v∈Vact.filter (fun v=>v∈cS f c),(6 - (L3.filter fun b=>v∈b).card) ≤
      5*cWtK f c - ∑ c'∈univ.erase c,hlb c':=by
  intro L3
  let Sc:=cS f c
  have hSc_card : Sc.card=cWtK f c:=cScWK f hf c
  have hd3_le6 : ∀ v : Fin 13,(L3.filter fun b=>v∈b).card≤ 6:=fun v=>by
    have:=degI13 L hsize hlin hcov hb4 v;dsimp only [L3] at *;omega
  have hd3_eq_cols : ∀ v : Fin 13,(L3.filter fun b=>v∈b).card =
      (univ.filter fun c' : Fin k=>v∈cS f c').card:=fun v=>by
    refine card_bij (fun b hb=>f ⟨b,(mem_filter.mp hb).1⟩) ?_ ?_ ?_
    · intro b hb;exact mem_filter.mpr ⟨mem_univ _,mcS.mpr ⟨⟨b,(mem_filter.mp hb).1⟩,rfl,(mem_filter.mp hb).2⟩⟩
    · intro a ha b hb heq
      by_contra hne
      exact hf ⟨a,(mem_filter.mp ha).1⟩ ⟨b,(mem_filter.mp hb).1⟩ (fun h=>hne (congrArg Subtype.val h))
        ⟨v,mem_inter.mpr ⟨(mem_filter.mp ha).2,(mem_filter.mp hb).2⟩⟩ heq
    · intro c' hc'
      obtain ⟨B,hBc',hvB⟩:=mcS.mp (mem_filter.mp hc').2
      exact ⟨B.1,mem_filter.mpr ⟨B.2,hvB⟩,hBc'⟩
  have hsum_d3_ge : cWtK f c+∑ c'∈univ.erase c,hlb c' ≤
      ∑ v∈Sc,(L3.filter fun b=>v∈b).card:=by
    have h1 : ∑ v∈Sc,(L3.filter fun b=>v∈b).card =
        ∑ v∈Sc,(1+((univ.erase c).filter fun c' : Fin k=>v∈cS f c').card):=by
      refine sum_congr rfl fun v hv=>?_
      rw [hd3_eq_cols v]
      have hmem : c∈univ.filter (fun c' : Fin k=>v∈cS f c'):=mem_filter.mpr ⟨mem_univ _,hv⟩
      have her : (univ.filter fun c' : Fin k=>v∈cS f c').erase c =
          (univ.erase c).filter fun c' : Fin k=>v∈cS f c':=by ext c';simp [and_comm]
      have hpos:=card_erase_add_one hmem
      rw [her] at hpos;omega
    rw [h1,sum_add_distrib,sum_const,smul_eq_mul,mul_one,hSc_card]
    have h2 : ∑ v∈Sc,((univ.erase c).filter fun c' : Fin k=>v∈cS f c').card =
        ∑ c'∈univ.erase c,(Sc∩cS f c').card:=by
      calc _=∑ v∈Sc,∑ c'∈univ.erase c,(if v∈cS f c' then 1 else 0) :=
              sum_congr rfl fun v _=>by rw [sum_boole];rfl
        _=∑ c'∈univ.erase c,∑ v∈Sc,(if v∈cS f c' then 1 else 0):=sum_comm
        _=∑ c'∈univ.erase c,(Sc∩cS f c').card:=sum_congr rfl fun c' _=>by
              rw [sum_boole];apply congrArg Finset.card;ext v;simp
    rw [h2]
    exact Nat.add_le_add_left (sum_le_sum fun c' hc'=>hhlb c' (ne_of_mem_erase hc')) _
  have hsub : ∑ v∈Vact.filter (fun v=>v∈Sc),(6 - (L3.filter fun b=>v∈b).card) ≤
      ∑ v∈Sc,(6 - (L3.filter fun b=>v∈b).card) :=
    sum_le_sum_of_subset fun v hv=>(mem_filter.mp hv).2
  have htot : ∑ v∈Sc,(6 - (L3.filter fun b=>v∈b).card) +
      ∑ v∈Sc,(L3.filter fun b=>v∈b).card=6*cWtK f c:=by
    rw [← sum_add_distrib]
    calc _=∑ _v∈Sc,6:=sum_congr rfl fun v _=>by have:=hd3_le6 v;omega
      _=6*cWtK f c:=by rw [sum_const,smul_eq_mul,mul_comm,hSc_card]
  dsimp only [Sc] at *;omega
private lemma iCgS {L3 : Finset B13} {k : ℕ}
    (f : ↑L3→ Fin k) (hf : ∀ A B : ↑L3,A≠B→ (A.1∩B.1).Nonempty→ f A≠f B)
    (a b : Fin k)
    (hhit : ∀ A : ↑L3,f A=a→ ∃ B : ↑L3,f B=b∧(A.1∩B.1).Nonempty) :
    cSzK f a≤ (cS f a∩cS f b).card:=by
  let cls:=univ.filter fun A : ↑L3=>f A=a
  have hex : ∀ A∈cls,∃ v,v∈A.1∧v∈cS f b:=fun A hA=>by
    obtain ⟨B,hBb,⟨v,hv⟩⟩:=hhit A (mem_filter.mp hA).2
    exact ⟨v,(mem_inter.mp hv).1,mcS.mpr ⟨B,hBb,(mem_inter.mp hv).2⟩⟩
  let g : ↑cls→ Fin 13:=fun A=>(hex A.1 A.2).choose
  have hginj : Function.Injective g:=fun A1 A2 heq=>by
    apply Subtype.ext;by_contra hne
    have hv1 : g A1∈A1.1.1:=(hex A1.1 A1.2).choose_spec.1
    have hv2 : g A1∈A2.1.1:=by rw [heq];exact (hex A2.1 A2.2).choose_spec.1
    exact hf A1.1 A2.1 hne ⟨g A1,mem_inter.mpr ⟨hv1,hv2⟩⟩
      ((mem_filter.mp A1.2).2.trans (mem_filter.mp A2.2).2.symm)
  have hsub : cls.attach.image g⊆cS f a∩cS f b:=by
    intro v hv;obtain ⟨A,_,rfl⟩:=mem_image.mp hv
    have hs:=(hex A.1 A.2).choose_spec
    exact mem_inter.mpr ⟨mcS.mpr ⟨A.1,(mem_filter.mp A.2).2,hs.1⟩,hs.2⟩
  calc cSzK f a=cls.attach.card:=card_attach.symm
    _=(cls.attach.image g).card:=(card_image_of_injective _ hginj).symm
    _≤ (cS f a∩cS f b).card:=card_le_card hsub
private lemma tc_avail_ge_of_hits (L : Finset B13) {k : ℕ}
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (f : ↑(L.filter fun b=>3≤ b.card)→ Fin k)
    (hf : ∀ A B,A≠B→ (A.1∩B.1).Nonempty→ f A≠f B)
    (v : Fin 13) (c : Fin k) (hvnc : v∉cS f c)
    (Fhit : Finset (Fin k))
    (hFhit : ∀ a∈Fhit,∃ A : ↑(L.filter fun b=>3≤ b.card),f A=a∧v∈A.1∧(A.1∩cS f c).Nonempty) :
    (L.filter fun e=>e.card=2∧v∈e).card+Fhit.card ≤
      cWtK f c+(L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS f c)).card:=by
  let Sc:=cS f c
  have hSc_card : Sc.card=cWtK f c:=cScWK f hf c
  let Ehit:=(L.filter fun e=>e.card=2∧v∈e).filter fun e=>(e∩Sc).Nonempty
  have hpart : (L.filter fun e=>e.card=2∧v∈e).card =
      (L.filter fun e=>e.card=2∧v∈e∧Disjoint e Sc).card+Ehit.card:=by
    have hdj : Disjoint (L.filter fun e=>e.card=2∧v∈e∧Disjoint e Sc) Ehit :=
      disjoint_left.mpr fun e h1 h2=>(mem_filter.mp h2).2.ne_empty (disjoint_iff_inter_eq_empty.mp (mem_filter.mp h1).2.2.2)
    have hu : (L.filter fun e=>e.card=2∧v∈e∧Disjoint e Sc)∪Ehit=L.filter fun e=>e.card=2∧v∈e:=by
      ext e;simp only [Ehit,mem_union,mem_filter];constructor
      · rintro (⟨hL,h2,hv,_⟩ | ⟨⟨hL,h2,hv⟩,_⟩) <;> exact ⟨hL,h2,hv⟩
      · rintro ⟨hL,h2,hv⟩;by_cases hd : Disjoint e Sc
        · exact Or.inl ⟨hL,h2,hv,hd⟩
        · exact Or.inr ⟨⟨hL,h2,hv⟩,Finset.nonempty_iff_ne_empty.mpr fun he=>hd (disjoint_iff_inter_eq_empty.mpr he)⟩
    rw [← hu,card_union_of_disjoint hdj]
  let gE : ↑Ehit→ Fin 13:=fun e=>((mem_filter.mp e.2).2).choose
  let gF : ↑Fhit→ Fin 13:=fun a=>((hFhit a.1 a.2).choose_spec.2.2).choose
  have hgE_in : ∀ e : ↑Ehit,gE e∈e.1∧gE e∈Sc:=fun e=>mem_inter.mp ((mem_filter.mp e.2).2).choose_spec
  have hgF_in : ∀ a : ↑Fhit,gF a∈(hFhit a.1 a.2).choose.1∧gF a∈Sc:=fun a =>
    mem_inter.mp ((hFhit a.1 a.2).choose_spec.2.2).choose_spec
  have hgE_inj : Function.Injective gE:=fun e1 e2 heq=>Subtype.ext <| by
    by_contra hne
    have hvne : v≠gE e1:=fun h=>hvnc (h ▸ (hgE_in e1).2)
    have hsub : ({v,gE e1} : B13)⊆e1.1∩e2.1:=fun x hx=>by
      rcases mem_insert.mp hx with rfl | hx'
      · exact mem_inter.mpr ⟨(mem_filter.mp (mem_filter.mp e1.2).1).2.2,(mem_filter.mp (mem_filter.mp e2.2).1).2.2⟩
      · rw [mem_singleton.mp hx'];exact mem_inter.mpr ⟨(hgE_in e1).1,heq ▸ (hgE_in e2).1⟩
    have hc:=(card_le_card hsub).trans (hlin e1.1 (mem_filter.mp (mem_filter.mp e1.2).1).1 e2.1 (mem_filter.mp (mem_filter.mp e2.2).1).1 hne)
    rw [card_pair hvne] at hc;omega
  have hgF_inj : Function.Injective gF:=fun a1 a2 heq=>Subtype.ext <| by
    by_contra hne
    let A1:=(hFhit a1.1 a1.2).choose;let A2:=(hFhit a2.1 a2.2).choose
    have hA12 : A1.1≠A2.1:=fun h=>hne ((hFhit a1.1 a1.2).choose_spec.1.symm.trans ((congrArg f (Subtype.ext h)).trans (hFhit a2.1 a2.2).choose_spec.1))
    have hvne : v≠gF a1:=fun h=>hvnc (h ▸ (hgF_in a1).2)
    have hsub : ({v,gF a1} : B13)⊆A1.1∩A2.1:=fun x hx=>by
      rcases mem_insert.mp hx with rfl | hx'
      · exact mem_inter.mpr ⟨(hFhit a1.1 a1.2).choose_spec.2.1,(hFhit a2.1 a2.2).choose_spec.2.1⟩
      · rw [mem_singleton.mp hx'];exact mem_inter.mpr ⟨(hgF_in a1).1,heq ▸ (hgF_in a2).1⟩
    have hc:=(card_le_card hsub).trans (hlin A1.1 (mem_filter.mp A1.2).1 A2.1 (mem_filter.mp A2.2).1 hA12)
    rw [card_pair hvne] at hc;omega
  have hdisj_img : Disjoint (Ehit.attach.image gE) (Fhit.attach.image gF):=disjoint_left.mpr fun u h1 h2=>by
    obtain ⟨e,_,rfl⟩:=mem_image.mp h1
    obtain ⟨a,_,heq⟩:=mem_image.mp h2
    let A:=(hFhit a.1 a.2).choose
    have hne : e.1≠A.1:=fun h=>by
      have h2e:=(mem_filter.mp (mem_filter.mp e.2).1).2.1
      have h3A:=(mem_filter.mp A.2).2;rw [h] at h2e;omega
    have hvne : v≠gE e:=fun h=>hvnc (h ▸ (hgE_in e).2)
    have hsub : ({v,gE e} : B13)⊆e.1∩A.1:=fun x hx=>by
      rcases mem_insert.mp hx with rfl | hx'
      · exact mem_inter.mpr ⟨(mem_filter.mp (mem_filter.mp e.2).1).2.2,(hFhit a.1 a.2).choose_spec.2.1⟩
      · rw [mem_singleton.mp hx'];exact mem_inter.mpr ⟨(hgE_in e).1,heq ▸ (hgF_in a).1⟩
    have hc:=(card_le_card hsub).trans (hlin e.1 (mem_filter.mp (mem_filter.mp e.2).1).1 A.1 (mem_filter.mp A.2).1 hne)
    rw [card_pair hvne] at hc;omega
  have hun_sub : (Ehit.attach.image gE)∪(Fhit.attach.image gF)⊆Sc :=
    union_subset (image_subset_iff.mpr fun e _=>(hgE_in e).2) (image_subset_iff.mpr fun a _=>(hgF_in a).2)
  have hle:=card_le_card hun_sub
  rw [card_union_of_disjoint hdisj_img,card_image_of_injective _ hgE_inj,card_image_of_injective _ hgF_inj,
      card_attach,card_attach,hSc_card] at hle
  dsimp only [Sc] at hpart;omega
private lemma tc_avail_ge_one_of_d3_0 (L : Finset B13) {k : ℕ}
    (hsize : ∀ a∈L,2≤ a.card)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (f : ↑(L.filter fun b=>3≤ b.card)→ Fin k)
    (s v : Fin 13) (hs0 : ((L.filter fun b=>3≤ b.card).filter fun b=>s∈b).card=0)
    (hvs : v≠s) (c : Fin k) (hvnc : v∉cS f c) :
    1≤ (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS f c)).card:=by
  obtain ⟨e,heL,hve,hse⟩:=hcov v s hvs
  have he2 : e.card=2:=by
    have h2:=hsize e heL;by_contra hne2
    have : 0 < ((L.filter fun b=>3≤ b.card).filter fun b=>s∈b).card :=
      card_pos.mpr ⟨e,mem_filter.mpr ⟨mem_filter.mpr ⟨heL,by omega⟩,hse⟩⟩
    omega
  have he_eq : e={v,s}:=(eq_of_subset_of_card_le (insert_subset hve (singleton_subset_iff.mpr hse))
    (by rw [card_pair hvs];omega)).symm
  have hsnc : s∉cS f c:=fun h=>by
    obtain ⟨B,_,hsB⟩:=mcS.mp h
    have : 0 < ((L.filter fun b=>3≤ b.card).filter fun b=>s∈b).card :=
      card_pos.mpr ⟨B.1,mem_filter.mpr ⟨B.2,hsB⟩⟩
    omega
  have hdj : Disjoint e (cS f c):=disjoint_left.mpr fun x hxe hxS=>by
    rw [he_eq] at hxe;rcases mem_insert.mp hxe with rfl | hx'
    · exact hvnc hxS
    · exact hsnc (mem_singleton.mp hx' ▸ hxS)
  exact card_pos.mpr ⟨e,mem_filter.mpr ⟨heL,he2,hve,hdj⟩⟩
private lemma tAg1 (L : Finset B13) {k : ℕ}
    (hsize : ∀ a∈L,2≤ a.card)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (f : ↑(L.filter fun b=>3≤ b.card)→ Fin k)
    (s v : Fin 13) (cs c : Fin k) (hne : c≠cs)
    (hs1 : ((L.filter fun b=>3≤ b.card).filter fun b=>s∈b).card=1)
    (hs_cs : s∈cS f cs) (hv_ncs : v∉cS f cs) (hv_nc : v∉cS f c) :
    1≤ (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS f c)).card:=by
  have hvs : v≠s:=fun h=>hv_ncs (h ▸ hs_cs)
  obtain ⟨B0,hB0c,hsB0⟩:=mcS.mp hs_cs
  have huniq : ∀ B : ↑(L.filter fun b=>3≤ b.card),s∈B.1→ B=B0:=fun B hsB=>by
    have hsub : ({B.1,B0.1} : Finset B13)⊆(L.filter fun b=>3≤ b.card).filter fun b=>s∈b :=
      insert_subset (mem_filter.mpr ⟨B.2,hsB⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨B0.2,hsB0⟩))
    by_contra hneB
    have hc:=card_le_card hsub;rw [card_pair (fun h=>hneB (Subtype.ext h))] at hc;omega
  obtain ⟨e,heL,hve,hse⟩:=hcov v s hvs
  have he2 : e.card=2:=by
    have h2:=hsize e heL;by_contra hne2
    have he3 : e∈L.filter fun b=>3≤ b.card:=mem_filter.mpr ⟨heL,by omega⟩
    have heq:=huniq ⟨e,he3⟩ hse
    exact hv_ncs (mcS.mpr ⟨B0,hB0c,(congrArg Subtype.val heq) ▸ hve⟩)
  have he_eq : e={v,s}:=(eq_of_subset_of_card_le (insert_subset hve (singleton_subset_iff.mpr hse))
    (by rw [card_pair hvs];omega)).symm
  have hsnc : s∉cS f c:=fun h=>by
    obtain ⟨B,hBc,hsB⟩:=mcS.mp h
    exact hne (hBc.symm.trans ((congrArg f (huniq B hsB)).trans hB0c))
  have hdj : Disjoint e (cS f c):=disjoint_left.mpr fun x hxe hxS=>by
    rw [he_eq] at hxe;rcases mem_insert.mp hxe with rfl | hx'
    · exact hv_nc hxS
    · exact hsnc (mem_singleton.mp hx' ▸ hxS)
  exact card_pos.mpr ⟨e,mem_filter.mpr ⟨heL,he2,hve,hdj⟩⟩
private lemma tcLookup_mem {α : Type} {k : ℕ} {v : α} {l : List (ℕ × α)}
    (h : tLk k l=some v) : (k,v)∈l:=by
  induction l with
  | nil=>simp [tLk] at h
  | cons hd tl ih =>
    rcases hd with ⟨k',v'⟩
    simp only [tLk] at h
    by_cases heq : k=k'
    · subst heq;simp only [Nat.beq_refl,↓reduceIte,Option.some.injEq] at h
      subst h;exact List.mem_cons_self
    · have hbf : Nat.beq k k'=false:=by cases h' : Nat.beq k k';rfl;exact absurd (Nat.beq_eq.mp h') heq
      rw [hbf] at h;simp only [Bool.false_eq_true,↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)
private def tEB (kTot hitMode L3c n4 : ℕ) (szs ws n4s : ℕ→ ℕ) (hSV : Bool)
    (minU H uc r : ℕ) : ℕ × ℕ :=
  let nR0:=if Nat.beq kTot 6 then 102 else 131
  if Nat.blt r nR0 then tBB kTot hitMode L3c n4 szs ws n4s hSV r
  else match r - nR0 with
    | 0=>(13 - H,0)
    | 1=>(0,13 - H)
    | 2=>(H*(H - 1),4*L3c+2*n4)
    | 3=>(H*(H - 1),6*L3c+4*n4)
    | 4=>(H*(H - 1),6*L3c+6*n4)
    | 5=>(6*L3c+6*n4,minU*H)
    | 6=>(uc,0)
    | 7=>(0,uc)
    | _=>(0,0)
private def tUP (lam : List ℕ) : List (ℕ × ℕ) :=
  lam.map fun p=>(p % 256,p / 256)
private lemma tcDotLoop_shift (f : ℕ→ ℕ × ℕ) (lam : List ℕ) (ap an : ℕ) :
    ((tDL f lam ap an).1 : ℤ) - ((tDL f lam ap an).2 : ℤ) =
      ((ap : ℤ) - (an : ℤ)) +
        (((tDL f lam 0 0).1 : ℤ) - ((tDL f lam 0 0).2 : ℤ)):=by
  induction lam generalizing ap an with
  | nil=>simp [tDL]
  | cons p rs ih =>
    simp only [tDL]
    rw [ih,ih (0+(p / 256)*(f (p % 256)).1) (0+(p / 256)*(f (p % 256)).2)]
    push_cast;ring
private lemma tDLsD (f : ℕ→ ℕ × ℕ) (g : ℕ→ ℤ)
    (h : ∀ r,((f r).1 : ℤ) - ((f r).2 : ℤ)=g r) (lam : List ℕ) :
    ((tDL f lam 0 0).1 : ℤ) - ((tDL f lam 0 0).2 : ℤ) =
      sDot (tUP lam) g:=by
  induction lam with
  | nil=>simp [tDL,tUP,sDot]
  | cons p rs ih =>
    simp only [tDL,tUP,List.map_cons,sDot,List.foldl_cons,zero_add]
    rw [tcDotLoop_shift]
    have hsh : ∀ (l : List (ℕ × ℕ)) (init : ℤ),
        l.foldl (fun acc q=>acc+(q.2 : ℤ)*g q.1) init=init+sDot l g:=by
      intro l;induction l with
      | nil=>intro init;simp [sDot]
      | cons q qs ihq =>
        intro init;simp only [List.foldl_cons,sDot]
        rw [ihq,ihq (0+(q.2 : ℤ)*g q.1)];ring
    rw [hsh (rs.map fun q=>(q % 256,q / 256))]
    unfold tUP at ih
    rw [← ih,← h (p % 256)]
    push_cast;ring
private lemma tBeT (m c : ℕ) (hc : c < 7) : tcBit m c=Nat.testBit m c:=by
  have hp : tcPow2 c=2 ^ c:=by interval_cases c <;> rfl
  rw [tcBit,hp,Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  cases h : (m / 2 ^ c) % 2 with
  | zero=>rfl
  | succ k =>
    have : k=0:=by have:=Nat.mod_lt (m / 2 ^ c) (by decide : 0 < 2);omega
    subst this;rfl
private def pairZ (p : ℕ × ℕ) : ℤ:=(p.1 : ℤ) - (p.2 : ℤ)
private lemma tcPair_lt (kTot p : ℕ) (hk : kTot=6∨kTot=7)
    (hp : p < if kTot=6 then 15 else 21) :
    (tcPair kTot p).1 < (tcPair kTot p).2∧(tcPair kTot p).2 < kTot:=by
  rcases hk with rfl | rfl
  · simp only [↓reduceIte] at hp
    interval_cases p <;> decide
  · simp only [show (7 : ℕ)≠6 by decide,↓reduceIte] at hp
    interval_cases p <;> decide
private lemma tPHS {L : Finset B13} {kTot : ℕ}
    (f : ↑(L.filter fun b=>3≤ b.card)→ Fin kTot)
    (hf : ∀ A B,A≠B→ (A.1∩B.1).Nonempty→ f A≠f B)
    (hb4 : ∀ b∈L,b.card≤ 4)
    (hitMode : ℕ) (szs ws n4s : ℕ→ ℕ)
    (hsz : ∀ c : Fin kTot,cSzK f c=szs c.1)
    (hwt : ∀ c : Fin kTot,cWtK f c=ws c.1)
    (hn4c : ∀ c : Fin kTot,cN4K f c=n4s c.1)
    (hHit : ∀ a b : Fin kTot,∀ A,f A=a →
      tCH kTot hitMode szs ws n4s a.1 b.1 A.1.card=true →
      ∃ B,f B=b∧(A.1∩B.1).Nonempty)
    (c1 c2 : Fin kTot) :
    tPH kTot hitMode szs ws n4s c1.1 c2.1≤ (cS f c1∩cS f c2).card:=by
  have hlb0 : ws c1.1+ws c2.1 - 13≤ (cS f c1∩cS f c2).card:=by
    have hu:=card_union_add_card_inter (cS f c1) (cS f c2)
    have hle13 : (cS f c1∪cS f c2).card≤ 13 :=
      (card_le_card (subset_univ _)).trans (by rw [card_univ,Fintype.card_fin])
    rw [cScWK f hf,cScWK f hf,hwt c1,hwt c2] at hu
    omega
  have hall : ∀ a b : Fin kTot,tAH kTot hitMode szs ws n4s a.1 b.1=true →
      szs a.1≤ (cS f a∩cS f b).card:=fun a b ha=>by
    unfold tAH at ha
    simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at ha
    rw [← hsz a]
    refine iCgS f hf a b fun A hAa=>?_
    have h3:=(mem_filter.mp A.2).2
    have h4:=hb4 A.1 (mem_filter.mp A.2).1
    rcases (by omega : A.1.card=3∨A.1.card=4) with hA3 | hA4
    · rcases ha.1 with hno3 | hch3
      · exfalso
        have hno3' : ¬ n4s a.1 < szs a.1:=fun h=>by rw [Nat.blt_eq.mpr h] at hno3;exact absurd hno3 (by decide)
        have hsub : (univ.filter fun X=>f X=a∧X.1.card=4) ⊆
            (univ.filter fun X=>f X=a).erase A:=fun X hX=>by
          obtain ⟨_,hXa,hX4⟩:=mem_filter.mp hX
          exact mem_erase.mpr ⟨fun h=>by subst h;omega,mem_filter.mpr ⟨mem_univ _,hXa⟩⟩
        have hAm : A∈univ.filter fun X=>f X=a:=mem_filter.mpr ⟨mem_univ _,hAa⟩
        have hle:=card_le_card hsub
        rw [card_erase_of_mem hAm] at hle
        have hpos : 0 < (univ.filter fun X=>f X=a).card:=card_pos.mpr ⟨A,hAm⟩
        have:=hsz a;have:=hn4c a;unfold cSzK cN4K at *;omega
      · exact hHit a b A hAa (by rw [hA3];exact hch3)
    · rcases ha.2 with hno4 | hch4
      · exfalso
        have hno4' : ¬ 0 < n4s a.1:=fun h=>by rw [Nat.blt_eq.mpr h] at hno4;exact absurd hno4 (by decide)
        have hpos : 0 < cN4K f a:=card_pos.mpr ⟨A,mem_filter.mpr ⟨mem_univ _,hAa,hA4⟩⟩
        have:=hn4c a;omega
      · exact hHit a b A hAa (by rw [hA4];exact hch4)
  unfold tPH
  by_cases h1 : tAH kTot hitMode szs ws n4s c2.1 c1.1=true <;>
    by_cases h2 : tAH kTot hitMode szs ws n4s c1.1 c2.1=true <;>
    simp only [h1,h2,↓reduceIte,Bool.false_eq_true]
  · exact max_le (max_le hlb0 (hall c1 c2 h2)) (by rw [inter_comm];exact hall c2 c1 h1)
  · exact max_le hlb0 (by rw [inter_comm];exact hall c2 c1 h1)
  · exact max_le hlb0 (hall c1 c2 h2)
  · exact hlb0
set_option maxHeartbeats 1200000 in
private theorem tBRS (L : Finset B13) {kTot : ℕ} (hk : kTot=6∨kTot=7)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (hb4 : ∀ b∈L,b.card≤ 4)
    (hno34 : ¬ ∃ b₁∈L,∃ b₂∈L,∃ b₃∈L,
      b₁.card=4∧b₂.card=4∧b₃.card=4∧Disjoint b₁ b₂∧Disjoint b₁ b₃∧Disjoint b₂ b₃)
    (L3c n4 : ℕ)
    (hL3c : (L.filter fun b=>3≤ b.card).card=L3c)
    (hn4 : (L.filter fun b=>b.card=4).card=n4)
    (hn4_ge3 : 3≤ n4) (hn4_le4 : n4≤ 4)
    (f : ↑(L.filter fun b=>3≤ b.card)→ Fin kTot)
    (hf : ∀ A B,A≠B→ (A.1∩B.1).Nonempty→ f A≠f B)
    (hitMode : ℕ) (szs ws n4s : ℕ→ ℕ)
    (hsz : ∀ c : Fin kTot,cSzK f c=szs c.1)
    (hwt : ∀ c : Fin kTot,cWtK f c=ws c.1)
    (hn4c : ∀ c : Fin kTot,cN4K f c=n4s c.1)
    (hHit : ∀ a b : Fin kTot,∀ A,f A=a →
      tCH kTot hitMode szs ws n4s a.1 b.1 A.1.card=true →
      ∃ B,f B=b∧(A.1∩B.1).Nonempty)
    (hSV : Bool) (Vact : B13)
    (types : List TCM) (ty : Fin 13→ ℕ) (hty_lt : ∀ v∈Vact,ty v < types.length)
    (rowM : ℕ→ TCM) (hrowM : ∀ i (hi : i < types.length),rowM i=types.get ⟨i,hi⟩)
    (hd3 : ∀ v∈Vact,((L.filter fun b=>3≤ b.card).filter fun b=>v∈b).card=(rowM (ty v)).d3)
    (hd4 : ∀ v∈Vact,((L.filter fun b=>b.card=4).filter fun b=>v∈b).card=(rowM (ty v)).d4)
    (hmAll : ∀ v∈Vact,∀ c : Fin kTot,Nat.testBit (rowM (ty v)).mAll c.1=true↔v∈cS f c)
    (hstar : hSV=true→ (Vact.filter fun v=>(rowM (ty v)).isS=true).card=1)
    (r : ℕ) :
    ∑ v∈Vact,pairZ (tBA kTot n4 hSV r (rowM (ty v))) ≤
      pairZ (tBB kTot hitMode L3c n4 szs ws n4s hSV r):=by
  let L3:=L.filter fun b=>3≤ b.card
  let L4:=L.filter fun b=>b.card=4
  let d3:=fun v : Fin 13=>(L3.filter fun b=>v∈b).card
  let d4:=fun v : Fin 13=>(L4.filter fun b=>v∈b).card
  have hsum_d3_all : ∑ v : Fin 13,d3 v=3*L3c+n4:=by
    have h:=(tc_sum_2d3_d4 L hsize hlin hcov hb4 Vact).1
    have h4 : ∑ v : Fin 13,d4 v=4*n4:=by
      calc ∑ v : Fin 13,d4 v
          = ∑ v : Fin 13,∑ b∈L4,(if v∈b then 1 else 0):=sum_congr rfl fun v _=>by rw [sum_boole];rfl
        _=∑ b∈L4,∑ v : Fin 13,(if v∈b then 1 else 0):=sum_comm
        _=∑ b∈L4,b.card:=sum_congr rfl fun b _=>by rw [sum_boole];simp
        _=4*n4:=by rw [sum_congr rfl fun b hb=>(mem_filter.mp hb).2,sum_const,smul_eq_mul,mul_comm,hn4]
    rw [sum_add_distrib,← mul_sum] at h;dsimp only [d3,d4,L3,L4] at *;omega
  have hsum_d4_all : ∑ v : Fin 13,d4 v=4*n4:=by
    calc ∑ v : Fin 13,d4 v
        = ∑ v : Fin 13,∑ b∈L4,(if v∈b then 1 else 0):=sum_congr rfl fun v _=>by rw [sum_boole];rfl
      _=∑ b∈L4,∑ v : Fin 13,(if v∈b then 1 else 0):=sum_comm
      _=∑ b∈L4,b.card:=sum_congr rfl fun b _=>by rw [sum_boole];simp
      _=4*n4:=by rw [sum_congr rfl fun b hb=>(mem_filter.mp hb).2,sum_const,smul_eq_mul,mul_comm,hn4]
  have hd3_le6 : ∀ v : Fin 13,d3 v≤ 6:=fun v=>by
    have:=degI13 L hsize hlin hcov hb4 v;dsimp only [d3,L3] at *;omega
  have h2d3_le12 : ∀ v : Fin 13,2*d3 v+d4 v≤ 12:=fun v=>by
    have:=degI13 L hsize hlin hcov hb4 v;dsimp only [d3,d4,L3,L4] at *;omega
  have hd4m:=tc_d4_master L hlin n4 hn4 hn4_ge3 hn4_le4 hno34 Vact
  have hcard13 : Vact.card≤ 13:=(card_le_card (subset_univ _)).trans (by rw [card_univ,Fintype.card_fin])
  unfold tBA tBB pairZ
  dsimp only
  by_cases hr10 : r < 10
  · simp only [Nat.blt_eq,hr10,decide_true,↓reduceIte]
    interval_cases r
    · simp only [Nat.cast_one,Nat.cast_zero,sub_zero,sum_const,nsmul_eq_mul,mul_one];exact_mod_cast hcard13
    · simp only [Nat.cast_zero,sub_zero]
      have h1 : ∑ v∈Vact,((rowM (ty v)).d3 : ℤ)=((∑ v∈Vact,d3 v : ℕ) : ℤ):=by
        rw [Nat.cast_sum];exact sum_congr rfl fun v hv=>by rw [← hd3 v hv]
      rw [h1];exact_mod_cast (sum_le_sum_of_subset (subset_univ Vact)).trans hsum_d3_all.le
    · simp only [Nat.cast_zero,sub_zero]
      have h1 : ∑ v∈Vact,((rowM (ty v)).d4 : ℤ)=((∑ v∈Vact,d4 v : ℕ) : ℤ):=by
        rw [Nat.cast_sum];exact sum_congr rfl fun v hv=>by rw [← hd4 v hv]
      rw [h1];exact_mod_cast (sum_le_sum_of_subset (subset_univ Vact)).trans hsum_d4_all.le
    · simp only [Nat.cast_ofNat,Nat.cast_zero,sub_zero]
      have h1 : ∑ v∈Vact,((6 : ℤ) - ((rowM (ty v)).d3 : ℤ))=((∑ v∈Vact,(6 - d3 v) : ℕ) : ℤ):=by
        rw [Nat.cast_sum];refine sum_congr rfl fun v hv=>?_
        have hle:=hd3_le6 v;rw [← hd3 v hv];dsimp only [d3,L3] at hle ⊢;omega
      have h2:=tc_sum_6_sub_d3 L hsize hlin hcov hb4 Vact
      have h78 : 3*L3c+n4≤ 78:=by
        rw [← hsum_d3_all];exact (sum_le_sum fun v _=>hd3_le6 v).trans (by simp)
      dsimp only at h2;rw [hL3c,hn4] at h2
      rw [h1];dsimp only [d3,L3] at *;omega
    · simp only [Nat.cast_ofNat,Nat.cast_zero,sub_zero]
      have h1 : ∑ v∈Vact,((12 : ℤ) - ((2*(rowM (ty v)).d3+(rowM (ty v)).d4 : ℕ) : ℤ)) =
          ((∑ v∈Vact,(12 - 2*d3 v - d4 v) : ℕ) : ℤ):=by
        rw [Nat.cast_sum];refine sum_congr rfl fun v hv=>?_
        have hle:=h2d3_le12 v;rw [← hd3 v hv,← hd4 v hv];dsimp only [d3,d4,L3,L4] at hle ⊢;omega
      have h2:=(tc_sum_2d3_d4 L hsize hlin hcov hb4 Vact).2
      have h156 : 6*L3c+6*n4≤ 156:=by
        have hsum2 : ∑ v : Fin 13,(2*d3 v+d4 v)=6*L3c+6*n4:=by
          rw [sum_add_distrib,← mul_sum,hsum_d3_all,hsum_d4_all];omega
        rw [← hsum2];exact (sum_le_sum fun v _=>h2d3_le12 v).trans (by simp)
      dsimp only at h2;rw [hL3c,hn4] at h2
      rw [h1];dsimp only [d3,d4,L3,L4] at *;omega
    · simp only [Nat.cast_ofNat,Nat.cast_zero,sub_zero]
      have h1 : ∑ v∈Vact,((((if Nat.ble (rowM (ty v)).d4 1 then (1,0) else (0,0) : ℕ × ℕ).1 : ℕ) : ℤ) -
          (((if Nat.ble (rowM (ty v)).d4 1 then (1,0) else (0,0) : ℕ × ℕ).2 : ℕ) : ℤ)) =
          (((Vact.filter fun v=>d4 v≤ 1).card : ℕ) : ℤ):=by
        rw [← sum_boole];refine sum_congr rfl fun v hv=>?_
        rw [← hd4 v hv];simp only [Nat.ble_eq];split_ifs <;> simp
      rw [h1];exact_mod_cast hd4m.1
    · simp only [Nat.cast_ofNat,Nat.cast_zero,sub_zero]
      have h1 : ∑ v∈Vact,((((if Nat.beq (rowM (ty v)).d4 0 then (1,0) else (0,0) : ℕ × ℕ).1 : ℕ) : ℤ) -
          (((if Nat.beq (rowM (ty v)).d4 0 then (1,0) else (0,0) : ℕ × ℕ).2 : ℕ) : ℤ)) =
          (((Vact.filter fun v=>d4 v=0).card : ℕ) : ℤ):=by
        rw [← sum_boole];refine sum_congr rfl fun v hv=>?_
        rw [← hd4 v hv];simp only [Nat.beq_eq];split_ifs <;> simp
      rw [h1];have h2:=hd4m.2.1;simp only [Nat.beq_eq,Nat.cast_zero,sub_zero]
      split_ifs at h2 ⊢ <;> exact_mod_cast h2
    · simp only [Nat.cast_ofNat,Nat.cast_zero,sub_zero]
      have h1 : ∑ v∈Vact,(((if Nat.beq (rowM (ty v)).d4 1 then 1 else 0) +
          (if Nat.beq (rowM (ty v)).d4 0 then 2 else 0) : ℕ) : ℤ) =
          ((∑ v∈Vact,((if d4 v=1 then 1 else 0)+2*(if d4 v=0 then 1 else 0)) : ℕ) : ℤ):=by
        rw [Nat.cast_sum];refine sum_congr rfl fun v hv=>?_
        rw [← hd4 v hv];simp only [Nat.beq_eq];split_ifs <;> omega
      rw [h1];have h2:=hd4m.2.2.1;simp only [Nat.beq_eq,Nat.cast_zero,sub_zero]
      split_ifs at h2 ⊢ <;> exact_mod_cast h2
    · simp only [Nat.cast_ofNat,Nat.cast_zero,sub_zero,Nat.beq_eq]
      have h2:=hd4m.2.2.2.1
      by_cases hn3 : n4=3
      · simp only [hn3,↓reduceIte] at h2
        simp only [if_pos hn3,Nat.cast_zero,sub_zero]
        have h1 : ∑ v∈Vact,((if (rowM (ty v)).d4=1 then 1 else 0 : ℕ) : ℤ) =
            (((Vact.filter fun v=>d4 v=1).card : ℕ) : ℤ):=by
          rw [← sum_boole];refine sum_congr rfl fun v hv=>?_
          rw [← hd4 v hv];split_ifs <;> simp
        rw [h1];exact_mod_cast h2
      · simp only [if_neg hn3] at h2
        simp only [if_neg hn3,Nat.cast_zero,sub_zero]
        have h1 : ∑ v∈Vact,(((if (rowM (ty v)).d4=1 then 1 else 0) +
            (if (rowM (ty v)).d4=0 then 3 else 0) : ℕ) : ℤ) =
            ((∑ v∈Vact,((if d4 v=1 then 1 else 0)+3*(if d4 v=0 then 1 else 0)) : ℕ) : ℤ):=by
          rw [Nat.cast_sum];refine sum_congr rfl fun v hv=>?_
          rw [← hd4 v hv];split_ifs <;> omega
        rw [h1];exact_mod_cast h2
    · simp only [Nat.cast_ofNat,Nat.cast_zero,sub_zero]
      have h1 : ∑ v∈Vact,((((if Nat.beq (rowM (ty v)).d4 2 then (1,0) else (0,0) : ℕ × ℕ).1 : ℕ) : ℤ) -
          (((if Nat.beq (rowM (ty v)).d4 2 then (1,0) else (0,0) : ℕ × ℕ).2 : ℕ) : ℤ)) =
          (((Vact.filter fun v=>d4 v=2).card : ℕ) : ℤ):=by
        rw [← sum_boole];refine sum_congr rfl fun v hv=>?_
        rw [← hd4 v hv];simp only [Nat.beq_eq];split_ifs <;> simp
      rw [h1];have h2:=hd4m.2.2.2.2;simp only [Nat.beq_eq,Nat.cast_zero,sub_zero]
      split_ifs at h2 ⊢ <;> exact_mod_cast h2
  · simp only [Nat.blt_eq,hr10,decide_false,Bool.false_eq_true,↓reduceIte]
    by_cases hrP : r < 10+5*kTot
    · simp only [Nat.blt_eq,hrP,decide_true,↓reduceIte]
      have hc_lt : (r - 10) / 5 < kTot:=by omega
      let cf : Fin kTot:=⟨(r - 10) / 5,hc_lt⟩
      have hsub_lt : (r - 10) % 5 < 5:=Nat.mod_lt _ (by omega)
      have hwt_cf : (cS f cf).card=ws cf.1:=(cScWK f hf cf).trans (hwt cf)
      have hsub_cases : (r - 10) % 5=0∨(r - 10) % 5=1∨(r - 10) % 5=2∨(r - 10) % 5=3∨(r - 10) % 5=4:=by omega
      have hcf7 : (r - 10) / 5 < 7:=by omega
      rcases hsub_cases with hs | hs | hs | hs | hs <;> (rw [hs];simp only [tBeT _ _ hcf7])
      · have h1 : ∑ v∈Vact,((((if Nat.testBit (rowM (ty v)).mAll cf.1 then (1,0) else (0,0) : ℕ × ℕ).1 : ℕ) : ℤ) -
            (((if Nat.testBit (rowM (ty v)).mAll cf.1 then (1,0) else (0,0) : ℕ × ℕ).2 : ℕ) : ℤ)) =
            (((Vact.filter fun v=>v∈cS f cf).card : ℕ) : ℤ):=by
          rw [← sum_boole];refine sum_congr rfl fun v hv=>?_
          by_cases hmem : v∈cS f cf
          · rw [(hmAll v hv cf).mpr hmem];simp [hmem]
          · have hbf : Nat.testBit (rowM (ty v)).mAll cf.1=false:=by
              cases h' : Nat.testBit (rowM (ty v)).mAll cf.1;rfl;exact absurd ((hmAll v hv cf).mp h') hmem
            rw [hbf];simp [hmem]
        change ∑ v∈Vact,((((if Nat.testBit (rowM (ty v)).mAll cf.1 then (1,0) else (0,0) : ℕ × ℕ).1 : ℕ) : ℤ) -
          (((if Nat.testBit (rowM (ty v)).mAll cf.1 then (1,0) else (0,0) : ℕ × ℕ).2 : ℕ) : ℤ))≤ (ws cf.1 : ℤ) - 0
        rw [h1,sub_zero];exact_mod_cast (card_le_card fun v hv=>(mem_filter.mp hv).2).trans hwt_cf.le
      · have h1 : ∑ v∈Vact,((((if Nat.testBit (rowM (ty v)).mAll cf.1 then (0,0) else (1,0) : ℕ × ℕ).1 : ℕ) : ℤ) -
            (((if Nat.testBit (rowM (ty v)).mAll cf.1 then (0,0) else (1,0) : ℕ × ℕ).2 : ℕ) : ℤ)) =
            (((Vact.filter fun v=>v∉cS f cf).card : ℕ) : ℤ):=by
          rw [← sum_boole];refine sum_congr rfl fun v hv=>?_
          by_cases hmem : v∈cS f cf
          · rw [(hmAll v hv cf).mpr hmem];simp [hmem]
          · have hbf : Nat.testBit (rowM (ty v)).mAll cf.1=false:=by
              cases h' : Nat.testBit (rowM (ty v)).mAll cf.1;rfl;exact absurd ((hmAll v hv cf).mp h') hmem
            rw [hbf];simp [hmem]
        change ∑ v∈Vact,((((if Nat.testBit (rowM (ty v)).mAll cf.1 then (0,0) else (1,0) : ℕ × ℕ).1 : ℕ) : ℤ) -
          (((if Nat.testBit (rowM (ty v)).mAll cf.1 then (0,0) else (1,0) : ℕ × ℕ).2 : ℕ) : ℤ))≤ (13 : ℤ) - (ws cf.1 : ℤ)
        rw [h1]
        have hle : (Vact.filter fun v=>v∉cS f cf).card≤ (univ \ cS f cf).card :=
          card_le_card fun v hv=>mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
        rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,hwt_cf] at hle
        have hws13 : ws cf.1≤ 13:=hwt_cf ▸ (card_le_card (subset_univ _)).trans (by rw [card_univ,Fintype.card_fin])
        omega
      · have h1 : ∑ v∈Vact,((((if (Nat.testBit (rowM (ty v)).mAll cf.1&&Nat.beq (rowM (ty v)).d4 0)=true then (1,0) else (0,0) : ℕ × ℕ).1 : ℕ) : ℤ) -
            (((if (Nat.testBit (rowM (ty v)).mAll cf.1&&Nat.beq (rowM (ty v)).d4 0)=true then (1,0) else (0,0) : ℕ × ℕ).2 : ℕ) : ℤ)) =
            (((Vact.filter fun v=>v∈cS f cf∧d4 v=0).card : ℕ) : ℤ):=by
          rw [← sum_boole];refine sum_congr rfl fun v hv=>?_
          by_cases hc : v∈cS f cf∧d4 v=0
          · have h1':=(hmAll v hv cf).mpr hc.1
            have h2' : Nat.beq (rowM (ty v)).d4 0=true:=Nat.beq_eq.mpr (by rw [← hd4 v hv];exact hc.2)
            rw [h1',h2'];simp [hc]
          · have hbf : (Nat.testBit (rowM (ty v)).mAll cf.1&&Nat.beq (rowM (ty v)).d4 0)=false:=by
              cases h' : (Nat.testBit (rowM (ty v)).mAll cf.1&&Nat.beq (rowM (ty v)).d4 0)
              · rfl
              · exfalso;rw [Bool.and_eq_true] at h'
                exact hc ⟨(hmAll v hv cf).mp h'.1,(hd4 v hv).trans (Nat.beq_eq.mp h'.2)⟩
            rw [hbf];simp [hc]
        have h2:=(tCN34 L hb4 f hf Vact cf).1
        rw [hsz cf,hn4c cf] at h2
        change ∑ v∈Vact,((((if (Nat.testBit (rowM (ty v)).mAll cf.1&&Nat.beq (rowM (ty v)).d4 0)=true then (1,0) else (0,0) : ℕ × ℕ).1 : ℕ) : ℤ) -
          (((if (Nat.testBit (rowM (ty v)).mAll cf.1&&Nat.beq (rowM (ty v)).d4 0)=true then (1,0) else (0,0) : ℕ × ℕ).2 : ℕ) : ℤ)) ≤
          ((3*(szs cf.1 - n4s cf.1) : ℕ) : ℤ) - 0
        rw [h1,sub_zero];exact_mod_cast h2
      · have h1 : ∑ v∈Vact,((((if (Nat.testBit (rowM (ty v)).mAll cf.1 &&
            ((Nat.beq (rowM (ty v)).d3 1&&Nat.beq (rowM (ty v)).d4 1) ||
             (Nat.beq (rowM (ty v)).d3 2&&Nat.beq (rowM (ty v)).d4 2)))=true then (1,0) else (0,0) : ℕ × ℕ).1 : ℕ) : ℤ) -
            (((if (Nat.testBit (rowM (ty v)).mAll cf.1 &&
            ((Nat.beq (rowM (ty v)).d3 1&&Nat.beq (rowM (ty v)).d4 1) ||
             (Nat.beq (rowM (ty v)).d3 2&&Nat.beq (rowM (ty v)).d4 2)))=true then (1,0) else (0,0) : ℕ × ℕ).2 : ℕ) : ℤ)) =
            (((Vact.filter fun v=>v∈cS f cf∧((d3 v=1∧d4 v=1)∨(d3 v=2∧d4 v=2))).card : ℕ) : ℤ):=by
          rw [← sum_boole];refine sum_congr rfl fun v hv=>?_
          have hiff : (Nat.testBit (rowM (ty v)).mAll cf.1 &&
              ((Nat.beq (rowM (ty v)).d3 1&&Nat.beq (rowM (ty v)).d4 1) ||
               (Nat.beq (rowM (ty v)).d3 2&&Nat.beq (rowM (ty v)).d4 2)))=true ↔
              v∈cS f cf∧((d3 v=1∧d4 v=1)∨(d3 v=2∧d4 v=2)):=by
            simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq,hmAll v hv cf,← hd3 v hv,← hd4 v hv];rfl
          by_cases hc : v∈cS f cf∧((d3 v=1∧d4 v=1)∨(d3 v=2∧d4 v=2))
          · rw [hiff.mpr hc];simp [hc]
          · have hbf : (Nat.testBit (rowM (ty v)).mAll cf.1 &&
                ((Nat.beq (rowM (ty v)).d3 1&&Nat.beq (rowM (ty v)).d4 1) ||
                 (Nat.beq (rowM (ty v)).d3 2&&Nat.beq (rowM (ty v)).d4 2)))=false :=
              Bool.eq_false_iff.mpr fun h=>hc (hiff.mp h)
            rw [hbf];simp [hc]
        have h2:=(tCN34 L hb4 f hf Vact cf).2
        rw [hn4c cf] at h2
        change ∑ v∈Vact,((((if (Nat.testBit (rowM (ty v)).mAll cf.1 &&
            ((Nat.beq (rowM (ty v)).d3 1&&Nat.beq (rowM (ty v)).d4 1) ||
             (Nat.beq (rowM (ty v)).d3 2&&Nat.beq (rowM (ty v)).d4 2)))=true then (1,0) else (0,0) : ℕ × ℕ).1 : ℕ) : ℤ) -
            (((if (Nat.testBit (rowM (ty v)).mAll cf.1 &&
            ((Nat.beq (rowM (ty v)).d3 1&&Nat.beq (rowM (ty v)).d4 1) ||
             (Nat.beq (rowM (ty v)).d3 2&&Nat.beq (rowM (ty v)).d4 2)))=true then (1,0) else (0,0) : ℕ × ℕ).2 : ℕ) : ℤ)) ≤
          ((4*n4s cf.1 : ℕ) : ℤ) - 0
        rw [h1,sub_zero];exact_mod_cast h2
      · have h1 : ∑ v∈Vact,((((if Nat.testBit (rowM (ty v)).mAll cf.1 then (6,(rowM (ty v)).d3) else (0,0) : ℕ × ℕ).1 : ℕ) : ℤ) -
            (((if Nat.testBit (rowM (ty v)).mAll cf.1 then (6,(rowM (ty v)).d3) else (0,0) : ℕ × ℕ).2 : ℕ) : ℤ)) =
            ((∑ v∈Vact.filter (fun v=>v∈cS f cf),(6 - d3 v) : ℕ) : ℤ):=by
          rw [Nat.cast_sum,sum_filter];refine sum_congr rfl fun v hv=>?_
          by_cases hmem : v∈cS f cf
          · rw [(hmAll v hv cf).mpr hmem,if_pos rfl,if_pos hmem,← hd3 v hv]
            have hle:=hd3_le6 v;dsimp only [d3,L3] at hle ⊢;omega
          · have hbf : Nat.testBit (rowM (ty v)).mAll cf.1=false:=by
              cases h' : Nat.testBit (rowM (ty v)).mAll cf.1;rfl;exact absurd ((hmAll v hv cf).mp h') hmem
            rw [hbf,if_neg (by simp),if_neg hmem];simp
        have h2:=tCDR L hsize hlin hcov hb4 f hf Vact cf
          (fun c'=>tPH kTot hitMode szs ws n4s cf.1 c'.1)
          (fun c' _=>tPHS f hf hb4 hitMode szs ws n4s hsz hwt hn4c hHit cf c')
        rw [hwt cf] at h2
        have hsum_eq : ∑ c'∈univ.erase cf,tPH kTot hitMode szs ws n4s cf.1 c'.1 =
            tHS kTot hitMode szs ws n4s cf.1:=by
          unfold tHS;rw [sNEq,← add_sum_erase univ _ (mem_univ cf)]
          simp only [Nat.beq_refl,↓reduceIte,zero_add]
          refine sum_congr rfl fun c' hc'=>?_
          have hne : c'.1≠cf.1:=fun h=>(ne_of_mem_erase hc') (Fin.ext h)
          simp [Nat.beq_eq,hne]
        rw [hsum_eq] at h2
        have hhs_le : tHS kTot hitMode szs ws n4s cf.1≤ 5*ws cf.1:=by
          have hle_sum : ∑ c'∈univ.erase cf,(cS f cf∩cS f c').card≤ 5*ws cf.1:=by
            have htot : ∑ v∈cS f cf,d3 v≤ 6*ws cf.1:=by
              calc ∑ v∈cS f cf,d3 v≤ ∑ _v∈cS f cf,6:=sum_le_sum fun v _=>hd3_le6 v
                _=6*ws cf.1:=by rw [sum_const,smul_eq_mul,mul_comm,hwt_cf]
            have hgeq : ws cf.1+∑ c'∈univ.erase cf,(cS f cf∩cS f c').card ≤
                ∑ v∈cS f cf,d3 v:=by
              have hd3c : ∀ v : Fin 13,d3 v=(univ.filter fun c' : Fin kTot=>v∈cS f c').card:=fun v=>by
                refine card_bij (fun b hb=>f ⟨b,(mem_filter.mp hb).1⟩) ?_ ?_ ?_
                · intro b hb;exact mem_filter.mpr ⟨mem_univ _,mcS.mpr ⟨⟨b,(mem_filter.mp hb).1⟩,rfl,(mem_filter.mp hb).2⟩⟩
                · intro a ha b hb heq;by_contra hne
                  exact hf ⟨a,(mem_filter.mp ha).1⟩ ⟨b,(mem_filter.mp hb).1⟩ (fun h=>hne (congrArg Subtype.val h))
                    ⟨v,mem_inter.mpr ⟨(mem_filter.mp ha).2,(mem_filter.mp hb).2⟩⟩ heq
                · intro c' hc';obtain ⟨B,hBc',hvB⟩:=mcS.mp (mem_filter.mp hc').2
                  exact ⟨B.1,mem_filter.mpr ⟨B.2,hvB⟩,hBc'⟩
              have h1' : ∑ v∈cS f cf,d3 v =
                  ws cf.1+∑ v∈cS f cf,((univ.erase cf).filter fun c'=>v∈cS f c').card:=by
                have hpt : ∀ v∈cS f cf,d3 v=1+((univ.erase cf).filter fun c'=>v∈cS f c').card:=fun v hv=>by
                  rw [hd3c v]
                  have hm : cf∈univ.filter fun c'=>v∈cS f c':=mem_filter.mpr ⟨mem_univ _,hv⟩
                  have her : (univ.filter fun c'=>v∈cS f c').erase cf =
                      (univ.erase cf).filter fun c'=>v∈cS f c':=by ext c';simp [and_comm]
                  have:=card_erase_add_one hm;rw [her] at this;omega
                rw [sum_congr rfl hpt,sum_add_distrib,sum_const,smul_eq_mul,mul_one,hwt_cf]
              rw [h1'];apply Nat.add_le_add_left;apply le_of_eq
              calc ∑ c'∈univ.erase cf,(cS f cf∩cS f c').card
                  = ∑ c'∈univ.erase cf,∑ v∈cS f cf,(if v∈cS f c' then 1 else 0) :=
                    sum_congr rfl fun c' _=>by
                      rw [Finset.sum_boole,Nat.cast_id,Finset.inter_comm,Finset.filter_mem_eq_inter,Finset.inter_comm]
                _=∑ v∈cS f cf,∑ c'∈univ.erase cf,(if v∈cS f c' then 1 else 0):=sum_comm
                _=_:=sum_congr rfl fun v _=>by rw [Finset.sum_boole,Nat.cast_id]
            omega
          rw [← hsum_eq]
          exact (sum_le_sum fun c' _=>tPHS f hf hb4 hitMode szs ws n4s hsz hwt hn4c hHit cf c').trans hle_sum
        change ∑ v∈Vact,((((if Nat.testBit (rowM (ty v)).mAll cf.1 then (6,(rowM (ty v)).d3) else (0,0) : ℕ × ℕ).1 : ℕ) : ℤ) -
          (((if Nat.testBit (rowM (ty v)).mAll cf.1 then (6,(rowM (ty v)).d3) else (0,0) : ℕ × ℕ).2 : ℕ) : ℤ)) ≤
          ((5*ws cf.1 : ℕ) : ℤ) - (tHS kTot hitMode szs ws n4s cf.1 : ℤ)
        rw [h1];dsimp only [d3,L3] at *;omega
    · simp only [Nat.blt_eq,hrP,decide_false,Bool.false_eq_true,↓reduceIte]
      by_cases hrS : r < 10+5*kTot+4*(if Nat.beq kTot 6 then 15 else 21)
      · simp only [Nat.blt_eq,hrS,decide_true,↓reduceIte]
        have hp_lt : (r - (10+5*kTot)) / 4 < if kTot=6 then 15 else 21:=by
          simp only [Nat.beq_eq] at hrS;split_ifs at hrS ⊢ <;> omega
        have hlt:=tcPair_lt kTot ((r - (10+5*kTot)) / 4) hk hp_lt
        let c1f : Fin kTot:=⟨(tcPair kTot ((r - (10+5*kTot)) / 4)).1,by omega⟩
        let c2f : Fin kTot:=⟨(tcPair kTot ((r - (10+5*kTot)) / 4)).2,hlt.2⟩
        have hne12 : c1f≠c2f:=fun h=>by have:=congrArg Fin.val h;dsimp only [c1f,c2f] at this;omega
        have hpr:=tPR L hlin f hf Vact c1f c2f hne12
          (tPH kTot hitMode szs ws n4s c1f.1 c2f.1)
          (tPHS f hf hb4 hitMode szs ws n4s hsz hwt hn4c hHit c1f c2f)
        rw [hsz c1f,hsz c2f,hwt c1f,hwt c2f] at hpr
        have hsub_cases : (r - (10+5*kTot)) % 4=0∨(r - (10+5*kTot)) % 4=1∨(r - (10+5*kTot)) % 4=2∨(r - (10+5*kTot)) % 4=3:=by omega
        have hc1_7 : (tcPair kTot ((r - (10+5*kTot)) / 4)).1 < 7:=by omega
        have hc2_7 : (tcPair kTot ((r - (10+5*kTot)) / 4)).2 < 7:=by omega
        rcases hsub_cases with hs | hs | hs | hs <;> (rw [hs];simp only [tBeT _ _ hc1_7,tBeT _ _ hc2_7])
        · have h1 : ∑ v∈Vact,((((if (Nat.testBit (rowM (ty v)).mAll c1f.1&&Nat.testBit (rowM (ty v)).mAll c2f.1)=true then (1,0) else (0,0) : ℕ × ℕ).1 : ℕ) : ℤ) -
              (((if (Nat.testBit (rowM (ty v)).mAll c1f.1&&Nat.testBit (rowM (ty v)).mAll c2f.1)=true then (1,0) else (0,0) : ℕ × ℕ).2 : ℕ) : ℤ)) =
              (((Vact.filter fun v=>v∈cS f c1f∧v∈cS f c2f).card : ℕ) : ℤ):=by
            rw [← sum_boole];refine sum_congr rfl fun v hv=>?_
            have hiff : (Nat.testBit (rowM (ty v)).mAll c1f.1&&Nat.testBit (rowM (ty v)).mAll c2f.1)=true ↔
                v∈cS f c1f∧v∈cS f c2f:=by simp [Bool.and_eq_true,hmAll v hv c1f,hmAll v hv c2f]
            by_cases hc : v∈cS f c1f∧v∈cS f c2f
            · rw [hiff.mpr hc];simp [hc]
            · rw [Bool.eq_false_iff.mpr fun h=>hc (hiff.mp h)];simp [hc]
          change ∑ v∈Vact,((((if (Nat.testBit (rowM (ty v)).mAll c1f.1&&Nat.testBit (rowM (ty v)).mAll c2f.1)=true then (1,0) else (0,0) : ℕ × ℕ).1 : ℕ) : ℤ) -
            (((if (Nat.testBit (rowM (ty v)).mAll c1f.1&&Nat.testBit (rowM (ty v)).mAll c2f.1)=true then (1,0) else (0,0) : ℕ × ℕ).2 : ℕ) : ℤ)) ≤
            ((szs c1f.1*szs c2f.1 : ℕ) : ℤ) - 0
          rw [h1,sub_zero];exact_mod_cast hpr.1
        · have h1 : ∑ v∈Vact,((((if (!Nat.testBit (rowM (ty v)).mAll c1f.1&&!Nat.testBit (rowM (ty v)).mAll c2f.1)=true then (1,0) else (0,0) : ℕ × ℕ).1 : ℕ) : ℤ) -
              (((if (!Nat.testBit (rowM (ty v)).mAll c1f.1&&!Nat.testBit (rowM (ty v)).mAll c2f.1)=true then (1,0) else (0,0) : ℕ × ℕ).2 : ℕ) : ℤ)) =
              (((Vact.filter fun v=>v∉cS f c1f∧v∉cS f c2f).card : ℕ) : ℤ):=by
            rw [← sum_boole];refine sum_congr rfl fun v hv=>?_
            have hiff : (!Nat.testBit (rowM (ty v)).mAll c1f.1&&!Nat.testBit (rowM (ty v)).mAll c2f.1)=true ↔
                v∉cS f c1f∧v∉cS f c2f:=by
              simp [Bool.and_eq_true,Bool.not_eq_true',← hmAll v hv c1f,← hmAll v hv c2f]
            by_cases hc : v∉cS f c1f∧v∉cS f c2f
            · rw [hiff.mpr hc];simp [hc]
            · rw [Bool.eq_false_iff.mpr fun h=>hc (hiff.mp h)];simp [hc]
          change ∑ v∈Vact,((((if (!Nat.testBit (rowM (ty v)).mAll c1f.1&&!Nat.testBit (rowM (ty v)).mAll c2f.1)=true then (1,0) else (0,0) : ℕ × ℕ).1 : ℕ) : ℤ) -
            (((if (!Nat.testBit (rowM (ty v)).mAll c1f.1&&!Nat.testBit (rowM (ty v)).mAll c2f.1)=true then (1,0) else (0,0) : ℕ × ℕ).2 : ℕ) : ℤ)) ≤
            ((13+szs c1f.1*szs c2f.1 : ℕ) : ℤ) - ((ws c1f.1+ws c2f.1 : ℕ) : ℤ)
          rw [h1]
          have hsub : (Vact.filter fun v=>v∉cS f c1f∧v∉cS f c2f) ⊆
              univ \ (cS f c1f∪cS f c2f):=fun v hv =>
            mem_sdiff.mpr ⟨mem_univ _,by simp [(mem_filter.mp hv).2.1,(mem_filter.mp hv).2.2]⟩
          have hun:=card_union_add_card_inter (cS f c1f) (cS f c2f)
          have hsd : (univ \ (cS f c1f∪cS f c2f)).card+(cS f c1f∪cS f c2f).card=13:=by
            rw [← card_union_of_disjoint disjoint_sdiff_self_left,sdiff_union_of_subset (subset_univ _),card_univ,Fintype.card_fin]
          have hint : (cS f c1f∩cS f c2f).card≤ szs c1f.1*szs c2f.1:=by
            have:=(tPR L hlin f hf univ c1f c2f hne12 0 (Nat.zero_le _)).1
            rw [hsz c1f,hsz c2f] at this
            have heq : (univ.filter fun v=>v∈cS f c1f∧v∈cS f c2f)=cS f c1f∩cS f c2f:=by ext v;simp
            rw [heq] at this;exact this
          have hw1 : (cS f c1f).card=ws c1f.1:=(cScWK f hf c1f).trans (hwt c1f)
          have hw2 : (cS f c2f).card=ws c2f.1:=(cScWK f hf c2f).trans (hwt c2f)
          have hle:=card_le_card hsub;omega
        · have h1 : ∑ v∈Vact,((((if (Nat.testBit (rowM (ty v)).mAll c1f.1&&!Nat.testBit (rowM (ty v)).mAll c2f.1)=true then (1,0) else (0,0) : ℕ × ℕ).1 : ℕ) : ℤ) -
              (((if (Nat.testBit (rowM (ty v)).mAll c1f.1&&!Nat.testBit (rowM (ty v)).mAll c2f.1)=true then (1,0) else (0,0) : ℕ × ℕ).2 : ℕ) : ℤ)) =
              (((Vact.filter fun v=>v∈cS f c1f∧v∉cS f c2f).card : ℕ) : ℤ):=by
            rw [← sum_boole];refine sum_congr rfl fun v hv=>?_
            have hiff : (Nat.testBit (rowM (ty v)).mAll c1f.1&&!Nat.testBit (rowM (ty v)).mAll c2f.1)=true ↔
                v∈cS f c1f∧v∉cS f c2f:=by
              simp [Bool.and_eq_true,Bool.not_eq_true',hmAll v hv c1f,← hmAll v hv c2f]
            by_cases hc : v∈cS f c1f∧v∉cS f c2f
            · rw [hiff.mpr hc];simp [hc]
            · rw [Bool.eq_false_iff.mpr fun h=>hc (hiff.mp h)];simp [hc]
          change ∑ v∈Vact,((((if (Nat.testBit (rowM (ty v)).mAll c1f.1&&!Nat.testBit (rowM (ty v)).mAll c2f.1)=true then (1,0) else (0,0) : ℕ × ℕ).1 : ℕ) : ℤ) -
            (((if (Nat.testBit (rowM (ty v)).mAll c1f.1&&!Nat.testBit (rowM (ty v)).mAll c2f.1)=true then (1,0) else (0,0) : ℕ × ℕ).2 : ℕ) : ℤ)) ≤
            (ws c1f.1 : ℤ) - (tPH kTot hitMode szs ws n4s c1f.1 c2f.1 : ℤ)
          rw [h1]
          have hhlb_le : tPH kTot hitMode szs ws n4s c1f.1 c2f.1≤ ws c1f.1 :=
            (tPHS f hf hb4 hitMode szs ws n4s hsz hwt hn4c hHit c1f c2f).trans
              ((card_le_card inter_subset_left).trans ((cScWK f hf c1f).trans (hwt c1f)).le)
          have:=hpr.2.2.1;omega
        · have h1 : ∑ v∈Vact,((((if (!Nat.testBit (rowM (ty v)).mAll c1f.1&&Nat.testBit (rowM (ty v)).mAll c2f.1)=true then (1,0) else (0,0) : ℕ × ℕ).1 : ℕ) : ℤ) -
              (((if (!Nat.testBit (rowM (ty v)).mAll c1f.1&&Nat.testBit (rowM (ty v)).mAll c2f.1)=true then (1,0) else (0,0) : ℕ × ℕ).2 : ℕ) : ℤ)) =
              (((Vact.filter fun v=>v∉cS f c1f∧v∈cS f c2f).card : ℕ) : ℤ):=by
            rw [← sum_boole];refine sum_congr rfl fun v hv=>?_
            have hiff : (!Nat.testBit (rowM (ty v)).mAll c1f.1&&Nat.testBit (rowM (ty v)).mAll c2f.1)=true ↔
                v∉cS f c1f∧v∈cS f c2f:=by
              simp [Bool.and_eq_true,Bool.not_eq_true',← hmAll v hv c1f,hmAll v hv c2f]
            by_cases hc : v∉cS f c1f∧v∈cS f c2f
            · rw [hiff.mpr hc];simp [hc]
            · rw [Bool.eq_false_iff.mpr fun h=>hc (hiff.mp h)];simp [hc]
          change ∑ v∈Vact,((((if (!Nat.testBit (rowM (ty v)).mAll c1f.1&&Nat.testBit (rowM (ty v)).mAll c2f.1)=true then (1,0) else (0,0) : ℕ × ℕ).1 : ℕ) : ℤ) -
            (((if (!Nat.testBit (rowM (ty v)).mAll c1f.1&&Nat.testBit (rowM (ty v)).mAll c2f.1)=true then (1,0) else (0,0) : ℕ × ℕ).2 : ℕ) : ℤ)) ≤
            (ws c2f.1 : ℤ) - (tPH kTot hitMode szs ws n4s c1f.1 c2f.1 : ℤ)
          rw [h1]
          have hhlb_le : tPH kTot hitMode szs ws n4s c1f.1 c2f.1≤ ws c2f.1 :=
            (tPHS f hf hb4 hitMode szs ws n4s hsz hwt hn4c hHit c1f c2f).trans
              ((card_le_card inter_subset_right).trans ((cScWK f hf c2f).trans (hwt c2f)).le)
          have:=hpr.2.2.2;omega
      · simp only [Nat.blt_eq,hrS,decide_false,Bool.false_eq_true,↓reduceIte]
        by_cases hr0 : r=10+5*kTot+4*(if Nat.beq kTot 6 then 15 else 21)
        · simp only [Nat.beq_eq,hr0,↓reduceIte]
          cases hSV
          · simp
          · simp only [Bool.true_and,↓reduceIte,Nat.cast_one,Nat.cast_zero,sub_zero]
            have h1 : ∑ v∈Vact,((((if (rowM (ty v)).isS=true then (1,0) else (0,0) : ℕ × ℕ).1 : ℕ) : ℤ) -
                (((if (rowM (ty v)).isS=true then (1,0) else (0,0) : ℕ × ℕ).2 : ℕ) : ℤ)) =
                (((Vact.filter fun v=>(rowM (ty v)).isS=true).card : ℕ) : ℤ):=by
              rw [← sum_boole];refine sum_congr rfl fun v _=>by split_ifs <;> simp
            rw [h1,hstar rfl];norm_num
        · simp only [Nat.beq_eq] at hr0 ⊢
          simp only [hr0,↓reduceIte]
          by_cases hr1 : r=10+5*kTot+4*(if kTot=6 then 15 else 21)+1
          · simp only [hr1,↓reduceIte]
            cases hSV
            · simp
            · simp only [Bool.true_and,↓reduceIte,Nat.cast_zero,Nat.cast_one,zero_sub]
              have h1 : ∑ v∈Vact,((((if (rowM (ty v)).isS=true then (0,1) else (0,0) : ℕ × ℕ).1 : ℕ) : ℤ) -
                  (((if (rowM (ty v)).isS=true then (0,1) else (0,0) : ℕ × ℕ).2 : ℕ) : ℤ)) =
                  -(((Vact.filter fun v=>(rowM (ty v)).isS=true).card : ℕ) : ℤ):=by
                rw [← sum_boole,← sum_neg_distrib];refine sum_congr rfl fun v _=>by split_ifs <;> simp
              rw [h1,hstar rfl];norm_num
          · simp only [hr1,↓reduceIte,Nat.cast_zero,sub_self,sum_const_zero,le_refl]
set_option maxHeartbeats 800000 in
private lemma tERS (L : Finset B13) {kTot : ℕ} (hk : kTot=6∨kTot=7)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (hb4 : ∀ b∈L,b.card≤ 4)
    (L3c n4 : ℕ)
    (hL3c : (L.filter fun b=>3≤ b.card).card=L3c)
    (hn4 : (L.filter fun b=>b.card=4).card=n4)
    (f : ↑(L.filter fun b=>3≤ b.card)→ Fin kTot)
    (hitMode : ℕ) (szs ws n4s : ℕ→ ℕ)
    (hSV : Bool) (minU : ℕ) (Vact : B13)
    (hminU : ∀ u : Fin 13,u∉Vact →
      minU≤ 2*((L.filter fun b=>3≤ b.card).filter fun b=>u∈b).card +
        ((L.filter fun b=>b.card=4).filter fun b=>u∈b).card)
    (ty : Fin 13→ ℕ) (rowM : ℕ→ TCM)
    (hd3 : ∀ v∈Vact,((L.filter fun b=>3≤ b.card).filter fun b=>v∈b).card=(rowM (ty v)).d3)
    (hd4 : ∀ v∈Vact,((L.filter fun b=>b.card=4).filter fun b=>v∈b).card=(rowM (ty v)).d4)
    (hmAll : ∀ v∈Vact,∀ c : Fin kTot,Nat.testBit (rowM (ty v)).mAll c.1=true↔v∈cS f c)
    (hbase : ∀ r : ℕ,∑ v∈Vact,pairZ (tBA kTot n4 hSV r (rowM (ty v))) ≤
      pairZ (tBB kTot hitMode L3c n4 szs ws n4s hSV r))
    (c : Fin kTot) (H uc : ℕ) (hH : H=13 - Vact.card)
    (huc : ∀ h : True,(Vact.filter fun v=>v∉cS f c).card=uc) (r : ℕ) :
    ∑ v∈Vact,pairZ (tEA kTot n4 hSV c.1 r (rowM (ty v))) ≤
      pairZ (tEB kTot hitMode L3c n4 szs ws n4s hSV minU H uc r):=by
  unfold tEA tEB pairZ
  dsimp only
  by_cases hr : r < (if Nat.beq kTot 6 then 102 else 131)
  · simp only [Nat.blt_eq,hr,decide_true,↓reduceIte]
    exact hbase r
  · simp only [Nat.blt_eq,hr,decide_false,Bool.false_eq_true,↓reduceIte]
    have hVle13 : Vact.card≤ 13:=(card_le_card (subset_univ _)).trans (by rw [card_univ,Fintype.card_fin])
    have hsum_d3 : ∑ v∈Vact,((rowM (ty v)).d3 : ℤ) =
        ((∑ v∈Vact,((L.filter fun b=>3≤ b.card).filter fun b=>v∈b).card : ℕ) : ℤ):=by
      rw [Nat.cast_sum];exact sum_congr rfl fun v hv=>by rw [← hd3 v hv]
    have hcases : r - (if Nat.beq kTot 6 then 102 else 131)=0∨r - (if Nat.beq kTot 6 then 102 else 131)=1∨
        r - (if Nat.beq kTot 6 then 102 else 131)=2∨r - (if Nat.beq kTot 6 then 102 else 131)=3∨
        r - (if Nat.beq kTot 6 then 102 else 131)=4∨r - (if Nat.beq kTot 6 then 102 else 131)=5∨
        r - (if Nat.beq kTot 6 then 102 else 131)=6∨r - (if Nat.beq kTot 6 then 102 else 131)=7∨
        8≤ r - (if Nat.beq kTot 6 then 102 else 131):=by omega
    rcases hcases with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
    · rw [h0];simp only [Nat.cast_one,Nat.cast_zero,sub_zero,sum_const,nsmul_eq_mul,mul_one];omega
    · rw [h1];simp only [Nat.cast_zero,Nat.cast_one,zero_sub,sum_const,nsmul_eq_mul,mul_neg_one];omega
    · rw [h2];simp only [Nat.cast_zero,zero_sub,sum_neg_distrib,Nat.cast_mul,Nat.cast_ofNat,← mul_sum,hsum_d3]
      have hcs:=hL3b L hsize hlin hcov hb4 Vact 1
      dsimp only at hcs;rw [hL3c,hn4,← hH] at hcs;omega
    · rw [h3];simp only [Nat.cast_zero,zero_sub,sum_neg_distrib,Nat.cast_mul,Nat.cast_ofNat,← mul_sum,hsum_d3]
      have hcs:=hL3b L hsize hlin hcov hb4 Vact 2
      dsimp only at hcs;rw [hL3c,hn4,← hH] at hcs;omega
    · rw [h4];simp only [Nat.cast_zero,zero_sub,sum_neg_distrib,Nat.cast_mul,Nat.cast_ofNat,← mul_sum,hsum_d3]
      have hcs:=hL3b L hsize hlin hcov hb4 Vact 3
      dsimp only at hcs;rw [hL3c,hn4,← hH] at hcs;omega
    · rw [h5];simp only [Nat.cast_zero,sub_zero]
      have hs : ∑ v∈Vact,((2*(rowM (ty v)).d3+(rowM (ty v)).d4 : ℕ) : ℤ) =
          ((∑ v∈Vact,(2*((L.filter fun b=>3≤ b.card).filter fun b=>v∈b).card +
            ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card) : ℕ) : ℤ):=by
        rw [Nat.cast_sum];exact sum_congr rfl fun v hv=>by rw [← hd3 v hv,← hd4 v hv]
      rw [hs]
      have hext:=tS234 L hsize hlin hcov hb4 Vact minU hminU
      dsimp only at hext;rw [hL3c,hn4,← hH] at hext;omega
    · rw [h6];simp only [Nat.cast_zero,sub_zero,tBeT _ _ (show c.1 < 7 by omega)]
      have hs : ∑ v∈Vact,((((if Nat.testBit (rowM (ty v)).mAll c.1 then (0,0) else (1,0) : ℕ × ℕ).1 : ℕ) : ℤ) -
          (((if Nat.testBit (rowM (ty v)).mAll c.1 then (0,0) else (1,0) : ℕ × ℕ).2 : ℕ) : ℤ)) =
          (((Vact.filter fun v=>v∉cS f c).card : ℕ) : ℤ):=by
        rw [← sum_boole];refine sum_congr rfl fun v hv=>?_
        by_cases hmem : v∈cS f c
        · rw [(hmAll v hv c).mpr hmem];simp [hmem]
        · rw [Bool.eq_false_iff.mpr fun h=>hmem ((hmAll v hv c).mp h)];simp [hmem]
      rw [hs,huc trivial]
    · rw [h7];simp only [Nat.cast_zero,zero_sub,tBeT _ _ (show c.1 < 7 by omega)]
      have hs : ∑ v∈Vact,((((if Nat.testBit (rowM (ty v)).mAll c.1 then (0,0) else (0,1) : ℕ × ℕ).1 : ℕ) : ℤ) -
          (((if Nat.testBit (rowM (ty v)).mAll c.1 then (0,0) else (0,1) : ℕ × ℕ).2 : ℕ) : ℤ)) =
          -(((Vact.filter fun v=>v∉cS f c).card : ℕ) : ℤ):=by
        rw [← sum_boole,← sum_neg_distrib];refine sum_congr rfl fun v hv=>?_
        by_cases hmem : v∈cS f c
        · rw [(hmAll v hv c).mpr hmem];simp [hmem]
        · rw [Bool.eq_false_iff.mpr fun h=>hmem ((hmAll v hv c).mp h)];simp [hmem]
      rw [hs,huc trivial]
    · rcases Nat.exists_eq_add_of_le h8 with ⟨k,hk'⟩
      rw [show r - (if Nat.beq kTot 6 then 102 else 131)=k+8 by omega];simp
private lemma tERS6 (L : Finset B13) {kTot : ℕ} (hk : kTot=6∨kTot=7)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (hb4 : ∀ b∈L,b.card≤ 4)
    (L3c n4 : ℕ)
    (hL3c : (L.filter fun b=>3≤ b.card).card=L3c)
    (hn4 : (L.filter fun b=>b.card=4).card=n4)
    (f : ↑(L.filter fun b=>3≤ b.card)→ Fin kTot)
    (hitMode : ℕ) (szs ws n4s : ℕ→ ℕ)
    (hSV : Bool) (minU : ℕ) (Vact : B13)
    (hminU : ∀ u : Fin 13,u∉Vact →
      minU≤ 2*((L.filter fun b=>3≤ b.card).filter fun b=>u∈b).card +
        ((L.filter fun b=>b.card=4).filter fun b=>u∈b).card)
    (ty : Fin 13→ ℕ) (rowM : ℕ→ TCM)
    (hd3 : ∀ v∈Vact,((L.filter fun b=>3≤ b.card).filter fun b=>v∈b).card=(rowM (ty v)).d3)
    (hd4 : ∀ v∈Vact,((L.filter fun b=>b.card=4).filter fun b=>v∈b).card=(rowM (ty v)).d4)
    (hmAll : ∀ v∈Vact,∀ c : Fin kTot,Nat.testBit (rowM (ty v)).mAll c.1=true↔v∈cS f c)
    (hbase : ∀ r : ℕ,∑ v∈Vact,pairZ (tBA kTot n4 hSV r (rowM (ty v))) ≤
      pairZ (tBB kTot hitMode L3c n4 szs ws n4s hSV r))
    (H : ℕ) (hH : H=13 - Vact.card) (r : ℕ)
    (hrlt : r < (if Nat.beq kTot 6 then 102 else 131)+6) :
    ∑ v∈Vact,pairZ (tEA kTot n4 hSV 0 r (rowM (ty v))) ≤
      pairZ (tEB kTot hitMode L3c n4 szs ws n4s hSV minU H 0 r):=by
  let c0 : Fin kTot:=⟨0,by omega⟩
  let uc0:=(Vact.filter fun v=>v∉cS f c0).card
  have hfull:=tERS L hk hsize hlin hcov hb4 L3c n4 hL3c hn4 f hitMode szs ws n4s
    hSV minU Vact hminU ty rowM hd3 hd4 hmAll hbase c0 H uc0 hH (fun _=>rfl) r
  have hBeq : tEB kTot hitMode L3c n4 szs ws n4s hSV minU H uc0 r =
      tEB kTot hitMode L3c n4 szs ws n4s hSV minU H 0 r:=by
    rcases hk with rfl | rfl
    · unfold tEB
      simp only [Nat.beq_refl,↓reduceIte] at hrlt ⊢
      by_cases h1 : r < 102
      · simp [Nat.blt_eq,h1]
      · simp only [Nat.blt_eq,h1,decide_false,Bool.false_eq_true,↓reduceIte]
        have hlt6 : r - 102 < 6:=by omega
        generalize r - 102=d at hlt6 ⊢;interval_cases d <;> rfl
    · unfold tEB
      simp only [show Nat.beq 7 6=false from rfl,Bool.false_eq_true,↓reduceIte] at hrlt ⊢
      by_cases h1 : r < 131
      · simp [Nat.blt_eq,h1]
      · simp only [Nat.blt_eq,h1,decide_false,Bool.false_eq_true,↓reduceIte]
        have hlt6 : r - 131 < 6:=by omega
        generalize r - 131=d at hlt6 ⊢;interval_cases d <;> rfl
  rw [hBeq] at hfull;exact hfull
private lemma sDcT {lam : List (ℕ × ℕ)} {f g : ℕ→ ℤ}
    (h : ∀ p∈lam,f p.1=g p.1) : sDot lam f=sDot lam g:=by
  induction lam with
  | nil=>rfl
  | cons hd tl ih =>
    simp only [sDot,List.foldl_cons,zero_add]
    have hshift : ∀ (l : List (ℕ × ℕ)) (fn : ℕ→ ℤ) (init : ℤ),
        l.foldl (fun acc p=>acc+(p.2 : ℤ)*fn p.1) init =
          init+l.foldl (fun acc p=>acc+(p.2 : ℤ)*fn p.1) 0:=by
      intro l fn;induction l with
      | nil=>intro init;simp
      | cons x xs ihs=>intro init;simp only [List.foldl_cons];rw [ihs,ihs (0+(x.2 : ℤ)*fn x.1)];ring
    rw [hshift tl f,hshift tl g,h hd List.mem_cons_self]
    congr 1;exact ih fun p hp=>h p (List.mem_cons_of_mem _ hp)
private lemma sparseDot_foldl_shift_d2 (qs : List (ℕ × ℕ)) (fn : ℕ→ ℤ) (init : ℤ) :
    qs.foldl (fun acc x=>acc+(x.2 : ℤ)*fn x.1) init=init+sDot qs fn:=by
  induction qs generalizing init with
  | nil=>simp [sDot]
  | cons y ys ihy =>
    simp only [List.foldl_cons,sDot]
    rw [ihy,ihy (0+(y.2 : ℤ)*fn y.1)];ring
private lemma tcMetaEq_eq {a b : TCM} (h : tME a b=true) : a=b:=by
  cases a;cases b
  simp only [tME,Bool.and_eq_true,Nat.beq_eq,beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩
  subst h1;subst h2;subst h3;subst h4;subst h5;rfl
private lemma tRMTS : ∀ (rows : List TCR) (types : List TCM),
    tRMT rows types=true →
    rows.length=types.length∧
    ∀ i (hi : i < types.length),(rows.getD i ⟨⟨0,0,0,0,false⟩,0,0,[]⟩).tm=types.get ⟨i,hi⟩
  | [],[],_=>⟨rfl,fun _ hi=>absurd hi (Nat.not_lt_zero _)⟩
  | r :: rs,t :: ts,h=>by
    simp only [tRMT,Bool.and_eq_true] at h
    have ⟨hlen,hget⟩:=tRMTS rs ts h.2
    refine ⟨by simp [hlen],fun i hi=>?_⟩
    cases i with
    | zero=>exact tcMetaEq_eq h.1
    | succ j=>exact hget j (Nat.lt_of_succ_lt_succ hi)
  | [],_ :: _,h=>by simp [tRMT] at h
  | _ :: _,[],h=>by simp [tRMT] at h
private lemma tEBFe (kTot hitMode L3c n4 : ℕ) (hk : kTot=6∨kTot=7)
    (szs ws n4s : ℕ→ ℕ) (hSV : Bool) (minU H uc : ℕ) (b0 : List (ℕ × ℕ))
    (hb0 : tB0M kTot hitMode L3c n4 szs ws n4s b0=true) :
    let nR0:=if Nat.beq kTot 6 then 102 else 131
    tEBF nR0 L3c n4 hSV minU H uc b0 =
      tEB kTot hitMode L3c n4 szs ws n4s hSV minU H uc:=by
  have hb0':=hb0
  unfold tB0M at hb0'
  obtain ⟨_,hall⟩:=Bool.and_eq_true _ _ |>.mp hb0'
  have hall:=List.all_eq_true.mp hall
  rcases hk with rfl | rfl
  · funext r
    unfold tEBF tEB
    by_cases hr1 : r < 100
    · have hr2 : r < 102:=by omega
      simp only [show Nat.beq 6 6=true by decide,↓reduceIte,Nat.blt_eq,hr1,hr2]
      have hm:=hall r (List.mem_range.mpr hr1)
      obtain ⟨h1,h2⟩:=Bool.and_eq_true _ _ |>.mp hm
      have h1:=Nat.beq_eq.mp h1;have h2:=Nat.beq_eq.mp h2
      have hbase_eq : tBB 6 hitMode L3c n4 szs ws n4s false r =
          tBB 6 hitMode L3c n4 szs ws n4s hSV r:=by
        unfold tBB;dsimp only
        by_cases h10 : r < 10
        · simp [Nat.blt_eq,h10]
        · by_cases hp : r < 40
          · simp [Nat.blt_eq,h10,hp]
          · simp [Nat.blt_eq,h10,hp,hr1]
      rw [← hbase_eq];exact Prod.ext h1 h2
    · by_cases hrS0 : r=100
      · subst hrS0;simp [tBB]
      · by_cases hrS1 : r=101
        · subst hrS1;simp [tBB]
        · have hr2 : ¬ r < 102:=by omega
          simp [Nat.blt_eq,Nat.beq_eq,hr1,hrS0,hrS1,hr2]
  · funext r
    unfold tEBF tEB
    by_cases hr1 : r < 129
    · have hr2 : r < 131:=by omega
      simp only [show Nat.beq 7 6=false by decide,Bool.false_eq_true,↓reduceIte,Nat.blt_eq,hr1,hr2]
      have hm:=hall r (List.mem_range.mpr hr1)
      obtain ⟨h1,h2⟩:=Bool.and_eq_true _ _ |>.mp hm
      have h1:=Nat.beq_eq.mp h1;have h2:=Nat.beq_eq.mp h2
      have hbase_eq : tBB 7 hitMode L3c n4 szs ws n4s false r =
          tBB 7 hitMode L3c n4 szs ws n4s hSV r:=by
        unfold tBB;dsimp only
        by_cases h10 : r < 10
        · simp [Nat.blt_eq,h10]
        · by_cases hp : r < 45
          · simp [Nat.blt_eq,h10,hp]
          · simp [Nat.blt_eq,h10,hp,hr1]
      rw [← hbase_eq];exact Prod.ext h1 h2
    · by_cases hrS0 : r=129
      · subst hrS0;simp [tBB]
      · by_cases hrS1 : r=130
        · subst hrS1;simp [tBB]
        · have hr2 : ¬ r < 131:=by omega
          simp [Nat.blt_eq,Nat.beq_eq,hr1,hrS0,hrS1,hr2]
private lemma checkTCInfeasFast_elim (kTot nR0 L3c n4 : ℕ)
    (hSV : Bool) (minU H uc c : ℕ) (b0 : List (ℕ × ℕ))
    (types : List TCM) (lam : List ℕ)
    (h : cIF kTot nR0 L3c n4 hSV minU H uc c b0 types lam=true) :
    (tDL (tEBF nR0 L3c n4 hSV minU H uc b0) lam 0 0).1 <
      (tDL (tEBF nR0 L3c n4 hSV minU H uc b0) lam 0 0).2∧
    ∀ t∈types,(tDL (fun r=>tEA kTot n4 hSV c r t) lam 0 0).2 ≤
      (tDL (fun r=>tEA kTot n4 hSV c r t) lam 0 0).1:=by
  cases lam with
  | nil=>simp [cIF] at h
  | cons p ps =>
    unfold cIF at h
    simp only [Bool.and_eq_true,Nat.ble_eq,List.all_eq_true] at h
    exact ⟨by omega,fun t ht=>h.2 t ht⟩
private lemma cIRe (kTot nR0 L3c n4 : ℕ)
    (hSV : Bool) (minU H uc c : ℕ) (b0 : List (ℕ × ℕ))
    (rows : List TCR) (lam : List ℕ)
    (h : cIR kTot nR0 L3c n4 hSV minU H uc c b0 rows lam=true) :
    (tDL (tEBF nR0 L3c n4 hSV minU H uc b0) lam 0 0).1 <
      (tDL (tEBF nR0 L3c n4 hSV minU H uc b0) lam 0 0).2∧
    ∀ t∈rows,(tDL (fun r=>tEA kTot n4 hSV c r t.tm) lam 0 0).2 ≤
      (tDL (fun r=>tEA kTot n4 hSV c r t.tm) lam 0 0).1:=by
  cases lam with
  | nil=>simp [cIR] at h
  | cons p ps =>
    unfold cIR at h
    simp only [Bool.and_eq_true,Nat.ble_eq,List.all_eq_true] at h
    exact ⟨by omega,fun t ht=>h.2 t ht⟩
set_option maxHeartbeats 1200000 in
private theorem cCB (L : Finset B13) {mAct : ℕ} (hmAct : mAct=5∨mAct=6)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (hb4 : ∀ b∈L,b.card≤ 4)
    (hno34 : ¬ ∃ b₁∈L,∃ b₂∈L,∃ b₃∈L,
      b₁.card=4∧b₂.card=4∧b₃.card=4∧Disjoint b₁ b₂∧Disjoint b₁ b₃∧Disjoint b₂ b₃)
    (hMcore : ∃ M⊆L,(∀ a∈L.filter fun b=>3≤ b.card,a∈M)∧
      (∀ a∈M,13≤ ((M.erase a).filter fun b=>(a∩b).Nonempty).card)∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b=>3≤ b.card)→ Fin k) (N : Fin k→ Finset B13),
        (∀ A B,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)∧
        (∀ c,∀ e₁∈N c,∀ e₂∈N c,e₁≠e₂→ Disjoint e₁ e₂)∧
        (∀ A e,e∈N (c3 A)→ Disjoint A.1 e)∧
        (∀ v,k+((M.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N).card≤ 13)∧
        ∀ B,B⊆univ.filter (fun v =>
            k+((M.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N).card=13) →
          B.Nonempty →
          ∃ x∈B,(((M.filter fun e=>e.card=2) \ univ.biUnion N).filter
            fun e=>x∈e∧e⊆B).card≤ 1)
    (L3c n4 : ℕ)
    (hL3c : (L.filter fun b=>3≤ b.card).card=L3c)
    (hn4 : (L.filter fun b=>b.card=4).card=n4)
    (hn4_ge3 : 3≤ n4) (hn4_le4 : n4≤ 4)
    (f : ↑(L.filter fun b=>3≤ b.card)→ Fin (mAct+1))
    (hf : ∀ A B,A≠B→ (A.1∩B.1).Nonempty→ f A≠f B)
    (hitMode : ℕ) (szs ws n4s : ℕ→ ℕ)
    (hsz : ∀ c : Fin (mAct+1),cSzK f c=szs c.1)
    (hwt : ∀ c : Fin (mAct+1),cWtK f c=ws c.1)
    (hn4c : ∀ c : Fin (mAct+1),cN4K f c=n4s c.1)
    (hHit : ∀ a b : Fin (mAct+1),∀ A,f A=a →
      tCH (mAct+1) hitMode szs ws n4s a.1 b.1 A.1.card=true →
      ∃ B,f B=b∧(A.1∩B.1).Nonempty)
    (m : ℕ) (o10c : Option ℕ) (aSS : Bool)
    (hSl_lt : aSS=true→ (cS f ⟨mAct,by omega⟩).card < 13 - mAct)
    (vstar : Option (Fin 13)) (Vact : B13)
    (hVstar_poss : m < (if mAct+1=6 then 9 else 11)→ tVP (mAct+1) szs ws n4s m o10c=true)
    (hminU : ∀ u : Fin 13,u∉Vact →
      (if Nat.beq (mAct+1) 6 then (if Nat.beq m 8&&aSS then 4 else 5) else 6) ≤
        2*((L.filter fun b=>3≤ b.card).filter fun b=>u∈b).card +
          ((L.filter fun b=>b.card=4).filter fun b=>u∈b).card)
    (ty : Fin 13→ ℕ)
    (hty_lt : ∀ v∈Vact,ty v < (tGT (mAct+1) szs ws n4s m o10c aSS).length)
    (hd3 : ∀ v∈Vact,((L.filter fun b=>3≤ b.card).filter fun b=>v∈b).card =
      ((tGT (mAct+1) szs ws n4s m o10c aSS).getD (ty v) ⟨0,0,0,0,false⟩).d3)
    (hd4 : ∀ v∈Vact,((L.filter fun b=>b.card=4).filter fun b=>v∈b).card =
      ((tGT (mAct+1) szs ws n4s m o10c aSS).getD (ty v) ⟨0,0,0,0,false⟩).d4)
    (hmAll : ∀ v∈Vact,∀ c : Fin (mAct+1),
      Nat.testBit ((tGT (mAct+1) szs ws n4s m o10c aSS).getD (ty v) ⟨0,0,0,0,false⟩).mAll c.1=true ↔
        v∈cS f c)
    (hstar : (Nat.blt m (if Nat.beq (mAct+1) 6 then 9 else 11)&&!(Nat.beq (mAct+1) 6&&Nat.beq m 8&&aSS))=true →
      (Vact.filter fun v=>((tGT (mAct+1) szs ws n4s m o10c aSS).getD (ty v) ⟨0,0,0,0,false⟩).isS=true).card=1)
    (hnd_Vact : ∀ v∈Vact,
      (L.filter fun e=>e.card=2∧v∈e).card -
        ((tGT (mAct+1) szs ws n4s m o10c aSS).getD (ty v) ⟨0,0,0,0,false⟩).nd ≤
        if vstar=some v then
          (if v∈cS f ⟨mAct,by omega⟩ then 12 - mAct else (if aSS then 13 - mAct else 12 - mAct))
        else (if v∈cS f ⟨mAct,by omega⟩ then 11 - mAct else 12 - mAct))
    (hnd_out : ∀ v : Fin 13,v∉Vact →
      (L.filter fun e=>e.card=2∧v∈e).card ≤
        if vstar=some v then
          (if v∈cS f ⟨mAct,by omega⟩ then 12 - mAct else (if aSS then 13 - mAct else 12 - mAct))
        else (if v∈cS f ⟨mAct,by omega⟩ then 11 - mAct else 12 - mAct))
    (havf : ∀ v∈Vact,∀ c : Fin mAct,v∉cS f ⟨c.1,by omega⟩ →
      tAv (mAct+1) hitMode szs ws n4s m o10c
        ((tGT (mAct+1) szs ws n4s m o10c aSS).getD (ty v) ⟨0,0,0,0,false⟩) c.1 ≤
        (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS f ⟨c.1,by omega⟩)).card)
    (b0 : List (ℕ × ℕ))
    (hb0 : tB0M (mAct+1) hitMode L3c n4 szs ws n4s b0=true)
    (br : TCBC)
    (hchk : cBr (mAct+1) hitMode L3c n4 szs ws n4s m o10c aSS b0 br=true) :
    False:=by
  have hk : mAct+1=6∨mAct+1=7:=by omega
  let types:=tGT (mAct+1) szs ws n4s m o10c aSS
  let rowM : ℕ→ TCM:=fun i=>types.getD i ⟨0,0,0,0,false⟩
  have hrowM : ∀ i (hi : i < types.length),rowM i=types.get ⟨i,hi⟩:=fun i hi=>by
    dsimp only [rowM];rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi];rfl
  let hSV:=Nat.blt m (if Nat.beq (mAct+1) 6 then 9 else 11)&&!(Nat.beq (mAct+1) 6&&Nat.beq m 8&&aSS)
  let minU:=if Nat.beq (mAct+1) 6 then (if Nat.beq m 8&&aSS then 4 else 5) else 6
  let nR0:=if Nat.beq (mAct+1) 6 then 102 else 131
  have hb0_ext : ∀ H uc,tEBF nR0 L3c n4 hSV minU H uc b0 =
      tEB (mAct+1) hitMode L3c n4 szs ws n4s hSV minU H uc:=fun H uc =>
    tEBFe (mAct+1) hitMode L3c n4 hk szs ws n4s hSV minU H uc b0 hb0
  have hb0_base : ∀ r,r < nR0→ tEBF nR0 0 0 hSV 0 0 0 b0 r =
      tBB (mAct+1) hitMode L3c n4 szs ws n4s hSV r:=fun r hr=>by
    have h1:=congrFun (tEBFe (mAct+1) hitMode L3c n4 hk szs ws n4s hSV 0 0 0 b0 hb0) r
    have h2 : tEBF nR0 0 0 hSV 0 0 0 b0 r =
        tEBF nR0 L3c n4 hSV 0 0 0 b0 r:=by
      unfold tEBF
      by_cases h100 : r < nR0 - 2
      · simp [Nat.blt_eq,h100]
      · by_cases h101 : r=nR0 - 2
        · simp [Nat.blt_eq,h100,Nat.beq_eq,h101]
        · have h102 : r=nR0 - 1:=by
            dsimp only [nR0] at *
            rcases hk with h6 | h7
            · simp [h6] at hr h100 h101 ⊢;omega
            · simp [h7] at hr h100 h101 ⊢;omega
          simp [Nat.blt_eq,Nat.beq_eq,h100,h101,h102]
    rw [h2,h1];unfold tEB;exact if_pos (Nat.blt_eq.mpr hr)
  have hbase : ∀ r : ℕ,∑ v∈Vact,pairZ (tBA (mAct+1) n4 hSV r (rowM (ty v))) ≤
      pairZ (tBB (mAct+1) hitMode L3c n4 szs ws n4s hSV r) :=
    tBRS L hk hsize hlin hcov hb4 hno34 L3c n4 hL3c hn4 hn4_ge3 hn4_le4 f hf
      hitMode szs ws n4s hsz hwt hn4c hHit hSV Vact types ty hty_lt rowM hrowM hd3 hd4 hmAll hstar
  unfold cBr at hchk
  have hmAct_eq : mAct+1 - 1=mAct:=by omega
  rw [hmAct_eq] at hchk
  cases br with
  | noVs =>
    simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.blt_eq,Nat.beq_eq] at hchk
    have hm_lt : m < (if mAct+1=6 then 9 else 11):=by split_ifs at hchk ⊢ <;> omega
    have htp:=hVstar_poss hm_lt
    rw [htp] at hchk;exact absurd hchk.2 (by decide)
  | empty =>
    have hemp : types=[]:=List.isEmpty_iff.mp hchk
    have hVemp : Vact=∅:=eq_empty_iff_forall_notMem.mpr fun v hv=>by
      have:=hty_lt v hv;change ty v < types.length at this;rw [hemp] at this;simp at this
    exact cDFTC L hMcore mAct (by omega) aSS f hf
      (fun i : Fin mAct=>⟨i.1,by omega⟩) (fun a b h=>Fin.ext (Fin.mk.inj h))
      ⟨mAct,by omega⟩ (fun i h=>by have:=congrArg Fin.val h;dsimp only at this;have:=i.2;omega)
      (fun c=>ws c.1) (fun c=>(cScWK f hf _).trans (hwt _))
      hSl_lt vstar ∅ 0 1 (fun _=>0) (fun v hv=>absurd hv (notMem_empty _))
      (fun _=>0) (fun _ _=>false) (fun _ _=>false) (fun _ _=>0) (fun _ _=>0) (fun _ _=>0) (fun _ _=>0)
      (by simp [cFT]) (fun v hv=>absurd hv (notMem_empty _))
      (fun v _=>hnd_out v (by rw [hVemp];exact notMem_empty _))
      (fun v hv=>absurd hv (notMem_empty _)) (fun v hv=>absurd hv (notMem_empty _))
      (fun _ _ _ _ _=>by simp)
  | infeas lam =>
    obtain ⟨hlam_lt,hci⟩:=Bool.and_eq_true _ _ |>.mp hchk
    simp only [List.all_eq_true,Nat.blt_eq] at hlam_lt
    have hlt : ∀ r,r < nR0→ tEA (mAct+1) n4 hSV 0 r=tBA (mAct+1) n4 hSV r:=fun r hr=>by
      funext t;unfold tEA;exact if_pos (Nat.blt_eq.mpr hr)
    have hltB : ∀ r,r < nR0→ tEB (mAct+1) hitMode L3c n4 szs ws n4s hSV minU 0 0 r =
        tBB (mAct+1) hitMode L3c n4 szs ws n4s hSV r:=fun r hr=>by
      unfold tEB;exact if_pos (Nat.blt_eq.mpr hr)
    obtain ⟨hci1,hci2⟩:=checkTCInfeasFast_elim _ _ _ _ _ _ _ _ _ _ _ _ hci
    rw [hb0_ext 0 0] at hci1
    refine fDI Vact ty
      (fun r i=>pairZ (tBA (mAct+1) n4 hSV r (rowM i)))
      (fun r=>pairZ (tBB (mAct+1) hitMode L3c n4 szs ws n4s hSV r))
      hbase (tUP lam) ?_ ?_
    · intro v hv
      have hi:=hty_lt v hv
      have hcol:=hci2 (types.get ⟨ty v,hi⟩) (List.get_mem types ⟨ty v,hi⟩)
      rw [← hrowM (ty v) hi] at hcol
      have hdot:=tDLsD (fun r=>tEA (mAct+1) n4 hSV 0 r (rowM (ty v)))
        (fun r=>pairZ (tEA (mAct+1) n4 hSV 0 r (rowM (ty v)))) (fun _=>rfl) lam
      have hcongr : sDot (tUP lam) (fun r=>pairZ (tEA (mAct+1) n4 hSV 0 r (rowM (ty v)))) =
          sDot (tUP lam) (fun r=>pairZ (tBA (mAct+1) n4 hSV r (rowM (ty v)))):=by
        refine sDcT fun q hq=>?_
        obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hq
        exact congrArg (fun fn=>pairZ (fn (rowM (ty v)))) (hlt (x % 256) (hlam_lt x hx))
      rw [hcongr] at hdot;dsimp only [hSV,minU] at hdot ⊢;omega
    · have hdotB:=tDLsD
        (tEB (mAct+1) hitMode L3c n4 szs ws n4s hSV minU 0 0)
        (fun r=>pairZ (tEB (mAct+1) hitMode L3c n4 szs ws n4s hSV minU 0 0 r))
        (fun _=>rfl) lam
      have hcongr : sDot (tUP lam)
          (fun r=>pairZ (tEB (mAct+1) hitMode L3c n4 szs ws n4s hSV minU 0 0 r)) =
          sDot (tUP lam)
          (fun r=>pairZ (tBB (mAct+1) hitMode L3c n4 szs ws n4s hSV r)):=by
        refine sDcT fun q hq=>?_
        obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hq
        exact congrArg pairZ (hltB (x % 256) (hlam_lt x hx))
      rw [hcongr] at hdotB;dsimp only [hSV,minU] at hci1 hdotB ⊢;omega
  | flow D rows hInf cHucInf caps =>
    obtain ⟨h0,hCaps⟩:=Bool.and_eq_true _ _ |>.mp hchk
    obtain ⟨h1,hCHucInf⟩:=Bool.and_eq_true _ _ |>.mp h0
    obtain ⟨h2,hHInf⟩:=Bool.and_eq_true _ _ |>.mp h1
    obtain ⟨h3,hFlowRows⟩:=Bool.and_eq_true _ _ |>.mp h2
    obtain ⟨hDpos,hrm⟩:=Bool.and_eq_true _ _ |>.mp h3
    have hDpos : 0 < D:=Nat.blt_eq.mp hDpos
    obtain ⟨hrlen,hrmeta⟩:=tRMTS rows types hrm
    have hFlowRows:=List.all_eq_true.mp hFlowRows
    have hHInf:=List.all_eq_true.mp hHInf
    have hCHucInf:=List.all_eq_true.mp hCHucInf
    let rowD : ℕ→ TCR:=fun i=>rows.getD i ⟨⟨0,0,0,0,false⟩,0,0,[]⟩
    have hrowD_mem : ∀ i (hi : i < types.length),rowD i∈rows:=fun i hi=>by
      have hi2 : i < rows.length:=by omega
      have heq : rowD i=rows.get ⟨i,hi2⟩:=by dsimp only [rowD];rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi2];rfl
      rw [heq];exact List.get_mem rows ⟨i,hi2⟩
    have hrowD_meta : ∀ i (hi : i < types.length),(rowD i).tm=rowM i:=fun i hi =>
      (hrmeta i hi).trans (hrowM i hi).symm
    have hInfeas_rows : ∀ (c : Fin (mAct+1)) (H uc : ℕ) (lam : List ℕ),
        (∀ r,∑ v∈Vact,pairZ (tEA (mAct+1) n4 hSV c.1 r (rowM (ty v))) ≤
          pairZ (tEB (mAct+1) hitMode L3c n4 szs ws n4s hSV minU H uc r)) →
        cIR (mAct+1) nR0 L3c n4 hSV minU H uc c.1 b0 rows lam=true→ False:=by
      intro c H uc lam hext hci
      obtain ⟨hci1,hci2⟩:=cIRe _ _ _ _ _ _ _ _ _ _ _ _ hci
      rw [hb0_ext H uc] at hci1
      refine fDI Vact ty
        (fun r i=>pairZ (tEA (mAct+1) n4 hSV c.1 r (rowM i)))
        (fun r=>pairZ (tEB (mAct+1) hitMode L3c n4 szs ws n4s hSV minU H uc r))
        hext (tUP lam) ?_ ?_
      · intro v hv
        have hi:=hty_lt v hv
        have hcol:=hci2 (rowD (ty v)) (hrowD_mem (ty v) hi)
        rw [hrowD_meta (ty v) hi] at hcol
        have hdot:=tDLsD (fun r=>tEA (mAct+1) n4 hSV c.1 r (rowM (ty v)))
          (fun r=>pairZ (tEA (mAct+1) n4 hSV c.1 r (rowM (ty v)))) (fun _=>rfl) lam
        omega
      · have hdotB:=tDLsD
          (tEB (mAct+1) hitMode L3c n4 szs ws n4s hSV minU H uc)
          (fun r=>pairZ (tEB (mAct+1) hitMode L3c n4 szs ws n4s hSV minU H uc r))
          (fun _=>rfl) lam
        omega
    have hFlowTab : cFT mAct types.length D
        (fun i=>(rowM i).nd)
        (fun i c=>(rowD i).cAllow c)
        (fun i c=>(rowD i).cPairG c)
        (fun i c=>tAv (mAct+1) hitMode szs ws n4s m o10c (rowM i) c)
        (fun i c=>(rowD i).cPrev c)
        (fun i c=>if (rowD i).cAllow c then (rowD i).cSc c else 0)
        (fun i c=>(rowD i).cX c)=true:=by
      unfold cFT
      simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,List.all_eq_true,List.mem_range]
      refine ⟨hDpos,fun i hi=>?_⟩
      have hfr:=hFlowRows (rowD i) (hrowD_mem i hi)
      rw [hrowD_meta i hi] at hfr
      simp only [Bool.and_eq_true,Nat.ble_eq,List.all_eq_true,List.mem_range] at hfr
      refine ⟨⟨hfr.1.1,hfr.1.2⟩,fun c hc=>?_⟩
      have hfc:=hfr.2 c hc
      refine ⟨hfc.1,?_⟩
      by_cases hal : (rowD i).cAllow c=true
      · rw [if_pos hal] at hfc ⊢
        simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,Nat.beq_eq,hal,↓reduceIte] at hfc ⊢
        have hpr_eq : (rowD i).cPrev c=min ((rowM i).nd - 1) (pGPN (fun c=>(rowD i).cAllow c) (fun c=>(rowD i).cPairG c) c) :=
          hfc.2.1.1.2
        refine ⟨⟨by omega,by omega⟩,hpr_eq⟩
      · rw [if_neg hal] at hfc ⊢
        simp only [Bool.and_eq_true,Nat.beq_eq,hal,↓reduceIte] at hfc ⊢
        exact ⟨hfc.2,rfl⟩
    have hallow_disj : ∀ v∈Vact,∀ c : Fin mAct,(rowD (ty v)).cAllow c.1=true →
        v∉cS f ⟨c.1,by omega⟩:=fun v hv c hal hvS=>by
      have hi:=hty_lt v hv
      have hfr:=hFlowRows (rowD (ty v)) (hrowD_mem (ty v) hi)
      rw [hrowD_meta (ty v) hi] at hfr
      simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range] at hfr
      have hfc:=(hfr.2 c.1 c.2).2
      rw [if_pos hal] at hfc
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at hfc
      have htb:=(hmAll v hv ⟨c.1,by omega⟩).mpr hvS
      rw [htb] at hfc;exact absurd hfc.1.1.1 (by decide)
    have hallow_sc : ∀ i (hi : i < types.length) (c : Fin mAct),(rowD i).cAllow c.1=true →
        (rowD i).cSc c.1=tAv (mAct+1) hitMode szs ws n4s m o10c (rowM i) c.1 - (rowD i).cPrev c.1:=fun i hi c hal=>by
      have hfr:=hFlowRows (rowD i) (hrowD_mem i hi)
      rw [hrowD_meta i hi] at hfr
      simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range] at hfr
      have hfc:=(hfr.2 c.1 c.2).2
      rw [if_pos hal] at hfc
      simp only [Bool.and_eq_true,Nat.beq_eq] at hfc
      omega
    refine cDFTC L hMcore mAct (by omega) aSS f hf
      (fun i : Fin mAct=>⟨i.1,by omega⟩) (fun a b h=>Fin.ext (Fin.mk.inj h))
      ⟨mAct,by omega⟩ (fun i h=>by have:=congrArg Fin.val h;dsimp only at this;have:=i.2;omega)
      (fun c=>ws c.1) (fun c=>(cScWK f hf _).trans (hwt _))
      hSl_lt vstar Vact types.length D ty hty_lt
      (fun i=>(rowM i).nd)
      (fun i c=>(rowD i).cAllow c)
      (fun i c=>(rowD i).cPairG c)
      (fun i c=>tAv (mAct+1) hitMode szs ws n4s m o10c (rowM i) c)
      (fun i c=>(rowD i).cPrev c)
      (fun i c=>if (rowD i).cAllow c then (rowD i).cSc c else 0)
      (fun i c=>(rowD i).cX c)
      hFlowTab hnd_Vact hnd_out hallow_disj
      (fun v hv c hal=>havf v hv c (hallow_disj v hv c hal)) ?_
    intro c b hb1 hblt hev_skip
    have hcb:=List.all_eq_true.mp (List.all_eq_true.mp hCaps c.1 (List.mem_range.mpr c.2)) b (List.mem_range.mpr hblt)
    have hcond : (Nat.blt 0 b&&!(Nat.beq ((13 - ws c.1) % 2) 0&&Nat.beq b (13 - ws c.1 - 1)))=true:=by
      rw [Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true',Bool.and_eq_false_iff]
      refine ⟨by omega,?_⟩
      by_cases h1 : (13 - ws c.1) % 2=0
      · right;exact Bool.eq_false_iff.mpr fun h2=>hev_skip ⟨h1,Nat.beq_eq.mp h2⟩
      · left;exact Bool.eq_false_iff.mpr fun h2=>h1 (Nat.beq_eq.mp h2)
    rw [if_pos hcond] at hcb
    let Ac : B13:=Vact.filter fun v=>(rowD (ty v)).cAllow c.1=true∧
      (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS f ⟨c.1,by omega⟩)).card -
        (rowD (ty v)).cPrev c.1≤ b
    have hAc_sub : Ac⊆Vact:=filter_subset _ _
    have hAc_in : ∀ v∈Ac,(rowD (ty v)).cAllow c.1=true∧(rowD (ty v)).cSc c.1≤ b:=fun v hv=>by
      obtain ⟨hvV,hal,hle⟩:=mem_filter.mp hv
      have hav : tAv (mAct+1) hitMode szs ws n4s m o10c (rowM (ty v)) c.1 ≤
          (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS f ⟨c.1,by omega⟩)).card :=
        havf v hvV c (hallow_disj v hvV c hal)
      have hsc:=hallow_sc (ty v) (hty_lt v hvV) c hal
      exact ⟨hal,by omega⟩
    by_cases hAllEmpty : (rows.all fun t=>!(t.cAllow c.1&&Nat.ble (t.cSc c.1) b))=true
    · have hemp : Ac=∅:=eq_empty_iff_forall_notMem.mpr fun v hv=>by
        have h1:=hAc_in v hv
        have h2:=List.all_eq_true.mp hAllEmpty (rowD (ty v)) (hrowD_mem (ty v) (hty_lt v (hAc_sub hv)))
        simp only [Bool.not_eq_true',Bool.and_eq_false_iff] at h2
        rcases h2 with h2 | h2
        · rw [h1.1] at h2;exact absurd h2 (by decide)
        · rw [Nat.ble_eq.mpr h1.2] at h2;exact absurd h2 (by decide)
      change ∑ v∈Ac,(rowD (ty v)).cX c.1≤ D*b
      rw [hemp,sum_empty];exact Nat.zero_le _
    · rw [if_neg hAllEmpty] at hcb
      cases hlk : tLk (c.1*16+b) caps with
      | none=>rw [hlk] at hcb;simp at hcb
      | some cap =>
        rw [hlk] at hcb
        cases cap with
        | univ sLam lam =>
          unfold cUF at hcb
          obtain ⟨h1,h2⟩:=Bool.and_eq_true _ _ |>.mp hcb
          obtain ⟨hSpos,hlam_lt⟩:=Bool.and_eq_true _ _ |>.mp h1
          have hSpos : 0 < sLam:=Nat.blt_eq.mp hSpos
          have hlam_lt:=fun x hx=>Nat.blt_eq.mp (List.all_eq_true.mp hlam_lt x hx)
          obtain ⟨hrhs,hcols⟩:=Bool.and_eq_true _ _ |>.mp h2
          have hrhs:=Nat.ble_eq.mp hrhs
          have hcols:=List.all_eq_true.mp hcols
          refine fDBC Vact Ac hAc_sub ty
            (fun i=>(rowD i).cX c.1) (fun _=>0) (fun i=>(rowM i).d3) (fun i=>(rowM i).d4)
            D b 0 0 0 (by simp)
            (fun r i=>pairZ (tBA (mAct+1) n4 hSV r (rowM i)))
            (fun r=>pairZ (tBB (mAct+1) hitMode L3c n4 szs ws n4s hSV r))
            hbase sLam 0 hSpos (tUP lam) ?_ ?_ ?_
          · intro v hvA
            have hi:=hty_lt v (hAc_sub hvA)
            have hc:=Nat.ble_eq.mp (hcols (rowD (ty v)) (hrowD_mem (ty v) hi))
            rw [hrowD_meta (ty v) hi] at hc
            have hin:=hAc_in v hvA
            have hcondA : ((rowD (ty v)).cAllow c.1&&Nat.ble ((rowD (ty v)).cSc c.1) b)=true:=by
              simp [hin.1,Nat.ble_eq,hin.2]
            rw [if_pos hcondA] at hc
            have hdot:=tDLsD (fun r=>tBA (mAct+1) n4 hSV r (rowM (ty v)))
              (fun r=>pairZ (tBA (mAct+1) n4 hSV r (rowM (ty v)))) (fun _=>rfl) lam
            dsimp only [hSV] at hdot ⊢
            simp only [zero_mul,Nat.sub_zero,Nat.cast_zero,add_zero];omega
          · intro v hvV _
            have hi:=hty_lt v hvV
            have hc:=Nat.ble_eq.mp (hcols (rowD (ty v)) (hrowD_mem (ty v) hi))
            rw [hrowD_meta (ty v) hi] at hc
            have hdot:=tDLsD (fun r=>tBA (mAct+1) n4 hSV r (rowM (ty v)))
              (fun r=>pairZ (tBA (mAct+1) n4 hSV r (rowM (ty v)))) (fun _=>rfl) lam
            dsimp only [hSV] at hdot ⊢
            simp only [Nat.cast_zero,zero_mul]
            by_cases hcondA : ((rowD (ty v)).cAllow c.1&&Nat.ble ((rowD (ty v)).cSc c.1) b)=true
            · rw [if_pos hcondA] at hc;omega
            · rw [if_neg hcondA] at hc;omega
          · have hdotB:=tDLsD (tEBF nR0 0 0 hSV 0 0 0 b0)
              (fun r=>pairZ (tEBF nR0 0 0 hSV 0 0 0 b0 r)) (fun _=>rfl) lam
            have hcongr : sDot (tUP lam) (fun r=>pairZ (tEBF nR0 0 0 hSV 0 0 0 b0 r)) =
                sDot (tUP lam) (fun r=>pairZ (tBB (mAct+1) hitMode L3c n4 szs ws n4s hSV r)):=by
              refine sDcT fun q hq=>?_
              obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hq
              exact congrArg pairZ (hb0_base (x % 256) (hlam_lt x hx))
            rw [hcongr] at hdotB
            dsimp only [nR0,hSV] at hdotB hrhs ⊢
            simp only [Nat.cast_zero,zero_mul,add_zero];omega
        | split subs =>
          let H : ℕ:=13 - Vact.card
          have hHlt : H < 14:=by omega
          let Uset : B13:=Vact.filter fun v=>v∉cS f ⟨c.1,by omega⟩
          let uc : ℕ:=Uset.card
          have huc_le1 : uc≤ 13 - H:=by
            have : Vact.card≤ 13:=(card_le_card (subset_univ _)).trans (by rw [card_univ,Fintype.card_fin])
            have : uc≤ Vact.card:=card_le_card (filter_subset _ _)
            omega
          have huc_le2 : uc≤ 13 - ws c.1:=by
            have hsub : Uset⊆univ \ cS f ⟨c.1,by omega⟩:=fun v hv =>
              mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
            have hle:=card_le_card hsub
            rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,cScWK f hf,hwt ⟨c.1,by omega⟩] at hle
            exact hle
          have hAc_sub_U : Ac⊆Uset:=fun v hv =>
            mem_filter.mpr ⟨hAc_sub hv,hallow_disj v (hAc_sub hv) c (mem_filter.mp hv).2.1⟩
          by_cases huc_le_b : uc≤ b
          · change ∑ v∈Ac,(rowD (ty v)).cX c.1≤ D*b
            calc ∑ v∈Ac,(rowD (ty v)).cX c.1
                ≤ ∑ _v∈Ac,D:=sum_le_sum fun v hv=>by
                    have hfr:=hFlowRows (rowD (ty v)) (hrowD_mem (ty v) (hty_lt v (hAc_sub hv)))
                    simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range,Nat.ble_eq] at hfr
                    exact (hfr.2 c.1 c.2).1
              _=D*Ac.card:=by rw [sum_const,smul_eq_mul,mul_comm]
              _≤ D*uc:=Nat.mul_le_mul_left D (card_le_card hAc_sub_U)
              _≤ D*b:=Nat.mul_le_mul_left D huc_le_b
          · have hb_lt_uc : b < uc:=by omega
            have hsp:=List.all_eq_true.mp hcb H (List.mem_range.mpr hHlt)
            cases hHlk : tLk H hInf with
            | some lam =>
              exfalso
              have hm:=hHInf (H,lam) (tcLookup_mem hHlk)
              obtain ⟨hmlt,hci⟩:=Bool.and_eq_true _ _ |>.mp hm
              have hmlt:=fun x hx=>Nat.blt_eq.mp (List.all_eq_true.mp hmlt x hx)
              dsimp only at hci
              obtain ⟨hci1,hci2⟩:=cIRe _ _ _ _ _ _ _ _ _ _ _ _ hci
              rw [hb0_ext H 0] at hci1
              have hrows6 : ∀ q∈tUP lam,
                  ∑ v∈Vact,pairZ (tEA (mAct+1) n4 hSV 0 q.1 (rowM (ty v))) ≤
                    pairZ (tEB (mAct+1) hitMode L3c n4 szs ws n4s hSV minU H 0 q.1):=by
                intro q hq;obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hq
                exact tERS6 L hk hsize hlin hcov hb4 L3c n4 hL3c hn4 f hitMode szs ws n4s
                  hSV minU Vact hminU ty rowM hd3 hd4 hmAll hbase H rfl (x % 256) (hmlt x hx)
              have h1 : (0 : ℤ)≤ ∑ v∈Vact,sDot (tUP lam)
                  (fun r=>pairZ (tEA (mAct+1) n4 hSV 0 r (rowM (ty v)))) :=
                sum_nonneg fun v hv=>by
                  have hi:=hty_lt v hv
                  have hcol:=hci2 (rowD (ty v)) (hrowD_mem (ty v) hi)
                  rw [hrowD_meta (ty v) hi] at hcol
                  have hdot:=tDLsD (fun r=>tEA (mAct+1) n4 hSV 0 r (rowM (ty v)))
                    (fun r=>pairZ (tEA (mAct+1) n4 hSV 0 r (rowM (ty v)))) (fun _=>rfl) lam
                  dsimp only [hSV] at hdot ⊢;omega
              have h2 : ∑ v∈Vact,sDot (tUP lam)
                  (fun r=>pairZ (tEA (mAct+1) n4 hSV 0 r (rowM (ty v)))) ≤
                  sDot (tUP lam)
                  (fun r=>pairZ (tEB (mAct+1) hitMode L3c n4 szs ws n4s hSV minU H 0 r)):=by
                rw [sparseDot_sum]
                have hle : ∀ (l : List (ℕ × ℕ)),(∀ q∈l,
                    ∑ v∈Vact,pairZ (tEA (mAct+1) n4 hSV 0 q.1 (rowM (ty v))) ≤
                      pairZ (tEB (mAct+1) hitMode L3c n4 szs ws n4s hSV minU H 0 q.1)) →
                    sDot l (fun r=>∑ v∈Vact,pairZ (tEA (mAct+1) n4 hSV 0 r (rowM (ty v)))) ≤
                    sDot l (fun r=>pairZ (tEB (mAct+1) hitMode L3c n4 szs ws n4s hSV minU H 0 r)):=by
                  intro l;induction l with
                  | nil=>intro _;simp [sDot]
                  | cons q qs ihq =>
                    intro hq;simp only [sDot,List.foldl_cons,zero_add]
                    rw [sparseDot_foldl_shift_d2 qs (fun r=>∑ v∈Vact,pairZ (tEA (mAct+1) n4 hSV 0 r (rowM (ty v)))),
                        sparseDot_foldl_shift_d2 qs (fun r=>pairZ (tEB (mAct+1) hitMode L3c n4 szs ws n4s hSV minU H 0 r))]
                    have hq1:=mul_le_mul_of_nonneg_left (hq q List.mem_cons_self) (Int.natCast_nonneg q.2)
                    have hq2:=ihq fun x hx=>hq x (List.mem_cons_of_mem _ hx)
                    linarith
                exact hle _ hrows6
              have hdotB:=tDLsD
                (tEB (mAct+1) hitMode L3c n4 szs ws n4s hSV minU H 0)
                (fun r=>pairZ (tEB (mAct+1) hitMode L3c n4 szs ws n4s hSV minU H 0 r))
                (fun _=>rfl) lam
              dsimp only [hSV,minU] at hci1 h1 h2 hdotB;omega
            | none =>
              rw [hHlk] at hsp
              have huc_lt : uc < min (13 - H) (13 - ws c.1)+1:=by omega
              have hsp2:=List.all_eq_true.mp hsp uc (List.mem_range.mpr huc_lt)
              rw [if_pos (Nat.blt_eq.mpr hb_lt_uc)] at hsp2
              have hext_all : ∀ r,∑ v∈Vact,pairZ (tEA (mAct+1) n4 hSV c.1 r (rowM (ty v))) ≤
                  pairZ (tEB (mAct+1) hitMode L3c n4 szs ws n4s hSV minU H uc r) :=
                tERS L hk hsize hlin hcov hb4 L3c n4 hL3c hn4 f hitMode szs ws n4s
                  hSV minU Vact hminU ty rowM hd3 hd4 hmAll hbase ⟨c.1,by omega⟩ H uc rfl (fun _=>rfl)
              have hkey_dec : (c.1*256+H*16+uc) / 256=c.1∧
                  ((c.1*256+H*16+uc) % 256) / 16=H∧
                  (c.1*256+H*16+uc) % 16=uc:=by omega
              cases hClk : tLk (c.1*256+H*16+uc) cHucInf with
              | some lam =>
                exfalso
                have hm:=hCHucInf (c.1*256+H*16+uc,lam) (tcLookup_mem hClk)
                dsimp only at hm;rw [hkey_dec.1,hkey_dec.2.1,hkey_dec.2.2] at hm
                exact hInfeas_rows ⟨c.1,by omega⟩ H uc lam hext_all hm
              | none =>
                rw [hClk] at hsp2
                cases hSlk : tLk (H*16+uc) subs with
                | none=>rw [hSlk] at hsp2;simp at hsp2
                | some sc =>
                  rw [hSlk] at hsp2
                  cases sc with
                  | infeas lam =>
                    exact absurd (hInfeas_rows ⟨c.1,by omega⟩ H uc lam hext_all hsp2) id
                  | bcpen sLam mu lam =>
                    unfold cBF at hsp2
                    obtain ⟨hSpos,h2⟩:=Bool.and_eq_true _ _ |>.mp hsp2
                    have hSpos : 0 < sLam:=Nat.blt_eq.mp hSpos
                    obtain ⟨hrhs,hcols⟩:=Bool.and_eq_true _ _ |>.mp h2
                    have hrhs:=Nat.ble_eq.mp hrhs
                    have hcols:=List.all_eq_true.mp hcols
                    have hPAA : ∑ v∈Ac,(uc - 1 - b - (rowD (ty v)).cPrev c.1) +
                        (6*L3c+6*n4) ≤
                        ∑ v∈Vact,(4*(rowM (ty v)).d3+2*(rowM (ty v)).d4)+H*(H - 1):=by
                      have hord:=bcOPB L hsize hlin hcov hb4 Vact
                      dsimp only at hord;rw [hL3c,hn4] at hord
                      have hsum_V : ∑ v∈Vact,(4*(rowM (ty v)).d3+2*(rowM (ty v)).d4) =
                          ∑ v∈Vact,(4*((L.filter fun b=>3≤ b.card).filter fun b=>v∈b).card +
                            2*((L.filter fun b=>b.card=4).filter fun b=>v∈b).card) :=
                        sum_congr rfl fun v hv=>by rw [← hd3 v hv,← hd4 v hv]
                      have hdef_le : ∑ v∈Ac,(uc - 1 - b - (rowD (ty v)).cPrev c.1) ≤
                          ∑ v∈Vact,(Vact.filter fun w=>nL2R L v w).card:=by
                        calc ∑ v∈Ac,(uc - 1 - b - (rowD (ty v)).cPrev c.1)
                            ≤ ∑ v∈Ac,(Vact.filter fun w=>nL2R L v w).card:=sum_le_sum fun v hv=>by
                              have hlt_b:=(mem_filter.mp hv).2.2
                              have hvU : v∈Uset:=hAc_sub_U hv
                              have hsplit : (Uset.erase v).card =
                                  ((Uset.erase v).filter fun w=>nL2R L v w).card +
                                  ((Uset.erase v).filter fun w=>¬ nL2R L v w).card:=by
                                rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2=>h2 h1)]
                                congr 1;ext w;by_cases h : nL2R L v w <;> simp [h]
                              have hL2_le : ((Uset.erase v).filter fun w=>¬ nL2R L v w).card ≤
                                  (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS f ⟨c.1,by omega⟩)).card:=by
                                let E2:=L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS f ⟨c.1,by omega⟩)
                                have hmap : ((Uset.erase v).filter fun w=>¬ nL2R L v w).image (fun w=>({v,w} : B13))⊆E2:=by
                                  intro e he;obtain ⟨w,hw,rfl⟩:=mem_image.mp he
                                  obtain ⟨hwer,hnot⟩:=mem_filter.mp hw
                                  obtain ⟨hwne,hwU⟩:=mem_erase.mp hwer
                                  have hex2 : ∃ e'∈L,e'.card=2∧v∈e'∧w∈e':=by
                                    by_contra hno;push Not at hno
                                    exact hnot ⟨hwne.symm,fun e' heL he2 ⟨hv',hw'⟩=>hno e' heL he2 hv' hw'⟩
                                  obtain ⟨e',he'L,he'2,hve',hwe'⟩:=hex2
                                  have heq : e'={v,w}:=(eq_of_subset_of_card_le
                                    (insert_subset hve' (singleton_subset_iff.mpr hwe')) (by rw [card_pair hwne.symm,he'2])).symm
                                  refine mem_filter.mpr ⟨heq ▸ he'L,card_pair hwne.symm,mem_insert_self _ _,disjoint_left.mpr fun x hx hxS=>?_⟩
                                  rcases mem_insert.mp hx with rfl | hx'
                                  · exact (mem_filter.mp hvU).2 hxS
                                  · exact (mem_filter.mp hwU).2 (mem_singleton.mp hx' ▸ hxS)
                                have hinj : Function.Injective (fun w : Fin 13=>({v,w} : B13)):=fun w1 w2 h=>by
                                  dsimp only at h
                                  have h1 : w1∈({v,w2} : B13):=h ▸ mem_insert_of_mem (mem_singleton_self w1)
                                  have h2 : w2∈({v,w1} : B13):=h.symm ▸ mem_insert_of_mem (mem_singleton_self w2)
                                  simp only [mem_insert,mem_singleton] at h1 h2
                                  rcases h1 with rfl | rfl;rcases h2 with rfl | rfl <;> rfl;rfl
                                rw [← card_image_of_injective _ hinj];exact card_le_card hmap
                              have hsub_V : (Uset.erase v).filter (fun w=>nL2R L v w)⊆Vact.filter fun w=>nL2R L v w :=
                                fun w hw=>mem_filter.mpr ⟨(mem_filter.mp (mem_of_mem_erase (mem_filter.mp hw).1)).1,(mem_filter.mp hw).2⟩
                              have her:=card_erase_of_mem hvU
                              have hle_V:=card_le_card hsub_V
                              dsimp only [uc] at *;omega
                          _≤ ∑ v∈Vact,(Vact.filter fun w=>nL2R L v w).card:=sum_le_sum_of_subset hAc_sub
                      rw [hsum_V];dsimp only [H] at *;omega
                    refine fDBC Vact Ac hAc_sub ty
                      (fun i=>(rowD i).cX c.1)
                      (fun i=>uc - 1 - b - (rowD i).cPrev c.1)
                      (fun i=>(rowM i).d3) (fun i=>(rowM i).d4)
                      D b L3c n4 H hPAA
                      (fun r i=>pairZ (tEA (mAct+1) n4 hSV c.1 r (rowM i)))
                      (fun r=>pairZ (tEB (mAct+1) hitMode L3c n4 szs ws n4s hSV minU H uc r))
                      hext_all sLam mu hSpos (tUP lam) ?_ ?_ ?_
                    · intro v hvA
                      have hi:=hty_lt v (hAc_sub hvA)
                      have hc:=Nat.ble_eq.mp (hcols (rowD (ty v)) (hrowD_mem (ty v) hi))
                      rw [hrowD_meta (ty v) hi] at hc
                      have hin:=hAc_in v hvA
                      have hcondA : ((rowD (ty v)).cAllow c.1&&Nat.ble ((rowD (ty v)).cSc c.1) b)=true:=by
                        simp [hin.1,Nat.ble_eq,hin.2]
                      rw [if_pos hcondA] at hc
                      have hdot:=tDLsD (fun r=>tEA (mAct+1) n4 hSV c.1 r (rowM (ty v)))
                        (fun r=>pairZ (tEA (mAct+1) n4 hSV c.1 r (rowM (ty v)))) (fun _=>rfl) lam
                      dsimp only [hSV] at hdot ⊢
                      by_cases hmu0 : mu=0
                      · subst hmu0;simp only [Nat.blt_eq,lt_self_iff_false,↓reduceIte,zero_mul,Nat.sub_zero,Nat.cast_zero,add_zero] at hc ⊢;omega
                      · have hmup : Nat.blt 0 mu=true:=Nat.blt_eq.mpr (Nat.pos_of_ne_zero hmu0)
                        simp only [hmup,↓reduceIte] at hc;omega
                    · intro v hvV _
                      have hi:=hty_lt v hvV
                      have hc:=Nat.ble_eq.mp (hcols (rowD (ty v)) (hrowD_mem (ty v) hi))
                      rw [hrowD_meta (ty v) hi] at hc
                      have hdot:=tDLsD (fun r=>tEA (mAct+1) n4 hSV c.1 r (rowM (ty v)))
                        (fun r=>pairZ (tEA (mAct+1) n4 hSV c.1 r (rowM (ty v)))) (fun _=>rfl) lam
                      dsimp only [hSV] at hdot ⊢
                      by_cases hcondA : ((rowD (ty v)).cAllow c.1&&Nat.ble ((rowD (ty v)).cSc c.1) b)=true
                      · rw [if_pos hcondA] at hc
                        by_cases hmu0 : mu=0
                        · subst hmu0;simp only [Nat.blt_eq,lt_self_iff_false,↓reduceIte,Nat.cast_zero,zero_mul] at hc ⊢;omega
                        · have hmup : Nat.blt 0 mu=true:=Nat.blt_eq.mpr (Nat.pos_of_ne_zero hmu0)
                          simp only [hmup,↓reduceIte] at hc;omega
                      · rw [if_neg hcondA] at hc
                        by_cases hmu0 : mu=0
                        · subst hmu0;simp only [Nat.blt_eq,lt_self_iff_false,↓reduceIte,Nat.cast_zero,zero_mul] at hc ⊢;omega
                        · have hmup : Nat.blt 0 mu=true:=Nat.blt_eq.mpr (Nat.pos_of_ne_zero hmu0)
                          simp only [hmup,↓reduceIte] at hc;omega
                    · have hdotB:=tDLsD
                        (tEB (mAct+1) hitMode L3c n4 szs ws n4s hSV minU H uc)
                        (fun r=>pairZ (tEB (mAct+1) hitMode L3c n4 szs ws n4s hSV minU H uc r))
                        (fun _=>rfl) lam
                      rw [hb0_ext H uc] at hrhs
                      dsimp only [hSV,minU] at hdotB hrhs ⊢;omega
private lemma tcRank_props (kTot d2 sl in0 : ℕ) (hk : kTot=6∨kTot=7) (hd2 : d2≤ 12) (hd2_ne11 : d2≠11) (hsl : sl≤ 1) (hin0 : in0≤ 1) :
    (tRk kTot d2 sl in0=0→ d2=12)∧
    (tRk kTot d2 sl in0=1→ d2=10∧sl=1)∧
    (tRk kTot d2 sl in0=2→ d2=10∧sl=0∧in0=0)∧
    (tRk kTot d2 sl in0=3→ d2=10∧sl=0∧in0=1)∧
    (tRk kTot d2 sl in0=4→ d2=9∧sl=1)∧
    (tRk kTot d2 sl in0=5→ d2=9∧sl=0∧in0=0)∧
    (tRk kTot d2 sl in0=6→ d2=9∧sl=0∧in0=1)∧
    (tRk kTot d2 sl in0=7→ d2=8∧sl=1)∧
    (tRk kTot d2 sl in0=8→ d2=8∧sl=0∧in0=0)∧
    (kTot=7→ tRk kTot d2 sl in0=9→ d2=8∧sl=0∧in0=1)∧
    (kTot=7→ tRk kTot d2 sl in0=10→ d2=7∧sl=1)∧
    (kTot=6→ (sl=0→ 8≤ d2→ tRk 6 d2 sl in0≤ 9)∧(sl=1→ 7≤ d2→ tRk 6 d2 sl in0≤ 9))∧
    (kTot=7→ (sl=0→ 7≤ d2→ tRk 7 d2 sl in0≤ 11)∧(sl=1→ 6≤ d2→ tRk 7 d2 sl in0≤ 11)):=by
  rcases hk with rfl | rfl <;> interval_cases d2 <;> try exact absurd rfl hd2_ne11
  all_goals interval_cases sl <;> interval_cases in0 <;> (dsimp only [tRk];simp)
private def vMask {L3 : Finset B13} {kTot : ℕ} (f : ↑L3→ Fin kTot) (v : Fin 13) : ℕ :=
  ∑ c∈univ.filter (fun c : Fin kTot=>v∈cS f c),2 ^ c.1
private lemma tB2f (a x k : ℕ) (hfa : Nat.testBit x a=false) :
    Nat.testBit (2 ^ a+x) k=(decide (a=k)||Nat.testBit x k):=by
  simp only [Nat.testBit_eq_decide_div_mod_eq] at hfa ⊢
  have hxa : (x / 2 ^ a) % 2=0:=by
    by_contra h;exact absurd (decide_eq_true (by omega : (x / 2 ^ a) % 2=1)) (by rw [hfa];decide)
  by_cases hka : k=a
  · subst hka
    have hpos : 0 < 2 ^ k:=Nat.two_pow_pos k
    have hdiv : (2 ^ k+x) / 2 ^ k=1+x / 2 ^ k:=by
      rw [Nat.add_div_left _ hpos,add_comm]
    rw [hdiv,decide_eq_true (by omega : (1+x / 2 ^ k) % 2=1),decide_eq_true rfl];rfl
  · by_cases hlt : k < a
    · have hpow : 2 ^ a=2 ^ k*(2*2 ^ (a - k - 1)):=by
        calc 2 ^ a=2 ^ (k+(1+(a - k - 1))):=by congr 1;omega
          _=2 ^ k*(2 ^ 1*2 ^ (a - k - 1)):=by rw [Nat.pow_add,Nat.pow_add]
          _=2 ^ k*(2*2 ^ (a - k - 1)):=by simp
      have hpos : 0 < 2 ^ k:=Nat.two_pow_pos k
      have hdiv : (2 ^ a+x) / 2 ^ k=2*2 ^ (a - k - 1)+x / 2 ^ k:=by
        rw [hpow,Nat.mul_add_div hpos]
      rw [hdiv,show decide (a=k)=false from decide_eq_false (Ne.symm hka),Bool.false_or]
      have hmod : (2*2 ^ (a - k - 1)+x / 2 ^ k) % 2=(x / 2 ^ k) % 2:=by omega
      rw [hmod]
    · have hgt : a < k:=by omega
      have hpa : 0 < 2 ^ a:=Nat.two_pow_pos a
      have hpk : 0 < 2 ^ k:=Nat.two_pow_pos k
      have hpow2 : 2 ^ k=2 ^ (a+1)*2 ^ (k - a - 1):=by
        rw [← Nat.pow_add];congr 1;omega
      have hmod_lt : 2 ^ a+x % 2 ^ k < 2 ^ k:=by
        set r:=x % 2 ^ k
        have hr_lt : r < 2 ^ k:=Nat.mod_lt x hpk
        have hr_even : (r / 2 ^ a) % 2=0:=by
          have hq : x=2 ^ k*(x / 2 ^ k)+r:=(Nat.div_add_mod x (2 ^ k)).symm
          have hd : x / 2 ^ a=2*(2 ^ (k - a - 1)*(x / 2 ^ k))+r / 2 ^ a:=by
            have h1 : 2 ^ k*(x / 2 ^ k)=2 ^ a*(2*(2 ^ (k - a - 1)*(x / 2 ^ k))):=by
              rw [hpow2,Nat.pow_succ];ring
            conv_lhs=>rw [hq,h1]
            exact Nat.mul_add_div hpa _ _
          omega
        have hr_div_lt : r / 2 ^ a < 2 ^ (k - a):=by
          have : 2 ^ k=2 ^ a*2 ^ (k - a):=by rw [← Nat.pow_add];congr 1;omega
          rw [Nat.div_lt_iff_lt_mul hpa,mul_comm];omega
        have h2ka : 2 ^ (k - a)=2*2 ^ (k - a - 1):=by
          conv_lhs=>rw [show k - a=(k - a - 1)+1 by omega,Nat.pow_succ,mul_comm]
        have hr_div_le : r / 2 ^ a+1 < 2 ^ (k - a):=by omega
        have hr_eq : r=2 ^ a*(r / 2 ^ a)+r % 2 ^ a:=(Nat.div_add_mod r (2 ^ a)).symm
        have hrm : r % 2 ^ a < 2 ^ a:=Nat.mod_lt r hpa
        have hmul : 2 ^ a*(r / 2 ^ a+1)+r % 2 ^ a < 2 ^ a*2 ^ (k - a):=by
          have : 2 ^ a*(r / 2 ^ a+1)+2 ^ a≤ 2 ^ a*2 ^ (k - a):=by
            calc 2 ^ a*(r / 2 ^ a+1)+2 ^ a=2 ^ a*(r / 2 ^ a+2):=by ring
              _≤ 2 ^ a*2 ^ (k - a):=Nat.mul_le_mul_left _ (by omega)
          omega
        have hdist : 2 ^ a*(r / 2 ^ a+1)=2 ^ a*(r / 2 ^ a)+2 ^ a:=by ring
        have h2k : 2 ^ a*2 ^ (k - a)=2 ^ k:=by rw [← Nat.pow_add];congr 1;omega
        omega
      have hdiv : (2 ^ a+x) / 2 ^ k=x / 2 ^ k:=by
        have hq : x=2 ^ k*(x / 2 ^ k)+x % 2 ^ k:=(Nat.div_add_mod x (2 ^ k)).symm
        calc (2 ^ a+x) / 2 ^ k=(2 ^ k*(x / 2 ^ k)+(2 ^ a+x % 2 ^ k)) / 2 ^ k:=by congr 1;omega
          _=x / 2 ^ k+(2 ^ a+x % 2 ^ k) / 2 ^ k:=Nat.mul_add_div hpk _ _
          _=x / 2 ^ k:=by rw [Nat.div_eq_of_lt hmod_lt,add_zero]
      rw [hdiv,show decide (a=k)=false from decide_eq_false (Ne.symm hka),Bool.false_or]
private lemma testBit_sum_pow2 (S : Finset ℕ) (k : ℕ) :
    Nat.testBit (∑ i∈S,2 ^ i) k=decide (k∈S):=by
  induction S using Finset.induction_on generalizing k with
  | empty=>simp
  | insert a s ha ih =>
    rw [sum_insert ha]
    have hfa : Nat.testBit (∑ i∈s,2 ^ i) a=false:=by rw [ih a];exact decide_eq_false ha
    rw [tB2f a _ k hfa,ih k]
    by_cases hka : k=a
    · subst hka;simp
    · simp [hka,Ne.symm hka]
private lemma tbVM {L3 : Finset B13} {kTot : ℕ} (f : ↑L3→ Fin kTot) (v : Fin 13) (c : Fin kTot) :
    Nat.testBit (vMask f v) c.1=true↔v∈cS f c:=by
  unfold vMask
  let S : Finset ℕ:=(univ.filter fun c : Fin kTot=>v∈cS f c).image Fin.val
  have hsum : ∑ x∈univ.filter (fun c : Fin kTot=>v∈cS f c),2 ^ x.1=∑ i∈S,2 ^ i:=by
    rw [sum_image (fun a _ b _ h=>Fin.ext h)]
  rw [hsum,testBit_sum_pow2]
  simp only [S,decide_eq_true_eq,mem_image,mem_filter,mem_univ,true_and]
  exact ⟨fun ⟨x,hx,hxc⟩=>by rw [← Fin.ext hxc];exact hx,fun h=>⟨c,h,rfl⟩⟩
private lemma vMask_lt {L3 : Finset B13} {kTot : ℕ} (f : ↑L3→ Fin kTot) (v : Fin 13) :
    vMask f v < 2 ^ kTot:=by
  unfold vMask
  have h1 : ∑ c∈univ.filter (fun c : Fin kTot=>v∈cS f c),2 ^ c.1 ≤
      ∑ c : Fin kTot,2 ^ c.1:=sum_le_sum_of_subset (subset_univ _)
  have h2 : ∑ c : Fin kTot,2 ^ c.1=2 ^ kTot - 1:=by
    clear h1 f v L3
    induction kTot with
    | zero=>simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc];simp only [Fin.val_castSucc,Fin.val_last]
      have hpos : 1≤ 2 ^ n:=Nat.one_le_two_pow
      rw [ih,Nat.pow_succ];omega
  have hpos : 1≤ 2 ^ kTot:=Nat.one_le_two_pow
  omega
private lemma tPCv {L : Finset B13} {kTot : ℕ}
    (f : ↑(L.filter fun b=>3≤ b.card)→ Fin kTot)
    (hf : ∀ A B,A≠B→ (A.1∩B.1).Nonempty→ f A≠f B) (v : Fin 13) :
    tPC kTot (vMask f v)=((L.filter fun b=>3≤ b.card).filter fun b=>v∈b).card:=by
  unfold tPC
  rw [sNEq]
  have h1 : (univ.filter fun c : Fin kTot=>v∈cS f c).card =
      ∑ c : Fin kTot,if Nat.testBit (vMask f v) c.1=true then 1 else 0:=by
    rw [Finset.card_filter];refine sum_congr rfl fun c _=>?_
    by_cases h : v∈cS f c
    · rw [if_pos h,if_pos ((tbVM f v c).mpr h)]
    · rw [if_neg h,if_neg (fun h'=>h ((tbVM f v c).mp h'))]
  rw [← h1]
  symm
  refine card_bij (fun b hb=>f ⟨b,(mem_filter.mp hb).1⟩) ?_ ?_ ?_
  · intro b hb;exact mem_filter.mpr ⟨mem_univ _,mcS.mpr ⟨⟨b,(mem_filter.mp hb).1⟩,rfl,(mem_filter.mp hb).2⟩⟩
  · intro a ha b hb heq;by_contra hne
    exact hf ⟨a,(mem_filter.mp ha).1⟩ ⟨b,(mem_filter.mp hb).1⟩ (fun h=>hne (congrArg Subtype.val h))
      ⟨v,mem_inter.mpr ⟨(mem_filter.mp ha).2,(mem_filter.mp hb).2⟩⟩ heq
  · intro c hc;obtain ⟨B,hBc,hvB⟩:=mcS.mp (mem_filter.mp hc).2
    exact ⟨B.1,mem_filter.mpr ⟨B.2,hvB⟩,hBc⟩
private lemma vMask_eq_pow2_of_d3_1 {L : Finset B13} {kTot : ℕ}
    (f : ↑(L.filter fun b=>3≤ b.card)→ Fin kTot)
    (hf : ∀ A B,A≠B→ (A.1∩B.1).Nonempty→ f A≠f B)
    (v : Fin 13) (cs : Fin kTot)
    (hd1 : ((L.filter fun b=>3≤ b.card).filter fun b=>v∈b).card=1)
    (hvcs : v∈cS f cs) :
    vMask f v=2 ^ cs.1:=by
  have hcard : (univ.filter fun c : Fin kTot=>v∈cS f c).card=1:=by
    have hpop:=tPCv f hf v
    unfold tPC at hpop;rw [sNEq] at hpop
    have heq : (univ.filter fun c : Fin kTot=>v∈cS f c).card =
        ∑ c : Fin kTot,if Nat.testBit (vMask f v) c.1=true then 1 else 0:=by
      rw [Finset.card_filter];refine sum_congr rfl fun c _=>?_
      by_cases h : v∈cS f c
      · rw [if_pos h,if_pos ((tbVM f v c).mpr h)]
      · rw [if_neg h,if_neg (fun h'=>h ((tbVM f v c).mp h'))]
    rw [heq,hpop,hd1]
  have hsing : (univ.filter fun c : Fin kTot=>v∈cS f c)={cs}:=by
    have hsub : ({cs} : Finset (Fin kTot))⊆univ.filter fun c : Fin kTot=>v∈cS f c :=
      singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ cs,hvcs⟩)
    exact (eq_of_subset_of_card_le hsub (by rw [card_singleton,hcard])).symm
  unfold vMask;rw [hsing,sum_singleton]
private lemma tcD4Feas_sound {L : Finset B13} {kTot : ℕ}
    (hb4 : ∀ b∈L,b.card≤ 4)
    (f : ↑(L.filter fun b=>3≤ b.card)→ Fin kTot)
    (hf : ∀ A B,A≠B→ (A.1∩B.1).Nonempty→ f A≠f B)
    (szs n4s : ℕ→ ℕ)
    (hsz : ∀ c : Fin kTot,cSzK f c=szs c.1)
    (hn4c : ∀ c : Fin kTot,cN4K f c=n4s c.1)
    (v : Fin 13)
    (hd4_le2 : ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card≤ 2)
    (hd3_eq : ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card=2 →
      ((L.filter fun b=>3≤ b.card).filter fun b=>v∈b).card=2) :
    tD4F kTot szs n4s (vMask f v) ((L.filter fun b=>b.card=4).filter fun b=>v∈b).card=true:=by
  let L3:=L.filter fun b=>3≤ b.card
  let L4:=L.filter fun b=>b.card=4
  let d3v:=(L3.filter fun b=>v∈b).card
  let d4v:=(L4.filter fun b=>v∈b).card
  have hmem_cols : ∀ c,c∈((List.range kTot).filter fun c=>Nat.testBit (vMask f v) c) ↔
      ∃ h : c < kTot,v∈cS f ⟨c,h⟩:=fun c=>by
    simp only [List.mem_filter,List.mem_range]
    exact ⟨fun ⟨h,ht⟩=>⟨h,(tbVM f v ⟨c,h⟩).mp ht⟩,
           fun ⟨h,hv⟩=>⟨h,(tbVM f v ⟨c,h⟩).mpr hv⟩⟩
  have hblock_has_n4 : ∀ (c : Fin kTot) (B : ↑L3),f B=c→ B.1.card=4→ 0 < n4s c.1:=fun c B hBc h4=>by
    rw [← hn4c c];exact card_pos.mpr ⟨B,mem_filter.mpr ⟨mem_univ _,hBc,h4⟩⟩
  have hblock_has_3 : ∀ (c : Fin kTot) (B : ↑L3),f B=c→ B.1.card=3→ n4s c.1 < szs c.1:=fun c B hBc h3=>by
    rw [← hn4c c,← hsz c]
    have hsub : (univ.filter fun X : ↑L3=>f X=c∧X.1.card=4) ⊆
        (univ.filter fun X : ↑L3=>f X=c).erase B:=fun X hX =>
      mem_erase.mpr ⟨fun h=>by subst h;have:=(mem_filter.mp hX).2.2;omega,
        mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hX).2.1⟩⟩
    have hle:=card_le_card hsub
    have hBm : B∈univ.filter (fun X : ↑L3=>f X=c):=mem_filter.mpr ⟨mem_univ B,hBc⟩
    rw [card_erase_of_mem hBm] at hle
    have hpos : 0 < (univ.filter fun X : ↑L3=>f X=c).card:=card_pos.mpr ⟨B,hBm⟩
    dsimp only [L3] at hle hpos;unfold cSzK cN4K;omega
  have hd4_cases : d4v=0∨d4v=1∨d4v=2:=by dsimp only [d4v,L4];omega
  unfold tD4F;dsimp only
  rcases hd4_cases with h0 | h1 | h2
  · dsimp only [d4v,L4] at h0;rw [h0];simp only [List.all_eq_true,Nat.blt_eq]
    intro c hc;obtain ⟨hlt,hvc⟩:=(hmem_cols c).mp hc
    obtain ⟨B,hBc,hvB⟩:=mcS.mp hvc
    have hB3 : B.1.card=3:=by
      have h3:=(mem_filter.mp B.2).2;have h4:=hb4 B.1 (mem_filter.mp B.2).1
      by_contra hne;have : 0 < (L4.filter fun b=>v∈b).card:=card_pos.mpr ⟨B.1,mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp B.2).1,by omega⟩,hvB⟩⟩;dsimp only [L4] at this;omega
    exact hblock_has_3 ⟨c,hlt⟩ B hBc hB3
  · dsimp only [d4v,L4] at h1;rw [h1];simp only [List.any_eq_true,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,Nat.blt_eq,Nat.beq_eq]
    obtain ⟨B4,hB4m⟩:=card_pos.mp (by dsimp only [L4];omega : 0 < (L4.filter fun b=>v∈b).card)
    have hB4L : B4∈L:=(mem_filter.mp (mem_filter.mp hB4m).1).1
    have hB4_4 : B4.card=4:=(mem_filter.mp (mem_filter.mp hB4m).1).2
    have hvB4 : v∈B4:=(mem_filter.mp hB4m).2
    let B4s : ↑L3:=⟨B4,mem_filter.mpr ⟨hB4L,by omega⟩⟩
    let c4:=f B4s
    refine ⟨c4.1,(hmem_cols c4.1).mpr ⟨c4.2,mcS.mpr ⟨B4s,rfl,hvB4⟩⟩,
      hblock_has_n4 c4 B4s rfl hB4_4,fun cp hcp=>?_⟩
    by_cases heq : cp=c4.1
    · exact Or.inl heq
    · right
      obtain ⟨hlt,hvcp⟩:=(hmem_cols cp).mp hcp
      obtain ⟨B,hBc,hvB⟩:=mcS.mp hvcp
      have hBne : B.1≠B4:=fun h=>heq (congrArg Fin.val (hBc.symm.trans (congrArg f (Subtype.ext h))))
      have hB3 : B.1.card=3:=by
        have h3:=(mem_filter.mp B.2).2;have h4:=hb4 B.1 (mem_filter.mp B.2).1
        by_contra hne
        have hsub : ({B.1,B4} : Finset B13)⊆L4.filter fun b=>v∈b :=
          insert_subset (mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp B.2).1,by omega⟩,hvB⟩) (singleton_subset_iff.mpr hB4m)
        have hc:=card_le_card hsub;rw [card_pair hBne] at hc;dsimp only [L4] at hc;omega
      exact hblock_has_3 ⟨cp,hlt⟩ B hBc hB3
  · dsimp only [d4v,L4] at h2;rw [h2];simp only [List.all_eq_true,Nat.blt_eq]
    have hd32 : d3v=2:=hd3_eq h2
    have hsub43 : L4.filter (fun b=>v∈b)⊆L3.filter fun b=>v∈b:=fun b hb =>
      mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hb).1).1,by have:=(mem_filter.mp (mem_filter.mp hb).1).2;omega⟩,(mem_filter.mp hb).2⟩
    have heq43:=eq_of_subset_of_card_le hsub43 (by dsimp only [d3v,L3,L4] at *;omega)
    intro c hc;obtain ⟨hlt,hvc⟩:=(hmem_cols c).mp hc
    obtain ⟨B,hBc,hvB⟩:=mcS.mp hvc
    have hB4m : B.1∈L4.filter fun b=>v∈b:=heq43.symm ▸ mem_filter.mpr ⟨B.2,hvB⟩
    exact hblock_has_n4 ⟨c,hlt⟩ B hBc (mem_filter.mp (mem_filter.mp hB4m).1).2
set_option maxHeartbeats 800000 in
private lemma tAS (L : Finset B13) {mAct : ℕ}
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (hb4 : ∀ b∈L,b.card≤ 4)
    (f : ↑(L.filter fun b=>3≤ b.card)→ Fin (mAct+1))
    (hf : ∀ A B,A≠B→ (A.1∩B.1).Nonempty→ f A≠f B)
    (hitMode : ℕ) (szs ws n4s : ℕ→ ℕ)
    (hsz : ∀ c : Fin (mAct+1),cSzK f c=szs c.1)
    (hwt : ∀ c : Fin (mAct+1),cWtK f c=ws c.1)
    (hn4c : ∀ c : Fin (mAct+1),cN4K f c=n4s c.1)
    (hHit : ∀ a b : Fin (mAct+1),∀ A,f A=a →
      tCH (mAct+1) hitMode szs ws n4s a.1 b.1 A.1.card=true →
      ∃ B,f B=b∧(A.1∩B.1).Nonempty)
    (m : ℕ) (o10c : Option ℕ)
    (hM0 : m=0→ ∃ s : Fin 13,((L.filter fun b=>3≤ b.card).filter fun b=>s∈b).card=0)
    (hM14 : (m=1∨m=4)→ ∃ s : Fin 13,
      ((L.filter fun b=>3≤ b.card).filter fun b=>s∈b).card=1∧s∈cS f ⟨mAct,by omega⟩)
    (hO10 : ∀ cs,o10c=some cs→ ∃ hcs : cs < mAct+1,∃ s : Fin 13,
      ((L.filter fun b=>3≤ b.card).filter fun b=>s∈b).card=1∧s∈cS f ⟨cs,hcs⟩)
    (v : Fin 13) (t : TCM)
    (hmAll : t.mAll=vMask f v)
    (hd3 : t.d3=((L.filter fun b=>3≤ b.card).filter fun b=>v∈b).card)
    (hd4 : t.d4=((L.filter fun b=>b.card=4).filter fun b=>v∈b).card)
    (hd4_le : t.d4≤ t.d3) (hd3_d4 : 0 < t.d4→ t.d4 < t.d3→ t.d4=1)
    (hns0 : m=0→ t.isS=false→ ∀ s : Fin 13,((L.filter fun b=>3≤ b.card).filter fun b=>s∈b).card=0→ v≠s)
    (c : Fin mAct) (hvnc : v∉cS f ⟨c.1,by omega⟩) :
    tAv (mAct+1) hitMode szs ws n4s m o10c t c.1 ≤
      (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS f ⟨c.1,by omega⟩)).card:=by
  let L3:=L.filter fun b=>3≤ b.card
  let L4:=L.filter fun b=>b.card=4
  let cf : Fin (mAct+1):=⟨c.1,by omega⟩
  have hd2_eq : (L.filter fun e=>e.card=2∧v∈e).card=12 - 2*t.d3 - t.d4:=by
    have:=degI13 L hsize hlin hcov hb4 v;omega
  have hcols_card : ∀ (p : ℕ→ Bool),
      (((List.range (mAct+1)).filter fun x=>Nat.testBit t.mAll x).filter p).length =
      (univ.filter fun a : Fin (mAct+1)=>v∈cS f a∧p a.1=true).card:=fun p=>by
    rw [List.filter_filter]
    have hnd : ((List.range (mAct+1)).filter fun x=>p x&&Nat.testBit t.mAll x).Nodup :=
      (List.nodup_range).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    refine card_bij (fun x hx=>⟨x,(List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hx)).1)⟩) ?_ ?_ ?_
    · intro x hx
      have hm:=List.mem_filter.mp (List.mem_toFinset.mp hx)
      have hlt:=List.mem_range.mp hm.1
      rw [Bool.and_eq_true] at hm
      exact mem_filter.mpr ⟨mem_univ _,(tbVM f v ⟨x,hlt⟩).mp (hmAll ▸ hm.2.2),hm.2.1⟩
    · intro a _ b _ h;exact Fin.mk.inj h
    · intro a ha
      obtain ⟨_,hva,hpa⟩:=mem_filter.mp ha
      refine ⟨a.1,List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr a.2,?_⟩),Fin.ext rfl⟩
      rw [Bool.and_eq_true];exact ⟨hpa,hmAll.symm ▸ (tbVM f v a).mpr hva⟩
  let bon : ℕ :=
    if Nat.beq t.d4 0 then
      (((List.range (mAct+1)).filter fun x=>Nat.testBit t.mAll x).filter fun x=>tCH (mAct+1) hitMode szs ws n4s x c.1 3).length
    else if Nat.beq t.d4 t.d3 then
      (((List.range (mAct+1)).filter fun x=>Nat.testBit t.mAll x).filter fun x=>tCH (mAct+1) hitMode szs ws n4s x c.1 4).length
    else
      let cols:=(List.range (mAct+1)).filter fun x=>Nat.testBit t.mAll x
      let opts:=cols.filter fun cb=>Nat.blt 0 (n4s cb)&&cols.all fun cp=>Nat.beq cp cb||Nat.blt (n4s cp) (szs cp)
      opts.foldl (fun acc cb =>
        min acc (cols.filter fun x=>tCH (mAct+1) hitMode szs ws n4s x c.1 (if Nat.beq x cb then 4 else 3)).length) 100
  have hbon_bound : bon+(12 - 2*t.d3 - t.d4) ≤
      ws c.1+(L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS f cf)).card:=by
    have hmain : ∀ (szOf : Fin (mAct+1)→ ℕ),
        (∀ a : Fin (mAct+1),v∈cS f a→ ∃ A : ↑L3,f A=a∧v∈A.1∧A.1.card=szOf a) →
        (univ.filter fun a : Fin (mAct+1)=>v∈cS f a∧tCH (mAct+1) hitMode szs ws n4s a.1 c.1 (szOf a)=true).card +
          (12 - 2*t.d3 - t.d4) ≤
        ws c.1+(L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS f cf)).card:=fun szOf hszOf=>by
      have hF:=tc_avail_ge_of_hits L hlin f hf v cf hvnc
        (univ.filter fun a : Fin (mAct+1)=>v∈cS f a∧tCH (mAct+1) hitMode szs ws n4s a.1 c.1 (szOf a)=true)
        fun a ha=>by
          obtain ⟨_,hva,hch⟩:=mem_filter.mp ha
          obtain ⟨A,hAa,hvA,hAsz⟩:=hszOf a hva
          obtain ⟨B,hBc,hint⟩:=hHit a cf A hAa (hAsz.symm ▸ hch)
          obtain ⟨u,hu⟩:=hint
          exact ⟨A,hAa,hvA,⟨u,mem_inter.mpr ⟨(mem_inter.mp hu).1,mcS.mpr ⟨B,hBc,(mem_inter.mp hu).2⟩⟩⟩⟩
      rw [hwt cf,hd2_eq] at hF;dsimp only [cf] at hF ⊢;omega
    dsimp only [bon]
    by_cases h0 : t.d4=0
    · rw [if_pos (Nat.beq_eq.mpr h0),hcols_card]
      refine hmain (fun _=>3) fun a hva=>?_
      obtain ⟨A,hAa,hvA⟩:=mcS.mp hva
      have h3:=(mem_filter.mp A.2).2;have h4:=hb4 A.1 (mem_filter.mp A.2).1
      have hA3 : A.1.card=3:=by
        by_contra hne;have : 0 < (L4.filter fun b=>v∈b).card:=card_pos.mpr ⟨A.1,mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp A.2).1,by omega⟩,hvA⟩⟩;dsimp only [L4] at *;omega
      exact ⟨A,hAa,hvA,hA3⟩
    · rw [if_neg (by rw [Nat.beq_eq];exact h0)]
      by_cases heq : t.d4=t.d3
      · rw [if_pos (Nat.beq_eq.mpr heq),hcols_card]
        refine hmain (fun _=>4) fun a hva=>?_
        obtain ⟨A,hAa,hvA⟩:=mcS.mp hva
        have hsub : L4.filter (fun b=>v∈b)⊆L3.filter fun b=>v∈b:=fun b hb =>
          mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hb).1).1,by have:=(mem_filter.mp (mem_filter.mp hb).1).2;omega⟩,(mem_filter.mp hb).2⟩
        have heq43:=eq_of_subset_of_card_le hsub (by dsimp only [L3,L4];omega)
        have hA4m : A.1∈L4.filter fun b=>v∈b:=heq43.symm ▸ mem_filter.mpr ⟨A.2,hvA⟩
        exact ⟨A,hAa,hvA,(mem_filter.mp (mem_filter.mp hA4m).1).2⟩
      · rw [if_neg (by rw [Nat.beq_eq];exact heq)]
        have hd41 : t.d4=1:=hd3_d4 (by omega) (by omega)
        obtain ⟨B4,hB4m⟩:=card_pos.mp (by dsimp only [L4];omega : 0 < (L4.filter fun b=>v∈b).card)
        have hB4L:=(mem_filter.mp (mem_filter.mp hB4m).1).1
        have hB4_4:=(mem_filter.mp (mem_filter.mp hB4m).1).2
        have hvB4:=(mem_filter.mp hB4m).2
        let B4s : ↑L3:=⟨B4,mem_filter.mpr ⟨hB4L,by omega⟩⟩
        let cb:=f B4s
        have hcb_opt : cb.1∈((List.range (mAct+1)).filter fun x=>Nat.testBit t.mAll x).filter fun cb' =>
            Nat.blt 0 (n4s cb')&&((List.range (mAct+1)).filter fun x=>Nat.testBit t.mAll x).all
              fun cp=>Nat.beq cp cb'||Nat.blt (n4s cp) (szs cp):=by
          rw [List.mem_filter];refine ⟨List.mem_filter.mpr ⟨List.mem_range.mpr cb.2,hmAll.symm ▸ (tbVM f v cb).mpr (mcS.mpr ⟨B4s,rfl,hvB4⟩)⟩,?_⟩
          simp only [Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,Nat.beq_eq]
          refine ⟨by rw [← hn4c cb];exact card_pos.mpr ⟨B4s,mem_filter.mpr ⟨mem_univ _,rfl,hB4_4⟩⟩,fun cp hcp=>?_⟩
          by_cases hcc : cp=cb.1;· exact Or.inl hcc
          right
          have hlt:=List.mem_range.mp (List.mem_filter.mp hcp).1
          have hvcp:=(tbVM f v ⟨cp,hlt⟩).mp (hmAll ▸ (List.mem_filter.mp hcp).2)
          obtain ⟨B,hBc,hvB⟩:=mcS.mp hvcp
          have hBne : B.1≠B4:=fun h=>hcc (congrArg Fin.val (hBc.symm.trans (congrArg f (Subtype.ext h))))
          have hB3 : B.1.card=3:=by
            have h3:=(mem_filter.mp B.2).2;have h4:=hb4 B.1 (mem_filter.mp B.2).1
            by_contra hne
            have hsub : ({B.1,B4} : Finset B13)⊆L4.filter fun b=>v∈b :=
              insert_subset (mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp B.2).1,by omega⟩,hvB⟩) (singleton_subset_iff.mpr hB4m)
            have hc:=card_le_card hsub;rw [card_pair hBne] at hc;dsimp only [L4] at hc;omega
          rw [← hn4c ⟨cp,hlt⟩,← hsz ⟨cp,hlt⟩]
          have hsub : (univ.filter fun X : ↑L3=>f X=⟨cp,hlt⟩∧X.1.card=4) ⊆
              (univ.filter fun X : ↑L3=>f X=⟨cp,hlt⟩).erase B:=fun X hX =>
            mem_erase.mpr ⟨fun h=>by subst h;have:=(mem_filter.mp hX).2.2;omega,
              mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hX).2.1⟩⟩
          have hle:=card_le_card hsub
          have hBm : B∈univ.filter (fun X : ↑L3=>f X=⟨cp,hlt⟩):=mem_filter.mpr ⟨mem_univ B,hBc⟩
          rw [card_erase_of_mem hBm] at hle
          have hpos : 0 < (univ.filter fun X : ↑L3=>f X=⟨cp,hlt⟩).card:=card_pos.mpr ⟨B,hBm⟩
          dsimp only [L3] at hle hpos;unfold cSzK cN4K;omega
        have hfold_le : ∀ (l : List ℕ) (fn : ℕ→ ℕ) (init : ℕ) (x : ℕ),x∈l →
            l.foldl (fun acc y=>min acc (fn y)) init≤ fn x:=by
          intro l fn;induction l with
          | nil=>intro _ _ h;simp at h
          | cons hd tl ih =>
            intro init x hx;simp only [List.foldl_cons]
            rcases List.mem_cons.mp hx with rfl | htl
            · have hmono : ∀ (l' : List ℕ) (a : ℕ),l'.foldl (fun acc y=>min acc (fn y)) a≤ a:=by
                intro l';induction l' with
                | nil=>intro a;exact le_rfl
                | cons y ys ihy=>intro a;exact (ihy _).trans (min_le_left _ _)
              exact (hmono tl _).trans (min_le_right _ _)
            · exact ih _ x htl
        have hle_cb:=hfold_le _ (fun cb' =>
          (((List.range (mAct+1)).filter fun x=>Nat.testBit t.mAll x).filter fun x =>
            tCH (mAct+1) hitMode szs ws n4s x c.1 (if Nat.beq x cb' then 4 else 3)).length) 100 cb.1 hcb_opt
        rw [hcols_card] at hle_cb
        have hcb_ok:=hmain (fun a=>if Nat.beq a.1 cb.1 then 4 else 3) fun a hva=>by
          obtain ⟨A,hAa,hvA⟩:=mcS.mp hva
          by_cases hac : a.1=cb.1
          · have haeq : a=cb:=Fin.ext hac
            have hAeq : A=B4s:=by
              by_contra hne;exact hf A B4s hne ⟨v,mem_inter.mpr ⟨hvA,hvB4⟩⟩ (hAa.trans haeq)
            exact ⟨A,hAa,hvA,by simp [Nat.beq_eq,hac,hAeq,B4s,hB4_4]⟩
          · have hAne : A.1≠B4:=fun h=>hac (congrArg Fin.val (hAa.symm.trans (congrArg f (Subtype.ext h))))
            have hA3 : A.1.card=3:=by
              have h3:=(mem_filter.mp A.2).2;have h4:=hb4 A.1 (mem_filter.mp A.2).1
              by_contra hne
              have hsub : ({A.1,B4} : Finset B13)⊆L4.filter fun b=>v∈b :=
                insert_subset (mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp A.2).1,by omega⟩,hvA⟩) (singleton_subset_iff.mpr hB4m)
              have hc:=card_le_card hsub;rw [card_pair hAne] at hc;dsimp only [L4] at hc;omega
            exact ⟨A,hAa,hvA,by simp [Nat.beq_eq,hac,hA3]⟩
        exact (Nat.add_le_add_right hle_cb _).trans hcb_ok
  have hval0 : 12 - 2*t.d3 - t.d4+bon - ws c.1 ≤
      (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS f cf)).card:=by omega
  have hval1 : (if Nat.beq m 0&&!t.isS then max (12 - 2*t.d3 - t.d4+bon - ws c.1) 1
      else if (Nat.beq m 1||Nat.beq m 4)&&!Nat.testBit t.mAll (mAct+1 - 1) then
        max (12 - 2*t.d3 - t.d4+bon - ws c.1) 1
      else 12 - 2*t.d3 - t.d4+bon - ws c.1) ≤
      (L.filter fun e=>e.card=2∧v∈e∧Disjoint e (cS f cf)).card:=by
    split_ifs with h0 h1
    · rw [Bool.and_eq_true,Nat.beq_eq,Bool.not_eq_true'] at h0
      obtain ⟨s,hs0⟩:=hM0 h0.1
      exact max_le hval0 (tc_avail_ge_one_of_d3_0 L hsize hcov f s v hs0 (hns0 h0.1 h0.2 s hs0) cf hvnc)
    · rw [Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq,Nat.beq_eq,Bool.not_eq_true'] at h1
      obtain ⟨s,hs1,hsc⟩:=hM14 h1.1
      have hv_nsl : v∉cS f ⟨mAct,by omega⟩:=fun h=>by
        have ht:=(tbVM f v ⟨mAct,by omega⟩).mpr h
        rw [← hmAll] at ht;simp only [Nat.add_sub_cancel] at h1;rw [ht] at h1;exact absurd h1.2 (by decide)
      exact max_le hval0 (tAg1 L hsize hcov f s v ⟨mAct,by omega⟩ cf
        (fun h=>by have:=congrArg Fin.val h;dsimp only [cf] at this;have:=c.2;omega) hs1 hsc hv_nsl hvnc)
    · exact hval0
  unfold tAv;dsimp only
  change (match o10c with
    | none=>if Nat.beq m 0&&!t.isS then max (12 - 2*t.d3 - t.d4+bon - ws c.1) 1
        else if (Nat.beq m 1||Nat.beq m 4)&&!Nat.testBit t.mAll (mAct+1 - 1) then
          max (12 - 2*t.d3 - t.d4+bon - ws c.1) 1
        else 12 - 2*t.d3 - t.d4+bon - ws c.1
    | some cs=>if !Nat.testBit t.mAll cs&&!Nat.beq c.1 cs then
        max (if Nat.beq m 0&&!t.isS then max (12 - 2*t.d3 - t.d4+bon - ws c.1) 1
          else if (Nat.beq m 1||Nat.beq m 4)&&!Nat.testBit t.mAll (mAct+1 - 1) then
            max (12 - 2*t.d3 - t.d4+bon - ws c.1) 1
          else 12 - 2*t.d3 - t.d4+bon - ws c.1) 1
      else if Nat.beq m 0&&!t.isS then max (12 - 2*t.d3 - t.d4+bon - ws c.1) 1
        else if (Nat.beq m 1||Nat.beq m 4)&&!Nat.testBit t.mAll (mAct+1 - 1) then
          max (12 - 2*t.d3 - t.d4+bon - ws c.1) 1
        else 12 - 2*t.d3 - t.d4+bon - ws c.1)≤ _
  cases ho : o10c with
  | none=>exact hval1
  | some cs =>
    dsimp only
    by_cases hcs : (!Nat.testBit t.mAll cs&&!Nat.beq c.1 cs)=true
    · rw [if_pos hcs]
      rw [Bool.and_eq_true,Bool.not_eq_true',Bool.not_eq_true'] at hcs
      obtain ⟨hlt,s,hs1,hscs⟩:=hO10 cs ho
      have hv_ncs : v∉cS f ⟨cs,hlt⟩:=fun h=>by
        have ht:=(tbVM f v ⟨cs,hlt⟩).mpr h
        rw [← hmAll] at ht;rw [ht] at hcs;exact absurd hcs.1 (by decide)
      have hne_cs : (⟨cs,hlt⟩ : Fin (mAct+1))≠cf:=fun h=>by
        have h1 : cs=c.1:=congrArg Fin.val h
        rw [Nat.beq_eq.mpr h1.symm] at hcs;exact absurd hcs.2 (by decide)
      exact max_le hval1 (tAg1 L hsize hcov f s v ⟨cs,hlt⟩ cf hne_cs.symm hs1 hscs hv_ncs hvnc)
    · rw [if_neg hcs];exact hval1
set_option maxHeartbeats 1800000 in
private theorem cCP (L : Finset B13) {mAct : ℕ} (hmAct : mAct=5∨mAct=6)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (hb4 : ∀ b∈L,b.card≤ 4)
    (hW12 : 12≤ ((L.filter fun b=>3≤ b.card).biUnion id).card)
    (hno34 : ¬ ∃ b₁∈L,∃ b₂∈L,∃ b₃∈L,
      b₁.card=4∧b₂.card=4∧b₃.card=4∧Disjoint b₁ b₂∧Disjoint b₁ b₃∧Disjoint b₂ b₃)
    (hMcore : ∃ M⊆L,(∀ a∈L.filter fun b=>3≤ b.card,a∈M)∧
      (∀ a∈M,13≤ ((M.erase a).filter fun b=>(a∩b).Nonempty).card)∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b=>3≤ b.card)→ Fin k) (N : Fin k→ Finset B13),
        (∀ A B,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)∧
        (∀ c,∀ e₁∈N c,∀ e₂∈N c,e₁≠e₂→ Disjoint e₁ e₂)∧
        (∀ A e,e∈N (c3 A)→ Disjoint A.1 e)∧
        (∀ v,k+((M.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N).card≤ 13)∧
        ∀ B,B⊆univ.filter (fun v =>
            k+((M.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N).card=13) →
          B.Nonempty →
          ∃ x∈B,(((M.filter fun e=>e.card=2) \ univ.biUnion N).filter
            fun e=>x∈e∧e⊆B).card≤ 1)
    (L3c n4 : ℕ)
    (hL3c : (L.filter fun b=>3≤ b.card).card=L3c)
    (hn4 : (L.filter fun b=>b.card=4).card=n4)
    (hn4_ge3 : 3≤ n4) (hn4_le4 : n4≤ 4)
    (f : ↑(L.filter fun b=>3≤ b.card)→ Fin (mAct+1))
    (hf : ∀ A B,A≠B→ (A.1∩B.1).Nonempty→ f A≠f B)
    (hitMode : ℕ) (szs ws n4s : ℕ→ ℕ)
    (hsz : ∀ c : Fin (mAct+1),cSzK f c=szs c.1)
    (hwt : ∀ c : Fin (mAct+1),cWtK f c=ws c.1)
    (hn4c : ∀ c : Fin (mAct+1),cN4K f c=n4s c.1)
    (hHit : ∀ a b : Fin (mAct+1),∀ A,f A=a →
      tCH (mAct+1) hitMode szs ws n4s a.1 b.1 A.1.card=true →
      ∃ B,f B=b∧(A.1∩B.1).Nonempty)
    (b0 : List (ℕ × ℕ)) (modes : List TCMC)
    (hchk : cPr (mAct+1) hitMode L3c n4 szs ws n4s b0 modes=true)
    (hW12 : modes.getD 0 (.single .empty)=.w12m0 →
      cMd (mAct+1) hitMode L3c n4 szs ws n4s 0 (Nat.blt (ws mAct) (13 - mAct)) b0 .w12m0=true →
      ∀ vmin : Fin 13,((L.filter fun b=>3≤ b.card).filter fun b=>vmin∈b).card=0→ False) :
    False:=by
  have hk : mAct+1=6∨mAct+1=7:=by omega
  let kTot:=mAct+1
  let nM:=if Nat.beq kTot 6 then 10 else 12
  let maxM:=if Nat.beq kTot 6 then 9 else 11
  have hmaxM_val : (mAct+1=6→ maxM=9)∧(mAct+1=7→ maxM=11) :=
    ⟨fun h=>by dsimp only [maxM,kTot];simp [h],fun h=>by dsimp only [maxM,kTot];simp [h]⟩
  have hmaxM_ge9 : 9≤ maxM:=by
    rcases hk with hk6 | hk7
    · rw [hmaxM_val.1 hk6]
    · rw [hmaxM_val.2 hk7];decide
  let aSS:=Nat.blt (ws mAct) (13 - mAct)
  have hSl_lt : aSS=true→ (cS f ⟨mAct,by omega⟩).card < 13 - mAct:=fun ha=>by
    rw [cScWK f hf,hwt ⟨mAct,by omega⟩]
    have:=Nat.blt_eq.mp ha;dsimp only at this ⊢;omega
  unfold cPr at hchk
  have hksub : mAct+1 - 1=mAct:=by omega
  rw [hksub] at hchk
  obtain ⟨h0,hModeChk⟩:=Bool.and_eq_true _ _ |>.mp hchk
  obtain ⟨hb0,hmlen⟩:=Bool.and_eq_true _ _ |>.mp h0
  have hmlen:=Nat.beq_eq.mp hmlen
  have hModeChk:=fun m hm=>List.all_eq_true.mp hModeChk m (List.mem_range.mpr (by simpa only [Nat.beq_eq] using hm))
  let L3:=L.filter fun b=>3≤ b.card
  let L4:=L.filter fun b=>b.card=4
  let d2 (v : Fin 13) : ℕ:=(L.filter fun e=>e.card=2∧v∈e).card
  let d3 (v : Fin 13) : ℕ:=(L3.filter fun b=>v∈b).card
  let d4 (v : Fin 13) : ℕ:=(L4.filter fun b=>v∈b).card
  let slOf (v : Fin 13) : ℕ:=if v∈cS f ⟨mAct,by omega⟩ then 1 else 0
  let in0Of (v : Fin 13) : ℕ:=if v∈cS f ⟨0,by omega⟩ then 1 else 0
  let rkOf (v : Fin 13) : ℕ:=tRk kTot (d2 v) (slOf v) (in0Of v)
  obtain ⟨vmin,_,hmin⟩:=Finset.exists_min_image (univ : B13) rkOf ⟨0,mem_univ _⟩
  let m : ℕ:=min (rkOf vmin) maxM
  have hm_lt : m < if mAct+1=6 then 10 else 12:=by
    dsimp only [m,maxM,kTot];simp only [Nat.beq_eq];split_ifs <;> omega
  have hmc:=hModeChk m hm_lt
  have hdeg : ∀ v : Fin 13,d2 v+2*d3 v+d4 v=12:=fun v=>degI13 L hsize hlin hcov hb4 v
  have hd4_le_d3 : ∀ v : Fin 13,d4 v≤ d3 v:=fun v =>
    card_le_card fun b hb=>mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hb).1).1,by have:=(mem_filter.mp (mem_filter.mp hb).1).2;omega⟩,(mem_filter.mp hb).2⟩
  have hrkp : ∀ v : Fin 13,_:=fun v=>tcRank_props kTot (d2 v) (slOf v) (in0Of v) hk (by have:=hdeg v;omega) (by have:=hdeg v;have:=hd4_le_d3 v;omega) (by dsimp only [slOf];split_ifs <;> omega) (by dsimp only [in0Of];split_ifs <;> omega)
  have huniq_d3_0 : ∀ u v : Fin 13,d3 u=0→ d3 v=0→ u=v:=fun u v hu hv=>by
    by_contra hne
    have hsub : L3.biUnion id⊆univ \ ({u,v} : B13):=fun x hx=>by
      obtain ⟨b,hb3,hxb⟩:=mem_biUnion.mp hx
      refine mem_sdiff.mpr ⟨mem_univ _,fun hmem=>?_⟩
      rcases mem_insert.mp hmem with rfl | hx'
      · have : 0 < d3 x:=card_pos.mpr ⟨b,mem_filter.mpr ⟨hb3,hxb⟩⟩;omega
      · rw [mem_singleton.mp hx'] at hxb
        have : 0 < d3 v:=card_pos.mpr ⟨b,mem_filter.mpr ⟨hb3,hxb⟩⟩;omega
    have hle:=card_le_card hsub
    rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,card_pair hne] at hle
    dsimp only [L3] at *;omega
  have run_branch : ∀ (o10c : Option ℕ) (vstar : Option (Fin 13)) (br : TCBC),
      (m < maxM→ ∃ s,vstar=some s∧rkOf s=m∧(∀ cs,o10c=some cs→ vMask f s=2 ^ cs)) →
      (m=maxM→ vstar=none∧o10c=none) →
      (∀ cs,o10c=some cs→ ∃ hcs : cs < kTot,∃ s : Fin 13,d3 s=1∧s∈cS f ⟨cs,hcs⟩) →
      cBr kTot hitMode L3c n4 szs ws n4s m o10c aSS b0 br=true→ False:=by
    intro o10c vstar br hvs_lt hvs_eq hO10 hbr
    let baseRem (v : Fin 13) : ℕ:=if kTot=6 then (if slOf v=0 then 7 else 6) else (if slOf v=0 then 6 else 5)
    let bonusStar (v : Fin 13) : ℕ:=if vstar=some v∧(slOf v=1∨aSS=true) then 1 else 0
    let ndOf (v : Fin 13) : ℕ:=d2 v - (baseRem v+bonusStar v)
    let Vact : B13:=univ.filter fun v : Fin 13=>0 < ndOf v
    let types:=tGT kTot szs ws n4s m o10c aSS
    have hV_spec : ∀ v : Fin 13,∀ c : Fin kTot,ws c.1=13→ v∈cS f c:=fun v c h13=>by
      have hU : cS f c=univ:=eq_of_subset_of_card_le (subset_univ _)
        (by rw [card_univ,Fintype.card_fin,cScWK f hf,hwt c,h13])
      exact hU ▸ mem_univ v
    have hno_w12_dup : ∀ v : Fin 13,m < maxM→ ws 0=12 →
        (m=0∨m=1∨m=2∨m=4∨m=5∨m=8)→ vstar≠some v→ in0Of v=1:=by
      intro v hml hw12 hm_in hnev
      obtain ⟨s,hvs,hrks,_⟩:=hvs_lt hml
      have hs_in0 : in0Of s=0:=by
        have hp:=hrkp s;have h12:=hdeg s;have h43:=hd4_le_d3 s
        have hdisj_c : ∀ (c1 c2 : Fin kTot),c1≠c2→ d3 s=1→ s∈cS f c1→ s∉cS f c2:=fun c1 c2 hne hd1 h1 h2=>by
          obtain ⟨B1,hB1,hs1⟩:=mcS.mp h1;obtain ⟨B2,hB2,hs2⟩:=mcS.mp h2
          have hBne : B1.1≠B2.1:=fun h=>hne (hB1.symm.trans ((congrArg f (Subtype.ext h)).trans hB2))
          have hsub : ({B1.1,B2.1} : Finset B13)⊆L3.filter fun b=>s∈b :=
            insert_subset (mem_filter.mpr ⟨B1.2,hs1⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨B2.2,hs2⟩))
          have:=card_le_card hsub;rw [card_pair hBne] at this;dsimp only [d3] at hd1;omega
        rcases hm_in with hm0 | hm1 | hm2 | hm4 | hm5 | hm8
        · have hd2s:=hp.1 (hm0 ▸ hrks)
          dsimp only [in0Of];rw [if_neg fun h=>by
            obtain ⟨B,_,hsB⟩:=mcS.mp h;have : 0 < d3 s:=card_pos.mpr ⟨B.1,mem_filter.mpr ⟨B.2,hsB⟩⟩;omega]
        · have ⟨hd2s,hsls⟩:=hp.2.1 (hm1 ▸ hrks)
          have hd3s1 : d3 s=1:=by omega
          have hssl : s∈cS f ⟨mAct,by omega⟩:=by
            dsimp only [slOf] at hsls;by_cases h : s∈cS f ⟨mAct,by omega⟩
            · exact h
            · rw [if_neg h] at hsls;omega
          dsimp only [in0Of];rw [if_neg (hdisj_c ⟨mAct,by omega⟩ ⟨0,by omega⟩
            (fun h=>by have hv : mAct=0:=congrArg Fin.val h;rcases hmAct with h5 | h6 <;> [rw [h5] at hv;rw [h6] at hv] <;> exact absurd hv (by decide)) hd3s1 hssl)]
        · exact (hp.2.2.1 (hm2 ▸ hrks)).2.2
        · have ⟨hd2s,hsls⟩:=hp.2.2.2.2.1 (hm4 ▸ hrks)
          have hd3s1 : d3 s=1:=by omega
          have hssl : s∈cS f ⟨mAct,by omega⟩:=by
            dsimp only [slOf] at hsls;by_cases h : s∈cS f ⟨mAct,by omega⟩
            · exact h
            · rw [if_neg h] at hsls;omega
          dsimp only [in0Of];rw [if_neg (hdisj_c ⟨mAct,by omega⟩ ⟨0,by omega⟩
            (fun h=>by have hv : mAct=0:=congrArg Fin.val h;rcases hmAct with h5 | h6 <;> [rw [h5] at hv;rw [h6] at hv] <;> exact absurd hv (by decide)) hd3s1 hssl)]
        · exact (hp.2.2.2.2.2.1 (hm5 ▸ hrks)).2.2
        · exact (hp.2.2.2.2.2.2.2.2.1 (hm8 ▸ hrks)).2.2
      have hs_n0 : s∉cS f ⟨0,by omega⟩:=by
        dsimp only [in0Of] at hs_in0;by_cases h : s∈cS f ⟨0,by omega⟩
        · rw [if_pos h] at hs_in0;omega
        · exact h
      have hS0 : cS f ⟨0,by omega⟩=univ.erase s :=
        eq_of_subset_of_card_le (fun u hu=>mem_erase.mpr ⟨fun h=>hs_n0 (h ▸ hu),mem_univ u⟩)
          (by rw [card_erase_of_mem (mem_univ s),card_univ,Fintype.card_fin,cScWK f hf,hwt ⟨0,by omega⟩,hw12])
      have hvne : v≠s:=fun h=>hnev (hvs.trans (congrArg some h.symm))
      dsimp only [in0Of];rw [if_pos (hS0 ▸ mem_erase.mpr ⟨hvne,mem_univ v⟩)]
    have hstar_in_Vact : (Nat.blt m (if Nat.beq kTot 6 then 9 else 11)&&!(Nat.beq kTot 6&&Nat.beq m 8&&aSS))=true →
        ∃ s,vstar=some s∧s∈Vact:=by
      intro hst
      simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.blt_eq,Nat.beq_eq] at hst
      have hml : m < maxM:=by dsimp only [maxM];simp only [Nat.beq_eq];exact hst.1
      obtain ⟨s,hvs,hrks,_⟩:=hvs_lt hml
      refine ⟨s,hvs,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      have hp:=hrkp s
      dsimp only [ndOf,baseRem,bonusStar]
      rcases hk with hk6 | hk7
      · simp only [kTot,hk6,↓reduceIte] at hst ⊢
        have hml9 : m < 9:=hst.1
        have hm_cases : m=0∨m=1∨m=2∨m=3∨m=4∨m=5∨m=6∨m=7∨m=8:=by omega
        rcases hm_cases with hm | hm | hm | hm | hm | hm | hm | hm | hm
        · have:=hp.1 (hm ▸ hrks);split_ifs <;> omega
        · have:=hp.2.1 (hm ▸ hrks);split_ifs <;> omega
        · have:=hp.2.2.1 (hm ▸ hrks);split_ifs <;> omega
        · have:=hp.2.2.2.1 (hm ▸ hrks);split_ifs <;> omega
        · have:=hp.2.2.2.2.1 (hm ▸ hrks);split_ifs <;> omega
        · have:=hp.2.2.2.2.2.1 (hm ▸ hrks);split_ifs <;> omega
        · have:=hp.2.2.2.2.2.2.1 (hm ▸ hrks);split_ifs <;> omega
        · have:=hp.2.2.2.2.2.2.2.1 (hm ▸ hrks);split_ifs <;> omega
        · have h8:=hp.2.2.2.2.2.2.2.2.1 (hm ▸ hrks)
          have hna : aSS=false:=by
            cases ha : aSS;rfl
            exfalso;simp [hm,ha] at hst
          rw [h8.1,h8.2.1,hna];simp
      · simp only [kTot,hk7,show (7 : ℕ)≠6 by decide,↓reduceIte] at hst ⊢
        have hml11 : m < 11:=hst.1
        have hm_cases : m=0∨m=1∨m=2∨m=3∨m=4∨m=5∨m=6∨m=7∨m=8∨m=9∨m=10:=by omega
        rcases hm_cases with hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm
        · have:=hp.1 (hm ▸ hrks);split_ifs <;> omega
        · have:=hp.2.1 (hm ▸ hrks);split_ifs <;> omega
        · have:=hp.2.2.1 (hm ▸ hrks);split_ifs <;> omega
        · have:=hp.2.2.2.1 (hm ▸ hrks);split_ifs <;> omega
        · have:=hp.2.2.2.2.1 (hm ▸ hrks);split_ifs <;> omega
        · have:=hp.2.2.2.2.2.1 (hm ▸ hrks);split_ifs <;> omega
        · have:=hp.2.2.2.2.2.2.1 (hm ▸ hrks);split_ifs <;> omega
        · have:=hp.2.2.2.2.2.2.2.1 (hm ▸ hrks);split_ifs <;> omega
        · have:=hp.2.2.2.2.2.2.2.2.1 (hm ▸ hrks);split_ifs <;> omega
        · have:=hp.2.2.2.2.2.2.2.2.2.1 hk7 (hm ▸ hrks);split_ifs <;> omega
        · have:=hp.2.2.2.2.2.2.2.2.2.2.1 hk7 (hm ▸ hrks);split_ifs <;> omega
    have hVstar_poss : m < (if mAct+1=6 then 9 else 11)→ tVP kTot szs ws n4s m o10c=true:=fun hml=>by
      have hml' : m < maxM:=by dsimp only [maxM,kTot];simp only [Nat.beq_eq];exact hml
      obtain ⟨s,_,hrks,ho10s⟩:=hvs_lt hml'
      have hp:=hrkp s;have h12:=hdeg s;have h43:=hd4_le_d3 s
      have hd2_ge : d2 s≥if kTot=6 then 8 else 7:=by
        rcases hk with hk6 | hk7
        · simp only [kTot,hk6,↓reduceIte] at hml ⊢
          have : m=0∨m=1∨m=2∨m=3∨m=4∨m=5∨m=6∨m=7∨m=8:=by omega
          rcases this with hm | hm | hm | hm | hm | hm | hm | hm | hm
          · have:=hp.1 (hm ▸ hrks);omega
          · have:=hp.2.1 (hm ▸ hrks);omega
          · have:=hp.2.2.1 (hm ▸ hrks);omega
          · have:=hp.2.2.2.1 (hm ▸ hrks);omega
          · have:=hp.2.2.2.2.1 (hm ▸ hrks);omega
          · have:=hp.2.2.2.2.2.1 (hm ▸ hrks);omega
          · have:=hp.2.2.2.2.2.2.1 (hm ▸ hrks);omega
          · have:=hp.2.2.2.2.2.2.2.1 (hm ▸ hrks);omega
          · have:=hp.2.2.2.2.2.2.2.2.1 (hm ▸ hrks);omega
        · simp only [kTot,hk7,show (7 : ℕ)≠6 by decide,↓reduceIte] at hml ⊢
          have : m=0∨m=1∨m=2∨m=3∨m=4∨m=5∨m=6∨m=7∨m=8∨m=9∨m=10:=by omega
          rcases this with hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm
          · have:=hp.1 (hm ▸ hrks);omega
          · have:=hp.2.1 (hm ▸ hrks);omega
          · have:=hp.2.2.1 (hm ▸ hrks);omega
          · have:=hp.2.2.2.1 (hm ▸ hrks);omega
          · have:=hp.2.2.2.2.1 (hm ▸ hrks);omega
          · have:=hp.2.2.2.2.2.1 (hm ▸ hrks);omega
          · have:=hp.2.2.2.2.2.2.1 (hm ▸ hrks);omega
          · have:=hp.2.2.2.2.2.2.2.1 (hm ▸ hrks);omega
          · have:=hp.2.2.2.2.2.2.2.2.1 (hm ▸ hrks);omega
          · have:=hp.2.2.2.2.2.2.2.2.2.1 hk7 (hm ▸ hrks);omega
          · have:=hp.2.2.2.2.2.2.2.2.2.2.1 hk7 (hm ▸ hrks);omega
      have hd3_le2 : d3 s≤ 2:=by split_ifs at hd2_ge <;> omega
      have hd4_le2 : d4 s≤ 2:=by omega
      unfold tVP
      simp only [Bool.and_eq_true,Nat.blt_eq,List.any_eq_true,List.mem_range,Nat.ble_eq,List.all_eq_true,
        Bool.not_eq_true',Bool.and_eq_false_iff,Nat.beq_eq]
      refine ⟨by dsimp only [kTot];exact hml,vMask f s,?_,⟨⟨?_,?_⟩,⟨⟨?_,?_⟩,?_⟩⟩⟩
      · have hlt:=vMask_lt f s
        rcases hk with hk6 | hk7
        · simp only [kTot,hk6,↓reduceIte] at hlt ⊢;exact hlt
        · simp only [kTot,hk7,show (7 : ℕ)≠6 by decide,↓reduceIte] at hlt ⊢;exact hlt
      · rw [tPCv f hf s]
        dsimp only [d3,L3] at hd3_le2
        split_ifs
        · exact hd3_le2
        · exact hd3_le2.trans (by decide)
      · intro c hc
        by_cases h13 : ws c=13
        · right;exact Bool.eq_false_iff.mpr fun h=>by
            have:=(tbVM f s ⟨c,hc⟩).mpr (hV_spec s ⟨c,hc⟩ h13)
            rw [this] at h;exact absurd h (by decide)
        · left;exact Bool.eq_false_iff.mpr fun h=>h13 (Nat.beq_eq.mp h)
      · rw [tPCv f hf s];left;right;exact Bool.eq_false_iff.mpr fun h=>by
          have h3:=Nat.beq_eq.mp h;dsimp only [d3,L3] at hd3_le2
          exact Nat.ne_of_lt (Nat.lt_of_le_of_lt hd3_le2 (by decide)) h3
      · cases ho : o10c with
        | none=>trivial
        | some cs=>simp [ho10s cs ho]
      · refine ⟨d4 s,?_,tcD4Feas_sound hb4 f hf szs n4s hsz hn4c s hd4_le2 (fun h2=>le_antisymm hd3_le2 (h2 ▸ hd4_le_d3 s)),?_⟩
        · rw [tPCv f hf s]
          have hne3 : ((L.filter fun b=>3≤ b.card).filter fun b=>s∈b).card≠3 :=
            Nat.ne_of_lt (Nat.lt_of_le_of_lt hd3_le2 (by decide))
          simp only [hne3,and_false,↓reduceIte]
          exact List.mem_range.mpr (Nat.lt_succ_of_le (hd4_le_d3 s))
        · have hsl_eq : (if Nat.testBit (vMask f s) (kTot - 1)=true then 1 else 0)=slOf s:=by
            dsimp only [slOf];simp only [kTot,Nat.add_sub_cancel]
            by_cases h : s∈cS f ⟨mAct,by omega⟩
            · rw [if_pos h,if_pos ((tbVM f s ⟨mAct,by omega⟩).mpr h)]
            · rw [if_neg h,if_neg (fun h'=>h ((tbVM f s ⟨mAct,by omega⟩).mp h'))]
          have hin0_eq : (if Nat.testBit (vMask f s) 0=true then 1 else 0)=in0Of s:=by
            dsimp only [in0Of]
            by_cases h : s∈cS f ⟨0,by omega⟩
            · rw [if_pos h,if_pos ((tbVM f s ⟨0,by omega⟩).mpr h)]
            · rw [if_neg h,if_neg (fun h'=>h ((tbVM f s ⟨0,by omega⟩).mp h'))]
          rw [tPCv f hf s,hsl_eq,hin0_eq,show 12 - 2*d3 s - d4 s=d2 s by omega]
          exact hrks
    have hminU : ∀ u : Fin 13,u∉Vact →
        (if Nat.beq kTot 6 then (if Nat.beq m 8&&aSS then 4 else 5) else 6)≤ 2*d3 u+d4 u:=by
      intro u hu
      have hnd0 : ndOf u=0:=by
        by_contra hne;exact hu (mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero hne⟩)
      have h12:=hdeg u
      rcases hk with hk6 | hk7
      · simp only [kTot,hk6,Nat.beq_refl,↓reduceIte]
        by_cases h8a : m=8∧aSS=true
        · rw [if_pos (by simp [h8a.1,h8a.2])]
          dsimp only [ndOf,baseRem,bonusStar] at hnd0
          simp only [kTot,hk6,↓reduceIte] at hnd0;split_ifs at hnd0 <;> omega
        · rw [if_neg (by simp only [Bool.and_eq_true,Nat.beq_eq];exact h8a)]
          have hno_vs : vstar≠some u:=fun heq=>by
            by_cases hml : m < 9
            · have hst : (Nat.blt m (if Nat.beq kTot 6 then 9 else 11)&&!(Nat.beq kTot 6&&Nat.beq m 8&&aSS))=true:=by
                simp only [kTot,hk6,Nat.beq_refl,Bool.true_and,↓reduceIte,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true',Bool.and_eq_false_iff]
                refine ⟨hml,?_⟩
                by_cases hm8 : m=8
                · right;cases ha : aSS;rfl;exact absurd ⟨hm8,ha⟩ h8a
                · left;exact Bool.eq_false_iff.mpr fun h=>hm8 (Nat.beq_eq.mp h)
              obtain ⟨s,hvs,hsV⟩:=hstar_in_Vact hst
              have hsu : s=u:=Option.some.inj (hvs.symm.trans heq)
              exact hu (hsu ▸ hsV)
            · have hmax9 : maxM=9:=hmaxM_val.1 hk6
              have hmeq : m=maxM:=le_antisymm (min_le_right _ _) (by rw [hmax9];exact Nat.le_of_not_lt hml)
              have hvn:=(hvs_eq hmeq).1;rw [hvn] at heq;exact absurd heq (by simp)
          have hbon0 : bonusStar u=0:=if_neg fun h=>hno_vs h.1
          dsimp only [ndOf,baseRem] at hnd0;rw [hbon0] at hnd0
          simp only [kTot,hk6,↓reduceIte] at hnd0;split_ifs at hnd0 <;> omega
      · simp only [kTot,hk7,show Nat.beq 7 6=false from rfl,Bool.false_eq_true,↓reduceIte]
        have hno_vs : vstar≠some u:=fun heq=>by
          by_cases hml : m < 11
          · have hst : (Nat.blt m (if Nat.beq kTot 6 then 9 else 11)&&!(Nat.beq kTot 6&&Nat.beq m 8&&aSS))=true:=by
              simp [kTot,hk7,show Nat.beq 7 6=false from rfl,Nat.blt_eq,hml]
            obtain ⟨s,hvs,hsV⟩:=hstar_in_Vact hst
            exact hu ((Option.some.inj (hvs.symm.trans heq)) ▸ hsV)
          · have hmax11 : maxM=11:=hmaxM_val.2 hk7
            have hmeq : m=maxM:=le_antisymm (min_le_right _ _) (by rw [hmax11];exact Nat.le_of_not_lt hml)
            have hvn:=(hvs_eq hmeq).1;rw [hvn] at heq;exact absurd heq (by simp)
        have hbon0 : bonusStar u=0:=if_neg fun h=>hno_vs h.1
        dsimp only [ndOf,baseRem] at hnd0;rw [hbon0] at hnd0
        simp only [kTot,hk7,show (7 : ℕ)≠6 by decide,↓reduceIte] at hnd0;split_ifs at hnd0 <;> omega
    have hmem_types : ∀ v∈Vact,
        (⟨vMask f v,d3 v,d4 v,ndOf v,decide (vstar=some v)⟩ : TCM)∈types:=by
      intro v hvV
      have hnd_pos : 0 < ndOf v:=(mem_filter.mp hvV).2
      have h12:=hdeg v;have h43:=hd4_le_d3 v
      have hd2_lb : (kTot=6→ (slOf v=0→ 8≤ d2 v)∧(slOf v=1→ 7≤ d2 v))∧
          (kTot=7→ (slOf v=0→ 7≤ d2 v)∧(slOf v=1→ 6≤ d2 v)):=by
        dsimp only [ndOf,baseRem,bonusStar] at hnd_pos
        constructor
        · intro hk';simp only [hk',↓reduceIte] at hnd_pos
          constructor <;> (intro hsl;rw [hsl] at hnd_pos;split_ifs at hnd_pos <;> omega)
        · intro hk';simp only [hk',show (7 : ℕ)≠6 by decide,↓reduceIte] at hnd_pos
          constructor <;> (intro hsl;rw [hsl] at hnd_pos;split_ifs at hnd_pos <;> omega)
      have hd3_lim : d3 v≤ (if kTot=6 then 2 else 3):=by
        rcases hk with hk6 | hk7
        · simp only [kTot,hk6,↓reduceIte];by_cases hs : slOf v=0
          · have:=(hd2_lb.1 hk6).1 hs;omega
          · have : slOf v=1:=by dsimp only [slOf] at hs ⊢;split_ifs at hs ⊢ <;> omega
            have:=(hd2_lb.1 hk6).2 this;omega
        · simp only [kTot,hk7,show (7 : ℕ)≠6 by decide,↓reduceIte];by_cases hs : slOf v=0
          · have:=(hd2_lb.2 hk7).1 hs;omega
          · have : slOf v=1:=by dsimp only [slOf] at hs ⊢;split_ifs at hs ⊢ <;> omega
            have:=(hd2_lb.2 hk7).2 this;omega
      have hnot_730 : ¬ (kTot=7∧d3 v=3∧slOf v=0):=fun ⟨hk7,h3,hs0⟩=>by
        have:=(hd2_lb.2 hk7).1 hs0;omega
      have hd4_73 : kTot=7→ d3 v=3→ d4 v=0:=fun hk7 h3=>by
        have hs1 : slOf v=1:=by
          dsimp only [slOf];by_cases h : v∈cS f ⟨mAct,by omega⟩
          · rw [if_pos h]
          · exfalso;exact hnot_730 ⟨hk7,h3,by dsimp only [slOf];rw [if_neg h]⟩
        have:=(hd2_lb.2 hk7).2 hs1;omega
      have hd4_le2 : d4 v≤ 2:=by
        rcases hk with hk6 | hk7
        · simp only [kTot,hk6,↓reduceIte] at hd3_lim;omega
        · by_cases h3 : d3 v=3;· have:=hd4_73 hk7 h3;omega
          · simp only [kTot,hk7,show (7 : ℕ)≠6 by decide,↓reduceIte] at hd3_lim;omega
      have hd4_2_eq : d4 v=2→ d3 v=2:=fun h2=>by
        rcases hk with hk6 | hk7
        · simp only [kTot,hk6,↓reduceIte] at hd3_lim;omega
        · by_cases h3 : d3 v=3;· have:=hd4_73 hk7 h3;omega
          · simp only [kTot,hk7,show (7 : ℕ)≠6 by decide,↓reduceIte] at hd3_lim;omega
      have hrk_ge : m≤ rkOf v:=(min_le_left _ _).trans (hmin v (mem_univ v))
      have hrk_le : rkOf v≤ maxM:=by
        have hp:=hrkp v;dsimp only [rkOf,maxM]
        rcases hk with hk6 | hk7
        · simp only [kTot,hk6,Nat.beq_refl,↓reduceIte]
          by_cases hs : slOf v=0
          · exact (hp.2.2.2.2.2.2.2.2.2.2.2.1 hk6).1 hs ((hd2_lb.1 hk6).1 hs)
          · have hs1 : slOf v=1:=by dsimp only [slOf] at hs ⊢;split_ifs at hs ⊢ <;> omega
            exact (hp.2.2.2.2.2.2.2.2.2.2.2.1 hk6).2 hs1 ((hd2_lb.1 hk6).2 hs1)
        · simp only [kTot,hk7,show Nat.beq 7 6=false from rfl,Bool.false_eq_true,↓reduceIte]
          by_cases hs : slOf v=0
          · exact (hp.2.2.2.2.2.2.2.2.2.2.2.2 hk7).1 hs ((hd2_lb.2 hk7).1 hs)
          · have hs1 : slOf v=1:=by dsimp only [slOf] at hs ⊢;split_ifs at hs ⊢ <;> omega
            exact (hp.2.2.2.2.2.2.2.2.2.2.2.2 hk7).2 hs1 ((hd2_lb.2 hk7).2 hs1)
      have hsl_eq : (if Nat.testBit (vMask f v) (kTot - 1)=true then 1 else 0)=slOf v:=by
        dsimp only [slOf];simp only [kTot,Nat.add_sub_cancel]
        by_cases h : v∈cS f ⟨mAct,by omega⟩
        · rw [if_pos h,if_pos ((tbVM f v ⟨mAct,by omega⟩).mpr h)]
        · rw [if_neg h,if_neg (fun h'=>h ((tbVM f v ⟨mAct,by omega⟩).mp h'))]
      have hin0_eq : (if Nat.testBit (vMask f v) 0=true then 1 else 0)=in0Of v:=by
        dsimp only [in0Of]
        by_cases h : v∈cS f ⟨0,by omega⟩
        · rw [if_pos h,if_pos ((tbVM f v ⟨0,by omega⟩).mpr h)]
        · rw [if_neg h,if_neg (fun h'=>h ((tbVM f v ⟨0,by omega⟩).mp h'))]
      unfold types tGT
      rw [List.mem_flatMap]
      refine ⟨vMask f v,List.mem_range.mpr ?_,?_⟩
      · have hlt:=vMask_lt f v
        rcases hk with hk6 | hk7
        · simp only [kTot,hk6,Nat.beq_refl,↓reduceIte] at hlt ⊢;exact hlt
        · simp only [kTot,hk7,show Nat.beq 7 6=false from rfl,Bool.false_eq_true,↓reduceIte] at hlt ⊢;exact hlt
      rw [tPCv f hf v]
      have hnot_gt : Nat.blt (if Nat.beq kTot 6 then 2 else 3) (d3 v)=false :=
        Bool.eq_false_iff.mpr fun h=>by
          have h':=Nat.blt_eq.mp h
          rcases hk with hk6 | hk7
          · simp only [kTot,hk6,Nat.beq_refl,↓reduceIte] at h' hd3_lim;omega
          · simp only [kTot,hk7,show Nat.beq 7 6=false from rfl,show (7 : ℕ)≠6 by decide,Bool.false_eq_true,↓reduceIte] at h' hd3_lim;omega
      have hnot_w13 : ((List.range kTot).any fun c=>Nat.beq (ws c) 13&&!Nat.testBit (vMask f v) c)=false :=
        Bool.eq_false_iff.mpr fun h=>by
          obtain ⟨c,hc,hcond⟩:=List.any_eq_true.mp h
          rw [Bool.and_eq_true,Nat.beq_eq,Bool.not_eq_true'] at hcond
          have ht:=(tbVM f v ⟨c,List.mem_range.mp hc⟩).mpr (hV_spec v ⟨c,List.mem_range.mp hc⟩ hcond.1)
          rw [ht] at hcond;exact absurd hcond.2 (by decide)
      have hnot_730b : (Nat.beq kTot 7&&Nat.beq (d3 v) 3&&Nat.beq (if Nat.testBit (vMask f v) (kTot - 1)=true then 1 else 0) 0)=false :=
        Bool.eq_false_iff.mpr fun h=>by
          rw [hsl_eq,Bool.and_eq_true,Bool.and_eq_true,Nat.beq_eq,Nat.beq_eq,Nat.beq_eq] at h
          exact hnot_730 ⟨h.1.1,h.1.2,h.2⟩
      dsimp only [d3,L3] at hnot_gt hnot_730b
      rw [hsl_eq] at hnot_730b
      simp only [hnot_gt,hnot_w13,hsl_eq,hin0_eq,hnot_730b,Bool.false_eq_true,↓reduceIte]
      rw [List.mem_flatMap]
      refine ⟨d4 v,?_,?_⟩
      · by_cases h73 : (Nat.beq kTot 7&&Nat.beq ((L.filter fun b=>3≤ b.card).filter fun b=>v∈b).card 3)=true
        · rw [if_pos h73];simp only [Bool.and_eq_true,Nat.beq_eq] at h73
          exact List.mem_singleton.mpr (hd4_73 h73.1 h73.2)
        · rw [if_neg h73];exact List.mem_range.mpr (by dsimp only [d4,L4] at *;exact Nat.lt_succ_of_le (hd4_le_d3 v))
      · have hfeas : tD4F kTot szs n4s (vMask f v) (d4 v)=true :=
          tcD4Feas_sound hb4 f hf szs n4s hsz hn4c v hd4_le2 hd4_2_eq
        have hd2_rw : 12 - 2*((L.filter fun b=>3≤ b.card).filter fun b=>v∈b).card - d4 v=d2 v:=by
          dsimp only [d3,L3] at h12;omega
        have hrk_ok : (Nat.blt (tRk kTot (d2 v) (slOf v) (in0Of v)) m||Nat.blt (if Nat.beq kTot 6 then 9 else 11) (tRk kTot (d2 v) (slOf v) (in0Of v)))=false :=
          Bool.eq_false_iff.mpr fun h=>by
            rw [Bool.or_eq_true,Nat.blt_eq,Nat.blt_eq] at h
            dsimp only [rkOf,maxM] at hrk_ge hrk_le;omega
        simp only [hfeas,Bool.not_true,hd2_rw,hrk_ok,Bool.false_eq_true,↓reduceIte]
        by_cases hst : (Nat.blt m (if Nat.beq kTot 6 then 9 else 11)&&Nat.beq (tRk kTot (d2 v) (slOf v) (in0Of v)) m)=true
        · rw [if_pos hst,List.mem_flatMap]
          refine ⟨decide (vstar=some v),by cases decide (vstar=some v) <;> simp,?_⟩
          simp only [Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at hst
          have hml_max : m < maxM:=by dsimp only [maxM];simp only [Nat.beq_eq];exact hst.1
          have hno0 : (Nat.beq m 0&&!decide (vstar=some v))=false :=
            Bool.eq_false_iff.mpr fun h=>by
              rw [Bool.and_eq_true,Nat.beq_eq,Bool.not_eq_true',decide_eq_false_iff_not] at h
              obtain ⟨s,hvs,hrks,_⟩:=hvs_lt hml_max
              have hd2s:=(hrkp s).1 (h.1 ▸ hrks);have hd2v:=(hrkp v).1 (h.1 ▸ hst.2)
              have hsu:=huniq_d3_0 s v (by have:=hdeg s;omega) (by have:=hdeg v;omega)
              exact h.2 (hvs.trans (congrArg some hsu))
          have hno_w12 : (!decide (vstar=some v)&&(Nat.beq (ws 0) 12 &&
              (Nat.beq m 0||Nat.beq m 1||Nat.beq m 2||Nat.beq m 4||Nat.beq m 5||Nat.beq m 8))&&Nat.beq (in0Of v) 0)=false :=
            Bool.eq_false_iff.mpr fun h=>by
              simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,Nat.beq_eq] at h
              have hmin6 : m=0∨m=1∨m=2∨m=4∨m=5∨m=8:=by
                rcases h.1.2.2 with (((((h' | h') | h') | h') | h') | h') <;> simp [h']
              have:=hno_w12_dup v hml_max h.1.2.1 hmin6 h.1.1;omega
          simp only [hno0,hno_w12,Bool.false_eq_true,↓reduceIte]
          rw [if_neg (fun h=>by
            rw [Bool.and_eq_true,decide_eq_true_eq] at h
            obtain ⟨s,hvs_s,_,ho10s⟩:=hvs_lt hml_max
            have hsu : s=v:=Option.some.inj (hvs_s.symm.trans h.1)
            have h2:=h.2
            cases o10c with
            | none=>simp at h2
            | some cs =>
              simp only [Bool.not_eq_true'] at h2
              exact absurd (Nat.beq_eq.mpr (hsu ▸ ho10s cs rfl)) (by rw [h2];decide))]
          have hnd_eq : d2 v - ((if Nat.beq kTot 6 then if Nat.beq (slOf v) 0 then 7 else 6 else if Nat.beq (slOf v) 0 then 6 else 5) +
              if (decide (vstar=some v)&&(Nat.beq (slOf v) 1||aSS))=true then 1 else 0)=ndOf v:=by
            dsimp only [ndOf,baseRem,bonusStar]
            simp only [Nat.beq_eq,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
          rw [hnd_eq,if_pos (Nat.blt_eq.mpr hnd_pos)];exact List.mem_singleton_self _
        · rw [if_neg hst]
          have hnot_vs : vstar≠some v:=fun heq=>by
            by_cases hml : m < maxM
            · obtain ⟨s,hvs,hrks,_⟩:=hvs_lt hml
              have hsu : s=v:=Option.some.inj (hvs.symm.trans heq)
              exact absurd (Bool.and_eq_true _ _ |>.mpr ⟨Nat.blt_eq.mpr hml,Nat.beq_eq.mpr (hsu ▸ hrks)⟩) hst
            · have hmeq : m=maxM:=by dsimp only [m] at hml ⊢;omega
              rw [(hvs_eq hmeq).1] at heq;exact absurd heq (by simp)
          have hno_w12 : ((Nat.beq (ws 0) 12 &&
              (Nat.beq m 0||Nat.beq m 1||Nat.beq m 2||Nat.beq m 4||Nat.beq m 5||Nat.beq m 8))&&Nat.beq (in0Of v) 0)=false :=
            Bool.eq_false_iff.mpr fun h=>by
              simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq] at h
              have hmin6 : m=0∨m=1∨m=2∨m=4∨m=5∨m=8:=by
                rcases h.1.2 with (((((h' | h') | h') | h') | h') | h') <;> simp [h']
              have hml : m < maxM:=by
                rcases hmin6 with hm' | hm' | hm' | hm' | hm' | hm' <;> rw [hm'] <;> exact Nat.lt_of_lt_of_le (by decide) hmaxM_ge9
              have:=hno_w12_dup v hml h.1.1 hmin6 hnot_vs;omega
          simp only [hno_w12,Bool.false_eq_true,↓reduceIte]
          have hdec_f : decide (vstar=some v)=false:=decide_eq_false hnot_vs
          have hnd_eq : d2 v - (if Nat.beq kTot 6 then if Nat.beq (slOf v) 0 then 7 else 6 else if Nat.beq (slOf v) 0 then 6 else 5)=ndOf v:=by
            have hbon0 : bonusStar v=0:=if_neg fun h=>hnot_vs h.1
            dsimp only [ndOf,baseRem];rw [hbon0,add_zero];simp only [Nat.beq_eq]
          rw [hnd_eq,if_pos (Nat.blt_eq.mpr hnd_pos),hdec_f];exact List.mem_singleton_self _
    have hex_idx : ∀ v∈Vact,∃ i,∃ hi : i < types.length,
        types.get ⟨i,hi⟩=⟨vMask f v,d3 v,d4 v,ndOf v,decide (vstar=some v)⟩:=fun v hv=>by
      obtain ⟨i,hi,heq⟩:=List.mem_iff_getElem.mp (hmem_types v hv)
      exact ⟨i,hi,heq⟩
    let ty : Fin 13→ ℕ:=fun v=>if hv : v∈Vact then (hex_idx v hv).choose else 0
    have hty_lt : ∀ v∈Vact,ty v < types.length:=fun v hv=>by
      dsimp only [ty];rw [dif_pos hv];exact (hex_idx v hv).choose_spec.choose
    have hty_eq : ∀ v∈Vact,types.getD (ty v) ⟨0,0,0,0,false⟩ =
        ⟨vMask f v,d3 v,d4 v,ndOf v,decide (vstar=some v)⟩:=fun v hv=>by
      dsimp only [ty];rw [dif_pos hv]
      have hlt:=(hex_idx v hv).choose_spec.choose
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hlt]
      exact (hex_idx v hv).choose_spec.choose_spec
    have hM0_ex : m=0→ ∃ s : Fin 13,d3 s=0:=fun hm0=>by
      have hml : m < maxM:=hm0.symm ▸ Nat.lt_of_lt_of_le (by decide) hmaxM_ge9
      obtain ⟨s,_,hrks,_⟩:=hvs_lt hml
      have:=(hrkp s).1 (hm0 ▸ hrks);have:=hdeg s;exact ⟨s,by omega⟩
    have hM14_ex : (m=1∨m=4)→ ∃ s : Fin 13,d3 s=1∧s∈cS f ⟨mAct,by omega⟩:=fun hm14=>by
      have hml : m < maxM:=by rcases hm14 with h1 | h4 <;> [rw [h1];rw [h4]] <;> exact Nat.lt_of_lt_of_le (by decide) hmaxM_ge9
      obtain ⟨s,_,hrks,_⟩:=hvs_lt hml
      have h12:=hdeg s;have h43:=hd4_le_d3 s
      rcases hm14 with hm1 | hm4
      · have h1:=(hrkp s).2.1 (hm1 ▸ hrks)
        have hssl : s∈cS f ⟨mAct,by omega⟩:=by
          dsimp only [slOf] at h1;by_cases h : s∈cS f ⟨mAct,by omega⟩
          · exact h
          · rw [if_neg h] at h1;omega
        exact ⟨s,by omega,hssl⟩
      · have h4:=(hrkp s).2.2.2.2.1 (hm4 ▸ hrks)
        have hssl : s∈cS f ⟨mAct,by omega⟩:=by
          dsimp only [slOf] at h4;by_cases h : s∈cS f ⟨mAct,by omega⟩
          · exact h
          · rw [if_neg h] at h4;omega
        exact ⟨s,by omega,hssl⟩
    have hnd_Vact_pf : ∀ v∈Vact,
        d2 v - (types.getD (ty v) ⟨0,0,0,0,false⟩).nd ≤
          if vstar=some v then
            (if v∈cS f ⟨mAct,by omega⟩ then 12 - mAct else (if aSS then 13 - mAct else 12 - mAct))
          else (if v∈cS f ⟨mAct,by omega⟩ then 11 - mAct else 12 - mAct):=by
      intro v hv
      rw [hty_eq v hv]
      clear hMcore hmin hvs_lt hvs_eq hO10 hrkp huniq_d3_0 hV_spec hno_w12_dup hstar_in_Vact hVstar_poss hminU hty_eq hty_lt ty hex_idx hmem_types hM0_ex hM14_ex
      dsimp only [ndOf,baseRem,bonusStar,slOf]
      by_cases hvs : vstar=some v <;> by_cases hsl : v∈cS f ⟨mAct,by omega⟩ <;> by_cases hal : aSS=true <;>
        simp only [hvs,hsl,hal,↓reduceIte,true_and,false_and,true_or,or_true,Nat.one_ne_zero,Nat.zero_ne_one,Bool.false_eq_true,or_self]
      all_goals
        rcases hmAct with h5 | h6
        · simp only [kTot,h5,↓reduceIte];omega
        · simp only [kTot,h6,show (7 : ℕ)≠6 by decide,↓reduceIte];omega
    have hnd_out_pf : ∀ v : Fin 13,v∉Vact →
        d2 v ≤
          if vstar=some v then
            (if v∈cS f ⟨mAct,by omega⟩ then 12 - mAct else (if aSS then 13 - mAct else 12 - mAct))
          else (if v∈cS f ⟨mAct,by omega⟩ then 11 - mAct else 12 - mAct):=by
      intro v hv
      have hnd0 : ndOf v=0:=by by_contra hne;exact hv (mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero hne⟩)
      clear hMcore hmin hvs_lt hvs_eq hO10 hrkp huniq_d3_0 hV_spec hno_w12_dup hstar_in_Vact hVstar_poss hminU hty_eq hty_lt ty hex_idx hmem_types hM0_ex hM14_ex hnd_Vact_pf
      dsimp only [ndOf,baseRem,bonusStar,slOf] at hnd0
      by_cases hvs : vstar=some v <;> by_cases hsl : v∈cS f ⟨mAct,by omega⟩ <;> by_cases hal : aSS=true <;>
        simp only [hvs,hsl,hal,↓reduceIte,true_and,false_and,true_or,or_true,Nat.one_ne_zero,Nat.zero_ne_one,Bool.false_eq_true,or_self] at hnd0 ⊢
      all_goals
        rcases hmAct with h5 | h6
        · simp only [kTot,h5,↓reduceIte] at hnd0 ⊢;omega
        · simp only [kTot,h6,show (7 : ℕ)≠6 by decide,↓reduceIte] at hnd0 ⊢;omega
    refine cCB L hmAct hsize hlin hcov hb4 hno34 hMcore L3c n4 hL3c hn4 hn4_ge3 hn4_le4
      f hf hitMode szs ws n4s hsz hwt hn4c hHit m o10c aSS hSl_lt vstar Vact
      hVstar_poss hminU ty hty_lt
      (fun v hv=>by rw [hty_eq v hv])
      (fun v hv=>by rw [hty_eq v hv])
      (fun v hv c=>by rw [hty_eq v hv];exact tbVM f v c)
      (fun hst=>by
        obtain ⟨s,hvs,hsV⟩:=hstar_in_Vact hst
        have heq : (Vact.filter fun v=>(types.getD (ty v) ⟨0,0,0,0,false⟩).isS=true)={s}:=by
          ext v;simp only [mem_filter,mem_singleton];constructor
          · rintro ⟨hv,his⟩;rw [hty_eq v hv] at his;simp only [decide_eq_true_eq] at his
            exact (Option.some.inj (hvs.symm.trans his)).symm
          · intro hvs';subst hvs';refine ⟨hsV,?_⟩;rw [hty_eq v hsV];simp [hvs]
        rw [heq,card_singleton])
      hnd_Vact_pf
      hnd_out_pf
      (fun v hv c hvnc=>by
        have ht:=hty_eq v hv
        have hd3v : d3 v≤ 3:=by
          have hnd_pos:=(mem_filter.mp hv).2;have h12:=hdeg v
          clear ht hMcore hmin hvs_lt hvs_eq hO10 hrkp huniq_d3_0 hV_spec hno_w12_dup hstar_in_Vact hVstar_poss hminU hty_eq hty_lt ty hex_idx hmem_types hM0_ex hM14_ex hnd_Vact_pf hnd_out_pf
          dsimp only [ndOf,baseRem,bonusStar] at hnd_pos;split_ifs at hnd_pos <;> omega
        have hd4v : 0 < d4 v→ d4 v < d3 v→ d4 v=1:=fun hpos hlt=>by
          have hnd_pos:=(mem_filter.mp hv).2;have h12:=hdeg v
          clear ht hMcore hmin hvs_lt hvs_eq hO10 hrkp huniq_d3_0 hV_spec hno_w12_dup hstar_in_Vact hVstar_poss hminU hty_eq hty_lt ty hex_idx hmem_types hM0_ex hM14_ex hnd_Vact_pf hnd_out_pf
          dsimp only [ndOf,baseRem,bonusStar] at hnd_pos;split_ifs at hnd_pos <;> omega
        exact tAS L hsize hlin hcov hb4 f hf hitMode szs ws n4s hsz hwt hn4c hHit m o10c
          hM0_ex hM14_ex hO10 v _ (by rw [ht]) (by rw [ht]) (by rw [ht]) (by rw [ht];exact hd4_le_d3 v)
          (by rw [ht];exact hd4v)
          (fun hm0 hns s hs0=>by
            rw [ht] at hns;simp only [decide_eq_false_iff_not] at hns
            have hml : m < maxM:=hm0.symm ▸ Nat.lt_of_lt_of_le (by decide) hmaxM_ge9
            obtain ⟨s0,hvs0,hrks0,_⟩:=hvs_lt hml
            have hs0_0 : d3 s0=0:=by have:=(hrkp s0).1 (hm0 ▸ hrks0);have:=hdeg s0;omega
            have heq:=huniq_d3_0 s s0 hs0 hs0_0
            intro hvs';exact hns (hvs0.trans (congrArg some (heq.symm.trans hvs'.symm))))
          c hvnc)
      b0 hb0 br hbr
  unfold cMd at hmc
  cases hmc_val : modes.getD m (.single .empty) with
  | w12m0 =>
    have hm0 : m=0:=by
      have hmc':=hmc;rw [hmc_val] at hmc'
      simp only [Bool.and_eq_true,Nat.beq_eq] at hmc'
      exact hmc'.1.1.1.1.1.1.1
    have hm_lt_max : m < maxM:=by dsimp only [maxM];split_ifs <;> omega
    have hrk_min : rkOf vmin=0:=by dsimp only [m] at hm0 hm_lt_max;omega
    have hd3_min0 : d3 vmin=0:=by have:=(hrkp vmin).1 hrk_min;have:=hdeg vmin;omega
    rw [hm0] at hmc_val hmc
    have hmc0 : cMd (mAct+1) hitMode L3c n4 szs ws n4s 0 (Nat.blt (ws mAct) (13 - mAct)) b0 .w12m0=true:=by
      unfold cMd;rw [hmc_val] at hmc;exact hmc
    exact hW12 hmc_val hmc0 vmin hd3_min0
  | single br =>
    rw [hmc_val] at hmc
    by_cases hml : m < maxM
    · exact run_branch none (some vmin) br
        (fun _=>⟨vmin,rfl,by dsimp only [m] at hml ⊢;omega,fun _ h=>absurd h (by simp)⟩)
        (fun he=>absurd he (by omega)) (fun _ h=>absurd h (by simp)) hmc
    · have hmeq : m=maxM:=by dsimp only [m] at hml ⊢;omega
      exact run_branch none none br (fun h=>absurd h hml) (fun _=>⟨rfl,rfl⟩) (fun _ h=>absurd h (by simp)) hmc
  | splitO10 subs =>
    rw [hmc_val] at hmc
    simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq,List.all_eq_true] at hmc
    obtain ⟨hm_in,hsubs⟩:=hmc
    have hm_lt_max : m < maxM:=by dsimp only [maxM];split_ifs <;> omega
    have hrk_min : rkOf vmin=m:=by dsimp only [m] at hm_lt_max ⊢;omega
    have hd3_min1 : d3 vmin=1∧slOf vmin=0∧(m=3∨m=6→ in0Of vmin=1)∧(m=2∨m=5→ in0Of vmin=0):=by
      have hp:=hrkp vmin;have h12:=hdeg vmin;have h43:=hd4_le_d3 vmin
      rcases hm_in with ((hm2 | hm3) | hm5) | hm6
      · have h:=hp.2.2.1 (hm2 ▸ hrk_min);exact ⟨by omega,h.2.1,fun h'=>by omega,fun _=>h.2.2⟩
      · have h:=hp.2.2.2.1 (hm3 ▸ hrk_min);exact ⟨by omega,h.2.1,fun _=>h.2.2,fun h'=>by omega⟩
      · have h:=hp.2.2.2.2.2.1 (hm5 ▸ hrk_min);exact ⟨by omega,h.2.1,fun h'=>by omega,fun _=>h.2.2⟩
      · have h:=hp.2.2.2.2.2.2.1 (hm6 ▸ hrk_min);exact ⟨by omega,h.2.1,fun _=>h.2.2,fun h'=>by omega⟩
    obtain ⟨Bmin,hBmin⟩:=card_pos.mp (by omega : 0 < d3 vmin)
    let cs : Fin kTot:=f ⟨Bmin,(mem_filter.mp hBmin).1⟩
    have hv_cs : vmin∈cS f cs:=mcS.mpr ⟨⟨Bmin,(mem_filter.mp hBmin).1⟩,rfl,(mem_filter.mp hBmin).2⟩
    have hcs_ne_last : cs.1≠mAct:=fun heq=>by
      have hsl1 : vmin∈cS f ⟨mAct,by omega⟩:=(Fin.ext heq : cs=⟨mAct,by omega⟩) ▸ hv_cs
      dsimp only [slOf] at hd3_min1;rw [if_pos hsl1] at hd3_min1;omega
    have hcs_in_cands : cs.1∈(if m=3∨m=6 then [0] else (List.range (kTot - 2)).map (·+1)):=by
      by_cases h36 : m=3∨m=6
      · rw [if_pos h36,List.mem_singleton]
        have hin0:=hd3_min1.2.2.1 h36
        have hv0 : vmin∈cS f ⟨0,by omega⟩:=by
          dsimp only [in0Of] at hin0;by_cases h : vmin∈cS f ⟨0,by omega⟩
          · exact h
          · rw [if_neg h] at hin0;omega
        obtain ⟨B0,hB0c,hvB0⟩:=mcS.mp hv0
        have hBeq : B0.1=Bmin:=by
          by_contra hne
          have hsub : ({B0.1,Bmin} : Finset B13)⊆L3.filter fun b=>vmin∈b :=
            insert_subset (mem_filter.mpr ⟨B0.2,hvB0⟩) (singleton_subset_iff.mpr hBmin)
          have:=card_le_card hsub;rw [card_pair hne] at this;dsimp only [d3] at hd3_min1;omega
        exact congrArg Fin.val ((congrArg f (Subtype.ext hBeq.symm)).trans hB0c)
      · rw [if_neg h36,List.mem_map]
        have h25 : m=2∨m=5:=by
          rcases hm_in with ((h | h) | h) | h
          · exact Or.inl h
          · exact absurd (Or.inl h) h36
          · exact Or.inr h
          · exact absurd (Or.inr h) h36
        have hin0:=hd3_min1.2.2.2 h25
        have hcs_ne0 : cs.1≠0:=fun h0=>by
          have hv0 : vmin∈cS f ⟨0,by omega⟩:=(Fin.ext h0 : cs=⟨0,by omega⟩) ▸ hv_cs
          dsimp only [in0Of] at hin0;rw [if_pos hv0] at hin0;omega
        exact ⟨cs.1 - 1,List.mem_range.mpr (by have:=cs.2;omega),by omega⟩
    have hcs_ok:=hsubs cs.1 hcs_in_cands
    cases hlk : tLk cs.1 subs with
    | none=>rw [hlk] at hcs_ok;simp at hcs_ok
    | some br =>
      rw [hlk] at hcs_ok
      exact run_branch (some cs.1) (some vmin) br
        (fun _=>⟨vmin,rfl,hrk_min,fun cs' h=>by rw [Option.some.inj h.symm];exact vMask_eq_pow2_of_d3_1 f hf vmin cs hd3_min1.1 hv_cs⟩)
        (fun he=>absurd he (by omega))
        (fun cs' h=>by rw [Option.some.inj h.symm];exact ⟨cs.2,vmin,hd3_min1.1,hv_cs⟩)
        hcs_ok
private theorem k7CHs (L : Finset B13)
    (f : ↑(L.filter fun b=>3≤ b.card)→ Fin 7)
    (hfw : ∀ a b : Fin 7,a≠b→ ∀ A,f A=a →
      (cSzK f a=1∨cWtK f a < cWtK f b+A.1.card) →
      ∃ B,f B=b∧(A.1∩B.1).Nonempty)
    (szs ws n4s : ℕ→ ℕ)
    (hsz : ∀ c : Fin 7,cSzK f c=szs c.1)
    (hwt : ∀ c : Fin 7,cWtK f c=ws c.1)
    (a b : Fin 7) (A : _) (hAa : f A=a)
    (hch : tCH 7 0 szs ws n4s a.1 b.1 A.1.card=true) :
    ∃ B,f B=b∧(A.1∩B.1).Nonempty:=by
  unfold tCH at hch
  by_cases hab : a=b
  · subst hab;simp at hch
  have hne : a.1≠b.1:=fun h=>hab (Fin.ext h)
  simp only [Nat.beq_eq,hne,show (7 : ℕ)≠6 by decide,↓reduceIte,Bool.or_eq_true,Nat.blt_eq] at hch
  refine hfw a b hab A hAa ?_
  rw [hsz a,hwt a,hwt b];exact hch
private def mCLP {k : ℕ} (hk : 1≤ k) (clIdx : Fin k) : Fin k ≃ Fin k where
  toFun i :=
    if h1 : i.1 < clIdx.1 then ⟨i.1,by omega⟩
    else if h2 : i.1=clIdx.1 then ⟨k - 1,by omega⟩
    else ⟨i.1 - 1,by have:=i.2;omega⟩
  invFun j :=
    if h1 : j.1 < clIdx.1 then ⟨j.1,by omega⟩
    else if h2 : j.1=k - 1 then clIdx
    else ⟨j.1+1,by have:=j.2;omega⟩
  left_inv i:=by
    apply Fin.ext;dsimp only
    by_cases h1 : i.1 < clIdx.1
    · simp only [h1,↓reduceDIte]
    · by_cases h2 : i.1=clIdx.1
      · simp only [dif_neg h1,dif_pos h2]
        have hnk : ¬ (k - 1 < clIdx.1):=by have:=clIdx.2;omega
        simp only [hnk,↓reduceDIte];exact h2.symm
      · have hgt : clIdx.1 < i.1:=by omega
        have hlt1 : ¬ (i.1 - 1 < clIdx.1):=by omega
        have hne1 : ¬ (i.1 - 1=k - 1):=by have:=i.2;omega
        simp only [dif_neg h1,dif_neg h2,hlt1,hne1,↓reduceDIte];omega
  right_inv j:=by
    apply Fin.ext;dsimp only
    by_cases h1 : j.1 < clIdx.1
    · simp only [h1,↓reduceDIte]
    · by_cases h2 : j.1=k - 1
      · simp only [dif_neg h1,dif_pos h2]
        have hnc : ¬ (clIdx.1 < clIdx.1):=Nat.lt_irrefl _
        simp only [hnc,↓reduceDIte];exact h2.symm
      · have hge : clIdx.1≤ j.1:=by omega
        have hlt1 : ¬ (j.1+1 < clIdx.1):=by omega
        have hne1 : ¬ (j.1+1=clIdx.1):=by omega
        simp only [dif_neg h1,dif_neg h2,hlt1,hne1,↓reduceDIte];omega
private lemma cSCE {L3 : Finset B13} {k : ℕ} (f : ↑L3→ Fin k) (e : Fin k ≃ Fin k) (c : Fin k) :
    cSzK (e ∘ f) c=cSzK f (e.symm c)∧
    cWtK (e ∘ f) c=cWtK f (e.symm c)∧
    cN4K (e ∘ f) c=cN4K f (e.symm c):=by
  have hflt : (univ.filter fun B : ↑L3=>(e ∘ f) B=c) =
      univ.filter fun B : ↑L3=>f B=e.symm c:=by
    ext B;simp only [mem_filter,mem_univ,true_and,Function.comp_apply]
    exact ⟨fun h=>by rw [← h,e.symm_apply_apply],fun h=>by rw [h,e.apply_symm_apply]⟩
  have hflt4 : (univ.filter fun B : ↑L3=>(e ∘ f) B=c∧B.1.card=4) =
      univ.filter fun B : ↑L3=>f B=e.symm c∧B.1.card=4:=by
    ext B;simp only [mem_filter,mem_univ,true_and,Function.comp_apply]
    exact ⟨fun ⟨h,h4⟩=>⟨by rw [← h,e.symm_apply_apply],h4⟩,fun ⟨h,h4⟩=>⟨by rw [h,e.apply_symm_apply],h4⟩⟩
  exact ⟨congrArg Finset.card hflt,by unfold cWtK;rw [hflt],congrArg Finset.card hflt4⟩
private lemma f6c (c : Fin 6) : c=0∨c=1∨c=2∨c=3∨c=4∨c=5:=by
  match c with
  | ⟨0,_⟩=>exact Or.inl rfl
  | ⟨1,_⟩=>exact Or.inr (Or.inl rfl)
  | ⟨2,_⟩=>exact Or.inr (Or.inr (Or.inl rfl))
  | ⟨3,_⟩=>exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | ⟨4,_⟩=>exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | ⟨5,_⟩=>exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
private lemma tCRLS (L3lo n4 lo hi : ℕ) (excl targets : List ℕ) :
    ∀ (rem : ℕ) (w : ℕ→ ℕ) (idx lastW sumSz sumN4 code mult : ℕ),
      tCRL L3lo n4 lo hi excl targets rem lastW sumSz sumN4 code mult=true →
      (∀ j < rem,w (idx+j)∈tcValidWs) →
      (∀ j < rem,w (idx+j)≤ lastW) →
      (∀ j,j+1 < rem→ w (idx+j+1)≤ w (idx+j)) →
      L3lo≤ sumSz+∑ j∈range rem,w (idx+j) / 3 →
      sumSz+∑ j∈range rem,w (idx+j) / 3≤ 13 →
      sumN4+∑ j∈range rem,w (idx+j) % 3=n4 →
      lo≤ code+∑ j∈range rem,w (idx+j)*(mult*16 ^ j) →
      code+∑ j∈range rem,w (idx+j)*(mult*16 ^ j) < hi →
      (∀ e∈excl,e≠code+∑ j∈range rem,w (idx+j)*(mult*16 ^ j)) →
      (code+∑ j∈range rem,w (idx+j)*(mult*16 ^ j))∈targets
  | 0,w,idx,lastW,sumSz,sumN4,code,mult,hchk,_,_,_,hlo3,hhi3,hn4,hlo,hhi,hexcl=>by
    simp only [Finset.range_zero,Finset.sum_empty,add_zero] at hlo3 hhi3 hn4 hlo hhi hexcl ⊢
    unfold tCRL at hchk
    have h1 : (Nat.ble L3lo sumSz&&Nat.ble sumSz 13&&Nat.beq sumN4 n4)=true:=by
      simp only [Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq];exact ⟨⟨hlo3,hhi3⟩,hn4⟩
    have hne : (excl.any fun e=>Nat.beq e code)=false:=by
      cases h : excl.any (fun e=>Nat.beq e code)
      · rfl
      · exfalso;obtain ⟨e,he,heq⟩:=List.any_eq_true.mp h
        exact hexcl e he (Nat.beq_eq.mp heq)
    have h2 : (Nat.ble lo code&&Nat.blt code hi&&!(excl.any fun e=>Nat.beq e code))=true:=by
      simp only [hne,Bool.not_false,Bool.and_true,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq];exact ⟨hlo,hhi⟩
    rw [if_pos h1,if_pos h2] at hchk
    obtain ⟨t,ht,hteq⟩:=List.any_eq_true.mp hchk
    exact (Nat.beq_eq.mp hteq) ▸ ht
  | rem+1,w,idx,lastW,sumSz,sumN4,code,mult,hchk,hval,hleL,hdec,hlo3,hhi3,hn4,hlo,hhi,hexcl=>by
    have hge1 : ∀ j < rem+1,1≤ w (idx+j) / 3:=fun j hj=>by
      have hm:=hval j hj;simp only [tcValidWs,List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> omega
    have hsum_ge : rem+1≤ ∑ j∈range (rem+1),w (idx+j) / 3:=by
      calc rem+1=∑ _j∈range (rem+1),1:=by simp
        _≤ ∑ j∈range (rem+1),w (idx+j) / 3 :=
          sum_le_sum fun j hj=>hge1 j (mem_range.mp hj)
    have hprune : (Nat.blt 13 (sumSz+rem+1)||Nat.blt n4 sumN4)=false:=by
      cases h1 : Nat.blt 13 (sumSz+rem+1) <;> cases h2 : Nat.blt n4 sumN4 <;>
        simp_all [Nat.blt_eq] <;> omega
    unfold tCRL at hchk
    rw [hprune] at hchk;simp only [Bool.false_eq_true,↓reduceIte] at hchk
    have hall:=List.all_eq_true.mp hchk (w idx) (by simpa using hval 0 (Nat.zero_lt_succ rem))
    have hw0_le : Nat.ble (w idx) lastW=true:=Nat.ble_eq.mpr (by simpa using hleL 0 (Nat.zero_lt_succ rem))
    rw [if_pos hw0_le] at hall
    have hshift_sz : ∑ j∈range (rem+1),w (idx+j) / 3 =
        w idx / 3+∑ j∈range rem,w (idx+1+j) / 3:=by
      rw [sum_range_succ',add_comm];simp only [add_zero]
      congr 1;exact sum_congr rfl fun j _=>by rw [show idx+(j+1)=idx+1+j by omega]
    have hshift_n4 : ∑ j∈range (rem+1),w (idx+j) % 3 =
        w idx % 3+∑ j∈range rem,w (idx+1+j) % 3:=by
      rw [sum_range_succ',add_comm];simp only [add_zero]
      congr 1;exact sum_congr rfl fun j _=>by rw [show idx+(j+1)=idx+1+j by omega]
    have hshift_code : ∑ j∈range (rem+1),w (idx+j)*(mult*16 ^ j) =
        w idx*mult+∑ j∈range rem,w (idx+1+j)*(mult*16*16 ^ j):=by
      rw [sum_range_succ'];simp only [add_zero,pow_zero,mul_one]
      rw [add_comm];congr 1
      refine sum_congr rfl fun j _=>?_
      rw [show idx+(j+1)=idx+1+j by omega,pow_succ'];ring
    rw [hshift_code,← add_assoc] at hlo hhi hexcl ⊢
    exact tCRLS L3lo n4 lo hi excl targets rem w (idx+1) (w idx)
      (sumSz+w idx / 3) (sumN4+w idx % 3) (code+w idx*mult) (mult*16) hall
      (fun j hj=>by rw [show idx+1+j=idx+(j+1) by omega];exact hval (j+1) (by omega))
      (fun j hj=>by
        induction j with
        | zero=>exact hdec 0 (by omega)
        | succ j ih =>
          have h1:=ih (by omega)
          have h2:=hdec (j+1) (by omega)
          rw [show idx+1+(j+1)=idx+(j+1)+1 by omega]
          rw [show idx+1+j=idx+(j+1) by omega] at h1
          omega)
      (fun j hj=>by
        rw [show idx+1+j+1=idx+(j+1)+1 by omega,show idx+1+j=idx+(j+1) by omega]
        exact hdec (j+1) (by omega))
      (by omega) (by omega) (by omega) hlo hhi hexcl
private lemma tCVS (L : Finset B13) {k : ℕ}
    (hb4 : ∀ b∈L,b.card≤ 4)
    (hno34 : ¬ ∃ b₁∈L,∃ b₂∈L,∃ b₃∈L,
      b₁.card=4∧b₂.card=4∧b₃.card=4∧Disjoint b₁ b₂∧Disjoint b₁ b₃∧Disjoint b₂ b₃)
    (f : ↑(L.filter fun b=>3≤ b.card)→ Fin k)
    (hf : ∀ A B,A≠B→ (A.1∩B.1).Nonempty→ f A≠f B)
    (hsurj : ∀ c : Fin k,1≤ cSzK f c) :
    (∀ c : Fin k,cWtK f c∈tcValidWs∧cWtK f c≤ 13∧
      cSzK f c=cWtK f c / 3∧cN4K f c=cWtK f c % 3)∧
    (∑ c : Fin k,cWtK f c / 3)=(L.filter fun b=>3≤ b.card).card∧
    (∑ c : Fin k,cWtK f c % 3)=(L.filter fun b=>b.card=4).card:=by
  let L3:=L.filter fun b=>3≤ b.card
  have hdisj_same : ∀ c : Fin k,∀ A B : ↑L3,f A=c→ f B=c→ A≠B→ Disjoint A.1 B.1 :=
    fun c A B hA hB hne=>disjoint_iff_inter_eq_empty.mpr
      (not_nonempty_iff_eq_empty.mp fun hint=>hf A B hne hint (hA.trans hB.symm))
  have hcol : ∀ c : Fin k,cWtK f c∈tcValidWs∧cWtK f c≤ 13∧
      cSzK f c=cWtK f c / 3∧cN4K f c=cWtK f c % 3:=fun c=>by
    have hn4_le2 : cN4K f c≤ 2:=by
      by_contra hgt;push Not at hgt
      have h3 : 3≤ (univ.filter fun X : ↑L3=>f X=c∧X.1.card=4).card:=hgt
      obtain ⟨s,hssub,hscard⟩:=exists_subset_card_eq h3
      obtain ⟨A,B,C,hAB,hAC,hBC,hs_eq⟩:=card_eq_three.mp hscard
      have hAm : A∈univ.filter (fun X : ↑L3=>f X=c∧X.1.card=4):=hssub (by rw [hs_eq];simp)
      have hBm : B∈univ.filter (fun X : ↑L3=>f X=c∧X.1.card=4):=hssub (by rw [hs_eq];simp)
      have hCm : C∈univ.filter (fun X : ↑L3=>f X=c∧X.1.card=4):=hssub (by rw [hs_eq];simp)
      replace hAm:=mem_filter.mp hAm
      replace hBm:=mem_filter.mp hBm
      replace hCm:=mem_filter.mp hCm
      exact hno34 ⟨A.1,(mem_filter.mp A.2).1,B.1,(mem_filter.mp B.2).1,C.1,(mem_filter.mp C.2).1,
        hAm.2.2,hBm.2.2,hCm.2.2,
        hdisj_same c A B hAm.2.1 hBm.2.1 hAB,
        hdisj_same c A C hAm.2.1 hCm.2.1 hAC,
        hdisj_same c B C hBm.2.1 hCm.2.1 hBC⟩
    have hn4_le_sz : cN4K f c≤ cSzK f c :=
      card_le_card fun X hX=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hX).2.1⟩
    have hwt_eq : cWtK f c=3*cSzK f c+cN4K f c:=by
      have hsplit : ∀ X∈univ.filter (fun X : ↑L3=>f X=c),
          X.1.card=3+if X.1.card=4 then 1 else 0:=fun X _=>by
        have h3:=(mem_filter.mp X.2).2;have h4:=hb4 X.1 (mem_filter.mp X.2).1;split_ifs <;> omega
      unfold cWtK cSzK cN4K
      rw [sum_congr rfl hsplit,sum_add_distrib,sum_const,smul_eq_mul,mul_comm _ 3,
        sum_boole,Nat.cast_id,filter_filter]
    have hwt_le13 : cWtK f c≤ 13:=by
      rw [← cScWK f hf c]
      exact (card_le_card (subset_univ _)).trans (by rw [card_univ,Fintype.card_fin])
    have hsz_ge1:=hsurj c
    have hsz_div : cSzK f c=cWtK f c / 3:=by omega
    have hn4_mod : cN4K f c=cWtK f c % 3:=by omega
    have hmem : cWtK f c∈tcValidWs:=by
      simp only [tcValidWs,List.mem_cons,List.not_mem_nil,or_false];omega
    exact ⟨hmem,hwt_le13,hsz_div,hn4_mod⟩
  have hsum_sz : (∑ c : Fin k,cWtK f c / 3)=L3.card:=by
    have h1 : (∑ c : Fin k,cWtK f c / 3)=∑ c : Fin k,cSzK f c :=
      sum_congr rfl fun c _=>(hcol c).2.2.1.symm
    rw [h1]
    have hfib:=card_eq_sum_card_fiberwise (s:=(univ : Finset ↑L3))
      (t:=(univ : Finset (Fin k))) (f:=f) (fun _ _=>mem_univ _)
    rw [card_univ,Fintype.card_coe] at hfib
    exact hfib.symm
  have hsum_n4 : (∑ c : Fin k,cWtK f c % 3)=(L.filter fun b=>b.card=4).card:=by
    have h1 : (∑ c : Fin k,cWtK f c % 3)=∑ c : Fin k,cN4K f c :=
      sum_congr rfl fun c _=>(hcol c).2.2.2.symm
    rw [h1]
    have hfib:=card_eq_sum_card_fiberwise
      (s:=univ.filter fun X : ↑L3=>X.1.card=4)
      (t:=(univ : Finset (Fin k))) (f:=f) (fun _ _=>mem_univ _)
    have hflt_eq : ∀ c : Fin k,
        (univ.filter fun X : ↑L3=>X.1.card=4).filter (fun X=>f X=c) =
        univ.filter fun X : ↑L3=>f X=c∧X.1.card=4:=fun c=>by
      ext X;simp [and_comm]
    have hcard_eq : (univ.filter fun X : ↑L3=>X.1.card=4).card =
        (L.filter fun b=>b.card=4).card:=by
      refine card_bij (fun X _=>X.1) ?_ ?_ ?_
      · intro X hX;exact mem_filter.mpr ⟨(mem_filter.mp X.2).1,(mem_filter.mp hX).2⟩
      · intro X _ Y _ hXY;exact Subtype.ext hXY
      · intro b hb;have h3 : 3≤ b.card:=by have:=(mem_filter.mp hb).2;omega
        exact ⟨⟨b,mem_filter.mpr ⟨(mem_filter.mp hb).1,h3⟩⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2⟩,rfl⟩
    rw [← hcard_eq,hfib]
    exact sum_congr rfl fun c _=>congrArg Finset.card (hflt_eq c).symm
  exact ⟨hcol,hsum_sz,hsum_n4⟩
private theorem tc_wcode_mem_targets (L : Finset B13) {k : ℕ}
    (hb4 : ∀ b∈L,b.card≤ 4)
    (hno34 : ¬ ∃ b₁∈L,∃ b₂∈L,∃ b₃∈L,
      b₁.card=4∧b₂.card=4∧b₃.card=4∧Disjoint b₁ b₂∧Disjoint b₁ b₃∧Disjoint b₂ b₃)
    (L3lo n4 lo hi : ℕ)
    (hL3lo : L3lo≤ (L.filter fun b=>3≤ b.card).card)
    (hL3hi : (L.filter fun b=>3≤ b.card).card≤ 13)
    (hn4 : (L.filter fun b=>b.card=4).card=n4)
    (f : ↑(L.filter fun b=>3≤ b.card)→ Fin k)
    (hf : ∀ A B,A≠B→ (A.1∩B.1).Nonempty→ f A≠f B)
    (hsurj : ∀ c : Fin k,1≤ cSzK f c)
    (hsort : ∀ i j : Fin k,i.1 < j.1→ cWtK f j≤ cWtK f i)
    (excl targets : List ℕ)
    (hlo : lo≤ ∑ i : Fin k,cWtK f i*16 ^ i.1)
    (hhi : (∑ i : Fin k,cWtK f i*16 ^ i.1) < hi)
    (hexcl : ∀ e∈excl,e≠∑ i : Fin k,cWtK f i*16 ^ i.1)
    (hchk : tcCheckRange k L3lo n4 lo hi excl targets=true) :
    (∑ i : Fin k,cWtK f i*16 ^ i.1)∈targets:=by
  have ⟨hcol,hsum_sz,hsum_n4⟩:=tCVS L hb4 hno34 f hf hsurj
  let wfn : ℕ→ ℕ:=fun i=>if h : i < k then cWtK f ⟨i,h⟩ else 0
  have hsz_eq : (∑ j∈range k,wfn j / 3)=(L.filter fun b=>3≤ b.card).card:=by
    rw [← hsum_sz,← Fin.sum_univ_eq_sum_range (fun j=>wfn j / 3) k]
    exact sum_congr rfl fun i _=>by simp [wfn,i.2]
  have hn4_eq : (∑ j∈range k,wfn j % 3)=n4:=by
    rw [← hn4,← hsum_n4,← Fin.sum_univ_eq_sum_range (fun j=>wfn j % 3) k]
    exact sum_congr rfl fun i _=>by simp [wfn,i.2]
  have hcode_eq : (∑ j∈range k,wfn j*(1*16 ^ j))=∑ i : Fin k,cWtK f i*16 ^ i.1:=by
    rw [← Fin.sum_univ_eq_sum_range (fun j=>wfn j*(1*16 ^ j)) k]
    exact sum_congr rfl fun i _=>by simp [wfn,i.2]
  have hres:=tCRLS L3lo n4 lo hi excl targets k wfn 0 13 0 0 0 1 hchk
    (fun j hj=>by simp [wfn,hj];exact (hcol ⟨j,hj⟩).1)
    (fun j hj=>by simp [wfn,hj];exact (hcol ⟨j,hj⟩).2.1)
    (fun j hj=>by
      simp only [zero_add,wfn,show j+1 < k by omega,show j < k by omega,↓reduceDIte]
      exact hsort ⟨j,by omega⟩ ⟨j+1,by omega⟩ (by simp))
    (by simp only [zero_add];rw [hsz_eq];exact hL3lo)
    (by simp only [zero_add];rw [hsz_eq];exact hL3hi)
    (by simp only [zero_add];rw [hn4_eq])
    (by simp only [zero_add];rw [hcode_eq];exact hlo)
    (by simp only [zero_add];rw [hcode_eq];exact hhi)
    (by simp only [zero_add];rw [hcode_eq];exact hexcl)
  simp only [zero_add,hcode_eq] at hres
  exact hres
private lemma f7c (c : Fin 7) : c=0∨c=1∨c=2∨c=3∨c=4∨c=5∨c=6:=by
  match c with
  | ⟨0,_⟩=>exact Or.inl rfl
  | ⟨1,_⟩=>exact Or.inr (Or.inl rfl)
  | ⟨2,_⟩=>exact Or.inr (Or.inr (Or.inl rfl))
  | ⟨3,_⟩=>exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | ⟨4,_⟩=>exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | ⟨5,_⟩=>exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | ⟨6,_⟩=>exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
private lemma tc_decode_wcode {k : ℕ} (hk : k=6∨k=7) (w : Fin k→ ℕ) (code : ℕ)
    (hlt : ∀ c : Fin k,w c < 16) (hcode : (∑ c : Fin k,w c*16 ^ c.1)=code) :
    ∀ c : Fin k,w c=(code / 16 ^ c.1) % 16:=by
  rcases hk with rfl | rfl
  · rw [Fin.sum_univ_six] at hcode
    have h0:=hlt 0;have h1:=hlt 1;have h2:=hlt 2
    have h3:=hlt 3;have h4:=hlt 4;have h5:=hlt 5
    norm_num at hcode
    intro c;rcases f6c c with rfl | rfl | rfl | rfl | rfl | rfl <;> (norm_num;omega)
  · rw [Fin.sum_univ_seven] at hcode
    have h0:=hlt 0;have h1:=hlt 1;have h2:=hlt 2
    have h3:=hlt 3;have h4:=hlt 4;have h5:=hlt 5;have h6:=hlt 6
    norm_num at hcode
    intro c;rcases f7c c with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (norm_num;omega)
private lemma tcMoveIdx_eq_symm {k : ℕ} (hk : 1≤ k) (clIdx c : Fin k) :
    ((mCLP hk clIdx).symm c).1=tcMoveIdx k clIdx.1 c.1:=by
  dsimp only [mCLP,tcMoveIdx]
  by_cases h1 : c.1 < clIdx.1
  · have h1' : c < clIdx:=h1
    simp [Nat.blt_eq,h1,h1']
  · have h1' : ¬ (c < clIdx):=fun h=>h1 h
    by_cases h2 : c.1=k - 1
    · have hnk : ¬ (k - 1 < clIdx.1):=by have:=clIdx.2;omega
      simp [Nat.blt_eq,h1',h2,hnk]
    · simp [Nat.blt_eq,h1,h1',h2]
private lemma tcMatchStats_spec {k : ℕ} (hk : 1≤ k) (code : ℕ) (clIdx : Fin k) (L3c : ℕ)
    (szs ws n4s : ℕ→ ℕ) (h : tcMatchStats k code clIdx.1 L3c szs ws n4s=true) :
    (∑ i : Fin k,((code / 16 ^ i.1) % 16) / 3)=L3c∧
    ∀ c : Fin k,
      let w:=(code / 16 ^ ((mCLP hk clIdx).symm c).1) % 16
      w / 3=szs c.1∧w=ws c.1∧w % 3=n4s c.1:=by
  unfold tcMatchStats at h
  obtain ⟨hL,hAll⟩:=Bool.and_eq_true _ _ |>.mp h
  have hL' : (∑ i : Fin k,((code / 16 ^ i.1) % 16) / 3)=L3c:=by
    rw [← sNEq k (fun i=>((code / 16 ^ i) % 16) / 3)];exact Nat.beq_eq.mp hL
  refine ⟨hL',fun c=>?_⟩
  have hc:=List.all_eq_true.mp hAll c.1 (List.mem_range.mpr c.2)
  rw [← tcMoveIdx_eq_symm hk clIdx c] at hc
  simp only [Bool.and_eq_true,Nat.beq_eq] at hc
  exact ⟨hc.1.1,hc.1.2,hc.2⟩
private theorem close_wc_k7 (L : Finset B13)
    (hsize : ∀ a∈L,2≤ a.card)
    (hlin : ∀ a∈L,∀ b∈L,a≠b→ (a∩b).card≤ 1)
    (hcov : ∀ i j : Fin 13,i≠j→ ∃ e∈L,i∈e∧j∈e)
    (hb4 : ∀ b∈L,b.card≤ 4)
    (hW12 : 12≤ ((L.filter fun b=>3≤ b.card).biUnion id).card)
    (hno34 : ¬ ∃ b₁∈L,∃ b₂∈L,∃ b₃∈L,
      b₁.card=4∧b₂.card=4∧b₃.card=4∧Disjoint b₁ b₂∧Disjoint b₁ b₃∧Disjoint b₂ b₃)
    (hMcore : ∃ M⊆L,(∀ a∈L.filter fun b=>3≤ b.card,a∈M)∧
      (∀ a∈M,13≤ ((M.erase a).filter fun b=>(a∩b).Nonempty).card)∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b=>3≤ b.card)→ Fin k) (N : Fin k→ Finset B13),
        (∀ A B,A≠B→ (A.1∩B.1).Nonempty→ c3 A≠c3 B)∧
        (∀ c,∀ e₁∈N c,∀ e₂∈N c,e₁≠e₂→ Disjoint e₁ e₂)∧
        (∀ A e,e∈N (c3 A)→ Disjoint A.1 e)∧
        (∀ v,k+((M.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N).card≤ 13)∧
        ∀ B,B⊆univ.filter (fun v =>
            k+((M.filter fun e=>e.card=2∧v∈e) \ univ.biUnion N).card=13) →
          B.Nonempty →
          ∃ x∈B,(((M.filter fun e=>e.card=2) \ univ.biUnion N).filter
            fun e=>x∈e∧e⊆B).card≤ 1)
    (n4 : ℕ) (hn4 : (L.filter fun b=>b.card=4).card=n4) (hn4_34 : n4=3∨n4=4)
    (_hL3hi : (L.filter fun b=>3≤ b.card).card≤ 13)
    (f : ↑(L.filter fun b=>3≤ b.card)→ Fin 7)
    (hf : ∀ A B,A≠B→ (A.1∩B.1).Nonempty→ f A≠f B)
    (hsurj : ∀ c : Fin 7,1≤ cSzK f c)
    (hfw : ∀ a b : Fin 7,a≠b→ ∀ A,f A=a →
      (cSzK f a=1∨cWtK f a < cWtK f b+A.1.card) →
      ∃ B,f B=b∧(A.1∩B.1).Nonempty)
    (code : ℕ) (hcode : (∑ i : Fin 7,cWtK f i*16 ^ i.1)=code)
    (clIdx : Fin 7) (L3c : ℕ) (szs ws n4s : ℕ→ ℕ)
    (hmatch : tcMatchStats 7 code clIdx.1 L3c szs ws n4s=true)
    (b0 : List (ℕ × ℕ)) (modes : List TCMC)
    (hchk : cPr 7 0 L3c n4 szs ws n4s b0 modes=true)
    (hW12_fn : modes.getD 0 (.single .empty)=.w12m0 →
      ∀ f' : ↑(L.filter fun b=>3≤ b.card)→ Fin 7,
        (∀ A B,A≠B→ (A.1∩B.1).Nonempty→ f' A≠f' B) →
        (∀ c : Fin 7,cSzK f' c=szs c.1) →
        (∀ c : Fin 7,cWtK f' c=ws c.1) →
        cMd 7 0 L3c n4 szs ws n4s 0 (Nat.blt (ws 6) 7) b0 .w12m0=true →
        ∀ vmin : Fin 13,((L.filter fun b=>3≤ b.card).filter fun b=>vmin∈b).card=0→ False) :
    False:=by
  have ⟨hcol,hsum_sz,_⟩:=tCVS L hb4 hno34 f hf hsurj
  have hdec:=tc_decode_wcode (Or.inr rfl) (fun c=>cWtK f c) code
    (fun c=>by have:=(hcol c).2.1;omega) hcode
  have ⟨hL3_sum,hm_all⟩:=tcMatchStats_spec (by omega) code clIdx L3c szs ws n4s hmatch
  have hL3c : (L.filter fun b=>3≤ b.card).card=L3c:=by
    rw [← hsum_sz,← hL3_sum];exact sum_congr rfl fun c _=>by rw [hdec c]
  let e:=mCLP (k:=7) (by omega) clIdx
  let f' : ↑(L.filter fun b=>3≤ b.card)→ Fin 7:=e ∘ f
  have hf' : ∀ A B,A≠B→ (A.1∩B.1).Nonempty→ f' A≠f' B :=
    fun A B hAB hint heq=>hf A B hAB hint (e.injective heq)
  have hfw' : ∀ a b : Fin 7,a≠b→ ∀ A,f' A=a →
      (cSzK f' a=1∨cWtK f' a < cWtK f' b+A.1.card) →
      ∃ B,f' B=b∧(A.1∩B.1).Nonempty:=fun a b hab A hAa hcond=>by
    rw [(cSCE f e a).1,(cSCE f e a).2.1,(cSCE f e b).2.1] at hcond
    have hAa' : f A=e.symm a:=by rw [← hAa];exact (e.symm_apply_apply _).symm
    obtain ⟨B,hB,hint⟩:=hfw (e.symm a) (e.symm b) (fun h=>hab (e.symm.injective h)) A hAa' hcond
    exact ⟨B,by dsimp only [f'];rw [Function.comp_apply,hB,e.apply_symm_apply],hint⟩
  have hsz' : ∀ c : Fin 7,cSzK f' c=szs c.1:=fun c=>by
    rw [(cSCE f e c).1,(hcol (e.symm c)).2.2.1,hdec (e.symm c)];exact (hm_all c).1
  have hwt' : ∀ c : Fin 7,cWtK f' c=ws c.1:=fun c=>by
    rw [(cSCE f e c).2.1,hdec (e.symm c)];exact (hm_all c).2.1
  have hn4' : ∀ c : Fin 7,cN4K f' c=n4s c.1:=fun c=>by
    rw [(cSCE f e c).2.2,(hcol (e.symm c)).2.2.2,hdec (e.symm c)];exact (hm_all c).2.2
  exact cCP L (Or.inr rfl) hsize hlin hcov hb4 hW12 hno34 hMcore
    L3c n4 hL3c hn4 (by omega) (by omega) f' hf' 0 szs ws n4s hsz' hwt' hn4'
    (fun a b A hAa hch=>k7CHs L f' hfw' szs ws n4s hsz' hwt' a b A hAa hch)
    b0 modes hchk (fun hm0 hmc0 v0 hv0=>hW12_fn hm0 f' hf' hsz' hwt' hmc0 v0 hv0)
end TCEng

open TCEng

private noncomputable def p144_b0 : List (ℕ × ℕ) := [(13,0),(42,0),(12,0),(78,42),(156,96),(12,0),(4,0),(15,0),(10,0),(3,0),(10,0),(13,10),(6,0),(4,0),(50,14),(6,0),(13,6),(6,0),(0,0),(30,13),(6,0),(13,6),(6,0),(0,0),(30,13),(6,0),(13,6),(6,0),(0,0),(30,13),(6,0),(13,6),(6,0),(0,0),(30,13),(4,0),(13,4),(0,0),(4,0),(20,10),(4,0),(13,4),(0,0),(4,0),(20,10),(6,0),(19,16),(10,3),(6,3),(6,0),(19,16),(10,3),(6,3),(6,0),(19,16),(10,3),(6,3),(6,0),(19,16),(10,3),(6,3),(3,0),(16,14),(10,1),(4,1),(3,0),(16,14),(10,1),(4,1),(4,0),(17,12),(6,2),(6,2),(4,0),(17,12),(6,2),(6,2),(4,0),(17,12),(6,2),(6,2),(2,0),(15,10),(6,2),(4,2),(2,0),(15,10),(6,2),(4,2),(4,0),(17,12),(6,2),(6,2),(4,0),(17,12),(6,2),(6,2),(2,0),(15,10),(6,2),(4,2),(2,0),(15,10),(6,2),(4,2),(4,0),(17,12),(6,2),(6,2),(2,0),(15,10),(6,2),(4,2),(2,0),(15,10),(6,2),(4,2),(2,0),(15,10),(6,2),(4,2),(2,0),(15,10),(6,2),(4,2),(1,0),(14,8),(4,1),(4,1)]
set_option maxRecDepth 4096 in
private noncomputable def p144_m0 : TCMC := Ms (Bl 24 [R (M 0 0 0 5 true) 63 72792485933584 [24,24,24,24,0,24],R (M 1 1 0 4 false) 62 54027470708992 [0,24,24,13,12,24],R (M 1 1 1 3 false) 62 53954186715392 [0,24,10,6,9,24],R (M 2 1 0 4 false) 61 72791125860608 [0,0,24,24,24,24],R (M 3 2 0 2 false) 60 72718092406784 [0,0,24,0,0,24],R (M 3 2 1 1 false) 60 72713796321280 [0,0,0,0,0,24],R (M 4 1 0 4 false) 59 72775019733008 [0,24,0,24,24,24],R (M 5 2 0 2 false) 58 72706012811264 [0,12,0,0,12,24],R (M 5 2 1 1 false) 58 72705743257600 [0,0,0,0,0,24],R (M 6 2 0 2 false) 57 91465641431040 [0,0,0,23,1,24],R (M 8 1 0 4 false) 55 72581746197008 [0,24,24,0,24,24],R (M 9 2 0 2 false) 54 72577163788544 [0,8,16,0,0,24],R (M 9 2 1 1 false) 54 72576894238720 [0,0,0,0,0,24],R (M 10 2 0 2 false) 53 91272367898880 [0,0,24,0,0,24],R (M 12 2 0 2 false) 51 91260288303120 [0,0,0,0,24,24],R (M 16 1 0 4 false) 47 70520161710608 [0,24,24,24,0,24],R (M 17 2 0 2 false) 46 70515579425024 [0,0,16,8,0,24],R (M 17 2 1 1 false) 46 70515309936640 [0,0,0,0,0,24],R (M 18 2 0 2 false) 45 88179991384320 [0,0,24,0,0,24],R (M 20 2 0 2 false) 43 88167911788560 [0,24,0,0,0,24],R (M 24 2 0 2 false) 39 87974638256400 [0,24,0,0,0,24],R (M 32 1 1 3 false) 31 2345874366992 [0,12,24,12,24,0],R (M 33 2 1 1 false) 30 2345589014528 [0,0,12,12,0,0],R (M 34 2 1 1 false) 29 3517594992640 [0,0,12,12,0,0],R (M 36 2 1 1 false) 27 3505515397120 [0,24,0,0,0,0],R (M 40 2 1 1 false) 23 3312241868800 [0,24,0,0,0,0],R (M 48 2 1 1 false) 15 219865415680 [0,24,0,0,0,0],R (M 64 1 1 4 false) 63 53954204611088 [0,24,24,12,12,24],R (M 65 2 1 2 false) 62 53949622194432 [0,5,8,6,6,24],R (M 65 2 2 1 false) 62 53949352640512 [0,0,0,0,0,24],R (M 66 2 1 2 false) 61 72713814216960 [0,0,1,23,0,24],R (M 68 2 1 2 false) 59 72705761153040 [0,0,0,23,1,24],R (M 72 2 1 2 false) 55 72576912130320 [0,16,8,0,0,24],R (M 80 2 1 2 false) 47 70515327766800 [0,1,0,23,0,24],R (M 96 2 2 1 false) 31 2345605791744 [0,16,4,0,4,0]] [(0,[516,901]),(1,[516,901]),(2,[516,901]),(3,[1028,300,1925]),(4,[1796,556,3205]),(5,[3844,1068,6789]),(6,[2178,2179,390]),(7,[6274,6275,902]),(8,[2178,2179,390])] [] [(1,Cu 1 []),(2,Cu 2 [260,9345]),(17,Cu 1 []),(18,Cu 1 [1068]),(19,Cs [(148,Bp 1 0 [6274,6281])]),(20,Cs []),(21,Cs []),(22,Cu 2 [516,3083,1350,1354,1358,850,3158,4738]),(33,Cu 1 [556]),(34,Cs [(147,Bp 1 0 [6274,6281]),(148,Bp 1 4 [12418,12419]),(163,Bp 1 0 [6274,6281])]),(35,Cs [(148,Bp 1 0 [6274,6281])]),(36,Cs []),(37,Cs []),(38,Cu 25 [3076,32267,1555,32346,32350,29282,29286]),(49,Cs [(146,Bp 60 0 [18476,92297]),(147,Bp 60 0 [18476,92290,92297]),(148,Bp 60 0 [18476,153730,123011,15494,30857]),(162,Bp 60 0 [18476,92297]),(163,Bp 60 0 [18476,92290,92297]),(178,Bp 60 0 [18476,92291])]),(50,Cs [(147,Bp 1 0 [2878,3458,3465]),(148,Bp 6 1 [16958,38018,2691,18569]),(163,Bp 1 0 [2878,3458,3465])]),(51,Cs [(148,Bp 6 1 [16958,1154,2691,18569])]),(52,Cu 420 [46084,46091,7719,1612862,46154,445530,445546,568450]),(53,Cu 29 [11268,2599,2860,80702]),(54,Cu 93 [50180,12588,146238]),(65,Cs [(146,Bp 1 0 [3209]),(147,Bp 1 0 [3202,3209]),(148,Bp 60 90 [9260,276610,230531,46217]),(162,Bp 1 0 [3209]),(163,Bp 1 0 [3202,3209]),(178,Bp 1 0 [3203])]),(66,Cs [(147,Bp 1 0 [3138,3202,3209]),(148,Bp 1 0 [3138,6274,3209]),(163,Bp 1 0 [3138,3202,3209])]),(67,Cu 60 [36870,36926,221250,73806,73834,295042]),(68,Cu 6 [260,8715,12098,2894,2154,2678,9082]),(69,Cu 185 [73732,18456,473154]),(70,Cu 185 [98308,24605,251970]),(83,Cs [(148,Bp 1 0 [6274,6281])]),(84,Cs []),(85,Cs []),(86,Cs []),(87,Cu 1 [1598,1618,1634,1646,1654,1662]),(88,Cu 60 [36868,36946,36962,36974,36982])])
private noncomputable def p144_m1 : TCMC := Ms (Bn)
set_option maxRecDepth 4096 in
private noncomputable def p144_m2 : TCMC := Ms (Bl 24 [R (M 1 1 0 4 false) 62 54027470708992 [0,24,24,16,8,24],R (M 1 1 1 3 false) 62 53954186715392 [0,18,16,8,8,22],R (M 2 1 0 4 false) 61 72791125860608 [0,0,24,24,24,24],R (M 2 1 0 3 true) 61 91482822418688 [0,0,0,24,24,24],R (M 3 2 0 2 false) 60 72718092406784 [0,0,8,12,4,24],R (M 3 2 1 1 false) 60 72713796321280 [0,0,0,0,2,22],R (M 4 1 0 4 false) 59 72775019733008 [0,24,0,24,24,24],R (M 4 1 0 3 true) 59 91466716291088 [0,0,0,24,24,24],R (M 5 2 0 2 false) 58 72706012811264 [0,9,0,3,12,24],R (M 5 2 1 1 false) 58 72705743257600 [0,0,0,0,0,24],R (M 6 2 0 2 false) 56 91534344126464 [0,0,0,10,14,24],R (M 8 1 0 4 false) 55 72581746197008 [0,24,24,0,24,24],R (M 8 1 0 3 true) 55 91273442755088 [0,18,6,0,24,24],R (M 9 2 0 2 false) 54 72577163788544 [0,7,13,0,4,24],R (M 9 2 1 1 false) 54 72576894238720 [0,0,0,0,0,24],R (M 10 2 0 2 false) 52 91276646088704 [0,0,10,0,14,24],R (M 12 2 0 2 false) 50 91260539961344 [0,10,0,0,14,24],R (M 16 1 0 4 false) 47 70520161710608 [0,24,24,24,0,24],R (M 16 1 0 3 true) 47 88181066179088 [0,18,6,24,0,24],R (M 17 2 0 2 false) 46 70515579425024 [0,17,4,3,0,24],R (M 17 2 1 1 false) 46 70515309936640 [0,0,0,2,0,22],R (M 18 2 0 2 false) 44 88184269574144 [0,0,10,14,0,24],R (M 20 2 0 2 false) 42 88168163446784 [0,21,0,3,0,24],R (M 24 2 0 2 false) 38 87974889914624 [0,21,3,0,0,24],R (M 32 1 1 3 false) 30 2350420992256 [0,22,14,17,19,0],R (M 33 2 1 1 false) 30 2345589014528 [0,2,7,7,8,0],R (M 34 2 1 1 false) 28 3517578215424 [0,0,3,9,12,0],R (M 36 2 1 1 false) 26 3505498619904 [0,7,0,12,5,0],R (M 40 2 1 1 false) 22 3312225091584 [0,7,14,0,3,0],R (M 48 2 1 1 false) 14 219848638464 [0,7,5,12,0,0],R (M 64 1 1 4 false) 62 54027470708992 [0,23,22,19,8,24],R (M 65 2 1 2 false) 62 53949622194432 [0,10,5,4,6,24],R (M 65 2 2 1 false) 62 53949352640512 [0,0,0,1,0,23],R (M 66 2 1 2 false) 60 72718092406784 [0,0,14,3,7,24],R (M 68 2 1 2 false) 58 72706012811264 [0,11,0,9,4,24],R (M 72 2 1 2 false) 54 72577163788544 [0,7,11,0,6,24],R (M 80 2 1 2 false) 46 70515579425024 [0,7,11,6,0,24],R (M 96 2 2 1 false) 30 2345589014528 [0,7,8,4,5,0]] [(0,[516,901]),(1,[516,901]),(2,[516,901]),(3,[1028,300,1925]),(4,[1796,556,3205]),(5,[3844,1068,6789]),(6,[3202,6275,902]),(7,[1154,2179,390])] [] [(1,Cu 1 []),(2,Cu 1 []),(17,Cu 1 []),(18,Cu 85 [11780,33836]),(19,Cs [(132,Bp 1 0 [4745]),(133,Bp 24 42 [3874,14722,107651,56969]),(148,Bp 1 0 [4745])]),(20,Cs [(133,Bp 2 3 [1086,578,15491])]),(21,Cs []),(22,Cu 60 [36868,21566,6210,55426]),(33,Cu 60 [4100,12076]),(34,Cs [(131,Bp 1 0 [4233]),(132,Bp 6 7 [574,12418,20099,390,16521]),(133,Bp 4 5 [4166,13698,18819]),(147,Bp 1 0 [4233]),(148,Bp 1 0 [4226,4227]),(163,Bp 1 0 [4233])]),(35,Cs [(132,Bp 1 1 [4739,390,3721]),(133,Bp 6 16 [5131,7298,41091,12425]),(148,Bp 1 1 [4226,5251,2185])]),(36,Cs [(133,Bp 4 3 [516,26755,1158])]),(37,Cu 60 [26628,18438,14398,14406,14430,55394,276610]),(38,Cu 60 [35844,1068,10338]),(49,Cs [(130,Bp 420 0 [20484,675977]),(131,Bp 1 0 [2185]),(132,Bp 60 0 [12301,98435,12422,61577]),(133,Bp 1 1 [269,590,2179,649]),(146,Bp 420 0 [20484,675977]),(147,Bp 1 0 [2185]),(148,Bp 1 0 [2178,2179]),(162,Bp 420 0 [20484,675977]),(163,Bp 1 0 [2179]),(178,Bp 420 0 [20484,675977])]),(50,Cs [(131,Bp 1 1 [1342,834,2178,2691,2697]),(132,Bp 2 5 [1086,4738,12931,3721]),(133,Bp 60 144 [33854,3138,6234,129154,510083,9350]),(147,Bp 1 1 [1342,834,3714,2691,2697]),(148,Bp 1 1 [1342,834,6274,5251]),(163,Bp 1 0 [1854,322,4226,2179,2185])]),(51,Cs [(132,Bp 60 51 [4612,76862,46146,98435,153737]),(133,Bp 2 3 [2110,1090,7811,4745]),(148,Bp 1 1 [1342,834,2691,2697])]),(52,Cs [(133,Bp 2 1 [516,2622,1602,4227])]),(53,Cu 60 [27652,43070,49218]),(54,Cu 60 [36868]),(65,Cs [(130,Bp 420 0 [20484,675977]),(131,Bp 1 0 [2185]),(132,Bp 6 0 [1140,4226,8323,1158,8329]),(133,Bp 60 88 [9260,8298,2166,225411]),(146,Bp 420 0 [20484,675977]),(147,Bp 1 0 [2185]),(148,Bp 1 0 [2178,2179]),(162,Bp 420 0 [20484,675977]),(163,Bp 1 0 [2185]),(178,Bp 420 0 [20484,675977])]),(66,Cs [(131,Bp 1 0 [3138,3202,3209]),(132,Bp 6 14 [574,3650,15490,35971,11401]),(133,Bp 60 144 [3083,3134,67650,150658,368771,73865]),(147,Bp 1 0 [1342,1858,3202,3209]),(148,Bp 1 0 [1030,3138,6274,2179]),(163,Bp 1 0 [1342,1858,3202,3209])]),(67,Cs [(132,Bp 1 0 [3138,3209]),(133,Bp 6 7 [4102,11330,18051,10889]),(148,Bp 1 0 [1342,1858,3209])]),(68,Cu 17 [4100,13318,4414,39746,6266]),(69,Cu 60 [27652,49214,43074]),(70,Cu 60 [36868]),(83,Cs [(132,Bp 1 0 [6274,6281]),(133,Bp 6 6 [25716,36994,48259,4230,11401]),(148,Bp 1 0 [6274,6281])]),(84,Cs [(133,Bp 1 0 [6274,6275])]),(85,Cs []),(86,Cs []),(87,Cu 11 [2052,14398,14418,12386,12398,14454,12414,18562]),(88,Cu 2 [1284,574,1362,866,878,1398])])
set_option maxRecDepth 4096 in
private noncomputable def p144_m3 : TCMC := Ms (Bl 60 [R (M 1 1 0 4 false) 62 54027470708992 [0,54,50,56,21,59],R (M 1 1 0 3 true) 62 72719167267072 [0,60,37,0,41,42],R (M 1 1 1 3 false) 62 53954186715392 [0,58,40,20,4,59],R (M 3 2 0 2 false) 60 72718092406784 [0,0,15,32,26,47],R (M 3 2 1 1 false) 60 72713796321280 [0,0,7,6,0,47],R (M 5 2 0 2 false) 58 72706012811264 [0,15,0,32,26,47],R (M 5 2 1 1 false) 58 72705743257600 [0,7,0,6,0,47],R (M 6 2 0 2 false) 56 91534344126464 [0,0,0,56,4,60],R (M 9 2 0 2 false) 54 72577163788544 [0,16,31,0,26,47],R (M 9 2 1 1 false) 54 72576894238720 [0,7,2,0,4,47],R (M 10 2 0 2 false) 52 91276646088704 [0,0,50,0,10,60],R (M 12 2 0 2 false) 50 91260539961344 [0,22,0,0,38,60],R (M 17 2 0 2 false) 46 70515579425024 [0,10,31,32,0,47],R (M 17 2 1 1 false) 46 70515309936640 [0,7,0,6,0,47],R (M 18 2 0 2 false) 44 88184269574144 [0,0,50,10,0,60],R (M 20 2 0 2 false) 42 88168163446784 [0,28,0,32,0,60],R (M 24 2 0 2 false) 38 87974889914624 [0,43,17,0,0,60],R (M 32 1 1 3 false) 30 2350420992256 [0,60,50,44,26,0],R (M 33 2 1 1 false) 30 2345589014528 [0,7,12,22,19,0],R (M 34 2 1 1 false) 28 3517578215424 [0,0,12,14,34,0],R (M 36 2 1 1 false) 26 3505498619904 [0,41,0,6,13,0],R (M 40 2 1 1 false) 22 3312225091584 [0,42,14,0,4,0],R (M 48 2 1 1 false) 14 219848638464 [0,42,12,6,0,0],R (M 64 1 1 4 false) 62 54027470708992 [0,60,50,44,26,60],R (M 65 2 1 2 false) 62 53949622194432 [0,22,15,20,16,48],R (M 65 2 2 1 false) 62 53949352640512 [0,7,0,1,4,48],R (M 66 2 1 2 false) 60 72718092406784 [0,0,26,20,26,48],R (M 68 2 1 2 false) 58 72706012811264 [0,27,0,20,26,47],R (M 72 2 1 2 false) 54 72577163788544 [0,16,30,0,26,48],R (M 80 2 1 2 false) 46 70515579425024 [0,22,30,20,0,48],R (M 96 2 2 1 false) 30 2345589014528 [0,15,12,14,19,0]] [(0,[516,901]),(1,[516,901]),(2,[516,901]),(3,[1028,300,1925]),(4,[1796,556,3205]),(5,[3844,1068,6789]),(6,[3202,6275,902]),(7,[1154,2179,390])] [] [(17,Cu 1260 [304644,107564]),(18,Cu 2 [772,1580]),(19,Cs [(132,Bp 1 0 [3202,8323,1158,10889]),(133,Bp 1 4 [12930,10371,9865]),(148,Bp 1 0 [1549,13442,13443])]),(20,Cs [(133,Bp 420 30 [15410,3701891,453254,4592777])]),(21,Cs []),(22,Cu 60 [63492,6183,6188,158790,17482,143438]),(33,Cu 2 [260,1580]),(34,Cs [(131,Bp 1 0 [10377]),(132,Bp 4 0 [18050,18563,2438,31881]),(133,Bp 2 5 [5190,8018,21890,12931,1161]),(147,Bp 1 0 [10377]),(148,Bp 1 0 [10370,10371]),(163,Bp 1 0 [10371])]),(35,Cs [(132,Bp 24 0 [7684,1575,1580,149123,25478,182921]),(133,Bp 4 0 [3714,39043,4998,31881]),(148,Bp 2 0 [6786,32899,1926])]),(36,Cs [(133,Bp 6 5 [2622,2626,12931,69257])]),(37,Cu 1 [1028,518,1598,1602,1114,1118,3458]),(38,Cu 6 [8708,1811]),(49,Cs [(130,Bp 47 0 [5124,2604,194697]),(131,Bp 1 0 [5257]),(132,Bp 1 0 [5250,5257]),(133,Bp 1 4 [812,2690,10371]),(146,Bp 47 0 [5124,2604,194697]),(147,Bp 1 0 [5257]),(148,Bp 1 0 [5250,5257]),(162,Bp 47 0 [5124,2604,194697]),(163,Bp 1 0 [5257]),(178,Bp 47 0 [5124,2604,194691])]),(50,Cs [(131,Bp 4 21 [3166,6274,50819,25225]),(132,Bp 1 6 [5250,15491,5257]),(133,Bp 2 12 [9858,36995,902,7305]),(147,Bp 1 0 [12418,14473]),(148,Bp 1 6 [14466,15491,5257]),(163,Bp 1 0 [12418,14467])]),(51,Cs [(132,Bp 80 361 [30212,61534,651395,501897]),(133,Bp 60 328 [14340,4170,4190,735363,309385]),(148,Bp 4 21 [2178,78979])]),(52,Cu 6 [2052,8198,4107,32874,12398,12402,86146]),(53,Cu 2 [1284,6150,1342,1346,9834,1666]),(54,Cu 6 [7428,11782,3347,830,834]),(65,Cs [(130,Bp 385 0 [40964,106796,35974,1803657]),(131,Bp 6 0 [1580,26755,3462,19081]),(132,Bp 17 45 [9004,22342,32898,93059,22409]),(133,Bp 420 1392 [9220,251948,3683459,23174]),(146,Bp 420 0 [20484,111660,2053257]),(147,Bp 1 0 [300,3458,5513]),(148,Bp 4 13 [300,10584,21634,33411,1673]),(162,Bp 420 0 [20484,111660,2053257]),(163,Bp 1 0 [300,3458,5513]),(178,Bp 420 0 [20484,111660,2053251])]),(66,Cs [(131,Bp 4 0 [772,13185,21385]),(132,Bp 1 0 [3969,6793]),(133,Bp 4 25 [886,12924,3970,64131,6793]),(147,Bp 4 0 [772,13185,21385]),(148,Bp 1 0 [3969,6787]),(163,Bp 4 0 [772,13185,21379])]),(67,Cs [(132,Bp 26 0 [6404,7297,201865]),(133,Bp 2 0 [2054,2370,3969,15241]),(148,Bp 26 0 [6404,20230,7297,181635])]),(68,Cu 420 [387844,38411,42302,902466,530049]),(69,Cu 1 [1284]),(70,Cu 1 [1284]),(83,Cs [(132,Bp 60 0 [3116,437890,362627,45446,725129]),(133,Bp 6 0 [55890,18008,90754,69763,8838]),(148,Bp 60 0 [3116,891010,906371])]),(84,Cs [(133,Bp 60 0 [3116,241282,362627,45446,725129])]),(85,Cs []),(86,Cu 60 [6148,169022,199746,175186,175202,175214,175222,153726]),(87,Cu 1260 [1849348,358444,3082306,738386,738402,738414,738422]),(88,Cu 1 [2052])])
set_option maxRecDepth 4096 in
private noncomputable def p144_m4 : TCMC := Ms (Bl 24 [R (M 1 1 1 3 false) 62 53954186715392 [0,24,14,6,4,24],R (M 3 2 0 2 false) 60 72718092406784 [0,0,14,6,4,24],R (M 3 2 1 1 false) 60 72713796321280 [0,0,0,0,0,24],R (M 5 2 0 2 false) 58 72706012811264 [0,15,0,6,3,24],R (M 5 2 1 1 false) 58 72705743257600 [0,0,0,0,0,24],R (M 6 2 0 2 false) 57 91465641431040 [0,0,0,21,3,24],R (M 9 2 0 2 false) 54 72577163788544 [0,9,12,0,3,24],R (M 9 2 1 1 false) 54 72576894238720 [0,0,0,0,0,24],R (M 10 2 0 2 false) 53 91272367898880 [0,0,14,0,10,24],R (M 12 2 0 2 false) 51 91260288303120 [0,12,0,0,12,24],R (M 17 2 0 2 false) 46 70515579425024 [0,9,9,6,0,24],R (M 17 2 1 1 false) 46 70515309936640 [0,0,0,0,0,24],R (M 18 2 0 2 false) 45 88179991384320 [0,0,3,21,0,24],R (M 20 2 0 2 false) 43 88167911788560 [0,3,0,21,0,24],R (M 24 2 0 2 false) 39 87974638256400 [0,17,7,0,0,24],R (M 32 1 1 3 false) 31 2345874366992 [1,24,16,21,10,0],R (M 33 2 1 1 false) 30 2345589014528 [0,9,10,1,4,0],R (M 34 2 1 1 false) 29 3517594992640 [0,0,0,20,4,0],R (M 36 2 1 1 false) 27 3505515397120 [0,9,0,3,12,0],R (M 40 2 1 1 false) 23 3312241868800 [0,9,3,0,12,0],R (M 48 2 1 1 false) 15 219865415680 [0,9,10,5,0,0],R (M 64 1 1 4 false) 62 54027470708992 [0,24,17,21,10,24],R (M 64 1 1 3 true) 62 72719167267072 [0,24,24,0,24,0],R (M 65 2 1 2 false) 62 53949622194432 [0,9,6,6,3,24],R (M 65 2 2 1 false) 62 53949352640512 [0,0,0,0,0,24],R (M 66 2 1 2 false) 60 72718092406784 [0,0,3,15,6,24],R (M 68 2 1 2 false) 58 72706012811264 [0,0,0,15,9,24],R (M 72 2 1 2 false) 54 72577163788544 [0,9,6,0,9,24],R (M 80 2 1 2 false) 46 70515579425024 [0,9,7,8,0,24],R (M 96 2 2 1 false) 30 2345589014528 [0,9,3,12,0,0]] [(0,[516,901]),(1,[516,901]),(2,[516,901]),(3,[1028,300,1925]),(4,[1796,556,3205]),(5,[3844,1068,6789]),(6,[3202,6275,902]),(7,[1154,2179,390])] [] [(1,Cu 6 [260]),(2,Cu 6 [260]),(17,Cu 1 []),(18,Cu 25 [772,13095,13100]),(19,Cs [(132,Bp 4 0 [6786,14467,1926,17545]),(133,Bp 4 8 [2114,2118,11906,35971,902]),(148,Bp 1 0 [6274,6275])]),(20,Cs [(133,Bp 74 0 [516,260739,33158,321673])]),(21,Cs []),(22,Cu 60 [24580,64582,83018]),(33,Cu 85 [4612,24620]),(34,Cs [(131,Bp 55 0 [2052,5671,1926,185993]),(132,Bp 60 0 [6183,107650,61571,7814,184457]),(133,Bp 60 60 [9255,46174,199810,245891]),(147,Bp 165 0 [2564,16935,568457]),(148,Bp 60 0 [6183,184450,215171]),(163,Bp 165 0 [2564,16935,568457])]),(35,Cs [(132,Bp 60 0 [30731,6188,92289,215177]),(133,Bp 6 10 [570,2110,10369,25731,13961]),(148,Bp 60 0 [6188,30778,92289,215171])]),(36,Cu 4 [260,2571,1334,582,2650,5726,2658,1638,7297]),(37,Cu 120 [49924,2343,51500,30814]),(38,Cu 4 [2308,812]),(49,Cu 1 [1606,1666]),(50,Cs [(131,Bp 2 0 [4619,3202,6275,902,3209]),(132,Bp 2 0 [1035,3642,6274,6275,902,3209]),(133,Bp 2 0 [4619,9346,6275,902,3209]),(147,Bp 1 0 [523,3386,3970,1673]),(148,Bp 1 0 [3851,5506,1667]),(163,Bp 1 0 [1582,3970,3977])]),(51,Cu 420 [76804,1440011,19244,172866,30830,1877890]),(52,Cu 1260 [304644,4014091,17982,304706]),(53,Cu 75 [30468,129035,2855,30530]),(54,Cu 75 [42756,18443,5927,42818]),(65,Cu 60 [18476,61510,123010]),(66,Cs [(131,Bp 60 0 [92171,12332,153729,61577]),(132,Bp 1 0 [1547,3713,1161]),(133,Bp 136 80 [5159,53804,244353,608387,40838]),(147,Bp 60 0 [12332,92218,153729,61577]),(148,Bp 1 0 [1291,306,3713,1161]),(163,Bp 60 0 [12332,92206,153729,61577])]),(67,Cu 120 [15364,184331,3879,32300,61486,192129]),(68,Cu 365 [92164,197131,23079,205868,186926]),(69,Cu 420 [184324,184364]),(70,Cu 4 [2308,812]),(83,Cs [(132,Bp 1 0 [6274,6281]),(133,Bp 1260 0 [860204,1433670,1433678,1433694,1433710,12042370,5447811,860294]),(148,Bp 1 0 [6274,6275])]),(84,Cs [(133,Bp 1 0 [6274,6281])]),(85,Cs []),(86,Cu 1 [1598,1618,1634,1646,1654,1662,6274]),(87,Cu 1 [1598,1618,1634,1646,1654,1662]),(88,Cu 60 [36868,36946,36962,36974,36982])])
set_option maxRecDepth 4096 in
private noncomputable def p144_m5 : TCMC := Ms (Bl 24 [R (M 1 1 1 3 false) 62 53954186715392 [0,18,16,6,8,24],R (M 3 2 0 2 false) 60 72718092406784 [0,0,5,5,14,24],R (M 3 2 1 1 false) 60 72713796321280 [0,0,0,0,0,24],R (M 5 2 0 2 false) 58 72706012811264 [0,5,0,14,5,24],R (M 5 2 1 1 false) 58 72705743257600 [0,0,0,0,0,24],R (M 6 2 0 2 false) 56 91534344126464 [0,0,0,20,4,24],R (M 9 2 0 2 false) 54 72577163788544 [0,5,5,0,14,24],R (M 9 2 1 1 false) 54 72576894238720 [0,0,0,0,0,24],R (M 10 2 0 2 false) 52 91276646088704 [0,0,8,0,16,24],R (M 12 2 0 2 false) 50 91260539961344 [0,8,0,0,16,24],R (M 17 2 0 2 false) 46 70515579425024 [0,5,5,14,0,24],R (M 17 2 1 1 false) 46 70515309936640 [0,0,0,0,0,24],R (M 18 2 0 2 false) 44 88184269574144 [0,0,10,14,0,24],R (M 20 2 0 2 false) 42 88168163446784 [0,10,0,14,0,24],R (M 24 2 0 2 false) 38 87974889914624 [0,21,3,0,0,24],R (M 32 1 1 3 false) 30 2350420992256 [0,22,19,15,16,0],R (M 32 1 1 2 true) 30 3518652027136 [0,21,0,14,13,0],R (M 33 2 1 1 false) 30 2345589014528 [0,10,5,9,0,0],R (M 34 2 1 1 false) 28 3517578215424 [0,0,0,8,16,0],R (M 36 2 1 1 false) 26 3505498619904 [0,19,0,0,5,0],R (M 40 2 1 1 false) 22 3312225091584 [0,18,5,0,1,0],R (M 48 2 1 1 false) 14 219848638464 [0,5,19,0,0,0],R (M 65 2 1 2 false) 62 53949622194432 [0,5,8,5,7,24],R (M 65 2 2 1 false) 62 53949352640512 [0,0,0,0,0,24],R (M 66 2 1 2 false) 60 72718092406784 [0,0,5,14,5,24],R (M 68 2 1 2 false) 58 72706012811264 [0,0,0,10,14,24],R (M 72 2 1 2 false) 54 72577163788544 [0,0,10,0,14,24],R (M 80 2 1 2 false) 46 70515579425024 [0,5,10,9,0,24],R (M 96 2 2 1 false) 30 2345589014528 [0,0,5,9,10,0]] [(0,[516,901]),(1,[516,901]),(2,[516,901]),(3,[1028,300,1925]),(4,[1796,556,3205]),(5,[3844,1068,6789]),(6,[3202,6275,902]),(7,[1154,2179,390])] [(1413,[386,387,394]),(1428,[386,387,394])] [(17,Cu 1 []),(18,Cu 200 [21508,90407,26412]),(19,Cs [(132,Bp 4 0 [295,2690,18569]),(133,Bp 1260 175 [125479,4014202,6388610,2016131]),(148,Bp 4 0 [295,2690,18563])]),(20,Cs [(133,Bp 420 0 [9255,384066,252006,123011,15494,1622153])]),(21,Cu 17 [6148,19266,2630,20566]),(22,Cu 93 [54788,1831,61762]),(33,Cu 1 [556]),(34,Cs [(131,Bp 1 0 [4233]),(132,Bp 2 0 [642,6275,902,5257]),(133,Bp 2 3 [1890,4994,7811,2697]),(147,Bp 1 0 [4233]),(148,Bp 1 0 [4226,4233]),(163,Bp 1 0 [4233])]),(35,Cu 4 [807,11334,5210,16002]),(36,Cu 92 [10756,15655,29762,160326,42586,77414]),(37,Cu 16 [6660,6439,5734]),(38,Cu 60 [34820,12071]),(49,Cu 1 [269,1350,1410]),(50,Cs [(131,Bp 73 0 [2052,3367,556,245385]),(132,Bp 60 0 [3111,153730,215177]),(133,Bp 1 4 [2164,4738,10883]),(147,Bp 73 0 [2052,3367,556,245385]),(148,Bp 60 0 [3111,153730,215177]),(163,Bp 73 0 [2052,3367,556,245385])]),(51,Cs [(132,Bp 285 0 [35844,7463,9004,734857]),(133,Bp 60 0 [3111,215177]),(148,Bp 285 0 [35844,7463,9004,734851])]),(52,Cu 4 [260,518,5643,2074,574,4462,5490]),(53,Cu 169 [64772,87558,779,48403,65346]),(54,Cu 4 [2308,531]),(65,Cs [(130,Bp 420 0 [20484,675977]),(131,Bp 1 0 [2185]),(132,Bp 4 0 [5762,2179,390,7305]),(133,Bp 60 96 [14636,23170,245891]),(146,Bp 420 0 [20484,675977]),(147,Bp 1 0 [2185]),(148,Bp 1 0 [2178,2179]),(162,Bp 420 0 [20484,675977]),(163,Bp 1 0 [2185]),(178,Bp 420 0 [20484,675977])]),(66,Cs [(131,Bp 365 0 [5124,36391,1324,1267337]),(132,Bp 60 0 [6183,184450,215177]),(133,Bp 1 4 [2172,4738,10371,649]),(147,Bp 365 0 [5124,36391,1324,1267337]),(148,Bp 60 0 [6183,184450,215171]),(163,Bp 365 0 [5124,36391,1324,1267337])]),(67,Cs [(132,Bp 420 0 [40964,10279,41018,174146,1177737]),(133,Bp 1 0 [578,642,3721]),(148,Bp 420 0 [40964,10279,41018,174146,1177731])]),(68,Cu 1 [1547,1055,1142,1658]),(69,Cu 79 [37892,17931,9511,2626]),(70,Cu 6 [3588]),(83,Cs [(132,Bp 1 0 [4220,4226,8323,1158,2185])]),(84,Cs []),(85,Cs []),(86,Cs []),(87,Cu 1 [1598,1618,1634,1646,1654,1662]),(88,Cu 60 [36868,36946,36962,36974,36982])])
set_option maxRecDepth 4096 in
private noncomputable def p144_m6 : TCMC := Ms (Bl 60 [R (M 1 1 1 3 false) 62 53954186715392 [0,55,28,20,18,59],R (M 1 1 1 2 true) 62 72714602746112 [0,13,12,45,50,0],R (M 3 2 0 2 false) 60 72718092406784 [0,0,16,22,23,60],R (M 3 2 1 1 false) 60 72713796321280 [0,0,0,0,0,60],R (M 5 2 0 2 false) 58 72706012811264 [0,13,0,25,23,60],R (M 5 2 1 1 false) 58 72705743257600 [0,0,0,0,0,60],R (M 6 2 0 2 false) 56 91534344126464 [0,0,0,26,34,60],R (M 9 2 0 2 false) 54 72577163788544 [0,2,36,0,23,60],R (M 9 2 1 1 false) 54 72576894238720 [0,0,0,0,0,60],R (M 10 2 0 2 false) 52 91276646088704 [0,0,57,0,3,60],R (M 12 2 0 2 false) 50 91260539961344 [0,55,0,0,5,60],R (M 17 2 0 2 false) 46 70515579425024 [0,0,36,25,0,60],R (M 17 2 1 1 false) 46 70515309936640 [0,0,0,0,0,60],R (M 18 2 0 2 false) 44 88184269574144 [0,0,57,3,0,60],R (M 20 2 0 2 false) 42 88168163446784 [0,30,0,30,0,60],R (M 24 2 0 2 false) 38 87974889914624 [0,24,36,0,0,60],R (M 33 2 1 1 false) 30 2345589014528 [0,23,16,6,15,0],R (M 34 2 1 1 false) 28 3517578215424 [0,0,21,30,9,0],R (M 36 2 1 1 false) 26 3505498619904 [0,38,0,6,16,0],R (M 40 2 1 1 false) 22 3312225091584 [0,35,16,0,9,0],R (M 48 2 1 1 false) 14 219848638464 [0,38,16,6,0,0],R (M 65 2 1 2 false) 62 53949622194432 [0,13,15,15,17,60],R (M 65 2 2 1 false) 62 53949352640512 [0,0,0,0,0,60],R (M 66 2 1 2 false) 60 72718092406784 [0,0,16,24,20,60],R (M 68 2 1 2 false) 58 72706012811264 [0,39,0,8,13,60],R (M 72 2 1 2 false) 54 72577163788544 [0,13,32,0,16,60],R (M 80 2 1 2 false) 46 70515579425024 [0,24,12,24,0,60],R (M 96 2 2 1 false) 30 2345589014528 [0,17,16,16,11,0]] [(0,[516,901]),(1,[516,901]),(2,[516,901]),(3,[1028,300,1925]),(4,[1796,556,3205]),(5,[3844,1068,6789]),(6,[3202,6275,902]),(7,[1154,2179,390])] [] [(17,Cu 1 []),(18,Cu 60 [18436,56103,17708]),(19,Cs [(132,Bp 1 0 [8323,1158,10121]),(133,Bp 1 4 [1098,9090,18307]),(148,Bp 1 0 [10370,14217])]),(20,Cs [(133,Bp 1 0 [4218,9090,10115])]),(21,Cu 4 [260,7179,6986,3918,8786,23126,11638]),(22,Cu 1 [1284,574,834,2678]),(33,Cu 2 [260,1580]),(34,Cs [(131,Bp 6 0 [516,51337]),(132,Bp 1 0 [6274,9353]),(133,Bp 6 56 [22616,6242,65666,143491,6281]),(147,Bp 6 0 [516,51337]),(148,Bp 1 0 [6274,9347]),(163,Bp 6 0 [516,51331])]),(35,Cs [(132,Bp 420 0 [138244,291846,2473097]),(133,Bp 420 0 [20484,409606,1182818,2114697]),(148,Bp 420 0 [138244,2764937])]),(36,Cu 13 [2564,29190,37899,32062,32098,38246]),(37,Cu 420 [340996,1142790,301075,1053758]),(38,Cu 167 [194308,218643,7998]),(49,Cs [(130,Bp 420 0 [51204,1689737]),(131,Bp 1 0 [5257]),(132,Bp 4 0 [7810,10371,1414,15497]),(133,Bp 6 22 [2348,2638,2650,53891]),(146,Bp 420 0 [51204,1689737]),(147,Bp 1 0 [5257]),(148,Bp 1 0 [5250,5257]),(162,Bp 420 0 [51204,1689737]),(163,Bp 1 0 [5251]),(178,Bp 420 0 [51204,1689737])]),(50,Cs [(131,Bp 420 0 [76804,2073729,2073737]),(132,Bp 1 0 [5249,6537]),(133,Bp 6 46 [574,21620,7297,117891,3209]),(147,Bp 420 0 [76804,2073729,2073737]),(148,Bp 1 0 [5249,6531]),(163,Bp 420 0 [76804,2073729,2073731])]),(51,Cs [(132,Bp 2 0 [772,6273,10121]),(133,Bp 86 0 [15364,3879,315009,537737]),(148,Bp 2 0 [772,6273,10121])]),(52,Cu 86 [76804,19239,46194,253569]),(53,Cu 1 [1284]),(54,Cu 1 [1284]),(65,Cs [(130,Bp 94 0 [13572,812,311177]),(131,Bp 176 0 [11780,5510,726665]),(132,Bp 4 0 [9858,2179,390,17545]),(133,Bp 60 216 [37676,7810,553091]),(146,Bp 94 0 [13572,812,311177]),(147,Bp 11 0 [516,46217]),(148,Bp 1 0 [3202,4745]),(162,Bp 94 0 [13572,812,311177]),(163,Bp 11 0 [516,46211]),(178,Bp 94 0 [13572,812,311177])]),(66,Cs [(131,Bp 420 0 [73732,2829441,1883273]),(132,Bp 1 0 [7041,6025]),(133,Bp 6 32 [4693,7292,25217,82051,10889]),(147,Bp 420 0 [73732,2829441,1883273]),(148,Bp 1 0 [7041,6019]),(163,Bp 420 0 [73732,2829441,1883267])]),(67,Cu 1 [1547,1386,3190,2938,5761]),(68,Cu 6 [4356,366,17274,20353]),(69,Cu 51 [64004,76929]),(70,Cu 1 [1540]),(83,Cs [(132,Bp 4 0 [300,60034,60553]),(133,Bp 6 0 [31322,61032,90754,118915,14982]),(148,Bp 4 0 [300,60034,60553])]),(84,Cs [(133,Bp 1 0 [15490,15491])]),(85,Cs []),(86,Cu 1 [3902,3922,3938,3950,3958,3966,15490]),(87,Cu 1 [3902,3922,3938,3950,3958,3966]),(88,Cu 1 [1540,1618,1634,1646,1654])])
private noncomputable def p144_m7 : TCMC := Ms (Bn)
private noncomputable def p144_m8 : TCMC := Ms (Bl 60 [R (M 3 2 0 2 false) 60 72718092406784 [0,0,27,23,21,50],R (M 3 2 1 1 false) 60 72713796321280 [0,0,0,23,13,24],R (M 5 2 0 2 false) 58 72706012811264 [0,30,0,23,17,50],R (M 5 2 1 1 false) 58 72705743257600 [0,6,0,13,17,24],R (M 6 2 0 2 false) 56 91534344126464 [0,0,0,30,30,60],R (M 6 2 0 1 true) 56 110226040684544 [0,0,0,60,0,0],R (M 9 2 0 2 false) 54 72577163788544 [0,30,23,0,17,50],R (M 9 2 1 1 false) 54 72576894238720 [0,23,23,0,14,0],R (M 10 2 0 2 false) 52 91276646088704 [0,0,30,0,30,60],R (M 10 2 0 1 true) 52 109968342646784 [0,0,0,0,60,0],R (M 12 2 0 2 false) 50 91260539961344 [0,30,0,0,30,60],R (M 12 2 0 1 true) 50 109952236519424 [0,0,0,0,0,60],R (M 17 2 0 2 false) 46 70515579425024 [0,24,23,23,0,50],R (M 17 2 1 1 false) 46 70515309936640 [0,18,19,23,0,0],R (M 18 2 0 2 false) 44 88184269574144 [0,0,30,30,0,60],R (M 18 2 0 1 true) 44 105845174042624 [0,0,0,0,0,60],R (M 20 2 0 2 false) 42 88168163446784 [0,30,0,30,0,60],R (M 20 2 0 1 true) 42 105829067915264 [0,0,0,0,0,60],R (M 24 2 0 2 false) 38 87974889914624 [0,30,30,0,0,60],R (M 24 2 0 1 true) 38 105571369877504 [0,0,0,0,0,60],R (M 33 2 1 1 false) 30 2345589014528 [0,23,23,0,14,0],R (M 34 2 1 1 false) 28 3517578215424 [0,0,24,9,27,0],R (M 36 2 1 1 false) 26 3505498619904 [0,23,0,10,27,0],R (M 40 2 1 1 false) 22 3312225091584 [0,9,24,0,27,0],R (M 48 2 1 1 false) 14 219848638464 [0,18,16,27,0,0],R (M 65 2 1 2 false) 62 53949622194432 [0,24,23,23,18,32],R (M 65 2 2 1 false) 62 53949352640512 [0,0,20,20,16,4],R (M 66 2 1 2 false) 60 72718092406784 [0,0,27,27,24,42],R (M 68 2 1 2 false) 58 72706012811264 [0,30,0,27,21,42],R (M 72 2 1 2 false) 54 72577163788544 [0,30,27,0,21,42],R (M 80 2 1 2 false) 46 70515579425024 [0,24,27,27,0,42],R (M 96 2 2 1 false) 30 2345589014528 [0,23,23,0,14,0]] [] [] [(17,Cu 1 []),(18,Cu 23 [516,1324,100934,842,30286,850]),(19,Cu 1 [1030,267,4112,1086,1614,850,342,2434]),(20,Cu 17 [16900,3116]),(21,Cu 2 [2308]),(22,Cu 2 [2308]),(33,Cu 1 [1580]),(34,Cu 6 [300,5182,35398,5250]),(35,Cu 1 [262,523,5397,318,866,614,1154]),(36,Cu 1 [1028]),(37,Cu 1 [1028]),(38,Cu 1 [1028]),(49,Cu 1 [1580]),(50,Cu 6 [300,5182,35438,5250]),(51,Cu 11 [1796,11275,45594,6722,6766]),(52,Cu 29 [24580,300,27446,1090,220545]),(53,Cu 39 [33284,45592,36662,114049]),(54,Cu 1 [1028,1816]),(65,Cu 12 [1028,12076]),(66,Cu 6 [300,5182,3150,9310,9322,13942,5250]),(67,Cu 120 [78340,167435,4639,812,109122,13942]),(68,Cu 120 [81924,72467,71742,256066,570497]),(69,Cu 39 [26628,69651,23358,83266,1153]),(70,Cu 1 [1028,1811]),(83,Cu 12 [7172,12076]),(84,Cu 1 [6662,4670,2130,2146,2158,2166,15490]),(85,Cu 420 [368644,2426886,215084,1075262,3870850]),(86,Cu 1 [1284,2566,1854,834]),(87,Cu 11 [19204,15426]),(88,Cu 1 [2052])])
private noncomputable def p144_m9 : TCMC := Ms (Bl 60 [R (M 3 2 0 2 false) 60 72718092406784 [0,0,36,24,15,45],R (M 3 2 0 1 true) 60 91478508437504 [0,0,36,6,0,18],R (M 3 2 1 1 false) 60 72713796321280 [0,0,0,24,15,21],R (M 5 2 0 2 false) 58 72706012811264 [0,27,0,24,24,45],R (M 5 2 0 1 true) 58 91466428841984 [0,18,0,0,42,0],R (M 5 2 1 1 false) 58 72705743257600 [0,15,0,24,0,21],R (M 9 2 0 2 false) 54 72577163788544 [0,27,24,0,24,45],R (M 9 2 0 1 true) 54 91273155313664 [0,27,24,0,0,9],R (M 9 2 1 1 false) 54 72576894238720 [0,15,0,0,24,21],R (M 17 2 0 2 false) 46 70515579425024 [0,27,24,24,0,45],R (M 17 2 0 1 true) 46 88180778860544 [0,27,15,0,0,18],R (M 17 2 1 1 false) 46 70515309936640 [0,0,15,24,0,21],R (M 33 2 1 1 false) 30 2345589014528 [0,27,24,0,9,0],R (M 34 2 1 1 false) 28 3517578215424 [0,0,9,30,21,0],R (M 36 2 1 1 false) 26 3505498619904 [0,0,0,30,30,0],R (M 40 2 1 1 false) 22 3312225091584 [0,18,12,0,30,0],R (M 48 2 1 1 false) 14 219848638464 [0,18,12,30,0,0],R (M 65 2 1 2 false) 62 53949622194432 [0,25,24,19,24,28],R (M 65 2 2 1 false) 62 53949352640512 [0,0,24,19,18,0],R (M 66 2 1 2 false) 60 72718092406784 [0,0,36,24,15,45],R (M 68 2 1 2 false) 58 72706012811264 [0,27,0,24,24,45],R (M 72 2 1 2 false) 54 72577163788544 [0,27,24,0,24,45],R (M 80 2 1 2 false) 46 70515579425024 [0,27,24,24,0,45],R (M 96 2 2 1 false) 30 2345589014528 [0,27,24,0,9,0]] [] [] [(17,Cu 1 []),(18,Cu 2 [295,5190,2638,5226,5250]),(19,Cu 1 [2374,2378,2382,2386]),(20,Cu 24 [23556,5927,300]),(21,Cu 2 [2308]),(22,Cu 2 [2308]),(33,Cu 1 [1580]),(34,Cu 1 [6214]),(35,Cu 1 [3162,3166,3170]),(36,Cu 31 [23556,17939,5932,2138,2142,21610]),(37,Cu 17 [21508,1580]),(38,Cu 4 [5380]),(49,Cu 1260 [89604,1397804]),(50,Cu 1 [6254]),(51,Cu 50 [4612,59403,215578,4391,59506]),(52,Cu 17 [16900,3111]),(53,Cu 2 [2308]),(54,Cu 2 [2308]),(65,Cu 1 [1580]),(66,Cu 1 [2382,3958]),(67,Cu 1 [3871,1602,2382,4737]),(68,Cu 23 [20996,7463,79489]),(69,Cu 6 [7172,1816]),(70,Cu 4 [5380]),(83,Cu 12 [7940,7724]),(84,Cu 2 [12294,300,11326,3666,3682,3694,3702,23170]),(85,Cu 1 [772,5382,1580,6274]),(86,Cu 17 [25348,4652]),(87,Cu 2 [3332]),(88,Cu 2 [3332])])
private noncomputable def p144_m10 : TCMC := Ms (Bl 60 [R (M 3 2 1 1 false) 60 72713796321280 [0,0,0,16,16,28],R (M 5 2 1 1 false) 58 72705743257600 [0,17,0,0,16,27],R (M 9 2 1 1 false) 54 72576894238720 [0,0,24,0,16,21],R (M 17 2 1 1 false) 46 70515309936640 [0,17,24,16,0,3],R (M 33 2 1 1 false) 30 2345589014528 [0,17,24,4,16,0],R (M 34 2 1 1 false) 28 3517578215424 [0,0,24,21,16,0],R (M 36 2 1 1 false) 26 3505498619904 [0,35,0,9,16,0],R (M 40 2 1 1 false) 22 3312225091584 [0,21,24,0,16,0],R (M 48 2 1 1 false) 14 219848638464 [0,35,24,1,0,0],R (M 65 2 1 2 false) 62 53949622194432 [0,17,24,19,16,45],R (M 65 2 1 1 true) 62 72714333192192 [0,17,0,0,0,43],R (M 65 2 2 1 false) 62 53949352640512 [0,0,0,2,13,45],R (M 66 2 1 2 false) 60 72718092406784 [0,0,24,23,16,58],R (M 66 2 1 1 true) 60 91478508437504 [0,0,0,0,60,0],R (M 68 2 1 2 false) 58 72706012811264 [0,35,0,23,16,46],R (M 68 2 1 1 true) 58 91466428841984 [0,0,0,60,0,0],R (M 72 2 1 2 false) 54 72577163788544 [0,35,24,0,16,45],R (M 72 2 1 1 true) 54 91273155313664 [0,0,0,0,60,0],R (M 80 2 1 2 false) 46 70515579425024 [0,35,24,23,0,38],R (M 80 2 1 1 true) 46 88180778860544 [0,24,36,0,0,0],R (M 96 2 2 1 false) 30 2345589014528 [0,17,24,19,0,0]] [] [] [(17,Cu 1 []),(18,Cu 22 [7172,1836,45642]),(19,Cu 11 [1796,35344,50734]),(20,Cu 60 [39940,64551,64556]),(21,Cu 1 [1284]),(22,Cu 1 [1284]),(33,Cu 1 [1580]),(34,Cu 1 [6214]),(35,Cu 1 [6165,3201]),(36,Cu 2 [1796,1580]),(37,Cu 17 [21508,1580]),(38,Cu 4 [5380]),(49,Cu 24 [1796,26156]),(50,Cu 420 [46084,314924,506970,890990]),(51,Cu 44 [9732,112154,8492,56374,405633]),(52,Cu 420 [245764,875564,537654,691329]),(53,Cu 2 [1796,4652]),(54,Cu 17 [21508,27692]),(65,Cu 60 [7172,48940]),(66,Cu 11 [2052,30751]),(67,Cu 11 [6148,2079,124033]),(68,Cu 420 [245764,1054764,512129]),(69,Cu 2 [1796,4652]),(70,Cu 17 [21508,27692]),(83,Cu 2 [772,4652]),(84,Cu 100 [26372,6419,192044,20334,486518]),(85,Cu 100 [87812,6419,192044,76662]),(86,Cu 1 [1284,1580]),(87,Cu 60 [99332,48940]),(88,Cu 17 [34308,3116])])
private noncomputable def p144_m11 : TCMC := Ms (Bl 24 [R (M 3 2 1 1 false) 60 72713796321280 [0,0,7,7,8,2],R (M 5 2 1 1 false) 58 72705743257600 [0,8,0,7,7,2],R (M 9 2 1 1 false) 54 72576894238720 [0,8,8,0,6,2],R (M 17 2 1 1 false) 46 70515309936640 [0,8,7,7,0,2],R (M 33 2 1 1 false) 30 2345589014528 [0,8,1,7,8,0],R (M 34 2 1 1 false) 28 3517578215424 [0,0,8,8,8,0],R (M 36 2 1 1 false) 26 3505498619904 [0,8,0,8,8,0],R (M 40 2 1 1 false) 22 3312225091584 [0,8,8,0,8,0],R (M 48 2 1 1 false) 14 219848638464 [0,8,8,8,0,0],R (M 65 2 2 1 false) 62 53949352640512 [0,4,6,6,7,1],R (M 96 2 2 1 false) 30 2345589014528 [0,4,6,7,7,0]] [] [] [(17,Cu 1 [300]),(18,Cu 1 [1040,1110]),(19,Cu 6 [1796]),(20,Cu 4 [1284]),(21,Cu 4 [1284]),(22,Cu 4 [1284]),(33,Cu 60 [3076,18476]),(34,Cu 1 [1045,326,350,610]),(35,Cu 6 [1796]),(36,Cu 4 [1284]),(37,Cu 4 [1284]),(38,Cu 4 [1284]),(49,Cu 60 [3076,18476]),(50,Cu 1 [1050,330,346,362,366]),(51,Cu 6 [1796]),(52,Cu 4 [1284]),(53,Cu 4 [1284]),(54,Cu 4 [1284]),(65,Cu 1 [556]),(66,Cu 1 [1055,350,618,378]),(67,Cu 6 [1796]),(68,Cu 4 [1284]),(69,Cu 4 [1284]),(70,Cu 4 [1284]),(83,Cu 4 [260]),(84,Cu 2 [260]),(85,Cu 2 [260]),(86,Cu 2 [260]),(87,Cu 2 [260]),(88,Cu 2 [260])])
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private theorem rfl_p144 : cPr 7 0 13 3 (fun i => match i with | 0 => 3 | 1 => 2 | 2 => 2 | 3 => 2 | 4 => 2 | 5 => 1 | _ => 1) (fun i => match i with | 0 => 10 | 1 => 6 | 2 => 6 | 3 => 6 | 4 => 6 | 5 => 4 | _ => 4) (fun i => match i with | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 1 | _ => 1) p144_b0 [p144_m0,p144_m1,p144_m2,p144_m3,p144_m4,p144_m5,p144_m6,p144_m7,p144_m8,p144_m9,p144_m10,p144_m11] = true := Eq.refl true
private noncomputable def p155_b0 : List (ℕ × ℕ) := [(13,0),(42,0),(12,0),(78,42),(156,96),(12,0),(4,0),(15,0),(10,0),(3,0),(9,0),(13,9),(9,0),(0,0),(45,11),(7,0),(13,7),(3,0),(4,0),(35,11),(6,0),(13,6),(6,0),(0,0),(30,12),(6,0),(13,6),(6,0),(0,0),(30,12),(6,0),(13,6),(6,0),(0,0),(30,12),(4,0),(13,4),(0,0),(4,0),(20,9),(4,0),(13,4),(0,0),(4,0),(20,9),(6,0),(19,16),(9,3),(7,3),(6,0),(19,15),(9,2),(6,2),(6,0),(19,15),(9,2),(6,2),(6,0),(19,15),(9,2),(6,2),(3,0),(16,13),(9,1),(4,1),(3,0),(16,13),(9,1),(4,1),(4,0),(17,13),(7,2),(6,2),(4,0),(17,13),(7,2),(6,2),(4,0),(17,13),(7,2),(6,2),(2,0),(15,11),(7,1),(4,1),(2,0),(15,11),(7,1),(4,1),(4,0),(17,12),(6,2),(6,2),(4,0),(17,12),(6,2),(6,2),(2,0),(15,10),(6,2),(4,2),(2,0),(15,10),(6,2),(4,2),(4,0),(17,12),(6,2),(6,2),(2,0),(15,10),(6,2),(4,2),(2,0),(15,10),(6,2),(4,2),(2,0),(15,10),(6,2),(4,2),(2,0),(15,10),(6,2),(4,2),(1,0),(14,8),(4,1),(4,1)]
private noncomputable def p155_m0 : TCMC := Ms (Bl 24 [R (M 0 0 0 5 true) 63 72792234275344 [24,24,24,24,0,24],R (M 1 1 0 4 false) 62 54027470708992 [0,24,12,24,12,24],R (M 2 1 0 4 false) 61 55198956593408 [0,0,24,24,24,24],R (M 2 1 1 3 false) 61 72718110302464 [0,0,8,20,20,24],R (M 3 2 0 2 false) 60 55125906362368 [0,0,0,8,16,24],R (M 3 2 1 1 false) 60 72713796321280 [0,0,0,0,0,24],R (M 4 1 0 4 false) 59 72774768074768 [0,24,0,24,24,24],R (M 5 2 0 2 false) 58 72706012811264 [0,0,0,8,16,24],R (M 6 2 0 2 false) 57 73873455386624 [0,0,0,16,8,24],R (M 6 2 1 1 false) 57 91465640312832 [0,0,0,0,0,24],R (M 8 1 0 4 false) 55 72581494538768 [0,24,24,0,24,24],R (M 9 2 0 2 false) 54 72577163788544 [0,0,8,0,16,24],R (M 10 2 0 2 false) 53 73680181854464 [0,0,24,0,0,24],R (M 10 2 1 1 false) 53 91272366784512 [0,0,0,0,0,24],R (M 12 2 0 2 false) 51 91260019867664 [0,0,0,0,24,24],R (M 16 1 0 4 false) 47 70519910052368 [0,24,24,24,0,24],R (M 17 2 0 2 false) 46 70515579425024 [0,8,0,16,0,24],R (M 18 2 0 2 false) 45 70587805339904 [0,0,24,0,0,24],R (M 18 2 1 1 false) 45 88179990331392 [0,0,0,0,0,24],R (M 20 2 0 2 false) 43 88167643353104 [0,8,0,16,0,24],R (M 24 2 0 2 false) 39 87974369820944 [0,0,24,0,0,24],R (M 32 1 1 3 false) 31 2345605931536 [0,9,24,20,20,0],R (M 33 2 1 1 false) 30 2345589014528 [0,3,7,12,2,0],R (M 34 2 1 1 false) 29 3517594992640 [0,0,12,12,0,0],R (M 36 2 1 1 false) 27 3505246961664 [0,1,0,12,11,0],R (M 40 2 1 1 false) 23 3311973433344 [0,1,0,0,23,0],R (M 48 2 1 1 false) 15 219596980224 [0,0,24,0,0,0],R (M 64 1 1 4 false) 63 53953936175632 [1,24,24,12,12,24],R (M 65 2 1 2 false) 62 53949622194432 [0,17,0,6,1,24],R (M 66 2 1 2 false) 61 55121628172544 [0,0,1,12,12,24],R (M 66 2 2 1 false) 61 72713813098496 [0,0,0,0,0,24],R (M 68 2 1 2 false) 59 72705492717584 [0,0,0,12,12,24],R (M 72 2 1 2 false) 55 72576643694864 [0,0,12,0,12,24],R (M 80 2 1 2 false) 47 70515059331344 [0,0,14,10,0,24],R (M 96 2 2 1 false) 31 2345337356288 [0,0,12,2,10,0]] [(0,[516,901]),(1,[516,901]),(2,[516,901]),(3,[1028,300,1925]),(4,[1796,556,3205]),(5,[772,779,346,350,362,1669]),(6,[2178,2179,390]),(7,[6274,6275,902]),(8,[2178,2179,390])] [] [(1,Cu 6 [260]),(2,Cu 6 [260]),(17,Cu 1 []),(18,Cs [(147,Bp 1 0 [3956,2434,2441]),(148,Bp 1 1 [1070,586,3688,4226,2691]),(163,Bp 1 0 [3964,2434,2441])]),(19,Cu 4 [7214,838,842,846,15186,854,20610]),(20,Cs []),(33,Cu 1 []),(34,Cs [(147,Bp 1 0 [6274,6281]),(148,Bp 6 14 [15406,58498,43139]),(163,Bp 1 0 [6274,6281])]),(35,Cs [(148,Bp 1 0 [6274,6281])]),(36,Cs []),(37,Cu 11 [1540,43019,6214,4706,7782,12418]),(38,Cu 119 [49156,288779,12327,49218]),(49,Cu 1 [3176]),(50,Cs [(147,Bp 1 0 [6274,6281]),(148,Bp 1 2 [8322,8323]),(163,Bp 1 0 [6274,6281])]),(51,Cs [(148,Bp 1 2 [2178,5251,3209])]),(52,Cs []),(53,Cu 1 [1030,1086,1098,1114,1130,2162,1154]),(54,Cu 60 [36868]),(65,Cs [(146,Bp 1 0 [3209]),(147,Bp 1 0 [3202,3209]),(148,Bp 19 30 [3116,9298,89218,76931,3209]),(162,Bp 1 0 [3209]),(163,Bp 1 0 [3202,3209]),(178,Bp 1 0 [3203])]),(66,Cs [(147,Bp 1 0 [6274,6281]),(148,Bp 1 2 [8322,8323]),(163,Bp 1 0 [6274,6281])]),(67,Cs [(148,Bp 1 0 [318,1858,4226,4233])]),(68,Cu 1 [2059,799,374,3194,5762]),(69,Cu 4 [260,8203,1567,886,12154]),(70,Cu 50 [20996,6667,10525,2087,53826,36986]),(83,Cs [(148,Bp 1 0 [6274,6281])]),(84,Cs []),(85,Cs []),(86,Cs []),(87,Cu 420 [184324,368702,184402,368738,368750,368758,184446,1474690]),(88,Cu 127 [82948,6163,6188,58430,58466,58478,58486])])
private noncomputable def p155_m1 : TCMC := Ms (Bn)
set_option maxRecDepth 4096 in
private noncomputable def p155_m2 : TCMC := Ms (Bl 60 [R (M 1 1 0 4 false) 62 54027470708992 [0,60,60,48,12,60],R (M 2 1 0 4 false) 61 55198956593408 [18,0,60,54,48,60],R (M 2 1 0 3 true) 61 73890653151488 [12,0,60,51,57,0],R (M 2 1 1 3 false) 61 72718110302464 [0,0,37,41,42,60],R (M 3 2 0 2 false) 60 55125906362368 [0,0,31,33,26,31],R (M 3 2 1 1 false) 60 72713796321280 [0,0,3,0,1,56],R (M 4 1 0 4 false) 59 72774768074768 [18,60,0,54,48,60],R (M 4 1 0 3 true) 59 91466464632848 [0,40,0,24,57,60],R (M 5 2 0 2 false) 58 72706012811264 [0,16,0,33,11,60],R (M 6 2 0 2 false) 57 73873455386624 [4,0,0,37,36,43],R (M 6 2 1 1 false) 56 91465623535616 [0,0,0,0,0,60],R (M 8 1 0 4 false) 55 72581494538768 [12,60,60,0,48,60],R (M 8 1 0 3 true) 55 91273191096848 [0,40,23,0,57,60],R (M 9 2 0 2 false) 54 72577163788544 [0,19,20,0,21,60],R (M 10 2 0 2 false) 53 73680181854464 [0,0,48,0,35,37],R (M 10 2 1 1 false) 52 91272350007296 [0,0,0,0,0,60],R (M 12 2 0 2 false) 51 91260019867664 [4,21,0,0,35,60],R (M 16 1 0 4 false) 47 70519910052368 [12,60,60,48,0,60],R (M 16 1 0 3 true) 47 88180814520848 [6,40,23,51,0,60],R (M 17 2 0 2 false) 46 70515579425024 [0,12,20,28,0,60],R (M 18 2 0 2 false) 45 70587805339904 [0,0,48,12,0,60],R (M 18 2 1 1 false) 44 88179973554176 [0,0,0,0,0,60],R (M 20 2 0 2 false) 43 88167643353104 [4,19,0,37,0,60],R (M 24 2 0 2 false) 39 87974369820944 [0,12,48,0,0,60],R (M 32 1 1 3 false) 31 2345605931536 [12,40,39,43,46,0],R (M 33 2 1 1 false) 30 2345589014528 [0,8,17,13,23,0],R (M 34 2 1 1 false) 28 3517578215424 [0,0,25,5,30,0],R (M 36 2 1 1 false) 26 3505230184448 [0,8,0,29,23,0],R (M 40 2 1 1 false) 22 3311956656128 [0,8,38,0,14,0],R (M 48 2 1 1 false) 14 219580203008 [0,8,38,14,0,0],R (M 64 1 1 4 false) 63 53953936175632 [29,48,46,29,28,60],R (M 65 2 1 2 false) 62 53949622194432 [0,16,12,15,19,59],R (M 66 2 1 2 false) 60 55125906362368 [0,0,14,25,22,59],R (M 66 2 2 1 false) 60 72713796321280 [0,0,0,0,0,60],R (M 68 2 1 2 false) 58 72705744375808 [0,10,0,26,24,60],R (M 72 2 1 2 false) 54 72576895353088 [0,16,20,0,24,60],R (M 80 2 1 2 false) 46 70515310989568 [0,14,20,26,0,60],R (M 96 2 2 1 false) 30 2345320579072 [0,0,17,20,23,0]] [(0,[516,901]),(1,[516,901]),(2,[516,901]),(3,[1028,300,1925]),(4,[1796,556,3205]),(5,[772,779,346,350,362,1669]),(6,[3202,6275,902]),(7,[1154,2179,390])] [] [(1,Cs [(130,Bp 60 0 [52268,21634,184457]),(131,Bp 60 0 [52268,21634,245891,30854,61577]),(132,Bp 120 201 [104492,59950,514691]),(146,Bp 60 0 [52268,21634,184457]),(147,Bp 1 0 [556,1908,3202,3209]),(148,Bp 120 201 [104492,59950,308866,514691]),(162,Bp 60 0 [52268,21634,184457]),(163,Bp 1 0 [556,1896,3202,3203]),(178,Bp 60 0 [52268,21634,184457])]),(2,Cu 116 [38148,13067,73004,140094]),(17,Cu 1 []),(18,Cs [(131,Bp 60 0 [24620,360579,45190,434313]),(132,Bp 420 0 [13351,185388,1279022,215118,3952771,494214,764041]),(133,Bp 370 956 [104999,256556,1254958,4018307,196486]),(147,Bp 2 13 [3176,1148,25730,42115,902,1673]),(148,Bp 1 0 [8238,2164,6274,6275,4234]),(163,Bp 60 0 [24620,270466,270467,344201])]),(19,Cs [(132,Bp 1 2 [4142,2110,2114,2130,5251,2185]),(133,Bp 25 92 [5124,123950,24638,51282,227459]),(148,Bp 1 0 [774,6446,4158,4994,4233])]),(20,Cs [(133,Bp 60 222 [70660,61522,503939,30854])]),(33,Cu 163 [27652,76844]),(34,Cs [(131,Bp 60 0 [21548,254083,31878,472201]),(132,Bp 60 0 [21548,60034,583811,73094,307337]),(133,Bp 60 0 [21548,261190,106114,629891,73094]),(147,Bp 60 0 [21548,190510,190594,408713]),(148,Bp 2 3 [2164,1660,21634,32899,2182]),(163,Bp 60 0 [21548,190510,190594,408713])]),(35,Cs [(132,Bp 1 3 [4738,7811,10889]),(133,Bp 420 1880 [568326,25662,609346,4613250,7808131]),(148,Bp 1 3 [1030,9346,11395,6281])]),(36,Cs [(133,Bp 60 174 [3076,61446,61542,946307])]),(37,Cs []),(38,Cu 1 [1540]),(49,Cu 1 [556,4968]),(50,Cs [(131,Bp 6 15 [46723,1158,46729]),(132,Bp 34 119 [551,206466,351875,6022,226441]),(133,Bp 120 420 [12327,1187458,2043011,34694]),(147,Bp 60 216 [6183,3138,334978,553091,405641]),(148,Bp 60 216 [6183,3138,740482,958595]),(163,Bp 1 0 [6274,6275,6281])]),(51,Cs [(132,Bp 80 251 [25092,40971,41022,41026,385155,604297]),(133,Bp 82 342 [3332,3590,48958,35138,1363075]),(148,Bp 2 7 [1598,1602,1154,16515,15497])]),(52,Cs [(133,Bp 24 57 [16900,12342,24642,184451])]),(53,Cu 2 [2308,1542,1854,1346]),(54,Cu 2 [2820]),(65,Cs [(130,Bp 389 0 [4100,319532,3718,1168521]),(131,Bp 60 0 [49196,38530,178307,22406,95369]),(132,Bp 60 0 [49196,44614,6218,6234,38510,133762,133763,22406,44681]),(133,Bp 1260 2170 [1254444,806530,6630531,134534]),(146,Bp 211 0 [1028,173100,638089]),(147,Bp 1 2 [5224,3202,5251]),(148,Bp 1 2 [5224,3202,5251]),(162,Bp 211 0 [1028,173100,638089]),(163,Bp 60 0 [49196,172162,172163,12425]),(178,Bp 211 0 [1028,173100,638089])]),(66,Cs [(131,Bp 6 6 [3083,41091,3718,50313]),(132,Bp 2 2 [6786,23683,2438,12425]),(133,Bp 60 180 [61451,12327,511618,772739,34694,225929]),(147,Bp 2 1 [574,9794,11394,2179,13449]),(148,Bp 2 1 [574,9794,24706,15491]),(163,Bp 1 0 [574,5186,6274,643,6281])]),(67,Cs [(132,Bp 72 25 [6660,17470,349250,166017,477321]),(133,Bp 4 6 [1547,8770,8321,28291,1926,25225]),(148,Bp 1 0 [574,5186,2433,6793])]),(68,Cu 24 [9988,6150,22318,14650,16190,84546,22366,22378,2422,27002,55425]),(69,Cu 32 [38660,28994,51585]),(70,Cu 1 [1540]),(83,Cs [(132,Bp 4 0 [59010,2179,390,60553]),(133,Bp 4 29 [43644,61570,91267]),(148,Bp 1 0 [15490,15497])]),(84,Cs [(133,Bp 1 0 [15490,15491])]),(85,Cs []),(86,Cs []),(87,Cu 1 [516,3134,2642,3170,3182,3190,2686,4226]),(88,Cu 67 [115204,15404,115262,53858,53870,53878])])
set_option maxRecDepth 4096 in
private noncomputable def p155_m3 : TCMC := Ms (Bl 60 [R (M 1 1 0 4 false) 62 54027470708992 [0,60,59,46,15,60],R (M 1 1 0 3 true) 62 72719167267072 [0,60,53,0,7,60],R (M 2 1 1 3 false) 61 72718110302464 [4,0,46,41,34,55],R (M 3 2 0 2 false) 60 55125906362368 [0,0,8,36,34,42],R (M 3 2 1 1 false) 60 72713796321280 [0,0,7,3,13,38],R (M 5 2 0 2 false) 58 72706012811264 [0,22,0,22,33,43],R (M 6 2 0 2 false) 57 73873455386624 [0,0,0,34,44,42],R (M 6 2 1 1 false) 56 91465623535616 [0,0,0,0,0,60],R (M 9 2 0 2 false) 54 72577163788544 [0,22,26,0,29,43],R (M 10 2 0 2 false) 53 73680181854464 [4,0,33,0,41,42],R (M 10 2 1 1 false) 52 91272350007296 [0,0,0,0,0,60],R (M 12 2 0 2 false) 51 91260019867664 [4,12,0,0,44,60],R (M 17 2 0 2 false) 46 70515579425024 [0,32,9,36,0,43],R (M 18 2 0 2 false) 45 70587805339904 [4,0,33,44,0,39],R (M 18 2 1 1 false) 44 88179973554176 [0,0,0,0,0,60],R (M 20 2 0 2 false) 43 88167643353104 [4,12,0,44,0,60],R (M 24 2 0 2 false) 39 87974369820944 [4,23,33,0,0,60],R (M 32 1 1 3 false) 31 2345605931536 [21,39,40,41,39,0],R (M 33 2 1 1 false) 30 2345589014528 [0,15,18,3,25,0],R (M 34 2 1 1 false) 28 3517578215424 [0,0,7,41,13,0],R (M 36 2 1 1 false) 26 3505230184448 [0,15,0,33,13,0],R (M 40 2 1 1 false) 22 3311956656128 [0,15,20,0,25,0],R (M 48 2 1 1 false) 14 219580203008 [0,15,20,25,0,0],R (M 64 1 1 4 false) 63 53953936175632 [30,48,46,29,27,60],R (M 65 2 1 2 false) 62 53949622194432 [0,24,9,23,20,45],R (M 66 2 1 2 false) 60 55125906362368 [0,0,11,31,34,44],R (M 66 2 2 1 false) 60 72713796321280 [0,0,7,2,11,40],R (M 68 2 1 2 false) 58 72705744375808 [0,17,0,31,34,38],R (M 72 2 1 2 false) 54 72576895353088 [0,22,20,0,33,45],R (M 80 2 1 2 false) 46 70515310989568 [0,24,20,31,0,45],R (M 96 2 2 1 false) 30 2345320579072 [0,0,7,29,25,0]] [(0,[516,901]),(1,[516,901]),(2,[516,901]),(3,[1028,300,1925]),(4,[1796,556,3205]),(5,[772,779,346,350,362,1669]),(6,[3202,6275,902]),(7,[1154,2179,390])] [(148,[386,387,394]),(163,[386,387,394]),(178,[386,387,394])] [(1,Cs [(130,Bp 60 0 [27692,18562,36995,4742,304265]),(131,Bp 60 0 [27692,27694,467075,58502,61577]),(132,Bp 60 171 [27692,59950,437891]),(146,Bp 1 0 [2408,5513]),(147,Bp 60 252 [138344,387202,645251]),(162,Bp 1 0 [2408,5513])]),(2,Cu 590 [60164,122891,501543,773420]),(17,Cu 1 []),(18,Cs [(131,Bp 60 0 [27692,344195,43142,427145]),(132,Bp 60 0 [27692,95278,122950,147586,491651,61574,135305]),(133,Bp 205 1080 [57383,151852,278318,99398,2764931]),(147,Bp 60 0 [27692,341038,258178,258185]),(148,Bp 2 14 [558,4200,636,26754,40579,390,1673]),(163,Bp 60 0 [27692,258178,599171])]),(19,Cu 399 [22020,138028,512302,1431622,1431626,410190,229458]),(20,Cu 1 [5702,6730,3158]),(33,Cu 163 [36100,30764]),(34,Cs [(131,Bp 60 0 [39947,18476,20042,20046,20074,210563,33926,439433]),(132,Bp 60 0 [18476,279682,430211,53894,399497]),(133,Bp 60 0 [18476,126022,165966,387202,430211,53894,107657]),(147,Bp 60 0 [18476,202882,614537]),(148,Bp 1 5 [616,628,636,12930,19075,390]),(163,Bp 60 0 [18476,202882,614531])]),(35,Cs [(132,Bp 24 135 [10756,270467,123017]),(133,Bp 24 147 [4612,344195,123017]),(148,Bp 2 13 [2178,43651])]),(36,Cs [(133,Bp 24 111 [23044,123011,123017])]),(37,Cu 11 [4612,7238,24906,7262,48994,7282,24954]),(38,Cu 1 [1540]),(49,Cu 1 [556,4968]),(50,Cs [(131,Bp 24 51 [9310,6274,121475,204425]),(132,Bp 420 1020 [3225730,2611331,3379337]),(133,Bp 420 1740 [353396,230525,5299330,4638851,23174,2534537]),(147,Bp 1 0 [4738,11913]),(148,Bp 420 1020 [15430,4792450,5975171]),(163,Bp 1 0 [4738,11907])]),(51,Cs [(132,Bp 120 51 [4612,98435,1321097]),(133,Bp 2 1 [1286,19330,2691,20873]),(148,Bp 2 1 [1030,23683])]),(52,Cu 34 [27908,55307,12874,12890,4202,2414,89458,400514]),(53,Cu 47 [53508,10507,4391,72514,18546]),(54,Cu 1 [1540]),(65,Cs [(130,Bp 389 0 [18436,242732,16262,1374089]),(131,Bp 60 0 [36908,69250,141443,17798,159881]),(132,Bp 60 0 [36908,159826,228994,141443,17798]),(133,Bp 12 23 [9772,10834,24706,59011]),(146,Bp 12 0 [260,7468,43657]),(147,Bp 60 0 [36908,175234,230537]),(148,Bp 420 960 [15404,1705076,1612930,2595971]),(162,Bp 12 0 [260,7468,43657]),(163,Bp 60 0 [36908,175234,230531]),(178,Bp 12 0 [260,7468,43651])]),(66,Cs [(131,Bp 731 0 [35844,180007,9004,6076041]),(132,Bp 1 0 [295,7042,8841]),(133,Bp 4 23 [1140,886,10876,45442,59011,16521]),(147,Bp 731 0 [35844,180007,9004,6076041]),(148,Bp 1 0 [295,7042,8835]),(163,Bp 731 0 [35844,180007,9004,6076035])]),(67,Cs [(132,Bp 56 0 [4868,10776,33598,66882,448649]),(133,Bp 1 0 [518,574,2114,4738,8329]),(148,Bp 56 0 [4868,10776,33598,66882,448643])]),(68,Cu 1 [516,2571,799,1910,2170,4226]),(69,Cu 24 [27908,4632,13630,15170]),(70,Cu 1 [1540]),(83,Cs [(132,Bp 4 0 [1102,1114,23170,29827,3974,45193]),(133,Bp 60 222 [3116,15438,451674,113758,113770,98428,921730,439427,15497]),(148,Bp 1 0 [15490,15491])]),(84,Cs [(133,Bp 6 12 [1618,8808,57475,3462,59017])]),(85,Cs []),(86,Cs []),(87,Cu 23 [34564,3884,15422,90946,2658,2670,2678]),(88,Cu 420 [768004,192019,307266])])
set_option maxRecDepth 4096 in
private noncomputable def p155_m4 : TCMC := Ms (Bl 1260 [R (M 2 1 1 3 false) 61 72718110302464 [0,0,1260,630,630,1260],R (M 3 2 0 2 false) 60 55125906362368 [0,0,504,630,630,756],R (M 3 2 1 1 false) 60 72713796321280 [0,0,0,140,364,756],R (M 5 2 0 2 false) 58 72706012811264 [0,910,0,630,224,756],R (M 6 2 0 2 false) 57 73873455386624 [0,0,0,910,854,756],R (M 6 2 1 1 false) 57 91465640312832 [0,0,0,0,0,1260],R (M 9 2 0 2 false) 54 72577163788544 [0,1134,0,0,630,756],R (M 10 2 0 2 false) 53 73680181854464 [0,0,980,0,854,686],R (M 10 2 1 1 false) 53 91272366784512 [0,0,0,0,0,1260],R (M 12 2 0 2 false) 51 91260019867664 [0,406,0,0,854,1260],R (M 17 2 0 2 false) 46 70515579425024 [0,1134,0,630,0,756],R (M 18 2 0 2 false) 45 70587805339904 [0,0,980,784,0,756],R (M 18 2 1 1 false) 45 88179990331392 [0,0,0,0,0,1260],R (M 20 2 0 2 false) 43 88167643353104 [0,350,0,910,0,1260],R (M 24 2 0 2 false) 39 87974369820944 [0,280,980,0,0,1260],R (M 32 1 1 3 false) 31 2345605931536 [0,1071,1211,735,763,0],R (M 33 2 1 1 false) 30 2345589014528 [0,0,0,630,630,0],R (M 34 2 1 1 false) 29 3517594992640 [0,0,791,140,329,0],R (M 36 2 1 1 false) 27 3505246961664 [0,0,0,770,490,0],R (M 40 2 1 1 false) 23 3311973433344 [0,0,791,0,469,0],R (M 48 2 1 1 false) 15 219596980224 [0,0,791,469,0,0],R (M 64 1 1 4 false) 63 53953936175632 [0,1071,1211,735,763,1260],R (M 64 1 1 3 true) 63 72714352206352 [1260,378,98,420,364,1260],R (M 65 2 1 2 false) 62 53949622194432 [0,0,0,630,630,1260],R (M 66 2 1 2 false) 60 55125906362368 [0,0,140,490,630,1260],R (M 66 2 2 1 false) 60 72713796321280 [0,0,0,0,0,1260],R (M 68 2 1 2 false) 58 72705744375808 [0,0,0,630,672,1218],R (M 72 2 1 2 false) 54 72576895353088 [0,0,840,0,672,1008],R (M 80 2 1 2 false) 46 70515310989568 [0,0,840,630,0,1050],R (M 96 2 2 1 false) 30 2345320579072 [0,0,392,420,448,0]] [(0,[516,901]),(1,[516,901]),(2,[516,901]),(3,[1028,300,1925]),(4,[1796,556,3205]),(5,[772,779,346,350,362,1669]),(6,[3202,6275,902]),(7,[1154,2179,390])] [] [(1,Cu 1 [322689]),(2,Cu 1 [53804,53889]),(17,Cu 1 []),(18,Cu 1 [274222,177538]),(19,Cs [(132,Bp 1 0 [193666,290441]),(133,Bp 1 121 [57414,47186,31062,193666,371843]),(148,Bp 1 0 [16210,193666,274307])]),(20,Cu 1 [107590,50250,50254,66386,66390,71810]),(33,Cu 1 []),(34,Cu 1 [310062,285058]),(35,Cs [(132,Bp 1 0 [12606,12610,118402,143491,18054,225929]),(133,Bp 1 0 [96818,12606,12610,247426,143491,18054,129161]),(148,Bp 2 0 [93242,25150,25154,569986,552067,12678])]),(36,Cu 1 [4612,188939,67166,12642,12646,202882]),(37,Cu 24 [327940,2795531,919350,301118,301122,473182]),(38,Cu 12 [335108,84235,469558,150590,150594]),(49,Cu 1 [26924,53864,80770]),(50,Cs [(131,Bp 79 0 [107524,403239,403244,11881097]),(132,Bp 4 0 [161410,215171,27014,645257]),(133,Bp 1 210 [107636,53880,215170,537731]),(147,Bp 79 0 [107524,403239,403244,11881097]),(148,Bp 1 0 [26926,80770,161417]),(163,Bp 79 0 [107524,403239,403244,11881097])]),(51,Cs [(132,Bp 26 0 [44804,209688,371006,371010,4118153]),(133,Bp 1 0 [35902,35906,53890,161417]),(148,Bp 26 0 [44804,209688,371006,371010,4118147])]),(52,Cu 4 [5380,225818,143422,143426,129098,129130,123758,123762]),(53,Cu 12 [288516,96792,100414]),(54,Cu 1 [29188]),(65,Cu 1 [34092,25192,102274]),(66,Cs [(131,Bp 79 0 [28676,532263,532268,12511881]),(132,Bp 4 0 [43054,268930,186499,23430,645257]),(133,Bp 1 203 [10830,41336,104060,234882,519811,5513]),(147,Bp 79 0 [28676,532263,532268,12511881]),(148,Bp 1 0 [34094,102274,161417]),(163,Bp 79 0 [28676,532263,532268,12511881])]),(67,Cs [(132,Bp 29 0 [150532,686398,826178,3623561]),(133,Bp 1 0 [10810,23358,23362,21634,161417]),(148,Bp 29 0 [150532,826174,686402,3623555])]),(68,Cu 1 [3588,136223,26942,26946,39554]),(69,Cu 6 [159492,35902]),(70,Cu 1 [27396]),(83,Cu 1 [193626,129128,258178]),(84,Cs [(133,Bp 1 0 [10856,64628,53884,129154,258179,32390,193673])]),(85,Cs []),(86,Cu 1 [193598,64594,64610,64622,64630,64636]),(87,Cu 6 [118276,193580,885310,111202,111214,111222]),(88,Cu 79 [2903044,1290284,5161022])])
set_option maxRecDepth 4096 in
private noncomputable def p155_m5 : TCMC := Ms (Bl 24 [R (M 2 1 1 3 false) 61 72718110302464 [0,0,12,18,18,24],R (M 2 1 1 2 true) 61 91478526333184 [0,0,15,0,9,24],R (M 3 2 0 2 false) 60 55125906362368 [0,0,14,11,11,12],R (M 3 2 1 1 false) 60 72713796321280 [0,0,0,0,0,24],R (M 5 2 0 2 false) 58 72706012811264 [0,3,0,11,10,24],R (M 6 2 0 2 false) 57 73873455386624 [0,0,0,15,9,24],R (M 6 2 1 1 false) 56 91465623535616 [0,0,0,0,0,24],R (M 9 2 0 2 false) 54 72577163788544 [0,4,10,0,11,24],R (M 10 2 0 2 false) 53 73680181854464 [0,0,9,0,15,24],R (M 10 2 1 1 false) 52 91272350007296 [0,0,0,0,0,24],R (M 12 2 0 2 false) 51 91260019867664 [0,9,0,0,15,24],R (M 17 2 0 2 false) 46 70515579425024 [0,10,10,5,0,24],R (M 18 2 0 2 false) 45 70587805339904 [0,0,9,15,0,24],R (M 18 2 1 1 false) 44 88179973554176 [0,0,0,0,0,24],R (M 20 2 0 2 false) 43 88167643353104 [0,9,0,15,0,24],R (M 24 2 0 2 false) 39 87974369820944 [0,10,14,0,0,24],R (M 32 1 1 3 false) 31 2345605931536 [0,17,19,18,18,0],R (M 32 1 1 2 true) 31 3518131933456 [0,0,15,17,16,0],R (M 33 2 1 1 false) 30 2345589014528 [0,4,4,7,9,0],R (M 34 2 1 1 false) 28 3517578215424 [0,0,4,7,13,0],R (M 36 2 1 1 false) 26 3505230184448 [0,2,0,9,13,0],R (M 40 2 1 1 false) 22 3311956656128 [0,3,8,0,13,0],R (M 48 2 1 1 false) 14 219580203008 [0,2,9,13,0,0],R (M 65 2 1 2 false) 62 53949622194432 [0,10,3,5,6,24],R (M 66 2 1 2 false) 60 55125906362368 [0,0,14,5,6,24],R (M 66 2 2 1 false) 60 72713796321280 [0,0,0,0,0,24],R (M 68 2 1 2 false) 58 72705744375808 [0,2,0,11,11,24],R (M 72 2 1 2 false) 54 72576895353088 [0,4,10,0,11,24],R (M 80 2 1 2 false) 46 70515310989568 [0,3,10,11,0,24],R (M 96 2 2 1 false) 30 2345320579072 [0,0,6,9,9,0]] [(0,[516,901]),(1,[516,901]),(2,[516,901]),(3,[1028,300,1925]),(4,[1796,556,3205]),(5,[772,779,346,350,362,1669]),(6,[3202,6275,902]),(7,[1154,2179,390])] [] [(1,Cu 1 []),(2,Cu 1 []),(17,Cu 1 []),(18,Cs [(131,Bp 731 0 [13316,259367,3372,1765001]),(132,Bp 34 0 [4647,8774,38018,75907,9606,78473]),(133,Bp 86 74 [19495,31558,9546,9550,207746,321411]),(147,Bp 731 0 [13316,259367,3372,1765001]),(148,Bp 60 0 [21543,15430,113794,113795,24713]),(163,Bp 731 0 [13316,259367,3372,1765001])]),(19,Cu 74 [8452,10023,37186,56134,37194,37198,28758]),(20,Cu 201 [75012,39975]),(33,Cu 163 [16132,3116]),(34,Cs [(131,Bp 60 0 [27687,27778,153737]),(132,Bp 34 0 [13863,96386,18563,2438,87177]),(133,Bp 34 0 [3623,87110,60546,120963,15238]),(147,Bp 60 0 [27687,27778,153737]),(148,Bp 1 0 [2416,2690,2691]),(163,Bp 60 0 [27687,27778,153737])]),(35,Cs [(132,Bp 130 0 [5380,26663,22594,428425]),(133,Bp 2 2 [1074,602,2178,12419,390]),(148,Bp 130 0 [5380,26663,22594,428419])]),(36,Cu 2 [260,2571,2138,606,354,2406,2178]),(37,Cu 419 [203268,41767,19756]),(38,Cu 6 [3332]),(49,Cu 60 [3844,12588]),(50,Cs [(131,Bp 1 0 [2179,390,3721]),(132,Bp 4 0 [6786,14467,1926,11401]),(133,Bp 4 0 [18050,14467,1926,11401]),(147,Bp 1 0 [1666,4745]),(148,Bp 1 0 [1858,4482,2947]),(163,Bp 1 0 [1666,4745])]),(51,Cs [(132,Bp 26 0 [1796,43074,60809]),(133,Bp 6 0 [6722,25219,1158]),(148,Bp 26 0 [1796,43074,60803])]),(52,Cu 60 [13828,56075,16178,21570,16234,42354]),(53,Cu 1 [516]),(54,Cu 1 [516]),(65,Cu 163 [7684,49196]),(66,Cs [(131,Bp 2 0 [834,858,3459,646,6537]),(132,Bp 4 0 [6786,14467,1926,11401]),(133,Bp 4 0 [18050,14467,1926,11401]),(147,Bp 1 0 [1666,4745]),(148,Bp 1 0 [1858,4482,2947]),(163,Bp 1 0 [1666,4745])]),(67,Cs [(132,Bp 26 0 [1796,43074,60809]),(133,Bp 6 0 [6722,25219,1158]),(148,Bp 26 0 [1796,1850,43074,59011])]),(68,Cu 60 [13828,72203,21570,58490]),(69,Cu 1 [516]),(70,Cu 1 [516]),(83,Cu 1 [3162,3176,3202]),(84,Cs [(133,Bp 1 0 [6274,6275])]),(85,Cs []),(86,Cs []),(87,Cu 60 [12292,73790,61522,73826,73838,73846,61566,98434]),(88,Cu 127 [82948,6163,6188,58430,58466,58478,58486])])
private noncomputable def p155_m6 : TCMC := Ms (Bn)
private noncomputable def p155_m7 : TCMC := Ms (Bn)
private noncomputable def p155_m8 : TCMC := Ms (Bl 120 [R (M 3 2 0 2 false) 60 55125906362368 [0,0,68,50,48,74],R (M 3 2 1 1 false) 60 72713796321280 [0,0,0,44,27,49],R (M 5 2 0 2 false) 58 72706012811264 [0,71,0,34,48,87],R (M 6 2 0 2 false) 57 73873455386624 [41,0,0,44,59,96],R (M 6 2 0 1 true) 57 92633871417344 [0,0,0,95,0,25],R (M 6 2 1 1 false) 56 91465623535616 [0,0,0,34,0,86],R (M 9 2 0 2 false) 54 72577163788544 [0,71,47,0,36,86],R (M 10 2 0 2 false) 53 73680181854464 [41,0,69,0,59,71],R (M 10 2 0 1 true) 53 92376173379584 [0,0,104,0,16,0],R (M 10 2 1 1 false) 52 91272350007296 [0,0,47,0,59,14],R (M 12 2 0 2 false) 51 91260019867664 [41,33,0,0,59,107],R (M 12 2 0 1 true) 51 109951984861184 [0,79,0,0,0,41],R (M 17 2 0 2 false) 46 70515579425024 [0,71,47,35,0,87],R (M 18 2 0 2 false) 45 70587805339904 [41,0,53,50,0,96],R (M 18 2 0 1 true) 45 88253004775424 [0,0,0,120,0,0],R (M 18 2 1 1 false) 44 88179973554176 [0,0,0,34,0,86],R (M 20 2 0 2 false) 43 88167643353104 [41,47,0,44,0,108],R (M 20 2 0 1 true) 43 105828816257024 [0,79,0,41,0,0],R (M 24 2 0 2 false) 39 87974369820944 [41,45,47,0,0,107],R (M 24 2 0 1 true) 39 105571118219264 [0,79,41,0,0,0],R (M 33 2 1 1 false) 30 2345589014528 [0,35,44,30,11,0],R (M 34 2 1 1 false) 28 3517578215424 [0,0,59,7,54,0],R (M 36 2 1 1 false) 26 3505230184448 [0,30,0,35,55,0],R (M 40 2 1 1 false) 22 3311956656128 [0,29,37,0,54,0],R (M 48 2 1 1 false) 14 219580203008 [0,39,37,44,0,0],R (M 65 2 1 2 false) 62 53949622194432 [0,48,29,44,41,78],R (M 66 2 1 2 false) 60 55125906362368 [0,0,68,44,48,80],R (M 66 2 2 1 false) 60 72713796321280 [0,0,0,0,48,72],R (M 68 2 1 2 false) 58 72705744375808 [0,65,0,29,48,99],R (M 72 2 1 2 false) 54 72576895353088 [0,59,47,0,36,98],R (M 80 2 1 2 false) 46 70515310989568 [0,65,47,30,0,99],R (M 96 2 2 1 false) 30 2345320579072 [0,32,47,30,11,0]] [] [] [(1,Cu 1 [10558,898]),(2,Cu 4 [3332,15422]),(17,Cu 60 [11268,106023]),(18,Cu 1 [2606,5438,3654,4170,1358,1140,2428,4994]),(19,Cu 4 [260,30224,1070,33618,6998,7297]),(20,Cu 6 [10244,1086,27218,11393]),(33,Cu 163 [41220,230444]),(34,Cu 67 [26628,13356,593222]),(35,Cu 2 [9734,7691,3390,10586,10846,2658,1382,20866]),(36,Cu 420 [414724,122899,798770,1766494,1351778,384102,3072129]),(37,Cu 168 [336900,141587,70173,930945]),(38,Cu 2 [5380,2589]),(49,Cu 6 [16428,2152]),(50,Cu 2 [2566,273,8026,7530,7534,2178]),(51,Cu 11 [15620,1297,14682]),(52,Cu 49 [78852,29730,755841]),(53,Cu 280 [450564,235283,448034,2264193]),(54,Cu 280 [450564,665363,448034,543873]),(65,Cu 6 [260,15404]),(66,Cu 1 [3178,9334]),(67,Cu 60 [9220,116747,503839,61506,61558,98426]),(68,Cu 67 [129284,38411,2323,14877]),(69,Cu 2 [4356]),(70,Cu 2 [4356]),(83,Cu 1 [5730,1640,2154,5742,5750,5762]),(84,Cu 4 [25862,38206,29010,16738,17774,16758,96898]),(85,Cu 11 [25860,59710,34386,610,3438,630,199810]),(86,Cu 492 [1347588,31512,31522,85036,2519102,51282]),(87,Cu 163 [581380,15404]),(88,Cu 4 [14596])])
private noncomputable def p155_m9 : TCMC := Ms (Bl 60 [R (M 3 2 0 2 false) 60 55125906362368 [0,0,33,24,24,40],R (M 3 2 0 1 true) 60 73886322393088 [0,0,23,0,36,1],R (M 3 2 1 1 false) 60 72713796321280 [0,0,9,0,24,27],R (M 5 2 0 2 false) 58 72706012811264 [0,34,0,24,24,39],R (M 5 2 0 1 true) 58 91466428841984 [0,0,0,0,36,24],R (M 6 2 1 1 false) 56 91465623535616 [0,0,0,26,24,10],R (M 9 2 0 2 false) 54 72577163788544 [0,38,23,0,0,59],R (M 9 2 0 1 true) 54 91273155313664 [0,24,0,0,36,0],R (M 10 2 1 1 false) 52 91272350007296 [0,0,23,0,0,37],R (M 17 2 0 2 false) 46 70515579425024 [0,39,18,24,0,39],R (M 17 2 0 1 true) 46 88180778860544 [0,36,0,0,0,24],R (M 18 2 1 1 false) 44 88179973554176 [0,0,14,26,0,20],R (M 33 2 1 1 false) 30 2345589014528 [0,7,30,0,23,0],R (M 34 2 1 1 false) 28 3517578215424 [0,0,10,26,24,0],R (M 36 2 1 1 false) 26 3505230184448 [0,10,0,26,24,0],R (M 40 2 1 1 false) 22 3311956656128 [0,14,22,0,24,0],R (M 48 2 1 1 false) 14 219580203008 [0,16,18,26,0,0],R (M 65 2 1 2 false) 62 53949622194432 [0,30,15,12,24,40],R (M 66 2 1 2 false) 60 55125906362368 [0,0,33,24,24,40],R (M 66 2 2 1 false) 60 72713796321280 [0,0,9,14,0,37],R (M 68 2 1 2 false) 58 72705744375808 [0,34,0,24,24,39],R (M 72 2 1 2 false) 54 72576895353088 [0,38,23,0,0,59],R (M 80 2 1 2 false) 46 70515310989568 [0,39,18,24,0,39],R (M 96 2 2 1 false) 30 2345320579072 [0,7,30,0,23,0]] [] [] [(17,Cu 60 [14340,5415]),(18,Cu 4 [295,6188,9262,5190,1098]),(19,Cu 67 [4100,142864,1068,85830,17226,390482]),(20,Cu 492 [342020,31522,85548,2050130]),(33,Cu 163 [19204,122924]),(34,Cu 6 [551,24646,3162,10846,5732]),(35,Cu 1 [2069,2650,3678,374,386]),(36,Cu 136 [113668,2343,28460,239710]),(37,Cu 1 [1284]),(38,Cu 1 [1284]),(49,Cu 163 [27652,76844]),(50,Cu 1 [6254]),(51,Cu 1 [260,779,3610,626]),(52,Cu 1 [1028]),(53,Cu 1 [1028]),(54,Cu 1 [1028]),(65,Cu 1 [1068,2152]),(66,Cu 1 [5994,374]),(67,Cu 1 [6175,3201]),(68,Cu 13 [13060,15489]),(69,Cu 2 [2308]),(70,Cu 2 [2308]),(83,Cu 1 [5218,5226,5250]),(84,Cu 1 [4946,5218,5238,9346]),(85,Cu 33 [8196,8221,2092,127826,136290,136310]),(86,Cu 272 [235524,232221,58924,367698,463970,463990]),(87,Cu 4 [5892,3357,1580]),(88,Cu 24 [47876,6956])])
private noncomputable def p155_m10 : TCMC := Ms (Bl 24 [R (M 3 2 1 1 false) 60 72713796321280 [0,0,1,6,6,11],R (M 6 2 1 1 false) 56 91465623535616 [0,0,0,4,7,13],R (M 10 2 1 1 false) 52 91272350007296 [0,0,11,0,0,13],R (M 18 2 1 1 false) 44 88179973554176 [0,0,8,6,0,10],R (M 33 2 1 1 false) 30 2345589014528 [0,8,3,6,7,0],R (M 34 2 1 1 false) 28 3517578215424 [0,0,11,6,7,0],R (M 36 2 1 1 false) 26 3505230184448 [0,11,0,6,7,0],R (M 40 2 1 1 false) 22 3311956656128 [0,6,11,0,7,0],R (M 48 2 1 1 false) 14 219580203008 [0,7,11,6,0,0],R (M 65 2 1 2 false) 62 53949622194432 [0,15,3,6,6,18],R (M 65 2 1 1 true) 62 72714333192192 [0,7,17,0,0,0],R (M 66 2 1 2 false) 60 55125906362368 [0,0,11,6,7,24],R (M 66 2 1 1 true) 60 73886322393088 [0,0,0,0,0,24],R (M 66 2 2 1 false) 60 72713796321280 [0,0,8,0,0,16],R (M 68 2 1 2 false) 58 72705744375808 [0,15,0,6,7,20],R (M 68 2 1 1 true) 58 91466160406528 [0,7,0,0,17,0],R (M 72 2 1 2 false) 54 72576895353088 [0,10,11,0,7,20],R (M 72 2 1 1 true) 54 91272886878208 [0,0,0,0,24,0],R (M 80 2 1 2 false) 46 70515310989568 [0,15,11,6,0,17],R (M 80 2 1 1 true) 46 88180510425088 [0,7,0,0,0,17],R (M 96 2 2 1 false) 30 2345320579072 [0,1,11,5,7,0]] [] [] [(17,Cu 4 [260]),(18,Cu 4 [300,3118,4426,3150,3176,880,3956,8066]),(19,Cu 4 [2855,3884]),(20,Cu 1 [260,295,556]),(33,Cu 163 [16132,3116]),(34,Cu 1 [812,590,346,641]),(35,Cu 6 [2059,4629,2604,10306,11393]),(36,Cu 79 [16644,56876,106050]),(37,Cu 24 [11012,6956]),(38,Cu 163 [99588,3116]),(49,Cu 163 [7684,49196]),(50,Cu 41 [6660,2092,8282,8298]),(51,Cu 1 [260]),(52,Cu 1 [260]),(53,Cu 1 [260]),(54,Cu 1 [260]),(65,Cu 163 [7684,49196]),(66,Cu 123 [11780,13356,31566,53342,53354]),(67,Cu 204 [29700,105503,13095,7468,52286,858241]),(68,Cu 196 [43012,12583,156460,50238,227457]),(69,Cu 163 [55300,153644]),(70,Cu 163 [79876,110636]),(83,Cu 1 [1580]),(84,Cu 912 [26628,140051,758828,373858,373870,1074294]),(85,Cu 100 [25348,25619,70444,51262,1910]),(86,Cu 163 [79876,110636]),(87,Cu 24 [15364,10028]),(88,Cu 1 [772,300])])
private noncomputable def p155_m11 : TCMC := Ms (Bl 24 [R (M 3 2 1 1 false) 60 72713796321280 [0,0,8,7,8,1],R (M 6 2 1 1 false) 56 91465623535616 [0,0,0,5,4,15],R (M 10 2 1 1 false) 52 91272350007296 [0,0,1,0,7,16],R (M 18 2 1 1 false) 44 88179973554176 [0,0,8,0,0,16],R (M 33 2 1 1 false) 30 2345589014528 [0,8,8,8,0,0],R (M 34 2 1 1 false) 28 3517578215424 [0,0,8,8,8,0],R (M 36 2 1 1 false) 26 3505230184448 [0,8,0,8,8,0],R (M 40 2 1 1 false) 22 3311956656128 [0,8,8,0,8,0],R (M 48 2 1 1 false) 14 219580203008 [0,8,8,8,0,0],R (M 66 2 2 1 false) 60 72713796321280 [0,0,8,7,8,1],R (M 96 2 2 1 false) 30 2345320579072 [0,1,8,7,8,0]] [] [] [(17,Cu 4 [260]),(18,Cu 163 [26628,36903]),(19,Cu 6 [1796]),(20,Cu 4 [1284]),(34,Cu 111 [8196,2092,170074]),(35,Cu 1260 [370692,89132]),(36,Cu 2 [772]),(37,Cu 2 [772]),(38,Cu 2 [772]),(50,Cu 444 [41988,28455,10540,501850]),(51,Cu 6 [1796]),(52,Cu 4 [1284]),(53,Cu 4 [1284]),(54,Cu 4 [1284]),(66,Cu 111 [8196,2092,170074]),(67,Cu 1260 [370692,89132]),(68,Cu 2 [772]),(69,Cu 2 [772]),(70,Cu 2 [772]),(84,Cu 4 [260]),(85,Cu 6 [2052,2579]),(86,Cu 6 [3588]),(87,Cu 2 [1284]),(88,Cu 2 [1284])])
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private theorem rfl_p155 : cPr 7 0 13 3 (fun i => match i with | 0 => 3 | 1 => 2 | 2 => 2 | 3 => 2 | 4 => 2 | 5 => 1 | _ => 1) (fun i => match i with | 0 => 9 | 1 => 7 | 2 => 6 | 3 => 6 | 4 => 6 | 5 => 4 | _ => 4) (fun i => match i with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 1 | _ => 1) p155_b0 [p155_m0,p155_m1,p155_m2,p155_m3,p155_m4,p155_m5,p155_m6,p155_m7,p155_m8,p155_m9,p155_m10,p155_m11] = true := Eq.refl true
set_option maxRecDepth 4096 in
private theorem rfl_range : tcCheckRange 7 8 3 71722602 73819752 [] [71722602,71722617] = true := Eq.refl true

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1.H2 := by
  intro L L3 hsize hlin hcov hMcore hgeLo hle13 hW12 hb4 hn4 hno34 f wc hf hsurj hfw hsort ⟨hlo, hhi⟩
  have hmem := tc_wcode_mem_targets L hb4 hno34 8 3 71722602 73819752 hgeLo hle13 hn4 f hf hsurj hsort [] [71722602,71722617] hlo hhi (fun _ h => nomatch h) rfl_range
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hwc | hwc
  · exact close_wc_k7 L hsize hlin hcov hb4 hW12 hno34 hMcore 3 hn4 (Or.inl rfl) hle13 f hf hsurj hfw 71722602 hwc 6 13 (fun i => match i with | 0 => 3 | 1 => 2 | 2 => 2 | 3 => 2 | 4 => 2 | 5 => 1 | _ => 1) (fun i => match i with | 0 => 10 | 1 => 6 | 2 => 6 | 3 => 6 | 4 => 6 | 5 => 4 | _ => 4) (fun i => match i with | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 1 | _ => 1) (Eq.refl true) p144_b0 [p144_m0,p144_m1,p144_m2,p144_m3,p144_m4,p144_m5,p144_m6,p144_m7,p144_m8,p144_m9,p144_m10,p144_m11] rfl_p144 (fun h => nomatch h)
  · exact close_wc_k7 L hsize hlin hcov hb4 hW12 hno34 hMcore 3 hn4 (Or.inl rfl) hle13 f hf hsurj hfw 71722617 hwc 6 13 (fun i => match i with | 0 => 3 | 1 => 2 | 2 => 2 | 3 => 2 | 4 => 2 | 5 => 1 | _ => 1) (fun i => match i with | 0 => 9 | 1 => 7 | 2 => 6 | 3 => 6 | 4 => 6 | 5 => 4 | _ => 4) (fun i => match i with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 1 | _ => 1) (Eq.refl true) p155_b0 [p155_m0,p155_m1,p155_m2,p155_m3,p155_m4,p155_m5,p155_m6,p155_m7,p155_m8,p155_m9,p155_m10,p155_m11] rfl_p155 (fun h => nomatch h)
