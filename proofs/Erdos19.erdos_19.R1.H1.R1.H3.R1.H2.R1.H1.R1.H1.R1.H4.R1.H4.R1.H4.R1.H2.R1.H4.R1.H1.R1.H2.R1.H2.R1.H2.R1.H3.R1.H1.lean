import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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

private noncomputable def p35_b0 : List (ℕ × ℕ) := [(13,0),(36,0),(12,0),(78,36),(156,84),(12,0),(4,0),(15,0),(10,0),(3,0),(11,0),(13,11),(3,0),(8,0),(55,13),(7,0),(13,7),(3,0),(4,0),(35,11),(6,0),(13,6),(6,0),(0,0),(30,10),(3,0),(13,3),(3,0),(0,0),(15,6),(3,0),(13,3),(3,0),(0,0),(15,6),(3,0),(13,3),(3,0),(0,0),(15,6),(3,0),(13,3),(3,0),(0,0),(15,6),(6,0),(19,18),(11,5),(7,5),(6,0),(19,17),(11,4),(6,4),(3,0),(16,14),(11,1),(3,1),(3,0),(16,14),(11,1),(3,1),(3,0),(16,14),(11,1),(3,1),(3,0),(16,14),(11,1),(3,1),(4,0),(17,13),(7,2),(6,2),(2,0),(15,10),(7,1),(3,1),(2,0),(15,10),(7,1),(3,1),(2,0),(15,10),(7,1),(3,1),(2,0),(15,10),(7,1),(3,1),(2,0),(15,9),(6,1),(3,1),(2,0),(15,9),(6,1),(3,1),(2,0),(15,9),(6,1),(3,1),(2,0),(15,9),(6,1),(3,1),(1,0),(14,6),(3,1),(3,1),(1,0),(14,6),(3,1),(3,1),(1,0),(14,6),(3,1),(3,1),(1,0),(14,6),(3,1),(3,1),(1,0),(14,6),(3,1),(3,1),(1,0),(14,6),(3,1),(3,1)]
set_option maxRecDepth 4096 in
private noncomputable def p35_m0 : TCMC := Ms (Bl 24 [R (M 0 0 0 5 true) 63 93889080078864 [24,24,24,24,2,22],R (M 1 1 0 4 false) 62 75124081631488 [0,18,17,24,20,17],R (M 1 1 1 3 false) 62 75050797637888 [0,12,10,17,18,15],R (M 2 1 0 4 false) 61 75127588069632 [24,0,17,19,20,16],R (M 2 1 1 3 false) 61 75054572511488 [24,0,9,10,15,14],R (M 3 2 0 2 false) 60 75054554615808 [0,0,14,8,12,14],R (M 3 2 1 1 false) 60 75050258530304 [0,0,5,8,0,11],R (M 4 1 0 4 false) 59 75111213506576 [24,24,0,24,24,0],R (M 5 2 0 2 false) 58 75042206584832 [0,12,0,16,9,11],R (M 5 2 1 1 false) 58 75041937031168 [0,0,0,9,8,7],R (M 6 2 0 2 false) 57 75041686491136 [24,0,0,4,9,11],R (M 6 2 1 1 false) 57 75041685372928 [24,0,0,0,0,0],R (M 8 1 0 4 false) 55 93472198689296 [24,24,24,0,24,0],R (M 9 2 0 2 false) 54 93467616280832 [0,10,10,0,14,14],R (M 9 2 1 1 false) 54 93467346731008 [0,5,10,0,9,0],R (M 10 2 0 2 false) 53 93471391154432 [24,0,10,0,14,0],R (M 10 2 1 1 false) 53 93471390040064 [24,0,0,0,0,0],R (M 12 2 0 2 false) 51 93459043123216 [24,24,0,0,24,0],R (M 16 1 0 4 false) 47 88318237749776 [24,24,24,24,0,0],R (M 17 2 0 2 false) 46 88313655464192 [0,3,9,21,0,15],R (M 17 2 1 1 false) 46 88313385975808 [0,3,2,15,0,4],R (M 18 2 0 2 false) 45 88317430337792 [24,0,0,10,0,14],R (M 18 2 1 1 false) 45 88317429284864 [24,0,0,0,0,0],R (M 20 2 0 2 false) 43 88305082306576 [24,24,0,24,0,0],R (M 24 2 0 2 false) 39 105566555865360 [24,24,24,0,0,0],R (M 32 1 0 4 false) 31 5854862717456 [24,24,24,24,0,0],R (M 33 2 0 2 false) 30 5850282397952 [0,10,0,21,17,0],R (M 33 2 1 1 false) 30 5850013892608 [0,5,0,3,16,0],R (M 34 2 0 2 false) 29 5854057271552 [24,0,7,0,17,0],R (M 34 2 1 1 false) 29 5854057201664 [24,0,0,0,0,0],R (M 36 2 0 2 false) 27 5841709240336 [24,24,0,24,0,0],R (M 40 2 0 2 false) 23 6610508382480 [24,24,24,0,0,0],R (M 48 2 0 2 false) 15 425755414800 [24,24,24,0,0,0],R (M 64 1 0 5 false) 63 75124099527184 [24,24,24,24,24,0],R (M 65 2 0 3 false) 62 75050797637888 [0,12,12,16,17,15],R (M 65 2 1 2 false) 62 75046233116928 [0,4,0,15,16,13],R (M 66 2 0 3 false) 61 75054572511488 [24,0,12,5,17,14],R (M 66 2 1 2 false) 61 75050276425984 [24,0,7,0,16,1],R (M 67 3 0 1 false) 60 75050258530304 [0,0,7,6,0,11],R (M 68 2 0 3 false) 59 75042224480272 [24,24,0,24,24,0],R (M 69 3 0 1 false) 58 75041937031168 [0,5,0,14,0,5],R (M 70 3 0 1 false) 57 75041685372928 [24,0,0,0,0,0],R (M 72 2 0 3 false) 55 93467634172432 [24,24,24,0,24,0],R (M 73 3 0 1 false) 54 93467346731008 [0,5,4,0,15,0],R (M 74 3 0 1 false) 53 93471390040064 [24,0,0,0,0,0],R (M 76 3 0 1 false) 51 93459042009088 [24,0,0,0,0,0],R (M 80 2 0 3 false) 47 88313673294352 [24,24,24,24,0,0],R (M 81 3 0 1 false) 46 88313385975808 [0,0,0,18,0,6],R (M 82 3 0 1 false) 45 88317429284864 [24,0,0,0,0,0],R (M 84 3 0 1 false) 43 88305081253888 [24,0,0,0,0,0],R (M 88 3 0 1 false) 39 105566554816512 [24,0,0,0,0,0],R (M 96 2 0 3 false) 31 5850299245072 [24,24,24,24,0,0],R (M 97 3 0 1 false) 30 5850013892608 [0,5,0,4,15,0],R (M 98 3 0 1 false) 29 5854057201664 [24,0,0,0,0,0],R (M 100 3 0 1 false) 27 5841709170688 [24,0,0,0,0,0],R (M 104 3 0 1 false) 23 6610508316672 [24,0,0,0,0,0],R (M 112 3 0 1 false) 15 425755410432 [24,0,0,0,0,0]] [] [] [(17,Cu 1 [784,590,1154]),(18,Cu 1 [5678,586,2126,594,8834]),(19,Cu 60 [92166,165934,36934,36938,36942,36946,36950,313474]),(20,Cu 2 [3078,2320,4654,838,842,846,850,854]),(33,Cu 1 []),(34,Cu 6 [4629,556,19502,7750,1630,1634,1652,34946]),(35,Cu 6 [10758,3083,7701,9774,4678,1118,1122,1126,39042]),(36,Cu 1 [1798,779,1045,1582,838,350,354,358,642]),(37,Cu 83 [26884,82438,9995,3613,192558,10054]),(38,Cu 420 [188164,30749,30754,30759,30764,829486]),(52,Cu 1 [260,2094,1866,362,7042]),(53,Cu 420 [122884,599046,215051,30766,752714,2565250]),(54,Cu 60 [17668,85254,29963,5422,106826]),(55,Cu 119 [58372,132870,8482,8487,8492,82990,14666]),(56,Cu 4 [2308,1542,536,546,551,556,558]),(68,Cu 1 [518,2059,1582,2122,2650,8834]),(69,Cu 1 [260,262,1547,814,1614,862,4994]),(70,Cu 23 [7684,1798,33035,12078,33102,7518]),(71,Cu 4 [2052,280,541,551,556,5166]),(72,Cu 24 [14084,4376,4381,4396]),(84,Cu 1 [260,262,326,858,618,4738]),(85,Cu 22 [7428,3846,9774,5702,15714]),(86,Cu 1 [516]),(87,Cu 1 [516]),(88,Cu 1 [516])])
set_option maxRecDepth 4096 in
private noncomputable def p35_m1 : TCMC := Ms (Bl 60 [R (M 1 1 0 4 false) 62 75124081631488 [0,45,38,60,52,45],R (M 1 1 1 3 false) 62 75050797637888 [0,30,32,41,40,37],R (M 2 1 0 4 false) 61 75127588069632 [60,0,38,60,51,32],R (M 2 1 1 3 false) 61 75054572511488 [60,0,24,41,39,16],R (M 3 2 0 2 false) 60 75054554615808 [0,0,30,39,24,27],R (M 3 2 1 1 false) 60 75050258530304 [0,0,0,37,21,2],R (M 4 1 0 4 false) 59 75111213506576 [60,60,0,60,60,0],R (M 5 2 0 2 false) 58 75042206584832 [0,30,0,15,33,42],R (M 5 2 1 1 false) 58 75041937031168 [0,0,0,5,21,34],R (M 6 2 0 2 false) 57 75041686491136 [60,0,0,0,31,29],R (M 6 2 1 1 false) 57 75041685372928 [60,0,0,0,0,0],R (M 8 1 0 4 false) 55 93472198689296 [60,60,60,0,60,0],R (M 9 2 0 2 false) 54 93467616280832 [0,17,31,0,42,30],R (M 9 2 1 1 false) 54 93467346731008 [0,0,27,0,12,21],R (M 10 2 0 2 false) 53 93471391154432 [60,0,26,0,34,0],R (M 10 2 1 1 false) 53 93471390040064 [60,0,0,0,0,0],R (M 12 2 0 2 false) 51 93459043123216 [60,60,0,0,60,0],R (M 16 1 0 4 false) 47 88318237749776 [60,60,60,60,0,0],R (M 17 2 0 2 false) 46 88313655464192 [0,0,28,50,0,42],R (M 17 2 1 1 false) 46 88313385975808 [0,0,22,38,0,0],R (M 18 2 0 2 false) 45 88317430337792 [60,0,0,60,0,0],R (M 18 2 1 1 false) 45 88317429284864 [60,0,0,0,0,0],R (M 20 2 0 2 false) 43 88305082306576 [60,60,0,60,0,0],R (M 24 2 0 2 false) 39 105566555865360 [60,60,60,0,0,0],R (M 32 1 0 4 false) 31 5854862717456 [60,60,60,60,0,0],R (M 33 2 0 2 false) 30 5850282397952 [0,30,30,18,42,0],R (M 33 2 1 1 false) 30 5850013892608 [0,0,0,38,22,0],R (M 34 2 0 2 false) 29 5854057271552 [60,0,30,30,0,0],R (M 34 2 1 1 false) 29 5854057201664 [60,0,0,0,0,0],R (M 36 2 0 2 false) 27 5841709240336 [60,60,0,60,0,0],R (M 40 2 0 2 false) 23 6610508382480 [60,60,60,0,0,0],R (M 48 2 0 2 false) 15 425755414800 [60,60,60,0,0,0],R (M 64 1 0 5 false) 62 76296877187328 [0,60,60,60,60,60],R (M 64 1 0 4 true) 62 93889062183168 [0,60,60,60,38,22],R (M 65 2 0 3 false) 62 75050797637888 [0,30,32,29,42,47],R (M 65 2 1 2 false) 62 75046233116928 [0,0,0,38,38,44],R (M 66 2 0 3 false) 60 75127570173952 [0,0,34,60,43,43],R (M 66 2 1 2 false) 60 75054554615808 [0,0,9,38,38,35],R (M 67 3 0 1 false) 60 75050258530304 [0,0,10,17,33,0],R (M 68 2 0 3 false) 58 75111195611136 [0,60,0,60,60,0],R (M 69 3 0 1 false) 58 75041937031168 [0,0,0,12,4,44],R (M 70 3 0 1 false) 56 75041668595712 [0,0,0,12,11,37],R (M 72 2 0 3 false) 54 93472180797696 [0,60,60,0,60,0],R (M 73 3 0 1 false) 54 93467346731008 [0,0,23,0,0,37],R (M 74 3 0 1 false) 52 93471373262848 [0,0,0,0,33,27],R (M 76 3 0 1 false) 50 93459025231872 [0,60,0,0,60,0],R (M 80 2 0 3 false) 46 88318219919616 [0,60,60,60,0,0],R (M 81 3 0 1 false) 46 88313385975808 [0,0,27,33,0,0],R (M 82 3 0 1 false) 44 88317412507648 [0,0,20,0,0,40],R (M 84 3 0 1 false) 42 88305064476672 [0,60,0,60,0,0],R (M 88 3 0 1 false) 38 105566538039296 [0,60,60,0,0,0],R (M 96 2 0 3 false) 30 5854845870336 [0,60,60,60,0,0],R (M 97 3 0 1 false) 30 5850013892608 [0,0,22,38,0,0],R (M 98 3 0 1 false) 28 5854040424448 [0,0,12,48,0,0],R (M 100 3 0 1 false) 26 5841692393472 [0,60,0,60,0,0],R (M 104 3 0 1 false) 22 6610491539456 [0,60,60,0,0,0],R (M 112 3 0 1 false) 14 425738633216 [0,60,60,0,0,0]] [] [] [(17,Cu 1 []),(18,Cu 1 [15406,3402,4430,23170]),(19,Cu 2 [7686,15406,3910,3914,3918,3922,27010]),(20,Cu 1 [3846,2576,6446,1350,1354,1358,1362]),(33,Cu 1 []),(34,Cu 4 [780,23366,1882,4958,2914,29570]),(35,Cu 1 [1542,4629,7214,2118,1630,17026]),(36,Cu 6 [9222,12299,15381,35886,12358,7258,7262,7266,14466]),(37,Cu 354 [237316,306438,250379,513813,5405,5410,5415,161836,2175022,250438]),(38,Cu 225 [204804,140806,100893,100898,100903,203820,869934]),(52,Cu 2 [772,12634,1642,20098]),(53,Cu 60 [3076,288774,61451,497710,55370,546906,946306]),(54,Cu 60 [3076,288774,61451,497710,55370,546906,24706]),(55,Cu 17 [17156,44294,38667,70958,4426,41050]),(56,Cu 291 [418564,284166,744971,23074,23079,286764]),(68,Cu 6 [260,18182,27147,13870,28746,28762,1898,628,121474]),(69,Cu 1 [3078,4619,2350,4942,2910,2146,630,4738]),(70,Cu 6 [4612,13830,18443,2604,3118,13902,6226,1660]),(71,Cu 22 [26116,31750,21789,13100,45102]),(72,Cu 4 [5380,1560,5149,3116]),(84,Cu 6 [260,12038,7179,4396,27210,4186,23402,98178]),(85,Cu 60 [9220,113670,58379,27692,3140,27726,230482,43093,27746,18536,199790,12416,83074]),(86,Cu 1260 [1111044,1469446,313624,313634,1120044,1469522,466030]),(87,Cu 6 [8196,6188]),(88,Cu 1260 [2078724,573484])])
set_option maxRecDepth 4096 in
private noncomputable def p35_m2 : TCMC := Ms (Bl 24 [R (M 1 1 0 4 false) 62 75124081631488 [0,6,18,24,24,24],R (M 1 1 1 3 false) 62 75050797637888 [0,4,4,22,21,21],R (M 2 1 0 4 false) 60 76300097294336 [0,0,24,24,24,24],R (M 2 1 0 3 true) 60 93892282290176 [0,0,24,24,10,14],R (M 2 1 1 3 false) 60 75127570173952 [0,0,6,24,21,21],R (M 3 2 0 2 false) 60 75054554615808 [0,0,6,15,14,14],R (M 3 2 1 1 false) 60 75050258530304 [0,0,5,7,6,6],R (M 4 1 0 4 false) 58 76279696199680 [0,24,0,24,24,24],R (M 4 1 0 3 true) 58 93871881195520 [0,21,0,24,11,16],R (M 5 2 0 2 false) 58 75042206584832 [0,4,0,15,14,15],R (M 5 2 1 1 false) 58 75041937031168 [0,2,0,7,7,8],R (M 6 2 0 2 false) 56 75110389186560 [0,0,0,20,14,14],R (M 6 2 1 1 false) 56 75041668595712 [0,0,0,7,8,9],R (M 8 1 0 4 false) 54 94576256876800 [0,24,24,0,24,24],R (M 8 1 0 3 true) 54 112168441872640 [0,5,19,0,24,24],R (M 9 2 0 2 false) 54 93467616280832 [0,4,4,0,20,20],R (M 9 2 1 1 false) 54 93467346731008 [0,2,4,0,8,10],R (M 10 2 0 2 false) 52 93475669344256 [0,0,7,0,20,21],R (M 10 2 1 1 false) 52 93471373262848 [0,0,5,0,9,11],R (M 12 2 0 2 false) 50 93459294781440 [0,4,0,0,22,22],R (M 16 1 0 4 false) 46 88391503847680 [0,24,24,24,0,24],R (M 16 1 0 3 true) 46 105983688843520 [0,5,19,24,0,24],R (M 17 2 0 2 false) 46 88313655464192 [0,4,4,20,0,20],R (M 17 2 1 1 false) 46 88313385975808 [0,2,4,8,0,10],R (M 18 2 0 2 false) 44 88321708527616 [0,0,6,22,0,20],R (M 18 2 1 1 false) 44 88317412507648 [0,0,5,10,0,9],R (M 20 2 0 2 false) 42 88305333964800 [0,4,0,22,0,22],R (M 24 2 0 2 false) 38 105566807523584 [0,8,16,0,0,24],R (M 32 1 0 4 false) 30 5928128815360 [0,24,24,24,24,0],R (M 32 1 0 3 true) 30 7027640377600 [0,5,19,24,24,0],R (M 33 2 0 2 false) 30 5850282397952 [0,4,4,20,20,0],R (M 33 2 1 1 false) 30 5850013892608 [0,2,4,8,10,0],R (M 34 2 0 2 false) 28 5858335461376 [0,0,6,22,20,0],R (M 34 2 1 1 false) 28 5854040424448 [0,0,5,9,10,0],R (M 36 2 0 2 false) 26 5841960898560 [0,4,0,22,22,0],R (M 40 2 0 2 false) 22 6610760040704 [0,8,16,0,24,0],R (M 48 2 0 2 false) 14 426007073024 [0,8,16,24,0,0],R (M 65 2 0 3 false) 62 75050797637888 [0,4,4,22,21,21],R (M 65 2 1 2 false) 62 75046233116928 [0,3,3,14,14,14],R (M 66 2 0 3 false) 60 75127570173952 [0,0,6,24,21,21],R (M 66 2 1 2 false) 60 75054554615808 [0,0,6,14,14,14],R (M 67 3 0 1 false) 60 75050258530304 [0,0,4,7,6,7],R (M 68 2 0 3 false) 58 75111195611136 [0,5,0,24,21,22],R (M 69 3 0 1 false) 58 75041937031168 [0,2,0,7,8,7],R (M 70 3 0 1 false) 56 75041668595712 [0,0,0,8,8,8],R (M 72 2 0 3 false) 54 93472180797696 [0,6,18,0,24,24],R (M 73 3 0 1 false) 54 93467346731008 [0,2,3,0,9,10],R (M 74 3 0 1 false) 52 93471373262848 [0,0,5,0,9,10],R (M 76 3 0 1 false) 50 93459025231872 [0,4,0,0,10,11],R (M 80 2 0 3 false) 46 88318219919616 [0,6,18,24,0,24],R (M 81 3 0 1 false) 46 88313385975808 [0,2,3,8,0,11],R (M 82 3 0 1 false) 44 88317412507648 [0,0,5,8,0,11],R (M 84 3 0 1 false) 42 88305064476672 [0,4,0,9,0,11],R (M 88 3 0 1 false) 38 105566538039296 [0,4,4,0,0,16],R (M 96 2 0 3 false) 30 5854845870336 [0,6,18,24,24,0],R (M 97 3 0 1 false) 30 5850013892608 [0,2,3,9,10,0],R (M 98 3 0 1 false) 28 5854040424448 [0,0,5,10,10,0],R (M 100 3 0 1 false) 26 5841692393472 [0,4,0,10,10,0],R (M 104 3 0 1 false) 22 6610491539456 [0,4,4,0,16,0],R (M 112 3 0 1 false) 14 425738633216 [0,4,5,16,0,0]] [(0,[1028,300,6788]),(1,[772,300,4996]),(2,[3076,4652,20098,5509]),(3,[267,344,360,372,380,384,1410,2179,645])] [(837,[285,369,900,905]),(838,[523,588,604,619,623,642,2180,2185]),(853,[523,588,604,619,623,642,2180,2185]),(1093,[290,377,900,905]),(1094,[523,592,608,620,631,642,2180,2185]),(1109,[523,592,608,620,631,642,2180,2185]),(1349,[295,381,900,905]),(1350,[523,596,612,624,632,642,2180,2185]),(1365,[523,596,612,624,632,642,2180,2185])] [(17,Cu 75 [5892,4140]),(18,Cu 6 [1028]),(19,Cu 1 [260]),(20,Cu 31 [9220,98350]),(33,Cu 75 [5892,4140]),(34,Cu 60 [9220,3091]),(35,Cu 6 [18950,2571,1094,2650,2654,2658,20610]),(36,Cu 47 [4100,144134,70702,12082,10586,10590,10594]),(37,Cu 24 [6916,41478,36914]),(38,Cu 13 [6148,18482]),(52,Cs [(71,Bp 33 0 [20740,46854,8459,11308,8518,8572,8576,69250,38533,67721]),(72,Bp 1260 3360 [1290244,107526,1039404,5698690,107653]),(73,Bp 53 121 [48644,42028,55426,7813]),(86,Bp 4 0 [3078,1082,574,1094,5710,5730,640,13442,1925,13961]),(87,Bp 100 254 [12806,11052,36678,53838,36690,90466,73340,541058,571011,165257]),(88,Bp 6 20 [2604,5702,642,53891]),(101,Bp 1 0 [1862,1922,3977]),(102,Bp 6 21 [780,838,2920,3708,3712,36738,57475,8073]),(103,Bp 60 171 [7692,20012,43078,28490,28514,354178,500867]),(117,Bp 1 0 [1862,1922,3977]),(118,Bp 2 7 [268,326,1384,2176,14722,21635,393]),(133,Bp 1 0 [1862,1922,3971])]),(53,Cs [(71,Bp 60 0 [27140,105990,49675,10284,10306,29254,54917,174217]),(72,Bp 33 0 [14596,58630,53515,5676,19782,16970,16986,31874,30597,62089]),(73,Bp 420 1032 [353284,402438,552971,159788,169030,169034,169050,199810]),(86,Bp 203 0 [4868,99078,393995,18476,259910,30290,30302,84101,947337]),(87,Bp 32 0 [7172,34310,57355,4140,41030,160898,21893,118409]),(88,Bp 12 22 [6916,12038,19979,1580,7750,11850,11866,94338,8067]),(102,Bp 2 1 [518,3595,2630,5762,10377]),(103,Bp 4 4 [6667,556,2374,2378,2394,26754,21891]),(118,Bp 2 1 [518,1035,8834,8323,4745])]),(54,Cs [(71,Bp 58 0 [41988,76806,59403,7458,7463,14892,29766,47237,13449]),(72,Bp 177 0 [113668,254470,205323,24108,24134,90698,90714,115845]),(73,Bp 177 0 [113668,254470,205323,24108,24134,90698,90714,115845]),(87,Bp 16 0 [1796,6406,23307,2092,15174,6533,71817]),(88,Bp 60 0 [23812,91398,107531,7724,46150,30794,30810,115330,114563,49285]),(103,Bp 2 0 [1030,3595,300,2630,898,1923,646,9097])]),(55,Cu 60 [21508,9222,107531,3116,18494,46150,30794,18510,49242,9346]),(56,Cu 26 [16388,12299,3362,807,4140]),(68,Cs [(71,Bp 66 0 [39940,61446,39468,144514,70021,135305]),(72,Bp 218 560 [207876,16395,172588,8266,8274,8302,713858,11653,16521]),(73,Bp 1260 2520 [1093124,878124,242053]),(86,Bp 34 0 [26118,44555,4140,44618,44642,64642,21381,136329]),(87,Bp 322 0 [6660,472070,513547,15916,513610,513634,1550466,264581,1173129]),(88,Bp 27 72 [19460,14124,182146,62339]),(101,Bp 4 3 [1542,3851,3922,3930,8578,18569]),(102,Bp 32 86 [14380,159874,261251,3462,56457]),(103,Bp 54 86 [29740,334466,497283,18822]),(117,Bp 1 1 [262,1547,1606,372,3458,1155,4489]),(118,Bp 2 3 [556,1664,12418,17539,646]),(133,Bp 1 0 [780,4738,5507])]),(69,Cs [(71,Bp 60 0 [22020,90630,13835,5164,30778,13894,30798,42117,163977]),(72,Bp 22 0 [9220,35846,33803,2860,33870,22622,5506,16261,11401]),(73,Bp 2070 4506 [1564164,1711622,2232331,119069,119079,719916,586310,1646158,586334]),(86,Bp 32 0 [1796,22790,29451,3344,16454,4938,4946,10629,147593]),(87,Bp 2 0 [1542,3083,570,2118,1614,602,610,4738,901,7817]),(88,Bp 120 192 [46852,102150,221195,10796,221262,36954,122974,36962,579202,100739]),(102,Bp 24 15 [10758,38411,35398,3158,13954,113801]),(103,Bp 32 45 [14854,2092,49210,32838,16462,128130,126595,65673]),(118,Bp 4 3 [1542,2059,1070,2118,8834,5763,18569])]),(70,Cu 1260 [179204,788486,2867211,573510,2293838,2293854,2867330]),(71,Cu 38 [18180,11014,36363,1836,15174,21326,4446]),(72,Cu 24 [15108,3613,3623,3116]),(84,Cs [(71,Bp 33 0 [18436,32262,8459,11308,8526,8564,70018,32389,67721]),(72,Bp 43 106 [38916,6667,27436,3402,3406,3434,164226,6793]),(73,Bp 106 246 [92164,75308,27778,3973]),(86,Bp 34 0 [26118,46603,3628,46670,37978,80514,20357,138889]),(87,Bp 6 0 [9222,7179,556,1594,1610,7246,7258,29826,7299,5765,20617]),(88,Bp 55 147 [40708,34092,374146,123779,3205]),(101,Bp 4 3 [1542,4363,4426,3422,9090,18569]),(102,Bp 32 97 [518,8203,10284,8270,8308,168066,250499,62601]),(103,Bp 1 2 [556,314,330,6530,9347,390]),(117,Bp 2 3 [2059,1606,586,1652,6786,5763,7817]),(118,Bp 2 4 [302,314,334,3200,12930,17283,390,649]),(133,Bp 2 1 [1030,9346,12419])]),(85,Cs [(71,Bp 480 0 [166148,734982,220427,30749,41004,122942,97606,122954,122962,345989,1433737]),(72,Bp 66 0 [25604,98310,5676,95806,16962,95826,78946,49794,44933,39561]),(73,Bp 2472 5424 [1838084,2320390,2670603,134429,68386,853036,368706,754758,264266,1651794,1018978]),(86,Bp 32 0 [1796,22790,29451,8208,21318,10629,147593]),(87,Bp 2 0 [1542,3083,574,3142,594,4738,901,8841]),(88,Bp 60 118 [17668,53510,30219,6188,83006,9286,5706,5710,92754,5722,15454,67682,223874,143235]),(102,Bp 6 4 [2566,10251,8774,586,590,598,2690,28297]),(103,Bp 1 2 [774,1598,322,1618,1378,384,3714,5507,393]),(118,Bp 4 3 [1542,3083,2118,1106,8834,5763,17545])]),(86,Cu 12 [1284,7942,27966,21586,6486,602,606,24162,27522]),(87,Cu 420 [190468,190470,325694,325714,3166,215138]),(88,Cu 128 [81156,16413,16418,16428,6190])])
set_option maxRecDepth 4096 in
private noncomputable def p35_m3 : TCMC := Ms (Bl 120 [R (M 1 1 0 4 false) 62 75124081631488 [0,87,95,104,75,119],R (M 1 1 0 3 true) 62 93815778189568 [0,96,24,0,120,120],R (M 1 1 1 3 false) 62 75050797637888 [0,63,79,76,73,69],R (M 2 1 1 3 false) 60 75127570173952 [0,0,92,120,114,34],R (M 3 2 0 2 false) 60 75054554615808 [0,0,40,84,49,67],R (M 3 2 1 1 false) 60 75050258530304 [0,0,0,56,47,17],R (M 5 2 0 2 false) 58 75042206584832 [0,50,0,60,27,103],R (M 5 2 1 1 false) 58 75041937031168 [0,10,0,32,26,52],R (M 6 2 0 2 false) 56 75110389186560 [0,0,0,104,68,68],R (M 6 2 1 1 false) 56 75041668595712 [0,0,0,36,67,17],R (M 9 2 0 2 false) 54 93467616280832 [0,60,0,0,72,109],R (M 9 2 1 1 false) 54 93467346731008 [0,26,0,0,26,69],R (M 10 2 0 2 false) 52 93475669344256 [0,0,76,0,113,51],R (M 10 2 1 1 false) 52 93471373262848 [0,0,0,0,86,34],R (M 12 2 0 2 false) 50 93459294781440 [0,26,0,0,94,120],R (M 17 2 0 2 false) 46 88313655464192 [0,20,15,86,0,119],R (M 17 2 1 1 false) 46 88313385975808 [0,20,0,32,0,69],R (M 18 2 0 2 false) 44 88321708527616 [0,0,41,115,0,85],R (M 18 2 1 1 false) 44 88317412507648 [0,0,24,96,0,0],R (M 20 2 0 2 false) 42 88305333964800 [0,0,0,120,0,120],R (M 24 2 0 2 false) 38 105566807523584 [0,37,83,0,0,120],R (M 33 2 0 2 false) 30 5850282397952 [0,63,79,30,68,0],R (M 33 2 1 1 false) 30 5850013892608 [0,0,63,0,57,0],R (M 34 2 0 2 false) 28 5858335461376 [0,0,76,55,109,0],R (M 34 2 1 1 false) 28 5854040424448 [0,0,12,0,108,0],R (M 36 2 0 2 false) 26 5841960898560 [0,26,0,120,94,0],R (M 40 2 0 2 false) 22 6610760040704 [0,60,71,0,109,0],R (M 48 2 0 2 false) 14 426007073024 [0,37,83,120,0,0],R (M 65 2 0 3 false) 62 75050797637888 [0,59,79,28,75,119],R (M 65 2 1 2 false) 62 75046233116928 [0,26,0,72,73,69],R (M 66 2 0 3 false) 60 75127570173952 [0,0,92,115,115,38],R (M 66 2 1 2 false) 60 75054554615808 [0,0,24,68,114,34],R (M 67 3 0 1 false) 60 75050258530304 [0,0,0,53,0,67],R (M 68 2 0 3 false) 58 75111195611136 [0,26,0,120,94,120],R (M 69 3 0 1 false) 58 75041937031168 [0,0,0,56,0,64],R (M 70 3 0 1 false) 56 75041668595712 [0,0,0,36,16,68],R (M 72 2 0 3 false) 54 93472180797696 [0,41,83,0,116,120],R (M 73 3 0 1 false) 54 93467346731008 [0,26,79,0,15,0],R (M 74 3 0 1 false) 52 93471373262848 [0,0,11,0,109,0],R (M 76 3 0 1 false) 50 93459025231872 [0,21,0,0,0,99],R (M 80 2 0 3 false) 46 88318219919616 [0,25,95,120,0,120],R (M 81 3 0 1 false) 46 88313385975808 [0,0,53,67,0,0],R (M 82 3 0 1 false) 44 88317412507648 [0,0,40,7,0,73],R (M 84 3 0 1 false) 42 88305064476672 [0,0,0,12,0,108],R (M 88 3 0 1 false) 38 105566538039296 [0,13,83,0,0,24],R (M 96 2 0 3 false) 30 5854845870336 [0,63,83,120,94,0],R (M 97 3 0 1 false) 30 5850013892608 [0,0,0,52,68,0],R (M 98 3 0 1 false) 28 5854040424448 [0,0,28,0,92,0],R (M 100 3 0 1 false) 26 5841692393472 [0,19,0,101,0,0],R (M 104 3 0 1 false) 22 6610491539456 [0,56,0,0,64,0],R (M 112 3 0 1 false) 14 425738633216 [0,16,83,21,0,0]] [] [] [(17,Cu 420 [8708,161309,161324,1075270,1014354]),(18,Cu 1 [3398,842,11086,1110,16002]),(19,Cu 1 [6156,9542,6734,2433]),(20,Cu 1260 [1379844,1881606,4480012,7902790,2903169]),(33,Cu 1 []),(34,Cu 1 [20294,19586]),(35,Cu 1 [4102,14150,3162,3170,17538]),(36,Cu 1 [10251,4108,6982,4186,5214,4194,17538]),(37,Cu 24 [19972,19974,215819,58380,136006,18522,117598,33890]),(38,Cu 17 [29700,17419,115733,16428,838]),(52,Cu 420 [61444,1658892,737354,3317850,3563626,9891970]),(53,Cu 60 [24580,405510,933899,12334,258122,12382,614498,24682,24686,12402,1597570]),(54,Cu 420 [360452,2539526,6049803,45100,1429578,2394202,1214558]),(55,Cu 1260 [3225604,645127,9258251,212760,185378,212775,212780,761902]),(56,Cu 1044 [3172356,3520523,334104,459042,686631,459052]),(68,Cu 1 [262,17163,268,6730,12122,18818]),(69,Cu 37 [1028,15622,627467,2316,556,239182,443230,426369]),(70,Cu 102 [155396,64006,1109003,39212,38478,623454,853889]),(71,Cu 38 [80132,46086,227339,14636,262494,57729]),(72,Cu 114 [350212,13843,87325,43820,645170]),(84,Cu 6 [260,76550,25611,79434,24154,362,628,182914]),(85,Cu 1 [13062,4363,13394,4450]),(86,Cu 11 [14852,125958,2862,90450]),(87,Cu 60 [129028,638982,36893,36898,36908,15406,9298]),(88,Cu 12 [32772,48134,1560,13085,13858,13868])])
private noncomputable def p35_m4 : TCMC := Ms (Bn)
set_option maxRecDepth 4096 in
private noncomputable def p35_m5 : TCMC := Ms (Bl 120 [R (M 1 1 1 3 false) 446 75123812077568 [0,48,62,113,78,59],R (M 2 1 1 3 false) 828 76295801208832 [0,0,0,120,120,120],R (M 2 1 1 2 true) 828 93887986204672 [0,0,114,2,33,92],R (M 3 2 0 2 false) 828 75123274088448 [0,0,58,62,60,60],R (M 3 2 1 1 false) 828 75050258530304 [0,0,0,29,45,46],R (M 5 2 0 2 false) 698 75110926057472 [0,48,0,67,65,60],R (M 5 2 1 1 false) 698 75041937031168 [0,17,0,7,50,46],R (M 6 2 0 2 false) 1592 76209900748800 [0,0,0,12,108,120],R (M 6 2 1 1 false) 1592 75041668595712 [0,0,0,7,0,113],R (M 9 2 0 2 false) 438 93471911247872 [0,44,62,0,74,60],R (M 9 2 1 1 false) 438 93467346731008 [0,17,42,0,59,2],R (M 10 2 0 2 false) 1332 94575180906496 [0,0,58,0,62,120],R (M 10 2 1 1 false) 1332 93471373262848 [0,0,0,0,110,10],R (M 12 2 0 2 false) 1202 94558806343680 [0,0,0,0,120,120],R (M 17 2 0 2 false) 430 88317950431232 [0,16,58,106,0,60],R (M 17 2 1 1 false) 430 88313385975808 [0,0,0,74,0,46],R (M 18 2 0 2 false) 812 88390428000256 [0,0,7,113,0,120],R (M 18 2 1 1 false) 812 88317412507648 [0,0,55,49,0,16],R (M 20 2 0 2 false) 682 88374053437440 [0,59,0,61,0,120],R (M 24 2 0 2 false) 422 105571102490624 [0,55,65,0,0,120],R (M 33 2 0 2 false) 414 5854577364992 [0,35,58,72,75,0],R (M 33 2 1 1 false) 414 5850013892608 [0,17,42,61,0,0],R (M 34 2 0 2 false) 796 5927054934016 [0,0,7,113,120,0],R (M 34 2 1 1 false) 796 5854040424448 [0,0,55,61,4,0],R (M 36 2 0 2 false) 666 5910680371200 [0,59,0,61,120,0],R (M 40 2 0 2 false) 406 6615055007744 [0,55,65,0,120,0],R (M 48 2 0 2 false) 398 430302040064 [0,59,61,120,0,0],R (M 65 2 0 3 false) 446 75123812077568 [0,48,62,106,85,60],R (M 65 2 1 2 false) 446 75050528083968 [0,33,56,35,69,47],R (M 66 2 0 3 false) 828 76295801208832 [0,0,58,62,120,120],R (M 66 2 1 2 false) 828 75123274088448 [0,0,58,61,6,115],R (M 67 3 0 1 false) 828 75050258530304 [0,0,37,35,0,48],R (M 68 2 0 3 false) 698 76279426646016 [0,55,0,65,120,120],R (M 69 3 0 1 false) 698 75041937031168 [0,16,0,0,57,48],R (M 70 3 0 1 false) 1592 75041668595712 [0,0,0,12,34,74],R (M 72 2 0 3 false) 438 94575987326976 [0,52,68,0,120,120],R (M 73 3 0 1 false) 438 93467346731008 [0,33,56,0,32,0],R (M 74 3 0 1 false) 1332 93471373262848 [0,0,55,0,65,0],R (M 76 3 0 1 false) 1202 93459025231872 [0,0,0,0,112,8],R (M 80 2 0 3 false) 430 88391234359296 [0,55,65,120,0,120],R (M 81 3 0 1 false) 430 88313385975808 [0,16,0,57,0,48],R (M 82 3 0 1 false) 812 88317412507648 [0,0,12,0,0,108],R (M 84 3 0 1 false) 682 88305064476672 [0,12,0,0,0,108],R (M 88 3 0 1 false) 422 105566538039296 [0,12,0,0,0,108],R (M 96 2 0 3 false) 414 5927860310016 [0,55,65,120,120,0],R (M 97 3 0 1 false) 414 5850013892608 [0,33,25,62,0,0],R (M 98 3 0 1 false) 796 5854040424448 [0,0,0,61,59,0],R (M 100 3 0 1 false) 666 5841692393472 [0,35,0,13,72,0],R (M 104 3 0 1 false) 406 6610491539456 [0,0,58,0,62,0],R (M 112 3 0 1 false) 398 425738633216 [0,0,55,65,0,0]] [] [] [(17,Cu 1 [300,4430,3416]),(18,Cu 1 [1098,8014,3410]),(19,Cu 22 [16644,16646,98064,61998,22602]),(20,Cu 24 [37892,5400,5410,5415,16430]),(34,Cu 1 [4934,5982,3712,642]),(35,Cu 1 [13333,1094,862,866,14466]),(36,Cu 13 [772,774,23307,159509,13382,13406,13410,163201]),(37,Cu 282 [485380,268811,251925,59165,179244,52318,52322,59249,3236481]),(38,Cu 6 [14340,1299,3130,36737]),(52,Cu 1 [1540]),(53,Cu 6 [1028,1030,1548,2098,15434,64594,72282,12394,95874]),(54,Cu 1260 [2401284,143366,4515890,2257994,12579930,37022850]),(55,Cu 13 [26116,2822,46642,12102,11338,117850]),(56,Cu 414 [1329924,165410,165415,165420,748850,6982]),(68,Cu 6 [516,11276,3142,35402,27738,49258,81538]),(69,Cu 4 [3844,7174,68619,3852,4934,13902,6994,13918,1890,2666,1654,89218]),(70,Cu 144 [237060,131590,1931275,90924,93506,371022,371038]),(71,Cu 87 [212996,755723,100381,53287,53292]),(72,Cu 87 [253956,387083,131101,63527,63532]),(84,Cu 4 [772,774,62475,1036,53610,123010]),(85,Cu 420 [706564,7249931,798732,42284,3636610]),(86,Cu 6 [12804,83979,1836]),(87,Cu 61 [161028,637451,27692]),(88,Cu 420 [1320196,2908427,260908])])
set_option maxRecDepth 4096 in
private noncomputable def p35_m6 : TCMC := Ms (Bl 120 [R (M 1 1 1 3 false) 62 75050797637888 [0,67,79,63,80,71],R (M 1 1 1 2 true) 62 93811213668608 [0,0,0,22,101,117],R (M 3 2 0 2 false) 60 75054554615808 [0,0,49,75,54,62],R (M 3 2 1 1 false) 60 75050258530304 [0,0,0,42,18,60],R (M 5 2 0 2 false) 58 75042206584832 [0,37,0,75,65,63],R (M 5 2 1 1 false) 58 75041937031168 [0,27,0,0,62,31],R (M 6 2 0 2 false) 56 75110389186560 [0,0,0,115,59,66],R (M 6 2 1 1 false) 56 75041668595712 [0,0,0,63,0,57],R (M 9 2 0 2 false) 54 93467616280832 [0,50,79,0,68,43],R (M 9 2 1 1 false) 54 93467346731008 [0,0,0,0,49,71],R (M 10 2 0 2 false) 52 93475669344256 [0,0,107,0,56,77],R (M 10 2 1 1 false) 52 93471373262848 [0,0,0,0,54,66],R (M 12 2 0 2 false) 50 93459294781440 [0,95,0,0,68,77],R (M 17 2 0 2 false) 46 88313655464192 [0,62,79,75,0,25],R (M 17 2 1 1 false) 46 88313385975808 [0,27,71,22,0,0],R (M 18 2 0 2 false) 44 88321708527616 [0,0,107,105,0,28],R (M 18 2 1 1 false) 44 88317412507648 [0,0,49,71,0,0],R (M 20 2 0 2 false) 42 88305333964800 [0,106,0,105,0,29],R (M 24 2 0 2 false) 38 105566807523584 [0,82,81,0,0,77],R (M 33 2 0 2 false) 30 5850282397952 [0,51,51,75,63,0],R (M 33 2 1 1 false) 30 5850013892608 [0,11,49,0,60,0],R (M 34 2 0 2 false) 28 5858335461376 [0,0,84,103,53,0],R (M 34 2 1 1 false) 28 5854040424448 [0,0,0,71,49,0],R (M 36 2 0 2 false) 26 5841960898560 [0,96,0,80,64,0],R (M 40 2 0 2 false) 22 6610760040704 [0,108,52,0,80,0],R (M 48 2 0 2 false) 14 426007073024 [0,120,52,68,0,0],R (M 65 2 0 3 false) 62 75050797637888 [0,62,79,75,74,71],R (M 65 2 1 2 false) 62 75046233116928 [0,27,5,63,74,71],R (M 66 2 0 3 false) 60 75127570173952 [0,0,107,120,59,74],R (M 66 2 1 2 false) 60 75054554615808 [0,0,49,58,59,74],R (M 67 3 0 1 false) 60 75050258530304 [0,0,0,10,48,62],R (M 68 2 0 3 false) 58 75111195611136 [0,106,0,120,65,69],R (M 69 3 0 1 false) 58 75041937031168 [0,0,0,0,57,63],R (M 70 3 0 1 false) 56 75041668595712 [0,0,0,63,53,4],R (M 72 2 0 3 false) 54 93472180797696 [0,119,81,0,80,81],R (M 73 3 0 1 false) 54 93467346731008 [0,27,79,0,0,14],R (M 74 3 0 1 false) 52 93471373262848 [0,0,0,0,43,77],R (M 76 3 0 1 false) 50 93459025231872 [0,21,0,0,22,77],R (M 80 2 0 3 false) 46 88318219919616 [0,120,81,120,0,39],R (M 81 3 0 1 false) 46 88313385975808 [0,27,79,14,0,0],R (M 82 3 0 1 false) 44 88317412507648 [0,0,0,105,0,15],R (M 84 3 0 1 false) 42 88305064476672 [0,0,0,105,0,15],R (M 88 3 0 1 false) 38 105566538039296 [0,43,0,0,0,77],R (M 96 2 0 3 false) 30 5854845870336 [0,120,52,112,76,0],R (M 97 3 0 1 false) 30 5850013892608 [0,0,0,77,43,0],R (M 98 3 0 1 false) 28 5854040424448 [0,0,21,53,46,0],R (M 100 3 0 1 false) 26 5841692393472 [0,17,0,103,0,0],R (M 104 3 0 1 false) 22 6610491539456 [0,0,52,0,68,0],R (M 112 3 0 1 false) 14 425738633216 [0,3,0,117,0,0]] [] [] [(17,Cu 1 [2832,4178,6786]),(18,Cu 1 [7750,4170,1358,4178,16770]),(19,Cu 60 [1102894,436294,236618,67662,221266,67670,282754]),(20,Cu 60 [58116,964142,307014,107338,91986]),(33,Cu 1 [260]),(34,Cu 1 [20294,19586]),(35,Cu 1 [262,267,4885,8006,7522,19842]),(36,Cu 1 [14859,6677,7750,5986,19586]),(37,Cu 17 [3588,10758,114699,211477,100194]),(38,Cu 1260 [2222084,3870726,5196811,250901,465949,465954,465964,322622,5232738]),(52,Cu 1 [3084,16234,15490]),(53,Cu 34 [3076,279302,401931,118086,53834,53850,140906,154478,6260,356994]),(54,Cu 51 [82180,155910,82951,522251,63532]),(55,Cu 31 [77316,294155,56876]),(56,Cu 31 [92676,171275,67116]),(68,Cu 60 [9220,86027,212038,104522,73814,9306,746602,1228930]),(69,Cu 60 [52228,168971,6192,73798,273486,98398,122986,6260,190582,6268,322689]),(70,Cu 6 [14084,16966,3150,8577]),(71,Cu 2 [5892]),(72,Cu 2 [5892]),(84,Cu 25 [1540,74251,1068,1094,55114,48730,335978,454530]),(85,Cu 1 [774,3595,302,2898,2914,12662,11905]),(86,Cu 183 [394756,122909,178476,23890,23906,287345,23926,1857153]),(87,Cu 60 [167940,58397,285825]),(88,Cu 1 [3332])])
set_option maxRecDepth 4096 in
private noncomputable def p35_m7 : TCMC := Ms (Bl 24 [R (M 3 2 0 2 false) 60 75054554615808 [0,0,5,14,21,8],R (M 3 2 1 1 false) 60 75050258530304 [0,0,2,13,6,3],R (M 5 2 0 2 false) 58 75042206584832 [0,7,0,7,20,14],R (M 5 2 1 1 false) 58 75041937031168 [0,4,0,5,4,11],R (M 6 2 0 2 false) 56 75110389186560 [0,0,0,11,23,14],R (M 6 2 1 1 false) 56 75041668595712 [0,0,0,5,8,11],R (M 9 2 0 2 false) 54 93467616280832 [0,7,8,0,23,10],R (M 9 2 1 1 false) 54 93467346731008 [0,4,2,0,9,9],R (M 10 2 0 2 false) 52 93475669344256 [0,0,15,0,23,10],R (M 10 2 1 1 false) 52 93471373262848 [0,0,10,0,5,9],R (M 12 2 0 2 false) 50 93459294781440 [0,24,0,0,23,1],R (M 17 2 0 2 false) 46 88313655464192 [0,7,8,18,0,15],R (M 17 2 1 1 false) 46 88313385975808 [0,4,5,4,0,11],R (M 18 2 0 2 false) 44 88321708527616 [0,0,15,18,0,15],R (M 18 2 1 1 false) 44 88317412507648 [0,0,10,14,0,0],R (M 20 2 0 2 false) 42 88305333964800 [0,24,0,11,0,13],R (M 24 2 0 2 false) 38 105566807523584 [0,24,15,0,0,9],R (M 33 2 0 2 false) 30 5850282397952 [0,7,8,18,15,0],R (M 33 2 1 1 false) 30 5850013892608 [0,0,5,17,2,0],R (M 34 2 0 2 false) 28 5858335461376 [0,0,7,18,23,0],R (M 34 2 1 1 false) 28 5854040424448 [0,0,7,17,0,0],R (M 36 2 0 2 false) 26 5841960898560 [0,24,0,11,13,0],R (M 40 2 0 2 false) 22 6610760040704 [0,10,15,0,23,0],R (M 48 2 0 2 false) 14 426007073024 [0,24,6,18,0,0],R (M 65 2 0 3 false) 62 75050797637888 [0,7,8,18,23,16],R (M 65 2 0 2 true) 62 93811213668608 [0,21,17,11,0,0],R (M 65 2 1 2 false) 62 75046233116928 [0,5,5,17,9,12],R (M 66 2 0 3 false) 60 75127570173952 [0,0,15,18,23,16],R (M 66 2 0 2 true) 60 93819266732032 [0,0,13,11,0,24],R (M 66 2 1 2 false) 60 75054554615808 [0,0,10,17,9,12],R (M 67 3 0 1 false) 60 75050258530304 [0,0,0,13,0,11],R (M 68 2 0 3 false) 58 75111195611136 [0,24,0,10,23,16],R (M 68 2 0 2 true) 58 93802892169216 [0,24,0,0,0,24],R (M 69 3 0 1 false) 58 75041937031168 [0,0,0,0,12,12],R (M 70 3 0 1 false) 56 75041668595712 [0,0,0,0,21,3],R (M 72 2 0 3 false) 54 93472180797696 [0,24,15,0,23,10],R (M 72 2 0 2 true) 54 112163877355776 [0,0,24,0,0,24],R (M 73 3 0 1 false) 54 93467346731008 [0,0,7,0,5,12],R (M 74 3 0 1 false) 52 93471373262848 [0,0,0,0,21,3],R (M 76 3 0 1 false) 50 93459025231872 [0,4,0,0,8,12],R (M 80 2 0 3 false) 46 88318219919616 [0,24,15,18,0,15],R (M 80 2 0 2 true) 46 105979124388096 [0,0,0,24,0,24],R (M 81 3 0 1 false) 46 88313385975808 [0,2,7,16,0,0],R (M 82 3 0 1 false) 44 88317412507648 [0,0,12,12,0,0],R (M 84 3 0 1 false) 42 88305064476672 [0,4,0,8,0,12],R (M 88 3 0 1 false) 38 105566538039296 [0,0,12,0,0,12],R (M 96 2 0 3 false) 30 5854845870336 [0,24,15,10,23,0],R (M 96 2 0 2 true) 30 7023076905216 [0,24,0,24,0,0],R (M 97 3 0 1 false) 30 5850013892608 [0,1,0,16,7,0],R (M 98 3 0 1 false) 28 5854040424448 [0,0,8,16,0,0],R (M 100 3 0 1 false) 26 5841692393472 [0,3,0,0,21,0],R (M 104 3 0 1 false) 22 6610491539456 [0,3,0,0,21,0],R (M 112 3 0 1 false) 14 425738633216 [0,0,8,16,0,0]] [] [] [(17,Cu 148 [1796,9516,139090]),(18,Cu 60 [46092,52240,3116,3142,3146,3150,3154,199809]),(19,Cu 1 [774,1040,300,4398,2689]),(20,Cu 60 [1028,244742,54288,3884,61486]),(33,Cu 75 [4356,16428]),(34,Cu 60 [46092,12332,30771,46150,89217]),(35,Cu 1 [518,268,533,556,2098,838,385]),(36,Cu 280 [51204,163846,467979,8477,8482,161324]),(37,Cu 184 [44036,24582,21515,77085,77090,106028]),(38,Cu 16 [6404,2589,2594,9260]),(52,Cu 1 [268,300,1370,606,1642,1666]),(53,Cu 22 [3844,4102,24886,20294,2378,44122,2410,41858]),(54,Cu 68 [20484,24587,16674,17447,19244,3134,83034]),(55,Cu 102 [51716,14114,20519,39212]),(56,Cu 2 [1284,556]),(68,Cu 24 [89606,15883,2577,4652,3674,10090,10094,13430,137346]),(69,Cu 420 [92164,1413126,107537,26909,26924,215098,215110,1482370]),(70,Cu 1260 [353284,3814406,348167,20509,20524,81978]),(71,Cu 1 [260,1286,1287]),(72,Cu 1260 [456964,1881607,89644]),(84,Cu 2 [1542,792,1068,2670,2178]),(85,Cu 32 [5892,26886,3884,25392,7230,25426,7254,16494,58497]),(86,Cu 160 [64772,55302,10274,102444]),(87,Cu 1 [516,556]),(88,Cu 2 [1284,556])])
set_option maxRecDepth 4096 in
private noncomputable def p35_m8 : TCMC := Ms (Bl 120 [R (M 3 2 0 2 false) 60 75054554615808 [0,0,57,53,75,55],R (M 3 2 1 1 false) 60 75050258530304 [0,0,0,16,49,55],R (M 5 2 0 2 false) 58 75042206584832 [0,45,0,65,75,55],R (M 5 2 1 1 false) 58 75041937031168 [0,0,0,52,13,55],R (M 6 2 0 2 false) 56 75110389186560 [0,0,0,84,84,73],R (M 6 2 0 1 true) 56 93802085744640 [0,0,0,120,0,0],R (M 6 2 1 1 false) 56 75041668595712 [0,0,0,56,58,6],R (M 9 2 0 2 false) 54 93467616280832 [0,30,57,0,80,73],R (M 9 2 1 1 false) 54 93467346731008 [0,9,40,0,55,16],R (M 10 2 0 2 false) 52 93475669344256 [0,0,84,0,84,73],R (M 10 2 0 1 true) 52 112167365902336 [0,0,0,0,0,120],R (M 10 2 1 1 false) 52 93471373262848 [0,0,0,0,56,64],R (M 12 2 0 2 false) 50 93459294781440 [0,84,0,0,84,73],R (M 12 2 0 1 true) 50 112150991339520 [0,0,0,0,0,120],R (M 17 2 0 2 false) 46 88313655464192 [0,45,57,65,0,73],R (M 17 2 1 1 false) 46 88313385975808 [0,9,40,52,0,19],R (M 18 2 0 2 false) 44 88321708527616 [0,0,84,84,0,73],R (M 18 2 0 1 true) 44 105982612996096 [0,0,120,0,0,0],R (M 18 2 1 1 false) 44 88317412507648 [0,0,62,0,0,58],R (M 20 2 0 2 false) 42 88305333964800 [0,84,0,84,0,73],R (M 20 2 0 1 true) 42 105966238433280 [0,0,0,0,0,120],R (M 24 2 0 2 false) 38 105566807523584 [0,84,84,0,0,73],R (M 24 2 0 1 true) 38 123163287486464 [0,0,120,0,0,0],R (M 33 2 0 2 false) 30 5850282397952 [0,38,57,65,80,0],R (M 33 2 1 1 false) 30 5850013892608 [0,9,40,52,19,0],R (M 34 2 0 2 false) 28 5858335461376 [0,0,73,84,84,0],R (M 34 2 0 1 true) 28 7026566496256 [0,0,120,0,0,0],R (M 34 2 1 1 false) 28 5854040424448 [0,0,62,0,58,0],R (M 36 2 0 2 false) 26 5841960898560 [0,73,0,84,84,0],R (M 36 2 0 1 true) 26 7010191933440 [0,0,0,120,0,0],R (M 40 2 0 2 false) 22 6610760040704 [0,73,84,0,84,0],R (M 40 2 0 1 true) 22 7714566569984 [0,120,0,0,0,0],R (M 48 2 0 2 false) 14 426007073024 [0,73,84,84,0,0],R (M 48 2 0 1 true) 14 499021512704 [0,120,0,0,0,0],R (M 65 2 1 2 false) 62 75046233116928 [0,35,40,52,49,64],R (M 66 2 1 2 false) 60 75054554615808 [0,0,62,56,58,64],R (M 67 3 0 1 false) 60 75050258530304 [0,0,26,39,0,55],R (M 69 3 0 1 false) 58 75041937031168 [0,26,0,0,64,30],R (M 70 3 0 1 false) 56 75041668595712 [0,0,0,67,0,53],R (M 73 3 0 1 false) 54 93467346731008 [0,28,57,0,35,0],R (M 74 3 0 1 false) 52 93471373262848 [0,0,0,0,65,55],R (M 76 3 0 1 false) 50 93459025231872 [0,48,0,0,68,4],R (M 81 3 0 1 false) 46 88313385975808 [0,28,57,0,0,35],R (M 82 3 0 1 false) 44 88317412507648 [0,0,72,0,0,48],R (M 84 3 0 1 false) 42 88305064476672 [0,0,0,65,0,55],R (M 88 3 0 1 false) 38 105566538039296 [0,48,72,0,0,0],R (M 97 3 0 1 false) 30 5850013892608 [0,0,57,0,63,0],R (M 98 3 0 1 false) 28 5854040424448 [0,0,72,48,0,0],R (M 100 3 0 1 false) 26 5841692393472 [0,53,0,67,0,0],R (M 104 3 0 1 false) 22 6610491539456 [0,48,72,0,0,0],R (M 112 3 0 1 false) 14 425738633216 [0,48,72,0,0,0]] [] [] [(17,Cu 420 [41988,698924,447023,226886]),(18,Cu 4 [28934,2828,4112,5420,5194,5202,2690]),(19,Cu 1 [2566,8976,1831,12078]),(20,Cu 13 [14084,19206,17936,29991,129838]),(33,Cu 60 [8196,139308]),(34,Cu 39 [772,168972,84501,556,309574]),(35,Cu 1 [4358,5131,10261,1326,562,9602]),(36,Cu 23 [10756,110854,160277,137522,212097]),(37,Cu 6 [9732,29190,27186,50305]),(38,Cu 80 [175876,112134,35362,35367,201266,596097]),(52,Cu 2 [772,3334,2059,2572,1560,1580,15210]),(53,Cu 19 [28164,35078,55856,92470,55882,175233]),(54,Cu 56 [106500,79878,79640,57398,215106,197761]),(55,Cu 420 [944644,967704,1474626]),(56,Cu 1 [2820,2072]),(68,Cu 1 [6662,2059,304,12662,8834]),(69,Cu 4 [7172,19462,285,3120,1078,5178,2118,3150,23938]),(70,Cu 27 [61444,30727,4140,27706]),(71,Cu 2 [5892]),(72,Cu 2 [5892]),(84,Cu 4 [2348,1840,16706,56426,16770]),(85,Cu 57 [107780,71686,131339,12076,35142,48210,48226,332162]),(86,Cu 420 [985604,102429,102434,4608129]),(87,Cu 420 [985604,1024029,1024034,921729]),(88,Cu 6 [17924,10269,10274])])
private noncomputable def p35_m9 : TCMC := Ms (Bl 24 [R (M 3 2 0 2 false) 60 75054554615808 [0,0,8,11,14,15],R (M 3 2 0 1 true) 60 93814970646528 [0,0,7,0,10,8],R (M 3 2 1 1 false) 60 75050258530304 [0,0,0,2,13,9],R (M 5 2 0 2 false) 58 75042206584832 [0,10,0,12,10,16],R (M 5 2 0 1 true) 58 93802622615552 [0,16,0,0,6,2],R (M 5 2 1 1 false) 58 75041937031168 [0,0,0,6,9,9],R (M 6 2 1 1 false) 56 75041668595712 [0,0,0,6,9,9],R (M 9 2 0 2 false) 54 93467616280832 [0,10,8,0,14,16],R (M 9 2 0 1 true) 54 112163607805952 [0,16,8,0,0,0],R (M 9 2 1 1 false) 54 93467346731008 [0,0,8,0,13,3],R (M 10 2 1 1 false) 52 93471373262848 [0,0,8,0,13,3],R (M 17 2 0 2 false) 46 88313655464192 [0,10,8,17,0,13],R (M 17 2 0 1 true) 46 105978854899712 [0,16,0,0,0,8],R (M 17 2 1 1 false) 46 88313385975808 [0,0,8,16,0,0],R (M 18 2 1 1 false) 44 88317412507648 [0,0,1,12,0,11],R (M 33 2 0 2 false) 30 5850282397952 [0,10,8,16,14,0],R (M 33 2 0 1 true) 30 7022808399872 [0,0,24,0,0,0],R (M 33 2 1 1 false) 30 5850013892608 [0,0,8,11,5,0],R (M 34 2 1 1 false) 28 5854040424448 [0,0,8,3,13,0],R (M 65 2 1 2 false) 62 75046233116928 [0,0,6,16,14,12],R (M 66 2 1 2 false) 60 75054554615808 [0,0,8,14,14,12],R (M 67 3 0 1 false) 60 75050258530304 [0,0,0,0,12,12],R (M 69 3 0 1 false) 58 75041937031168 [0,0,0,3,8,13],R (M 70 3 0 1 false) 56 75041668595712 [0,0,0,3,8,13],R (M 73 3 0 1 false) 54 93467346731008 [0,0,0,0,12,12],R (M 74 3 0 1 false) 52 93471373262848 [0,0,7,0,12,5],R (M 76 3 0 1 false) 50 93459025231872 [0,10,0,0,8,6],R (M 81 3 0 1 false) 46 88313385975808 [0,0,0,11,0,13],R (M 82 3 0 1 false) 44 88317412507648 [0,0,7,11,0,6],R (M 84 3 0 1 false) 42 88305064476672 [0,11,0,0,0,13],R (M 88 3 0 1 false) 38 105566538039296 [0,11,0,0,0,13],R (M 97 3 0 1 false) 30 5850013892608 [0,0,0,13,11,0],R (M 98 3 0 1 false) 28 5854040424448 [0,0,7,5,12,0],R (M 100 3 0 1 false) 26 5841692393472 [0,10,0,7,7,0],R (M 104 3 0 1 false) 22 6610491539456 [0,10,7,0,7,0],R (M 112 3 0 1 false) 14 425738633216 [0,10,2,12,0,0]] [] [] [(17,Cu 1 []),(18,Cu 2 [5382,302,2945]),(19,Cu 2 [260,4102,2177]),(20,Cu 1 [260,1286,897]),(33,Cu 75 [3588,22572]),(34,Cu 11 [1028,15430]),(35,Cu 1 [2069,4225]),(36,Cu 83 [4100,141333,84007]),(37,Cu 1260 [394244,1146919]),(38,Cu 6 [2564,4135]),(52,Cu 52 [8452,71436,3352,36652,7530]),(53,Cu 120 [22276,28427,39180,15394,30764,151370,122970]),(54,Cu 89 [40964,10274,10284,36934]),(55,Cu 6 [3588]),(56,Cu 2 [1284]),(68,Cu 4 [1036,300,4190,362,8814,374,5506]),(69,Cu 120 [40708,7724,114526]),(70,Cu 1 [516]),(71,Cu 1 [516]),(72,Cu 1 [516]),(84,Cu 4 [1798,5388,812,9326,5762]),(85,Cu 420 [138244,111366,215051,503052,80684,161410]),(86,Cu 1260 [591364,215047,71724]),(87,Cu 4 [2308]),(88,Cu 4 [2308])])
private noncomputable def p35_m10 : TCMC := Ms (Bl 24 [R (M 3 2 1 1 false) 60 75050258530304 [0,0,5,9,10,0],R (M 5 2 1 1 false) 58 75041937031168 [0,4,0,9,10,1],R (M 6 2 1 1 false) 56 75041668595712 [0,0,0,11,10,3],R (M 9 2 1 1 false) 54 93467346731008 [0,4,4,0,13,3],R (M 10 2 1 1 false) 52 93471373262848 [0,0,0,0,13,11],R (M 17 2 1 1 false) 46 88313385975808 [0,4,5,13,0,2],R (M 18 2 1 1 false) 44 88317412507648 [0,0,0,13,0,11],R (M 33 2 1 1 false) 30 5850013892608 [0,4,5,13,2,0],R (M 34 2 1 1 false) 28 5854040424448 [0,0,6,14,4,0],R (M 65 2 1 2 false) 62 75046233116928 [0,4,4,14,14,12],R (M 65 2 1 1 true) 62 93810944114688 [0,0,0,0,24,0],R (M 66 2 1 2 false) 60 75054554615808 [0,0,6,16,14,12],R (M 66 2 1 1 true) 60 93814970646528 [0,0,24,0,0,0],R (M 67 3 0 1 false) 60 75050258530304 [0,0,4,0,11,9],R (M 69 3 0 1 false) 58 75041937031168 [0,4,0,3,9,8],R (M 70 3 0 1 false) 56 75041668595712 [0,0,0,13,3,8],R (M 73 3 0 1 false) 54 93467346731008 [0,4,0,0,11,9],R (M 74 3 0 1 false) 52 93471373262848 [0,0,5,0,10,9],R (M 76 3 0 1 false) 50 93459025231872 [0,13,0,0,9,2],R (M 81 3 0 1 false) 46 88313385975808 [0,4,4,7,0,9],R (M 82 3 0 1 false) 44 88317412507648 [0,0,2,13,0,9],R (M 84 3 0 1 false) 42 88305064476672 [0,13,0,11,0,0],R (M 88 3 0 1 false) 38 105566538039296 [0,13,4,0,0,8],R (M 97 3 0 1 false) 30 5850013892608 [0,4,5,11,4,0],R (M 98 3 0 1 false) 28 5854040424448 [0,0,6,13,5,0],R (M 100 3 0 1 false) 26 5841692393472 [0,13,0,11,0,0],R (M 104 3 0 1 false) 22 6610491539456 [0,13,5,0,6,0],R (M 112 3 0 1 false) 14 425738633216 [0,13,0,11,0,0]] [] [] [(17,Cu 1 [1040]),(18,Cu 2 [2064,1324,814]),(19,Cu 1260 [197124,1003564]),(20,Cu 1260 [340484,716844]),(33,Cu 1 [300]),(34,Cu 39 [5380,2325,1836,10074]),(35,Cu 60 [61461,55340,15414,15450,55425]),(36,Cu 12 [2052,275,290,807,14636]),(37,Cu 6 [1796,6188]),(38,Cu 60 [24580,49196]),(52,Cu 420 [15108,53779,53784,188204,647018]),(53,Cu 65 [18180,39179,11042,11047,9260,16702,22602,22618,23936]),(54,Cu 420 [199684,23059,3879,57644]),(55,Cu 6 [3588]),(56,Cu 2 [1284]),(68,Cu 16 [1796,4140,28522]),(69,Cu 420 [61444,80669,217388,645238,636033]),(70,Cu 24 [9220,3869,20780]),(71,Cu 2 [1028,1324]),(72,Cu 75 [47108,32812]),(84,Cu 75 [23556,16428]),(85,Cu 75 [31748,2092]),(86,Cu 1 [516]),(87,Cu 1 [516]),(88,Cu 1 [516])])
private noncomputable def p35_m11 : TCMC := Ms (Bl 24 [R (M 3 2 1 1 false) 60 75050258530304 [0,0,0,9,9,7],R (M 5 2 1 1 false) 58 75041937031168 [0,0,0,9,7,9],R (M 6 2 1 1 false) 56 75041668595712 [0,0,0,9,7,9],R (M 9 2 1 1 false) 54 93467346731008 [0,0,7,0,9,9],R (M 10 2 1 1 false) 52 93471373262848 [0,0,7,0,9,9],R (M 17 2 1 1 false) 46 88313385975808 [0,0,7,9,0,9],R (M 18 2 1 1 false) 44 88317412507648 [0,0,7,9,0,9],R (M 33 2 1 1 false) 30 5850013892608 [0,0,7,9,9,0],R (M 34 2 1 1 false) 28 5854040424448 [0,0,7,9,9,0],R (M 67 3 0 1 false) 60 75050258530304 [0,0,0,9,9,7],R (M 69 3 0 1 false) 58 75041937031168 [0,0,0,9,7,9],R (M 70 3 0 1 false) 56 75041668595712 [0,0,0,9,7,9],R (M 73 3 0 1 false) 54 93467346731008 [0,0,7,0,9,9],R (M 74 3 0 1 false) 52 93471373262848 [0,0,7,0,9,9],R (M 76 3 0 1 false) 50 93459025231872 [0,9,0,0,7,9],R (M 81 3 0 1 false) 46 88313385975808 [0,0,7,9,0,9],R (M 82 3 0 1 false) 44 88317412507648 [0,0,7,9,0,9],R (M 84 3 0 1 false) 42 88305064476672 [0,9,0,7,0,9],R (M 88 3 0 1 false) 38 105566538039296 [0,9,7,0,0,9],R (M 97 3 0 1 false) 30 5850013892608 [0,0,7,9,9,0],R (M 98 3 0 1 false) 28 5854040424448 [0,0,7,9,9,0],R (M 100 3 0 1 false) 26 5841692393472 [0,9,0,9,7,0],R (M 104 3 0 1 false) 22 6610491539456 [0,9,7,0,9,0],R (M 112 3 0 1 false) 14 425738633216 [0,9,7,9,0,0]] [] [] [(17,Cu 1 []),(18,Cu 1260 [125444,716844]),(19,Cu 6 [1284,2092]),(20,Cu 4 [1284,556]),(34,Cu 120 [13060,4396,123718]),(35,Cu 60 [13316,3613,3618,3623,5676]),(36,Cu 4 [1284]),(37,Cu 4 [1284]),(38,Cu 4 [1284]),(52,Cu 19 [6148,2092,874]),(53,Cu 2 [772]),(54,Cu 1 [516]),(55,Cu 1 [516]),(56,Cu 1 [516]),(68,Cu 60 [19460,531,6700]),(69,Cu 2 [772]),(70,Cu 1 [516]),(71,Cu 1 [516]),(72,Cu 1 [516]),(84,Cu 139 [45316,792,15404]),(85,Cu 2 [772]),(86,Cu 1 [516]),(87,Cu 1 [516]),(88,Cu 1 [516])])
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private theorem rfl_p35 : cPr 7 0 11 3 (fun i => match i with | 0 => 3 | 1 => 2 | 2 => 2 | 3 => 1 | 4 => 1 | 5 => 1 | _ => 1) (fun i => match i with | 0 => 11 | 1 => 7 | 2 => 6 | 3 => 3 | 4 => 3 | 5 => 3 | _ => 3) (fun i => match i with | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | _ => 0) p35_b0 [p35_m0,p35_m1,p35_m2,p35_m3,p35_m4,p35_m5,p35_m6,p35_m7,p35_m8,p35_m9,p35_m10,p35_m11] = true := Eq.refl true
private noncomputable def p39_b0 : List (ℕ × ℕ) := [(13,0),(36,0),(12,0),(78,36),(156,84),(12,0),(4,0),(15,0),(10,0),(3,0),(10,0),(13,10),(6,0),(4,0),(50,12),(8,0),(13,8),(0,0),(8,0),(40,11),(6,0),(13,6),(6,0),(0,0),(30,9),(3,0),(13,3),(3,0),(0,0),(15,6),(3,0),(13,3),(3,0),(0,0),(15,6),(3,0),(13,3),(3,0),(0,0),(15,6),(3,0),(13,3),(3,0),(0,0),(15,6),(6,0),(19,18),(10,5),(8,5),(6,0),(19,16),(10,3),(6,3),(3,0),(16,13),(10,1),(3,1),(3,0),(16,13),(10,1),(3,1),(3,0),(16,13),(10,1),(3,1),(3,0),(16,13),(10,1),(3,1),(4,0),(17,14),(8,2),(6,2),(2,0),(15,11),(8,1),(3,1),(2,0),(15,11),(8,1),(3,1),(2,0),(15,11),(8,1),(3,1),(2,0),(15,11),(8,1),(3,1),(2,0),(15,9),(6,1),(3,1),(2,0),(15,9),(6,1),(3,1),(2,0),(15,9),(6,1),(3,1),(2,0),(15,9),(6,1),(3,1),(1,0),(14,6),(3,1),(3,1),(1,0),(14,6),(3,1),(3,1),(1,0),(14,6),(3,1),(3,1),(1,0),(14,6),(3,1),(3,1),(1,0),(14,6),(3,1),(3,1),(1,0),(14,6),(3,1),(3,1)]
set_option maxRecDepth 4096 in
private noncomputable def p39_m0 : TCMC := Ms (Bl 24 [R (M 0 0 0 5 true) 63 93888828420624 [24,8,20,24,21,24],R (M 1 1 0 4 false) 62 75124081631488 [0,24,14,20,22,16],R (M 1 1 1 3 false) 62 75050797637888 [0,16,12,19,20,5],R (M 2 1 1 3 false) 61 75054572511488 [12,0,14,17,13,16],R (M 3 2 1 1 false) 60 75050258530304 [0,0,8,4,0,12],R (M 4 1 0 4 false) 59 75110945071120 [24,24,0,24,24,0],R (M 5 2 0 2 false) 58 75042206584832 [0,16,0,11,11,10],R (M 5 2 1 1 false) 58 75041937031168 [0,4,0,1,10,9],R (M 6 2 1 1 false) 57 75041685372928 [12,0,0,2,0,10],R (M 8 1 0 4 false) 55 93471930253840 [24,24,24,0,24,0],R (M 9 2 0 2 false) 54 93467616280832 [0,8,12,0,19,10],R (M 9 2 1 1 false) 54 93467346731008 [0,0,7,0,17,0],R (M 10 2 1 1 false) 53 93471390040064 [0,0,12,0,2,10],R (M 12 2 0 2 false) 51 93458774687760 [24,24,0,0,24,0],R (M 16 1 0 4 false) 47 88317969314320 [24,24,24,24,0,0],R (M 17 2 0 2 false) 46 88313655464192 [0,8,9,18,0,13],R (M 17 2 1 1 false) 46 88313385975808 [0,8,4,0,0,12],R (M 18 2 1 1 false) 45 88317429284864 [12,0,0,12,0,0],R (M 20 2 0 2 false) 43 88304813871120 [24,24,0,24,0,0],R (M 24 2 0 2 false) 39 105566287429904 [24,24,24,0,0,0],R (M 32 1 0 4 false) 31 5854594282000 [24,24,24,24,0,0],R (M 33 2 0 2 false) 30 5850282397952 [0,16,7,16,9,0],R (M 33 2 1 1 false) 30 5850013892608 [0,8,0,0,16,0],R (M 34 2 1 1 false) 29 5854057201664 [0,0,7,14,3,0],R (M 36 2 0 2 false) 27 5841440804880 [24,24,0,24,0,0],R (M 40 2 0 2 false) 23 6610239947024 [24,24,24,0,0,0],R (M 48 2 0 2 false) 15 425486979344 [24,24,24,0,0,0],R (M 64 1 0 5 false) 63 75123831091728 [24,24,24,24,24,0],R (M 65 2 0 3 false) 62 75050797637888 [0,16,9,15,18,14],R (M 65 2 1 2 false) 62 75046233116928 [0,8,0,15,13,12],R (M 66 2 1 2 false) 61 75050276425984 [12,0,8,5,10,13],R (M 68 2 0 3 false) 59 75041956044816 [24,24,0,24,24,0],R (M 69 3 0 1 false) 58 75041937031168 [0,0,0,8,8,8],R (M 72 2 0 3 false) 55 93467365736976 [24,24,24,0,24,0],R (M 73 3 0 1 false) 54 93467346731008 [0,0,7,0,16,1],R (M 76 3 0 1 false) 51 93458773573632 [24,24,0,0,24,0],R (M 80 2 0 3 false) 47 88313404858896 [24,24,24,24,0,0],R (M 81 3 0 1 false) 46 88313385975808 [0,8,9,0,0,7],R (M 84 3 0 1 false) 43 88304812818432 [24,24,0,24,0,0],R (M 88 3 0 1 false) 39 105566286381056 [24,24,24,0,0,0],R (M 96 2 0 3 false) 31 5850030809616 [24,24,24,24,0,0],R (M 97 3 0 1 false) 30 5850013892608 [0,8,0,1,15,0],R (M 100 3 0 1 false) 27 5841440735232 [24,24,0,24,0,0],R (M 104 3 0 1 false) 23 6610239881216 [24,24,24,0,0,0],R (M 112 3 0 1 false) 15 425486974976 [24,24,24,0,0,0]] [] [] [(1,Cu 1 [3083,3118,6274]),(2,Cu 1 [3083,3118]),(17,Cu 1 [1040,5166,1094,7298]),(18,Cu 1 [6190,2122,2126,10370]),(19,Cu 6 [12294,16430,12358,4170,4174,4178,41090]),(20,Cu 1 [2054,2094,1094,1098,1102,1106,1154]),(33,Cu 1 []),(34,Cu 1 [4398,1094,862,1378,7554]),(35,Cu 1 [1547,2069,1070,1606,6274]),(36,Cu 1 [1547,2069,1070,1606]),(37,Cu 267 [80644,231179,6173,6178,6183,57900,564526,150598]),(38,Cu 375 [134404,134411,73757,73762,73767,138796,504622]),(52,Cu 1 [3339,1094,2890,1114,6018]),(53,Cu 2 [5387,6986,866,2662,2434]),(54,Cu 189 [56580,313355,2082,32812,410186]),(55,Cu 189 [93444,11298,11303,66092,290350,78410]),(56,Cu 360 [194564,71448,25634,25639,162092,267310]),(68,Cu 23 [3844,41995,22598,68682,179330]),(69,Cu 2 [3851,8526,2914,898]),(70,Cu 264 [76804,187403,25373,59692,718926]),(71,Cu 44 [19972,2566,10013,16684,22574,45646]),(72,Cu 199 [108548,16408,58397,97324,55374]),(84,Cu 60 [18948,4619,1836,3634,15426,4682,50778,1130,307330]),(85,Cu 37 [11780,812,36398,14390,1350,2890,19034,4190,8290]),(86,Cu 1 [516]),(87,Cu 1 [516]),(88,Cu 1 [516])])
set_option maxRecDepth 4096 in
private noncomputable def p39_m1 : TCMC := Ms (Bl 24 [R (M 1 1 0 4 false) 62 75124081631488 [0,20,17,22,22,15],R (M 1 1 1 3 false) 62 75050797637888 [0,8,17,15,20,12],R (M 2 1 1 3 false) 61 75054572511488 [12,0,17,15,15,14],R (M 3 2 1 1 false) 60 75050258530304 [0,0,4,11,5,4],R (M 4 1 0 4 false) 59 75110945071120 [24,24,0,24,24,0],R (M 5 2 0 2 false) 58 75042206584832 [0,8,0,11,17,12],R (M 5 2 1 1 false) 58 75041937031168 [0,0,0,4,9,11],R (M 6 2 1 1 false) 57 75041685372928 [3,0,0,0,10,11],R (M 8 1 0 4 false) 55 93471930253840 [24,24,24,0,24,0],R (M 9 2 0 2 false) 54 93467616280832 [0,8,14,0,14,12],R (M 9 2 1 1 false) 54 93467346731008 [0,0,0,0,13,11],R (M 10 2 1 1 false) 53 93471390040064 [11,0,0,0,11,2],R (M 12 2 0 2 false) 51 93458774687760 [24,24,0,0,24,0],R (M 16 1 0 4 false) 47 88317969314320 [24,24,24,24,0,0],R (M 17 2 0 2 false) 46 88313655464192 [0,3,14,19,0,12],R (M 17 2 1 1 false) 46 88313385975808 [0,0,14,0,0,10],R (M 18 2 1 1 false) 45 88317429284864 [5,0,0,8,0,11],R (M 20 2 0 2 false) 43 88304813871120 [24,24,0,24,0,0],R (M 24 2 0 2 false) 39 105566287429904 [24,24,24,0,0,0],R (M 32 1 0 4 false) 31 5854594282000 [24,24,24,24,0,0],R (M 33 2 0 2 false) 30 5850282397952 [0,5,11,14,18,0],R (M 33 2 1 1 false) 30 5850013892608 [0,0,10,14,0,0],R (M 34 2 1 1 false) 29 5854057201664 [11,0,11,0,2,0],R (M 36 2 0 2 false) 27 5841440804880 [24,24,0,24,0,0],R (M 40 2 0 2 false) 23 6610239947024 [24,24,24,0,0,0],R (M 48 2 0 2 false) 15 425486979344 [24,24,24,0,0,0],R (M 64 1 0 5 false) 63 75123831091728 [24,24,24,24,24,0],R (M 64 1 0 4 true) 63 93815527649808 [0,24,0,24,24,24],R (M 65 2 0 3 false) 62 75050797637888 [0,8,17,15,20,12],R (M 65 2 1 2 false) 62 75046233116928 [0,4,0,15,18,11],R (M 66 2 1 2 false) 60 75054554615808 [0,0,17,13,7,11],R (M 68 2 0 3 false) 58 75110927175680 [0,24,0,24,24,0],R (M 69 3 0 1 false) 58 75041937031168 [0,4,0,11,0,9],R (M 72 2 0 3 false) 54 93471912362240 [0,24,24,0,24,0],R (M 73 3 0 1 false) 54 93467346731008 [0,4,14,0,6,0],R (M 76 3 0 1 false) 50 93458756796416 [0,24,0,0,24,0],R (M 80 2 0 3 false) 46 88317951484160 [0,24,24,24,0,0],R (M 81 3 0 1 false) 46 88313385975808 [0,3,0,16,0,5],R (M 84 3 0 1 false) 42 88304796041216 [0,24,0,24,0,0],R (M 88 3 0 1 false) 38 105566269603840 [0,24,24,0,0,0],R (M 96 2 0 3 false) 30 5854577434880 [0,24,24,24,0,0],R (M 97 3 0 1 false) 30 5850013892608 [0,4,6,14,0,0],R (M 100 3 0 1 false) 26 5841423958016 [0,24,0,24,0,0],R (M 104 3 0 1 false) 22 6610223104000 [0,24,24,0,0,0],R (M 112 3 0 1 false) 14 425470197760 [0,24,24,0,0,0]] [] [] [(1,Cu 1 [3083,3118,6274]),(2,Cu 1 [3083,3118]),(17,Cu 1 [6190,856,380,2178]),(18,Cu 1 [6190,1358,850,2178]),(19,Cu 1 [2054,4142,3142,3202]),(20,Cu 93 [3076,282630,162832,2092,101422]),(33,Cu 1 []),(34,Cu 1 [3398,1122,3970]),(35,Cu 1 [3339,3398,346,862,7810]),(36,Cu 1 [2827,2886,602,606,610,1666]),(37,Cu 25 [5124,56587,2604,56646,2138,2142,2146]),(38,Cu 2 [772,1803,556,2606,1862]),(52,Cu 1 [1035,1098,1114,1898,3202]),(53,Cu 1 [1035,2350,2890,2138,862,2946]),(54,Cu 420 [122884,184331,7724,821806,814154,245850,76894]),(55,Cu 194 [92932,9250,9255,65068,248366,163402]),(56,Cu 400 [225284,41240,35874,35879,175916,347182]),(68,Cu 1 [518,2571,3914,1370,8322]),(69,Cu 1 [2571,842,3662,346,1122,2178]),(70,Cu 44 [12804,53771,5917,812,100430,19538]),(71,Cu 44 [19972,16669,10028,22574,43086,5202]),(72,Cu 176 [101380,3096,85789,51500,52270]),(84,Cu 6 [2052,562,2666,22146]),(85,Cu 121 [39684,40492,13618,49462,13626,4934,4938,13646,44626]),(86,Cu 60 [28676,16428]),(87,Cu 1260 [745476,57388]),(88,Cu 2 [1284])])
set_option maxRecDepth 4096 in
private noncomputable def p39_m2 : TCMC := Ms (Bl 24 [R (M 1 1 0 4 false) 62 75124081631488 [0,20,14,24,21,17],R (M 1 1 1 3 false) 62 75050797637888 [0,7,11,17,20,17],R (M 2 1 1 3 false) 60 75127570173952 [0,0,24,18,13,17],R (M 3 2 1 1 false) 60 75050258530304 [0,0,2,10,5,7],R (M 4 1 0 4 false) 59 75110945071120 [3,24,0,24,24,21],R (M 4 1 0 3 true) 59 93802641629200 [24,11,0,0,14,24],R (M 5 2 0 2 false) 58 75042206584832 [0,10,0,11,16,11],R (M 5 2 1 1 false) 58 75041937031168 [0,5,0,0,15,4],R (M 6 2 1 1 false) 56 75041668595712 [0,0,0,4,8,12],R (M 8 1 0 4 false) 55 93471930253840 [3,24,24,0,24,21],R (M 8 1 0 3 true) 55 112163626811920 [24,11,14,0,24,0],R (M 9 2 0 2 false) 54 93467616280832 [0,12,11,0,10,15],R (M 9 2 1 1 false) 54 93467346731008 [0,5,0,0,5,15],R (M 10 2 1 1 false) 52 93471373262848 [0,0,12,0,10,2],R (M 12 2 0 2 false) 50 93459026345984 [0,24,0,0,4,20],R (M 16 1 0 4 false) 47 88317969314320 [3,21,24,24,0,24],R (M 16 1 0 3 true) 47 105978873782800 [24,11,14,24,0,0],R (M 17 2 0 2 false) 46 88313655464192 [0,1,11,21,0,15],R (M 17 2 1 1 false) 46 88313385975808 [0,5,5,14,0,0],R (M 18 2 1 1 false) 44 88317412507648 [0,0,12,0,0,12],R (M 20 2 0 2 false) 42 88305065529344 [0,7,0,21,0,20],R (M 24 2 0 2 false) 38 105566539088128 [0,24,24,0,0,0],R (M 32 1 0 4 false) 31 5854594282000 [3,21,24,24,24,0],R (M 32 1 0 3 true) 31 7022825316880 [3,9,12,24,24,0],R (M 33 2 0 2 false) 30 5850282397952 [0,10,0,20,18,0],R (M 33 2 1 1 false) 30 5850013892608 [0,0,10,14,0,0],R (M 34 2 1 1 false) 28 5854040424448 [0,0,12,2,10,0],R (M 36 2 0 2 false) 26 5841692463104 [0,20,0,4,24,0],R (M 40 2 0 2 false) 22 6610491605248 [0,22,24,0,2,0],R (M 48 2 0 2 false) 14 425738637568 [0,0,24,24,0,0],R (M 65 2 0 3 false) 62 75050797637888 [0,12,9,19,16,16],R (M 65 2 1 2 false) 62 75046233116928 [0,5,0,12,15,16],R (M 66 2 1 2 false) 60 75054554615808 [0,0,12,10,10,16],R (M 68 2 0 3 false) 58 75110927175680 [0,24,0,22,6,20],R (M 69 3 0 1 false) 58 75041937031168 [0,0,0,12,12,0],R (M 72 2 0 3 false) 54 93471912362240 [0,24,1,0,24,23],R (M 73 3 0 1 false) 54 93467346731008 [0,5,9,0,10,0],R (M 76 3 0 1 false) 50 93458756796416 [0,0,0,0,20,4],R (M 80 2 0 3 false) 46 88317951484160 [0,24,24,1,0,23],R (M 81 3 0 1 false) 46 88313385975808 [0,0,8,16,0,0],R (M 84 3 0 1 false) 42 88304796041216 [0,0,0,19,0,5],R (M 88 3 0 1 false) 38 105566269603840 [0,5,0,0,0,19],R (M 96 2 0 3 false) 30 5854577434880 [0,0,24,24,24,0],R (M 97 3 0 1 false) 30 5850013892608 [0,0,0,8,16,0],R (M 100 3 0 1 false) 26 5841423958016 [0,5,0,19,0,0],R (M 104 3 0 1 false) 22 6610223104000 [0,0,22,0,2,0],R (M 112 3 0 1 false) 14 425470197760 [0,3,0,21,0,0]] [] [] [(1,Cu 1 [814,5505]),(2,Cu 31 [3076,159873]),(17,Cu 1 [1296,386]),(18,Cu 1 [1286,272,3630,582,590,594,3458]),(19,Cu 6 [19974,8750,2630,2638,5714,18562]),(20,Cu 25 [1796,81414,15888,29230,12882]),(33,Cu 1 []),(34,Cu 66 [5124,1309,1314,139846]),(35,Cu 1 [2571,533,3142,2178]),(36,Cu 1 [4107,578,2118,354,1382,4738]),(37,Cu 60 [6148,216587,56902,23130,27742,23138,23142]),(38,Cu 213 [77828,608267,13853,5666,13863,13868]),(52,Cu 2 [300,3662,3170,2158,2434]),(53,Cu 420 [30724,721926,798731,61486,15434,261198,261202,153686,844890,15462,2580610]),(54,Cu 11 [3076,16646,16438,9286,4426,6758,16514]),(55,Cu 1260 [627204,1039366,71714,71719,143404,519726,161334,430150]),(56,Cu 132 [80644,4614,22562,22567,28716]),(68,Cu 420 [30724,76806,460811,76862,261186,153670,476234,476238,76882,368726,322658,2580610]),(69,Cu 11 [2564,262,13579,33358,21378]),(70,Cu 33 [13316,1063,1068,43054,49230]),(71,Cu 159 [86020,12327,19500,199726,40014]),(72,Cu 27 [15364,4120,5149,5159,4140,6190]),(84,Cu 60 [6148,64523,73786,3138,21574,33866,86098,52314,12382,322690]),(85,Cu 60 [6148,58379,24622,30774,49210,3138,18506,119890,3158,64610]),(86,Cu 110 [44292,15148,40494,80190,112466]),(87,Cu 222 [122116,21277,21282,25644,142894]),(88,Cu 12 [7684,1821,1826,556])])
private noncomputable def p39_m3 : TCMC := Ms (Bl 60 [R (M 1 1 0 4 false) 446 76296607633408 [0,36,24,60,60,60],R (M 1 1 0 3 true) 446 93888792629248 [0,55,5,60,0,60],R (M 1 1 1 3 false) 446 75123812077568 [0,20,15,57,31,57],R (M 2 1 1 3 false) 60 75127570173952 [0,0,60,45,45,31],R (M 3 2 1 1 false) 60 75050258530304 [0,0,0,33,11,16],R (M 5 2 0 2 false) 58 75042206584832 [0,31,0,33,29,27],R (M 5 2 1 1 false) 58 75041937031168 [0,0,0,32,28,0],R (M 6 2 1 1 false) 56 75041668595712 [0,0,0,19,26,15],R (M 9 2 0 2 false) 438 93471911247872 [0,16,0,0,53,51],R (M 9 2 1 1 false) 438 93467346731008 [0,0,0,0,9,51],R (M 10 2 1 1 false) 52 93471373262848 [0,0,15,0,15,30],R (M 12 2 0 2 false) 50 93459026345984 [0,19,0,0,60,41],R (M 17 2 0 2 false) 430 88317950431232 [0,31,0,56,0,33],R (M 17 2 1 1 false) 430 88313385975808 [0,1,0,8,0,51],R (M 18 2 1 1 false) 44 88317412507648 [0,0,15,38,0,7],R (M 20 2 0 2 false) 42 88305065529344 [0,36,0,43,0,41],R (M 24 2 0 2 false) 422 105570834055168 [0,36,24,0,0,60],R (M 33 2 0 2 false) 414 5854577364992 [0,31,0,39,50,0],R (M 33 2 1 1 false) 414 5850013892608 [0,0,0,55,5,0],R (M 34 2 1 1 false) 28 5854040424448 [0,0,15,42,4,0],R (M 36 2 0 2 false) 26 5841692463104 [0,19,0,43,58,0],R (M 40 2 0 2 false) 406 6614786572288 [0,36,24,0,60,0],R (M 48 2 0 2 false) 398 430033604608 [0,36,24,60,0,0],R (M 65 2 0 3 false) 446 75123812077568 [0,31,24,44,29,52],R (M 65 2 1 2 false) 446 75050528083968 [0,7,0,34,28,51],R (M 66 2 1 2 false) 60 75054554615808 [0,0,24,34,37,25],R (M 68 2 0 3 false) 58 75110927175680 [0,36,0,43,60,41],R (M 69 3 0 1 false) 58 75041937031168 [0,0,0,30,26,4],R (M 72 2 0 3 false) 438 94575718891520 [0,22,38,0,60,60],R (M 73 3 0 1 false) 438 93467346731008 [0,0,0,0,44,16],R (M 76 3 0 1 false) 50 93458756796416 [0,26,0,0,0,34],R (M 80 2 0 3 false) 430 88390965923840 [0,36,24,60,0,60],R (M 81 3 0 1 false) 430 88313385975808 [0,0,0,49,0,11],R (M 84 3 0 1 false) 42 88304796041216 [0,20,0,40,0,0],R (M 88 3 0 1 false) 422 105566269603840 [0,9,0,0,0,51],R (M 96 2 0 3 false) 414 5927591874560 [0,36,24,60,60,0],R (M 97 3 0 1 false) 414 5850013892608 [0,8,0,10,42,0],R (M 100 3 0 1 false) 26 5841423958016 [0,20,0,40,0,0],R (M 104 3 0 1 false) 406 6610223104000 [0,26,24,0,11,0],R (M 112 3 0 1 false) 398 425470197760 [0,0,3,57,0,0]] [] [] [(17,Cu 24 [12317,1570,20268,62254]),(18,Cu 1 [2822,5136,1326,7554]),(19,Cu 2 [8198,8720,814,838,842,9857]),(20,Cu 29 [14596,133382,17168,112001]),(34,Cu 1 []),(35,Cu 68 [33796,6173,6178,20263,45356]),(36,Cu 1 [1035,4158,4162,1114,5214,3202]),(37,Cu 1260 [788484,1433611,358444,501818,10321982]),(38,Cu 420 [322564,345619,645178,1175102]),(52,Cu 4 [300,33898,27010]),(53,Cu 420 [153604,983051,46126,2365514,2473050,6098050]),(54,Cu 4 [1540,518,8971,22346,18266,5222]),(55,Cu 1260 [1469444,860171,286754,573479,35884,3333190,1397834,430170,860281]),(56,Cu 72 [105476,21794,43559,40236,101446]),(68,Cu 60 [21508,470027,9282,264266,3162,15466,497794]),(69,Cu 24 [11524,172811,149830,103758,368770]),(70,Cu 4 [3588,18694,10507,1614,2130,3422,30082]),(71,Cu 2 [2564,5638,285,300,3630]),(72,Cu 420 [637444,76806,84504,138269,84519,138284,384046]),(84,Cu 1 [774,3595,322,4422,6218,4186,15490]),(85,Cu 1 [3851,4422,330,334,6226,342,4194]),(86,Cu 212 [193796,186635,21277,21282,21292,946246,403282]),(87,Cu 129 [163076,32797,32802,32812,414790]),(88,Cu 1260 [1953284,390685,390690,390700,1215046])])
private noncomputable def p39_m4 : TCMC := Ms (Bn)
private noncomputable def p39_m5 : TCMC := Ms (Bl 60 [R (M 1 1 1 3 false) 62 75050797637888 [0,25,32,51,35,37],R (M 2 1 1 3 false) 60 75127570173952 [0,0,59,54,36,31],R (M 2 1 1 2 true) 60 93819266732032 [0,0,0,0,60,60],R (M 3 2 1 1 false) 60 75050258530304 [0,0,11,13,17,20],R (M 5 2 0 2 false) 58 75042206584832 [0,17,0,33,35,35],R (M 5 2 1 1 false) 58 75041937031168 [0,9,0,29,22,0],R (M 6 2 1 1 false) 56 75041668595712 [0,0,0,1,32,27],R (M 9 2 0 2 false) 54 93467616280832 [0,19,32,0,35,34],R (M 9 2 1 1 false) 54 93467346731008 [0,9,32,0,0,19],R (M 10 2 1 1 false) 52 93471373262848 [0,0,41,0,0,19],R (M 12 2 0 2 false) 50 93459026345984 [0,37,0,0,42,41],R (M 17 2 0 2 false) 46 88313655464192 [0,19,29,37,0,35],R (M 17 2 1 1 false) 46 88313385975808 [0,9,18,0,0,33],R (M 18 2 1 1 false) 44 88317412507648 [0,0,0,33,0,27],R (M 20 2 0 2 false) 42 88305065529344 [0,37,0,53,0,30],R (M 24 2 0 2 false) 38 105566539088128 [0,39,40,0,0,41],R (M 33 2 0 2 false) 30 5850282397952 [0,19,24,45,32,0],R (M 33 2 1 1 false) 30 5850013892608 [0,9,24,0,27,0],R (M 34 2 1 1 false) 28 5854040424448 [0,0,15,45,0,0],R (M 36 2 0 2 false) 26 5841692463104 [0,24,0,55,41,0],R (M 40 2 0 2 false) 22 6610491605248 [0,39,39,0,42,0],R (M 48 2 0 2 false) 14 425738637568 [0,39,26,55,0,0],R (M 65 2 0 3 false) 62 75050797637888 [0,25,32,51,35,37],R (M 65 2 1 2 false) 62 75046233116928 [0,6,0,47,32,35],R (M 66 2 1 2 false) 60 75054554615808 [0,0,41,18,32,29],R (M 68 2 0 3 false) 58 75110927175680 [0,43,0,60,42,35],R (M 69 3 0 1 false) 58 75041937031168 [0,0,0,0,31,29],R (M 72 2 0 3 false) 54 93471912362240 [0,43,59,0,35,43],R (M 73 3 0 1 false) 54 93467346731008 [0,0,29,0,31,0],R (M 76 3 0 1 false) 50 93458756796416 [0,0,0,0,38,22],R (M 80 2 0 3 false) 46 88317951484160 [0,40,59,44,0,37],R (M 81 3 0 1 false) 46 88313385975808 [0,0,0,33,0,27],R (M 84 3 0 1 false) 42 88304796041216 [0,0,0,49,0,11],R (M 88 3 0 1 false) 38 105566269603840 [0,0,25,0,0,35],R (M 96 2 0 3 false) 30 5854577434880 [0,27,51,60,42,0],R (M 97 3 0 1 false) 30 5850013892608 [0,19,24,17,0,0],R (M 100 3 0 1 false) 26 5841423958016 [0,0,0,51,9,0],R (M 104 3 0 1 false) 22 6610223104000 [0,22,0,0,38,0],R (M 112 3 0 1 false) 14 425470197760 [0,22,38,0,0,0]] [] [] [(17,Cu 6 [13840,551,18557]),(18,Cu 60 [30736,380974,104518,83018,83022,83026]),(19,Cu 420 [122884,1582096,107564,1628206]),(20,Cu 1 [772,300,3886]),(33,Cu 1 []),(34,Cu 1 [5446,862,2146,2434]),(35,Cu 1 [6923,830,5446,862,2146,10114]),(36,Cu 1 [3083,789,4662,3898,4678,862,2146,9346]),(37,Cu 65 [3076,446219,377877,797,3126,3142,127074]),(38,Cu 29 [25860,163339,2860,14662,42082]),(52,Cu 60 [3588,19244,98374,478282,174682]),(53,Cu 49 [6148,402443,1580,295754,69202,50266,169566,677506]),(54,Cu 420 [138244,2503691,34604,261182,2442314,1367134,430178,403330]),(55,Cu 120 [143876,331787,2855,41260,239690,32350]),(56,Cu 222 [340996,24344,14882,52775,164652,127534]),(68,Cu 6 [2820,1798,22539,562,578,23114,6506,55426]),(69,Cu 60 [24580,21510,39947,1586,122934,78398,241230,10846,10858,56950,10874,368769]),(70,Cu 37 [40452,7942,66315,14380,138113]),(71,Cu 48 [63492,86027,10515,27521]),(72,Cu 6 [10244]),(84,Cu 2 [1028,300,3632,6730,3178,15234]),(85,Cu 6 [2564,14347,24146,3682,5230,3702,638,42113]),(86,Cu 342 [381956,422667,1570,45356,111442,98146,1294977]),(87,Cu 24 [30724,6155,8979,24626,16769]),(88,Cu 6 [10244])])
private noncomputable def p39_m6 : TCMC := Ms (Bl 24 [R (M 1 1 1 3 false) 62 75050797637888 [0,10,12,17,17,16],R (M 1 1 1 2 true) 62 93811213668608 [0,0,0,5,22,22],R (M 3 2 1 1 false) 60 75050258530304 [0,0,2,11,3,9],R (M 5 2 0 2 false) 58 75042206584832 [0,8,0,16,10,14],R (M 5 2 1 1 false) 58 75041937031168 [0,0,0,14,10,0],R (M 6 2 1 1 false) 56 75041668595712 [0,0,0,11,4,9],R (M 9 2 0 2 false) 54 93467616280832 [0,8,10,0,16,14],R (M 9 2 1 1 false) 54 93467346731008 [0,0,0,0,11,13],R (M 10 2 1 1 false) 52 93471373262848 [0,0,11,0,4,9],R (M 12 2 0 2 false) 50 93459026345984 [0,23,0,0,10,15],R (M 17 2 0 2 false) 46 88313655464192 [0,10,11,16,0,11],R (M 17 2 1 1 false) 46 88313385975808 [0,8,11,0,0,5],R (M 18 2 1 1 false) 44 88317412507648 [0,0,11,11,0,2],R (M 20 2 0 2 false) 42 88305065529344 [0,24,0,9,0,15],R (M 24 2 0 2 false) 38 105566539088128 [0,24,8,0,0,16],R (M 33 2 0 2 false) 30 5850282397952 [0,9,11,16,12,0],R (M 33 2 1 1 false) 30 5850013892608 [0,8,0,1,15,0],R (M 34 2 1 1 false) 28 5854040424448 [0,0,3,11,10,0],R (M 36 2 0 2 false) 26 5841692463104 [0,23,0,15,10,0],R (M 40 2 0 2 false) 22 6610491605248 [0,23,10,0,15,0],R (M 48 2 0 2 false) 14 425738637568 [0,24,10,14,0,0],R (M 65 2 0 3 false) 62 75050797637888 [0,9,12,17,21,13],R (M 65 2 1 2 false) 62 75046233116928 [0,8,0,6,21,14],R (M 66 2 1 2 false) 60 75054554615808 [0,0,13,11,15,9],R (M 68 2 0 3 false) 58 75110927175680 [0,23,0,20,15,14],R (M 69 3 0 1 false) 58 75041937031168 [0,0,0,11,13,0],R (M 72 2 0 3 false) 54 93471912362240 [0,23,13,0,21,16],R (M 73 3 0 1 false) 54 93467346731008 [0,0,0,0,12,12],R (M 76 3 0 1 false) 50 93458756796416 [0,0,0,0,11,13],R (M 80 2 0 3 false) 46 88317951484160 [0,24,13,20,0,16],R (M 81 3 0 1 false) 46 88313385975808 [0,8,11,0,0,5],R (M 84 3 0 1 false) 42 88304796041216 [0,0,0,11,0,13],R (M 88 3 0 1 false) 38 105566269603840 [0,0,11,0,0,13],R (M 96 2 0 3 false) 30 5854577434880 [0,23,13,20,17,0],R (M 97 3 0 1 false) 30 5850013892608 [0,7,0,14,3,0],R (M 100 3 0 1 false) 26 5841423958016 [0,7,0,17,0,0],R (M 104 3 0 1 false) 22 6610223104000 [0,1,5,0,18,0],R (M 112 3 0 1 false) 14 425470197760 [0,0,11,13,0,0]] [] [] [(17,Cu 1 [326,1866,1922]),(18,Cu 1 [262,4398,838,586,334,594,598,2690]),(19,Cu 112 [6916,224528,7202,379694]),(20,Cu 156 [41988,12038,25616,10018,545070]),(33,Cu 1 []),(34,Cu 420 [24580,6188,1026118,43098]),(35,Cu 4 [9227,300,9286,1114,1118,1122,2434]),(36,Cu 94 [15620,139797,1821,1826,13868,8546]),(37,Cu 1260 [519684,143404]),(38,Cu 1 [516]),(52,Cu 1 [326,1354,2922,3970]),(53,Cu 420 [168964,46086,322606,322634,107608,15485,1290370]),(54,Cu 39 [16132,3847,14124,23114]),(55,Cu 6 [3332,2092]),(56,Cu 1260 [842244,143404]),(68,Cu 4 [1035,2860,7238,7242,3178,4994]),(69,Cu 420 [75524,134444,98630,546638,546654,494209]),(70,Cu 93 [38148,22572,129862,10826,2382,37761]),(71,Cu 66 [35588,13612,51526]),(72,Cu 2 [1284,556]),(84,Cu 1 [582,1354,2410,642]),(85,Cu 24 [7940,2630,32338,29057]),(86,Cu 6 [2820,3154,5505]),(87,Cu 60 [35588,17793]),(88,Cu 2 [1284])])
private noncomputable def p39_m7 : TCMC := Ms (Bl 24 [R (M 3 2 1 1 false) 60 75050258530304 [0,0,3,4,12,5],R (M 5 2 0 2 false) 58 75042206584832 [0,8,0,14,12,14],R (M 5 2 1 1 false) 58 75041937031168 [0,3,0,0,12,9],R (M 6 2 1 1 false) 56 75041668595712 [0,0,0,4,12,8],R (M 9 2 0 2 false) 54 93467616280832 [0,6,9,0,14,19],R (M 9 2 1 1 false) 54 93467346731008 [0,2,0,0,5,17],R (M 10 2 1 1 false) 52 93471373262848 [0,0,11,0,12,1],R (M 12 2 0 2 false) 50 93459026345984 [0,24,0,0,10,14],R (M 17 2 0 2 false) 46 88313655464192 [0,8,9,19,0,13],R (M 17 2 1 1 false) 46 88313385975808 [0,0,9,15,0,0],R (M 18 2 1 1 false) 44 88317412507648 [0,0,10,7,0,7],R (M 20 2 0 2 false) 42 88305065529344 [0,24,0,19,0,5],R (M 24 2 0 2 false) 38 105566539088128 [0,24,11,0,0,13],R (M 33 2 0 2 false) 30 5850282397952 [0,6,9,19,14,0],R (M 33 2 1 1 false) 30 5850013892608 [0,1,9,15,0,0],R (M 34 2 1 1 false) 28 5854040424448 [0,0,11,8,5,0],R (M 36 2 0 2 false) 26 5841692463104 [0,24,0,11,13,0],R (M 40 2 0 2 false) 22 6610491605248 [0,19,15,0,14,0],R (M 48 2 0 2 false) 14 425738637568 [0,24,15,9,0,0],R (M 65 2 0 3 false) 62 75050797637888 [0,8,9,23,14,19],R (M 65 2 0 2 true) 62 93811213668608 [0,6,18,15,9,0],R (M 65 2 1 2 false) 62 75046233116928 [0,4,0,19,12,13],R (M 66 2 1 2 false) 60 75054554615808 [0,0,11,12,12,13],R (M 68 2 0 3 false) 58 75110927175680 [0,24,0,23,11,14],R (M 68 2 0 2 true) 58 93802623733760 [0,24,0,24,0,0],R (M 69 3 0 1 false) 58 75041937031168 [0,3,0,11,10,0],R (M 72 2 0 3 false) 54 93471912362240 [0,24,15,0,14,19],R (M 72 2 0 2 true) 54 112163608920320 [0,0,24,0,24,0],R (M 73 3 0 1 false) 54 93467346731008 [0,2,8,0,0,14],R (M 76 3 0 1 false) 50 93458756796416 [0,11,0,0,10,3],R (M 80 2 0 3 false) 46 88317951484160 [0,24,15,23,0,10],R (M 80 2 0 2 true) 46 105978855952640 [0,24,24,0,0,0],R (M 81 3 0 1 false) 46 88313385975808 [0,0,0,20,0,4],R (M 84 3 0 1 false) 42 88304796041216 [0,4,0,20,0,0],R (M 88 3 0 1 false) 38 105566269603840 [0,0,12,0,0,12],R (M 96 2 0 3 false) 30 5854577434880 [0,24,15,23,10,0],R (M 96 2 0 2 true) 30 7022808469760 [0,0,24,0,24,0],R (M 97 3 0 1 false) 30 5850013892608 [0,5,8,0,11,0],R (M 100 3 0 1 false) 26 5841423958016 [0,0,0,14,10,0],R (M 104 3 0 1 false) 22 6610223104000 [0,13,0,0,11,0],R (M 112 3 0 1 false) 14 425470197760 [0,13,0,11,0,0]] [] [] [(17,Cu 1 [272,2094,330,334,344,637,386]),(18,Cu 1 [1030,4654,586,594,642]),(19,Cu 60 [9220,49158,245806]),(20,Cu 24 [6916,92206]),(33,Cu 1 []),(34,Cu 60 [3116,107590,15450,15454,15458,110721]),(35,Cu 1 [789,560,1586,1606,2433]),(36,Cu 48 [61461,11037,11042,11047,38700,29746,5190]),(37,Cu 80 [19460,15645,15650,15655,61740,26674]),(38,Cu 2 [772,285,290,295,1324]),(52,Cu 16 [1284,9260,39762,7542]),(53,Cu 224 [32772,196614,49442,49447,113196,31798,433226]),(54,Cu 408 [147204,270598,3618,3623,134188,522058]),(55,Cu 408 [196356,202758,52770,52775,183340]),(56,Cu 1260 [788484,215074,358444]),(68,Cu 2 [300,1386,1390,3702,2434]),(69,Cu 420 [184324,30790,46205,507010]),(70,Cu 420 [184324,208940,30790,239745]),(71,Cu 1 [516,556]),(72,Cu 2 [1284,556]),(84,Cu 4 [792,2092,6226,5230,1922]),(85,Cu 76 [16900,17931,24349,24364,117842,19574]),(86,Cu 80 [33540,25629,25644,18510]),(87,Cu 204 [118788,14109,10540]),(88,Cu 2 [1284])])
private noncomputable def p39_m8 : TCMC := Ms (Bl 24 [R (M 3 2 1 1 false) 60 75050258530304 [0,0,4,2,6,12],R (M 5 2 0 2 false) 58 75042206584832 [0,12,0,12,12,12],R (M 5 2 1 1 false) 58 75041937031168 [0,6,0,10,0,8],R (M 6 2 1 1 false) 56 75041668595712 [0,0,0,10,2,12],R (M 9 2 0 2 false) 54 93467616280832 [0,12,10,0,12,14],R (M 9 2 1 1 false) 54 93467346731008 [0,6,0,0,13,5],R (M 10 2 1 1 false) 52 93471373262848 [0,0,1,0,11,12],R (M 12 2 0 2 false) 50 93459026345984 [0,23,0,0,12,13],R (M 12 2 0 1 true) 50 112150722904064 [0,0,0,0,0,24],R (M 17 2 0 2 false) 46 88313655464192 [0,12,10,12,0,14],R (M 17 2 1 1 false) 46 88313385975808 [0,0,0,12,0,12],R (M 18 2 1 1 false) 44 88317412507648 [0,0,10,12,0,2],R (M 20 2 0 2 false) 42 88305065529344 [0,21,0,14,0,13],R (M 20 2 0 1 true) 42 105965969997824 [0,0,0,0,0,24],R (M 24 2 0 2 false) 38 105566539088128 [0,23,12,0,0,13],R (M 24 2 0 1 true) 38 123163019051008 [0,0,24,0,0,0],R (M 33 2 0 2 false) 30 5850282397952 [0,12,10,12,14,0],R (M 33 2 1 1 false) 30 5850013892608 [0,6,0,5,13,0],R (M 34 2 1 1 false) 28 5854040424448 [0,0,1,12,11,0],R (M 36 2 0 2 false) 26 5841692463104 [0,23,0,13,12,0],R (M 36 2 0 1 true) 26 7009923497984 [0,0,0,24,0,0],R (M 40 2 0 2 false) 22 6610491605248 [0,23,12,0,13,0],R (M 40 2 0 1 true) 22 7714298134528 [0,0,0,0,24,0],R (M 48 2 0 2 false) 14 425738637568 [0,23,12,13,0,0],R (M 48 2 0 1 true) 14 498753077248 [0,5,19,0,0,0],R (M 65 2 1 2 false) 62 75046233116928 [0,6,4,12,14,12],R (M 66 2 1 2 false) 60 75054554615808 [0,0,10,12,14,12],R (M 69 3 0 1 false) 58 75041937031168 [0,0,0,9,5,10],R (M 73 3 0 1 false) 54 93467346731008 [0,6,0,0,8,10],R (M 76 3 0 1 false) 50 93458756796416 [0,14,0,0,10,0],R (M 81 3 0 1 false) 46 88313385975808 [0,5,10,9,0,0],R (M 84 3 0 1 false) 42 88304796041216 [0,14,0,0,0,10],R (M 88 3 0 1 false) 38 105566269603840 [0,14,0,0,0,10],R (M 97 3 0 1 false) 30 5850013892608 [0,0,10,9,5,0],R (M 100 3 0 1 false) 26 5841423958016 [0,3,0,10,11,0],R (M 104 3 0 1 false) 22 6610223104000 [0,14,0,0,10,0],R (M 112 3 0 1 false) 14 425470197760 [0,14,10,0,0,0]] [] [] [(17,Cu 1 [1552,2094,3714]),(18,Cu 1 [1542,1552,2862,4482]),(19,Cu 33 [1796,48902,38160,92974]),(20,Cu 120 [28420,141318,337966]),(33,Cu 1 [300]),(34,Cu 39 [772,34581,556,59206]),(35,Cu 24 [772,43797,797,802,807,812,9266,8518]),(36,Cu 420 [61444,138269,122914,3879,42284,476210,568390]),(37,Cu 12 [3076,5661,6690,1831,2348]),(38,Cu 12 [5124,3869,4386]),(52,Cu 19 [2052,10520,11052]),(53,Cu 60 [23556,6690,4903,4908]),(54,Cu 190 [78852,7970,129575,7980,18478]),(55,Cu 1 [516,551]),(56,Cu 2 [1284,551]),(68,Cu 60 [18456,30764,18510,92270]),(69,Cu 460 [147460,66333,66343,154156,233550]),(70,Cu 1 [516]),(71,Cu 1 [516,551]),(72,Cu 2 [1284,551]),(84,Cu 1 [3178]),(85,Cu 420 [184324,30790,460930]),(86,Cu 238 [104452,33304,4381,4386,476206]),(87,Cu 1260 [552964,631576,23069,23074,699438]),(88,Cu 1 [516,536])])
private noncomputable def p39_m9 : TCMC := Ms (Bl 24 [R (M 3 2 1 1 false) 60 75050258530304 [0,0,2,8,8,6],R (M 5 2 0 2 false) 58 75042206584832 [0,11,0,16,8,13],R (M 5 2 0 1 true) 58 93802622615552 [0,15,0,9,0,0],R (M 5 2 1 1 false) 58 75041937031168 [0,4,0,15,5,0],R (M 6 2 1 1 false) 56 75041668595712 [0,0,0,10,7,7],R (M 9 2 0 2 false) 54 93467616280832 [0,11,7,0,17,13],R (M 9 2 0 1 true) 54 112163607805952 [0,15,0,0,0,9],R (M 9 2 1 1 false) 54 93467346731008 [0,4,7,0,0,13],R (M 10 2 1 1 false) 52 93471373262848 [0,0,7,0,16,1],R (M 17 2 0 2 false) 46 88313655464192 [0,11,7,17,0,13],R (M 17 2 0 1 true) 46 105978854899712 [0,0,0,0,0,24],R (M 17 2 1 1 false) 46 88313385975808 [0,4,4,16,0,0],R (M 18 2 1 1 false) 44 88317412507648 [0,0,7,5,0,12],R (M 33 2 0 2 false) 30 5850282397952 [0,7,7,17,17,0],R (M 33 2 0 1 true) 30 7022808399872 [0,11,13,0,0,0],R (M 33 2 1 1 false) 30 5850013892608 [0,0,7,1,16,0],R (M 34 2 1 1 false) 28 5854040424448 [0,0,7,11,6,0],R (M 65 2 1 2 false) 62 75046233116928 [0,4,0,16,16,12],R (M 66 2 1 2 false) 60 75054554615808 [0,0,9,11,16,13],R (M 69 3 0 1 false) 58 75041937031168 [0,4,0,14,6,0],R (M 73 3 0 1 false) 54 93467346731008 [0,0,1,0,13,10],R (M 76 3 0 1 false) 50 93458756796416 [0,11,0,0,6,7],R (M 81 3 0 1 false) 46 88313385975808 [0,4,0,14,0,6],R (M 84 3 0 1 false) 42 88304796041216 [0,11,0,13,0,0],R (M 88 3 0 1 false) 38 105566269603840 [0,11,4,0,0,10],R (M 97 3 0 1 false) 30 5850013892608 [0,0,0,14,10,0],R (M 100 3 0 1 false) 26 5841423958016 [0,7,0,13,4,0],R (M 104 3 0 1 false) 22 6610223104000 [0,7,4,0,14,0],R (M 112 3 0 1 false) 14 425470197760 [0,6,5,13,0,0]] [] [] [(17,Cu 6 [300,10030,6226]),(18,Cu 1 [1798,1106,1153]),(19,Cu 2 [260,3846,338,1665]),(20,Cu 1 [260,1286,641]),(33,Cu 1 []),(34,Cu 420 [55300,13853,13863,310342]),(35,Cu 166 [10244,225813,61223,21292]),(36,Cu 204 [63492,42791,6444]),(37,Cu 6 [2564]),(38,Cu 1 [516]),(52,Cu 56 [27659,280,3884,99406,14422,5226,104558,5238,118914]),(53,Cu 1 [260,816,2122,346]),(54,Cu 579 [268036,29986,30508,375626]),(55,Cu 6 [3588]),(56,Cu 2 [1284]),(68,Cu 1 [260,556,354]),(69,Cu 60 [10500,4870,34059,34126,138334]),(70,Cu 11 [4100,4125,4135,4140]),(71,Cu 6 [3588]),(72,Cu 2 [1284]),(84,Cu 60 [55302,13080,26924,92278]),(85,Cu 60 [21508,5405,3884,33840,27730]),(86,Cu 212 [77828,19485,149282,40236,83030]),(87,Cu 1 [516,546]),(88,Cu 2 [1284,546])])
private noncomputable def p39_m10 : TCMC := Ms (Bl 60 [R (M 3 2 1 1 false) 60 75050258530304 [0,0,21,24,14,1],R (M 5 2 1 1 false) 58 75041937031168 [0,12,0,24,5,19],R (M 6 2 1 1 false) 56 75041668595712 [0,0,0,24,14,22],R (M 9 2 1 1 false) 54 93467346731008 [0,0,21,0,14,25],R (M 10 2 1 1 false) 52 93471373262848 [0,0,21,0,14,25],R (M 17 2 1 1 false) 46 88313385975808 [0,12,0,37,0,12],R (M 18 2 1 1 false) 44 88317412507648 [0,0,21,37,0,3],R (M 33 2 1 1 false) 30 5850013892608 [0,12,21,27,0,0],R (M 34 2 1 1 false) 28 5854040424448 [0,0,21,36,3,0],R (M 65 2 1 2 false) 62 75046233116928 [0,12,12,37,14,46],R (M 65 2 1 1 true) 62 93810944114688 [0,0,0,0,0,60],R (M 66 2 1 2 false) 60 75054554615808 [0,0,21,37,14,49],R (M 66 2 1 1 true) 60 93814970646528 [0,0,0,0,60,0],R (M 69 3 0 1 false) 58 75041937031168 [0,12,0,0,10,38],R (M 73 3 0 1 false) 54 93467346731008 [0,12,7,0,0,41],R (M 76 3 0 1 false) 50 93458756796416 [0,12,0,0,27,21],R (M 81 3 0 1 false) 46 88313385975808 [0,2,0,27,0,31],R (M 84 3 0 1 false) 42 88304796041216 [0,12,0,21,0,27],R (M 88 3 0 1 false) 38 105566269603840 [0,8,21,0,0,31],R (M 97 3 0 1 false) 30 5850013892608 [0,12,21,27,0,0],R (M 100 3 0 1 false) 26 5841423958016 [0,12,0,21,27,0],R (M 104 3 0 1 false) 22 6610223104000 [0,12,21,0,27,0],R (M 112 3 0 1 false) 14 425470197760 [0,12,21,27,0,0]] [] [] [(17,Cu 1 [3088]),(18,Cu 2 [772,784,300]),(19,Cu 1 [516]),(20,Cu 1 [516]),(33,Cu 12 [1796,6188]),(34,Cu 1 [5470,1666]),(35,Cu 26 [8452,80661,2860]),(36,Cu 4 [3332,556]),(37,Cu 1 [1028]),(38,Cu 1 [1028]),(52,Cu 12 [3588,10028,48746]),(53,Cu 92 [56836,135947,5922,5932,31536,167506,282714]),(54,Cu 44 [51204,14626,11815,14636]),(55,Cu 2 [2820]),(56,Cu 2 [2820]),(68,Cu 1 [516]),(69,Cu 60 [45060,151596]),(70,Cu 1 [1028,2092]),(71,Cu 4 [5124,6444]),(72,Cu 2 [3076,2348]),(84,Cu 52 [10244,10003,45336,135212]),(85,Cu 60 [30468,11549,145964,124790]),(86,Cu 1 [1028,2092]),(87,Cu 4 [5124,6444]),(88,Cu 2 [3076,2348])])
private noncomputable def p39_m11 : TCMC := Ms (Bl 60 [R (M 3 2 1 1 false) 60 75050258530304 [0,0,16,0,22,22],R (M 5 2 1 1 false) 58 75041937031168 [0,3,0,22,13,22],R (M 6 2 1 1 false) 56 75041668595712 [0,0,0,22,22,16],R (M 9 2 1 1 false) 54 93467346731008 [0,0,16,0,22,22],R (M 10 2 1 1 false) 52 93471373262848 [0,0,16,0,22,22],R (M 17 2 1 1 false) 46 88313385975808 [0,3,16,22,0,19],R (M 18 2 1 1 false) 44 88317412507648 [0,0,16,22,0,22],R (M 33 2 1 1 false) 30 5850013892608 [0,3,13,22,22,0],R (M 34 2 1 1 false) 28 5854040424448 [0,0,16,22,22,0],R (M 69 3 0 1 false) 58 75041937031168 [0,6,0,19,16,19],R (M 73 3 0 1 false) 54 93467346731008 [0,9,16,0,16,19],R (M 76 3 0 1 false) 50 93458756796416 [0,23,0,0,19,19],R (M 81 3 0 1 false) 46 88313385975808 [0,6,16,19,0,19],R (M 84 3 0 1 false) 42 88304796041216 [0,23,0,19,0,19],R (M 88 3 0 1 false) 38 105566269603840 [0,25,16,0,0,19],R (M 97 3 0 1 false) 30 5850013892608 [0,9,16,19,16,0],R (M 100 3 0 1 false) 26 5841423958016 [0,23,0,19,19,0],R (M 104 3 0 1 false) 22 6610223104000 [0,25,16,0,19,0],R (M 112 3 0 1 false) 14 425470197760 [0,25,16,19,0,0]] [] [] [(17,Cu 6 [4624,5932,16174]),(18,Cu 6 [1284,10284]),(19,Cu 1260 [627204,1433644]),(20,Cu 1260 [985604,716844]),(34,Cu 39 [3076,138261,1068]),(35,Cu 1260 [788484,143404]),(36,Cu 1 [772]),(37,Cu 1 [772]),(38,Cu 1 [772]),(52,Cu 4 [3332]),(53,Cu 4 [3332]),(54,Cu 4 [3332]),(55,Cu 4 [3332]),(56,Cu 4 [3332]),(68,Cu 4 [3332]),(69,Cu 4 [3332]),(70,Cu 4 [3332]),(71,Cu 4 [3332]),(72,Cu 4 [3332]),(84,Cu 4 [3332]),(85,Cu 4 [3332]),(86,Cu 4 [3332]),(87,Cu 4 [3332]),(88,Cu 4 [3332])])
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private theorem rfl_p39 : cPr 7 0 11 3 (fun i => match i with | 0 => 3 | 1 => 2 | 2 => 2 | 3 => 1 | 4 => 1 | 5 => 1 | _ => 1) (fun i => match i with | 0 => 10 | 1 => 8 | 2 => 6 | 3 => 3 | 4 => 3 | 5 => 3 | _ => 3) (fun i => match i with | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | _ => 0) p39_b0 [p39_m0,p39_m1,p39_m2,p39_m3,p39_m4,p39_m5,p39_m6,p39_m7,p39_m8,p39_m9,p39_m10,p39_m11] = true := Eq.refl true
set_option maxRecDepth 4096 in
private theorem rfl_range : tcCheckRange 7 8 3 53687931 53687949 [] [53687931,53687946] = true := Eq.refl true

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro L L3 hsize hlin hcov hMcore hgeLo hle13 hW12 hb4 hn4 hno34 f wc hf hsurj hfw hsort ⟨hlo, hhi⟩
  have hmem := tc_wcode_mem_targets L hb4 hno34 8 3 53687931 53687949 hgeLo hle13 hn4 f hf hsurj hsort [] [53687931,53687946] hlo hhi (fun _ h => nomatch h) rfl_range
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hwc | hwc
  · exact close_wc_k7 L hsize hlin hcov hb4 hW12 hno34 hMcore 3 hn4 (Or.inl rfl) hle13 f hf hsurj hfw 53687931 hwc 6 11 (fun i => match i with | 0 => 3 | 1 => 2 | 2 => 2 | 3 => 1 | 4 => 1 | 5 => 1 | _ => 1) (fun i => match i with | 0 => 11 | 1 => 7 | 2 => 6 | 3 => 3 | 4 => 3 | 5 => 3 | _ => 3) (fun i => match i with | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | _ => 0) (Eq.refl true) p35_b0 [p35_m0,p35_m1,p35_m2,p35_m3,p35_m4,p35_m5,p35_m6,p35_m7,p35_m8,p35_m9,p35_m10,p35_m11] rfl_p35 (fun h => nomatch h)
  · exact close_wc_k7 L hsize hlin hcov hb4 hW12 hno34 hMcore 3 hn4 (Or.inl rfl) hle13 f hf hsurj hfw 53687946 hwc 6 11 (fun i => match i with | 0 => 3 | 1 => 2 | 2 => 2 | 3 => 1 | 4 => 1 | 5 => 1 | _ => 1) (fun i => match i with | 0 => 10 | 1 => 8 | 2 => 6 | 3 => 3 | 4 => 3 | 5 => 3 | _ => 3) (fun i => match i with | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | _ => 0) (Eq.refl true) p39_b0 [p39_m0,p39_m1,p39_m2,p39_m3,p39_m4,p39_m5,p39_m6,p39_m7,p39_m8,p39_m9,p39_m10,p39_m11] rfl_p39 (fun h => nomatch h)
