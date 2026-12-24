import OMAReductions.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1
namespace PB
def _y (m:Nat):Nat :=
 (Nat.land m 1)+(Nat.land (Nat.shiftRight m 1) 1)+(Nat.land (Nat.shiftRight m 2) 1)+(Nat.land (Nat.shiftRight m 3) 1) +
 (Nat.land (Nat.shiftRight m 4) 1)+(Nat.land (Nat.shiftRight m 5) 1)+(Nat.land (Nat.shiftRight m 6) 1)+(Nat.land (Nat.shiftRight m 7) 1) +
 (Nat.land (Nat.shiftRight m 8) 1)+(Nat.land (Nat.shiftRight m 9) 1)+(Nat.land (Nat.shiftRight m 10) 1)+(Nat.land (Nat.shiftRight m 11) 1) +
 (Nat.land (Nat.shiftRight m 12) 1)+(Nat.land (Nat.shiftRight m 13) 1)+(Nat.land (Nat.shiftRight m 14) 1)+(Nat.land (Nat.shiftRight m 15) 1)
def _b:List Nat → Nat → Nat
 | [],_ => 0
 | x :: _,0 => x
 | _ :: xs,i+1 => _b xs i
private theorem _jZ : @Eq (List Nat → Nat → Nat) (_b) (fun l i => List.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun x _ ih j => Nat.rec (motive := fun _ => Nat) x (fun k _ => ih k) j) l i) := by funext l i; induction l generalizing i with | nil => rfl | cons x xs ih => cases i with | zero => rfl | succ i => simp only [_b, ih]
def _iK:List Nat → List Nat → Bool
 | [],[] => true
 | x :: xs,y :: ys => Nat.beq x y && _iK xs ys
 | _,_ => false
private theorem _jE:@Eq (List Nat → List Nat → Bool) (_iK) (fun a b =>
  List.rec (motive:=fun _ => List Nat → Bool)
    (fun b => match b with | [] => true | _ :: _ => false)
    (fun x _ ih b => match b with | [] => false | y :: ys => Nat.beq x y && ih ys) a b) := by funext a b; induction a generalizing b with | nil => cases b <;> rfl | cons x xs ih => cases b <;> simp only [_iK, ih]
def _bI (x:List Nat):List (List Nat) → Bool
 | [] => false
 | y :: ys => if _iK x y then true else _bI x ys
private theorem _iL : @Eq (List Nat → List (List Nat) → Bool) (_bI) (fun x ys => List.rec (motive := fun _ => Bool) false (fun y _ ih => if _iK x y then true else ih) ys) := by funext x ys; induction ys with | nil => rfl | cons y ys ih => simp only [_bI, ih]
def _ba (x:Nat):List Nat → List Nat
 | [] => [x]
 | y :: ys =>
  if Nat.beq x y then y :: ys
  else if Nat.ble x y then x :: y :: ys
  else y :: _ba x ys
private theorem _io : @Eq (Nat → List Nat → List Nat) (_ba) (fun x ys => List.rec (motive := fun _ => List Nat) [x] (fun y ys ih => if Nat.beq x y then y :: ys else if Nat.ble x y then x :: y :: ys else y :: ih) ys) := by funext x ys; induction ys with | nil => rfl | cons y ys ih => simp only [_ba, ih]
def _aj:List Nat → List Nat
 | [] => []
 | x :: xs => _ba x (_aj xs)
private theorem _jc : @Eq (List Nat → List Nat) (_aj) (fun xs => List.rec (motive := fun _ => List Nat) [] (fun x _ ih => _ba x ih) xs) := by funext xs; induction xs with | nil => rfl | cons x xs ih => simp only [_aj, ih]
def _ah (mask:Nat):Nat → List Nat → List (Nat × Nat)
 | _,[] => []
 | i,b :: bs =>
  if Nat.beq (Nat.land (Nat.shiftRight mask i) 1) 1 then
   (i,b) :: _ah mask (i+1) bs
  else _ah mask (i+1) bs
private theorem _gY : @Eq (Nat → Nat → List Nat → List (Nat × Nat)) (_ah) (fun mask i bs => List.rec (motive := fun _ => Nat → List (Nat × Nat)) (fun _ => []) (fun b _ ih j => if Nat.beq (Nat.land (Nat.shiftRight mask j) 1) 1 then (j, b) :: ih (j + 1) else ih (j + 1)) bs i) := by funext mask i bs; induction bs generalizing i with | nil => rfl | cons b bs ih => simp only [_ah, ih]
def _aw:List (Nat × Nat) → Bool
 | [] => true
 | (a,ba) :: rest =>
  (rest.all fun (b,bb) =>
   Nat.beq (Nat.land (Nat.shiftRight bb a) 1) 1 ||
   Nat.beq (Nat.land (Nat.shiftRight ba b) 1) 1) &&
  _aw rest
private theorem _hh:@Eq (List (Nat × Nat) → Bool) (_aw) (fun ps =>
  List.rec (motive:=fun _ => Bool) true
    (fun (a,ba) rest ih =>
      (rest.all fun (b,bb) =>
        Nat.beq (Nat.land (Nat.shiftRight bb a) 1) 1 ||
        Nat.beq (Nat.land (Nat.shiftRight ba b) 1) 1) && ih) ps) := by funext ps; induction ps with | nil => rfl | cons p ps ih => rcases p with ⟨a, ba⟩; simp only [_aw, ih]
def _G (below:List Nat) (mask:Nat):Bool :=
 _aw (_ah mask 0 below)
def _n:Nat → Nat → List Nat
 | 0,_ => []
 | k+1,s => s :: _n k (s+1)
private theorem _jd : @Eq (Nat → Nat → List Nat) (_n) (fun k s => Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => []) (fun _ ih s => s :: ih (s + 1)) k s) := by funext k s; induction k generalizing s with | zero => rfl | succ k ih => simp only [_n, ih]
def _a4:List Nat → Nat → Nat → List Nat
 | [],_,_ => []
 | x :: xs,0,mask => Nat.lor x mask :: xs
 | x :: xs,i+1,mask => x :: _a4 xs i mask
private theorem _jx : @Eq (List Nat → Nat → Nat → List Nat) (_a4) (fun l i mask => List.rec (motive := fun _ => Nat → List Nat) (fun _ => []) (fun x xs ih j => Nat.rec (motive := fun _ => List Nat) (Nat.lor x mask :: xs) (fun k _ => x :: ih k) j) l i) := by funext l i mask; induction l generalizing i with | nil => rfl | cons x xs ih => cases i with | zero => rfl | succ i => simp only [_a4, ih]
def _aB (rB s0 s1 s2 _g:Nat) (below:List Nat):List Nat :=
 let _ju := (Nat.shiftLeft 1 _g) - 1
 let req0 := (_n _g 0).map fun v =>
  Nat.xor (Nat.land (_b below v) _ju) (Nat.shiftLeft 1 v)
 let req1 := if Nat.ble 2 _g then _a4 req0 1 1 else req0
 let req2 := if Nat.beq s0 3 && Nat.ble 3 _g then _a4 req1 2 2 else req1
 let req3 := if Nat.ble 1 rB then
  let lim1 := if Nat.ble _g (s0 + s1) then _g else s0 + s1
  (_n (lim1 - (s0+1)) (s0+1)).foldl (fun acc v =>
   let mv  := Nat.xor (_b below v) (Nat.shiftLeft 1 v)
   let mv1 := Nat.xor (_b below (v - 1)) (Nat.shiftLeft 1 (v - 1))
   if Nat.beq mv mv1 then _a4 acc v (Nat.shiftLeft 1 (v - 1)) else acc) req2
 else req2
 if Nat.ble 2 rB then
  let lim2 := if Nat.ble _g (s0 + s1 + s2) then _g else s0 + s1 + s2
  (_n (lim2 - (s0+s1+1)) (s0+s1+1)).foldl (fun acc v =>
   let mv  := Nat.xor (_b below v) (Nat.shiftLeft 1 v)
   let mv1 := Nat.xor (_b below (v - 1)) (Nat.shiftLeft 1 (v - 1))
   if Nat.beq mv mv1 then _a4 acc v (Nat.shiftLeft 1 (v - 1)) else acc) req3
 else req3
def _aX:Nat → Nat → List Nat → Nat → List (List Nat)
 | 0,_,_,_ => [[]]
 | fuel+1,b,req,_C =>
  (_n b 0).flatMap fun v =>
   let rv := _b req v
   if Nat.beq (Nat.land (Nat.shiftRight _C v) 1) 0 && Nat.beq (Nat.land _C rv) rv then
    (_aX fuel b req (Nat.lor _C (Nat.shiftLeft 1 v))).map (fun p => v :: p)
   else []
private theorem _je:@Eq (Nat → Nat → List Nat → Nat → List (List Nat)) (_aX) (fun fuel b req _C =>
  Nat.rec (motive:=fun _ => Nat → List (List Nat)) (fun _ => [[]])
    (fun _ ih _C =>
      (_n b 0).flatMap fun v =>
        let rv := _b req v
        if Nat.beq (Nat.land (Nat.shiftRight _C v) 1) 0 && Nat.beq (Nat.land _C rv) rv then
          (ih (Nat.lor _C (Nat.shiftLeft 1 v))).map (fun p => v :: p)
        else []) fuel _C) := by funext fuel b req _C; induction fuel generalizing _C with | zero => rfl | succ fuel ih => simp only [_aX, ih]
def _a1 (_Z _c0:Nat):Nat → List Nat → List Nat
 | _,[] => []
 | v,bv :: bs =>
  if Nat.ble (v+1) _Z || !Nat.beq (Nat.land bv _c0) _c0 then
   v :: _a1 _Z _c0 (v+1) bs
  else _a1 _Z _c0 (v+1) bs
private theorem _iM:@Eq (Nat → Nat → Nat → List Nat → List Nat) (_a1) (fun _Z _c0 v bs =>
  List.rec (motive:=fun _ => Nat → List Nat) (fun _ => [])
    (fun bv _ ih w =>
      if Nat.ble (w + 1) _Z || !Nat.beq (Nat.land bv _c0) _c0 then w :: ih (w + 1) else ih (w + 1)) bs v) := by funext _Z _c0 v bs; induction bs generalizing v with | nil => rfl | cons bv bs ih => simp only [_a1, ih]
def _bu (bv:Nat):Nat → List Nat → Nat → Nat
 | _,[],acc => acc
 | idx,_j0 :: rest,acc =>
  let acc' := if Nat.beq (Nat.land (Nat.shiftRight bv _j0) 1) 1 then
   Nat.lor acc (Nat.shiftLeft 1 idx)
  else acc
  _bu bv (idx+1) rest acc'
private theorem _jf : @Eq (Nat → Nat → List Nat → Nat → Nat) (_bu) (fun bv idx ls acc => List.rec (motive := fun _ => Nat → Nat → Nat) (fun _ a => a) (fun _j0 _ ih i a => ih (i + 1) (if Nat.beq (Nat.land (Nat.shiftRight bv _j0) 1) 1 then Nat.lor a (Nat.shiftLeft 1 i) else a)) ls idx acc) := by funext bv idx ls acc; induction ls generalizing idx acc with | nil => rfl | cons _j0 rest ih => simp only [_bu, ih]
def _ae (_Z:Nat) (below:List Nat):List Nat :=
 let _c0 := (Nat.shiftLeft 1 _Z) - 1
 let keep := _a1 _Z _c0 0 below
 keep.map fun _kF => _bu (_b below _kF) 0 keep 0
def _ej (leafKind inc0 inc1:Nat):Bool :=
 if Nat.beq leafKind 3 then Nat.ble inc0 3 && Nat.ble inc1 3
 else if Nat.beq leafKind 4 then Nat.ble inc0 4 && Nat.ble inc1 4 && (Nat.ble 4 inc0 || Nat.ble 4 inc1)
 else if Nat.beq leafKind 5 then Nat.ble 5 inc0 || Nat.ble 5 inc1
 else true
def _bL (rB depth leafKind:Nat) (_j:List Nat):Bool :=
 if Nat.beq rB 0 || !Nat.beq depth 0 || Nat.beq leafKind 0 then true
 else
  let sz := _j.length
  if Nat.beq leafKind 1 then Nat.ble sz 2
  else if Nat.beq leafKind 2 then Nat.beq sz 3 && _j.all (fun m => !Nat.beq (Nat.land m 3) 3)
  else Nat.beq sz 3 && _j.any (fun m => Nat.beq (Nat.land m 3) 3)
def _w (u v:Nat):List Nat → Bool
 | [] => false
 | x :: xs =>
  if Nat.beq x u then xs.any (Nat.beq v)
  else if Nat.beq x v then false
  else _w u v xs
private theorem _hi : @Eq (Nat → Nat → List Nat → Bool) (_w) (fun u v xs => List.rec (motive := fun _ => Bool) false (fun x xs ih => if Nat.beq x u then xs.any (Nat.beq v) else if Nat.beq x v then false else ih) xs) := by funext u v xs; induction xs with | nil => rfl | cons x xs ih => simp only [_w, ih]
def _aY (full:Nat) (below _t _aK:List Nat):List Nat → Bool
 | [] => true
 | u :: rest =>
  (rest.all fun v =>
   if Nat.beq (Nat.land (Nat.shiftRight (_b below v) u) 1) 1 then true
   else
    let dm := Nat.land (_b _t v) (Nat.xor full (_b _t u))
    let dp := Nat.land (_b _aK u) (Nat.xor full (_b _aK v))
    Nat.ble 2 (_y dm+_y dp) &&
    !(Nat.beq dm 0 && _G below dp) &&
    !(Nat.beq dp 0 && _G below dm)) &&
  _aY full below _t _aK rest
private theorem _gZ:@Eq (Nat → List Nat → List Nat → List Nat → List Nat → Bool) (_aY) (fun full below _t _aK ps =>
  List.rec (motive:=fun _ => Bool) true
    (fun u rest ih =>
      (rest.all fun v =>
        if Nat.beq (Nat.land (Nat.shiftRight (_b below v) u) 1) 1 then true
        else
          let dm := Nat.land (_b _t v) (Nat.xor full (_b _t u))
          let dp := Nat.land (_b _aK u) (Nat.xor full (_b _aK v))
          Nat.ble 2 (_y dm+_y dp) &&
          !(Nat.beq dm 0 && _G below dp) &&
          !(Nat.beq dp 0 && _G below dm)) && ih) ps) := by funext full below _t _aK ps; induction ps with | nil => rfl | cons u rest ih => simp only [_aY, ih]
def _a5 (im:Nat):List Nat → Option (List Nat)
  | [] => some []
  | c :: cs =>
    let c' := c + Nat.land im 1
    if Nat.ble 7 c' then none
    else match _a5 (Nat.shiftRight im 1) cs with
      | none => none
      | some rs => some (c' :: rs)
private theorem _i2:@Eq (Nat → List Nat → Option (List Nat)) (_a5) (fun im cs =>
  List.rec (motive:=fun _ => Nat → Option (List Nat)) (fun _ => some [])
    (fun c _ ih im =>
      let c' := c + Nat.land im 1
      if Nat.ble 7 c' then none
      else match ih (Nat.shiftRight im 1) with | none => none | some rs => some (c' :: rs)) cs im) := by funext im cs; induction cs generalizing im with | nil => rfl | cons c cs ih => simp only [_a5, ih]
def _by (m bit:Nat):List Nat → List Nat
 | [] => []
 | o :: os =>
  let o' := if Nat.beq (Nat.land m 1) 1 then Nat.lor o bit else o
  o' :: _by (Nat.shiftRight m 1) bit os
private theorem _i3 : @Eq (Nat → Nat → List Nat → List Nat) (_by) (fun m bit os => List.rec (motive := fun _ => Nat → List Nat) (fun _ => []) (fun o _ ih m => (if Nat.beq (Nat.land m 1) 1 then Nat.lor o bit else o) :: ih (Nat.shiftRight m 1)) os m) := by funext m bit os; induction os generalizing m with | nil => rfl | cons o os ih => simp only [_by, ih]
def _aH (pa bit mv im:Nat):List Nat → List Nat → (List Nat × List Nat)
 | [],_ => ([],[])
 | _,[] => ([],[])
 | rp :: rps,pd :: pds =>
  let (_hj, _hk) := _aH pa bit mv im rps pds
  if Nat.beq (Nat.land rp pa) pa && Nat.ble rp (2 * pa) && Nat.beq (Nat.land im rp) rp then
   (Nat.lor rp bit :: _hj,Nat.lor pd mv :: _hk)
  else (_hj,_hk)
private theorem _hQ:@Eq (Nat → Nat → Nat → Nat → List Nat → List Nat → (List Nat × List Nat)) (_aH) (fun pa bit mv im rps pds =>
  List.rec (motive:=fun _ => List Nat → List Nat × List Nat) (fun _ => ([],[]))
    (fun rp _ ih pds =>
      match pds with
      | [] => ([],[])
      | pd :: pds =>
        let (_hj, _hk) := ih pds
        if Nat.beq (Nat.land rp pa) pa && Nat.ble rp (2 * pa) && Nat.beq (Nat.land im rp) rp then
          (Nat.lor rp bit :: _hj,Nat.lor pd mv :: _hk)
        else (_hj, _hk)) rps pds) := by funext pa bit mv im rps pds; induction rps generalizing pds with | nil => rfl | cons rp rps ih => cases pds <;> simp only [_aH, ih]
def _M (bit mv im:Nat) :
  Nat → List Nat → List Nat → List Nat → List Nat → List Nat →
  (List Nat × List Nat × List Nat × List Nat)
 | _,[],rps,pds,trs,tds => (rps,pds,trs,tds)
 | a,ba :: bs,rps,pds,trs,tds =>
  if Nat.beq (Nat.land (Nat.shiftRight im a) 1) 0 then
   _M bit mv im (a+1) bs rps pds trs tds
  else
   let pa := Nat.shiftLeft 1 a
   let (_kI, _jF) := _aH pa bit mv im rps pds
   _M bit mv im (a+1) bs
    (Nat.lor pa bit :: rps) (Nat.lor ba mv :: pds) (_kI ++ trs) (_jF ++ tds)
private theorem _fz:@Eq (Nat → Nat → Nat → Nat → List Nat → List Nat → List Nat → List Nat → List Nat → (List Nat × List Nat × List Nat × List Nat)) (_M) (fun bit mv im a bs rps pds trs tds =>
    List.rec (motive:=fun _ => Nat → List Nat → List Nat → List Nat → List Nat → List Nat × List Nat × List Nat × List Nat)
      (fun _ rps pds trs tds => (rps,pds,trs,tds))
      (fun ba _ ih a rps pds trs tds =>
        if Nat.beq (Nat.land (Nat.shiftRight im a) 1) 0 then ih (a+1) rps pds trs tds
        else
          let pa := Nat.shiftLeft 1 a
          let (_kI, _jF) := _aH pa bit mv im rps pds
          ih (a + 1) (Nat.lor pa bit :: rps) (Nat.lor ba mv :: pds) (_kI ++ trs) (_jF ++ tds)) bs a rps pds trs tds) := by funext bit mv im a bs rps pds trs tds; induction bs generalizing a rps pds trs tds with | nil => rfl | cons ba bs ih => simp only [_M, ih]
def _Y (n full:Nat) :
  Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Nat →
  (List Nat × List Nat × List Nat × List Nat × List Nat × List Nat)
 | _,[],nb,no,rps,pds,trs,tds => (nb,no,rps,pds,trs,tds)
 | r,m :: ms,nb,no,rps,pds,trs,tds =>
  let vid := n + r
  let bit := Nat.shiftLeft 1 vid
  let mv := Nat.lor m bit
  let im := Nat.lor (Nat.xor full m) (Nat.shiftLeft ((Nat.shiftLeft 1 r) - 1) n)
  let (rps', pds', trs', tds') := _M bit mv im 0 nb rps pds trs tds
  let no' := _by m bit (no.take n) ++ (no.drop n) ++ [0]
  let nb' := nb ++ [mv]
  _Y n full (r+1) ms nb' no' rps' pds' trs' tds'
private theorem _h4:@Eq (Nat → Nat → Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Nat → (List Nat × List Nat × List Nat × List Nat × List Nat × List Nat)) (_Y) (fun n full r ms nb no rps pds trs tds =>
    List.rec (motive:=fun _ => Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Nat × List Nat × List Nat × List Nat × List Nat × List Nat)
      (fun _ nb no rps pds trs tds => (nb,no,rps,pds,trs,tds))
      (fun m _ ih r nb no rps pds trs tds =>
        let vid := n + r
        let bit := Nat.shiftLeft 1 vid
        let mv := Nat.lor m bit
        let im := Nat.lor (Nat.xor full m) (Nat.shiftLeft ((Nat.shiftLeft 1 r) - 1) n)
        let (rps', pds', trs', tds') := _M bit mv im 0 nb rps pds trs tds
        let no' := _by m bit (no.take n) ++ (no.drop n) ++ [0]
        let nb' := nb ++ [mv]
        ih (r + 1) nb' no' rps' pds' trs' tds') ms r nb no rps pds trs tds) := by funext n full r ms nb no rps pds trs tds; induction ms generalizing r nb no rps pds trs tds with | nil => rfl | cons m ms ih => simp only [_Y, ih]
def _v (rem:Nat):List Nat → Bool
 | [] => false
 | rp :: rps => if Nat.beq (Nat.land rem rp) rp then true else _v rem rps
private theorem _iN : @Eq (Nat → List Nat → Bool) (_v) (fun rem rps => List.rec (motive := fun _ => Bool) false (fun rp _ ih => if Nat.beq (Nat.land rem rp) rp then true else ih) rps) := by funext rem rps; induction rps with | nil => rfl | cons rp rps ih => simp only [_v, ih]
def _bM:List Nat → List (List Nat)
 | [] => []
 | a :: as_ => (a :: as_).map (fun b => [a,b]) ++ _bM as_
private theorem _jg : @Eq (List Nat → List (List Nat)) (_bM) (fun xs => List.rec (motive := fun _ => List (List Nat)) [] (fun a as_ ih => (a :: as_).map (fun b => [a, b]) ++ ih) xs) := by funext xs; induction xs with | nil => rfl | cons a as_ ih => simp only [_bM, ih]
def _bj (a:Nat):List Nat → List (List Nat)
 | [] => []
 | b :: bs => (b :: bs).map (fun c => [a,b,c]) ++ _bj a bs
private theorem _i4 : @Eq (Nat → List Nat → List (List Nat)) (_bj) (fun a xs => List.rec (motive := fun _ => List (List Nat)) [] (fun b bs ih => (b :: bs).map (fun c => [a, b, c]) ++ ih) xs) := by funext a xs; induction xs with | nil => rfl | cons b bs ih => simp only [_bj, ih]
def _bq:List Nat → List (List Nat)
 | [] => []
 | a :: as_ => _bj a (a :: as_) ++ _bq as_
private theorem _i5 : @Eq (List Nat → List (List Nat)) (_bq) (fun xs => List.rec (motive := fun _ => List (List Nat)) [] (fun a as_ ih => _bj a (a :: as_) ++ ih) xs) := by funext xs; induction xs with | nil => rfl | cons a as_ ih => simp only [_bq, ih]
def _b1 (_hl _g0 _h5:List Nat):List (List Nat) :=
 _hl.map (fun a => [a]) ++ _bM _g0 ++ _bq _h5
def _z:Nat → List Nat → Nat → Nat
 | _,[],acc => acc
 | i,c :: cs,acc =>
  let acc' := if Nat.beq c 6 then Nat.lor acc (Nat.shiftLeft 1 i) else acc
  _z (i+1) cs acc'
private theorem _ip : @Eq (Nat → List Nat → Nat → Nat) (_z) (fun i cs acc => List.rec (motive := fun _ => Nat → Nat → Nat) (fun _ a => a) (fun c _ ih i a => ih (i + 1) (if Nat.beq c 6 then Nat.lor a (Nat.shiftLeft 1 i) else a)) cs i acc) := by funext i cs acc; induction cs generalizing i acc with | nil => rfl | cons c cs ih => simp only [_z, ih]
def _Q (rB s0 s1 s2:Nat):Nat :=
 if Nat.beq rB 0 then s0 else if Nat.beq rB 1 then s0+s1 else s0+s1+s2
def _J (nb rps pds trs tds:List Nat) (_dA:Nat → Nat → Prop):Prop :=
 let n := nb.length
 rps.length=pds.length ∧
 (∀ idx < rps.length, ∃ b a,b < a∧a < n∧_dA b a ∧
  _b rps idx=Nat.lor (Nat.shiftLeft 1 b) (Nat.shiftLeft 1 a) ∧
  _b pds idx=Nat.lor (_b nb b) (_b nb a)) ∧
 (∀ b a,b < a → a < n → _dA b a →
  ∃ idx < rps.length,
   _b rps idx=Nat.lor (Nat.shiftLeft 1 b) (Nat.shiftLeft 1 a) ∧
   _b pds idx=Nat.lor (_b nb b) (_b nb a)) ∧
 (∀ t ∈ trs, ∃ c b a,c < b∧b < a∧a < n∧_dA c b∧_dA c a∧_dA b a ∧
  t=Nat.lor (Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 b)) (Nat.shiftLeft 1 a)) ∧
 (∀ td ∈ tds, ∃ c b a,c < b∧b < a∧a < n∧_dA c b∧_dA c a∧_dA b a ∧
  td=Nat.lor (Nat.lor (_b nb c) (_b nb b)) (_b nb a)) ∧
 (∀ c b a,c < b → b < a → a < n → _dA c b → _dA c a → _dA b a →
  Nat.lor (Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 b)) (Nat.shiftLeft 1 a) ∈ trs ∧
  Nat.lor (Nat.lor (_b nb c) (_b nb b)) (_b nb a) ∈ tds)
def _au (below pds tds:List Nat):List Nat :=
 match _aj (0 :: (below ++ pds ++ tds)) with
 | _ :: ds => ds
 | [] => []
noncomputable def W (Q:Type) [PartialOrder Q] [Fintype Q] (D:Finset Q):ℕ :=
 Nat.card {σ : ↥D ≃ Fin D.card // StrictMono σ}
noncomputable def F (Q : Type) [PartialOrder Q] [Fintype Q] (u v : Q) (D : Finset Q) : ℕ := by
 classical
 exact if hu:u ∈ D then
  (if hv:v ∈ D then
   Nat.card {σ : ↥D ≃ Fin D.card // StrictMono σ ∧ σ ⟨u,hu⟩ < σ ⟨v,hv⟩}
  else W Q D)
 else 0
noncomputable def _bl (P:Type) [PartialOrder P] [Fintype P]
  (_f7:List (P × P)):ℕ :=
 Nat.card {σ : P ≃ Fin (Fintype.card P) //
  (∀ a b:P,a < b → σ a < σ b) ∧
   ∀ c ∈ _f7, σ c.1 < σ c.2}
noncomputable def _a2 (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] (H B : Finset P) : Finset (Finset P) := by
 classical
 exact H.powerset.filter
  (fun M => B ⊆ M ∧ ∀ x ∈ M, ∀ z ∈ H,z ≤ x → z ∈ M)
def _ch (P:Type) [PartialOrder P]:ℕ → Set P
 | 0 => Set.univ
 | t+1 => _ch P t \ {x ∈ _ch P t | ∀ z ∈ _ch P t, ¬ z < x}
private theorem _jG : @Eq ((P : Type) → [PartialOrder P] → ℕ → Set P) (_ch) (fun P _ t => Nat.rec (motive := fun _ => Set P) Set.univ (fun _ s => s \ {x ∈ s | ∀ z ∈ s, ¬ z < x}) t) := by funext P _ t; induction t with | zero => rfl | succ t ih => simp only [_ch, ih]
def _d (P:Type) [PartialOrder P] (t:ℕ):Set P :=
 {x ∈ _ch P t | ∀ z ∈ _ch P t, ¬ z < x}
def _bp (P:Type) [PartialOrder P] (r:ℕ):Set P :=
 {x:P | ∃ q ≤ r,x ∈ _d P q}
def _aa (P:Type) [PartialOrder P] (r:ℕ):Set P :=
 {w:P | w ∈ _bp P r ∨ ¬ (∀ x ∈ _bp P r,x < w)}
noncomputable def _i {P : Type} [PartialOrder P] (_a : List P) (w : P) : ℕ := by
 classical
 exact ∑ i ∈ (Finset.range _a.length).filter
  (fun i => ∃ hi:i < _a.length,_a[i] < w),2 ^ i
noncomputable def _c {P : Type} [PartialOrder P] (_a : List P) : List ℕ := by
 classical
 exact (List.range _a.length).map fun j =>
  ∑ i ∈ (Finset.range _a.length).filter
   (fun i => ∃ (hi:i < _a.length) (hj:j < _a.length),_a[i] ≤ _a[j]),2 ^ i
noncomputable def _D {P : Type} [PartialOrder P] (_a : List P) : List ℕ := by
 classical
 exact (List.range _a.length).map fun i =>
  ∑ j ∈ (Finset.range _a.length).filter
   (fun j => ∃ (hi:i < _a.length) (hj:j < _a.length),_a[i] < _a[j]),2 ^ j
noncomputable def _u {P : Type} [PartialOrder P] (_a : List P) : List ℕ := by
  classical
  exact (List.range _a.length).map fun i =>
    ((Finset.range _a.length).filter
      (fun j => ∃ (hi:i < _a.length) (hj:j < _a.length),
        ¬ _a[i] ≤ _a[j] ∧ ¬ _a[j] ≤ _a[i])).card
noncomputable def _e7 {α : Type} (r : α → α → Prop) (x : α):List α → List α
  | [] => [x]
  | y :: ys => by
    classical
    exact if r x y then x :: y :: ys else y :: _e7 r x ys
private theorem _jh : @Eq ({α : Type} → (α → α → Prop) → α → List α → List α) (@_e7) (fun {α} r x ys => List.rec (motive := fun _ => List α) [x] (fun y ys ih => by classical exact if r x y then x :: y :: ys else y :: ih) ys) := by funext α r x ys; induction ys with | nil => rfl | cons y ys ih => simp only [_e7, ih]
noncomputable def _ec {α : Type} (r : α → α → Prop):List α → List α
 | [] => []
 | x :: xs => _e7 r x (_ec r xs)
private theorem _i6 : @Eq ({α : Type} → (α → α → Prop) → List α → List α) (@_ec) (fun {α} r xs => List.rec (motive := fun _ => List α) [] (fun x _ ih => _e7 r x ih) xs) := by funext α r xs; induction xs with | nil => rfl | cons x xs ih => simp only [_ec, ih]
noncomputable def _U {P : Type} [Fintype P] (r : P → P → Prop) (S : Set P) : List P := by
 classical
 exact _ec r S.toFinset.toList
def _am {P:Type} [PartialOrder P] (_a:List P) (_e:P → P → Prop) (a b:P):Prop :=
 _i _a a < _i _a b ∨
 (_i _a a=_i _a b∧_e a b)
noncomputable def _T (P:Type) [PartialOrder P] [Fintype P]
  (_e:P → P → Prop) (r:ℕ):ℕ → (List P × List P)
 | 0 =>
  let l0 := _U _e (_d P 0)
  (l0,l0)
 | t+1 =>
  let prev := (_T P _e r t).2
  let lt1 := _U (_am prev _e) (_d P (t + 1) ∩ _aa P r)
  (lt1,prev ++ lt1)
private theorem _f8:@Eq ((P:Type) → [PartialOrder P] → [Fintype P] → (P → P → Prop) → ℕ → ℕ → (List P × List P)) (_T) (fun P _ _ _e r t =>
    Nat.rec (motive:=fun _ => List P × List P)
      (let l0 := _U _e (_d P 0); (l0, l0))
      (fun u _kJ =>
        let prev := _kJ.2
        let lt1 := _U (_am prev _e) (_d P (u + 1) ∩ _aa P r)
        (lt1, prev ++ lt1)) t) := by funext P _ _ _e r t; induction t with | zero => rfl | succ t ih => simp only [_T, ih]
noncomputable def _I (P:Type) [PartialOrder P] [Fintype P]
  (_e:P → P → Prop) (r t:ℕ):List P :=
 (_T P _e r t).1
noncomputable def _k (P:Type) [PartialOrder P] [Fintype P]
  (_e:P → P → Prop) (r t:ℕ):List P :=
 (_T P _e r t).2
noncomputable def _f (P:Type) [PartialOrder P] [Fintype P]
  (_e:P → P → Prop) (r:ℕ):List P :=
 _k P _e r (Fintype.card P)
def _bo (lk:ℕ) (P:Type) [PartialOrder P] [Fintype P]:Prop :=
 let M0 : Set P := {x : P | ∀ z : P, ¬ z < x}
 let M1 : Set P := {y : P | y ∉ M0 ∧ ∀ z : P, z ∉ M0 → ¬ z < y}
 if lk=0 then M0.ncard=3
 else if lk=1 then M0.ncard=2∧M1.ncard≤2
 else if lk=2 then M0.ncard=2∧M1.ncard=3 ∧ ¬ (∃ y ∈ M1, ∀ x ∈ M0,x < y)
 else if lk=3 then M0.ncard=2∧M1.ncard=3∧(∃ y ∈ M1, ∀ x ∈ M0,x < y) ∧
  (∀ x ∈ M0,({z:P | ¬ x ≤ z ∧ ¬ z ≤ x}:Set P).ncard≤3)
 else if lk=4 then M0.ncard=2∧M1.ncard=3∧(∃ y ∈ M1, ∀ x ∈ M0,x < y) ∧
  (∀ x ∈ M0,({z:P | ¬ x ≤ z ∧ ¬ z ≤ x}:Set P).ncard≤4) ∧
  (∃ x ∈ M0,4≤({z:P | ¬ x ≤ z ∧ ¬ z ≤ x}:Set P).ncard)
 else M0.ncard=2∧M1.ncard=3∧(∃ y ∈ M1, ∀ x ∈ M0,x < y) ∧
  (∃ x ∈ M0,5≤({z:P | ¬ x ≤ z ∧ ¬ z ≤ x}:Set P).ncard)
noncomputable def _e8 {P:Type} (_a:List P) (_e:P → P → Prop) (_g:ℕ):List ℕ :=
  _ec (fun i j => ∃ (hi:i < _a.length) (hj:j < _a.length),_e _a[i] _a[j])
    (List.range _g)
noncomputable def _cq {P : Type} (_a : List P) (M : ℕ) : Finset P := by
  classical
  exact ((Finset.range _a.length).filter (fun i => M.testBit i=true)).biUnion
    (fun i => if hi:i < _a.length then {_a[i]} else ∅)
noncomputable def _fa {P:Type} [PartialOrder P] [Fintype P] (_a:List P) (M:ℕ):ℕ :=
 W P (_cq _a M)
noncomputable def _fb {P:Type} [PartialOrder P] [Fintype P] (_a:List P) (u v M:ℕ):ℕ :=
 if hu:u < _a.length then
  if hv:v < _a.length then
   F P _a[u] _a[v] (_cq _a M)
  else 0
 else 0
def _f9 (lk r:Nat) (b:List Nat):Bool :=
  let n := b.length
  let l1 := (List.range n).filter (fun i =>
    Nat.ble 2 i && Nat.ble (Nat.xor (_b b i) (Nat.shiftLeft 1 i)+1) 4)
  let _dp := if Nat.beq r 1 then 2 else 2 + l1.length
  let lrIn := if Nat.beq r 1 then l1 else
    (List.range n).filter (fun i =>
      Nat.ble _dp i && Nat.ble (Nat.xor (_b b i) (Nat.shiftLeft 1 i)+1) (Nat.shiftLeft 1 _dp))
  let cIn := lrIn.length
  let _dx := n - _dp
  let incB (i : Nat) : Nat :=
    ((List.range n).filter (fun j =>
      !Nat.beq j i &&
      Nat.beq (Nat.land (Nat.shiftRight (_b b i) j) 1) 0 &&
      Nat.beq (Nat.land (Nat.shiftRight (_b b j) i) 1) 0)).length
  let maxLr := if Nat.beq lk 1 && Nat.beq r 1 then 2 else 3
  (List.range (maxLr+1 - cIn)).all fun k =>
    if (Nat.ble 1 k && Nat.ble 7 (_dx+k - 1)) ||
       (Nat.beq lk 2 && Nat.beq r 1 && Nat.ble 1 k) ||
       lrIn.any (fun y => Nat.ble 7 (incB y+k)) then true
    else
      let _kK := if Nat.ble 1 k then k * (7 - _dx - k) else 0
      let _ld := (lrIn.map (fun y => 6 - incB y - k)).sum
      Nat.ble (n+k+_kK+_ld) 16
def _aN (lk r:Nat) (_bG:List (List Nat)):Bool :=
 _bG.all (_f9 lk r)
def _h6 {α : Type} (l:List α) (p : α → Bool):List Nat :=
 (List.range l.length).filter
  (fun i => if hi:i < l.length then p l[i] else false)
private def _p := (by have _h := (OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1.r1_b0 (((((_y, _b), (_iK, _bI)), ((_ba, _aj), (_ah, (_aw, _G)))), (((_n, _a4), (_aB, _aX)), ((_a1, _bu), (_ae, (_ej, _bL))))), ((((_w, _aY), (_a5, _by)), ((_aH, _M), (_Y, (_v, _bM)))), (((_bj, _bq), (_b1, _z)), ((_Q, _J), (_au, (_f9, _aN)))))) (Prod.ext (Prod.ext (Prod.ext (Prod.ext (Prod.ext rfl _jZ) (Prod.ext _jE _iL)) (Prod.ext (Prod.ext _io _jc) (Prod.ext _gY (Prod.ext _hh rfl)))) (Prod.ext (Prod.ext (Prod.ext _jd _jx) (Prod.ext rfl _je)) (Prod.ext (Prod.ext _iM _jf) (Prod.ext rfl (Prod.ext rfl rfl))))) (Prod.ext (Prod.ext (Prod.ext (Prod.ext _hi _gZ) (Prod.ext _i2 _i3)) (Prod.ext (Prod.ext _hQ _fz) (Prod.ext _h4 (Prod.ext _iN _jg)))) (Prod.ext (Prod.ext (Prod.ext _i4 _i5) (Prod.ext rfl _ip)) (Prod.ext (Prod.ext rfl rfl) (Prod.ext rfl (Prod.ext rfl rfl)))))) ((((W, (F, _bl)), (_a2, (_ch, _d))), ((_bp, (_aa, (@_i))), (((@_c), (@_D)), ((@_u), (@_e7))))), ((((@_ec), ((@_U), (@_am))), (_T, (_I, _k))), ((_f, (_bo, (@_e8))), (((@_cq), (@_fa)), ((@_fb), (@_h6)))))) (Prod.ext (Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl rfl)) (Prod.ext rfl (Prod.ext _jG rfl))) (Prod.ext (Prod.ext rfl (Prod.ext rfl rfl)) (Prod.ext (Prod.ext rfl rfl) (Prod.ext rfl _jh)))) (Prod.ext (Prod.ext (Prod.ext _i6 (Prod.ext rfl rfl)) (Prod.ext _f8 (Prod.ext rfl rfl))) (Prod.ext (Prod.ext rfl (Prod.ext rfl rfl)) (Prod.ext (Prod.ext rfl rfl) (Prod.ext rfl rfl)))))); dsimp only at _h; exact _h)
structure _bN where
 mask:Nat
 w:Nat
 phi:Nat
def _bz (target:Nat):List _bN → (Nat × Nat)
 | [] => (0,0)
 | h :: hs => if Nat.beq h.mask target then (h.w,h.phi) else _bz target hs
def _E:Nat → List Nat → List (Nat × Nat × Nat)
 | _,[] => []
 | i,o :: os => (i,Nat.shiftLeft 1 i,o) :: _E (i+1) os
def _ad (D z:Nat):List (Nat × Nat × Nat) → Nat → Nat
 | [],acc => acc
 | (u,vBit,w3) :: ps,acc =>
  let acc' := if Nat.beq u z && Nat.beq (Nat.land D vBit) 0 then acc + w3 else acc
  _ad D z ps acc'
def _aO (outs prs:List (Nat × Nat × Nat)):List Nat → List _bN → List _bN
 | [],hist => hist
 | D :: ds,hist =>
  let (wD, pD) := outs.foldl (fun (wA, pA) (z, zBit, outZ) =>
   if !Nat.beq (Nat.land D zBit) 0 && Nat.beq (Nat.land D outZ) 0 then
    let pd := Nat.xor D zBit
    let (wz, phz) := _bz pd hist
    let ew := _ad D z prs 0
    (wA+wz,pA+phz+wz * ew)
   else (wA,pA)) (0,0)
  _aO outs prs ds ({ mask:=D,w:=wD,phi:=pD } :: hist)
def _r (_o:Nat) (outs:List (Nat × Nat × Nat)) (dlist:List Nat)
  (x y mode:Nat):Bool :=
 let hist := _aO outs [(x, Nat.shiftLeft 1 y, 3)] dlist [{ mask := 0, w := 1, phi := 0 }]
 hist.all fun h =>
  if !Nat.beq (Nat.land h.mask _o) _o then true
  else if Nat.beq mode 0 then Nat.ble h.phi (2 * h.w)
  else if Nat.beq mode 1 then Nat.ble h.w h.phi
  else Nat.ble h.w h.phi && Nat.ble h.phi (2 * h.w)
def _aR:Nat → Nat → List Nat → (List Nat × Nat)
 | 0,s,acc => (acc.reverse,s)
 | k+1,s,acc => _aR k (Nat.shiftRight s 16) (Nat.land s 65535 :: acc)
def _X (_g n _o:Nat) (below:List Nat) (outs:List (Nat × Nat × Nat))
    (dlist:List Nat):List Nat → Option (List (Nat × Nat))
  | [] => some []
  | w :: ws =>
    let x := Nat.land w 15
    let y := Nat.land (Nat.shiftRight w 4) 15
    let dir := Nat.land (Nat.shiftRight w 8) 15
    if !(Nat.ble (x+1) _g && Nat.ble _g y && Nat.ble (y+1) n) then none
    else if Nat.beq (Nat.land (Nat.shiftRight (_b below y) x) 1) 1 ||
            Nat.beq (Nat.land (Nat.shiftRight (_b below x) y) 1) 1 then none
    else if !(Nat.beq dir 0 || Nat.beq dir 1) then none
    else if !_r _o outs dlist x y dir then none
    else match _X _g n _o below outs dlist ws with
      | none => none
      | some rest => some ((if Nat.beq dir 1 then (x,y) else (y,x)) :: rest)
def _cJ (u v:Nat):List (Nat × Nat) → Bool
 | [] => false
 | (a,b) :: rest => if Nat.beq u a && Nat.beq v b then true else _cJ u v rest
def _P (perm:List Nat) (below:List Nat) (_N:List (Nat × Nat)) :
  List Nat → Nat → List (Nat × Nat × Nat) → Option (Nat × List (Nat × Nat × Nat))
 | [],sumW,acc => if Nat.ble 1 sumW then some (sumW,acc) else none
 | [_],_,_ => none
 | _hm :: w :: rest,sumW,acc =>
  let u := Nat.land _hm 15
  let v := Nat.land (Nat.shiftRight _hm 4) 15
  let _c1 := _w u v perm &&
   Nat.beq (Nat.land (Nat.shiftRight (_b below v) u) 1) 0
  if !(_c1 || _cJ u v _N) || Nat.beq w 0 then none
  else _P perm below _N rest (sumW+w) ((u,Nat.shiftLeft 1 v,3 * w) :: acc)
def _aC (_o:Nat) (below:List Nat) (outs:List (Nat × Nat × Nat))
  (dlist:List Nat) (_N:List (Nat × Nat)):List (List Nat) → Nat → Bool
 | [],_ => true
 | perm :: _iq,s =>
  let kW := Nat.land s 65535
  let s := Nat.shiftRight s 16
  let (_el, s') := _aR (2 * kW) s []
  match _P perm below _N _el 0 [] with
  | none => false
  | some (sumW,prs) =>
   let hist := _aO outs prs dlist [{ mask := 0, w := 1, phi := 0 }]
   let twoW := 2 * sumW
   let okAll := hist.all fun h =>
    if !Nat.beq (Nat.land h.mask _o) _o then true
    else Nat.ble h.phi (twoW * h.w)
   okAll && _aC _o below outs dlist _N _iq s'
def _as (leafKind rB s0 s1 s2:Nat) (below outL incL trs:List Nat) :
    Option (List (List Nat)) :=
  if (Nat.beq leafKind 3 || Nat.beq leafKind 4 || Nat.beq leafKind 5) &&
     !_ej leafKind (_b incL 0) (_b incL 1) then none
  else
    let n := below.length
    let _g := if Nat.beq rB 0 then s0 else if Nat.beq rB 1 then s0 + s1 else s0 + s1 + s2
    let full := (Nat.shiftLeft 1 n) - 1
    let _o := (Nat.shiftLeft 1 _g) - 1
    let _ir := _n n 0
    let _kt := _n _g 0
    let _t := _ir.map fun i => Nat.xor (_b below i) (Nat.shiftLeft 1 i)
    let _lh := _kt.any fun x =>
      (_n (_g - (x+1)) (x+1)).any fun y =>
        Nat.beq (_b _t x) (_b _t y) &&
        _G below (Nat.land (_b outL x) (Nat.xor full (_b outL y))) &&
        _G below (Nat.land (_b outL y) (Nat.xor full (_b outL x)))
    if _lh then none
    else
      let _li := _ir.any fun x =>
        Nat.beq (_b incL x) 6 &&
        (_n (n - (x+1)) (x+1)).any fun y =>
          Nat.beq (_b incL y) 6 &&
          Nat.beq (_b outL x) (_b outL y) &&
          _G below (Nat.land (_b _t x) (Nat.xor full (_b _t y))) &&
          _G below (Nat.land (_b _t y) (Nat.xor full (_b _t x)))
      if _li then none
      else
        let _lj := (_n _o 1).any fun sm =>
          Nat.ble (_y sm+1) n &&
          _ir.all fun w =>
            if Nat.beq (Nat.land (Nat.shiftRight sm w) 1) 1 then true
            else Nat.beq (Nat.land (_b _t w) sm) sm
        if _lj then none
        else
          let badTr := trs.any fun t =>
            if !Nat.beq (Nat.land t _o) t then false
            else
              let tEls := _kt.filter fun i => Nat.beq (Nat.land (Nat.shiftRight t i) 1) 1
              let hasLt := _ir.any fun k =>
                Nat.beq (Nat.land (Nat.shiftRight t k) 1) 0 &&
                (tEls.any fun c =>
                  Nat.beq (Nat.land (Nat.shiftRight (_b _t c) k) 1) 1 ||
                  Nat.beq (Nat.land (Nat.shiftRight (_b outL c) k) 1) 1) &&
                (tEls.any fun a =>
                  Nat.beq (Nat.land (Nat.shiftRight (_b _t a) k) 1) 0 &&
                  Nat.beq (Nat.land (Nat.shiftRight (_b outL a) k) 1) 0 &&
                  (tEls.any fun b => !Nat.beq b a && Nat.beq (Nat.land (Nat.shiftRight (_b _t b) k) 1) 0))
              let hasGt := _ir.any fun k =>
                Nat.beq (Nat.land (Nat.shiftRight t k) 1) 0 &&
                (tEls.any fun c =>
                  Nat.beq (Nat.land (Nat.shiftRight (_b _t c) k) 1) 1 ||
                  Nat.beq (Nat.land (Nat.shiftRight (_b outL c) k) 1) 1) &&
                (tEls.any fun a =>
                  Nat.beq (Nat.land (Nat.shiftRight (_b _t a) k) 1) 0 &&
                  Nat.beq (Nat.land (Nat.shiftRight (_b outL a) k) 1) 0 &&
                  (tEls.any fun b => !Nat.beq b a && Nat.beq (Nat.land (Nat.shiftRight (_b outL b) k) 1) 0))
              !(hasLt && hasGt)
          if badTr then none
          else
            let req := _aB rB s0 s1 s2 _g below
            let gps := (_aX _g _g req 0).filter (_aY full below _t outL)
            if gps.isEmpty then none else some gps
def _aI (rB s0 s1 s2:Nat) (below outL incL pds tds:List Nat)
    (gps:List (List Nat)) (c:Nat):Option Bool :=
  if Nat.beq c 0 then some false
  else
    let n := below.length
    let _g := if Nat.beq rB 0 then s0 else if Nat.beq rB 1 then s0 + s1 else s0 + s1 + s2
    let _o := (Nat.shiftLeft 1 _g) - 1
    let full := (Nat.shiftLeft 1 n) - 1
    let dlist := match _aj (0 :: (below ++ pds ++ tds)) with
      | _ :: ds => ds
      | [] => []
    let outs := _E 0 outL
    let tag := Nat.land c 15
    if Nat.beq tag 1 then
      let x := Nat.land (Nat.shiftRight c 4) 15
      let y := Nat.land (Nat.shiftRight c 8) 15
      if !(Nat.ble (x+1) _g && Nat.ble _g y && Nat.ble (y+1) n) then none
      else if Nat.beq (Nat.land (Nat.shiftRight (_b below y) x) 1) 1 ||
              Nat.beq (Nat.land (Nat.shiftRight (_b below x) y) 1) 1 then none
      else if _r _o outs dlist x y 2 then some true else none
    else if Nat.beq tag 2 then
      let x := Nat.land (Nat.shiftRight c 4) 15
      let y := Nat.land (Nat.shiftRight c 8) 15
      let dir := Nat.land (Nat.shiftRight c 12) 15
      if !(Nat.ble (x+1) _g && Nat.ble _g y && Nat.ble (y+1) n) then none
      else if Nat.beq (Nat.land (Nat.shiftRight (_b below y) x) 1) 1 ||
              Nat.beq (Nat.land (Nat.shiftRight (_b below x) y) 1) 1 then none
      else if !(Nat.beq dir 0 || Nat.beq dir 1) then none
      else if !_r _o outs dlist x y dir then none
      else
        let (u, v) := if Nat.beq dir 1 then (x, y) else (y, x)
        let _is := Nat.xor (_b below u) (Nat.shiftLeft 1 u)
        let _it := Nat.xor (_b below v) (Nat.shiftLeft 1 v)
        let dm := Nat.land _it (Nat.xor full _is)
        let dp := Nat.land (_b outL u) (Nat.xor full (_b outL v))
        let slack := if Nat.ble (v + 1) _g then 0 else 6 - _b incL v
        let _j1 := Nat.ble (_y dm + _y dp + slack) 1 ||
                      (Nat.beq slack 0 && Nat.beq dm 0 && _G below dp)
        if _j1 then some true else none
    else if Nat.beq tag 3 then
      let s := Nat.shiftRight c 16
      let kF := Nat.land s 65535
      let s := Nat.shiftRight s 16
      let (_hn, s') := _aR kF s []
      match _X _g n _o below outs dlist _hn with
      | none => none
      | some _N =>
        if _aC _o below outs dlist _N gps s' then some true else none
    else none
def _gw (_bG:List (List Nat)):List (List Nat) :=
 _bG.foldl (fun acc b =>
  (_n b.length 1).foldl (fun ac k =>
   let tk := b.take k
   if _bI tk ac then ac else tk :: ac) acc) []
structure _b7 where
 depth:Nat
 s1:Nat
 s2:Nat
 prevM:Nat
 below:List Nat
 outL:List Nat
 incL:List Nat
 rps:List Nat
 pds:List Nat
 trs:List Nat
 tds:List Nat
def _b2 (_gx:Option (Nat × Nat)) (rB s0:Nat) (st:_b7) :
  List (List Nat) :=
 let n := st.below.length
 let full := (Nat.shiftLeft 1 n) - 1
 let _bb := if Nat.beq rB 0 then s0 else if Nat.beq rB 1 then s0 + st.s1 else s0 + st.s1 + st.s2
 let brM := if Nat.ble (rB + 1) st.depth then (Nat.shiftLeft 1 _bb) - 1 else 0
 let _O := _z 0 st.incL 0
 let _hl := (_aj (st.below ++ st.pds ++ st.tds)).filter fun m =>
  Nat.beq (Nat.land m _O) _O &&
  !Nat.beq (Nat.land m st.prevM) 0 &&
  (Nat.beq brM 0 || !Nat.beq (Nat.land m brM) brM) &&
  Nat.ble (_y (Nat.xor full m)) 6 &&
  st.trs.all (fun t => !Nat.beq (Nat.land m t) 0)
 let _g0 := _hl.filter fun m => Nat.ble (_y (Nat.xor full m)) 5
 let _h5 := _g0.filter fun m => Nat.ble (_y (Nat.xor full m)) 4
 let _ku := _b1 _hl _g0 _h5
 match _gx with
 | none => _ku
 | some (lo,cnt) => (_ku.drop lo).take cnt
def _dP (leafKind rB s0:Nat) (hasPrev:Bool) (prevPrefs:List (List Nat))
    (_gx:Option (Nat × Nat)) (st:_b7) (_j:List Nat):Option _b7 :=
  if !_bI _j (_b2 _gx rB s0 st) then none
  else if !_bL rB st.depth leafKind _j then none
  else
    let n := st.below.length
    let full := (Nat.shiftLeft 1 n) - 1
    let _Z := if Nat.beq rB 0 then 0 else if Nat.beq rB 1 then s0 else s0 + st.s1
    let sz := _j.length
    let _lk := _j.foldl (fun acc m =>
      match acc with
      | none => none
      | some il => _a5 (Nat.xor full m) il) (some st.incL)
    match _lk with
    | none => none
    | some ni0 =>
      let _ji :=
        if Nat.beq sz 1 then false
        else if Nat.beq sz 2 then
          _v (Nat.xor full (Nat.lor (_b _j 0) (_b _j 1))) st.rps
        else
          !Nat.beq (Nat.lor (Nat.lor (_b _j 0) (_b _j 1)) (_b _j 2)) full ||
          _v (Nat.xor full (Nat.lor (_b _j 0) (_b _j 1))) st.rps ||
          _v (Nat.xor full (Nat.lor (_b _j 0) (_b _j 2))) st.rps ||
          _v (Nat.xor full (Nat.lor (_b _j 1) (_b _j 2))) st.rps
      if _ji then none
      else
        let (nb, no, nrps, npds, ntrs, ntds) :=
          _Y n full 0 _j st.below st.outL st.rps st.pds st.trs st.tds
        let ni := ni0 ++ _j.map (fun m => _y (Nat.xor full m) + (sz - 1))
        let o0 := _b no 0
        let o1 := _b no 1
        let _jH := if Nat.beq s0 2 then
          Nat.ble (_y (Nat.xor o0 (Nat.land o0 o1))+(6 - _b ni 1)) 1
        else
          let o2 := _b no 2
          Nat.ble (_y (Nat.xor o0 (Nat.land o0 o1))+(6 - _b ni 1)) 1 ||
          Nat.ble (_y (Nat.xor o0 (Nat.land o0 o2))+(6 - _b ni 2)) 1 ||
          Nat.ble (_y (Nat.xor o1 (Nat.land o1 o2))+(6 - _b ni 2)) 1
        if _jH then none
        else
          let ndepth := st.depth + 1
          let ns1 := if Nat.beq st.depth 0 then sz else st.s1
          let ns2 := if Nat.beq st.depth 1 then sz else st.s2
          if hasPrev && Nat.ble rB ndepth &&
             !_bI (_ae _Z nb) prevPrefs then none
          else
            some {
              depth:=ndepth
              s1:=ns1
              s2:=ns2
              prevM:=Nat.shiftLeft ((Nat.shiftLeft 1 sz) - 1) n
              below:=nb
              outL:=no
              incL:=ni
              rps:=nrps
              pds:=npds
              trs:=ntrs
              tds:=ntds
            }
def _aS (leafKind:Nat):_b7 :=
 if Nat.beq leafKind 0 then
  {depth:=0,s1:=0,s2:=0,prevM:=7,
   below:=[1,2,4],outL:=[0,0,0],incL:=[2,2,2],
   rps:=[3,5,6],pds:=[3,5,6],trs:=[7],tds:=[7] }
 else
  {depth:=0,s1:=0,s2:=0,prevM:=3,
   below:=[1,2],outL:=[0,0],incL:=[1,1],
   rps:=[3],pds:=[3],trs:=[],tds:=[] }
def _fV:=_p.1.1.1.1.1.1
def _cc:=_p.1.1.1.1.1.2.1
def _bS:=_p.1.1.1.1.1.2.2
theorem _jy :
  ∀ {α β : Type} (_a2:Finset α) (α_w W : α → ℕ) (_ho : β → α → ℕ) (E:ℕ) (C1 : β → ℕ) (hE_pos:0 < E) (hE_eq:E = ∑ M ∈ _a2, α_w M * W M) (p : β) (hC:C1 p = ∑ M ∈ _a2, α_w M * _ho p M) (hW:∀ M ∈ _a2,W M≤3 * _ho p M),E≤3 * C1 p:=_p.1.1.1.1.2.1
theorem _jz :
  ∀ {α β : Type} (_a2:Finset α) (α_w W : α → ℕ) (_ho : β → α → ℕ) (E:ℕ) (C1 : β → ℕ) (hE_pos:0 < E) (hE_eq:E = ∑ M ∈ _a2, α_w M * W M) (p : β) (hC:C1 p = ∑ M ∈ _a2, α_w M * _ho p M) (hW:∀ M ∈ _a2,3 * _ho p M≤2 * W M),3 * C1 p≤2 * E:=_p.1.1.1.1.2.2.1
theorem _hp :
  ∀ {α β : Type} (_a2:Finset α) (α_w W : α → ℕ) (_ho : β → α → ℕ) (E:ℕ) (C1 : β → ℕ) (hE_pos:0 < E) (hE_eq:E = ∑ M ∈ _a2, α_w M * W M) (_em:List (β × ℕ)) (_dL:0 < (_em.map Prod.snd).sum) (hC:∀ pw ∈ _em,C1 pw.1 = ∑ M ∈ _a2, α_w M * _ho pw.1 M) (hbad:∀ pw ∈ _em,2 * E < 3 * C1 pw.1) (hcols:∀ M ∈ _a2,(_em.map (fun pw => 3 * pw.2 * _ho pw.1 M)).sum≤2 * (_em.map Prod.snd).sum * W M),False:=_p.1.1.1.1.2.2.2
def _av:=_p.1.1.1.2.1.1
def _fc:=_p.1.1.1.2.1.2.1
theorem _jv :
  ∀ {α : Type} (f : α → Nat) (l:List α) (i:Nat) (hi:i < l.length),_b (l.map f) i=f l[i]:=_p.1.1.1.2.1.2.2
def _dE:=_p.1.1.1.2.2.1
def _dk:=_p.1.1.1.2.2.2.1
def _hZ:=_p.1.1.1.2.2.2.2
def _fP:=_p.1.1.2.1.1.1
def _hR:=_p.1.1.2.1.1.2.1
def _c2:=_p.1.1.2.1.1.2.2
def _bX:=_p.1.1.2.1.2.1
def _gT:=_p.1.1.2.1.2.2.1
def _ga:=_p.1.1.2.1.2.2.2
def _iu:=_p.1.1.2.2.1.1
def _iv:=_p.1.1.2.2.1.2.1
def _iw:=_p.1.1.2.2.1.2.2
def _dQ:=_p.1.1.2.2.2.1.1
def _fQ:=_p.1.1.2.2.2.1.2
def _hq:=_p.1.1.2.2.2.2.1
private def _H
  (weightedPairs:List (Nat × Nat × Nat))
  (F_fn:Nat → Nat → Nat → Nat) (M:Nat):Nat :=
 (weightedPairs.map (fun p => p.2.2 * F_fn p.1 p.2.1 M)).sum
private theorem _gb (weightedPairs : List (Nat × Nat × Nat)) (W_fn : Nat → Nat) (F_fn : Nat → Nat → Nat → Nat) (hist : List _bN) (pd : Nat) (_ce : ∀ h ∈ hist, h.w = W_fn h.mask ∧ h.phi = _H weightedPairs F_fn h.mask) (hex : ∃ h ∈ hist, h.mask = pd) : _bz pd hist = (W_fn pd, _H weightedPairs F_fn pd) := by
  induction hist with
  | nil =>
      simp at hex
  | cons h hs ih =>
      by_cases heq:h.mask=pd
      · have hh := _ce h (by simp)
        have hb:Nat.beq h.mask pd=true:=(OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z15 _ _).mpr heq
        unfold _bz
        rw [if_pos hb,hh.1,hh.2,heq]
      · have _h0:∀ h ∈ hs,
            h.w = W_fn h.mask ∧ h.phi = _H weightedPairs F_fn h.mask := by
          intro x hx
          exact _ce x (by simp [hx])
        have hex' : ∃ h ∈ hs, h.mask = pd := by
          obtain ⟨x,hx,hxp⟩:=hex
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact False.elim (heq hxp)
          · exact ⟨x,hx,hxp⟩
        have hb:Nat.beq h.mask pd=false:=OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z16 _ _ heq
        simpa [_bz,hb] using ih _h0 hex'
private theorem _fd (weightedPairs : List (Nat × Nat × Nat)) (D z acc : Nat) : _ad D z (weightedPairs.map (fun p => (p.1, Nat.shiftLeft 1 p.2.1, p.2.2))) acc = acc + (weightedPairs.map (fun p => if z = p.1 ∧ D.testBit p.2.1 = false then p.2.2 else 0)).sum := by
  induction weightedPairs generalizing acc with
  | nil =>
      simp [_ad]
  | cons p ps ih =>
      rcases p with ⟨x,y,w⟩
      have hb :
          (Nat.beq x z && Nat.beq (Nat.land D (Nat.shiftLeft 1 y)) 0)=true ↔
            z = x ∧ D.testBit y = false := by
        rw [Bool.and_eq_true,OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z15,OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z15,
          OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z7]
        exact ⟨fun h => ⟨h.1.symm,h.2⟩,
          fun h => ⟨h.1.symm,h.2⟩⟩
      simp only [List.map_cons,_ad,List.sum_cons,Prod.fst,Prod.snd]
      rw [ih]
      by_cases hc:z=x∧D.testBit y=false
      · rw [if_pos (hb.mpr hc),if_pos hc]
        simp only [Nat.add_assoc]
      · have hn :
            ¬ (Nat.beq x z && Nat.beq (Nat.land D (Nat.shiftLeft 1 y)) 0)=true :=
          fun ht => hc (hb.mp ht)
        rw [if_neg hn,if_neg hc]
        simp only [Nat.zero_add]
private theorem _h7 (k : Nat) (os : List Nat) : _E k os = (List.range os.length).map (fun j => (k + j, Nat.shiftLeft 1 (k + j), _b os j)) := by
  induction os generalizing k with
  | nil =>
      simp [_E]
  | cons o os ih =>
      simp only [_E,List.length_cons,List.range_succ_eq_map,
        List.map_cons,List.map_map,_b,Nat.add_zero,ih]
      congr 1
      apply List.map_congr_left
      intro j hj
      simp [_b,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
private def _bA
  (D:Nat) (prs:List (Nat × Nat × Nat)) (hist:List _bN)
  (a:Nat × Nat) (entry:Nat × Nat × Nat):Nat × Nat :=
 let (wA, pA) := a
 let (z, zBit, outZ) := entry
 if !Nat.beq (Nat.land D zBit) 0 && Nat.beq (Nat.land D outZ) 0 then
  let pd := Nat.xor D zBit
  let (wz, phz) := _bz pd hist
  let ew := _ad D z prs 0
  (wA+wz,pA+phz+wz * ew)
 else
  (wA,pA)
private theorem _g1 (outL : List Nat) (n D : Nat) (weightedPairs : List (Nat × Nat × Nat)) (W_fn : Nat → Nat) (F_fn : Nat → Nat → Nat → Nat) (hist : List _bN) (_ce : ∀ h ∈ hist, h.w = W_fn h.mask ∧ h.phi = _H weightedPairs F_fn h.mask) (hpred : ∀ z < n, D.testBit z = true → Nat.land D (_b outL z) = 0 → ∃ h ∈ hist, h.mask = Nat.xor D (Nat.shiftLeft 1 z)) : ∀ m ≤ n, (List.range m).foldl (fun a z => _bA D (weightedPairs.map (fun p => (p.1, Nat.shiftLeft 1 p.2.1, p.2.2))) hist a (z, Nat.shiftLeft 1 z, _b outL z)) (0, 0) = (∑ z ∈ (Finset.range m).filter (fun z => D.testBit z = true ∧ Nat.land D (_b outL z) = 0), W_fn (Nat.xor D (Nat.shiftLeft 1 z)), ∑ z ∈ (Finset.range m).filter (fun z => D.testBit z = true ∧ Nat.land D (_b outL z) = 0), (_H weightedPairs F_fn (Nat.xor D (Nat.shiftLeft 1 z)) + W_fn (Nat.xor D (Nat.shiftLeft 1 z)) * (weightedPairs.map (fun p => if z = p.1 ∧ D.testBit p.2.1 = false then p.2.2 else 0)).sum)) := by
  intro m
  induction m with
  | zero =>
      intro hm
      simp
  | succ m ih =>
      intro hm
      have hm' : m ≤ n := by omega
      have hmn : m < n := by omega
      rw [List.range_succ,List.foldl_append]
      simp only [List.foldl_cons,List.foldl_nil,ih hm',
        Finset.sum_filter,Finset.sum_range_succ]
      by_cases ht:D.testBit m=true
      · by_cases ho:Nat.land D (_b outL m)=0
        · have hb : Nat.land D (Nat.shiftLeft 1 m) ≠ 0 := by
            intro _c3
            have hf:=(OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z7 D m).mp _c3
            simp [ht] at hf
          have hb' : Nat.beq (Nat.land D (Nat.shiftLeft 1 m)) 0=false :=
            OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z16 _ _ hb
          have ho' : Nat.beq (Nat.land D (_b outL m)) 0=true :=
            (OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z15 _ _).mpr ho
          have _gc :
              (!Nat.beq (Nat.land D (Nat.shiftLeft 1 m)) 0 &&
                Nat.beq (Nat.land D (_b outL m)) 0) = true := by
            simp only [hb',ho',Bool.not_false,Bool.true_and]
          have hc:D.testBit m=true∧Nat.land D (_b outL m)=0 :=
            ⟨ht,ho⟩
          have hl:=_gb weightedPairs W_fn F_fn hist
            (Nat.xor D (Nat.shiftLeft 1 m)) _ce (hpred m hmn ht ho)
          simp only [_bA]
          rw [if_pos _gc,hl,_fd]
          simp only [Nat.zero_add,Nat.add_assoc,if_pos hc]
        · have ho' : Nat.beq (Nat.land D (_b outL m)) 0=false :=
            OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z16 _ _ ho
          have _gc :
              (!Nat.beq (Nat.land D (Nat.shiftLeft 1 m)) 0 &&
                Nat.beq (Nat.land D (_b outL m)) 0) = false := by
            simp only [ho',Bool.and_false]
          have hn :
              ¬ (!Nat.beq (Nat.land D (Nat.shiftLeft 1 m)) 0 &&
                Nat.beq (Nat.land D (_b outL m)) 0) = true := by
            rw [_gc]
            decide
          have hc:¬ (D.testBit m=true∧Nat.land D (_b outL m)=0) :=
            fun h => ho h.2
          simp only [_bA]
          rw [if_neg hn]
          simp only [if_neg hc,Nat.add_zero]
      · have hf : D.testBit m = false := by
          cases h:D.testBit m with
          | false => rfl
          | true => exact False.elim (ht h)
        have hb:Nat.land D (Nat.shiftLeft 1 m)=0 :=
          (OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z7 D m).mpr hf
        have hb' : Nat.beq (Nat.land D (Nat.shiftLeft 1 m)) 0=true :=
          (OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z15 _ _).mpr hb
        have _gc :
            (!Nat.beq (Nat.land D (Nat.shiftLeft 1 m)) 0 &&
              Nat.beq (Nat.land D (_b outL m)) 0) = false := by
          simp only [hb',Bool.not_true,Bool.false_and]
        have hn :
            ¬ (!Nat.beq (Nat.land D (Nat.shiftLeft 1 m)) 0 &&
              Nat.beq (Nat.land D (_b outL m)) 0) = true := by
          rw [_gc]
          decide
        have hc:¬ (D.testBit m=true∧Nat.land D (_b outL m)=0) :=
          fun h => ht h.1
        simp only [_bA]
        rw [if_neg hn]
        simp only [if_neg hc,Nat.add_zero]
private theorem _hr (weightedPairs : List (Nat × Nat × Nat)) (F_fn : Nat → Nat → Nat → Nat) (D z pd w : Nat) : _H weightedPairs F_fn pd + w * (weightedPairs.map (fun p => if z = p.1 ∧ D.testBit p.2.1 = false then p.2.2 else 0)).sum = (weightedPairs.map (fun p => p.2.2 * (F_fn p.1 p.2.1 pd + if z = p.1 ∧ D.testBit p.2.1 = false then w else 0))).sum := by
  induction weightedPairs with
  | nil =>
      simp [_H]
  | cons p ps ih =>
      rcases p with ⟨x,y,a⟩
      simp only [_H,List.map_cons,List.sum_cons,Prod.fst,Prod.snd] at *
      by_cases hc:z=x∧D.testBit y=false
      · simp [hc,Nat.mul_add,Nat.add_mul,Nat.mul_comm] at *
        omega
      · simp [hc,Nat.mul_add,Nat.add_mul,Nat.mul_comm] at *
        omega
private theorem _fe (outL dlist : List Nat) (n D : Nat) (weightedPairs : List (Nat × Nat × Nat)) (W_fn : Nat → Nat) (F_fn : Nat → Nat → Nat → Nat) (hD : D ∈ dlist) (hFD : ∀ p ∈ weightedPairs, ∀ D ∈ dlist, F_fn p.1 p.2.1 D = ∑ z ∈ (Finset.range n).filter (fun z => D.testBit z = true ∧ Nat.land D (_b outL z) = 0), (F_fn p.1 p.2.1 (Nat.xor D (Nat.shiftLeft 1 z)) + if z = p.1 ∧ D.testBit p.2.1 = false then W_fn (Nat.xor D (Nat.shiftLeft 1 z)) else 0)) : _H weightedPairs F_fn D = ∑ z ∈ (Finset.range n).filter (fun z => D.testBit z = true ∧ Nat.land D (_b outL z) = 0), (_H weightedPairs F_fn (Nat.xor D (Nat.shiftLeft 1 z)) + W_fn (Nat.xor D (Nat.shiftLeft 1 z)) * (weightedPairs.map (fun p => if z = p.1 ∧ D.testBit p.2.1 = false then p.2.2 else 0)).sum) := by
  let s := (Finset.range n).filter
    (fun z => D.testBit z=true∧Nat.land D (_b outL z)=0)
  let f := fun p : Nat × Nat × Nat => fun z : Nat =>
    F_fn p.1 p.2.1 (Nat.xor D (Nat.shiftLeft 1 z)) +
      if z=p.1∧D.testBit p.2.1=false then
        W_fn (Nat.xor D (Nat.shiftLeft 1 z)) else 0
  change _H weightedPairs F_fn D =
    ∑ z ∈ s,(_H weightedPairs F_fn (Nat.xor D (Nat.shiftLeft 1 z)) +
      W_fn (Nat.xor D (Nat.shiftLeft 1 z)) *
        (weightedPairs.map
          (fun p => if z=p.1∧D.testBit p.2.1=false
            then p.2.2 else 0)).sum)
  calc
    _H weightedPairs F_fn D =
        (weightedPairs.map (fun p => p.2.2 * ∑ z ∈ s, f p z)).sum := by
      unfold _H
      apply congrArg List.sum
      apply List.map_congr_left
      intro p hp
      rw [hFD p hp D hD]
    _ = ∑ z ∈ s, (weightedPairs.map (fun p => p.2.2 * f p z)).sum := by
      have hx:=OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z4 s (fun _ => 1) weightedPairs
        (fun p z => p.2.2 * f p z)
      simpa only [one_mul,Finset.mul_sum] using hx.symm
    _ = ∑ z ∈ s,
        (_H weightedPairs F_fn (Nat.xor D (Nat.shiftLeft 1 z)) +
          W_fn (Nat.xor D (Nat.shiftLeft 1 z)) *
            (weightedPairs.map
              (fun p => if z=p.1∧D.testBit p.2.1=false
                then p.2.2 else 0)).sum) := by
      apply Finset.sum_congr rfl
      intro z hz
      exact (_hr weightedPairs F_fn D z
        (Nat.xor D (Nat.shiftLeft 1 z))
        (W_fn (Nat.xor D (Nat.shiftLeft 1 z)))).symm
theorem _gd
    (outL dlist:List Nat) (n:Nat)
    (weightedPairs:List (Nat × Nat × Nat))
    (W_fn:Nat → Nat) (F_fn:Nat → Nat → Nat → Nat)
    (hout_len:outL.length=n)
    (hd_sorted:dlist.Pairwise (· < ·))
    (hd_pos:∀ D ∈ dlist,0 < D)
    (hd_pred:∀ D ∈ dlist, ∀ z < n,
      D.testBit z=true → Nat.land D (_b outL z)=0 →
      Nat.xor D (Nat.shiftLeft 1 z)=0∨Nat.xor D (Nat.shiftLeft 1 z) ∈ dlist)
    (hW0:W_fn 0=1)
    (hWD:∀ D ∈ dlist,
      W_fn D = ∑ z ∈ (Finset.range n).filter
        (fun z => D.testBit z=true∧Nat.land D (_b outL z)=0),
        W_fn (Nat.xor D (Nat.shiftLeft 1 z)))
    (hF0:∀ p ∈ weightedPairs,F_fn p.1 p.2.1 0=0)
    (hFD:∀ p ∈ weightedPairs, ∀ D ∈ dlist,
      F_fn p.1 p.2.1 D = ∑ z ∈ (Finset.range n).filter
        (fun z => D.testBit z=true∧Nat.land D (_b outL z)=0),
        (F_fn p.1 p.2.1 (Nat.xor D (Nat.shiftLeft 1 z)) +
          if z=p.1∧D.testBit p.2.1=false then
            W_fn (Nat.xor D (Nat.shiftLeft 1 z))
          else 0)) :
    let prs := weightedPairs.map (fun p => (p.1, Nat.shiftLeft 1 p.2.1, p.2.2))
    let hist := _aO (_E 0 outL) prs dlist
      [{ mask:=0,w:=1,phi:=0 }]
    ∀ M ∈ (0 :: dlist), ∃ h ∈ hist,
      h.mask=M ∧
      h.w=W_fn M ∧
      h.phi = (weightedPairs.map (fun p => p.2.2 * F_fn p.1 p.2.1 M)).sum := by
  let prs := weightedPairs.map (fun p => (p.1, Nat.shiftLeft 1 p.2.1, p.2.2))
  have hphi0 : _H weightedPairs F_fn 0 = 0 := by
    unfold _H
    have hm:weightedPairs.map (fun p => p.2.2 * F_fn p.1 p.2.1 0) =
        weightedPairs.map (fun _ => 0) := by
      apply List.map_congr_left
      intro p hp
      simp [hF0 p hp]
    rw [hm]
    simp
  have houts:_E 0 outL =
      (List.range n).map
        (fun z => (z, Nat.shiftLeft 1 z, _b outL z)) := by
    simpa [hout_len] using _h7 0 outL
  have go:∀ todo done hist,
      dlist=done ++ todo →
      (∀ h ∈ hist,
        h.w=W_fn h.mask∧h.phi=_H weightedPairs F_fn h.mask) →
      (∀ M,M=0∨M ∈ done → ∃ h ∈ hist,h.mask=M) →
      ∀ M,M=0∨M ∈ dlist →
        ∃ h ∈ _aO (_E 0 outL) prs todo hist,
          h.mask=M∧h.w=W_fn M ∧
            h.phi = _H weightedPairs F_fn M := by
    intro todo
    induction todo with
    | nil =>
        intro done hist _iO _ce _dB M hM
        have hdone : M = 0 ∨ M ∈ done := by
          simpa [_iO] using hM
        obtain ⟨h,hh,_bU⟩:=_dB M hdone
        have hv:=_ce h hh
        exact ⟨h, by simpa [_aO] using hh, _bU,
          by simpa [_bU] using hv.1,
          by simpa [_bU] using hv.2⟩
    | cons D rest ih =>
        intro done hist _iO _ce _dB M hM
        have hD : D ∈ dlist := by
          rw [_iO]
          simp
        have _ge : ∀ x ∈ rest, D < x := by
          have hs : (D :: rest).Pairwise (· < ·) := by
            have hs' := hd_sorted
            rw [_iO] at hs'
            exact (List.pairwise_append.mp hs').2.1
          exact (List.pairwise_cons.mp hs).1
        have hpred' : ∀ z < n,D.testBit z=true →
            Nat.land D (_b outL z)=0 →
            ∃ h ∈ hist, h.mask = Nat.xor D (Nat.shiftLeft 1 z) := by
          intro z hz ht ho
          let pd := Nat.xor D (Nat.shiftLeft 1 z)
          have hlt:pd < D:=OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z8 D z ht
          have hp:pd=0∨pd ∈ dlist:=hd_pred D hD z hz ht ho
          have hpdone : pd = 0 ∨ pd ∈ done := by
            rcases hp with hp | hp
            · exact Or.inl hp
            · rw [_iO] at hp
              simp only [List.mem_append,List.mem_cons] at hp
              rcases hp with hp | hp | hp
              · exact Or.inr hp
              · omega
              · have:=_ge pd hp
                omega
          exact _dB pd hpdone
        have hfold :
            (_E 0 outL).foldl (_bA D prs hist) (0,0) =
              (W_fn D, _H weightedPairs F_fn D) := by
          rw [houts,List.foldl_map]
          have hf:=_g1 outL n D weightedPairs W_fn F_fn hist
            _ce hpred' n (le_refl n)
          rw [hf]
          rw [← hWD D hD, ← _fe outL dlist n D
            weightedPairs W_fn F_fn hD hFD]
        let newHist : List _bN :=
          { mask:=D,w:=W_fn D,phi:=_H weightedPairs F_fn D } :: hist
        have _h0:∀ h ∈ newHist,
            h.w = W_fn h.mask ∧ h.phi = _H weightedPairs F_fn h.mask := by
          intro h hh
          simp only [newHist,List.mem_cons] at hh
          rcases hh with rfl | hh
          · simp
          · exact _ce h hh
        have hcover' : ∀ X,X=0∨X ∈ done ++ [D] →
            ∃ h ∈ newHist, h.mask = X := by
          intro X hX
          rcases hX with hX | hX
          · obtain ⟨h,hh,hm⟩:=_dB X (Or.inl hX)
            exact ⟨h, by simp [newHist, hh], hm⟩
          · simp only [List.mem_append,List.mem_singleton] at hX
            rcases hX with hX | hX
            · obtain ⟨h,hh,hm⟩:=_dB X (Or.inr hX)
              exact ⟨h, by simp [newHist, hh], hm⟩
            · subst X
              exact ⟨{ mask:=D,w:=W_fn D,phi:=_H weightedPairs F_fn D },
                by simp [newHist], rfl⟩
        have hsplit' : dlist = (done ++ [D]) ++ rest := by
          simpa [List.append_assoc] using _iO
        have hresult:=ih (done ++ [D]) newHist hsplit' _h0 hcover' M hM
        have hrun :
            _aO (_E 0 outL) prs (D :: rest) hist =
              _aO (_E 0 outL) prs rest newHist := by
          simp only [_aO]
          change _aO (_E 0 outL) prs rest
            ({ mask:=D,
               w:=((_E 0 outL).foldl (_bA D prs hist) (0,0)).1,
               phi:=((_E 0 outL).foldl (_bA D prs hist) (0,0)).2 } :: hist) =
            _aO (_E 0 outL) prs rest newHist
          rw [hfold]
        rw [hrun]
        exact hresult
  have hinitial:∀ h ∈ ([{ mask:=0,w:=1,phi:=0 }]:List _bN),
      h.w = W_fn h.mask ∧ h.phi = _H weightedPairs F_fn h.mask := by
    intro h hh
    simp only [List.mem_singleton] at hh
    subst h
    simp [hW0,hphi0]
  have _dB:∀ M,M=0∨M ∈ ([]:List Nat) →
      ∃ h ∈ ([{ mask := 0, w := 1, phi := 0 }] : List _bN), h.mask = M := by
    intro M hM
    simp only [List.not_mem_nil,or_false] at hM
    subst M
    exact ⟨{ mask := 0, w := 1, phi := 0 }, by simp, rfl⟩
  dsimp only
  intro M hM
  have hM' : M = 0 ∨ M ∈ dlist := by
    simpa only [List.mem_cons] using hM
  have result:=go dlist [] [{ mask:=0,w:=1,phi:=0 }]
    (by simp) hinitial _dB M hM'
  simpa [prs,_H] using result
def _eE:=_p.1.1.2.2.2.2.2
theorem _ff
  (leafKind rB s0 s1 s2:Nat) (below outL incL trs:List Nat)
  (perm_true:List Nat)
  (hm0:(Nat.beq leafKind 3 || Nat.beq leafKind 4 || Nat.beq leafKind 5)=true →
   _ej leafKind (_b incL 0) (_b incL 1)=true)
  (hvg1 :
   let n := below.length
   let _g := _Q rB s0 s1 s2
   let full := (Nat.shiftLeft 1 n) - 1
   let _t := (_n n 0).map fun i => Nat.xor (_b below i) (Nat.shiftLeft 1 i)
   ((_n _g 0).any fun x =>
    (_n (_g - (x+1)) (x+1)).any fun y =>
     Nat.beq (_b _t x) (_b _t y) &&
     _G below (Nat.land (_b outL x) (Nat.xor full (_b outL y))) &&
     _G below (Nat.land (_b outL y) (Nat.xor full (_b outL x))))=false)
  (hvg2 :
   let n := below.length
   let full := (Nat.shiftLeft 1 n) - 1
   let _t := (_n n 0).map fun i => Nat.xor (_b below i) (Nat.shiftLeft 1 i)
   ((_n n 0).any fun x =>
    Nat.beq (_b incL x) 6 &&
    (_n (n - (x+1)) (x+1)).any fun y =>
     Nat.beq (_b incL y) 6 &&
     Nat.beq (_b outL x) (_b outL y) &&
     _G below (Nat.land (_b _t x) (Nat.xor full (_b _t y))) &&
     _G below (Nat.land (_b _t y) (Nat.xor full (_b _t x))))=false)
  (hind :
   let n := below.length
   let _g := _Q rB s0 s1 s2
   let _o := (Nat.shiftLeft 1 _g) - 1
   let _t := (_n n 0).map fun i => Nat.xor (_b below i) (Nat.shiftLeft 1 i)
   ((_n _o 1).any fun sm =>
    Nat.ble (_y sm+1) n &&
    (_n n 0).all fun w =>
     if Nat.beq (Nat.land (Nat.shiftRight sm w) 1) 1 then true
     else Nat.beq (Nat.land (_b _t w) sm) sm)=false)
  (htr :
   let n := below.length
   let _g := _Q rB s0 s1 s2
   let _o := (Nat.shiftLeft 1 _g) - 1
   let _ir := _n n 0
   let _kt := _n _g 0
   let _t := _ir.map fun i => Nat.xor (_b below i) (Nat.shiftLeft 1 i)
   (trs.any fun t =>
    if !Nat.beq (Nat.land t _o) t then false
    else
     let tEls := _kt.filter fun i => Nat.beq (Nat.land (Nat.shiftRight t i) 1) 1
     let hasLt := _ir.any fun k =>
      Nat.beq (Nat.land (Nat.shiftRight t k) 1) 0 &&
      (tEls.any fun c =>
       Nat.beq (Nat.land (Nat.shiftRight (_b _t c) k) 1) 1 ||
       Nat.beq (Nat.land (Nat.shiftRight (_b outL c) k) 1) 1) &&
      (tEls.any fun a =>
       Nat.beq (Nat.land (Nat.shiftRight (_b _t a) k) 1) 0 &&
       Nat.beq (Nat.land (Nat.shiftRight (_b outL a) k) 1) 0 &&
       (tEls.any fun b => !Nat.beq b a && Nat.beq (Nat.land (Nat.shiftRight (_b _t b) k) 1) 0))
     let hasGt := _ir.any fun k =>
      Nat.beq (Nat.land (Nat.shiftRight t k) 1) 0 &&
      (tEls.any fun c =>
       Nat.beq (Nat.land (Nat.shiftRight (_b _t c) k) 1) 1 ||
       Nat.beq (Nat.land (Nat.shiftRight (_b outL c) k) 1) 1) &&
      (tEls.any fun a =>
       Nat.beq (Nat.land (Nat.shiftRight (_b _t a) k) 1) 0 &&
       Nat.beq (Nat.land (Nat.shiftRight (_b outL a) k) 1) 0 &&
       (tEls.any fun b => !Nat.beq b a && Nat.beq (Nat.land (Nat.shiftRight (_b outL b) k) 1) 0))
     !(hasLt && hasGt))=false)
  (htopo :
   let _g := _Q rB s0 s1 s2
   perm_true ∈ _aX _g _g (_aB rB s0 s1 s2 _g below) 0)
  (hdef :
   let n := below.length
   let full := (Nat.shiftLeft 1 n) - 1
   let _t := (_n n 0).map fun i => Nat.xor (_b below i) (Nat.shiftLeft 1 i)
   _aY full below _t outL perm_true=true) :
  ∃ gps,
   _as leafKind rB s0 s1 s2 below outL incL trs=some gps ∧
   perm_true ∈ gps := by
 have hm :
   ((Nat.beq leafKind 3 || Nat.beq leafKind 4 || Nat.beq leafKind 5) &&
    !_ej leafKind (_b incL 0) (_b incL 1)) = false := by
  cases h:(Nat.beq leafKind 3 || Nat.beq leafKind 4 || Nat.beq leafKind 5) with
  | false => simp [h]
  | true => simp [h,hm0 h]
 let _g := _Q rB s0 s1 s2
 let full := (Nat.shiftLeft 1 below.length) - 1
 let _t := (_n below.length 0).map fun i =>
  Nat.xor (_b below i) (Nat.shiftLeft 1 i)
 let gps := (_aX _g _g (_aB rB s0 s1 s2 _g below) 0).filter
  (_aY full below _t outL)
 have _bm : perm_true ∈ gps := by
  exact List.mem_filter.mpr ⟨htopo,hdef⟩
 have hne : gps.isEmpty = false := by
  cases he:gps with
  | nil => simp [he] at _bm
  | cons a as => rfl
 dsimp only [_Q] at hvg1 hind htr
 refine ⟨gps, ?_,_bm⟩
 simp only [_as,hm,hvg1,hvg2,hind,htr,
  Bool.false_eq_true, ↓reduceIte]
 change (if gps.isEmpty then none else some gps)=some gps
 rw [hne]
 rfl
theorem _b3 (outL dlist : List Nat) (n _o x y mode : Nat) (W_fn : Nat → Nat) (F_fn : Nat → Nat → Nat → Nat) (hout_len : outL.length = n) (hd_sorted : dlist.Pairwise (· < ·)) (hd_pos : ∀ D ∈ dlist, 0 < D) (hd_pred : ∀ D ∈ dlist, ∀ z < n, D.testBit z = true → Nat.land D (_b outL z) = 0 → Nat.xor D (Nat.shiftLeft 1 z) = 0 ∨ Nat.xor D (Nat.shiftLeft 1 z) ∈ dlist) (hW0 : W_fn 0 = 1) (hWD : ∀ D ∈ dlist, W_fn D = ∑ z ∈ (Finset.range n).filter (fun z => D.testBit z = true ∧ Nat.land D (_b outL z) = 0), W_fn (Nat.xor D (Nat.shiftLeft 1 z))) (hF0 : F_fn x y 0 = 0) (hFD : ∀ D ∈ dlist, F_fn x y D = ∑ z ∈ (Finset.range n).filter (fun z => D.testBit z = true ∧ Nat.land D (_b outL z) = 0), (F_fn x y (Nat.xor D (Nat.shiftLeft 1 z)) + if z = x ∧ D.testBit y = false then W_fn (Nat.xor D (Nat.shiftLeft 1 z)) else 0)) (hcheck : _r _o (_E 0 outL) dlist x y mode = true) (M : Nat) (hM : M ∈ 0 :: dlist) (hbr : Nat.land M _o = _o) : (mode = 0 → 3 * F_fn x y M ≤ 2 * W_fn M) ∧ (mode = 1 → W_fn M ≤ 3 * F_fn x y M) ∧ (mode = 2 → W_fn M ≤ 3 * F_fn x y M ∧ 3 * F_fn x y M ≤ 2 * W_fn M) := by
  have hf0 : ∀ p ∈ [(x, y, 3)], F_fn p.1 p.2.1 0 = 0 := by
    intro p hp
    simp only [List.mem_singleton] at hp
    subst p
    exact hF0
  have hfD:∀ p ∈ [(x,y,3)], ∀ D ∈ dlist,
      F_fn p.1 p.2.1 D = ∑ z ∈ (Finset.range n).filter
        (fun z => D.testBit z=true∧Nat.land D (_b outL z)=0),
        (F_fn p.1 p.2.1 (Nat.xor D (Nat.shiftLeft 1 z)) +
          if z=p.1∧D.testBit p.2.1=false then
            W_fn (Nat.xor D (Nat.shiftLeft 1 z))
          else 0) := by
    intro p hp
    simp only [List.mem_singleton] at hp
    subst p
    exact hFD
  have _jI :=
    _gd outL dlist n [(x,y,3)] W_fn F_fn
      hout_len hd_sorted hd_pos hd_pred hW0 hWD hf0 hfD
  dsimp only at _jI
  obtain ⟨h,_bm,_bU,hw,hphi⟩:=_jI M hM
  have hmem' : h ∈ _aO (_E 0 outL)
      [(x, Nat.shiftLeft 1 y, 3)] dlist [{ mask := 0, w := 1, phi := 0 }] := by
    simpa using _bm
  have hphi' : h.phi = 3 * F_fn x y M := by
    simpa using hphi
  have hmask' : Nat.land h.mask _o = _o := by
    simpa [_bU] using hbr
  have _jA : Nat.beq (Nat.land h.mask _o) _o = true := by
    rw [hmask']
    exact Nat.beq_refl _o
  have hall:=hcheck
  simp only [_r,List.all_eq_true] at hall
  have hv:=hall h hmem'
  simp only [_jA,Bool.not_true,Bool.false_eq_true,if_false] at hv
  refine ⟨?_, ?_, ?_⟩
  · intro hm
    subst mode
    simpa [hphi',hw] using hv
  · intro hm
    subst mode
    simpa [hphi',hw] using hv
  · intro hm
    subst mode
    simpa [hphi',hw] using hv
theorem _bY (outL dlist : List Nat) (n _o x y : Nat) (W_fn : Nat → Nat) (F_fn : Nat → Nat → Nat → Nat) (E : Nat) (C1 : Nat → Nat → Nat) (_a2 : Finset Nat) (α_w : Nat → Nat) (hout_len : outL.length = n) (hd_sorted : dlist.Pairwise (· < ·)) (hd_pos : ∀ D ∈ dlist, 0 < D) (hd_pred : ∀ D ∈ dlist, ∀ z < n, D.testBit z = true → Nat.land D (_b outL z) = 0 → Nat.xor D (Nat.shiftLeft 1 z) = 0 ∨ Nat.xor D (Nat.shiftLeft 1 z) ∈ dlist) (hW0 : W_fn 0 = 1) (hWD : ∀ D ∈ dlist, W_fn D = ∑ z ∈ (Finset.range n).filter (fun z => D.testBit z = true ∧ Nat.land D (_b outL z) = 0), W_fn (Nat.xor D (Nat.shiftLeft 1 z))) (hF0 : F_fn x y 0 = 0) (hFD : ∀ D ∈ dlist, F_fn x y D = ∑ z ∈ (Finset.range n).filter (fun z => D.testBit z = true ∧ Nat.land D (_b outL z) = 0), (F_fn x y (Nat.xor D (Nat.shiftLeft 1 z)) + if z = x ∧ D.testBit y = false then W_fn (Nat.xor D (Nat.shiftLeft 1 z)) else 0)) (hE_pos : 0 < E) (hBCols : ∀ M ∈ _a2, M ∈ 0 :: dlist ∧ Nat.land M _o = _o) (hE_eq : E = ∑ M ∈ _a2, α_w M * W_fn M) (hC : C1 x y = ∑ M ∈ _a2, α_w M * F_fn x y M) (hCsum : C1 x y + C1 y x = E) (hbad : 2 * E < 3 * C1 x y ∨ 2 * E < 3 * C1 y x) : (_r _o (_E 0 outL) dlist x y 0 = true → 2 * E < 3 * C1 y x) ∧ (_r _o (_E 0 outL) dlist x y 1 = true → 2 * E < 3 * C1 x y) ∧ (_r _o (_E 0 outL) dlist x y 2 = true → False) := by
  have hu (mode:Nat)
      (hc:_r _o (_E 0 outL) dlist x y mode=true)
      (hm : mode = 0 ∨ mode = 2) : 3 * C1 x y ≤ 2 * E := by
    refine _jz _a2 α_w W_fn
      (fun (p:Nat × Nat) M => F_fn p.1 p.2 M)
      E (fun (p:Nat × Nat) => C1 p.1 p.2)
      hE_pos hE_eq (x,y) hC ?_
    intro M hM
    have hb:=hBCols M hM
    have hc' := _b3 outL dlist n _o x y mode
      W_fn F_fn hout_len hd_sorted hd_pos hd_pred hW0 hWD hF0 hFD hc M hb.1 hb.2
    rcases hm with hm | hm
    · exact hc'.1 hm
    · exact (hc'.2.2 hm).2
  have hl (mode:Nat)
      (hc:_r _o (_E 0 outL) dlist x y mode=true)
      (hm : mode = 1 ∨ mode = 2) : E ≤ 3 * C1 x y := by
    refine _jy _a2 α_w W_fn
      (fun (p:Nat × Nat) M => F_fn p.1 p.2 M)
      E (fun (p:Nat × Nat) => C1 p.1 p.2)
      hE_pos hE_eq (x,y) hC ?_
    intro M hM
    have hb:=hBCols M hM
    have hc' := _b3 outL dlist n _o x y mode
      W_fn F_fn hout_len hd_sorted hd_pos hd_pred hW0 hWD hF0 hFD hc M hb.1 hb.2
    rcases hm with hm | hm
    · exact hc'.2.1 hm
    · exact (hc'.2.2 hm).1
  refine ⟨?_, ?_, ?_⟩
  · intro hc
    have h:=hu 0 hc (Or.inl rfl)
    rcases hbad with hbad | hbad <;> omega
  · intro hc
    have h:=hl 1 hc (Or.inl rfl)
    rcases hbad with hbad | hbad <;> omega
  · intro hc
    have h₁ := hu 2 hc (Or.inr rfl)
    have h₂ := hl 2 hc (Or.inr rfl)
    rcases hbad with hbad | hbad <;> omega
private theorem _fA (u v : Nat) (ps : List (Nat × Nat)) : _cJ u v ps = true ↔ (u, v) ∈ ps := by
 induction ps with
 | nil => simp [_cJ]
 | cons p rest ih =>
   rcases p with ⟨a,b⟩
   unfold _cJ
   cases h:(Nat.beq u a && Nat.beq v b)
   ·simp only [Bool.false_eq_true, ↓reduceIte,ih,List.mem_cons,Prod.mk.injEq]
    constructor
    ·exact Or.inr
    ·rintro (⟨rfl,rfl⟩ | hm)
     ·simp [Nat.beq_refl] at h
     ·exact hm
   ·simp only [↓reduceIte,List.mem_cons,Prod.mk.injEq,true_iff]
    rw [Bool.and_eq_true] at h
    exact Or.inl ⟨Nat.eq_of_beq_eq_true h.1,Nat.eq_of_beq_eq_true h.2⟩
private theorem _en (_g : Nat) (below outL dlist : List Nat) (W_fn : Nat → Nat) (F_fn : Nat → Nat → Nat → Nat) (E : Nat) (C1 : Nat → Nat → Nat) (_a2 : Finset Nat) (α_w : Nat → Nat) (hout_len : outL.length = below.length) (hd_sorted : dlist.Pairwise (· < ·)) (hd_pos : ∀ D ∈ dlist, 0 < D) (hd_pred : ∀ D ∈ dlist, ∀ z < below.length, D.testBit z = true → Nat.land D (_b outL z) = 0 → Nat.xor D (Nat.shiftLeft 1 z) = 0 ∨ Nat.xor D (Nat.shiftLeft 1 z) ∈ dlist) (hW0 : W_fn 0 = 1) (hWD : ∀ D ∈ dlist, W_fn D = ∑ z ∈ (Finset.range below.length).filter (fun z => D.testBit z = true ∧ Nat.land D (_b outL z) = 0), W_fn (Nat.xor D (Nat.shiftLeft 1 z))) (hF0 : ∀ u < below.length, ∀ v < below.length, u ≠ v → F_fn u v 0 = 0) (hFD : ∀ u < below.length, ∀ v < below.length, u ≠ v → ∀ D ∈ dlist, F_fn u v D = ∑ z ∈ (Finset.range below.length).filter (fun z => D.testBit z = true ∧ Nat.land D (_b outL z) = 0), (F_fn u v (Nat.xor D (Nat.shiftLeft 1 z)) + if z = u ∧ D.testBit v = false then W_fn (Nat.xor D (Nat.shiftLeft 1 z)) else 0)) (hE_pos : 0 < E) (hBCols : ∀ M ∈ _a2, M ∈ (0 :: dlist) ∧ Nat.land M ((Nat.shiftLeft 1 _g) - 1) = (Nat.shiftLeft 1 _g) - 1) (hE_eq : E = ∑ M ∈ _a2, α_w M * W_fn M) (hC1_eq : ∀ u < below.length, ∀ v < below.length, u ≠ v → (u < _g ∨ v < _g) → C1 u v = ∑ M ∈ _a2, α_w M * F_fn u v M) (hC1_sum : ∀ u < below.length, ∀ v < below.length, u ≠ v → C1 u v + C1 v u = E) (hno_bal : ∀ x < _g, ∀ y, _g ≤ y → y < below.length → (_b below y).testBit x = false → (_b below x).testBit y = false → 2 * E < 3 * C1 x y ∨ 2 * E < 3 * C1 y x) (ws : List Nat) (_N : List (Nat × Nat)) (hvf : _X _g below.length ((Nat.shiftLeft 1 _g) - 1) below (_E 0 outL) dlist ws = some _N) : ∀ p ∈ _N, p.1 < below.length ∧ p.2 < below.length ∧ p.1 ≠ p.2 ∧ (p.1 < _g ∨ p.2 < _g) ∧ 2 * E < 3 * C1 p.1 p.2 := by
  induction ws generalizing _N with
  | nil =>
      simp only [_X,Option.some.injEq] at hvf
      subst hvf
      intro p hp
      cases hp
  | cons w ws ih =>
      unfold _X at hvf
      dsimp only at hvf
      let x := Nat.land w 15
      let y := Nat.land (Nat.shiftRight w 4) 15
      let dir := Nat.land (Nat.shiftRight w 8) 15
      cases hg1:(Nat.ble (x+1) _g && Nat.ble _g y && Nat.ble (y+1) below.length)
      · rw [hg1] at hvf
        simp at hvf
      · rw [hg1] at hvf
        simp only [Bool.not_true,Bool.false_eq_true, ↓reduceIte] at hvf
        cases hg2:(Nat.beq (Nat.land (Nat.shiftRight (_b below y) x) 1) 1 ||
                     Nat.beq (Nat.land (Nat.shiftRight (_b below x) y) 1) 1)
        · rw [hg2] at hvf
          simp only [Bool.false_eq_true, ↓reduceIte] at hvf
          cases hg3:(Nat.beq dir 0 || Nat.beq dir 1)
          · rw [hg3] at hvf
            simp at hvf
          · rw [hg3] at hvf
            simp only [Bool.not_true,Bool.false_eq_true, ↓reduceIte] at hvf
            cases hg4:_r ((Nat.shiftLeft 1 _g) - 1) (_E 0 outL) dlist x y dir
            · rw [hg4] at hvf
              simp at hvf
            · rw [hg4] at hvf
              simp only [Bool.not_true,Bool.false_eq_true, ↓reduceIte] at hvf
              cases hrec:_X _g below.length ((Nat.shiftLeft 1 _g) - 1)
                             below (_E 0 outL) dlist ws
              · rw [hrec] at hvf
                cases hvf
              · rename_i rest
                rw [hrec] at hvf
                simp only [Option.some.injEq] at hvf
                subst hvf
                simp only [Bool.and_eq_true,Nat.ble_eq] at hg1
                have hxb : x < _g := by omega
                have hylo:_g ≤ y:=hg1.1.2
                have hyn : y < below.length := by omega
                have hxn : x < below.length := by omega
                have hxy_ne : x ≠ y := by omega
                rw [Bool.or_eq_false_iff] at hg2
                have hyx_f : (_b below y).testBit x = false := by
                  cases hb:(_b below y).testBit x
                  · rfl
                  · have ht:=(OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z5 (_b below y) x).mpr hb
                    rw [hg2.1] at ht
                    cases ht
                have hxy_f : (_b below x).testBit y = false := by
                  cases hb:(_b below x).testBit y
                  · rfl
                  · have ht:=(OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z5 (_b below x) y).mpr hb
                    rw [hg2.2] at ht
                    cases ht
                have hsp:=_bY outL dlist below.length
                  ((Nat.shiftLeft 1 _g) - 1) x y W_fn F_fn E C1 _a2 α_w
                  hout_len hd_sorted hd_pos hd_pred hW0 hWD
                  (hF0 x hxn y hyn hxy_ne) (hFD x hxn y hyn hxy_ne)
                  hE_pos hBCols hE_eq (hC1_eq x hxn y hyn hxy_ne (Or.inl hxb))
                  (hC1_sum x hxn y hyn hxy_ne)
                  (hno_bal x hxb y hylo hyn hyx_f hxy_f)
                intro p hp
                rcases List.mem_cons.mp hp with rfl | hp
                · rw [Bool.or_eq_true] at hg3
                  rcases hg3 with hd0 | hd1
                  · have hdir0:dir=0:=Nat.eq_of_beq_eq_true hd0
                    have hd1f : Nat.beq dir 1 = false := by
                      rw [hdir0]
                      rfl
                    have hg4' : _r ((Nat.shiftLeft 1 _g) - 1)
                        (_E 0 outL) dlist x y 0 = true := by
                      have htmp:=hg4
                      rw [hdir0] at htmp
                      exact htmp
                    change (if Nat.beq dir 1=true then (x,y) else (y,x)).1 < below.length ∧
                      (if Nat.beq dir 1=true then (x,y) else (y,x)).2 < below.length ∧
                      (if Nat.beq dir 1=true then (x,y) else (y,x)).1 ≠
                        (if Nat.beq dir 1=true then (x,y) else (y,x)).2 ∧
                      ((if Nat.beq dir 1=true then (x,y) else (y,x)).1 < _g ∨
                       (if Nat.beq dir 1=true then (x,y) else (y,x)).2 < _g) ∧
                      2 * E < 3 * C1 (if Nat.beq dir 1=true then (x,y) else (y,x)).1
                        (if Nat.beq dir 1=true then (x,y) else (y,x)).2
                    simp only [hd1f,Bool.false_eq_true, ↓reduceIte]
                    exact ⟨hyn,hxn,Ne.symm hxy_ne,Or.inr hxb,hsp.1 hg4'⟩
                  · have hdir1:dir=1:=Nat.eq_of_beq_eq_true hd1
                    have hg4' : _r ((Nat.shiftLeft 1 _g) - 1)
                        (_E 0 outL) dlist x y 1 = true := by
                      have htmp:=hg4
                      rw [hdir1] at htmp
                      exact htmp
                    change (if Nat.beq dir 1=true then (x,y) else (y,x)).1 < below.length ∧
                      (if Nat.beq dir 1=true then (x,y) else (y,x)).2 < below.length ∧
                      (if Nat.beq dir 1=true then (x,y) else (y,x)).1 ≠
                        (if Nat.beq dir 1=true then (x,y) else (y,x)).2 ∧
                      ((if Nat.beq dir 1=true then (x,y) else (y,x)).1 < _g ∨
                       (if Nat.beq dir 1=true then (x,y) else (y,x)).2 < _g) ∧
                      2 * E < 3 * C1 (if Nat.beq dir 1=true then (x,y) else (y,x)).1
                        (if Nat.beq dir 1=true then (x,y) else (y,x)).2
                    simp only [hd1, ↓reduceIte]
                    exact ⟨hxn,hyn,hxy_ne,Or.inl hxb,hsp.2.1 hg4'⟩
                · exact ih rest hrec p hp
        · rw [hg2] at hvf
          simp at hvf
private theorem _fB (_o : Nat) (below : List Nat) (outs : List (Nat × Nat × Nat)) (dlist : List Nat) (_N : List (Nat × Nat)) (pList : List (List Nat)) (perm : List Nat) (s : Nat) (_bm : perm ∈ pList) (_eo : _aC _o below outs dlist _N pList s = true) : ∃ _el sumW prs, _P perm below _N _el 0 [] = some (sumW, prs) ∧ ∀ h ∈ _aO outs prs dlist [{ mask := 0, w := 1, phi := 0 }], Nat.land h.mask _o = _o → h.phi ≤ 2 * sumW * h.w := by
  induction pList generalizing s with
  | nil => cases _bm
  | cons p _iq ih =>
      unfold _aC at _eo
      dsimp only at _eo
      let rp := (_aR (2 * Nat.land s 65535) (Nat.shiftRight s 16) []).1
      let s' := (_aR (2 * Nat.land s 65535) (Nat.shiftRight s 16) []).2
      cases hdec:_P p below _N rp 0 []
      · change (match _P p below _N rp 0 [] with
          | none => false
          | some (sumW,prs) => _)=true at _eo
        rw [hdec] at _eo
        cases _eo
      · rename_i res
        rcases res with ⟨sumW,prs⟩
        change (match _P p below _N rp 0 [] with
          | none => false
          | some (sumW,prs) => _)=true at _eo
        rw [hdec] at _eo
        dsimp only at _eo
        rw [Bool.and_eq_true] at _eo
        rcases List.mem_cons.mp _bm with rfl | hmem'
        · refine ⟨rp,sumW,prs,hdec, ?_⟩
          intro h hh hbr
          have hall:=List.all_eq_true.mp _eo.1 h hh
          have _jA : Nat.beq (Nat.land h.mask _o) _o = true := by
            rw [hbr]
            exact Nat.beq_refl _o
          simp only [_jA,Bool.not_true,Bool.false_eq_true, ↓reduceIte,Nat.ble_eq] at hall
          exact hall
        · exact ih s' hmem' _eo.2
private theorem _dC (perm below : List Nat) (_N : List (Nat × Nat)) (fuel : Nat) (raw : List Nat) (certs0 : List ((Nat × Nat) × Nat)) (sumW : Nat) (prs : List (Nat × Nat × Nat)) (hfuel : raw.length ≤ fuel) (_ce : ∀ pw ∈ certs0, (_w pw.1.1 pw.1.2 perm = true ∧ (_b below pw.1.2).testBit pw.1.1 = false) ∨ pw.1 ∈ _N) (hdec : _P perm below _N raw (certs0.map Prod.snd).sum (certs0.map (fun pw => (pw.1.1, Nat.shiftLeft 1 pw.1.2, 3 * pw.2))) = some (sumW, prs)) : ∃ _em : List ((Nat × Nat) × Nat), 0 < (_em.map Prod.snd).sum ∧ sumW = (_em.map Prod.snd).sum ∧ prs = _em.map (fun pw => (pw.1.1, Nat.shiftLeft 1 pw.1.2, 3 * pw.2)) ∧ ∀ pw ∈ _em, (_w pw.1.1 pw.1.2 perm = true ∧ (_b below pw.1.2).testBit pw.1.1 = false) ∨ pw.1 ∈ _N := by
  induction fuel generalizing raw certs0 with
  | zero =>
      cases raw with
      | nil =>
          unfold _P at hdec
          cases _dL:Nat.ble 1 (certs0.map Prod.snd).sum
          · rw [_dL] at hdec
            cases hdec
          · rw [_dL] at hdec
            simp only [↓reduceIte,Option.some.injEq,Prod.mk.injEq] at hdec
            have h1:1≤(certs0.map Prod.snd).sum:=Nat.ble_eq.mp _dL
            exact ⟨certs0, by omega, hdec.1.symm, hdec.2.symm, _ce⟩
      | cons _ _ =>
          simp at hfuel
  | succ fuel ih =>
      cases raw with
      | nil =>
          unfold _P at hdec
          cases _dL:Nat.ble 1 (certs0.map Prod.snd).sum
          · rw [_dL] at hdec
            cases hdec
          · rw [_dL] at hdec
            simp only [↓reduceIte,Option.some.injEq,Prod.mk.injEq] at hdec
            have h1:1≤(certs0.map Prod.snd).sum:=Nat.ble_eq.mp _dL
            exact ⟨certs0, by omega, hdec.1.symm, hdec.2.symm, _ce⟩
      | cons _hm r1 =>
          cases r1 with
          | nil =>
              simp [_P] at hdec
          | cons w rest =>
              unfold _P at hdec
              dsimp only at hdec
              let u := Nat.land _hm 15
              let v := Nat.land (Nat.shiftRight _hm 4) 15
              let _c1 := _w u v perm &&
                Nat.beq (Nat.land (Nat.shiftRight (_b below v) u) 1) 0
              cases hbad:(!(_c1 || _cJ u v _N) || Nat.beq w 0)
              · rw [hbad] at hdec
                simp only [Bool.false_eq_true, ↓reduceIte] at hdec
                rw [Bool.or_eq_false_iff] at hbad
                have hvalid_or : (_c1 || _cJ u v _N) = true := by
                  cases hv:(_c1 || _cJ u v _N)
                  · simp [hv] at hbad
                  · rfl
                have hpair_ok :
                    (_w u v perm=true∧(_b below v).testBit u=false) ∨
                    (u, v) ∈ _N := by
                  rw [Bool.or_eq_true] at hvalid_or
                  rcases hvalid_or with hvp | hmp
                  · rw [Bool.and_eq_true] at hvp
                    exact Or.inl ⟨hvp.1,(OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z6 (_b below v) u).mp hvp.2⟩
                  · exact Or.inr ((_fA u v _N).mp hmp)
                let certs1 : List ((Nat × Nat) × Nat) := ((u, v), w) :: certs0
                have hsum1 : (certs0.map Prod.snd).sum + w = (certs1.map Prod.snd).sum := by
                  simp [certs1,Nat.add_comm]
                have hacc1:(u,Nat.shiftLeft 1 v,3 * w) ::
                    certs0.map (fun pw => (pw.1.1,Nat.shiftLeft 1 pw.1.2,3 * pw.2)) =
                    certs1.map (fun pw => (pw.1.1,Nat.shiftLeft 1 pw.1.2,3 * pw.2)):=rfl
                rw [hsum1,hacc1] at hdec
                have hinv1:∀ pw ∈ certs1,
                    (_w pw.1.1 pw.1.2 perm=true∧(_b below pw.1.2).testBit pw.1.1=false) ∨
                    pw.1 ∈ _N := by
                  intro pw hpw
                  rcases List.mem_cons.mp hpw with rfl | hpw'
                  · exact hpair_ok
                  · exact _ce pw hpw'
                have hfuel' : rest.length ≤ fuel := by
                  simp only [List.length_cons] at hfuel
                  omega
                exact ih rest certs1 hfuel' hinv1 hdec
              · rw [hbad] at hdec
                simp at hdec
theorem _ep
    (rB s0 s1 s2:Nat)
    (below outL incL pds tds:List Nat)
    (gps:List (List Nat)) (c:Nat)
    (W_fn:Nat → Nat) (F_fn:Nat → Nat → Nat → Nat)
    (E:Nat) (C1:Nat → Nat → Nat)
    (BCols_masks:Finset Nat) (α_w:Nat → Nat)
    (perm_true:List Nat)
    (hout_len:outL.length=below.length)
    (_eq:_Q rB s0 s1 s2 ≤ below.length)
    (hd_pred:∀ D ∈ _au below pds tds, ∀ z < below.length,
      D.testBit z=true → Nat.land D (_b outL z)=0 →
      Nat.xor D (Nat.shiftLeft 1 z)=0∨Nat.xor D (Nat.shiftLeft 1 z) ∈ _au below pds tds)
    (hW0:W_fn 0=1)
    (hWD:∀ D ∈ _au below pds tds,
      W_fn D = ∑ z ∈ (Finset.range below.length).filter
        (fun z => D.testBit z=true∧Nat.land D (_b outL z)=0),
        W_fn (Nat.xor D (Nat.shiftLeft 1 z)))
    (hF0:∀ u < below.length, ∀ v < below.length,u ≠ v → F_fn u v 0=0)
    (hFD:∀ u < below.length, ∀ v < below.length,u ≠ v →
      ∀ D ∈ _au below pds tds,
      F_fn u v D = ∑ z ∈ (Finset.range below.length).filter
        (fun z => D.testBit z=true∧Nat.land D (_b outL z)=0),
        (F_fn u v (Nat.xor D (Nat.shiftLeft 1 z)) +
          if z=u∧D.testBit v=false then W_fn (Nat.xor D (Nat.shiftLeft 1 z)) else 0))
    (hE_pos:0 < E)
    (hBCols:∀ M ∈ BCols_masks,
      M ∈ (0 :: _au below pds tds) ∧
      Nat.land M ((Nat.shiftLeft 1 (_Q rB s0 s1 s2)) - 1) =
        (Nat.shiftLeft 1 (_Q rB s0 s1 s2)) - 1)
    (hE_eq:E = ∑ M ∈ BCols_masks, α_w M * W_fn M)
    (hC1_eq:∀ u < below.length, ∀ v < below.length,u ≠ v →
      (u < _Q rB s0 s1 s2∨v < _Q rB s0 s1 s2) →
      C1 u v = ∑ M ∈ BCols_masks, α_w M * F_fn u v M)
    (hC1_sum:∀ u < below.length, ∀ v < below.length,u ≠ v → C1 u v+C1 v u=E)
    (hperm_mem:perm_true ∈ gps)
    (_jJ:perm_true.Nodup)
    (hperm_lt:∀ z ∈ perm_true,z < _Q rB s0 s1 s2)
    (hperm_heavy:∀ u v,_w u v perm_true=true →
      (_b below v).testBit u=false → 2 * E < 3 * C1 u v)
    (hno_bal:∀ x < _Q rB s0 s1 s2, ∀ y,
      _Q rB s0 s1 s2 ≤ y → y < below.length →
      (_b below y).testBit x=false → (_b below x).testBit y=false →
      2 * E < 3 * C1 x y∨2 * E < 3 * C1 y x)
    (htag2_defect:∀ u < below.length, ∀ v < below.length,
      ((u < _Q rB s0 s1 s2∧_Q rB s0 s1 s2 ≤ v) ∨
       (v < _Q rB s0 s1 s2∧_Q rB s0 s1 s2 ≤ u)) →
      (_b below v).testBit u=false → (_b below u).testBit v=false →
      2 * E < 3 * C1 u v →
      let full := (Nat.shiftLeft 1 below.length) - 1
      let _is := Nat.xor (_b below u) (Nat.shiftLeft 1 u)
      let _it := Nat.xor (_b below v) (Nat.shiftLeft 1 v)
      let dm := Nat.land _it (Nat.xor full _is)
      let dp := Nat.land (_b outL u) (Nat.xor full (_b outL v))
      let slack := if v < _Q rB s0 s1 s2 then 0 else 6 - _b incL v
      2 ≤ _y dm+_y dp+slack ∧
      ¬ (slack=0∧dm=0∧_G below dp=true)) :
    _aI rB s0 s1 s2 below outL incL pds tds gps c ≠ some true := by
  intro hcert
  have hnd:=_bS below pds tds
  have hd_sorted:(_au below pds tds).Pairwise (· < ·):=hnd.1
  have hd_pos:∀ D ∈ _au below pds tds,0 < D:=hnd.2.1
  unfold _aI at hcert
  cases hc0:Nat.beq c 0
  · rw [hc0] at hcert
    simp only [Bool.false_eq_true, ↓reduceIte] at hcert
    let _g := if Nat.beq rB 0 then s0 else if Nat.beq rB 1 then s0 + s1 else s0 + s1 + s2
    let _o := (Nat.shiftLeft 1 _g) - 1
    let dlist := match _aj (0 :: (below ++ pds ++ tds)) with
      | _ :: ds => ds
      | [] => []
    have _kL:_g=_Q rB s0 s1 s2:=rfl
    have hdlist_eq:dlist=_au below pds tds:=rfl
    cases htag1:Nat.beq (Nat.land c 15) 1
    · rw [htag1] at hcert
      simp only [Bool.false_eq_true, ↓reduceIte] at hcert
      cases htag2:Nat.beq (Nat.land c 15) 2
      · rw [htag2] at hcert
        simp only [Bool.false_eq_true, ↓reduceIte] at hcert
        cases htag3:Nat.beq (Nat.land c 15) 3
        · rw [htag3] at hcert
          simp at hcert
        · rw [htag3] at hcert
          simp only [↓reduceIte] at hcert
          let s1_st := Nat.shiftRight c 16
          let kF := Nat.land s1_st 65535
          let s2_st := Nat.shiftRight s1_st 16
          let _hn := (_aR kF s2_st []).1
          let s' := (_aR kF s2_st []).2
          cases hvf:_X _g below.length _o below (_E 0 outL) dlist _hn
          · change (match _X _g below.length _o below (_E 0 outL) dlist _hn with
              | none => none
              | some _N => _)=some true at hcert
            rw [hvf] at hcert
            cases hcert
          · rename_i _N
            change (match _X _g below.length _o below (_E 0 outL) dlist _hn with
              | none => none
              | some _N => _)=some true at hcert
            rw [hvf] at hcert
            dsimp only at hcert
            cases hvpl:_aC _o below (_E 0 outL) dlist _N gps s'
            · change (if _aC _o below (_E 0 outL) dlist _N gps s' = true
                then some true else none)=some true at hcert
              rw [hvpl] at hcert
              simp at hcert
            · have hforced:=_en _g below outL dlist W_fn F_fn E C1
                BCols_masks α_w hout_len hd_sorted hd_pos hd_pred hW0 hWD hF0 hFD
                hE_pos hBCols hE_eq hC1_eq hC1_sum hno_bal _hn _N hvf
              obtain ⟨_el,sumW,prs,hdec,hdp_bound⟩ :=
                _fB _o below (_E 0 outL) dlist _N gps perm_true s'
                  hperm_mem hvpl
              obtain ⟨_em,_dL,hsumW,hprs,hcerts_ok⟩ :=
                _dC perm_true below _N _el.length _el []
                  sumW prs le_rfl (by intro pw hpw; cases hpw) hdec
              have hpw_props:∀ pw ∈ _em,
                  pw.1.1 < below.length∧pw.1.2 < below.length∧pw.1.1 ≠ pw.1.2 ∧
                  (pw.1.1 < _g ∨ pw.1.2 < _g) ∧ 2 * E < 3 * C1 pw.1.1 pw.1.2 := by
                intro pw hpw
                rcases hcerts_ok pw hpw with ⟨happ,hnb⟩ | hfo
                · obtain ⟨hu_mem,hv_mem,huv_ne⟩:=_c2 pw.1.1 pw.1.2 perm_true _jJ happ
                  have hub:pw.1.1 < _g:=hperm_lt pw.1.1 hu_mem
                  have hvb:pw.1.2 < _g:=hperm_lt pw.1.2 hv_mem
                  have hub_le:_g ≤ below.length:=_eq
                  exact ⟨by omega, by omega, huv_ne, Or.inl hub, hperm_heavy pw.1.1 pw.1.2 happ hnb⟩
                · exact hforced pw.1 hfo
              let weightedPairs := _em.map (fun pw => (pw.1.1, pw.1.2, 3 * pw.2))
              have hwp0 : ∀ p ∈ weightedPairs, F_fn p.1 p.2.1 0 = 0 := by
                intro p hp
                obtain ⟨pw,hpw,rfl⟩:=List.mem_map.mp hp
                have hpr:=hpw_props pw hpw
                exact hF0 pw.1.1 hpr.1 pw.1.2 hpr.2.1 hpr.2.2.1
              have hwpD:∀ p ∈ weightedPairs, ∀ D ∈ dlist,
                  F_fn p.1 p.2.1 D = ∑ z ∈ (Finset.range below.length).filter
                    (fun z => D.testBit z=true∧Nat.land D (_b outL z)=0),
                    (F_fn p.1 p.2.1 (Nat.xor D (Nat.shiftLeft 1 z)) +
                      if z=p.1∧D.testBit p.2.1=false then
                        W_fn (Nat.xor D (Nat.shiftLeft 1 z))
                      else 0) := by
                intro p hp
                obtain ⟨pw,hpw,rfl⟩:=List.mem_map.mp hp
                have hpr:=hpw_props pw hpw
                exact hFD pw.1.1 hpr.1 pw.1.2 hpr.2.1 hpr.2.2.1
              have _jI:=_gd outL dlist below.length weightedPairs W_fn F_fn
                hout_len hd_sorted hd_pos hd_pred hW0 hWD hwp0 hwpD
              dsimp only at _jI
              have hprs_eq : weightedPairs.map (fun p => (p.1, Nat.shiftLeft 1 p.2.1, p.2.2)) = prs := by
                rw [hprs]
                simp [weightedPairs,List.map_map,Function.comp_def]
              have hcols:∀ M ∈ BCols_masks,
                  (_em.map (fun pw => 3 * pw.2 * F_fn pw.1.1 pw.1.2 M)).sum ≤
                    2 * (_em.map Prod.snd).sum * W_fn M := by
                intro M hM
                have hbM:=hBCols M hM
                obtain ⟨h,hh_mem,hh_mask,hh_w,hh_phi⟩:=_jI M hbM.1
                rw [hprs_eq] at hh_mem
                have hbr_h : Nat.land h.mask _o = _o := by
                  rw [hh_mask]
                  exact hbM.2
                have hle:=hdp_bound h hh_mem hbr_h
                rw [hh_w,hh_phi,hsumW] at hle
                have hphi_map:(weightedPairs.map (fun p => p.2.2 * F_fn p.1 p.2.1 M)).sum =
                    (_em.map (fun pw => 3 * pw.2 * F_fn pw.1.1 pw.1.2 M)).sum := by
                  simp [weightedPairs,List.map_map,Function.comp_def]
                rw [← hphi_map]
                exact hle
              exact _hp BCols_masks α_w W_fn
                (fun (p:Nat × Nat) M => F_fn p.1 p.2 M)
                E (fun (p:Nat × Nat) => C1 p.1 p.2)
                hE_pos hE_eq _em _dL
                (fun pw hpw => by
                  have hpr:=hpw_props pw hpw
                  exact hC1_eq pw.1.1 hpr.1 pw.1.2 hpr.2.1 hpr.2.2.1 hpr.2.2.2.1)
                (fun pw hpw => (hpw_props pw hpw).2.2.2.2)
                hcols
      · rw [htag2] at hcert
        simp only [↓reduceIte] at hcert
        let x := Nat.land (Nat.shiftRight c 4) 15
        let y := Nat.land (Nat.shiftRight c 8) 15
        let dir := Nat.land (Nat.shiftRight c 12) 15
        cases hg1:(Nat.ble (x+1) _g && Nat.ble _g y && Nat.ble (y+1) below.length)
        · change (if (!(Nat.ble (x+1) _g && Nat.ble _g y && Nat.ble (y+1) below.length))=true
            then none else _)=some true at hcert
          rw [hg1] at hcert
          simp at hcert
        · change (if (!(Nat.ble (x+1) _g && Nat.ble _g y && Nat.ble (y+1) below.length))=true
            then none else _)=some true at hcert
          rw [hg1] at hcert
          simp only [Bool.not_true,Bool.false_eq_true, ↓reduceIte] at hcert
          cases hg2:(Nat.beq (Nat.land (Nat.shiftRight (_b below y) x) 1) 1 ||
                       Nat.beq (Nat.land (Nat.shiftRight (_b below x) y) 1) 1)
          · rw [hg2] at hcert
            simp only [Bool.false_eq_true, ↓reduceIte] at hcert
            cases hg3:(Nat.beq dir 0 || Nat.beq dir 1)
            · rw [hg3] at hcert
              simp at hcert
            · rw [hg3] at hcert
              simp only [Bool.not_true,Bool.false_eq_true, ↓reduceIte] at hcert
              cases hg4:_r _o (_E 0 outL) dlist x y dir
              · change (if (!_r _o (_E 0 outL) dlist x y dir)=true
                  then none else _)=some true at hcert
                rw [hg4] at hcert
                simp at hcert
              · change (if (!_r _o (_E 0 outL) dlist x y dir)=true
                  then none else _)=some true at hcert
                rw [hg4] at hcert
                simp only [Bool.not_true,Bool.false_eq_true, ↓reduceIte] at hcert
                simp only [Bool.and_eq_true,Nat.ble_eq] at hg1
                have hxb : x < _g := by omega
                have hylo:_g ≤ y:=hg1.1.2
                have hyn : y < below.length := by omega
                have hxn : x < below.length := by omega
                have hxy_ne : x ≠ y := by omega
                rw [Bool.or_eq_false_iff] at hg2
                have hyx_f : (_b below y).testBit x = false := by
                  cases hb:(_b below y).testBit x
                  · rfl
                  · have ht:=(OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z5 (_b below y) x).mpr hb
                    rw [hg2.1] at ht
                    cases ht
                have hxy_f : (_b below x).testBit y = false := by
                  cases hb:(_b below x).testBit y
                  · rfl
                  · have ht:=(OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z5 (_b below x) y).mpr hb
                    rw [hg2.2] at ht
                    cases ht
                have hsp:=_bY outL dlist below.length
                  _o x y W_fn F_fn E C1 BCols_masks α_w
                  hout_len hd_sorted hd_pos hd_pred hW0 hWD
                  (hF0 x hxn y hyn hxy_ne) (hFD x hxn y hyn hxy_ne)
                  hE_pos hBCols hE_eq (hC1_eq x hxn y hyn hxy_ne (Or.inl hxb))
                  (hC1_sum x hxn y hyn hxy_ne)
                  (hno_bal x hxb y hylo hyn hyx_f hxy_f)
                rw [Bool.or_eq_true] at hg3
                rcases hg3 with hd0 | hd1
                · have hdir0:dir=0:=Nat.eq_of_beq_eq_true hd0
                  have hd1f : Nat.beq dir 1 = false := by
                    rw [hdir0]
                    rfl
                  have hg4' : _r _o (_E 0 outL) dlist x y 0 = true := by
                    have htmp:=hg4
                    rw [hdir0] at htmp
                    exact htmp
                  change (let p := if Nat.beq dir 1 = true then (x, y) else (y, x)
                    let _is := Nat.xor (_b below p.1) (Nat.shiftLeft 1 p.1)
                    let _it := Nat.xor (_b below p.2) (Nat.shiftLeft 1 p.2)
                    let dm := Nat.land _it (Nat.xor ((Nat.shiftLeft 1 below.length) - 1) _is)
                    let dp := Nat.land (_b outL p.1) (Nat.xor ((Nat.shiftLeft 1 below.length) - 1) (_b outL p.2))
                    let slack := if Nat.ble (p.2 + 1) _g = true then 0 else 6 - _b incL p.2
                    if (Nat.ble (_y dm+_y dp+slack) 1 ||
                        (Nat.beq slack 0 && Nat.beq dm 0 && _G below dp))=true
                    then some true else none)=some true at hcert
                  simp only [hd1f,Bool.false_eq_true, ↓reduceIte] at hcert
                  have hdef:=htag2_defect y hyn x hxn (Or.inr ⟨hxb,hylo⟩)
                    hxy_f hyx_f (hsp.1 hg4')
                  dsimp only at hdef
                  have hslack:(if Nat.ble (x+1) _g=true then 0 else 6 - _b incL x) =
                      (if x < _Q rB s0 s1 s2 then 0 else 6 - _b incL x) := by
                    have hbt : Nat.ble (x + 1) _g = true := Nat.ble_eq.mpr (by omega)
                    have hxb' : x < _Q rB s0 s1 s2:=hxb
                    simp [hbt,hxb']
                  rw [← hslack] at hdef
                  cases hbad:(Nat.ble (_y (Nat.land (Nat.xor (_b below x) (Nat.shiftLeft 1 x))
                      (Nat.xor ((Nat.shiftLeft 1 below.length) - 1) (Nat.xor (_b below y) (Nat.shiftLeft 1 y)))) +
                    _y (Nat.land (_b outL y)
                      (Nat.xor ((Nat.shiftLeft 1 below.length) - 1) (_b outL x))) +
                    (if Nat.ble (x+1) _g=true then 0 else 6 - _b incL x)) 1 ||
                    (Nat.beq (if Nat.ble (x+1) _g=true then 0 else 6 - _b incL x) 0 &&
                     Nat.beq (Nat.land (Nat.xor (_b below x) (Nat.shiftLeft 1 x))
                       (Nat.xor ((Nat.shiftLeft 1 below.length) - 1) (Nat.xor (_b below y) (Nat.shiftLeft 1 y)))) 0 &&
                     _G below (Nat.land (_b outL y)
                       (Nat.xor ((Nat.shiftLeft 1 below.length) - 1) (_b outL x)))))
                  · rw [hbad] at hcert
                    simp at hcert
                  · rw [Bool.or_eq_true] at hbad
                    rcases hbad with hb1 | hb2
                    · have hle1:=Nat.ble_eq.mp hb1
                      have hge2:=hdef.1
                      omega
                    · simp only [Bool.and_eq_true] at hb2
                      exact hdef.2 ⟨Nat.eq_of_beq_eq_true hb2.1.1,Nat.eq_of_beq_eq_true hb2.1.2,hb2.2⟩
                · have hdir1:dir=1:=Nat.eq_of_beq_eq_true hd1
                  have hg4' : _r _o (_E 0 outL) dlist x y 1 = true := by
                    have htmp:=hg4
                    rw [hdir1] at htmp
                    exact htmp
                  change (let p := if Nat.beq dir 1 = true then (x, y) else (y, x)
                    let _is := Nat.xor (_b below p.1) (Nat.shiftLeft 1 p.1)
                    let _it := Nat.xor (_b below p.2) (Nat.shiftLeft 1 p.2)
                    let dm := Nat.land _it (Nat.xor ((Nat.shiftLeft 1 below.length) - 1) _is)
                    let dp := Nat.land (_b outL p.1) (Nat.xor ((Nat.shiftLeft 1 below.length) - 1) (_b outL p.2))
                    let slack := if Nat.ble (p.2 + 1) _g = true then 0 else 6 - _b incL p.2
                    if (Nat.ble (_y dm+_y dp+slack) 1 ||
                        (Nat.beq slack 0 && Nat.beq dm 0 && _G below dp))=true
                    then some true else none)=some true at hcert
                  simp only [hd1, ↓reduceIte] at hcert
                  have hdef:=htag2_defect x hxn y hyn (Or.inl ⟨hxb,hylo⟩)
                    hyx_f hxy_f (hsp.2.1 hg4')
                  dsimp only at hdef
                  have hslack:(if Nat.ble (y+1) _g=true then 0 else 6 - _b incL y) =
                      (if y < _Q rB s0 s1 s2 then 0 else 6 - _b incL y) := by
                    have hbf : Nat.ble (y + 1) _g = false := by
                      cases hbt:Nat.ble (y+1) _g
                      · rfl
                      · have:=Nat.ble_eq.mp hbt
                        omega
                    have hny : ¬ y < _Q rB s0 s1 s2 := by
                      change ¬ y < _g
                      omega
                    simp [hbf,hny]
                  rw [← hslack] at hdef
                  cases hbad:(Nat.ble (_y (Nat.land (Nat.xor (_b below y) (Nat.shiftLeft 1 y))
                      (Nat.xor ((Nat.shiftLeft 1 below.length) - 1) (Nat.xor (_b below x) (Nat.shiftLeft 1 x)))) +
                    _y (Nat.land (_b outL x)
                      (Nat.xor ((Nat.shiftLeft 1 below.length) - 1) (_b outL y))) +
                    (if Nat.ble (y+1) _g=true then 0 else 6 - _b incL y)) 1 ||
                    (Nat.beq (if Nat.ble (y+1) _g=true then 0 else 6 - _b incL y) 0 &&
                     Nat.beq (Nat.land (Nat.xor (_b below y) (Nat.shiftLeft 1 y))
                       (Nat.xor ((Nat.shiftLeft 1 below.length) - 1) (Nat.xor (_b below x) (Nat.shiftLeft 1 x)))) 0 &&
                     _G below (Nat.land (_b outL x)
                       (Nat.xor ((Nat.shiftLeft 1 below.length) - 1) (_b outL y)))))
                  · rw [hbad] at hcert
                    simp at hcert
                  · rw [Bool.or_eq_true] at hbad
                    rcases hbad with hb1 | hb2
                    · have hle1:=Nat.ble_eq.mp hb1
                      have hge2:=hdef.1
                      omega
                    · simp only [Bool.and_eq_true] at hb2
                      exact hdef.2 ⟨Nat.eq_of_beq_eq_true hb2.1.1,Nat.eq_of_beq_eq_true hb2.1.2,hb2.2⟩
          · rw [hg2] at hcert
            simp at hcert
    · rw [htag1] at hcert
      simp only [↓reduceIte] at hcert
      let x := Nat.land (Nat.shiftRight c 4) 15
      let y := Nat.land (Nat.shiftRight c 8) 15
      cases hg1:(Nat.ble (x+1) _g && Nat.ble _g y && Nat.ble (y+1) below.length)
      · change (if (!(Nat.ble (x+1) _g && Nat.ble _g y && Nat.ble (y+1) below.length))=true
          then none else _)=some true at hcert
        rw [hg1] at hcert
        simp at hcert
      · change (if (!(Nat.ble (x+1) _g && Nat.ble _g y && Nat.ble (y+1) below.length))=true
          then none else _)=some true at hcert
        rw [hg1] at hcert
        simp only [Bool.not_true,Bool.false_eq_true, ↓reduceIte] at hcert
        cases hg2:(Nat.beq (Nat.land (Nat.shiftRight (_b below y) x) 1) 1 ||
                     Nat.beq (Nat.land (Nat.shiftRight (_b below x) y) 1) 1)
        · rw [hg2] at hcert
          simp only [Bool.false_eq_true, ↓reduceIte] at hcert
          cases hg4:_r _o (_E 0 outL) dlist x y 2
          · change (if _r _o (_E 0 outL) dlist x y 2=true
              then some true else none)=some true at hcert
            rw [hg4] at hcert
            simp at hcert
          · simp only [Bool.and_eq_true,Nat.ble_eq] at hg1
            have hxb : x < _g := by omega
            have hylo:_g ≤ y:=hg1.1.2
            have hyn : y < below.length := by omega
            have hxn : x < below.length := by omega
            have hxy_ne : x ≠ y := by omega
            rw [Bool.or_eq_false_iff] at hg2
            have hyx_f : (_b below y).testBit x = false := by
              cases hb:(_b below y).testBit x
              · rfl
              · have ht:=(OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z5 (_b below y) x).mpr hb
                rw [hg2.1] at ht
                cases ht
            have hxy_f : (_b below x).testBit y = false := by
              cases hb:(_b below x).testBit y
              · rfl
              · have ht:=(OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z5 (_b below x) y).mpr hb
                rw [hg2.2] at ht
                cases ht
            exact (_bY outL dlist below.length
              _o x y W_fn F_fn E C1 BCols_masks α_w
              hout_len hd_sorted hd_pos hd_pred hW0 hWD
              (hF0 x hxn y hyn hxy_ne) (hFD x hxn y hyn hxy_ne)
              hE_pos hBCols hE_eq (hC1_eq x hxn y hyn hxy_ne (Or.inl hxb))
              (hC1_sum x hxn y hyn hxy_ne)
              (hno_bal x hxb y hylo hyn hyx_f hxy_f)).2.2 hg4
        · rw [hg2] at hcert
          simp at hcert
  · rw [hc0] at hcert
    simp at hcert
def _fR:=_p.1.2.1.1.1.1
def _fC:=_p.1.2.1.1.1.2.1
noncomputable def μ (P : Type) [PartialOrder P] [Fintype P] (H : Finset P) (σ : P ≃ Fin (Fintype.card P)) : Finset P := by
 classical
 exact H.filter (fun y => ∀ z:P,z ∉ H → σ y < σ z)
def _dR (P:Type) [PartialOrder P] [Fintype P] [DecidableEq P]
  (H M:Finset P):Type :=
 {τ : {x:P // x ∉ M} ≃ Fin (Fintype.card {x:P // x ∉ M}) //
  StrictMono τ ∧
   ∀ y:{x:P // x ∉ M},y.1 ∈ H →
    ∃ z:{x:P // x ∉ M},z.1 ∉ H ∧ τ z < τ y}
def _ix (P:Type) [PartialOrder P] [Fintype P] [DecidableEq P]
  (M:Finset P):Type :=
 {π : ↥M ≃ Fin M.card // StrictMono π}
theorem _h1 (P : Type) [PartialOrder P] [Fintype P] (H : Finset P) (σ : P ≃ Fin (Fintype.card P)) (x : P) : x ∈ μ P H σ ↔ x ∈ H ∧ ∀ z : P, z ∉ H → σ x < σ z := by
 classical
 simp only [μ,Finset.mem_filter]
theorem _kM (P : Type) [PartialOrder P] [Fintype P] (H : Finset P) (σ : P ≃ Fin (Fintype.card P)) (x y : P) (hx : x ∈ μ P H σ) (hy : y ∉ μ P H σ) : σ x < σ y := by
 classical
 have hxout:∀ z:P,z ∉ H → σ x < σ z :=
  ((_h1 P H σ x).mp hx).2
 by_contra hn
 have hle : σ y ≤ σ x:=le_of_not_gt hn
 have hyH : y ∈ H := by
  by_contra h
  exact hn (hxout y h)
 apply hy
 apply (_h1 P H σ y).mpr
 exact ⟨hyH,fun z hz => lt_of_le_of_lt hle (hxout z hz)⟩
theorem _jK (P : Type) [PartialOrder P] [Fintype P] (H M : Finset P) (σ : P ≃ Fin (Fintype.card P)) (hMH : M ⊆ H) (hcut : ∀ x ∈ M, ∀ y : P, y ∉ M → σ x < σ y) (hgap : ∀ y ∈ H, y ∉ M → ∃ z : P, z ∉ H ∧ σ z < σ y) : μ P H σ = M := by
 classical
 ext x
 constructor
 ·intro hx
  by_contra h
  obtain ⟨z,hz,hzx⟩:=hgap x ((_h1 P H σ x).mp hx).1 h
  exact (lt_asymm hzx) (((_h1 P H σ x).mp hx).2 z hz)
 ·intro hx
  apply (_h1 P H σ x).mpr
  refine ⟨hMH hx, ?_⟩
  intro z hz
  apply hcut x hx z
  intro hzm
  exact hz (hMH hzm)
theorem μ_gap (P : Type) [PartialOrder P] [Fintype P] (H : Finset P) (σ : P ≃ Fin (Fintype.card P)) (y : P) (hy : y ∈ H) (hym : y ∉ μ P H σ) : ∃ z : P, z ∉ H ∧ σ z < σ y := by
 classical
 have hn : ¬ ∀ z : P, z ∉ H → σ y < σ z := by
  intro h
  exact hym ((_h1 P H σ y).mpr ⟨hy,h⟩)
 push_neg at hn
 obtain ⟨z,hz,hzy⟩:=hn
 refine ⟨z,hz, ?_⟩
 rcases lt_or_eq_of_le hzy with hlt | heq
 ·exact hlt
 ·have hzy' : z=y := σ.injective heq
  subst z
  exact (hz hy).elim
theorem _jB (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] (H M : Finset P) (σ : P ≃ Fin (Fintype.card P)) (hMH : M ⊆ H) (hμ : μ P H σ = M) (y : {x : P // x ∉ M}) (hy : y.1 ∈ H) : ∃ z : {x : P // x ∉ M}, z.1 ∉ H ∧ σ z.1 < σ y.1 := by
 have hym : y.1 ∉ μ P H σ := by
  rw [hμ]
  exact y.2
 obtain ⟨z,hz,hzy⟩ := μ_gap P H σ y.1 hy hym
 refine ⟨⟨z, ?_⟩,hz,hzy⟩
 intro hzM
 exact hz (hMH hzM)
def _hO:=_p.1.2.1.1.1.2.2
theorem _jr (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] (H B M : Finset P) (_gy : ∀ x ∈ H, ∀ z : P, z ≤ x → z ∈ H) (hM : M ∈ _a2 P H B) (y : P) (hy : y ∈ M) (x : P) (hxy : x ≤ y) : x ∈ M := by
 have hm:=(_hO P H B M).mp hM
 exact hm.2.2 y hy x (_gy y (hm.1 hy) x hxy) hxy
theorem _hs (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] (H B : Finset P) (hBH : B ⊆ H) (_cK : ∀ x ∈ B, ∀ z : P, z ∉ H → x < z) (σ : P ≃ Fin (Fintype.card P)) (hσ : StrictMono σ) : μ P H σ ∈ _a2 P H B := by
 classical
 apply (_hO P H B (μ P H σ)).mpr
 refine ⟨?_, ?_, ?_⟩
 ·intro x hx
  exact ((_h1 P H σ x).mp hx).1
 ·intro x hx
  apply (_h1 P H σ x).mpr
  refine ⟨hBH hx, ?_⟩
  intro z hz
  exact hσ (_cK x hx z hz)
 ·intro x hx z hz hzx
  apply (_h1 P H σ z).mpr
  refine ⟨hz, ?_⟩
  intro t ht
  have hxt:=((_h1 P H σ x).mp hx).2 t ht
  rcases lt_or_eq_of_le hzx with hlt | heq
  ·exact lt_trans (hσ hlt) hxt
  ·subst z
   exact hxt
theorem _h8 (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] (H B : Finset P) (hBH : B ⊆ H) (_cK : ∀ x ∈ B, ∀ z : P, z ∉ H → x < z) (σ : P ≃ Fin (Fintype.card P)) (hσ : StrictMono σ) (u v : P) (hb : u ∈ B ∨ v ∈ B) (hu : u ∉ μ P H σ) : σ v < σ u := by
 have hBm:B ⊆ μ P H σ :=
  ((_hO P H B (μ P H σ)).mp
   (_hs P H B hBH _cK σ hσ)).2.1
 have hv : v ∈ μ P H σ := by
  rcases hb with huB | hvB
  ·exact (hu (hBm huB)).elim
  ·exact hBm hvB
 exact _kM P H σ v u hv hu
noncomputable def _cr (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] (H M : Finset P) (τ : _dR P H M) (π : _ix P M) : P ≃ Fin (Fintype.card P) := by
 classical
 let parts : {x : P // x ∈ M} ⊕ {x : P // x ∉ M} ≃ P :=
  Equiv.sumCompl (· ∈ M)
 let eCardA : Fin M.card ≃ Fin (Fintype.card {x : P // x ∈ M}) :=
  finCongr (Fintype.card_coe M).symm
 let size :
   Fintype.card {x:P // x ∈ M} +
    Fintype.card {x:P // x ∉ M} = Fintype.card P :=
  Fintype.card_sum.symm.trans (Fintype.card_congr parts)
 exact parts.symm.trans
  (((π.1.trans eCardA).sumCongr τ.1).trans
   (finSumFinEquiv.trans (finCongr size)))
def _kG:=_p.1.2.1.1.2.1
def _i7:=_p.1.2.1.1.2.2.1
theorem _a6 (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] (H M : Finset P) (τ : _dR P H M) (π : _ix P M) (x : P) (hx : x ∈ M) : (_cr P H M τ π x).val = (π.1 ⟨x, hx⟩).val := by
 classical
 unfold _cr
 dsimp only
 have hsymm:(Equiv.sumCompl (· ∈ M)).symm x=Sum.inl ⟨x,hx⟩ :=
  (Equiv.sumCompl (· ∈ M)).symm_apply_eq.mpr rfl
 simp [hsymm]
theorem _aT (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] (H M : Finset P) (τ : _dR P H M) (π : _ix P M) (x : P) (hx : x ∉ M) : (_cr P H M τ π x).val = M.card + (τ.1 ⟨x, hx⟩).val := by
 classical
 unfold _cr
 dsimp only
 have hsymm:(Equiv.sumCompl (· ∈ M)).symm x=Sum.inr ⟨x,hx⟩ :=
  (Equiv.sumCompl (· ∈ M)).symm_apply_eq.mpr rfl
 simp [hsymm,Fintype.card_coe]
noncomputable def _h9 (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] (H B M : Finset P) (_gy : ∀ x ∈ H, ∀ z : P, z ≤ x → z ∈ H) (hM : M ∈ _a2 P H B) : _dR P H M × _ix P M ≃ {σ : P ≃ Fin (Fintype.card P) // StrictMono σ ∧ μ P H σ = M} := by
 classical
 have hMH:M ⊆ H:=((_hO P H B M).mp hM).1
 have mono (p:_dR P H M × _ix P M) :
   StrictMono (_cr P H M p.1 p.2) := by
  intro a b hab
  rw [Fin.lt_def]
  by_cases ha:a ∈ M <;> by_cases hb:b ∈ M
  ·rw [_a6 P H M p.1 p.2 a ha,_a6 P H M p.1 p.2 b hb]
   exact p.2.2 hab
  ·rw [_a6 P H M p.1 p.2 a ha,_aT P H M p.1 p.2 b hb]
   have:=(p.2.1 ⟨a,ha⟩).isLt
   omega
  ·exact (ha (_jr P H B M _gy hM b hb a hab.le)).elim
  ·rw [_aT P H M p.1 p.2 a ha,_aT P H M p.1 p.2 b hb]
   exact Nat.add_lt_add_left (p.1.2.1 hab) M.card
 have mu_eq (p:_dR P H M × _ix P M) :
   μ P H (_cr P H M p.1 p.2) = M := by
  apply _jK P H M (_cr P H M p.1 p.2) hMH
  ·intro x hx y hy
   rw [Fin.lt_def,_a6 P H M p.1 p.2 x hx,
    _aT P H M p.1 p.2 y hy]
   have:=(p.2.1 ⟨x,hx⟩).isLt
   omega
  ·intro y hyH hyM
   obtain ⟨z,hzH,hzy⟩:=p.1.2.2 ⟨y,hyM⟩ hyH
   refine ⟨z.1,hzH, ?_⟩
   rw [Fin.lt_def,_aT P H M p.1 p.2 z.1 z.2,
    _aT P H M p.1 p.2 y hyM]
   exact Nat.add_lt_add_left hzy M.card
 let combine (p : _dR P H M × _ix P M) :
   {σ : P ≃ Fin (Fintype.card P) // StrictMono σ ∧ μ P H σ = M} :=
  ⟨_cr P H M p.1 p.2,mono p,mu_eq p⟩
 have inj : Function.Injective combine := by
  intro p q h
  have valEq (x:P):(_cr P H M p.1 p.2 x).val =
    (_cr P H M q.1 q.2 x).val :=
   congrArg (fun s:{σ : P ≃ Fin (Fintype.card P) // StrictMono σ ∧ μ P H σ = M} =>
    (s.1 x).val) h
  apply Prod.ext
  ·apply Subtype.ext
   apply Equiv.ext
   intro y
   apply Fin.ext
   have hy:=valEq y.1
   rw [_aT P H M p.1 p.2 y.1 y.2,
    _aT P H M q.1 q.2 y.1 y.2] at hy
   exact Nat.add_left_cancel hy
  ·apply Subtype.ext
   apply Equiv.ext
   intro x
   apply Fin.ext
   have hx:=valEq x.1
   rw [_a6 P H M p.1 p.2 x.1 x.2,
    _a6 P H M q.1 q.2 x.1 x.2] at hx
   exact hx
 have surj : Function.Surjective combine := by
  rintro ⟨σ,hσ,hμ⟩
  let parts : {x : P // x ∈ M} ⊕ {x : P // x ∉ M} ≃ P := Equiv.sumCompl (· ∈ M)
  have cross (a:{x:P // x ∈ M}) (b:{x:P // x ∉ M}) :
    σ (parts (.inl a)) < σ (parts (.inr b)) :=
   _kM P H σ a.1 b.1 (hμ.symm ▸ a.2) (hμ.symm ▸ b.2)
  obtain ⟨bottom,top⟩:=OMA.R_wp_1_3_2_3_conjecture_R1.factor_ranks parts σ cross
  have hcardM:Fintype.card {x:P // x ∈ M} = M.card:=Fintype.card_coe M
  have hcardC : M.card + Fintype.card {x : P // x ∉ M} = Fintype.card P := by
   rw [← hcardM]
   exact Fintype.card_sum.symm.trans (Fintype.card_congr parts)
  let lFun (a : ↥M) : Fin M.card :=
   ⟨(σ a.1).val, by
    have hb:=bottom ⟨a.1,a.2⟩
    change (σ a.1).val < Fintype.card {x:P // x ∈ M} at hb
    omega⟩
  let uFun (b : {x : P // x ∉ M}) : Fin (Fintype.card {x : P // x ∉ M}) :=
   ⟨(σ b.1).val - M.card, by
    have ht:=top b
    change Fintype.card {x:P // x ∈ M} ≤ (σ b.1).val at ht
    have hi:=(σ b.1).isLt
    omega⟩
  have lInj : Function.Injective lFun := by
   intro a1 a2 h
   apply Subtype.ext
   have hv:=congrArg Fin.val h
   dsimp only [lFun] at hv
   exact σ.injective (Fin.ext hv)
  have uInj : Function.Injective uFun := by
   intro b1 b2 h
   apply Subtype.ext
   apply σ.injective
   apply Fin.ext
   have hv:=congrArg Fin.val h
   dsimp only [uFun] at hv
   have ht1:=top b1
   have ht2:=top b2
   change Fintype.card {x:P // x ∈ M} ≤ (σ b1.1).val at ht1
   change Fintype.card {x:P // x ∈ M} ≤ (σ b2.1).val at ht2
   omega
  let πEq : ↥M ≃ Fin M.card :=
   Equiv.ofBijective lFun ((Fintype.bijective_iff_injective_and_card lFun).mpr
    ⟨lInj, by simp⟩)
  let τEq : {x : P // x ∉ M} ≃ Fin (Fintype.card {x : P // x ∉ M}) :=
   Equiv.ofBijective uFun ((Fintype.bijective_iff_injective_and_card uFun).mpr
    ⟨uInj, by simp⟩)
  have πMono:StrictMono πEq:=fun {_ _} hab => hσ hab
  have τMono : StrictMono τEq := by
   intro b1 b2 hab
   have hlt:(σ b1.1).val < (σ b2.1).val:=hσ hab
   have ht1:=top b1
   change Fintype.card {x:P // x ∈ M} ≤ (σ b1.1).val at ht1
   change (σ b1.1).val - M.card < (σ b2.1).val - M.card
   omega
  have τGap:∀ y:{x:P // x ∉ M},y.1 ∈ H →
    ∃ z : {x : P // x ∉ M}, z.1 ∉ H ∧ τEq z < τEq y := by
   intro y hyH
   obtain ⟨z,hzH,hzy⟩:=_jB P H M σ hMH hμ y hyH
   refine ⟨z,hzH, ?_⟩
   have hlt:(σ z.1).val < (σ y.1).val:=hzy
   have htz:=top z
   change Fintype.card {x:P // x ∈ M} ≤ (σ z.1).val at htz
   change (σ z.1).val - M.card < (σ y.1).val - M.card
   omega
  let p : _dR P H M × _ix P M := (⟨τEq, τMono, τGap⟩, ⟨πEq, πMono⟩)
  refine ⟨p,Subtype.ext (Equiv.ext fun x => Fin.ext ?_)⟩
  by_cases hx:x ∈ M
  ·rw [show ((combine p).1 x).val=_ from _a6 P H M p.1 p.2 x hx]
   rfl
  ·rw [show ((combine p).1 x).val=_ from _aT P H M p.1 p.2 x hx]
   have htx:=top ⟨x,hx⟩
   change Fintype.card {x:P // x ∈ M} ≤ (σ x).val at htx
   change M.card+((σ x).val - M.card)=(σ x).val
   omega
 exact Equiv.ofBijective combine ⟨inj,surj⟩
theorem _ed (P:Type) [PartialOrder P] [Fintype P] [DecidableEq P]
    (H B:Finset P)
    (hBH:B ⊆ H)
    (_gy:∀ x ∈ H, ∀ z:P,z ≤ x → z ∈ H)
    (hB_down:∀ x ∈ B, ∀ z ∈ H,z ≤ x → z ∈ B)
    (_cK:∀ x ∈ B, ∀ z:P,z ∉ H → x < z) :
    let _a2 : Finset (Finset P) := by
      classical
      exact H.powerset.filter (fun M => B ⊆ M ∧ ∀ x ∈ M, ∀ z ∈ H,z ≤ x → z ∈ M)
    ∃ α : Finset P → ℕ,
      _bl P [] = ∑ M ∈ _a2, α M * W P M ∧
      ∀ u ∈ H, ∀ v ∈ H,u ≠ v → (u ∈ B∨v ∈ B) →
        _bl P [(u, v)] = ∑ M ∈ _a2, α M * F P u v M := by
  classical
  let C : Finset (Finset P) := _a2 P H B
  change ∃ α : Finset P → ℕ,
    _bl P [] = ∑ M ∈ C, α M * W P M ∧
    ∀ u ∈ H, ∀ v ∈ H,u ≠ v → (u ∈ B∨v ∈ B) →
      _bl P [(u,v)] = ∑ M ∈ C, α M * F P u v M
  letI (M : Finset P) : Fintype (_dR P H M) := by
    unfold _dR
    infer_instance
  letI (M : Finset P) : Fintype (_ix P M) := by
    unfold _ix
    infer_instance
  let α : Finset P → ℕ :=
    fun M => if M ∈ C then Fintype.card (_dR P H M) else 0
  refine ⟨α, ?_, ?_⟩
  · rw [_kG,Nat.card_eq_fintype_card, ← Finset.card_univ]
    let AllExt := {σ : P ≃ Fin (Fintype.card P) // StrictMono σ}
    rw [Finset.card_eq_sum_card_fiberwise
      (f:=fun s:AllExt => μ P H s.1) (t:=C)
      (fun s _ => _hs P H B hBH _cK s.1 s.2)]
    apply Finset.sum_congr rfl
    intro M hM
    simp only [α,if_pos hM]
    have hfib:((Finset.univ:Finset AllExt).filter (fun s => μ P H s.1=M)).card =
        Fintype.card {σ : P ≃ Fin (Fintype.card P) // StrictMono σ ∧ μ P H σ = M} := by
      rw [← Fintype.card_subtype]
      apply Fintype.card_congr
      exact
        { toFun:=fun s => ⟨s.1.1,s.1.2,s.2⟩
          invFun:=fun s => ⟨⟨s.1,s.2.1⟩,s.2.2⟩
          left_inv := fun s => by apply Subtype.ext; apply Subtype.ext; rfl
          right_inv := fun s => by apply Subtype.ext; rfl }
    rw [hfib, ← Fintype.card_congr (_h9 P H B M _gy hM),Fintype.card_prod]
    have hw : Fintype.card (_ix P M) = W P M := by
      unfold W _ix
      exact Nat.card_eq_fintype_card.symm
    rw [hw]
  · intro u hu v hv _ hb
    rw [_i7,Nat.card_eq_fintype_card, ← Finset.card_univ]
    let PairExt := {σ : P ≃ Fin (Fintype.card P) // StrictMono σ ∧ σ u < σ v}
    rw [Finset.card_eq_sum_card_fiberwise
      (f:=fun s:PairExt => μ P H s.1) (t:=C)
      (fun s _ => _hs P H B hBH _cK s.1 s.2.1)]
    apply Finset.sum_congr rfl
    intro M hM
    simp only [α,if_pos hM]
    by_cases huM:u ∈ M
    · by_cases hvM:v ∈ M
      · have hF:F P u v M =
            Fintype.card {π : ↥M ≃ Fin M.card // StrictMono π ∧ π ⟨u, huM⟩ < π ⟨v, hvM⟩} := by
          simp only [F,dif_pos huM,dif_pos hvM,Nat.card_eq_fintype_card]
        rw [hF, ← Fintype.card_subtype, ← Fintype.card_prod]
        apply Fintype.card_congr
        let pe := _h9 P H B M _gy hM
        refine
          { toFun:=fun s =>
              let p := pe.symm ⟨s.1.1, s.1.2.1, s.2⟩
              (p.1, ⟨p.2.1, p.2.2, by
                have heq:pe p=⟨s.1.1,s.1.2.1,s.2⟩:=pe.apply_symm_apply _
                have hlt : (pe p).1 u < (pe p).1 v := by
                  rw [heq]
                  exact s.1.2.2
                rw [Fin.lt_def] at hlt ⊢
                have h1:=_a6 P H M p.1 p.2 u huM
                have h2:=_a6 P H M p.1 p.2 v hvM
                change ((pe p).1 u).val=_ at h1
                change ((pe p).1 v).val=_ at h2
                omega⟩)
            invFun:=fun q =>
              let s := pe (q.1, ⟨q.2.1, q.2.2.1⟩)
              ⟨⟨s.1, s.2.1, by
                rw [Fin.lt_def]
                have h1:=_a6 P H M q.1 ⟨q.2.1,q.2.2.1⟩ u huM
                have h2:=_a6 P H M q.1 ⟨q.2.1,q.2.2.1⟩ v hvM
                change (s.1 u).val=(q.2.1 ⟨u,huM⟩).val at h1
                change (s.1 v).val=(q.2.1 ⟨v,hvM⟩).val at h2
                rw [h1,h2]
                exact q.2.2.2⟩,s.2.2⟩
            left_inv := fun s => by
              apply Subtype.ext
              apply Subtype.ext
              have h:=pe.apply_symm_apply ⟨s.1.1,s.1.2.1,s.2⟩
              exact congrArg (fun r => r.1) h
            right_inv := fun q => by
              dsimp only
              let s0 := pe (q.1, ⟨q.2.1, q.2.2.1⟩)
              have hs0:(⟨s0.1,s0.2.1,s0.2.2⟩ :
                  {σ : P ≃ Fin (Fintype.card P) // StrictMono σ ∧ μ P H σ = M})=s0 :=
                Subtype.ext rfl
              have h:pe.symm s0=(q.1,⟨q.2.1,q.2.2.1⟩) :=
                pe.symm_apply_apply (q.1,⟨q.2.1,q.2.2.1⟩)
              apply Prod.ext
              · change (pe.symm ⟨s0.1,s0.2.1,s0.2.2⟩).1=q.1
                rw [hs0]
                exact congrArg Prod.fst h
              · apply Subtype.ext
                change (pe.symm ⟨s0.1,s0.2.1,s0.2.2⟩).2.1=q.2.1
                rw [hs0]
                exact congrArg (fun r => r.2.1) h }
      · have hF : F P u v M = W P M := by
          simp only [F,dif_pos huM,dif_neg hvM]
        have hw : W P M = Fintype.card (_ix P M) := by
          unfold W _ix
          exact Nat.card_eq_fintype_card
        rw [hF,hw, ← Fintype.card_subtype, ← Fintype.card_prod]
        apply Fintype.card_congr
        refine Equiv.trans ?_ (_h9 P H B M _gy hM).symm
        exact
          { toFun:=fun s => ⟨s.1.1,s.1.2.1,s.2⟩
            invFun:=fun s =>
              ⟨⟨s.1,s.2.1,_kM P H s.1 u v (s.2.2.symm ▸ huM) (s.2.2.symm ▸ hvM)⟩,s.2.2⟩
            left_inv := fun s => by apply Subtype.ext; apply Subtype.ext; rfl
            right_inv := fun s => by apply Subtype.ext; rfl }
    · have hF : F P u v M = 0 := by
        simp only [F,dif_neg huM]
      rw [hF,Nat.mul_zero,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
      intro s _ hμs
      have hrev:=_h8 P H B hBH _cK s.1 s.2.1 u v hb (hμs.symm ▸ huM)
      exact lt_asymm s.2.2 hrev
def _bh:=_p.1.2.1.1.2.2.2
def _iy:=_p.1.2.1.2.1.1
def _br:=_p.1.2.1.2.1.2.1
def _bB:=_p.1.2.1.2.1.2.2
def _dF:=_p.1.2.1.2.2.1
def _iP:=_p.1.2.1.2.2.2.1
def _dq:=_p.1.2.1.2.2.2.2
def _cy:=_p.1.2.2.1.1.1
def _S (P:Type) [PartialOrder P] [Fintype P]
    (_e:P → P → Prop) (r t:ℕ) (st:_b7):Prop :=
  let prev := _k P _e r t
  let curL := _I P _e r t
  st.depth=t ∧
  st.s1=(if t=0 then 0 else (_d P 1 ∩ _aa P r).ncard) ∧
  st.s2=(if t≤1 then 0 else (_d P 2 ∩ _aa P r).ncard) ∧
  st.prevM=Nat.shiftLeft ((Nat.shiftLeft 1 curL.length) - 1) (prev.length - curL.length) ∧
  st.below=_c prev ∧
  st.outL=_D prev ∧
  st.incL=_u prev ∧
  _J st.below st.rps st.pds st.trs st.tds
    (fun i j => ∃ (hi:i < prev.length) (hj:j < prev.length),
      ¬ prev[i] ≤ prev[j] ∧ ¬ prev[j] ≤ prev[i])
noncomputable def _cU (P:Type) [PartialOrder P] [Fintype P]
  (_e:P → P → Prop) (r K:ℕ):List (List ℕ) :=
 (List.range K).map (fun t => (_I P _e r (t+1)).map (_i (_k P _e r t)))
def _fg:=_p.1.2.2.1.1.2.1
def _bJ:=_p.1.2.2.1.1.2.2
def _bn:=_p.1.2.2.1.2.1
def _er:=_p.1.2.2.1.2.2.1
def _eF:=_p.1.2.2.1.2.2.2
def _cO:=_p.1.2.2.2.1.1
def _g2:=_p.1.2.2.2.1.2.1
theorem _ht :
  ∀ {P:Type} [PartialOrder P] (_a:List P) (w:P),_i _a w < 2 ^ _a.length:=_p.1.2.2.2.1.2.2
theorem _aA :
  ∀ {P:Type} [Fintype P] (r:P → P → Prop) (S:Set P) (x:P),x ∈ _U r S ↔ x ∈ S:=_p.1.2.2.2.2.1.1
theorem _eG :
  ∀ {P:Type} [Fintype P] (r:P → P → Prop) (S:Set P),(_U r S).Nodup:=_p.1.2.2.2.2.1.2
theorem _m :
  ∀ {P:Type} [PartialOrder P] (_a:List P),(_c _a).length=_a.length:=_p.1.2.2.2.2.2.1
theorem _fh :
  ∀ {P:Type} [PartialOrder P] (_a:List P),(_D _a).length=_a.length:=_p.1.2.2.2.2.2.2
theorem _dD :
  ∀ {P:Type} [PartialOrder P] (_a:List P),(_u _a).length=_a.length:=_p.2.1.1.1.1.1
def _fD:=_p.2.1.1.1.1.2.2
theorem _aL :
  ∀ {P:Type} [PartialOrder P] (_a:List P)
  (w:P) (i:ℕ),
 (_i _a w).testBit i =
  (by classical exact decide (∃ hi : i < _a.length, _a[i] < w)) := _p.2.1.1.1.2.1
theorem _L :
  ∀ {P:Type} [PartialOrder P] (_a:List P)
  {j:ℕ} (hj:j < _a.length) (i:ℕ),
 (_b (_c _a) j).testBit i =
  (by classical exact decide (∃ hi : i < _a.length, _a[i] ≤ _a[j])) := _p.2.1.1.1.2.2.1
theorem _aQ :
  ∀ {P:Type} [PartialOrder P] (_a:List P)
  {i:ℕ} (hi:i < _a.length) (j:ℕ),
 (_b (_D _a) i).testBit j =
  (by classical exact decide (∃ hj : j < _a.length, _a[i] < _a[j])) := _p.2.1.1.1.2.2.2
theorem _ak :
  ∀ {P:Type} [Fintype P] (r:P → P → Prop) (S:Set P),(_U r S).length=S.ncard:=_p.2.1.1.2.1.1
theorem _ia :
  ∀ {P:Type} [Fintype P] (r:P → P → Prop) (S:Set P) (_fi:∀ a ∈ S, ∀ b ∈ S,a ≠ b → r a b∨r b a) (_ci:∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,r a b → r b c → r a c),(_U r S).Pairwise r:=_p.2.1.1.2.1.2.1
def _aJ:=_p.2.1.1.2.1.2.2
def _bc:=_p.2.1.1.2.2.1
def _aG:=_p.2.1.1.2.2.2.1
def _a7:=_p.2.1.1.2.2.2.2
theorem _ax :
  ∀ {P:Type} [PartialOrder P] [Fintype P]
  (_a:List P) (_ac:_a.Nodup) {i:ℕ} (hi:i < _a.length),
 _b (_u _a) i =
  ({z:P | z ∈ _a ∧ ¬ _a[i] ≤ z ∧ ¬ z ≤ _a[i]}:Set P).ncard:=_p.2.1.2.1.1.1
theorem _cs :
  ∀ {P:Type} [PartialOrder P] (v1 v2:List P) (hno_le:∀ a ∈ v1, ∀ b ∈ v2, ¬ b ≤ a),(_c (v1 ++ v2)).take v1.length=_c v1:=_p.2.1.2.1.1.2.1
theorem _hu :
  ∀ {P:Type} [PartialOrder P] (_a:List P) (_cf:_a.length=2) (_dG:∀ i (hi:i < 2) j (hj:j < 2),i ≠ j → ¬ _a[i]'(_cf ▸ hi) ≤ _a[j]'(_cf ▸ hj)),_c _a=[1,2]∧_D _a=[0,0]∧_u _a=[1,1]∧_J [1,2] [3] [3] [] [] (fun i j => ∃ (hi:i < _a.length) (hj:j < _a.length), ¬ _a[i] ≤ _a[j] ∧ ¬ _a[j] ≤ _a[i]):=_p.2.1.2.1.1.2.2
theorem _gz :
  ∀ {P:Type} [PartialOrder P] (_a:List P) (_cf:_a.length=3) (_dG:∀ i (hi:i < 3) j (hj:j < 3),i ≠ j → ¬ _a[i]'(_cf ▸ hi) ≤ _a[j]'(_cf ▸ hj)),_c _a=[1,2,4]∧_D _a=[0,0,0]∧_u _a=[2,2,2]∧_J [1,2,4] [3,5,6] [3,5,6] [7] [7] (fun i j => ∃ (hi:i < _a.length) (hj:j < _a.length), ¬ _a[i] ≤ _a[j] ∧ ¬ _a[j] ≤ _a[i]):=_p.2.1.2.1.2.1
private structure _A (n:ℕ) where
 val:Fin n
deriving DecidableEq
private noncomputable instance (n:ℕ):Fintype (_A n) :=
  Fintype.ofEquiv (Fin n)
    { toFun:=fun i => ⟨i⟩
      invFun:=fun i => i.val
      left_inv := by intro i; rfl
      right_inv := by intro i; cases i; rfl }
theorem _cj {P : Type} [PartialOrder P] [Fintype P] (_a : List P) (_ac : _a.Nodup) (_cF : ∀ s : Finset P, (s : Set P).Pairwise (fun a b => ¬ a ≤ b) → s.card ≤ 3) (rps pds trs tds : List ℕ) (_ce : _J (_c _a) rps pds trs tds (fun i j => ∃ (hi : i < _a.length) (hj : j < _a.length), ¬ _a[i] ≤ _a[j] ∧ ¬ _a[j] ≤ _a[i])) (M : ℕ) (hM_lt : M < 2 ^ _a.length) (hM_down : ∀ j (hj : j < _a.length), M.testBit j = true → ∀ i (hi : i < _a.length), _a[i] ≤ _a[j] → M.testBit i = true) : M ∈ 0 :: _au (_c _a) pds tds := by
  classical
  have _jL (a b k:ℕ) :
      (Nat.lor a b).testBit k = (a.testBit k || b.testBit k) := by
    first
    | solve | simp
    | solve | simp [Nat.testBit_lor]
    | solve | simp [Nat.lor,Nat.testBit_or]
    | exact Nat.testBit_lor a b k
  have _bi (a:Fin _a.length) (k:ℕ) :
      (_b (_c _a) a.val).testBit k =
        decide (∃ hk:k < _a.length,_a[k] ≤ _a[a.val]) :=
    _L _a a.isLt k
  have hbits (u v:ℕ)
      (h : ∀ k, u.testBit k = true ↔ v.testBit k = true) : u = v := by
    apply Nat.eq_of_testBit_eq
    intro k
    have hk:=h k
    cases hu:u.testBit k <;> cases hv:v.testBit k <;> simp_all
  have hhigh (k : ℕ) (hk : _a.length ≤ k) : M.testBit k = false := by
    have hpow : 2 ^ _a.length ≤ 2 ^ k := by
      gcongr <;> omega
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hM_lt hpow)
  rw [(_bS (_c _a) pds tds).2.2]
  by_cases hM:M=0
  · exact Or.inl hM
  · right
    have hsome : ∃ k < _a.length, M.testBit k = true := by
      by_contra hn
      have hz : M = 0 := by
        apply Nat.eq_of_testBit_eq
        intro k
        by_cases hk:k < _a.length
        · have hf : M.testBit k = false := by
            cases hb:M.testBit k with
            | false => rfl
            | true => exact False.elim (hn ⟨k,hk,hb⟩)
          simp [hf]
        · simpa using hhigh k (by omega)
      exact hM hz
    have hidxinj :
        Function.Injective (fun i : _A _a.length => i.val.val) := by
      intro x y h
      cases x with
      | mk x =>
        cases y with
        | mk y =>
          have hxy:x=y:=Fin.ext h
          subst y
          rfl
    have hinj :
        Function.Injective (fun i : _A _a.length => _a[i.val.val]) := by
      intro i j hij
      apply hidxinj
      exact _ac.getElem_inj_iff.mp hij
    letI:PartialOrder (_A _a.length) :=
      PartialOrder.lift
        (fun i:_A _a.length => _a[i.val.val]) hinj
    let emb : _A _a.length ↪ P :=
      ⟨fun i => _a[i.val.val],hinj⟩
    have _kN:∀ s:Finset (_A _a.length),
        (s:Set (_A _a.length)).Pairwise (fun a b => ¬ a ≤ b) →
          s.card ≤ 3 := by
      intro s hs
      have ht:((s.map emb:Finset P):Set P).Pairwise
          (fun a b => ¬ a ≤ b) := by
        intro x hx y hy hxy
        obtain ⟨a,ha,rfl⟩:=Finset.mem_map.mp hx
        obtain ⟨b,hb,rfl⟩:=Finset.mem_map.mp hy
        have hab:=hs ha hb (fun h => hxy (congrArg emb h))
        change ¬ _a[a.val.val] ≤ _a[b.val.val] at hab
        exact hab
      simpa using _cF (s.map emb) ht
    let D : Finset (_A _a.length) :=
      Finset.univ.filter (fun x => M.testBit x.val.val=true)
    have hDne : D.Nonempty := by
      obtain ⟨k,hk,hb⟩:=hsome
      exact ⟨⟨⟨k, hk⟩⟩, by simp [D, hb]⟩
    have hDdown :
        ∀ x ∈ D, ∀ y : _A _a.length, y ≤ x → y ∈ D := by
      intro x hx y hyx
      have hxbit : M.testBit x.val.val = true := by simpa [D] using hx
      have hybit:=hM_down x.val.val x.val.isLt hxbit
        y.val.val y.val.isLt hyx
      simpa [D] using hybit
    let A : Finset (_A _a.length) :=
      D.filter (fun a => ∀ b ∈ D, ¬ a < b)
    have hgen:=OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z19
      (_A _a.length) _kN D hDne hDdown
    change (A:Set (_A _a.length)).Pairwise
        (fun a b => ¬ a ≤ b) ∧
      (1 ≤ A.card∧A.card≤3) ∧
      D=A.biUnion (fun a => Finset.univ.filter (fun x => x ≤ a)) at hgen
    rcases hgen with ⟨_dG,_gf,hDeq⟩
    have _dB (k:ℕ) (hk:k < _a.length) :
        M.testBit k=true ↔
          ∃ a ∈ A, _a[k] ≤ _a[a.val.val] := by
      have hh:=congrArg
        (fun s:Finset (_A _a.length) =>
          (⟨⟨k,hk⟩⟩:_A _a.length) ∈ s) hDeq
      have hh' : M.testBit k=true ↔
          ∃ a ∈ A, (⟨⟨k, hk⟩⟩ : _A _a.length) ≤ a := by
        simpa [D] using hh
      change M.testBit k=true ↔
        ∃ a ∈ A,_a[k] ≤ _a[a.val.val] at hh'
      exact hh'
    have hinc (a b:_A _a.length) (ha:a ∈ A) (hb:b ∈ A)
        (hab:a ≠ b) :
        ¬ _a[a.val.val] ≤ _a[b.val.val] ∧
          ¬ _a[b.val.val] ≤ _a[a.val.val] := by
      exact ⟨_dG ha hb hab,_dG hb ha (Ne.symm hab)⟩
    rcases _ce with ⟨_cf,hpairs,hpairs_complete,htriples,
      htriple_down,htriples_complete⟩
    have hone (a:_A _a.length) (heq:A={a}) :
        M ∈ _c _a := by
      have hm : M = _b (_c _a) a.val.val := by
        apply hbits
        intro k
        by_cases hk:k < _a.length
        · simp [_bi,_dB k hk,heq,hk]
        · have hf := hhigh k (by omega)
          simp [_bi,hk,hf]
      rw [hm, _av _ _ (by simpa [_m] using a.val.isLt)]
      exact List.getElem_mem (by simpa [_m] using a.val.isLt)
    have htwo (b a:_A _a.length) (hba:b.val.val < a.val.val)
        (heq : A = {b, a}) : M ∈ pds := by
      have hb : b ∈ A := by simp [heq]
      have ha : a ∈ A := by simp [heq]
      have hne : b ≠ a := by
        intro h
        have hh:=congrArg (fun x:_A _a.length => x.val.val) h
        omega
      have hi:=hinc b a hb ha hne
      have hm:M=Nat.lor (_b (_c _a) b.val.val)
          (_b (_c _a) a.val.val) := by
        apply hbits
        intro k
        by_cases hk:k < _a.length
        · simp [_jL,_bi,_dB k hk,heq,hk]
        · have hf := hhigh k (by omega)
          simp [_jL,_bi,hk,hf]
      obtain ⟨idx,_gg,_,hp⟩ :=
        hpairs_complete b.val.val a.val.val hba
          (by simpa [_m] using a.val.isLt)
          ⟨b.val.isLt,a.val.isLt,hi⟩
      have hidx' : idx < pds.length := by omega
      rw [hm, ← hp,_av pds idx hidx']
      exact List.getElem_mem hidx'
    have hthree (c b a:_A _a.length)
        (hcb:c.val.val < b.val.val) (hba:b.val.val < a.val.val)
        (heq : A = {c, b, a}) : M ∈ tds := by
      have hc : c ∈ A := by simp [heq]
      have hb : b ∈ A := by simp [heq]
      have ha : a ∈ A := by simp [heq]
      have hcbne : c ≠ b := by
        intro h
        have hh:=congrArg (fun x:_A _a.length => x.val.val) h
        omega
      have hcane : c ≠ a := by
        intro h
        have hh:=congrArg (fun x:_A _a.length => x.val.val) h
        omega
      have hbane : b ≠ a := by
        intro h
        have hh:=congrArg (fun x:_A _a.length => x.val.val) h
        omega
      have hicb:=hinc c b hc hb hcbne
      have hica:=hinc c a hc ha hcane
      have hiba:=hinc b a hb ha hbane
      have hm:M=Nat.lor
          (Nat.lor (_b (_c _a) c.val.val)
            (_b (_c _a) b.val.val))
          (_b (_c _a) a.val.val) := by
        apply hbits
        intro k
        by_cases hk:k < _a.length
        · simp [_jL,_bi,_dB k hk,heq,hk,or_assoc]
        · have hf := hhigh k (by omega)
          simp [_jL,_bi,hk,hf]
      have ht:=(htriples_complete c.val.val b.val.val a.val.val hcb hba
        (by simpa [_m] using a.val.isLt)
        ⟨c.val.isLt,b.val.isLt,hicb⟩
        ⟨c.val.isLt,a.val.isLt,hica⟩
        ⟨b.val.isLt,a.val.isLt,hiba⟩).2
      rw [hm]
      exact ht
    have _jj : A.card = 1 ∨ A.card = 2 ∨ A.card = 3 := by omega
    rcases _jj with h1 | h2 | h3
    · obtain ⟨a,ha⟩:=Finset.card_eq_one.mp h1
      exact List.mem_append.mpr (Or.inl
        (List.mem_append.mpr (Or.inl (hone a ha))))
    · obtain ⟨a,b,hab,heq⟩:=Finset.card_eq_two.mp h2
      have hab' : a.val.val ≠ b.val.val:=fun h => hab (hidxinj h)
      rcases lt_or_gt_of_ne hab' with hlt | hgt
      · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
          (htwo a b hlt heq))))
      · have heq' : A = {b, a} := by
          ext x
          simp [heq,or_comm]
        exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
          (htwo b a hgt heq'))))
    · obtain ⟨a,b,c,hab,hac,hbc,heq⟩:=Finset.card_eq_three.mp h3
      have hab' : a.val.val ≠ b.val.val:=fun h => hab (hidxinj h)
      have hac' : a.val.val ≠ c.val.val:=fun h => hac (hidxinj h)
      have hbc' : b.val.val ≠ c.val.val:=fun h => hbc (hidxinj h)
      rcases lt_or_gt_of_ne hab' with hab' | hab' <;>
        rcases lt_or_gt_of_ne hac' with hac' | hac' <;>
        rcases lt_or_gt_of_ne hbc' with hbc' | hbc'
      all_goals
        apply List.mem_append.mpr
        right
        first
        | exact hthree a b c (by omega) (by omega) (by
            ext x
            simp [heq,or_comm,or_left_comm,or_assoc])
        | exact hthree a c b (by omega) (by omega) (by
            ext x
            simp [heq,or_comm,or_left_comm,or_assoc])
        | exact hthree b a c (by omega) (by omega) (by
            ext x
            simp [heq,or_comm,or_left_comm,or_assoc])
        | exact hthree b c a (by omega) (by omega) (by
            ext x
            simp [heq,or_comm,or_left_comm,or_assoc])
        | exact hthree c a b (by omega) (by omega) (by
            ext x
            simp [heq,or_comm,or_left_comm,or_assoc])
        | exact hthree c b a (by omega) (by omega) (by
            ext x
            simp [heq,or_comm,or_left_comm,or_assoc])
        | omega
theorem _ee (P:Type) [PartialOrder P] [Fintype P]
    (_cF:∀ s:Finset P,(s:Set P).Pairwise (fun a b => ¬ a ≤ b) → s.card≤3)
    (_e:P → P → Prop) (r _g:ℕ)
    (_kv:_g≤(_f P _e r).length)
    (_iz:∀ i (hi:i < (_f P _e r).length),
      (_f P _e r)[i] ∈ _bp P r ↔ i < _g)
    (rps pds trs tds:List ℕ)
    (_ce:_J (_c (_f P _e r)) rps pds trs tds
      (fun i j => ∃ (hi:i < (_f P _e r).length)
        (hj:j < (_f P _e r).length),
        ¬ (_f P _e r)[i]≤(_f P _e r)[j] ∧
        ¬ (_f P _e r)[j]≤(_f P _e r)[i])) :
    let _a := _f P _e r
    let _o := (Nat.shiftLeft 1 _g) - 1
    let BCols_masks : Finset ℕ :=
      ((0 :: _au (_c _a) pds tds).toFinset).filter
        (fun M => Nat.land M _o=_o)
    ∃ α_w:ℕ → ℕ,
      _bl P [] = ∑ M ∈ BCols_masks, α_w M * _fa _a M ∧
      ∀ u (hu:u < _a.length), ∀ v (hv:v < _a.length),
        u ≠ v → (u < _g∨v < _g) →
        _bl P [(_a[u],_a[v])] =
          ∑ M ∈ BCols_masks, α_w M * _fb _a u v M := by
  classical
  let _a := _f P _e r
  let H : Finset P := (_aa P r).toFinset
  let B : Finset P := (_bp P r).toFinset
  let _a2 : Finset (Finset P) :=
    H.powerset.filter
      (fun S => B ⊆ S ∧ ∀ x ∈ S, ∀ z ∈ H,z ≤ x → z ∈ S)
  let _o := Nat.shiftLeft 1 _g - 1
  let masks : Finset ℕ :=
    ((0 :: _au (_c _a) pds tds).toFinset).filter
      (fun M => Nat.land M _o=_o)
  have hBH : B ⊆ H := by
    intro x hx
    have hxB : x ∈ _bp P r := by simpa [B] using hx
    have hxH:=_bn P r hxB
    simpa [H] using hxH
  have hHdown : ∀ x ∈ H, ∀ z : P, z ≤ x → z ∈ H := by
    intro x hx z hzx
    have hxH : x ∈ _aa P r := by simpa [H] using hx
    simpa [H] using _bJ P r x hxH z hzx
  have hBdown : ∀ x ∈ B, ∀ z ∈ H, z ≤ x → z ∈ B := by
    intro x hx z _ hzx
    have hxB : x ∈ _bp P r := by simpa [B] using hx
    simpa [B] using _fg P r x hxB z hzx
  have hBout : ∀ x ∈ B, ∀ z : P, z ∉ H → x < z := by
    intro x hx z hz
    have hxB : x ∈ _bp P r := by simpa [B] using hx
    have hzH : z ∉ _aa P r := by simpa [H] using hz
    exact _er P r x hxB z hzH
  obtain ⟨α,hE,hC⟩ :=
    _ed P H B hBH hHdown hBdown hBout
  have hcol (S:Finset P) (hS:S ∈ _a2) :
      S ⊆ H ∧ B ⊆ S ∧ ∀ x ∈ S, ∀ z ∈ H, z ≤ x → z ∈ S := by
    simpa only [_a2,Finset.mem_filter,Finset.mem_powerset] using hS
  let enc : Finset P → ℕ := fun S =>
    ∑ i ∈ (Finset.range _a.length).filter
      (fun i => ∃ hi:i < _a.length,_a[i] ∈ S),2 ^ i
  have hencbit (S:Finset P) (i:ℕ) :
      (enc S).testBit i = decide (∃ hi : i < _a.length, _a[i] ∈ S) := by
    dsimp [enc]
    rw [OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z35]
    by_cases hi:i < _a.length <;> simp [hi]
  have hgeom (n : ℕ) : (∑ i ∈ Finset.range n, 2 ^ i) = 2 ^ n - 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,ih,pow_succ]
      have hp : 0 < 2 ^ n := pow_pos (by omega) _
      omega
  have henclt (S : Finset P) : enc S < 2 ^ _a.length := by
    have hle :
        enc S ≤ ∑ i ∈ Finset.range _a.length, 2 ^ i := by
      dsimp [enc]
      apply Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _)
      intro i hi hni
      exact Nat.zero_le _
    rw [hgeom] at hle
    have hp : 0 < 2 ^ _a.length := pow_pos (by omega) _
    omega
  have _bU (S:Finset P) (hS:S ∈ _a2) :
      _cq _a (enc S) = S := by
    ext x
    constructor
    · intro hx
      simp only [_cq,Finset.mem_biUnion,Finset.mem_filter,
        Finset.mem_range] at hx
      obtain ⟨i,⟨hi,hb⟩,hx⟩:=hx
      have heq : _a[i] = x := (by simpa [hi] using hx : x = _a[i]).symm
      have hm : ∃ hj : i < _a.length, _a[i] ∈ S := by
        simpa [hencbit] using hb
      simpa [heq] using hm.choose_spec
    · intro hx
      have hxH:x ∈ H:=(hcol S hS).1 hx
      have hxverts : x ∈ _a := by
        apply (_aG P _e r x).2
        simpa [H] using hxH
      obtain ⟨i,hi,heq⟩:=List.mem_iff_getElem.mp hxverts
      simp only [_cq,Finset.mem_biUnion,Finset.mem_filter,
        Finset.mem_range]
      refine ⟨i,⟨hi, ?_⟩, ?_⟩
      · have hm:∃ hj:i < _a.length,_a[i] ∈ S :=
          ⟨hi, by simpa [heq] using hx⟩
        simpa [hencbit] using hm
      · simpa [hi] using heq.symm
  have hbr :
      _o = ∑ i ∈ (Finset.range _g).filter (fun _ => True), 2 ^ i := by
    simp only [Finset.filter_true]
    dsimp [_o]
    rw [Nat.shiftLeft_eq]
    simpa using (hgeom _g).symm
  have hbrbit (i : ℕ) : _o.testBit i = decide (i < _g) := by
    rw [hbr,OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z35]
    simp
  have hencmem (S : Finset P) (hS : S ∈ _a2) : enc S ∈ masks := by
    have hdown :
        ∀ j (hj:j < _a.length),(enc S).testBit j=true →
          ∀ i (hi:i < _a.length),_a[i] ≤ _a[j] →
            (enc S).testBit i = true := by
      intro j hj hjbit i hi hij
      have hjS : _a[j] ∈ S := by
        have ht : ∃ hk : j < _a.length, _a[j] ∈ S := by
          simpa [hencbit] using hjbit
        exact ht.choose_spec
      have hiH : _a[i] ∈ H := by
        have hm:_a[i] ∈ _a:=List.getElem_mem hi
        have hh:=(_aG P _e r _a[i]).1 hm
        simpa [H] using hh
      have hiS:_a[i] ∈ S:=(hcol S hS).2.2 _ hjS _ hiH hij
      have ht:∃ hk:i < _a.length,_a[i] ∈ S:=⟨hi,hiS⟩
      simpa [hencbit] using ht
    have hnode:enc S ∈ 0 :: _au (_c _a) pds tds :=
      _cj _a (_a7 P _e r)
        _cF rps pds trs tds _ce (enc S) (henclt S) hdown
    have hland : Nat.land (enc S) _o = _o := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi:i < _g
      · have hiv:i < _a.length:=lt_of_lt_of_le hi _kv
        have hiB : _a[i] ∈ B := by
          have hh:=(_iz i hiv).2 hi
          simpa [B] using hh
        have hiS:_a[i] ∈ S:=(hcol S hS).2.1 hiB
        have ht:∃ hk:i < _a.length,_a[i] ∈ S:=⟨hiv,hiS⟩
        have _d5 : (enc S).testBit i = true := by
          simpa [hencbit] using ht
        simp [Nat.testBit_land,hbrbit,hi,_d5]
      · simp [Nat.testBit_land,hbrbit,hi]
    change enc S ∈
      ((0 :: _au (_c _a) pds tds).toFinset).filter
        (fun M => Nat.land M _o=_o)
    apply Finset.mem_filter.mpr
    refine ⟨?_,hland⟩
    simpa only [List.mem_toFinset] using hnode
  have hencinj :
      ∀ S ∈ _a2, ∀ T ∈ _a2, enc S = enc T → S = T := by
    intro S hS T hT h
    calc
      S=_cq _a (enc S):=(_bU S hS).symm
      _=_cq _a (enc T):=congrArg (_cq _a) h
      _=T:=_bU T hT
  let imgs := _a2.image enc
  let αw : ℕ → ℕ := fun M =>
    if M ∈ imgs then α (_cq _a M) else 0
  have himgsub : imgs ⊆ masks := by
    intro M hM
    obtain ⟨S,hS,rfl⟩:=Finset.mem_image.mp hM
    exact hencmem S hS
  have hsum (g:ℕ → ℕ) :
      (∑ M ∈ masks, αw M * g M) =
        ∑ S ∈ _a2, α S * g (enc S) := by
    calc
      (∑ M ∈ masks, αw M * g M) =
          ∑ M ∈ imgs, αw M * g M := by
        symm
        apply Finset.sum_subset himgsub
        intro M hM hn
        simp [αw,hn]
      _ = ∑ S ∈ _a2, αw (enc S) * g (enc S) := by
        rw [Finset.sum_image]
        intro S hS T hT h
        exact hencinj S hS T hT h
      _ = ∑ S ∈ _a2, α S * g (enc S) := by
        apply Finset.sum_congr rfl
        intro S hS
        have hm:enc S ∈ imgs:=Finset.mem_image_of_mem enc hS
        simp [αw,hm,_bU S hS]
  refine ⟨αw, ?_, ?_⟩
  · change _bl P [] = ∑ M ∈ masks, αw M * _fa _a M
    calc
      _bl P [] = ∑ S ∈ _a2, α S * W P S:=hE
      _ = ∑ S ∈ _a2, α S * _fa _a (enc S) := by
        apply Finset.sum_congr rfl
        intro S hS
        simp [_fa,_bU S hS]
      _ = ∑ M ∈ masks, αw M * _fa _a M:=(hsum _).symm
  · intro u hu v hv huv hb
    have huH : _a[u] ∈ H := by
      have hm:_a[u] ∈ _a:=List.getElem_mem hu
      have hh:=(_aG P _e r _a[u]).1 hm
      simpa [H] using hh
    have hvH : _a[v] ∈ H := by
      have hm:_a[v] ∈ _a:=List.getElem_mem hv
      have hh:=(_aG P _e r _a[v]).1 hm
      simpa [H] using hh
    have huv' : _a[u] ≠ _a[v] := by
      intro heq
      apply huv
      have hn:_a.Nodup:=_a7 P _e r
      first
      | exact (List.Nodup.getElem_inj_iff hn).mp heq
      | exact (List.Nodup.getElem_inj_iff hn hu hv).mp heq
      | exact hn.getElem_inj heq
      | exact (List.getElem_inj_iff hn).mp heq
      | aesop
    have hb' : _a[u] ∈ B ∨ _a[v] ∈ B := by
      rcases hb with h | h
      · left
        have hh:=(_iz u hu).2 h
        simpa [B] using hh
      · right
        have hh:=(_iz v hv).2 h
        simpa [B] using hh
    change _bl P [(_a[u],_a[v])] =
      ∑ M ∈ masks, αw M * _fb _a u v M
    calc
      _bl P [(_a[u],_a[v])] =
          ∑ S ∈ _a2, α S * F P _a[u] _a[v] S :=
        hC _a[u] huH _a[v] hvH huv' hb'
      _ = ∑ S ∈ _a2, α S * _fb _a u v (enc S) := by
        apply Finset.sum_congr rfl
        intro S hS
        have hu' : u < _a.length:=hu
        have hv' : v < _a.length:=hv
        simp only [_fb,dif_pos hu',dif_pos hv',_bU S hS]
      _ = ∑ M ∈ masks, αw M * _fb _a u v M:=(hsum _).symm
theorem _fj :
  ∀ {P:Type} [PartialOrder P]
  (_a:List P) (S:Set P) [DecidablePred (· ∈ S)]
  (hdown:∀ w ∈ S, ∀ z:P,z ≤ w → z ∈ S),
 let keep := (List.range _a.length).filter
  (fun i => if hi:i < _a.length then decide (_a[i] ∈ S) else false)
 keep.Pairwise (· < ·) ∧
 (∀ w ∈ S, ∀ b,(_i _a w).testBit b=true → b ∈ keep) ∧
 (∀ w ∈ S,_bu (_i _a w) 0 keep 0 =
  _i (_a.filter (fun x => decide (x ∈ S))) w):=_p.2.1.2.1.2.2.1
def _d6:=_p.2.1.2.1.2.2.2
def _ab:=_p.2.1.2.2.1.1
def _bd:=_p.2.1.2.2.1.2.1
def _gA:=_p.2.1.2.2.1.2.2
def _ib:=_p.2.1.2.2.2.1.1
def _ic:=_p.2.1.2.2.2.1.2
def _id:=_p.2.1.2.2.2.2.1
def _ie:=_p.2.1.2.2.2.2.2
def _iA:=_p.2.2.1.1.1.1
theorem _gU :
    ∀ {P:Type} (_a:List P) (_e:P → P → Prop) (_g:ℕ)
    (_ac:_a.Nodup) (_kv:_g ≤ _a.length)
    (_hv:∀ x:P, ¬ _e x x)
    (_fi:∀ x y:P,x ≠ y → _e x y∨_e y x)
    (_ci:∀ x y z:P,_e x y → _e y z → _e x z),
  let perm := _e8 _a _e _g
  perm.length=_g ∧
  perm.Nodup ∧
  (∀ v ∈ perm,v < _g) ∧
  (∀ u (hu:u < _g) v (hv:v < _g),
    _w u v perm=true ↔
      _e (_a[u]'(Nat.lt_of_lt_of_le hu _kv))
           (_a[v]'(Nat.lt_of_lt_of_le hv _kv))):=_p.2.2.1.1.1.2.1
def _co:=_p.2.2.1.1.1.2.2
theorem _es :
  ∀ {P:Type} [PartialOrder P] [Fintype P] (_a:List P) (_ac:_a.Nodup) (rps pds trs tds:List ℕ) (_ce:_J (_c _a) rps pds trs tds (fun i j => ∃ (hi:i < _a.length) (hj:j < _a.length), ¬ _a[i] ≤ _a[j] ∧ ¬ _a[j] ≤ _a[i])) (u v:ℕ) (hu:u < _a.length) (hv:v < _a.length) (huv:u ≠ v),_fb _a u v 0=0 ∧ ∀ D ∈ _au (_c _a) pds tds,_fb _a u v D = ∑ z ∈ (Finset.range _a.length).filter (fun z => D.testBit z=true∧Nat.land D (_b (_D _a) z)=0),(_fb _a u v (Nat.xor D (Nat.shiftLeft 1 z))+if z=u∧D.testBit v=false then _fa _a (Nat.xor D (Nat.shiftLeft 1 z)) else 0):=_p.2.2.1.1.2.1
theorem _aP :
  ∀ {P:Type} [PartialOrder P] [Fintype P]
  (_a:List P) (_ac:_a.Nodup) (_b8:_a.length≤16)
  (m:ℕ) (q:P → Prop)
  (_d5:∀ k,m.testBit k=true ↔ ∃ hk:k < _a.length,q _a[k]),
 _y m=({a:P | a ∈ _a∧q a}:Set P).ncard ∧
 (m=0 ↔ ({a:P | a ∈ _a∧q a}:Set P) = ∅) ∧
 (_G (_c _a) m=true ↔
  ∀ a ∈ ({x:P | x ∈ _a∧q x}:Set P),
   ∀ b ∈ ({x:P | x ∈ _a∧q x}:Set P),a ≤ b∨b ≤ a):=_p.2.2.1.1.2.2.1
def _fW:=_p.2.2.1.1.2.2.2
theorem _dM :
  ∀ {P:Type} [PartialOrder P]
  (hno_bit:∀ (n full:Nat) (_j below outL rps pds trs tds:List Nat),
   outL.length=n → ∀ i j,i < n+_j.length →
   (_b (_Y n full 0 _j below outL rps pds trs tds).2.1 i).testBit j =
    if i < n then
     ((_b outL i).testBit j ||
      decide (n ≤ j∧j < n+_j.length∧(_b _j (j - n)).testBit i=true))
    else false)
  (prev nxt:List P)
  (_jk:∀ u ∈ prev, ∀ w ∈ nxt, ¬ w ≤ u)
  (_e9:∀ i (hi:i < nxt.length) j (hj:j < nxt.length),i ≠ j → ¬ nxt[i] ≤ nxt[j])
  (rps pds trs tds:List ℕ),
 let n := prev.length
 let full := (Nat.shiftLeft 1 n) - 1
 let _j := nxt.map (_i prev)
 let res := _Y n full 0 _j (_c prev) (_D prev) rps pds trs tds
 res.1=_c (prev ++ nxt) ∧
 res.2.1=_D (prev ++ nxt):=_p.2.2.1.2.1.1
theorem _hS :
  ∀ {P:Type} [PartialOrder P] [Fintype P]
  (prev nxt:List P)
  (_ac:(prev ++ nxt).Nodup)
  (_jk:∀ u ∈ prev, ∀ w ∈ nxt, ¬ w ≤ u)
  (_cP:∀ x:P,({y:P | ¬ x ≤ y ∧ ¬ y ≤ x}:Set P).ncard≤6),
 let n := prev.length
 let full := (Nat.shiftLeft 1 n) - 1
 let _j := nxt.map (_i prev)
 _j.foldl (fun acc m =>
  match acc with
  | none => none
  | some il => _a5 (Nat.xor full m) il) (some (_u prev)) =
  some ((_u (prev ++ nxt)).take n):=_p.2.2.1.2.1.2.1
def _cQ:=_p.2.2.1.2.1.2.2
def _c4:=_p.2.2.1.2.2.1
def _eX:=_p.2.2.1.2.2.2.1
theorem _et :
  ∀ {P:Type} [PartialOrder P] [Fintype P]
  (prev nxt:List P)
  (_ac:(prev ++ nxt).Nodup)
  (hprev_le16:prev.length≤16)
  (_jk:∀ u ∈ prev, ∀ w ∈ nxt, ¬ w ≤ u)
  (_e9:∀ i (hi:i < nxt.length) j (hj:j < nxt.length),
   i ≠ j → ¬ nxt[i] ≤ nxt[j]),
 let n := prev.length
 let full := (Nat.shiftLeft 1 n) - 1
 let _j := nxt.map (_i prev)
 (_u (prev ++ nxt)).take n ++
  _j.map (fun m => _y (Nat.xor full m)+(nxt.length - 1)) =
  _u (prev ++ nxt):=_p.2.2.1.2.2.2.2
def _cL:=_p.2.2.2.1.1.1
theorem _eY :
  ∀ {P:Type} [PartialOrder P] (prev done:List P) (w:P) (_fk:∀ u ∈ prev, ¬ w ≤ u) (hd:∀ u ∈ done, ¬ u ≤ w ∧ ¬ w ≤ u),_c (prev ++ done) ++ [Nat.lor (_i prev w) (Nat.shiftLeft 1 (prev.length+done.length))]=_c (prev ++ (done ++ [w])):=_p.2.2.2.1.1.2.1
theorem _hw :
  ∀ {P:Type} [PartialOrder P]
  (prev done:List P) (w:P)
  (_fk:∀ u ∈ prev, ¬ w ≤ u)
  (hd:∀ u ∈ done, ¬ u ≤ w ∧ ¬ w ≤ u)
  (a:ℕ) (ha:a < prev.length+done.length),
 let n := prev.length
 let r := done.length
 let full := (Nat.shiftLeft 1 n) - 1
 let m := _i prev w
 let im := Nat.lor (Nat.xor full m) (Nat.shiftLeft ((Nat.shiftLeft 1 r) - 1) n)
 im.testBit a=true ↔
  ¬ (prev ++ (done ++ [w]))[a]'(by simp; omega) ≤ w ∧
  ¬ w ≤ (prev ++ (done ++ [w]))[a]'(by simp; omega) := _p.2.2.2.1.1.2.2
theorem _dS :
    ∀ {P:Type} [PartialOrder P]
    (hsnoc:∀ (prev done:List P) (w:P),
      (∀ u ∈ prev, ¬ w ≤ u) → (∀ u ∈ done, ¬ u ≤ w ∧ ¬ w ≤ u) →
      _c (prev ++ done) ++
        [Nat.lor (_i prev w) (Nat.shiftLeft 1 (prev.length+done.length))] =
        _c (prev ++ (done ++ [w])))
    (him_bit:∀ (prev done:List P) (w:P),
      (∀ u ∈ prev, ¬ w ≤ u) → (∀ u ∈ done, ¬ u ≤ w ∧ ¬ w ≤ u) →
      ∀ (a:ℕ) (ha:a < prev.length+done.length),
        (Nat.lor (Nat.xor ((Nat.shiftLeft 1 prev.length) - 1) (_i prev w))
          (Nat.shiftLeft ((Nat.shiftLeft 1 done.length) - 1) prev.length)).testBit a=true ↔
          ¬ (prev ++ (done ++ [w]))[a]'(by simp; omega) ≤ w ∧
          ¬ w ≤ (prev ++ (done ++ [w]))[a]'(by simp; omega))
    (_fS:∀ (nb rps pds trs tds:List Nat) (mv im:Nat) (_dA:Nat → Nat → Prop),
      _J nb rps pds trs tds _dA →
      (∀ a < nb.length,im.testBit a=true ↔ _dA a nb.length) →
      let res := _M (Nat.shiftLeft 1 nb.length) mv im 0 nb rps pds trs tds
      _J (nb ++ [mv]) res.1 res.2.1 res.2.2.1 res.2.2.2 _dA)
    (prev nxt:List P)
    (_jk:∀ u ∈ prev, ∀ w ∈ nxt, ¬ w ≤ u)
    (_e9:∀ i (hi:i < nxt.length) j (hj:j < nxt.length),i ≠ j → ¬ nxt[i] ≤ nxt[j])
    (rps pds trs tds:List ℕ)
    (_ce:_J (_c prev) rps pds trs tds
      (fun i j => ∃ (hi:i < prev.length) (hj:j < prev.length),
        ¬ prev[i] ≤ prev[j] ∧ ¬ prev[j] ≤ prev[i])),
  let n := prev.length
  let full := (Nat.shiftLeft 1 n) - 1
  let _j := nxt.map (_i prev)
  let res := _Y n full 0 _j (_c prev) (_D prev) rps pds trs tds
  _J (_c (prev ++ nxt)) res.2.2.1 res.2.2.2.1 res.2.2.2.2.1 res.2.2.2.2.2
    (fun i j => ∃ (hi:i < (prev ++ nxt).length) (hj:j < (prev ++ nxt).length),
      ¬ (prev ++ nxt)[i]≤(prev ++ nxt)[j] ∧ ¬ (prev ++ nxt)[j]≤(prev ++ nxt)[i]):=_p.2.2.2.1.2.1
def _dN:=_p.2.2.2.1.2.2.1
def _cE:=_p.2.2.2.1.2.2.2
theorem _eH {P : Type} [PartialOrder P] [Fintype P] (_a : List P) (_ac : _a.Nodup) (_cF : ∀ s : Finset P, (s : Set P).Pairwise (fun a b => ¬ a ≤ b) → s.card ≤ 3) (rps pds trs tds : List ℕ) (_ce : _J (_c _a) rps pds trs tds (fun i j => ∃ (hi : i < _a.length) (hj : j < _a.length), ¬ _a[i] ≤ _a[j] ∧ ¬ _a[j] ≤ _a[i])) (D : ℕ) (hD : D ∈ _au (_c _a) pds tds) : (∃ z0 < _a.length, D.testBit z0 = true) ∧ (∀ z < _a.length, D.testBit z = true → Nat.land D (_b (_D _a) z) = 0 → Nat.xor D (Nat.shiftLeft 1 z) = 0 ∨ Nat.xor D (Nat.shiftLeft 1 z) ∈ _au (_c _a) pds tds) := by
  classical
  let Good : ℕ → Prop := fun m =>
    (∀ k,m.testBit k=true → k < _a.length) ∧
    (∀ j (hj:j < _a.length),m.testBit j=true →
      ∀ i (hi:i < _a.length),_a[i] ≤ _a[j] → m.testBit i=true)
  have _bi : ∀ b ∈ _c _a, Good b := by
    intro b hb
    obtain ⟨j,hj,hbj⟩:=List.mem_iff_getElem.mp hb
    have hj' : j < _a.length := by
      simpa [_m] using hj
    have hbits (k:ℕ) :
        b.testBit k =
          decide (∃ hk : k < _a.length, _a[k] ≤ _a[j]) := by
      rw [← hbj, ← _av _ _ hj,
        _L _a hj']
    constructor
    · intro k hk
      have he:∃ hk:k < _a.length,_a[k] ≤ _a[j] :=
        of_decide_eq_true (hbits k |>.symm.trans hk)
      exact he.choose
    · intro k hk _d5 i hi hik
      have he:∃ hk:k < _a.length,_a[k] ≤ _a[j] :=
        of_decide_eq_true (hbits k |>.symm.trans _d5)
      rw [hbits i]
      exact decide_eq_true ⟨hi,le_trans hik he.choose_spec⟩
  have hor : ∀ a b, Good a → Good b → Good (Nat.lor a b) := by
    intro a b ha hb
    constructor
    · intro k hk
      change (a ||| b).testBit k=true at hk
      simp only [Nat.testBit_or,Bool.or_eq_true] at hk
      rcases hk with hk | hk
      · exact ha.1 k hk
      · exact hb.1 k hk
    · intro j hj hjbit i hi hij
      change (a ||| b).testBit j=true at hjbit
      change (a ||| b).testBit i=true
      simp only [Nat.testBit_or,Bool.or_eq_true] at hjbit ⊢
      rcases hjbit with hjbit | hjbit
      · exact Or.inl (ha.2 j hj hjbit i hi hij)
      · exact Or.inr (hb.2 j hj hjbit i hi hij)
  have hgoodD : Good D := by
    have _bm : D ∈ _c _a ++ pds ++ tds := by
      have hm:D ∈ 0 :: _au (_c _a) pds tds :=
        List.mem_cons_of_mem 0 hD
      rcases ((_bS (_c _a) pds tds).2.2 D).mp hm with hz | hm
      · have hp:=(_bS (_c _a) pds tds).2.1 D hD
        omega
      · exact hm
    simp only [List.mem_append] at _bm
    rcases _bm with (hb | hp) | ht
    · exact _bi D hb
    · obtain ⟨idx,_gg,hget⟩:=List.mem_iff_getElem.mp hp
      have hidx' : idx < rps.length := by
        rw [_ce.1]
        exact _gg
      obtain ⟨b,a,hba,ha,hinc,hr,hd⟩:=_ce.2.1 idx hidx'
      have hb:b < (_c _a).length:=lt_trans hba ha
      have hgb : Good (_b (_c _a) b) := by
        apply _bi
        rw [_av _ _ hb]
        exact List.getElem_mem hb
      have hga : Good (_b (_c _a) a) := by
        apply _bi
        rw [_av _ _ ha]
        exact List.getElem_mem ha
      have heq:D=Nat.lor (_b (_c _a) b)
          (_b (_c _a) a) := by
        rw [← hget, ← _av _ _ _gg]
        exact hd
      rw [heq]
      exact hor _ _ hgb hga
    · obtain ⟨c,b,a,hcb,hba,ha,hca,hca',hba',heq⟩ :=
        _ce.2.2.2.2.1 D ht
      have hb:b < (_c _a).length:=lt_trans hba ha
      have hc:c < (_c _a).length:=lt_trans hcb hb
      have hgc : Good (_b (_c _a) c) := by
        apply _bi
        rw [_av _ _ hc]
        exact List.getElem_mem hc
      have hgb : Good (_b (_c _a) b) := by
        apply _bi
        rw [_av _ _ hb]
        exact List.getElem_mem hb
      have hga : Good (_b (_c _a) a) := by
        apply _bi
        rw [_av _ _ ha]
        exact List.getElem_mem ha
      rw [heq]
      exact hor _ _ (hor _ _ hgc hgb) hga
  constructor
  · have hex : ∃ k, D.testBit k = true := by
      by_contra hn
      have hz : D = 0 := by
        apply Nat.eq_of_testBit_eq
        intro k
        have hk : D.testBit k = false := by
          cases h:D.testBit k with
          | false => rfl
          | true => exact False.elim (hn ⟨k,h⟩)
        simp [hk]
      have hp:=(_bS (_c _a) pds tds).2.1 D hD
      omega
    obtain ⟨k,hk⟩:=hex
    exact ⟨k,hgoodD.1 k hk,hk⟩
  · intro z hz hzbit hland
    let E := Nat.xor D (Nat.shiftLeft 1 z)
    have hshift (k:ℕ) :
        (Nat.shiftLeft 1 z).testBit k = decide (z = k) := by
      change (1 <<< z).testBit k=_
      rw [Nat.shiftLeft_eq]
      simp [Nat.testBit_two_pow]
    have hxor (k:ℕ) :
        E.testBit k = if k = z then false else D.testBit k := by
      change (D ^^^ (1 <<< z)).testBit k=_
      rw [Nat.testBit_xor]
      have hs:=hshift k
      change (1 <<< z).testBit k=decide (z=k) at hs
      rw [hs]
      by_cases hk:k=z
      · subst k
        simp [hzbit]
      · simp [hk,Ne.symm hk]
    have _bs : ∀ k, E.testBit k = true → k < _a.length := by
      intro k hk
      by_cases hkz:k=z
      · simp [hxor,hkz] at hk
      · have hd : D.testBit k = true := by
          simpa [hxor,hkz] using hk
        exact hgoodD.1 k hd
    have hmod : E % 2 ^ _a.length = E := by
      apply Nat.eq_of_testBit_eq
      intro k
      by_cases hk:k < _a.length
      · simp [Nat.testBit_mod_two_pow,hk]
      · have hb : E.testBit k = false := by
          cases he:E.testBit k with
          | false => rfl
          | true => exact False.elim (hk (_bs k he))
        simp [Nat.testBit_mod_two_pow,hk,hb]
    have hlt : E < 2 ^ _a.length := by
      rw [← hmod]
      exact Nat.mod_lt _ (pow_pos (by omega) _)
    have hdown:∀ j (hj:j < _a.length),E.testBit j=true →
        ∀ i (hi:i < _a.length),_a[i] ≤ _a[j] →
          E.testBit i = true := by
      intro j hj hjbit i hi hij
      have hjz : j ≠ z := by
        intro heq
        simp [hxor,heq] at hjbit
      have hdj : D.testBit j = true := by
        simpa [hxor,hjz] using hjbit
      have hdi:D.testBit i=true:=hgoodD.2 j hj hdj i hi hij
      have hiz : i ≠ z := by
        intro heq
        subst i
        have hne : _a[z] ≠ _a[j] := by
          intro he
          have hindices:z=j:=(_ac.getElem_inj_iff).mp he
          exact hjz hindices.symm
        have hlt' : _a[z] < _a[j] := by
          first
          | exact lt_of_le_of_ne hij hne
          | exact lt_of_le_of_ne hij hne.symm
        have _jl : (_b (_D _a) z).testBit j = true := by
          rw [_aQ _a hz]
          exact decide_eq_true ⟨hj,hlt'⟩
        have hc:=congrArg (fun m:ℕ => m.testBit j) hland
        change (D &&& _b (_D _a) z).testBit j =
          (0:ℕ).testBit j at hc
        simp [Nat.testBit_and,hdj,_jl] at hc
      simpa [hxor,hiz] using hdi
    have hm:=_cj _a _ac _cF rps pds trs tds
      _ce E hlt hdown
    simpa only [List.mem_cons] using hm
theorem _eu :
  ∀ {P:Type} [PartialOrder P] [Fintype P] (_a:List P) (_ac:_a.Nodup) (pds tds:List ℕ) (hd_erase:∀ D ∈ _au (_c _a) pds tds,(∃ z0 < _a.length,D.testBit z0=true)∧(∀ z < _a.length,D.testBit z=true → Nat.land D (_b (_D _a) z)=0 → Nat.xor D (Nat.shiftLeft 1 z)=0∨Nat.xor D (Nat.shiftLeft 1 z) ∈ _au (_c _a) pds tds)),_fa _a 0=1∧(∀ D ∈ _au (_c _a) pds tds, ∀ z < _a.length,D.testBit z=true → Nat.land D (_b (_D _a) z)=0 → Nat.xor D (Nat.shiftLeft 1 z)=0∨Nat.xor D (Nat.shiftLeft 1 z) ∈ _au (_c _a) pds tds)∧(∀ D ∈ _au (_c _a) pds tds,_fa _a D = ∑ z ∈ (Finset.range _a.length).filter (fun z => D.testBit z=true∧Nat.land D (_b (_D _a) z)=0),_fa _a (Nat.xor D (Nat.shiftLeft 1 z))):=_p.2.2.2.2.1.1
def _cd:=_p.2.2.2.2.1.2.1
def _ck:=_p.2.2.2.2.1.2.2
theorem _iQ (P : Type) [PartialOrder P] [Fintype P] (_e : P → P → Prop) (lk r : ℕ) (hlk : _bo lk P) : _S P _e r 0 (_aS lk) := by
  classical
  let _a := _U _e (_d P 0)
  have hn:_a.Nodup:=_eG _e (_d P 0)
  have hm : ∀ i (hi : i < _a.length), _a[i] ∈ _d P 0 := by
    intro i hi
    exact (_aA _e (_d P 0) _).mp (List.getElem_mem hi)
  have ha:∀ i (hi:i < _a.length) j (hj:j < _a.length),
      i ≠ j → ¬ _a[i] ≤ _a[j] := by
    intro i hi j hj hij
    apply _bB P 0 (hm i hi) (hm j hj)
    intro heq
    apply hij
    first
    | exact (List.Nodup.getElem_inj_iff hn).mp heq
    | exact hn.getElem_inj heq
    | exact (List.getElem_inj_iff hn).mp heq
  by_cases h:lk=0
  · have hc : (_d P 0).ncard = 3 := by
      rw [_bh]
      simpa [_bo,h] using hlk
    have _cf : _a.length = 3 := by
      simpa [_a,hc] using _ak _e (_d P 0)
    have hs := _gz _a _cf (by
      intro i hi j hj hij
      exact ha i (_cf ▸ hi) j (_cf ▸ hj) hij)
    have hp :
        [1,2,4]=_c _a ∧
        [0,0,0]=_D _a ∧
        [2,2,2]=_u _a ∧
        _J [1,2,4] [3,5,6] [3,5,6] [7] [7]
          (fun i j => ∃ (hi:i < _a.length) (hj:j < _a.length),
            ¬ _a[i] ≤ _a[j] ∧ ¬ _a[j] ≤ _a[i]) :=
      ⟨hs.1.symm,hs.2.1.symm,hs.2.2.1.symm,hs.2.2.2⟩
    have _bU : 7 = Nat.shiftLeft 1 (_U _e (_d P 0)).length - 1 := by
      change 7=Nat.shiftLeft 1 _a.length - 1
      rw [_cf]
      decide
    simpa [_S,_aS,h,_k,_I,
      _T, ← show _U _e (_d P 0)=_a from rfl,
      _cf] using And.intro _bU hp
  · have hc : (_d P 0).ncard = 2 := by
      rw [_bh]
      unfold _bo at hlk
      split_ifs at hlk <;> simp_all
    have _cf : _a.length = 2 := by
      simpa [_a,hc] using _ak _e (_d P 0)
    have hs := _hu _a _cf (by
      intro i hi j hj hij
      exact ha i (_cf ▸ hi) j (_cf ▸ hj) hij)
    have hp :
        [1,2]=_c _a ∧
        [0,0]=_D _a ∧
        [1,1]=_u _a ∧
        _J [1,2] [3] [3] [] []
          (fun i j => ∃ (hi:i < _a.length) (hj:j < _a.length),
            ¬ _a[i] ≤ _a[j] ∧ ¬ _a[j] ≤ _a[i]) :=
      ⟨hs.1.symm,hs.2.1.symm,hs.2.2.1.symm,hs.2.2.2⟩
    have _bU : 3 = Nat.shiftLeft 1 (_U _e (_d P 0)).length - 1 := by
      change 3=Nat.shiftLeft 1 _a.length - 1
      rw [_cf]
      decide
    simpa [_S,_aS,h,_k,_I,
      _T, ← show _U _e (_d P 0)=_a from rfl,
      _cf] using And.intro _bU hp
theorem _iR (P:Type) [PartialOrder P] [Fintype P]
    (_cF:∀ s:Finset P,(s:Set P).Pairwise (fun a b => ¬ a ≤ b) → s.card≤3)
    (_cP:∀ x:P,({y:P | ¬ x ≤ y ∧ ¬ y ≤ x}:Set P).ncard≤6)
    (_e:P → P → Prop) (r t:ℕ)
    (st:_b7) (hst:_S P _e r t st)
    (_b8:(_k P _e r (t+1)).length≤16)
    (w:P) (hw:w ∈ _I P _e r (t+1)) :
    let prev := _k P _e r t
    let nxt := _I P _e r (t + 1)
    let full := (Nat.shiftLeft 1 prev.length) - 1
    let _O := _z 0 st.incL 0
    let m := _i prev w
    m ∈ _aj (st.below ++ st.pds ++ st.tds) ∧
    Nat.land m _O=_O ∧
    Nat.land m st.prevM ≠ 0 ∧
    _y (Nat.xor full m) + (nxt.length - 1) ≤ 6 := by
  classical
  let prev := _k P _e r t
  let cur := _I P _e r t
  let nxt := _I P _e r (t + 1)
  let m := _i prev w
  have _gV:_k P _e r (t+1)=prev ++ nxt:=rfl
  have hn : (prev ++ nxt).Nodup := by
    rw [← _gV]
    exact _bc P _e r (t+1)
  have hp:prev.Nodup:=_bc P _e r t
  have hp16 : prev.length ≤ 16 := by
    rw [_gV] at _b8
    simp only [List.length_append] at _b8
    omega
  have hw' : w ∈ _d P (t + 1) ∩ _aa P r := by
    change w ∈ _U (_am prev _e)
      (_d P (t+1) ∩ _aa P r) at hw
    exact (_aA _ _ _).mp hw
  have _fk : ∀ u ∈ prev, ∀ v ∈ nxt, ¬ v ≤ u := by
    intro u hu v hv hvu
    have hu' := (_aJ P _e r t u).mp hu
    have hv' : v ∈ _d P (t + 1) ∩ _aa P r := by
      change v ∈ _U (_am prev _e)
        (_d P (t+1) ∩ _aa P r) at hv
      exact (_aA _ _ _).mp hv
    obtain ⟨q,hqt,huq⟩:=hu'.1
    rcases lt_or_eq_of_le hvu with hlt | heq
    · have _gg:=_cy P hv'.1 huq hlt
      omega
    · subst v
      have hd := _br P (show t + 1 ≠ q by omega)
      exact Set.disjoint_left.mp hd hv'.1 huq
  have _dG:∀ i (hi:i < nxt.length) j (hj:j < nxt.length),
      i ≠ j → ¬ nxt[i] ≤ nxt[j] := by
    intro i hi j hj hij
    have hni:nxt.Nodup:=hn.of_append_right
    have hne : nxt[i] ≠ nxt[j] := by
      intro he
      apply hij
      exact hni.getElem_inj_iff.mp he
    have hli : nxt[i] ∈ _d P (t + 1) := by
      have hm:nxt[i] ∈ nxt:=List.getElem_mem hi
      change nxt[i] ∈ _U (_am prev _e)
        (_d P (t+1) ∩ _aa P r) at hm
      exact ((_aA _ _ _).mp hm).1
    have hlj : nxt[j] ∈ _d P (t + 1) := by
      have hm:nxt[j] ∈ nxt:=List.getElem_mem hj
      change nxt[j] ∈ _U (_am prev _e)
        (_d P (t+1) ∩ _aa P r) at hm
      exact ((_aA _ _ _).mp hm).1
    exact _bB P (t+1) hli hlj hne
  have hst' :
      st.depth=t ∧
      st.s1=(if t=0 then 0 else (_d P 1 ∩ _aa P r).ncard) ∧
      st.s2=(if t≤1 then 0 else (_d P 2 ∩ _aa P r).ncard) ∧
      st.prevM=Nat.shiftLeft ((Nat.shiftLeft 1 cur.length) - 1)
        (prev.length - cur.length) ∧
      st.below=_c prev∧st.outL=_D prev ∧
      st.incL=_u prev ∧
      _J st.below st.rps st.pds st.trs st.tds
        (fun i j => ∃ (hi:i < prev.length) (hj:j < prev.length),
          ¬ prev[i] ≤ prev[j] ∧ ¬ prev[j] ≤ prev[i]):=hst
  obtain ⟨_,_,_,hprevM,_bi,_,hinc,_ce⟩:=hst'
  have _h0:_J (_c prev) st.rps st.pds st.trs st.tds
      (fun i j => ∃ (hi:i < prev.length) (hj:j < prev.length),
        ¬ prev[i] ≤ prev[j] ∧ ¬ prev[j] ≤ prev[i]) := by
    simpa [_bi] using _ce
  obtain ⟨x,hxt,hxw⟩:=_iP P t w hw'.1
  have hxH:x ∈ _aa P r:=_bJ P r w hw'.2 x (le_of_lt hxw)
  have hxprev : x ∈ prev := by
    apply (_aJ P _e r t x).mpr
    exact ⟨⟨t,le_rfl,hxt⟩,hxH⟩
  have hxcur : x ∈ cur := by
    cases t with
    | zero =>
      change x ∈ _U _e (_d P 0)
      exact (_aA _ _ _).mpr hxt
    | succ k =>
      change x ∈ _U
        (_am (_k P _e r k) _e)
        (_d P (k+1) ∩ _aa P r)
      exact (_aA _ _ _).mpr ⟨hxt,hxH⟩
  obtain ⟨ix,hix,hixx⟩:=List.mem_iff_getElem.mp hxprev
  have hmbit : m.testBit ix = true := by
    rw [_aL]
    apply decide_eq_true
    exact ⟨hix, by simpa [hixx] using hxw⟩
  have hmne : m ≠ 0 := by
    intro hm
    simp [hm] at hmbit
  have hmdown:∀ j (hj:j < prev.length),m.testBit j=true →
      ∀ i (hi : i < prev.length), prev[i] ≤ prev[j] → m.testBit i = true := by
    intro j hj hjm i hi hij
    rw [_aL] at hjm ⊢
    have hjw : prev[j] < w := by
      have h:=of_decide_eq_true hjm
      obtain ⟨_,h⟩:=h
      exact h
    apply decide_eq_true
    exact ⟨hi,lt_of_le_of_lt hij hjw⟩
  have hmnode:=_cj prev hp _cF
    st.rps st.pds st.trs st.tds _h0 m (_ht prev w) hmdown
  have _bm : m ∈ _aj (st.below ++ st.pds ++ st.tds) := by
    apply (_fV _ _).mpr
    have hh:=(_bS (_c prev) st.pds st.tds).2.2 m
    have hm' := hh.mp hmnode
    rcases hm' with hz | hm'
    · exact False.elim (hmne hz)
    · simpa [_bi] using hm'
  have hwprev : w ∉ prev := by
    intro hwp
    exact (List.nodup_append.mp hn).2.2 w hwp w hw rfl
  have hforced:Nat.land m (_z 0 st.incL 0) =
      _z 0 st.incL 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    change (m &&& _z 0 st.incL 0).testBit j=_
    rw [Nat.testBit_and]
    cases hf:(_z 0 st.incL 0).testBit j with
    | false => simp [hf]
    | true =>
      have hj6 : j < st.incL.length ∧ _b st.incL j = 6 := by
        have h:=hf
        rw [_hq] at h
        exact of_decide_eq_true h
      have hj : j < prev.length := by
        simpa [hinc,_dD] using hj6.1
      have _gf :
          ({z : P | z ∈ prev ∧ ¬ prev[j] ≤ z ∧ ¬ z ≤ prev[j]} : Set P).ncard = 6 := by
        rw [← _ax prev hp hj]
        simpa [hinc] using hj6.2
      have hjw : prev[j] < w := by
        by_contra hnot
        have hwle:¬ w ≤ prev[j]:=_fk prev[j] (List.getElem_mem hj) w hw
        have hnle : ¬ prev[j] ≤ w := by
          intro hle
          exact hnot (lt_of_le_of_ne hle (by
            intro he
            apply hwprev
            simpa [he] using List.getElem_mem hj))
        let S : Set P := {z : P | z ∈ prev ∧ ¬ prev[j] ≤ z ∧ ¬ z ≤ prev[j]}
        have hnotS : w ∉ S := by
          intro hs
          exact hwprev hs.1
        have _iB : insert w S ⊆ {z : P | ¬ prev[j] ≤ z ∧ ¬ z ≤ prev[j]} := by
          intro z hz
          rcases Set.mem_insert_iff.mp hz with rfl | hz
          · exact ⟨hnle,hwle⟩
          · exact ⟨hz.2.1,hz.2.2⟩
        have hle:=Set.ncard_le_ncard _iB
        have hins : (insert w S).ncard = 7 := by
          rw [Set.ncard_insert_of_notMem hnotS]
          change S.ncard+1=7
          rw [_gf]
        rw [hins] at hle
        have ht:=_cP prev[j]
        omega
      have hmj : m.testBit j = true := by
        rw [_aL]
        exact decide_eq_true ⟨hj,hjw⟩
      simp [hf,hmj]
  have hcur_suffix : ∃ pre, prev = pre ++ cur := by
    cases t with
    | zero =>
      exact ⟨[],rfl⟩
    | succ k =>
      exact ⟨_k P _e r k,rfl⟩
  obtain ⟨pre,hpre⟩:=hcur_suffix
  obtain ⟨ic,hic,hicx⟩:=List.mem_iff_getElem.mp hxcur
  have _gg : pre.length + ic < prev.length := by
    rw [hpre,List.length_append]
    omega
  have hget : prev[pre.length + ic] = x := by
    have hh : (pre ++ cur)[pre.length + ic]'(by simp; omega) = x := by
      simpa using hicx
    simpa only [hpre] using hh
  have hbitm : m.testBit (pre.length + ic) = true := by
    rw [_aL]
    apply decide_eq_true
    exact ⟨_gg, by simpa [hget] using hxw⟩
  have hbitprev : st.prevM.testBit (pre.length + ic) = true := by
    rw [hprevM,hpre]
    simp only [List.length_append]
    have hs : pre.length + cur.length - cur.length = pre.length := by omega
    rw [hs]
    change (((1 <<< cur.length) - 1) <<< pre.length).testBit
      (pre.length+ic)=true
    rw [Nat.testBit_shiftLeft]
    simp [hic,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq]
  have hland : Nat.land m st.prevM ≠ 0 := by
    intro hz
    have hb : (Nat.land m st.prevM).testBit (pre.length + ic) = true := by
      change (m &&& st.prevM).testBit (pre.length+ic)=true
      rw [Nat.testBit_and,hbitm,hbitprev]
      rfl
    rw [hz] at hb
    simp at hb
  obtain ⟨iw,hiw,hiww⟩:=List.mem_iff_getElem.mp hw
  change iw < nxt.length at hiw
  change nxt[iw]=w at hiww
  have hgetAt:∀ (xs:List Nat) (i:Nat) (hi:i < xs.length),
      _b xs i = xs[i] := by
    intro xs i
    induction xs generalizing i with
    | nil => simp
    | cons a xs ih =>
      cases i with
      | zero => simp [_b]
      | succ i =>
        intro hi
        simpa [_b] using ih i (by simpa using hi)
  have hgetAt_append:∀ (xs ys:List Nat) (i:Nat),
      _b (xs ++ ys) (xs.length + i) = _b ys i := by
    intro xs
    induction xs with
    | nil =>
      intro ys i
      simp
    | cons a xs ih =>
      intro ys i
      simpa [_b,Nat.succ_add] using ih ys i
  have happ:=_et prev nxt hn hp16 _fk _dG
  have hincidx :
      _b (_u (prev ++ nxt)) (prev.length+iw) =
        _y (Nat.xor ((Nat.shiftLeft 1 prev.length) - 1) m) +
          (nxt.length - 1) := by
    rw [← happ]
    have htake:((_u (prev ++ nxt)).take prev.length).length =
        prev.length := by
      simp [_dD]
    have ha:=hgetAt_append
      ((_u (prev ++ nxt)).take prev.length)
      ((nxt.map (_i prev)).map
        (fun m => _y (Nat.xor ((Nat.shiftLeft 1 prev.length) - 1) m) +
          (nxt.length - 1))) iw
    rw [htake] at ha
    rw [ha]
    rw [hgetAt _ iw (by simpa using hiw)]
    simp [hiw,hiww,m]
  have hwidx : (prev ++ nxt)[prev.length + iw]'(by simp; omega) = w := by
    simpa using hiww
  have hcardle :
      ({z : P | z ∈ prev ++ nxt ∧ ¬ w ≤ z ∧ ¬ z ≤ w} : Set P).ncard ≤ 6 := by
    apply le_trans (Set.ncard_le_ncard ?_) (_cP w)
    intro z hz
    exact ⟨hz.2.1,hz.2.2⟩
  have _ll :
      _y (Nat.xor ((Nat.shiftLeft 1 prev.length) - 1) m) +
        (nxt.length - 1) ≤ 6 := by
    have hi : prev.length + iw < (prev ++ nxt).length := by
      simp
      omega
    have hc:=_ax (prev ++ nxt) hn hi
    rw [hincidx] at hc
    have hc' :
        _y (Nat.xor ((Nat.shiftLeft 1 prev.length) - 1) m) +
          (nxt.length - 1) =
        ({z : P | z ∈ prev ++ nxt ∧ ¬ w ≤ z ∧ ¬ z ≤ w} : Set P).ncard := by
      simpa only [hwidx] using hc
    exact hc'.le.trans hcardle
  exact ⟨_bm,hforced,hland,_ll⟩
theorem _iS (P:Type) [PartialOrder P] [Fintype P]
    (_cF:∀ s:Finset P,(s:Set P).Pairwise (fun a b => ¬ a ≤ b) → s.card≤3)
    (_e:P → P → Prop) (r t:ℕ) (hr:r≤2)
    (st:_b7) (hst:_S P _e r t st)
    (w:P) (hw:w ∈ _I P _e r (t+1)) :
    let prev := _k P _e r t
    let s0 := (_d P 0).ncard
    let _bb := if Nat.beq r 0 then s0 else if Nat.beq r 1 then s0 + st.s1 else s0 + st.s1 + st.s2
    let brM := if Nat.ble (r + 1) st.depth then (Nat.shiftLeft 1 _bb) - 1 else 0
    let m := _i prev w
    (Nat.beq brM 0 || !Nat.beq (Nat.land m brM) brM)=true ∧
    st.trs.all (fun tr => !Nat.beq (Nat.land m tr) 0) = true := by
  classical
  let prev := _k P _e r t
  let m := _i prev w
  have hd:st.depth=t:=hst.1
  have hs1:st.s1 =
      (if t=0 then 0 else (_d P 1 ∩ _aa P r).ncard):=hst.2.1
  have hs2:st.s2 =
      (if t≤1 then 0 else (_d P 2 ∩ _aa P r).ncard):=hst.2.2.1
  have _ce:_J st.below st.rps st.pds st.trs st.tds
      (fun i j => ∃ (hi:i < prev.length) (hj:j < prev.length),
        ¬ prev[i] ≤ prev[j] ∧ ¬ prev[j] ≤ prev[i]) := by
    simpa [prev] using hst.2.2.2.2.2.2.2
  have _bi : st.below = _c prev := by
    simpa [prev] using hst.2.2.2.2.1
  have hw' : w ∈ _d P (t + 1) ∩ _aa P r := by
    simpa [_I,_T,_aA] using hw
  have _fk : ∀ x ∈ prev, ¬ w ≤ x := by
    intro x hx hwx
    have hx' : x ∈ _bp P t ∩ _aa P r :=
      (_aJ P _e r t x).mp hx
    obtain ⟨q,hqt,hxq⟩:=hx'.1
    have hne : q ≠ t + 1 := by omega
    have hnot : w ∉ _d P q := by
      intro hwq
      exact (Set.disjoint_left.mp
        (_br P hne)) hwq hw'.1
    rcases lt_or_eq_of_le hwx with hlt | heq
    · have:=_cy P hw'.1 hxq hlt
      omega
    · subst x
      exact hnot hxq
  constructor
  · by_cases _if:r+1 ≤ st.depth
    · have hrt : r ≤ t := by omega
      have ht0 : t ≠ 0 := by omega
      have hbLen :
          (if Nat.beq r 0 then (_d P 0).ncard
            else if Nat.beq r 1 then (_d P 0).ncard+st.s1
            else (_d P 0).ncard+st.s1+st.s2) =
            (_k P _e r r).length := by
        interval_cases r
        · simp [_k,_T,_ak]
        · have ht1 : ¬ t ≤ 1 := by omega
          simp [_k,_T,_ak,hs1,ht0]
        · have ht1 : ¬ t ≤ 1 := by omega
          simp [_k,_T,_ak,hs1,hs2,
            ht0,ht1,Nat.add_assoc]
      obtain ⟨suf,_h2,_⟩ :=
        _ab P _e r r t hrt
      have hwNotB : w ∉ _bp P r := by
        intro hwB
        obtain ⟨q,hqr,hwq⟩:=hwB
        have hne : q ≠ t + 1 := by omega
        exact (Set.disjoint_left.mp (_br P hne)) hwq hw'.1
      have hnotAll : ¬ ∀ x ∈ _bp P r, x < w := by
        have hH:=hw'.2
        change w ∈ _bp P r ∨ ¬ ∀ x ∈ _bp P r,x < w at hH
        exact hH.resolve_left hwNotB
      push_neg at hnotAll
      obtain ⟨x,hxB,hxw⟩:=hnotAll
      have hxcanon : x ∈ _k P _e r r := by
        apply (_aJ P _e r r x).mpr
        exact ⟨hxB,_bn P r hxB⟩
      obtain ⟨i,hi,hix⟩:=List.mem_iff_getElem.mp hxcanon
      have hiprev : i < prev.length := by
        dsimp [prev]
        rw [_h2]
        simp only [List.length_append]
        omega
      have hget : prev[i] = x := by
        simpa [prev,_h2,hi] using hix
      have hm0 : m.testBit i = false := by
        rw [show m = _i prev w by rfl, _aL]
        simp [hiprev,hget,hxw]
      let b := if Nat.beq r 0 then (_d P 0).ncard
        else if Nat.beq r 1 then (_d P 0).ncard+st.s1
        else (_d P 0).ncard+st.s1+st.s2
      have hib : i < b := by simpa [b, hbLen] using hi
      have _bU : ((Nat.shiftLeft 1 b) - 1).testBit i = true := by
        change ((1 <<< b) - 1).testBit i=true
        rw [Nat.shiftLeft_eq]
        simp [Nat.testBit_two_pow_sub_one,hib]
      have hland:Nat.land m ((Nat.shiftLeft 1 b) - 1) ≠
          ((Nat.shiftLeft 1 b) - 1) := by
        intro heq
        have _d5:=congrArg (fun n:Nat => n.testBit i) heq
        change (m &&& ((Nat.shiftLeft 1 b) - 1)).testBit i =
          ((Nat.shiftLeft 1 b) - 1).testBit i at _d5
        rw [Nat.testBit_and] at _d5
        rw [hm0,_bU] at _d5
        simp at _d5
      have hble : Nat.ble (r + 1) st.depth = true := by
        simpa using _if
      have _jA:Nat.beq (Nat.land m ((Nat.shiftLeft 1 b) - 1))
          ((Nat.shiftLeft 1 b) - 1) = false := by
        cases he:Nat.beq (Nat.land m ((Nat.shiftLeft 1 b) - 1))
            ((Nat.shiftLeft 1 b) - 1) with
        | false => rfl
        | true => exact False.elim (hland (Nat.eq_of_beq_eq_true he))
      change (Nat.beq (if Nat.ble (r+1) st.depth then
          (Nat.shiftLeft 1 b) - 1 else 0) 0 ||
        !Nat.beq (Nat.land m (if Nat.ble (r+1) st.depth then
          (Nat.shiftLeft 1 b) - 1 else 0))
          (if Nat.ble (r+1) st.depth then
            (Nat.shiftLeft 1 b) - 1 else 0))=true
      rw [hble]
      simp only [if_true,_jA,Bool.not_false,Bool.or_true]
    · have hble : Nat.ble (r + 1) st.depth = false := by
        cases he:Nat.ble (r+1) st.depth with
        | false => rfl
        | true =>
          have ht : r + 1 ≤ st.depth := by simpa using he
          exact False.elim (_if ht)
      simp [hble]
  · rw [List.all_eq_true]
    intro tr htr
    obtain ⟨c,b,a,hcb,hba,ha,hincCB,hincCA,hincBA,htrEq⟩ :=
      _ce.2.2.2.1 tr htr
    have ha' : a < prev.length := by
      simpa [_bi,_m] using ha
    have hb' : b < prev.length := by omega
    have hc' : c < prev.length := by omega
    obtain ⟨_,_,hcb1,hcb2⟩:=hincCB
    obtain ⟨_,_,hca1,hca2⟩:=hincCA
    obtain ⟨_,_,hba1,hba2⟩:=hincBA
    have hland : Nat.land m tr ≠ 0 := by
      intro hz
      have _d5 (i:ℕ) :
          (m &&& tr).testBit i = false := by
        change (Nat.land m tr).testBit i=false
        rw [hz]
        simp
      have hmc : m.testBit c = false := by
        have h:=_d5 c
        rw [Nat.testBit_and] at h
        rw [htrEq] at h
        simp [Nat.testBit_or,Nat.shiftLeft_eq,Nat.testBit_two_pow,
          Nat.ne_of_lt hcb,Nat.ne_of_lt (lt_trans hcb hba)] at h
        exact h
      have hmb : m.testBit b = false := by
        have h:=_d5 b
        rw [Nat.testBit_and] at h
        rw [htrEq] at h
        simp [Nat.testBit_or,Nat.shiftLeft_eq,Nat.testBit_two_pow,
          Nat.ne_of_lt hcb,Nat.ne_of_lt hba] at h
        exact h
      have hma : m.testBit a = false := by
        have h:=_d5 a
        rw [Nat.testBit_and] at h
        rw [htrEq] at h
        simp [Nat.testBit_or,Nat.shiftLeft_eq,Nat.testBit_two_pow,
          Nat.ne_of_lt hba,Nat.ne_of_lt (lt_trans hcb hba)] at h
        exact h
      have hcw : ¬ prev[c] < w := by
        rw [show m = _i prev w by rfl, _aL] at hmc
        simpa [hc'] using hmc
      have hbw : ¬ prev[b] < w := by
        rw [show m = _i prev w by rfl, _aL] at hmb
        simpa [hb'] using hmb
      have haw : ¬ prev[a] < w := by
        rw [show m = _i prev w by rfl, _aL] at hma
        simpa [ha'] using hma
      have hcback:¬ w ≤ prev[c]:=_fk _ (List.getElem_mem hc')
      have hbback:¬ w ≤ prev[b]:=_fk _ (List.getElem_mem hb')
      have haback:¬ w ≤ prev[a]:=_fk _ (List.getElem_mem ha')
      have hcwle : ¬ prev[c] ≤ w := by
        intro h
        rcases lt_or_eq_of_le h with h | h
        · exact hcw h
        · exact hcback (h ▸ le_rfl)
      have hbwle : ¬ prev[b] ≤ w := by
        intro h
        rcases lt_or_eq_of_le h with h | h
        · exact hbw h
        · exact hbback (h ▸ le_rfl)
      have hawle : ¬ prev[a] ≤ w := by
        intro h
        rcases lt_or_eq_of_le h with h | h
        · exact haw h
        · exact haback (h ▸ le_rfl)
      have hcbne : prev[c] ≠ prev[b] := by
        intro h
        exact hcb1 (h ▸ le_rfl)
      have hcane : prev[c] ≠ prev[a] := by
        intro h
        exact hca1 (h ▸ le_rfl)
      have hbane : prev[b] ≠ prev[a] := by
        intro h
        exact hba1 (h ▸ le_rfl)
      have hcwne : prev[c] ≠ w := by
        intro h
        exact hcwle (h ▸ le_rfl)
      have hbwne : prev[b] ≠ w := by
        intro h
        exact hbwle (h ▸ le_rfl)
      have hawne : prev[a] ≠ w := by
        intro h
        exact hawle (h ▸ le_rfl)
      let S : Finset P := {prev[c], prev[b], prev[a], w}
      have _gf : S.card = 4 := by
        simp [S,hcbne,hcane,hbane,hcwne,hbwne,hawne,
          Ne.symm hcbne,Ne.symm hcane,Ne.symm hbane,
          Ne.symm hcwne,Ne.symm hbwne,Ne.symm hawne]
      have _dG : (S : Set P).Pairwise (fun x y => ¬ x ≤ y) := by
        intro x hx y hy hxy
        simp only [S,Finset.coe_insert,Finset.coe_singleton,
          Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl | rfl <;>
          rcases hy with rfl | rfl | rfl | rfl
        all_goals
          first
          | exact (hxy rfl).elim
          | exact hcb1
          | exact hcb2
          | exact hca1
          | exact hca2
          | exact hba1
          | exact hba2
          | exact hcwle
          | exact hbwle
          | exact hawle
          | exact hcback
          | exact hbback
          | exact haback
      have:=_cF S _dG
      omega
    change (!Nat.beq (Nat.land m tr) 0)=true
    have _jA : Nat.beq (Nat.land m tr) 0 = false := by
      cases he:Nat.beq (Nat.land m tr) 0 with
      | false => rfl
      | true => exact False.elim (hland (Nat.eq_of_beq_eq_true he))
    rw [_jA]
    rfl
theorem _c5 (P:Type) [PartialOrder P] [Fintype P]
    (_cF:∀ s:Finset P,(s:Set P).Pairwise (fun a b => ¬ a ≤ b) → s.card≤3)
    (_e:P → P → Prop)
    (_fi:∀ x y:P,x ≠ y → _e x y∨_e y x)
    (_ci:∀ x y z:P,_e x y → _e y z → _e x z)
    (r t:ℕ) (st:_b7) (hst:_S P _e r t st)
    (_jC:_I P _e r (t+1) ≠ [])
    (hc1:∀ w ∈ _I P _e r (t+1),
      let prev := _k P _e r t
      let nxt := _I P _e r (t + 1)
      let full := (Nat.shiftLeft 1 prev.length) - 1
      let _O := _z 0 st.incL 0
      let m := _i prev w
      m ∈ _aj (st.below ++ st.pds ++ st.tds) ∧
      Nat.land m _O=_O ∧
      Nat.land m st.prevM ≠ 0 ∧
      _y (Nat.xor full m)+(nxt.length - 1)≤6)
    (hc2:∀ w ∈ _I P _e r (t+1),
      let prev := _k P _e r t
      let s0 := (_d P 0).ncard
      let _bb := if Nat.beq r 0 then s0 else if Nat.beq r 1 then s0 + st.s1 else s0 + st.s1 + st.s2
      let brM := if Nat.ble (r + 1) st.depth then (Nat.shiftLeft 1 _bb) - 1 else 0
      let m := _i prev w
      (Nat.beq brM 0 || !Nat.beq (Nat.land m brM) brM)=true ∧
      st.trs.all (fun tr => !Nat.beq (Nat.land m tr) 0)=true) :
    let prev := _k P _e r t
    let nxt := _I P _e r (t + 1)
    let s0 := (_d P 0).ncard
    nxt.map (_i prev) ∈ _b2 none r s0 st := by
  classical
  let prev := _k P _e r t
  let nxt := _I P _e r (t + 1)
  let s0 := (_d P 0).ncard
  have _bi:st.below=_c prev:=hst.2.2.2.2.1
  have _cf : st.below.length = prev.length := by
    rw [_bi,_m]
  have hnxt :
      nxt=_U (_am prev _e) (_d P (t+1) ∩ _aa P r):=rfl
  have hrel_total :
      ∀ a ∈ _d P (t+1) ∩ _aa P r,
        ∀ b ∈ _d P (t+1) ∩ _aa P r,
          a ≠ b → _am prev _e a b ∨ _am prev _e b a := by
    intro a ha b hb hab
    rcases lt_trichotomy (_i prev a) (_i prev b) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases _fi a b hab with hp | hp
      · exact Or.inl (Or.inr ⟨h,hp⟩)
      · exact Or.inr (Or.inr ⟨h.symm,hp⟩)
    · exact Or.inr (Or.inl h)
  have hrel_trans :
      ∀ a ∈ _d P (t+1) ∩ _aa P r,
        ∀ b ∈ _d P (t+1) ∩ _aa P r,
          ∀ c ∈ _d P (t+1) ∩ _aa P r,
            _am prev _e a b → _am prev _e b c →
              _am prev _e a c := by
    intro a ha b hb c hc hab hbc
    change _i prev a < _i prev b ∨
      (_i prev a=_i prev b∧_e a b) at hab
    change _i prev b < _i prev c ∨
      (_i prev b=_i prev c∧_e b c) at hbc
    change _i prev a < _i prev c ∨
      (_i prev a=_i prev c∧_e a c)
    rcases hab with hab | ⟨hab,hpab⟩
    · rcases hbc with hbc | ⟨hbc,hpbc⟩
      · exact Or.inl (lt_trans hab hbc)
      · exact Or.inl (by omega)
    · rcases hbc with hbc | ⟨hbc,hpbc⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨hab.trans hbc,_ci a b c hpab hpbc⟩
  have hp : nxt.Pairwise (_am prev _e) := by
    rw [hnxt]
    exact _ia _ _ hrel_total hrel_trans
  have _j2 : nxt.Pairwise (fun a b => _i prev a ≤ _i prev b) := by
    apply hp.imp
    intro a b hab
    rcases hab with hab | hab
    · exact Nat.le_of_lt hab
    · exact Nat.le_of_eq hab.1
  have hnlen : 1 ≤ nxt.length := by
    cases h:nxt with
    | nil => exact False.elim (_jC h)
    | cons a as => simp [h]
  have hnle : nxt.length ≤ 3 := by
    rw [hnxt,_ak]
    exact le_trans
      (Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _))
      (_dF P _cF (t+1))
  let full := (Nat.shiftLeft 1 st.below.length) - 1
  let _bb := if Nat.beq r 0 then s0 else if Nat.beq r 1 then s0 + st.s1 else s0 + st.s1 + st.s2
  let brM := if Nat.ble (r + 1) st.depth then (Nat.shiftLeft 1 _bb) - 1 else 0
  let _O := _z 0 st.incL 0
  let _hl := (_aj (st.below ++ st.pds ++ st.tds)).filter fun m =>
    Nat.beq (Nat.land m _O) _O &&
    !Nat.beq (Nat.land m st.prevM) 0 &&
    (Nat.beq brM 0 || !Nat.beq (Nat.land m brM) brM) &&
    Nat.ble (_y (Nat.xor full m)) 6 &&
    st.trs.all (fun tr => !Nat.beq (Nat.land m tr) 0)
  let _g0 := _hl.filter fun m => Nat.ble (_y (Nat.xor full m)) 5
  let _h5 := _g0.filter fun m => Nat.ble (_y (Nat.xor full m)) 4
  have hpop_bound:∀ w ∈ nxt,
      _y (Nat.xor full (_i prev w)) + (nxt.length - 1) ≤ 6 := by
    intro w hw
    have h:=hc1 w hw
    change _y (Nat.xor ((Nat.shiftLeft 1 st.below.length) - 1)
      (_i prev w))+(nxt.length - 1)≤6
    rw [_cf]
    exact h.2.2.2
  have hv1 : ∀ w ∈ nxt, _i prev w ∈ _hl := by
    intro w hw
    have h:=hc1 w hw
    have h' := hc2 w hw
    have hpop : _y (Nat.xor full (_i prev w)) ≤ 6 := by
      have hb:=hpop_bound w hw
      omega
    have hf : Nat.beq (Nat.land (_i prev w) _O) _O = true := by
      have heq:Nat.land (_i prev w) _O=_O:=h.2.1
      rw [heq]
      simp
    have hmne:Nat.land (_i prev w) st.prevM ≠ 0:=h.2.2.1
    have hmfalse : Nat.beq (Nat.land (_i prev w) st.prevM) 0 = false := by
      cases heq:Nat.beq (Nat.land (_i prev w) st.prevM) 0 with
      | false => rfl
      | true => exact False.elim (hmne (Nat.eq_of_beq_eq_true heq))
    have hm : (!Nat.beq (Nat.land (_i prev w) st.prevM) 0) = true := by
      rw [hmfalse]
      rfl
    have hb : (Nat.beq brM 0 || !Nat.beq (Nat.land (_i prev w) brM) brM) = true := by
      exact h'.1
    have ht:st.trs.all (fun tr => !Nat.beq (Nat.land (_i prev w) tr) 0)=true:=h'.2
    have hc : Nat.ble (_y (Nat.xor full (_i prev w))) 6 = true := by
      simpa [Nat.ble_eq] using hpop
    simp only [_hl,List.mem_filter,Bool.and_eq_true]
    tauto
  have hv2 : ∀ w ∈ nxt, 2 ≤ nxt.length → _i prev w ∈ _g0 := by
    intro w hw hn
    have hpop : _y (Nat.xor full (_i prev w)) ≤ 5 := by
      have hb:=hpop_bound w hw
      omega
    simp only [_g0,List.mem_filter]
    exact ⟨hv1 w hw, by simpa [Nat.ble_eq] using hpop⟩
  have hv3 : ∀ w ∈ nxt, 3 ≤ nxt.length → _i prev w ∈ _h5 := by
    intro w hw hn
    have hpop : _y (Nat.xor full (_i prev w)) ≤ 4 := by
      have hb:=hpop_bound w hw
      omega
    simp only [_h5,List.mem_filter]
    exact ⟨hv2 w hw (by omega), by simpa [Nat.ble_eq] using hpop⟩
  have hp2 : _g0.Pairwise (· < ·) := by
    exact ((_cc _).filter _).filter _
  have hp3 : _h5.Pairwise (· < ·) := by
    exact hp2.filter _
  change nxt.map (_i prev) ∈ _b1 _hl _g0 _h5
  rcases nxt with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,ds⟩⟩⟩⟩
  · simp at hnlen
  · simp only [List.map_cons,List.map_nil]
    exact _iu _hl _g0 _h5 _ (hv1 a (by simp))
  · have hab:_i prev a ≤ _i prev b :=
      (List.pairwise_cons.mp _j2).1 b (by simp)
    simp only [List.map_cons,List.map_nil]
    exact _iv _hl _g0 _h5 _ _ hp2
      (hv2 a (by simp) (by simp))
      (hv2 b (by simp) (by simp)) hab
  · have hab:_i prev a ≤ _i prev b :=
      (List.pairwise_cons.mp _j2).1 b (by simp)
    have hbc:_i prev b ≤ _i prev c :=
      (List.pairwise_cons.mp (List.pairwise_cons.mp _j2).2).1 c (by simp)
    simp only [List.map_cons,List.map_nil]
    exact _iw _hl _g0 _h5 _ _ _ hp3
      (hv3 a (by simp) (by simp))
      (hv3 b (by simp) (by simp))
      (hv3 c (by simp) (by simp)) hab hbc
  · simp only [List.length_cons] at hnle
    omega
def _hx:=_p.2.2.2.2.2.1.1
def _iC:=_p.2.2.2.2.2.1.2
theorem _ef (P:Type) [PartialOrder P] [Fintype P]
    (_cP:∀ x:P,({y:P | ¬ x ≤ y ∧ ¬ y ≤ x}:Set P).ncard≤6)
    (_e:P → P → Prop)
    (lk r t:ℕ) (hr:r≤2) (hlk:_bo lk P)
    (hasPrev:Bool) (_cV:List (List ℕ))
    (_eU:hasPrev=true → 1 ≤ r∧_c (_f P _e (r - 1)) ∈ _cV)
    (st:_b7) (hst:_S P _e r t st)
    (_b8:(_k P _e r (t+1)).length≤16)
    (hcombo_mem:(_I P _e r (t+1)).map (_i (_k P _e r t)) ∈
      _b2 none r (_d P 0).ncard st)
    (hl1:_bL r t lk ((_I P _e r (t+1)).map (_i (_k P _e r t)))=true)
    (_kO :
      let prev := _k P _e r t; let nxt := _I P _e r (t + 1)
      let full := (Nat.shiftLeft 1 prev.length) - 1; let _j := nxt.map (_i prev); let sz := _j.length
      (if Nat.beq sz 1 then false
       else if Nat.beq sz 2 then _v (Nat.xor full (Nat.lor (_b _j 0) (_b _j 1))) st.rps
       else !Nat.beq (Nat.lor (Nat.lor (_b _j 0) (_b _j 1)) (_b _j 2)) full ||
         _v (Nat.xor full (Nat.lor (_b _j 0) (_b _j 1))) st.rps ||
         _v (Nat.xor full (Nat.lor (_b _j 0) (_b _j 2))) st.rps ||
         _v (Nat.xor full (Nat.lor (_b _j 1) (_b _j 2))) st.rps)=false)
    (hbadL0 :
      let verts' := _k P _e r (t + 1); let no := _D verts'; let ni := _u verts'
      let s0 := (_d P 0).ncard; let o0 := _b no 0; let o1 := _b no 1
      (if Nat.beq s0 2 then Nat.ble (_y (Nat.xor o0 (Nat.land o0 o1))+(6 - _b ni 1)) 1
       else let o2 := _b no 2
         Nat.ble (_y (Nat.xor o0 (Nat.land o0 o1))+(6 - _b ni 1)) 1 ||
         Nat.ble (_y (Nat.xor o0 (Nat.land o0 o2))+(6 - _b ni 2)) 1 ||
         Nat.ble (_y (Nat.xor o1 (Nat.land o1 o2))+(6 - _b ni 2)) 1)=false)
    (_kH :
      hasPrev=true → 1 ≤ r → r ≤ t+1 →
      let s0 := (_d P 0).ncard
      let s1_st := if t = 0 then 0 else (_d P 1 ∩ _aa P r).ncard
      let _Z := if Nat.beq r 0 then 0 else if Nat.beq r 1 then s0 else s0 + s1_st
      _bI (_ae _Z (_c (_k P _e r (t+1)))) (_gw _cV)=true) :
    let s0 := (_d P 0).ncard
    let prevPrefs := if hasPrev then _gw _cV else []
    let _j := (_I P _e r (t + 1)).map (_i (_k P _e r t))
    ∃ _K,
      _dP lk r s0 hasPrev prevPrefs none st _j=some _K ∧
      _S P _e r (t + 1) _K := by
  classical
  let prev := _k P _e r t
  let nxt := _I P _e r (t + 1)
  let _j := nxt.map (_i prev)
  let full := (Nat.shiftLeft 1 prev.length) - 1
  have hverts : _k P _e r (t + 1) = prev ++ nxt := by
    rfl
  have _dT : ∀ w ∈ nxt, w ∈ _d P (t + 1) ∩ _aa P r := by
    intro w hw
    change w ∈ _U (_am prev _e)
      (_d P (t+1) ∩ _aa P r) at hw
    exact (_aA _ _ _).1 hw
  have hnxt_nodup : nxt.Nodup := by
    change (_U (_am prev _e)
      (_d P (t+1) ∩ _aa P r)).Nodup
    exact _eG _ _
  have _fk : ∀ u ∈ prev, ∀ w ∈ nxt, ¬ w ≤ u := by
    intro u hu w hw hwu
    have hu' := (_aJ P _e r t u).1 hu
    rcases hu'.1 with ⟨q,hqt,huq⟩
    have hw' := (_dT w hw).1
    rcases lt_or_eq_of_le hwu with hlt | heq
    · have _jD:=_cy P hw' huq hlt
      omega
    · subst u
      have hd := _br P (show t + 1 ≠ q by omega)
      exact Set.disjoint_left.1 hd hw' huq
  have _e9 :
      ∀ i (hi:i < nxt.length) j (hj:j < nxt.length),
        i ≠ j → ¬ nxt[i] ≤ nxt[j] := by
    intro i hi j hj hij
    have hne : nxt[i] ≠ nxt[j] := by
      intro heq
      apply hij
      exact (List.Nodup.getElem_inj_iff hnxt_nodup).1 heq
    have hi' : nxt[i] ∈ _d P (t+1) :=
      (_dT _ (List.getElem_mem hi)).1
    have hj' : nxt[j] ∈ _d P (t+1) :=
      (_dT _ (List.getElem_mem hj)).1
    exact _bB P (t+1) hi' hj' hne
  have _ac : (prev ++ nxt).Nodup := by
    rw [← hverts]
    exact _bc P _e r (t+1)
  have hprev16 : prev.length ≤ 16 := by
    rw [hverts,List.length_append] at _b8
    omega
  have hfold:=_hS prev nxt _ac _fk _cP
  have happend:=_et prev nxt _ac hprev16 _fk _e9
  have hadd:=_dM
    _fW prev nxt _fk _e9
    st.rps st.pds st.trs st.tds
  have hst' := hst
  change st.depth=t ∧
    st.s1=(if t=0 then 0 else (_d P 1 ∩ _aa P r).ncard) ∧
    st.s2=(if t≤1 then 0 else (_d P 2 ∩ _aa P r).ncard) ∧
    st.prevM=Nat.shiftLeft
      ((Nat.shiftLeft 1 (_I P _e r t).length) - 1)
      (prev.length - (_I P _e r t).length) ∧
    st.below=_c prev∧st.outL=_D prev ∧
    st.incL=_u prev ∧
    _J st.below st.rps st.pds st.trs st.tds
      (fun i j => ∃ (hi:i < prev.length) (hj:j < prev.length),
        ¬ prev[i] ≤ prev[j] ∧ ¬ prev[j] ≤ prev[i]) at hst'
  rcases hst' with ⟨_if,hs1,hs2,hprevM,_bi,_jl,hinc,_ce⟩
  rw [_bi] at _ce
  have _dG:=_dS
    _eY _hw
    (_cL OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z41
      (_eX OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z40))
    prev nxt _fk _e9 st.rps st.pds st.trs st.tds _ce
  let res := _Y prev.length full 0 _j
    (_c prev) (_D prev) st.rps st.pds st.trs st.tds
  have hresbelow:res.1=_c (prev ++ nxt):=hadd.1
  have hresout:res.2.1=_D (prev ++ nxt):=hadd.2
  have hresanti :
      _J (_c (prev ++ nxt))
        res.2.2.1 res.2.2.2.1 res.2.2.2.2.1 res.2.2.2.2.2
        (fun i j => ∃ (hi:i < (prev ++ nxt).length)
          (hj:j < (prev ++ nxt).length),
          ¬ (prev ++ nxt)[i]≤(prev ++ nxt)[j] ∧
          ¬ (prev ++ nxt)[j]≤(prev ++ nxt)[i]):=_dG
  have hlencombo : _j.length = nxt.length := by
    simp [_j]
  have hlenlayer : nxt.length = (_d P (t + 1) ∩ _aa P r).ncard := by
    change (_U (_am prev _e)
      (_d P (t+1) ∩ _aa P r)).length=_
    exact _ak _ _
  have hns1 :
      (if Nat.beq t 0 then _j.length else st.s1) =
        (if t + 1 = 0 then 0 else (_d P 1 ∩ _aa P r).ncard) := by
    rw [hs1,hlencombo,hlenlayer]
    by_cases ht:t=0
    · simp [ht]
    · simp [ht]
  have hns2 :
      (if Nat.beq t 1 then _j.length else st.s2) =
        (if t + 1 ≤ 1 then 0 else (_d P 2 ∩ _aa P r).ncard) := by
    rw [hs2,hlencombo,hlenlayer]
    by_cases ht0:t=0
    · simp [ht0]
    · by_cases ht1:t=1
      · simp [ht1]
      · have ht : ¬ t ≤ 1 := by omega
        have ht' : ¬ t + 1 ≤ 1 := by omega
        simp [ht1,ht,ht']
  have hnewinc :
      (_u (prev ++ nxt)).take prev.length ++
        _j.map (fun m => _y (Nat.xor full m)+(_j.length - 1)) =
      _u (prev ++ nxt) := by
    simpa [_j,full] using happend
  have _bm:_bI _j
      (_b2 none r (_d P 0).ncard st)=true :=
    (_dE _ _).2 hcombo_mem
  have hflag :
      (hasPrev && Nat.ble r (t+1) &&
        !_bI
          (_ae
            (if Nat.beq r 0 then 0 else
              if Nat.beq r 1 then (_d P 0).ncard
              else (_d P 0).ncard+st.s1)
            res.1)
          (if hasPrev then _gw _cV else [])) = false := by
    cases hasPrev with
    | false => simp
    | true =>
      have hr1:1 ≤ r:=(_eU rfl).1
      by_cases hrt:r ≤ t+1
      · have hm:=_kH rfl hr1 hrt
        rw [hs1,hresbelow, ← hverts]
        simp only [Bool.true_eq,if_true]
        rw [hm]
        simp
      · simp [Nat.ble_eq,hrt]
  let _K : _b7 := {
    depth:=t+1
    s1:=if Nat.beq t 0 then _j.length else st.s1
    s2:=if Nat.beq t 1 then _j.length else st.s2
    prevM:=Nat.shiftLeft ((Nat.shiftLeft 1 _j.length) - 1) prev.length
    below:=res.1
    outL:=res.2.1
    incL:=_u (prev ++ nxt)
    rps:=res.2.2.1
    pds:=res.2.2.2.1
    trs:=res.2.2.2.2.1
    tds:=res.2.2.2.2.2
  }
  refine ⟨_K, ?_, ?_⟩
  · change _dP lk r (_d P 0).ncard hasPrev
      (if hasPrev then _gw _cV else []) none st _j=some _K
    unfold _dP
    rw [_bm]
    simp only [Bool.not_true,Bool.false_eq_true,if_false]
    rw [_if,hl1]
    simp only [Bool.not_true,Bool.false_eq_true,if_false]
    rw [_bi,_jl,hinc,_m]
    change (match
      _j.foldl (fun acc m => match acc with
        | none => none
        | some il => _a5 (Nat.xor full m) il)
        (some (_u prev)) with
      | none => none
      | some ni0 => _)=some _K
    rw [hfold]
    dsimp only
    rw [_kO]
    simp only [Bool.false_eq_true,if_false]
    change (if
      (if Nat.beq (_d P 0).ncard 2 then
        Nat.ble (_y (Nat.xor (_b res.2.1 0)
          (Nat.land (_b res.2.1 0) (_b res.2.1 1))) +
          (6 - _b ((_u (prev ++ nxt)).take prev.length ++
            _j.map (fun m => _y (Nat.xor full m)+(_j.length - 1))) 1)) 1
      else
        Nat.ble (_y (Nat.xor (_b res.2.1 0)
          (Nat.land (_b res.2.1 0) (_b res.2.1 1))) +
          (6 - _b ((_u (prev ++ nxt)).take prev.length ++
            _j.map (fun m => _y (Nat.xor full m)+(_j.length - 1))) 1)) 1 ||
        Nat.ble (_y (Nat.xor (_b res.2.1 0)
          (Nat.land (_b res.2.1 0) (_b res.2.1 2))) +
          (6 - _b ((_u (prev ++ nxt)).take prev.length ++
            _j.map (fun m => _y (Nat.xor full m)+(_j.length - 1))) 2)) 1 ||
        Nat.ble (_y (Nat.xor (_b res.2.1 1)
          (Nat.land (_b res.2.1 1) (_b res.2.1 2))) +
          (6 - _b ((_u (prev ++ nxt)).take prev.length ++
            _j.map (fun m => _y (Nat.xor full m)+(_j.length - 1))) 2)) 1)
      then none else _)=some _K
    rw [hnewinc,hresout, ← hverts,hbadL0]
    simp only [Bool.false_eq_true,if_false]
    rw [hflag]
    simp only [Bool.false_eq_true,if_false]
    dsimp only [_K]
    rw [hverts, ← hresout]
  · change _S P _e r (t+1) _K
    unfold _S
    dsimp only [_K]
    rw [hns1,hns2,hresbelow,hresout,hlencombo,hverts]
    simp only [List.length_append,Nat.add_sub_cancel_right]
    refine ⟨True.intro,True.intro,True.intro, ?_,
      True.intro,True.intro,True.intro, ?_⟩
    · change Nat.shiftLeft ((Nat.shiftLeft 1 nxt.length) - 1) prev.length =
        Nat.shiftLeft ((Nat.shiftLeft 1 nxt.length) - 1)
          (prev.length+nxt.length - nxt.length)
      rw [Nat.add_sub_cancel_right]
    · simpa only [List.length_append,Nat.add_sub_cancel_right] using hresanti
def _ev:=_p.2.2.2.2.2.2.1
def _gB:=_p.2.2.2.2.2.2.2
set_option maxHeartbeats 0 in
theorem _gh (P:Type) [PartialOrder P] [Fintype P]
    (_cF:∀ s:Finset P,(s:Set P).Pairwise (fun a b => ¬ a ≤ b) → s.card≤3)
    (hno4:∀ a b c d:P,
      (¬ a ≤ b ∧ ¬ b ≤ a) → (¬ a ≤ c ∧ ¬ c ≤ a) → (¬ a ≤ d ∧ ¬ d ≤ a) →
      (¬ b ≤ c ∧ ¬ c ≤ b) → (¬ b ≤ d ∧ ¬ d ≤ b) → (¬ c ≤ d ∧ ¬ d ≤ c) → False)
    (_e:P → P → Prop) (r t:ℕ)
    (st:_b7) (hst:_S P _e r t st)
    (_jC:_I P _e r (t+1) ≠ []) :
    let prev := _k P _e r t
    let nxt := _I P _e r (t + 1)
    let n := prev.length
    let full := (Nat.shiftLeft 1 n) - 1
    let _j := nxt.map (_i prev)
    let sz := _j.length
    (if Nat.beq sz 1 then false
     else if Nat.beq sz 2 then
       _v (Nat.xor full (Nat.lor (_b _j 0) (_b _j 1))) st.rps
     else
       !Nat.beq (Nat.lor (Nat.lor (_b _j 0) (_b _j 1)) (_b _j 2)) full ||
       _v (Nat.xor full (Nat.lor (_b _j 0) (_b _j 1))) st.rps ||
       _v (Nat.xor full (Nat.lor (_b _j 0) (_b _j 2))) st.rps ||
       _v (Nat.xor full (Nat.lor (_b _j 1) (_b _j 2))) st.rps) = false := by
  classical
  let prev := _k P _e r t
  let nxt := _I P _e r (t + 1)
  let full := (Nat.shiftLeft 1 prev.length) - 1
  have _b9 (i : ℕ) : full.testBit i = decide (i < prev.length) := by
    simp [full,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one]
  have _dT (w : P) (hw : w ∈ nxt) : w ∈ _d P (t + 1) := by
    change w ∈ _U (_am prev _e)
      (_d P (t+1) ∩ _aa P r) at hw
    exact ((_aA _ _ _).mp hw).1
  have _fk (i:ℕ) (hi:i < prev.length) (w:P) (hw:w ∈ nxt) :
      ¬ w ≤ prev[i] := by
    have hx:prev[i] ∈ _bp P t ∩ _aa P r :=
      (_aJ P _e r t _).mp (List.getElem_mem hi)
    obtain ⟨q,hqt,hxq⟩:=hx.1
    have hwlayer:=_dT w hw
    intro hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · have _jD:=_cy P hwlayer hxq hlt
      omega
    · have hne : q ≠ t + 1 := by omega
      have hd:=_br P hne
      have hwq : w ∈ _d P q := by
        rw [heq]
        exact hxq
      exact Set.disjoint_left.mp hd hwq hwlayer
  have _dG (w1 w2:P) (hw1:w1 ∈ nxt) (hw2:w2 ∈ nxt)
      (hne : w1 ≠ w2) : ¬ w1 ≤ w2 ∧ ¬ w2 ≤ w1 := by
    constructor
    · exact _bB P (t+1) (_dT w1 hw1)
        (_dT w2 hw2) hne
    · exact _bB P (t+1) (_dT w2 hw2)
        (_dT w1 hw1) hne.symm
  have _bU (i:ℕ) (hi:i < prev.length) (w:P) (hw:w ∈ nxt)
      (hm:(_i prev w).testBit i=false) :
      ¬ prev[i] ≤ w ∧ ¬ w ≤ prev[i] := by
    have hb:=_fk i hi w hw
    have hn : ¬ ∃ hj : i < prev.length, prev[i] < w := by
      simpa [_aL] using hm
    constructor
    · intro hle
      have hne : prev[i] ≠ w := by
        intro he
        apply hb
        rw [← he]
      exact hn ⟨hi,lt_of_le_of_ne hle hne⟩
    · exact hb
  have hget (xs:List ℕ) (i:ℕ) (hi:i < xs.length) :
      _b xs i = xs[i] := by
    induction xs generalizing i with
    | nil => simp at hi
    | cons x xs ih =>
      cases i with
      | zero => rfl
      | succ i =>
        simp only [List.length_cons,Nat.succ_lt_succ_iff] at hi
        simpa [_b] using ih i hi
  obtain ⟨_,_,_,_,_bi,_,_,_ce⟩:=hst
  have hpairs:∀ idx < st.rps.length, ∃ b a,
      b < a∧a < prev.length ∧
      (∃ (hb:b < prev.length) (ha:a < prev.length),
        ¬ prev[b] ≤ prev[a] ∧ ¬ prev[a] ≤ prev[b]) ∧
      _b st.rps idx = Nat.lor (Nat.shiftLeft 1 b) (Nat.shiftLeft 1 a) := by
    intro idx _gg
    have hh:=_ce.2.1 idx _gg
    rw [_bi,_m] at hh
    obtain ⟨b,a,hba,ha,hab,hrp,_⟩:=hh
    exact ⟨b,a,hba,ha,hab,hrp⟩
  have pair_false (w1 w2:P) (hw1:w1 ∈ nxt) (hw2:w2 ∈ nxt)
      (hne:w1 ≠ w2) :
      _v
        (Nat.xor full (Nat.lor (_i prev w1) (_i prev w2)))
        st.rps = false := by
    cases hres:_v
        (Nat.xor full (Nat.lor (_i prev w1) (_i prev w2)))
        st.rps with
    | false => rfl
    | true =>
      obtain ⟨rp,hrp,hland⟩:=(_ga _ _).mp hres
      obtain ⟨idx,_gg,heq⟩:=List.mem_iff_getElem.mp hrp
      obtain ⟨b,a,hba,ha,hab,hr⟩:=hpairs idx _gg
      have hb:b < prev.length:=Nat.lt_trans hba ha
      have hrp_eq : rp = Nat.lor (Nat.shiftLeft 1 b) (Nat.shiftLeft 1 a) := by
        rw [← heq, ← hget st.rps idx _gg]
        exact hr
      rw [hrp_eq] at hland
      have hbits:=((OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z40 b a 0 hba).2 _).mp hland
      have hb1 : (_i prev w1).testBit b = false := by
        have hh:=hbits.1
        simp [Nat.testBit_xor,Nat.testBit_or,_b9,hb] at hh
        exact hh.1
      have hb2 : (_i prev w2).testBit b = false := by
        have hh:=hbits.1
        simp [Nat.testBit_xor,Nat.testBit_or,_b9,hb] at hh
        exact hh.2
      have ha1 : (_i prev w1).testBit a = false := by
        have hh:=hbits.2
        simp [Nat.testBit_xor,Nat.testBit_or,_b9,ha] at hh
        exact hh.1
      have ha2 : (_i prev w2).testBit a = false := by
        have hh:=hbits.2
        simp [Nat.testBit_xor,Nat.testBit_or,_b9,ha] at hh
        exact hh.2
      obtain ⟨_,_,hab1,hab2⟩:=hab
      exact False.elim
        (hno4 prev[b] prev[a] w1 w2
          ⟨hab1,hab2⟩ (_bU b hb w1 hw1 hb1) (_bU b hb w2 hw2 hb2)
          (_bU a ha w1 hw1 ha1) (_bU a ha w2 hw2 ha2)
          (_dG w1 w2 hw1 hw2 hne))
  have hnlen : nxt.length ≤ 3 := by
    have _iB :
        (_d P (t+1) ∩ _aa P r).ncard ≤
          (_d P (t+1)).ncard :=
      Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)
    have _kN:=_dF P _cF (t+1)
    change (_U (_am prev _e)
      (_d P (t+1) ∩ _aa P r)).length≤3
    rw [_ak]
    omega
  have _ac : nxt.Nodup := by
    change (_U (_am prev _e)
      (_d P (t+1) ∩ _aa P r)).Nodup
    exact _eG _ _
  have _dB (w1 w2 w3:P)
      (hw1:w1 ∈ nxt) (hw2:w2 ∈ nxt) (hw3:w3 ∈ nxt)
      (h12:w1 ≠ w2) (h13:w1 ≠ w3) (h23:w2 ≠ w3) :
      Nat.lor (Nat.lor (_i prev w1) (_i prev w2))
        (_i prev w3) = full := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi:i < prev.length
    · have hc :
          (_i prev w1).testBit i ||
            (_i prev w2).testBit i ||
            (_i prev w3).testBit i = true := by
        by_contra hh
        have h1 : (_i prev w1).testBit i = false := by
          cases h:(_i prev w1).testBit i with
          | false => rfl
          | true =>
            exfalso
            apply hh
            simp only [h,Bool.true_or]
        have h2 : (_i prev w2).testBit i = false := by
          cases h:(_i prev w2).testBit i with
          | false => rfl
          | true =>
            exfalso
            apply hh
            simp only [h,Bool.or_true,Bool.true_or]
        have h3 : (_i prev w3).testBit i = false := by
          cases h:(_i prev w3).testBit i with
          | false => rfl
          | true =>
            exfalso
            apply hh
            simp [h]
        exact hno4 prev[i] w1 w2 w3
          (_bU i hi w1 hw1 h1) (_bU i hi w2 hw2 h2)
          (_bU i hi w3 hw3 h3) (_dG w1 w2 hw1 hw2 h12)
          (_dG w1 w3 hw1 hw3 h13) (_dG w2 w3 hw2 hw3 h23)
      simpa [Nat.testBit_or,_b9,hi] using hc
    · simp [Nat.testBit_or,_b9,hi,_aL]
  change
    (if Nat.beq (nxt.map (_i prev)).length 1 then false
     else if Nat.beq (nxt.map (_i prev)).length 2 then
       _v (Nat.xor full
         (Nat.lor (_b (nxt.map (_i prev)) 0)
           (_b (nxt.map (_i prev)) 1))) st.rps
     else
       !Nat.beq (Nat.lor
         (Nat.lor (_b (nxt.map (_i prev)) 0)
           (_b (nxt.map (_i prev)) 1))
         (_b (nxt.map (_i prev)) 2)) full ||
       _v (Nat.xor full
         (Nat.lor (_b (nxt.map (_i prev)) 0)
           (_b (nxt.map (_i prev)) 1))) st.rps ||
       _v (Nat.xor full
         (Nat.lor (_b (nxt.map (_i prev)) 0)
           (_b (nxt.map (_i prev)) 2))) st.rps ||
       _v (Nat.xor full
         (Nat.lor (_b (nxt.map (_i prev)) 1)
           (_b (nxt.map (_i prev)) 2))) st.rps)=false
  cases hl:nxt with
  | nil =>
    exact False.elim (_jC hl)
  | cons w1 rest =>
    cases hr:rest with
    | nil =>
      simp [hl,hr,_b]
    | cons w2 rest2 =>
      cases hs:rest2 with
      | nil =>
        have hw1 : w1 ∈ nxt := by simp [hl, hr, hs]
        have hw2 : w2 ∈ nxt := by simp [hl, hr, hs]
        have h12 : w1 ≠ w2 := by
          have hh:=_ac
          simp [hl,hr,hs] at hh
          exact hh
        simpa [hl,hr,hs,_b] using pair_false w1 w2 hw1 hw2 h12
      | cons w3 rest3 =>
        cases hk:rest3 with
        | nil =>
          have hw1 : w1 ∈ nxt := by simp [hl, hr, hs, hk]
          have hw2 : w2 ∈ nxt := by simp [hl, hr, hs, hk]
          have hw3 : w3 ∈ nxt := by simp [hl, hr, hs, hk]
          have h12 : w1 ≠ w2 := by
            have hh:=_ac
            simp [hl,hr,hs,hk] at hh
            exact hh.1.1
          have h13 : w1 ≠ w3 := by
            have hh:=_ac
            simp [hl,hr,hs,hk] at hh
            exact hh.1.2
          have h23 : w2 ≠ w3 := by
            have hh:=_ac
            simp [hl,hr,hs,hk] at hh
            exact hh.2
          have hc:=_dB w1 w2 w3 hw1 hw2 hw3 h12 h13 h23
          have hp12:=pair_false w1 w2 hw1 hw2 h12
          have hp13:=pair_false w1 w3 hw1 hw3 h13
          have hp23:=pair_false w2 w3 hw2 hw3 h23
          simp only [hl,hr,hs,hk,List.map_cons,List.map_nil]
          change (!Nat.beq
            (Nat.lor (Nat.lor (_i prev w1) (_i prev w2))
              (_i prev w3)) full ||
            _v (Nat.xor full
              (Nat.lor (_i prev w1) (_i prev w2))) st.rps ||
            _v (Nat.xor full
              (Nat.lor (_i prev w1) (_i prev w3))) st.rps ||
            _v (Nat.xor full
              (Nat.lor (_i prev w2) (_i prev w3))) st.rps)=false
          rw [hc,hp12,hp13,hp23]
          simp
        | cons w4 rest4 =>
          simp [hl,hr,hs,hk] at hnlen
          omega
theorem _fl (P:Type) [PartialOrder P] [Fintype P]
    (_e:P → P → Prop) (q:ℕ) :
    let _a := _f P _e q
    let b := _c _a
    let n := b.length
    let incB (i : Nat) : Nat :=
      ((List.range n).filter (fun j =>
        !Nat.beq j i &&
        Nat.beq (Nat.land (Nat.shiftRight (_b b i) j) 1) 0 &&
        Nat.beq (Nat.land (Nat.shiftRight (_b b j) i) 1) 0)).length
    (∀ i m:ℕ, ∀ hi:i < _a.length,
      Nat.ble (Nat.xor (_b b i) (Nat.shiftLeft 1 i)+1) (Nat.shiftLeft 1 m)=true ↔
        ∀ j (hj:j < _a.length),_a[j] < _a[i] → j < m) ∧
    (∀ i (hi:i < _a.length),
      incB i = ({z : P | z ∈ _aa P q ∧ ¬ _a[i] ≤ z ∧ ¬ z ≤ _a[i]} : Set P).ncard) := by
  classical
  let _a := _f P _e q
  let b := _c _a
  let incB (i : Nat) : Nat :=
    ((List.range b.length).filter (fun j =>
      !Nat.beq j i &&
      Nat.beq (Nat.land (Nat.shiftRight (_b b i) j) 1) 0 &&
      Nat.beq (Nat.land (Nat.shiftRight (_b b j) i) 1) 0)).length
  change (∀ i m:ℕ, ∀ hi:i < _a.length,
      Nat.ble (Nat.xor (_b b i) (Nat.shiftLeft 1 i)+1)
          (Nat.shiftLeft 1 m)=true ↔
        ∀ j (hj:j < _a.length),_a[j] < _a[i] → j < m) ∧
    (∀ i (hi:i < _a.length),
      incB i=({z:P | z ∈ _aa P q ∧
        ¬ _a[i] ≤ z ∧ ¬ z ≤ _a[i]}:Set P).ncard)
  have _cf:b.length=_a.length:=_m _a
  have _ac:_a.Nodup:=_a7 P _e q
  have hget:∀ (xs:List Nat) (i:Nat) (hi:i < xs.length),
      _b xs i = xs[i] := by
    intro xs
    induction xs with
    | nil =>
        intro i hi
        simp at hi
    | cons x xs ih =>
        intro i hi
        cases i with
        | zero => rfl
        | succ i =>
            simp only [List.length_cons,Nat.succ_lt_succ_iff] at hi
            simpa [_b] using ih i hi
  have _iT (i j:Nat) (hi:i < _a.length) (hj:j < _a.length) :
      (_b b i).testBit j = true ↔ _a[j] ≤ _a[i] := by
    rw [show b=_c _a from rfl,_L _a hi]
    simp [hj]
  have _jm (i j:Nat) (hi:i < _a.length) :
      (Nat.xor (_b b i) (Nat.shiftLeft 1 i)).testBit j=true ↔
        ∃ hj : j < _a.length, _a[j] < _a[i] := by
    have hshift : (Nat.shiftLeft 1 i).testBit j = decide (j = i) := by
      change (1 <<< i).testBit j=_
      rw [Nat.shiftLeft_eq]
      simp [Nat.testBit_two_pow,eq_comm]
    change ((_b b i) ^^^ (Nat.shiftLeft 1 i)).testBit j=true ↔
      ∃ hj:j < _a.length,_a[j] < _a[i]
    rw [Nat.testBit_xor,hshift]
    by_cases hj:j < _a.length
    · by_cases hji:j=i
      · subst j
        have hb:(_b b i).testBit i=true :=
          (_iT i i hi hi).2 le_rfl
        simp [hb]
      · have hne : _a[j] ≠ _a[i] := by
          intro heq
          apply hji
          first
          | exact (_ac.getElem_inj_iff).mp heq
          | exact (_ac.getElem_inj_iff j i).mp heq
          | exact (_ac.getElem_inj_iff hj hi).mp heq
          | exact (_ac.getElem_inj_iff).mpr heq
          | exact (_ac.getElem_inj_iff j i).mpr heq
          | exact (_ac.getElem_inj_iff hj hi).mpr heq
          | simpa only [_ac.getElem_inj_iff] using heq
        have hlt : _a[j] < _a[i] ↔ _a[j] ≤ _a[i] := by
          constructor
          · exact le_of_lt
          · intro h
            exact lt_of_le_of_ne h hne
        have hb:=_iT i j hi hj
        cases hval:(_b b i).testBit j <;>
          simp [hji,hj,hlt,hval] at hb ⊢ <;> exact hb
    · have hb : (_b b i).testBit j = false := by
        rw [show b=_c _a from rfl,
          _L _a hi]
        simp [hj]
      have hji : j ≠ i := by
        intro h
        subst j
        exact hj hi
      simp [hb,hji,hj]
  have _kP (x m:Nat) :
      x < 2 ^ m ↔ ∀ j, m ≤ j → x.testBit j = false := by
    constructor
    · intro hx j hj
      have hxj : x < 2 ^ j := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hj)
      first
      | exact Nat.testBit_lt_two_pow hxj
      | exact Nat.testBit_lt_two_pow x j hxj
    · intro h
      have heq : x = x % 2 ^ m := by
        apply Nat.eq_of_testBit_eq
        intro j
        rw [Nat.testBit_mod_two_pow]
        by_cases hj:j < m
        · simp [hj]
        · have hj' : m ≤ j := by omega
          simp [hj,h j hj']
      rw [heq]
      exact Nat.mod_lt _ (pow_pos (by omega) _)
  constructor
  · intro i m hi
    rw [Nat.ble_eq]
    have hs : Nat.shiftLeft 1 m = 2 ^ m := by
      simp [Nat.shiftLeft_eq]
    rw [hs]
    have _lm:Nat.xor (_b b i) (Nat.shiftLeft 1 i)+1≤2 ^ m ↔
        Nat.xor (_b b i) (Nat.shiftLeft 1 i) < 2 ^ m := by omega
    rw [_lm,_kP]
    constructor
    · intro h j hj hlt
      by_contra hnot
      have hmj : m ≤ j := by omega
      have ht:=(_jm i j hi).2 ⟨hj,hlt⟩
      rw [h j hmj] at ht
      contradiction
    · intro h j hj
      cases hb:(Nat.xor (_b b i) (Nat.shiftLeft 1 i)).testBit j with
      | false => rfl
      | true =>
          obtain ⟨hj',hlt⟩:=(_jm i j hi).1 hb
          have:=h j hj' hlt
          omega
  · intro i hi
    let fl := (List.range b.length).filter (fun j =>
      !Nat.beq j i &&
      Nat.beq (Nat.land (Nat.shiftRight (_b b i) j) 1) 0 &&
      Nat.beq (Nat.land (Nat.shiftRight (_b b j) i) 1) 0)
    have _jA (j : Nat) : (!Nat.beq j i) = true ↔ j ≠ i := by
      constructor
      · intro h heq
        subst j
        simp at h
      · intro h
        cases he:Nat.beq j i with
        | false => rfl
        | true =>
            have heq:j=i:=Nat.eq_of_beq_eq_true he
            exact False.elim (h heq)
    have hfl (j:Nat) :
        j ∈ fl ↔ ∃ hj:j < _a.length,
          ¬ _a[i] ≤ _a[j] ∧ ¬ _a[j] ≤ _a[i] := by
      simp only [fl,List.mem_filter,List.mem_range,Bool.and_eq_true,_jA]
      rw [OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z6,OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z6]
      rw [_cf]
      constructor
      · rintro ⟨hj,⟨⟨hji,h1⟩,h2⟩⟩
        refine ⟨hj, ?_, ?_⟩
        · intro h
          have ht:=(_iT j i hj hi).2 h
          rw [h2] at ht
          contradiction
        · intro h
          have ht:=(_iT i j hi hj).2 h
          rw [h1] at ht
          contradiction
      · rintro ⟨hj,h1,h2⟩
        have hji : j ≠ i := by
          intro heq
          subst j
          exact h1 le_rfl
        have hb1 : (_b b i).testBit j = false := by
          cases hv:(_b b i).testBit j with
          | false => rfl
          | true => exact False.elim (h2 ((_iT i j hi hj).1 hv))
        have hb2 : (_b b j).testBit i = false := by
          cases hv:(_b b j).testBit i with
          | false => rfl
          | true => exact False.elim (h1 ((_iT j i hj hi).1 hv))
        exact ⟨hj,⟨⟨hji,hb1⟩,hb2⟩⟩
    have _kQ:fl.Nodup :=
      (List.nodup_range:(List.range b.length).Nodup).filter _
    let fs : Finset Nat := (Finset.range _a.length).filter
      (fun j => ∃ hj:j < _a.length,
        ¬ _a[i] ≤ _a[j] ∧ ¬ _a[j] ≤ _a[i])
    have hfin : fl.toFinset = fs := by
      ext j
      simp only [List.mem_toFinset,fs,Finset.mem_filter,Finset.mem_range]
      rw [hfl]
      constructor
      · rintro ⟨hj,h1,h2⟩
        exact ⟨hj,⟨hj,h1,h2⟩⟩
      · rintro ⟨hj,⟨_,h1,h2⟩⟩
        exact ⟨hj,h1,h2⟩
    have hinc : _b (_u _a) i = fs.card := by
      have _gg : i < (_u _a).length := by
        simpa [_dD] using hi
      rw [hget (_u _a) i _gg]
      simp only [_u,List.getElem_map,List.getElem_range]
      congr 1
      ext j
      simp only [Finset.mem_filter,Finset.mem_range,fs]
      constructor
      · rintro ⟨hj,⟨_,_,h1,h2⟩⟩
        exact ⟨hj,⟨hj,h1,h2⟩⟩
      · rintro ⟨hj,⟨_,h1,h2⟩⟩
        exact ⟨hj,⟨hi,hj,h1,h2⟩⟩
    have _gf : incB i = _b (_u _a) i := by
      change fl.length=_b (_u _a) i
      rw [hinc, ← hfin,List.toFinset_card_of_nodup _kQ]
    rw [_gf,_ax _a _ac hi]
    congr 1
    ext z
    simp only [Set.mem_setOf_eq]
    rw [_aG P _e q z]
theorem _d7 (P:Type) [PartialOrder P] [Fintype P]
    (_e:P → P → Prop)
    (r:ℕ) (hr:r=1∨r=2)
    (hM0:(_d P 0).ncard=2)
    (hbPrev_iff:∀ i (hi:i < (_f P _e (r - 1)).length),
      (_f P _e (r - 1))[i] ∈ _bp P (r - 1) ↔ i < (_bp P (r - 1)).ncard)
    (_bU :
      let _a := _f P _e (r - 1); let b := _c _a; let n := b.length
      let incB (i : Nat) : Nat := ((List.range n).filter (fun j => !Nat.beq j i &&
        Nat.beq (Nat.land (Nat.shiftRight (_b b i) j) 1) 0 &&
        Nat.beq (Nat.land (Nat.shiftRight (_b b j) i) 1) 0)).length
      (∀ i m:ℕ, ∀ hi:i < _a.length,
        Nat.ble (Nat.xor (_b b i) (Nat.shiftLeft 1 i)+1) (Nat.shiftLeft 1 m)=true ↔
          ∀ j (hj:j < _a.length),_a[j] < _a[i] → j < m) ∧
      (∀ i (hi:i < _a.length),
        incB i=({z:P | z ∈ _aa P (r - 1) ∧ ¬ _a[i] ≤ z ∧ ¬ z ≤ _a[i]}:Set P).ncard)) :
    let _a := _f P _e (r - 1)
    let b := _c _a
    let n := b.length
    let l1 := (List.range n).filter (fun i =>
      Nat.ble 2 i && Nat.ble (Nat.xor (_b b i) (Nat.shiftLeft 1 i)+1) 4)
    let _dp := if Nat.beq r 1 then 2 else 2 + l1.length
    let lrIn := if Nat.beq r 1 then l1 else
      (List.range n).filter (fun i =>
        Nat.ble _dp i && Nat.ble (Nat.xor (_b b i) (Nat.shiftLeft 1 i)+1) (Nat.shiftLeft 1 _dp))
    let incB (i : Nat) : Nat :=
      ((List.range n).filter (fun j =>
        !Nat.beq j i &&
        Nat.beq (Nat.land (Nat.shiftRight (_b b i) j) 1) 0 &&
        Nat.beq (Nat.land (Nat.shiftRight (_b b j) i) 1) 0)).length
    _dp=(_bp P (r - 1)).ncard ∧
    lrIn.Nodup ∧
    (∀ i,i ∈ lrIn ↔ ∃ hi:i < _a.length,_a[i] ∈ _d P r) ∧
    lrIn.length=(_d P r ∩ _aa P (r - 1)).ncard ∧
    (∀ i (hi:i < _a.length),
      incB i = ({z : P | z ∈ _aa P (r - 1) ∧ ¬ _a[i] ≤ z ∧ ¬ z ≤ _a[i]} : Set P).ncard) := by
  classical
  let _a := _f P _e (r - 1)
  let b := _c _a
  let n := b.length
  let l1 := (List.range n).filter (fun i =>
    Nat.ble 2 i && Nat.ble (Nat.xor (_b b i) (Nat.shiftLeft 1 i)+1) 4)
  let _dp := if Nat.beq r 1 then 2 else 2 + l1.length
  let lrIn := if Nat.beq r 1 then l1 else
    (List.range n).filter (fun i =>
      Nat.ble _dp i &&
        Nat.ble (Nat.xor (_b b i) (Nat.shiftLeft 1 i)+1) (Nat.shiftLeft 1 _dp))
  let incB (i : Nat) : Nat :=
    ((List.range n).filter (fun j =>
      !Nat.beq j i &&
      Nat.beq (Nat.land (Nat.shiftRight (_b b i) j) 1) 0 &&
      Nat.beq (Nat.land (Nat.shiftRight (_b b j) i) 1) 0)).length
  change _dp=(_bp P (r - 1)).ncard∧lrIn.Nodup ∧
    (∀ i,i ∈ lrIn ↔ ∃ hi:i < _a.length,_a[i] ∈ _d P r) ∧
    lrIn.length=(_d P r ∩ _aa P (r - 1)).ncard ∧
    ∀ i (hi:i < _a.length),
      incB i=({z:P | z ∈ _aa P (r - 1) ∧ ¬ _a[i] ≤ z ∧ ¬ z ≤ _a[i]}:Set P).ncard
  have hn:n=_a.length:=_m _a
  have hvnd:_a.Nodup:=_a7 P _e (r - 1)
  have hvH : ∀ i (hi : i < _a.length), _a[i] ∈ _aa P (r - 1) := by
    intro i hi
    exact (_aG P _e (r - 1) _a[i]).mp (List.getElem_mem hi)
  have hHindex : ∀ x ∈ _aa P (r - 1), ∃ j, ∃ hj : j < _a.length, _a[j] = x := by
    intro x hx
    have hm:x ∈ _a:=(_aG P _e (r - 1) x).mpr hx
    obtain ⟨j,hj,heq⟩:=List.mem_iff_getElem.mp hm
    exact ⟨j,hj,heq⟩
  have _gf:∀ (S:Set P) (fl:List ℕ),fl.Nodup →
      (∀ i,i ∈ fl ↔ ∃ hi:i < _a.length,_a[i] ∈ S) →
      fl.length = (S ∩ _aa P (r - 1)).ncard := by
    intro S fl hnd hiff
    have _gg : ∀ i, i ∈ fl.toFinset → i < _a.length := by
      intro i hi
      exact ((hiff i).mp (List.mem_toFinset.mp hi)).choose
    have hc : fl.toFinset.card = (S ∩ _aa P (r - 1)).toFinset.card := by
      apply Finset.card_bij (fun i hi => _a[i]'(_gg i hi))
      · intro i hi
        have hs:=(hiff i).mp (List.mem_toFinset.mp hi)
        have hs' : _a[i]'(_gg i hi) ∈ S := by
          obtain ⟨hi',hs'⟩:=hs
          simpa using hs'
        simpa using
          (show _a[i]'(_gg i hi) ∈ S ∩ _aa P (r - 1) from
            ⟨hs',hvH i (_gg i hi)⟩)
      · intro i hi j hj heq
        exact hvnd.getElem_inj_iff.mp heq
      · intro x hx
        have hx' : x ∈ S ∩ _aa P (r - 1) := by
          simpa using hx
        obtain ⟨i,hi,heq⟩:=hHindex x hx'.2
        have him : i ∈ fl := (hiff i).mpr ⟨hi, by simpa [heq] using hx'.1⟩
        refine ⟨i,List.mem_toFinset.mpr him, ?_⟩
        simpa using heq
    rw [Set.ncard_eq_toFinset_card]
    simpa [List.toFinset_card_of_nodup hnd] using hc
  have _h2 : ∃ suf, _a = _U _e (_d P 0) ++ suf := by
    obtain ⟨suf,hsuf,_⟩ :=
      _ab P _e (r - 1) 0 (Fintype.card P) (Nat.zero_le _)
    refine ⟨suf, ?_⟩
    simpa [_a,_f,_k,_T] using hsuf
  have hpLen : (_U _e (_d P 0)).length = 2 := by
    rw [_ak,hM0]
  have _c3 : ∀ i (hi : i < _a.length), i < 2 ↔ _a[i] ∈ _d P 0 := by
    intro i hi
    obtain ⟨suf,hsuf⟩:=_h2
    constructor
    · intro hi2
      have hip : i < (_U _e (_d P 0)).length := by omega
      have hm:(_U _e (_d P 0))[i] ∈ _d P 0 :=
        (_aA _e (_d P 0) _).mp (List.getElem_mem hip)
      have heq : _a[i] = (_U _e (_d P 0))[i]'hip := by
        simp [hsuf,hip]
      simpa [heq] using hm
    · intro hm
      have hmp:_a[i] ∈ _U _e (_d P 0) :=
        (_aA _e (_d P 0) _).mpr hm
      obtain ⟨j,hj,heq⟩:=List.mem_iff_getElem.mp hmp
      have hjv : j < _a.length := by
        rw [hsuf,List.length_append]
        omega
      have heq' : _a[j]'hjv = _a[i] := by
        simpa [hsuf,hj] using heq
      have hji:j=i:=hvnd.getElem_inj_iff.mp heq'
      omega
  have hl1nd : l1.Nodup := by
    exact (List.nodup_range:(List.range n).Nodup).filter _
  have hl1 : ∀ i, i ∈ l1 ↔ ∃ hi : i < _a.length, _a[i] ∈ _d P 1 := by
    intro i
    have _iD:i ∈ l1 ↔
        ∃ hi:i < _a.length,2 ≤ i ∧
          ∀ j (hj : j < _a.length), _a[j] < _a[i] → j < 2 := by
      simp only [l1,List.mem_filter,List.mem_range,Bool.and_eq_true,hn]
      constructor
      · rintro ⟨hi,hi2,hm⟩
        have hi2' : 2 ≤ i := by simpa [Nat.ble] using hi2
        have hm' := (_bU.1 i 2 hi).mp (by
          simpa [b,_a,Nat.shiftLeft_eq] using hm)
        exact ⟨hi,hi2',hm'⟩
      · rintro ⟨hi,hi2,hm⟩
        refine ⟨hi, ?_, ?_⟩
        · simpa [Nat.ble] using hi2
        · have hm' := (_bU.1 i 2 hi).mpr hm
          simpa [b,_a,Nat.shiftLeft_eq] using hm'
    rw [_iD]
    constructor
    · rintro ⟨hi,hi2,hlt⟩
      refine ⟨hi, ?_⟩
      rw [_iy]
      change _a[i] ∉ _d P 0 ∧
        ∀ z:P,z ∉ _d P 0 → ¬ z < _a[i]
      constructor
      · intro hm
        have:=(_c3 i hi).mpr hm
        omega
      · intro z hz hzi
        have hzH:z ∈ _aa P (r - 1) :=
          _bJ P (r - 1) _a[i] (hvH i hi) z (le_of_lt hzi)
        obtain ⟨j,hj,heq⟩:=hHindex z hzH
        have hj2 := hlt j hj (by simpa [heq] using hzi)
        exact hz (by simpa [heq] using (_c3 j hj).mp hj2)
    · rintro ⟨hi,hm⟩
      rw [_iy] at hm
      change _a[i] ∉ _d P 0 ∧
        ∀ z:P,z ∉ _d P 0 → ¬ z < _a[i] at hm
      refine ⟨hi, ?_, ?_⟩
      · by_contra h
        exact hm.1 ((_c3 i hi).mp (by omega))
      · intro j hj hji
        by_contra h
        exact hm.2 _a[j] (fun hz => h ((_c3 j hj).mpr hz)) hji
  have hl1card:l1.length=(_d P 1 ∩ _aa P (r - 1)).ncard :=
    _gf (_d P 1) l1 hl1nd hl1
  have hB0 : _bp P 0 = _d P 0 := by
    ext x
    simp only [_bp,Set.mem_setOf_eq]
    constructor
    · rintro ⟨q,hq,hx⟩
      have : q = 0 := by omega
      simpa [this] using hx
    · intro hx
      exact ⟨0,le_rfl,hx⟩
  have hB1 : _bp P 1 = _d P 0 ∪ _d P 1 := by
    ext x
    simp only [_bp,Set.mem_setOf_eq,Set.mem_union]
    constructor
    · rintro ⟨q,hq,hx⟩
      have : q = 0 ∨ q = 1 := by omega
      rcases this with rfl | rfl
      · exact Or.inl hx
      · exact Or.inr hx
    · rintro (hx | hx)
      · exact ⟨0, by omega, hx⟩
      · exact ⟨1,le_rfl,hx⟩
  have hrem1 : _ch P 1 = Set.univ \ _d P 0 := by
    rfl
  have hrem2 : _ch P 2 = (_bp P 1)ᶜ := by
    change _ch P 1 \ _d P 1=(_bp P 1)ᶜ
    rw [hrem1,hB1]
    ext x
    simp
  have hchar2:∀ x:P,x ∈ _d P 2 ↔
      x ∉ _bp P 1 ∧ ∀ z : P, z < x → z ∈ _bp P 1 := by
    intro x
    change (x ∈ _ch P 2 ∧ ∀ z ∈ _ch P 2, ¬ z < x) ↔ _
    rw [hrem2]
    simp only [Set.mem_compl_iff]
    constructor
    · rintro ⟨hx,hall⟩
      refine ⟨hx, ?_⟩
      intro z hzx
      by_contra hz
      exact hall z hz hzx
    · rintro ⟨hx,hall⟩
      refine ⟨hx, ?_⟩
      intro z hz hzx
      exact hz (hall z hzx)
  have hinc:∀ i (hi:i < _a.length),
      incB i = ({z : P | z ∈ _aa P (r - 1) ∧ ¬ _a[i] ≤ z ∧ ¬ z ≤ _a[i]} : Set P).ncard := by
    simpa [incB,n,b,_a] using _bU.2
  rcases hr with hr | hr
  · subst r
    have hb : _dp = (_bp P (1 - 1)).ncard := by
      simp [_dp,hB0,hM0]
    have hlr : lrIn = l1 := by simp [lrIn]
    refine ⟨hb, ?_, ?_, ?_,hinc⟩
    · simpa [hlr] using hl1nd
    · simpa [hlr] using hl1
    · simpa [hlr] using hl1card
  · subst r
    have _iB : _d P 1 ⊆ _aa P 1 := by
      intro x hx
      apply _bn P 1
      exact ⟨1,le_rfl,hx⟩
    have hint : _d P 1 ∩ _aa P 1 = _d P 1 := by
      exact Set.inter_eq_left.mpr _iB
    have hl1card' : l1.length = (_d P 1).ncard := by
      simpa [hint] using hl1card
    have hBcard : (_bp P 1).ncard = 2 + l1.length := by
      rw [hB1]
      rw [Set.ncard_union_eq (_br P (by decide : 0 ≠ 1))]
      rw [hM0, ← hl1card']
    have hb : _dp = (_bp P (2 - 1)).ncard := by
      simp [_dp,hBcard]
    have hneq21:Nat.beq 2 1=false:=rfl
    have hlrnd : lrIn.Nodup := by
      simp only [lrIn,hneq21,Bool.false_eq_true, ↓reduceIte]
      exact (List.nodup_range:(List.range n).Nodup).filter _
    have hlr:∀ i,i ∈ lrIn ↔
        ∃ hi : i < _a.length, _a[i] ∈ _d P 2 := by
      intro i
      have _iD:i ∈ lrIn ↔
          ∃ hi:i < _a.length,_dp ≤ i ∧
            ∀ j (hj : j < _a.length), _a[j] < _a[i] → j < _dp := by
        simp only [lrIn,hneq21,Bool.false_eq_true, ↓reduceIte,
          List.mem_filter,List.mem_range,Bool.and_eq_true,hn]
        constructor
        · rintro ⟨hi,hbi,hm⟩
          have hbi' : _dp ≤ i := by simpa [Nat.ble] using hbi
          exact ⟨hi,hbi',(_bU.1 i _dp hi).mp hm⟩
        · rintro ⟨hi,hbi,hm⟩
          refine ⟨hi, ?_,(_bU.1 i _dp hi).mpr hm⟩
          simpa [Nat.ble] using hbi
      rw [_iD]
      constructor
      · rintro ⟨hi,hbi,hlt⟩
        refine ⟨hi,(hchar2 _a[i]).mpr ⟨?_, ?_⟩⟩
        · intro hm
          have _gg := (hbPrev_iff i hi).mp (by simpa [_a] using hm)
          rw [← hb] at _gg
          omega
        · intro z hzi
          have hzH:z ∈ _aa P (2 - 1) :=
            _bJ P (2 - 1) _a[i] (hvH i hi) z (le_of_lt hzi)
          obtain ⟨j,hj,heq⟩:=hHindex z hzH
          have hjb : j < _dp := hlt j hj (by simpa [heq] using hzi)
          have hjB := (hbPrev_iff j hj).mpr (by simpa [← hb] using hjb)
          simpa [_a,heq] using hjB
      · rintro ⟨hi,hm⟩
        obtain ⟨hnot,hall⟩:=(hchar2 _a[i]).mp hm
        refine ⟨hi, ?_, ?_⟩
        · by_contra h
          apply hnot
          have hiB := (hbPrev_iff i hi).mpr (by simpa [← hb] using (show i < _dp by omega))
          simpa [_a] using hiB
        · intro j hj hji
          have hjB:_a[j] ∈ _bp P 1:=hall _a[j] hji
          have hjlt := (hbPrev_iff j hj).mp (by simpa [_a] using hjB)
          simpa [← hb] using hjlt
    refine ⟨hb,hlrnd,hlr, ?_,hinc⟩
    exact _gf (_d P 2) lrIn hlrnd hlr
theorem _g3 {P:Type} [Fintype P]
  (ls:List P) (F:P → Set P) :
  ({w:P | ∃ y ∈ ls,w ∈ F y}:Set P).ncard ≤
   (ls.map (fun y => (F y).ncard)).sum := by
 induction ls with
 | nil =>
   have hset : ({w : P | ∃ y ∈ ([] : List P), w ∈ F y} : Set P) = ∅ := by
    ext w
    simp
   simp only [hset,Set.ncard_empty,List.map_nil,List.sum_nil,le_refl]
 | cons y ys ih =>
   have hset :
     ({w:P | ∃ z ∈ y :: ys,w ∈ F z}:Set P) =
      F y ∪ {w : P | ∃ z ∈ ys, w ∈ F z} := by
    ext w
    simp only [Set.mem_setOf_eq,List.mem_cons,Set.mem_union]
    constructor
    ·rintro ⟨z,hz,hw⟩
     rcases hz with rfl | hz
     ·exact Or.inl hw
     ·exact Or.inr ⟨z,hz,hw⟩
    ·rintro (hw | ⟨z,hz,hw⟩)
     ·exact ⟨y,Or.inl rfl,hw⟩
     ·exact ⟨z,Or.inr hz,hw⟩
   rw [hset,List.map_cons,List.sum_cons]
   exact le_trans (Set.ncard_union_le _ _) (Nat.add_le_add_left ih _)
theorem _dl (P:Type) [PartialOrder P] [Fintype P]
    (hbiUnion:∀ (ls:List P) (F:P → Set P),
      ({w:P | ∃ y ∈ ls,w ∈ F y}:Set P).ncard ≤
        (ls.map (fun y => (F y).ncard)).sum)
    (hconst:∀ (ls:List P) (f:P → ℕ) (B:ℕ),
      (∀ y ∈ ls,f y ≤ B) → (ls.map f).sum ≤ ls.length * B)
    (_cP:∀ x:P,({y:P | ¬ x ≤ y ∧ ¬ y ≤ x}:Set P).ncard≤6)
    (r:ℕ) (hr:r=1∨r=2)
    (lr_list:List P)
    (_ac:lr_list.Nodup)
    (_bm:∀ y,y ∈ lr_list ↔ y ∈ _d P r ∩ _aa P (r - 1)) :
    let _cz := _aa P (r - 1)
    let _eV := _bp P (r - 1)
    let Lout := _d P r \ _cz
    let k := Lout.ncard
    let _dx := _cz.ncard - _eV.ncard
    let _fT (y : P) : ℕ :=
      ({z:P | z ∈ _cz ∧ ¬ y ≤ z ∧ ¬ z ≤ y}:Set P).ncard
    (_aa P r).ncard ≤ _cz.ncard+k +
      (if 1 ≤ k then k * (7 - _dx - k) else 0) +
      (lr_list.map (fun y => 6 - _fT y - k)).sum := by
  classical
  let _cz := _aa P (r - 1)
  let _eV := _bp P (r - 1)
  let Lout := _d P r \ _cz
  let k := Lout.ncard
  let _dx := _cz.ncard - _eV.ncard
  let _fT (y : P) : ℕ :=
    ({z:P | z ∈ _cz ∧ ¬ y ≤ z ∧ ¬ z ≤ y}:Set P).ncard
  let Wrest : Set P := _aa P r \ (_cz ∪ Lout)
  let Out (y : P) : Set P := {w ∈ Wrest | ¬ y ≤ w ∧ ¬ w ≤ y}
  let Bad (y : P) : Set P := {z : P | ¬ y ≤ z ∧ ¬ z ≤ y}
  have hBsub:_eV ⊆ _cz:=_bn P (r - 1)
  have hBdecomp:∀ x:P,
      x ∈ _bp P r ↔ x ∈ _eV ∨ x ∈ _d P r := by
    intro x
    change (∃ q ≤ r,x ∈ _d P q) ↔
      (∃ q ≤ r - 1,x ∈ _d P q)∨x ∈ _d P r
    constructor
    · rintro ⟨q,hq,hx⟩
      by_cases hqr:q=r
      · exact Or.inr (hqr ▸ hx)
      · left
        exact ⟨q, by omega, hx⟩
    · rintro (⟨q,hq,hx⟩ | hx)
      · exact ⟨q, by omega, hx⟩
      · exact ⟨r,le_rfl,hx⟩
  have hpack:∀ (A B C S:Set P),
      Disjoint A B → Disjoint (A ∪ B) C → A ∪ B ∪ C ⊆ S →
      A.ncard + B.ncard + C.ncard ≤ S.ncard := by
    intro A B C S hab habc _iB
    have hm:=Set.ncard_mono _iB
    rw [Set.ncard_union_eq habc,Set.ncard_union_eq hab] at hm
    exact hm
  have hpartPrev : (_cz \ _eV).ncard + _eV.ncard = _cz.ncard := by
    have hd : Disjoint (_cz \ _eV) _eV := by
      apply Set.disjoint_left.mpr
      intro x hx hb
      exact hx.2 hb
    have heq : (_cz \ _eV) ∪ _eV = _cz := by
      ext x
      simp only [Set.mem_union,Set.mem_diff]
      constructor
      · rintro (⟨hx,_⟩ | hx)
        · exact hx
        · exact hBsub hx
      · intro hx
        by_cases hb:x ∈ _eV
        · exact Or.inr hb
        · exact Or.inl ⟨hx,hb⟩
    have hc:=Set.ncard_union_eq hd
    rw [heq] at hc
    exact hc.symm
  have hprev_rem : (_cz \ _eV).ncard = _dx := by
    dsimp [_dx]
    omega
  have _dG:∀ y z:P,y ∈ _d P r → z ∈ _d P r →
      y ≠ z → ¬ y ≤ z := by
    intro y z hy hz hne
    exact _bB P r hy hz hne
  have hout_incomp:∀ y ∈ Lout, ∀ z ∈ _cz \ _eV,
      ¬ y ≤ z ∧ ¬ z ≤ y := by
    intro y hy z hz
    have hyLayer:y ∈ _d P r:=hy.1
    have hyNot:y ∉ _cz:=hy.2
    have hnotyz : ¬ y ≤ z := by
      intro hyz
      exact hyNot (_bJ P (r - 1) z hz.1 y hyz)
    have hnotzy : ¬ z ≤ y := by
      intro hzy
      have hne : z ≠ y := by
        intro he
        exact hyNot (he ▸ hz.1)
      have hlt:z < y:=lt_of_le_of_ne hzy hne
      obtain ⟨s,_,hs⟩:=_dq P z
      have hsr:s < r:=_cy P hs hyLayer hlt
      apply hz.2
      change ∃ q ≤ r - 1,z ∈ _d P q
      exact ⟨s, by omega, hs⟩
    exact ⟨hnotyz,hnotzy⟩
  have hin_bound : ∀ y ∈ lr_list, (Out y).ncard ≤ 6 - _fT y - k := by
    intro y hy
    have hy' := (_bm y).mp hy
    let I : Set P := {z : P | z ∈ _cz ∧ ¬ y ≤ z ∧ ¬ z ≤ y}
    have hd1 : Disjoint I Lout := by
      apply Set.disjoint_left.mpr
      intro z hz hzout
      exact hzout.2 hz.1
    have hd2 : Disjoint (I ∪ Lout) (Out y) := by
      apply Set.disjoint_left.mpr
      intro z hz ho
      rcases hz with hz | hz
      · exact ho.1.2 (Or.inl hz.1)
      · exact ho.1.2 (Or.inr hz)
    have _iB : I ∪ Lout ∪ Out y ⊆ Bad y := by
      intro z hz
      rcases hz with (hz | hz) | hz
      · exact ⟨hz.2.1,hz.2.2⟩
      · have hne : y ≠ z := by
          intro he
          exact hz.2 (he ▸ hy'.2)
        exact ⟨_dG y z hy'.1 hz.1 hne,
          _dG z y hz.1 hy'.1 hne.symm⟩
      · exact ⟨hz.2.1,hz.2.2⟩
    have hp:=hpack I Lout (Out y) (Bad y) hd1 hd2 _iB
    have ht:(Bad y).ncard≤6:=_cP y
    have hi:I.ncard=_fT y:=rfl
    change (Out y).ncard≤6 - _fT y - k
    dsimp [k] at *
    omega
  have hout_bound : ∀ y ∈ Lout, (Out y).ncard ≤ 7 - _dx - k := by
    intro y hy
    let A : Set P := _cz \ _eV
    let J : Set P := Lout \ {y}
    have hjpart : J.ncard + 1 = k := by
      have hd : Disjoint J ({y} : Set P) := by
        apply Set.disjoint_left.mpr
        intro z hz hzy
        exact hz.2 hzy
      have heq : J ∪ ({y} : Set P) = Lout := by
        ext z
        simp only [Set.mem_union,Set.mem_diff,Set.mem_singleton_iff]
        constructor
        · rintro (⟨hz,_⟩ | rfl)
          · exact hz
          · exact hy
        · intro hz
          by_cases hzy:z=y
          · exact Or.inr hzy
          · exact Or.inl ⟨hz,hzy⟩
      have hc:=Set.ncard_union_eq hd
      rw [heq] at hc
      simpa [k] using hc.symm
    have hd1 : Disjoint A J := by
      apply Set.disjoint_left.mpr
      intro z hz hj
      exact hj.1.2 hz.1
    have hd2 : Disjoint (A ∪ J) (Out y) := by
      apply Set.disjoint_left.mpr
      intro z hz ho
      rcases hz with hz | hz
      · exact ho.1.2 (Or.inl hz.1)
      · exact ho.1.2 (Or.inr hz.1)
    have _iB : A ∪ J ∪ Out y ⊆ Bad y := by
      intro z hz
      rcases hz with (hz | hz) | hz
      · exact hout_incomp y hy z hz
      · have hne : y ≠ z := by
          intro he
          apply hz.2
          simpa [he]
        exact ⟨_dG y z hy.1 hz.1.1 hne,
          _dG z y hz.1.1 hy.1 hne.symm⟩
      · exact ⟨hz.2.1,hz.2.2⟩
    have hp:=hpack A J (Out y) (Bad y) hd1 hd2 _iB
    have ht:(Bad y).ncard≤6:=_cP y
    have ha:A.ncard=_dx:=hprev_rem
    omega
  let Uout : Set P := {w : P | ∃ y ∈ Lout, w ∈ Out y}
  let Uin : Set P := {w : P | ∃ y ∈ lr_list, w ∈ Out y}
  have _dB : _aa P r ⊆ _cz ∪ Lout ∪ Uout ∪ Uin := by
    intro w hw
    by_cases hwh:w ∈ _cz
    · exact Or.inl (Or.inl (Or.inl hwh))
    by_cases hwo:w ∈ Lout
    · exact Or.inl (Or.inl (Or.inr hwo))
    have hwl : w ∉ _d P r := by
      intro hwl
      exact hwo ⟨hwl,hwh⟩
    have hwBprev : w ∉ _eV := by
      intro hb
      exact hwh (hBsub hb)
    have hwB : w ∉ _bp P r := by
      intro hb
      rcases (hBdecomp w).mp hb with hb | hb
      · exact hwBprev hb
      · exact hwl hb
    have hnall : ¬ ∀ x ∈ _bp P r, x < w := by
      change w ∈ _bp P r ∨ ¬ (∀ x ∈ _bp P r,x < w) at hw
      exact hw.resolve_left hwB
    have hex : ∃ y ∈ _d P r, ¬ y < w := by
      by_contra hn
      apply hnall
      intro x hx
      rcases (hBdecomp x).mp hx with hx | hx
      · exact _er P (r - 1) x hx w hwh
      · by_contra hlt
        exact hn ⟨x,hx,hlt⟩
    obtain ⟨y,hy,hynlt⟩:=hex
    have hnotwy : ¬ w ≤ y := by
      intro hwy
      have hne : w ≠ y := by
        intro he
        exact hwl (he ▸ hy)
      have hlt:w < y:=lt_of_le_of_ne hwy hne
      obtain ⟨s,_,hs⟩:=_dq P w
      have hsr:s < r:=_cy P hs hy hlt
      apply hwBprev
      change ∃ q ≤ r - 1,w ∈ _d P q
      exact ⟨s, by omega, hs⟩
    have hnotyw : ¬ y ≤ w := by
      intro hyw
      have hne : y ≠ w := by
        intro he
        exact hwl (he ▸ hy)
      exact hynlt (lt_of_le_of_ne hyw hne)
    have hwrest : w ∈ Wrest := ⟨hw, by
      rintro (hh | ho)
      · exact hwh hh
      · exact hwo ho⟩
    have hwout:w ∈ Out y:=⟨hwrest,hnotyw,hnotwy⟩
    by_cases hyh:y ∈ _cz
    · exact Or.inr ⟨y,(_bm y).mpr ⟨hy,hyh⟩,hwout⟩
    · exact Or.inl (Or.inr ⟨y,⟨hy,hyh⟩,hwout⟩)
  have hsum_mono:∀ (ls:List P) (f g:P → ℕ),
      (∀ y ∈ ls, f y ≤ g y) → (ls.map f).sum ≤ (ls.map g).sum := by
    intro ls
    induction ls with
    | nil =>
        intro f g h
        simp
    | cons a as ih =>
        intro f g h
        have ha : f a ≤ g a := h a (by simp)
        have hs:(as.map f).sum≤(as.map g).sum :=
          ih f g (by
            intro y hy
            exact h y (by simp [hy]))
        simp only [List.map_cons,List.sum_cons]
        omega
  have huin:Uin.ncard ≤
      (lr_list.map (fun y => 6 - _fT y - k)).sum := by
    have h1:=hbiUnion lr_list Out
    have h2:=hsum_mono lr_list (fun y => (Out y).ncard)
      (fun y => 6 - _fT y - k) hin_bound
    exact le_trans h1 h2
  let lout_list := _U (fun _ _ : P => False) Lout
  have hlout_mem : ∀ y, y ∈ lout_list ↔ y ∈ Lout := by
    intro y
    exact _aA (fun _ _:P => False) Lout y
  have hlout_len : lout_list.length = k := by
    exact _ak (fun _ _:P => False) Lout
  have hUout_eq : Uout = {w : P | ∃ y ∈ lout_list, w ∈ Out y} := by
    ext w
    simp only [Uout,Set.mem_setOf_eq]
    constructor
    · rintro ⟨y,hy,hw⟩
      exact ⟨y,(hlout_mem y).mpr hy,hw⟩
    · rintro ⟨y,hy,hw⟩
      exact ⟨y,(hlout_mem y).mp hy,hw⟩
  have huout:Uout.ncard ≤
      (if 1 ≤ k then k * (7 - _dx - k) else 0) := by
    by_cases hk:1 ≤ k
    · rw [if_pos hk,hUout_eq]
      have h1:=hbiUnion lout_list Out
      have h2:=hconst lout_list (fun y => (Out y).ncard)
        (7 - _dx - k) (by
          intro y hy
          exact hout_bound y ((hlout_mem y).mp hy))
      rw [hlout_len] at h2
      exact le_trans h1 h2
    · have hk0 : k = 0 := by omega
      have hnil : lout_list = [] := by
        apply List.eq_nil_of_length_eq_zero
        omega
      have _gC : Uout = ∅ := by
        rw [hUout_eq,hnil]
        ext w
        simp
      rw [if_neg hk,_gC]
      simp
  have hc:=Set.ncard_mono _dB
  have hc1:=Set.ncard_union_le (_cz ∪ Lout ∪ Uout) Uin
  have hc2:=Set.ncard_union_le (_cz ∪ Lout) Uout
  have hc3:=Set.ncard_union_le _cz Lout
  change (_aa P r).ncard ≤ _cz.ncard+k +
      (if 1 ≤ k then k * (7 - _dx - k) else 0) +
      (lr_list.map (fun y => 6 - _fT y - k)).sum
  dsimp [k] at *
  omega
end PB
namespace FC
def _y (m:Nat):Nat :=
 (Nat.land m 1)+(Nat.land (Nat.shiftRight m 1) 1)+(Nat.land (Nat.shiftRight m 2) 1)+(Nat.land (Nat.shiftRight m 3) 1) +
 (Nat.land (Nat.shiftRight m 4) 1)+(Nat.land (Nat.shiftRight m 5) 1)+(Nat.land (Nat.shiftRight m 6) 1)+(Nat.land (Nat.shiftRight m 7) 1) +
 (Nat.land (Nat.shiftRight m 8) 1)+(Nat.land (Nat.shiftRight m 9) 1)+(Nat.land (Nat.shiftRight m 10) 1)+(Nat.land (Nat.shiftRight m 11) 1) +
 (Nat.land (Nat.shiftRight m 12) 1)+(Nat.land (Nat.shiftRight m 13) 1)+(Nat.land (Nat.shiftRight m 14) 1)+(Nat.land (Nat.shiftRight m 15) 1)
def _b:List Nat → Nat → Nat
 | [],_ => 0
 | x :: _,0 => x
 | _ :: xs,i+1 => _b xs i
def _aU:List Nat → Nat
 | [] => 1
 | x :: xs => Nat.lor (Nat.land x 65535) (Nat.shiftLeft (_aU xs) 16)
inductive BST where
 | lf:BST
 | nd:BST → Nat → BST → BST
def _cA (k:Nat):BST → Bool
 | BST.lf => false
 | BST.nd l x r =>
  if Nat.beq k x then true
  else if Nat.ble k x then _cA k l
  else _cA k r
def _cR:List BST → Nat → BST
 | [],_ => BST.lf
 | b :: _,0 => b
 | _ :: bs,i+1 => _cR bs i
def _ba (x:Nat):List Nat → List Nat
 | [] => [x]
 | y :: ys =>
  if Nat.beq x y then y :: ys
  else if Nat.ble x y then x :: y :: ys
  else y :: _ba x ys
def _aj:List Nat → List Nat
 | [] => []
 | x :: xs => _ba x (_aj xs)
def _ah (mask:Nat):Nat → List Nat → List (Nat × Nat)
 | _,[] => []
 | i,b :: bs =>
  if Nat.beq (Nat.land (Nat.shiftRight mask i) 1) 1 then
   (i,b) :: _ah mask (i+1) bs
  else _ah mask (i+1) bs
def _dt (a ba:Nat):List (Nat × Nat) → Bool
  | [] => true
  | (b,bb) :: rest =>
    (Nat.beq (Nat.land (Nat.shiftRight bb a) 1) 1 ||
     Nat.beq (Nat.land (Nat.shiftRight ba b) 1) 1) &&
    _dt a ba rest
def _aw:List (Nat × Nat) → Bool
 | [] => true
 | (a,ba) :: rest => _dt a ba rest && _aw rest
def _G (below:List Nat) (mask:Nat):Bool :=
 _aw (_ah mask 0 below)
def _a4:List Nat → Nat → Nat → List Nat
 | [],_,_ => []
 | x :: xs,0,mask => Nat.lor x mask :: xs
 | x :: xs,i+1,mask => x :: _a4 xs i mask
def _dm (_ju:Nat):Nat → Nat → List Nat → List Nat
 | 0,_,_ => []
 | rem+1,v,below =>
  Nat.xor (Nat.land (_b below v) _ju) (Nat.shiftLeft 1 v) ::
   _dm _ju rem (v+1) below
def _af (below:List Nat):Nat → Nat → List Nat → List Nat
 | 0,_,acc => acc
 | rem+1,v,acc =>
  let mv  := Nat.xor (_b below v) (Nat.shiftLeft 1 v)
  let mv1 := Nat.xor (_b below (v - 1)) (Nat.shiftLeft 1 (v - 1))
  let acc' := if Nat.beq mv mv1 then _a4 acc v (Nat.shiftLeft 1 (v - 1)) else acc
  _af below rem (v+1) acc'
def _aB (rB s0 s1 s2 _g:Nat) (below:List Nat):List Nat :=
 let _ju := (Nat.shiftLeft 1 _g) - 1
 let req0 := _dm _ju _g 0 below
 let req1 := if Nat.ble 2 _g then _a4 req0 1 1 else req0
 let req2 := if Nat.beq s0 3 && Nat.ble 3 _g then _a4 req1 2 2 else req1
 let req3 := if Nat.ble 1 rB then
  let lim1 := if Nat.ble _g (s0 + s1) then _g else s0 + s1
  _af below (lim1 - (s0+1)) (s0+1) req2
 else req2
 if Nat.ble 2 rB then
  let lim2 := if Nat.ble _g (s0 + s1 + s2) then _g else s0 + s1 + s2
  _af below (lim2 - (s0+s1+1)) (s0+s1+1) req3
 else req3
def _aV (useSlack:Bool) (full _g u:Nat) (below _t _aK incL:List Nat) :
    Nat → Nat → List Nat → List Nat
  | 0,_,req => req
  | rem+1,v,req =>
    let req' :=
      if Nat.beq u v || Nat.beq (Nat.land (Nat.shiftRight (_b below v) u) 1) 1 then req
      else
        let dm := Nat.land (_b _t v) (Nat.xor full (_b _t u))
        let dp := Nat.land (_b _aK u) (Nat.xor full (_b _aK v))
        let slV := if useSlack then 6 - _b incL v else 0
        let bad := Nat.ble (_y dm + _y dp + slV) 1 ||
                   (Nat.beq slV 0 && Nat.beq dm 0 && _G below dp) ||
                   (Nat.beq slV 0 && Nat.beq dp 0 && _G below dm)
        if bad then _a4 req u (Nat.shiftLeft 1 v) else req
    _aV useSlack full _g u below _t _aK incL rem (v+1) req'
def _ag (useSlack:Bool) (full _g:Nat) (below _t _aK incL:List Nat) :
  Nat → Nat → List Nat → List Nat
 | 0,_,req => req
 | rem+1,u,req =>
  let req' := _aV useSlack full _g u below _t _aK incL _g 0 req
  _ag useSlack full _g below _t _aK incL rem (u+1) req'
def _gD (v:Nat):List (List Nat) → List (List Nat)
 | [] => []
 | p :: ps => (v :: p) :: _gD v ps
def _ek (b:Nat) (req:List Nat) (_C:Nat)
  (recFn:Nat → List (List Nat)):Nat → Nat → List (List Nat)
 | 0,_ => []
 | rem+1,v =>
  let rv := _b req v
  let rest := _ek b req _C recFn rem (v + 1)
  if Nat.beq (Nat.land (Nat.shiftRight _C v) 1) 0 && Nat.beq (Nat.land _C rv) rv then
   _gD v (recFn (Nat.lor _C (Nat.shiftLeft 1 v))) ++ rest
  else rest
def _aX:Nat → Nat → List Nat → Nat → List (List Nat)
 | 0,_,_,_ => [[]]
 | fuel+1,b,req,_C => _ek b req _C (_aX fuel b req) b 0
def _a1 (_Z _c0:Nat):Nat → List Nat → List Nat
 | _,[] => []
 | v,bv :: bs =>
  if Nat.ble (v+1) _Z || !Nat.beq (Nat.land bv _c0) _c0 then
   v :: _a1 _Z _c0 (v+1) bs
  else _a1 _Z _c0 (v+1) bs
def _bu (bv:Nat):Nat → List Nat → Nat → Nat
 | _,[],acc => acc
 | idx,_j0 :: rest,acc =>
  let acc' := if Nat.beq (Nat.land (Nat.shiftRight bv _j0) 1) 1 then
   Nat.lor acc (Nat.shiftLeft 1 idx)
  else acc
  _bu bv (idx+1) rest acc'
def _fm (below keep:List Nat):List Nat → List Nat
 | [] => []
 | _kF :: rest => _bu (_b below _kF) 0 keep 0 :: _fm below keep rest
def _ae (_Z:Nat) (below:List Nat):List Nat :=
 let _c0 := (Nat.shiftLeft 1 _Z) - 1
 let keep := _a1 _Z _c0 0 below
 _fm below keep keep
def _bZ (origDone curDone:Nat):Nat → List Nat → Nat
 | _,[] => curDone
 | i,b :: bs =>
  let reqI := Nat.xor b (Nat.shiftLeft 1 i)
  let curDone' := if Nat.beq (Nat.land reqI origDone) reqI then Nat.lor curDone (Nat.shiftLeft 1 i) else curDone
  _bZ origDone curDone' (i+1) bs
def _bx:Nat → Nat → List Nat → Nat
 | 0,done,_ => done
 | k+1,done,below => _bx k (_bZ done done 0 below) below
def _ca (t:Nat) (below:List Nat):List Nat :=
 let done := _bx (t + 1) 0 below
 below.take (_y done)
def _cS (b:List Nat):Nat → List BST → Bool
 | _,[] => true
 | done,bst :: rest =>
  let done' := _bZ done done 0 b
  let hp := b.take (_y done')
  _cA (_aU hp) bst && _cS b done' rest
def _bV (survBST:BST) (prefBSTs:List BST):List (List Nat) → Bool
 | [] => true
 | b :: bs =>
  _cA (_aU b) survBST &&
  _cS b 0 prefBSTs &&
  _bV survBST prefBSTs bs
def _bw (survBST:BST) (prefBSTs:List BST) (_bG:List (List Nat)):Bool :=
 Nat.beq prefBSTs.length 16 && _bV survBST prefBSTs _bG
def _ej (leafKind inc0 inc1:Nat):Bool :=
 if Nat.beq leafKind 3 then Nat.ble inc0 3 && Nat.ble inc1 3
 else if Nat.beq leafKind 4 then Nat.ble inc0 4 && Nat.ble inc1 4 && (Nat.ble 4 inc0 || Nat.ble 4 inc1)
 else if Nat.beq leafKind 5 then Nat.ble 5 inc0 || Nat.ble 5 inc1
 else true
def _ew:List Nat → Bool
 | [] => true
 | m :: ms => !Nat.beq (Nat.land m 3) 3 && _ew ms
def _hy:List Nat → Bool
 | [] => false
 | m :: ms => Nat.beq (Nat.land m 3) 3 || _hy ms
def _bL (rB depth leafKind:Nat) (_j:List Nat):Bool :=
 if Nat.beq rB 0 || !Nat.beq depth 0 || Nat.beq leafKind 0 then true
 else
  let sz := _j.length
  if Nat.beq leafKind 1 then Nat.ble sz 2
  else if Nat.beq leafKind 2 then Nat.beq sz 3 && _ew _j
  else Nat.beq sz 3 && _hy _j
def _a3:Nat → List Nat → List Nat
 | _,[] => []
 | i,b :: bs => Nat.xor b (Nat.shiftLeft 1 i) :: _a3 (i+1) bs
def _cW (full x ltx outx:Nat) (below _t outL:List Nat):Nat → Nat → Bool
  | 0,_ => false
  | rem+1,y =>
    if Nat.beq ltx (_b _t y) &&
       _G below (Nat.land outx (Nat.xor full (_b outL y))) &&
       _G below (Nat.land (_b outL y) (Nat.xor full outx)) then true
    else _cW full x ltx outx below _t outL rem (y+1)
def _ct (full _g:Nat) (below _t outL:List Nat):Nat → Nat → Bool
 | 0,_ => false
 | rem+1,x =>
  if _cW full x (_b _t x) (_b outL x) below _t outL (_g - (x+1)) (x+1) then true
  else _ct full _g below _t outL rem (x+1)
def _cX (full x ltx outx:Nat) (below _t outL incL:List Nat):Nat → Nat → Bool
  | 0,_ => false
  | rem+1,y =>
    if Nat.beq (_b incL y) 6 &&
       Nat.beq outx (_b outL y) &&
       _G below (Nat.land ltx (Nat.xor full (_b _t y))) &&
       _G below (Nat.land (_b _t y) (Nat.xor full ltx)) then true
    else _cX full x ltx outx below _t outL incL rem (y+1)
def _bH (full n:Nat) (below _t outL incL:List Nat):Nat → Nat → Bool
  | 0,_ => false
  | rem+1,x =>
    if Nat.beq (_b incL x) 6 &&
       _cX full x (_b _t x) (_b outL x) below _t outL incL (n - (x+1)) (x+1) then true
    else _bH full n below _t outL incL rem (x+1)
def _bt (sm:Nat):Nat → List Nat → Bool
 | _,[] => true
 | w,ltw :: rest =>
  (if Nat.beq (Nat.land (Nat.shiftRight sm w) 1) 1 then true else Nat.beq (Nat.land ltw sm) sm) &&
  _bt sm (w+1) rest
def _bT (n:Nat) (_t:List Nat):Nat → Nat → Bool
 | 0,_ => false
 | rem+1,sm =>
  if Nat.ble (_y sm+1) n && _bt sm 0 _t then true
  else _bT n _t rem (sm+1)
def _cm (t:Nat):Nat → Nat → List Nat
 | 0,_ => []
 | rem+1,i =>
  if Nat.beq (Nat.land (Nat.shiftRight t i) 1) 1 then i :: _cm t rem (i+1)
  else _cm t rem (i+1)
def _hz (k:Nat) (_t outL:List Nat):List Nat → Bool
 | [] => false
 | c :: cs =>
  Nat.beq (Nat.land (Nat.shiftRight (_b _t c) k) 1) 1 ||
  Nat.beq (Nat.land (Nat.shiftRight (_b outL c) k) 1) 1 ||
  _hz k _t outL cs
def _du (a k:Nat) (arr:List Nat):List Nat → Bool
 | [] => false
 | b :: bs =>
  (!Nat.beq b a && Nat.beq (Nat.land (Nat.shiftRight (_b arr b) k) 1) 0) ||
  _du a k arr bs
def _cb (k:Nat) (_t outL arr tEls:List Nat):List Nat → Bool
  | [] => false
  | a :: as_ =>
    (Nat.beq (Nat.land (Nat.shiftRight (_b _t a) k) 1) 0 &&
     Nat.beq (Nat.land (Nat.shiftRight (_b outL a) k) 1) 0 &&
     _du a k arr tEls) ||
    _cb k _t outL arr tEls as_
def _bv (t:Nat) (_t outL arr tEls:List Nat):Nat → Nat → Bool
  | 0,_ => false
  | rem+1,k =>
    if Nat.beq (Nat.land (Nat.shiftRight t k) 1) 0 &&
       _hz k _t outL tEls &&
       _cb k _t outL arr tEls tEls then true
    else _bv t _t outL arr tEls rem (k+1)
def _cB (n _g _o:Nat) (_t outL:List Nat):List Nat → Bool
 | [] => false
 | t :: ts =>
  if !Nat.beq (Nat.land t _o) t then _cB n _g _o _t outL ts
  else
   let tEls := _cm t _g 0
   let hasLt := _bv t _t outL _t tEls n 0
   let hasGt := _bv t _t outL outL tEls n 0
   if !(hasLt && hasGt) then true
   else _cB n _g _o _t outL ts
def _as (leafKind rB s0 s1 s2:Nat) (below outL incL trs:List Nat) :
    Option (List (List Nat)) :=
  if (Nat.beq leafKind 3 || Nat.beq leafKind 4 || Nat.beq leafKind 5) &&
     !_ej leafKind (_b incL 0) (_b incL 1) then none
  else
    let n := below.length
    let _g := if Nat.beq rB 0 then s0 else if Nat.beq rB 1 then s0 + s1 else s0 + s1 + s2
    let full := (Nat.shiftLeft 1 n) - 1
    let _o := (Nat.shiftLeft 1 _g) - 1
    let _t := _a3 0 below
    if _ct full _g below _t outL _g 0 then none
    else if _bH full n below _t outL incL n 0 then none
    else if _bT n _t _o 1 then none
    else if _cB n _g _o _t outL trs then none
    else
      let req0 := _aB rB s0 s1 s2 _g below
      let fullReq := _ag false full _g below _t outL incL _g 0 req0
      let gps := _aX _g _g fullReq 0
      if gps.isEmpty then none else some gps
def _aD (_C:Nat):Nat → List Nat → Option Nat
 | _,[] => none
 | v,rv :: rvs =>
  if Nat.beq (Nat.land (Nat.shiftRight _C v) 1) 0 && Nat.beq (Nat.land _C rv) rv then
   some v
  else _aD _C (v+1) rvs
def _dH:Nat → Nat → List Nat → Bool
 | 0,_,_ => true
 | rem+1,_C,req =>
  match _aD _C 0 req with
  | none => false
  | some v => _dH rem (Nat.lor _C (Nat.shiftLeft 1 v)) req
def _dU (leafKind rB ndepth s0 s1 s2:Nat) (nb no ni:List Nat):Bool :=
 if Nat.beq leafKind 3 && (Nat.ble 4 (_b ni 0) || Nat.ble 4 (_b ni 1)) then true
 else if Nat.beq leafKind 4 && (Nat.ble 5 (_b ni 0) || Nat.ble 5 (_b ni 1)) then true
 else
  let n := nb.length
  let full := (Nat.shiftLeft 1 n) - 1
  let _t := _a3 0 nb
  if _bH full n nb _t no ni n 0 then true
  else if Nat.ble rB ndepth then
   let _g := if Nat.beq rB 0 then s0 else if Nat.beq rB 1 then s0 + s1 else s0 + s1 + s2
   let req0 := _aB rB s0 s1 s2 _g nb
   let fullReqM := _ag true full _g nb _t no ni _g 0 req0
   !_dH _g 0 fullReqM
  else false
structure _gW where
 mask:Nat
 isBCol:Bool
 w:Nat
 preds:List (Nat × Nat × Nat)
def _c6 (target:Nat):Nat → List (Nat × Nat) → (Nat × Nat)
 | _,[] => (0,0)
 | off,(m,w) :: rest =>
  if Nat.beq m target then (off,w) else _c6 target (off+1) rest
def _dI (D:Nat) (wHist:List (Nat × Nat)) :
  Nat → List Nat → Nat → List (Nat × Nat × Nat) → (Nat × List (Nat × Nat × Nat))
 | _,[],wA,acc => (wA,acc)
 | z,outZ :: os,wA,acc =>
  let zBit := Nat.shiftLeft 1 z
  if !Nat.beq (Nat.land D zBit) 0 && Nat.beq (Nat.land D outZ) 0 then
   let pd := Nat.xor D zBit
   let (off, wz) := _c6 pd 0 wHist
   _dI D wHist (z+1) os (wA+wz) ((off,z,wz) :: acc)
  else
   _dI D wHist (z+1) os wA acc
def _bC (_o:Nat) (outL:List Nat) :
  List Nat → List (Nat × Nat) → List _gW → List _gW
 | [],_,acc => acc.reverse
 | D :: ds,wHist,acc =>
  let (wD, preds) := _dI D wHist 0 outL 0 []
  let isBC := Nat.beq (Nat.land D _o) _o
  _bC _o outL ds ((D,wD) :: wHist)
   ({ mask:=D,isBCol:=isBC,w:=wD,preds:=preds } :: acc)
def _ad (D z:Nat):List (Nat × Nat × Nat) → Nat → Nat
 | [],acc => acc
 | (u,vBit,w3) :: ps,acc =>
  let acc' := if Nat.beq u z && Nat.beq (Nat.land D vBit) 0 then acc + w3 else acc
  _ad D z ps acc'
def _aF (D:Nat) (prs:List (Nat × Nat × Nat)) (phiHist:List Nat) :
  List (Nat × Nat × Nat) → Nat → Nat
 | [],pA => pA
 | (off,z,wz) :: ps,pA =>
  let phz := _b phiHist off
  let ew := _ad D z prs 0
  _aF D prs phiHist ps (pA+phz+wz * ew)
def _cM (mode:Nat) (prs:List (Nat × Nat × Nat)) :
  List _gW → List Nat → Bool
 | [],_ => true
 | pd :: rest,phiHist =>
  let pD := _aF pd.mask prs phiHist pd.preds 0
  let ok :=
   if !pd.isBCol then true
   else if Nat.beq mode 0 then Nat.ble pD (2 * pd.w)
   else if Nat.beq mode 1 then Nat.ble pd.w pD
   else Nat.ble pd.w pD && Nat.ble pD (2 * pd.w)
  ok && _cM mode prs rest (pD :: phiHist)
def _fn (twoW:Nat) (prs:List (Nat × Nat × Nat)) :
  List _gW → List Nat → Bool
 | [],_ => true
 | pd :: rest,phiHist =>
  let pD := _aF pd.mask prs phiHist pd.preds 0
  let ok := if !pd.isBCol then true else Nat.ble pD (twoW * pd.w)
  ok && _fn twoW prs rest (pD :: phiHist)
def _r (_dy:List _gW) (x y mode:Nat):Bool :=
 _cM mode [(x,Nat.shiftLeft 1 y,3)] _dy [0]
def _aR:Nat → Nat → List Nat → (List Nat × Nat)
 | 0,s,acc => (acc.reverse,s)
 | k+1,s,acc => _aR k (Nat.shiftRight s 16) (Nat.land s 65535 :: acc)
def _X (_g n:Nat) (below:List Nat) (_dy:List _gW) :
    List Nat → Option (List (Nat × Nat))
  | [] => some []
  | w :: ws =>
    let x := Nat.land w 15
    let y := Nat.land (Nat.shiftRight w 4) 15
    let dir := Nat.land (Nat.shiftRight w 8) 15
    if !(Nat.ble (x+1) _g && Nat.ble _g y && Nat.ble (y+1) n) then none
    else if Nat.beq (Nat.land (Nat.shiftRight (_b below y) x) 1) 1 ||
            Nat.beq (Nat.land (Nat.shiftRight (_b below x) y) 1) 1 then none
    else if !(Nat.beq dir 0 || Nat.beq dir 1) then none
    else if !_r _dy x y dir then none
    else match _X _g n below _dy ws with
      | none => none
      | some rest => some ((if Nat.beq dir 1 then (x,y) else (y,x)) :: rest)
def _iU (v:Nat):List Nat → Bool
 | [] => false
 | x :: xs => if Nat.beq x v then true else _iU v xs
def _w (u v:Nat):List Nat → Bool
 | [] => false
 | x :: xs =>
  if Nat.beq x u then _iU v xs
  else if Nat.beq x v then false
  else _w u v xs
def _cJ (u v:Nat):List (Nat × Nat) → Bool
 | [] => false
 | (a,b) :: rest => if Nat.beq u a && Nat.beq v b then true else _cJ u v rest
def _P (perm:List Nat) (below:List Nat) (_N:List (Nat × Nat)) :
  List Nat → Nat → List (Nat × Nat × Nat) → Option (Nat × List (Nat × Nat × Nat))
 | [],sumW,acc => if Nat.ble 1 sumW then some (sumW,acc) else none
 | [_],_,_ => none
 | _hm :: w :: rest,sumW,acc =>
  let u := Nat.land _hm 15
  let v := Nat.land (Nat.shiftRight _hm 4) 15
  let _c1 := _w u v perm &&
   Nat.beq (Nat.land (Nat.shiftRight (_b below v) u) 1) 0
  if !(_c1 || _cJ u v _N) || Nat.beq w 0 then none
  else _P perm below _N rest (sumW+w) ((u,Nat.shiftLeft 1 v,3 * w) :: acc)
def _aC (below:List Nat) (_dy:List _gW)
  (_N:List (Nat × Nat)):List (List Nat) → Nat → Bool
 | [],_ => true
 | perm :: _iq,s =>
  let kW := Nat.land s 65535
  let s := Nat.shiftRight s 16
  let (_el, s') := _aR (2 * kW) s []
  match _P perm below _N _el 0 [] with
  | none => false
  | some (sumW,prs) =>
   _fn (2 * sumW) prs _dy [0] &&
   _aC below _dy _N _iq s'
def _aI (rB s0 s1 s2:Nat) (below outL incL pds tds:List Nat)
    (gps:List (List Nat)) (c:Nat):Option Bool :=
  if Nat.beq c 0 then some false
  else
    let n := below.length
    let _g := if Nat.beq rB 0 then s0 else if Nat.beq rB 1 then s0 + s1 else s0 + s1 + s2
    let _o := (Nat.shiftLeft 1 _g) - 1
    let full := (Nat.shiftLeft 1 n) - 1
    let dlist := match _aj (0 :: (below ++ pds ++ tds)) with
      | _ :: ds => ds
      | [] => []
    let _dy := _bC _o outL dlist [(0, 1)] []
    let tag := Nat.land c 15
    if Nat.beq tag 1 then
      let x := Nat.land (Nat.shiftRight c 4) 15
      let y := Nat.land (Nat.shiftRight c 8) 15
      if !(Nat.ble (x+1) _g && Nat.ble _g y && Nat.ble (y+1) n) then none
      else if Nat.beq (Nat.land (Nat.shiftRight (_b below y) x) 1) 1 ||
              Nat.beq (Nat.land (Nat.shiftRight (_b below x) y) 1) 1 then none
      else if _r _dy x y 2 then some true else none
    else if Nat.beq tag 2 then
      let x := Nat.land (Nat.shiftRight c 4) 15
      let y := Nat.land (Nat.shiftRight c 8) 15
      let dir := Nat.land (Nat.shiftRight c 12) 15
      if !(Nat.ble (x+1) _g && Nat.ble _g y && Nat.ble (y+1) n) then none
      else if Nat.beq (Nat.land (Nat.shiftRight (_b below y) x) 1) 1 ||
              Nat.beq (Nat.land (Nat.shiftRight (_b below x) y) 1) 1 then none
      else if !(Nat.beq dir 0 || Nat.beq dir 1) then none
      else if !_r _dy x y dir then none
      else
        let (u, v) := if Nat.beq dir 1 then (x, y) else (y, x)
        let _is := Nat.xor (_b below u) (Nat.shiftLeft 1 u)
        let _it := Nat.xor (_b below v) (Nat.shiftLeft 1 v)
        let dm := Nat.land _it (Nat.xor full _is)
        let dp := Nat.land (_b outL u) (Nat.xor full (_b outL v))
        let slack := if Nat.ble (v + 1) _g then 0 else 6 - _b incL v
        let _j1 := Nat.ble (_y dm + _y dp + slack) 1 ||
                      (Nat.beq slack 0 && Nat.beq dm 0 && _G below dp)
        if _j1 then some true else none
    else if Nat.beq tag 3 then
      let s := Nat.shiftRight c 16
      let kF := Nat.land s 65535
      let s := Nat.shiftRight s 16
      let (_hn, s') := _aR kF s []
      match _X _g n below _dy _hn with
      | none => none
      | some _N =>
        if _aC below _dy _N gps s' then some true else none
    else none
def _a5 (im:Nat):List Nat → Option (List Nat)
  | [] => some []
  | c :: cs =>
    let c' := c + Nat.land im 1
    if Nat.ble 7 c' then none
    else match _a5 (Nat.shiftRight im 1) cs with
      | none => none
      | some rs => some (c' :: rs)
def _c7 (full:Nat):List Nat → List Nat → Option (List Nat)
 | [],il => some il
 | m :: ms,il =>
  match _a5 (Nat.xor full m) il with
  | none => none
  | some il' => _c7 full ms il'
def _cu (full addSz:Nat):List Nat → List Nat
 | [] => []
 | m :: ms => (_y (Nat.xor full m)+addSz) :: _cu full addSz ms
def _by (m bit:Nat):List Nat → List Nat
 | [] => []
 | o :: os =>
  let o' := if Nat.beq (Nat.land m 1) 1 then Nat.lor o bit else o
  o' :: _by (Nat.shiftRight m 1) bit os
def _aH (pa bit mv im:Nat):List Nat → List Nat → (List Nat × List Nat)
 | [],_ => ([],[])
 | _,[] => ([],[])
 | rp :: rps,pd :: pds =>
  let (_hj, _hk) := _aH pa bit mv im rps pds
  if Nat.beq (Nat.land rp pa) pa && Nat.ble rp (2 * pa) && Nat.beq (Nat.land im rp) rp then
   (Nat.lor rp bit :: _hj,Nat.lor pd mv :: _hk)
  else (_hj,_hk)
def _M (bit mv im:Nat) :
  Nat → List Nat → List Nat → List Nat → List Nat → List Nat →
  (List Nat × List Nat × List Nat × List Nat)
 | _,[],rps,pds,trs,tds => (rps,pds,trs,tds)
 | a,ba :: bs,rps,pds,trs,tds =>
  if Nat.beq (Nat.land (Nat.shiftRight im a) 1) 0 then
   _M bit mv im (a+1) bs rps pds trs tds
  else
   let pa := Nat.shiftLeft 1 a
   let (_kI, _jF) := _aH pa bit mv im rps pds
   _M bit mv im (a+1) bs
    (Nat.lor pa bit :: rps) (Nat.lor ba mv :: pds) (_kI ++ trs) (_jF ++ tds)
def _Y (n full:Nat) :
  Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Nat →
  (List Nat × List Nat × List Nat × List Nat × List Nat × List Nat)
 | _,[],nb,no,rps,pds,trs,tds => (nb,no,rps,pds,trs,tds)
 | r,m :: ms,nb,no,rps,pds,trs,tds =>
  let vid := n + r
  let bit := Nat.shiftLeft 1 vid
  let mv := Nat.lor m bit
  let im := Nat.lor (Nat.xor full m) (Nat.shiftLeft ((Nat.shiftLeft 1 r) - 1) n)
  let (rps', pds', trs', tds') := _M bit mv im 0 nb rps pds trs tds
  let no' := _by m bit (no.take n) ++ (no.drop n) ++ [0]
  let nb' := nb ++ [mv]
  _Y n full (r+1) ms nb' no' rps' pds' trs' tds'
def _v (rem:Nat):List Nat → Bool
 | [] => false
 | rp :: rps => if Nat.beq (Nat.land rem rp) rp then true else _v rem rps
def _dv (m:Nat):List Nat → Bool
 | [] => true
 | t :: ts => if Nat.beq (Nat.land m t) 0 then false else _dv m ts
def _al (full _O prevM brM:Nat) (trs:List Nat):List Nat → List Nat → List Nat
  | [],acc => acc
  | m :: ms,acc =>
    if !Nat.beq (Nat.land m prevM) 0 &&
       Nat.beq (Nat.land m _O) _O &&
       (Nat.beq brM 0 || !Nat.beq (Nat.land m brM) brM) &&
       Nat.ble (_y (Nat.xor full m)) 6 &&
       _dv m trs then
      _al full _O prevM brM trs ms (m :: acc)
    else _al full _O prevM brM trs ms acc
def _R (full cap:Nat):List Nat → List Nat
 | [] => []
 | m :: ms =>
  if Nat.ble (_y (Nat.xor full m)) cap then m :: _R full cap ms
  else _R full cap ms
def _gE:List Nat → List (List Nat)
 | [] => []
 | a :: as_ => [a] :: _gE as_
def _dV (a:Nat):List Nat → List (List Nat)
 | [] => []
 | b :: bs => [a,b] :: _dV a bs
def _bM:List Nat → List (List Nat)
 | [] => []
 | a :: as_ => _dV a (a :: as_) ++ _bM as_
def _c8 (full a b:Nat):List Nat → List (List Nat)
 | [] => []
 | c :: cs =>
  if Nat.beq (Nat.lor (Nat.lor a b) c) full then [a,b,c] :: _c8 full a b cs
  else _c8 full a b cs
def _bj (full a:Nat):List Nat → List (List Nat)
 | [] => []
 | b :: bs => _c8 full a b (b :: bs) ++ _bj full a bs
def _bq (full:Nat):List Nat → List (List Nat)
 | [] => []
 | a :: as_ => _bj full a (a :: as_) ++ _bq full as_
def _b1 (full:Nat) (_hl _g0 _h5:List Nat):List (List Nat) :=
 _gE _hl ++ _bM _g0 ++ _bq full _h5
def _z:Nat → List Nat → Nat → Nat
 | _,[],acc => acc
 | i,c :: cs,acc =>
  let acc' := if Nat.beq c 6 then Nat.lor acc (Nat.shiftLeft 1 i) else acc
  _z (i+1) cs acc'
structure _V where
 leafKind:Nat
 rB:Nat
 s0:Nat
 hasPrev:Bool
 prevSurvsBST:BST
 prevPrefsBSTs:List BST
structure _F where
 depth:Nat
 s1:Nat
 s2:Nat
 prevM:Nat
 below:List Nat
 outL:List Nat
 incL:List Nat
 rps:List Nat
 pds:List Nat
 trs:List Nat
 tds:List Nat
def _b5:List Nat → List Nat → Bool
 | [],[] => true
 | x :: xs,y :: ys => Nat.beq x y && _b5 xs ys
 | _,_ => false
def _cv:List (List Nat) → List (List Nat) → Bool
 | [],[] => true
 | x :: xs,y :: ys => _b5 x y && _cv xs ys
 | _,_ => false
def _jn (a b:_F):Bool :=
 Nat.beq a.depth b.depth && Nat.beq a.s1 b.s1 && Nat.beq a.s2 b.s2 && Nat.beq a.prevM b.prevM &&
 _b5 a.below b.below && _b5 a.outL b.outL && _b5 a.incL b.incL &&
 _b5 a.rps b.rps && _b5 a.pds b.pds && _b5 a.trs b.trs && _b5 a.tds b.tds
def _hP:List (_F × List (List Nat)) → List (_F × List (List Nat)) → Bool
 | [],[] => true
 | (s1,c1) :: r1,(s2,c2) :: r2 => _jn s1 s2 && _cv c1 c2 && _hP r1 r2
 | _,_ => false
def _an (cfg:_V) (st:_F):List (List Nat) :=
 let n := st.below.length
 let full := (Nat.shiftLeft 1 n) - 1
 let _bb := if Nat.beq cfg.rB 0 then cfg.s0 else if Nat.beq cfg.rB 1 then cfg.s0 + st.s1 else cfg.s0 + st.s1 + st.s2
 let brM := if Nat.ble (cfg.rB + 1) st.depth then (Nat.shiftLeft 1 _bb) - 1 else 0
 let _O := _z 0 st.incL 0
 let cand0 := _al full _O st.prevM brM st.trs st.below []
 let cand1 := _al full _O st.prevM brM st.trs st.pds cand0
 let cand2 := _al full _O st.prevM brM st.trs st.tds cand1
 let _hl := _aj cand2
 let _g0 := _R full 5 _hl
 let _h5 := _R full 4 _g0
 _b1 full _hl _g0 _h5
def _aE (cfg:_V) (depth s1 s2:Nat)
  (below outL incL pds trs tds:List Nat)
  (tape:List Nat) (_hA:List (List Nat)):Option (List Nat × List (List Nat)) :=
 if Nat.ble (depth+1) cfg.rB || Nat.beq depth 0 then some (tape,_hA)
 else
  let _Z := if Nat.beq cfg.rB 0 then 0 else if Nat.beq cfg.rB 1 then cfg.s0 else cfg.s0 + s1
  if cfg.hasPrev && !_cA (_aU (_ae _Z below)) cfg.prevSurvsBST then
   some (tape,_hA)
  else
   match _as cfg.leafKind cfg.rB cfg.s0 s1 s2 below outL incL trs with
   | none => some (tape,_hA)
   | some gps =>
    match tape with
    | [] => none
    | c :: _jM =>
     match _aI cfg.rB cfg.s0 s1 s2 below outL incL pds tds gps c with
     | none => none
     | some true => some (_jM,_hA)
     | some false => some (_jM,below :: _hA)
def _q (cfg:_V) :
    Nat → List (_F × List (List Nat)) → List Nat → List (List Nat) →
    Option (List (_F × List (List Nat)) × List Nat × List (List Nat))
  | 0,stack,tape,_bG => some (stack,tape,_bG)
  | _+1,[],tape,_bG => some ([],tape,_bG)
  | steps+1,(_,[]) :: stackRest,tape,_bG =>
    _q cfg steps stackRest tape _bG
  | steps+1,(st,_j :: cRest) :: stackRest,tape,_bG =>
    if !_bL cfg.rB st.depth cfg.leafKind _j then
      _q cfg steps ((st,cRest) :: stackRest) tape _bG
    else
      let n := st.below.length
      let full := (Nat.shiftLeft 1 n) - 1
      let sz := _j.length
      match _c7 full _j st.incL with
      | none => _q cfg steps ((st,cRest) :: stackRest) tape _bG
      | some ni0 =>
        let _ji :=
          if Nat.beq sz 1 then false
          else if Nat.beq sz 2 then
            _v (Nat.xor full (Nat.lor (_b _j 0) (_b _j 1))) st.rps
          else
            !Nat.beq (Nat.lor (Nat.lor (_b _j 0) (_b _j 1)) (_b _j 2)) full ||
            _v (Nat.xor full (Nat.lor (_b _j 0) (_b _j 1))) st.rps ||
            _v (Nat.xor full (Nat.lor (_b _j 0) (_b _j 2))) st.rps ||
            _v (Nat.xor full (Nat.lor (_b _j 1) (_b _j 2))) st.rps
        if _ji then
          _q cfg steps ((st,cRest) :: stackRest) tape _bG
        else
          let (nb, no, nrps, npds, ntrs, ntds) :=
            _Y n full 0 _j st.below st.outL st.rps st.pds st.trs st.tds
          let ni := ni0 ++ _cu full (sz - 1) _j
          let o0 := _b no 0
          let o1 := _b no 1
          let _jH := if Nat.beq cfg.s0 2 then
            Nat.ble (_y (Nat.xor o0 (Nat.land o0 o1))+(6 - _b ni 1)) 1
          else
            let o2 := _b no 2
            Nat.ble (_y (Nat.xor o0 (Nat.land o0 o1))+(6 - _b ni 1)) 1 ||
            Nat.ble (_y (Nat.xor o0 (Nat.land o0 o2))+(6 - _b ni 2)) 1 ||
            Nat.ble (_y (Nat.xor o1 (Nat.land o1 o2))+(6 - _b ni 2)) 1
          if _jH then
            _q cfg steps ((st,cRest) :: stackRest) tape _bG
          else
            let ndepth := st.depth + 1
            let ns1 := if Nat.beq st.depth 0 then sz else st.s1
            let ns2 := if Nat.beq st.depth 1 then sz else st.s2
            let _Z := if Nat.beq cfg.rB 0 then 0 else if Nat.beq cfg.rB 1 then cfg.s0 else cfg.s0 + ns1
            if cfg.hasPrev && Nat.ble cfg.rB ndepth &&
               !_cA (_aU (_ae _Z nb)) (_cR cfg.prevPrefsBSTs ndepth) then
              _q cfg steps ((st,cRest) :: stackRest) tape _bG
            else if _dU cfg.leafKind cfg.rB ndepth cfg.s0 ns1 ns2 nb no ni then
              _q cfg steps ((st,cRest) :: stackRest) tape _bG
            else if Nat.ble 17 nb.length || Nat.ble 15 ndepth then none
            else
              match _aE cfg ndepth ns1 ns2 nb no ni npds ntrs ntds tape _bG with
              | none => none
              | some (t1,sv1) =>
                let _kw : _F := {
                  depth:=ndepth,s1:=ns1,s2:=ns2,
                  prevM:=Nat.shiftLeft ((Nat.shiftLeft 1 sz) - 1) n,
                  below:=nb,outL:=no,incL:=ni,
                  rps:=nrps,pds:=npds,trs:=ntrs,tds:=ntds
                }
                let _jN := _an cfg _kw
                _q cfg steps ((_kw,_jN) :: (st,cRest) :: stackRest) t1 sv1
def _ao (leafKind rB:Nat) (hasPrev:Bool) (prevSurvsBST:BST) (prevPrefsBSTs:List BST):_V :=
 {leafKind:=leafKind,rB:=rB,s0:=if Nat.beq leafKind 0 then 3 else 2,
  hasPrev:=hasPrev,prevSurvsBST:=prevSurvsBST,prevPrefsBSTs:=prevPrefsBSTs }
def _a8 (cfg:_V):List (_F × List (List Nat)) :=
 let rootSt : _F :=
  if Nat.beq cfg.leafKind 0 then
   {depth:=0,s1:=0,s2:=0,prevM:=7,
    below:=[1,2,4],outL:=[0,0,0],incL:=[2,2,2],
    rps:=[3,5,6],pds:=[3,5,6],trs:=[7],tds:=[7] }
  else
   {depth:=0,s1:=0,s2:=0,prevM:=3,
    below:=[1,2],outL:=[0,0],incL:=[1,1],
    rps:=[3],pds:=[3],trs:=[],tds:=[] }
 [(rootSt,_an cfg rootSt)]
def _x (cfg:_V) (steps:Nat)
  (stIn:List (_F × List (List Nat))) (tIn:List Nat) (svIn:List (List Nat))
  (stOut:List (_F × List (List Nat))) (svOut:List (List Nat)):Bool :=
 match _q cfg steps stIn tIn svIn with
 | some (stRes,[],svRes) => _hP stRes stOut && _cv svRes svOut
 | _ => false
end FC
namespace FE
theorem _fo (a b : List Nat) : FC._b5 a b = true ↔ a = b := by
 induction a generalizing b with
 | nil =>
   cases b <;> simp [FC._b5]
 | cons x xs ih =>
   cases b with
   | nil => simp [FC._b5]
   | cons y ys =>
     simp [FC._b5,Bool.and_eq_true,Nat.beq_eq,ih]
theorem _dW (a b : List (List Nat)) : FC._cv a b = true ↔ a = b := by
 induction a generalizing b with
 | nil =>
   cases b <;> simp [FC._cv]
 | cons x xs ih =>
   cases b with
   | nil => simp [FC._cv]
   | cons y ys =>
     simp [FC._cv,Bool.and_eq_true,
      _fo,ih]
theorem _iE (a b : FC._F) : FC._jn a b = true ↔ a = b := by
 cases a
 cases b
 simp [FC._jn,Bool.and_eq_true,Nat.beq_eq,
  _fo,and_assoc]
theorem _iV (a b : List (FC._F × List (List Nat))) : FC._hP a b = true ↔ a = b := by
 induction a generalizing b with
 | nil =>
   cases b <;> simp [FC._hP]
 | cons x xs ih =>
   cases x with
   | mk s c =>
     cases b with
     | nil => simp [FC._hP]
     | cons y ys =>
       cases y with
       | mk t d =>
         simp [FC._hP,Bool.and_eq_true,
          _iE,_dW,ih,and_assoc]
theorem _l (cfg : FC._V) (steps : Nat) (stIn : List (FC._F × List (List Nat))) (tIn : List Nat) (svIn : List (List Nat)) (stOut : List (FC._F × List (List Nat))) (svOut : List (List Nat)) : FC._x cfg steps stIn tIn svIn stOut svOut = true ↔ FC._q cfg steps stIn tIn svIn = some (stOut, [], svOut) := by
 cases h:FC._q cfg steps stIn tIn svIn with
 | none =>
   simp [FC._x,h]
 | some result =>
   rcases result with ⟨stack,tape,_bG⟩
   cases tape with
   | nil =>
     simp [FC._x,h,Bool.and_eq_true,
      _iV,_dW]
   | cons x xs =>
     simp [FC._x,h]
private theorem _ex (mask i : Nat) (below : List Nat) : FC._ah mask i below = PB._ah mask i below := by
 induction below generalizing i with
 | nil => simp [FC._ah,PB._ah]
 | cons b bs ih =>
   simp [FC._ah,PB._ah,ih]
private theorem _fp (a ba:Nat) (rest:List (Nat × Nat)) :
  FC._dt a ba rest =
   rest.all (fun (b,bb) =>
    Nat.beq (Nat.land (Nat.shiftRight bb a) 1) 1 ||
    Nat.beq (Nat.land (Nat.shiftRight ba b) 1) 1) := by
 induction rest with
 | nil => simp [FC._dt]
 | cons p ps ih =>
   cases p with
   | mk b bb =>
     simp [FC._dt,ih]
private theorem _eI (pairs : List (Nat × Nat)) : FC._aw pairs = PB._aw pairs := by
 induction pairs with
 | nil => simp [FC._aw,PB._aw]
 | cons p ps ih =>
   cases p with
   | mk a ba =>
     simp [FC._aw,PB._aw,
      _fp,ih]
theorem _cn (below : List Nat) (mask : Nat) : FC._G below mask = PB._G below mask := by
 simp [FC._G,PB._G,
  _ex,_eI]
private theorem _ig (below : List Nat) (i : Nat) : FC._b below i = PB._b below i := by
 induction below generalizing i with
 | nil => simp [FC._b,PB._b]
 | cons x xs ih =>
   cases i with
   | zero => simp [FC._b,PB._b]
   | succ i => simp [FC._b,PB._b,ih]
private theorem _fX (cnt mask i : Nat) (below : List Nat) : FC._a1 cnt mask i below = PB._a1 cnt mask i below := by
 induction below generalizing i with
 | nil => simp [FC._a1,PB._a1]
 | cons b bs ih =>
   simp [FC._a1,PB._a1,ih]
private theorem _gF (bv idx : Nat) (keep : List Nat) (acc : Nat) : FC._bu bv idx keep acc = PB._bu bv idx keep acc := by
 induction keep generalizing idx acc with
 | nil => simp [FC._bu,PB._bu]
 | cons _j0 rest ih =>
   simp [FC._bu,PB._bu,ih]
private theorem _gi (below keep olds : List Nat) : FC._fm below keep olds = olds.map (fun _kF => PB._bu (PB._b below _kF) 0 keep 0) := by
  induction olds with
  | nil => simp [FC._fm]
  | cons _kF rest ih =>
      simp [FC._fm,_ig,_gF,ih]
theorem _hT (_Z : Nat) (below : List Nat) : FC._ae _Z below = PB._ae _Z below := by
 simp [FC._ae,PB._ae,
  _fX,_gi]
private theorem _hU (v : Nat) (xs : List Nat) : FC._iU v xs = xs.any (Nat.beq v) := by
 induction xs with
 | nil => simp [FC._iU]
 | cons x xs ih =>
   by_cases h:x=v
   ·subst x
    simp [FC._iU]
   ·simp [FC._iU,ih,h,Ne.symm h]
theorem _bO (u v : Nat) (l : List Nat) : FC._w u v l = PB._w u v l := by
 induction l with
 | nil => simp [FC._w,PB._w]
 | cons x xs ih =>
   simp [FC._w,PB._w,
    _hU,ih]
private theorem _fY (xs : List Nat) : FC._ew xs = xs.all (fun m => !Nat.beq (Nat.land m 3) 3) := by
  induction xs with
  | nil => simp [FC._ew]
  | cons x xs ih => simp [FC._ew,ih]
private theorem _g4 (xs : List Nat) : FC._hy xs = xs.any (fun m => Nat.beq (Nat.land m 3) 3) := by
  induction xs with
  | nil => simp [FC._hy]
  | cons x xs ih => simp [FC._hy,ih]
theorem _iF (rB depth lk : Nat) (_j : List Nat) : FC._bL rB depth lk _j = PB._bL rB depth lk _j := by
 simp [FC._bL,PB._bL,
  _fY,_g4]
theorem _W (l : List Nat) (i : Nat) : FC._b l i = PB._b l i := by
 induction l generalizing i with
 | nil =>
   cases i <;> rfl
 | cons x xs ih =>
   cases i with
   | zero => rfl
   | succ i =>
     simp only [FC._b,PB._b,ih]
theorem _gX (l : List Nat) (i mask : Nat) : FC._a4 l i mask = PB._a4 l i mask := by
 induction l generalizing i with
 | nil =>
   cases i <;> rfl
 | cons x xs ih =>
   cases i with
   | zero => rfl
   | succ i =>
     simp only [FC._a4,PB._a4,ih]
theorem _iG (mask rem v : Nat) (below : List Nat) : FC._dm mask rem v below = (PB._n rem v).map (fun i => Nat.xor (Nat.land (PB._b below i) mask) (Nat.shiftLeft 1 i)) := by
  induction rem generalizing v with
  | zero => rfl
  | succ rem ih =>
      simp [FC._dm,PB._n,
        _W,ih]
theorem _fE (below:List Nat) (rem v:Nat)
  (acc:List Nat) :
  FC._af below rem v acc =
   (PB._n rem v).foldl
    (fun acc i =>
     let mv := Nat.xor (PB._b below i) (Nat.shiftLeft 1 i)
     let mv1 := Nat.xor (PB._b below (i - 1))
      (Nat.shiftLeft 1 (i - 1))
     if Nat.beq mv mv1 then
      PB._a4 acc i (Nat.shiftLeft 1 (i - 1))
     else acc) acc := by
 induction rem generalizing v acc with
 | zero => rfl
 | succ rem ih =>
   simp [FC._af,PB._n,
    _W,_gX,ih]
theorem _gj (rB s0 s1 s2 _g : Nat) (below : List Nat) : FC._aB rB s0 s1 s2 _g below = PB._aB rB s0 s1 s2 _g below := by
 simp only [FC._aB,PB._aB,
  _iG,_fE,_gX]
theorem _ih (v : Nat) (ps : List (List Nat)) : FC._gD v ps = ps.map (fun p => v :: p) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      simp [FC._gD,ih]
theorem _g5 (b:Nat) (req:List Nat) (_C:Nat)
  (recFn:Nat → List (List Nat)) (rem v:Nat) :
  FC._ek b req _C recFn rem v =
   (PB._n rem v).flatMap
    (fun i =>
     let rv := PB._b req i
     if Nat.beq (Nat.land (Nat.shiftRight _C i) 1) 0 &&
       Nat.beq (Nat.land _C rv) rv then
      (recFn (Nat.lor _C (Nat.shiftLeft 1 i))).map (fun p => i :: p)
     else []) := by
 induction rem generalizing v with
 | zero => rfl
 | succ rem ih =>
   simp only [FC._ek,PB._n,
    List.flatMap_cons,_W,_ih,ih]
   split <;> simp
theorem _iH (fuel b : Nat) (req : List Nat) (_C : Nat) : FC._aX fuel b req _C = PB._aX fuel b req _C := by
 induction fuel generalizing _C with
 | zero => rfl
 | succ fuel ih =>
   simp only [FC._aX,PB._aX,
    _g5,ih]
theorem _ii (im : Nat) (il : List Nat) : FC._a5 im il = PB._a5 im il := by
 induction il generalizing im with
 | nil => rfl
 | cons c cs ih =>
   simp only [FC._a5,PB._a5,ih]
theorem _hB (full:Nat) (_j:List Nat) :
  _j.foldl (fun acc m =>
   match acc with
   | none => none
   | some l => PB._a5 (Nat.xor full m) l) none = none := by
 induction _j with
 | nil => rfl
 | cons m ms ih =>
   simpa using ih
theorem _hV (full:Nat) (_j il:List Nat) :
  FC._c7 full _j il =
   _j.foldl (fun acc m =>
    match acc with
    | none => none
    | some l => PB._a5 (Nat.xor full m) l) (some il) := by
 induction _j generalizing il with
 | nil => rfl
 | cons m ms ih =>
   simp only [FC._c7,List.foldl_cons,
    _ii]
   cases h:PB._a5 (Nat.xor full m) il with
   | none =>
     simp only [h]
     exact (_hB full ms).symm
   | some l =>
     simp only [h]
     exact ih l
theorem _aM (m : Nat) : FC._y m = PB._y m := by
 rfl
theorem _g6 (full addSz : Nat) (_j : List Nat) : FC._cu full addSz _j = _j.map (fun m => PB._y (Nat.xor full m) + addSz) := by
  induction _j with
  | nil => rfl
  | cons m ms ih =>
      simp [FC._cu,_aM,ih]
theorem _hC (x : Nat) (l : List Nat) : FC._ba x l = PB._ba x l := by
 induction l with
 | nil => rfl
 | cons y ys ih =>
   simp [FC._ba,PB._ba,ih]
theorem _dX (l : List Nat) : FC._aj l = PB._aj l := by
 induction l with
 | nil => rfl
 | cons x xs ih =>
   simp [FC._aj,PB._aj,
    _hC,ih]
theorem _ij (x : Nat) (l : List Nat) : x ∈ FC._aj l ↔ x ∈ l := by
 rw [_dX]
 exact PB._fV x l
theorem _fq (l : List Nat) : (FC._aj l).Pairwise (· < ·) := by
 rw [_dX]
 exact PB._cc l
private def _c9 (full _O prevM brM:Nat) (trs:List Nat) (m:Nat):Bool :=
 !Nat.beq (Nat.land m prevM) 0 &&
 Nat.beq (Nat.land m _O) _O &&
 (Nat.beq brM 0 || !Nat.beq (Nat.land m brM) brM) &&
 Nat.ble (FC._y (Nat.xor full m)) 6 &&
 FC._dv m trs
private theorem _cl (x y : Nat) (h : x ≠ y) : Nat.beq x y = false := by
 cases he:Nat.beq x y with
 | false => rfl
 | true => exact False.elim (h (Nat.eq_of_beq_eq_true he))
private theorem _bK (x y : Nat) (h : ¬ x ≤ y) : Nat.ble x y = false := by
 cases hb:Nat.ble x y with
 | false => rfl
 | true =>
   have hle : x ≤ y := by simpa using hb
   exact False.elim (h hle)
private theorem _g7 (m : Nat) (trs : List Nat) (h : ∀ t ∈ trs, Nat.land m t ≠ 0) : FC._dv m trs = true := by
 revert h
 induction trs with
 | nil =>
   intro h
   rfl
 | cons t ts ih =>
   intro h
   have ht : Nat.land m t ≠ 0 := h t (by simp)
   have hs : ∀ u ∈ ts, Nat.land m u ≠ 0 := by
    intro u hu
    exact h u (by simp [hu])
   have hb:Nat.beq (Nat.land m t) 0=false :=
    _cl _ _ ht
   simpa only [FC._dv,hb,Bool.false_eq_true,
    if_false] using ih hs
private theorem _jo (full _O prevM brM : Nat) (trs : List Nat) (m : Nat) (_eU : Nat.land m prevM ≠ 0) (hforced : Nat.land m _O = _O) (hbr : brM = 0 ∨ Nat.land m brM ≠ brM) (hpop : FC._y (Nat.xor full m) ≤ 6) (htrs : ∀ t ∈ trs, Nat.land m t ≠ 0) : _c9 full _O prevM brM trs m = true := by
 have hh:=_g7 m trs htrs
 have hp:Nat.beq (Nat.land m prevM) 0=false :=
  _cl _ _ _eU
 have hf : Nat.beq (Nat.land m _O) _O = true := by
  rw [hforced]
  exact Nat.beq_refl _
 have hl : Nat.ble (FC._y (Nat.xor full m)) 6 = true := by
  simpa using hpop
 have hb : (Nat.beq brM 0 || !Nat.beq (Nat.land m brM) brM) = true := by
  rcases hbr with hz | hn
  ·subst brM
   rfl
  ·rw [_cl _ _ hn]
   cases Nat.beq brM 0 <;> rfl
 simp only [_c9,hp,hf,hb,hl,hh,Bool.not_false,
  Bool.true_and,Bool.and_true]
private theorem _bP (full _O prevM brM : Nat) (trs xs acc : List Nat) (a : Nat) (ha : a ∈ acc) : a ∈ FC._al full _O prevM brM trs xs acc := by
 induction xs generalizing acc with
 | nil =>
   simpa [FC._al] using ha
 | cons x xs ih =>
   change a ∈
    (if _c9 full _O prevM brM trs x then
     FC._al full _O prevM brM trs xs (x :: acc)
    else
     FC._al full _O prevM brM trs xs acc)
   split
   ·apply ih
    exact List.mem_cons_of_mem x ha
   ·exact ih acc ha
private theorem _cN (full _O prevM brM : Nat) (trs xs : List Nat) (a : Nat) (hgood : _c9 full _O prevM brM trs a = true) (ha : a ∈ xs) (acc : List Nat) : a ∈ FC._al full _O prevM brM trs xs acc := by
 revert ha acc
 induction xs with
 | nil =>
   intro ha acc
   simp at ha
 | cons x xs ih =>
   intro ha acc
   rcases List.mem_cons.mp ha with he | ht
   ·subst x
    change a ∈
     (if _c9 full _O prevM brM trs a then
      FC._al full _O prevM brM trs xs (a :: acc)
     else
      FC._al full _O prevM brM trs xs acc)
    have hm :
      a ∈ FC._al full _O prevM brM trs xs (a :: acc) :=
     _bP full _O prevM brM trs xs (a :: acc) a (by simp)
    simpa only [hgood,if_true] using hm
   ·change a ∈
     (if _c9 full _O prevM brM trs x then
      FC._al full _O prevM brM trs xs (x :: acc)
     else
      FC._al full _O prevM brM trs xs acc)
    split
    ·exact ih ht (x :: acc)
    ·exact ih ht acc
private theorem _eJ (full _O prevM brM : Nat) (trs below pds tds : List Nat) (a : Nat) (ha : a ∈ below ++ pds ++ tds) (hgood : _c9 full _O prevM brM trs a = true) : a ∈ FC._al full _O prevM brM trs tds (FC._al full _O prevM brM trs pds (FC._al full _O prevM brM trs below [])) := by
 have hs : a ∈ below ∨ a ∈ pds ∨ a ∈ tds := by
  simpa only [List.mem_append,or_assoc] using ha
 rcases hs with hb | hp | ht
 ·apply _bP
  apply _bP
  exact _cN full _O prevM brM trs below a hgood hb []
 ·apply _bP
  exact _cN full _O prevM brM trs pds a hgood hp _
 ·exact _cN full _O prevM brM trs tds a hgood ht _
private theorem _ap (full cap : Nat) (xs : List Nat) (a : Nat) (ha : a ∈ xs) (hp : FC._y (Nat.xor full a) ≤ cap) : a ∈ FC._R full cap xs := by
 revert ha
 induction xs with
 | nil =>
   intro ha
   simp at ha
 | cons x xs ih =>
   intro ha
   by_cases hx:FC._y (Nat.xor full x) ≤ cap
   ·have hb : Nat.ble (FC._y (Nat.xor full x)) cap = true := by
     simpa using hx
    have hf:FC._R full cap (x :: xs) =
      x :: FC._R full cap xs := by
     simp only [FC._R,hb,if_true]
    rw [hf]
    rcases List.mem_cons.mp ha with he | ht
    ·exact List.mem_cons.mpr (Or.inl he)
    ·exact List.mem_cons_of_mem x (ih ht)
   ·have hb:Nat.ble (FC._y (Nat.xor full x)) cap=false :=
     _bK _ _ hx
    have hf:FC._R full cap (x :: xs) =
      FC._R full cap xs := by
     simp only [FC._R,hb,Bool.false_eq_true,if_false]
    rw [hf]
    rcases List.mem_cons.mp ha with he | ht
    ·subst x
     exact False.elim (hx hp)
    ·exact ih ht
private theorem _fZ (full cap : Nat) (xs : List Nat) (a : Nat) (ha : a ∈ FC._R full cap xs) : a ∈ xs := by
 revert ha
 induction xs with
 | nil =>
   intro ha
   simp [FC._R] at ha
 | cons x xs ih =>
   intro ha
   by_cases hx:FC._y (Nat.xor full x) ≤ cap
   ·have hb : Nat.ble (FC._y (Nat.xor full x)) cap = true := by
     simpa using hx
    have hf:FC._R full cap (x :: xs) =
      x :: FC._R full cap xs := by
     simp only [FC._R,hb,if_true]
    rw [hf] at ha
    rcases List.mem_cons.mp ha with he | ht
    ·exact List.mem_cons.mpr (Or.inl he)
    ·exact List.mem_cons_of_mem x (ih ht)
   ·have hb:Nat.ble (FC._y (Nat.xor full x)) cap=false :=
     _bK _ _ hx
    have hf:FC._R full cap (x :: xs) =
      FC._R full cap xs := by
     simp only [FC._R,hb,Bool.false_eq_true,if_false]
    rw [hf] at ha
    exact List.mem_cons_of_mem x (ih ha)
private theorem _da (full cap : Nat) (xs : List Nat) (hs : xs.Pairwise (· < ·)) : (FC._R full cap xs).Pairwise (· < ·) := by
 revert hs
 induction xs with
 | nil =>
   intro hs
   simp [FC._R]
 | cons x xs ih =>
   intro hs
   have hc:=List.pairwise_cons.mp hs
   by_cases hx:FC._y (Nat.xor full x) ≤ cap
   ·have hb : Nat.ble (FC._y (Nat.xor full x)) cap = true := by
     simpa using hx
    have hf:FC._R full cap (x :: xs) =
      x :: FC._R full cap xs := by
     simp only [FC._R,hb,if_true]
    rw [hf]
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih hc.2⟩
    intro y hy
    exact hc.1 y (_fZ full cap xs y hy)
   ·have hb:Nat.ble (FC._y (Nat.xor full x)) cap=false :=
     _bK _ _ hx
    have hf:FC._R full cap (x :: xs) =
      FC._R full cap xs := by
     simp only [FC._R,hb,Bool.false_eq_true,if_false]
    rw [hf]
    exact ih hc.2
private theorem _gG (xs : List Nat) (a : Nat) (ha : a ∈ xs) : [a] ∈ FC._gE xs := by
 revert ha
 induction xs with
 | nil =>
   intro ha
   simp at ha
 | cons x xs ih =>
   intro ha
   rcases List.mem_cons.mp ha with he | ht
   ·subst a
    simp [FC._gE]
   ·exact List.mem_cons_of_mem _ (ih ht)
private theorem _f0 (a b : Nat) (xs : List Nat) (hb : b ∈ xs) : [a, b] ∈ FC._dV a xs := by
 revert hb
 induction xs with
 | nil =>
   intro hb
   simp at hb
 | cons x xs ih =>
   intro hb
   rcases List.mem_cons.mp hb with he | ht
   ·subst b
    simp [FC._dV]
   ·exact List.mem_cons_of_mem _ (ih ht)
private theorem _b0 (x a b : Nat) (xs : List Nat) (hs : (x :: xs).Pairwise (· < ·)) (ha : a ∈ xs) (hb : b ∈ x :: xs) (hab : a ≤ b) : b ∈ xs := by
 rcases List.mem_cons.mp hb with he | ht
 ·subst b
  have hlt:=(List.pairwise_cons.mp hs).1 a ha
  omega
 ·exact ht
private theorem _g8 (xs : List Nat) (a b : Nat) (hs : xs.Pairwise (· < ·)) (ha : a ∈ xs) (hb : b ∈ xs) (hab : a ≤ b) : [a, b] ∈ FC._bM xs := by
 revert hs ha hb
 induction xs with
 | nil =>
   intro hs ha hb
   simp at ha
 | cons x xs ih =>
   intro hs ha hb
   change [a,b] ∈
    FC._dV x (x :: xs) ++ FC._bM xs
   by_cases he:a=x
   ·subst a
    exact List.mem_append.mpr (Or.inl (_f0 x b (x :: xs) hb))
   ·have hat:a ∈ xs:=(List.mem_cons.mp ha).resolve_left he
    have hbt:b ∈ xs:=_b0 x a b xs hs hat hb hab
    exact List.mem_append.mpr
     (Or.inr (ih (List.pairwise_cons.mp hs).2 hat hbt))
private theorem _gH (full a b c : Nat) (xs : List Nat) (hc : c ∈ xs) (_b9 : Nat.lor (Nat.lor a b) c = full) : [a, b, c] ∈ FC._c8 full a b xs := by
 revert hc
 induction xs with
 | nil =>
   intro hc
   simp at hc
 | cons x xs ih =>
   intro hc
   rcases List.mem_cons.mp hc with he | ht
   ·subst c
    have hb : Nat.beq (Nat.lor (Nat.lor a b) x) full = true := by
     rw [_b9]
     exact Nat.beq_refl _
    simp only [FC._c8,hb,if_true,List.mem_cons,true_or]
   ·have hm:=ih ht
    cases hb:Nat.beq (Nat.lor (Nat.lor a b) x) full with
    | false =>
      simpa only [FC._c8,hb,Bool.false_eq_true,
       if_false] using hm
    | true =>
      simp only [FC._c8,hb,if_true,List.mem_cons]
      exact Or.inr hm
private theorem _gI (full a b c : Nat) (xs : List Nat) (hs : xs.Pairwise (· < ·)) (hb : b ∈ xs) (hc : c ∈ xs) (hbc : b ≤ c) (_b9 : Nat.lor (Nat.lor a b) c = full) : [a, b, c] ∈ FC._bj full a xs := by
 revert hs hb hc
 induction xs with
 | nil =>
   intro hs hb hc
   simp at hb
 | cons x xs ih =>
   intro hs hb hc
   change [a,b,c] ∈
    FC._c8 full a x (x :: xs) ++
     FC._bj full a xs
   by_cases he:b=x
   ·subst b
    exact List.mem_append.mpr
     (Or.inl (_gH full a x c (x :: xs) hc _b9))
   ·have hbt:b ∈ xs:=(List.mem_cons.mp hb).resolve_left he
    have hct:c ∈ xs:=_b0 x b c xs hs hbt hc hbc
    exact List.mem_append.mpr
     (Or.inr (ih (List.pairwise_cons.mp hs).2 hbt hct))
private theorem _gJ (full a b c : Nat) (xs : List Nat) (hs : xs.Pairwise (· < ·)) (ha : a ∈ xs) (hb : b ∈ xs) (hc : c ∈ xs) (hab : a ≤ b) (hbc : b ≤ c) (_b9 : Nat.lor (Nat.lor a b) c = full) : [a, b, c] ∈ FC._bq full xs := by
 revert hs ha hb hc
 induction xs with
 | nil =>
   intro hs ha hb hc
   simp at ha
 | cons x xs ih =>
   intro hs ha hb hc
   change [a,b,c] ∈
    FC._bj full x (x :: xs) ++
     FC._bq full xs
   by_cases he:a=x
   ·subst a
    exact List.mem_append.mpr
     (Or.inl (_gI full x b c (x :: xs) hs hb hc hbc _b9))
   ·have hat:a ∈ xs:=(List.mem_cons.mp ha).resolve_left he
    have hbt:b ∈ xs:=_b0 x a b xs hs hat hb hab
    have hac:a ≤ c:=Nat.le_trans hab hbc
    have hct:c ∈ xs:=_b0 x a c xs hs hat hc hac
    exact List.mem_append.mpr
     (Or.inr (ih (List.pairwise_cons.mp hs).2 hat hbt hct))
private def _at (st:FC._F):Nat :=
 (Nat.shiftLeft 1 st.below.length) - 1
private def _dn (cfg:FC._V) (st:FC._F):Nat :=
 let _bb := if Nat.beq cfg.rB 0 then cfg.s0
  else if Nat.beq cfg.rB 1 then cfg.s0+st.s1
  else cfg.s0+st.s1+st.s2
 if Nat.ble (cfg.rB+1) st.depth then (Nat.shiftLeft 1 _bb) - 1 else 0
private def _aq (cfg:FC._V) (st:FC._F) :
  List Nat :=
 FC._aj
  (FC._al (_at st)
   (FC._z 0 st.incL 0) st.prevM (_dn cfg st) st.trs st.tds
   (FC._al (_at st)
    (FC._z 0 st.incL 0) st.prevM (_dn cfg st) st.trs st.pds
    (FC._al (_at st)
     (FC._z 0 st.incL 0) st.prevM (_dn cfg st) st.trs
     st.below [])))
private def _aW (cfg:FC._V) (st:FC._F) :
  List Nat :=
 FC._R (_at st) 5 (_aq cfg st)
private def _cC (cfg:FC._V) (st:FC._F) :
  List Nat :=
 FC._R (_at st) 4 (_aW cfg st)
private theorem _dY (cfg : FC._V) (st : FC._F) : FC._an cfg st = FC._b1 (_at st) (_aq cfg st) (_aW cfg st) (_cC cfg st) := by
 rfl
private theorem _g9 (cfg : FC._V) (st : FC._F) : (_aq cfg st).Pairwise (· < ·) := by
 exact _fq _
private theorem _ea (cfg : FC._V) (st : FC._F) : (_aW cfg st).Pairwise (· < ·) := by
 exact _da _ _ _ (_g9 cfg st)
private theorem _ha (cfg : FC._V) (st : FC._F) : (_cC cfg st).Pairwise (· < ·) := by
 exact _da _ _ _ (_ea cfg st)
private theorem _bD (cfg : FC._V) (st : FC._F) (a : Nat) (ha : a ∈ st.below ++ st.pds ++ st.tds) (_eU : Nat.land a st.prevM ≠ 0) (hforced : Nat.land a (FC._z 0 st.incL 0) = FC._z 0 st.incL 0) (hbr : _dn cfg st = 0 ∨ Nat.land a (_dn cfg st) ≠ _dn cfg st) (hpop : FC._y (Nat.xor (_at st) a) ≤ 6) (htrs : ∀ t ∈ st.trs, Nat.land a t ≠ 0) : a ∈ _aq cfg st := by
 unfold _aq
 apply (_ij _ _).2
 apply _eJ
 ·exact ha
 ·exact _jo _ _ _ _ _ _ _eU hforced hbr hpop htrs
theorem _hD (cfg:FC._V) (st:FC._F) (a:Nat)
    (ha_src:a ∈ st.below ++ st.pds ++ st.tds)
    (_eU:Nat.land a st.prevM ≠ 0)
    (hforced:Nat.land a (FC._z 0 st.incL 0)=FC._z 0 st.incL 0)
    (hbr : let _bb := if Nat.beq cfg.rB 0 then cfg.s0 else if Nat.beq cfg.rB 1 then cfg.s0 + st.s1 else cfg.s0 + st.s1 + st.s2
           let brM := if Nat.ble (cfg.rB + 1) st.depth then (Nat.shiftLeft 1 _bb) - 1 else 0
           brM=0∨Nat.land a brM ≠ brM)
    (hpop:FC._y (Nat.xor ((Nat.shiftLeft 1 st.below.length) - 1) a)≤6)
    (htrs:∀ t ∈ st.trs,Nat.land a t ≠ 0) :
    [a] ∈ FC._an cfg st := by
  have ha:a ∈ _aq cfg st :=
    _bD cfg st a ha_src _eU hforced hbr hpop htrs
  have hm:=_gG (_aq cfg st) a ha
  rw [_dY]
  simp only [FC._b1,List.mem_append]
  aesop
theorem _hE (cfg:FC._V) (st:FC._F) (a b:Nat)
    (hab:a ≤ b)
    (ha_src:a ∈ st.below ++ st.pds ++ st.tds)
    (hb_src:b ∈ st.below ++ st.pds ++ st.tds)
    (hprev_a:Nat.land a st.prevM ≠ 0) (hprev_b:Nat.land b st.prevM ≠ 0)
    (hforced_a:Nat.land a (FC._z 0 st.incL 0)=FC._z 0 st.incL 0)
    (hforced_b:Nat.land b (FC._z 0 st.incL 0)=FC._z 0 st.incL 0)
    (hbr_a : let _bb := if Nat.beq cfg.rB 0 then cfg.s0 else if Nat.beq cfg.rB 1 then cfg.s0 + st.s1 else cfg.s0 + st.s1 + st.s2
             let brM := if Nat.ble (cfg.rB + 1) st.depth then (Nat.shiftLeft 1 _bb) - 1 else 0
             brM=0∨Nat.land a brM ≠ brM)
    (hbr_b : let _bb := if Nat.beq cfg.rB 0 then cfg.s0 else if Nat.beq cfg.rB 1 then cfg.s0 + st.s1 else cfg.s0 + st.s1 + st.s2
             let brM := if Nat.ble (cfg.rB + 1) st.depth then (Nat.shiftLeft 1 _bb) - 1 else 0
             brM=0∨Nat.land b brM ≠ brM)
    (hpop_a:FC._y (Nat.xor ((Nat.shiftLeft 1 st.below.length) - 1) a)≤5)
    (hpop_b:FC._y (Nat.xor ((Nat.shiftLeft 1 st.below.length) - 1) b)≤5)
    (htrs_a:∀ t ∈ st.trs,Nat.land a t ≠ 0)
    (htrs_b:∀ t ∈ st.trs,Nat.land b t ≠ 0) :
    [a, b] ∈ FC._an cfg st := by
  have ha1:a ∈ _aq cfg st :=
    _bD cfg st a ha_src hprev_a hforced_a hbr_a
      (Nat.le_trans hpop_a (by decide)) htrs_a
  have hb1:b ∈ _aq cfg st :=
    _bD cfg st b hb_src hprev_b hforced_b hbr_b
      (Nat.le_trans hpop_b (by decide)) htrs_b
  have ha2:a ∈ _aW cfg st :=
    _ap (_at st) 5 (_aq cfg st) a ha1 hpop_a
  have hb2:b ∈ _aW cfg st :=
    _ap (_at st) 5 (_aq cfg st) b hb1 hpop_b
  have hm:=_g8 (_aW cfg st) a b
    (_ea cfg st) ha2 hb2 hab
  rw [_dY]
  simp only [FC._b1,List.mem_append]
  aesop
theorem _hF (cfg:FC._V) (st:FC._F) (a b c:Nat)
    (hab:a ≤ b) (hbc:b ≤ c)
    (_b9:Nat.lor (Nat.lor a b) c=(Nat.shiftLeft 1 st.below.length) - 1)
    (ha_src:a ∈ st.below ++ st.pds ++ st.tds)
    (hb_src:b ∈ st.below ++ st.pds ++ st.tds)
    (hc_src:c ∈ st.below ++ st.pds ++ st.tds)
    (hprev_a:Nat.land a st.prevM ≠ 0) (hprev_b:Nat.land b st.prevM ≠ 0) (hprev_c:Nat.land c st.prevM ≠ 0)
    (hforced_a:Nat.land a (FC._z 0 st.incL 0)=FC._z 0 st.incL 0)
    (hforced_b:Nat.land b (FC._z 0 st.incL 0)=FC._z 0 st.incL 0)
    (hforced_c:Nat.land c (FC._z 0 st.incL 0)=FC._z 0 st.incL 0)
    (hbr_a : let _bb := if Nat.beq cfg.rB 0 then cfg.s0 else if Nat.beq cfg.rB 1 then cfg.s0 + st.s1 else cfg.s0 + st.s1 + st.s2
             let brM := if Nat.ble (cfg.rB + 1) st.depth then (Nat.shiftLeft 1 _bb) - 1 else 0
             brM=0∨Nat.land a brM ≠ brM)
    (hbr_b : let _bb := if Nat.beq cfg.rB 0 then cfg.s0 else if Nat.beq cfg.rB 1 then cfg.s0 + st.s1 else cfg.s0 + st.s1 + st.s2
             let brM := if Nat.ble (cfg.rB + 1) st.depth then (Nat.shiftLeft 1 _bb) - 1 else 0
             brM=0∨Nat.land b brM ≠ brM)
    (hbr_c : let _bb := if Nat.beq cfg.rB 0 then cfg.s0 else if Nat.beq cfg.rB 1 then cfg.s0 + st.s1 else cfg.s0 + st.s1 + st.s2
             let brM := if Nat.ble (cfg.rB + 1) st.depth then (Nat.shiftLeft 1 _bb) - 1 else 0
             brM=0∨Nat.land c brM ≠ brM)
    (hpop_a:FC._y (Nat.xor ((Nat.shiftLeft 1 st.below.length) - 1) a)≤4)
    (hpop_b:FC._y (Nat.xor ((Nat.shiftLeft 1 st.below.length) - 1) b)≤4)
    (hpop_c:FC._y (Nat.xor ((Nat.shiftLeft 1 st.below.length) - 1) c)≤4)
    (htrs_a:∀ t ∈ st.trs,Nat.land a t ≠ 0)
    (htrs_b:∀ t ∈ st.trs,Nat.land b t ≠ 0)
    (htrs_c:∀ t ∈ st.trs,Nat.land c t ≠ 0) :
    [a, b, c] ∈ FC._an cfg st := by
  have ha1:a ∈ _aq cfg st :=
    _bD cfg st a ha_src hprev_a hforced_a hbr_a
      (Nat.le_trans hpop_a (by decide)) htrs_a
  have hb1:b ∈ _aq cfg st :=
    _bD cfg st b hb_src hprev_b hforced_b hbr_b
      (Nat.le_trans hpop_b (by decide)) htrs_b
  have hc1:c ∈ _aq cfg st :=
    _bD cfg st c hc_src hprev_c hforced_c hbr_c
      (Nat.le_trans hpop_c (by decide)) htrs_c
  have ha2:a ∈ _aW cfg st :=
    _ap (_at st) 5 (_aq cfg st) a ha1
      (Nat.le_trans hpop_a (by decide))
  have hb2:b ∈ _aW cfg st :=
    _ap (_at st) 5 (_aq cfg st) b hb1
      (Nat.le_trans hpop_b (by decide))
  have hc2:c ∈ _aW cfg st :=
    _ap (_at st) 5 (_aq cfg st) c hc1
      (Nat.le_trans hpop_c (by decide))
  have ha3:a ∈ _cC cfg st :=
    _ap (_at st) 4 (_aW cfg st) a ha2 hpop_a
  have hb3:b ∈ _cC cfg st :=
    _ap (_at st) 4 (_aW cfg st) b hb2 hpop_b
  have hc3:c ∈ _cC cfg st :=
    _ap (_at st) 4 (_aW cfg st) c hc2 hpop_c
  have hm:=_gJ (_at st) a b c (_cC cfg st)
    (_ha cfg st) ha3 hb3 hc3 hab hbc _b9
  rw [_dY]
  simp only [FC._b1,List.mem_append]
  aesop
private theorem _hG (b : List Nat) (rest : List FC.BST) (done t : Nat) (h : FC._cS b done rest = true) (ht : t < rest.length) : FC._cA (FC._aU (b.take (FC._y (FC._bx (t + 1) done b)))) (FC._cR rest t) = true := by
 induction rest generalizing done t with
 | nil =>
   simp at ht
 | cons bst rest ih =>
   simp only [FC._cS,Bool.and_eq_true] at h
   cases t with
   | zero =>
     simpa only [Nat.zero_add,FC._bx,
      FC._cR] using h.1
   | succ t =>
     have ht' : t < rest.length := by
      simpa only [List.length_cons,Nat.succ_lt_succ_iff] using ht
     simpa only [Nat.succ_add,FC._bx,
      FC._cR] using
       ih (FC._bZ done done 0 b) t h.2 ht'
private theorem _eZ (survBST : FC.BST) (prefBSTs : List FC.BST) (_bG : List (List Nat)) (h : FC._bV survBST prefBSTs _bG = true) (b : List Nat) (hb : b ∈ _bG) : FC._cA (FC._aU b) survBST = true ∧ FC._cS b 0 prefBSTs = true := by
 induction _bG with
 | nil =>
   simp at hb
 | cons a rest ih =>
   simp only [FC._bV,Bool.and_eq_true] at h
   rcases List.mem_cons.mp hb with hb | hb
   ·subst b
    exact h.1
   ·exact ih h.2 hb
theorem _eW (survBST : FC.BST) (prefBSTs : List FC.BST) (_bG : List (List Nat)) (hcov : FC._bw survBST prefBSTs _bG = true) (b : List Nat) (hb : b ∈ _bG) : FC._cA (FC._aU b) survBST = true ∧ ∀ t < 16, FC._cA (FC._aU (FC._ca t b)) (FC._cR prefBSTs t) = true := by
 change (Nat.beq prefBSTs.length 16 &&
  FC._bV survBST prefBSTs _bG)=true at hcov
 simp only [Bool.and_eq_true] at hcov
 have _cf:prefBSTs.length=16:=Nat.eq_of_beq_eq_true hcov.1
 have hm:=_eZ survBST prefBSTs _bG hcov.2 b hb
 refine ⟨hm.1, ?_⟩
 intro t ht
 have ht' : t < prefBSTs.length := by
  simpa only [_cf] using ht
 simpa only [FC._ca] using
  _hG b prefBSTs 0 t hm.2 ht'
set_option maxHeartbeats 0 in set_option maxRecDepth 10000 in private theorem _dO {cfg : FC._V} {depth s1 s2 : Nat} {below outL incL pds trs tds : List Nat} {t1 tout : List Nat} {svIn svOut : List (List Nat)} (t2 : List Nat) (h : FC._aE cfg depth s1 s2 below outL incL pds trs tds t1 svIn = some (tout, svOut)) : FC._aE cfg depth s1 s2 below outL incL pds trs tds (t1 ++ t2) svIn = some (tout ++ t2, svOut) := by
 unfold FC._aE at h ⊢
 cases hc1:Nat.ble (depth+1) cfg.rB || Nat.beq depth 0 with
 | true =>
  simp only [hc1, ↓reduceIte,Option.some.injEq,Prod.mk.injEq] at h ⊢
  rcases h with ⟨rfl,rfl⟩
  exact ⟨rfl,rfl⟩
 | false =>
  simp only [hc1,Bool.false_eq_true, ↓reduceIte] at h ⊢
  cases hc2:cfg.hasPrev && !FC._cA (FC._aU (FC._ae (if Nat.beq cfg.rB 0 then 0 else if Nat.beq cfg.rB 1 then cfg.s0 else cfg.s0+s1) below)) cfg.prevSurvsBST with
  | true =>
   simp only [hc2, ↓reduceIte,Option.some.injEq,Prod.mk.injEq] at h ⊢
   rcases h with ⟨rfl,rfl⟩
   exact ⟨rfl,rfl⟩
  | false =>
   simp only [hc2,Bool.false_eq_true, ↓reduceIte] at h ⊢
   cases hloc:FC._as cfg.leafKind cfg.rB cfg.s0 s1 s2 below outL incL trs with
   | none =>
    simp only [hloc,Option.some.injEq,Prod.mk.injEq] at h ⊢
    rcases h with ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩
   | some gps =>
    simp only [hloc] at h ⊢
    cases t1 with
    | nil => simp at h
    | cons c _hj =>
     simp only [List.cons_append] at h ⊢
     cases hv:FC._aI cfg.rB cfg.s0 s1 s2 below outL incL pds tds gps c with
     | none => simp [hv] at h
     | some b =>
      cases b <;>
       (simp only [hv,Option.some.injEq,Prod.mk.injEq] at h ⊢; rcases h with ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩)
private theorem _eK (cfg : FC._V) (steps : Nat) (tape : List Nat) (_bG : List (List Nat)) : FC._q cfg steps [] tape _bG = some ([], tape, _bG) := by
 cases steps <;> rfl
set_option maxHeartbeats 0 in set_option maxRecDepth 10000 in theorem _gk (cfg : FC._V) (steps : Nat) (stIn stOut : List (FC._F × List (List Nat))) (t1 t2 rem : List Nat) (svIn svOut : List (List Nat)) (h : FC._q cfg steps stIn t1 svIn = some (stOut, rem, svOut)) : FC._q cfg steps stIn (t1 ++ t2) svIn = some (stOut, rem ++ t2, svOut) := by
 induction steps generalizing stIn t1 svIn with
 | zero =>
   simp only [FC._q,Option.some.injEq,
    Prod.mk.injEq] at h
   rcases h with ⟨rfl,rfl,rfl⟩
   rfl
 | succ steps ih =>
   cases stIn with
   | nil =>
     simp only [FC._q,Option.some.injEq,
      Prod.mk.injEq] at h
     rcases h with ⟨rfl,rfl,rfl⟩
     rfl
   | cons head tail =>
     rcases head with ⟨st,combos⟩
     cases combos with
     | nil =>
       simp only [FC._q] at h ⊢
       exact ih _ _ _ h
     | cons _j crest =>
       rw [FC._q] at h ⊢
       cases hc0 : !FC._bL cfg.rB st.depth cfg.leafKind _j with
       | true => simp only [hc0, ↓reduceIte] at h ⊢; exact ih _ _ _ h
       | false =>
        simp only [hc0,Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hinc:FC._c7 ((Nat.shiftLeft 1 st.below.length) - 1) _j st.incL with
        | none => simp only [hinc] at h ⊢; exact ih _ _ _ h
        | some ni0 =>
         simp only [hinc] at h ⊢
         cases hbw:(if Nat.beq _j.length 1 then false
          else if Nat.beq _j.length 2 then
           FC._v (Nat.xor ((Nat.shiftLeft 1 st.below.length) - 1) (Nat.lor (FC._b _j 0) (FC._b _j 1))) st.rps
          else
           !Nat.beq (Nat.lor (Nat.lor (FC._b _j 0) (FC._b _j 1)) (FC._b _j 2)) ((Nat.shiftLeft 1 st.below.length) - 1) ||
           FC._v (Nat.xor ((Nat.shiftLeft 1 st.below.length) - 1) (Nat.lor (FC._b _j 0) (FC._b _j 1))) st.rps ||
           FC._v (Nat.xor ((Nat.shiftLeft 1 st.below.length) - 1) (Nat.lor (FC._b _j 0) (FC._b _j 2))) st.rps ||
           FC._v (Nat.xor ((Nat.shiftLeft 1 st.below.length) - 1) (Nat.lor (FC._b _j 1) (FC._b _j 2))) st.rps) with
         | true => simp only [hbw, ↓reduceIte] at h ⊢; exact ih _ _ _ h
         | false =>
          simp only [hbw,Bool.false_eq_true, ↓reduceIte] at h ⊢
          rcases hadd:FC._Y st.below.length ((Nat.shiftLeft 1 st.below.length) - 1) 0 _j st.below st.outL st.rps st.pds st.trs st.tds with ⟨nb,no,nrps,npds,ntrs,ntds⟩
          simp only [hadd] at h ⊢
          let ni := ni0 ++ FC._cu ((Nat.shiftLeft 1 st.below.length) - 1) (_j.length - 1) _j
          cases hbl:(if Nat.beq cfg.s0 2 then
            Nat.ble (FC._y (Nat.xor (FC._b no 0) (Nat.land (FC._b no 0) (FC._b no 1)))+(6 - FC._b ni 1)) 1
           else
            Nat.ble (FC._y (Nat.xor (FC._b no 0) (Nat.land (FC._b no 0) (FC._b no 1)))+(6 - FC._b ni 1)) 1 ||
            Nat.ble (FC._y (Nat.xor (FC._b no 0) (Nat.land (FC._b no 0) (FC._b no 2)))+(6 - FC._b ni 2)) 1 ||
            Nat.ble (FC._y (Nat.xor (FC._b no 1) (Nat.land (FC._b no 1) (FC._b no 2)))+(6 - FC._b ni 2)) 1) with
          | true => simp only [ni,hbl, ↓reduceIte] at h ⊢; exact ih _ _ _ h
          | false =>
           simp only [ni,hbl,Bool.false_eq_true, ↓reduceIte] at h ⊢
           let ndepth := st.depth + 1
           let ns1 := if Nat.beq st.depth 0 then _j.length else st.s1
           let ns2 := if Nat.beq st.depth 1 then _j.length else st.s2
           let _Z := if Nat.beq cfg.rB 0 then 0 else if Nat.beq cfg.rB 1 then cfg.s0 else cfg.s0 + ns1
           cases hpr:(cfg.hasPrev && Nat.ble cfg.rB ndepth && !FC._cA (FC._aU (FC._ae _Z nb)) (FC._cR cfg.prevPrefsBSTs ndepth)) with
           | true => simp only [ndepth,ns1,_Z,hpr, ↓reduceIte] at h ⊢; exact ih _ _ _ h
           | false =>
            simp only [ndepth,ns1,_Z,hpr,Bool.false_eq_true, ↓reduceIte] at h ⊢
            cases hmd:FC._dU cfg.leafKind cfg.rB ndepth cfg.s0 ns1 ns2 nb no ni with
            | true => simp only [ndepth,ns1,ns2,ni,hmd, ↓reduceIte] at h ⊢; exact ih _ _ _ h
            | false =>
             simp only [ndepth,ns1,ns2,ni,hmd,Bool.false_eq_true, ↓reduceIte] at h ⊢
             cases hov:(Nat.ble 17 nb.length || Nat.ble 15 ndepth) with
             | true => simp only [ndepth,hov, ↓reduceIte] at h; simp at h
             | false =>
              simp only [ndepth,hov,Bool.false_eq_true, ↓reduceIte] at h ⊢
              cases hp:FC._aE cfg ndepth ns1 ns2 nb no ni npds ntrs ntds t1 svIn with
              | none => simp only [ndepth,ns1,ns2,ni,hp] at h; simp at h
              | some p =>
               rcases p with ⟨tMid,svMid⟩
               have hp2:=_dO t2 hp
               simp only [ndepth,ns1,ns2,ni,hp,hp2] at h ⊢
               exact ih _ _ _ h
set_option maxHeartbeats 0 in set_option maxRecDepth 10000 in private theorem _gK (cfg : FC._V) (k1 k2 : Nat) (st0 st1 st2 : List (FC._F × List (List Nat))) (tape tape1 tape2 : List Nat) (sv0 sv1 sv2 : List (List Nat)) (h1 : FC._q cfg k1 st0 tape sv0 = some (st1, tape1, sv1)) (h2 : FC._q cfg k2 st1 tape1 sv1 = some (st2, tape2, sv2)) : FC._q cfg (k1 + k2) st0 tape sv0 = some (st2, tape2, sv2) := by
 induction k1 generalizing st0 tape sv0 with
 | zero =>
   simp only [FC._q,Option.some.injEq,
    Prod.mk.injEq] at h1
   rcases h1 with ⟨rfl,rfl,rfl⟩
   simpa only [Nat.zero_add] using h2
 | succ k ih =>
   rw [Nat.succ_add]
   cases st0 with
   | nil =>
     simp only [FC._q,Option.some.injEq,
      Prod.mk.injEq] at h1
     rcases h1 with ⟨rfl,rfl,rfl⟩
     simpa only [_eK] using h2
   | cons head tail =>
     rcases head with ⟨st,combos⟩
     cases combos with
     | nil =>
       simp only [FC._q] at h1 ⊢
       exact ih _ _ _ h1
     | cons _j crest =>
       rw [FC._q] at h1 ⊢
       cases hc0 : !FC._bL cfg.rB st.depth cfg.leafKind _j with
       | true => simp only [hc0, ↓reduceIte] at h1 ⊢; exact ih _ _ _ h1
       | false =>
        simp only [hc0,Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        cases hinc:FC._c7 ((Nat.shiftLeft 1 st.below.length) - 1) _j st.incL with
        | none => simp only [hinc] at h1 ⊢; exact ih _ _ _ h1
        | some ni0 =>
         simp only [hinc] at h1 ⊢
         cases hbw:(if Nat.beq _j.length 1 then false
          else if Nat.beq _j.length 2 then
           FC._v (Nat.xor ((Nat.shiftLeft 1 st.below.length) - 1) (Nat.lor (FC._b _j 0) (FC._b _j 1))) st.rps
          else
           !Nat.beq (Nat.lor (Nat.lor (FC._b _j 0) (FC._b _j 1)) (FC._b _j 2)) ((Nat.shiftLeft 1 st.below.length) - 1) ||
           FC._v (Nat.xor ((Nat.shiftLeft 1 st.below.length) - 1) (Nat.lor (FC._b _j 0) (FC._b _j 1))) st.rps ||
           FC._v (Nat.xor ((Nat.shiftLeft 1 st.below.length) - 1) (Nat.lor (FC._b _j 0) (FC._b _j 2))) st.rps ||
           FC._v (Nat.xor ((Nat.shiftLeft 1 st.below.length) - 1) (Nat.lor (FC._b _j 1) (FC._b _j 2))) st.rps) with
         | true => simp only [hbw, ↓reduceIte] at h1 ⊢; exact ih _ _ _ h1
         | false =>
          simp only [hbw,Bool.false_eq_true, ↓reduceIte] at h1 ⊢
          rcases hadd:FC._Y st.below.length ((Nat.shiftLeft 1 st.below.length) - 1) 0 _j st.below st.outL st.rps st.pds st.trs st.tds with ⟨nb,no,nrps,npds,ntrs,ntds⟩
          simp only [hadd] at h1 ⊢
          let ni := ni0 ++ FC._cu ((Nat.shiftLeft 1 st.below.length) - 1) (_j.length - 1) _j
          cases hbl:(if Nat.beq cfg.s0 2 then
            Nat.ble (FC._y (Nat.xor (FC._b no 0) (Nat.land (FC._b no 0) (FC._b no 1)))+(6 - FC._b ni 1)) 1
           else
            Nat.ble (FC._y (Nat.xor (FC._b no 0) (Nat.land (FC._b no 0) (FC._b no 1)))+(6 - FC._b ni 1)) 1 ||
            Nat.ble (FC._y (Nat.xor (FC._b no 0) (Nat.land (FC._b no 0) (FC._b no 2)))+(6 - FC._b ni 2)) 1 ||
            Nat.ble (FC._y (Nat.xor (FC._b no 1) (Nat.land (FC._b no 1) (FC._b no 2)))+(6 - FC._b ni 2)) 1) with
          | true => simp only [ni,hbl, ↓reduceIte] at h1 ⊢; exact ih _ _ _ h1
          | false =>
           simp only [ni,hbl,Bool.false_eq_true, ↓reduceIte] at h1 ⊢
           let ndepth := st.depth + 1
           let ns1 := if Nat.beq st.depth 0 then _j.length else st.s1
           let ns2 := if Nat.beq st.depth 1 then _j.length else st.s2
           let _Z := if Nat.beq cfg.rB 0 then 0 else if Nat.beq cfg.rB 1 then cfg.s0 else cfg.s0 + ns1
           cases hpr:(cfg.hasPrev && Nat.ble cfg.rB ndepth && !FC._cA (FC._aU (FC._ae _Z nb)) (FC._cR cfg.prevPrefsBSTs ndepth)) with
           | true => simp only [ndepth,ns1,_Z,hpr, ↓reduceIte] at h1 ⊢; exact ih _ _ _ h1
           | false =>
            simp only [ndepth,ns1,_Z,hpr,Bool.false_eq_true, ↓reduceIte] at h1 ⊢
            cases hmd:FC._dU cfg.leafKind cfg.rB ndepth cfg.s0 ns1 ns2 nb no ni with
            | true => simp only [ndepth,ns1,ns2,ni,hmd, ↓reduceIte] at h1 ⊢; exact ih _ _ _ h1
            | false =>
             simp only [ndepth,ns1,ns2,ni,hmd,Bool.false_eq_true, ↓reduceIte] at h1 ⊢
             cases hov:(Nat.ble 17 nb.length || Nat.ble 15 ndepth) with
             | true => simp only [ndepth,hov, ↓reduceIte] at h1; simp at h1
             | false =>
              simp only [ndepth,hov,Bool.false_eq_true, ↓reduceIte] at h1 ⊢
              cases hp:FC._aE cfg ndepth ns1 ns2 nb no ni npds ntrs ntds tape sv0 with
              | none => simp only [ndepth,ns1,ns2,ni,hp] at h1; simp at h1
              | some p =>
               rcases p with ⟨tMid,svMid⟩
               simp only [ndepth,ns1,ns2,ni,hp] at h1 ⊢
               exact ih _ _ _ h1
theorem _B (cfg : FC._V) (k1 k2 : Nat) (st0 st1 st2 : List (FC._F × List (List Nat))) (t1 t2 : List Nat) (sv0 sv1 sv2 : List (List Nat)) (h1 : FC._q cfg k1 st0 t1 sv0 = some (st1, [], sv1)) (h2 : FC._q cfg k2 st1 t2 sv1 = some (st2, [], sv2)) : FC._q cfg (k1 + k2) st0 (t1 ++ t2) sv0 = some (st2, [], sv2) := by
 have h1' :
   FC._q cfg k1 st0 (t1 ++ t2) sv0 =
    some (st1, t2, sv1) := by
  simpa only [List.nil_append] using
   _gk cfg k1 st0 st1 t1 t2 [] sv0 sv1 h1
 exact _gK cfg k1 k2 st0 st1 st2 (t1 ++ t2) t2 []
  sv0 sv1 sv2 h1' h2
theorem _cG (l : List Nat) (i mask : Nat) : (FC._a4 l i mask).length = l.length := by
 induction l generalizing i with
 | nil => simp [FC._a4]
 | cons x xs ih =>
   cases i with
   | zero => simp [FC._a4]
   | succ i => simp [FC._a4,ih]
theorem _cY (useSlack : Bool) (full _g u : Nat) (below _t _aK incL : List Nat) (rem v : Nat) (req : List Nat) : (FC._aV useSlack full _g u below _t _aK incL rem v req).length = req.length := by
 induction rem generalizing v req with
 | zero => rfl
 | succ rem ih =>
   simp only [FC._aV]
   rw [ih]
   simp only [apply_ite,_cG,ite_self]
theorem _e0 (useSlack : Bool) (full _g : Nat) (below _t _aK incL : List Nat) (rem u : Nat) (req : List Nat) : (FC._ag useSlack full _g below _t _aK incL rem u req).length = req.length := by
 induction rem generalizing u req with
 | zero => rfl
 | succ rem ih =>
   simp only [FC._ag]
   rw [ih,_cY]
theorem _eL (v k : Nat) : (Nat.shiftLeft 1 v).testBit k = decide (v = k) := by
 simp [Nat.shiftLeft_eq,Nat.testBit_two_pow]
theorem _eg (req : List Nat) (u v x k : Nat) (hx : x < req.length) : (FC._b (FC._a4 req u (Nat.shiftLeft 1 v)) x).testBit k = true ↔ (FC._b req x).testBit k = true ∨ (x = u ∧ k = v) := by
 induction req generalizing u x with
 | nil => simp at hx
 | cons a req ih =>
   cases u with
   | zero =>
     cases x with
     | zero =>
       change (Nat.lor a (Nat.shiftLeft 1 v)).testBit k=true ↔
        a.testBit k=true∨(0=0∧k=v)
       simp only [Nat.lor,Nat.testBit_bitwise,Bool.or_false,
        _eL,Bool.or_eq_true,decide_eq_true_eq,true_and]
       tauto
     | succ x =>
       simp [FC._b,FC._a4]
   | succ u =>
     cases x with
     | zero =>
       simp [FC._b,FC._a4]
     | succ x =>
       have hx' : x < req.length := by simpa using hx
       simpa only [FC._b,FC._a4,
        Nat.succ.injEq] using ih u x hx'
def _cp (below:List Nat) (u v:Nat):Bool :=
 Nat.beq u v ||
  Nat.beq (Nat.land (Nat.shiftRight (FC._b below v) u) 1) 1
def _do
  (useSlack:Bool) (full:Nat) (below _t _aK incL:List Nat)
  (u v:Nat):Bool :=
 let dm := Nat.land (FC._b _t v)
  (Nat.xor full (FC._b _t u))
 let dp := Nat.land (FC._b _aK u)
  (Nat.xor full (FC._b _aK v))
 let slV := if useSlack then 6 - FC._b incL v else 0
 Nat.ble (FC._y dm+FC._y dp+slV) 1 ||
  (Nat.beq slV 0 && Nat.beq dm 0 && FC._G below dp) ||
  (Nat.beq slV 0 && Nat.beq dp 0 && FC._G below dm)
def _bg
  (useSlack:Bool) (full:Nat) (below _t _aK incL:List Nat)
  (u v:Nat):Prop :=
 _cp below u v=false ∧
  _do useSlack full below _t _aK incL u v=true
def _bQ
  (useSlack:Bool) (full:Nat) (below _t _aK incL:List Nat)
  (u v:Nat) (req:List Nat):List Nat :=
 if _cp below u v then req
 else if _do useSlack full below _t _aK incL u v then
  FC._a4 req u (Nat.shiftLeft 1 v)
 else req
theorem _fr (useSlack : Bool) (full : Nat) (below _t _aK incL : List Nat) (u v : Nat) (req : List Nat) : (_bQ useSlack full below _t _aK incL u v req).length = req.length := by
 simp only [_bQ,apply_ite,_cG,ite_self]
theorem _e1 (useSlack : Bool) (full : Nat) (below _t _aK incL : List Nat) (u v : Nat) (req : List Nat) (x k : Nat) (hx : x < req.length) : (FC._b (_bQ useSlack full below _t _aK incL u v req) x).testBit k = true ↔ (FC._b req x).testBit k = true ∨ (x = u ∧ k = v ∧ _bg useSlack full below _t _aK incL u v) := by
 cases hs:_cp below u v <;>
  cases hb:_do useSlack full below _t _aK incL u v <;>
  simp [_bQ,_bg,hs,hb]
 all_goals exact _eg req u v x k hx
theorem _eM (useSlack : Bool) (full _g u : Nat) (below _t _aK incL : List Nat) (rem v0 : Nat) (req : List Nat) (x k : Nat) (hx : x < req.length) : (FC._b (FC._aV useSlack full _g u below _t _aK incL rem v0 req) x).testBit k = true ↔ (FC._b req x).testBit k = true ∨ (x = u ∧ v0 ≤ k ∧ k < v0 + rem ∧ _bg useSlack full below _t _aK incL u k) := by
 induction rem generalizing v0 req with
 | zero =>
   simp [FC._aV] <;> omega
 | succ rem ih =>
   change
    (FC._b
     (FC._aV useSlack full _g u
      below _t _aK incL rem (v0+1)
      (_bQ useSlack full below _t _aK incL u v0 req))
     x).testBit k=true ↔ _
   have hx' :
     x < (_bQ useSlack full below _t _aK incL u v0 req).length := by
    simpa [_fr] using hx
   rw [ih (v0+1) _ hx',
    _e1 useSlack full below _t _aK incL u v0 req x k hx]
   constructor
   ·rintro ((h | ⟨hxu,hkv,he⟩) | ⟨hxu,hlo,hhi,he⟩)
    ·exact Or.inl h
    ·subst k
     exact Or.inr ⟨hxu, by omega, by omega, he⟩
    ·exact Or.inr ⟨hxu, by omega, by omega, he⟩
   ·rintro (h | ⟨hxu,hlo,hhi,he⟩)
    ·exact Or.inl (Or.inl h)
    ·by_cases hk:k=v0
     ·subst k
      exact Or.inl (Or.inr ⟨hxu,rfl,he⟩)
     ·exact Or.inr ⟨hxu, by omega, by omega, he⟩
theorem _eN (useSlack : Bool) (full _g : Nat) (below _t _aK incL : List Nat) (rem u0 : Nat) (req : List Nat) (x k : Nat) (hx : x < req.length) : (FC._b (FC._ag useSlack full _g below _t _aK incL rem u0 req) x).testBit k = true ↔ (FC._b req x).testBit k = true ∨ (u0 ≤ x ∧ x < u0 + rem ∧ k < _g ∧ _bg useSlack full below _t _aK incL x k) := by
 induction rem generalizing u0 req with
 | zero =>
   simp [FC._ag] <;> omega
 | succ rem ih =>
   change
    (FC._b
     (FC._ag useSlack full _g
      below _t _aK incL rem (u0+1)
      (FC._aV useSlack full _g u0
       below _t _aK incL _g 0 req)) x).testBit k=true ↔ _
   have hx' :
     x < (FC._aV useSlack full _g u0
      below _t _aK incL _g 0 req).length := by
    simpa [_cY] using hx
   rw [ih (u0+1) _ hx',
    _eM useSlack full _g u0
     below _t _aK incL _g 0 req x k hx]
   simp only [Nat.zero_le,Nat.zero_add,true_and]
   constructor
   ·rintro ((h | ⟨hxu,hk,he⟩) | ⟨hlo,hhi,hk,he⟩)
    ·exact Or.inl h
    ·subst x
     exact Or.inr ⟨by omega, by omega, hk, he⟩
    ·exact Or.inr ⟨by omega, by omega, hk, he⟩
   ·rintro (h | ⟨hlo,hhi,hk,he⟩)
    ·exact Or.inl (Or.inl h)
    ·by_cases hxu:x=u0
     ·subst x
      exact Or.inl (Or.inr ⟨rfl,hk,he⟩)
     ·exact Or.inr ⟨by omega, by omega, hk, he⟩
theorem _e2
  (useSlack:Bool) (full:Nat) (below _t _aK incL:List Nat)
  (u v:Nat) :
  _bg useSlack full below _t _aK incL u v ↔
   u ≠ v∧(FC._b below v).testBit u=false ∧
    let dm := Nat.land (FC._b _t v)
     (Nat.xor full (FC._b _t u))
    let dp := Nat.land (FC._b _aK u)
     (Nat.xor full (FC._b _aK v))
    let slV := if useSlack then 6 - FC._b incL v else 0
    (FC._y dm+FC._y dp+slV≤1 ∨
     (slV=0∧dm=0∧FC._G below dp=true) ∨
     (slV = 0 ∧ dp = 0 ∧ FC._G below dm = true)) := by
 have hb:=OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z5
  (FC._b below v) u
 have heq :
   Nat.beq (Nat.land
    (Nat.shiftRight (FC._b below v) u) 1) 1 =
    (FC._b below v).testBit u := by
  cases h₁ : Nat.beq (Nat.land
    (Nat.shiftRight (FC._b below v) u) 1) 1 <;>
   cases h₂ : (FC._b below v).testBit u <;>
   simp_all
 have hskip:_cp below u v=false ↔
   u ≠ v ∧ (FC._b below v).testBit u = false := by
  unfold _cp
  rw [heq]
  by_cases huv:u=v
  ·subst v
   simp
  ·have hn : Nat.beq u v = false := by
    cases h:Nat.beq u v with
    | false => rfl
    | true => exact False.elim (huv (Nat.eq_of_beq_eq_true h))
   simp [hn,huv]
 unfold _bg
 rw [hskip]
 simp [_do,or_assoc,and_assoc]
theorem _db
    (useSlack:Bool) (full _g:Nat) (below _t _aK incL req0:List Nat)
    (hreq_len:req0.length=_g) :
    let fullReq := FC._ag useSlack full _g
      below _t _aK incL _g 0 req0
    fullReq.length=_g ∧
    ∀ u < _g, ∀ v,
      (FC._b fullReq u).testBit v=true ↔
        (FC._b req0 u).testBit v=true ∨
        (v < _g∧u ≠ v∧(FC._b below v).testBit u=false ∧
          let dm := Nat.land (FC._b _t v)
            (Nat.xor full (FC._b _t u))
          let dp := Nat.land (FC._b _aK u)
            (Nat.xor full (FC._b _aK v))
          let slV := if useSlack then 6 - FC._b incL v else 0
          (FC._y dm+FC._y dp+slV≤1 ∨
           (slV=0∧dm=0∧FC._G below dp=true) ∨
           (slV = 0 ∧ dp = 0 ∧ FC._G below dm = true))) := by
  dsimp only
  constructor
  · simpa [_e0] using hreq_len
  · intro u hu v
    have hu' : u < req0.length := by simpa [hreq_len] using hu
    simpa [_e2,hu] using
      (_eN useSlack full _g below _t _aK incL
        _g 0 req0 u v hu')
theorem _jp (_C : Nat) (l : List Nat) : (∃ x ∈ l, _C.testBit x = false) → ∃ pre w suf, l = pre ++ w :: suf ∧ _C.testBit w = false ∧ ∀ u ∈ pre, _C.testBit u = true := by
 induction l with
 | nil =>
   simp
 | cons a l ih =>
   intro h
   by_cases ha:_C.testBit a=false
   ·exact ⟨[], a, l, rfl, ha, by simp⟩
   ·have hat : _C.testBit a = true := by
     cases hb:_C.testBit a <;> simp_all
    have hex : ∃ x ∈ l, _C.testBit x = false := by
     rcases h with ⟨x,hx,_d5⟩
     simp only [List.mem_cons] at hx
     rcases hx with rfl | hx
     ·exact False.elim (ha _d5)
     ·exact ⟨x,hx,_d5⟩
    rcases ih hex with ⟨pre,w,suf,heq,hw,hp⟩
    refine ⟨a :: pre,w,suf, ?_,hw, ?_⟩
    ·simpa only [List.cons_append] using congrArg (List.cons a) heq
    ·intro u hu
     simp only [List.mem_cons] at hu
     rcases hu with rfl | hu
     ·exact hat
     ·exact hp u hu
theorem _dc (_C v rv : Nat) : (Nat.beq (Nat.land (Nat.shiftRight _C v) 1) 0 && Nat.beq (Nat.land _C rv) rv) = true ↔ _C.testBit v = false ∧ Nat.land _C rv = rv := by
 rw [Bool.and_eq_true,
  OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z6,Nat.beq_eq]
theorem _fs (_C v0 : Nat) (rvs : List Nat) (v : Nat) (h : FC._aD _C v0 rvs = some v) : v0 ≤ v ∧ v < v0 + rvs.length ∧ _C.testBit v = false := by
 induction rvs generalizing v0 with
 | nil =>
   simp [FC._aD] at h
 | cons rv rvs ih =>
   by_cases hc :
     (Nat.beq (Nat.land (Nat.shiftRight _C v0) 1) 0 &&
      Nat.beq (Nat.land _C rv) rv)=true
   ·have hv : v0 = v := by
     simp only [FC._aD,if_pos hc,
      Option.some.injEq] at h
     exact h
    subst v
    have hb:=(_dc _C v0 rv).mp hc
    simp only [List.length_cons]
    exact ⟨by omega, by omega, hb.1⟩
   ·have hr:FC._aD _C (v0+1) rvs =
      some v := by
     simpa only [FC._aD,if_neg hc] using h
    obtain ⟨hl,hu,hb⟩:=ih (v0+1) hr
    simp only [List.length_cons]
    exact ⟨by omega, by omega, hb⟩
theorem _ft (_C v0 : Nat) (rvs : List Nat) (h : FC._aD _C v0 rvs = none) : ∀ k < rvs.length, _C.testBit (v0 + k) = true ∨ Nat.land _C (FC._b rvs k) ≠ FC._b rvs k := by
 induction rvs generalizing v0 with
 | nil =>
   simp
 | cons rv rvs ih =>
   by_cases hc :
     (Nat.beq (Nat.land (Nat.shiftRight _C v0) 1) 0 &&
      Nat.beq (Nat.land _C rv) rv)=true
   ·simp only [FC._aD,if_pos hc] at h
    contradiction
   ·have hr:FC._aD _C (v0+1) rvs =
      none := by
     simpa only [FC._aD,if_neg hc] using h
    intro k hk
    cases k with
    | zero =>
      have hn :
        ¬ (_C.testBit v0=false∧Nat.land _C rv=rv) :=
       fun hh => hc ((_dc _C v0 rv).mpr hh)
      have hd :
        _C.testBit v0 = true ∨ Nat.land _C rv ≠ rv := by
       cases hb:_C.testBit v0 with
       | false =>
         exact Or.inr (fun he => hn ⟨hb,he⟩)
       | true =>
         exact Or.inl rfl
      simpa [FC._b] using hd
    | succ k =>
      have hk' : k < rvs.length := by
       simp only [List.length_cons] at hk
       omega
      have hd:=ih (v0+1) hr k hk'
      simpa [FC._b,Nat.add_assoc,Nat.add_comm,
       Nat.add_left_comm] using hd
theorem _fu (_g : Nat) (req : List Nat) (perm : List Nat) (hreq_len : req.length = _g) (_bs : ∀ v < _g, FC._b req v < Nat.shiftLeft 1 _g) (_cf : perm.length = _g) (_ac : perm.Nodup) (_bm : ∀ v ∈ perm, v < _g) (_j2 : ∀ u < _g, ∀ v < _g, (FC._b req v).testBit u = true → FC._w u v perm = true) : FC._dH _g 0 req = true := by
  classical
  have hperm : perm.toFinset = Finset.range _g := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      exact Finset.mem_range.mpr (_bm x (List.mem_toFinset.mp hx))
    · have hc : perm.toFinset.card = _g := by
        simpa [List.toFinset_card_of_nodup _ac] using _cf
      simp [hc]
  have hgo:∀ rem _C,
      rem+((Finset.range _g).filter
        (fun i => _C.testBit i=true)).card=_g →
      FC._dH rem _C req = true := by
    intro rem
    induction rem with
    | zero =>
        intro _C _ce
        rfl
    | succ rem ih =>
        intro _C _ce
        have hex : ∃ x ∈ perm, _C.testBit x = false := by
          by_contra hn
          have hall : ∀ x ∈ perm, _C.testBit x = true := by
            intro x hx
            have hf : _C.testBit x ≠ false := by
              intro hb
              exact hn ⟨x,hx,hb⟩
            cases hb:_C.testBit x with
            | false => exact False.elim (hf hb)
            | true => rfl
          have hs :
              (Finset.range _g).filter
                  (fun i => _C.testBit i = true) = Finset.range _g := by
            ext x
            simp only [Finset.mem_filter,Finset.mem_range]
            constructor
            · exact And.left
            · intro hx
              have hm : x ∈ perm := by
                apply List.mem_toFinset.mp
                rw [hperm]
                exact Finset.mem_range.mpr hx
              exact ⟨hx,hall x hm⟩
          rw [hs] at _ce
          simp only [Finset.card_range] at _ce
          omega
        obtain ⟨pre,w,suf,heq,hw,hp⟩:=_jp _C perm hex
        have hwm : w ∈ perm := by
          rw [heq]
          simp
        have hwb:w < _g:=_bm w hwm
        have hland :
            Nat.land _C (FC._b req w) =
              FC._b req w := by
          apply (OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z12 _ _).2
          intro u hu
          have hpow : FC._b req w < 2 ^ _g := by
            simpa [Nat.shiftLeft_eq] using _bs w hwb
          have hub : u < _g := by
            by_contra hn
            have hle:_g ≤ u:=Nat.le_of_not_gt hn
            have hpp:2 ^ _g≤2 ^ u :=
              Nat.pow_le_pow_right (by omega) hle
            have hlt:FC._b req w < 2 ^ u :=
              lt_of_lt_of_le hpow hpp
            have hb : (FC._b req w).testBit u = false := by
              simp [Nat.testBit,Nat.shiftRight_eq_div_pow,
                Nat.div_eq_of_lt hlt]
            rw [hb] at hu
            contradiction
          have hab:PB._w u w (pre ++ w :: suf) =
              true := by
            have hh:=_j2 u hub w hwb hu
            rw [_bO,heq] at hh
            exact hh
          have hnd : (pre ++ w :: suf).Nodup := by
            simpa [heq] using _ac
          have hum:u ∈ pre :=
            (PB._bX u w pre suf hnd).mp hab
          exact hp u hum
        cases hf:FC._aD _C 0 req with
        | none =>
            have hd:=_ft _C 0 req hf w
              (by simpa [hreq_len] using hwb)
            simp only [Nat.zero_add] at hd
            rcases hd with hb | hn
            · rw [hw] at hb
              contradiction
            · exact False.elim (hn hland)
        | some v =>
            obtain ⟨_,hvb,hvf⟩ :=
              _fs _C 0 req v hf
            have hv : v < _g := by
              simpa [hreq_len] using hvb
            let s := (Finset.range _g).filter
              (fun i => _C.testBit i=true)
            have hvnot : v ∉ s := by
              simp [s,hvf]
            have hsingle (i:Nat) :
                (Nat.shiftLeft 1 v).testBit i = decide (i = v) := by
              simp [Nat.shiftLeft_eq,Nat.testBit_two_pow,eq_comm]
            have _jL (i:Nat) :
                (Nat.lor _C (Nat.shiftLeft 1 v)).testBit i =
                  (_C.testBit i || (Nat.shiftLeft 1 v).testBit i) := by
              first
              | exact Nat.testBit_lor _C (Nat.shiftLeft 1 v) i
              | simpa only [Nat.lor_eq] using
                  (Nat.testBit_lor _C (Nat.shiftLeft 1 v) i)
              | simp [Nat.lor,Nat.testBit_lor]
            have hs :
                (Finset.range _g).filter
                    (fun i =>
                      (Nat.lor _C (Nat.shiftLeft 1 v)).testBit i=true) =
                  insert v s := by
              ext i
              simp only [s,Finset.mem_filter,Finset.mem_range,
                Finset.mem_insert]
              rw [_jL,hsingle]
              simp only [Bool.or_eq_true,decide_eq_true_eq]
              constructor
              · rintro ⟨hi,hb | he⟩
                · exact Or.inr ⟨hi,hb⟩
                · exact Or.inl he
              · rintro (rfl | ⟨hi,hb⟩)
                · exact ⟨hv,Or.inr rfl⟩
                · exact ⟨hi,Or.inl hb⟩
            have _h0 :
                rem+((Finset.range _g).filter
                  (fun i =>
                    (Nat.lor _C (Nat.shiftLeft 1 v)).testBit i=true)).card =
                  _g := by
              rw [hs,Finset.card_insert_of_notMem hvnot]
              change rem+(s.card+1)=_g
              change rem+1+s.card=_g at _ce
              omega
            have hh:=ih (Nat.lor _C (Nat.shiftLeft 1 v)) _h0
            simpa [FC._dH,hf] using hh
  apply hgo _g 0
  simp
private theorem _a9 (b r:Bool) :
  (if b then true else r) = (b || r) := by
 cases b <;> rfl
private theorem _bk (l : List Nat) (i : Nat) : FC._b l i = PB._b l i := by
  first
  | exact _W l i
  | rfl
  | induction l generalizing i with
    | nil =>
        cases i <;> simp [FC._b,PB._b]
    | cons a as_ ih =>
        cases i <;> simp_all [FC._b,PB._b]
private theorem _ik (n : Nat) : FC._y n = PB._y n := by
 first
 | exact _aM n
 | rfl
 | simp [FC._y,PB._y]
private theorem _gl : ∀ (bs : List Nat) (_bR : Nat) (pre : List Nat), pre.length = _bR → FC._a3 _bR bs = (PB._n bs.length _bR).map (fun i => Nat.xor (PB._b (pre ++ bs) i) (Nat.shiftLeft 1 i)) := by
  intro bs
  induction bs with
  | nil =>
      intro _bR pre hp
      simp [FC._a3,PB._n]
  | cons b bs ih =>
      intro _bR pre hp
      have _cf : (pre ++ [b]).length = _bR + 1 := by simp [hp]
      have hget : PB._b (pre ++ (b :: bs)) _bR = b := by
        have hle : pre.length ≤ _bR := by omega
        rw [PB._fc pre (b :: bs) _bR hle]
        simp [hp,PB._b]
      simp only [List.length_cons,FC._a3,
        PB._n,List.map_cons,hget,
        ih (_bR+1) (pre ++ [b]) _cf,List.append_assoc,
        List.singleton_append]
theorem _dZ (below : List Nat) : FC._a3 0 below = (PB._n below.length 0).map (fun i => Nat.xor (PB._b below i) (Nat.shiftLeft 1 i)) := by
  simpa using _gl below 0 [] rfl
private theorem _gm (full x ltx outx : Nat) (below _t outL : List Nat) : ∀ rem y, FC._cW full x ltx outx below _t outL rem y = ((PB._n rem y).any fun z => Nat.beq ltx (PB._b _t z) && PB._G below (Nat.land outx (Nat.xor full (PB._b outL z))) && PB._G below (Nat.land (PB._b outL z) (Nat.xor full outx))) := by
  intro rem
  induction rem with
  | zero =>
      intro y
      simp [FC._cW,PB._n]
  | succ rem ih =>
      intro y
      simp only [FC._cW,PB._n,
        List.any_cons,_a9,ih,_cn,_bk]
private theorem _gn (full _g : Nat) (below _t outL : List Nat) : ∀ rem x, FC._ct full _g below _t outL rem x = ((PB._n rem x).any fun z => FC._cW full z (PB._b _t z) (PB._b outL z) below _t outL (_g - (z + 1)) (z + 1)) := by
  intro rem
  induction rem with
  | zero =>
      intro x
      simp [FC._ct,PB._n]
  | succ rem ih =>
      intro x
      simp only [FC._ct,PB._n,
        List.any_cons,_a9,ih,_bk]
theorem _hb (full _g : Nat) (below _t outL : List Nat) : FC._ct full _g below _t outL _g 0 = ((PB._n _g 0).any fun x => (PB._n (_g - (x + 1)) (x + 1)).any fun y => Nat.beq (PB._b _t x) (PB._b _t y) && PB._G below (Nat.land (PB._b outL x) (Nat.xor full (PB._b outL y))) && PB._G below (Nat.land (PB._b outL y) (Nat.xor full (PB._b outL x)))) := by
  simp only [_gn,_gm]
private theorem _go (full x ltx outx : Nat) (below _t outL incL : List Nat) : ∀ rem y, FC._cX full x ltx outx below _t outL incL rem y = ((PB._n rem y).any fun z => Nat.beq (PB._b incL z) 6 && Nat.beq outx (PB._b outL z) && PB._G below (Nat.land ltx (Nat.xor full (PB._b _t z))) && PB._G below (Nat.land (PB._b _t z) (Nat.xor full ltx))) := by
  intro rem
  induction rem with
  | zero =>
      intro y
      simp [FC._cX,PB._n]
  | succ rem ih =>
      intro y
      simp only [FC._cX,PB._n,
        List.any_cons,_a9,ih,_cn,_bk]
private theorem _gp (full n : Nat) (below _t outL incL : List Nat) : ∀ rem x, FC._bH full n below _t outL incL rem x = ((PB._n rem x).any fun z => Nat.beq (PB._b incL z) 6 && FC._cX full z (PB._b _t z) (PB._b outL z) below _t outL incL (n - (z + 1)) (z + 1)) := by
  intro rem
  induction rem with
  | zero =>
      intro x
      simp [FC._bH,PB._n]
  | succ rem ih =>
      intro x
      simp only [FC._bH,PB._n,
        List.any_cons,_a9,ih,_bk]
theorem _eb (full n : Nat) (below _t outL incL : List Nat) : FC._bH full n below _t outL incL n 0 = ((PB._n n 0).any fun x => Nat.beq (PB._b incL x) 6 && (PB._n (n - (x + 1)) (x + 1)).any fun y => Nat.beq (PB._b incL y) 6 && Nat.beq (PB._b outL x) (PB._b outL y) && PB._G below (Nat.land (PB._b _t x) (Nat.xor full (PB._b _t y))) && PB._G below (Nat.land (PB._b _t y) (Nat.xor full (PB._b _t x)))) := by
  simp only [_gp,_go]
private theorem _hc (sm : Nat) : ∀ (l : List Nat) (w : Nat) (pre : List Nat), pre.length = w → FC._bt sm w l = ((PB._n l.length w).all fun z => if Nat.beq (Nat.land (Nat.shiftRight sm z) 1) 1 then true else Nat.beq (Nat.land (PB._b (pre ++ l) z) sm) sm) := by
  intro l
  induction l with
  | nil =>
      intro w pre hp
      simp [FC._bt,PB._n]
  | cons a rest ih =>
      intro w pre hp
      have _cf : (pre ++ [a]).length = w + 1 := by simp [hp]
      have hget : PB._b (pre ++ (a :: rest)) w = a := by
        have hle : pre.length ≤ w := by omega
        rw [PB._fc pre (a :: rest) w hle]
        simp [hp,PB._b]
      simp only [List.length_cons,FC._bt,
        PB._n,List.all_cons,hget,
        ih (w+1) (pre ++ [a]) _cf,List.append_assoc,
        List.singleton_append]
private theorem _gL (sm : Nat) (_t : List Nat) : FC._bt sm 0 _t = ((PB._n _t.length 0).all fun w => if Nat.beq (Nat.land (Nat.shiftRight sm w) 1) 1 then true else Nat.beq (Nat.land (PB._b _t w) sm) sm) := by
  simpa using _hc sm _t 0 [] rfl
private theorem _hd (n : Nat) (_t : List Nat) : ∀ rem sm, FC._bT n _t rem sm = ((PB._n rem sm).any fun z => Nat.ble (PB._y z + 1) n && FC._bt z 0 _t) := by
  intro rem
  induction rem with
  | zero =>
      intro sm
      simp [FC._bT,PB._n]
  | succ rem ih =>
      intro sm
      simp only [FC._bT,PB._n,
        List.any_cons,_a9,ih,_ik]
theorem _gq (_t : List Nat) (_o : Nat) : FC._bT _t.length _t _o 1 = ((PB._n _o 1).any fun sm => Nat.ble (PB._y sm + 1) _t.length && (PB._n _t.length 0).all fun w => if Nat.beq (Nat.land (Nat.shiftRight sm w) 1) 1 then true else Nat.beq (Nat.land (PB._b _t w) sm) sm) := by
  simp only [_hd,_gL]
private theorem _fv (t : Nat) : ∀ rem i, FC._cm t rem i = (PB._n rem i).filter (fun j => Nat.beq (Nat.land (Nat.shiftRight t j) 1) 1) := by
  intro rem
  induction rem with
  | zero =>
      intro i
      simp [FC._cm,PB._n]
  | succ rem ih =>
      intro i
      simp only [FC._cm,PB._n,
        List.filter_cons,ih]
private theorem _gM (k:Nat) (_t outL:List Nat) :
  ∀ l,
   FC._hz k _t outL l =
    (l.any fun c =>
     Nat.beq (Nat.land (Nat.shiftRight (PB._b _t c) k) 1) 1 ||
     Nat.beq (Nat.land (Nat.shiftRight (PB._b outL c) k) 1) 1) := by
 intro l
 induction l with
 | nil => simp [FC._hz]
 | cons c cs ih =>
   simp only [FC._hz,List.any_cons,ih,Bool.or_assoc,
    _bk]
private theorem _gr (a k : Nat) (arr : List Nat) : ∀ l, FC._du a k arr l = (l.any fun b => !Nat.beq b a && Nat.beq (Nat.land (Nat.shiftRight (PB._b arr b) k) 1) 0) := by
  intro l
  induction l with
  | nil => simp [FC._du]
  | cons b bs ih =>
      simp only [FC._du,List.any_cons,ih,_bk]
private theorem _f1 (k : Nat) (_t outL arr tEls : List Nat) : ∀ l, FC._cb k _t outL arr tEls l = (l.any fun a => Nat.beq (Nat.land (Nat.shiftRight (PB._b _t a) k) 1) 0 && Nat.beq (Nat.land (Nat.shiftRight (PB._b outL a) k) 1) 0 && (tEls.any fun b => !Nat.beq b a && Nat.beq (Nat.land (Nat.shiftRight (PB._b arr b) k) 1) 0)) := by
  intro l
  induction l with
  | nil => simp [FC._cb]
  | cons a as_ ih =>
      simp only [FC._cb,List.any_cons,ih,
        _gr,_bk]
private theorem _e3
  (t:Nat) (_t outL arr tEls:List Nat) :
  ∀ rem k,
   FC._bv t _t outL arr tEls rem k =
    ((PB._n rem k).any fun z =>
     Nat.beq (Nat.land (Nat.shiftRight t z) 1) 0 &&
     (tEls.any fun c =>
      Nat.beq (Nat.land (Nat.shiftRight (PB._b _t c) z) 1) 1 ||
      Nat.beq (Nat.land (Nat.shiftRight (PB._b outL c) z) 1) 1) &&
     (tEls.any fun a =>
      Nat.beq (Nat.land (Nat.shiftRight (PB._b _t a) z) 1) 0 &&
      Nat.beq (Nat.land (Nat.shiftRight (PB._b outL a) z) 1) 0 &&
      (tEls.any fun b =>
       !Nat.beq b a &&
       Nat.beq (Nat.land (Nat.shiftRight (PB._b arr b) z) 1) 0))) := by
 intro rem
 induction rem with
 | zero =>
   intro k
   simp [FC._bv,PB._n]
 | succ rem ih =>
   intro k
   simp only [FC._bv,PB._n,
    List.any_cons,_a9,ih,_gM,
    _f1]
theorem _gN (n _g _o:Nat) (_t outL trs:List Nat) :
  FC._cB n _g _o _t outL trs =
   (trs.any fun t =>
    if !Nat.beq (Nat.land t _o) t then false
    else
     let tEls := (PB._n _g 0).filter fun i =>
      Nat.beq (Nat.land (Nat.shiftRight t i) 1) 1
     let hasLt := (PB._n n 0).any fun k =>
      Nat.beq (Nat.land (Nat.shiftRight t k) 1) 0 &&
      (tEls.any fun c =>
       Nat.beq (Nat.land (Nat.shiftRight (PB._b _t c) k) 1) 1 ||
       Nat.beq (Nat.land (Nat.shiftRight (PB._b outL c) k) 1) 1) &&
      (tEls.any fun a =>
       Nat.beq (Nat.land (Nat.shiftRight (PB._b _t a) k) 1) 0 &&
       Nat.beq (Nat.land (Nat.shiftRight (PB._b outL a) k) 1) 0 &&
       (tEls.any fun b =>
        !Nat.beq b a &&
        Nat.beq (Nat.land (Nat.shiftRight (PB._b _t b) k) 1) 0))
     let hasGt := (PB._n n 0).any fun k =>
      Nat.beq (Nat.land (Nat.shiftRight t k) 1) 0 &&
      (tEls.any fun c =>
       Nat.beq (Nat.land (Nat.shiftRight (PB._b _t c) k) 1) 1 ||
       Nat.beq (Nat.land (Nat.shiftRight (PB._b outL c) k) 1) 1) &&
      (tEls.any fun a =>
       Nat.beq (Nat.land (Nat.shiftRight (PB._b _t a) k) 1) 0 &&
       Nat.beq (Nat.land (Nat.shiftRight (PB._b outL a) k) 1) 0 &&
       (tEls.any fun b =>
        !Nat.beq b a &&
        Nat.beq (Nat.land (Nat.shiftRight (PB._b outL b) k) 1) 0))
     !(hasLt && hasGt)) := by
 induction trs with
 | nil =>
   simp [FC._cB]
 | cons t ts ih =>
   simp only [FC._cB,List.any_cons,ih,
    _fv,_e3]
   split <;> simp_all [_a9]
theorem _fw (perm : List Nat) (u v : Nat) (_ac : perm.Nodup) (hu : u ∈ perm) (hv : v ∈ perm) (hne : u ≠ v) : PB._w u v perm = true ∨ PB._w v u perm = true := by
 rcases List.append_of_mem hv with ⟨pre,suf,rfl⟩
 rcases List.mem_append.mp hu with hpre | hsuf
 ·left
  exact (PB._bX u v pre suf _ac).2 hpre
 ·have hus : u ∈ suf := by
   simpa [hne,Ne.symm hne] using hsuf
  rcases List.append_of_mem hus with ⟨s1,s2,hs⟩
  subst suf
  have hn : ((pre ++ v :: s1) ++ u :: s2).Nodup := by
   simpa [List.append_assoc] using _ac
  right
  have hb :=
   (PB._bX
    v u (pre ++ v :: s1) s2 hn).2
    (by simp)
  simpa [List.append_assoc] using hb
theorem _dd (_g full : Nat) (below _t outL incL req0 : List Nat) (perm : List Nat) (hreq_len : req0.length = _g) (hreq_lt : ∀ v < _g, PB._b req0 v < Nat.shiftLeft 1 _g) (_bm : perm ∈ (PB._aX _g _g req0 0).filter (PB._aY full below _t outL)) : perm ∈ FC._aX _g _g (FC._ag false full _g below _t outL incL _g 0 req0) 0 := by
 rcases List.mem_filter.mp _bm with ⟨htopo,hdef⟩
 rcases (PB._dQ _g req0 perm).1 htopo with
  ⟨_cf,_ac,hmem_bound,horder⟩
 have hdefects :=
  (PB._eE
   full below _t outL perm _ac).1 hdef
 have _iB : perm.toFinset ⊆ Finset.range _g := by
  intro x hx
  exact Finset.mem_range.mpr (hmem_bound x (List.mem_toFinset.mp hx))
 have _gf : perm.toFinset.card = _g := by
  rw [List.toFinset_card_of_nodup _ac,_cf]
 have heq : perm.toFinset = Finset.range _g := by
  apply Finset.eq_of_subset_of_card_le _iB
  simpa [_gf]
 have hall : ∀ x < _g, x ∈ perm := by
  intro x hx
  apply List.mem_toFinset.mp
  rw [heq]
  exact Finset.mem_range.mpr hx
 have _b9:=_db false full _g
  below _t outL incL req0 hreq_len
 rw [_iH]
 apply (PB._dQ _g _ perm).2
 refine ⟨_cf,_ac,hmem_bound, ?_⟩
 intro x y hy _d5
 have hfast :
   (FC._b
    (FC._ag false full _g
     below _t outL incL _g 0 req0) y).testBit x = true := by
  simpa only [_W] using _d5
 have hnew:=(_b9.2 y hy x).1 hfast
 simp [_W,_aM,_cn] at hnew
 rcases hnew with hold | ⟨hx,hne,_bi,hbad⟩
 ·exact horder x y hy hold
 ·have hnot : PB._w y x perm ≠ true := by
   intro hbefore
   have hgood:=hdefects y x hbefore _bi
   simp [_W,_aM,_cn] at hgood
   rcases hgood with ⟨hlarge,hnchain1,hnchain2⟩
   rcases hbad with hsmall | hchain1 | hchain2
   ·omega
   ·have hf:=hnchain1 hchain1.1
    simp [hchain1.2] at hf
   ·have hf:=hnchain2 hchain2.1
    simp [hchain2.2] at hf
  rcases _fw perm y x _ac
    (hall y hy) (hall x hx) hne with hb | hb
  ·exact False.elim (hnot hb)
  ·exact hb
theorem _d8 (leafKind rB s0 s1 s2 : Nat) (below outL incL trs : List Nat) (gpsBool : List (List Nat)) (perm_true : List Nat) (hbool : PB._as leafKind rB s0 s1 s2 below outL incL trs = some gpsBool) (_bm : perm_true ∈ gpsBool) : ∃ gpsFast, FC._as leafKind rB s0 s1 s2 below outL incL trs = some gpsFast ∧ perm_true ∈ gpsFast := by
 unfold PB._as at hbool
 unfold FC._as
 try dsimp only at hbool ⊢
 have hm0:FC._ej=PB._ej:=rfl
 rw [hm0,_W,_W]
 cases hc0:((Nat.beq leafKind 3 || Nat.beq leafKind 4 || Nat.beq leafKind 5) &&
   !PB._ej leafKind (PB._b incL 0)
    (PB._b incL 1))
 ·simp only [hc0,Bool.false_ne_true,if_false] at hbool ⊢
  try dsimp only at hbool ⊢
  set n:=below.length
  set _g:=if Nat.beq rB 0 then s0 else if Nat.beq rB 1 then s0+s1 else s0+s1+s2
  set full:=(Nat.shiftLeft 1 n) - 1
  set _o:=(Nat.shiftLeft 1 _g) - 1
  set _t:=(PB._n n 0).map fun i =>
   Nat.xor (PB._b below i) (Nat.shiftLeft 1 i)
  have hlt_eq:FC._a3 0 below=_t:=_dZ below
  have hlt_len : _t.length = n := by
   simp [_t,PB._dk]
  rw [hlt_eq]
  have hvg1:FC._ct full _g below _t outL _g 0 =
    ((PB._n _g 0).any fun x =>
     (PB._n (_g - (x+1)) (x+1)).any fun y =>
      Nat.beq (PB._b _t x) (PB._b _t y) &&
      PB._G below
       (Nat.land (PB._b outL x)
        (Nat.xor full (PB._b outL y))) &&
      PB._G below
       (Nat.land (PB._b outL y)
        (Nat.xor full (PB._b outL x)))) :=
   _hb full _g below _t outL
  have hvg2:=_eb full n below _t outL incL
  have hind:FC._bT n _t _o 1 =
    ((PB._n _o 1).any fun sm =>
     Nat.ble (PB._y sm+1) n &&
     (PB._n n 0).all fun w =>
      if Nat.beq (Nat.land (Nat.shiftRight sm w) 1) 1 then true
      else Nat.beq (Nat.land (PB._b _t w) sm) sm) := by
   rw [← hlt_len]
   exact _gq _t _o
  have htr:=_gN n _g _o _t outL trs
  rw [hvg1,hvg2,hind,htr]
  cases c1:((PB._n _g 0).any fun x =>
   (PB._n (_g - (x+1)) (x+1)).any fun y =>
    Nat.beq (PB._b _t x) (PB._b _t y) &&
    PB._G below
     (Nat.land (PB._b outL x)
      (Nat.xor full (PB._b outL y))) &&
    PB._G below
     (Nat.land (PB._b outL y)
      (Nat.xor full (PB._b outL x))))
  ·simp only [c1,Bool.false_ne_true,if_false] at hbool ⊢
   cases c2:((PB._n n 0).any fun x =>
    Nat.beq (PB._b incL x) 6 &&
    (PB._n (n - (x+1)) (x+1)).any fun y =>
     Nat.beq (PB._b incL y) 6 &&
     Nat.beq (PB._b outL x) (PB._b outL y) &&
     PB._G below
      (Nat.land (PB._b _t x)
       (Nat.xor full (PB._b _t y))) &&
     PB._G below
      (Nat.land (PB._b _t y)
       (Nat.xor full (PB._b _t x))))
   ·simp only [c2,Bool.false_ne_true,if_false] at hbool ⊢
    cases c3:((PB._n _o 1).any fun sm =>
     Nat.ble (PB._y sm+1) n &&
     (PB._n n 0).all fun w =>
      if Nat.beq (Nat.land (Nat.shiftRight sm w) 1) 1 then true
      else Nat.beq (Nat.land (PB._b _t w) sm) sm)
    ·simp only [c3,Bool.false_ne_true,if_false] at hbool ⊢
     cases c4:(trs.any fun t =>
      if !Nat.beq (Nat.land t _o) t then false
      else
       let tEls := (PB._n _g 0).filter fun i =>
        Nat.beq (Nat.land (Nat.shiftRight t i) 1) 1
       let hasLt := (PB._n n 0).any fun k =>
        Nat.beq (Nat.land (Nat.shiftRight t k) 1) 0 &&
        (tEls.any fun c =>
         Nat.beq (Nat.land (Nat.shiftRight (PB._b _t c) k) 1) 1 ||
         Nat.beq (Nat.land (Nat.shiftRight (PB._b outL c) k) 1) 1) &&
        (tEls.any fun a =>
         Nat.beq (Nat.land (Nat.shiftRight (PB._b _t a) k) 1) 0 &&
         Nat.beq (Nat.land (Nat.shiftRight (PB._b outL a) k) 1) 0 &&
         (tEls.any fun b =>
          !Nat.beq b a &&
          Nat.beq (Nat.land (Nat.shiftRight (PB._b _t b) k) 1) 0))
       let hasGt := (PB._n n 0).any fun k =>
        Nat.beq (Nat.land (Nat.shiftRight t k) 1) 0 &&
        (tEls.any fun c =>
         Nat.beq (Nat.land (Nat.shiftRight (PB._b _t c) k) 1) 1 ||
         Nat.beq (Nat.land (Nat.shiftRight (PB._b outL c) k) 1) 1) &&
        (tEls.any fun a =>
         Nat.beq (Nat.land (Nat.shiftRight (PB._b _t a) k) 1) 0 &&
         Nat.beq (Nat.land (Nat.shiftRight (PB._b outL a) k) 1) 0 &&
         (tEls.any fun b =>
          !Nat.beq b a &&
          Nat.beq (Nat.land (Nat.shiftRight (PB._b outL b) k) 1) 0))
       !(hasLt && hasGt))
     ·simp only [c4,Bool.false_ne_true,if_false] at hbool ⊢
      try dsimp only at hbool ⊢
      rw [_gj]
      set req0:=PB._aB rB s0 s1 s2 _g below
      cases c5:((PB._aX _g _g req0 0).filter
        (PB._aY full below _t outL)).isEmpty
      ·simp only [c5,Bool.false_ne_true,if_false] at hbool
       injection hbool with hgps
       rw [← hgps] at _bm
       have hmFast :=
        _dd _g full below _t outL incL
         req0 perm_true
         (PB._gT rB s0 s1 s2 _g below)
         (PB._fQ rB s0 s1 s2 _g below)
         _bm
       set gpsFast:=FC._aX _g _g
        (FC._ag false full _g below _t outL incL
         _g 0 req0) 0
       have hne : gpsFast.isEmpty = false := by
        cases h:gpsFast with
        | nil => simp [h] at hmFast
        | cons _ _ => rfl
       simp only [hne,Bool.false_ne_true,if_false]
       exact ⟨gpsFast,rfl,hmFast⟩
      ·simp only [c5,if_pos rfl] at hbool
       nomatch hbool
     ·simp only [c4,if_pos rfl] at hbool
      nomatch hbool
    ·simp only [c3,if_pos rfl] at hbool
     nomatch hbool
   ·simp only [c2,if_pos rfl] at hbool
    nomatch hbool
  ·simp only [c1,if_pos rfl] at hbool
   nomatch hbool
 ·simp only [hc0,if_pos rfl] at hbool
  nomatch hbool
theorem _gs (D z : Nat) (prs : List (Nat × Nat × Nat)) (acc : Nat) : FC._ad D z prs acc = PB._ad D z prs acc := by
 induction prs generalizing acc with
 | nil =>
   rfl
 | cons a ps ih =>
   rcases a with ⟨u,vBit,w3⟩
   simp only [FC._ad,PB._ad]
   exact ih _
theorem _he (D : Nat) (prs : List (Nat × Nat × Nat)) (phiHist : List Nat) (ps : List (Nat × Nat × Nat)) (pA : Nat) : FC._aF D prs phiHist ps pA = pA + FC._aF D prs phiHist ps 0 := by
 induction ps generalizing pA with
 | nil =>
   simp [FC._aF]
 | cons a ps ih =>
   rcases a with ⟨off,z,wz⟩
   simp only [FC._aF]
   rw [ih (pA+FC._b phiHist off +
    wz * FC._ad D z prs 0)]
   rw [ih (0+FC._b phiHist off +
    wz * FC._ad D z prs 0)]
   omega
theorem _f2 (pre : List Nat) (x : Nat) (suf : List Nat) : FC._b (pre ++ x :: suf) pre.length = x := by
 induction pre with
 | nil =>
   simp [FC._b]
 | cons a pre ih =>
   simpa [FC._b] using ih
theorem _gt
    (pd:Nat) (prePhi:List Nat) (hist:List PB._bN)
    (_bm:pd ∈ hist.map (fun h => h.mask)) :
    let p := FC._c6 pd prePhi.length
      (hist.map (fun h => (h.mask,h.w)))
    (p.2,FC._b (prePhi ++ hist.map (fun h => h.phi)) p.1) =
      PB._bz pd hist := by
  induction hist generalizing prePhi with
  | nil =>
      simp at _bm
  | cons h hs ih =>
      cases heq:Nat.beq h.mask pd with
      | true =>
          simp only [List.map_cons,FC._c6,
            PB._bz,heq, ↓reduceIte,Prod.fst,Prod.snd]
          rw [_f2]
      | false =>
          have hne : h.mask ≠ pd := by
            intro _bU
            simp [_bU] at heq
          have hmem' : pd ∈ hs.map (fun h => h.mask) := by
            simp only [List.map_cons,List.mem_cons] at _bm
            rcases _bm with hm | hm
            · exact (hne hm.symm).elim
            · exact hm
          have ht:=ih (prePhi ++ [h.phi]) hmem'
          simpa only [List.map_cons,FC._c6,
            PB._bz,heq,Bool.false_eq_true, ↓reduceIte,
            List.length_append,List.length_singleton,List.append_assoc,
            List.singleton_append] using ht
theorem _hW
    (pd:Nat) (hist:List PB._bN)
    (_bm:pd ∈ hist.map (fun h => h.mask)) :
    let p := FC._c6 pd 0 (hist.map (fun h => (h.mask, h.w)))
    (p.2,FC._b (hist.map (fun h => h.phi)) p.1) =
      PB._bz pd hist := by
  simpa using _gt pd [] hist _bm
theorem _js (_o : Nat) (outL ds : List Nat) (wHist : List (Nat × Nat)) (acc : List FC._gW) : FC._bC _o outL ds wHist acc = acc.reverse ++ FC._bC _o outL ds wHist [] := by
 induction ds generalizing wHist acc with
 | nil =>
   simp [FC._bC]
 | cons D ds ih =>
   cases h:FC._dI D wHist 0 outL 0 [] with
   | mk wD preds =>
     let pd : FC._gW :=
      {mask:=D
       isBCol:=Nat.beq (Nat.land D _o) _o
       w:=wD
       preds:=preds }
     simp only [FC._bC,h]
     change
      FC._bC _o outL ds ((D,wD) :: wHist)
        (pd :: acc) =
       acc.reverse ++
        FC._bC _o outL ds ((D,wD) :: wHist)
         [pd]
     rw [ih ((D,wD) :: wHist) (pd :: acc),
       ih ((D,wD) :: wHist) [pd]]
     simp [List.reverse_cons,List.append_assoc]
theorem _hX (pre ds : List Nat) (D z : Nat) (hd_sorted : (pre ++ D :: ds).Pairwise (· < ·)) (hd_pred : Nat.xor D (Nat.shiftLeft 1 z) = 0 ∨ Nat.xor D (Nat.shiftLeft 1 z) ∈ pre ++ D :: ds) (_d5 : D.testBit z = true) : Nat.xor D (Nat.shiftLeft 1 z) ∈ (pre.reverse ++ [0]) := by
 have hlt:=OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z8 D z _d5
 have _ge:(D :: ds).Pairwise (· < ·) :=
  (List.pairwise_append.mp hd_sorted).2.1
 rcases hd_pred with _c3 | _bm
 ·apply List.mem_append.mpr
  right
  rw [_c3]
  simp
 ·rcases List.mem_append.mp _bm with hp | ht
  ·apply List.mem_append.mpr
   left
   simpa using hp
  ·rcases List.mem_cons.mp ht with heq | ht
   ·omega
   ·have hgt:=(List.pairwise_cons.mp _ge).1 _ ht
    omega
theorem _iI
    (D:Nat) (prs:List (Nat × Nat × Nat))
    (hist:List PB._bN)
    (z0:Nat) (os:List Nat) (wA:Nat) (acc:List (Nat × Nat × Nat))
    (hpred:∀ i < os.length,
      D.testBit (z0+i)=true →
      Nat.land D (PB._b os i)=0 →
      Nat.xor D (Nat.shiftLeft 1 (z0+i)) ∈ hist.map (fun h => h.mask)) :
    let r := FC._dI D (hist.map (fun h => (h.mask, h.w))) z0 os wA acc
    (r.1,FC._aF D prs (hist.map (fun h => h.phi)) r.2 0) =
      (PB._E z0 os).foldl (fun (wP:Nat × Nat) (t:Nat × Nat × Nat) =>
        let (wAcc, pAcc) := wP
        let (z, zBit, outZ) := t
        if !Nat.beq (Nat.land D zBit) 0 && Nat.beq (Nat.land D outZ) 0 then
          let pd := Nat.xor D zBit
          let (wz, phz) := PB._bz pd hist
          let ew := PB._ad D z prs 0
          (wAcc+wz,pAcc+phz+wz * ew)
        else (wAcc,pAcc))
        (wA, FC._aF D prs (hist.map (fun h => h.phi)) acc 0) := by
  induction os generalizing z0 wA acc with
  | nil => rfl
  | cons outZ os ih =>
    have _ge:∀ i < os.length,
        D.testBit (z0+1+i)=true →
        Nat.land D (PB._b os i)=0 →
        Nat.xor D (Nat.shiftLeft 1 (z0+1+i)) ∈
          hist.map (fun h => h.mask) := by
      intro i hi hb ho
      have hi' : i + 1 < (outZ :: os).length := by
        simp only [List.length_cons]
        omega
      have hb' : D.testBit (z0 + (i + 1)) = true := by
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hb
      have ho' : Nat.land D (PB._b (outZ :: os) (i + 1)) = 0 := by
        simpa [PB._b] using ho
      have hm:=hpred (i+1) hi' hb' ho'
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hm
    cases _gc:(!Nat.beq (Nat.land D (Nat.shiftLeft 1 z0)) 0 &&
        Nat.beq (Nat.land D outZ) 0) with
    | false =>
      simpa only [FC._dI,PB._E,
        List.foldl_cons,_gc,Bool.false_eq_true, ↓reduceIte] using
        (ih (z0+1) wA acc _ge)
    | true =>
      have _d5 : D.testBit z0 = true := by
        cases hb:D.testBit z0 with
        | false =>
          have hz:Nat.land D (Nat.shiftLeft 1 z0)=0 :=
            (OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z7 D z0).2 hb
          have hn : (!Nat.beq (Nat.land D (Nat.shiftLeft 1 z0)) 0) = true := by
            have hh:=_gc
            simp only [Bool.and_eq_true] at hh
            exact hh.1
          rw [hz] at hn
          cases hn
        | true => rfl
      have _jl : Nat.land D outZ = 0 := by
        have hh:=_gc
        simp only [Bool.and_eq_true] at hh
        exact Nat.eq_of_beq_eq_true hh.2
      have _bm:Nat.xor D (Nat.shiftLeft 1 z0) ∈
          hist.map (fun h => h.mask) := by
        have hm := hpred 0 (by simp) (by simpa using _d5)
          (by simpa [PB._b] using _jl)
        simpa using hm
      cases _lg:FC._c6
          (Nat.xor D (Nat.shiftLeft 1 z0)) 0
          (hist.map (fun h => (h.mask,h.w))) with
      | mk off wz =>
        have hlookup :
            (wz,FC._b (hist.map (fun h => h.phi)) off) =
              PB._bz (Nat.xor D (Nat.shiftLeft 1 z0)) hist := by
          simpa only [_lg] using
            (_hW (Nat.xor D (Nat.shiftLeft 1 z0)) hist _bm)
        have _fS :
            FC._aF D prs (hist.map (fun h => h.phi))
                ((off,z0,wz) :: acc) 0 =
              FC._aF D prs (hist.map (fun h => h.phi)) acc 0 +
                FC._b (hist.map (fun h => h.phi)) off +
                wz * PB._ad D z0 prs 0 := by
          rw [FC._aF,_he,
            _gs]
          omega
        have hi:=ih (z0+1) (wA+wz) ((off,z0,wz) :: acc) _ge
        rw [_fS] at hi
        simpa only [FC._dI,PB._E,
          List.foldl_cons,_gc, ↓reduceIte,_lg,
          ← hlookup] using hi
def _b4
  (f:Bool → Nat → Nat → Bool) (prs:List (Nat × Nat × Nat)) :
  List FC._gW → List Nat → Bool
 | [],_ => true
 | pd :: rest,phiHist =>
  let pD := FC._aF pd.mask prs phiHist pd.preds 0
  f pd.isBCol pd.w pD && _b4 f prs rest (pD :: phiHist)
theorem _il (twoW : Nat) (prs : List (Nat × Nat × Nat)) (pds : List FC._gW) (phiHist : List Nat) : _b4 (fun b w p => if !b then true else Nat.ble p (twoW * w)) prs pds phiHist = FC._fn twoW prs pds phiHist := by
  induction pds generalizing phiHist with
  | nil => rfl
  | cons pd rest ih =>
    simp only [_b4,FC._fn,ih]
theorem _hH (mode : Nat) (prs : List (Nat × Nat × Nat)) (pds : List FC._gW) (phiHist : List Nat) : _b4 (fun b w p => if !b then true else if Nat.beq mode 0 then Nat.ble p (2 * w) else if Nat.beq mode 1 then Nat.ble w p else Nat.ble w p && Nat.ble p (2 * w)) prs pds phiHist = FC._cM mode prs pds phiHist := by
  induction pds generalizing phiHist with
  | nil => rfl
  | cons pd rest ih =>
    simp only [_b4,FC._cM,ih]
theorem _fU (_o : Nat) (outL : List Nat) (f : Bool → Nat → Nat → Bool) (prs : List (Nat × Nat × Nat)) (ds : List Nat) : ∀ (pre : List Nat) (hist : List PB._bN), hist.map (fun h => h.mask) = pre.reverse ++ [0] → (pre ++ ds).Pairwise (· < ·) → (∀ D ∈ pre ++ ds, ∀ z < outL.length, D.testBit z = true → Nat.land D (PB._b outL z) = 0 → Nat.xor D (Nat.shiftLeft 1 z) = 0 ∨ Nat.xor D (Nat.shiftLeft 1 z) ∈ pre ++ ds) → (hist.all (fun h => f (Nat.beq (Nat.land h.mask _o) _o) h.w h.phi) && _b4 f prs (FC._bC _o outL ds (hist.map (fun h => (h.mask, h.w))) []) (hist.map (fun h => h.phi))) = (PB._aO (PB._E 0 outL) prs ds hist).all (fun h => f (Nat.beq (Nat.land h.mask _o) _o) h.w h.phi) := by
  induction ds with
  | nil =>
    intro pre hist hmasks hsorted hpred
    simp only [FC._bC,List.reverse_nil,_b4,
      PB._aO,Bool.and_true]
  | cons D ds ih =>
    intro pre hist hmasks hsorted hpred
    have hcur : D ∈ pre ++ D :: ds := by simp
    have hlocal:∀ i < outL.length,
        D.testBit (0+i)=true →
        Nat.land D (PB._b outL i)=0 →
        Nat.xor D (Nat.shiftLeft 1 (0+i)) ∈
          hist.map (fun h => h.mask) := by
      intro i hi hb hz
      rw [hmasks]
      simpa only [Nat.zero_add] using
        (_hX pre ds D i hsorted
          (hpred D hcur i hi (by simpa using hb) hz) (by simpa using hb))
    have _fS:=_iI D prs hist 0 outL 0 [] hlocal
    cases hr:FC._dI D
        (hist.map (fun h => (h.mask,h.w))) 0 outL 0 [] with
    | mk w ps =>
      cases hf:(PB._E 0 outL).foldl
          (fun (wA,pA) (z,zBit,outZ) =>
            if !Nat.beq (Nat.land D zBit) 0 && Nat.beq (Nat.land D outZ) 0 then
              let pd := Nat.xor D zBit
              let (wz, phz) := PB._bz pd hist
              let ew := PB._ad D z prs 0
              (wA+wz,pA+phz+wz * ew)
            else (wA,pA)) (0,0) with
      | mk w' p' =>
        have heq :
            (w,FC._aF D prs
              (hist.map (fun h => h.phi)) ps 0) = (w', p') := by
          simpa only [hr,hf,FC._aF] using _fS
        have hw:w=w' := congrArg Prod.fst heq
        have hp:FC._aF D prs
            (hist.map (fun h => h.phi)) ps 0=p' := congrArg Prod.snd heq
        subst w'
        subst p'
        let hist' : List PB._bN :=
          { mask:=D,w:=w,
            phi:=FC._aF D prs
              (hist.map (fun h => h.phi)) ps 0 } :: hist
        have hm' : hist'.map (fun h => h.mask) =
            (pre ++ [D]).reverse ++ [0] := by
          simp [hist',List.reverse_append,hmasks]
        have hs' : ((pre ++ [D]) ++ ds).Pairwise (· < ·) := by
          simpa only [List.append_assoc,List.singleton_append] using hsorted
        have hp' : ∀ E ∈ (pre ++ [D]) ++ ds, ∀ z < outL.length,
            E.testBit z=true → Nat.land E (PB._b outL z)=0 →
            Nat.xor E (Nat.shiftLeft 1 z)=0 ∨
              Nat.xor E (Nat.shiftLeft 1 z) ∈ (pre ++ [D]) ++ ds := by
          simpa only [List.append_assoc,List.singleton_append] using hpred
        have hi:=ih (pre ++ [D]) hist' hm' hs' hp'
        simp only [FC._bC,hr]
        rw [_js]
        simp only [List.reverse_cons,List.reverse_nil,List.nil_append,
          List.cons_append,_b4,PB._aO,hf]
        simpa only [hist',List.map_cons,List.all_cons,Bool.and_assoc,
          Bool.and_left_comm,Bool.and_comm] using hi
theorem _de (_o : Nat) (hbr : 0 < _o) (outL dlist : List Nat) (hd_sorted : dlist.Pairwise (· < ·)) (hd_pos : ∀ D ∈ dlist, 0 < D) (hd_pred : ∀ D ∈ dlist, ∀ z < outL.length, D.testBit z = true → Nat.land D (PB._b outL z) = 0 → Nat.xor D (Nat.shiftLeft 1 z) = 0 ∨ Nat.xor D (Nat.shiftLeft 1 z) ∈ dlist) (x y mode : Nat) : FC._r (FC._bC _o outL dlist [(0, 1)] []) x y mode = PB._r _o (PB._E 0 outL) dlist x y mode := by
 let f : Bool → Nat → Nat → Bool := fun b w p =>
  if !b then true
  else if Nat.beq mode 0 then Nat.ble p (2 * w)
  else if Nat.beq mode 1 then Nat.ble w p
  else Nat.ble w p && Nat.ble p (2 * w)
 have hg:=_fU _o outL f
  [(x,Nat.shiftLeft 1 y,3)] dlist []
  [{ mask:=0,w:=1,phi:=0 }]
  (by rfl)
  (by simpa using hd_sorted)
  (by simpa using hd_pred)
 have _c3 : Nat.beq 0 _o = false := by
  cases hz:Nat.beq 0 _o with
  | false => rfl
  | true =>
   have heq:0=_o:=Nat.eq_of_beq_eq_true hz
   omega
 dsimp only [f] at hg
 rw [_hH] at hg
 simpa [FC._r,
  PB._r,_c3] using hg
theorem _im (_o twoW : Nat) (hbr : 0 < _o) (outL dlist : List Nat) (hd_sorted : dlist.Pairwise (· < ·)) (hd_pos : ∀ D ∈ dlist, 0 < D) (hd_pred : ∀ D ∈ dlist, ∀ z < outL.length, D.testBit z = true → Nat.land D (PB._b outL z) = 0 → Nat.xor D (Nat.shiftLeft 1 z) = 0 ∨ Nat.xor D (Nat.shiftLeft 1 z) ∈ dlist) (prs : List (Nat × Nat × Nat)) : FC._fn twoW prs (FC._bC _o outL dlist [(0, 1)] []) [0] = ((PB._aO (PB._E 0 outL) prs dlist [{ mask := 0, w := 1, phi := 0 }]).all fun h => if !Nat.beq (Nat.land h.mask _o) _o then true else Nat.ble h.phi (twoW * h.w)) := by
  let f : Bool → Nat → Nat → Bool := fun b w p =>
    if !b then true else Nat.ble p (twoW * w)
  have hg:=_fU _o outL f prs dlist []
    [{ mask:=0,w:=1,phi:=0 }]
    (by rfl)
    (by simpa using hd_sorted)
    (by simpa using hd_pred)
  have _c3 : Nat.beq 0 _o = false := by
    cases hz:Nat.beq 0 _o with
    | false => rfl
    | true =>
      have heq:0=_o:=Nat.eq_of_beq_eq_true hz
      omega
  dsimp only [f] at hg
  rw [_il] at hg
  simpa [_c3] using hg
theorem _ey (k s : Nat) (acc : List Nat) : FC._aR k s acc = PB._aR k s acc := by
 induction k generalizing s acc with
 | zero =>
   rfl
 | succ k ih =>
   simp only [FC._aR,PB._aR,ih]
theorem _i8 (u v : Nat) (ps : List (Nat × Nat)) : FC._cJ u v ps = PB._cJ u v ps := by
 induction ps with
 | nil =>
   rfl
 | cons p ps ih =>
   cases p
   simp only [FC._cJ,PB._cJ,ih]
theorem _df (perm below : List Nat) (_N : List (Nat × Nat)) (raw : List Nat) (sumW : Nat) (acc : List (Nat × Nat × Nat)) : FC._P perm below _N raw sumW acc = PB._P perm below _N raw sumW acc := by
 cases raw with
 | nil =>
   rfl
 | cons uv rest =>
   cases rest with
   | nil =>
     rfl
   | cons w rest =>
     simp only [FC._P,
      PB._P,_bO,
      _W,_i8,
      _df perm below _N rest]
termination_by raw.length
theorem _fF (_g n _o : Nat) (below outL dlist : List Nat) (hbr : 0 < _o) (hd_sorted : dlist.Pairwise (· < ·)) (hd_pos : ∀ D ∈ dlist, 0 < D) (hd_pred : ∀ D ∈ dlist, ∀ z < outL.length, D.testBit z = true → Nat.land D (PB._b outL z) = 0 → Nat.xor D (Nat.shiftLeft 1 z) = 0 ∨ Nat.xor D (Nat.shiftLeft 1 z) ∈ dlist) (words : List Nat) : FC._X _g n below (FC._bC _o outL dlist [(0, 1)] []) words = PB._X _g n _o below (PB._E 0 outL) dlist words := by
 induction words with
 | nil =>
   rfl
 | cons w ws ih =>
   simp only [FC._X,
    PB._X,_W,
    _de _o hbr outL dlist hd_sorted hd_pos hd_pred,
    ih]
theorem _gu (_o : Nat) (below outL dlist : List Nat) (hbr : 0 < _o) (hd_sorted : dlist.Pairwise (· < ·)) (hd_pos : ∀ D ∈ dlist, 0 < D) (hd_pred : ∀ D ∈ dlist, ∀ z < outL.length, D.testBit z = true → Nat.land D (PB._b outL z) = 0 → Nat.xor D (Nat.shiftLeft 1 z) = 0 ∨ Nat.xor D (Nat.shiftLeft 1 z) ∈ dlist) (_N : List (Nat × Nat)) (gps : List (List Nat)) (s : Nat) : FC._aC below (FC._bC _o outL dlist [(0, 1)] []) _N gps s = PB._aC _o below (PB._E 0 outL) dlist _N gps s := by
 induction gps generalizing s with
 | nil =>
   rfl
 | cons perm rest ih =>
   simp only [FC._aC,PB._aC,
    _ey,_df,
    _im _o _ hbr outL dlist hd_sorted hd_pos hd_pred,
    ih]
theorem _e4 (rB s0 s1 s2 : Nat) (below outL incL pds tds : List Nat) (gps : List (List Nat)) (c : Nat) (hs0 : 1 ≤ s0) (hd_pred : ∀ D ∈ PB._au below pds tds, ∀ z < outL.length, D.testBit z = true → Nat.land D (PB._b outL z) = 0 → Nat.xor D (Nat.shiftLeft 1 z) = 0 ∨ Nat.xor D (Nat.shiftLeft 1 z) ∈ PB._au below pds tds) : FC._aI rB s0 s1 s2 below outL incL pds tds gps c = PB._aI rB s0 s1 s2 below outL incL pds tds gps c := by
 let _g := if Nat.beq rB 0 then s0 else if Nat.beq rB 1 then s0 + s1 else s0 + s1 + s2
 let _o := Nat.shiftLeft 1 _g - 1
 let ds := PB._au below pds tds
 have hb : 1 ≤ _g := by
  dsimp [_g]
  split <;> (try split) <;> omega
 have hp : 2 ≤ 2 ^ _g := by
  calc
   2 = 2 ^ 1 := by decide
   _ ≤ 2 ^ _g := Nat.pow_le_pow_right (by omega) hb
 have hbr : 0 < _o := by
  dsimp [_o]
  rw [Nat.shiftLeft_eq]
  simp only [one_mul]
  omega
 have hprops:=PB._bS below pds tds
 have hsorted:ds.Pairwise (· < ·):=hprops.1
 have _dL:∀ D ∈ ds,0 < D:=hprops.2.1
 have hpred:∀ D ∈ ds, ∀ z < outL.length,
   D.testBit z=true → Nat.land D (PB._b outL z)=0 →
   Nat.xor D (Nat.shiftLeft 1 z)=0 ∨
    Nat.xor D (Nat.shiftLeft 1 z) ∈ ds:=hd_pred
 have hsingle :=
  _de _o hbr outL ds hsorted _dL hpred
 have hforced :=
  _fF _g below.length _o below outL ds hbr
   hsorted _dL hpred
 have _eo :=
  _gu _o below outL ds hbr hsorted _dL hpred
 dsimp only [_o,_g,ds,PB._au] at hsingle hforced _eo
 simp only [FC._aI,PB._aI,
  _dX,_W,_aM,_cn,
  hsingle,_ey,hforced,_eo]
set_option maxHeartbeats 0 in theorem _ez (cfg : FC._V) (depth s1 s2 : Nat) (below outL incL pds trs tds : List Nat) (tape : List Nat) (svIn svOut : List (List Nat)) (rem : List Nat) (h : FC._aE cfg depth s1 s2 below outL incL pds trs tds tape svIn = some (rem, svOut)) : ∀ x ∈ svIn, x ∈ svOut := by
 simp only [FC._aE] at h
 repeat' split at h
 all_goals simp_all [List.mem_cons]
 all_goals
  rcases h with ⟨_,hs⟩
  rw [← hs]
  exact fun x hx => List.mem_cons_of_mem _ hx
set_option maxHeartbeats 0 in set_option maxRecDepth 4096 in theorem _f3 (cfg : FC._V) (steps : Nat) (stIn stOut : List (FC._F × List (List Nat))) (tape rem : List Nat) (svIn svOut : List (List Nat)) (h : FC._q cfg steps stIn tape svIn = some (stOut, rem, svOut)) : ∀ x ∈ svIn, x ∈ svOut := by
  induction steps generalizing stIn tape svIn with
  | zero =>
      simp only [FC._q,Option.some.injEq,
        Prod.mk.injEq] at h
      simp_all
  | succ steps ih =>
      cases stIn with
      | nil =>
          simp only [FC._q,Option.some.injEq,
            Prod.mk.injEq] at h
          simp_all
      | cons head tail =>
          rcases head with ⟨st,combos⟩
          cases combos with
          | nil =>
              simp only [FC._q] at h
              exact ih _ _ _ h
          | cons _j cRest =>
              simp only [FC._q] at h
              repeat' first
                | solve
                  | contradiction
                  | exact ih _ _ _ h
                  | (intro x hx
                     apply ih _ _ _ h x
                     apply _ez
                     · assumption
                     · exact hx)
                | split at h
set_option maxHeartbeats 0 in set_option maxRecDepth 4096 in theorem _f4 (cfg : FC._V) (steps : Nat) (pre rest : List (FC._F × List (List Nat))) (tape remOut : List Nat) (svIn svOut : List (List Nat)) (hpre_ne : pre ≠ []) (hrest_ne : rest ≠ []) (h : FC._q cfg steps (pre ++ rest) tape svIn = some ([], remOut, svOut)) : ∃ k' < steps, ∃ tapeMid svMid, FC._q cfg k' rest tapeMid svMid = some ([], remOut, svOut) := by
  induction steps generalizing pre tape svIn with
  | zero =>
      simp only [FC._q,Option.some.injEq,
        Prod.mk.injEq] at h
      have he:pre ++ rest=[]:=h.1
      exact (hpre_ne (List.append_eq_nil_iff.mp he).1).elim
  | succ steps ih =>
      have ih' (p:List (FC._F × List (List Nat)))
          (t:List Nat) (sv:List (List Nat)) (hp:p ≠ [])
          (hh:FC._q cfg steps (p ++ rest) t sv =
            some ([],remOut,svOut)) :
          ∃ k' < steps+1, ∃ tapeMid svMid,
            FC._q cfg k' rest tapeMid svMid =
              some ([], remOut, svOut) := by
        obtain ⟨k,hk,tMid,svMid,hkres⟩:=ih p t sv hp hh
        exact ⟨k,Nat.lt_trans hk (Nat.lt_succ_self steps),tMid,svMid,hkres⟩
      cases pre with
      | nil => exact (hpre_ne rfl).elim
      | cons head preTail =>
          rcases head with ⟨st,combos⟩
          cases combos with
          | nil =>
              simp only [List.cons_append,FC._q] at h
              cases preTail with
              | nil =>
                  simp only [List.nil_append] at h
                  exact ⟨steps,Nat.lt_succ_self steps,tape,svIn,h⟩
              | cons a as =>
                  exact ih' (a :: as) tape svIn (by simp) h
          | cons _j cRest =>
              simp only [List.cons_append,FC._q] at h
              repeat' first
                | solve
                  | contradiction
                  | exact ih' ((st, cRest) :: preTail) _ _ (by simp)
                      (by simpa only [List.cons_append] using h)
                  | exact ih' (_ :: (st, cRest) :: preTail) _ _ (by simp)
                      (by simpa only [List.cons_append] using h)
                | split at h
def _aZ (cfg:FC._V) (st:FC._F) (_j:List Nat) :
    Option FC._F :=
  if _j ∉ FC._an cfg st then none
  else if !FC._bL cfg.rB st.depth cfg.leafKind _j then none
  else
    let n := st.below.length
    let full := (Nat.shiftLeft 1 n) - 1
    let sz := _j.length
    match FC._c7 full _j st.incL with
    | none => none
    | some ni0 =>
      let _ji :=
        if Nat.beq sz 1 then false
        else if Nat.beq sz 2 then
          FC._v (Nat.xor full (Nat.lor (FC._b _j 0) (FC._b _j 1))) st.rps
        else
          !Nat.beq (Nat.lor (Nat.lor (FC._b _j 0) (FC._b _j 1)) (FC._b _j 2)) full ||
          FC._v (Nat.xor full (Nat.lor (FC._b _j 0) (FC._b _j 1))) st.rps ||
          FC._v (Nat.xor full (Nat.lor (FC._b _j 0) (FC._b _j 2))) st.rps ||
          FC._v (Nat.xor full (Nat.lor (FC._b _j 1) (FC._b _j 2))) st.rps
      if _ji then none
      else
        let (nb, no, nrps, npds, ntrs, ntds) :=
          FC._Y n full 0 _j st.below st.outL st.rps st.pds st.trs st.tds
        let ni := ni0 ++ FC._cu full (sz - 1) _j
        let o0 := FC._b no 0
        let o1 := FC._b no 1
        let _jH := if Nat.beq cfg.s0 2 then
          Nat.ble (FC._y (Nat.xor o0 (Nat.land o0 o1))+(6 - FC._b ni 1)) 1
        else
          let o2 := FC._b no 2
          Nat.ble (FC._y (Nat.xor o0 (Nat.land o0 o1))+(6 - FC._b ni 1)) 1 ||
          Nat.ble (FC._y (Nat.xor o0 (Nat.land o0 o2))+(6 - FC._b ni 2)) 1 ||
          Nat.ble (FC._y (Nat.xor o1 (Nat.land o1 o2))+(6 - FC._b ni 2)) 1
        if _jH then none
        else
          let ndepth := st.depth + 1
          let ns1 := if Nat.beq st.depth 0 then sz else st.s1
          let ns2 := if Nat.beq st.depth 1 then sz else st.s2
          let _Z := if Nat.beq cfg.rB 0 then 0 else if Nat.beq cfg.rB 1 then cfg.s0 else cfg.s0 + ns1
          if cfg.hasPrev && Nat.ble cfg.rB ndepth &&
             !FC._cA (FC._aU (FC._ae _Z nb))
               (FC._cR cfg.prevPrefsBSTs ndepth) then none
          else if FC._dU cfg.leafKind cfg.rB ndepth cfg.s0 ns1 ns2 nb no ni then none
          else if Nat.ble 17 nb.length || Nat.ble 15 ndepth then none
          else
            some {
              depth:=ndepth,s1:=ns1,s2:=ns2,
              prevM:=Nat.shiftLeft ((Nat.shiftLeft 1 sz) - 1) n,
              below:=nb,outL:=no,incL:=ni,
              rps:=nrps,pds:=npds,trs:=ntrs,tds:=ntds
            }
def _ay (cfg:FC._V) (st:FC._F) :
  List (List Nat) → Option FC._F
 | [] => some st
 | _j :: rest =>
  match _aZ cfg st _j with
  | none => none
  | some _K => _ay cfg _K rest
theorem _bE (cfg : FC._V) (st _K : FC._F) (_j : List Nat) (h : _aZ cfg st _j = some _K) : _j ∈ FC._an cfg st := by
 by_contra hm
 simp [_aZ,hm] at h
theorem _fG (cfg : FC._V) (st : FC._F) (tape _hj : List Nat) (survsIn sv1 : List (List Nat)) (hrB : cfg.rB ≤ st.depth) (_dL : 1 ≤ st.depth) (hprevSurv : cfg.hasPrev = true → FC._cA (FC._aU (FC._ae (if Nat.beq cfg.rB 0 then 0 else if Nat.beq cfg.rB 1 then cfg.s0 else cfg.s0 + st.s1) st.below)) cfg.prevSurvsBST = true) (hlocal : ∃ gps, FC._as cfg.leafKind cfg.rB cfg.s0 st.s1 st.s2 st.below st.outL st.incL st.trs = some gps ∧ ∀ c, FC._aI cfg.rB cfg.s0 st.s1 st.s2 st.below st.outL st.incL st.pds st.tds gps c ≠ some true) (hproc : FC._aE cfg st.depth st.s1 st.s2 st.below st.outL st.incL st.pds st.trs st.tds tape survsIn = some (_hj, sv1)) : st.below ∈ sv1 := by
 have hb : Nat.ble (st.depth + 1) cfg.rB = false := by
  cases he:Nat.ble (st.depth+1) cfg.rB with
  | false => rfl
  | true =>
   have hle:st.depth+1 ≤ cfg.rB:=Nat.le_of_ble_eq_true he
   omega
 have hz : Nat.beq st.depth 0 = false := by
  cases he:Nat.beq st.depth 0 with
  | false => rfl
  | true =>
   have heq:st.depth=0:=Nat.eq_of_beq_eq_true he
   omega
 have hp :
   (cfg.hasPrev && !FC._cA
    (FC._aU
     (FC._ae
      (if Nat.beq cfg.rB 0 then 0 else if Nat.beq cfg.rB 1 then cfg.s0 else cfg.s0+st.s1)
      st.below)) cfg.prevSurvsBST) = false := by
  cases he:cfg.hasPrev with
  | false => simp only [he,Bool.false_and]
  | true =>
   have hm:=hprevSurv he
   simp only [he,hm,Bool.not_true,Bool.and_false]
 rcases hlocal with ⟨gps,hlc,hnc⟩
 simp only [FC._aE,hb,hz,Bool.false_or,
  hp,Bool.false_eq_true,if_false,hlc] at hproc
 cases tape with
 | nil => simp at hproc
 | cons c rest =>
  cases hv:FC._aI cfg.rB cfg.s0 st.s1 st.s2
    st.below st.outL st.incL st.pds st.tds gps c with
  | none => simp [hv] at hproc
  | some b =>
   cases b with
   | false =>
    simp only [hv,Option.some.injEq,Prod.mk.injEq] at hproc
    rw [← hproc.2]
    simp
   | true => exact False.elim (hnc c hv)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem _gO
    (cfg:FC._V) (k:Nat)
    (st0 _K:FC._F) (c0:List Nat) (cRest:List (List Nat))
    (stackRest:List (FC._F × List (List Nat)))
    (tape:List Nat) (survsIn:List (List Nat))
    (_gV:_aZ cfg st0 c0=some _K) :
    FC._q cfg (k+1) ((st0,c0 :: cRest) :: stackRest) tape survsIn =
      match FC._aE cfg _K.depth _K.s1 _K.s2
          _K.below _K.outL _K.incL _K.pds _K.trs _K.tds tape survsIn with
      | none => none
      | some (t1,sv1) =>
        FC._q cfg k
          ((_K,FC._an cfg _K) :: (st0,cRest) :: stackRest)
          t1 sv1 := by
  classical
  have hm:=_bE cfg st0 _K c0 _gV
  simp only [_aZ,if_neg (not_not.mpr hm)] at _gV
  dsimp only [FC._q]
  generalize hv :
    FC._Y st0.below.length
      (Nat.shiftLeft 1 st0.below.length - 1) 0 c0 st0.below st0.outL
      st0.rps st0.pds st0.trs st0.tds=_a at _gV ⊢
  clear hv
  repeat' (split at _gV <;>
    try simp_all only [Bool.false_eq_true, ↓reduceIte,
      Option.some.injEq,reduceCtorEq])
  all_goals try (cases _gV; rfl)
  all_goals simp_all only [Bool.false_eq_true, ↓reduceIte,
    Option.some.injEq,reduceCtorEq]
private theorem _eO (cfg : FC._V) (k : Nat) (child : FC._F × List (List Nat)) (rest : List (FC._F × List (List Nat))) (tape remOut : List Nat) (survsIn _bW : List (List Nat)) (hrest : rest ≠ []) (h : FC._q cfg k (child :: rest) tape survsIn = some ([], remOut, _bW)) : ∃ k' ≤ k, ∃ tapeMid svMid, FC._q cfg k' rest tapeMid svMid = some ([], remOut, _bW) := by
 obtain ⟨k',hk',tm,sm,hm⟩ :=
  _f4 cfg k [child] rest tape remOut survsIn _bW
   (by simp) hrest (by simpa only [List.cons_append, List.nil_append] using h)
 exact ⟨k',Nat.le_of_lt hk',tm,sm,hm⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 8192 in theorem _hf (cfg : FC._V) (k : Nat) (st0 : FC._F) (_j : List Nat) (cRest : List (List Nat)) (stackRest : List (FC._F × List (List Nat))) (tape remOut : List Nat) (survsIn _bW : List (List Nat)) (hdfs : FC._q cfg (k + 1) ((st0, _j :: cRest) :: stackRest) tape survsIn = some ([], remOut, _bW)) : ∃ k' ≤ k, ∃ tapeMid svMid, FC._q cfg k' ((st0, cRest) :: stackRest) tapeMid svMid = some ([], remOut, _bW) := by
  dsimp only [FC._q] at hdfs
  repeat'
    first
    | exact ⟨k,le_rfl,tape,survsIn,hdfs⟩
    | exact _eO cfg k _ ((st0,cRest) :: stackRest)
        _ remOut _ _bW (by simp) hdfs
    | contradiction
    | split at hdfs
theorem _fH (cfg : FC._V) (steps : Nat) (st0 _ai : FC._F) (cList : List (List Nat)) (stackRest : List (FC._F × List (List Nat))) (path : List (List Nat)) (tape remOut : List Nat) (survsIn _bW : List (List Nat)) (_jq : path ≠ []) (_iW : ∀ c rest, path = c :: rest → c ∈ cList) (_gP : _ay cfg st0 path = some _ai) (hdfs : FC._q cfg steps ((st0, cList) :: stackRest) tape survsIn = some ([], remOut, _bW)) (hrB : cfg.rB ≤ _ai.depth) (_dL : 1 ≤ _ai.depth) (hprevSurv : cfg.hasPrev = true → FC._cA (FC._aU (FC._ae (if Nat.beq cfg.rB 0 then 0 else if Nat.beq cfg.rB 1 then cfg.s0 else cfg.s0 + _ai.s1) _ai.below)) cfg.prevSurvsBST = true) (hlocal : ∃ gps, FC._as cfg.leafKind cfg.rB cfg.s0 _ai.s1 _ai.s2 _ai.below _ai.outL _ai.incL _ai.trs = some gps ∧ ∀ c, FC._aI cfg.rB cfg.s0 _ai.s1 _ai.s2 _ai.below _ai.outL _ai.incL _ai.pds _ai.tds gps c ≠ some true) : _ai.below ∈ _bW := by
 induction steps using Nat.strong_induction_on generalizing st0 cList stackRest path tape survsIn with
 | h steps ih =>
  cases steps with
  | zero =>
   simp [FC._q] at hdfs
  | succ k =>
   cases path with
   | nil => exact (_jq rfl).elim
   | cons c0 _iq =>
    have _bm:c0 ∈ cList:=_iW c0 _iq rfl
    cases cList with
    | nil => simp at _bm
    | cons _j cRest =>
     by_cases hceq:c0=_j
     ·subst _j
      cases _gV:_aZ cfg st0 c0 with
      | none =>
       simp [_ay,_gV] at _gP
      | some _K =>
       have hrest : _ay cfg _K _iq = some _ai := by
        simpa [_ay,_gV] using _gP
       rw [_gO cfg k st0 _K c0 cRest stackRest
        tape survsIn _gV] at hdfs
       cases hproc:FC._aE cfg _K.depth _K.s1 _K.s2
         _K.below _K.outL _K.incL _K.pds _K.trs _K.tds
         tape survsIn with
       | none =>
        simp [hproc] at hdfs
       | some result =>
        rcases result with ⟨t1,sv1⟩
        simp only [hproc] at hdfs
        cases _iq with
        | nil =>
         simp only [_ay,Option.some.injEq] at hrest
         subst _K
         have hsurv:_ai.below ∈ sv1 :=
          _fG cfg _ai tape t1 survsIn sv1
           hrB _dL hprevSurv hlocal hproc
         exact _f3 cfg k _ _ t1 remOut sv1 _bW
          hdfs _ai.below hsurv
        | cons c1 pTail =>
         have hmem1 : c1 ∈ FC._an cfg _K := by
          cases hn:_aZ cfg _K c1 with
          | none => simp [_ay,hn] at hrest
          | some next =>
           exact _bE cfg _K next c1 hn
         apply ih k (Nat.lt_succ_self k)
          (st0:=_K)
          (cList:=FC._an cfg _K)
          (stackRest:=(st0,cRest) :: stackRest)
          (path:=c1 :: pTail) (tape:=t1) (survsIn:=sv1)
         ·simp
         ·intro c rest hp
          cases hp
          exact hmem1
         ·exact hrest
         ·exact hdfs
     ·have hmemRest : c0 ∈ cRest := by
       simp only [List.mem_cons] at _bm
       rcases _bm with heq | _bm
       ·exact False.elim (hceq (by simpa [eq_comm] using heq))
       ·exact _bm
      obtain ⟨k',hk,tapeMid,svMid,hdfsMid⟩ :=
       _hf cfg k st0 _j cRest stackRest tape remOut
        survsIn _bW hdfs
      apply ih k' (Nat.lt_succ_of_le hk)
       (st0:=st0) (cList:=cRest) (stackRest:=stackRest)
       (path:=c0 :: _iq) (tape:=tapeMid) (survsIn:=svMid)
      ·simp
      ·intro c rest hp
       cases hp
       exact hmemRest
      ·exact _gP
      ·exact hdfsMid
end FE
namespace PF
theorem _dg (P : Type) [PartialOrder P] (t : ℕ) : (PB._ch P (t + 1))ᶜ = PB._bp P t := by
  classical
  ext x
  induction t with
  | zero =>
      change (¬ (x ∈ (Set.univ:Set P) ∧
        x ∉ PB._d P 0)) ↔
        ∃ q≤0,x ∈ PB._d P q
      simp only [Set.mem_univ,true_and,not_not]
      constructor
      · intro hx
        exact ⟨0,le_rfl,hx⟩
      · rintro ⟨q,hq,hx⟩
        have hq' : q=0:=Nat.eq_zero_of_le_zero hq
        simpa [hq'] using hx
  | succ t ih =>
      have _fS :
          x ∈ PB._bp P (t+1) ↔
            x ∈ PB._bp P t ∨
              x ∈ PB._d P (t + 1) := by
        constructor
        · rintro ⟨q,hq,hx⟩
          by_cases ht:q ≤ t
          · exact Or.inl ⟨q,ht,hx⟩
          · have hq' : q = t + 1 := by omega
            subst q
            exact Or.inr hx
        · rintro (⟨q,hq,hx⟩ | hx)
          · exact ⟨q, by omega, hx⟩
          · exact ⟨t+1,le_rfl,hx⟩
      change (¬ (x ∈ PB._ch P (t+1) ∧
        x ∉ PB._d P (t+1))) ↔
        x ∈ PB._bp P (t+1)
      rw [_fS]
      have _eU :
          x ∉ PB._ch P (t+1) ↔
            x ∈ PB._bp P t:=ih
      tauto
theorem _d0 (P : Type) [PartialOrder P] (t : ℕ) (x : P) : x ∈ PB._bp P (t + 1) ↔ x ∈ PB._bp P t ∨ (∀ z : P, z < x → z ∈ PB._bp P t) := by
 classical
 have _eU (z:P) :
   z ∈ PB._bp P t ↔
    z ∉ PB._ch P (t + 1) := by
  rw [← _dg P t]
  rfl
 have hc1:=Set.ext_iff.mp (_dg P t) x
 have hc2:=Set.ext_iff.mp (_dg P (t+1)) x
 simp only [Set.mem_compl_iff] at hc1 hc2
 rw [← hc2]
 change (¬ (x ∈ PB._ch P (t+1) ∧
  x ∉ {y ∈ PB._ch P (t+1) | ∀ z ∈ PB._ch P (t+1), ¬ z < y})) ↔ _
 rw [← hc1]
 constructor
 ·intro h
  by_cases hx:x ∈ PB._ch P (t+1)
  ·right
   intro z hzx
   by_contra hz
   have hzr : z ∈ PB._ch P (t + 1) := by
    by_contra hn
    exact hz ((_eU z).2 hn)
   apply h
   exact ⟨hx,fun hm => hm.2 z hzr hzx⟩
  ·exact Or.inl hx
 ·rintro (hx | hmin) ⟨hxr,hxnot⟩
  ·exact hx hxr
  ·exact hxnot ⟨hxr,fun z hzr hzx => (_eU z).1 (hmin z hzx) hzr⟩
theorem _f5 (a b : Nat) : Nat.beq a b = true ↔ a = b := by
 induction a generalizing b with
 | zero =>
   cases b <;> simp [Nat.beq]
 | succ a ih =>
   cases b <;> simp [Nat.beq,ih]
theorem _eA (origDone curDone _bR : Nat) (bs : List Nat) (k : Nat) : (FC._bZ origDone curDone _bR bs).testBit k = true ↔ curDone.testBit k = true ∨ (_bR ≤ k ∧ k < _bR + bs.length ∧ ∀ j, (Nat.xor (PB._b bs (k - _bR)) (Nat.shiftLeft 1 k)).testBit j = true → origDone.testBit j = true) := by
  induction bs generalizing curDone _bR with
  | nil =>
      simp only [FC._bZ,List.length_nil,Nat.add_zero]
      constructor
      · exact Or.inl
      · rintro (h | ⟨h1,h2,_⟩)
        · exact h
        · omega
  | cons b bs ih =>
      let req := Nat.xor b (Nat.shiftLeft 1 _bR)
      have hcomm : Nat.land req origDone = Nat.land origDone req := by
        exact Nat.land_comm req origDone
      have _gc :
          Nat.beq (Nat.land req origDone) req=true ↔
            ∀ j, req.testBit j = true → origDone.testBit j = true := by
        rw [_f5,hcomm,
          OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z12]
      have _jL (c i:Nat) :
          (Nat.lor c (Nat.shiftLeft 1 i)).testBit k=true ↔
            c.testBit k = true ∨ i = k := by
        have hp : Nat.shiftLeft 1 i = 2 ^ i := by
          simp [Nat.shiftLeft,Nat.shiftLeft_eq]
        rw [hp]
        simp only [Nat.lor,Nat.testBit_bitwise,Nat.testBit_two_pow,
          Bool.or_false,Bool.or_eq_true,decide_eq_true_eq]
      have hhead :
          (if Nat.beq (Nat.land req origDone) req then
              Nat.lor curDone (Nat.shiftLeft 1 _bR)
            else curDone).testBit k=true ↔
            curDone.testBit k=true ∨
              (k=_bR ∧
                ∀ j, req.testBit j = true → origDone.testBit j = true) := by
        by_cases hp:∀ j,req.testBit j=true → origDone.testBit j=true
        · have hc:=_gc.mpr hp
          rw [hc]
          change (Nat.lor curDone (Nat.shiftLeft 1 _bR)).testBit k=true ↔ _
          rw [_jL]
          constructor
          · rintro (h | h)
            · exact Or.inl h
            · exact Or.inr ⟨h.symm,hp⟩
          · rintro (h | ⟨h,_⟩)
            · exact Or.inl h
            · exact Or.inr h.symm
        · have hc : Nat.beq (Nat.land req origDone) req = false := by
            cases h:Nat.beq (Nat.land req origDone) req with
            | false => rfl
            | true => exact False.elim (hp (_gc.mp h))
          rw [hc]
          change curDone.testBit k=true ↔ _
          constructor
          · exact Or.inl
          · rintro (h | ⟨_,h⟩)
            · exact h
            · exact False.elim (hp h)
      rw [FC._bZ,ih,hhead]
      by_cases heq:k=_bR
      · subst k
        have _ge : ¬ _bR + 1 ≤ _bR := by omega
        have _j3 : _bR < _bR + (b :: bs).length := by
          simp only [List.length_cons]
          omega
        simp only [_ge,false_and,or_false,Nat.sub_self,
          PB._b,le_refl,true_and,_j3,req]
      · by_cases _ge:_bR+1 ≤ k
        · have hstart : _bR ≤ k := by omega
          have hget :
              PB._b (b :: bs) (k - _bR) =
                PB._b bs (k - (_bR + 1)) := by
            have hk : k - _bR = (k - (_bR + 1)) + 1 := by omega
            rw [hk]
            rfl
          have _j3 :
              (k < _bR+1+bs.length) ↔
                (k < _bR + (b :: bs).length) := by
            simp only [List.length_cons]
            omega
          simp only [heq,false_and,or_false,_ge,hstart,true_and,
            hget,_j3]
        · have hstart : ¬ _bR ≤ k := by omega
          simp only [heq,false_and,or_false,_ge,hstart]
lemma _jt (n done : Nat) (below : List Nat) : FC._bx (n + 1) done below = FC._bZ (FC._bx n done below) (FC._bx n done below) 0 below := by
 induction n generalizing done with
 | zero => rfl
 | succ n ih =>
   simpa only [FC._bx] using
    ih (FC._bZ done done 0 below)
theorem _d9 (P:Type) [PartialOrder P] [Fintype P]
    (_e:P → P → Prop) (r t k:ℕ) :
    let _a := PB._f P _e r
    let below := PB._c _a
    (FC._bx (t+1) 0 below).testBit k=true ↔
      ∃ hk : k < _a.length, _a[k] ∈ PB._bp P t := by
  classical
  let _a := PB._f P _e r
  let below := PB._c _a
  change (FC._bx (t+1) 0 below).testBit k=true ↔
    ∃ hk:k < _a.length,_a[k] ∈ PB._bp P t
  have _ac:_a.Nodup :=
    PB._a7 P _e r
  have hxor (k:ℕ) (hk:k < _a.length) (j:ℕ) :
      (Nat.xor (PB._b below k) (Nat.shiftLeft 1 k)).testBit j =
          true ↔
        ∃ hj : j < _a.length, _a[j] < _a[k] := by
    by_cases hjk:j=k
    · subst j
      simp [below,Nat.testBit_xor,Nat.shiftLeft_eq,Nat.testBit_two_pow,
        PB._L _a hk k,hk]
    · have hle :
          (∃ hj:j < _a.length,_a[j] ≤ _a[k]) ↔
            (∃ hj : j < _a.length, _a[j] < _a[k]) := by
        constructor
        · rintro ⟨hj,h⟩
          refine ⟨hj,lt_of_le_of_ne h ?_⟩
          intro he
          have hi : (⟨j, hj⟩ : Fin _a.length) = ⟨k, hk⟩ := by
            first
            | exact _ac.get_injective he
            | exact?
          exact hjk (congrArg Fin.val hi)
        · rintro ⟨hj,h⟩
          exact ⟨hj,le_of_lt h⟩
      simp [below,Nat.testBit_xor,Nat.shiftLeft_eq,Nat.testBit_two_pow,
        PB._L _a hk j,
        hjk,Ne.symm hjk,hle]
  have _jD (k:ℕ) (hk:k < _a.length) (z:P) (hz:z < _a[k]) :
      ∃ j, ∃ hj : j < _a.length, _a[j] = z := by
    have hx:_a[k] ∈ PB._aa P r :=
      (PB._aG P _e r _a[k]).mp
        (List.getElem_mem hk)
    have hz' : z ∈ PB._aa P r :=
      PB._bJ P r _a[k] hx z (le_of_lt hz)
    have hzmem:z ∈ _a :=
      (PB._aG P _e r z).mpr hz'
    exact List.mem_iff_getElem.mp hzmem
  have _c3 (x:P) :
      x ∈ PB._bp P 0 ↔ ∀ z : P, ¬ z < x := by
    simp [PB._bp,PB._bh]
  induction t generalizing k with
  | zero =>
      have _fS :
          (FC._bx 1 0 below).testBit k=true ↔
            k < _a.length ∧
              ∀ j,(Nat.xor (PB._b below k)
                (Nat.shiftLeft 1 k)).testBit j = true → False := by
        simpa [FC._bx,below,
          PB._m] using
            (_eA 0 0 0 below k)
      rw [_fS]
      constructor
      · rintro ⟨hk,h⟩
        refine ⟨hk,(_c3 _).2 ?_⟩
        intro z hz
        obtain ⟨j,hj,hjz⟩:=_jD k hk z hz
        apply h j
        apply (hxor k hk j).2
        exact ⟨hj, by simpa [hjz] using hz⟩
      · rintro ⟨hk,hx⟩
        refine ⟨hk, ?_⟩
        intro j hjbit
        obtain ⟨hj,hjlt⟩:=(hxor k hk j).1 hjbit
        exact (_c3 _).1 hx _a[j] hjlt
  | succ t ih =>
      have _fS :
          (FC._bx (t+2) 0 below).testBit k=true ↔
            (FC._bx (t+1) 0 below).testBit k=true ∨
              (k < _a.length ∧
                ∀ j,(Nat.xor (PB._b below k)
                  (Nat.shiftLeft 1 k)).testBit j=true →
                    (FC._bx (t + 1) 0 below).testBit j = true) := by
        rw [show t + 2 = (t + 1) + 1 by omega, _jt,
          _eA]
        simp only [Nat.zero_le,zero_add,true_and,Nat.sub_zero,
          show below.length=_a.length from
            PB._m _a]
      change (FC._bx (t+2) 0 below).testBit k=true ↔ _
      rw [_fS]
      constructor
      · intro h
        rcases h with h | ⟨hk,h⟩
        · obtain ⟨hk,hx⟩:=(ih k).1 h
          exact ⟨hk,(_d0 P t _a[k]).2 (Or.inl hx)⟩
        · refine ⟨hk,(_d0 P t _a[k]).2 (Or.inr ?_)⟩
          intro z hz
          obtain ⟨j,hj,hjz⟩:=_jD k hk z hz
          have hjbit := (hxor k hk j).2 ⟨hj, by simpa [hjz] using hz⟩
          obtain ⟨hj',hjmem⟩:=(ih j).1 (h j hjbit)
          simpa [hjz] using hjmem
      · rintro ⟨hk,hx⟩
        rcases (_d0 P t _a[k]).1 hx with hx | hx
        · exact Or.inl ((ih k).2 ⟨hk,hx⟩)
        · refine Or.inr ⟨hk, ?_⟩
          intro j hjbit
          obtain ⟨hj,hjlt⟩:=(hxor k hk j).1 hjbit
          exact (ih j).2 ⟨hj,hx _a[j] hjlt⟩
lemma _eh
  (P:Type) [PartialOrder P] [Fintype P]
  (_e:P → P → Prop) (r t:ℕ) :
  ({a:P | a ∈ PB._f P _e r ∧
    a ∈ PB._bp P t}:Set P) =
   PB._bp P t ∩ PB._aa P r := by
 ext a
 simp only [Set.mem_setOf_eq,Set.mem_inter_iff,
  PB._aG,and_comm]
lemma _d1 (P : Type) [PartialOrder P] [Fintype P] (_e : P → P → Prop) (r t : ℕ) : (PB._c (PB._f P _e r)).take (PB._k P _e r t).length = PB._c (PB._k P _e r t) := by
  by_cases ht:t ≤ Fintype.card P
  · obtain ⟨suf,hs,hn⟩ :=
      PB._ab P _e r t
        (Fintype.card P) ht
    have hf:=PB._bd
      P _e r (Fintype.card P) (le_refl _)
    rw [← hf,hs]
    exact PB._cs _ _ hn
  · have ht' : Fintype.card P ≤ t := by omega
    rw [PB._bd P _e r t ht']
    rw [← PB._m
      (PB._f P _e r)]
    simp
theorem _cH (P : Type) [PartialOrder P] [Fintype P] (_e : P → P → Prop) (r t : ℕ) (_b8 : (PB._f P _e r).length ≤ 16) : FC._ca t (PB._c (PB._f P _e r)) = PB._c (PB._k P _e r t) := by
 classical
 have hc :
   (PB._bp P t ∩ PB._aa P r).ncard =
    (PB._k P _e r t).length := by
  rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  have heq :
    (Set.toFinite
     (PB._bp P t ∩ PB._aa P r)).toFinset =
     (PB._k P _e r t).toFinset := by
   ext x
   simp only [Set.Finite.mem_toFinset,List.mem_toFinset,
    PB._aJ]
  rw [heq,List.toFinset_card_of_nodup
   (PB._bc P _e r t)]
 have hcount :=
  (PB._aP
   (PB._f P _e r)
   (PB._a7 P _e r) _b8
   (FC._bx (t+1) 0
    (PB._c
     (PB._f P _e r)))
   (fun a => a ∈ PB._bp P t)
   (_d9 P _e r t)).1
 rw [_eh P _e r t,hc] at hcount
 dsimp only [FC._ca]
 rw [FE._aM,hcount]
 exact _d1 P _e r t
theorem _fI (P:Type) [PartialOrder P] [Fintype P]
  (_cP:∀ w:P,({z:P | ¬ w ≤ z ∧ ¬ z ≤ w}:Set P).ncard≤6)
  (_cw :
   let cnt (_f7 : List (P × P)) :=
    Nat.card {σ : P ≃ Fin (Fintype.card P) //
     (∀ a b:P,a < b → σ a < σ b) ∧ ∀ c ∈ _f7, σ c.1 < σ c.2}
   ¬ (∃ x y u v:P,x ≠ y∧u ≠ v ∧
    ∀ p ∈ [(x,y),(y,x)], ∀ q ∈ [(u,v),(v,u)],
     cnt [p]+cnt [p,q] ≤ cnt []))
  (_dL:0 < PB._bl P [])
  (Q:Set P) (hQ_down:∀ w ∈ Q, ∀ z:P,z ≤ w → z ∈ Q)
  {u v:P} (huQ:u ∈ Q) (hvQ:v ∈ Q)
  (hnuv:¬ u ≤ v) (hnvu:¬ v ≤ u)
  (hheavy:2 * PB._bl P [] < 3 * PB._bl P [(u,v)]) :
  let dmQ : Set P := {a : P | a ∈ Q ∧ a < v ∧ ¬ a < u}
  let dpQ : Set P := {a : P | a ∈ Q ∧ u < a ∧ ¬ v < a}
  let slV : ℕ := 6 - ({z : P | z ∈ Q ∧ ¬ v ≤ z ∧ ¬ z ≤ v} : Set P).ncard
  2 ≤ dmQ.ncard+dpQ.ncard+slV ∧
  ¬ (slV=0∧dmQ = ∅ ∧ ∀ a ∈ dpQ, ∀ b ∈ dpQ,a ≤ b∨b ≤ a) ∧
  ¬ (slV = 0 ∧ dpQ = ∅ ∧ ∀ a ∈ dmQ, ∀ b ∈ dmQ, a ≤ b ∨ b ≤ a) := by
 classical
 let dmP : Set P := {a : P | a < v ∧ ¬ a < u}
 let dpP : Set P := {a : P | u < a ∧ ¬ v < a}
 let dmQ : Set P := {a : P | a ∈ Q ∧ a < v ∧ ¬ a < u}
 let dpQ : Set P := {a : P | a ∈ Q ∧ u < a ∧ ¬ v < a}
 let incQ : Set P := {z : P | z ∈ Q ∧ ¬ v ≤ z ∧ ¬ z ≤ v}
 let incOut : Set P := {z : P | z ∉ Q ∧ ¬ v ≤ z ∧ ¬ z ≤ v}
 let slV : ℕ := 6 - incQ.ncard
 change 2 ≤ dmQ.ncard+dpQ.ncard+slV ∧
  ¬ (slV=0∧dmQ = ∅ ∧ ∀ a ∈ dpQ, ∀ b ∈ dpQ,a ≤ b∨b ≤ a) ∧
  ¬ (slV=0∧dpQ = ∅ ∧ ∀ a ∈ dmQ, ∀ b ∈ dmQ,a ≤ b∨b ≤ a)
 obtain ⟨h1,h2,h3⟩ :=
  PB._fC P _cw u v
   ⟨_dL,hheavy⟩ hnuv hnvu
 change 2 ≤ dmP.ncard+dpP.ncard at h3
 have hdm : dmQ = dmP := by
  ext a
  change (a ∈ Q∧a < v ∧ ¬ a < u) ↔ (a < v ∧ ¬ a < u)
  constructor
  ·rintro ⟨_,ha,hb⟩
   exact ⟨ha,hb⟩
  ·rintro ⟨ha,hb⟩
   exact ⟨hQ_down v hvQ a (le_of_lt ha),ha,hb⟩
 have hincDisj : Disjoint incQ incOut := by
  apply Set.disjoint_left.mpr
  intro a ha hb
  change a ∈ Q ∧ ¬ v ≤ a ∧ ¬ a ≤ v at ha
  change a ∉ Q ∧ ¬ v ≤ a ∧ ¬ a ≤ v at hb
  exact hb.1 ha.1
 have hincUnion :
   (incQ ∪ incOut).ncard = incQ.ncard + incOut.ncard := by
  first
  | exact Set.ncard_union_eq hincDisj (Set.toFinite _) (Set.toFinite _)
  | exact Set.ncard_union_eq hincDisj
 have hincSub :
   incQ ∪ incOut ⊆ {z : P | ¬ v ≤ z ∧ ¬ z ≤ v} := by
  intro a ha
  rcases ha with ha | ha
  ·exact ⟨ha.2.1,ha.2.2⟩
  ·exact ⟨ha.2.1,ha.2.2⟩
 have hincCap : incQ.ncard + incOut.ncard ≤ 6 := by
  have hc:=Set.ncard_le_ncard hincSub (Set.toFinite _)
  rw [hincUnion] at hc
  exact le_trans hc (_cP v)
 have _jl : incOut.ncard ≤ slV := by
  dsimp [slV]
  omega
 have hdiffSub : dpP \ Q ⊆ incOut := by
  intro a ha
  have hp:u < a ∧ ¬ v < a:=ha.1
  have hnotQ:a ∉ Q:=ha.2
  have hnotav : ¬ a ≤ v := by
   intro hav
   exact hnotQ (hQ_down v hvQ a hav)
  have hnotva : ¬ v ≤ a := by
   intro hva
   have hne : v ≠ a := by
    intro he
    subst a
    exact hnotQ hvQ
   exact hp.2 (lt_of_le_of_ne hva hne)
  exact ⟨hnotQ,hnotva,hnotav⟩
 have hdiffBound : (dpP \ Q).ncard ≤ slV := by
  exact le_trans (Set.ncard_le_ncard hdiffSub (Set.toFinite _)) _jl
 have hdpUnion : dpP = dpQ ∪ (dpP \ Q) := by
  ext a
  change (u < a ∧ ¬ v < a) ↔
   (a ∈ Q∧u < a ∧ ¬ v < a) ∨
    ((u < a ∧ ¬ v < a)∧a ∉ Q)
  by_cases ha:a ∈ Q <;> simp [ha]
 have hdpDisj : Disjoint dpQ (dpP \ Q) := by
  apply Set.disjoint_left.mpr
  intro a ha hb
  have haQ:a ∈ Q:=ha.1
  exact hb.2 haQ
 have hdpCard :
   (dpQ ∪ (dpP \ Q)).ncard = dpQ.ncard + (dpP \ Q).ncard := by
  first
  | exact Set.ncard_union_eq hdpDisj (Set.toFinite _) (Set.toFinite _)
  | exact Set.ncard_union_eq hdpDisj
 have hdpBound : dpP.ncard ≤ dpQ.ncard + slV := by
  rw [hdpUnion,hdpCard]
  omega
 have htotal : 2 ≤ dmQ.ncard + dpQ.ncard + slV := by
  rw [hdm]
  omega
 have hinside : slV = 0 → ∀ a, a ∈ dpP → a ∈ Q := by
  intro _c3 a ha
  by_contra hn
  have hsingle : ({a} : Set P) ⊆ dpP \ Q := by
   intro b hb
   have hba : b = a := by simpa using hb
   subst b
   exact ⟨ha,hn⟩
  have hc:=Set.ncard_le_ncard hsingle (Set.toFinite _)
  have hone : ({a} : Set P).ncard = 1 := by simp
  omega
 refine ⟨htotal, ?_, ?_⟩
 ·rintro ⟨_c3,_gC,_iX⟩
  apply h1
  constructor
  ·intro a hav
   by_contra hau
   have ha:a ∈ dmQ :=
    ⟨hQ_down v hvQ a (le_of_lt hav),hav,hau⟩
   simpa [_gC] using ha
  ·intro a b hua hnva hub hnvb
   have haP:a ∈ dpP:=⟨hua,hnva⟩
   have hbP:b ∈ dpP:=⟨hub,hnvb⟩
   have haQ:a ∈ dpQ:=⟨hinside _c3 a haP,hua,hnva⟩
   have hbQ:b ∈ dpQ:=⟨hinside _c3 b hbP,hub,hnvb⟩
   exact _iX a haQ b hbQ
 ·rintro ⟨_c3,_gC,_iX⟩
  apply h2
  constructor
  ·intro a hua
   by_contra hnva
   have haP:a ∈ dpP:=⟨hua,hnva⟩
   have haQ:a ∈ dpQ:=⟨hinside _c3 a haP,hua,hnva⟩
   simpa [_gC] using haQ
  ·intro a b hav hnau hbv hnbu
   have haQ:a ∈ dmQ :=
    ⟨hQ_down v hvQ a (le_of_lt hav),hav,hnau⟩
   have hbQ:b ∈ dmQ :=
    ⟨hQ_down v hvQ b (le_of_lt hbv),hbv,hnbu⟩
   exact _iX a haQ b hbQ
private theorem _be
  (P:Type) [PartialOrder P] [Fintype P]
  (_e:P → P → Prop) (r ndepth b:ℕ)
  (_gf:({x:P | ∀ z:P, ¬ z < x}:Set P).ncard=2)
  (_bs:∀ x ∈ ({x:P | ∀ z:P, ¬ z < x}:Set P),
   ({z:P | ¬ x ≤ z ∧ ¬ z ≤ x}:Set P).ncard ≤ b)
  (i:ℕ) (hi:i < 2) :
  PB._b
   (PB._u
    (PB._k P _e r ndepth)) i ≤ b := by
 classical
 let pre := PB._k P _e r 0
 let _a := PB._k P _e r ndepth
 have hpre:pre=PB._U _e
   (PB._d P 0):=rfl
 have _cf : pre.length = 2 := by
  rw [hpre,PB._ak,
   PB._bh,_gf]
 obtain ⟨suf,hs,_⟩ :=
  PB._ab P _e r 0 ndepth
   (Nat.zero_le _)
 change _a=pre ++ suf at hs
 have hipre : i < pre.length := by omega
 have hiverts : i < _a.length := by
  rw [hs,List.length_append]
  omega
 have heq : _a[i] = pre[i] := by
  simp [hs,hipre]
 have _bm : _a[i] ∈ PB._d P 0 := by
  apply (PB._aA _e
   (PB._d P 0) _a[i]).1
  rw [← hpre,heq]
  exact List.getElem_mem ..
 have hmin : _a[i] ∈ ({x : P | ∀ z : P, ¬ z < x} : Set P) := by
  simpa only [PB._bh] using _bm
 have _iB :
   ({z:P | z ∈ _a ∧ ¬ _a[i] ≤ z ∧ ¬ z ≤ _a[i]}:Set P) ⊆
    {z : P | ¬ _a[i] ≤ z ∧ ¬ z ≤ _a[i]} := by
  intro z hz
  exact ⟨hz.2.1,hz.2.2⟩
 change PB._b
  (PB._u _a) i ≤ b
 rw [PB._ax _a
  (PB._bc P _e r ndepth) hiverts]
 exact le_trans (Set.ncard_le_ncard _iB (Set.toFinite _)) (_bs _ hmin)
private theorem _cx (n : ℕ) (h : n ≤ 3) : Nat.ble 4 n = false := by
 have hn : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
 rcases hn with h | h | h | h <;> subst n <;> decide
private theorem _cD (n : ℕ) (h : n ≤ 4) : Nat.ble 5 n = false := by
 have hn : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
 rcases hn with h | h | h | h | h <;> subst n <;> decide
theorem _dJ (P:Type) [PartialOrder P] [Fintype P]
  (_e:P → P → Prop) (lk r ndepth:ℕ)
  (hlk:PB._bo lk P) :
  let _a := PB._k P _e r ndepth
  let ni := PB._u _a
  (Nat.beq lk 3 && (Nat.ble 4 (FC._b ni 0) || Nat.ble 4 (FC._b ni 1)))=false ∧
  (Nat.beq lk 4 && (Nat.ble 5 (FC._b ni 0) || Nat.ble 5 (FC._b ni 1))) = false := by
 classical
 dsimp only
 constructor
 ·by_cases h3:lk=3
  ·subst lk
   simp only [PB._bo, ↓reduceIte] at hlk
   have h0:=_be P _e r ndepth 3
    hlk.1 hlk.2.2.2 0 (by omega)
   have h1:=_be P _e r ndepth 3
    hlk.1 hlk.2.2.2 1 (by omega)
   have hb0:=_cx _ h0
   have hb1:=_cx _ h1
   simp [FE._W,hb0,hb1]
  ·simp [h3]
 ·by_cases h4:lk=4
  ·subst lk
   simp only [PB._bo, ↓reduceIte] at hlk
   have h0:=_be P _e r ndepth 4
    hlk.1 hlk.2.2.2.1 0 (by omega)
   have h1:=_be P _e r ndepth 4
    hlk.1 hlk.2.2.2.1 1 (by omega)
   have hb0:=_cD _ h0
   have hb1:=_cD _ h1
   simp [FE._W,hb0,hb1]
  ·simp [h4]
theorem _fJ (P:Type) [PartialOrder P] [Fintype P]
  (_cP:∀ u:P,({z:P | ¬ u ≤ z ∧ ¬ z ≤ u}:Set P).ncard≤6)
  (_dz:¬ (∃ x y:P,x ≠ y∧(∀ k:P,x < k ↔ y < k) ∧
   ∀ p ∈ [(x,y),(y,x)], ∀ a b:P,a < p.1 → ¬ a < p.2 → b < p.1 → ¬ b < p.2 →
    b < a∨a=b∨a < b))
  (_e:P → P → Prop) (r ndepth:ℕ) :
  let _a := PB._k P _e r ndepth
  let nb := PB._c _a
  let no := PB._D _a
  let ni := PB._u _a
  let n := nb.length
  let full := (Nat.shiftLeft 1 n) - 1
  let _t := FC._a3 0 nb
  FC._bH full n nb _t no ni n 0 = false := by
 classical
 let Q : Set P := PB._bp P ndepth ∩ PB._aa P r
 let _a := PB._k P _e r ndepth
 let below := PB._c _a
 let outL := PB._D _a
 let incL := PB._u _a
 let n := _a.length
 let full := Nat.shiftLeft 1 n - 1
 let _t := (PB._n n 0).map fun i =>
  Nat.xor (PB._b below i) (Nat.shiftLeft 1 i)
 have _cf:below.length=n:=PB._m _a
 have hQdown : ∀ x ∈ Q, ∀ z : P, z ≤ x → z ∈ Q := by
  intro x hx z hzx
  exact ⟨PB._fg P ndepth x hx.1 z hzx,
   PB._bJ P r x hx.2 z hzx⟩
 have _bm : ∀ z : P, z ∈ _a ↔ z ∈ Q := by
  intro z
  exact PB._aJ P _e r ndepth z
 have _ac:_a.Nodup :=
  PB._bc P _e r ndepth
 have hltbit (i k:ℕ) (hi:i < n) (hk:k < n) :
   (PB._b _t i).testBit k =
    decide (_a[k] < _a[i]) := by
  have hget:PB._b _t i =
    Nat.xor (PB._b below i) (Nat.shiftLeft 1 i) := by
   dsimp [_t]
   rw [PB._jv _ _ _
    (by simpa [PB._dk] using hi)]
   rw [PB._fP]
   simp
  rw [hget]
  change ((PB._b below i) ^^^ (1 <<< i)).testBit k=_
  rw [Nat.testBit_xor,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow]
  rw [show (PB._b below i).testBit k =
    decide (_a[k] ≤ _a[i]) by
   simpa [below,n,hk] using
    PB._L _a hi k]
  by_cases hki:k=i
  ·subst k
   simp
  ·have hne : _a[k] ≠ _a[i] := by
    intro heq
    have : k = i := by
     simpa [_ac.getElem_inj_iff] using heq
    exact hki this
   simp [hki,Ne.symm hki,hne,lt_iff_le_and_ne]
 have _b9 (k : ℕ) (hk : k < n) : full.testBit k = true := by
  simp [full,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,hk]
 have houtbit (i k:ℕ) (hi:i < n) (hk:k < n) :
   (PB._b outL i).testBit k =
    decide (_a[i] < _a[k]) := by
  simpa [outL,n,hk] using
   PB._aQ _a hi k
 have hbelowbit (i k:ℕ) (hi:i < n) (hk:k < n) :
   (PB._b below i).testBit k =
    decide (_a[k] ≤ _a[i]) := by
  simpa [below,n,hk] using
   PB._L _a hi k
 have _iX (u v:ℕ) (hu:u < n) (hv:v < n)
   (hc:PB._G below
    (Nat.land (PB._b _t u)
     (Nat.xor full (PB._b _t v)))=true) :
   ∀ a ∈ Q, ∀ b ∈ Q,
    a < _a[u] → ¬ a < _a[v] →
    b < _a[u] → ¬ b < _a[v] → a ≤ b ∨ b ≤ a := by
  intro a ha b hb hau hav hbu hbv
  have ha' : a ∈ _a:=(_bm a).2 ha
  have hb' : b ∈ _a:=(_bm b).2 hb
  obtain ⟨i,hi,hia⟩:=List.mem_iff_getElem.mp ha'
  obtain ⟨j,hj,hjb⟩:=List.mem_iff_getElem.mp hb'
  have hi' : i < n:=hi
  have hj' : j < n:=hj
  have hmi:(Nat.land (PB._b _t u)
    (Nat.xor full (PB._b _t v))).testBit i = true := by
   change ((PB._b _t u) &&&
    (full ^^^ PB._b _t v)).testBit i=true
   rw [Nat.testBit_and,Nat.testBit_xor,hltbit u i hu hi',
    hltbit v i hv hi',_b9 i hi']
   simp [hia,hau,hav]
  have hmj:(Nat.land (PB._b _t u)
    (Nat.xor full (PB._b _t v))).testBit j = true := by
   change ((PB._b _t u) &&&
    (full ^^^ PB._b _t v)).testBit j=true
   rw [Nat.testBit_and,Nat.testBit_xor,hltbit u j hu hj',
    hltbit v j hv hj',_b9 j hj']
   simp [hjb,hbu,hbv]
  by_cases hij:i=j
  ·subst j
   exact Or.inl (le_of_eq (hia.symm.trans hjb))
  ·have hc' := (PB._hR below _).1 hc
    i (by simpa [_cf] using hi') j (by simpa [_cf] using hj')
    hmi hmj hij
   rcases hc' with hc' | hc'
   ·left
    rw [hbelowbit j i hj' hi'] at hc'
    simpa [hia,hjb] using of_decide_eq_true hc'
   ·right
    rw [hbelowbit i j hi' hj'] at hc'
    simpa [hia,hjb] using of_decide_eq_true hc'
 have hfalse:((PB._n n 0).any fun x =>
   Nat.beq (PB._b incL x) 6 &&
   (PB._n (n - (x+1)) (x+1)).any fun y =>
    Nat.beq (PB._b incL y) 6 &&
    Nat.beq (PB._b outL x)
     (PB._b outL y) &&
    PB._G below
     (Nat.land (PB._b _t x)
      (Nat.xor full (PB._b _t y))) &&
    PB._G below
     (Nat.land (PB._b _t y)
      (Nat.xor full (PB._b _t x)))) = false := by
  cases hbad:(PB._n n 0).any (fun x =>
   Nat.beq (PB._b incL x) 6 &&
   (PB._n (n - (x+1)) (x+1)).any (fun y =>
    Nat.beq (PB._b incL y) 6 &&
    Nat.beq (PB._b outL x)
     (PB._b outL y) &&
    PB._G below
     (Nat.land (PB._b _t x)
      (Nat.xor full (PB._b _t y))) &&
    PB._G below
     (Nat.land (PB._b _t y)
      (Nat.xor full (PB._b _t x))))) with
  | false => rfl
  | true =>
   obtain ⟨x,hxmem,hx⟩:=List.any_eq_true.mp hbad
   have hxlt : x < n := by
    have:=(PB._hZ n 0 x).1 hxmem
    omega
   simp only [Bool.and_eq_true] at hx
   obtain ⟨hxinc,hyany⟩:=hx
   obtain ⟨y,hymem,hy⟩:=List.any_eq_true.mp hyany
   have hyrange :=
    (PB._hZ (n - (x+1)) (x+1) y).1 hymem
   have hxy : x < y := by omega
   have hylt : y < n := by omega
   simp only [Bool.and_eq_true,and_assoc] at hy
   obtain ⟨hyinc,_jl,hc1,hc2⟩:=hy
   have hxQ:_a[x] ∈ Q:=(_bm _).1 (List.getElem_mem hxlt)
   have hyQ:_a[y] ∈ Q:=(_bm _).1 (List.getElem_mem hylt)
   have hne : _a[x] ≠ _a[y] := by
    intro heq
    have : x = y := by
     simpa [_ac.getElem_inj_iff] using heq
    omega
   have hxinc' :
     ({z:P | z ∈ Q ∧ ¬ _a[x] ≤ z ∧ ¬ z ≤ _a[x]}:Set P).ncard =
      6 := by
    have h:=PB._ax _a _ac hxlt
    have heq:=Nat.eq_of_beq_eq_true hxinc
    rw [show PB._b incL x=_ from h] at heq
    simpa only [_bm] using heq
   have hyinc' :
     ({z:P | z ∈ Q ∧ ¬ _a[y] ≤ z ∧ ¬ z ≤ _a[y]}:Set P).ncard =
      6 := by
    have h:=PB._ax _a _ac hylt
    have heq:=Nat.eq_of_beq_eq_true hyinc
    rw [show PB._b incL y=_ from h] at heq
    simpa only [_bm] using heq
   have hout' : PB._b outL x =
     PB._b outL y:=Nat.eq_of_beq_eq_true _jl
   have houtQ : ∀ k ∈ Q, _a[x] < k ↔ _a[y] < k := by
    intro k hk
    have hk' : k ∈ _a:=(_bm k).2 hk
    obtain ⟨i,hi,hik⟩:=List.mem_iff_getElem.mp hk'
    have hi' : i < n:=hi
    have hb:=congrArg (fun m:ℕ => m.testBit i) hout'
    rw [houtbit x i hxlt hi',houtbit y i hylt hi'] at hb
    simpa [hik] using hb
   exact False.elim
    (OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z28 P _cP _dz Q
     hQdown hxQ hyQ hne hxinc' hyinc' houtQ
     (_iX x y hxlt hylt hc1) (_iX y x hylt hxlt hc2))
 simp only [FE._dZ,
  FE._eb]
 simpa [_a,below,outL,incL,n,full,_t,_cf] using hfalse
theorem _i9 (mask rem v bound : Nat) (a b : List Nat) (h : ∀ i, i < bound → FC._b a i = FC._b b i) (hv : v + rem ≤ bound) : FC._dm mask rem v a = FC._dm mask rem v b := by
 induction rem generalizing v with
 | zero => rfl
 | succ rem ih =>
   simp only [FC._dm]
   rw [h v (by omega), ih (v + 1) (by omega)]
theorem _gv (a b : List Nat) (bound rem v : Nat) (acc : List Nat) (h : ∀ i, i < bound → FC._b a i = FC._b b i) (hv : v + rem ≤ bound) : FC._af a rem v acc = FC._af b rem v acc := by
 induction rem generalizing v acc with
 | zero => rfl
 | succ rem ih =>
   simp only [FC._af]
   rw [h v (by omega), h (v - 1) (by omega)]
   apply ih
   omega
theorem _hI (r s0 s1 s2 _g : Nat) (a b : List Nat) (h : ∀ i, i < _g → FC._b a i = FC._b b i) : FC._aB r s0 s1 s2 _g a = FC._aB r s0 s1 s2 _g b := by
 have _eo (lim v:Nat) (acc:List Nat) (hlim:lim ≤ _g) :
   FC._af a (lim - v) v acc =
    FC._af b (lim - v) v acc := by
  by_cases hv:lim ≤ v
  ·simp [Nat.sub_eq_zero_of_le hv,FC._af]
  ·apply _gv a b _g (lim - v) v acc h
   omega
 have hlim1 :
   (if Nat.ble _g (s0 + s1) then _g else s0 + s1) ≤ _g := by
  split <;> simp_all <;> omega
 have hlim2 :
   (if Nat.ble _g (s0 + s1 + s2) then _g else s0 + s1 + s2) ≤ _g := by
  split <;> simp_all <;> omega
 have h0 :
   FC._dm (Nat.shiftLeft 1 _g - 1) _g 0 a =
    FC._dm (Nat.shiftLeft 1 _g - 1) _g 0 b :=
  _i9 _ _ _ _ _ _ h (by omega)
 have hloop1 (acc:List Nat) :
   FC._af a
     ((if Nat.ble _g (s0+s1) then _g else s0+s1) - (s0+1))
     (s0+1) acc =
    FC._af b
     ((if Nat.ble _g (s0+s1) then _g else s0+s1) - (s0+1))
     (s0+1) acc :=
  _eo _ _ acc hlim1
 have hloop2 (acc:List Nat) :
   FC._af a
     ((if Nat.ble _g (s0+s1+s2) then _g else s0+s1+s2) -
      (s0+s1+1))
     (s0+s1+1) acc =
    FC._af b
     ((if Nat.ble _g (s0+s1+s2) then _g else s0+s1+s2) -
      (s0+s1+1))
     (s0+s1+1) acc :=
  _eo _ _ acc hlim2
 simp only [FC._aB,h0,hloop1,hloop2]
theorem _e5 (P:Type) [PartialOrder P] [Fintype P]
  (_hJ:3 ≤ Fintype.card P)
  (_e:P → P → Prop) (r ndepth:ℕ)
  (hr:r≤2) (hr_le:r ≤ ndepth) :
  let _a := PB._k P _e r ndepth
  let fullVerts := PB._f P _e r
  let s0 := (PB._d P 0).ncard
  let ns1 := (PB._d P 1 ∩ PB._aa P r).ncard
  let ns2 := if ndepth ≤ 1 then 0 else (PB._d P 2 ∩ PB._aa P r).ncard
  let s2_full := (PB._d P 2 ∩ PB._aa P r).ncard
  let _g := if Nat.beq r 0 then s0 else if Nat.beq r 1 then s0 + ns1 else s0 + ns1 + ns2
  _g=PB._Q r s0 ns1 s2_full ∧
  _g=(PB._k P _e r r).length ∧
  _g ≤ _a.length ∧
  _g ≤ fullVerts.length ∧
  (∀ i (h1:i < _a.length) (h2:i < fullVerts.length),
   i < _g → _a[i]'h1=fullVerts[i]'h2) ∧
  FC._aB r s0 ns1 ns2 _g (PB._c _a) =
   PB._aB r s0 ns1 s2_full _g (PB._c fullVerts) := by
 classical
 let _a := PB._k P _e r ndepth
 let fullVerts := PB._f P _e r
 let base := PB._k P _e r r
 let s0 := (PB._d P 0).ncard
 let ns1 := (PB._d P 1 ∩ PB._aa P r).ncard
 let s2 := (PB._d P 2 ∩ PB._aa P r).ncard
 let ns2 := if ndepth ≤ 1 then 0 else s2
 let _g := if Nat.beq r 0 then s0 else if Nat.beq r 1 then s0 + ns1 else s0 + ns1 + ns2
 change _g=PB._Q r s0 ns1 s2 ∧
  _g=base.length∧_g ≤ _a.length∧_g ≤ fullVerts.length ∧
  (∀ i (h1:i < _a.length) (h2:i < fullVerts.length),
   i < _g → _a[i]'h1=fullVerts[i]'h2) ∧
  FC._aB r s0 ns1 ns2 _g (PB._c _a) =
   PB._aB r s0 ns1 s2 _g (PB._c fullVerts)
 have _jj : r = 0 ∨ r = 1 ∨ r = 2 := by omega
 have hstage : _g = PB._Q r s0 ns1 s2 := by
  rcases _jj with h | h | h
  ·subst r
   simp [_g,PB._Q]
  ·subst r
   simp [_g,PB._Q]
  ·subst r
   have hn : ¬ ndepth ≤ 1 := by omega
   simp [_g,ns2,PB._Q,hn]
 have _cf : _g = base.length := by
  rcases _jj with h | h | h
  ·subst r
   simp [_g,base,s0,PB._k,
    PB._T,PB._ak]
  ·subst r
   simp [_g,base,s0,ns1,PB._k,
    PB._T,PB._ak]
  ·subst r
   have hn : ¬ ndepth ≤ 1 := by omega
   simp [_g,ns2,hn,base,s0,ns1,s2,PB._k,
    PB._T,PB._ak,
    Nat.add_assoc]
 have hs2 (below:List Nat) :
   FC._aB r s0 ns1 ns2 _g below =
    FC._aB r s0 ns1 s2 _g below := by
  rcases _jj with h | h | h
  ·subst r
   simp [FC._aB]
  ·subst r
   simp [FC._aB]
  ·subst r
   have hn : ¬ ndepth ≤ 1 := by omega
   simp [ns2,hn]
 obtain ⟨suf1,hv,hn1⟩ :=
  PB._ab P _e r r ndepth hr_le
 change _a=base ++ suf1 at hv
 change ∀ a ∈ base, ∀ b ∈ suf1, ¬ b ≤ a at hn1
 have hrcard : r ≤ Fintype.card P := by omega
 obtain ⟨suf2,hf,hn2⟩ :=
  PB._ab P _e r r (Fintype.card P) hrcard
 change fullVerts=base ++ suf2 at hf
 change ∀ a ∈ base, ∀ b ∈ suf2, ¬ b ≤ a at hn2
 have hvlen : _g ≤ _a.length := by
  rw [_cf,hv,List.length_append]
  omega
 have hflen : _g ≤ fullVerts.length := by
  rw [_cf,hf,List.length_append]
  omega
 have hindices :
   ∀ i (h1:i < _a.length) (h2:i < fullVerts.length),
    i < _g → _a[i]'h1 = fullVerts[i]'h2 := by
  intro i h1 h2 hi
  have hib : i < base.length := by omega
  simp only [hv,hf,List.getElem_append_left hib]
 have ht :
   (PB._c _a).take _g =
    (PB._c fullVerts).take _g := by
  rw [_cf,hv,hf,
   PB._cs base suf1 hn1,
   PB._cs base suf2 hn2]
 have hget:∀ i,i < _g →
   FC._b (PB._c _a) i =
    FC._b (PB._c fullVerts) i := by
  intro i hi
  have ha : i < (PB._c _a).length := by
   rw [PB._m]
   omega
  have hb : i < (PB._c fullVerts).length := by
   rw [PB._m]
   omega
  have hta : i < ((PB._c _a).take _g).length := by
   simp only [List.length_take,PB._m]
   omega
  have htb : i < ((PB._c fullVerts).take _g).length := by
   simp only [List.length_take,PB._m]
   omega
  have hg:=congrArg (fun l => PB._b l i) ht
  rw [PB._av _ _ hta,
   PB._av _ _ htb] at hg
  rw [FE._W,FE._W,
   PB._av _ _ ha,
   PB._av _ _ hb]
  simpa only [List.getElem_take] using hg
 refine ⟨hstage,_cf,hvlen,hflen,hindices, ?_⟩
 rw [hs2]
 rw [_hI r s0 ns1 s2 _g
  (PB._c _a)
  (PB._c fullVerts) hget]
 exact FE._gj r s0 ns1 s2 _g
  (PB._c fullVerts)
theorem _eP (P:Type) [PartialOrder P] [Fintype P]
  (_hJ:3 ≤ Fintype.card P)
  (_e:P → P → Prop)
  (_hv:∀ x:P, ¬ _e x x)
  (_fi:∀ x y:P,x ≠ y → _e x y∨_e y x)
  (_ci:∀ x y z:P,_e x y → _e y z → _e x z)
  (_iJ:∀ x y:P,x < y → _e x y)
  (r ndepth:ℕ) (hr:r≤2) (hr_le:r ≤ ndepth) :
  let _a := PB._k P _e r ndepth
  let s0 := (PB._d P 0).ncard
  let ns1 := (PB._d P 1 ∩ PB._aa P r).ncard
  let ns2 := if ndepth ≤ 1 then 0 else (PB._d P 2 ∩ PB._aa P r).ncard
  let _g := if Nat.beq r 0 then s0 else if Nat.beq r 1 then s0 + ns1 else s0 + ns1 + ns2
  let req0 := FC._aB r s0 ns1 ns2 _g (PB._c _a)
  let perm := PB._e8 _a _e _g
  _g ≤ _a.length ∧
  req0.length=_g ∧
  (∀ v < _g,FC._b req0 v < Nat.shiftLeft 1 _g) ∧
  perm.length=_g ∧
  perm.Nodup ∧
  (∀ v ∈ perm,v < _g) ∧
  (∀ u (hu:u < _a.length) v (hv:v < _a.length),
   u < _g → v < _g →
   (FC._w u v perm=true ↔ _e (_a[u]'hu) (_a[v]'hv))) ∧
  (∀ u < _g, ∀ v < _g,
   (FC._b req0 v).testBit u = true → FC._w u v perm = true) := by
 classical
 let _a := PB._k P _e r ndepth
 let full := PB._f P _e r
 let s0 := (PB._d P 0).ncard
 let ns1 := (PB._d P 1 ∩ PB._aa P r).ncard
 let ns2 := if ndepth ≤ 1 then 0 else
  (PB._d P 2 ∩ PB._aa P r).ncard
 let s2 := (PB._d P 2 ∩ PB._aa P r).ncard
 let _g := if Nat.beq r 0 then s0 else if Nat.beq r 1 then s0 + ns1 else s0 + ns1 + ns2
 let req0 := FC._aB r s0 ns1 ns2 _g
  (PB._c _a)
 let perm := PB._e8 _a _e _g
 change _g ≤ _a.length∧req0.length=_g ∧
  (∀ v < _g,FC._b req0 v < Nat.shiftLeft 1 _g) ∧
  perm.length=_g∧perm.Nodup∧(∀ v ∈ perm,v < _g) ∧
  (∀ u (hu:u < _a.length) v (hv:v < _a.length),
   u < _g → v < _g →
   (FC._w u v perm=true ↔
    _e (_a[u]'hu) (_a[v]'hv))) ∧
  (∀ u < _g, ∀ v < _g,
   (FC._b req0 v).testBit u=true →
    FC._w u v perm=true)
 have hm:=_e5 P _hJ _e r ndepth hr hr_le
 change _g=PB._Q r s0 ns1 s2 ∧
  _g=(PB._k P _e r r).length ∧
  _g ≤ _a.length∧_g ≤ full.length ∧
  (∀ i (h1:i < _a.length) (h2:i < full.length),
   i < _g → _a[i]'h1=full[i]'h2) ∧
  req0=PB._aB r s0 ns1 s2 _g
   (PB._c full) at hm
 rcases hm with ⟨hB,_,hb,hf,hpre,hreq⟩
 have hp:=PB._gU _a _e _g
  (PB._bc P _e r ndepth) hb _hv _fi _ci
 change perm.length=_g∧perm.Nodup∧(∀ v ∈ perm,v < _g) ∧
  (∀ u (hu:u < _g) v (hv:v < _g),
   PB._w u v perm=true ↔
    _e (_a[u]'(Nat.lt_of_lt_of_le hu hb))
     (_a[v]'(Nat.lt_of_lt_of_le hv hb))) at hp
 have _bs : PB._Q r s0 ns1 s2 ≤ full.length := by
  rw [← hB]
  exact hf
 have _h2 : ∃ suf, full = PB._k P _e r 2 ++ suf := by
  obtain ⟨suf,heq,_⟩ :=
   PB._ab P _e r 2 (Fintype.card P) (by omega)
  exact ⟨suf,heq⟩
 have _j2:∀ u (hu:u < PB._Q r s0 ns1 s2)
   v (hv:v < PB._Q r s0 ns1 s2),
   PB._w u v perm=true ↔
    _e (full[u]'(Nat.lt_of_lt_of_le hu _bs))
     (full[v]'(Nat.lt_of_lt_of_le hv _bs)) := by
  intro u hu v hv
  have hu' : u < _g := by omega
  have hv' : v < _g := by omega
  have hequ:=hpre u (Nat.lt_of_lt_of_le hu' hb)
   (Nat.lt_of_lt_of_le hu _bs) hu'
  have heqv:=hpre v (Nat.lt_of_lt_of_le hv' hb)
   (Nat.lt_of_lt_of_le hv _bs) hv'
  rw [← hequ, ← heqv]
  exact hp.2.2.2 u hu' v hv'
 have htop:perm ∈ PB._aX
   (PB._Q r s0 ns1 s2)
   (PB._Q r s0 ns1 s2)
   (PB._aB r s0 ns1 s2
    (PB._Q r s0 ns1 s2)
    (PB._c full)) 0 := by
  apply PB._co P _e
   _hv _fi _ci _iJ r hr full rfl _h2 _bs perm
  ·exact hp.1.trans hB
  ·exact hp.2.1
  ·intro v hv
   exact Nat.lt_of_lt_of_le (hp.2.2.1 v hv) (Nat.le_of_eq hB)
  ·exact _j2
 have htop' : perm ∈ PB._aX _g _g req0 0 := by
  rw [hreq,hB]
  exact htop
 have ht:=(PB._dQ _g req0 perm).mp htop'
 refine ⟨hb, ?_, ?_,hp.1,hp.2.1,hp.2.2.1, ?_, ?_⟩
 ·rw [hreq]
  exact PB._gT r s0 ns1 s2 _g
   (PB._c full)
 ·intro v hv
  rw [FE._W,hreq]
  exact PB._fQ r s0 ns1 s2 _g
   (PB._c full) v hv
 ·intro u hu v hv hu' hv'
  simpa only [FE._bO] using
   hp.2.2.2 u hu' v hv'
 ·intro u _ v hv _d5
  rw [FE._W] at _d5
  rw [FE._bO]
  exact ht.2.2.2 u v hv _d5
theorem _fK (P:Type) [PartialOrder P] [Fintype P]
    (_cP:∀ w:P,({z:P | ¬ w ≤ z ∧ ¬ z ≤ w}:Set P).ncard≤6)
    (_cw :
      let cnt (_f7 : List (P × P)) :=
        Nat.card {σ : P ≃ Fin (Fintype.card P) //
          (∀ a b:P,a < b → σ a < σ b) ∧ ∀ c ∈ _f7, σ c.1 < σ c.2}
      ¬ (∃ x y u v:P,x ≠ y∧u ≠ v ∧
        ∀ p ∈ [(x,y),(y,x)], ∀ q ∈ [(u,v),(v,u)],
          cnt [p]+cnt [p,q] ≤ cnt []))
    (_dL:0 < PB._bl P [])
    (_e:P → P → Prop) (r ndepth u v:ℕ)
    (_b8:(PB._k P _e r ndepth).length≤16)
    (hu:u < (PB._k P _e r ndepth).length)
    (hv:v < (PB._k P _e r ndepth).length)
    (hnuv:¬ (PB._k P _e r ndepth)[u] ≤
      (PB._k P _e r ndepth)[v])
    (hnvu:¬ (PB._k P _e r ndepth)[v] ≤
      (PB._k P _e r ndepth)[u])
    (hheavy:2 * PB._bl P [] <
      3 * PB._bl P
        [((PB._k P _e r ndepth)[u],
          (PB._k P _e r ndepth)[v])]) :
    let _a := PB._k P _e r ndepth
    let nb := PB._c _a
    let no := PB._D _a
    let ni := PB._u _a
    let full := (Nat.shiftLeft 1 nb.length) - 1
    let _t := FC._a3 0 nb
    let dm := Nat.land (FC._b _t v)
      (Nat.xor full (FC._b _t u))
    let dp := Nat.land (FC._b no u)
      (Nat.xor full (FC._b no v))
    let slV := 6 - FC._b ni v
    ¬ (FC._y dm+FC._y dp+slV≤1 ∨
       (slV=0∧dm=0∧FC._G nb dp=true) ∨
       (slV = 0 ∧ dp = 0 ∧ FC._G nb dm = true)) := by
  classical
  let _a := PB._k P _e r ndepth
  let below := PB._c _a
  let outL := PB._D _a
  let full := Nat.shiftLeft 1 below.length - 1
  let lin (i : ℕ) :=
    Nat.xor (PB._b below i) (Nat.shiftLeft 1 i)
  let dm := Nat.land (lin v) (Nat.xor full (lin u))
  let dp := Nat.land (PB._b outL u)
    (Nat.xor full (PB._b outL v))
  let inc := PB._b (PB._u _a) v
  let Q := PB._bp P ndepth ∩ PB._aa P r
  have _ac:_a.Nodup :=
    PB._bc P _e r ndepth
  have hlt (i:ℕ) (hi:i < _a.length) :
      FC._b (FC._a3 0 below) i = lin i := by
    have hi' : i < below.length := by
      simpa [below,PB._m] using hi
    rw [FE._W,FE._dZ,
      PB._jv _ _ _ (by
        simpa [PB._dk] using hi')]
    rw [PB._fP below.length 0 i (by
      simpa [PB._dk] using hi')]
    simp [lin]
  have hsum (n : ℕ) : (∑ i ∈ Finset.range n, 2 ^ i) = 2 ^ n - 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,ih,pow_succ]
      have hp : 0 < 2 ^ n := pow_pos (by omega) n
      omega
  have _b9 (k : ℕ) : full.testBit k = decide (k < _a.length) := by
    have hs:=OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z35
      _a.length (fun _ => True) k
    have hf:(Finset.range _a.length).filter (fun _ => True) =
        Finset.range _a.length := by
      ext i
      simp
    rw [hf,hsum] at hs
    simpa [full,below,PB._m,
      Nat.shiftLeft_eq] using hs
  have hlin (i:ℕ) (hi:i < _a.length) (k:ℕ) :
      (lin i).testBit k =
        decide (∃ hk : k < _a.length, _a[k] < _a[i]) := by
    by_cases hk:k < _a.length
    · by_cases hki:k=i
      · subst k
        simp [lin,below,Nat.testBit_xor,Nat.shiftLeft_eq,
          Nat.testBit_two_pow,
          PB._L _a hi,hi]
      · have hne : _a[k] ≠ _a[i] := by
          intro heq
          apply hki
          exact (_ac.getElem_inj_iff).mp heq
        have hle:(_a[k] ≤ _a[i]) ↔ _a[k] < _a[i] :=
          ⟨fun h => lt_of_le_of_ne h hne,le_of_lt⟩
        simp [lin,below,Nat.testBit_xor,Nat.shiftLeft_eq,
          Nat.testBit_two_pow,
          PB._L _a hi,
          hk,hki,Ne.symm hki,hle]
    · have hki : k ≠ i := by
        intro h
        subst k
        exact hk hi
      simp [lin,below,Nat.testBit_xor,Nat.shiftLeft_eq,
        Nat.testBit_two_pow,
        PB._L _a hi,
        hk,hki,Ne.symm hki]
  have hdm (k:ℕ) :
      dm.testBit k=true ↔
        ∃ hk : k < _a.length, _a[k] < _a[v] ∧ ¬ _a[k] < _a[u] := by
    by_cases hk:k < _a.length
    · simp [dm,Nat.testBit_and,Nat.testBit_xor,hlin v hv,
        hlin u hu,_b9,hk]
    · simp [dm,Nat.testBit_and,Nat.testBit_xor,hlin v hv,
        hlin u hu,_b9,hk]
  have hdp (k:ℕ) :
      dp.testBit k=true ↔
        ∃ hk : k < _a.length, _a[u] < _a[k] ∧ ¬ _a[v] < _a[k] := by
    by_cases hk:k < _a.length
    · simp [dp,outL,Nat.testBit_and,Nat.testBit_xor,
        PB._aQ _a hu,
        PB._aQ _a hv,_b9,hk]
    · simp [dp,outL,Nat.testBit_and,Nat.testBit_xor,
        PB._aQ _a hu,
        PB._aQ _a hv,_b9,hk]
  have hd:=PB._aP _a _ac
    _b8 dm (fun a => a < _a[v] ∧ ¬ a < _a[u]) hdm
  have hp:=PB._aP _a _ac
    _b8 dp (fun a => _a[u] < a ∧ ¬ _a[v] < a) hdp
  let dmQ : Set P := {a | a ∈ Q ∧ a < _a[v] ∧ ¬ a < _a[u]}
  let dpQ : Set P := {a | a ∈ Q ∧ _a[u] < a ∧ ¬ _a[v] < a}
  have hdmset :
      ({a : P | a ∈ _a ∧ a < _a[v] ∧ ¬ a < _a[u]} : Set P) = dmQ := by
    ext a
    change (a ∈ _a∧a < _a[v] ∧ ¬ a < _a[u]) ↔
      (a ∈ Q∧a < _a[v] ∧ ¬ a < _a[u])
    rw [show a ∈ _a ↔ a ∈ Q from
      PB._aJ P _e r ndepth a]
  have hdpset :
      ({a : P | a ∈ _a ∧ _a[u] < a ∧ ¬ _a[v] < a} : Set P) = dpQ := by
    ext a
    change (a ∈ _a∧_a[u] < a ∧ ¬ _a[v] < a) ↔
      (a ∈ Q∧_a[u] < a ∧ ¬ _a[v] < a)
    rw [show a ∈ _a ↔ a ∈ Q from
      PB._aJ P _e r ndepth a]
  rw [hdmset] at hd
  rw [hdpset] at hp
  have hdmcard:PB._y dm=dmQ.ncard:=hd.1
  have hdmzero:dm=0 ↔ dmQ = ∅ := hd.2.1
  have hdmchain:PB._G below dm=true ↔
      ∀ a ∈ dmQ, ∀ b ∈ dmQ,a ≤ b∨b ≤ a:=hd.2.2
  have hdpcard:PB._y dp=dpQ.ncard:=hp.1
  have hdpzero:dp=0 ↔ dpQ = ∅ := hp.2.1
  have hdpchain:PB._G below dp=true ↔
      ∀ a ∈ dpQ, ∀ b ∈ dpQ,a ≤ b∨b ≤ a:=hp.2.2
  have hincset :
      ({z:P | z ∈ _a ∧ ¬ _a[v] ≤ z ∧ ¬ z ≤ _a[v]}:Set P) =
      {z : P | z ∈ Q ∧ ¬ _a[v] ≤ z ∧ ¬ z ≤ _a[v]} := by
    ext z
    change (z ∈ _a ∧ ¬ _a[v] ≤ z ∧ ¬ z ≤ _a[v]) ↔
      (z ∈ Q ∧ ¬ _a[v] ≤ z ∧ ¬ z ≤ _a[v])
    rw [show z ∈ _a ↔ z ∈ Q from
      PB._aJ P _e r ndepth z]
  have hinc:inc =
      ({z : P | z ∈ Q ∧ ¬ _a[v] ≤ z ∧ ¬ z ≤ _a[v]} : Set P).ncard := by
    have h:=PB._ax _a _ac hv
    rw [hincset] at h
    exact h
  have hQdown : ∀ w ∈ Q, ∀ z : P, z ≤ w → z ∈ Q := by
    intro w hw z hzw
    exact ⟨PB._fg P ndepth w hw.1 z hzw,
      PB._bJ P r w hw.2 z hzw⟩
  have huQ:_a[u] ∈ Q :=
    (PB._aJ P _e r ndepth _).mp (List.getElem_mem hu)
  have hvQ:_a[v] ∈ Q :=
    (PB._aJ P _e r ndepth _).mp (List.getElem_mem hv)
  have hdef:=_fI P _cP _cw _dL Q hQdown
    huQ hvQ hnuv hnvu hheavy
  have hresult :
      ¬ (PB._y dm+PB._y dp+(6 - inc)≤1 ∨
        (6 - inc=0∧dm=0∧PB._G below dp=true) ∨
        (6 - inc = 0 ∧ dp = 0 ∧ PB._G below dm = true)) := by
    rintro (hs | ⟨hs,hz,hc⟩ | ⟨hs,hz,hc⟩)
    · rw [hdmcard,hdpcard,hinc] at hs
      have h:=hdef.1
      change 2 ≤ dmQ.ncard+dpQ.ncard +
        (6 - ({z:P | z ∈ Q ∧ ¬ _a[v] ≤ z ∧ ¬ z ≤ _a[v]}:Set P).ncard) at h
      omega
    · apply hdef.2.1
      exact ⟨by simpa [hinc] using hs, hdmzero.mp hz, hdpchain.mp hc⟩
    · apply hdef.2.2
      exact ⟨by simpa [hinc] using hs, hdpzero.mp hz, hdmchain.mp hc⟩
  change ¬ (FC._y
      (Nat.land (FC._b (FC._a3 0 below) v)
        (Nat.xor full (FC._b (FC._a3 0 below) u))) +
    FC._y
      (Nat.land (FC._b outL u)
        (Nat.xor full (FC._b outL v))) +
    (6 - FC._b (PB._u _a) v)≤1 ∨
    ((6 - FC._b (PB._u _a) v)=0 ∧
      Nat.land (FC._b (FC._a3 0 below) v)
        (Nat.xor full (FC._b (FC._a3 0 below) u))=0 ∧
      FC._G below
        (Nat.land (FC._b outL u)
          (Nat.xor full (FC._b outL v)))=true) ∨
    ((6 - FC._b (PB._u _a) v)=0 ∧
      Nat.land (FC._b outL u)
        (Nat.xor full (FC._b outL v))=0 ∧
      FC._G below
        (Nat.land (FC._b (FC._a3 0 below) v)
          (Nat.xor full (FC._b (FC._a3 0 below) u)))=true))
  simpa only [hlt v hv,hlt u hu,FE._W,
    FE._aM,FE._cn] using hresult
theorem _gQ
    (lk r ndepth s0 s1 s2:ℕ) (nb no ni:List ℕ)
    (h3:(Nat.beq lk 3 &&
      (Nat.ble 4 (FC._b ni 0) ||
       Nat.ble 4 (FC._b ni 1)))=false)
    (h4:(Nat.beq lk 4 &&
      (Nat.ble 5 (FC._b ni 0) ||
       Nat.ble 5 (FC._b ni 1)))=false)
    (hvg:FC._bH
      ((Nat.shiftLeft 1 nb.length) - 1) nb.length nb
      (FC._a3 0 nb) no ni nb.length 0=false)
    (htopo:r ≤ ndepth →
      let _g := if Nat.beq r 0 then s0
        else if Nat.beq r 1 then s0+s1 else s0+s1+s2
      let req0 := FC._aB r s0 s1 s2 _g nb
      let fullReq := FC._ag true
        ((Nat.shiftLeft 1 nb.length) - 1) _g nb
        (FC._a3 0 nb) no ni _g 0 req0
      FC._dH _g 0 fullReq=true) :
    FC._dU lk r ndepth s0 s1 s2 nb no ni = false := by
  simp only [FC._dU,h3,h4,hvg,
    Bool.false_eq_true, ↓reduceIte]
  cases hb:Nat.ble r ndepth with
  | false => rfl
  | true =>
    have ht:=htopo (Nat.le_of_ble_eq_true hb)
    dsimp only at ht
    rw [ht]
    rfl
theorem _hK (P:Type) [PartialOrder P] [Fintype P]
  (_hJ:3 ≤ Fintype.card P)
  (_cP:∀ u:P,({z:P | ¬ u ≤ z ∧ ¬ z ≤ u}:Set P).ncard≤6)
  (_dz:¬ (∃ x y:P,x ≠ y∧(∀ k:P,x < k ↔ y < k) ∧
   ∀ p ∈ [(x,y),(y,x)], ∀ a b:P,a < p.1 → ¬ a < p.2 → b < p.1 → ¬ b < p.2 →
    b < a∨a=b∨a < b))
  (_cw :
   let cnt (_f7 : List (P × P)) :=
    Nat.card {σ : P ≃ Fin (Fintype.card P) //
     (∀ a b:P,a < b → σ a < σ b) ∧ ∀ c ∈ _f7, σ c.1 < σ c.2}
   ¬ (∃ x y u v:P,x ≠ y∧u ≠ v ∧
    ∀ p ∈ [(x,y),(y,x)], ∀ q ∈ [(u,v),(v,u)],
     cnt [p]+cnt [p,q] ≤ cnt []))
  (_e:P → P → Prop)
  (_dL:0 < PB._bl P [])
  (_b6:∀ x y:P,_e x y ↔ 2 * PB._bl P [] < 3 * PB._bl P [(x,y)])
  (_hv:∀ x:P, ¬ _e x x)
  (_fi:∀ x y:P,x ≠ y → _e x y∨_e y x)
  (_ci:∀ x y z:P,_e x y → _e y z → _e x z)
  (_iJ:∀ x y:P,x < y → _e x y)
  (lk r ndepth:ℕ) (hr:r≤2) (hnd1:1 ≤ ndepth)
  (hlk:PB._bo lk P)
  (_b8:(PB._k P _e r ndepth).length≤16) :
  let _a := PB._k P _e r ndepth
  let s0 := (PB._d P 0).ncard
  let ns1 := (PB._d P 1 ∩ PB._aa P r).ncard
  let ns2 := if ndepth ≤ 1 then 0 else (PB._d P 2 ∩ PB._aa P r).ncard
  FC._dU lk r ndepth s0 ns1 ns2
   (PB._c _a)
   (PB._D _a)
   (PB._u _a) = false := by
 classical
 dsimp only
 apply _gQ
 ·exact (_dJ P _e lk r ndepth hlk).1
 ·exact (_dJ P _e lk r ndepth hlk).2
 ·exact _fJ P _cP _dz _e r ndepth
 ·intro hr_le
  let _a := PB._k P _e r ndepth
  let s0 := (PB._d P 0).ncard
  let ns1 := (PB._d P 1 ∩ PB._aa P r).ncard
  let ns2 := if ndepth ≤ 1 then 0 else (PB._d P 2 ∩ PB._aa P r).ncard
  let _g := if Nat.beq r 0 then s0 else if Nat.beq r 1 then s0 + ns1 else s0 + ns1 + ns2
  let nb := PB._c _a
  let no := PB._D _a
  let ni := PB._u _a
  let full := (Nat.shiftLeft 1 nb.length) - 1
  let _t := FC._a3 0 nb
  let req0 := FC._aB r s0 ns1 ns2 _g nb
  let fullReq := FC._ag true full _g nb _t no ni _g 0 req0
  let perm := PB._e8 _a _e _g
  obtain ⟨_eq,hreq0_len,hreq0_lt,hp_len,hp_nodup,hp_mem,hp_iff,hp_req0⟩ :=
   _eP P _hJ _e _hv _fi _ci _iJ r ndepth hr hr_le
  obtain ⟨hfullReq_len,hfullReq_bit⟩ :=
   FE._db true full _g nb _t no ni req0 hreq0_len
  have hshift (n : ℕ) : Nat.shiftLeft 1 n = 2 ^ n := by
   change (1 <<< n)=2 ^ n
   simp only [Nat.shiftLeft_eq,one_mul]
  apply FE._fu _g fullReq perm hfullReq_len ?_ hp_len hp_nodup hp_mem ?_
  ·intro v hv
   by_contra hge
   have hpow : 2 ^ _g ≤ FC._b fullReq v := by
    simpa only [hshift] using Nat.le_of_not_lt hge
   have hne : FC._b fullReq v ≠ 0 := by
    have:=Nat.one_le_two_pow (n:=_g)
    omega
   let k := Nat.log2 (FC._b fullReq v)
   have hk_ge:_g ≤ k:=(Nat.le_log2 hne).mpr hpow
   have hk_bit:(FC._b fullReq v).testBit k=true:=Nat.testBit_log2 hne
   rcases (hfullReq_bit v hv k).mp hk_bit with hr0 | ⟨hk_lt,_⟩
   ·have hlt0 : FC._b req0 v < 2 ^ _g := by
     simpa only [hshift] using hreq0_lt v hv
    have hpow_le : 2 ^ _g ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk_ge
    have hf0:(FC._b req0 v).testBit k=false :=
     Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt0 hpow_le)
    rw [hf0] at hr0
    cases hr0
   ·omega
  ·intro i hi j hj _d5
   rcases (hfullReq_bit j hj i).mp _d5 with hr0 | ⟨_,hji_ne,hnb_false,hbad⟩
   ·exact hp_req0 i hi j hj hr0
   ·have hi_v:i < _a.length:=Nat.lt_of_lt_of_le hi _eq
    have hj_v:j < _a.length:=Nat.lt_of_lt_of_le hj _eq
    have hnodup_v:_a.Nodup:=PB._bc P _e r ndepth
    have hvej_ne:_a[j]'hj_v ≠ _a[i]'hi_v :=
     fun heq => hji_ne (hnodup_v.getElem_inj_iff.mp heq)
    have hnot_j_le_i : ¬ _a[j]'hj_v ≤ _a[i]'hi_v := by
     intro hle
     have htb:=PB._L _a hi_v j
     rw [← FE._W] at htb
     change (FC._b nb i).testBit j=_ at htb
     rw [hnb_false] at htb
     have hdec:decide (∃ hj' : j < _a.length,_a[j]'hj' ≤ _a[i]'hi_v)=true :=
      decide_eq_true ⟨hj_v,hle⟩
     rw [hdec] at htb
     cases htb
    rw [hp_iff i hi_v j hj_v hi hj]
    by_cases hij_le:_a[i]'hi_v ≤ _a[j]'hj_v
    ·exact _iJ _ _ (lt_of_le_of_ne hij_le (Ne.symm hvej_ne))
    ·rcases _fi _ _ (Ne.symm hvej_ne) with hp_ij | hp_ji
     ·exact hp_ij
     ·exfalso
      have hbad' :
        FC._y (Nat.land (FC._b _t i) (Nat.xor full (FC._b _t j))) +
         FC._y (Nat.land (FC._b no j) (Nat.xor full (FC._b no i))) +
         (6 - FC._b ni i)≤1 ∨
        ((6 - FC._b ni i)=0 ∧
         Nat.land (FC._b _t i) (Nat.xor full (FC._b _t j))=0 ∧
         FC._G nb (Nat.land (FC._b no j) (Nat.xor full (FC._b no i)))=true) ∨
        ((6 - FC._b ni i)=0 ∧
         Nat.land (FC._b no j) (Nat.xor full (FC._b no i))=0 ∧
         FC._G nb (Nat.land (FC._b _t i) (Nat.xor full (FC._b _t j))) = true) := by
       simpa using hbad
      exact _fK P _cP _cw _dL _e r ndepth j i _b8 hj_v hi_v
       hnot_j_le_i hij_le ((_b6 _ _).mp hp_ji) hbad'
def _s (st:PB._b7):FC._F :=
 {depth:=st.depth,s1:=st.s1,s2:=st.s2,prevM:=st.prevM,
  below:=st.below,outL:=st.outL,incL:=st.incL,
  rps:=st.rps,pds:=st.pds,trs:=st.trs,tds:=st.tds }
theorem _f6 (cfg : FC._V) : FC._a8 cfg = [(_s (PB._aS cfg.leafKind), FC._an cfg (_s (PB._aS cfg.leafKind)))] := by
 cases h:Nat.beq cfg.leafKind 0 <;>
  simp [FC._a8,PB._aS,
   _s,h]
theorem _hY (rem : Nat) (rps : List Nat) : FC._v rem rps = PB._v rem rps := by
 induction rps with
 | nil => rfl
 | cons a rps ih =>
   simp [FC._v,PB._v,ih]
private theorem _fL (m bit : Nat) (os : List Nat) : FC._by m bit os = PB._by m bit os := by
 induction os generalizing m with
 | nil => rfl
 | cons o os ih =>
   simp [FC._by,PB._by,ih]
private theorem _eB (pa bit mv im : Nat) (rps pds : List Nat) : FC._aH pa bit mv im rps pds = PB._aH pa bit mv im rps pds := by
 induction rps generalizing pds with
 | nil =>
   cases pds <;> rfl
 | cons rp rps ih =>
   cases pds with
   | nil => rfl
   | cons pd pds =>
     simp only [FC._aH,
      PB._aH,ih]
private theorem _dw (bit mv im a : Nat) (bs rps pds trs tds : List Nat) : FC._M bit mv im a bs rps pds trs tds = PB._M bit mv im a bs rps pds trs tds := by
 induction bs generalizing a rps pds trs tds with
 | nil => rfl
 | cons ba bs ih =>
   simp only [FC._M,
    PB._M,_eB,ih]
theorem _hg (n full r : Nat) (ms nb no rps pds trs tds : List Nat) : FC._Y n full r ms nb no rps pds trs tds = PB._Y n full r ms nb no rps pds trs tds := by
 induction ms generalizing r nb no rps pds trs tds with
 | nil => rfl
 | cons m ms ih =>
   simp only [FC._Y,PB._Y,
    _dw,_fL,ih]
theorem _hL (i : Nat) (cs : List Nat) (acc : Nat) : FC._z i cs acc = PB._z i cs acc := by
 induction cs generalizing i acc with
 | nil => rfl
 | cons a cs ih =>
   simp [FC._z,PB._z,ih]
private theorem _e6 (xs : List Nat) (hxs : xs.Pairwise (· < ·)) (_j : List Nat) (hm : _j ∈ PB._bM xs) : ∃ a b, _j = [a, b] ∧ a ∈ xs ∧ b ∈ xs ∧ a ≤ b := by
 induction xs with
 | nil =>
   simp [PB._bM] at hm
 | cons a as_ ih =>
   obtain ⟨ha_lt,has⟩:=List.pairwise_cons.mp hxs
   simp only [PB._bM,List.mem_append,List.mem_map] at hm
   rcases hm with ⟨b,hb,rfl⟩ | hm
   ·refine ⟨a,b,rfl,List.mem_cons_self ..,hb, ?_⟩
    rcases List.mem_cons.mp hb with rfl | hbas
    ·exact Nat.le_refl _
    ·exact Nat.le_of_lt (ha_lt b hbas)
   ·obtain ⟨x,y,rfl,hx,hy,hxy⟩:=ih has hm
    exact ⟨x,y,rfl,List.mem_cons_of_mem _ hx,
     List.mem_cons_of_mem _ hy,hxy⟩
private theorem _eQ (a : Nat) (xs : List Nat) (hxs : xs.Pairwise (· < ·)) (hale : ∀ y ∈ xs, a ≤ y) (_j : List Nat) (hm : _j ∈ PB._bj a xs) : ∃ b c, _j = [a, b, c] ∧ b ∈ xs ∧ c ∈ xs ∧ a ≤ b ∧ b ≤ c := by
 induction xs with
 | nil =>
   simp [PB._bj] at hm
 | cons b bs ih =>
   obtain ⟨hb_lt,hbs⟩:=List.pairwise_cons.mp hxs
   simp only [PB._bj,List.mem_append,List.mem_map] at hm
   rcases hm with ⟨c,hc,rfl⟩ | hm
   ·refine ⟨b,c,rfl,List.mem_cons_self ..,hc,
     hale b (List.mem_cons_self ..), ?_⟩
    rcases List.mem_cons.mp hc with rfl | hcbs
    ·exact Nat.le_refl _
    ·exact Nat.le_of_lt (hb_lt c hcbs)
   ·obtain ⟨x,y,rfl,hx,hy,hax,hxy⟩ :=
     ih hbs (fun y hy => hale y (List.mem_cons_of_mem _ hy)) hm
    exact ⟨x,y,rfl,List.mem_cons_of_mem _ hx,
     List.mem_cons_of_mem _ hy,hax,hxy⟩
private theorem _eR (xs : List Nat) (hxs : xs.Pairwise (· < ·)) (_j : List Nat) (hm : _j ∈ PB._bq xs) : ∃ a b c, _j = [a, b, c] ∧ a ∈ xs ∧ b ∈ xs ∧ c ∈ xs ∧ a ≤ b ∧ b ≤ c := by
 induction xs with
 | nil =>
   simp [PB._bq] at hm
 | cons a as_ ih =>
   obtain ⟨ha_lt,has⟩:=List.pairwise_cons.mp hxs
   simp only [PB._bq,List.mem_append] at hm
   rcases hm with hm | hm
   ·have hale : ∀ y ∈ a :: as_, a ≤ y := by
     intro y hy
     rcases List.mem_cons.mp hy with rfl | hyas
     ·exact Nat.le_refl _
     ·exact Nat.le_of_lt (ha_lt y hyas)
    obtain ⟨b,c,rfl,hb,hc,hab,hbc⟩ :=
     _eQ a (a :: as_) hxs hale _j hm
    exact ⟨a,b,c,rfl,List.mem_cons_self ..,hb,hc,hab,hbc⟩
   ·obtain ⟨x,y,z,rfl,hx,hy,hz,hxy,hyz⟩:=ih has hm
    exact ⟨x,y,z,rfl,List.mem_cons_of_mem _ hx,
     List.mem_cons_of_mem _ hy,List.mem_cons_of_mem _ hz,hxy,hyz⟩
private theorem _eC (xs:List Nat) (p q:Nat → Bool)
  (_j:List Nat)
  (hm:_j ∈ PB._bM
   (((PB._aj xs).filter p).filter q)) :
  ∃ a b,_j=[a,b] ∧
   a ∈ ((PB._aj xs).filter p).filter q ∧
   b ∈ ((PB._aj xs).filter p).filter q∧a ≤ b :=
 _e6 _ ((PB._cc xs).filter p |>.filter q)
  _j hm
private theorem _ei (xs:List Nat) (p q r:Nat → Bool)
  (_j:List Nat)
  (hm:_j ∈ PB._bq
   ((((PB._aj xs).filter p).filter q).filter r)) :
  ∃ a b c,_j=[a,b,c] ∧
   a ∈ (((PB._aj xs).filter p).filter q).filter r ∧
   b ∈ (((PB._aj xs).filter p).filter q).filter r ∧
   c ∈ (((PB._aj xs).filter p).filter q).filter r ∧
   a ≤ b∧b ≤ c :=
 _eR _
  (((PB._cc xs).filter p).filter q |>.filter r)
  _j hm
private theorem _a0
    (cfg:FC._V) (st:PB._b7) (m:Nat)
    (hm:m ∈ (PB._aj (st.below ++ st.pds ++ st.tds)).filter (fun m =>
      let n := st.below.length
      let full := (Nat.shiftLeft 1 n) - 1
      let _bb := if Nat.beq cfg.rB 0 then cfg.s0 else if Nat.beq cfg.rB 1 then cfg.s0 + st.s1 else cfg.s0 + st.s1 + st.s2
      let brM := if Nat.ble (cfg.rB + 1) st.depth then (Nat.shiftLeft 1 _bb) - 1 else 0
      let _O := PB._z 0 st.incL 0
      Nat.beq (Nat.land m _O) _O &&
      !Nat.beq (Nat.land m st.prevM) 0 &&
      (Nat.beq brM 0 || !Nat.beq (Nat.land m brM) brM) &&
      Nat.ble (PB._y (Nat.xor full m)) 6 &&
      st.trs.all (fun t => !Nat.beq (Nat.land m t) 0))) :
    m ∈ (_s st).below ++ (_s st).pds ++ (_s st).tds ∧
    Nat.land m (_s st).prevM ≠ 0 ∧
    Nat.land m (FC._z 0 (_s st).incL 0) =
      FC._z 0 (_s st).incL 0 ∧
    (let _bb := if Nat.beq cfg.rB 0 then cfg.s0 else if Nat.beq cfg.rB 1 then cfg.s0 + (_s st).s1 else cfg.s0 + (_s st).s1 + (_s st).s2
     let brM := if Nat.ble (cfg.rB + 1) (_s st).depth then (Nat.shiftLeft 1 _bb) - 1 else 0
     brM=0∨Nat.land m brM ≠ brM) ∧
    FC._y (Nat.xor ((Nat.shiftLeft 1 (_s st).below.length) - 1) m)≤6 ∧
    (∀ t ∈ (_s st).trs, Nat.land m t ≠ 0) := by
  obtain ⟨hmsrc,hpred⟩:=List.mem_filter.mp hm
  have hsrc:m ∈ st.below ++ st.pds ++ st.tds :=
    (PB._fV m _).mp hmsrc
  dsimp only [_s]
  simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    Nat.beq_eq,Nat.ble_eq,List.all_eq_true] at hpred
  rcases hpred with ⟨⟨⟨⟨hforced,hprev0⟩,hbr0⟩,hpop0⟩,htrs0⟩
  refine ⟨hsrc, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hb:Nat.beq (Nat.land m st.prevM) 0=true:=Nat.beq_eq.mpr h0
    rw [hb] at hprev0
    cases hprev0
  · simpa [_hL] using hforced
  · simp only [Nat.beq_eq,Nat.ble_eq]
    rcases hbr0 with hbrz | hbrnz
    · exact Or.inl hbrz
    · right
      intro heq
      have hb:Nat.beq (Nat.land m _) _=true:=Nat.beq_eq.mpr heq
      rw [hb] at hbrnz
      cases hbrnz
  · simpa [FE._aM] using hpop0
  · intro t ht h0
    have hbt:=htrs0 t ht
    have hb:Nat.beq (Nat.land m t) 0=true:=Nat.beq_eq.mpr h0
    rw [hb] at hbt
    cases hbt
theorem _cZ (cfg : FC._V) (st : PB._b7) (_j : List Nat) (_bm : _j ∈ PB._b2 none cfg.rB cfg.s0 st) (hfull3 : _j.length = 3 → Nat.lor (Nat.lor (PB._b _j 0) (PB._b _j 1)) (PB._b _j 2) = (Nat.shiftLeft 1 st.below.length) - 1) : 1 ≤ _j.length ∧ _j ∈ FC._an cfg (_s st) := by
  unfold PB._b2 at _bm
  dsimp only at _bm
  simp only [PB._b1,List.mem_append,List.mem_map] at _bm
  rcases _bm with (⟨a,ha,rfl⟩ | hmem2) | hmem3
  · obtain ⟨hsrc,_eU,hforced,hbr,hpop,htrs⟩ :=
      _a0 cfg st a ha
    exact ⟨by simp, FE._hD cfg (_s st) a
      hsrc _eU hforced hbr hpop htrs⟩
  · obtain ⟨a,b,rfl,ha2,hb2,hab⟩ :=
      _eC _ _ _ _j hmem2
    obtain ⟨ha1,hpopa⟩:=List.mem_filter.mp ha2
    obtain ⟨hb1,hpopb⟩:=List.mem_filter.mp hb2
    simp only [Nat.ble_eq] at hpopa hpopb
    obtain ⟨hsrc_a,hprev_a,hforced_a,hbr_a,_,htrs_a⟩ :=
      _a0 cfg st a ha1
    obtain ⟨hsrc_b,hprev_b,hforced_b,hbr_b,_,htrs_b⟩ :=
      _a0 cfg st b hb1
    refine ⟨by simp, FE._hE cfg (_s st) a b hab
      hsrc_a hsrc_b hprev_a hprev_b hforced_a hforced_b hbr_a hbr_b ?_ ?_ htrs_a htrs_b⟩
    · simpa [_s,FE._aM] using hpopa
    · simpa [_s,FE._aM] using hpopb
  · obtain ⟨a,b,c,rfl,ha3,hb3,hc3,hab,hbc⟩ :=
      _ei _ _ _ _ _j hmem3
    obtain ⟨ha2,hpopa⟩:=List.mem_filter.mp ha3
    obtain ⟨hb2,hpopb⟩:=List.mem_filter.mp hb3
    obtain ⟨hc2,hpopc⟩:=List.mem_filter.mp hc3
    obtain ⟨ha1,_⟩:=List.mem_filter.mp ha2
    obtain ⟨hb1,_⟩:=List.mem_filter.mp hb2
    obtain ⟨hc1,_⟩:=List.mem_filter.mp hc2
    simp only [Nat.ble_eq] at hpopa hpopb hpopc
    obtain ⟨hsrc_a,hprev_a,hforced_a,hbr_a,_,htrs_a⟩ :=
      _a0 cfg st a ha1
    obtain ⟨hsrc_b,hprev_b,hforced_b,hbr_b,_,htrs_b⟩ :=
      _a0 cfg st b hb1
    obtain ⟨hsrc_c,hprev_c,hforced_c,hbr_c,_,htrs_c⟩ :=
      _a0 cfg st c hc1
    have _b9:Nat.lor (Nat.lor a b) c =
        (Nat.shiftLeft 1 (_s st).below.length) - 1 := by
      simpa [_s,PB._b] using hfull3 rfl
    refine ⟨by simp, FE._hF cfg (_s st) a b c hab hbc _b9
      hsrc_a hsrc_b hsrc_c hprev_a hprev_b hprev_c hforced_a hforced_b hforced_c
      hbr_a hbr_b hbr_c ?_ ?_ ?_ htrs_a htrs_b htrs_c⟩
    · simpa [_s,FE._aM] using hpopa
    · simpa [_s,FE._aM] using hpopb
    · simpa [_s,FE._aM] using hpopc
theorem _cg (P:Type) [PartialOrder P] [Fintype P]
  (_e:P → P → Prop)
  (_hv:∀ x:P, ¬ _e x x)
  (_fi:∀ x y:P,x ≠ y → _e x y∨_e y x)
  (_ci:∀ x y z:P,_e x y → _e y z → _e x z)
  (r u:ℕ) (hr1:1 ≤ r) (hr2:r≤2) (hru:r ≤ u)
  (hs0:(PB._d P 0).ncard=2)
  (_cI:(PB._f P _e (r - 1)).length≤16) :
  let s0 := (PB._d P 0).ncard
  let ns1 := (PB._d P 1 ∩ PB._aa P r).ncard
  let _Z := if Nat.beq r 0 then 0 else if Nat.beq r 1 then s0 else s0 + ns1
  let nb := PB._c (PB._k P _e r u)
  FC._ae _Z nb =
   FC._ca u
    (PB._c (PB._f P _e (r - 1))) := by
 classical
 have hb0 : PB._bp P 0 = PB._d P 0 := by
  ext x
  change (∃ q≤0,x ∈ PB._d P q) ↔
   x ∈ PB._d P 0
  constructor
  ·rintro ⟨q,hq,hx⟩
   have : q = 0 := by omega
   simpa [this] using hx
  ·intro hx
   exact ⟨0,le_refl 0,hx⟩
 have hcnt :
   (if Nat.beq r 0 then 0 else if Nat.beq r 1 then
    (PB._d P 0).ncard
   else
    (PB._d P 0).ncard +
     (PB._d P 1 ∩ PB._aa P r).ncard) =
    (PB._bp P (r - 1)).ncard := by
  have hr : r = 1 ∨ r = 2 := by omega
  rcases hr with hr | hr
  ·subst r
   simp [hb0]
  ·subst r
   have hinter :
     PB._d P 1 ∩ PB._aa P 2 =
      PB._d P 1 ∩ PB._aa P 1 := by
    ext x
    constructor
    ·rintro ⟨hx,_⟩
     exact ⟨hx,PB._bn P 1 ⟨1,le_refl 1,hx⟩⟩
    ·rintro ⟨hx,_⟩
     exact ⟨hx, PB._bn P 2 ⟨1, by omega, hx⟩⟩
   have hb:=(PB._ck P _e 1
    (by omega) (by omega)).1
   simpa [PB._Q,hinter] using hb
 have _h2:∃ suf,
   PB._k P _e r u =
    PB._k P _e r (r - 1) ++ suf := by
  obtain ⟨suf,heq,_⟩ :=
   PB._ab P _e r (r - 1) u (by omega)
  exact ⟨suf,heq⟩
 have hkeep:=PB._dN P _e r u hr1 _h2
  (PB._gA P _e r (r - 1) (by omega))
 have _iD := PB._d6 P (by
  intro _a S inst hdown
  exact ⟨_,PB._fj _a S hdown⟩)
  _e _hv _fi _ci r u hr1
 have hext:=PB._cE P _e r u
  hkeep _iD
 change FC._ae
  (if Nat.beq r 0 then 0 else if Nat.beq r 1 then
   (PB._d P 0).ncard
  else (PB._d P 0).ncard +
   (PB._d P 1 ∩ PB._aa P r).ncard)
  (PB._c (PB._k P _e r u)) =
   FC._ca u
    (PB._c
     (PB._f P _e (r - 1)))
 rw [FE._hT,
  _cH P _e (r - 1) u _cI,hcnt,hext]
theorem _fM (P:Type) [PartialOrder P] [Fintype P]
  (_hJ:3 ≤ Fintype.card P)
  (_e:P → P → Prop)
  (_hv:∀ x:P, ¬ _e x x)
  (_fi:∀ x y:P,x ≠ y → _e x y∨_e y x)
  (_ci:∀ x y z:P,_e x y → _e y z → _e x z)
  (r:ℕ) (hr1:1 ≤ r) (hr2:r≤2)
  (hs0:(PB._d P 0).ncard=2)
  (_cI:(PB._f P _e (r - 1)).length≤16) :
  let s0 := (PB._d P 0).ncard
  let ns1 := (PB._d P 1 ∩ PB._aa P r).ncard
  let _Z := if Nat.beq r 0 then 0 else if Nat.beq r 1 then s0 else s0 + ns1
  FC._ae _Z
    (PB._c (PB._f P _e r)) =
   PB._c (PB._f P _e (r - 1)) := by
 have h:=_cg P _e _hv _fi _ci r
  (Fintype.card P) hr1 hr2 (by omega) hs0 _cI
 rw [_cH P _e (r - 1) (Fintype.card P) _cI] at h
 simpa [PB._f] using h
open PB in private theorem _fx (P : Type) [PartialOrder P] [Fintype P] (lk : ℕ) (hlk : _bo lk P) : 1 ≤ (_d P 0).ncard := by
 have hM0 : (_d P 0).ncard = 3 ∨ (_d P 0).ncard = 2 := by
  rw [_bh]
  unfold _bo at hlk
  split_ifs at hlk <;> first
   | exact Or.inl hlk
   | exact Or.inr hlk.1
 omega
set_option maxHeartbeats 1600000 in
open PB in
theorem _fN (P:Type) [PartialOrder P] [Fintype P]
    (_cT:¬ ∃ L:Set P,L.Nonempty∧(∃ y,y ∉ L) ∧ ∀ x ∈ L, ∀ y ∉ L,x < y)
    (_dh:∃ s:Finset P,(s:Set P).Pairwise (fun a b => ¬ a ≤ b)∧s.card=3 ∧
      ∀ t:Finset P,(t:Set P).Pairwise (fun a b => ¬ a ≤ b) → t.card≤3)
    (_cP:∀ x:P,({y:P | ¬ x ≤ y ∧ ¬ y ≤ x}:Set P).ncard≤6)
    (_d2:¬ (∃ x y:P,x ≠ y∧(∀ k:P,k < x ↔ k < y) ∧
      ∀ p ∈ [(x,y),(y,x)], ∀ a b:P,p.1 < a → ¬ p.2 < a → p.1 < b → ¬ p.2 < b →
        a < b∨a=b∨b < a))
    (_dz:¬ (∃ x y:P,x ≠ y∧(∀ k:P,x < k ↔ y < k) ∧
      ∀ p ∈ [(x,y),(y,x)], ∀ a b:P,a < p.1 → ¬ a < p.2 → b < p.1 → ¬ b < p.2 →
        b < a∨a=b∨a < b))
    (_cw :
      let cnt (_f7 : List (P × P)) :=
        Nat.card {σ : P ≃ Fin (Fintype.card P) //
          (∀ a b:P,a < b → σ a < σ b) ∧ ∀ c ∈ _f7, σ c.1 < σ c.2}
      ¬ (∃ x y u v:P,x ≠ y∧u ≠ v ∧
        ∀ p ∈ [(x,y),(y,x)], ∀ q ∈ [(u,v),(v,u)],
          cnt [p]+cnt [p,q] ≤ cnt []))
    (_i1 :
      let ext : Finset (P ≃ Fin (Fintype.card P)) := by
        classical
        exact Finset.univ.filter (fun rank => StrictMono rank)
      ¬ (∃ x y:P,x ≠ y ∧
        1 / 3≤((ext.filter (fun r => r x < r y)).card:ℚ) / ext.card ∧
        ((ext.filter (fun r => r x < r y)).card:ℚ) / ext.card≤2 / 3))
    (lk r:ℕ) (hr:r≤2) (hlk:PB._bo lk P)
    (_e:P → P → Prop)
    (_b6:∀ x y:P,_e x y ↔ 2 * PB._bl P [] < 3 * PB._bl P [(x,y)])
    (_b8:(PB._f P _e r).length≤16)
    (_eq:PB._Q r (PB._d P 0).ncard
      (PB._d P 1 ∩ PB._aa P r).ncard
      (PB._d P 2 ∩ PB._aa P r).ncard ≤
      (PB._f P _e r).length)
    (_iz:∀ i (hi:i < (PB._f P _e r).length),
      (PB._f P _e r)[i] ∈ PB._bp P r ↔
        i < PB._Q r (PB._d P 0).ncard
          (PB._d P 1 ∩ PB._aa P r).ncard
          (PB._d P 2 ∩ PB._aa P r).ncard)
    (rps pds trs tds:List ℕ)
    (_ce:PB._J
      (PB._c (PB._f P _e r)) rps pds trs tds
      (fun i j => ∃ (hi:i < (PB._f P _e r).length)
        (hj:j < (PB._f P _e r).length),
        ¬ (PB._f P _e r)[i]≤(PB._f P _e r)[j] ∧
        ¬ (PB._f P _e r)[j]≤(PB._f P _e r)[i])) :
    let _a := PB._f P _e r
    let s0 := (PB._d P 0).ncard
    let s1 := (PB._d P 1 ∩ PB._aa P r).ncard
    let s2 := (PB._d P 2 ∩ PB._aa P r).ncard
    ∃ gpsFast,
      FC._as lk r s0 s1 s2
        (PB._c _a) (PB._D _a)
        (PB._u _a) trs=some gpsFast ∧
      ∀ c,FC._aI r s0 s1 s2
        (PB._c _a) (PB._D _a)
        (PB._u _a) pds tds gpsFast c ≠ some true := by
  classical
  let _a := _f P _e r
  let s0 := (_d P 0).ncard
  let s1 := (_d P 1 ∩ _aa P r).ncard
  let s2 := (_d P 2 ∩ _aa P r).ncard
  let _g := _Q r s0 s1 s2
  let perm := _e8 _a _e _g
  let E := _bl P []
  let C1 : ℕ → ℕ → ℕ := fun u v =>
    if hu:u < _a.length then
      if hv:v < _a.length then _bl P [(_a[u],_a[v])] else 0
    else 0
  let _a2 : Finset ℕ :=
    ((0 :: _au (_c _a) pds tds).toFinset).filter
      (fun M => Nat.land M ((Nat.shiftLeft 1 _g) - 1) =
        (Nat.shiftLeft 1 _g) - 1)
  obtain ⟨_dL,hirr0,htot0,htrans0,hmono0⟩ :=
    _fR P _cw _i1
  have _hv : ∀ x : P, ¬ _e x x := by
    intro x hx
    exact hirr0 x ((_b6 x x).mp hx)
  have _fi : ∀ x y : P, x ≠ y → _e x y ∨ _e y x := by
    intro x y hxy
    rcases htot0 x y hxy with h | h
    · exact Or.inl ((_b6 x y).mpr h)
    · exact Or.inr ((_b6 y x).mpr h)
  have _ci : ∀ x y z : P, _e x y → _e y z → _e x z := by
    intro x y z hxy hyz
    exact (_b6 x z).mpr
      (htrans0 x y z ((_b6 x y).mp hxy) ((_b6 y z).mp hyz))
  have _iJ : ∀ x y : P, x < y → _e x y := by
    intro x y hxy
    exact (_b6 x y).mpr (hmono0 x y hxy)
  obtain ⟨s3,hs3,_ja,_cF⟩:=_dh
  have _gf : 3 ≤ Fintype.card P := by
    have h:=Finset.card_le_univ s3
    simpa [_ja] using h
  have hs0:1 ≤ s0:=_fx P lk hlk
  have _ac:_a.Nodup:=_a7 P _e r
  have _bs:_g ≤ _a.length:=_eq
  have hbmem:∀ i (hi:i < _g),
      _a[i]'(Nat.lt_of_lt_of_le hi _bs) ∈ _bp P r := by
    intro i hi
    exact (_iz i (Nat.lt_of_lt_of_le hi _bs)).2 hi
  obtain ⟨suf0,_ln,_⟩ :=
    _ab P _e r 0 (Fintype.card P) (Nat.zero_le _)
  have hpref0' : ∃ suf, _a = _U _e (_d P 0) ++ suf := by
    refine ⟨suf0, ?_⟩
    simpa [_a,_f,_k,_T] using _ln
  obtain ⟨suf2,_lo,_⟩ :=
    _ab P _e r 2 (Fintype.card P) (by omega)
  have hpref2' : ∃ suf, _a = _k P _e r 2 ++ suf := by
    exact ⟨suf2,_lo⟩
  obtain ⟨hplen,_jb,_kR,_kS⟩ :=
    _gU _a _e _g _ac _bs _hv _fi _ci
  have htopo :
      perm ∈ _aX _g _g (_aB r s0 s1 s2 _g (_c _a)) 0 := by
    exact _co P _e _hv _fi _ci _iJ
      r hr _a rfl hpref2' _bs perm hplen _jb _kR _kS
  have hdef :
      let n := (_c _a).length
      let full := (Nat.shiftLeft 1 n) - 1
      let _t := (_n n 0).map fun i =>
        Nat.xor (_b (_c _a) i) (Nat.shiftLeft 1 i)
      _aY full (_c _a) _t (_D _a) perm = true := by
    exact _cQ P
      (fun vs hn hl m q hb => _aP vs hn hl m q hb)
      _cw _e _dL _b6 _iJ _hv _ci r _g _b8 _bs hbmem
      perm _jb _kR _kS
  have hm0 :
      (Nat.beq lk 3 || Nat.beq lk 4 || Nat.beq lk 5)=true →
      _ej lk (_b (_u _a) 0) (_b (_u _a) 1) = true := by
    intro hm
    exact _ib P lk r _e hlk hpref0' hm
  have hvg1:=_ic P _d2 _e r _g _bs hbmem
  have hvg2:=_id P _cP _dz _e r
  have hind:=_ie P _cT _e r _g _b8 _bs hbmem
  have htr:=_iA P _cw _e r _g _bs hbmem rps pds trs tds _ce
  obtain ⟨gps,hlocal,_bm⟩ :=
    _ff lk r s0 s1 s2
      (_c _a) (_D _a) (_u _a) trs perm
      hm0 hvg1 hvg2 hind htr htopo hdef
  obtain ⟨gpsFast,hlocalFast,hmemFast⟩ :=
    FE._d8 lk r s0 s1 s2
      (_c _a) (_D _a) (_u _a) trs gps perm
      hlocal _bm
  have herase:=_eH _a _ac _cF rps pds trs tds _ce
  obtain ⟨hW0,hpred,hWD⟩ :=
    _eu _a _ac pds tds herase
  obtain ⟨α,hE,hC⟩ :=
    _ee P _cF _e r _g _bs _iz rps pds trs tds _ce
  have hidx_ne:∀ u (hu:u < _a.length) v (hv:v < _a.length),
      u ≠ v → _a[u] ≠ _a[v] := by
    intro u hu v hv huv heq
    exact huv (_ac.getElem_inj_iff.mp heq)
  obtain ⟨den,num,split⟩ :=
    OMA.R_wp_1_3_2_3_conjecture_R1.comparison_counts P
  have hCsum:∀ u < _a.length, ∀ v < _a.length,u ≠ v →
      C1 u v + C1 v u = E := by
    intro u hu v hv huv
    have hne:=hidx_ne u hu v hv huv
    have hh:=split.1 [] _a[u] _a[v] hne
    simpa only [C1,E,dif_pos hu,dif_pos hv,List.nil_append,_bl] using hh
  have hheavy:∀ u v,_w u v perm=true →
      (_b (_c _a) v).testBit u=false →
      2 * E < 3 * C1 u v := by
    intro u v huv _d5
    obtain ⟨hu,hv,_⟩:=_c2 u v perm _jb huv
    have hu' := _kR u hu
    have hv' := _kR v hv
    have hprec:=(_kS u hu' v hv').mp huv
    have hh:=(_b6 _ _).mp hprec
    simpa [E,C1,Nat.lt_of_lt_of_le hu' _bs,Nat.lt_of_lt_of_le hv' _bs] using hh
  have hnobal:∀ x < _g, ∀ y,_g ≤ y → y < _a.length →
      (_b (_c _a) y).testBit x=false →
      (_b (_c _a) x).testBit y=false →
      2 * E < 3 * C1 x y ∨ 2 * E < 3 * C1 y x := by
    intro x hx y hy hylen hxy hyx
    have hxlen:x < _a.length:=Nat.lt_of_lt_of_le hx _bs
    have hne : x ≠ y := by omega
    rcases _fi _a[x] _a[y] (hidx_ne x hxlen y hylen hne) with h | h
    · left
      simpa [E,C1,hxlen,hylen] using (_b6 _ _).mp h
    · right
      simpa [E,C1,hxlen,hylen] using (_b6 _ _).mp h
  refine ⟨gpsFast,hlocalFast, ?_⟩
  intro c
  rw [FE._e4 r s0 s1 s2
    (_c _a) (_D _a) (_u _a) pds tds gpsFast c
    hs0 (by simpa [_fh, _m] using hpred)]
  apply _ep r s0 s1 s2
    (_c _a) (_D _a) (_u _a) pds tds gpsFast c
    (_fa _a) (_fb _a) E C1 _a2 α perm
  · simp [_fh,_m]
  · simpa [_m,_g] using _bs
  · simpa [_m] using hpred
  · exact hW0
  · simpa [_m] using hWD
  · intro u hu v hv huv
    have hu' : u < _a.length := by simpa [_m] using hu
    have hv' : v < _a.length := by simpa [_m] using hv
    exact (_es _a _ac rps pds trs tds _ce u v hu' hv' huv).1
  · intro u hu v hv huv D hD
    have hu' : u < _a.length := by simpa [_m] using hu
    have hv' : v < _a.length := by simpa [_m] using hv
    simpa [_m] using
      (_es _a _ac rps pds trs tds _ce u v hu' hv' huv).2 D hD
  · exact _dL
  · intro M hM
    simpa [_a2,_g] using hM
  · exact hE
  · intro u hu v hv huv huvB
    have hu' : u < _a.length := by simpa [_m] using hu
    have hv' : v < _a.length := by simpa [_m] using hv
    have hh:_bl P [(_a[u],_a[v])] =
        ∑ M ∈ _a2, α M * _fb _a u v M :=
      hC u hu' v hv' huv huvB
    simpa only [C1,dif_pos hu',dif_pos hv'] using hh
  · intro u hu v hv huv
    exact hCsum u (by simpa [_m] using hu)
      v (by simpa [_m] using hv) huv
  · exact hmemFast
  · exact _jb
  · simpa [_g] using _kR
  · simpa using hheavy
  · simpa [_g,_m] using hnobal
  · intro u hu v hv huvB hnuv hnvu hheavy'
    have hu' : u < _a.length := by simpa [_m] using hu
    have hv' : v < _a.length := by simpa [_m] using hv
    have hh : 2 * _bl P [] < 3 * _bl P [(_a[u], _a[v])] := by
      simpa [E,C1,hu',hv'] using hheavy'
    simpa [_a,_g] using
      _c4 P
        (fun vs hn hl m q hb => _aP vs hn hl m q hb)
        _cP _cw _dL _e r _g u v _b8 _bs _iz hu' hv' hnuv hnvu hh
theorem _eD (cfg : FC._V) (st _K : PB._b7) (_j : List Nat) (hd : PB._dP cfg.leafKind cfg.rB cfg.s0 false [] none st _j = some _K) (_b8 : _K.below.length ≤ 16) (hdepth14 : _K.depth ≤ 14) (_h2 : cfg.hasPrev = true → cfg.rB ≤ _K.depth → FC._cA (FC._aU (FC._ae (if Nat.beq cfg.rB 0 then 0 else if Nat.beq cfg.rB 1 then cfg.s0 else cfg.s0 + _K.s1) _K.below)) (FC._cR cfg.prevPrefsBSTs _K.depth) = true) (hmono_dead : FC._dU cfg.leafKind cfg.rB _K.depth cfg.s0 _K.s1 _K.s2 _K.below _K.outL _K.incL = false) : FE._aZ cfg (_s st) _j = some (_s _K) := by
  classical
  unfold PB._dP at hd
  simp only [Bool.false_and,Bool.false_eq_true,if_false] at hd
  split at hd
  · contradiction
  · rename_i hm
    split at hd
    · contradiction
    · rename_i hl
      split at hd
      · contradiction
      · rename_i ni0 hi
        let full := (Nat.shiftLeft 1 st.below.length) - 1
        let _ji :=
          if Nat.beq _j.length 1 then false
          else if Nat.beq _j.length 2 then
            PB._v
              (Nat.xor full
                (Nat.lor (PB._b _j 0)
                  (PB._b _j 1))) st.rps
          else
            !Nat.beq
              (Nat.lor
                (Nat.lor (PB._b _j 0)
                  (PB._b _j 1))
                (PB._b _j 2)) full ||
            PB._v
              (Nat.xor full
                (Nat.lor (PB._b _j 0)
                  (PB._b _j 1))) st.rps ||
            PB._v
              (Nat.xor full
                (Nat.lor (PB._b _j 0)
                  (PB._b _j 2))) st.rps ||
            PB._v
              (Nat.xor full
                (Nat.lor (PB._b _j 1)
                  (PB._b _j 2))) st.rps
        change (if _ji=true then none else _)=some _K at hd
        by_cases hw:_ji=true
        · rw [if_pos hw] at hd
          cases hd
        · rw [if_neg hw] at hd
          have _bm : _j ∈ PB._b2 none cfg.rB cfg.s0 st := by
            apply (PB._dE _j _).mp
            cases h:PB._bI _j
                (PB._b2 none cfg.rB cfg.s0 st) with
            | false => simp [h] at hm
            | true => rfl
          have hltrue :
              PB._bL cfg.rB st.depth cfg.leafKind _j = true := by
            cases h:PB._bL cfg.rB st.depth cfg.leafKind _j with
            | false => simp [h] at hl
            | true => rfl
          have hfull3:_j.length=3 →
              Nat.lor
                (Nat.lor (PB._b _j 0)
                  (PB._b _j 1))
                (PB._b _j 2) =
                  (Nat.shiftLeft 1 st.below.length) - 1 := by
            intro h3
            have hb:Nat.beq
                (Nat.lor
                  (Nat.lor (PB._b _j 0)
                    (PB._b _j 1))
                  (PB._b _j 2)) full = true := by
              cases h:Nat.beq
                  (Nat.lor
                    (Nat.lor (PB._b _j 0)
                      (PB._b _j 1))
                    (PB._b _j 2)) full with
              | false =>
                have hwtrue : _ji = true := by
                  dsimp only [_ji]
                  rw [h3,h]
                  rfl
                exact False.elim (hw hwtrue)
              | true => rfl
            exact Nat.eq_of_beq_eq_true hb
          have hfastmem :
              _j ∈ FC._an cfg (_s st) :=
            (_cZ cfg st _j _bm hfull3).2
          rcases hadd:PB._Y
              st.below.length ((Nat.shiftLeft 1 st.below.length) - 1) 0 _j
              st.below st.outL st.rps st.pds st.trs st.tds with
            ⟨nb,no,nrps,npds,ntrs,ntds⟩
          rw [hadd] at hd
          try dsimp only at hd
          let ni := ni0 ++ _j.map
            (fun m => PB._y (Nat.xor full m)+(_j.length - 1))
          let badL :=
            if Nat.beq cfg.s0 2 then
              Nat.ble
                (PB._y
                  (Nat.xor (PB._b no 0)
                    (Nat.land (PB._b no 0)
                      (PB._b no 1))) +
                  (6 - PB._b ni 1)) 1
            else
              Nat.ble
                (PB._y
                  (Nat.xor (PB._b no 0)
                    (Nat.land (PB._b no 0)
                      (PB._b no 1))) +
                  (6 - PB._b ni 1)) 1 ||
              Nat.ble
                (PB._y
                  (Nat.xor (PB._b no 0)
                    (Nat.land (PB._b no 0)
                      (PB._b no 2))) +
                  (6 - PB._b ni 2)) 1 ||
              Nat.ble
                (PB._y
                  (Nat.xor (PB._b no 1)
                    (Nat.land (PB._b no 1)
                      (PB._b no 2))) +
                  (6 - PB._b ni 2)) 1
          change (if badL=true then none else _)=some _K at hd
          by_cases hL:badL=true
          · rw [if_pos hL] at hd
            cases hd
          · rw [if_neg hL] at hd
            have heq:=Option.some.inj hd
            subst _K
            have hpguard :
                (cfg.hasPrev && Nat.ble cfg.rB (st.depth+1) &&
                  !FC._cA
                    (FC._aU
                      (FC._ae
                        (if Nat.beq cfg.rB 0 then 0
                         else if Nat.beq cfg.rB 1 then cfg.s0
                         else cfg.s0 +
                           (if Nat.beq st.depth 0 then _j.length else st.s1))
                        nb))
                    (FC._cR cfg.prevPrefsBSTs (st.depth + 1))) = false := by
              cases hc:cfg.hasPrev with
              | false => rfl
              | true =>
                cases hb:Nat.ble cfg.rB (st.depth+1) with
                | false => rfl
                | true =>
                  have hp:FC._cA
                      (FC._aU
                        (FC._ae
                          (if Nat.beq cfg.rB 0 then 0
                           else if Nat.beq cfg.rB 1 then cfg.s0
                           else cfg.s0 +
                             (if Nat.beq st.depth 0 then _j.length else st.s1))
                          nb))
                      (FC._cR cfg.prevPrefsBSTs (st.depth+1))=true :=
                    _h2 hc (Nat.le_of_ble_eq_true hb)
                  rw [hp]
                  rfl
            have hsize :
                (Nat.ble 17 nb.length || Nat.ble 15 (st.depth + 1)) = false := by
              have hlen16' : nb.length≤16:=_b8
              have hdepth14' : st.depth+1≤14:=hdepth14
              have ha : Nat.ble 17 nb.length = false := by
                cases h:Nat.ble 17 nb.length with
                | false => rfl
                | true =>
                  have hh:=Nat.le_of_ble_eq_true h
                  omega
              have hb : Nat.ble 15 (st.depth + 1) = false := by
                cases h:Nat.ble 15 (st.depth+1) with
                | false => rfl
                | true =>
                  have hh:=Nat.le_of_ble_eq_true h
                  omega
              rw [ha,hb]
              rfl
            have hmono' :
                FC._dU cfg.leafKind cfg.rB (st.depth+1) cfg.s0
                  (if Nat.beq st.depth 0 then _j.length else st.s1)
                  (if Nat.beq st.depth 1 then _j.length else st.s2)
                  nb no ni=false:=hmono_dead
            unfold FE._aZ
            rw [if_neg (not_not_intro hfastmem)]
            unfold _s
            dsimp only
            simp only [FE._iF,
              hltrue,Bool.not_true,Bool.false_eq_true,if_false,
              FE._hV,hi,
              _hY,FE._W]
            change (if _ji=true then none else _)=_
            rw [if_neg hw]
            have hadd_fast:FC._Y
                st.below.length ((Nat.shiftLeft 1 st.below.length) - 1) 0 _j
                st.below st.outL st.rps st.pds st.trs st.tds =
                (nb, no, nrps, npds, ntrs, ntds) := by
              rw [_hg]
              exact hadd
            simp only [hadd_fast,FE._g6,
              FE._W,FE._aM]
            dsimp only [ni,full] at hmono'
            change (if badL=true then none else _)=_
            rw [if_neg hL]
            rw [if_neg (by rw [hpguard]; decide)]
            rw [if_neg (by rw [hmono']; decide)]
            rw [if_neg (by rw [hsize]; decide)]
set_option maxHeartbeats 1200000 in open PB in theorem _fO (P : Type) [PartialOrder P] [Fintype P] (_cT : ¬ ∃ L : Set P, L.Nonempty ∧ (∃ y, y ∉ L) ∧ ∀ x ∈ L, ∀ y ∉ L, x < y) (rigid : ∀ (e : P ≃o P) (x : P), e x = x) (_dh : ∃ s : Finset P, (s : Set P).Pairwise (fun a b => ¬ a ≤ b) ∧ s.card = 3 ∧ ∀ t : Finset P, (t : Set P).Pairwise (fun a b => ¬ a ≤ b) → t.card ≤ 3) (_d2 : ¬ (∃ x y : P, x ≠ y ∧ (∀ k : P, k < x ↔ k < y) ∧ ∀ p ∈ [(x, y), (y, x)], ∀ a b : P, p.1 < a → ¬ p.2 < a → p.1 < b → ¬ p.2 < b → a < b ∨ a = b ∨ b < a)) (_e : P → P → Prop) (cfg : FC._V) (hr : cfg.rB ≤ 2) (hlk0 : cfg.leafKind = 0 → cfg.rB = 0) (hlk : PB._bo cfg.leafKind P) (_b8 : (PB._f P _e cfg.rB).length ≤ 16) (hinit : PB._S P _e cfg.rB 0 (PB._aS cfg.leafKind)) (_fS : ∀ t st, PB._S P _e cfg.rB t st → PB._I P _e cfg.rB (t + 1) ≠ [] → (PB._k P _e cfg.rB (t + 1)).length ≤ 16 → t + 1 ≤ 14 → ∃ _K, FE._aZ cfg (_s st) ((PB._I P _e cfg.rB (t + 1)).map (PB._i (PB._k P _e cfg.rB t))) = some (_s _K) ∧ PB._S P _e cfg.rB (t + 1) _K) : ∃ K _ai, 1 ≤ K ∧ K ≤ 14 ∧ cfg.rB ≤ K ∧ PB._cU P _e cfg.rB K ≠ [] ∧ (∀ c rest, PB._cU P _e cfg.rB K = c :: rest → c ∈ FC._an cfg (_s (PB._aS cfg.leafKind))) ∧ FE._ay cfg (_s (PB._aS cfg.leafKind)) (PB._cU P _e cfg.rB K) = some (_s _ai) ∧ _ai.depth = K ∧ _ai.s1 = (PB._d P 1 ∩ PB._aa P cfg.rB).ncard ∧ _ai.s2 = (PB._d P 2 ∩ PB._aa P cfg.rB).ncard ∧ _ai.below = PB._c (PB._f P _e cfg.rB) ∧ _ai.outL = PB._D (PB._f P _e cfg.rB) ∧ _ai.incL = PB._u (PB._f P _e cfg.rB) ∧ PB._J _ai.below _ai.rps _ai.pds _ai.trs _ai.tds (fun i j => ∃ (hi : i < (PB._f P _e cfg.rB).length) (hj : j < (PB._f P _e cfg.rB).length), ¬ (PB._f P _e cfg.rB)[i] ≤ (PB._f P _e cfg.rB)[j] ∧ ¬ (PB._f P _e cfg.rB)[j] ≤ (PB._f P _e cfg.rB)[i]) := by
  classical
  have _bs : ∀ t, (_k P _e cfg.rB t).length ≤ 16 := by
    intro t
    by_cases ht:t ≤ Fintype.card P
    · obtain ⟨suf,heq,_⟩ :=
        _ab P _e cfg.rB t (Fintype.card P) ht
      have _cf:=congrArg List.length heq
      change (_f P _e cfg.rB).length =
        (_k P _e cfg.rB t ++ suf).length at _cf
      simp only [List.length_append] at _cf
      omega
    · rw [_bd P _e cfg.rB t (by omega)]
      exact _b8
  have hM0 : (_d P 0).ncard = 3 ∨ (_d P 0).ncard = 2 := by
    rw [_bh]
    have hh:_bo cfg.leafKind P:=hlk
    unfold _bo at hh
    split_ifs at hh <;> first
      | exact Or.inl hh
      | exact Or.inr hh.1
  have hM0two : cfg.leafKind ≠ 0 → (_d P 0).ncard = 2 := by
    intro h
    rw [_bh]
    have hh:_bo cfg.leafKind P:=hlk
    unfold _bo at hh
    split_ifs at hh <;> first
      | contradiction
      | exact hh.1
  have _gC : ∃ k, _d P (k + 1) ∩ _aa P cfg.rB = ∅ := by
    refine ⟨Fintype.card P, ?_⟩
    apply Set.ext
    intro x
    constructor
    · intro hx
      obtain ⟨t,ht,hxt⟩:=_dq P x
      have hne : t ≠ Fintype.card P + 1 := by omega
      exact (Set.disjoint_left.mp (_br P hne)) hxt hx.1
    · intro hx
      exact hx.elim
  let K := Nat.find _gC
  have hKempty:_d P (K+1) ∩ _aa P cfg.rB = ∅ :=
    Nat.find_spec _gC
  have hKminimal : ∀ t < K, _d P (t + 1) ∩ _aa P cfg.rB ≠ ∅ := by
    intro t ht
    exact Nat.find_min _gC ht
  have hnonempty : ∀ t < K, _I P _e cfg.rB (t + 1) ≠ [] := by
    intro t ht hnil
    apply hKminimal t ht
    apply Set.ext
    intro x
    constructor
    · intro hx
      have hm:=(_aA
        (_am (_k P _e cfg.rB t) _e)
        (_d P (t+1) ∩ _aa P cfg.rB) x).2 hx
      change x ∈ _I P _e cfg.rB (t+1) at hm
      rw [hnil] at hm
      exact List.not_mem_nil hm
    · intro hx
      exact hx.elim
  have _lp : (_d P 1 ∩ _aa P cfg.rB).Nonempty := by
    by_cases hr0:cfg.rB=0
    · rw [hr0]
      exact _eF P _cT rigid _dh
    · have hlk' : cfg.leafKind ≠ 0 := by
        intro h
        exact hr0 (hlk0 h)
      obtain ⟨h1,_⟩ :=
        _cO P rigid _dh _d2 (hM0two hlk')
      obtain ⟨x,hx⟩:=h1
      refine ⟨x,hx, ?_⟩
      apply _bn P cfg.rB
      exact ⟨1, by omega, hx⟩
  have hKpos : 1 ≤ K := by
    by_contra h
    have _c3 : K = 0 := by omega
    rw [_c3] at hKempty
    obtain ⟨x,hx⟩:=_lp
    rw [hKempty] at hx
    exact hx
  have hrK : cfg.rB ≤ K := by
    by_contra h
    have hr2 : cfg.rB = 2 := by omega
    have hK1 : K = 1 := by omega
    have hlk' : cfg.leafKind ≠ 0 := by
      intro h
      have:=hlk0 h
      omega
    obtain ⟨_,h2⟩ :=
      _cO P rigid _dh _d2 (hM0two hlk')
    obtain ⟨x,hx⟩:=h2
    have hxH : x ∈ _aa P cfg.rB := by
      apply _bn P cfg.rB
      exact ⟨2, by omega, hx⟩
    have hx' : x ∈ _d P (K + 1) ∩ _aa P cfg.rB := by
      simpa [hK1] using And.intro hx hxH
    rw [hKempty] at hx'
    exact hx'
  have hrec:∀ t,
      _k P _e cfg.rB (t+1) =
        _k P _e cfg.rB t ++ _I P _e cfg.rB (t + 1) := by
    intro t
    rfl
  have hlenlower:∀ t ≤ K,
      (_d P 0).ncard + t ≤ (_k P _e cfg.rB t).length := by
    intro t ht
    induction t with
    | zero =>
        change (_d P 0).ncard ≤
          (_U _e (_d P 0)).length
        rw [_ak]
    | succ t ih =>
        have htK : t < K := by omega
        have ih' := ih (by omega)
        have hn:=hnonempty t htK
        have hp : 1 ≤ (_I P _e cfg.rB (t + 1)).length := by
          cases h:_I P _e cfg.rB (t+1) with
          | nil => exact False.elim (hn h)
          | cons x xs => simp [h]
        rw [hrec,List.length_append]
        omega
  have hKle : K ≤ 14 := by
    have h:=hlenlower K (le_refl K)
    have hb:=_bs K
    rcases hM0 with h | h <;> omega
  have _ge : ∀ t, K ≤ t → _k P _e cfg.rB t = _k P _e cfg.rB K := by
    intro t
    induction t with
    | zero =>
        intro h
        omega
    | succ t ih =>
        intro ht
        by_cases heq:t+1=K
        · rw [heq]
        · have hKt : K ≤ t := by omega
          have hs:_d P (t+1) ∩ _aa P cfg.rB = ∅ :=
            _g2 P cfg.rB (K + 1) hKempty (t + 1) (by omega)
          have hn : _I P _e cfg.rB (t + 1) = [] := by
            cases h:_I P _e cfg.rB (t+1) with
            | nil => rfl
            | cons x xs =>
                have hx : x ∈ _I P _e cfg.rB (t + 1) := by rw [h]; simp
                change x ∈ _U (_am (_k P _e cfg.rB t) _e)
                  (_d P (t+1) ∩ _aa P cfg.rB) at hx
                have hx' := (_aA _ _ x).1 hx
                rw [hs] at hx'
                exact hx'.elim
          rw [hrec,hn,List.append_nil,ih hKt]
  have _b9 : _k P _e cfg.rB K = _f P _e cfg.rB := by
    have ht:=_ge (max K (Fintype.card P)) (Nat.le_max_left _ _)
    have hf:=_bd P _e cfg.rB
      (max K (Fintype.card P)) (Nat.le_max_right _ _)
    exact ht.symm.trans hf
  have happend:∀ (a b:List (List Nat)) st,
      FE._ay cfg st (a ++ b) =
        match FE._ay cfg st a with
        | none => none
        | some st' => FE._ay cfg st' b := by
    intro a
    induction a with
    | nil => intro b st; rfl
    | cons c a ih =>
        intro b st
        simp only [List.cons_append,FE._ay]
        cases h:FE._aZ cfg st c with
        | none => rfl
        | some st' => exact ih b st'
  have _gP:∀ t ≤ K, ∃ st,
      FE._ay cfg (_s (_aS cfg.leafKind))
        (_cU P _e cfg.rB t)=some (_s st) ∧
      _S P _e cfg.rB t st := by
    intro t ht
    induction t with
    | zero =>
        exact ⟨_aS cfg.leafKind,rfl,hinit⟩
    | succ t ih =>
        obtain ⟨st, hs, hi⟩ := ih (by omega)
        obtain ⟨next,hn,hni⟩:=_fS t st hi
          (hnonempty t (by omega)) (_bs (t + 1)) (by omega)
        refine ⟨next, ?_,hni⟩
        have hp:_cU P _e cfg.rB (t+1) =
            _cU P _e cfg.rB t ++
              [((_I P _e cfg.rB (t+1)).map
                (_i (_k P _e cfg.rB t)))] := by
          simp [_cU,List.range_succ]
        rw [hp,happend,hs]
        simpa [FE._ay,hn]
  obtain ⟨st,hs,hi⟩:=_gP K (le_refl K)
  have hs2 : st.s2 = (_d P 2 ∩ _aa P cfg.rB).ncard := by
    by_cases hk:K≤1
    · have hK1 : K = 1 := by omega
      have he : _d P 2 ∩ _aa P cfg.rB = ∅ := by simpa [hK1] using hKempty
      simp only [_S] at hi
      simpa [hk,he] using hi.2.2.1
    · simp only [_S] at hi
      simpa [hk] using hi.2.2.1
  have hpne : _cU P _e cfg.rB K ≠ [] := by
    intro h
    have hl:=congrArg List.length h
    simp [_cU] at hl
    omega
  refine ⟨K,st,hKpos,hKle,hrK,hpne, ?_,hs, ?_, ?_,hs2, ?_, ?_, ?_, ?_⟩
  · intro c rest hcons
    have hfc:=hs
    rw [hcons] at hfc
    dsimp only [FE._ay] at hfc
    cases hnx:FE._aZ cfg (_s (_aS cfg.leafKind)) c with
    | none => simp [hnx] at hfc
    | some nst =>
        exact FE._bE cfg
          (_s (_aS cfg.leafKind)) nst c hnx
  · exact hi.1
  · simpa [_S, show K ≠ 0 by omega] using hi.2.1
  · simpa [_S,_b9] using hi.2.2.2.2.1
  · simpa [_S,_b9] using hi.2.2.2.2.2.1
  · simpa [_S,_b9] using hi.2.2.2.2.2.2.1
  · simpa [_S,_b9] using hi.2.2.2.2.2.2.2
open PB in
private theorem _di (P:Type) [PartialOrder P] [Fintype P]
    (_dh:∃ s:Finset P,(s:Set P).Pairwise (fun a b => ¬ a ≤ b)∧s.card=3 ∧
      ∀ t:Finset P,(t:Set P).Pairwise (fun a b => ¬ a ≤ b) → t.card≤3)
    (_cP:∀ x:P,({y:P | ¬ x ≤ y ∧ ¬ y ≤ x}:Set P).ncard≤6)
    (lk r:ℕ) (hlk1:1 ≤ lk) (hlk5:lk≤5) (hr:r=1∨r=2)
    (hlk:_bo lk P) (hM0:(_d P 0).ncard=2)
    (_bG:List (List ℕ))
    (hs:_c (_f P (fun x y => 2 * _bl P [] < 3 * _bl P [(x,y)]) (r - 1)) ∈ _bG)
    (hc:_aN lk r _bG=true) :
    (_aa P r).ncard ≤ 16 := by
  classical
  let _e : P → P → Prop := fun x y => 2 * _bl P [] < 3 * _bl P [(x, y)]
  have _cF:=_dh.choose_spec.2.2
  have hp : r - 1 ≤ 2 := by omega
  have hb := _ck P _e (r - 1) hp (by omega : 2 ≤ (_d P 0).ncard)
  apply _ev P _e lk r hlk1 hlk5 hr
    (_cd P _e (r - 1)) _bG hs hc
  · apply _d7 P _e r hr hM0
    · simpa only [hb.1] using hb.2.2
    · exact _fl P _e (r - 1)
  · have hg:=_gB P _cF _cP lk r hlk1 hlk5 hr hlk
    refine ⟨hg.1,hg.2.1,hg.2.2.1,hg.2.2.2, ?_⟩
    intro lr_list _ac _bm
    exact _dl P
      (fun ls F => _g3 ls F)
      (fun ls f B h => OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z46 ls f B h)
      _cP r hr lr_list _ac _bm
set_option maxHeartbeats 1600000 in
open PB in
theorem _dr (P:Type) [PartialOrder P] [Fintype P]
    (_cT:¬ ∃ L:Set P,L.Nonempty∧(∃ y,y ∉ L) ∧ ∀ x ∈ L, ∀ y ∉ L,x < y)
    (rigid:∀ (e:P ≃o P) (x:P),e x=x)
    (_dh:∃ s:Finset P,(s:Set P).Pairwise (fun a b => ¬ a ≤ b)∧s.card=3 ∧
      ∀ t:Finset P,(t:Set P).Pairwise (fun a b => ¬ a ≤ b) → t.card≤3)
    (_cP:∀ x:P,({y:P | ¬ x ≤ y ∧ ¬ y ≤ x}:Set P).ncard≤6)
    (_d2:¬ (∃ x y:P,x ≠ y∧(∀ k:P,k < x ↔ k < y) ∧
      ∀ p ∈ [(x,y),(y,x)], ∀ a b:P,p.1 < a → ¬ p.2 < a → p.1 < b → ¬ p.2 < b →
        a < b∨a=b∨b < a))
    (_dz:¬ (∃ x y:P,x ≠ y∧(∀ k:P,x < k ↔ y < k) ∧
      ∀ p ∈ [(x,y),(y,x)], ∀ a b:P,a < p.1 → ¬ a < p.2 → b < p.1 → ¬ b < p.2 →
        b < a∨a=b∨a < b))
    (_cw :
      let cnt (_f7 : List (P × P)) :=
        Nat.card {σ : P ≃ Fin (Fintype.card P) //
          (∀ a b:P,a < b → σ a < σ b) ∧ ∀ c ∈ _f7, σ c.1 < σ c.2}
      ¬ (∃ x y u v:P,x ≠ y∧u ≠ v ∧
        ∀ p ∈ [(x,y),(y,x)], ∀ q ∈ [(u,v),(v,u)],
          cnt [p]+cnt [p,q] ≤ cnt []))
    (_i1 :
      let ext : Finset (P ≃ Fin (Fintype.card P)) := by
        classical
        exact Finset.univ.filter (fun rank => StrictMono rank)
      ¬ (∃ x y:P,x ≠ y ∧
        1 / 3≤((ext.filter (fun r => r x < r y)).card:ℚ) / ext.card ∧
        ((ext.filter (fun r => r x < r y)).card:ℚ) / ext.card≤2 / 3))
    (lk r:ℕ) (hr:r≤2) (hlk0:lk=0 → r=0) (hlk:PB._bo lk P)
    (_le:(PB._aa P r).ncard≤16)
    (hasPrev:Bool) (_dK:FC.BST) (prevPrefsBSTs:List FC.BST)
    (_cV _bW:List (List ℕ))
    (hhas0:lk=0 → hasPrev=false)
    (_eU:hasPrev=true →
      1 ≤ r ∧
      (PB._aa P (r - 1)).ncard≤16 ∧
      PB._c
        (PB._f P
          (fun x y => 2 * PB._bl P [] < 3 * PB._bl P [(x,y)]) (r - 1)) ∈ _cV ∧
      FC._bw _dK prevPrefsBSTs _cV=true)
    (hrun:∃ steps tape,
      FC._q (FC._ao lk r hasPrev _dK prevPrefsBSTs)
        steps (FC._a8 (FC._ao lk r hasPrev _dK prevPrefsBSTs))
        tape []=some ([],[],_bW)) :
    PB._c
      (PB._f P
        (fun x y => 2 * PB._bl P [] < 3 * PB._bl P [(x, y)]) r) ∈ _bW := by
  classical
  let _e : P → P → Prop := fun x y => 2 * _bl P [] < 3 * _bl P [(x, y)]
  let cfg := FC._ao lk r hasPrev _dK prevPrefsBSTs
  have hp:=_fR P _cw _i1
  have _dL:0 < _bl P []:=hp.1
  have _hv:∀ x, ¬ _e x x:=hp.2.1
  have _fi:∀ x y,x ≠ y → _e x y∨_e y x:=hp.2.2.1
  have _ci:∀ x y z,_e x y → _e y z → _e x z:=hp.2.2.2.1
  have _iJ:∀ x y,x < y → _e x y:=hp.2.2.2.2
  obtain ⟨s3,hs3,_ja,_cF⟩:=_dh
  have _hJ : 3 ≤ Fintype.card P := by
    have h:=Finset.card_le_univ s3
    omega
  have hs0 : (_d P 0).ncard = if Nat.beq lk 0 then 3 else 2 := by
    by_cases h:lk=0
    · have hh:=hlk
      simp only [_bo,if_pos h] at hh
      simpa [h,_bh] using hh
    · have hh:=hlk
      simp only [_bo,if_neg h] at hh
      split_ifs at hh <;> simpa [h,_bh] using hh.1
  have hs0_cfg : cfg.s0 = (_d P 0).ncard := by
    dsimp [cfg,FC._ao]
    exact hs0.symm
  have hs0ge : 2 ≤ (_d P 0).ncard := by
    rw [hs0]
    split <;> omega
  have _b8 : (_f P _e r).length ≤ 16 := by
    rw [_cd]
    exact _le
  obtain ⟨_kL,_eq,_iz⟩ :=
    _ck P _e r hr hs0ge
  have _fS:∀ t st,
      _S P _e cfg.rB t st →
      _I P _e cfg.rB (t+1) ≠ [] →
      (_k P _e cfg.rB (t+1)).length≤16 →
      t+1≤14 →
      ∃ _K,
        FE._aZ cfg (_s st)
          ((_I P _e cfg.rB (t+1)).map (_i (_k P _e cfg.rB t))) =
          some (_s _K) ∧
        _S P _e cfg.rB (t + 1) _K := by
    intro t st hst hnxt ht16 ht14
    change _S P _e r t st at hst
    change _I P _e r (t+1) ≠ [] at hnxt
    change (_k P _e r (t+1)).length≤16 at ht16
    have _lq:=_c5 P _cF _e _fi _ci r t st hst hnxt
      (fun w hw => _iR P _cF _cP _e r t st hst ht16 w hw)
      (fun w hw => _iS P _cF _e r t hr st hst w hw)
    have _kO:=_gh P _cF
      (fun a b c d => OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z45 P _cF a b c d) _e r t st hst hnxt
    have hbadL:=_iC P _cP _cw _e _dL
      (fun _ _ => Iff.rfl) _fi _ci lk r t hlk ht16
    obtain ⟨_K,_lf,_jw⟩ :=
      _ef P _cP _e lk r t hr hlk false []
        (fun h => by cases h) st hst ht16 _lq (_hx P _e lk r t hlk)
        _kO hbadL (fun hh => by cases hh)
    refine ⟨_K, ?_,_jw⟩
    have _in:=_jw
    dsimp only [_S] at _in
    have hnd:_K.depth=t+1:=_in.1
    have hns1 : _K.s1 = (_d P 1 ∩ _aa P r).ncard := by
      simpa [show t + 1 ≠ 0 by omega] using _in.2.1
    have hns2:_K.s2=if t+1≤1 then 0 else (_d P 2 ∩ _aa P r).ncard :=
      _in.2.2.1
    have hnb:_K.below=_c (_k P _e r (t+1)) :=
      _in.2.2.2.2.1
    have hno:_K.outL=_D (_k P _e r (t+1)) :=
      _in.2.2.2.2.2.1
    have hni:_K.incL=_u (_k P _e r (t+1)) :=
      _in.2.2.2.2.2.2.1
    apply _eD cfg st _K
    · simpa only [cfg,FC._ao, ← hs0,Bool.false_eq_true,if_false] using _lf
    · rw [hnb,_m]
      exact ht16
    · rw [hnd]
      exact ht14
    · intro hh hrt
      change hasPrev=true at hh
      rw [hnd] at hrt
      change r ≤ t+1 at hrt
      obtain ⟨hr1,hHprev16,_iY,_iZ⟩:=_eU hh
      have _cI : (_f P _e (r - 1)).length ≤ 16 := by
        rw [_cd]
        exact hHprev16
      have _j4 : lk ≠ 0 := by
        intro hz
        have hf:=hhas0 hz
        rw [hf] at hh
        cases hh
      have hs02 : (_d P 0).ncard = 2 := by simpa [_j4] using hs0
      have hextr:=_cg P _e _hv _fi _ci
        r (t+1) hr1 hr hrt hs02 _cI
      have _lr:=(FE._eW _dK prevPrefsBSTs
        _cV _iZ _ _iY).2 (t + 1) (by omega)
      have harg :
          FC._ae
            (if Nat.beq cfg.rB 0 then 0 else if Nat.beq cfg.rB 1 then cfg.s0 else cfg.s0+_K.s1)
            _K.below =
          FC._ca (t+1)
            (_c (_f P _e (r - 1))) := by
        dsimp only [cfg,FC._ao]
        rw [← hs0,hns1,hnb]
        exact hextr
      rw [harg,hnd]
      exact _lr
    · dsimp only [cfg,FC._ao]
      rw [← hs0,hnd,hns1,hns2,hnb,hno,hni]
      exact _hK P _hJ _cP _dz _cw _e _dL
        (fun _ _ => Iff.rfl) _hv _fi _ci _iJ lk r (t + 1) hr (by omega) hlk ht16
  obtain ⟨K,_ai,hK1,hK14,hrK,_jq,_iW,_gP,
      _if,hs1,hs2,_bi,_jl,hinc,_ce⟩ :=
    _fO P _cT rigid ⟨s3,hs3,_ja,_cF⟩ _d2
      _e cfg hr hlk0 hlk _b8 (_iQ P _e lk r hlk) _fS
  obtain ⟨steps,tape,hdfs⟩:=hrun
  rw [_f6 cfg] at hdfs
  have hsurv:=FE._fH cfg steps
    (_s (_aS cfg.leafKind)) (_s _ai)
    (FC._an cfg (_s (_aS cfg.leafKind)))
    [] (_cU P _e cfg.rB K) tape [] [] _bW
    _jq _iW _gP hdfs
    (by simpa [_s, _if] using hrK)
    (by simpa [_s, _if] using hK1)
    (by
      intro hh
      change hasPrev=true at hh
      obtain ⟨hr1,hHprev16,_iY,_iZ⟩:=_eU hh
      have _cI : (_f P _e (r - 1)).length ≤ 16 := by
        rw [_cd]
        exact hHprev16
      have _j4 : lk ≠ 0 := by
        intro hz
        have hf:=hhas0 hz
        rw [hf] at hh
        cases hh
      have hs02 : (_d P 0).ncard = 2 := by simpa [_j4] using hs0
      have hextr:=_fM P _hJ _e _hv _fi _ci
        r hr1 hr hs02 _cI
      have _ls:=(FE._eW _dK prevPrefsBSTs
        _cV _iZ _ _iY).1
      have harg :
          FC._ae
            (if Nat.beq cfg.rB 0 then 0 else if Nat.beq cfg.rB 1 then cfg.s0 else cfg.s0+(_s _ai).s1)
            (_s _ai).below =
          _c (_f P _e (r - 1)) := by
        dsimp only [cfg,FC._ao,_s]
        rw [← hs0,hs1,_bi]
        exact hextr
      rw [harg]
      exact _ls)
    (by
      have _h0:=_ce
      rw [_bi] at _h0
      have hnode:=_fN P _cT ⟨s3,hs3,_ja,_cF⟩
        _cP _d2 _dz _cw _i1 lk r hr hlk _e (fun _ _ => Iff.rfl)
        _b8 _eq _iz _ai.rps _ai.pds _ai.trs _ai.tds _h0
      dsimp only [cfg,FC._ao,_s]
      simpa only [cfg,FC._ao, ← hs0,hs1,hs2,_bi,_jl,hinc] using hnode)
  simpa only [cfg,FC._ao,_s,_bi] using hsurv
open PB in
private theorem _fy
    (lk:ℕ) (hlk1:1 ≤ lk) (hlk5:lk≤5)
    (_eS _eT:List (List ℕ))
    (bst0 bst1:FC.BST) (_gR _gS:List FC.BST)
    (h0:∃ steps tape,
      FC._q (FC._ao lk 0 false FC.BST.lf [])
        steps (FC._a8 (FC._ao lk 0 false FC.BST.lf []))
        tape []=some ([],[],_eS))
    (hcov0:FC._bw bst0 _gR _eS=true)
    (hc1:_aN lk 1 _eS=true)
    (h1:∃ steps tape,
      FC._q (FC._ao lk 1 true bst0 _gR)
        steps (FC._a8 (FC._ao lk 1 true bst0 _gR))
        tape []=some ([],[],_eT))
    (hcov1:FC._bw bst1 _gS _eT=true)
    (hc2:_aN lk 2 _eT=true)
    (h2:∃ steps tape,
      FC._q (FC._ao lk 2 true bst1 _gS)
        steps (FC._a8 (FC._ao lk 2 true bst1 _gS))
        tape []=some ([],[],[]))
    (P:Type) [PartialOrder P] [Fintype P]
    (_cT:¬ ∃ L:Set P,L.Nonempty∧(∃ y,y ∉ L) ∧ ∀ x ∈ L, ∀ y ∉ L,x < y)
    (rigid:∀ (e:P ≃o P) (x:P),e x=x)
    (_dh:∃ s:Finset P,(s:Set P).Pairwise (fun a b => ¬ a ≤ b)∧s.card=3 ∧
      ∀ t:Finset P,(t:Set P).Pairwise (fun a b => ¬ a ≤ b) → t.card≤3)
    (_cP:∀ x:P,({y:P | ¬ x ≤ y ∧ ¬ y ≤ x}:Set P).ncard≤6)
    (_d2:¬ (∃ x y:P,x ≠ y∧(∀ k:P,k < x ↔ k < y) ∧
      ∀ p ∈ [(x,y),(y,x)], ∀ a b:P,p.1 < a → ¬ p.2 < a → p.1 < b → ¬ p.2 < b → a < b∨a=b∨b < a))
    (_dz:¬ (∃ x y:P,x ≠ y∧(∀ k:P,x < k ↔ y < k) ∧
      ∀ p ∈ [(x,y),(y,x)], ∀ a b:P,a < p.1 → ¬ a < p.2 → b < p.1 → ¬ b < p.2 → b < a∨a=b∨a < b))
    (_cw :
      let cnt (_f7 : List (P × P)) :=
        Nat.card {σ : P ≃ Fin (Fintype.card P) // (∀ a b:P,a < b → σ a < σ b) ∧ ∀ c ∈ _f7, σ c.1 < σ c.2}
      ¬ (∃ x y u v:P,x ≠ y∧u ≠ v ∧ ∀ p ∈ [(x,y),(y,x)], ∀ q ∈ [(u,v),(v,u)],cnt [p]+cnt [p,q] ≤ cnt []))
    (hlk:_bo lk P) :
    let ext : Finset (P ≃ Fin (Fintype.card P)) := by classical exact Finset.univ.filter (fun rank => StrictMono rank)
    ∃ x y:P,x ≠ y ∧
      let p := ((ext.filter (fun r => r x < r y)).card : ℚ) / ext.card
      1 / 3 ≤ p ∧ p ≤ 2 / 3 := by
  classical
  dsimp only
  by_contra _i1
  let _e : P → P → Prop := fun x y => 2 * _bl P [] < 3 * _bl P [(x, y)]
  have hM0 : (_d P 0).ncard = 2 := by
    rw [_bh P]
    have h:=hlk
    simp only [_bo, if_neg (by omega : lk ≠ 0)] at h
    split_ifs at h <;> exact h.1
  have hH0 : (_aa P 0).ncard ≤ 16 := by
    have h:=_fD P hM0 _cP
    omega
  have hs0:_c (_f P _e 0) ∈ _eS :=
    _dr P _cT rigid _dh _cP _d2 _dz _cw _i1
      lk 0 (by decide) (by omega) hlk hH0 false FC.BST.lf [] [] _eS
      (by omega) (by intro h; cases h) h0
  have hH1:(_aa P 1).ncard≤16 :=
    _di P _dh _cP lk 1 hlk1 hlk5 (Or.inl rfl) hlk hM0 _eS hs0 hc1
  have hs1:_c (_f P _e 1) ∈ _eT :=
    _dr P _cT rigid _dh _cP _d2 _dz _cw _i1
      lk 1 (by decide) (by omega) hlk hH1 true bst0 _gR _eS _eT
      (by omega) (fun _ => ⟨by decide, hH0, hs0, hcov0⟩) h1
  have hH2:(_aa P 2).ncard≤16 :=
    _di P _dh _cP lk 2 hlk1 hlk5 (Or.inr rfl) hlk hM0 _eT hs1 hc2
  have hs2:_c (_f P _e 2) ∈ ([]:List (List ℕ)) :=
    _dr P _cT rigid _dh _cP _d2 _dz _cw _i1
      lk 2 (by decide) (by omega) hlk hH2 true bst1 _gS _eT []
      (by omega) (fun _ => ⟨by decide, hH1, hs1, hcov1⟩) h2
  exact List.not_mem_nil hs2
open PB in theorem fast_leaf1_sound (_eS _eT : List (List ℕ)) (bst0 bst1 : FC.BST) (_gR _gS : List FC.BST) (h0 : ∃ steps tape, FC._q (FC._ao 1 0 false FC.BST.lf []) steps (FC._a8 (FC._ao 1 0 false FC.BST.lf [])) tape [] = some ([], [], _eS)) (hcov0 : FC._bw bst0 _gR _eS = true) (hc1 : PB._aN 1 1 _eS = true) (h1 : ∃ steps tape, FC._q (FC._ao 1 1 true bst0 _gR) steps (FC._a8 (FC._ao 1 1 true bst0 _gR)) tape [] = some ([], [], _eT)) (hcov1 : FC._bw bst1 _gS _eT = true) (hc2 : PB._aN 1 2 _eT = true) (h2 : ∃ steps tape, FC._q (FC._ao 1 2 true bst1 _gS) steps (FC._a8 (FC._ao 1 2 true bst1 _gS)) tape [] = some ([], [], [])) : OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1.H2 := by
  intro P _ _ _nonchain _cT rigid _dh _cP noVG _cw hM
  exact _fy 1 (by decide) (by decide) _eS _eT bst0 bst1 _gR _gS
    h0 hcov0 hc1 h1 hcov1 hc2 h2 P _cT rigid _dh _cP noVG.1 noVG.2 _cw
    (by simpa [_bo] using hM)
end PF
namespace FC
private def _bf (cfg:_V) (st:_F) (k:Nat):_F × List (List Nat) :=
  (st,(_an cfg st).drop k)
private def _hM:Nat → Nat → List Nat → BST × List Nat
  | _,0,xs => (.lf,xs)
  | 0,_,xs => (.lf,xs)
  | fuel+1,sz,xs =>
    let lSz := sz / 2
    let (l, xs1) := _hM fuel lSz xs
    match xs1 with
    | [] => (l,[])
    | k :: xs2 =>
      let (r, xs3) := _hM fuel (sz - 1 - lSz) xs2
      (.nd l k r,xs3)
private def _h3 (xs:List Nat):BST:=(_hM 16 xs.length xs).1
private def _x0:=0x1001200010001002100020010000200000003
private def _x1:=0x100120001000100210001001000020001002100010010000200000003
private def _x2:=0x1003200010021000200000003
private def _x3:=0x100460001000100320002002100020001003200020021000200000003
private def _x4:=0x10012000100000003
private def _x5:=0x1001200010001002100010010000200000003
private def _x6:=0x1005600010001003200020021000200000003
private def _x7:=0x1003200020021000200000003
private def _x8:=0x10021000200100002012100010003
private def _x9:=0x100320002002100020001003200020021000200000003
private def _x10:=0x1003100020021000200000003
private def _x11:=0x1005600010001003200040021000200000003
private def _x12:=0x1001200010001002300010001002100010010000200000003
private def _x13:=0x1004600010001005600010001003200020021000200000003
private def _x14:=0x100320004002100020001003200040021000200000003
private def _x15:=0x10046000100010054000100010054000100000003
private def _x16:=0x1004600010001005600010001003200040021000200000003
private def _x17:=0x10032000100010032000100010032000100000003
private def _x18:=0x100460001000100320001002100020001003200010021000200000003
private def _x19:=0x10043000200320002014300010003
private def _x20:=0x1003400010001003400010001005600010001003200040021000200000003
private def _x21:=0x1003100010021000200000003
private def _x22:=0x10021000100000003
private def _x23:=0x10021000100010021000100000003
private def _x24:=0x100460001000100320004002100020001003200040021000200000003
private def _x25:=0x10012000100010012000100000003
private def _x26:=0x100340001000100340001000100460001000100320004002100020001003200040021000200000003
private def _x27:=0x10032000200210002000100320002002100020001003200020021000200000003
private def _x28:=0x10031000b0021000200000003
private def _x29:=0x1005600010001003200030021000200000003
private def _x30:=0x10021000100010021000100010021000100000003
private def _x31:=0x10031000200120002013100010003
private def _x32:=0x1003100010012000200000003
private def _x33:=0x2003100010021000200000003
private def _x34:=0x1003200050021000200000003
private def _x35:=0x10031000100120002013100010003
private def _x36:=0x1003100050021000200000003
private def _x37:=0x10021000100010021000100010021000100010021000100000003
private def _x38:=0x10032000400210002000100320004002100020001003200040021000200000003
private def _x39:=0x1003400010001003400010001005600010001003200020021000200000003
private def _x40:=0x10041000200120002014100010003
private def _x42:=0x10046000100000003
private def _x45:=0x10032000100000003
private def _x47:=0x10032000100010032000100000003
private def _x48:=0x10046000100010056000100000003
private def _x50:=0x100920049002500120009000500020001
private def _x51:=0x10092004d002500120009000500020001
private def _x52:=0x10092004d002900120009000500020001
private def _x53:=0x10092004d002d00120009000500020001
private def _x54:=0x5003100010021000200000003
private def _x55:=0x1003100080021000200000003
private def _x84:=0x10009000500020001
private def _n0:_F:=⟨2,2,3,112,[1,2,5,9,23,39,75],[124,112,48,64,0,0,0],[1,3,3,4,3,3,3],[96,80,68,48,40,24,12,10,6,3],[111,95,79,55,47,31,13,11,7,3],[112,56,14],[127,63,15]⟩
private def _n1:_F:=⟨1,2,0,12,[1,2,5,9],[12,0,0,0],[1,3,2,2],[12,10,6,3],[13,11,7,3],[14],[15]⟩
private def _n2:_F:=⟨0,0,0,3,[1,2],[0,0],[1,1],[3],[3],[],[]⟩
private def _hN:_V:=_ao 1 0 false .lf []
private def _lt:List (_F × List (List Nat)):=_a8 _hN
private def _lu:List (List Nat):=[]
private def s0_t0:List Nat:=[
  0x0,_x8,0x0,0x0,0x0,_x8,_x8,0x0,0x0,_x8,0x0,0x0,_x8,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,_x8,0x0,0x0,0x0,_x8,_x8,0x0,0x0,_x8,0x0,0x0,_x8,0x0,0x0,0x0,0x0,0x0,0x0,_x8,0x0,0x0,0x0,0x0,_x8,0x0,_x8,_x8,0x0,_x8,0x0,_x8,0x0,_x8,0x0,0x0,_x8,0x0,0x0,_x8,0x0,0x0,_x8,0x0,0x0,0x0,_x8,0x0,0x0,0x0,_x8,_x8,0x0,0x0,_x8,0x0,0x0,_x8,0x0,0x0,0x0,0x0,0x0
]
private def _kT:List (_F × List (List Nat)):=[
  _bf _hN _n2 6
]
private def _j5:List (List Nat):=[[1,2,5,11,21,37,117,181],[1,2,5,11,21,37,101,181],[1,2,5,11,21,37,85,181],[1,2,5,11,21,37,85,165],[1,2,5,11,21,37,117,245],[1,2,5,11,21,37,101,245],[1,2,5,11,21,37,101,229],[1,2,5,11,21,37,85,245],[1,2,5,11,21,37,85,213],[1,2,5,11,21,53,85,245],[1,2,5,11,21,53,85,213],[1,2,5,11,21,53,85,181],[1,2,5,11,21,53,117,181],[1,2,5,10,21,37,74,181,309,586],[1,2,5,10,21,37,74,181,330,693],[1,2,5,10,21,37,74,181,309],[1,2,5,10,21,37,74,165,330,693],[1,2,5,10,21,37,74,165,309],[1,2,5,10,21,37,74,149,330,693],[1,2,5,10,21,37,74,149,309],[1,2,5,10,21,37,74,149,293],[1,2,5,10,21,37,74,181,437],[1,2,5,10,21,37,74,165,437],[1,2,5,10,21,37,74,149,437],[1,2,5,10,21,42,85,149,298,725],[1,2,5,10,21,42,85,170,341,597],[1,2,5,10,21,42,85,149,469],[1,2,5,10,21,42,85,149,405],[1,2,5,10,21,42,85,149,341],[1,2,5,10,21,42,85,213,341],[1,2,5,10,21,37,117,181],[1,2,5,10,21,37,101,181],[1,2,5,10,21,37,85,181],[1,2,5,10,21,37,85,165],[1,2,5,10,21,37,117,245],[1,2,5,10,21,37,101,245],[1,2,5,10,21,37,101,229],[1,2,5,10,21,37,85,245],[1,2,5,10,21,37,85,213],[1,2,5,10,21,53,85,245],[1,2,5,10,21,53,85,213],[1,2,5,10,21,53,85,181],[1,2,5,10,21,53,117,181],[1,2,5,9,29,45,125],[1,2,5,9,29,45,109],[1,2,5,9,29,45,93],[1,2,5,9,29,45],[1,2,5,9,25,45,125],[1,2,5,9,25,45,109],[1,2,5,9,25,45,93],[1,2,5,9,25,45,89],[1,2,5,9,25,45],[1,2,5,9,21,45,125],[1,2,5,9,21,45,109],[1,2,5,9,21,45,93],[1,2,5,9,21,45,85],[1,2,5,9,21,45],[1,2,5,9,21,41,125],[1,2,5,9,21,41,109],[1,2,5,9,21,41,105],[1,2,5,9,21,41,93],[1,2,5,9,21,41,85],[1,2,5,9,21,41],[1,2,5,9,29,61,93],[1,2,5,9,29,61,125],[1,2,5,9,29,61],[1,2,5,9,29],[1,2,5,9,25,61,93],[1,2,5,9,25,57,93],[1,2,5,9,25,61,125],[1,2,5,9,25,61],[1,2,5,9,25,57,125],[1,2,5,9,25,57,121],[1,2,5,9,25,57],[1,2,5,9,25],[1,2,5,9,21,61,93],[1,2,5,9,21,53,93],[1,2,5,9,21,61,125],[1,2,5,9,21,61],[1,2,5,9,21,53,125],[1,2,5,9,21,53,117],[1,2,5,9,21,53],[1,2,5,9,21],[1,2,5,9],[1,2,5,13,21,61,93],[1,2,5,13,21,53,93],[1,2,5,13,21,45,93],[1,2,5,13,21,45,85],[1,2,5,13,21,61,125],[1,2,5,13,21,53,125],[1,2,5,13,21,53,117],[1,2,5,13,21,45,125],[1,2,5,13,21,45,109],[1,2,5,13,29,45,125],[1,2,5,13,29,45,109],[1,2,5,13,29,45,93],[1,2,5,13,29,61,93]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _j6 :
    _x _hN 675 _lt s0_t0 _lu _kT _j5 = true := by decide
private def s0_t1:List Nat:=[
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0
]
private def _kU:List (_F × List (List Nat)):=[
  _bf _hN _n2 11
]
private def _i0:List (List Nat):=[[1,2,5,9,19,45,77,237],[1,2,5,9,19,45,77,205],[1,2,5,9,19,45,77,173],[1,2,5,9,19,45,77],[1,2,5,9,19,41,77,237],[1,2,5,9,19,41,77,205],[1,2,5,9,19,41,77,173],[1,2,5,9,19,41,77,169],[1,2,5,9,19,41,77],[1,2,5,9,19,37,77,237],[1,2,5,9,19,37,77,205],[1,2,5,9,19,37,77,173],[1,2,5,9,19,37,77,165],[1,2,5,9,19,37,77],[1,2,5,9,19,37,73,237],[1,2,5,9,19,37,73,205],[1,2,5,9,19,37,73,201],[1,2,5,9,19,37,73,173],[1,2,5,9,19,37,73,165],[1,2,5,9,19,37,73],[1,2,5,9,19,45,109,173],[1,2,5,9,19,45,109,237],[1,2,5,9,19,45,109],[1,2,5,9,19,45],[1,2,5,9,19,41,109,173],[1,2,5,9,19,41,105,173],[1,2,5,9,19,41,109,237],[1,2,5,9,19,41,109],[1,2,5,9,19,41,105,237],[1,2,5,9,19,41,105,233],[1,2,5,9,19,41,105],[1,2,5,9,19,41],[1,2,5,9,19,37,109,173],[1,2,5,9,19,37,101,173],[1,2,5,9,19,37,109,237],[1,2,5,9,19,37,109],[1,2,5,9,19,37,101,237],[1,2,5,9,19,37,101,229],[1,2,5,9,19,37,101],[1,2,5,9,19,37],[1,2,5,9,19],[1,2,5,9,18,45,77,146,365,658],[1,2,5,9,18,45,77,146,333,658],[1,2,5,9,18,45,77,146,301,658],[1,2,5,9,18,45,77,146,402],[1,2,5,9,18,45,77,146,365],[1,2,5,9,18,45,77,146,333],[1,2,5,9,18,45,77,146,301],[1,2,5,9,18,45,77,146],[1,2,5,9,18,41,77,146,365,658],[1,2,5,9,18,41,77,146,301,658],[1,2,5,9,18,41,77,146,402],[1,2,5,9,18,41,77,146,365],[1,2,5,9,18,41,77,146,301],[1,2,5,9,18,41,77,146,297],[1,2,5,9,18,41,77,146],[1,2,5,9,18,37,77,146,365,658],[1,2,5,9,18,37,77,146,301,658],[1,2,5,9,18,37,77,146,402],[1,2,5,9,18,37,77,146,365],[1,2,5,9,18,37,77,146,301],[1,2,5,9,18,37,77,146,293],[1,2,5,9,18,37,77,146],[1,2,5,9,18,37,73,146,365],[1,2,5,9,18,37,73,146],[1,2,5,9,18,45,82,173,301,594],[1,2,5,9,18,45,82,173,338,685],[1,2,5,9,18,45,82,173,338],[1,2,5,9,18,45,82,173,301],[1,2,5,9,18,45,82,210],[1,2,5,9,18,45,82,173,429],[1,2,5,9,18,45,82,173],[1,2,5,9,18,45,82],[1,2,5,9,18,45,77,237],[1,2,5,9,18,45,77,205],[1,2,5,9,18,45,77,173],[1,2,5,9,18,45,77],[1,2,5,9,18,41,82,173,301,594],[1,2,5,9,18,41,82,173,338,685],[1,2,5,9,18,41,82,173,338],[1,2,5,9,18,41,82,173,301],[1,2,5,9,18,41,82,169,301],[1,2,5,9,18,41,82,210],[1,2,5,9,18,41,82,173,429],[1,2,5,9,18,41,82,173],[1,2,5,9,18,41,82,169,429],[1,2,5,9,18,41,82,169],[1,2,5,9,18,41,82],[1,2,5,9,18,41,77,237],[1,2,5,9,18,41,77,205],[1,2,5,9,18,41,77,173],[1,2,5,9,18,41,77,169],[1,2,5,9,18,41,77],[1,2,5,9,18,37,82,173,301,594],[1,2,5,9,18,37,82,173,338,685],[1,2,5,9,18,37,82,173,338],[1,2,5,9,18,37,82,173,301],[1,2,5,9,18,37,82,165,301],[1,2,5,9,18,37,82,210],[1,2,5,9,18,37,82,173,429],[1,2,5,9,18,37,82,173],[1,2,5,9,18,37,82,165,429],[1,2,5,9,18,37,82,165],[1,2,5,9,18,37,82],[1,2,5,9,18,37,77,237],[1,2,5,9,18,37,77,205],[1,2,5,9,18,37,77,173],[1,2,5,9,18,37,77,165],[1,2,5,9,18,37,77],[1,2,5,9,18,37,73,237],[1,2,5,9,18,37,73,205],[1,2,5,9,18,37,73,201],[1,2,5,9,18,37,73,173],[1,2,5,9,18,37,73,165],[1,2,5,9,18,37,73],[1,2,5,9,18,50,114],[1,2,5,9,18,50],[1,2,5,9,18,45,109,173],[1,2,5,9,18,45,109,237],[1,2,5,9,18,45,109],[1,2,5,9,18,45],[1,2,5,9,18,41,109,173],[1,2,5,9,18,41,105,173],[1,2,5,9,18,41,109,237],[1,2,5,9,18,41,109],[1,2,5,9,18,41,105,237],[1,2,5,9,18,41,105],[1,2,5,9,18,41],[1,2,5,9,18,37,109,173],[1,2,5,9,18,37,101,173],[1,2,5,9,18,37,109,237],[1,2,5,9,18,37,109],[1,2,5,9,18,37,101,237],[1,2,5,9,18,37,101],[1,2,5,9,18,37],[1,2,5,9,18]] ++ _j5
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _j7 :
    _x _hN 677 _kT s0_t1 _j5 _kU _i0 = true := by decide
private def s0_t2:List Nat:=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _j8 :
    _x _hN 540 _kU s0_t2 _i0 [] _i0 = true := by decide
private def _d3:BST:=_h3 [
  _x84,0x100120009000500020001,0x100130009000500020001,0x100150009000500020001,0x100190009000500020001,0x1001d0009000500020001,0x1002500120009000500020001,0x1002500130009000500020001,0x1002900120009000500020001,0x1002900130009000500020001,0x1002900150009000500020001,0x1002d00120009000500020001,0x1002d00130009000500020001,0x1002d00150009000500020001,0x1002d00190009000500020001,0x1002d001d0009000500020001,0x1003200120009000500020001,0x1003500150009000500020001,0x1003900190009000500020001,0x1003d00150009000500020001,0x1003d00190009000500020001,0x1003d001d0009000500020001,0x10049002500120009000500020001,0x10049002500130009000500020001,0x1004d002500120009000500020001,0x1004d002500130009000500020001,0x1004d002900120009000500020001,0x1004d002900130009000500020001,0x1004d002d00120009000500020001,0x1004d002d00130009000500020001,0x10052002500120009000500020001,0x10052002900120009000500020001,0x10052002d00120009000500020001,0x10055002900150009000500020001,0x10055002d00150009000500020001,0x10055002d0015000d000500020001,0x10059002d00190009000500020001,0x1005d002900150009000500020001,0x1005d002d00150009000500020001,0x1005d002d0015000d000500020001,0x1005d002d00190009000500020001,0x1005d002d001d0009000500020001,0x1005d002d001d000d000500020001,0x1005d003500150009000500020001,0x1005d00350015000d000500020001,0x1005d003900190009000500020001,0x1005d003d00150009000500020001,0x1005d003d0015000d000500020001,0x1005d003d00190009000500020001,0x1005d003d001d0009000500020001,0x1005d003d001d000d000500020001,0x10065002500120009000500020001,0x10065002500130009000500020001,0x10069002900120009000500020001,0x10069002900130009000500020001,0x10069002900150009000500020001,0x1006d002500120009000500020001,0x1006d002500130009000500020001,0x1006d002900120009000500020001,0x1006d002900130009000500020001,0x1006d002900150009000500020001,0x1006d002d00120009000500020001,0x1006d002d00130009000500020001,0x1006d002d00150009000500020001,0x1006d002d0015000d000500020001,0x1006d002d00190009000500020001,0x1006d002d001d0009000500020001,0x1006d002d001d000d000500020001,0x10072003200120009000500020001,0x10075003500150009000500020001,0x1007500350015000d000500020001,0x10079003900190009000500020001,0x1007d002900150009000500020001,0x1007d002d00150009000500020001,0x1007d002d0015000d000500020001,0x1007d002d00190009000500020001,0x1007d002d001d0009000500020001,0x1007d002d001d000d000500020001,0x1007d003500150009000500020001,0x1007d00350015000d000500020001,0x1007d003900190009000500020001,0x1007d003d00150009000500020001,0x1007d003d0015000d000500020001,0x1007d003d00190009000500020001,0x1007d003d001d0009000500020001,_x50,_x51,_x52,_x53,0x100a50049002500120009000500020001,0x100a50049002500130009000500020001,0x100a5004d002500120009000500020001,0x100a5004d002500130009000500020001,0x100a50052002500120009000500020001,0x100a5005500250015000a000500020001,0x100a5005500250015000b000500020001,0x100a9004d002900120009000500020001,0x100a9004d002900130009000500020001,0x100a90052002900120009000500020001,0x100ad0049002500120009000500020001,0x100ad0049002500130009000500020001,0x100ad004d002500120009000500020001,0x100ad004d002500130009000500020001,0x100ad004d002900120009000500020001,0x100ad004d002900130009000500020001,0x100ad004d002d00120009000500020001,0x100ad004d002d00130009000500020001,0x100ad0052002500120009000500020001,0x100ad0052002900120009000500020001,0x100ad0052002d00120009000500020001,0x100ad0065002500120009000500020001,0x100ad0065002500130009000500020001,0x100ad0069002900120009000500020001,0x100ad0069002900130009000500020001,0x100ad006d002500120009000500020001,0x100ad006d002500130009000500020001,0x100ad006d002900120009000500020001,0x100ad006d002900130009000500020001,0x100ad006d002d00120009000500020001,0x100ad006d002d00130009000500020001,0x100b5005500250015000a000500020001,0x100b5005500250015000b000500020001,0x100b5005500350015000a000500020001,0x100b5005500350015000b000500020001,0x100b5006500250015000a000500020001,0x100b5006500250015000b000500020001,0x100b5007500250015000a000500020001,0x100b5007500250015000b000500020001,0x100b5007500350015000a000500020001,0x100b5007500350015000b000500020001,0x100c90049002500120009000500020001,0x100c90049002500130009000500020001,0x100cd0049002500120009000500020001,0x100cd0049002500130009000500020001,0x100cd004d002500120009000500020001,0x100cd004d002500130009000500020001,0x100cd004d002900120009000500020001,0x100cd004d002900130009000500020001,0x100cd004d002d00120009000500020001,0x100cd004d002d00130009000500020001,0x100d20052002500120009000500020001,0x100d20052002900120009000500020001,0x100d20052002d00120009000500020001,0x100d5005500250015000a000500020001,0x100d5005500250015000b000500020001,0x100d5005500350015000a000500020001,0x100d5005500350015000b000500020001,0x100e50065002500130009000500020001,0x100e5006500250015000a000500020001,0x100e5006500250015000b000500020001,0x100e90069002900130009000500020001,0x100ed0049002500120009000500020001,0x100ed0049002500130009000500020001,0x100ed004d002500120009000500020001,0x100ed004d002500130009000500020001,0x100ed004d002900120009000500020001,0x100ed004d002900130009000500020001,0x100ed004d002d00120009000500020001,0x100ed004d002d00130009000500020001,0x100ed0065002500120009000500020001,0x100ed0065002500130009000500020001,0x100ed0069002900120009000500020001,0x100ed0069002900130009000500020001,0x100ed006d002500120009000500020001,0x100ed006d002500130009000500020001,0x100ed006d002900120009000500020001,0x100ed006d002900130009000500020001,0x100ed006d002d00120009000500020001,0x100ed006d002d00130009000500020001,0x100f5005500250015000a000500020001,0x100f5005500250015000b000500020001,0x100f5005500350015000a000500020001,0x100f5005500350015000b000500020001,0x100f5006500250015000a000500020001,0x100f5006500250015000b000500020001,0x100f5007500250015000a000500020001,0x100f5007500250015000b000500020001,0x101250092004d002500120009000500020001,0x101250095004a00250015000a000500020001,0x101290092004d002900120009000500020001,0x1012d0092004d002500120009000500020001,0x1012d0092004d002900120009000500020001,0x1012d0092004d002d00120009000500020001,0x1012d00a50052002500120009000500020001,0x1012d00a90052002900120009000500020001,0x1012d00ad0052002500120009000500020001,0x1012d00ad0052002900120009000500020001,0x1012d00ad0052002d00120009000500020001,0x101350095004a00250015000a000500020001,0x1013500a5004a00250015000a000500020001,0x1013500b5004a00250015000a000500020001,0x1014d0092004d002d00120009000500020001,0x1015200ad0052002500120009000500020001,0x1015200ad0052002900120009000500020001,0x1015200ad0052002d00120009000500020001,0x1015500950055002a0015000a000500020001,0x1015500d50055002a0015000a000500020001,0x1016d00920049002500120009000500020001,0x1016d0092004d002500120009000500020001,0x1016d0092004d002900120009000500020001,0x1016d0092004d002d00120009000500020001,0x101920092004d002500120009000500020001,0x101920092004d002900120009000500020001,0x101920092004d002d00120009000500020001,0x1019500950055002a0015000a000500020001,0x101ad00a50052002500120009000500020001,0x101ad00a90052002900120009000500020001,0x101ad00ad0052002500120009000500020001,0x101ad00ad0052002900120009000500020001,0x101ad00ad0052002d00120009000500020001,0x101b50095004a00250015000a000500020001,0x101b500a5004a00250015000a000500020001,0x101b500b5004a00250015000a000500020001,0x101d500950055002a0015000a000500020001,0x1024a013500b5004a00250015000a000500020001,0x10252012d00ad0052002500120009000500020001,0x10252012d00ad0052002900120009000500020001,0x10252012d00ad0052002d00120009000500020001,0x10255015500aa0055002a0015000a000500020001,0x10292012d0092004d002500120009000500020001,0x10292012d0092004d002900120009000500020001,0x10292012d0092004d002d00120009000500020001,0x10292014d0092004d002d00120009000500020001,0x10292016d0092004d002500120009000500020001,0x10292016d0092004d002900120009000500020001,0x10292016d0092004d002d00120009000500020001,0x102ad015200ad0052002500120009000500020001,0x102ad015200ad0052002900120009000500020001,0x102ad015200ad0052002d00120009000500020001,0x102b5014a0095004a00250015000a000500020001,0x102b5014a00a5004a00250015000a000500020001,0x102b5014a00b5004a00250015000a000500020001,0x102d5012a00950055002a0015000a000500020001
]
private def _jO:List BST:=[
  _h3 [
  0x100020001
],
  _h3 [
  0x1000500020001,_x84,0x1000a000500020001,0x1000b000500020001,0x100120009000500020001,0x100130009000500020001
],
  _h3 [
  _x84,0x1000d000500020001,0x100120009000500020001,0x100130009000500020001,0x100150009000500020001,0x10015000a000500020001,0x10015000b000500020001,0x10015000d000500020001,0x100190009000500020001,0x1001d0009000500020001,0x1002500120009000500020001,0x1002500130009000500020001,0x100250015000a000500020001,0x100250015000b000500020001,0x1002900120009000500020001,0x1002900130009000500020001,0x1002900150009000500020001,0x1002a0015000a000500020001,0x1002d00120009000500020001,0x1002d00130009000500020001,0x1002d00150009000500020001,0x1002d00190009000500020001,0x1002d001d0009000500020001,0x1003200120009000500020001,0x10049002500120009000500020001,0x10049002500130009000500020001,0x1004a00250015000a000500020001,0x1004d002500120009000500020001,0x1004d002500130009000500020001,0x1004d002900120009000500020001,0x1004d002900130009000500020001,0x1004d002d00120009000500020001,0x1004d002d00130009000500020001,0x10052002500120009000500020001,0x10052002900120009000500020001,0x10052002d00120009000500020001,_x50,_x51,_x52,_x53
],
  _h3 [
  _x84,0x100120009000500020001,0x100130009000500020001,0x100150009000500020001,0x100190009000500020001,0x1001d0009000500020001,0x1001d000d000500020001,0x1002500120009000500020001,0x1002500130009000500020001,0x1002900120009000500020001,0x1002900130009000500020001,0x1002900150009000500020001,0x1002d00120009000500020001,0x1002d00130009000500020001,0x1002d00150009000500020001,0x1002d0015000d000500020001,0x1002d00190009000500020001,0x1002d001d0009000500020001,0x1002d001d000d000500020001,0x1003200120009000500020001,0x1003500150009000500020001,0x100350015000a000500020001,0x100350015000b000500020001,0x100350015000d000500020001,0x1003900190009000500020001,0x1003d00150009000500020001,0x1003d0015000d000500020001,0x1003d00190009000500020001,0x1003d001d0009000500020001,0x10049002500120009000500020001,0x10049002500130009000500020001,0x1004d002500120009000500020001,0x1004d002500130009000500020001,0x1004d002900120009000500020001,0x1004d002900130009000500020001,0x1004d002d00120009000500020001,0x1004d002d00130009000500020001,0x10052002500120009000500020001,0x10052002900120009000500020001,0x10052002d00120009000500020001,0x1005500250015000a000500020001,0x1005500250015000b000500020001,0x10055002900150009000500020001,0x10055002a0015000a000500020001,0x10055002d00150009000500020001,0x10055002d0015000d000500020001,0x1005500350015000a000500020001,0x1005500350015000b000500020001,0x10059002d00190009000500020001,0x1005d002900150009000500020001,0x1005d002d00150009000500020001,0x1005d002d0015000d000500020001,0x1005d002d00190009000500020001,0x1005d002d001d0009000500020001,0x1005d003500150009000500020001,0x1005d00350015000d000500020001,0x1005d003900190009000500020001,0x1005d003d00150009000500020001,0x1005d003d0015000d000500020001,0x1005d003d00190009000500020001,0x1005d003d001d0009000500020001,0x10065002500120009000500020001,0x10065002500130009000500020001,0x1006500250015000a000500020001,0x1006500250015000b000500020001,0x10069002900120009000500020001,0x10069002900130009000500020001,0x10069002900150009000500020001,0x1006d002500120009000500020001,0x1006d002500130009000500020001,0x1006d002900120009000500020001,0x1006d002900130009000500020001,0x1006d002900150009000500020001,0x1006d002d00120009000500020001,0x1006d002d00130009000500020001,0x1006d002d00150009000500020001,0x1006d002d00190009000500020001,0x1006d002d001d0009000500020001,0x10072003200120009000500020001,0x1007500250015000a000500020001,0x1007500250015000b000500020001,0x1007d002900150009000500020001,0x1007d002d00150009000500020001,0x1007d002d00190009000500020001,0x1007d002d001d0009000500020001,_x50,_x51,_x52,_x53,0x10095004a00250015000a000500020001,0x100950055002a0015000a000500020001,0x100a50049002500120009000500020001,0x100a50049002500130009000500020001,0x100a5004a00250015000a000500020001,0x100a5004d002500120009000500020001,0x100a5004d002500130009000500020001,0x100a50052002500120009000500020001,0x100a5005500250015000a000500020001,0x100a5005500250015000b000500020001,0x100a9004d002900120009000500020001,0x100a9004d002900130009000500020001,0x100a90052002900120009000500020001,0x100aa0055002a0015000a000500020001,0x100ad0049002500120009000500020001,0x100ad0049002500130009000500020001,0x100ad004d002500120009000500020001,0x100ad004d002500130009000500020001,0x100ad004d002900120009000500020001,0x100ad004d002900130009000500020001,0x100ad004d002d00120009000500020001,0x100ad004d002d00130009000500020001,0x100ad0052002500120009000500020001,0x100ad0052002900120009000500020001,0x100ad0052002d00120009000500020001,0x100ad0065002500120009000500020001,0x100ad0065002500130009000500020001,0x100ad0069002900120009000500020001,0x100ad0069002900130009000500020001,0x100ad006d002500120009000500020001,0x100ad006d002500130009000500020001,0x100ad006d002900120009000500020001,0x100ad006d002900130009000500020001,0x100ad006d002d00120009000500020001,0x100ad006d002d00130009000500020001,0x100b5004a00250015000a000500020001,0x100b5005500250015000a000500020001,0x100b5005500250015000b000500020001,0x100b5006500250015000a000500020001,0x100b5006500250015000b000500020001,0x100b5007500250015000a000500020001,0x100b5007500250015000b000500020001,0x100c90049002500120009000500020001,0x100c90049002500130009000500020001,0x100cd0049002500120009000500020001,0x100cd0049002500130009000500020001,0x100cd004d002500120009000500020001,0x100cd004d002500130009000500020001,0x100cd004d002900120009000500020001,0x100cd004d002900130009000500020001,0x100cd004d002d00120009000500020001,0x100cd004d002d00130009000500020001,0x100d20052002500120009000500020001,0x100d20052002900120009000500020001,0x100d20052002d00120009000500020001,0x100ed0049002500120009000500020001,0x100ed0049002500130009000500020001,0x100ed004d002500120009000500020001,0x100ed004d002500130009000500020001,0x100ed004d002900120009000500020001,0x100ed004d002900130009000500020001,0x100ed004d002d00120009000500020001,0x100ed004d002d00130009000500020001,0x101250092004d002500120009000500020001,0x101250095004a00250015000a000500020001,0x101290092004d002900120009000500020001,0x1012a00950055002a0015000a000500020001,0x1012d0092004d002500120009000500020001,0x1012d0092004d002900120009000500020001,0x1012d0092004d002d00120009000500020001,0x1012d00a50052002500120009000500020001,0x1012d00a90052002900120009000500020001,0x1012d00ad0052002500120009000500020001,0x1012d00ad0052002900120009000500020001,0x1012d00ad0052002d00120009000500020001,0x101350095004a00250015000a000500020001,0x1013500a5004a00250015000a000500020001,0x1013500b5004a00250015000a000500020001,0x1014a0095004a00250015000a000500020001,0x1014a00a5004a00250015000a000500020001,0x1014a00b5004a00250015000a000500020001,0x1014d0092004d002d00120009000500020001,0x1015200ad0052002500120009000500020001,0x1015200ad0052002900120009000500020001,0x1015200ad0052002d00120009000500020001,0x1016d00920049002500120009000500020001,0x1016d0092004d002500120009000500020001,0x1016d0092004d002900120009000500020001,0x1016d0092004d002d00120009000500020001,0x101920092004d002500120009000500020001,0x101920092004d002900120009000500020001,0x101920092004d002d00120009000500020001,0x1024a013500b5004a00250015000a000500020001,0x10252012d00ad0052002500120009000500020001,0x10252012d00ad0052002900120009000500020001,0x10252012d00ad0052002d00120009000500020001,0x10292012d0092004d002500120009000500020001,0x10292012d0092004d002900120009000500020001,0x10292012d0092004d002d00120009000500020001,0x10292014d0092004d002d00120009000500020001,0x10292016d0092004d002500120009000500020001,0x10292016d0092004d002900120009000500020001,0x10292016d0092004d002d00120009000500020001
],
  _d3,
  _d3,
  _d3,
  _d3,
  _d3,
  _d3,
  _d3,
  _d3,
  _d3,
  _d3,
  _d3,
  _d3
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def s0_cover_ok : _bw _d3 _jO _i0 = true := by decide
private def _az:_V:=_ao 1 1 true _d3 _jO
private def _lv:List (_F × List (List Nat)):=_a8 _az
private def _dj:List (List Nat):=[]
private def s1_t0:List Nat:=[
  _x35,_x35,_x35,_x35,_x31,_x31,_x40,_x40,_x31,0x7004100070031002200120001001000040141013100020003,_x31,_x40,_x31,_x35,_x35,_x35,_x35,_x31,_x31,_x40,_x40,_x31,0x7004100070031002200120001001000040141013100020003,_x31,_x40,_x31,_x32,_x32,_x32,_x32,_x32,_x32,_x32,_x32,_x25,_x32,_x32,_x25,_x25,_x25,_x25,_x25
]
private def _kV:List (_F × List (List Nat)):=[
  _bf _az _n1 8,
  _bf _az _n2 4
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _j9 :
    _x _az 722 _lv s1_t0 _dj _kV _dj = true := by decide
private def s1_t1:List Nat:=[
  _x21,_x21,_x22,_x21,_x21,_x4,_x21,_x21,_x21,_x21,_x21,_x21,_x21,_x22,_x22,_x22,_x22,_x21,_x21,_x21,_x21,_x21,_x21,_x21,_x21,_x4,_x4,_x4,_x4
]
private def _kW:List (_F × List (List Nat)):=[
  _bf _az _n1 9,
  _bf _az _n2 4
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _ka :
    _x _az 562 _kV s1_t1 _dj _kW _dj = true := by decide
private def s1_t2:List Nat:=[
  0x10031000100000003,_x33,_x2,_x33,_x33,_x33,_x33,_x33,_x33,_x33,_x33,0x10031000100000003,_x54,0x10031000100000003,_x2,_x33,_x2,_x2,_x2,_x2,_x2,_x54,_x54,_x2,_x54,_x2,_x2,0x8003100010021000200000003,_x2,_x2,_x2,0x8003100010021000200000003,_x2,_x2,_x2,_x2,_x2,_x2,_x2,_x2,_x2,_x4,_x4,_x4,_x4,_x4,_x4,_x4,_x4,_x4,_x4,_x4,_x4,_x4,_x4,_x4,_x4,_x4,_x4,_x4,_x4
]
private def _kX:List (_F × List (List Nat)):=[
  _bf _az _n1 13,
  _bf _az _n2 4
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _kb :
    _x _az 764 _kW s1_t2 _dj _kX _dj = true := by decide
private def s1_t3:List Nat:=[
  _x22,_x28,_x19,_x22,_x22,_x22,_x22,_x55,_x28,_x28,_x28,_x34,_x19,_x19,_x19,_x19,_x34,_x19,_x19,_x19,_x19,_x19,_x19,_x19,_x19,_x19,_x19,_x19,_x19,_x19
]
private def _kY:List (_F × List (List Nat)):=[
  _bf _az _n1 18,
  _bf _az _n2 4
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _kc :
    _x _az 761 _kX s1_t3 _dj _kY _dj = true := by decide
private def s1_t4:List Nat:=[]
private def _kZ:List (_F × List (List Nat)):=[
  _bf _az _n1 29,
  _bf _az _n2 4
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _kd :
    _x _az 591 _kY s1_t4 _dj _kZ _dj = true := by decide
private def s1_t5:List Nat:=[
  _x22,_x10,_x10,_x4,_x10,_x10,_x10,_x22,_x22,_x10,_x10,_x10,_x10,_x10,_x4,_x4,_x4,_x10,_x10,_x36,_x36,_x4,_x4,_x22,_x22,_x10,_x10,_x10,_x10,_x4,_x4,_x10,_x10,_x36,_x10,_x36,_x4,_x22,_x10,_x10,_x4,_x36,_x10,_x10,_x36,_x4,_x36,_x36,_x22,_x10,_x10,_x4,_x10,_x10,_x10,_x2,_x2,_x2,_x2,_x2,_x2,_x2,_x2,_x2,_x7,_x2,_x2,_x7,_x34,_x7,_x2,_x7,_x2,_x2,_x7,_x7,_x2,_x2,_x2,_x2,_x2,_x2,_x2,_x2,_x7,_x7,_x2,_x2,_x7,_x2,_x7,_x7,_x7,_x34,_x7,_x2,_x2,_x7,_x2,_x2,_x2,_x7,_x7,_x7,_x7,_x2,_x7,_x2,_x7,_x7,_x2,_x2,_x7,_x7,_x7,_x7,_x2,_x2,_x2,_x7,_x7,_x7
]
private def _k0:List (_F × List (List Nat)):=[
  _bf _az _n1 31,
  _bf _az _n2 4
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _ke :
    _x _az 542 _kZ s1_t5 _dj _k0 _dj = true := by decide
private def s1_t6:List Nat:=[
  _x4,_x4,_x4,_x4,_x4,_x4,_x4,_x25,_x4,_x4,_x4,_x4,_x4,_x4,_x4,_x4,_x4,_x4,_x4,_x4,_x4,_x4,_x4,_x4,_x4,_x25,_x25,_x25,_x25,_x25,_x4,_x4,_x4,_x4,_x4,_x4,_x4,_x4,_x4,_x4,_x4,_x4,_x4,_x4,_x4,_x4,_x4,_x4,_x4
]
private def _k1:List (_F × List (List Nat)):=[
  _bf _az _n1 35,
  _bf _az _n2 4
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _kf :
    _x _az 671 _k0 s1_t6 _dj _k1 _dj = true := by decide
private def s1_t7:List Nat:=[]
private def _k2:List (_F × List (List Nat)):=[
  _bf _az _n1 40,
  _bf _az _n2 4
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _kg :
    _x _az 652 _k1 s1_t7 _dj _k2 _dj = true := by decide
private def s1_t8:List Nat:=[
  _x22,_x36,_x7,_x22,_x22,_x55,_x28,_x28,_x34,0x60053000d00430026003200020031008600210006001000060153014300020003,_x22,_x22,_x55,_x28,_x28,_x34,0xd0053000600430026003200020031008600210006001000060153014300020003,_x22,_x22,_x55,_x28,_x34,0x3a0053003a004300da0032000b003102720021001d001000060153014300020003,_x28,_x22,_x28,0x60053000d00430027003200020031008600210006001000060153014300020003,_x22,_x28,0xd0053000600430027003200020031008600210006001000060153014300020003,_x22,_x28,0x3a0053003a004300dc0032000b003102720021001b001000060153014300020003,_x7,_x34,0x0,0x0,_x34,0x0,0x0,_x34,0x0,_x7,_x7,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0
]
private def _k3:List (_F × List (List Nat)):=[
  _bf _az _n1 46,
  _bf _az _n2 4
]
private def _ds:List (List Nat):=[[1,2,5,9,23,39,75,183,311,587,1611],[1,2,5,9,23,39,75,183,311,587],[1,2,5,9,23,39,75,167,311,587,1611],[1,2,5,9,23,39,75,167,311,587],[1,2,5,9,23,39,75,151,311,587,1611],[1,2,5,9,23,39,75,151,311,587],[1,2,5,9,23,39,75,151,295,587],[1,2,5,9,23,39,75,183,331,695,1355],[1,2,5,9,23,39,75,183,331,843],[1,2,5,9,23,39,75,183,331,695],[1,2,5,9,23,39,75,183,331],[1,2,5,9,23,39,75,183,311],[1,2,5,9,23,39,75,167,331,695,1355],[1,2,5,9,23,39,75,167,331,843],[1,2,5,9,23,39,75,167,331,695],[1,2,5,9,23,39,75,167,331,679],[1,2,5,9,23,39,75,167,331],[1,2,5,9,23,39,75,167,311],[1,2,5,9,23,39,75,151,331,695,1355],[1,2,5,9,23,39,75,151,331,843],[1,2,5,9,23,39,75,151,331,695],[1,2,5,9,23,39,75,151,331,663],[1,2,5,9,23,39,75,151,331],[1,2,5,9,23,39,75,151,311],[1,2,5,9,23,39,75,151,295],[1,2,5,9,23,39,75,183,439],[1,2,5,9,23,39,75,167,439],[1,2,5,9,23,39,75,167,423],[1,2,5,9,23,39,75,151,439],[1,2,5,9,23,39,75,151,407]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _kh :
    _x _az 858 _k2 s1_t8 _dj _k3 _ds = true := by decide
private def s1_t9:List Nat:=[]
private def _kx:List (_F × List (List Nat)):=[
  _bf _az _n1 60,
  _bf _az _n2 4
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _ki :
    _x _az 947 _k3 s1_t9 _ds _kx _ds = true := by decide
private def _lw:List Nat:=[
  _x5,_x5,_x5,_x5,_x5,_x5,_x5,_x5,_x5,_x5,_x5,_x5,_x5,_x1,_x1,_x1,_x1,_x1,_x1,_x1,_x1,_x1,_x1,_x12,_x12,_x12,_x12,_x1,_x1,_x1,_x1,_x5,_x5,_x5,_x5
]
private def _ky:List (_F × List (List Nat)):=[
  _bf _az ⟨1,2,0,12,[1,2,5,10],[4,8,0,0],[2,2,2,2],[12,9,6,3],[15,11,7,3],[],[]⟩ 20,
  _bf _az _n2 5
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _jP :
    _x _az 922 _kx _lw _ds _ky _ds = true := by decide
private def _lx:List Nat:=[
  _x1,_x1,_x1,_x1,_x1,_x1,_x1,_x1,_x1,_x1,_x1,_x1,_x1,_x1,_x1,_x1,_x1,_x12,_x12,_x12,_x12,_x12,_x12,_x12,_x1,_x12,_x1,_x12,_x1,_x1,_x1,_x1,_x5,_x5,_x5,_x5,_x5,_x5,_x5,_x5,_x5
]
private def _kz:List (_F × List (List Nat)):=[
  _bf _az ⟨1,2,0,12,[1,2,5,10],[4,8,0,0],[2,2,2,2],[12,9,6,3],[15,11,7,3],[],[]⟩ 33,
  _bf _az _n2 5
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _jQ :
    _x _az 950 _ky _lx _ds _kz _ds = true := by decide
private def _ly:List Nat:=[
  _x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0
]
private def _kA:List (_F × List (List Nat)):=[
  _bf _az ⟨1,2,0,12,[1,2,5,11],[12,8,0,0],[1,2,2,1],[12,6,3],[15,7,3],[],[]⟩ 7,
  _bf _az _n2 6
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _jR :
    _x _az 803 _kz _ly _ds _kA _ds = true := by decide
private def _lz:List Nat:=[
  _x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0
]
private def _kB:List (_F × List (List Nat)):=[
  _bf _az ⟨1,2,0,12,[1,2,5,11],[12,8,0,0],[1,2,2,1],[12,6,3],[15,7,3],[],[]⟩ 15,
  _bf _az _n2 6
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _jS :
    _x _az 656 _kA _lz _ds _kB _ds = true := by decide
private def _lA:List Nat:=[
  _x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _jT :
    _x _az 732 _kB _lA _ds [] _ds = true := by decide
private def _d4:BST:=_h3 [
  0x101270097004b002700170009000500020001,0x101370097004b002700170009000500020001,0x1013700a7004b002700170009000500020001,0x1013700b7004b002700170009000500020001,0x1014b0097004b002700170009000500020001,0x1014b00a7004b002700170009000500020001,0x1014b00b7004b002700170009000500020001,0x101970097004b002700170009000500020001,0x101a700a7004b002700170009000500020001,0x101b70097004b002700170009000500020001,0x101b700a7004b002700170009000500020001,0x101b700b7004b002700170009000500020001,0x1024b01270097004b002700170009000500020001,0x1024b01370097004b002700170009000500020001,0x1024b013700a7004b002700170009000500020001,0x1024b013700b7004b002700170009000500020001,0x10297014b0097004b002700170009000500020001,0x102a7014b00a7004b002700170009000500020001,0x102b7014b0097004b002700170009000500020001,0x102b7014b00a7004b002700170009000500020001,0x102b7014b00b7004b002700170009000500020001,0x1034b014b0097004b002700170009000500020001,0x1034b014b00a7004b002700170009000500020001,0x1034b014b00b7004b002700170009000500020001,0x1054b02b7014b0097004b002700170009000500020001,0x1054b02b7014b00a7004b002700170009000500020001,0x1054b02b7014b00b7004b002700170009000500020001,0x1064b024b01370097004b002700170009000500020001,0x1064b024b013700a7004b002700170009000500020001,0x1064b024b013700b7004b002700170009000500020001
]
private def _jU:List BST:=[
  _h3 [
  0x100020001
],
  _h3 [
  _x84
],
  _h3 [
  0x1004b002700170009000500020001
],
  _h3 [
  0x10097004b002700170009000500020001,0x100a7004b002700170009000500020001,0x100b7004b002700170009000500020001,0x101270097004b002700170009000500020001,0x101370097004b002700170009000500020001,0x1013700a7004b002700170009000500020001,0x1013700b7004b002700170009000500020001,0x1014b0097004b002700170009000500020001,0x1014b00a7004b002700170009000500020001,0x1014b00b7004b002700170009000500020001,0x1024b01270097004b002700170009000500020001,0x1024b01370097004b002700170009000500020001,0x1024b013700a7004b002700170009000500020001,0x1024b013700b7004b002700170009000500020001
],
  _d4,
  _d4,
  _d4,
  _d4,
  _d4,
  _d4,
  _d4,
  _d4,
  _d4,
  _d4,
  _d4,
  _d4
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def s1_cover_ok : _bw _d4 _jU _ds = true := by decide
private def _ar:_V:=_ao 1 2 true _d4 _jU
private def _lB:List (_F × List (List Nat)):=_a8 _ar
private def _bF:List (List Nat):=[]
private def s2_t0:List Nat:=[
  _x22,_x23,_x23,_x23,_x23,_x23,_x23,_x23,_x30,_x30,_x23,_x30,_x23,_x30,_x30,_x23,_x23,_x30,_x37,_x37,_x37,_x37,_x23,_x47,_x3,_x24,_x18,_x3,_x47,0x100460001000100320003002100020001003200030021000200000003,_x27,_x38,_x3,0x10032000100210002000100320001002100020001003200010021000200000003,_x27
]
private def _k4:List (_F × List (List Nat)):=[
  _bf _ar _n0 18,
  _bf _ar _n1 42,
  _bf _ar _n2 4
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _kj :
    _x _ar 931 _lB s2_t0 _bF _k4 _bF = true := by decide
private def s2_t1:List Nat:=[
  _x3,_x24,0x100460001000100320003002100020001003200030021000200000003,_x27,_x38,0x10056000100000003,_x11,_x6,_x11,_x11,_x29,_x29,_x6,_x11,_x9,_x14,_x6,_x11,0x100320003002100020001003200030021000200000003,_x29,_x48,_x16,_x48,_x16,_x22,_x23,_x23,_x30,_x23,_x23
]
private def _k5:List (_F × List (List Nat)):=[
  _bf _ar _n0 36,
  _bf _ar _n1 42,
  _bf _ar _n2 4
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _kk :
    _x _ar 802 _k4 s2_t1 _bF _k5 _bF = true := by decide
private def s2_t2:List Nat:=[
  _x45,_x42,_x15,_x45,0x10046000100010064000100010054000100000003,_x15,_x15,_x15,_x15,_x45,_x45,_x42,_x15,_x15,_x15,_x14,_x42,_x9,_x14
]
private def _k6:List (_F × List (List Nat)):=[
  _bf _ar _n0 51,
  _bf _ar _n1 42,
  _bf _ar _n2 4
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _kl :
    _x _ar 937 _k5 s2_t2 _bF _k6 _bF = true := by decide
private def s2_t3:List Nat:=[
  _x17,_x15,_x15,_x15,_x15,_x15,_x15,_x9,_x14
]
private def _k7:List (_F × List (List Nat)):=[
  _bf _ar _n0 83,
  _bf _ar _n1 42,
  _bf _ar _n2 4
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _km :
    _x _ar 891 _k6 s2_t3 _bF _k7 _bF = true := by decide
private def s2_t4:List Nat:=[
  _x6,_x29,_x11,_x6,_x29,_x11,_x13,_x11,_x6,0x1004600010001005600010001003200030021000200000003,_x16,_x29,_x11,_x13,_x11,_x29,_x11,_x16,_x13,_x11,_x16,_x17,_x3,_x18,_x17,_x3
]
private def _k8:List (_F × List (List Nat)):=[
  _bf _ar _n0 88,
  _bf _ar _n1 42,
  _bf _ar _n2 4
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _kn :
    _x _ar 917 _k7 s2_t4 _bF _k8 _bF = true := by decide
private def s2_t5:List Nat:=[
  _x6,_x6,_x13,_x13,_x9,_x6,_x13,0x100340001000100340001000100460001000100320002002100020001003200020021000200000003,_x26,_x26,0x100340001000100340001000100460001000100320002002100020001003200020021000200000003,_x26,_x26,_x39,0x1003400010001003400010001005600010001003200030021000200000003,_x20,_x39,_x20,_x20,0x100340001000100340001000100320002002100020001003200020021000200000003,_x39,0x100340001000100340001000100320004002100020001003200040021000200000003,_x20,_x20,_x20,_x20,0x100340001000100340001000100320004002100020001003200040021000200000003,_x20,_x17,_x3,_x3,_x18
]
private def _k9:List (_F × List (List Nat)):=[
  _bf _ar _n0 97,
  _bf _ar _n1 42,
  _bf _ar _n2 4
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _ko :
    _x _ar 920 _k8 s2_t5 _bF _k9 _bF = true := by decide
private def s2_t6:List Nat:=[
  _x3,_x29,_x6,_x9,_x6,_x47,_x27,0x10032000100210002000100320001002100020001003200010021000200000003,_x47,_x3,_x18,_x27,_x38,_x3,_x24,_x48,_x16,_x13,_x16,_x48,_x16,_x3,_x24,_x13,_x16,_x13,_x16,_x13,_x16,0x10056000100000003,_x11,_x6,_x11,_x9,_x14,_x6,_x11
]
private def _la:List (_F × List (List Nat)):=[
  _bf _ar _n0 107,
  _bf _ar _n1 42,
  _bf _ar _n2 4
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _kp :
    _x _ar 931 _k9 s2_t6 _bF _la _bF = true := by decide
private def s2_t7:List Nat:=[
  _x17,_x3,_x18,_x3,_x18,_x17,_x17,_x17,_x17,_x3,_x3
]
private def _lb:List (_F × List (List Nat)):=[
  _bf _ar _n0 114,
  _bf _ar _n1 42,
  _bf _ar _n2 4
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _kq :
    _x _ar 859 _la s2_t7 _bF _lb _bF = true := by decide
private def s2_t8:List Nat:=[
  _x6,_x13,_x6,_x6,_x13,_x6,_x9,_x6,_x13,_x9,_x6,_x17,_x17,_x3,_x18,_x17,_x3,_x6,_x6,_x9,_x6
]
private def _lc:List (_F × List (List Nat)):=[
  _bf _ar _n0 145,
  _bf _ar _n1 42,
  _bf _ar _n2 4
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _kr :
    _x _ar 865 _lb s2_t8 _bF _lc _bF = true := by decide
private def s2_t9:List Nat:=[]
private def _kC:List (_F × List (List Nat)):=[
  _bf _ar _n0 155,
  _bf _ar _n1 42,
  _bf _ar _n2 4
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _ks :
    _x _ar 938 _lc s2_t9 _bF _kC _bF = true := by decide
private def _lC:List Nat:=[
  _x45,_x42,_x45,_x3,_x18,_x45,_x45,_x42,_x24,_x3,_x24,_x11,_x42,_x6,_x11,_x14,_x42,_x14,_x42,_x14,_x42,_x9,_x14,_x9,_x14,_x9,_x14
]
private def _kD:List (_F × List (List Nat)):=[
  _bf _ar _n0 166,
  _bf _ar _n1 42,
  _bf _ar _n2 4
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _jV :
    _x _ar 875 _kC _lC _bF _kD _bF = true := by decide
private def _lD:List Nat:=[]
private def _kE:List (_F × List (List Nat)):=[
  _bf _ar _n0 193,
  _bf _ar _n1 42,
  _bf _ar _n2 4
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _jW :
    _x _ar 932 _kD _lD _bF _kE _bF = true := by decide
private def _lE:List Nat:=[
  _x17,_x3,_x18,_x3,_x24,_x6,_x11,_x9,_x14,_x9,_x14,_x9,_x14
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _jX :
    _x _ar 935 _kE _lE _bF [] _bF = true := by decide
private theorem _jY:_bF=[]:=rfl
set_option maxHeartbeats 1600000 in
theorem s0_run : ∃ steps tape, _q _hN steps (_a8 _hN) tape [] = some ([], [], _i0) := by
 have h0:=(FE._l _ _ _ _ _ _ _).mp _j6
 have h1:=FE._B _ _ _ _ _ _ _ _ _ _ _ h0 ((FE._l _ _ _ _ _ _ _).mp _j7)
 have h2:=FE._B _ _ _ _ _ _ _ _ _ _ _ h1 ((FE._l _ _ _ _ _ _ _).mp _j8)
 exact ⟨_,_,h2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def s0_next_le16 : PB._aN 1 1 _i0 = true := by decide
set_option maxHeartbeats 1600000 in
theorem s1_run : ∃ steps tape, _q _az steps (_a8 _az) tape [] = some ([], [], _ds) := by
 have h0:=(FE._l _ _ _ _ _ _ _).mp _j9
 have h1:=FE._B _ _ _ _ _ _ _ _ _ _ _ h0 ((FE._l _ _ _ _ _ _ _).mp _ka)
 have h2:=FE._B _ _ _ _ _ _ _ _ _ _ _ h1 ((FE._l _ _ _ _ _ _ _).mp _kb)
 have h3:=FE._B _ _ _ _ _ _ _ _ _ _ _ h2 ((FE._l _ _ _ _ _ _ _).mp _kc)
 have h4:=FE._B _ _ _ _ _ _ _ _ _ _ _ h3 ((FE._l _ _ _ _ _ _ _).mp _kd)
 have h5:=FE._B _ _ _ _ _ _ _ _ _ _ _ h4 ((FE._l _ _ _ _ _ _ _).mp _ke)
 have h6:=FE._B _ _ _ _ _ _ _ _ _ _ _ h5 ((FE._l _ _ _ _ _ _ _).mp _kf)
 have h7:=FE._B _ _ _ _ _ _ _ _ _ _ _ h6 ((FE._l _ _ _ _ _ _ _).mp _kg)
 have h8:=FE._B _ _ _ _ _ _ _ _ _ _ _ h7 ((FE._l _ _ _ _ _ _ _).mp _kh)
 have h9:=FE._B _ _ _ _ _ _ _ _ _ _ _ h8 ((FE._l _ _ _ _ _ _ _).mp _ki)
 have h10:=FE._B _ _ _ _ _ _ _ _ _ _ _ h9 ((FE._l _ _ _ _ _ _ _).mp _jP)
 have h11:=FE._B _ _ _ _ _ _ _ _ _ _ _ h10 ((FE._l _ _ _ _ _ _ _).mp _jQ)
 have h12:=FE._B _ _ _ _ _ _ _ _ _ _ _ h11 ((FE._l _ _ _ _ _ _ _).mp _jR)
 have h13:=FE._B _ _ _ _ _ _ _ _ _ _ _ h12 ((FE._l _ _ _ _ _ _ _).mp _jS)
 have h14:=FE._B _ _ _ _ _ _ _ _ _ _ _ h13 ((FE._l _ _ _ _ _ _ _).mp _jT)
 exact ⟨_,_,h14⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def s1_next_le16 : PB._aN 1 2 _ds = true := by decide
set_option maxHeartbeats 1600000 in
theorem s2_run : ∃ steps tape, _q _ar steps (_a8 _ar) tape [] = some ([], [], []) := by
 have h0:=(FE._l _ _ _ _ _ _ _).mp _kj
 have h1:=FE._B _ _ _ _ _ _ _ _ _ _ _ h0 ((FE._l _ _ _ _ _ _ _).mp _kk)
 have h2:=FE._B _ _ _ _ _ _ _ _ _ _ _ h1 ((FE._l _ _ _ _ _ _ _).mp _kl)
 have h3:=FE._B _ _ _ _ _ _ _ _ _ _ _ h2 ((FE._l _ _ _ _ _ _ _).mp _km)
 have h4:=FE._B _ _ _ _ _ _ _ _ _ _ _ h3 ((FE._l _ _ _ _ _ _ _).mp _kn)
 have h5:=FE._B _ _ _ _ _ _ _ _ _ _ _ h4 ((FE._l _ _ _ _ _ _ _).mp _ko)
 have h6:=FE._B _ _ _ _ _ _ _ _ _ _ _ h5 ((FE._l _ _ _ _ _ _ _).mp _kp)
 have h7:=FE._B _ _ _ _ _ _ _ _ _ _ _ h6 ((FE._l _ _ _ _ _ _ _).mp _kq)
 have h8:=FE._B _ _ _ _ _ _ _ _ _ _ _ h7 ((FE._l _ _ _ _ _ _ _).mp _kr)
 have h9:=FE._B _ _ _ _ _ _ _ _ _ _ _ h8 ((FE._l _ _ _ _ _ _ _).mp _ks)
 have h10:=FE._B _ _ _ _ _ _ _ _ _ _ _ h9 ((FE._l _ _ _ _ _ _ _).mp _jV)
 have h11:=FE._B _ _ _ _ _ _ _ _ _ _ _ h10 ((FE._l _ _ _ _ _ _ _).mp _jW)
 have h12:=FE._B _ _ _ _ _ _ _ _ _ _ _ h11 ((FE._l _ _ _ _ _ _ _).mp _jX)
 rw [_jY] at h12
 exact ⟨_,_,h12⟩
end FC
theorem OMA.solution : OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1.H2 := PF.fast_leaf1_sound _ _ _ _ _ _ FC.s0_run FC.s0_cover_ok FC.s0_next_le16 FC.s1_run FC.s1_cover_ok FC.s1_next_le16 FC.s2_run
