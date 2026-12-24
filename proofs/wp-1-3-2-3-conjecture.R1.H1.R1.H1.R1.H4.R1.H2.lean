import OMAReductions.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1_H4_R1
namespace PB
def _w (m:Nat):Nat :=
 (Nat.land m 1)+(Nat.land (Nat.shiftRight m 1) 1)+(Nat.land (Nat.shiftRight m 2) 1)+(Nat.land (Nat.shiftRight m 3) 1) +
 (Nat.land (Nat.shiftRight m 4) 1)+(Nat.land (Nat.shiftRight m 5) 1)+(Nat.land (Nat.shiftRight m 6) 1)+(Nat.land (Nat.shiftRight m 7) 1) +
 (Nat.land (Nat.shiftRight m 8) 1)+(Nat.land (Nat.shiftRight m 9) 1)+(Nat.land (Nat.shiftRight m 10) 1)+(Nat.land (Nat.shiftRight m 11) 1) +
 (Nat.land (Nat.shiftRight m 12) 1)+(Nat.land (Nat.shiftRight m 13) 1)+(Nat.land (Nat.shiftRight m 14) 1)+(Nat.land (Nat.shiftRight m 15) 1)
def _b:List Nat → Nat → Nat
 | [],_ => 0
 | x :: _,0 => x
 | _ :: xs,i+1 => _b xs i
private theorem _jO : @Eq (List Nat → Nat → Nat) (_b) (fun l i => List.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun x _ ih j => Nat.rec (motive := fun _ => Nat) x (fun k _ => ih k) j) l i) := by funext l i; induction l generalizing i with | nil => rfl | cons x xs ih => cases i with | zero => rfl | succ i => simp only [_b, ih]
def _iC:List Nat → List Nat → Bool
 | [],[] => true
 | x :: xs,y :: ys => Nat.beq x y && _iC xs ys
 | _,_ => false
private theorem _jx:@Eq (List Nat → List Nat → Bool) (_iC) (fun a b =>
  List.rec (motive:=fun _ => List Nat → Bool)
    (fun b => match b with | [] => true | _ :: _ => false)
    (fun x _ ih b => match b with | [] => false | y :: ys => Nat.beq x y && ih ys) a b) := by funext a b; induction a generalizing b with | nil => cases b <;> rfl | cons x xs ih => cases b <;> simp only [_iC, ih]
def _bD (x:List Nat):List (List Nat) → Bool
 | [] => false
 | y :: ys => if _iC x y then true else _bD x ys
private theorem _iD : @Eq (List Nat → List (List Nat) → Bool) (_bD) (fun x ys => List.rec (motive := fun _ => Bool) false (fun y _ ih => if _iC x y then true else ih) ys) := by funext x ys; induction ys with | nil => rfl | cons y ys ih => simp only [_bD, ih]
def _a7 (x:Nat):List Nat → List Nat
 | [] => [x]
 | y :: ys =>
  if Nat.beq x y then y :: ys
  else if Nat.ble x y then x :: y :: ys
  else y :: _a7 x ys
private theorem _ig : @Eq (Nat → List Nat → List Nat) (_a7) (fun x ys => List.rec (motive := fun _ => List Nat) [x] (fun y ys ih => if Nat.beq x y then y :: ys else if Nat.ble x y then x :: y :: ys else y :: ih) ys) := by funext x ys; induction ys with | nil => rfl | cons y ys ih => simp only [_a7, ih]
def _ai:List Nat → List Nat
 | [] => []
 | x :: xs => _a7 x (_ai xs)
private theorem _i2 : @Eq (List Nat → List Nat) (_ai) (fun xs => List.rec (motive := fun _ => List Nat) [] (fun x _ ih => _a7 x ih) xs) := by funext xs; induction xs with | nil => rfl | cons x xs ih => simp only [_ai, ih]
def _ag (mask:Nat):Nat → List Nat → List (Nat × Nat)
 | _,[] => []
 | i,b :: bs =>
  if Nat.beq (Nat.land (Nat.shiftRight mask i) 1) 1 then
   (i,b) :: _ag mask (i+1) bs
  else _ag mask (i+1) bs
private theorem _gS : @Eq (Nat → Nat → List Nat → List (Nat × Nat)) (_ag) (fun mask i bs => List.rec (motive := fun _ => Nat → List (Nat × Nat)) (fun _ => []) (fun b _ ih j => if Nat.beq (Nat.land (Nat.shiftRight mask j) 1) 1 then (j, b) :: ih (j + 1) else ih (j + 1)) bs i) := by funext mask i bs; induction bs generalizing i with | nil => rfl | cons b bs ih => simp only [_ag, ih]
def _au:List (Nat × Nat) → Bool
 | [] => true
 | (a,ba) :: rest =>
  (rest.all fun (b,bb) =>
   Nat.beq (Nat.land (Nat.shiftRight bb a) 1) 1 ||
   Nat.beq (Nat.land (Nat.shiftRight ba b) 1) 1) &&
  _au rest
private theorem _hb:@Eq (List (Nat × Nat) → Bool) (_au) (fun ps =>
  List.rec (motive:=fun _ => Bool) true
    (fun (a,ba) rest ih =>
      (rest.all fun (b,bb) =>
        Nat.beq (Nat.land (Nat.shiftRight bb a) 1) 1 ||
        Nat.beq (Nat.land (Nat.shiftRight ba b) 1) 1) && ih) ps) := by funext ps; induction ps with | nil => rfl | cons p ps ih => rcases p with ⟨a, ba⟩; simp only [_au, ih]
def _D (below:List Nat) (mask:Nat):Bool :=
 _au (_ag mask 0 below)
def _m:Nat → Nat → List Nat
 | 0,_ => []
 | k+1,s => s :: _m k (s+1)
private theorem _i3 : @Eq (Nat → Nat → List Nat) (_m) (fun k s => Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => []) (fun _ ih s => s :: ih (s + 1)) k s) := by funext k s; induction k generalizing s with | zero => rfl | succ k ih => simp only [_m, ih]
def _a2:List Nat → Nat → Nat → List Nat
 | [],_,_ => []
 | x :: xs,0,mask => Nat.lor x mask :: xs
 | x :: xs,i+1,mask => x :: _a2 xs i mask
private theorem _jo : @Eq (List Nat → Nat → Nat → List Nat) (_a2) (fun l i mask => List.rec (motive := fun _ => Nat → List Nat) (fun _ => []) (fun x xs ih j => Nat.rec (motive := fun _ => List Nat) (Nat.lor x mask :: xs) (fun k _ => x :: ih k) j) l i) := by funext l i mask; induction l generalizing i with | nil => rfl | cons x xs ih => cases i with | zero => rfl | succ i => simp only [_a2, ih]
def _az (rB s0 s1 s2 _g:Nat) (below:List Nat):List Nat :=
 let _jl := (Nat.shiftLeft 1 _g) - 1
 let req0 := (_m _g 0).map fun v =>
  Nat.xor (Nat.land (_b below v) _jl) (Nat.shiftLeft 1 v)
 let req1 := if Nat.ble 2 _g then _a2 req0 1 1 else req0
 let req2 := if Nat.beq s0 3 && Nat.ble 3 _g then _a2 req1 2 2 else req1
 let req3 := if Nat.ble 1 rB then
  let lim1 := if Nat.ble _g (s0 + s1) then _g else s0 + s1
  (_m (lim1 - (s0+1)) (s0+1)).foldl (fun acc v =>
   let mv  := Nat.xor (_b below v) (Nat.shiftLeft 1 v)
   let mv1 := Nat.xor (_b below (v - 1)) (Nat.shiftLeft 1 (v - 1))
   if Nat.beq mv mv1 then _a2 acc v (Nat.shiftLeft 1 (v - 1)) else acc) req2
 else req2
 if Nat.ble 2 rB then
  let lim2 := if Nat.ble _g (s0 + s1 + s2) then _g else s0 + s1 + s2
  (_m (lim2 - (s0+s1+1)) (s0+s1+1)).foldl (fun acc v =>
   let mv  := Nat.xor (_b below v) (Nat.shiftLeft 1 v)
   let mv1 := Nat.xor (_b below (v - 1)) (Nat.shiftLeft 1 (v - 1))
   if Nat.beq mv mv1 then _a2 acc v (Nat.shiftLeft 1 (v - 1)) else acc) req3
 else req3
def _aV:Nat → Nat → List Nat → Nat → List (List Nat)
 | 0,_,_,_ => [[]]
 | fuel+1,b,req,_A =>
  (_m b 0).flatMap fun v =>
   let rv := _b req v
   if Nat.beq (Nat.land (Nat.shiftRight _A v) 1) 0 && Nat.beq (Nat.land _A rv) rv then
    (_aV fuel b req (Nat.lor _A (Nat.shiftLeft 1 v))).map (fun p => v :: p)
   else []
private theorem _i4:@Eq (Nat → Nat → List Nat → Nat → List (List Nat)) (_aV) (fun fuel b req _A =>
  Nat.rec (motive:=fun _ => Nat → List (List Nat)) (fun _ => [[]])
    (fun _ ih _A =>
      (_m b 0).flatMap fun v =>
        let rv := _b req v
        if Nat.beq (Nat.land (Nat.shiftRight _A v) 1) 0 && Nat.beq (Nat.land _A rv) rv then
          (ih (Nat.lor _A (Nat.shiftLeft 1 v))).map (fun p => v :: p)
        else []) fuel _A) := by funext fuel b req _A; induction fuel generalizing _A with | zero => rfl | succ fuel ih => simp only [_aV, ih]
def _aZ (_X _cX:Nat):Nat → List Nat → List Nat
 | _,[] => []
 | v,bv :: bs =>
  if Nat.ble (v+1) _X || !Nat.beq (Nat.land bv _cX) _cX then
   v :: _aZ _X _cX (v+1) bs
  else _aZ _X _cX (v+1) bs
private theorem _iE:@Eq (Nat → Nat → Nat → List Nat → List Nat) (_aZ) (fun _X _cX v bs =>
  List.rec (motive:=fun _ => Nat → List Nat) (fun _ => [])
    (fun bv _ ih w =>
      if Nat.ble (w + 1) _X || !Nat.beq (Nat.land bv _cX) _cX then w :: ih (w + 1) else ih (w + 1)) bs v) := by funext _X _cX v bs; induction bs generalizing v with | nil => rfl | cons bv bs ih => simp only [_aZ, ih]
def _br (bv:Nat):Nat → List Nat → Nat → Nat
 | _,[],acc => acc
 | idx,_jP :: rest,acc =>
  let acc' := if Nat.beq (Nat.land (Nat.shiftRight bv _jP) 1) 1 then
   Nat.lor acc (Nat.shiftLeft 1 idx)
  else acc
  _br bv (idx+1) rest acc'
private theorem _i5 : @Eq (Nat → Nat → List Nat → Nat → Nat) (_br) (fun bv idx ls acc => List.rec (motive := fun _ => Nat → Nat → Nat) (fun _ a => a) (fun _jP _ ih i a => ih (i + 1) (if Nat.beq (Nat.land (Nat.shiftRight bv _jP) 1) 1 then Nat.lor a (Nat.shiftLeft 1 i) else a)) ls idx acc) := by funext bv idx ls acc; induction ls generalizing idx acc with | nil => rfl | cons _jP rest ih => simp only [_br, ih]
def _ad (_X:Nat) (below:List Nat):List Nat :=
 let _cX := (Nat.shiftLeft 1 _X) - 1
 let keep := _aZ _X _cX 0 below
 keep.map fun _kf => _br (_b below _kf) 0 keep 0
def _ec (leafKind inc0 inc1:Nat):Bool :=
 if Nat.beq leafKind 3 then Nat.ble inc0 3 && Nat.ble inc1 3
 else if Nat.beq leafKind 4 then Nat.ble inc0 4 && Nat.ble inc1 4 && (Nat.ble 4 inc0 || Nat.ble 4 inc1)
 else if Nat.beq leafKind 5 then Nat.ble 5 inc0 || Nat.ble 5 inc1
 else true
def _bI (rB depth leafKind:Nat) (_j:List Nat):Bool :=
 if Nat.beq rB 0 || !Nat.beq depth 0 || Nat.beq leafKind 0 then true
 else
  let sz := _j.length
  if Nat.beq leafKind 1 then Nat.ble sz 2
  else if Nat.beq leafKind 2 then Nat.beq sz 3 && _j.all (fun m => !Nat.beq (Nat.land m 3) 3)
  else Nat.beq sz 3 && _j.any (fun m => Nat.beq (Nat.land m 3) 3)
def _v (u v:Nat):List Nat → Bool
 | [] => false
 | x :: xs =>
  if Nat.beq x u then xs.any (Nat.beq v)
  else if Nat.beq x v then false
  else _v u v xs
private theorem _hc : @Eq (Nat → Nat → List Nat → Bool) (_v) (fun u v xs => List.rec (motive := fun _ => Bool) false (fun x xs ih => if Nat.beq x u then xs.any (Nat.beq v) else if Nat.beq x v then false else ih) xs) := by funext u v xs; induction xs with | nil => rfl | cons x xs ih => simp only [_v, ih]
def _aW (full:Nat) (below _s _aJ:List Nat):List Nat → Bool
 | [] => true
 | u :: rest =>
  (rest.all fun v =>
   if Nat.beq (Nat.land (Nat.shiftRight (_b below v) u) 1) 1 then true
   else
    let dm := Nat.land (_b _s v) (Nat.xor full (_b _s u))
    let dp := Nat.land (_b _aJ u) (Nat.xor full (_b _aJ v))
    Nat.ble 2 (_w dm+_w dp) &&
    !(Nat.beq dm 0 && _D below dp) &&
    !(Nat.beq dp 0 && _D below dm)) &&
  _aW full below _s _aJ rest
private theorem _gT:@Eq (Nat → List Nat → List Nat → List Nat → List Nat → Bool) (_aW) (fun full below _s _aJ ps =>
  List.rec (motive:=fun _ => Bool) true
    (fun u rest ih =>
      (rest.all fun v =>
        if Nat.beq (Nat.land (Nat.shiftRight (_b below v) u) 1) 1 then true
        else
          let dm := Nat.land (_b _s v) (Nat.xor full (_b _s u))
          let dp := Nat.land (_b _aJ u) (Nat.xor full (_b _aJ v))
          Nat.ble 2 (_w dm+_w dp) &&
          !(Nat.beq dm 0 && _D below dp) &&
          !(Nat.beq dp 0 && _D below dm)) && ih) ps) := by funext full below _s _aJ ps; induction ps with | nil => rfl | cons u rest ih => simp only [_aW, ih]
def _a3 (im:Nat):List Nat → Option (List Nat)
  | [] => some []
  | c :: cs =>
    let c' := c + Nat.land im 1
    if Nat.ble 7 c' then none
    else match _a3 (Nat.shiftRight im 1) cs with
      | none => none
      | some rs => some (c' :: rs)
private theorem _iS:@Eq (Nat → List Nat → Option (List Nat)) (_a3) (fun im cs =>
  List.rec (motive:=fun _ => Nat → Option (List Nat)) (fun _ => some [])
    (fun c _ ih im =>
      let c' := c + Nat.land im 1
      if Nat.ble 7 c' then none
      else match ih (Nat.shiftRight im 1) with | none => none | some rs => some (c' :: rs)) cs im) := by funext im cs; induction cs generalizing im with | nil => rfl | cons c cs ih => simp only [_a3, ih]
def _bu (m bit:Nat):List Nat → List Nat
 | [] => []
 | o :: os =>
  let o' := if Nat.beq (Nat.land m 1) 1 then Nat.lor o bit else o
  o' :: _bu (Nat.shiftRight m 1) bit os
private theorem _iT : @Eq (Nat → Nat → List Nat → List Nat) (_bu) (fun m bit os => List.rec (motive := fun _ => Nat → List Nat) (fun _ => []) (fun o _ ih m => (if Nat.beq (Nat.land m 1) 1 then Nat.lor o bit else o) :: ih (Nat.shiftRight m 1)) os m) := by funext m bit os; induction os generalizing m with | nil => rfl | cons o os ih => simp only [_bu, ih]
def _aG (pa bit mv im:Nat):List Nat → List Nat → (List Nat × List Nat)
 | [],_ => ([],[])
 | _,[] => ([],[])
 | rp :: rps,pd :: pds =>
  let (_hd, _he) := _aG pa bit mv im rps pds
  if Nat.beq (Nat.land rp pa) pa && Nat.ble rp (2 * pa) && Nat.beq (Nat.land im rp) rp then
   (Nat.lor rp bit :: _hd,Nat.lor pd mv :: _he)
  else (_hd,_he)
private theorem _hJ:@Eq (Nat → Nat → Nat → Nat → List Nat → List Nat → (List Nat × List Nat)) (_aG) (fun pa bit mv im rps pds =>
  List.rec (motive:=fun _ => List Nat → List Nat × List Nat) (fun _ => ([],[]))
    (fun rp _ ih pds =>
      match pds with
      | [] => ([],[])
      | pd :: pds =>
        let (_hd, _he) := ih pds
        if Nat.beq (Nat.land rp pa) pa && Nat.ble rp (2 * pa) && Nat.beq (Nat.land im rp) rp then
          (Nat.lor rp bit :: _hd,Nat.lor pd mv :: _he)
        else (_hd, _he)) rps pds) := by funext pa bit mv im rps pds; induction rps generalizing pds with | nil => rfl | cons rp rps ih => cases pds <;> simp only [_aG, ih]
def _J (bit mv im:Nat) :
  Nat → List Nat → List Nat → List Nat → List Nat → List Nat →
  (List Nat × List Nat × List Nat × List Nat)
 | _,[],rps,pds,trs,tds => (rps,pds,trs,tds)
 | a,ba :: bs,rps,pds,trs,tds =>
  if Nat.beq (Nat.land (Nat.shiftRight im a) 1) 0 then
   _J bit mv im (a+1) bs rps pds trs tds
  else
   let pa := Nat.shiftLeft 1 a
   let (_ki, _jy) := _aG pa bit mv im rps pds
   _J bit mv im (a+1) bs
    (Nat.lor pa bit :: rps) (Nat.lor ba mv :: pds) (_ki ++ trs) (_jy ++ tds)
private theorem _fu:@Eq (Nat → Nat → Nat → Nat → List Nat → List Nat → List Nat → List Nat → List Nat → (List Nat × List Nat × List Nat × List Nat)) (_J) (fun bit mv im a bs rps pds trs tds =>
    List.rec (motive:=fun _ => Nat → List Nat → List Nat → List Nat → List Nat → List Nat × List Nat × List Nat × List Nat)
      (fun _ rps pds trs tds => (rps,pds,trs,tds))
      (fun ba _ ih a rps pds trs tds =>
        if Nat.beq (Nat.land (Nat.shiftRight im a) 1) 0 then ih (a+1) rps pds trs tds
        else
          let pa := Nat.shiftLeft 1 a
          let (_ki, _jy) := _aG pa bit mv im rps pds
          ih (a + 1) (Nat.lor pa bit :: rps) (Nat.lor ba mv :: pds) (_ki ++ trs) (_jy ++ tds)) bs a rps pds trs tds) := by funext bit mv im a bs rps pds trs tds; induction bs generalizing a rps pds trs tds with | nil => rfl | cons ba bs ih => simp only [_J, ih]
def _W (n full:Nat) :
  Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Nat →
  (List Nat × List Nat × List Nat × List Nat × List Nat × List Nat)
 | _,[],nb,no,rps,pds,trs,tds => (nb,no,rps,pds,trs,tds)
 | r,m :: ms,nb,no,rps,pds,trs,tds =>
  let vid := n + r
  let bit := Nat.shiftLeft 1 vid
  let mv := Nat.lor m bit
  let im := Nat.lor (Nat.xor full m) (Nat.shiftLeft ((Nat.shiftLeft 1 r) - 1) n)
  let (rps', pds', trs', tds') := _J bit mv im 0 nb rps pds trs tds
  let no' := _bu m bit (no.take n) ++ (no.drop n) ++ [0]
  let nb' := nb ++ [mv]
  _W n full (r+1) ms nb' no' rps' pds' trs' tds'
private theorem _hW:@Eq (Nat → Nat → Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Nat → (List Nat × List Nat × List Nat × List Nat × List Nat × List Nat)) (_W) (fun n full r ms nb no rps pds trs tds =>
    List.rec (motive:=fun _ => Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Nat × List Nat × List Nat × List Nat × List Nat × List Nat)
      (fun _ nb no rps pds trs tds => (nb,no,rps,pds,trs,tds))
      (fun m _ ih r nb no rps pds trs tds =>
        let vid := n + r
        let bit := Nat.shiftLeft 1 vid
        let mv := Nat.lor m bit
        let im := Nat.lor (Nat.xor full m) (Nat.shiftLeft ((Nat.shiftLeft 1 r) - 1) n)
        let (rps', pds', trs', tds') := _J bit mv im 0 nb rps pds trs tds
        let no' := _bu m bit (no.take n) ++ (no.drop n) ++ [0]
        let nb' := nb ++ [mv]
        ih (r + 1) nb' no' rps' pds' trs' tds') ms r nb no rps pds trs tds) := by funext n full r ms nb no rps pds trs tds; induction ms generalizing r nb no rps pds trs tds with | nil => rfl | cons m ms ih => simp only [_W, ih]
def _u (rem:Nat):List Nat → Bool
 | [] => false
 | rp :: rps => if Nat.beq (Nat.land rem rp) rp then true else _u rem rps
private theorem _iF : @Eq (Nat → List Nat → Bool) (_u) (fun rem rps => List.rec (motive := fun _ => Bool) false (fun rp _ ih => if Nat.beq (Nat.land rem rp) rp then true else ih) rps) := by funext rem rps; induction rps with | nil => rfl | cons rp rps ih => simp only [_u, ih]
def _bJ:List Nat → List (List Nat)
 | [] => []
 | a :: as_ => (a :: as_).map (fun b => [a,b]) ++ _bJ as_
private theorem _i6 : @Eq (List Nat → List (List Nat)) (_bJ) (fun xs => List.rec (motive := fun _ => List (List Nat)) [] (fun a as_ ih => (a :: as_).map (fun b => [a, b]) ++ ih) xs) := by funext xs; induction xs with | nil => rfl | cons a as_ ih => simp only [_bJ, ih]
def _bf (a:Nat):List Nat → List (List Nat)
 | [] => []
 | b :: bs => (b :: bs).map (fun c => [a,b,c]) ++ _bf a bs
private theorem _iU : @Eq (Nat → List Nat → List (List Nat)) (_bf) (fun a xs => List.rec (motive := fun _ => List (List Nat)) [] (fun b bs ih => (b :: bs).map (fun c => [a, b, c]) ++ ih) xs) := by funext a xs; induction xs with | nil => rfl | cons b bs ih => simp only [_bf, ih]
def _bn:List Nat → List (List Nat)
 | [] => []
 | a :: as_ => _bf a (a :: as_) ++ _bn as_
private theorem _iV : @Eq (List Nat → List (List Nat)) (_bn) (fun xs => List.rec (motive := fun _ => List (List Nat)) [] (fun a as_ ih => _bf a (a :: as_) ++ ih) xs) := by funext xs; induction xs with | nil => rfl | cons a as_ ih => simp only [_bn, ih]
def _bY (_hf _gU _hX:List Nat):List (List Nat) :=
 _hf.map (fun a => [a]) ++ _bJ _gU ++ _bn _hX
def _y:Nat → List Nat → Nat → Nat
 | _,[],acc => acc
 | i,c :: cs,acc =>
  let acc' := if Nat.beq c 6 then Nat.lor acc (Nat.shiftLeft 1 i) else acc
  _y (i+1) cs acc'
private theorem _ih : @Eq (Nat → List Nat → Nat → Nat) (_y) (fun i cs acc => List.rec (motive := fun _ => Nat → Nat → Nat) (fun _ a => a) (fun c _ ih i a => ih (i + 1) (if Nat.beq c 6 then Nat.lor a (Nat.shiftLeft 1 i) else a)) cs i acc) := by funext i cs acc; induction cs generalizing i acc with | nil => rfl | cons c cs ih => simp only [_y, ih]
def _N (rB s0 s1 s2:Nat):Nat :=
 if Nat.beq rB 0 then s0 else if Nat.beq rB 1 then s0+s1 else s0+s1+s2
def _G (nb rps pds trs tds:List Nat) (_ds:Nat → Nat → Prop):Prop :=
 let n := nb.length
 rps.length=pds.length ∧
 (∀ idx < rps.length, ∃ b a,b < a∧a < n∧_ds b a ∧
  _b rps idx=Nat.lor (Nat.shiftLeft 1 b) (Nat.shiftLeft 1 a) ∧
  _b pds idx=Nat.lor (_b nb b) (_b nb a)) ∧
 (∀ b a,b < a → a < n → _ds b a →
  ∃ idx < rps.length,
   _b rps idx=Nat.lor (Nat.shiftLeft 1 b) (Nat.shiftLeft 1 a) ∧
   _b pds idx=Nat.lor (_b nb b) (_b nb a)) ∧
 (∀ t ∈ trs, ∃ c b a,c < b∧b < a∧a < n∧_ds c b∧_ds c a∧_ds b a ∧
  t=Nat.lor (Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 b)) (Nat.shiftLeft 1 a)) ∧
 (∀ td ∈ tds, ∃ c b a,c < b∧b < a∧a < n∧_ds c b∧_ds c a∧_ds b a ∧
  td=Nat.lor (Nat.lor (_b nb c) (_b nb b)) (_b nb a)) ∧
 (∀ c b a,c < b → b < a → a < n → _ds c b → _ds c a → _ds b a →
  Nat.lor (Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 b)) (Nat.shiftLeft 1 a) ∈ trs ∧
  Nat.lor (Nat.lor (_b nb c) (_b nb b)) (_b nb a) ∈ tds)
def _ar (below pds tds:List Nat):List Nat :=
 match _ai (0 :: (below ++ pds ++ tds)) with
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
noncomputable def _bi (P:Type) [PartialOrder P] [Fintype P]
  (_f2:List (P × P)):ℕ :=
 Nat.card {σ : P ≃ Fin (Fintype.card P) //
  (∀ a b:P,a < b → σ a < σ b) ∧
   ∀ c ∈ _f2, σ c.1 < σ c.2}
noncomputable def _a0 (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] (H B : Finset P) : Finset (Finset P) := by
 classical
 exact H.powerset.filter
  (fun M => B ⊆ M ∧ ∀ x ∈ M, ∀ z ∈ H,z ≤ x → z ∈ M)
def _ce (P:Type) [PartialOrder P]:ℕ → Set P
 | 0 => Set.univ
 | t+1 => _ce P t \ {x ∈ _ce P t | ∀ z ∈ _ce P t, ¬ z < x}
private theorem _jz : @Eq ((P : Type) → [PartialOrder P] → ℕ → Set P) (_ce) (fun P _ t => Nat.rec (motive := fun _ => Set P) Set.univ (fun _ s => s \ {x ∈ s | ∀ z ∈ s, ¬ z < x}) t) := by funext P _ t; induction t with | zero => rfl | succ t ih => simp only [_ce, ih]
def _d (P:Type) [PartialOrder P] (t:ℕ):Set P :=
 {x ∈ _ce P t | ∀ z ∈ _ce P t, ¬ z < x}
def _bm (P:Type) [PartialOrder P] (r:ℕ):Set P :=
 {x:P | ∃ q ≤ r,x ∈ _d P q}
def _aa (P:Type) [PartialOrder P] (r:ℕ):Set P :=
 {w:P | w ∈ _bm P r ∨ ¬ (∀ x ∈ _bm P r,x < w)}
noncomputable def _i {P : Type} [PartialOrder P] (_a : List P) (w : P) : ℕ := by
 classical
 exact ∑ i ∈ (Finset.range _a.length).filter
  (fun i => ∃ hi:i < _a.length,_a[i] < w),2 ^ i
noncomputable def _c {P : Type} [PartialOrder P] (_a : List P) : List ℕ := by
 classical
 exact (List.range _a.length).map fun j =>
  ∑ i ∈ (Finset.range _a.length).filter
   (fun i => ∃ (hi:i < _a.length) (hj:j < _a.length),_a[i] ≤ _a[j]),2 ^ i
noncomputable def _B {P : Type} [PartialOrder P] (_a : List P) : List ℕ := by
 classical
 exact (List.range _a.length).map fun i =>
  ∑ j ∈ (Finset.range _a.length).filter
   (fun j => ∃ (hi:i < _a.length) (hj:j < _a.length),_a[i] < _a[j]),2 ^ j
noncomputable def _t {P : Type} [PartialOrder P] (_a : List P) : List ℕ := by
  classical
  exact (List.range _a.length).map fun i =>
    ((Finset.range _a.length).filter
      (fun j => ∃ (hi:i < _a.length) (hj:j < _a.length),
        ¬ _a[i] ≤ _a[j] ∧ ¬ _a[j] ≤ _a[i])).card
noncomputable def _e1 {α : Type} (r : α → α → Prop) (x : α):List α → List α
  | [] => [x]
  | y :: ys => by
    classical
    exact if r x y then x :: y :: ys else y :: _e1 r x ys
private theorem _i7 : @Eq ({α : Type} → (α → α → Prop) → α → List α → List α) (@_e1) (fun {α} r x ys => List.rec (motive := fun _ => List α) [x] (fun y ys ih => by classical exact if r x y then x :: y :: ys else y :: ih) ys) := by funext α r x ys; induction ys with | nil => rfl | cons y ys ih => simp only [_e1, ih]
noncomputable def _d5 {α : Type} (r : α → α → Prop):List α → List α
 | [] => []
 | x :: xs => _e1 r x (_d5 r xs)
private theorem _iW : @Eq ({α : Type} → (α → α → Prop) → List α → List α) (@_d5) (fun {α} r xs => List.rec (motive := fun _ => List α) [] (fun x _ ih => _e1 r x ih) xs) := by funext α r xs; induction xs with | nil => rfl | cons x xs ih => simp only [_d5, ih]
noncomputable def _S {P : Type} [Fintype P] (r : P → P → Prop) (S : Set P) : List P := by
 classical
 exact _d5 r S.toFinset.toList
def _al {P:Type} [PartialOrder P] (_a:List P) (_e:P → P → Prop) (a b:P):Prop :=
 _i _a a < _i _a b ∨
 (_i _a a=_i _a b∧_e a b)
noncomputable def _Q (P:Type) [PartialOrder P] [Fintype P]
  (_e:P → P → Prop) (r:ℕ):ℕ → (List P × List P)
 | 0 =>
  let l0 := _S _e (_d P 0)
  (l0,l0)
 | t+1 =>
  let prev := (_Q P _e r t).2
  let lt1 := _S (_al prev _e) (_d P (t + 1) ∩ _aa P r)
  (lt1,prev ++ lt1)
private theorem _f3:@Eq ((P:Type) → [PartialOrder P] → [Fintype P] → (P → P → Prop) → ℕ → ℕ → (List P × List P)) (_Q) (fun P _ _ _e r t =>
    Nat.rec (motive:=fun _ => List P × List P)
      (let l0 := _S _e (_d P 0); (l0, l0))
      (fun u _kj =>
        let prev := _kj.2
        let lt1 := _S (_al prev _e) (_d P (u + 1) ∩ _aa P r)
        (lt1, prev ++ lt1)) t) := by funext P _ _ _e r t; induction t with | zero => rfl | succ t ih => simp only [_Q, ih]
noncomputable def _F (P:Type) [PartialOrder P] [Fintype P]
  (_e:P → P → Prop) (r t:ℕ):List P :=
 (_Q P _e r t).1
noncomputable def _k (P:Type) [PartialOrder P] [Fintype P]
  (_e:P → P → Prop) (r t:ℕ):List P :=
 (_Q P _e r t).2
noncomputable def _f (P:Type) [PartialOrder P] [Fintype P]
  (_e:P → P → Prop) (r:ℕ):List P :=
 _k P _e r (Fintype.card P)
def _bl (lk:ℕ) (P:Type) [PartialOrder P] [Fintype P]:Prop :=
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
noncomputable def _e2 {P:Type} (_a:List P) (_e:P → P → Prop) (_g:ℕ):List ℕ :=
  _d5 (fun i j => ∃ (hi:i < _a.length) (hj:j < _a.length),_e _a[i] _a[j])
    (List.range _g)
noncomputable def _cn {P : Type} (_a : List P) (M : ℕ) : Finset P := by
  classical
  exact ((Finset.range _a.length).filter (fun i => M.testBit i=true)).biUnion
    (fun i => if hi:i < _a.length then {_a[i]} else ∅)
noncomputable def _e4 {P:Type} [PartialOrder P] [Fintype P] (_a:List P) (M:ℕ):ℕ :=
 W P (_cn _a M)
noncomputable def _e5 {P:Type} [PartialOrder P] [Fintype P] (_a:List P) (u v M:ℕ):ℕ :=
 if hu:u < _a.length then
  if hv:v < _a.length then
   F P _a[u] _a[v] (_cn _a M)
  else 0
 else 0
def _f4 (lk r:Nat) (b:List Nat):Bool :=
  let n := b.length
  let l1 := (List.range n).filter (fun i =>
    Nat.ble 2 i && Nat.ble (Nat.xor (_b b i) (Nat.shiftLeft 1 i)+1) 4)
  let _dk := if Nat.beq r 1 then 2 else 2 + l1.length
  let lrIn := if Nat.beq r 1 then l1 else
    (List.range n).filter (fun i =>
      Nat.ble _dk i && Nat.ble (Nat.xor (_b b i) (Nat.shiftLeft 1 i)+1) (Nat.shiftLeft 1 _dk))
  let cIn := lrIn.length
  let _dq := n - _dk
  let incB (i : Nat) : Nat :=
    ((List.range n).filter (fun j =>
      !Nat.beq j i &&
      Nat.beq (Nat.land (Nat.shiftRight (_b b i) j) 1) 0 &&
      Nat.beq (Nat.land (Nat.shiftRight (_b b j) i) 1) 0)).length
  let maxLr := if Nat.beq lk 1 && Nat.beq r 1 then 2 else 3
  (List.range (maxLr+1 - cIn)).all fun k =>
    if (Nat.ble 1 k && Nat.ble 7 (_dq+k - 1)) ||
       (Nat.beq lk 2 && Nat.beq r 1 && Nat.ble 1 k) ||
       lrIn.any (fun y => Nat.ble 7 (incB y+k)) then true
    else
      let _kk := if Nat.ble 1 k then k * (7 - _dq - k) else 0
      let _kC := (lrIn.map (fun y => 6 - incB y - k)).sum
      Nat.ble (n+k+_kk+_kC) 16
def _bE (lk r:Nat) (_bB:List (List Nat)):Bool :=
 _bB.all (_f4 lk r)
def _hY {α : Type} (l:List α) (p : α → Bool):List Nat :=
 (List.range l.length).filter
  (fun i => if hi:i < l.length then p l[i] else false)
private def _o := (by have _h := (OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1.r1_b0 (((((_w, _b), (_iC, _bD)), ((_a7, _ai), (_ag, (_au, _D)))), (((_m, _a2), (_az, _aV)), ((_aZ, _br), (_ad, (_ec, _bI))))), ((((_v, _aW), (_a3, _bu)), ((_aG, _J), (_W, (_u, _bJ)))), (((_bf, _bn), (_bY, _y)), ((_N, _G), (_ar, (_f4, _bE)))))) (Prod.ext (Prod.ext (Prod.ext (Prod.ext (Prod.ext rfl _jO) (Prod.ext _jx _iD)) (Prod.ext (Prod.ext _ig _i2) (Prod.ext _gS (Prod.ext _hb rfl)))) (Prod.ext (Prod.ext (Prod.ext _i3 _jo) (Prod.ext rfl _i4)) (Prod.ext (Prod.ext _iE _i5) (Prod.ext rfl (Prod.ext rfl rfl))))) (Prod.ext (Prod.ext (Prod.ext (Prod.ext _hc _gT) (Prod.ext _iS _iT)) (Prod.ext (Prod.ext _hJ _fu) (Prod.ext _hW (Prod.ext _iF _i6)))) (Prod.ext (Prod.ext (Prod.ext _iU _iV) (Prod.ext rfl _ih)) (Prod.ext (Prod.ext rfl rfl) (Prod.ext rfl (Prod.ext rfl rfl)))))) ((((W, (F, _bi)), (_a0, (_ce, _d))), ((_bm, (_aa, (@_i))), (((@_c), (@_B)), ((@_t), (@_e1))))), ((((@_d5), ((@_S), (@_al))), (_Q, (_F, _k))), ((_f, (_bl, (@_e2))), (((@_cn), (@_e4)), ((@_e5), (@_hY)))))) (Prod.ext (Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl rfl)) (Prod.ext rfl (Prod.ext _jz rfl))) (Prod.ext (Prod.ext rfl (Prod.ext rfl rfl)) (Prod.ext (Prod.ext rfl rfl) (Prod.ext rfl _i7)))) (Prod.ext (Prod.ext (Prod.ext _iW (Prod.ext rfl rfl)) (Prod.ext _f3 (Prod.ext rfl rfl))) (Prod.ext (Prod.ext rfl (Prod.ext rfl rfl)) (Prod.ext (Prod.ext rfl rfl) (Prod.ext rfl rfl)))))); dsimp only at _h; exact _h)
structure _bK where
 mask:Nat
 w:Nat
 phi:Nat
def _bv (target:Nat):List _bK → (Nat × Nat)
 | [] => (0,0)
 | h :: hs => if Nat.beq h.mask target then (h.w,h.phi) else _bv target hs
def _C:Nat → List Nat → List (Nat × Nat × Nat)
 | _,[] => []
 | i,o :: os => (i,Nat.shiftLeft 1 i,o) :: _C (i+1) os
def _ac (D z:Nat):List (Nat × Nat × Nat) → Nat → Nat
 | [],acc => acc
 | (u,vBit,w3) :: ps,acc =>
  let acc' := if Nat.beq u z && Nat.beq (Nat.land D vBit) 0 then acc + w3 else acc
  _ac D z ps acc'
def _aM (outs prs:List (Nat × Nat × Nat)):List Nat → List _bK → List _bK
 | [],hist => hist
 | D :: ds,hist =>
  let (wD, pD) := outs.foldl (fun (wA, pA) (z, zBit, outZ) =>
   if !Nat.beq (Nat.land D zBit) 0 && Nat.beq (Nat.land D outZ) 0 then
    let pd := Nat.xor D zBit
    let (wz, phz) := _bv pd hist
    let ew := _ac D z prs 0
    (wA+wz,pA+phz+wz * ew)
   else (wA,pA)) (0,0)
  _aM outs prs ds ({ mask:=D,w:=wD,phi:=pD } :: hist)
def _p (_n:Nat) (outs:List (Nat × Nat × Nat)) (dlist:List Nat)
  (x y mode:Nat):Bool :=
 let hist := _aM outs [(x, Nat.shiftLeft 1 y, 3)] dlist [{ mask := 0, w := 1, phi := 0 }]
 hist.all fun h =>
  if !Nat.beq (Nat.land h.mask _n) _n then true
  else if Nat.beq mode 0 then Nat.ble h.phi (2 * h.w)
  else if Nat.beq mode 1 then Nat.ble h.w h.phi
  else Nat.ble h.w h.phi && Nat.ble h.phi (2 * h.w)
def _aP:Nat → Nat → List Nat → (List Nat × Nat)
 | 0,s,acc => (acc.reverse,s)
 | k+1,s,acc => _aP k (Nat.shiftRight s 16) (Nat.land s 65535 :: acc)
def _V (_g n _n:Nat) (below:List Nat) (outs:List (Nat × Nat × Nat))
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
    else if !_p _n outs dlist x y dir then none
    else match _V _g n _n below outs dlist ws with
      | none => none
      | some rest => some ((if Nat.beq dir 1 then (x,y) else (y,x)) :: rest)
def _cG (u v:Nat):List (Nat × Nat) → Bool
 | [] => false
 | (a,b) :: rest => if Nat.beq u a && Nat.beq v b then true else _cG u v rest
def _M (perm:List Nat) (below:List Nat) (_K:List (Nat × Nat)) :
  List Nat → Nat → List (Nat × Nat × Nat) → Option (Nat × List (Nat × Nat × Nat))
 | [],sumW,acc => if Nat.ble 1 sumW then some (sumW,acc) else none
 | [_],_,_ => none
 | _hg :: w :: rest,sumW,acc =>
  let u := Nat.land _hg 15
  let v := Nat.land (Nat.shiftRight _hg 4) 15
  let _cY := _v u v perm &&
   Nat.beq (Nat.land (Nat.shiftRight (_b below v) u) 1) 0
  if !(_cY || _cG u v _K) || Nat.beq w 0 then none
  else _M perm below _K rest (sumW+w) ((u,Nat.shiftLeft 1 v,3 * w) :: acc)
def _aA (_n:Nat) (below:List Nat) (outs:List (Nat × Nat × Nat))
  (dlist:List Nat) (_K:List (Nat × Nat)):List (List Nat) → Nat → Bool
 | [],_ => true
 | perm :: _ii,s =>
  let kW := Nat.land s 65535
  let s := Nat.shiftRight s 16
  let (_ef, s') := _aP (2 * kW) s []
  match _M perm below _K _ef 0 [] with
  | none => false
  | some (sumW,prs) =>
   let hist := _aM outs prs dlist [{ mask := 0, w := 1, phi := 0 }]
   let twoW := 2 * sumW
   let okAll := hist.all fun h =>
    if !Nat.beq (Nat.land h.mask _n) _n then true
    else Nat.ble h.phi (twoW * h.w)
   okAll && _aA _n below outs dlist _K _ii s'
def _ap (leafKind rB s0 s1 s2:Nat) (below outL incL trs:List Nat) :
    Option (List (List Nat)) :=
  if (Nat.beq leafKind 3 || Nat.beq leafKind 4 || Nat.beq leafKind 5) &&
     !_ec leafKind (_b incL 0) (_b incL 1) then none
  else
    let n := below.length
    let _g := if Nat.beq rB 0 then s0 else if Nat.beq rB 1 then s0 + s1 else s0 + s1 + s2
    let full := (Nat.shiftLeft 1 n) - 1
    let _n := (Nat.shiftLeft 1 _g) - 1
    let _ij := _m n 0
    let _j5 := _m _g 0
    let _s := _ij.map fun i => Nat.xor (_b below i) (Nat.shiftLeft 1 i)
    let _kG := _j5.any fun x =>
      (_m (_g - (x+1)) (x+1)).any fun y =>
        Nat.beq (_b _s x) (_b _s y) &&
        _D below (Nat.land (_b outL x) (Nat.xor full (_b outL y))) &&
        _D below (Nat.land (_b outL y) (Nat.xor full (_b outL x)))
    if _kG then none
    else
      let _kH := _ij.any fun x =>
        Nat.beq (_b incL x) 6 &&
        (_m (n - (x+1)) (x+1)).any fun y =>
          Nat.beq (_b incL y) 6 &&
          Nat.beq (_b outL x) (_b outL y) &&
          _D below (Nat.land (_b _s x) (Nat.xor full (_b _s y))) &&
          _D below (Nat.land (_b _s y) (Nat.xor full (_b _s x)))
      if _kH then none
      else
        let _kI := (_m _n 1).any fun sm =>
          Nat.ble (_w sm+1) n &&
          _ij.all fun w =>
            if Nat.beq (Nat.land (Nat.shiftRight sm w) 1) 1 then true
            else Nat.beq (Nat.land (_b _s w) sm) sm
        if _kI then none
        else
          let badTr := trs.any fun t =>
            if !Nat.beq (Nat.land t _n) t then false
            else
              let tEls := _j5.filter fun i => Nat.beq (Nat.land (Nat.shiftRight t i) 1) 1
              let hasLt := _ij.any fun k =>
                Nat.beq (Nat.land (Nat.shiftRight t k) 1) 0 &&
                (tEls.any fun c =>
                  Nat.beq (Nat.land (Nat.shiftRight (_b _s c) k) 1) 1 ||
                  Nat.beq (Nat.land (Nat.shiftRight (_b outL c) k) 1) 1) &&
                (tEls.any fun a =>
                  Nat.beq (Nat.land (Nat.shiftRight (_b _s a) k) 1) 0 &&
                  Nat.beq (Nat.land (Nat.shiftRight (_b outL a) k) 1) 0 &&
                  (tEls.any fun b => !Nat.beq b a && Nat.beq (Nat.land (Nat.shiftRight (_b _s b) k) 1) 0))
              let hasGt := _ij.any fun k =>
                Nat.beq (Nat.land (Nat.shiftRight t k) 1) 0 &&
                (tEls.any fun c =>
                  Nat.beq (Nat.land (Nat.shiftRight (_b _s c) k) 1) 1 ||
                  Nat.beq (Nat.land (Nat.shiftRight (_b outL c) k) 1) 1) &&
                (tEls.any fun a =>
                  Nat.beq (Nat.land (Nat.shiftRight (_b _s a) k) 1) 0 &&
                  Nat.beq (Nat.land (Nat.shiftRight (_b outL a) k) 1) 0 &&
                  (tEls.any fun b => !Nat.beq b a && Nat.beq (Nat.land (Nat.shiftRight (_b outL b) k) 1) 0))
              !(hasLt && hasGt)
          if badTr then none
          else
            let req := _az rB s0 s1 s2 _g below
            let gps := (_aV _g _g req 0).filter (_aW full below _s outL)
            if gps.isEmpty then none else some gps
def _aH (rB s0 s1 s2:Nat) (below outL incL pds tds:List Nat)
    (gps:List (List Nat)) (c:Nat):Option Bool :=
  if Nat.beq c 0 then some false
  else
    let n := below.length
    let _g := if Nat.beq rB 0 then s0 else if Nat.beq rB 1 then s0 + s1 else s0 + s1 + s2
    let _n := (Nat.shiftLeft 1 _g) - 1
    let full := (Nat.shiftLeft 1 n) - 1
    let dlist := match _ai (0 :: (below ++ pds ++ tds)) with
      | _ :: ds => ds
      | [] => []
    let outs := _C 0 outL
    let tag := Nat.land c 15
    if Nat.beq tag 1 then
      let x := Nat.land (Nat.shiftRight c 4) 15
      let y := Nat.land (Nat.shiftRight c 8) 15
      if !(Nat.ble (x+1) _g && Nat.ble _g y && Nat.ble (y+1) n) then none
      else if Nat.beq (Nat.land (Nat.shiftRight (_b below y) x) 1) 1 ||
              Nat.beq (Nat.land (Nat.shiftRight (_b below x) y) 1) 1 then none
      else if _p _n outs dlist x y 2 then some true else none
    else if Nat.beq tag 2 then
      let x := Nat.land (Nat.shiftRight c 4) 15
      let y := Nat.land (Nat.shiftRight c 8) 15
      let dir := Nat.land (Nat.shiftRight c 12) 15
      if !(Nat.ble (x+1) _g && Nat.ble _g y && Nat.ble (y+1) n) then none
      else if Nat.beq (Nat.land (Nat.shiftRight (_b below y) x) 1) 1 ||
              Nat.beq (Nat.land (Nat.shiftRight (_b below x) y) 1) 1 then none
      else if !(Nat.beq dir 0 || Nat.beq dir 1) then none
      else if !_p _n outs dlist x y dir then none
      else
        let (u, v) := if Nat.beq dir 1 then (x, y) else (y, x)
        let _ik := Nat.xor (_b below u) (Nat.shiftLeft 1 u)
        let _il := Nat.xor (_b below v) (Nat.shiftLeft 1 v)
        let dm := Nat.land _il (Nat.xor full _ik)
        let dp := Nat.land (_b outL u) (Nat.xor full (_b outL v))
        let slack := if Nat.ble (v + 1) _g then 0 else 6 - _b incL v
        let _jQ := Nat.ble (_w dm + _w dp + slack) 1 ||
                      (Nat.beq slack 0 && Nat.beq dm 0 && _D below dp)
        if _jQ then some true else none
    else if Nat.beq tag 3 then
      let s := Nat.shiftRight c 16
      let kF := Nat.land s 65535
      let s := Nat.shiftRight s 16
      let (_hh, s') := _aP kF s []
      match _V _g n _n below outs dlist _hh with
      | none => none
      | some _K =>
        if _aA _n below outs dlist _K gps s' then some true else none
    else none
def _gr (_bB:List (List Nat)):List (List Nat) :=
 _bB.foldl (fun acc b =>
  (_m b.length 1).foldl (fun ac k =>
   let tk := b.take k
   if _bD tk ac then ac else tk :: ac) acc) []
structure _b4 where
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
def _bZ (_gs:Option (Nat × Nat)) (rB s0:Nat) (st:_b4) :
  List (List Nat) :=
 let n := st.below.length
 let full := (Nat.shiftLeft 1 n) - 1
 let _a8 := if Nat.beq rB 0 then s0 else if Nat.beq rB 1 then s0 + st.s1 else s0 + st.s1 + st.s2
 let brM := if Nat.ble (rB + 1) st.depth then (Nat.shiftLeft 1 _a8) - 1 else 0
 let _L := _y 0 st.incL 0
 let _hf := (_ai (st.below ++ st.pds ++ st.tds)).filter fun m =>
  Nat.beq (Nat.land m _L) _L &&
  !Nat.beq (Nat.land m st.prevM) 0 &&
  (Nat.beq brM 0 || !Nat.beq (Nat.land m brM) brM) &&
  Nat.ble (_w (Nat.xor full m)) 6 &&
  st.trs.all (fun t => !Nat.beq (Nat.land m t) 0)
 let _gU := _hf.filter fun m => Nat.ble (_w (Nat.xor full m)) 5
 let _hX := _gU.filter fun m => Nat.ble (_w (Nat.xor full m)) 4
 let _j6 := _bY _hf _gU _hX
 match _gs with
 | none => _j6
 | some (lo,cnt) => (_j6.drop lo).take cnt
def _dK (leafKind rB s0:Nat) (hasPrev:Bool) (prevPrefs:List (List Nat))
    (_gs:Option (Nat × Nat)) (st:_b4) (_j:List Nat):Option _b4 :=
  if !_bD _j (_bZ _gs rB s0 st) then none
  else if !_bI rB st.depth leafKind _j then none
  else
    let n := st.below.length
    let full := (Nat.shiftLeft 1 n) - 1
    let _X := if Nat.beq rB 0 then 0 else if Nat.beq rB 1 then s0 else s0 + st.s1
    let sz := _j.length
    let _kJ := _j.foldl (fun acc m =>
      match acc with
      | none => none
      | some il => _a3 (Nat.xor full m) il) (some st.incL)
    match _kJ with
    | none => none
    | some ni0 =>
      let _i8 :=
        if Nat.beq sz 1 then false
        else if Nat.beq sz 2 then
          _u (Nat.xor full (Nat.lor (_b _j 0) (_b _j 1))) st.rps
        else
          !Nat.beq (Nat.lor (Nat.lor (_b _j 0) (_b _j 1)) (_b _j 2)) full ||
          _u (Nat.xor full (Nat.lor (_b _j 0) (_b _j 1))) st.rps ||
          _u (Nat.xor full (Nat.lor (_b _j 0) (_b _j 2))) st.rps ||
          _u (Nat.xor full (Nat.lor (_b _j 1) (_b _j 2))) st.rps
      if _i8 then none
      else
        let (nb, no, nrps, npds, ntrs, ntds) :=
          _W n full 0 _j st.below st.outL st.rps st.pds st.trs st.tds
        let ni := ni0 ++ _j.map (fun m => _w (Nat.xor full m) + (sz - 1))
        let o0 := _b no 0
        let o1 := _b no 1
        let _jA := if Nat.beq s0 2 then
          Nat.ble (_w (Nat.xor o0 (Nat.land o0 o1))+(6 - _b ni 1)) 1
        else
          let o2 := _b no 2
          Nat.ble (_w (Nat.xor o0 (Nat.land o0 o1))+(6 - _b ni 1)) 1 ||
          Nat.ble (_w (Nat.xor o0 (Nat.land o0 o2))+(6 - _b ni 2)) 1 ||
          Nat.ble (_w (Nat.xor o1 (Nat.land o1 o2))+(6 - _b ni 2)) 1
        if _jA then none
        else
          let ndepth := st.depth + 1
          let ns1 := if Nat.beq st.depth 0 then sz else st.s1
          let ns2 := if Nat.beq st.depth 1 then sz else st.s2
          if hasPrev && Nat.ble rB ndepth &&
             !_bD (_ad _X nb) prevPrefs then none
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
def _aQ (leafKind:Nat):_b4 :=
 if Nat.beq leafKind 0 then
  {depth:=0,s1:=0,s2:=0,prevM:=7,
   below:=[1,2,4],outL:=[0,0,0],incL:=[2,2,2],
   rps:=[3,5,6],pds:=[3,5,6],trs:=[7],tds:=[7] }
 else
  {depth:=0,s1:=0,s2:=0,prevM:=3,
   below:=[1,2],outL:=[0,0],incL:=[1,1],
   rps:=[3],pds:=[3],trs:=[],tds:=[] }
def _fQ:=_o.1.1.1.1.1.1
def _b9:=_o.1.1.1.1.1.2.1
def _bP:=_o.1.1.1.1.1.2.2
theorem _jp :
  ∀ {α β : Type} (_a0:Finset α) (α_w W : α → ℕ) (_hi : β → α → ℕ) (E:ℕ) (C1 : β → ℕ) (hE_pos:0 < E) (hE_eq:E = ∑ M ∈ _a0, α_w M * W M) (p : β) (hC:C1 p = ∑ M ∈ _a0, α_w M * _hi p M) (hW:∀ M ∈ _a0,W M≤3 * _hi p M),E≤3 * C1 p:=_o.1.1.1.1.2.1
theorem _jq :
  ∀ {α β : Type} (_a0:Finset α) (α_w W : α → ℕ) (_hi : β → α → ℕ) (E:ℕ) (C1 : β → ℕ) (hE_pos:0 < E) (hE_eq:E = ∑ M ∈ _a0, α_w M * W M) (p : β) (hC:C1 p = ∑ M ∈ _a0, α_w M * _hi p M) (hW:∀ M ∈ _a0,3 * _hi p M≤2 * W M),3 * C1 p≤2 * E:=_o.1.1.1.1.2.2.1
theorem _hj :
  ∀ {α β : Type} (_a0:Finset α) (α_w W : α → ℕ) (_hi : β → α → ℕ) (E:ℕ) (C1 : β → ℕ) (hE_pos:0 < E) (hE_eq:E = ∑ M ∈ _a0, α_w M * W M) (_eg:List (β × ℕ)) (_dF:0 < (_eg.map Prod.snd).sum) (hC:∀ pw ∈ _eg,C1 pw.1 = ∑ M ∈ _a0, α_w M * _hi pw.1 M) (hbad:∀ pw ∈ _eg,2 * E < 3 * C1 pw.1) (hcols:∀ M ∈ _a0,(_eg.map (fun pw => 3 * pw.2 * _hi pw.1 M)).sum≤2 * (_eg.map Prod.snd).sum * W M),False:=_o.1.1.1.1.2.2.2
def _as:=_o.1.1.1.2.1.1
def _e6:=_o.1.1.1.2.1.2.1
theorem _jm :
  ∀ {α : Type} (f : α → Nat) (l:List α) (i:Nat) (hi:i < l.length),_b (l.map f) i=f l[i]:=_o.1.1.1.2.1.2.2
def _dy:=_o.1.1.1.2.2.1
def _df:=_o.1.1.1.2.2.2.1
def _hS:=_o.1.1.1.2.2.2.2
def _fK:=_o.1.1.2.1.1.1
def _hK:=_o.1.1.2.1.1.2.1
def _cZ:=_o.1.1.2.1.1.2.2
def _bU:=_o.1.1.2.1.2.1
def _gN:=_o.1.1.2.1.2.2.1
def _f5:=_o.1.1.2.1.2.2.2
def _im:=_o.1.1.2.2.1.1
def _in:=_o.1.1.2.2.1.2.1
def _io:=_o.1.1.2.2.1.2.2
def _dL:=_o.1.1.2.2.2.1.1
def _fL:=_o.1.1.2.2.2.1.2
def _hk:=_o.1.1.2.2.2.2.1
private def _E
  (weightedPairs:List (Nat × Nat × Nat))
  (F_fn:Nat → Nat → Nat → Nat) (M:Nat):Nat :=
 (weightedPairs.map (fun p => p.2.2 * F_fn p.1 p.2.1 M)).sum
private theorem _f6 (weightedPairs : List (Nat × Nat × Nat)) (W_fn : Nat → Nat) (F_fn : Nat → Nat → Nat → Nat) (hist : List _bK) (pd : Nat) (_cb : ∀ h ∈ hist, h.w = W_fn h.mask ∧ h.phi = _E weightedPairs F_fn h.mask) (hex : ∃ h ∈ hist, h.mask = pd) : _bv pd hist = (W_fn pd, _E weightedPairs F_fn pd) := by
  induction hist with
  | nil =>
      simp at hex
  | cons h hs ih =>
      by_cases heq:h.mask=pd
      · have hh := _cb h (by simp)
        have hb:Nat.beq h.mask pd=true:=(OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z15 _ _).mpr heq
        unfold _bv
        rw [if_pos hb,hh.1,hh.2,heq]
      · have _hT:∀ h ∈ hs,
            h.w = W_fn h.mask ∧ h.phi = _E weightedPairs F_fn h.mask := by
          intro x hx
          exact _cb x (by simp [hx])
        have hex' : ∃ h ∈ hs, h.mask = pd := by
          obtain ⟨x,hx,hxp⟩:=hex
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact False.elim (heq hxp)
          · exact ⟨x,hx,hxp⟩
        have hb:Nat.beq h.mask pd=false:=OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z16 _ _ heq
        simpa [_bv,hb] using ih _hT hex'
private theorem _e7 (weightedPairs : List (Nat × Nat × Nat)) (D z acc : Nat) : _ac D z (weightedPairs.map (fun p => (p.1, Nat.shiftLeft 1 p.2.1, p.2.2))) acc = acc + (weightedPairs.map (fun p => if z = p.1 ∧ D.testBit p.2.1 = false then p.2.2 else 0)).sum := by
  induction weightedPairs generalizing acc with
  | nil =>
      simp [_ac]
  | cons p ps ih =>
      rcases p with ⟨x,y,w⟩
      have hb :
          (Nat.beq x z && Nat.beq (Nat.land D (Nat.shiftLeft 1 y)) 0)=true ↔
            z = x ∧ D.testBit y = false := by
        rw [Bool.and_eq_true,OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z15,OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z15,
          OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z7]
        exact ⟨fun h => ⟨h.1.symm,h.2⟩,
          fun h => ⟨h.1.symm,h.2⟩⟩
      simp only [List.map_cons,_ac,List.sum_cons,Prod.fst,Prod.snd]
      rw [ih]
      by_cases hc:z=x∧D.testBit y=false
      · rw [if_pos (hb.mpr hc),if_pos hc]
        simp only [Nat.add_assoc]
      · have hn :
            ¬ (Nat.beq x z && Nat.beq (Nat.land D (Nat.shiftLeft 1 y)) 0)=true :=
          fun ht => hc (hb.mp ht)
        rw [if_neg hn,if_neg hc]
        simp only [Nat.zero_add]
private theorem _hZ (k : Nat) (os : List Nat) : _C k os = (List.range os.length).map (fun j => (k + j, Nat.shiftLeft 1 (k + j), _b os j)) := by
  induction os generalizing k with
  | nil =>
      simp [_C]
  | cons o os ih =>
      simp only [_C,List.length_cons,List.range_succ_eq_map,
        List.map_cons,List.map_map,_b,Nat.add_zero,ih]
      congr 1
      apply List.map_congr_left
      intro j hj
      simp [_b,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
private def _bw
  (D:Nat) (prs:List (Nat × Nat × Nat)) (hist:List _bK)
  (a:Nat × Nat) (entry:Nat × Nat × Nat):Nat × Nat :=
 let (wA, pA) := a
 let (z, zBit, outZ) := entry
 if !Nat.beq (Nat.land D zBit) 0 && Nat.beq (Nat.land D outZ) 0 then
  let pd := Nat.xor D zBit
  let (wz, phz) := _bv pd hist
  let ew := _ac D z prs 0
  (wA+wz,pA+phz+wz * ew)
 else
  (wA,pA)
private theorem _gV (outL : List Nat) (n D : Nat) (weightedPairs : List (Nat × Nat × Nat)) (W_fn : Nat → Nat) (F_fn : Nat → Nat → Nat → Nat) (hist : List _bK) (_cb : ∀ h ∈ hist, h.w = W_fn h.mask ∧ h.phi = _E weightedPairs F_fn h.mask) (hpred : ∀ z < n, D.testBit z = true → Nat.land D (_b outL z) = 0 → ∃ h ∈ hist, h.mask = Nat.xor D (Nat.shiftLeft 1 z)) : ∀ m ≤ n, (List.range m).foldl (fun a z => _bw D (weightedPairs.map (fun p => (p.1, Nat.shiftLeft 1 p.2.1, p.2.2))) hist a (z, Nat.shiftLeft 1 z, _b outL z)) (0, 0) = (∑ z ∈ (Finset.range m).filter (fun z => D.testBit z = true ∧ Nat.land D (_b outL z) = 0), W_fn (Nat.xor D (Nat.shiftLeft 1 z)), ∑ z ∈ (Finset.range m).filter (fun z => D.testBit z = true ∧ Nat.land D (_b outL z) = 0), (_E weightedPairs F_fn (Nat.xor D (Nat.shiftLeft 1 z)) + W_fn (Nat.xor D (Nat.shiftLeft 1 z)) * (weightedPairs.map (fun p => if z = p.1 ∧ D.testBit p.2.1 = false then p.2.2 else 0)).sum)) := by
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
            intro _c0
            have hf:=(OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z7 D m).mp _c0
            simp [ht] at hf
          have hb' : Nat.beq (Nat.land D (Nat.shiftLeft 1 m)) 0=false :=
            OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z16 _ _ hb
          have ho' : Nat.beq (Nat.land D (_b outL m)) 0=true :=
            (OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z15 _ _).mpr ho
          have _f7 :
              (!Nat.beq (Nat.land D (Nat.shiftLeft 1 m)) 0 &&
                Nat.beq (Nat.land D (_b outL m)) 0) = true := by
            simp only [hb',ho',Bool.not_false,Bool.true_and]
          have hc:D.testBit m=true∧Nat.land D (_b outL m)=0 :=
            ⟨ht,ho⟩
          have hl:=_f6 weightedPairs W_fn F_fn hist
            (Nat.xor D (Nat.shiftLeft 1 m)) _cb (hpred m hmn ht ho)
          simp only [_bw]
          rw [if_pos _f7,hl,_e7]
          simp only [Nat.zero_add,Nat.add_assoc,if_pos hc]
        · have ho' : Nat.beq (Nat.land D (_b outL m)) 0=false :=
            OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z16 _ _ ho
          have _f7 :
              (!Nat.beq (Nat.land D (Nat.shiftLeft 1 m)) 0 &&
                Nat.beq (Nat.land D (_b outL m)) 0) = false := by
            simp only [ho',Bool.and_false]
          have hn :
              ¬ (!Nat.beq (Nat.land D (Nat.shiftLeft 1 m)) 0 &&
                Nat.beq (Nat.land D (_b outL m)) 0) = true := by
            rw [_f7]
            decide
          have hc:¬ (D.testBit m=true∧Nat.land D (_b outL m)=0) :=
            fun h => ho h.2
          simp only [_bw]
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
        have _f7 :
            (!Nat.beq (Nat.land D (Nat.shiftLeft 1 m)) 0 &&
              Nat.beq (Nat.land D (_b outL m)) 0) = false := by
          simp only [hb',Bool.not_true,Bool.false_and]
        have hn :
            ¬ (!Nat.beq (Nat.land D (Nat.shiftLeft 1 m)) 0 &&
              Nat.beq (Nat.land D (_b outL m)) 0) = true := by
          rw [_f7]
          decide
        have hc:¬ (D.testBit m=true∧Nat.land D (_b outL m)=0) :=
          fun h => ht h.1
        simp only [_bw]
        rw [if_neg hn]
        simp only [if_neg hc,Nat.add_zero]
private theorem _hl (weightedPairs : List (Nat × Nat × Nat)) (F_fn : Nat → Nat → Nat → Nat) (D z pd w : Nat) : _E weightedPairs F_fn pd + w * (weightedPairs.map (fun p => if z = p.1 ∧ D.testBit p.2.1 = false then p.2.2 else 0)).sum = (weightedPairs.map (fun p => p.2.2 * (F_fn p.1 p.2.1 pd + if z = p.1 ∧ D.testBit p.2.1 = false then w else 0))).sum := by
  induction weightedPairs with
  | nil =>
      simp [_E]
  | cons p ps ih =>
      rcases p with ⟨x,y,a⟩
      simp only [_E,List.map_cons,List.sum_cons,Prod.fst,Prod.snd] at *
      by_cases hc:z=x∧D.testBit y=false
      · simp [hc,Nat.mul_add,Nat.add_mul,Nat.mul_comm] at *
        omega
      · simp [hc,Nat.mul_add,Nat.add_mul,Nat.mul_comm] at *
        omega
private theorem _e8 (outL dlist : List Nat) (n D : Nat) (weightedPairs : List (Nat × Nat × Nat)) (W_fn : Nat → Nat) (F_fn : Nat → Nat → Nat → Nat) (hD : D ∈ dlist) (hFD : ∀ p ∈ weightedPairs, ∀ D ∈ dlist, F_fn p.1 p.2.1 D = ∑ z ∈ (Finset.range n).filter (fun z => D.testBit z = true ∧ Nat.land D (_b outL z) = 0), (F_fn p.1 p.2.1 (Nat.xor D (Nat.shiftLeft 1 z)) + if z = p.1 ∧ D.testBit p.2.1 = false then W_fn (Nat.xor D (Nat.shiftLeft 1 z)) else 0)) : _E weightedPairs F_fn D = ∑ z ∈ (Finset.range n).filter (fun z => D.testBit z = true ∧ Nat.land D (_b outL z) = 0), (_E weightedPairs F_fn (Nat.xor D (Nat.shiftLeft 1 z)) + W_fn (Nat.xor D (Nat.shiftLeft 1 z)) * (weightedPairs.map (fun p => if z = p.1 ∧ D.testBit p.2.1 = false then p.2.2 else 0)).sum) := by
  let s := (Finset.range n).filter
    (fun z => D.testBit z=true∧Nat.land D (_b outL z)=0)
  let f := fun p : Nat × Nat × Nat => fun z : Nat =>
    F_fn p.1 p.2.1 (Nat.xor D (Nat.shiftLeft 1 z)) +
      if z=p.1∧D.testBit p.2.1=false then
        W_fn (Nat.xor D (Nat.shiftLeft 1 z)) else 0
  change _E weightedPairs F_fn D =
    ∑ z ∈ s,(_E weightedPairs F_fn (Nat.xor D (Nat.shiftLeft 1 z)) +
      W_fn (Nat.xor D (Nat.shiftLeft 1 z)) *
        (weightedPairs.map
          (fun p => if z=p.1∧D.testBit p.2.1=false
            then p.2.2 else 0)).sum)
  calc
    _E weightedPairs F_fn D =
        (weightedPairs.map (fun p => p.2.2 * ∑ z ∈ s, f p z)).sum := by
      unfold _E
      apply congrArg List.sum
      apply List.map_congr_left
      intro p hp
      rw [hFD p hp D hD]
    _ = ∑ z ∈ s, (weightedPairs.map (fun p => p.2.2 * f p z)).sum := by
      have hx:=OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z4 s (fun _ => 1) weightedPairs
        (fun p z => p.2.2 * f p z)
      simpa only [one_mul,Finset.mul_sum] using hx.symm
    _ = ∑ z ∈ s,
        (_E weightedPairs F_fn (Nat.xor D (Nat.shiftLeft 1 z)) +
          W_fn (Nat.xor D (Nat.shiftLeft 1 z)) *
            (weightedPairs.map
              (fun p => if z=p.1∧D.testBit p.2.1=false
                then p.2.2 else 0)).sum) := by
      apply Finset.sum_congr rfl
      intro z hz
      exact (_hl weightedPairs F_fn D z
        (Nat.xor D (Nat.shiftLeft 1 z))
        (W_fn (Nat.xor D (Nat.shiftLeft 1 z)))).symm
theorem _f8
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
    let hist := _aM (_C 0 outL) prs dlist
      [{ mask:=0,w:=1,phi:=0 }]
    ∀ M ∈ (0 :: dlist), ∃ h ∈ hist,
      h.mask=M ∧
      h.w=W_fn M ∧
      h.phi = (weightedPairs.map (fun p => p.2.2 * F_fn p.1 p.2.1 M)).sum := by
  let prs := weightedPairs.map (fun p => (p.1, Nat.shiftLeft 1 p.2.1, p.2.2))
  have hphi0 : _E weightedPairs F_fn 0 = 0 := by
    unfold _E
    have hm:weightedPairs.map (fun p => p.2.2 * F_fn p.1 p.2.1 0) =
        weightedPairs.map (fun _ => 0) := by
      apply List.map_congr_left
      intro p hp
      simp [hF0 p hp]
    rw [hm]
    simp
  have houts:_C 0 outL =
      (List.range n).map
        (fun z => (z, Nat.shiftLeft 1 z, _b outL z)) := by
    simpa [hout_len] using _hZ 0 outL
  have go:∀ todo done hist,
      dlist=done ++ todo →
      (∀ h ∈ hist,
        h.w=W_fn h.mask∧h.phi=_E weightedPairs F_fn h.mask) →
      (∀ M,M=0∨M ∈ done → ∃ h ∈ hist,h.mask=M) →
      ∀ M,M=0∨M ∈ dlist →
        ∃ h ∈ _aM (_C 0 outL) prs todo hist,
          h.mask=M∧h.w=W_fn M ∧
            h.phi = _E weightedPairs F_fn M := by
    intro todo
    induction todo with
    | nil =>
        intro done hist _iG _cb _dt M hM
        have hdone : M = 0 ∨ M ∈ done := by
          simpa [_iG] using hM
        obtain ⟨h,hh,_bR⟩:=_dt M hdone
        have hv:=_cb h hh
        exact ⟨h, by simpa [_aM] using hh, _bR,
          by simpa [_bR] using hv.1,
          by simpa [_bR] using hv.2⟩
    | cons D rest ih =>
        intro done hist _iG _cb _dt M hM
        have hD : D ∈ dlist := by
          rw [_iG]
          simp
        have _f9 : ∀ x ∈ rest, D < x := by
          have hs : (D :: rest).Pairwise (· < ·) := by
            have hs' := hd_sorted
            rw [_iG] at hs'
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
            · rw [_iG] at hp
              simp only [List.mem_append,List.mem_cons] at hp
              rcases hp with hp | hp | hp
              · exact Or.inr hp
              · omega
              · have:=_f9 pd hp
                omega
          exact _dt pd hpdone
        have hfold :
            (_C 0 outL).foldl (_bw D prs hist) (0,0) =
              (W_fn D, _E weightedPairs F_fn D) := by
          rw [houts,List.foldl_map]
          have hf:=_gV outL n D weightedPairs W_fn F_fn hist
            _cb hpred' n (le_refl n)
          rw [hf]
          rw [← hWD D hD, ← _e8 outL dlist n D
            weightedPairs W_fn F_fn hD hFD]
        let newHist : List _bK :=
          { mask:=D,w:=W_fn D,phi:=_E weightedPairs F_fn D } :: hist
        have _hT:∀ h ∈ newHist,
            h.w = W_fn h.mask ∧ h.phi = _E weightedPairs F_fn h.mask := by
          intro h hh
          simp only [newHist,List.mem_cons] at hh
          rcases hh with rfl | hh
          · simp
          · exact _cb h hh
        have hcover' : ∀ X,X=0∨X ∈ done ++ [D] →
            ∃ h ∈ newHist, h.mask = X := by
          intro X hX
          rcases hX with hX | hX
          · obtain ⟨h,hh,hm⟩:=_dt X (Or.inl hX)
            exact ⟨h, by simp [newHist, hh], hm⟩
          · simp only [List.mem_append,List.mem_singleton] at hX
            rcases hX with hX | hX
            · obtain ⟨h,hh,hm⟩:=_dt X (Or.inr hX)
              exact ⟨h, by simp [newHist, hh], hm⟩
            · subst X
              exact ⟨{ mask:=D,w:=W_fn D,phi:=_E weightedPairs F_fn D },
                by simp [newHist], rfl⟩
        have hsplit' : dlist = (done ++ [D]) ++ rest := by
          simpa [List.append_assoc] using _iG
        have hresult:=ih (done ++ [D]) newHist hsplit' _hT hcover' M hM
        have hrun :
            _aM (_C 0 outL) prs (D :: rest) hist =
              _aM (_C 0 outL) prs rest newHist := by
          simp only [_aM]
          change _aM (_C 0 outL) prs rest
            ({ mask:=D,
               w:=((_C 0 outL).foldl (_bw D prs hist) (0,0)).1,
               phi:=((_C 0 outL).foldl (_bw D prs hist) (0,0)).2 } :: hist) =
            _aM (_C 0 outL) prs rest newHist
          rw [hfold]
        rw [hrun]
        exact hresult
  have hinitial:∀ h ∈ ([{ mask:=0,w:=1,phi:=0 }]:List _bK),
      h.w = W_fn h.mask ∧ h.phi = _E weightedPairs F_fn h.mask := by
    intro h hh
    simp only [List.mem_singleton] at hh
    subst h
    simp [hW0,hphi0]
  have _dt:∀ M,M=0∨M ∈ ([]:List Nat) →
      ∃ h ∈ ([{ mask := 0, w := 1, phi := 0 }] : List _bK), h.mask = M := by
    intro M hM
    simp only [List.not_mem_nil,or_false] at hM
    subst M
    exact ⟨{ mask := 0, w := 1, phi := 0 }, by simp, rfl⟩
  dsimp only
  intro M hM
  have hM' : M = 0 ∨ M ∈ dlist := by
    simpa only [List.mem_cons] using hM
  have result:=go dlist [] [{ mask:=0,w:=1,phi:=0 }]
    (by simp) hinitial _dt M hM'
  simpa [prs,_E] using result
def _ey:=_o.1.1.2.2.2.2.2
theorem _e9
  (leafKind rB s0 s1 s2:Nat) (below outL incL trs:List Nat)
  (perm_true:List Nat)
  (hm0:(Nat.beq leafKind 3 || Nat.beq leafKind 4 || Nat.beq leafKind 5)=true →
   _ec leafKind (_b incL 0) (_b incL 1)=true)
  (hvg1 :
   let n := below.length
   let _g := _N rB s0 s1 s2
   let full := (Nat.shiftLeft 1 n) - 1
   let _s := (_m n 0).map fun i => Nat.xor (_b below i) (Nat.shiftLeft 1 i)
   ((_m _g 0).any fun x =>
    (_m (_g - (x+1)) (x+1)).any fun y =>
     Nat.beq (_b _s x) (_b _s y) &&
     _D below (Nat.land (_b outL x) (Nat.xor full (_b outL y))) &&
     _D below (Nat.land (_b outL y) (Nat.xor full (_b outL x))))=false)
  (hvg2 :
   let n := below.length
   let full := (Nat.shiftLeft 1 n) - 1
   let _s := (_m n 0).map fun i => Nat.xor (_b below i) (Nat.shiftLeft 1 i)
   ((_m n 0).any fun x =>
    Nat.beq (_b incL x) 6 &&
    (_m (n - (x+1)) (x+1)).any fun y =>
     Nat.beq (_b incL y) 6 &&
     Nat.beq (_b outL x) (_b outL y) &&
     _D below (Nat.land (_b _s x) (Nat.xor full (_b _s y))) &&
     _D below (Nat.land (_b _s y) (Nat.xor full (_b _s x))))=false)
  (hind :
   let n := below.length
   let _g := _N rB s0 s1 s2
   let _n := (Nat.shiftLeft 1 _g) - 1
   let _s := (_m n 0).map fun i => Nat.xor (_b below i) (Nat.shiftLeft 1 i)
   ((_m _n 1).any fun sm =>
    Nat.ble (_w sm+1) n &&
    (_m n 0).all fun w =>
     if Nat.beq (Nat.land (Nat.shiftRight sm w) 1) 1 then true
     else Nat.beq (Nat.land (_b _s w) sm) sm)=false)
  (htr :
   let n := below.length
   let _g := _N rB s0 s1 s2
   let _n := (Nat.shiftLeft 1 _g) - 1
   let _ij := _m n 0
   let _j5 := _m _g 0
   let _s := _ij.map fun i => Nat.xor (_b below i) (Nat.shiftLeft 1 i)
   (trs.any fun t =>
    if !Nat.beq (Nat.land t _n) t then false
    else
     let tEls := _j5.filter fun i => Nat.beq (Nat.land (Nat.shiftRight t i) 1) 1
     let hasLt := _ij.any fun k =>
      Nat.beq (Nat.land (Nat.shiftRight t k) 1) 0 &&
      (tEls.any fun c =>
       Nat.beq (Nat.land (Nat.shiftRight (_b _s c) k) 1) 1 ||
       Nat.beq (Nat.land (Nat.shiftRight (_b outL c) k) 1) 1) &&
      (tEls.any fun a =>
       Nat.beq (Nat.land (Nat.shiftRight (_b _s a) k) 1) 0 &&
       Nat.beq (Nat.land (Nat.shiftRight (_b outL a) k) 1) 0 &&
       (tEls.any fun b => !Nat.beq b a && Nat.beq (Nat.land (Nat.shiftRight (_b _s b) k) 1) 0))
     let hasGt := _ij.any fun k =>
      Nat.beq (Nat.land (Nat.shiftRight t k) 1) 0 &&
      (tEls.any fun c =>
       Nat.beq (Nat.land (Nat.shiftRight (_b _s c) k) 1) 1 ||
       Nat.beq (Nat.land (Nat.shiftRight (_b outL c) k) 1) 1) &&
      (tEls.any fun a =>
       Nat.beq (Nat.land (Nat.shiftRight (_b _s a) k) 1) 0 &&
       Nat.beq (Nat.land (Nat.shiftRight (_b outL a) k) 1) 0 &&
       (tEls.any fun b => !Nat.beq b a && Nat.beq (Nat.land (Nat.shiftRight (_b outL b) k) 1) 0))
     !(hasLt && hasGt))=false)
  (htopo :
   let _g := _N rB s0 s1 s2
   perm_true ∈ _aV _g _g (_az rB s0 s1 s2 _g below) 0)
  (hdef :
   let n := below.length
   let full := (Nat.shiftLeft 1 n) - 1
   let _s := (_m n 0).map fun i => Nat.xor (_b below i) (Nat.shiftLeft 1 i)
   _aW full below _s outL perm_true=true) :
  ∃ gps,
   _ap leafKind rB s0 s1 s2 below outL incL trs=some gps ∧
   perm_true ∈ gps := by
 have hm :
   ((Nat.beq leafKind 3 || Nat.beq leafKind 4 || Nat.beq leafKind 5) &&
    !_ec leafKind (_b incL 0) (_b incL 1)) = false := by
  cases h:(Nat.beq leafKind 3 || Nat.beq leafKind 4 || Nat.beq leafKind 5) with
  | false => simp [h]
  | true => simp [h,hm0 h]
 let _g := _N rB s0 s1 s2
 let full := (Nat.shiftLeft 1 below.length) - 1
 let _s := (_m below.length 0).map fun i =>
  Nat.xor (_b below i) (Nat.shiftLeft 1 i)
 let gps := (_aV _g _g (_az rB s0 s1 s2 _g below) 0).filter
  (_aW full below _s outL)
 have _bj : perm_true ∈ gps := by
  exact List.mem_filter.mpr ⟨htopo,hdef⟩
 have hne : gps.isEmpty = false := by
  cases he:gps with
  | nil => simp [he] at _bj
  | cons a as => rfl
 dsimp only [_N] at hvg1 hind htr
 refine ⟨gps, ?_,_bj⟩
 simp only [_ap,hm,hvg1,hvg2,hind,htr,
  Bool.false_eq_true, ↓reduceIte]
 change (if gps.isEmpty then none else some gps)=some gps
 rw [hne]
 rfl
theorem _b0 (outL dlist : List Nat) (n _n x y mode : Nat) (W_fn : Nat → Nat) (F_fn : Nat → Nat → Nat → Nat) (hout_len : outL.length = n) (hd_sorted : dlist.Pairwise (· < ·)) (hd_pos : ∀ D ∈ dlist, 0 < D) (hd_pred : ∀ D ∈ dlist, ∀ z < n, D.testBit z = true → Nat.land D (_b outL z) = 0 → Nat.xor D (Nat.shiftLeft 1 z) = 0 ∨ Nat.xor D (Nat.shiftLeft 1 z) ∈ dlist) (hW0 : W_fn 0 = 1) (hWD : ∀ D ∈ dlist, W_fn D = ∑ z ∈ (Finset.range n).filter (fun z => D.testBit z = true ∧ Nat.land D (_b outL z) = 0), W_fn (Nat.xor D (Nat.shiftLeft 1 z))) (hF0 : F_fn x y 0 = 0) (hFD : ∀ D ∈ dlist, F_fn x y D = ∑ z ∈ (Finset.range n).filter (fun z => D.testBit z = true ∧ Nat.land D (_b outL z) = 0), (F_fn x y (Nat.xor D (Nat.shiftLeft 1 z)) + if z = x ∧ D.testBit y = false then W_fn (Nat.xor D (Nat.shiftLeft 1 z)) else 0)) (hcheck : _p _n (_C 0 outL) dlist x y mode = true) (M : Nat) (hM : M ∈ 0 :: dlist) (hbr : Nat.land M _n = _n) : (mode = 0 → 3 * F_fn x y M ≤ 2 * W_fn M) ∧ (mode = 1 → W_fn M ≤ 3 * F_fn x y M) ∧ (mode = 2 → W_fn M ≤ 3 * F_fn x y M ∧ 3 * F_fn x y M ≤ 2 * W_fn M) := by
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
  have _jB :=
    _f8 outL dlist n [(x,y,3)] W_fn F_fn
      hout_len hd_sorted hd_pos hd_pred hW0 hWD hf0 hfD
  dsimp only at _jB
  obtain ⟨h,_bj,_bR,hw,hphi⟩:=_jB M hM
  have hmem' : h ∈ _aM (_C 0 outL)
      [(x, Nat.shiftLeft 1 y, 3)] dlist [{ mask := 0, w := 1, phi := 0 }] := by
    simpa using _bj
  have hphi' : h.phi = 3 * F_fn x y M := by
    simpa using hphi
  have hmask' : Nat.land h.mask _n = _n := by
    simpa [_bR] using hbr
  have _jr : Nat.beq (Nat.land h.mask _n) _n = true := by
    rw [hmask']
    exact Nat.beq_refl _n
  have hall:=hcheck
  simp only [_p,List.all_eq_true] at hall
  have hv:=hall h hmem'
  simp only [_jr,Bool.not_true,Bool.false_eq_true,if_false] at hv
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
theorem _bV (outL dlist : List Nat) (n _n x y : Nat) (W_fn : Nat → Nat) (F_fn : Nat → Nat → Nat → Nat) (E : Nat) (C1 : Nat → Nat → Nat) (_a0 : Finset Nat) (α_w : Nat → Nat) (hout_len : outL.length = n) (hd_sorted : dlist.Pairwise (· < ·)) (hd_pos : ∀ D ∈ dlist, 0 < D) (hd_pred : ∀ D ∈ dlist, ∀ z < n, D.testBit z = true → Nat.land D (_b outL z) = 0 → Nat.xor D (Nat.shiftLeft 1 z) = 0 ∨ Nat.xor D (Nat.shiftLeft 1 z) ∈ dlist) (hW0 : W_fn 0 = 1) (hWD : ∀ D ∈ dlist, W_fn D = ∑ z ∈ (Finset.range n).filter (fun z => D.testBit z = true ∧ Nat.land D (_b outL z) = 0), W_fn (Nat.xor D (Nat.shiftLeft 1 z))) (hF0 : F_fn x y 0 = 0) (hFD : ∀ D ∈ dlist, F_fn x y D = ∑ z ∈ (Finset.range n).filter (fun z => D.testBit z = true ∧ Nat.land D (_b outL z) = 0), (F_fn x y (Nat.xor D (Nat.shiftLeft 1 z)) + if z = x ∧ D.testBit y = false then W_fn (Nat.xor D (Nat.shiftLeft 1 z)) else 0)) (hE_pos : 0 < E) (hBCols : ∀ M ∈ _a0, M ∈ 0 :: dlist ∧ Nat.land M _n = _n) (hE_eq : E = ∑ M ∈ _a0, α_w M * W_fn M) (hC : C1 x y = ∑ M ∈ _a0, α_w M * F_fn x y M) (hCsum : C1 x y + C1 y x = E) (hbad : 2 * E < 3 * C1 x y ∨ 2 * E < 3 * C1 y x) : (_p _n (_C 0 outL) dlist x y 0 = true → 2 * E < 3 * C1 y x) ∧ (_p _n (_C 0 outL) dlist x y 1 = true → 2 * E < 3 * C1 x y) ∧ (_p _n (_C 0 outL) dlist x y 2 = true → False) := by
  have hu (mode:Nat)
      (hc:_p _n (_C 0 outL) dlist x y mode=true)
      (hm : mode = 0 ∨ mode = 2) : 3 * C1 x y ≤ 2 * E := by
    refine _jq _a0 α_w W_fn
      (fun (p:Nat × Nat) M => F_fn p.1 p.2 M)
      E (fun (p:Nat × Nat) => C1 p.1 p.2)
      hE_pos hE_eq (x,y) hC ?_
    intro M hM
    have hb:=hBCols M hM
    have hc' := _b0 outL dlist n _n x y mode
      W_fn F_fn hout_len hd_sorted hd_pos hd_pred hW0 hWD hF0 hFD hc M hb.1 hb.2
    rcases hm with hm | hm
    · exact hc'.1 hm
    · exact (hc'.2.2 hm).2
  have hl (mode:Nat)
      (hc:_p _n (_C 0 outL) dlist x y mode=true)
      (hm : mode = 1 ∨ mode = 2) : E ≤ 3 * C1 x y := by
    refine _jp _a0 α_w W_fn
      (fun (p:Nat × Nat) M => F_fn p.1 p.2 M)
      E (fun (p:Nat × Nat) => C1 p.1 p.2)
      hE_pos hE_eq (x,y) hC ?_
    intro M hM
    have hb:=hBCols M hM
    have hc' := _b0 outL dlist n _n x y mode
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
private theorem _fv (u v : Nat) (ps : List (Nat × Nat)) : _cG u v ps = true ↔ (u, v) ∈ ps := by
 induction ps with
 | nil => simp [_cG]
 | cons p rest ih =>
   rcases p with ⟨a,b⟩
   unfold _cG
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
private theorem _eh (_g : Nat) (below outL dlist : List Nat) (W_fn : Nat → Nat) (F_fn : Nat → Nat → Nat → Nat) (E : Nat) (C1 : Nat → Nat → Nat) (_a0 : Finset Nat) (α_w : Nat → Nat) (hout_len : outL.length = below.length) (hd_sorted : dlist.Pairwise (· < ·)) (hd_pos : ∀ D ∈ dlist, 0 < D) (hd_pred : ∀ D ∈ dlist, ∀ z < below.length, D.testBit z = true → Nat.land D (_b outL z) = 0 → Nat.xor D (Nat.shiftLeft 1 z) = 0 ∨ Nat.xor D (Nat.shiftLeft 1 z) ∈ dlist) (hW0 : W_fn 0 = 1) (hWD : ∀ D ∈ dlist, W_fn D = ∑ z ∈ (Finset.range below.length).filter (fun z => D.testBit z = true ∧ Nat.land D (_b outL z) = 0), W_fn (Nat.xor D (Nat.shiftLeft 1 z))) (hF0 : ∀ u < below.length, ∀ v < below.length, u ≠ v → F_fn u v 0 = 0) (hFD : ∀ u < below.length, ∀ v < below.length, u ≠ v → ∀ D ∈ dlist, F_fn u v D = ∑ z ∈ (Finset.range below.length).filter (fun z => D.testBit z = true ∧ Nat.land D (_b outL z) = 0), (F_fn u v (Nat.xor D (Nat.shiftLeft 1 z)) + if z = u ∧ D.testBit v = false then W_fn (Nat.xor D (Nat.shiftLeft 1 z)) else 0)) (hE_pos : 0 < E) (hBCols : ∀ M ∈ _a0, M ∈ (0 :: dlist) ∧ Nat.land M ((Nat.shiftLeft 1 _g) - 1) = (Nat.shiftLeft 1 _g) - 1) (hE_eq : E = ∑ M ∈ _a0, α_w M * W_fn M) (hC1_eq : ∀ u < below.length, ∀ v < below.length, u ≠ v → (u < _g ∨ v < _g) → C1 u v = ∑ M ∈ _a0, α_w M * F_fn u v M) (hC1_sum : ∀ u < below.length, ∀ v < below.length, u ≠ v → C1 u v + C1 v u = E) (hno_bal : ∀ x < _g, ∀ y, _g ≤ y → y < below.length → (_b below y).testBit x = false → (_b below x).testBit y = false → 2 * E < 3 * C1 x y ∨ 2 * E < 3 * C1 y x) (ws : List Nat) (_K : List (Nat × Nat)) (hvf : _V _g below.length ((Nat.shiftLeft 1 _g) - 1) below (_C 0 outL) dlist ws = some _K) : ∀ p ∈ _K, p.1 < below.length ∧ p.2 < below.length ∧ p.1 ≠ p.2 ∧ (p.1 < _g ∨ p.2 < _g) ∧ 2 * E < 3 * C1 p.1 p.2 := by
  induction ws generalizing _K with
  | nil =>
      simp only [_V,Option.some.injEq] at hvf
      subst hvf
      intro p hp
      cases hp
  | cons w ws ih =>
      unfold _V at hvf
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
            cases hg4:_p ((Nat.shiftLeft 1 _g) - 1) (_C 0 outL) dlist x y dir
            · rw [hg4] at hvf
              simp at hvf
            · rw [hg4] at hvf
              simp only [Bool.not_true,Bool.false_eq_true, ↓reduceIte] at hvf
              cases hrec:_V _g below.length ((Nat.shiftLeft 1 _g) - 1)
                             below (_C 0 outL) dlist ws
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
                have hsp:=_bV outL dlist below.length
                  ((Nat.shiftLeft 1 _g) - 1) x y W_fn F_fn E C1 _a0 α_w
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
                    have hg4' : _p ((Nat.shiftLeft 1 _g) - 1)
                        (_C 0 outL) dlist x y 0 = true := by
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
                    have hg4' : _p ((Nat.shiftLeft 1 _g) - 1)
                        (_C 0 outL) dlist x y 1 = true := by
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
private theorem _fw (_n : Nat) (below : List Nat) (outs : List (Nat × Nat × Nat)) (dlist : List Nat) (_K : List (Nat × Nat)) (pList : List (List Nat)) (perm : List Nat) (s : Nat) (_bj : perm ∈ pList) (_ei : _aA _n below outs dlist _K pList s = true) : ∃ _ef sumW prs, _M perm below _K _ef 0 [] = some (sumW, prs) ∧ ∀ h ∈ _aM outs prs dlist [{ mask := 0, w := 1, phi := 0 }], Nat.land h.mask _n = _n → h.phi ≤ 2 * sumW * h.w := by
  induction pList generalizing s with
  | nil => cases _bj
  | cons p _ii ih =>
      unfold _aA at _ei
      dsimp only at _ei
      let rp := (_aP (2 * Nat.land s 65535) (Nat.shiftRight s 16) []).1
      let s' := (_aP (2 * Nat.land s 65535) (Nat.shiftRight s 16) []).2
      cases hdec:_M p below _K rp 0 []
      · change (match _M p below _K rp 0 [] with
          | none => false
          | some (sumW,prs) => _)=true at _ei
        rw [hdec] at _ei
        cases _ei
      · rename_i res
        rcases res with ⟨sumW,prs⟩
        change (match _M p below _K rp 0 [] with
          | none => false
          | some (sumW,prs) => _)=true at _ei
        rw [hdec] at _ei
        dsimp only at _ei
        rw [Bool.and_eq_true] at _ei
        rcases List.mem_cons.mp _bj with rfl | hmem'
        · refine ⟨rp,sumW,prs,hdec, ?_⟩
          intro h hh hbr
          have hall:=List.all_eq_true.mp _ei.1 h hh
          have _jr : Nat.beq (Nat.land h.mask _n) _n = true := by
            rw [hbr]
            exact Nat.beq_refl _n
          simp only [_jr,Bool.not_true,Bool.false_eq_true, ↓reduceIte,Nat.ble_eq] at hall
          exact hall
        · exact ih s' hmem' _ei.2
private theorem _du (perm below : List Nat) (_K : List (Nat × Nat)) (fuel : Nat) (raw : List Nat) (certs0 : List ((Nat × Nat) × Nat)) (sumW : Nat) (prs : List (Nat × Nat × Nat)) (hfuel : raw.length ≤ fuel) (_cb : ∀ pw ∈ certs0, (_v pw.1.1 pw.1.2 perm = true ∧ (_b below pw.1.2).testBit pw.1.1 = false) ∨ pw.1 ∈ _K) (hdec : _M perm below _K raw (certs0.map Prod.snd).sum (certs0.map (fun pw => (pw.1.1, Nat.shiftLeft 1 pw.1.2, 3 * pw.2))) = some (sumW, prs)) : ∃ _eg : List ((Nat × Nat) × Nat), 0 < (_eg.map Prod.snd).sum ∧ sumW = (_eg.map Prod.snd).sum ∧ prs = _eg.map (fun pw => (pw.1.1, Nat.shiftLeft 1 pw.1.2, 3 * pw.2)) ∧ ∀ pw ∈ _eg, (_v pw.1.1 pw.1.2 perm = true ∧ (_b below pw.1.2).testBit pw.1.1 = false) ∨ pw.1 ∈ _K := by
  induction fuel generalizing raw certs0 with
  | zero =>
      cases raw with
      | nil =>
          unfold _M at hdec
          cases _dF:Nat.ble 1 (certs0.map Prod.snd).sum
          · rw [_dF] at hdec
            cases hdec
          · rw [_dF] at hdec
            simp only [↓reduceIte,Option.some.injEq,Prod.mk.injEq] at hdec
            have h1:1≤(certs0.map Prod.snd).sum:=Nat.ble_eq.mp _dF
            exact ⟨certs0, by omega, hdec.1.symm, hdec.2.symm, _cb⟩
      | cons _ _ =>
          simp at hfuel
  | succ fuel ih =>
      cases raw with
      | nil =>
          unfold _M at hdec
          cases _dF:Nat.ble 1 (certs0.map Prod.snd).sum
          · rw [_dF] at hdec
            cases hdec
          · rw [_dF] at hdec
            simp only [↓reduceIte,Option.some.injEq,Prod.mk.injEq] at hdec
            have h1:1≤(certs0.map Prod.snd).sum:=Nat.ble_eq.mp _dF
            exact ⟨certs0, by omega, hdec.1.symm, hdec.2.symm, _cb⟩
      | cons _hg r1 =>
          cases r1 with
          | nil =>
              simp [_M] at hdec
          | cons w rest =>
              unfold _M at hdec
              dsimp only at hdec
              let u := Nat.land _hg 15
              let v := Nat.land (Nat.shiftRight _hg 4) 15
              let _cY := _v u v perm &&
                Nat.beq (Nat.land (Nat.shiftRight (_b below v) u) 1) 0
              cases hbad:(!(_cY || _cG u v _K) || Nat.beq w 0)
              · rw [hbad] at hdec
                simp only [Bool.false_eq_true, ↓reduceIte] at hdec
                rw [Bool.or_eq_false_iff] at hbad
                have hvalid_or : (_cY || _cG u v _K) = true := by
                  cases hv:(_cY || _cG u v _K)
                  · simp [hv] at hbad
                  · rfl
                have hpair_ok :
                    (_v u v perm=true∧(_b below v).testBit u=false) ∨
                    (u, v) ∈ _K := by
                  rw [Bool.or_eq_true] at hvalid_or
                  rcases hvalid_or with hvp | hmp
                  · rw [Bool.and_eq_true] at hvp
                    exact Or.inl ⟨hvp.1,(OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z6 (_b below v) u).mp hvp.2⟩
                  · exact Or.inr ((_fv u v _K).mp hmp)
                let certs1 : List ((Nat × Nat) × Nat) := ((u, v), w) :: certs0
                have hsum1 : (certs0.map Prod.snd).sum + w = (certs1.map Prod.snd).sum := by
                  simp [certs1,Nat.add_comm]
                have hacc1:(u,Nat.shiftLeft 1 v,3 * w) ::
                    certs0.map (fun pw => (pw.1.1,Nat.shiftLeft 1 pw.1.2,3 * pw.2)) =
                    certs1.map (fun pw => (pw.1.1,Nat.shiftLeft 1 pw.1.2,3 * pw.2)):=rfl
                rw [hsum1,hacc1] at hdec
                have hinv1:∀ pw ∈ certs1,
                    (_v pw.1.1 pw.1.2 perm=true∧(_b below pw.1.2).testBit pw.1.1=false) ∨
                    pw.1 ∈ _K := by
                  intro pw hpw
                  rcases List.mem_cons.mp hpw with rfl | hpw'
                  · exact hpair_ok
                  · exact _cb pw hpw'
                have hfuel' : rest.length ≤ fuel := by
                  simp only [List.length_cons] at hfuel
                  omega
                exact ih rest certs1 hfuel' hinv1 hdec
              · rw [hbad] at hdec
                simp at hdec
theorem _ej
    (rB s0 s1 s2:Nat)
    (below outL incL pds tds:List Nat)
    (gps:List (List Nat)) (c:Nat)
    (W_fn:Nat → Nat) (F_fn:Nat → Nat → Nat → Nat)
    (E:Nat) (C1:Nat → Nat → Nat)
    (BCols_masks:Finset Nat) (α_w:Nat → Nat)
    (perm_true:List Nat)
    (hout_len:outL.length=below.length)
    (_ek:_N rB s0 s1 s2 ≤ below.length)
    (hd_pred:∀ D ∈ _ar below pds tds, ∀ z < below.length,
      D.testBit z=true → Nat.land D (_b outL z)=0 →
      Nat.xor D (Nat.shiftLeft 1 z)=0∨Nat.xor D (Nat.shiftLeft 1 z) ∈ _ar below pds tds)
    (hW0:W_fn 0=1)
    (hWD:∀ D ∈ _ar below pds tds,
      W_fn D = ∑ z ∈ (Finset.range below.length).filter
        (fun z => D.testBit z=true∧Nat.land D (_b outL z)=0),
        W_fn (Nat.xor D (Nat.shiftLeft 1 z)))
    (hF0:∀ u < below.length, ∀ v < below.length,u ≠ v → F_fn u v 0=0)
    (hFD:∀ u < below.length, ∀ v < below.length,u ≠ v →
      ∀ D ∈ _ar below pds tds,
      F_fn u v D = ∑ z ∈ (Finset.range below.length).filter
        (fun z => D.testBit z=true∧Nat.land D (_b outL z)=0),
        (F_fn u v (Nat.xor D (Nat.shiftLeft 1 z)) +
          if z=u∧D.testBit v=false then W_fn (Nat.xor D (Nat.shiftLeft 1 z)) else 0))
    (hE_pos:0 < E)
    (hBCols:∀ M ∈ BCols_masks,
      M ∈ (0 :: _ar below pds tds) ∧
      Nat.land M ((Nat.shiftLeft 1 (_N rB s0 s1 s2)) - 1) =
        (Nat.shiftLeft 1 (_N rB s0 s1 s2)) - 1)
    (hE_eq:E = ∑ M ∈ BCols_masks, α_w M * W_fn M)
    (hC1_eq:∀ u < below.length, ∀ v < below.length,u ≠ v →
      (u < _N rB s0 s1 s2∨v < _N rB s0 s1 s2) →
      C1 u v = ∑ M ∈ BCols_masks, α_w M * F_fn u v M)
    (hC1_sum:∀ u < below.length, ∀ v < below.length,u ≠ v → C1 u v+C1 v u=E)
    (hperm_mem:perm_true ∈ gps)
    (_jC:perm_true.Nodup)
    (hperm_lt:∀ z ∈ perm_true,z < _N rB s0 s1 s2)
    (hperm_heavy:∀ u v,_v u v perm_true=true →
      (_b below v).testBit u=false → 2 * E < 3 * C1 u v)
    (hno_bal:∀ x < _N rB s0 s1 s2, ∀ y,
      _N rB s0 s1 s2 ≤ y → y < below.length →
      (_b below y).testBit x=false → (_b below x).testBit y=false →
      2 * E < 3 * C1 x y∨2 * E < 3 * C1 y x)
    (htag2_defect:∀ u < below.length, ∀ v < below.length,
      ((u < _N rB s0 s1 s2∧_N rB s0 s1 s2 ≤ v) ∨
       (v < _N rB s0 s1 s2∧_N rB s0 s1 s2 ≤ u)) →
      (_b below v).testBit u=false → (_b below u).testBit v=false →
      2 * E < 3 * C1 u v →
      let full := (Nat.shiftLeft 1 below.length) - 1
      let _ik := Nat.xor (_b below u) (Nat.shiftLeft 1 u)
      let _il := Nat.xor (_b below v) (Nat.shiftLeft 1 v)
      let dm := Nat.land _il (Nat.xor full _ik)
      let dp := Nat.land (_b outL u) (Nat.xor full (_b outL v))
      let slack := if v < _N rB s0 s1 s2 then 0 else 6 - _b incL v
      2 ≤ _w dm+_w dp+slack ∧
      ¬ (slack=0∧dm=0∧_D below dp=true)) :
    _aH rB s0 s1 s2 below outL incL pds tds gps c ≠ some true := by
  intro hcert
  have hnd:=_bP below pds tds
  have hd_sorted:(_ar below pds tds).Pairwise (· < ·):=hnd.1
  have hd_pos:∀ D ∈ _ar below pds tds,0 < D:=hnd.2.1
  unfold _aH at hcert
  cases hc0:Nat.beq c 0
  · rw [hc0] at hcert
    simp only [Bool.false_eq_true, ↓reduceIte] at hcert
    let _g := if Nat.beq rB 0 then s0 else if Nat.beq rB 1 then s0 + s1 else s0 + s1 + s2
    let _n := (Nat.shiftLeft 1 _g) - 1
    let dlist := match _ai (0 :: (below ++ pds ++ tds)) with
      | _ :: ds => ds
      | [] => []
    have _kl:_g=_N rB s0 s1 s2:=rfl
    have hdlist_eq:dlist=_ar below pds tds:=rfl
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
          let _hh := (_aP kF s2_st []).1
          let s' := (_aP kF s2_st []).2
          cases hvf:_V _g below.length _n below (_C 0 outL) dlist _hh
          · change (match _V _g below.length _n below (_C 0 outL) dlist _hh with
              | none => none
              | some _K => _)=some true at hcert
            rw [hvf] at hcert
            cases hcert
          · rename_i _K
            change (match _V _g below.length _n below (_C 0 outL) dlist _hh with
              | none => none
              | some _K => _)=some true at hcert
            rw [hvf] at hcert
            dsimp only at hcert
            cases hvpl:_aA _n below (_C 0 outL) dlist _K gps s'
            · change (if _aA _n below (_C 0 outL) dlist _K gps s' = true
                then some true else none)=some true at hcert
              rw [hvpl] at hcert
              simp at hcert
            · have hforced:=_eh _g below outL dlist W_fn F_fn E C1
                BCols_masks α_w hout_len hd_sorted hd_pos hd_pred hW0 hWD hF0 hFD
                hE_pos hBCols hE_eq hC1_eq hC1_sum hno_bal _hh _K hvf
              obtain ⟨_ef,sumW,prs,hdec,hdp_bound⟩ :=
                _fw _n below (_C 0 outL) dlist _K gps perm_true s'
                  hperm_mem hvpl
              obtain ⟨_eg,_dF,hsumW,hprs,hcerts_ok⟩ :=
                _du perm_true below _K _ef.length _ef []
                  sumW prs le_rfl (by intro pw hpw; cases hpw) hdec
              have hpw_props:∀ pw ∈ _eg,
                  pw.1.1 < below.length∧pw.1.2 < below.length∧pw.1.1 ≠ pw.1.2 ∧
                  (pw.1.1 < _g ∨ pw.1.2 < _g) ∧ 2 * E < 3 * C1 pw.1.1 pw.1.2 := by
                intro pw hpw
                rcases hcerts_ok pw hpw with ⟨happ,hnb⟩ | hfo
                · obtain ⟨hu_mem,hv_mem,huv_ne⟩:=_cZ pw.1.1 pw.1.2 perm_true _jC happ
                  have hub:pw.1.1 < _g:=hperm_lt pw.1.1 hu_mem
                  have hvb:pw.1.2 < _g:=hperm_lt pw.1.2 hv_mem
                  have hub_le:_g ≤ below.length:=_ek
                  exact ⟨by omega, by omega, huv_ne, Or.inl hub, hperm_heavy pw.1.1 pw.1.2 happ hnb⟩
                · exact hforced pw.1 hfo
              let weightedPairs := _eg.map (fun pw => (pw.1.1, pw.1.2, 3 * pw.2))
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
              have _jB:=_f8 outL dlist below.length weightedPairs W_fn F_fn
                hout_len hd_sorted hd_pos hd_pred hW0 hWD hwp0 hwpD
              dsimp only at _jB
              have hprs_eq : weightedPairs.map (fun p => (p.1, Nat.shiftLeft 1 p.2.1, p.2.2)) = prs := by
                rw [hprs]
                simp [weightedPairs,List.map_map,Function.comp_def]
              have hcols:∀ M ∈ BCols_masks,
                  (_eg.map (fun pw => 3 * pw.2 * F_fn pw.1.1 pw.1.2 M)).sum ≤
                    2 * (_eg.map Prod.snd).sum * W_fn M := by
                intro M hM
                have hbM:=hBCols M hM
                obtain ⟨h,hh_mem,hh_mask,hh_w,hh_phi⟩:=_jB M hbM.1
                rw [hprs_eq] at hh_mem
                have hbr_h : Nat.land h.mask _n = _n := by
                  rw [hh_mask]
                  exact hbM.2
                have hle:=hdp_bound h hh_mem hbr_h
                rw [hh_w,hh_phi,hsumW] at hle
                have hphi_map:(weightedPairs.map (fun p => p.2.2 * F_fn p.1 p.2.1 M)).sum =
                    (_eg.map (fun pw => 3 * pw.2 * F_fn pw.1.1 pw.1.2 M)).sum := by
                  simp [weightedPairs,List.map_map,Function.comp_def]
                rw [← hphi_map]
                exact hle
              exact _hj BCols_masks α_w W_fn
                (fun (p:Nat × Nat) M => F_fn p.1 p.2 M)
                E (fun (p:Nat × Nat) => C1 p.1 p.2)
                hE_pos hE_eq _eg _dF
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
              cases hg4:_p _n (_C 0 outL) dlist x y dir
              · change (if (!_p _n (_C 0 outL) dlist x y dir)=true
                  then none else _)=some true at hcert
                rw [hg4] at hcert
                simp at hcert
              · change (if (!_p _n (_C 0 outL) dlist x y dir)=true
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
                have hsp:=_bV outL dlist below.length
                  _n x y W_fn F_fn E C1 BCols_masks α_w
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
                  have hg4' : _p _n (_C 0 outL) dlist x y 0 = true := by
                    have htmp:=hg4
                    rw [hdir0] at htmp
                    exact htmp
                  change (let p := if Nat.beq dir 1 = true then (x, y) else (y, x)
                    let _ik := Nat.xor (_b below p.1) (Nat.shiftLeft 1 p.1)
                    let _il := Nat.xor (_b below p.2) (Nat.shiftLeft 1 p.2)
                    let dm := Nat.land _il (Nat.xor ((Nat.shiftLeft 1 below.length) - 1) _ik)
                    let dp := Nat.land (_b outL p.1) (Nat.xor ((Nat.shiftLeft 1 below.length) - 1) (_b outL p.2))
                    let slack := if Nat.ble (p.2 + 1) _g = true then 0 else 6 - _b incL p.2
                    if (Nat.ble (_w dm+_w dp+slack) 1 ||
                        (Nat.beq slack 0 && Nat.beq dm 0 && _D below dp))=true
                    then some true else none)=some true at hcert
                  simp only [hd1f,Bool.false_eq_true, ↓reduceIte] at hcert
                  have hdef:=htag2_defect y hyn x hxn (Or.inr ⟨hxb,hylo⟩)
                    hxy_f hyx_f (hsp.1 hg4')
                  dsimp only at hdef
                  have hslack:(if Nat.ble (x+1) _g=true then 0 else 6 - _b incL x) =
                      (if x < _N rB s0 s1 s2 then 0 else 6 - _b incL x) := by
                    have hbt : Nat.ble (x + 1) _g = true := Nat.ble_eq.mpr (by omega)
                    have hxb' : x < _N rB s0 s1 s2:=hxb
                    simp [hbt,hxb']
                  rw [← hslack] at hdef
                  cases hbad:(Nat.ble (_w (Nat.land (Nat.xor (_b below x) (Nat.shiftLeft 1 x))
                      (Nat.xor ((Nat.shiftLeft 1 below.length) - 1) (Nat.xor (_b below y) (Nat.shiftLeft 1 y)))) +
                    _w (Nat.land (_b outL y)
                      (Nat.xor ((Nat.shiftLeft 1 below.length) - 1) (_b outL x))) +
                    (if Nat.ble (x+1) _g=true then 0 else 6 - _b incL x)) 1 ||
                    (Nat.beq (if Nat.ble (x+1) _g=true then 0 else 6 - _b incL x) 0 &&
                     Nat.beq (Nat.land (Nat.xor (_b below x) (Nat.shiftLeft 1 x))
                       (Nat.xor ((Nat.shiftLeft 1 below.length) - 1) (Nat.xor (_b below y) (Nat.shiftLeft 1 y)))) 0 &&
                     _D below (Nat.land (_b outL y)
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
                  have hg4' : _p _n (_C 0 outL) dlist x y 1 = true := by
                    have htmp:=hg4
                    rw [hdir1] at htmp
                    exact htmp
                  change (let p := if Nat.beq dir 1 = true then (x, y) else (y, x)
                    let _ik := Nat.xor (_b below p.1) (Nat.shiftLeft 1 p.1)
                    let _il := Nat.xor (_b below p.2) (Nat.shiftLeft 1 p.2)
                    let dm := Nat.land _il (Nat.xor ((Nat.shiftLeft 1 below.length) - 1) _ik)
                    let dp := Nat.land (_b outL p.1) (Nat.xor ((Nat.shiftLeft 1 below.length) - 1) (_b outL p.2))
                    let slack := if Nat.ble (p.2 + 1) _g = true then 0 else 6 - _b incL p.2
                    if (Nat.ble (_w dm+_w dp+slack) 1 ||
                        (Nat.beq slack 0 && Nat.beq dm 0 && _D below dp))=true
                    then some true else none)=some true at hcert
                  simp only [hd1, ↓reduceIte] at hcert
                  have hdef:=htag2_defect x hxn y hyn (Or.inl ⟨hxb,hylo⟩)
                    hyx_f hxy_f (hsp.2.1 hg4')
                  dsimp only at hdef
                  have hslack:(if Nat.ble (y+1) _g=true then 0 else 6 - _b incL y) =
                      (if y < _N rB s0 s1 s2 then 0 else 6 - _b incL y) := by
                    have hbf : Nat.ble (y + 1) _g = false := by
                      cases hbt:Nat.ble (y+1) _g
                      · rfl
                      · have:=Nat.ble_eq.mp hbt
                        omega
                    have hny : ¬ y < _N rB s0 s1 s2 := by
                      change ¬ y < _g
                      omega
                    simp [hbf,hny]
                  rw [← hslack] at hdef
                  cases hbad:(Nat.ble (_w (Nat.land (Nat.xor (_b below y) (Nat.shiftLeft 1 y))
                      (Nat.xor ((Nat.shiftLeft 1 below.length) - 1) (Nat.xor (_b below x) (Nat.shiftLeft 1 x)))) +
                    _w (Nat.land (_b outL x)
                      (Nat.xor ((Nat.shiftLeft 1 below.length) - 1) (_b outL y))) +
                    (if Nat.ble (y+1) _g=true then 0 else 6 - _b incL y)) 1 ||
                    (Nat.beq (if Nat.ble (y+1) _g=true then 0 else 6 - _b incL y) 0 &&
                     Nat.beq (Nat.land (Nat.xor (_b below y) (Nat.shiftLeft 1 y))
                       (Nat.xor ((Nat.shiftLeft 1 below.length) - 1) (Nat.xor (_b below x) (Nat.shiftLeft 1 x)))) 0 &&
                     _D below (Nat.land (_b outL x)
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
          cases hg4:_p _n (_C 0 outL) dlist x y 2
          · change (if _p _n (_C 0 outL) dlist x y 2=true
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
            exact (_bV outL dlist below.length
              _n x y W_fn F_fn E C1 BCols_masks α_w
              hout_len hd_sorted hd_pos hd_pred hW0 hWD
              (hF0 x hxn y hyn hxy_ne) (hFD x hxn y hyn hxy_ne)
              hE_pos hBCols hE_eq (hC1_eq x hxn y hyn hxy_ne (Or.inl hxb))
              (hC1_sum x hxn y hyn hxy_ne)
              (hno_bal x hxb y hylo hyn hyx_f hxy_f)).2.2 hg4
        · rw [hg2] at hcert
          simp at hcert
  · rw [hc0] at hcert
    simp at hcert
def _fM:=_o.1.2.1.1.1.1
def _fx:=_o.1.2.1.1.1.2.1
noncomputable def μ (P : Type) [PartialOrder P] [Fintype P] (H : Finset P) (σ : P ≃ Fin (Fintype.card P)) : Finset P := by
 classical
 exact H.filter (fun y => ∀ z:P,z ∉ H → σ y < σ z)
def _dM (P:Type) [PartialOrder P] [Fintype P] [DecidableEq P]
  (H M:Finset P):Type :=
 {τ : {x:P // x ∉ M} ≃ Fin (Fintype.card {x:P // x ∉ M}) //
  StrictMono τ ∧
   ∀ y:{x:P // x ∉ M},y.1 ∈ H →
    ∃ z:{x:P // x ∉ M},z.1 ∉ H ∧ τ z < τ y}
def _ip (P:Type) [PartialOrder P] [Fintype P] [DecidableEq P]
  (M:Finset P):Type :=
 {π : ↥M ≃ Fin M.card // StrictMono π}
theorem _hU (P : Type) [PartialOrder P] [Fintype P] (H : Finset P) (σ : P ≃ Fin (Fintype.card P)) (x : P) : x ∈ μ P H σ ↔ x ∈ H ∧ ∀ z : P, z ∉ H → σ x < σ z := by
 classical
 simp only [μ,Finset.mem_filter]
theorem _km (P : Type) [PartialOrder P] [Fintype P] (H : Finset P) (σ : P ≃ Fin (Fintype.card P)) (x y : P) (hx : x ∈ μ P H σ) (hy : y ∉ μ P H σ) : σ x < σ y := by
 classical
 have hxout:∀ z:P,z ∉ H → σ x < σ z :=
  ((_hU P H σ x).mp hx).2
 by_contra hn
 have hle : σ y ≤ σ x:=le_of_not_gt hn
 have hyH : y ∈ H := by
  by_contra h
  exact hn (hxout y h)
 apply hy
 apply (_hU P H σ y).mpr
 exact ⟨hyH,fun z hz => lt_of_le_of_lt hle (hxout z hz)⟩
theorem _jD (P : Type) [PartialOrder P] [Fintype P] (H M : Finset P) (σ : P ≃ Fin (Fintype.card P)) (hMH : M ⊆ H) (hcut : ∀ x ∈ M, ∀ y : P, y ∉ M → σ x < σ y) (hgap : ∀ y ∈ H, y ∉ M → ∃ z : P, z ∉ H ∧ σ z < σ y) : μ P H σ = M := by
 classical
 ext x
 constructor
 ·intro hx
  by_contra h
  obtain ⟨z,hz,hzx⟩:=hgap x ((_hU P H σ x).mp hx).1 h
  exact (lt_asymm hzx) (((_hU P H σ x).mp hx).2 z hz)
 ·intro hx
  apply (_hU P H σ x).mpr
  refine ⟨hMH hx, ?_⟩
  intro z hz
  apply hcut x hx z
  intro hzm
  exact hz (hMH hzm)
theorem μ_gap (P : Type) [PartialOrder P] [Fintype P] (H : Finset P) (σ : P ≃ Fin (Fintype.card P)) (y : P) (hy : y ∈ H) (hym : y ∉ μ P H σ) : ∃ z : P, z ∉ H ∧ σ z < σ y := by
 classical
 have hn : ¬ ∀ z : P, z ∉ H → σ y < σ z := by
  intro h
  exact hym ((_hU P H σ y).mpr ⟨hy,h⟩)
 push_neg at hn
 obtain ⟨z,hz,hzy⟩:=hn
 refine ⟨z,hz, ?_⟩
 rcases lt_or_eq_of_le hzy with hlt | heq
 ·exact hlt
 ·have hzy' : z=y := σ.injective heq
  subst z
  exact (hz hy).elim
theorem _js (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] (H M : Finset P) (σ : P ≃ Fin (Fintype.card P)) (hMH : M ⊆ H) (hμ : μ P H σ = M) (y : {x : P // x ∉ M}) (hy : y.1 ∈ H) : ∃ z : {x : P // x ∉ M}, z.1 ∉ H ∧ σ z.1 < σ y.1 := by
 have hym : y.1 ∉ μ P H σ := by
  rw [hμ]
  exact y.2
 obtain ⟨z,hz,hzy⟩ := μ_gap P H σ y.1 hy hym
 refine ⟨⟨z, ?_⟩,hz,hzy⟩
 intro hzM
 exact hz (hMH hzM)
def _hH:=_o.1.2.1.1.1.2.2
theorem _ji (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] (H B M : Finset P) (_gt : ∀ x ∈ H, ∀ z : P, z ≤ x → z ∈ H) (hM : M ∈ _a0 P H B) (y : P) (hy : y ∈ M) (x : P) (hxy : x ≤ y) : x ∈ M := by
 have hm:=(_hH P H B M).mp hM
 exact hm.2.2 y hy x (_gt y (hm.1 hy) x hxy) hxy
theorem _hm (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] (H B : Finset P) (hBH : B ⊆ H) (_cH : ∀ x ∈ B, ∀ z : P, z ∉ H → x < z) (σ : P ≃ Fin (Fintype.card P)) (hσ : StrictMono σ) : μ P H σ ∈ _a0 P H B := by
 classical
 apply (_hH P H B (μ P H σ)).mpr
 refine ⟨?_, ?_, ?_⟩
 ·intro x hx
  exact ((_hU P H σ x).mp hx).1
 ·intro x hx
  apply (_hU P H σ x).mpr
  refine ⟨hBH hx, ?_⟩
  intro z hz
  exact hσ (_cH x hx z hz)
 ·intro x hx z hz hzx
  apply (_hU P H σ z).mpr
  refine ⟨hz, ?_⟩
  intro t ht
  have hxt:=((_hU P H σ x).mp hx).2 t ht
  rcases lt_or_eq_of_le hzx with hlt | heq
  ·exact lt_trans (hσ hlt) hxt
  ·subst z
   exact hxt
theorem _h0 (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] (H B : Finset P) (hBH : B ⊆ H) (_cH : ∀ x ∈ B, ∀ z : P, z ∉ H → x < z) (σ : P ≃ Fin (Fintype.card P)) (hσ : StrictMono σ) (u v : P) (hb : u ∈ B ∨ v ∈ B) (hu : u ∉ μ P H σ) : σ v < σ u := by
 have hBm:B ⊆ μ P H σ :=
  ((_hH P H B (μ P H σ)).mp
   (_hm P H B hBH _cH σ hσ)).2.1
 have hv : v ∈ μ P H σ := by
  rcases hb with huB | hvB
  ·exact (hu (hBm huB)).elim
  ·exact hBm hvB
 exact _km P H σ v u hv hu
noncomputable def _co (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] (H M : Finset P) (τ : _dM P H M) (π : _ip P M) : P ≃ Fin (Fintype.card P) := by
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
def _kg:=_o.1.2.1.1.2.1
def _iX:=_o.1.2.1.1.2.2.1
theorem _a4 (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] (H M : Finset P) (τ : _dM P H M) (π : _ip P M) (x : P) (hx : x ∈ M) : (_co P H M τ π x).val = (π.1 ⟨x, hx⟩).val := by
 classical
 unfold _co
 dsimp only
 have hsymm:(Equiv.sumCompl (· ∈ M)).symm x=Sum.inl ⟨x,hx⟩ :=
  (Equiv.sumCompl (· ∈ M)).symm_apply_eq.mpr rfl
 simp [hsymm]
theorem _aR (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] (H M : Finset P) (τ : _dM P H M) (π : _ip P M) (x : P) (hx : x ∉ M) : (_co P H M τ π x).val = M.card + (τ.1 ⟨x, hx⟩).val := by
 classical
 unfold _co
 dsimp only
 have hsymm:(Equiv.sumCompl (· ∈ M)).symm x=Sum.inr ⟨x,hx⟩ :=
  (Equiv.sumCompl (· ∈ M)).symm_apply_eq.mpr rfl
 simp [hsymm,Fintype.card_coe]
noncomputable def _h1 (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] (H B M : Finset P) (_gt : ∀ x ∈ H, ∀ z : P, z ≤ x → z ∈ H) (hM : M ∈ _a0 P H B) : _dM P H M × _ip P M ≃ {σ : P ≃ Fin (Fintype.card P) // StrictMono σ ∧ μ P H σ = M} := by
 classical
 have hMH:M ⊆ H:=((_hH P H B M).mp hM).1
 have mono (p:_dM P H M × _ip P M) :
   StrictMono (_co P H M p.1 p.2) := by
  intro a b hab
  rw [Fin.lt_def]
  by_cases ha:a ∈ M <;> by_cases hb:b ∈ M
  ·rw [_a4 P H M p.1 p.2 a ha,_a4 P H M p.1 p.2 b hb]
   exact p.2.2 hab
  ·rw [_a4 P H M p.1 p.2 a ha,_aR P H M p.1 p.2 b hb]
   have:=(p.2.1 ⟨a,ha⟩).isLt
   omega
  ·exact (ha (_ji P H B M _gt hM b hb a hab.le)).elim
  ·rw [_aR P H M p.1 p.2 a ha,_aR P H M p.1 p.2 b hb]
   exact Nat.add_lt_add_left (p.1.2.1 hab) M.card
 have mu_eq (p:_dM P H M × _ip P M) :
   μ P H (_co P H M p.1 p.2) = M := by
  apply _jD P H M (_co P H M p.1 p.2) hMH
  ·intro x hx y hy
   rw [Fin.lt_def,_a4 P H M p.1 p.2 x hx,
    _aR P H M p.1 p.2 y hy]
   have:=(p.2.1 ⟨x,hx⟩).isLt
   omega
  ·intro y hyH hyM
   obtain ⟨z,hzH,hzy⟩:=p.1.2.2 ⟨y,hyM⟩ hyH
   refine ⟨z.1,hzH, ?_⟩
   rw [Fin.lt_def,_aR P H M p.1 p.2 z.1 z.2,
    _aR P H M p.1 p.2 y hyM]
   exact Nat.add_lt_add_left hzy M.card
 let combine (p : _dM P H M × _ip P M) :
   {σ : P ≃ Fin (Fintype.card P) // StrictMono σ ∧ μ P H σ = M} :=
  ⟨_co P H M p.1 p.2,mono p,mu_eq p⟩
 have inj : Function.Injective combine := by
  intro p q h
  have valEq (x:P):(_co P H M p.1 p.2 x).val =
    (_co P H M q.1 q.2 x).val :=
   congrArg (fun s:{σ : P ≃ Fin (Fintype.card P) // StrictMono σ ∧ μ P H σ = M} =>
    (s.1 x).val) h
  apply Prod.ext
  ·apply Subtype.ext
   apply Equiv.ext
   intro y
   apply Fin.ext
   have hy:=valEq y.1
   rw [_aR P H M p.1 p.2 y.1 y.2,
    _aR P H M q.1 q.2 y.1 y.2] at hy
   exact Nat.add_left_cancel hy
  ·apply Subtype.ext
   apply Equiv.ext
   intro x
   apply Fin.ext
   have hx:=valEq x.1
   rw [_a4 P H M p.1 p.2 x.1 x.2,
    _a4 P H M q.1 q.2 x.1 x.2] at hx
   exact hx
 have surj : Function.Surjective combine := by
  rintro ⟨σ,hσ,hμ⟩
  let parts : {x : P // x ∈ M} ⊕ {x : P // x ∉ M} ≃ P := Equiv.sumCompl (· ∈ M)
  have cross (a:{x:P // x ∈ M}) (b:{x:P // x ∉ M}) :
    σ (parts (.inl a)) < σ (parts (.inr b)) :=
   _km P H σ a.1 b.1 (hμ.symm ▸ a.2) (hμ.symm ▸ b.2)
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
   obtain ⟨z,hzH,hzy⟩:=_js P H M σ hMH hμ y hyH
   refine ⟨z,hzH, ?_⟩
   have hlt:(σ z.1).val < (σ y.1).val:=hzy
   have htz:=top z
   change Fintype.card {x:P // x ∈ M} ≤ (σ z.1).val at htz
   change (σ z.1).val - M.card < (σ y.1).val - M.card
   omega
  let p : _dM P H M × _ip P M := (⟨τEq, τMono, τGap⟩, ⟨πEq, πMono⟩)
  refine ⟨p,Subtype.ext (Equiv.ext fun x => Fin.ext ?_)⟩
  by_cases hx:x ∈ M
  ·rw [show ((combine p).1 x).val=_ from _a4 P H M p.1 p.2 x hx]
   rfl
  ·rw [show ((combine p).1 x).val=_ from _aR P H M p.1 p.2 x hx]
   have htx:=top ⟨x,hx⟩
   change Fintype.card {x:P // x ∈ M} ≤ (σ x).val at htx
   change M.card+((σ x).val - M.card)=(σ x).val
   omega
 exact Equiv.ofBijective combine ⟨inj,surj⟩
theorem _d6 (P:Type) [PartialOrder P] [Fintype P] [DecidableEq P]
    (H B:Finset P)
    (hBH:B ⊆ H)
    (_gt:∀ x ∈ H, ∀ z:P,z ≤ x → z ∈ H)
    (hB_down:∀ x ∈ B, ∀ z ∈ H,z ≤ x → z ∈ B)
    (_cH:∀ x ∈ B, ∀ z:P,z ∉ H → x < z) :
    let _a0 : Finset (Finset P) := by
      classical
      exact H.powerset.filter (fun M => B ⊆ M ∧ ∀ x ∈ M, ∀ z ∈ H,z ≤ x → z ∈ M)
    ∃ α : Finset P → ℕ,
      _bi P [] = ∑ M ∈ _a0, α M * W P M ∧
      ∀ u ∈ H, ∀ v ∈ H,u ≠ v → (u ∈ B∨v ∈ B) →
        _bi P [(u, v)] = ∑ M ∈ _a0, α M * F P u v M := by
  classical
  let C : Finset (Finset P) := _a0 P H B
  change ∃ α : Finset P → ℕ,
    _bi P [] = ∑ M ∈ C, α M * W P M ∧
    ∀ u ∈ H, ∀ v ∈ H,u ≠ v → (u ∈ B∨v ∈ B) →
      _bi P [(u,v)] = ∑ M ∈ C, α M * F P u v M
  letI (M : Finset P) : Fintype (_dM P H M) := by
    unfold _dM
    infer_instance
  letI (M : Finset P) : Fintype (_ip P M) := by
    unfold _ip
    infer_instance
  let α : Finset P → ℕ :=
    fun M => if M ∈ C then Fintype.card (_dM P H M) else 0
  refine ⟨α, ?_, ?_⟩
  · rw [_kg,Nat.card_eq_fintype_card, ← Finset.card_univ]
    let AllExt := {σ : P ≃ Fin (Fintype.card P) // StrictMono σ}
    rw [Finset.card_eq_sum_card_fiberwise
      (f:=fun s:AllExt => μ P H s.1) (t:=C)
      (fun s _ => _hm P H B hBH _cH s.1 s.2)]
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
    rw [hfib, ← Fintype.card_congr (_h1 P H B M _gt hM),Fintype.card_prod]
    have hw : Fintype.card (_ip P M) = W P M := by
      unfold W _ip
      exact Nat.card_eq_fintype_card.symm
    rw [hw]
  · intro u hu v hv _ hb
    rw [_iX,Nat.card_eq_fintype_card, ← Finset.card_univ]
    let PairExt := {σ : P ≃ Fin (Fintype.card P) // StrictMono σ ∧ σ u < σ v}
    rw [Finset.card_eq_sum_card_fiberwise
      (f:=fun s:PairExt => μ P H s.1) (t:=C)
      (fun s _ => _hm P H B hBH _cH s.1 s.2.1)]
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
        let pe := _h1 P H B M _gt hM
        refine
          { toFun:=fun s =>
              let p := pe.symm ⟨s.1.1, s.1.2.1, s.2⟩
              (p.1, ⟨p.2.1, p.2.2, by
                have heq:pe p=⟨s.1.1,s.1.2.1,s.2⟩:=pe.apply_symm_apply _
                have hlt : (pe p).1 u < (pe p).1 v := by
                  rw [heq]
                  exact s.1.2.2
                rw [Fin.lt_def] at hlt ⊢
                have h1:=_a4 P H M p.1 p.2 u huM
                have h2:=_a4 P H M p.1 p.2 v hvM
                change ((pe p).1 u).val=_ at h1
                change ((pe p).1 v).val=_ at h2
                omega⟩)
            invFun:=fun q =>
              let s := pe (q.1, ⟨q.2.1, q.2.2.1⟩)
              ⟨⟨s.1, s.2.1, by
                rw [Fin.lt_def]
                have h1:=_a4 P H M q.1 ⟨q.2.1,q.2.2.1⟩ u huM
                have h2:=_a4 P H M q.1 ⟨q.2.1,q.2.2.1⟩ v hvM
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
        have hw : W P M = Fintype.card (_ip P M) := by
          unfold W _ip
          exact Nat.card_eq_fintype_card
        rw [hF,hw, ← Fintype.card_subtype, ← Fintype.card_prod]
        apply Fintype.card_congr
        refine Equiv.trans ?_ (_h1 P H B M _gt hM).symm
        exact
          { toFun:=fun s => ⟨s.1.1,s.1.2.1,s.2⟩
            invFun:=fun s =>
              ⟨⟨s.1,s.2.1,_km P H s.1 u v (s.2.2.symm ▸ huM) (s.2.2.symm ▸ hvM)⟩,s.2.2⟩
            left_inv := fun s => by apply Subtype.ext; apply Subtype.ext; rfl
            right_inv := fun s => by apply Subtype.ext; rfl }
    · have hF : F P u v M = 0 := by
        simp only [F,dif_neg huM]
      rw [hF,Nat.mul_zero,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
      intro s _ hμs
      have hrev:=_h0 P H B hBH _cH s.1 s.2.1 u v hb (hμs.symm ▸ huM)
      exact lt_asymm s.2.2 hrev
def _bd:=_o.1.2.1.1.2.2.2
def _iq:=_o.1.2.1.2.1.1
def _bo:=_o.1.2.1.2.1.2.1
def _bx:=_o.1.2.1.2.1.2.2
def _dz:=_o.1.2.1.2.2.1
def _iH:=_o.1.2.1.2.2.2.1
def _dl:=_o.1.2.1.2.2.2.2
def _cu:=_o.1.2.2.1.1.1
def _P (P:Type) [PartialOrder P] [Fintype P]
    (_e:P → P → Prop) (r t:ℕ) (st:_b4):Prop :=
  let prev := _k P _e r t
  let curL := _F P _e r t
  st.depth=t ∧
  st.s1=(if t=0 then 0 else (_d P 1 ∩ _aa P r).ncard) ∧
  st.s2=(if t≤1 then 0 else (_d P 2 ∩ _aa P r).ncard) ∧
  st.prevM=Nat.shiftLeft ((Nat.shiftLeft 1 curL.length) - 1) (prev.length - curL.length) ∧
  st.below=_c prev ∧
  st.outL=_B prev ∧
  st.incL=_t prev ∧
  _G st.below st.rps st.pds st.trs st.tds
    (fun i j => ∃ (hi:i < prev.length) (hj:j < prev.length),
      ¬ prev[i] ≤ prev[j] ∧ ¬ prev[j] ≤ prev[i])
noncomputable def _cQ (P:Type) [PartialOrder P] [Fintype P]
  (_e:P → P → Prop) (r K:ℕ):List (List ℕ) :=
 (List.range K).map (fun t => (_F P _e r (t+1)).map (_i (_k P _e r t)))
def _fa:=_o.1.2.2.1.1.2.1
def _bF:=_o.1.2.2.1.1.2.2
def _bk:=_o.1.2.2.1.2.1
def _el:=_o.1.2.2.1.2.2.1
def _ez:=_o.1.2.2.1.2.2.2
def _cL:=_o.1.2.2.2.1.1
def _gW:=_o.1.2.2.2.1.2.1
theorem _hn :
  ∀ {P:Type} [PartialOrder P] (_a:List P) (w:P),_i _a w < 2 ^ _a.length:=_o.1.2.2.2.1.2.2
theorem _ay :
  ∀ {P:Type} [Fintype P] (r:P → P → Prop) (S:Set P) (x:P),x ∈ _S r S ↔ x ∈ S:=_o.1.2.2.2.2.1.1
theorem _eA :
  ∀ {P:Type} [Fintype P] (r:P → P → Prop) (S:Set P),(_S r S).Nodup:=_o.1.2.2.2.2.1.2
theorem _l :
  ∀ {P:Type} [PartialOrder P] (_a:List P),(_c _a).length=_a.length:=_o.1.2.2.2.2.2.1
theorem _fb :
  ∀ {P:Type} [PartialOrder P] (_a:List P),(_B _a).length=_a.length:=_o.1.2.2.2.2.2.2
theorem _dv :
  ∀ {P:Type} [PartialOrder P] (_a:List P),(_t _a).length=_a.length:=_o.2.1.1.1.1.1
def _fy:=_o.2.1.1.1.1.2.2
theorem _aK :
  ∀ {P:Type} [PartialOrder P] (_a:List P)
  (w:P) (i:ℕ),
 (_i _a w).testBit i =
  (by classical exact decide (∃ hi : i < _a.length, _a[i] < w)) := _o.2.1.1.1.2.1
theorem _I :
  ∀ {P:Type} [PartialOrder P] (_a:List P)
  {j:ℕ} (hj:j < _a.length) (i:ℕ),
 (_b (_c _a) j).testBit i =
  (by classical exact decide (∃ hi : i < _a.length, _a[i] ≤ _a[j])) := _o.2.1.1.1.2.2.1
theorem _aO :
  ∀ {P:Type} [PartialOrder P] (_a:List P)
  {i:ℕ} (hi:i < _a.length) (j:ℕ),
 (_b (_B _a) i).testBit j =
  (by classical exact decide (∃ hj : j < _a.length, _a[i] < _a[j])) := _o.2.1.1.1.2.2.2
theorem _aj :
  ∀ {P:Type} [Fintype P] (r:P → P → Prop) (S:Set P),(_S r S).length=S.ncard:=_o.2.1.1.2.1.1
theorem _h2 :
  ∀ {P:Type} [Fintype P] (r:P → P → Prop) (S:Set P) (_fc:∀ a ∈ S, ∀ b ∈ S,a ≠ b → r a b∨r b a) (_cf:∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,r a b → r b c → r a c),(_S r S).Pairwise r:=_o.2.1.1.2.1.2.1
def _aI:=_o.2.1.1.2.1.2.2
def _a9:=_o.2.1.1.2.2.1
def _aE:=_o.2.1.1.2.2.2.1
def _a5:=_o.2.1.1.2.2.2.2
theorem _aw :
  ∀ {P:Type} [PartialOrder P] [Fintype P]
  (_a:List P) (_ab:_a.Nodup) {i:ℕ} (hi:i < _a.length),
 _b (_t _a) i =
  ({z:P | z ∈ _a ∧ ¬ _a[i] ≤ z ∧ ¬ z ≤ _a[i]}:Set P).ncard:=_o.2.1.2.1.1.1
theorem _cp :
  ∀ {P:Type} [PartialOrder P] (v1 v2:List P) (hno_le:∀ a ∈ v1, ∀ b ∈ v2, ¬ b ≤ a),(_c (v1 ++ v2)).take v1.length=_c v1:=_o.2.1.2.1.1.2.1
theorem _ho :
  ∀ {P:Type} [PartialOrder P] (_a:List P) (_cc:_a.length=2) (_dA:∀ i (hi:i < 2) j (hj:j < 2),i ≠ j → ¬ _a[i]'(_cc ▸ hi) ≤ _a[j]'(_cc ▸ hj)),_c _a=[1,2]∧_B _a=[0,0]∧_t _a=[1,1]∧_G [1,2] [3] [3] [] [] (fun i j => ∃ (hi:i < _a.length) (hj:j < _a.length), ¬ _a[i] ≤ _a[j] ∧ ¬ _a[j] ≤ _a[i]):=_o.2.1.2.1.1.2.2
theorem _gu :
  ∀ {P:Type} [PartialOrder P] (_a:List P) (_cc:_a.length=3) (_dA:∀ i (hi:i < 3) j (hj:j < 3),i ≠ j → ¬ _a[i]'(_cc ▸ hi) ≤ _a[j]'(_cc ▸ hj)),_c _a=[1,2,4]∧_B _a=[0,0,0]∧_t _a=[2,2,2]∧_G [1,2,4] [3,5,6] [3,5,6] [7] [7] (fun i j => ∃ (hi:i < _a.length) (hj:j < _a.length), ¬ _a[i] ≤ _a[j] ∧ ¬ _a[j] ≤ _a[i]):=_o.2.1.2.1.2.1
private structure _z (n:ℕ) where
 val:Fin n
deriving DecidableEq
private noncomputable instance (n:ℕ):Fintype (_z n) :=
  Fintype.ofEquiv (Fin n)
    { toFun:=fun i => ⟨i⟩
      invFun:=fun i => i.val
      left_inv := by intro i; rfl
      right_inv := by intro i; cases i; rfl }
theorem _cg {P : Type} [PartialOrder P] [Fintype P] (_a : List P) (_ab : _a.Nodup) (_cC : ∀ s : Finset P, (s : Set P).Pairwise (fun a b => ¬ a ≤ b) → s.card ≤ 3) (rps pds trs tds : List ℕ) (_cb : _G (_c _a) rps pds trs tds (fun i j => ∃ (hi : i < _a.length) (hj : j < _a.length), ¬ _a[i] ≤ _a[j] ∧ ¬ _a[j] ≤ _a[i])) (M : ℕ) (hM_lt : M < 2 ^ _a.length) (hM_down : ∀ j (hj : j < _a.length), M.testBit j = true → ∀ i (hi : i < _a.length), _a[i] ≤ _a[j] → M.testBit i = true) : M ∈ 0 :: _ar (_c _a) pds tds := by
  classical
  have _jE (a b k:ℕ) :
      (Nat.lor a b).testBit k = (a.testBit k || b.testBit k) := by
    first
    | solve | simp
    | solve | simp [Nat.testBit_lor]
    | solve | simp [Nat.lor,Nat.testBit_or]
    | exact Nat.testBit_lor a b k
  have _be (a:Fin _a.length) (k:ℕ) :
      (_b (_c _a) a.val).testBit k =
        decide (∃ hk:k < _a.length,_a[k] ≤ _a[a.val]) :=
    _I _a a.isLt k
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
  rw [(_bP (_c _a) pds tds).2.2]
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
        Function.Injective (fun i : _z _a.length => i.val.val) := by
      intro x y h
      cases x with
      | mk x =>
        cases y with
        | mk y =>
          have hxy:x=y:=Fin.ext h
          subst y
          rfl
    have hinj :
        Function.Injective (fun i : _z _a.length => _a[i.val.val]) := by
      intro i j hij
      apply hidxinj
      exact _ab.getElem_inj_iff.mp hij
    letI:PartialOrder (_z _a.length) :=
      PartialOrder.lift
        (fun i:_z _a.length => _a[i.val.val]) hinj
    let emb : _z _a.length ↪ P :=
      ⟨fun i => _a[i.val.val],hinj⟩
    have _kn:∀ s:Finset (_z _a.length),
        (s:Set (_z _a.length)).Pairwise (fun a b => ¬ a ≤ b) →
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
      simpa using _cC (s.map emb) ht
    let D : Finset (_z _a.length) :=
      Finset.univ.filter (fun x => M.testBit x.val.val=true)
    have hDne : D.Nonempty := by
      obtain ⟨k,hk,hb⟩:=hsome
      exact ⟨⟨⟨k, hk⟩⟩, by simp [D, hb]⟩
    have hDdown :
        ∀ x ∈ D, ∀ y : _z _a.length, y ≤ x → y ∈ D := by
      intro x hx y hyx
      have hxbit : M.testBit x.val.val = true := by simpa [D] using hx
      have hybit:=hM_down x.val.val x.val.isLt hxbit
        y.val.val y.val.isLt hyx
      simpa [D] using hybit
    let A : Finset (_z _a.length) :=
      D.filter (fun a => ∀ b ∈ D, ¬ a < b)
    have hgen:=OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z19
      (_z _a.length) _kn D hDne hDdown
    change (A:Set (_z _a.length)).Pairwise
        (fun a b => ¬ a ≤ b) ∧
      (1 ≤ A.card∧A.card≤3) ∧
      D=A.biUnion (fun a => Finset.univ.filter (fun x => x ≤ a)) at hgen
    rcases hgen with ⟨_dA,_ga,hDeq⟩
    have _dt (k:ℕ) (hk:k < _a.length) :
        M.testBit k=true ↔
          ∃ a ∈ A, _a[k] ≤ _a[a.val.val] := by
      have hh:=congrArg
        (fun s:Finset (_z _a.length) =>
          (⟨⟨k,hk⟩⟩:_z _a.length) ∈ s) hDeq
      have hh' : M.testBit k=true ↔
          ∃ a ∈ A, (⟨⟨k, hk⟩⟩ : _z _a.length) ≤ a := by
        simpa [D] using hh
      change M.testBit k=true ↔
        ∃ a ∈ A,_a[k] ≤ _a[a.val.val] at hh'
      exact hh'
    have hinc (a b:_z _a.length) (ha:a ∈ A) (hb:b ∈ A)
        (hab:a ≠ b) :
        ¬ _a[a.val.val] ≤ _a[b.val.val] ∧
          ¬ _a[b.val.val] ≤ _a[a.val.val] := by
      exact ⟨_dA ha hb hab,_dA hb ha (Ne.symm hab)⟩
    rcases _cb with ⟨_cc,hpairs,hpairs_complete,htriples,
      htriple_down,htriples_complete⟩
    have hone (a:_z _a.length) (heq:A={a}) :
        M ∈ _c _a := by
      have hm : M = _b (_c _a) a.val.val := by
        apply hbits
        intro k
        by_cases hk:k < _a.length
        · simp [_be,_dt k hk,heq,hk]
        · have hf := hhigh k (by omega)
          simp [_be,hk,hf]
      rw [hm, _as _ _ (by simpa [_l] using a.val.isLt)]
      exact List.getElem_mem (by simpa [_l] using a.val.isLt)
    have htwo (b a:_z _a.length) (hba:b.val.val < a.val.val)
        (heq : A = {b, a}) : M ∈ pds := by
      have hb : b ∈ A := by simp [heq]
      have ha : a ∈ A := by simp [heq]
      have hne : b ≠ a := by
        intro h
        have hh:=congrArg (fun x:_z _a.length => x.val.val) h
        omega
      have hi:=hinc b a hb ha hne
      have hm:M=Nat.lor (_b (_c _a) b.val.val)
          (_b (_c _a) a.val.val) := by
        apply hbits
        intro k
        by_cases hk:k < _a.length
        · simp [_jE,_be,_dt k hk,heq,hk]
        · have hf := hhigh k (by omega)
          simp [_jE,_be,hk,hf]
      obtain ⟨idx,_gb,_,hp⟩ :=
        hpairs_complete b.val.val a.val.val hba
          (by simpa [_l] using a.val.isLt)
          ⟨b.val.isLt,a.val.isLt,hi⟩
      have hidx' : idx < pds.length := by omega
      rw [hm, ← hp,_as pds idx hidx']
      exact List.getElem_mem hidx'
    have hthree (c b a:_z _a.length)
        (hcb:c.val.val < b.val.val) (hba:b.val.val < a.val.val)
        (heq : A = {c, b, a}) : M ∈ tds := by
      have hc : c ∈ A := by simp [heq]
      have hb : b ∈ A := by simp [heq]
      have ha : a ∈ A := by simp [heq]
      have hcbne : c ≠ b := by
        intro h
        have hh:=congrArg (fun x:_z _a.length => x.val.val) h
        omega
      have hcane : c ≠ a := by
        intro h
        have hh:=congrArg (fun x:_z _a.length => x.val.val) h
        omega
      have hbane : b ≠ a := by
        intro h
        have hh:=congrArg (fun x:_z _a.length => x.val.val) h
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
        · simp [_jE,_be,_dt k hk,heq,hk,or_assoc]
        · have hf := hhigh k (by omega)
          simp [_jE,_be,hk,hf]
      have ht:=(htriples_complete c.val.val b.val.val a.val.val hcb hba
        (by simpa [_l] using a.val.isLt)
        ⟨c.val.isLt,b.val.isLt,hicb⟩
        ⟨c.val.isLt,a.val.isLt,hica⟩
        ⟨b.val.isLt,a.val.isLt,hiba⟩).2
      rw [hm]
      exact ht
    have _i9 : A.card = 1 ∨ A.card = 2 ∨ A.card = 3 := by omega
    rcases _i9 with h1 | h2 | h3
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
theorem _d7 (P:Type) [PartialOrder P] [Fintype P]
    (_cC:∀ s:Finset P,(s:Set P).Pairwise (fun a b => ¬ a ≤ b) → s.card≤3)
    (_e:P → P → Prop) (r _g:ℕ)
    (_j7:_g≤(_f P _e r).length)
    (_ir:∀ i (hi:i < (_f P _e r).length),
      (_f P _e r)[i] ∈ _bm P r ↔ i < _g)
    (rps pds trs tds:List ℕ)
    (_cb:_G (_c (_f P _e r)) rps pds trs tds
      (fun i j => ∃ (hi:i < (_f P _e r).length)
        (hj:j < (_f P _e r).length),
        ¬ (_f P _e r)[i]≤(_f P _e r)[j] ∧
        ¬ (_f P _e r)[j]≤(_f P _e r)[i])) :
    let _a := _f P _e r
    let _n := (Nat.shiftLeft 1 _g) - 1
    let BCols_masks : Finset ℕ :=
      ((0 :: _ar (_c _a) pds tds).toFinset).filter
        (fun M => Nat.land M _n=_n)
    ∃ α_w:ℕ → ℕ,
      _bi P [] = ∑ M ∈ BCols_masks, α_w M * _e4 _a M ∧
      ∀ u (hu:u < _a.length), ∀ v (hv:v < _a.length),
        u ≠ v → (u < _g∨v < _g) →
        _bi P [(_a[u],_a[v])] =
          ∑ M ∈ BCols_masks, α_w M * _e5 _a u v M := by
  classical
  let _a := _f P _e r
  let H : Finset P := (_aa P r).toFinset
  let B : Finset P := (_bm P r).toFinset
  let _a0 : Finset (Finset P) :=
    H.powerset.filter
      (fun S => B ⊆ S ∧ ∀ x ∈ S, ∀ z ∈ H,z ≤ x → z ∈ S)
  let _n := Nat.shiftLeft 1 _g - 1
  let masks : Finset ℕ :=
    ((0 :: _ar (_c _a) pds tds).toFinset).filter
      (fun M => Nat.land M _n=_n)
  have hBH : B ⊆ H := by
    intro x hx
    have hxB : x ∈ _bm P r := by simpa [B] using hx
    have hxH:=_bk P r hxB
    simpa [H] using hxH
  have hHdown : ∀ x ∈ H, ∀ z : P, z ≤ x → z ∈ H := by
    intro x hx z hzx
    have hxH : x ∈ _aa P r := by simpa [H] using hx
    simpa [H] using _bF P r x hxH z hzx
  have hBdown : ∀ x ∈ B, ∀ z ∈ H, z ≤ x → z ∈ B := by
    intro x hx z _ hzx
    have hxB : x ∈ _bm P r := by simpa [B] using hx
    simpa [B] using _fa P r x hxB z hzx
  have hBout : ∀ x ∈ B, ∀ z : P, z ∉ H → x < z := by
    intro x hx z hz
    have hxB : x ∈ _bm P r := by simpa [B] using hx
    have hzH : z ∉ _aa P r := by simpa [H] using hz
    exact _el P r x hxB z hzH
  obtain ⟨α,hE,hC⟩ :=
    _d6 P H B hBH hHdown hBdown hBout
  have hcol (S:Finset P) (hS:S ∈ _a0) :
      S ⊆ H ∧ B ⊆ S ∧ ∀ x ∈ S, ∀ z ∈ H, z ≤ x → z ∈ S := by
    simpa only [_a0,Finset.mem_filter,Finset.mem_powerset] using hS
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
  have _bR (S:Finset P) (hS:S ∈ _a0) :
      _cn _a (enc S) = S := by
    ext x
    constructor
    · intro hx
      simp only [_cn,Finset.mem_biUnion,Finset.mem_filter,
        Finset.mem_range] at hx
      obtain ⟨i,⟨hi,hb⟩,hx⟩:=hx
      have heq : _a[i] = x := (by simpa [hi] using hx : x = _a[i]).symm
      have hm : ∃ hj : i < _a.length, _a[i] ∈ S := by
        simpa [hencbit] using hb
      simpa [heq] using hm.choose_spec
    · intro hx
      have hxH:x ∈ H:=(hcol S hS).1 hx
      have hxverts : x ∈ _a := by
        apply (_aE P _e r x).2
        simpa [H] using hxH
      obtain ⟨i,hi,heq⟩:=List.mem_iff_getElem.mp hxverts
      simp only [_cn,Finset.mem_biUnion,Finset.mem_filter,
        Finset.mem_range]
      refine ⟨i,⟨hi, ?_⟩, ?_⟩
      · have hm:∃ hj:i < _a.length,_a[i] ∈ S :=
          ⟨hi, by simpa [heq] using hx⟩
        simpa [hencbit] using hm
      · simpa [hi] using heq.symm
  have hbr :
      _n = ∑ i ∈ (Finset.range _g).filter (fun _ => True), 2 ^ i := by
    simp only [Finset.filter_true]
    dsimp [_n]
    rw [Nat.shiftLeft_eq]
    simpa using (hgeom _g).symm
  have hbrbit (i : ℕ) : _n.testBit i = decide (i < _g) := by
    rw [hbr,OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z35]
    simp
  have hencmem (S : Finset P) (hS : S ∈ _a0) : enc S ∈ masks := by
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
        have hh:=(_aE P _e r _a[i]).1 hm
        simpa [H] using hh
      have hiS:_a[i] ∈ S:=(hcol S hS).2.2 _ hjS _ hiH hij
      have ht:∃ hk:i < _a.length,_a[i] ∈ S:=⟨hi,hiS⟩
      simpa [hencbit] using ht
    have hnode:enc S ∈ 0 :: _ar (_c _a) pds tds :=
      _cg _a (_a5 P _e r)
        _cC rps pds trs tds _cb (enc S) (henclt S) hdown
    have hland : Nat.land (enc S) _n = _n := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi:i < _g
      · have hiv:i < _a.length:=lt_of_lt_of_le hi _j7
        have hiB : _a[i] ∈ B := by
          have hh:=(_ir i hiv).2 hi
          simpa [B] using hh
        have hiS:_a[i] ∈ S:=(hcol S hS).2.1 hiB
        have ht:∃ hk:i < _a.length,_a[i] ∈ S:=⟨hiv,hiS⟩
        have _dY : (enc S).testBit i = true := by
          simpa [hencbit] using ht
        simp [Nat.testBit_land,hbrbit,hi,_dY]
      · simp [Nat.testBit_land,hbrbit,hi]
    change enc S ∈
      ((0 :: _ar (_c _a) pds tds).toFinset).filter
        (fun M => Nat.land M _n=_n)
    apply Finset.mem_filter.mpr
    refine ⟨?_,hland⟩
    simpa only [List.mem_toFinset] using hnode
  have hencinj :
      ∀ S ∈ _a0, ∀ T ∈ _a0, enc S = enc T → S = T := by
    intro S hS T hT h
    calc
      S=_cn _a (enc S):=(_bR S hS).symm
      _=_cn _a (enc T):=congrArg (_cn _a) h
      _=T:=_bR T hT
  let imgs := _a0.image enc
  let αw : ℕ → ℕ := fun M =>
    if M ∈ imgs then α (_cn _a M) else 0
  have himgsub : imgs ⊆ masks := by
    intro M hM
    obtain ⟨S,hS,rfl⟩:=Finset.mem_image.mp hM
    exact hencmem S hS
  have hsum (g:ℕ → ℕ) :
      (∑ M ∈ masks, αw M * g M) =
        ∑ S ∈ _a0, α S * g (enc S) := by
    calc
      (∑ M ∈ masks, αw M * g M) =
          ∑ M ∈ imgs, αw M * g M := by
        symm
        apply Finset.sum_subset himgsub
        intro M hM hn
        simp [αw,hn]
      _ = ∑ S ∈ _a0, αw (enc S) * g (enc S) := by
        rw [Finset.sum_image]
        intro S hS T hT h
        exact hencinj S hS T hT h
      _ = ∑ S ∈ _a0, α S * g (enc S) := by
        apply Finset.sum_congr rfl
        intro S hS
        have hm:enc S ∈ imgs:=Finset.mem_image_of_mem enc hS
        simp [αw,hm,_bR S hS]
  refine ⟨αw, ?_, ?_⟩
  · change _bi P [] = ∑ M ∈ masks, αw M * _e4 _a M
    calc
      _bi P [] = ∑ S ∈ _a0, α S * W P S:=hE
      _ = ∑ S ∈ _a0, α S * _e4 _a (enc S) := by
        apply Finset.sum_congr rfl
        intro S hS
        simp [_e4,_bR S hS]
      _ = ∑ M ∈ masks, αw M * _e4 _a M:=(hsum _).symm
  · intro u hu v hv huv hb
    have huH : _a[u] ∈ H := by
      have hm:_a[u] ∈ _a:=List.getElem_mem hu
      have hh:=(_aE P _e r _a[u]).1 hm
      simpa [H] using hh
    have hvH : _a[v] ∈ H := by
      have hm:_a[v] ∈ _a:=List.getElem_mem hv
      have hh:=(_aE P _e r _a[v]).1 hm
      simpa [H] using hh
    have huv' : _a[u] ≠ _a[v] := by
      intro heq
      apply huv
      have hn:_a.Nodup:=_a5 P _e r
      first
      | exact (List.Nodup.getElem_inj_iff hn).mp heq
      | exact (List.Nodup.getElem_inj_iff hn hu hv).mp heq
      | exact hn.getElem_inj heq
      | exact (List.getElem_inj_iff hn).mp heq
      | aesop
    have hb' : _a[u] ∈ B ∨ _a[v] ∈ B := by
      rcases hb with h | h
      · left
        have hh:=(_ir u hu).2 h
        simpa [B] using hh
      · right
        have hh:=(_ir v hv).2 h
        simpa [B] using hh
    change _bi P [(_a[u],_a[v])] =
      ∑ M ∈ masks, αw M * _e5 _a u v M
    calc
      _bi P [(_a[u],_a[v])] =
          ∑ S ∈ _a0, α S * F P _a[u] _a[v] S :=
        hC _a[u] huH _a[v] hvH huv' hb'
      _ = ∑ S ∈ _a0, α S * _e5 _a u v (enc S) := by
        apply Finset.sum_congr rfl
        intro S hS
        have hu' : u < _a.length:=hu
        have hv' : v < _a.length:=hv
        simp only [_e5,dif_pos hu',dif_pos hv',_bR S hS]
      _ = ∑ M ∈ masks, αw M * _e5 _a u v M:=(hsum _).symm
theorem _fd :
  ∀ {P:Type} [PartialOrder P]
  (_a:List P) (S:Set P) [DecidablePred (· ∈ S)]
  (hdown:∀ w ∈ S, ∀ z:P,z ≤ w → z ∈ S),
 let keep := (List.range _a.length).filter
  (fun i => if hi:i < _a.length then decide (_a[i] ∈ S) else false)
 keep.Pairwise (· < ·) ∧
 (∀ w ∈ S, ∀ b,(_i _a w).testBit b=true → b ∈ keep) ∧
 (∀ w ∈ S,_br (_i _a w) 0 keep 0 =
  _i (_a.filter (fun x => decide (x ∈ S))) w):=_o.2.1.2.1.2.2.1
def _dZ:=_o.2.1.2.1.2.2.2
def _Y:=_o.2.1.2.2.1.1
def _ba:=_o.2.1.2.2.1.2.1
def _gv:=_o.2.1.2.2.1.2.2
def _h3:=_o.2.1.2.2.2.1.1
def _h4:=_o.2.1.2.2.2.1.2
def _h5:=_o.2.1.2.2.2.2.1
def _h6:=_o.2.1.2.2.2.2.2
def _is:=_o.2.2.1.1.1.1
theorem _gO :
    ∀ {P:Type} (_a:List P) (_e:P → P → Prop) (_g:ℕ)
    (_ab:_a.Nodup) (_j7:_g ≤ _a.length)
    (_hp:∀ x:P, ¬ _e x x)
    (_fc:∀ x y:P,x ≠ y → _e x y∨_e y x)
    (_cf:∀ x y z:P,_e x y → _e y z → _e x z),
  let perm := _e2 _a _e _g
  perm.length=_g ∧
  perm.Nodup ∧
  (∀ v ∈ perm,v < _g) ∧
  (∀ u (hu:u < _g) v (hv:v < _g),
    _v u v perm=true ↔
      _e (_a[u]'(Nat.lt_of_lt_of_le hu _j7))
           (_a[v]'(Nat.lt_of_lt_of_le hv _j7))):=_o.2.2.1.1.1.2.1
def _cl:=_o.2.2.1.1.1.2.2
theorem _em :
  ∀ {P:Type} [PartialOrder P] [Fintype P] (_a:List P) (_ab:_a.Nodup) (rps pds trs tds:List ℕ) (_cb:_G (_c _a) rps pds trs tds (fun i j => ∃ (hi:i < _a.length) (hj:j < _a.length), ¬ _a[i] ≤ _a[j] ∧ ¬ _a[j] ≤ _a[i])) (u v:ℕ) (hu:u < _a.length) (hv:v < _a.length) (huv:u ≠ v),_e5 _a u v 0=0 ∧ ∀ D ∈ _ar (_c _a) pds tds,_e5 _a u v D = ∑ z ∈ (Finset.range _a.length).filter (fun z => D.testBit z=true∧Nat.land D (_b (_B _a) z)=0),(_e5 _a u v (Nat.xor D (Nat.shiftLeft 1 z))+if z=u∧D.testBit v=false then _e4 _a (Nat.xor D (Nat.shiftLeft 1 z)) else 0):=_o.2.2.1.1.2.1
theorem _aN :
  ∀ {P:Type} [PartialOrder P] [Fintype P]
  (_a:List P) (_ab:_a.Nodup) (_b5:_a.length≤16)
  (m:ℕ) (q:P → Prop)
  (_dY:∀ k,m.testBit k=true ↔ ∃ hk:k < _a.length,q _a[k]),
 _w m=({a:P | a ∈ _a∧q a}:Set P).ncard ∧
 (m=0 ↔ ({a:P | a ∈ _a∧q a}:Set P) = ∅) ∧
 (_D (_c _a) m=true ↔
  ∀ a ∈ ({x:P | x ∈ _a∧q x}:Set P),
   ∀ b ∈ ({x:P | x ∈ _a∧q x}:Set P),a ≤ b∨b ≤ a):=_o.2.2.1.1.2.2.1
def _fR:=_o.2.2.1.1.2.2.2
theorem _dG :
  ∀ {P:Type} [PartialOrder P]
  (hno_bit:∀ (n full:Nat) (_j below outL rps pds trs tds:List Nat),
   outL.length=n → ∀ i j,i < n+_j.length →
   (_b (_W n full 0 _j below outL rps pds trs tds).2.1 i).testBit j =
    if i < n then
     ((_b outL i).testBit j ||
      decide (n ≤ j∧j < n+_j.length∧(_b _j (j - n)).testBit i=true))
    else false)
  (prev nxt:List P)
  (_ja:∀ u ∈ prev, ∀ w ∈ nxt, ¬ w ≤ u)
  (_e3:∀ i (hi:i < nxt.length) j (hj:j < nxt.length),i ≠ j → ¬ nxt[i] ≤ nxt[j])
  (rps pds trs tds:List ℕ),
 let n := prev.length
 let full := (Nat.shiftLeft 1 n) - 1
 let _j := nxt.map (_i prev)
 let res := _W n full 0 _j (_c prev) (_B prev) rps pds trs tds
 res.1=_c (prev ++ nxt) ∧
 res.2.1=_B (prev ++ nxt):=_o.2.2.1.2.1.1
theorem _hL :
  ∀ {P:Type} [PartialOrder P] [Fintype P]
  (prev nxt:List P)
  (_ab:(prev ++ nxt).Nodup)
  (_ja:∀ u ∈ prev, ∀ w ∈ nxt, ¬ w ≤ u)
  (_cV:∀ x:P,({y:P | ¬ x ≤ y ∧ ¬ y ≤ x}:Set P).ncard≤6),
 let n := prev.length
 let full := (Nat.shiftLeft 1 n) - 1
 let _j := nxt.map (_i prev)
 _j.foldl (fun acc m =>
  match acc with
  | none => none
  | some il => _a3 (Nat.xor full m) il) (some (_t prev)) =
  some ((_t (prev ++ nxt)).take n):=_o.2.2.1.2.1.2.1
def _cM:=_o.2.2.1.2.1.2.2
def _c1:=_o.2.2.1.2.2.1
def _eR:=_o.2.2.1.2.2.2.1
theorem _en :
  ∀ {P:Type} [PartialOrder P] [Fintype P]
  (prev nxt:List P)
  (_ab:(prev ++ nxt).Nodup)
  (hprev_le16:prev.length≤16)
  (_ja:∀ u ∈ prev, ∀ w ∈ nxt, ¬ w ≤ u)
  (_e3:∀ i (hi:i < nxt.length) j (hj:j < nxt.length),
   i ≠ j → ¬ nxt[i] ≤ nxt[j]),
 let n := prev.length
 let full := (Nat.shiftLeft 1 n) - 1
 let _j := nxt.map (_i prev)
 (_t (prev ++ nxt)).take n ++
  _j.map (fun m => _w (Nat.xor full m)+(nxt.length - 1)) =
  _t (prev ++ nxt):=_o.2.2.1.2.2.2.2
def _cI:=_o.2.2.2.1.1.1
theorem _eS :
  ∀ {P:Type} [PartialOrder P] (prev done:List P) (w:P) (_fe:∀ u ∈ prev, ¬ w ≤ u) (hd:∀ u ∈ done, ¬ u ≤ w ∧ ¬ w ≤ u),_c (prev ++ done) ++ [Nat.lor (_i prev w) (Nat.shiftLeft 1 (prev.length+done.length))]=_c (prev ++ (done ++ [w])):=_o.2.2.2.1.1.2.1
theorem _hq :
  ∀ {P:Type} [PartialOrder P]
  (prev done:List P) (w:P)
  (_fe:∀ u ∈ prev, ¬ w ≤ u)
  (hd:∀ u ∈ done, ¬ u ≤ w ∧ ¬ w ≤ u)
  (a:ℕ) (ha:a < prev.length+done.length),
 let n := prev.length
 let r := done.length
 let full := (Nat.shiftLeft 1 n) - 1
 let m := _i prev w
 let im := Nat.lor (Nat.xor full m) (Nat.shiftLeft ((Nat.shiftLeft 1 r) - 1) n)
 im.testBit a=true ↔
  ¬ (prev ++ (done ++ [w]))[a]'(by simp; omega) ≤ w ∧
  ¬ w ≤ (prev ++ (done ++ [w]))[a]'(by simp; omega) := _o.2.2.2.1.1.2.2
theorem _dN :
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
    (_fN:∀ (nb rps pds trs tds:List Nat) (mv im:Nat) (_ds:Nat → Nat → Prop),
      _G nb rps pds trs tds _ds →
      (∀ a < nb.length,im.testBit a=true ↔ _ds a nb.length) →
      let res := _J (Nat.shiftLeft 1 nb.length) mv im 0 nb rps pds trs tds
      _G (nb ++ [mv]) res.1 res.2.1 res.2.2.1 res.2.2.2 _ds)
    (prev nxt:List P)
    (_ja:∀ u ∈ prev, ∀ w ∈ nxt, ¬ w ≤ u)
    (_e3:∀ i (hi:i < nxt.length) j (hj:j < nxt.length),i ≠ j → ¬ nxt[i] ≤ nxt[j])
    (rps pds trs tds:List ℕ)
    (_cb:_G (_c prev) rps pds trs tds
      (fun i j => ∃ (hi:i < prev.length) (hj:j < prev.length),
        ¬ prev[i] ≤ prev[j] ∧ ¬ prev[j] ≤ prev[i])),
  let n := prev.length
  let full := (Nat.shiftLeft 1 n) - 1
  let _j := nxt.map (_i prev)
  let res := _W n full 0 _j (_c prev) (_B prev) rps pds trs tds
  _G (_c (prev ++ nxt)) res.2.2.1 res.2.2.2.1 res.2.2.2.2.1 res.2.2.2.2.2
    (fun i j => ∃ (hi:i < (prev ++ nxt).length) (hj:j < (prev ++ nxt).length),
      ¬ (prev ++ nxt)[i]≤(prev ++ nxt)[j] ∧ ¬ (prev ++ nxt)[j]≤(prev ++ nxt)[i]):=_o.2.2.2.1.2.1
def _dH:=_o.2.2.2.1.2.2.1
def _cB:=_o.2.2.2.1.2.2.2
theorem _eB {P : Type} [PartialOrder P] [Fintype P] (_a : List P) (_ab : _a.Nodup) (_cC : ∀ s : Finset P, (s : Set P).Pairwise (fun a b => ¬ a ≤ b) → s.card ≤ 3) (rps pds trs tds : List ℕ) (_cb : _G (_c _a) rps pds trs tds (fun i j => ∃ (hi : i < _a.length) (hj : j < _a.length), ¬ _a[i] ≤ _a[j] ∧ ¬ _a[j] ≤ _a[i])) (D : ℕ) (hD : D ∈ _ar (_c _a) pds tds) : (∃ z0 < _a.length, D.testBit z0 = true) ∧ (∀ z < _a.length, D.testBit z = true → Nat.land D (_b (_B _a) z) = 0 → Nat.xor D (Nat.shiftLeft 1 z) = 0 ∨ Nat.xor D (Nat.shiftLeft 1 z) ∈ _ar (_c _a) pds tds) := by
  classical
  let Good : ℕ → Prop := fun m =>
    (∀ k,m.testBit k=true → k < _a.length) ∧
    (∀ j (hj:j < _a.length),m.testBit j=true →
      ∀ i (hi:i < _a.length),_a[i] ≤ _a[j] → m.testBit i=true)
  have _be : ∀ b ∈ _c _a, Good b := by
    intro b hb
    obtain ⟨j,hj,hbj⟩:=List.mem_iff_getElem.mp hb
    have hj' : j < _a.length := by
      simpa [_l] using hj
    have hbits (k:ℕ) :
        b.testBit k =
          decide (∃ hk : k < _a.length, _a[k] ≤ _a[j]) := by
      rw [← hbj, ← _as _ _ hj,
        _I _a hj']
    constructor
    · intro k hk
      have he:∃ hk:k < _a.length,_a[k] ≤ _a[j] :=
        of_decide_eq_true (hbits k |>.symm.trans hk)
      exact he.choose
    · intro k hk _dY i hi hik
      have he:∃ hk:k < _a.length,_a[k] ≤ _a[j] :=
        of_decide_eq_true (hbits k |>.symm.trans _dY)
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
    have _bj : D ∈ _c _a ++ pds ++ tds := by
      have hm:D ∈ 0 :: _ar (_c _a) pds tds :=
        List.mem_cons_of_mem 0 hD
      rcases ((_bP (_c _a) pds tds).2.2 D).mp hm with hz | hm
      · have hp:=(_bP (_c _a) pds tds).2.1 D hD
        omega
      · exact hm
    simp only [List.mem_append] at _bj
    rcases _bj with (hb | hp) | ht
    · exact _be D hb
    · obtain ⟨idx,_gb,hget⟩:=List.mem_iff_getElem.mp hp
      have hidx' : idx < rps.length := by
        rw [_cb.1]
        exact _gb
      obtain ⟨b,a,hba,ha,hinc,hr,hd⟩:=_cb.2.1 idx hidx'
      have hb:b < (_c _a).length:=lt_trans hba ha
      have hgb : Good (_b (_c _a) b) := by
        apply _be
        rw [_as _ _ hb]
        exact List.getElem_mem hb
      have hga : Good (_b (_c _a) a) := by
        apply _be
        rw [_as _ _ ha]
        exact List.getElem_mem ha
      have heq:D=Nat.lor (_b (_c _a) b)
          (_b (_c _a) a) := by
        rw [← hget, ← _as _ _ _gb]
        exact hd
      rw [heq]
      exact hor _ _ hgb hga
    · obtain ⟨c,b,a,hcb,hba,ha,hca,hca',hba',heq⟩ :=
        _cb.2.2.2.2.1 D ht
      have hb:b < (_c _a).length:=lt_trans hba ha
      have hc:c < (_c _a).length:=lt_trans hcb hb
      have hgc : Good (_b (_c _a) c) := by
        apply _be
        rw [_as _ _ hc]
        exact List.getElem_mem hc
      have hgb : Good (_b (_c _a) b) := by
        apply _be
        rw [_as _ _ hb]
        exact List.getElem_mem hb
      have hga : Good (_b (_c _a) a) := by
        apply _be
        rw [_as _ _ ha]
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
      have hp:=(_bP (_c _a) pds tds).2.1 D hD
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
    have _bp : ∀ k, E.testBit k = true → k < _a.length := by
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
          | true => exact False.elim (hk (_bp k he))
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
          have hindices:z=j:=(_ab.getElem_inj_iff).mp he
          exact hjz hindices.symm
        have hlt' : _a[z] < _a[j] := by
          first
          | exact lt_of_le_of_ne hij hne
          | exact lt_of_le_of_ne hij hne.symm
        have _jb : (_b (_B _a) z).testBit j = true := by
          rw [_aO _a hz]
          exact decide_eq_true ⟨hj,hlt'⟩
        have hc:=congrArg (fun m:ℕ => m.testBit j) hland
        change (D &&& _b (_B _a) z).testBit j =
          (0:ℕ).testBit j at hc
        simp [Nat.testBit_and,hdj,_jb] at hc
      simpa [hxor,hiz] using hdi
    have hm:=_cg _a _ab _cC rps pds trs tds
      _cb E hlt hdown
    simpa only [List.mem_cons] using hm
theorem _eo :
  ∀ {P:Type} [PartialOrder P] [Fintype P] (_a:List P) (_ab:_a.Nodup) (pds tds:List ℕ) (hd_erase:∀ D ∈ _ar (_c _a) pds tds,(∃ z0 < _a.length,D.testBit z0=true)∧(∀ z < _a.length,D.testBit z=true → Nat.land D (_b (_B _a) z)=0 → Nat.xor D (Nat.shiftLeft 1 z)=0∨Nat.xor D (Nat.shiftLeft 1 z) ∈ _ar (_c _a) pds tds)),_e4 _a 0=1∧(∀ D ∈ _ar (_c _a) pds tds, ∀ z < _a.length,D.testBit z=true → Nat.land D (_b (_B _a) z)=0 → Nat.xor D (Nat.shiftLeft 1 z)=0∨Nat.xor D (Nat.shiftLeft 1 z) ∈ _ar (_c _a) pds tds)∧(∀ D ∈ _ar (_c _a) pds tds,_e4 _a D = ∑ z ∈ (Finset.range _a.length).filter (fun z => D.testBit z=true∧Nat.land D (_b (_B _a) z)=0),_e4 _a (Nat.xor D (Nat.shiftLeft 1 z))):=_o.2.2.2.2.1.1
def _ca:=_o.2.2.2.2.1.2.1
def _ch:=_o.2.2.2.2.1.2.2
theorem _iI (P : Type) [PartialOrder P] [Fintype P] (_e : P → P → Prop) (lk r : ℕ) (hlk : _bl lk P) : _P P _e r 0 (_aQ lk) := by
  classical
  let _a := _S _e (_d P 0)
  have hn:_a.Nodup:=_eA _e (_d P 0)
  have hm : ∀ i (hi : i < _a.length), _a[i] ∈ _d P 0 := by
    intro i hi
    exact (_ay _e (_d P 0) _).mp (List.getElem_mem hi)
  have ha:∀ i (hi:i < _a.length) j (hj:j < _a.length),
      i ≠ j → ¬ _a[i] ≤ _a[j] := by
    intro i hi j hj hij
    apply _bx P 0 (hm i hi) (hm j hj)
    intro heq
    apply hij
    first
    | exact (List.Nodup.getElem_inj_iff hn).mp heq
    | exact hn.getElem_inj heq
    | exact (List.getElem_inj_iff hn).mp heq
  by_cases h:lk=0
  · have hc : (_d P 0).ncard = 3 := by
      rw [_bd]
      simpa [_bl,h] using hlk
    have _cc : _a.length = 3 := by
      simpa [_a,hc] using _aj _e (_d P 0)
    have hs := _gu _a _cc (by
      intro i hi j hj hij
      exact ha i (_cc ▸ hi) j (_cc ▸ hj) hij)
    have hp :
        [1,2,4]=_c _a ∧
        [0,0,0]=_B _a ∧
        [2,2,2]=_t _a ∧
        _G [1,2,4] [3,5,6] [3,5,6] [7] [7]
          (fun i j => ∃ (hi:i < _a.length) (hj:j < _a.length),
            ¬ _a[i] ≤ _a[j] ∧ ¬ _a[j] ≤ _a[i]) :=
      ⟨hs.1.symm,hs.2.1.symm,hs.2.2.1.symm,hs.2.2.2⟩
    have _bR : 7 = Nat.shiftLeft 1 (_S _e (_d P 0)).length - 1 := by
      change 7=Nat.shiftLeft 1 _a.length - 1
      rw [_cc]
      decide
    simpa [_P,_aQ,h,_k,_F,
      _Q, ← show _S _e (_d P 0)=_a from rfl,
      _cc] using And.intro _bR hp
  · have hc : (_d P 0).ncard = 2 := by
      rw [_bd]
      unfold _bl at hlk
      split_ifs at hlk <;> simp_all
    have _cc : _a.length = 2 := by
      simpa [_a,hc] using _aj _e (_d P 0)
    have hs := _ho _a _cc (by
      intro i hi j hj hij
      exact ha i (_cc ▸ hi) j (_cc ▸ hj) hij)
    have hp :
        [1,2]=_c _a ∧
        [0,0]=_B _a ∧
        [1,1]=_t _a ∧
        _G [1,2] [3] [3] [] []
          (fun i j => ∃ (hi:i < _a.length) (hj:j < _a.length),
            ¬ _a[i] ≤ _a[j] ∧ ¬ _a[j] ≤ _a[i]) :=
      ⟨hs.1.symm,hs.2.1.symm,hs.2.2.1.symm,hs.2.2.2⟩
    have _bR : 3 = Nat.shiftLeft 1 (_S _e (_d P 0)).length - 1 := by
      change 3=Nat.shiftLeft 1 _a.length - 1
      rw [_cc]
      decide
    simpa [_P,_aQ,h,_k,_F,
      _Q, ← show _S _e (_d P 0)=_a from rfl,
      _cc] using And.intro _bR hp
theorem _iJ (P:Type) [PartialOrder P] [Fintype P]
    (_cC:∀ s:Finset P,(s:Set P).Pairwise (fun a b => ¬ a ≤ b) → s.card≤3)
    (_cV:∀ x:P,({y:P | ¬ x ≤ y ∧ ¬ y ≤ x}:Set P).ncard≤6)
    (_e:P → P → Prop) (r t:ℕ)
    (st:_b4) (hst:_P P _e r t st)
    (_b5:(_k P _e r (t+1)).length≤16)
    (w:P) (hw:w ∈ _F P _e r (t+1)) :
    let prev := _k P _e r t
    let nxt := _F P _e r (t + 1)
    let full := (Nat.shiftLeft 1 prev.length) - 1
    let _L := _y 0 st.incL 0
    let m := _i prev w
    m ∈ _ai (st.below ++ st.pds ++ st.tds) ∧
    Nat.land m _L=_L ∧
    Nat.land m st.prevM ≠ 0 ∧
    _w (Nat.xor full m) + (nxt.length - 1) ≤ 6 := by
  classical
  let prev := _k P _e r t
  let cur := _F P _e r t
  let nxt := _F P _e r (t + 1)
  let m := _i prev w
  have _gP:_k P _e r (t+1)=prev ++ nxt:=rfl
  have hn : (prev ++ nxt).Nodup := by
    rw [← _gP]
    exact _a9 P _e r (t+1)
  have hp:prev.Nodup:=_a9 P _e r t
  have hp16 : prev.length ≤ 16 := by
    rw [_gP] at _b5
    simp only [List.length_append] at _b5
    omega
  have hw' : w ∈ _d P (t + 1) ∩ _aa P r := by
    change w ∈ _S (_al prev _e)
      (_d P (t+1) ∩ _aa P r) at hw
    exact (_ay _ _ _).mp hw
  have _fe : ∀ u ∈ prev, ∀ v ∈ nxt, ¬ v ≤ u := by
    intro u hu v hv hvu
    have hu' := (_aI P _e r t u).mp hu
    have hv' : v ∈ _d P (t + 1) ∩ _aa P r := by
      change v ∈ _S (_al prev _e)
        (_d P (t+1) ∩ _aa P r) at hv
      exact (_ay _ _ _).mp hv
    obtain ⟨q,hqt,huq⟩:=hu'.1
    rcases lt_or_eq_of_le hvu with hlt | heq
    · have _gb:=_cu P hv'.1 huq hlt
      omega
    · subst v
      have hd := _bo P (show t + 1 ≠ q by omega)
      exact Set.disjoint_left.mp hd hv'.1 huq
  have _dA:∀ i (hi:i < nxt.length) j (hj:j < nxt.length),
      i ≠ j → ¬ nxt[i] ≤ nxt[j] := by
    intro i hi j hj hij
    have hni:nxt.Nodup:=hn.of_append_right
    have hne : nxt[i] ≠ nxt[j] := by
      intro he
      apply hij
      exact hni.getElem_inj_iff.mp he
    have hli : nxt[i] ∈ _d P (t + 1) := by
      have hm:nxt[i] ∈ nxt:=List.getElem_mem hi
      change nxt[i] ∈ _S (_al prev _e)
        (_d P (t+1) ∩ _aa P r) at hm
      exact ((_ay _ _ _).mp hm).1
    have hlj : nxt[j] ∈ _d P (t + 1) := by
      have hm:nxt[j] ∈ nxt:=List.getElem_mem hj
      change nxt[j] ∈ _S (_al prev _e)
        (_d P (t+1) ∩ _aa P r) at hm
      exact ((_ay _ _ _).mp hm).1
    exact _bx P (t+1) hli hlj hne
  have hst' :
      st.depth=t ∧
      st.s1=(if t=0 then 0 else (_d P 1 ∩ _aa P r).ncard) ∧
      st.s2=(if t≤1 then 0 else (_d P 2 ∩ _aa P r).ncard) ∧
      st.prevM=Nat.shiftLeft ((Nat.shiftLeft 1 cur.length) - 1)
        (prev.length - cur.length) ∧
      st.below=_c prev∧st.outL=_B prev ∧
      st.incL=_t prev ∧
      _G st.below st.rps st.pds st.trs st.tds
        (fun i j => ∃ (hi:i < prev.length) (hj:j < prev.length),
          ¬ prev[i] ≤ prev[j] ∧ ¬ prev[j] ≤ prev[i]):=hst
  obtain ⟨_,_,_,hprevM,_be,_,hinc,_cb⟩:=hst'
  have _hT:_G (_c prev) st.rps st.pds st.trs st.tds
      (fun i j => ∃ (hi:i < prev.length) (hj:j < prev.length),
        ¬ prev[i] ≤ prev[j] ∧ ¬ prev[j] ≤ prev[i]) := by
    simpa [_be] using _cb
  obtain ⟨x,hxt,hxw⟩:=_iH P t w hw'.1
  have hxH:x ∈ _aa P r:=_bF P r w hw'.2 x (le_of_lt hxw)
  have hxprev : x ∈ prev := by
    apply (_aI P _e r t x).mpr
    exact ⟨⟨t,le_rfl,hxt⟩,hxH⟩
  have hxcur : x ∈ cur := by
    cases t with
    | zero =>
      change x ∈ _S _e (_d P 0)
      exact (_ay _ _ _).mpr hxt
    | succ k =>
      change x ∈ _S
        (_al (_k P _e r k) _e)
        (_d P (k+1) ∩ _aa P r)
      exact (_ay _ _ _).mpr ⟨hxt,hxH⟩
  obtain ⟨ix,hix,hixx⟩:=List.mem_iff_getElem.mp hxprev
  have hmbit : m.testBit ix = true := by
    rw [_aK]
    apply decide_eq_true
    exact ⟨hix, by simpa [hixx] using hxw⟩
  have hmne : m ≠ 0 := by
    intro hm
    simp [hm] at hmbit
  have hmdown:∀ j (hj:j < prev.length),m.testBit j=true →
      ∀ i (hi : i < prev.length), prev[i] ≤ prev[j] → m.testBit i = true := by
    intro j hj hjm i hi hij
    rw [_aK] at hjm ⊢
    have hjw : prev[j] < w := by
      have h:=of_decide_eq_true hjm
      obtain ⟨_,h⟩:=h
      exact h
    apply decide_eq_true
    exact ⟨hi,lt_of_le_of_lt hij hjw⟩
  have hmnode:=_cg prev hp _cC
    st.rps st.pds st.trs st.tds _hT m (_hn prev w) hmdown
  have _bj : m ∈ _ai (st.below ++ st.pds ++ st.tds) := by
    apply (_fQ _ _).mpr
    have hh:=(_bP (_c prev) st.pds st.tds).2.2 m
    have hm' := hh.mp hmnode
    rcases hm' with hz | hm'
    · exact False.elim (hmne hz)
    · simpa [_be] using hm'
  have hwprev : w ∉ prev := by
    intro hwp
    exact (List.nodup_append.mp hn).2.2 w hwp w hw rfl
  have hforced:Nat.land m (_y 0 st.incL 0) =
      _y 0 st.incL 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    change (m &&& _y 0 st.incL 0).testBit j=_
    rw [Nat.testBit_and]
    cases hf:(_y 0 st.incL 0).testBit j with
    | false => simp [hf]
    | true =>
      have hj6 : j < st.incL.length ∧ _b st.incL j = 6 := by
        have h:=hf
        rw [_hk] at h
        exact of_decide_eq_true h
      have hj : j < prev.length := by
        simpa [hinc,_dv] using hj6.1
      have _ga :
          ({z : P | z ∈ prev ∧ ¬ prev[j] ≤ z ∧ ¬ z ≤ prev[j]} : Set P).ncard = 6 := by
        rw [← _aw prev hp hj]
        simpa [hinc] using hj6.2
      have hjw : prev[j] < w := by
        by_contra hnot
        have hwle:¬ w ≤ prev[j]:=_fe prev[j] (List.getElem_mem hj) w hw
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
        have _it : insert w S ⊆ {z : P | ¬ prev[j] ≤ z ∧ ¬ z ≤ prev[j]} := by
          intro z hz
          rcases Set.mem_insert_iff.mp hz with rfl | hz
          · exact ⟨hnle,hwle⟩
          · exact ⟨hz.2.1,hz.2.2⟩
        have hle:=Set.ncard_le_ncard _it
        have hins : (insert w S).ncard = 7 := by
          rw [Set.ncard_insert_of_notMem hnotS]
          change S.ncard+1=7
          rw [_ga]
        rw [hins] at hle
        have ht:=_cV prev[j]
        omega
      have hmj : m.testBit j = true := by
        rw [_aK]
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
  have _gb : pre.length + ic < prev.length := by
    rw [hpre,List.length_append]
    omega
  have hget : prev[pre.length + ic] = x := by
    have hh : (pre ++ cur)[pre.length + ic]'(by simp; omega) = x := by
      simpa using hicx
    simpa only [hpre] using hh
  have hbitm : m.testBit (pre.length + ic) = true := by
    rw [_aK]
    apply decide_eq_true
    exact ⟨_gb, by simpa [hget] using hxw⟩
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
  have happ:=_en prev nxt hn hp16 _fe _dA
  have hincidx :
      _b (_t (prev ++ nxt)) (prev.length+iw) =
        _w (Nat.xor ((Nat.shiftLeft 1 prev.length) - 1) m) +
          (nxt.length - 1) := by
    rw [← happ]
    have htake:((_t (prev ++ nxt)).take prev.length).length =
        prev.length := by
      simp [_dv]
    have ha:=hgetAt_append
      ((_t (prev ++ nxt)).take prev.length)
      ((nxt.map (_i prev)).map
        (fun m => _w (Nat.xor ((Nat.shiftLeft 1 prev.length) - 1) m) +
          (nxt.length - 1))) iw
    rw [htake] at ha
    rw [ha]
    rw [hgetAt _ iw (by simpa using hiw)]
    simp [hiw,hiww,m]
  have hwidx : (prev ++ nxt)[prev.length + iw]'(by simp; omega) = w := by
    simpa using hiww
  have hcardle :
      ({z : P | z ∈ prev ++ nxt ∧ ¬ w ≤ z ∧ ¬ z ≤ w} : Set P).ncard ≤ 6 := by
    apply le_trans (Set.ncard_le_ncard ?_) (_cV w)
    intro z hz
    exact ⟨hz.2.1,hz.2.2⟩
  have _kK :
      _w (Nat.xor ((Nat.shiftLeft 1 prev.length) - 1) m) +
        (nxt.length - 1) ≤ 6 := by
    have hi : prev.length + iw < (prev ++ nxt).length := by
      simp
      omega
    have hc:=_aw (prev ++ nxt) hn hi
    rw [hincidx] at hc
    have hc' :
        _w (Nat.xor ((Nat.shiftLeft 1 prev.length) - 1) m) +
          (nxt.length - 1) =
        ({z : P | z ∈ prev ++ nxt ∧ ¬ w ≤ z ∧ ¬ z ≤ w} : Set P).ncard := by
      simpa only [hwidx] using hc
    exact hc'.le.trans hcardle
  exact ⟨_bj,hforced,hland,_kK⟩
theorem _iK (P:Type) [PartialOrder P] [Fintype P]
    (_cC:∀ s:Finset P,(s:Set P).Pairwise (fun a b => ¬ a ≤ b) → s.card≤3)
    (_e:P → P → Prop) (r t:ℕ) (hr:r≤2)
    (st:_b4) (hst:_P P _e r t st)
    (w:P) (hw:w ∈ _F P _e r (t+1)) :
    let prev := _k P _e r t
    let s0 := (_d P 0).ncard
    let _a8 := if Nat.beq r 0 then s0 else if Nat.beq r 1 then s0 + st.s1 else s0 + st.s1 + st.s2
    let brM := if Nat.ble (r + 1) st.depth then (Nat.shiftLeft 1 _a8) - 1 else 0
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
  have _cb:_G st.below st.rps st.pds st.trs st.tds
      (fun i j => ∃ (hi:i < prev.length) (hj:j < prev.length),
        ¬ prev[i] ≤ prev[j] ∧ ¬ prev[j] ≤ prev[i]) := by
    simpa [prev] using hst.2.2.2.2.2.2.2
  have _be : st.below = _c prev := by
    simpa [prev] using hst.2.2.2.2.1
  have hw' : w ∈ _d P (t + 1) ∩ _aa P r := by
    simpa [_F,_Q,_ay] using hw
  have _fe : ∀ x ∈ prev, ¬ w ≤ x := by
    intro x hx hwx
    have hx' : x ∈ _bm P t ∩ _aa P r :=
      (_aI P _e r t x).mp hx
    obtain ⟨q,hqt,hxq⟩:=hx'.1
    have hne : q ≠ t + 1 := by omega
    have hnot : w ∉ _d P q := by
      intro hwq
      exact (Set.disjoint_left.mp
        (_bo P hne)) hwq hw'.1
    rcases lt_or_eq_of_le hwx with hlt | heq
    · have:=_cu P hw'.1 hxq hlt
      omega
    · subst x
      exact hnot hxq
  constructor
  · by_cases _h7:r+1 ≤ st.depth
    · have hrt : r ≤ t := by omega
      have ht0 : t ≠ 0 := by omega
      have hbLen :
          (if Nat.beq r 0 then (_d P 0).ncard
            else if Nat.beq r 1 then (_d P 0).ncard+st.s1
            else (_d P 0).ncard+st.s1+st.s2) =
            (_k P _e r r).length := by
        interval_cases r
        · simp [_k,_Q,_aj]
        · have ht1 : ¬ t ≤ 1 := by omega
          simp [_k,_Q,_aj,hs1,ht0]
        · have ht1 : ¬ t ≤ 1 := by omega
          simp [_k,_Q,_aj,hs1,hs2,
            ht0,ht1,Nat.add_assoc]
      obtain ⟨suf,_hV,_⟩ :=
        _Y P _e r r t hrt
      have hwNotB : w ∉ _bm P r := by
        intro hwB
        obtain ⟨q,hqr,hwq⟩:=hwB
        have hne : q ≠ t + 1 := by omega
        exact (Set.disjoint_left.mp (_bo P hne)) hwq hw'.1
      have hnotAll : ¬ ∀ x ∈ _bm P r, x < w := by
        have hH:=hw'.2
        change w ∈ _bm P r ∨ ¬ ∀ x ∈ _bm P r,x < w at hH
        exact hH.resolve_left hwNotB
      push_neg at hnotAll
      obtain ⟨x,hxB,hxw⟩:=hnotAll
      have hxcanon : x ∈ _k P _e r r := by
        apply (_aI P _e r r x).mpr
        exact ⟨hxB,_bk P r hxB⟩
      obtain ⟨i,hi,hix⟩:=List.mem_iff_getElem.mp hxcanon
      have hiprev : i < prev.length := by
        dsimp [prev]
        rw [_hV]
        simp only [List.length_append]
        omega
      have hget : prev[i] = x := by
        simpa [prev,_hV,hi] using hix
      have hm0 : m.testBit i = false := by
        rw [show m = _i prev w by rfl, _aK]
        simp [hiprev,hget,hxw]
      let b := if Nat.beq r 0 then (_d P 0).ncard
        else if Nat.beq r 1 then (_d P 0).ncard+st.s1
        else (_d P 0).ncard+st.s1+st.s2
      have hib : i < b := by simpa [b, hbLen] using hi
      have _bR : ((Nat.shiftLeft 1 b) - 1).testBit i = true := by
        change ((1 <<< b) - 1).testBit i=true
        rw [Nat.shiftLeft_eq]
        simp [Nat.testBit_two_pow_sub_one,hib]
      have hland:Nat.land m ((Nat.shiftLeft 1 b) - 1) ≠
          ((Nat.shiftLeft 1 b) - 1) := by
        intro heq
        have _dY:=congrArg (fun n:Nat => n.testBit i) heq
        change (m &&& ((Nat.shiftLeft 1 b) - 1)).testBit i =
          ((Nat.shiftLeft 1 b) - 1).testBit i at _dY
        rw [Nat.testBit_and] at _dY
        rw [hm0,_bR] at _dY
        simp at _dY
      have hble : Nat.ble (r + 1) st.depth = true := by
        simpa using _h7
      have _jr:Nat.beq (Nat.land m ((Nat.shiftLeft 1 b) - 1))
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
      simp only [if_true,_jr,Bool.not_false,Bool.or_true]
    · have hble : Nat.ble (r + 1) st.depth = false := by
        cases he:Nat.ble (r+1) st.depth with
        | false => rfl
        | true =>
          have ht : r + 1 ≤ st.depth := by simpa using he
          exact False.elim (_h7 ht)
      simp [hble]
  · rw [List.all_eq_true]
    intro tr htr
    obtain ⟨c,b,a,hcb,hba,ha,hincCB,hincCA,hincBA,htrEq⟩ :=
      _cb.2.2.2.1 tr htr
    have ha' : a < prev.length := by
      simpa [_be,_l] using ha
    have hb' : b < prev.length := by omega
    have hc' : c < prev.length := by omega
    obtain ⟨_,_,hcb1,hcb2⟩:=hincCB
    obtain ⟨_,_,hca1,hca2⟩:=hincCA
    obtain ⟨_,_,hba1,hba2⟩:=hincBA
    have hland : Nat.land m tr ≠ 0 := by
      intro hz
      have _dY (i:ℕ) :
          (m &&& tr).testBit i = false := by
        change (Nat.land m tr).testBit i=false
        rw [hz]
        simp
      have hmc : m.testBit c = false := by
        have h:=_dY c
        rw [Nat.testBit_and] at h
        rw [htrEq] at h
        simp [Nat.testBit_or,Nat.shiftLeft_eq,Nat.testBit_two_pow,
          Nat.ne_of_lt hcb,Nat.ne_of_lt (lt_trans hcb hba)] at h
        exact h
      have hmb : m.testBit b = false := by
        have h:=_dY b
        rw [Nat.testBit_and] at h
        rw [htrEq] at h
        simp [Nat.testBit_or,Nat.shiftLeft_eq,Nat.testBit_two_pow,
          Nat.ne_of_lt hcb,Nat.ne_of_lt hba] at h
        exact h
      have hma : m.testBit a = false := by
        have h:=_dY a
        rw [Nat.testBit_and] at h
        rw [htrEq] at h
        simp [Nat.testBit_or,Nat.shiftLeft_eq,Nat.testBit_two_pow,
          Nat.ne_of_lt hba,Nat.ne_of_lt (lt_trans hcb hba)] at h
        exact h
      have hcw : ¬ prev[c] < w := by
        rw [show m = _i prev w by rfl, _aK] at hmc
        simpa [hc'] using hmc
      have hbw : ¬ prev[b] < w := by
        rw [show m = _i prev w by rfl, _aK] at hmb
        simpa [hb'] using hmb
      have haw : ¬ prev[a] < w := by
        rw [show m = _i prev w by rfl, _aK] at hma
        simpa [ha'] using hma
      have hcback:¬ w ≤ prev[c]:=_fe _ (List.getElem_mem hc')
      have hbback:¬ w ≤ prev[b]:=_fe _ (List.getElem_mem hb')
      have haback:¬ w ≤ prev[a]:=_fe _ (List.getElem_mem ha')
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
      have _ga : S.card = 4 := by
        simp [S,hcbne,hcane,hbane,hcwne,hbwne,hawne,
          Ne.symm hcbne,Ne.symm hcane,Ne.symm hbane,
          Ne.symm hcwne,Ne.symm hbwne,Ne.symm hawne]
      have _dA : (S : Set P).Pairwise (fun x y => ¬ x ≤ y) := by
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
      have:=_cC S _dA
      omega
    change (!Nat.beq (Nat.land m tr) 0)=true
    have _jr : Nat.beq (Nat.land m tr) 0 = false := by
      cases he:Nat.beq (Nat.land m tr) 0 with
      | false => rfl
      | true => exact False.elim (hland (Nat.eq_of_beq_eq_true he))
    rw [_jr]
    rfl
theorem _c2 (P:Type) [PartialOrder P] [Fintype P]
    (_cC:∀ s:Finset P,(s:Set P).Pairwise (fun a b => ¬ a ≤ b) → s.card≤3)
    (_e:P → P → Prop)
    (_fc:∀ x y:P,x ≠ y → _e x y∨_e y x)
    (_cf:∀ x y z:P,_e x y → _e y z → _e x z)
    (r t:ℕ) (st:_b4) (hst:_P P _e r t st)
    (_jt:_F P _e r (t+1) ≠ [])
    (hc1:∀ w ∈ _F P _e r (t+1),
      let prev := _k P _e r t
      let nxt := _F P _e r (t + 1)
      let full := (Nat.shiftLeft 1 prev.length) - 1
      let _L := _y 0 st.incL 0
      let m := _i prev w
      m ∈ _ai (st.below ++ st.pds ++ st.tds) ∧
      Nat.land m _L=_L ∧
      Nat.land m st.prevM ≠ 0 ∧
      _w (Nat.xor full m)+(nxt.length - 1)≤6)
    (hc2:∀ w ∈ _F P _e r (t+1),
      let prev := _k P _e r t
      let s0 := (_d P 0).ncard
      let _a8 := if Nat.beq r 0 then s0 else if Nat.beq r 1 then s0 + st.s1 else s0 + st.s1 + st.s2
      let brM := if Nat.ble (r + 1) st.depth then (Nat.shiftLeft 1 _a8) - 1 else 0
      let m := _i prev w
      (Nat.beq brM 0 || !Nat.beq (Nat.land m brM) brM)=true ∧
      st.trs.all (fun tr => !Nat.beq (Nat.land m tr) 0)=true) :
    let prev := _k P _e r t
    let nxt := _F P _e r (t + 1)
    let s0 := (_d P 0).ncard
    nxt.map (_i prev) ∈ _bZ none r s0 st := by
  classical
  let prev := _k P _e r t
  let nxt := _F P _e r (t + 1)
  let s0 := (_d P 0).ncard
  have _be:st.below=_c prev:=hst.2.2.2.2.1
  have _cc : st.below.length = prev.length := by
    rw [_be,_l]
  have hnxt :
      nxt=_S (_al prev _e) (_d P (t+1) ∩ _aa P r):=rfl
  have hrel_total :
      ∀ a ∈ _d P (t+1) ∩ _aa P r,
        ∀ b ∈ _d P (t+1) ∩ _aa P r,
          a ≠ b → _al prev _e a b ∨ _al prev _e b a := by
    intro a ha b hb hab
    rcases lt_trichotomy (_i prev a) (_i prev b) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases _fc a b hab with hp | hp
      · exact Or.inl (Or.inr ⟨h,hp⟩)
      · exact Or.inr (Or.inr ⟨h.symm,hp⟩)
    · exact Or.inr (Or.inl h)
  have hrel_trans :
      ∀ a ∈ _d P (t+1) ∩ _aa P r,
        ∀ b ∈ _d P (t+1) ∩ _aa P r,
          ∀ c ∈ _d P (t+1) ∩ _aa P r,
            _al prev _e a b → _al prev _e b c →
              _al prev _e a c := by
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
      · exact Or.inr ⟨hab.trans hbc,_cf a b c hpab hpbc⟩
  have hp : nxt.Pairwise (_al prev _e) := by
    rw [hnxt]
    exact _h2 _ _ hrel_total hrel_trans
  have _jR : nxt.Pairwise (fun a b => _i prev a ≤ _i prev b) := by
    apply hp.imp
    intro a b hab
    rcases hab with hab | hab
    · exact Nat.le_of_lt hab
    · exact Nat.le_of_eq hab.1
  have hnlen : 1 ≤ nxt.length := by
    cases h:nxt with
    | nil => exact False.elim (_jt h)
    | cons a as => simp [h]
  have hnle : nxt.length ≤ 3 := by
    rw [hnxt,_aj]
    exact le_trans
      (Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _))
      (_dz P _cC (t+1))
  let full := (Nat.shiftLeft 1 st.below.length) - 1
  let _a8 := if Nat.beq r 0 then s0 else if Nat.beq r 1 then s0 + st.s1 else s0 + st.s1 + st.s2
  let brM := if Nat.ble (r + 1) st.depth then (Nat.shiftLeft 1 _a8) - 1 else 0
  let _L := _y 0 st.incL 0
  let _hf := (_ai (st.below ++ st.pds ++ st.tds)).filter fun m =>
    Nat.beq (Nat.land m _L) _L &&
    !Nat.beq (Nat.land m st.prevM) 0 &&
    (Nat.beq brM 0 || !Nat.beq (Nat.land m brM) brM) &&
    Nat.ble (_w (Nat.xor full m)) 6 &&
    st.trs.all (fun tr => !Nat.beq (Nat.land m tr) 0)
  let _gU := _hf.filter fun m => Nat.ble (_w (Nat.xor full m)) 5
  let _hX := _gU.filter fun m => Nat.ble (_w (Nat.xor full m)) 4
  have hpop_bound:∀ w ∈ nxt,
      _w (Nat.xor full (_i prev w)) + (nxt.length - 1) ≤ 6 := by
    intro w hw
    have h:=hc1 w hw
    change _w (Nat.xor ((Nat.shiftLeft 1 st.below.length) - 1)
      (_i prev w))+(nxt.length - 1)≤6
    rw [_cc]
    exact h.2.2.2
  have hv1 : ∀ w ∈ nxt, _i prev w ∈ _hf := by
    intro w hw
    have h:=hc1 w hw
    have h' := hc2 w hw
    have hpop : _w (Nat.xor full (_i prev w)) ≤ 6 := by
      have hb:=hpop_bound w hw
      omega
    have hf : Nat.beq (Nat.land (_i prev w) _L) _L = true := by
      have heq:Nat.land (_i prev w) _L=_L:=h.2.1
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
    have hc : Nat.ble (_w (Nat.xor full (_i prev w))) 6 = true := by
      simpa [Nat.ble_eq] using hpop
    simp only [_hf,List.mem_filter,Bool.and_eq_true]
    tauto
  have hv2 : ∀ w ∈ nxt, 2 ≤ nxt.length → _i prev w ∈ _gU := by
    intro w hw hn
    have hpop : _w (Nat.xor full (_i prev w)) ≤ 5 := by
      have hb:=hpop_bound w hw
      omega
    simp only [_gU,List.mem_filter]
    exact ⟨hv1 w hw, by simpa [Nat.ble_eq] using hpop⟩
  have hv3 : ∀ w ∈ nxt, 3 ≤ nxt.length → _i prev w ∈ _hX := by
    intro w hw hn
    have hpop : _w (Nat.xor full (_i prev w)) ≤ 4 := by
      have hb:=hpop_bound w hw
      omega
    simp only [_hX,List.mem_filter]
    exact ⟨hv2 w hw (by omega), by simpa [Nat.ble_eq] using hpop⟩
  have hp2 : _gU.Pairwise (· < ·) := by
    exact ((_b9 _).filter _).filter _
  have hp3 : _hX.Pairwise (· < ·) := by
    exact hp2.filter _
  change nxt.map (_i prev) ∈ _bY _hf _gU _hX
  rcases nxt with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,ds⟩⟩⟩⟩
  · simp at hnlen
  · simp only [List.map_cons,List.map_nil]
    exact _im _hf _gU _hX _ (hv1 a (by simp))
  · have hab:_i prev a ≤ _i prev b :=
      (List.pairwise_cons.mp _jR).1 b (by simp)
    simp only [List.map_cons,List.map_nil]
    exact _in _hf _gU _hX _ _ hp2
      (hv2 a (by simp) (by simp))
      (hv2 b (by simp) (by simp)) hab
  · have hab:_i prev a ≤ _i prev b :=
      (List.pairwise_cons.mp _jR).1 b (by simp)
    have hbc:_i prev b ≤ _i prev c :=
      (List.pairwise_cons.mp (List.pairwise_cons.mp _jR).2).1 c (by simp)
    simp only [List.map_cons,List.map_nil]
    exact _io _hf _gU _hX _ _ _ hp3
      (hv3 a (by simp) (by simp))
      (hv3 b (by simp) (by simp))
      (hv3 c (by simp) (by simp)) hab hbc
  · simp only [List.length_cons] at hnle
    omega
def _hr:=_o.2.2.2.2.2.1.1
def _iu:=_o.2.2.2.2.2.1.2
theorem _d8 (P:Type) [PartialOrder P] [Fintype P]
    (_cV:∀ x:P,({y:P | ¬ x ≤ y ∧ ¬ y ≤ x}:Set P).ncard≤6)
    (_e:P → P → Prop)
    (lk r t:ℕ) (hr:r≤2) (hlk:_bl lk P)
    (hasPrev:Bool) (_cR:List (List ℕ))
    (_eN:hasPrev=true → 1 ≤ r∧_c (_f P _e (r - 1)) ∈ _cR)
    (st:_b4) (hst:_P P _e r t st)
    (_b5:(_k P _e r (t+1)).length≤16)
    (hcombo_mem:(_F P _e r (t+1)).map (_i (_k P _e r t)) ∈
      _bZ none r (_d P 0).ncard st)
    (hl1:_bI r t lk ((_F P _e r (t+1)).map (_i (_k P _e r t)))=true)
    (_ko :
      let prev := _k P _e r t; let nxt := _F P _e r (t + 1)
      let full := (Nat.shiftLeft 1 prev.length) - 1; let _j := nxt.map (_i prev); let sz := _j.length
      (if Nat.beq sz 1 then false
       else if Nat.beq sz 2 then _u (Nat.xor full (Nat.lor (_b _j 0) (_b _j 1))) st.rps
       else !Nat.beq (Nat.lor (Nat.lor (_b _j 0) (_b _j 1)) (_b _j 2)) full ||
         _u (Nat.xor full (Nat.lor (_b _j 0) (_b _j 1))) st.rps ||
         _u (Nat.xor full (Nat.lor (_b _j 0) (_b _j 2))) st.rps ||
         _u (Nat.xor full (Nat.lor (_b _j 1) (_b _j 2))) st.rps)=false)
    (hbadL0 :
      let verts' := _k P _e r (t + 1); let no := _B verts'; let ni := _t verts'
      let s0 := (_d P 0).ncard; let o0 := _b no 0; let o1 := _b no 1
      (if Nat.beq s0 2 then Nat.ble (_w (Nat.xor o0 (Nat.land o0 o1))+(6 - _b ni 1)) 1
       else let o2 := _b no 2
         Nat.ble (_w (Nat.xor o0 (Nat.land o0 o1))+(6 - _b ni 1)) 1 ||
         Nat.ble (_w (Nat.xor o0 (Nat.land o0 o2))+(6 - _b ni 2)) 1 ||
         Nat.ble (_w (Nat.xor o1 (Nat.land o1 o2))+(6 - _b ni 2)) 1)=false)
    (_kh :
      hasPrev=true → 1 ≤ r → r ≤ t+1 →
      let s0 := (_d P 0).ncard
      let s1_st := if t = 0 then 0 else (_d P 1 ∩ _aa P r).ncard
      let _X := if Nat.beq r 0 then 0 else if Nat.beq r 1 then s0 else s0 + s1_st
      _bD (_ad _X (_c (_k P _e r (t+1)))) (_gr _cR)=true) :
    let s0 := (_d P 0).ncard
    let prevPrefs := if hasPrev then _gr _cR else []
    let _j := (_F P _e r (t + 1)).map (_i (_k P _e r t))
    ∃ _H,
      _dK lk r s0 hasPrev prevPrefs none st _j=some _H ∧
      _P P _e r (t + 1) _H := by
  classical
  let prev := _k P _e r t
  let nxt := _F P _e r (t + 1)
  let _j := nxt.map (_i prev)
  let full := (Nat.shiftLeft 1 prev.length) - 1
  have hverts : _k P _e r (t + 1) = prev ++ nxt := by
    rfl
  have _dO : ∀ w ∈ nxt, w ∈ _d P (t + 1) ∩ _aa P r := by
    intro w hw
    change w ∈ _S (_al prev _e)
      (_d P (t+1) ∩ _aa P r) at hw
    exact (_ay _ _ _).1 hw
  have hnxt_nodup : nxt.Nodup := by
    change (_S (_al prev _e)
      (_d P (t+1) ∩ _aa P r)).Nodup
    exact _eA _ _
  have _fe : ∀ u ∈ prev, ∀ w ∈ nxt, ¬ w ≤ u := by
    intro u hu w hw hwu
    have hu' := (_aI P _e r t u).1 hu
    rcases hu'.1 with ⟨q,hqt,huq⟩
    have hw' := (_dO w hw).1
    rcases lt_or_eq_of_le hwu with hlt | heq
    · have _ju:=_cu P hw' huq hlt
      omega
    · subst u
      have hd := _bo P (show t + 1 ≠ q by omega)
      exact Set.disjoint_left.1 hd hw' huq
  have _e3 :
      ∀ i (hi:i < nxt.length) j (hj:j < nxt.length),
        i ≠ j → ¬ nxt[i] ≤ nxt[j] := by
    intro i hi j hj hij
    have hne : nxt[i] ≠ nxt[j] := by
      intro heq
      apply hij
      exact (List.Nodup.getElem_inj_iff hnxt_nodup).1 heq
    have hi' : nxt[i] ∈ _d P (t+1) :=
      (_dO _ (List.getElem_mem hi)).1
    have hj' : nxt[j] ∈ _d P (t+1) :=
      (_dO _ (List.getElem_mem hj)).1
    exact _bx P (t+1) hi' hj' hne
  have _ab : (prev ++ nxt).Nodup := by
    rw [← hverts]
    exact _a9 P _e r (t+1)
  have hprev16 : prev.length ≤ 16 := by
    rw [hverts,List.length_append] at _b5
    omega
  have hfold:=_hL prev nxt _ab _fe _cV
  have happend:=_en prev nxt _ab hprev16 _fe _e3
  have hadd:=_dG
    _fR prev nxt _fe _e3
    st.rps st.pds st.trs st.tds
  have hst' := hst
  change st.depth=t ∧
    st.s1=(if t=0 then 0 else (_d P 1 ∩ _aa P r).ncard) ∧
    st.s2=(if t≤1 then 0 else (_d P 2 ∩ _aa P r).ncard) ∧
    st.prevM=Nat.shiftLeft
      ((Nat.shiftLeft 1 (_F P _e r t).length) - 1)
      (prev.length - (_F P _e r t).length) ∧
    st.below=_c prev∧st.outL=_B prev ∧
    st.incL=_t prev ∧
    _G st.below st.rps st.pds st.trs st.tds
      (fun i j => ∃ (hi:i < prev.length) (hj:j < prev.length),
        ¬ prev[i] ≤ prev[j] ∧ ¬ prev[j] ≤ prev[i]) at hst'
  rcases hst' with ⟨_h7,hs1,hs2,hprevM,_be,_jb,hinc,_cb⟩
  rw [_be] at _cb
  have _dA:=_dN
    _eS _hq
    (_cI OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z41
      (_eR OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z40))
    prev nxt _fe _e3 st.rps st.pds st.trs st.tds _cb
  let res := _W prev.length full 0 _j
    (_c prev) (_B prev) st.rps st.pds st.trs st.tds
  have hresbelow:res.1=_c (prev ++ nxt):=hadd.1
  have hresout:res.2.1=_B (prev ++ nxt):=hadd.2
  have hresanti :
      _G (_c (prev ++ nxt))
        res.2.2.1 res.2.2.2.1 res.2.2.2.2.1 res.2.2.2.2.2
        (fun i j => ∃ (hi:i < (prev ++ nxt).length)
          (hj:j < (prev ++ nxt).length),
          ¬ (prev ++ nxt)[i]≤(prev ++ nxt)[j] ∧
          ¬ (prev ++ nxt)[j]≤(prev ++ nxt)[i]):=_dA
  have hlencombo : _j.length = nxt.length := by
    simp [_j]
  have hlenlayer : nxt.length = (_d P (t + 1) ∩ _aa P r).ncard := by
    change (_S (_al prev _e)
      (_d P (t+1) ∩ _aa P r)).length=_
    exact _aj _ _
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
      (_t (prev ++ nxt)).take prev.length ++
        _j.map (fun m => _w (Nat.xor full m)+(_j.length - 1)) =
      _t (prev ++ nxt) := by
    simpa [_j,full] using happend
  have _bj:_bD _j
      (_bZ none r (_d P 0).ncard st)=true :=
    (_dy _ _).2 hcombo_mem
  have hflag :
      (hasPrev && Nat.ble r (t+1) &&
        !_bD
          (_ad
            (if Nat.beq r 0 then 0 else
              if Nat.beq r 1 then (_d P 0).ncard
              else (_d P 0).ncard+st.s1)
            res.1)
          (if hasPrev then _gr _cR else [])) = false := by
    cases hasPrev with
    | false => simp
    | true =>
      have hr1:1 ≤ r:=(_eN rfl).1
      by_cases hrt:r ≤ t+1
      · have hm:=_kh rfl hr1 hrt
        rw [hs1,hresbelow, ← hverts]
        simp only [Bool.true_eq,if_true]
        rw [hm]
        simp
      · simp [Nat.ble_eq,hrt]
  let _H : _b4 := {
    depth:=t+1
    s1:=if Nat.beq t 0 then _j.length else st.s1
    s2:=if Nat.beq t 1 then _j.length else st.s2
    prevM:=Nat.shiftLeft ((Nat.shiftLeft 1 _j.length) - 1) prev.length
    below:=res.1
    outL:=res.2.1
    incL:=_t (prev ++ nxt)
    rps:=res.2.2.1
    pds:=res.2.2.2.1
    trs:=res.2.2.2.2.1
    tds:=res.2.2.2.2.2
  }
  refine ⟨_H, ?_, ?_⟩
  · change _dK lk r (_d P 0).ncard hasPrev
      (if hasPrev then _gr _cR else []) none st _j=some _H
    unfold _dK
    rw [_bj]
    simp only [Bool.not_true,Bool.false_eq_true,if_false]
    rw [_h7,hl1]
    simp only [Bool.not_true,Bool.false_eq_true,if_false]
    rw [_be,_jb,hinc,_l]
    change (match
      _j.foldl (fun acc m => match acc with
        | none => none
        | some il => _a3 (Nat.xor full m) il)
        (some (_t prev)) with
      | none => none
      | some ni0 => _)=some _H
    rw [hfold]
    dsimp only
    rw [_ko]
    simp only [Bool.false_eq_true,if_false]
    change (if
      (if Nat.beq (_d P 0).ncard 2 then
        Nat.ble (_w (Nat.xor (_b res.2.1 0)
          (Nat.land (_b res.2.1 0) (_b res.2.1 1))) +
          (6 - _b ((_t (prev ++ nxt)).take prev.length ++
            _j.map (fun m => _w (Nat.xor full m)+(_j.length - 1))) 1)) 1
      else
        Nat.ble (_w (Nat.xor (_b res.2.1 0)
          (Nat.land (_b res.2.1 0) (_b res.2.1 1))) +
          (6 - _b ((_t (prev ++ nxt)).take prev.length ++
            _j.map (fun m => _w (Nat.xor full m)+(_j.length - 1))) 1)) 1 ||
        Nat.ble (_w (Nat.xor (_b res.2.1 0)
          (Nat.land (_b res.2.1 0) (_b res.2.1 2))) +
          (6 - _b ((_t (prev ++ nxt)).take prev.length ++
            _j.map (fun m => _w (Nat.xor full m)+(_j.length - 1))) 2)) 1 ||
        Nat.ble (_w (Nat.xor (_b res.2.1 1)
          (Nat.land (_b res.2.1 1) (_b res.2.1 2))) +
          (6 - _b ((_t (prev ++ nxt)).take prev.length ++
            _j.map (fun m => _w (Nat.xor full m)+(_j.length - 1))) 2)) 1)
      then none else _)=some _H
    rw [hnewinc,hresout, ← hverts,hbadL0]
    simp only [Bool.false_eq_true,if_false]
    rw [hflag]
    simp only [Bool.false_eq_true,if_false]
    dsimp only [_H]
    rw [hverts, ← hresout]
  · change _P P _e r (t+1) _H
    unfold _P
    dsimp only [_H]
    rw [hns1,hns2,hresbelow,hresout,hlencombo,hverts]
    simp only [List.length_append,Nat.add_sub_cancel_right]
    refine ⟨True.intro,True.intro,True.intro, ?_,
      True.intro,True.intro,True.intro, ?_⟩
    · change Nat.shiftLeft ((Nat.shiftLeft 1 nxt.length) - 1) prev.length =
        Nat.shiftLeft ((Nat.shiftLeft 1 nxt.length) - 1)
          (prev.length+nxt.length - nxt.length)
      rw [Nat.add_sub_cancel_right]
    · simpa only [List.length_append,Nat.add_sub_cancel_right] using hresanti
def _ep:=_o.2.2.2.2.2.2.1
def _gw:=_o.2.2.2.2.2.2.2
set_option maxHeartbeats 0 in
theorem _gc (P:Type) [PartialOrder P] [Fintype P]
    (_cC:∀ s:Finset P,(s:Set P).Pairwise (fun a b => ¬ a ≤ b) → s.card≤3)
    (hno4:∀ a b c d:P,
      (¬ a ≤ b ∧ ¬ b ≤ a) → (¬ a ≤ c ∧ ¬ c ≤ a) → (¬ a ≤ d ∧ ¬ d ≤ a) →
      (¬ b ≤ c ∧ ¬ c ≤ b) → (¬ b ≤ d ∧ ¬ d ≤ b) → (¬ c ≤ d ∧ ¬ d ≤ c) → False)
    (_e:P → P → Prop) (r t:ℕ)
    (st:_b4) (hst:_P P _e r t st)
    (_jt:_F P _e r (t+1) ≠ []) :
    let prev := _k P _e r t
    let nxt := _F P _e r (t + 1)
    let n := prev.length
    let full := (Nat.shiftLeft 1 n) - 1
    let _j := nxt.map (_i prev)
    let sz := _j.length
    (if Nat.beq sz 1 then false
     else if Nat.beq sz 2 then
       _u (Nat.xor full (Nat.lor (_b _j 0) (_b _j 1))) st.rps
     else
       !Nat.beq (Nat.lor (Nat.lor (_b _j 0) (_b _j 1)) (_b _j 2)) full ||
       _u (Nat.xor full (Nat.lor (_b _j 0) (_b _j 1))) st.rps ||
       _u (Nat.xor full (Nat.lor (_b _j 0) (_b _j 2))) st.rps ||
       _u (Nat.xor full (Nat.lor (_b _j 1) (_b _j 2))) st.rps) = false := by
  classical
  let prev := _k P _e r t
  let nxt := _F P _e r (t + 1)
  let full := (Nat.shiftLeft 1 prev.length) - 1
  have _b6 (i : ℕ) : full.testBit i = decide (i < prev.length) := by
    simp [full,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one]
  have _dO (w : P) (hw : w ∈ nxt) : w ∈ _d P (t + 1) := by
    change w ∈ _S (_al prev _e)
      (_d P (t+1) ∩ _aa P r) at hw
    exact ((_ay _ _ _).mp hw).1
  have _fe (i:ℕ) (hi:i < prev.length) (w:P) (hw:w ∈ nxt) :
      ¬ w ≤ prev[i] := by
    have hx:prev[i] ∈ _bm P t ∩ _aa P r :=
      (_aI P _e r t _).mp (List.getElem_mem hi)
    obtain ⟨q,hqt,hxq⟩:=hx.1
    have hwlayer:=_dO w hw
    intro hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · have _ju:=_cu P hwlayer hxq hlt
      omega
    · have hne : q ≠ t + 1 := by omega
      have hd:=_bo P hne
      have hwq : w ∈ _d P q := by
        rw [heq]
        exact hxq
      exact Set.disjoint_left.mp hd hwq hwlayer
  have _dA (w1 w2:P) (hw1:w1 ∈ nxt) (hw2:w2 ∈ nxt)
      (hne : w1 ≠ w2) : ¬ w1 ≤ w2 ∧ ¬ w2 ≤ w1 := by
    constructor
    · exact _bx P (t+1) (_dO w1 hw1)
        (_dO w2 hw2) hne
    · exact _bx P (t+1) (_dO w2 hw2)
        (_dO w1 hw1) hne.symm
  have _bR (i:ℕ) (hi:i < prev.length) (w:P) (hw:w ∈ nxt)
      (hm:(_i prev w).testBit i=false) :
      ¬ prev[i] ≤ w ∧ ¬ w ≤ prev[i] := by
    have hb:=_fe i hi w hw
    have hn : ¬ ∃ hj : i < prev.length, prev[i] < w := by
      simpa [_aK] using hm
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
  obtain ⟨_,_,_,_,_be,_,_,_cb⟩:=hst
  have hpairs:∀ idx < st.rps.length, ∃ b a,
      b < a∧a < prev.length ∧
      (∃ (hb:b < prev.length) (ha:a < prev.length),
        ¬ prev[b] ≤ prev[a] ∧ ¬ prev[a] ≤ prev[b]) ∧
      _b st.rps idx = Nat.lor (Nat.shiftLeft 1 b) (Nat.shiftLeft 1 a) := by
    intro idx _gb
    have hh:=_cb.2.1 idx _gb
    rw [_be,_l] at hh
    obtain ⟨b,a,hba,ha,hab,hrp,_⟩:=hh
    exact ⟨b,a,hba,ha,hab,hrp⟩
  have pair_false (w1 w2:P) (hw1:w1 ∈ nxt) (hw2:w2 ∈ nxt)
      (hne:w1 ≠ w2) :
      _u
        (Nat.xor full (Nat.lor (_i prev w1) (_i prev w2)))
        st.rps = false := by
    cases hres:_u
        (Nat.xor full (Nat.lor (_i prev w1) (_i prev w2)))
        st.rps with
    | false => rfl
    | true =>
      obtain ⟨rp,hrp,hland⟩:=(_f5 _ _).mp hres
      obtain ⟨idx,_gb,heq⟩:=List.mem_iff_getElem.mp hrp
      obtain ⟨b,a,hba,ha,hab,hr⟩:=hpairs idx _gb
      have hb:b < prev.length:=Nat.lt_trans hba ha
      have hrp_eq : rp = Nat.lor (Nat.shiftLeft 1 b) (Nat.shiftLeft 1 a) := by
        rw [← heq, ← hget st.rps idx _gb]
        exact hr
      rw [hrp_eq] at hland
      have hbits:=((OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z40 b a 0 hba).2 _).mp hland
      have hb1 : (_i prev w1).testBit b = false := by
        have hh:=hbits.1
        simp [Nat.testBit_xor,Nat.testBit_or,_b6,hb] at hh
        exact hh.1
      have hb2 : (_i prev w2).testBit b = false := by
        have hh:=hbits.1
        simp [Nat.testBit_xor,Nat.testBit_or,_b6,hb] at hh
        exact hh.2
      have ha1 : (_i prev w1).testBit a = false := by
        have hh:=hbits.2
        simp [Nat.testBit_xor,Nat.testBit_or,_b6,ha] at hh
        exact hh.1
      have ha2 : (_i prev w2).testBit a = false := by
        have hh:=hbits.2
        simp [Nat.testBit_xor,Nat.testBit_or,_b6,ha] at hh
        exact hh.2
      obtain ⟨_,_,hab1,hab2⟩:=hab
      exact False.elim
        (hno4 prev[b] prev[a] w1 w2
          ⟨hab1,hab2⟩ (_bR b hb w1 hw1 hb1) (_bR b hb w2 hw2 hb2)
          (_bR a ha w1 hw1 ha1) (_bR a ha w2 hw2 ha2)
          (_dA w1 w2 hw1 hw2 hne))
  have hnlen : nxt.length ≤ 3 := by
    have _it :
        (_d P (t+1) ∩ _aa P r).ncard ≤
          (_d P (t+1)).ncard :=
      Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)
    have _kn:=_dz P _cC (t+1)
    change (_S (_al prev _e)
      (_d P (t+1) ∩ _aa P r)).length≤3
    rw [_aj]
    omega
  have _ab : nxt.Nodup := by
    change (_S (_al prev _e)
      (_d P (t+1) ∩ _aa P r)).Nodup
    exact _eA _ _
  have _dt (w1 w2 w3:P)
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
          (_bR i hi w1 hw1 h1) (_bR i hi w2 hw2 h2)
          (_bR i hi w3 hw3 h3) (_dA w1 w2 hw1 hw2 h12)
          (_dA w1 w3 hw1 hw3 h13) (_dA w2 w3 hw2 hw3 h23)
      simpa [Nat.testBit_or,_b6,hi] using hc
    · simp [Nat.testBit_or,_b6,hi,_aK]
  change
    (if Nat.beq (nxt.map (_i prev)).length 1 then false
     else if Nat.beq (nxt.map (_i prev)).length 2 then
       _u (Nat.xor full
         (Nat.lor (_b (nxt.map (_i prev)) 0)
           (_b (nxt.map (_i prev)) 1))) st.rps
     else
       !Nat.beq (Nat.lor
         (Nat.lor (_b (nxt.map (_i prev)) 0)
           (_b (nxt.map (_i prev)) 1))
         (_b (nxt.map (_i prev)) 2)) full ||
       _u (Nat.xor full
         (Nat.lor (_b (nxt.map (_i prev)) 0)
           (_b (nxt.map (_i prev)) 1))) st.rps ||
       _u (Nat.xor full
         (Nat.lor (_b (nxt.map (_i prev)) 0)
           (_b (nxt.map (_i prev)) 2))) st.rps ||
       _u (Nat.xor full
         (Nat.lor (_b (nxt.map (_i prev)) 1)
           (_b (nxt.map (_i prev)) 2))) st.rps)=false
  cases hl:nxt with
  | nil =>
    exact False.elim (_jt hl)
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
          have hh:=_ab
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
            have hh:=_ab
            simp [hl,hr,hs,hk] at hh
            exact hh.1.1
          have h13 : w1 ≠ w3 := by
            have hh:=_ab
            simp [hl,hr,hs,hk] at hh
            exact hh.1.2
          have h23 : w2 ≠ w3 := by
            have hh:=_ab
            simp [hl,hr,hs,hk] at hh
            exact hh.2
          have hc:=_dt w1 w2 w3 hw1 hw2 hw3 h12 h13 h23
          have hp12:=pair_false w1 w2 hw1 hw2 h12
          have hp13:=pair_false w1 w3 hw1 hw3 h13
          have hp23:=pair_false w2 w3 hw2 hw3 h23
          simp only [hl,hr,hs,hk,List.map_cons,List.map_nil]
          change (!Nat.beq
            (Nat.lor (Nat.lor (_i prev w1) (_i prev w2))
              (_i prev w3)) full ||
            _u (Nat.xor full
              (Nat.lor (_i prev w1) (_i prev w2))) st.rps ||
            _u (Nat.xor full
              (Nat.lor (_i prev w1) (_i prev w3))) st.rps ||
            _u (Nat.xor full
              (Nat.lor (_i prev w2) (_i prev w3))) st.rps)=false
          rw [hc,hp12,hp13,hp23]
          simp
        | cons w4 rest4 =>
          simp [hl,hr,hs,hk] at hnlen
          omega
theorem _ff (P:Type) [PartialOrder P] [Fintype P]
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
  have _cc:b.length=_a.length:=_l _a
  have _ab:_a.Nodup:=_a5 P _e q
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
  have _iL (i j:Nat) (hi:i < _a.length) (hj:j < _a.length) :
      (_b b i).testBit j = true ↔ _a[j] ≤ _a[i] := by
    rw [show b=_c _a from rfl,_I _a hi]
    simp [hj]
  have _jc (i j:Nat) (hi:i < _a.length) :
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
          (_iL i i hi hi).2 le_rfl
        simp [hb]
      · have hne : _a[j] ≠ _a[i] := by
          intro heq
          apply hji
          first
          | exact (_ab.getElem_inj_iff).mp heq
          | exact (_ab.getElem_inj_iff j i).mp heq
          | exact (_ab.getElem_inj_iff hj hi).mp heq
          | exact (_ab.getElem_inj_iff).mpr heq
          | exact (_ab.getElem_inj_iff j i).mpr heq
          | exact (_ab.getElem_inj_iff hj hi).mpr heq
          | simpa only [_ab.getElem_inj_iff] using heq
        have hlt : _a[j] < _a[i] ↔ _a[j] ≤ _a[i] := by
          constructor
          · exact le_of_lt
          · intro h
            exact lt_of_le_of_ne h hne
        have hb:=_iL i j hi hj
        cases hval:(_b b i).testBit j <;>
          simp [hji,hj,hlt,hval] at hb ⊢ <;> exact hb
    · have hb : (_b b i).testBit j = false := by
        rw [show b=_c _a from rfl,
          _I _a hi]
        simp [hj]
      have hji : j ≠ i := by
        intro h
        subst j
        exact hj hi
      simp [hb,hji,hj]
  have _kp (x m:Nat) :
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
    have _kL:Nat.xor (_b b i) (Nat.shiftLeft 1 i)+1≤2 ^ m ↔
        Nat.xor (_b b i) (Nat.shiftLeft 1 i) < 2 ^ m := by omega
    rw [_kL,_kp]
    constructor
    · intro h j hj hlt
      by_contra hnot
      have hmj : m ≤ j := by omega
      have ht:=(_jc i j hi).2 ⟨hj,hlt⟩
      rw [h j hmj] at ht
      contradiction
    · intro h j hj
      cases hb:(Nat.xor (_b b i) (Nat.shiftLeft 1 i)).testBit j with
      | false => rfl
      | true =>
          obtain ⟨hj',hlt⟩:=(_jc i j hi).1 hb
          have:=h j hj' hlt
          omega
  · intro i hi
    let fl := (List.range b.length).filter (fun j =>
      !Nat.beq j i &&
      Nat.beq (Nat.land (Nat.shiftRight (_b b i) j) 1) 0 &&
      Nat.beq (Nat.land (Nat.shiftRight (_b b j) i) 1) 0)
    have _jr (j : Nat) : (!Nat.beq j i) = true ↔ j ≠ i := by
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
      simp only [fl,List.mem_filter,List.mem_range,Bool.and_eq_true,_jr]
      rw [OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z6,OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z6]
      rw [_cc]
      constructor
      · rintro ⟨hj,⟨⟨hji,h1⟩,h2⟩⟩
        refine ⟨hj, ?_, ?_⟩
        · intro h
          have ht:=(_iL j i hj hi).2 h
          rw [h2] at ht
          contradiction
        · intro h
          have ht:=(_iL i j hi hj).2 h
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
          | true => exact False.elim (h2 ((_iL i j hi hj).1 hv))
        have hb2 : (_b b j).testBit i = false := by
          cases hv:(_b b j).testBit i with
          | false => rfl
          | true => exact False.elim (h1 ((_iL j i hj hi).1 hv))
        exact ⟨hj,⟨⟨hji,hb1⟩,hb2⟩⟩
    have _kq:fl.Nodup :=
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
    have hinc : _b (_t _a) i = fs.card := by
      have _gb : i < (_t _a).length := by
        simpa [_dv] using hi
      rw [hget (_t _a) i _gb]
      simp only [_t,List.getElem_map,List.getElem_range]
      congr 1
      ext j
      simp only [Finset.mem_filter,Finset.mem_range,fs]
      constructor
      · rintro ⟨hj,⟨_,_,h1,h2⟩⟩
        exact ⟨hj,⟨hj,h1,h2⟩⟩
      · rintro ⟨hj,⟨_,h1,h2⟩⟩
        exact ⟨hj,⟨hi,hj,h1,h2⟩⟩
    have _ga : incB i = _b (_t _a) i := by
      change fl.length=_b (_t _a) i
      rw [hinc, ← hfin,List.toFinset_card_of_nodup _kq]
    rw [_ga,_aw _a _ab hi]
    congr 1
    ext z
    simp only [Set.mem_setOf_eq]
    rw [_aE P _e q z]
theorem _d0 (P:Type) [PartialOrder P] [Fintype P]
    (_e:P → P → Prop)
    (r:ℕ) (hr:r=1∨r=2)
    (hM0:(_d P 0).ncard=2)
    (hbPrev_iff:∀ i (hi:i < (_f P _e (r - 1)).length),
      (_f P _e (r - 1))[i] ∈ _bm P (r - 1) ↔ i < (_bm P (r - 1)).ncard)
    (_bR :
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
    let _dk := if Nat.beq r 1 then 2 else 2 + l1.length
    let lrIn := if Nat.beq r 1 then l1 else
      (List.range n).filter (fun i =>
        Nat.ble _dk i && Nat.ble (Nat.xor (_b b i) (Nat.shiftLeft 1 i)+1) (Nat.shiftLeft 1 _dk))
    let incB (i : Nat) : Nat :=
      ((List.range n).filter (fun j =>
        !Nat.beq j i &&
        Nat.beq (Nat.land (Nat.shiftRight (_b b i) j) 1) 0 &&
        Nat.beq (Nat.land (Nat.shiftRight (_b b j) i) 1) 0)).length
    _dk=(_bm P (r - 1)).ncard ∧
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
  let _dk := if Nat.beq r 1 then 2 else 2 + l1.length
  let lrIn := if Nat.beq r 1 then l1 else
    (List.range n).filter (fun i =>
      Nat.ble _dk i &&
        Nat.ble (Nat.xor (_b b i) (Nat.shiftLeft 1 i)+1) (Nat.shiftLeft 1 _dk))
  let incB (i : Nat) : Nat :=
    ((List.range n).filter (fun j =>
      !Nat.beq j i &&
      Nat.beq (Nat.land (Nat.shiftRight (_b b i) j) 1) 0 &&
      Nat.beq (Nat.land (Nat.shiftRight (_b b j) i) 1) 0)).length
  change _dk=(_bm P (r - 1)).ncard∧lrIn.Nodup ∧
    (∀ i,i ∈ lrIn ↔ ∃ hi:i < _a.length,_a[i] ∈ _d P r) ∧
    lrIn.length=(_d P r ∩ _aa P (r - 1)).ncard ∧
    ∀ i (hi:i < _a.length),
      incB i=({z:P | z ∈ _aa P (r - 1) ∧ ¬ _a[i] ≤ z ∧ ¬ z ≤ _a[i]}:Set P).ncard
  have hn:n=_a.length:=_l _a
  have hvnd:_a.Nodup:=_a5 P _e (r - 1)
  have hvH : ∀ i (hi : i < _a.length), _a[i] ∈ _aa P (r - 1) := by
    intro i hi
    exact (_aE P _e (r - 1) _a[i]).mp (List.getElem_mem hi)
  have hHindex : ∀ x ∈ _aa P (r - 1), ∃ j, ∃ hj : j < _a.length, _a[j] = x := by
    intro x hx
    have hm:x ∈ _a:=(_aE P _e (r - 1) x).mpr hx
    obtain ⟨j,hj,heq⟩:=List.mem_iff_getElem.mp hm
    exact ⟨j,hj,heq⟩
  have _ga:∀ (S:Set P) (fl:List ℕ),fl.Nodup →
      (∀ i,i ∈ fl ↔ ∃ hi:i < _a.length,_a[i] ∈ S) →
      fl.length = (S ∩ _aa P (r - 1)).ncard := by
    intro S fl hnd hiff
    have _gb : ∀ i, i ∈ fl.toFinset → i < _a.length := by
      intro i hi
      exact ((hiff i).mp (List.mem_toFinset.mp hi)).choose
    have hc : fl.toFinset.card = (S ∩ _aa P (r - 1)).toFinset.card := by
      apply Finset.card_bij (fun i hi => _a[i]'(_gb i hi))
      · intro i hi
        have hs:=(hiff i).mp (List.mem_toFinset.mp hi)
        have hs' : _a[i]'(_gb i hi) ∈ S := by
          obtain ⟨hi',hs'⟩:=hs
          simpa using hs'
        simpa using
          (show _a[i]'(_gb i hi) ∈ S ∩ _aa P (r - 1) from
            ⟨hs',hvH i (_gb i hi)⟩)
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
  have _hV : ∃ suf, _a = _S _e (_d P 0) ++ suf := by
    obtain ⟨suf,hsuf,_⟩ :=
      _Y P _e (r - 1) 0 (Fintype.card P) (Nat.zero_le _)
    refine ⟨suf, ?_⟩
    simpa [_a,_f,_k,_Q] using hsuf
  have hpLen : (_S _e (_d P 0)).length = 2 := by
    rw [_aj,hM0]
  have _c0 : ∀ i (hi : i < _a.length), i < 2 ↔ _a[i] ∈ _d P 0 := by
    intro i hi
    obtain ⟨suf,hsuf⟩:=_hV
    constructor
    · intro hi2
      have hip : i < (_S _e (_d P 0)).length := by omega
      have hm:(_S _e (_d P 0))[i] ∈ _d P 0 :=
        (_ay _e (_d P 0) _).mp (List.getElem_mem hip)
      have heq : _a[i] = (_S _e (_d P 0))[i]'hip := by
        simp [hsuf,hip]
      simpa [heq] using hm
    · intro hm
      have hmp:_a[i] ∈ _S _e (_d P 0) :=
        (_ay _e (_d P 0) _).mpr hm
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
    have _iv:i ∈ l1 ↔
        ∃ hi:i < _a.length,2 ≤ i ∧
          ∀ j (hj : j < _a.length), _a[j] < _a[i] → j < 2 := by
      simp only [l1,List.mem_filter,List.mem_range,Bool.and_eq_true,hn]
      constructor
      · rintro ⟨hi,hi2,hm⟩
        have hi2' : 2 ≤ i := by simpa [Nat.ble] using hi2
        have hm' := (_bR.1 i 2 hi).mp (by
          simpa [b,_a,Nat.shiftLeft_eq] using hm)
        exact ⟨hi,hi2',hm'⟩
      · rintro ⟨hi,hi2,hm⟩
        refine ⟨hi, ?_, ?_⟩
        · simpa [Nat.ble] using hi2
        · have hm' := (_bR.1 i 2 hi).mpr hm
          simpa [b,_a,Nat.shiftLeft_eq] using hm'
    rw [_iv]
    constructor
    · rintro ⟨hi,hi2,hlt⟩
      refine ⟨hi, ?_⟩
      rw [_iq]
      change _a[i] ∉ _d P 0 ∧
        ∀ z:P,z ∉ _d P 0 → ¬ z < _a[i]
      constructor
      · intro hm
        have:=(_c0 i hi).mpr hm
        omega
      · intro z hz hzi
        have hzH:z ∈ _aa P (r - 1) :=
          _bF P (r - 1) _a[i] (hvH i hi) z (le_of_lt hzi)
        obtain ⟨j,hj,heq⟩:=hHindex z hzH
        have hj2 := hlt j hj (by simpa [heq] using hzi)
        exact hz (by simpa [heq] using (_c0 j hj).mp hj2)
    · rintro ⟨hi,hm⟩
      rw [_iq] at hm
      change _a[i] ∉ _d P 0 ∧
        ∀ z:P,z ∉ _d P 0 → ¬ z < _a[i] at hm
      refine ⟨hi, ?_, ?_⟩
      · by_contra h
        exact hm.1 ((_c0 i hi).mp (by omega))
      · intro j hj hji
        by_contra h
        exact hm.2 _a[j] (fun hz => h ((_c0 j hj).mpr hz)) hji
  have hl1card:l1.length=(_d P 1 ∩ _aa P (r - 1)).ncard :=
    _ga (_d P 1) l1 hl1nd hl1
  have hB0 : _bm P 0 = _d P 0 := by
    ext x
    simp only [_bm,Set.mem_setOf_eq]
    constructor
    · rintro ⟨q,hq,hx⟩
      have : q = 0 := by omega
      simpa [this] using hx
    · intro hx
      exact ⟨0,le_rfl,hx⟩
  have hB1 : _bm P 1 = _d P 0 ∪ _d P 1 := by
    ext x
    simp only [_bm,Set.mem_setOf_eq,Set.mem_union]
    constructor
    · rintro ⟨q,hq,hx⟩
      have : q = 0 ∨ q = 1 := by omega
      rcases this with rfl | rfl
      · exact Or.inl hx
      · exact Or.inr hx
    · rintro (hx | hx)
      · exact ⟨0, by omega, hx⟩
      · exact ⟨1,le_rfl,hx⟩
  have hrem1 : _ce P 1 = Set.univ \ _d P 0 := by
    rfl
  have hrem2 : _ce P 2 = (_bm P 1)ᶜ := by
    change _ce P 1 \ _d P 1=(_bm P 1)ᶜ
    rw [hrem1,hB1]
    ext x
    simp
  have hchar2:∀ x:P,x ∈ _d P 2 ↔
      x ∉ _bm P 1 ∧ ∀ z : P, z < x → z ∈ _bm P 1 := by
    intro x
    change (x ∈ _ce P 2 ∧ ∀ z ∈ _ce P 2, ¬ z < x) ↔ _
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
    simpa [incB,n,b,_a] using _bR.2
  rcases hr with hr | hr
  · subst r
    have hb : _dk = (_bm P (1 - 1)).ncard := by
      simp [_dk,hB0,hM0]
    have hlr : lrIn = l1 := by simp [lrIn]
    refine ⟨hb, ?_, ?_, ?_,hinc⟩
    · simpa [hlr] using hl1nd
    · simpa [hlr] using hl1
    · simpa [hlr] using hl1card
  · subst r
    have _it : _d P 1 ⊆ _aa P 1 := by
      intro x hx
      apply _bk P 1
      exact ⟨1,le_rfl,hx⟩
    have hint : _d P 1 ∩ _aa P 1 = _d P 1 := by
      exact Set.inter_eq_left.mpr _it
    have hl1card' : l1.length = (_d P 1).ncard := by
      simpa [hint] using hl1card
    have hBcard : (_bm P 1).ncard = 2 + l1.length := by
      rw [hB1]
      rw [Set.ncard_union_eq (_bo P (by decide : 0 ≠ 1))]
      rw [hM0, ← hl1card']
    have hb : _dk = (_bm P (2 - 1)).ncard := by
      simp [_dk,hBcard]
    have hneq21:Nat.beq 2 1=false:=rfl
    have hlrnd : lrIn.Nodup := by
      simp only [lrIn,hneq21,Bool.false_eq_true, ↓reduceIte]
      exact (List.nodup_range:(List.range n).Nodup).filter _
    have hlr:∀ i,i ∈ lrIn ↔
        ∃ hi : i < _a.length, _a[i] ∈ _d P 2 := by
      intro i
      have _iv:i ∈ lrIn ↔
          ∃ hi:i < _a.length,_dk ≤ i ∧
            ∀ j (hj : j < _a.length), _a[j] < _a[i] → j < _dk := by
        simp only [lrIn,hneq21,Bool.false_eq_true, ↓reduceIte,
          List.mem_filter,List.mem_range,Bool.and_eq_true,hn]
        constructor
        · rintro ⟨hi,hbi,hm⟩
          have hbi' : _dk ≤ i := by simpa [Nat.ble] using hbi
          exact ⟨hi,hbi',(_bR.1 i _dk hi).mp hm⟩
        · rintro ⟨hi,hbi,hm⟩
          refine ⟨hi, ?_,(_bR.1 i _dk hi).mpr hm⟩
          simpa [Nat.ble] using hbi
      rw [_iv]
      constructor
      · rintro ⟨hi,hbi,hlt⟩
        refine ⟨hi,(hchar2 _a[i]).mpr ⟨?_, ?_⟩⟩
        · intro hm
          have _gb := (hbPrev_iff i hi).mp (by simpa [_a] using hm)
          rw [← hb] at _gb
          omega
        · intro z hzi
          have hzH:z ∈ _aa P (2 - 1) :=
            _bF P (2 - 1) _a[i] (hvH i hi) z (le_of_lt hzi)
          obtain ⟨j,hj,heq⟩:=hHindex z hzH
          have hjb : j < _dk := hlt j hj (by simpa [heq] using hzi)
          have hjB := (hbPrev_iff j hj).mpr (by simpa [← hb] using hjb)
          simpa [_a,heq] using hjB
      · rintro ⟨hi,hm⟩
        obtain ⟨hnot,hall⟩:=(hchar2 _a[i]).mp hm
        refine ⟨hi, ?_, ?_⟩
        · by_contra h
          apply hnot
          have hiB := (hbPrev_iff i hi).mpr (by simpa [← hb] using (show i < _dk by omega))
          simpa [_a] using hiB
        · intro j hj hji
          have hjB:_a[j] ∈ _bm P 1:=hall _a[j] hji
          have hjlt := (hbPrev_iff j hj).mp (by simpa [_a] using hjB)
          simpa [← hb] using hjlt
    refine ⟨hb,hlrnd,hlr, ?_,hinc⟩
    exact _ga (_d P 2) lrIn hlrnd hlr
theorem _gX {P:Type} [Fintype P]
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
theorem _dg (P:Type) [PartialOrder P] [Fintype P]
    (hbiUnion:∀ (ls:List P) (F:P → Set P),
      ({w:P | ∃ y ∈ ls,w ∈ F y}:Set P).ncard ≤
        (ls.map (fun y => (F y).ncard)).sum)
    (hconst:∀ (ls:List P) (f:P → ℕ) (B:ℕ),
      (∀ y ∈ ls,f y ≤ B) → (ls.map f).sum ≤ ls.length * B)
    (_cV:∀ x:P,({y:P | ¬ x ≤ y ∧ ¬ y ≤ x}:Set P).ncard≤6)
    (r:ℕ) (hr:r=1∨r=2)
    (lr_list:List P)
    (_ab:lr_list.Nodup)
    (_bj:∀ y,y ∈ lr_list ↔ y ∈ _d P r ∩ _aa P (r - 1)) :
    let _cv := _aa P (r - 1)
    let _eO := _bm P (r - 1)
    let Lout := _d P r \ _cv
    let k := Lout.ncard
    let _dq := _cv.ncard - _eO.ncard
    let _fO (y : P) : ℕ :=
      ({z:P | z ∈ _cv ∧ ¬ y ≤ z ∧ ¬ z ≤ y}:Set P).ncard
    (_aa P r).ncard ≤ _cv.ncard+k +
      (if 1 ≤ k then k * (7 - _dq - k) else 0) +
      (lr_list.map (fun y => 6 - _fO y - k)).sum := by
  classical
  let _cv := _aa P (r - 1)
  let _eO := _bm P (r - 1)
  let Lout := _d P r \ _cv
  let k := Lout.ncard
  let _dq := _cv.ncard - _eO.ncard
  let _fO (y : P) : ℕ :=
    ({z:P | z ∈ _cv ∧ ¬ y ≤ z ∧ ¬ z ≤ y}:Set P).ncard
  let Wrest : Set P := _aa P r \ (_cv ∪ Lout)
  let Out (y : P) : Set P := {w ∈ Wrest | ¬ y ≤ w ∧ ¬ w ≤ y}
  let Bad (y : P) : Set P := {z : P | ¬ y ≤ z ∧ ¬ z ≤ y}
  have hBsub:_eO ⊆ _cv:=_bk P (r - 1)
  have hBdecomp:∀ x:P,
      x ∈ _bm P r ↔ x ∈ _eO ∨ x ∈ _d P r := by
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
    intro A B C S hab habc _it
    have hm:=Set.ncard_mono _it
    rw [Set.ncard_union_eq habc,Set.ncard_union_eq hab] at hm
    exact hm
  have hpartPrev : (_cv \ _eO).ncard + _eO.ncard = _cv.ncard := by
    have hd : Disjoint (_cv \ _eO) _eO := by
      apply Set.disjoint_left.mpr
      intro x hx hb
      exact hx.2 hb
    have heq : (_cv \ _eO) ∪ _eO = _cv := by
      ext x
      simp only [Set.mem_union,Set.mem_diff]
      constructor
      · rintro (⟨hx,_⟩ | hx)
        · exact hx
        · exact hBsub hx
      · intro hx
        by_cases hb:x ∈ _eO
        · exact Or.inr hb
        · exact Or.inl ⟨hx,hb⟩
    have hc:=Set.ncard_union_eq hd
    rw [heq] at hc
    exact hc.symm
  have hprev_rem : (_cv \ _eO).ncard = _dq := by
    dsimp [_dq]
    omega
  have _dA:∀ y z:P,y ∈ _d P r → z ∈ _d P r →
      y ≠ z → ¬ y ≤ z := by
    intro y z hy hz hne
    exact _bx P r hy hz hne
  have hout_incomp:∀ y ∈ Lout, ∀ z ∈ _cv \ _eO,
      ¬ y ≤ z ∧ ¬ z ≤ y := by
    intro y hy z hz
    have hyLayer:y ∈ _d P r:=hy.1
    have hyNot:y ∉ _cv:=hy.2
    have hnotyz : ¬ y ≤ z := by
      intro hyz
      exact hyNot (_bF P (r - 1) z hz.1 y hyz)
    have hnotzy : ¬ z ≤ y := by
      intro hzy
      have hne : z ≠ y := by
        intro he
        exact hyNot (he ▸ hz.1)
      have hlt:z < y:=lt_of_le_of_ne hzy hne
      obtain ⟨s,_,hs⟩:=_dl P z
      have hsr:s < r:=_cu P hs hyLayer hlt
      apply hz.2
      change ∃ q ≤ r - 1,z ∈ _d P q
      exact ⟨s, by omega, hs⟩
    exact ⟨hnotyz,hnotzy⟩
  have hin_bound : ∀ y ∈ lr_list, (Out y).ncard ≤ 6 - _fO y - k := by
    intro y hy
    have hy' := (_bj y).mp hy
    let I : Set P := {z : P | z ∈ _cv ∧ ¬ y ≤ z ∧ ¬ z ≤ y}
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
    have _it : I ∪ Lout ∪ Out y ⊆ Bad y := by
      intro z hz
      rcases hz with (hz | hz) | hz
      · exact ⟨hz.2.1,hz.2.2⟩
      · have hne : y ≠ z := by
          intro he
          exact hz.2 (he ▸ hy'.2)
        exact ⟨_dA y z hy'.1 hz.1 hne,
          _dA z y hz.1 hy'.1 hne.symm⟩
      · exact ⟨hz.2.1,hz.2.2⟩
    have hp:=hpack I Lout (Out y) (Bad y) hd1 hd2 _it
    have ht:(Bad y).ncard≤6:=_cV y
    have hi:I.ncard=_fO y:=rfl
    change (Out y).ncard≤6 - _fO y - k
    dsimp [k] at *
    omega
  have hout_bound : ∀ y ∈ Lout, (Out y).ncard ≤ 7 - _dq - k := by
    intro y hy
    let A : Set P := _cv \ _eO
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
    have _it : A ∪ J ∪ Out y ⊆ Bad y := by
      intro z hz
      rcases hz with (hz | hz) | hz
      · exact hout_incomp y hy z hz
      · have hne : y ≠ z := by
          intro he
          apply hz.2
          simpa [he]
        exact ⟨_dA y z hy.1 hz.1.1 hne,
          _dA z y hz.1.1 hy.1 hne.symm⟩
      · exact ⟨hz.2.1,hz.2.2⟩
    have hp:=hpack A J (Out y) (Bad y) hd1 hd2 _it
    have ht:(Bad y).ncard≤6:=_cV y
    have ha:A.ncard=_dq:=hprev_rem
    omega
  let Uout : Set P := {w : P | ∃ y ∈ Lout, w ∈ Out y}
  let Uin : Set P := {w : P | ∃ y ∈ lr_list, w ∈ Out y}
  have _dt : _aa P r ⊆ _cv ∪ Lout ∪ Uout ∪ Uin := by
    intro w hw
    by_cases hwh:w ∈ _cv
    · exact Or.inl (Or.inl (Or.inl hwh))
    by_cases hwo:w ∈ Lout
    · exact Or.inl (Or.inl (Or.inr hwo))
    have hwl : w ∉ _d P r := by
      intro hwl
      exact hwo ⟨hwl,hwh⟩
    have hwBprev : w ∉ _eO := by
      intro hb
      exact hwh (hBsub hb)
    have hwB : w ∉ _bm P r := by
      intro hb
      rcases (hBdecomp w).mp hb with hb | hb
      · exact hwBprev hb
      · exact hwl hb
    have hnall : ¬ ∀ x ∈ _bm P r, x < w := by
      change w ∈ _bm P r ∨ ¬ (∀ x ∈ _bm P r,x < w) at hw
      exact hw.resolve_left hwB
    have hex : ∃ y ∈ _d P r, ¬ y < w := by
      by_contra hn
      apply hnall
      intro x hx
      rcases (hBdecomp x).mp hx with hx | hx
      · exact _el P (r - 1) x hx w hwh
      · by_contra hlt
        exact hn ⟨x,hx,hlt⟩
    obtain ⟨y,hy,hynlt⟩:=hex
    have hnotwy : ¬ w ≤ y := by
      intro hwy
      have hne : w ≠ y := by
        intro he
        exact hwl (he ▸ hy)
      have hlt:w < y:=lt_of_le_of_ne hwy hne
      obtain ⟨s,_,hs⟩:=_dl P w
      have hsr:s < r:=_cu P hs hy hlt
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
    by_cases hyh:y ∈ _cv
    · exact Or.inr ⟨y,(_bj y).mpr ⟨hy,hyh⟩,hwout⟩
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
      (lr_list.map (fun y => 6 - _fO y - k)).sum := by
    have h1:=hbiUnion lr_list Out
    have h2:=hsum_mono lr_list (fun y => (Out y).ncard)
      (fun y => 6 - _fO y - k) hin_bound
    exact le_trans h1 h2
  let lout_list := _S (fun _ _ : P => False) Lout
  have hlout_mem : ∀ y, y ∈ lout_list ↔ y ∈ Lout := by
    intro y
    exact _ay (fun _ _:P => False) Lout y
  have hlout_len : lout_list.length = k := by
    exact _aj (fun _ _:P => False) Lout
  have hUout_eq : Uout = {w : P | ∃ y ∈ lout_list, w ∈ Out y} := by
    ext w
    simp only [Uout,Set.mem_setOf_eq]
    constructor
    · rintro ⟨y,hy,hw⟩
      exact ⟨y,(hlout_mem y).mpr hy,hw⟩
    · rintro ⟨y,hy,hw⟩
      exact ⟨y,(hlout_mem y).mp hy,hw⟩
  have huout:Uout.ncard ≤
      (if 1 ≤ k then k * (7 - _dq - k) else 0) := by
    by_cases hk:1 ≤ k
    · rw [if_pos hk,hUout_eq]
      have h1:=hbiUnion lout_list Out
      have h2:=hconst lout_list (fun y => (Out y).ncard)
        (7 - _dq - k) (by
          intro y hy
          exact hout_bound y ((hlout_mem y).mp hy))
      rw [hlout_len] at h2
      exact le_trans h1 h2
    · have hk0 : k = 0 := by omega
      have hnil : lout_list = [] := by
        apply List.eq_nil_of_length_eq_zero
        omega
      have _gx : Uout = ∅ := by
        rw [hUout_eq,hnil]
        ext w
        simp
      rw [if_neg hk,_gx]
      simp
  have hc:=Set.ncard_mono _dt
  have hc1:=Set.ncard_union_le (_cv ∪ Lout ∪ Uout) Uin
  have hc2:=Set.ncard_union_le (_cv ∪ Lout) Uout
  have hc3:=Set.ncard_union_le _cv Lout
  change (_aa P r).ncard ≤ _cv.ncard+k +
      (if 1 ≤ k then k * (7 - _dq - k) else 0) +
      (lr_list.map (fun y => 6 - _fO y - k)).sum
  dsimp [k] at *
  omega
end PB
namespace FC
def _w (m:Nat):Nat :=
 (Nat.land m 1)+(Nat.land (Nat.shiftRight m 1) 1)+(Nat.land (Nat.shiftRight m 2) 1)+(Nat.land (Nat.shiftRight m 3) 1) +
 (Nat.land (Nat.shiftRight m 4) 1)+(Nat.land (Nat.shiftRight m 5) 1)+(Nat.land (Nat.shiftRight m 6) 1)+(Nat.land (Nat.shiftRight m 7) 1) +
 (Nat.land (Nat.shiftRight m 8) 1)+(Nat.land (Nat.shiftRight m 9) 1)+(Nat.land (Nat.shiftRight m 10) 1)+(Nat.land (Nat.shiftRight m 11) 1) +
 (Nat.land (Nat.shiftRight m 12) 1)+(Nat.land (Nat.shiftRight m 13) 1)+(Nat.land (Nat.shiftRight m 14) 1)+(Nat.land (Nat.shiftRight m 15) 1)
def _b:List Nat → Nat → Nat
 | [],_ => 0
 | x :: _,0 => x
 | _ :: xs,i+1 => _b xs i
def _aS:List Nat → Nat
 | [] => 1
 | x :: xs => Nat.lor (Nat.land x 65535) (Nat.shiftLeft (_aS xs) 16)
inductive BST where
 | lf:BST
 | nd:BST → Nat → BST → BST
def _cw (k:Nat):BST → Bool
 | BST.lf => false
 | BST.nd l x r =>
  if Nat.beq k x then true
  else if Nat.ble k x then _cw k l
  else _cw k r
def _cN:List BST → Nat → BST
 | [],_ => BST.lf
 | b :: _,0 => b
 | _ :: bs,i+1 => _cN bs i
def _a7 (x:Nat):List Nat → List Nat
 | [] => [x]
 | y :: ys =>
  if Nat.beq x y then y :: ys
  else if Nat.ble x y then x :: y :: ys
  else y :: _a7 x ys
def _ai:List Nat → List Nat
 | [] => []
 | x :: xs => _a7 x (_ai xs)
def _ag (mask:Nat):Nat → List Nat → List (Nat × Nat)
 | _,[] => []
 | i,b :: bs =>
  if Nat.beq (Nat.land (Nat.shiftRight mask i) 1) 1 then
   (i,b) :: _ag mask (i+1) bs
  else _ag mask (i+1) bs
def _dm (a ba:Nat):List (Nat × Nat) → Bool
  | [] => true
  | (b,bb) :: rest =>
    (Nat.beq (Nat.land (Nat.shiftRight bb a) 1) 1 ||
     Nat.beq (Nat.land (Nat.shiftRight ba b) 1) 1) &&
    _dm a ba rest
def _au:List (Nat × Nat) → Bool
 | [] => true
 | (a,ba) :: rest => _dm a ba rest && _au rest
def _D (below:List Nat) (mask:Nat):Bool :=
 _au (_ag mask 0 below)
def _a2:List Nat → Nat → Nat → List Nat
 | [],_,_ => []
 | x :: xs,0,mask => Nat.lor x mask :: xs
 | x :: xs,i+1,mask => x :: _a2 xs i mask
def _dh (_jl:Nat):Nat → Nat → List Nat → List Nat
 | 0,_,_ => []
 | rem+1,v,below =>
  Nat.xor (Nat.land (_b below v) _jl) (Nat.shiftLeft 1 v) ::
   _dh _jl rem (v+1) below
def _ae (below:List Nat):Nat → Nat → List Nat → List Nat
 | 0,_,acc => acc
 | rem+1,v,acc =>
  let mv  := Nat.xor (_b below v) (Nat.shiftLeft 1 v)
  let mv1 := Nat.xor (_b below (v - 1)) (Nat.shiftLeft 1 (v - 1))
  let acc' := if Nat.beq mv mv1 then _a2 acc v (Nat.shiftLeft 1 (v - 1)) else acc
  _ae below rem (v+1) acc'
def _az (rB s0 s1 s2 _g:Nat) (below:List Nat):List Nat :=
 let _jl := (Nat.shiftLeft 1 _g) - 1
 let req0 := _dh _jl _g 0 below
 let req1 := if Nat.ble 2 _g then _a2 req0 1 1 else req0
 let req2 := if Nat.beq s0 3 && Nat.ble 3 _g then _a2 req1 2 2 else req1
 let req3 := if Nat.ble 1 rB then
  let lim1 := if Nat.ble _g (s0 + s1) then _g else s0 + s1
  _ae below (lim1 - (s0+1)) (s0+1) req2
 else req2
 if Nat.ble 2 rB then
  let lim2 := if Nat.ble _g (s0 + s1 + s2) then _g else s0 + s1 + s2
  _ae below (lim2 - (s0+s1+1)) (s0+s1+1) req3
 else req3
def _aT (useSlack:Bool) (full _g u:Nat) (below _s _aJ incL:List Nat) :
    Nat → Nat → List Nat → List Nat
  | 0,_,req => req
  | rem+1,v,req =>
    let req' :=
      if Nat.beq u v || Nat.beq (Nat.land (Nat.shiftRight (_b below v) u) 1) 1 then req
      else
        let dm := Nat.land (_b _s v) (Nat.xor full (_b _s u))
        let dp := Nat.land (_b _aJ u) (Nat.xor full (_b _aJ v))
        let slV := if useSlack then 6 - _b incL v else 0
        let bad := Nat.ble (_w dm + _w dp + slV) 1 ||
                   (Nat.beq slV 0 && Nat.beq dm 0 && _D below dp) ||
                   (Nat.beq slV 0 && Nat.beq dp 0 && _D below dm)
        if bad then _a2 req u (Nat.shiftLeft 1 v) else req
    _aT useSlack full _g u below _s _aJ incL rem (v+1) req'
def _af (useSlack:Bool) (full _g:Nat) (below _s _aJ incL:List Nat) :
  Nat → Nat → List Nat → List Nat
 | 0,_,req => req
 | rem+1,u,req =>
  let req' := _aT useSlack full _g u below _s _aJ incL _g 0 req
  _af useSlack full _g below _s _aJ incL rem (u+1) req'
def _gy (v:Nat):List (List Nat) → List (List Nat)
 | [] => []
 | p :: ps => (v :: p) :: _gy v ps
def _ed (b:Nat) (req:List Nat) (_A:Nat)
  (recFn:Nat → List (List Nat)):Nat → Nat → List (List Nat)
 | 0,_ => []
 | rem+1,v =>
  let rv := _b req v
  let rest := _ed b req _A recFn rem (v + 1)
  if Nat.beq (Nat.land (Nat.shiftRight _A v) 1) 0 && Nat.beq (Nat.land _A rv) rv then
   _gy v (recFn (Nat.lor _A (Nat.shiftLeft 1 v))) ++ rest
  else rest
def _aV:Nat → Nat → List Nat → Nat → List (List Nat)
 | 0,_,_,_ => [[]]
 | fuel+1,b,req,_A => _ed b req _A (_aV fuel b req) b 0
def _aZ (_X _cX:Nat):Nat → List Nat → List Nat
 | _,[] => []
 | v,bv :: bs =>
  if Nat.ble (v+1) _X || !Nat.beq (Nat.land bv _cX) _cX then
   v :: _aZ _X _cX (v+1) bs
  else _aZ _X _cX (v+1) bs
def _br (bv:Nat):Nat → List Nat → Nat → Nat
 | _,[],acc => acc
 | idx,_jP :: rest,acc =>
  let acc' := if Nat.beq (Nat.land (Nat.shiftRight bv _jP) 1) 1 then
   Nat.lor acc (Nat.shiftLeft 1 idx)
  else acc
  _br bv (idx+1) rest acc'
def _fg (below keep:List Nat):List Nat → List Nat
 | [] => []
 | _kf :: rest => _br (_b below _kf) 0 keep 0 :: _fg below keep rest
def _ad (_X:Nat) (below:List Nat):List Nat :=
 let _cX := (Nat.shiftLeft 1 _X) - 1
 let keep := _aZ _X _cX 0 below
 _fg below keep keep
def _bW (origDone curDone:Nat):Nat → List Nat → Nat
 | _,[] => curDone
 | i,b :: bs =>
  let reqI := Nat.xor b (Nat.shiftLeft 1 i)
  let curDone' := if Nat.beq (Nat.land reqI origDone) reqI then Nat.lor curDone (Nat.shiftLeft 1 i) else curDone
  _bW origDone curDone' (i+1) bs
def _bt:Nat → Nat → List Nat → Nat
 | 0,done,_ => done
 | k+1,done,below => _bt k (_bW done done 0 below) below
def _b7 (t:Nat) (below:List Nat):List Nat :=
 let done := _bt (t + 1) 0 below
 below.take (_w done)
def _cO (b:List Nat):Nat → List BST → Bool
 | _,[] => true
 | done,bst :: rest =>
  let done' := _bW done done 0 b
  let hp := b.take (_w done')
  _cw (_aS hp) bst && _cO b done' rest
def _bS (survBST:BST) (prefBSTs:List BST):List (List Nat) → Bool
 | [] => true
 | b :: bs =>
  _cw (_aS b) survBST &&
  _cO b 0 prefBSTs &&
  _bS survBST prefBSTs bs
def _cP (survBST:BST) (prefBSTs:List BST) (_bB:List (List Nat)):Bool :=
 Nat.beq prefBSTs.length 16 && _bS survBST prefBSTs _bB
def _ec (leafKind inc0 inc1:Nat):Bool :=
 if Nat.beq leafKind 3 then Nat.ble inc0 3 && Nat.ble inc1 3
 else if Nat.beq leafKind 4 then Nat.ble inc0 4 && Nat.ble inc1 4 && (Nat.ble 4 inc0 || Nat.ble 4 inc1)
 else if Nat.beq leafKind 5 then Nat.ble 5 inc0 || Nat.ble 5 inc1
 else true
def _eq:List Nat → Bool
 | [] => true
 | m :: ms => !Nat.beq (Nat.land m 3) 3 && _eq ms
def _hs:List Nat → Bool
 | [] => false
 | m :: ms => Nat.beq (Nat.land m 3) 3 || _hs ms
def _bI (rB depth leafKind:Nat) (_j:List Nat):Bool :=
 if Nat.beq rB 0 || !Nat.beq depth 0 || Nat.beq leafKind 0 then true
 else
  let sz := _j.length
  if Nat.beq leafKind 1 then Nat.ble sz 2
  else if Nat.beq leafKind 2 then Nat.beq sz 3 && _eq _j
  else Nat.beq sz 3 && _hs _j
def _a1:Nat → List Nat → List Nat
 | _,[] => []
 | i,b :: bs => Nat.xor b (Nat.shiftLeft 1 i) :: _a1 (i+1) bs
def _cS (full x ltx outx:Nat) (below _s outL:List Nat):Nat → Nat → Bool
  | 0,_ => false
  | rem+1,y =>
    if Nat.beq ltx (_b _s y) &&
       _D below (Nat.land outx (Nat.xor full (_b outL y))) &&
       _D below (Nat.land (_b outL y) (Nat.xor full outx)) then true
    else _cS full x ltx outx below _s outL rem (y+1)
def _cq (full _g:Nat) (below _s outL:List Nat):Nat → Nat → Bool
 | 0,_ => false
 | rem+1,x =>
  if _cS full x (_b _s x) (_b outL x) below _s outL (_g - (x+1)) (x+1) then true
  else _cq full _g below _s outL rem (x+1)
def _cT (full x ltx outx:Nat) (below _s outL incL:List Nat):Nat → Nat → Bool
  | 0,_ => false
  | rem+1,y =>
    if Nat.beq (_b incL y) 6 &&
       Nat.beq outx (_b outL y) &&
       _D below (Nat.land ltx (Nat.xor full (_b _s y))) &&
       _D below (Nat.land (_b _s y) (Nat.xor full ltx)) then true
    else _cT full x ltx outx below _s outL incL rem (y+1)
def _bC (full n:Nat) (below _s outL incL:List Nat):Nat → Nat → Bool
  | 0,_ => false
  | rem+1,x =>
    if Nat.beq (_b incL x) 6 &&
       _cT full x (_b _s x) (_b outL x) below _s outL incL (n - (x+1)) (x+1) then true
    else _bC full n below _s outL incL rem (x+1)
def _bq (sm:Nat):Nat → List Nat → Bool
 | _,[] => true
 | w,ltw :: rest =>
  (if Nat.beq (Nat.land (Nat.shiftRight sm w) 1) 1 then true else Nat.beq (Nat.land ltw sm) sm) &&
  _bq sm (w+1) rest
def _bQ (n:Nat) (_s:List Nat):Nat → Nat → Bool
 | 0,_ => false
 | rem+1,sm =>
  if Nat.ble (_w sm+1) n && _bq sm 0 _s then true
  else _bQ n _s rem (sm+1)
def _cj (t:Nat):Nat → Nat → List Nat
 | 0,_ => []
 | rem+1,i =>
  if Nat.beq (Nat.land (Nat.shiftRight t i) 1) 1 then i :: _cj t rem (i+1)
  else _cj t rem (i+1)
def _ht (k:Nat) (_s outL:List Nat):List Nat → Bool
 | [] => false
 | c :: cs =>
  Nat.beq (Nat.land (Nat.shiftRight (_b _s c) k) 1) 1 ||
  Nat.beq (Nat.land (Nat.shiftRight (_b outL c) k) 1) 1 ||
  _ht k _s outL cs
def _dn (a k:Nat) (arr:List Nat):List Nat → Bool
 | [] => false
 | b :: bs =>
  (!Nat.beq b a && Nat.beq (Nat.land (Nat.shiftRight (_b arr b) k) 1) 0) ||
  _dn a k arr bs
def _b8 (k:Nat) (_s outL arr tEls:List Nat):List Nat → Bool
  | [] => false
  | a :: as_ =>
    (Nat.beq (Nat.land (Nat.shiftRight (_b _s a) k) 1) 0 &&
     Nat.beq (Nat.land (Nat.shiftRight (_b outL a) k) 1) 0 &&
     _dn a k arr tEls) ||
    _b8 k _s outL arr tEls as_
def _bs (t:Nat) (_s outL arr tEls:List Nat):Nat → Nat → Bool
  | 0,_ => false
  | rem+1,k =>
    if Nat.beq (Nat.land (Nat.shiftRight t k) 1) 0 &&
       _ht k _s outL tEls &&
       _b8 k _s outL arr tEls tEls then true
    else _bs t _s outL arr tEls rem (k+1)
def _cx (n _g _n:Nat) (_s outL:List Nat):List Nat → Bool
 | [] => false
 | t :: ts =>
  if !Nat.beq (Nat.land t _n) t then _cx n _g _n _s outL ts
  else
   let tEls := _cj t _g 0
   let hasLt := _bs t _s outL _s tEls n 0
   let hasGt := _bs t _s outL outL tEls n 0
   if !(hasLt && hasGt) then true
   else _cx n _g _n _s outL ts
def _ap (leafKind rB s0 s1 s2:Nat) (below outL incL trs:List Nat) :
    Option (List (List Nat)) :=
  if (Nat.beq leafKind 3 || Nat.beq leafKind 4 || Nat.beq leafKind 5) &&
     !_ec leafKind (_b incL 0) (_b incL 1) then none
  else
    let n := below.length
    let _g := if Nat.beq rB 0 then s0 else if Nat.beq rB 1 then s0 + s1 else s0 + s1 + s2
    let full := (Nat.shiftLeft 1 n) - 1
    let _n := (Nat.shiftLeft 1 _g) - 1
    let _s := _a1 0 below
    if _cq full _g below _s outL _g 0 then none
    else if _bC full n below _s outL incL n 0 then none
    else if _bQ n _s _n 1 then none
    else if _cx n _g _n _s outL trs then none
    else
      let req0 := _az rB s0 s1 s2 _g below
      let fullReq := _af false full _g below _s outL incL _g 0 req0
      let gps := _aV _g _g fullReq 0
      if gps.isEmpty then none else some gps
def _aB (_A:Nat):Nat → List Nat → Option Nat
 | _,[] => none
 | v,rv :: rvs =>
  if Nat.beq (Nat.land (Nat.shiftRight _A v) 1) 0 && Nat.beq (Nat.land _A rv) rv then
   some v
  else _aB _A (v+1) rvs
def _dB:Nat → Nat → List Nat → Bool
 | 0,_,_ => true
 | rem+1,_A,req =>
  match _aB _A 0 req with
  | none => false
  | some v => _dB rem (Nat.lor _A (Nat.shiftLeft 1 v)) req
def _dP (leafKind rB ndepth s0 s1 s2:Nat) (nb no ni:List Nat):Bool :=
 if Nat.beq leafKind 3 && (Nat.ble 4 (_b ni 0) || Nat.ble 4 (_b ni 1)) then true
 else if Nat.beq leafKind 4 && (Nat.ble 5 (_b ni 0) || Nat.ble 5 (_b ni 1)) then true
 else
  let n := nb.length
  let full := (Nat.shiftLeft 1 n) - 1
  let _s := _a1 0 nb
  if _bC full n nb _s no ni n 0 then true
  else if Nat.ble rB ndepth then
   let _g := if Nat.beq rB 0 then s0 else if Nat.beq rB 1 then s0 + s1 else s0 + s1 + s2
   let req0 := _az rB s0 s1 s2 _g nb
   let fullReqM := _af true full _g nb _s no ni _g 0 req0
   !_dB _g 0 fullReqM
  else false
structure _gQ where
 mask:Nat
 isBCol:Bool
 w:Nat
 preds:List (Nat × Nat × Nat)
def _c3 (target:Nat):Nat → List (Nat × Nat) → (Nat × Nat)
 | _,[] => (0,0)
 | off,(m,w) :: rest =>
  if Nat.beq m target then (off,w) else _c3 target (off+1) rest
def _dC (D:Nat) (wHist:List (Nat × Nat)) :
  Nat → List Nat → Nat → List (Nat × Nat × Nat) → (Nat × List (Nat × Nat × Nat))
 | _,[],wA,acc => (wA,acc)
 | z,outZ :: os,wA,acc =>
  let zBit := Nat.shiftLeft 1 z
  if !Nat.beq (Nat.land D zBit) 0 && Nat.beq (Nat.land D outZ) 0 then
   let pd := Nat.xor D zBit
   let (off, wz) := _c3 pd 0 wHist
   _dC D wHist (z+1) os (wA+wz) ((off,z,wz) :: acc)
  else
   _dC D wHist (z+1) os wA acc
def _by (_n:Nat) (outL:List Nat) :
  List Nat → List (Nat × Nat) → List _gQ → List _gQ
 | [],_,acc => acc.reverse
 | D :: ds,wHist,acc =>
  let (wD, preds) := _dC D wHist 0 outL 0 []
  let isBC := Nat.beq (Nat.land D _n) _n
  _by _n outL ds ((D,wD) :: wHist)
   ({ mask:=D,isBCol:=isBC,w:=wD,preds:=preds } :: acc)
def _ac (D z:Nat):List (Nat × Nat × Nat) → Nat → Nat
 | [],acc => acc
 | (u,vBit,w3) :: ps,acc =>
  let acc' := if Nat.beq u z && Nat.beq (Nat.land D vBit) 0 then acc + w3 else acc
  _ac D z ps acc'
def _aD (D:Nat) (prs:List (Nat × Nat × Nat)) (phiHist:List Nat) :
  List (Nat × Nat × Nat) → Nat → Nat
 | [],pA => pA
 | (off,z,wz) :: ps,pA =>
  let phz := _b phiHist off
  let ew := _ac D z prs 0
  _aD D prs phiHist ps (pA+phz+wz * ew)
def _cJ (mode:Nat) (prs:List (Nat × Nat × Nat)) :
  List _gQ → List Nat → Bool
 | [],_ => true
 | pd :: rest,phiHist =>
  let pD := _aD pd.mask prs phiHist pd.preds 0
  let ok :=
   if !pd.isBCol then true
   else if Nat.beq mode 0 then Nat.ble pD (2 * pd.w)
   else if Nat.beq mode 1 then Nat.ble pd.w pD
   else Nat.ble pd.w pD && Nat.ble pD (2 * pd.w)
  ok && _cJ mode prs rest (pD :: phiHist)
def _fh (twoW:Nat) (prs:List (Nat × Nat × Nat)) :
  List _gQ → List Nat → Bool
 | [],_ => true
 | pd :: rest,phiHist =>
  let pD := _aD pd.mask prs phiHist pd.preds 0
  let ok := if !pd.isBCol then true else Nat.ble pD (twoW * pd.w)
  ok && _fh twoW prs rest (pD :: phiHist)
def _p (_dr:List _gQ) (x y mode:Nat):Bool :=
 _cJ mode [(x,Nat.shiftLeft 1 y,3)] _dr [0]
def _aP:Nat → Nat → List Nat → (List Nat × Nat)
 | 0,s,acc => (acc.reverse,s)
 | k+1,s,acc => _aP k (Nat.shiftRight s 16) (Nat.land s 65535 :: acc)
def _V (_g n:Nat) (below:List Nat) (_dr:List _gQ) :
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
    else if !_p _dr x y dir then none
    else match _V _g n below _dr ws with
      | none => none
      | some rest => some ((if Nat.beq dir 1 then (x,y) else (y,x)) :: rest)
def _iM (v:Nat):List Nat → Bool
 | [] => false
 | x :: xs => if Nat.beq x v then true else _iM v xs
def _v (u v:Nat):List Nat → Bool
 | [] => false
 | x :: xs =>
  if Nat.beq x u then _iM v xs
  else if Nat.beq x v then false
  else _v u v xs
def _cG (u v:Nat):List (Nat × Nat) → Bool
 | [] => false
 | (a,b) :: rest => if Nat.beq u a && Nat.beq v b then true else _cG u v rest
def _M (perm:List Nat) (below:List Nat) (_K:List (Nat × Nat)) :
  List Nat → Nat → List (Nat × Nat × Nat) → Option (Nat × List (Nat × Nat × Nat))
 | [],sumW,acc => if Nat.ble 1 sumW then some (sumW,acc) else none
 | [_],_,_ => none
 | _hg :: w :: rest,sumW,acc =>
  let u := Nat.land _hg 15
  let v := Nat.land (Nat.shiftRight _hg 4) 15
  let _cY := _v u v perm &&
   Nat.beq (Nat.land (Nat.shiftRight (_b below v) u) 1) 0
  if !(_cY || _cG u v _K) || Nat.beq w 0 then none
  else _M perm below _K rest (sumW+w) ((u,Nat.shiftLeft 1 v,3 * w) :: acc)
def _aA (below:List Nat) (_dr:List _gQ)
  (_K:List (Nat × Nat)):List (List Nat) → Nat → Bool
 | [],_ => true
 | perm :: _ii,s =>
  let kW := Nat.land s 65535
  let s := Nat.shiftRight s 16
  let (_ef, s') := _aP (2 * kW) s []
  match _M perm below _K _ef 0 [] with
  | none => false
  | some (sumW,prs) =>
   _fh (2 * sumW) prs _dr [0] &&
   _aA below _dr _K _ii s'
def _aH (rB s0 s1 s2:Nat) (below outL incL pds tds:List Nat)
    (gps:List (List Nat)) (c:Nat):Option Bool :=
  if Nat.beq c 0 then some false
  else
    let n := below.length
    let _g := if Nat.beq rB 0 then s0 else if Nat.beq rB 1 then s0 + s1 else s0 + s1 + s2
    let _n := (Nat.shiftLeft 1 _g) - 1
    let full := (Nat.shiftLeft 1 n) - 1
    let dlist := match _ai (0 :: (below ++ pds ++ tds)) with
      | _ :: ds => ds
      | [] => []
    let _dr := _by _n outL dlist [(0, 1)] []
    let tag := Nat.land c 15
    if Nat.beq tag 1 then
      let x := Nat.land (Nat.shiftRight c 4) 15
      let y := Nat.land (Nat.shiftRight c 8) 15
      if !(Nat.ble (x+1) _g && Nat.ble _g y && Nat.ble (y+1) n) then none
      else if Nat.beq (Nat.land (Nat.shiftRight (_b below y) x) 1) 1 ||
              Nat.beq (Nat.land (Nat.shiftRight (_b below x) y) 1) 1 then none
      else if _p _dr x y 2 then some true else none
    else if Nat.beq tag 2 then
      let x := Nat.land (Nat.shiftRight c 4) 15
      let y := Nat.land (Nat.shiftRight c 8) 15
      let dir := Nat.land (Nat.shiftRight c 12) 15
      if !(Nat.ble (x+1) _g && Nat.ble _g y && Nat.ble (y+1) n) then none
      else if Nat.beq (Nat.land (Nat.shiftRight (_b below y) x) 1) 1 ||
              Nat.beq (Nat.land (Nat.shiftRight (_b below x) y) 1) 1 then none
      else if !(Nat.beq dir 0 || Nat.beq dir 1) then none
      else if !_p _dr x y dir then none
      else
        let (u, v) := if Nat.beq dir 1 then (x, y) else (y, x)
        let _ik := Nat.xor (_b below u) (Nat.shiftLeft 1 u)
        let _il := Nat.xor (_b below v) (Nat.shiftLeft 1 v)
        let dm := Nat.land _il (Nat.xor full _ik)
        let dp := Nat.land (_b outL u) (Nat.xor full (_b outL v))
        let slack := if Nat.ble (v + 1) _g then 0 else 6 - _b incL v
        let _jQ := Nat.ble (_w dm + _w dp + slack) 1 ||
                      (Nat.beq slack 0 && Nat.beq dm 0 && _D below dp)
        if _jQ then some true else none
    else if Nat.beq tag 3 then
      let s := Nat.shiftRight c 16
      let kF := Nat.land s 65535
      let s := Nat.shiftRight s 16
      let (_hh, s') := _aP kF s []
      match _V _g n below _dr _hh with
      | none => none
      | some _K =>
        if _aA below _dr _K gps s' then some true else none
    else none
def _a3 (im:Nat):List Nat → Option (List Nat)
  | [] => some []
  | c :: cs =>
    let c' := c + Nat.land im 1
    if Nat.ble 7 c' then none
    else match _a3 (Nat.shiftRight im 1) cs with
      | none => none
      | some rs => some (c' :: rs)
def _c4 (full:Nat):List Nat → List Nat → Option (List Nat)
 | [],il => some il
 | m :: ms,il =>
  match _a3 (Nat.xor full m) il with
  | none => none
  | some il' => _c4 full ms il'
def _cr (full addSz:Nat):List Nat → List Nat
 | [] => []
 | m :: ms => (_w (Nat.xor full m)+addSz) :: _cr full addSz ms
def _bu (m bit:Nat):List Nat → List Nat
 | [] => []
 | o :: os =>
  let o' := if Nat.beq (Nat.land m 1) 1 then Nat.lor o bit else o
  o' :: _bu (Nat.shiftRight m 1) bit os
def _aG (pa bit mv im:Nat):List Nat → List Nat → (List Nat × List Nat)
 | [],_ => ([],[])
 | _,[] => ([],[])
 | rp :: rps,pd :: pds =>
  let (_hd, _he) := _aG pa bit mv im rps pds
  if Nat.beq (Nat.land rp pa) pa && Nat.ble rp (2 * pa) && Nat.beq (Nat.land im rp) rp then
   (Nat.lor rp bit :: _hd,Nat.lor pd mv :: _he)
  else (_hd,_he)
def _J (bit mv im:Nat) :
  Nat → List Nat → List Nat → List Nat → List Nat → List Nat →
  (List Nat × List Nat × List Nat × List Nat)
 | _,[],rps,pds,trs,tds => (rps,pds,trs,tds)
 | a,ba :: bs,rps,pds,trs,tds =>
  if Nat.beq (Nat.land (Nat.shiftRight im a) 1) 0 then
   _J bit mv im (a+1) bs rps pds trs tds
  else
   let pa := Nat.shiftLeft 1 a
   let (_ki, _jy) := _aG pa bit mv im rps pds
   _J bit mv im (a+1) bs
    (Nat.lor pa bit :: rps) (Nat.lor ba mv :: pds) (_ki ++ trs) (_jy ++ tds)
def _W (n full:Nat) :
  Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Nat →
  (List Nat × List Nat × List Nat × List Nat × List Nat × List Nat)
 | _,[],nb,no,rps,pds,trs,tds => (nb,no,rps,pds,trs,tds)
 | r,m :: ms,nb,no,rps,pds,trs,tds =>
  let vid := n + r
  let bit := Nat.shiftLeft 1 vid
  let mv := Nat.lor m bit
  let im := Nat.lor (Nat.xor full m) (Nat.shiftLeft ((Nat.shiftLeft 1 r) - 1) n)
  let (rps', pds', trs', tds') := _J bit mv im 0 nb rps pds trs tds
  let no' := _bu m bit (no.take n) ++ (no.drop n) ++ [0]
  let nb' := nb ++ [mv]
  _W n full (r+1) ms nb' no' rps' pds' trs' tds'
def _u (rem:Nat):List Nat → Bool
 | [] => false
 | rp :: rps => if Nat.beq (Nat.land rem rp) rp then true else _u rem rps
def _do (m:Nat):List Nat → Bool
 | [] => true
 | t :: ts => if Nat.beq (Nat.land m t) 0 then false else _do m ts
def _ak (full _L prevM brM:Nat) (trs:List Nat):List Nat → List Nat → List Nat
  | [],acc => acc
  | m :: ms,acc =>
    if !Nat.beq (Nat.land m prevM) 0 &&
       Nat.beq (Nat.land m _L) _L &&
       (Nat.beq brM 0 || !Nat.beq (Nat.land m brM) brM) &&
       Nat.ble (_w (Nat.xor full m)) 6 &&
       _do m trs then
      _ak full _L prevM brM trs ms (m :: acc)
    else _ak full _L prevM brM trs ms acc
def _O (full cap:Nat):List Nat → List Nat
 | [] => []
 | m :: ms =>
  if Nat.ble (_w (Nat.xor full m)) cap then m :: _O full cap ms
  else _O full cap ms
def _gz:List Nat → List (List Nat)
 | [] => []
 | a :: as_ => [a] :: _gz as_
def _dQ (a:Nat):List Nat → List (List Nat)
 | [] => []
 | b :: bs => [a,b] :: _dQ a bs
def _bJ:List Nat → List (List Nat)
 | [] => []
 | a :: as_ => _dQ a (a :: as_) ++ _bJ as_
def _c5 (full a b:Nat):List Nat → List (List Nat)
 | [] => []
 | c :: cs =>
  if Nat.beq (Nat.lor (Nat.lor a b) c) full then [a,b,c] :: _c5 full a b cs
  else _c5 full a b cs
def _bf (full a:Nat):List Nat → List (List Nat)
 | [] => []
 | b :: bs => _c5 full a b (b :: bs) ++ _bf full a bs
def _bn (full:Nat):List Nat → List (List Nat)
 | [] => []
 | a :: as_ => _bf full a (a :: as_) ++ _bn full as_
def _bY (full:Nat) (_hf _gU _hX:List Nat):List (List Nat) :=
 _gz _hf ++ _bJ _gU ++ _bn full _hX
def _y:Nat → List Nat → Nat → Nat
 | _,[],acc => acc
 | i,c :: cs,acc =>
  let acc' := if Nat.beq c 6 then Nat.lor acc (Nat.shiftLeft 1 i) else acc
  _y (i+1) cs acc'
structure _T where
 leafKind:Nat
 rB:Nat
 s0:Nat
 hasPrev:Bool
 prevSurvsBST:BST
 prevPrefsBSTs:List BST
structure _R where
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
def _b2:List Nat → List Nat → Bool
 | [],[] => true
 | x :: xs,y :: ys => Nat.beq x y && _b2 xs ys
 | _,_ => false
def _cs:List (List Nat) → List (List Nat) → Bool
 | [],[] => true
 | x :: xs,y :: ys => _b2 x y && _cs xs ys
 | _,_ => false
def _jd (a b:_R):Bool :=
 Nat.beq a.depth b.depth && Nat.beq a.s1 b.s1 && Nat.beq a.s2 b.s2 && Nat.beq a.prevM b.prevM &&
 _b2 a.below b.below && _b2 a.outL b.outL && _b2 a.incL b.incL &&
 _b2 a.rps b.rps && _b2 a.pds b.pds && _b2 a.trs b.trs && _b2 a.tds b.tds
def _hI:List (_R × List (List Nat)) → List (_R × List (List Nat)) → Bool
 | [],[] => true
 | (s1,c1) :: r1,(s2,c2) :: r2 => _jd s1 s2 && _cs c1 c2 && _hI r1 r2
 | _,_ => false
def _am (cfg:_T) (st:_R):List (List Nat) :=
 let n := st.below.length
 let full := (Nat.shiftLeft 1 n) - 1
 let _a8 := if Nat.beq cfg.rB 0 then cfg.s0 else if Nat.beq cfg.rB 1 then cfg.s0 + st.s1 else cfg.s0 + st.s1 + st.s2
 let brM := if Nat.ble (cfg.rB + 1) st.depth then (Nat.shiftLeft 1 _a8) - 1 else 0
 let _L := _y 0 st.incL 0
 let cand0 := _ak full _L st.prevM brM st.trs st.below []
 let cand1 := _ak full _L st.prevM brM st.trs st.pds cand0
 let cand2 := _ak full _L st.prevM brM st.trs st.tds cand1
 let _hf := _ai cand2
 let _gU := _O full 5 _hf
 let _hX := _O full 4 _gU
 _bY full _hf _gU _hX
def _aC (cfg:_T) (depth s1 s2:Nat)
  (below outL incL pds trs tds:List Nat)
  (tape:List Nat) (_hu:List (List Nat)):Option (List Nat × List (List Nat)) :=
 if Nat.ble (depth+1) cfg.rB || Nat.beq depth 0 then some (tape,_hu)
 else
  let _X := if Nat.beq cfg.rB 0 then 0 else if Nat.beq cfg.rB 1 then cfg.s0 else cfg.s0 + s1
  if cfg.hasPrev && !_cw (_aS (_ad _X below)) cfg.prevSurvsBST then
   some (tape,_hu)
  else
   match _ap cfg.leafKind cfg.rB cfg.s0 s1 s2 below outL incL trs with
   | none => some (tape,_hu)
   | some gps =>
    match tape with
    | [] => none
    | c :: _jF =>
     match _aH cfg.rB cfg.s0 s1 s2 below outL incL pds tds gps c with
     | none => none
     | some true => some (_jF,_hu)
     | some false => some (_jF,below :: _hu)
def _q (cfg:_T) :
    Nat → List (_R × List (List Nat)) → List Nat → List (List Nat) →
    Option (List (_R × List (List Nat)) × List Nat × List (List Nat))
  | 0,stack,tape,_bB => some (stack,tape,_bB)
  | _+1,[],tape,_bB => some ([],tape,_bB)
  | steps+1,(_,[]) :: stackRest,tape,_bB =>
    _q cfg steps stackRest tape _bB
  | steps+1,(st,_j :: cRest) :: stackRest,tape,_bB =>
    if !_bI cfg.rB st.depth cfg.leafKind _j then
      _q cfg steps ((st,cRest) :: stackRest) tape _bB
    else
      let n := st.below.length
      let full := (Nat.shiftLeft 1 n) - 1
      let sz := _j.length
      match _c4 full _j st.incL with
      | none => _q cfg steps ((st,cRest) :: stackRest) tape _bB
      | some ni0 =>
        let _i8 :=
          if Nat.beq sz 1 then false
          else if Nat.beq sz 2 then
            _u (Nat.xor full (Nat.lor (_b _j 0) (_b _j 1))) st.rps
          else
            !Nat.beq (Nat.lor (Nat.lor (_b _j 0) (_b _j 1)) (_b _j 2)) full ||
            _u (Nat.xor full (Nat.lor (_b _j 0) (_b _j 1))) st.rps ||
            _u (Nat.xor full (Nat.lor (_b _j 0) (_b _j 2))) st.rps ||
            _u (Nat.xor full (Nat.lor (_b _j 1) (_b _j 2))) st.rps
        if _i8 then
          _q cfg steps ((st,cRest) :: stackRest) tape _bB
        else
          let (nb, no, nrps, npds, ntrs, ntds) :=
            _W n full 0 _j st.below st.outL st.rps st.pds st.trs st.tds
          let ni := ni0 ++ _cr full (sz - 1) _j
          let o0 := _b no 0
          let o1 := _b no 1
          let _jA := if Nat.beq cfg.s0 2 then
            Nat.ble (_w (Nat.xor o0 (Nat.land o0 o1))+(6 - _b ni 1)) 1
          else
            let o2 := _b no 2
            Nat.ble (_w (Nat.xor o0 (Nat.land o0 o1))+(6 - _b ni 1)) 1 ||
            Nat.ble (_w (Nat.xor o0 (Nat.land o0 o2))+(6 - _b ni 2)) 1 ||
            Nat.ble (_w (Nat.xor o1 (Nat.land o1 o2))+(6 - _b ni 2)) 1
          if _jA then
            _q cfg steps ((st,cRest) :: stackRest) tape _bB
          else
            let ndepth := st.depth + 1
            let ns1 := if Nat.beq st.depth 0 then sz else st.s1
            let ns2 := if Nat.beq st.depth 1 then sz else st.s2
            let _X := if Nat.beq cfg.rB 0 then 0 else if Nat.beq cfg.rB 1 then cfg.s0 else cfg.s0 + ns1
            if cfg.hasPrev && Nat.ble cfg.rB ndepth &&
               !_cw (_aS (_ad _X nb)) (_cN cfg.prevPrefsBSTs ndepth) then
              _q cfg steps ((st,cRest) :: stackRest) tape _bB
            else if _dP cfg.leafKind cfg.rB ndepth cfg.s0 ns1 ns2 nb no ni then
              _q cfg steps ((st,cRest) :: stackRest) tape _bB
            else if Nat.ble 17 nb.length || Nat.ble 15 ndepth then none
            else
              match _aC cfg ndepth ns1 ns2 nb no ni npds ntrs ntds tape _bB with
              | none => none
              | some (t1,sv1) =>
                let _j8 : _R := {
                  depth:=ndepth,s1:=ns1,s2:=ns2,
                  prevM:=Nat.shiftLeft ((Nat.shiftLeft 1 sz) - 1) n,
                  below:=nb,outL:=no,incL:=ni,
                  rps:=nrps,pds:=npds,trs:=ntrs,tds:=ntds
                }
                let _jG := _am cfg _j8
                _q cfg steps ((_j8,_jG) :: (st,cRest) :: stackRest) t1 sv1
def _aF (leafKind rB:Nat) (hasPrev:Bool) (prevSurvsBST:BST) (prevPrefsBSTs:List BST):_T :=
 {leafKind:=leafKind,rB:=rB,s0:=if Nat.beq leafKind 0 then 3 else 2,
  hasPrev:=hasPrev,prevSurvsBST:=prevSurvsBST,prevPrefsBSTs:=prevPrefsBSTs }
def _bG (cfg:_T):List (_R × List (List Nat)) :=
 let rootSt : _R :=
  if Nat.beq cfg.leafKind 0 then
   {depth:=0,s1:=0,s2:=0,prevM:=7,
    below:=[1,2,4],outL:=[0,0,0],incL:=[2,2,2],
    rps:=[3,5,6],pds:=[3,5,6],trs:=[7],tds:=[7] }
  else
   {depth:=0,s1:=0,s2:=0,prevM:=3,
    below:=[1,2],outL:=[0,0],incL:=[1,1],
    rps:=[3],pds:=[3],trs:=[],tds:=[] }
 [(rootSt,_am cfg rootSt)]
def _Z (cfg:_T) (steps:Nat)
  (stIn:List (_R × List (List Nat))) (tIn:List Nat) (svIn:List (List Nat))
  (stOut:List (_R × List (List Nat))) (svOut:List (List Nat)):Bool :=
 match _q cfg steps stIn tIn svIn with
 | some (stRes,[],svRes) => _hI stRes stOut && _cs svRes svOut
 | _ => false
end FC
namespace FE
theorem _fi (a b : List Nat) : FC._b2 a b = true ↔ a = b := by
 induction a generalizing b with
 | nil =>
   cases b <;> simp [FC._b2]
 | cons x xs ih =>
   cases b with
   | nil => simp [FC._b2]
   | cons y ys =>
     simp [FC._b2,Bool.and_eq_true,Nat.beq_eq,ih]
theorem _dR (a b : List (List Nat)) : FC._cs a b = true ↔ a = b := by
 induction a generalizing b with
 | nil =>
   cases b <;> simp [FC._cs]
 | cons x xs ih =>
   cases b with
   | nil => simp [FC._cs]
   | cons y ys =>
     simp [FC._cs,Bool.and_eq_true,
      _fi,ih]
theorem _iw (a b : FC._R) : FC._jd a b = true ↔ a = b := by
 cases a
 cases b
 simp [FC._jd,Bool.and_eq_true,Nat.beq_eq,
  _fi,and_assoc]
theorem _iN (a b : List (FC._R × List (List Nat))) : FC._hI a b = true ↔ a = b := by
 induction a generalizing b with
 | nil =>
   cases b <;> simp [FC._hI]
 | cons x xs ih =>
   cases x with
   | mk s c =>
     cases b with
     | nil => simp [FC._hI]
     | cons y ys =>
       cases y with
       | mk t d =>
         simp [FC._hI,Bool.and_eq_true,
          _iw,_dR,ih,and_assoc]
theorem _x (cfg : FC._T) (steps : Nat) (stIn : List (FC._R × List (List Nat))) (tIn : List Nat) (svIn : List (List Nat)) (stOut : List (FC._R × List (List Nat))) (svOut : List (List Nat)) : FC._Z cfg steps stIn tIn svIn stOut svOut = true ↔ FC._q cfg steps stIn tIn svIn = some (stOut, [], svOut) := by
 cases h:FC._q cfg steps stIn tIn svIn with
 | none =>
   simp [FC._Z,h]
 | some result =>
   rcases result with ⟨stack,tape,_bB⟩
   cases tape with
   | nil =>
     simp [FC._Z,h,Bool.and_eq_true,
      _iN,_dR]
   | cons x xs =>
     simp [FC._Z,h]
private theorem _er (mask i : Nat) (below : List Nat) : FC._ag mask i below = PB._ag mask i below := by
 induction below generalizing i with
 | nil => simp [FC._ag,PB._ag]
 | cons b bs ih =>
   simp [FC._ag,PB._ag,ih]
private theorem _fj (a ba:Nat) (rest:List (Nat × Nat)) :
  FC._dm a ba rest =
   rest.all (fun (b,bb) =>
    Nat.beq (Nat.land (Nat.shiftRight bb a) 1) 1 ||
    Nat.beq (Nat.land (Nat.shiftRight ba b) 1) 1) := by
 induction rest with
 | nil => simp [FC._dm]
 | cons p ps ih =>
   cases p with
   | mk b bb =>
     simp [FC._dm,ih]
private theorem _eC (pairs : List (Nat × Nat)) : FC._au pairs = PB._au pairs := by
 induction pairs with
 | nil => simp [FC._au,PB._au]
 | cons p ps ih =>
   cases p with
   | mk a ba =>
     simp [FC._au,PB._au,
      _fj,ih]
theorem _ck (below : List Nat) (mask : Nat) : FC._D below mask = PB._D below mask := by
 simp [FC._D,PB._D,
  _er,_eC]
private theorem _h8 (below : List Nat) (i : Nat) : FC._b below i = PB._b below i := by
 induction below generalizing i with
 | nil => simp [FC._b,PB._b]
 | cons x xs ih =>
   cases i with
   | zero => simp [FC._b,PB._b]
   | succ i => simp [FC._b,PB._b,ih]
private theorem _fS (cnt mask i : Nat) (below : List Nat) : FC._aZ cnt mask i below = PB._aZ cnt mask i below := by
 induction below generalizing i with
 | nil => simp [FC._aZ,PB._aZ]
 | cons b bs ih =>
   simp [FC._aZ,PB._aZ,ih]
private theorem _gA (bv idx : Nat) (keep : List Nat) (acc : Nat) : FC._br bv idx keep acc = PB._br bv idx keep acc := by
 induction keep generalizing idx acc with
 | nil => simp [FC._br,PB._br]
 | cons _jP rest ih =>
   simp [FC._br,PB._br,ih]
private theorem _gd (below keep olds : List Nat) : FC._fg below keep olds = olds.map (fun _kf => PB._br (PB._b below _kf) 0 keep 0) := by
  induction olds with
  | nil => simp [FC._fg]
  | cons _kf rest ih =>
      simp [FC._fg,_h8,_gA,ih]
theorem _hM (_X : Nat) (below : List Nat) : FC._ad _X below = PB._ad _X below := by
 simp [FC._ad,PB._ad,
  _fS,_gd]
private theorem _hN (v : Nat) (xs : List Nat) : FC._iM v xs = xs.any (Nat.beq v) := by
 induction xs with
 | nil => simp [FC._iM]
 | cons x xs ih =>
   by_cases h:x=v
   ·subst x
    simp [FC._iM]
   ·simp [FC._iM,ih,h,Ne.symm h]
theorem _bL (u v : Nat) (l : List Nat) : FC._v u v l = PB._v u v l := by
 induction l with
 | nil => simp [FC._v,PB._v]
 | cons x xs ih =>
   simp [FC._v,PB._v,
    _hN,ih]
private theorem _fT (xs : List Nat) : FC._eq xs = xs.all (fun m => !Nat.beq (Nat.land m 3) 3) := by
  induction xs with
  | nil => simp [FC._eq]
  | cons x xs ih => simp [FC._eq,ih]
private theorem _gY (xs : List Nat) : FC._hs xs = xs.any (fun m => Nat.beq (Nat.land m 3) 3) := by
  induction xs with
  | nil => simp [FC._hs]
  | cons x xs ih => simp [FC._hs,ih]
theorem _ix (rB depth lk : Nat) (_j : List Nat) : FC._bI rB depth lk _j = PB._bI rB depth lk _j := by
 simp [FC._bI,PB._bI,
  _fT,_gY]
theorem _U (l : List Nat) (i : Nat) : FC._b l i = PB._b l i := by
 induction l generalizing i with
 | nil =>
   cases i <;> rfl
 | cons x xs ih =>
   cases i with
   | zero => rfl
   | succ i =>
     simp only [FC._b,PB._b,ih]
theorem _gR (l : List Nat) (i mask : Nat) : FC._a2 l i mask = PB._a2 l i mask := by
 induction l generalizing i with
 | nil =>
   cases i <;> rfl
 | cons x xs ih =>
   cases i with
   | zero => rfl
   | succ i =>
     simp only [FC._a2,PB._a2,ih]
theorem _iy (mask rem v : Nat) (below : List Nat) : FC._dh mask rem v below = (PB._m rem v).map (fun i => Nat.xor (Nat.land (PB._b below i) mask) (Nat.shiftLeft 1 i)) := by
  induction rem generalizing v with
  | zero => rfl
  | succ rem ih =>
      simp [FC._dh,PB._m,
        _U,ih]
theorem _fz (below:List Nat) (rem v:Nat)
  (acc:List Nat) :
  FC._ae below rem v acc =
   (PB._m rem v).foldl
    (fun acc i =>
     let mv := Nat.xor (PB._b below i) (Nat.shiftLeft 1 i)
     let mv1 := Nat.xor (PB._b below (i - 1))
      (Nat.shiftLeft 1 (i - 1))
     if Nat.beq mv mv1 then
      PB._a2 acc i (Nat.shiftLeft 1 (i - 1))
     else acc) acc := by
 induction rem generalizing v acc with
 | zero => rfl
 | succ rem ih =>
   simp [FC._ae,PB._m,
    _U,_gR,ih]
theorem _ge (rB s0 s1 s2 _g : Nat) (below : List Nat) : FC._az rB s0 s1 s2 _g below = PB._az rB s0 s1 s2 _g below := by
 simp only [FC._az,PB._az,
  _iy,_fz,_gR]
theorem _h9 (v : Nat) (ps : List (List Nat)) : FC._gy v ps = ps.map (fun p => v :: p) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      simp [FC._gy,ih]
theorem _gZ (b:Nat) (req:List Nat) (_A:Nat)
  (recFn:Nat → List (List Nat)) (rem v:Nat) :
  FC._ed b req _A recFn rem v =
   (PB._m rem v).flatMap
    (fun i =>
     let rv := PB._b req i
     if Nat.beq (Nat.land (Nat.shiftRight _A i) 1) 0 &&
       Nat.beq (Nat.land _A rv) rv then
      (recFn (Nat.lor _A (Nat.shiftLeft 1 i))).map (fun p => i :: p)
     else []) := by
 induction rem generalizing v with
 | zero => rfl
 | succ rem ih =>
   simp only [FC._ed,PB._m,
    List.flatMap_cons,_U,_h9,ih]
   split <;> simp
theorem _iz (fuel b : Nat) (req : List Nat) (_A : Nat) : FC._aV fuel b req _A = PB._aV fuel b req _A := by
 induction fuel generalizing _A with
 | zero => rfl
 | succ fuel ih =>
   simp only [FC._aV,PB._aV,
    _gZ,ih]
theorem _ia (im : Nat) (il : List Nat) : FC._a3 im il = PB._a3 im il := by
 induction il generalizing im with
 | nil => rfl
 | cons c cs ih =>
   simp only [FC._a3,PB._a3,ih]
theorem _hv (full:Nat) (_j:List Nat) :
  _j.foldl (fun acc m =>
   match acc with
   | none => none
   | some l => PB._a3 (Nat.xor full m) l) none = none := by
 induction _j with
 | nil => rfl
 | cons m ms ih =>
   simpa using ih
theorem _hO (full:Nat) (_j il:List Nat) :
  FC._c4 full _j il =
   _j.foldl (fun acc m =>
    match acc with
    | none => none
    | some l => PB._a3 (Nat.xor full m) l) (some il) := by
 induction _j generalizing il with
 | nil => rfl
 | cons m ms ih =>
   simp only [FC._c4,List.foldl_cons,
    _ia]
   cases h:PB._a3 (Nat.xor full m) il with
   | none =>
     simp only [h]
     exact (_hv full ms).symm
   | some l =>
     simp only [h]
     exact ih l
theorem _aL (m : Nat) : FC._w m = PB._w m := by
 rfl
theorem _g0 (full addSz : Nat) (_j : List Nat) : FC._cr full addSz _j = _j.map (fun m => PB._w (Nat.xor full m) + addSz) := by
  induction _j with
  | nil => rfl
  | cons m ms ih =>
      simp [FC._cr,_aL,ih]
theorem _hw (x : Nat) (l : List Nat) : FC._a7 x l = PB._a7 x l := by
 induction l with
 | nil => rfl
 | cons y ys ih =>
   simp [FC._a7,PB._a7,ih]
theorem _dS (l : List Nat) : FC._ai l = PB._ai l := by
 induction l with
 | nil => rfl
 | cons x xs ih =>
   simp [FC._ai,PB._ai,
    _hw,ih]
theorem _ib (x : Nat) (l : List Nat) : x ∈ FC._ai l ↔ x ∈ l := by
 rw [_dS]
 exact PB._fQ x l
theorem _fk (l : List Nat) : (FC._ai l).Pairwise (· < ·) := by
 rw [_dS]
 exact PB._b9 l
private def _c6 (full _L prevM brM:Nat) (trs:List Nat) (m:Nat):Bool :=
 !Nat.beq (Nat.land m prevM) 0 &&
 Nat.beq (Nat.land m _L) _L &&
 (Nat.beq brM 0 || !Nat.beq (Nat.land m brM) brM) &&
 Nat.ble (FC._w (Nat.xor full m)) 6 &&
 FC._do m trs
private theorem _ci (x y : Nat) (h : x ≠ y) : Nat.beq x y = false := by
 cases he:Nat.beq x y with
 | false => rfl
 | true => exact False.elim (h (Nat.eq_of_beq_eq_true he))
private theorem _bH (x y : Nat) (h : ¬ x ≤ y) : Nat.ble x y = false := by
 cases hb:Nat.ble x y with
 | false => rfl
 | true =>
   have hle : x ≤ y := by simpa using hb
   exact False.elim (h hle)
private theorem _g1 (m : Nat) (trs : List Nat) (h : ∀ t ∈ trs, Nat.land m t ≠ 0) : FC._do m trs = true := by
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
    _ci _ _ ht
   simpa only [FC._do,hb,Bool.false_eq_true,
    if_false] using ih hs
private theorem _je (full _L prevM brM : Nat) (trs : List Nat) (m : Nat) (_eN : Nat.land m prevM ≠ 0) (hforced : Nat.land m _L = _L) (hbr : brM = 0 ∨ Nat.land m brM ≠ brM) (hpop : FC._w (Nat.xor full m) ≤ 6) (htrs : ∀ t ∈ trs, Nat.land m t ≠ 0) : _c6 full _L prevM brM trs m = true := by
 have hh:=_g1 m trs htrs
 have hp:Nat.beq (Nat.land m prevM) 0=false :=
  _ci _ _ _eN
 have hf : Nat.beq (Nat.land m _L) _L = true := by
  rw [hforced]
  exact Nat.beq_refl _
 have hl : Nat.ble (FC._w (Nat.xor full m)) 6 = true := by
  simpa using hpop
 have hb : (Nat.beq brM 0 || !Nat.beq (Nat.land m brM) brM) = true := by
  rcases hbr with hz | hn
  ·subst brM
   rfl
  ·rw [_ci _ _ hn]
   cases Nat.beq brM 0 <;> rfl
 simp only [_c6,hp,hf,hb,hl,hh,Bool.not_false,
  Bool.true_and,Bool.and_true]
private theorem _bM (full _L prevM brM : Nat) (trs xs acc : List Nat) (a : Nat) (ha : a ∈ acc) : a ∈ FC._ak full _L prevM brM trs xs acc := by
 induction xs generalizing acc with
 | nil =>
   simpa [FC._ak] using ha
 | cons x xs ih =>
   change a ∈
    (if _c6 full _L prevM brM trs x then
     FC._ak full _L prevM brM trs xs (x :: acc)
    else
     FC._ak full _L prevM brM trs xs acc)
   split
   ·apply ih
    exact List.mem_cons_of_mem x ha
   ·exact ih acc ha
private theorem _cK (full _L prevM brM : Nat) (trs xs : List Nat) (a : Nat) (hgood : _c6 full _L prevM brM trs a = true) (ha : a ∈ xs) (acc : List Nat) : a ∈ FC._ak full _L prevM brM trs xs acc := by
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
     (if _c6 full _L prevM brM trs a then
      FC._ak full _L prevM brM trs xs (a :: acc)
     else
      FC._ak full _L prevM brM trs xs acc)
    have hm :
      a ∈ FC._ak full _L prevM brM trs xs (a :: acc) :=
     _bM full _L prevM brM trs xs (a :: acc) a (by simp)
    simpa only [hgood,if_true] using hm
   ·change a ∈
     (if _c6 full _L prevM brM trs x then
      FC._ak full _L prevM brM trs xs (x :: acc)
     else
      FC._ak full _L prevM brM trs xs acc)
    split
    ·exact ih ht (x :: acc)
    ·exact ih ht acc
private theorem _eD (full _L prevM brM : Nat) (trs below pds tds : List Nat) (a : Nat) (ha : a ∈ below ++ pds ++ tds) (hgood : _c6 full _L prevM brM trs a = true) : a ∈ FC._ak full _L prevM brM trs tds (FC._ak full _L prevM brM trs pds (FC._ak full _L prevM brM trs below [])) := by
 have hs : a ∈ below ∨ a ∈ pds ∨ a ∈ tds := by
  simpa only [List.mem_append,or_assoc] using ha
 rcases hs with hb | hp | ht
 ·apply _bM
  apply _bM
  exact _cK full _L prevM brM trs below a hgood hb []
 ·apply _bM
  exact _cK full _L prevM brM trs pds a hgood hp _
 ·exact _cK full _L prevM brM trs tds a hgood ht _
private theorem _an (full cap : Nat) (xs : List Nat) (a : Nat) (ha : a ∈ xs) (hp : FC._w (Nat.xor full a) ≤ cap) : a ∈ FC._O full cap xs := by
 revert ha
 induction xs with
 | nil =>
   intro ha
   simp at ha
 | cons x xs ih =>
   intro ha
   by_cases hx:FC._w (Nat.xor full x) ≤ cap
   ·have hb : Nat.ble (FC._w (Nat.xor full x)) cap = true := by
     simpa using hx
    have hf:FC._O full cap (x :: xs) =
      x :: FC._O full cap xs := by
     simp only [FC._O,hb,if_true]
    rw [hf]
    rcases List.mem_cons.mp ha with he | ht
    ·exact List.mem_cons.mpr (Or.inl he)
    ·exact List.mem_cons_of_mem x (ih ht)
   ·have hb:Nat.ble (FC._w (Nat.xor full x)) cap=false :=
     _bH _ _ hx
    have hf:FC._O full cap (x :: xs) =
      FC._O full cap xs := by
     simp only [FC._O,hb,Bool.false_eq_true,if_false]
    rw [hf]
    rcases List.mem_cons.mp ha with he | ht
    ·subst x
     exact False.elim (hx hp)
    ·exact ih ht
private theorem _fU (full cap : Nat) (xs : List Nat) (a : Nat) (ha : a ∈ FC._O full cap xs) : a ∈ xs := by
 revert ha
 induction xs with
 | nil =>
   intro ha
   simp [FC._O] at ha
 | cons x xs ih =>
   intro ha
   by_cases hx:FC._w (Nat.xor full x) ≤ cap
   ·have hb : Nat.ble (FC._w (Nat.xor full x)) cap = true := by
     simpa using hx
    have hf:FC._O full cap (x :: xs) =
      x :: FC._O full cap xs := by
     simp only [FC._O,hb,if_true]
    rw [hf] at ha
    rcases List.mem_cons.mp ha with he | ht
    ·exact List.mem_cons.mpr (Or.inl he)
    ·exact List.mem_cons_of_mem x (ih ht)
   ·have hb:Nat.ble (FC._w (Nat.xor full x)) cap=false :=
     _bH _ _ hx
    have hf:FC._O full cap (x :: xs) =
      FC._O full cap xs := by
     simp only [FC._O,hb,Bool.false_eq_true,if_false]
    rw [hf] at ha
    exact List.mem_cons_of_mem x (ih ha)
private theorem _c7 (full cap : Nat) (xs : List Nat) (hs : xs.Pairwise (· < ·)) : (FC._O full cap xs).Pairwise (· < ·) := by
 revert hs
 induction xs with
 | nil =>
   intro hs
   simp [FC._O]
 | cons x xs ih =>
   intro hs
   have hc:=List.pairwise_cons.mp hs
   by_cases hx:FC._w (Nat.xor full x) ≤ cap
   ·have hb : Nat.ble (FC._w (Nat.xor full x)) cap = true := by
     simpa using hx
    have hf:FC._O full cap (x :: xs) =
      x :: FC._O full cap xs := by
     simp only [FC._O,hb,if_true]
    rw [hf]
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih hc.2⟩
    intro y hy
    exact hc.1 y (_fU full cap xs y hy)
   ·have hb:Nat.ble (FC._w (Nat.xor full x)) cap=false :=
     _bH _ _ hx
    have hf:FC._O full cap (x :: xs) =
      FC._O full cap xs := by
     simp only [FC._O,hb,Bool.false_eq_true,if_false]
    rw [hf]
    exact ih hc.2
private theorem _gB (xs : List Nat) (a : Nat) (ha : a ∈ xs) : [a] ∈ FC._gz xs := by
 revert ha
 induction xs with
 | nil =>
   intro ha
   simp at ha
 | cons x xs ih =>
   intro ha
   rcases List.mem_cons.mp ha with he | ht
   ·subst a
    simp [FC._gz]
   ·exact List.mem_cons_of_mem _ (ih ht)
private theorem _fV (a b : Nat) (xs : List Nat) (hb : b ∈ xs) : [a, b] ∈ FC._dQ a xs := by
 revert hb
 induction xs with
 | nil =>
   intro hb
   simp at hb
 | cons x xs ih =>
   intro hb
   rcases List.mem_cons.mp hb with he | ht
   ·subst b
    simp [FC._dQ]
   ·exact List.mem_cons_of_mem _ (ih ht)
private theorem _bX (x a b : Nat) (xs : List Nat) (hs : (x :: xs).Pairwise (· < ·)) (ha : a ∈ xs) (hb : b ∈ x :: xs) (hab : a ≤ b) : b ∈ xs := by
 rcases List.mem_cons.mp hb with he | ht
 ·subst b
  have hlt:=(List.pairwise_cons.mp hs).1 a ha
  omega
 ·exact ht
private theorem _g2 (xs : List Nat) (a b : Nat) (hs : xs.Pairwise (· < ·)) (ha : a ∈ xs) (hb : b ∈ xs) (hab : a ≤ b) : [a, b] ∈ FC._bJ xs := by
 revert hs ha hb
 induction xs with
 | nil =>
   intro hs ha hb
   simp at ha
 | cons x xs ih =>
   intro hs ha hb
   change [a,b] ∈
    FC._dQ x (x :: xs) ++ FC._bJ xs
   by_cases he:a=x
   ·subst a
    exact List.mem_append.mpr (Or.inl (_fV x b (x :: xs) hb))
   ·have hat:a ∈ xs:=(List.mem_cons.mp ha).resolve_left he
    have hbt:b ∈ xs:=_bX x a b xs hs hat hb hab
    exact List.mem_append.mpr
     (Or.inr (ih (List.pairwise_cons.mp hs).2 hat hbt))
private theorem _gC (full a b c : Nat) (xs : List Nat) (hc : c ∈ xs) (_b6 : Nat.lor (Nat.lor a b) c = full) : [a, b, c] ∈ FC._c5 full a b xs := by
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
     rw [_b6]
     exact Nat.beq_refl _
    simp only [FC._c5,hb,if_true,List.mem_cons,true_or]
   ·have hm:=ih ht
    cases hb:Nat.beq (Nat.lor (Nat.lor a b) x) full with
    | false =>
      simpa only [FC._c5,hb,Bool.false_eq_true,
       if_false] using hm
    | true =>
      simp only [FC._c5,hb,if_true,List.mem_cons]
      exact Or.inr hm
private theorem _gD (full a b c : Nat) (xs : List Nat) (hs : xs.Pairwise (· < ·)) (hb : b ∈ xs) (hc : c ∈ xs) (hbc : b ≤ c) (_b6 : Nat.lor (Nat.lor a b) c = full) : [a, b, c] ∈ FC._bf full a xs := by
 revert hs hb hc
 induction xs with
 | nil =>
   intro hs hb hc
   simp at hb
 | cons x xs ih =>
   intro hs hb hc
   change [a,b,c] ∈
    FC._c5 full a x (x :: xs) ++
     FC._bf full a xs
   by_cases he:b=x
   ·subst b
    exact List.mem_append.mpr
     (Or.inl (_gC full a x c (x :: xs) hc _b6))
   ·have hbt:b ∈ xs:=(List.mem_cons.mp hb).resolve_left he
    have hct:c ∈ xs:=_bX x b c xs hs hbt hc hbc
    exact List.mem_append.mpr
     (Or.inr (ih (List.pairwise_cons.mp hs).2 hbt hct))
private theorem _gE (full a b c : Nat) (xs : List Nat) (hs : xs.Pairwise (· < ·)) (ha : a ∈ xs) (hb : b ∈ xs) (hc : c ∈ xs) (hab : a ≤ b) (hbc : b ≤ c) (_b6 : Nat.lor (Nat.lor a b) c = full) : [a, b, c] ∈ FC._bn full xs := by
 revert hs ha hb hc
 induction xs with
 | nil =>
   intro hs ha hb hc
   simp at ha
 | cons x xs ih =>
   intro hs ha hb hc
   change [a,b,c] ∈
    FC._bf full x (x :: xs) ++
     FC._bn full xs
   by_cases he:a=x
   ·subst a
    exact List.mem_append.mpr
     (Or.inl (_gD full x b c (x :: xs) hs hb hc hbc _b6))
   ·have hat:a ∈ xs:=(List.mem_cons.mp ha).resolve_left he
    have hbt:b ∈ xs:=_bX x a b xs hs hat hb hab
    have hac:a ≤ c:=Nat.le_trans hab hbc
    have hct:c ∈ xs:=_bX x a c xs hs hat hc hac
    exact List.mem_append.mpr
     (Or.inr (ih (List.pairwise_cons.mp hs).2 hat hbt hct))
private def _aq (st:FC._R):Nat :=
 (Nat.shiftLeft 1 st.below.length) - 1
private def _di (cfg:FC._T) (st:FC._R):Nat :=
 let _a8 := if Nat.beq cfg.rB 0 then cfg.s0
  else if Nat.beq cfg.rB 1 then cfg.s0+st.s1
  else cfg.s0+st.s1+st.s2
 if Nat.ble (cfg.rB+1) st.depth then (Nat.shiftLeft 1 _a8) - 1 else 0
private def _ao (cfg:FC._T) (st:FC._R) :
  List Nat :=
 FC._ai
  (FC._ak (_aq st)
   (FC._y 0 st.incL 0) st.prevM (_di cfg st) st.trs st.tds
   (FC._ak (_aq st)
    (FC._y 0 st.incL 0) st.prevM (_di cfg st) st.trs st.pds
    (FC._ak (_aq st)
     (FC._y 0 st.incL 0) st.prevM (_di cfg st) st.trs
     st.below [])))
private def _aU (cfg:FC._T) (st:FC._R) :
  List Nat :=
 FC._O (_aq st) 5 (_ao cfg st)
private def _cy (cfg:FC._T) (st:FC._R) :
  List Nat :=
 FC._O (_aq st) 4 (_aU cfg st)
private theorem _dT (cfg : FC._T) (st : FC._R) : FC._am cfg st = FC._bY (_aq st) (_ao cfg st) (_aU cfg st) (_cy cfg st) := by
 rfl
private theorem _g3 (cfg : FC._T) (st : FC._R) : (_ao cfg st).Pairwise (· < ·) := by
 exact _fk _
private theorem _d3 (cfg : FC._T) (st : FC._R) : (_aU cfg st).Pairwise (· < ·) := by
 exact _c7 _ _ _ (_g3 cfg st)
private theorem _g4 (cfg : FC._T) (st : FC._R) : (_cy cfg st).Pairwise (· < ·) := by
 exact _c7 _ _ _ (_d3 cfg st)
private theorem _bz (cfg : FC._T) (st : FC._R) (a : Nat) (ha : a ∈ st.below ++ st.pds ++ st.tds) (_eN : Nat.land a st.prevM ≠ 0) (hforced : Nat.land a (FC._y 0 st.incL 0) = FC._y 0 st.incL 0) (hbr : _di cfg st = 0 ∨ Nat.land a (_di cfg st) ≠ _di cfg st) (hpop : FC._w (Nat.xor (_aq st) a) ≤ 6) (htrs : ∀ t ∈ st.trs, Nat.land a t ≠ 0) : a ∈ _ao cfg st := by
 unfold _ao
 apply (_ib _ _).2
 apply _eD
 ·exact ha
 ·exact _je _ _ _ _ _ _ _eN hforced hbr hpop htrs
theorem _hx (cfg:FC._T) (st:FC._R) (a:Nat)
    (ha_src:a ∈ st.below ++ st.pds ++ st.tds)
    (_eN:Nat.land a st.prevM ≠ 0)
    (hforced:Nat.land a (FC._y 0 st.incL 0)=FC._y 0 st.incL 0)
    (hbr : let _a8 := if Nat.beq cfg.rB 0 then cfg.s0 else if Nat.beq cfg.rB 1 then cfg.s0 + st.s1 else cfg.s0 + st.s1 + st.s2
           let brM := if Nat.ble (cfg.rB + 1) st.depth then (Nat.shiftLeft 1 _a8) - 1 else 0
           brM=0∨Nat.land a brM ≠ brM)
    (hpop:FC._w (Nat.xor ((Nat.shiftLeft 1 st.below.length) - 1) a)≤6)
    (htrs:∀ t ∈ st.trs,Nat.land a t ≠ 0) :
    [a] ∈ FC._am cfg st := by
  have ha:a ∈ _ao cfg st :=
    _bz cfg st a ha_src _eN hforced hbr hpop htrs
  have hm:=_gB (_ao cfg st) a ha
  rw [_dT]
  simp only [FC._bY,List.mem_append]
  aesop
theorem _hy (cfg:FC._T) (st:FC._R) (a b:Nat)
    (hab:a ≤ b)
    (ha_src:a ∈ st.below ++ st.pds ++ st.tds)
    (hb_src:b ∈ st.below ++ st.pds ++ st.tds)
    (hprev_a:Nat.land a st.prevM ≠ 0) (hprev_b:Nat.land b st.prevM ≠ 0)
    (hforced_a:Nat.land a (FC._y 0 st.incL 0)=FC._y 0 st.incL 0)
    (hforced_b:Nat.land b (FC._y 0 st.incL 0)=FC._y 0 st.incL 0)
    (hbr_a : let _a8 := if Nat.beq cfg.rB 0 then cfg.s0 else if Nat.beq cfg.rB 1 then cfg.s0 + st.s1 else cfg.s0 + st.s1 + st.s2
             let brM := if Nat.ble (cfg.rB + 1) st.depth then (Nat.shiftLeft 1 _a8) - 1 else 0
             brM=0∨Nat.land a brM ≠ brM)
    (hbr_b : let _a8 := if Nat.beq cfg.rB 0 then cfg.s0 else if Nat.beq cfg.rB 1 then cfg.s0 + st.s1 else cfg.s0 + st.s1 + st.s2
             let brM := if Nat.ble (cfg.rB + 1) st.depth then (Nat.shiftLeft 1 _a8) - 1 else 0
             brM=0∨Nat.land b brM ≠ brM)
    (hpop_a:FC._w (Nat.xor ((Nat.shiftLeft 1 st.below.length) - 1) a)≤5)
    (hpop_b:FC._w (Nat.xor ((Nat.shiftLeft 1 st.below.length) - 1) b)≤5)
    (htrs_a:∀ t ∈ st.trs,Nat.land a t ≠ 0)
    (htrs_b:∀ t ∈ st.trs,Nat.land b t ≠ 0) :
    [a, b] ∈ FC._am cfg st := by
  have ha1:a ∈ _ao cfg st :=
    _bz cfg st a ha_src hprev_a hforced_a hbr_a
      (Nat.le_trans hpop_a (by decide)) htrs_a
  have hb1:b ∈ _ao cfg st :=
    _bz cfg st b hb_src hprev_b hforced_b hbr_b
      (Nat.le_trans hpop_b (by decide)) htrs_b
  have ha2:a ∈ _aU cfg st :=
    _an (_aq st) 5 (_ao cfg st) a ha1 hpop_a
  have hb2:b ∈ _aU cfg st :=
    _an (_aq st) 5 (_ao cfg st) b hb1 hpop_b
  have hm:=_g2 (_aU cfg st) a b
    (_d3 cfg st) ha2 hb2 hab
  rw [_dT]
  simp only [FC._bY,List.mem_append]
  aesop
theorem _hz (cfg:FC._T) (st:FC._R) (a b c:Nat)
    (hab:a ≤ b) (hbc:b ≤ c)
    (_b6:Nat.lor (Nat.lor a b) c=(Nat.shiftLeft 1 st.below.length) - 1)
    (ha_src:a ∈ st.below ++ st.pds ++ st.tds)
    (hb_src:b ∈ st.below ++ st.pds ++ st.tds)
    (hc_src:c ∈ st.below ++ st.pds ++ st.tds)
    (hprev_a:Nat.land a st.prevM ≠ 0) (hprev_b:Nat.land b st.prevM ≠ 0) (hprev_c:Nat.land c st.prevM ≠ 0)
    (hforced_a:Nat.land a (FC._y 0 st.incL 0)=FC._y 0 st.incL 0)
    (hforced_b:Nat.land b (FC._y 0 st.incL 0)=FC._y 0 st.incL 0)
    (hforced_c:Nat.land c (FC._y 0 st.incL 0)=FC._y 0 st.incL 0)
    (hbr_a : let _a8 := if Nat.beq cfg.rB 0 then cfg.s0 else if Nat.beq cfg.rB 1 then cfg.s0 + st.s1 else cfg.s0 + st.s1 + st.s2
             let brM := if Nat.ble (cfg.rB + 1) st.depth then (Nat.shiftLeft 1 _a8) - 1 else 0
             brM=0∨Nat.land a brM ≠ brM)
    (hbr_b : let _a8 := if Nat.beq cfg.rB 0 then cfg.s0 else if Nat.beq cfg.rB 1 then cfg.s0 + st.s1 else cfg.s0 + st.s1 + st.s2
             let brM := if Nat.ble (cfg.rB + 1) st.depth then (Nat.shiftLeft 1 _a8) - 1 else 0
             brM=0∨Nat.land b brM ≠ brM)
    (hbr_c : let _a8 := if Nat.beq cfg.rB 0 then cfg.s0 else if Nat.beq cfg.rB 1 then cfg.s0 + st.s1 else cfg.s0 + st.s1 + st.s2
             let brM := if Nat.ble (cfg.rB + 1) st.depth then (Nat.shiftLeft 1 _a8) - 1 else 0
             brM=0∨Nat.land c brM ≠ brM)
    (hpop_a:FC._w (Nat.xor ((Nat.shiftLeft 1 st.below.length) - 1) a)≤4)
    (hpop_b:FC._w (Nat.xor ((Nat.shiftLeft 1 st.below.length) - 1) b)≤4)
    (hpop_c:FC._w (Nat.xor ((Nat.shiftLeft 1 st.below.length) - 1) c)≤4)
    (htrs_a:∀ t ∈ st.trs,Nat.land a t ≠ 0)
    (htrs_b:∀ t ∈ st.trs,Nat.land b t ≠ 0)
    (htrs_c:∀ t ∈ st.trs,Nat.land c t ≠ 0) :
    [a, b, c] ∈ FC._am cfg st := by
  have ha1:a ∈ _ao cfg st :=
    _bz cfg st a ha_src hprev_a hforced_a hbr_a
      (Nat.le_trans hpop_a (by decide)) htrs_a
  have hb1:b ∈ _ao cfg st :=
    _bz cfg st b hb_src hprev_b hforced_b hbr_b
      (Nat.le_trans hpop_b (by decide)) htrs_b
  have hc1:c ∈ _ao cfg st :=
    _bz cfg st c hc_src hprev_c hforced_c hbr_c
      (Nat.le_trans hpop_c (by decide)) htrs_c
  have ha2:a ∈ _aU cfg st :=
    _an (_aq st) 5 (_ao cfg st) a ha1
      (Nat.le_trans hpop_a (by decide))
  have hb2:b ∈ _aU cfg st :=
    _an (_aq st) 5 (_ao cfg st) b hb1
      (Nat.le_trans hpop_b (by decide))
  have hc2:c ∈ _aU cfg st :=
    _an (_aq st) 5 (_ao cfg st) c hc1
      (Nat.le_trans hpop_c (by decide))
  have ha3:a ∈ _cy cfg st :=
    _an (_aq st) 4 (_aU cfg st) a ha2 hpop_a
  have hb3:b ∈ _cy cfg st :=
    _an (_aq st) 4 (_aU cfg st) b hb2 hpop_b
  have hc3:c ∈ _cy cfg st :=
    _an (_aq st) 4 (_aU cfg st) c hc2 hpop_c
  have hm:=_gE (_aq st) a b c (_cy cfg st)
    (_g4 cfg st) ha3 hb3 hc3 hab hbc _b6
  rw [_dT]
  simp only [FC._bY,List.mem_append]
  aesop
private theorem _hA (b : List Nat) (rest : List FC.BST) (done t : Nat) (h : FC._cO b done rest = true) (ht : t < rest.length) : FC._cw (FC._aS (b.take (FC._w (FC._bt (t + 1) done b)))) (FC._cN rest t) = true := by
 induction rest generalizing done t with
 | nil =>
   simp at ht
 | cons bst rest ih =>
   simp only [FC._cO,Bool.and_eq_true] at h
   cases t with
   | zero =>
     simpa only [Nat.zero_add,FC._bt,
      FC._cN] using h.1
   | succ t =>
     have ht' : t < rest.length := by
      simpa only [List.length_cons,Nat.succ_lt_succ_iff] using ht
     simpa only [Nat.succ_add,FC._bt,
      FC._cN] using
       ih (FC._bW done done 0 b) t h.2 ht'
private theorem _eT (survBST : FC.BST) (prefBSTs : List FC.BST) (_bB : List (List Nat)) (h : FC._bS survBST prefBSTs _bB = true) (b : List Nat) (hb : b ∈ _bB) : FC._cw (FC._aS b) survBST = true ∧ FC._cO b 0 prefBSTs = true := by
 induction _bB with
 | nil =>
   simp at hb
 | cons a rest ih =>
   simp only [FC._bS,Bool.and_eq_true] at h
   rcases List.mem_cons.mp hb with hb | hb
   ·subst b
    exact h.1
   ·exact ih h.2 hb
theorem _eP (survBST : FC.BST) (prefBSTs : List FC.BST) (_bB : List (List Nat)) (hcov : FC._cP survBST prefBSTs _bB = true) (b : List Nat) (hb : b ∈ _bB) : FC._cw (FC._aS b) survBST = true ∧ ∀ t < 16, FC._cw (FC._aS (FC._b7 t b)) (FC._cN prefBSTs t) = true := by
 change (Nat.beq prefBSTs.length 16 &&
  FC._bS survBST prefBSTs _bB)=true at hcov
 simp only [Bool.and_eq_true] at hcov
 have _cc:prefBSTs.length=16:=Nat.eq_of_beq_eq_true hcov.1
 have hm:=_eT survBST prefBSTs _bB hcov.2 b hb
 refine ⟨hm.1, ?_⟩
 intro t ht
 have ht' : t < prefBSTs.length := by
  simpa only [_cc] using ht
 simpa only [FC._b7] using
  _hA b prefBSTs 0 t hm.2 ht'
set_option maxHeartbeats 0 in set_option maxRecDepth 10000 in private theorem _dI {cfg : FC._T} {depth s1 s2 : Nat} {below outL incL pds trs tds : List Nat} {t1 tout : List Nat} {svIn svOut : List (List Nat)} (t2 : List Nat) (h : FC._aC cfg depth s1 s2 below outL incL pds trs tds t1 svIn = some (tout, svOut)) : FC._aC cfg depth s1 s2 below outL incL pds trs tds (t1 ++ t2) svIn = some (tout ++ t2, svOut) := by
 unfold FC._aC at h ⊢
 cases hc1:Nat.ble (depth+1) cfg.rB || Nat.beq depth 0 with
 | true =>
  simp only [hc1, ↓reduceIte,Option.some.injEq,Prod.mk.injEq] at h ⊢
  rcases h with ⟨rfl,rfl⟩
  exact ⟨rfl,rfl⟩
 | false =>
  simp only [hc1,Bool.false_eq_true, ↓reduceIte] at h ⊢
  cases hc2:cfg.hasPrev && !FC._cw (FC._aS (FC._ad (if Nat.beq cfg.rB 0 then 0 else if Nat.beq cfg.rB 1 then cfg.s0 else cfg.s0+s1) below)) cfg.prevSurvsBST with
  | true =>
   simp only [hc2, ↓reduceIte,Option.some.injEq,Prod.mk.injEq] at h ⊢
   rcases h with ⟨rfl,rfl⟩
   exact ⟨rfl,rfl⟩
  | false =>
   simp only [hc2,Bool.false_eq_true, ↓reduceIte] at h ⊢
   cases hloc:FC._ap cfg.leafKind cfg.rB cfg.s0 s1 s2 below outL incL trs with
   | none =>
    simp only [hloc,Option.some.injEq,Prod.mk.injEq] at h ⊢
    rcases h with ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩
   | some gps =>
    simp only [hloc] at h ⊢
    cases t1 with
    | nil => simp at h
    | cons c _hd =>
     simp only [List.cons_append] at h ⊢
     cases hv:FC._aH cfg.rB cfg.s0 s1 s2 below outL incL pds tds gps c with
     | none => simp [hv] at h
     | some b =>
      cases b <;>
       (simp only [hv,Option.some.injEq,Prod.mk.injEq] at h ⊢; rcases h with ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩)
private theorem _eE (cfg : FC._T) (steps : Nat) (tape : List Nat) (_bB : List (List Nat)) : FC._q cfg steps [] tape _bB = some ([], tape, _bB) := by
 cases steps <;> rfl
set_option maxHeartbeats 0 in set_option maxRecDepth 10000 in theorem _gf (cfg : FC._T) (steps : Nat) (stIn stOut : List (FC._R × List (List Nat))) (t1 t2 rem : List Nat) (svIn svOut : List (List Nat)) (h : FC._q cfg steps stIn t1 svIn = some (stOut, rem, svOut)) : FC._q cfg steps stIn (t1 ++ t2) svIn = some (stOut, rem ++ t2, svOut) := by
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
       cases hc0 : !FC._bI cfg.rB st.depth cfg.leafKind _j with
       | true => simp only [hc0, ↓reduceIte] at h ⊢; exact ih _ _ _ h
       | false =>
        simp only [hc0,Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hinc:FC._c4 ((Nat.shiftLeft 1 st.below.length) - 1) _j st.incL with
        | none => simp only [hinc] at h ⊢; exact ih _ _ _ h
        | some ni0 =>
         simp only [hinc] at h ⊢
         cases hbw:(if Nat.beq _j.length 1 then false
          else if Nat.beq _j.length 2 then
           FC._u (Nat.xor ((Nat.shiftLeft 1 st.below.length) - 1) (Nat.lor (FC._b _j 0) (FC._b _j 1))) st.rps
          else
           !Nat.beq (Nat.lor (Nat.lor (FC._b _j 0) (FC._b _j 1)) (FC._b _j 2)) ((Nat.shiftLeft 1 st.below.length) - 1) ||
           FC._u (Nat.xor ((Nat.shiftLeft 1 st.below.length) - 1) (Nat.lor (FC._b _j 0) (FC._b _j 1))) st.rps ||
           FC._u (Nat.xor ((Nat.shiftLeft 1 st.below.length) - 1) (Nat.lor (FC._b _j 0) (FC._b _j 2))) st.rps ||
           FC._u (Nat.xor ((Nat.shiftLeft 1 st.below.length) - 1) (Nat.lor (FC._b _j 1) (FC._b _j 2))) st.rps) with
         | true => simp only [hbw, ↓reduceIte] at h ⊢; exact ih _ _ _ h
         | false =>
          simp only [hbw,Bool.false_eq_true, ↓reduceIte] at h ⊢
          rcases hadd:FC._W st.below.length ((Nat.shiftLeft 1 st.below.length) - 1) 0 _j st.below st.outL st.rps st.pds st.trs st.tds with ⟨nb,no,nrps,npds,ntrs,ntds⟩
          simp only [hadd] at h ⊢
          let ni := ni0 ++ FC._cr ((Nat.shiftLeft 1 st.below.length) - 1) (_j.length - 1) _j
          cases hbl:(if Nat.beq cfg.s0 2 then
            Nat.ble (FC._w (Nat.xor (FC._b no 0) (Nat.land (FC._b no 0) (FC._b no 1)))+(6 - FC._b ni 1)) 1
           else
            Nat.ble (FC._w (Nat.xor (FC._b no 0) (Nat.land (FC._b no 0) (FC._b no 1)))+(6 - FC._b ni 1)) 1 ||
            Nat.ble (FC._w (Nat.xor (FC._b no 0) (Nat.land (FC._b no 0) (FC._b no 2)))+(6 - FC._b ni 2)) 1 ||
            Nat.ble (FC._w (Nat.xor (FC._b no 1) (Nat.land (FC._b no 1) (FC._b no 2)))+(6 - FC._b ni 2)) 1) with
          | true => simp only [ni,hbl, ↓reduceIte] at h ⊢; exact ih _ _ _ h
          | false =>
           simp only [ni,hbl,Bool.false_eq_true, ↓reduceIte] at h ⊢
           let ndepth := st.depth + 1
           let ns1 := if Nat.beq st.depth 0 then _j.length else st.s1
           let ns2 := if Nat.beq st.depth 1 then _j.length else st.s2
           let _X := if Nat.beq cfg.rB 0 then 0 else if Nat.beq cfg.rB 1 then cfg.s0 else cfg.s0 + ns1
           cases hpr:(cfg.hasPrev && Nat.ble cfg.rB ndepth && !FC._cw (FC._aS (FC._ad _X nb)) (FC._cN cfg.prevPrefsBSTs ndepth)) with
           | true => simp only [ndepth,ns1,_X,hpr, ↓reduceIte] at h ⊢; exact ih _ _ _ h
           | false =>
            simp only [ndepth,ns1,_X,hpr,Bool.false_eq_true, ↓reduceIte] at h ⊢
            cases hmd:FC._dP cfg.leafKind cfg.rB ndepth cfg.s0 ns1 ns2 nb no ni with
            | true => simp only [ndepth,ns1,ns2,ni,hmd, ↓reduceIte] at h ⊢; exact ih _ _ _ h
            | false =>
             simp only [ndepth,ns1,ns2,ni,hmd,Bool.false_eq_true, ↓reduceIte] at h ⊢
             cases hov:(Nat.ble 17 nb.length || Nat.ble 15 ndepth) with
             | true => simp only [ndepth,hov, ↓reduceIte] at h; simp at h
             | false =>
              simp only [ndepth,hov,Bool.false_eq_true, ↓reduceIte] at h ⊢
              cases hp:FC._aC cfg ndepth ns1 ns2 nb no ni npds ntrs ntds t1 svIn with
              | none => simp only [ndepth,ns1,ns2,ni,hp] at h; simp at h
              | some p =>
               rcases p with ⟨tMid,svMid⟩
               have hp2:=_dI t2 hp
               simp only [ndepth,ns1,ns2,ni,hp,hp2] at h ⊢
               exact ih _ _ _ h
set_option maxHeartbeats 0 in set_option maxRecDepth 10000 in private theorem _gF (cfg : FC._T) (k1 k2 : Nat) (st0 st1 st2 : List (FC._R × List (List Nat))) (tape tape1 tape2 : List Nat) (sv0 sv1 sv2 : List (List Nat)) (h1 : FC._q cfg k1 st0 tape sv0 = some (st1, tape1, sv1)) (h2 : FC._q cfg k2 st1 tape1 sv1 = some (st2, tape2, sv2)) : FC._q cfg (k1 + k2) st0 tape sv0 = some (st2, tape2, sv2) := by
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
     simpa only [_eE] using h2
   | cons head tail =>
     rcases head with ⟨st,combos⟩
     cases combos with
     | nil =>
       simp only [FC._q] at h1 ⊢
       exact ih _ _ _ h1
     | cons _j crest =>
       rw [FC._q] at h1 ⊢
       cases hc0 : !FC._bI cfg.rB st.depth cfg.leafKind _j with
       | true => simp only [hc0, ↓reduceIte] at h1 ⊢; exact ih _ _ _ h1
       | false =>
        simp only [hc0,Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        cases hinc:FC._c4 ((Nat.shiftLeft 1 st.below.length) - 1) _j st.incL with
        | none => simp only [hinc] at h1 ⊢; exact ih _ _ _ h1
        | some ni0 =>
         simp only [hinc] at h1 ⊢
         cases hbw:(if Nat.beq _j.length 1 then false
          else if Nat.beq _j.length 2 then
           FC._u (Nat.xor ((Nat.shiftLeft 1 st.below.length) - 1) (Nat.lor (FC._b _j 0) (FC._b _j 1))) st.rps
          else
           !Nat.beq (Nat.lor (Nat.lor (FC._b _j 0) (FC._b _j 1)) (FC._b _j 2)) ((Nat.shiftLeft 1 st.below.length) - 1) ||
           FC._u (Nat.xor ((Nat.shiftLeft 1 st.below.length) - 1) (Nat.lor (FC._b _j 0) (FC._b _j 1))) st.rps ||
           FC._u (Nat.xor ((Nat.shiftLeft 1 st.below.length) - 1) (Nat.lor (FC._b _j 0) (FC._b _j 2))) st.rps ||
           FC._u (Nat.xor ((Nat.shiftLeft 1 st.below.length) - 1) (Nat.lor (FC._b _j 1) (FC._b _j 2))) st.rps) with
         | true => simp only [hbw, ↓reduceIte] at h1 ⊢; exact ih _ _ _ h1
         | false =>
          simp only [hbw,Bool.false_eq_true, ↓reduceIte] at h1 ⊢
          rcases hadd:FC._W st.below.length ((Nat.shiftLeft 1 st.below.length) - 1) 0 _j st.below st.outL st.rps st.pds st.trs st.tds with ⟨nb,no,nrps,npds,ntrs,ntds⟩
          simp only [hadd] at h1 ⊢
          let ni := ni0 ++ FC._cr ((Nat.shiftLeft 1 st.below.length) - 1) (_j.length - 1) _j
          cases hbl:(if Nat.beq cfg.s0 2 then
            Nat.ble (FC._w (Nat.xor (FC._b no 0) (Nat.land (FC._b no 0) (FC._b no 1)))+(6 - FC._b ni 1)) 1
           else
            Nat.ble (FC._w (Nat.xor (FC._b no 0) (Nat.land (FC._b no 0) (FC._b no 1)))+(6 - FC._b ni 1)) 1 ||
            Nat.ble (FC._w (Nat.xor (FC._b no 0) (Nat.land (FC._b no 0) (FC._b no 2)))+(6 - FC._b ni 2)) 1 ||
            Nat.ble (FC._w (Nat.xor (FC._b no 1) (Nat.land (FC._b no 1) (FC._b no 2)))+(6 - FC._b ni 2)) 1) with
          | true => simp only [ni,hbl, ↓reduceIte] at h1 ⊢; exact ih _ _ _ h1
          | false =>
           simp only [ni,hbl,Bool.false_eq_true, ↓reduceIte] at h1 ⊢
           let ndepth := st.depth + 1
           let ns1 := if Nat.beq st.depth 0 then _j.length else st.s1
           let ns2 := if Nat.beq st.depth 1 then _j.length else st.s2
           let _X := if Nat.beq cfg.rB 0 then 0 else if Nat.beq cfg.rB 1 then cfg.s0 else cfg.s0 + ns1
           cases hpr:(cfg.hasPrev && Nat.ble cfg.rB ndepth && !FC._cw (FC._aS (FC._ad _X nb)) (FC._cN cfg.prevPrefsBSTs ndepth)) with
           | true => simp only [ndepth,ns1,_X,hpr, ↓reduceIte] at h1 ⊢; exact ih _ _ _ h1
           | false =>
            simp only [ndepth,ns1,_X,hpr,Bool.false_eq_true, ↓reduceIte] at h1 ⊢
            cases hmd:FC._dP cfg.leafKind cfg.rB ndepth cfg.s0 ns1 ns2 nb no ni with
            | true => simp only [ndepth,ns1,ns2,ni,hmd, ↓reduceIte] at h1 ⊢; exact ih _ _ _ h1
            | false =>
             simp only [ndepth,ns1,ns2,ni,hmd,Bool.false_eq_true, ↓reduceIte] at h1 ⊢
             cases hov:(Nat.ble 17 nb.length || Nat.ble 15 ndepth) with
             | true => simp only [ndepth,hov, ↓reduceIte] at h1; simp at h1
             | false =>
              simp only [ndepth,hov,Bool.false_eq_true, ↓reduceIte] at h1 ⊢
              cases hp:FC._aC cfg ndepth ns1 ns2 nb no ni npds ntrs ntds tape sv0 with
              | none => simp only [ndepth,ns1,ns2,ni,hp] at h1; simp at h1
              | some p =>
               rcases p with ⟨tMid,svMid⟩
               simp only [ndepth,ns1,ns2,ni,hp] at h1 ⊢
               exact ih _ _ _ h1
theorem _av (cfg : FC._T) (k1 k2 : Nat) (st0 st1 st2 : List (FC._R × List (List Nat))) (t1 t2 : List Nat) (sv0 sv1 sv2 : List (List Nat)) (h1 : FC._q cfg k1 st0 t1 sv0 = some (st1, [], sv1)) (h2 : FC._q cfg k2 st1 t2 sv1 = some (st2, [], sv2)) : FC._q cfg (k1 + k2) st0 (t1 ++ t2) sv0 = some (st2, [], sv2) := by
 have h1' :
   FC._q cfg k1 st0 (t1 ++ t2) sv0 =
    some (st1, t2, sv1) := by
  simpa only [List.nil_append] using
   _gf cfg k1 st0 st1 t1 t2 [] sv0 sv1 h1
 exact _gF cfg k1 k2 st0 st1 st2 (t1 ++ t2) t2 []
  sv0 sv1 sv2 h1' h2
theorem _cD (l : List Nat) (i mask : Nat) : (FC._a2 l i mask).length = l.length := by
 induction l generalizing i with
 | nil => simp [FC._a2]
 | cons x xs ih =>
   cases i with
   | zero => simp [FC._a2]
   | succ i => simp [FC._a2,ih]
theorem _cU (useSlack : Bool) (full _g u : Nat) (below _s _aJ incL : List Nat) (rem v : Nat) (req : List Nat) : (FC._aT useSlack full _g u below _s _aJ incL rem v req).length = req.length := by
 induction rem generalizing v req with
 | zero => rfl
 | succ rem ih =>
   simp only [FC._aT]
   rw [ih]
   simp only [apply_ite,_cD,ite_self]
theorem _eU (useSlack : Bool) (full _g : Nat) (below _s _aJ incL : List Nat) (rem u : Nat) (req : List Nat) : (FC._af useSlack full _g below _s _aJ incL rem u req).length = req.length := by
 induction rem generalizing u req with
 | zero => rfl
 | succ rem ih =>
   simp only [FC._af]
   rw [ih,_cU]
theorem _eF (v k : Nat) : (Nat.shiftLeft 1 v).testBit k = decide (v = k) := by
 simp [Nat.shiftLeft_eq,Nat.testBit_two_pow]
theorem _d9 (req : List Nat) (u v x k : Nat) (hx : x < req.length) : (FC._b (FC._a2 req u (Nat.shiftLeft 1 v)) x).testBit k = true ↔ (FC._b req x).testBit k = true ∨ (x = u ∧ k = v) := by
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
        _eF,Bool.or_eq_true,decide_eq_true_eq,true_and]
       tauto
     | succ x =>
       simp [FC._b,FC._a2]
   | succ u =>
     cases x with
     | zero =>
       simp [FC._b,FC._a2]
     | succ x =>
       have hx' : x < req.length := by simpa using hx
       simpa only [FC._b,FC._a2,
        Nat.succ.injEq] using ih u x hx'
def _cm (below:List Nat) (u v:Nat):Bool :=
 Nat.beq u v ||
  Nat.beq (Nat.land (Nat.shiftRight (FC._b below v) u) 1) 1
def _dj
  (useSlack:Bool) (full:Nat) (below _s _aJ incL:List Nat)
  (u v:Nat):Bool :=
 let dm := Nat.land (FC._b _s v)
  (Nat.xor full (FC._b _s u))
 let dp := Nat.land (FC._b _aJ u)
  (Nat.xor full (FC._b _aJ v))
 let slV := if useSlack then 6 - FC._b incL v else 0
 Nat.ble (FC._w dm+FC._w dp+slV) 1 ||
  (Nat.beq slV 0 && Nat.beq dm 0 && FC._D below dp) ||
  (Nat.beq slV 0 && Nat.beq dp 0 && FC._D below dm)
def _bc
  (useSlack:Bool) (full:Nat) (below _s _aJ incL:List Nat)
  (u v:Nat):Prop :=
 _cm below u v=false ∧
  _dj useSlack full below _s _aJ incL u v=true
def _bN
  (useSlack:Bool) (full:Nat) (below _s _aJ incL:List Nat)
  (u v:Nat) (req:List Nat):List Nat :=
 if _cm below u v then req
 else if _dj useSlack full below _s _aJ incL u v then
  FC._a2 req u (Nat.shiftLeft 1 v)
 else req
theorem _fl (useSlack : Bool) (full : Nat) (below _s _aJ incL : List Nat) (u v : Nat) (req : List Nat) : (_bN useSlack full below _s _aJ incL u v req).length = req.length := by
 simp only [_bN,apply_ite,_cD,ite_self]
theorem _eV (useSlack : Bool) (full : Nat) (below _s _aJ incL : List Nat) (u v : Nat) (req : List Nat) (x k : Nat) (hx : x < req.length) : (FC._b (_bN useSlack full below _s _aJ incL u v req) x).testBit k = true ↔ (FC._b req x).testBit k = true ∨ (x = u ∧ k = v ∧ _bc useSlack full below _s _aJ incL u v) := by
 cases hs:_cm below u v <;>
  cases hb:_dj useSlack full below _s _aJ incL u v <;>
  simp [_bN,_bc,hs,hb]
 all_goals exact _d9 req u v x k hx
theorem _eG (useSlack : Bool) (full _g u : Nat) (below _s _aJ incL : List Nat) (rem v0 : Nat) (req : List Nat) (x k : Nat) (hx : x < req.length) : (FC._b (FC._aT useSlack full _g u below _s _aJ incL rem v0 req) x).testBit k = true ↔ (FC._b req x).testBit k = true ∨ (x = u ∧ v0 ≤ k ∧ k < v0 + rem ∧ _bc useSlack full below _s _aJ incL u k) := by
 induction rem generalizing v0 req with
 | zero =>
   simp [FC._aT] <;> omega
 | succ rem ih =>
   change
    (FC._b
     (FC._aT useSlack full _g u
      below _s _aJ incL rem (v0+1)
      (_bN useSlack full below _s _aJ incL u v0 req))
     x).testBit k=true ↔ _
   have hx' :
     x < (_bN useSlack full below _s _aJ incL u v0 req).length := by
    simpa [_fl] using hx
   rw [ih (v0+1) _ hx',
    _eV useSlack full below _s _aJ incL u v0 req x k hx]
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
theorem _eH (useSlack : Bool) (full _g : Nat) (below _s _aJ incL : List Nat) (rem u0 : Nat) (req : List Nat) (x k : Nat) (hx : x < req.length) : (FC._b (FC._af useSlack full _g below _s _aJ incL rem u0 req) x).testBit k = true ↔ (FC._b req x).testBit k = true ∨ (u0 ≤ x ∧ x < u0 + rem ∧ k < _g ∧ _bc useSlack full below _s _aJ incL x k) := by
 induction rem generalizing u0 req with
 | zero =>
   simp [FC._af] <;> omega
 | succ rem ih =>
   change
    (FC._b
     (FC._af useSlack full _g
      below _s _aJ incL rem (u0+1)
      (FC._aT useSlack full _g u0
       below _s _aJ incL _g 0 req)) x).testBit k=true ↔ _
   have hx' :
     x < (FC._aT useSlack full _g u0
      below _s _aJ incL _g 0 req).length := by
    simpa [_cU] using hx
   rw [ih (u0+1) _ hx',
    _eG useSlack full _g u0
     below _s _aJ incL _g 0 req x k hx]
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
theorem _eW
  (useSlack:Bool) (full:Nat) (below _s _aJ incL:List Nat)
  (u v:Nat) :
  _bc useSlack full below _s _aJ incL u v ↔
   u ≠ v∧(FC._b below v).testBit u=false ∧
    let dm := Nat.land (FC._b _s v)
     (Nat.xor full (FC._b _s u))
    let dp := Nat.land (FC._b _aJ u)
     (Nat.xor full (FC._b _aJ v))
    let slV := if useSlack then 6 - FC._b incL v else 0
    (FC._w dm+FC._w dp+slV≤1 ∨
     (slV=0∧dm=0∧FC._D below dp=true) ∨
     (slV = 0 ∧ dp = 0 ∧ FC._D below dm = true)) := by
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
 have hskip:_cm below u v=false ↔
   u ≠ v ∧ (FC._b below v).testBit u = false := by
  unfold _cm
  rw [heq]
  by_cases huv:u=v
  ·subst v
   simp
  ·have hn : Nat.beq u v = false := by
    cases h:Nat.beq u v with
    | false => rfl
    | true => exact False.elim (huv (Nat.eq_of_beq_eq_true h))
   simp [hn,huv]
 unfold _bc
 rw [hskip]
 simp [_dj,or_assoc,and_assoc]
theorem _c8
    (useSlack:Bool) (full _g:Nat) (below _s _aJ incL req0:List Nat)
    (hreq_len:req0.length=_g) :
    let fullReq := FC._af useSlack full _g
      below _s _aJ incL _g 0 req0
    fullReq.length=_g ∧
    ∀ u < _g, ∀ v,
      (FC._b fullReq u).testBit v=true ↔
        (FC._b req0 u).testBit v=true ∨
        (v < _g∧u ≠ v∧(FC._b below v).testBit u=false ∧
          let dm := Nat.land (FC._b _s v)
            (Nat.xor full (FC._b _s u))
          let dp := Nat.land (FC._b _aJ u)
            (Nat.xor full (FC._b _aJ v))
          let slV := if useSlack then 6 - FC._b incL v else 0
          (FC._w dm+FC._w dp+slV≤1 ∨
           (slV=0∧dm=0∧FC._D below dp=true) ∨
           (slV = 0 ∧ dp = 0 ∧ FC._D below dm = true))) := by
  dsimp only
  constructor
  · simpa [_eU] using hreq_len
  · intro u hu v
    have hu' : u < req0.length := by simpa [hreq_len] using hu
    simpa [_eW,hu] using
      (_eH useSlack full _g below _s _aJ incL
        _g 0 req0 u v hu')
theorem _jf (_A : Nat) (l : List Nat) : (∃ x ∈ l, _A.testBit x = false) → ∃ pre w suf, l = pre ++ w :: suf ∧ _A.testBit w = false ∧ ∀ u ∈ pre, _A.testBit u = true := by
 induction l with
 | nil =>
   simp
 | cons a l ih =>
   intro h
   by_cases ha:_A.testBit a=false
   ·exact ⟨[], a, l, rfl, ha, by simp⟩
   ·have hat : _A.testBit a = true := by
     cases hb:_A.testBit a <;> simp_all
    have hex : ∃ x ∈ l, _A.testBit x = false := by
     rcases h with ⟨x,hx,_dY⟩
     simp only [List.mem_cons] at hx
     rcases hx with rfl | hx
     ·exact False.elim (ha _dY)
     ·exact ⟨x,hx,_dY⟩
    rcases ih hex with ⟨pre,w,suf,heq,hw,hp⟩
    refine ⟨a :: pre,w,suf, ?_,hw, ?_⟩
    ·simpa only [List.cons_append] using congrArg (List.cons a) heq
    ·intro u hu
     simp only [List.mem_cons] at hu
     rcases hu with rfl | hu
     ·exact hat
     ·exact hp u hu
theorem _c9 (_A v rv : Nat) : (Nat.beq (Nat.land (Nat.shiftRight _A v) 1) 0 && Nat.beq (Nat.land _A rv) rv) = true ↔ _A.testBit v = false ∧ Nat.land _A rv = rv := by
 rw [Bool.and_eq_true,
  OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z6,Nat.beq_eq]
theorem _fm (_A v0 : Nat) (rvs : List Nat) (v : Nat) (h : FC._aB _A v0 rvs = some v) : v0 ≤ v ∧ v < v0 + rvs.length ∧ _A.testBit v = false := by
 induction rvs generalizing v0 with
 | nil =>
   simp [FC._aB] at h
 | cons rv rvs ih =>
   by_cases hc :
     (Nat.beq (Nat.land (Nat.shiftRight _A v0) 1) 0 &&
      Nat.beq (Nat.land _A rv) rv)=true
   ·have hv : v0 = v := by
     simp only [FC._aB,if_pos hc,
      Option.some.injEq] at h
     exact h
    subst v
    have hb:=(_c9 _A v0 rv).mp hc
    simp only [List.length_cons]
    exact ⟨by omega, by omega, hb.1⟩
   ·have hr:FC._aB _A (v0+1) rvs =
      some v := by
     simpa only [FC._aB,if_neg hc] using h
    obtain ⟨hl,hu,hb⟩:=ih (v0+1) hr
    simp only [List.length_cons]
    exact ⟨by omega, by omega, hb⟩
theorem _fn (_A v0 : Nat) (rvs : List Nat) (h : FC._aB _A v0 rvs = none) : ∀ k < rvs.length, _A.testBit (v0 + k) = true ∨ Nat.land _A (FC._b rvs k) ≠ FC._b rvs k := by
 induction rvs generalizing v0 with
 | nil =>
   simp
 | cons rv rvs ih =>
   by_cases hc :
     (Nat.beq (Nat.land (Nat.shiftRight _A v0) 1) 0 &&
      Nat.beq (Nat.land _A rv) rv)=true
   ·simp only [FC._aB,if_pos hc] at h
    contradiction
   ·have hr:FC._aB _A (v0+1) rvs =
      none := by
     simpa only [FC._aB,if_neg hc] using h
    intro k hk
    cases k with
    | zero =>
      have hn :
        ¬ (_A.testBit v0=false∧Nat.land _A rv=rv) :=
       fun hh => hc ((_c9 _A v0 rv).mpr hh)
      have hd :
        _A.testBit v0 = true ∨ Nat.land _A rv ≠ rv := by
       cases hb:_A.testBit v0 with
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
theorem _fo (_g : Nat) (req : List Nat) (perm : List Nat) (hreq_len : req.length = _g) (_bp : ∀ v < _g, FC._b req v < Nat.shiftLeft 1 _g) (_cc : perm.length = _g) (_ab : perm.Nodup) (_bj : ∀ v ∈ perm, v < _g) (_jR : ∀ u < _g, ∀ v < _g, (FC._b req v).testBit u = true → FC._v u v perm = true) : FC._dB _g 0 req = true := by
  classical
  have hperm : perm.toFinset = Finset.range _g := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      exact Finset.mem_range.mpr (_bj x (List.mem_toFinset.mp hx))
    · have hc : perm.toFinset.card = _g := by
        simpa [List.toFinset_card_of_nodup _ab] using _cc
      simp [hc]
  have hgo:∀ rem _A,
      rem+((Finset.range _g).filter
        (fun i => _A.testBit i=true)).card=_g →
      FC._dB rem _A req = true := by
    intro rem
    induction rem with
    | zero =>
        intro _A _cb
        rfl
    | succ rem ih =>
        intro _A _cb
        have hex : ∃ x ∈ perm, _A.testBit x = false := by
          by_contra hn
          have hall : ∀ x ∈ perm, _A.testBit x = true := by
            intro x hx
            have hf : _A.testBit x ≠ false := by
              intro hb
              exact hn ⟨x,hx,hb⟩
            cases hb:_A.testBit x with
            | false => exact False.elim (hf hb)
            | true => rfl
          have hs :
              (Finset.range _g).filter
                  (fun i => _A.testBit i = true) = Finset.range _g := by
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
          rw [hs] at _cb
          simp only [Finset.card_range] at _cb
          omega
        obtain ⟨pre,w,suf,heq,hw,hp⟩:=_jf _A perm hex
        have hwm : w ∈ perm := by
          rw [heq]
          simp
        have hwb:w < _g:=_bj w hwm
        have hland :
            Nat.land _A (FC._b req w) =
              FC._b req w := by
          apply (OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z12 _ _).2
          intro u hu
          have hpow : FC._b req w < 2 ^ _g := by
            simpa [Nat.shiftLeft_eq] using _bp w hwb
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
          have hab:PB._v u w (pre ++ w :: suf) =
              true := by
            have hh:=_jR u hub w hwb hu
            rw [_bL,heq] at hh
            exact hh
          have hnd : (pre ++ w :: suf).Nodup := by
            simpa [heq] using _ab
          have hum:u ∈ pre :=
            (PB._bU u w pre suf hnd).mp hab
          exact hp u hum
        cases hf:FC._aB _A 0 req with
        | none =>
            have hd:=_fn _A 0 req hf w
              (by simpa [hreq_len] using hwb)
            simp only [Nat.zero_add] at hd
            rcases hd with hb | hn
            · rw [hw] at hb
              contradiction
            · exact False.elim (hn hland)
        | some v =>
            obtain ⟨_,hvb,hvf⟩ :=
              _fm _A 0 req v hf
            have hv : v < _g := by
              simpa [hreq_len] using hvb
            let s := (Finset.range _g).filter
              (fun i => _A.testBit i=true)
            have hvnot : v ∉ s := by
              simp [s,hvf]
            have hsingle (i:Nat) :
                (Nat.shiftLeft 1 v).testBit i = decide (i = v) := by
              simp [Nat.shiftLeft_eq,Nat.testBit_two_pow,eq_comm]
            have _jE (i:Nat) :
                (Nat.lor _A (Nat.shiftLeft 1 v)).testBit i =
                  (_A.testBit i || (Nat.shiftLeft 1 v).testBit i) := by
              first
              | exact Nat.testBit_lor _A (Nat.shiftLeft 1 v) i
              | simpa only [Nat.lor_eq] using
                  (Nat.testBit_lor _A (Nat.shiftLeft 1 v) i)
              | simp [Nat.lor,Nat.testBit_lor]
            have hs :
                (Finset.range _g).filter
                    (fun i =>
                      (Nat.lor _A (Nat.shiftLeft 1 v)).testBit i=true) =
                  insert v s := by
              ext i
              simp only [s,Finset.mem_filter,Finset.mem_range,
                Finset.mem_insert]
              rw [_jE,hsingle]
              simp only [Bool.or_eq_true,decide_eq_true_eq]
              constructor
              · rintro ⟨hi,hb | he⟩
                · exact Or.inr ⟨hi,hb⟩
                · exact Or.inl he
              · rintro (rfl | ⟨hi,hb⟩)
                · exact ⟨hv,Or.inr rfl⟩
                · exact ⟨hi,Or.inl hb⟩
            have _hT :
                rem+((Finset.range _g).filter
                  (fun i =>
                    (Nat.lor _A (Nat.shiftLeft 1 v)).testBit i=true)).card =
                  _g := by
              rw [hs,Finset.card_insert_of_notMem hvnot]
              change rem+(s.card+1)=_g
              change rem+1+s.card=_g at _cb
              omega
            have hh:=ih (Nat.lor _A (Nat.shiftLeft 1 v)) _hT
            simpa [FC._dB,hf] using hh
  apply hgo _g 0
  simp
private theorem _a6 (b r:Bool) :
  (if b then true else r) = (b || r) := by
 cases b <;> rfl
private theorem _bg (l : List Nat) (i : Nat) : FC._b l i = PB._b l i := by
  first
  | exact _U l i
  | rfl
  | induction l generalizing i with
    | nil =>
        cases i <;> simp [FC._b,PB._b]
    | cons a as_ ih =>
        cases i <;> simp_all [FC._b,PB._b]
private theorem _ic (n : Nat) : FC._w n = PB._w n := by
 first
 | exact _aL n
 | rfl
 | simp [FC._w,PB._w]
private theorem _gg : ∀ (bs : List Nat) (_bO : Nat) (pre : List Nat), pre.length = _bO → FC._a1 _bO bs = (PB._m bs.length _bO).map (fun i => Nat.xor (PB._b (pre ++ bs) i) (Nat.shiftLeft 1 i)) := by
  intro bs
  induction bs with
  | nil =>
      intro _bO pre hp
      simp [FC._a1,PB._m]
  | cons b bs ih =>
      intro _bO pre hp
      have _cc : (pre ++ [b]).length = _bO + 1 := by simp [hp]
      have hget : PB._b (pre ++ (b :: bs)) _bO = b := by
        have hle : pre.length ≤ _bO := by omega
        rw [PB._e6 pre (b :: bs) _bO hle]
        simp [hp,PB._b]
      simp only [List.length_cons,FC._a1,
        PB._m,List.map_cons,hget,
        ih (_bO+1) (pre ++ [b]) _cc,List.append_assoc,
        List.singleton_append]
theorem _dU (below : List Nat) : FC._a1 0 below = (PB._m below.length 0).map (fun i => Nat.xor (PB._b below i) (Nat.shiftLeft 1 i)) := by
  simpa using _gg below 0 [] rfl
private theorem _gh (full x ltx outx : Nat) (below _s outL : List Nat) : ∀ rem y, FC._cS full x ltx outx below _s outL rem y = ((PB._m rem y).any fun z => Nat.beq ltx (PB._b _s z) && PB._D below (Nat.land outx (Nat.xor full (PB._b outL z))) && PB._D below (Nat.land (PB._b outL z) (Nat.xor full outx))) := by
  intro rem
  induction rem with
  | zero =>
      intro y
      simp [FC._cS,PB._m]
  | succ rem ih =>
      intro y
      simp only [FC._cS,PB._m,
        List.any_cons,_a6,ih,_ck,_bg]
private theorem _gi (full _g : Nat) (below _s outL : List Nat) : ∀ rem x, FC._cq full _g below _s outL rem x = ((PB._m rem x).any fun z => FC._cS full z (PB._b _s z) (PB._b outL z) below _s outL (_g - (z + 1)) (z + 1)) := by
  intro rem
  induction rem with
  | zero =>
      intro x
      simp [FC._cq,PB._m]
  | succ rem ih =>
      intro x
      simp only [FC._cq,PB._m,
        List.any_cons,_a6,ih,_bg]
theorem _g5 (full _g : Nat) (below _s outL : List Nat) : FC._cq full _g below _s outL _g 0 = ((PB._m _g 0).any fun x => (PB._m (_g - (x + 1)) (x + 1)).any fun y => Nat.beq (PB._b _s x) (PB._b _s y) && PB._D below (Nat.land (PB._b outL x) (Nat.xor full (PB._b outL y))) && PB._D below (Nat.land (PB._b outL y) (Nat.xor full (PB._b outL x)))) := by
  simp only [_gi,_gh]
private theorem _gj (full x ltx outx : Nat) (below _s outL incL : List Nat) : ∀ rem y, FC._cT full x ltx outx below _s outL incL rem y = ((PB._m rem y).any fun z => Nat.beq (PB._b incL z) 6 && Nat.beq outx (PB._b outL z) && PB._D below (Nat.land ltx (Nat.xor full (PB._b _s z))) && PB._D below (Nat.land (PB._b _s z) (Nat.xor full ltx))) := by
  intro rem
  induction rem with
  | zero =>
      intro y
      simp [FC._cT,PB._m]
  | succ rem ih =>
      intro y
      simp only [FC._cT,PB._m,
        List.any_cons,_a6,ih,_ck,_bg]
private theorem _gk (full n : Nat) (below _s outL incL : List Nat) : ∀ rem x, FC._bC full n below _s outL incL rem x = ((PB._m rem x).any fun z => Nat.beq (PB._b incL z) 6 && FC._cT full z (PB._b _s z) (PB._b outL z) below _s outL incL (n - (z + 1)) (z + 1)) := by
  intro rem
  induction rem with
  | zero =>
      intro x
      simp [FC._bC,PB._m]
  | succ rem ih =>
      intro x
      simp only [FC._bC,PB._m,
        List.any_cons,_a6,ih,_bg]
theorem _d4 (full n : Nat) (below _s outL incL : List Nat) : FC._bC full n below _s outL incL n 0 = ((PB._m n 0).any fun x => Nat.beq (PB._b incL x) 6 && (PB._m (n - (x + 1)) (x + 1)).any fun y => Nat.beq (PB._b incL y) 6 && Nat.beq (PB._b outL x) (PB._b outL y) && PB._D below (Nat.land (PB._b _s x) (Nat.xor full (PB._b _s y))) && PB._D below (Nat.land (PB._b _s y) (Nat.xor full (PB._b _s x)))) := by
  simp only [_gk,_gj]
private theorem _g6 (sm : Nat) : ∀ (l : List Nat) (w : Nat) (pre : List Nat), pre.length = w → FC._bq sm w l = ((PB._m l.length w).all fun z => if Nat.beq (Nat.land (Nat.shiftRight sm z) 1) 1 then true else Nat.beq (Nat.land (PB._b (pre ++ l) z) sm) sm) := by
  intro l
  induction l with
  | nil =>
      intro w pre hp
      simp [FC._bq,PB._m]
  | cons a rest ih =>
      intro w pre hp
      have _cc : (pre ++ [a]).length = w + 1 := by simp [hp]
      have hget : PB._b (pre ++ (a :: rest)) w = a := by
        have hle : pre.length ≤ w := by omega
        rw [PB._e6 pre (a :: rest) w hle]
        simp [hp,PB._b]
      simp only [List.length_cons,FC._bq,
        PB._m,List.all_cons,hget,
        ih (w+1) (pre ++ [a]) _cc,List.append_assoc,
        List.singleton_append]
private theorem _gG (sm : Nat) (_s : List Nat) : FC._bq sm 0 _s = ((PB._m _s.length 0).all fun w => if Nat.beq (Nat.land (Nat.shiftRight sm w) 1) 1 then true else Nat.beq (Nat.land (PB._b _s w) sm) sm) := by
  simpa using _g6 sm _s 0 [] rfl
private theorem _g7 (n : Nat) (_s : List Nat) : ∀ rem sm, FC._bQ n _s rem sm = ((PB._m rem sm).any fun z => Nat.ble (PB._w z + 1) n && FC._bq z 0 _s) := by
  intro rem
  induction rem with
  | zero =>
      intro sm
      simp [FC._bQ,PB._m]
  | succ rem ih =>
      intro sm
      simp only [FC._bQ,PB._m,
        List.any_cons,_a6,ih,_ic]
theorem _gl (_s : List Nat) (_n : Nat) : FC._bQ _s.length _s _n 1 = ((PB._m _n 1).any fun sm => Nat.ble (PB._w sm + 1) _s.length && (PB._m _s.length 0).all fun w => if Nat.beq (Nat.land (Nat.shiftRight sm w) 1) 1 then true else Nat.beq (Nat.land (PB._b _s w) sm) sm) := by
  simp only [_g7,_gG]
private theorem _fp (t : Nat) : ∀ rem i, FC._cj t rem i = (PB._m rem i).filter (fun j => Nat.beq (Nat.land (Nat.shiftRight t j) 1) 1) := by
  intro rem
  induction rem with
  | zero =>
      intro i
      simp [FC._cj,PB._m]
  | succ rem ih =>
      intro i
      simp only [FC._cj,PB._m,
        List.filter_cons,ih]
private theorem _gH (k:Nat) (_s outL:List Nat) :
  ∀ l,
   FC._ht k _s outL l =
    (l.any fun c =>
     Nat.beq (Nat.land (Nat.shiftRight (PB._b _s c) k) 1) 1 ||
     Nat.beq (Nat.land (Nat.shiftRight (PB._b outL c) k) 1) 1) := by
 intro l
 induction l with
 | nil => simp [FC._ht]
 | cons c cs ih =>
   simp only [FC._ht,List.any_cons,ih,Bool.or_assoc,
    _bg]
private theorem _gm (a k : Nat) (arr : List Nat) : ∀ l, FC._dn a k arr l = (l.any fun b => !Nat.beq b a && Nat.beq (Nat.land (Nat.shiftRight (PB._b arr b) k) 1) 0) := by
  intro l
  induction l with
  | nil => simp [FC._dn]
  | cons b bs ih =>
      simp only [FC._dn,List.any_cons,ih,_bg]
private theorem _fW (k : Nat) (_s outL arr tEls : List Nat) : ∀ l, FC._b8 k _s outL arr tEls l = (l.any fun a => Nat.beq (Nat.land (Nat.shiftRight (PB._b _s a) k) 1) 0 && Nat.beq (Nat.land (Nat.shiftRight (PB._b outL a) k) 1) 0 && (tEls.any fun b => !Nat.beq b a && Nat.beq (Nat.land (Nat.shiftRight (PB._b arr b) k) 1) 0)) := by
  intro l
  induction l with
  | nil => simp [FC._b8]
  | cons a as_ ih =>
      simp only [FC._b8,List.any_cons,ih,
        _gm,_bg]
private theorem _eX
  (t:Nat) (_s outL arr tEls:List Nat) :
  ∀ rem k,
   FC._bs t _s outL arr tEls rem k =
    ((PB._m rem k).any fun z =>
     Nat.beq (Nat.land (Nat.shiftRight t z) 1) 0 &&
     (tEls.any fun c =>
      Nat.beq (Nat.land (Nat.shiftRight (PB._b _s c) z) 1) 1 ||
      Nat.beq (Nat.land (Nat.shiftRight (PB._b outL c) z) 1) 1) &&
     (tEls.any fun a =>
      Nat.beq (Nat.land (Nat.shiftRight (PB._b _s a) z) 1) 0 &&
      Nat.beq (Nat.land (Nat.shiftRight (PB._b outL a) z) 1) 0 &&
      (tEls.any fun b =>
       !Nat.beq b a &&
       Nat.beq (Nat.land (Nat.shiftRight (PB._b arr b) z) 1) 0))) := by
 intro rem
 induction rem with
 | zero =>
   intro k
   simp [FC._bs,PB._m]
 | succ rem ih =>
   intro k
   simp only [FC._bs,PB._m,
    List.any_cons,_a6,ih,_gH,
    _fW]
theorem _gI (n _g _n:Nat) (_s outL trs:List Nat) :
  FC._cx n _g _n _s outL trs =
   (trs.any fun t =>
    if !Nat.beq (Nat.land t _n) t then false
    else
     let tEls := (PB._m _g 0).filter fun i =>
      Nat.beq (Nat.land (Nat.shiftRight t i) 1) 1
     let hasLt := (PB._m n 0).any fun k =>
      Nat.beq (Nat.land (Nat.shiftRight t k) 1) 0 &&
      (tEls.any fun c =>
       Nat.beq (Nat.land (Nat.shiftRight (PB._b _s c) k) 1) 1 ||
       Nat.beq (Nat.land (Nat.shiftRight (PB._b outL c) k) 1) 1) &&
      (tEls.any fun a =>
       Nat.beq (Nat.land (Nat.shiftRight (PB._b _s a) k) 1) 0 &&
       Nat.beq (Nat.land (Nat.shiftRight (PB._b outL a) k) 1) 0 &&
       (tEls.any fun b =>
        !Nat.beq b a &&
        Nat.beq (Nat.land (Nat.shiftRight (PB._b _s b) k) 1) 0))
     let hasGt := (PB._m n 0).any fun k =>
      Nat.beq (Nat.land (Nat.shiftRight t k) 1) 0 &&
      (tEls.any fun c =>
       Nat.beq (Nat.land (Nat.shiftRight (PB._b _s c) k) 1) 1 ||
       Nat.beq (Nat.land (Nat.shiftRight (PB._b outL c) k) 1) 1) &&
      (tEls.any fun a =>
       Nat.beq (Nat.land (Nat.shiftRight (PB._b _s a) k) 1) 0 &&
       Nat.beq (Nat.land (Nat.shiftRight (PB._b outL a) k) 1) 0 &&
       (tEls.any fun b =>
        !Nat.beq b a &&
        Nat.beq (Nat.land (Nat.shiftRight (PB._b outL b) k) 1) 0))
     !(hasLt && hasGt)) := by
 induction trs with
 | nil =>
   simp [FC._cx]
 | cons t ts ih =>
   simp only [FC._cx,List.any_cons,ih,
    _fp,_eX]
   split <;> simp_all [_a6]
theorem _fq (perm : List Nat) (u v : Nat) (_ab : perm.Nodup) (hu : u ∈ perm) (hv : v ∈ perm) (hne : u ≠ v) : PB._v u v perm = true ∨ PB._v v u perm = true := by
 rcases List.append_of_mem hv with ⟨pre,suf,rfl⟩
 rcases List.mem_append.mp hu with hpre | hsuf
 ·left
  exact (PB._bU u v pre suf _ab).2 hpre
 ·have hus : u ∈ suf := by
   simpa [hne,Ne.symm hne] using hsuf
  rcases List.append_of_mem hus with ⟨s1,s2,hs⟩
  subst suf
  have hn : ((pre ++ v :: s1) ++ u :: s2).Nodup := by
   simpa [List.append_assoc] using _ab
  right
  have hb :=
   (PB._bU
    v u (pre ++ v :: s1) s2 hn).2
    (by simp)
  simpa [List.append_assoc] using hb
theorem _da (_g full : Nat) (below _s outL incL req0 : List Nat) (perm : List Nat) (hreq_len : req0.length = _g) (hreq_lt : ∀ v < _g, PB._b req0 v < Nat.shiftLeft 1 _g) (_bj : perm ∈ (PB._aV _g _g req0 0).filter (PB._aW full below _s outL)) : perm ∈ FC._aV _g _g (FC._af false full _g below _s outL incL _g 0 req0) 0 := by
 rcases List.mem_filter.mp _bj with ⟨htopo,hdef⟩
 rcases (PB._dL _g req0 perm).1 htopo with
  ⟨_cc,_ab,hmem_bound,horder⟩
 have hdefects :=
  (PB._ey
   full below _s outL perm _ab).1 hdef
 have _it : perm.toFinset ⊆ Finset.range _g := by
  intro x hx
  exact Finset.mem_range.mpr (hmem_bound x (List.mem_toFinset.mp hx))
 have _ga : perm.toFinset.card = _g := by
  rw [List.toFinset_card_of_nodup _ab,_cc]
 have heq : perm.toFinset = Finset.range _g := by
  apply Finset.eq_of_subset_of_card_le _it
  simpa [_ga]
 have hall : ∀ x < _g, x ∈ perm := by
  intro x hx
  apply List.mem_toFinset.mp
  rw [heq]
  exact Finset.mem_range.mpr hx
 have _b6:=_c8 false full _g
  below _s outL incL req0 hreq_len
 rw [_iz]
 apply (PB._dL _g _ perm).2
 refine ⟨_cc,_ab,hmem_bound, ?_⟩
 intro x y hy _dY
 have hfast :
   (FC._b
    (FC._af false full _g
     below _s outL incL _g 0 req0) y).testBit x = true := by
  simpa only [_U] using _dY
 have hnew:=(_b6.2 y hy x).1 hfast
 simp [_U,_aL,_ck] at hnew
 rcases hnew with hold | ⟨hx,hne,_be,hbad⟩
 ·exact horder x y hy hold
 ·have hnot : PB._v y x perm ≠ true := by
   intro hbefore
   have hgood:=hdefects y x hbefore _be
   simp [_U,_aL,_ck] at hgood
   rcases hgood with ⟨hlarge,hnchain1,hnchain2⟩
   rcases hbad with hsmall | hchain1 | hchain2
   ·omega
   ·have hf:=hnchain1 hchain1.1
    simp [hchain1.2] at hf
   ·have hf:=hnchain2 hchain2.1
    simp [hchain2.2] at hf
  rcases _fq perm y x _ab
    (hall y hy) (hall x hx) hne with hb | hb
  ·exact False.elim (hnot hb)
  ·exact hb
theorem _d1 (leafKind rB s0 s1 s2 : Nat) (below outL incL trs : List Nat) (gpsBool : List (List Nat)) (perm_true : List Nat) (hbool : PB._ap leafKind rB s0 s1 s2 below outL incL trs = some gpsBool) (_bj : perm_true ∈ gpsBool) : ∃ gpsFast, FC._ap leafKind rB s0 s1 s2 below outL incL trs = some gpsFast ∧ perm_true ∈ gpsFast := by
 unfold PB._ap at hbool
 unfold FC._ap
 try dsimp only at hbool ⊢
 have hm0:FC._ec=PB._ec:=rfl
 rw [hm0,_U,_U]
 cases hc0:((Nat.beq leafKind 3 || Nat.beq leafKind 4 || Nat.beq leafKind 5) &&
   !PB._ec leafKind (PB._b incL 0)
    (PB._b incL 1))
 ·simp only [hc0,Bool.false_ne_true,if_false] at hbool ⊢
  try dsimp only at hbool ⊢
  set n:=below.length
  set _g:=if Nat.beq rB 0 then s0 else if Nat.beq rB 1 then s0+s1 else s0+s1+s2
  set full:=(Nat.shiftLeft 1 n) - 1
  set _n:=(Nat.shiftLeft 1 _g) - 1
  set _s:=(PB._m n 0).map fun i =>
   Nat.xor (PB._b below i) (Nat.shiftLeft 1 i)
  have hlt_eq:FC._a1 0 below=_s:=_dU below
  have hlt_len : _s.length = n := by
   simp [_s,PB._df]
  rw [hlt_eq]
  have hvg1:FC._cq full _g below _s outL _g 0 =
    ((PB._m _g 0).any fun x =>
     (PB._m (_g - (x+1)) (x+1)).any fun y =>
      Nat.beq (PB._b _s x) (PB._b _s y) &&
      PB._D below
       (Nat.land (PB._b outL x)
        (Nat.xor full (PB._b outL y))) &&
      PB._D below
       (Nat.land (PB._b outL y)
        (Nat.xor full (PB._b outL x)))) :=
   _g5 full _g below _s outL
  have hvg2:=_d4 full n below _s outL incL
  have hind:FC._bQ n _s _n 1 =
    ((PB._m _n 1).any fun sm =>
     Nat.ble (PB._w sm+1) n &&
     (PB._m n 0).all fun w =>
      if Nat.beq (Nat.land (Nat.shiftRight sm w) 1) 1 then true
      else Nat.beq (Nat.land (PB._b _s w) sm) sm) := by
   rw [← hlt_len]
   exact _gl _s _n
  have htr:=_gI n _g _n _s outL trs
  rw [hvg1,hvg2,hind,htr]
  cases c1:((PB._m _g 0).any fun x =>
   (PB._m (_g - (x+1)) (x+1)).any fun y =>
    Nat.beq (PB._b _s x) (PB._b _s y) &&
    PB._D below
     (Nat.land (PB._b outL x)
      (Nat.xor full (PB._b outL y))) &&
    PB._D below
     (Nat.land (PB._b outL y)
      (Nat.xor full (PB._b outL x))))
  ·simp only [c1,Bool.false_ne_true,if_false] at hbool ⊢
   cases c2:((PB._m n 0).any fun x =>
    Nat.beq (PB._b incL x) 6 &&
    (PB._m (n - (x+1)) (x+1)).any fun y =>
     Nat.beq (PB._b incL y) 6 &&
     Nat.beq (PB._b outL x) (PB._b outL y) &&
     PB._D below
      (Nat.land (PB._b _s x)
       (Nat.xor full (PB._b _s y))) &&
     PB._D below
      (Nat.land (PB._b _s y)
       (Nat.xor full (PB._b _s x))))
   ·simp only [c2,Bool.false_ne_true,if_false] at hbool ⊢
    cases c3:((PB._m _n 1).any fun sm =>
     Nat.ble (PB._w sm+1) n &&
     (PB._m n 0).all fun w =>
      if Nat.beq (Nat.land (Nat.shiftRight sm w) 1) 1 then true
      else Nat.beq (Nat.land (PB._b _s w) sm) sm)
    ·simp only [c3,Bool.false_ne_true,if_false] at hbool ⊢
     cases c4:(trs.any fun t =>
      if !Nat.beq (Nat.land t _n) t then false
      else
       let tEls := (PB._m _g 0).filter fun i =>
        Nat.beq (Nat.land (Nat.shiftRight t i) 1) 1
       let hasLt := (PB._m n 0).any fun k =>
        Nat.beq (Nat.land (Nat.shiftRight t k) 1) 0 &&
        (tEls.any fun c =>
         Nat.beq (Nat.land (Nat.shiftRight (PB._b _s c) k) 1) 1 ||
         Nat.beq (Nat.land (Nat.shiftRight (PB._b outL c) k) 1) 1) &&
        (tEls.any fun a =>
         Nat.beq (Nat.land (Nat.shiftRight (PB._b _s a) k) 1) 0 &&
         Nat.beq (Nat.land (Nat.shiftRight (PB._b outL a) k) 1) 0 &&
         (tEls.any fun b =>
          !Nat.beq b a &&
          Nat.beq (Nat.land (Nat.shiftRight (PB._b _s b) k) 1) 0))
       let hasGt := (PB._m n 0).any fun k =>
        Nat.beq (Nat.land (Nat.shiftRight t k) 1) 0 &&
        (tEls.any fun c =>
         Nat.beq (Nat.land (Nat.shiftRight (PB._b _s c) k) 1) 1 ||
         Nat.beq (Nat.land (Nat.shiftRight (PB._b outL c) k) 1) 1) &&
        (tEls.any fun a =>
         Nat.beq (Nat.land (Nat.shiftRight (PB._b _s a) k) 1) 0 &&
         Nat.beq (Nat.land (Nat.shiftRight (PB._b outL a) k) 1) 0 &&
         (tEls.any fun b =>
          !Nat.beq b a &&
          Nat.beq (Nat.land (Nat.shiftRight (PB._b outL b) k) 1) 0))
       !(hasLt && hasGt))
     ·simp only [c4,Bool.false_ne_true,if_false] at hbool ⊢
      try dsimp only at hbool ⊢
      rw [_ge]
      set req0:=PB._az rB s0 s1 s2 _g below
      cases c5:((PB._aV _g _g req0 0).filter
        (PB._aW full below _s outL)).isEmpty
      ·simp only [c5,Bool.false_ne_true,if_false] at hbool
       injection hbool with hgps
       rw [← hgps] at _bj
       have hmFast :=
        _da _g full below _s outL incL
         req0 perm_true
         (PB._gN rB s0 s1 s2 _g below)
         (PB._fL rB s0 s1 s2 _g below)
         _bj
       set gpsFast:=FC._aV _g _g
        (FC._af false full _g below _s outL incL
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
theorem _gn (D z : Nat) (prs : List (Nat × Nat × Nat)) (acc : Nat) : FC._ac D z prs acc = PB._ac D z prs acc := by
 induction prs generalizing acc with
 | nil =>
   rfl
 | cons a ps ih =>
   rcases a with ⟨u,vBit,w3⟩
   simp only [FC._ac,PB._ac]
   exact ih _
theorem _g8 (D : Nat) (prs : List (Nat × Nat × Nat)) (phiHist : List Nat) (ps : List (Nat × Nat × Nat)) (pA : Nat) : FC._aD D prs phiHist ps pA = pA + FC._aD D prs phiHist ps 0 := by
 induction ps generalizing pA with
 | nil =>
   simp [FC._aD]
 | cons a ps ih =>
   rcases a with ⟨off,z,wz⟩
   simp only [FC._aD]
   rw [ih (pA+FC._b phiHist off +
    wz * FC._ac D z prs 0)]
   rw [ih (0+FC._b phiHist off +
    wz * FC._ac D z prs 0)]
   omega
theorem _fX (pre : List Nat) (x : Nat) (suf : List Nat) : FC._b (pre ++ x :: suf) pre.length = x := by
 induction pre with
 | nil =>
   simp [FC._b]
 | cons a pre ih =>
   simpa [FC._b] using ih
theorem _go
    (pd:Nat) (prePhi:List Nat) (hist:List PB._bK)
    (_bj:pd ∈ hist.map (fun h => h.mask)) :
    let p := FC._c3 pd prePhi.length
      (hist.map (fun h => (h.mask,h.w)))
    (p.2,FC._b (prePhi ++ hist.map (fun h => h.phi)) p.1) =
      PB._bv pd hist := by
  induction hist generalizing prePhi with
  | nil =>
      simp at _bj
  | cons h hs ih =>
      cases heq:Nat.beq h.mask pd with
      | true =>
          simp only [List.map_cons,FC._c3,
            PB._bv,heq, ↓reduceIte,Prod.fst,Prod.snd]
          rw [_fX]
      | false =>
          have hne : h.mask ≠ pd := by
            intro _bR
            simp [_bR] at heq
          have hmem' : pd ∈ hs.map (fun h => h.mask) := by
            simp only [List.map_cons,List.mem_cons] at _bj
            rcases _bj with hm | hm
            · exact (hne hm.symm).elim
            · exact hm
          have ht:=ih (prePhi ++ [h.phi]) hmem'
          simpa only [List.map_cons,FC._c3,
            PB._bv,heq,Bool.false_eq_true, ↓reduceIte,
            List.length_append,List.length_singleton,List.append_assoc,
            List.singleton_append] using ht
theorem _hP
    (pd:Nat) (hist:List PB._bK)
    (_bj:pd ∈ hist.map (fun h => h.mask)) :
    let p := FC._c3 pd 0 (hist.map (fun h => (h.mask, h.w)))
    (p.2,FC._b (hist.map (fun h => h.phi)) p.1) =
      PB._bv pd hist := by
  simpa using _go pd [] hist _bj
theorem _jj (_n : Nat) (outL ds : List Nat) (wHist : List (Nat × Nat)) (acc : List FC._gQ) : FC._by _n outL ds wHist acc = acc.reverse ++ FC._by _n outL ds wHist [] := by
 induction ds generalizing wHist acc with
 | nil =>
   simp [FC._by]
 | cons D ds ih =>
   cases h:FC._dC D wHist 0 outL 0 [] with
   | mk wD preds =>
     let pd : FC._gQ :=
      {mask:=D
       isBCol:=Nat.beq (Nat.land D _n) _n
       w:=wD
       preds:=preds }
     simp only [FC._by,h]
     change
      FC._by _n outL ds ((D,wD) :: wHist)
        (pd :: acc) =
       acc.reverse ++
        FC._by _n outL ds ((D,wD) :: wHist)
         [pd]
     rw [ih ((D,wD) :: wHist) (pd :: acc),
       ih ((D,wD) :: wHist) [pd]]
     simp [List.reverse_cons,List.append_assoc]
theorem _hQ (pre ds : List Nat) (D z : Nat) (hd_sorted : (pre ++ D :: ds).Pairwise (· < ·)) (hd_pred : Nat.xor D (Nat.shiftLeft 1 z) = 0 ∨ Nat.xor D (Nat.shiftLeft 1 z) ∈ pre ++ D :: ds) (_dY : D.testBit z = true) : Nat.xor D (Nat.shiftLeft 1 z) ∈ (pre.reverse ++ [0]) := by
 have hlt:=OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z8 D z _dY
 have _f9:(D :: ds).Pairwise (· < ·) :=
  (List.pairwise_append.mp hd_sorted).2.1
 rcases hd_pred with _c0 | _bj
 ·apply List.mem_append.mpr
  right
  rw [_c0]
  simp
 ·rcases List.mem_append.mp _bj with hp | ht
  ·apply List.mem_append.mpr
   left
   simpa using hp
  ·rcases List.mem_cons.mp ht with heq | ht
   ·omega
   ·have hgt:=(List.pairwise_cons.mp _f9).1 _ ht
    omega
theorem _iA
    (D:Nat) (prs:List (Nat × Nat × Nat))
    (hist:List PB._bK)
    (z0:Nat) (os:List Nat) (wA:Nat) (acc:List (Nat × Nat × Nat))
    (hpred:∀ i < os.length,
      D.testBit (z0+i)=true →
      Nat.land D (PB._b os i)=0 →
      Nat.xor D (Nat.shiftLeft 1 (z0+i)) ∈ hist.map (fun h => h.mask)) :
    let r := FC._dC D (hist.map (fun h => (h.mask, h.w))) z0 os wA acc
    (r.1,FC._aD D prs (hist.map (fun h => h.phi)) r.2 0) =
      (PB._C z0 os).foldl (fun (wP:Nat × Nat) (t:Nat × Nat × Nat) =>
        let (wAcc, pAcc) := wP
        let (z, zBit, outZ) := t
        if !Nat.beq (Nat.land D zBit) 0 && Nat.beq (Nat.land D outZ) 0 then
          let pd := Nat.xor D zBit
          let (wz, phz) := PB._bv pd hist
          let ew := PB._ac D z prs 0
          (wAcc+wz,pAcc+phz+wz * ew)
        else (wAcc,pAcc))
        (wA, FC._aD D prs (hist.map (fun h => h.phi)) acc 0) := by
  induction os generalizing z0 wA acc with
  | nil => rfl
  | cons outZ os ih =>
    have _f9:∀ i < os.length,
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
    cases _f7:(!Nat.beq (Nat.land D (Nat.shiftLeft 1 z0)) 0 &&
        Nat.beq (Nat.land D outZ) 0) with
    | false =>
      simpa only [FC._dC,PB._C,
        List.foldl_cons,_f7,Bool.false_eq_true, ↓reduceIte] using
        (ih (z0+1) wA acc _f9)
    | true =>
      have _dY : D.testBit z0 = true := by
        cases hb:D.testBit z0 with
        | false =>
          have hz:Nat.land D (Nat.shiftLeft 1 z0)=0 :=
            (OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z7 D z0).2 hb
          have hn : (!Nat.beq (Nat.land D (Nat.shiftLeft 1 z0)) 0) = true := by
            have hh:=_f7
            simp only [Bool.and_eq_true] at hh
            exact hh.1
          rw [hz] at hn
          cases hn
        | true => rfl
      have _jb : Nat.land D outZ = 0 := by
        have hh:=_f7
        simp only [Bool.and_eq_true] at hh
        exact Nat.eq_of_beq_eq_true hh.2
      have _bj:Nat.xor D (Nat.shiftLeft 1 z0) ∈
          hist.map (fun h => h.mask) := by
        have hm := hpred 0 (by simp) (by simpa using _dY)
          (by simpa [PB._b] using _jb)
        simpa using hm
      cases _kF:FC._c3
          (Nat.xor D (Nat.shiftLeft 1 z0)) 0
          (hist.map (fun h => (h.mask,h.w))) with
      | mk off wz =>
        have hlookup :
            (wz,FC._b (hist.map (fun h => h.phi)) off) =
              PB._bv (Nat.xor D (Nat.shiftLeft 1 z0)) hist := by
          simpa only [_kF] using
            (_hP (Nat.xor D (Nat.shiftLeft 1 z0)) hist _bj)
        have _fN :
            FC._aD D prs (hist.map (fun h => h.phi))
                ((off,z0,wz) :: acc) 0 =
              FC._aD D prs (hist.map (fun h => h.phi)) acc 0 +
                FC._b (hist.map (fun h => h.phi)) off +
                wz * PB._ac D z0 prs 0 := by
          rw [FC._aD,_g8,
            _gn]
          omega
        have hi:=ih (z0+1) (wA+wz) ((off,z0,wz) :: acc) _f9
        rw [_fN] at hi
        simpa only [FC._dC,PB._C,
          List.foldl_cons,_f7, ↓reduceIte,_kF,
          ← hlookup] using hi
def _b1
  (f:Bool → Nat → Nat → Bool) (prs:List (Nat × Nat × Nat)) :
  List FC._gQ → List Nat → Bool
 | [],_ => true
 | pd :: rest,phiHist =>
  let pD := FC._aD pd.mask prs phiHist pd.preds 0
  f pd.isBCol pd.w pD && _b1 f prs rest (pD :: phiHist)
theorem _id (twoW : Nat) (prs : List (Nat × Nat × Nat)) (pds : List FC._gQ) (phiHist : List Nat) : _b1 (fun b w p => if !b then true else Nat.ble p (twoW * w)) prs pds phiHist = FC._fh twoW prs pds phiHist := by
  induction pds generalizing phiHist with
  | nil => rfl
  | cons pd rest ih =>
    simp only [_b1,FC._fh,ih]
theorem _hB (mode : Nat) (prs : List (Nat × Nat × Nat)) (pds : List FC._gQ) (phiHist : List Nat) : _b1 (fun b w p => if !b then true else if Nat.beq mode 0 then Nat.ble p (2 * w) else if Nat.beq mode 1 then Nat.ble w p else Nat.ble w p && Nat.ble p (2 * w)) prs pds phiHist = FC._cJ mode prs pds phiHist := by
  induction pds generalizing phiHist with
  | nil => rfl
  | cons pd rest ih =>
    simp only [_b1,FC._cJ,ih]
theorem _fP (_n : Nat) (outL : List Nat) (f : Bool → Nat → Nat → Bool) (prs : List (Nat × Nat × Nat)) (ds : List Nat) : ∀ (pre : List Nat) (hist : List PB._bK), hist.map (fun h => h.mask) = pre.reverse ++ [0] → (pre ++ ds).Pairwise (· < ·) → (∀ D ∈ pre ++ ds, ∀ z < outL.length, D.testBit z = true → Nat.land D (PB._b outL z) = 0 → Nat.xor D (Nat.shiftLeft 1 z) = 0 ∨ Nat.xor D (Nat.shiftLeft 1 z) ∈ pre ++ ds) → (hist.all (fun h => f (Nat.beq (Nat.land h.mask _n) _n) h.w h.phi) && _b1 f prs (FC._by _n outL ds (hist.map (fun h => (h.mask, h.w))) []) (hist.map (fun h => h.phi))) = (PB._aM (PB._C 0 outL) prs ds hist).all (fun h => f (Nat.beq (Nat.land h.mask _n) _n) h.w h.phi) := by
  induction ds with
  | nil =>
    intro pre hist hmasks hsorted hpred
    simp only [FC._by,List.reverse_nil,_b1,
      PB._aM,Bool.and_true]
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
        (_hQ pre ds D i hsorted
          (hpred D hcur i hi (by simpa using hb) hz) (by simpa using hb))
    have _fN:=_iA D prs hist 0 outL 0 [] hlocal
    cases hr:FC._dC D
        (hist.map (fun h => (h.mask,h.w))) 0 outL 0 [] with
    | mk w ps =>
      cases hf:(PB._C 0 outL).foldl
          (fun (wA,pA) (z,zBit,outZ) =>
            if !Nat.beq (Nat.land D zBit) 0 && Nat.beq (Nat.land D outZ) 0 then
              let pd := Nat.xor D zBit
              let (wz, phz) := PB._bv pd hist
              let ew := PB._ac D z prs 0
              (wA+wz,pA+phz+wz * ew)
            else (wA,pA)) (0,0) with
      | mk w' p' =>
        have heq :
            (w,FC._aD D prs
              (hist.map (fun h => h.phi)) ps 0) = (w', p') := by
          simpa only [hr,hf,FC._aD] using _fN
        have hw:w=w' := congrArg Prod.fst heq
        have hp:FC._aD D prs
            (hist.map (fun h => h.phi)) ps 0=p' := congrArg Prod.snd heq
        subst w'
        subst p'
        let hist' : List PB._bK :=
          { mask:=D,w:=w,
            phi:=FC._aD D prs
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
        simp only [FC._by,hr]
        rw [_jj]
        simp only [List.reverse_cons,List.reverse_nil,List.nil_append,
          List.cons_append,_b1,PB._aM,hf]
        simpa only [hist',List.map_cons,List.all_cons,Bool.and_assoc,
          Bool.and_left_comm,Bool.and_comm] using hi
theorem _db (_n : Nat) (hbr : 0 < _n) (outL dlist : List Nat) (hd_sorted : dlist.Pairwise (· < ·)) (hd_pos : ∀ D ∈ dlist, 0 < D) (hd_pred : ∀ D ∈ dlist, ∀ z < outL.length, D.testBit z = true → Nat.land D (PB._b outL z) = 0 → Nat.xor D (Nat.shiftLeft 1 z) = 0 ∨ Nat.xor D (Nat.shiftLeft 1 z) ∈ dlist) (x y mode : Nat) : FC._p (FC._by _n outL dlist [(0, 1)] []) x y mode = PB._p _n (PB._C 0 outL) dlist x y mode := by
 let f : Bool → Nat → Nat → Bool := fun b w p =>
  if !b then true
  else if Nat.beq mode 0 then Nat.ble p (2 * w)
  else if Nat.beq mode 1 then Nat.ble w p
  else Nat.ble w p && Nat.ble p (2 * w)
 have hg:=_fP _n outL f
  [(x,Nat.shiftLeft 1 y,3)] dlist []
  [{ mask:=0,w:=1,phi:=0 }]
  (by rfl)
  (by simpa using hd_sorted)
  (by simpa using hd_pred)
 have _c0 : Nat.beq 0 _n = false := by
  cases hz:Nat.beq 0 _n with
  | false => rfl
  | true =>
   have heq:0=_n:=Nat.eq_of_beq_eq_true hz
   omega
 dsimp only [f] at hg
 rw [_hB] at hg
 simpa [FC._p,
  PB._p,_c0] using hg
theorem _ie (_n twoW : Nat) (hbr : 0 < _n) (outL dlist : List Nat) (hd_sorted : dlist.Pairwise (· < ·)) (hd_pos : ∀ D ∈ dlist, 0 < D) (hd_pred : ∀ D ∈ dlist, ∀ z < outL.length, D.testBit z = true → Nat.land D (PB._b outL z) = 0 → Nat.xor D (Nat.shiftLeft 1 z) = 0 ∨ Nat.xor D (Nat.shiftLeft 1 z) ∈ dlist) (prs : List (Nat × Nat × Nat)) : FC._fh twoW prs (FC._by _n outL dlist [(0, 1)] []) [0] = ((PB._aM (PB._C 0 outL) prs dlist [{ mask := 0, w := 1, phi := 0 }]).all fun h => if !Nat.beq (Nat.land h.mask _n) _n then true else Nat.ble h.phi (twoW * h.w)) := by
  let f : Bool → Nat → Nat → Bool := fun b w p =>
    if !b then true else Nat.ble p (twoW * w)
  have hg:=_fP _n outL f prs dlist []
    [{ mask:=0,w:=1,phi:=0 }]
    (by rfl)
    (by simpa using hd_sorted)
    (by simpa using hd_pred)
  have _c0 : Nat.beq 0 _n = false := by
    cases hz:Nat.beq 0 _n with
    | false => rfl
    | true =>
      have heq:0=_n:=Nat.eq_of_beq_eq_true hz
      omega
  dsimp only [f] at hg
  rw [_id] at hg
  simpa [_c0] using hg
theorem _es (k s : Nat) (acc : List Nat) : FC._aP k s acc = PB._aP k s acc := by
 induction k generalizing s acc with
 | zero =>
   rfl
 | succ k ih =>
   simp only [FC._aP,PB._aP,ih]
theorem _iY (u v : Nat) (ps : List (Nat × Nat)) : FC._cG u v ps = PB._cG u v ps := by
 induction ps with
 | nil =>
   rfl
 | cons p ps ih =>
   cases p
   simp only [FC._cG,PB._cG,ih]
theorem _dc (perm below : List Nat) (_K : List (Nat × Nat)) (raw : List Nat) (sumW : Nat) (acc : List (Nat × Nat × Nat)) : FC._M perm below _K raw sumW acc = PB._M perm below _K raw sumW acc := by
 cases raw with
 | nil =>
   rfl
 | cons uv rest =>
   cases rest with
   | nil =>
     rfl
   | cons w rest =>
     simp only [FC._M,
      PB._M,_bL,
      _U,_iY,
      _dc perm below _K rest]
termination_by raw.length
theorem _fA (_g n _n : Nat) (below outL dlist : List Nat) (hbr : 0 < _n) (hd_sorted : dlist.Pairwise (· < ·)) (hd_pos : ∀ D ∈ dlist, 0 < D) (hd_pred : ∀ D ∈ dlist, ∀ z < outL.length, D.testBit z = true → Nat.land D (PB._b outL z) = 0 → Nat.xor D (Nat.shiftLeft 1 z) = 0 ∨ Nat.xor D (Nat.shiftLeft 1 z) ∈ dlist) (words : List Nat) : FC._V _g n below (FC._by _n outL dlist [(0, 1)] []) words = PB._V _g n _n below (PB._C 0 outL) dlist words := by
 induction words with
 | nil =>
   rfl
 | cons w ws ih =>
   simp only [FC._V,
    PB._V,_U,
    _db _n hbr outL dlist hd_sorted hd_pos hd_pred,
    ih]
theorem _gp (_n : Nat) (below outL dlist : List Nat) (hbr : 0 < _n) (hd_sorted : dlist.Pairwise (· < ·)) (hd_pos : ∀ D ∈ dlist, 0 < D) (hd_pred : ∀ D ∈ dlist, ∀ z < outL.length, D.testBit z = true → Nat.land D (PB._b outL z) = 0 → Nat.xor D (Nat.shiftLeft 1 z) = 0 ∨ Nat.xor D (Nat.shiftLeft 1 z) ∈ dlist) (_K : List (Nat × Nat)) (gps : List (List Nat)) (s : Nat) : FC._aA below (FC._by _n outL dlist [(0, 1)] []) _K gps s = PB._aA _n below (PB._C 0 outL) dlist _K gps s := by
 induction gps generalizing s with
 | nil =>
   rfl
 | cons perm rest ih =>
   simp only [FC._aA,PB._aA,
    _es,_dc,
    _ie _n _ hbr outL dlist hd_sorted hd_pos hd_pred,
    ih]
theorem _eY (rB s0 s1 s2 : Nat) (below outL incL pds tds : List Nat) (gps : List (List Nat)) (c : Nat) (hs0 : 1 ≤ s0) (hd_pred : ∀ D ∈ PB._ar below pds tds, ∀ z < outL.length, D.testBit z = true → Nat.land D (PB._b outL z) = 0 → Nat.xor D (Nat.shiftLeft 1 z) = 0 ∨ Nat.xor D (Nat.shiftLeft 1 z) ∈ PB._ar below pds tds) : FC._aH rB s0 s1 s2 below outL incL pds tds gps c = PB._aH rB s0 s1 s2 below outL incL pds tds gps c := by
 let _g := if Nat.beq rB 0 then s0 else if Nat.beq rB 1 then s0 + s1 else s0 + s1 + s2
 let _n := Nat.shiftLeft 1 _g - 1
 let ds := PB._ar below pds tds
 have hb : 1 ≤ _g := by
  dsimp [_g]
  split <;> (try split) <;> omega
 have hp : 2 ≤ 2 ^ _g := by
  calc
   2 = 2 ^ 1 := by decide
   _ ≤ 2 ^ _g := Nat.pow_le_pow_right (by omega) hb
 have hbr : 0 < _n := by
  dsimp [_n]
  rw [Nat.shiftLeft_eq]
  simp only [one_mul]
  omega
 have hprops:=PB._bP below pds tds
 have hsorted:ds.Pairwise (· < ·):=hprops.1
 have _dF:∀ D ∈ ds,0 < D:=hprops.2.1
 have hpred:∀ D ∈ ds, ∀ z < outL.length,
   D.testBit z=true → Nat.land D (PB._b outL z)=0 →
   Nat.xor D (Nat.shiftLeft 1 z)=0 ∨
    Nat.xor D (Nat.shiftLeft 1 z) ∈ ds:=hd_pred
 have hsingle :=
  _db _n hbr outL ds hsorted _dF hpred
 have hforced :=
  _fA _g below.length _n below outL ds hbr
   hsorted _dF hpred
 have _ei :=
  _gp _n below outL ds hbr hsorted _dF hpred
 dsimp only [_n,_g,ds,PB._ar] at hsingle hforced _ei
 simp only [FC._aH,PB._aH,
  _dS,_U,_aL,_ck,
  hsingle,_es,hforced,_ei]
set_option maxHeartbeats 0 in theorem _et (cfg : FC._T) (depth s1 s2 : Nat) (below outL incL pds trs tds : List Nat) (tape : List Nat) (svIn svOut : List (List Nat)) (rem : List Nat) (h : FC._aC cfg depth s1 s2 below outL incL pds trs tds tape svIn = some (rem, svOut)) : ∀ x ∈ svIn, x ∈ svOut := by
 simp only [FC._aC] at h
 repeat' split at h
 all_goals simp_all [List.mem_cons]
 all_goals
  rcases h with ⟨_,hs⟩
  rw [← hs]
  exact fun x hx => List.mem_cons_of_mem _ hx
set_option maxHeartbeats 0 in set_option maxRecDepth 4096 in theorem _fY (cfg : FC._T) (steps : Nat) (stIn stOut : List (FC._R × List (List Nat))) (tape rem : List Nat) (svIn svOut : List (List Nat)) (h : FC._q cfg steps stIn tape svIn = some (stOut, rem, svOut)) : ∀ x ∈ svIn, x ∈ svOut := by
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
                     apply _et
                     · assumption
                     · exact hx)
                | split at h
set_option maxHeartbeats 0 in set_option maxRecDepth 4096 in theorem _fZ (cfg : FC._T) (steps : Nat) (pre rest : List (FC._R × List (List Nat))) (tape remOut : List Nat) (svIn svOut : List (List Nat)) (hpre_ne : pre ≠ []) (hrest_ne : rest ≠ []) (h : FC._q cfg steps (pre ++ rest) tape svIn = some ([], remOut, svOut)) : ∃ k' < steps, ∃ tapeMid svMid, FC._q cfg k' rest tapeMid svMid = some ([], remOut, svOut) := by
  induction steps generalizing pre tape svIn with
  | zero =>
      simp only [FC._q,Option.some.injEq,
        Prod.mk.injEq] at h
      have he:pre ++ rest=[]:=h.1
      exact (hpre_ne (List.append_eq_nil_iff.mp he).1).elim
  | succ steps ih =>
      have ih' (p:List (FC._R × List (List Nat)))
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
def _aX (cfg:FC._T) (st:FC._R) (_j:List Nat) :
    Option FC._R :=
  if _j ∉ FC._am cfg st then none
  else if !FC._bI cfg.rB st.depth cfg.leafKind _j then none
  else
    let n := st.below.length
    let full := (Nat.shiftLeft 1 n) - 1
    let sz := _j.length
    match FC._c4 full _j st.incL with
    | none => none
    | some ni0 =>
      let _i8 :=
        if Nat.beq sz 1 then false
        else if Nat.beq sz 2 then
          FC._u (Nat.xor full (Nat.lor (FC._b _j 0) (FC._b _j 1))) st.rps
        else
          !Nat.beq (Nat.lor (Nat.lor (FC._b _j 0) (FC._b _j 1)) (FC._b _j 2)) full ||
          FC._u (Nat.xor full (Nat.lor (FC._b _j 0) (FC._b _j 1))) st.rps ||
          FC._u (Nat.xor full (Nat.lor (FC._b _j 0) (FC._b _j 2))) st.rps ||
          FC._u (Nat.xor full (Nat.lor (FC._b _j 1) (FC._b _j 2))) st.rps
      if _i8 then none
      else
        let (nb, no, nrps, npds, ntrs, ntds) :=
          FC._W n full 0 _j st.below st.outL st.rps st.pds st.trs st.tds
        let ni := ni0 ++ FC._cr full (sz - 1) _j
        let o0 := FC._b no 0
        let o1 := FC._b no 1
        let _jA := if Nat.beq cfg.s0 2 then
          Nat.ble (FC._w (Nat.xor o0 (Nat.land o0 o1))+(6 - FC._b ni 1)) 1
        else
          let o2 := FC._b no 2
          Nat.ble (FC._w (Nat.xor o0 (Nat.land o0 o1))+(6 - FC._b ni 1)) 1 ||
          Nat.ble (FC._w (Nat.xor o0 (Nat.land o0 o2))+(6 - FC._b ni 2)) 1 ||
          Nat.ble (FC._w (Nat.xor o1 (Nat.land o1 o2))+(6 - FC._b ni 2)) 1
        if _jA then none
        else
          let ndepth := st.depth + 1
          let ns1 := if Nat.beq st.depth 0 then sz else st.s1
          let ns2 := if Nat.beq st.depth 1 then sz else st.s2
          let _X := if Nat.beq cfg.rB 0 then 0 else if Nat.beq cfg.rB 1 then cfg.s0 else cfg.s0 + ns1
          if cfg.hasPrev && Nat.ble cfg.rB ndepth &&
             !FC._cw (FC._aS (FC._ad _X nb))
               (FC._cN cfg.prevPrefsBSTs ndepth) then none
          else if FC._dP cfg.leafKind cfg.rB ndepth cfg.s0 ns1 ns2 nb no ni then none
          else if Nat.ble 17 nb.length || Nat.ble 15 ndepth then none
          else
            some {
              depth:=ndepth,s1:=ns1,s2:=ns2,
              prevM:=Nat.shiftLeft ((Nat.shiftLeft 1 sz) - 1) n,
              below:=nb,outL:=no,incL:=ni,
              rps:=nrps,pds:=npds,trs:=ntrs,tds:=ntds
            }
def _ax (cfg:FC._T) (st:FC._R) :
  List (List Nat) → Option FC._R
 | [] => some st
 | _j :: rest =>
  match _aX cfg st _j with
  | none => none
  | some _H => _ax cfg _H rest
theorem _bA (cfg : FC._T) (st _H : FC._R) (_j : List Nat) (h : _aX cfg st _j = some _H) : _j ∈ FC._am cfg st := by
 by_contra hm
 simp [_aX,hm] at h
theorem _fB (cfg : FC._T) (st : FC._R) (tape _hd : List Nat) (survsIn sv1 : List (List Nat)) (hrB : cfg.rB ≤ st.depth) (_dF : 1 ≤ st.depth) (hprevSurv : cfg.hasPrev = true → FC._cw (FC._aS (FC._ad (if Nat.beq cfg.rB 0 then 0 else if Nat.beq cfg.rB 1 then cfg.s0 else cfg.s0 + st.s1) st.below)) cfg.prevSurvsBST = true) (hlocal : ∃ gps, FC._ap cfg.leafKind cfg.rB cfg.s0 st.s1 st.s2 st.below st.outL st.incL st.trs = some gps ∧ ∀ c, FC._aH cfg.rB cfg.s0 st.s1 st.s2 st.below st.outL st.incL st.pds st.tds gps c ≠ some true) (hproc : FC._aC cfg st.depth st.s1 st.s2 st.below st.outL st.incL st.pds st.trs st.tds tape survsIn = some (_hd, sv1)) : st.below ∈ sv1 := by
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
   (cfg.hasPrev && !FC._cw
    (FC._aS
     (FC._ad
      (if Nat.beq cfg.rB 0 then 0 else if Nat.beq cfg.rB 1 then cfg.s0 else cfg.s0+st.s1)
      st.below)) cfg.prevSurvsBST) = false := by
  cases he:cfg.hasPrev with
  | false => simp only [he,Bool.false_and]
  | true =>
   have hm:=hprevSurv he
   simp only [he,hm,Bool.not_true,Bool.and_false]
 rcases hlocal with ⟨gps,hlc,hnc⟩
 simp only [FC._aC,hb,hz,Bool.false_or,
  hp,Bool.false_eq_true,if_false,hlc] at hproc
 cases tape with
 | nil => simp at hproc
 | cons c rest =>
  cases hv:FC._aH cfg.rB cfg.s0 st.s1 st.s2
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
theorem _gJ
    (cfg:FC._T) (k:Nat)
    (st0 _H:FC._R) (c0:List Nat) (cRest:List (List Nat))
    (stackRest:List (FC._R × List (List Nat)))
    (tape:List Nat) (survsIn:List (List Nat))
    (_gP:_aX cfg st0 c0=some _H) :
    FC._q cfg (k+1) ((st0,c0 :: cRest) :: stackRest) tape survsIn =
      match FC._aC cfg _H.depth _H.s1 _H.s2
          _H.below _H.outL _H.incL _H.pds _H.trs _H.tds tape survsIn with
      | none => none
      | some (t1,sv1) =>
        FC._q cfg k
          ((_H,FC._am cfg _H) :: (st0,cRest) :: stackRest)
          t1 sv1 := by
  classical
  have hm:=_bA cfg st0 _H c0 _gP
  simp only [_aX,if_neg (not_not.mpr hm)] at _gP
  dsimp only [FC._q]
  generalize hv :
    FC._W st0.below.length
      (Nat.shiftLeft 1 st0.below.length - 1) 0 c0 st0.below st0.outL
      st0.rps st0.pds st0.trs st0.tds=_a at _gP ⊢
  clear hv
  repeat' (split at _gP <;>
    try simp_all only [Bool.false_eq_true, ↓reduceIte,
      Option.some.injEq,reduceCtorEq])
  all_goals try (cases _gP; rfl)
  all_goals simp_all only [Bool.false_eq_true, ↓reduceIte,
    Option.some.injEq,reduceCtorEq]
private theorem _eI (cfg : FC._T) (k : Nat) (child : FC._R × List (List Nat)) (rest : List (FC._R × List (List Nat))) (tape remOut : List Nat) (survsIn _bT : List (List Nat)) (hrest : rest ≠ []) (h : FC._q cfg k (child :: rest) tape survsIn = some ([], remOut, _bT)) : ∃ k' ≤ k, ∃ tapeMid svMid, FC._q cfg k' rest tapeMid svMid = some ([], remOut, _bT) := by
 obtain ⟨k',hk',tm,sm,hm⟩ :=
  _fZ cfg k [child] rest tape remOut survsIn _bT
   (by simp) hrest (by simpa only [List.cons_append, List.nil_append] using h)
 exact ⟨k',Nat.le_of_lt hk',tm,sm,hm⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 8192 in theorem _g9 (cfg : FC._T) (k : Nat) (st0 : FC._R) (_j : List Nat) (cRest : List (List Nat)) (stackRest : List (FC._R × List (List Nat))) (tape remOut : List Nat) (survsIn _bT : List (List Nat)) (hdfs : FC._q cfg (k + 1) ((st0, _j :: cRest) :: stackRest) tape survsIn = some ([], remOut, _bT)) : ∃ k' ≤ k, ∃ tapeMid svMid, FC._q cfg k' ((st0, cRest) :: stackRest) tapeMid svMid = some ([], remOut, _bT) := by
  dsimp only [FC._q] at hdfs
  repeat'
    first
    | exact ⟨k,le_rfl,tape,survsIn,hdfs⟩
    | exact _eI cfg k _ ((st0,cRest) :: stackRest)
        _ remOut _ _bT (by simp) hdfs
    | contradiction
    | split at hdfs
theorem _fC (cfg : FC._T) (steps : Nat) (st0 _ah : FC._R) (cList : List (List Nat)) (stackRest : List (FC._R × List (List Nat))) (path : List (List Nat)) (tape remOut : List Nat) (survsIn _bT : List (List Nat)) (_jg : path ≠ []) (_iO : ∀ c rest, path = c :: rest → c ∈ cList) (_gK : _ax cfg st0 path = some _ah) (hdfs : FC._q cfg steps ((st0, cList) :: stackRest) tape survsIn = some ([], remOut, _bT)) (hrB : cfg.rB ≤ _ah.depth) (_dF : 1 ≤ _ah.depth) (hprevSurv : cfg.hasPrev = true → FC._cw (FC._aS (FC._ad (if Nat.beq cfg.rB 0 then 0 else if Nat.beq cfg.rB 1 then cfg.s0 else cfg.s0 + _ah.s1) _ah.below)) cfg.prevSurvsBST = true) (hlocal : ∃ gps, FC._ap cfg.leafKind cfg.rB cfg.s0 _ah.s1 _ah.s2 _ah.below _ah.outL _ah.incL _ah.trs = some gps ∧ ∀ c, FC._aH cfg.rB cfg.s0 _ah.s1 _ah.s2 _ah.below _ah.outL _ah.incL _ah.pds _ah.tds gps c ≠ some true) : _ah.below ∈ _bT := by
 induction steps using Nat.strong_induction_on generalizing st0 cList stackRest path tape survsIn with
 | h steps ih =>
  cases steps with
  | zero =>
   simp [FC._q] at hdfs
  | succ k =>
   cases path with
   | nil => exact (_jg rfl).elim
   | cons c0 _ii =>
    have _bj:c0 ∈ cList:=_iO c0 _ii rfl
    cases cList with
    | nil => simp at _bj
    | cons _j cRest =>
     by_cases hceq:c0=_j
     ·subst _j
      cases _gP:_aX cfg st0 c0 with
      | none =>
       simp [_ax,_gP] at _gK
      | some _H =>
       have hrest : _ax cfg _H _ii = some _ah := by
        simpa [_ax,_gP] using _gK
       rw [_gJ cfg k st0 _H c0 cRest stackRest
        tape survsIn _gP] at hdfs
       cases hproc:FC._aC cfg _H.depth _H.s1 _H.s2
         _H.below _H.outL _H.incL _H.pds _H.trs _H.tds
         tape survsIn with
       | none =>
        simp [hproc] at hdfs
       | some result =>
        rcases result with ⟨t1,sv1⟩
        simp only [hproc] at hdfs
        cases _ii with
        | nil =>
         simp only [_ax,Option.some.injEq] at hrest
         subst _H
         have hsurv:_ah.below ∈ sv1 :=
          _fB cfg _ah tape t1 survsIn sv1
           hrB _dF hprevSurv hlocal hproc
         exact _fY cfg k _ _ t1 remOut sv1 _bT
          hdfs _ah.below hsurv
        | cons c1 pTail =>
         have hmem1 : c1 ∈ FC._am cfg _H := by
          cases hn:_aX cfg _H c1 with
          | none => simp [_ax,hn] at hrest
          | some next =>
           exact _bA cfg _H next c1 hn
         apply ih k (Nat.lt_succ_self k)
          (st0:=_H)
          (cList:=FC._am cfg _H)
          (stackRest:=(st0,cRest) :: stackRest)
          (path:=c1 :: pTail) (tape:=t1) (survsIn:=sv1)
         ·simp
         ·intro c rest hp
          cases hp
          exact hmem1
         ·exact hrest
         ·exact hdfs
     ·have hmemRest : c0 ∈ cRest := by
       simp only [List.mem_cons] at _bj
       rcases _bj with heq | _bj
       ·exact False.elim (hceq (by simpa [eq_comm] using heq))
       ·exact _bj
      obtain ⟨k',hk,tapeMid,svMid,hdfsMid⟩ :=
       _g9 cfg k st0 _j cRest stackRest tape remOut
        survsIn _bT hdfs
      apply ih k' (Nat.lt_succ_of_le hk)
       (st0:=st0) (cList:=cRest) (stackRest:=stackRest)
       (path:=c0 :: _ii) (tape:=tapeMid) (survsIn:=svMid)
      ·simp
      ·intro c rest hp
       cases hp
       exact hmemRest
      ·exact _gK
      ·exact hdfsMid
end FE
namespace PF
theorem _dd (P : Type) [PartialOrder P] (t : ℕ) : (PB._ce P (t + 1))ᶜ = PB._bm P t := by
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
      have _fN :
          x ∈ PB._bm P (t+1) ↔
            x ∈ PB._bm P t ∨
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
      change (¬ (x ∈ PB._ce P (t+1) ∧
        x ∉ PB._d P (t+1))) ↔
        x ∈ PB._bm P (t+1)
      rw [_fN]
      have _eN :
          x ∉ PB._ce P (t+1) ↔
            x ∈ PB._bm P t:=ih
      tauto
theorem _dV (P : Type) [PartialOrder P] (t : ℕ) (x : P) : x ∈ PB._bm P (t + 1) ↔ x ∈ PB._bm P t ∨ (∀ z : P, z < x → z ∈ PB._bm P t) := by
 classical
 have _eN (z:P) :
   z ∈ PB._bm P t ↔
    z ∉ PB._ce P (t + 1) := by
  rw [← _dd P t]
  rfl
 have hc1:=Set.ext_iff.mp (_dd P t) x
 have hc2:=Set.ext_iff.mp (_dd P (t+1)) x
 simp only [Set.mem_compl_iff] at hc1 hc2
 rw [← hc2]
 change (¬ (x ∈ PB._ce P (t+1) ∧
  x ∉ {y ∈ PB._ce P (t+1) | ∀ z ∈ PB._ce P (t+1), ¬ z < y})) ↔ _
 rw [← hc1]
 constructor
 ·intro h
  by_cases hx:x ∈ PB._ce P (t+1)
  ·right
   intro z hzx
   by_contra hz
   have hzr : z ∈ PB._ce P (t + 1) := by
    by_contra hn
    exact hz ((_eN z).2 hn)
   apply h
   exact ⟨hx,fun hm => hm.2 z hzr hzx⟩
  ·exact Or.inl hx
 ·rintro (hx | hmin) ⟨hxr,hxnot⟩
  ·exact hx hxr
  ·exact hxnot ⟨hxr,fun z hzr hzx => (_eN z).1 (hmin z hzx) hzr⟩
theorem _f0 (a b : Nat) : Nat.beq a b = true ↔ a = b := by
 induction a generalizing b with
 | zero =>
   cases b <;> simp [Nat.beq]
 | succ a ih =>
   cases b <;> simp [Nat.beq,ih]
theorem _eu (origDone curDone _bO : Nat) (bs : List Nat) (k : Nat) : (FC._bW origDone curDone _bO bs).testBit k = true ↔ curDone.testBit k = true ∨ (_bO ≤ k ∧ k < _bO + bs.length ∧ ∀ j, (Nat.xor (PB._b bs (k - _bO)) (Nat.shiftLeft 1 k)).testBit j = true → origDone.testBit j = true) := by
  induction bs generalizing curDone _bO with
  | nil =>
      simp only [FC._bW,List.length_nil,Nat.add_zero]
      constructor
      · exact Or.inl
      · rintro (h | ⟨h1,h2,_⟩)
        · exact h
        · omega
  | cons b bs ih =>
      let req := Nat.xor b (Nat.shiftLeft 1 _bO)
      have hcomm : Nat.land req origDone = Nat.land origDone req := by
        exact Nat.land_comm req origDone
      have _f7 :
          Nat.beq (Nat.land req origDone) req=true ↔
            ∀ j, req.testBit j = true → origDone.testBit j = true := by
        rw [_f0,hcomm,
          OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z12]
      have _jE (c i:Nat) :
          (Nat.lor c (Nat.shiftLeft 1 i)).testBit k=true ↔
            c.testBit k = true ∨ i = k := by
        have hp : Nat.shiftLeft 1 i = 2 ^ i := by
          simp [Nat.shiftLeft,Nat.shiftLeft_eq]
        rw [hp]
        simp only [Nat.lor,Nat.testBit_bitwise,Nat.testBit_two_pow,
          Bool.or_false,Bool.or_eq_true,decide_eq_true_eq]
      have hhead :
          (if Nat.beq (Nat.land req origDone) req then
              Nat.lor curDone (Nat.shiftLeft 1 _bO)
            else curDone).testBit k=true ↔
            curDone.testBit k=true ∨
              (k=_bO ∧
                ∀ j, req.testBit j = true → origDone.testBit j = true) := by
        by_cases hp:∀ j,req.testBit j=true → origDone.testBit j=true
        · have hc:=_f7.mpr hp
          rw [hc]
          change (Nat.lor curDone (Nat.shiftLeft 1 _bO)).testBit k=true ↔ _
          rw [_jE]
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
            | true => exact False.elim (hp (_f7.mp h))
          rw [hc]
          change curDone.testBit k=true ↔ _
          constructor
          · exact Or.inl
          · rintro (h | ⟨_,h⟩)
            · exact h
            · exact False.elim (hp h)
      rw [FC._bW,ih,hhead]
      by_cases heq:k=_bO
      · subst k
        have _f9 : ¬ _bO + 1 ≤ _bO := by omega
        have _jS : _bO < _bO + (b :: bs).length := by
          simp only [List.length_cons]
          omega
        simp only [_f9,false_and,or_false,Nat.sub_self,
          PB._b,le_refl,true_and,_jS,req]
      · by_cases _f9:_bO+1 ≤ k
        · have hstart : _bO ≤ k := by omega
          have hget :
              PB._b (b :: bs) (k - _bO) =
                PB._b bs (k - (_bO + 1)) := by
            have hk : k - _bO = (k - (_bO + 1)) + 1 := by omega
            rw [hk]
            rfl
          have _jS :
              (k < _bO+1+bs.length) ↔
                (k < _bO + (b :: bs).length) := by
            simp only [List.length_cons]
            omega
          simp only [heq,false_and,or_false,_f9,hstart,true_and,
            hget,_jS]
        · have hstart : ¬ _bO ≤ k := by omega
          simp only [heq,false_and,or_false,_f9,hstart]
lemma _jk (n done : Nat) (below : List Nat) : FC._bt (n + 1) done below = FC._bW (FC._bt n done below) (FC._bt n done below) 0 below := by
 induction n generalizing done with
 | zero => rfl
 | succ n ih =>
   simpa only [FC._bt] using
    ih (FC._bW done done 0 below)
theorem _d2 (P:Type) [PartialOrder P] [Fintype P]
    (_e:P → P → Prop) (r t k:ℕ) :
    let _a := PB._f P _e r
    let below := PB._c _a
    (FC._bt (t+1) 0 below).testBit k=true ↔
      ∃ hk : k < _a.length, _a[k] ∈ PB._bm P t := by
  classical
  let _a := PB._f P _e r
  let below := PB._c _a
  change (FC._bt (t+1) 0 below).testBit k=true ↔
    ∃ hk:k < _a.length,_a[k] ∈ PB._bm P t
  have _ab:_a.Nodup :=
    PB._a5 P _e r
  have hxor (k:ℕ) (hk:k < _a.length) (j:ℕ) :
      (Nat.xor (PB._b below k) (Nat.shiftLeft 1 k)).testBit j =
          true ↔
        ∃ hj : j < _a.length, _a[j] < _a[k] := by
    by_cases hjk:j=k
    · subst j
      simp [below,Nat.testBit_xor,Nat.shiftLeft_eq,Nat.testBit_two_pow,
        PB._I _a hk k,hk]
    · have hle :
          (∃ hj:j < _a.length,_a[j] ≤ _a[k]) ↔
            (∃ hj : j < _a.length, _a[j] < _a[k]) := by
        constructor
        · rintro ⟨hj,h⟩
          refine ⟨hj,lt_of_le_of_ne h ?_⟩
          intro he
          have hi : (⟨j, hj⟩ : Fin _a.length) = ⟨k, hk⟩ := by
            first
            | exact _ab.get_injective he
            | exact?
          exact hjk (congrArg Fin.val hi)
        · rintro ⟨hj,h⟩
          exact ⟨hj,le_of_lt h⟩
      simp [below,Nat.testBit_xor,Nat.shiftLeft_eq,Nat.testBit_two_pow,
        PB._I _a hk j,
        hjk,Ne.symm hjk,hle]
  have _ju (k:ℕ) (hk:k < _a.length) (z:P) (hz:z < _a[k]) :
      ∃ j, ∃ hj : j < _a.length, _a[j] = z := by
    have hx:_a[k] ∈ PB._aa P r :=
      (PB._aE P _e r _a[k]).mp
        (List.getElem_mem hk)
    have hz' : z ∈ PB._aa P r :=
      PB._bF P r _a[k] hx z (le_of_lt hz)
    have hzmem:z ∈ _a :=
      (PB._aE P _e r z).mpr hz'
    exact List.mem_iff_getElem.mp hzmem
  have _c0 (x:P) :
      x ∈ PB._bm P 0 ↔ ∀ z : P, ¬ z < x := by
    simp [PB._bm,PB._bd]
  induction t generalizing k with
  | zero =>
      have _fN :
          (FC._bt 1 0 below).testBit k=true ↔
            k < _a.length ∧
              ∀ j,(Nat.xor (PB._b below k)
                (Nat.shiftLeft 1 k)).testBit j = true → False := by
        simpa [FC._bt,below,
          PB._l] using
            (_eu 0 0 0 below k)
      rw [_fN]
      constructor
      · rintro ⟨hk,h⟩
        refine ⟨hk,(_c0 _).2 ?_⟩
        intro z hz
        obtain ⟨j,hj,hjz⟩:=_ju k hk z hz
        apply h j
        apply (hxor k hk j).2
        exact ⟨hj, by simpa [hjz] using hz⟩
      · rintro ⟨hk,hx⟩
        refine ⟨hk, ?_⟩
        intro j hjbit
        obtain ⟨hj,hjlt⟩:=(hxor k hk j).1 hjbit
        exact (_c0 _).1 hx _a[j] hjlt
  | succ t ih =>
      have _fN :
          (FC._bt (t+2) 0 below).testBit k=true ↔
            (FC._bt (t+1) 0 below).testBit k=true ∨
              (k < _a.length ∧
                ∀ j,(Nat.xor (PB._b below k)
                  (Nat.shiftLeft 1 k)).testBit j=true →
                    (FC._bt (t + 1) 0 below).testBit j = true) := by
        rw [show t + 2 = (t + 1) + 1 by omega, _jk,
          _eu]
        simp only [Nat.zero_le,zero_add,true_and,Nat.sub_zero,
          show below.length=_a.length from
            PB._l _a]
      change (FC._bt (t+2) 0 below).testBit k=true ↔ _
      rw [_fN]
      constructor
      · intro h
        rcases h with h | ⟨hk,h⟩
        · obtain ⟨hk,hx⟩:=(ih k).1 h
          exact ⟨hk,(_dV P t _a[k]).2 (Or.inl hx)⟩
        · refine ⟨hk,(_dV P t _a[k]).2 (Or.inr ?_)⟩
          intro z hz
          obtain ⟨j,hj,hjz⟩:=_ju k hk z hz
          have hjbit := (hxor k hk j).2 ⟨hj, by simpa [hjz] using hz⟩
          obtain ⟨hj',hjmem⟩:=(ih j).1 (h j hjbit)
          simpa [hjz] using hjmem
      · rintro ⟨hk,hx⟩
        rcases (_dV P t _a[k]).1 hx with hx | hx
        · exact Or.inl ((ih k).2 ⟨hk,hx⟩)
        · refine Or.inr ⟨hk, ?_⟩
          intro j hjbit
          obtain ⟨hj,hjlt⟩:=(hxor k hk j).1 hjbit
          exact (ih j).2 ⟨hj,hx _a[j] hjlt⟩
lemma _ea
  (P:Type) [PartialOrder P] [Fintype P]
  (_e:P → P → Prop) (r t:ℕ) :
  ({a:P | a ∈ PB._f P _e r ∧
    a ∈ PB._bm P t}:Set P) =
   PB._bm P t ∩ PB._aa P r := by
 ext a
 simp only [Set.mem_setOf_eq,Set.mem_inter_iff,
  PB._aE,and_comm]
lemma _dW (P : Type) [PartialOrder P] [Fintype P] (_e : P → P → Prop) (r t : ℕ) : (PB._c (PB._f P _e r)).take (PB._k P _e r t).length = PB._c (PB._k P _e r t) := by
  by_cases ht:t ≤ Fintype.card P
  · obtain ⟨suf,hs,hn⟩ :=
      PB._Y P _e r t
        (Fintype.card P) ht
    have hf:=PB._ba
      P _e r (Fintype.card P) (le_refl _)
    rw [← hf,hs]
    exact PB._cp _ _ hn
  · have ht' : Fintype.card P ≤ t := by omega
    rw [PB._ba P _e r t ht']
    rw [← PB._l
      (PB._f P _e r)]
    simp
theorem _cE (P : Type) [PartialOrder P] [Fintype P] (_e : P → P → Prop) (r t : ℕ) (_b5 : (PB._f P _e r).length ≤ 16) : FC._b7 t (PB._c (PB._f P _e r)) = PB._c (PB._k P _e r t) := by
 classical
 have hc :
   (PB._bm P t ∩ PB._aa P r).ncard =
    (PB._k P _e r t).length := by
  rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  have heq :
    (Set.toFinite
     (PB._bm P t ∩ PB._aa P r)).toFinset =
     (PB._k P _e r t).toFinset := by
   ext x
   simp only [Set.Finite.mem_toFinset,List.mem_toFinset,
    PB._aI]
  rw [heq,List.toFinset_card_of_nodup
   (PB._a9 P _e r t)]
 have hcount :=
  (PB._aN
   (PB._f P _e r)
   (PB._a5 P _e r) _b5
   (FC._bt (t+1) 0
    (PB._c
     (PB._f P _e r)))
   (fun a => a ∈ PB._bm P t)
   (_d2 P _e r t)).1
 rw [_ea P _e r t,hc] at hcount
 dsimp only [FC._b7]
 rw [FE._aL,hcount]
 exact _dW P _e r t
theorem _fD (P:Type) [PartialOrder P] [Fintype P]
  (_cV:∀ w:P,({z:P | ¬ w ≤ z ∧ ¬ z ≤ w}:Set P).ncard≤6)
  (_cz :
   let cnt (_f2 : List (P × P)) :=
    Nat.card {σ : P ≃ Fin (Fintype.card P) //
     (∀ a b:P,a < b → σ a < σ b) ∧ ∀ c ∈ _f2, σ c.1 < σ c.2}
   ¬ (∃ x y u v:P,x ≠ y∧u ≠ v ∧
    ∀ p ∈ [(x,y),(y,x)], ∀ q ∈ [(u,v),(v,u)],
     cnt [p]+cnt [p,q] ≤ cnt []))
  (_dF:0 < PB._bi P [])
  (Q:Set P) (hQ_down:∀ w ∈ Q, ∀ z:P,z ≤ w → z ∈ Q)
  {u v:P} (huQ:u ∈ Q) (hvQ:v ∈ Q)
  (hnuv:¬ u ≤ v) (hnvu:¬ v ≤ u)
  (hheavy:2 * PB._bi P [] < 3 * PB._bi P [(u,v)]) :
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
  PB._fx P _cz u v
   ⟨_dF,hheavy⟩ hnuv hnvu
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
  exact le_trans hc (_cV v)
 have _jb : incOut.ncard ≤ slV := by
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
  exact le_trans (Set.ncard_le_ncard hdiffSub (Set.toFinite _)) _jb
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
  intro _c0 a ha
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
 ·rintro ⟨_c0,_gx,_iP⟩
  apply h1
  constructor
  ·intro a hav
   by_contra hau
   have ha:a ∈ dmQ :=
    ⟨hQ_down v hvQ a (le_of_lt hav),hav,hau⟩
   simpa [_gx] using ha
  ·intro a b hua hnva hub hnvb
   have haP:a ∈ dpP:=⟨hua,hnva⟩
   have hbP:b ∈ dpP:=⟨hub,hnvb⟩
   have haQ:a ∈ dpQ:=⟨hinside _c0 a haP,hua,hnva⟩
   have hbQ:b ∈ dpQ:=⟨hinside _c0 b hbP,hub,hnvb⟩
   exact _iP a haQ b hbQ
 ·rintro ⟨_c0,_gx,_iP⟩
  apply h2
  constructor
  ·intro a hua
   by_contra hnva
   have haP:a ∈ dpP:=⟨hua,hnva⟩
   have haQ:a ∈ dpQ:=⟨hinside _c0 a haP,hua,hnva⟩
   simpa [_gx] using haQ
  ·intro a b hav hnau hbv hnbu
   have haQ:a ∈ dmQ :=
    ⟨hQ_down v hvQ a (le_of_lt hav),hav,hnau⟩
   have hbQ:b ∈ dmQ :=
    ⟨hQ_down v hvQ b (le_of_lt hbv),hbv,hnbu⟩
   exact _iP a haQ b hbQ
private theorem _bb
  (P:Type) [PartialOrder P] [Fintype P]
  (_e:P → P → Prop) (r ndepth b:ℕ)
  (_ga:({x:P | ∀ z:P, ¬ z < x}:Set P).ncard=2)
  (_bp:∀ x ∈ ({x:P | ∀ z:P, ¬ z < x}:Set P),
   ({z:P | ¬ x ≤ z ∧ ¬ z ≤ x}:Set P).ncard ≤ b)
  (i:ℕ) (hi:i < 2) :
  PB._b
   (PB._t
    (PB._k P _e r ndepth)) i ≤ b := by
 classical
 let pre := PB._k P _e r 0
 let _a := PB._k P _e r ndepth
 have hpre:pre=PB._S _e
   (PB._d P 0):=rfl
 have _cc : pre.length = 2 := by
  rw [hpre,PB._aj,
   PB._bd,_ga]
 obtain ⟨suf,hs,_⟩ :=
  PB._Y P _e r 0 ndepth
   (Nat.zero_le _)
 change _a=pre ++ suf at hs
 have hipre : i < pre.length := by omega
 have hiverts : i < _a.length := by
  rw [hs,List.length_append]
  omega
 have heq : _a[i] = pre[i] := by
  simp [hs,hipre]
 have _bj : _a[i] ∈ PB._d P 0 := by
  apply (PB._ay _e
   (PB._d P 0) _a[i]).1
  rw [← hpre,heq]
  exact List.getElem_mem ..
 have hmin : _a[i] ∈ ({x : P | ∀ z : P, ¬ z < x} : Set P) := by
  simpa only [PB._bd] using _bj
 have _it :
   ({z:P | z ∈ _a ∧ ¬ _a[i] ≤ z ∧ ¬ z ≤ _a[i]}:Set P) ⊆
    {z : P | ¬ _a[i] ≤ z ∧ ¬ z ≤ _a[i]} := by
  intro z hz
  exact ⟨hz.2.1,hz.2.2⟩
 change PB._b
  (PB._t _a) i ≤ b
 rw [PB._aw _a
  (PB._a9 P _e r ndepth) hiverts]
 exact le_trans (Set.ncard_le_ncard _it (Set.toFinite _)) (_bp _ hmin)
private theorem _ct (n : ℕ) (h : n ≤ 3) : Nat.ble 4 n = false := by
 have hn : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
 rcases hn with h | h | h | h <;> subst n <;> decide
private theorem _cA (n : ℕ) (h : n ≤ 4) : Nat.ble 5 n = false := by
 have hn : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
 rcases hn with h | h | h | h | h <;> subst n <;> decide
theorem _dD (P:Type) [PartialOrder P] [Fintype P]
  (_e:P → P → Prop) (lk r ndepth:ℕ)
  (hlk:PB._bl lk P) :
  let _a := PB._k P _e r ndepth
  let ni := PB._t _a
  (Nat.beq lk 3 && (Nat.ble 4 (FC._b ni 0) || Nat.ble 4 (FC._b ni 1)))=false ∧
  (Nat.beq lk 4 && (Nat.ble 5 (FC._b ni 0) || Nat.ble 5 (FC._b ni 1))) = false := by
 classical
 dsimp only
 constructor
 ·by_cases h3:lk=3
  ·subst lk
   simp only [PB._bl, ↓reduceIte] at hlk
   have h0:=_bb P _e r ndepth 3
    hlk.1 hlk.2.2.2 0 (by omega)
   have h1:=_bb P _e r ndepth 3
    hlk.1 hlk.2.2.2 1 (by omega)
   have hb0:=_ct _ h0
   have hb1:=_ct _ h1
   simp [FE._U,hb0,hb1]
  ·simp [h3]
 ·by_cases h4:lk=4
  ·subst lk
   simp only [PB._bl, ↓reduceIte] at hlk
   have h0:=_bb P _e r ndepth 4
    hlk.1 hlk.2.2.2.1 0 (by omega)
   have h1:=_bb P _e r ndepth 4
    hlk.1 hlk.2.2.2.1 1 (by omega)
   have hb0:=_cA _ h0
   have hb1:=_cA _ h1
   simp [FE._U,hb0,hb1]
  ·simp [h4]
theorem _fE (P:Type) [PartialOrder P] [Fintype P]
  (_cV:∀ u:P,({z:P | ¬ u ≤ z ∧ ¬ z ≤ u}:Set P).ncard≤6)
  (_dX:¬ (∃ x y:P,x ≠ y∧(∀ k:P,x < k ↔ y < k) ∧
   ∀ p ∈ [(x,y),(y,x)], ∀ a b:P,a < p.1 → ¬ a < p.2 → b < p.1 → ¬ b < p.2 →
    b < a∨a=b∨a < b))
  (_e:P → P → Prop) (r ndepth:ℕ) :
  let _a := PB._k P _e r ndepth
  let nb := PB._c _a
  let no := PB._B _a
  let ni := PB._t _a
  let n := nb.length
  let full := (Nat.shiftLeft 1 n) - 1
  let _s := FC._a1 0 nb
  FC._bC full n nb _s no ni n 0 = false := by
 classical
 let Q : Set P := PB._bm P ndepth ∩ PB._aa P r
 let _a := PB._k P _e r ndepth
 let below := PB._c _a
 let outL := PB._B _a
 let incL := PB._t _a
 let n := _a.length
 let full := Nat.shiftLeft 1 n - 1
 let _s := (PB._m n 0).map fun i =>
  Nat.xor (PB._b below i) (Nat.shiftLeft 1 i)
 have _cc:below.length=n:=PB._l _a
 have hQdown : ∀ x ∈ Q, ∀ z : P, z ≤ x → z ∈ Q := by
  intro x hx z hzx
  exact ⟨PB._fa P ndepth x hx.1 z hzx,
   PB._bF P r x hx.2 z hzx⟩
 have _bj : ∀ z : P, z ∈ _a ↔ z ∈ Q := by
  intro z
  exact PB._aI P _e r ndepth z
 have _ab:_a.Nodup :=
  PB._a9 P _e r ndepth
 have hltbit (i k:ℕ) (hi:i < n) (hk:k < n) :
   (PB._b _s i).testBit k =
    decide (_a[k] < _a[i]) := by
  have hget:PB._b _s i =
    Nat.xor (PB._b below i) (Nat.shiftLeft 1 i) := by
   dsimp [_s]
   rw [PB._jm _ _ _
    (by simpa [PB._df] using hi)]
   rw [PB._fK]
   simp
  rw [hget]
  change ((PB._b below i) ^^^ (1 <<< i)).testBit k=_
  rw [Nat.testBit_xor,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow]
  rw [show (PB._b below i).testBit k =
    decide (_a[k] ≤ _a[i]) by
   simpa [below,n,hk] using
    PB._I _a hi k]
  by_cases hki:k=i
  ·subst k
   simp
  ·have hne : _a[k] ≠ _a[i] := by
    intro heq
    have : k = i := by
     simpa [_ab.getElem_inj_iff] using heq
    exact hki this
   simp [hki,Ne.symm hki,hne,lt_iff_le_and_ne]
 have _b6 (k : ℕ) (hk : k < n) : full.testBit k = true := by
  simp [full,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,hk]
 have houtbit (i k:ℕ) (hi:i < n) (hk:k < n) :
   (PB._b outL i).testBit k =
    decide (_a[i] < _a[k]) := by
  simpa [outL,n,hk] using
   PB._aO _a hi k
 have hbelowbit (i k:ℕ) (hi:i < n) (hk:k < n) :
   (PB._b below i).testBit k =
    decide (_a[k] ≤ _a[i]) := by
  simpa [below,n,hk] using
   PB._I _a hi k
 have _iP (u v:ℕ) (hu:u < n) (hv:v < n)
   (hc:PB._D below
    (Nat.land (PB._b _s u)
     (Nat.xor full (PB._b _s v)))=true) :
   ∀ a ∈ Q, ∀ b ∈ Q,
    a < _a[u] → ¬ a < _a[v] →
    b < _a[u] → ¬ b < _a[v] → a ≤ b ∨ b ≤ a := by
  intro a ha b hb hau hav hbu hbv
  have ha' : a ∈ _a:=(_bj a).2 ha
  have hb' : b ∈ _a:=(_bj b).2 hb
  obtain ⟨i,hi,hia⟩:=List.mem_iff_getElem.mp ha'
  obtain ⟨j,hj,hjb⟩:=List.mem_iff_getElem.mp hb'
  have hi' : i < n:=hi
  have hj' : j < n:=hj
  have hmi:(Nat.land (PB._b _s u)
    (Nat.xor full (PB._b _s v))).testBit i = true := by
   change ((PB._b _s u) &&&
    (full ^^^ PB._b _s v)).testBit i=true
   rw [Nat.testBit_and,Nat.testBit_xor,hltbit u i hu hi',
    hltbit v i hv hi',_b6 i hi']
   simp [hia,hau,hav]
  have hmj:(Nat.land (PB._b _s u)
    (Nat.xor full (PB._b _s v))).testBit j = true := by
   change ((PB._b _s u) &&&
    (full ^^^ PB._b _s v)).testBit j=true
   rw [Nat.testBit_and,Nat.testBit_xor,hltbit u j hu hj',
    hltbit v j hv hj',_b6 j hj']
   simp [hjb,hbu,hbv]
  by_cases hij:i=j
  ·subst j
   exact Or.inl (le_of_eq (hia.symm.trans hjb))
  ·have hc' := (PB._hK below _).1 hc
    i (by simpa [_cc] using hi') j (by simpa [_cc] using hj')
    hmi hmj hij
   rcases hc' with hc' | hc'
   ·left
    rw [hbelowbit j i hj' hi'] at hc'
    simpa [hia,hjb] using of_decide_eq_true hc'
   ·right
    rw [hbelowbit i j hi' hj'] at hc'
    simpa [hia,hjb] using of_decide_eq_true hc'
 have hfalse:((PB._m n 0).any fun x =>
   Nat.beq (PB._b incL x) 6 &&
   (PB._m (n - (x+1)) (x+1)).any fun y =>
    Nat.beq (PB._b incL y) 6 &&
    Nat.beq (PB._b outL x)
     (PB._b outL y) &&
    PB._D below
     (Nat.land (PB._b _s x)
      (Nat.xor full (PB._b _s y))) &&
    PB._D below
     (Nat.land (PB._b _s y)
      (Nat.xor full (PB._b _s x)))) = false := by
  cases hbad:(PB._m n 0).any (fun x =>
   Nat.beq (PB._b incL x) 6 &&
   (PB._m (n - (x+1)) (x+1)).any (fun y =>
    Nat.beq (PB._b incL y) 6 &&
    Nat.beq (PB._b outL x)
     (PB._b outL y) &&
    PB._D below
     (Nat.land (PB._b _s x)
      (Nat.xor full (PB._b _s y))) &&
    PB._D below
     (Nat.land (PB._b _s y)
      (Nat.xor full (PB._b _s x))))) with
  | false => rfl
  | true =>
   obtain ⟨x,hxmem,hx⟩:=List.any_eq_true.mp hbad
   have hxlt : x < n := by
    have:=(PB._hS n 0 x).1 hxmem
    omega
   simp only [Bool.and_eq_true] at hx
   obtain ⟨hxinc,hyany⟩:=hx
   obtain ⟨y,hymem,hy⟩:=List.any_eq_true.mp hyany
   have hyrange :=
    (PB._hS (n - (x+1)) (x+1) y).1 hymem
   have hxy : x < y := by omega
   have hylt : y < n := by omega
   simp only [Bool.and_eq_true,and_assoc] at hy
   obtain ⟨hyinc,_jb,hc1,hc2⟩:=hy
   have hxQ:_a[x] ∈ Q:=(_bj _).1 (List.getElem_mem hxlt)
   have hyQ:_a[y] ∈ Q:=(_bj _).1 (List.getElem_mem hylt)
   have hne : _a[x] ≠ _a[y] := by
    intro heq
    have : x = y := by
     simpa [_ab.getElem_inj_iff] using heq
    omega
   have hxinc' :
     ({z:P | z ∈ Q ∧ ¬ _a[x] ≤ z ∧ ¬ z ≤ _a[x]}:Set P).ncard =
      6 := by
    have h:=PB._aw _a _ab hxlt
    have heq:=Nat.eq_of_beq_eq_true hxinc
    rw [show PB._b incL x=_ from h] at heq
    simpa only [_bj] using heq
   have hyinc' :
     ({z:P | z ∈ Q ∧ ¬ _a[y] ≤ z ∧ ¬ z ≤ _a[y]}:Set P).ncard =
      6 := by
    have h:=PB._aw _a _ab hylt
    have heq:=Nat.eq_of_beq_eq_true hyinc
    rw [show PB._b incL y=_ from h] at heq
    simpa only [_bj] using heq
   have hout' : PB._b outL x =
     PB._b outL y:=Nat.eq_of_beq_eq_true _jb
   have houtQ : ∀ k ∈ Q, _a[x] < k ↔ _a[y] < k := by
    intro k hk
    have hk' : k ∈ _a:=(_bj k).2 hk
    obtain ⟨i,hi,hik⟩:=List.mem_iff_getElem.mp hk'
    have hi' : i < n:=hi
    have hb:=congrArg (fun m:ℕ => m.testBit i) hout'
    rw [houtbit x i hxlt hi',houtbit y i hylt hi'] at hb
    simpa [hik] using hb
   exact False.elim
    (OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z28 P _cV _dX Q
     hQdown hxQ hyQ hne hxinc' hyinc' houtQ
     (_iP x y hxlt hylt hc1) (_iP y x hylt hxlt hc2))
 simp only [FE._dU,
  FE._d4]
 simpa [_a,below,outL,incL,n,full,_s,_cc] using hfalse
theorem _iZ (mask rem v bound : Nat) (a b : List Nat) (h : ∀ i, i < bound → FC._b a i = FC._b b i) (hv : v + rem ≤ bound) : FC._dh mask rem v a = FC._dh mask rem v b := by
 induction rem generalizing v with
 | zero => rfl
 | succ rem ih =>
   simp only [FC._dh]
   rw [h v (by omega), ih (v + 1) (by omega)]
theorem _gq (a b : List Nat) (bound rem v : Nat) (acc : List Nat) (h : ∀ i, i < bound → FC._b a i = FC._b b i) (hv : v + rem ≤ bound) : FC._ae a rem v acc = FC._ae b rem v acc := by
 induction rem generalizing v acc with
 | zero => rfl
 | succ rem ih =>
   simp only [FC._ae]
   rw [h v (by omega), h (v - 1) (by omega)]
   apply ih
   omega
theorem _hC (r s0 s1 s2 _g : Nat) (a b : List Nat) (h : ∀ i, i < _g → FC._b a i = FC._b b i) : FC._az r s0 s1 s2 _g a = FC._az r s0 s1 s2 _g b := by
 have _ei (lim v:Nat) (acc:List Nat) (hlim:lim ≤ _g) :
   FC._ae a (lim - v) v acc =
    FC._ae b (lim - v) v acc := by
  by_cases hv:lim ≤ v
  ·simp [Nat.sub_eq_zero_of_le hv,FC._ae]
  ·apply _gq a b _g (lim - v) v acc h
   omega
 have hlim1 :
   (if Nat.ble _g (s0 + s1) then _g else s0 + s1) ≤ _g := by
  split <;> simp_all <;> omega
 have hlim2 :
   (if Nat.ble _g (s0 + s1 + s2) then _g else s0 + s1 + s2) ≤ _g := by
  split <;> simp_all <;> omega
 have h0 :
   FC._dh (Nat.shiftLeft 1 _g - 1) _g 0 a =
    FC._dh (Nat.shiftLeft 1 _g - 1) _g 0 b :=
  _iZ _ _ _ _ _ _ h (by omega)
 have hloop1 (acc:List Nat) :
   FC._ae a
     ((if Nat.ble _g (s0+s1) then _g else s0+s1) - (s0+1))
     (s0+1) acc =
    FC._ae b
     ((if Nat.ble _g (s0+s1) then _g else s0+s1) - (s0+1))
     (s0+1) acc :=
  _ei _ _ acc hlim1
 have hloop2 (acc:List Nat) :
   FC._ae a
     ((if Nat.ble _g (s0+s1+s2) then _g else s0+s1+s2) -
      (s0+s1+1))
     (s0+s1+1) acc =
    FC._ae b
     ((if Nat.ble _g (s0+s1+s2) then _g else s0+s1+s2) -
      (s0+s1+1))
     (s0+s1+1) acc :=
  _ei _ _ acc hlim2
 simp only [FC._az,h0,hloop1,hloop2]
theorem _eZ (P:Type) [PartialOrder P] [Fintype P]
  (_hD:3 ≤ Fintype.card P)
  (_e:P → P → Prop) (r ndepth:ℕ)
  (hr:r≤2) (hr_le:r ≤ ndepth) :
  let _a := PB._k P _e r ndepth
  let fullVerts := PB._f P _e r
  let s0 := (PB._d P 0).ncard
  let ns1 := (PB._d P 1 ∩ PB._aa P r).ncard
  let ns2 := if ndepth ≤ 1 then 0 else (PB._d P 2 ∩ PB._aa P r).ncard
  let s2_full := (PB._d P 2 ∩ PB._aa P r).ncard
  let _g := if Nat.beq r 0 then s0 else if Nat.beq r 1 then s0 + ns1 else s0 + ns1 + ns2
  _g=PB._N r s0 ns1 s2_full ∧
  _g=(PB._k P _e r r).length ∧
  _g ≤ _a.length ∧
  _g ≤ fullVerts.length ∧
  (∀ i (h1:i < _a.length) (h2:i < fullVerts.length),
   i < _g → _a[i]'h1=fullVerts[i]'h2) ∧
  FC._az r s0 ns1 ns2 _g (PB._c _a) =
   PB._az r s0 ns1 s2_full _g (PB._c fullVerts) := by
 classical
 let _a := PB._k P _e r ndepth
 let fullVerts := PB._f P _e r
 let base := PB._k P _e r r
 let s0 := (PB._d P 0).ncard
 let ns1 := (PB._d P 1 ∩ PB._aa P r).ncard
 let s2 := (PB._d P 2 ∩ PB._aa P r).ncard
 let ns2 := if ndepth ≤ 1 then 0 else s2
 let _g := if Nat.beq r 0 then s0 else if Nat.beq r 1 then s0 + ns1 else s0 + ns1 + ns2
 change _g=PB._N r s0 ns1 s2 ∧
  _g=base.length∧_g ≤ _a.length∧_g ≤ fullVerts.length ∧
  (∀ i (h1:i < _a.length) (h2:i < fullVerts.length),
   i < _g → _a[i]'h1=fullVerts[i]'h2) ∧
  FC._az r s0 ns1 ns2 _g (PB._c _a) =
   PB._az r s0 ns1 s2 _g (PB._c fullVerts)
 have _i9 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
 have hstage : _g = PB._N r s0 ns1 s2 := by
  rcases _i9 with h | h | h
  ·subst r
   simp [_g,PB._N]
  ·subst r
   simp [_g,PB._N]
  ·subst r
   have hn : ¬ ndepth ≤ 1 := by omega
   simp [_g,ns2,PB._N,hn]
 have _cc : _g = base.length := by
  rcases _i9 with h | h | h
  ·subst r
   simp [_g,base,s0,PB._k,
    PB._Q,PB._aj]
  ·subst r
   simp [_g,base,s0,ns1,PB._k,
    PB._Q,PB._aj]
  ·subst r
   have hn : ¬ ndepth ≤ 1 := by omega
   simp [_g,ns2,hn,base,s0,ns1,s2,PB._k,
    PB._Q,PB._aj,
    Nat.add_assoc]
 have hs2 (below:List Nat) :
   FC._az r s0 ns1 ns2 _g below =
    FC._az r s0 ns1 s2 _g below := by
  rcases _i9 with h | h | h
  ·subst r
   simp [FC._az]
  ·subst r
   simp [FC._az]
  ·subst r
   have hn : ¬ ndepth ≤ 1 := by omega
   simp [ns2,hn]
 obtain ⟨suf1,hv,hn1⟩ :=
  PB._Y P _e r r ndepth hr_le
 change _a=base ++ suf1 at hv
 change ∀ a ∈ base, ∀ b ∈ suf1, ¬ b ≤ a at hn1
 have hrcard : r ≤ Fintype.card P := by omega
 obtain ⟨suf2,hf,hn2⟩ :=
  PB._Y P _e r r (Fintype.card P) hrcard
 change fullVerts=base ++ suf2 at hf
 change ∀ a ∈ base, ∀ b ∈ suf2, ¬ b ≤ a at hn2
 have hvlen : _g ≤ _a.length := by
  rw [_cc,hv,List.length_append]
  omega
 have hflen : _g ≤ fullVerts.length := by
  rw [_cc,hf,List.length_append]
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
  rw [_cc,hv,hf,
   PB._cp base suf1 hn1,
   PB._cp base suf2 hn2]
 have hget:∀ i,i < _g →
   FC._b (PB._c _a) i =
    FC._b (PB._c fullVerts) i := by
  intro i hi
  have ha : i < (PB._c _a).length := by
   rw [PB._l]
   omega
  have hb : i < (PB._c fullVerts).length := by
   rw [PB._l]
   omega
  have hta : i < ((PB._c _a).take _g).length := by
   simp only [List.length_take,PB._l]
   omega
  have htb : i < ((PB._c fullVerts).take _g).length := by
   simp only [List.length_take,PB._l]
   omega
  have hg:=congrArg (fun l => PB._b l i) ht
  rw [PB._as _ _ hta,
   PB._as _ _ htb] at hg
  rw [FE._U,FE._U,
   PB._as _ _ ha,
   PB._as _ _ hb]
  simpa only [List.getElem_take] using hg
 refine ⟨hstage,_cc,hvlen,hflen,hindices, ?_⟩
 rw [hs2]
 rw [_hC r s0 ns1 s2 _g
  (PB._c _a)
  (PB._c fullVerts) hget]
 exact FE._ge r s0 ns1 s2 _g
  (PB._c fullVerts)
theorem _eJ (P:Type) [PartialOrder P] [Fintype P]
  (_hD:3 ≤ Fintype.card P)
  (_e:P → P → Prop)
  (_hp:∀ x:P, ¬ _e x x)
  (_fc:∀ x y:P,x ≠ y → _e x y∨_e y x)
  (_cf:∀ x y z:P,_e x y → _e y z → _e x z)
  (_iB:∀ x y:P,x < y → _e x y)
  (r ndepth:ℕ) (hr:r≤2) (hr_le:r ≤ ndepth) :
  let _a := PB._k P _e r ndepth
  let s0 := (PB._d P 0).ncard
  let ns1 := (PB._d P 1 ∩ PB._aa P r).ncard
  let ns2 := if ndepth ≤ 1 then 0 else (PB._d P 2 ∩ PB._aa P r).ncard
  let _g := if Nat.beq r 0 then s0 else if Nat.beq r 1 then s0 + ns1 else s0 + ns1 + ns2
  let req0 := FC._az r s0 ns1 ns2 _g (PB._c _a)
  let perm := PB._e2 _a _e _g
  _g ≤ _a.length ∧
  req0.length=_g ∧
  (∀ v < _g,FC._b req0 v < Nat.shiftLeft 1 _g) ∧
  perm.length=_g ∧
  perm.Nodup ∧
  (∀ v ∈ perm,v < _g) ∧
  (∀ u (hu:u < _a.length) v (hv:v < _a.length),
   u < _g → v < _g →
   (FC._v u v perm=true ↔ _e (_a[u]'hu) (_a[v]'hv))) ∧
  (∀ u < _g, ∀ v < _g,
   (FC._b req0 v).testBit u = true → FC._v u v perm = true) := by
 classical
 let _a := PB._k P _e r ndepth
 let full := PB._f P _e r
 let s0 := (PB._d P 0).ncard
 let ns1 := (PB._d P 1 ∩ PB._aa P r).ncard
 let ns2 := if ndepth ≤ 1 then 0 else
  (PB._d P 2 ∩ PB._aa P r).ncard
 let s2 := (PB._d P 2 ∩ PB._aa P r).ncard
 let _g := if Nat.beq r 0 then s0 else if Nat.beq r 1 then s0 + ns1 else s0 + ns1 + ns2
 let req0 := FC._az r s0 ns1 ns2 _g
  (PB._c _a)
 let perm := PB._e2 _a _e _g
 change _g ≤ _a.length∧req0.length=_g ∧
  (∀ v < _g,FC._b req0 v < Nat.shiftLeft 1 _g) ∧
  perm.length=_g∧perm.Nodup∧(∀ v ∈ perm,v < _g) ∧
  (∀ u (hu:u < _a.length) v (hv:v < _a.length),
   u < _g → v < _g →
   (FC._v u v perm=true ↔
    _e (_a[u]'hu) (_a[v]'hv))) ∧
  (∀ u < _g, ∀ v < _g,
   (FC._b req0 v).testBit u=true →
    FC._v u v perm=true)
 have hm:=_eZ P _hD _e r ndepth hr hr_le
 change _g=PB._N r s0 ns1 s2 ∧
  _g=(PB._k P _e r r).length ∧
  _g ≤ _a.length∧_g ≤ full.length ∧
  (∀ i (h1:i < _a.length) (h2:i < full.length),
   i < _g → _a[i]'h1=full[i]'h2) ∧
  req0=PB._az r s0 ns1 s2 _g
   (PB._c full) at hm
 rcases hm with ⟨hB,_,hb,hf,hpre,hreq⟩
 have hp:=PB._gO _a _e _g
  (PB._a9 P _e r ndepth) hb _hp _fc _cf
 change perm.length=_g∧perm.Nodup∧(∀ v ∈ perm,v < _g) ∧
  (∀ u (hu:u < _g) v (hv:v < _g),
   PB._v u v perm=true ↔
    _e (_a[u]'(Nat.lt_of_lt_of_le hu hb))
     (_a[v]'(Nat.lt_of_lt_of_le hv hb))) at hp
 have _bp : PB._N r s0 ns1 s2 ≤ full.length := by
  rw [← hB]
  exact hf
 have _hV : ∃ suf, full = PB._k P _e r 2 ++ suf := by
  obtain ⟨suf,heq,_⟩ :=
   PB._Y P _e r 2 (Fintype.card P) (by omega)
  exact ⟨suf,heq⟩
 have _jR:∀ u (hu:u < PB._N r s0 ns1 s2)
   v (hv:v < PB._N r s0 ns1 s2),
   PB._v u v perm=true ↔
    _e (full[u]'(Nat.lt_of_lt_of_le hu _bp))
     (full[v]'(Nat.lt_of_lt_of_le hv _bp)) := by
  intro u hu v hv
  have hu' : u < _g := by omega
  have hv' : v < _g := by omega
  have hequ:=hpre u (Nat.lt_of_lt_of_le hu' hb)
   (Nat.lt_of_lt_of_le hu _bp) hu'
  have heqv:=hpre v (Nat.lt_of_lt_of_le hv' hb)
   (Nat.lt_of_lt_of_le hv _bp) hv'
  rw [← hequ, ← heqv]
  exact hp.2.2.2 u hu' v hv'
 have htop:perm ∈ PB._aV
   (PB._N r s0 ns1 s2)
   (PB._N r s0 ns1 s2)
   (PB._az r s0 ns1 s2
    (PB._N r s0 ns1 s2)
    (PB._c full)) 0 := by
  apply PB._cl P _e
   _hp _fc _cf _iB r hr full rfl _hV _bp perm
  ·exact hp.1.trans hB
  ·exact hp.2.1
  ·intro v hv
   exact Nat.lt_of_lt_of_le (hp.2.2.1 v hv) (Nat.le_of_eq hB)
  ·exact _jR
 have htop' : perm ∈ PB._aV _g _g req0 0 := by
  rw [hreq,hB]
  exact htop
 have ht:=(PB._dL _g req0 perm).mp htop'
 refine ⟨hb, ?_, ?_,hp.1,hp.2.1,hp.2.2.1, ?_, ?_⟩
 ·rw [hreq]
  exact PB._gN r s0 ns1 s2 _g
   (PB._c full)
 ·intro v hv
  rw [FE._U,hreq]
  exact PB._fL r s0 ns1 s2 _g
   (PB._c full) v hv
 ·intro u hu v hv hu' hv'
  simpa only [FE._bL] using
   hp.2.2.2 u hu' v hv'
 ·intro u _ v hv _dY
  rw [FE._U] at _dY
  rw [FE._bL]
  exact ht.2.2.2 u v hv _dY
theorem _fF (P:Type) [PartialOrder P] [Fintype P]
    (_cV:∀ w:P,({z:P | ¬ w ≤ z ∧ ¬ z ≤ w}:Set P).ncard≤6)
    (_cz :
      let cnt (_f2 : List (P × P)) :=
        Nat.card {σ : P ≃ Fin (Fintype.card P) //
          (∀ a b:P,a < b → σ a < σ b) ∧ ∀ c ∈ _f2, σ c.1 < σ c.2}
      ¬ (∃ x y u v:P,x ≠ y∧u ≠ v ∧
        ∀ p ∈ [(x,y),(y,x)], ∀ q ∈ [(u,v),(v,u)],
          cnt [p]+cnt [p,q] ≤ cnt []))
    (_dF:0 < PB._bi P [])
    (_e:P → P → Prop) (r ndepth u v:ℕ)
    (_b5:(PB._k P _e r ndepth).length≤16)
    (hu:u < (PB._k P _e r ndepth).length)
    (hv:v < (PB._k P _e r ndepth).length)
    (hnuv:¬ (PB._k P _e r ndepth)[u] ≤
      (PB._k P _e r ndepth)[v])
    (hnvu:¬ (PB._k P _e r ndepth)[v] ≤
      (PB._k P _e r ndepth)[u])
    (hheavy:2 * PB._bi P [] <
      3 * PB._bi P
        [((PB._k P _e r ndepth)[u],
          (PB._k P _e r ndepth)[v])]) :
    let _a := PB._k P _e r ndepth
    let nb := PB._c _a
    let no := PB._B _a
    let ni := PB._t _a
    let full := (Nat.shiftLeft 1 nb.length) - 1
    let _s := FC._a1 0 nb
    let dm := Nat.land (FC._b _s v)
      (Nat.xor full (FC._b _s u))
    let dp := Nat.land (FC._b no u)
      (Nat.xor full (FC._b no v))
    let slV := 6 - FC._b ni v
    ¬ (FC._w dm+FC._w dp+slV≤1 ∨
       (slV=0∧dm=0∧FC._D nb dp=true) ∨
       (slV = 0 ∧ dp = 0 ∧ FC._D nb dm = true)) := by
  classical
  let _a := PB._k P _e r ndepth
  let below := PB._c _a
  let outL := PB._B _a
  let full := Nat.shiftLeft 1 below.length - 1
  let lin (i : ℕ) :=
    Nat.xor (PB._b below i) (Nat.shiftLeft 1 i)
  let dm := Nat.land (lin v) (Nat.xor full (lin u))
  let dp := Nat.land (PB._b outL u)
    (Nat.xor full (PB._b outL v))
  let inc := PB._b (PB._t _a) v
  let Q := PB._bm P ndepth ∩ PB._aa P r
  have _ab:_a.Nodup :=
    PB._a9 P _e r ndepth
  have hlt (i:ℕ) (hi:i < _a.length) :
      FC._b (FC._a1 0 below) i = lin i := by
    have hi' : i < below.length := by
      simpa [below,PB._l] using hi
    rw [FE._U,FE._dU,
      PB._jm _ _ _ (by
        simpa [PB._df] using hi')]
    rw [PB._fK below.length 0 i (by
      simpa [PB._df] using hi')]
    simp [lin]
  have hsum (n : ℕ) : (∑ i ∈ Finset.range n, 2 ^ i) = 2 ^ n - 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,ih,pow_succ]
      have hp : 0 < 2 ^ n := pow_pos (by omega) n
      omega
  have _b6 (k : ℕ) : full.testBit k = decide (k < _a.length) := by
    have hs:=OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z35
      _a.length (fun _ => True) k
    have hf:(Finset.range _a.length).filter (fun _ => True) =
        Finset.range _a.length := by
      ext i
      simp
    rw [hf,hsum] at hs
    simpa [full,below,PB._l,
      Nat.shiftLeft_eq] using hs
  have hlin (i:ℕ) (hi:i < _a.length) (k:ℕ) :
      (lin i).testBit k =
        decide (∃ hk : k < _a.length, _a[k] < _a[i]) := by
    by_cases hk:k < _a.length
    · by_cases hki:k=i
      · subst k
        simp [lin,below,Nat.testBit_xor,Nat.shiftLeft_eq,
          Nat.testBit_two_pow,
          PB._I _a hi,hi]
      · have hne : _a[k] ≠ _a[i] := by
          intro heq
          apply hki
          exact (_ab.getElem_inj_iff).mp heq
        have hle:(_a[k] ≤ _a[i]) ↔ _a[k] < _a[i] :=
          ⟨fun h => lt_of_le_of_ne h hne,le_of_lt⟩
        simp [lin,below,Nat.testBit_xor,Nat.shiftLeft_eq,
          Nat.testBit_two_pow,
          PB._I _a hi,
          hk,hki,Ne.symm hki,hle]
    · have hki : k ≠ i := by
        intro h
        subst k
        exact hk hi
      simp [lin,below,Nat.testBit_xor,Nat.shiftLeft_eq,
        Nat.testBit_two_pow,
        PB._I _a hi,
        hk,hki,Ne.symm hki]
  have hdm (k:ℕ) :
      dm.testBit k=true ↔
        ∃ hk : k < _a.length, _a[k] < _a[v] ∧ ¬ _a[k] < _a[u] := by
    by_cases hk:k < _a.length
    · simp [dm,Nat.testBit_and,Nat.testBit_xor,hlin v hv,
        hlin u hu,_b6,hk]
    · simp [dm,Nat.testBit_and,Nat.testBit_xor,hlin v hv,
        hlin u hu,_b6,hk]
  have hdp (k:ℕ) :
      dp.testBit k=true ↔
        ∃ hk : k < _a.length, _a[u] < _a[k] ∧ ¬ _a[v] < _a[k] := by
    by_cases hk:k < _a.length
    · simp [dp,outL,Nat.testBit_and,Nat.testBit_xor,
        PB._aO _a hu,
        PB._aO _a hv,_b6,hk]
    · simp [dp,outL,Nat.testBit_and,Nat.testBit_xor,
        PB._aO _a hu,
        PB._aO _a hv,_b6,hk]
  have hd:=PB._aN _a _ab
    _b5 dm (fun a => a < _a[v] ∧ ¬ a < _a[u]) hdm
  have hp:=PB._aN _a _ab
    _b5 dp (fun a => _a[u] < a ∧ ¬ _a[v] < a) hdp
  let dmQ : Set P := {a | a ∈ Q ∧ a < _a[v] ∧ ¬ a < _a[u]}
  let dpQ : Set P := {a | a ∈ Q ∧ _a[u] < a ∧ ¬ _a[v] < a}
  have hdmset :
      ({a : P | a ∈ _a ∧ a < _a[v] ∧ ¬ a < _a[u]} : Set P) = dmQ := by
    ext a
    change (a ∈ _a∧a < _a[v] ∧ ¬ a < _a[u]) ↔
      (a ∈ Q∧a < _a[v] ∧ ¬ a < _a[u])
    rw [show a ∈ _a ↔ a ∈ Q from
      PB._aI P _e r ndepth a]
  have hdpset :
      ({a : P | a ∈ _a ∧ _a[u] < a ∧ ¬ _a[v] < a} : Set P) = dpQ := by
    ext a
    change (a ∈ _a∧_a[u] < a ∧ ¬ _a[v] < a) ↔
      (a ∈ Q∧_a[u] < a ∧ ¬ _a[v] < a)
    rw [show a ∈ _a ↔ a ∈ Q from
      PB._aI P _e r ndepth a]
  rw [hdmset] at hd
  rw [hdpset] at hp
  have hdmcard:PB._w dm=dmQ.ncard:=hd.1
  have hdmzero:dm=0 ↔ dmQ = ∅ := hd.2.1
  have hdmchain:PB._D below dm=true ↔
      ∀ a ∈ dmQ, ∀ b ∈ dmQ,a ≤ b∨b ≤ a:=hd.2.2
  have hdpcard:PB._w dp=dpQ.ncard:=hp.1
  have hdpzero:dp=0 ↔ dpQ = ∅ := hp.2.1
  have hdpchain:PB._D below dp=true ↔
      ∀ a ∈ dpQ, ∀ b ∈ dpQ,a ≤ b∨b ≤ a:=hp.2.2
  have hincset :
      ({z:P | z ∈ _a ∧ ¬ _a[v] ≤ z ∧ ¬ z ≤ _a[v]}:Set P) =
      {z : P | z ∈ Q ∧ ¬ _a[v] ≤ z ∧ ¬ z ≤ _a[v]} := by
    ext z
    change (z ∈ _a ∧ ¬ _a[v] ≤ z ∧ ¬ z ≤ _a[v]) ↔
      (z ∈ Q ∧ ¬ _a[v] ≤ z ∧ ¬ z ≤ _a[v])
    rw [show z ∈ _a ↔ z ∈ Q from
      PB._aI P _e r ndepth z]
  have hinc:inc =
      ({z : P | z ∈ Q ∧ ¬ _a[v] ≤ z ∧ ¬ z ≤ _a[v]} : Set P).ncard := by
    have h:=PB._aw _a _ab hv
    rw [hincset] at h
    exact h
  have hQdown : ∀ w ∈ Q, ∀ z : P, z ≤ w → z ∈ Q := by
    intro w hw z hzw
    exact ⟨PB._fa P ndepth w hw.1 z hzw,
      PB._bF P r w hw.2 z hzw⟩
  have huQ:_a[u] ∈ Q :=
    (PB._aI P _e r ndepth _).mp (List.getElem_mem hu)
  have hvQ:_a[v] ∈ Q :=
    (PB._aI P _e r ndepth _).mp (List.getElem_mem hv)
  have hdef:=_fD P _cV _cz _dF Q hQdown
    huQ hvQ hnuv hnvu hheavy
  have hresult :
      ¬ (PB._w dm+PB._w dp+(6 - inc)≤1 ∨
        (6 - inc=0∧dm=0∧PB._D below dp=true) ∨
        (6 - inc = 0 ∧ dp = 0 ∧ PB._D below dm = true)) := by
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
  change ¬ (FC._w
      (Nat.land (FC._b (FC._a1 0 below) v)
        (Nat.xor full (FC._b (FC._a1 0 below) u))) +
    FC._w
      (Nat.land (FC._b outL u)
        (Nat.xor full (FC._b outL v))) +
    (6 - FC._b (PB._t _a) v)≤1 ∨
    ((6 - FC._b (PB._t _a) v)=0 ∧
      Nat.land (FC._b (FC._a1 0 below) v)
        (Nat.xor full (FC._b (FC._a1 0 below) u))=0 ∧
      FC._D below
        (Nat.land (FC._b outL u)
          (Nat.xor full (FC._b outL v)))=true) ∨
    ((6 - FC._b (PB._t _a) v)=0 ∧
      Nat.land (FC._b outL u)
        (Nat.xor full (FC._b outL v))=0 ∧
      FC._D below
        (Nat.land (FC._b (FC._a1 0 below) v)
          (Nat.xor full (FC._b (FC._a1 0 below) u)))=true))
  simpa only [hlt v hv,hlt u hu,FE._U,
    FE._aL,FE._ck] using hresult
theorem _gL
    (lk r ndepth s0 s1 s2:ℕ) (nb no ni:List ℕ)
    (h3:(Nat.beq lk 3 &&
      (Nat.ble 4 (FC._b ni 0) ||
       Nat.ble 4 (FC._b ni 1)))=false)
    (h4:(Nat.beq lk 4 &&
      (Nat.ble 5 (FC._b ni 0) ||
       Nat.ble 5 (FC._b ni 1)))=false)
    (hvg:FC._bC
      ((Nat.shiftLeft 1 nb.length) - 1) nb.length nb
      (FC._a1 0 nb) no ni nb.length 0=false)
    (htopo:r ≤ ndepth →
      let _g := if Nat.beq r 0 then s0
        else if Nat.beq r 1 then s0+s1 else s0+s1+s2
      let req0 := FC._az r s0 s1 s2 _g nb
      let fullReq := FC._af true
        ((Nat.shiftLeft 1 nb.length) - 1) _g nb
        (FC._a1 0 nb) no ni _g 0 req0
      FC._dB _g 0 fullReq=true) :
    FC._dP lk r ndepth s0 s1 s2 nb no ni = false := by
  simp only [FC._dP,h3,h4,hvg,
    Bool.false_eq_true, ↓reduceIte]
  cases hb:Nat.ble r ndepth with
  | false => rfl
  | true =>
    have ht:=htopo (Nat.le_of_ble_eq_true hb)
    dsimp only at ht
    rw [ht]
    rfl
theorem _hE (P:Type) [PartialOrder P] [Fintype P]
  (_hD:3 ≤ Fintype.card P)
  (_cV:∀ u:P,({z:P | ¬ u ≤ z ∧ ¬ z ≤ u}:Set P).ncard≤6)
  (_dX:¬ (∃ x y:P,x ≠ y∧(∀ k:P,x < k ↔ y < k) ∧
   ∀ p ∈ [(x,y),(y,x)], ∀ a b:P,a < p.1 → ¬ a < p.2 → b < p.1 → ¬ b < p.2 →
    b < a∨a=b∨a < b))
  (_cz :
   let cnt (_f2 : List (P × P)) :=
    Nat.card {σ : P ≃ Fin (Fintype.card P) //
     (∀ a b:P,a < b → σ a < σ b) ∧ ∀ c ∈ _f2, σ c.1 < σ c.2}
   ¬ (∃ x y u v:P,x ≠ y∧u ≠ v ∧
    ∀ p ∈ [(x,y),(y,x)], ∀ q ∈ [(u,v),(v,u)],
     cnt [p]+cnt [p,q] ≤ cnt []))
  (_e:P → P → Prop)
  (_dF:0 < PB._bi P [])
  (_b3:∀ x y:P,_e x y ↔ 2 * PB._bi P [] < 3 * PB._bi P [(x,y)])
  (_hp:∀ x:P, ¬ _e x x)
  (_fc:∀ x y:P,x ≠ y → _e x y∨_e y x)
  (_cf:∀ x y z:P,_e x y → _e y z → _e x z)
  (_iB:∀ x y:P,x < y → _e x y)
  (lk r ndepth:ℕ) (hr:r≤2) (hnd1:1 ≤ ndepth)
  (hlk:PB._bl lk P)
  (_b5:(PB._k P _e r ndepth).length≤16) :
  let _a := PB._k P _e r ndepth
  let s0 := (PB._d P 0).ncard
  let ns1 := (PB._d P 1 ∩ PB._aa P r).ncard
  let ns2 := if ndepth ≤ 1 then 0 else (PB._d P 2 ∩ PB._aa P r).ncard
  FC._dP lk r ndepth s0 ns1 ns2
   (PB._c _a)
   (PB._B _a)
   (PB._t _a) = false := by
 classical
 dsimp only
 apply _gL
 ·exact (_dD P _e lk r ndepth hlk).1
 ·exact (_dD P _e lk r ndepth hlk).2
 ·exact _fE P _cV _dX _e r ndepth
 ·intro hr_le
  let _a := PB._k P _e r ndepth
  let s0 := (PB._d P 0).ncard
  let ns1 := (PB._d P 1 ∩ PB._aa P r).ncard
  let ns2 := if ndepth ≤ 1 then 0 else (PB._d P 2 ∩ PB._aa P r).ncard
  let _g := if Nat.beq r 0 then s0 else if Nat.beq r 1 then s0 + ns1 else s0 + ns1 + ns2
  let nb := PB._c _a
  let no := PB._B _a
  let ni := PB._t _a
  let full := (Nat.shiftLeft 1 nb.length) - 1
  let _s := FC._a1 0 nb
  let req0 := FC._az r s0 ns1 ns2 _g nb
  let fullReq := FC._af true full _g nb _s no ni _g 0 req0
  let perm := PB._e2 _a _e _g
  obtain ⟨_ek,hreq0_len,hreq0_lt,hp_len,hp_nodup,hp_mem,hp_iff,hp_req0⟩ :=
   _eJ P _hD _e _hp _fc _cf _iB r ndepth hr hr_le
  obtain ⟨hfullReq_len,hfullReq_bit⟩ :=
   FE._c8 true full _g nb _s no ni req0 hreq0_len
  have hshift (n : ℕ) : Nat.shiftLeft 1 n = 2 ^ n := by
   change (1 <<< n)=2 ^ n
   simp only [Nat.shiftLeft_eq,one_mul]
  apply FE._fo _g fullReq perm hfullReq_len ?_ hp_len hp_nodup hp_mem ?_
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
  ·intro i hi j hj _dY
   rcases (hfullReq_bit j hj i).mp _dY with hr0 | ⟨_,hji_ne,hnb_false,hbad⟩
   ·exact hp_req0 i hi j hj hr0
   ·have hi_v:i < _a.length:=Nat.lt_of_lt_of_le hi _ek
    have hj_v:j < _a.length:=Nat.lt_of_lt_of_le hj _ek
    have hnodup_v:_a.Nodup:=PB._a9 P _e r ndepth
    have hvej_ne:_a[j]'hj_v ≠ _a[i]'hi_v :=
     fun heq => hji_ne (hnodup_v.getElem_inj_iff.mp heq)
    have hnot_j_le_i : ¬ _a[j]'hj_v ≤ _a[i]'hi_v := by
     intro hle
     have htb:=PB._I _a hi_v j
     rw [← FE._U] at htb
     change (FC._b nb i).testBit j=_ at htb
     rw [hnb_false] at htb
     have hdec:decide (∃ hj' : j < _a.length,_a[j]'hj' ≤ _a[i]'hi_v)=true :=
      decide_eq_true ⟨hj_v,hle⟩
     rw [hdec] at htb
     cases htb
    rw [hp_iff i hi_v j hj_v hi hj]
    by_cases hij_le:_a[i]'hi_v ≤ _a[j]'hj_v
    ·exact _iB _ _ (lt_of_le_of_ne hij_le (Ne.symm hvej_ne))
    ·rcases _fc _ _ (Ne.symm hvej_ne) with hp_ij | hp_ji
     ·exact hp_ij
     ·exfalso
      have hbad' :
        FC._w (Nat.land (FC._b _s i) (Nat.xor full (FC._b _s j))) +
         FC._w (Nat.land (FC._b no j) (Nat.xor full (FC._b no i))) +
         (6 - FC._b ni i)≤1 ∨
        ((6 - FC._b ni i)=0 ∧
         Nat.land (FC._b _s i) (Nat.xor full (FC._b _s j))=0 ∧
         FC._D nb (Nat.land (FC._b no j) (Nat.xor full (FC._b no i)))=true) ∨
        ((6 - FC._b ni i)=0 ∧
         Nat.land (FC._b no j) (Nat.xor full (FC._b no i))=0 ∧
         FC._D nb (Nat.land (FC._b _s i) (Nat.xor full (FC._b _s j))) = true) := by
       simpa using hbad
      exact _fF P _cV _cz _dF _e r ndepth j i _b5 hj_v hi_v
       hnot_j_le_i hij_le ((_b3 _ _).mp hp_ji) hbad'
def _r (st:PB._b4):FC._R :=
 {depth:=st.depth,s1:=st.s1,s2:=st.s2,prevM:=st.prevM,
  below:=st.below,outL:=st.outL,incL:=st.incL,
  rps:=st.rps,pds:=st.pds,trs:=st.trs,tds:=st.tds }
theorem _f1 (cfg : FC._T) : FC._bG cfg = [(_r (PB._aQ cfg.leafKind), FC._am cfg (_r (PB._aQ cfg.leafKind)))] := by
 cases h:Nat.beq cfg.leafKind 0 <;>
  simp [FC._bG,PB._aQ,
   _r,h]
theorem _hR (rem : Nat) (rps : List Nat) : FC._u rem rps = PB._u rem rps := by
 induction rps with
 | nil => rfl
 | cons a rps ih =>
   simp [FC._u,PB._u,ih]
private theorem _fG (m bit : Nat) (os : List Nat) : FC._bu m bit os = PB._bu m bit os := by
 induction os generalizing m with
 | nil => rfl
 | cons o os ih =>
   simp [FC._bu,PB._bu,ih]
private theorem _ev (pa bit mv im : Nat) (rps pds : List Nat) : FC._aG pa bit mv im rps pds = PB._aG pa bit mv im rps pds := by
 induction rps generalizing pds with
 | nil =>
   cases pds <;> rfl
 | cons rp rps ih =>
   cases pds with
   | nil => rfl
   | cons pd pds =>
     simp only [FC._aG,
      PB._aG,ih]
private theorem _dp (bit mv im a : Nat) (bs rps pds trs tds : List Nat) : FC._J bit mv im a bs rps pds trs tds = PB._J bit mv im a bs rps pds trs tds := by
 induction bs generalizing a rps pds trs tds with
 | nil => rfl
 | cons ba bs ih =>
   simp only [FC._J,
    PB._J,_ev,ih]
theorem _ha (n full r : Nat) (ms nb no rps pds trs tds : List Nat) : FC._W n full r ms nb no rps pds trs tds = PB._W n full r ms nb no rps pds trs tds := by
 induction ms generalizing r nb no rps pds trs tds with
 | nil => rfl
 | cons m ms ih =>
   simp only [FC._W,PB._W,
    _dp,_fG,ih]
theorem _hF (i : Nat) (cs : List Nat) (acc : Nat) : FC._y i cs acc = PB._y i cs acc := by
 induction cs generalizing i acc with
 | nil => rfl
 | cons a cs ih =>
   simp [FC._y,PB._y,ih]
private theorem _e0 (xs : List Nat) (hxs : xs.Pairwise (· < ·)) (_j : List Nat) (hm : _j ∈ PB._bJ xs) : ∃ a b, _j = [a, b] ∧ a ∈ xs ∧ b ∈ xs ∧ a ≤ b := by
 induction xs with
 | nil =>
   simp [PB._bJ] at hm
 | cons a as_ ih =>
   obtain ⟨ha_lt,has⟩:=List.pairwise_cons.mp hxs
   simp only [PB._bJ,List.mem_append,List.mem_map] at hm
   rcases hm with ⟨b,hb,rfl⟩ | hm
   ·refine ⟨a,b,rfl,List.mem_cons_self ..,hb, ?_⟩
    rcases List.mem_cons.mp hb with rfl | hbas
    ·exact Nat.le_refl _
    ·exact Nat.le_of_lt (ha_lt b hbas)
   ·obtain ⟨x,y,rfl,hx,hy,hxy⟩:=ih has hm
    exact ⟨x,y,rfl,List.mem_cons_of_mem _ hx,
     List.mem_cons_of_mem _ hy,hxy⟩
private theorem _eK (a : Nat) (xs : List Nat) (hxs : xs.Pairwise (· < ·)) (hale : ∀ y ∈ xs, a ≤ y) (_j : List Nat) (hm : _j ∈ PB._bf a xs) : ∃ b c, _j = [a, b, c] ∧ b ∈ xs ∧ c ∈ xs ∧ a ≤ b ∧ b ≤ c := by
 induction xs with
 | nil =>
   simp [PB._bf] at hm
 | cons b bs ih =>
   obtain ⟨hb_lt,hbs⟩:=List.pairwise_cons.mp hxs
   simp only [PB._bf,List.mem_append,List.mem_map] at hm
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
private theorem _eL (xs : List Nat) (hxs : xs.Pairwise (· < ·)) (_j : List Nat) (hm : _j ∈ PB._bn xs) : ∃ a b c, _j = [a, b, c] ∧ a ∈ xs ∧ b ∈ xs ∧ c ∈ xs ∧ a ≤ b ∧ b ≤ c := by
 induction xs with
 | nil =>
   simp [PB._bn] at hm
 | cons a as_ ih =>
   obtain ⟨ha_lt,has⟩:=List.pairwise_cons.mp hxs
   simp only [PB._bn,List.mem_append] at hm
   rcases hm with hm | hm
   ·have hale : ∀ y ∈ a :: as_, a ≤ y := by
     intro y hy
     rcases List.mem_cons.mp hy with rfl | hyas
     ·exact Nat.le_refl _
     ·exact Nat.le_of_lt (ha_lt y hyas)
    obtain ⟨b,c,rfl,hb,hc,hab,hbc⟩ :=
     _eK a (a :: as_) hxs hale _j hm
    exact ⟨a,b,c,rfl,List.mem_cons_self ..,hb,hc,hab,hbc⟩
   ·obtain ⟨x,y,z,rfl,hx,hy,hz,hxy,hyz⟩:=ih has hm
    exact ⟨x,y,z,rfl,List.mem_cons_of_mem _ hx,
     List.mem_cons_of_mem _ hy,List.mem_cons_of_mem _ hz,hxy,hyz⟩
private theorem _ew (xs:List Nat) (p q:Nat → Bool)
  (_j:List Nat)
  (hm:_j ∈ PB._bJ
   (((PB._ai xs).filter p).filter q)) :
  ∃ a b,_j=[a,b] ∧
   a ∈ ((PB._ai xs).filter p).filter q ∧
   b ∈ ((PB._ai xs).filter p).filter q∧a ≤ b :=
 _e0 _ ((PB._b9 xs).filter p |>.filter q)
  _j hm
private theorem _eb (xs:List Nat) (p q r:Nat → Bool)
  (_j:List Nat)
  (hm:_j ∈ PB._bn
   ((((PB._ai xs).filter p).filter q).filter r)) :
  ∃ a b c,_j=[a,b,c] ∧
   a ∈ (((PB._ai xs).filter p).filter q).filter r ∧
   b ∈ (((PB._ai xs).filter p).filter q).filter r ∧
   c ∈ (((PB._ai xs).filter p).filter q).filter r ∧
   a ≤ b∧b ≤ c :=
 _eL _
  (((PB._b9 xs).filter p).filter q |>.filter r)
  _j hm
private theorem _aY
    (cfg:FC._T) (st:PB._b4) (m:Nat)
    (hm:m ∈ (PB._ai (st.below ++ st.pds ++ st.tds)).filter (fun m =>
      let n := st.below.length
      let full := (Nat.shiftLeft 1 n) - 1
      let _a8 := if Nat.beq cfg.rB 0 then cfg.s0 else if Nat.beq cfg.rB 1 then cfg.s0 + st.s1 else cfg.s0 + st.s1 + st.s2
      let brM := if Nat.ble (cfg.rB + 1) st.depth then (Nat.shiftLeft 1 _a8) - 1 else 0
      let _L := PB._y 0 st.incL 0
      Nat.beq (Nat.land m _L) _L &&
      !Nat.beq (Nat.land m st.prevM) 0 &&
      (Nat.beq brM 0 || !Nat.beq (Nat.land m brM) brM) &&
      Nat.ble (PB._w (Nat.xor full m)) 6 &&
      st.trs.all (fun t => !Nat.beq (Nat.land m t) 0))) :
    m ∈ (_r st).below ++ (_r st).pds ++ (_r st).tds ∧
    Nat.land m (_r st).prevM ≠ 0 ∧
    Nat.land m (FC._y 0 (_r st).incL 0) =
      FC._y 0 (_r st).incL 0 ∧
    (let _a8 := if Nat.beq cfg.rB 0 then cfg.s0 else if Nat.beq cfg.rB 1 then cfg.s0 + (_r st).s1 else cfg.s0 + (_r st).s1 + (_r st).s2
     let brM := if Nat.ble (cfg.rB + 1) (_r st).depth then (Nat.shiftLeft 1 _a8) - 1 else 0
     brM=0∨Nat.land m brM ≠ brM) ∧
    FC._w (Nat.xor ((Nat.shiftLeft 1 (_r st).below.length) - 1) m)≤6 ∧
    (∀ t ∈ (_r st).trs, Nat.land m t ≠ 0) := by
  obtain ⟨hmsrc,hpred⟩:=List.mem_filter.mp hm
  have hsrc:m ∈ st.below ++ st.pds ++ st.tds :=
    (PB._fQ m _).mp hmsrc
  dsimp only [_r]
  simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    Nat.beq_eq,Nat.ble_eq,List.all_eq_true] at hpred
  rcases hpred with ⟨⟨⟨⟨hforced,hprev0⟩,hbr0⟩,hpop0⟩,htrs0⟩
  refine ⟨hsrc, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hb:Nat.beq (Nat.land m st.prevM) 0=true:=Nat.beq_eq.mpr h0
    rw [hb] at hprev0
    cases hprev0
  · simpa [_hF] using hforced
  · simp only [Nat.beq_eq,Nat.ble_eq]
    rcases hbr0 with hbrz | hbrnz
    · exact Or.inl hbrz
    · right
      intro heq
      have hb:Nat.beq (Nat.land m _) _=true:=Nat.beq_eq.mpr heq
      rw [hb] at hbrnz
      cases hbrnz
  · simpa [FE._aL] using hpop0
  · intro t ht h0
    have hbt:=htrs0 t ht
    have hb:Nat.beq (Nat.land m t) 0=true:=Nat.beq_eq.mpr h0
    rw [hb] at hbt
    cases hbt
theorem _cW (cfg : FC._T) (st : PB._b4) (_j : List Nat) (_bj : _j ∈ PB._bZ none cfg.rB cfg.s0 st) (hfull3 : _j.length = 3 → Nat.lor (Nat.lor (PB._b _j 0) (PB._b _j 1)) (PB._b _j 2) = (Nat.shiftLeft 1 st.below.length) - 1) : 1 ≤ _j.length ∧ _j ∈ FC._am cfg (_r st) := by
  unfold PB._bZ at _bj
  dsimp only at _bj
  simp only [PB._bY,List.mem_append,List.mem_map] at _bj
  rcases _bj with (⟨a,ha,rfl⟩ | hmem2) | hmem3
  · obtain ⟨hsrc,_eN,hforced,hbr,hpop,htrs⟩ :=
      _aY cfg st a ha
    exact ⟨by simp, FE._hx cfg (_r st) a
      hsrc _eN hforced hbr hpop htrs⟩
  · obtain ⟨a,b,rfl,ha2,hb2,hab⟩ :=
      _ew _ _ _ _j hmem2
    obtain ⟨ha1,hpopa⟩:=List.mem_filter.mp ha2
    obtain ⟨hb1,hpopb⟩:=List.mem_filter.mp hb2
    simp only [Nat.ble_eq] at hpopa hpopb
    obtain ⟨hsrc_a,hprev_a,hforced_a,hbr_a,_,htrs_a⟩ :=
      _aY cfg st a ha1
    obtain ⟨hsrc_b,hprev_b,hforced_b,hbr_b,_,htrs_b⟩ :=
      _aY cfg st b hb1
    refine ⟨by simp, FE._hy cfg (_r st) a b hab
      hsrc_a hsrc_b hprev_a hprev_b hforced_a hforced_b hbr_a hbr_b ?_ ?_ htrs_a htrs_b⟩
    · simpa [_r,FE._aL] using hpopa
    · simpa [_r,FE._aL] using hpopb
  · obtain ⟨a,b,c,rfl,ha3,hb3,hc3,hab,hbc⟩ :=
      _eb _ _ _ _ _j hmem3
    obtain ⟨ha2,hpopa⟩:=List.mem_filter.mp ha3
    obtain ⟨hb2,hpopb⟩:=List.mem_filter.mp hb3
    obtain ⟨hc2,hpopc⟩:=List.mem_filter.mp hc3
    obtain ⟨ha1,_⟩:=List.mem_filter.mp ha2
    obtain ⟨hb1,_⟩:=List.mem_filter.mp hb2
    obtain ⟨hc1,_⟩:=List.mem_filter.mp hc2
    simp only [Nat.ble_eq] at hpopa hpopb hpopc
    obtain ⟨hsrc_a,hprev_a,hforced_a,hbr_a,_,htrs_a⟩ :=
      _aY cfg st a ha1
    obtain ⟨hsrc_b,hprev_b,hforced_b,hbr_b,_,htrs_b⟩ :=
      _aY cfg st b hb1
    obtain ⟨hsrc_c,hprev_c,hforced_c,hbr_c,_,htrs_c⟩ :=
      _aY cfg st c hc1
    have _b6:Nat.lor (Nat.lor a b) c =
        (Nat.shiftLeft 1 (_r st).below.length) - 1 := by
      simpa [_r,PB._b] using hfull3 rfl
    refine ⟨by simp, FE._hz cfg (_r st) a b c hab hbc _b6
      hsrc_a hsrc_b hsrc_c hprev_a hprev_b hprev_c hforced_a hforced_b hforced_c
      hbr_a hbr_b hbr_c ?_ ?_ ?_ htrs_a htrs_b htrs_c⟩
    · simpa [_r,FE._aL] using hpopa
    · simpa [_r,FE._aL] using hpopb
    · simpa [_r,FE._aL] using hpopc
theorem _cd (P:Type) [PartialOrder P] [Fintype P]
  (_e:P → P → Prop)
  (_hp:∀ x:P, ¬ _e x x)
  (_fc:∀ x y:P,x ≠ y → _e x y∨_e y x)
  (_cf:∀ x y z:P,_e x y → _e y z → _e x z)
  (r u:ℕ) (hr1:1 ≤ r) (hr2:r≤2) (hru:r ≤ u)
  (hs0:(PB._d P 0).ncard=2)
  (_cF:(PB._f P _e (r - 1)).length≤16) :
  let s0 := (PB._d P 0).ncard
  let ns1 := (PB._d P 1 ∩ PB._aa P r).ncard
  let _X := if Nat.beq r 0 then 0 else if Nat.beq r 1 then s0 else s0 + ns1
  let nb := PB._c (PB._k P _e r u)
  FC._ad _X nb =
   FC._b7 u
    (PB._c (PB._f P _e (r - 1))) := by
 classical
 have hb0 : PB._bm P 0 = PB._d P 0 := by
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
    (PB._bm P (r - 1)).ncard := by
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
     exact ⟨hx,PB._bk P 1 ⟨1,le_refl 1,hx⟩⟩
    ·rintro ⟨hx,_⟩
     exact ⟨hx, PB._bk P 2 ⟨1, by omega, hx⟩⟩
   have hb:=(PB._ch P _e 1
    (by omega) (by omega)).1
   simpa [PB._N,hinter] using hb
 have _hV:∃ suf,
   PB._k P _e r u =
    PB._k P _e r (r - 1) ++ suf := by
  obtain ⟨suf,heq,_⟩ :=
   PB._Y P _e r (r - 1) u (by omega)
  exact ⟨suf,heq⟩
 have hkeep:=PB._dH P _e r u hr1 _hV
  (PB._gv P _e r (r - 1) (by omega))
 have _iv := PB._dZ P (by
  intro _a S inst hdown
  exact ⟨_,PB._fd _a S hdown⟩)
  _e _hp _fc _cf r u hr1
 have hext:=PB._cB P _e r u
  hkeep _iv
 change FC._ad
  (if Nat.beq r 0 then 0 else if Nat.beq r 1 then
   (PB._d P 0).ncard
  else (PB._d P 0).ncard +
   (PB._d P 1 ∩ PB._aa P r).ncard)
  (PB._c (PB._k P _e r u)) =
   FC._b7 u
    (PB._c
     (PB._f P _e (r - 1)))
 rw [FE._hM,
  _cE P _e (r - 1) u _cF,hcnt,hext]
theorem _fH (P:Type) [PartialOrder P] [Fintype P]
  (_hD:3 ≤ Fintype.card P)
  (_e:P → P → Prop)
  (_hp:∀ x:P, ¬ _e x x)
  (_fc:∀ x y:P,x ≠ y → _e x y∨_e y x)
  (_cf:∀ x y z:P,_e x y → _e y z → _e x z)
  (r:ℕ) (hr1:1 ≤ r) (hr2:r≤2)
  (hs0:(PB._d P 0).ncard=2)
  (_cF:(PB._f P _e (r - 1)).length≤16) :
  let s0 := (PB._d P 0).ncard
  let ns1 := (PB._d P 1 ∩ PB._aa P r).ncard
  let _X := if Nat.beq r 0 then 0 else if Nat.beq r 1 then s0 else s0 + ns1
  FC._ad _X
    (PB._c (PB._f P _e r)) =
   PB._c (PB._f P _e (r - 1)) := by
 have h:=_cd P _e _hp _fc _cf r
  (Fintype.card P) hr1 hr2 (by omega) hs0 _cF
 rw [_cE P _e (r - 1) (Fintype.card P) _cF] at h
 simpa [PB._f] using h
open PB in private theorem _fr (P : Type) [PartialOrder P] [Fintype P] (lk : ℕ) (hlk : _bl lk P) : 1 ≤ (_d P 0).ncard := by
 have hM0 : (_d P 0).ncard = 3 ∨ (_d P 0).ncard = 2 := by
  rw [_bd]
  unfold _bl at hlk
  split_ifs at hlk <;> first
   | exact Or.inl hlk
   | exact Or.inr hlk.1
 omega
set_option maxHeartbeats 1600000 in
open PB in
theorem _fI (P:Type) [PartialOrder P] [Fintype P]
    (_de:¬ ∃ L:Set P,L.Nonempty∧(∃ y,y ∉ L) ∧ ∀ x ∈ L, ∀ y ∉ L,x < y)
    (_dw:∃ s:Finset P,(s:Set P).Pairwise (fun a b => ¬ a ≤ b)∧s.card=3 ∧
      ∀ t:Finset P,(t:Set P).Pairwise (fun a b => ¬ a ≤ b) → t.card≤3)
    (_cV:∀ x:P,({y:P | ¬ x ≤ y ∧ ¬ y ≤ x}:Set P).ncard≤6)
    (_ee:¬ (∃ x y:P,x ≠ y∧(∀ k:P,k < x ↔ k < y) ∧
      ∀ p ∈ [(x,y),(y,x)], ∀ a b:P,p.1 < a → ¬ p.2 < a → p.1 < b → ¬ p.2 < b →
        a < b∨a=b∨b < a))
    (_dX:¬ (∃ x y:P,x ≠ y∧(∀ k:P,x < k ↔ y < k) ∧
      ∀ p ∈ [(x,y),(y,x)], ∀ a b:P,a < p.1 → ¬ a < p.2 → b < p.1 → ¬ b < p.2 →
        b < a∨a=b∨a < b))
    (_cz :
      let cnt (_f2 : List (P × P)) :=
        Nat.card {σ : P ≃ Fin (Fintype.card P) //
          (∀ a b:P,a < b → σ a < σ b) ∧ ∀ c ∈ _f2, σ c.1 < σ c.2}
      ¬ (∃ x y u v:P,x ≠ y∧u ≠ v ∧
        ∀ p ∈ [(x,y),(y,x)], ∀ q ∈ [(u,v),(v,u)],
          cnt [p]+cnt [p,q] ≤ cnt []))
    (_jh :
      let ext : Finset (P ≃ Fin (Fintype.card P)) := by
        classical
        exact Finset.univ.filter (fun rank => StrictMono rank)
      ¬ (∃ x y:P,x ≠ y ∧
        1 / 3≤((ext.filter (fun r => r x < r y)).card:ℚ) / ext.card ∧
        ((ext.filter (fun r => r x < r y)).card:ℚ) / ext.card≤2 / 3))
    (lk r:ℕ) (hr:r≤2) (hlk:PB._bl lk P)
    (_e:P → P → Prop)
    (_b3:∀ x y:P,_e x y ↔ 2 * PB._bi P [] < 3 * PB._bi P [(x,y)])
    (_b5:(PB._f P _e r).length≤16)
    (_ek:PB._N r (PB._d P 0).ncard
      (PB._d P 1 ∩ PB._aa P r).ncard
      (PB._d P 2 ∩ PB._aa P r).ncard ≤
      (PB._f P _e r).length)
    (_ir:∀ i (hi:i < (PB._f P _e r).length),
      (PB._f P _e r)[i] ∈ PB._bm P r ↔
        i < PB._N r (PB._d P 0).ncard
          (PB._d P 1 ∩ PB._aa P r).ncard
          (PB._d P 2 ∩ PB._aa P r).ncard)
    (rps pds trs tds:List ℕ)
    (_cb:PB._G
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
      FC._ap lk r s0 s1 s2
        (PB._c _a) (PB._B _a)
        (PB._t _a) trs=some gpsFast ∧
      ∀ c,FC._aH r s0 s1 s2
        (PB._c _a) (PB._B _a)
        (PB._t _a) pds tds gpsFast c ≠ some true := by
  classical
  let _a := _f P _e r
  let s0 := (_d P 0).ncard
  let s1 := (_d P 1 ∩ _aa P r).ncard
  let s2 := (_d P 2 ∩ _aa P r).ncard
  let _g := _N r s0 s1 s2
  let perm := _e2 _a _e _g
  let E := _bi P []
  let C1 : ℕ → ℕ → ℕ := fun u v =>
    if hu:u < _a.length then
      if hv:v < _a.length then _bi P [(_a[u],_a[v])] else 0
    else 0
  let _a0 : Finset ℕ :=
    ((0 :: _ar (_c _a) pds tds).toFinset).filter
      (fun M => Nat.land M ((Nat.shiftLeft 1 _g) - 1) =
        (Nat.shiftLeft 1 _g) - 1)
  obtain ⟨_dF,hirr0,htot0,htrans0,hmono0⟩ :=
    _fM P _cz _jh
  have _hp : ∀ x : P, ¬ _e x x := by
    intro x hx
    exact hirr0 x ((_b3 x x).mp hx)
  have _fc : ∀ x y : P, x ≠ y → _e x y ∨ _e y x := by
    intro x y hxy
    rcases htot0 x y hxy with h | h
    · exact Or.inl ((_b3 x y).mpr h)
    · exact Or.inr ((_b3 y x).mpr h)
  have _cf : ∀ x y z : P, _e x y → _e y z → _e x z := by
    intro x y z hxy hyz
    exact (_b3 x z).mpr
      (htrans0 x y z ((_b3 x y).mp hxy) ((_b3 y z).mp hyz))
  have _iB : ∀ x y : P, x < y → _e x y := by
    intro x y hxy
    exact (_b3 x y).mpr (hmono0 x y hxy)
  obtain ⟨s3,hs3,_i0,_cC⟩:=_dw
  have _ga : 3 ≤ Fintype.card P := by
    have h:=Finset.card_le_univ s3
    simpa [_i0] using h
  have hs0:1 ≤ s0:=_fr P lk hlk
  have _ab:_a.Nodup:=_a5 P _e r
  have _bp:_g ≤ _a.length:=_ek
  have hbmem:∀ i (hi:i < _g),
      _a[i]'(Nat.lt_of_lt_of_le hi _bp) ∈ _bm P r := by
    intro i hi
    exact (_ir i (Nat.lt_of_lt_of_le hi _bp)).2 hi
  obtain ⟨suf0,_kM,_⟩ :=
    _Y P _e r 0 (Fintype.card P) (Nat.zero_le _)
  have hpref0' : ∃ suf, _a = _S _e (_d P 0) ++ suf := by
    refine ⟨suf0, ?_⟩
    simpa [_a,_f,_k,_Q] using _kM
  obtain ⟨suf2,_kN,_⟩ :=
    _Y P _e r 2 (Fintype.card P) (by omega)
  have hpref2' : ∃ suf, _a = _k P _e r 2 ++ suf := by
    exact ⟨suf2,_kN⟩
  obtain ⟨hplen,_i1,_kr,_ks⟩ :=
    _gO _a _e _g _ab _bp _hp _fc _cf
  have htopo :
      perm ∈ _aV _g _g (_az r s0 s1 s2 _g (_c _a)) 0 := by
    exact _cl P _e _hp _fc _cf _iB
      r hr _a rfl hpref2' _bp perm hplen _i1 _kr _ks
  have hdef :
      let n := (_c _a).length
      let full := (Nat.shiftLeft 1 n) - 1
      let _s := (_m n 0).map fun i =>
        Nat.xor (_b (_c _a) i) (Nat.shiftLeft 1 i)
      _aW full (_c _a) _s (_B _a) perm = true := by
    exact _cM P
      (fun vs hn hl m q hb => _aN vs hn hl m q hb)
      _cz _e _dF _b3 _iB _hp _cf r _g _b5 _bp hbmem
      perm _i1 _kr _ks
  have hm0 :
      (Nat.beq lk 3 || Nat.beq lk 4 || Nat.beq lk 5)=true →
      _ec lk (_b (_t _a) 0) (_b (_t _a) 1) = true := by
    intro hm
    exact _h3 P lk r _e hlk hpref0' hm
  have hvg1:=_h4 P _ee _e r _g _bp hbmem
  have hvg2:=_h5 P _cV _dX _e r
  have hind:=_h6 P _de _e r _g _b5 _bp hbmem
  have htr:=_is P _cz _e r _g _bp hbmem rps pds trs tds _cb
  obtain ⟨gps,hlocal,_bj⟩ :=
    _e9 lk r s0 s1 s2
      (_c _a) (_B _a) (_t _a) trs perm
      hm0 hvg1 hvg2 hind htr htopo hdef
  obtain ⟨gpsFast,hlocalFast,hmemFast⟩ :=
    FE._d1 lk r s0 s1 s2
      (_c _a) (_B _a) (_t _a) trs gps perm
      hlocal _bj
  have herase:=_eB _a _ab _cC rps pds trs tds _cb
  obtain ⟨hW0,hpred,hWD⟩ :=
    _eo _a _ab pds tds herase
  obtain ⟨α,hE,hC⟩ :=
    _d7 P _cC _e r _g _bp _ir rps pds trs tds _cb
  have hidx_ne:∀ u (hu:u < _a.length) v (hv:v < _a.length),
      u ≠ v → _a[u] ≠ _a[v] := by
    intro u hu v hv huv heq
    exact huv (_ab.getElem_inj_iff.mp heq)
  obtain ⟨den,num,split⟩ :=
    OMA.R_wp_1_3_2_3_conjecture_R1.comparison_counts P
  have hCsum:∀ u < _a.length, ∀ v < _a.length,u ≠ v →
      C1 u v + C1 v u = E := by
    intro u hu v hv huv
    have hne:=hidx_ne u hu v hv huv
    have hh:=split.1 [] _a[u] _a[v] hne
    simpa only [C1,E,dif_pos hu,dif_pos hv,List.nil_append,_bi] using hh
  have hheavy:∀ u v,_v u v perm=true →
      (_b (_c _a) v).testBit u=false →
      2 * E < 3 * C1 u v := by
    intro u v huv _dY
    obtain ⟨hu,hv,_⟩:=_cZ u v perm _i1 huv
    have hu' := _kr u hu
    have hv' := _kr v hv
    have hprec:=(_ks u hu' v hv').mp huv
    have hh:=(_b3 _ _).mp hprec
    simpa [E,C1,Nat.lt_of_lt_of_le hu' _bp,Nat.lt_of_lt_of_le hv' _bp] using hh
  have hnobal:∀ x < _g, ∀ y,_g ≤ y → y < _a.length →
      (_b (_c _a) y).testBit x=false →
      (_b (_c _a) x).testBit y=false →
      2 * E < 3 * C1 x y ∨ 2 * E < 3 * C1 y x := by
    intro x hx y hy hylen hxy hyx
    have hxlen:x < _a.length:=Nat.lt_of_lt_of_le hx _bp
    have hne : x ≠ y := by omega
    rcases _fc _a[x] _a[y] (hidx_ne x hxlen y hylen hne) with h | h
    · left
      simpa [E,C1,hxlen,hylen] using (_b3 _ _).mp h
    · right
      simpa [E,C1,hxlen,hylen] using (_b3 _ _).mp h
  refine ⟨gpsFast,hlocalFast, ?_⟩
  intro c
  rw [FE._eY r s0 s1 s2
    (_c _a) (_B _a) (_t _a) pds tds gpsFast c
    hs0 (by simpa [_fb, _l] using hpred)]
  apply _ej r s0 s1 s2
    (_c _a) (_B _a) (_t _a) pds tds gpsFast c
    (_e4 _a) (_e5 _a) E C1 _a0 α perm
  · simp [_fb,_l]
  · simpa [_l,_g] using _bp
  · simpa [_l] using hpred
  · exact hW0
  · simpa [_l] using hWD
  · intro u hu v hv huv
    have hu' : u < _a.length := by simpa [_l] using hu
    have hv' : v < _a.length := by simpa [_l] using hv
    exact (_em _a _ab rps pds trs tds _cb u v hu' hv' huv).1
  · intro u hu v hv huv D hD
    have hu' : u < _a.length := by simpa [_l] using hu
    have hv' : v < _a.length := by simpa [_l] using hv
    simpa [_l] using
      (_em _a _ab rps pds trs tds _cb u v hu' hv' huv).2 D hD
  · exact _dF
  · intro M hM
    simpa [_a0,_g] using hM
  · exact hE
  · intro u hu v hv huv huvB
    have hu' : u < _a.length := by simpa [_l] using hu
    have hv' : v < _a.length := by simpa [_l] using hv
    have hh:_bi P [(_a[u],_a[v])] =
        ∑ M ∈ _a0, α M * _e5 _a u v M :=
      hC u hu' v hv' huv huvB
    simpa only [C1,dif_pos hu',dif_pos hv'] using hh
  · intro u hu v hv huv
    exact hCsum u (by simpa [_l] using hu)
      v (by simpa [_l] using hv) huv
  · exact hmemFast
  · exact _i1
  · simpa [_g] using _kr
  · simpa using hheavy
  · simpa [_g,_l] using hnobal
  · intro u hu v hv huvB hnuv hnvu hheavy'
    have hu' : u < _a.length := by simpa [_l] using hu
    have hv' : v < _a.length := by simpa [_l] using hv
    have hh : 2 * _bi P [] < 3 * _bi P [(_a[u], _a[v])] := by
      simpa [E,C1,hu',hv'] using hheavy'
    simpa [_a,_g] using
      _c1 P
        (fun vs hn hl m q hb => _aN vs hn hl m q hb)
        _cV _cz _dF _e r _g u v _b5 _bp _ir hu' hv' hnuv hnvu hh
theorem _ex (cfg : FC._T) (st _H : PB._b4) (_j : List Nat) (hd : PB._dK cfg.leafKind cfg.rB cfg.s0 false [] none st _j = some _H) (_b5 : _H.below.length ≤ 16) (hdepth14 : _H.depth ≤ 14) (_hV : cfg.hasPrev = true → cfg.rB ≤ _H.depth → FC._cw (FC._aS (FC._ad (if Nat.beq cfg.rB 0 then 0 else if Nat.beq cfg.rB 1 then cfg.s0 else cfg.s0 + _H.s1) _H.below)) (FC._cN cfg.prevPrefsBSTs _H.depth) = true) (hmono_dead : FC._dP cfg.leafKind cfg.rB _H.depth cfg.s0 _H.s1 _H.s2 _H.below _H.outL _H.incL = false) : FE._aX cfg (_r st) _j = some (_r _H) := by
  classical
  unfold PB._dK at hd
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
        let _i8 :=
          if Nat.beq _j.length 1 then false
          else if Nat.beq _j.length 2 then
            PB._u
              (Nat.xor full
                (Nat.lor (PB._b _j 0)
                  (PB._b _j 1))) st.rps
          else
            !Nat.beq
              (Nat.lor
                (Nat.lor (PB._b _j 0)
                  (PB._b _j 1))
                (PB._b _j 2)) full ||
            PB._u
              (Nat.xor full
                (Nat.lor (PB._b _j 0)
                  (PB._b _j 1))) st.rps ||
            PB._u
              (Nat.xor full
                (Nat.lor (PB._b _j 0)
                  (PB._b _j 2))) st.rps ||
            PB._u
              (Nat.xor full
                (Nat.lor (PB._b _j 1)
                  (PB._b _j 2))) st.rps
        change (if _i8=true then none else _)=some _H at hd
        by_cases hw:_i8=true
        · rw [if_pos hw] at hd
          cases hd
        · rw [if_neg hw] at hd
          have _bj : _j ∈ PB._bZ none cfg.rB cfg.s0 st := by
            apply (PB._dy _j _).mp
            cases h:PB._bD _j
                (PB._bZ none cfg.rB cfg.s0 st) with
            | false => simp [h] at hm
            | true => rfl
          have hltrue :
              PB._bI cfg.rB st.depth cfg.leafKind _j = true := by
            cases h:PB._bI cfg.rB st.depth cfg.leafKind _j with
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
                have hwtrue : _i8 = true := by
                  dsimp only [_i8]
                  rw [h3,h]
                  rfl
                exact False.elim (hw hwtrue)
              | true => rfl
            exact Nat.eq_of_beq_eq_true hb
          have hfastmem :
              _j ∈ FC._am cfg (_r st) :=
            (_cW cfg st _j _bj hfull3).2
          rcases hadd:PB._W
              st.below.length ((Nat.shiftLeft 1 st.below.length) - 1) 0 _j
              st.below st.outL st.rps st.pds st.trs st.tds with
            ⟨nb,no,nrps,npds,ntrs,ntds⟩
          rw [hadd] at hd
          try dsimp only at hd
          let ni := ni0 ++ _j.map
            (fun m => PB._w (Nat.xor full m)+(_j.length - 1))
          let badL :=
            if Nat.beq cfg.s0 2 then
              Nat.ble
                (PB._w
                  (Nat.xor (PB._b no 0)
                    (Nat.land (PB._b no 0)
                      (PB._b no 1))) +
                  (6 - PB._b ni 1)) 1
            else
              Nat.ble
                (PB._w
                  (Nat.xor (PB._b no 0)
                    (Nat.land (PB._b no 0)
                      (PB._b no 1))) +
                  (6 - PB._b ni 1)) 1 ||
              Nat.ble
                (PB._w
                  (Nat.xor (PB._b no 0)
                    (Nat.land (PB._b no 0)
                      (PB._b no 2))) +
                  (6 - PB._b ni 2)) 1 ||
              Nat.ble
                (PB._w
                  (Nat.xor (PB._b no 1)
                    (Nat.land (PB._b no 1)
                      (PB._b no 2))) +
                  (6 - PB._b ni 2)) 1
          change (if badL=true then none else _)=some _H at hd
          by_cases hL:badL=true
          · rw [if_pos hL] at hd
            cases hd
          · rw [if_neg hL] at hd
            have heq:=Option.some.inj hd
            subst _H
            have hpguard :
                (cfg.hasPrev && Nat.ble cfg.rB (st.depth+1) &&
                  !FC._cw
                    (FC._aS
                      (FC._ad
                        (if Nat.beq cfg.rB 0 then 0
                         else if Nat.beq cfg.rB 1 then cfg.s0
                         else cfg.s0 +
                           (if Nat.beq st.depth 0 then _j.length else st.s1))
                        nb))
                    (FC._cN cfg.prevPrefsBSTs (st.depth + 1))) = false := by
              cases hc:cfg.hasPrev with
              | false => rfl
              | true =>
                cases hb:Nat.ble cfg.rB (st.depth+1) with
                | false => rfl
                | true =>
                  have hp:FC._cw
                      (FC._aS
                        (FC._ad
                          (if Nat.beq cfg.rB 0 then 0
                           else if Nat.beq cfg.rB 1 then cfg.s0
                           else cfg.s0 +
                             (if Nat.beq st.depth 0 then _j.length else st.s1))
                          nb))
                      (FC._cN cfg.prevPrefsBSTs (st.depth+1))=true :=
                    _hV hc (Nat.le_of_ble_eq_true hb)
                  rw [hp]
                  rfl
            have hsize :
                (Nat.ble 17 nb.length || Nat.ble 15 (st.depth + 1)) = false := by
              have hlen16' : nb.length≤16:=_b5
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
                FC._dP cfg.leafKind cfg.rB (st.depth+1) cfg.s0
                  (if Nat.beq st.depth 0 then _j.length else st.s1)
                  (if Nat.beq st.depth 1 then _j.length else st.s2)
                  nb no ni=false:=hmono_dead
            unfold FE._aX
            rw [if_neg (not_not_intro hfastmem)]
            unfold _r
            dsimp only
            simp only [FE._ix,
              hltrue,Bool.not_true,Bool.false_eq_true,if_false,
              FE._hO,hi,
              _hR,FE._U]
            change (if _i8=true then none else _)=_
            rw [if_neg hw]
            have hadd_fast:FC._W
                st.below.length ((Nat.shiftLeft 1 st.below.length) - 1) 0 _j
                st.below st.outL st.rps st.pds st.trs st.tds =
                (nb, no, nrps, npds, ntrs, ntds) := by
              rw [_ha]
              exact hadd
            simp only [hadd_fast,FE._g0,
              FE._U,FE._aL]
            dsimp only [ni,full] at hmono'
            change (if badL=true then none else _)=_
            rw [if_neg hL]
            rw [if_neg (by rw [hpguard]; decide)]
            rw [if_neg (by rw [hmono']; decide)]
            rw [if_neg (by rw [hsize]; decide)]
set_option maxHeartbeats 1200000 in open PB in theorem _fJ (P : Type) [PartialOrder P] [Fintype P] (_de : ¬ ∃ L : Set P, L.Nonempty ∧ (∃ y, y ∉ L) ∧ ∀ x ∈ L, ∀ y ∉ L, x < y) (rigid : ∀ (e : P ≃o P) (x : P), e x = x) (_dw : ∃ s : Finset P, (s : Set P).Pairwise (fun a b => ¬ a ≤ b) ∧ s.card = 3 ∧ ∀ t : Finset P, (t : Set P).Pairwise (fun a b => ¬ a ≤ b) → t.card ≤ 3) (_ee : ¬ (∃ x y : P, x ≠ y ∧ (∀ k : P, k < x ↔ k < y) ∧ ∀ p ∈ [(x, y), (y, x)], ∀ a b : P, p.1 < a → ¬ p.2 < a → p.1 < b → ¬ p.2 < b → a < b ∨ a = b ∨ b < a)) (_e : P → P → Prop) (cfg : FC._T) (hr : cfg.rB ≤ 2) (hlk0 : cfg.leafKind = 0 → cfg.rB = 0) (hlk : PB._bl cfg.leafKind P) (_b5 : (PB._f P _e cfg.rB).length ≤ 16) (hinit : PB._P P _e cfg.rB 0 (PB._aQ cfg.leafKind)) (_fN : ∀ t st, PB._P P _e cfg.rB t st → PB._F P _e cfg.rB (t + 1) ≠ [] → (PB._k P _e cfg.rB (t + 1)).length ≤ 16 → t + 1 ≤ 14 → ∃ _H, FE._aX cfg (_r st) ((PB._F P _e cfg.rB (t + 1)).map (PB._i (PB._k P _e cfg.rB t))) = some (_r _H) ∧ PB._P P _e cfg.rB (t + 1) _H) : ∃ K _ah, 1 ≤ K ∧ K ≤ 14 ∧ cfg.rB ≤ K ∧ PB._cQ P _e cfg.rB K ≠ [] ∧ (∀ c rest, PB._cQ P _e cfg.rB K = c :: rest → c ∈ FC._am cfg (_r (PB._aQ cfg.leafKind))) ∧ FE._ax cfg (_r (PB._aQ cfg.leafKind)) (PB._cQ P _e cfg.rB K) = some (_r _ah) ∧ _ah.depth = K ∧ _ah.s1 = (PB._d P 1 ∩ PB._aa P cfg.rB).ncard ∧ _ah.s2 = (PB._d P 2 ∩ PB._aa P cfg.rB).ncard ∧ _ah.below = PB._c (PB._f P _e cfg.rB) ∧ _ah.outL = PB._B (PB._f P _e cfg.rB) ∧ _ah.incL = PB._t (PB._f P _e cfg.rB) ∧ PB._G _ah.below _ah.rps _ah.pds _ah.trs _ah.tds (fun i j => ∃ (hi : i < (PB._f P _e cfg.rB).length) (hj : j < (PB._f P _e cfg.rB).length), ¬ (PB._f P _e cfg.rB)[i] ≤ (PB._f P _e cfg.rB)[j] ∧ ¬ (PB._f P _e cfg.rB)[j] ≤ (PB._f P _e cfg.rB)[i]) := by
  classical
  have _bp : ∀ t, (_k P _e cfg.rB t).length ≤ 16 := by
    intro t
    by_cases ht:t ≤ Fintype.card P
    · obtain ⟨suf,heq,_⟩ :=
        _Y P _e cfg.rB t (Fintype.card P) ht
      have _cc:=congrArg List.length heq
      change (_f P _e cfg.rB).length =
        (_k P _e cfg.rB t ++ suf).length at _cc
      simp only [List.length_append] at _cc
      omega
    · rw [_ba P _e cfg.rB t (by omega)]
      exact _b5
  have hM0 : (_d P 0).ncard = 3 ∨ (_d P 0).ncard = 2 := by
    rw [_bd]
    have hh:_bl cfg.leafKind P:=hlk
    unfold _bl at hh
    split_ifs at hh <;> first
      | exact Or.inl hh
      | exact Or.inr hh.1
  have hM0two : cfg.leafKind ≠ 0 → (_d P 0).ncard = 2 := by
    intro h
    rw [_bd]
    have hh:_bl cfg.leafKind P:=hlk
    unfold _bl at hh
    split_ifs at hh <;> first
      | contradiction
      | exact hh.1
  have _gx : ∃ k, _d P (k + 1) ∩ _aa P cfg.rB = ∅ := by
    refine ⟨Fintype.card P, ?_⟩
    apply Set.ext
    intro x
    constructor
    · intro hx
      obtain ⟨t,ht,hxt⟩:=_dl P x
      have hne : t ≠ Fintype.card P + 1 := by omega
      exact (Set.disjoint_left.mp (_bo P hne)) hxt hx.1
    · intro hx
      exact hx.elim
  let K := Nat.find _gx
  have hKempty:_d P (K+1) ∩ _aa P cfg.rB = ∅ :=
    Nat.find_spec _gx
  have hKminimal : ∀ t < K, _d P (t + 1) ∩ _aa P cfg.rB ≠ ∅ := by
    intro t ht
    exact Nat.find_min _gx ht
  have hnonempty : ∀ t < K, _F P _e cfg.rB (t + 1) ≠ [] := by
    intro t ht hnil
    apply hKminimal t ht
    apply Set.ext
    intro x
    constructor
    · intro hx
      have hm:=(_ay
        (_al (_k P _e cfg.rB t) _e)
        (_d P (t+1) ∩ _aa P cfg.rB) x).2 hx
      change x ∈ _F P _e cfg.rB (t+1) at hm
      rw [hnil] at hm
      exact List.not_mem_nil hm
    · intro hx
      exact hx.elim
  have _kO : (_d P 1 ∩ _aa P cfg.rB).Nonempty := by
    by_cases hr0:cfg.rB=0
    · rw [hr0]
      exact _ez P _de rigid _dw
    · have hlk' : cfg.leafKind ≠ 0 := by
        intro h
        exact hr0 (hlk0 h)
      obtain ⟨h1,_⟩ :=
        _cL P rigid _dw _ee (hM0two hlk')
      obtain ⟨x,hx⟩:=h1
      refine ⟨x,hx, ?_⟩
      apply _bk P cfg.rB
      exact ⟨1, by omega, hx⟩
  have hKpos : 1 ≤ K := by
    by_contra h
    have _c0 : K = 0 := by omega
    rw [_c0] at hKempty
    obtain ⟨x,hx⟩:=_kO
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
      _cL P rigid _dw _ee (hM0two hlk')
    obtain ⟨x,hx⟩:=h2
    have hxH : x ∈ _aa P cfg.rB := by
      apply _bk P cfg.rB
      exact ⟨2, by omega, hx⟩
    have hx' : x ∈ _d P (K + 1) ∩ _aa P cfg.rB := by
      simpa [hK1] using And.intro hx hxH
    rw [hKempty] at hx'
    exact hx'
  have hrec:∀ t,
      _k P _e cfg.rB (t+1) =
        _k P _e cfg.rB t ++ _F P _e cfg.rB (t + 1) := by
    intro t
    rfl
  have hlenlower:∀ t ≤ K,
      (_d P 0).ncard + t ≤ (_k P _e cfg.rB t).length := by
    intro t ht
    induction t with
    | zero =>
        change (_d P 0).ncard ≤
          (_S _e (_d P 0)).length
        rw [_aj]
    | succ t ih =>
        have htK : t < K := by omega
        have ih' := ih (by omega)
        have hn:=hnonempty t htK
        have hp : 1 ≤ (_F P _e cfg.rB (t + 1)).length := by
          cases h:_F P _e cfg.rB (t+1) with
          | nil => exact False.elim (hn h)
          | cons x xs => simp [h]
        rw [hrec,List.length_append]
        omega
  have hKle : K ≤ 14 := by
    have h:=hlenlower K (le_refl K)
    have hb:=_bp K
    rcases hM0 with h | h <;> omega
  have _f9 : ∀ t, K ≤ t → _k P _e cfg.rB t = _k P _e cfg.rB K := by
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
            _gW P cfg.rB (K + 1) hKempty (t + 1) (by omega)
          have hn : _F P _e cfg.rB (t + 1) = [] := by
            cases h:_F P _e cfg.rB (t+1) with
            | nil => rfl
            | cons x xs =>
                have hx : x ∈ _F P _e cfg.rB (t + 1) := by rw [h]; simp
                change x ∈ _S (_al (_k P _e cfg.rB t) _e)
                  (_d P (t+1) ∩ _aa P cfg.rB) at hx
                have hx' := (_ay _ _ x).1 hx
                rw [hs] at hx'
                exact hx'.elim
          rw [hrec,hn,List.append_nil,ih hKt]
  have _b6 : _k P _e cfg.rB K = _f P _e cfg.rB := by
    have ht:=_f9 (max K (Fintype.card P)) (Nat.le_max_left _ _)
    have hf:=_ba P _e cfg.rB
      (max K (Fintype.card P)) (Nat.le_max_right _ _)
    exact ht.symm.trans hf
  have happend:∀ (a b:List (List Nat)) st,
      FE._ax cfg st (a ++ b) =
        match FE._ax cfg st a with
        | none => none
        | some st' => FE._ax cfg st' b := by
    intro a
    induction a with
    | nil => intro b st; rfl
    | cons c a ih =>
        intro b st
        simp only [List.cons_append,FE._ax]
        cases h:FE._aX cfg st c with
        | none => rfl
        | some st' => exact ih b st'
  have _gK:∀ t ≤ K, ∃ st,
      FE._ax cfg (_r (_aQ cfg.leafKind))
        (_cQ P _e cfg.rB t)=some (_r st) ∧
      _P P _e cfg.rB t st := by
    intro t ht
    induction t with
    | zero =>
        exact ⟨_aQ cfg.leafKind,rfl,hinit⟩
    | succ t ih =>
        obtain ⟨st, hs, hi⟩ := ih (by omega)
        obtain ⟨next,hn,hni⟩:=_fN t st hi
          (hnonempty t (by omega)) (_bp (t + 1)) (by omega)
        refine ⟨next, ?_,hni⟩
        have hp:_cQ P _e cfg.rB (t+1) =
            _cQ P _e cfg.rB t ++
              [((_F P _e cfg.rB (t+1)).map
                (_i (_k P _e cfg.rB t)))] := by
          simp [_cQ,List.range_succ]
        rw [hp,happend,hs]
        simpa [FE._ax,hn]
  obtain ⟨st,hs,hi⟩:=_gK K (le_refl K)
  have hs2 : st.s2 = (_d P 2 ∩ _aa P cfg.rB).ncard := by
    by_cases hk:K≤1
    · have hK1 : K = 1 := by omega
      have he : _d P 2 ∩ _aa P cfg.rB = ∅ := by simpa [hK1] using hKempty
      simp only [_P] at hi
      simpa [hk,he] using hi.2.2.1
    · simp only [_P] at hi
      simpa [hk] using hi.2.2.1
  have hpne : _cQ P _e cfg.rB K ≠ [] := by
    intro h
    have hl:=congrArg List.length h
    simp [_cQ] at hl
    omega
  refine ⟨K,st,hKpos,hKle,hrK,hpne, ?_,hs, ?_, ?_,hs2, ?_, ?_, ?_, ?_⟩
  · intro c rest hcons
    have hfc:=hs
    rw [hcons] at hfc
    dsimp only [FE._ax] at hfc
    cases hnx:FE._aX cfg (_r (_aQ cfg.leafKind)) c with
    | none => simp [hnx] at hfc
    | some nst =>
        exact FE._bA cfg
          (_r (_aQ cfg.leafKind)) nst c hnx
  · exact hi.1
  · simpa [_P, show K ≠ 0 by omega] using hi.2.1
  · simpa [_P,_b6] using hi.2.2.2.2.1
  · simpa [_P,_b6] using hi.2.2.2.2.2.1
  · simpa [_P,_b6] using hi.2.2.2.2.2.2.1
  · simpa [_P,_b6] using hi.2.2.2.2.2.2.2
open PB in
private theorem _fs (P:Type) [PartialOrder P] [Fintype P]
    (_dw:∃ s:Finset P,(s:Set P).Pairwise (fun a b => ¬ a ≤ b)∧s.card=3 ∧
      ∀ t:Finset P,(t:Set P).Pairwise (fun a b => ¬ a ≤ b) → t.card≤3)
    (_cV:∀ x:P,({y:P | ¬ x ≤ y ∧ ¬ y ≤ x}:Set P).ncard≤6)
    (lk r:ℕ) (hlk1:1 ≤ lk) (hlk5:lk≤5) (hr:r=1∨r=2)
    (hlk:_bl lk P) (hM0:(_d P 0).ncard=2)
    (_bB:List (List ℕ))
    (hs:_c (_f P (fun x y => 2 * _bi P [] < 3 * _bi P [(x,y)]) (r - 1)) ∈ _bB)
    (hc:_bE lk r _bB=true) :
    (_aa P r).ncard ≤ 16 := by
  classical
  let _e : P → P → Prop := fun x y => 2 * _bi P [] < 3 * _bi P [(x, y)]
  have _cC:=_dw.choose_spec.2.2
  have hp : r - 1 ≤ 2 := by omega
  have hb := _ch P _e (r - 1) hp (by omega : 2 ≤ (_d P 0).ncard)
  apply _ep P _e lk r hlk1 hlk5 hr
    (_ca P _e (r - 1)) _bB hs hc
  · apply _d0 P _e r hr hM0
    · simpa only [hb.1] using hb.2.2
    · exact _ff P _e (r - 1)
  · have hg:=_gw P _cC _cV lk r hlk1 hlk5 hr hlk
    refine ⟨hg.1,hg.2.1,hg.2.2.1,hg.2.2.2, ?_⟩
    intro lr_list _ab _bj
    exact _dg P
      (fun ls F => _gX ls F)
      (fun ls f B h => OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z46 ls f B h)
      _cV r hr lr_list _ab _bj
set_option maxHeartbeats 1600000 in
open PB in
theorem _eQ (P:Type) [PartialOrder P] [Fintype P]
    (_de:¬ ∃ L:Set P,L.Nonempty∧(∃ y,y ∉ L) ∧ ∀ x ∈ L, ∀ y ∉ L,x < y)
    (rigid:∀ (e:P ≃o P) (x:P),e x=x)
    (_dw:∃ s:Finset P,(s:Set P).Pairwise (fun a b => ¬ a ≤ b)∧s.card=3 ∧
      ∀ t:Finset P,(t:Set P).Pairwise (fun a b => ¬ a ≤ b) → t.card≤3)
    (_cV:∀ x:P,({y:P | ¬ x ≤ y ∧ ¬ y ≤ x}:Set P).ncard≤6)
    (_ee:¬ (∃ x y:P,x ≠ y∧(∀ k:P,k < x ↔ k < y) ∧
      ∀ p ∈ [(x,y),(y,x)], ∀ a b:P,p.1 < a → ¬ p.2 < a → p.1 < b → ¬ p.2 < b →
        a < b∨a=b∨b < a))
    (_dX:¬ (∃ x y:P,x ≠ y∧(∀ k:P,x < k ↔ y < k) ∧
      ∀ p ∈ [(x,y),(y,x)], ∀ a b:P,a < p.1 → ¬ a < p.2 → b < p.1 → ¬ b < p.2 →
        b < a∨a=b∨a < b))
    (_cz :
      let cnt (_f2 : List (P × P)) :=
        Nat.card {σ : P ≃ Fin (Fintype.card P) //
          (∀ a b:P,a < b → σ a < σ b) ∧ ∀ c ∈ _f2, σ c.1 < σ c.2}
      ¬ (∃ x y u v:P,x ≠ y∧u ≠ v ∧
        ∀ p ∈ [(x,y),(y,x)], ∀ q ∈ [(u,v),(v,u)],
          cnt [p]+cnt [p,q] ≤ cnt []))
    (_jh :
      let ext : Finset (P ≃ Fin (Fintype.card P)) := by
        classical
        exact Finset.univ.filter (fun rank => StrictMono rank)
      ¬ (∃ x y:P,x ≠ y ∧
        1 / 3≤((ext.filter (fun r => r x < r y)).card:ℚ) / ext.card ∧
        ((ext.filter (fun r => r x < r y)).card:ℚ) / ext.card≤2 / 3))
    (lk r:ℕ) (hr:r≤2) (hlk0:lk=0 → r=0) (hlk:PB._bl lk P)
    (_kD:(PB._aa P r).ncard≤16)
    (hasPrev:Bool) (_dE:FC.BST) (prevPrefsBSTs:List FC.BST)
    (_cR _bT:List (List ℕ))
    (hhas0:lk=0 → hasPrev=false)
    (_eN:hasPrev=true →
      1 ≤ r ∧
      (PB._aa P (r - 1)).ncard≤16 ∧
      PB._c
        (PB._f P
          (fun x y => 2 * PB._bi P [] < 3 * PB._bi P [(x,y)]) (r - 1)) ∈ _cR ∧
      FC._cP _dE prevPrefsBSTs _cR=true)
    (hrun:∃ steps tape,
      FC._q (FC._aF lk r hasPrev _dE prevPrefsBSTs)
        steps (FC._bG (FC._aF lk r hasPrev _dE prevPrefsBSTs))
        tape []=some ([],[],_bT)) :
    PB._c
      (PB._f P
        (fun x y => 2 * PB._bi P [] < 3 * PB._bi P [(x, y)]) r) ∈ _bT := by
  classical
  let _e : P → P → Prop := fun x y => 2 * _bi P [] < 3 * _bi P [(x, y)]
  let cfg := FC._aF lk r hasPrev _dE prevPrefsBSTs
  have hp:=_fM P _cz _jh
  have _dF:0 < _bi P []:=hp.1
  have _hp:∀ x, ¬ _e x x:=hp.2.1
  have _fc:∀ x y,x ≠ y → _e x y∨_e y x:=hp.2.2.1
  have _cf:∀ x y z,_e x y → _e y z → _e x z:=hp.2.2.2.1
  have _iB:∀ x y,x < y → _e x y:=hp.2.2.2.2
  obtain ⟨s3,hs3,_i0,_cC⟩:=_dw
  have _hD : 3 ≤ Fintype.card P := by
    have h:=Finset.card_le_univ s3
    omega
  have hs0 : (_d P 0).ncard = if Nat.beq lk 0 then 3 else 2 := by
    by_cases h:lk=0
    · have hh:=hlk
      simp only [_bl,if_pos h] at hh
      simpa [h,_bd] using hh
    · have hh:=hlk
      simp only [_bl,if_neg h] at hh
      split_ifs at hh <;> simpa [h,_bd] using hh.1
  have hs0_cfg : cfg.s0 = (_d P 0).ncard := by
    dsimp [cfg,FC._aF]
    exact hs0.symm
  have hs0ge : 2 ≤ (_d P 0).ncard := by
    rw [hs0]
    split <;> omega
  have _b5 : (_f P _e r).length ≤ 16 := by
    rw [_ca]
    exact _kD
  obtain ⟨_kl,_ek,_ir⟩ :=
    _ch P _e r hr hs0ge
  have _fN:∀ t st,
      _P P _e cfg.rB t st →
      _F P _e cfg.rB (t+1) ≠ [] →
      (_k P _e cfg.rB (t+1)).length≤16 →
      t+1≤14 →
      ∃ _H,
        FE._aX cfg (_r st)
          ((_F P _e cfg.rB (t+1)).map (_i (_k P _e cfg.rB t))) =
          some (_r _H) ∧
        _P P _e cfg.rB (t + 1) _H := by
    intro t st hst hnxt ht16 ht14
    change _P P _e r t st at hst
    change _F P _e r (t+1) ≠ [] at hnxt
    change (_k P _e r (t+1)).length≤16 at ht16
    have _kP:=_c2 P _cC _e _fc _cf r t st hst hnxt
      (fun w hw => _iJ P _cC _cV _e r t st hst ht16 w hw)
      (fun w hw => _iK P _cC _e r t hr st hst w hw)
    have _ko:=_gc P _cC
      (fun a b c d => OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z45 P _cC a b c d) _e r t st hst hnxt
    have hbadL:=_iu P _cV _cz _e _dF
      (fun _ _ => Iff.rfl) _fc _cf lk r t hlk ht16
    obtain ⟨_H,_kE,_jn⟩ :=
      _d8 P _cV _e lk r t hr hlk false []
        (fun h => by cases h) st hst ht16 _kP (_hr P _e lk r t hlk)
        _ko hbadL (fun hh => by cases hh)
    refine ⟨_H, ?_,_jn⟩
    have _if:=_jn
    dsimp only [_P] at _if
    have hnd:_H.depth=t+1:=_if.1
    have hns1 : _H.s1 = (_d P 1 ∩ _aa P r).ncard := by
      simpa [show t + 1 ≠ 0 by omega] using _if.2.1
    have hns2:_H.s2=if t+1≤1 then 0 else (_d P 2 ∩ _aa P r).ncard :=
      _if.2.2.1
    have hnb:_H.below=_c (_k P _e r (t+1)) :=
      _if.2.2.2.2.1
    have hno:_H.outL=_B (_k P _e r (t+1)) :=
      _if.2.2.2.2.2.1
    have hni:_H.incL=_t (_k P _e r (t+1)) :=
      _if.2.2.2.2.2.2.1
    apply _ex cfg st _H
    · simpa only [cfg,FC._aF, ← hs0,Bool.false_eq_true,if_false] using _kE
    · rw [hnb,_l]
      exact ht16
    · rw [hnd]
      exact ht14
    · intro hh hrt
      change hasPrev=true at hh
      rw [hnd] at hrt
      change r ≤ t+1 at hrt
      obtain ⟨hr1,hHprev16,_iQ,_iR⟩:=_eN hh
      have _cF : (_f P _e (r - 1)).length ≤ 16 := by
        rw [_ca]
        exact hHprev16
      have _jT : lk ≠ 0 := by
        intro hz
        have hf:=hhas0 hz
        rw [hf] at hh
        cases hh
      have hs02 : (_d P 0).ncard = 2 := by simpa [_jT] using hs0
      have hextr:=_cd P _e _hp _fc _cf
        r (t+1) hr1 hr hrt hs02 _cF
      have _kQ:=(FE._eP _dE prevPrefsBSTs
        _cR _iR _ _iQ).2 (t + 1) (by omega)
      have harg :
          FC._ad
            (if Nat.beq cfg.rB 0 then 0 else if Nat.beq cfg.rB 1 then cfg.s0 else cfg.s0+_H.s1)
            _H.below =
          FC._b7 (t+1)
            (_c (_f P _e (r - 1))) := by
        dsimp only [cfg,FC._aF]
        rw [← hs0,hns1,hnb]
        exact hextr
      rw [harg,hnd]
      exact _kQ
    · dsimp only [cfg,FC._aF]
      rw [← hs0,hnd,hns1,hns2,hnb,hno,hni]
      exact _hE P _hD _cV _dX _cz _e _dF
        (fun _ _ => Iff.rfl) _hp _fc _cf _iB lk r (t + 1) hr (by omega) hlk ht16
  obtain ⟨K,_ah,hK1,hK14,hrK,_jg,_iO,_gK,
      _h7,hs1,hs2,_be,_jb,hinc,_cb⟩ :=
    _fJ P _de rigid ⟨s3,hs3,_i0,_cC⟩ _ee
      _e cfg hr hlk0 hlk _b5 (_iI P _e lk r hlk) _fN
  obtain ⟨steps,tape,hdfs⟩:=hrun
  rw [_f1 cfg] at hdfs
  have hsurv:=FE._fC cfg steps
    (_r (_aQ cfg.leafKind)) (_r _ah)
    (FC._am cfg (_r (_aQ cfg.leafKind)))
    [] (_cQ P _e cfg.rB K) tape [] [] _bT
    _jg _iO _gK hdfs
    (by simpa [_r, _h7] using hrK)
    (by simpa [_r, _h7] using hK1)
    (by
      intro hh
      change hasPrev=true at hh
      obtain ⟨hr1,hHprev16,_iQ,_iR⟩:=_eN hh
      have _cF : (_f P _e (r - 1)).length ≤ 16 := by
        rw [_ca]
        exact hHprev16
      have _jT : lk ≠ 0 := by
        intro hz
        have hf:=hhas0 hz
        rw [hf] at hh
        cases hh
      have hs02 : (_d P 0).ncard = 2 := by simpa [_jT] using hs0
      have hextr:=_fH P _hD _e _hp _fc _cf
        r hr1 hr hs02 _cF
      have _kR:=(FE._eP _dE prevPrefsBSTs
        _cR _iR _ _iQ).1
      have harg :
          FC._ad
            (if Nat.beq cfg.rB 0 then 0 else if Nat.beq cfg.rB 1 then cfg.s0 else cfg.s0+(_r _ah).s1)
            (_r _ah).below =
          _c (_f P _e (r - 1)) := by
        dsimp only [cfg,FC._aF,_r]
        rw [← hs0,hs1,_be]
        exact hextr
      rw [harg]
      exact _kR)
    (by
      have _hT:=_cb
      rw [_be] at _hT
      have hnode:=_fI P _de ⟨s3,hs3,_i0,_cC⟩
        _cV _ee _dX _cz _jh lk r hr hlk _e (fun _ _ => Iff.rfl)
        _b5 _ek _ir _ah.rps _ah.pds _ah.trs _ah.tds _hT
      dsimp only [cfg,FC._aF,_r]
      simpa only [cfg,FC._aF, ← hs0,hs1,hs2,_be,_jb,hinc] using hnode)
  simpa only [cfg,FC._aF,_r,_be] using hsurv
open PB in
private theorem _ft
    (lk:ℕ) (hlk1:1 ≤ lk) (hlk5:lk≤5)
    (_eM:List (List ℕ))
    (bst0:FC.BST) (_gM:List FC.BST)
    (h0:∃ steps tape,
      FC._q (FC._aF lk 0 false FC.BST.lf [])
        steps (FC._bG (FC._aF lk 0 false FC.BST.lf []))
        tape []=some ([],[],_eM))
    (hcov0:FC._cP bst0 _gM _eM=true)
    (hc1:_bE lk 1 _eM=true)
    (h1:∃ steps tape,
      FC._q (FC._aF lk 1 true bst0 _gM)
        steps (FC._bG (FC._aF lk 1 true bst0 _gM))
        tape []=some ([],[],[]))
    (P:Type) [PartialOrder P] [Fintype P]
    (_de:¬ ∃ L:Set P,L.Nonempty∧(∃ y,y ∉ L) ∧ ∀ x ∈ L, ∀ y ∉ L,x < y)
    (rigid:∀ (e:P ≃o P) (x:P),e x=x)
    (_dw:∃ s:Finset P,(s:Set P).Pairwise (fun a b => ¬ a ≤ b)∧s.card=3 ∧
      ∀ t:Finset P,(t:Set P).Pairwise (fun a b => ¬ a ≤ b) → t.card≤3)
    (_cV:∀ x:P,({y:P | ¬ x ≤ y ∧ ¬ y ≤ x}:Set P).ncard≤6)
    (_ee:¬ (∃ x y:P,x ≠ y∧(∀ k:P,k < x ↔ k < y) ∧
      ∀ p ∈ [(x,y),(y,x)], ∀ a b:P,p.1 < a → ¬ p.2 < a → p.1 < b → ¬ p.2 < b → a < b∨a=b∨b < a))
    (_dX:¬ (∃ x y:P,x ≠ y∧(∀ k:P,x < k ↔ y < k) ∧
      ∀ p ∈ [(x,y),(y,x)], ∀ a b:P,a < p.1 → ¬ a < p.2 → b < p.1 → ¬ b < p.2 → b < a∨a=b∨a < b))
    (_cz :
      let cnt (_f2 : List (P × P)) :=
        Nat.card {σ : P ≃ Fin (Fintype.card P) // (∀ a b:P,a < b → σ a < σ b) ∧ ∀ c ∈ _f2, σ c.1 < σ c.2}
      ¬ (∃ x y u v:P,x ≠ y∧u ≠ v ∧ ∀ p ∈ [(x,y),(y,x)], ∀ q ∈ [(u,v),(v,u)],cnt [p]+cnt [p,q] ≤ cnt []))
    (hlk:_bl lk P) :
    let ext : Finset (P ≃ Fin (Fintype.card P)) := by classical exact Finset.univ.filter (fun rank => StrictMono rank)
    ∃ x y:P,x ≠ y ∧
      let p := ((ext.filter (fun r => r x < r y)).card : ℚ) / ext.card
      1 / 3 ≤ p ∧ p ≤ 2 / 3 := by
  classical
  dsimp only
  by_contra _jh
  let _e : P → P → Prop := fun x y => 2 * _bi P [] < 3 * _bi P [(x, y)]
  have hM0 : (_d P 0).ncard = 2 := by
    rw [_bd P]
    have h:=hlk
    simp only [_bl, if_neg (by omega : lk ≠ 0)] at h
    split_ifs at h <;> exact h.1
  have hH0 : (_aa P 0).ncard ≤ 16 := by
    have h:=_fy P hM0 _cV
    omega
  have hs0:_c (_f P _e 0) ∈ _eM :=
    _eQ P _de rigid _dw _cV _ee _dX _cz _jh
      lk 0 (by decide) (by omega) hlk hH0 false FC.BST.lf [] [] _eM
      (by omega) (by intro h; cases h) h0
  have hH1:(_aa P 1).ncard≤16 :=
    _fs P _dw _cV lk 1 hlk1 hlk5 (Or.inl rfl) hlk hM0 _eM hs0 hc1
  have hs1:_c (_f P _e 1) ∈ ([]:List (List ℕ)) :=
    _eQ P _de rigid _dw _cV _ee _dX _cz _jh
      lk 1 (by decide) (by omega) hlk hH1 true bst0 _gM _eM []
      (by omega) (fun _ => ⟨by decide, hH0, hs0, hcov0⟩) h1
  exact List.not_mem_nil hs1
open PB in theorem fast_leaf4_sound (_eM : List (List ℕ)) (bst0 : FC.BST) (_gM : List FC.BST) (h0 : ∃ steps tape, FC._q (FC._aF 4 0 false FC.BST.lf []) steps (FC._bG (FC._aF 4 0 false FC.BST.lf [])) tape [] = some ([], [], _eM)) (hcov0 : FC._cP bst0 _gM _eM = true) (hc1 : PB._bE 4 1 _eM = true) (h1 : ∃ steps tape, FC._q (FC._aF 4 1 true bst0 _gM) steps (FC._bG (FC._aF 4 1 true bst0 _gM)) tape [] = some ([], [], [])) : OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro P _ _ _nonchain _de rigid _dw _cV noVG _cz hM
  exact _ft 4 (by decide) (by decide) _eM bst0 _gM
    h0 hcov0 hc1 h1 P _de rigid _dw _cV noVG.1 noVG.2 _cz
    (by simpa [_bl] using hM)
end PF
namespace FC
private def _dJ (cfg:_T) (st:_R) (k:Nat):_R × List (List Nat) :=
  (st,(_am cfg st).drop k)
private def _hG:Nat → Nat → List Nat → BST × List Nat
  | _,0,xs => (.lf,xs)
  | 0,_,xs => (.lf,xs)
  | fuel+1,sz,xs =>
    let lSz := sz / 2
    let (l, xs1) := _hG fuel lSz xs
    match xs1 with
    | [] => (l,[])
    | k :: xs2 =>
      let (r, xs3) := _hG fuel (sz - 1 - lSz) xs2
      (.nd l k r,xs3)
private def _j9 (xs:List Nat):BST:=(_hG 16 xs.length xs).1
private def _x0:=0x1004300010032000200000003
private def _x1:=0x1003400010001004300010032000200000003
private def _x2:=0x10054000200430004003200010021000100100005015400010003
private def _x3:=0x1004300020032000200000003
private def _x4:=0x1003400010001003200020010000200000003
private def _x5:=0x10053000200320002015300010003
private def _x6:=0x1003400010001004300020032000200000003
private def _x7:=0x1003200010010000200000003
private def _x8:=0x20043000300320004002100010010000400000003
private def _x9:=0x1004300030032000200000003
private def _x10:=0x10054000300430003003200010021000100100005015400010003
private def _x11:=0x100320001001000020001003200010010000200000003
private def _x12:=0x10054000300430004003200010021000100100005015400010003
private def _x13:=0x1003400010001003200010010000200000003
private def _x14:=0x200430003003200040021000300000003
private def _x16:=0x10032000100010032000100000003
private def _x17:=0x3004300040032000200000003
private def _x19:=0x10034000100010053000200320002015300010003
private def _x20:=0x200430003003200030021000300000003
private def _x21:=0x10054000400430002003200010021000100100005015400010003
private def _x22:=0x10021000200100002012100010003
private def _x23:=0x10034000100000003
private def _x26:=0x300430003003200040021000300000003
private def _x27:=0x2004300010021000200000003
private def _n0:_R:=⟨1,3,0,28,[1,2,5,9,19],[28,16,0,0,0],[1,3,3,3,2],[24,20,12,10,6,3],[27,23,13,11,7,3],[28,14],[31,15]⟩
private def _n1:_R:=⟨0,0,0,3,[1,2],[0,0],[1,1],[3],[3],[],[]⟩
private def _jv:_T:=_aF 4 0 false .lf []
private def _kS:List (_R × List (List Nat)):=_bG _jv
private def _kT:List (List Nat):=[]
private def s0_t0:List Nat:=[
  _x22,0x0,0x0,0x0,_x22,_x22,_x22,_x22,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0
]
private def _jw:List (List Nat):=[[1,2,5,9,19,45],[1,2,5,9,19,41],[1,2,5,9,19,37],[1,2,5,9,18,45,82,210],[1,2,5,9,18,45,82],[1,2,5,9,18,41,82,210],[1,2,5,9,18,41,82],[1,2,5,9,18,37,82,210],[1,2,5,9,18,37,82],[1,2,5,9,18,50,114],[1,2,5,9,18,45],[1,2,5,9,18,41],[1,2,5,9,18,37],[1,2,5,9,29],[1,2,5,9,25],[1,2,5,9,21]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _jU :
    _Z _jv 514 _kS s0_t0 _kT [] _jw = true := by decide
private def _dx:BST:=_j9 [
  0x100150009000500020001,0x100190009000500020001,0x1001d0009000500020001,0x1002500120009000500020001,0x1002500130009000500020001,0x1002900120009000500020001,0x1002900130009000500020001,0x1002d00120009000500020001,0x1002d00130009000500020001,0x10052002500120009000500020001,0x10052002900120009000500020001,0x10052002d00120009000500020001,0x10072003200120009000500020001,0x100d20052002500120009000500020001,0x100d20052002900120009000500020001,0x100d20052002d00120009000500020001
]
private def _jH:List BST:=[
  _j9 [
  0x100020001
],
  _j9 [
  0x10009000500020001,0x100120009000500020001,0x100130009000500020001
],
  _j9 [
  0x100150009000500020001,0x100190009000500020001,0x1001d0009000500020001,0x1002500120009000500020001,0x1002500130009000500020001,0x1002900120009000500020001,0x1002900130009000500020001,0x1002d00120009000500020001,0x1002d00130009000500020001,0x1003200120009000500020001,0x10052002500120009000500020001,0x10052002900120009000500020001,0x10052002d00120009000500020001
],
  _dx,
  _dx,
  _dx,
  _dx,
  _dx,
  _dx,
  _dx,
  _dx,
  _dx,
  _dx,
  _dx,
  _dx,
  _dx
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def s0_cover_ok : _cP _dx _jH _jw = true := by decide
private def _at:_T:=_aF 4 1 true _dx _jH
private def _kU:List (_R × List (List Nat)):=_bG _at
private def _bh:List (List Nat):=[]
private def s1_t0:List Nat:=[
  _x27,_x5,_x5,_x23,_x5,_x5,_x5,_x5,_x19,_x19,_x19,_x5,_x5,_x5,_x1,_x5,_x5,_x5,_x5,_x5,_x5,_x5,_x5,_x5,_x5,_x1,_x1,_x1,_x1,_x1,_x1,_x1
]
private def _kt:List (_R × List (List Nat)):=[
  _dJ _at ⟨2,3,2,96,[1,2,5,9,19,37,75],[124,80,32,64,0,0,0],[1,4,4,4,4,4,3],[96,80,68,48,40,34,24,20,12,10,6,3],[111,91,79,55,45,39,27,23,13,11,7,3],[112,84,56,42,28,14],[127,95,63,47,31,15]⟩ 99,
  _dJ _at _n0 14,
  _dJ _at _n1 11
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _jV :
    _Z _at 918 _kU s1_t0 _bh _kt _bh = true := by decide
private def s1_t1:List Nat:=[
  _x6,_x6,_x5,_x5,_x5,_x6,_x5,_x5,_x6,_x6,0x1003400010003004300070032000200000003,_x19,0x60054000100530010004300030042000e003200010031000500210004001000080154015300020003,0x1007400030053000a0043000100420010003200010031001000210003001000080174015300020003,0x50074000a005300290043000300420040003200050031003d0021000b001000080174015300020003,0x50074000a0053002b004300020042003d003200040031003f0021000a001000080174015300020003,0x1008400010074000a0053002c004300030042003b00320005003100440021000a0010000901840174015300030003,_x20,_x20,_x20,0x60054000100530010004300030042000e003200010031000400210004001000080154015300020003,0x50074000b005300280043000300420040003200050031003c0021000b001000080174015300020003,_x27,0x100530003004300030032000300210004015300010003,0x100530003004300030032000300210004015300010003,0x5005400010053000e004300030042000f003200020031000600210004001000080154015300020003,0x2007400070053002f004300020042003700320005003100450021000b001000080174015300020003,0x4007400060053002f004300020042003700320005003100460021000b001000080174015300020003,_x8,_x23,0x30053000e0043000d00320001003100100021000300100006015300010003,0x10074000b005300310043000100420039003200020031004400210009001000080174015300020003,_x8,_x20,_x8,_x8,_x8,_x8,0x10034000100010054000300430003003200010021000100100005015400010003,0x10034000100020053000c0043000e00320001003100110021000300100006015300010003,0x10034000100020043000300320004002100010010000400000003,_x10,0x30074000700530031004300020042003700320005003100450021000b001000080174015300020003,_x14,_x8,_x10,0x20074000800530030004300020042003800320005003100450021000b001000080174015300020003,_x14,_x8,_x8,_x8,_x8,_x8,0x20053000c0043000e00320001003100110021000300100006015300010003,_x14,_x14,_x14
]
private def _ku:List (_R × List (List Nat)):=[
  _dJ _at _n0 18,
  _dJ _at _n1 11
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _jW :
    _Z _at 648 _kt s1_t1 _bh _ku _bh = true := by decide
private def s1_t2:List Nat:=[
  0x3004300010021000200000003,_x5,_x23,0x4004300010021000200000003,0x4004300010021000200000003,_x23,_x23,_x27,_x5,_x23,_x0,_x17,_x1,_x0,_x0,_x0,_x0,_x17,_x0,_x17,_x17,_x1,_x1,_x1,_x1,_x1,_x1,_x1,_x1,_x1,_x1,_x1,_x1
]
private def _kv:List (_R × List (List Nat)):=[
  _dJ _at ⟨2,3,2,96,[1,2,5,9,19,39,73],[124,48,32,64,0,0,0],[1,4,4,4,4,3,4],[96,80,68,66,48,40,24,20,12,10,6,3],[111,91,77,75,55,47,27,23,13,11,7,3],[112,84,70,56,28,14],[127,95,79,63,31,15]⟩ 103,
  _dJ _at _n0 22,
  _dJ _at _n1 11
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _jX :
    _Z _at 936 _ku s1_t2 _bh _kv _bh = true := by decide
private def s1_t3:List Nat:=[
  _x5,_x5,_x5,_x1,_x5,_x5,_x6,_x6,_x6,_x6,_x6,_x16,_x16,_x16,0x10024000100000003
]
private def _kw:List (_R × List (List Nat)):=[
  _dJ _at _n0 34,
  _dJ _at _n1 11
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _jY :
    _Z _at 792 _kv s1_t3 _bh _kw _bh = true := by decide
private def s1_t4:List Nat:=[
  _x4,_x4,_x4
]
private def _kx:List (_R × List (List Nat)):=[
  _dJ _at _n0 46,
  _dJ _at _n1 11
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _jZ :
    _Z _at 849 _kw s1_t4 _bh _kx _bh = true := by decide
private def s1_t5:List Nat:=[
  _x16,_x16,_x16,_x4,_x4,_x4,_x0,0x6005400010053000a0043000400420013003200010031000300210004001000080154015300020003,0x6005400010053000a0043000400420013003200010031000300210004001000080154015300020003,_x3,_x3,0x1009400040084000a006400820054000100a3000500730017005300030072000300620003005100b70043004a004201850032001d003100400021004d00100010019401840164015401a301730153017201620151000a0003,_x3
]
private def _ky:List (_R × List (List Nat)):=[
  _dJ _at _n0 74,
  _dJ _at _n1 11
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _j0 :
    _Z _at 774 _kx s1_t5 _bh _ky _bh = true := by decide
private def s1_t6:List Nat:=[
  _x0,_x10,0x80084000400640044005300d30043000300420175003200090031011c002100270010000901840164015300030003,0x100530002004300040032000200210004015300010003,_x2,0x20053000900430013003200010031000f0021000300100006015300010003,_x2,_x1,_x0,_x0,_x0,_x0,_x0,_x3,_x3,_x0,_x0,_x2,_x2,_x2,0x40053000a004300130032000e0021000200100005015300010003,0x100530002004300040032000200210004015300010003,_x2,_x2,_x2,0x6005400010053000c0043000300420012003200010031000400210004001000080154015300020003,0x30053000800430015003200010031000d0021000300100006015300010003,_x2,_x2,_x10,_x10,_x10,_x2,_x1,_x1,_x1,_x1,_x1,_x6,_x6,_x3,_x0,_x0,_x3,_x0,_x0,_x3,_x3,_x0,_x3,_x3,_x3,_x3,_x3,_x2,_x2,_x2,_x2,_x10,_x2,_x3,_x3,_x3,_x3,_x3,_x3
]
private def _kz:List (_R × List (List Nat)):=[
  _dJ _at _n0 81,
  _dJ _at _n1 11
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _j1 :
    _Z _at 732 _ky s1_t6 _bh _kz _bh = true := by decide
private def s1_t7:List Nat:=[
  _x3,_x2,0x900840008006400010073003000530001005100ac0043000c0042015e0032001e003101370021003a0010000b0184016401730153015100050003,0x20043000400320003002100010010000400000003,_x9,_x9,_x2,_x9,_x3,_x2,_x14,_x20,_x2,0x10053000a0043001100320001003100110021000300100006015300010003,0x200640006005300270043000200420045003200060031003f0021000c001000080164015300020003,_x6,_x3,_x3,_x9,_x9,_x3,_x3,_x2,0x5006400060053002b004300010042004100320004003100410021000a001000080164015300020003,_x2,_x2,_x12,_x8,0x1006400010053000b00430011003200010031001100210003001000070164015300020003,_x12,_x8,0x20064000600530029004300010042004200320005003100420021000b001000080164015300020003,_x6,_x6,0x1003400010002004300050032000200000003,0x10034000100010054000200430004003200010021000100100005015400010003,_x9,_x3,_x3,_x9,_x9,_x9,_x9,_x9,_x2,_x12,_x2,_x9,_x9,_x9,0x6005400010053000f004300030042000e003200010031000400210004001000080154015300020003,0x20084000f005300250043000300420042003200050031003c0021000b001000080184015300020003,0x60054000100530012004300030042000d003200010031000400210004001000080154015300020003,0x30053000b004300010042000f00320001003100110021000200100007015300010003
]
private def _kA:List (_R × List (List Nat)):=[
  _dJ _at _n0 87,
  _dJ _at _n1 11
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _j2 :
    _Z _at 830 _kz s1_t7 _bh _kA _bh = true := by decide
private def s1_t8:List Nat:=[
  0x3004300010021000200000003,0x6005400010053000f004300030042000e003200010031000500210004001000080154015300020003,0x1008400090053002c004300020042003e00320005003100420021000a001000080184015300020003,_x23,0x4004300010021000200000003,_x21,0x60084003300530001005100f3004300090042011900320014003101560021002f0010000901840153015100030003,0x10054000400430003003200010021000100100005015400010003,0x10084000b005300300043000200420039003200040031004400210009001000080184015300020003,0x6005400010053000d0043000300420010003200020031000500210004001000080154015300020003,0x20084000800530023004300030042004d003200060031003a0021000b001000080184015300020003,_x23,0x6005400020053000f004300030042000e003200010031000500210004001000080154015300020003,0x10084000a005300280043000200420045003200050031003e0021000a001000080184015300020003,_x27,0x11008400320053015700430003004200ea003200030031013f0021001f001000080184015300020003,_x10,0x20053000c0043000e00320001003100110021000300100006015300010003,_x8,_x23,_x21,_x26,_x21,_x26,_x26,_x7,_x7,_x7,_x7,_x7,_x7,_x7,_x7,_x7,_x7,_x7,_x7,_x7,_x7,_x7
]
private def _kB:List (_R × List (List Nat)):=[
  _dJ _at _n0 95,
  _dJ _at _n1 11
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _j3 :
    _Z _at 815 _kA s1_t8 _bh _kB _bh = true := by decide
private def s1_t9:List Nat:=[
  _x0,_x0,_x17,_x0,_x3,_x1,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x17,_x17,_x0,_x0,_x0,_x0,_x3,_x0,_x3,_x1,_x1,_x1,_x1,_x1,_x1,_x1,_x1,_x1,_x1,_x1,_x1,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0
]
private def _ka:List (_R × List (List Nat)):=[
  _dJ _at _n0 102,
  _dJ _at _n1 11
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _j4 :
    _Z _at 765 _kB s1_t9 _bh _ka _bh = true := by decide
private def _kV:List Nat:=[
  _x7,_x7,_x7,_x7,_x7,_x7,_x7,_x7,_x7,_x7,_x7,_x0,_x12,_x2,_x12,_x3,0x1004300040032000200000003,_x9,_x1,_x3,_x3,_x3,_x3,_x3,_x0,_x0,_x2,_x2,_x3,_x9,_x3,_x9,_x3,_x9,_x6,_x6,_x6,_x6,_x6,_x3,_x3,_x3,_x3,_x3,_x3,_x3,_x3,_x3,_x3,_x3,_x3,_x3,_x9,_x9,_x3,_x3,_x3,_x3
]
private def _kb:List (_R × List (List Nat)):=[
  _dJ _at _n0 126,
  _dJ _at _n1 11
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _jI :
    _Z _at 876 _ka _kV _bh _kb _bh = true := by decide
private def _kW:List Nat:=[
  _x11,_x11,_x11,0x10024000100000003,_x13,_x13,_x13,_x4,_x4,_x4,_x4,_x4,_x4,_x4,_x4,_x4
]
private def _kc:List (_R × List (List Nat)):=[
  _dJ _at _n0 132,
  _dJ _at _n1 11
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _jJ :
    _Z _at 866 _kb _kW _bh _kc _bh = true := by decide
private def _kX:List Nat:=[]
private def _kd:List (_R × List (List Nat)):=[
  _dJ _at _n0 141,
  _dJ _at _n1 11
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _jK :
    _Z _at 887 _kc _kX _bh _kd _bh = true := by decide
private def _kY:List Nat:=[
  _x11,_x11,_x11,_x13,_x13,_x13,_x4,_x4,_x4,_x4,_x4,_x4,_x4,_x4,_x4
]
private def _ke:List (_R × List (List Nat)):=[
  _dJ _at _n0 169,
  _dJ _at _n1 11
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _jL :
    _Z _at 933 _kd _kY _bh _ke _bh = true := by decide
private def _kZ:List Nat:=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _jM :
    _Z _at 82 _ke _kZ _bh [] _bh = true := by decide
private theorem _jN:_bh=[]:=rfl
set_option maxHeartbeats 1600000 in
theorem s0_run : ∃ steps tape, _q _jv steps (_bG _jv) tape [] = some ([], [], _jw) := by
 have h0:=(FE._x _ _ _ _ _ _ _).mp _jU
 exact ⟨_,_,h0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def s0_next_le16 : PB._bE 4 1 _jw = true := by decide
set_option maxHeartbeats 1600000 in
theorem s1_run : ∃ steps tape, _q _at steps (_bG _at) tape [] = some ([], [], []) := by
 have h0:=(FE._x _ _ _ _ _ _ _).mp _jV
 have h1:=FE._av _ _ _ _ _ _ _ _ _ _ _ h0 ((FE._x _ _ _ _ _ _ _).mp _jW)
 have h2:=FE._av _ _ _ _ _ _ _ _ _ _ _ h1 ((FE._x _ _ _ _ _ _ _).mp _jX)
 have h3:=FE._av _ _ _ _ _ _ _ _ _ _ _ h2 ((FE._x _ _ _ _ _ _ _).mp _jY)
 have h4:=FE._av _ _ _ _ _ _ _ _ _ _ _ h3 ((FE._x _ _ _ _ _ _ _).mp _jZ)
 have h5:=FE._av _ _ _ _ _ _ _ _ _ _ _ h4 ((FE._x _ _ _ _ _ _ _).mp _j0)
 have h6:=FE._av _ _ _ _ _ _ _ _ _ _ _ h5 ((FE._x _ _ _ _ _ _ _).mp _j1)
 have h7:=FE._av _ _ _ _ _ _ _ _ _ _ _ h6 ((FE._x _ _ _ _ _ _ _).mp _j2)
 have h8:=FE._av _ _ _ _ _ _ _ _ _ _ _ h7 ((FE._x _ _ _ _ _ _ _).mp _j3)
 have h9:=FE._av _ _ _ _ _ _ _ _ _ _ _ h8 ((FE._x _ _ _ _ _ _ _).mp _j4)
 have h10:=FE._av _ _ _ _ _ _ _ _ _ _ _ h9 ((FE._x _ _ _ _ _ _ _).mp _jI)
 have h11:=FE._av _ _ _ _ _ _ _ _ _ _ _ h10 ((FE._x _ _ _ _ _ _ _).mp _jJ)
 have h12:=FE._av _ _ _ _ _ _ _ _ _ _ _ h11 ((FE._x _ _ _ _ _ _ _).mp _jK)
 have h13:=FE._av _ _ _ _ _ _ _ _ _ _ _ h12 ((FE._x _ _ _ _ _ _ _).mp _jL)
 have h14:=FE._av _ _ _ _ _ _ _ _ _ _ _ h13 ((FE._x _ _ _ _ _ _ _).mp _jM)
 rw [_jN] at h14
 exact ⟨_,_,h14⟩
end FC
theorem OMA.solution : OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1_H4_R1.H2 := PF.fast_leaf4_sound _ _ _ FC.s0_run FC.s0_cover_ok FC.s0_next_le16 FC.s1_run
