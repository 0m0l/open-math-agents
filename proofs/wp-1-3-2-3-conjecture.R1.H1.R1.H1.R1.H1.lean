import OMAReductions.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1
namespace PB
def _x (m:Nat):Nat :=
 (Nat.land m 1)+(Nat.land (Nat.shiftRight m 1) 1)+(Nat.land (Nat.shiftRight m 2) 1)+(Nat.land (Nat.shiftRight m 3) 1) +
 (Nat.land (Nat.shiftRight m 4) 1)+(Nat.land (Nat.shiftRight m 5) 1)+(Nat.land (Nat.shiftRight m 6) 1)+(Nat.land (Nat.shiftRight m 7) 1) +
 (Nat.land (Nat.shiftRight m 8) 1)+(Nat.land (Nat.shiftRight m 9) 1)+(Nat.land (Nat.shiftRight m 10) 1)+(Nat.land (Nat.shiftRight m 11) 1) +
 (Nat.land (Nat.shiftRight m 12) 1)+(Nat.land (Nat.shiftRight m 13) 1)+(Nat.land (Nat.shiftRight m 14) 1)+(Nat.land (Nat.shiftRight m 15) 1)
def _a:List Nat → Nat → Nat
 | [],_ => 0
 | x :: _,0 => x
 | _ :: xs,i+1 => _a xs i
private theorem _jA : @Eq (List Nat → Nat → Nat) (_a) (fun l i => List.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun x _ ih j => Nat.rec (motive := fun _ => Nat) x (fun k _ => ih k) j) l i) := by funext l i; induction l generalizing i with | nil => rfl | cons x xs ih => cases i with | zero => rfl | succ i => simp only [_a, ih]
def _ig:List Nat → List Nat → Bool
 | [],[] => true
 | x :: xs,y :: ys => Nat.beq x y && _ig xs ys
 | _,_ => false
private theorem _ja:@Eq (List Nat → List Nat → Bool) (_ig) (fun a b =>
  List.rec (motive:=fun _ => List Nat → Bool)
    (fun b => match b with | [] => true | _ :: _ => false)
    (fun x _ ih b => match b with | [] => false | y :: ys => Nat.beq x y && ih ys) a b) := by funext a b; induction a generalizing b with | nil => cases b <;> rfl | cons x xs ih => cases b <;> simp only [_ig, ih]
def _bw (x:List Nat):List (List Nat) → Bool
 | [] => false
 | y :: ys => if _ig x y then true else _bw x ys
private theorem _ih : @Eq (List Nat → List (List Nat) → Bool) (_bw) (fun x ys => List.rec (motive := fun _ => Bool) false (fun y _ ih => if _ig x y then true else ih) ys) := by funext x ys; induction ys with | nil => rfl | cons y ys ih => simp only [_bw, ih]
def _a5 (x:Nat):List Nat → List Nat
 | [] => [x]
 | y :: ys =>
  if Nat.beq x y then y :: ys
  else if Nat.ble x y then x :: y :: ys
  else y :: _a5 x ys
private theorem _hX : @Eq (Nat → List Nat → List Nat) (_a5) (fun x ys => List.rec (motive := fun _ => List Nat) [x] (fun y ys ih => if Nat.beq x y then y :: ys else if Nat.ble x y then x :: y :: ys else y :: ih) ys) := by funext x ys; induction ys with | nil => rfl | cons y ys ih => simp only [_a5, ih]
def _ah:List Nat → List Nat
 | [] => []
 | x :: xs => _a5 x (_ah xs)
private theorem _iH : @Eq (List Nat → List Nat) (_ah) (fun xs => List.rec (motive := fun _ => List Nat) [] (fun x _ ih => _a5 x ih) xs) := by funext xs; induction xs with | nil => rfl | cons x xs ih => simp only [_ah, ih]
def _ae (mask:Nat):Nat → List Nat → List (Nat × Nat)
 | _,[] => []
 | i,b :: bs =>
  if Nat.beq (Nat.land (Nat.shiftRight mask i) 1) 1 then
   (i,b) :: _ae mask (i+1) bs
  else _ae mask (i+1) bs
private theorem _gv : @Eq (Nat → Nat → List Nat → List (Nat × Nat)) (_ae) (fun mask i bs => List.rec (motive := fun _ => Nat → List (Nat × Nat)) (fun _ => []) (fun b _ ih j => if Nat.beq (Nat.land (Nat.shiftRight mask j) 1) 1 then (j, b) :: ih (j + 1) else ih (j + 1)) bs i) := by funext mask i bs; induction bs generalizing i with | nil => rfl | cons b bs ih => simp only [_ae, ih]
def _av:List (Nat × Nat) → Bool
 | [] => true
 | (a,ba) :: rest =>
  (rest.all fun (b,bb) =>
   Nat.beq (Nat.land (Nat.shiftRight bb a) 1) 1 ||
   Nat.beq (Nat.land (Nat.shiftRight ba b) 1) 1) &&
  _av rest
private theorem _gN:@Eq (List (Nat × Nat) → Bool) (_av) (fun ps =>
  List.rec (motive:=fun _ => Bool) true
    (fun (a,ba) rest ih =>
      (rest.all fun (b,bb) =>
        Nat.beq (Nat.land (Nat.shiftRight bb a) 1) 1 ||
        Nat.beq (Nat.land (Nat.shiftRight ba b) 1) 1) && ih) ps) := by funext ps; induction ps with | nil => rfl | cons p ps ih => rcases p with ⟨a, ba⟩; simp only [_av, ih]
def _E (below:List Nat) (mask:Nat):Bool :=
 _av (_ae mask 0 below)
def _l:Nat → Nat → List Nat
 | 0,_ => []
 | k+1,s => s :: _l k (s+1)
private theorem _iI : @Eq (Nat → Nat → List Nat) (_l) (fun k s => Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => []) (fun _ ih s => s :: ih (s + 1)) k s) := by funext k s; induction k generalizing s with | zero => rfl | succ k ih => simp only [_l, ih]
def _a1:List Nat → Nat → Nat → List Nat
 | [],_,_ => []
 | x :: xs,0,mask => Nat.lor x mask :: xs
 | x :: xs,i+1,mask => x :: _a1 xs i mask
private theorem _i3 : @Eq (List Nat → Nat → Nat → List Nat) (_a1) (fun l i mask => List.rec (motive := fun _ => Nat → List Nat) (fun _ => []) (fun x xs ih j => Nat.rec (motive := fun _ => List Nat) (Nat.lor x mask :: xs) (fun k _ => x :: ih k) j) l i) := by funext l i mask; induction l generalizing i with | nil => rfl | cons x xs ih => cases i with | zero => rfl | succ i => simp only [_a1, ih]
def _ay (rB s0 s1 s2 _f:Nat) (below:List Nat):List Nat :=
 let _iZ := (Nat.shiftLeft 1 _f) - 1
 let req0 := (_l _f 0).map fun v =>
  Nat.xor (Nat.land (_a below v) _iZ) (Nat.shiftLeft 1 v)
 let req1 := if Nat.ble 2 _f then _a1 req0 1 1 else req0
 let req2 := if Nat.beq s0 3 && Nat.ble 3 _f then _a1 req1 2 2 else req1
 let req3 := if Nat.ble 1 rB then
  let lim1 := if Nat.ble _f (s0 + s1) then _f else s0 + s1
  (_l (lim1 - (s0+1)) (s0+1)).foldl (fun acc v =>
   let mv  := Nat.xor (_a below v) (Nat.shiftLeft 1 v)
   let mv1 := Nat.xor (_a below (v - 1)) (Nat.shiftLeft 1 (v - 1))
   if Nat.beq mv mv1 then _a1 acc v (Nat.shiftLeft 1 (v - 1)) else acc) req2
 else req2
 if Nat.ble 2 rB then
  let lim2 := if Nat.ble _f (s0 + s1 + s2) then _f else s0 + s1 + s2
  (_l (lim2 - (s0+s1+1)) (s0+s1+1)).foldl (fun acc v =>
   let mv  := Nat.xor (_a below v) (Nat.shiftLeft 1 v)
   let mv1 := Nat.xor (_a below (v - 1)) (Nat.shiftLeft 1 (v - 1))
   if Nat.beq mv mv1 then _a1 acc v (Nat.shiftLeft 1 (v - 1)) else acc) req3
 else req3
def _aT:Nat → Nat → List Nat → Nat → List (List Nat)
 | 0,_,_,_ => [[]]
 | fuel+1,b,req,_A =>
  (_l b 0).flatMap fun v =>
   let rv := _a req v
   if Nat.beq (Nat.land (Nat.shiftRight _A v) 1) 0 && Nat.beq (Nat.land _A rv) rv then
    (_aT fuel b req (Nat.lor _A (Nat.shiftLeft 1 v))).map (fun p => v :: p)
   else []
private theorem _iJ:@Eq (Nat → Nat → List Nat → Nat → List (List Nat)) (_aT) (fun fuel b req _A =>
  Nat.rec (motive:=fun _ => Nat → List (List Nat)) (fun _ => [[]])
    (fun _ ih _A =>
      (_l b 0).flatMap fun v =>
        let rv := _a req v
        if Nat.beq (Nat.land (Nat.shiftRight _A v) 1) 0 && Nat.beq (Nat.land _A rv) rv then
          (ih (Nat.lor _A (Nat.shiftLeft 1 v))).map (fun p => v :: p)
        else []) fuel _A) := by funext fuel b req _A; induction fuel generalizing _A with | zero => rfl | succ fuel ih => simp only [_aT, ih]
def _aY (_Y _cN:Nat):Nat → List Nat → List Nat
 | _,[] => []
 | v,bv :: bs =>
  if Nat.ble (v+1) _Y || !Nat.beq (Nat.land bv _cN) _cN then
   v :: _aY _Y _cN (v+1) bs
  else _aY _Y _cN (v+1) bs
private theorem _ii:@Eq (Nat → Nat → Nat → List Nat → List Nat) (_aY) (fun _Y _cN v bs =>
  List.rec (motive:=fun _ => Nat → List Nat) (fun _ => [])
    (fun bv _ ih w =>
      if Nat.ble (w + 1) _Y || !Nat.beq (Nat.land bv _cN) _cN then w :: ih (w + 1) else ih (w + 1)) bs v) := by funext _Y _cN v bs; induction bs generalizing v with | nil => rfl | cons bv bs ih => simp only [_aY, ih]
def _bl (bv:Nat):Nat → List Nat → Nat → Nat
 | _,[],acc => acc
 | idx,_jB :: rest,acc =>
  let acc' := if Nat.beq (Nat.land (Nat.shiftRight bv _jB) 1) 1 then
   Nat.lor acc (Nat.shiftLeft 1 idx)
  else acc
  _bl bv (idx+1) rest acc'
private theorem _iK : @Eq (Nat → Nat → List Nat → Nat → Nat) (_bl) (fun bv idx ls acc => List.rec (motive := fun _ => Nat → Nat → Nat) (fun _ a => a) (fun _jB _ ih i a => ih (i + 1) (if Nat.beq (Nat.land (Nat.shiftRight bv _jB) 1) 1 then Nat.lor a (Nat.shiftLeft 1 i) else a)) ls idx acc) := by funext bv idx ls acc; induction ls generalizing idx acc with | nil => rfl | cons _jB rest ih => simp only [_bl, ih]
def _ab (_Y:Nat) (below:List Nat):List Nat :=
 let _cN := (Nat.shiftLeft 1 _Y) - 1
 let keep := _aY _Y _cN 0 below
 keep.map fun _kb => _bl (_a below _kb) 0 keep 0
def _dX (leafKind inc0 inc1:Nat):Bool :=
 if Nat.beq leafKind 3 then Nat.ble inc0 3 && Nat.ble inc1 3
 else if Nat.beq leafKind 4 then Nat.ble inc0 4 && Nat.ble inc1 4 && (Nat.ble 4 inc0 || Nat.ble 4 inc1)
 else if Nat.beq leafKind 5 then Nat.ble 5 inc0 || Nat.ble 5 inc1
 else true
def _bA (rB depth leafKind:Nat) (_j:List Nat):Bool :=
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
private theorem _gO : @Eq (Nat → Nat → List Nat → Bool) (_v) (fun u v xs => List.rec (motive := fun _ => Bool) false (fun x xs ih => if Nat.beq x u then xs.any (Nat.beq v) else if Nat.beq x v then false else ih) xs) := by funext u v xs; induction xs with | nil => rfl | cons x xs ih => simp only [_v, ih]
def _aU (full:Nat) (below _s _aH:List Nat):List Nat → Bool
 | [] => true
 | u :: rest =>
  (rest.all fun v =>
   if Nat.beq (Nat.land (Nat.shiftRight (_a below v) u) 1) 1 then true
   else
    let dm := Nat.land (_a _s v) (Nat.xor full (_a _s u))
    let dp := Nat.land (_a _aH u) (Nat.xor full (_a _aH v))
    Nat.ble 2 (_x dm+_x dp) &&
    !(Nat.beq dm 0 && _E below dp) &&
    !(Nat.beq dp 0 && _E below dm)) &&
  _aU full below _s _aH rest
private theorem _gw:@Eq (Nat → List Nat → List Nat → List Nat → List Nat → Bool) (_aU) (fun full below _s _aH ps =>
  List.rec (motive:=fun _ => Bool) true
    (fun u rest ih =>
      (rest.all fun v =>
        if Nat.beq (Nat.land (Nat.shiftRight (_a below v) u) 1) 1 then true
        else
          let dm := Nat.land (_a _s v) (Nat.xor full (_a _s u))
          let dp := Nat.land (_a _aH u) (Nat.xor full (_a _aH v))
          Nat.ble 2 (_x dm+_x dp) &&
          !(Nat.beq dm 0 && _E below dp) &&
          !(Nat.beq dp 0 && _E below dm)) && ih) ps) := by funext full below _s _aH ps; induction ps with | nil => rfl | cons u rest ih => simp only [_aU, ih]
def _a2 (im:Nat):List Nat → Option (List Nat)
  | [] => some []
  | c :: cs =>
    let c' := c + Nat.land im 1
    if Nat.ble 7 c' then none
    else match _a2 (Nat.shiftRight im 1) cs with
      | none => none
      | some rs => some (c' :: rs)
private theorem _ix:@Eq (Nat → List Nat → Option (List Nat)) (_a2) (fun im cs =>
  List.rec (motive:=fun _ => Nat → Option (List Nat)) (fun _ => some [])
    (fun c _ ih im =>
      let c' := c + Nat.land im 1
      if Nat.ble 7 c' then none
      else match ih (Nat.shiftRight im 1) with | none => none | some rs => some (c' :: rs)) cs im) := by funext im cs; induction cs generalizing im with | nil => rfl | cons c cs ih => simp only [_a2, ih]
def _bp (m bit:Nat):List Nat → List Nat
 | [] => []
 | o :: os =>
  let o' := if Nat.beq (Nat.land m 1) 1 then Nat.lor o bit else o
  o' :: _bp (Nat.shiftRight m 1) bit os
private theorem _iy : @Eq (Nat → Nat → List Nat → List Nat) (_bp) (fun m bit os => List.rec (motive := fun _ => Nat → List Nat) (fun _ => []) (fun o _ ih m => (if Nat.beq (Nat.land m 1) 1 then Nat.lor o bit else o) :: ih (Nat.shiftRight m 1)) os m) := by funext m bit os; induction os generalizing m with | nil => rfl | cons o os ih => simp only [_bp, ih]
def _aD (pa bit mv im:Nat):List Nat → List Nat → (List Nat × List Nat)
 | [],_ => ([],[])
 | _,[] => ([],[])
 | rp :: rps,pd :: pds =>
  let (_gP, _gQ) := _aD pa bit mv im rps pds
  if Nat.beq (Nat.land rp pa) pa && Nat.ble rp (2 * pa) && Nat.beq (Nat.land im rp) rp then
   (Nat.lor rp bit :: _gP,Nat.lor pd mv :: _gQ)
  else (_gP,_gQ)
private theorem _ho:@Eq (Nat → Nat → Nat → Nat → List Nat → List Nat → (List Nat × List Nat)) (_aD) (fun pa bit mv im rps pds =>
  List.rec (motive:=fun _ => List Nat → List Nat × List Nat) (fun _ => ([],[]))
    (fun rp _ ih pds =>
      match pds with
      | [] => ([],[])
      | pd :: pds =>
        let (_gP, _gQ) := ih pds
        if Nat.beq (Nat.land rp pa) pa && Nat.ble rp (2 * pa) && Nat.beq (Nat.land im rp) rp then
          (Nat.lor rp bit :: _gP,Nat.lor pd mv :: _gQ)
        else (_gP, _gQ)) rps pds) := by funext pa bit mv im rps pds; induction rps generalizing pds with | nil => rfl | cons rp rps ih => cases pds <;> simp only [_aD, ih]
def _L (bit mv im:Nat) :
  Nat → List Nat → List Nat → List Nat → List Nat → List Nat →
  (List Nat × List Nat × List Nat × List Nat)
 | _,[],rps,pds,trs,tds => (rps,pds,trs,tds)
 | a,ba :: bs,rps,pds,trs,tds =>
  if Nat.beq (Nat.land (Nat.shiftRight im a) 1) 0 then
   _L bit mv im (a+1) bs rps pds trs tds
  else
   let pa := Nat.shiftLeft 1 a
   let (_kg, _jb) := _aD pa bit mv im rps pds
   _L bit mv im (a+1) bs
    (Nat.lor pa bit :: rps) (Nat.lor ba mv :: pds) (_kg ++ trs) (_jb ++ tds)
private theorem _fb:@Eq (Nat → Nat → Nat → Nat → List Nat → List Nat → List Nat → List Nat → List Nat → (List Nat × List Nat × List Nat × List Nat)) (_L) (fun bit mv im a bs rps pds trs tds =>
    List.rec (motive:=fun _ => Nat → List Nat → List Nat → List Nat → List Nat → List Nat × List Nat × List Nat × List Nat)
      (fun _ rps pds trs tds => (rps,pds,trs,tds))
      (fun ba _ ih a rps pds trs tds =>
        if Nat.beq (Nat.land (Nat.shiftRight im a) 1) 0 then ih (a+1) rps pds trs tds
        else
          let pa := Nat.shiftLeft 1 a
          let (_kg, _jb) := _aD pa bit mv im rps pds
          ih (a + 1) (Nat.lor pa bit :: rps) (Nat.lor ba mv :: pds) (_kg ++ trs) (_jb ++ tds)) bs a rps pds trs tds) := by funext bit mv im a bs rps pds trs tds; induction bs generalizing a rps pds trs tds with | nil => rfl | cons ba bs ih => simp only [_L, ih]
def _X (n full:Nat) :
  Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Nat →
  (List Nat × List Nat × List Nat × List Nat × List Nat × List Nat)
 | _,[],nb,no,rps,pds,trs,tds => (nb,no,rps,pds,trs,tds)
 | r,m :: ms,nb,no,rps,pds,trs,tds =>
  let vid := n + r
  let bit := Nat.shiftLeft 1 vid
  let mv := Nat.lor m bit
  let im := Nat.lor (Nat.xor full m) (Nat.shiftLeft ((Nat.shiftLeft 1 r) - 1) n)
  let (rps', pds', trs', tds') := _L bit mv im 0 nb rps pds trs tds
  let no' := _bp m bit (no.take n) ++ (no.drop n) ++ [0]
  let nb' := nb ++ [mv]
  _X n full (r+1) ms nb' no' rps' pds' trs' tds'
private theorem _hC:@Eq (Nat → Nat → Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Nat → (List Nat × List Nat × List Nat × List Nat × List Nat × List Nat)) (_X) (fun n full r ms nb no rps pds trs tds =>
    List.rec (motive:=fun _ => Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Nat × List Nat × List Nat × List Nat × List Nat × List Nat)
      (fun _ nb no rps pds trs tds => (nb,no,rps,pds,trs,tds))
      (fun m _ ih r nb no rps pds trs tds =>
        let vid := n + r
        let bit := Nat.shiftLeft 1 vid
        let mv := Nat.lor m bit
        let im := Nat.lor (Nat.xor full m) (Nat.shiftLeft ((Nat.shiftLeft 1 r) - 1) n)
        let (rps', pds', trs', tds') := _L bit mv im 0 nb rps pds trs tds
        let no' := _bp m bit (no.take n) ++ (no.drop n) ++ [0]
        let nb' := nb ++ [mv]
        ih (r + 1) nb' no' rps' pds' trs' tds') ms r nb no rps pds trs tds) := by funext n full r ms nb no rps pds trs tds; induction ms generalizing r nb no rps pds trs tds with | nil => rfl | cons m ms ih => simp only [_X, ih]
def _u (rem:Nat):List Nat → Bool
 | [] => false
 | rp :: rps => if Nat.beq (Nat.land rem rp) rp then true else _u rem rps
private theorem _ij : @Eq (Nat → List Nat → Bool) (_u) (fun rem rps => List.rec (motive := fun _ => Bool) false (fun rp _ ih => if Nat.beq (Nat.land rem rp) rp then true else ih) rps) := by funext rem rps; induction rps with | nil => rfl | cons rp rps ih => simp only [_u, ih]
def _bB:List Nat → List (List Nat)
 | [] => []
 | a :: as_ => (a :: as_).map (fun b => [a,b]) ++ _bB as_
private theorem _iL : @Eq (List Nat → List (List Nat)) (_bB) (fun xs => List.rec (motive := fun _ => List (List Nat)) [] (fun a as_ ih => (a :: as_).map (fun b => [a, b]) ++ ih) xs) := by funext xs; induction xs with | nil => rfl | cons a as_ ih => simp only [_bB, ih]
def _bd (a:Nat):List Nat → List (List Nat)
 | [] => []
 | b :: bs => (b :: bs).map (fun c => [a,b,c]) ++ _bd a bs
private theorem _iz : @Eq (Nat → List Nat → List (List Nat)) (_bd) (fun a xs => List.rec (motive := fun _ => List (List Nat)) [] (fun b bs ih => (b :: bs).map (fun c => [a, b, c]) ++ ih) xs) := by funext a xs; induction xs with | nil => rfl | cons b bs ih => simp only [_bd, ih]
def _bg:List Nat → List (List Nat)
 | [] => []
 | a :: as_ => _bd a (a :: as_) ++ _bg as_
private theorem _iA : @Eq (List Nat → List (List Nat)) (_bg) (fun xs => List.rec (motive := fun _ => List (List Nat)) [] (fun a as_ ih => _bd a (a :: as_) ++ ih) xs) := by funext xs; induction xs with | nil => rfl | cons a as_ ih => simp only [_bg, ih]
def _bQ (_gR _gx _hD:List Nat):List (List Nat) :=
 _gR.map (fun a => [a]) ++ _bB _gx ++ _bg _hD
def _y:Nat → List Nat → Nat → Nat
 | _,[],acc => acc
 | i,c :: cs,acc =>
  let acc' := if Nat.beq c 6 then Nat.lor acc (Nat.shiftLeft 1 i) else acc
  _y (i+1) cs acc'
private theorem _hY : @Eq (Nat → List Nat → Nat → Nat) (_y) (fun i cs acc => List.rec (motive := fun _ => Nat → Nat → Nat) (fun _ a => a) (fun c _ ih i a => ih (i + 1) (if Nat.beq c 6 then Nat.lor a (Nat.shiftLeft 1 i) else a)) cs i acc) := by funext i cs acc; induction cs generalizing i acc with | nil => rfl | cons c cs ih => simp only [_y, ih]
def _P (rB s0 s1 s2:Nat):Nat :=
 if Nat.beq rB 0 then s0 else if Nat.beq rB 1 then s0+s1 else s0+s1+s2
def _H (nb rps pds trs tds:List Nat) (_dh:Nat → Nat → Prop):Prop :=
 let n := nb.length
 rps.length=pds.length ∧
 (∀ idx < rps.length, ∃ b a,b < a∧a < n∧_dh b a ∧
  _a rps idx=Nat.lor (Nat.shiftLeft 1 b) (Nat.shiftLeft 1 a) ∧
  _a pds idx=Nat.lor (_a nb b) (_a nb a)) ∧
 (∀ b a,b < a → a < n → _dh b a →
  ∃ idx < rps.length,
   _a rps idx=Nat.lor (Nat.shiftLeft 1 b) (Nat.shiftLeft 1 a) ∧
   _a pds idx=Nat.lor (_a nb b) (_a nb a)) ∧
 (∀ t ∈ trs, ∃ c b a,c < b∧b < a∧a < n∧_dh c b∧_dh c a∧_dh b a ∧
  t=Nat.lor (Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 b)) (Nat.shiftLeft 1 a)) ∧
 (∀ td ∈ tds, ∃ c b a,c < b∧b < a∧a < n∧_dh c b∧_dh c a∧_dh b a ∧
  td=Nat.lor (Nat.lor (_a nb c) (_a nb b)) (_a nb a)) ∧
 (∀ c b a,c < b → b < a → a < n → _dh c b → _dh c a → _dh b a →
  Nat.lor (Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 b)) (Nat.shiftLeft 1 a) ∈ trs ∧
  Nat.lor (Nat.lor (_a nb c) (_a nb b)) (_a nb a) ∈ tds)
def _ar (below pds tds:List Nat):List Nat :=
 match _ah (0 :: (below ++ pds ++ tds)) with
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
noncomputable def _bx (P:Type) [PartialOrder P] [Fintype P]
  (_gS:List (P × P)):ℕ :=
 Nat.card {σ : P ≃ Fin (Fintype.card P) //
  (∀ a b:P,a < b → σ a < σ b) ∧
   ∀ c ∈ _gS, σ c.1 < σ c.2}
noncomputable def _aZ (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] (H B : Finset P) : Finset (Finset P) := by
 classical
 exact H.powerset.filter
  (fun M => B ⊆ M ∧ ∀ x ∈ M, ∀ z ∈ H,z ≤ x → z ∈ M)
def _cO (P:Type) [PartialOrder P]:ℕ → Set P
 | 0 => Set.univ
 | t+1 => _cO P t \ {x ∈ _cO P t | ∀ z ∈ _cO P t, ¬ z < x}
private theorem _jc : @Eq ((P : Type) → [PartialOrder P] → ℕ → Set P) (_cO) (fun P _ t => Nat.rec (motive := fun _ => Set P) Set.univ (fun _ s => s \ {x ∈ s | ∀ z ∈ s, ¬ z < x}) t) := by funext P _ t; induction t with | zero => rfl | succ t ih => simp only [_cO, ih]
def _d (P:Type) [PartialOrder P] (t:ℕ):Set P :=
 {x ∈ _cO P t | ∀ z ∈ _cO P t, ¬ z < x}
def _cA (P:Type) [PartialOrder P] (r:ℕ):Set P :=
 {x:P | ∃ q ≤ r,x ∈ _d P q}
def _aw (P:Type) [PartialOrder P] (r:ℕ):Set P :=
 {w:P | w ∈ _cA P r ∨ ¬ (∀ x ∈ _cA P r,x < w)}
noncomputable def _g {P : Type} [PartialOrder P] (_b : List P) (w : P) : ℕ := by
 classical
 exact ∑ i ∈ (Finset.range _b.length).filter
  (fun i => ∃ hi:i < _b.length,_b[i] < w),2 ^ i
noncomputable def _c {P : Type} [PartialOrder P] (_b : List P) : List ℕ := by
 classical
 exact (List.range _b.length).map fun j =>
  ∑ i ∈ (Finset.range _b.length).filter
   (fun i => ∃ (hi:i < _b.length) (hj:j < _b.length),_b[i] ≤ _b[j]),2 ^ i
noncomputable def _C {P : Type} [PartialOrder P] (_b : List P) : List ℕ := by
 classical
 exact (List.range _b.length).map fun i =>
  ∑ j ∈ (Finset.range _b.length).filter
   (fun j => ∃ (hi:i < _b.length) (hj:j < _b.length),_b[i] < _b[j]),2 ^ j
noncomputable def _w {P : Type} [PartialOrder P] (_b : List P) : List ℕ := by
  classical
  exact (List.range _b.length).map fun i =>
    ((Finset.range _b.length).filter
      (fun j => ∃ (hi:i < _b.length) (hj:j < _b.length),
        ¬ _b[i] ≤ _b[j] ∧ ¬ _b[j] ≤ _b[i])).card
noncomputable def _eJ {α : Type} (r : α → α → Prop) (x : α):List α → List α
  | [] => [x]
  | y :: ys => by
    classical
    exact if r x y then x :: y :: ys else y :: _eJ r x ys
private theorem _iM : @Eq ({α : Type} → (α → α → Prop) → α → List α → List α) (@_eJ) (fun {α} r x ys => List.rec (motive := fun _ => List α) [x] (fun y ys ih => by classical exact if r x y then x :: y :: ys else y :: ih) ys) := by funext α r x ys; induction ys with | nil => rfl | cons y ys ih => simp only [_eJ, ih]
noncomputable def _dP {α : Type} (r : α → α → Prop):List α → List α
 | [] => []
 | x :: xs => _eJ r x (_dP r xs)
private theorem _iB : @Eq ({α : Type} → (α → α → Prop) → List α → List α) (@_dP) (fun {α} r xs => List.rec (motive := fun _ => List α) [] (fun x _ ih => _eJ r x ih) xs) := by funext α r xs; induction xs with | nil => rfl | cons x xs ih => simp only [_dP, ih]
noncomputable def _ai {P : Type} [Fintype P] (r : P → P → Prop) (S : Set P) : List P := by
 classical
 exact _dP r S.toFinset.toList
def _ak {P:Type} [PartialOrder P] (_b:List P) (_e:P → P → Prop) (a b:P):Prop :=
 _g _b a < _g _b b ∨
 (_g _b a=_g _b b∧_e a b)
noncomputable def _S (P:Type) [PartialOrder P] [Fintype P]
  (_e:P → P → Prop) (r:ℕ):ℕ → (List P × List P)
 | 0 =>
  let l0 := _ai _e (_d P 0)
  (l0,l0)
 | t+1 =>
  let prev := (_S P _e r t).2
  let lt1 := _ai (_ak prev _e) (_d P (t + 1) ∩ _aw P r)
  (lt1,prev ++ lt1)
private theorem _fI:@Eq ((P:Type) → [PartialOrder P] → [Fintype P] → (P → P → Prop) → ℕ → ℕ → (List P × List P)) (_S) (fun P _ _ _e r t =>
    Nat.rec (motive:=fun _ => List P × List P)
      (let l0 := _ai _e (_d P 0); (l0, l0))
      (fun u _kh =>
        let prev := _kh.2
        let lt1 := _ai (_ak prev _e) (_d P (u + 1) ∩ _aw P r)
        (lt1, prev ++ lt1)) t) := by funext P _ _ _e r t; induction t with | zero => rfl | succ t ih => simp only [_S, ih]
noncomputable def _G (P:Type) [PartialOrder P] [Fintype P]
  (_e:P → P → Prop) (r t:ℕ):List P :=
 (_S P _e r t).1
noncomputable def _k (P:Type) [PartialOrder P] [Fintype P]
  (_e:P → P → Prop) (r t:ℕ):List P :=
 (_S P _e r t).2
noncomputable def _i (P:Type) [PartialOrder P] [Fintype P]
  (_e:P → P → Prop) (r:ℕ):List P :=
 _k P _e r (Fintype.card P)
def _bn (lk:ℕ) (P:Type) [PartialOrder P] [Fintype P]:Prop :=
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
noncomputable def _eK {P:Type} (_b:List P) (_e:P → P → Prop) (_f:ℕ):List ℕ :=
  _dP (fun i j => ∃ (hi:i < _b.length) (hj:j < _b.length),_e _b[i] _b[j])
    (List.range _f)
noncomputable def _cf {P : Type} (_b : List P) (M : ℕ) : Finset P := by
  classical
  exact ((Finset.range _b.length).filter (fun i => M.testBit i=true)).biUnion
    (fun i => if hi:i < _b.length then {_b[i]} else ∅)
noncomputable def _eM {P:Type} [PartialOrder P] [Fintype P] (_b:List P) (M:ℕ):ℕ :=
 W P (_cf _b M)
noncomputable def _eN {P:Type} [PartialOrder P] [Fintype P] (_b:List P) (u v M:ℕ):ℕ :=
 if hu:u < _b.length then
  if hv:v < _b.length then
   F P _b[u] _b[v] (_cf _b M)
  else 0
 else 0
def _fJ (lk r:Nat) (b:List Nat):Bool :=
  let n := b.length
  let l1 := (List.range n).filter (fun i =>
    Nat.ble 2 i && Nat.ble (Nat.xor (_a b i) (Nat.shiftLeft 1 i)+1) 4)
  let _ki := if Nat.beq r 1 then 2 else 2 + l1.length
  let lrIn := if Nat.beq r 1 then l1 else
    (List.range n).filter (fun i =>
      Nat.ble _ki i && Nat.ble (Nat.xor (_a b i) (Nat.shiftLeft 1 i)+1) (Nat.shiftLeft 1 _ki))
  let cIn := lrIn.length
  let _jR := n - _ki
  let incB (i : Nat) : Nat :=
    ((List.range n).filter (fun j =>
      !Nat.beq j i &&
      Nat.beq (Nat.land (Nat.shiftRight (_a b i) j) 1) 0 &&
      Nat.beq (Nat.land (Nat.shiftRight (_a b j) i) 1) 0)).length
  let maxLr := if Nat.beq lk 1 && Nat.beq r 1 then 2 else 3
  (List.range (maxLr+1 - cIn)).all fun k =>
    if (Nat.ble 1 k && Nat.ble 7 (_jR+k - 1)) ||
       (Nat.beq lk 2 && Nat.beq r 1 && Nat.ble 1 k) ||
       lrIn.any (fun y => Nat.ble 7 (incB y+k)) then true
    else
      let _kj := if Nat.ble 1 k then k * (7 - _jR - k) else 0
      let _kz := (lrIn.map (fun y => 6 - incB y - k)).sum
      Nat.ble (n+k+_kj+_kz) 16
def _gT (lk r:Nat) (_bR:List (List Nat)):Bool :=
 _bR.all (_fJ lk r)
def _hE {α : Type} (l:List α) (p : α → Bool):List Nat :=
 (List.range l.length).filter
  (fun i => if hi:i < l.length then p l[i] else false)
private def _p := (by have _h := (OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1.r1_b0 (((((_x, _a), (_ig, _bw)), ((_a5, _ah), (_ae, (_av, _E)))), (((_l, _a1), (_ay, _aT)), ((_aY, _bl), (_ab, (_dX, _bA))))), ((((_v, _aU), (_a2, _bp)), ((_aD, _L), (_X, (_u, _bB)))), (((_bd, _bg), (_bQ, _y)), ((_P, _H), (_ar, (_fJ, _gT)))))) (Prod.ext (Prod.ext (Prod.ext (Prod.ext (Prod.ext rfl _jA) (Prod.ext _ja _ih)) (Prod.ext (Prod.ext _hX _iH) (Prod.ext _gv (Prod.ext _gN rfl)))) (Prod.ext (Prod.ext (Prod.ext _iI _i3) (Prod.ext rfl _iJ)) (Prod.ext (Prod.ext _ii _iK) (Prod.ext rfl (Prod.ext rfl rfl))))) (Prod.ext (Prod.ext (Prod.ext (Prod.ext _gO _gw) (Prod.ext _ix _iy)) (Prod.ext (Prod.ext _ho _fb) (Prod.ext _hC (Prod.ext _ij _iL)))) (Prod.ext (Prod.ext (Prod.ext _iz _iA) (Prod.ext rfl _hY)) (Prod.ext (Prod.ext rfl rfl) (Prod.ext rfl (Prod.ext rfl rfl)))))) ((((W, (F, _bx)), (_aZ, (_cO, _d))), ((_cA, (_aw, (@_g))), (((@_c), (@_C)), ((@_w), (@_eJ))))), ((((@_dP), ((@_ai), (@_ak))), (_S, (_G, _k))), ((_i, (_bn, (@_eK))), (((@_cf), (@_eM)), ((@_eN), (@_hE)))))) (Prod.ext (Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl rfl)) (Prod.ext rfl (Prod.ext _jc rfl))) (Prod.ext (Prod.ext rfl (Prod.ext rfl rfl)) (Prod.ext (Prod.ext rfl rfl) (Prod.ext rfl _iM)))) (Prod.ext (Prod.ext (Prod.ext _iB (Prod.ext rfl rfl)) (Prod.ext _fI (Prod.ext rfl rfl))) (Prod.ext (Prod.ext rfl (Prod.ext rfl rfl)) (Prod.ext (Prod.ext rfl rfl) (Prod.ext rfl rfl)))))); dsimp only at _h; exact _h)
structure _bC where
 mask:Nat
 w:Nat
 phi:Nat
def _bq (target:Nat):List _bC → (Nat × Nat)
 | [] => (0,0)
 | h :: hs => if Nat.beq h.mask target then (h.w,h.phi) else _bq target hs
def _D:Nat → List Nat → List (Nat × Nat × Nat)
 | _,[] => []
 | i,o :: os => (i,Nat.shiftLeft 1 i,o) :: _D (i+1) os
def _Z (D z:Nat):List (Nat × Nat × Nat) → Nat → Nat
 | [],acc => acc
 | (u,vBit,w3) :: ps,acc =>
  let acc' := if Nat.beq u z && Nat.beq (Nat.land D vBit) 0 then acc + w3 else acc
  _Z D z ps acc'
def _aK (outs prs:List (Nat × Nat × Nat)):List Nat → List _bC → List _bC
 | [],hist => hist
 | D :: ds,hist =>
  let (wD, pD) := outs.foldl (fun (wA, pA) (z, zBit, outZ) =>
   if !Nat.beq (Nat.land D zBit) 0 && Nat.beq (Nat.land D outZ) 0 then
    let pd := Nat.xor D zBit
    let (wz, phz) := _bq pd hist
    let ew := _Z D z prs 0
    (wA+wz,pA+phz+wz * ew)
   else (wA,pA)) (0,0)
  _aK outs prs ds ({ mask:=D,w:=wD,phi:=pD } :: hist)
def _q (_o:Nat) (outs:List (Nat × Nat × Nat)) (dlist:List Nat)
  (x y mode:Nat):Bool :=
 let hist := _aK outs [(x, Nat.shiftLeft 1 y, 3)] dlist [{ mask := 0, w := 1, phi := 0 }]
 hist.all fun h =>
  if !Nat.beq (Nat.land h.mask _o) _o then true
  else if Nat.beq mode 0 then Nat.ble h.phi (2 * h.w)
  else if Nat.beq mode 1 then Nat.ble h.w h.phi
  else Nat.ble h.w h.phi && Nat.ble h.phi (2 * h.w)
def _aN:Nat → Nat → List Nat → (List Nat × Nat)
 | 0,s,acc => (acc.reverse,s)
 | k+1,s,acc => _aN k (Nat.shiftRight s 16) (Nat.land s 65535 :: acc)
def _W (_f n _o:Nat) (below:List Nat) (outs:List (Nat × Nat × Nat))
    (dlist:List Nat):List Nat → Option (List (Nat × Nat))
  | [] => some []
  | w :: ws =>
    let x := Nat.land w 15
    let y := Nat.land (Nat.shiftRight w 4) 15
    let dir := Nat.land (Nat.shiftRight w 8) 15
    if !(Nat.ble (x+1) _f && Nat.ble _f y && Nat.ble (y+1) n) then none
    else if Nat.beq (Nat.land (Nat.shiftRight (_a below y) x) 1) 1 ||
            Nat.beq (Nat.land (Nat.shiftRight (_a below x) y) 1) 1 then none
    else if !(Nat.beq dir 0 || Nat.beq dir 1) then none
    else if !_q _o outs dlist x y dir then none
    else match _W _f n _o below outs dlist ws with
      | none => none
      | some rest => some ((if Nat.beq dir 1 then (x,y) else (y,x)) :: rest)
def _cv (u v:Nat):List (Nat × Nat) → Bool
 | [] => false
 | (a,b) :: rest => if Nat.beq u a && Nat.beq v b then true else _cv u v rest
def _O (perm:List Nat) (below:List Nat) (_M:List (Nat × Nat)) :
  List Nat → Nat → List (Nat × Nat × Nat) → Option (Nat × List (Nat × Nat × Nat))
 | [],sumW,acc => if Nat.ble 1 sumW then some (sumW,acc) else none
 | [_],_,_ => none
 | _gU :: w :: rest,sumW,acc =>
  let u := Nat.land _gU 15
  let v := Nat.land (Nat.shiftRight _gU 4) 15
  let _cP := _v u v perm &&
   Nat.beq (Nat.land (Nat.shiftRight (_a below v) u) 1) 0
  if !(_cP || _cv u v _M) || Nat.beq w 0 then none
  else _O perm below _M rest (sumW+w) ((u,Nat.shiftLeft 1 v,3 * w) :: acc)
def _az (_o:Nat) (below:List Nat) (outs:List (Nat × Nat × Nat))
  (dlist:List Nat) (_M:List (Nat × Nat)):List (List Nat) → Nat → Bool
 | [],_ => true
 | perm :: _hZ,s =>
  let kW := Nat.land s 65535
  let s := Nat.shiftRight s 16
  let (_dZ, s') := _aN (2 * kW) s []
  match _O perm below _M _dZ 0 [] with
  | none => false
  | some (sumW,prs) =>
   let hist := _aK outs prs dlist [{ mask := 0, w := 1, phi := 0 }]
   let twoW := 2 * sumW
   let okAll := hist.all fun h =>
    if !Nat.beq (Nat.land h.mask _o) _o then true
    else Nat.ble h.phi (twoW * h.w)
   okAll && _az _o below outs dlist _M _hZ s'
def _ao (leafKind rB s0 s1 s2:Nat) (below outL incL trs:List Nat) :
    Option (List (List Nat)) :=
  if (Nat.beq leafKind 3 || Nat.beq leafKind 4 || Nat.beq leafKind 5) &&
     !_dX leafKind (_a incL 0) (_a incL 1) then none
  else
    let n := below.length
    let _f := if Nat.beq rB 0 then s0 else if Nat.beq rB 1 then s0 + s1 else s0 + s1 + s2
    let full := (Nat.shiftLeft 1 n) - 1
    let _o := (Nat.shiftLeft 1 _f) - 1
    let _h0 := _l n 0
    let _jS := _l _f 0
    let _s := _h0.map fun i => Nat.xor (_a below i) (Nat.shiftLeft 1 i)
    let _kD := _jS.any fun x =>
      (_l (_f - (x+1)) (x+1)).any fun y =>
        Nat.beq (_a _s x) (_a _s y) &&
        _E below (Nat.land (_a outL x) (Nat.xor full (_a outL y))) &&
        _E below (Nat.land (_a outL y) (Nat.xor full (_a outL x)))
    if _kD then none
    else
      let _kE := _h0.any fun x =>
        Nat.beq (_a incL x) 6 &&
        (_l (n - (x+1)) (x+1)).any fun y =>
          Nat.beq (_a incL y) 6 &&
          Nat.beq (_a outL x) (_a outL y) &&
          _E below (Nat.land (_a _s x) (Nat.xor full (_a _s y))) &&
          _E below (Nat.land (_a _s y) (Nat.xor full (_a _s x)))
      if _kE then none
      else
        let _kF := (_l _o 1).any fun sm =>
          Nat.ble (_x sm+1) n &&
          _h0.all fun w =>
            if Nat.beq (Nat.land (Nat.shiftRight sm w) 1) 1 then true
            else Nat.beq (Nat.land (_a _s w) sm) sm
        if _kF then none
        else
          let badTr := trs.any fun t =>
            if !Nat.beq (Nat.land t _o) t then false
            else
              let tEls := _jS.filter fun i => Nat.beq (Nat.land (Nat.shiftRight t i) 1) 1
              let hasLt := _h0.any fun k =>
                Nat.beq (Nat.land (Nat.shiftRight t k) 1) 0 &&
                (tEls.any fun c =>
                  Nat.beq (Nat.land (Nat.shiftRight (_a _s c) k) 1) 1 ||
                  Nat.beq (Nat.land (Nat.shiftRight (_a outL c) k) 1) 1) &&
                (tEls.any fun a =>
                  Nat.beq (Nat.land (Nat.shiftRight (_a _s a) k) 1) 0 &&
                  Nat.beq (Nat.land (Nat.shiftRight (_a outL a) k) 1) 0 &&
                  (tEls.any fun b => !Nat.beq b a && Nat.beq (Nat.land (Nat.shiftRight (_a _s b) k) 1) 0))
              let hasGt := _h0.any fun k =>
                Nat.beq (Nat.land (Nat.shiftRight t k) 1) 0 &&
                (tEls.any fun c =>
                  Nat.beq (Nat.land (Nat.shiftRight (_a _s c) k) 1) 1 ||
                  Nat.beq (Nat.land (Nat.shiftRight (_a outL c) k) 1) 1) &&
                (tEls.any fun a =>
                  Nat.beq (Nat.land (Nat.shiftRight (_a _s a) k) 1) 0 &&
                  Nat.beq (Nat.land (Nat.shiftRight (_a outL a) k) 1) 0 &&
                  (tEls.any fun b => !Nat.beq b a && Nat.beq (Nat.land (Nat.shiftRight (_a outL b) k) 1) 0))
              !(hasLt && hasGt)
          if badTr then none
          else
            let req := _ay rB s0 s1 s2 _f below
            let gps := (_aT _f _f req 0).filter (_aU full below _s outL)
            if gps.isEmpty then none else some gps
def _aE (rB s0 s1 s2:Nat) (below outL incL pds tds:List Nat)
    (gps:List (List Nat)) (c:Nat):Option Bool :=
  if Nat.beq c 0 then some false
  else
    let n := below.length
    let _f := if Nat.beq rB 0 then s0 else if Nat.beq rB 1 then s0 + s1 else s0 + s1 + s2
    let _o := (Nat.shiftLeft 1 _f) - 1
    let full := (Nat.shiftLeft 1 n) - 1
    let dlist := match _ah (0 :: (below ++ pds ++ tds)) with
      | _ :: ds => ds
      | [] => []
    let outs := _D 0 outL
    let tag := Nat.land c 15
    if Nat.beq tag 1 then
      let x := Nat.land (Nat.shiftRight c 4) 15
      let y := Nat.land (Nat.shiftRight c 8) 15
      if !(Nat.ble (x+1) _f && Nat.ble _f y && Nat.ble (y+1) n) then none
      else if Nat.beq (Nat.land (Nat.shiftRight (_a below y) x) 1) 1 ||
              Nat.beq (Nat.land (Nat.shiftRight (_a below x) y) 1) 1 then none
      else if _q _o outs dlist x y 2 then some true else none
    else if Nat.beq tag 2 then
      let x := Nat.land (Nat.shiftRight c 4) 15
      let y := Nat.land (Nat.shiftRight c 8) 15
      let dir := Nat.land (Nat.shiftRight c 12) 15
      if !(Nat.ble (x+1) _f && Nat.ble _f y && Nat.ble (y+1) n) then none
      else if Nat.beq (Nat.land (Nat.shiftRight (_a below y) x) 1) 1 ||
              Nat.beq (Nat.land (Nat.shiftRight (_a below x) y) 1) 1 then none
      else if !(Nat.beq dir 0 || Nat.beq dir 1) then none
      else if !_q _o outs dlist x y dir then none
      else
        let (u, v) := if Nat.beq dir 1 then (x, y) else (y, x)
        let _h1 := Nat.xor (_a below u) (Nat.shiftLeft 1 u)
        let _h2 := Nat.xor (_a below v) (Nat.shiftLeft 1 v)
        let dm := Nat.land _h2 (Nat.xor full _h1)
        let dp := Nat.land (_a outL u) (Nat.xor full (_a outL v))
        let slack := if Nat.ble (v + 1) _f then 0 else 6 - _a incL v
        let _jC := Nat.ble (_x dm + _x dp + slack) 1 ||
                      (Nat.beq slack 0 && Nat.beq dm 0 && _E below dp)
        if _jC then some true else none
    else if Nat.beq tag 3 then
      let s := Nat.shiftRight c 16
      let kF := Nat.land s 65535
      let s := Nat.shiftRight s 16
      let (_gV, s') := _aN kF s []
      match _W _f n _o below outs dlist _gV with
      | none => none
      | some _M =>
        if _az _o below outs dlist _M gps s' then some true else none
    else none
def _f4 (_bR:List (List Nat)):List (List Nat) :=
 _bR.foldl (fun acc b =>
  (_l b.length 1).foldl (fun ac k =>
   let tk := b.take k
   if _bw tk ac then ac else tk :: ac) acc) []
structure _bY where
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
def _bS (_f5:Option (Nat × Nat)) (rB s0:Nat) (st:_bY) :
  List (List Nat) :=
 let n := st.below.length
 let full := (Nat.shiftLeft 1 n) - 1
 let _a6 := if Nat.beq rB 0 then s0 else if Nat.beq rB 1 then s0 + st.s1 else s0 + st.s1 + st.s2
 let brM := if Nat.ble (rB + 1) st.depth then (Nat.shiftLeft 1 _a6) - 1 else 0
 let _N := _y 0 st.incL 0
 let _gR := (_ah (st.below ++ st.pds ++ st.tds)).filter fun m =>
  Nat.beq (Nat.land m _N) _N &&
  !Nat.beq (Nat.land m st.prevM) 0 &&
  (Nat.beq brM 0 || !Nat.beq (Nat.land m brM) brM) &&
  Nat.ble (_x (Nat.xor full m)) 6 &&
  st.trs.all (fun t => !Nat.beq (Nat.land m t) 0)
 let _gx := _gR.filter fun m => Nat.ble (_x (Nat.xor full m)) 5
 let _hD := _gx.filter fun m => Nat.ble (_x (Nat.xor full m)) 4
 let _jT := _bQ _gR _gx _hD
 match _f5 with
 | none => _jT
 | some (lo,cnt) => (_jT.drop lo).take cnt
def _du (leafKind rB s0:Nat) (hasPrev:Bool) (prevPrefs:List (List Nat))
    (_f5:Option (Nat × Nat)) (st:_bY) (_j:List Nat):Option _bY :=
  if !_bw _j (_bS _f5 rB s0 st) then none
  else if !_bA rB st.depth leafKind _j then none
  else
    let n := st.below.length
    let full := (Nat.shiftLeft 1 n) - 1
    let _Y := if Nat.beq rB 0 then 0 else if Nat.beq rB 1 then s0 else s0 + st.s1
    let sz := _j.length
    let _kG := _j.foldl (fun acc m =>
      match acc with
      | none => none
      | some il => _a2 (Nat.xor full m) il) (some st.incL)
    match _kG with
    | none => none
    | some ni0 =>
      let _iN :=
        if Nat.beq sz 1 then false
        else if Nat.beq sz 2 then
          _u (Nat.xor full (Nat.lor (_a _j 0) (_a _j 1))) st.rps
        else
          !Nat.beq (Nat.lor (Nat.lor (_a _j 0) (_a _j 1)) (_a _j 2)) full ||
          _u (Nat.xor full (Nat.lor (_a _j 0) (_a _j 1))) st.rps ||
          _u (Nat.xor full (Nat.lor (_a _j 0) (_a _j 2))) st.rps ||
          _u (Nat.xor full (Nat.lor (_a _j 1) (_a _j 2))) st.rps
      if _iN then none
      else
        let (nb, no, nrps, npds, ntrs, ntds) :=
          _X n full 0 _j st.below st.outL st.rps st.pds st.trs st.tds
        let ni := ni0 ++ _j.map (fun m => _x (Nat.xor full m) + (sz - 1))
        let o0 := _a no 0
        let o1 := _a no 1
        let _jd := if Nat.beq s0 2 then
          Nat.ble (_x (Nat.xor o0 (Nat.land o0 o1))+(6 - _a ni 1)) 1
        else
          let o2 := _a no 2
          Nat.ble (_x (Nat.xor o0 (Nat.land o0 o1))+(6 - _a ni 1)) 1 ||
          Nat.ble (_x (Nat.xor o0 (Nat.land o0 o2))+(6 - _a ni 2)) 1 ||
          Nat.ble (_x (Nat.xor o1 (Nat.land o1 o2))+(6 - _a ni 2)) 1
        if _jd then none
        else
          let ndepth := st.depth + 1
          let ns1 := if Nat.beq st.depth 0 then sz else st.s1
          let ns2 := if Nat.beq st.depth 1 then sz else st.s2
          if hasPrev && Nat.ble rB ndepth &&
             !_bw (_ab _Y nb) prevPrefs then none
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
def _aO (leafKind:Nat):_bY :=
 if Nat.beq leafKind 0 then
  {depth:=0,s1:=0,s2:=0,prevM:=7,
   below:=[1,2,4],outL:=[0,0,0],incL:=[2,2,2],
   rps:=[3,5,6],pds:=[3,5,6],trs:=[7],tds:=[7] }
 else
  {depth:=0,s1:=0,s2:=0,prevM:=3,
   below:=[1,2],outL:=[0,0],incL:=[1,1],
   rps:=[3],pds:=[3],trs:=[],tds:=[] }
def _fw:=_p.1.1.1.1.1.1
def _b4:=_p.1.1.1.1.1.2.1
def _bI:=_p.1.1.1.1.1.2.2
theorem _i4 :
  ∀ {α β : Type} (_aZ:Finset α) (α_w W : α → ℕ) (_gW : β → α → ℕ) (E:ℕ) (C1 : β → ℕ) (hE_pos:0 < E) (hE_eq:E = ∑ M ∈ _aZ, α_w M * W M) (p : β) (hC:C1 p = ∑ M ∈ _aZ, α_w M * _gW p M) (hW:∀ M ∈ _aZ,W M≤3 * _gW p M),E≤3 * C1 p:=_p.1.1.1.1.2.1
theorem _i5 :
  ∀ {α β : Type} (_aZ:Finset α) (α_w W : α → ℕ) (_gW : β → α → ℕ) (E:ℕ) (C1 : β → ℕ) (hE_pos:0 < E) (hE_eq:E = ∑ M ∈ _aZ, α_w M * W M) (p : β) (hC:C1 p = ∑ M ∈ _aZ, α_w M * _gW p M) (hW:∀ M ∈ _aZ,3 * _gW p M≤2 * W M),3 * C1 p≤2 * E:=_p.1.1.1.1.2.2.1
theorem _gX :
  ∀ {α β : Type} (_aZ:Finset α) (α_w W : α → ℕ) (_gW : β → α → ℕ) (E:ℕ) (C1 : β → ℕ) (hE_pos:0 < E) (hE_eq:E = ∑ M ∈ _aZ, α_w M * W M) (_d0:List (β × ℕ)) (_dq:0 < (_d0.map Prod.snd).sum) (hC:∀ pw ∈ _d0,C1 pw.1 = ∑ M ∈ _aZ, α_w M * _gW pw.1 M) (hbad:∀ pw ∈ _d0,2 * E < 3 * C1 pw.1) (hcols:∀ M ∈ _aZ,(_d0.map (fun pw => 3 * pw.2 * _gW pw.1 M)).sum≤2 * (_d0.map Prod.snd).sum * W M),False:=_p.1.1.1.1.2.2.2
def _at:=_p.1.1.1.2.1.1
def _eO:=_p.1.1.1.2.1.2.1
theorem _i0 :
  ∀ {α : Type} (f : α → Nat) (l:List α) (i:Nat) (hi:i < l.length),_a (l.map f) i=f l[i]:=_p.1.1.1.2.1.2.2
def _dj:=_p.1.1.1.2.2.1
def _c6:=_p.1.1.1.2.2.2.1
def _hz:=_p.1.1.1.2.2.2.2
def _fq:=_p.1.1.2.1.1.1
def _hp:=_p.1.1.2.1.1.2.1
def _cQ:=_p.1.1.2.1.1.2.2
def _bM:=_p.1.1.2.1.2.1
def _gp:=_p.1.1.2.1.2.2.1
def _fK:=_p.1.1.2.1.2.2.2
def _h3:=_p.1.1.2.2.1.1
def _h4:=_p.1.1.2.2.1.2.1
def _h5:=_p.1.1.2.2.1.2.2
def _dv:=_p.1.1.2.2.2.1.1
def _fr:=_p.1.1.2.2.2.1.2
def _gY:=_p.1.1.2.2.2.2.1
private def _F
  (weightedPairs:List (Nat × Nat × Nat))
  (F_fn:Nat → Nat → Nat → Nat) (M:Nat):Nat :=
 (weightedPairs.map (fun p => p.2.2 * F_fn p.1 p.2.1 M)).sum
private theorem _fL (weightedPairs : List (Nat × Nat × Nat)) (W_fn : Nat → Nat) (F_fn : Nat → Nat → Nat → Nat) (hist : List _bC) (pd : Nat) (_b5 : ∀ h ∈ hist, h.w = W_fn h.mask ∧ h.phi = _F weightedPairs F_fn h.mask) (hex : ∃ h ∈ hist, h.mask = pd) : _bq pd hist = (W_fn pd, _F weightedPairs F_fn pd) := by
  induction hist with
  | nil =>
      simp at hex
  | cons h hs ih =>
      by_cases heq:h.mask=pd
      · have hh := _b5 h (by simp)
        have hb:Nat.beq h.mask pd=true:=(OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z15 _ _).mpr heq
        unfold _bq
        rw [if_pos hb,hh.1,hh.2,heq]
      · have _hA:∀ h ∈ hs,
            h.w = W_fn h.mask ∧ h.phi = _F weightedPairs F_fn h.mask := by
          intro x hx
          exact _b5 x (by simp [hx])
        have hex' : ∃ h ∈ hs, h.mask = pd := by
          obtain ⟨x,hx,hxp⟩:=hex
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact False.elim (heq hxp)
          · exact ⟨x,hx,hxp⟩
        have hb:Nat.beq h.mask pd=false:=OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z16 _ _ heq
        simpa [_bq,hb] using ih _hA hex'
private theorem _eP (weightedPairs : List (Nat × Nat × Nat)) (D z acc : Nat) : _Z D z (weightedPairs.map (fun p => (p.1, Nat.shiftLeft 1 p.2.1, p.2.2))) acc = acc + (weightedPairs.map (fun p => if z = p.1 ∧ D.testBit p.2.1 = false then p.2.2 else 0)).sum := by
  induction weightedPairs generalizing acc with
  | nil =>
      simp [_Z]
  | cons p ps ih =>
      rcases p with ⟨x,y,w⟩
      have hb :
          (Nat.beq x z && Nat.beq (Nat.land D (Nat.shiftLeft 1 y)) 0)=true ↔
            z = x ∧ D.testBit y = false := by
        rw [Bool.and_eq_true,OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z15,OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z15,
          OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z7]
        exact ⟨fun h => ⟨h.1.symm,h.2⟩,
          fun h => ⟨h.1.symm,h.2⟩⟩
      simp only [List.map_cons,_Z,List.sum_cons,Prod.fst,Prod.snd]
      rw [ih]
      by_cases hc:z=x∧D.testBit y=false
      · rw [if_pos (hb.mpr hc),if_pos hc]
        simp only [Nat.add_assoc]
      · have hn :
            ¬ (Nat.beq x z && Nat.beq (Nat.land D (Nat.shiftLeft 1 y)) 0)=true :=
          fun ht => hc (hb.mp ht)
        rw [if_neg hn,if_neg hc]
        simp only [Nat.zero_add]
private theorem _hF (k : Nat) (os : List Nat) : _D k os = (List.range os.length).map (fun j => (k + j, Nat.shiftLeft 1 (k + j), _a os j)) := by
  induction os generalizing k with
  | nil =>
      simp [_D]
  | cons o os ih =>
      simp only [_D,List.length_cons,List.range_succ_eq_map,
        List.map_cons,List.map_map,_a,Nat.add_zero,ih]
      congr 1
      apply List.map_congr_left
      intro j hj
      simp [_a,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
private def _br
  (D:Nat) (prs:List (Nat × Nat × Nat)) (hist:List _bC)
  (a:Nat × Nat) (entry:Nat × Nat × Nat):Nat × Nat :=
 let (wA, pA) := a
 let (z, zBit, outZ) := entry
 if !Nat.beq (Nat.land D zBit) 0 && Nat.beq (Nat.land D outZ) 0 then
  let pd := Nat.xor D zBit
  let (wz, phz) := _bq pd hist
  let ew := _Z D z prs 0
  (wA+wz,pA+phz+wz * ew)
 else
  (wA,pA)
private theorem _gy (outL : List Nat) (n D : Nat) (weightedPairs : List (Nat × Nat × Nat)) (W_fn : Nat → Nat) (F_fn : Nat → Nat → Nat → Nat) (hist : List _bC) (_b5 : ∀ h ∈ hist, h.w = W_fn h.mask ∧ h.phi = _F weightedPairs F_fn h.mask) (hpred : ∀ z < n, D.testBit z = true → Nat.land D (_a outL z) = 0 → ∃ h ∈ hist, h.mask = Nat.xor D (Nat.shiftLeft 1 z)) : ∀ m ≤ n, (List.range m).foldl (fun a z => _br D (weightedPairs.map (fun p => (p.1, Nat.shiftLeft 1 p.2.1, p.2.2))) hist a (z, Nat.shiftLeft 1 z, _a outL z)) (0, 0) = (∑ z ∈ (Finset.range m).filter (fun z => D.testBit z = true ∧ Nat.land D (_a outL z) = 0), W_fn (Nat.xor D (Nat.shiftLeft 1 z)), ∑ z ∈ (Finset.range m).filter (fun z => D.testBit z = true ∧ Nat.land D (_a outL z) = 0), (_F weightedPairs F_fn (Nat.xor D (Nat.shiftLeft 1 z)) + W_fn (Nat.xor D (Nat.shiftLeft 1 z)) * (weightedPairs.map (fun p => if z = p.1 ∧ D.testBit p.2.1 = false then p.2.2 else 0)).sum)) := by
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
      · by_cases ho:Nat.land D (_a outL m)=0
        · have hb : Nat.land D (Nat.shiftLeft 1 m) ≠ 0 := by
            intro _dM
            have hf:=(OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z7 D m).mp _dM
            simp [ht] at hf
          have hb' : Nat.beq (Nat.land D (Nat.shiftLeft 1 m)) 0=false :=
            OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z16 _ _ hb
          have ho' : Nat.beq (Nat.land D (_a outL m)) 0=true :=
            (OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z15 _ _).mpr ho
          have _fM :
              (!Nat.beq (Nat.land D (Nat.shiftLeft 1 m)) 0 &&
                Nat.beq (Nat.land D (_a outL m)) 0) = true := by
            simp only [hb',ho',Bool.not_false,Bool.true_and]
          have hc:D.testBit m=true∧Nat.land D (_a outL m)=0 :=
            ⟨ht,ho⟩
          have hl:=_fL weightedPairs W_fn F_fn hist
            (Nat.xor D (Nat.shiftLeft 1 m)) _b5 (hpred m hmn ht ho)
          simp only [_br]
          rw [if_pos _fM,hl,_eP]
          simp only [Nat.zero_add,Nat.add_assoc,if_pos hc]
        · have ho' : Nat.beq (Nat.land D (_a outL m)) 0=false :=
            OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z16 _ _ ho
          have _fM :
              (!Nat.beq (Nat.land D (Nat.shiftLeft 1 m)) 0 &&
                Nat.beq (Nat.land D (_a outL m)) 0) = false := by
            simp only [ho',Bool.and_false]
          have hn :
              ¬ (!Nat.beq (Nat.land D (Nat.shiftLeft 1 m)) 0 &&
                Nat.beq (Nat.land D (_a outL m)) 0) = true := by
            rw [_fM]
            decide
          have hc:¬ (D.testBit m=true∧Nat.land D (_a outL m)=0) :=
            fun h => ho h.2
          simp only [_br]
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
        have _fM :
            (!Nat.beq (Nat.land D (Nat.shiftLeft 1 m)) 0 &&
              Nat.beq (Nat.land D (_a outL m)) 0) = false := by
          simp only [hb',Bool.not_true,Bool.false_and]
        have hn :
            ¬ (!Nat.beq (Nat.land D (Nat.shiftLeft 1 m)) 0 &&
              Nat.beq (Nat.land D (_a outL m)) 0) = true := by
          rw [_fM]
          decide
        have hc:¬ (D.testBit m=true∧Nat.land D (_a outL m)=0) :=
          fun h => ht h.1
        simp only [_br]
        rw [if_neg hn]
        simp only [if_neg hc,Nat.add_zero]
private theorem _gZ (weightedPairs : List (Nat × Nat × Nat)) (F_fn : Nat → Nat → Nat → Nat) (D z pd w : Nat) : _F weightedPairs F_fn pd + w * (weightedPairs.map (fun p => if z = p.1 ∧ D.testBit p.2.1 = false then p.2.2 else 0)).sum = (weightedPairs.map (fun p => p.2.2 * (F_fn p.1 p.2.1 pd + if z = p.1 ∧ D.testBit p.2.1 = false then w else 0))).sum := by
  induction weightedPairs with
  | nil =>
      simp [_F]
  | cons p ps ih =>
      rcases p with ⟨x,y,a⟩
      simp only [_F,List.map_cons,List.sum_cons,Prod.fst,Prod.snd] at *
      by_cases hc:z=x∧D.testBit y=false
      · simp [hc,Nat.mul_add,Nat.add_mul,Nat.mul_comm] at *
        omega
      · simp [hc,Nat.mul_add,Nat.add_mul,Nat.mul_comm] at *
        omega
private theorem _eQ (outL dlist : List Nat) (n D : Nat) (weightedPairs : List (Nat × Nat × Nat)) (W_fn : Nat → Nat) (F_fn : Nat → Nat → Nat → Nat) (hD : D ∈ dlist) (hFD : ∀ p ∈ weightedPairs, ∀ D ∈ dlist, F_fn p.1 p.2.1 D = ∑ z ∈ (Finset.range n).filter (fun z => D.testBit z = true ∧ Nat.land D (_a outL z) = 0), (F_fn p.1 p.2.1 (Nat.xor D (Nat.shiftLeft 1 z)) + if z = p.1 ∧ D.testBit p.2.1 = false then W_fn (Nat.xor D (Nat.shiftLeft 1 z)) else 0)) : _F weightedPairs F_fn D = ∑ z ∈ (Finset.range n).filter (fun z => D.testBit z = true ∧ Nat.land D (_a outL z) = 0), (_F weightedPairs F_fn (Nat.xor D (Nat.shiftLeft 1 z)) + W_fn (Nat.xor D (Nat.shiftLeft 1 z)) * (weightedPairs.map (fun p => if z = p.1 ∧ D.testBit p.2.1 = false then p.2.2 else 0)).sum) := by
  let s := (Finset.range n).filter
    (fun z => D.testBit z=true∧Nat.land D (_a outL z)=0)
  let f := fun p : Nat × Nat × Nat => fun z : Nat =>
    F_fn p.1 p.2.1 (Nat.xor D (Nat.shiftLeft 1 z)) +
      if z=p.1∧D.testBit p.2.1=false then
        W_fn (Nat.xor D (Nat.shiftLeft 1 z)) else 0
  change _F weightedPairs F_fn D =
    ∑ z ∈ s,(_F weightedPairs F_fn (Nat.xor D (Nat.shiftLeft 1 z)) +
      W_fn (Nat.xor D (Nat.shiftLeft 1 z)) *
        (weightedPairs.map
          (fun p => if z=p.1∧D.testBit p.2.1=false
            then p.2.2 else 0)).sum)
  calc
    _F weightedPairs F_fn D =
        (weightedPairs.map (fun p => p.2.2 * ∑ z ∈ s, f p z)).sum := by
      unfold _F
      apply congrArg List.sum
      apply List.map_congr_left
      intro p hp
      rw [hFD p hp D hD]
    _ = ∑ z ∈ s, (weightedPairs.map (fun p => p.2.2 * f p z)).sum := by
      have hx:=OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z4 s (fun _ => 1) weightedPairs
        (fun p z => p.2.2 * f p z)
      simpa only [one_mul,Finset.mul_sum] using hx.symm
    _ = ∑ z ∈ s,
        (_F weightedPairs F_fn (Nat.xor D (Nat.shiftLeft 1 z)) +
          W_fn (Nat.xor D (Nat.shiftLeft 1 z)) *
            (weightedPairs.map
              (fun p => if z=p.1∧D.testBit p.2.1=false
                then p.2.2 else 0)).sum) := by
      apply Finset.sum_congr rfl
      intro z hz
      exact (_gZ weightedPairs F_fn D z
        (Nat.xor D (Nat.shiftLeft 1 z))
        (W_fn (Nat.xor D (Nat.shiftLeft 1 z)))).symm
theorem _fN
    (outL dlist:List Nat) (n:Nat)
    (weightedPairs:List (Nat × Nat × Nat))
    (W_fn:Nat → Nat) (F_fn:Nat → Nat → Nat → Nat)
    (hout_len:outL.length=n)
    (hd_sorted:dlist.Pairwise (· < ·))
    (hd_pos:∀ D ∈ dlist,0 < D)
    (hd_pred:∀ D ∈ dlist, ∀ z < n,
      D.testBit z=true → Nat.land D (_a outL z)=0 →
      Nat.xor D (Nat.shiftLeft 1 z)=0∨Nat.xor D (Nat.shiftLeft 1 z) ∈ dlist)
    (hW0:W_fn 0=1)
    (hWD:∀ D ∈ dlist,
      W_fn D = ∑ z ∈ (Finset.range n).filter
        (fun z => D.testBit z=true∧Nat.land D (_a outL z)=0),
        W_fn (Nat.xor D (Nat.shiftLeft 1 z)))
    (hF0:∀ p ∈ weightedPairs,F_fn p.1 p.2.1 0=0)
    (hFD:∀ p ∈ weightedPairs, ∀ D ∈ dlist,
      F_fn p.1 p.2.1 D = ∑ z ∈ (Finset.range n).filter
        (fun z => D.testBit z=true∧Nat.land D (_a outL z)=0),
        (F_fn p.1 p.2.1 (Nat.xor D (Nat.shiftLeft 1 z)) +
          if z=p.1∧D.testBit p.2.1=false then
            W_fn (Nat.xor D (Nat.shiftLeft 1 z))
          else 0)) :
    let prs := weightedPairs.map (fun p => (p.1, Nat.shiftLeft 1 p.2.1, p.2.2))
    let hist := _aK (_D 0 outL) prs dlist
      [{ mask:=0,w:=1,phi:=0 }]
    ∀ M ∈ (0 :: dlist), ∃ h ∈ hist,
      h.mask=M ∧
      h.w=W_fn M ∧
      h.phi = (weightedPairs.map (fun p => p.2.2 * F_fn p.1 p.2.1 M)).sum := by
  let prs := weightedPairs.map (fun p => (p.1, Nat.shiftLeft 1 p.2.1, p.2.2))
  have hphi0 : _F weightedPairs F_fn 0 = 0 := by
    unfold _F
    have hm:weightedPairs.map (fun p => p.2.2 * F_fn p.1 p.2.1 0) =
        weightedPairs.map (fun _ => 0) := by
      apply List.map_congr_left
      intro p hp
      simp [hF0 p hp]
    rw [hm]
    simp
  have houts:_D 0 outL =
      (List.range n).map
        (fun z => (z, Nat.shiftLeft 1 z, _a outL z)) := by
    simpa [hout_len] using _hF 0 outL
  have go:∀ todo done hist,
      dlist=done ++ todo →
      (∀ h ∈ hist,
        h.w=W_fn h.mask∧h.phi=_F weightedPairs F_fn h.mask) →
      (∀ M,M=0∨M ∈ done → ∃ h ∈ hist,h.mask=M) →
      ∀ M,M=0∨M ∈ dlist →
        ∃ h ∈ _aK (_D 0 outL) prs todo hist,
          h.mask=M∧h.w=W_fn M ∧
            h.phi = _F weightedPairs F_fn M := by
    intro todo
    induction todo with
    | nil =>
        intro done hist _ik _b5 _dQ M hM
        have hdone : M = 0 ∨ M ∈ done := by
          simpa [_ik] using hM
        obtain ⟨h,hh,_cm⟩:=_dQ M hdone
        have hv:=_b5 h hh
        exact ⟨h, by simpa [_aK] using hh, _cm,
          by simpa [_cm] using hv.1,
          by simpa [_cm] using hv.2⟩
    | cons D rest ih =>
        intro done hist _ik _b5 _dQ M hM
        have hD : D ∈ dlist := by
          rw [_ik]
          simp
        have _fO : ∀ x ∈ rest, D < x := by
          have hs : (D :: rest).Pairwise (· < ·) := by
            have hs' := hd_sorted
            rw [_ik] at hs'
            exact (List.pairwise_append.mp hs').2.1
          exact (List.pairwise_cons.mp hs).1
        have hpred' : ∀ z < n,D.testBit z=true →
            Nat.land D (_a outL z)=0 →
            ∃ h ∈ hist, h.mask = Nat.xor D (Nat.shiftLeft 1 z) := by
          intro z hz ht ho
          let pd := Nat.xor D (Nat.shiftLeft 1 z)
          have hlt:pd < D:=OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z8 D z ht
          have hp:pd=0∨pd ∈ dlist:=hd_pred D hD z hz ht ho
          have hpdone : pd = 0 ∨ pd ∈ done := by
            rcases hp with hp | hp
            · exact Or.inl hp
            · rw [_ik] at hp
              simp only [List.mem_append,List.mem_cons] at hp
              rcases hp with hp | hp | hp
              · exact Or.inr hp
              · omega
              · have:=_fO pd hp
                omega
          exact _dQ pd hpdone
        have hfold :
            (_D 0 outL).foldl (_br D prs hist) (0,0) =
              (W_fn D, _F weightedPairs F_fn D) := by
          rw [houts,List.foldl_map]
          have hf:=_gy outL n D weightedPairs W_fn F_fn hist
            _b5 hpred' n (le_refl n)
          rw [hf]
          rw [← hWD D hD, ← _eQ outL dlist n D
            weightedPairs W_fn F_fn hD hFD]
        let newHist : List _bC :=
          { mask:=D,w:=W_fn D,phi:=_F weightedPairs F_fn D } :: hist
        have _hA:∀ h ∈ newHist,
            h.w = W_fn h.mask ∧ h.phi = _F weightedPairs F_fn h.mask := by
          intro h hh
          simp only [newHist,List.mem_cons] at hh
          rcases hh with rfl | hh
          · simp
          · exact _b5 h hh
        have hcover' : ∀ X,X=0∨X ∈ done ++ [D] →
            ∃ h ∈ newHist, h.mask = X := by
          intro X hX
          rcases hX with hX | hX
          · obtain ⟨h,hh,hm⟩:=_dQ X (Or.inl hX)
            exact ⟨h, by simp [newHist, hh], hm⟩
          · simp only [List.mem_append,List.mem_singleton] at hX
            rcases hX with hX | hX
            · obtain ⟨h,hh,hm⟩:=_dQ X (Or.inr hX)
              exact ⟨h, by simp [newHist, hh], hm⟩
            · subst X
              exact ⟨{ mask:=D,w:=W_fn D,phi:=_F weightedPairs F_fn D },
                by simp [newHist], rfl⟩
        have hsplit' : dlist = (done ++ [D]) ++ rest := by
          simpa [List.append_assoc] using _ik
        have hresult:=ih (done ++ [D]) newHist hsplit' _hA hcover' M hM
        have hrun :
            _aK (_D 0 outL) prs (D :: rest) hist =
              _aK (_D 0 outL) prs rest newHist := by
          simp only [_aK]
          change _aK (_D 0 outL) prs rest
            ({ mask:=D,
               w:=((_D 0 outL).foldl (_br D prs hist) (0,0)).1,
               phi:=((_D 0 outL).foldl (_br D prs hist) (0,0)).2 } :: hist) =
            _aK (_D 0 outL) prs rest newHist
          rw [hfold]
        rw [hrun]
        exact hresult
  have hinitial:∀ h ∈ ([{ mask:=0,w:=1,phi:=0 }]:List _bC),
      h.w = W_fn h.mask ∧ h.phi = _F weightedPairs F_fn h.mask := by
    intro h hh
    simp only [List.mem_singleton] at hh
    subst h
    simp [hW0,hphi0]
  have _dQ:∀ M,M=0∨M ∈ ([]:List Nat) →
      ∃ h ∈ ([{ mask := 0, w := 1, phi := 0 }] : List _bC), h.mask = M := by
    intro M hM
    simp only [List.not_mem_nil,or_false] at hM
    subst M
    exact ⟨{ mask := 0, w := 1, phi := 0 }, by simp, rfl⟩
  dsimp only
  intro M hM
  have hM' : M = 0 ∨ M ∈ dlist := by
    simpa only [List.mem_cons] using hM
  have result:=go dlist [] [{ mask:=0,w:=1,phi:=0 }]
    (by simp) hinitial _dQ M hM'
  simpa [prs,_F] using result
def _ei:=_p.1.1.2.2.2.2.2
theorem _eR
  (leafKind rB s0 s1 s2:Nat) (below outL incL trs:List Nat)
  (perm_true:List Nat)
  (hm0:(Nat.beq leafKind 3 || Nat.beq leafKind 4 || Nat.beq leafKind 5)=true →
   _dX leafKind (_a incL 0) (_a incL 1)=true)
  (hvg1 :
   let n := below.length
   let _f := _P rB s0 s1 s2
   let full := (Nat.shiftLeft 1 n) - 1
   let _s := (_l n 0).map fun i => Nat.xor (_a below i) (Nat.shiftLeft 1 i)
   ((_l _f 0).any fun x =>
    (_l (_f - (x+1)) (x+1)).any fun y =>
     Nat.beq (_a _s x) (_a _s y) &&
     _E below (Nat.land (_a outL x) (Nat.xor full (_a outL y))) &&
     _E below (Nat.land (_a outL y) (Nat.xor full (_a outL x))))=false)
  (hvg2 :
   let n := below.length
   let full := (Nat.shiftLeft 1 n) - 1
   let _s := (_l n 0).map fun i => Nat.xor (_a below i) (Nat.shiftLeft 1 i)
   ((_l n 0).any fun x =>
    Nat.beq (_a incL x) 6 &&
    (_l (n - (x+1)) (x+1)).any fun y =>
     Nat.beq (_a incL y) 6 &&
     Nat.beq (_a outL x) (_a outL y) &&
     _E below (Nat.land (_a _s x) (Nat.xor full (_a _s y))) &&
     _E below (Nat.land (_a _s y) (Nat.xor full (_a _s x))))=false)
  (hind :
   let n := below.length
   let _f := _P rB s0 s1 s2
   let _o := (Nat.shiftLeft 1 _f) - 1
   let _s := (_l n 0).map fun i => Nat.xor (_a below i) (Nat.shiftLeft 1 i)
   ((_l _o 1).any fun sm =>
    Nat.ble (_x sm+1) n &&
    (_l n 0).all fun w =>
     if Nat.beq (Nat.land (Nat.shiftRight sm w) 1) 1 then true
     else Nat.beq (Nat.land (_a _s w) sm) sm)=false)
  (htr :
   let n := below.length
   let _f := _P rB s0 s1 s2
   let _o := (Nat.shiftLeft 1 _f) - 1
   let _h0 := _l n 0
   let _jS := _l _f 0
   let _s := _h0.map fun i => Nat.xor (_a below i) (Nat.shiftLeft 1 i)
   (trs.any fun t =>
    if !Nat.beq (Nat.land t _o) t then false
    else
     let tEls := _jS.filter fun i => Nat.beq (Nat.land (Nat.shiftRight t i) 1) 1
     let hasLt := _h0.any fun k =>
      Nat.beq (Nat.land (Nat.shiftRight t k) 1) 0 &&
      (tEls.any fun c =>
       Nat.beq (Nat.land (Nat.shiftRight (_a _s c) k) 1) 1 ||
       Nat.beq (Nat.land (Nat.shiftRight (_a outL c) k) 1) 1) &&
      (tEls.any fun a =>
       Nat.beq (Nat.land (Nat.shiftRight (_a _s a) k) 1) 0 &&
       Nat.beq (Nat.land (Nat.shiftRight (_a outL a) k) 1) 0 &&
       (tEls.any fun b => !Nat.beq b a && Nat.beq (Nat.land (Nat.shiftRight (_a _s b) k) 1) 0))
     let hasGt := _h0.any fun k =>
      Nat.beq (Nat.land (Nat.shiftRight t k) 1) 0 &&
      (tEls.any fun c =>
       Nat.beq (Nat.land (Nat.shiftRight (_a _s c) k) 1) 1 ||
       Nat.beq (Nat.land (Nat.shiftRight (_a outL c) k) 1) 1) &&
      (tEls.any fun a =>
       Nat.beq (Nat.land (Nat.shiftRight (_a _s a) k) 1) 0 &&
       Nat.beq (Nat.land (Nat.shiftRight (_a outL a) k) 1) 0 &&
       (tEls.any fun b => !Nat.beq b a && Nat.beq (Nat.land (Nat.shiftRight (_a outL b) k) 1) 0))
     !(hasLt && hasGt))=false)
  (htopo :
   let _f := _P rB s0 s1 s2
   perm_true ∈ _aT _f _f (_ay rB s0 s1 s2 _f below) 0)
  (hdef :
   let n := below.length
   let full := (Nat.shiftLeft 1 n) - 1
   let _s := (_l n 0).map fun i => Nat.xor (_a below i) (Nat.shiftLeft 1 i)
   _aU full below _s outL perm_true=true) :
  ∃ gps,
   _ao leafKind rB s0 s1 s2 below outL incL trs=some gps ∧
   perm_true ∈ gps := by
 have hm :
   ((Nat.beq leafKind 3 || Nat.beq leafKind 4 || Nat.beq leafKind 5) &&
    !_dX leafKind (_a incL 0) (_a incL 1)) = false := by
  cases h:(Nat.beq leafKind 3 || Nat.beq leafKind 4 || Nat.beq leafKind 5) with
  | false => simp [h]
  | true => simp [h,hm0 h]
 let _f := _P rB s0 s1 s2
 let full := (Nat.shiftLeft 1 below.length) - 1
 let _s := (_l below.length 0).map fun i =>
  Nat.xor (_a below i) (Nat.shiftLeft 1 i)
 let gps := (_aT _f _f (_ay rB s0 s1 s2 _f below) 0).filter
  (_aU full below _s outL)
 have _bh : perm_true ∈ gps := by
  exact List.mem_filter.mpr ⟨htopo,hdef⟩
 have hne : gps.isEmpty = false := by
  cases he:gps with
  | nil => simp [he] at _bh
  | cons a as => rfl
 dsimp only [_P] at hvg1 hind htr
 refine ⟨gps, ?_,_bh⟩
 simp only [_ao,hm,hvg1,hvg2,hind,htr,
  Bool.false_eq_true, ↓reduceIte]
 change (if gps.isEmpty then none else some gps)=some gps
 rw [hne]
 rfl
theorem _bT (outL dlist : List Nat) (n _o x y mode : Nat) (W_fn : Nat → Nat) (F_fn : Nat → Nat → Nat → Nat) (hout_len : outL.length = n) (hd_sorted : dlist.Pairwise (· < ·)) (hd_pos : ∀ D ∈ dlist, 0 < D) (hd_pred : ∀ D ∈ dlist, ∀ z < n, D.testBit z = true → Nat.land D (_a outL z) = 0 → Nat.xor D (Nat.shiftLeft 1 z) = 0 ∨ Nat.xor D (Nat.shiftLeft 1 z) ∈ dlist) (hW0 : W_fn 0 = 1) (hWD : ∀ D ∈ dlist, W_fn D = ∑ z ∈ (Finset.range n).filter (fun z => D.testBit z = true ∧ Nat.land D (_a outL z) = 0), W_fn (Nat.xor D (Nat.shiftLeft 1 z))) (hF0 : F_fn x y 0 = 0) (hFD : ∀ D ∈ dlist, F_fn x y D = ∑ z ∈ (Finset.range n).filter (fun z => D.testBit z = true ∧ Nat.land D (_a outL z) = 0), (F_fn x y (Nat.xor D (Nat.shiftLeft 1 z)) + if z = x ∧ D.testBit y = false then W_fn (Nat.xor D (Nat.shiftLeft 1 z)) else 0)) (hcheck : _q _o (_D 0 outL) dlist x y mode = true) (M : Nat) (hM : M ∈ 0 :: dlist) (hbr : Nat.land M _o = _o) : (mode = 0 → 3 * F_fn x y M ≤ 2 * W_fn M) ∧ (mode = 1 → W_fn M ≤ 3 * F_fn x y M) ∧ (mode = 2 → W_fn M ≤ 3 * F_fn x y M ∧ 3 * F_fn x y M ≤ 2 * W_fn M) := by
  have hf0 : ∀ p ∈ [(x, y, 3)], F_fn p.1 p.2.1 0 = 0 := by
    intro p hp
    simp only [List.mem_singleton] at hp
    subst p
    exact hF0
  have hfD:∀ p ∈ [(x,y,3)], ∀ D ∈ dlist,
      F_fn p.1 p.2.1 D = ∑ z ∈ (Finset.range n).filter
        (fun z => D.testBit z=true∧Nat.land D (_a outL z)=0),
        (F_fn p.1 p.2.1 (Nat.xor D (Nat.shiftLeft 1 z)) +
          if z=p.1∧D.testBit p.2.1=false then
            W_fn (Nat.xor D (Nat.shiftLeft 1 z))
          else 0) := by
    intro p hp
    simp only [List.mem_singleton] at hp
    subst p
    exact hFD
  have _je :=
    _fN outL dlist n [(x,y,3)] W_fn F_fn
      hout_len hd_sorted hd_pos hd_pred hW0 hWD hf0 hfD
  dsimp only at _je
  obtain ⟨h,_bh,_cm,hw,hphi⟩:=_je M hM
  have hmem' : h ∈ _aK (_D 0 outL)
      [(x, Nat.shiftLeft 1 y, 3)] dlist [{ mask := 0, w := 1, phi := 0 }] := by
    simpa using _bh
  have hphi' : h.phi = 3 * F_fn x y M := by
    simpa using hphi
  have hmask' : Nat.land h.mask _o = _o := by
    simpa [_cm] using hbr
  have _jD : Nat.beq (Nat.land h.mask _o) _o = true := by
    rw [hmask']
    exact Nat.beq_refl _o
  have hall:=hcheck
  simp only [_q,List.all_eq_true] at hall
  have hv:=hall h hmem'
  simp only [_jD,Bool.not_true,Bool.false_eq_true,if_false] at hv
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
theorem _bN (outL dlist : List Nat) (n _o x y : Nat) (W_fn : Nat → Nat) (F_fn : Nat → Nat → Nat → Nat) (E : Nat) (C1 : Nat → Nat → Nat) (_aZ : Finset Nat) (α_w : Nat → Nat) (hout_len : outL.length = n) (hd_sorted : dlist.Pairwise (· < ·)) (hd_pos : ∀ D ∈ dlist, 0 < D) (hd_pred : ∀ D ∈ dlist, ∀ z < n, D.testBit z = true → Nat.land D (_a outL z) = 0 → Nat.xor D (Nat.shiftLeft 1 z) = 0 ∨ Nat.xor D (Nat.shiftLeft 1 z) ∈ dlist) (hW0 : W_fn 0 = 1) (hWD : ∀ D ∈ dlist, W_fn D = ∑ z ∈ (Finset.range n).filter (fun z => D.testBit z = true ∧ Nat.land D (_a outL z) = 0), W_fn (Nat.xor D (Nat.shiftLeft 1 z))) (hF0 : F_fn x y 0 = 0) (hFD : ∀ D ∈ dlist, F_fn x y D = ∑ z ∈ (Finset.range n).filter (fun z => D.testBit z = true ∧ Nat.land D (_a outL z) = 0), (F_fn x y (Nat.xor D (Nat.shiftLeft 1 z)) + if z = x ∧ D.testBit y = false then W_fn (Nat.xor D (Nat.shiftLeft 1 z)) else 0)) (hE_pos : 0 < E) (hBCols : ∀ M ∈ _aZ, M ∈ 0 :: dlist ∧ Nat.land M _o = _o) (hE_eq : E = ∑ M ∈ _aZ, α_w M * W_fn M) (hC : C1 x y = ∑ M ∈ _aZ, α_w M * F_fn x y M) (hCsum : C1 x y + C1 y x = E) (hbad : 2 * E < 3 * C1 x y ∨ 2 * E < 3 * C1 y x) : (_q _o (_D 0 outL) dlist x y 0 = true → 2 * E < 3 * C1 y x) ∧ (_q _o (_D 0 outL) dlist x y 1 = true → 2 * E < 3 * C1 x y) ∧ (_q _o (_D 0 outL) dlist x y 2 = true → False) := by
  have hu (mode:Nat)
      (hc:_q _o (_D 0 outL) dlist x y mode=true)
      (hm : mode = 0 ∨ mode = 2) : 3 * C1 x y ≤ 2 * E := by
    refine _i5 _aZ α_w W_fn
      (fun (p:Nat × Nat) M => F_fn p.1 p.2 M)
      E (fun (p:Nat × Nat) => C1 p.1 p.2)
      hE_pos hE_eq (x,y) hC ?_
    intro M hM
    have hb:=hBCols M hM
    have hc' := _bT outL dlist n _o x y mode
      W_fn F_fn hout_len hd_sorted hd_pos hd_pred hW0 hWD hF0 hFD hc M hb.1 hb.2
    rcases hm with hm | hm
    · exact hc'.1 hm
    · exact (hc'.2.2 hm).2
  have hl (mode:Nat)
      (hc:_q _o (_D 0 outL) dlist x y mode=true)
      (hm : mode = 1 ∨ mode = 2) : E ≤ 3 * C1 x y := by
    refine _i4 _aZ α_w W_fn
      (fun (p:Nat × Nat) M => F_fn p.1 p.2 M)
      E (fun (p:Nat × Nat) => C1 p.1 p.2)
      hE_pos hE_eq (x,y) hC ?_
    intro M hM
    have hb:=hBCols M hM
    have hc' := _bT outL dlist n _o x y mode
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
private theorem _fc (u v : Nat) (ps : List (Nat × Nat)) : _cv u v ps = true ↔ (u, v) ∈ ps := by
 induction ps with
 | nil => simp [_cv]
 | cons p rest ih =>
   rcases p with ⟨a,b⟩
   unfold _cv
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
private theorem _d1 (_f : Nat) (below outL dlist : List Nat) (W_fn : Nat → Nat) (F_fn : Nat → Nat → Nat → Nat) (E : Nat) (C1 : Nat → Nat → Nat) (_aZ : Finset Nat) (α_w : Nat → Nat) (hout_len : outL.length = below.length) (hd_sorted : dlist.Pairwise (· < ·)) (hd_pos : ∀ D ∈ dlist, 0 < D) (hd_pred : ∀ D ∈ dlist, ∀ z < below.length, D.testBit z = true → Nat.land D (_a outL z) = 0 → Nat.xor D (Nat.shiftLeft 1 z) = 0 ∨ Nat.xor D (Nat.shiftLeft 1 z) ∈ dlist) (hW0 : W_fn 0 = 1) (hWD : ∀ D ∈ dlist, W_fn D = ∑ z ∈ (Finset.range below.length).filter (fun z => D.testBit z = true ∧ Nat.land D (_a outL z) = 0), W_fn (Nat.xor D (Nat.shiftLeft 1 z))) (hF0 : ∀ u < below.length, ∀ v < below.length, u ≠ v → F_fn u v 0 = 0) (hFD : ∀ u < below.length, ∀ v < below.length, u ≠ v → ∀ D ∈ dlist, F_fn u v D = ∑ z ∈ (Finset.range below.length).filter (fun z => D.testBit z = true ∧ Nat.land D (_a outL z) = 0), (F_fn u v (Nat.xor D (Nat.shiftLeft 1 z)) + if z = u ∧ D.testBit v = false then W_fn (Nat.xor D (Nat.shiftLeft 1 z)) else 0)) (hE_pos : 0 < E) (hBCols : ∀ M ∈ _aZ, M ∈ (0 :: dlist) ∧ Nat.land M ((Nat.shiftLeft 1 _f) - 1) = (Nat.shiftLeft 1 _f) - 1) (hE_eq : E = ∑ M ∈ _aZ, α_w M * W_fn M) (hC1_eq : ∀ u < below.length, ∀ v < below.length, u ≠ v → (u < _f ∨ v < _f) → C1 u v = ∑ M ∈ _aZ, α_w M * F_fn u v M) (hC1_sum : ∀ u < below.length, ∀ v < below.length, u ≠ v → C1 u v + C1 v u = E) (hno_bal : ∀ x < _f, ∀ y, _f ≤ y → y < below.length → (_a below y).testBit x = false → (_a below x).testBit y = false → 2 * E < 3 * C1 x y ∨ 2 * E < 3 * C1 y x) (ws : List Nat) (_M : List (Nat × Nat)) (hvf : _W _f below.length ((Nat.shiftLeft 1 _f) - 1) below (_D 0 outL) dlist ws = some _M) : ∀ p ∈ _M, p.1 < below.length ∧ p.2 < below.length ∧ p.1 ≠ p.2 ∧ (p.1 < _f ∨ p.2 < _f) ∧ 2 * E < 3 * C1 p.1 p.2 := by
  induction ws generalizing _M with
  | nil =>
      simp only [_W,Option.some.injEq] at hvf
      subst hvf
      intro p hp
      cases hp
  | cons w ws ih =>
      unfold _W at hvf
      dsimp only at hvf
      let x := Nat.land w 15
      let y := Nat.land (Nat.shiftRight w 4) 15
      let dir := Nat.land (Nat.shiftRight w 8) 15
      cases hg1:(Nat.ble (x+1) _f && Nat.ble _f y && Nat.ble (y+1) below.length)
      · rw [hg1] at hvf
        simp at hvf
      · rw [hg1] at hvf
        simp only [Bool.not_true,Bool.false_eq_true, ↓reduceIte] at hvf
        cases hg2:(Nat.beq (Nat.land (Nat.shiftRight (_a below y) x) 1) 1 ||
                     Nat.beq (Nat.land (Nat.shiftRight (_a below x) y) 1) 1)
        · rw [hg2] at hvf
          simp only [Bool.false_eq_true, ↓reduceIte] at hvf
          cases hg3:(Nat.beq dir 0 || Nat.beq dir 1)
          · rw [hg3] at hvf
            simp at hvf
          · rw [hg3] at hvf
            simp only [Bool.not_true,Bool.false_eq_true, ↓reduceIte] at hvf
            cases hg4:_q ((Nat.shiftLeft 1 _f) - 1) (_D 0 outL) dlist x y dir
            · rw [hg4] at hvf
              simp at hvf
            · rw [hg4] at hvf
              simp only [Bool.not_true,Bool.false_eq_true, ↓reduceIte] at hvf
              cases hrec:_W _f below.length ((Nat.shiftLeft 1 _f) - 1)
                             below (_D 0 outL) dlist ws
              · rw [hrec] at hvf
                cases hvf
              · rename_i rest
                rw [hrec] at hvf
                simp only [Option.some.injEq] at hvf
                subst hvf
                simp only [Bool.and_eq_true,Nat.ble_eq] at hg1
                have hxb : x < _f := by omega
                have hylo:_f ≤ y:=hg1.1.2
                have hyn : y < below.length := by omega
                have hxn : x < below.length := by omega
                have hxy_ne : x ≠ y := by omega
                rw [Bool.or_eq_false_iff] at hg2
                have hyx_f : (_a below y).testBit x = false := by
                  cases hb:(_a below y).testBit x
                  · rfl
                  · have ht:=(OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z5 (_a below y) x).mpr hb
                    rw [hg2.1] at ht
                    cases ht
                have hxy_f : (_a below x).testBit y = false := by
                  cases hb:(_a below x).testBit y
                  · rfl
                  · have ht:=(OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z5 (_a below x) y).mpr hb
                    rw [hg2.2] at ht
                    cases ht
                have hsp:=_bN outL dlist below.length
                  ((Nat.shiftLeft 1 _f) - 1) x y W_fn F_fn E C1 _aZ α_w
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
                    have hg4' : _q ((Nat.shiftLeft 1 _f) - 1)
                        (_D 0 outL) dlist x y 0 = true := by
                      have htmp:=hg4
                      rw [hdir0] at htmp
                      exact htmp
                    change (if Nat.beq dir 1=true then (x,y) else (y,x)).1 < below.length ∧
                      (if Nat.beq dir 1=true then (x,y) else (y,x)).2 < below.length ∧
                      (if Nat.beq dir 1=true then (x,y) else (y,x)).1 ≠
                        (if Nat.beq dir 1=true then (x,y) else (y,x)).2 ∧
                      ((if Nat.beq dir 1=true then (x,y) else (y,x)).1 < _f ∨
                       (if Nat.beq dir 1=true then (x,y) else (y,x)).2 < _f) ∧
                      2 * E < 3 * C1 (if Nat.beq dir 1=true then (x,y) else (y,x)).1
                        (if Nat.beq dir 1=true then (x,y) else (y,x)).2
                    simp only [hd1f,Bool.false_eq_true, ↓reduceIte]
                    exact ⟨hyn,hxn,Ne.symm hxy_ne,Or.inr hxb,hsp.1 hg4'⟩
                  · have hdir1:dir=1:=Nat.eq_of_beq_eq_true hd1
                    have hg4' : _q ((Nat.shiftLeft 1 _f) - 1)
                        (_D 0 outL) dlist x y 1 = true := by
                      have htmp:=hg4
                      rw [hdir1] at htmp
                      exact htmp
                    change (if Nat.beq dir 1=true then (x,y) else (y,x)).1 < below.length ∧
                      (if Nat.beq dir 1=true then (x,y) else (y,x)).2 < below.length ∧
                      (if Nat.beq dir 1=true then (x,y) else (y,x)).1 ≠
                        (if Nat.beq dir 1=true then (x,y) else (y,x)).2 ∧
                      ((if Nat.beq dir 1=true then (x,y) else (y,x)).1 < _f ∨
                       (if Nat.beq dir 1=true then (x,y) else (y,x)).2 < _f) ∧
                      2 * E < 3 * C1 (if Nat.beq dir 1=true then (x,y) else (y,x)).1
                        (if Nat.beq dir 1=true then (x,y) else (y,x)).2
                    simp only [hd1, ↓reduceIte]
                    exact ⟨hxn,hyn,hxy_ne,Or.inl hxb,hsp.2.1 hg4'⟩
                · exact ih rest hrec p hp
        · rw [hg2] at hvf
          simp at hvf
private theorem _fd (_o : Nat) (below : List Nat) (outs : List (Nat × Nat × Nat)) (dlist : List Nat) (_M : List (Nat × Nat)) (pList : List (List Nat)) (perm : List Nat) (s : Nat) (_bh : perm ∈ pList) (_d2 : _az _o below outs dlist _M pList s = true) : ∃ _dZ sumW prs, _O perm below _M _dZ 0 [] = some (sumW, prs) ∧ ∀ h ∈ _aK outs prs dlist [{ mask := 0, w := 1, phi := 0 }], Nat.land h.mask _o = _o → h.phi ≤ 2 * sumW * h.w := by
  induction pList generalizing s with
  | nil => cases _bh
  | cons p _hZ ih =>
      unfold _az at _d2
      dsimp only at _d2
      let rp := (_aN (2 * Nat.land s 65535) (Nat.shiftRight s 16) []).1
      let s' := (_aN (2 * Nat.land s 65535) (Nat.shiftRight s 16) []).2
      cases hdec:_O p below _M rp 0 []
      · change (match _O p below _M rp 0 [] with
          | none => false
          | some (sumW,prs) => _)=true at _d2
        rw [hdec] at _d2
        cases _d2
      · rename_i res
        rcases res with ⟨sumW,prs⟩
        change (match _O p below _M rp 0 [] with
          | none => false
          | some (sumW,prs) => _)=true at _d2
        rw [hdec] at _d2
        dsimp only at _d2
        rw [Bool.and_eq_true] at _d2
        rcases List.mem_cons.mp _bh with rfl | hmem'
        · refine ⟨rp,sumW,prs,hdec, ?_⟩
          intro h hh hbr
          have hall:=List.all_eq_true.mp _d2.1 h hh
          have _jD : Nat.beq (Nat.land h.mask _o) _o = true := by
            rw [hbr]
            exact Nat.beq_refl _o
          simp only [_jD,Bool.not_true,Bool.false_eq_true, ↓reduceIte,Nat.ble_eq] at hall
          exact hall
        · exact ih s' hmem' _d2.2
private theorem _di (perm below : List Nat) (_M : List (Nat × Nat)) (fuel : Nat) (raw : List Nat) (certs0 : List ((Nat × Nat) × Nat)) (sumW : Nat) (prs : List (Nat × Nat × Nat)) (hfuel : raw.length ≤ fuel) (_b5 : ∀ pw ∈ certs0, (_v pw.1.1 pw.1.2 perm = true ∧ (_a below pw.1.2).testBit pw.1.1 = false) ∨ pw.1 ∈ _M) (hdec : _O perm below _M raw (certs0.map Prod.snd).sum (certs0.map (fun pw => (pw.1.1, Nat.shiftLeft 1 pw.1.2, 3 * pw.2))) = some (sumW, prs)) : ∃ _d0 : List ((Nat × Nat) × Nat), 0 < (_d0.map Prod.snd).sum ∧ sumW = (_d0.map Prod.snd).sum ∧ prs = _d0.map (fun pw => (pw.1.1, Nat.shiftLeft 1 pw.1.2, 3 * pw.2)) ∧ ∀ pw ∈ _d0, (_v pw.1.1 pw.1.2 perm = true ∧ (_a below pw.1.2).testBit pw.1.1 = false) ∨ pw.1 ∈ _M := by
  induction fuel generalizing raw certs0 with
  | zero =>
      cases raw with
      | nil =>
          unfold _O at hdec
          cases _dq:Nat.ble 1 (certs0.map Prod.snd).sum
          · rw [_dq] at hdec
            cases hdec
          · rw [_dq] at hdec
            simp only [↓reduceIte,Option.some.injEq,Prod.mk.injEq] at hdec
            have h1:1≤(certs0.map Prod.snd).sum:=Nat.ble_eq.mp _dq
            exact ⟨certs0, by omega, hdec.1.symm, hdec.2.symm, _b5⟩
      | cons _ _ =>
          simp at hfuel
  | succ fuel ih =>
      cases raw with
      | nil =>
          unfold _O at hdec
          cases _dq:Nat.ble 1 (certs0.map Prod.snd).sum
          · rw [_dq] at hdec
            cases hdec
          · rw [_dq] at hdec
            simp only [↓reduceIte,Option.some.injEq,Prod.mk.injEq] at hdec
            have h1:1≤(certs0.map Prod.snd).sum:=Nat.ble_eq.mp _dq
            exact ⟨certs0, by omega, hdec.1.symm, hdec.2.symm, _b5⟩
      | cons _gU r1 =>
          cases r1 with
          | nil =>
              simp [_O] at hdec
          | cons w rest =>
              unfold _O at hdec
              dsimp only at hdec
              let u := Nat.land _gU 15
              let v := Nat.land (Nat.shiftRight _gU 4) 15
              let _cP := _v u v perm &&
                Nat.beq (Nat.land (Nat.shiftRight (_a below v) u) 1) 0
              cases hbad:(!(_cP || _cv u v _M) || Nat.beq w 0)
              · rw [hbad] at hdec
                simp only [Bool.false_eq_true, ↓reduceIte] at hdec
                rw [Bool.or_eq_false_iff] at hbad
                have hvalid_or : (_cP || _cv u v _M) = true := by
                  cases hv:(_cP || _cv u v _M)
                  · simp [hv] at hbad
                  · rfl
                have hpair_ok :
                    (_v u v perm=true∧(_a below v).testBit u=false) ∨
                    (u, v) ∈ _M := by
                  rw [Bool.or_eq_true] at hvalid_or
                  rcases hvalid_or with hvp | hmp
                  · rw [Bool.and_eq_true] at hvp
                    exact Or.inl ⟨hvp.1,(OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z6 (_a below v) u).mp hvp.2⟩
                  · exact Or.inr ((_fc u v _M).mp hmp)
                let certs1 : List ((Nat × Nat) × Nat) := ((u, v), w) :: certs0
                have hsum1 : (certs0.map Prod.snd).sum + w = (certs1.map Prod.snd).sum := by
                  simp [certs1,Nat.add_comm]
                have hacc1:(u,Nat.shiftLeft 1 v,3 * w) ::
                    certs0.map (fun pw => (pw.1.1,Nat.shiftLeft 1 pw.1.2,3 * pw.2)) =
                    certs1.map (fun pw => (pw.1.1,Nat.shiftLeft 1 pw.1.2,3 * pw.2)):=rfl
                rw [hsum1,hacc1] at hdec
                have hinv1:∀ pw ∈ certs1,
                    (_v pw.1.1 pw.1.2 perm=true∧(_a below pw.1.2).testBit pw.1.1=false) ∨
                    pw.1 ∈ _M := by
                  intro pw hpw
                  rcases List.mem_cons.mp hpw with rfl | hpw'
                  · exact hpair_ok
                  · exact _b5 pw hpw'
                have hfuel' : rest.length ≤ fuel := by
                  simp only [List.length_cons] at hfuel
                  omega
                exact ih rest certs1 hfuel' hinv1 hdec
              · rw [hbad] at hdec
                simp at hdec
theorem _d3
    (rB s0 s1 s2:Nat)
    (below outL incL pds tds:List Nat)
    (gps:List (List Nat)) (c:Nat)
    (W_fn:Nat → Nat) (F_fn:Nat → Nat → Nat → Nat)
    (E:Nat) (C1:Nat → Nat → Nat)
    (BCols_masks:Finset Nat) (α_w:Nat → Nat)
    (perm_true:List Nat)
    (hout_len:outL.length=below.length)
    (_d4:_P rB s0 s1 s2 ≤ below.length)
    (hd_pred:∀ D ∈ _ar below pds tds, ∀ z < below.length,
      D.testBit z=true → Nat.land D (_a outL z)=0 →
      Nat.xor D (Nat.shiftLeft 1 z)=0∨Nat.xor D (Nat.shiftLeft 1 z) ∈ _ar below pds tds)
    (hW0:W_fn 0=1)
    (hWD:∀ D ∈ _ar below pds tds,
      W_fn D = ∑ z ∈ (Finset.range below.length).filter
        (fun z => D.testBit z=true∧Nat.land D (_a outL z)=0),
        W_fn (Nat.xor D (Nat.shiftLeft 1 z)))
    (hF0:∀ u < below.length, ∀ v < below.length,u ≠ v → F_fn u v 0=0)
    (hFD:∀ u < below.length, ∀ v < below.length,u ≠ v →
      ∀ D ∈ _ar below pds tds,
      F_fn u v D = ∑ z ∈ (Finset.range below.length).filter
        (fun z => D.testBit z=true∧Nat.land D (_a outL z)=0),
        (F_fn u v (Nat.xor D (Nat.shiftLeft 1 z)) +
          if z=u∧D.testBit v=false then W_fn (Nat.xor D (Nat.shiftLeft 1 z)) else 0))
    (hE_pos:0 < E)
    (hBCols:∀ M ∈ BCols_masks,
      M ∈ (0 :: _ar below pds tds) ∧
      Nat.land M ((Nat.shiftLeft 1 (_P rB s0 s1 s2)) - 1) =
        (Nat.shiftLeft 1 (_P rB s0 s1 s2)) - 1)
    (hE_eq:E = ∑ M ∈ BCols_masks, α_w M * W_fn M)
    (hC1_eq:∀ u < below.length, ∀ v < below.length,u ≠ v →
      (u < _P rB s0 s1 s2∨v < _P rB s0 s1 s2) →
      C1 u v = ∑ M ∈ BCols_masks, α_w M * F_fn u v M)
    (hC1_sum:∀ u < below.length, ∀ v < below.length,u ≠ v → C1 u v+C1 v u=E)
    (hperm_mem:perm_true ∈ gps)
    (_jf:perm_true.Nodup)
    (hperm_lt:∀ z ∈ perm_true,z < _P rB s0 s1 s2)
    (hperm_heavy:∀ u v,_v u v perm_true=true →
      (_a below v).testBit u=false → 2 * E < 3 * C1 u v)
    (hno_bal:∀ x < _P rB s0 s1 s2, ∀ y,
      _P rB s0 s1 s2 ≤ y → y < below.length →
      (_a below y).testBit x=false → (_a below x).testBit y=false →
      2 * E < 3 * C1 x y∨2 * E < 3 * C1 y x)
    (htag2_defect:∀ u < below.length, ∀ v < below.length,
      ((u < _P rB s0 s1 s2∧_P rB s0 s1 s2 ≤ v) ∨
       (v < _P rB s0 s1 s2∧_P rB s0 s1 s2 ≤ u)) →
      (_a below v).testBit u=false → (_a below u).testBit v=false →
      2 * E < 3 * C1 u v →
      let full := (Nat.shiftLeft 1 below.length) - 1
      let _h1 := Nat.xor (_a below u) (Nat.shiftLeft 1 u)
      let _h2 := Nat.xor (_a below v) (Nat.shiftLeft 1 v)
      let dm := Nat.land _h2 (Nat.xor full _h1)
      let dp := Nat.land (_a outL u) (Nat.xor full (_a outL v))
      let slack := if v < _P rB s0 s1 s2 then 0 else 6 - _a incL v
      2 ≤ _x dm+_x dp+slack ∧
      ¬ (slack=0∧dm=0∧_E below dp=true)) :
    _aE rB s0 s1 s2 below outL incL pds tds gps c ≠ some true := by
  intro hcert
  have hnd:=_bI below pds tds
  have hd_sorted:(_ar below pds tds).Pairwise (· < ·):=hnd.1
  have hd_pos:∀ D ∈ _ar below pds tds,0 < D:=hnd.2.1
  unfold _aE at hcert
  cases hc0:Nat.beq c 0
  · rw [hc0] at hcert
    simp only [Bool.false_eq_true, ↓reduceIte] at hcert
    let _f := if Nat.beq rB 0 then s0 else if Nat.beq rB 1 then s0 + s1 else s0 + s1 + s2
    let _o := (Nat.shiftLeft 1 _f) - 1
    let dlist := match _ah (0 :: (below ++ pds ++ tds)) with
      | _ :: ds => ds
      | [] => []
    have _kk:_f=_P rB s0 s1 s2:=rfl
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
          let _gV := (_aN kF s2_st []).1
          let s' := (_aN kF s2_st []).2
          cases hvf:_W _f below.length _o below (_D 0 outL) dlist _gV
          · change (match _W _f below.length _o below (_D 0 outL) dlist _gV with
              | none => none
              | some _M => _)=some true at hcert
            rw [hvf] at hcert
            cases hcert
          · rename_i _M
            change (match _W _f below.length _o below (_D 0 outL) dlist _gV with
              | none => none
              | some _M => _)=some true at hcert
            rw [hvf] at hcert
            dsimp only at hcert
            cases hvpl:_az _o below (_D 0 outL) dlist _M gps s'
            · change (if _az _o below (_D 0 outL) dlist _M gps s' = true
                then some true else none)=some true at hcert
              rw [hvpl] at hcert
              simp at hcert
            · have hforced:=_d1 _f below outL dlist W_fn F_fn E C1
                BCols_masks α_w hout_len hd_sorted hd_pos hd_pred hW0 hWD hF0 hFD
                hE_pos hBCols hE_eq hC1_eq hC1_sum hno_bal _gV _M hvf
              obtain ⟨_dZ,sumW,prs,hdec,hdp_bound⟩ :=
                _fd _o below (_D 0 outL) dlist _M gps perm_true s'
                  hperm_mem hvpl
              obtain ⟨_d0,_dq,hsumW,hprs,hcerts_ok⟩ :=
                _di perm_true below _M _dZ.length _dZ []
                  sumW prs le_rfl (by intro pw hpw; cases hpw) hdec
              have hpw_props:∀ pw ∈ _d0,
                  pw.1.1 < below.length∧pw.1.2 < below.length∧pw.1.1 ≠ pw.1.2 ∧
                  (pw.1.1 < _f ∨ pw.1.2 < _f) ∧ 2 * E < 3 * C1 pw.1.1 pw.1.2 := by
                intro pw hpw
                rcases hcerts_ok pw hpw with ⟨happ,hnb⟩ | hfo
                · obtain ⟨hu_mem,hv_mem,huv_ne⟩:=_cQ pw.1.1 pw.1.2 perm_true _jf happ
                  have hub:pw.1.1 < _f:=hperm_lt pw.1.1 hu_mem
                  have hvb:pw.1.2 < _f:=hperm_lt pw.1.2 hv_mem
                  have hub_le:_f ≤ below.length:=_d4
                  exact ⟨by omega, by omega, huv_ne, Or.inl hub, hperm_heavy pw.1.1 pw.1.2 happ hnb⟩
                · exact hforced pw.1 hfo
              let weightedPairs := _d0.map (fun pw => (pw.1.1, pw.1.2, 3 * pw.2))
              have hwp0 : ∀ p ∈ weightedPairs, F_fn p.1 p.2.1 0 = 0 := by
                intro p hp
                obtain ⟨pw,hpw,rfl⟩:=List.mem_map.mp hp
                have hpr:=hpw_props pw hpw
                exact hF0 pw.1.1 hpr.1 pw.1.2 hpr.2.1 hpr.2.2.1
              have hwpD:∀ p ∈ weightedPairs, ∀ D ∈ dlist,
                  F_fn p.1 p.2.1 D = ∑ z ∈ (Finset.range below.length).filter
                    (fun z => D.testBit z=true∧Nat.land D (_a outL z)=0),
                    (F_fn p.1 p.2.1 (Nat.xor D (Nat.shiftLeft 1 z)) +
                      if z=p.1∧D.testBit p.2.1=false then
                        W_fn (Nat.xor D (Nat.shiftLeft 1 z))
                      else 0) := by
                intro p hp
                obtain ⟨pw,hpw,rfl⟩:=List.mem_map.mp hp
                have hpr:=hpw_props pw hpw
                exact hFD pw.1.1 hpr.1 pw.1.2 hpr.2.1 hpr.2.2.1
              have _je:=_fN outL dlist below.length weightedPairs W_fn F_fn
                hout_len hd_sorted hd_pos hd_pred hW0 hWD hwp0 hwpD
              dsimp only at _je
              have hprs_eq : weightedPairs.map (fun p => (p.1, Nat.shiftLeft 1 p.2.1, p.2.2)) = prs := by
                rw [hprs]
                simp [weightedPairs,List.map_map,Function.comp_def]
              have hcols:∀ M ∈ BCols_masks,
                  (_d0.map (fun pw => 3 * pw.2 * F_fn pw.1.1 pw.1.2 M)).sum ≤
                    2 * (_d0.map Prod.snd).sum * W_fn M := by
                intro M hM
                have hbM:=hBCols M hM
                obtain ⟨h,hh_mem,hh_mask,hh_w,hh_phi⟩:=_je M hbM.1
                rw [hprs_eq] at hh_mem
                have hbr_h : Nat.land h.mask _o = _o := by
                  rw [hh_mask]
                  exact hbM.2
                have hle:=hdp_bound h hh_mem hbr_h
                rw [hh_w,hh_phi,hsumW] at hle
                have hphi_map:(weightedPairs.map (fun p => p.2.2 * F_fn p.1 p.2.1 M)).sum =
                    (_d0.map (fun pw => 3 * pw.2 * F_fn pw.1.1 pw.1.2 M)).sum := by
                  simp [weightedPairs,List.map_map,Function.comp_def]
                rw [← hphi_map]
                exact hle
              exact _gX BCols_masks α_w W_fn
                (fun (p:Nat × Nat) M => F_fn p.1 p.2 M)
                E (fun (p:Nat × Nat) => C1 p.1 p.2)
                hE_pos hE_eq _d0 _dq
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
        cases hg1:(Nat.ble (x+1) _f && Nat.ble _f y && Nat.ble (y+1) below.length)
        · change (if (!(Nat.ble (x+1) _f && Nat.ble _f y && Nat.ble (y+1) below.length))=true
            then none else _)=some true at hcert
          rw [hg1] at hcert
          simp at hcert
        · change (if (!(Nat.ble (x+1) _f && Nat.ble _f y && Nat.ble (y+1) below.length))=true
            then none else _)=some true at hcert
          rw [hg1] at hcert
          simp only [Bool.not_true,Bool.false_eq_true, ↓reduceIte] at hcert
          cases hg2:(Nat.beq (Nat.land (Nat.shiftRight (_a below y) x) 1) 1 ||
                       Nat.beq (Nat.land (Nat.shiftRight (_a below x) y) 1) 1)
          · rw [hg2] at hcert
            simp only [Bool.false_eq_true, ↓reduceIte] at hcert
            cases hg3:(Nat.beq dir 0 || Nat.beq dir 1)
            · rw [hg3] at hcert
              simp at hcert
            · rw [hg3] at hcert
              simp only [Bool.not_true,Bool.false_eq_true, ↓reduceIte] at hcert
              cases hg4:_q _o (_D 0 outL) dlist x y dir
              · change (if (!_q _o (_D 0 outL) dlist x y dir)=true
                  then none else _)=some true at hcert
                rw [hg4] at hcert
                simp at hcert
              · change (if (!_q _o (_D 0 outL) dlist x y dir)=true
                  then none else _)=some true at hcert
                rw [hg4] at hcert
                simp only [Bool.not_true,Bool.false_eq_true, ↓reduceIte] at hcert
                simp only [Bool.and_eq_true,Nat.ble_eq] at hg1
                have hxb : x < _f := by omega
                have hylo:_f ≤ y:=hg1.1.2
                have hyn : y < below.length := by omega
                have hxn : x < below.length := by omega
                have hxy_ne : x ≠ y := by omega
                rw [Bool.or_eq_false_iff] at hg2
                have hyx_f : (_a below y).testBit x = false := by
                  cases hb:(_a below y).testBit x
                  · rfl
                  · have ht:=(OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z5 (_a below y) x).mpr hb
                    rw [hg2.1] at ht
                    cases ht
                have hxy_f : (_a below x).testBit y = false := by
                  cases hb:(_a below x).testBit y
                  · rfl
                  · have ht:=(OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z5 (_a below x) y).mpr hb
                    rw [hg2.2] at ht
                    cases ht
                have hsp:=_bN outL dlist below.length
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
                  have hg4' : _q _o (_D 0 outL) dlist x y 0 = true := by
                    have htmp:=hg4
                    rw [hdir0] at htmp
                    exact htmp
                  change (let p := if Nat.beq dir 1 = true then (x, y) else (y, x)
                    let _h1 := Nat.xor (_a below p.1) (Nat.shiftLeft 1 p.1)
                    let _h2 := Nat.xor (_a below p.2) (Nat.shiftLeft 1 p.2)
                    let dm := Nat.land _h2 (Nat.xor ((Nat.shiftLeft 1 below.length) - 1) _h1)
                    let dp := Nat.land (_a outL p.1) (Nat.xor ((Nat.shiftLeft 1 below.length) - 1) (_a outL p.2))
                    let slack := if Nat.ble (p.2 + 1) _f = true then 0 else 6 - _a incL p.2
                    if (Nat.ble (_x dm+_x dp+slack) 1 ||
                        (Nat.beq slack 0 && Nat.beq dm 0 && _E below dp))=true
                    then some true else none)=some true at hcert
                  simp only [hd1f,Bool.false_eq_true, ↓reduceIte] at hcert
                  have hdef:=htag2_defect y hyn x hxn (Or.inr ⟨hxb,hylo⟩)
                    hxy_f hyx_f (hsp.1 hg4')
                  dsimp only at hdef
                  have hslack:(if Nat.ble (x+1) _f=true then 0 else 6 - _a incL x) =
                      (if x < _P rB s0 s1 s2 then 0 else 6 - _a incL x) := by
                    have hbt : Nat.ble (x + 1) _f = true := Nat.ble_eq.mpr (by omega)
                    have hxb' : x < _P rB s0 s1 s2:=hxb
                    simp [hbt,hxb']
                  rw [← hslack] at hdef
                  cases hbad:(Nat.ble (_x (Nat.land (Nat.xor (_a below x) (Nat.shiftLeft 1 x))
                      (Nat.xor ((Nat.shiftLeft 1 below.length) - 1) (Nat.xor (_a below y) (Nat.shiftLeft 1 y)))) +
                    _x (Nat.land (_a outL y)
                      (Nat.xor ((Nat.shiftLeft 1 below.length) - 1) (_a outL x))) +
                    (if Nat.ble (x+1) _f=true then 0 else 6 - _a incL x)) 1 ||
                    (Nat.beq (if Nat.ble (x+1) _f=true then 0 else 6 - _a incL x) 0 &&
                     Nat.beq (Nat.land (Nat.xor (_a below x) (Nat.shiftLeft 1 x))
                       (Nat.xor ((Nat.shiftLeft 1 below.length) - 1) (Nat.xor (_a below y) (Nat.shiftLeft 1 y)))) 0 &&
                     _E below (Nat.land (_a outL y)
                       (Nat.xor ((Nat.shiftLeft 1 below.length) - 1) (_a outL x)))))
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
                  have hg4' : _q _o (_D 0 outL) dlist x y 1 = true := by
                    have htmp:=hg4
                    rw [hdir1] at htmp
                    exact htmp
                  change (let p := if Nat.beq dir 1 = true then (x, y) else (y, x)
                    let _h1 := Nat.xor (_a below p.1) (Nat.shiftLeft 1 p.1)
                    let _h2 := Nat.xor (_a below p.2) (Nat.shiftLeft 1 p.2)
                    let dm := Nat.land _h2 (Nat.xor ((Nat.shiftLeft 1 below.length) - 1) _h1)
                    let dp := Nat.land (_a outL p.1) (Nat.xor ((Nat.shiftLeft 1 below.length) - 1) (_a outL p.2))
                    let slack := if Nat.ble (p.2 + 1) _f = true then 0 else 6 - _a incL p.2
                    if (Nat.ble (_x dm+_x dp+slack) 1 ||
                        (Nat.beq slack 0 && Nat.beq dm 0 && _E below dp))=true
                    then some true else none)=some true at hcert
                  simp only [hd1, ↓reduceIte] at hcert
                  have hdef:=htag2_defect x hxn y hyn (Or.inl ⟨hxb,hylo⟩)
                    hyx_f hxy_f (hsp.2.1 hg4')
                  dsimp only at hdef
                  have hslack:(if Nat.ble (y+1) _f=true then 0 else 6 - _a incL y) =
                      (if y < _P rB s0 s1 s2 then 0 else 6 - _a incL y) := by
                    have hbf : Nat.ble (y + 1) _f = false := by
                      cases hbt:Nat.ble (y+1) _f
                      · rfl
                      · have:=Nat.ble_eq.mp hbt
                        omega
                    have hny : ¬ y < _P rB s0 s1 s2 := by
                      change ¬ y < _f
                      omega
                    simp [hbf,hny]
                  rw [← hslack] at hdef
                  cases hbad:(Nat.ble (_x (Nat.land (Nat.xor (_a below y) (Nat.shiftLeft 1 y))
                      (Nat.xor ((Nat.shiftLeft 1 below.length) - 1) (Nat.xor (_a below x) (Nat.shiftLeft 1 x)))) +
                    _x (Nat.land (_a outL x)
                      (Nat.xor ((Nat.shiftLeft 1 below.length) - 1) (_a outL y))) +
                    (if Nat.ble (y+1) _f=true then 0 else 6 - _a incL y)) 1 ||
                    (Nat.beq (if Nat.ble (y+1) _f=true then 0 else 6 - _a incL y) 0 &&
                     Nat.beq (Nat.land (Nat.xor (_a below y) (Nat.shiftLeft 1 y))
                       (Nat.xor ((Nat.shiftLeft 1 below.length) - 1) (Nat.xor (_a below x) (Nat.shiftLeft 1 x)))) 0 &&
                     _E below (Nat.land (_a outL x)
                       (Nat.xor ((Nat.shiftLeft 1 below.length) - 1) (_a outL y)))))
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
      cases hg1:(Nat.ble (x+1) _f && Nat.ble _f y && Nat.ble (y+1) below.length)
      · change (if (!(Nat.ble (x+1) _f && Nat.ble _f y && Nat.ble (y+1) below.length))=true
          then none else _)=some true at hcert
        rw [hg1] at hcert
        simp at hcert
      · change (if (!(Nat.ble (x+1) _f && Nat.ble _f y && Nat.ble (y+1) below.length))=true
          then none else _)=some true at hcert
        rw [hg1] at hcert
        simp only [Bool.not_true,Bool.false_eq_true, ↓reduceIte] at hcert
        cases hg2:(Nat.beq (Nat.land (Nat.shiftRight (_a below y) x) 1) 1 ||
                     Nat.beq (Nat.land (Nat.shiftRight (_a below x) y) 1) 1)
        · rw [hg2] at hcert
          simp only [Bool.false_eq_true, ↓reduceIte] at hcert
          cases hg4:_q _o (_D 0 outL) dlist x y 2
          · change (if _q _o (_D 0 outL) dlist x y 2=true
              then some true else none)=some true at hcert
            rw [hg4] at hcert
            simp at hcert
          · simp only [Bool.and_eq_true,Nat.ble_eq] at hg1
            have hxb : x < _f := by omega
            have hylo:_f ≤ y:=hg1.1.2
            have hyn : y < below.length := by omega
            have hxn : x < below.length := by omega
            have hxy_ne : x ≠ y := by omega
            rw [Bool.or_eq_false_iff] at hg2
            have hyx_f : (_a below y).testBit x = false := by
              cases hb:(_a below y).testBit x
              · rfl
              · have ht:=(OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z5 (_a below y) x).mpr hb
                rw [hg2.1] at ht
                cases ht
            have hxy_f : (_a below x).testBit y = false := by
              cases hb:(_a below x).testBit y
              · rfl
              · have ht:=(OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z5 (_a below x) y).mpr hb
                rw [hg2.2] at ht
                cases ht
            exact (_bN outL dlist below.length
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
def _fs:=_p.1.2.1.1.1.1
def _fe:=_p.1.2.1.1.1.2.1
noncomputable def μ (P : Type) [PartialOrder P] [Fintype P] (H : Finset P) (σ : P ≃ Fin (Fintype.card P)) : Finset P := by
 classical
 exact H.filter (fun y => ∀ z:P,z ∉ H → σ y < σ z)
def _dw (P:Type) [PartialOrder P] [Fintype P] [DecidableEq P]
  (H M:Finset P):Type :=
 {τ : {x:P // x ∉ M} ≃ Fin (Fintype.card {x:P // x ∉ M}) //
  StrictMono τ ∧
   ∀ y:{x:P // x ∉ M},y.1 ∈ H →
    ∃ z:{x:P // x ∉ M},z.1 ∉ H ∧ τ z < τ y}
def _h6 (P:Type) [PartialOrder P] [Fintype P] [DecidableEq P]
  (M:Finset P):Type :=
 {π : ↥M ≃ Fin M.card // StrictMono π}
theorem _hB (P : Type) [PartialOrder P] [Fintype P] (H : Finset P) (σ : P ≃ Fin (Fintype.card P)) (x : P) : x ∈ μ P H σ ↔ x ∈ H ∧ ∀ z : P, z ∉ H → σ x < σ z := by
 classical
 simp only [μ,Finset.mem_filter]
theorem _kl (P : Type) [PartialOrder P] [Fintype P] (H : Finset P) (σ : P ≃ Fin (Fintype.card P)) (x y : P) (hx : x ∈ μ P H σ) (hy : y ∉ μ P H σ) : σ x < σ y := by
 classical
 have hxout:∀ z:P,z ∉ H → σ x < σ z :=
  ((_hB P H σ x).mp hx).2
 by_contra hn
 have hle : σ y ≤ σ x:=le_of_not_gt hn
 have hyH : y ∈ H := by
  by_contra h
  exact hn (hxout y h)
 apply hy
 apply (_hB P H σ y).mpr
 exact ⟨hyH,fun z hz => lt_of_le_of_lt hle (hxout z hz)⟩
theorem _jg (P : Type) [PartialOrder P] [Fintype P] (H M : Finset P) (σ : P ≃ Fin (Fintype.card P)) (hMH : M ⊆ H) (hcut : ∀ x ∈ M, ∀ y : P, y ∉ M → σ x < σ y) (hgap : ∀ y ∈ H, y ∉ M → ∃ z : P, z ∉ H ∧ σ z < σ y) : μ P H σ = M := by
 classical
 ext x
 constructor
 ·intro hx
  by_contra h
  obtain ⟨z,hz,hzx⟩:=hgap x ((_hB P H σ x).mp hx).1 h
  exact (lt_asymm hzx) (((_hB P H σ x).mp hx).2 z hz)
 ·intro hx
  apply (_hB P H σ x).mpr
  refine ⟨hMH hx, ?_⟩
  intro z hz
  apply hcut x hx z
  intro hzm
  exact hz (hMH hzm)
theorem μ_gap (P : Type) [PartialOrder P] [Fintype P] (H : Finset P) (σ : P ≃ Fin (Fintype.card P)) (y : P) (hy : y ∈ H) (hym : y ∉ μ P H σ) : ∃ z : P, z ∉ H ∧ σ z < σ y := by
 classical
 have hn : ¬ ∀ z : P, z ∉ H → σ y < σ z := by
  intro h
  exact hym ((_hB P H σ y).mpr ⟨hy,h⟩)
 push_neg at hn
 obtain ⟨z,hz,hzy⟩:=hn
 refine ⟨z,hz, ?_⟩
 rcases lt_or_eq_of_le hzy with hlt | heq
 ·exact hlt
 ·have hzy' : z=y := σ.injective heq
  subst z
  exact (hz hy).elim
theorem _i6 (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] (H M : Finset P) (σ : P ≃ Fin (Fintype.card P)) (hMH : M ⊆ H) (hμ : μ P H σ = M) (y : {x : P // x ∉ M}) (hy : y.1 ∈ H) : ∃ z : {x : P // x ∉ M}, z.1 ∉ H ∧ σ z.1 < σ y.1 := by
 have hym : y.1 ∉ μ P H σ := by
  rw [hμ]
  exact y.2
 obtain ⟨z,hz,hzy⟩ := μ_gap P H σ y.1 hy hym
 refine ⟨⟨z, ?_⟩,hz,hzy⟩
 intro hzM
 exact hz (hMH hzM)
def _hm:=_p.1.2.1.1.1.2.2
theorem _iW (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] (H B M : Finset P) (_f6 : ∀ x ∈ H, ∀ z : P, z ≤ x → z ∈ H) (hM : M ∈ _aZ P H B) (y : P) (hy : y ∈ M) (x : P) (hxy : x ≤ y) : x ∈ M := by
 have hm:=(_hm P H B M).mp hM
 exact hm.2.2 y hy x (_f6 y (hm.1 hy) x hxy) hxy
theorem _g0 (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] (H B : Finset P) (hBH : B ⊆ H) (_cw : ∀ x ∈ B, ∀ z : P, z ∉ H → x < z) (σ : P ≃ Fin (Fintype.card P)) (hσ : StrictMono σ) : μ P H σ ∈ _aZ P H B := by
 classical
 apply (_hm P H B (μ P H σ)).mpr
 refine ⟨?_, ?_, ?_⟩
 ·intro x hx
  exact ((_hB P H σ x).mp hx).1
 ·intro x hx
  apply (_hB P H σ x).mpr
  refine ⟨hBH hx, ?_⟩
  intro z hz
  exact hσ (_cw x hx z hz)
 ·intro x hx z hz hzx
  apply (_hB P H σ z).mpr
  refine ⟨hz, ?_⟩
  intro t ht
  have hxt:=((_hB P H σ x).mp hx).2 t ht
  rcases lt_or_eq_of_le hzx with hlt | heq
  ·exact lt_trans (hσ hlt) hxt
  ·subst z
   exact hxt
theorem _hG (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] (H B : Finset P) (hBH : B ⊆ H) (_cw : ∀ x ∈ B, ∀ z : P, z ∉ H → x < z) (σ : P ≃ Fin (Fintype.card P)) (hσ : StrictMono σ) (u v : P) (hb : u ∈ B ∨ v ∈ B) (hu : u ∉ μ P H σ) : σ v < σ u := by
 have hBm:B ⊆ μ P H σ :=
  ((_hm P H B (μ P H σ)).mp
   (_g0 P H B hBH _cw σ hσ)).2.1
 have hv : v ∈ μ P H σ := by
  rcases hb with huB | hvB
  ·exact (hu (hBm huB)).elim
  ·exact hBm hvB
 exact _kl P H σ v u hv hu
noncomputable def _cg (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] (H M : Finset P) (τ : _dw P H M) (π : _h6 P M) : P ≃ Fin (Fintype.card P) := by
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
def _kc:=_p.1.2.1.1.2.1
def _iC:=_p.1.2.1.1.2.2.1
theorem _a3 (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] (H M : Finset P) (τ : _dw P H M) (π : _h6 P M) (x : P) (hx : x ∈ M) : (_cg P H M τ π x).val = (π.1 ⟨x, hx⟩).val := by
 classical
 unfold _cg
 dsimp only
 have hsymm:(Equiv.sumCompl (· ∈ M)).symm x=Sum.inl ⟨x,hx⟩ :=
  (Equiv.sumCompl (· ∈ M)).symm_apply_eq.mpr rfl
 simp [hsymm]
theorem _aP (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] (H M : Finset P) (τ : _dw P H M) (π : _h6 P M) (x : P) (hx : x ∉ M) : (_cg P H M τ π x).val = M.card + (τ.1 ⟨x, hx⟩).val := by
 classical
 unfold _cg
 dsimp only
 have hsymm:(Equiv.sumCompl (· ∈ M)).symm x=Sum.inr ⟨x,hx⟩ :=
  (Equiv.sumCompl (· ∈ M)).symm_apply_eq.mpr rfl
 simp [hsymm,Fintype.card_coe]
noncomputable def _hH (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] (H B M : Finset P) (_f6 : ∀ x ∈ H, ∀ z : P, z ≤ x → z ∈ H) (hM : M ∈ _aZ P H B) : _dw P H M × _h6 P M ≃ {σ : P ≃ Fin (Fintype.card P) // StrictMono σ ∧ μ P H σ = M} := by
 classical
 have hMH:M ⊆ H:=((_hm P H B M).mp hM).1
 have mono (p:_dw P H M × _h6 P M) :
   StrictMono (_cg P H M p.1 p.2) := by
  intro a b hab
  rw [Fin.lt_def]
  by_cases ha:a ∈ M <;> by_cases hb:b ∈ M
  ·rw [_a3 P H M p.1 p.2 a ha,_a3 P H M p.1 p.2 b hb]
   exact p.2.2 hab
  ·rw [_a3 P H M p.1 p.2 a ha,_aP P H M p.1 p.2 b hb]
   have:=(p.2.1 ⟨a,ha⟩).isLt
   omega
  ·exact (ha (_iW P H B M _f6 hM b hb a hab.le)).elim
  ·rw [_aP P H M p.1 p.2 a ha,_aP P H M p.1 p.2 b hb]
   exact Nat.add_lt_add_left (p.1.2.1 hab) M.card
 have mu_eq (p:_dw P H M × _h6 P M) :
   μ P H (_cg P H M p.1 p.2) = M := by
  apply _jg P H M (_cg P H M p.1 p.2) hMH
  ·intro x hx y hy
   rw [Fin.lt_def,_a3 P H M p.1 p.2 x hx,
    _aP P H M p.1 p.2 y hy]
   have:=(p.2.1 ⟨x,hx⟩).isLt
   omega
  ·intro y hyH hyM
   obtain ⟨z,hzH,hzy⟩:=p.1.2.2 ⟨y,hyM⟩ hyH
   refine ⟨z.1,hzH, ?_⟩
   rw [Fin.lt_def,_aP P H M p.1 p.2 z.1 z.2,
    _aP P H M p.1 p.2 y hyM]
   exact Nat.add_lt_add_left hzy M.card
 let combine (p : _dw P H M × _h6 P M) :
   {σ : P ≃ Fin (Fintype.card P) // StrictMono σ ∧ μ P H σ = M} :=
  ⟨_cg P H M p.1 p.2,mono p,mu_eq p⟩
 have inj : Function.Injective combine := by
  intro p q h
  have valEq (x:P):(_cg P H M p.1 p.2 x).val =
    (_cg P H M q.1 q.2 x).val :=
   congrArg (fun s:{σ : P ≃ Fin (Fintype.card P) // StrictMono σ ∧ μ P H σ = M} =>
    (s.1 x).val) h
  apply Prod.ext
  ·apply Subtype.ext
   apply Equiv.ext
   intro y
   apply Fin.ext
   have hy:=valEq y.1
   rw [_aP P H M p.1 p.2 y.1 y.2,
    _aP P H M q.1 q.2 y.1 y.2] at hy
   exact Nat.add_left_cancel hy
  ·apply Subtype.ext
   apply Equiv.ext
   intro x
   apply Fin.ext
   have hx:=valEq x.1
   rw [_a3 P H M p.1 p.2 x.1 x.2,
    _a3 P H M q.1 q.2 x.1 x.2] at hx
   exact hx
 have surj : Function.Surjective combine := by
  rintro ⟨σ,hσ,hμ⟩
  let parts : {x : P // x ∈ M} ⊕ {x : P // x ∉ M} ≃ P := Equiv.sumCompl (· ∈ M)
  have cross (a:{x:P // x ∈ M}) (b:{x:P // x ∉ M}) :
    σ (parts (.inl a)) < σ (parts (.inr b)) :=
   _kl P H σ a.1 b.1 (hμ.symm ▸ a.2) (hμ.symm ▸ b.2)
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
   obtain ⟨z,hzH,hzy⟩:=_i6 P H M σ hMH hμ y hyH
   refine ⟨z,hzH, ?_⟩
   have hlt:(σ z.1).val < (σ y.1).val:=hzy
   have htz:=top z
   change Fintype.card {x:P // x ∈ M} ≤ (σ z.1).val at htz
   change (σ z.1).val - M.card < (σ y.1).val - M.card
   omega
  let p : _dw P H M × _h6 P M := (⟨τEq, τMono, τGap⟩, ⟨πEq, πMono⟩)
  refine ⟨p,Subtype.ext (Equiv.ext fun x => Fin.ext ?_)⟩
  by_cases hx:x ∈ M
  ·rw [show ((combine p).1 x).val=_ from _a3 P H M p.1 p.2 x hx]
   rfl
  ·rw [show ((combine p).1 x).val=_ from _aP P H M p.1 p.2 x hx]
   have htx:=top ⟨x,hx⟩
   change Fintype.card {x:P // x ∈ M} ≤ (σ x).val at htx
   change M.card+((σ x).val - M.card)=(σ x).val
   omega
 exact Equiv.ofBijective combine ⟨inj,surj⟩
theorem _dR (P:Type) [PartialOrder P] [Fintype P] [DecidableEq P]
    (H B:Finset P)
    (hBH:B ⊆ H)
    (_f6:∀ x ∈ H, ∀ z:P,z ≤ x → z ∈ H)
    (hB_down:∀ x ∈ B, ∀ z ∈ H,z ≤ x → z ∈ B)
    (_cw:∀ x ∈ B, ∀ z:P,z ∉ H → x < z) :
    let _aZ : Finset (Finset P) := by
      classical
      exact H.powerset.filter (fun M => B ⊆ M ∧ ∀ x ∈ M, ∀ z ∈ H,z ≤ x → z ∈ M)
    ∃ α : Finset P → ℕ,
      _bx P [] = ∑ M ∈ _aZ, α M * W P M ∧
      ∀ u ∈ H, ∀ v ∈ H,u ≠ v → (u ∈ B∨v ∈ B) →
        _bx P [(u, v)] = ∑ M ∈ _aZ, α M * F P u v M := by
  classical
  let C : Finset (Finset P) := _aZ P H B
  change ∃ α : Finset P → ℕ,
    _bx P [] = ∑ M ∈ C, α M * W P M ∧
    ∀ u ∈ H, ∀ v ∈ H,u ≠ v → (u ∈ B∨v ∈ B) →
      _bx P [(u,v)] = ∑ M ∈ C, α M * F P u v M
  letI (M : Finset P) : Fintype (_dw P H M) := by
    unfold _dw
    infer_instance
  letI (M : Finset P) : Fintype (_h6 P M) := by
    unfold _h6
    infer_instance
  let α : Finset P → ℕ :=
    fun M => if M ∈ C then Fintype.card (_dw P H M) else 0
  refine ⟨α, ?_, ?_⟩
  · rw [_kc,Nat.card_eq_fintype_card, ← Finset.card_univ]
    let AllExt := {σ : P ≃ Fin (Fintype.card P) // StrictMono σ}
    rw [Finset.card_eq_sum_card_fiberwise
      (f:=fun s:AllExt => μ P H s.1) (t:=C)
      (fun s _ => _g0 P H B hBH _cw s.1 s.2)]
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
    rw [hfib, ← Fintype.card_congr (_hH P H B M _f6 hM),Fintype.card_prod]
    have hw : Fintype.card (_h6 P M) = W P M := by
      unfold W _h6
      exact Nat.card_eq_fintype_card.symm
    rw [hw]
  · intro u hu v hv _ hb
    rw [_iC,Nat.card_eq_fintype_card, ← Finset.card_univ]
    let PairExt := {σ : P ≃ Fin (Fintype.card P) // StrictMono σ ∧ σ u < σ v}
    rw [Finset.card_eq_sum_card_fiberwise
      (f:=fun s:PairExt => μ P H s.1) (t:=C)
      (fun s _ => _g0 P H B hBH _cw s.1 s.2.1)]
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
        let pe := _hH P H B M _f6 hM
        refine
          { toFun:=fun s =>
              let p := pe.symm ⟨s.1.1, s.1.2.1, s.2⟩
              (p.1, ⟨p.2.1, p.2.2, by
                have heq:pe p=⟨s.1.1,s.1.2.1,s.2⟩:=pe.apply_symm_apply _
                have hlt : (pe p).1 u < (pe p).1 v := by
                  rw [heq]
                  exact s.1.2.2
                rw [Fin.lt_def] at hlt ⊢
                have h1:=_a3 P H M p.1 p.2 u huM
                have h2:=_a3 P H M p.1 p.2 v hvM
                change ((pe p).1 u).val=_ at h1
                change ((pe p).1 v).val=_ at h2
                omega⟩)
            invFun:=fun q =>
              let s := pe (q.1, ⟨q.2.1, q.2.2.1⟩)
              ⟨⟨s.1, s.2.1, by
                rw [Fin.lt_def]
                have h1:=_a3 P H M q.1 ⟨q.2.1,q.2.2.1⟩ u huM
                have h2:=_a3 P H M q.1 ⟨q.2.1,q.2.2.1⟩ v hvM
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
        have hw : W P M = Fintype.card (_h6 P M) := by
          unfold W _h6
          exact Nat.card_eq_fintype_card
        rw [hF,hw, ← Fintype.card_subtype, ← Fintype.card_prod]
        apply Fintype.card_congr
        refine Equiv.trans ?_ (_hH P H B M _f6 hM).symm
        exact
          { toFun:=fun s => ⟨s.1.1,s.1.2.1,s.2⟩
            invFun:=fun s =>
              ⟨⟨s.1,s.2.1,_kl P H s.1 u v (s.2.2.symm ▸ huM) (s.2.2.symm ▸ hvM)⟩,s.2.2⟩
            left_inv := fun s => by apply Subtype.ext; apply Subtype.ext; rfl
            right_inv := fun s => by apply Subtype.ext; rfl }
    · have hF : F P u v M = 0 := by
        simp only [F,dif_neg huM]
      rw [hF,Nat.mul_zero,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
      intro s _ hμs
      have hrev:=_hG P H B hBH _cw s.1 s.2.1 u v hb (hμs.symm ▸ huM)
      exact lt_asymm s.2.2 hrev
def _bb:=_p.1.2.1.1.2.2.2
def _bD:=_p.1.2.1.2.1.2.1
def _bZ:=_p.1.2.1.2.1.2.2
def _dk:=_p.1.2.1.2.2.1
def _il:=_p.1.2.1.2.2.2.1
def _hq:=_p.1.2.1.2.2.2.2
def _dx:=_p.1.2.2.1.1.1
def _R (P:Type) [PartialOrder P] [Fintype P]
    (_e:P → P → Prop) (r t:ℕ) (st:_bY):Prop :=
  let prev := _k P _e r t
  let curL := _G P _e r t
  st.depth=t ∧
  st.s1=(if t=0 then 0 else (_d P 1 ∩ _aw P r).ncard) ∧
  st.s2=(if t≤1 then 0 else (_d P 2 ∩ _aw P r).ncard) ∧
  st.prevM=Nat.shiftLeft ((Nat.shiftLeft 1 curL.length) - 1) (prev.length - curL.length) ∧
  st.below=_c prev ∧
  st.outL=_C prev ∧
  st.incL=_w prev ∧
  _H st.below st.rps st.pds st.trs st.tds
    (fun i j => ∃ (hi:i < prev.length) (hj:j < prev.length),
      ¬ prev[i] ≤ prev[j] ∧ ¬ prev[j] ≤ prev[i])
noncomputable def _cF (P:Type) [PartialOrder P] [Fintype P]
  (_e:P → P → Prop) (r K:ℕ):List (List ℕ) :=
 (List.range K).map (fun t => (_G P _e r (t+1)).map (_g (_k P _e r t)))
def _eS:=_p.1.2.2.1.1.2.1
def _cR:=_p.1.2.2.1.1.2.2
def _bV:=_p.1.2.2.1.2.1
def _g1:=_p.1.2.2.1.2.2.1
def _ej:=_p.1.2.2.1.2.2.2
def _cB:=_p.1.2.2.2.1.1
def _gz:=_p.1.2.2.2.1.2.1
theorem _g2 :
  ∀ {P:Type} [PartialOrder P] (_b:List P) (w:P),_g _b w < 2 ^ _b.length:=_p.1.2.2.2.1.2.2
theorem _aV :
  ∀ {P:Type} [Fintype P] (r:P → P → Prop) (S:Set P) (x:P),x ∈ _ai r S ↔ x ∈ S:=_p.1.2.2.2.2.1.1
theorem _ek :
  ∀ {P:Type} [Fintype P] (r:P → P → Prop) (S:Set P),(_ai r S).Nodup:=_p.1.2.2.2.2.1.2
theorem _m :
  ∀ {P:Type} [PartialOrder P] (_b:List P),(_c _b).length=_b.length:=_p.1.2.2.2.2.2.1
theorem _eT :
  ∀ {P:Type} [PartialOrder P] (_b:List P),(_C _b).length=_b.length:=_p.1.2.2.2.2.2.2
theorem _eU :
  ∀ {P:Type} [PartialOrder P] (_b:List P),(_w _b).length=_b.length:=_p.2.1.1.1.1.1
def _ey:=_p.2.1.1.1.1.2.1
theorem _aI :
  ∀ {P:Type} [PartialOrder P] (_b:List P)
  (w:P) (i:ℕ),
 (_g _b w).testBit i =
  (by classical exact decide (∃ hi : i < _b.length, _b[i] < w)) := _p.2.1.1.1.2.1
theorem _T :
  ∀ {P:Type} [PartialOrder P] (_b:List P)
  {j:ℕ} (hj:j < _b.length) (i:ℕ),
 (_a (_c _b) j).testBit i =
  (by classical exact decide (∃ hi : i < _b.length, _b[i] ≤ _b[j])) := _p.2.1.1.1.2.2.1
theorem _aM :
  ∀ {P:Type} [PartialOrder P] (_b:List P)
  {i:ℕ} (hi:i < _b.length) (j:ℕ),
 (_a (_C _b) i).testBit j =
  (by classical exact decide (∃ hj : j < _b.length, _b[i] < _b[j])) := _p.2.1.1.1.2.2.2
theorem _au :
  ∀ {P:Type} [Fintype P] (r:P → P → Prop) (S:Set P),(_ai r S).length=S.ncard:=_p.2.1.1.2.1.1
theorem _hI :
  ∀ {P:Type} [Fintype P] (r:P → P → Prop) (S:Set P) (_eV:∀ a ∈ S, ∀ b ∈ S,a ≠ b → r a b∨r b a) (_b7:∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,r a b → r b c → r a c),(_ai r S).Pairwise r:=_p.2.1.1.2.1.2.1
def _aF:=_p.2.1.1.2.1.2.2
def _a7:=_p.2.1.1.2.2.1
def _be:=_p.2.1.1.2.2.2.1
def _by:=_p.2.1.1.2.2.2.2
theorem _aG :
  ∀ {P:Type} [PartialOrder P] [Fintype P]
  (_b:List P) (_as:_b.Nodup) {i:ℕ} (hi:i < _b.length),
 _a (_w _b) i =
  ({z:P | z ∈ _b ∧ ¬ _b[i] ≤ z ∧ ¬ z ≤ _b[i]}:Set P).ncard:=_p.2.1.2.1.1.1
theorem _ch :
  ∀ {P:Type} [PartialOrder P] (v1 v2:List P) (hno_le:∀ a ∈ v1, ∀ b ∈ v2, ¬ b ≤ a),(_c (v1 ++ v2)).take v1.length=_c v1:=_p.2.1.2.1.1.2.1
theorem _g3 :
  ∀ {P:Type} [PartialOrder P] (_b:List P) (_cc:_b.length=2) (_eW:∀ i (hi:i < 2) j (hj:j < 2),i ≠ j → ¬ _b[i]'(_cc ▸ hi) ≤ _b[j]'(_cc ▸ hj)),_c _b=[1,2]∧_C _b=[0,0]∧_w _b=[1,1]∧_H [1,2] [3] [3] [] [] (fun i j => ∃ (hi:i < _b.length) (hj:j < _b.length), ¬ _b[i] ≤ _b[j] ∧ ¬ _b[j] ≤ _b[i]):=_p.2.1.2.1.1.2.2
theorem _f7 :
  ∀ {P:Type} [PartialOrder P] (_b:List P) (_cc:_b.length=3) (_eW:∀ i (hi:i < 3) j (hj:j < 3),i ≠ j → ¬ _b[i]'(_cc ▸ hi) ≤ _b[j]'(_cc ▸ hj)),_c _b=[1,2,4]∧_C _b=[0,0,0]∧_w _b=[2,2,2]∧_H [1,2,4] [3,5,6] [3,5,6] [7] [7] (fun i j => ∃ (hi:i < _b.length) (hj:j < _b.length), ¬ _b[i] ≤ _b[j] ∧ ¬ _b[j] ≤ _b[i]):=_p.2.1.2.1.2.1
private structure _z (n:ℕ) where
 val:Fin n
deriving DecidableEq
private noncomputable instance (n:ℕ):Fintype (_z n) :=
  Fintype.ofEquiv (Fin n)
    { toFun:=fun i => ⟨i⟩
      invFun:=fun i => i.val
      left_inv := by intro i; rfl
      right_inv := by intro i; cases i; rfl }
theorem _b8 {P : Type} [PartialOrder P] [Fintype P] (_b : List P) (_as : _b.Nodup) (_cK : ∀ s : Finset P, (s : Set P).Pairwise (fun a b => ¬ a ≤ b) → s.card ≤ 3) (rps pds trs tds : List ℕ) (_b5 : _H (_c _b) rps pds trs tds (fun i j => ∃ (hi : i < _b.length) (hj : j < _b.length), ¬ _b[i] ≤ _b[j] ∧ ¬ _b[j] ≤ _b[i])) (M : ℕ) (hM_lt : M < 2 ^ _b.length) (hM_down : ∀ j (hj : j < _b.length), M.testBit j = true → ∀ i (hi : i < _b.length), _b[i] ≤ _b[j] → M.testBit i = true) : M ∈ 0 :: _ar (_c _b) pds tds := by
  classical
  have _jh (a b k:ℕ) :
      (Nat.lor a b).testBit k = (a.testBit k || b.testBit k) := by
    first
    | solve | simp
    | solve | simp [Nat.testBit_lor]
    | solve | simp [Nat.lor,Nat.testBit_or]
    | exact Nat.testBit_lor a b k
  have _bc (a:Fin _b.length) (k:ℕ) :
      (_a (_c _b) a.val).testBit k =
        decide (∃ hk:k < _b.length,_b[k] ≤ _b[a.val]) :=
    _T _b a.isLt k
  have hbits (u v:ℕ)
      (h : ∀ k, u.testBit k = true ↔ v.testBit k = true) : u = v := by
    apply Nat.eq_of_testBit_eq
    intro k
    have hk:=h k
    cases hu:u.testBit k <;> cases hv:v.testBit k <;> simp_all
  have hhigh (k : ℕ) (hk : _b.length ≤ k) : M.testBit k = false := by
    have hpow : 2 ^ _b.length ≤ 2 ^ k := by
      gcongr <;> omega
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hM_lt hpow)
  rw [(_bI (_c _b) pds tds).2.2]
  by_cases hM:M=0
  · exact Or.inl hM
  · right
    have hsome : ∃ k < _b.length, M.testBit k = true := by
      by_contra hn
      have hz : M = 0 := by
        apply Nat.eq_of_testBit_eq
        intro k
        by_cases hk:k < _b.length
        · have hf : M.testBit k = false := by
            cases hb:M.testBit k with
            | false => rfl
            | true => exact False.elim (hn ⟨k,hk,hb⟩)
          simp [hf]
        · simpa using hhigh k (by omega)
      exact hM hz
    have hidxinj :
        Function.Injective (fun i : _z _b.length => i.val.val) := by
      intro x y h
      cases x with
      | mk x =>
        cases y with
        | mk y =>
          have hxy:x=y:=Fin.ext h
          subst y
          rfl
    have hinj :
        Function.Injective (fun i : _z _b.length => _b[i.val.val]) := by
      intro i j hij
      apply hidxinj
      exact _as.getElem_inj_iff.mp hij
    letI:PartialOrder (_z _b.length) :=
      PartialOrder.lift
        (fun i:_z _b.length => _b[i.val.val]) hinj
    let emb : _z _b.length ↪ P :=
      ⟨fun i => _b[i.val.val],hinj⟩
    have _km:∀ s:Finset (_z _b.length),
        (s:Set (_z _b.length)).Pairwise (fun a b => ¬ a ≤ b) →
          s.card ≤ 3 := by
      intro s hs
      have ht:((s.map emb:Finset P):Set P).Pairwise
          (fun a b => ¬ a ≤ b) := by
        intro x hx y hy hxy
        obtain ⟨a,ha,rfl⟩:=Finset.mem_map.mp hx
        obtain ⟨b,hb,rfl⟩:=Finset.mem_map.mp hy
        have hab:=hs ha hb (fun h => hxy (congrArg emb h))
        change ¬ _b[a.val.val] ≤ _b[b.val.val] at hab
        exact hab
      simpa using _cK (s.map emb) ht
    let D : Finset (_z _b.length) :=
      Finset.univ.filter (fun x => M.testBit x.val.val=true)
    have hDne : D.Nonempty := by
      obtain ⟨k,hk,hb⟩:=hsome
      exact ⟨⟨⟨k, hk⟩⟩, by simp [D, hb]⟩
    have hDdown :
        ∀ x ∈ D, ∀ y : _z _b.length, y ≤ x → y ∈ D := by
      intro x hx y hyx
      have hxbit : M.testBit x.val.val = true := by simpa [D] using hx
      have hybit:=hM_down x.val.val x.val.isLt hxbit
        y.val.val y.val.isLt hyx
      simpa [D] using hybit
    let A : Finset (_z _b.length) :=
      D.filter (fun a => ∀ b ∈ D, ¬ a < b)
    have hgen:=OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z19
      (_z _b.length) _km D hDne hDdown
    change (A:Set (_z _b.length)).Pairwise
        (fun a b => ¬ a ≤ b) ∧
      (1 ≤ A.card∧A.card≤3) ∧
      D=A.biUnion (fun a => Finset.univ.filter (fun x => x ≤ a)) at hgen
    rcases hgen with ⟨_eW,_iv,hDeq⟩
    have _dQ (k:ℕ) (hk:k < _b.length) :
        M.testBit k=true ↔
          ∃ a ∈ A, _b[k] ≤ _b[a.val.val] := by
      have hh:=congrArg
        (fun s:Finset (_z _b.length) =>
          (⟨⟨k,hk⟩⟩:_z _b.length) ∈ s) hDeq
      have hh' : M.testBit k=true ↔
          ∃ a ∈ A, (⟨⟨k, hk⟩⟩ : _z _b.length) ≤ a := by
        simpa [D] using hh
      change M.testBit k=true ↔
        ∃ a ∈ A,_b[k] ≤ _b[a.val.val] at hh'
      exact hh'
    have hinc (a b:_z _b.length) (ha:a ∈ A) (hb:b ∈ A)
        (hab:a ≠ b) :
        ¬ _b[a.val.val] ≤ _b[b.val.val] ∧
          ¬ _b[b.val.val] ≤ _b[a.val.val] := by
      exact ⟨_eW ha hb hab,_eW hb ha (Ne.symm hab)⟩
    rcases _b5 with ⟨_cc,hpairs,hpairs_complete,htriples,
      htriple_down,htriples_complete⟩
    have hone (a:_z _b.length) (heq:A={a}) :
        M ∈ _c _b := by
      have hm : M = _a (_c _b) a.val.val := by
        apply hbits
        intro k
        by_cases hk:k < _b.length
        · simp [_bc,_dQ k hk,heq,hk]
        · have hf := hhigh k (by omega)
          simp [_bc,hk,hf]
      rw [hm, _at _ _ (by simpa [_m] using a.val.isLt)]
      exact List.getElem_mem (by simpa [_m] using a.val.isLt)
    have htwo (b a:_z _b.length) (hba:b.val.val < a.val.val)
        (heq : A = {b, a}) : M ∈ pds := by
      have hb : b ∈ A := by simp [heq]
      have ha : a ∈ A := by simp [heq]
      have hne : b ≠ a := by
        intro h
        have hh:=congrArg (fun x:_z _b.length => x.val.val) h
        omega
      have hi:=hinc b a hb ha hne
      have hm:M=Nat.lor (_a (_c _b) b.val.val)
          (_a (_c _b) a.val.val) := by
        apply hbits
        intro k
        by_cases hk:k < _b.length
        · simp [_jh,_bc,_dQ k hk,heq,hk]
        · have hf := hhigh k (by omega)
          simp [_jh,_bc,hk,hf]
      obtain ⟨idx,_iO,_,hp⟩ :=
        hpairs_complete b.val.val a.val.val hba
          (by simpa [_m] using a.val.isLt)
          ⟨b.val.isLt,a.val.isLt,hi⟩
      have hidx' : idx < pds.length := by omega
      rw [hm, ← hp,_at pds idx hidx']
      exact List.getElem_mem hidx'
    have hthree (c b a:_z _b.length)
        (hcb:c.val.val < b.val.val) (hba:b.val.val < a.val.val)
        (heq : A = {c, b, a}) : M ∈ tds := by
      have hc : c ∈ A := by simp [heq]
      have hb : b ∈ A := by simp [heq]
      have ha : a ∈ A := by simp [heq]
      have hcbne : c ≠ b := by
        intro h
        have hh:=congrArg (fun x:_z _b.length => x.val.val) h
        omega
      have hcane : c ≠ a := by
        intro h
        have hh:=congrArg (fun x:_z _b.length => x.val.val) h
        omega
      have hbane : b ≠ a := by
        intro h
        have hh:=congrArg (fun x:_z _b.length => x.val.val) h
        omega
      have hicb:=hinc c b hc hb hcbne
      have hica:=hinc c a hc ha hcane
      have hiba:=hinc b a hb ha hbane
      have hm:M=Nat.lor
          (Nat.lor (_a (_c _b) c.val.val)
            (_a (_c _b) b.val.val))
          (_a (_c _b) a.val.val) := by
        apply hbits
        intro k
        by_cases hk:k < _b.length
        · simp [_jh,_bc,_dQ k hk,heq,hk,or_assoc]
        · have hf := hhigh k (by omega)
          simp [_jh,_bc,hk,hf]
      have ht:=(htriples_complete c.val.val b.val.val a.val.val hcb hba
        (by simpa [_m] using a.val.isLt)
        ⟨c.val.isLt,b.val.isLt,hicb⟩
        ⟨c.val.isLt,a.val.isLt,hica⟩
        ⟨b.val.isLt,a.val.isLt,hiba⟩).2
      rw [hm]
      exact ht
    have _iP : A.card = 1 ∨ A.card = 2 ∨ A.card = 3 := by omega
    rcases _iP with h1 | h2 | h3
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
theorem _dS (P:Type) [PartialOrder P] [Fintype P]
    (_cK:∀ s:Finset P,(s:Set P).Pairwise (fun a b => ¬ a ≤ b) → s.card≤3)
    (_e:P → P → Prop) (r _f:ℕ)
    (_jU:_f≤(_i P _e r).length)
    (_h7:∀ i (hi:i < (_i P _e r).length),
      (_i P _e r)[i] ∈ _cA P r ↔ i < _f)
    (rps pds trs tds:List ℕ)
    (_b5:_H (_c (_i P _e r)) rps pds trs tds
      (fun i j => ∃ (hi:i < (_i P _e r).length)
        (hj:j < (_i P _e r).length),
        ¬ (_i P _e r)[i]≤(_i P _e r)[j] ∧
        ¬ (_i P _e r)[j]≤(_i P _e r)[i])) :
    let _b := _i P _e r
    let _o := (Nat.shiftLeft 1 _f) - 1
    let BCols_masks : Finset ℕ :=
      ((0 :: _ar (_c _b) pds tds).toFinset).filter
        (fun M => Nat.land M _o=_o)
    ∃ α_w:ℕ → ℕ,
      _bx P [] = ∑ M ∈ BCols_masks, α_w M * _eM _b M ∧
      ∀ u (hu:u < _b.length), ∀ v (hv:v < _b.length),
        u ≠ v → (u < _f∨v < _f) →
        _bx P [(_b[u],_b[v])] =
          ∑ M ∈ BCols_masks, α_w M * _eN _b u v M := by
  classical
  let _b := _i P _e r
  let H : Finset P := (_aw P r).toFinset
  let B : Finset P := (_cA P r).toFinset
  let _aZ : Finset (Finset P) :=
    H.powerset.filter
      (fun S => B ⊆ S ∧ ∀ x ∈ S, ∀ z ∈ H,z ≤ x → z ∈ S)
  let _o := Nat.shiftLeft 1 _f - 1
  let masks : Finset ℕ :=
    ((0 :: _ar (_c _b) pds tds).toFinset).filter
      (fun M => Nat.land M _o=_o)
  have hBH : B ⊆ H := by
    intro x hx
    have hxB : x ∈ _cA P r := by simpa [B] using hx
    have hxH:=_bV P r hxB
    simpa [H] using hxH
  have hHdown : ∀ x ∈ H, ∀ z : P, z ≤ x → z ∈ H := by
    intro x hx z hzx
    have hxH : x ∈ _aw P r := by simpa [H] using hx
    simpa [H] using _cR P r x hxH z hzx
  have hBdown : ∀ x ∈ B, ∀ z ∈ H, z ≤ x → z ∈ B := by
    intro x hx z _ hzx
    have hxB : x ∈ _cA P r := by simpa [B] using hx
    simpa [B] using _eS P r x hxB z hzx
  have hBout : ∀ x ∈ B, ∀ z : P, z ∉ H → x < z := by
    intro x hx z hz
    have hxB : x ∈ _cA P r := by simpa [B] using hx
    have hzH : z ∉ _aw P r := by simpa [H] using hz
    exact _g1 P r x hxB z hzH
  obtain ⟨α,hE,hC⟩ :=
    _dR P H B hBH hHdown hBdown hBout
  have hcol (S:Finset P) (hS:S ∈ _aZ) :
      S ⊆ H ∧ B ⊆ S ∧ ∀ x ∈ S, ∀ z ∈ H, z ≤ x → z ∈ S := by
    simpa only [_aZ,Finset.mem_filter,Finset.mem_powerset] using hS
  let enc : Finset P → ℕ := fun S =>
    ∑ i ∈ (Finset.range _b.length).filter
      (fun i => ∃ hi:i < _b.length,_b[i] ∈ S),2 ^ i
  have hencbit (S:Finset P) (i:ℕ) :
      (enc S).testBit i = decide (∃ hi : i < _b.length, _b[i] ∈ S) := by
    dsimp [enc]
    rw [OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z35]
    by_cases hi:i < _b.length <;> simp [hi]
  have hgeom (n : ℕ) : (∑ i ∈ Finset.range n, 2 ^ i) = 2 ^ n - 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,ih,pow_succ]
      have hp : 0 < 2 ^ n := pow_pos (by omega) _
      omega
  have henclt (S : Finset P) : enc S < 2 ^ _b.length := by
    have hle :
        enc S ≤ ∑ i ∈ Finset.range _b.length, 2 ^ i := by
      dsimp [enc]
      apply Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _)
      intro i hi hni
      exact Nat.zero_le _
    rw [hgeom] at hle
    have hp : 0 < 2 ^ _b.length := pow_pos (by omega) _
    omega
  have _cm (S:Finset P) (hS:S ∈ _aZ) :
      _cf _b (enc S) = S := by
    ext x
    constructor
    · intro hx
      simp only [_cf,Finset.mem_biUnion,Finset.mem_filter,
        Finset.mem_range] at hx
      obtain ⟨i,⟨hi,hb⟩,hx⟩:=hx
      have heq : _b[i] = x := (by simpa [hi] using hx : x = _b[i]).symm
      have hm : ∃ hj : i < _b.length, _b[i] ∈ S := by
        simpa [hencbit] using hb
      simpa [heq] using hm.choose_spec
    · intro hx
      have hxH:x ∈ H:=(hcol S hS).1 hx
      have hxverts : x ∈ _b := by
        apply (_be P _e r x).2
        simpa [H] using hxH
      obtain ⟨i,hi,heq⟩:=List.mem_iff_getElem.mp hxverts
      simp only [_cf,Finset.mem_biUnion,Finset.mem_filter,
        Finset.mem_range]
      refine ⟨i,⟨hi, ?_⟩, ?_⟩
      · have hm:∃ hj:i < _b.length,_b[i] ∈ S :=
          ⟨hi, by simpa [heq] using hx⟩
        simpa [hencbit] using hm
      · simpa [hi] using heq.symm
  have hbr :
      _o = ∑ i ∈ (Finset.range _f).filter (fun _ => True), 2 ^ i := by
    simp only [Finset.filter_true]
    dsimp [_o]
    rw [Nat.shiftLeft_eq]
    simpa using (hgeom _f).symm
  have hbrbit (i : ℕ) : _o.testBit i = decide (i < _f) := by
    rw [hbr,OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z35]
    simp
  have hencmem (S : Finset P) (hS : S ∈ _aZ) : enc S ∈ masks := by
    have hdown :
        ∀ j (hj:j < _b.length),(enc S).testBit j=true →
          ∀ i (hi:i < _b.length),_b[i] ≤ _b[j] →
            (enc S).testBit i = true := by
      intro j hj hjbit i hi hij
      have hjS : _b[j] ∈ S := by
        have ht : ∃ hk : j < _b.length, _b[j] ∈ S := by
          simpa [hencbit] using hjbit
        exact ht.choose_spec
      have hiH : _b[i] ∈ H := by
        have hm:_b[i] ∈ _b:=List.getElem_mem hi
        have hh:=(_be P _e r _b[i]).1 hm
        simpa [H] using hh
      have hiS:_b[i] ∈ S:=(hcol S hS).2.2 _ hjS _ hiH hij
      have ht:∃ hk:i < _b.length,_b[i] ∈ S:=⟨hi,hiS⟩
      simpa [hencbit] using ht
    have hnode:enc S ∈ 0 :: _ar (_c _b) pds tds :=
      _b8 _b (_by P _e r)
        _cK rps pds trs tds _b5 (enc S) (henclt S) hdown
    have hland : Nat.land (enc S) _o = _o := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi:i < _f
      · have hiv:i < _b.length:=lt_of_lt_of_le hi _jU
        have hiB : _b[i] ∈ B := by
          have hh:=(_h7 i hiv).2 hi
          simpa [B] using hh
        have hiS:_b[i] ∈ S:=(hcol S hS).2.1 hiB
        have ht:∃ hk:i < _b.length,_b[i] ∈ S:=⟨hiv,hiS⟩
        have _dI : (enc S).testBit i = true := by
          simpa [hencbit] using ht
        simp [Nat.testBit_land,hbrbit,hi,_dI]
      · simp [Nat.testBit_land,hbrbit,hi]
    change enc S ∈
      ((0 :: _ar (_c _b) pds tds).toFinset).filter
        (fun M => Nat.land M _o=_o)
    apply Finset.mem_filter.mpr
    refine ⟨?_,hland⟩
    simpa only [List.mem_toFinset] using hnode
  have hencinj :
      ∀ S ∈ _aZ, ∀ T ∈ _aZ, enc S = enc T → S = T := by
    intro S hS T hT h
    calc
      S=_cf _b (enc S):=(_cm S hS).symm
      _=_cf _b (enc T):=congrArg (_cf _b) h
      _=T:=_cm T hT
  let imgs := _aZ.image enc
  let αw : ℕ → ℕ := fun M =>
    if M ∈ imgs then α (_cf _b M) else 0
  have himgsub : imgs ⊆ masks := by
    intro M hM
    obtain ⟨S,hS,rfl⟩:=Finset.mem_image.mp hM
    exact hencmem S hS
  have hsum (g:ℕ → ℕ) :
      (∑ M ∈ masks, αw M * g M) =
        ∑ S ∈ _aZ, α S * g (enc S) := by
    calc
      (∑ M ∈ masks, αw M * g M) =
          ∑ M ∈ imgs, αw M * g M := by
        symm
        apply Finset.sum_subset himgsub
        intro M hM hn
        simp [αw,hn]
      _ = ∑ S ∈ _aZ, αw (enc S) * g (enc S) := by
        rw [Finset.sum_image]
        intro S hS T hT h
        exact hencinj S hS T hT h
      _ = ∑ S ∈ _aZ, α S * g (enc S) := by
        apply Finset.sum_congr rfl
        intro S hS
        have hm:enc S ∈ imgs:=Finset.mem_image_of_mem enc hS
        simp [αw,hm,_cm S hS]
  refine ⟨αw, ?_, ?_⟩
  · change _bx P [] = ∑ M ∈ masks, αw M * _eM _b M
    calc
      _bx P [] = ∑ S ∈ _aZ, α S * W P S:=hE
      _ = ∑ S ∈ _aZ, α S * _eM _b (enc S) := by
        apply Finset.sum_congr rfl
        intro S hS
        simp [_eM,_cm S hS]
      _ = ∑ M ∈ masks, αw M * _eM _b M:=(hsum _).symm
  · intro u hu v hv huv hb
    have huH : _b[u] ∈ H := by
      have hm:_b[u] ∈ _b:=List.getElem_mem hu
      have hh:=(_be P _e r _b[u]).1 hm
      simpa [H] using hh
    have hvH : _b[v] ∈ H := by
      have hm:_b[v] ∈ _b:=List.getElem_mem hv
      have hh:=(_be P _e r _b[v]).1 hm
      simpa [H] using hh
    have huv' : _b[u] ≠ _b[v] := by
      intro heq
      apply huv
      have hn:_b.Nodup:=_by P _e r
      first
      | exact (List.Nodup.getElem_inj_iff hn).mp heq
      | exact (List.Nodup.getElem_inj_iff hn hu hv).mp heq
      | exact hn.getElem_inj heq
      | exact (List.getElem_inj_iff hn).mp heq
      | aesop
    have hb' : _b[u] ∈ B ∨ _b[v] ∈ B := by
      rcases hb with h | h
      · left
        have hh:=(_h7 u hu).2 h
        simpa [B] using hh
      · right
        have hh:=(_h7 v hv).2 h
        simpa [B] using hh
    change _bx P [(_b[u],_b[v])] =
      ∑ M ∈ masks, αw M * _eN _b u v M
    calc
      _bx P [(_b[u],_b[v])] =
          ∑ S ∈ _aZ, α S * F P _b[u] _b[v] S :=
        hC _b[u] huH _b[v] hvH huv' hb'
      _ = ∑ S ∈ _aZ, α S * _eN _b u v (enc S) := by
        apply Finset.sum_congr rfl
        intro S hS
        have hu' : u < _b.length:=hu
        have hv' : v < _b.length:=hv
        simp only [_eN,dif_pos hu',dif_pos hv',_cm S hS]
      _ = ∑ M ∈ masks, αw M * _eN _b u v M:=(hsum _).symm
theorem _eX :
  ∀ {P:Type} [PartialOrder P]
  (_b:List P) (S:Set P) [DecidablePred (· ∈ S)]
  (hdown:∀ w ∈ S, ∀ z:P,z ≤ w → z ∈ S),
 let keep := (List.range _b.length).filter
  (fun i => if hi:i < _b.length then decide (_b[i] ∈ S) else false)
 keep.Pairwise (· < ·) ∧
 (∀ w ∈ S, ∀ b,(_g _b w).testBit b=true → b ∈ keep) ∧
 (∀ w ∈ S,_bl (_g _b w) 0 keep 0 =
  _g (_b.filter (fun x => decide (x ∈ S))) w):=_p.2.1.2.1.2.2.1
def _dJ:=_p.2.1.2.1.2.2.2
def _af:=_p.2.1.2.2.1.1
def _a8:=_p.2.1.2.2.1.2.1
def _f8:=_p.2.1.2.2.1.2.2
def _hJ:=_p.2.1.2.2.2.1.1
def _hK:=_p.2.1.2.2.2.1.2
def _hL:=_p.2.1.2.2.2.2.1
def _hM:=_p.2.1.2.2.2.2.2
def _h8:=_p.2.2.1.1.1.1
theorem _gq :
    ∀ {P:Type} (_b:List P) (_e:P → P → Prop) (_f:ℕ)
    (_as:_b.Nodup) (_jU:_f ≤ _b.length)
    (_g4:∀ x:P, ¬ _e x x)
    (_eV:∀ x y:P,x ≠ y → _e x y∨_e y x)
    (_b7:∀ x y z:P,_e x y → _e y z → _e x z),
  let perm := _eK _b _e _f
  perm.length=_f ∧
  perm.Nodup ∧
  (∀ v ∈ perm,v < _f) ∧
  (∀ u (hu:u < _f) v (hv:v < _f),
    _v u v perm=true ↔
      _e (_b[u]'(Nat.lt_of_lt_of_le hu _jU))
           (_b[v]'(Nat.lt_of_lt_of_le hv _jU))):=_p.2.2.1.1.1.2.1
def _cd:=_p.2.2.1.1.1.2.2
theorem _d5 :
  ∀ {P:Type} [PartialOrder P] [Fintype P] (_b:List P) (_as:_b.Nodup) (rps pds trs tds:List ℕ) (_b5:_H (_c _b) rps pds trs tds (fun i j => ∃ (hi:i < _b.length) (hj:j < _b.length), ¬ _b[i] ≤ _b[j] ∧ ¬ _b[j] ≤ _b[i])) (u v:ℕ) (hu:u < _b.length) (hv:v < _b.length) (huv:u ≠ v),_eN _b u v 0=0 ∧ ∀ D ∈ _ar (_c _b) pds tds,_eN _b u v D = ∑ z ∈ (Finset.range _b.length).filter (fun z => D.testBit z=true∧Nat.land D (_a (_C _b) z)=0),(_eN _b u v (Nat.xor D (Nat.shiftLeft 1 z))+if z=u∧D.testBit v=false then _eM _b (Nat.xor D (Nat.shiftLeft 1 z)) else 0):=_p.2.2.1.1.2.1
theorem _aL :
  ∀ {P:Type} [PartialOrder P] [Fintype P]
  (_b:List P) (_as:_b.Nodup) (_b0:_b.length≤16)
  (m:ℕ) (q:P → Prop)
  (_dI:∀ k,m.testBit k=true ↔ ∃ hk:k < _b.length,q _b[k]),
 _x m=({a:P | a ∈ _b∧q a}:Set P).ncard ∧
 (m=0 ↔ ({a:P | a ∈ _b∧q a}:Set P) = ∅) ∧
 (_E (_c _b) m=true ↔
  ∀ a ∈ ({x:P | x ∈ _b∧q x}:Set P),
   ∀ b ∈ ({x:P | x ∈ _b∧q x}:Set P),a ≤ b∨b ≤ a):=_p.2.2.1.1.2.2.1
def _fx:=_p.2.2.1.1.2.2.2
theorem _dr :
  ∀ {P:Type} [PartialOrder P]
  (hno_bit:∀ (n full:Nat) (_j below outL rps pds trs tds:List Nat),
   outL.length=n → ∀ i j,i < n+_j.length →
   (_a (_X n full 0 _j below outL rps pds trs tds).2.1 i).testBit j =
    if i < n then
     ((_a outL i).testBit j ||
      decide (n ≤ j∧j < n+_j.length∧(_a _j (j - n)).testBit i=true))
    else false)
  (prev nxt:List P)
  (_iQ:∀ u ∈ prev, ∀ w ∈ nxt, ¬ w ≤ u)
  (_eL:∀ i (hi:i < nxt.length) j (hj:j < nxt.length),i ≠ j → ¬ nxt[i] ≤ nxt[j])
  (rps pds trs tds:List ℕ),
 let n := prev.length
 let full := (Nat.shiftLeft 1 n) - 1
 let _j := nxt.map (_g prev)
 let res := _X n full 0 _j (_c prev) (_C prev) rps pds trs tds
 res.1=_c (prev ++ nxt) ∧
 res.2.1=_C (prev ++ nxt):=_p.2.2.1.2.1.1
theorem _hr :
  ∀ {P:Type} [PartialOrder P] [Fintype P]
  (prev nxt:List P)
  (_as:(prev ++ nxt).Nodup)
  (_iQ:∀ u ∈ prev, ∀ w ∈ nxt, ¬ w ≤ u)
  (_d6:∀ x:P,({y:P | ¬ x ≤ y ∧ ¬ y ≤ x}:Set P).ncard≤6),
 let n := prev.length
 let full := (Nat.shiftLeft 1 n) - 1
 let _j := nxt.map (_g prev)
 _j.foldl (fun acc m =>
  match acc with
  | none => none
  | some il => _a2 (Nat.xor full m) il) (some (_w prev)) =
  some ((_w (prev ++ nxt)).take n):=_p.2.2.1.2.1.2.1
def _cC:=_p.2.2.1.2.1.2.2
def _cS:=_p.2.2.1.2.2.1
def _ez:=_p.2.2.1.2.2.2.1
theorem _d7 :
  ∀ {P:Type} [PartialOrder P] [Fintype P]
  (prev nxt:List P)
  (_as:(prev ++ nxt).Nodup)
  (hprev_le16:prev.length≤16)
  (_iQ:∀ u ∈ prev, ∀ w ∈ nxt, ¬ w ≤ u)
  (_eL:∀ i (hi:i < nxt.length) j (hj:j < nxt.length),
   i ≠ j → ¬ nxt[i] ≤ nxt[j]),
 let n := prev.length
 let full := (Nat.shiftLeft 1 n) - 1
 let _j := nxt.map (_g prev)
 (_w (prev ++ nxt)).take n ++
  _j.map (fun m => _x (Nat.xor full m)+(nxt.length - 1)) =
  _w (prev ++ nxt):=_p.2.2.1.2.2.2.2
def _cx:=_p.2.2.2.1.1.1
theorem _eA :
  ∀ {P:Type} [PartialOrder P] (prev done:List P) (w:P) (_eY:∀ u ∈ prev, ¬ w ≤ u) (hd:∀ u ∈ done, ¬ u ≤ w ∧ ¬ w ≤ u),_c (prev ++ done) ++ [Nat.lor (_g prev w) (Nat.shiftLeft 1 (prev.length+done.length))]=_c (prev ++ (done ++ [w])):=_p.2.2.2.1.1.2.1
theorem _g5 :
  ∀ {P:Type} [PartialOrder P]
  (prev done:List P) (w:P)
  (_eY:∀ u ∈ prev, ¬ w ≤ u)
  (hd:∀ u ∈ done, ¬ u ≤ w ∧ ¬ w ≤ u)
  (a:ℕ) (ha:a < prev.length+done.length),
 let n := prev.length
 let r := done.length
 let full := (Nat.shiftLeft 1 n) - 1
 let m := _g prev w
 let im := Nat.lor (Nat.xor full m) (Nat.shiftLeft ((Nat.shiftLeft 1 r) - 1) n)
 im.testBit a=true ↔
  ¬ (prev ++ (done ++ [w]))[a]'(by simp; omega) ≤ w ∧
  ¬ w ≤ (prev ++ (done ++ [w]))[a]'(by simp; omega) := _p.2.2.2.1.1.2.2
theorem _dy :
    ∀ {P:Type} [PartialOrder P]
    (hsnoc:∀ (prev done:List P) (w:P),
      (∀ u ∈ prev, ¬ w ≤ u) → (∀ u ∈ done, ¬ u ≤ w ∧ ¬ w ≤ u) →
      _c (prev ++ done) ++
        [Nat.lor (_g prev w) (Nat.shiftLeft 1 (prev.length+done.length))] =
        _c (prev ++ (done ++ [w])))
    (him_bit:∀ (prev done:List P) (w:P),
      (∀ u ∈ prev, ¬ w ≤ u) → (∀ u ∈ done, ¬ u ≤ w ∧ ¬ w ≤ u) →
      ∀ (a:ℕ) (ha:a < prev.length+done.length),
        (Nat.lor (Nat.xor ((Nat.shiftLeft 1 prev.length) - 1) (_g prev w))
          (Nat.shiftLeft ((Nat.shiftLeft 1 done.length) - 1) prev.length)).testBit a=true ↔
          ¬ (prev ++ (done ++ [w]))[a]'(by simp; omega) ≤ w ∧
          ¬ w ≤ (prev ++ (done ++ [w]))[a]'(by simp; omega))
    (_ft:∀ (nb rps pds trs tds:List Nat) (mv im:Nat) (_dh:Nat → Nat → Prop),
      _H nb rps pds trs tds _dh →
      (∀ a < nb.length,im.testBit a=true ↔ _dh a nb.length) →
      let res := _L (Nat.shiftLeft 1 nb.length) mv im 0 nb rps pds trs tds
      _H (nb ++ [mv]) res.1 res.2.1 res.2.2.1 res.2.2.2 _dh)
    (prev nxt:List P)
    (_iQ:∀ u ∈ prev, ∀ w ∈ nxt, ¬ w ≤ u)
    (_eL:∀ i (hi:i < nxt.length) j (hj:j < nxt.length),i ≠ j → ¬ nxt[i] ≤ nxt[j])
    (rps pds trs tds:List ℕ)
    (_b5:_H (_c prev) rps pds trs tds
      (fun i j => ∃ (hi:i < prev.length) (hj:j < prev.length),
        ¬ prev[i] ≤ prev[j] ∧ ¬ prev[j] ≤ prev[i])),
  let n := prev.length
  let full := (Nat.shiftLeft 1 n) - 1
  let _j := nxt.map (_g prev)
  let res := _X n full 0 _j (_c prev) (_C prev) rps pds trs tds
  _H (_c (prev ++ nxt)) res.2.2.1 res.2.2.2.1 res.2.2.2.2.1 res.2.2.2.2.2
    (fun i j => ∃ (hi:i < (prev ++ nxt).length) (hj:j < (prev ++ nxt).length),
      ¬ (prev ++ nxt)[i]≤(prev ++ nxt)[j] ∧ ¬ (prev ++ nxt)[j]≤(prev ++ nxt)[i]):=_p.2.2.2.1.2.1
def _ds:=_p.2.2.2.1.2.2.1
def _cr:=_p.2.2.2.1.2.2.2
theorem _el {P : Type} [PartialOrder P] [Fintype P] (_b : List P) (_as : _b.Nodup) (_cK : ∀ s : Finset P, (s : Set P).Pairwise (fun a b => ¬ a ≤ b) → s.card ≤ 3) (rps pds trs tds : List ℕ) (_b5 : _H (_c _b) rps pds trs tds (fun i j => ∃ (hi : i < _b.length) (hj : j < _b.length), ¬ _b[i] ≤ _b[j] ∧ ¬ _b[j] ≤ _b[i])) (D : ℕ) (hD : D ∈ _ar (_c _b) pds tds) : (∃ z0 < _b.length, D.testBit z0 = true) ∧ (∀ z < _b.length, D.testBit z = true → Nat.land D (_a (_C _b) z) = 0 → Nat.xor D (Nat.shiftLeft 1 z) = 0 ∨ Nat.xor D (Nat.shiftLeft 1 z) ∈ _ar (_c _b) pds tds) := by
  classical
  let Good : ℕ → Prop := fun m =>
    (∀ k,m.testBit k=true → k < _b.length) ∧
    (∀ j (hj:j < _b.length),m.testBit j=true →
      ∀ i (hi:i < _b.length),_b[i] ≤ _b[j] → m.testBit i=true)
  have _bc : ∀ b ∈ _c _b, Good b := by
    intro b hb
    obtain ⟨j,hj,hbj⟩:=List.mem_iff_getElem.mp hb
    have hj' : j < _b.length := by
      simpa [_m] using hj
    have hbits (k:ℕ) :
        b.testBit k =
          decide (∃ hk : k < _b.length, _b[k] ≤ _b[j]) := by
      rw [← hbj, ← _at _ _ hj,
        _T _b hj']
    constructor
    · intro k hk
      have he:∃ hk:k < _b.length,_b[k] ≤ _b[j] :=
        of_decide_eq_true (hbits k |>.symm.trans hk)
      exact he.choose
    · intro k hk _dI i hi hik
      have he:∃ hk:k < _b.length,_b[k] ≤ _b[j] :=
        of_decide_eq_true (hbits k |>.symm.trans _dI)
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
    have _bh : D ∈ _c _b ++ pds ++ tds := by
      have hm:D ∈ 0 :: _ar (_c _b) pds tds :=
        List.mem_cons_of_mem 0 hD
      rcases ((_bI (_c _b) pds tds).2.2 D).mp hm with hz | hm
      · have hp:=(_bI (_c _b) pds tds).2.1 D hD
        omega
      · exact hm
    simp only [List.mem_append] at _bh
    rcases _bh with (hb | hp) | ht
    · exact _bc D hb
    · obtain ⟨idx,_iO,hget⟩:=List.mem_iff_getElem.mp hp
      have hidx' : idx < rps.length := by
        rw [_b5.1]
        exact _iO
      obtain ⟨b,a,hba,ha,hinc,hr,hd⟩:=_b5.2.1 idx hidx'
      have hb:b < (_c _b).length:=lt_trans hba ha
      have hgb : Good (_a (_c _b) b) := by
        apply _bc
        rw [_at _ _ hb]
        exact List.getElem_mem hb
      have hga : Good (_a (_c _b) a) := by
        apply _bc
        rw [_at _ _ ha]
        exact List.getElem_mem ha
      have heq:D=Nat.lor (_a (_c _b) b)
          (_a (_c _b) a) := by
        rw [← hget, ← _at _ _ _iO]
        exact hd
      rw [heq]
      exact hor _ _ hgb hga
    · obtain ⟨c,b,a,hcb,hba,ha,hca,hca',hba',heq⟩ :=
        _b5.2.2.2.2.1 D ht
      have hb:b < (_c _b).length:=lt_trans hba ha
      have hc:c < (_c _b).length:=lt_trans hcb hb
      have hgc : Good (_a (_c _b) c) := by
        apply _bc
        rw [_at _ _ hc]
        exact List.getElem_mem hc
      have hgb : Good (_a (_c _b) b) := by
        apply _bc
        rw [_at _ _ hb]
        exact List.getElem_mem hb
      have hga : Good (_a (_c _b) a) := by
        apply _bc
        rw [_at _ _ ha]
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
      have hp:=(_bI (_c _b) pds tds).2.1 D hD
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
    have _bi : ∀ k, E.testBit k = true → k < _b.length := by
      intro k hk
      by_cases hkz:k=z
      · simp [hxor,hkz] at hk
      · have hd : D.testBit k = true := by
          simpa [hxor,hkz] using hk
        exact hgoodD.1 k hd
    have hmod : E % 2 ^ _b.length = E := by
      apply Nat.eq_of_testBit_eq
      intro k
      by_cases hk:k < _b.length
      · simp [Nat.testBit_mod_two_pow,hk]
      · have hb : E.testBit k = false := by
          cases he:E.testBit k with
          | false => rfl
          | true => exact False.elim (hk (_bi k he))
        simp [Nat.testBit_mod_two_pow,hk,hb]
    have hlt : E < 2 ^ _b.length := by
      rw [← hmod]
      exact Nat.mod_lt _ (pow_pos (by omega) _)
    have hdown:∀ j (hj:j < _b.length),E.testBit j=true →
        ∀ i (hi:i < _b.length),_b[i] ≤ _b[j] →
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
        have hne : _b[z] ≠ _b[j] := by
          intro he
          have hindices:z=j:=(_as.getElem_inj_iff).mp he
          exact hjz hindices.symm
        have hlt' : _b[z] < _b[j] := by
          first
          | exact lt_of_le_of_ne hij hne
          | exact lt_of_le_of_ne hij hne.symm
        have _iR : (_a (_C _b) z).testBit j = true := by
          rw [_aM _b hz]
          exact decide_eq_true ⟨hj,hlt'⟩
        have hc:=congrArg (fun m:ℕ => m.testBit j) hland
        change (D &&& _a (_C _b) z).testBit j =
          (0:ℕ).testBit j at hc
        simp [Nat.testBit_and,hdj,_iR] at hc
      simpa [hxor,hiz] using hdi
    have hm:=_b8 _b _as _cK rps pds trs tds
      _b5 E hlt hdown
    simpa only [List.mem_cons] using hm
theorem _d8 :
  ∀ {P:Type} [PartialOrder P] [Fintype P] (_b:List P) (_as:_b.Nodup) (pds tds:List ℕ) (hd_erase:∀ D ∈ _ar (_c _b) pds tds,(∃ z0 < _b.length,D.testBit z0=true)∧(∀ z < _b.length,D.testBit z=true → Nat.land D (_a (_C _b) z)=0 → Nat.xor D (Nat.shiftLeft 1 z)=0∨Nat.xor D (Nat.shiftLeft 1 z) ∈ _ar (_c _b) pds tds)),_eM _b 0=1∧(∀ D ∈ _ar (_c _b) pds tds, ∀ z < _b.length,D.testBit z=true → Nat.land D (_a (_C _b) z)=0 → Nat.xor D (Nat.shiftLeft 1 z)=0∨Nat.xor D (Nat.shiftLeft 1 z) ∈ _ar (_c _b) pds tds)∧(∀ D ∈ _ar (_c _b) pds tds,_eM _b D = ∑ z ∈ (Finset.range _b.length).filter (fun z => D.testBit z=true∧Nat.land D (_a (_C _b) z)=0),_eM _b (Nat.xor D (Nat.shiftLeft 1 z))):=_p.2.2.2.2.1.1
def _cJ:=_p.2.2.2.2.1.2.1
def _da:=_p.2.2.2.2.1.2.2
theorem _im (P : Type) [PartialOrder P] [Fintype P] (_e : P → P → Prop) (lk r : ℕ) (hlk : _bn lk P) : _R P _e r 0 (_aO lk) := by
  classical
  let _b := _ai _e (_d P 0)
  have hn:_b.Nodup:=_ek _e (_d P 0)
  have hm : ∀ i (hi : i < _b.length), _b[i] ∈ _d P 0 := by
    intro i hi
    exact (_aV _e (_d P 0) _).mp (List.getElem_mem hi)
  have ha:∀ i (hi:i < _b.length) j (hj:j < _b.length),
      i ≠ j → ¬ _b[i] ≤ _b[j] := by
    intro i hi j hj hij
    apply _bZ P 0 (hm i hi) (hm j hj)
    intro heq
    apply hij
    first
    | exact (List.Nodup.getElem_inj_iff hn).mp heq
    | exact hn.getElem_inj heq
    | exact (List.getElem_inj_iff hn).mp heq
  by_cases h:lk=0
  · have hc : (_d P 0).ncard = 3 := by
      rw [_bb]
      simpa [_bn,h] using hlk
    have _cc : _b.length = 3 := by
      simpa [_b,hc] using _au _e (_d P 0)
    have hs := _f7 _b _cc (by
      intro i hi j hj hij
      exact ha i (_cc ▸ hi) j (_cc ▸ hj) hij)
    have hp :
        [1,2,4]=_c _b ∧
        [0,0,0]=_C _b ∧
        [2,2,2]=_w _b ∧
        _H [1,2,4] [3,5,6] [3,5,6] [7] [7]
          (fun i j => ∃ (hi:i < _b.length) (hj:j < _b.length),
            ¬ _b[i] ≤ _b[j] ∧ ¬ _b[j] ≤ _b[i]) :=
      ⟨hs.1.symm,hs.2.1.symm,hs.2.2.1.symm,hs.2.2.2⟩
    have _cm : 7 = Nat.shiftLeft 1 (_ai _e (_d P 0)).length - 1 := by
      change 7=Nat.shiftLeft 1 _b.length - 1
      rw [_cc]
      decide
    simpa [_R,_aO,h,_k,_G,
      _S, ← show _ai _e (_d P 0)=_b from rfl,
      _cc] using And.intro _cm hp
  · have hc : (_d P 0).ncard = 2 := by
      rw [_bb]
      unfold _bn at hlk
      split_ifs at hlk <;> simp_all
    have _cc : _b.length = 2 := by
      simpa [_b,hc] using _au _e (_d P 0)
    have hs := _g3 _b _cc (by
      intro i hi j hj hij
      exact ha i (_cc ▸ hi) j (_cc ▸ hj) hij)
    have hp :
        [1,2]=_c _b ∧
        [0,0]=_C _b ∧
        [1,1]=_w _b ∧
        _H [1,2] [3] [3] [] []
          (fun i j => ∃ (hi:i < _b.length) (hj:j < _b.length),
            ¬ _b[i] ≤ _b[j] ∧ ¬ _b[j] ≤ _b[i]) :=
      ⟨hs.1.symm,hs.2.1.symm,hs.2.2.1.symm,hs.2.2.2⟩
    have _cm : 3 = Nat.shiftLeft 1 (_ai _e (_d P 0)).length - 1 := by
      change 3=Nat.shiftLeft 1 _b.length - 1
      rw [_cc]
      decide
    simpa [_R,_aO,h,_k,_G,
      _S, ← show _ai _e (_d P 0)=_b from rfl,
      _cc] using And.intro _cm hp
theorem _in (P:Type) [PartialOrder P] [Fintype P]
    (_cK:∀ s:Finset P,(s:Set P).Pairwise (fun a b => ¬ a ≤ b) → s.card≤3)
    (_d6:∀ x:P,({y:P | ¬ x ≤ y ∧ ¬ y ≤ x}:Set P).ncard≤6)
    (_e:P → P → Prop) (r t:ℕ)
    (st:_bY) (hst:_R P _e r t st)
    (_b0:(_k P _e r (t+1)).length≤16)
    (w:P) (hw:w ∈ _G P _e r (t+1)) :
    let prev := _k P _e r t
    let nxt := _G P _e r (t + 1)
    let full := (Nat.shiftLeft 1 prev.length) - 1
    let _N := _y 0 st.incL 0
    let m := _g prev w
    m ∈ _ah (st.below ++ st.pds ++ st.tds) ∧
    Nat.land m _N=_N ∧
    Nat.land m st.prevM ≠ 0 ∧
    _x (Nat.xor full m) + (nxt.length - 1) ≤ 6 := by
  classical
  let prev := _k P _e r t
  let cur := _G P _e r t
  let nxt := _G P _e r (t + 1)
  let m := _g prev w
  have _gr:_k P _e r (t+1)=prev ++ nxt:=rfl
  have hn : (prev ++ nxt).Nodup := by
    rw [← _gr]
    exact _a7 P _e r (t+1)
  have hp:prev.Nodup:=_a7 P _e r t
  have hp16 : prev.length ≤ 16 := by
    rw [_gr] at _b0
    simp only [List.length_append] at _b0
    omega
  have hw' : w ∈ _d P (t + 1) ∩ _aw P r := by
    change w ∈ _ai (_ak prev _e)
      (_d P (t+1) ∩ _aw P r) at hw
    exact (_aV _ _ _).mp hw
  have _eY : ∀ u ∈ prev, ∀ v ∈ nxt, ¬ v ≤ u := by
    intro u hu v hv hvu
    have hu' := (_aF P _e r t u).mp hu
    have hv' : v ∈ _d P (t + 1) ∩ _aw P r := by
      change v ∈ _ai (_ak prev _e)
        (_d P (t+1) ∩ _aw P r) at hv
      exact (_aV _ _ _).mp hv
    obtain ⟨q,hqt,huq⟩:=hu'.1
    rcases lt_or_eq_of_le hvu with hlt | heq
    · have _iO:=_dx P hv'.1 huq hlt
      omega
    · subst v
      have hd := _bD P (show t + 1 ≠ q by omega)
      exact Set.disjoint_left.mp hd hv'.1 huq
  have _eW:∀ i (hi:i < nxt.length) j (hj:j < nxt.length),
      i ≠ j → ¬ nxt[i] ≤ nxt[j] := by
    intro i hi j hj hij
    have hni:nxt.Nodup:=hn.of_append_right
    have hne : nxt[i] ≠ nxt[j] := by
      intro he
      apply hij
      exact hni.getElem_inj_iff.mp he
    have hli : nxt[i] ∈ _d P (t + 1) := by
      have hm:nxt[i] ∈ nxt:=List.getElem_mem hi
      change nxt[i] ∈ _ai (_ak prev _e)
        (_d P (t+1) ∩ _aw P r) at hm
      exact ((_aV _ _ _).mp hm).1
    have hlj : nxt[j] ∈ _d P (t + 1) := by
      have hm:nxt[j] ∈ nxt:=List.getElem_mem hj
      change nxt[j] ∈ _ai (_ak prev _e)
        (_d P (t+1) ∩ _aw P r) at hm
      exact ((_aV _ _ _).mp hm).1
    exact _bZ P (t+1) hli hlj hne
  have hst' :
      st.depth=t ∧
      st.s1=(if t=0 then 0 else (_d P 1 ∩ _aw P r).ncard) ∧
      st.s2=(if t≤1 then 0 else (_d P 2 ∩ _aw P r).ncard) ∧
      st.prevM=Nat.shiftLeft ((Nat.shiftLeft 1 cur.length) - 1)
        (prev.length - cur.length) ∧
      st.below=_c prev∧st.outL=_C prev ∧
      st.incL=_w prev ∧
      _H st.below st.rps st.pds st.trs st.tds
        (fun i j => ∃ (hi:i < prev.length) (hj:j < prev.length),
          ¬ prev[i] ≤ prev[j] ∧ ¬ prev[j] ≤ prev[i]):=hst
  obtain ⟨_,_,_,hprevM,_bc,_,hinc,_b5⟩:=hst'
  have _hA:_H (_c prev) st.rps st.pds st.trs st.tds
      (fun i j => ∃ (hi:i < prev.length) (hj:j < prev.length),
        ¬ prev[i] ≤ prev[j] ∧ ¬ prev[j] ≤ prev[i]) := by
    simpa [_bc] using _b5
  obtain ⟨x,hxt,hxw⟩:=_il P t w hw'.1
  have hxH:x ∈ _aw P r:=_cR P r w hw'.2 x (le_of_lt hxw)
  have hxprev : x ∈ prev := by
    apply (_aF P _e r t x).mpr
    exact ⟨⟨t,le_rfl,hxt⟩,hxH⟩
  have hxcur : x ∈ cur := by
    cases t with
    | zero =>
      change x ∈ _ai _e (_d P 0)
      exact (_aV _ _ _).mpr hxt
    | succ k =>
      change x ∈ _ai
        (_ak (_k P _e r k) _e)
        (_d P (k+1) ∩ _aw P r)
      exact (_aV _ _ _).mpr ⟨hxt,hxH⟩
  obtain ⟨ix,hix,hixx⟩:=List.mem_iff_getElem.mp hxprev
  have hmbit : m.testBit ix = true := by
    rw [_aI]
    apply decide_eq_true
    exact ⟨hix, by simpa [hixx] using hxw⟩
  have hmne : m ≠ 0 := by
    intro hm
    simp [hm] at hmbit
  have hmdown:∀ j (hj:j < prev.length),m.testBit j=true →
      ∀ i (hi : i < prev.length), prev[i] ≤ prev[j] → m.testBit i = true := by
    intro j hj hjm i hi hij
    rw [_aI] at hjm ⊢
    have hjw : prev[j] < w := by
      have h:=of_decide_eq_true hjm
      obtain ⟨_,h⟩:=h
      exact h
    apply decide_eq_true
    exact ⟨hi,lt_of_le_of_lt hij hjw⟩
  have hmnode:=_b8 prev hp _cK
    st.rps st.pds st.trs st.tds _hA m (_g2 prev w) hmdown
  have _bh : m ∈ _ah (st.below ++ st.pds ++ st.tds) := by
    apply (_fw _ _).mpr
    have hh:=(_bI (_c prev) st.pds st.tds).2.2 m
    have hm' := hh.mp hmnode
    rcases hm' with hz | hm'
    · exact False.elim (hmne hz)
    · simpa [_bc] using hm'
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
      have hj6 : j < st.incL.length ∧ _a st.incL j = 6 := by
        have h:=hf
        rw [_gY] at h
        exact of_decide_eq_true h
      have hj : j < prev.length := by
        simpa [hinc,_eU] using hj6.1
      have _iv :
          ({z : P | z ∈ prev ∧ ¬ prev[j] ≤ z ∧ ¬ z ≤ prev[j]} : Set P).ncard = 6 := by
        rw [← _aG prev hp hj]
        simpa [hinc] using hj6.2
      have hjw : prev[j] < w := by
        by_contra hnot
        have hwle:¬ w ≤ prev[j]:=_eY prev[j] (List.getElem_mem hj) w hw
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
        have _kd : insert w S ⊆ {z : P | ¬ prev[j] ≤ z ∧ ¬ z ≤ prev[j]} := by
          intro z hz
          rcases Set.mem_insert_iff.mp hz with rfl | hz
          · exact ⟨hnle,hwle⟩
          · exact ⟨hz.2.1,hz.2.2⟩
        have hle:=Set.ncard_le_ncard _kd
        have hins : (insert w S).ncard = 7 := by
          rw [Set.ncard_insert_of_notMem hnotS]
          change S.ncard+1=7
          rw [_iv]
        rw [hins] at hle
        have ht:=_d6 prev[j]
        omega
      have hmj : m.testBit j = true := by
        rw [_aI]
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
  have _iO : pre.length + ic < prev.length := by
    rw [hpre,List.length_append]
    omega
  have hget : prev[pre.length + ic] = x := by
    have hh : (pre ++ cur)[pre.length + ic]'(by simp; omega) = x := by
      simpa using hicx
    simpa only [hpre] using hh
  have hbitm : m.testBit (pre.length + ic) = true := by
    rw [_aI]
    apply decide_eq_true
    exact ⟨_iO, by simpa [hget] using hxw⟩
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
      _a xs i = xs[i] := by
    intro xs i
    induction xs generalizing i with
    | nil => simp
    | cons a xs ih =>
      cases i with
      | zero => simp [_a]
      | succ i =>
        intro hi
        simpa [_a] using ih i (by simpa using hi)
  have hgetAt_append:∀ (xs ys:List Nat) (i:Nat),
      _a (xs ++ ys) (xs.length + i) = _a ys i := by
    intro xs
    induction xs with
    | nil =>
      intro ys i
      simp
    | cons a xs ih =>
      intro ys i
      simpa [_a,Nat.succ_add] using ih ys i
  have happ:=_d7 prev nxt hn hp16 _eY _eW
  have hincidx :
      _a (_w (prev ++ nxt)) (prev.length+iw) =
        _x (Nat.xor ((Nat.shiftLeft 1 prev.length) - 1) m) +
          (nxt.length - 1) := by
    rw [← happ]
    have htake:((_w (prev ++ nxt)).take prev.length).length =
        prev.length := by
      simp [_eU]
    have ha:=hgetAt_append
      ((_w (prev ++ nxt)).take prev.length)
      ((nxt.map (_g prev)).map
        (fun m => _x (Nat.xor ((Nat.shiftLeft 1 prev.length) - 1) m) +
          (nxt.length - 1))) iw
    rw [htake] at ha
    rw [ha]
    rw [hgetAt _ iw (by simpa using hiw)]
    simp [hiw,hiww,m]
  have hwidx : (prev ++ nxt)[prev.length + iw]'(by simp; omega) = w := by
    simpa using hiww
  have hcardle :
      ({z : P | z ∈ prev ++ nxt ∧ ¬ w ≤ z ∧ ¬ z ≤ w} : Set P).ncard ≤ 6 := by
    apply le_trans (Set.ncard_le_ncard ?_) (_d6 w)
    intro z hz
    exact ⟨hz.2.1,hz.2.2⟩
  have _kH :
      _x (Nat.xor ((Nat.shiftLeft 1 prev.length) - 1) m) +
        (nxt.length - 1) ≤ 6 := by
    have hi : prev.length + iw < (prev ++ nxt).length := by
      simp
      omega
    have hc:=_aG (prev ++ nxt) hn hi
    rw [hincidx] at hc
    have hc' :
        _x (Nat.xor ((Nat.shiftLeft 1 prev.length) - 1) m) +
          (nxt.length - 1) =
        ({z : P | z ∈ prev ++ nxt ∧ ¬ w ≤ z ∧ ¬ z ≤ w} : Set P).ncard := by
      simpa only [hwidx] using hc
    exact hc'.le.trans hcardle
  exact ⟨_bh,hforced,hland,_kH⟩
theorem _io (P:Type) [PartialOrder P] [Fintype P]
    (_cK:∀ s:Finset P,(s:Set P).Pairwise (fun a b => ¬ a ≤ b) → s.card≤3)
    (_e:P → P → Prop) (r t:ℕ) (hr:r≤2)
    (st:_bY) (hst:_R P _e r t st)
    (w:P) (hw:w ∈ _G P _e r (t+1)) :
    let prev := _k P _e r t
    let s0 := (_d P 0).ncard
    let _a6 := if Nat.beq r 0 then s0 else if Nat.beq r 1 then s0 + st.s1 else s0 + st.s1 + st.s2
    let brM := if Nat.ble (r + 1) st.depth then (Nat.shiftLeft 1 _a6) - 1 else 0
    let m := _g prev w
    (Nat.beq brM 0 || !Nat.beq (Nat.land m brM) brM)=true ∧
    st.trs.all (fun tr => !Nat.beq (Nat.land m tr) 0) = true := by
  classical
  let prev := _k P _e r t
  let m := _g prev w
  have hd:st.depth=t:=hst.1
  have hs1:st.s1 =
      (if t=0 then 0 else (_d P 1 ∩ _aw P r).ncard):=hst.2.1
  have hs2:st.s2 =
      (if t≤1 then 0 else (_d P 2 ∩ _aw P r).ncard):=hst.2.2.1
  have _b5:_H st.below st.rps st.pds st.trs st.tds
      (fun i j => ∃ (hi:i < prev.length) (hj:j < prev.length),
        ¬ prev[i] ≤ prev[j] ∧ ¬ prev[j] ≤ prev[i]) := by
    simpa [prev] using hst.2.2.2.2.2.2.2
  have _bc : st.below = _c prev := by
    simpa [prev] using hst.2.2.2.2.1
  have hw' : w ∈ _d P (t + 1) ∩ _aw P r := by
    simpa [_G,_S,_aV] using hw
  have _eY : ∀ x ∈ prev, ¬ w ≤ x := by
    intro x hx hwx
    have hx' : x ∈ _cA P t ∩ _aw P r :=
      (_aF P _e r t x).mp hx
    obtain ⟨q,hqt,hxq⟩:=hx'.1
    have hne : q ≠ t + 1 := by omega
    have hnot : w ∉ _d P q := by
      intro hwq
      exact (Set.disjoint_left.mp
        (_bD P hne)) hwq hw'.1
    rcases lt_or_eq_of_le hwx with hlt | heq
    · have:=_dx P hw'.1 hxq hlt
      omega
    · subst x
      exact hnot hxq
  constructor
  · by_cases _hN:r+1 ≤ st.depth
    · have hrt : r ≤ t := by omega
      have ht0 : t ≠ 0 := by omega
      have hbLen :
          (if Nat.beq r 0 then (_d P 0).ncard
            else if Nat.beq r 1 then (_d P 0).ncard+st.s1
            else (_d P 0).ncard+st.s1+st.s2) =
            (_k P _e r r).length := by
        interval_cases r
        · simp [_k,_S,_au]
        · have ht1 : ¬ t ≤ 1 := by omega
          simp [_k,_S,_au,hs1,ht0]
        · have ht1 : ¬ t ≤ 1 := by omega
          simp [_k,_S,_au,hs1,hs2,
            ht0,ht1,Nat.add_assoc]
      obtain ⟨suf,_iw,_⟩ :=
        _af P _e r r t hrt
      have hwNotB : w ∉ _cA P r := by
        intro hwB
        obtain ⟨q,hqr,hwq⟩:=hwB
        have hne : q ≠ t + 1 := by omega
        exact (Set.disjoint_left.mp (_bD P hne)) hwq hw'.1
      have hnotAll : ¬ ∀ x ∈ _cA P r, x < w := by
        have hH:=hw'.2
        change w ∈ _cA P r ∨ ¬ ∀ x ∈ _cA P r,x < w at hH
        exact hH.resolve_left hwNotB
      push_neg at hnotAll
      obtain ⟨x,hxB,hxw⟩:=hnotAll
      have hxcanon : x ∈ _k P _e r r := by
        apply (_aF P _e r r x).mpr
        exact ⟨hxB,_bV P r hxB⟩
      obtain ⟨i,hi,hix⟩:=List.mem_iff_getElem.mp hxcanon
      have hiprev : i < prev.length := by
        dsimp [prev]
        rw [_iw]
        simp only [List.length_append]
        omega
      have hget : prev[i] = x := by
        simpa [prev,_iw,hi] using hix
      have hm0 : m.testBit i = false := by
        rw [show m = _g prev w by rfl, _aI]
        simp [hiprev,hget,hxw]
      let b := if Nat.beq r 0 then (_d P 0).ncard
        else if Nat.beq r 1 then (_d P 0).ncard+st.s1
        else (_d P 0).ncard+st.s1+st.s2
      have hib : i < b := by simpa [b, hbLen] using hi
      have _cm : ((Nat.shiftLeft 1 b) - 1).testBit i = true := by
        change ((1 <<< b) - 1).testBit i=true
        rw [Nat.shiftLeft_eq]
        simp [Nat.testBit_two_pow_sub_one,hib]
      have hland:Nat.land m ((Nat.shiftLeft 1 b) - 1) ≠
          ((Nat.shiftLeft 1 b) - 1) := by
        intro heq
        have _dI:=congrArg (fun n:Nat => n.testBit i) heq
        change (m &&& ((Nat.shiftLeft 1 b) - 1)).testBit i =
          ((Nat.shiftLeft 1 b) - 1).testBit i at _dI
        rw [Nat.testBit_and] at _dI
        rw [hm0,_cm] at _dI
        simp at _dI
      have hble : Nat.ble (r + 1) st.depth = true := by
        simpa using _hN
      have _jD:Nat.beq (Nat.land m ((Nat.shiftLeft 1 b) - 1))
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
      simp only [if_true,_jD,Bool.not_false,Bool.or_true]
    · have hble : Nat.ble (r + 1) st.depth = false := by
        cases he:Nat.ble (r+1) st.depth with
        | false => rfl
        | true =>
          have ht : r + 1 ≤ st.depth := by simpa using he
          exact False.elim (_hN ht)
      simp [hble]
  · rw [List.all_eq_true]
    intro tr htr
    obtain ⟨c,b,a,hcb,hba,ha,hincCB,hincCA,hincBA,htrEq⟩ :=
      _b5.2.2.2.1 tr htr
    have ha' : a < prev.length := by
      simpa [_bc,_m] using ha
    have hb' : b < prev.length := by omega
    have hc' : c < prev.length := by omega
    obtain ⟨_,_,hcb1,hcb2⟩:=hincCB
    obtain ⟨_,_,hca1,hca2⟩:=hincCA
    obtain ⟨_,_,hba1,hba2⟩:=hincBA
    have hland : Nat.land m tr ≠ 0 := by
      intro hz
      have _dI (i:ℕ) :
          (m &&& tr).testBit i = false := by
        change (Nat.land m tr).testBit i=false
        rw [hz]
        simp
      have hmc : m.testBit c = false := by
        have h:=_dI c
        rw [Nat.testBit_and] at h
        rw [htrEq] at h
        simp [Nat.testBit_or,Nat.shiftLeft_eq,Nat.testBit_two_pow,
          Nat.ne_of_lt hcb,Nat.ne_of_lt (lt_trans hcb hba)] at h
        exact h
      have hmb : m.testBit b = false := by
        have h:=_dI b
        rw [Nat.testBit_and] at h
        rw [htrEq] at h
        simp [Nat.testBit_or,Nat.shiftLeft_eq,Nat.testBit_two_pow,
          Nat.ne_of_lt hcb,Nat.ne_of_lt hba] at h
        exact h
      have hma : m.testBit a = false := by
        have h:=_dI a
        rw [Nat.testBit_and] at h
        rw [htrEq] at h
        simp [Nat.testBit_or,Nat.shiftLeft_eq,Nat.testBit_two_pow,
          Nat.ne_of_lt hba,Nat.ne_of_lt (lt_trans hcb hba)] at h
        exact h
      have hcw : ¬ prev[c] < w := by
        rw [show m = _g prev w by rfl, _aI] at hmc
        simpa [hc'] using hmc
      have hbw : ¬ prev[b] < w := by
        rw [show m = _g prev w by rfl, _aI] at hmb
        simpa [hb'] using hmb
      have haw : ¬ prev[a] < w := by
        rw [show m = _g prev w by rfl, _aI] at hma
        simpa [ha'] using hma
      have hcback:¬ w ≤ prev[c]:=_eY _ (List.getElem_mem hc')
      have hbback:¬ w ≤ prev[b]:=_eY _ (List.getElem_mem hb')
      have haback:¬ w ≤ prev[a]:=_eY _ (List.getElem_mem ha')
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
      have _iv : S.card = 4 := by
        simp [S,hcbne,hcane,hbane,hcwne,hbwne,hawne,
          Ne.symm hcbne,Ne.symm hcane,Ne.symm hbane,
          Ne.symm hcwne,Ne.symm hbwne,Ne.symm hawne]
      have _eW : (S : Set P).Pairwise (fun x y => ¬ x ≤ y) := by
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
      have:=_cK S _eW
      omega
    change (!Nat.beq (Nat.land m tr) 0)=true
    have _jD : Nat.beq (Nat.land m tr) 0 = false := by
      cases he:Nat.beq (Nat.land m tr) 0 with
      | false => rfl
      | true => exact False.elim (hland (Nat.eq_of_beq_eq_true he))
    rw [_jD]
    rfl
theorem _cT (P:Type) [PartialOrder P] [Fintype P]
    (_cK:∀ s:Finset P,(s:Set P).Pairwise (fun a b => ¬ a ≤ b) → s.card≤3)
    (_e:P → P → Prop)
    (_eV:∀ x y:P,x ≠ y → _e x y∨_e y x)
    (_b7:∀ x y z:P,_e x y → _e y z → _e x z)
    (r t:ℕ) (st:_bY) (hst:_R P _e r t st)
    (_i7:_G P _e r (t+1) ≠ [])
    (hc1:∀ w ∈ _G P _e r (t+1),
      let prev := _k P _e r t
      let nxt := _G P _e r (t + 1)
      let full := (Nat.shiftLeft 1 prev.length) - 1
      let _N := _y 0 st.incL 0
      let m := _g prev w
      m ∈ _ah (st.below ++ st.pds ++ st.tds) ∧
      Nat.land m _N=_N ∧
      Nat.land m st.prevM ≠ 0 ∧
      _x (Nat.xor full m)+(nxt.length - 1)≤6)
    (hc2:∀ w ∈ _G P _e r (t+1),
      let prev := _k P _e r t
      let s0 := (_d P 0).ncard
      let _a6 := if Nat.beq r 0 then s0 else if Nat.beq r 1 then s0 + st.s1 else s0 + st.s1 + st.s2
      let brM := if Nat.ble (r + 1) st.depth then (Nat.shiftLeft 1 _a6) - 1 else 0
      let m := _g prev w
      (Nat.beq brM 0 || !Nat.beq (Nat.land m brM) brM)=true ∧
      st.trs.all (fun tr => !Nat.beq (Nat.land m tr) 0)=true) :
    let prev := _k P _e r t
    let nxt := _G P _e r (t + 1)
    let s0 := (_d P 0).ncard
    nxt.map (_g prev) ∈ _bS none r s0 st := by
  classical
  let prev := _k P _e r t
  let nxt := _G P _e r (t + 1)
  let s0 := (_d P 0).ncard
  have _bc:st.below=_c prev:=hst.2.2.2.2.1
  have _cc : st.below.length = prev.length := by
    rw [_bc,_m]
  have hnxt :
      nxt=_ai (_ak prev _e) (_d P (t+1) ∩ _aw P r):=rfl
  have hrel_total :
      ∀ a ∈ _d P (t+1) ∩ _aw P r,
        ∀ b ∈ _d P (t+1) ∩ _aw P r,
          a ≠ b → _ak prev _e a b ∨ _ak prev _e b a := by
    intro a ha b hb hab
    rcases lt_trichotomy (_g prev a) (_g prev b) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases _eV a b hab with hp | hp
      · exact Or.inl (Or.inr ⟨h,hp⟩)
      · exact Or.inr (Or.inr ⟨h.symm,hp⟩)
    · exact Or.inr (Or.inl h)
  have hrel_trans :
      ∀ a ∈ _d P (t+1) ∩ _aw P r,
        ∀ b ∈ _d P (t+1) ∩ _aw P r,
          ∀ c ∈ _d P (t+1) ∩ _aw P r,
            _ak prev _e a b → _ak prev _e b c →
              _ak prev _e a c := by
    intro a ha b hb c hc hab hbc
    change _g prev a < _g prev b ∨
      (_g prev a=_g prev b∧_e a b) at hab
    change _g prev b < _g prev c ∨
      (_g prev b=_g prev c∧_e b c) at hbc
    change _g prev a < _g prev c ∨
      (_g prev a=_g prev c∧_e a c)
    rcases hab with hab | ⟨hab,hpab⟩
    · rcases hbc with hbc | ⟨hbc,hpbc⟩
      · exact Or.inl (lt_trans hab hbc)
      · exact Or.inl (by omega)
    · rcases hbc with hbc | ⟨hbc,hpbc⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨hab.trans hbc,_b7 a b c hpab hpbc⟩
  have hp : nxt.Pairwise (_ak prev _e) := by
    rw [hnxt]
    exact _hI _ _ hrel_total hrel_trans
  have _jE : nxt.Pairwise (fun a b => _g prev a ≤ _g prev b) := by
    apply hp.imp
    intro a b hab
    rcases hab with hab | hab
    · exact Nat.le_of_lt hab
    · exact Nat.le_of_eq hab.1
  have hnlen : 1 ≤ nxt.length := by
    cases h:nxt with
    | nil => exact False.elim (_i7 h)
    | cons a as => simp [h]
  have hnle : nxt.length ≤ 3 := by
    rw [hnxt,_au]
    exact le_trans
      (Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _))
      (_dk P _cK (t+1))
  let full := (Nat.shiftLeft 1 st.below.length) - 1
  let _a6 := if Nat.beq r 0 then s0 else if Nat.beq r 1 then s0 + st.s1 else s0 + st.s1 + st.s2
  let brM := if Nat.ble (r + 1) st.depth then (Nat.shiftLeft 1 _a6) - 1 else 0
  let _N := _y 0 st.incL 0
  let _gR := (_ah (st.below ++ st.pds ++ st.tds)).filter fun m =>
    Nat.beq (Nat.land m _N) _N &&
    !Nat.beq (Nat.land m st.prevM) 0 &&
    (Nat.beq brM 0 || !Nat.beq (Nat.land m brM) brM) &&
    Nat.ble (_x (Nat.xor full m)) 6 &&
    st.trs.all (fun tr => !Nat.beq (Nat.land m tr) 0)
  let _gx := _gR.filter fun m => Nat.ble (_x (Nat.xor full m)) 5
  let _hD := _gx.filter fun m => Nat.ble (_x (Nat.xor full m)) 4
  have hpop_bound:∀ w ∈ nxt,
      _x (Nat.xor full (_g prev w)) + (nxt.length - 1) ≤ 6 := by
    intro w hw
    have h:=hc1 w hw
    change _x (Nat.xor ((Nat.shiftLeft 1 st.below.length) - 1)
      (_g prev w))+(nxt.length - 1)≤6
    rw [_cc]
    exact h.2.2.2
  have hv1 : ∀ w ∈ nxt, _g prev w ∈ _gR := by
    intro w hw
    have h:=hc1 w hw
    have h' := hc2 w hw
    have hpop : _x (Nat.xor full (_g prev w)) ≤ 6 := by
      have hb:=hpop_bound w hw
      omega
    have hf : Nat.beq (Nat.land (_g prev w) _N) _N = true := by
      have heq:Nat.land (_g prev w) _N=_N:=h.2.1
      rw [heq]
      simp
    have hmne:Nat.land (_g prev w) st.prevM ≠ 0:=h.2.2.1
    have hmfalse : Nat.beq (Nat.land (_g prev w) st.prevM) 0 = false := by
      cases heq:Nat.beq (Nat.land (_g prev w) st.prevM) 0 with
      | false => rfl
      | true => exact False.elim (hmne (Nat.eq_of_beq_eq_true heq))
    have hm : (!Nat.beq (Nat.land (_g prev w) st.prevM) 0) = true := by
      rw [hmfalse]
      rfl
    have hb : (Nat.beq brM 0 || !Nat.beq (Nat.land (_g prev w) brM) brM) = true := by
      exact h'.1
    have ht:st.trs.all (fun tr => !Nat.beq (Nat.land (_g prev w) tr) 0)=true:=h'.2
    have hc : Nat.ble (_x (Nat.xor full (_g prev w))) 6 = true := by
      simpa [Nat.ble_eq] using hpop
    simp only [_gR,List.mem_filter,Bool.and_eq_true]
    tauto
  have hv2 : ∀ w ∈ nxt, 2 ≤ nxt.length → _g prev w ∈ _gx := by
    intro w hw hn
    have hpop : _x (Nat.xor full (_g prev w)) ≤ 5 := by
      have hb:=hpop_bound w hw
      omega
    simp only [_gx,List.mem_filter]
    exact ⟨hv1 w hw, by simpa [Nat.ble_eq] using hpop⟩
  have hv3 : ∀ w ∈ nxt, 3 ≤ nxt.length → _g prev w ∈ _hD := by
    intro w hw hn
    have hpop : _x (Nat.xor full (_g prev w)) ≤ 4 := by
      have hb:=hpop_bound w hw
      omega
    simp only [_hD,List.mem_filter]
    exact ⟨hv2 w hw (by omega), by simpa [Nat.ble_eq] using hpop⟩
  have hp2 : _gx.Pairwise (· < ·) := by
    exact ((_b4 _).filter _).filter _
  have hp3 : _hD.Pairwise (· < ·) := by
    exact hp2.filter _
  change nxt.map (_g prev) ∈ _bQ _gR _gx _hD
  rcases nxt with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,ds⟩⟩⟩⟩
  · simp at hnlen
  · simp only [List.map_cons,List.map_nil]
    exact _h3 _gR _gx _hD _ (hv1 a (by simp))
  · have hab:_g prev a ≤ _g prev b :=
      (List.pairwise_cons.mp _jE).1 b (by simp)
    simp only [List.map_cons,List.map_nil]
    exact _h4 _gR _gx _hD _ _ hp2
      (hv2 a (by simp) (by simp))
      (hv2 b (by simp) (by simp)) hab
  · have hab:_g prev a ≤ _g prev b :=
      (List.pairwise_cons.mp _jE).1 b (by simp)
    have hbc:_g prev b ≤ _g prev c :=
      (List.pairwise_cons.mp (List.pairwise_cons.mp _jE).2).1 c (by simp)
    simp only [List.map_cons,List.map_nil]
    exact _h5 _gR _gx _hD _ _ _ hp3
      (hv3 a (by simp) (by simp))
      (hv3 b (by simp) (by simp))
      (hv3 c (by simp) (by simp)) hab hbc
  · simp only [List.length_cons] at hnle
    omega
def _g6:=_p.2.2.2.2.2.1.1
def _h9:=_p.2.2.2.2.2.1.2
theorem _dT (P:Type) [PartialOrder P] [Fintype P]
    (_d6:∀ x:P,({y:P | ¬ x ≤ y ∧ ¬ y ≤ x}:Set P).ncard≤6)
    (_e:P → P → Prop)
    (lk r t:ℕ) (hr:r≤2) (hlk:_bn lk P)
    (hasPrev:Bool) (_cG:List (List ℕ))
    (_ew:hasPrev=true → 1 ≤ r∧_c (_i P _e (r - 1)) ∈ _cG)
    (st:_bY) (hst:_R P _e r t st)
    (_b0:(_k P _e r (t+1)).length≤16)
    (hcombo_mem:(_G P _e r (t+1)).map (_g (_k P _e r t)) ∈
      _bS none r (_d P 0).ncard st)
    (hl1:_bA r t lk ((_G P _e r (t+1)).map (_g (_k P _e r t)))=true)
    (_kn :
      let prev := _k P _e r t; let nxt := _G P _e r (t + 1)
      let full := (Nat.shiftLeft 1 prev.length) - 1; let _j := nxt.map (_g prev); let sz := _j.length
      (if Nat.beq sz 1 then false
       else if Nat.beq sz 2 then _u (Nat.xor full (Nat.lor (_a _j 0) (_a _j 1))) st.rps
       else !Nat.beq (Nat.lor (Nat.lor (_a _j 0) (_a _j 1)) (_a _j 2)) full ||
         _u (Nat.xor full (Nat.lor (_a _j 0) (_a _j 1))) st.rps ||
         _u (Nat.xor full (Nat.lor (_a _j 0) (_a _j 2))) st.rps ||
         _u (Nat.xor full (Nat.lor (_a _j 1) (_a _j 2))) st.rps)=false)
    (hbadL0 :
      let verts' := _k P _e r (t + 1); let no := _C verts'; let ni := _w verts'
      let s0 := (_d P 0).ncard; let o0 := _a no 0; let o1 := _a no 1
      (if Nat.beq s0 2 then Nat.ble (_x (Nat.xor o0 (Nat.land o0 o1))+(6 - _a ni 1)) 1
       else let o2 := _a no 2
         Nat.ble (_x (Nat.xor o0 (Nat.land o0 o1))+(6 - _a ni 1)) 1 ||
         Nat.ble (_x (Nat.xor o0 (Nat.land o0 o2))+(6 - _a ni 2)) 1 ||
         Nat.ble (_x (Nat.xor o1 (Nat.land o1 o2))+(6 - _a ni 2)) 1)=false)
    (_ke :
      hasPrev=true → 1 ≤ r → r ≤ t+1 →
      let s0 := (_d P 0).ncard
      let s1_st := if t = 0 then 0 else (_d P 1 ∩ _aw P r).ncard
      let _Y := if Nat.beq r 0 then 0 else if Nat.beq r 1 then s0 else s0 + s1_st
      _bw (_ab _Y (_c (_k P _e r (t+1)))) (_f4 _cG)=true) :
    let s0 := (_d P 0).ncard
    let prevPrefs := if hasPrev then _f4 _cG else []
    let _j := (_G P _e r (t + 1)).map (_g (_k P _e r t))
    ∃ _I,
      _du lk r s0 hasPrev prevPrefs none st _j=some _I ∧
      _R P _e r (t + 1) _I := by
  classical
  let prev := _k P _e r t
  let nxt := _G P _e r (t + 1)
  let _j := nxt.map (_g prev)
  let full := (Nat.shiftLeft 1 prev.length) - 1
  have hverts : _k P _e r (t + 1) = prev ++ nxt := by
    rfl
  have _dz : ∀ w ∈ nxt, w ∈ _d P (t + 1) ∩ _aw P r := by
    intro w hw
    change w ∈ _ai (_ak prev _e)
      (_d P (t+1) ∩ _aw P r) at hw
    exact (_aV _ _ _).1 hw
  have hnxt_nodup : nxt.Nodup := by
    change (_ai (_ak prev _e)
      (_d P (t+1) ∩ _aw P r)).Nodup
    exact _ek _ _
  have _eY : ∀ u ∈ prev, ∀ w ∈ nxt, ¬ w ≤ u := by
    intro u hu w hw hwu
    have hu' := (_aF P _e r t u).1 hu
    rcases hu'.1 with ⟨q,hqt,huq⟩
    have hw' := (_dz w hw).1
    rcases lt_or_eq_of_le hwu with hlt | heq
    · have _i8:=_dx P hw' huq hlt
      omega
    · subst u
      have hd := _bD P (show t + 1 ≠ q by omega)
      exact Set.disjoint_left.1 hd hw' huq
  have _eL :
      ∀ i (hi:i < nxt.length) j (hj:j < nxt.length),
        i ≠ j → ¬ nxt[i] ≤ nxt[j] := by
    intro i hi j hj hij
    have hne : nxt[i] ≠ nxt[j] := by
      intro heq
      apply hij
      exact (List.Nodup.getElem_inj_iff hnxt_nodup).1 heq
    have hi' : nxt[i] ∈ _d P (t+1) :=
      (_dz _ (List.getElem_mem hi)).1
    have hj' : nxt[j] ∈ _d P (t+1) :=
      (_dz _ (List.getElem_mem hj)).1
    exact _bZ P (t+1) hi' hj' hne
  have _as : (prev ++ nxt).Nodup := by
    rw [← hverts]
    exact _a7 P _e r (t+1)
  have hprev16 : prev.length ≤ 16 := by
    rw [hverts,List.length_append] at _b0
    omega
  have hfold:=_hr prev nxt _as _eY _d6
  have happend:=_d7 prev nxt _as hprev16 _eY _eL
  have hadd:=_dr
    _fx prev nxt _eY _eL
    st.rps st.pds st.trs st.tds
  have hst' := hst
  change st.depth=t ∧
    st.s1=(if t=0 then 0 else (_d P 1 ∩ _aw P r).ncard) ∧
    st.s2=(if t≤1 then 0 else (_d P 2 ∩ _aw P r).ncard) ∧
    st.prevM=Nat.shiftLeft
      ((Nat.shiftLeft 1 (_G P _e r t).length) - 1)
      (prev.length - (_G P _e r t).length) ∧
    st.below=_c prev∧st.outL=_C prev ∧
    st.incL=_w prev ∧
    _H st.below st.rps st.pds st.trs st.tds
      (fun i j => ∃ (hi:i < prev.length) (hj:j < prev.length),
        ¬ prev[i] ≤ prev[j] ∧ ¬ prev[j] ≤ prev[i]) at hst'
  rcases hst' with ⟨_hN,hs1,hs2,hprevM,_bc,_iR,hinc,_b5⟩
  rw [_bc] at _b5
  have _eW:=_dy
    _eA _g5
    (_cx OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z41
      (_ez OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z40))
    prev nxt _eY _eL st.rps st.pds st.trs st.tds _b5
  let res := _X prev.length full 0 _j
    (_c prev) (_C prev) st.rps st.pds st.trs st.tds
  have hresbelow:res.1=_c (prev ++ nxt):=hadd.1
  have hresout:res.2.1=_C (prev ++ nxt):=hadd.2
  have hresanti :
      _H (_c (prev ++ nxt))
        res.2.2.1 res.2.2.2.1 res.2.2.2.2.1 res.2.2.2.2.2
        (fun i j => ∃ (hi:i < (prev ++ nxt).length)
          (hj:j < (prev ++ nxt).length),
          ¬ (prev ++ nxt)[i]≤(prev ++ nxt)[j] ∧
          ¬ (prev ++ nxt)[j]≤(prev ++ nxt)[i]):=_eW
  have hlencombo : _j.length = nxt.length := by
    simp [_j]
  have hlenlayer : nxt.length = (_d P (t + 1) ∩ _aw P r).ncard := by
    change (_ai (_ak prev _e)
      (_d P (t+1) ∩ _aw P r)).length=_
    exact _au _ _
  have hns1 :
      (if Nat.beq t 0 then _j.length else st.s1) =
        (if t + 1 = 0 then 0 else (_d P 1 ∩ _aw P r).ncard) := by
    rw [hs1,hlencombo,hlenlayer]
    by_cases ht:t=0
    · simp [ht]
    · simp [ht]
  have hns2 :
      (if Nat.beq t 1 then _j.length else st.s2) =
        (if t + 1 ≤ 1 then 0 else (_d P 2 ∩ _aw P r).ncard) := by
    rw [hs2,hlencombo,hlenlayer]
    by_cases ht0:t=0
    · simp [ht0]
    · by_cases ht1:t=1
      · simp [ht1]
      · have ht : ¬ t ≤ 1 := by omega
        have ht' : ¬ t + 1 ≤ 1 := by omega
        simp [ht1,ht,ht']
  have hnewinc :
      (_w (prev ++ nxt)).take prev.length ++
        _j.map (fun m => _x (Nat.xor full m)+(_j.length - 1)) =
      _w (prev ++ nxt) := by
    simpa [_j,full] using happend
  have _bh:_bw _j
      (_bS none r (_d P 0).ncard st)=true :=
    (_dj _ _).2 hcombo_mem
  have hflag :
      (hasPrev && Nat.ble r (t+1) &&
        !_bw
          (_ab
            (if Nat.beq r 0 then 0 else
              if Nat.beq r 1 then (_d P 0).ncard
              else (_d P 0).ncard+st.s1)
            res.1)
          (if hasPrev then _f4 _cG else [])) = false := by
    cases hasPrev with
    | false => simp
    | true =>
      have hr1:1 ≤ r:=(_ew rfl).1
      by_cases hrt:r ≤ t+1
      · have hm:=_ke rfl hr1 hrt
        rw [hs1,hresbelow, ← hverts]
        simp only [Bool.true_eq,if_true]
        rw [hm]
        simp
      · simp [Nat.ble_eq,hrt]
  let _I : _bY := {
    depth:=t+1
    s1:=if Nat.beq t 0 then _j.length else st.s1
    s2:=if Nat.beq t 1 then _j.length else st.s2
    prevM:=Nat.shiftLeft ((Nat.shiftLeft 1 _j.length) - 1) prev.length
    below:=res.1
    outL:=res.2.1
    incL:=_w (prev ++ nxt)
    rps:=res.2.2.1
    pds:=res.2.2.2.1
    trs:=res.2.2.2.2.1
    tds:=res.2.2.2.2.2
  }
  refine ⟨_I, ?_, ?_⟩
  · change _du lk r (_d P 0).ncard hasPrev
      (if hasPrev then _f4 _cG else []) none st _j=some _I
    unfold _du
    rw [_bh]
    simp only [Bool.not_true,Bool.false_eq_true,if_false]
    rw [_hN,hl1]
    simp only [Bool.not_true,Bool.false_eq_true,if_false]
    rw [_bc,_iR,hinc,_m]
    change (match
      _j.foldl (fun acc m => match acc with
        | none => none
        | some il => _a2 (Nat.xor full m) il)
        (some (_w prev)) with
      | none => none
      | some ni0 => _)=some _I
    rw [hfold]
    dsimp only
    rw [_kn]
    simp only [Bool.false_eq_true,if_false]
    change (if
      (if Nat.beq (_d P 0).ncard 2 then
        Nat.ble (_x (Nat.xor (_a res.2.1 0)
          (Nat.land (_a res.2.1 0) (_a res.2.1 1))) +
          (6 - _a ((_w (prev ++ nxt)).take prev.length ++
            _j.map (fun m => _x (Nat.xor full m)+(_j.length - 1))) 1)) 1
      else
        Nat.ble (_x (Nat.xor (_a res.2.1 0)
          (Nat.land (_a res.2.1 0) (_a res.2.1 1))) +
          (6 - _a ((_w (prev ++ nxt)).take prev.length ++
            _j.map (fun m => _x (Nat.xor full m)+(_j.length - 1))) 1)) 1 ||
        Nat.ble (_x (Nat.xor (_a res.2.1 0)
          (Nat.land (_a res.2.1 0) (_a res.2.1 2))) +
          (6 - _a ((_w (prev ++ nxt)).take prev.length ++
            _j.map (fun m => _x (Nat.xor full m)+(_j.length - 1))) 2)) 1 ||
        Nat.ble (_x (Nat.xor (_a res.2.1 1)
          (Nat.land (_a res.2.1 1) (_a res.2.1 2))) +
          (6 - _a ((_w (prev ++ nxt)).take prev.length ++
            _j.map (fun m => _x (Nat.xor full m)+(_j.length - 1))) 2)) 1)
      then none else _)=some _I
    rw [hnewinc,hresout, ← hverts,hbadL0]
    simp only [Bool.false_eq_true,if_false]
    rw [hflag]
    simp only [Bool.false_eq_true,if_false]
    dsimp only [_I]
    rw [hverts, ← hresout]
  · change _R P _e r (t+1) _I
    unfold _R
    dsimp only [_I]
    rw [hns1,hns2,hresbelow,hresout,hlencombo,hverts]
    simp only [List.length_append,Nat.add_sub_cancel_right]
    refine ⟨True.intro,True.intro,True.intro, ?_,
      True.intro,True.intro,True.intro, ?_⟩
    · change Nat.shiftLeft ((Nat.shiftLeft 1 nxt.length) - 1) prev.length =
        Nat.shiftLeft ((Nat.shiftLeft 1 nxt.length) - 1)
          (prev.length+nxt.length - nxt.length)
      rw [Nat.add_sub_cancel_right]
    · simpa only [List.length_append,Nat.add_sub_cancel_right] using hresanti
set_option maxHeartbeats 0 in
theorem _fP (P:Type) [PartialOrder P] [Fintype P]
    (_cK:∀ s:Finset P,(s:Set P).Pairwise (fun a b => ¬ a ≤ b) → s.card≤3)
    (hno4:∀ a b c d:P,
      (¬ a ≤ b ∧ ¬ b ≤ a) → (¬ a ≤ c ∧ ¬ c ≤ a) → (¬ a ≤ d ∧ ¬ d ≤ a) →
      (¬ b ≤ c ∧ ¬ c ≤ b) → (¬ b ≤ d ∧ ¬ d ≤ b) → (¬ c ≤ d ∧ ¬ d ≤ c) → False)
    (_e:P → P → Prop) (r t:ℕ)
    (st:_bY) (hst:_R P _e r t st)
    (_i7:_G P _e r (t+1) ≠ []) :
    let prev := _k P _e r t
    let nxt := _G P _e r (t + 1)
    let n := prev.length
    let full := (Nat.shiftLeft 1 n) - 1
    let _j := nxt.map (_g prev)
    let sz := _j.length
    (if Nat.beq sz 1 then false
     else if Nat.beq sz 2 then
       _u (Nat.xor full (Nat.lor (_a _j 0) (_a _j 1))) st.rps
     else
       !Nat.beq (Nat.lor (Nat.lor (_a _j 0) (_a _j 1)) (_a _j 2)) full ||
       _u (Nat.xor full (Nat.lor (_a _j 0) (_a _j 1))) st.rps ||
       _u (Nat.xor full (Nat.lor (_a _j 0) (_a _j 2))) st.rps ||
       _u (Nat.xor full (Nat.lor (_a _j 1) (_a _j 2))) st.rps) = false := by
  classical
  let prev := _k P _e r t
  let nxt := _G P _e r (t + 1)
  let full := (Nat.shiftLeft 1 prev.length) - 1
  have _b1 (i : ℕ) : full.testBit i = decide (i < prev.length) := by
    simp [full,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one]
  have _dz (w : P) (hw : w ∈ nxt) : w ∈ _d P (t + 1) := by
    change w ∈ _ai (_ak prev _e)
      (_d P (t+1) ∩ _aw P r) at hw
    exact ((_aV _ _ _).mp hw).1
  have _eY (i:ℕ) (hi:i < prev.length) (w:P) (hw:w ∈ nxt) :
      ¬ w ≤ prev[i] := by
    have hx:prev[i] ∈ _cA P t ∩ _aw P r :=
      (_aF P _e r t _).mp (List.getElem_mem hi)
    obtain ⟨q,hqt,hxq⟩:=hx.1
    have hwlayer:=_dz w hw
    intro hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · have _i8:=_dx P hwlayer hxq hlt
      omega
    · have hne : q ≠ t + 1 := by omega
      have hd:=_bD P hne
      have hwq : w ∈ _d P q := by
        rw [heq]
        exact hxq
      exact Set.disjoint_left.mp hd hwq hwlayer
  have _eW (w1 w2:P) (hw1:w1 ∈ nxt) (hw2:w2 ∈ nxt)
      (hne : w1 ≠ w2) : ¬ w1 ≤ w2 ∧ ¬ w2 ≤ w1 := by
    constructor
    · exact _bZ P (t+1) (_dz w1 hw1)
        (_dz w2 hw2) hne
    · exact _bZ P (t+1) (_dz w2 hw2)
        (_dz w1 hw1) hne.symm
  have _cm (i:ℕ) (hi:i < prev.length) (w:P) (hw:w ∈ nxt)
      (hm:(_g prev w).testBit i=false) :
      ¬ prev[i] ≤ w ∧ ¬ w ≤ prev[i] := by
    have hb:=_eY i hi w hw
    have hn : ¬ ∃ hj : i < prev.length, prev[i] < w := by
      simpa [_aI] using hm
    constructor
    · intro hle
      have hne : prev[i] ≠ w := by
        intro he
        apply hb
        rw [← he]
      exact hn ⟨hi,lt_of_le_of_ne hle hne⟩
    · exact hb
  have hget (xs:List ℕ) (i:ℕ) (hi:i < xs.length) :
      _a xs i = xs[i] := by
    induction xs generalizing i with
    | nil => simp at hi
    | cons x xs ih =>
      cases i with
      | zero => rfl
      | succ i =>
        simp only [List.length_cons,Nat.succ_lt_succ_iff] at hi
        simpa [_a] using ih i hi
  obtain ⟨_,_,_,_,_bc,_,_,_b5⟩:=hst
  have hpairs:∀ idx < st.rps.length, ∃ b a,
      b < a∧a < prev.length ∧
      (∃ (hb:b < prev.length) (ha:a < prev.length),
        ¬ prev[b] ≤ prev[a] ∧ ¬ prev[a] ≤ prev[b]) ∧
      _a st.rps idx = Nat.lor (Nat.shiftLeft 1 b) (Nat.shiftLeft 1 a) := by
    intro idx _iO
    have hh:=_b5.2.1 idx _iO
    rw [_bc,_m] at hh
    obtain ⟨b,a,hba,ha,hab,hrp,_⟩:=hh
    exact ⟨b,a,hba,ha,hab,hrp⟩
  have pair_false (w1 w2:P) (hw1:w1 ∈ nxt) (hw2:w2 ∈ nxt)
      (hne:w1 ≠ w2) :
      _u
        (Nat.xor full (Nat.lor (_g prev w1) (_g prev w2)))
        st.rps = false := by
    cases hres:_u
        (Nat.xor full (Nat.lor (_g prev w1) (_g prev w2)))
        st.rps with
    | false => rfl
    | true =>
      obtain ⟨rp,hrp,hland⟩:=(_fK _ _).mp hres
      obtain ⟨idx,_iO,heq⟩:=List.mem_iff_getElem.mp hrp
      obtain ⟨b,a,hba,ha,hab,hr⟩:=hpairs idx _iO
      have hb:b < prev.length:=Nat.lt_trans hba ha
      have hrp_eq : rp = Nat.lor (Nat.shiftLeft 1 b) (Nat.shiftLeft 1 a) := by
        rw [← heq, ← hget st.rps idx _iO]
        exact hr
      rw [hrp_eq] at hland
      have hbits:=((OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z40 b a 0 hba).2 _).mp hland
      have hb1 : (_g prev w1).testBit b = false := by
        have hh:=hbits.1
        simp [Nat.testBit_xor,Nat.testBit_or,_b1,hb] at hh
        exact hh.1
      have hb2 : (_g prev w2).testBit b = false := by
        have hh:=hbits.1
        simp [Nat.testBit_xor,Nat.testBit_or,_b1,hb] at hh
        exact hh.2
      have ha1 : (_g prev w1).testBit a = false := by
        have hh:=hbits.2
        simp [Nat.testBit_xor,Nat.testBit_or,_b1,ha] at hh
        exact hh.1
      have ha2 : (_g prev w2).testBit a = false := by
        have hh:=hbits.2
        simp [Nat.testBit_xor,Nat.testBit_or,_b1,ha] at hh
        exact hh.2
      obtain ⟨_,_,hab1,hab2⟩:=hab
      exact False.elim
        (hno4 prev[b] prev[a] w1 w2
          ⟨hab1,hab2⟩ (_cm b hb w1 hw1 hb1) (_cm b hb w2 hw2 hb2)
          (_cm a ha w1 hw1 ha1) (_cm a ha w2 hw2 ha2)
          (_eW w1 w2 hw1 hw2 hne))
  have hnlen : nxt.length ≤ 3 := by
    have _kd :
        (_d P (t+1) ∩ _aw P r).ncard ≤
          (_d P (t+1)).ncard :=
      Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)
    have _km:=_dk P _cK (t+1)
    change (_ai (_ak prev _e)
      (_d P (t+1) ∩ _aw P r)).length≤3
    rw [_au]
    omega
  have _as : nxt.Nodup := by
    change (_ai (_ak prev _e)
      (_d P (t+1) ∩ _aw P r)).Nodup
    exact _ek _ _
  have _dQ (w1 w2 w3:P)
      (hw1:w1 ∈ nxt) (hw2:w2 ∈ nxt) (hw3:w3 ∈ nxt)
      (h12:w1 ≠ w2) (h13:w1 ≠ w3) (h23:w2 ≠ w3) :
      Nat.lor (Nat.lor (_g prev w1) (_g prev w2))
        (_g prev w3) = full := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi:i < prev.length
    · have hc :
          (_g prev w1).testBit i ||
            (_g prev w2).testBit i ||
            (_g prev w3).testBit i = true := by
        by_contra hh
        have h1 : (_g prev w1).testBit i = false := by
          cases h:(_g prev w1).testBit i with
          | false => rfl
          | true =>
            exfalso
            apply hh
            simp only [h,Bool.true_or]
        have h2 : (_g prev w2).testBit i = false := by
          cases h:(_g prev w2).testBit i with
          | false => rfl
          | true =>
            exfalso
            apply hh
            simp only [h,Bool.or_true,Bool.true_or]
        have h3 : (_g prev w3).testBit i = false := by
          cases h:(_g prev w3).testBit i with
          | false => rfl
          | true =>
            exfalso
            apply hh
            simp [h]
        exact hno4 prev[i] w1 w2 w3
          (_cm i hi w1 hw1 h1) (_cm i hi w2 hw2 h2)
          (_cm i hi w3 hw3 h3) (_eW w1 w2 hw1 hw2 h12)
          (_eW w1 w3 hw1 hw3 h13) (_eW w2 w3 hw2 hw3 h23)
      simpa [Nat.testBit_or,_b1,hi] using hc
    · simp [Nat.testBit_or,_b1,hi,_aI]
  change
    (if Nat.beq (nxt.map (_g prev)).length 1 then false
     else if Nat.beq (nxt.map (_g prev)).length 2 then
       _u (Nat.xor full
         (Nat.lor (_a (nxt.map (_g prev)) 0)
           (_a (nxt.map (_g prev)) 1))) st.rps
     else
       !Nat.beq (Nat.lor
         (Nat.lor (_a (nxt.map (_g prev)) 0)
           (_a (nxt.map (_g prev)) 1))
         (_a (nxt.map (_g prev)) 2)) full ||
       _u (Nat.xor full
         (Nat.lor (_a (nxt.map (_g prev)) 0)
           (_a (nxt.map (_g prev)) 1))) st.rps ||
       _u (Nat.xor full
         (Nat.lor (_a (nxt.map (_g prev)) 0)
           (_a (nxt.map (_g prev)) 2))) st.rps ||
       _u (Nat.xor full
         (Nat.lor (_a (nxt.map (_g prev)) 1)
           (_a (nxt.map (_g prev)) 2))) st.rps)=false
  cases hl:nxt with
  | nil =>
    exact False.elim (_i7 hl)
  | cons w1 rest =>
    cases hr:rest with
    | nil =>
      simp [hl,hr,_a]
    | cons w2 rest2 =>
      cases hs:rest2 with
      | nil =>
        have hw1 : w1 ∈ nxt := by simp [hl, hr, hs]
        have hw2 : w2 ∈ nxt := by simp [hl, hr, hs]
        have h12 : w1 ≠ w2 := by
          have hh:=_as
          simp [hl,hr,hs] at hh
          exact hh
        simpa [hl,hr,hs,_a] using pair_false w1 w2 hw1 hw2 h12
      | cons w3 rest3 =>
        cases hk:rest3 with
        | nil =>
          have hw1 : w1 ∈ nxt := by simp [hl, hr, hs, hk]
          have hw2 : w2 ∈ nxt := by simp [hl, hr, hs, hk]
          have hw3 : w3 ∈ nxt := by simp [hl, hr, hs, hk]
          have h12 : w1 ≠ w2 := by
            have hh:=_as
            simp [hl,hr,hs,hk] at hh
            exact hh.1.1
          have h13 : w1 ≠ w3 := by
            have hh:=_as
            simp [hl,hr,hs,hk] at hh
            exact hh.1.2
          have h23 : w2 ≠ w3 := by
            have hh:=_as
            simp [hl,hr,hs,hk] at hh
            exact hh.2
          have hc:=_dQ w1 w2 w3 hw1 hw2 hw3 h12 h13 h23
          have hp12:=pair_false w1 w2 hw1 hw2 h12
          have hp13:=pair_false w1 w3 hw1 hw3 h13
          have hp23:=pair_false w2 w3 hw2 hw3 h23
          simp only [hl,hr,hs,hk,List.map_cons,List.map_nil]
          change (!Nat.beq
            (Nat.lor (Nat.lor (_g prev w1) (_g prev w2))
              (_g prev w3)) full ||
            _u (Nat.xor full
              (Nat.lor (_g prev w1) (_g prev w2))) st.rps ||
            _u (Nat.xor full
              (Nat.lor (_g prev w1) (_g prev w3))) st.rps ||
            _u (Nat.xor full
              (Nat.lor (_g prev w2) (_g prev w3))) st.rps)=false
          rw [hc,hp12,hp13,hp23]
          simp
        | cons w4 rest4 =>
          simp [hl,hr,hs,hk] at hnlen
          omega
end PB
namespace FC
def _x (m:Nat):Nat :=
 (Nat.land m 1)+(Nat.land (Nat.shiftRight m 1) 1)+(Nat.land (Nat.shiftRight m 2) 1)+(Nat.land (Nat.shiftRight m 3) 1) +
 (Nat.land (Nat.shiftRight m 4) 1)+(Nat.land (Nat.shiftRight m 5) 1)+(Nat.land (Nat.shiftRight m 6) 1)+(Nat.land (Nat.shiftRight m 7) 1) +
 (Nat.land (Nat.shiftRight m 8) 1)+(Nat.land (Nat.shiftRight m 9) 1)+(Nat.land (Nat.shiftRight m 10) 1)+(Nat.land (Nat.shiftRight m 11) 1) +
 (Nat.land (Nat.shiftRight m 12) 1)+(Nat.land (Nat.shiftRight m 13) 1)+(Nat.land (Nat.shiftRight m 14) 1)+(Nat.land (Nat.shiftRight m 15) 1)
def _a:List Nat → Nat → Nat
 | [],_ => 0
 | x :: _,0 => x
 | _ :: xs,i+1 => _a xs i
def _aQ:List Nat → Nat
 | [] => 1
 | x :: xs => Nat.lor (Nat.land x 65535) (Nat.shiftLeft (_aQ xs) 16)
inductive BST where
 | lf:BST
 | nd:BST → Nat → BST → BST
def _cn (k:Nat):BST → Bool
 | BST.lf => false
 | BST.nd l x r =>
  if Nat.beq k x then true
  else if Nat.ble k x then _cn k l
  else _cn k r
def _cD:List BST → Nat → BST
 | [],_ => BST.lf
 | b :: _,0 => b
 | _ :: bs,i+1 => _cD bs i
def _a5 (x:Nat):List Nat → List Nat
 | [] => [x]
 | y :: ys =>
  if Nat.beq x y then y :: ys
  else if Nat.ble x y then x :: y :: ys
  else y :: _a5 x ys
def _ah:List Nat → List Nat
 | [] => []
 | x :: xs => _a5 x (_ah xs)
def _ae (mask:Nat):Nat → List Nat → List (Nat × Nat)
 | _,[] => []
 | i,b :: bs =>
  if Nat.beq (Nat.land (Nat.shiftRight mask i) 1) 1 then
   (i,b) :: _ae mask (i+1) bs
  else _ae mask (i+1) bs
def _db (a ba:Nat):List (Nat × Nat) → Bool
  | [] => true
  | (b,bb) :: rest =>
    (Nat.beq (Nat.land (Nat.shiftRight bb a) 1) 1 ||
     Nat.beq (Nat.land (Nat.shiftRight ba b) 1) 1) &&
    _db a ba rest
def _av:List (Nat × Nat) → Bool
 | [] => true
 | (a,ba) :: rest => _db a ba rest && _av rest
def _E (below:List Nat) (mask:Nat):Bool :=
 _av (_ae mask 0 below)
def _a1:List Nat → Nat → Nat → List Nat
 | [],_,_ => []
 | x :: xs,0,mask => Nat.lor x mask :: xs
 | x :: xs,i+1,mask => x :: _a1 xs i mask
def _c7 (_iZ:Nat):Nat → Nat → List Nat → List Nat
 | 0,_,_ => []
 | rem+1,v,below =>
  Nat.xor (Nat.land (_a below v) _iZ) (Nat.shiftLeft 1 v) ::
   _c7 _iZ rem (v+1) below
def _ac (below:List Nat):Nat → Nat → List Nat → List Nat
 | 0,_,acc => acc
 | rem+1,v,acc =>
  let mv  := Nat.xor (_a below v) (Nat.shiftLeft 1 v)
  let mv1 := Nat.xor (_a below (v - 1)) (Nat.shiftLeft 1 (v - 1))
  let acc' := if Nat.beq mv mv1 then _a1 acc v (Nat.shiftLeft 1 (v - 1)) else acc
  _ac below rem (v+1) acc'
def _ay (rB s0 s1 s2 _f:Nat) (below:List Nat):List Nat :=
 let _iZ := (Nat.shiftLeft 1 _f) - 1
 let req0 := _c7 _iZ _f 0 below
 let req1 := if Nat.ble 2 _f then _a1 req0 1 1 else req0
 let req2 := if Nat.beq s0 3 && Nat.ble 3 _f then _a1 req1 2 2 else req1
 let req3 := if Nat.ble 1 rB then
  let lim1 := if Nat.ble _f (s0 + s1) then _f else s0 + s1
  _ac below (lim1 - (s0+1)) (s0+1) req2
 else req2
 if Nat.ble 2 rB then
  let lim2 := if Nat.ble _f (s0 + s1 + s2) then _f else s0 + s1 + s2
  _ac below (lim2 - (s0+s1+1)) (s0+s1+1) req3
 else req3
def _aR (useSlack:Bool) (full _f u:Nat) (below _s _aH incL:List Nat) :
    Nat → Nat → List Nat → List Nat
  | 0,_,req => req
  | rem+1,v,req =>
    let req' :=
      if Nat.beq u v || Nat.beq (Nat.land (Nat.shiftRight (_a below v) u) 1) 1 then req
      else
        let dm := Nat.land (_a _s v) (Nat.xor full (_a _s u))
        let dp := Nat.land (_a _aH u) (Nat.xor full (_a _aH v))
        let slV := if useSlack then 6 - _a incL v else 0
        let bad := Nat.ble (_x dm + _x dp + slV) 1 ||
                   (Nat.beq slV 0 && Nat.beq dm 0 && _E below dp) ||
                   (Nat.beq slV 0 && Nat.beq dp 0 && _E below dm)
        if bad then _a1 req u (Nat.shiftLeft 1 v) else req
    _aR useSlack full _f u below _s _aH incL rem (v+1) req'
def _ad (useSlack:Bool) (full _f:Nat) (below _s _aH incL:List Nat) :
  Nat → Nat → List Nat → List Nat
 | 0,_,req => req
 | rem+1,u,req =>
  let req' := _aR useSlack full _f u below _s _aH incL _f 0 req
  _ad useSlack full _f below _s _aH incL rem (u+1) req'
def _f9 (v:Nat):List (List Nat) → List (List Nat)
 | [] => []
 | p :: ps => (v :: p) :: _f9 v ps
def _dY (b:Nat) (req:List Nat) (_A:Nat)
  (recFn:Nat → List (List Nat)):Nat → Nat → List (List Nat)
 | 0,_ => []
 | rem+1,v =>
  let rv := _a req v
  let rest := _dY b req _A recFn rem (v + 1)
  if Nat.beq (Nat.land (Nat.shiftRight _A v) 1) 0 && Nat.beq (Nat.land _A rv) rv then
   _f9 v (recFn (Nat.lor _A (Nat.shiftLeft 1 v))) ++ rest
  else rest
def _aT:Nat → Nat → List Nat → Nat → List (List Nat)
 | 0,_,_,_ => [[]]
 | fuel+1,b,req,_A => _dY b req _A (_aT fuel b req) b 0
def _aY (_Y _cN:Nat):Nat → List Nat → List Nat
 | _,[] => []
 | v,bv :: bs =>
  if Nat.ble (v+1) _Y || !Nat.beq (Nat.land bv _cN) _cN then
   v :: _aY _Y _cN (v+1) bs
  else _aY _Y _cN (v+1) bs
def _bl (bv:Nat):Nat → List Nat → Nat → Nat
 | _,[],acc => acc
 | idx,_jB :: rest,acc =>
  let acc' := if Nat.beq (Nat.land (Nat.shiftRight bv _jB) 1) 1 then
   Nat.lor acc (Nat.shiftLeft 1 idx)
  else acc
  _bl bv (idx+1) rest acc'
def _eZ (below keep:List Nat):List Nat → List Nat
 | [] => []
 | _kb :: rest => _bl (_a below _kb) 0 keep 0 :: _eZ below keep rest
def _ab (_Y:Nat) (below:List Nat):List Nat :=
 let _cN := (Nat.shiftLeft 1 _Y) - 1
 let keep := _aY _Y _cN 0 below
 _eZ below keep keep
def _bO (origDone curDone:Nat):Nat → List Nat → Nat
 | _,[] => curDone
 | i,b :: bs =>
  let reqI := Nat.xor b (Nat.shiftLeft 1 i)
  let curDone' := if Nat.beq (Nat.land reqI origDone) reqI then Nat.lor curDone (Nat.shiftLeft 1 i) else curDone
  _bO origDone curDone' (i+1) bs
def _bo:Nat → Nat → List Nat → Nat
 | 0,done,_ => done
 | k+1,done,below => _bo k (_bO done done 0 below) below
def _b2 (t:Nat) (below:List Nat):List Nat :=
 let done := _bo (t + 1) 0 below
 below.take (_x done)
def _cE (b:List Nat):Nat → List BST → Bool
 | _,[] => true
 | done,bst :: rest =>
  let done' := _bO done done 0 b
  let hp := b.take (_x done')
  _cn (_aQ hp) bst && _cE b done' rest
def _bK (survBST:BST) (prefBSTs:List BST):List (List Nat) → Bool
 | [] => true
 | b :: bs =>
  _cn (_aQ b) survBST &&
  _cE b 0 prefBSTs &&
  _bK survBST prefBSTs bs
def _gs (survBST:BST) (prefBSTs:List BST) (_bR:List (List Nat)):Bool :=
 Nat.beq prefBSTs.length 16 && _bK survBST prefBSTs _bR
def _dX (leafKind inc0 inc1:Nat):Bool :=
 if Nat.beq leafKind 3 then Nat.ble inc0 3 && Nat.ble inc1 3
 else if Nat.beq leafKind 4 then Nat.ble inc0 4 && Nat.ble inc1 4 && (Nat.ble 4 inc0 || Nat.ble 4 inc1)
 else if Nat.beq leafKind 5 then Nat.ble 5 inc0 || Nat.ble 5 inc1
 else true
def _d9:List Nat → Bool
 | [] => true
 | m :: ms => !Nat.beq (Nat.land m 3) 3 && _d9 ms
def _g7:List Nat → Bool
 | [] => false
 | m :: ms => Nat.beq (Nat.land m 3) 3 || _g7 ms
def _bA (rB depth leafKind:Nat) (_j:List Nat):Bool :=
 if Nat.beq rB 0 || !Nat.beq depth 0 || Nat.beq leafKind 0 then true
 else
  let sz := _j.length
  if Nat.beq leafKind 1 then Nat.ble sz 2
  else if Nat.beq leafKind 2 then Nat.beq sz 3 && _d9 _j
  else Nat.beq sz 3 && _g7 _j
def _a0:Nat → List Nat → List Nat
 | _,[] => []
 | i,b :: bs => Nat.xor b (Nat.shiftLeft 1 i) :: _a0 (i+1) bs
def _cH (full x ltx outx:Nat) (below _s outL:List Nat):Nat → Nat → Bool
  | 0,_ => false
  | rem+1,y =>
    if Nat.beq ltx (_a _s y) &&
       _E below (Nat.land outx (Nat.xor full (_a outL y))) &&
       _E below (Nat.land (_a outL y) (Nat.xor full outx)) then true
    else _cH full x ltx outx below _s outL rem (y+1)
def _ci (full _f:Nat) (below _s outL:List Nat):Nat → Nat → Bool
 | 0,_ => false
 | rem+1,x =>
  if _cH full x (_a _s x) (_a outL x) below _s outL (_f - (x+1)) (x+1) then true
  else _ci full _f below _s outL rem (x+1)
def _cI (full x ltx outx:Nat) (below _s outL incL:List Nat):Nat → Nat → Bool
  | 0,_ => false
  | rem+1,y =>
    if Nat.beq (_a incL y) 6 &&
       Nat.beq outx (_a outL y) &&
       _E below (Nat.land ltx (Nat.xor full (_a _s y))) &&
       _E below (Nat.land (_a _s y) (Nat.xor full ltx)) then true
    else _cI full x ltx outx below _s outL incL rem (y+1)
def _bv (full n:Nat) (below _s outL incL:List Nat):Nat → Nat → Bool
  | 0,_ => false
  | rem+1,x =>
    if Nat.beq (_a incL x) 6 &&
       _cI full x (_a _s x) (_a outL x) below _s outL incL (n - (x+1)) (x+1) then true
    else _bv full n below _s outL incL rem (x+1)
def _bj (sm:Nat):Nat → List Nat → Bool
 | _,[] => true
 | w,ltw :: rest =>
  (if Nat.beq (Nat.land (Nat.shiftRight sm w) 1) 1 then true else Nat.beq (Nat.land ltw sm) sm) &&
  _bj sm (w+1) rest
def _bJ (n:Nat) (_s:List Nat):Nat → Nat → Bool
 | 0,_ => false
 | rem+1,sm =>
  if Nat.ble (_x sm+1) n && _bj sm 0 _s then true
  else _bJ n _s rem (sm+1)
def _ca (t:Nat):Nat → Nat → List Nat
 | 0,_ => []
 | rem+1,i =>
  if Nat.beq (Nat.land (Nat.shiftRight t i) 1) 1 then i :: _ca t rem (i+1)
  else _ca t rem (i+1)
def _g8 (k:Nat) (_s outL:List Nat):List Nat → Bool
 | [] => false
 | c :: cs =>
  Nat.beq (Nat.land (Nat.shiftRight (_a _s c) k) 1) 1 ||
  Nat.beq (Nat.land (Nat.shiftRight (_a outL c) k) 1) 1 ||
  _g8 k _s outL cs
def _dc (a k:Nat) (arr:List Nat):List Nat → Bool
 | [] => false
 | b :: bs =>
  (!Nat.beq b a && Nat.beq (Nat.land (Nat.shiftRight (_a arr b) k) 1) 0) ||
  _dc a k arr bs
def _b3 (k:Nat) (_s outL arr tEls:List Nat):List Nat → Bool
  | [] => false
  | a :: as_ =>
    (Nat.beq (Nat.land (Nat.shiftRight (_a _s a) k) 1) 0 &&
     Nat.beq (Nat.land (Nat.shiftRight (_a outL a) k) 1) 0 &&
     _dc a k arr tEls) ||
    _b3 k _s outL arr tEls as_
def _bm (t:Nat) (_s outL arr tEls:List Nat):Nat → Nat → Bool
  | 0,_ => false
  | rem+1,k =>
    if Nat.beq (Nat.land (Nat.shiftRight t k) 1) 0 &&
       _g8 k _s outL tEls &&
       _b3 k _s outL arr tEls tEls then true
    else _bm t _s outL arr tEls rem (k+1)
def _co (n _f _o:Nat) (_s outL:List Nat):List Nat → Bool
 | [] => false
 | t :: ts =>
  if !Nat.beq (Nat.land t _o) t then _co n _f _o _s outL ts
  else
   let tEls := _ca t _f 0
   let hasLt := _bm t _s outL _s tEls n 0
   let hasGt := _bm t _s outL outL tEls n 0
   if !(hasLt && hasGt) then true
   else _co n _f _o _s outL ts
def _ao (leafKind rB s0 s1 s2:Nat) (below outL incL trs:List Nat) :
    Option (List (List Nat)) :=
  if (Nat.beq leafKind 3 || Nat.beq leafKind 4 || Nat.beq leafKind 5) &&
     !_dX leafKind (_a incL 0) (_a incL 1) then none
  else
    let n := below.length
    let _f := if Nat.beq rB 0 then s0 else if Nat.beq rB 1 then s0 + s1 else s0 + s1 + s2
    let full := (Nat.shiftLeft 1 n) - 1
    let _o := (Nat.shiftLeft 1 _f) - 1
    let _s := _a0 0 below
    if _ci full _f below _s outL _f 0 then none
    else if _bv full n below _s outL incL n 0 then none
    else if _bJ n _s _o 1 then none
    else if _co n _f _o _s outL trs then none
    else
      let req0 := _ay rB s0 s1 s2 _f below
      let fullReq := _ad false full _f below _s outL incL _f 0 req0
      let gps := _aT _f _f fullReq 0
      if gps.isEmpty then none else some gps
def _aA (_A:Nat):Nat → List Nat → Option Nat
 | _,[] => none
 | v,rv :: rvs =>
  if Nat.beq (Nat.land (Nat.shiftRight _A v) 1) 0 && Nat.beq (Nat.land _A rv) rv then
   some v
  else _aA _A (v+1) rvs
def _dl:Nat → Nat → List Nat → Bool
 | 0,_,_ => true
 | rem+1,_A,req =>
  match _aA _A 0 req with
  | none => false
  | some v => _dl rem (Nat.lor _A (Nat.shiftLeft 1 v)) req
def _dA (leafKind rB ndepth s0 s1 s2:Nat) (nb no ni:List Nat):Bool :=
 if Nat.beq leafKind 3 && (Nat.ble 4 (_a ni 0) || Nat.ble 4 (_a ni 1)) then true
 else if Nat.beq leafKind 4 && (Nat.ble 5 (_a ni 0) || Nat.ble 5 (_a ni 1)) then true
 else
  let n := nb.length
  let full := (Nat.shiftLeft 1 n) - 1
  let _s := _a0 0 nb
  if _bv full n nb _s no ni n 0 then true
  else if Nat.ble rB ndepth then
   let _f := if Nat.beq rB 0 then s0 else if Nat.beq rB 1 then s0 + s1 else s0 + s1 + s2
   let req0 := _ay rB s0 s1 s2 _f nb
   let fullReqM := _ad true full _f nb _s no ni _f 0 req0
   !_dl _f 0 fullReqM
  else false
structure _gt where
 mask:Nat
 isBCol:Bool
 w:Nat
 preds:List (Nat × Nat × Nat)
def _cU (target:Nat):Nat → List (Nat × Nat) → (Nat × Nat)
 | _,[] => (0,0)
 | off,(m,w) :: rest =>
  if Nat.beq m target then (off,w) else _cU target (off+1) rest
def _dm (D:Nat) (wHist:List (Nat × Nat)) :
  Nat → List Nat → Nat → List (Nat × Nat × Nat) → (Nat × List (Nat × Nat × Nat))
 | _,[],wA,acc => (wA,acc)
 | z,outZ :: os,wA,acc =>
  let zBit := Nat.shiftLeft 1 z
  if !Nat.beq (Nat.land D zBit) 0 && Nat.beq (Nat.land D outZ) 0 then
   let pd := Nat.xor D zBit
   let (off, wz) := _cU pd 0 wHist
   _dm D wHist (z+1) os (wA+wz) ((off,z,wz) :: acc)
  else
   _dm D wHist (z+1) os wA acc
def _bs (_o:Nat) (outL:List Nat) :
  List Nat → List (Nat × Nat) → List _gt → List _gt
 | [],_,acc => acc.reverse
 | D :: ds,wHist,acc =>
  let (wD, preds) := _dm D wHist 0 outL 0 []
  let isBC := Nat.beq (Nat.land D _o) _o
  _bs _o outL ds ((D,wD) :: wHist)
   ({ mask:=D,isBCol:=isBC,w:=wD,preds:=preds } :: acc)
def _Z (D z:Nat):List (Nat × Nat × Nat) → Nat → Nat
 | [],acc => acc
 | (u,vBit,w3) :: ps,acc =>
  let acc' := if Nat.beq u z && Nat.beq (Nat.land D vBit) 0 then acc + w3 else acc
  _Z D z ps acc'
def _aC (D:Nat) (prs:List (Nat × Nat × Nat)) (phiHist:List Nat) :
  List (Nat × Nat × Nat) → Nat → Nat
 | [],pA => pA
 | (off,z,wz) :: ps,pA =>
  let phz := _a phiHist off
  let ew := _Z D z prs 0
  _aC D prs phiHist ps (pA+phz+wz * ew)
def _cy (mode:Nat) (prs:List (Nat × Nat × Nat)) :
  List _gt → List Nat → Bool
 | [],_ => true
 | pd :: rest,phiHist =>
  let pD := _aC pd.mask prs phiHist pd.preds 0
  let ok :=
   if !pd.isBCol then true
   else if Nat.beq mode 0 then Nat.ble pD (2 * pd.w)
   else if Nat.beq mode 1 then Nat.ble pd.w pD
   else Nat.ble pd.w pD && Nat.ble pD (2 * pd.w)
  ok && _cy mode prs rest (pD :: phiHist)
def _e0 (twoW:Nat) (prs:List (Nat × Nat × Nat)) :
  List _gt → List Nat → Bool
 | [],_ => true
 | pd :: rest,phiHist =>
  let pD := _aC pd.mask prs phiHist pd.preds 0
  let ok := if !pd.isBCol then true else Nat.ble pD (twoW * pd.w)
  ok && _e0 twoW prs rest (pD :: phiHist)
def _q (_dg:List _gt) (x y mode:Nat):Bool :=
 _cy mode [(x,Nat.shiftLeft 1 y,3)] _dg [0]
def _aN:Nat → Nat → List Nat → (List Nat × Nat)
 | 0,s,acc => (acc.reverse,s)
 | k+1,s,acc => _aN k (Nat.shiftRight s 16) (Nat.land s 65535 :: acc)
def _W (_f n:Nat) (below:List Nat) (_dg:List _gt) :
    List Nat → Option (List (Nat × Nat))
  | [] => some []
  | w :: ws =>
    let x := Nat.land w 15
    let y := Nat.land (Nat.shiftRight w 4) 15
    let dir := Nat.land (Nat.shiftRight w 8) 15
    if !(Nat.ble (x+1) _f && Nat.ble _f y && Nat.ble (y+1) n) then none
    else if Nat.beq (Nat.land (Nat.shiftRight (_a below y) x) 1) 1 ||
            Nat.beq (Nat.land (Nat.shiftRight (_a below x) y) 1) 1 then none
    else if !(Nat.beq dir 0 || Nat.beq dir 1) then none
    else if !_q _dg x y dir then none
    else match _W _f n below _dg ws with
      | none => none
      | some rest => some ((if Nat.beq dir 1 then (x,y) else (y,x)) :: rest)
def _ip (v:Nat):List Nat → Bool
 | [] => false
 | x :: xs => if Nat.beq x v then true else _ip v xs
def _v (u v:Nat):List Nat → Bool
 | [] => false
 | x :: xs =>
  if Nat.beq x u then _ip v xs
  else if Nat.beq x v then false
  else _v u v xs
def _cv (u v:Nat):List (Nat × Nat) → Bool
 | [] => false
 | (a,b) :: rest => if Nat.beq u a && Nat.beq v b then true else _cv u v rest
def _O (perm:List Nat) (below:List Nat) (_M:List (Nat × Nat)) :
  List Nat → Nat → List (Nat × Nat × Nat) → Option (Nat × List (Nat × Nat × Nat))
 | [],sumW,acc => if Nat.ble 1 sumW then some (sumW,acc) else none
 | [_],_,_ => none
 | _gU :: w :: rest,sumW,acc =>
  let u := Nat.land _gU 15
  let v := Nat.land (Nat.shiftRight _gU 4) 15
  let _cP := _v u v perm &&
   Nat.beq (Nat.land (Nat.shiftRight (_a below v) u) 1) 0
  if !(_cP || _cv u v _M) || Nat.beq w 0 then none
  else _O perm below _M rest (sumW+w) ((u,Nat.shiftLeft 1 v,3 * w) :: acc)
def _az (below:List Nat) (_dg:List _gt)
  (_M:List (Nat × Nat)):List (List Nat) → Nat → Bool
 | [],_ => true
 | perm :: _hZ,s =>
  let kW := Nat.land s 65535
  let s := Nat.shiftRight s 16
  let (_dZ, s') := _aN (2 * kW) s []
  match _O perm below _M _dZ 0 [] with
  | none => false
  | some (sumW,prs) =>
   _e0 (2 * sumW) prs _dg [0] &&
   _az below _dg _M _hZ s'
def _aE (rB s0 s1 s2:Nat) (below outL incL pds tds:List Nat)
    (gps:List (List Nat)) (c:Nat):Option Bool :=
  if Nat.beq c 0 then some false
  else
    let n := below.length
    let _f := if Nat.beq rB 0 then s0 else if Nat.beq rB 1 then s0 + s1 else s0 + s1 + s2
    let _o := (Nat.shiftLeft 1 _f) - 1
    let full := (Nat.shiftLeft 1 n) - 1
    let dlist := match _ah (0 :: (below ++ pds ++ tds)) with
      | _ :: ds => ds
      | [] => []
    let _dg := _bs _o outL dlist [(0, 1)] []
    let tag := Nat.land c 15
    if Nat.beq tag 1 then
      let x := Nat.land (Nat.shiftRight c 4) 15
      let y := Nat.land (Nat.shiftRight c 8) 15
      if !(Nat.ble (x+1) _f && Nat.ble _f y && Nat.ble (y+1) n) then none
      else if Nat.beq (Nat.land (Nat.shiftRight (_a below y) x) 1) 1 ||
              Nat.beq (Nat.land (Nat.shiftRight (_a below x) y) 1) 1 then none
      else if _q _dg x y 2 then some true else none
    else if Nat.beq tag 2 then
      let x := Nat.land (Nat.shiftRight c 4) 15
      let y := Nat.land (Nat.shiftRight c 8) 15
      let dir := Nat.land (Nat.shiftRight c 12) 15
      if !(Nat.ble (x+1) _f && Nat.ble _f y && Nat.ble (y+1) n) then none
      else if Nat.beq (Nat.land (Nat.shiftRight (_a below y) x) 1) 1 ||
              Nat.beq (Nat.land (Nat.shiftRight (_a below x) y) 1) 1 then none
      else if !(Nat.beq dir 0 || Nat.beq dir 1) then none
      else if !_q _dg x y dir then none
      else
        let (u, v) := if Nat.beq dir 1 then (x, y) else (y, x)
        let _h1 := Nat.xor (_a below u) (Nat.shiftLeft 1 u)
        let _h2 := Nat.xor (_a below v) (Nat.shiftLeft 1 v)
        let dm := Nat.land _h2 (Nat.xor full _h1)
        let dp := Nat.land (_a outL u) (Nat.xor full (_a outL v))
        let slack := if Nat.ble (v + 1) _f then 0 else 6 - _a incL v
        let _jC := Nat.ble (_x dm + _x dp + slack) 1 ||
                      (Nat.beq slack 0 && Nat.beq dm 0 && _E below dp)
        if _jC then some true else none
    else if Nat.beq tag 3 then
      let s := Nat.shiftRight c 16
      let kF := Nat.land s 65535
      let s := Nat.shiftRight s 16
      let (_gV, s') := _aN kF s []
      match _W _f n below _dg _gV with
      | none => none
      | some _M =>
        if _az below _dg _M gps s' then some true else none
    else none
def _a2 (im:Nat):List Nat → Option (List Nat)
  | [] => some []
  | c :: cs =>
    let c' := c + Nat.land im 1
    if Nat.ble 7 c' then none
    else match _a2 (Nat.shiftRight im 1) cs with
      | none => none
      | some rs => some (c' :: rs)
def _cV (full:Nat):List Nat → List Nat → Option (List Nat)
 | [],il => some il
 | m :: ms,il =>
  match _a2 (Nat.xor full m) il with
  | none => none
  | some il' => _cV full ms il'
def _cj (full addSz:Nat):List Nat → List Nat
 | [] => []
 | m :: ms => (_x (Nat.xor full m)+addSz) :: _cj full addSz ms
def _bp (m bit:Nat):List Nat → List Nat
 | [] => []
 | o :: os =>
  let o' := if Nat.beq (Nat.land m 1) 1 then Nat.lor o bit else o
  o' :: _bp (Nat.shiftRight m 1) bit os
def _aD (pa bit mv im:Nat):List Nat → List Nat → (List Nat × List Nat)
 | [],_ => ([],[])
 | _,[] => ([],[])
 | rp :: rps,pd :: pds =>
  let (_gP, _gQ) := _aD pa bit mv im rps pds
  if Nat.beq (Nat.land rp pa) pa && Nat.ble rp (2 * pa) && Nat.beq (Nat.land im rp) rp then
   (Nat.lor rp bit :: _gP,Nat.lor pd mv :: _gQ)
  else (_gP,_gQ)
def _L (bit mv im:Nat) :
  Nat → List Nat → List Nat → List Nat → List Nat → List Nat →
  (List Nat × List Nat × List Nat × List Nat)
 | _,[],rps,pds,trs,tds => (rps,pds,trs,tds)
 | a,ba :: bs,rps,pds,trs,tds =>
  if Nat.beq (Nat.land (Nat.shiftRight im a) 1) 0 then
   _L bit mv im (a+1) bs rps pds trs tds
  else
   let pa := Nat.shiftLeft 1 a
   let (_kg, _jb) := _aD pa bit mv im rps pds
   _L bit mv im (a+1) bs
    (Nat.lor pa bit :: rps) (Nat.lor ba mv :: pds) (_kg ++ trs) (_jb ++ tds)
def _X (n full:Nat) :
  Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Nat →
  (List Nat × List Nat × List Nat × List Nat × List Nat × List Nat)
 | _,[],nb,no,rps,pds,trs,tds => (nb,no,rps,pds,trs,tds)
 | r,m :: ms,nb,no,rps,pds,trs,tds =>
  let vid := n + r
  let bit := Nat.shiftLeft 1 vid
  let mv := Nat.lor m bit
  let im := Nat.lor (Nat.xor full m) (Nat.shiftLeft ((Nat.shiftLeft 1 r) - 1) n)
  let (rps', pds', trs', tds') := _L bit mv im 0 nb rps pds trs tds
  let no' := _bp m bit (no.take n) ++ (no.drop n) ++ [0]
  let nb' := nb ++ [mv]
  _X n full (r+1) ms nb' no' rps' pds' trs' tds'
def _u (rem:Nat):List Nat → Bool
 | [] => false
 | rp :: rps => if Nat.beq (Nat.land rem rp) rp then true else _u rem rps
def _dd (m:Nat):List Nat → Bool
 | [] => true
 | t :: ts => if Nat.beq (Nat.land m t) 0 then false else _dd m ts
def _aj (full _N prevM brM:Nat) (trs:List Nat):List Nat → List Nat → List Nat
  | [],acc => acc
  | m :: ms,acc =>
    if !Nat.beq (Nat.land m prevM) 0 &&
       Nat.beq (Nat.land m _N) _N &&
       (Nat.beq brM 0 || !Nat.beq (Nat.land m brM) brM) &&
       Nat.ble (_x (Nat.xor full m)) 6 &&
       _dd m trs then
      _aj full _N prevM brM trs ms (m :: acc)
    else _aj full _N prevM brM trs ms acc
def _Q (full cap:Nat):List Nat → List Nat
 | [] => []
 | m :: ms =>
  if Nat.ble (_x (Nat.xor full m)) cap then m :: _Q full cap ms
  else _Q full cap ms
def _ga:List Nat → List (List Nat)
 | [] => []
 | a :: as_ => [a] :: _ga as_
def _dB (a:Nat):List Nat → List (List Nat)
 | [] => []
 | b :: bs => [a,b] :: _dB a bs
def _bB:List Nat → List (List Nat)
 | [] => []
 | a :: as_ => _dB a (a :: as_) ++ _bB as_
def _cW (full a b:Nat):List Nat → List (List Nat)
 | [] => []
 | c :: cs =>
  if Nat.beq (Nat.lor (Nat.lor a b) c) full then [a,b,c] :: _cW full a b cs
  else _cW full a b cs
def _bd (full a:Nat):List Nat → List (List Nat)
 | [] => []
 | b :: bs => _cW full a b (b :: bs) ++ _bd full a bs
def _bg (full:Nat):List Nat → List (List Nat)
 | [] => []
 | a :: as_ => _bd full a (a :: as_) ++ _bg full as_
def _bQ (full:Nat) (_gR _gx _hD:List Nat):List (List Nat) :=
 _ga _gR ++ _bB _gx ++ _bg full _hD
def _y:Nat → List Nat → Nat → Nat
 | _,[],acc => acc
 | i,c :: cs,acc =>
  let acc' := if Nat.beq c 6 then Nat.lor acc (Nat.shiftLeft 1 i) else acc
  _y (i+1) cs acc'
structure _V where
 leafKind:Nat
 rB:Nat
 s0:Nat
 hasPrev:Bool
 prevSurvsBST:BST
 prevPrefsBSTs:List BST
structure _K where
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
def _bW:List Nat → List Nat → Bool
 | [],[] => true
 | x :: xs,y :: ys => Nat.beq x y && _bW xs ys
 | _,_ => false
def _ck:List (List Nat) → List (List Nat) → Bool
 | [],[] => true
 | x :: xs,y :: ys => _bW x y && _ck xs ys
 | _,_ => false
def _iS (a b:_K):Bool :=
 Nat.beq a.depth b.depth && Nat.beq a.s1 b.s1 && Nat.beq a.s2 b.s2 && Nat.beq a.prevM b.prevM &&
 _bW a.below b.below && _bW a.outL b.outL && _bW a.incL b.incL &&
 _bW a.rps b.rps && _bW a.pds b.pds && _bW a.trs b.trs && _bW a.tds b.tds
def _hn:List (_K × List (List Nat)) → List (_K × List (List Nat)) → Bool
 | [],[] => true
 | (s1,c1) :: r1,(s2,c2) :: r2 => _iS s1 s2 && _ck c1 c2 && _hn r1 r2
 | _,_ => false
def _al (cfg:_V) (st:_K):List (List Nat) :=
 let n := st.below.length
 let full := (Nat.shiftLeft 1 n) - 1
 let _a6 := if Nat.beq cfg.rB 0 then cfg.s0 else if Nat.beq cfg.rB 1 then cfg.s0 + st.s1 else cfg.s0 + st.s1 + st.s2
 let brM := if Nat.ble (cfg.rB + 1) st.depth then (Nat.shiftLeft 1 _a6) - 1 else 0
 let _N := _y 0 st.incL 0
 let cand0 := _aj full _N st.prevM brM st.trs st.below []
 let cand1 := _aj full _N st.prevM brM st.trs st.pds cand0
 let cand2 := _aj full _N st.prevM brM st.trs st.tds cand1
 let _gR := _ah cand2
 let _gx := _Q full 5 _gR
 let _hD := _Q full 4 _gx
 _bQ full _gR _gx _hD
def _aB (cfg:_V) (depth s1 s2:Nat)
  (below outL incL pds trs tds:List Nat)
  (tape:List Nat) (_g9:List (List Nat)):Option (List Nat × List (List Nat)) :=
 if Nat.ble (depth+1) cfg.rB || Nat.beq depth 0 then some (tape,_g9)
 else
  let _Y := if Nat.beq cfg.rB 0 then 0 else if Nat.beq cfg.rB 1 then cfg.s0 else cfg.s0 + s1
  if cfg.hasPrev && !_cn (_aQ (_ab _Y below)) cfg.prevSurvsBST then
   some (tape,_g9)
  else
   match _ao cfg.leafKind cfg.rB cfg.s0 s1 s2 below outL incL trs with
   | none => some (tape,_g9)
   | some gps =>
    match tape with
    | [] => none
    | c :: _ji =>
     match _aE cfg.rB cfg.s0 s1 s2 below outL incL pds tds gps c with
     | none => none
     | some true => some (_ji,_g9)
     | some false => some (_ji,below :: _g9)
def _t (cfg:_V) :
    Nat → List (_K × List (List Nat)) → List Nat → List (List Nat) →
    Option (List (_K × List (List Nat)) × List Nat × List (List Nat))
  | 0,stack,tape,_bR => some (stack,tape,_bR)
  | _+1,[],tape,_bR => some ([],tape,_bR)
  | steps+1,(_,[]) :: stackRest,tape,_bR =>
    _t cfg steps stackRest tape _bR
  | steps+1,(st,_j :: cRest) :: stackRest,tape,_bR =>
    if !_bA cfg.rB st.depth cfg.leafKind _j then
      _t cfg steps ((st,cRest) :: stackRest) tape _bR
    else
      let n := st.below.length
      let full := (Nat.shiftLeft 1 n) - 1
      let sz := _j.length
      match _cV full _j st.incL with
      | none => _t cfg steps ((st,cRest) :: stackRest) tape _bR
      | some ni0 =>
        let _iN :=
          if Nat.beq sz 1 then false
          else if Nat.beq sz 2 then
            _u (Nat.xor full (Nat.lor (_a _j 0) (_a _j 1))) st.rps
          else
            !Nat.beq (Nat.lor (Nat.lor (_a _j 0) (_a _j 1)) (_a _j 2)) full ||
            _u (Nat.xor full (Nat.lor (_a _j 0) (_a _j 1))) st.rps ||
            _u (Nat.xor full (Nat.lor (_a _j 0) (_a _j 2))) st.rps ||
            _u (Nat.xor full (Nat.lor (_a _j 1) (_a _j 2))) st.rps
        if _iN then
          _t cfg steps ((st,cRest) :: stackRest) tape _bR
        else
          let (nb, no, nrps, npds, ntrs, ntds) :=
            _X n full 0 _j st.below st.outL st.rps st.pds st.trs st.tds
          let ni := ni0 ++ _cj full (sz - 1) _j
          let o0 := _a no 0
          let o1 := _a no 1
          let _jd := if Nat.beq cfg.s0 2 then
            Nat.ble (_x (Nat.xor o0 (Nat.land o0 o1))+(6 - _a ni 1)) 1
          else
            let o2 := _a no 2
            Nat.ble (_x (Nat.xor o0 (Nat.land o0 o1))+(6 - _a ni 1)) 1 ||
            Nat.ble (_x (Nat.xor o0 (Nat.land o0 o2))+(6 - _a ni 2)) 1 ||
            Nat.ble (_x (Nat.xor o1 (Nat.land o1 o2))+(6 - _a ni 2)) 1
          if _jd then
            _t cfg steps ((st,cRest) :: stackRest) tape _bR
          else
            let ndepth := st.depth + 1
            let ns1 := if Nat.beq st.depth 0 then sz else st.s1
            let ns2 := if Nat.beq st.depth 1 then sz else st.s2
            let _Y := if Nat.beq cfg.rB 0 then 0 else if Nat.beq cfg.rB 1 then cfg.s0 else cfg.s0 + ns1
            if cfg.hasPrev && Nat.ble cfg.rB ndepth &&
               !_cn (_aQ (_ab _Y nb)) (_cD cfg.prevPrefsBSTs ndepth) then
              _t cfg steps ((st,cRest) :: stackRest) tape _bR
            else if _dA cfg.leafKind cfg.rB ndepth cfg.s0 ns1 ns2 nb no ni then
              _t cfg steps ((st,cRest) :: stackRest) tape _bR
            else if Nat.ble 17 nb.length || Nat.ble 15 ndepth then none
            else
              match _aB cfg ndepth ns1 ns2 nb no ni npds ntrs ntds tape _bR with
              | none => none
              | some (t1,sv1) =>
                let _jV : _K := {
                  depth:=ndepth,s1:=ns1,s2:=ns2,
                  prevM:=Nat.shiftLeft ((Nat.shiftLeft 1 sz) - 1) n,
                  below:=nb,outL:=no,incL:=ni,
                  rps:=nrps,pds:=npds,trs:=ntrs,tds:=ntds
                }
                let _jj := _al cfg _jV
                _t cfg steps ((_jV,_jj) :: (st,cRest) :: stackRest) t1 sv1
def _bk (leafKind rB:Nat) (hasPrev:Bool) (prevSurvsBST:BST) (prevPrefsBSTs:List BST):_V :=
 {leafKind:=leafKind,rB:=rB,s0:=if Nat.beq leafKind 0 then 3 else 2,
  hasPrev:=hasPrev,prevSurvsBST:=prevSurvsBST,prevPrefsBSTs:=prevPrefsBSTs }
def _dn (cfg:_V):List (_K × List (List Nat)) :=
 let rootSt : _K :=
  if Nat.beq cfg.leafKind 0 then
   {depth:=0,s1:=0,s2:=0,prevM:=7,
    below:=[1,2,4],outL:=[0,0,0],incL:=[2,2,2],
    rps:=[3,5,6],pds:=[3,5,6],trs:=[7],tds:=[7] }
  else
   {depth:=0,s1:=0,s2:=0,prevM:=3,
    below:=[1,2],outL:=[0,0],incL:=[1,1],
    rps:=[3],pds:=[3],trs:=[],tds:=[] }
 [(rootSt,_al cfg rootSt)]
def _B (cfg:_V) (steps:Nat)
  (stIn:List (_K × List (List Nat))) (tIn:List Nat) (svIn:List (List Nat))
  (stOut:List (_K × List (List Nat))) (svOut:List (List Nat)):Bool :=
 match _t cfg steps stIn tIn svIn with
 | some (stRes,[],svRes) => _hn stRes stOut && _ck svRes svOut
 | _ => false
end FC
namespace FE
theorem _e1 (a b : List Nat) : FC._bW a b = true ↔ a = b := by
 induction a generalizing b with
 | nil =>
   cases b <;> simp [FC._bW]
 | cons x xs ih =>
   cases b with
   | nil => simp [FC._bW]
   | cons y ys =>
     simp [FC._bW,Bool.and_eq_true,Nat.beq_eq,ih]
theorem _dC (a b : List (List Nat)) : FC._ck a b = true ↔ a = b := by
 induction a generalizing b with
 | nil =>
   cases b <;> simp [FC._ck]
 | cons x xs ih =>
   cases b with
   | nil => simp [FC._ck]
   | cons y ys =>
     simp [FC._ck,Bool.and_eq_true,
      _e1,ih]
theorem _ia (a b : FC._K) : FC._iS a b = true ↔ a = b := by
 cases a
 cases b
 simp [FC._iS,Bool.and_eq_true,Nat.beq_eq,
  _e1,and_assoc]
theorem _iq (a b : List (FC._K × List (List Nat))) : FC._hn a b = true ↔ a = b := by
 induction a generalizing b with
 | nil =>
   cases b <;> simp [FC._hn]
 | cons x xs ih =>
   cases x with
   | mk s c =>
     cases b with
     | nil => simp [FC._hn]
     | cons y ys =>
       cases y with
       | mk t d =>
         simp [FC._hn,Bool.and_eq_true,
          _ia,_dC,ih,and_assoc]
theorem _n (cfg : FC._V) (steps : Nat) (stIn : List (FC._K × List (List Nat))) (tIn : List Nat) (svIn : List (List Nat)) (stOut : List (FC._K × List (List Nat))) (svOut : List (List Nat)) : FC._B cfg steps stIn tIn svIn stOut svOut = true ↔ FC._t cfg steps stIn tIn svIn = some (stOut, [], svOut) := by
 cases h:FC._t cfg steps stIn tIn svIn with
 | none =>
   simp [FC._B,h]
 | some result =>
   rcases result with ⟨stack,tape,_bR⟩
   cases tape with
   | nil =>
     simp [FC._B,h,Bool.and_eq_true,
      _iq,_dC]
   | cons x xs =>
     simp [FC._B,h]
private theorem _ea (mask i : Nat) (below : List Nat) : FC._ae mask i below = PB._ae mask i below := by
 induction below generalizing i with
 | nil => simp [FC._ae,PB._ae]
 | cons b bs ih =>
   simp [FC._ae,PB._ae,ih]
private theorem _e2 (a ba:Nat) (rest:List (Nat × Nat)) :
  FC._db a ba rest =
   rest.all (fun (b,bb) =>
    Nat.beq (Nat.land (Nat.shiftRight bb a) 1) 1 ||
    Nat.beq (Nat.land (Nat.shiftRight ba b) 1) 1) := by
 induction rest with
 | nil => simp [FC._db]
 | cons p ps ih =>
   cases p with
   | mk b bb =>
     simp [FC._db,ih]
private theorem _em (pairs : List (Nat × Nat)) : FC._av pairs = PB._av pairs := by
 induction pairs with
 | nil => simp [FC._av,PB._av]
 | cons p ps ih =>
   cases p with
   | mk a ba =>
     simp [FC._av,PB._av,
      _e2,ih]
theorem _cb (below : List Nat) (mask : Nat) : FC._E below mask = PB._E below mask := by
 simp [FC._E,PB._E,
  _ea,_em]
private theorem _hO (below : List Nat) (i : Nat) : FC._a below i = PB._a below i := by
 induction below generalizing i with
 | nil => simp [FC._a,PB._a]
 | cons x xs ih =>
   cases i with
   | zero => simp [FC._a,PB._a]
   | succ i => simp [FC._a,PB._a,ih]
private theorem _fy (cnt mask i : Nat) (below : List Nat) : FC._aY cnt mask i below = PB._aY cnt mask i below := by
 induction below generalizing i with
 | nil => simp [FC._aY,PB._aY]
 | cons b bs ih =>
   simp [FC._aY,PB._aY,ih]
private theorem _gb (bv idx : Nat) (keep : List Nat) (acc : Nat) : FC._bl bv idx keep acc = PB._bl bv idx keep acc := by
 induction keep generalizing idx acc with
 | nil => simp [FC._bl,PB._bl]
 | cons _jB rest ih =>
   simp [FC._bl,PB._bl,ih]
private theorem _fQ (below keep olds : List Nat) : FC._eZ below keep olds = olds.map (fun _kb => PB._bl (PB._a below _kb) 0 keep 0) := by
  induction olds with
  | nil => simp [FC._eZ]
  | cons _kb rest ih =>
      simp [FC._eZ,_hO,_gb,ih]
theorem _hs (_Y : Nat) (below : List Nat) : FC._ab _Y below = PB._ab _Y below := by
 simp [FC._ab,PB._ab,
  _fy,_fQ]
private theorem _ht (v : Nat) (xs : List Nat) : FC._ip v xs = xs.any (Nat.beq v) := by
 induction xs with
 | nil => simp [FC._ip]
 | cons x xs ih =>
   by_cases h:x=v
   ·subst x
    simp [FC._ip]
   ·simp [FC._ip,ih,h,Ne.symm h]
theorem _bE (u v : Nat) (l : List Nat) : FC._v u v l = PB._v u v l := by
 induction l with
 | nil => simp [FC._v,PB._v]
 | cons x xs ih =>
   simp [FC._v,PB._v,
    _ht,ih]
private theorem _fz (xs : List Nat) : FC._d9 xs = xs.all (fun m => !Nat.beq (Nat.land m 3) 3) := by
  induction xs with
  | nil => simp [FC._d9]
  | cons x xs ih => simp [FC._d9,ih]
private theorem _gA (xs : List Nat) : FC._g7 xs = xs.any (fun m => Nat.beq (Nat.land m 3) 3) := by
  induction xs with
  | nil => simp [FC._g7]
  | cons x xs ih => simp [FC._g7,ih]
theorem _ib (rB depth lk : Nat) (_j : List Nat) : FC._bA rB depth lk _j = PB._bA rB depth lk _j := by
 simp [FC._bA,PB._bA,
  _fz,_gA]
theorem _U (l : List Nat) (i : Nat) : FC._a l i = PB._a l i := by
 induction l generalizing i with
 | nil =>
   cases i <;> rfl
 | cons x xs ih =>
   cases i with
   | zero => rfl
   | succ i =>
     simp only [FC._a,PB._a,ih]
theorem _gu (l : List Nat) (i mask : Nat) : FC._a1 l i mask = PB._a1 l i mask := by
 induction l generalizing i with
 | nil =>
   cases i <;> rfl
 | cons x xs ih =>
   cases i with
   | zero => rfl
   | succ i =>
     simp only [FC._a1,PB._a1,ih]
theorem _ic (mask rem v : Nat) (below : List Nat) : FC._c7 mask rem v below = (PB._l rem v).map (fun i => Nat.xor (Nat.land (PB._a below i) mask) (Nat.shiftLeft 1 i)) := by
  induction rem generalizing v with
  | zero => rfl
  | succ rem ih =>
      simp [FC._c7,PB._l,
        _U,ih]
theorem _ff (below:List Nat) (rem v:Nat)
  (acc:List Nat) :
  FC._ac below rem v acc =
   (PB._l rem v).foldl
    (fun acc i =>
     let mv := Nat.xor (PB._a below i) (Nat.shiftLeft 1 i)
     let mv1 := Nat.xor (PB._a below (i - 1))
      (Nat.shiftLeft 1 (i - 1))
     if Nat.beq mv mv1 then
      PB._a1 acc i (Nat.shiftLeft 1 (i - 1))
     else acc) acc := by
 induction rem generalizing v acc with
 | zero => rfl
 | succ rem ih =>
   simp [FC._ac,PB._l,
    _U,_gu,ih]
theorem _fR (rB s0 s1 s2 _f : Nat) (below : List Nat) : FC._ay rB s0 s1 s2 _f below = PB._ay rB s0 s1 s2 _f below := by
 simp only [FC._ay,PB._ay,
  _ic,_ff,_gu]
theorem _hP (v : Nat) (ps : List (List Nat)) : FC._f9 v ps = ps.map (fun p => v :: p) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      simp [FC._f9,ih]
theorem _gB (b:Nat) (req:List Nat) (_A:Nat)
  (recFn:Nat → List (List Nat)) (rem v:Nat) :
  FC._dY b req _A recFn rem v =
   (PB._l rem v).flatMap
    (fun i =>
     let rv := PB._a req i
     if Nat.beq (Nat.land (Nat.shiftRight _A i) 1) 0 &&
       Nat.beq (Nat.land _A rv) rv then
      (recFn (Nat.lor _A (Nat.shiftLeft 1 i))).map (fun p => i :: p)
     else []) := by
 induction rem generalizing v with
 | zero => rfl
 | succ rem ih =>
   simp only [FC._dY,PB._l,
    List.flatMap_cons,_U,_hP,ih]
   split <;> simp
theorem _id (fuel b : Nat) (req : List Nat) (_A : Nat) : FC._aT fuel b req _A = PB._aT fuel b req _A := by
 induction fuel generalizing _A with
 | zero => rfl
 | succ fuel ih =>
   simp only [FC._aT,PB._aT,
    _gB,ih]
theorem _hQ (im : Nat) (il : List Nat) : FC._a2 im il = PB._a2 im il := by
 induction il generalizing im with
 | nil => rfl
 | cons c cs ih =>
   simp only [FC._a2,PB._a2,ih]
theorem _ha (full:Nat) (_j:List Nat) :
  _j.foldl (fun acc m =>
   match acc with
   | none => none
   | some l => PB._a2 (Nat.xor full m) l) none = none := by
 induction _j with
 | nil => rfl
 | cons m ms ih =>
   simpa using ih
theorem _hu (full:Nat) (_j il:List Nat) :
  FC._cV full _j il =
   _j.foldl (fun acc m =>
    match acc with
    | none => none
    | some l => PB._a2 (Nat.xor full m) l) (some il) := by
 induction _j generalizing il with
 | nil => rfl
 | cons m ms ih =>
   simp only [FC._cV,List.foldl_cons,
    _hQ]
   cases h:PB._a2 (Nat.xor full m) il with
   | none =>
     simp only [h]
     exact (_ha full ms).symm
   | some l =>
     simp only [h]
     exact ih l
theorem _aJ (m : Nat) : FC._x m = PB._x m := by
 rfl
theorem _gC (full addSz : Nat) (_j : List Nat) : FC._cj full addSz _j = _j.map (fun m => PB._x (Nat.xor full m) + addSz) := by
  induction _j with
  | nil => rfl
  | cons m ms ih =>
      simp [FC._cj,_aJ,ih]
theorem _hb (x : Nat) (l : List Nat) : FC._a5 x l = PB._a5 x l := by
 induction l with
 | nil => rfl
 | cons y ys ih =>
   simp [FC._a5,PB._a5,ih]
theorem _dD (l : List Nat) : FC._ah l = PB._ah l := by
 induction l with
 | nil => rfl
 | cons x xs ih =>
   simp [FC._ah,PB._ah,
    _hb,ih]
theorem _hR (x : Nat) (l : List Nat) : x ∈ FC._ah l ↔ x ∈ l := by
 rw [_dD]
 exact PB._fw x l
theorem _e3 (l : List Nat) : (FC._ah l).Pairwise (· < ·) := by
 rw [_dD]
 exact PB._b4 l
private def _cX (full _N prevM brM:Nat) (trs:List Nat) (m:Nat):Bool :=
 !Nat.beq (Nat.land m prevM) 0 &&
 Nat.beq (Nat.land m _N) _N &&
 (Nat.beq brM 0 || !Nat.beq (Nat.land m brM) brM) &&
 Nat.ble (FC._x (Nat.xor full m)) 6 &&
 FC._dd m trs
private theorem _b9 (x y : Nat) (h : x ≠ y) : Nat.beq x y = false := by
 cases he:Nat.beq x y with
 | false => rfl
 | true => exact False.elim (h (Nat.eq_of_beq_eq_true he))
private theorem _bz (x y : Nat) (h : ¬ x ≤ y) : Nat.ble x y = false := by
 cases hb:Nat.ble x y with
 | false => rfl
 | true =>
   have hle : x ≤ y := by simpa using hb
   exact False.elim (h hle)
private theorem _gD (m : Nat) (trs : List Nat) (h : ∀ t ∈ trs, Nat.land m t ≠ 0) : FC._dd m trs = true := by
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
    _b9 _ _ ht
   simpa only [FC._dd,hb,Bool.false_eq_true,
    if_false] using ih hs
private theorem _iT (full _N prevM brM : Nat) (trs : List Nat) (m : Nat) (_ew : Nat.land m prevM ≠ 0) (hforced : Nat.land m _N = _N) (hbr : brM = 0 ∨ Nat.land m brM ≠ brM) (hpop : FC._x (Nat.xor full m) ≤ 6) (htrs : ∀ t ∈ trs, Nat.land m t ≠ 0) : _cX full _N prevM brM trs m = true := by
 have hh:=_gD m trs htrs
 have hp:Nat.beq (Nat.land m prevM) 0=false :=
  _b9 _ _ _ew
 have hf : Nat.beq (Nat.land m _N) _N = true := by
  rw [hforced]
  exact Nat.beq_refl _
 have hl : Nat.ble (FC._x (Nat.xor full m)) 6 = true := by
  simpa using hpop
 have hb : (Nat.beq brM 0 || !Nat.beq (Nat.land m brM) brM) = true := by
  rcases hbr with hz | hn
  ·subst brM
   rfl
  ·rw [_b9 _ _ hn]
   cases Nat.beq brM 0 <;> rfl
 simp only [_cX,hp,hf,hb,hl,hh,Bool.not_false,
  Bool.true_and,Bool.and_true]
private theorem _bF (full _N prevM brM : Nat) (trs xs acc : List Nat) (a : Nat) (ha : a ∈ acc) : a ∈ FC._aj full _N prevM brM trs xs acc := by
 induction xs generalizing acc with
 | nil =>
   simpa [FC._aj] using ha
 | cons x xs ih =>
   change a ∈
    (if _cX full _N prevM brM trs x then
     FC._aj full _N prevM brM trs xs (x :: acc)
    else
     FC._aj full _N prevM brM trs xs acc)
   split
   ·apply ih
    exact List.mem_cons_of_mem x ha
   ·exact ih acc ha
private theorem _cz (full _N prevM brM : Nat) (trs xs : List Nat) (a : Nat) (hgood : _cX full _N prevM brM trs a = true) (ha : a ∈ xs) (acc : List Nat) : a ∈ FC._aj full _N prevM brM trs xs acc := by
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
     (if _cX full _N prevM brM trs a then
      FC._aj full _N prevM brM trs xs (a :: acc)
     else
      FC._aj full _N prevM brM trs xs acc)
    have hm :
      a ∈ FC._aj full _N prevM brM trs xs (a :: acc) :=
     _bF full _N prevM brM trs xs (a :: acc) a (by simp)
    simpa only [hgood,if_true] using hm
   ·change a ∈
     (if _cX full _N prevM brM trs x then
      FC._aj full _N prevM brM trs xs (x :: acc)
     else
      FC._aj full _N prevM brM trs xs acc)
    split
    ·exact ih ht (x :: acc)
    ·exact ih ht acc
private theorem _en (full _N prevM brM : Nat) (trs below pds tds : List Nat) (a : Nat) (ha : a ∈ below ++ pds ++ tds) (hgood : _cX full _N prevM brM trs a = true) : a ∈ FC._aj full _N prevM brM trs tds (FC._aj full _N prevM brM trs pds (FC._aj full _N prevM brM trs below [])) := by
 have hs : a ∈ below ∨ a ∈ pds ∨ a ∈ tds := by
  simpa only [List.mem_append,or_assoc] using ha
 rcases hs with hb | hp | ht
 ·apply _bF
  apply _bF
  exact _cz full _N prevM brM trs below a hgood hb []
 ·apply _bF
  exact _cz full _N prevM brM trs pds a hgood hp _
 ·exact _cz full _N prevM brM trs tds a hgood ht _
private theorem _am (full cap : Nat) (xs : List Nat) (a : Nat) (ha : a ∈ xs) (hp : FC._x (Nat.xor full a) ≤ cap) : a ∈ FC._Q full cap xs := by
 revert ha
 induction xs with
 | nil =>
   intro ha
   simp at ha
 | cons x xs ih =>
   intro ha
   by_cases hx:FC._x (Nat.xor full x) ≤ cap
   ·have hb : Nat.ble (FC._x (Nat.xor full x)) cap = true := by
     simpa using hx
    have hf:FC._Q full cap (x :: xs) =
      x :: FC._Q full cap xs := by
     simp only [FC._Q,hb,if_true]
    rw [hf]
    rcases List.mem_cons.mp ha with he | ht
    ·exact List.mem_cons.mpr (Or.inl he)
    ·exact List.mem_cons_of_mem x (ih ht)
   ·have hb:Nat.ble (FC._x (Nat.xor full x)) cap=false :=
     _bz _ _ hx
    have hf:FC._Q full cap (x :: xs) =
      FC._Q full cap xs := by
     simp only [FC._Q,hb,Bool.false_eq_true,if_false]
    rw [hf]
    rcases List.mem_cons.mp ha with he | ht
    ·subst x
     exact False.elim (hx hp)
    ·exact ih ht
private theorem _fA (full cap : Nat) (xs : List Nat) (a : Nat) (ha : a ∈ FC._Q full cap xs) : a ∈ xs := by
 revert ha
 induction xs with
 | nil =>
   intro ha
   simp [FC._Q] at ha
 | cons x xs ih =>
   intro ha
   by_cases hx:FC._x (Nat.xor full x) ≤ cap
   ·have hb : Nat.ble (FC._x (Nat.xor full x)) cap = true := by
     simpa using hx
    have hf:FC._Q full cap (x :: xs) =
      x :: FC._Q full cap xs := by
     simp only [FC._Q,hb,if_true]
    rw [hf] at ha
    rcases List.mem_cons.mp ha with he | ht
    ·exact List.mem_cons.mpr (Or.inl he)
    ·exact List.mem_cons_of_mem x (ih ht)
   ·have hb:Nat.ble (FC._x (Nat.xor full x)) cap=false :=
     _bz _ _ hx
    have hf:FC._Q full cap (x :: xs) =
      FC._Q full cap xs := by
     simp only [FC._Q,hb,Bool.false_eq_true,if_false]
    rw [hf] at ha
    exact List.mem_cons_of_mem x (ih ha)
private theorem _cY (full cap : Nat) (xs : List Nat) (hs : xs.Pairwise (· < ·)) : (FC._Q full cap xs).Pairwise (· < ·) := by
 revert hs
 induction xs with
 | nil =>
   intro hs
   simp [FC._Q]
 | cons x xs ih =>
   intro hs
   have hc:=List.pairwise_cons.mp hs
   by_cases hx:FC._x (Nat.xor full x) ≤ cap
   ·have hb : Nat.ble (FC._x (Nat.xor full x)) cap = true := by
     simpa using hx
    have hf:FC._Q full cap (x :: xs) =
      x :: FC._Q full cap xs := by
     simp only [FC._Q,hb,if_true]
    rw [hf]
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih hc.2⟩
    intro y hy
    exact hc.1 y (_fA full cap xs y hy)
   ·have hb:Nat.ble (FC._x (Nat.xor full x)) cap=false :=
     _bz _ _ hx
    have hf:FC._Q full cap (x :: xs) =
      FC._Q full cap xs := by
     simp only [FC._Q,hb,Bool.false_eq_true,if_false]
    rw [hf]
    exact ih hc.2
private theorem _gc (xs : List Nat) (a : Nat) (ha : a ∈ xs) : [a] ∈ FC._ga xs := by
 revert ha
 induction xs with
 | nil =>
   intro ha
   simp at ha
 | cons x xs ih =>
   intro ha
   rcases List.mem_cons.mp ha with he | ht
   ·subst a
    simp [FC._ga]
   ·exact List.mem_cons_of_mem _ (ih ht)
private theorem _fB (a b : Nat) (xs : List Nat) (hb : b ∈ xs) : [a, b] ∈ FC._dB a xs := by
 revert hb
 induction xs with
 | nil =>
   intro hb
   simp at hb
 | cons x xs ih =>
   intro hb
   rcases List.mem_cons.mp hb with he | ht
   ·subst b
    simp [FC._dB]
   ·exact List.mem_cons_of_mem _ (ih ht)
private theorem _bP (x a b : Nat) (xs : List Nat) (hs : (x :: xs).Pairwise (· < ·)) (ha : a ∈ xs) (hb : b ∈ x :: xs) (hab : a ≤ b) : b ∈ xs := by
 rcases List.mem_cons.mp hb with he | ht
 ·subst b
  have hlt:=(List.pairwise_cons.mp hs).1 a ha
  omega
 ·exact ht
private theorem _gE (xs : List Nat) (a b : Nat) (hs : xs.Pairwise (· < ·)) (ha : a ∈ xs) (hb : b ∈ xs) (hab : a ≤ b) : [a, b] ∈ FC._bB xs := by
 revert hs ha hb
 induction xs with
 | nil =>
   intro hs ha hb
   simp at ha
 | cons x xs ih =>
   intro hs ha hb
   change [a,b] ∈
    FC._dB x (x :: xs) ++ FC._bB xs
   by_cases he:a=x
   ·subst a
    exact List.mem_append.mpr (Or.inl (_fB x b (x :: xs) hb))
   ·have hat:a ∈ xs:=(List.mem_cons.mp ha).resolve_left he
    have hbt:b ∈ xs:=_bP x a b xs hs hat hb hab
    exact List.mem_append.mpr
     (Or.inr (ih (List.pairwise_cons.mp hs).2 hat hbt))
private theorem _gd (full a b c : Nat) (xs : List Nat) (hc : c ∈ xs) (_b1 : Nat.lor (Nat.lor a b) c = full) : [a, b, c] ∈ FC._cW full a b xs := by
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
     rw [_b1]
     exact Nat.beq_refl _
    simp only [FC._cW,hb,if_true,List.mem_cons,true_or]
   ·have hm:=ih ht
    cases hb:Nat.beq (Nat.lor (Nat.lor a b) x) full with
    | false =>
      simpa only [FC._cW,hb,Bool.false_eq_true,
       if_false] using hm
    | true =>
      simp only [FC._cW,hb,if_true,List.mem_cons]
      exact Or.inr hm
private theorem _ge (full a b c : Nat) (xs : List Nat) (hs : xs.Pairwise (· < ·)) (hb : b ∈ xs) (hc : c ∈ xs) (hbc : b ≤ c) (_b1 : Nat.lor (Nat.lor a b) c = full) : [a, b, c] ∈ FC._bd full a xs := by
 revert hs hb hc
 induction xs with
 | nil =>
   intro hs hb hc
   simp at hb
 | cons x xs ih =>
   intro hs hb hc
   change [a,b,c] ∈
    FC._cW full a x (x :: xs) ++
     FC._bd full a xs
   by_cases he:b=x
   ·subst b
    exact List.mem_append.mpr
     (Or.inl (_gd full a x c (x :: xs) hc _b1))
   ·have hbt:b ∈ xs:=(List.mem_cons.mp hb).resolve_left he
    have hct:c ∈ xs:=_bP x b c xs hs hbt hc hbc
    exact List.mem_append.mpr
     (Or.inr (ih (List.pairwise_cons.mp hs).2 hbt hct))
private theorem _gf (full a b c : Nat) (xs : List Nat) (hs : xs.Pairwise (· < ·)) (ha : a ∈ xs) (hb : b ∈ xs) (hc : c ∈ xs) (hab : a ≤ b) (hbc : b ≤ c) (_b1 : Nat.lor (Nat.lor a b) c = full) : [a, b, c] ∈ FC._bg full xs := by
 revert hs ha hb hc
 induction xs with
 | nil =>
   intro hs ha hb hc
   simp at ha
 | cons x xs ih =>
   intro hs ha hb hc
   change [a,b,c] ∈
    FC._bd full x (x :: xs) ++
     FC._bg full xs
   by_cases he:a=x
   ·subst a
    exact List.mem_append.mpr
     (Or.inl (_ge full x b c (x :: xs) hs hb hc hbc _b1))
   ·have hat:a ∈ xs:=(List.mem_cons.mp ha).resolve_left he
    have hbt:b ∈ xs:=_bP x a b xs hs hat hb hab
    have hac:a ≤ c:=Nat.le_trans hab hbc
    have hct:c ∈ xs:=_bP x a c xs hs hat hc hac
    exact List.mem_append.mpr
     (Or.inr (ih (List.pairwise_cons.mp hs).2 hat hbt hct))
private def _aq (st:FC._K):Nat :=
 (Nat.shiftLeft 1 st.below.length) - 1
private def _c8 (cfg:FC._V) (st:FC._K):Nat :=
 let _a6 := if Nat.beq cfg.rB 0 then cfg.s0
  else if Nat.beq cfg.rB 1 then cfg.s0+st.s1
  else cfg.s0+st.s1+st.s2
 if Nat.ble (cfg.rB+1) st.depth then (Nat.shiftLeft 1 _a6) - 1 else 0
private def _an (cfg:FC._V) (st:FC._K) :
  List Nat :=
 FC._ah
  (FC._aj (_aq st)
   (FC._y 0 st.incL 0) st.prevM (_c8 cfg st) st.trs st.tds
   (FC._aj (_aq st)
    (FC._y 0 st.incL 0) st.prevM (_c8 cfg st) st.trs st.pds
    (FC._aj (_aq st)
     (FC._y 0 st.incL 0) st.prevM (_c8 cfg st) st.trs
     st.below [])))
private def _aS (cfg:FC._V) (st:FC._K) :
  List Nat :=
 FC._Q (_aq st) 5 (_an cfg st)
private def _cp (cfg:FC._V) (st:FC._K) :
  List Nat :=
 FC._Q (_aq st) 4 (_aS cfg st)
private theorem _dE (cfg : FC._V) (st : FC._K) : FC._al cfg st = FC._bQ (_aq st) (_an cfg st) (_aS cfg st) (_cp cfg st) := by
 rfl
private theorem _gF (cfg : FC._V) (st : FC._K) : (_an cfg st).Pairwise (· < ·) := by
 exact _e3 _
private theorem _dN (cfg : FC._V) (st : FC._K) : (_aS cfg st).Pairwise (· < ·) := by
 exact _cY _ _ _ (_gF cfg st)
private theorem _gG (cfg : FC._V) (st : FC._K) : (_cp cfg st).Pairwise (· < ·) := by
 exact _cY _ _ _ (_dN cfg st)
private theorem _bt (cfg : FC._V) (st : FC._K) (a : Nat) (ha : a ∈ st.below ++ st.pds ++ st.tds) (_ew : Nat.land a st.prevM ≠ 0) (hforced : Nat.land a (FC._y 0 st.incL 0) = FC._y 0 st.incL 0) (hbr : _c8 cfg st = 0 ∨ Nat.land a (_c8 cfg st) ≠ _c8 cfg st) (hpop : FC._x (Nat.xor (_aq st) a) ≤ 6) (htrs : ∀ t ∈ st.trs, Nat.land a t ≠ 0) : a ∈ _an cfg st := by
 unfold _an
 apply (_hR _ _).2
 apply _en
 ·exact ha
 ·exact _iT _ _ _ _ _ _ _ew hforced hbr hpop htrs
theorem _hc (cfg:FC._V) (st:FC._K) (a:Nat)
    (ha_src:a ∈ st.below ++ st.pds ++ st.tds)
    (_ew:Nat.land a st.prevM ≠ 0)
    (hforced:Nat.land a (FC._y 0 st.incL 0)=FC._y 0 st.incL 0)
    (hbr : let _a6 := if Nat.beq cfg.rB 0 then cfg.s0 else if Nat.beq cfg.rB 1 then cfg.s0 + st.s1 else cfg.s0 + st.s1 + st.s2
           let brM := if Nat.ble (cfg.rB + 1) st.depth then (Nat.shiftLeft 1 _a6) - 1 else 0
           brM=0∨Nat.land a brM ≠ brM)
    (hpop:FC._x (Nat.xor ((Nat.shiftLeft 1 st.below.length) - 1) a)≤6)
    (htrs:∀ t ∈ st.trs,Nat.land a t ≠ 0) :
    [a] ∈ FC._al cfg st := by
  have ha:a ∈ _an cfg st :=
    _bt cfg st a ha_src _ew hforced hbr hpop htrs
  have hm:=_gc (_an cfg st) a ha
  rw [_dE]
  simp only [FC._bQ,List.mem_append]
  aesop
theorem _hd (cfg:FC._V) (st:FC._K) (a b:Nat)
    (hab:a ≤ b)
    (ha_src:a ∈ st.below ++ st.pds ++ st.tds)
    (hb_src:b ∈ st.below ++ st.pds ++ st.tds)
    (hprev_a:Nat.land a st.prevM ≠ 0) (hprev_b:Nat.land b st.prevM ≠ 0)
    (hforced_a:Nat.land a (FC._y 0 st.incL 0)=FC._y 0 st.incL 0)
    (hforced_b:Nat.land b (FC._y 0 st.incL 0)=FC._y 0 st.incL 0)
    (hbr_a : let _a6 := if Nat.beq cfg.rB 0 then cfg.s0 else if Nat.beq cfg.rB 1 then cfg.s0 + st.s1 else cfg.s0 + st.s1 + st.s2
             let brM := if Nat.ble (cfg.rB + 1) st.depth then (Nat.shiftLeft 1 _a6) - 1 else 0
             brM=0∨Nat.land a brM ≠ brM)
    (hbr_b : let _a6 := if Nat.beq cfg.rB 0 then cfg.s0 else if Nat.beq cfg.rB 1 then cfg.s0 + st.s1 else cfg.s0 + st.s1 + st.s2
             let brM := if Nat.ble (cfg.rB + 1) st.depth then (Nat.shiftLeft 1 _a6) - 1 else 0
             brM=0∨Nat.land b brM ≠ brM)
    (hpop_a:FC._x (Nat.xor ((Nat.shiftLeft 1 st.below.length) - 1) a)≤5)
    (hpop_b:FC._x (Nat.xor ((Nat.shiftLeft 1 st.below.length) - 1) b)≤5)
    (htrs_a:∀ t ∈ st.trs,Nat.land a t ≠ 0)
    (htrs_b:∀ t ∈ st.trs,Nat.land b t ≠ 0) :
    [a, b] ∈ FC._al cfg st := by
  have ha1:a ∈ _an cfg st :=
    _bt cfg st a ha_src hprev_a hforced_a hbr_a
      (Nat.le_trans hpop_a (by decide)) htrs_a
  have hb1:b ∈ _an cfg st :=
    _bt cfg st b hb_src hprev_b hforced_b hbr_b
      (Nat.le_trans hpop_b (by decide)) htrs_b
  have ha2:a ∈ _aS cfg st :=
    _am (_aq st) 5 (_an cfg st) a ha1 hpop_a
  have hb2:b ∈ _aS cfg st :=
    _am (_aq st) 5 (_an cfg st) b hb1 hpop_b
  have hm:=_gE (_aS cfg st) a b
    (_dN cfg st) ha2 hb2 hab
  rw [_dE]
  simp only [FC._bQ,List.mem_append]
  aesop
theorem _he (cfg:FC._V) (st:FC._K) (a b c:Nat)
    (hab:a ≤ b) (hbc:b ≤ c)
    (_b1:Nat.lor (Nat.lor a b) c=(Nat.shiftLeft 1 st.below.length) - 1)
    (ha_src:a ∈ st.below ++ st.pds ++ st.tds)
    (hb_src:b ∈ st.below ++ st.pds ++ st.tds)
    (hc_src:c ∈ st.below ++ st.pds ++ st.tds)
    (hprev_a:Nat.land a st.prevM ≠ 0) (hprev_b:Nat.land b st.prevM ≠ 0) (hprev_c:Nat.land c st.prevM ≠ 0)
    (hforced_a:Nat.land a (FC._y 0 st.incL 0)=FC._y 0 st.incL 0)
    (hforced_b:Nat.land b (FC._y 0 st.incL 0)=FC._y 0 st.incL 0)
    (hforced_c:Nat.land c (FC._y 0 st.incL 0)=FC._y 0 st.incL 0)
    (hbr_a : let _a6 := if Nat.beq cfg.rB 0 then cfg.s0 else if Nat.beq cfg.rB 1 then cfg.s0 + st.s1 else cfg.s0 + st.s1 + st.s2
             let brM := if Nat.ble (cfg.rB + 1) st.depth then (Nat.shiftLeft 1 _a6) - 1 else 0
             brM=0∨Nat.land a brM ≠ brM)
    (hbr_b : let _a6 := if Nat.beq cfg.rB 0 then cfg.s0 else if Nat.beq cfg.rB 1 then cfg.s0 + st.s1 else cfg.s0 + st.s1 + st.s2
             let brM := if Nat.ble (cfg.rB + 1) st.depth then (Nat.shiftLeft 1 _a6) - 1 else 0
             brM=0∨Nat.land b brM ≠ brM)
    (hbr_c : let _a6 := if Nat.beq cfg.rB 0 then cfg.s0 else if Nat.beq cfg.rB 1 then cfg.s0 + st.s1 else cfg.s0 + st.s1 + st.s2
             let brM := if Nat.ble (cfg.rB + 1) st.depth then (Nat.shiftLeft 1 _a6) - 1 else 0
             brM=0∨Nat.land c brM ≠ brM)
    (hpop_a:FC._x (Nat.xor ((Nat.shiftLeft 1 st.below.length) - 1) a)≤4)
    (hpop_b:FC._x (Nat.xor ((Nat.shiftLeft 1 st.below.length) - 1) b)≤4)
    (hpop_c:FC._x (Nat.xor ((Nat.shiftLeft 1 st.below.length) - 1) c)≤4)
    (htrs_a:∀ t ∈ st.trs,Nat.land a t ≠ 0)
    (htrs_b:∀ t ∈ st.trs,Nat.land b t ≠ 0)
    (htrs_c:∀ t ∈ st.trs,Nat.land c t ≠ 0) :
    [a, b, c] ∈ FC._al cfg st := by
  have ha1:a ∈ _an cfg st :=
    _bt cfg st a ha_src hprev_a hforced_a hbr_a
      (Nat.le_trans hpop_a (by decide)) htrs_a
  have hb1:b ∈ _an cfg st :=
    _bt cfg st b hb_src hprev_b hforced_b hbr_b
      (Nat.le_trans hpop_b (by decide)) htrs_b
  have hc1:c ∈ _an cfg st :=
    _bt cfg st c hc_src hprev_c hforced_c hbr_c
      (Nat.le_trans hpop_c (by decide)) htrs_c
  have ha2:a ∈ _aS cfg st :=
    _am (_aq st) 5 (_an cfg st) a ha1
      (Nat.le_trans hpop_a (by decide))
  have hb2:b ∈ _aS cfg st :=
    _am (_aq st) 5 (_an cfg st) b hb1
      (Nat.le_trans hpop_b (by decide))
  have hc2:c ∈ _aS cfg st :=
    _am (_aq st) 5 (_an cfg st) c hc1
      (Nat.le_trans hpop_c (by decide))
  have ha3:a ∈ _cp cfg st :=
    _am (_aq st) 4 (_aS cfg st) a ha2 hpop_a
  have hb3:b ∈ _cp cfg st :=
    _am (_aq st) 4 (_aS cfg st) b hb2 hpop_b
  have hc3:c ∈ _cp cfg st :=
    _am (_aq st) 4 (_aS cfg st) c hc2 hpop_c
  have hm:=_gf (_aq st) a b c (_cp cfg st)
    (_gG cfg st) ha3 hb3 hc3 hab hbc _b1
  rw [_dE]
  simp only [FC._bQ,List.mem_append]
  aesop
private theorem _hf (b : List Nat) (rest : List FC.BST) (done t : Nat) (h : FC._cE b done rest = true) (ht : t < rest.length) : FC._cn (FC._aQ (b.take (FC._x (FC._bo (t + 1) done b)))) (FC._cD rest t) = true := by
 induction rest generalizing done t with
 | nil =>
   simp at ht
 | cons bst rest ih =>
   simp only [FC._cE,Bool.and_eq_true] at h
   cases t with
   | zero =>
     simpa only [Nat.zero_add,FC._bo,
      FC._cD] using h.1
   | succ t =>
     have ht' : t < rest.length := by
      simpa only [List.length_cons,Nat.succ_lt_succ_iff] using ht
     simpa only [Nat.succ_add,FC._bo,
      FC._cD] using
       ih (FC._bO done done 0 b) t h.2 ht'
private theorem _eB (survBST : FC.BST) (prefBSTs : List FC.BST) (_bR : List (List Nat)) (h : FC._bK survBST prefBSTs _bR = true) (b : List Nat) (hb : b ∈ _bR) : FC._cn (FC._aQ b) survBST = true ∧ FC._cE b 0 prefBSTs = true := by
 induction _bR with
 | nil =>
   simp at hb
 | cons a rest ih =>
   simp only [FC._bK,Bool.and_eq_true] at h
   rcases List.mem_cons.mp hb with hb | hb
   ·subst b
    exact h.1
   ·exact ih h.2 hb
theorem _ex (survBST : FC.BST) (prefBSTs : List FC.BST) (_bR : List (List Nat)) (hcov : FC._gs survBST prefBSTs _bR = true) (b : List Nat) (hb : b ∈ _bR) : FC._cn (FC._aQ b) survBST = true ∧ ∀ t < 16, FC._cn (FC._aQ (FC._b2 t b)) (FC._cD prefBSTs t) = true := by
 change (Nat.beq prefBSTs.length 16 &&
  FC._bK survBST prefBSTs _bR)=true at hcov
 simp only [Bool.and_eq_true] at hcov
 have _cc:prefBSTs.length=16:=Nat.eq_of_beq_eq_true hcov.1
 have hm:=_eB survBST prefBSTs _bR hcov.2 b hb
 refine ⟨hm.1, ?_⟩
 intro t ht
 have ht' : t < prefBSTs.length := by
  simpa only [_cc] using ht
 simpa only [FC._b2] using
  _hf b prefBSTs 0 t hm.2 ht'
set_option maxHeartbeats 0 in set_option maxRecDepth 10000 in private theorem _dt {cfg : FC._V} {depth s1 s2 : Nat} {below outL incL pds trs tds : List Nat} {t1 tout : List Nat} {svIn svOut : List (List Nat)} (t2 : List Nat) (h : FC._aB cfg depth s1 s2 below outL incL pds trs tds t1 svIn = some (tout, svOut)) : FC._aB cfg depth s1 s2 below outL incL pds trs tds (t1 ++ t2) svIn = some (tout ++ t2, svOut) := by
 unfold FC._aB at h ⊢
 cases hc1:Nat.ble (depth+1) cfg.rB || Nat.beq depth 0 with
 | true =>
  simp only [hc1, ↓reduceIte,Option.some.injEq,Prod.mk.injEq] at h ⊢
  rcases h with ⟨rfl,rfl⟩
  exact ⟨rfl,rfl⟩
 | false =>
  simp only [hc1,Bool.false_eq_true, ↓reduceIte] at h ⊢
  cases hc2:cfg.hasPrev && !FC._cn (FC._aQ (FC._ab (if Nat.beq cfg.rB 0 then 0 else if Nat.beq cfg.rB 1 then cfg.s0 else cfg.s0+s1) below)) cfg.prevSurvsBST with
  | true =>
   simp only [hc2, ↓reduceIte,Option.some.injEq,Prod.mk.injEq] at h ⊢
   rcases h with ⟨rfl,rfl⟩
   exact ⟨rfl,rfl⟩
  | false =>
   simp only [hc2,Bool.false_eq_true, ↓reduceIte] at h ⊢
   cases hloc:FC._ao cfg.leafKind cfg.rB cfg.s0 s1 s2 below outL incL trs with
   | none =>
    simp only [hloc,Option.some.injEq,Prod.mk.injEq] at h ⊢
    rcases h with ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩
   | some gps =>
    simp only [hloc] at h ⊢
    cases t1 with
    | nil => simp at h
    | cons c _gP =>
     simp only [List.cons_append] at h ⊢
     cases hv:FC._aE cfg.rB cfg.s0 s1 s2 below outL incL pds tds gps c with
     | none => simp [hv] at h
     | some b =>
      cases b <;>
       (simp only [hv,Option.some.injEq,Prod.mk.injEq] at h ⊢; rcases h with ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩)
private theorem _eo (cfg : FC._V) (steps : Nat) (tape : List Nat) (_bR : List (List Nat)) : FC._t cfg steps [] tape _bR = some ([], tape, _bR) := by
 cases steps <;> rfl
set_option maxHeartbeats 0 in set_option maxRecDepth 10000 in theorem _fS (cfg : FC._V) (steps : Nat) (stIn stOut : List (FC._K × List (List Nat))) (t1 t2 rem : List Nat) (svIn svOut : List (List Nat)) (h : FC._t cfg steps stIn t1 svIn = some (stOut, rem, svOut)) : FC._t cfg steps stIn (t1 ++ t2) svIn = some (stOut, rem ++ t2, svOut) := by
 induction steps generalizing stIn t1 svIn with
 | zero =>
   simp only [FC._t,Option.some.injEq,
    Prod.mk.injEq] at h
   rcases h with ⟨rfl,rfl,rfl⟩
   rfl
 | succ steps ih =>
   cases stIn with
   | nil =>
     simp only [FC._t,Option.some.injEq,
      Prod.mk.injEq] at h
     rcases h with ⟨rfl,rfl,rfl⟩
     rfl
   | cons head tail =>
     rcases head with ⟨st,combos⟩
     cases combos with
     | nil =>
       simp only [FC._t] at h ⊢
       exact ih _ _ _ h
     | cons _j crest =>
       rw [FC._t] at h ⊢
       cases hc0 : !FC._bA cfg.rB st.depth cfg.leafKind _j with
       | true => simp only [hc0, ↓reduceIte] at h ⊢; exact ih _ _ _ h
       | false =>
        simp only [hc0,Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hinc:FC._cV ((Nat.shiftLeft 1 st.below.length) - 1) _j st.incL with
        | none => simp only [hinc] at h ⊢; exact ih _ _ _ h
        | some ni0 =>
         simp only [hinc] at h ⊢
         cases hbw:(if Nat.beq _j.length 1 then false
          else if Nat.beq _j.length 2 then
           FC._u (Nat.xor ((Nat.shiftLeft 1 st.below.length) - 1) (Nat.lor (FC._a _j 0) (FC._a _j 1))) st.rps
          else
           !Nat.beq (Nat.lor (Nat.lor (FC._a _j 0) (FC._a _j 1)) (FC._a _j 2)) ((Nat.shiftLeft 1 st.below.length) - 1) ||
           FC._u (Nat.xor ((Nat.shiftLeft 1 st.below.length) - 1) (Nat.lor (FC._a _j 0) (FC._a _j 1))) st.rps ||
           FC._u (Nat.xor ((Nat.shiftLeft 1 st.below.length) - 1) (Nat.lor (FC._a _j 0) (FC._a _j 2))) st.rps ||
           FC._u (Nat.xor ((Nat.shiftLeft 1 st.below.length) - 1) (Nat.lor (FC._a _j 1) (FC._a _j 2))) st.rps) with
         | true => simp only [hbw, ↓reduceIte] at h ⊢; exact ih _ _ _ h
         | false =>
          simp only [hbw,Bool.false_eq_true, ↓reduceIte] at h ⊢
          rcases hadd:FC._X st.below.length ((Nat.shiftLeft 1 st.below.length) - 1) 0 _j st.below st.outL st.rps st.pds st.trs st.tds with ⟨nb,no,nrps,npds,ntrs,ntds⟩
          simp only [hadd] at h ⊢
          let ni := ni0 ++ FC._cj ((Nat.shiftLeft 1 st.below.length) - 1) (_j.length - 1) _j
          cases hbl:(if Nat.beq cfg.s0 2 then
            Nat.ble (FC._x (Nat.xor (FC._a no 0) (Nat.land (FC._a no 0) (FC._a no 1)))+(6 - FC._a ni 1)) 1
           else
            Nat.ble (FC._x (Nat.xor (FC._a no 0) (Nat.land (FC._a no 0) (FC._a no 1)))+(6 - FC._a ni 1)) 1 ||
            Nat.ble (FC._x (Nat.xor (FC._a no 0) (Nat.land (FC._a no 0) (FC._a no 2)))+(6 - FC._a ni 2)) 1 ||
            Nat.ble (FC._x (Nat.xor (FC._a no 1) (Nat.land (FC._a no 1) (FC._a no 2)))+(6 - FC._a ni 2)) 1) with
          | true => simp only [ni,hbl, ↓reduceIte] at h ⊢; exact ih _ _ _ h
          | false =>
           simp only [ni,hbl,Bool.false_eq_true, ↓reduceIte] at h ⊢
           let ndepth := st.depth + 1
           let ns1 := if Nat.beq st.depth 0 then _j.length else st.s1
           let ns2 := if Nat.beq st.depth 1 then _j.length else st.s2
           let _Y := if Nat.beq cfg.rB 0 then 0 else if Nat.beq cfg.rB 1 then cfg.s0 else cfg.s0 + ns1
           cases hpr:(cfg.hasPrev && Nat.ble cfg.rB ndepth && !FC._cn (FC._aQ (FC._ab _Y nb)) (FC._cD cfg.prevPrefsBSTs ndepth)) with
           | true => simp only [ndepth,ns1,_Y,hpr, ↓reduceIte] at h ⊢; exact ih _ _ _ h
           | false =>
            simp only [ndepth,ns1,_Y,hpr,Bool.false_eq_true, ↓reduceIte] at h ⊢
            cases hmd:FC._dA cfg.leafKind cfg.rB ndepth cfg.s0 ns1 ns2 nb no ni with
            | true => simp only [ndepth,ns1,ns2,ni,hmd, ↓reduceIte] at h ⊢; exact ih _ _ _ h
            | false =>
             simp only [ndepth,ns1,ns2,ni,hmd,Bool.false_eq_true, ↓reduceIte] at h ⊢
             cases hov:(Nat.ble 17 nb.length || Nat.ble 15 ndepth) with
             | true => simp only [ndepth,hov, ↓reduceIte] at h; simp at h
             | false =>
              simp only [ndepth,hov,Bool.false_eq_true, ↓reduceIte] at h ⊢
              cases hp:FC._aB cfg ndepth ns1 ns2 nb no ni npds ntrs ntds t1 svIn with
              | none => simp only [ndepth,ns1,ns2,ni,hp] at h; simp at h
              | some p =>
               rcases p with ⟨tMid,svMid⟩
               have hp2:=_dt t2 hp
               simp only [ndepth,ns1,ns2,ni,hp,hp2] at h ⊢
               exact ih _ _ _ h
set_option maxHeartbeats 0 in set_option maxRecDepth 10000 in private theorem _gg (cfg : FC._V) (k1 k2 : Nat) (st0 st1 st2 : List (FC._K × List (List Nat))) (tape tape1 tape2 : List Nat) (sv0 sv1 sv2 : List (List Nat)) (h1 : FC._t cfg k1 st0 tape sv0 = some (st1, tape1, sv1)) (h2 : FC._t cfg k2 st1 tape1 sv1 = some (st2, tape2, sv2)) : FC._t cfg (k1 + k2) st0 tape sv0 = some (st2, tape2, sv2) := by
 induction k1 generalizing st0 tape sv0 with
 | zero =>
   simp only [FC._t,Option.some.injEq,
    Prod.mk.injEq] at h1
   rcases h1 with ⟨rfl,rfl,rfl⟩
   simpa only [Nat.zero_add] using h2
 | succ k ih =>
   rw [Nat.succ_add]
   cases st0 with
   | nil =>
     simp only [FC._t,Option.some.injEq,
      Prod.mk.injEq] at h1
     rcases h1 with ⟨rfl,rfl,rfl⟩
     simpa only [_eo] using h2
   | cons head tail =>
     rcases head with ⟨st,combos⟩
     cases combos with
     | nil =>
       simp only [FC._t] at h1 ⊢
       exact ih _ _ _ h1
     | cons _j crest =>
       rw [FC._t] at h1 ⊢
       cases hc0 : !FC._bA cfg.rB st.depth cfg.leafKind _j with
       | true => simp only [hc0, ↓reduceIte] at h1 ⊢; exact ih _ _ _ h1
       | false =>
        simp only [hc0,Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        cases hinc:FC._cV ((Nat.shiftLeft 1 st.below.length) - 1) _j st.incL with
        | none => simp only [hinc] at h1 ⊢; exact ih _ _ _ h1
        | some ni0 =>
         simp only [hinc] at h1 ⊢
         cases hbw:(if Nat.beq _j.length 1 then false
          else if Nat.beq _j.length 2 then
           FC._u (Nat.xor ((Nat.shiftLeft 1 st.below.length) - 1) (Nat.lor (FC._a _j 0) (FC._a _j 1))) st.rps
          else
           !Nat.beq (Nat.lor (Nat.lor (FC._a _j 0) (FC._a _j 1)) (FC._a _j 2)) ((Nat.shiftLeft 1 st.below.length) - 1) ||
           FC._u (Nat.xor ((Nat.shiftLeft 1 st.below.length) - 1) (Nat.lor (FC._a _j 0) (FC._a _j 1))) st.rps ||
           FC._u (Nat.xor ((Nat.shiftLeft 1 st.below.length) - 1) (Nat.lor (FC._a _j 0) (FC._a _j 2))) st.rps ||
           FC._u (Nat.xor ((Nat.shiftLeft 1 st.below.length) - 1) (Nat.lor (FC._a _j 1) (FC._a _j 2))) st.rps) with
         | true => simp only [hbw, ↓reduceIte] at h1 ⊢; exact ih _ _ _ h1
         | false =>
          simp only [hbw,Bool.false_eq_true, ↓reduceIte] at h1 ⊢
          rcases hadd:FC._X st.below.length ((Nat.shiftLeft 1 st.below.length) - 1) 0 _j st.below st.outL st.rps st.pds st.trs st.tds with ⟨nb,no,nrps,npds,ntrs,ntds⟩
          simp only [hadd] at h1 ⊢
          let ni := ni0 ++ FC._cj ((Nat.shiftLeft 1 st.below.length) - 1) (_j.length - 1) _j
          cases hbl:(if Nat.beq cfg.s0 2 then
            Nat.ble (FC._x (Nat.xor (FC._a no 0) (Nat.land (FC._a no 0) (FC._a no 1)))+(6 - FC._a ni 1)) 1
           else
            Nat.ble (FC._x (Nat.xor (FC._a no 0) (Nat.land (FC._a no 0) (FC._a no 1)))+(6 - FC._a ni 1)) 1 ||
            Nat.ble (FC._x (Nat.xor (FC._a no 0) (Nat.land (FC._a no 0) (FC._a no 2)))+(6 - FC._a ni 2)) 1 ||
            Nat.ble (FC._x (Nat.xor (FC._a no 1) (Nat.land (FC._a no 1) (FC._a no 2)))+(6 - FC._a ni 2)) 1) with
          | true => simp only [ni,hbl, ↓reduceIte] at h1 ⊢; exact ih _ _ _ h1
          | false =>
           simp only [ni,hbl,Bool.false_eq_true, ↓reduceIte] at h1 ⊢
           let ndepth := st.depth + 1
           let ns1 := if Nat.beq st.depth 0 then _j.length else st.s1
           let ns2 := if Nat.beq st.depth 1 then _j.length else st.s2
           let _Y := if Nat.beq cfg.rB 0 then 0 else if Nat.beq cfg.rB 1 then cfg.s0 else cfg.s0 + ns1
           cases hpr:(cfg.hasPrev && Nat.ble cfg.rB ndepth && !FC._cn (FC._aQ (FC._ab _Y nb)) (FC._cD cfg.prevPrefsBSTs ndepth)) with
           | true => simp only [ndepth,ns1,_Y,hpr, ↓reduceIte] at h1 ⊢; exact ih _ _ _ h1
           | false =>
            simp only [ndepth,ns1,_Y,hpr,Bool.false_eq_true, ↓reduceIte] at h1 ⊢
            cases hmd:FC._dA cfg.leafKind cfg.rB ndepth cfg.s0 ns1 ns2 nb no ni with
            | true => simp only [ndepth,ns1,ns2,ni,hmd, ↓reduceIte] at h1 ⊢; exact ih _ _ _ h1
            | false =>
             simp only [ndepth,ns1,ns2,ni,hmd,Bool.false_eq_true, ↓reduceIte] at h1 ⊢
             cases hov:(Nat.ble 17 nb.length || Nat.ble 15 ndepth) with
             | true => simp only [ndepth,hov, ↓reduceIte] at h1; simp at h1
             | false =>
              simp only [ndepth,hov,Bool.false_eq_true, ↓reduceIte] at h1 ⊢
              cases hp:FC._aB cfg ndepth ns1 ns2 nb no ni npds ntrs ntds tape sv0 with
              | none => simp only [ndepth,ns1,ns2,ni,hp] at h1; simp at h1
              | some p =>
               rcases p with ⟨tMid,svMid⟩
               simp only [ndepth,ns1,ns2,ni,hp] at h1 ⊢
               exact ih _ _ _ h1
theorem _J (cfg : FC._V) (k1 k2 : Nat) (st0 st1 st2 : List (FC._K × List (List Nat))) (t1 t2 : List Nat) (sv0 sv1 sv2 : List (List Nat)) (h1 : FC._t cfg k1 st0 t1 sv0 = some (st1, [], sv1)) (h2 : FC._t cfg k2 st1 t2 sv1 = some (st2, [], sv2)) : FC._t cfg (k1 + k2) st0 (t1 ++ t2) sv0 = some (st2, [], sv2) := by
 have h1' :
   FC._t cfg k1 st0 (t1 ++ t2) sv0 =
    some (st1, t2, sv1) := by
  simpa only [List.nil_append] using
   _fS cfg k1 st0 st1 t1 t2 [] sv0 sv1 h1
 exact _gg cfg k1 k2 st0 st1 st2 (t1 ++ t2) t2 []
  sv0 sv1 sv2 h1' h2
theorem _cs (l : List Nat) (i mask : Nat) : (FC._a1 l i mask).length = l.length := by
 induction l generalizing i with
 | nil => simp [FC._a1]
 | cons x xs ih =>
   cases i with
   | zero => simp [FC._a1]
   | succ i => simp [FC._a1,ih]
theorem _cL (useSlack : Bool) (full _f u : Nat) (below _s _aH incL : List Nat) (rem v : Nat) (req : List Nat) : (FC._aR useSlack full _f u below _s _aH incL rem v req).length = req.length := by
 induction rem generalizing v req with
 | zero => rfl
 | succ rem ih =>
   simp only [FC._aR]
   rw [ih]
   simp only [apply_ite,_cs,ite_self]
theorem _eC (useSlack : Bool) (full _f : Nat) (below _s _aH incL : List Nat) (rem u : Nat) (req : List Nat) : (FC._ad useSlack full _f below _s _aH incL rem u req).length = req.length := by
 induction rem generalizing u req with
 | zero => rfl
 | succ rem ih =>
   simp only [FC._ad]
   rw [ih,_cL]
theorem _ep (v k : Nat) : (Nat.shiftLeft 1 v).testBit k = decide (v = k) := by
 simp [Nat.shiftLeft_eq,Nat.testBit_two_pow]
theorem _dU (req : List Nat) (u v x k : Nat) (hx : x < req.length) : (FC._a (FC._a1 req u (Nat.shiftLeft 1 v)) x).testBit k = true ↔ (FC._a req x).testBit k = true ∨ (x = u ∧ k = v) := by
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
        _ep,Bool.or_eq_true,decide_eq_true_eq,true_and]
       tauto
     | succ x =>
       simp [FC._a,FC._a1]
   | succ u =>
     cases x with
     | zero =>
       simp [FC._a,FC._a1]
     | succ x =>
       have hx' : x < req.length := by simpa using hx
       simpa only [FC._a,FC._a1,
        Nat.succ.injEq] using ih u x hx'
def _ce (below:List Nat) (u v:Nat):Bool :=
 Nat.beq u v ||
  Nat.beq (Nat.land (Nat.shiftRight (FC._a below v) u) 1) 1
def _c9
  (useSlack:Bool) (full:Nat) (below _s _aH incL:List Nat)
  (u v:Nat):Bool :=
 let dm := Nat.land (FC._a _s v)
  (Nat.xor full (FC._a _s u))
 let dp := Nat.land (FC._a _aH u)
  (Nat.xor full (FC._a _aH v))
 let slV := if useSlack then 6 - FC._a incL v else 0
 Nat.ble (FC._x dm+FC._x dp+slV) 1 ||
  (Nat.beq slV 0 && Nat.beq dm 0 && FC._E below dp) ||
  (Nat.beq slV 0 && Nat.beq dp 0 && FC._E below dm)
def _ba
  (useSlack:Bool) (full:Nat) (below _s _aH incL:List Nat)
  (u v:Nat):Prop :=
 _ce below u v=false ∧
  _c9 useSlack full below _s _aH incL u v=true
def _bG
  (useSlack:Bool) (full:Nat) (below _s _aH incL:List Nat)
  (u v:Nat) (req:List Nat):List Nat :=
 if _ce below u v then req
 else if _c9 useSlack full below _s _aH incL u v then
  FC._a1 req u (Nat.shiftLeft 1 v)
 else req
theorem _e4 (useSlack : Bool) (full : Nat) (below _s _aH incL : List Nat) (u v : Nat) (req : List Nat) : (_bG useSlack full below _s _aH incL u v req).length = req.length := by
 simp only [_bG,apply_ite,_cs,ite_self]
theorem _eD (useSlack : Bool) (full : Nat) (below _s _aH incL : List Nat) (u v : Nat) (req : List Nat) (x k : Nat) (hx : x < req.length) : (FC._a (_bG useSlack full below _s _aH incL u v req) x).testBit k = true ↔ (FC._a req x).testBit k = true ∨ (x = u ∧ k = v ∧ _ba useSlack full below _s _aH incL u v) := by
 cases hs:_ce below u v <;>
  cases hb:_c9 useSlack full below _s _aH incL u v <;>
  simp [_bG,_ba,hs,hb]
 all_goals exact _dU req u v x k hx
theorem _eq (useSlack : Bool) (full _f u : Nat) (below _s _aH incL : List Nat) (rem v0 : Nat) (req : List Nat) (x k : Nat) (hx : x < req.length) : (FC._a (FC._aR useSlack full _f u below _s _aH incL rem v0 req) x).testBit k = true ↔ (FC._a req x).testBit k = true ∨ (x = u ∧ v0 ≤ k ∧ k < v0 + rem ∧ _ba useSlack full below _s _aH incL u k) := by
 induction rem generalizing v0 req with
 | zero =>
   simp [FC._aR] <;> omega
 | succ rem ih =>
   change
    (FC._a
     (FC._aR useSlack full _f u
      below _s _aH incL rem (v0+1)
      (_bG useSlack full below _s _aH incL u v0 req))
     x).testBit k=true ↔ _
   have hx' :
     x < (_bG useSlack full below _s _aH incL u v0 req).length := by
    simpa [_e4] using hx
   rw [ih (v0+1) _ hx',
    _eD useSlack full below _s _aH incL u v0 req x k hx]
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
theorem _er (useSlack : Bool) (full _f : Nat) (below _s _aH incL : List Nat) (rem u0 : Nat) (req : List Nat) (x k : Nat) (hx : x < req.length) : (FC._a (FC._ad useSlack full _f below _s _aH incL rem u0 req) x).testBit k = true ↔ (FC._a req x).testBit k = true ∨ (u0 ≤ x ∧ x < u0 + rem ∧ k < _f ∧ _ba useSlack full below _s _aH incL x k) := by
 induction rem generalizing u0 req with
 | zero =>
   simp [FC._ad] <;> omega
 | succ rem ih =>
   change
    (FC._a
     (FC._ad useSlack full _f
      below _s _aH incL rem (u0+1)
      (FC._aR useSlack full _f u0
       below _s _aH incL _f 0 req)) x).testBit k=true ↔ _
   have hx' :
     x < (FC._aR useSlack full _f u0
      below _s _aH incL _f 0 req).length := by
    simpa [_cL] using hx
   rw [ih (u0+1) _ hx',
    _eq useSlack full _f u0
     below _s _aH incL _f 0 req x k hx]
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
theorem _eE
  (useSlack:Bool) (full:Nat) (below _s _aH incL:List Nat)
  (u v:Nat) :
  _ba useSlack full below _s _aH incL u v ↔
   u ≠ v∧(FC._a below v).testBit u=false ∧
    let dm := Nat.land (FC._a _s v)
     (Nat.xor full (FC._a _s u))
    let dp := Nat.land (FC._a _aH u)
     (Nat.xor full (FC._a _aH v))
    let slV := if useSlack then 6 - FC._a incL v else 0
    (FC._x dm+FC._x dp+slV≤1 ∨
     (slV=0∧dm=0∧FC._E below dp=true) ∨
     (slV = 0 ∧ dp = 0 ∧ FC._E below dm = true)) := by
 have hb:=OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z5
  (FC._a below v) u
 have heq :
   Nat.beq (Nat.land
    (Nat.shiftRight (FC._a below v) u) 1) 1 =
    (FC._a below v).testBit u := by
  cases h₁ : Nat.beq (Nat.land
    (Nat.shiftRight (FC._a below v) u) 1) 1 <;>
   cases h₂ : (FC._a below v).testBit u <;>
   simp_all
 have hskip:_ce below u v=false ↔
   u ≠ v ∧ (FC._a below v).testBit u = false := by
  unfold _ce
  rw [heq]
  by_cases huv:u=v
  ·subst v
   simp
  ·have hn : Nat.beq u v = false := by
    cases h:Nat.beq u v with
    | false => rfl
    | true => exact False.elim (huv (Nat.eq_of_beq_eq_true h))
   simp [hn,huv]
 unfold _ba
 rw [hskip]
 simp [_c9,or_assoc,and_assoc]
theorem _cZ
    (useSlack:Bool) (full _f:Nat) (below _s _aH incL req0:List Nat)
    (hreq_len:req0.length=_f) :
    let fullReq := FC._ad useSlack full _f
      below _s _aH incL _f 0 req0
    fullReq.length=_f ∧
    ∀ u < _f, ∀ v,
      (FC._a fullReq u).testBit v=true ↔
        (FC._a req0 u).testBit v=true ∨
        (v < _f∧u ≠ v∧(FC._a below v).testBit u=false ∧
          let dm := Nat.land (FC._a _s v)
            (Nat.xor full (FC._a _s u))
          let dp := Nat.land (FC._a _aH u)
            (Nat.xor full (FC._a _aH v))
          let slV := if useSlack then 6 - FC._a incL v else 0
          (FC._x dm+FC._x dp+slV≤1 ∨
           (slV=0∧dm=0∧FC._E below dp=true) ∨
           (slV = 0 ∧ dp = 0 ∧ FC._E below dm = true))) := by
  dsimp only
  constructor
  · simpa [_eC] using hreq_len
  · intro u hu v
    have hu' : u < req0.length := by simpa [hreq_len] using hu
    simpa [_eE,hu] using
      (_er useSlack full _f below _s _aH incL
        _f 0 req0 u v hu')
theorem _iU (_A : Nat) (l : List Nat) : (∃ x ∈ l, _A.testBit x = false) → ∃ pre w suf, l = pre ++ w :: suf ∧ _A.testBit w = false ∧ ∀ u ∈ pre, _A.testBit u = true := by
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
     rcases h with ⟨x,hx,_dI⟩
     simp only [List.mem_cons] at hx
     rcases hx with rfl | hx
     ·exact False.elim (ha _dI)
     ·exact ⟨x,hx,_dI⟩
    rcases ih hex with ⟨pre,w,suf,heq,hw,hp⟩
    refine ⟨a :: pre,w,suf, ?_,hw, ?_⟩
    ·simpa only [List.cons_append] using congrArg (List.cons a) heq
    ·intro u hu
     simp only [List.mem_cons] at hu
     rcases hu with rfl | hu
     ·exact hat
     ·exact hp u hu
theorem _c0 (_A v rv : Nat) : (Nat.beq (Nat.land (Nat.shiftRight _A v) 1) 0 && Nat.beq (Nat.land _A rv) rv) = true ↔ _A.testBit v = false ∧ Nat.land _A rv = rv := by
 rw [Bool.and_eq_true,
  OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z6,Nat.beq_eq]
theorem _e5 (_A v0 : Nat) (rvs : List Nat) (v : Nat) (h : FC._aA _A v0 rvs = some v) : v0 ≤ v ∧ v < v0 + rvs.length ∧ _A.testBit v = false := by
 induction rvs generalizing v0 with
 | nil =>
   simp [FC._aA] at h
 | cons rv rvs ih =>
   by_cases hc :
     (Nat.beq (Nat.land (Nat.shiftRight _A v0) 1) 0 &&
      Nat.beq (Nat.land _A rv) rv)=true
   ·have hv : v0 = v := by
     simp only [FC._aA,if_pos hc,
      Option.some.injEq] at h
     exact h
    subst v
    have hb:=(_c0 _A v0 rv).mp hc
    simp only [List.length_cons]
    exact ⟨by omega, by omega, hb.1⟩
   ·have hr:FC._aA _A (v0+1) rvs =
      some v := by
     simpa only [FC._aA,if_neg hc] using h
    obtain ⟨hl,hu,hb⟩:=ih (v0+1) hr
    simp only [List.length_cons]
    exact ⟨by omega, by omega, hb⟩
theorem _e6 (_A v0 : Nat) (rvs : List Nat) (h : FC._aA _A v0 rvs = none) : ∀ k < rvs.length, _A.testBit (v0 + k) = true ∨ Nat.land _A (FC._a rvs k) ≠ FC._a rvs k := by
 induction rvs generalizing v0 with
 | nil =>
   simp
 | cons rv rvs ih =>
   by_cases hc :
     (Nat.beq (Nat.land (Nat.shiftRight _A v0) 1) 0 &&
      Nat.beq (Nat.land _A rv) rv)=true
   ·simp only [FC._aA,if_pos hc] at h
    contradiction
   ·have hr:FC._aA _A (v0+1) rvs =
      none := by
     simpa only [FC._aA,if_neg hc] using h
    intro k hk
    cases k with
    | zero =>
      have hn :
        ¬ (_A.testBit v0=false∧Nat.land _A rv=rv) :=
       fun hh => hc ((_c0 _A v0 rv).mpr hh)
      have hd :
        _A.testBit v0 = true ∨ Nat.land _A rv ≠ rv := by
       cases hb:_A.testBit v0 with
       | false =>
         exact Or.inr (fun he => hn ⟨hb,he⟩)
       | true =>
         exact Or.inl rfl
      simpa [FC._a] using hd
    | succ k =>
      have hk' : k < rvs.length := by
       simp only [List.length_cons] at hk
       omega
      have hd:=ih (v0+1) hr k hk'
      simpa [FC._a,Nat.add_assoc,Nat.add_comm,
       Nat.add_left_comm] using hd
theorem _e7 (_f : Nat) (req : List Nat) (perm : List Nat) (hreq_len : req.length = _f) (_bi : ∀ v < _f, FC._a req v < Nat.shiftLeft 1 _f) (_cc : perm.length = _f) (_as : perm.Nodup) (_bh : ∀ v ∈ perm, v < _f) (_jE : ∀ u < _f, ∀ v < _f, (FC._a req v).testBit u = true → FC._v u v perm = true) : FC._dl _f 0 req = true := by
  classical
  have hperm : perm.toFinset = Finset.range _f := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      exact Finset.mem_range.mpr (_bh x (List.mem_toFinset.mp hx))
    · have hc : perm.toFinset.card = _f := by
        simpa [List.toFinset_card_of_nodup _as] using _cc
      simp [hc]
  have hgo:∀ rem _A,
      rem+((Finset.range _f).filter
        (fun i => _A.testBit i=true)).card=_f →
      FC._dl rem _A req = true := by
    intro rem
    induction rem with
    | zero =>
        intro _A _b5
        rfl
    | succ rem ih =>
        intro _A _b5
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
              (Finset.range _f).filter
                  (fun i => _A.testBit i = true) = Finset.range _f := by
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
          rw [hs] at _b5
          simp only [Finset.card_range] at _b5
          omega
        obtain ⟨pre,w,suf,heq,hw,hp⟩:=_iU _A perm hex
        have hwm : w ∈ perm := by
          rw [heq]
          simp
        have hwb:w < _f:=_bh w hwm
        have hland :
            Nat.land _A (FC._a req w) =
              FC._a req w := by
          apply (OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z12 _ _).2
          intro u hu
          have hpow : FC._a req w < 2 ^ _f := by
            simpa [Nat.shiftLeft_eq] using _bi w hwb
          have hub : u < _f := by
            by_contra hn
            have hle:_f ≤ u:=Nat.le_of_not_gt hn
            have hpp:2 ^ _f≤2 ^ u :=
              Nat.pow_le_pow_right (by omega) hle
            have hlt:FC._a req w < 2 ^ u :=
              lt_of_lt_of_le hpow hpp
            have hb : (FC._a req w).testBit u = false := by
              simp [Nat.testBit,Nat.shiftRight_eq_div_pow,
                Nat.div_eq_of_lt hlt]
            rw [hb] at hu
            contradiction
          have hab:PB._v u w (pre ++ w :: suf) =
              true := by
            have hh:=_jE u hub w hwb hu
            rw [_bE,heq] at hh
            exact hh
          have hnd : (pre ++ w :: suf).Nodup := by
            simpa [heq] using _as
          have hum:u ∈ pre :=
            (PB._bM u w pre suf hnd).mp hab
          exact hp u hum
        cases hf:FC._aA _A 0 req with
        | none =>
            have hd:=_e6 _A 0 req hf w
              (by simpa [hreq_len] using hwb)
            simp only [Nat.zero_add] at hd
            rcases hd with hb | hn
            · rw [hw] at hb
              contradiction
            · exact False.elim (hn hland)
        | some v =>
            obtain ⟨_,hvb,hvf⟩ :=
              _e5 _A 0 req v hf
            have hv : v < _f := by
              simpa [hreq_len] using hvb
            let s := (Finset.range _f).filter
              (fun i => _A.testBit i=true)
            have hvnot : v ∉ s := by
              simp [s,hvf]
            have hsingle (i:Nat) :
                (Nat.shiftLeft 1 v).testBit i = decide (i = v) := by
              simp [Nat.shiftLeft_eq,Nat.testBit_two_pow,eq_comm]
            have _jh (i:Nat) :
                (Nat.lor _A (Nat.shiftLeft 1 v)).testBit i =
                  (_A.testBit i || (Nat.shiftLeft 1 v).testBit i) := by
              first
              | exact Nat.testBit_lor _A (Nat.shiftLeft 1 v) i
              | simpa only [Nat.lor_eq] using
                  (Nat.testBit_lor _A (Nat.shiftLeft 1 v) i)
              | simp [Nat.lor,Nat.testBit_lor]
            have hs :
                (Finset.range _f).filter
                    (fun i =>
                      (Nat.lor _A (Nat.shiftLeft 1 v)).testBit i=true) =
                  insert v s := by
              ext i
              simp only [s,Finset.mem_filter,Finset.mem_range,
                Finset.mem_insert]
              rw [_jh,hsingle]
              simp only [Bool.or_eq_true,decide_eq_true_eq]
              constructor
              · rintro ⟨hi,hb | he⟩
                · exact Or.inr ⟨hi,hb⟩
                · exact Or.inl he
              · rintro (rfl | ⟨hi,hb⟩)
                · exact ⟨hv,Or.inr rfl⟩
                · exact ⟨hi,Or.inl hb⟩
            have _hA :
                rem+((Finset.range _f).filter
                  (fun i =>
                    (Nat.lor _A (Nat.shiftLeft 1 v)).testBit i=true)).card =
                  _f := by
              rw [hs,Finset.card_insert_of_notMem hvnot]
              change rem+(s.card+1)=_f
              change rem+1+s.card=_f at _b5
              omega
            have hh:=ih (Nat.lor _A (Nat.shiftLeft 1 v)) _hA
            simpa [FC._dl,hf] using hh
  apply hgo _f 0
  simp
private theorem _a4 (b r:Bool) :
  (if b then true else r) = (b || r) := by
 cases b <;> rfl
private theorem _bf (l : List Nat) (i : Nat) : FC._a l i = PB._a l i := by
  first
  | exact _U l i
  | rfl
  | induction l generalizing i with
    | nil =>
        cases i <;> simp [FC._a,PB._a]
    | cons a as_ ih =>
        cases i <;> simp_all [FC._a,PB._a]
private theorem _hS (n : Nat) : FC._x n = PB._x n := by
 first
 | exact _aJ n
 | rfl
 | simp [FC._x,PB._x]
private theorem _fT : ∀ (bs : List Nat) (_bH : Nat) (pre : List Nat), pre.length = _bH → FC._a0 _bH bs = (PB._l bs.length _bH).map (fun i => Nat.xor (PB._a (pre ++ bs) i) (Nat.shiftLeft 1 i)) := by
  intro bs
  induction bs with
  | nil =>
      intro _bH pre hp
      simp [FC._a0,PB._l]
  | cons b bs ih =>
      intro _bH pre hp
      have _cc : (pre ++ [b]).length = _bH + 1 := by simp [hp]
      have hget : PB._a (pre ++ (b :: bs)) _bH = b := by
        have hle : pre.length ≤ _bH := by omega
        rw [PB._eO pre (b :: bs) _bH hle]
        simp [hp,PB._a]
      simp only [List.length_cons,FC._a0,
        PB._l,List.map_cons,hget,
        ih (_bH+1) (pre ++ [b]) _cc,List.append_assoc,
        List.singleton_append]
theorem _dF (below : List Nat) : FC._a0 0 below = (PB._l below.length 0).map (fun i => Nat.xor (PB._a below i) (Nat.shiftLeft 1 i)) := by
  simpa using _fT below 0 [] rfl
private theorem _fU (full x ltx outx : Nat) (below _s outL : List Nat) : ∀ rem y, FC._cH full x ltx outx below _s outL rem y = ((PB._l rem y).any fun z => Nat.beq ltx (PB._a _s z) && PB._E below (Nat.land outx (Nat.xor full (PB._a outL z))) && PB._E below (Nat.land (PB._a outL z) (Nat.xor full outx))) := by
  intro rem
  induction rem with
  | zero =>
      intro y
      simp [FC._cH,PB._l]
  | succ rem ih =>
      intro y
      simp only [FC._cH,PB._l,
        List.any_cons,_a4,ih,_cb,_bf]
private theorem _fV (full _f : Nat) (below _s outL : List Nat) : ∀ rem x, FC._ci full _f below _s outL rem x = ((PB._l rem x).any fun z => FC._cH full z (PB._a _s z) (PB._a outL z) below _s outL (_f - (z + 1)) (z + 1)) := by
  intro rem
  induction rem with
  | zero =>
      intro x
      simp [FC._ci,PB._l]
  | succ rem ih =>
      intro x
      simp only [FC._ci,PB._l,
        List.any_cons,_a4,ih,_bf]
theorem _gH (full _f : Nat) (below _s outL : List Nat) : FC._ci full _f below _s outL _f 0 = ((PB._l _f 0).any fun x => (PB._l (_f - (x + 1)) (x + 1)).any fun y => Nat.beq (PB._a _s x) (PB._a _s y) && PB._E below (Nat.land (PB._a outL x) (Nat.xor full (PB._a outL y))) && PB._E below (Nat.land (PB._a outL y) (Nat.xor full (PB._a outL x)))) := by
  simp only [_fV,_fU]
private theorem _fW (full x ltx outx : Nat) (below _s outL incL : List Nat) : ∀ rem y, FC._cI full x ltx outx below _s outL incL rem y = ((PB._l rem y).any fun z => Nat.beq (PB._a incL z) 6 && Nat.beq outx (PB._a outL z) && PB._E below (Nat.land ltx (Nat.xor full (PB._a _s z))) && PB._E below (Nat.land (PB._a _s z) (Nat.xor full ltx))) := by
  intro rem
  induction rem with
  | zero =>
      intro y
      simp [FC._cI,PB._l]
  | succ rem ih =>
      intro y
      simp only [FC._cI,PB._l,
        List.any_cons,_a4,ih,_cb,_bf]
private theorem _fX (full n : Nat) (below _s outL incL : List Nat) : ∀ rem x, FC._bv full n below _s outL incL rem x = ((PB._l rem x).any fun z => Nat.beq (PB._a incL z) 6 && FC._cI full z (PB._a _s z) (PB._a outL z) below _s outL incL (n - (z + 1)) (z + 1)) := by
  intro rem
  induction rem with
  | zero =>
      intro x
      simp [FC._bv,PB._l]
  | succ rem ih =>
      intro x
      simp only [FC._bv,PB._l,
        List.any_cons,_a4,ih,_bf]
theorem _dO (full n : Nat) (below _s outL incL : List Nat) : FC._bv full n below _s outL incL n 0 = ((PB._l n 0).any fun x => Nat.beq (PB._a incL x) 6 && (PB._l (n - (x + 1)) (x + 1)).any fun y => Nat.beq (PB._a incL y) 6 && Nat.beq (PB._a outL x) (PB._a outL y) && PB._E below (Nat.land (PB._a _s x) (Nat.xor full (PB._a _s y))) && PB._E below (Nat.land (PB._a _s y) (Nat.xor full (PB._a _s x)))) := by
  simp only [_fX,_fW]
private theorem _gI (sm : Nat) : ∀ (l : List Nat) (w : Nat) (pre : List Nat), pre.length = w → FC._bj sm w l = ((PB._l l.length w).all fun z => if Nat.beq (Nat.land (Nat.shiftRight sm z) 1) 1 then true else Nat.beq (Nat.land (PB._a (pre ++ l) z) sm) sm) := by
  intro l
  induction l with
  | nil =>
      intro w pre hp
      simp [FC._bj,PB._l]
  | cons a rest ih =>
      intro w pre hp
      have _cc : (pre ++ [a]).length = w + 1 := by simp [hp]
      have hget : PB._a (pre ++ (a :: rest)) w = a := by
        have hle : pre.length ≤ w := by omega
        rw [PB._eO pre (a :: rest) w hle]
        simp [hp,PB._a]
      simp only [List.length_cons,FC._bj,
        PB._l,List.all_cons,hget,
        ih (w+1) (pre ++ [a]) _cc,List.append_assoc,
        List.singleton_append]
private theorem _gh (sm : Nat) (_s : List Nat) : FC._bj sm 0 _s = ((PB._l _s.length 0).all fun w => if Nat.beq (Nat.land (Nat.shiftRight sm w) 1) 1 then true else Nat.beq (Nat.land (PB._a _s w) sm) sm) := by
  simpa using _gI sm _s 0 [] rfl
private theorem _gJ (n : Nat) (_s : List Nat) : ∀ rem sm, FC._bJ n _s rem sm = ((PB._l rem sm).any fun z => Nat.ble (PB._x z + 1) n && FC._bj z 0 _s) := by
  intro rem
  induction rem with
  | zero =>
      intro sm
      simp [FC._bJ,PB._l]
  | succ rem ih =>
      intro sm
      simp only [FC._bJ,PB._l,
        List.any_cons,_a4,ih,_hS]
theorem _fY (_s : List Nat) (_o : Nat) : FC._bJ _s.length _s _o 1 = ((PB._l _o 1).any fun sm => Nat.ble (PB._x sm + 1) _s.length && (PB._l _s.length 0).all fun w => if Nat.beq (Nat.land (Nat.shiftRight sm w) 1) 1 then true else Nat.beq (Nat.land (PB._a _s w) sm) sm) := by
  simp only [_gJ,_gh]
private theorem _e8 (t : Nat) : ∀ rem i, FC._ca t rem i = (PB._l rem i).filter (fun j => Nat.beq (Nat.land (Nat.shiftRight t j) 1) 1) := by
  intro rem
  induction rem with
  | zero =>
      intro i
      simp [FC._ca,PB._l]
  | succ rem ih =>
      intro i
      simp only [FC._ca,PB._l,
        List.filter_cons,ih]
private theorem _gi (k:Nat) (_s outL:List Nat) :
  ∀ l,
   FC._g8 k _s outL l =
    (l.any fun c =>
     Nat.beq (Nat.land (Nat.shiftRight (PB._a _s c) k) 1) 1 ||
     Nat.beq (Nat.land (Nat.shiftRight (PB._a outL c) k) 1) 1) := by
 intro l
 induction l with
 | nil => simp [FC._g8]
 | cons c cs ih =>
   simp only [FC._g8,List.any_cons,ih,Bool.or_assoc,
    _bf]
private theorem _fZ (a k : Nat) (arr : List Nat) : ∀ l, FC._dc a k arr l = (l.any fun b => !Nat.beq b a && Nat.beq (Nat.land (Nat.shiftRight (PB._a arr b) k) 1) 0) := by
  intro l
  induction l with
  | nil => simp [FC._dc]
  | cons b bs ih =>
      simp only [FC._dc,List.any_cons,ih,_bf]
private theorem _fC (k : Nat) (_s outL arr tEls : List Nat) : ∀ l, FC._b3 k _s outL arr tEls l = (l.any fun a => Nat.beq (Nat.land (Nat.shiftRight (PB._a _s a) k) 1) 0 && Nat.beq (Nat.land (Nat.shiftRight (PB._a outL a) k) 1) 0 && (tEls.any fun b => !Nat.beq b a && Nat.beq (Nat.land (Nat.shiftRight (PB._a arr b) k) 1) 0)) := by
  intro l
  induction l with
  | nil => simp [FC._b3]
  | cons a as_ ih =>
      simp only [FC._b3,List.any_cons,ih,
        _fZ,_bf]
private theorem _eF
  (t:Nat) (_s outL arr tEls:List Nat) :
  ∀ rem k,
   FC._bm t _s outL arr tEls rem k =
    ((PB._l rem k).any fun z =>
     Nat.beq (Nat.land (Nat.shiftRight t z) 1) 0 &&
     (tEls.any fun c =>
      Nat.beq (Nat.land (Nat.shiftRight (PB._a _s c) z) 1) 1 ||
      Nat.beq (Nat.land (Nat.shiftRight (PB._a outL c) z) 1) 1) &&
     (tEls.any fun a =>
      Nat.beq (Nat.land (Nat.shiftRight (PB._a _s a) z) 1) 0 &&
      Nat.beq (Nat.land (Nat.shiftRight (PB._a outL a) z) 1) 0 &&
      (tEls.any fun b =>
       !Nat.beq b a &&
       Nat.beq (Nat.land (Nat.shiftRight (PB._a arr b) z) 1) 0))) := by
 intro rem
 induction rem with
 | zero =>
   intro k
   simp [FC._bm,PB._l]
 | succ rem ih =>
   intro k
   simp only [FC._bm,PB._l,
    List.any_cons,_a4,ih,_gi,
    _fC]
theorem _gj (n _f _o:Nat) (_s outL trs:List Nat) :
  FC._co n _f _o _s outL trs =
   (trs.any fun t =>
    if !Nat.beq (Nat.land t _o) t then false
    else
     let tEls := (PB._l _f 0).filter fun i =>
      Nat.beq (Nat.land (Nat.shiftRight t i) 1) 1
     let hasLt := (PB._l n 0).any fun k =>
      Nat.beq (Nat.land (Nat.shiftRight t k) 1) 0 &&
      (tEls.any fun c =>
       Nat.beq (Nat.land (Nat.shiftRight (PB._a _s c) k) 1) 1 ||
       Nat.beq (Nat.land (Nat.shiftRight (PB._a outL c) k) 1) 1) &&
      (tEls.any fun a =>
       Nat.beq (Nat.land (Nat.shiftRight (PB._a _s a) k) 1) 0 &&
       Nat.beq (Nat.land (Nat.shiftRight (PB._a outL a) k) 1) 0 &&
       (tEls.any fun b =>
        !Nat.beq b a &&
        Nat.beq (Nat.land (Nat.shiftRight (PB._a _s b) k) 1) 0))
     let hasGt := (PB._l n 0).any fun k =>
      Nat.beq (Nat.land (Nat.shiftRight t k) 1) 0 &&
      (tEls.any fun c =>
       Nat.beq (Nat.land (Nat.shiftRight (PB._a _s c) k) 1) 1 ||
       Nat.beq (Nat.land (Nat.shiftRight (PB._a outL c) k) 1) 1) &&
      (tEls.any fun a =>
       Nat.beq (Nat.land (Nat.shiftRight (PB._a _s a) k) 1) 0 &&
       Nat.beq (Nat.land (Nat.shiftRight (PB._a outL a) k) 1) 0 &&
       (tEls.any fun b =>
        !Nat.beq b a &&
        Nat.beq (Nat.land (Nat.shiftRight (PB._a outL b) k) 1) 0))
     !(hasLt && hasGt)) := by
 induction trs with
 | nil =>
   simp [FC._co]
 | cons t ts ih =>
   simp only [FC._co,List.any_cons,ih,
    _e8,_eF]
   split <;> simp_all [_a4]
theorem _e9 (perm : List Nat) (u v : Nat) (_as : perm.Nodup) (hu : u ∈ perm) (hv : v ∈ perm) (hne : u ≠ v) : PB._v u v perm = true ∨ PB._v v u perm = true := by
 rcases List.append_of_mem hv with ⟨pre,suf,rfl⟩
 rcases List.mem_append.mp hu with hpre | hsuf
 ·left
  exact (PB._bM u v pre suf _as).2 hpre
 ·have hus : u ∈ suf := by
   simpa [hne,Ne.symm hne] using hsuf
  rcases List.append_of_mem hus with ⟨s1,s2,hs⟩
  subst suf
  have hn : ((pre ++ v :: s1) ++ u :: s2).Nodup := by
   simpa [List.append_assoc] using _as
  right
  have hb :=
   (PB._bM
    v u (pre ++ v :: s1) s2 hn).2
    (by simp)
  simpa [List.append_assoc] using hb
theorem _c1 (_f full : Nat) (below _s outL incL req0 : List Nat) (perm : List Nat) (hreq_len : req0.length = _f) (hreq_lt : ∀ v < _f, PB._a req0 v < Nat.shiftLeft 1 _f) (_bh : perm ∈ (PB._aT _f _f req0 0).filter (PB._aU full below _s outL)) : perm ∈ FC._aT _f _f (FC._ad false full _f below _s outL incL _f 0 req0) 0 := by
 rcases List.mem_filter.mp _bh with ⟨htopo,hdef⟩
 rcases (PB._dv _f req0 perm).1 htopo with
  ⟨_cc,_as,hmem_bound,horder⟩
 have hdefects :=
  (PB._ei
   full below _s outL perm _as).1 hdef
 have _kd : perm.toFinset ⊆ Finset.range _f := by
  intro x hx
  exact Finset.mem_range.mpr (hmem_bound x (List.mem_toFinset.mp hx))
 have _iv : perm.toFinset.card = _f := by
  rw [List.toFinset_card_of_nodup _as,_cc]
 have heq : perm.toFinset = Finset.range _f := by
  apply Finset.eq_of_subset_of_card_le _kd
  simpa [_iv]
 have hall : ∀ x < _f, x ∈ perm := by
  intro x hx
  apply List.mem_toFinset.mp
  rw [heq]
  exact Finset.mem_range.mpr hx
 have _b1:=_cZ false full _f
  below _s outL incL req0 hreq_len
 rw [_id]
 apply (PB._dv _f _ perm).2
 refine ⟨_cc,_as,hmem_bound, ?_⟩
 intro x y hy _dI
 have hfast :
   (FC._a
    (FC._ad false full _f
     below _s outL incL _f 0 req0) y).testBit x = true := by
  simpa only [_U] using _dI
 have hnew:=(_b1.2 y hy x).1 hfast
 simp [_U,_aJ,_cb] at hnew
 rcases hnew with hold | ⟨hx,hne,_bc,hbad⟩
 ·exact horder x y hy hold
 ·have hnot : PB._v y x perm ≠ true := by
   intro hbefore
   have hgood:=hdefects y x hbefore _bc
   simp [_U,_aJ,_cb] at hgood
   rcases hgood with ⟨hlarge,hnchain1,hnchain2⟩
   rcases hbad with hsmall | hchain1 | hchain2
   ·omega
   ·have hf:=hnchain1 hchain1.1
    simp [hchain1.2] at hf
   ·have hf:=hnchain2 hchain2.1
    simp [hchain2.2] at hf
  rcases _e9 perm y x _as
    (hall y hy) (hall x hx) hne with hb | hb
  ·exact False.elim (hnot hb)
  ·exact hb
theorem _dK (leafKind rB s0 s1 s2 : Nat) (below outL incL trs : List Nat) (gpsBool : List (List Nat)) (perm_true : List Nat) (hbool : PB._ao leafKind rB s0 s1 s2 below outL incL trs = some gpsBool) (_bh : perm_true ∈ gpsBool) : ∃ gpsFast, FC._ao leafKind rB s0 s1 s2 below outL incL trs = some gpsFast ∧ perm_true ∈ gpsFast := by
 unfold PB._ao at hbool
 unfold FC._ao
 try dsimp only at hbool ⊢
 have hm0:FC._dX=PB._dX:=rfl
 rw [hm0,_U,_U]
 cases hc0:((Nat.beq leafKind 3 || Nat.beq leafKind 4 || Nat.beq leafKind 5) &&
   !PB._dX leafKind (PB._a incL 0)
    (PB._a incL 1))
 ·simp only [hc0,Bool.false_ne_true,if_false] at hbool ⊢
  try dsimp only at hbool ⊢
  set n:=below.length
  set _f:=if Nat.beq rB 0 then s0 else if Nat.beq rB 1 then s0+s1 else s0+s1+s2
  set full:=(Nat.shiftLeft 1 n) - 1
  set _o:=(Nat.shiftLeft 1 _f) - 1
  set _s:=(PB._l n 0).map fun i =>
   Nat.xor (PB._a below i) (Nat.shiftLeft 1 i)
  have hlt_eq:FC._a0 0 below=_s:=_dF below
  have hlt_len : _s.length = n := by
   simp [_s,PB._c6]
  rw [hlt_eq]
  have hvg1:FC._ci full _f below _s outL _f 0 =
    ((PB._l _f 0).any fun x =>
     (PB._l (_f - (x+1)) (x+1)).any fun y =>
      Nat.beq (PB._a _s x) (PB._a _s y) &&
      PB._E below
       (Nat.land (PB._a outL x)
        (Nat.xor full (PB._a outL y))) &&
      PB._E below
       (Nat.land (PB._a outL y)
        (Nat.xor full (PB._a outL x)))) :=
   _gH full _f below _s outL
  have hvg2:=_dO full n below _s outL incL
  have hind:FC._bJ n _s _o 1 =
    ((PB._l _o 1).any fun sm =>
     Nat.ble (PB._x sm+1) n &&
     (PB._l n 0).all fun w =>
      if Nat.beq (Nat.land (Nat.shiftRight sm w) 1) 1 then true
      else Nat.beq (Nat.land (PB._a _s w) sm) sm) := by
   rw [← hlt_len]
   exact _fY _s _o
  have htr:=_gj n _f _o _s outL trs
  rw [hvg1,hvg2,hind,htr]
  cases c1:((PB._l _f 0).any fun x =>
   (PB._l (_f - (x+1)) (x+1)).any fun y =>
    Nat.beq (PB._a _s x) (PB._a _s y) &&
    PB._E below
     (Nat.land (PB._a outL x)
      (Nat.xor full (PB._a outL y))) &&
    PB._E below
     (Nat.land (PB._a outL y)
      (Nat.xor full (PB._a outL x))))
  ·simp only [c1,Bool.false_ne_true,if_false] at hbool ⊢
   cases c2:((PB._l n 0).any fun x =>
    Nat.beq (PB._a incL x) 6 &&
    (PB._l (n - (x+1)) (x+1)).any fun y =>
     Nat.beq (PB._a incL y) 6 &&
     Nat.beq (PB._a outL x) (PB._a outL y) &&
     PB._E below
      (Nat.land (PB._a _s x)
       (Nat.xor full (PB._a _s y))) &&
     PB._E below
      (Nat.land (PB._a _s y)
       (Nat.xor full (PB._a _s x))))
   ·simp only [c2,Bool.false_ne_true,if_false] at hbool ⊢
    cases c3:((PB._l _o 1).any fun sm =>
     Nat.ble (PB._x sm+1) n &&
     (PB._l n 0).all fun w =>
      if Nat.beq (Nat.land (Nat.shiftRight sm w) 1) 1 then true
      else Nat.beq (Nat.land (PB._a _s w) sm) sm)
    ·simp only [c3,Bool.false_ne_true,if_false] at hbool ⊢
     cases c4:(trs.any fun t =>
      if !Nat.beq (Nat.land t _o) t then false
      else
       let tEls := (PB._l _f 0).filter fun i =>
        Nat.beq (Nat.land (Nat.shiftRight t i) 1) 1
       let hasLt := (PB._l n 0).any fun k =>
        Nat.beq (Nat.land (Nat.shiftRight t k) 1) 0 &&
        (tEls.any fun c =>
         Nat.beq (Nat.land (Nat.shiftRight (PB._a _s c) k) 1) 1 ||
         Nat.beq (Nat.land (Nat.shiftRight (PB._a outL c) k) 1) 1) &&
        (tEls.any fun a =>
         Nat.beq (Nat.land (Nat.shiftRight (PB._a _s a) k) 1) 0 &&
         Nat.beq (Nat.land (Nat.shiftRight (PB._a outL a) k) 1) 0 &&
         (tEls.any fun b =>
          !Nat.beq b a &&
          Nat.beq (Nat.land (Nat.shiftRight (PB._a _s b) k) 1) 0))
       let hasGt := (PB._l n 0).any fun k =>
        Nat.beq (Nat.land (Nat.shiftRight t k) 1) 0 &&
        (tEls.any fun c =>
         Nat.beq (Nat.land (Nat.shiftRight (PB._a _s c) k) 1) 1 ||
         Nat.beq (Nat.land (Nat.shiftRight (PB._a outL c) k) 1) 1) &&
        (tEls.any fun a =>
         Nat.beq (Nat.land (Nat.shiftRight (PB._a _s a) k) 1) 0 &&
         Nat.beq (Nat.land (Nat.shiftRight (PB._a outL a) k) 1) 0 &&
         (tEls.any fun b =>
          !Nat.beq b a &&
          Nat.beq (Nat.land (Nat.shiftRight (PB._a outL b) k) 1) 0))
       !(hasLt && hasGt))
     ·simp only [c4,Bool.false_ne_true,if_false] at hbool ⊢
      try dsimp only at hbool ⊢
      rw [_fR]
      set req0:=PB._ay rB s0 s1 s2 _f below
      cases c5:((PB._aT _f _f req0 0).filter
        (PB._aU full below _s outL)).isEmpty
      ·simp only [c5,Bool.false_ne_true,if_false] at hbool
       injection hbool with hgps
       rw [← hgps] at _bh
       have hmFast :=
        _c1 _f full below _s outL incL
         req0 perm_true
         (PB._gp rB s0 s1 s2 _f below)
         (PB._fr rB s0 s1 s2 _f below)
         _bh
       set gpsFast:=FC._aT _f _f
        (FC._ad false full _f below _s outL incL
         _f 0 req0) 0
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
theorem _f0 (D z : Nat) (prs : List (Nat × Nat × Nat)) (acc : Nat) : FC._Z D z prs acc = PB._Z D z prs acc := by
 induction prs generalizing acc with
 | nil =>
   rfl
 | cons a ps ih =>
   rcases a with ⟨u,vBit,w3⟩
   simp only [FC._Z,PB._Z]
   exact ih _
theorem _gK (D : Nat) (prs : List (Nat × Nat × Nat)) (phiHist : List Nat) (ps : List (Nat × Nat × Nat)) (pA : Nat) : FC._aC D prs phiHist ps pA = pA + FC._aC D prs phiHist ps 0 := by
 induction ps generalizing pA with
 | nil =>
   simp [FC._aC]
 | cons a ps ih =>
   rcases a with ⟨off,z,wz⟩
   simp only [FC._aC]
   rw [ih (pA+FC._a phiHist off +
    wz * FC._Z D z prs 0)]
   rw [ih (0+FC._a phiHist off +
    wz * FC._Z D z prs 0)]
   omega
theorem _fD (pre : List Nat) (x : Nat) (suf : List Nat) : FC._a (pre ++ x :: suf) pre.length = x := by
 induction pre with
 | nil =>
   simp [FC._a]
 | cons a pre ih =>
   simpa [FC._a] using ih
theorem _f1
    (pd:Nat) (prePhi:List Nat) (hist:List PB._bC)
    (_bh:pd ∈ hist.map (fun h => h.mask)) :
    let p := FC._cU pd prePhi.length
      (hist.map (fun h => (h.mask,h.w)))
    (p.2,FC._a (prePhi ++ hist.map (fun h => h.phi)) p.1) =
      PB._bq pd hist := by
  induction hist generalizing prePhi with
  | nil =>
      simp at _bh
  | cons h hs ih =>
      cases heq:Nat.beq h.mask pd with
      | true =>
          simp only [List.map_cons,FC._cU,
            PB._bq,heq, ↓reduceIte,Prod.fst,Prod.snd]
          rw [_fD]
      | false =>
          have hne : h.mask ≠ pd := by
            intro _cm
            simp [_cm] at heq
          have hmem' : pd ∈ hs.map (fun h => h.mask) := by
            simp only [List.map_cons,List.mem_cons] at _bh
            rcases _bh with hm | hm
            · exact (hne hm.symm).elim
            · exact hm
          have ht:=ih (prePhi ++ [h.phi]) hmem'
          simpa only [List.map_cons,FC._cU,
            PB._bq,heq,Bool.false_eq_true, ↓reduceIte,
            List.length_append,List.length_singleton,List.append_assoc,
            List.singleton_append] using ht
theorem _hv
    (pd:Nat) (hist:List PB._bC)
    (_bh:pd ∈ hist.map (fun h => h.mask)) :
    let p := FC._cU pd 0 (hist.map (fun h => (h.mask, h.w)))
    (p.2,FC._a (hist.map (fun h => h.phi)) p.1) =
      PB._bq pd hist := by
  simpa using _f1 pd [] hist _bh
theorem _iX (_o : Nat) (outL ds : List Nat) (wHist : List (Nat × Nat)) (acc : List FC._gt) : FC._bs _o outL ds wHist acc = acc.reverse ++ FC._bs _o outL ds wHist [] := by
 induction ds generalizing wHist acc with
 | nil =>
   simp [FC._bs]
 | cons D ds ih =>
   cases h:FC._dm D wHist 0 outL 0 [] with
   | mk wD preds =>
     let pd : FC._gt :=
      {mask:=D
       isBCol:=Nat.beq (Nat.land D _o) _o
       w:=wD
       preds:=preds }
     simp only [FC._bs,h]
     change
      FC._bs _o outL ds ((D,wD) :: wHist)
        (pd :: acc) =
       acc.reverse ++
        FC._bs _o outL ds ((D,wD) :: wHist)
         [pd]
     rw [ih ((D,wD) :: wHist) (pd :: acc),
       ih ((D,wD) :: wHist) [pd]]
     simp [List.reverse_cons,List.append_assoc]
theorem _hw (pre ds : List Nat) (D z : Nat) (hd_sorted : (pre ++ D :: ds).Pairwise (· < ·)) (hd_pred : Nat.xor D (Nat.shiftLeft 1 z) = 0 ∨ Nat.xor D (Nat.shiftLeft 1 z) ∈ pre ++ D :: ds) (_dI : D.testBit z = true) : Nat.xor D (Nat.shiftLeft 1 z) ∈ (pre.reverse ++ [0]) := by
 have hlt:=OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z8 D z _dI
 have _fO:(D :: ds).Pairwise (· < ·) :=
  (List.pairwise_append.mp hd_sorted).2.1
 rcases hd_pred with _dM | _bh
 ·apply List.mem_append.mpr
  right
  rw [_dM]
  simp
 ·rcases List.mem_append.mp _bh with hp | ht
  ·apply List.mem_append.mpr
   left
   simpa using hp
  ·rcases List.mem_cons.mp ht with heq | ht
   ·omega
   ·have hgt:=(List.pairwise_cons.mp _fO).1 _ ht
    omega
theorem _ie
    (D:Nat) (prs:List (Nat × Nat × Nat))
    (hist:List PB._bC)
    (z0:Nat) (os:List Nat) (wA:Nat) (acc:List (Nat × Nat × Nat))
    (hpred:∀ i < os.length,
      D.testBit (z0+i)=true →
      Nat.land D (PB._a os i)=0 →
      Nat.xor D (Nat.shiftLeft 1 (z0+i)) ∈ hist.map (fun h => h.mask)) :
    let r := FC._dm D (hist.map (fun h => (h.mask, h.w))) z0 os wA acc
    (r.1,FC._aC D prs (hist.map (fun h => h.phi)) r.2 0) =
      (PB._D z0 os).foldl (fun (wP:Nat × Nat) (t:Nat × Nat × Nat) =>
        let (wAcc, pAcc) := wP
        let (z, zBit, outZ) := t
        if !Nat.beq (Nat.land D zBit) 0 && Nat.beq (Nat.land D outZ) 0 then
          let pd := Nat.xor D zBit
          let (wz, phz) := PB._bq pd hist
          let ew := PB._Z D z prs 0
          (wAcc+wz,pAcc+phz+wz * ew)
        else (wAcc,pAcc))
        (wA, FC._aC D prs (hist.map (fun h => h.phi)) acc 0) := by
  induction os generalizing z0 wA acc with
  | nil => rfl
  | cons outZ os ih =>
    have _fO:∀ i < os.length,
        D.testBit (z0+1+i)=true →
        Nat.land D (PB._a os i)=0 →
        Nat.xor D (Nat.shiftLeft 1 (z0+1+i)) ∈
          hist.map (fun h => h.mask) := by
      intro i hi hb ho
      have hi' : i + 1 < (outZ :: os).length := by
        simp only [List.length_cons]
        omega
      have hb' : D.testBit (z0 + (i + 1)) = true := by
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hb
      have ho' : Nat.land D (PB._a (outZ :: os) (i + 1)) = 0 := by
        simpa [PB._a] using ho
      have hm:=hpred (i+1) hi' hb' ho'
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hm
    cases _fM:(!Nat.beq (Nat.land D (Nat.shiftLeft 1 z0)) 0 &&
        Nat.beq (Nat.land D outZ) 0) with
    | false =>
      simpa only [FC._dm,PB._D,
        List.foldl_cons,_fM,Bool.false_eq_true, ↓reduceIte] using
        (ih (z0+1) wA acc _fO)
    | true =>
      have _dI : D.testBit z0 = true := by
        cases hb:D.testBit z0 with
        | false =>
          have hz:Nat.land D (Nat.shiftLeft 1 z0)=0 :=
            (OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z7 D z0).2 hb
          have hn : (!Nat.beq (Nat.land D (Nat.shiftLeft 1 z0)) 0) = true := by
            have hh:=_fM
            simp only [Bool.and_eq_true] at hh
            exact hh.1
          rw [hz] at hn
          cases hn
        | true => rfl
      have _iR : Nat.land D outZ = 0 := by
        have hh:=_fM
        simp only [Bool.and_eq_true] at hh
        exact Nat.eq_of_beq_eq_true hh.2
      have _bh:Nat.xor D (Nat.shiftLeft 1 z0) ∈
          hist.map (fun h => h.mask) := by
        have hm := hpred 0 (by simp) (by simpa using _dI)
          (by simpa [PB._a] using _iR)
        simpa using hm
      cases _kC:FC._cU
          (Nat.xor D (Nat.shiftLeft 1 z0)) 0
          (hist.map (fun h => (h.mask,h.w))) with
      | mk off wz =>
        have hlookup :
            (wz,FC._a (hist.map (fun h => h.phi)) off) =
              PB._bq (Nat.xor D (Nat.shiftLeft 1 z0)) hist := by
          simpa only [_kC] using
            (_hv (Nat.xor D (Nat.shiftLeft 1 z0)) hist _bh)
        have _ft :
            FC._aC D prs (hist.map (fun h => h.phi))
                ((off,z0,wz) :: acc) 0 =
              FC._aC D prs (hist.map (fun h => h.phi)) acc 0 +
                FC._a (hist.map (fun h => h.phi)) off +
                wz * PB._Z D z0 prs 0 := by
          rw [FC._aC,_gK,
            _f0]
          omega
        have hi:=ih (z0+1) (wA+wz) ((off,z0,wz) :: acc) _fO
        rw [_ft] at hi
        simpa only [FC._dm,PB._D,
          List.foldl_cons,_fM, ↓reduceIte,_kC,
          ← hlookup] using hi
def _bU
  (f:Bool → Nat → Nat → Bool) (prs:List (Nat × Nat × Nat)) :
  List FC._gt → List Nat → Bool
 | [],_ => true
 | pd :: rest,phiHist =>
  let pD := FC._aC pd.mask prs phiHist pd.preds 0
  f pd.isBCol pd.w pD && _bU f prs rest (pD :: phiHist)
theorem _hT (twoW : Nat) (prs : List (Nat × Nat × Nat)) (pds : List FC._gt) (phiHist : List Nat) : _bU (fun b w p => if !b then true else Nat.ble p (twoW * w)) prs pds phiHist = FC._e0 twoW prs pds phiHist := by
  induction pds generalizing phiHist with
  | nil => rfl
  | cons pd rest ih =>
    simp only [_bU,FC._e0,ih]
theorem _hg (mode : Nat) (prs : List (Nat × Nat × Nat)) (pds : List FC._gt) (phiHist : List Nat) : _bU (fun b w p => if !b then true else if Nat.beq mode 0 then Nat.ble p (2 * w) else if Nat.beq mode 1 then Nat.ble w p else Nat.ble w p && Nat.ble p (2 * w)) prs pds phiHist = FC._cy mode prs pds phiHist := by
  induction pds generalizing phiHist with
  | nil => rfl
  | cons pd rest ih =>
    simp only [_bU,FC._cy,ih]
theorem _fu (_o : Nat) (outL : List Nat) (f : Bool → Nat → Nat → Bool) (prs : List (Nat × Nat × Nat)) (ds : List Nat) : ∀ (pre : List Nat) (hist : List PB._bC), hist.map (fun h => h.mask) = pre.reverse ++ [0] → (pre ++ ds).Pairwise (· < ·) → (∀ D ∈ pre ++ ds, ∀ z < outL.length, D.testBit z = true → Nat.land D (PB._a outL z) = 0 → Nat.xor D (Nat.shiftLeft 1 z) = 0 ∨ Nat.xor D (Nat.shiftLeft 1 z) ∈ pre ++ ds) → (hist.all (fun h => f (Nat.beq (Nat.land h.mask _o) _o) h.w h.phi) && _bU f prs (FC._bs _o outL ds (hist.map (fun h => (h.mask, h.w))) []) (hist.map (fun h => h.phi))) = (PB._aK (PB._D 0 outL) prs ds hist).all (fun h => f (Nat.beq (Nat.land h.mask _o) _o) h.w h.phi) := by
  induction ds with
  | nil =>
    intro pre hist hmasks hsorted hpred
    simp only [FC._bs,List.reverse_nil,_bU,
      PB._aK,Bool.and_true]
  | cons D ds ih =>
    intro pre hist hmasks hsorted hpred
    have hcur : D ∈ pre ++ D :: ds := by simp
    have hlocal:∀ i < outL.length,
        D.testBit (0+i)=true →
        Nat.land D (PB._a outL i)=0 →
        Nat.xor D (Nat.shiftLeft 1 (0+i)) ∈
          hist.map (fun h => h.mask) := by
      intro i hi hb hz
      rw [hmasks]
      simpa only [Nat.zero_add] using
        (_hw pre ds D i hsorted
          (hpred D hcur i hi (by simpa using hb) hz) (by simpa using hb))
    have _ft:=_ie D prs hist 0 outL 0 [] hlocal
    cases hr:FC._dm D
        (hist.map (fun h => (h.mask,h.w))) 0 outL 0 [] with
    | mk w ps =>
      cases hf:(PB._D 0 outL).foldl
          (fun (wA,pA) (z,zBit,outZ) =>
            if !Nat.beq (Nat.land D zBit) 0 && Nat.beq (Nat.land D outZ) 0 then
              let pd := Nat.xor D zBit
              let (wz, phz) := PB._bq pd hist
              let ew := PB._Z D z prs 0
              (wA+wz,pA+phz+wz * ew)
            else (wA,pA)) (0,0) with
      | mk w' p' =>
        have heq :
            (w,FC._aC D prs
              (hist.map (fun h => h.phi)) ps 0) = (w', p') := by
          simpa only [hr,hf,FC._aC] using _ft
        have hw:w=w' := congrArg Prod.fst heq
        have hp:FC._aC D prs
            (hist.map (fun h => h.phi)) ps 0=p' := congrArg Prod.snd heq
        subst w'
        subst p'
        let hist' : List PB._bC :=
          { mask:=D,w:=w,
            phi:=FC._aC D prs
              (hist.map (fun h => h.phi)) ps 0 } :: hist
        have hm' : hist'.map (fun h => h.mask) =
            (pre ++ [D]).reverse ++ [0] := by
          simp [hist',List.reverse_append,hmasks]
        have hs' : ((pre ++ [D]) ++ ds).Pairwise (· < ·) := by
          simpa only [List.append_assoc,List.singleton_append] using hsorted
        have hp' : ∀ E ∈ (pre ++ [D]) ++ ds, ∀ z < outL.length,
            E.testBit z=true → Nat.land E (PB._a outL z)=0 →
            Nat.xor E (Nat.shiftLeft 1 z)=0 ∨
              Nat.xor E (Nat.shiftLeft 1 z) ∈ (pre ++ [D]) ++ ds := by
          simpa only [List.append_assoc,List.singleton_append] using hpred
        have hi:=ih (pre ++ [D]) hist' hm' hs' hp'
        simp only [FC._bs,hr]
        rw [_iX]
        simp only [List.reverse_cons,List.reverse_nil,List.nil_append,
          List.cons_append,_bU,PB._aK,hf]
        simpa only [hist',List.map_cons,List.all_cons,Bool.and_assoc,
          Bool.and_left_comm,Bool.and_comm] using hi
theorem _c2 (_o : Nat) (hbr : 0 < _o) (outL dlist : List Nat) (hd_sorted : dlist.Pairwise (· < ·)) (hd_pos : ∀ D ∈ dlist, 0 < D) (hd_pred : ∀ D ∈ dlist, ∀ z < outL.length, D.testBit z = true → Nat.land D (PB._a outL z) = 0 → Nat.xor D (Nat.shiftLeft 1 z) = 0 ∨ Nat.xor D (Nat.shiftLeft 1 z) ∈ dlist) (x y mode : Nat) : FC._q (FC._bs _o outL dlist [(0, 1)] []) x y mode = PB._q _o (PB._D 0 outL) dlist x y mode := by
 let f : Bool → Nat → Nat → Bool := fun b w p =>
  if !b then true
  else if Nat.beq mode 0 then Nat.ble p (2 * w)
  else if Nat.beq mode 1 then Nat.ble w p
  else Nat.ble w p && Nat.ble p (2 * w)
 have hg:=_fu _o outL f
  [(x,Nat.shiftLeft 1 y,3)] dlist []
  [{ mask:=0,w:=1,phi:=0 }]
  (by rfl)
  (by simpa using hd_sorted)
  (by simpa using hd_pred)
 have _dM : Nat.beq 0 _o = false := by
  cases hz:Nat.beq 0 _o with
  | false => rfl
  | true =>
   have heq:0=_o:=Nat.eq_of_beq_eq_true hz
   omega
 dsimp only [f] at hg
 rw [_hg] at hg
 simpa [FC._q,
  PB._q,_dM] using hg
theorem _hU (_o twoW : Nat) (hbr : 0 < _o) (outL dlist : List Nat) (hd_sorted : dlist.Pairwise (· < ·)) (hd_pos : ∀ D ∈ dlist, 0 < D) (hd_pred : ∀ D ∈ dlist, ∀ z < outL.length, D.testBit z = true → Nat.land D (PB._a outL z) = 0 → Nat.xor D (Nat.shiftLeft 1 z) = 0 ∨ Nat.xor D (Nat.shiftLeft 1 z) ∈ dlist) (prs : List (Nat × Nat × Nat)) : FC._e0 twoW prs (FC._bs _o outL dlist [(0, 1)] []) [0] = ((PB._aK (PB._D 0 outL) prs dlist [{ mask := 0, w := 1, phi := 0 }]).all fun h => if !Nat.beq (Nat.land h.mask _o) _o then true else Nat.ble h.phi (twoW * h.w)) := by
  let f : Bool → Nat → Nat → Bool := fun b w p =>
    if !b then true else Nat.ble p (twoW * w)
  have hg:=_fu _o outL f prs dlist []
    [{ mask:=0,w:=1,phi:=0 }]
    (by rfl)
    (by simpa using hd_sorted)
    (by simpa using hd_pred)
  have _dM : Nat.beq 0 _o = false := by
    cases hz:Nat.beq 0 _o with
    | false => rfl
    | true =>
      have heq:0=_o:=Nat.eq_of_beq_eq_true hz
      omega
  dsimp only [f] at hg
  rw [_hT] at hg
  simpa [_dM] using hg
theorem _eb (k s : Nat) (acc : List Nat) : FC._aN k s acc = PB._aN k s acc := by
 induction k generalizing s acc with
 | zero =>
   rfl
 | succ k ih =>
   simp only [FC._aN,PB._aN,ih]
theorem _iD (u v : Nat) (ps : List (Nat × Nat)) : FC._cv u v ps = PB._cv u v ps := by
 induction ps with
 | nil =>
   rfl
 | cons p ps ih =>
   cases p
   simp only [FC._cv,PB._cv,ih]
theorem _c3 (perm below : List Nat) (_M : List (Nat × Nat)) (raw : List Nat) (sumW : Nat) (acc : List (Nat × Nat × Nat)) : FC._O perm below _M raw sumW acc = PB._O perm below _M raw sumW acc := by
 cases raw with
 | nil =>
   rfl
 | cons uv rest =>
   cases rest with
   | nil =>
     rfl
   | cons w rest =>
     simp only [FC._O,
      PB._O,_bE,
      _U,_iD,
      _c3 perm below _M rest]
termination_by raw.length
theorem _fg (_f n _o : Nat) (below outL dlist : List Nat) (hbr : 0 < _o) (hd_sorted : dlist.Pairwise (· < ·)) (hd_pos : ∀ D ∈ dlist, 0 < D) (hd_pred : ∀ D ∈ dlist, ∀ z < outL.length, D.testBit z = true → Nat.land D (PB._a outL z) = 0 → Nat.xor D (Nat.shiftLeft 1 z) = 0 ∨ Nat.xor D (Nat.shiftLeft 1 z) ∈ dlist) (words : List Nat) : FC._W _f n below (FC._bs _o outL dlist [(0, 1)] []) words = PB._W _f n _o below (PB._D 0 outL) dlist words := by
 induction words with
 | nil =>
   rfl
 | cons w ws ih =>
   simp only [FC._W,
    PB._W,_U,
    _c2 _o hbr outL dlist hd_sorted hd_pos hd_pred,
    ih]
theorem _f2 (_o : Nat) (below outL dlist : List Nat) (hbr : 0 < _o) (hd_sorted : dlist.Pairwise (· < ·)) (hd_pos : ∀ D ∈ dlist, 0 < D) (hd_pred : ∀ D ∈ dlist, ∀ z < outL.length, D.testBit z = true → Nat.land D (PB._a outL z) = 0 → Nat.xor D (Nat.shiftLeft 1 z) = 0 ∨ Nat.xor D (Nat.shiftLeft 1 z) ∈ dlist) (_M : List (Nat × Nat)) (gps : List (List Nat)) (s : Nat) : FC._az below (FC._bs _o outL dlist [(0, 1)] []) _M gps s = PB._az _o below (PB._D 0 outL) dlist _M gps s := by
 induction gps generalizing s with
 | nil =>
   rfl
 | cons perm rest ih =>
   simp only [FC._az,PB._az,
    _eb,_c3,
    _hU _o _ hbr outL dlist hd_sorted hd_pos hd_pred,
    ih]
theorem _eG (rB s0 s1 s2 : Nat) (below outL incL pds tds : List Nat) (gps : List (List Nat)) (c : Nat) (hs0 : 1 ≤ s0) (hd_pred : ∀ D ∈ PB._ar below pds tds, ∀ z < outL.length, D.testBit z = true → Nat.land D (PB._a outL z) = 0 → Nat.xor D (Nat.shiftLeft 1 z) = 0 ∨ Nat.xor D (Nat.shiftLeft 1 z) ∈ PB._ar below pds tds) : FC._aE rB s0 s1 s2 below outL incL pds tds gps c = PB._aE rB s0 s1 s2 below outL incL pds tds gps c := by
 let _f := if Nat.beq rB 0 then s0 else if Nat.beq rB 1 then s0 + s1 else s0 + s1 + s2
 let _o := Nat.shiftLeft 1 _f - 1
 let ds := PB._ar below pds tds
 have hb : 1 ≤ _f := by
  dsimp [_f]
  split <;> (try split) <;> omega
 have hp : 2 ≤ 2 ^ _f := by
  calc
   2 = 2 ^ 1 := by decide
   _ ≤ 2 ^ _f := Nat.pow_le_pow_right (by omega) hb
 have hbr : 0 < _o := by
  dsimp [_o]
  rw [Nat.shiftLeft_eq]
  simp only [one_mul]
  omega
 have hprops:=PB._bI below pds tds
 have hsorted:ds.Pairwise (· < ·):=hprops.1
 have _dq:∀ D ∈ ds,0 < D:=hprops.2.1
 have hpred:∀ D ∈ ds, ∀ z < outL.length,
   D.testBit z=true → Nat.land D (PB._a outL z)=0 →
   Nat.xor D (Nat.shiftLeft 1 z)=0 ∨
    Nat.xor D (Nat.shiftLeft 1 z) ∈ ds:=hd_pred
 have hsingle :=
  _c2 _o hbr outL ds hsorted _dq hpred
 have hforced :=
  _fg _f below.length _o below outL ds hbr
   hsorted _dq hpred
 have _d2 :=
  _f2 _o below outL ds hbr hsorted _dq hpred
 dsimp only [_o,_f,ds,PB._ar] at hsingle hforced _d2
 simp only [FC._aE,PB._aE,
  _dD,_U,_aJ,_cb,
  hsingle,_eb,hforced,_d2]
set_option maxHeartbeats 0 in theorem _ec (cfg : FC._V) (depth s1 s2 : Nat) (below outL incL pds trs tds : List Nat) (tape : List Nat) (svIn svOut : List (List Nat)) (rem : List Nat) (h : FC._aB cfg depth s1 s2 below outL incL pds trs tds tape svIn = some (rem, svOut)) : ∀ x ∈ svIn, x ∈ svOut := by
 simp only [FC._aB] at h
 repeat' split at h
 all_goals simp_all [List.mem_cons]
 all_goals
  rcases h with ⟨_,hs⟩
  rw [← hs]
  exact fun x hx => List.mem_cons_of_mem _ hx
set_option maxHeartbeats 0 in set_option maxRecDepth 4096 in theorem _fE (cfg : FC._V) (steps : Nat) (stIn stOut : List (FC._K × List (List Nat))) (tape rem : List Nat) (svIn svOut : List (List Nat)) (h : FC._t cfg steps stIn tape svIn = some (stOut, rem, svOut)) : ∀ x ∈ svIn, x ∈ svOut := by
  induction steps generalizing stIn tape svIn with
  | zero =>
      simp only [FC._t,Option.some.injEq,
        Prod.mk.injEq] at h
      simp_all
  | succ steps ih =>
      cases stIn with
      | nil =>
          simp only [FC._t,Option.some.injEq,
            Prod.mk.injEq] at h
          simp_all
      | cons head tail =>
          rcases head with ⟨st,combos⟩
          cases combos with
          | nil =>
              simp only [FC._t] at h
              exact ih _ _ _ h
          | cons _j cRest =>
              simp only [FC._t] at h
              repeat' first
                | solve
                  | contradiction
                  | exact ih _ _ _ h
                  | (intro x hx
                     apply ih _ _ _ h x
                     apply _ec
                     · assumption
                     · exact hx)
                | split at h
set_option maxHeartbeats 0 in set_option maxRecDepth 4096 in theorem _fF (cfg : FC._V) (steps : Nat) (pre rest : List (FC._K × List (List Nat))) (tape remOut : List Nat) (svIn svOut : List (List Nat)) (hpre_ne : pre ≠ []) (hrest_ne : rest ≠ []) (h : FC._t cfg steps (pre ++ rest) tape svIn = some ([], remOut, svOut)) : ∃ k' < steps, ∃ tapeMid svMid, FC._t cfg k' rest tapeMid svMid = some ([], remOut, svOut) := by
  induction steps generalizing pre tape svIn with
  | zero =>
      simp only [FC._t,Option.some.injEq,
        Prod.mk.injEq] at h
      have he:pre ++ rest=[]:=h.1
      exact (hpre_ne (List.append_eq_nil_iff.mp he).1).elim
  | succ steps ih =>
      have ih' (p:List (FC._K × List (List Nat)))
          (t:List Nat) (sv:List (List Nat)) (hp:p ≠ [])
          (hh:FC._t cfg steps (p ++ rest) t sv =
            some ([],remOut,svOut)) :
          ∃ k' < steps+1, ∃ tapeMid svMid,
            FC._t cfg k' rest tapeMid svMid =
              some ([], remOut, svOut) := by
        obtain ⟨k,hk,tMid,svMid,hkres⟩:=ih p t sv hp hh
        exact ⟨k,Nat.lt_trans hk (Nat.lt_succ_self steps),tMid,svMid,hkres⟩
      cases pre with
      | nil => exact (hpre_ne rfl).elim
      | cons head preTail =>
          rcases head with ⟨st,combos⟩
          cases combos with
          | nil =>
              simp only [List.cons_append,FC._t] at h
              cases preTail with
              | nil =>
                  simp only [List.nil_append] at h
                  exact ⟨steps,Nat.lt_succ_self steps,tape,svIn,h⟩
              | cons a as =>
                  exact ih' (a :: as) tape svIn (by simp) h
          | cons _j cRest =>
              simp only [List.cons_append,FC._t] at h
              repeat' first
                | solve
                  | contradiction
                  | exact ih' ((st, cRest) :: preTail) _ _ (by simp)
                      (by simpa only [List.cons_append] using h)
                  | exact ih' (_ :: (st, cRest) :: preTail) _ _ (by simp)
                      (by simpa only [List.cons_append] using h)
                | split at h
def _aW (cfg:FC._V) (st:FC._K) (_j:List Nat) :
    Option FC._K :=
  if _j ∉ FC._al cfg st then none
  else if !FC._bA cfg.rB st.depth cfg.leafKind _j then none
  else
    let n := st.below.length
    let full := (Nat.shiftLeft 1 n) - 1
    let sz := _j.length
    match FC._cV full _j st.incL with
    | none => none
    | some ni0 =>
      let _iN :=
        if Nat.beq sz 1 then false
        else if Nat.beq sz 2 then
          FC._u (Nat.xor full (Nat.lor (FC._a _j 0) (FC._a _j 1))) st.rps
        else
          !Nat.beq (Nat.lor (Nat.lor (FC._a _j 0) (FC._a _j 1)) (FC._a _j 2)) full ||
          FC._u (Nat.xor full (Nat.lor (FC._a _j 0) (FC._a _j 1))) st.rps ||
          FC._u (Nat.xor full (Nat.lor (FC._a _j 0) (FC._a _j 2))) st.rps ||
          FC._u (Nat.xor full (Nat.lor (FC._a _j 1) (FC._a _j 2))) st.rps
      if _iN then none
      else
        let (nb, no, nrps, npds, ntrs, ntds) :=
          FC._X n full 0 _j st.below st.outL st.rps st.pds st.trs st.tds
        let ni := ni0 ++ FC._cj full (sz - 1) _j
        let o0 := FC._a no 0
        let o1 := FC._a no 1
        let _jd := if Nat.beq cfg.s0 2 then
          Nat.ble (FC._x (Nat.xor o0 (Nat.land o0 o1))+(6 - FC._a ni 1)) 1
        else
          let o2 := FC._a no 2
          Nat.ble (FC._x (Nat.xor o0 (Nat.land o0 o1))+(6 - FC._a ni 1)) 1 ||
          Nat.ble (FC._x (Nat.xor o0 (Nat.land o0 o2))+(6 - FC._a ni 2)) 1 ||
          Nat.ble (FC._x (Nat.xor o1 (Nat.land o1 o2))+(6 - FC._a ni 2)) 1
        if _jd then none
        else
          let ndepth := st.depth + 1
          let ns1 := if Nat.beq st.depth 0 then sz else st.s1
          let ns2 := if Nat.beq st.depth 1 then sz else st.s2
          let _Y := if Nat.beq cfg.rB 0 then 0 else if Nat.beq cfg.rB 1 then cfg.s0 else cfg.s0 + ns1
          if cfg.hasPrev && Nat.ble cfg.rB ndepth &&
             !FC._cn (FC._aQ (FC._ab _Y nb))
               (FC._cD cfg.prevPrefsBSTs ndepth) then none
          else if FC._dA cfg.leafKind cfg.rB ndepth cfg.s0 ns1 ns2 nb no ni then none
          else if Nat.ble 17 nb.length || Nat.ble 15 ndepth then none
          else
            some {
              depth:=ndepth,s1:=ns1,s2:=ns2,
              prevM:=Nat.shiftLeft ((Nat.shiftLeft 1 sz) - 1) n,
              below:=nb,outL:=no,incL:=ni,
              rps:=nrps,pds:=npds,trs:=ntrs,tds:=ntds
            }
def _ax (cfg:FC._V) (st:FC._K) :
  List (List Nat) → Option FC._K
 | [] => some st
 | _j :: rest =>
  match _aW cfg st _j with
  | none => none
  | some _I => _ax cfg _I rest
theorem _bu (cfg : FC._V) (st _I : FC._K) (_j : List Nat) (h : _aW cfg st _j = some _I) : _j ∈ FC._al cfg st := by
 by_contra hm
 simp [_aW,hm] at h
theorem _fh (cfg : FC._V) (st : FC._K) (tape _gP : List Nat) (survsIn sv1 : List (List Nat)) (hrB : cfg.rB ≤ st.depth) (_dq : 1 ≤ st.depth) (hprevSurv : cfg.hasPrev = true → FC._cn (FC._aQ (FC._ab (if Nat.beq cfg.rB 0 then 0 else if Nat.beq cfg.rB 1 then cfg.s0 else cfg.s0 + st.s1) st.below)) cfg.prevSurvsBST = true) (hlocal : ∃ gps, FC._ao cfg.leafKind cfg.rB cfg.s0 st.s1 st.s2 st.below st.outL st.incL st.trs = some gps ∧ ∀ c, FC._aE cfg.rB cfg.s0 st.s1 st.s2 st.below st.outL st.incL st.pds st.tds gps c ≠ some true) (hproc : FC._aB cfg st.depth st.s1 st.s2 st.below st.outL st.incL st.pds st.trs st.tds tape survsIn = some (_gP, sv1)) : st.below ∈ sv1 := by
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
   (cfg.hasPrev && !FC._cn
    (FC._aQ
     (FC._ab
      (if Nat.beq cfg.rB 0 then 0 else if Nat.beq cfg.rB 1 then cfg.s0 else cfg.s0+st.s1)
      st.below)) cfg.prevSurvsBST) = false := by
  cases he:cfg.hasPrev with
  | false => simp only [he,Bool.false_and]
  | true =>
   have hm:=hprevSurv he
   simp only [he,hm,Bool.not_true,Bool.and_false]
 rcases hlocal with ⟨gps,hlc,hnc⟩
 simp only [FC._aB,hb,hz,Bool.false_or,
  hp,Bool.false_eq_true,if_false,hlc] at hproc
 cases tape with
 | nil => simp at hproc
 | cons c rest =>
  cases hv:FC._aE cfg.rB cfg.s0 st.s1 st.s2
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
theorem _gk
    (cfg:FC._V) (k:Nat)
    (st0 _I:FC._K) (c0:List Nat) (cRest:List (List Nat))
    (stackRest:List (FC._K × List (List Nat)))
    (tape:List Nat) (survsIn:List (List Nat))
    (_gr:_aW cfg st0 c0=some _I) :
    FC._t cfg (k+1) ((st0,c0 :: cRest) :: stackRest) tape survsIn =
      match FC._aB cfg _I.depth _I.s1 _I.s2
          _I.below _I.outL _I.incL _I.pds _I.trs _I.tds tape survsIn with
      | none => none
      | some (t1,sv1) =>
        FC._t cfg k
          ((_I,FC._al cfg _I) :: (st0,cRest) :: stackRest)
          t1 sv1 := by
  classical
  have hm:=_bu cfg st0 _I c0 _gr
  simp only [_aW,if_neg (not_not.mpr hm)] at _gr
  dsimp only [FC._t]
  generalize hv :
    FC._X st0.below.length
      (Nat.shiftLeft 1 st0.below.length - 1) 0 c0 st0.below st0.outL
      st0.rps st0.pds st0.trs st0.tds=_b at _gr ⊢
  clear hv
  repeat' (split at _gr <;>
    try simp_all only [Bool.false_eq_true, ↓reduceIte,
      Option.some.injEq,reduceCtorEq])
  all_goals try (cases _gr; rfl)
  all_goals simp_all only [Bool.false_eq_true, ↓reduceIte,
    Option.some.injEq,reduceCtorEq]
private theorem _es (cfg : FC._V) (k : Nat) (child : FC._K × List (List Nat)) (rest : List (FC._K × List (List Nat))) (tape remOut : List Nat) (survsIn _bL : List (List Nat)) (hrest : rest ≠ []) (h : FC._t cfg k (child :: rest) tape survsIn = some ([], remOut, _bL)) : ∃ k' ≤ k, ∃ tapeMid svMid, FC._t cfg k' rest tapeMid svMid = some ([], remOut, _bL) := by
 obtain ⟨k',hk',tm,sm,hm⟩ :=
  _fF cfg k [child] rest tape remOut survsIn _bL
   (by simp) hrest (by simpa only [List.cons_append, List.nil_append] using h)
 exact ⟨k',Nat.le_of_lt hk',tm,sm,hm⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 8192 in theorem _gL (cfg : FC._V) (k : Nat) (st0 : FC._K) (_j : List Nat) (cRest : List (List Nat)) (stackRest : List (FC._K × List (List Nat))) (tape remOut : List Nat) (survsIn _bL : List (List Nat)) (hdfs : FC._t cfg (k + 1) ((st0, _j :: cRest) :: stackRest) tape survsIn = some ([], remOut, _bL)) : ∃ k' ≤ k, ∃ tapeMid svMid, FC._t cfg k' ((st0, cRest) :: stackRest) tapeMid svMid = some ([], remOut, _bL) := by
  dsimp only [FC._t] at hdfs
  repeat'
    first
    | exact ⟨k,le_rfl,tape,survsIn,hdfs⟩
    | exact _es cfg k _ ((st0,cRest) :: stackRest)
        _ remOut _ _bL (by simp) hdfs
    | contradiction
    | split at hdfs
theorem _fi (cfg : FC._V) (steps : Nat) (st0 _ag : FC._K) (cList : List (List Nat)) (stackRest : List (FC._K × List (List Nat))) (path : List (List Nat)) (tape remOut : List Nat) (survsIn _bL : List (List Nat)) (_iV : path ≠ []) (_ir : ∀ c rest, path = c :: rest → c ∈ cList) (_gl : _ax cfg st0 path = some _ag) (hdfs : FC._t cfg steps ((st0, cList) :: stackRest) tape survsIn = some ([], remOut, _bL)) (hrB : cfg.rB ≤ _ag.depth) (_dq : 1 ≤ _ag.depth) (hprevSurv : cfg.hasPrev = true → FC._cn (FC._aQ (FC._ab (if Nat.beq cfg.rB 0 then 0 else if Nat.beq cfg.rB 1 then cfg.s0 else cfg.s0 + _ag.s1) _ag.below)) cfg.prevSurvsBST = true) (hlocal : ∃ gps, FC._ao cfg.leafKind cfg.rB cfg.s0 _ag.s1 _ag.s2 _ag.below _ag.outL _ag.incL _ag.trs = some gps ∧ ∀ c, FC._aE cfg.rB cfg.s0 _ag.s1 _ag.s2 _ag.below _ag.outL _ag.incL _ag.pds _ag.tds gps c ≠ some true) : _ag.below ∈ _bL := by
 induction steps using Nat.strong_induction_on generalizing st0 cList stackRest path tape survsIn with
 | h steps ih =>
  cases steps with
  | zero =>
   simp [FC._t] at hdfs
  | succ k =>
   cases path with
   | nil => exact (_iV rfl).elim
   | cons c0 _hZ =>
    have _bh:c0 ∈ cList:=_ir c0 _hZ rfl
    cases cList with
    | nil => simp at _bh
    | cons _j cRest =>
     by_cases hceq:c0=_j
     ·subst _j
      cases _gr:_aW cfg st0 c0 with
      | none =>
       simp [_ax,_gr] at _gl
      | some _I =>
       have hrest : _ax cfg _I _hZ = some _ag := by
        simpa [_ax,_gr] using _gl
       rw [_gk cfg k st0 _I c0 cRest stackRest
        tape survsIn _gr] at hdfs
       cases hproc:FC._aB cfg _I.depth _I.s1 _I.s2
         _I.below _I.outL _I.incL _I.pds _I.trs _I.tds
         tape survsIn with
       | none =>
        simp [hproc] at hdfs
       | some result =>
        rcases result with ⟨t1,sv1⟩
        simp only [hproc] at hdfs
        cases _hZ with
        | nil =>
         simp only [_ax,Option.some.injEq] at hrest
         subst _I
         have hsurv:_ag.below ∈ sv1 :=
          _fh cfg _ag tape t1 survsIn sv1
           hrB _dq hprevSurv hlocal hproc
         exact _fE cfg k _ _ t1 remOut sv1 _bL
          hdfs _ag.below hsurv
        | cons c1 pTail =>
         have hmem1 : c1 ∈ FC._al cfg _I := by
          cases hn:_aW cfg _I c1 with
          | none => simp [_ax,hn] at hrest
          | some next =>
           exact _bu cfg _I next c1 hn
         apply ih k (Nat.lt_succ_self k)
          (st0:=_I)
          (cList:=FC._al cfg _I)
          (stackRest:=(st0,cRest) :: stackRest)
          (path:=c1 :: pTail) (tape:=t1) (survsIn:=sv1)
         ·simp
         ·intro c rest hp
          cases hp
          exact hmem1
         ·exact hrest
         ·exact hdfs
     ·have hmemRest : c0 ∈ cRest := by
       simp only [List.mem_cons] at _bh
       rcases _bh with heq | _bh
       ·exact False.elim (hceq (by simpa [eq_comm] using heq))
       ·exact _bh
      obtain ⟨k',hk,tapeMid,svMid,hdfsMid⟩ :=
       _gL cfg k st0 _j cRest stackRest tape remOut
        survsIn _bL hdfs
      apply ih k' (Nat.lt_succ_of_le hk)
       (st0:=st0) (cList:=cRest) (stackRest:=stackRest)
       (path:=c0 :: _hZ) (tape:=tapeMid) (survsIn:=svMid)
      ·simp
      ·intro c rest hp
       cases hp
       exact hmemRest
      ·exact _gl
      ·exact hdfsMid
end FE
namespace PF
theorem _c4 (P : Type) [PartialOrder P] (t : ℕ) : (PB._cO P (t + 1))ᶜ = PB._cA P t := by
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
      have _ft :
          x ∈ PB._cA P (t+1) ↔
            x ∈ PB._cA P t ∨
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
      change (¬ (x ∈ PB._cO P (t+1) ∧
        x ∉ PB._d P (t+1))) ↔
        x ∈ PB._cA P (t+1)
      rw [_ft]
      have _ew :
          x ∉ PB._cO P (t+1) ↔
            x ∈ PB._cA P t:=ih
      tauto
theorem _dG (P : Type) [PartialOrder P] (t : ℕ) (x : P) : x ∈ PB._cA P (t + 1) ↔ x ∈ PB._cA P t ∨ (∀ z : P, z < x → z ∈ PB._cA P t) := by
 classical
 have _ew (z:P) :
   z ∈ PB._cA P t ↔
    z ∉ PB._cO P (t + 1) := by
  rw [← _c4 P t]
  rfl
 have hc1:=Set.ext_iff.mp (_c4 P t) x
 have hc2:=Set.ext_iff.mp (_c4 P (t+1)) x
 simp only [Set.mem_compl_iff] at hc1 hc2
 rw [← hc2]
 change (¬ (x ∈ PB._cO P (t+1) ∧
  x ∉ {y ∈ PB._cO P (t+1) | ∀ z ∈ PB._cO P (t+1), ¬ z < y})) ↔ _
 rw [← hc1]
 constructor
 ·intro h
  by_cases hx:x ∈ PB._cO P (t+1)
  ·right
   intro z hzx
   by_contra hz
   have hzr : z ∈ PB._cO P (t + 1) := by
    by_contra hn
    exact hz ((_ew z).2 hn)
   apply h
   exact ⟨hx,fun hm => hm.2 z hzr hzx⟩
  ·exact Or.inl hx
 ·rintro (hx | hmin) ⟨hxr,hxnot⟩
  ·exact hx hxr
  ·exact hxnot ⟨hxr,fun z hzr hzx => (_ew z).1 (hmin z hzx) hzr⟩
theorem _fG (a b : Nat) : Nat.beq a b = true ↔ a = b := by
 induction a generalizing b with
 | zero =>
   cases b <;> simp [Nat.beq]
 | succ a ih =>
   cases b <;> simp [Nat.beq,ih]
theorem _ed (origDone curDone _bH : Nat) (bs : List Nat) (k : Nat) : (FC._bO origDone curDone _bH bs).testBit k = true ↔ curDone.testBit k = true ∨ (_bH ≤ k ∧ k < _bH + bs.length ∧ ∀ j, (Nat.xor (PB._a bs (k - _bH)) (Nat.shiftLeft 1 k)).testBit j = true → origDone.testBit j = true) := by
  induction bs generalizing curDone _bH with
  | nil =>
      simp only [FC._bO,List.length_nil,Nat.add_zero]
      constructor
      · exact Or.inl
      · rintro (h | ⟨h1,h2,_⟩)
        · exact h
        · omega
  | cons b bs ih =>
      let req := Nat.xor b (Nat.shiftLeft 1 _bH)
      have hcomm : Nat.land req origDone = Nat.land origDone req := by
        exact Nat.land_comm req origDone
      have _fM :
          Nat.beq (Nat.land req origDone) req=true ↔
            ∀ j, req.testBit j = true → origDone.testBit j = true := by
        rw [_fG,hcomm,
          OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z12]
      have _jh (c i:Nat) :
          (Nat.lor c (Nat.shiftLeft 1 i)).testBit k=true ↔
            c.testBit k = true ∨ i = k := by
        have hp : Nat.shiftLeft 1 i = 2 ^ i := by
          simp [Nat.shiftLeft,Nat.shiftLeft_eq]
        rw [hp]
        simp only [Nat.lor,Nat.testBit_bitwise,Nat.testBit_two_pow,
          Bool.or_false,Bool.or_eq_true,decide_eq_true_eq]
      have hhead :
          (if Nat.beq (Nat.land req origDone) req then
              Nat.lor curDone (Nat.shiftLeft 1 _bH)
            else curDone).testBit k=true ↔
            curDone.testBit k=true ∨
              (k=_bH ∧
                ∀ j, req.testBit j = true → origDone.testBit j = true) := by
        by_cases hp:∀ j,req.testBit j=true → origDone.testBit j=true
        · have hc:=_fM.mpr hp
          rw [hc]
          change (Nat.lor curDone (Nat.shiftLeft 1 _bH)).testBit k=true ↔ _
          rw [_jh]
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
            | true => exact False.elim (hp (_fM.mp h))
          rw [hc]
          change curDone.testBit k=true ↔ _
          constructor
          · exact Or.inl
          · rintro (h | ⟨_,h⟩)
            · exact h
            · exact False.elim (hp h)
      rw [FC._bO,ih,hhead]
      by_cases heq:k=_bH
      · subst k
        have _fO : ¬ _bH + 1 ≤ _bH := by omega
        have _jF : _bH < _bH + (b :: bs).length := by
          simp only [List.length_cons]
          omega
        simp only [_fO,false_and,or_false,Nat.sub_self,
          PB._a,le_refl,true_and,_jF,req]
      · by_cases _fO:_bH+1 ≤ k
        · have hstart : _bH ≤ k := by omega
          have hget :
              PB._a (b :: bs) (k - _bH) =
                PB._a bs (k - (_bH + 1)) := by
            have hk : k - _bH = (k - (_bH + 1)) + 1 := by omega
            rw [hk]
            rfl
          have _jF :
              (k < _bH+1+bs.length) ↔
                (k < _bH + (b :: bs).length) := by
            simp only [List.length_cons]
            omega
          simp only [heq,false_and,or_false,_fO,hstart,true_and,
            hget,_jF]
        · have hstart : ¬ _bH ≤ k := by omega
          simp only [heq,false_and,or_false,_fO,hstart]
lemma _iY (n done : Nat) (below : List Nat) : FC._bo (n + 1) done below = FC._bO (FC._bo n done below) (FC._bo n done below) 0 below := by
 induction n generalizing done with
 | zero => rfl
 | succ n ih =>
   simpa only [FC._bo] using
    ih (FC._bO done done 0 below)
theorem _dL (P:Type) [PartialOrder P] [Fintype P]
    (_e:P → P → Prop) (r t k:ℕ) :
    let _b := PB._i P _e r
    let below := PB._c _b
    (FC._bo (t+1) 0 below).testBit k=true ↔
      ∃ hk : k < _b.length, _b[k] ∈ PB._cA P t := by
  classical
  let _b := PB._i P _e r
  let below := PB._c _b
  change (FC._bo (t+1) 0 below).testBit k=true ↔
    ∃ hk:k < _b.length,_b[k] ∈ PB._cA P t
  have _as:_b.Nodup :=
    PB._by P _e r
  have hxor (k:ℕ) (hk:k < _b.length) (j:ℕ) :
      (Nat.xor (PB._a below k) (Nat.shiftLeft 1 k)).testBit j =
          true ↔
        ∃ hj : j < _b.length, _b[j] < _b[k] := by
    by_cases hjk:j=k
    · subst j
      simp [below,Nat.testBit_xor,Nat.shiftLeft_eq,Nat.testBit_two_pow,
        PB._T _b hk k,hk]
    · have hle :
          (∃ hj:j < _b.length,_b[j] ≤ _b[k]) ↔
            (∃ hj : j < _b.length, _b[j] < _b[k]) := by
        constructor
        · rintro ⟨hj,h⟩
          refine ⟨hj,lt_of_le_of_ne h ?_⟩
          intro he
          have hi : (⟨j, hj⟩ : Fin _b.length) = ⟨k, hk⟩ := by
            first
            | exact _as.get_injective he
            | exact?
          exact hjk (congrArg Fin.val hi)
        · rintro ⟨hj,h⟩
          exact ⟨hj,le_of_lt h⟩
      simp [below,Nat.testBit_xor,Nat.shiftLeft_eq,Nat.testBit_two_pow,
        PB._T _b hk j,
        hjk,Ne.symm hjk,hle]
  have _i8 (k:ℕ) (hk:k < _b.length) (z:P) (hz:z < _b[k]) :
      ∃ j, ∃ hj : j < _b.length, _b[j] = z := by
    have hx:_b[k] ∈ PB._aw P r :=
      (PB._be P _e r _b[k]).mp
        (List.getElem_mem hk)
    have hz' : z ∈ PB._aw P r :=
      PB._cR P r _b[k] hx z (le_of_lt hz)
    have hzmem:z ∈ _b :=
      (PB._be P _e r z).mpr hz'
    exact List.mem_iff_getElem.mp hzmem
  have _dM (x:P) :
      x ∈ PB._cA P 0 ↔ ∀ z : P, ¬ z < x := by
    simp [PB._cA,PB._bb]
  induction t generalizing k with
  | zero =>
      have _ft :
          (FC._bo 1 0 below).testBit k=true ↔
            k < _b.length ∧
              ∀ j,(Nat.xor (PB._a below k)
                (Nat.shiftLeft 1 k)).testBit j = true → False := by
        simpa [FC._bo,below,
          PB._m] using
            (_ed 0 0 0 below k)
      rw [_ft]
      constructor
      · rintro ⟨hk,h⟩
        refine ⟨hk,(_dM _).2 ?_⟩
        intro z hz
        obtain ⟨j,hj,hjz⟩:=_i8 k hk z hz
        apply h j
        apply (hxor k hk j).2
        exact ⟨hj, by simpa [hjz] using hz⟩
      · rintro ⟨hk,hx⟩
        refine ⟨hk, ?_⟩
        intro j hjbit
        obtain ⟨hj,hjlt⟩:=(hxor k hk j).1 hjbit
        exact (_dM _).1 hx _b[j] hjlt
  | succ t ih =>
      have _ft :
          (FC._bo (t+2) 0 below).testBit k=true ↔
            (FC._bo (t+1) 0 below).testBit k=true ∨
              (k < _b.length ∧
                ∀ j,(Nat.xor (PB._a below k)
                  (Nat.shiftLeft 1 k)).testBit j=true →
                    (FC._bo (t + 1) 0 below).testBit j = true) := by
        rw [show t + 2 = (t + 1) + 1 by omega, _iY,
          _ed]
        simp only [Nat.zero_le,zero_add,true_and,Nat.sub_zero,
          show below.length=_b.length from
            PB._m _b]
      change (FC._bo (t+2) 0 below).testBit k=true ↔ _
      rw [_ft]
      constructor
      · intro h
        rcases h with h | ⟨hk,h⟩
        · obtain ⟨hk,hx⟩:=(ih k).1 h
          exact ⟨hk,(_dG P t _b[k]).2 (Or.inl hx)⟩
        · refine ⟨hk,(_dG P t _b[k]).2 (Or.inr ?_)⟩
          intro z hz
          obtain ⟨j,hj,hjz⟩:=_i8 k hk z hz
          have hjbit := (hxor k hk j).2 ⟨hj, by simpa [hjz] using hz⟩
          obtain ⟨hj',hjmem⟩:=(ih j).1 (h j hjbit)
          simpa [hjz] using hjmem
      · rintro ⟨hk,hx⟩
        rcases (_dG P t _b[k]).1 hx with hx | hx
        · exact Or.inl ((ih k).2 ⟨hk,hx⟩)
        · refine Or.inr ⟨hk, ?_⟩
          intro j hjbit
          obtain ⟨hj,hjlt⟩:=(hxor k hk j).1 hjbit
          exact (ih j).2 ⟨hj,hx _b[j] hjlt⟩
lemma _dV
  (P:Type) [PartialOrder P] [Fintype P]
  (_e:P → P → Prop) (r t:ℕ) :
  ({a:P | a ∈ PB._i P _e r ∧
    a ∈ PB._cA P t}:Set P) =
   PB._cA P t ∩ PB._aw P r := by
 ext a
 simp only [Set.mem_setOf_eq,Set.mem_inter_iff,
  PB._be,and_comm]
lemma _dH (P : Type) [PartialOrder P] [Fintype P] (_e : P → P → Prop) (r t : ℕ) : (PB._c (PB._i P _e r)).take (PB._k P _e r t).length = PB._c (PB._k P _e r t) := by
  by_cases ht:t ≤ Fintype.card P
  · obtain ⟨suf,hs,hn⟩ :=
      PB._af P _e r t
        (Fintype.card P) ht
    have hf:=PB._a8
      P _e r (Fintype.card P) (le_refl _)
    rw [← hf,hs]
    exact PB._ch _ _ hn
  · have ht' : Fintype.card P ≤ t := by omega
    rw [PB._a8 P _e r t ht']
    rw [← PB._m
      (PB._i P _e r)]
    simp
theorem _ct (P : Type) [PartialOrder P] [Fintype P] (_e : P → P → Prop) (r t : ℕ) (_b0 : (PB._i P _e r).length ≤ 16) : FC._b2 t (PB._c (PB._i P _e r)) = PB._c (PB._k P _e r t) := by
 classical
 have hc :
   (PB._cA P t ∩ PB._aw P r).ncard =
    (PB._k P _e r t).length := by
  rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  have heq :
    (Set.toFinite
     (PB._cA P t ∩ PB._aw P r)).toFinset =
     (PB._k P _e r t).toFinset := by
   ext x
   simp only [Set.Finite.mem_toFinset,List.mem_toFinset,
    PB._aF]
  rw [heq,List.toFinset_card_of_nodup
   (PB._a7 P _e r t)]
 have hcount :=
  (PB._aL
   (PB._i P _e r)
   (PB._by P _e r) _b0
   (FC._bo (t+1) 0
    (PB._c
     (PB._i P _e r)))
   (fun a => a ∈ PB._cA P t)
   (_dL P _e r t)).1
 rw [_dV P _e r t,hc] at hcount
 dsimp only [FC._b2]
 rw [FE._aJ,hcount]
 exact _dH P _e r t
theorem _fj (P:Type) [PartialOrder P] [Fintype P]
  (_d6:∀ w:P,({z:P | ¬ w ≤ z ∧ ¬ z ≤ w}:Set P).ncard≤6)
  (_c5 :
   let cnt (_gS : List (P × P)) :=
    Nat.card {σ : P ≃ Fin (Fintype.card P) //
     (∀ a b:P,a < b → σ a < σ b) ∧ ∀ c ∈ _gS, σ c.1 < σ c.2}
   ¬ (∃ x y u v:P,x ≠ y∧u ≠ v ∧
    ∀ p ∈ [(x,y),(y,x)], ∀ q ∈ [(u,v),(v,u)],
     cnt [p]+cnt [p,q] ≤ cnt []))
  (_dq:0 < PB._bx P [])
  (Q:Set P) (hQ_down:∀ w ∈ Q, ∀ z:P,z ≤ w → z ∈ Q)
  {u v:P} (huQ:u ∈ Q) (hvQ:v ∈ Q)
  (hnuv:¬ u ≤ v) (hnvu:¬ v ≤ u)
  (hheavy:2 * PB._bx P [] < 3 * PB._bx P [(u,v)]) :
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
  PB._fe P _c5 u v
   ⟨_dq,hheavy⟩ hnuv hnvu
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
  exact le_trans hc (_d6 v)
 have _iR : incOut.ncard ≤ slV := by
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
  exact le_trans (Set.ncard_le_ncard hdiffSub (Set.toFinite _)) _iR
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
  intro _dM a ha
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
 ·rintro ⟨_dM,_hV,_is⟩
  apply h1
  constructor
  ·intro a hav
   by_contra hau
   have ha:a ∈ dmQ :=
    ⟨hQ_down v hvQ a (le_of_lt hav),hav,hau⟩
   simpa [_hV] using ha
  ·intro a b hua hnva hub hnvb
   have haP:a ∈ dpP:=⟨hua,hnva⟩
   have hbP:b ∈ dpP:=⟨hub,hnvb⟩
   have haQ:a ∈ dpQ:=⟨hinside _dM a haP,hua,hnva⟩
   have hbQ:b ∈ dpQ:=⟨hinside _dM b hbP,hub,hnvb⟩
   exact _is a haQ b hbQ
 ·rintro ⟨_dM,_hV,_is⟩
  apply h2
  constructor
  ·intro a hua
   by_contra hnva
   have haP:a ∈ dpP:=⟨hua,hnva⟩
   have haQ:a ∈ dpQ:=⟨hinside _dM a haP,hua,hnva⟩
   simpa [_hV] using haQ
  ·intro a b hav hnau hbv hnbu
   have haQ:a ∈ dmQ :=
    ⟨hQ_down v hvQ a (le_of_lt hav),hav,hnau⟩
   have hbQ:b ∈ dmQ :=
    ⟨hQ_down v hvQ b (le_of_lt hbv),hbv,hnbu⟩
   exact _is a haQ b hbQ
private theorem _a9
  (P:Type) [PartialOrder P] [Fintype P]
  (_e:P → P → Prop) (r ndepth b:ℕ)
  (_iv:({x:P | ∀ z:P, ¬ z < x}:Set P).ncard=2)
  (_bi:∀ x ∈ ({x:P | ∀ z:P, ¬ z < x}:Set P),
   ({z:P | ¬ x ≤ z ∧ ¬ z ≤ x}:Set P).ncard ≤ b)
  (i:ℕ) (hi:i < 2) :
  PB._a
   (PB._w
    (PB._k P _e r ndepth)) i ≤ b := by
 classical
 let pre := PB._k P _e r 0
 let _b := PB._k P _e r ndepth
 have hpre:pre=PB._ai _e
   (PB._d P 0):=rfl
 have _cc : pre.length = 2 := by
  rw [hpre,PB._au,
   PB._bb,_iv]
 obtain ⟨suf,hs,_⟩ :=
  PB._af P _e r 0 ndepth
   (Nat.zero_le _)
 change _b=pre ++ suf at hs
 have hipre : i < pre.length := by omega
 have hiverts : i < _b.length := by
  rw [hs,List.length_append]
  omega
 have heq : _b[i] = pre[i] := by
  simp [hs,hipre]
 have _bh : _b[i] ∈ PB._d P 0 := by
  apply (PB._aV _e
   (PB._d P 0) _b[i]).1
  rw [← hpre,heq]
  exact List.getElem_mem ..
 have hmin : _b[i] ∈ ({x : P | ∀ z : P, ¬ z < x} : Set P) := by
  simpa only [PB._bb] using _bh
 have _kd :
   ({z:P | z ∈ _b ∧ ¬ _b[i] ≤ z ∧ ¬ z ≤ _b[i]}:Set P) ⊆
    {z : P | ¬ _b[i] ≤ z ∧ ¬ z ≤ _b[i]} := by
  intro z hz
  exact ⟨hz.2.1,hz.2.2⟩
 change PB._a
  (PB._w _b) i ≤ b
 rw [PB._aG _b
  (PB._a7 P _e r ndepth) hiverts]
 exact le_trans (Set.ncard_le_ncard _kd (Set.toFinite _)) (_bi _ hmin)
private theorem _cl (n : ℕ) (h : n ≤ 3) : Nat.ble 4 n = false := by
 have hn : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
 rcases hn with h | h | h | h <;> subst n <;> decide
private theorem _cq (n : ℕ) (h : n ≤ 4) : Nat.ble 5 n = false := by
 have hn : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
 rcases hn with h | h | h | h | h <;> subst n <;> decide
theorem _do (P:Type) [PartialOrder P] [Fintype P]
  (_e:P → P → Prop) (lk r ndepth:ℕ)
  (hlk:PB._bn lk P) :
  let _b := PB._k P _e r ndepth
  let ni := PB._w _b
  (Nat.beq lk 3 && (Nat.ble 4 (FC._a ni 0) || Nat.ble 4 (FC._a ni 1)))=false ∧
  (Nat.beq lk 4 && (Nat.ble 5 (FC._a ni 0) || Nat.ble 5 (FC._a ni 1))) = false := by
 classical
 dsimp only
 constructor
 ·by_cases h3:lk=3
  ·subst lk
   simp only [PB._bn, ↓reduceIte] at hlk
   have h0:=_a9 P _e r ndepth 3
    hlk.1 hlk.2.2.2 0 (by omega)
   have h1:=_a9 P _e r ndepth 3
    hlk.1 hlk.2.2.2 1 (by omega)
   have hb0:=_cl _ h0
   have hb1:=_cl _ h1
   simp [FE._U,hb0,hb1]
  ·simp [h3]
 ·by_cases h4:lk=4
  ·subst lk
   simp only [PB._bn, ↓reduceIte] at hlk
   have h0:=_a9 P _e r ndepth 4
    hlk.1 hlk.2.2.2.1 0 (by omega)
   have h1:=_a9 P _e r ndepth 4
    hlk.1 hlk.2.2.2.1 1 (by omega)
   have hb0:=_cq _ h0
   have hb1:=_cq _ h1
   simp [FE._U,hb0,hb1]
  ·simp [h4]
theorem _fk (P:Type) [PartialOrder P] [Fintype P]
  (_d6:∀ u:P,({z:P | ¬ u ≤ z ∧ ¬ z ≤ u}:Set P).ncard≤6)
  (_fv:¬ (∃ x y:P,x ≠ y∧(∀ k:P,x < k ↔ y < k) ∧
   ∀ p ∈ [(x,y),(y,x)], ∀ a b:P,a < p.1 → ¬ a < p.2 → b < p.1 → ¬ b < p.2 →
    b < a∨a=b∨a < b))
  (_e:P → P → Prop) (r ndepth:ℕ) :
  let _b := PB._k P _e r ndepth
  let nb := PB._c _b
  let no := PB._C _b
  let ni := PB._w _b
  let n := nb.length
  let full := (Nat.shiftLeft 1 n) - 1
  let _s := FC._a0 0 nb
  FC._bv full n nb _s no ni n 0 = false := by
 classical
 let Q : Set P := PB._cA P ndepth ∩ PB._aw P r
 let _b := PB._k P _e r ndepth
 let below := PB._c _b
 let outL := PB._C _b
 let incL := PB._w _b
 let n := _b.length
 let full := Nat.shiftLeft 1 n - 1
 let _s := (PB._l n 0).map fun i =>
  Nat.xor (PB._a below i) (Nat.shiftLeft 1 i)
 have _cc:below.length=n:=PB._m _b
 have hQdown : ∀ x ∈ Q, ∀ z : P, z ≤ x → z ∈ Q := by
  intro x hx z hzx
  exact ⟨PB._eS P ndepth x hx.1 z hzx,
   PB._cR P r x hx.2 z hzx⟩
 have _bh : ∀ z : P, z ∈ _b ↔ z ∈ Q := by
  intro z
  exact PB._aF P _e r ndepth z
 have _as:_b.Nodup :=
  PB._a7 P _e r ndepth
 have hltbit (i k:ℕ) (hi:i < n) (hk:k < n) :
   (PB._a _s i).testBit k =
    decide (_b[k] < _b[i]) := by
  have hget:PB._a _s i =
    Nat.xor (PB._a below i) (Nat.shiftLeft 1 i) := by
   dsimp [_s]
   rw [PB._i0 _ _ _
    (by simpa [PB._c6] using hi)]
   rw [PB._fq]
   simp
  rw [hget]
  change ((PB._a below i) ^^^ (1 <<< i)).testBit k=_
  rw [Nat.testBit_xor,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow]
  rw [show (PB._a below i).testBit k =
    decide (_b[k] ≤ _b[i]) by
   simpa [below,n,hk] using
    PB._T _b hi k]
  by_cases hki:k=i
  ·subst k
   simp
  ·have hne : _b[k] ≠ _b[i] := by
    intro heq
    have : k = i := by
     simpa [_as.getElem_inj_iff] using heq
    exact hki this
   simp [hki,Ne.symm hki,hne,lt_iff_le_and_ne]
 have _b1 (k : ℕ) (hk : k < n) : full.testBit k = true := by
  simp [full,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,hk]
 have houtbit (i k:ℕ) (hi:i < n) (hk:k < n) :
   (PB._a outL i).testBit k =
    decide (_b[i] < _b[k]) := by
  simpa [outL,n,hk] using
   PB._aM _b hi k
 have hbelowbit (i k:ℕ) (hi:i < n) (hk:k < n) :
   (PB._a below i).testBit k =
    decide (_b[k] ≤ _b[i]) := by
  simpa [below,n,hk] using
   PB._T _b hi k
 have _is (u v:ℕ) (hu:u < n) (hv:v < n)
   (hc:PB._E below
    (Nat.land (PB._a _s u)
     (Nat.xor full (PB._a _s v)))=true) :
   ∀ a ∈ Q, ∀ b ∈ Q,
    a < _b[u] → ¬ a < _b[v] →
    b < _b[u] → ¬ b < _b[v] → a ≤ b ∨ b ≤ a := by
  intro a ha b hb hau hav hbu hbv
  have ha' : a ∈ _b:=(_bh a).2 ha
  have hb' : b ∈ _b:=(_bh b).2 hb
  obtain ⟨i,hi,hia⟩:=List.mem_iff_getElem.mp ha'
  obtain ⟨j,hj,hjb⟩:=List.mem_iff_getElem.mp hb'
  have hi' : i < n:=hi
  have hj' : j < n:=hj
  have hmi:(Nat.land (PB._a _s u)
    (Nat.xor full (PB._a _s v))).testBit i = true := by
   change ((PB._a _s u) &&&
    (full ^^^ PB._a _s v)).testBit i=true
   rw [Nat.testBit_and,Nat.testBit_xor,hltbit u i hu hi',
    hltbit v i hv hi',_b1 i hi']
   simp [hia,hau,hav]
  have hmj:(Nat.land (PB._a _s u)
    (Nat.xor full (PB._a _s v))).testBit j = true := by
   change ((PB._a _s u) &&&
    (full ^^^ PB._a _s v)).testBit j=true
   rw [Nat.testBit_and,Nat.testBit_xor,hltbit u j hu hj',
    hltbit v j hv hj',_b1 j hj']
   simp [hjb,hbu,hbv]
  by_cases hij:i=j
  ·subst j
   exact Or.inl (le_of_eq (hia.symm.trans hjb))
  ·have hc' := (PB._hp below _).1 hc
    i (by simpa [_cc] using hi') j (by simpa [_cc] using hj')
    hmi hmj hij
   rcases hc' with hc' | hc'
   ·left
    rw [hbelowbit j i hj' hi'] at hc'
    simpa [hia,hjb] using of_decide_eq_true hc'
   ·right
    rw [hbelowbit i j hi' hj'] at hc'
    simpa [hia,hjb] using of_decide_eq_true hc'
 have hfalse:((PB._l n 0).any fun x =>
   Nat.beq (PB._a incL x) 6 &&
   (PB._l (n - (x+1)) (x+1)).any fun y =>
    Nat.beq (PB._a incL y) 6 &&
    Nat.beq (PB._a outL x)
     (PB._a outL y) &&
    PB._E below
     (Nat.land (PB._a _s x)
      (Nat.xor full (PB._a _s y))) &&
    PB._E below
     (Nat.land (PB._a _s y)
      (Nat.xor full (PB._a _s x)))) = false := by
  cases hbad:(PB._l n 0).any (fun x =>
   Nat.beq (PB._a incL x) 6 &&
   (PB._l (n - (x+1)) (x+1)).any (fun y =>
    Nat.beq (PB._a incL y) 6 &&
    Nat.beq (PB._a outL x)
     (PB._a outL y) &&
    PB._E below
     (Nat.land (PB._a _s x)
      (Nat.xor full (PB._a _s y))) &&
    PB._E below
     (Nat.land (PB._a _s y)
      (Nat.xor full (PB._a _s x))))) with
  | false => rfl
  | true =>
   obtain ⟨x,hxmem,hx⟩:=List.any_eq_true.mp hbad
   have hxlt : x < n := by
    have:=(PB._hz n 0 x).1 hxmem
    omega
   simp only [Bool.and_eq_true] at hx
   obtain ⟨hxinc,hyany⟩:=hx
   obtain ⟨y,hymem,hy⟩:=List.any_eq_true.mp hyany
   have hyrange :=
    (PB._hz (n - (x+1)) (x+1) y).1 hymem
   have hxy : x < y := by omega
   have hylt : y < n := by omega
   simp only [Bool.and_eq_true,and_assoc] at hy
   obtain ⟨hyinc,_iR,hc1,hc2⟩:=hy
   have hxQ:_b[x] ∈ Q:=(_bh _).1 (List.getElem_mem hxlt)
   have hyQ:_b[y] ∈ Q:=(_bh _).1 (List.getElem_mem hylt)
   have hne : _b[x] ≠ _b[y] := by
    intro heq
    have : x = y := by
     simpa [_as.getElem_inj_iff] using heq
    omega
   have hxinc' :
     ({z:P | z ∈ Q ∧ ¬ _b[x] ≤ z ∧ ¬ z ≤ _b[x]}:Set P).ncard =
      6 := by
    have h:=PB._aG _b _as hxlt
    have heq:=Nat.eq_of_beq_eq_true hxinc
    rw [show PB._a incL x=_ from h] at heq
    simpa only [_bh] using heq
   have hyinc' :
     ({z:P | z ∈ Q ∧ ¬ _b[y] ≤ z ∧ ¬ z ≤ _b[y]}:Set P).ncard =
      6 := by
    have h:=PB._aG _b _as hylt
    have heq:=Nat.eq_of_beq_eq_true hyinc
    rw [show PB._a incL y=_ from h] at heq
    simpa only [_bh] using heq
   have hout' : PB._a outL x =
     PB._a outL y:=Nat.eq_of_beq_eq_true _iR
   have houtQ : ∀ k ∈ Q, _b[x] < k ↔ _b[y] < k := by
    intro k hk
    have hk' : k ∈ _b:=(_bh k).2 hk
    obtain ⟨i,hi,hik⟩:=List.mem_iff_getElem.mp hk'
    have hi' : i < n:=hi
    have hb:=congrArg (fun m:ℕ => m.testBit i) hout'
    rw [houtbit x i hxlt hi',houtbit y i hylt hi'] at hb
    simpa [hik] using hb
   exact False.elim
    (OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z28 P _d6 _fv Q
     hQdown hxQ hyQ hne hxinc' hyinc' houtQ
     (_is x y hxlt hylt hc1) (_is y x hylt hxlt hc2))
 simp only [FE._dF,
  FE._dO]
 simpa [_b,below,outL,incL,n,full,_s,_cc] using hfalse
theorem _iE (mask rem v bound : Nat) (a b : List Nat) (h : ∀ i, i < bound → FC._a a i = FC._a b i) (hv : v + rem ≤ bound) : FC._c7 mask rem v a = FC._c7 mask rem v b := by
 induction rem generalizing v with
 | zero => rfl
 | succ rem ih =>
   simp only [FC._c7]
   rw [h v (by omega), ih (v + 1) (by omega)]
theorem _f3 (a b : List Nat) (bound rem v : Nat) (acc : List Nat) (h : ∀ i, i < bound → FC._a a i = FC._a b i) (hv : v + rem ≤ bound) : FC._ac a rem v acc = FC._ac b rem v acc := by
 induction rem generalizing v acc with
 | zero => rfl
 | succ rem ih =>
   simp only [FC._ac]
   rw [h v (by omega), h (v - 1) (by omega)]
   apply ih
   omega
theorem _hh (r s0 s1 s2 _f : Nat) (a b : List Nat) (h : ∀ i, i < _f → FC._a a i = FC._a b i) : FC._ay r s0 s1 s2 _f a = FC._ay r s0 s1 s2 _f b := by
 have _d2 (lim v:Nat) (acc:List Nat) (hlim:lim ≤ _f) :
   FC._ac a (lim - v) v acc =
    FC._ac b (lim - v) v acc := by
  by_cases hv:lim ≤ v
  ·simp [Nat.sub_eq_zero_of_le hv,FC._ac]
  ·apply _f3 a b _f (lim - v) v acc h
   omega
 have hlim1 :
   (if Nat.ble _f (s0 + s1) then _f else s0 + s1) ≤ _f := by
  split <;> simp_all <;> omega
 have hlim2 :
   (if Nat.ble _f (s0 + s1 + s2) then _f else s0 + s1 + s2) ≤ _f := by
  split <;> simp_all <;> omega
 have h0 :
   FC._c7 (Nat.shiftLeft 1 _f - 1) _f 0 a =
    FC._c7 (Nat.shiftLeft 1 _f - 1) _f 0 b :=
  _iE _ _ _ _ _ _ h (by omega)
 have hloop1 (acc:List Nat) :
   FC._ac a
     ((if Nat.ble _f (s0+s1) then _f else s0+s1) - (s0+1))
     (s0+1) acc =
    FC._ac b
     ((if Nat.ble _f (s0+s1) then _f else s0+s1) - (s0+1))
     (s0+1) acc :=
  _d2 _ _ acc hlim1
 have hloop2 (acc:List Nat) :
   FC._ac a
     ((if Nat.ble _f (s0+s1+s2) then _f else s0+s1+s2) -
      (s0+s1+1))
     (s0+s1+1) acc =
    FC._ac b
     ((if Nat.ble _f (s0+s1+s2) then _f else s0+s1+s2) -
      (s0+s1+1))
     (s0+s1+1) acc :=
  _d2 _ _ acc hlim2
 simp only [FC._ay,h0,hloop1,hloop2]
theorem _eH (P:Type) [PartialOrder P] [Fintype P]
  (_hi:3 ≤ Fintype.card P)
  (_e:P → P → Prop) (r ndepth:ℕ)
  (hr:r≤2) (hr_le:r ≤ ndepth) :
  let _b := PB._k P _e r ndepth
  let fullVerts := PB._i P _e r
  let s0 := (PB._d P 0).ncard
  let ns1 := (PB._d P 1 ∩ PB._aw P r).ncard
  let ns2 := if ndepth ≤ 1 then 0 else (PB._d P 2 ∩ PB._aw P r).ncard
  let s2_full := (PB._d P 2 ∩ PB._aw P r).ncard
  let _f := if Nat.beq r 0 then s0 else if Nat.beq r 1 then s0 + ns1 else s0 + ns1 + ns2
  _f=PB._P r s0 ns1 s2_full ∧
  _f=(PB._k P _e r r).length ∧
  _f ≤ _b.length ∧
  _f ≤ fullVerts.length ∧
  (∀ i (h1:i < _b.length) (h2:i < fullVerts.length),
   i < _f → _b[i]'h1=fullVerts[i]'h2) ∧
  FC._ay r s0 ns1 ns2 _f (PB._c _b) =
   PB._ay r s0 ns1 s2_full _f (PB._c fullVerts) := by
 classical
 let _b := PB._k P _e r ndepth
 let fullVerts := PB._i P _e r
 let base := PB._k P _e r r
 let s0 := (PB._d P 0).ncard
 let ns1 := (PB._d P 1 ∩ PB._aw P r).ncard
 let s2 := (PB._d P 2 ∩ PB._aw P r).ncard
 let ns2 := if ndepth ≤ 1 then 0 else s2
 let _f := if Nat.beq r 0 then s0 else if Nat.beq r 1 then s0 + ns1 else s0 + ns1 + ns2
 change _f=PB._P r s0 ns1 s2 ∧
  _f=base.length∧_f ≤ _b.length∧_f ≤ fullVerts.length ∧
  (∀ i (h1:i < _b.length) (h2:i < fullVerts.length),
   i < _f → _b[i]'h1=fullVerts[i]'h2) ∧
  FC._ay r s0 ns1 ns2 _f (PB._c _b) =
   PB._ay r s0 ns1 s2 _f (PB._c fullVerts)
 have _iP : r = 0 ∨ r = 1 ∨ r = 2 := by omega
 have hstage : _f = PB._P r s0 ns1 s2 := by
  rcases _iP with h | h | h
  ·subst r
   simp [_f,PB._P]
  ·subst r
   simp [_f,PB._P]
  ·subst r
   have hn : ¬ ndepth ≤ 1 := by omega
   simp [_f,ns2,PB._P,hn]
 have _cc : _f = base.length := by
  rcases _iP with h | h | h
  ·subst r
   simp [_f,base,s0,PB._k,
    PB._S,PB._au]
  ·subst r
   simp [_f,base,s0,ns1,PB._k,
    PB._S,PB._au]
  ·subst r
   have hn : ¬ ndepth ≤ 1 := by omega
   simp [_f,ns2,hn,base,s0,ns1,s2,PB._k,
    PB._S,PB._au,
    Nat.add_assoc]
 have hs2 (below:List Nat) :
   FC._ay r s0 ns1 ns2 _f below =
    FC._ay r s0 ns1 s2 _f below := by
  rcases _iP with h | h | h
  ·subst r
   simp [FC._ay]
  ·subst r
   simp [FC._ay]
  ·subst r
   have hn : ¬ ndepth ≤ 1 := by omega
   simp [ns2,hn]
 obtain ⟨suf1,hv,hn1⟩ :=
  PB._af P _e r r ndepth hr_le
 change _b=base ++ suf1 at hv
 change ∀ a ∈ base, ∀ b ∈ suf1, ¬ b ≤ a at hn1
 have hrcard : r ≤ Fintype.card P := by omega
 obtain ⟨suf2,hf,hn2⟩ :=
  PB._af P _e r r (Fintype.card P) hrcard
 change fullVerts=base ++ suf2 at hf
 change ∀ a ∈ base, ∀ b ∈ suf2, ¬ b ≤ a at hn2
 have hvlen : _f ≤ _b.length := by
  rw [_cc,hv,List.length_append]
  omega
 have hflen : _f ≤ fullVerts.length := by
  rw [_cc,hf,List.length_append]
  omega
 have hindices :
   ∀ i (h1:i < _b.length) (h2:i < fullVerts.length),
    i < _f → _b[i]'h1 = fullVerts[i]'h2 := by
  intro i h1 h2 hi
  have hib : i < base.length := by omega
  simp only [hv,hf,List.getElem_append_left hib]
 have ht :
   (PB._c _b).take _f =
    (PB._c fullVerts).take _f := by
  rw [_cc,hv,hf,
   PB._ch base suf1 hn1,
   PB._ch base suf2 hn2]
 have hget:∀ i,i < _f →
   FC._a (PB._c _b) i =
    FC._a (PB._c fullVerts) i := by
  intro i hi
  have ha : i < (PB._c _b).length := by
   rw [PB._m]
   omega
  have hb : i < (PB._c fullVerts).length := by
   rw [PB._m]
   omega
  have hta : i < ((PB._c _b).take _f).length := by
   simp only [List.length_take,PB._m]
   omega
  have htb : i < ((PB._c fullVerts).take _f).length := by
   simp only [List.length_take,PB._m]
   omega
  have hg:=congrArg (fun l => PB._a l i) ht
  rw [PB._at _ _ hta,
   PB._at _ _ htb] at hg
  rw [FE._U,FE._U,
   PB._at _ _ ha,
   PB._at _ _ hb]
  simpa only [List.getElem_take] using hg
 refine ⟨hstage,_cc,hvlen,hflen,hindices, ?_⟩
 rw [hs2]
 rw [_hh r s0 ns1 s2 _f
  (PB._c _b)
  (PB._c fullVerts) hget]
 exact FE._fR r s0 ns1 s2 _f
  (PB._c fullVerts)
theorem _et (P:Type) [PartialOrder P] [Fintype P]
  (_hi:3 ≤ Fintype.card P)
  (_e:P → P → Prop)
  (_g4:∀ x:P, ¬ _e x x)
  (_eV:∀ x y:P,x ≠ y → _e x y∨_e y x)
  (_b7:∀ x y z:P,_e x y → _e y z → _e x z)
  (_if:∀ x y:P,x < y → _e x y)
  (r ndepth:ℕ) (hr:r≤2) (hr_le:r ≤ ndepth) :
  let _b := PB._k P _e r ndepth
  let s0 := (PB._d P 0).ncard
  let ns1 := (PB._d P 1 ∩ PB._aw P r).ncard
  let ns2 := if ndepth ≤ 1 then 0 else (PB._d P 2 ∩ PB._aw P r).ncard
  let _f := if Nat.beq r 0 then s0 else if Nat.beq r 1 then s0 + ns1 else s0 + ns1 + ns2
  let req0 := FC._ay r s0 ns1 ns2 _f (PB._c _b)
  let perm := PB._eK _b _e _f
  _f ≤ _b.length ∧
  req0.length=_f ∧
  (∀ v < _f,FC._a req0 v < Nat.shiftLeft 1 _f) ∧
  perm.length=_f ∧
  perm.Nodup ∧
  (∀ v ∈ perm,v < _f) ∧
  (∀ u (hu:u < _b.length) v (hv:v < _b.length),
   u < _f → v < _f →
   (FC._v u v perm=true ↔ _e (_b[u]'hu) (_b[v]'hv))) ∧
  (∀ u < _f, ∀ v < _f,
   (FC._a req0 v).testBit u = true → FC._v u v perm = true) := by
 classical
 let _b := PB._k P _e r ndepth
 let full := PB._i P _e r
 let s0 := (PB._d P 0).ncard
 let ns1 := (PB._d P 1 ∩ PB._aw P r).ncard
 let ns2 := if ndepth ≤ 1 then 0 else
  (PB._d P 2 ∩ PB._aw P r).ncard
 let s2 := (PB._d P 2 ∩ PB._aw P r).ncard
 let _f := if Nat.beq r 0 then s0 else if Nat.beq r 1 then s0 + ns1 else s0 + ns1 + ns2
 let req0 := FC._ay r s0 ns1 ns2 _f
  (PB._c _b)
 let perm := PB._eK _b _e _f
 change _f ≤ _b.length∧req0.length=_f ∧
  (∀ v < _f,FC._a req0 v < Nat.shiftLeft 1 _f) ∧
  perm.length=_f∧perm.Nodup∧(∀ v ∈ perm,v < _f) ∧
  (∀ u (hu:u < _b.length) v (hv:v < _b.length),
   u < _f → v < _f →
   (FC._v u v perm=true ↔
    _e (_b[u]'hu) (_b[v]'hv))) ∧
  (∀ u < _f, ∀ v < _f,
   (FC._a req0 v).testBit u=true →
    FC._v u v perm=true)
 have hm:=_eH P _hi _e r ndepth hr hr_le
 change _f=PB._P r s0 ns1 s2 ∧
  _f=(PB._k P _e r r).length ∧
  _f ≤ _b.length∧_f ≤ full.length ∧
  (∀ i (h1:i < _b.length) (h2:i < full.length),
   i < _f → _b[i]'h1=full[i]'h2) ∧
  req0=PB._ay r s0 ns1 s2 _f
   (PB._c full) at hm
 rcases hm with ⟨hB,_,hb,hf,hpre,hreq⟩
 have hp:=PB._gq _b _e _f
  (PB._a7 P _e r ndepth) hb _g4 _eV _b7
 change perm.length=_f∧perm.Nodup∧(∀ v ∈ perm,v < _f) ∧
  (∀ u (hu:u < _f) v (hv:v < _f),
   PB._v u v perm=true ↔
    _e (_b[u]'(Nat.lt_of_lt_of_le hu hb))
     (_b[v]'(Nat.lt_of_lt_of_le hv hb))) at hp
 have _bi : PB._P r s0 ns1 s2 ≤ full.length := by
  rw [← hB]
  exact hf
 have _iw : ∃ suf, full = PB._k P _e r 2 ++ suf := by
  obtain ⟨suf,heq,_⟩ :=
   PB._af P _e r 2 (Fintype.card P) (by omega)
  exact ⟨suf,heq⟩
 have _jE:∀ u (hu:u < PB._P r s0 ns1 s2)
   v (hv:v < PB._P r s0 ns1 s2),
   PB._v u v perm=true ↔
    _e (full[u]'(Nat.lt_of_lt_of_le hu _bi))
     (full[v]'(Nat.lt_of_lt_of_le hv _bi)) := by
  intro u hu v hv
  have hu' : u < _f := by omega
  have hv' : v < _f := by omega
  have hequ:=hpre u (Nat.lt_of_lt_of_le hu' hb)
   (Nat.lt_of_lt_of_le hu _bi) hu'
  have heqv:=hpre v (Nat.lt_of_lt_of_le hv' hb)
   (Nat.lt_of_lt_of_le hv _bi) hv'
  rw [← hequ, ← heqv]
  exact hp.2.2.2 u hu' v hv'
 have htop:perm ∈ PB._aT
   (PB._P r s0 ns1 s2)
   (PB._P r s0 ns1 s2)
   (PB._ay r s0 ns1 s2
    (PB._P r s0 ns1 s2)
    (PB._c full)) 0 := by
  apply PB._cd P _e
   _g4 _eV _b7 _if r hr full rfl _iw _bi perm
  ·exact hp.1.trans hB
  ·exact hp.2.1
  ·intro v hv
   exact Nat.lt_of_lt_of_le (hp.2.2.1 v hv) (Nat.le_of_eq hB)
  ·exact _jE
 have htop' : perm ∈ PB._aT _f _f req0 0 := by
  rw [hreq,hB]
  exact htop
 have ht:=(PB._dv _f req0 perm).mp htop'
 refine ⟨hb, ?_, ?_,hp.1,hp.2.1,hp.2.2.1, ?_, ?_⟩
 ·rw [hreq]
  exact PB._gp r s0 ns1 s2 _f
   (PB._c full)
 ·intro v hv
  rw [FE._U,hreq]
  exact PB._fr r s0 ns1 s2 _f
   (PB._c full) v hv
 ·intro u hu v hv hu' hv'
  simpa only [FE._bE] using
   hp.2.2.2 u hu' v hv'
 ·intro u _ v hv _dI
  rw [FE._U] at _dI
  rw [FE._bE]
  exact ht.2.2.2 u v hv _dI
theorem _fl (P:Type) [PartialOrder P] [Fintype P]
    (_d6:∀ w:P,({z:P | ¬ w ≤ z ∧ ¬ z ≤ w}:Set P).ncard≤6)
    (_c5 :
      let cnt (_gS : List (P × P)) :=
        Nat.card {σ : P ≃ Fin (Fintype.card P) //
          (∀ a b:P,a < b → σ a < σ b) ∧ ∀ c ∈ _gS, σ c.1 < σ c.2}
      ¬ (∃ x y u v:P,x ≠ y∧u ≠ v ∧
        ∀ p ∈ [(x,y),(y,x)], ∀ q ∈ [(u,v),(v,u)],
          cnt [p]+cnt [p,q] ≤ cnt []))
    (_dq:0 < PB._bx P [])
    (_e:P → P → Prop) (r ndepth u v:ℕ)
    (_b0:(PB._k P _e r ndepth).length≤16)
    (hu:u < (PB._k P _e r ndepth).length)
    (hv:v < (PB._k P _e r ndepth).length)
    (hnuv:¬ (PB._k P _e r ndepth)[u] ≤
      (PB._k P _e r ndepth)[v])
    (hnvu:¬ (PB._k P _e r ndepth)[v] ≤
      (PB._k P _e r ndepth)[u])
    (hheavy:2 * PB._bx P [] <
      3 * PB._bx P
        [((PB._k P _e r ndepth)[u],
          (PB._k P _e r ndepth)[v])]) :
    let _b := PB._k P _e r ndepth
    let nb := PB._c _b
    let no := PB._C _b
    let ni := PB._w _b
    let full := (Nat.shiftLeft 1 nb.length) - 1
    let _s := FC._a0 0 nb
    let dm := Nat.land (FC._a _s v)
      (Nat.xor full (FC._a _s u))
    let dp := Nat.land (FC._a no u)
      (Nat.xor full (FC._a no v))
    let slV := 6 - FC._a ni v
    ¬ (FC._x dm+FC._x dp+slV≤1 ∨
       (slV=0∧dm=0∧FC._E nb dp=true) ∨
       (slV = 0 ∧ dp = 0 ∧ FC._E nb dm = true)) := by
  classical
  let _b := PB._k P _e r ndepth
  let below := PB._c _b
  let outL := PB._C _b
  let full := Nat.shiftLeft 1 below.length - 1
  let lin (i : ℕ) :=
    Nat.xor (PB._a below i) (Nat.shiftLeft 1 i)
  let dm := Nat.land (lin v) (Nat.xor full (lin u))
  let dp := Nat.land (PB._a outL u)
    (Nat.xor full (PB._a outL v))
  let inc := PB._a (PB._w _b) v
  let Q := PB._cA P ndepth ∩ PB._aw P r
  have _as:_b.Nodup :=
    PB._a7 P _e r ndepth
  have hlt (i:ℕ) (hi:i < _b.length) :
      FC._a (FC._a0 0 below) i = lin i := by
    have hi' : i < below.length := by
      simpa [below,PB._m] using hi
    rw [FE._U,FE._dF,
      PB._i0 _ _ _ (by
        simpa [PB._c6] using hi')]
    rw [PB._fq below.length 0 i (by
      simpa [PB._c6] using hi')]
    simp [lin]
  have hsum (n : ℕ) : (∑ i ∈ Finset.range n, 2 ^ i) = 2 ^ n - 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,ih,pow_succ]
      have hp : 0 < 2 ^ n := pow_pos (by omega) n
      omega
  have _b1 (k : ℕ) : full.testBit k = decide (k < _b.length) := by
    have hs:=OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z35
      _b.length (fun _ => True) k
    have hf:(Finset.range _b.length).filter (fun _ => True) =
        Finset.range _b.length := by
      ext i
      simp
    rw [hf,hsum] at hs
    simpa [full,below,PB._m,
      Nat.shiftLeft_eq] using hs
  have hlin (i:ℕ) (hi:i < _b.length) (k:ℕ) :
      (lin i).testBit k =
        decide (∃ hk : k < _b.length, _b[k] < _b[i]) := by
    by_cases hk:k < _b.length
    · by_cases hki:k=i
      · subst k
        simp [lin,below,Nat.testBit_xor,Nat.shiftLeft_eq,
          Nat.testBit_two_pow,
          PB._T _b hi,hi]
      · have hne : _b[k] ≠ _b[i] := by
          intro heq
          apply hki
          exact (_as.getElem_inj_iff).mp heq
        have hle:(_b[k] ≤ _b[i]) ↔ _b[k] < _b[i] :=
          ⟨fun h => lt_of_le_of_ne h hne,le_of_lt⟩
        simp [lin,below,Nat.testBit_xor,Nat.shiftLeft_eq,
          Nat.testBit_two_pow,
          PB._T _b hi,
          hk,hki,Ne.symm hki,hle]
    · have hki : k ≠ i := by
        intro h
        subst k
        exact hk hi
      simp [lin,below,Nat.testBit_xor,Nat.shiftLeft_eq,
        Nat.testBit_two_pow,
        PB._T _b hi,
        hk,hki,Ne.symm hki]
  have hdm (k:ℕ) :
      dm.testBit k=true ↔
        ∃ hk : k < _b.length, _b[k] < _b[v] ∧ ¬ _b[k] < _b[u] := by
    by_cases hk:k < _b.length
    · simp [dm,Nat.testBit_and,Nat.testBit_xor,hlin v hv,
        hlin u hu,_b1,hk]
    · simp [dm,Nat.testBit_and,Nat.testBit_xor,hlin v hv,
        hlin u hu,_b1,hk]
  have hdp (k:ℕ) :
      dp.testBit k=true ↔
        ∃ hk : k < _b.length, _b[u] < _b[k] ∧ ¬ _b[v] < _b[k] := by
    by_cases hk:k < _b.length
    · simp [dp,outL,Nat.testBit_and,Nat.testBit_xor,
        PB._aM _b hu,
        PB._aM _b hv,_b1,hk]
    · simp [dp,outL,Nat.testBit_and,Nat.testBit_xor,
        PB._aM _b hu,
        PB._aM _b hv,_b1,hk]
  have hd:=PB._aL _b _as
    _b0 dm (fun a => a < _b[v] ∧ ¬ a < _b[u]) hdm
  have hp:=PB._aL _b _as
    _b0 dp (fun a => _b[u] < a ∧ ¬ _b[v] < a) hdp
  let dmQ : Set P := {a | a ∈ Q ∧ a < _b[v] ∧ ¬ a < _b[u]}
  let dpQ : Set P := {a | a ∈ Q ∧ _b[u] < a ∧ ¬ _b[v] < a}
  have hdmset :
      ({a : P | a ∈ _b ∧ a < _b[v] ∧ ¬ a < _b[u]} : Set P) = dmQ := by
    ext a
    change (a ∈ _b∧a < _b[v] ∧ ¬ a < _b[u]) ↔
      (a ∈ Q∧a < _b[v] ∧ ¬ a < _b[u])
    rw [show a ∈ _b ↔ a ∈ Q from
      PB._aF P _e r ndepth a]
  have hdpset :
      ({a : P | a ∈ _b ∧ _b[u] < a ∧ ¬ _b[v] < a} : Set P) = dpQ := by
    ext a
    change (a ∈ _b∧_b[u] < a ∧ ¬ _b[v] < a) ↔
      (a ∈ Q∧_b[u] < a ∧ ¬ _b[v] < a)
    rw [show a ∈ _b ↔ a ∈ Q from
      PB._aF P _e r ndepth a]
  rw [hdmset] at hd
  rw [hdpset] at hp
  have hdmcard:PB._x dm=dmQ.ncard:=hd.1
  have hdmzero:dm=0 ↔ dmQ = ∅ := hd.2.1
  have hdmchain:PB._E below dm=true ↔
      ∀ a ∈ dmQ, ∀ b ∈ dmQ,a ≤ b∨b ≤ a:=hd.2.2
  have hdpcard:PB._x dp=dpQ.ncard:=hp.1
  have hdpzero:dp=0 ↔ dpQ = ∅ := hp.2.1
  have hdpchain:PB._E below dp=true ↔
      ∀ a ∈ dpQ, ∀ b ∈ dpQ,a ≤ b∨b ≤ a:=hp.2.2
  have hincset :
      ({z:P | z ∈ _b ∧ ¬ _b[v] ≤ z ∧ ¬ z ≤ _b[v]}:Set P) =
      {z : P | z ∈ Q ∧ ¬ _b[v] ≤ z ∧ ¬ z ≤ _b[v]} := by
    ext z
    change (z ∈ _b ∧ ¬ _b[v] ≤ z ∧ ¬ z ≤ _b[v]) ↔
      (z ∈ Q ∧ ¬ _b[v] ≤ z ∧ ¬ z ≤ _b[v])
    rw [show z ∈ _b ↔ z ∈ Q from
      PB._aF P _e r ndepth z]
  have hinc:inc =
      ({z : P | z ∈ Q ∧ ¬ _b[v] ≤ z ∧ ¬ z ≤ _b[v]} : Set P).ncard := by
    have h:=PB._aG _b _as hv
    rw [hincset] at h
    exact h
  have hQdown : ∀ w ∈ Q, ∀ z : P, z ≤ w → z ∈ Q := by
    intro w hw z hzw
    exact ⟨PB._eS P ndepth w hw.1 z hzw,
      PB._cR P r w hw.2 z hzw⟩
  have huQ:_b[u] ∈ Q :=
    (PB._aF P _e r ndepth _).mp (List.getElem_mem hu)
  have hvQ:_b[v] ∈ Q :=
    (PB._aF P _e r ndepth _).mp (List.getElem_mem hv)
  have hdef:=_fj P _d6 _c5 _dq Q hQdown
    huQ hvQ hnuv hnvu hheavy
  have hresult :
      ¬ (PB._x dm+PB._x dp+(6 - inc)≤1 ∨
        (6 - inc=0∧dm=0∧PB._E below dp=true) ∨
        (6 - inc = 0 ∧ dp = 0 ∧ PB._E below dm = true)) := by
    rintro (hs | ⟨hs,hz,hc⟩ | ⟨hs,hz,hc⟩)
    · rw [hdmcard,hdpcard,hinc] at hs
      have h:=hdef.1
      change 2 ≤ dmQ.ncard+dpQ.ncard +
        (6 - ({z:P | z ∈ Q ∧ ¬ _b[v] ≤ z ∧ ¬ z ≤ _b[v]}:Set P).ncard) at h
      omega
    · apply hdef.2.1
      exact ⟨by simpa [hinc] using hs, hdmzero.mp hz, hdpchain.mp hc⟩
    · apply hdef.2.2
      exact ⟨by simpa [hinc] using hs, hdpzero.mp hz, hdmchain.mp hc⟩
  change ¬ (FC._x
      (Nat.land (FC._a (FC._a0 0 below) v)
        (Nat.xor full (FC._a (FC._a0 0 below) u))) +
    FC._x
      (Nat.land (FC._a outL u)
        (Nat.xor full (FC._a outL v))) +
    (6 - FC._a (PB._w _b) v)≤1 ∨
    ((6 - FC._a (PB._w _b) v)=0 ∧
      Nat.land (FC._a (FC._a0 0 below) v)
        (Nat.xor full (FC._a (FC._a0 0 below) u))=0 ∧
      FC._E below
        (Nat.land (FC._a outL u)
          (Nat.xor full (FC._a outL v)))=true) ∨
    ((6 - FC._a (PB._w _b) v)=0 ∧
      Nat.land (FC._a outL u)
        (Nat.xor full (FC._a outL v))=0 ∧
      FC._E below
        (Nat.land (FC._a (FC._a0 0 below) v)
          (Nat.xor full (FC._a (FC._a0 0 below) u)))=true))
  simpa only [hlt v hv,hlt u hu,FE._U,
    FE._aJ,FE._cb] using hresult
theorem _gm
    (lk r ndepth s0 s1 s2:ℕ) (nb no ni:List ℕ)
    (h3:(Nat.beq lk 3 &&
      (Nat.ble 4 (FC._a ni 0) ||
       Nat.ble 4 (FC._a ni 1)))=false)
    (h4:(Nat.beq lk 4 &&
      (Nat.ble 5 (FC._a ni 0) ||
       Nat.ble 5 (FC._a ni 1)))=false)
    (hvg:FC._bv
      ((Nat.shiftLeft 1 nb.length) - 1) nb.length nb
      (FC._a0 0 nb) no ni nb.length 0=false)
    (htopo:r ≤ ndepth →
      let _f := if Nat.beq r 0 then s0
        else if Nat.beq r 1 then s0+s1 else s0+s1+s2
      let req0 := FC._ay r s0 s1 s2 _f nb
      let fullReq := FC._ad true
        ((Nat.shiftLeft 1 nb.length) - 1) _f nb
        (FC._a0 0 nb) no ni _f 0 req0
      FC._dl _f 0 fullReq=true) :
    FC._dA lk r ndepth s0 s1 s2 nb no ni = false := by
  simp only [FC._dA,h3,h4,hvg,
    Bool.false_eq_true, ↓reduceIte]
  cases hb:Nat.ble r ndepth with
  | false => rfl
  | true =>
    have ht:=htopo (Nat.le_of_ble_eq_true hb)
    dsimp only at ht
    rw [ht]
    rfl
theorem _hj (P:Type) [PartialOrder P] [Fintype P]
  (_hi:3 ≤ Fintype.card P)
  (_d6:∀ u:P,({z:P | ¬ u ≤ z ∧ ¬ z ≤ u}:Set P).ncard≤6)
  (_fv:¬ (∃ x y:P,x ≠ y∧(∀ k:P,x < k ↔ y < k) ∧
   ∀ p ∈ [(x,y),(y,x)], ∀ a b:P,a < p.1 → ¬ a < p.2 → b < p.1 → ¬ b < p.2 →
    b < a∨a=b∨a < b))
  (_c5 :
   let cnt (_gS : List (P × P)) :=
    Nat.card {σ : P ≃ Fin (Fintype.card P) //
     (∀ a b:P,a < b → σ a < σ b) ∧ ∀ c ∈ _gS, σ c.1 < σ c.2}
   ¬ (∃ x y u v:P,x ≠ y∧u ≠ v ∧
    ∀ p ∈ [(x,y),(y,x)], ∀ q ∈ [(u,v),(v,u)],
     cnt [p]+cnt [p,q] ≤ cnt []))
  (_e:P → P → Prop)
  (_dq:0 < PB._bx P [])
  (_bX:∀ x y:P,_e x y ↔ 2 * PB._bx P [] < 3 * PB._bx P [(x,y)])
  (_g4:∀ x:P, ¬ _e x x)
  (_eV:∀ x y:P,x ≠ y → _e x y∨_e y x)
  (_b7:∀ x y z:P,_e x y → _e y z → _e x z)
  (_if:∀ x y:P,x < y → _e x y)
  (lk r ndepth:ℕ) (hr:r≤2) (hnd1:1 ≤ ndepth)
  (hlk:PB._bn lk P)
  (_b0:(PB._k P _e r ndepth).length≤16) :
  let _b := PB._k P _e r ndepth
  let s0 := (PB._d P 0).ncard
  let ns1 := (PB._d P 1 ∩ PB._aw P r).ncard
  let ns2 := if ndepth ≤ 1 then 0 else (PB._d P 2 ∩ PB._aw P r).ncard
  FC._dA lk r ndepth s0 ns1 ns2
   (PB._c _b)
   (PB._C _b)
   (PB._w _b) = false := by
 classical
 dsimp only
 apply _gm
 ·exact (_do P _e lk r ndepth hlk).1
 ·exact (_do P _e lk r ndepth hlk).2
 ·exact _fk P _d6 _fv _e r ndepth
 ·intro hr_le
  let _b := PB._k P _e r ndepth
  let s0 := (PB._d P 0).ncard
  let ns1 := (PB._d P 1 ∩ PB._aw P r).ncard
  let ns2 := if ndepth ≤ 1 then 0 else (PB._d P 2 ∩ PB._aw P r).ncard
  let _f := if Nat.beq r 0 then s0 else if Nat.beq r 1 then s0 + ns1 else s0 + ns1 + ns2
  let nb := PB._c _b
  let no := PB._C _b
  let ni := PB._w _b
  let full := (Nat.shiftLeft 1 nb.length) - 1
  let _s := FC._a0 0 nb
  let req0 := FC._ay r s0 ns1 ns2 _f nb
  let fullReq := FC._ad true full _f nb _s no ni _f 0 req0
  let perm := PB._eK _b _e _f
  obtain ⟨_d4,hreq0_len,hreq0_lt,hp_len,hp_nodup,hp_mem,hp_iff,hp_req0⟩ :=
   _et P _hi _e _g4 _eV _b7 _if r ndepth hr hr_le
  obtain ⟨hfullReq_len,hfullReq_bit⟩ :=
   FE._cZ true full _f nb _s no ni req0 hreq0_len
  have hshift (n : ℕ) : Nat.shiftLeft 1 n = 2 ^ n := by
   change (1 <<< n)=2 ^ n
   simp only [Nat.shiftLeft_eq,one_mul]
  apply FE._e7 _f fullReq perm hfullReq_len ?_ hp_len hp_nodup hp_mem ?_
  ·intro v hv
   by_contra hge
   have hpow : 2 ^ _f ≤ FC._a fullReq v := by
    simpa only [hshift] using Nat.le_of_not_lt hge
   have hne : FC._a fullReq v ≠ 0 := by
    have:=Nat.one_le_two_pow (n:=_f)
    omega
   let k := Nat.log2 (FC._a fullReq v)
   have hk_ge:_f ≤ k:=(Nat.le_log2 hne).mpr hpow
   have hk_bit:(FC._a fullReq v).testBit k=true:=Nat.testBit_log2 hne
   rcases (hfullReq_bit v hv k).mp hk_bit with hr0 | ⟨hk_lt,_⟩
   ·have hlt0 : FC._a req0 v < 2 ^ _f := by
     simpa only [hshift] using hreq0_lt v hv
    have hpow_le : 2 ^ _f ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk_ge
    have hf0:(FC._a req0 v).testBit k=false :=
     Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt0 hpow_le)
    rw [hf0] at hr0
    cases hr0
   ·omega
  ·intro i hi j hj _dI
   rcases (hfullReq_bit j hj i).mp _dI with hr0 | ⟨_,hji_ne,hnb_false,hbad⟩
   ·exact hp_req0 i hi j hj hr0
   ·have hi_v:i < _b.length:=Nat.lt_of_lt_of_le hi _d4
    have hj_v:j < _b.length:=Nat.lt_of_lt_of_le hj _d4
    have hnodup_v:_b.Nodup:=PB._a7 P _e r ndepth
    have hvej_ne:_b[j]'hj_v ≠ _b[i]'hi_v :=
     fun heq => hji_ne (hnodup_v.getElem_inj_iff.mp heq)
    have hnot_j_le_i : ¬ _b[j]'hj_v ≤ _b[i]'hi_v := by
     intro hle
     have htb:=PB._T _b hi_v j
     rw [← FE._U] at htb
     change (FC._a nb i).testBit j=_ at htb
     rw [hnb_false] at htb
     have hdec:decide (∃ hj' : j < _b.length,_b[j]'hj' ≤ _b[i]'hi_v)=true :=
      decide_eq_true ⟨hj_v,hle⟩
     rw [hdec] at htb
     cases htb
    rw [hp_iff i hi_v j hj_v hi hj]
    by_cases hij_le:_b[i]'hi_v ≤ _b[j]'hj_v
    ·exact _if _ _ (lt_of_le_of_ne hij_le (Ne.symm hvej_ne))
    ·rcases _eV _ _ (Ne.symm hvej_ne) with hp_ij | hp_ji
     ·exact hp_ij
     ·exfalso
      have hbad' :
        FC._x (Nat.land (FC._a _s i) (Nat.xor full (FC._a _s j))) +
         FC._x (Nat.land (FC._a no j) (Nat.xor full (FC._a no i))) +
         (6 - FC._a ni i)≤1 ∨
        ((6 - FC._a ni i)=0 ∧
         Nat.land (FC._a _s i) (Nat.xor full (FC._a _s j))=0 ∧
         FC._E nb (Nat.land (FC._a no j) (Nat.xor full (FC._a no i)))=true) ∨
        ((6 - FC._a ni i)=0 ∧
         Nat.land (FC._a no j) (Nat.xor full (FC._a no i))=0 ∧
         FC._E nb (Nat.land (FC._a _s i) (Nat.xor full (FC._a _s j))) = true) := by
       simpa using hbad
      exact _fl P _d6 _c5 _dq _e r ndepth j i _b0 hj_v hi_v
       hnot_j_le_i hij_le ((_bX _ _).mp hp_ji) hbad'
def _r (st:PB._bY):FC._K :=
 {depth:=st.depth,s1:=st.s1,s2:=st.s2,prevM:=st.prevM,
  below:=st.below,outL:=st.outL,incL:=st.incL,
  rps:=st.rps,pds:=st.pds,trs:=st.trs,tds:=st.tds }
theorem _fH (cfg : FC._V) : FC._dn cfg = [(_r (PB._aO cfg.leafKind), FC._al cfg (_r (PB._aO cfg.leafKind)))] := by
 cases h:Nat.beq cfg.leafKind 0 <;>
  simp [FC._dn,PB._aO,
   _r,h]
theorem _hx (rem : Nat) (rps : List Nat) : FC._u rem rps = PB._u rem rps := by
 induction rps with
 | nil => rfl
 | cons a rps ih =>
   simp [FC._u,PB._u,ih]
private theorem _fm (m bit : Nat) (os : List Nat) : FC._bp m bit os = PB._bp m bit os := by
 induction os generalizing m with
 | nil => rfl
 | cons o os ih =>
   simp [FC._bp,PB._bp,ih]
private theorem _ee (pa bit mv im : Nat) (rps pds : List Nat) : FC._aD pa bit mv im rps pds = PB._aD pa bit mv im rps pds := by
 induction rps generalizing pds with
 | nil =>
   cases pds <;> rfl
 | cons rp rps ih =>
   cases pds with
   | nil => rfl
   | cons pd pds =>
     simp only [FC._aD,
      PB._aD,ih]
private theorem _de (bit mv im a : Nat) (bs rps pds trs tds : List Nat) : FC._L bit mv im a bs rps pds trs tds = PB._L bit mv im a bs rps pds trs tds := by
 induction bs generalizing a rps pds trs tds with
 | nil => rfl
 | cons ba bs ih =>
   simp only [FC._L,
    PB._L,_ee,ih]
theorem _gM (n full r : Nat) (ms nb no rps pds trs tds : List Nat) : FC._X n full r ms nb no rps pds trs tds = PB._X n full r ms nb no rps pds trs tds := by
 induction ms generalizing r nb no rps pds trs tds with
 | nil => rfl
 | cons m ms ih =>
   simp only [FC._X,PB._X,
    _de,_fm,ih]
theorem _hk (i : Nat) (cs : List Nat) (acc : Nat) : FC._y i cs acc = PB._y i cs acc := by
 induction cs generalizing i acc with
 | nil => rfl
 | cons a cs ih =>
   simp [FC._y,PB._y,ih]
private theorem _eI (xs : List Nat) (hxs : xs.Pairwise (· < ·)) (_j : List Nat) (hm : _j ∈ PB._bB xs) : ∃ a b, _j = [a, b] ∧ a ∈ xs ∧ b ∈ xs ∧ a ≤ b := by
 induction xs with
 | nil =>
   simp [PB._bB] at hm
 | cons a as_ ih =>
   obtain ⟨ha_lt,has⟩:=List.pairwise_cons.mp hxs
   simp only [PB._bB,List.mem_append,List.mem_map] at hm
   rcases hm with ⟨b,hb,rfl⟩ | hm
   ·refine ⟨a,b,rfl,List.mem_cons_self ..,hb, ?_⟩
    rcases List.mem_cons.mp hb with rfl | hbas
    ·exact Nat.le_refl _
    ·exact Nat.le_of_lt (ha_lt b hbas)
   ·obtain ⟨x,y,rfl,hx,hy,hxy⟩:=ih has hm
    exact ⟨x,y,rfl,List.mem_cons_of_mem _ hx,
     List.mem_cons_of_mem _ hy,hxy⟩
private theorem _eu (a : Nat) (xs : List Nat) (hxs : xs.Pairwise (· < ·)) (hale : ∀ y ∈ xs, a ≤ y) (_j : List Nat) (hm : _j ∈ PB._bd a xs) : ∃ b c, _j = [a, b, c] ∧ b ∈ xs ∧ c ∈ xs ∧ a ≤ b ∧ b ≤ c := by
 induction xs with
 | nil =>
   simp [PB._bd] at hm
 | cons b bs ih =>
   obtain ⟨hb_lt,hbs⟩:=List.pairwise_cons.mp hxs
   simp only [PB._bd,List.mem_append,List.mem_map] at hm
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
private theorem _ev (xs : List Nat) (hxs : xs.Pairwise (· < ·)) (_j : List Nat) (hm : _j ∈ PB._bg xs) : ∃ a b c, _j = [a, b, c] ∧ a ∈ xs ∧ b ∈ xs ∧ c ∈ xs ∧ a ≤ b ∧ b ≤ c := by
 induction xs with
 | nil =>
   simp [PB._bg] at hm
 | cons a as_ ih =>
   obtain ⟨ha_lt,has⟩:=List.pairwise_cons.mp hxs
   simp only [PB._bg,List.mem_append] at hm
   rcases hm with hm | hm
   ·have hale : ∀ y ∈ a :: as_, a ≤ y := by
     intro y hy
     rcases List.mem_cons.mp hy with rfl | hyas
     ·exact Nat.le_refl _
     ·exact Nat.le_of_lt (ha_lt y hyas)
    obtain ⟨b,c,rfl,hb,hc,hab,hbc⟩ :=
     _eu a (a :: as_) hxs hale _j hm
    exact ⟨a,b,c,rfl,List.mem_cons_self ..,hb,hc,hab,hbc⟩
   ·obtain ⟨x,y,z,rfl,hx,hy,hz,hxy,hyz⟩:=ih has hm
    exact ⟨x,y,z,rfl,List.mem_cons_of_mem _ hx,
     List.mem_cons_of_mem _ hy,List.mem_cons_of_mem _ hz,hxy,hyz⟩
private theorem _ef (xs:List Nat) (p q:Nat → Bool)
  (_j:List Nat)
  (hm:_j ∈ PB._bB
   (((PB._ah xs).filter p).filter q)) :
  ∃ a b,_j=[a,b] ∧
   a ∈ ((PB._ah xs).filter p).filter q ∧
   b ∈ ((PB._ah xs).filter p).filter q∧a ≤ b :=
 _eI _ ((PB._b4 xs).filter p |>.filter q)
  _j hm
private theorem _dW (xs:List Nat) (p q r:Nat → Bool)
  (_j:List Nat)
  (hm:_j ∈ PB._bg
   ((((PB._ah xs).filter p).filter q).filter r)) :
  ∃ a b c,_j=[a,b,c] ∧
   a ∈ (((PB._ah xs).filter p).filter q).filter r ∧
   b ∈ (((PB._ah xs).filter p).filter q).filter r ∧
   c ∈ (((PB._ah xs).filter p).filter q).filter r ∧
   a ≤ b∧b ≤ c :=
 _ev _
  (((PB._b4 xs).filter p).filter q |>.filter r)
  _j hm
private theorem _aX
    (cfg:FC._V) (st:PB._bY) (m:Nat)
    (hm:m ∈ (PB._ah (st.below ++ st.pds ++ st.tds)).filter (fun m =>
      let n := st.below.length
      let full := (Nat.shiftLeft 1 n) - 1
      let _a6 := if Nat.beq cfg.rB 0 then cfg.s0 else if Nat.beq cfg.rB 1 then cfg.s0 + st.s1 else cfg.s0 + st.s1 + st.s2
      let brM := if Nat.ble (cfg.rB + 1) st.depth then (Nat.shiftLeft 1 _a6) - 1 else 0
      let _N := PB._y 0 st.incL 0
      Nat.beq (Nat.land m _N) _N &&
      !Nat.beq (Nat.land m st.prevM) 0 &&
      (Nat.beq brM 0 || !Nat.beq (Nat.land m brM) brM) &&
      Nat.ble (PB._x (Nat.xor full m)) 6 &&
      st.trs.all (fun t => !Nat.beq (Nat.land m t) 0))) :
    m ∈ (_r st).below ++ (_r st).pds ++ (_r st).tds ∧
    Nat.land m (_r st).prevM ≠ 0 ∧
    Nat.land m (FC._y 0 (_r st).incL 0) =
      FC._y 0 (_r st).incL 0 ∧
    (let _a6 := if Nat.beq cfg.rB 0 then cfg.s0 else if Nat.beq cfg.rB 1 then cfg.s0 + (_r st).s1 else cfg.s0 + (_r st).s1 + (_r st).s2
     let brM := if Nat.ble (cfg.rB + 1) (_r st).depth then (Nat.shiftLeft 1 _a6) - 1 else 0
     brM=0∨Nat.land m brM ≠ brM) ∧
    FC._x (Nat.xor ((Nat.shiftLeft 1 (_r st).below.length) - 1) m)≤6 ∧
    (∀ t ∈ (_r st).trs, Nat.land m t ≠ 0) := by
  obtain ⟨hmsrc,hpred⟩:=List.mem_filter.mp hm
  have hsrc:m ∈ st.below ++ st.pds ++ st.tds :=
    (PB._fw m _).mp hmsrc
  dsimp only [_r]
  simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    Nat.beq_eq,Nat.ble_eq,List.all_eq_true] at hpred
  rcases hpred with ⟨⟨⟨⟨hforced,hprev0⟩,hbr0⟩,hpop0⟩,htrs0⟩
  refine ⟨hsrc, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hb:Nat.beq (Nat.land m st.prevM) 0=true:=Nat.beq_eq.mpr h0
    rw [hb] at hprev0
    cases hprev0
  · simpa [_hk] using hforced
  · simp only [Nat.beq_eq,Nat.ble_eq]
    rcases hbr0 with hbrz | hbrnz
    · exact Or.inl hbrz
    · right
      intro heq
      have hb:Nat.beq (Nat.land m _) _=true:=Nat.beq_eq.mpr heq
      rw [hb] at hbrnz
      cases hbrnz
  · simpa [FE._aJ] using hpop0
  · intro t ht h0
    have hbt:=htrs0 t ht
    have hb:Nat.beq (Nat.land m t) 0=true:=Nat.beq_eq.mpr h0
    rw [hb] at hbt
    cases hbt
theorem _cM (cfg : FC._V) (st : PB._bY) (_j : List Nat) (_bh : _j ∈ PB._bS none cfg.rB cfg.s0 st) (hfull3 : _j.length = 3 → Nat.lor (Nat.lor (PB._a _j 0) (PB._a _j 1)) (PB._a _j 2) = (Nat.shiftLeft 1 st.below.length) - 1) : 1 ≤ _j.length ∧ _j ∈ FC._al cfg (_r st) := by
  unfold PB._bS at _bh
  dsimp only at _bh
  simp only [PB._bQ,List.mem_append,List.mem_map] at _bh
  rcases _bh with (⟨a,ha,rfl⟩ | hmem2) | hmem3
  · obtain ⟨hsrc,_ew,hforced,hbr,hpop,htrs⟩ :=
      _aX cfg st a ha
    exact ⟨by simp, FE._hc cfg (_r st) a
      hsrc _ew hforced hbr hpop htrs⟩
  · obtain ⟨a,b,rfl,ha2,hb2,hab⟩ :=
      _ef _ _ _ _j hmem2
    obtain ⟨ha1,hpopa⟩:=List.mem_filter.mp ha2
    obtain ⟨hb1,hpopb⟩:=List.mem_filter.mp hb2
    simp only [Nat.ble_eq] at hpopa hpopb
    obtain ⟨hsrc_a,hprev_a,hforced_a,hbr_a,_,htrs_a⟩ :=
      _aX cfg st a ha1
    obtain ⟨hsrc_b,hprev_b,hforced_b,hbr_b,_,htrs_b⟩ :=
      _aX cfg st b hb1
    refine ⟨by simp, FE._hd cfg (_r st) a b hab
      hsrc_a hsrc_b hprev_a hprev_b hforced_a hforced_b hbr_a hbr_b ?_ ?_ htrs_a htrs_b⟩
    · simpa [_r,FE._aJ] using hpopa
    · simpa [_r,FE._aJ] using hpopb
  · obtain ⟨a,b,c,rfl,ha3,hb3,hc3,hab,hbc⟩ :=
      _dW _ _ _ _ _j hmem3
    obtain ⟨ha2,hpopa⟩:=List.mem_filter.mp ha3
    obtain ⟨hb2,hpopb⟩:=List.mem_filter.mp hb3
    obtain ⟨hc2,hpopc⟩:=List.mem_filter.mp hc3
    obtain ⟨ha1,_⟩:=List.mem_filter.mp ha2
    obtain ⟨hb1,_⟩:=List.mem_filter.mp hb2
    obtain ⟨hc1,_⟩:=List.mem_filter.mp hc2
    simp only [Nat.ble_eq] at hpopa hpopb hpopc
    obtain ⟨hsrc_a,hprev_a,hforced_a,hbr_a,_,htrs_a⟩ :=
      _aX cfg st a ha1
    obtain ⟨hsrc_b,hprev_b,hforced_b,hbr_b,_,htrs_b⟩ :=
      _aX cfg st b hb1
    obtain ⟨hsrc_c,hprev_c,hforced_c,hbr_c,_,htrs_c⟩ :=
      _aX cfg st c hc1
    have _b1:Nat.lor (Nat.lor a b) c =
        (Nat.shiftLeft 1 (_r st).below.length) - 1 := by
      simpa [_r,PB._a] using hfull3 rfl
    refine ⟨by simp, FE._he cfg (_r st) a b c hab hbc _b1
      hsrc_a hsrc_b hsrc_c hprev_a hprev_b hprev_c hforced_a hforced_b hforced_c
      hbr_a hbr_b hbr_c ?_ ?_ ?_ htrs_a htrs_b htrs_c⟩
    · simpa [_r,FE._aJ] using hpopa
    · simpa [_r,FE._aJ] using hpopb
    · simpa [_r,FE._aJ] using hpopc
theorem _b6 (P:Type) [PartialOrder P] [Fintype P]
  (_e:P → P → Prop)
  (_g4:∀ x:P, ¬ _e x x)
  (_eV:∀ x y:P,x ≠ y → _e x y∨_e y x)
  (_b7:∀ x y z:P,_e x y → _e y z → _e x z)
  (r u:ℕ) (hr1:1 ≤ r) (hr2:r≤2) (hru:r ≤ u)
  (hs0:(PB._d P 0).ncard=2)
  (_cu:(PB._i P _e (r - 1)).length≤16) :
  let s0 := (PB._d P 0).ncard
  let ns1 := (PB._d P 1 ∩ PB._aw P r).ncard
  let _Y := if Nat.beq r 0 then 0 else if Nat.beq r 1 then s0 else s0 + ns1
  let nb := PB._c (PB._k P _e r u)
  FC._ab _Y nb =
   FC._b2 u
    (PB._c (PB._i P _e (r - 1))) := by
 classical
 have hb0 : PB._cA P 0 = PB._d P 0 := by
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
     (PB._d P 1 ∩ PB._aw P r).ncard) =
    (PB._cA P (r - 1)).ncard := by
  have hr : r = 1 ∨ r = 2 := by omega
  rcases hr with hr | hr
  ·subst r
   simp [hb0]
  ·subst r
   have hinter :
     PB._d P 1 ∩ PB._aw P 2 =
      PB._d P 1 ∩ PB._aw P 1 := by
    ext x
    constructor
    ·rintro ⟨hx,_⟩
     exact ⟨hx,PB._bV P 1 ⟨1,le_refl 1,hx⟩⟩
    ·rintro ⟨hx,_⟩
     exact ⟨hx, PB._bV P 2 ⟨1, by omega, hx⟩⟩
   have hb:=(PB._da P _e 1
    (by omega) (by omega)).1
   simpa [PB._P,hinter] using hb
 have _iw:∃ suf,
   PB._k P _e r u =
    PB._k P _e r (r - 1) ++ suf := by
  obtain ⟨suf,heq,_⟩ :=
   PB._af P _e r (r - 1) u (by omega)
  exact ⟨suf,heq⟩
 have hkeep:=PB._ds P _e r u hr1 _iw
  (PB._f8 P _e r (r - 1) (by omega))
 have _kA := PB._dJ P (by
  intro _b S inst hdown
  exact ⟨_,PB._eX _b S hdown⟩)
  _e _g4 _eV _b7 r u hr1
 have hext:=PB._cr P _e r u
  hkeep _kA
 change FC._ab
  (if Nat.beq r 0 then 0 else if Nat.beq r 1 then
   (PB._d P 0).ncard
  else (PB._d P 0).ncard +
   (PB._d P 1 ∩ PB._aw P r).ncard)
  (PB._c (PB._k P _e r u)) =
   FC._b2 u
    (PB._c
     (PB._i P _e (r - 1)))
 rw [FE._hs,
  _ct P _e (r - 1) u _cu,hcnt,hext]
theorem _fn (P:Type) [PartialOrder P] [Fintype P]
  (_hi:3 ≤ Fintype.card P)
  (_e:P → P → Prop)
  (_g4:∀ x:P, ¬ _e x x)
  (_eV:∀ x y:P,x ≠ y → _e x y∨_e y x)
  (_b7:∀ x y z:P,_e x y → _e y z → _e x z)
  (r:ℕ) (hr1:1 ≤ r) (hr2:r≤2)
  (hs0:(PB._d P 0).ncard=2)
  (_cu:(PB._i P _e (r - 1)).length≤16) :
  let s0 := (PB._d P 0).ncard
  let ns1 := (PB._d P 1 ∩ PB._aw P r).ncard
  let _Y := if Nat.beq r 0 then 0 else if Nat.beq r 1 then s0 else s0 + ns1
  FC._ab _Y
    (PB._c (PB._i P _e r)) =
   PB._c (PB._i P _e (r - 1)) := by
 have h:=_b6 P _e _g4 _eV _b7 r
  (Fintype.card P) hr1 hr2 (by omega) hs0 _cu
 rw [_ct P _e (r - 1) (Fintype.card P) _cu] at h
 simpa [PB._i] using h
open PB in private theorem _fa (P : Type) [PartialOrder P] [Fintype P] (lk : ℕ) (hlk : _bn lk P) : 1 ≤ (_d P 0).ncard := by
 have hM0 : (_d P 0).ncard = 3 ∨ (_d P 0).ncard = 2 := by
  rw [_bb]
  unfold _bn at hlk
  split_ifs at hlk <;> first
   | exact Or.inl hlk
   | exact Or.inr hlk.1
 omega
set_option maxHeartbeats 1600000 in
open PB in
theorem _fo (P:Type) [PartialOrder P] [Fintype P]
    (_eg:¬ ∃ L:Set P,L.Nonempty∧(∃ y,y ∉ L) ∧ ∀ x ∈ L, ∀ y ∉ L,x < y)
    (_gn:∃ s:Finset P,(s:Set P).Pairwise (fun a b => ¬ a ≤ b)∧s.card=3 ∧
      ∀ t:Finset P,(t:Set P).Pairwise (fun a b => ¬ a ≤ b) → t.card≤3)
    (_d6:∀ x:P,({y:P | ¬ x ≤ y ∧ ¬ y ≤ x}:Set P).ncard≤6)
    (_go:¬ (∃ x y:P,x ≠ y∧(∀ k:P,k < x ↔ k < y) ∧
      ∀ p ∈ [(x,y),(y,x)], ∀ a b:P,p.1 < a → ¬ p.2 < a → p.1 < b → ¬ p.2 < b →
        a < b∨a=b∨b < a))
    (_fv:¬ (∃ x y:P,x ≠ y∧(∀ k:P,x < k ↔ y < k) ∧
      ∀ p ∈ [(x,y),(y,x)], ∀ a b:P,a < p.1 → ¬ a < p.2 → b < p.1 → ¬ b < p.2 →
        b < a∨a=b∨a < b))
    (_c5 :
      let cnt (_gS : List (P × P)) :=
        Nat.card {σ : P ≃ Fin (Fintype.card P) //
          (∀ a b:P,a < b → σ a < σ b) ∧ ∀ c ∈ _gS, σ c.1 < σ c.2}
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
    (lk r:ℕ) (hr:r≤2) (hlk:PB._bn lk P)
    (_e:P → P → Prop)
    (_bX:∀ x y:P,_e x y ↔ 2 * PB._bx P [] < 3 * PB._bx P [(x,y)])
    (_b0:(PB._i P _e r).length≤16)
    (_d4:PB._P r (PB._d P 0).ncard
      (PB._d P 1 ∩ PB._aw P r).ncard
      (PB._d P 2 ∩ PB._aw P r).ncard ≤
      (PB._i P _e r).length)
    (_h7:∀ i (hi:i < (PB._i P _e r).length),
      (PB._i P _e r)[i] ∈ PB._cA P r ↔
        i < PB._P r (PB._d P 0).ncard
          (PB._d P 1 ∩ PB._aw P r).ncard
          (PB._d P 2 ∩ PB._aw P r).ncard)
    (rps pds trs tds:List ℕ)
    (_b5:PB._H
      (PB._c (PB._i P _e r)) rps pds trs tds
      (fun i j => ∃ (hi:i < (PB._i P _e r).length)
        (hj:j < (PB._i P _e r).length),
        ¬ (PB._i P _e r)[i]≤(PB._i P _e r)[j] ∧
        ¬ (PB._i P _e r)[j]≤(PB._i P _e r)[i])) :
    let _b := PB._i P _e r
    let s0 := (PB._d P 0).ncard
    let s1 := (PB._d P 1 ∩ PB._aw P r).ncard
    let s2 := (PB._d P 2 ∩ PB._aw P r).ncard
    ∃ gpsFast,
      FC._ao lk r s0 s1 s2
        (PB._c _b) (PB._C _b)
        (PB._w _b) trs=some gpsFast ∧
      ∀ c,FC._aE r s0 s1 s2
        (PB._c _b) (PB._C _b)
        (PB._w _b) pds tds gpsFast c ≠ some true := by
  classical
  let _b := _i P _e r
  let s0 := (_d P 0).ncard
  let s1 := (_d P 1 ∩ _aw P r).ncard
  let s2 := (_d P 2 ∩ _aw P r).ncard
  let _f := _P r s0 s1 s2
  let perm := _eK _b _e _f
  let E := _bx P []
  let C1 : ℕ → ℕ → ℕ := fun u v =>
    if hu:u < _b.length then
      if hv:v < _b.length then _bx P [(_b[u],_b[v])] else 0
    else 0
  let _aZ : Finset ℕ :=
    ((0 :: _ar (_c _b) pds tds).toFinset).filter
      (fun M => Nat.land M ((Nat.shiftLeft 1 _f) - 1) =
        (Nat.shiftLeft 1 _f) - 1)
  obtain ⟨_dq,hirr0,htot0,htrans0,hmono0⟩ :=
    _fs P _c5 _i1
  have _g4 : ∀ x : P, ¬ _e x x := by
    intro x hx
    exact hirr0 x ((_bX x x).mp hx)
  have _eV : ∀ x y : P, x ≠ y → _e x y ∨ _e y x := by
    intro x y hxy
    rcases htot0 x y hxy with h | h
    · exact Or.inl ((_bX x y).mpr h)
    · exact Or.inr ((_bX y x).mpr h)
  have _b7 : ∀ x y z : P, _e x y → _e y z → _e x z := by
    intro x y z hxy hyz
    exact (_bX x z).mpr
      (htrans0 x y z ((_bX x y).mp hxy) ((_bX y z).mp hyz))
  have _if : ∀ x y : P, x < y → _e x y := by
    intro x y hxy
    exact (_bX x y).mpr (hmono0 x y hxy)
  obtain ⟨s3,hs3,_iF,_cK⟩:=_gn
  have _iv : 3 ≤ Fintype.card P := by
    have h:=Finset.card_le_univ s3
    simpa [_iF] using h
  have hs0:1 ≤ s0:=_fa P lk hlk
  have _as:_b.Nodup:=_by P _e r
  have _bi:_f ≤ _b.length:=_d4
  have hbmem:∀ i (hi:i < _f),
      _b[i]'(Nat.lt_of_lt_of_le hi _bi) ∈ _cA P r := by
    intro i hi
    exact (_h7 i (Nat.lt_of_lt_of_le hi _bi)).2 hi
  obtain ⟨suf0,_kI,_⟩ :=
    _af P _e r 0 (Fintype.card P) (Nat.zero_le _)
  have hpref0' : ∃ suf, _b = _ai _e (_d P 0) ++ suf := by
    refine ⟨suf0, ?_⟩
    simpa [_b,_i,_k,_S] using _kI
  obtain ⟨suf2,_kJ,_⟩ :=
    _af P _e r 2 (Fintype.card P) (by omega)
  have hpref2' : ∃ suf, _b = _k P _e r 2 ++ suf := by
    exact ⟨suf2,_kJ⟩
  obtain ⟨hplen,_iG,_ko,_kp⟩ :=
    _gq _b _e _f _as _bi _g4 _eV _b7
  have htopo :
      perm ∈ _aT _f _f (_ay r s0 s1 s2 _f (_c _b)) 0 := by
    exact _cd P _e _g4 _eV _b7 _if
      r hr _b rfl hpref2' _bi perm hplen _iG _ko _kp
  have hdef :
      let n := (_c _b).length
      let full := (Nat.shiftLeft 1 n) - 1
      let _s := (_l n 0).map fun i =>
        Nat.xor (_a (_c _b) i) (Nat.shiftLeft 1 i)
      _aU full (_c _b) _s (_C _b) perm = true := by
    exact _cC P
      (fun vs hn hl m q hb => _aL vs hn hl m q hb)
      _c5 _e _dq _bX _if _g4 _b7 r _f _b0 _bi hbmem
      perm _iG _ko _kp
  have hm0 :
      (Nat.beq lk 3 || Nat.beq lk 4 || Nat.beq lk 5)=true →
      _dX lk (_a (_w _b) 0) (_a (_w _b) 1) = true := by
    intro hm
    exact _hJ P lk r _e hlk hpref0' hm
  have hvg1:=_hK P _go _e r _f _bi hbmem
  have hvg2:=_hL P _d6 _fv _e r
  have hind:=_hM P _eg _e r _f _b0 _bi hbmem
  have htr:=_h8 P _c5 _e r _f _bi hbmem rps pds trs tds _b5
  obtain ⟨gps,hlocal,_bh⟩ :=
    _eR lk r s0 s1 s2
      (_c _b) (_C _b) (_w _b) trs perm
      hm0 hvg1 hvg2 hind htr htopo hdef
  obtain ⟨gpsFast,hlocalFast,hmemFast⟩ :=
    FE._dK lk r s0 s1 s2
      (_c _b) (_C _b) (_w _b) trs gps perm
      hlocal _bh
  have herase:=_el _b _as _cK rps pds trs tds _b5
  obtain ⟨hW0,hpred,hWD⟩ :=
    _d8 _b _as pds tds herase
  obtain ⟨α,hE,hC⟩ :=
    _dS P _cK _e r _f _bi _h7 rps pds trs tds _b5
  have hidx_ne:∀ u (hu:u < _b.length) v (hv:v < _b.length),
      u ≠ v → _b[u] ≠ _b[v] := by
    intro u hu v hv huv heq
    exact huv (_as.getElem_inj_iff.mp heq)
  obtain ⟨den,num,split⟩ :=
    OMA.R_wp_1_3_2_3_conjecture_R1.comparison_counts P
  have hCsum:∀ u < _b.length, ∀ v < _b.length,u ≠ v →
      C1 u v + C1 v u = E := by
    intro u hu v hv huv
    have hne:=hidx_ne u hu v hv huv
    have hh:=split.1 [] _b[u] _b[v] hne
    simpa only [C1,E,dif_pos hu,dif_pos hv,List.nil_append,_bx] using hh
  have hheavy:∀ u v,_v u v perm=true →
      (_a (_c _b) v).testBit u=false →
      2 * E < 3 * C1 u v := by
    intro u v huv _dI
    obtain ⟨hu,hv,_⟩:=_cQ u v perm _iG huv
    have hu' := _ko u hu
    have hv' := _ko v hv
    have hprec:=(_kp u hu' v hv').mp huv
    have hh:=(_bX _ _).mp hprec
    simpa [E,C1,Nat.lt_of_lt_of_le hu' _bi,Nat.lt_of_lt_of_le hv' _bi] using hh
  have hnobal:∀ x < _f, ∀ y,_f ≤ y → y < _b.length →
      (_a (_c _b) y).testBit x=false →
      (_a (_c _b) x).testBit y=false →
      2 * E < 3 * C1 x y ∨ 2 * E < 3 * C1 y x := by
    intro x hx y hy hylen hxy hyx
    have hxlen:x < _b.length:=Nat.lt_of_lt_of_le hx _bi
    have hne : x ≠ y := by omega
    rcases _eV _b[x] _b[y] (hidx_ne x hxlen y hylen hne) with h | h
    · left
      simpa [E,C1,hxlen,hylen] using (_bX _ _).mp h
    · right
      simpa [E,C1,hxlen,hylen] using (_bX _ _).mp h
  refine ⟨gpsFast,hlocalFast, ?_⟩
  intro c
  rw [FE._eG r s0 s1 s2
    (_c _b) (_C _b) (_w _b) pds tds gpsFast c
    hs0 (by simpa [_eT, _m] using hpred)]
  apply _d3 r s0 s1 s2
    (_c _b) (_C _b) (_w _b) pds tds gpsFast c
    (_eM _b) (_eN _b) E C1 _aZ α perm
  · simp [_eT,_m]
  · simpa [_m,_f] using _bi
  · simpa [_m] using hpred
  · exact hW0
  · simpa [_m] using hWD
  · intro u hu v hv huv
    have hu' : u < _b.length := by simpa [_m] using hu
    have hv' : v < _b.length := by simpa [_m] using hv
    exact (_d5 _b _as rps pds trs tds _b5 u v hu' hv' huv).1
  · intro u hu v hv huv D hD
    have hu' : u < _b.length := by simpa [_m] using hu
    have hv' : v < _b.length := by simpa [_m] using hv
    simpa [_m] using
      (_d5 _b _as rps pds trs tds _b5 u v hu' hv' huv).2 D hD
  · exact _dq
  · intro M hM
    simpa [_aZ,_f] using hM
  · exact hE
  · intro u hu v hv huv huvB
    have hu' : u < _b.length := by simpa [_m] using hu
    have hv' : v < _b.length := by simpa [_m] using hv
    have hh:_bx P [(_b[u],_b[v])] =
        ∑ M ∈ _aZ, α M * _eN _b u v M :=
      hC u hu' v hv' huv huvB
    simpa only [C1,dif_pos hu',dif_pos hv'] using hh
  · intro u hu v hv huv
    exact hCsum u (by simpa [_m] using hu)
      v (by simpa [_m] using hv) huv
  · exact hmemFast
  · exact _iG
  · simpa [_f] using _ko
  · simpa using hheavy
  · simpa [_f,_m] using hnobal
  · intro u hu v hv huvB hnuv hnvu hheavy'
    have hu' : u < _b.length := by simpa [_m] using hu
    have hv' : v < _b.length := by simpa [_m] using hv
    have hh : 2 * _bx P [] < 3 * _bx P [(_b[u], _b[v])] := by
      simpa [E,C1,hu',hv'] using hheavy'
    simpa [_b,_f] using
      _cS P
        (fun vs hn hl m q hb => _aL vs hn hl m q hb)
        _d6 _c5 _dq _e r _f u v _b0 _bi _h7 hu' hv' hnuv hnvu hh
theorem _eh (cfg : FC._V) (st _I : PB._bY) (_j : List Nat) (hd : PB._du cfg.leafKind cfg.rB cfg.s0 false [] none st _j = some _I) (_b0 : _I.below.length ≤ 16) (hdepth14 : _I.depth ≤ 14) (_iw : cfg.hasPrev = true → cfg.rB ≤ _I.depth → FC._cn (FC._aQ (FC._ab (if Nat.beq cfg.rB 0 then 0 else if Nat.beq cfg.rB 1 then cfg.s0 else cfg.s0 + _I.s1) _I.below)) (FC._cD cfg.prevPrefsBSTs _I.depth) = true) (hmono_dead : FC._dA cfg.leafKind cfg.rB _I.depth cfg.s0 _I.s1 _I.s2 _I.below _I.outL _I.incL = false) : FE._aW cfg (_r st) _j = some (_r _I) := by
  classical
  unfold PB._du at hd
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
        let _iN :=
          if Nat.beq _j.length 1 then false
          else if Nat.beq _j.length 2 then
            PB._u
              (Nat.xor full
                (Nat.lor (PB._a _j 0)
                  (PB._a _j 1))) st.rps
          else
            !Nat.beq
              (Nat.lor
                (Nat.lor (PB._a _j 0)
                  (PB._a _j 1))
                (PB._a _j 2)) full ||
            PB._u
              (Nat.xor full
                (Nat.lor (PB._a _j 0)
                  (PB._a _j 1))) st.rps ||
            PB._u
              (Nat.xor full
                (Nat.lor (PB._a _j 0)
                  (PB._a _j 2))) st.rps ||
            PB._u
              (Nat.xor full
                (Nat.lor (PB._a _j 1)
                  (PB._a _j 2))) st.rps
        change (if _iN=true then none else _)=some _I at hd
        by_cases hw:_iN=true
        · rw [if_pos hw] at hd
          cases hd
        · rw [if_neg hw] at hd
          have _bh : _j ∈ PB._bS none cfg.rB cfg.s0 st := by
            apply (PB._dj _j _).mp
            cases h:PB._bw _j
                (PB._bS none cfg.rB cfg.s0 st) with
            | false => simp [h] at hm
            | true => rfl
          have hltrue :
              PB._bA cfg.rB st.depth cfg.leafKind _j = true := by
            cases h:PB._bA cfg.rB st.depth cfg.leafKind _j with
            | false => simp [h] at hl
            | true => rfl
          have hfull3:_j.length=3 →
              Nat.lor
                (Nat.lor (PB._a _j 0)
                  (PB._a _j 1))
                (PB._a _j 2) =
                  (Nat.shiftLeft 1 st.below.length) - 1 := by
            intro h3
            have hb:Nat.beq
                (Nat.lor
                  (Nat.lor (PB._a _j 0)
                    (PB._a _j 1))
                  (PB._a _j 2)) full = true := by
              cases h:Nat.beq
                  (Nat.lor
                    (Nat.lor (PB._a _j 0)
                      (PB._a _j 1))
                    (PB._a _j 2)) full with
              | false =>
                have hwtrue : _iN = true := by
                  dsimp only [_iN]
                  rw [h3,h]
                  rfl
                exact False.elim (hw hwtrue)
              | true => rfl
            exact Nat.eq_of_beq_eq_true hb
          have hfastmem :
              _j ∈ FC._al cfg (_r st) :=
            (_cM cfg st _j _bh hfull3).2
          rcases hadd:PB._X
              st.below.length ((Nat.shiftLeft 1 st.below.length) - 1) 0 _j
              st.below st.outL st.rps st.pds st.trs st.tds with
            ⟨nb,no,nrps,npds,ntrs,ntds⟩
          rw [hadd] at hd
          try dsimp only at hd
          let ni := ni0 ++ _j.map
            (fun m => PB._x (Nat.xor full m)+(_j.length - 1))
          let badL :=
            if Nat.beq cfg.s0 2 then
              Nat.ble
                (PB._x
                  (Nat.xor (PB._a no 0)
                    (Nat.land (PB._a no 0)
                      (PB._a no 1))) +
                  (6 - PB._a ni 1)) 1
            else
              Nat.ble
                (PB._x
                  (Nat.xor (PB._a no 0)
                    (Nat.land (PB._a no 0)
                      (PB._a no 1))) +
                  (6 - PB._a ni 1)) 1 ||
              Nat.ble
                (PB._x
                  (Nat.xor (PB._a no 0)
                    (Nat.land (PB._a no 0)
                      (PB._a no 2))) +
                  (6 - PB._a ni 2)) 1 ||
              Nat.ble
                (PB._x
                  (Nat.xor (PB._a no 1)
                    (Nat.land (PB._a no 1)
                      (PB._a no 2))) +
                  (6 - PB._a ni 2)) 1
          change (if badL=true then none else _)=some _I at hd
          by_cases hL:badL=true
          · rw [if_pos hL] at hd
            cases hd
          · rw [if_neg hL] at hd
            have heq:=Option.some.inj hd
            subst _I
            have hpguard :
                (cfg.hasPrev && Nat.ble cfg.rB (st.depth+1) &&
                  !FC._cn
                    (FC._aQ
                      (FC._ab
                        (if Nat.beq cfg.rB 0 then 0
                         else if Nat.beq cfg.rB 1 then cfg.s0
                         else cfg.s0 +
                           (if Nat.beq st.depth 0 then _j.length else st.s1))
                        nb))
                    (FC._cD cfg.prevPrefsBSTs (st.depth + 1))) = false := by
              cases hc:cfg.hasPrev with
              | false => rfl
              | true =>
                cases hb:Nat.ble cfg.rB (st.depth+1) with
                | false => rfl
                | true =>
                  have hp:FC._cn
                      (FC._aQ
                        (FC._ab
                          (if Nat.beq cfg.rB 0 then 0
                           else if Nat.beq cfg.rB 1 then cfg.s0
                           else cfg.s0 +
                             (if Nat.beq st.depth 0 then _j.length else st.s1))
                          nb))
                      (FC._cD cfg.prevPrefsBSTs (st.depth+1))=true :=
                    _iw hc (Nat.le_of_ble_eq_true hb)
                  rw [hp]
                  rfl
            have hsize :
                (Nat.ble 17 nb.length || Nat.ble 15 (st.depth + 1)) = false := by
              have hlen16' : nb.length≤16:=_b0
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
                FC._dA cfg.leafKind cfg.rB (st.depth+1) cfg.s0
                  (if Nat.beq st.depth 0 then _j.length else st.s1)
                  (if Nat.beq st.depth 1 then _j.length else st.s2)
                  nb no ni=false:=hmono_dead
            unfold FE._aW
            rw [if_neg (not_not_intro hfastmem)]
            unfold _r
            dsimp only
            simp only [FE._ib,
              hltrue,Bool.not_true,Bool.false_eq_true,if_false,
              FE._hu,hi,
              _hx,FE._U]
            change (if _iN=true then none else _)=_
            rw [if_neg hw]
            have hadd_fast:FC._X
                st.below.length ((Nat.shiftLeft 1 st.below.length) - 1) 0 _j
                st.below st.outL st.rps st.pds st.trs st.tds =
                (nb, no, nrps, npds, ntrs, ntds) := by
              rw [_gM]
              exact hadd
            simp only [hadd_fast,FE._gC,
              FE._U,FE._aJ]
            dsimp only [ni,full] at hmono'
            change (if badL=true then none else _)=_
            rw [if_neg hL]
            rw [if_neg (by rw [hpguard]; decide)]
            rw [if_neg (by rw [hmono']; decide)]
            rw [if_neg (by rw [hsize]; decide)]
set_option maxHeartbeats 1200000 in open PB in theorem _fp (P : Type) [PartialOrder P] [Fintype P] (_eg : ¬ ∃ L : Set P, L.Nonempty ∧ (∃ y, y ∉ L) ∧ ∀ x ∈ L, ∀ y ∉ L, x < y) (rigid : ∀ (e : P ≃o P) (x : P), e x = x) (_gn : ∃ s : Finset P, (s : Set P).Pairwise (fun a b => ¬ a ≤ b) ∧ s.card = 3 ∧ ∀ t : Finset P, (t : Set P).Pairwise (fun a b => ¬ a ≤ b) → t.card ≤ 3) (_go : ¬ (∃ x y : P, x ≠ y ∧ (∀ k : P, k < x ↔ k < y) ∧ ∀ p ∈ [(x, y), (y, x)], ∀ a b : P, p.1 < a → ¬ p.2 < a → p.1 < b → ¬ p.2 < b → a < b ∨ a = b ∨ b < a)) (_e : P → P → Prop) (cfg : FC._V) (hr : cfg.rB ≤ 2) (hlk0 : cfg.leafKind = 0 → cfg.rB = 0) (hlk : PB._bn cfg.leafKind P) (_b0 : (PB._i P _e cfg.rB).length ≤ 16) (hinit : PB._R P _e cfg.rB 0 (PB._aO cfg.leafKind)) (_ft : ∀ t st, PB._R P _e cfg.rB t st → PB._G P _e cfg.rB (t + 1) ≠ [] → (PB._k P _e cfg.rB (t + 1)).length ≤ 16 → t + 1 ≤ 14 → ∃ _I, FE._aW cfg (_r st) ((PB._G P _e cfg.rB (t + 1)).map (PB._g (PB._k P _e cfg.rB t))) = some (_r _I) ∧ PB._R P _e cfg.rB (t + 1) _I) : ∃ K _ag, 1 ≤ K ∧ K ≤ 14 ∧ cfg.rB ≤ K ∧ PB._cF P _e cfg.rB K ≠ [] ∧ (∀ c rest, PB._cF P _e cfg.rB K = c :: rest → c ∈ FC._al cfg (_r (PB._aO cfg.leafKind))) ∧ FE._ax cfg (_r (PB._aO cfg.leafKind)) (PB._cF P _e cfg.rB K) = some (_r _ag) ∧ _ag.depth = K ∧ _ag.s1 = (PB._d P 1 ∩ PB._aw P cfg.rB).ncard ∧ _ag.s2 = (PB._d P 2 ∩ PB._aw P cfg.rB).ncard ∧ _ag.below = PB._c (PB._i P _e cfg.rB) ∧ _ag.outL = PB._C (PB._i P _e cfg.rB) ∧ _ag.incL = PB._w (PB._i P _e cfg.rB) ∧ PB._H _ag.below _ag.rps _ag.pds _ag.trs _ag.tds (fun i j => ∃ (hi : i < (PB._i P _e cfg.rB).length) (hj : j < (PB._i P _e cfg.rB).length), ¬ (PB._i P _e cfg.rB)[i] ≤ (PB._i P _e cfg.rB)[j] ∧ ¬ (PB._i P _e cfg.rB)[j] ≤ (PB._i P _e cfg.rB)[i]) := by
  classical
  have _bi : ∀ t, (_k P _e cfg.rB t).length ≤ 16 := by
    intro t
    by_cases ht:t ≤ Fintype.card P
    · obtain ⟨suf,heq,_⟩ :=
        _af P _e cfg.rB t (Fintype.card P) ht
      have _cc:=congrArg List.length heq
      change (_i P _e cfg.rB).length =
        (_k P _e cfg.rB t ++ suf).length at _cc
      simp only [List.length_append] at _cc
      omega
    · rw [_a8 P _e cfg.rB t (by omega)]
      exact _b0
  have hM0 : (_d P 0).ncard = 3 ∨ (_d P 0).ncard = 2 := by
    rw [_bb]
    have hh:_bn cfg.leafKind P:=hlk
    unfold _bn at hh
    split_ifs at hh <;> first
      | exact Or.inl hh
      | exact Or.inr hh.1
  have hM0two : cfg.leafKind ≠ 0 → (_d P 0).ncard = 2 := by
    intro h
    rw [_bb]
    have hh:_bn cfg.leafKind P:=hlk
    unfold _bn at hh
    split_ifs at hh <;> first
      | contradiction
      | exact hh.1
  have _hV : ∃ k, _d P (k + 1) ∩ _aw P cfg.rB = ∅ := by
    refine ⟨Fintype.card P, ?_⟩
    apply Set.ext
    intro x
    constructor
    · intro hx
      obtain ⟨t,ht,hxt⟩:=_hq P x
      have hne : t ≠ Fintype.card P + 1 := by omega
      exact (Set.disjoint_left.mp (_bD P hne)) hxt hx.1
    · intro hx
      exact hx.elim
  let K := Nat.find _hV
  have hKempty:_d P (K+1) ∩ _aw P cfg.rB = ∅ :=
    Nat.find_spec _hV
  have hKminimal : ∀ t < K, _d P (t + 1) ∩ _aw P cfg.rB ≠ ∅ := by
    intro t ht
    exact Nat.find_min _hV ht
  have hnonempty : ∀ t < K, _G P _e cfg.rB (t + 1) ≠ [] := by
    intro t ht hnil
    apply hKminimal t ht
    apply Set.ext
    intro x
    constructor
    · intro hx
      have hm:=(_aV
        (_ak (_k P _e cfg.rB t) _e)
        (_d P (t+1) ∩ _aw P cfg.rB) x).2 hx
      change x ∈ _G P _e cfg.rB (t+1) at hm
      rw [hnil] at hm
      exact List.not_mem_nil hm
    · intro hx
      exact hx.elim
  have _kK : (_d P 1 ∩ _aw P cfg.rB).Nonempty := by
    by_cases hr0:cfg.rB=0
    · rw [hr0]
      exact _ej P _eg rigid _gn
    · have hlk' : cfg.leafKind ≠ 0 := by
        intro h
        exact hr0 (hlk0 h)
      obtain ⟨h1,_⟩ :=
        _cB P rigid _gn _go (hM0two hlk')
      obtain ⟨x,hx⟩:=h1
      refine ⟨x,hx, ?_⟩
      apply _bV P cfg.rB
      exact ⟨1, by omega, hx⟩
  have hKpos : 1 ≤ K := by
    by_contra h
    have _dM : K = 0 := by omega
    rw [_dM] at hKempty
    obtain ⟨x,hx⟩:=_kK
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
      _cB P rigid _gn _go (hM0two hlk')
    obtain ⟨x,hx⟩:=h2
    have hxH : x ∈ _aw P cfg.rB := by
      apply _bV P cfg.rB
      exact ⟨2, by omega, hx⟩
    have hx' : x ∈ _d P (K + 1) ∩ _aw P cfg.rB := by
      simpa [hK1] using And.intro hx hxH
    rw [hKempty] at hx'
    exact hx'
  have hrec:∀ t,
      _k P _e cfg.rB (t+1) =
        _k P _e cfg.rB t ++ _G P _e cfg.rB (t + 1) := by
    intro t
    rfl
  have hlenlower:∀ t ≤ K,
      (_d P 0).ncard + t ≤ (_k P _e cfg.rB t).length := by
    intro t ht
    induction t with
    | zero =>
        change (_d P 0).ncard ≤
          (_ai _e (_d P 0)).length
        rw [_au]
    | succ t ih =>
        have htK : t < K := by omega
        have ih' := ih (by omega)
        have hn:=hnonempty t htK
        have hp : 1 ≤ (_G P _e cfg.rB (t + 1)).length := by
          cases h:_G P _e cfg.rB (t+1) with
          | nil => exact False.elim (hn h)
          | cons x xs => simp [h]
        rw [hrec,List.length_append]
        omega
  have hKle : K ≤ 14 := by
    have h:=hlenlower K (le_refl K)
    have hb:=_bi K
    rcases hM0 with h | h <;> omega
  have _fO : ∀ t, K ≤ t → _k P _e cfg.rB t = _k P _e cfg.rB K := by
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
          have hs:_d P (t+1) ∩ _aw P cfg.rB = ∅ :=
            _gz P cfg.rB (K + 1) hKempty (t + 1) (by omega)
          have hn : _G P _e cfg.rB (t + 1) = [] := by
            cases h:_G P _e cfg.rB (t+1) with
            | nil => rfl
            | cons x xs =>
                have hx : x ∈ _G P _e cfg.rB (t + 1) := by rw [h]; simp
                change x ∈ _ai (_ak (_k P _e cfg.rB t) _e)
                  (_d P (t+1) ∩ _aw P cfg.rB) at hx
                have hx' := (_aV _ _ x).1 hx
                rw [hs] at hx'
                exact hx'.elim
          rw [hrec,hn,List.append_nil,ih hKt]
  have _b1 : _k P _e cfg.rB K = _i P _e cfg.rB := by
    have ht:=_fO (max K (Fintype.card P)) (Nat.le_max_left _ _)
    have hf:=_a8 P _e cfg.rB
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
        cases h:FE._aW cfg st c with
        | none => rfl
        | some st' => exact ih b st'
  have _gl:∀ t ≤ K, ∃ st,
      FE._ax cfg (_r (_aO cfg.leafKind))
        (_cF P _e cfg.rB t)=some (_r st) ∧
      _R P _e cfg.rB t st := by
    intro t ht
    induction t with
    | zero =>
        exact ⟨_aO cfg.leafKind,rfl,hinit⟩
    | succ t ih =>
        obtain ⟨st, hs, hi⟩ := ih (by omega)
        obtain ⟨next,hn,hni⟩:=_ft t st hi
          (hnonempty t (by omega)) (_bi (t + 1)) (by omega)
        refine ⟨next, ?_,hni⟩
        have hp:_cF P _e cfg.rB (t+1) =
            _cF P _e cfg.rB t ++
              [((_G P _e cfg.rB (t+1)).map
                (_g (_k P _e cfg.rB t)))] := by
          simp [_cF,List.range_succ]
        rw [hp,happend,hs]
        simpa [FE._ax,hn]
  obtain ⟨st,hs,hi⟩:=_gl K (le_refl K)
  have hs2 : st.s2 = (_d P 2 ∩ _aw P cfg.rB).ncard := by
    by_cases hk:K≤1
    · have hK1 : K = 1 := by omega
      have he : _d P 2 ∩ _aw P cfg.rB = ∅ := by simpa [hK1] using hKempty
      simp only [_R] at hi
      simpa [hk,he] using hi.2.2.1
    · simp only [_R] at hi
      simpa [hk] using hi.2.2.1
  have hpne : _cF P _e cfg.rB K ≠ [] := by
    intro h
    have hl:=congrArg List.length h
    simp [_cF] at hl
    omega
  refine ⟨K,st,hKpos,hKle,hrK,hpne, ?_,hs, ?_, ?_,hs2, ?_, ?_, ?_, ?_⟩
  · intro c rest hcons
    have hfc:=hs
    rw [hcons] at hfc
    dsimp only [FE._ax] at hfc
    cases hnx:FE._aW cfg (_r (_aO cfg.leafKind)) c with
    | none => simp [hnx] at hfc
    | some nst =>
        exact FE._bu cfg
          (_r (_aO cfg.leafKind)) nst c hnx
  · exact hi.1
  · simpa [_R, show K ≠ 0 by omega] using hi.2.1
  · simpa [_R,_b1] using hi.2.2.2.2.1
  · simpa [_R,_b1] using hi.2.2.2.2.2.1
  · simpa [_R,_b1] using hi.2.2.2.2.2.2.1
  · simpa [_R,_b1] using hi.2.2.2.2.2.2.2
set_option maxHeartbeats 1600000 in
open PB in
theorem _hy (P:Type) [PartialOrder P] [Fintype P]
    (_eg:¬ ∃ L:Set P,L.Nonempty∧(∃ y,y ∉ L) ∧ ∀ x ∈ L, ∀ y ∉ L,x < y)
    (rigid:∀ (e:P ≃o P) (x:P),e x=x)
    (_gn:∃ s:Finset P,(s:Set P).Pairwise (fun a b => ¬ a ≤ b)∧s.card=3 ∧
      ∀ t:Finset P,(t:Set P).Pairwise (fun a b => ¬ a ≤ b) → t.card≤3)
    (_d6:∀ x:P,({y:P | ¬ x ≤ y ∧ ¬ y ≤ x}:Set P).ncard≤6)
    (_go:¬ (∃ x y:P,x ≠ y∧(∀ k:P,k < x ↔ k < y) ∧
      ∀ p ∈ [(x,y),(y,x)], ∀ a b:P,p.1 < a → ¬ p.2 < a → p.1 < b → ¬ p.2 < b →
        a < b∨a=b∨b < a))
    (_fv:¬ (∃ x y:P,x ≠ y∧(∀ k:P,x < k ↔ y < k) ∧
      ∀ p ∈ [(x,y),(y,x)], ∀ a b:P,a < p.1 → ¬ a < p.2 → b < p.1 → ¬ b < p.2 →
        b < a∨a=b∨a < b))
    (_c5 :
      let cnt (_gS : List (P × P)) :=
        Nat.card {σ : P ≃ Fin (Fintype.card P) //
          (∀ a b:P,a < b → σ a < σ b) ∧ ∀ c ∈ _gS, σ c.1 < σ c.2}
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
    (lk r:ℕ) (hr:r≤2) (hlk0:lk=0 → r=0) (hlk:PB._bn lk P)
    (_i9:(PB._aw P r).ncard≤16)
    (hasPrev:Bool) (_dp:FC.BST) (prevPrefsBSTs:List FC.BST)
    (_cG _bL:List (List ℕ))
    (hhas0:lk=0 → hasPrev=false)
    (_ew:hasPrev=true →
      1 ≤ r ∧
      (PB._aw P (r - 1)).ncard≤16 ∧
      PB._c
        (PB._i P
          (fun x y => 2 * PB._bx P [] < 3 * PB._bx P [(x,y)]) (r - 1)) ∈ _cG ∧
      FC._gs _dp prevPrefsBSTs _cG=true)
    (hrun:∃ steps tape,
      FC._t (FC._bk lk r hasPrev _dp prevPrefsBSTs)
        steps (FC._dn (FC._bk lk r hasPrev _dp prevPrefsBSTs))
        tape []=some ([],[],_bL)) :
    PB._c
      (PB._i P
        (fun x y => 2 * PB._bx P [] < 3 * PB._bx P [(x, y)]) r) ∈ _bL := by
  classical
  let _e : P → P → Prop := fun x y => 2 * _bx P [] < 3 * _bx P [(x, y)]
  let cfg := FC._bk lk r hasPrev _dp prevPrefsBSTs
  have hp:=_fs P _c5 _i1
  have _dq:0 < _bx P []:=hp.1
  have _g4:∀ x, ¬ _e x x:=hp.2.1
  have _eV:∀ x y,x ≠ y → _e x y∨_e y x:=hp.2.2.1
  have _b7:∀ x y z,_e x y → _e y z → _e x z:=hp.2.2.2.1
  have _if:∀ x y,x < y → _e x y:=hp.2.2.2.2
  obtain ⟨s3,hs3,_iF,_cK⟩:=_gn
  have _hi : 3 ≤ Fintype.card P := by
    have h:=Finset.card_le_univ s3
    omega
  have hs0 : (_d P 0).ncard = if Nat.beq lk 0 then 3 else 2 := by
    by_cases h:lk=0
    · have hh:=hlk
      simp only [_bn,if_pos h] at hh
      simpa [h,_bb] using hh
    · have hh:=hlk
      simp only [_bn,if_neg h] at hh
      split_ifs at hh <;> simpa [h,_bb] using hh.1
  have hs0_cfg : cfg.s0 = (_d P 0).ncard := by
    dsimp [cfg,FC._bk]
    exact hs0.symm
  have hs0ge : 2 ≤ (_d P 0).ncard := by
    rw [hs0]
    split <;> omega
  have _b0 : (_i P _e r).length ≤ 16 := by
    rw [_cJ]
    exact _i9
  obtain ⟨_kk,_d4,_h7⟩ :=
    _da P _e r hr hs0ge
  have _ft:∀ t st,
      _R P _e cfg.rB t st →
      _G P _e cfg.rB (t+1) ≠ [] →
      (_k P _e cfg.rB (t+1)).length≤16 →
      t+1≤14 →
      ∃ _I,
        FE._aW cfg (_r st)
          ((_G P _e cfg.rB (t+1)).map (_g (_k P _e cfg.rB t))) =
          some (_r _I) ∧
        _R P _e cfg.rB (t + 1) _I := by
    intro t st hst hnxt ht16 ht14
    change _R P _e r t st at hst
    change _G P _e r (t+1) ≠ [] at hnxt
    change (_k P _e r (t+1)).length≤16 at ht16
    have _kL:=_cT P _cK _e _eV _b7 r t st hst hnxt
      (fun w hw => _in P _cK _d6 _e r t st hst ht16 w hw)
      (fun w hw => _io P _cK _e r t hr st hst w hw)
    have _kn:=_fP P _cK
      (fun a b c d => OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1._z45 P _cK a b c d) _e r t st hst hnxt
    have hbadL:=_h9 P _d6 _c5 _e _dq
      (fun _ _ => Iff.rfl) _eV _b7 lk r t hlk ht16
    obtain ⟨_I,_kB,_i2⟩ :=
      _dT P _d6 _e lk r t hr hlk false []
        (fun h => by cases h) st hst ht16 _kL (_g6 P _e lk r t hlk)
        _kn hbadL (fun hh => by cases hh)
    refine ⟨_I, ?_,_i2⟩
    have _hW:=_i2
    dsimp only [_R] at _hW
    have hnd:_I.depth=t+1:=_hW.1
    have hns1 : _I.s1 = (_d P 1 ∩ _aw P r).ncard := by
      simpa [show t + 1 ≠ 0 by omega] using _hW.2.1
    have hns2:_I.s2=if t+1≤1 then 0 else (_d P 2 ∩ _aw P r).ncard :=
      _hW.2.2.1
    have hnb:_I.below=_c (_k P _e r (t+1)) :=
      _hW.2.2.2.2.1
    have hno:_I.outL=_C (_k P _e r (t+1)) :=
      _hW.2.2.2.2.2.1
    have hni:_I.incL=_w (_k P _e r (t+1)) :=
      _hW.2.2.2.2.2.2.1
    apply _eh cfg st _I
    · simpa only [cfg,FC._bk, ← hs0,Bool.false_eq_true,if_false] using _kB
    · rw [hnb,_m]
      exact ht16
    · rw [hnd]
      exact ht14
    · intro hh hrt
      change hasPrev=true at hh
      rw [hnd] at hrt
      change r ≤ t+1 at hrt
      obtain ⟨hr1,hHprev16,_it,_iu⟩:=_ew hh
      have _cu : (_i P _e (r - 1)).length ≤ 16 := by
        rw [_cJ]
        exact hHprev16
      have _jG : lk ≠ 0 := by
        intro hz
        have hf:=hhas0 hz
        rw [hf] at hh
        cases hh
      have hs02 : (_d P 0).ncard = 2 := by simpa [_jG] using hs0
      have hextr:=_b6 P _e _g4 _eV _b7
        r (t+1) hr1 hr hrt hs02 _cu
      have _kM:=(FE._ex _dp prevPrefsBSTs
        _cG _iu _ _it).2 (t + 1) (by omega)
      have harg :
          FC._ab
            (if Nat.beq cfg.rB 0 then 0 else if Nat.beq cfg.rB 1 then cfg.s0 else cfg.s0+_I.s1)
            _I.below =
          FC._b2 (t+1)
            (_c (_i P _e (r - 1))) := by
        dsimp only [cfg,FC._bk]
        rw [← hs0,hns1,hnb]
        exact hextr
      rw [harg,hnd]
      exact _kM
    · dsimp only [cfg,FC._bk]
      rw [← hs0,hnd,hns1,hns2,hnb,hno,hni]
      exact _hj P _hi _d6 _fv _c5 _e _dq
        (fun _ _ => Iff.rfl) _g4 _eV _b7 _if lk r (t + 1) hr (by omega) hlk ht16
  obtain ⟨K,_ag,hK1,hK14,hrK,_iV,_ir,_gl,
      _hN,hs1,hs2,_bc,_iR,hinc,_b5⟩ :=
    _fp P _eg rigid ⟨s3,hs3,_iF,_cK⟩ _go
      _e cfg hr hlk0 hlk _b0 (_im P _e lk r hlk) _ft
  obtain ⟨steps,tape,hdfs⟩:=hrun
  rw [_fH cfg] at hdfs
  have hsurv:=FE._fi cfg steps
    (_r (_aO cfg.leafKind)) (_r _ag)
    (FC._al cfg (_r (_aO cfg.leafKind)))
    [] (_cF P _e cfg.rB K) tape [] [] _bL
    _iV _ir _gl hdfs
    (by simpa [_r, _hN] using hrK)
    (by simpa [_r, _hN] using hK1)
    (by
      intro hh
      change hasPrev=true at hh
      obtain ⟨hr1,hHprev16,_it,_iu⟩:=_ew hh
      have _cu : (_i P _e (r - 1)).length ≤ 16 := by
        rw [_cJ]
        exact hHprev16
      have _jG : lk ≠ 0 := by
        intro hz
        have hf:=hhas0 hz
        rw [hf] at hh
        cases hh
      have hs02 : (_d P 0).ncard = 2 := by simpa [_jG] using hs0
      have hextr:=_fn P _hi _e _g4 _eV _b7
        r hr1 hr hs02 _cu
      have _kN:=(FE._ex _dp prevPrefsBSTs
        _cG _iu _ _it).1
      have harg :
          FC._ab
            (if Nat.beq cfg.rB 0 then 0 else if Nat.beq cfg.rB 1 then cfg.s0 else cfg.s0+(_r _ag).s1)
            (_r _ag).below =
          _c (_i P _e (r - 1)) := by
        dsimp only [cfg,FC._bk,_r]
        rw [← hs0,hs1,_bc]
        exact hextr
      rw [harg]
      exact _kN)
    (by
      have _hA:=_b5
      rw [_bc] at _hA
      have hnode:=_fo P _eg ⟨s3,hs3,_iF,_cK⟩
        _d6 _go _fv _c5 _i1 lk r hr hlk _e (fun _ _ => Iff.rfl)
        _b0 _d4 _h7 _ag.rps _ag.pds _ag.trs _ag.tds _hA
      dsimp only [cfg,FC._bk,_r]
      simpa only [cfg,FC._bk, ← hs0,hs1,hs2,_bc,_iR,hinc] using hnode)
  simpa only [cfg,FC._bk,_r,_bc] using hsurv
open PB in theorem fast_leaf0_sound (h0 : ∃ steps tape, FC._t (FC._bk 0 0 false FC.BST.lf []) steps (FC._dn (FC._bk 0 0 false FC.BST.lf [])) tape [] = some ([], [], [])) : OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1.H1 := by
 classical
 intro P _ _ _nonchain _eg rigid _gn _d6 noVG _c5 hM0
 dsimp only
 by_contra _i1
 have hlk : _bn 0 P := by
  simpa [_bn] using hM0
 have _kf : (_d P 0).ncard = 3 := by
  simpa only [_bb] using hM0
 have _i9:(_aw P 0).ncard≤16 :=
  Nat.le_trans (_ey P _kf _d6) (by decide)
 have _bh:=_hy P _eg rigid _gn _d6 noVG.1 noVG.2 _c5 _i1
  0 0 (by decide) (fun _ => rfl) hlk _i9 false FC.BST.lf [] [] []
  (fun _ => rfl) (fun h => by cases h) h0
 cases _bh
end PF
namespace FC
private def _df (cfg:_V) (st:_K) (k:Nat):_K × List (List Nat) :=
  (st,(_al cfg st).drop k)
private def _hl:Nat → List Nat → BST × List Nat
  | 0,xs => (.lf,xs)
  | n+1,xs =>
    let lSz := n / 2
    let (l, xs1) := _hl lSz xs
    match xs1 with
    | [] => (l,[])
    | k :: xs2 =>
      let (r, xs3) := _hl (n - lSz) xs2
      (.nd l k r,xs3)
private def mkBST (xs:List Nat):BST:=(_hl xs.length xs).1
private def _x0:=0x10032000200200002013200010003
private def _x1:=0x1002100020010000200000003
private def _x2:=0x1002100010010000200000003
private def _x3:=0x10021000100000003
private def _x4:=0x1002000010010000200000003
private def _x5:=0x1002000020010000200000003
private def _x6:=0x10032000800210002013200010003
private def _x7:=0x10031000200100002013100010003
private def _n0:_K:=⟨0,0,0,7,[1,2,4],[0,0,0],[2,2,2],[3,5,6],[3,5,6],[7],[7]⟩
private def _aa:_V:=_bk 0 0 false .lf []
private def _kO:List (_K × List (List Nat)):=_dn _aa
private def _ap:List (List Nat):=[]
private def s0_t0:List Nat:=[
  _x3,_x3,_x3,_x3,_x3,_x3
]
private def _kq:List (_K × List (List Nat)):=[
  _df _aa _n0 3
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _jH :
    _B _aa 715 _kO s0_t0 _ap _kq _ap = true := by decide
private def s0_t1:List Nat:=[]
private def _kr:List (_K × List (List Nat)):=[
  _df _aa ⟨1,2,0,24,[1,2,4,9,18],[8,16,0,0,0],[3,3,4,3,3],[24,20,17,12,10,3,5,6],[27,22,19,13,11,3,5,6],[28,21,14,7],[31,23,15,7]⟩ 43,
  _df _aa _n0 9
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _jI :
    _B _aa 932 _kq s0_t1 _ap _kr _ap = true := by decide
private def s0_t2:List Nat:=[
  _x7,_x7,_x7
]
private def _ks:List (_K × List (List Nat)):=[
  _df _aa _n0 10
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _jJ :
    _B _aa 778 _kr s0_t2 _ap _ks _ap = true := by decide
private def s0_t3:List Nat:=[
  _x3,_x3,_x0,_x0,_x0,_x0,_x3,_x3,_x3,_x0,_x0,_x0,_x3,_x0,_x0,_x0,_x3,_x3,_x0,_x0,_x0,_x0,_x0,_x0
]
private def _kt:List (_K × List (List Nat)):=[
  _df _aa ⟨1,2,0,24,[1,2,4,9,20],[8,0,16,0,0],[3,4,3,3,3],[24,18,17,12,10,3,5,6],[29,22,21,13,11,3,5,6],[26,19,14,7],[31,23,15,7]⟩ 58,
  _df _aa _n0 11
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _jK :
    _B _aa 939 _ks s0_t3 _ap _kt _ap = true := by decide
private def s0_t4:List Nat:=[
  _x3,_x3,_x0,_x3,_x3,_x3,_x3,_x3,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x0,_x3,_x3,_x3,_x0,_x0,_x0,_x3,_x3,_x0,_x0,_x0,_x0,_x0,_x0,_x3,_x0,_x0,_x0,_x3,_x0,_x0,_x0
]
private def _ku:List (_K × List (List Nat)):=[
  _df _aa _n0 12
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _jL :
    _B _aa 537 _kt s0_t4 _ap _ku _ap = true := by decide
private def s0_t5:List Nat:=[]
private def _kv:List (_K × List (List Nat)):=[
  _df _aa _n0 15
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _jM :
    _B _aa 770 _ku s0_t5 _ap _kv _ap = true := by decide
private def s0_t6:List Nat:=[]
private def _kw:List (_K × List (List Nat)):=[
  _df _aa ⟨1,2,0,24,[1,2,4,10,20],[0,8,16,0,0],[4,3,3,3,3],[24,18,17,12,9,3,5,6],[30,22,21,14,11,3,5,6],[25,19,13,7],[31,23,15,7]⟩ 37,
  _df _aa _n0 17
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _jN :
    _B _aa 934 _kv s0_t6 _ap _kw _ap = true := by decide
private def s0_t7:List Nat:=[]
private def _kx:List (_K × List (List Nat)):=[
  _df _aa _n0 17
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _jO :
    _B _aa 723 _kw s0_t7 _ap _kx _ap = true := by decide
private def s0_t8:List Nat:=[]
private def _ky:List (_K × List (List Nat)):=[
  _df _aa ⟨1,2,0,24,[1,2,4,10,22],[0,24,16,0,0],[4,2,3,3,2],[24,17,12,9,3,5,6],[30,23,14,11,3,5,6],[25,13,7],[31,15,7]⟩ 25,
  _df _aa _n0 19
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _jP :
    _B _aa 945 _kx s0_t8 _ap _ky _ap = true := by decide
private def s0_t9:List Nat:=[]
private def _jW:List (_K × List (List Nat)):=[
  _df _aa _n0 22
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _jQ :
    _B _aa 835 _ky s0_t9 _ap _jW _ap = true := by decide
private def _kP:List Nat:=[]
private def _jX:List (_K × List (List Nat)):=[
  _df _aa _n0 28
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _jk :
    _B _aa 947 _jW _kP _ap _jX _ap = true := by decide
private def _kQ:List Nat:=[]
private def _jY:List (_K × List (List Nat)):=[
  _df _aa ⟨1,3,0,56,[1,2,4,9,18,36],[8,16,32,0,0,0],[4,4,4,4,4,4],[48,40,34,33,24,20,17,12,10,3,5,6],[54,45,38,37,27,22,19,13,11,3,5,6],[56,49,42,35,28,21,14,7],[63,55,47,39,31,23,15,7]⟩ 70,
  _df _aa _n0 38
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _jl :
    _B _aa 918 _jX _kQ _ap _jY _ap = true := by decide
private def _kR:List Nat:=[
  _x2,_x2,_x4,_x4,_x4,_x4
]
private def _jZ:List (_K × List (List Nat)):=[
  _df _aa _n0 38
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _jm :
    _B _aa 576 _jY _kR _ap _jZ _ap = true := by decide
private def _kS:List Nat:=[
  _x2,_x2,_x4,_x4,_x2,_x2,_x2,_x2,_x4,0x2002000010010000200000003,0x2002000010010000200000003,0x2002000010010000200000003,_x4,0x3002000020010000200000003,0x3002000020010000200000003,_x2
]
private def _j0:List (_K × List (List Nat)):=[
  _df _aa ⟨1,3,0,56,[1,2,4,9,18,38],[8,48,32,0,0,0],[4,3,4,4,4,3],[48,40,33,24,20,17,12,10,3,5,6],[54,47,39,27,22,19,13,11,3,5,6],[56,49,28,21,14,7],[63,55,31,23,15,7]⟩ 42,
  _df _aa _n0 40
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _jn :
    _B _aa 947 _jZ _kS _ap _j0 _ap = true := by decide
private def _kT:List Nat:=[
  _x6,_x7,_x2,_x1,_x2,_x1,_x1,_x2,_x2,_x1,_x1,_x1,_x1,_x1,_x1,_x1,_x5,_x5
]
private def _j1:List (_K × List (List Nat)):=[
  _df _aa ⟨1,3,0,56,[1,2,4,9,19,36],[24,16,32,0,0,0],[3,4,4,4,3,4],[48,40,34,33,24,20,12,10,3,5,6],[55,45,38,37,27,23,13,11,3,5,6],[56,42,35,28,14,7],[63,47,39,31,15,7]⟩ 85,
  _df _aa _n0 42
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _jo :
    _B _aa 949 _j0 _kT _ap _j1 _ap = true := by decide
private def _kU:List Nat:=[
  _x5,_x5,_x5,_x5,_x6,_x6,_x2,_x1,_x1,_x6,_x6,_x1,_x1,_x2,_x1,_x1,_x2,_x2,_x1,_x1,_x2,_x1,_x1,_x2,_x1,_x2,_x1,_x1,_x1,_x1,_x1,_x1,_x1,_x1,_x2,_x2,_x2,_x2,_x1,_x1,_x1,_x1,_x1
]
private def _j2:List (_K × List (List Nat)):=[
  _df _aa _n0 45
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _jp :
    _B _aa 713 _j1 _kU _ap _j2 _ap = true := by decide
private def _kV:List Nat:=[]
private def _j3:List (_K × List (List Nat)):=[
  _df _aa _n0 47
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _jq :
    _B _aa 826 _j2 _kV _ap _j3 _ap = true := by decide
private def _kW:List Nat:=[]
private def _j4:List (_K × List (List Nat)):=[
  _df _aa _n0 54
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _jr :
    _B _aa 846 _j3 _kW _ap _j4 _ap = true := by decide
private def _kX:List Nat:=[]
private def _j5:List (_K × List (List Nat)):=[
  _df _aa _n0 56
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _js :
    _B _aa 857 _j4 _kX _ap _j5 _ap = true := by decide
private def _kY:List Nat:=[]
private def _j6:List (_K × List (List Nat)):=[
  _df _aa ⟨1,3,0,56,[1,2,4,10,20,37],[32,8,48,0,0,0],[4,4,3,4,4,3],[48,40,34,24,18,17,12,9,3,5,6],[53,47,39,30,22,21,14,11,3,5,6],[56,50,25,19,13,7],[63,55,31,23,15,7]⟩ 64,
  _df _aa _n0 59
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _jt :
    _B _aa 947 _j5 _kY _ap _j6 _ap = true := by decide
private def _kZ:List Nat:=[]
private def _j7:List (_K × List (List Nat)):=[
  _df _aa _n0 61
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _ju :
    _B _aa 771 _j6 _kZ _ap _j7 _ap = true := by decide
private def _k0:List Nat:=[]
private def _j8:List (_K × List (List Nat)):=[
  _df _aa _n0 66
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _jv :
    _B _aa 848 _j7 _k0 _ap _j8 _ap = true := by decide
private def _k1:List Nat:=[]
private def _j9:List (_K × List (List Nat)):=[
  _df _aa _n0 74
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _jw :
    _B _aa 907 _j8 _k1 _ap _j9 _ap = true := by decide
private def _k2:List Nat:=[]
private def _ka:List (_K × List (List Nat)):=[
  _df _aa _n0 84
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _jx :
    _B _aa 857 _j9 _k2 _ap _ka _ap = true := by decide
private def _k3:List Nat:=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def _jy :
    _B _aa 361 _ka _k3 _ap [] _ap = true := by decide
private theorem _jz:_ap=[]:=rfl
set_option maxHeartbeats 1600000 in
theorem s0_run : ∃ steps tape, _t _aa steps (_dn _aa) tape [] = some ([], [], []) := by
 have h0:=(FE._n _ _ _ _ _ _ _).mp _jH
 have h1:=FE._J _ _ _ _ _ _ _ _ _ _ _ h0 ((FE._n _ _ _ _ _ _ _).mp _jI)
 have h2:=FE._J _ _ _ _ _ _ _ _ _ _ _ h1 ((FE._n _ _ _ _ _ _ _).mp _jJ)
 have h3:=FE._J _ _ _ _ _ _ _ _ _ _ _ h2 ((FE._n _ _ _ _ _ _ _).mp _jK)
 have h4:=FE._J _ _ _ _ _ _ _ _ _ _ _ h3 ((FE._n _ _ _ _ _ _ _).mp _jL)
 have h5:=FE._J _ _ _ _ _ _ _ _ _ _ _ h4 ((FE._n _ _ _ _ _ _ _).mp _jM)
 have h6:=FE._J _ _ _ _ _ _ _ _ _ _ _ h5 ((FE._n _ _ _ _ _ _ _).mp _jN)
 have h7:=FE._J _ _ _ _ _ _ _ _ _ _ _ h6 ((FE._n _ _ _ _ _ _ _).mp _jO)
 have h8:=FE._J _ _ _ _ _ _ _ _ _ _ _ h7 ((FE._n _ _ _ _ _ _ _).mp _jP)
 have h9:=FE._J _ _ _ _ _ _ _ _ _ _ _ h8 ((FE._n _ _ _ _ _ _ _).mp _jQ)
 have h10:=FE._J _ _ _ _ _ _ _ _ _ _ _ h9 ((FE._n _ _ _ _ _ _ _).mp _jk)
 have h11:=FE._J _ _ _ _ _ _ _ _ _ _ _ h10 ((FE._n _ _ _ _ _ _ _).mp _jl)
 have h12:=FE._J _ _ _ _ _ _ _ _ _ _ _ h11 ((FE._n _ _ _ _ _ _ _).mp _jm)
 have h13:=FE._J _ _ _ _ _ _ _ _ _ _ _ h12 ((FE._n _ _ _ _ _ _ _).mp _jn)
 have h14:=FE._J _ _ _ _ _ _ _ _ _ _ _ h13 ((FE._n _ _ _ _ _ _ _).mp _jo)
 have h15:=FE._J _ _ _ _ _ _ _ _ _ _ _ h14 ((FE._n _ _ _ _ _ _ _).mp _jp)
 have h16:=FE._J _ _ _ _ _ _ _ _ _ _ _ h15 ((FE._n _ _ _ _ _ _ _).mp _jq)
 have h17:=FE._J _ _ _ _ _ _ _ _ _ _ _ h16 ((FE._n _ _ _ _ _ _ _).mp _jr)
 have h18:=FE._J _ _ _ _ _ _ _ _ _ _ _ h17 ((FE._n _ _ _ _ _ _ _).mp _js)
 have h19:=FE._J _ _ _ _ _ _ _ _ _ _ _ h18 ((FE._n _ _ _ _ _ _ _).mp _jt)
 have h20:=FE._J _ _ _ _ _ _ _ _ _ _ _ h19 ((FE._n _ _ _ _ _ _ _).mp _ju)
 have h21:=FE._J _ _ _ _ _ _ _ _ _ _ _ h20 ((FE._n _ _ _ _ _ _ _).mp _jv)
 have h22:=FE._J _ _ _ _ _ _ _ _ _ _ _ h21 ((FE._n _ _ _ _ _ _ _).mp _jw)
 have h23:=FE._J _ _ _ _ _ _ _ _ _ _ _ h22 ((FE._n _ _ _ _ _ _ _).mp _jx)
 have h24:=FE._J _ _ _ _ _ _ _ _ _ _ _ h23 ((FE._n _ _ _ _ _ _ _).mp _jy)
 rw [_jz] at h24
 exact ⟨_,_,h24⟩
end FC
theorem OMA.solution : OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1.H1 := PF.fast_leaf0_sound FC.s0_run
