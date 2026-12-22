import OMAStatements.S_oeis_a225556
namespace OMA.S_oeis_a225556
namespace KBNK.zAn
def field (x i:ℕ):=x >>> (9*i) % 512
theorem zAD (x i:ℕ):field x i=x / 512^i % 512:=by
 unfold field
 rw [Nat.shiftRight_eq_div_pow,pow_mul]
 rfl
theorem zCL (x i:ℕ):
  x % 512^(i+1)=x % 512^i+512^i*field x i:=by
 rw [zAD,pow_succ,← Nat.mod_mul_right_div_self]
 have h:512^i ∣ 512^i*512:=dvd_mul_right _ _
 simpa only [Nat.mod_mod_of_dvd _ h] using (Nat.mod_add_div (x % (512^i*512)) (512^i)).symm
theorem band (x y i:ℕ):field (x &&& y) i=field x i &&& field y i:=by
 unfold field
 rw [Nat.shiftRight_and_distrib,show 512=2^9 from rfl,Nat.and_mod_two_pow]
theorem bor (x y i:ℕ):field (x ||| y) i=field x i ||| field y i:=by
 unfold field
 rw [Nat.shiftRight_or_distrib,show 512=2^9 from rfl,Nat.or_mod_two_pow]
theorem bxor (x y i:ℕ):field (x ^^^ y) i=field x i ^^^ field y i:=by
 unfold field
 rw [Nat.shiftRight_xor_distrib,show 512=2^9 from rfl,Nat.xor_mod_two_pow]
theorem zFQ {z a b i:ℕ} (h:z % 512^(i+1)=a+512^i*b) (l:a<512^i):
  field z i=b:=by
 rw [zAD,← Nat.mod_mul_right_div_self,← pow_succ,h,
  Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt l,zero_add]
theorem zIN {x y:ℕ} (i:ℕ) (h:∀ j< i,field x j+field y j<512):
  x % 512^i+y % 512^i<512^i:=by
 induction i with
 | zero=>simp [Nat.mod_one]
 | succ i ih=>
  rw [zCL,zCL y,add_add_add_comm,← Nat.mul_add,pow_succ]
  have p:=Nat.mul_le_mul_left (512^i) (show field x i+field y i≤511 from
   Nat.le_of_lt_succ (h i (by lia)))
  specialize ih (fun j e=>h j (by lia))
  lia
theorem plus {x y:ℕ} (i:ℕ) (h:∀ j≤ i,field x j+field y j<512):
  field (x+y) i=field x i+field y i:=by
 apply zFQ (a:=x % 512^i+y % 512^i)
 ·rw [Nat.add_mod,Nat.mod_eq_of_lt (zIN (x:=x) (y:=y) (i+1) (fun j e=>h j (by lia))),zCL,zCL y]
  ring
 exact zIN i (fun j e=>h j e.le)
theorem zIM {x y:ℕ} (i:ℕ) (h:∀ j< i,field y j≤ field x j):
  y % 512^i≤ x % 512^i:=by
 induction i with
 | zero=>simp [Nat.mod_one]
 | succ i ih=>
  rw [zCL,zCL x]
  exact Nat.add_le_add (ih fun j e=>h j (by lia))
   (Nat.mul_le_mul_left _ (h i (by lia)))
theorem zA3 {x y:ℕ} (i:ℕ) (h:∀ j≤ i,field y j≤ field x j) (le:y≤ x):
  field (x-y) i=field x i-field y i:=by
 have lo:=zIM (x:=x) (y:=y) i (fun j e=>h j e.le)
 have hi:=zIM (x:=x) (y:=y) (i+1) (fun j e=>h j (by lia))
 refine zFQ (a:=x % 512^i-y % 512^i) ?_ (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ (by positivity)))
 let m:=512^(i+1)
 have div:m*(y/m)≤ x:=le_trans (Nat.mul_div_le y m) le
 have sub:(x-y)%m=x%m-y%m:=by
  conv=>lhs;rw [← Nat.mod_add_div y m,Nat.sub_add_eq,Nat.sub_mul_mod (by
   have:=Nat.mod_add_div y m;lia)]
  exact (Nat.mod_sub_of_le hi).symm
 rw [sub,zCL,zCL y,Nat.mul_sub]
 have:=Nat.mul_le_mul_left (512^i) (h i le_rfl)
 lia
theorem zIG {x c:ℕ} (i:ℕ) (h:∀ j< i,field x j*c<512):
  x % 512^i*c<512^i:=by
 induction i with
 | zero=>simp [Nat.mod_one]
 | succ i ih=>
  rw [zCL,Nat.add_mul,mul_assoc,pow_succ]
  have p:=Nat.mul_le_mul_left (512^i) (show field x i*c≤511 from
   Nat.le_of_lt_succ (h i (by lia)))
  specialize ih (fun j e=>h j (by lia))
  lia
theorem zJA {x c:ℕ} (i:ℕ) (h:∀ j≤ i,field x j*c<512):
  field (x*c) i=field x i*c:=by
 apply zFQ (a:=x % 512^i*c)
 ·rw [← Nat.mod_mul_mod,Nat.mod_eq_of_lt (zIG (x:=x) (c:=c) (i+1) (fun j e=>h j (by lia))),zCL]
  ring
 exact zIG i (fun j e=>h j e.le)
def fill (n v:ℕ):ℕ:=((1<<<(9*n))- 1) / 511*v
theorem zGI (n v:ℕ):fill (n+1) v=fill n v+512^n*v:=by
 simp only [fill,Nat.shiftLeft_eq,one_mul,pow_mul,show (2:ℕ)^9=512 by rfl,pow_succ]
 have g:0<(512:ℕ)^n:=by positivity
 have e:512^n*512-1=512^n-1+511*512^n:=by lia
 rw [e,Nat.add_mul_div_left _ _ (by decide),add_mul]
theorem zGH {v:ℕ} (n:ℕ) (hv:v<512):fill n v<512^n:=by
 induction n with
 | zero=>simp [fill]
 | succ n ih=>
  rw [zGI,pow_succ]
  have:=Nat.mul_le_mul_left (512^n) (show v≤511 by lia)
  lia
theorem zCN {n v i:ℕ} (hi:i< n) (hv:v<512):
  field (fill n v) i=v:=by
 induction n with
 | zero=>lia
 | succ n ih=>
  by_cases e:i=n
  ·subst i
   apply zFQ _ (zGH n hv)
   rw [Nat.mod_eq_of_lt (zGH _ hv),zGI]
  ·have le:512^(i+1) ∣ 512^n*v:=dvd_mul_of_dvd_left (pow_dvd_pow _ (by lia)) _
   rw [zGI,zAD,← Nat.mod_mul_right_div_self,← pow_succ,Nat.add_mod,
    Nat.mod_eq_zero_of_dvd le,add_zero,Nat.mod_mod,pow_succ,Nat.mod_mul_right_div_self]
   rw [← zAD,ih (by lia)]
def byte (x i:ℕ):=x >>> (9*i) % 256
theorem low (x i:ℕ):field x i % 256=byte x i:=
 Nat.mod_mod_of_dvd _ (by decide:256 ∣ 512)
theorem zCg (x i:ℕ):byte x i<256:=Nat.mod_lt _ (by decide)
def zDA (n x:ℕ):=x &&& fill n 255
theorem zDf {n i:ℕ} (hi:i< n) (x:ℕ):
  field (zDA n x) i=byte x i:=by
 rw [zDA,band,zCN hi (by decide)]
 exact (Nat.and_two_pow_sub_one_eq_mod _ 8).trans (low x i)
def zFv (n x:ℕ):=zDA n x+fill n 256
theorem zIo {n i:ℕ} (hi:i< n) (x:ℕ):
  field (zFv n x) i=byte x i+256:=by
 unfold zFv
 rw [plus,zDf hi,zCN hi (by decide)]
 intro j e
 have g:=lt_of_le_of_lt e hi
 rw [zDf g,zCN g (by decide)]
 have:=zCg x j
 lia
theorem zLh (n x y:ℕ):zDA n y≤ zFv n x:=by
 apply le_trans (Nat.and_le_right (m:=fill n 255))
 exact le_trans (Nat.mul_le_mul_left _ (by decide:255≤256)) (Nat.le_add_left _ _)
def diff (n x y:ℕ):=zFv n x-zDA n y
theorem zFp {n i:ℕ} (hi:i< n) (x y:ℕ):
  field (diff n x y) i=byte x i+256-byte y i:=by
 rw [diff,zA3 _ _ (zLh n x y),zIo hi,zDf hi]
 intro j e
 have g:=lt_of_le_of_lt e hi
 rw [zIo g,zDf g]
 have:=zCg y j
 lia
def flag (n x y:ℕ):=((diff n x y) >>> 8) &&& fill n 1
theorem zIi {n i:ℕ} (hi:i< n) (x y:ℕ):
  field (flag n x y) i=if byte y i≤ byte x i then 1 else 0:=by
 rw [flag,band,zCN hi (by decide)]
 have h:∀ w,field (w >>> 8) i &&& 1=field w i / 256:=by
  intro w
  rw [show 1=(2:ℕ)^1-1 by decide,Nat.and_two_pow_sub_one_eq_mod,
   field,field,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
   Nat.mod_mod_of_dvd _ (by decide:2^1 ∣ 512),Nat.div_div_eq_div_mul,
   mul_comm,show 512=(256:ℕ)*2 from rfl,Nat.mod_mul_right_div_self,Nat.div_div_eq_div_mul]
  rfl
 rw [h,zFp hi]
 have:=zCg x i
 have:=zCg y i
 split <;> lia
def zBW (n x y:ℕ):=flag n x y*255
theorem zGs {n i:ℕ} (hi:i< n) (x y:ℕ):
  field (zBW n x y) i=if byte y i≤ byte x i then 255 else 0:=by
 rw [zBW,zJA,zIi hi]
 ·split <;> decide
 intro j h
 rw [zIi (lt_of_le_of_lt h hi)]
 split <;> decide
def mux (n mask x y:ℕ):=
 (mask &&& x) ||| ((mask ^^^ fill n 255) &&& y)
def zAl (n x y:ℕ):=mux n (zBW n x y) x y
def zAY (n x y:ℕ):=mux n (zBW n x y) y x
theorem zII {n i m:ℕ} {c:Prop} [Decidable c] (hi:i< n)
  (h:field m i=if c then 255 else 0) (x y:ℕ):
  field (mux n m x y) i=if c then byte x i else byte y i:=by
 have trim (w:ℕ):255 &&& field w i=byte w i:=by
  rw [Nat.and_comm]
  exact (Nat.and_two_pow_sub_one_eq_mod _ 8).trans (low w i)
 rw [mux,bor,band,band,bxor,zCN hi (by decide),h]
 split <;> simp [trim]
theorem zLv {n i:ℕ} (hi:i< n) (x y:ℕ):
  field (zAl n x y) i=max (byte x i) (byte y i):=by
 rw [zAl,zII hi (zGs hi x y)]
 split <;> lia
theorem zNx {n i:ℕ} (hi:i< n) (x y:ℕ):
  field (zAY n x y) i=min (byte x i) (byte y i):=by
 rw [zAY,zII hi (zGs hi x y)]
 split <;> lia
theorem zC6 {x i v:ℕ} (e:field x i=v) (hv:v<256):byte x i=v:=by
 rw [← low,e,Nat.mod_eq_of_lt hv]
theorem zAC {n i:ℕ} (hi:i< n) (x y:ℕ):
  byte (zAl n x y) i=max (byte x i) (byte y i):=by
 exact zC6 (zLv hi x y) (max_lt (zCg ..) (zCg ..))
theorem zBL {n i:ℕ} (hi:i< n) (x y:ℕ):
  byte (zAY n x y) i=min (byte x i) (byte y i):=by
 exact zC6 (zNx hi x y) (lt_of_le_of_lt (min_le_left ..) (zCg ..))
def zBu (n x y:ℕ):=zDA n x+zDA n y
theorem zCJ {n i:ℕ} (hi:i< n) (x y:ℕ):
  field (zBu n x y) i=byte x i+byte y i:=by
 rw [zBu,plus,zDf hi,zDf hi]
 intro j e
 have g:=lt_of_le_of_lt e hi
 rw [zDf g,zDf g]
 have:=zCg x j
 have:=zCg y j
 lia
theorem zAi {n v i:ℕ} (hi:i< n) (hv:v<256):
  byte (fill n v) i=v:=zC6 (zCN hi (by lia)) hv
theorem zCu (x i j:ℕ):byte (x >>> (9*j)) i=byte x (i+j):=by
 rw [byte,byte,← Nat.shiftRight_add,add_comm i j,mul_add]
theorem zCS {i j:ℕ} (x:ℕ) (h:j≤ i):
  byte (x<<<(9*j)) i=byte x (i-j):=by
 rw [byte,byte,show 9*i=9*j+9*(i-j) by lia,Nat.shiftRight_add,
  Nat.shiftLeft_shiftRight]
theorem zGX {i j:ℕ} (x:ℕ) (h:i< j):byte (x<<<(9*j)) i=0:=by
 rw [byte,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,
  show 9*j=(9*(j-i-1)+1)+8+9*i by lia,pow_add,pow_add]
 rw [← mul_assoc,← mul_assoc,Nat.mul_div_cancel _ (by positivity)]
 rw [show 256=2^8 from rfl,Nat.mul_mod_left]
theorem zAF (x y i:ℕ):byte (x ||| y) i=byte x i ||| byte y i:=by
 unfold byte
 rw [Nat.shiftRight_or_distrib,show 256=2^8 from rfl,Nat.or_mod_two_pow]
theorem zAo (x y i:ℕ):byte (x &&& y) i=byte x i &&& byte y i:=by
 unfold byte
 rw [Nat.shiftRight_and_distrib,show 256=2^8 from rfl,Nat.and_mod_two_pow]
theorem zBB (x y i:ℕ):byte (x ^^^ y) i=byte x i ^^^ byte y i:=by
 unfold byte
 rw [Nat.shiftRight_xor_distrib,show 256=2^8 from rfl,Nat.xor_mod_two_pow]
theorem zDK {n i m:ℕ} {c:Prop} [Decidable c] (hi:i< n)
  (h:byte m i=if c then 255 else 0) (x y:ℕ):
  byte (mux n m x y) i=if c then byte x i else byte y i:=by
 have trim (w:ℕ):255 &&& byte w i=byte w i:=by
  rw [Nat.and_comm,show 255=2^8-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt (zCg w i)
 rw [mux,zAF,zAo,zAo,zBB,zAi hi (by decide),h]
 split <;> simp [trim]
def test (n x y:ℕ):=zBW n x y &&& zBW n y x
theorem zDE {n i:ℕ} (hi:i< n) (x y:ℕ):
  byte (zBW n x y) i=if byte y i≤ byte x i then 255 else 0:=
 zC6 (zGs hi x y) (by split <;> decide)
theorem zOz {n i:ℕ} (hi:i< n) (x y:ℕ):
  byte (test n x y) i=if byte x i=byte y i then 255 else 0:=by
 rw [test,zAo,zDE hi,zDE hi]
 split_ifs <;> first | lia | decide
end KBNK.zAn
namespace KBNK.zAn
def tile (w n x:ℕ):=((1<<<(9*w*n))-1) / ((1<<<(9*w))-1)*x
theorem zEP {w:ℕ} (hw:0< w) (n x:ℕ):
  tile w (n+1) x=x+(512^w)*tile w n x:=by
 simp only [tile,Nat.shiftLeft_eq,one_mul,pow_mul,show 2^9=(512:ℕ) by rfl]
 let b:=512^w
 have hb:1< b:=Nat.one_lt_pow hw.ne' (by decide)
 have eq (m:ℕ):(b-1)*((b^m-1)/(b-1))=b^m-1:=
  Nat.mul_div_cancel' (by simpa using Nat.sub_dvd_pow_sub_pow b 1 m)
 have q:(b^(n+1)-1)/(b-1)=1+b*((b^n-1)/(b-1)):=by
  apply Nat.eq_of_mul_eq_mul_left (show 0< b-1 by lia)
  rw [eq,Nat.mul_add,mul_one,mul_left_comm,eq,pow_succ,mul_comm (b^n),
   Nat.mul_sub,mul_one]
  have g:=Nat.mul_le_mul_left b (Nat.one_le_pow n b (by lia))
  lia
 rw [q,add_mul,one_mul,mul_assoc]
theorem zEO {w n i x:ℕ} (hw:0< w) (hx:x<512^w) (hi:i< w*n):
  byte (tile w n x) i=byte x (i%w):=by
 induction n generalizing i with
 | zero=>lia
 | succ n ih=>
  rw [zEP hw]
  by_cases e:i< w
  ·rw [Nat.mod_eq_of_lt e,← low,← low,zAD,zAD,
    ← Nat.mod_mul_right_div_self,← pow_succ,← Nat.mod_mul_right_div_self x,
    ← pow_succ,Nat.add_mod,Nat.mod_eq_zero_of_dvd
     (dvd_mul_of_dvd_left (pow_dvd_pow _ e) _),add_zero,Nat.mod_mod]
  ·have h:i=w+(i-w):=by lia
   have eq:(x+512^w*tile w n x) / 512^i=tile w n x / 512^(i-w):=by
    rw [h,pow_add,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by positivity),
     Nat.div_eq_of_lt hx,zero_add,Nat.add_sub_cancel_left]
   rw [← low,zAD,eq,← zAD,low,ih (by rw [Nat.mul_succ] at hi;lia),
    Nat.mod_eq_sub_mod (show i ≥ w by lia)]
theorem zJz {w:ℕ} (hw:0< w) (m n x:ℕ):
  tile w (m+n) x=tile w m x+(tile w n x<<<(9*w*m)):=by
 rw [Nat.shiftLeft_eq,pow_mul,pow_mul,show 2^9=(512:ℕ) by rfl]
 induction m with
 | zero=>simp [show tile w 0 x=0 by simp [tile]]
 | succ m ih=>
  rw [Nat.succ_add,zEP hw,zEP hw m,ih,pow_succ]
  ring
def zEF (w x:ℕ):ℕ→ ℕ→ ℕ
 | 0,n=>tile w n x
 | r+1,n=>
  if n=0 then 0 else if n=1 then x else
  let k:=n/2
  let a:=zEF w x r k
  let b:=a+(a<<<(9*w*k))
  if n%2=0 then b else x+(b<<<(9*w))
theorem zI5 {w:ℕ} (hw:0< w) (x r n:ℕ):
  zEF w x r n=tile w n x:=by
 induction r generalizing n with
 | zero=>rfl
 | succ r ih=>
  rw [zEF]
  split
  ·subst n;simp [tile]
  split
  ·subst n;rw [zEP hw];simp [tile]
  dsimp only
  rw [ih,← zJz hw]
  split
  ·congr 1;lia
  ·have a:n=1+(n/2+n/2):=by lia
   conv_rhs=>rw [a,zJz hw]
   rw [Nat.mul_one,zEP hw];simp [tile]
structure Axis where
 stride:ℕ
 size:ℕ
 blocks:ℕ
 deriving Repr
namespace Axis
def count (a:Axis):=a.stride*a.size*a.blocks
def zAt (a:Axis) (i:ℕ):=(i / a.stride) % a.size
def mask (a:Axis) (j:ℕ):ℕ:=
 zEF (a.stride*a.size) (fill a.stride 255<<<(9*(a.stride*j))) 20 a.blocks
theorem zCj {a:Axis} {i j:ℕ} (hi:i< a.count) (hj:j< a.size):
  byte (a.mask j) i=if a.zAt i=j then 255 else 0:=by
 unfold count at hi
 have hw:0< a.stride*a.size:=Nat.pos_of_mul_pos_right (by lia:0< a.stride*a.size*a.blocks)
 have hs:0< a.stride:=Nat.pos_of_mul_pos_right hw
 have f:=zGH a.stride (by decide:255<512)
 have e:=Nat.mul_le_mul_left a.stride hj
 rw [Nat.mul_succ] at e
 have t:fill a.stride 255<<<(9*(a.stride*j))<512^(a.stride*a.size):=by
  rw [Nat.shiftLeft_eq,pow_mul,show 2^9=(512:ℕ) by rfl]
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right f (by positivity:0<(512:ℕ)^(a.stride*j)))
  rw [← pow_add,add_comm]
  exact Nat.pow_le_pow_right (by decide) e
 rw [mask,zI5 hw,zEO hw t hi,zAt,← Nat.mod_mul_right_div_self]
 generalize i % (a.stride*a.size)=p
 by_cases l:p< a.stride*j
 ·rw [zGX _ l,if_neg (ne_of_lt ((Nat.div_lt_iff_lt_mul hs).mpr (by rwa [mul_comm])))]
 rw [zCS _ (le_of_not_gt l)]
 by_cases u:p< a.stride*(j+1)
 ·have eq:p/a.stride=j:=by
   apply Nat.div_eq_of_lt_le <;> rw [mul_comm] <;> lia
  rw [if_pos eq,zAi (by rw [Nat.mul_succ] at u;lia) (by decide)]
 have q:j+1≤ p/a.stride:=(Nat.le_div_iff_mul_le hs).mpr (by rw [mul_comm];lia)
 rw [if_neg (by lia),byte,Nat.shiftRight_eq_div_pow,pow_mul,show (2:ℕ)^9=512 from rfl]
 have d:a.stride≤ p-a.stride*j:=by rw [Nat.mul_succ] at u;lia
 rw [Nat.div_eq_of_lt (lt_of_lt_of_le f (Nat.pow_le_pow_right (by decide) d))]
def bump (a:Axis) (zC4:Bool) (x:ℕ):=
 let n:=a.count
 let lo:=a.mask 0
 let hi:=a.mask (a.size-1)
 let shifted:=if zC4 then x >>> (9*a.stride) else x<<<(9*a.stride)
 let endMask:=if zC4 then hi else lo
 zAl n (shifted &&& (fill n 255 ^^^ endMask)) (x &&& (lo ||| hi))
def walk (a:Axis) (step:ℤ) (x:ℕ):=
 match step with
 | 0=>x
 | 1=>a.bump true x
 | -1=>a.bump false x
 | 2=>a.bump true (a.bump true x)
 | -2=>a.bump false (a.bump false x)
 | _=>0
theorem zA7 (x i:ℕ):byte x i &&& 255=byte x i:=
 (Nat.and_two_pow_sub_one_eq_mod _ 8).trans (Nat.mod_eq_of_lt (zCg ..))
theorem zHX {a:Axis} {i:ℕ} (hi:i< a.count)
  (e:a.zAt i=0∨a.zAt i=a.size-1) (v:Bool) (x:ℕ):
  byte x i≤ byte (a.bump v x) i:=by
 have hs:0< a.size:=by unfold count at hi;by_contra! q;rw [show a.size=0 by lia] at hi;lia
 rw [bump,zAC hi]
 apply le_max_of_le_right
 rw [zAo,zAF,zCj hi hs,zCj hi (by lia)]
 split_ifs <;> first | contradiction | tauto | simp [zA7]
theorem zKd {a:Axis} {i:ℕ} (hi:i< a.count) (h:a.zAt i< a.size-1) (x:ℕ):
  byte x (i+a.stride)≤ byte (a.bump true x) i:=by
 simp only [bump,if_true]
 rw [zAC hi]
 apply le_max_of_le_left
 rw [zAo,zBB,zCj hi (by lia),if_neg h.ne,zAi hi (by decide),Nat.xor_zero,
  zA7,zCu]
theorem zKc {a:Axis} {i:ℕ} (hi:i< a.count) (h:0< a.zAt i) (x:ℕ):
  byte x (i-a.stride)≤ byte (a.bump false x) i:=by
 have u:a.stride≤ i:=by
  by_contra! e
  simp [zAt,Nat.div_eq_of_lt e] at h
 have hs:0< a.size:=by unfold count at hi;by_contra! q;rw [show a.size=0 by lia] at hi;lia
 simp only [bump,Bool.false_eq_true,if_false]
 rw [zAC hi]
 apply le_max_of_le_left
 rw [zAo,zBB,zCj hi hs,if_neg h.ne',zAi hi (by decide),Nat.xor_zero,
  zA7,zCS _ u]
def grow (a:Axis) (x:ℕ):=zAl a.count x (zAl a.count (a.bump true x) (a.bump false x))
def zBd (a:Axis) (x:ℕ):=(a.grow^[a.size-1]) x
end Axis
end KBNK.zAn
namespace KBNK
variable {n:ℕ}
def zBq (p:Position n):=p.bishop=none∨p.knight=none
def zBp (x y:Square n):=
 1< distance x.1 y.1∨1< distance x.2 y.2
theorem zDS {p:Position n} (h:p.legal):zBp p.whiteKing p.blackKing:=by
 unfold zBp
 by_contra! hnear
 exact h.2.1 ⟨h.1,hnear⟩
def zAk (q : Position n) (z : Square n) : Position n :=
  {q with blackKing := z,
          bishop := if q.bishop = some z then none else q.bishop,
          knight := if q.knight = some z then none else q.knight}
theorem zA5 {q:Position n} (hq:q.legal) {z:Square n}
  (move:kingStep q.blackKing z) (far:zBp q.whiteKing z)
  (safe:¬ (zAk q z).blackInCheck):blackMove q (zAk q z):=by
 refine ⟨⟨?_,?_,?_,?_⟩,rfl,move,rfl,rfl,safe⟩
 ·change q.whiteKing≠z
  rintro rfl
  simp [zBp,distance] at far
 ·change ¬ kingStep q.whiteKing z
  unfold zBp at far
  unfold kingStep
  lia
 ·intro b hb
  simp only [zAk] at hb ⊢
  split at hb
  ·contradiction
  have hl:=hq.2.2.1 b hb
  refine ⟨hl.1,by rintro rfl;contradiction,?_⟩
  split
  ·simp
  exact hl.2.2
 ·intro b hb
  simp only [zAk] at hb ⊢
  split at hb
  ·contradiction
  exact ⟨(hq.2.2.2 b hb).1,by rintro rfl;contradiction⟩
theorem zBU {α:Type} [DecidableEq α] {x y:α} {a:Option α}
  (h:(if a=some x then none else a)=some y):a=some y:=by
 split at h <;> simp_all
theorem zIL {n:ℕ} (h:2≤ n) (x:Fin n):
  ∃ y:Fin n,distance x y=1:=by
 unfold distance
 by_cases a:x.val=0
 ·exact ⟨⟨1,by lia⟩,by simp [a]⟩
 exact ⟨⟨x.val-1,by lia⟩,by simp only;lia⟩
theorem zJZ {p k:Square n} (hn:2≤ n) (h:zBp k p):
  ∃ z,kingStep p z∧zBp k z∧
   ((p.1=z.1∧distance p.2 z.2=1)∨(p.2=z.2∧distance p.1 z.1=1)):=by
 rcases h with a|a
 ·obtain ⟨y,b⟩:=zIL hn p.2
  refine ⟨(p.1,y),⟨?_,by simp [distance],b.le⟩,Or.inl a,Or.inl ⟨rfl,b⟩⟩
  intro e
  rw [← (show p.2=y from congrArg Prod.snd e)] at b
  simp [distance] at b
 ·obtain ⟨x,b⟩:=zIL hn p.1
  refine ⟨(x,p.2),⟨?_,b.le,by simp [distance]⟩,Or.inr a,Or.inr ⟨rfl,b⟩⟩
  intro e
  rw [← (show p.1=x from congrArg Prod.fst e)] at b
  simp [distance] at b
theorem zFf {a b c:ℕ} (h:distance a b=1):
  distance c a+1=distance c b∨distance c b+1=distance c a:=by
 unfold distance at*
 lia
theorem zLT (hn:2≤ n) {q:Position n} (l:q.legal) (s:zBq q):
  ¬ checkmate q:=by
 rintro ⟨chk,zDa⟩
 obtain ⟨z,m,f,a⟩:=zJZ hn (zDS l)
 refine zDa ⟨_,zA5 l m f ?_⟩
 rintro (⟨b,hb,_,eq,_⟩|⟨k,hk,att⟩)
 ·have hb':=zBU hb
  have e:=s.resolve_left (by rw [hb'];simp)
  rcases chk with ⟨c,hc,_,eq',_⟩|⟨c,hc,_⟩
  ·obtain rfl:=Option.some.inj (hb'.symm.trans hc)
   change distance b.1 z.1=distance b.2 z.2 at eq
   rcases a with ⟨a,h⟩|⟨a,h⟩
   ·rw [← a] at eq
    have:=zFf (c:=b.2) h
    lia
   ·rw [← a] at eq
    have:=zFf (c:=b.1) h
    lia
  ·simp [e] at hc
 ·have hk':=zBU hk
  have e:=s.resolve_right (by rw [hk'];simp)
  rcases chk with ⟨c,hc,_⟩|⟨c,hc,att'⟩
  ·simp [e] at hc
  obtain rfl:=Option.some.inj (hk'.symm.trans hc)
  change knightStep k z at att
  unfold knightStep at att att'
  rcases a with ⟨a,h⟩|⟨a,h⟩
  ·rw [← a] at att
   have:=zFf (c:=k.2) h
   lia
  ·rw [← a] at att
   have:=zFf (c:=k.1) h
   lia
theorem zLH (hn:2≤ n) {m} {p:Position n} (w:matesWithin m p):
  ¬ zBq p:=by
 induction m generalizing p with
 | zero=>simp [matesWithin] at w
 | succ m ih=>
  intro s
  obtain ⟨q,l,h⟩:=w
  have sq:zBq q:=by
   rcases l.2.2 with ⟨_,b,k⟩|⟨_,k,b,_,e,_⟩|⟨_,b,k,_,e,_⟩
   ·simpa only [zBq,b,k] using s
   ·exact Or.inr (k.trans (s.resolve_left (by simp [e])))
   ·exact Or.inl (b.trans (s.resolve_right (by simp [e])))
  rcases h with h|⟨⟨r,hr⟩,h⟩
  ·exact zLT hn l.1 sq h
  apply ih (h r hr)
  rcases sq with b|k
  ·exact Or.inl (by simp [hr.2.2.2.1,b])
  ·exact Or.inr (by simp [hr.2.2.2.2.1,k])
theorem zCB (hn:2≤ n) {m} {p:Position n} (w:matesWithin (m+1) p)
  {P:Prop} (step:∀ q,whiteMove p q→
   (∀ r,blackMove q r→ ¬ zBq r∧matesWithin m r)→
   ((∃ r,blackMove q r)∨q.blackInCheck)→ P):P:=by
 obtain ⟨q,l,h⟩:=w
 apply step q l
 ·intro r b
  have w':=(h.resolve_left (fun h'=>h'.2 ⟨r,b⟩)).2 r b
  exact ⟨zLH hn w',w'⟩
 exact h.elim (fun c=>Or.inr c.1) (fun e=>Or.inl e.1)
end KBNK
namespace KBNK
def clip (r x:ℤ):=max (-r) (min r x)
theorem zEs {r x y:ℤ} (a:-r< y) (b:y< r):
  clip r x=y↔x=y:=by unfold clip;lia
def tail (r x zAv y:ℤ):=
 if x=r then min r (x+zAv)≤ y
 else if x=-r then y≤ max (-r) (x+zAv)
 else y=clip r (x+zAv)
theorem zFR (r x i:ℤ) (hr:0< r):
  tail r (clip r x) i (clip r (x+i)):=by
 unfold tail clip
 split_ifs <;> lia
def zBz (x y z:ℤ):=x< y∧y< z∨z< y∧y< x
theorem zOi {r x y z:ℤ} (hr:0≤ r)
  (h:zBz (clip r x) y (clip r z)):zBz x y z:=by
 unfold zBz clip at*
 lia
variable {n:ℕ}
def plus (o b:Square n):ℤ:=
 (b.1.val:ℤ)- o.1.val+b.2.val-o.2.val
def zA3 (o b:Square n):ℤ:=
 (b.1.val:ℤ)- o.1.val-b.2.val+o.2.val
theorem unit {o z:Square n} (h:kingStep o z):
  -2≤ plus o z∧plus o z≤2∧-2≤ zA3 o z∧zA3 o z≤2:=by
 unfold kingStep distance at h
 unfold plus zA3
 lia
theorem zEp {o b z:Square n}
  (h:distance b.1 z.1=distance b.2 z.2):
  plus o b=plus o z∨zA3 o b=zA3 o z:=by
 unfold distance at h
 unfold plus zA3
 lia
theorem zLs {o k z:Square n} (h:knightStep k z):
  (|plus o k-plus o z|=1∧ |zA3 o k-zA3 o z|=3)∨
  (|plus o k-plus o z|=3∧ |zA3 o k-zA3 o z|=1):=by
 unfold knightStep distance at h
 unfold plus zA3
 simp only [abs_eq_max_neg]
 lia
def jump (u v i j:ℤ):=
 (|u-i|=1∧ |v-j|=3)∨(|u-i|=3∧ |v-j|=1)
theorem zKz {o k z:Square n} {r s:ℤ} (hr:6≤ r) (hs:6≤ s)
  (m:kingStep o z) (h:knightStep k z):
  jump (clip r (plus o k)) (clip s (zA3 o k)) (plus o z) (zA3 o z):=by
 have u:=unit m
 have a:=zLs (o:=o) h
 have zAW:=a
 simp only [abs_eq_max_neg] at zAW
 have b:clip r (plus o k)=plus o k:=(zEs (by lia) (by lia)).mpr rfl
 have c:clip s (zA3 o k)=zA3 o k:=(zEs (by lia) (by lia)).mpr rfl
 rw [b,c]
 exact a
def zGo (o b k z:Square n) (r:ℤ):=
 (clip r (plus o b)=plus o k∧clip r (plus o z)=plus o k∧
  -r< plus o k∧plus o k< r∧
  zBz (clip r (zA3 o b)) (zA3 o k) (clip r (zA3 o z)))∨
 (clip r (zA3 o b)=zA3 o k∧clip r (zA3 o z)=zA3 o k∧
  -r< zA3 o k∧zA3 o k< r∧
  zBz (clip r (plus o b)) (plus o k) (clip r (plus o z)))
theorem ray {o b k z:Square n} {r:ℤ} {occupied:Square n→ Prop}
  (a:zGo o b k z r) (hk:occupied k):¬ bishopStep b z occupied:=by
 rintro ⟨_,_,clear⟩
 apply absurd hk
 apply clear k
 all_goals
  rcases a with ⟨e,f,l,u,s⟩|⟨e,f,l,u,s⟩ <;>
   rw [zEs l u] at e f <;>
   have t:=zOi (by omega) s <;>
   unfold zBz at t <;>
   simp only [plus,zA3,between,distance] at e f t ⊢ <;> omega
theorem zOx {q:Position n} {z:Square n} {r s:ℤ}
  (hr:6≤ r) (hs:6≤ s) (legal:q.legal) (m:kingStep q.blackKing z)
  (far:zBp q.whiteKing z)
  (knight:∀ k,q.knight=some k→
   ¬ jump (clip r (plus q.blackKing k)) (clip s (zA3 q.blackKing k))
    (plus q.blackKing z) (zA3 q.blackKing z))
  (bishop:∀ b,q.bishop=some b→ b≠z→
   (clip 6 (plus q.blackKing b)=plus q.blackKing z∨
    clip 6 (zA3 q.blackKing b)=zA3 q.blackKing z)→
   ∃ k,(k=q.whiteKing∨q.knight=some k)∧zGo q.blackKing b k z 6):
  blackMove q (zAk q z):=by
 apply zA5 legal m far
 rintro (⟨b,hb,att⟩|⟨k,hk,att⟩)
 ·have bq:=zBU hb
  have ne:b≠z:=by
   rintro rfl
   simp [zAk,bq] at hb
  have u:=unit m
  have a:=zEp (o:=q.blackKing) (z:=z) att.2.1
  obtain ⟨k,occ,obs⟩:=bishop b bq ne
   (a.imp ((zEs (by lia) (by lia)).mpr) ((zEs (by lia) (by lia)).mpr))
  refine ray obs ?_ att
  rcases occ with e|e
  ·exact Or.inl e
  right
  have:k≠z:=by
   rintro rfl
   unfold zGo zBz clip at obs
   lia
  simp [zAk,e,this]
 ·exact knight k (zBU hk) (zKz hr hs m att)
end KBNK
namespace KBNK.zAn.Axis
structure zAI (a:Axis) (r:ℤ) (f:ℤ→ ℕ):Prop where
 radius:1≤ r
 len:a.size=(2*r+1).toNat
 addr:∀ x,-r≤ x→ x≤ r→ f x< a.count∧a.zAt (f x)=(x+r).toNat
 stride:∀ x,-r≤ x→ x< r→ f (x+1)=f x+a.stride
variable {a:Axis} {r:ℤ} {f:ℤ→ ℕ}
theorem zAI.fwd (s:zAI a r f) (x:ℤ) (v:ℕ):
  byte v (f (clip r (x+1)))≤ byte (a.bump true v) (f (clip r x)):=by
 have h:=s.radius
 have e:=s.len
 obtain ⟨hi,u⟩:=s.addr (clip r x) (by unfold clip;lia) (by unfold clip;lia)
 by_cases b:x< -r∨r≤ x
 ·rw [show clip r (x+1)=clip r x by unfold clip;lia]
  exact zHX hi (by rw [u];unfold clip;lia) true v
 rw [show clip r (x+1)=clip r x+1 by unfold clip;lia,
  s.stride _ (by unfold clip;lia) (by unfold clip;lia)]
 exact zKd hi (by rw [u];unfold clip;lia) v
theorem zAI.back (s:zAI a r f) (x:ℤ) (v:ℕ):
  byte v (f (clip r (x-1)))≤ byte (a.bump false v) (f (clip r x)):=by
 have h:=s.radius
 have e:=s.len
 obtain ⟨hi,u⟩:=s.addr (clip r x) (by unfold clip;lia) (by unfold clip;lia)
 by_cases b:x≤ -r∨r< x
 ·rw [show clip r (x-1)=clip r x by unfold clip;lia]
  exact zHX hi (by rw [u];unfold clip;lia) false v
 have q:=s.stride (clip r (x-1)) (by unfold clip;lia) (by unfold clip;lia)
 rw [show clip r (x-1)+1=clip r x by unfold clip;lia] at q
 have d:f (clip r (x-1))=f (clip r x)- a.stride:=by lia
 rw [d]
 exact zKc hi (by rw [u];unfold clip;lia) v
theorem zAI.zBF (s:zAI a r f) (x d:ℤ) (v:ℕ) (hd:-2≤ d∧d≤2):
  byte v (f (clip r (x+d)))≤ byte (a.walk d v) (f (clip r x)):=by
 have e:d=0∨d=1∨d=-1∨d=2∨d=-2:=by lia
 rcases e with rfl|rfl|rfl|rfl|rfl
 ·simp [walk]
 ·exact s.fwd x v
 ·rw [← sub_eq_add_neg];exact s.back x v
 ·rw [show x+2=x+1+1 by lia]
  exact (s.fwd (x+1) v).trans (s.fwd x _)
 ·rw [show x+-2=x-1-1 by lia]
  exact (s.back (x-1) v).trans (s.back x _)
theorem zAI.zLg (s:zAI a r f) (x y:ℤ) (v:ℕ)
  (e:y=x∨y=x+1∨y=x-1):
  byte v (f (clip r y))≤ byte (a.grow v) (f (clip r x)):=by
 have h:=s.radius
 have hi:=(s.addr (clip r x) (by unfold clip;lia) (by unfold clip;lia)).1
 rw [grow,zAC hi,zAC hi]
 rcases e with rfl|rfl|rfl
 ·exact le_max_left _ _
 ·exact le_max_of_le_right (le_max_of_le_left (s.fwd x v))
 ·exact le_max_of_le_right (le_max_of_le_right (s.back x v))
theorem zAI.zGP (s:zAI a r f) (x y:ℤ) (v zB4:ℕ)
  (e: |x-y|≤ zB4):
  byte v (f (clip r y))≤ byte ((a.grow^[zB4]) v) (f (clip r x)):=by
 induction zB4 generalizing x with
 | zero=>
  rw [abs_eq_max_neg] at e
  rw [show x=y from by lia]
  exact le_rfl
 | succ n ih=>
  let z:=if x< y then x+1 else if y< x then x-1 else x
  have d: |z-y|≤ n:=by rw [abs_eq_max_neg] at e ⊢;unfold z;split_ifs <;> lia
  rw [Function.iterate_succ_apply']
  exact (ih z d).trans (s.zLg x z _ (by unfold z;split_ifs <;> lia))
theorem zAI.zDl (s:zAI a r f) (x y:ℤ) (v:ℕ):
  byte v (f (clip r y))≤ byte (a.zBd v) (f (clip r x)):=by
 have h:=s.radius
 have e:=s.len
 have same (z:ℤ):clip r (clip r z)=clip r z:=by unfold clip;lia
 have g:=s.zGP (clip r x) (clip r y) v (a.size-1) (by rw [abs_eq_max_neg];unfold clip;lia)
 rw [same,same] at g
 exact g
end KBNK.zAn.Axis
namespace KBNK.zAb
open zAn
abbrev n:=166617
def U:Axis:=⟨1,9,18513⟩
def V:Axis:=⟨9,9,2057⟩
def X:Axis:=⟨81,11,187⟩
def Y:Axis:=⟨891,11,17⟩
def D:Axis:=⟨9801,17,1⟩
abbrev P:=ℤ×ℤ
def moves:List P:=[(-1,-1),(-1,0),(-1,1),(0,-1),(0,1),(1,-1),(1,0),(1,1)]
def zA2:List P:=[(-2,-1),(-2,1),(-1,-2),(-1,2),(1,-2),(1,2),(2,-1),(2,1)]
def zB0 (l:List P) (v:P→ ℕ):ℕ:=
 l.foldr (fun d a=>v d ||| a) 0
def atN (i j:ℤ):=X.mask (i+5).toNat &&& Y.mask (j+5).toNat
def atU (i j:ℤ):=U.mask (i+j+4).toNat
def atV (i j:ℤ):=V.mask (i-j+4).toNat
def zFo (i j:ℤ):=zB0 zA2 fun p=>atN (i+p.1) (j+p.2)
def zHr (i j:ℤ):ℕ:=
 fill n 255 ^^^ (zFo i j ||| ((atU i j) ^^^ (atV i j)))
def take (i j:ℤ):ℕ:=atN i j ||| (atU i j &&& atV i j)
def zBx (a:Axis):=(List.range (a.size/2)).foldr
 (fun i m=>a.mask (2*i+1) ||| m) 0
def zFm (a:Axis):=(a.mask 0 ||| a.mask 8) ||| (zBx D ^^^ zBx a)
def zBm:=zFm U &&& zFm V
def zIk:=
 (List.range 9).foldr (fun x a=>(D.mask (x+8) &&& fill n (12+6*x)) ||| a) (fill n 0)
def zEA:=zAl n (fill n 12) zIk
def zDL (d:ℤ) (x:ℕ):=
 if d=0 then x else if d=1 then
  mux n (D.mask 16) (fill n 190) (x >>> (9*9801))
 else if d=2 then
  mux n (D.mask 16 ||| D.mask 15) (fill n 190) (x >>> (9*19602))
 else if d=-1 then
  mux n (D.mask 0) (fill n 190) (x<<<(9*9801))
 else mux n (D.mask 0 ||| D.mask 1) (fill n 190) (x<<<(9*19602))
def zCU (g:ℕ) (i j:ℤ):=
 zDL (i-j) (X.walk (-i) (Y.walk (-j) (U.walk (-i-j) (V.walk (j-i) g))))
def cost (g:ℕ) (p:P):=
 let i:=p.1
 let j:=p.2
 let t:=mux n (take i j) (fill n 12) (zCU g i j)
 let r:=if i=-1 then zBu n t (fill n 6) else
  if i=1 then diff n t (fill n 6) else t
 mux n (zHr i j) r (fill n 190)
def zAK (g:ℕ):=
 zBm &&& moves.foldr (fun d z=>zAY n (cost g d) z) (fill n 190)
def zLm (a:ℕ):=
 let king:=zBu n a (fill n 6)
 let knight:=zBu n (zA2.foldr
  (fun p z=>zAl n (X.walk p.1 (Y.walk p.2 a)) z) 0) (fill n 1)
 let bishop:=zAl n (U.zBd a) (V.zBd a)
 zAl n king (zAl n knight bishop)
def zDm (g:ℕ):=zAl n g (zLm (zAK g))
def run (r:ℕ):=(zDm^[r]) zEA
end KBNK.zAb
namespace KBNK.zAb
open zAn
def idx (u v x y d:ℤ):=
 (u+4).toNat+9*(v+4).toNat+81*(x+5).toNat+891*(y+5).toNat+9801*(d+8).toNat
def cell (u v x y d:ℤ):=idx (clip 4 u) (clip 4 v) (clip 5 x) (clip 5 y) d
variable {u v x y d:ℤ}
theorem zAX (u v x y:ℤ) (hd:-8≤ d∧d≤8):cell u v x y d< n:=by
 unfold cell clip idx n;omega
theorem zBv (p s b i j:ℕ) (h:s*i+s*b*j≤ p)
  (h':p< s*(i+1)+s*b*j) (q:i< b):p/s%b=i:=by
 have hs:0< s:=by by_contra! e;simp [show s=0 by lia] at h'
 have e:p/s=i+b*j:=by
  apply Nat.div_eq_of_lt_le
  ·rw [Nat.add_mul,mul_comm i,mul_comm (b*j),← mul_assoc];exact h
  ·rw [show i+b*j+1=i+1+b*j by lia,Nat.add_mul,mul_comm (i+1),mul_comm (b*j),← mul_assoc];exact h'
 rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt q]
theorem zAf (r x:ℤ) (hr:1≤ r):-r≤ clip r x∧clip r x≤ r:=by unfold clip;lia
theorem zBZ (v x y d:ℤ) (hd:-8≤ d∧d≤8):
  U.zAI 4 (fun u=>idx u (clip 4 v) (clip 5 x) (clip 5 y) d):=by
 refine ⟨by decide,rfl,?_,?_⟩
 ·intro u lo hi
  have hv:=zAf 4 v (by decide)
  have hx:=zAf 5 x (by decide)
  have hy:=zAf 5 y (by decide)
  simp only [U,Axis.count,Axis.zAt,idx]
  constructor
  ·lia
  ·apply zBv _ _ _ _ ((clip 4 v+4).toNat+9*((clip 5 x+5).toNat+11*((clip 5 y+5).toNat+11*((d+8).toNat)))) <;> lia
 ·intro u lo hi
  simp only [U,idx];lia
theorem zBT (u x y d:ℤ) (hd:-8≤ d∧d≤8):
  V.zAI 4 (fun v=>idx (clip 4 u) v (clip 5 x) (clip 5 y) d):=by
 refine ⟨by decide,rfl,?_,?_⟩
 ·intro v lo hi
  have hu:=zAf 4 u (by decide)
  have hx:=zAf 5 x (by decide)
  have hy:=zAf 5 y (by decide)
  simp only [V,Axis.count,Axis.zAt,idx]
  constructor
  ·lia
  ·apply zBv _ _ _ _ ((clip 5 x+5).toNat+11*((clip 5 y+5).toNat+11*((d+8).toNat))) <;> lia
 ·intro v lo hi
  simp only [V,idx];lia
theorem zCc (u v y d:ℤ) (hd:-8≤ d∧d≤8):
  X.zAI 5 (fun x=>idx (clip 4 u) (clip 4 v) x (clip 5 y) d):=by
 refine ⟨by decide,rfl,?_,?_⟩
 ·intro x lo hi
  have hu:=zAf 4 u (by decide)
  have hv:=zAf 4 v (by decide)
  have hy:=zAf 5 y (by decide)
  simp only [X,Axis.count,Axis.zAt,idx]
  constructor
  ·lia
  ·apply zBv _ _ _ _ ((clip 5 y+5).toNat+11*((d+8).toNat)) <;> lia
 ·intro x lo hi
  simp only [X,idx];lia
theorem zCd (u v x d:ℤ) (hd:-8≤ d∧d≤8):
  Y.zAI 5 (fun y=>idx (clip 4 u) (clip 4 v) (clip 5 x) y d):=by
 refine ⟨by decide,rfl,?_,?_⟩
 ·intro y lo hi
  have hu:=zAf 4 u (by decide)
  have hv:=zAf 4 v (by decide)
  have hx:=zAf 5 x (by decide)
  simp only [Y,Axis.count,Axis.zAt,idx]
  constructor
  ·lia
  ·apply zBv _ _ _ _ ((d+8).toNat) <;> lia
 ·intro y lo hi
  simp only [Y,idx];lia
theorem zD5 (u v x y:ℤ):
  D.zAI 8 (fun d=>idx (clip 4 u) (clip 4 v) (clip 5 x) (clip 5 y) d):=by
 refine ⟨by decide,rfl,?_,?_⟩
 ·intro d lo hi
  have hu:=zAf 4 u (by decide)
  have hv:=zAf 4 v (by decide)
  have hx:=zAf 5 x (by decide)
  have hy:=zAf 5 y (by decide)
  simp only [D,Axis.count,Axis.zAt,idx]
  constructor
  ·lia
  ·apply zBv _ _ _ _ (0) <;> lia
 ·intro d lo hi
  simp only [D,idx];lia
end KBNK.zAb
namespace KBNK.zAb
open zAn
open scoped Classical
noncomputable def mark (p:Prop):ℕ:=if p then 255 else 0
theorem zAT (p q:Prop):mark p ||| mark q=mark (p∨q):=by
 unfold mark;split_ifs <;> first | decide | tauto
theorem zBi (p q:Prop):mark p &&& mark q=mark (p∧q):=by
 unfold mark;split_ifs <;> first | decide | tauto
theorem zEV (p q:Prop):
  mark p ^^^ mark q=mark (¬(p↔q)):=by
 unfold mark;split_ifs <;> first | decide | tauto
theorem zCE (p:Prop):255 ^^^ mark p=mark (¬p):=by
 unfold mark;split_ifs <;> decide
theorem zCQ {α:Type} {i:ℕ} {f:α→ ℕ} (l:List α) (p:α→ Prop)
  (e:∀ x ∈ l,byte (f x) i=mark (p x)):
  byte (l.foldr (fun x m=>f x ||| m) 0) i=mark (∃ x ∈ l,p x):=by
 induction l with
 | nil=>simp [mark,byte]
 | cons a l ih=>
  rw [List.foldr_cons,zAF,e _ List.mem_cons_self,ih (fun x m=>e x (List.mem_cons_of_mem _ m)),zAT]
  simp
variable {i:ℕ} {a:Axis} {u v x y d:ℤ}
theorem zAG (hi:i< a.count) {j:ℕ} (hj:j< a.size):
  byte (a.mask j) i=mark (a.zAt i=j):=by
 rw [Axis.zCj hi hj]
 unfold mark
 split <;> simp_all
theorem zEB (hi:i< a.count):
  byte (zBx a) i=mark (a.zAt i % 2=1):=by
 have hs:a.zAt i< a.size:=by
  apply Nat.mod_lt
  by_contra! e;simp [Axis.count,show a.size=0 by lia] at hi
 unfold zBx
 rw [zCQ _ (fun j=>a.zAt i=2*j+1) (by
  intro j hj
  rw [List.mem_range] at hj
  exact zAG hi (by lia))]
 congr 1
 apply propext
 simp only [List.mem_range]
 constructor
 ·rintro ⟨j,m,e⟩;lia
 ·intro h;exact ⟨a.zAt i / 2,by lia,by lia⟩
theorem zH3 (ha:a.size=9) (hi:i< a.count) (hd:i< D.count)
  (e:a.zAt i=(clip 4 u+4).toNat) (q:D.zAt i=(d+8).toNat)
  (ld:-8≤ d) (p:(d+u)%2=1):byte (zFm a) i=255:=by
 rw [zFm,zAF,zAF,zBB,zEB hd,zEB hi,
  zAG hi (by lia),zAG hi (by lia),zAT,zEV,zAT]
 rw [mark,if_pos]
 rw [e,q]
 unfold clip;lia
theorem zGZ (hd:-8≤ d∧d≤8)
  (pu:(d+u)%2=1) (pv:(d+v)%2=1) (x y:ℤ):
  byte zBm (cell u v x y d)=255:=by
 have atD:=(zD5 u v x y).addr d hd.1 hd.2
 have atU':=(zBZ v x y d hd).addr _ (zAf 4 u (by decide)).1 (zAf 4 u (by decide)).2
 have atV':=(zBT u x y d hd).addr _ (zAf 4 v (by decide)).1 (zAf 4 v (by decide)).2
 rw [cell,zBm,zAo,zH3 rfl atU'.1 atD.1 atU'.2 atD.2 hd.1 pu,
  zH3 rfl atV'.1 atD.1 atV'.2 atD.2 hd.1 pv]
 rfl
theorem zIJ (hd:-8≤ d∧d≤8) {j k:ℤ}
  (hj:-4≤ j∧j≤4) (hk:-4≤ k∧k≤4):
  byte (atN j k) (cell u v x y d)=mark (x=j∧y=k):=by
 have ax:=(zCc u v y d hd).addr _ (zAf 5 x (by decide)).1 (zAf 5 x (by decide)).2
 have ay:=(zCd u v x d hd).addr _ (zAf 5 y (by decide)).1 (zAf 5 y (by decide)).2
 rw [cell,atN,zAo,zAG ax.1 (by change _<11;lia),
  zAG ay.1 (by change _<11;lia),zBi,ax.2,ay.2]
 congr 1;apply propext;unfold clip;lia
def zDo (x y j k:ℤ):=∃ p ∈ zA2,x=j+p.1∧y=k+p.2
def Unit (j k:ℤ):=-1≤ j∧j≤1∧-1≤ k∧k≤1
theorem zEx {p:P} (h:p ∈ zA2):
  (-2≤ p.1∧p.1≤2)∧(-2≤ p.2∧p.2≤2):=by
 simp only [zA2,List.mem_cons,List.not_mem_nil,or_false,Prod.ext_iff] at h
 omega
theorem zA1 {p:P} (h:p ∈ moves):Unit p.1 p.2∧p≠(0,0):=by
 simp only [moves,List.mem_cons,List.not_mem_nil,or_false,Prod.ext_iff,Unit,Ne] at h ⊢
 omega
theorem zHM (hd:-8≤ d∧d≤8) {j k:ℤ} (e:Unit j k):
  byte (atU j k) (cell u v x y d)=mark (u=j+k)∧
  byte (atV j k) (cell u v x y d)=mark (v=j-k):=by
 have au:=(zBZ v x y d hd).addr _ (zAf 4 u (by decide)).1 (zAf 4 u (by decide)).2
 have av:=(zBT u x y d hd).addr _ (zAf 4 v (by decide)).1 (zAf 4 v (by decide)).2
 unfold Unit at e
 rw [cell,atU,atV,zAG au.1 (by change _<9;lia),zAG av.1 (by change _<9;lia),
  au.2,av.2]
 constructor <;> congr 1 <;> apply propext <;> unfold clip <;> lia
theorem zOk (hd:-8≤ d∧d≤8) {j k:ℤ} (e:Unit j k):
  byte (zHr j k) (cell u v x y d)=
   mark (¬ zDo x y j k∧(u=j+k↔v=j-k)):=by
 have en:byte (zFo j k) (cell u v x y d)=mark (zDo x y j k):=by
  refine zCQ (f:=fun p:P=>atN (j+p.1) (k+p.2)) zA2 (fun p=>x=j+p.1∧y=k+p.2) ?_
  intro p m
  have:=zEx m
  unfold Unit at e
  exact zIJ hd (by lia) (by lia)
 obtain ⟨a,b⟩:=zHM (u:=u) (v:=v) (x:=x) (y:=y) hd e
 rw [zHr,zBB,zAF,zBB,a,b,en,zEV,zAT,zAi (zAX _ _ _ _ hd) (by decide),
  zCE]
 congr 1;apply propext;tauto
theorem zJx (hd:-8≤ d∧d≤8) {j k:ℤ} (e:Unit j k):
  byte (take j k) (cell u v x y d)=
   mark ((x=j∧y=k)∨(u=j+k∧v=j-k)):=by
 obtain ⟨a,b⟩:=zHM (u:=u) (v:=v) (x:=x) (y:=y) hd e
 unfold Unit at e
 rw [take,zAF,zAo,a,b,zBi,zIJ hd (by lia) (by lia),zAT]
end KBNK.zAb
namespace KBNK.zAb
open zAn
variable {u v x y d:ℤ} {i g:ℕ}
def zDH (g:ℕ):=
 let a:=zAK g
 zA2.foldr (fun p z=>zAl n (X.walk p.1 (Y.walk p.2 a)) z) 0
structure zBD (g:ℕ):Prop where
 jumpBound:zAl n (zDH g) (fill n 190)=fill n 190
 shiftBound:∀ p ∈ moves,zAl n (zCU g p.1 p.2) (fill n 190)=fill n 190
 stable:zDm g=g
 base:zAl n g zEA=g
 bound:zAl n g (fill n 84)=fill n 84
 lag:(X.mask 0 &&& (D.mask 0 ||| D.mask 1)) &&& g=
  (X.mask 0 &&& (D.mask 0 ||| D.mask 1)) &&& fill n 12
theorem zBD.zCs (e:zBD g) (h:i< n):12≤ byte g i∧byte g i≤84:=by
 have b:=congrArg (fun w=>byte w i) e.base
 have c:=congrArg (fun w=>byte w i) e.bound
 simp only [zEA,zAC h,zAi h (by decide:12<256),
  zAi h (by decide:84<256)] at b c
 lia
theorem zBD.zFX (e:zBD g) (u v y:ℤ) (hx:x≤ -5)
  (hd:d=-8∨d=-7):byte g (cell u v x y d)=12:=by
 have b:-8≤ d∧d≤8:=by lia
 have h:=zAX u v x y b
 have ax:=(zCc u v y d b).addr _ (zAf 5 x (by decide)).1 (zAf 5 x (by decide)).2
 have ad:=(zD5 u v x y).addr d b.1 b.2
 have z:=congrArg (fun w=>byte w (cell u v x y d)) e.lag
 have l:byte (X.mask 0) (cell u v x y d)=255:=by
  rw [cell,Axis.zCj ax.1 (by decide),ax.2,if_pos (by unfold clip;lia)]
 have m:byte (D.mask 0 ||| D.mask 1) (cell u v x y d)=255:=by
  rw [cell,zAF,Axis.zCj ad.1 (by decide),Axis.zCj ad.1 (by decide),ad.2]
  rcases hd with rfl|rfl <;> decide
 have t:byte (X.mask 0 &&& (D.mask 0 ||| D.mask 1)) (cell u v x y d)=255:=
  by rw [zAo,l,m];decide
 rw [zAo,zAo _ (fill n 12),t,zAi h (by decide)] at z
 simpa only [Nat.and_comm 255,Axis.zA7,show 12 &&& 255=12 by decide] using z
theorem zIE {v:P→ ℕ} {p:P} {l:List P} (h:i< n) (hp:p ∈ l):
  byte (v p) i≤ byte (l.foldr (fun q z=>zAl n (v q) z) 0) i:=by
 induction l with
 | nil=>contradiction
 | cons q l ih=>
  rw [List.foldr_cons,zAC h]
  rcases List.mem_cons.mp hp with rfl|a
  ·exact le_max_left _ _
  ·exact le_max_of_le_right (ih a)
theorem cap (h:i< n) (l:List P):
  byte (l.foldr (fun p r=>zAY n (cost g p) r) (fill n 190)) i≤190:=by
 induction l with
 | nil=>rw [List.foldr_nil,zAi h (by decide)]
 | cons q l ih=>
  rw [List.foldr_cons,zBL h]
  exact (min_le_right _ _).trans ih
theorem zBD.zGv (e:zBD g) (h:i< n):
  byte (zAK g) i+6≤ byte g i∧
  (∀ p ∈ zA2,byte (X.walk p.1 (Y.walk p.2 (zAK g))) i+1≤ byte g i)∧
  byte (U.zBd (zAK g)) i≤ byte g i∧
  byte (V.zBd (zAK g)) i≤ byte g i:=by
 let a:=zAK g
 have b:byte a i≤190:=by
  rw [show a=zAK g from rfl,zAK,zAo]
  exact le_trans Nat.and_le_right (cap h moves)
 let f (p:P):=X.walk p.1 (Y.walk p.2 a)
 let z:=zA2.foldr (fun p r=>zAl n (f p) r) 0
 have bj:byte z i≤190:=by
  have c:zAl n z (fill n 190)=fill n 190:=e.jumpBound
  have eq:=congrArg (fun v=>byte v i) c
  simp only [zAC h,zAi h (by decide:190<256)] at eq
  exact (le_max_left _ _).trans_eq eq
 have w:=congrArg (fun v=>byte v i) e.stable
 change byte (zAl n g (zAl n (zBu n a (fill n 6))
  (zAl n (zBu n z (fill n 1)) (zAl n (U.zBd a) (V.zBd a))))) i=byte g i at w
 have add (t c:ℕ) (bc:c≤6) (bt:byte t i≤190):
   byte (zBu n t (fill n c)) i=byte t i+c:=by
  rw [← low,zCJ h,zAi h (by lia),Nat.mod_eq_of_lt (by lia)]
 simp only [zAC h,add a 6 le_rfl b,add z 1 (by decide) bj] at w
 have w':=(max_le_iff.mp w.le).2
 obtain ⟨wa,wb⟩:=max_le_iff.mp w'
 obtain ⟨wc,wd⟩:=max_le_iff.mp wb
 refine ⟨wa,?_,max_le_iff.mp wd⟩
 intro p hp
 have v:byte (f p) i≤ byte z i:=zIE (v:=f) h hp
 exact (Nat.add_le_add_right v 1).trans wc
end KBNK.zAb
namespace KBNK.zAb
open zAn
open scoped Classical
variable {u v x y d j k:ℤ} {i g:ℕ}
theorem zBh {m:ℕ} {c:Prop} (hi:i< n) (h:byte m i=mark c) (a b:ℕ):
  byte (mux n m a b) i=if c then byte a i else byte b i:=
 zDK hi h a b
theorem zBy (hd:-8≤ d∧d≤8) (hj:-2≤ j∧j≤2)
  (lt:byte (zDL j g) (cell u v x y d)<190):
  (-8≤ d+j∧d+j≤8)∧
  byte (zDL j g) (cell u v x y d)=byte g (cell u v x y (d+j)):=by
 have hi:=zAX u v x y hd
 have a:=(zD5 u v x y).addr d hd.1 hd.2
 have m (r:ℕ) (hr:r<17):byte (D.mask r) (cell u v x y d)=mark ((d+8).toNat=r):=by
  rw [cell,zAG a.1 hr,a.2]
 have z:j=0∨j=1∨j=2∨j=-1∨j=-2:=by lia
 rcases z with rfl|rfl|rfl|rfl|rfl
 ·rw [add_zero];exact ⟨hd,rfl⟩
 ·have mm:=m 16 (by decide)
  simp only [zDL,↓reduceIte,Int.reduceEq] at lt ⊢
  rw [zBh hi mm,zAi hi (by decide)] at lt
  rw [zBh hi mm]
  split_ifs at lt ⊢
  ·lia
  refine ⟨by lia,?_⟩
  rw [zCu]
  apply congrArg (byte g);unfold cell idx;lia
 ·have mm:=show byte (D.mask 16 ||| D.mask 15) (cell u v x y d)=_ from
   (zAF _ _ _).trans ((congrArg₂ (· ||| ·) (m 16 (by decide)) (m 15 (by decide))).trans (zAT _ _))
  simp only [zDL,↓reduceIte,Int.reduceEq] at lt ⊢
  rw [zBh hi mm,zAi hi (by decide)] at lt
  rw [zBh hi mm]
  split_ifs at lt ⊢
  ·lia
  refine ⟨by lia,?_⟩
  rw [zCu]
  apply congrArg (byte g);unfold cell idx;lia
 ·have mm:=m 0 (by decide)
  simp only [zDL,reduceCtorEq,↓reduceIte] at lt ⊢
  rw [zBh hi mm,zAi hi (by decide)] at lt
  rw [zBh hi mm]
  split_ifs at lt ⊢
  ·lia
  refine ⟨by lia,?_⟩
  rw [zCS _ (show 9801≤ cell u v x y d by unfold cell idx;lia)]
  apply congrArg (byte g);unfold cell idx;lia
 ·have mm:=show byte (D.mask 0 ||| D.mask 1) (cell u v x y d)=_ from
   (zAF _ _ _).trans ((congrArg₂ (· ||| ·) (m 0 (by decide)) (m 1 (by decide))).trans (zAT _ _))
  simp only [zDL,↓reduceIte,Int.reduceEq] at lt ⊢
  rw [zBh hi mm,zAi hi (by decide)] at lt
  rw [zBh hi mm]
  split_ifs at lt ⊢
  ·lia
  refine ⟨by lia,?_⟩
  rw [zCS _ (show 19602≤ cell u v x y d by unfold cell idx;lia)]
  apply congrArg (byte g);unfold cell idx;lia
theorem zOd (hd:-8≤ d∧d≤8) (h:Unit j k)
  (lt:byte (zCU g j k) (cell u v x y d)<190):
  (-8≤ d+(j-k)∧d+(j-k)≤8)∧
  byte g (cell (u+(-j-k)) (v+(k-j)) (x+-j) (y+-k) (d+(j-k)))≤
   byte (zCU g j k) (cell u v x y d):=by
 unfold Unit at h
 unfold zCU at*
 obtain ⟨e,t⟩:=zBy hd (by lia:-2≤ j-k∧j-k≤2) lt
 refine ⟨e,?_⟩
 rw [t]
 refine le_trans ?_ ((zCc u v y _ e).zBF x _ _ (by lia))
 refine le_trans ?_ ((zCd u v (x+-j) _ e).zBF y _ _ (by lia))
 refine le_trans ?_ ((zBZ v (x+-j) (y+-k) _ e).zBF u _ _ (by lia))
 exact (zBT (u+(-j-k)) (x+-j) (y+-k) _ e).zBF v _ _ (by lia)
end KBNK.zAb
namespace KBNK.zAb
open zAn
open scoped Classical
variable {u v x y d j k:ℤ} {i g:ℕ}
theorem zDe (hi:i< n) (t:ℕ) (b:byte t i≤190) (j:ℤ)
  (h:-1≤ j∧j≤1) {m:ℕ} (hm:m≤84)
  (e:byte (if j=-1 then zBu n t (fill n 6) else
   if j=1 then diff n t (fill n 6) else t) i≤ m):
  (byte t i:ℤ)≤ m+6*j:=by
 split_ifs at e
 ·rw [← low,zCJ hi,zAi hi (by decide)] at e;lia
 ·rw [← low,zFp hi,zAi hi (by decide)] at e;lia
 ·lia
def zGe (g:ℕ) (u v x y d j k t:ℤ):Prop:=
 (¬ zDo x y j k∧(u=j+k↔v=j-k))∧
 12≤ t+6*j∧
 (((x=j∧y=k)∨(u=j+k∧v=j-k))∨
  ((-8≤ d+(j-k)∧d+(j-k)≤8)∧
  (byte g (cell (u+(-j-k)) (v+(k-j)) (x+-j) (y+-k) (d+(j-k))):ℤ)≤ t+6*j))
structure zB7 (g:ℕ):Prop where
 zCs:∀ {i},i< n→12≤ byte g i∧byte g i≤84
 shiftBound:∀ p ∈ moves,zAl n (zCU g p.1 p.2) (fill n 190)=fill n 190
theorem zBD.zCl (e:zBD g):zB7 g:=⟨e.zCs,e.shiftBound⟩
theorem zB7.zFW (e:zB7 g) (hd:-8≤ d∧d≤8) {m:ℕ} (hm:m≤84)
  (h:(j,k) ∈ moves) (b:byte (cost g (j,k)) (cell u v x y d)≤ m):
  zGe g u v x y d j k m:=by
 have hi:=zAX u v x y hd
 have hj:Unit j k:=(zA1 h).1
 have t:byte (zCU g j k) (cell u v x y d)≤190:=by
  have a:=congrArg (fun w=>byte w (cell u v x y d)) (e.shiftBound _ h)
  simp only [zAC hi,zAi hi (by decide:190<256)] at a
  exact (le_max_left _ _).trans_eq a
 have ht:byte (mux n (take j k) (fill n 12) (zCU g j k)) (cell u v x y d)≤190:=by
  rw [zBh hi (zJx hd hj),zAi hi (by decide)]
  split <;> lia
 simp only [cost] at b
 rw [zBh hi (zOk hd hj),zAi hi (by decide)] at b
 split at b
 ·rename_i ok
  refine ⟨ok,?_⟩
  have a:=zDe hi _ ht j ⟨hj.1,hj.2.1⟩ hm b
  rw [zBh hi (zJx hd hj),zAi hi (by decide)] at a
  split at a
  ·exact ⟨a,Or.inl (by assumption)⟩
  have z:=zOd (u:=u) (v:=v) (x:=x) (y:=y) (g:=g) hd hj (by unfold Unit at hj;lia)
  have l:=(e.zCs (zAX (u+(-j-k)) (v+(k-j)) (x+-j) (y+-k) z.1)).1
  exact ⟨by lia,Or.inr ⟨z.1,by lia⟩⟩
 ·lia
theorem choose (hi:i< n) {m:ℕ} (hm:m≤84) (l:List P)
  (h:byte (l.foldr (fun p z=>zAY n (cost g p) z) (fill n 190)) i≤ m):
  ∃ p ∈ l,byte (cost g p) i≤ m:=by
 induction l with
 | nil=>rw [List.foldr_nil,zAi hi (by decide)] at h;lia
 | cons p l ih=>
  rw [List.foldr_cons,zBL hi,min_le_iff] at h
  rcases h with r|r
  ·exact ⟨p,List.mem_cons_self,r⟩
  obtain ⟨q,hq,b⟩:=ih r
  exact ⟨q,List.mem_cons_of_mem _ hq,b⟩
theorem zB7.zA5 (e:zB7 g) (hd:-8≤ d∧d≤8)
  (pu:(d+u)%2=1) (pv:(d+v)%2=1)
  (h:byte (zAK g) (cell u v x y d)≤84):
  ∃ j k,(j,k) ∈ moves∧zGe g u v x y d j k (byte (zAK g) (cell u v x y d)):=by
 have t:=h
 generalize a:byte (zAK g) (cell u v x y d)=m at t ⊢
 rw [zAK,zAo,zGZ hd pu pv,Nat.and_comm,Axis.zA7] at a
 obtain ⟨⟨j,k⟩,hk,hc⟩:=choose (zAX _ _ _ _ hd) t moves a.le
 exact ⟨j,k,hk,e.zFW hd t hk hc⟩
inductive zBe (u v x y:ℤ):ℤ→ ℤ→ ℤ→ ℤ→ ℕ→ Prop where
 | king:zBe u v x y u v x y 6
 | knight (p:P) (hp:p ∈ zA2):zBe u v x y u v (x+p.1) (y+p.2) 1
 | bishopU (a:ℤ):zBe u v x y a v x y 0
 | bishopV (a:ℤ):zBe u v x y u a x y 0
theorem zBD.zAs (e:zBD g) (hd:-8≤ d∧d≤8) {u' v' x' y':ℤ} {w:ℕ}
  (act:zBe u v x y u' v' x' y' w):
  byte (zAK g) (cell u' v' x' y' d)+w≤ byte g (cell u v x y d):=by
 obtain ⟨a,b,c,f⟩:=e.zGv (zAX u v x y hd)
 cases act with
 | king=>exact a
 | knight p hp=>
  have z:=zEx hp
  apply le_trans _ (b p hp)
  apply Nat.add_le_add_right
  exact ((zCd u v (x+p.1) d hd).zBF y p.2 (zAK g) z.2).trans
   ((zCc u v y d hd).zBF x p.1 (Y.walk p.2 (zAK g)) z.1)
 | bishopU=>rw [Nat.add_zero];exact ((zBZ v x y d hd).zDl u u' (zAK g)).trans c
 | bishopV=>rw [Nat.add_zero];exact ((zBT u x y d hd).zDl v v' (zAK g)).trans f
theorem zLX (l:List ℕ) (f:ℕ→ ℕ) {a:ℕ} (ha:a ∈ l):
  byte (f a) i≤ byte (l.foldr (fun x z=>f x ||| z) (fill n 0)) i:=by
 induction l with
 | nil=>contradiction
 | cons b l ih=>
  rw [List.foldr_cons,zAF]
  rcases List.mem_cons.mp ha with rfl|e
  ·exact Nat.left_le_or
  ·exact (ih e).trans Nat.right_le_or
theorem zBD.floor (e:zBD g) (hd:-8≤ d∧d≤8) (u v x y:ℤ):
  12+6*d≤(byte g (cell u v x y d):ℤ):=by
 have hi:=zAX u v x y hd
 by_cases neg:d<0
 ·have:=(e.zCs hi).1;lia
 have z:=(zD5 u v x y).addr d hd.1 hd.2
 have m:byte (D.mask (d.toNat+8)) (cell u v x y d)=255:=by
  rw [cell,Axis.zCj z.1 (by change _<17;lia),z.2,if_pos (by lia)]
 have q:byte (D.mask (d.toNat+8) &&& fill n (12+6*d.toNat)) (cell u v x y d)≤
   byte zIk (cell u v x y d):=
  zLX (List.range 9) (fun r=>D.mask (r+8) &&& fill n (12+6*r)) (a:=d.toNat) (i:=cell u v x y d) (List.mem_range.mpr (by lia))
 rw [zAo,m,Nat.and_comm,Axis.zA7,zAi hi (by lia)] at q
 have t:=congrArg (fun w=>byte w (cell u v x y d)) e.base
 simp only [zEA,zAC hi] at t
 have l:=q.trans ((le_max_right _ _).trans ((le_max_right _ _).trans t.le))
 lia
end KBNK.zAb
namespace KBNK.zAb
open zAn
open scoped Classical
variable {u v x y d j k:ℤ} {i g:ℕ}
def zBb (g:ℕ):=
 let a:=zAK g
 let b:=zAl n (U.zBd a) (V.zBd a)
 let next:=zAl n (zBu n a (fill n 6)) (zAl n (zDH g) b)
 zAY n g (zAl n (fill n 12) next)
def zA4 (g r:ℕ):=(zBb^[r]) g
def zGQ (g:ℕ):=
 moves.all fun p=>zAl n (zCU g p.1 p.2) (fill n 190)==fill n 190
theorem zLQ (e:zB7 g) (r:zGQ (zBb g)=true):
  zB7 (zBb g):=by
 refine ⟨?_,?_⟩
 ·intro i hi
  obtain ⟨a,b⟩:=e.zCs hi
  simp only [zBb,zBL hi,zAC hi,zAi hi (by decide:12<256)]
  exact ⟨le_min a (le_max_left _ _),(min_le_left _ _).trans b⟩
 ·simpa only [zGQ,List.all_eq_true,beq_iff_eq] using r
theorem zK5 {a b c:ℕ} (h:c< a) (w:min a b=c):b≤ c:=
 (min_le_iff.mp w.le).resolve_left h.not_ge
theorem zG2 (hi:i< n) (h:byte (zBb g) i< byte g i):
  byte (zAK g) i+6≤ byte (zBb g) i∧
  (∀ p ∈ zA2,byte (X.walk p.1 (Y.walk p.2 (zAK g))) i≤ byte (zBb g) i)∧
  byte (U.zBd (zAK g)) i≤ byte (zBb g) i∧
  byte (V.zBd (zAK g)) i≤ byte (zBb g) i:=by
 have a:byte (zAK g) i≤190:=by
  rw [zAK,zAo]
  exact le_trans Nat.and_le_right (cap hi moves)
 have b:byte (zBu n (zAK g) (fill n 6)) i=byte (zAK g) i+6:=by
  rw [← low,zCJ hi,zAi hi (by decide),Nat.mod_eq_of_lt (by lia)]
 have z:=zK5 h (zBL hi g
  (zAl n (fill n 12) (zAl n (zBu n (zAK g) (fill n 6))
   (zAl n (zDH g) (zAl n (U.zBd (zAK g)) (V.zBd (zAK g))))))).symm
 rw [zAC hi,max_le_iff,zAC hi,b,max_le_iff,zAC hi,max_le_iff,zAC hi,max_le_iff] at z
 refine ⟨z.2.1,?_,z.2.2.2⟩
 intro p hp
 exact (zIE (v:=fun q=>X.walk q.1 (Y.walk q.2 (zAK g))) hi hp).trans z.2.2.1
theorem zMI {z m:ℕ} (hd:-8≤ d∧d≤8) {u' v' x' y':ℤ} {w:ℕ}
  (act:zBe u v x y u' v' x' y' w)
  (h:byte z (cell u v x y d)+6≤ m∧
   (∀ p ∈ zA2,byte (X.walk p.1 (Y.walk p.2 z)) (cell u v x y d)≤ m)∧
   byte (U.zBd z) (cell u v x y d)≤ m∧
   byte (V.zBd z) (cell u v x y d)≤ m):
  byte z (cell u' v' x' y' d)+(if w=6 then 6 else 0)≤ m:=by
 obtain ⟨a,b,c,f⟩:=h
 cases act with
 | king=>exact a
 | knight p hp=>
  simp only [show (1:ℕ)≠6 by decide,if_false,Nat.add_zero]
  have r:=zEx hp
  exact (((zCd u v (x+p.1) d hd).zBF y p.2 z r.2).trans
   ((zCc u v y d hd).zBF x p.1 (Y.walk p.2 z) r.1)).trans (b p hp)
 | bishopU=>
  simp only [show (0:ℕ)≠6 by decide,if_false,Nat.add_zero]
  exact ((zBZ v x y d hd).zDl u u' z).trans c
 | bishopV=>
  simp only [show (0:ℕ)≠6 by decide,if_false,Nat.add_zero]
  exact ((zBT u x y d hd).zDl v v' z).trans f
def zFl (g:ℕ):ℕ→ Bool
 | 0=>true
 | t+1=>zFl g t && zGQ (zA4 g (t+1))
theorem zM0 (e:zB7 g) {t:ℕ} (h:zFl g t=true):
  ∀ i≤ t,zB7 (zA4 g i):=by
 induction t with
 | zero=>
  intro i hi
  rw [show i=0 by lia,zA4,Function.iterate_zero_apply]
  exact e
 | succ t ih=>
  rw [zFl,Bool.and_eq_true] at h
  intro i hi
  rcases lt_or_eq_of_le hi with l|rfl
  ·exact ih h.1 i (by lia)
  have r:=h.2
  rw [zA4,Function.iterate_succ_apply'] at r ⊢
  exact zLQ (ih h.1 t le_rfl) r
theorem zJh {t:ℕ} (ht:t<256) (hd:-8≤ d∧d≤8)
  (b:zAl n (D.mask (d+8).toNat &&& g) (fill n t)=fill n t)
  (u v x y:ℤ):byte g (cell u v x y d)≤ t:=by
 have a:=(zD5 u v x y).addr d hd.1 hd.2
 have h:=zAX u v x y hd
 have m:byte (D.mask (d+8).toNat) (cell u v x y d)=255:=by
  rw [cell,Axis.zCj a.1 (by change _<17;lia),a.2,if_pos rfl]
 have z:=congrArg (fun s=>byte s (cell u v x y d)) b
 simp only [zAC h,zAo,m,Nat.and_comm 255,Axis.zA7,zAi h ht] at z
 exact (le_max_left _ _).trans_eq z
end KBNK.zAb
namespace KBNK.zAb
open zAn
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
def grid:ℕ:=eval% run 39
def zJo:=X.mask 0 &&& (D.mask 0 ||| D.mask 1)
def zHm (g:ℕ):=zDm g==g && zAl n g zEA==g &&
 zAl n g (fill n 84)==fill n 84 &&
 (zJo &&& g)==(zJo &&& fill n 12)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
theorem zAw:zHm grid=true:=by decide+kernel
end KBNK.zAb
namespace KBNK.zAb
open zAn
def zHb (g:ℕ):Bool:=
 (zAl n (zDH g) (fill n 190)==fill n 190) &&
 moves.all fun p=>zAl n (zCU g p.1 p.2) (fill n 190)==fill n 190
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
theorem zNc:zHb grid=true:=by decide+kernel
theorem zK8 {g:ℕ} (s:zHb g=true) (t:zHm g=true):zBD g:=by
 simp only [zHb,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at s
 simp only [zHm,Bool.and_eq_true,beq_iff_eq] at t
 exact ⟨s.1,s.2,t.1.1.1,t.1.1.2,t.1.2,t.2⟩
theorem zEt:zBD grid:=zK8 zNc zAw
end KBNK.zAb
namespace KBNK.zAb
open zAn
open scoped Classical
variable {u v x y d j k:ℤ} {i g:ℕ}
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
def zGO:ℕ:=eval% zA4 grid 4
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
def zGN:ℕ:=eval% zA4 zGO 4
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
def zBO:ℕ:=eval% zA4 zGN 4
def zEu (a b:ℕ):=zFl a 4 && zA4 a 4==b
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
mutual
theorem zK7:zEu grid zGO=true:=by decide+kernel
theorem zLN:zEu zGO zGN=true:=by decide+kernel
theorem zLw:zEu zGN zBO=true:=by decide+kernel
end
def zEg (k a:ℕ):=zA4 grid k=a∧∀ i≤ k,zB7 (zA4 grid i)
theorem zEg.add {k a b:ℕ} (h:zEg k a) (r:zEu a b=true):
  zEg (k+4) b:=by
 simp only [zEu,Bool.and_eq_true,beq_iff_eq] at r
 have eq (j:ℕ):zA4 grid (k+j)=zA4 a j:=by
  rw [← h.1,Nat.add_comm k j]
  exact Function.iterate_add_apply zBb j k grid
 refine ⟨(eq 4).trans r.2,fun i hi=> ?_⟩
 by_cases m:i≤ k
 ·exact h.2 i m
 have w:=h.2 k le_rfl
 rw [h.1] at w
 rw [show i=k+(i-k) by lia,eq]
 exact zM0 w r.1 _ (by lia)
theorem zH4:zEg 12 zBO:=by
 have h:zEg 0 grid:=⟨rfl,fun i hi=>by
  rw [show i=0 by lia]
  exact zEt.zCl⟩
 exact ((h.add zK7).add zLN).add zLw
theorem zEC:zA4 grid 12=zBO:=zH4.1
theorem zKh:∀ i≤12,zB7 (zA4 grid i):=zH4.2
theorem zKg:zAl n (D.mask ((0:ℤ)+8).toNat &&& grid) (fill n 42)=fill n 42:=by decide+kernel
theorem zKZ:zAl n (D.mask ((-6:ℤ)+8).toNat &&& grid) (fill n 30)=fill n 30:=by decide+kernel
theorem zA6 (u v x y:ℤ):byte grid (cell u v x y 0)≤42:=
 zJh (d:=0) (t:=42) (g:=grid) (by decide) (by decide) zKg u v x y
theorem zDX (u v x y:ℤ):byte grid (cell u v x y (-6))≤30:=
 zJh (d:=-6) (t:=30) (g:=grid) (by decide) (by decide) zKZ u v x y
end KBNK.zAb
namespace KBNK.zAe
open zAn
open zAn.Axis
def bit (z i h:ℕ):=z.testBit (9*i+h)=true
variable {n i h j x y:ℕ} {a:Axis} {r:ℤ} {f:ℤ→ ℕ}
theorem bor (x y i h:ℕ):bit (x ||| y) i h↔bit x i h∨bit y i h:=by simp [bit]
theorem band (x y i h:ℕ):bit (x &&& y) i h↔bit x i h∧bit y i h:=by simp [bit]
theorem zFd (hh:h<9) (x i:ℕ):bit x i h↔(field x i).testBit h=true:=by
 rw [bit,field,show 512=2^9 from rfl,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
 simp [hh,add_comm]
theorem zHE (hh:h<9):(511:ℕ).testBit h=true:=by
 interval_cases h <;> decide
theorem zIg (hi:i< n) (hh:h<9):bit (fill n 511) i h:=by
 rw [zFd hh,zCN hi (by decide)]
 exact zHE hh
theorem zDU (hi:i< n) (hh:h<9) (x:ℕ):
  bit (fill n 511 ^^^ x) i h↔¬ bit x i h:=by
 have a:=zIg hi hh
 simp only [bit,Nat.testBit_xor] at a ⊢
 simp [a]
def wide (n x:ℕ):=(x &&& fill n 1)*511
theorem zHv (hi:i< n) (hh:h<9) (x:ℕ):
  bit (wide n x) i h↔(byte x i &&& 1)=1:=by
 have one (k) (hk:k< n):field (x &&& fill n 1) k=byte x k &&& 1:=by
  rw [zAn.band,zCN hk (by decide),← low]
  simp
 rw [zFd hh,wide,zJA,one i hi]
 ·have:byte x i &&& 1≤1:=Nat.and_le_right
  interval_cases e:(byte x i &&& 1) <;> simp [zHE hh]
 intro k hk
 rw [one k (by lia)]
 have:byte x k &&& 1≤1:=Nat.and_le_right
 lia
def zB3 (a:Axis) (j:ℕ):=wide a.count (a.mask j)
theorem zB8 (hi:i< a.count) (hh:h<9) (hj:j< a.size):
  bit (zB3 a j) i h↔a.zAt i=j:=by
 rw [zB3,zHv hi hh,zCj hi hj]
 split <;> simp_all
def hop (a:Axis) (dir:Bool) (x:ℕ):=
 let lo:=zB3 a 0
 let hi:=zB3 a (a.size-1)
 let move:=if dir then x >>> (9*a.stride) else x<<<(9*a.stride)
 (move &&& (fill a.count 511 ^^^ (if dir then hi else lo))) ||| (x &&& (lo ||| hi))
def zBy (a:Axis) (d:ℤ) (x:ℕ):=(hop a (decide (0< d)))^[d.natAbs] x
theorem zHN (v i j h:ℕ):bit (v >>> (9*j)) i h↔bit v (i+j) h:=by
 rw [bit,bit,Nat.testBit_shiftRight]
 simp only [mul_add,add_comm,add_assoc]
theorem zHK (v h:ℕ) (le:j≤ i):bit (v<<<(9*j)) i h↔bit v (i-j) h:=by
 rw [bit,bit,Nat.testBit_shiftLeft]
 simp [show 9*j≤9*i+h by lia,show 9*i+h-9*j=9*(i-j)+h by lia]
theorem zC7 (hi:i< a.count) (hh:h<9) (u:0< a.size)
  (endpt:a.zAt i=0∨a.zAt i=a.size-1) (dir:Bool) (v:ℕ):
  bit v i h→ bit (hop a dir v) i h:=by
 intro w
 rw [hop,bor,band,band,bor,zB8 hi hh u,zB8 hi hh (by lia)]
 exact .inr ⟨w,endpt⟩
theorem zC4 (s:zAI a r f) (hh:h<9) (x:ℤ) (v:ℕ):
  bit v (f (clip r (x+1))) h→ bit (hop a true v) (f (clip r x)) h:=by
 have e:=s.len
 have l:=s.radius
 obtain ⟨hi,u⟩:=s.addr (clip r x) (by unfold clip;lia) (by unfold clip;lia)
 by_cases b:x< -r∨r≤ x
 ·rw [show clip r (x+1)=clip r x by unfold clip;lia]
  exact zC7 hi hh (by lia) (by rw [u];unfold clip;lia) true v
 rw [show clip r (x+1)=clip r x+1 by unfold clip;lia,
  s.stride _ (by unfold clip;lia) (by unfold clip;lia)]
 intro w
 rw [hop,bor,band,if_pos rfl,if_pos rfl,zHN,zDU hi hh,zB8 hi hh (by lia)]
 exact .inl ⟨w,by unfold clip at*;lia⟩
theorem zFg (s:zAI a r f) (hh:h<9) (x:ℤ) (v:ℕ):
  bit v (f (clip r (x-1))) h→ bit (hop a false v) (f (clip r x)) h:=by
 have e:=s.len
 have l:=s.radius
 obtain ⟨hi,u⟩:=s.addr (clip r x) (by unfold clip;lia) (by unfold clip;lia)
 by_cases b:x≤ -r∨r< x
 ·rw [show clip r (x-1)=clip r x by unfold clip;lia]
  exact zC7 hi hh (by lia) (by rw [u];unfold clip;lia) false v
 have q:=s.stride (clip r (x-1)) (by unfold clip;lia) (by unfold clip;lia)
 rw [show clip r (x-1)+1=clip r x by unfold clip;lia] at q
 intro w
 rw [hop,bor,band,if_neg Bool.false_ne_true,if_neg Bool.false_ne_true,
  zHK _ _ (by lia),zDU hi hh,zB8 hi hh (by lia)]
 exact .inl ⟨by rwa [show f (clip r x)-a.stride=f (clip r (x-1)) by lia],
  by unfold clip at*;lia⟩
theorem move (s:zAI a r f) (hh:h<9) (x d:ℤ) (v:ℕ) (hd:-2≤ d∧d≤2):
  bit v (f (clip r (x+d))) h→ bit (zBy a d v) (f (clip r x)) h:=by
 have e:d=0∨d=1∨d=-1∨d=2∨d=-2:=by lia
 rcases e with rfl|rfl|rfl|rfl|rfl
 ·simp [zBy]
 ·exact zC4 s hh x v
 ·exact zFg s hh x v
 ·rw [show x+2=x+1+1 by lia]
  exact fun w=>zC4 s hh x _ (zC4 s hh (x+1) v w)
 ·rw [show x+-2=x-1-1 by lia]
  exact fun w=>zFg s hh x _ (zFg s hh (x-1) v w)
def grow (a:Axis) (v:ℕ):=v ||| (hop a true v ||| hop a false v)
def zBd (a:Axis) (v:ℕ):=(grow a)^[a.size-1] v
theorem zGP (s:zAI a r f) (hh:h<9) (x y:ℤ) (v zB4:ℕ)
  (e: |x-y|≤ zB4):
  bit v (f (clip r y)) h→ bit ((grow a)^[zB4] v) (f (clip r x)) h:=by
 induction zB4 generalizing x with
 | zero=>
  rw [abs_eq_max_neg] at e
  rw [show x=y from by lia]
  exact id
 | succ n ih=>
  let z:=if x< y then x+1 else if y< x then x-1 else x
  have d: |z-y|≤ n:=by rw [abs_eq_max_neg] at e ⊢;unfold z;split_ifs <;> lia
  rw [Function.iterate_succ_apply',grow,bor,bor]
  intro h0
  have g:=ih z d h0
  unfold z at g
  split_ifs at g
  ·exact .inr (.inl (zC4 s hh x _ g))
  ·exact .inr (.inr (zFg s hh x _ g))
  ·exact .inl g
theorem zEi (s:zAI a r f) (hh:h<9) (x y:ℤ) (v:ℕ):
  bit v (f (clip r y)) h→ bit (zBd a v) (f (clip r x)) h:=by
 have h:=s.radius
 have e:=s.len
 have same (z:ℤ):clip r (clip r z)=clip r z:=by unfold clip;lia
 have g:=zGP s hh (clip r x) (clip r y) v (a.size-1) (by rw [abs_eq_max_neg];unfold clip;lia)
 rw [same,same] at g
 exact g
end KBNK.zAe
namespace KBNK.zAe
open zAn
abbrev count:=1587762
def R:Axis:=⟨1,11,144342⟩
def S:Axis:=⟨11,11,13122⟩
def C:Axis:=⟨121,2,6561⟩
def X:Axis:=⟨242,9,729⟩
def Y:Axis:=⟨2178,9,81⟩
def U:Axis:=⟨19602,9,9⟩
def V:Axis:=⟨176418,9,1⟩
def zAy (r s c x y u v:ℤ):=
 1*(r+5).toNat+11*(s+5).toNat+121*c.toNat+242*(x+4).toNat+
 2178*(y+4).toNat+19602*(u+4).toNat+176418*(v+4).toNat
def loc (r s c x y u v:ℤ):=
 zAy (clip 5 r) (clip 5 s) c (clip 4 x) (clip 4 y) (clip 4 u) (clip 4 v)
variable {r s c x y u v:ℤ}
def zAx (c:ℤ):=0≤ c∧c≤1
theorem zDF (hc:zAx c) (r s x y u v:ℤ):loc r s c x y u v< count:=by
 unfold zAx at hc
 have hr:=zAb.zAf 5 r (by decide)
 have hs:=zAb.zAf 5 s (by decide)
 have hx:=zAb.zAf 4 x (by decide)
 have hy:=zAb.zAf 4 y (by decide)
 have hu:=zAb.zAf 4 u (by decide)
 have hv:=zAb.zAf 4 v (by decide)
 unfold loc zAy count;lia
theorem zHe (hc:zAx c) (s x y u v:ℤ):
  R.zAI 5 (fun r=>zAy r (clip 5 s) c (clip 4 x) (clip 4 y) (clip 4 u) (clip 4 v)):=by
 unfold zAx at hc
 refine ⟨by decide,rfl,?_,?_⟩
 ·intro r lo hi
  have hs:=zAb.zAf 5 s (by decide)
  have hx:=zAb.zAf 4 x (by decide)
  have hy:=zAb.zAf 4 y (by decide)
  have hu:=zAb.zAf 4 u (by decide)
  have hv:=zAb.zAf 4 v (by decide)
  simp only [R,Axis.count,Axis.zAt,zAy]
  constructor
  ·lia
  ·apply zAb.zBv _ _ _ _ (1*(clip 5 s+5).toNat+11*c.toNat+22*(clip 4 x+4).toNat+198*(clip 4 y+4).toNat+1782*(clip 4 u+4).toNat+16038*(clip 4 v+4).toNat) <;> lia
 ·intro r lo hi
  simp only [R,zAy];lia
theorem zHf (hc:zAx c) (r x y u v:ℤ):
  S.zAI 5 (fun s=>zAy (clip 5 r) s c (clip 4 x) (clip 4 y) (clip 4 u) (clip 4 v)):=by
 unfold zAx at hc
 refine ⟨by decide,rfl,?_,?_⟩
 ·intro s lo hi
  have hr:=zAb.zAf 5 r (by decide)
  have hx:=zAb.zAf 4 x (by decide)
  have hy:=zAb.zAf 4 y (by decide)
  have hu:=zAb.zAf 4 u (by decide)
  have hv:=zAb.zAf 4 v (by decide)
  simp only [S,Axis.count,Axis.zAt,zAy]
  constructor
  ·lia
  ·apply zAb.zBv _ _ _ _ (1*c.toNat+2*(clip 4 x+4).toNat+18*(clip 4 y+4).toNat+162*(clip 4 u+4).toNat+1458*(clip 4 v+4).toNat) <;> lia
 ·intro s lo hi
  simp only [S,zAy];lia
theorem zJi (hc:zAx c) (r s x y u v:ℤ):
  C.zAt (loc r s c x y u v)=c.toNat:=by
 unfold zAx at hc
 ·unfold loc
  have hr:=zAb.zAf 5 r (by decide)
  have hs:=zAb.zAf 5 s (by decide)
  have hx:=zAb.zAf 4 x (by decide)
  have hy:=zAb.zAf 4 y (by decide)
  have hu:=zAb.zAf 4 u (by decide)
  have hv:=zAb.zAf 4 v (by decide)
  simp only [C,Axis.zAt,zAy]
  apply zAb.zBv _ _ _ _ (1*(clip 4 x+4).toNat+9*(clip 4 y+4).toNat+81*(clip 4 u+4).toNat+729*(clip 4 v+4).toNat) <;> lia
theorem zCc (hc:zAx c) (r s y u v:ℤ):
  X.zAI 4 (fun x=>zAy (clip 5 r) (clip 5 s) c x (clip 4 y) (clip 4 u) (clip 4 v)):=by
 unfold zAx at hc
 refine ⟨by decide,rfl,?_,?_⟩
 ·intro x lo hi
  have hr:=zAb.zAf 5 r (by decide)
  have hs:=zAb.zAf 5 s (by decide)
  have hy:=zAb.zAf 4 y (by decide)
  have hu:=zAb.zAf 4 u (by decide)
  have hv:=zAb.zAf 4 v (by decide)
  simp only [X,Axis.count,Axis.zAt,zAy]
  constructor
  ·lia
  ·apply zAb.zBv _ _ _ _ (1*(clip 4 y+4).toNat+9*(clip 4 u+4).toNat+81*(clip 4 v+4).toNat) <;> lia
 ·intro x lo hi
  simp only [X,zAy];lia
theorem zCd (hc:zAx c) (r s x u v:ℤ):
  Y.zAI 4 (fun y=>zAy (clip 5 r) (clip 5 s) c (clip 4 x) y (clip 4 u) (clip 4 v)):=by
 unfold zAx at hc
 refine ⟨by decide,rfl,?_,?_⟩
 ·intro y lo hi
  have hr:=zAb.zAf 5 r (by decide)
  have hs:=zAb.zAf 5 s (by decide)
  have hx:=zAb.zAf 4 x (by decide)
  have hu:=zAb.zAf 4 u (by decide)
  have hv:=zAb.zAf 4 v (by decide)
  simp only [Y,Axis.count,Axis.zAt,zAy]
  constructor
  ·lia
  ·apply zAb.zBv _ _ _ _ (1*(clip 4 u+4).toNat+9*(clip 4 v+4).toNat) <;> lia
 ·intro y lo hi
  simp only [Y,zAy];lia
theorem zBZ (hc:zAx c) (r s x y v:ℤ):
  U.zAI 4 (fun u=>zAy (clip 5 r) (clip 5 s) c (clip 4 x) (clip 4 y) u (clip 4 v)):=by
 unfold zAx at hc
 refine ⟨by decide,rfl,?_,?_⟩
 ·intro u lo hi
  have hr:=zAb.zAf 5 r (by decide)
  have hs:=zAb.zAf 5 s (by decide)
  have hx:=zAb.zAf 4 x (by decide)
  have hy:=zAb.zAf 4 y (by decide)
  have hv:=zAb.zAf 4 v (by decide)
  simp only [U,Axis.count,Axis.zAt,zAy]
  constructor
  ·lia
  ·apply zAb.zBv _ _ _ _ (1*(clip 4 v+4).toNat) <;> lia
 ·intro u lo hi
  simp only [U,zAy];lia
theorem zBT (hc:zAx c) (r s x y u:ℤ):
  V.zAI 4 (fun v=>zAy (clip 5 r) (clip 5 s) c (clip 4 x) (clip 4 y) (clip 4 u) v):=by
 unfold zAx at hc
 refine ⟨by decide,rfl,?_,?_⟩
 ·intro v lo hi
  have hr:=zAb.zAf 5 r (by decide)
  have hs:=zAb.zAf 5 s (by decide)
  have hx:=zAb.zAf 4 x (by decide)
  have hy:=zAb.zAf 4 y (by decide)
  have hu:=zAb.zAf 4 u (by decide)
  simp only [V,Axis.count,Axis.zAt,zAy]
  constructor
  ·lia
  ·apply zAb.zBv _ _ _ _ (0) <;> lia
 ·intro v lo hi
  simp only [V,zAy];lia
end KBNK.zAe
namespace KBNK.zAe
open zAn
def zDi (p:ℕ→ Bool):ℕ→ ℕ
 | 0=>0
 | n+1=>(if p n then 1 else 0)<<<(9*n) ||| zDi p n
variable {n i h:ℕ} {p:ℕ→ Bool}
theorem zIS (p:ℕ→ Bool) (n:ℕ):zDi p n<512^n:=by
 induction n with
 | zero=>simp [zDi]
 | succ n ih=>
  rw [zDi,show (512:ℕ)=2^9 from rfl,← pow_mul]
  apply Nat.or_lt_two_pow
  ·rw [Nat.shiftLeft_eq,mul_add,pow_add]
   split <;> simp
  ·rw [pow_mul,show (2:ℕ)^9=512 from rfl,pow_succ]
   lia
theorem zL1 (hi:i< n) (p:ℕ→ Bool):
  byte (zDi p n) i=if p i then 1 else 0:=by
 induction n with
 | zero=>lia
 | succ n ih=>
  rw [zDi,zAF]
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
  ·rw [zGX _ lt,ih lt,Nat.zero_or]
  ·have q:byte (zDi p i) i=0:=by
    rw [byte,Nat.shiftRight_eq_div_pow,pow_mul,show (2:ℕ)^9=512 from rfl,
     Nat.div_eq_of_lt (zIS _ _)]
   rw [q,Nat.or_zero,zCS _ le_rfl,Nat.sub_self]
   split <;> decide
def zF6 (p:ℕ→ Bool):=wide count (zEF 242 (zDi p 242) 16 6561)
theorem zNE (hi:i< count) (hh:h<9):
  bit (zF6 p) i h↔p (i%242)=true:=by
 rw [zF6,zHv hi hh,zI5 (by decide:0<242),
  zEO (by decide) (zIS _ _) hi,zL1 (Nat.mod_lt _ (by decide))]
 split <;> simp_all
def zDb (g:ℕ):=
 zAb.U.zBd (zAb.V.zBd (zAb.zBm &&& g))
def fee (g:ℕ) (r s c:ℤ):=byte g (zAb.cell 0 0 r s (-6+c))
variable {r s c x y u v:ℤ}
theorem zK6 (hc:zAx c) (pu:(u+c)%2=1) (pv:(v+c)%2=1)
  (g:ℕ) (r s:ℤ):
  byte g (zAb.cell u v r s (-6+c))≤ fee (zDb g) r s c:=by
 unfold zAx at hc
 have d:-8≤ -6+c∧-6+c≤8:=by lia
 have h:=(zAb.zBZ 0 r s _ d).zDl 0 u
  (zAb.V.zBd (zAb.zBm &&& g))
 have h':=(zAb.zBT u r s _ d).zDl 0 v (zAb.zBm &&& g)
 have k:byte (zAb.zBm &&& g) (zAb.cell u v r s (-6+c))=
   byte g (zAb.cell u v r s (-6+c)):=by
  rw [zAo,zAb.zGZ d (by lia) (by lia),
   Nat.and_comm 255,Axis.zA7]
 rw [← k]
 exact h'.trans h
def due (g:ℕ) (r s c:ℤ):=min (fee g r s c) (fee g r (-s) c)
inductive Way where
 | east | west | north | south
 deriving DecidableEq,Repr
def Way.a (w:Way) (r s:ℤ):=
 match w with
 | .east=>r
 | .west=> -r
 | .north=>s
 | .south=> -s
def Way.b (w:Way) (r s:ℤ):=match w with
 | .east | .west=>s
 | .north | .south=>r
def ok (g:ℕ) (w:Way) (m:ℕ) (i:ℕ):=
 let r:=((i%11:ℕ):ℤ)-5
 let s:=(i/11%11:ℕ)- (5:ℤ)
 decide (due g (w.a r s) (w.b r s) (i/121:ℕ)≤6*m)
theorem zKO (hc:zAx c) (g:ℕ) (w:Way) (m:ℕ):
  ok g w m (loc r s c x y u v%242)=true↔
   due g (w.a r s) (w.b r s) c≤6*m:=by
 have hr:=zAb.zAf 5 r (by decide)
 have hs:=zAb.zAf 5 s (by decide)
 unfold zAx at hc
 let k:=(clip 5 r+5).toNat+11*(clip 5 s+5).toNat+121*c.toNat
 have e:loc r s c x y u v%242=k:=by
  unfold loc zAy k
  lia
 have a:((k%11:ℕ):ℤ)-5=clip 5 r:=by unfold k;lia
 have b:((k/11%11:ℕ):ℤ)-5=clip 5 s:=by unfold k;lia
 have d:((k/121:ℕ):ℤ)=c:=by unfold k;lia
 have u1 (z:ℤ):clip 5 (clip 5 z)=clip 5 z:=by unfold clip;lia
 have u2 (z:ℤ):clip 5 (-clip 5 z)=clip 5 (-z):=by unfold clip;lia
 rw [ok,e]
 cases w <;> simp only [a,b,d,decide_eq_true_eq,due,fee,zAb.cell,Way.a,Way.b,u1,u2]
def lead (w:Way) (m:ℕ):=
 match w with
 | .east=>zB3 X (4-m)
 | .west=>zB3 X (4+m)
 | .north=>zB3 Y (4-m)
 | .south=>zB3 Y (4+m)
def ways:=[Way.east,.west,.north]
def zFH:=ways.flatMap fun w=> [2,3,4].map fun m:ℕ=>(w,m)
def zC2 (g:ℕ):=zFH.foldr
  (fun p z=>((lead p.1 p.2) &&& zF6 (ok g p.1 p.2)) ||| z) 0
theorem zFc {α:Type} (l:List α) (p:α→ ℕ) (i h:ℕ):
  bit (l.foldr (fun a z=>p a ||| z) 0) i h↔∃ t ∈ l,bit (p t) i h:=by
 induction l with
 | nil=>simp [bit]
 | cons a l ih=>rw [List.foldr_cons,bor,ih];simp
theorem zLy (hc:zAx c) (hh:h<9) (w:Way) {m:ℕ} (hm:2≤ m∧m≤4)
  (a:bit (lead w m) (loc r s c x y u v) h):w.a x y≤ -(m:ℤ):=by
 have dx:=(zCc hc r s y u v).addr _ (zAb.zAf 4 x (by decide)).1
  (zAb.zAf 4 x (by decide)).2
 have dy:=(zCd hc r s x u v).addr _ (zAb.zAf 4 y (by decide)).1
  (zAb.zAf 4 y (by decide)).2
 cases w <;> simp only [lead,loc] at a <;> simp only [Way.a]
 ·rw [zB8 dx.1 hh (by change _<9;lia),dx.2] at a
  unfold clip at a
  lia
 ·rw [zB8 dx.1 hh (by change _<9;lia),dx.2] at a
  unfold clip at a
  lia
 ·rw [zB8 dy.1 hh (by change _<9;lia),dy.2] at a
  unfold clip at a
  lia
 ·rw [zB8 dy.1 hh (by change _<9;lia),dy.2] at a
  unfold clip at a
  lia
theorem zKI (hc:zAx c) (hh:h<9) {g:ℕ}
  (a:bit (zC2 g) (loc r s c x y u v) h):
  ∃ w:Way,w≠ .south∧(due g (w.a r s) (w.b r s) c:ℤ)≤ -6*w.a x y:=by
 rw [zC2,zFc zFH (fun p=>lead p.1 p.2 &&& zF6 (ok g p.1 p.2))] at a
 obtain ⟨⟨w,m⟩,b,d⟩:=a
 have l:2≤ m∧m≤4:=by
  simp only [zFH,List.mem_flatMap,List.mem_map,Prod.mk.injEq,List.mem_cons,
   List.not_mem_nil,or_false] at b
  obtain ⟨_,_,z,hz,_,e⟩:=b
  lia
 have okW:w≠ .south:=by
  simp only [zFH,ways,List.mem_flatMap,List.mem_map,Prod.mk.injEq,List.mem_cons,
   List.not_mem_nil,or_false] at b
  grind
 rw [band,zNE (zDF hc _ _ _ _ _ _) hh,zKO hc] at d
 simp only at d
 have:=zLy hc hh w l d.1
 exact ⟨w,okW,by lia⟩
end KBNK.zAe
namespace KBNK.zAe
open zAn
open zAb (P moves zA2 zB0)
def inv (g:ℕ):=fill count 511 ^^^ g
def eqn (a:Axis) (z:ℤ):=zB3 a (z+(a.size/2:ℕ)).toNat
def knight (i j:ℤ):=eqn R i &&& eqn S j
def rayU (i j:ℤ):=eqn U (i+j)
def rayV (i j:ℤ):=eqn V (i-j)
def near (a:Axis) (i:ℤ):=eqn a (i-1) ||| eqn a i ||| eqn a (i+1)
def zHq (i j:ℤ):=near X i &&& near Y j
def zEM (i j:ℤ):=zB0 zA2 fun p=>knight (i+p.1) (j+p.2)
def zBr (a:Axis):=
 zB3 a 0 ||| zB3 a 8 |||
  (wide count (zAb.zBx a) ^^^ zB3 C 1)
def post:=inv (zHq 0 0 ||| knight 0 0 ||| (rayU 0 0 &&& rayV 0 0))
def base (g:ℕ):=post &&& zBr U &&& zBr V &&& inv (zC2 g)
def zDM (i j:ℤ) (g:ℕ):=
 if (i+j)%2=0 then g else
  ((g >>> (9*121)) &&& zB3 C 0) ||| ((g<<<(9*121)) &&& zB3 C 1)
def zFR (i j:ℤ) (g:ℕ):=
 zBy R (-i) (zBy S (-j) (zBy X (-i) (zBy Y (-j)
  (zBy U (-i-j) (zBy V (j-i) (zDM i j g))))))
abbrev Rows:=ℤ→ ℕ
def seat (a _b:ℤ):=(a+4).toNat
def Box (a b:ℤ):=-4≤ a∧a≤4∧-3≤ b∧b≤3
instance {a b:ℤ}:Decidable (Box a b):=by unfold Box;infer_instance
def zEJ (i:ℤ):=if i=0 then 511 else if i=1 then 255 else 510
def zGf (i:ℤ) (g:ℕ):=
 if i<0 then g<<< i.natAbs else g >>> i.toNat
def edge (i j:ℤ) (a:ℕ) (g:Rows) (b:ℤ):=
 let ok:=fill count (zEJ i)
 if -3≤ b+j∧b+j≤3 then
  (zGf i (g (b+j)) &&& ok) ||| (a &&& inv ok)
 else a
def zFh (a:ℕ) (g:Rows) (b:ℤ) (p:P):=
 let i:=p.1
 let j:=p.2
 zHq i j ||| zEM i j ||| (rayU i j ^^^ rayV i j) |||
  (inv (knight i j ||| (rayU i j &&& rayV i j)) &&& zFR i j (edge i j a g b))
def zDa (a:ℕ) (g:Rows) (b:ℤ):=
 post &&& moves.foldr (fun p z=>zFh a g b p &&& z) (fill count 511)
def zBw (g:ℕ):=
 (zB0 moves fun p=>zBy X p.1 (zBy Y p.2 g)) |||
 (zB0 zA2 fun p=>zBy R p.1 (zBy S p.2 g)) ||| zBd U g ||| zBd V g
def rise (a:ℕ) (g:Rows) (b:ℤ):=a &&& zBw (zDa a g b)
end KBNK.zAe
namespace KBNK.zAe
open zAn
open zAb (moves zA2 zB0)
abbrev zF4:=19602
abbrev Deck:=Array ℕ
def full:=fill zF4 511
def part (a i:ℕ):=(a >>> ((9*zF4)*i)) &&& full
structure zJM where
 act:ℤ→ ℕ→ ℕ
 tag:Unit
def zEk (a:Axis) (j:ℕ):=
 zB3 {a with blocks:=a.blocks/81} j
def xy (a:Axis) (i:ℤ):=zEk a (i+(a.size/2:ℕ)).toNat
def zGS (i j:ℤ):=xy R i &&& xy S j
def zJC (i j:ℤ):=
 let side (a:Axis) (d:ℤ):=xy a (d-1) ||| xy a d ||| xy a (d+1)
 side X i &&& side Y j
def mv (a:Axis):zJM:=
 let l:=zEk a 0
 let h:=zEk a (a.size-1)
 let ed:=l ||| h
 let s:=9*a.stride
 let neg:=full ^^^ l
 let pos:=full ^^^ h
 ⟨fun d z=>
  if d=0 then z else
  let up:=0<d
  let m:=if up then pos else neg
  let r (x:ℕ):=((if up then x >>> s else x<<< s) &&& m) ||| (x &&& ed)
  if d.natAbs=1 then r z else r (r z),()⟩
def zJn (k:ℕ) (i:ℤ):=
 let z:=min 8 ((k:ℤ)+i).toNat
 if k=0 then List.range (z+1) else if k=8 then List.range' z (9-z) else [z]
def square (g:Deck) (i:ℕ):=g[i]?.getD 0
structure Pass where
 op:Array Deck→ ℕ→ Deck×Deck×Deck
 tag:Unit
def zOe (a:Deck) (x y r s:ℤ→ ℕ→ ℕ):Pass:=
 let c0:=zEk C 0
 let c1:=zEk C 1
 let mask:=full ^^^ (zJC 0 0 ||| zGS 0 0)
 let arms (f:ℤ→ ℕ→ ℕ) (d:ℤ) (z:ℕ):=f d z ||| f (-d) z
 let W (z:ℕ):=
  let q:=arms y 1 z
  q ||| arms x 1 (z ||| q) ||| arms r 1 (arms s 2 z) ||| arms r 2 (arms s 1 z)
 let facts:=moves.map fun p=>
  let i:=p.1
  let j:=p.2
  let E:=fill zF4 (zEJ i)
  let m:=zJC i j ||| zB0 zA2 (fun p=>zGS (i+p.1) (j+p.2))
  let n:=full ^^^ zGS i j
  (fun (k:ℕ)=>
   let u:=k%9
   let v:=k/9
   let ds:=(zJn u (-i-j)).flatMap fun t=>(zJn v (j-i)).map fun l=>t+9*l
   let pick (g:Deck):=ds.foldl (fun z l=>z ||| square g l) 0
   let b:=pick a &&& (full ^^^ E)
   let left:=u==(i+j+4).toNat
   let right:=v==(i-j+4).toNat
   (fun (g:Array Deck) (h:ℕ) (w:ℕ)=>
    if w==0 || left !=right then w else if left then w &&& m else
    let z:=pick (g[((h:ℤ)+j).toNat]?.getD a)
    let z:=(zGf i z &&& E) ||| b
    let z:=if (i+j)%2=0 then z else ((z >>> 1089) &&& c0) ||| ((z<<<1089) &&& c1)
    w &&& (m ||| (n &&& r (-i) (s (-j) (x (-i) (y (-j) z)))))
   ,()),())
 let ks:=List.range 81
 let ops:=ks.map fun k=>facts.map fun f=>f.1 k
 ⟨fun (g:Array Deck) (h:ℕ)=>
  let applyAll (w:ℕ) (f:(Array Deck→ ℕ→ ℕ→ ℕ)×Unit):=f.1 g h w
  let zFw:=(ops.mapIdx fun k fs=>
   let t:=(fs.drop 4).foldl applyAll full
   (t,if k=40 then 0 else (fs.take 4).foldl applyAll (t &&& mask))).toArray
  let bad:=zFw.map Prod.snd
  let rays (b d:ℕ):=(List.range 9).foldl (fun w k=>w ||| square bad (b+d*k)) 0
  let rows:=((List.range 9).map fun j=>rays (j*9) 1).toArray
  let cols:=((List.range 9).map fun j=>rays j 9).toArray
  let next:=(ks.map fun k=>
   let m:=square a k
   if m==0 then 0 else
    let z:=square bad k
    m &&& (square rows (k/9) ||| square cols (k%9) ||| (if z==0 then 0 else W z))).toArray
  (next,zFw.map Prod.fst,bad),()⟩
def zGR (b:Deck):=b.foldr (fun z w=>z ||| (w<<<(9*zF4))) 0
def zKb (a:ℕ):List ℕ×List ℕ×List ℕ:=Id.run do
 let as:=((List.range 81).map (part a)).toArray
 let step:=(zOe as (mv X).act (mv Y).act (mv R).act (mv S).act).op
 let mut g:=Array.replicate 7 (Array.replicate 81 0)
 let run (v:Array Deck):=
  let ranks:=#[as]++v
  let jobs:=(List.range 7).map fun k=>Task.spawn fun _=>step ranks (k+1)
  jobs.map Task.get
 for _ in [:65] do
  let h:=((run g).map Prod.fst).toArray
  if h==g then break
  g:=h
 let cuts:=run g
 return (g.toList.map zGR,cuts.map (fun x=>zGR x.2.1),cuts.map fun x=>zGR x.2.2)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 200000000 in
def zFb:ℕ×List ℕ×List ℕ×List ℕ:=eval%
 let a:=base (zDb zAb.zBO)
 (a,zKb a)
def zBA:=zFb.1
def rows (b:ℤ):ℕ:=zFb.2.1[(b+3).toNat]?.getD 0
def zAK (b:ℤ) (ps:List zAb.P) (z:ℕ):=
 ps.foldr (fun p w=>zFh zBA rows b p &&& w) z
def zCT (b:ℤ):=zAK b (moves.drop 4) (fill count 511)
def zCO (b:ℤ) (z:ℕ):=post &&& zAK b (moves.take 4) z
theorem zFw (b:ℤ):zDa zBA rows b=zCO b (zCT b):=by
 unfold zDa zCO zCT zAK
 rw [← List.foldr_append,List.take_append_drop]
def zBY (b:ℤ):=zFb.2.2.1[(b+3).toNat]?.getD 0
def zBX (b:ℤ):=zFb.2.2.2[(b+3).toNat]?.getD 0
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
mutual
theorem zKt:base (zDb zAb.zBO)=zBA:=by decide+kernel
theorem zKu:rows 0 &&& fill count 16=0:=by decide+kernel
theorem zN1:zCT (-3)=zBY (-3):=by decide+kernel
theorem zN2:zCT (-2)=zBY (-2):=by decide+kernel
theorem zN3:zCT (-1)=zBY (-1):=by decide+kernel
theorem zN4:zCT (0)=zBY (0):=by decide+kernel
theorem zN5:zCT (1)=zBY (1):=by decide+kernel
theorem zN6:zCT (2)=zBY (2):=by decide+kernel
theorem zN7:zCT (3)=zBY (3):=by decide+kernel
theorem zNN:zCO (-3) (zBY (-3))=zBX (-3):=by decide+kernel
theorem zNO:zCO (-2) (zBY (-2))=zBX (-2):=by decide+kernel
theorem zNP:zCO (-1) (zBY (-1))=zBX (-1):=by decide+kernel
theorem zNQ:zCO (0) (zBY (0))=zBX (0):=by decide+kernel
theorem zNR:zCO (1) (zBY (1))=zBX (1):=by decide+kernel
theorem zNS:zCO (2) (zBY (2))=zBX (2):=by decide+kernel
theorem zNT:zCO (3) (zBY (3))=zBX (3):=by decide+kernel
end
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
mutual
theorem zNU:zBA &&& zBw (zBX (-3))=rows (-3):=by decide+kernel
theorem zNV:zBA &&& zBw (zBX (-2))=rows (-2):=by decide+kernel
theorem zNW:zBA &&& zBw (zBX (-1))=rows (-1):=by decide+kernel
theorem zNX:zBA &&& zBw (zBX (0))=rows (0):=by decide+kernel
theorem zNY:zBA &&& zBw (zBX (1))=rows (1):=by decide+kernel
theorem zNZ:zBA &&& zBw (zBX (2))=rows (2):=by decide+kernel
theorem zN0:zBA &&& zBw (zBX (3))=rows (3):=by decide+kernel
end
theorem zDy {b:ℤ} (t:zCT b=zBY b)
  (h:zCO b (zBY b)=zBX b)
  (k:zBA &&& zBw (zBX b)=rows b):rise zBA rows b=rows b:=by
 rw [rise,zFw,t,h,k]
theorem zKm:rise zBA rows (-3)=rows (-3):=zDy zN1 zNN zNU
theorem zKn:rise zBA rows (-2)=rows (-2):=zDy zN2 zNO zNV
theorem zKo:rise zBA rows (-1)=rows (-1):=zDy zN3 zNP zNW
theorem zKp:rise zBA rows (0)=rows (0):=zDy zN4 zNQ zNX
theorem zKq:rise zBA rows (1)=rows (1):=zDy zN5 zNR zNY
theorem zKr:rise zBA rows (2)=rows (2):=zDy zN6 zNS zNZ
theorem zKs:rise zBA rows (3)=rows (3):=zDy zN7 zNT zN0
end KBNK.zAe
namespace KBNK.zAg
open zAn
open zAb (P moves zB0 zBx)
abbrev n:=347802
def U:Axis:=⟨1,13,26754⟩
def V:Axis:=⟨13,13,2058⟩
def X:Axis:=⟨169,7,294⟩
def Y:Axis:=⟨1183,7,42⟩
def D:Axis:=⟨8281,6,7⟩
def H:Axis:=⟨49686,7,1⟩
def inv (w:ℕ):=fill n 255 ^^^ w
def ok (a:Axis):=a.mask 0 ||| a.mask 12 ||| inv (zBx D ^^^ zBx a)
def zH2:=ok U &&& ok V
def near (a:Axis) (i:ℤ):=
 a.mask (i+2).toNat ||| a.mask (i+3).toNat ||| a.mask (i+4).toNat
def atB (i j:ℤ):=U.mask (i+j+6).toNat &&& V.mask (i-j+6).toNat
def zEh (i j:ℤ):=near X i &&& near Y j
def hit (p:P):=atB p.1 p.2 &&& inv (zEh p.1 p.2)
def zFe (p:P):=zEh p.1 p.2 ||| U.mask (p.1+p.2+6).toNat ||| V.mask (p.1-p.2+6).toNat
def zIs:=(List.range 5).flatMap fun i=>(List.range 5).map fun j=>
 ((i:ℤ)-2,(j:ℤ)-2)
def zGy:=zB0 zIs fun p=>
 X.mask (p.1+3).toNat &&& Y.mask (p.2+3).toNat &&& atB p.1 p.2
def zC0:=zH2 &&& inv (zEh 0 0 ||| zGy ||| zB0 moves hit)
def fail:=fill n 124
def base:=fill n 64
def shift (a:Axis) (i:ℤ) (g:ℕ):=
 if i=0 then g else
 if i=1 then mux n (a.mask (a.size-1)) fail (g >>> (9*a.stride)) else
 if i=-1 then mux n (a.mask 0) fail (g<<<(9*a.stride)) else
 if i=2 then mux n (a.mask (a.size-1) ||| a.mask (a.size-2)) fail (g >>> (9*(2*a.stride))) else
 mux n (a.mask 0 ||| a.mask 1) fail (g<<<(9*(2*a.stride)))
def move (g:ℕ) (p:P):=
 let i:=p.1
 let j:=p.2
 let z:=X.walk (-i) (Y.walk (-j) (U.walk (-i-j) (V.walk (j-i) g)))
 mux n (zFe p) fail (shift H j (shift D (i-j) z))
def zBj (g:ℕ):=
 zC0 &&& moves.foldr (fun p z=>zAY n (move g p) z) fail
def zIA:=X.mask 0 ||| X.mask 1
def zF8:=Y.mask 5 ||| Y.mask 6
def zDX:=X.mask 5 ||| X.mask 6 ||| Y.mask 0 ||| Y.mask 1
def zI7:=D.mask 1 ||| D.mask 3
def zCk:=zI7 &&& zF8
def done:=zDX ||| ((D.mask 0 ||| D.mask 1 ||| D.mask 2 ||| D.mask 3) &&& zIA)
def zCm (f a:ℕ):=
 let k:=moves.foldr (fun p z=>zAl n (X.walk p.1 (Y.walk p.2 a)) z) 0
 zAl n k (zAl n (zBu n a (fill n f)) (zAl n (U.zBd a) (V.zBd a)))
def zD7 (g:ℕ):=
 zAl n g (inv (done ||| zCk) &&& zAY n fail (zCm 1 (zBj g)))
def zCR (rate g:ℕ):=
 let low:=H.mask 0 ||| H.mask 1 ||| H.mask 2
 let height:=(H.mask 0 &&& fill n (3*rate)) ||| (H.mask 1 &&& fill n (2*rate)) |||
  (H.mask 2 &&& fill n rate)
 let q:=mux n (D.mask 1) (g >>> (9*(2*D.stride))) g
 let r:=mux n (H.mask 0) (q >>> (9*(3*H.stride)))
  (mux n (H.mask 1) (q >>> (9*(2*H.stride))) (q >>> (9*H.stride)))
 mux n (zCk &&& low) (zBu n r height) fail
def zDe (stop rate g need:ℕ):=
 let zAk:=mux n (zBW n need fail) fail (diff n (zAl n base need) (fill n 4))
 let req:=if rate=0 then zAk else zAY n zAk (zCR rate g)
 let keep:=mux n (zBW n stop fail) fail req
 zAl n g (inv done &&& keep)
def zKS (stop rate f g:ℕ):=zDe stop rate g (zCm f (zBj g))
end KBNK.zAg
namespace KBNK.zAg
open zAn
open zAb (moves P)
variable {i s g f r:ℕ}
def zAV (g:ℕ):=zAl n base g==g && zAl n g fail==fail
def zCa:=D.mask 3 &&& H.mask 3 &&& zF8
def zAw (s r f g:ℕ):=zAV g && zKS s r f g==g &&
 zAl n (zCa &&& g) (fill n 108)==fill n 108
theorem zMU (v:zAV g=true) (hi:i< n):
  64≤ byte g i∧byte g i≤124:=by
 simp only [zAV,Bool.and_eq_true,beq_iff_eq] at v
 have a:=congrArg (fun z=>byte z i) v.1
 have b:=congrArg (fun z=>byte z i) v.2
 simp only [zAC hi,base,fail,zAi hi (by decide:64<256),
  zAi hi (by decide:124<256)] at a b
 exact ⟨(le_max_left _ _).trans_eq a,(le_max_left _ _).trans_eq b⟩
theorem zNB (a:zAw s r f g=true) (hi:i< n)
  (m:byte zCa i=255):byte g i≤108:=by
 simp only [zAw,Bool.and_eq_true,beq_iff_eq] at a
 have b:=congrArg (fun z=>byte z i) a.2
 simp only [zAC hi,zAo,m,Nat.and_comm 255,Axis.zA7,zAi hi (by decide:108<256)] at b
 exact (le_max_left _ _).trans_eq b
theorem zNA (hi:i< n) (a:zD7 s=s)
  (hs:byte s i<124) (m:byte (done ||| zCk) i=0):
  byte (zCm 1 (zBj s)) i≤ byte s i:=by
 have w:=congrArg (fun z=>byte z i) a
 simp only [zD7,zAC hi,zAo,inv,zBB,m,Nat.xor_zero,zAi hi (by decide:255<256),
  Nat.and_comm 255,Axis.zA7] at w
 rw [zBL hi,fail,zAi hi (by decide)] at w
 exact (min_le_iff.mp ((le_max_right _ _).trans_eq w)).resolve_left hs.not_ge
theorem zDB (hi:i< n) {v m:ℕ} (hm:m<124)
  (b:byte (mux n (zBW n v fail) fail
   (diff n (zAl n base v) (fill n 4))) i≤ m):
  byte v i<124∧byte v i≤ m+4:=by
 rw [zDK hi (zDE hi v fail),fail,zAi hi (by decide)] at b
 split at b
 ·lia
 rw [← low,zFp hi,zAC hi,base,zAi hi (by decide),zAi hi (by decide)] at b
 lia
theorem zId (hi:i< n) (a:zAw s r f g=true)
  (hg:byte g i<124) (m:byte done i=0):
  byte s i<124∧((byte (zCm f (zBj g)) i<124∧
   byte (zCm f (zBj g)) i≤ byte g i+4)∨
   (0< r∧byte (zCR r g) i≤ byte g i)):=by
 simp only [zAw,Bool.and_eq_true,beq_iff_eq] at a
 have w:=congrArg (fun z=>byte z i) a.1.2
 let v:=zCm f (zBj g)
 let u:=mux n (zBW n v fail) fail (diff n (zAl n base v) (fill n 4))
 let q:=if r=0 then u else zAY n u (zCR r g)
 change byte (zAl n g (inv done &&& mux n (zBW n s fail) fail q)) i=byte g i at w
 rw [zAC hi,zAo,inv,zBB,m,Nat.xor_zero,zAi hi (by decide),
  Nat.and_comm 255,Axis.zA7,zDK hi (zDE hi s fail),fail,zAi hi (by decide)] at w
 have z:=(le_max_right _ _).trans_eq w
 split at z
 ·lia
 refine ⟨by lia,?_⟩
 unfold q at z
 split at z
 ·exact Or.inl (zDB hi hg z)
 rw [zBL hi,min_le_iff] at z
 exact z.imp (zDB hi hg) (fun h=>⟨by lia,h⟩)
theorem cap (hi:i< n) (l:List P):
  byte (l.foldr (fun p r=>zAY n (move g p) r) fail) i≤124:=by
 induction l with
 | nil=>rw [List.foldr_nil,fail,zAi hi (by decide)]
 | cons q l ih=>
  rw [List.foldr_cons,zBL hi]
  exact (min_le_right _ _).trans ih
theorem zGv (hi:i< n) (hf:f≤20):
  let a:=zBj g
  let c:=byte (zCm f a) i
  byte a i+f≤ c∧byte (U.zBd a) i≤ c∧byte (V.zBd a) i≤ c∧
   ∀ p ∈ moves,byte (X.walk p.1 (Y.walk p.2 a)) i≤ c:=by
 let a:=zBj g
 have lowCost:byte a i≤124:=by
  unfold a zBj
  rw [zAo]
  exact le_trans Nat.and_le_right (cap hi moves)
 have eq:byte (zBu n a (fill n f)) i=byte a i+f:=by
  rw [← low,zCJ hi,zAi hi (by lia),Nat.mod_eq_of_lt (by lia)]
 let l (p:P):=X.walk p.1 (Y.walk p.2 a)
 let t:=moves.foldr (fun p z=>zAl n (l p) z) 0
 have z:byte (zAl n t (zAl n (zBu n a (fill n f))
   (zAl n (U.zBd a) (V.zBd a)))) i≤ byte (zCm f a) i:=le_rfl
 rw [zAC hi,max_le_iff,zAC hi,eq,max_le_iff,zAC hi,max_le_iff] at z
 refine ⟨z.2.1,z.2.2.1,z.2.2.2,?_⟩
 intro p hp
 suffices ∀ L:List P,p ∈ L→
   byte (l p) i≤ byte (L.foldr (fun q z=>zAl n (l q) z) 0) i from
  (this _ hp).trans z.1
 intro L mem
 induction L with
 | nil=>contradiction
 | cons q L ih=>
  rw [List.foldr_cons,zAC hi]
  rcases List.mem_cons.mp mem with rfl|a
  ·exact le_max_left _ _
  ·exact le_max_of_le_right (ih a)
theorem zK2 (hi:i< n) {m:ℕ} (hm:m<124) (l:List P)
  (h:byte (l.foldr (fun p z=>zAY n (move g p) z) fail) i≤ m):
  ∃ p ∈ l,byte (move g p) i≤ m:=by
 induction l with
 | nil=>rw [List.foldr_nil,fail,zAi hi (by decide)] at h;lia
 | cons p l ih=>
  rw [List.foldr_cons,zBL hi,min_le_iff] at h
  rcases h with r|r
  ·exact ⟨p,List.mem_cons_self,r⟩
  obtain ⟨q,hq,b⟩:=ih r
  exact ⟨q,List.mem_cons_of_mem _ hq,b⟩
end KBNK.zAg
namespace KBNK.zAg
open zAn
open zAb (moves)
def zCC (x y:ℕ):=
 let h:=fill n 256
 let t:=((x ||| h)- y) &&& h
 ((t-(t >>> 8)) &&& (x ^^^ y)) ^^^ y
def zD4 (a:Axis):(ℤ→ ℕ→ ℕ)×Unit:=
 let bot:=a.mask 0
 let top:=a.mask (a.size-1)
 let edges:=bot ||| top
 let up:=inv top
 let dn:=inv bot
 let b:=9*a.stride
 let f:=fun x=>zCC ((x >>> b) &&& up) (x &&& edges)
 let g:=fun x=>zCC ((x<<< b) &&& dn) (x &&& edges)
 (fun i=>match i with
  | 0=>id
  | 1=>f
  | -1=>g
  | 2=>f ∘ f
  | _=>g ∘ g,())
def zEM:=moves.map fun p=>
 let i:=p.1
 let j:=p.2
 let m:=zFe p ||| zBW n (shift H j (shift D (i-j) 0)) fail
 let u:=(zD4 U).1 (-i-j)
 let v:=(zD4 V).1 (j-i)
 let x:=(zD4 X).1 (-i)
 let y:=(zD4 Y).1 (-j)
 let d:=9*((H.stride:ℤ)*j+(D.stride:ℤ)*(i-j))
 let zBr:=inv m
 fun g=>
  let z:=x (y (u (v g)))
  let z:=if d ≥ 0 then z >>> d.toNat else z<<<(-d).toNat
  m ||| (zBr &&& z)
def zHF (g:ℕ):=
 zC0 &&& zEM.foldl (fun z f=>zAY n (f g) z) fail
def zI2 (a:Axis) (x:ℕ):=
 let d:=9*a.stride
 let y:=zCC x (x >>> d)
 let y:=zCC y (y >>> (2*d))
 let y:=zCC y (y >>> (4*d))
 let y:=zCC y (y >>> (5*d)) &&& a.mask 0
 let y:=y ||| (y<<< d)
 let y:=y ||| (y<<<(2*d))
 let y:=y ||| (y<<<(4*d))
 y ||| (y<<<(5*d))
def zIV (f a:ℕ):=
 let k:=moves.foldr (fun p z=>zCC ((zD4 X).1 p.1 ((zD4 Y).1 p.2 a)) z) 0
 zCC k (zCC (zBu n a (fill n f)) (zCC (zI2 U a) (zI2 V a)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
noncomputable def zFM:ℕ×ℕ×ℕ×ℕ:=eval%
 let hold:=fun g=>zCC g (inv (done ||| zCk) &&& zAY n fail (zIV 1 (zHF g)))
 let s:=(hold^[17]) base
 let run:=fun r f g=>zDe s r g (zIV f (zHF g))
 (s,((run 0 12)^[9]) base,((run 6 20)^[34]) base,((run 12 16)^[40]) base)
noncomputable def zC8:=zFM.1
noncomputable def zC7:=zFM.2.1
noncomputable def zIF:=zFM.2.2.1
noncomputable def slow:=zFM.2.2.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
mutual
theorem zHh:zAV zC8=true∧zD7 zC8=zC8:=by decide+kernel
theorem zNG:zAw zC8 0 12 zC7=true:=by decide+kernel
theorem zLK:zAw zC8 6 20 zIF=true:=by decide+kernel
theorem zNw:zAw zC8 12 16 slow=true:=by decide+kernel
end
end KBNK.zAg
namespace KBNK
def zAh (t:ℕ):=(2*t) ^ 9
def half (t:ℕ):=t*zAh t
def side (t:ℕ):=2*half t
theorem zAR {t:ℕ} (ht:1000000≤ t):
  1≤ zAh t∧1000000*zAh t≤ half t∧t≤ half t:=by
 have h:1≤ zAh t:=Nat.one_le_pow _ _ (by lia)
 exact ⟨h,Nat.mul_le_mul_right _ ht,Nat.le_mul_of_pos_right _ h⟩
structure zCH (n:ℕ) where
 p:ℕ
 h:ℕ
 west:10≤ p
 east:p< n
 north:h+25< n
def zDk (t:ℕ) (ht:1000000≤ t):zCH (side t) where
 p:=half t+3*zAh t
 h:=half t-60*zAh t
 west:=by have:=zAR ht;lia
 east:=by have:=zAR ht;unfold side;lia
 north:=by have:=zAR ht;unfold side;lia
namespace zCH
variable {n:ℕ} (s:zCH n)
def start:Position n:=
 have:=s.west
 have:=s.east
 have:=s.north
 ⟨(⟨s.p-3,by lia⟩,⟨s.h+2,by lia⟩),
  (⟨s.p,by lia⟩,⟨s.h,by lia⟩),
  some (⟨s.p-1,by lia⟩,⟨s.h,by lia⟩),
  some (⟨s.p-10,by lia⟩,⟨s.h+25,by lia⟩)⟩
def zBK:Position n:=
 have:=s.west
 have:=s.east
 have:=s.north
 { s.start with whiteKing:=(⟨s.p-2,by lia⟩,⟨s.h+1,by lia⟩) }
theorem zCa:s.start.legal∧¬ s.start.blackInCheck:=by
 have:=s.west
 simp [start,Position.legal,Position.blackInCheck,knightStep,bishopStep,
  kingStep,distance,Fin.ext_iff]
 lia
theorem first:whiteMove s.start s.zBK:=by
 have:=s.west
 refine ⟨?_,rfl,Or.inl ⟨?_,rfl,rfl⟩⟩
 ·simp [Position.legal,zBK,start,kingStep,distance,Fin.ext_iff]
  lia
 ·simp [zBK,start,kingStep,distance,Fin.ext_iff]
  lia
def zFU (z:Square n):Prop:=
 (z.1.val=s.p+1∧distance s.h z.2≤1)∨
 (z.1.val+1=s.p∧z.2.val+1=s.h)
theorem zBk (he:s.p+1< n):∃ r,blackMove s.zBK r:=by
 have:=s.west
 have:=s.north
 let z:Square n:=(⟨s.p+1,he⟩,⟨s.h,by lia⟩)
 refine ⟨_,zA5 s.first.1 (z:=z) ?_ ?_ ?_⟩
 ·simp [kingStep,start,zBK,z,Fin.ext_iff,distance]
 ·simp [zBp,start,zBK,z,distance]
  lia
 ·rintro (⟨b,hb,_,eq,_⟩|⟨k,hk,att⟩)
  ·have e:=zBU hb
   simp only [zBK,start,Option.some.injEq] at e
   subst b
   simp [zAk,z,distance] at eq
   lia
  ·have e:=zBU hk
   simp only [zBK,start,Option.some.injEq] at e
   subst k
   simp [knightStep,zAk,z,distance] at att
theorem zKw {r:Position n} (b:blackMove s.zBK r):
  s.zFU r.blackKing∧r={s.zBK with blackKing:=r.blackKing}:=by
 have:=s.west
 obtain ⟨l,k,m,bh,nh,c⟩:=b
 have f:=zDS l
 rw [k] at f
 have moved:=m.1
 rw [Ne,Prod.ext_iff,Fin.ext_iff,Fin.ext_iff] at moved
 simp only [kingStep,zBK,start,zBp,distance] at f m moved
 have bb:r.bishop=s.zBK.bishop:=by
  rw [bh,if_neg]
  simp [zBK,start,Prod.ext_iff,Fin.ext_iff]
  lia
 have nn:r.knight=s.zBK.knight:=by
  rw [nh,if_neg]
  simp [zBK,start,Prod.ext_iff,Fin.ext_iff]
  lia
 refine ⟨?_,by cases r;simp_all only⟩
 unfold zFU distance
 by_contra bad
 apply c
 left
 refine ⟨_,bb,?_,?_,?_⟩
 ·simp [Prod.ext_iff,Fin.ext_iff]
  lia
 ·simp only [distance]
  lia
 ·intro u hu
  simp only [between] at hu
  lia
def Won:Prop:=
 ∀ z,s.zFU z→ ∃ m,matesWithin m {s.zBK with blackKing:=z}
end zCH
variable {n:ℕ}
theorem positions (n:ℕ):Finite (Position n):=by
 apply Finite.of_injective (fun p:Position n=>
  (p.whiteKing,p.blackKing,p.bishop,p.knight))
 intro p q h
 cases p
 cases q
 simp_all
theorem zBb {m k:ℕ} {p:Position n} (h:matesWithin m p) (le:m≤ k):
  matesWithin k p:=by
 induction m generalizing p k with
 | zero=>simp [matesWithin] at h
 | succ m ih=>
  cases k with
  | zero=>lia
  | succ k=>
   obtain ⟨q,hq,hq'⟩:=h
   refine ⟨q,hq,hq'.imp_right fun ⟨hex,hr⟩=>⟨hex,?_⟩⟩
   exact fun r b=>ih (hr r b) (by lia)
theorem zCH.win {s:zCH n} (he:s.p+1< n) (hw:s.Won):
  ∃ m,matesWithin m s.start:=by
 classical
 let:=positions n
 have all:∀ r,blackMove s.zBK r→ ∃ m,matesWithin m r:=by
  intro r b
  obtain ⟨z,e⟩:=s.zKw b
  exact e.symm ▸ hw r.blackKing z
 let f (r:Position n):=if b:blackMove s.zBK r then Nat.find (all r b) else 0
 obtain ⟨k,hk⟩:=(Set.finite_range f).bddAbove
 refine ⟨k+1,s.zBK,s.first,Or.inr ⟨s.zBk he,fun r b=> ?_⟩⟩
 have h:f r≤ k:=hk (Set.mem_range_self r)
 simp only [f,dif_pos b] at h
 exact zBb (Nat.find_spec (all r b)) h
theorem zKC {s:zCH n} (he:Even n) (hw:∃ m,matesWithin m s.start):
  matesWithin (longestMate n) s.start:=by
 classical
 let:=positions n
 let f (p:Position n):=if w:∃ m,matesWithin m p then Nat.find w else 0
 apply zBb (Nat.find_spec hw)
 unfold longestMate
 apply le_csSup
 ·apply (Set.finite_range f).bddAbove.mono
  rintro m ⟨p,_,_,_,_,hm⟩
  have w:∃ k,matesWithin k p:=⟨m,hm.1⟩
  refine ⟨p,?_⟩
  simp only [f,dif_pos w]
  exact le_antisymm (Nat.find_min' w hm.1) (hm.2 (Nat.find_spec w))
 ·refine ⟨s.start,s.zCa.1,s.zCa.2,rfl,?_,
   Nat.find_spec hw,fun _ h=>Nat.find_min' hw h⟩
  exact ⟨_,rfl,fun ho=>False.elim (Nat.not_even_iff_odd.mpr ho he)⟩
end KBNK
namespace KBNK.zA0
abbrev V:=ℤ×ℤ
def fits (n:ℕ) (x:V):=0≤ x.1∧x.1< n∧0≤ x.2∧x.2< n
def step (p q:V):=p≠q∧ |p.1-q.1|≤1∧ |p.2-q.2|≤1
def far (p q:V):=1< |p.1-q.1|∨1< |p.2-q.2|
def leap (p q:V):=
 (|p.1-q.1|=1∧ |p.2-q.2|=2)∨(|p.1-q.1|=2∧ |p.2-q.2|=1)
def diag (p q:V):= |p.1-q.1|= |p.2-q.2|
def zAP (p x q:V):=
 min p.1 q.1< x.1∧x.1< max p.1 q.1∧
 min p.2 q.2< x.2∧x.2< max p.2 q.2∧diag p x
def line (b k s p:V):=b≠p∧diag b p∧¬ zAP b k p∧¬ zAP b s p
def zAw (k b s p:V):=line b k s p∨leap s p
def zBk (n:ℕ) (k b s p q:V):=
 fits n q∧step p q∧far k q∧¬ zAw k b s q
def zB1 (n:ℕ) (k b s p:V):=
 fits n k∧fits n b∧fits n s∧far k p∧
 b≠k∧b≠p∧s≠b∧s≠k∧s≠p
def move (k b s p K B S:V):=
 (step k K∧B=b∧S=s)∨
 (K=k∧S=s∧line b k s B∧¬ zAP b p B)∨
 (K=k∧B=b∧leap s S)
variable {n:ℕ}
def xy (p:Square n):V:=((n:ℤ)-1-p.1.val,p.2.val)
theorem zAW (p:Square n):fits n (xy p):=by
 simp only [fits,xy]
 omega
theorem zFV {p} (a:fits n p):∃ x:Square n,xy x=p:=by
 unfold fits at a
 refine ⟨(⟨((n:ℤ)-1-p.1).toNat,by lia⟩,⟨p.2.toNat,by lia⟩),?_⟩
 simp only [xy,Prod.ext_iff]
 lia
variable {x y z:Square n}
theorem inj:xy x=xy y↔x=y:=by
 simp only [xy,Prod.ext_iff,Fin.ext_iff]
 lia
theorem king:step (xy x) (xy y)↔kingStep x y:=by
 simp only [step,Ne,xy,kingStep,distance,abs_eq_max_neg,Prod.ext_iff,Fin.ext_iff]
 omega
theorem gap:far (xy x) (xy y)↔zBp x y:=by
 simp only [far,xy,zBp,distance,abs_eq_max_neg]
 omega
theorem knight:leap (xy x) (xy y)↔knightStep x y:=by
 simp only [leap,xy,knightStep,distance,abs_eq_max_neg]
 omega
theorem zJj:diag (xy x) (xy y)↔distance x.1 y.1=distance x.2 y.2:=by
 simp only [diag,xy,distance,abs_eq_max_neg]
 omega
theorem zNH:zAP (xy x) (xy z) (xy y)↔
  between x.1 z.1 y.1∧between x.2 z.2 y.2∧distance x.1 z.1=distance x.2 z.2:=by
 rw [zAP,zJj]
 simp only [xy,between]
 omega
theorem ray {obs:Square n→ Prop}:
  bishopStep x y obs↔xy x≠xy y∧diag (xy x) (xy y)∧
   ∀ z,obs z→ ¬ zAP (xy x) (xy z) (xy y):=by
 simp only [bishopStep,Ne,inj,zJj,zNH]
 grind
def zBE (k b s p:Square n):Position n:=⟨k,p,some b,some s⟩
variable {k b s p K B S:Square n}
theorem legal (f:zB1 n (xy k) (xy b) (xy s) (xy p)):
  (zBE k b s p).legal:=by
 simp only [zB1,gap,Ne,inj] at f
 obtain ⟨_,_,_,a,c,d,e,g,h⟩:=f
 simp only [zBE,Position.legal,Option.some.injEq,forall_eq']
 refine ⟨?_,?_,⟨c,d,fun eq=>e (Option.some.inj eq)⟩,g,h⟩
 ·intro u
  subst p
  simp [zBp,distance] at a
 ·unfold zBp at a
  unfold kingStep
  lia
theorem play (f:zB1 n (xy K) (xy B) (xy S) (xy p))
  (m:move (xy k) (xy b) (xy s) (xy p) (xy K) (xy B) (xy S)):
  whiteMove (zBE k b s p) (zBE K B S p):=by
 refine ⟨legal f,rfl,?_⟩
 simp only [move,king,knight,inj] at m
 rcases m with ⟨a,rfl,rfl⟩|⟨rfl,rfl,⟨a,c,d,e⟩,h⟩|⟨rfl,rfl,a⟩
 ·exact Or.inl ⟨a,rfl,rfl⟩
 ·refine Or.inr (Or.inl ⟨rfl,rfl,b,B,rfl,rfl,ray.mpr ⟨a,c,?_⟩⟩)
  simp only [zBE,Option.some.injEq]
  grind
 ·exact Or.inr (Or.inr ⟨rfl,rfl,s,S,rfl,rfl,a⟩)
theorem zEm:(zBE k b s p).blackInCheck↔zAw (xy k) (xy b) (xy s) (xy p):=by
 simp only [Position.blackInCheck,zBE,Option.some.injEq,ray,zAw,line,knight]
 grind
theorem zMG:
  (zAk (zBE k b s p) z).blackInCheck↔zAw (xy k) (xy b) (xy s) (xy z):=by
 by_cases a:b=z
 ·subst b
  by_cases d:s=z
  ·subst s
   simp [zAk,zBE,Position.blackInCheck,zAw,line,leap]
  simp [zAk,zBE,d,Position.blackInCheck,zAw,line,knight]
 by_cases d:s=z
 ·subst s
  simp only [zAk,zBE,Option.some.injEq,a,if_false,if_true,Position.blackInCheck,
   ray,zAw,line]
  have l:¬ leap (xy z) (xy z):=by simp [leap]
  have i:¬ zAP (xy b) (xy z) (xy z):=by unfold zAP;lia
  grind
 simpa [zAk,zBE,a,d] using (zEm (k:=k) (b:=b) (s:=s) (p:=z))
theorem zHI (l:(zBE k b s p).legal):
  zBk n (xy k) (xy b) (xy s) (xy p) (xy z)↔
   blackMove (zBE k b s p) (zAk (zBE k b s p) z):=by
 rw [zBk,king,gap,← zMG]
 constructor
 ·exact fun ⟨_,a,c,d⟩=>zA5 l a c d
 ·intro h
  exact ⟨zAW _,h.2.2.1,zDS h.1,h.2.2.2.2.2⟩
end KBNK.zA0
namespace KBNK.zA0
inductive Win (n:ℕ):V→ V→ V→ V→ Prop where
 | make {k b s p K B S}:move k b s p K B S→ zB1 n K B S p→
   (zAw K B S p∨∃ q,zBk n K B S p q)→
   (∀ q,zBk n K B S p q→ q≠B∧q≠S)→
   (∀ q,zBk n K B S p q→ Win n K B S q)→ Win n k b s p
variable {n:ℕ}
def Held (n:ℕ) (k b s p:V):=
 zB1 n k b s p∧(zAw k b s p∨∃ q,zBk n k b s p q)∧
  ∀ q,zBk n k b s p q→ q≠b∧q≠s∧Win n k b s q
theorem make {k b s p K B S:V} (m:move k b s p K B S) (h:Held n K B S p):
  Win n k b s p:= .make m h.1 h.2.1
   (fun q a=>⟨(h.2.2 q a).1,(h.2.2 q a).2.1⟩) (fun q a=>(h.2.2 q a).2.2)
theorem zHW {p q:Position n} (w:whiteMove p q)
  (a:q.blackInCheck∨∃ r,blackMove q r)
  (b:∀ r,blackMove q r→ ∃ m,matesWithin m r):∃ m,matesWithin m p:=by
 classical
 by_cases h:∃ r,blackMove q r
 ·let:=positions n
  let time (r:Position n):=if e:blackMove q r then Nat.find (b r e) else 0
  obtain ⟨m,hm⟩:=(Set.finite_range time).bddAbove
  refine ⟨m+1,q,w,Or.inr ⟨h,fun r e=> ?_⟩⟩
  have le:time r≤ m:=hm (Set.mem_range_self r)
  simp only [time,dif_pos e] at le
  exact zBb (Nat.find_spec (b r e)) le
 ·exact ⟨1,q,w,Or.inl ⟨a.resolve_right h,h⟩⟩
def zJN (n:ℕ) (K B S P:V):=
 ∀ k b s p:Square n,xy k=K→ xy b=B→ xy s=S→ xy p=P→
  ∃ m,matesWithin m (zBE k b s p)
theorem zMY {k b s p:V} (w:Win n k b s p):zJN n k b s p:=by
 induction w with
 | @make k b s p K B S m f act zAK _ ih=>
  intro i j h x ei ej eh ex
  obtain ⟨l,rfl⟩:=zFV f.1
  obtain ⟨u,rfl⟩:=zFV f.2.1
  obtain ⟨v,rfl⟩:=zFV f.2.2.1
  subst k b s p
  have leg:=legal f
  apply zHW (play f m)
  ·rcases act with c|⟨z,a⟩
   ·exact Or.inl (zEm.mpr c)
   obtain ⟨y,rfl⟩:=zFV a.1
   exact Or.inr ⟨_,(zHI leg).mp a⟩
  intro r br
  have eq:r=zAk (zBE l u v x) r.blackKing:=by
   obtain ⟨_,e,_,e₁,e₂,_⟩:=br
   cases r
   simp only [zAk] at*
   congr
  have a:=(zHI leg).mpr (eq ▸ br:blackMove _ (zAk _ r.blackKing))
  have eu:u≠r.blackKing:=fun e=>(zAK _ a).1 (congrArg xy e.symm)
  have ev:v≠r.blackKing:=fun e=>(zAK _ a).2 (congrArg xy e.symm)
  have er:r=zBE l u v r.blackKing:=by
   conv=>lhs;rw [eq]
   simp [zAk,zBE,eu,ev]
  rw [er]
  exact ih _ a l u v _ rfl rfl rfl rfl
end KBNK.zA0
namespace KBNK.zA0
def zGc (n:ℕ) (a b:ℤ):=
 ∀ p:V,((p.1=a-2∧b-1≤ p.2∧p.2≤ b+1)∨
  (p.1=a∧p.2=b-1))→
  Win n (a+1,b+1) (a,b) (a+9,b+25) p
theorem zLV {n:ℕ} (s:zCH n)
  (h:zGc n ((n:ℤ)- s.p) s.h):s.Won:=by
 intro z a
 have w:=s.west
 have north:=s.north
 have e:=s.east
 have hz:=h (xy z) (by
  unfold zCH.zFU distance at a
  simp only [xy]
  lia)
 let K:Square n:=(⟨s.p-2,by lia⟩,⟨s.h+1,by lia⟩)
 let B:Square n:=(⟨s.p-1,by lia⟩,⟨s.h,by lia⟩)
 let S:Square n:=(⟨s.p-10,by lia⟩,⟨s.h+25,by lia⟩)
 change ∃ m,matesWithin m (zBE K B S z)
 refine zMY hz K B S z ?_ ?_ ?_ rfl <;> simp only [xy,K,B,S,Prod.mk.injEq]
 all_goals constructor <;> first | trivial | lia
theorem zGG {t:ℕ} (ht:1000000≤ t)
  (h:∀ a b:ℤ,10≤ a→10≤ b→ Even (a+b)→ a+b+40≤ side t→
   zGc (side t) a b):(zDk t ht).Won:=by
 apply zLV
 have h₀:=zAR ht
 have he:Even (zAh t):=by
  exact (even_two_mul t).pow_of_ne_zero (by decide)
 obtain ⟨i,hi⟩:=he
 apply h <;> simp only [zDk,side]
 ·lia
 ·lia
 ·exact ⟨(half t:ℤ)-63*i,by lia⟩
 ·lia
end KBNK.zA0
namespace KBNK.zA0
def rear (a b:ℤ) (s:V):=
 a+b+2≤ s.1+s.2∨(a+b=s.1+s.2∧a< s.1)
def Face (n:ℕ) (a b:ℤ) (s:V):=
 ∀ x:ℤ,0≤ x→
  (x≤ a-1→ Held n (a+1,b) (a,b) s (x,b))∧
  (x≤ a-2→ Held n (a,b+1) (a,b) s (x,b))
variable {n:ℕ} {a b i x:ℤ} {s:V}
theorem shift {j:ℤ} (d:1≤ j) (e:j≤ i) (z:x≤ a-i-1)
  (r:rear a b s):
  move (a+1-i,b+i) (a,b) s (x,b+j) (a+1-i,b+i) (a-j,b+j) s:=by
 refine Or.inr (Or.inl ⟨rfl,rfl,⟨?_,?_,?_,?_⟩,?_⟩)
 all_goals simp only [Ne,Prod.mk.injEq,diag,zAP,abs_eq_max_neg]
 all_goals unfold rear at r;lia
theorem zKl (ha:0≤ a) (hb:0≤ b) (zAZ:a+b+4≤ n)
  (fs:fits n s) (rs:rear a b s)
  (next:∀ j,1≤ j→ j≤ a-2→ Face n (a-j) (b+j) s)
  (hi:2≤ i) (hx:0≤ x) (lead:x≤ a-i-1):
  Held n (a+1-i,b+i) (a,b) s (x,b+i):=by
 generalize ht:(a-i).toNat=t
 induction t using Nat.strong_induction_on generalizing i x with
 | h t ih=>
  have g:a+b+2≤ s.1+s.2∨(a+b=s.1+s.2∧a< s.1):=rs
  refine ⟨?_,Or.inr ⟨(x,b+i-1),?_⟩,?_⟩
  ·refine ⟨?_,?_,fs,?_⟩ <;>
    simp only [fits,far,Ne,Prod.ext_iff,abs_eq_max_neg] <;> lia
  ·refine ⟨?_,?_,?_,?_⟩
   ·simp only [fits];lia
   ·simp only [step,Ne,Prod.ext_iff,abs_eq_max_neg];lia
   ·simp only [far,abs_eq_max_neg];lia
   ·rintro (⟨_,d,_⟩|l)
    ·simp only [diag,abs_eq_max_neg] at d;lia
    ·simp only [leap,abs_eq_max_neg] at l;lia
  rintro ⟨u,v⟩ ⟨f,m,e,c⟩
  simp only [fits,step,far,Ne,Prod.ext_iff,abs_eq_max_neg] at f m e
  have z:u≤ a-i-1:=by lia
  have tight:u+v≠a+b:=by
   intro lineEq
   apply c
   left
   refine ⟨?_,?_,?_,?_⟩ <;>
    simp only [zAP,diag,Ne,Prod.ext_iff,abs_eq_max_neg] <;> lia
  refine ⟨by simp only [Ne,Prod.ext_iff];lia,by simp only [Ne,Prod.ext_iff];lia,?_⟩
  rcases lt_trichotomy v (b+i) with low|same|high
  ·have hv:v=b+(i-1):=by lia
   subst v
   apply make (shift (j:=i-1) (by lia) (by lia) z rs)
   have a₁:a+1-i=a-(i-1):=by lia
   have a₂:b+i=b+(i-1)+1:=by lia
   have w:=(next (i-1) (by lia) (by lia) u f.1).2 (by lia)
   rw [a₁,a₂]
   exact w
  ·subst v
   apply make (shift (j:=i) (by lia) le_rfl z rs)
   have w:=(next i (by lia) (by lia) u f.1).1 (by lia)
   rw [show a-i+1=a+1-i by lia] at w
   exact w
  ·have hv:v=b+(i+1):=by lia
   subst v
   refine make (K:=(a+1-(i+1),b+(i+1))) (B:=(a,b)) (S:=s)
    (Or.inl ⟨?_,rfl,rfl⟩) ?_
   ·simp only [step,Ne,Prod.ext_iff,abs_eq_max_neg];lia
   ·exact ih (a-(i+1)).toNat (by lia) (i:=i+1) (x:=u)
     (by lia) f.1 (by lia) rfl
def zHA (n:ℕ) (a b:ℤ) (s:V):=
 ∀ p:V,fits n p→ b-1≤ p.2→ p.2≤ b+1→
  ((p.1≤ a-2)∨(p.1=a-1∧p.2=b))→
  Win n (a+1,b) (a,b) s p∧(p.1≤ a-2→ Win n (a,b+1) (a,b) s p)
theorem face (ha:2≤ a) (hb:1≤ b) (zAZ:a+b+4≤ n)
  (fs:fits n s) (rs:rear a b s) (work:zHA n a b s):Face n a b s:=by
 intro u hu
 have both (k:V) (hk:k=(a+1,b)∨k=(a,b+1)) (h:u≤ k.1-2):
   Held n k (a,b) s (u,b):=by
  unfold rear at rs
  have zD3:k.1+k.2=a+b+1∧a≤ k.1∧b≤ k.2:=by
   rcases hk with rfl|rfl <;> simp only <;> lia
  refine ⟨?_,Or.inr ?_,?_⟩
  ·refine ⟨?_,?_,fs,?_⟩ <;> simp only [fits,Ne,Prod.ext_iff,far,abs_eq_max_neg] <;> lia
  ·rcases le_or_gt u (a-2) with t|t
   ·refine ⟨(u,b-1),?_,?_,?_,?_⟩
    all_goals simp only [fits,step,Ne,Prod.ext_iff,far,zAw,line,diag,leap,abs_eq_max_neg]
    all_goals lia
   ·refine ⟨(u-1,b),?_,?_,?_,?_⟩
    all_goals simp only [fits,step,Ne,Prod.ext_iff,far,zAw,line,diag,leap,abs_eq_max_neg]
    all_goals lia
  rintro p ⟨fp,m,f,c⟩
  simp only [step,far,abs_eq_max_neg] at m f
  have top:p.1≤ a-1:=by lia
  have z:p.1≤ a-2∨p.1=a-1∧p.2=b:=by
   by_contra! t
   apply c
   left
   refine ⟨?_,?_,?_,?_⟩ <;>
    simp only [zAP,diag,Ne,Prod.ext_iff,abs_eq_max_neg] <;> lia
  have w:=work p fp (by lia) (by lia) z
  refine ⟨by simp only [Ne,Prod.ext_iff];lia,by simp only [Ne,Prod.ext_iff];lia,?_⟩
  rcases hk with rfl|rfl
  ·exact w.1
  ·exact w.2 (by simp only at f;lia)
 constructor
 ·intro h
  exact both _ (Or.inl rfl) (by simp only;lia)
 ·intro h
  exact both _ (Or.inr rfl) h
end KBNK.zA0
namespace KBNK.zA0
def high (n:ℕ) (d:ℤ) (s:V):=fits n s∧d≤ s.1+s.2
inductive zBM (n:ℕ) (d:ℤ):V→ V→ Prop where
 | endAt {s}:high n d s→ zBM n d s s
 | jump {s u t}:high n d s→ leap s u→ zBM n d u t→ zBM n d s t
variable {n:ℕ} {a b d:ℤ} {s u t:V}
theorem zBM.join (p:zBM n d s u) (q:zBM n d u t):zBM n d s t:=by
 induction p with
 | endAt=>exact q
 | jump h l _ ih=>exact .jump h l (ih q)
theorem zBM.first (p:zBM n d s t):high n d s:=by
 cases p with
 | endAt h | jump h _ _=>exact h
theorem zBM.back (p:zBM n d s t):zBM n d t s:=by
 induction p with
 | endAt h=>exact .endAt h
 | jump h l r ih=>
  apply ih.join
  exact .jump r.first (by simp only [leap,abs_eq_max_neg] at l ⊢;lia) (.endAt h)
def zBn (n:ℕ) (i j:ℤ):V:=(n-1-i,n-1-j)
theorem hub (hn:16≤ n) (hd:d+8≤ n) {i j:ℤ}
  (hi:0≤ i) (hj:0≤ j) (h:high n d (zBn n i j)):
  zBM n d (zBn n i j) (zBn n 0 0):=by
 have z:high n d (zBn n 0 0):=by simp only [high,fits,zBn];lia
 generalize hw:(i+j).toNat=w
 induction w using Nat.strong_induction_on generalizing i j with
 | h w ih=>
  have fh:=h
  simp only [high,fits,zBn] at fh
  have closer (x y:ℤ) (a:0≤ x) (b:0≤ y) (l:x+y< i+j)
    (cx:x< n) (cy:y< n)
    (st:leap (zBn n i j) (zBn n x y)):
    zBM n d (zBn n i j) (zBn n 0 0):=by
   apply zBM.jump h st
   apply ih (x+y).toNat (by lia) a b _ rfl
   simp only [high,fits,zBn]
   lia
  by_cases a:2≤ i
  ·by_cases b:0< j
   ·exact closer (i-2) (j-1) (by lia) (by lia) (by lia) (by lia) (by lia)
     (by simp only [leap,zBn,abs_eq_max_neg];lia)
   ·exact closer (i-2) (j+1) (by lia) (by lia) (by lia) (by lia) (by lia)
     (by simp only [leap,zBn,abs_eq_max_neg];lia)
  by_cases b:2≤ j
  ·exact closer (i+1) (j-2) (by lia) (by lia) (by lia) (by lia) (by lia)
    (by simp only [leap,zBn,abs_eq_max_neg];lia)
  have zAA:∀ x y,0≤ x→ x≤4→0≤ y→ y≤4→ high n d (zBn n x y):=by
   intros
   simp only [high,fits,zBn]
   lia
  have cases4:(i=0∧j=0)∨(i=0∧j=1)∨(i=1∧j=0)∨(i=1∧j=1):=by lia
  rcases cases4 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  ·exact .endAt z
  ·refine .jump h ?_ (.jump (zAA 2 0 ?_ ?_ ?_ ?_) ?_
    (.jump (zAA 1 2 ?_ ?_ ?_ ?_) ?_ (.endAt z)))
   all_goals first | lia | simp only [leap,zBn,abs_eq_max_neg];lia
  ·refine .jump h ?_ (.jump (zAA 0 2 ?_ ?_ ?_ ?_) ?_
    (.jump (zAA 2 1 ?_ ?_ ?_ ?_) ?_ (.endAt z)))
   all_goals first | lia | simp only [leap,zBn,abs_eq_max_neg];lia
  ·refine .jump h ?_ (.jump (zAA 3 2 ?_ ?_ ?_ ?_) ?_
    (.jump (zAA 1 3 ?_ ?_ ?_ ?_) ?_
    (.jump (zAA 2 1 ?_ ?_ ?_ ?_) ?_ (.endAt z))))
   all_goals first | lia | simp only [leap,zBn,abs_eq_max_neg];lia
theorem home (hn:16≤ n) (hd:d+8≤ n) (f:high n d s):
  zBM n d s (zBn n 0 0):=by
 have a:=f
 simp only [high,fits] at a
 have e:s=zBn n (n-1-s.1) (n-1-s.2):=by
  simp only [zBn,Prod.ext_iff]
  lia
 rw [e] at f ⊢
 exact hub hn hd (by lia) (by lia) f
theorem zNJ (ha:0≤ a) (hb:0≤ b) (hs:a+b+40≤ n)
  (f:fits n s) (r:rear a b s) (zCo:high n (a+b+3) t):
  ∃ u,leap s u∧zBM n (a+b+3) u t:=by
 have hn:16≤ n:=by lia
 have hd:a+b+3+8≤ n:=by lia
 have last:=(home hn hd zCo).back
 by_cases e:a+b+3≤ s.1+s.2
 ·have p:=home hn hd (s:=s) ⟨f,e⟩
  generalize h:zBn n 0 0=w at p last
  cases p with
  | endAt=>
   have h':high n (a+b+3) (zBn n 1 2):=by simp only [high,fits,zBn];lia
   exact ⟨_,by rw [← h];simp only [leap,zBn,abs_eq_max_neg];lia,
    (home hn hd h').join (by rwa [h])⟩
  | jump _ j p=>exact ⟨_,j,p.join last⟩
 ·refine ⟨(s.1+1,s.2+2),?_,(home hn hd ?_).join last⟩
  ·simp only [leap,abs_eq_max_neg];lia
  ·simp only [high,fits,rear] at r f ⊢
   lia
end KBNK.zA0
namespace KBNK.zA0
variable {n:ℕ} {s k p:V}
set_option maxHeartbeats 1000000 in
theorem finish (hn:16≤ n) (hp:p.1=0∧0≤ p.2∧p.2≤1):
  Win n (2,1) (2,0) (3,2) p:=by
 have mate (q:V) (hq:q.1=0∧0≤ q.2∧q.2≤1):
   Held n (2,1) (1,1) (1,3) q:=by
  refine ⟨?_,Or.inl ?_,?_⟩
  ·simp only [zB1,fits,far,Ne,Prod.ext_iff,abs_eq_max_neg];lia
  ·simp only [zAw,line,diag,zAP,leap,Ne,Prod.ext_iff,abs_eq_max_neg];lia
  intro r a
  simp only [zBk,fits,step,far,zAw,line,diag,zAP,leap,Ne,
   Prod.ext_iff,abs_eq_max_neg] at a
  exfalso
  lia
 by_cases h:p.2=0
 ·refine make (K:=(2,1)) (B:=(1,1)) (S:=(3,2))
   (Or.inr (Or.inl ⟨rfl,rfl,?_,?_⟩)) ⟨?_,Or.inl ?_,?_⟩
  ·norm_num [line,diag,zAP,leap]
  ·simp only [zAP];lia
  ·simp only [zB1,fits,far,Ne,Prod.ext_iff,abs_eq_max_neg];lia
  ·simp only [zAw,line,diag,zAP,leap,Ne,Prod.ext_iff,abs_eq_max_neg];lia
  intro r a
  simp only [zBk,fits,step,far,zAw,line,diag,zAP,leap,Ne,
   Prod.ext_iff,abs_eq_max_neg] at a
  refine ⟨?_,?_,make (Or.inr (Or.inr ⟨rfl,rfl,?_⟩)) (mate r ?_)⟩
  all_goals first | lia | simp only [Ne,Prod.ext_iff,leap,abs_eq_max_neg];lia
 ·refine make (K:=(2,1)) (B:=(2,0)) (S:=(1,3))
   (Or.inr (Or.inr ⟨rfl,rfl,?_⟩)) ⟨?_,Or.inl ?_,?_⟩
  ·norm_num [line,diag,zAP,leap]
  ·simp only [zB1,fits,far,Ne,Prod.ext_iff,abs_eq_max_neg];lia
  ·simp only [zAw,line,diag,zAP,leap,Ne,Prod.ext_iff,abs_eq_max_neg];lia
  intro r a
  simp only [zBk,fits,step,far,zAw,line,diag,zAP,leap,Ne,
   Prod.ext_iff,abs_eq_max_neg] at a
  refine ⟨?_,?_,make (Or.inr (Or.inl ⟨rfl,rfl,?_,?_⟩)) (mate r ?_)⟩
  all_goals first | lia | simp only [Ne,Prod.ext_iff,zAP,line,diag,abs_eq_max_neg];lia
def pair (p:V):=p.1=0∧0≤ p.2∧p.2≤1
theorem zH5 (hn:16≤ n) (hs:high n 5 s) (hp:pair p)
  (next:∀ q,pair q→ Win n (2,1) (2,0) s q):Held n (2,1) (2,0) s p:=by
 simp only [high,fits] at hs
 unfold pair at hp
 refine ⟨?_,Or.inr ⟨(0,1-p.2),?_⟩,?_⟩
 ·simp only [zB1,fits,far,Ne,Prod.ext_iff,abs_eq_max_neg];omega
 ·simp only [zBk,fits,step,far,zAw,line,diag,leap,Ne,
   Prod.ext_iff,abs_eq_max_neg];omega
 intro q a
 simp only [zBk,fits,step,far,zAw,line,diag,zAP,Ne,
  Prod.ext_iff,abs_eq_max_neg] at a
 refine ⟨?_,?_,next q ?_⟩ <;> simp only [pair,Ne,Prod.ext_iff] <;> omega
theorem zJy (hn:16≤ n) (hs:high n 5 s) (hp:pair p):
  Win n (2,1) (2,0) s p:=by
 have zCn:=(home hn (by lia) hs).join
  (home hn (d:=5) (by lia) (s:=(3,2)) (by simp only [high,fits];lia)).back
 clear hs
 generalize he:((3,2):V)=u at zCn
 induction zCn generalizing p with
 | endAt h=>rw [← he];exact finish hn hp
 | jump _ l r ih=>
  exact make (Or.inr (Or.inr ⟨rfl,rfl,l⟩)) (zH5 hn r.first hp (fun _ h=>ih h he))
theorem zKF (hn:16≤ n) (hs:high n 5 s)
  (hk:2≤ k.1∧k.1≤3∧0≤ k.2∧k.2≤2)
  (hp:0≤ p.1∧0≤ p.2∧p.1+p.2≤1):
  Win n k (2,0) s p:=by
 have zCk:∀ w q:V,2≤ w.1→ w.1≤3→0≤ w.2→ w.2≤2→
   pair q→ Win n w (2,0) s q:=by
  intro w q x y z t hq
  by_cases hw:w=(2,1)
  ·subst w;exact zJy hn hs hq
  exact make (Or.inl ⟨by exact ⟨hw,by simp only [abs_eq_max_neg];omega⟩,rfl,rfl⟩)
   (zH5 hn hs hq (fun _ h=>zJy hn hs h))
 by_cases h:p.1=0
 ·exact zCk _ _ hk.1 hk.2.1 hk.2.2.1 hk.2.2.2 (by unfold pair;omega)
 simp only [high,fits] at hs
 have zA4 (y:ℤ) (hy:0≤ y∧y≤1) (hm:step k (3,y)):
   Win n k (2,0) s p:=by
  refine make (K:=(3,y)) (B:=(2,0)) (S:=s) (Or.inl ⟨hm,rfl,rfl⟩)
   ⟨?_,Or.inr ⟨(0,0),?_⟩,?_⟩
  ·simp only [zB1,fits,far,Ne,Prod.ext_iff,abs_eq_max_neg];omega
  ·simp only [zBk,fits,step,far,zAw,line,diag,leap,Ne,
    Prod.ext_iff,abs_eq_max_neg];omega
  intro q a
  simp only [zBk,fits,step,far,zAw,line,diag,zAP,Ne,
   Prod.ext_iff,abs_eq_max_neg] at a
  refine ⟨?_,?_,zCk _ q ?_ ?_ ?_ ?_ ?_⟩ <;> simp only [Ne,Prod.ext_iff,pair] <;> omega
 by_cases hw:k=(3,1)
 ·subst k;exact zA4 0 (by omega) (by norm_num [step])
 exact zA4 1 (by omega) ⟨hw,by simp only [abs_eq_max_neg];omega⟩
end KBNK.zA0
namespace KBNK.zA0
variable {n:ℕ} {k b s p K B S:V}
theorem zCG:fits n p.swap↔fits n p:=by
 simp [fits,and_assoc,and_left_comm,and_comm]
theorem zJs:zAP b.swap s.swap p.swap↔zAP b s p:=by
 simp only [zAP,diag,Prod.fst_swap,Prod.snd_swap]
 tauto
theorem zJu:line b.swap k.swap s.swap p.swap↔line b k s p:=by
 simp only [line,zJs,Ne,Prod.swap_inj,diag,Prod.fst_swap,Prod.snd_swap]
 tauto
theorem zJt:leap s.swap p.swap↔leap s p:=by
 simp [leap,or_comm,and_comm]
theorem zHi:zAw k.swap b.swap s.swap p.swap↔zAw k b s p:=by
 rw [zAw,zJu,zJt];rfl
theorem zJv:step k.swap p.swap↔step k p:=by
 simp [step,and_comm]
theorem zF7:
  zBk n k.swap b.swap s.swap p.swap K.swap↔zBk n k b s p K:=by
 simp only [zBk,zCG,zJv,zHi,far,Prod.fst_swap,Prod.snd_swap]
 tauto
theorem zFF (h:Win n k b s p):Win n k.swap b.swap s.swap p.swap:=by
 induction h with
 | @make k b s p K B S m f act cap _ ih=>
  refine make (K:=K.swap) (B:=B.swap) (S:=S.swap) ?_ ⟨?_,?_,?_⟩
  ·simpa only [move,zJt,zJv,zJu,zJs,Prod.swap_inj] using m
  ·simp only [zB1,zCG,Ne,Prod.swap_inj,far,Prod.fst_swap,Prod.snd_swap]
   unfold zB1 far at f
   tauto
  ·rcases act with c|⟨q,a⟩
   ·exact Or.inl (zHi.mpr c)
   exact Or.inr ⟨_,zF7.mpr a⟩
  intro q a
  have aq:zBk n K B S p q.swap:=zF7.mp (by simpa using a)
  have hr:=cap _ aq
  refine ⟨?_,?_,by simpa using ih _ aq⟩
  ·exact fun e=>hr.1 (by rw [e,Prod.swap_swap])
  ·exact fun e=>hr.2 (by rw [e,Prod.swap_swap])
end KBNK.zA0
namespace KBNK.zA0.Zone
abbrev R:V:=(8,8)
abbrev W:V:=(7,7)
abbrev X:V:=(6,6)
abbrev O:V:=(0,0)
def sum (p:V):=p.1+p.2
def cap (a:V):V:=(min 3 a.1,min 3 a.2)
def cut (p:V):V:=(max (-5) p.1,max (-5) p.2)
def zAz (s t:V):Prop:=
 if s=R then 3≤ sum t else
 if s=W then 2≤ sum t∨(sum t=0∧2≤ t.1) else
 if s=X then 3≤ sum t∨(sum t=2∧3≤ t.1) else t=s
def zDC:List V:=
 [(-1,-1),(-1,0),(-1,1),(0,-1),(0,1),(1,-1),(1,0),(1,1)]
theorem zEq {d:V}:
  d ∈ zDC↔d≠O∧-1≤ d.1∧d.1≤1∧-1≤ d.2∧d.2≤1:=by
 simp only [zDC,List.mem_cons,List.not_mem_nil,Ne,Prod.ext_iff,O,or_false]
 constructor <;> intro h <;> omega
instance (p q:V):Decidable (step p q):=by unfold step;infer_instance
instance (p q:V):Decidable (far p q):=by unfold far;infer_instance
instance (p q:V):Decidable (leap p q):=by unfold leap;infer_instance
instance (p q:V):Decidable (diag p q):=by unfold diag;infer_instance
instance (p q r:V):Decidable (zAP p q r):=by unfold zAP;infer_instance
instance (p q r u:V):Decidable (line p q r u):=by unfold line;infer_instance
instance (p q r u:V):Decidable (zAw p q r u):=by unfold zAw;infer_instance
def zCb (a q:V):=(a.1=3∨0≤ a.1+q.1)∧(a.2=3∨0≤ a.2+q.2)
instance (a q:V):Decidable (zCb a q):=by unfold zCb;infer_instance
def zCr (p:V):=-5< p.1∧-5< p.2
instance (p:V):Decidable (zCr p):=by unfold zCr;infer_instance
def zBS (s:V):=s≠R∧s≠W∧s≠X
instance (s:V):Decidable (zBS s):=by unfold zBS;infer_instance
def free (a k s p q:V):Bool:=
 decide ((0≤ a.1+q.1∨p.1≤ q.1)∧(0≤ a.2+q.2∨p.2≤ q.2)∧sum q<0∧far k q∧¬ zAw k O s q∧
  (s=W→ q.1<0∧sum q≤ -2)∧(s=X→ sum q≤ -2))
def zC0 (a k s p:V):Bool:=
 if zCr p then decide (zAw k O s p) || zDC.any (fun d=>free a k s p (p+d))
 else decide ((s≠W∨p.1≤ -2∧p.2≤2)∧(s≠X∨(p.1≤2∧p.2≤2)))
def zBj (a k s p:V) (next:V→ Bool):Bool:=
 zDC.all fun d=>
  let q:=p+d
  !decide (zCb a q∧far k q) ||
  decide (zCr q∧zAw k O s q) ||
  (decide (sum q<0∧q≠s) && next (cut q))
def zD3 (a k s p:V):Bool:=
 decide (sum p<0∧p.1≤3∧p.2≤3∧k≠O∧far k p∧
  -2≤ k.1∧-2≤ k.2∧0≤ a.1+k.1∧0≤ a.2+k.2∧
  k.1≤6∧k.2≤6∧
  (s=W→ p.1≤0)∧
  (zBS s→ -1≤ s.1∧-1≤ s.2∧s≠O∧s≠p))
variable {n:ℕ} {a k s t p q:V}
theorem zNq:line (a+O) (a+k) (a+t) (a+q)↔line O k t q:=by
 have d (v:V):diag (a+O) (a+v)↔diag O v:=by
  simp [diag,O]
 have i (v:V):zAP (a+O) (a+v) (a+q)↔zAP O v q:=by
  simp only [zAP,diag,O,Prod.fst_add,Prod.snd_add,abs_eq_max_neg];lia
 simp only [line,Ne,add_right_inj,d,i]
theorem zF1:zAw (a+k) a (a+t) (a+q)↔zAw k O t q:=by
 have eq:a+O=a:=by simp [O]
 have l:=zNq (a:=a) (k:=k) (t:=t) (q:=q)
 rw [eq] at l
 simp [zAw,l,leap]
theorem zF2:far (a+k) (a+q)↔far k q:=by simp [far]
theorem zF3:step (a+p) (a+q)↔step p q:=by simp [step]
theorem zKG (st:step p q):
  ∃ d ∈ zDC,cut (cut p+d)=cut q∧
   (zCr (cut p+d)→ cut p+d=q):=by
 simp only [step,Ne,Prod.ext_iff,abs_eq_max_neg] at st
 by_cases h:cut p=cut q
 ·simp only [cut,Prod.ext_iff] at h
  by_cases e:p.1=q.1
  ·refine ⟨(0,-1),by decide,?_⟩
   simp only [cut,zCr,Prod.ext_iff,Prod.fst_add,Prod.snd_add];lia
  ·refine ⟨(-1,0),by decide,?_⟩
   simp only [cut,zCr,Prod.ext_iff,Prod.fst_add,Prod.snd_add];lia
 ·refine ⟨cut q-cut p,zEq.mpr ?_,?_⟩
  ·simp only [Ne,Prod.ext_iff,cut,Prod.fst_sub,Prod.snd_sub,O] at h ⊢;lia
  ·rw [add_sub_cancel]
   simp only [cut,zCr,Prod.ext_iff];lia
theorem zCi (s:V) (h:zAz s t):
  s=R∧3≤ sum t∨
  s=W∧(2≤ sum t∨sum t=0∧2≤ t.1)∨
  s=X∧(3≤ sum t∨sum t=2∧3≤ t.1)∨
  zBS s∧t=s:=by
 unfold zAz at h
 split_ifs at h <;> unfold zBS <;> tauto
theorem zJe (h:zAz s t) (lo:sum q≤1)
  (side:s=W→ q.1≤1) (c:zAw k O s q):zAw k O t q:=by
 rcases zCi s h with ⟨rfl,g⟩|⟨rfl,g⟩|⟨rfl,g⟩|⟨_,rfl⟩
 all_goals first | exact c | skip
 all_goals try specialize side rfl
 all_goals simp only [sum] at*
 all_goals rcases c with ⟨u,d,v,_⟩|l
 all_goals first
  | exact Or.inl ⟨u,d,v,by simp only [zAP,diag,abs_eq_max_neg] at d ⊢;lia⟩
  | simp only [leap,abs_eq_max_neg] at l;lia
theorem zLc (hn:a.1+a.2+40≤ n) (ha:0≤ a.1∧0≤ a.2)
  (h:zAz s t) (upper:q.1≤4∧q.2≤4) (fp:fits n (a+p)) (hf:free (cap a) k s p q):
  fits n (a+q)∧far (a+k) (a+q)∧¬ zAw (a+k) a (a+t) (a+q):=by
 unfold free at hf
 replace hf:=of_decide_eq_true hf
 simp only [cap,sum] at hf
 obtain ⟨x,y,z,d,c,w,u⟩:=hf
 rw [zF2,zF1]
 refine ⟨by simp only [fits,Prod.fst_add,Prod.snd_add] at fp ⊢;lia,d,?_⟩
 rcases zCi s h with ⟨rfl,g⟩|⟨rfl,g⟩|⟨rfl,g⟩|⟨_,rfl⟩
 all_goals first | exact c | skip
 all_goals first | specialize w rfl | specialize u rfl | skip
 all_goals simp only [sum] at g
 all_goals rintro (⟨v,b,l,_⟩|m)
 all_goals first
  | exact c (Or.inl ⟨v,b,l,by simp only [zAP,diag,abs_eq_max_neg] at b ⊢;lia⟩)
  | simp only [leap,abs_eq_max_neg] at m;lia
theorem zKH {next:V→ Bool} (h:zAz s t)
  (kn:-2≤ k.1∧-2≤ k.2) (sn:zBS s→ -1≤ s.1∧-1≤ s.2)
  (top:p.1≤3∧p.2≤3) (lo:sum (cut p)<0) (side:s=W→(cut p).1≤0)
  (g:zBj (cap a) k s (cut p) next)
  (r:zBk n (a+k) a (a+t) (a+p) (a+q)):
  a+q≠a∧a+q≠a+t∧next (cut q):=by
 rw [zBk,zF3,zF2,zF1] at r
 obtain ⟨f,m,l,c⟩:=r
 obtain ⟨d,hd,eq,ex⟩:=zKG m
 have u:=zEq.mp hd
 have test:=List.all_eq_true.mp g d hd
 simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,
  Bool.and_eq_true] at test
 simp only [step,abs_eq_max_neg] at m
 simp only [fits,Prod.fst_add,Prod.snd_add] at f
 simp only [sum,cut] at lo side
 let v:=cut p+d
 have ev:cut v=cut q:=eq
 have zAW:(v.1=q.1∨v.1≤ -5∧q.1≤ -5)∧
        (v.2=q.2∨v.2≤ -5∧q.2≤ -5):=by
  simp only [cut,Prod.ext_iff] at ev;lia
 change (¬ (zCb (cap a) v∧far k v)∨zCr v∧zAw k O s v)∨
  (sum v<0∧v≠s)∧next (cut v) at test
 rcases test with (bad|⟨e,zEm⟩)|⟨⟨z,ne⟩,ok⟩
 ·exfalso;apply bad
  simp only [zCb,cap,far,abs_eq_max_neg] at l ⊢;lia
 ·rw [show v=q from ex e] at zEm
  exact (c (zJe h (by unfold sum;lia) (by intro h;specialize side h;lia) zEm)).elim
 rw [ev] at ok
 have low:q.1+q.2<0:=by unfold sum at z;lia
 refine ⟨by simp only [Ne,Prod.ext_iff,Prod.fst_add,Prod.snd_add];lia,?_,ok⟩
 rw [Ne,add_right_inj]
 rcases zCi s h with ⟨_,g'⟩|⟨_,g'⟩|⟨_,g'⟩|⟨h',rfl⟩
 ·simp only [sum,Prod.ext_iff] at g' ⊢;lia
 ·simp only [sum,Prod.ext_iff] at g' ⊢;lia
 ·simp only [sum,Prod.ext_iff] at g' ⊢;lia
 ·specialize sn h'
  simp only [Ne,Prod.ext_iff] at ne ⊢;lia
theorem zNL (top:p.1≤3∧p.2≤3) (tail:¬ zCr (cut p)):
  ∃ q,step p q∧p.1≤ q.1∧p.2≤ q.2∧q.1≤ max p.1 0∧q.2≤ max p.2 0∧
   (q.1≤ -4∨q.2≤ -4)∧¬ diag O q:=by
 simp only [zCr,cut] at tail
 by_cases e:p.1≤ -5
 ·by_cases d:p.1+1=p.2
  ·exact ⟨(p.1+1,p.2+1),by simp only [step,Ne,Prod.ext_iff,diag,abs_eq_max_neg];lia⟩
  ·exact ⟨(p.1+1,p.2),by simp only [step,Ne,Prod.ext_iff,diag,abs_eq_max_neg];lia⟩
 ·by_cases d:p.2+1=p.1
  ·exact ⟨(p.1+1,p.2+1),by simp only [step,Ne,Prod.ext_iff,diag,abs_eq_max_neg];lia⟩
  ·exact ⟨(p.1,p.2+1),by simp only [step,Ne,Prod.ext_iff,diag,abs_eq_max_neg];lia⟩
theorem zLz (hn:a.1+a.2+40≤ n) (ha:0≤ a.1∧0≤ a.2)
  (h:zAz s t) (fp:fits n (a+p))
  (kn:-2≤ k.1∧-2≤ k.2) (sn:zBS s→ -1≤ s.1∧-1≤ s.2)
  (top:p.1≤3∧p.2≤3) (lo:sum (cut p)<0) (side:s=W→(cut p).1≤0)
  (g:zC0 (cap a) k s (cut p)):
  zAw (a+k) a (a+t) (a+p)∨∃ q,zBk n (a+k) a (a+t) (a+p) q:=by
 unfold zC0 at g
 split at g
 next e=>
  have eq:cut p=p:=by
   simp only [zCr,cut,Prod.ext_iff] at e ⊢;lia
  rw [eq] at lo side g
  rcases Bool.or_eq_true_iff.mp g with c|l
  ·exact Or.inl (zF1.mpr (zJe h (by lia)
    (fun he=>by have:=side he;lia) (of_decide_eq_true c)))
  obtain ⟨d,hd,gd⟩:=List.any_eq_true.mp l
  have u:=zEq.mp hd
  simp only [Ne,O,Prod.ext_iff] at u
  obtain ⟨f,r,b⟩:=zLc hn ha h
   (by simp only [Prod.fst_add,Prod.snd_add];lia) fp gd
  exact Or.inr ⟨a+(p+d),f,zF3.mpr (by
   simp only [step,Ne,Prod.ext_iff,Prod.fst_add,Prod.snd_add,abs_eq_max_neg];lia),r,b⟩
 next e=>
  obtain ⟨q,m,x,y,u,v,w,d⟩:=zNL top e
  refine Or.inr ⟨a+q,?_,zF3.mpr m,zF2.mpr ?_,?_⟩
  ·simp only [fits,Prod.fst_add,Prod.snd_add] at fp ⊢;lia
  ·simp only [far,abs_eq_max_neg];lia
  rw [zF1]
  rintro (⟨_,c,_⟩|l)
  ·exact d c
  replace g:=of_decide_eq_true g
  simp only [cut] at g
  simp only [step,abs_eq_max_neg] at m
  simp only [leap,abs_eq_max_neg] at l
  rcases zCi s h with ⟨_,r⟩|⟨rfl,r⟩|⟨rfl,r⟩|⟨c,rfl⟩
  ·unfold sum at r;lia
  ·have:=g.1.resolve_left (not_not.mpr rfl)
   unfold sum at r;lia
  ·have:=g.2.resolve_left (not_not.mpr rfl)
   unfold sum at r;lia
  ·have:=sn c;lia
theorem zLb (hn:a.1+a.2+40≤ n) (ha:0≤ a.1∧0≤ a.2)
  (h:zAz s t) (ft:fits n (a+t)) (ne:k≠t)
  (g:zD3 (cap a) k s (cut p)):
  zB1 n (a+k) a (a+t) (a+p):=by
 unfold zD3 at g
 replace g:=of_decide_eq_true g
 simp only [cut,sum,cap,Ne,Prod.ext_iff,far,abs_eq_max_neg] at g
 obtain ⟨lo,u,v,nk,e,x,y,b,c,d,f,side,sn⟩:=g
 refine ⟨?_,?_,ft,zF2.mpr ?_,?_,?_,?_,?_,?_⟩
 ·simp only [fits,Prod.fst_add,Prod.snd_add];lia
 ·unfold fits;lia
 ·clear*- x y e
  simp only [far,abs_eq_max_neg];lia
 ·clear*- nk
  simp only [Ne,Prod.ext_iff,Prod.fst_add,Prod.snd_add];lia
 ·clear*- lo
  simp only [Ne,Prod.ext_iff,Prod.fst_add,Prod.snd_add];lia
 ·clear*- h sn
  simp only [Ne,Prod.ext_iff,Prod.fst_add,Prod.snd_add]
  rcases zCi s h with ⟨_,r⟩|⟨_,r⟩|⟨_,r⟩|⟨j,rfl⟩
  all_goals first | unfold sum at r;lia | have:=sn j;lia
 ·exact fun he=>ne (add_left_cancel he.symm)
 ·clear*- h sn lo
  simp only [Ne,Prod.ext_iff,Prod.fst_add,Prod.snd_add]
  rcases zCi s h with ⟨_,r⟩|⟨_,r⟩|⟨_,r⟩|⟨j,rfl⟩
  all_goals first | unfold sum at r;lia | have:=sn j;lia
theorem zLj {next:V→ Bool}
  (hn:a.1+a.2+40≤ n) (ha:0≤ a.1∧0≤ a.2)
  (h:zAz s t) (ft:fits n (a+t)) (ne:k≠t)
  (fp:fits n (a+p)) (g:zD3 (cap a) k s (cut p))
  (act:zC0 (cap a) k s (cut p)) (ans:zBj (cap a) k s (cut p) next)
  (ih:∀ q,fits n (a+q)→ next (cut q)→ Win n (a+k) a (a+t) (a+q)):
  Held n (a+k) a (a+t) (a+p):=by
 refine ⟨zLb hn ha h ft ne g,?_⟩
 unfold zD3 at g
 obtain ⟨lo,u,v,_,_,x,y,_,_,_,_,side,sn⟩:=of_decide_eq_true g
 have top:p.1≤3∧p.2≤3:=by simp only [cut] at u v;lia
 have w:=fun e=>(side e)
 have sc:=fun e=>And.intro (sn e).1 (sn e).2.1
 refine ⟨zLz hn ha h fp ⟨x,y⟩ sc top lo w act,?_⟩
 intro r ar
 obtain ⟨q,rfl⟩:∃ q,r=a+q:=⟨r-a,by rw [add_sub_cancel]⟩
 obtain ⟨b,c,d⟩:=zKH h ⟨x,y⟩ sc top lo w ans ar
 exact ⟨b,c,ih q ar.1 d⟩
end KBNK.zA0.Zone
namespace KBNK.zA0.Zone
structure Key where
 zC4:Bool
 a:V
 k:V
 s:V
 p:V
 deriving DecidableEq,Repr
structure Row where
 key:Key
 rank:ℕ
 code:ℕ
 dest:V
 deriving Repr
structure Book where
 size:ℕ
 read:ℕ→ Row
 find:Key→ ℕ
def Book.has (b:Book) (x:Key) (zB2:ℕ):Bool:=
 let i:=b.find x
 let r:=b.read i
 decide (i< b.size∧r.key=x∧r.rank< zB2)
def zG7 (s:V):Bool:=
 decide (2≤ sum s∨(sum s=0∧0< s.1))
def zEI (k s p:V):Bool:=
 decide (sum k=1∧2≤ k.2∧p.2=k.2∧p.1≤ k.1-2) && zG7 s
def zCF (b:Book) (zB2:ℕ) (z:Bool) (a k s p:V):Bool:=
 zD3 a k s p &&
  (zEI k s p || (!z && zEI k.swap s.swap p.swap) ||
   (zC0 a k s p && zBj a k s p (fun q=>b.has ⟨z,a,k,s,q⟩ zB2)))
def boards (a d:ℤ):List ℤ:=
 if a=3∧d=-1 then [2,3] else [min 3 (a+d)]
def zFL (p d:ℤ):List ℤ:=
 if p=-5∧d=1 then [-5,-4] else [max (-5) (p+d)]
def zAA (a:V):Bool:=
 decide (0≤ a.1∧0≤ a.2∧0< sum a∧(a.1=3∨a.2=3∨sum a % 2=0))
def zA9 (b:Book) (z:Bool) (a k s p w:V):Bool:=
 (boards a.1 w.1).all fun x=>
 (boards a.2 w.2).all fun y=>
 (zFL p.1 (-w.1)).all fun u=>
 (zFL p.2 (-w.2)).all fun v=>
  !(zAA (x,y) && decide (zCb (x,y) (u,v))) ||
   zCF b 64 z (x,y) (k-w) s (u,v)
def zDV (s:V):V:=
 if s=W then X else if 0< sum s then R else s+(1,1)
def zGD (s:V):Bool:=decide (s=R∨s=W∨s=X)
def zHc (k s:V):Bool:=
 if s=R then decide (sum k<3)
 else if s=W then decide (sum k<2∧k.1<2)
 else if s=X then decide (sum k<3∧k.1<3)
 else decide (k≠s)
def zDg (a k p:V):Bool:=
 decide (2≤ a.1∧1≤ a.2∧
  ((p.1≤ -2∧-1≤ p.2∧p.2≤1∧(k=(1,0)∨k=(0,1)))∨
  (p=(-1,0)∧k=(1,0))))
def zCz (a k p:V):Bool:=
 decide (3≤ a.1∧p.2=1∧
  ((k=(0,1)∧p.1≤ -2)∨(k=(-1,2)∧p.1≤ -3)))
def zDY (a k s p:V):Bool:=
 decide (a=(2,0)∧s=R∧0≤ k.1∧k.1≤1∧0≤ k.2∧k.2≤2∧sum p≤ -1)
def zET (b:Book) (r:Row):Bool:=
 let ⟨z,a,k,s,p⟩:=r.key
 let v:=r.dest
 match r.code with
 | 0=>decide (step k v) && zHc v s && zCF b r.rank z a v s p
 | 1=>decide (zBS s∧zBS v∧leap s v∧v≠k∧
   0≤ a.1+v.1∧0≤ a.2+v.2∧v.1≤6∧v.2≤6) &&
   zCF b r.rank z a k v p
 | 2=>decide (1≤ a.1∧1≤ a.2∧0≤ sum s∧k≠(-1,-1)∧p≠(-1,-1)) &&
   zA9 b false a k (zDV s) p (-1,-1)
 | 3=>zGD s && decide (sum k<3) &&
   zCF b 64 z a k R p && zCF b 64 z a k (3,0) p
 | 5=>zG7 s && (zCz a k p || (!z && zCz a.swap k.swap p.swap))
 | 6=> !z && decide (s≠W∧2≤ sum s) &&
   (zDg a k p || zDg a.swap k.swap p.swap)
 | 7=>z && decide (a.1=2∧2≤ a.2∧zBS s∧
   k≠(-1,1)∧p≠(-1,1)∧s≠(-1,1)) &&
   zA9 b true a k (s-(-1,1)) p (-1,1)
 | 8=> !z && decide ((a=(3,0)∧v=(-1,1)∨a=(0,3)∧v=(1,-1))∧
   3≤ sum s∧s≠W∧s≠X∧k≠v∧p≠v) &&
   zA9 b false a k R p v
 | 9=>zDY a k s p || zDY a.swap k.swap s.swap p.swap
 | _=>false
def zFI (p:V) (base:ℕ) (pad:ℤ):ℕ:=
 (p.1+pad).toNat+base*(p.2+pad).toNat
def zAy (x:Key):ℕ:=
 x.zC4.toNat+2*zFI x.a 4 0+32*zFI x.k 8 2+
  2048*zFI x.s 16 1+524288*zFI x.p 16 5
def zEL (v base:ℕ) (pad:ℤ):V:=
 (↑(v % base)- pad,↑(v / base % base)- pad)
def zCW (count buckets offsets data:ℕ):Book where
 size:=count
 find x:=
  let i:=zAy x
  (i+((offsets >>> (i % buckets*13)) % 8192)) % count
 read i:=
  let w:=(data >>> (i*43)) % 8796093022208
  let key:=Key.mk (w % 2==1) (zEL (w >>> 1) 4 0) (zEL (w >>> 5) 8 2)
   (zEL (w >>> 11) 16 1) (zEL (w >>> 19) 16 5)
  ⟨key,(w >>> 27) % 64,(w >>> 33) % 16,zEL (w >>> 37) 8 2⟩
def zEn (b:Book) (i:ℕ):Bool:=
 let r:=b.read i
 decide (b.find r.key≠i) || zET b r
def zAQ (b:Book) (start:ℕ):ℕ→ Bool
 | 0=>true
 | n+1=>zEn b (start+n) && zAQ b start n
theorem zAU {b:Book} {start count:ℕ} (ok:zAQ b start count)
  (i:ℕ) (lo:start≤ i) (hi:i< start+count):zEn b i:=by
 induction count with
 | zero=>lia
 | succ n ih=>
  rw [zAQ,Bool.and_eq_true] at ok
  by_cases h:i=start+n
  ·rw [h];exact ok.1
  exact ih ok.2 (by lia)
def Book.zAV (b:Book):=∀ i,i< b.size→ zEn b i
theorem zOw {b:Book} {x:Key} {bound:ℕ} (h:b.zAV) (g:b.has x bound):
  ∃ r,r.key=x∧r.rank< bound∧zET b r:=by
 unfold Book.has at g
 obtain ⟨hi,eq,le⟩:=of_decide_eq_true g
 refine ⟨_,eq,le,?_⟩
 have c:=h _ hi
 simp only [zEn,eq,ne_eq,not_true_eq_false,decide_false,Bool.false_or] at c
 exact c
end KBNK.zA0.Zone
namespace KBNK.zA0.Zone
structure Room (n:ℕ) (a:V):Prop where
 left:0≤ a.1
 bottom:0≤ a.2
 pos:0< sum a
 zBx:sum a % 2=0
 zAZ:a.1+a.2+40≤ n
def zND (b:Book):Bool:=
 [(-2,-1),(-2,0),(-2,1),(0,-1)].all fun p=>
  b.has ⟨false,(3,3),(1,1),R,p⟩ 64
def zIe (b:Book):Bool:=
 [2,3].all fun x=> [1,2,3].all fun y=>
 [(-5:ℤ),-4,-3,-2,-1].all fun i=> [(-1:ℤ),0,1].all fun j=>
 [(1,0),(0,1)].all fun k=>
  !(zAA (x,y) && decide (zCb (x,y) (i,j)) && zDg (x,y) k (i,j)) ||
  b.has ⟨true,(x,y),k,W,(i,j)⟩ 64
def zGY (b:Book) (i:ℕ):Bool:=
 let r:=b.read i
 decide (r.code≠2∨r.key.a≠(1,1))
structure zBG (b:Book):Prop where
 zBr:b.zAV
 smallEnd:∀ i,i< b.size→ zGY b i
 openOK:zND b
 entryOK:zIe b
variable {n:ℕ} {b:Book} {a k s p q t:V} {z:Bool}
theorem Room.zJm (h:Room n a):zAA (cap a):=by
 obtain ⟨_,_,_,_,_⟩:=h
 unfold zAA
 apply decide_eq_true
 simp only [cap,sum] at*
 lia
theorem zHT (f:fits n (a+p)):zCb (cap a) (cut p):=by
 simp only [fits,Prod.fst_add,Prod.snd_add,zCb,cap,cut] at f ⊢
 lia
theorem zBN (h:zBG b) (r:Room n a) (f:fits n (a+p))
  (e:zDg (cap a) k (cut p)):b.has ⟨true,cap a,k,W,cut p⟩ 64:=by
 have v:=h.entryOK
 unfold zIe at v
 have g:=e
 unfold zDg at g
 replace g:=of_decide_eq_true g
 have kq:k=(1,0)∨k=(0,1):=by tauto
 have xl:(cap a).1 ∈ ([2,3]:List ℤ):=by
  simp only [cap,List.mem_cons,List.not_mem_nil,or_false] at g ⊢;lia
 have yl:(cap a).2 ∈ ([1,2,3]:List ℤ):=by
  simp only [cap,List.mem_cons,List.not_mem_nil,or_false] at g ⊢;lia
 have il:(cut p).1 ∈ ([-5,-4,-3,-2,-1]:List ℤ):=by
  simp only [cut,Prod.ext_iff,List.mem_cons,List.not_mem_nil,or_false] at g ⊢;lia
 have jl:(cut p).2 ∈ ([-1,0,1]:List ℤ):=by
  simp only [cut,Prod.ext_iff,List.mem_cons,List.not_mem_nil,or_false] at g ⊢;lia
 have kl:k ∈ ([(1,0),(0,1)]:List V):=by simpa using kq
 simp only [List.all_eq_true] at v
 have w:=v _ xl _ yl _ il _ jl _ kl
 exact (Bool.or_eq_true_iff.mp w).resolve_left (by
  change ¬ (! (zAA (cap a) && decide (zCb (cap a) (cut p)) && zDg (cap a) k (cut p)))=true
  simp [r.zJm,zHT f,e])
def zCv (z:Bool) (a:V):ℤ:=
 if z then a.1 else sum a+(if a.1=0∨a.2=0 then 2 else 1)
def zC3 (z:Bool) (a:V) (y:Bool) (d:V):=
 sum d< sum a∨sum d=sum a∧zCv y d< zCv z a
def zE5 (n:ℕ) (b:Book) (z:Bool) (a:V):=
 ∀ k s t p:V,fits n (a+t)→ fits n (a+p)→ k≠t→ zAz s t→
  (s=W→ z=true)→ b.has ⟨z,cap a,k,s,cut p⟩ 64→ Win n (a+k) a (a+t) (a+p)
def zBP (n:ℕ) (b:Book) (z:Bool) (a:V):=
 ∀ y d,Room n d→ zC3 z a y d→ zE5 n b y d
theorem zOb (h:zBG b) (r:Room n a) (sol:zE5 n b true a)
  (ha:2≤ a.1) (hb:1≤ a.2) (ft:fits n (a+t)) (hs:zAz W t):
  zHA n a.1 a.2 (a+t):=by
 intro q f l u x
 let p:=q-a
 have pe:a+p=q:=add_sub_cancel _ _
 have fp:fits n (a+p):=pe.symm ▸ f
 have first (k:V) (hk:k=(1,0)∨k=(0,1)) (e:k=(0,1)→ q.1≤ a.1-2):
   Win n (a+k) a (a+t) q:=by
  rw [← pe]
  refine sol k W t p ft fp ?_ hs (fun _=>rfl) (zBN h r fp ?_)
  ·have ht:2≤ sum t∨sum t=0∧2≤ t.1:=by simpa [zAz,W,R] using hs
   simp only [sum,Ne,Prod.ext_iff] at ht hk ⊢;lia
  ·unfold zDg
   apply decide_eq_true
   simp only [cap,cut,p,Prod.fst_sub,Prod.snd_sub,Prod.ext_iff] at hk e ⊢
   lia
 constructor
 ·rw [show (a.1+1,a.2)=a+((1,0):V) by ext <;> simp]
  exact first _ (Or.inl rfl) (by simp)
 ·intro v
  rw [show (a.1,a.2+1)=a+((0,1):V) by ext <;> simp]
  exact first _ (Or.inr rfl) (fun _=>v)
theorem zLi (h:Held n k a t p):Held n k.swap a.swap t.swap p.swap:=by
 obtain ⟨f,act,next⟩:=h
 refine ⟨?_,?_,?_⟩
 ·simp only [zB1,zCG,Ne,Prod.swap_inj,far,Prod.fst_swap,Prod.snd_swap]
  unfold zB1 far at f
  tauto
 ·rcases act with c|⟨q,u⟩
  ·exact Or.inl (zHi.mpr c)
  exact Or.inr ⟨_,zF7.mpr u⟩
 intro q u
 have aq:zBk n k a t p q.swap:=zF7.mp (by simpa using u)
 obtain ⟨e,d,w⟩:=next _ aq
 exact ⟨fun h=>e (by rw [h,Prod.swap_swap]),fun h=>d (by rw [h,Prod.swap_swap]),
  by simpa using zFF w⟩
theorem zIf (h:zBG b) (r:Room n a) (ih:zBP n b z a)
  (ft:fits n (a+t)) (rs:rear a.1 a.2 (a+t))
  (j:ℤ) (hj:1≤ j) (e:j≤ a.1-2):
  Face n (a.1-j) (a.2+j) (a+t):=by
 let d:V:=(a.1-j,a.2+j)
 let u:V:=(t.1+j,t.2-j)
 have eq:d+u=a+t:=by simp only [d,u,Prod.ext_iff,Prod.fst_add,Prod.snd_add];lia
 have zero:=r.bottom
 have room:=r.zAZ
 have rd:Room n d:=by
  have pos:=r.pos
  have par:=r.zBx
  constructor <;> simp only [d,sum] at* <;> lia
 have zB9:zC3 z a true d:=by
  simp only [zC3,zCv,d,sum]
  split_ifs <;> lia
 have su:zAz W u:=by
  simp only [rear,Prod.fst_add,Prod.snd_add] at rs
  simp [zAz,W,R,sum,u];lia
 have fd:fits n (d+u):=eq.symm ▸ ft
 have l:=zOb h rd (ih _ _ rd zB9) (by unfold d;simp;lia)
  (by unfold d;simp;lia) fd su
 rw [eq] at l
 exact face (by lia) (by lia) (by lia) ft (by
  simp only [rear,Prod.fst_add,Prod.snd_add] at rs ⊢;lia) l
theorem zHa (h:zBG b) (r:Room n a) (ih:zBP n b z a)
  (ft:fits n (a+t)) (fp:fits n (a+p)) (hs:zAz s t)
  (test:zEI k s (cut p)):Held n (a+k) a (a+t) (a+p):=by
 unfold zEI zG7 at test
 obtain ⟨v,g⟩:=Bool.and_eq_true_iff.mp test
 replace v:=of_decide_eq_true v
 replace g:=of_decide_eq_true g
 simp only [sum,cut] at v g
 obtain ⟨sk,y,l,x⟩:=v
 have rs:rear a.1 a.2 (a+t):=by
  simp only [rear,Prod.fst_add,Prod.snd_add]
  rcases zCi s hs with ⟨_,m⟩|⟨_,m⟩|⟨_,m⟩|⟨_,rfl⟩
  all_goals first | unfold sum at m;lia | lia
 simp only [fits,Prod.fst_add,Prod.snd_add] at fp
 have v:=r.zAZ
 have w:=zKl r.left r.bottom (by lia) ft rs (zIf h r ih ft rs)
  (i:=k.2) (x:=a.1+p.1) y (by lia) (by lia)
 rw [show (a.1+1-k.2,a.2+k.2)=a+k by
    simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add,and_true];lia,
   show (a.1+p.1,a.2+k.2)=a+p by
    simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add,true_and];lia] at w
 exact w
theorem Room.swap (r:Room n a):Room n a.swap:=by
 obtain ⟨_,_,_,_,_⟩:=r
 constructor <;> simp only [sum,Prod.fst_swap,Prod.snd_swap] at* <;> lia
theorem zFP (ih:zBP n b false a):zBP n b false a.swap:=by
 intro y d r e
 apply ih _ _ r
 unfold zC3 zCv at e ⊢
 simp only [sum,Prod.fst_swap,Prod.snd_swap] at*
 split_ifs at* <;> lia
theorem zM2 (h:zAz s t) (hw:s≠W):
  zAz s.swap t.swap∨2≤ sum t:=by
 rcases zCi s h with ⟨rfl,g⟩|⟨e,_⟩|⟨_,g⟩|⟨c,rfl⟩
 ·right;lia
 ·contradiction
 ·right;lia
 ·left
  unfold zAz
  obtain ⟨u,v,w⟩:=c
  have e:t.swap≠R:=fun h=>u (congrArg Prod.swap h)
  have f:t.swap≠W:=fun h=>v (congrArg Prod.swap h)
  have g:t.swap≠X:=fun h=>w (congrArg Prod.swap h)
  simp only [if_neg e,if_neg f,if_neg g]
theorem zF0 {zB2:ℕ} (h:zBG b) (r:Room n a) (ih:zBP n b z a)
  (ft:fits n (a+t)) (fp:fits n (a+p)) (ne:k≠t)
  (hs:zAz s t) (hw:s=W→ z=true)
  (test:zCF b zB2 z (cap a) k s (cut p))
  (next:∀ q,fits n (a+q)→ b.has ⟨z,cap a,k,s,cut q⟩ zB2→
   Win n (a+k) a (a+t) (a+q)):Held n (a+k) a (a+t) (a+p):=by
 simp only [zCF,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at test
 obtain ⟨g,(run|⟨rfl,run⟩)|⟨act,ans⟩⟩:=test
 ·exact zHa h r ih ft fp hs run
 ·have f:fits n (a.swap+t.swap):=zCG.mpr ft
  have u:fits n (a.swap+p.swap):=zCG.mpr fp
  have w:Held n (a.swap+k.swap) a.swap (a.swap+t.swap) (a.swap+p.swap):=by
   rcases zM2 hs (by intro e;cases hw e) with g'|l
   ·exact zHa h r.swap (zFP ih) f u g' run
   ·have rep:zAz W t.swap:=by
     simp only [zAz,W,R,sum,Prod.fst_swap,Prod.snd_swap] at*
     norm_num
     lia
    have rt:zEI k.swap W (cut p.swap):=by
     exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp run).1,by decide⟩
    exact zHa h r.swap (zFP ih) f u rep rt
  exact zLi w
 ·exact zLj r.zAZ ⟨r.left,r.bottom⟩ hs ft ne fp g act ans next
theorem zHB (h:zBG b) (r:Room n a) (ih:zBP n b z a)
  (ft:fits n (a+t)) (fp:fits n (a+p)) (rs:rear a.1 a.2 (a+t))
  (g:zCz (cap a) k (cut p)):Win n (a+k) a (a+t) (a+p):=by
 unfold zCz at g
 replace g:=of_decide_eq_true g
 simp only [cap,cut] at g
 obtain ⟨ha,y,hy⟩:=g
 have yp:p.2=1:=by lia
 obtain ⟨x,_⟩:=fp
 have w:=zIf h r ih ft rs 1 le_rfl (by lia) (a.1+p.1) x
 rw [show a+p=(a.1+p.1,a.2+1) by ext <;> simp [yp]]
 rcases hy with ⟨rfl,l⟩|⟨rfl,l⟩
 ·rw [show a+((0,1):V)=(a.1+1-1,a.2+1) by ext <;> simp]
  apply make (shift (i:=1) (j:=1) le_rfl le_rfl (by lia) rs)
  rw [show a.1+1-1=a.1-1+1 by lia]
  exact w.1 (by lia)
 ·rw [show a+((-1,2):V)=(a.1+1-2,a.2+2) by ext <;> simp;lia]
  apply make (shift (i:=2) (j:=1) le_rfl (by decide) (by lia) rs)
  rw [show a.1+1-2=a.1-1 by lia,show a.2+2=a.2+1+1 by lia]
  exact w.2 (by lia)
end KBNK.zA0.Zone
namespace KBNK.zA0.Zone
variable {n:ℕ} {b:Book} {a k s p q t w:V} {z y:Bool}
theorem zIZ {x d:ℤ} (l:-1≤ d) (u:d≤1):
  min 3 (x+d) ∈ boards (min 3 x) d:=by
 unfold boards
 split <;> simp only [List.mem_cons,List.not_mem_nil,or_false] <;> lia
theorem zI1 {x d:ℤ} (l:-1≤ d) (u:d≤1):
  max (-5) (x-d) ∈ zFL (max (-5) x) (-d):=by
 unfold zFL
 split <;> simp only [List.mem_cons,List.not_mem_nil,or_false] <;> lia
theorem zJT (r:Room n (a+w)) (fp:fits n (a+p)) (dir:w ∈ zDC)
  (g:zA9 b z (cap a) k s (cut p) w):
  zCF b 64 z (cap (a+w)) (k-w) s (cut (p-w)):=by
 obtain ⟨_,x,u,y,v⟩:=zEq.mp dir
 simp only [zA9,cap,cut,List.all_eq_true] at g
 have d:=g _ (zIZ (x:=a.1) x u) _ (zIZ (x:=a.2) y v)
  _ (zI1 (x:=p.1) x u) _ (zI1 (x:=p.2) y v)
 have h:fits n (a+w+(p-w)):=by rwa [show a+w+(p-w)=a+p by abel]
 have e:zAA (cap (a+w)) && decide (zCb (cap (a+w)) (cut (p-w))):=by
  simp [r.zJm,zHT h]
 exact (Bool.or_eq_true_iff.mp d).resolve_left (by
  change ¬ (!(zAA (cap (a+w)) && decide (zCb (cap (a+w)) (cut (p-w)))))=true
  rw [e];decide)
theorem zLP (ih:zBP n b z a) (e:zC3 z a y q):zBP n b y q:=by
 intro j d r f
 exact ih j d r (by unfold zC3 at*;lia)
theorem zBy (h:zBG b) (ih:zBP n b z a) (r:Room n (a+w))
  (e:zC3 z a y (a+w)) (ft:fits n (a+t)) (fp:fits n (a+p))
  (ne:k≠t) (rep:zAz s (t-w)) (nw:s=W→ y=true)
  (dir:w ∈ zDC) (diagW:diag O w)
  (g:zA9 b y (cap a) k s (cut p) w):Win n (a+k) a (a+t) (a+p):=by
 have c:=zJT r fp dir g
 have eq (x:V):a+w+(x-w)=a+x:=by abel
 have ss:=zF0 h r (zLP ih e)
  (t:=t-w) (p:=p-w) (by rwa [eq]) (by rwa [eq])
  (by simpa using ne) rep nw c
  (fun u f g'=>ih y _ r e _ _ _ _ (by rwa [eq]) f
   (by simpa using ne) rep nw g')
 rw [eq,eq,eq] at ss
 refine make (Or.inr (Or.inl ⟨rfl,rfl,?_,?_⟩)) ss
 all_goals have hd:=zEq.mp dir
 all_goals simp only [line,Ne,Prod.ext_iff,Prod.fst_add,Prod.snd_add,diag,
  zAP,abs_eq_max_neg,O] at hd diagW ⊢
 all_goals lia
theorem zKT (hs:zAz s t) (nn:0≤ sum s):
  zAz (zDV s) (t-(-1,-1))∧zDV s≠W:=by
 rcases zCi s hs with ⟨rfl,g⟩|⟨rfl,g⟩|⟨rfl,g⟩|⟨c,rfl⟩
 all_goals try
  norm_num [zAz,zDV,R,W,X,sum] at g ⊢
  lia
 obtain ⟨_,nw,_⟩:=c
 unfold zDV
 rw [if_neg nw]
 split
 ·norm_num [zAz,R,W,sum] at*;lia
 ·simp only [zAz,sum,Ne,Prod.ext_iff,Prod.fst_add,Prod.snd_add,
   Prod.fst_sub,Prod.snd_sub,W,R,X] at*
  split_ifs <;> lia
theorem zNs (h:zBG b) (r:Room n a) (ih:zBP n b z a)
  (ft:fits n (a+t)) (fp:fits n (a+p)) (ne:k≠t) (hs:zAz s t)
  (a1:1≤(cap a).1) (a2:1≤(cap a).2) (nd:cap a≠(1,1))
  (nn:0≤ sum s) (g:zA9 b false (cap a) k (zDV s) (cut p) (-1,-1)):
  Win n (a+k) a (a+t) (a+p):=by
 obtain ⟨v,w⟩:=zKT hs nn
 apply zBy h ih _ _ ft fp ne v (fun he=>(w he).elim) (by decide) (by decide) g
 ·obtain ⟨_,_,_,_,_⟩:=r
  constructor <;> simp only [cap,Ne,Prod.ext_iff,sum,Prod.fst_add,Prod.snd_add] at* <;> lia
 ·left;simp only [sum,Prod.fst_add,Prod.snd_add];lia
theorem zNt (h:zBG b) (r:Room n a) (ih:zBP n b true a)
  (ft:fits n (a+t)) (fp:fits n (a+p)) (ne:k≠t) (hs:zAz s t)
  (a1:(cap a).1=2) (_a2:2≤(cap a).2) (c:zBS s)
  (g:zA9 b true (cap a) k (s-(-1,1)) (cut p) (-1,1)):
  Win n (a+k) a (a+t) (a+p):=by
 have e:t=s:=by
  simpa only [zAz,if_neg c.1,if_neg c.2.1,if_neg c.2.2] using hs
 subst t
 have m':zAz (s-(-1,1)) (s-(-1,1)):=by
  simp only [zAz,sum,Prod.ext_iff,Prod.fst_sub,Prod.snd_sub,R,W,X]
  split_ifs <;> lia
 apply zBy h ih _ _ ft fp ne m' (fun _=>rfl) (by decide) (by decide) g
 ·obtain ⟨_,_,_,_,_⟩:=r
  constructor <;> simp only [cap,sum,Prod.fst_add,Prod.snd_add] at* <;> lia
 ·simp only [zC3,zCv,sum,Prod.fst_add,Prod.snd_add];simp;lia
theorem zNu (h:zBG b) (r:Room n a) (ih:zBP n b false a)
  (ft:fits n (a+t)) (fp:fits n (a+p)) (ne:k≠t) (hs:zAz s t)
  (dir:cap a=(3,0)∧w=(-1,1)∨cap a=(0,3)∧w=(1,-1))
  (hi:3≤ sum s) (nw:s≠W) (nx:s≠X)
  (g:zA9 b false (cap a) k R (cut p) w):
  Win n (a+k) a (a+t) (a+p):=by
 have u:3≤ sum t:=by
  rcases zCi s hs with ⟨_,d⟩|⟨e,_⟩|⟨e,_⟩|⟨_,rfl⟩ <;> first | assumption | contradiction
 obtain ⟨_,_,_,_,_⟩:=r
 rcases dir with ⟨e,rfl⟩|⟨e,rfl⟩
 all_goals
  refine zBy h ih ?_ ?_ ft fp ne ?_ (fun he=>(by decide:R≠W) he |>.elim) (by decide) (by decide) g
  ·constructor <;> simp only [sum,cap,Prod.mk.injEq,Prod.fst_add,Prod.snd_add] at* <;> lia
  ·right
   simp [zCv,sum,cap] at e ⊢
   constructor
   ·lia
   ·split_ifs <;> lia
  ·simp only [zAz,if_true,sum,Prod.fst_sub,Prod.snd_sub] at u ⊢;lia
end KBNK.zA0.Zone
namespace KBNK.zA0.Zone
abbrev T:V:=(3,0)
inductive zEd (n:ℕ) (a:V):ℕ→ V→ Prop where
 | arrive:zEd n a 0 T
 | more {m t u}:leap t u→ high n (sum a+3) (a+u)→
   zEd n a m u→ zEd n a (m+1) t
variable {n m l:ℕ} {b:Book} {a k s p q t w:V} {z:Bool}
def Plan (n:ℕ) (a s t:V) (m:ℕ):=
 if zBS s then True else 0< m∧zEd n a m t
theorem zFT:leap (a+t) (a+w)↔leap t w:=by simp [leap]
theorem zLo {u:V} (path:zBM n (sum a+3) u (a+T)):
  ∃ m,zEd n a m (u-a):=by
 generalize e:a+T=v at path
 induction path with
 | endAt=>
  rw [← e,add_sub_cancel_left]
  exact ⟨0,.arrive⟩
 | @jump v y w _ l r ih=>
  obtain ⟨m,p⟩:=ih e
  refine ⟨m+1,.more ?_ ?_ p⟩
  ·apply (zFT (a:=a)).mp
   simpa only [add_sub_cancel] using l
  ·rw [add_sub_cancel]
   exact r.first
theorem zLU (r:Room n a) (ft:fits n (a+t)) (hs:zAz s t):
  ∃ m,Plan n a s t m:=by
 by_cases c:zBS s
 ·exact ⟨0,by simp [Plan,c]⟩
 have rearN:rear a.1 a.2 (a+t):=by
  simp only [rear,Prod.fst_add,Prod.snd_add]
  rcases zCi s hs with ⟨_,v⟩|⟨_,v⟩|⟨_,v⟩|⟨v,_⟩
  all_goals first | contradiction | unfold sum at v;lia
 obtain ⟨u,l,p⟩:=zNJ r.left r.bottom r.zAZ ft rearN (t:=a+T) (by
  have x:=r.left
  have y:=r.bottom
  have z:=r.zAZ
  simp only [high,fits,T,Prod.fst_add,Prod.snd_add];lia)
 obtain ⟨m,g⟩:=zLo p
 refine ⟨m+1,?_⟩
 rw [Plan,if_neg c]
 exact ⟨by lia,.more (zFT.mp (by rw [add_sub_cancel];exact l))
  (by rw [add_sub_cancel];exact p.first) g⟩
def zE4 (n:ℕ) (b:Book) (z:Bool) (a:V) (m l:ℕ):=
 ∀ k s t p:V,fits n (a+t)→ fits n (a+p)→ k≠t→ zAz s t→
  (s=W→ z=true)→ Plan n a s t m→ b.has ⟨z,cap a,k,s,cut p⟩ l→
  Win n (a+k) a (a+t) (a+p)
theorem zNi (h:zAz s t) (d:zHc k s):k≠t:=by
 unfold zHc at d
 unfold zAz at h
 split_ifs at h d <;> replace d:=of_decide_eq_true d
 all_goals simp only [sum,Ne,Prod.ext_iff] at d h ⊢;lia
theorem zLr (h:zBG b) (r:Room n a) (ih:zBP n b z a)
  (fp:fits n (a+p)) (less:∀ j< m,zE4 n b z a j 64)
  (d:zGD s) (zCn:Plan n a s t m) (sk:sum k<3)
  (g:zCF b 64 z (cap a) k R (cut p))
  (f:zCF b 64 z (cap a) k T (cut p)):Win n (a+k) a (a+t) (a+p):=by
 have nc:¬ zBS s:=by
  unfold zGD at d
  replace d:=of_decide_eq_true d
  unfold zBS
  tauto
 rw [Plan,if_neg nc] at zCn
 obtain ⟨e,i⟩:=zCn
 cases i with
 | arrive=>lia
 | @more j t u hop hi rest=>
  have ne:k≠u:=by
   simp only [high,Prod.fst_add,Prod.snd_add,sum,Ne,Prod.ext_iff] at hi sk ⊢;lia
  have stepN (v:V) (rep:zAz v u) (nw:v≠W)
    (pl:Plan n a v u j) (test:zCF b 64 z (cap a) k v (cut p)):
    Win n (a+k) a (a+t) (a+p):=by
   refine make (Or.inr (Or.inr ⟨rfl,rfl,zFT.mpr hop⟩))
    (zF0 h r ih hi.1 fp ne rep (fun e=>(nw e).elim) test ?_)
   exact fun q fq=>less j (by lia) k v u q hi.1 fq ne rep (fun e=>(nw e).elim) pl
  by_cases x:j=0
  ·subst j
   cases rest
   exact stepN T (by norm_num [zAz,T,R,W,X]) (by decide) (by simp [Plan,show zBS T by decide]) f
  ·have rep:zAz R u:=by
    simp only [zAz,if_true,sum]
    simp only [high,sum,Prod.fst_add,Prod.snd_add] at hi;lia
   exact stepN R rep (by decide) (by
    rw [Plan,if_neg (by decide:¬ zBS R)]
    exact ⟨by lia,rest⟩) g
theorem zJB (h:zBG b) (r:Room n a) (ih:zBP n b false a)
  (ft:fits n (a+t)) (fp:fits n (a+p)) (ne:k≠t) (hi:2≤ sum t)
  (l:zDg (cap a) k (cut p)):Win n (a+k) a (a+t) (a+p):=by
 have u:=r.bottom
 have less:zC3 false a true a:=by
  right;refine ⟨rfl,?_⟩
  simp [zCv,sum];split <;> lia
 refine ih true a r less k W t p ft fp ne ?_ (fun _=>rfl) (zBN h r fp l)
 simpa [zAz,W,R] using (Or.inl hi:2≤ sum t∨sum t=0∧2≤ t.1)
theorem zIx (r:Room n a) (ft:fits n (a+t)) (fp:fits n (a+p))
  (hi:3≤ sum t) (l:zDY (cap a) k R (cut p)):
  Win n (a+k) a (a+t) (a+p):=by
 unfold zDY at l
 replace l:=of_decide_eq_true l
 simp only [cap,cut,sum,Prod.mk.injEq] at l
 have e:a=(2,0):=by simp only [Prod.ext_iff];lia
 have room:=r.zAZ
 subst a
 refine zKF (by lia) ⟨ft,?_⟩ ?_ ?_
 all_goals simp only [sum,fits,Prod.fst_add,Prod.snd_add] at fp hi ⊢;lia
theorem zIq (hs:zAz s t) (w:s≠W) (v:2≤ sum s):
  2≤ sum t:=by
 rcases zCi s hs with ⟨_,u⟩|⟨e,_⟩|⟨_,u⟩|⟨_,rfl⟩ <;> first | contradiction | lia
theorem zJR (h:zBG b) (r:Room n a) (ih:zBP n b z a)
  (ft:fits n (a+t)) (fp:fits n (a+p)) (hs:zAz s t)
  (hw:s=W→ z=true) (ns:2≤ sum s)
  (v:zCz (cap a) k (cut p)∨z=false∧zCz (cap a).swap k.swap (cut p).swap):
  Win n (a+k) a (a+t) (a+p):=by
 rcases v with v|⟨rfl,v⟩
 ·apply zHB h r ih ft fp _ v
  simp only [rear,Prod.fst_add,Prod.snd_add]
  rcases zCi s hs with ⟨_,u⟩|⟨_,u⟩|⟨_,u⟩|⟨_,rfl⟩
  all_goals simp only [sum] at*;lia
 ·have u:=zIq hs (by intro e;cases hw e) ns
  have g:Win n (a.swap+k.swap) a.swap (a.swap+t.swap) (a.swap+p.swap):=by
   apply zHB (k:=k.swap) (p:=p.swap) (t:=t.swap) h r.swap (zFP ih) (zCG.mpr ft) (zCG.mpr fp) _ v
   left
   simp only [sum,Prod.fst_add,Prod.snd_add,Prod.fst_swap,Prod.snd_swap] at u ⊢
   lia
  exact zFF g
def zGh (b:Book) (i:ℕ):Bool:=
 let r:=b.read i
 decide (r.code≠5∨2≤ sum r.key.s)
def zEa (b:Book):=∀ i,i< b.size→ zGh b i
theorem zMF (h:zBG b) (r:Room n a) (ih:zBP n b z a)
  (ft:fits n (a+t)) (fp:fits n (a+p)) (ne:k≠t) (hs:zAz s t)
  (hw:s=W→ z=true) (pl:Plan n a s t m)
  (less:∀ j< m,zE4 n b z a j 64) (next:zE4 n b z a m l)
  (code:ℕ) (d:V)
  (nd:code≠2∨cap a≠(1,1)) (nh:code≠5∨2≤ sum s)
  (ok:zET b ⟨⟨z,cap a,k,s,cut p⟩,l,code,d⟩):
  Win n (a+k) a (a+t) (a+p):=by
 unfold zET at ok
 dsimp only at ok
 split at ok <;> try simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at ok
 ·obtain ⟨⟨st,sep⟩,g⟩:=ok
  have no:=zNi hs sep
  refine make (K:=a+d) (B:=a) (S:=a+t)
   (Or.inl ⟨zF3.mpr (of_decide_eq_true st),rfl,rfl⟩)
   (zF0 h r ih ft fp no hs hw g ?_)
  exact fun q f=>next d s t q ft f no hs hw pl
 ·obtain ⟨e,g⟩:=ok
  obtain ⟨c,v,l',nk,x,y,u,w⟩:=of_decide_eq_true e
  have eq:t=s:=by simpa only [zAz,if_neg c.1,if_neg c.2.1,if_neg c.2.2] using hs
  subst t
  have fd:fits n (a+d):=by
   have:=r.zAZ
   have:=r.left
   have:=r.bottom
   simp only [cap,fits,Prod.fst_add,Prod.snd_add] at x y ⊢;lia
  have rep:zAz d d:=by simp only [zAz,if_neg v.1,if_neg v.2.1,if_neg v.2.2]
  refine make (K:=a+k) (B:=a) (S:=a+d)
   (Or.inr (Or.inr ⟨rfl,rfl,zFT.mpr l'⟩))
   (zF0 h r ih fd fp (Ne.symm nk) rep (fun e=>(v.2.1 e).elim) g ?_)
  exact fun q f=>next k d d q fd f (Ne.symm nk) rep (fun e=>(v.2.1 e).elim)
   (by simp [Plan,v])
 ·obtain ⟨e,g⟩:=ok
  obtain ⟨x,y,u,_⟩:=of_decide_eq_true e
  exact zNs h r ih ft fp ne hs x y (nd.resolve_left (by simp_all)) u g
 ·obtain ⟨⟨⟨v,u⟩,g⟩,f⟩:=ok
  exact zLr h r ih fp less v pl (of_decide_eq_true u) g f
 ·exact zJR h r ih ft fp hs hw (nh.resolve_left (by simp_all)) ok.2
 ·obtain ⟨⟨rfl,u⟩,g⟩:=ok
  obtain ⟨x,y⟩:=of_decide_eq_true u
  have ht:=zIq hs x y
  rcases g with g|g
  ·exact zJB h r ih ft fp ne ht g
  have w:Win n (a.swap+k.swap) a.swap (a.swap+t.swap) (a.swap+p.swap):=
   zJB (k:=k.swap) (t:=t.swap) (p:=p.swap) h r.swap (zFP ih)
    (zCG.mpr ft) (zCG.mpr fp) (by simpa)
    (by simp [sum,add_comm] at ht ⊢;exact ht) g
  exact zFF w
 ·obtain ⟨⟨rfl,e⟩,g⟩:=ok
  obtain ⟨x,y,v,_⟩:=of_decide_eq_true e
  exact zNt h r ih ft fp ne hs x y v g
 ·obtain ⟨⟨rfl,e⟩,g⟩:=ok
  obtain ⟨x,y,v,u,_⟩:=of_decide_eq_true e
  exact zNu h r ih ft fp ne hs x y v u g
 ·rcases ok with g|g
  ·have u:=g
   unfold zDY at u
   have eq:=(of_decide_eq_true u).2.1
   subst s
   exact zIx r ft fp (by simpa [zAz] using hs) g
  have u:=g
  unfold zDY at u
  have eq:s=R:=congrArg Prod.swap (of_decide_eq_true u).2.1
  subst s
  have hi:3≤ sum t:=by simpa [zAz] using hs
  have w:=zIx (a:=a.swap) (t:=t.swap) (k:=k.swap) (p:=p.swap)
   r.swap (zCG.mpr ft) (zCG.mpr fp)
   (by simp [sum,add_comm] at hi ⊢;exact hi) g
  exact zFF w
 ·contradiction
theorem zMD (h:zBG b) (u:zEa b) (r:Room n a)
  (ih:zBP n b z a):zE5 n b z a:=by
 have allPlans (m l:ℕ):zE4 n b z a m l:=by
  induction m using Nat.strong_induction_on generalizing l with
  | h m prev=>
   induction l using Nat.strong_induction_on with
   | h l earlierRank=>
    intro k s t p ft fp ne hs hw pl zBr
    let i:=b.find ⟨z,cap a,k,s,cut p⟩
    unfold Book.has at zBr
    obtain ⟨le,eq,lt⟩:=of_decide_eq_true zBr
    have nd:=h.smallEnd i le
    have nh:=u i le
    have g:=h.zBr i le
    change (b.read i).key=_ at eq
    have fi:b.find (b.read i).key=i:=by rw [eq]
    simp only [zEn,fi,ne_eq,not_true_eq_false,decide_false,Bool.false_or] at g
    have test:zET b ⟨⟨z,cap a,k,s,cut p⟩,(b.read i).rank,(b.read i).code,(b.read i).dest⟩:=by
     rw [← eq]
     exact g
    unfold zGY at nd
    unfold zGh at nh
    replace nd:=of_decide_eq_true nd
    replace nh:=of_decide_eq_true nh
    rw [eq] at nd nh
    exact zMF h r ih ft fp ne hs hw pl (fun j v=>prev j v 64)
     (earlierRank _ lt) _ _ nd nh test
 intro k s t p ft fp ne hs hw g
 obtain ⟨m,pl⟩:=zLU r ft hs
 exact allPlans m 64 k s t p ft fp ne hs hw pl g
theorem zD6 (h:zBG b) (u:zEa b) (r:Room n a) (z:Bool):
  zE5 n b z a:=by
 generalize e:(sum a).toNat=i
 induction i using Nat.strong_induction_on generalizing a z with
 | h i outer=>
  generalize l:(zCv z a).toNat=j
  induction j using Nat.strong_induction_on generalizing a z with
  | h j inner=>
   apply zMD h u r
   intro y d rd earlier'
   have p:=rd.pos
   rcases earlier' with less|⟨same,less⟩
   ·exact outer _ (by lia) rd y rfl
   ·have l₀:0≤ zCv y d:=by
     have x:=rd.left
     unfold zCv;split_ifs <;> lia
    exact inner _ (by lia) rd y (by lia) rfl
theorem zLW (h:zBG b) (u:zEa b) {x y:ℤ}
  (hx:10≤ x) (hy:10≤ y) (e:Even (x+y)) (zAZ:x+y+40≤ n):
  zGc n x y:=by
 intro p l
 let a:V:=(x,y)
 have r:Room n a:=by
  obtain ⟨j,g⟩:=e
  constructor <;> simp only [a,sum] <;> lia
 have f:fits n p:=by unfold fits;lia
 have member:p-a ∈ ([(-2,-1),(-2,0),(-2,1),(0,-1)]:List V):=by
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.ext_iff,Prod.fst_sub,Prod.snd_sub,a]
  lia
 have tab:=List.all_eq_true.mp h.openOK (p-a) member
 have capA:cap a=(3,3):=by simp only [cap,a,Prod.mk.injEq];lia
 have cutP:cut (p-a)=p-a:=by
  simp only [cut,a,Prod.ext_iff,Prod.fst_sub,Prod.snd_sub];lia
 change Win n (a+(1,1)) a (a+(9,25)) p
 have w:=zD6 h u r false (1,1) R (9,25) (p-a)
  (by simp only [fits,a,Prod.fst_add,Prod.snd_add];lia)
  (by rwa [add_sub_cancel]) (by decide) (by norm_num [zAz,R,sum])
  (by simp [R,W]) (by rw [capA,cutP];exact tab)
 rwa [add_sub_cancel] at w
end KBNK.zA0.Zone
namespace KBNK.zA0.Zone
def zAB:Book:=zCW 4421 1151 0x4000a02f00902300f400028703500a44af09801e007c09400f00ec05413b003801c3380010da86480360c2011800009a000025027801c32a01c001011c129000006c0ec430015000400000203f805012e26800082c40520e600f000013601200e801001a00d008800401200900001282c807100380b80a805700580083c800a00081b40a801e09f00fc1d6074003000002202f01000001cc10b005826c04a00203604f800015f00e800001a003000014c00c0b3004801401800808680b075e02e000000005c00b006000007e07103f006c0401cf00984ac0e6007004801401405502c80b0038142046800000004c0368004012000036006409a08401800687ca03f23080680100e4001004c00403f04980040020ae00081840b627800a000008401a003000408011700280000021ff0000040974021005801803c05d00a817083601200180142b00fa00380b00003ab061800000a069006800c0160e80630aac08a00000000100003ba004802c00c05a003810498e06b059033802002502600d006e047004001803a04401e83ac1ea0e301d00002582c21d1805801e0b402c00642fe006028801426804f000013421c00f008000000800000000640d825b007804804802f01b809c0221e1004800c11215300c000c02c007029802800000000280c800001b006000008e001009801800845602301cc0d602b00280401f406812680200fe01301080ec0b802401580e8000059000800402a02400a80080360d301200181b0000000803c5a202e000800011401800002d40c001001f00f007a05e000007c034003000800401201600880100060030018310062005028000c01a000019005402a01c0138b8c02204506900840221650060004018001066800801e26101200080ee01c04e003c0aa038006000804c016005003c24e156280800800600600280ac29207304900fc000058004001800207800081443581a500500b02c606200200502a6011034079c2ce000000009800000b00800380ee204000834c0d800306180040da00001b001402628f009801406a00100280c403427002b00f809e34300f006805200c0150000000342003009802401c008800800406d000000000000101c801816224900b000807a18401b806006c044000001c08c02e025800800a005000000800245500400480020120010034010018001000400c000006801000000006600340b434f020001c00000b010804c13000007d80000000a800e801401c08d002006800a02e00c009005a00001000040d603b000000803c015009000c04a021063003009800002100000040000000018012000009002c032002006810802002420a0028006001005004405000000301f400202204e80140140000008030002006026000402201f00a007c02018c00f0004002076003000000405500000800aa35305a00289f811c003009c01e006000800000e00f00200040100000030014000057000007800006201c043806806200b0170000000007946000009e002015401802400000006be02c00e00fc000000003003007400e00080bc15e02a00a80000280740008088166045005812c062022006007403604000b00440120cd00000140660d000e0018002005014802c04c0190088044028051003001800c176002800400c0ad00300280d2006002005c058002001802c04c071002800001002b002000800803224b000009601d0010000026005000000000a006000000007004e002806800004200100d805e06400180a403a061012805c01406d004820400001d0050018090056000000002401800980604ac00000780c405c000001001002800001580ac022027003000007400300b009c012008002003c09e007003006802a00c002005001a000001000400000003e803c00a01800e80cc004013000812000c001001000000000a0000008054000001800c00404000b00440020050000000000000005801800201e0038140080015007002c002071008000000400001080e000000400000a400400b0028020044000009802801a0640108050000000000005c0be015005000805605500100d4012065011010c03206b00481840d4000004000400e077003801004001901b00082f0001004801400400a007835c0440d2007807c01802b019814035c08d000800400200c008803002801d000801c006000001000c028003000000000000a00000400320160018000000026000000002206e00082740040100008000000007009005400000a005800c05c00600c8004006008001800404e01000400d0006011000801c0fc008000000000000500e8008052000001800001e01200380040ce0150148168018005000809400000c01e0010000005000800c0000180058044018066000805c0a600d001802000800000600100dc02600281e802a00103d800401600b000000000000c000806800e016001804427a04b000001002e001000000001a00600000000ec01a000011800c000006800000000400580280120050048034004002010800000000b00380100140310030000002001012000000e00702c8000018031001807c00201502c802800c021071003400a0090008014072011 0x16262a0a27d498154144f8d88ea8289be1005c5058796242a0a277498154144ec5898a8289d590090c51873401314426f48c125996f491826332cf8302cd08cbbb40121994544c0241142ec9102288256d3008da65bd24c0aa0a26e680262998ec91828532a7923049e64ce246093cc99e4d8105994fc60022e28a78c0045c514d3401314cc6e48c127993350806293357123049e64cc26c082cca7a84020399abc60024f325f1260546653b2440908a43e640362026aed004c5331f8b008d0503d34011889c7648c1429952cd0046428df92304c6653ba460a14ca8e48c142994ee98042932e79260580c93f260129cc97e2c4843144ee9804a428a7926050c513a18008b8a27e48c154776ec91820b32a6923045a64dc180102ccab83002059957860024f325f926050a653b180102ccaba680262998cc93028664d5126050a653f3401219945c48c142994fe9804a7325d9a0218c8d3bc6212989a7c4881121433c9182c533179a02148513bc6212989a74680232146ec98048628659a0098c522b2460a14ca6f498160324ec9182c5331592204c4091ba460b14cc4e4c02209973c91028426cf93008da65ce3401b109c7e498142994dc9b020b329f13008da65cf2440990a35e48c1629988c910224285fd260580c9372440890a17e48c140886bed0044b331f1230416654e340112ccc7a48c1059953091026428d7d900d8809afa6011b4cb9648c140886ae9282c5330f92305462137a460a8c4277488132146aed0044b3317925058a6617246082cca786802259987c918201325fda0098c522a24409889c3e4c03421373d08048133579a00896662d2601a109b964c02431453c98068426e392205084da726a08b4c99c680243328acd0044b3317130094e64ba2460a8ccb364881604161e98046d32e6930090c514e2601218a2964d41061433891824132df923040264cf2440990a33e4881101487c60046332af9c10d88099fb401180a37684024099aacd004866517a10090266a7260112ccb9a4c0243145289804a732659220448502f8401118a07f4c020614538d00486650f12205084daf2601218a28e4c0236997289b026d32d5926050c513b2601a9cc97f6802631489c930286289f0b1210c513fa46098cca9e48c151884fed0044b330f123048265af24c0a18a27e84020399ab8918201325f9900840522f3401318a45c2c4b43144fa91824132d7d30250c8daea60129cc97c488123232fad00486650f93008da65ab9625a18a2753002319956c9a822d326693008da65ba2601030a29e4d41169933cd00486650d9a0190c5137a4c0a18a26e488125432ba91824132cf9300c18514c3401b18a4464c0d54142fa9a820c289f12205084d9b2601030a29a4c0236996f898046d32dd935045a64cc340128ccc6e6003422285e91820733179a00916663f24608b4c97c680251998fc98048228659a0098c51ba24608b4c97e48c1319952cd00481331f9350418513f26c09b4cb5448c151998acd004a3331d9350418513d2440a109b2e488101142fcc806c4048fda00946663326a0830a2782c4854234ee918263329fd3604da65af2460a8ccc5e48c131994fc9b026d32d6923051665bb3401108a37e48c1519988c9b026d32d722121508d3aa6011b4cb556602521488d1090a8469f522040450cf26012a0a19e494162996aee09c6c049d5220451043da460a8ccc26680225996789804a8286592505884e1b2460a8ccc3684033499abc918263329d8c0045c50dc46212989a7e48c1519989cc806c42717a1005c666af24608a4cc3e8c4253134dcd00429331fa100d84522346212989a76680214998f8d00429331e930255050bba460a8ccc3e48c142992ec9804a8285f8a0290c503bc200b8ccd568405532269e9812a8285fd22048451afa440908a35e4c0254142f8d0042a2916910114409afa4409889b5648c114998bc8808a204d5da0098a65b724c0a8ccb564c0254142e89182a3330b92304da654f24c0b18a3545004369957c501a86285f53008c8514b26c092ccb5e488105992ff0802e310d5da0098a65bf3401318a37e6c0354998f89282c532d79230452662d2460a0442775004369957891822933171a0098a65bb2440a8813374d4136994f898046428a7923050a64cf2440908a33e48c105992f891828133159220544099fa60112ccb9c680362138dc9182a332d1930094665cf2440990a277494163146ae91024b105f523050a64cb2460b14cb364881422265e91024b105fd23041664dc18008b8a17e6602521484c918285325fd2204c8513fb401314cb6684017199a9cd004a42915925058a65afa440990a27648c140884fe918229330f1a00948522f2460a04426f4881510263e918285325f92204c8513f2601130a37c4941629969e91026226cf8c00882655f24a0b14cb4e8c4242134dc91026446d5da00948522724409889b5e4881510262e9a826d329fa1005c621af9405218a1772c02211453c918207330f92204510caea4c0a19935c488105992fa910282290dd23041664cf2460a04cc3648c10599334d004a4290d923049665be24409889b364941629968c91820b326723109084d3b2460904ca9e48c1629967c91820b32661a00948521f3401204cc764c0243142fcd004c628dd9230551ddbd246082cc97e680362138ec9182a8eedf9230551ddbe3201b109c564d8125996b4c804822915926050cc9a73201b101237680240998dc91826332679a0094852172460aa3bb7448c120994fe9b024b32d71230482653f3401080a37e680215148bcd0042a2917126050cc9af2460a04cc5e4c02431433c500a86469d535041850cf28021b4caba50033699570d006c628d9926050cc9ab340112ccb3e680263146f8918281331392304da654b1402a191a7d8c4242134fc5896c628d55a0080e663f2460a04cc2e6802151487c9282c4270f9a00854521e246098cc996680263146dcc806c427139230502661f24609b4ca9a680203998f891826d32a6122050889a7a4a0b18a35f280d43142ea5c040c286e126058c51ae2440a889c3e48c136995389b022932d792304da654a24a0b18a35e280a43142fe91022028d7cb12d8c51aea440880a35e4c0243142f89282c628d3d2904da654826042998b554c0226146fc9282c628d5925058c51a34200b8c434f4c02519972c980486285d136049851af26a09b4ca7a4d8136994e89282c628d392304da653aa460a8ccb5f4c0853316ba9804a332e3935041850cd24c0aa1927648c151996fc9182a332d992505884e172601130a37a4d8136994ec9302a8649d135041850cc3401290a36e498154324f89a826d329e12304da653ba440880a33e48c151996ec18040c285f930094664cb3601a2cca96498154324fc918263325f9230546659f2460a8ccb57680351138ac5804686426d23054665b72440908a27fb04a53224ea9302c5329da1005c666a324608b4c87ab04a53224fa9302a8649b936049851ad2604aa11977640241148bc918263325fd36049851ae26c08a8a27c4c021499738918207330f130085265cd3402a99126f498162994dc910242289f926054665af2460a8ccb4f4941609969e9302a332d3990090452273601a2ccb960c0634432fa918263325d923045265bf3401290a37684033499ab8580468641eda00d444e3f26052a11975488120136bc9302c6649d0b018d10d3aa46082cc87a4d8114994f4930286649f12205488d1ba46092cca9e6803511389c60042932af92204c850bba440a08a43f48c114996f891822932de9a0098a65333301290a3464881411486c9182a3329fd220504521f280112ccabc680263328a8d006a2271d9230546653ba4c0b14ca7e4881511386c60022e281f1a00810521f2440990a176680204148bc910262269d922054885972460a8cca664881411485e91824b32a692205045217280112ccaba488132234ee9102a428cbda0098a653bb401319945c48c140996af0804c133579a00810522e2440a88123f488132326bc9b022932d71a00d4851b326c08a4cb5a680245998eca0044b32ae1220548519f2601190a19e680262994fe91828b32d552204c44d3f2601204cb9e488132326ac98046428658b80854513c2440a881237494160886ae918241325fd36045451af2202290a357680262994ded00469331d9230452659e340122ccc7c48c1519961cd0048b331d1230496654e18008b8a07e680204148789302a428d7925058221afa4608a4cb3e680245998f460022e281e910114851a7a46092cca98440452146be91820732df92204c850bfa440990a17e4d8115146b498040732e79a00916662f34010a8a37e680224146fcd0048b33159a0085451bd24a0b04434f6802459987c98048132e59230496653c2601204cb8e4981521469c930286649d926050cc9372440990a1574d8125994f4d0042a28df1360496653e2460a04cb76488132142be9102a428cdda0218c513fa460904c99e680245998b891820732df1a00916662d2440a889c2e4881521467ed0048b33150b00840514f340122ccc3c680263328ac91828132dfa10098266ab3401319945e498143324fc580468821ed220418503d26c0820a35e4d8115146b8918241325f8a0114cc53ab404318a277640230148ac91828132db923050265a7a8019b4c9b884026099a9c9302c6289d923050265afc201304cd46494163236ae9302c6289f8a0150c8cbeb625b18a27d48c1409967c98040732e712505884dab3625b18a275498163144f8c8046029179220440513fa440880a27e498140996bd1092c646d7526058cc9ae34010a8a33e498163144e893028132d39b00d1665cd1402a191975498140996ad1092c646d55300898514e24a0b109b5e680663144ded0042a28cf126058c51372460a2ccb744c02261453c9282c426d392505888a17c20111ccd5e680363144cd080447335712204c0521b3401208a37e4c02261453491820732d792205485117a6a0930a27c6002600266e910260290f8a0290c503fa440908a17f6c0345997389804a332a79350498513d2460a04cb362c0234884fe580469109f5300948514b246081ccb5c4d4126144fc9804a332a592205004dab260128cca8e680241146ec9182c13313936049051ad246081ccb3e4881522366e9a824c289e123058266232440908a19e488103996bed004c1331d9220548c197a6071b11355680204146f460042932af21005c6662f18010a4caba4881400247f18844a26d792205088917b401a90a266498163326a89302a3329fa1005c6662346211289b5c840171998ac91822932a7926054665372460a8cca6f4d8114994fc910280048dda008d2663a2440a889b1648c1719986cd0048228db9230452654d2440830a07e8401719989c91828132c39a0081051bf246081ccb3c680234998fc91822932a71250582661b2460a04c976680234998f8d0040828df1a008d2663d2440a08a35f48c1719987c91028228cd926050451af2440908a17e0c0653312aa9302c6649f122050451aba4c0a08a356488132140be910229329fd2205488d9fb4011a8a4564881412386f0802e204cdd2205004e1f06031a21975840172148bc91028228d3d26050451a72460b8ccc2e4881401386c981e6c44d5d2304d2662d24609a4cc544c02521451c918269331792304d2662e2460b8ccc2648c134998ac9b0229329f21005c8522b2440a009c2e4d8115144fd0802e204cfd220504519f26c0a2ccb5e680223998fc91824b325f922054851172460a04ca774881411465c910264649fa1005c8522726c08a8a27a48c1349987c91828b32d5ca0150c8c3aa44099119774d8104146b8910264649d922049664bfc200b88131f4941622269e9302a4289f936041051ad246092cc9b848c134998789302a4289d9a00982213fc6212889b56680260884eed8068b32e51a02148513fc200b90a446280a43230ee9102a226cf94010d2655f46212889b5e3003409957c9b028b32d51260548513722022911b5784021299abcd0048b32cf1a008d4522e3401304426f48c1409952c60068132ad9220504518726010a8a29e680652144ded0046a29169a00810519f2202290a15f4c02151453898042a28a6923049664cf2460a04ca9e48c145996dc91824b32669a00810519e2460a2ccb7c48c145996f491824b326723109444da734011a8a454680260998dc91824b32661b00d52663b2440a90a2374d8145996ac9102644655d23048e662f2440a889b2e48c114992f8d0046a2917a3109444d3b24c0a04ca764c02239973c9102a4288fd25058cc9af2460a04ca7f48c1409951c9102a226c39a0088e663e246081cca7e4d8145996b460040732af9b105c852133401304cc66300203995789182c13317936051665ae24c0a04ca7e488125992fa91824b325f1a00d884d3f3401180a37e4881600262ed006c4269b925058266132440880a19e4881511363c58040828a69a0258c8d3ec200b8ccb5748c1039953c9182c133159a0258c8d3aa460a04c9964881600263e930281329b9a008d4521e24a0b19935648c114992fe60084c286e1a008d4521f24608a4c99e48c140994de91026028d7d35041a653e340122ccb3e4941633269c9804a332679a00916659b24a0b04cc3e488110142fe91820732a7135049850cc46211a09b54488130146bc91022a285693604d451ae2440880a17e4881301466c910282288bd2205004d9b26011a4cb9e488130146ac9b026a28d693604d4513b24408a8909b4941609985cd806a9331f92204c0519f260128cc9764d41261433c918247331723108944d3e26a0930a19c48c103994fe9a824c286692304d265aa8603299895d4881411445c98048228a5a3105c44e1f5421b11132f4c02349972c918207329f1300904514f26c0931935c4c0234997385c046a289e1a00984522f34042911a778c4225134fcc004c004cfd30089850be2601130a17e4881411447e9282c132d5930090451474200b8ccb5684020199abc918247330f8b13cd4513ac200b90a356680224148bc9806a3325fcb8085450dc26011a4cb9448c134996fc910260289de1005c6659b3401120a45a840171996be930282289da1005c665a33601aa4cc6e48c1239987898046932e6a1005c665a7c200b8ccb5e4c0251992fc500a82289fd260504513f2440a091b574941611486ed004c229158a01504513ba4408a8907b680334138b89302a6669ba1005c665a726c09a4cb5e48c1149933498046028a59a0098452272440a009b5e4881512265e500a82289bd2605045137244091a195d4941611487e918229326712304d265bd24609a4cb7c2c02041453c58040828a71a008d451bb28079b112778401719967c91028026d392304d265bb26c0820a27a4941611487c9b026932d692205004d9f24608a4c97e4941611485f0802e227139a008d451bd24a0b08a43648c1349966d1090a8869f52304d265abc200b889b2e4d8104144fd1884a2269f9360410513e24a0b08a42e500e36224ea91826932cf1260548c9af3401120a45c680260996cc91028026cb9220410513fa4a0b08a4264d8134996ac9b026932d722121510d3aa6c09a4cb5448c114992fa91820732679a008d451ba2601290a19e6802241487894828b32a421005c44e2f4200b90a33648c112998bc9302a464d592304d2659f170122cca984881411446e9804a428659260548c9a73601a2cca9e4881512261e91022a285f922045450cf3401094cc7e840171138ac9b026a28d51b00d16654a2460a1c43578401719961cd00668271f1a0094051bf3401120a43e4d8115326bd0802e428d7a3109444d3734019a09c346c0345995390802e428d7db00d16654d2604a90a1774c0252142fc9812a4285fda008d451bf4200b90a357680334138fcd006682715125058265a324c0b19927e8401721468c91022a285fd23050264bf34019a09c762e021514330981e6a28d55a00cd04e3a34019a09c568401721469f0802e428d39230552213bc200b889b564d8135146ad1882e2270d922045450cd34011a8a37c4c02301453c91828710d5522045450ce26c08a9935c680361146cc98068710d763105c44e173401304cb7e8401721467f0802e428cf923050264cf34019a09c5e680260996ed0802e428cbd23050264bfa4408a8289b8401721466e9302c6649b9a0098265b7246091c417f4c0223997389b026a28d7926058cc93b2460933ba9c4c0343886be8808a42853d3040d451aba46091c417d494160996bc91022a285f123044a661f24408a8a17d494160996bed0046a28cd9230582659f2440980a27f488115142f4c004c0048de100940522f2460a1c434f488130144ec9282c132d392204c0513f34019a09c3e840250148acd806a933199a00cd04e1e2440928995b494160996aed0046a28cf21005c44da734019a09c36488115142bed0046a28cf9220540521ba6a0931927e48c123996f90804a029139b00d52663a440221ccd5e840260138bc91022a0a1ed9809405223440221ccd566602501484c0000000000123048e65bf2460b04cb36488125132f69182073267220110e66a72440a80a43f4d4126324f89102a0290f930090450bf2460aa4427548c103992fa91824732d792205405217246091ccb5c680201998fc9102a0290d9a0084c522e2460aa4427f4881501485f0804c02713922041050cf2460aa4427d6c0354998a8500a86869f523040e64be28021a4cabc6002600247ed0042629178a015048d3ba46081cc97f488123996be98048228678a0150d0d3aa46081cc97e50043499574c806c4448bda0098451bb4200b911b5748c154884ded004c228dfa1009804e2b24c0a09935e48810414334d004c1329fd2304d2654f3401308a36e498141326ac91826932a5925058451ab246091ccb3c4d8134994fc9482a933111260504c9a72440a091a374881411429e91824732cf92305826587140111a187d494161146ae9282c228d793029510cbeb401098a43e6002611465ed00426290f180090c0a1fa6c09a4ca7648c13499538c80486050dd2304d2654d24a0b08a35f280541142fe91826932a512505804e1b26c09a4ca7c4a4154998c891824ceea7922054051874200b889b5e6c0354998bc9282c2470dd25058451a7b601aa4cc56488104143389282c0270f9a0090e663e24a0b08a346280453310aa9282c228d39b00d52662e24609a4ca75680224146f8580469329f4b008d2653f9402299885d4941601385c91820333179a0089051bd26c09a4ca7a4d8134994e8918229321e922050450afb001308a33f48c134994eec004c228cf9800984519bb401098a37e6002611466c9102822855d3008d4514f2440820a17e498152324fcd806a93313922041050bfa4c0a91926e48c12677534cc04a9331192205490597a6052a21975498152324ec910208285f22008ca66af26c0920a35c4c0334137389282c710d5d36049051af2601094cb9e488104142fa918203330f93008d4514e2440b08a30f488104142f49102c228c593008d4514b3401120a33e4881611463e9102c228c79220584518ba20229119574c03341373c98066826e513008d4514d4200b889b36498150146acd00487331f9360454c93f26019a09b964c0952232ee9182873317126050e653e26c09a8a27c000000000009102c228c38000000000017011a8a2984c0235145289a824cee9e923050e213ba460894cb7e680224146789b026a289f9350499dd3e2622129009b4d4126774fcd004a028dda2008ca66ab3401304ca774d8115324f8918287109f5220454503e4200b911b3f000000000009102a028cf93604d4513a4200b911b374c0335143300000000000000000000004200b889b164881512245e000000000021005c44d9f2460a1c427f498160994ed18846826d5923044a65afa6c09b19b5a4d8135144f4918287109d400000000003201010a45e5002239957c91822532d7923050e2137c6211a09b5c5002239957858a06a289dda0084c51be3401a80a366498160994fc910260285d93008c050cf16069a022778c4234136bcd004c1329bda0090e663a2601180a19600000000000581868089d530095265cf4200b889b0e488113146790802e226c7926054051af2440810a43e680250146dc910260285fd90090c09aba4c0b04ca6e00000000000d00487331d923044a659f24408a8a07a488115140fc91824732a7923048e654e3401304ca664881501462e9102a028cda10094051af800000000004881501463c9102282656d2204c050bf16011a4c99e3002129957c9102a0470dda0090e66374201280a35700000000000cc04a028d1a10094051a78000000000048c123994fc000000000000000000000000000000004981501469c9282c310d5c00000000002440a80a30f48c123994fe9102a028c59260584513b2460aa4cb7a48c123994f89182873317800000000002440920917b48c143998a89804a932e71220419043da440980a15f488130142ae91828733159260504c93f2460aa4cb7e8c46251313691022628d7123050e66272440990133f4c02019973c918269325f1300890514e3402b08a277498141324ed0804213357922054051972605a1813550000000000098044828a6990090e661f320121ccc3c280543432ea91022628d7922044c51afa4409189b5c498141324dc9102a028c7d90090c09afa4a0b091b574c0b43026ba9804a932e51a01584513fb20121ccc36498161144fc9804a932e58c00d0e655b000000000002c02349932c91024a4456d23044a654f26012a4cb8e6002439985c98044828a792505804dab3001a181337494160136bc91022628cf9a015845137800000000006002430267e9302c2289b80000000000000000000000c02349933491820332df9a00d8451330000000000048c134992e908044333578b008d264ce2460aa4cb7c48c154996ec9282c026d3923050e65bf000000000006002612367e00000000001360490513d2460aa4cb7400000000000000000000012205848d8bd4218a1007b48c154996dd0802e464d798009848d9ba460aa4cb6648c134992fec004c2288fd360490513e0000000000048c132884fe910208281e9360490513f260121ccb8e48c101996bc910248289fd90090c098fa4609a4c97e488124052f691820332d7d2304d264bb24609a4c97d00000000000c8048604c5d3008d450cd36022a09c7c488123136bcd00465331f930089050ce000000000000000000000091828732d5c000000000026c09a9935e6002611446e9804482866800000000002440b009b1e0000000000060068732af98009845117c200b91935648c135776fc91026404d5d4010d450dc2440b009b16680561234eed0068627152310d504e2e24408a1115b0000000000091820332cf8d138d48d3ba440990135f4c023514338000000000012205804d873401194cc766c0454138fc00000000001300940514f0000000000000000000000d012c6869f6310d504e2b36022a09c764c0f34226aed808a8271d00000000000260121ccb9448c132998bc918225329f92304ca662b26011a8a19e2c02131453cd808a8271b8d134d48d3ac621aa09c344c0e34226aa91828732db9a0080851bf24c0a1ccb544c024399738918225329fe1005c48997a8239a8289b8401712261e910260649f930090e65cf26c09a9935c4d8135326ad1886a827179360490c9af4621aa09c54680550144ee9804a028a5923050e20bfa6c09a99354494163886bed808a82713a1005c0522f246091cc99e48c163886ba910260649d930094051472440810a35e48c143882fb1886a8270f122040850bfa60121ccb96680550144fe918265330d922040851afa460994cc3e4c02549952c9182c710d55220408519f4200b80a446680643024ee9a820d329e123050e65be24a0b1c434f498150144fd1886a8270fa1005c0522b16061a11275680550144df1886a8270d8000000000024c0a80a276488114130f69102a046c5e1009408daba601a1ccb5d488130232ae000000000021005c0522724c0a80a26e88046399a9c918247325f1220540511b9601098a29c4881320263ed004c7109d620118e66af3401a80a26648c143996ec9182473267220118e66ab24c0a1ccb5c498143996ac91026404cdcb105c0521f24c0a1cca7e488113144f81806482426d30081a65cf2460a1ccb7448c1019953c5882e0290d923048e64bf3824b181355498143996bc98040d32e71a0098e663e2460a1ccb3e488125312fa60022f32afa200d8e66a3180100ccabe2c41701485cd882e02909922044c513fa4a0b09935e48c154994ea918247325fdc1250c093ea440898a27e4c0343996bed012c6869d5a0190c093fa46091cc97d4981439969c9102a046c7d36041a65af2440a80a23f48c143996aa91828732cd91008c8098ba6012a4ca8e704943024ea00000000001220580898798008bcca9a48c1439969e9302a9329d9250584c9ab2440a80a22f4941613269c98040d32de930081a65bf2460a1ccb3c280543430fa98040d32df12305526537a6012a4ca9e0000000000091826aeedf1300952654e1402a1a1875680343138ecd00443331f9260552653724609abbb7a48c135776e8500448281e9a00d0c4e3f26012a4ca940000000000000000000001360490c9ae24609abbb760c032405136d00686271f1260552653f3401a189c5600000000000d00686271d00000000000000000000003001179957098044828679a00d0c4e3718008bccabc680343138b89b020d32d7136041a65ad18008bccaba000000000009182a9329f5230406653f246080cca7f48c154994fe91824333179220454c84da4c0aa4ca7c6803431386800000000001260552653a30013091a3748c154994eec80486270b9a00d0c4e2f24409189a7e30011799530910248285e922048c4d3e2460aa4ca6648c1439961c910248285f1290552653224c0b09927e00000000000910248285f8c0045e654f2460a94435f300117995389808a826e7190090c4e272601194cb9e4c0454137289182a510d5d22049050bfa601194cb96488124142fa918243330f8000000000024609a4c87a680343138791004a533578c0081a655e2460a94434f48c106995349808a826e79a00d0c4e1f0000000000000000000000918225326780000000000000000000006803431386c9182c733170c0045e653e26022a09b9688025299aac60022f329e0c0045e653f18008bcca7a48c143995280000000000123050e653ea6022a09b8e0000000000058040428a7a1005c90597a6c09a9927e0000000000091826532df93604d4c93e3401299945400000000000581a68449dc00000000001800838a29848c141886ae91826532dd80000000000000000000008401701461c930287329d9220454c83d8000000000088025299a9c91826532d5930094050cb00000000000680263884fe91826532d5d2304ca65afc401294cd46680263884fa918225325f9260540c9af2460994cb5e680263884ee9804a028679220408513fa440810a27e48c112992fec808a40517d2204c8093fb4010accc5a00000000000910264049dd9011480a2bb40131c426f6404520286e00000000000000000000024408aa095b4a416399888918287329ddc1258c09aec200b80a31e48c1439953cd004c7331d12304ca659f2460a1cca964981503269c91826532cd99011480a1fa4c0a81935648c163998a90802e028d5d23050e654e340131ccc7e840170146bed004c7331d800000000003401084cc7e498143994e8d00664271f8000000000026012a4c97e3002069957c0000000000123050e653aa603280a17f840170146bc9804a0285f9a0098e663734019909c764c0250142ed0802e028d59a0098e66334200b80a33648c143994fe91828732a38c0081a655d1801034cab84a4163998c89182c73317a1005c051a7a460884cc5e8401701469cd006642717930088665cf2440898a19c498143994dd0802e028cf922044c50cf300130a0b2f8401701468c91828310d3d22044cc9ae2201a80a14f4881320246e91022664d7923058e662b2440898a17e440350142bed0048429159100d4050aba460a0c435f48c135775349302c2649d9a00cc84e2b2460a1cca6f48c1639989c60046532afa1005c0518fa440a811a370000000000091820d32a7922044c50bfa460834ca9c48c1639988c91826aeea79260584c93724609abba9c48c10699530918221330f922044c50bec4033181357488113142f9100cc604d7d35041a653f2440921197d000000000010802e028c3e1005c0518b80000000000680343136e800000000000000000000034019909c3e48c1357752891826aeea59a00d0c4dbf4200b80a3164c02549933c91824332df9a00cc84e1b3401294cc7e4d8124324fc9b026aee9f80000000000000000000004d4106994f49102262857da00914cdbd3401a189b760000000000108048333579360490c93e3401a189b7c4c0254992ec918203326793604d5dd3d26c09abba7684024199aac00000000000000000000026c09abba7c000000000009804a93265923054a213b800000000004d8135774e81808684026e10090666a7000000000000000000000091828732658c0041c514e2460a94427f00000000000918203325fc000000000000000000000300117993709806a9325fd300d5264beb401a189b6ea84334200f660046532ad923040664bf246090ccb5f0000000000091824332d78000000000026012a4c97c8c4243136b918848626d5231090c4dab2460a94426f4c0254992e8d004a5331b9a00856663f46212189b5e48c1219967c0000000000123054a662f3401294cc7648c11799334c8048626d3a100c1266ae1800838a29e280224140ff08060933578c0041c514d24608bcc99e6402432285e91822f3267000000000000000000000048c117993309182a533118000000000016061a11195300107144f891826532a79220455043d80000000000300117992fc9a820d326792204c84dab2460a1cc99e0000000000091826532a5800000000002460994ca77300117992f8d0042b330f80000000000000000000002c0634314fad006c6271f0b034d088cb9800838a27e300107144f4d004a533198b018d0c53a9800838a2784881321367c000000000012304ca653f34212189b2e48c1529984c9102042867800000000002460994ca7f48c1529989c0000000000123054a662b0000000000000000000000c8048626c3800000000002460994ca76000000000005804682626e3109504d3e46212a09a7e498163994e91884a8269d23109504d3b24c0a81927e00000000000d004a629151260540c93b00000000000498150324dc910204285f8000000000034010accc7c000000000008808a404d5da00856663d46212a09a6e680215998bc918287325d800000000002460a94cc3e440452026be98042132e7923054a661b000000000004c03321373c9b024d32d78000000000018008bcc87a00000000000918287325d000000000003405b1812752c0234130f691820d325f1100d408cabc200b811b5748c1529985c98044d32e71300cc84dcb2460b1ccb5d680263996e90804613355a1005c08d8bb4010accc5c680263996ec0000000000000000000004201184cd5e00000000000d004c732df9220548099fb40131ccb7c48c110996fc0000000000123058e65aaa460a1cc97e6802531489c9102a404cdd3604d0cdad3401298a42e6802531486c60044332af9a0094c522f3401298a456680253148b8918287325f523041a64dc2460a0c4277680263996dc918287325f130089a65cd2601134cb9e494163996bed0042b330f1230506213fb201000a45e680263996ccd016c6049f526058e65aa2460884cb5f498163996b89282c732d7923050e64bfa440a820b0f48c110996bcd00cc6049fd2204c84daf3301298a446494163996ae918283109bda0198c093ba4a0b1ccb56488104410f69282c732d3a1005c08d8f80000000000680363138fc0000000000125058e65a7a4408aa195d4c0226996f400000000000000000000026a0834c99a48c1219953c98044d32df925058e65a32440800a43e4c0226996f89a820d3267129058e65a246212189a744d410699330d004a6290f9a00906663f24409909b3648c1109967cd006c6271d80000000000000000000000000000000000000000000000000000000000000000680241998ec0000000000000000000003401b189c74300107143709102262817c00000000003401b189c54680241998dcd004a665179a00d8c4dbe3401b189c6e6803531484c9182833317923041a64bf000000000004d8126996b9188486269f136049a65ad3401b189c5c704c43042eed006c6271380000000000246090cca7e48c121994fe910248645ec000000000000000000000680363138bc9182833315800000000003401b189c5600000000001188486269f800000000000000000000084017299abd188486269d8c0049c514c2460a0ccc4e680204998fc91028204d7c00000000004200b94435f00000000000e09686085d5a00812663e46212189a6e4c02529971c918283330f9a00812663d2460824cb3e6402432269f0802e510d5d30094a65cf3401210a45e6802421489c0000000000130094a65cb0000000000048c1329932d0802e510d3c00000000002460a0ccc3648c104998b891028204d5c00000000002460824cc3e000000000000000000000123054a65bf2460a0ccc2e48c1329933c0000000000000000000002460994c97e4d8115996bc9182093317a1005ca66ab1800838a17c48c104998b400000000001a0098e653bb2229a9909b8442432265e0000000000123045665bf2440a08133f4881410266e0000000000123054a65afa460a94cb6e498152996ac9182a532d9923054a659b2460a94cb7600000000000918265325d9a0098e653ec200b901457498163994fd0802e53353929058e65322460a94cb57680242146ec98042b32e79220504098f9800838a17e498163994ec98042b32e71230412661e4200b94cd46680352138dc0000000000130085665cd24c0a94cb5e6802421486cc8048644c3e1005c80a2fb403a90127f48c132992fe60042132af800000000003401298a37e48c115996f4000000000013008d665cf3403a9012774881410262e00000000001360456653e24409089b5e48c1529968cd006a4271f926054a65a72460a94cb4f4881520247ed004c7329fc000000000000000000000000000000005898a628d5523045665be00000000000680230998fc0000000000123054a659f2460a0ccb76680253146dcd00484290f800000000003401028a45a6802421485c91822132a7a31098c4dae2460984cc5e4d8115996b8980e8662d75a008c2663b34010accb3c000000000009b022b32d6940089a655f340131cca75680352138ecd006a427179a00814522f2440a90123748c130998acd004a628dd9a00814522e340131cca6650022699578a0044d32ae926054c51ae24c0b1cca7c680363136e8a0044d32ae1a00d484e2b3401028a43c84026199aacd0040028df9a0094c51be24c0b1cca6e48c110994fe918221329f923049a654c00000000000498153326b898048332e79a0094c51ba3401028a43e84026199abccc04a628d192204c84d3f2460934ca9e680353146cc9282c310d7d23049a654d340131cca6f488132134ec9302a628d5923050665bf1623a98a3574c02419972cd0042b32cf8b11d4c51afa6010b0a37c48c126995385898a628d75a00d484e272460984cc36498153146bc91020028d7d22040051af26011b3bb7648c1309987c9302a628d51a00d484e1f3401299945c4941618869e98042c28de9a00d484e1b24c0a98a34e300127144f0910248825ed301d0cc5aab622a98a34f48c1729986c9b022c28d7135049a653e26a0934ca784c02419971cd006c626dd935049a653f26010b0a37e494163136ac9a824d329e8000000000046213189b544c0953142be00000000001a00d484e17246090cc99e48c1359952c00000000001220400519f26c0824cb5c48c1159953cd00682271b923050665afa460824ca9a4981421469cd006c626df8c0049c514e420130ccd4e0c0324321369b022c28d7a1005ca66232601024cb9e4881422165cd004a66515951310c893bb4011accc7648c141996dc9b022c28d6923048664bf2440919897d640231148ad0804c33351ac1250c893ab201188a45e4c020499738d006c626db930081265cd2460834c87a48c121992fed00c86449bd23050665abb401a089c7e498141996bc910200289f9a008d6663f24c0a0ccb5684032499abc91822b32a69a0090851bf34011accc56300107140f49282c626d7926054a653f4201924cd5c4c02359973891820932df122050851972460a0ccb4f4981419969c91820932de8c00856655f1800938a29e4d8115994fc9804a532a7923041265bf1800938a29a4d8115994f49282c626d39220508519b2460a0ccb3e640241138bc910262290f930094c514f3401a089c7648c115994f10802e53313923054a653ba601298a28e48c135996ae910262290d930094a654b26c0828a35e48c1419966c98046228a58c0049c513e18010accab8680363134ec910282270d8c00856655e4200b9013374c02529951c9302a5329d9360412653d1800938a27e4d8104996b49b020932d79220508519f1800938a27a300107140f860042b32ae9220504091fa6012a19b6e48c115995309182a5329fda0090851b74200b94cc5e48c152994cc93028428d599009044e2b2460984cb3e4c04521373c9182a5329be1005ca662b3401028a37c4d8105146b8910282048dd26054a653724409089a7e8c4252136ac88048428c38c0041c503f2460934c9b848c1419961c91820932cf122050851ab9801a0ccabe680235998f8d0046b331e923054221afb2012089c4e48c1159953893028428d79a008d6663a2460a844357488142146be98046132e79a008d6662f2460b94cc3e840172026bf0804a1335793011484dcb2460984cb764c02309972c9804a628a5123054221a7a6c0828a35a840172026ae91028428d3d2205044e1f3401028a37a680235998b498042c28a7123044264bfa460b94cc2e4c04521371c91826b32df92305ca66133401028a37e498153144e89804a628a7210094266ab34011accc5c4d412699338910282270ba1005c8099fb406298a2754c02531452c58040028a792304c265bf34011accc5448c130996ae91822132678a01d0cc53ea6c09accb564881421465ed00ea6289dd350458513e2440a909b3684025099a9cd004c3109fcc00812655f34011accc3e48c110992fcd004c3109dd230506654f1801a0ccab6498153144f8d0046b330f19011488a17b401299943c680c53144fb0802e082c3e10094266a33403a98a27f680362146cc9302a6289d9a009862137a4c0a98a27e488100144fec80440291792304c265af2460984cb5f2c4753236af1090a646d752304c265ab3401299943e680253328691884a426d7a21214c8daaa6018b0a298680363134e898042c28a79a0094cca1b3402a98a26f498153144dc9b0209329f9a00814519f24609accb764d41269933d08042733579a00d4c51331403a198a75680205146789a824d3266a10084e66ae26010b0a29a488100142fcd004c3331fa3109484da726a0934c998280224410f6910240290f92205484d9f2601298a17648c1419951cd004c3331d9230506654b2460a0cca774d4116144f091822b321e9a008c451bb2460984cb36b04b43222ea91824d325f9a00d844e2f2601028a29c680261998dc91824d325f1a00d8c4d3e26a08b0a27e48c1359953c9a822c289e92305866623340130ccc664881521365c9b022c64d79220458503e1801024cabc680231146fc9812a62855cc00812655d3401310a45e48c1049953c9182c333179230506653fa4c0a0cca7e4941632269f0802e427179260506653b2a2621911774c0236146e891822b32678c0049c50dc2460b0ccc564c02359972c9804a628679a00d8c4d3f3401124cc7e49c343222aa9182c3331392305066537d825a19117d498141994dc91026228cd92205088daba4409809b3e4941619986c9282c3330f9a00892663e2460824ca9c680224998f45c040a28a61a00d8c4d372440a11832f488131146be91026228d792304d665ba3202308135f6802621466c91026228d5d90118409abb403a991a774c02421451c91026228d59230492662f24c0a10a26e498142144ecd8824e28661300908514f2601210a296840172996ac9282c3330b9270d0c88aea4a0b089c36488104994fe9282c333099230492662d26011accb948c4252134ec9b0209329f1230492662e26081b0a3554d8135996bc60024e285f12304d665bd26c09accb5c4881311467c9804a532678c0049c50bf3626298a17d6002610267e91822b325f9800984099ba601294c97648c115993310802e532d5c20150cc4baa601294c996680250998fc918249330f9220584098fc200b94cb364881610262e9182a1109de10080a66af4200b94cb5e488141136ac9812a6465dd3008d665cd2440988a2774d4116324fcd006c429119230542213fa460924cc3c4c0352992ff0802e532d7d23045664dc34011accb3e680842144fe930284289f8c008c2655f2601294c97e680262148ac9b020a289f9a02108513ba4608acc97c48c135996f8d00c84289bd2305422137b401310a44e3002309956c91028226d7922045664bfa440922195d48c113996fd0802e532d3e1005ca65a73401284cc764d8105144f50802e532d19300814514f26c09accb544881411369c91826132a79a008d6659e2601028a29a48c1159933891022c2426d23045664cd24a0b10a43e498153326bc9282c4290da1005c84e274200b94cb3e4d8105144f89302a664d39220508511fc200b909c56680250998cc91826132a59230542662b26c09accb5a2e0205144f09182a1330d9a0094266372440a089b2e4941621485c918261329fd2205044d8744242991a75680225148b891020028679a00894522f2460a84cc464941621484c91022b325f5a00894522d24609accb556802359966c918261329f9230542662f2604a98a1774881500266ed0044028df9a00d844e2b2601188a29e884853234fa918249105fd2304c2653ba440a10a2374c02531432cd0044a290f126054cc9aa2460984ca76498153326ac910284288be3109484d3f2601298a17c4404522269ed00427331f923054266272440a80131f488120146bd1884a4269b9a00894521f2460a84cb7e48c1049933cd00427331f13008d851bb246089ccc5e680361138fc5c042c286e122048051afa601298a17e4c0953142fe910200285fd230542661f26011b0a37c488131234ee98046c28de923044e662e2440900a33e48c1419932cd006c2271b923050664bb2601298a1744d8116326b91882e4270f9a0098851bb26c09b0a3544d4116143349a822c2866123054266174620b909c364881522265e98046c28df935045850cf24409809b5648c1509984c9a822c2867125058851ab28021accabe8c41721385c9102a004cfd270d0cc4aea460a0cc99e488131144ecd898a628575a00944522b340130ccb7e6c4c53142aa9302a132d59a00944522f2440828a17a680261996dc9b026c28d69a0098665bb24408b0289b4c02249973c918249105f525058665ab26c09b0a35c080543312fa9282c332d7c30085850be246089ccc3e48c113998789b026c28d7830085850bf3403319126f680261996cc98044932e713044d851aba6c09b0a3564881500262e98044932e6923050664bf2440988a27f4941619969e910262289f925058665af2460a0cc97f48c104992fe9282c332d5d3604d6653f2440a10a15748c104993389b026b329d92204c48daba460824c97c4941619969c918209326692204c04daf24e1a1989556802511489c91022686575a0098851b724a0b10a35e498162144ec91026026cd9980944522326c0924cb5e48c124996fc9102a2290f925058665a32460924cb7c5004359957891824932de930090850bb2440a88a43f4c02509972cd01084469dd230586659f2440a88a42e680214148b49b026b329e9220544521b2440a88a4374d8124996b891822732df1230586659b3401b089c764c02509973c9102a2290bd230542659b3401b089c4e4d8124996b460024eeea713604d6653a34010a0a45e6602511484c9804842865923041264beb4010a0a45c2e020514370918209325f94010d6655d3401310a37e4d8135994f8c004c2048fd400cd6655c24c0a199a6e4c02421433c91020a285fe1005c221abb0013081237488105142f89302a6649f23109044d3f24c0a11935e680202998fc60024eee9f23109044d3b1401122187d4981423269d0802e110d7d260508c9ab24a0b10a346498161994ec91020a28671230492659f2460b0ccb0e48c12499678d00428290f9a00850521e2440a10a15f4a413599520980484285f92304d6654e25209acca7048c1359953491826b32a623109044d3724a0b10a35f4c0942142fe91826b32a5123044e65af24a0b10a357680225146fcd0044a28de92505844e1f2460a84cb5f4c0942142ef0802e110d3d23054265bb2601284cb8e84017099a9c91020a2867925058851a7a4c0a99927e4941621469c918205331792205088d1bb401310a33e4d8125146b491020a2866923054265b73401128a37c488105142fa91826b329e122050489979601100a29e2e0205143309282c2270b9220500521b24609acca7784017099aac91826b329d61005c266af2460a84cb6648c1309933c9302a6649b9400892655f2460984c9964c02139973c9182a132d5e1005c266a32440a09130f498153324e89302a6649da1005c84dab260109ccb9c4881421429e60024eeea78000000000026011b0a2944d8125146b8d004a228df936049451af2440828a17e48c1029987c98046c28a792304c264bfa440900a27f30012777534d89c6c289d52204c450bb2460984c97e640240148bc910240289f9220500521fa4c0a84cb5e640240148ac000000000013008d8514b442229919558c4235136a89816c6445553008d8514e4423299197548c130992ed0802e426d7923054265a33201200a44e6802251467d1088a64657523054265a7a4c0a84cb4e8c4235136bd0802e426d393008d8514d26019b0a298680225146789182a132cf92204c450bf46211a89b5c4881401487c60024eee9f9350458c93e42012809c5e0000000000060024eee9ea1005c84d9b26a09b0a2784881401485e9804622865800000000002440a00a4374d4136144f518846a26d5922044e65afa604a991957680203148b90802e426cf9220500521726a09b0a27c4d8136144e89b026c289d9a0080c522f4200b909b2e00000000000d004c3329bd3504d8513f3401288a37650022499578a0044932ae923044e65ae36279b0a277680261994fe98046228679220540091fb40130cca770000000000000000000001230492654f24c0b0cca7e840250138ac0000000000020150cc43eb401a88a36600000000000d00406290f9a0094451b724408b0a07a4881500246e918209321e800000000002460a84cb0e48c124995349302a228d59302d8c88bea4c0b0cca6e8402501389c91822732cf1a00986653324408b0a07e6802031487891822732cf910114451afa460924ca9c840171148ac91022a2656c20150cc43aa4c0a88a35e488131142fe0000000000000000000002202288a3574881512386e9816c64457400000000002440a88a32e488125052f6930284649b910114451a780000000000000000000009102a0270f9220544519b26c0924ca7e4981511469c00000000001a0085051be2440a809c36488124994fe9b0249329f1a0085051bf2440a88a3166602511468c9102622855da0085051bd26c08a0a35a4d8124994f49102a0270b92204c450afa440a88a33f4881511467c9b024a289e9220544519b800000000004881511461e9102a228c38000000000024c0a11927e488125122f6d010c4289fc0000000000000000000004881511465e00000000001260508c93b000000000004d8114146bc9302c4289f8000000000000000000000680362144cc98040532e78000000000026c08a0a35c4881511462e98044a28a79a00914522f24a0b111b5748c1709984c00000000001400cd664dc2440a88a31f4881511463d18844826d71a02188513b800000000000000000000000000000000000000000034010a0a33e00000000000981284465dd2505844daf2601128a29c498162144dcc806c4288dd3008d664cd3403310a26f00000000000000000000012505844dab26011acc99e488140146ae91820532df8b80894514c34010a0a33c488131232aec004c226cd9300894514d26011acc99c680245148ac9282c226d393008d664cc2601288a29e2e0225144f09804a132a7a3108d44d3a246089cca7f680245148b49182a1329fd2205088cabb0013089b2e48c102996be981e6a44d55a0090051bf2601284ca966002611367c9b024a289f9360494513e180109ccabe8c4235134f89804a132a39230542653bb401228a45448c102996bcd0048a29171220414503f3201b10a23f498150994ec9302a1329f8c0084e655e4200b84cc5e8401722269f18844826d78000000000028021b0a1b84881412245e9102402867aa10c54803db401200a3764c0251142ec9182e1330f9a00914521e2440900a17f8c4235134ed0802e13315923044e654f2460814cb3e8401709989cc806c4288bd220500519b4200b84cc46680240146dc9302a1329b92305426537800000000006802451487c9182a13299922050051afa440818a35e0000000000091020a281f123044e654e2440828a07a48c1249933c93028028d7926050051ab2460924c99c488120142fc9182e1330da1005c88997a440a00a34f4881402386e00000000000000000000018071a912970000000000091024a285f800000000004200b88a45e680234148ac918227329fa1005c0099fb401018a37e4981401469c9b026c64d792305c266173401018a37c00000000000000000000021005c265ab800000000004881401467c0000000000123054e21afa46089cca7c4c1035226ae9b026c64d593604d8c9ae2460924c97e0000000000118846a269fa1005c0099ba6c09b193544c02511452c910262649fa21214d0daac42429a1b5d8401700262e8808a22855c00000000002601288a28e00000000000000000000012205005197244098992764c0236776fc0000000000126058ccd372440818a35f000000000000000000000122054451172440818a35c4881512362f0802e22913923049264be000000000008401700263e00000000001a01544513fa4c0a88a27e840250136ac9302a2289d922045488ad800000000004881031467c91022a261eda01544513bb4011a0a45e000000000010804a026d791011448daba460924c99a4881401461c0000000000000000000003402a88a26f498151144dc98046ceedf21005c452232440818a33c2c0214145385882e2290d8b00850514f00000000000680351144cc00000000000b00850514d00000000000000000000010804a026d392205448d9f9620b88a43e4881501367c00000000001360450513d3401228a37a680234148a800000000001220544511780000000000000000000009b0228289f12205448d9b800000000002c41711485cd882e229099a008d0522d2440a809b364c0236776f460040532af923049264bfa460924c97d4881501365c910228289fd360450513f34011a0a45c00000000000d010c4469dc00000000002460814ca9e000000000009102a246c7da008d0521e2440a88a23f4d8136324ec60084a286e0000000000024a0b11935e4881511446e0000000000000000000002460a9c4357840170996be9102a026c59250588c9ab2460a9c43554881501363cd006c2269f800000000000000000000000000000000601a6a449d400000000003401b089a764941623269cd00468290f800000000002440a809b0e680245146fc0000000000130094450cb00000000000680361134dc91024a2857d3008d9ddba000000000004941601485e00000000001300900514b246089cc97d00000000000d0048a28dd9300900514f3401228a3740000000000098044a286680000000000000000000004c1034146aa918205329fd30094264cb2601128a19c4d4136324fcd0048a28df000000000002460814ca7e0000000000098044a2867922049450bd2460a9c435d4d8125326b85c044a286618009848997a6c0929935e8401709968cd0048a28cd92204904d3f00000000000000000000010802e02717930094264cf4200b84cb4f488124134f920868a28dba1005c265ab3628a28a3574d8145146b891024a285f1900d888d1ba6c0a28a354000000000009b028a28d78c038d4893b800000000004c02401451c9b028a28d5936051451ad2601288a19e488125142fe91024a285f6100980522f246089cc99e840260148ac930280289f9b1411451aa80000000000000000000009806a1325fd23054e21a79402a00a27f000000000010802e132d7930094264bf24c0a00a26e300d352252a910280288dd260500513b1402a00a27748c1139933891028046d5d30094264bb3401228a33e4d8136324e8500a80289be10098052274401a9ccd464941601486f0802e132d3a20114e66af1601018a29e00000000000d0048a28cf2100d8052231601018a29c84020099abc91024a28568000000000024a0b00a43f000000000009a826c649f220114e66ab24a0b00a43e488116321370802e132cf8000000000024408a0909b4941601486c9282c02909a20114e66a74200b84cb3600000000000910206289fc0000000000180083cca98680223148bc910280288fd25058052174200b809c56884853434fb1090a6869d523044e64bf3401118a45c48c113992f8910206289f922040c513e246089cc97f840553028be9102c028c5d360450c9af24c0a8993564404511429e910280288be10154c0a2b980083ccabc000000000009302a264d7923040a64cf34011a0a3740000000000000000000000000000000034011a0a37e8401709961cd00aa2469dc00000000000000000000000000000000918285109de1005c4519780000000000840171146ae9302a264d39220450483da601288a17e48811414334d00446290f925058051ab3401118a43c4d8134146ac60020f32ae21005c04e272604a88a17f00000000000000000000021005c451afc200b88a35e00000000000d0046828de80000000000180083ccabe000000000010802e228d58c0041e655d3401300a37e8401711469d1882e0270f9260544c93724609a3bb76680245328a8d0046828dda1005c451a78000000000000000000000000000000021005c4519f4620b809c36488114143390802e228d1922045050cf34011a0a37c4d8114326b90802e228cdd2205448d1bc620b809c2e8401711467e9b026828d693604d051aa2202288a15f488114142f4918249321e93604d051ae4200b88a336498162324fd0802e228c7a1005c4518ba440a81130f488114142fe60020f32a78c0041e654e26089a0a3573001079953491828510d7d260588c93b24408a0289b488114142fc0000000000000000000002460a144357000000000009b026828d79260588c93724408a0a17d488114142f8000000000021005c4518fb401229945e8401711461f1004853357923050a21a7b4011a0a33e000000000009102280a1ec0000000000000000000006c03451453c000000000021005c4518b000000000006802341467800000000001a00914ca2e180083cca7c8401711461c00000000000c0041e653f000000000006c034514538d8088a28a68c0041e653d24408a0a15a488114142be00000000001360494c93f34011a0a3366c03451452cd0048a6515923054e213b9701228a2984d8125324f8d8068a28a5220090a66ab340129ccc6e00000000000c00684050dd23054e213f80000000000000000000000000000000000000000004401214cd4e640212148bc00000000000000000000000000000000000000000009282c028d1850046264dc2440890a43e48c153884fa980480286592204948cbeb401229943e494160146be910248265ed23054e213ab001309122f48c102992fe918205325f800000000003401229943c498140326bc9182a7109bc00000000002601200a19e680260146ec581c68289d5a00914ca1b340129ccc7e6802453286893028064d39260500c9ab000000000006002601466cd004a7331d1a00802663f000000000004881601463c0000000000130090050bb3401300a36e680253998ec9282c028d3c00000000003401b00a366000000000009804a828df9800d080a1fa460a9ccc4600000000000d004a7331f0000000000000000000000000000000008808a24655d25058051af1402a00a17f4c0240142fc9102a428cd800000000002460a9ccc544881401429e9282c028d5d23054e662f26c08a1927e000000000009282c0470dc000000000024a0b00a34e6802539984cd004a733199230402662f3825298135d4881031433c0000000000221194d0cbea4a0b14cc3648c153998b8d0044628df9a0088c51be2440818a19c488140142ae9182a7331593008d0514f2440b00a31648c1539989cc004c028cf9260544c93f2440a00a15f0000000000000000000001a0098c522f24408b2087b48c12577538e094a604d5400000000002440818a17e4881402346e918201330f9230495dd4d340129ccc36498151324ec9482a73311122040c50bfb40129ccc3e48c1257753d0802e246cde21194d0cbaa440818a17d488123146be91024628d7922048c51ae2440818a17c840553026be000000000000000000000000000000004c02341452c00000000001220580518fc200b809b56840553026af080463335792205805187c200b809b5e2c023414534d004a7330ba1005c48d8bc200b891b570000000000000000000001220450502fa6a08b4ca7c4881231467c9102a282cbd22048c519e2440b00a30e884453432ba9b024aee9f1360450c93e26011a0a29484023199aac98046828a721005c48d9fa6c092bba7e884453432aa00000000000000000000026c09a0a2768401701369c00000000001360495dd3d3401a989c3430010799370000000000000000000000000000000000c042420136d806a8291793604d0513e000000000000000000000000000000002a10c90803d800000000002c0e34144fa91028404d5d23050a213fb601aa0a45c6c0354148ac581668289fd3604d4cdad2440a8a0b0f4d8134144fcc8040229179a0090a663f00000000000000000000009b0268289e93604d0513a16059a0a27748c142884ded806a82915000000000004200b891b1f6602541488c000000000000000000000000000000006c04541489c0000000000000000000000000000000000000000000000000000021005c04d8f2440808a43e48c142998bc91820f3267923041e64ce4200b809b0e0000000000091820f3266a1005c04d8b24408a0a07a48c1079933000000000000b1190c8dab80000000000680242998dc0000000000000000000002460a14cc4e00000000000d00485331d9a00d4c4e2f00000000000000000000009b028a64d5000000000003401a989c560000000000000000000000000000000024c0a9cca764881521465c9804a828dd9360514c9af246098ccc360000000000000000000000c0041e64bf00000000000300107992f89b028a64d71a0084851bf000000000004d8145326ac91024a645ed26054851ab0601920989b488140232ae91828533159a00d884d3b260129ccb946c03459973c60042d32af9a00816663f24c0a01927e4c02539973c91022428cf8c0049e654c244082a087b680252146fcd006a2271b9a00d444e2f2601118a29e2e021514530918285330f930089665cf2601004cb9e4c025399738930280649d9a01580513fb40102ccc7c498140324dcd0040b331e9a00816662f2440890a35e488112146be9302c0289d9220418503e3402b00a277488142026be91026028d5d2505808daba60129ccb96680231138fc91820132d7923050a661b24c0b00a27e680353136f89102462857d23050a66171401120987b680353136e8d00ac0289bd30094e65c72460a9ccb74498153996b8d0040b330f9a0090c521e2440b011b17498160144dcd006c028998b008d0484db40102ccc5c680205998b491028404cde10088266af2460a9ccb7e4c0353992fa91820132df9220508099fa601118a29c48c153996f891820132d7d23054e65aba6022a0a366704a53024ea180c68465d522048c513e2460a9ccb766c411714330d006a6271f123054e65b33401218a4564c045313728d00486650d123054e653aa460a9ccb6e4981539969cc004c0288fd30085a65ce2440918a27f4c02169973cd0040b330f123054e65aea460a9ccb5f704a53024fad0048629151a0090c522f24c0a9ccb5e4881420263e910246289f9a0090c522e180093ccabe680753024fe9182a732d5526054e65aa4401314cd5e4881602363e88048404c5cc0049e655c24c0a9ccb56680753024eec804862913923054e65a32460a9ccb4f48c1009967cc004c0288dda00d4c4e2a26010b4cb7a4a415399688a0044b32af930085a65bf3401020a45a6802431486cd006a6271f98009805117a6010b4cb7c4881321466c918268eede8b008d0483db401218a43e680260998fc91020228d7930095051b7340118ccc7e30012799534d006a6270b922049504bda46098ccc5630012799578980468285d8c0049e655d340118ccc764c02059973cd004642917990090c521718008b8a17c680353138ec910262270d9a00d4c4e3726c08b4cb5e4c0234143389b022d32d69a00d4c4e3a26c09a19354680201146fc9804682867936045a65ae3401a989c3648c131998bc98046828658b008d050cd2440a889b36488142136ad2086a828de930095051be26c09a1935e2c0634234fa9804a828dd0b018d08d3aa460a2ccb7e4d8134326b89b024b329f9a00d4c4e2e2440988135f4d8105996bc9282c510d5d26050a65af26c09a193562c0234051365008a6629f5a00d4c4e1e246098ccc3e6803531389c9804a828a5a1005c4098ba6011a0a17e494162886be60024f32a793008d050ba180093cca9c48c142996fc930286649d130090a65cf2440808a35f0c0b34142fe980468285f12720d050bea4a0b14434f488131026aed006a6270f8302cd050bbc200b81130f48c1169953098040c28df130090a65cb2601290a176498142996acd00464290d910114850ab96242191a774c0243142ec9808a626e7930090a65c7180093cca7c3001171453091828532db9220404519f180093cca7e2c02121453c60024f329e130094e64cf180093cca7a4c03261453091826332d5923045a654d24a0b01934e48c1518869e5804680a1ed3008da65bf180083cc87a4981429969c93028628d71260550513a2460a9cca7d48c134776fd1004c53355923050a65bb24609a4cb74680232148ace086c404cdd23050a65ab98008b8a27a680342138ac9804a732a3a20098a66a72440921897d494160326bce09e6c049dd22049504adb403210127f48c131996ae60022e289e220098a66a3260102ccb9c4c02059973460042d32af123050a65afa440988131f488112144fe910224289f9900d880a2fa4a0b14cb563002009957c91820b32de923050a659f246082ccb7e680642024ee60040b32af9900d880a2ba6c0931935e4881310262e9182073317123041665be26c082ccb5a0c0206142f891828532d3da0090c51bf24a0b019356280224220f660042d32ae123054e6533246092ccb7e680342138fcc806c4050dd30114c4dce260129cca9e4c0254142ecd00441331f9a008c8521f18010b4caba488123326bc9b020b32d71900d880a1fa60129cca9c48c1009953c9302a7329f923050a659b26012a0a29e48c134776f8d8068aeea5130094e654b26a08b4ca784c025399528d006a626dd930088c50ce24608b4ca9e498153994f8918268eedd1a00d084e3730013011a372c4643146aed00684271d9a00896663f3401218a376680342138bc910284048fd22048c50bfa460804ca7f48c153994fe9182a310d5d230402653f2460904cc5e680243146f898044628679220508091ba440919935c680243146e89182a7329dd26054e653a3401218a36e6802431466c98046332e79a00d084e1b2440918a17e4941629984d0802e282cbd26054e653718008b8a29c6802059967891828532c3923054e6537b601a2bba9a488123142f89182a310d7cb12d0c51aaa460904cc3e488123142fad0040b32cf9b00d15dd4e24608b4ca9c6c03457752cc8068427138b1190c51afc6212989b56498143146bc58968628d7530095051473401a109c3e84025199abc98040c28de926050c51ab3601a2bba9e8c4253136a893028628d513008c665cb26022989b9648c1408869e9b020c28d7935045a653f3201218a34f4981431469cc00684270b936041851ae36022a0a2662c02011453c98040c28df9220450c83db401218a33c4c04531371c60024f326e231094c4dae2440808a27e4d4116994f491826332df92304c6659b26c09a1927e6802431467c9804a828a72100c5266af3401a989b7e4c0254145285890a8289fd2304c665bb26c09a1927c48c1059953c9b020c28d6a10094666ab24408a1909b84025199a9cd006a626db93604d0c93b1801a14cabe4d8134324e891026428d5922040450bfc6212989b4e300117144f8d004c5109de10094666a33401314427f48c131996bc91826332d7e31094c4daf2604a191b553003429956c9302a8289f9220404513fb201108a45e
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
mutual
theorem zL2:zAQ zAB 0 128=true:=by decide+kernel
theorem zL5:zAQ zAB 128 128=true:=by decide+kernel
theorem zMg:zAQ zAB 256 128=true:=by decide+kernel
theorem zMr:zAQ zAB 384 128=true:=by decide+kernel
theorem zMx:zAQ zAB 512 128=true:=by decide+kernel
theorem zMy:zAQ zAB 640 128=true:=by decide+kernel
theorem zMz:zAQ zAB 768 128=true:=by decide+kernel
theorem zMA:zAQ zAB 896 128=true:=by decide+kernel
theorem zL3:zAQ zAB 1024 128=true:=by decide+kernel
theorem zL4:zAQ zAB 1152 128=true:=by decide+kernel
theorem zL6:zAQ zAB 1280 128=true:=by decide+kernel
theorem zL7:zAQ zAB 1408 128=true:=by decide+kernel
theorem zL8:zAQ zAB 1536 128=true:=by decide+kernel
theorem zL9:zAQ zAB 1664 128=true:=by decide+kernel
theorem zMa:zAQ zAB 1792 128=true:=by decide+kernel
theorem zMb:zAQ zAB 1920 128=true:=by decide+kernel
theorem zMc:zAQ zAB 2048 128=true:=by decide+kernel
theorem zMd:zAQ zAB 2176 128=true:=by decide+kernel
theorem zMe:zAQ zAB 2304 128=true:=by decide+kernel
theorem zMf:zAQ zAB 2432 128=true:=by decide+kernel
theorem zMh:zAQ zAB 2560 128=true:=by decide+kernel
theorem zMi:zAQ zAB 2688 128=true:=by decide+kernel
theorem zMj:zAQ zAB 2816 128=true:=by decide+kernel
theorem zMk:zAQ zAB 2944 128=true:=by decide+kernel
theorem zMl:zAQ zAB 3072 128=true:=by decide+kernel
theorem zMm:zAQ zAB 3200 128=true:=by decide+kernel
theorem zMn:zAQ zAB 3328 128=true:=by decide+kernel
theorem zMo:zAQ zAB 3456 128=true:=by decide+kernel
theorem zMp:zAQ zAB 3584 128=true:=by decide+kernel
theorem zMq:zAQ zAB 3712 128=true:=by decide+kernel
theorem zMs:zAQ zAB 3840 128=true:=by decide+kernel
theorem zMt:zAQ zAB 3968 128=true:=by decide+kernel
theorem zMu:zAQ zAB 4096 128=true:=by decide+kernel
theorem zMv:zAQ zAB 4224 128=true:=by decide+kernel
theorem zMw:zAQ zAB 4352 69=true:=by decide+kernel
end
theorem zNf:zAB.zAV:=by
 intro i hi
 change i<4421 at hi
 by_cases h0:i<128
 ·exact zAU zL2 i (by lia) h0
 by_cases h128:i<256
 ·exact zAU zL5 i (by lia) h128
 by_cases h256:i<384
 ·exact zAU zMg i (by lia) h256
 by_cases h384:i<512
 ·exact zAU zMr i (by lia) h384
 by_cases h512:i<640
 ·exact zAU zMx i (by lia) h512
 by_cases h640:i<768
 ·exact zAU zMy i (by lia) h640
 by_cases h768:i<896
 ·exact zAU zMz i (by lia) h768
 by_cases h896:i<1024
 ·exact zAU zMA i (by lia) h896
 by_cases h1024:i<1152
 ·exact zAU zL3 i (by lia) h1024
 by_cases h1152:i<1280
 ·exact zAU zL4 i (by lia) h1152
 by_cases h1280:i<1408
 ·exact zAU zL6 i (by lia) h1280
 by_cases h1408:i<1536
 ·exact zAU zL7 i (by lia) h1408
 by_cases h1536:i<1664
 ·exact zAU zL8 i (by lia) h1536
 by_cases h1664:i<1792
 ·exact zAU zL9 i (by lia) h1664
 by_cases h1792:i<1920
 ·exact zAU zMa i (by lia) h1792
 by_cases h1920:i<2048
 ·exact zAU zMb i (by lia) h1920
 by_cases h2048:i<2176
 ·exact zAU zMc i (by lia) h2048
 by_cases h2176:i<2304
 ·exact zAU zMd i (by lia) h2176
 by_cases h2304:i<2432
 ·exact zAU zMe i (by lia) h2304
 by_cases h2432:i<2560
 ·exact zAU zMf i (by lia) h2432
 by_cases h2560:i<2688
 ·exact zAU zMh i (by lia) h2560
 by_cases h2688:i<2816
 ·exact zAU zMi i (by lia) h2688
 by_cases h2816:i<2944
 ·exact zAU zMj i (by lia) h2816
 by_cases h2944:i<3072
 ·exact zAU zMk i (by lia) h2944
 by_cases h3072:i<3200
 ·exact zAU zMl i (by lia) h3072
 by_cases h3200:i<3328
 ·exact zAU zMm i (by lia) h3200
 by_cases h3328:i<3456
 ·exact zAU zMn i (by lia) h3328
 by_cases h3456:i<3584
 ·exact zAU zMo i (by lia) h3456
 by_cases h3584:i<3712
 ·exact zAU zMp i (by lia) h3584
 by_cases h3712:i<3840
 ·exact zAU zMq i (by lia) h3712
 by_cases h3840:i<3968
 ·exact zAU zMs i (by lia) h3840
 by_cases h3968:i<4096
 ·exact zAU zMt i (by lia) h3968
 by_cases h4096:i<4224
 ·exact zAU zMu i (by lia) h4096
 by_cases h4224:i<4352
 ·exact zAU zMv i (by lia) h4224
 exact zAU zMw i (by lia) hi
set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
theorem zNd:zBG zAB:=by
 refine ⟨zNf,?_,?_,?_⟩
 ·have h:(List.range 4421).all (zGY zAB)=true:=by decide+kernel
  exact fun i hi=>List.all_eq_true.mp h i (List.mem_range.mpr hi)
 ·decide+kernel
 ·decide+kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
theorem zNe:zEa zAB:=by
 have h:(List.range 4421).all (zGh zAB)=true:=by decide+kernel
 exact fun i hi=>List.all_eq_true.mp h i (List.mem_range.mpr hi)
end KBNK.zA0.Zone
namespace KBNK
structure zCZ (N:ℕ) where
 zBm:Position N→ Prop
 loss:Position N→ ℤ
 height:Position N→ ℤ
 zAq:Position N→ ℤ
 up:Position N→ ℤ
 down:Position N→ ℤ
 leave:Position N→ ℤ→ Prop
 bail:Position N→ Prop
namespace zCZ
variable {N:ℕ} (b:zCZ N) {p q r:Position N} {D:ℤ}
def Good (D:ℤ) (p:Position N):=
 b.zBm p∧-1000000001≤ b.loss p-D∧b.loss p+b.zAq p≤ D∧
  8*(b.loss p-D)+b.up p+b.height p≤7∧
  8*(b.loss p-D)+b.down p-b.height p≤7
def zEc (D:ℤ) (p:Position N):=
 -1000000001≤ b.loss p-D∧b.loss p-D≤15∧ |b.height p|≤8000000135
def Tilt (p:Position N):=if 0≤ b.height p then b.up else b.down
def zEY (p r:Position N):=
 b.zBm r∧ |b.loss r-b.loss p|≤2∧ |b.height r-b.height p|≤1∧
 8*(b.loss r-b.loss p)+b.Tilt p r+
  (if 0≤ b.height p then b.height r-b.height p else b.height p-b.height r)≤ b.Tilt p p
def Hold (p:Position N):=
 ∃ keep:Position N→ Prop,keep p∧∀ r,keep r→
  |b.loss r-b.loss p|≤10∧ |b.height r-b.height p|≤5∧
  (b.bail r∨∀ q,whiteMove r q→ ∃ z,blackMove q z∧(zBq z∨keep z))
structure zAV (D:ℤ):Prop where
 bound:∀ p,b.zBm p→ -15≤ b.zAq p∧
  8*b.zAq p≤ b.up p∧b.up p≤8*b.zAq p+6∧
  8*b.zAq p≤ b.down p∧b.down p≤8*b.zAq p+6
 zDm:∀ p,b.zBm p→ b.zEc D p→
  (∃ t,b.leave p t∧t≤ b.zAq p)∨
  (∀ q,whiteMove p q→ ∃ r,blackMove q r∧(zBq r∨b.zEY p r))
 exit:∀ p,b.zBm p→ b.zEc D p→ b.loss p-D≤ -1000000000→ b.Hold p
variable {b}
theorem zM1 (hn:2≤ N) {k:ℕ} (a:b.Hold p) (win:matesWithin k p):
  ∃ r j,j≤ k∧matesWithin j r∧b.bail r∧
   |b.loss r-b.loss p|≤10∧ |b.height r-b.height p|≤5:=by
 obtain ⟨keep,zBN,step⟩:=a
 suffices ∀ i,∀ s,keep s→ matesWithin i s→
   ∃ r j,j≤ i∧matesWithin j r∧b.bail r∧
    |b.loss r-b.loss p|≤10∧ |b.height r-b.height p|≤5 from this k p zBN win
 intro i
 induction i with
 | zero=>intro s _ w;simp [matesWithin] at w
 | succ i ih=>
  intro s h w
  obtain ⟨x,y,t⟩:=step s h
  rcases t with z|z
  ·exact ⟨s,_,le_rfl,w,z,x,y⟩
  apply zCB hn w
  intro q l all _
  obtain ⟨r,a,g⟩:=z q l
  obtain ⟨ns,wr⟩:=all r a
  obtain ⟨t,j,le,e⟩:=ih r (g.resolve_left ns) wr
  exact ⟨t,j,by lia,e⟩
theorem start (v:b.zAV D) (a:b.zBm p)
  (d:-1000000001≤ b.loss p-D) (l:b.loss p+b.zAq p≤ D) (h:b.height p=0):
  b.Good D p:=by
 have:=v.bound p a
 exact ⟨a,d,l,by lia⟩
theorem zHV (v:b.zAV D) (a:b.Good D p):b.zEc D p:=by
 have:=v.bound p a.1
 unfold Good at a
 rw [zEc,abs_eq_max_neg]
 lia
theorem zA9 (v:b.zAV D) (a:b.Good D p) (l:-1000000000< b.loss p-D)
  (z:b.zEY p r):b.Good D r:=by
 have u:=v.bound p a.1
 have w:=v.bound r z.1
 unfold Good at a
 refine ⟨z.1,?_⟩
 by_cases h:0≤ b.height p
 ·simp only [zEY,Tilt,if_pos h,abs_eq_max_neg] at z
  have:b.loss r+b.zAq r≤ D:=by lia
  lia
 ·simp only [zEY,Tilt,if_neg h,abs_eq_max_neg] at z
  have:b.loss r+b.zAq r≤ D:=by lia
  lia
theorem play (hn:2≤ N) (v:b.zAV D) {k:ℕ}
  (win:matesWithin k p) (a:b.Good D p) (stop:Position N→ Prop):
  ∃ r j,j≤ k∧matesWithin j r∧
   ((b.Good D r∧(stop r∨∃ t,b.leave r t∧b.loss r+t≤ D))∨
    (b.bail r∧-1000000011≤ b.loss r-D∧b.loss r-D≤ -999999990∧ |b.height r|≤8000000140)):=by
 induction k generalizing p with
 | zero=>simp [matesWithin] at win
 | succ k ih=>
  by_cases z:stop p
  ·exact ⟨p,_,le_rfl,win,.inl ⟨a,.inl z⟩⟩
  have d:=zHV v a
  by_cases low:b.loss p-D≤ -1000000000
  ·obtain ⟨r,j,le,w,bail,x,y⟩:=zM1 hn (v.exit p a.1 d low) win
   refine ⟨r,j,le,w,.inr ⟨bail,?_⟩⟩
   simp only [zEc,abs_eq_max_neg] at d x y ⊢
   lia
  rcases v.zDm p a.1 d with ⟨t,w,le⟩|step
  ·have:=a.2.2.1
   exact ⟨p,_,le_rfl,win,.inl ⟨a,.inr ⟨t,w,by lia⟩⟩⟩
  apply zCB hn win
  intro q h all _
  obtain ⟨r,l,g⟩:=step q h
  obtain ⟨ns,wr⟩:=all r l
  obtain ⟨u,j,jl,q'⟩:=ih wr (zA9 v a (by lia) (g.resolve_left ns))
  exact ⟨u,j,by lia,q'⟩
end zCZ
end KBNK
namespace KBNK.zAe
open zAn
variable {r s c x y u v i j:ℤ} {h g:ℕ}
theorem zH1:loc r s 1 x y u v=loc r s 0 x y u v+121:=by
 simp only [loc,zAy,Int.toNat_one,Int.toNat_zero]
 ring
theorem zKi (hc:zAx c) (hh:h<9):
  bit g (loc r s ((c+i+j)%2) x y u v) h→
  bit (zDM i j g) (loc r s c x y u v) h:=by
 have z:=zJi hc r s x y u v
 have a:loc r s c x y u v< C.count:=zDF hc _ _ _ _ _ _
 unfold zAx at hc
 rw [zDM]
 split
 ·rw [show (c+i+j)%2=c by lia];exact id
 intro t
 rw [bor,band,band,zB8 a hh (by decide:0< C.size),
  zB8 a hh (by decide:1< C.size),z]
 by_cases e:c=0
 ·left
  rw [show (c+i+j)%2=1 by lia,zH1] at t
  rw [e,zHN]
  exact ⟨t,rfl⟩
 ·right
  rw [show (c+i+j)%2=0 by lia] at t
  rw [show c=1 by lia,zH1,zHK _ _ (by lia),Nat.add_sub_cancel]
  exact ⟨t,rfl⟩
set_option maxHeartbeats 1200000 in
theorem trans (hc:zAx c) (hh:h<9) (e:zAb.Unit i j):
  bit g (loc (r-i) (s-j) ((c+i+j)%2) (x-i) (y-j) (u-i-j) (v-i+j)) h→
  bit (zFR i j g) (loc r s c x y u v) h:=by
 intro t
 unfold zAb.Unit at e
 rw [show u-i-j=u+(-i-j) by lia,show v-i+j=v+(j-i) by lia,
  sub_eq_add_neg r,sub_eq_add_neg s,sub_eq_add_neg x,sub_eq_add_neg y] at t
 unfold zFR
 apply move (zHe hc s x y u v) hh r (-i) _ (by lia)
 apply move (zHf hc (r+-i) x y u v) hh s (-j) _ (by lia)
 apply move (zCc hc (r+-i) (s+-j) y u v) hh x (-i) _ (by lia)
 apply move (zCd hc (r+-i) (s+-j) (x+-i) u v) hh y (-j) _ (by lia)
 apply move (zBZ hc (r+-i) (s+-j) (x+-i) (y+-j) v) hh u (-i-j) _ (by lia)
 apply move (zBT hc (r+-i) (s+-j) (x+-i) (y+-j) (u+(-i-j))) hh v (j-i) _ (by lia)
 exact zKi hc hh t
theorem zJP (hc:zAx c) (hh:h<9) {r' s' x' y' u' v':ℤ} {w:ℕ}
  (a:((x'-x,y'-y) ∈ zAb.moves∧r'=r∧s'=s∧u'=u∧v'=v)∨
   (x'=x∧y'=y∧zAb.zBe u v r s u' v' r' s' w))
  (t:bit g (loc r' s' c x' y' u' v') h):bit (zBw g) (loc r s c x y u v) h:=by
 rw [zBw,bor,bor,bor,zAb.zB0,zAb.zB0,
  zFc zAb.moves (fun p=>zBy X p.1 (zBy Y p.2 g)),
  zFc zAb.zA2 (fun p=>zBy R p.1 (zBy S p.2 g))]
 rcases a with ⟨m,e1,e2,e3,e4⟩|⟨e1,e2,z⟩
 ·subst r' s' u' v'
  have e:=(zAb.zA1 m).1
  change zAb.Unit (x'-x) (y'-y) at e
  unfold zAb.Unit at e
  left;left;left
  refine ⟨_,m,?_⟩
  apply move (zCc hc r s y u v) hh x (x'-x) _ (by lia)
  rw [show x+(x'-x)=x' by lia]
  apply move (zCd hc r s x' u v) hh y (y'-y) _ (by lia)
  rw [show y+(y'-y)=y' by lia]
  exact t
 subst x' y'
 cases z with
 | king=>
  exact .inr (zEi (zBT hc r s x y u) hh v v g t)
 | knight p hp=>
  have e:=zAb.zEx hp
  left;left;right
  exact ⟨p,hp,move (zHe hc s x y u v) hh r p.1 _ e.1
   (move (zHf hc (r+p.1) x y u v) hh s p.2 g e.2 t)⟩
 | bishopU=>exact .inl (.inr (zEi (zBZ hc r s x y v) hh u u' g t))
 | bishopV=>exact .inr (zEi (zBT hc r s x y u) hh v v' g t)
end KBNK.zAe
namespace KBNK.zAe
open zAn
variable {a b i j:ℤ} {k g z:ℕ}
theorem zAA (h:Box a b):seat a b<9:=by
 unfold Box at h
 unfold seat;lia
theorem zNg (h:Box a b) (m:zAb.Unit i j):
  zEJ i<512∧((zEJ i).testBit (seat a b)=true↔-4≤ a+i∧a+i≤4):=by
 unfold Box at h
 unfold zAb.Unit at m
 obtain ⟨_,_,_,_⟩:=h
 obtain ⟨_,_,_,_⟩:=m
 unfold seat
 interval_cases a <;> interval_cases i <;> decide
theorem zK3 {r:Rows} (hk:k< count) (h:Box a b) (m:zAb.Unit i j):
  bit (edge i j z r b) k (seat a b)↔
  (Box (a+i) (b+j)∧bit (r (b+j)) k (seat (a+i) (b+j)))∨
  (¬Box (a+i) (b+j)∧bit z k (seat a b)):=by
 obtain ⟨lo,e⟩:=zNg h m
 have a1:bit (fill count (zEJ i)) k (seat a b)↔-4≤ a+i∧a+i≤4:=by
  rw [zFd (zAA h),zCN hk lo,e]
 by_cases y:-3≤ b+j∧b+j≤3
 ·rw [edge,if_pos y,bor,band,band,inv,zDU hk (zAA h),a1]
  by_cases d:-4≤ a+i∧a+i≤4
  ·have t:Box (a+i) (b+j):=by unfold Box;lia
   simp only [d,t,and_true,true_and,not_true_eq_false,and_false,false_and,or_false]
   simp only [zGf,bit]
   unfold Box at h
   split
   ·rename_i l
    rw [Nat.testBit_shiftLeft]
    have ge:i.natAbs≤9*k+seat a b:=by unfold seat;lia
    rw [show 9*k+seat a b-i.natAbs=9*k+seat (a+i) (b+j) by unfold seat;lia]
    simp [ge]
   ·rw [Nat.testBit_shiftRight,show _+_=9*k+seat (a+i) (b+j) by unfold seat;lia]
  have t:¬ Box (a+i) (b+j):=by unfold Box;lia
  simp [t,d]
 have t:¬ Box (a+i) (b+j):=by unfold Box;lia
 simp [edge,t,y]
end KBNK.zAe
namespace KBNK.zAe
open zAn
open zAn.Axis
variable {h k:ℕ} {r s c x y u v i j:ℤ}
theorem xor (x y k h:ℕ):bit (x ^^^ y) k h↔¬(bit x k h↔bit y k h):=by
 rw [bit,bit,bit,Nat.testBit_xor]
 cases x.testBit (9*k+h) <;> cases y.testBit (9*k+h) <;> decide
theorem zDD {a:Axis} {d:ℤ} {f:ℤ→ ℕ} (sl:zAI a d f)
  (hh:h<9) (x:ℤ) (b:-d< i∧i< d):
  bit (eqn a i) (f (clip d x)) h↔x=i:=by
 have e:=sl.len
 have w:=sl.radius
 have z:=zAb.zAf d x w
 obtain ⟨l,k⟩:=sl.addr _ z.1 z.2
 rw [eqn,zB8 l hh (by lia),k]
 unfold clip;lia
theorem zDw {a:Axis} {f:ℤ→ ℕ} (sl:zAI a 4 f)
  (hh:h<9) (x:ℤ) (b:-1≤ i∧i≤1):
  bit (near a i) (f (clip 4 x)) h↔ |x-i|≤1:=by
 rw [near,bor,bor,zDD sl hh x (by lia),zDD sl hh x (by lia),
  zDD sl hh x (by lia),abs_eq_max_neg]
 lia
theorem zHG (hc:zAx c) (hh:h<9) (a:-4≤ i∧i≤4) (b:-4≤ j∧j≤4):
  bit (knight i j) (loc r s c x y u v) h↔r=i∧s=j:=by
 rw [knight,band,loc,zDD (zHe hc s x y u v) hh r (by lia),
  zDD (zHf hc r x y u v) hh s (by lia)]
theorem zIC (hc:zAx c) (hh:h<9) (m:zAb.Unit i j):
  (bit (zHq i j) (loc r s c x y u v) h↔ |x-i|≤1∧ |y-j|≤1)∧
  (bit (rayU i j) (loc r s c x y u v) h↔u=i+j)∧
  (bit (rayV i j) (loc r s c x y u v) h↔v=i-j)∧
  (bit (knight i j) (loc r s c x y u v) h↔r=i∧s=j):=by
 unfold zAb.Unit at m
 refine ⟨?_,?_,?_,zHG hc hh (by lia) (by lia)⟩
 ·exact (band ..).trans (and_congr (zDw (zCc hc r s y u v) hh x (by lia))
   (zDw (zCd hc r s x u v) hh y (by lia)))
 ·exact zDD (zBZ hc r s x y v) hh u (by lia)
 ·exact zDD (zBT hc r s x y u) hh v (by lia)
theorem zFo (hc:zAx c) (hh:h<9) (m:zAb.Unit i j):
  bit (zEM i j) (loc r s c x y u v) h↔zAb.zDo r s i j:=by
 rw [zEM,zAb.zB0,zFc zAb.zA2 (fun p=>knight (i+p.1) (j+p.2))]
 apply exists_congr
 intro p
 apply and_congr_right
 intro e
 have:=zAb.zEx e
 unfold zAb.Unit at m
 exact zHG hc hh (by lia) (by lia)
theorem zH6 {a:Axis} {f:ℤ→ ℕ} (sl:zAI a 4 f)
  (hc:zAx c) (hh:h<9) (ok:(u+c)%2=1)
  (ix:f (clip 4 u)=k) (lt:k< count) (col:C.zAt k=c.toNat):
  bit (zBr a) k h:=by
 have e:a.size=9:=sl.len
 obtain ⟨l,t⟩:=sl.addr _ (zAb.zAf 4 u (by decide)).1
  (zAb.zAf 4 u (by decide)).2
 rw [ix] at l t
 rw [zBr,bor,bor,xor,zB8 l hh (by lia),zB8 l hh (by lia),
  zHv lt hh,zAb.zEB l,zB8 (show k< C.count from lt) hh (by decide),col,t]
 unfold zAx at hc
 unfold zAb.mark
 split <;> simp <;> unfold clip at* <;> lia
def zEe (r s x y u v:ℤ):=
 ¬ (|x|≤1∧ |y|≤1)∧¬ (r=0∧s=0)∧¬ (u=0∧v=0)
theorem zIB (hc:zAx c) (hh:h<9) (a:zEe r s x y u v):
  bit post (loc r s c x y u v) h:=by
 obtain ⟨t,b,d,e⟩:=zIC (r:=r) (s:=s) (x:=x) (y:=y) (u:=u) (v:=v)
  hc hh (i:=0) (j:=0) (by unfold zAb.Unit;decide)
 rw [post,inv,zDU (zDF hc _ _ _ _ _ _) hh,bor,bor,band,t,b,d,e]
 simpa [zEe,not_or,and_assoc] using a
theorem zLk (hc:zAx c) (hh:h<9) (a:zEe r s x y u v)
  (pu:(u+c)%2=1) (pv:(v+c)%2=1) {g:ℕ}
  (no:¬ bit (zC2 g) (loc r s c x y u v) h):
  bit (base g) (loc r s c x y u v) h:=by
 have hi:=zDF hc r s x y u v
 have co:=zJi hc r s x y u v
 rw [base,band,band,band,inv,zDU hi hh]
 exact ⟨⟨⟨zIB hc hh a,zH6 (zBZ hc r s x y v) hc hh pu rfl hi co⟩,
  zH6 (zBT hc r s x y u) hc hh pv rfl hi co⟩,no⟩
end KBNK.zAe
namespace KBNK.zAe
open zAn
open zAb (moves P)
variable {r s c x y u v a b:ℤ} {t k h:ℕ} {g:Rows}
theorem zK0 {α:Type} (l:List α) (p:α→ ℕ) {w:ℕ} (e:bit w k h):
  bit (l.foldr (fun a z=>p a &&& z) w) k h↔
   ∀ j ∈ l,bit (p j) k h:=by
 induction l with
 | nil=>exact iff_of_true e (by simp)
 | cons z l ih=>rw [List.foldr_cons,band,ih];simp
def zE1 (t:ℕ) (g:Rows) (r s c x y u v a b:ℤ):=
 if Box a b then ¬bit (g b) (loc r s c x y u v) (seat a b)
 else ∃ h<9,¬bit t (loc r s c x y u v) h
theorem zGi (hc:zAx c) (hh:Box a b)
  (legal:zEe r s x y u v)
  (live:¬bit (zDa t g b) (loc r s c x y u v) (seat a b)):
  ∃ i j,(i,j) ∈ moves∧¬ (|x-i|≤1∧ |y-j|≤1)∧
   ¬zAb.zDo r s i j∧(u=i+j↔v=i-j)∧
   ((r=i∧s=j)∨(u=i+j∧v=i-j)∨
    zE1 t g (r-i) (s-j) ((c+i+j)%2) (x-i) (y-j) (u-i-j) (v-i+j) (a+i) (b+j)):=by
 have l:=zDF hc r s x y u v
 have z:=zAA hh
 rw [zDa,band,zK0 moves (zFh t g b) (zIg l z)] at live
 have n:=mt (And.intro (zIB hc z legal)) live
 push Not at n
 obtain ⟨⟨i,j⟩,m,e⟩:=n
 have e1:zAb.Unit i j:=(zAb.zA1 m).1
 obtain ⟨k,u1,v1,d⟩:=zIC (r:=r) (s:=s) (x:=x) (y:=y) (u:=u) (v:=v) hc z e1
 simp only [zFh] at e
 rw [bor,bor,bor,k,zFo hc z e1,xor,u1,v1,band,inv,zDU l z,bor,band,d,u1,v1,
  not_or,not_or,not_or,not_not] at e
 refine ⟨i,j,m,e.1.1.1,e.1.1.2,e.1.2,?_⟩
 by_cases take:(r=i∧s=j)∨(u=i+j∧v=i-j)
 ·exact take.elim Or.inl (fun h=> .inr (.inl h))
 right;right
 have h1:=mt (trans (g:=edge i j t g b) (r:=r) (s:=s) (x:=x) (y:=y) (u:=u) (v:=v)
  hc z e1) (mt (And.intro take) e.2)
 have h2:zAx ((c+i+j)%2):=by unfold zAx;lia
 have l':=zDF h2 (r-i) (s-j) (x-i) (y-j) (u-i-j) (v-i+j)
 rw [zK3 l' hh e1] at h1
 unfold zE1
 split
 ·exact fun e=>h1 (.inl ⟨by assumption,e⟩)
 ·exact ⟨_,z,fun e=>h1 (.inr ⟨by assumption,e⟩)⟩
end KBNK.zAe
namespace KBNK
structure zAp (n:ℕ) where
 file:Square n→ ℤ
 lip:∀ x y,kingStep x y→ file y≤ file x+1
 zBm:Position n→ Prop
 G:Position n→ ℤ
namespace zAp
variable {n:ℕ} (s:zAp n)
def X (p:Position n):=s.file p.blackKing
def K (p:Position n):=s.file p.whiteKing
def zBc (p q:Position n):ℤ:=if q.whiteKing=p.whiteKing then 0 else 1
def zAE (p q:Position n):ℤ:=if q.knight=p.knight then 0 else 1
def lead (p:Position n):=s.G p≤6*(s.X p-s.K p)
structure zAV (finish:Position n→ Prop):Prop where
 zAW:∀ p,s.zBm p→12≤ s.G p∧s.G p≤144
 zC2:∀ p,s.zBm p→ s.lead p→ ¬ finish p→
  ∀ q,whiteMove p q→(q.blackInCheck∨∃ r,blackMove q r)→
  ∃ r,blackMove q r∧(zBq r∨
   (s.zBm r∧s.G r+6*zBc p q+zAE p q≤ s.G p+6*(s.X r-s.X p)))
section
variable {s} {p q r:Position n}
theorem zIw (s:zAp n) (w:whiteMove p q) (b:blackMove q r):
  s.K r≤ s.K p+zBc p q:=by
 unfold K zBc
 rw [b.2.1]
 split
 ·rename_i h
  simp [h]
 ·rename_i h
  rcases w.2.2 with ⟨m,_⟩|⟨e,_⟩|⟨e,_⟩
  ·exact s.lip _ _ m
  ·contradiction
  ·contradiction
theorem zMO (w:whiteMove p q) (b:blackMove q r) (a:s.lead p)
  (i:s.G r+6*zBc p q+zAE p q≤ s.G p+6*(s.X r-s.X p)):
  s.lead r:=by
 have k:=zIw s w b
 have m:0≤ zAE p q:=by unfold zAE;split <;> decide
 unfold lead at*
 lia
end
inductive Path (s:zAp n) (finish:Position n→ Prop):
  Position n→ Position n→ ℕ→ ℤ→ ℤ→ Prop where
 | done {p}:s.zBm p→ s.lead p→ finish p→ Path s finish p p 0 0 0
 | more {p q r u t k a}:s.zBm p→ s.lead p→ ¬ finish p→
   whiteMove p q→ blackMove q r→
   s.G r+6*zBc p q+zAE p q≤ s.G p+6*(s.X r-s.X p)→
   Path s finish r u t k a→
   Path s finish p u (t+1) (zBc p q+k) (zAE p q+a)
variable {s} {p r:Position n} {finish:Position n→ Prop}
theorem zKJ (hn:2≤ n) (v:s.zAV finish) {m}
  (w:matesWithin m p) (a:s.zBm p) (l:s.lead p):
  ∃ r j k h,j≤ m∧matesWithin j r∧s.Path finish p r (m-j) k h:=by
 induction m generalizing p with
 | zero=>simp [matesWithin] at w
 | succ m ih=>
  by_cases f:finish p
  ·exact ⟨p,m+1,0,0,le_rfl,w,by rw [Nat.sub_self];exact .done a l f⟩
  apply zCB hn w
  intro q hq all hm
  obtain ⟨r,hr,hr'⟩:=v.zC2 p a l f q hq hm.symm
  obtain ⟨ns,wr⟩:=all r hr
  obtain ⟨d,i⟩:=hr'.resolve_left ns
  obtain ⟨u,j,k,h,le,wu,path⟩:=ih wr d (zMO hq hr l i)
  refine ⟨u,j,zBc p q+k,zAE p q+h,by lia,wu,?_⟩
  rw [show m+1-j=m-j+1 by lia]
  exact .more a l f hq hr i path
theorem zFK {t k h} (a:s.Path finish p r t k h):
  s.zBm p∧s.zBm r∧s.lead r∧finish r∧
  0≤ k∧0≤ h∧k+h≤ t∧s.K r≤ s.K p+k∧
  s.G r+6*k+h≤ s.G p+6*(s.X r-s.X p):=by
 induction a with
 | done d l f=>exact ⟨d,d,l,f,by simp⟩
 | @more p q r u t k a d l f w b h _ ih=>
  have e:=zIw s w b
  have m:0≤ zBc p q∧0≤ zAE p q∧zBc p q+zAE p q≤1:=by
   rcases w.2.2 with ⟨_,_,hn⟩|⟨hk,_⟩|⟨hk,_⟩ <;>
    unfold zBc zAE <;> split_ifs <;> first | contradiction | decide
  exact ⟨d,ih.2.1,ih.2.2.1,ih.2.2.2.1,by lia⟩
theorem zOy {t k h} (v:s.zAV finish) (a:s.Path finish p r t k h):
  6*k+h≤6*(s.X r-s.X p+22)∧
  h≤6*(s.X r-s.K r-(s.X p-s.K p)+22):=by
 have j:=zFK a
 have:=v.zAW p j.1
 have:=v.zAW r j.2.1
 lia
end zAp
end KBNK
namespace KBNK
structure zAa (n:ℕ) where
 x:Square n→ ℤ
 y:Square n→ ℤ
 metric:∀ a b:Square n,
  (|x a-x b|=distance a.1 b.1∧ |y a-y b|=distance a.2 b.2)∨
  (|x a-x b|=distance a.2 b.2∧ |y a-y b|=distance a.1 b.1)
namespace zAa
variable {n:ℕ} (f:zAa n) {a b:Square n}
def Room (a:Square n):Prop:=
 ∀ i j,zAb.Unit i j→ ∃ z,f.x z=f.x a+i∧f.y z=f.y a+j
theorem inj (hx:f.x a=f.x b) (hy:f.y a=f.y b):a=b:=by
 have m:=f.metric a b
 simp only [hx,hy,sub_self,abs_zero,distance] at m
 ext <;> lia
theorem lip (h:kingStep a b):
  zAb.Unit (f.x b-f.x a) (f.y b-f.y a):=by
 have m:=f.metric b a
 unfold kingStep distance at h
 simp only [abs_eq_max_neg,distance] at m
 unfold zAb.Unit
 lia
theorem far (h:f.x a+2≤ f.x b):zBp a b:=by
 have m:=f.metric a b
 simp only [abs_eq_max_neg] at m
 unfold zBp
 lia
theorem step {i j:ℤ} (m:(i,j) ∈ zAb.moves)
  (e:f.x b=f.x a+i) (q:f.y b=f.y a+j):kingStep a b:=by
 obtain ⟨u,w⟩:=zAb.zA1 m
 change zAb.Unit i j at u
 unfold zAb.Unit at u
 have t:=f.metric a b
 simp only [abs_eq_max_neg] at t
 refine ⟨?_,by lia⟩
 rintro rfl
 exact w (Prod.ext (by simp;lia) (by simp;lia))
theorem diag (h:distance a.1 b.1=distance a.2 b.2):
  f.x a+f.y a=f.x b+f.y b∨f.x a-f.y a=f.x b-f.y b:=by
 have m:=f.metric a b
 simp only [abs_eq_max_neg] at m
 lia
set_option maxHeartbeats 1200000 in
theorem leap (h:knightStep a b):
  (f.x b-f.x a,f.y b-f.y a) ∈ zAb.zA2:=by
 have m:=f.metric a b
 unfold knightStep at h
 have key:(|f.x b-f.x a|=1∧ |f.y b-f.y a|=2)∨
   (|f.x b-f.x a|=2∧ |f.y b-f.y a|=1):=by
  rw [abs_sub_comm,abs_sub_comm (f.y b)]
  lia
 clear m h
 simp only [zAb.zA2,List.mem_cons,List.not_mem_nil,or_false,Prod.ext_iff]
 simp only [abs_eq_max_neg] at key
 lia
def dx (o z:Square n):=f.x z-f.x o
def dy (o z:Square n):=f.y z-f.y o
def u (o z:Square n):=f.dx o z+f.dy o z
def v (o z:Square n):=f.dx o z-f.dy o z
theorem zFW {q:Position n} {b r z:Square n} {i j:ℤ}
  (hq:q.legal) (hb:q.bishop=some b) (hr:q.knight=some r)
  (move:(i,j) ∈ zAb.moves)
  (ex:f.x z=f.x q.blackKing+i) (ey:f.y z=f.y q.blackKing+j)
  (far:zBp q.whiteKing z)
  (hn:¬ zAb.zDo (f.dx q.blackKing r) (f.dy q.blackKing r) i j)
  (hd:f.u q.blackKing b=i+j↔f.v q.blackKing b=i-j):
  blackMove q (zAk q z):=by
 apply zA5 hq (f.step move ex ey) far
 rintro (⟨a,ha,att⟩|⟨a,ha,att⟩)
 ·have e:=zBU ha
  rw [hb,Option.some.injEq] at e
  subst a
  have diag:=f.diag (a:=b) (b:=z) att.2.1
  unfold u v dx dy at hd
  apply att.1
  change b=z
  exact (f.inj (by lia) (by lia))
 ·have e:=zBU ha
  rw [hr,Option.some.injEq] at e
  subst a
  change knightStep r z at att
  have back:knightStep z r:=by
   unfold knightStep distance at att ⊢
   lia
  exact hn ⟨_,f.leap back,by unfold dx;lia,by unfold dy;lia⟩
end zAa
end KBNK
namespace KBNK
open zAb zAn
namespace zAa
variable {N:ℕ} (f:zAa N) {p q:Position N} {b r:Square N}
theorem act (w:whiteMove p q) (hb:p.bishop=some b) (hr:p.knight=some r):
  ∃ b' r' t,q.bishop=some b'∧q.knight=some r'∧
  zAb.zBe (f.u p.blackKing b) (f.v p.blackKing b)
   (f.dx p.blackKing r) (f.dy p.blackKing r)
   (f.u p.blackKing b') (f.v p.blackKing b')
   (f.dx p.blackKing r') (f.dy p.blackKing r') t∧
  (t:ℤ)=6*zAp.zBc p q+zAp.zAE p q∧
  f.x q.whiteKing≤ f.x p.whiteKing+zAp.zBc p q∧
  0≤ zAp.zAE p q:=by
 unfold zAp.zBc zAp.zAE
 rcases w.2.2 with ⟨m,c,d⟩|⟨c,d,a,t,e,s,h⟩|⟨c,d,a,t,e,s,h⟩
 ·have z:=f.lip m
  unfold zAb.Unit at z
  rw [if_neg m.1.symm,if_pos d]
  exact ⟨b,r,6,c.trans hb,d.trans hr,.king,by lia⟩
 ·rw [hb,Option.some.injEq] at e
  subst a
  rw [if_pos c,if_pos d]
  refine ⟨t,r,0,s,d.trans hr,?_,by rw [c];lia⟩
  rcases f.diag h.2.1 with m|m
  ·rw [show f.u p.blackKing t=f.u p.blackKing b by unfold u dx dy;lia]
   exact .bishopV _
  ·rw [show f.v p.blackKing t=f.v p.blackKing b by unfold v dx dy;lia]
   exact .bishopU _
 ·rw [hr,Option.some.injEq] at e
  subst a
  have ne:q.knight≠p.knight:=by
   rw [s,hr,ne_eq,Option.some.injEq]
   rintro rfl
   simp [knightStep,distance] at h
  rw [if_pos c,if_neg ne]
  refine ⟨b,t,1,d.trans hb,s,?_,by rw [c];lia⟩
  rw [show f.dx p.blackKing t=f.dx p.blackKing r+(f.x t-f.x r) by unfold dx;lia,
    show f.dy p.blackKing t=f.dy p.blackKing r+(f.y t-f.y r) by unfold dy;lia]
  exact .knight _ (f.leap h)
def zAv (l:ℤ) (a:Square N):=f.x a-f.y a-l
def code (l:ℤ) (a b r:Square N):=
 cell (f.u a b) (f.v a b) (f.dx a r) (f.dy a r) (f.zAv l a)
def Fit (l:ℤ) (p:Position N):Prop:=
 (-8≤ f.zAv l p.blackKing∧f.zAv l p.blackKing≤8)∧
 ∃ b r,p.bishop=some b∧p.knight=some r∧(f.x b-f.y b-l)%2=1
def zBt (l:ℤ) (g:ℕ):zAp N where
 file:=f.x
 lip a b m:=by have:=f.lip m;unfold zAb.Unit at this;lia
 zBm:=f.Fit l
 G p:=byte g (f.code l p.blackKing (p.bishop.getD p.blackKing) (p.knight.getD p.blackKing))
theorem zAD {l:ℤ} {g:ℕ} (hb:p.bishop=some b) (hr:p.knight=some r):
  (f.zBt l g).G p=byte g (f.code l p.blackKing b r):=by
 simp only [zBt,hb,hr,Option.getD_some]
theorem zCh {o b b' r r':Square N} {t:ℕ} {l:ℤ}
  (a:zAb.zBe (f.u o b) (f.v o b) (f.dx o r) (f.dy o r)
   (f.u o b') (f.v o b') (f.dx o r') (f.dy o r') t)
  (c:(f.x b-f.y b-l)%2=1):
  (f.x b'- f.y b'- l)%2=1∧
  (f.zAv l o+f.u o b')%2=1∧(f.zAv l o+f.v o b')%2=1:=by
 have diag:f.u o b'=f.u o b∨f.v o b'=f.v o b:=by
  suffices ∀ {u v x y u' v' x' y':ℤ} {w},zAb.zBe u v x y u' v' x' y' w→
    u'=u∨v'=v from this a
  intros
  cases ‹zAb.zBe _ _ _ _ _ _ _ _ _› <;> simp
 unfold zAv u v dx dy at*
 lia
theorem land {l:ℤ} {g m:ℕ} {i j:ℤ} {z:Square N}
  (hq:q.legal) (hb:q.bishop=some b) (hr:q.knight=some r)
  (c:(f.x b-f.y b-l)%2=1)
  (move:(i,j) ∈ zAb.moves)
  (ex:f.x z=f.x q.blackKing+i) (ey:f.y z=f.y q.blackKing+j)
  (far:6*(f.x q.blackKing-f.x q.whiteKing) ≥ (m:ℤ)∨zBp q.whiteKing z)
  (a:zGe g (f.u q.blackKing b) (f.v q.blackKing b)
   (f.dx q.blackKing r) (f.dy q.blackKing r) (f.zAv l q.blackKing) i j m):
  blackMove q (zAk q z)∧(zBq (zAk q z)∨
   (f.Fit l (zAk q z)∧(f.zBt l g).G (zAk q z)≤(m:ℤ)+6*i)):=by
 obtain ⟨⟨hn,hd⟩,lb,rest⟩:=a
 refine ⟨f.zFW hq hb hr move ex ey (far.elim (fun _=>f.far (by lia)) id) hn hd,?_⟩
 by_cases eb:b=z
 ·left;left;simp [zAk,hb,eb]
 by_cases er:r=z
 ·left;right;simp [zAk,hr,er]
 right
 have b':(zAk q z).bishop=some b:=by simp [zAk,hb,eb]
 have r':(zAk q z).knight=some r:=by simp [zAk,hr,er]
 rcases rest with (a|a)|⟨bd,pay⟩
 ·unfold dx dy at a
  exact False.elim (er (f.inj (by lia) (by lia)))
 ·unfold u v dx dy at a
  exact False.elim (eb (f.inj (by lia) (by lia)))
 have de:f.zAv l z=f.zAv l q.blackKing+(i-j):=by unfold zAv;lia
 refine ⟨⟨by change -8≤ f.zAv l z∧f.zAv l z≤8;rwa [de],b,r,b',r',c⟩,?_⟩
 rw [f.zAD b' r']
 change (byte g (f.code l z b r):ℤ)≤ _
 unfold code
 rw [de,show f.u z b=f.u q.blackKing b+(-i-j) by unfold u dx dy;lia,
   show f.v z b=f.v q.blackKing b+(j-i) by unfold v dx dy;lia,
   show f.dx z r=f.dx q.blackKing r+-i by unfold dx;lia,
   show f.dy z r=f.dy q.blackKing r+-j by unfold dy;lia]
 exact pay
theorem zBr {l:ℤ} {g:ℕ} (e:zBD g) {finish:Position N→ Prop}
  (zAZ:∀ p,f.Fit l p→(f.zBt l g).lead p→ ¬ finish p→ f.Room p.blackKing):
  (f.zBt l g).zAV finish:=by
 constructor
 ·intro p h
  obtain ⟨a,b,r,hb,hr,c⟩:=h
  rw [f.zAD hb hr]
  have z:=e.zCs (zAX (f.u p.blackKing b) (f.v p.blackKing b)
   (f.dx p.blackKing r) (f.dy p.blackKing r) a)
  unfold code
  lia
 intro p h lead nf q w _
 have room:=zAZ p h lead nf
 obtain ⟨a,b,r,hb,hr,c⟩:=h
 obtain ⟨b',r',t,hb',hr',act,wt,k,nn⟩:=f.act w hb hr
 obtain ⟨c',pu,pv⟩:=f.zCh act c
 have pay:=e.zAs a act
 have lim:=(e.zCs (zAX (f.u p.blackKing b) (f.v p.blackKing b)
  (f.dx p.blackKing r) (f.dy p.blackKing r) a)).2
 obtain ⟨i,j,m,v⟩:=e.zCl.zA5 a pu pv (x:=f.dx p.blackKing r') (y:=f.dy p.blackKing r')
  (by lia)
 obtain ⟨z,ex,ey⟩:=room i j (zA1 m).1
 unfold zAp.lead at lead
 rw [f.zAD hb hr] at lead
 change (byte g (f.code l p.blackKing b r):ℤ)≤6*(f.x p.blackKing-f.x p.whiteKing) at lead
 unfold code at lead
 have next:=f.land (q:=q) (l:=l) (g:=g) (m:=byte (zAK g) (f.code l p.blackKing b' r'))
  w.1 hb' hr' c' m (by rw [w.2.1];exact ex) (by rw [w.2.1];exact ey)
  (.inl (by rw [w.2.1];unfold code;lia)) (by rw [w.2.1];exact v)
 refine ⟨zAk q z,next.1,next.2.imp_right ?_⟩
 rintro ⟨dom,pr⟩
 refine ⟨dom,?_⟩
 rw [f.zAD hb hr]
 change _≤ _+6*(f.x z-f.x p.blackKing)
 unfold code at pr ⊢
 lia
end zAa
end KBNK
namespace KBNK
open zAb zAn
namespace zAa
variable {N:ℕ} (f:zAa N)
inductive zDu:Position N→ Position N→ ℕ→ ℤ→ Prop where
 | nil {p}:zDu p p 0 0
 | cons {p q r u t a}:whiteMove p q→ blackMove q r→(∃ z,r.knight=some z)→ zDu r u t a→
   zDu p u (t+1) (zAp.zAE p q+a)
variable {p q:Position N} {g:ℕ} {l:ℤ}
theorem zMJ (e:zB7 g) (d:f.Fit l p)
  (lead:(f.zBt l (zAb.zBb g)).lead p)
  (no:¬ (f.zBt l g).lead p)
  (room:f.Room p.blackKing) (w:whiteMove p q):
  ∃ r,blackMove q r∧(zBq r∨(f.Fit l r∧(f.zBt l g).lead r)):=by
 obtain ⟨a,b,r,hb,hr,c⟩:=d
 obtain ⟨b',r',t,hb',hr',act,wt,k,nn⟩:=f.act w hb hr
 obtain ⟨c',pu,pv⟩:=f.zCh act c
 unfold zAp.lead at lead no
 rw [f.zAD hb hr] at lead no
 change (byte (zAb.zBb g) (f.code l p.blackKing b r):ℤ)≤
  6*(f.x p.blackKing-f.x p.whiteKing) at lead
 change ¬ (byte g (f.code l p.blackKing b r):ℤ)≤
  6*(f.x p.blackKing-f.x p.whiteKing) at no
 unfold code at lead no
 have zGw:byte (zAb.zBb g) (cell (f.u p.blackKing b) (f.v p.blackKing b)
   (f.dx p.blackKing r) (f.dy p.blackKing r) (f.zAv l p.blackKing))<
   byte g (f.code l p.blackKing b r):=by unfold code;lia
 have pay:=zMI a act (zG2 (zAX _ _ _ _ a) zGw)
 have lim:=(e.zCs (zAX (f.u p.blackKing b) (f.v p.blackKing b)
  (f.dx p.blackKing r) (f.dy p.blackKing r) a)).2
 have cost:((if t=6 then 6 else 0:ℕ):ℤ)=6*zAp.zBc p q:=by
  have unit:zAp.zBc p q=0∨zAp.zAE p q=0:=by
   unfold zAp.zBc zAp.zAE
   rcases w.2.2 with ⟨_,_,e⟩|⟨e,_⟩|⟨e,_⟩ <;> simp [e]
  simp only [zAp.zBc,zAp.zAE] at wt unit ⊢
  split_ifs at wt unit ⊢ <;> lia
 obtain ⟨i,j,m,v⟩:=e.zA5 a pu pv (x:=f.dx p.blackKing r') (y:=f.dy p.blackKing r')
  (by lia)
 obtain ⟨z,ex,ey⟩:=room i j (zA1 m).1
 have next:=f.land (q:=q) (l:=l) (g:=g) (m:=byte (zAK g) (f.code l p.blackKing b' r'))
  w.1 hb' hr' c' m (by rw [w.2.1];exact ex) (by rw [w.2.1];exact ey)
  (.inl (by rw [w.2.1];unfold code;lia)) (by rw [w.2.1];exact v)
 refine ⟨zAk q z,next.1,next.2.imp_right ?_⟩
 rintro ⟨dom,pr⟩
 refine ⟨dom,?_⟩
 change (f.zBt l g).G (zAk q z)≤6*(f.x z-f.x q.whiteKing)
 unfold code at pr
 lia
def Near (a b:Square N) (h:ℕ):= |f.dx a b|≤ h∧ |f.dy a b|≤ h
theorem zMK {h m:ℕ} (hn:2≤ N) (win:matesWithin m p)
  (e:∀ i≤ h,zB7 (zA4 g i))
  (d:f.Fit l p) (lead:(f.zBt l (zA4 g h)).lead p)
  (zAZ:∀ z,f.Near p.blackKing z h→ f.Room z):
  ∃ q j,j≤ m∧m-j≤ h∧matesWithin j q∧
   f.Near p.blackKing q.blackKing (m-j)∧f.Fit l q∧(f.zBt l g).lead q∧
    ∃ a,zDu p q (m-j) a:=by
 induction h generalizing m p with
 | zero=>
  rw [zA4,Function.iterate_zero_apply] at lead
  exact ⟨p,m,le_rfl,by lia,win,by simp [Near,dx,dy],d,lead,0,by rw [Nat.sub_self];exact .nil⟩
 | succ h ih=>
  have e':∀ i≤ h,zB7 (zA4 g i):=fun i b=>e i (by lia)
  by_cases no:(f.zBt l (zA4 g h)).lead p
  ·obtain ⟨q,j,a,b,hj,z⟩:=ih win e' d no (by
    intro z near
    apply zAZ
    unfold Near at*
    lia)
   exact ⟨q,j,a,by lia,hj,z⟩
  cases m with
  | zero=>simp [matesWithin] at win
  | succ m=>
   apply zCB hn win
   intro q w all _
   rw [zA4,Function.iterate_succ_apply'] at lead
   obtain ⟨r,b,z⟩:=f.zMJ (e' h le_rfl) d lead no
    (zAZ _ (by simp [Near,dx,dy];lia)) w
   obtain ⟨ns,wr⟩:=all r b
   obtain ⟨dr,lr⟩:=z.resolve_left ns
   have step:=f.lip b.2.2.1
   rw [w.2.1] at step
   unfold zAb.Unit at step
   have grow {i:ℕ} {a:Square N} (s:f.Near r.blackKing a i):
     f.Near p.blackKing a (i+1):=by
    simp only [Near,dx,dy,abs_eq_max_neg] at s ⊢
    lia
   obtain ⟨u,j,le,bd,wj,z,dj,lj,a,tr⟩:=ih wr e' dr lr (fun a s=>zAZ a (grow s))
   refine ⟨u,j,by lia,by lia,wj,?_,dj,lj,zAp.zAE p q+a,?_⟩ <;>
    rw [show m+1-j=m-j+1 by lia]
   ·exact grow z
   ·obtain ⟨_,_,z,_,hz,_⟩:=dr
    exact .cons w b ⟨z,hz⟩ tr
end zAa
end KBNK
namespace KBNK.zAb
open zAn
def zFE:=zBm &&& D.mask 2 &&& (fill n 255 ^^^ Y.mask 10)
theorem zLB:
  zAl n (zFE &&& zBO) (fill n 24)=fill n 24:=by decide+kernel
theorem zLC {u v x y:ℤ} (pu:u%2=1) (pv:v%2=1)
  (hy:y≤0) {a:ℕ}
  (e:zAl n (zFE &&& a) (fill n 24)=fill n 24):
  byte a (cell u v x y (-6))≤24:=by
 have hd:(-8:ℤ)≤ -6∧(-6:ℤ)≤8:=by decide
 have ad:=(zD5 u v x y).addr (-6) hd.1 hd.2
 have ay:=(zCd u v x (-6) hd).addr _ (zAf 5 y (by decide)).1
  (zAf 5 y (by decide)).2
 have hi:=zAX u v x y hd
 have mask:byte zFE (cell u v x y (-6))=255:=by
  rw [zFE,zAo,zAo,zGZ hd (by lia) (by lia),zBB,
   zAi hi (by decide),cell,Axis.zCj ad.1 (by decide:2< D.size),
   Axis.zCj ay.1 (by decide:10< Y.size),ad.2,ay.2,
   if_neg (show (clip 5 y+5).toNat≠10 by unfold clip;lia)]
  decide
 have z:=congrArg (fun s=>byte s (cell u v x y (-6))) e
 simp only [zAC hi,zAo,mask,Nat.and_comm 255,Axis.zA7,zAi hi
  (by decide:24<256)] at z
 exact (le_max_left _ _).trans_eq z
theorem zKN {u v x y:ℤ} (pu:u%2=1) (pv:v%2=1) (hy:y≤0):
  byte (zA4 grid 12) (cell u v x y (-6))≤24:=by
 rw [zEC]
 exact zLC pu pv hy zLB
end KBNK.zAb
namespace KBNK.zAg
open zAn
open zAb (zBv zAf)
def idx (u v x y d h:ℤ):=
 (u+6).toNat+13*(v+6).toNat+169*(x+3).toNat+1183*(y+3).toNat+8281*(d+3).toNat+49686*(h+3).toNat
def cell (u v x y d h:ℤ):=idx (clip 6 u) (clip 6 v) (clip 3 x) (clip 3 y) d h
def Fits (d h:ℤ):=-3≤ d∧d≤2∧-3≤ h∧h≤3
variable {u v x y d h:ℤ}
theorem zAX (u v x y:ℤ) (a:Fits d h):cell u v x y d h< n:=by
 unfold Fits at a
 have hu:=zAf 6 u (by decide)
 have hv:=zAf 6 v (by decide)
 have hx:=zAf 3 x (by decide)
 have hy:=zAf 3 y (by decide)
 unfold cell idx n;omega
theorem zBZ (v x y:ℤ) (a:Fits d h):
  U.zAI 6 (fun u=>idx u (clip 6 v) (clip 3 x) (clip 3 y) d h):=by
 unfold Fits at a
 refine ⟨by decide,rfl,?_,?_⟩
 ·intro u lo hi
  have hv:=zAf 6 v (by decide)
  have hx:=zAf 3 x (by decide)
  have hy:=zAf 3 y (by decide)
  simp only [U,Axis.count,Axis.zAt,idx]
  constructor
  ·lia
  ·apply zBv _ _ _ _ (((clip 6 v)+6).toNat+13*(((clip 3 x)+3).toNat+7*(((clip 3 y)+3).toNat+7*((d+3).toNat+6*(h+3).toNat)))) <;> lia
 ·intro u lo hi
  simp only [U,idx];lia
theorem zBT (u x y:ℤ) (a:Fits d h):
  V.zAI 6 (fun v=>idx (clip 6 u) v (clip 3 x) (clip 3 y) d h):=by
 unfold Fits at a
 refine ⟨by decide,rfl,?_,?_⟩
 ·intro v lo hi
  have hu:=zAf 6 u (by decide)
  have hx:=zAf 3 x (by decide)
  have hy:=zAf 3 y (by decide)
  simp only [V,Axis.count,Axis.zAt,idx]
  constructor
  ·lia
  ·apply zBv _ _ _ _ (((clip 3 x)+3).toNat+7*(((clip 3 y)+3).toNat+7*((d+3).toNat+6*(h+3).toNat))) <;> lia
 ·intro v lo hi
  simp only [V,idx];lia
theorem zCc (u v y:ℤ) (a:Fits d h):
  X.zAI 3 (fun x=>idx (clip 6 u) (clip 6 v) x (clip 3 y) d h):=by
 unfold Fits at a
 refine ⟨by decide,rfl,?_,?_⟩
 ·intro x lo hi
  have hu:=zAf 6 u (by decide)
  have hv:=zAf 6 v (by decide)
  have hy:=zAf 3 y (by decide)
  simp only [X,Axis.count,Axis.zAt,idx]
  constructor
  ·lia
  ·apply zBv _ _ _ _ (((clip 3 y)+3).toNat+7*((d+3).toNat+6*(h+3).toNat)) <;> lia
 ·intro x lo hi
  simp only [X,idx];lia
theorem zCd (u v x:ℤ) (a:Fits d h):
  Y.zAI 3 (fun y=>idx (clip 6 u) (clip 6 v) (clip 3 x) y d h):=by
 unfold Fits at a
 refine ⟨by decide,rfl,?_,?_⟩
 ·intro y lo hi
  have hu:=zAf 6 u (by decide)
  have hv:=zAf 6 v (by decide)
  have hx:=zAf 3 x (by decide)
  simp only [Y,Axis.count,Axis.zAt,idx]
  constructor
  ·lia
  ·apply zBv _ _ _ _ ((d+3).toNat+6*(h+3).toNat) <;> lia
 ·intro y lo hi
  simp only [Y,idx];lia
theorem atD (u v x y:ℤ) (a:Fits d h):
  (D.zAt (cell u v x y d h)=(d+3).toNat):=by
 unfold Fits at a
 unfold cell
 have hu:=zAf 6 u (by decide)
 have hv:=zAf 6 v (by decide)
 have hx:=zAf 3 x (by decide)
 have hy:=zAf 3 y (by decide)
 simp only [D,Axis.zAt,idx]
 apply zBv _ _ _ _ (h+3).toNat <;> lia
theorem atH (u v x y:ℤ) (a:Fits d h):
  (H.zAt (cell u v x y d h)=(h+3).toNat):=by
 unfold Fits at a
 unfold cell
 have hu:=zAf 6 u (by decide)
 have hv:=zAf 6 v (by decide)
 have hx:=zAf 3 x (by decide)
 have hy:=zAf 3 y (by decide)
 simp only [H,Axis.zAt,idx]
 apply zBv _ _ _ _ 0 <;> lia
end KBNK.zAg
namespace KBNK.zAg
open zAn
open zAb (P moves mark zAT zBi zCE zAG zCQ zAf zA1)
open scoped Classical
variable {u v x y d h j k:ℤ} {i g:ℕ}
theorem zIt {p:Prop} (hi:i< n) (e:byte g i=mark p):
  byte (inv g) i=mark (¬p):=by
 rw [inv,zBB,zAi hi (by decide),e,zCE]
theorem zIP {a:Axis} (len:a.size=13) (hi:i< a.count) (hd:i< D.count)
  (ad:a.zAt i=(clip 6 u+6).toNat) (dd:D.zAt i=(d+3).toNat)
  (b:-3≤ d) (o:(d+u)%2=1):byte (ok a) i=255:=by
 have lt:i< n:=hd
 rw [ok,zAF,zAF,zAG hi (by lia),zAG hi (by lia),zAT,
  zIt lt (by rw [zBB,zAb.zEB hd,zAb.zEB hi,zAb.zEV]),zAT]
 rw [mark,if_pos]
 rw [ad,dd]
 unfold clip;lia
theorem zJH (a:Fits d h) {j:ℤ} (r:-5≤ j∧j≤5):
  byte (U.mask (j+6).toNat) (cell u v x y d h)=mark (u=j):=by
 have s:=(zBZ v x y a).addr _ (zAf 6 u (by decide)).1 (zAf 6 u (by decide)).2
 rw [cell,zAG s.1 (by change _<13;lia),s.2]
 congr 1;apply propext;unfold clip;lia
theorem zJI (a:Fits d h) {j:ℤ} (r:-5≤ j∧j≤5):
  byte (V.mask (j+6).toNat) (cell u v x y d h)=mark (v=j):=by
 have s:=(zBT u x y a).addr _ (zAf 6 v (by decide)).1 (zAf 6 v (by decide)).2
 rw [cell,zAG s.1 (by change _<13;lia),s.2]
 congr 1;apply propext;unfold clip;lia
theorem zDw (a:Fits d h):
  X.zAt (cell u v x y d h)=(clip 3 x+3).toNat∧
  Y.zAt (cell u v x y d h)=(clip 3 y+3).toNat:=
 ⟨((zCc u v y a).addr _ (zAf 3 x (by decide)).1 (zAf 3 x (by decide)).2).2,
  ((zCd u v x a).addr _ (zAf 3 y (by decide)).1 (zAf 3 y (by decide)).2).2⟩
theorem zIK {a:Axis} (len:a.size=7) (hi:i< a.count)
  (q:a.zAt i=(clip 3 x+3).toNat) (r:-1≤ j∧j≤1):
  byte (near a j) i=mark (|x-j|≤1):=by
 rw [near,zAF,zAF,zAG hi (by lia),zAG hi (by lia),zAG hi (by lia),
  zAT,zAT,q]
 congr 1;apply propext;unfold clip;rw [abs_eq_max_neg];lia
theorem zGg (a:Fits d h) (t:zAb.Unit j k):
  byte (zEh j k) (cell u v x y d h)=mark (|x-j|≤1∧ |y-k|≤1):=by
 have z:=zAX u v x y a
 obtain ⟨l,r⟩:=zDw (u:=u) (v:=v) (x:=x) (y:=y) a
 rw [zEh,zAo,zIK rfl z l ⟨t.1,t.2.1⟩,zIK rfl z r t.2.2,zBi]
theorem zHL (a:Fits d h) (t:-2≤ j∧j≤2∧-2≤ k∧k≤2):
  byte (atB j k) (cell u v x y d h)=mark (u=j+k∧v=j-k):=by
 rw [atB,zAo,zJH a (by lia),zJI a (by lia),zBi]
theorem zKA (a:Fits d h) (b:¬ (u=x+y∧v=x-y)):
  byte zGy (cell u v x y d h)=0:=by
 let p:=cell u v x y d h
 have hi:p< n:=zAX u v x y a
 have s:X.zAt p=(clip 3 x+3).toNat∧Y.zAt p=(clip 3 y+3).toNat:=zDw a
 unfold zGy zAb.zB0
 rw [zCQ _ (fun _=>False)]
 ·simp [mark]
 rintro ⟨j,k⟩ m
 simp only [zIs,List.mem_flatMap,List.mem_map,Prod.mk.injEq] at m
 have z:-2≤ j∧j≤2∧-2≤ k∧k≤2:=by
  obtain ⟨i,hi,l,hl,rfl,rfl⟩:=m
  simp at hi hl
  obtain ⟨i,hi,rfl⟩:=hi
  obtain ⟨l,hl,rfl⟩:=hl
  lia
 change byte (X.mask (j+3).toNat &&& Y.mask (k+3).toNat &&& atB j k) p=_
 have j':(j+3).toNat<7:=by lia
 have k':(k+3).toNat<7:=by lia
 rw [zAo,zAo,zAG (a:=X) hi j',
  zAG (a:=Y) hi k',s.1,s.2,zBi,zHL a z,zBi]
 congr 1;apply propext
 refine iff_false_intro ?_
 rintro ⟨⟨e,f⟩,w⟩
 have ex:x=j:=by unfold clip at e;lia
 have ey:y=k:=by unfold clip at f;lia
 exact b (ex.symm ▸ ey.symm ▸ w)
def Free (x y j k:ℤ):Prop:=¬ (|x-j|≤1∧ |y-k|≤1)
def zE0 (u v x y:ℤ):Prop:=
 ∃ p ∈ moves,(u=p.1+p.2∧v=p.1-p.2)∧Free x y p.1 p.2
theorem zJQ (a:Fits d h) (pu:(d+u)%2=1) (pv:(d+v)%2=1)
  (s:Free x y 0 0) (b:¬ (u=x+y∧v=x-y)) (c:¬ zE0 u v x y):
  byte zC0 (cell u v x y d h)=255:=by
 have m:=zAX u v x y a
 have l:-3≤ d:=a.1
 have l1:U.zAt (cell u v x y d h)=(clip 6 u+6).toNat:=
  ((zBZ v x y a).addr _ (zAf 6 u (by decide)).1 (zAf 6 u (by decide)).2).2
 have l2:V.zAt (cell u v x y d h)=(clip 6 v+6).toNat:=
  ((zBT u x y a).addr _ (zAf 6 v (by decide)).1 (zAf 6 v (by decide)).2).2
 have z:byte (zAb.zB0 moves hit) (cell u v x y d h)=mark (zE0 u v x y):=by
  refine zCQ (f:=hit) moves (fun p=>(u=p.1+p.2∧v=p.1-p.2)∧Free x y p.1 p.2) ?_
  intro p hp
  have t:=(zA1 hp).1
  rw [hit,zAo,zHL a (by unfold zAb.Unit at t;lia),zIt m (zGg a t),zBi]
  rfl
 rw [zC0,zAo,zH2,zAo,zIP rfl m m l1 (atD _ _ _ _ a) l pu,
  zIP rfl m m l2 (atD _ _ _ _ a) l pv,inv,zBB,zAi m (by decide),zAF,
  zAF,zGg a (by unfold zAb.Unit;lia),zKA a b,z]
 unfold Free at s
 rw [mark,if_neg s,mark,if_neg c]
 decide
theorem zDv (a:Fits d h) (t:zAb.Unit j k):
  byte (zFe (j,k)) (cell u v x y d h)=
  mark ((|x-j|≤1∧ |y-k|≤1)∨u=j+k∨v=j-k):=by
 unfold zAb.Unit at t
 simp only [zFe,zAF,zGg a t,zJH a (by lia:-5≤ j+k∧j+k≤5),
  zJI a (by lia:-5≤ j-k∧j-k≤5),zAT,or_assoc]
end KBNK.zAg
namespace KBNK.zAg
open zAn
open zAb (zAT zAG mark)
open scoped Classical
theorem zBh {i m:ℕ} {c:Prop} (hi:i< n) (h:byte m i=mark c) (a b:ℕ):
  byte (mux n m a b) i=if c then byte a i else byte b i:=
 zDK hi h a b
theorem zJg {a:Axis} {z t:ℤ} {g b:ℕ}
  (size:2≤ a.size) (count:a.count=n)
  (lo:0≤ z) (up:z< a.size) (dt:-2≤ t∧t≤2)
  (hi:b+a.stride*z.toNat< n)
  (q:a.zAt (b+a.stride*z.toNat)=z.toNat)
  (lt:byte (shift a t g) (b+a.stride*z.toNat)<124):
  (0≤ z+t∧z+t< a.size)∧byte (shift a t g) (b+a.stride*z.toNat)=
   byte g (b+a.stride*(z+t).toNat):=by
 have m (j:ℕ) (hj:j< a.size):
   byte (a.mask j) (b+a.stride*z.toNat)=mark (z.toNat=j):=by
  rw [zAG (by rwa [count]) hj,q]
 have zt:t=0∨t=1∨t=-1∨t=2∨t=-2:=by lia
 rcases zt with rfl|rfl|rfl|rfl|rfl
 ·rw [add_zero];exact ⟨⟨lo,up⟩,rfl⟩
 ·have mm:=m (a.size-1) (by lia)
  simp only [shift,Int.reduceEq,↓reduceIte] at lt ⊢
  rw [zBh hi mm,fail,zAi hi (by decide)] at lt
  rw [zBh hi mm]
  split_ifs at lt ⊢
  ·lia
  refine ⟨by lia,?_⟩
  rw [zCu,show (z+1).toNat=z.toNat+1 by lia,Nat.mul_add]
  apply congrArg (byte g);lia
 ·have mm:=m 0 (by lia)
  simp only [shift,reduceCtorEq,↓reduceIte] at lt ⊢
  rw [zBh hi mm,fail,zAi hi (by decide)] at lt
  rw [zBh hi mm]
  split_ifs at lt ⊢
  ·lia
  refine ⟨by lia,?_⟩
  have eq:a.stride*z.toNat=a.stride*(z+-1).toNat+a.stride:=by
   conv_lhs=>rw [show z.toNat=(z+-1).toNat+1 by lia,Nat.mul_add]
   lia
  rw [zCS _ (show a.stride≤ b+a.stride*z.toNat by lia)]
  apply congrArg (byte g);lia
 ·have mm:=show byte (a.mask (a.size-1) ||| a.mask (a.size-2)) (b+a.stride*z.toNat)=_ from
   (zAF _ _ _).trans ((congrArg₂ (· ||| ·) (m (a.size-1) (by lia)) (m (a.size-2) (by lia))).trans (zAT _ _))
  simp only [shift,Int.reduceEq,↓reduceIte] at lt ⊢
  rw [zBh hi mm,fail,zAi hi (by decide)] at lt
  rw [zBh hi mm]
  split_ifs at lt ⊢
  ·lia
  refine ⟨by lia,?_⟩
  rw [zCu,show (z+2).toNat=z.toNat+2 by lia,Nat.mul_add]
  apply congrArg (byte g);lia
 ·have mm:=show byte (a.mask 0 ||| a.mask 1) (b+a.stride*z.toNat)=_ from
   (zAF _ _ _).trans ((congrArg₂ (· ||| ·) (m 0 (by lia)) (m 1 (by lia))).trans (zAT _ _))
  simp only [shift,Int.reduceEq,↓reduceIte] at lt ⊢
  rw [zBh hi mm,fail,zAi hi (by decide)] at lt
  rw [zBh hi mm]
  split_ifs at lt ⊢
  ·lia
  refine ⟨by lia,?_⟩
  have eq:a.stride*z.toNat=a.stride*(z+-2).toNat+2*a.stride:=by
   conv_lhs=>rw [show z.toNat=(z+-2).toNat+2 by lia,Nat.mul_add]
   lia
  rw [zCS _ (show 2*a.stride≤ b+a.stride*z.toNat by lia)]
  apply congrArg (byte g);lia
variable {u v x y d h t:ℤ} {g:ℕ}
theorem zNo (a:Fits d h) (dt:-2≤ t∧t≤2)
  (lt:byte (shift H t g) (cell u v x y d h)<124):
  Fits d (h+t)∧byte (shift H t g) (cell u v x y d h)=
   byte g (cell u v x y d (h+t)):=by
 let b:=cell u v x y d (-3)
 have eq (w:ℤ):cell u v x y d w=b+H.stride*(w+3).toNat:=by
  unfold b cell idx;simp only [H];lia
 have q:=atH u v x y a
 have hi:=zAX u v x y a
 rw [eq h] at lt q hi ⊢
 unfold Fits at a
 obtain ⟨k,z⟩:=zJg (a:=H) (by decide) rfl (by lia:0≤ h+3)
  (by change _<(7:ℤ);lia) dt hi q lt
 rw [eq,z,show h+3+t=h+t+3 by lia]
 change 0≤ _∧_<(7:ℤ) at k
 unfold Fits;exact ⟨by lia,rfl⟩
theorem zNn (a:Fits d h) (dt:-2≤ t∧t≤2)
  (lt:byte (shift D t g) (cell u v x y d h)<124):
  Fits (d+t) h∧byte (shift D t g) (cell u v x y d h)=
   byte g (cell u v x y (d+t) h):=by
 let b:=cell u v x y (-3) h
 have eq (w:ℤ):cell u v x y w h=b+D.stride*(w+3).toNat:=by
  unfold b cell idx;simp only [D];lia
 have q:=atD u v x y a
 have hi:=zAX u v x y a
 rw [eq d] at lt q hi ⊢
 unfold Fits at a
 obtain ⟨k,z⟩:=zJg (a:=D) (by decide) rfl (by lia:0≤ d+3)
  (by change _<(6:ℤ);lia) dt hi q lt
 rw [eq,z,show d+3+t=d+t+3 by lia]
 change 0≤ _∧_<(6:ℤ) at k
 unfold Fits;exact ⟨by lia,rfl⟩
theorem zLL {j k:ℤ} (a:Fits d h) (r:zAb.Unit j k)
  (lt:byte (move g (j,k)) (cell u v x y d h)<124):
  Free x y j k∧u≠j+k∧v≠j-k∧Fits (d+(j-k)) (h+k)∧
  byte g (cell (u+(-j-k)) (v+(k-j)) (x+-j) (y+-k) (d+(j-k)) (h+k))≤
   byte (move g (j,k)) (cell u v x y d h):=by
 have hi:=zAX u v x y a
 simp only [move] at lt ⊢
 rw [zBh hi (zDv a r),fail,zAi hi (by decide)] at lt
 rw [zBh hi (zDv a r)]
 split_ifs at lt ⊢
 ·lia
 rename_i safe
 refine ⟨fun h=>safe (.inl h),fun h=>safe (.inr (.inl h)),fun h=>safe (.inr (.inr h)),?_⟩
 unfold zAb.Unit at r
 obtain ⟨b,w⟩:=zNo a (by lia) lt
 rw [w] at lt ⊢
 obtain ⟨c,z⟩:=zNn b (by lia) lt
 refine ⟨c,?_⟩
 rw [z]
 refine le_trans ?_ ((zCc u v y c).zBF x _ _ (by lia))
 refine le_trans ?_ ((zCd u v (x+-j) c).zBF y _ _ (by lia))
 refine le_trans ?_ ((zBZ v (x+-j) (y+-k) c).zBF u _ _ (by lia))
 exact (zBT (u+(-j-k)) (x+-j) (y+-k) c).zBF v _ _ (by lia)
theorem zM6 (a:Fits d h) (pu:(d+u)%2=1) (pv:(d+v)%2=1)
  (s:Free x y 0 0) (b:¬ (u=x+y∧v=x-y))
  (lt:byte (zBj g) (cell u v x y d h)<124):
  zE0 u v x y∨∃ j k,(j,k) ∈ zAb.moves∧
  Free x y j k∧u≠j+k∧v≠j-k∧Fits (d+(j-k)) (h+k)∧
  byte g (cell (u+(-j-k)) (v+(k-j)) (x+-j) (y+-k) (d+(j-k)) (h+k))≤
   byte (zBj g) (cell u v x y d h):=by
 by_cases c:zE0 u v x y
 ·exact .inl c
 right
 generalize w:byte (zBj g) (cell u v x y d h)=e at lt ⊢
 rw [zBj,zAo,zJQ a pu pv s b c,Nat.and_comm,Axis.zA7] at w
 obtain ⟨⟨j,k⟩,m,pay⟩:=zK2 (zAX _ _ _ _ a) lt zAb.moves w.le
 obtain ⟨p,q,r,z,t⟩:=zLL a (zAb.zA1 m).1 (pay.trans_lt lt)
 exact ⟨j,k,m,p,q,r,z,t.trans pay⟩
end KBNK.zAg
namespace KBNK.zAg
open zAn
open zAb (moves zA1)
variable {N:ℕ} (f:zAa N) {p q:Position N} {o b k z:Square N} {i j:ℤ}
theorem zGT (w:kingStep o z):(f.dx o z,f.dy o z) ∈ moves:=by
 have l:=f.lip w
 have ne:f.dx o z≠0∨f.dy o z≠0:=by
  by_contra! a
  exact w.1 (f.inj (by unfold zAa.dx at a;lia) (by unfold zAa.dy at a;lia))
 unfold zAb.Unit at l
 simp only [moves,List.mem_cons,Prod.ext_iff,List.not_mem_nil,or_false]
 unfold zAa.dx zAa.dy at*
 lia
theorem leap (o:Square N) (w:knightStep k z):
  |f.u o k-f.u o z|≤3:=by
 have m:=f.metric k z
 unfold knightStep at w
 have t: |f.x k-f.x z|+ |f.y k-f.y z|=3:=by lia
 clear m w
 unfold zAa.u zAa.dx zAa.dy
 simp only [abs_eq_max_neg] at t ⊢
 lia
theorem zEo (a:f.u o b=i+j) (v:f.v o b=i-j)
  (x:f.x z=f.x o+i) (y:f.y z=f.y o+j):b=z:=by
 simp only [zAa.u,zAa.v,zAa.dx,zAa.dy] at a v
 exact f.inj (by lia) (by lia)
theorem zEz (hq:q.legal) (hb:q.bishop=some b) (hk:q.knight=some k)
  (far:6≤ |f.u q.blackKing k|)
  (m:(i,j) ∈ moves) (x:f.x z=f.x q.blackKing+i) (y:f.y z=f.y q.blackKing+j)
  (u:Free (f.dx q.blackKing q.whiteKing) (f.dy q.blackKing q.whiteKing) i j)
  (v:f.u q.blackKing b=i+j↔f.v q.blackKing b=i-j):
  blackMove q (zAk q z):=by
 apply zA5 hq (f.step m x y)
 ·have metric:=f.metric q.whiteKing z
  simp only [Free,zAa.dx,zAa.dy,abs_eq_max_neg] at u
  simp only [abs_eq_max_neg] at metric
  unfold zBp
  lia
 rintro (⟨a,ha,att⟩|⟨a,ha,att⟩)
 ·have e:=zBU ha
  rw [hb,Option.some.injEq] at e
  subst a
  have diag:=f.diag (a:=b) (b:=z) att.2.1
  apply att.1
  apply zEo f _ _ x y <;> unfold zAa.u zAa.v zAa.dx zAa.dy at* <;> lia
 ·have e:=zBU ha
  rw [hk,Option.some.injEq] at e
  subst a
  have t:=leap f q.blackKing (k:=k) (z:=z) att
  have r:zAb.Unit i j:=(zA1 m).1
  unfold zAb.Unit at r
  simp only [zAa.u,zAa.dx,zAa.dy,abs_eq_max_neg] at t far
  lia
structure Node (N:ℕ) where
 pos:Position N
 bishop:Square N
 knight:Square N
 hb:pos.bishop=some bishop
 hk:pos.knight=some knight
 d:ℤ
 h:ℤ
 fits:Fits d h
 legal:pos.legal
namespace Node
variable (s:Node N)
def x:=f.dx s.pos.blackKing s.pos.whiteKing
def y:=f.dy s.pos.blackKing s.pos.whiteKing
def u:=f.u s.pos.blackKing s.bishop
def v:=f.v s.pos.blackKing s.bishop
def w:=f.u s.pos.blackKing s.knight
def zAy:=cell (s.u f) (s.v f) (s.x f) (s.y f) s.d s.h
def zAx:=(s.d+s.u f)%2=1∧(s.d+s.v f)%2=1
theorem zEw:s.zAy f< n:=zAX _ _ _ _ s.fits
end Node
variable {s:Node N} {g zAs:ℕ}
theorem zBw (hf:zAs≤20) (col:s.zAx f) (far:9≤ |s.w f|)
  (w:whiteMove s.pos q):
  ∃ b k,q.bishop=some b∧q.knight=some k∧6≤ |f.u q.blackKing k|∧
   (s.d+f.u q.blackKing b)%2=1∧(s.d+f.v q.blackKing b)%2=1∧
   (byte (zBj g) (cell (f.u q.blackKing b) (f.v q.blackKing b)
    (f.dx q.blackKing q.whiteKing) (f.dy q.blackKing q.whiteKing) s.d s.h):ℤ)+
    zAs*zAp.zAE s.pos q≤ byte (zCm zAs (zBj g)) (s.zAy f):=by
 obtain ⟨kn,bu,bv,kg⟩:=zGv (g:=g) (s.zEw f) hf
 obtain ⟨c,d⟩:=col
 unfold zAp.zAE
 rw [w.2.1]
 rcases w.2.2 with ⟨m,hb,hk⟩|⟨e,hk,a,b,ha,hb,m⟩|⟨e,hb,a,k,ha,hk,m⟩
 ·refine ⟨s.bishop,s.knight,hb.trans s.hb,hk.trans s.hk,le_trans (by decide:(6:ℤ)≤9) far,c,d,?_⟩
  rw [if_pos hk,mul_zero,add_zero]
  apply Int.ofNat_le.mpr
  have m':=zGT f m
  have z:=(zA1 m').1
  unfold zAb.Unit at z
  have a:=s.fits
  let i:=f.dx s.pos.whiteKing q.whiteKing
  let j:=f.dy s.pos.whiteKing q.whiteKing
  rw [show f.dx s.pos.blackKing q.whiteKing=s.x f+i by unfold Node.x i zAa.dx;lia,
   show f.dy s.pos.blackKing q.whiteKing=s.y f+j by unfold Node.y j zAa.dy;lia]
  apply le_trans _ (kg _ m')
  refine le_trans ?_ ((zCc (s.u f) (s.v f) (s.y f) a).zBF (s.x f) i _
   (by unfold i;lia))
  exact (zCd (s.u f) (s.v f) (s.x f+i) a).zBF (s.y f) j _ (by unfold j;lia)
 ·rw [s.hb,Option.some.injEq] at ha
  subst a
  refine ⟨b,s.knight,hb,hk.trans s.hk,le_trans (by decide:(6:ℤ)≤9) far,?_⟩
  have eq:f.u s.pos.blackKing b=s.u f∨f.v s.pos.blackKing b=s.v f:=by
   have t:=f.diag m.2.1
   unfold Node.u Node.v zAa.u zAa.v zAa.dx zAa.dy
   lia
  rw [if_pos hk,mul_zero,add_zero,e]
  have col':(s.d+f.u s.pos.blackKing b)%2=1∧(s.d+f.v s.pos.blackKing b)%2=1:=by
   simp only [Node.u,Node.v,zAa.u,zAa.v,zAa.dx,zAa.dy] at c d eq ⊢
   lia
  refine ⟨col'.1,col'.2,Int.ofNat_le.mpr ?_⟩
  rcases eq with z|z
  ·rw [z]
   exact ((zBT (s.u f) (s.x f) (s.y f) s.fits).zDl (s.v f) _ (zBj g)).trans bv
  ·rw [z]
   exact ((zBZ (s.v f) (s.x f) (s.y f) s.fits).zDl (s.u f) _ (zBj g)).trans bu
 ·rw [s.hk,Option.some.injEq] at ha
  subst a
  have t:=leap f s.pos.blackKing m
  unfold Node.w at far
  refine ⟨s.bishop,k,hb.trans s.hb,hk,by rw [abs_eq_max_neg] at t far ⊢;lia,c,d,?_⟩
  rw [e]
  change (byte (zBj g) (s.zAy f):ℤ)+_≤ _
  split <;> lia
end KBNK.zAg
namespace KBNK.zAa
open zAg (Node)
variable {N:ℕ} (f:zAa N) {s t:Node N} {c:ℤ} {m:ℕ}
def Hue (s:Node N) (c:ℤ):=0≤ c∧c≤1∧(s.v f+c)%2=1
def zCA (s:Node N) (c:ℤ):=
 7≤ |s.w f-(2-c)|∨7≤ |f.v s.pos.blackKing s.knight-c|
inductive zBI:Node N→ Node N→ ℤ→ Prop where
 | step (s t:Node N) (c:ℤ) (q:Position N) (z:Square N):
  f.Hue s c→ s.x f≤ -2→ whiteMove s.pos q→ t.pos=zAk q z→
  ¬zBq t.pos→ t.pos.legal→
  f.x z=f.x s.pos.blackKing+1→ f.y z=f.y s.pos.blackKing+(1-c)→
  zBI s t c
 | more {s t r c}:zBI s t c→ zBI t r 0→ zBI s r c
structure Gain (s t:Node N) (r:ℕ) (a c:ℤ):Prop where
 east:f.dx s.pos.blackKing t.pos.blackKing=r
 north:f.dy s.pos.blackKing t.pos.blackKing=r-c
 low:0≤ a
 high:a≤ r
 king:t.x f+a≤ s.x f
 sum: |f.u s.knight t.knight|≤3*a
 diff: |f.v s.knight t.knight|≤3*a
 track:f.zBI s t c
theorem zFz {p q:Position N} {k r:Square N}
  (w:whiteMove p q) (hk:p.knight=some k) (hr:q.knight=some r):
  0≤ zAp.zAE p q∧zAp.zAE p q≤1∧
  zAp.zBc p q+zAp.zAE p q≤1∧
  |f.u k r|≤3*zAp.zAE p q∧ |f.v k r|≤3*zAp.zAE p q:=by
 unfold zAp.zBc zAp.zAE
 by_cases e:q.knight=p.knight
 ·rw [e,hk,Option.some.injEq] at hr
  subst r
  simp only [if_pos e,u,v,dx,dy,sub_self,add_zero,abs_zero]
  split <;> lia
 rw [if_neg e]
 rcases w.2.2 with ⟨_,_,h⟩|⟨_,h,_⟩|⟨h,_,b,z,hb,hz,mv⟩
 ·exact (e h).elim
 ·exact (e h).elim
 rw [hk,Option.some.injEq] at hb
 rw [hr,Option.some.injEq] at hz
 subst b z
 rw [if_pos h]
 have u1:=f.metric r k
 unfold knightStep distance at mv
 unfold distance at u1
 have t: |f.x r-f.x k|+ |f.y r-f.y k|=3:=by lia
 clear u1 mv
 simp only [u,v,dx,dy,abs_eq_max_neg] at t ⊢
 lia
theorem zHu (hn:2≤ N) (win:matesWithin (m+1) s.pos)
  (col:f.Hue s c) (lead:s.x f≤ -2)
  (rm:f.Room s.pos.blackKing) (far:f.zCA s c):
  ∃ t:Node N,∃ a,matesWithin m t.pos∧f.Hue t 0∧f.Gain s t 1 a c:=by
 apply zCB hn win
 intro q w all _
 obtain ⟨b,k,_,hb,hk,act,_,wk,_⟩:=f.act w s.hb s.hk
 obtain ⟨lo,hi,kk,sm,df⟩:=f.zFz w s.hk hk
 obtain ⟨lc,hc,par⟩:=col
 have move:((1:ℤ),1-c) ∈ zAb.moves:=by
  interval_cases c <;> decide
 obtain ⟨z,ex,ey⟩:=rm 1 (1-c) (by unfold zAb.Unit;omega)
 have zBx:(f.v z b)%2=1:=by
  unfold Node.v v dx dy at par
  have hb':=(f.zCh (l:=f.x s.pos.blackKing-f.y s.pos.blackKing-c)
   act (by omega)).1
  unfold v dx dy
  omega
 have col':(f.u z b)%2=1:=by simp only [u,v,dx,dy] at zBx ⊢;omega
 have legal:=f.zFW w.1 hb hk move (by rw [w.2.1];exact ex)
  (by rw [w.2.1];exact ey) (f.far (by unfold Node.x dx at lead;omega))
  (by
   rintro ⟨p,hp,px,py⟩
   have j: |p.1+p.2|≤3∧ |p.1-p.2|≤3:=by
    simp only [zAb.zA2,List.mem_cons,List.not_mem_nil,or_false,Prod.ext_iff] at hp
    rw [abs_eq_max_neg,abs_eq_max_neg];omega
   rw [w.2.1] at px py
   simp only [zCA,Node.w,u,v,dx,dy,abs_eq_max_neg] at far sm df px py j
   omega)
  (by rw [w.2.1];simp only [u,v,dx,dy] at zBx col' ⊢;omega)
 obtain ⟨ns,wz⟩:=all _ legal
 have bn:b≠z:=by rintro rfl;simp [v,dx,dy] at zBx
 have kn:k≠z:=by
  rintro rfl
  exact ns (.inr (by simp [zAk,hk]))
 let t:Node N:=⟨zAk q z,b,k,by simp [zAk,hb,bn],by simp [zAk,hk,kn],
  0,0,(by unfold zAg.Fits;decide),legal.1⟩
 refine ⟨t,zAp.zAE s.pos q,wz,⟨le_rfl,by decide,by simpa [Node.v,t,zAk] using zBx⟩,
  ?_,?_,lo,by simpa using hi,?_,sm,df,.step s t c q z ⟨lc,hc,par⟩ lead w rfl ns legal.1 ex ey⟩
 ·change f.x z-_=_;omega
 ·change f.y z-_=_;omega
 ·change f.x q.whiteKing-f.x z+_≤ f.x s.pos.whiteKing-f.x s.pos.blackKing
  omega
variable {a d:ℤ} {r:ℕ} {u':Node N}
theorem Gain.zN8 (h:f.Gain s t r a c) (k:f.Gain t u' 1 d 0):
  f.Gain s u' (r+1) (a+d) c:=by
 obtain ⟨i,j,p,q,z,e,g,tr⟩:=h
 obtain ⟨i',j',p',q',z',e',g',tr'⟩:=k
 simp only [v,u,dx,dy,abs_eq_max_neg] at e g e' g' i j i' j'
 refine ⟨?_,?_,?_,?_,?_,?_,?_,.more tr tr'⟩
 all_goals try simp only [v,u,dx,dy,abs_eq_max_neg]
 all_goals lia
def Last (stop:Node N→ ℕ→ ℤ→ Prop) (s:Node N) (c:ℤ) (t:Node N) (r:ℕ) (a:ℤ):=
 r=1∨∃ z b,f.Gain s z (r-1) b c∧¬ stop z (r-1) b∧b≤ a∧a≤ b+1∧z.w f-5≤ t.w f
theorem zC9 (hn:2≤ N) (win:matesWithin m s.pos) (stop:Node N→ ℕ→ ℤ→ Prop)
  (col:f.Hue s c) (lead:s.x f≤ -2)
  (first:f.Room s.pos.blackKing∧f.zCA s c)
  (next:∀ t r a,1≤ r→ f.Gain s t r a c→ f.Hue t 0→
   ¬ stop t r a→ f.Room t.pos.blackKing∧f.zCA t 0):
  ∃ (t:Node N) (j:ℕ) (a:ℤ),j< m∧matesWithin j t.pos∧
   f.Hue t 0∧f.Gain s t (m-j) a c∧stop t (m-j) a∧f.Last stop s c t (m-j) a:=by
 suffices ∀ i,∀ t:Node N,∀ a,i< m→ matesWithin i t.pos→ f.Hue t 0→
   f.Gain s t (m-i) a c→ f.Last stop s c t (m-i) a→ ∃ (t:Node N) (j:ℕ) (a:ℤ),j< m∧matesWithin j t.pos∧
    f.Hue t 0∧f.Gain s t (m-j) a c∧stop t (m-j) a∧f.Last stop s c t (m-j) a by
  cases m with
  | zero=>simp [matesWithin] at win
  | succ m=>
   obtain ⟨t,a,w,h,g⟩:=f.zHu hn win col lead first.1 first.2
   exact this m t a (by lia) w h (by simpa using g) (.inl (by lia))
 intro i
 induction i with
 | zero=>intro t a _ h;simp [matesWithin] at h
 | succ i ih=>
  intro t a l w h g last
  by_cases b:stop t (m-(i+1)) a
  ·exact ⟨t,_,a,l,w,h,g,b,last⟩
  obtain ⟨rm,far⟩:=next t _ a (by lia) g h b
  obtain ⟨z,d,v,e,k⟩:=f.zHu hn w h (by have:=g.king;have:=g.low;lia) rm far
  refine ih z (a+d) (by lia) v e (by rw [show m-i=m-(i+1)+1 by lia];exact g.zN8 f k) ?_
  right
  rw [show m-i-1=m-(i+1) by lia]
  have:=k.high
  have y:=k.sum
  have i1:=k.east
  have i2:=k.north
  refine ⟨t,a,g,b,by have:=k.low;lia,by lia,?_⟩
  simp only [Node.w,u,dx,dy,abs_eq_max_neg] at y i1 i2 ⊢
  lia
theorem Gain.zAW (h:f.Gain s t r a c):
  |t.w f-s.w f+2*r-c|≤3*a∧
  |f.v t.pos.blackKing t.knight-f.v s.pos.blackKing s.knight+c|≤3*a:=by
 obtain ⟨i,j,_,_,_,e,g,_⟩:=h
 simp only [Node.w,v,u,dx,dy,abs_eq_max_neg] at e g i j ⊢
 lia
def zDr (s:Node N) (c:ℤ) (L:ℕ):=
 ∀ z,∀ r:ℕ,0< r→ r< L→ f.dx s.pos.blackKing z=r→
  f.dy s.pos.blackKing z=r-c→ f.Room z
theorem zFJ (hn:2≤ N) (win:matesWithin m s.pos) (col:f.Hue s c)
  (lead:s.x f≤ -2) {L:ℕ} (length:0< L)
  (room:f.Room s.pos.blackKing) (path:f.zDr s c L)
  {g:ℤ} (cut:1≤ g)
  (far:4+3*g+c≤ |f.v s.pos.blackKing s.knight|∨s.w f≤ -4-g-c):
  ∃ (t:Node N) (j:ℕ) (a:ℤ),j< m∧matesWithin j t.pos∧
   f.Hue t 0∧f.Gain s t (m-j) a c∧(L≤ m-j∨g≤ a)∧m-j≤ L∧a≤ g:=by
 have core:∀ t r a,1≤ r→ f.Gain s t r a c→ a< g→ f.zCA t 0:=by
  intro t r a _ h hg
  have b:=h.zAW f
  have z:=h.high
  have u:=col.1
  simp only [abs_eq_max_neg,zCA] at far b ⊢
  lia
 have first:f.zCA s c:=by
  have:=col.1
  simp only [abs_eq_max_neg,zCA] at far ⊢
  lia
 let stop:Node N→ ℕ→ ℤ→ Prop:=fun _ r a=>L≤ r∨g≤ a
 obtain ⟨t,j,a,l,w,h,k,b,last⟩:=f.zC9 hn win stop col lead ⟨room,first⟩ (by
  intro t r a pos k _ st
  exact ⟨path _ r pos (by unfold stop at st;lia) k.east k.north,
   core t r a pos k (by unfold stop at st;lia)⟩)
 refine ⟨t,j,a,l,w,h,k,b,?_⟩
 rcases last with z|⟨u,d,_,v,_,le,_⟩
 ·have:=k.high;lia
 ·unfold stop at v;lia
theorem meet (hn:2≤ N) (win:matesWithin m s.pos) (col:f.Hue s c)
  (lead:s.x f≤ -2) {L:ℕ} (length:0< L)
  (room:f.Room s.pos.blackKing) (path:f.zDr s c L)
  (far:8< s.w f):
  ∃ (t:Node N) (j:ℕ) (a:ℤ),j< m∧matesWithin j t.pos∧
   f.Hue t 0∧f.Gain s t (m-j) a c∧m-j≤ L∧
   4≤ t.w f∧(m-j=L∨t.w f≤8):=by
 let stop:Node N→ ℕ→ ℤ→ Prop:=fun t r _=>L≤ r∨t.w f≤8
 have first:f.zCA s c:=by
  left
  have:=col.1
  rw [abs_eq_max_neg];lia
 obtain ⟨t,j,a,l,w,h,k,b,last⟩:=f.zC9 hn win stop col lead ⟨room,first⟩ (by
  intro t r a pos k _ st
  unfold stop at st
  exact ⟨path _ r pos (by lia) k.east k.north,.inl (by rw [abs_eq_max_neg];lia)⟩)
 unfold stop at b
 refine ⟨t,j,a,l,w,h,k,?_⟩
 rcases last with z|⟨u,d,g,v,_,le,prev⟩
 ·have hi:=k.high
  have e:=(k.zAW f).1
  have:=col.1
  rw [abs_eq_max_neg] at e
  lia
 ·unfold stop at v
  lia
end KBNK.zAa
namespace KBNK
open zAb zAn
namespace zAa
variable {N:ℕ} (f:zAa N) {p q:Position N} {b r:Square N} {g:ℕ}
theorem zOu (e:zBD g) (hb:p.bishop=some b) (hr:p.knight=some r)
  (zAR:f.x p.whiteKing+14≤ f.x p.blackKing∨
   (f.x p.whiteKing+2≤ f.x p.blackKing∧f.x r+5≤ f.x p.blackKing)):
  ∃ l,f.Fit l p∧(f.zBt l g).lead p:=by
 let l:=f.x p.blackKing-f.y p.blackKing+8 -
  (f.x b-f.y b-(f.x p.blackKing-f.y p.blackKing)+1)%2
 have a:f.zAv l p.blackKing=-8∨f.zAv l p.blackKing=-7:=by
  unfold zAv l;lia
 have h:-8≤ f.zAv l p.blackKing∧f.zAv l p.blackKing≤8:=by lia
 refine ⟨l,⟨h,b,r,hb,hr,by unfold l;lia⟩,?_⟩
 unfold zAp.lead
 rw [f.zAD hb hr]
 change (byte g (f.code l p.blackKing b r):ℤ)≤6*(f.x p.blackKing-f.x p.whiteKing)
 unfold code
 rcases zAR with hi|⟨lo,lag⟩
 ·have:=(e.zCs (zAX (f.u p.blackKing b) (f.v p.blackKing b)
   (f.dx p.blackKing r) (f.dy p.blackKing r) h)).2
  lia
 ·rw [e.zFX _ _ _ (by unfold dx;lia) a]
  lia
def zHy (o:Square N) (goal:ℤ):=
 ∀ z,f.x o-12≤ f.x z→ f.x z< goal→
  |f.dx o z-f.dy o z|≤16→ f.Room z
def zGb (goal:ℤ) (p:Position N):=goal≤ f.x p.blackKing∨¬ f.Room p.blackKing
theorem zLS {l goal:ℤ} {t:ℕ} {k a:ℤ}
  (path:(f.zBt l g).Path (f.zGb goal) p q t k a)
  (start:f.x p.blackKing≤ goal):f.x q.blackKing≤ goal:=by
 induction path with
 | done=>exact start
 | @more p q r _ _ _ _ _ _ nf w b _ _ ih=>
  apply ih
  have lt:=not_le.mp (fun h=>nf (Or.inl h))
  have t:=f.lip b.2.2.1
  rw [w.2.1] at t
  unfold zAb.Unit at t
  lia
theorem zAW (e:zBD g) {l:ℤ} (d:f.Fit l p):
  12≤(f.zBt l g).G p∧(f.zBt l g).G p≤84∧
  12+6*f.zAv l p.blackKing≤(f.zBt l g).G p:=by
 obtain ⟨a,b,r,hb,hr,_⟩:=d
 rw [f.zAD hb hr]
 have t:=e.zCs (zAX (f.u p.blackKing b) (f.v p.blackKing b)
  (f.dx p.blackKing r) (f.dy p.blackKing r) a)
 exact ⟨by exact_mod_cast t.1,by exact_mod_cast t.2,e.floor a _ _ _ _⟩
theorem zCV (e:zBD g) {l goal:ℤ} {m:ℕ} (hn:2≤ N) (win:matesWithin m p)
  (d:f.Fit l p) (lead:(f.zBt l g).lead p)
  (start:f.x p.blackKing≤ goal) (room:f.zHy p.blackKing goal):
  ∃ q j k a,j≤ m∧matesWithin j q∧
   (f.zBt l g).Path (f.zGb goal) p q (m-j) k a∧
   f.x q.blackKing=goal∧ |f.dx p.blackKing q.blackKing-f.dy p.blackKing q.blackKing|≤16∧
   6*k+a≤6*(goal-f.x p.blackKing+12)∧
   2+max 0 (f.zAv l q.blackKing)≤ goal-f.x q.whiteKing:=by
 have v:(f.zBt l g).zAV (f.zGb goal):=
  f.zBr e (fun _ _ _ nf=>of_not_not fun h=>nf (Or.inr h))
 obtain ⟨q,j,k,a,hj,w,path⟩:=zAp.zKJ hn v win d lead
 have up:=f.zLS path start
 obtain ⟨_,dq,lq,fin,kn,an,_,_,pay⟩:=zAp.zFK path
 have p1:=f.zAW e d
 have p2:=f.zAW e dq
 have drift: |f.dx p.blackKing q.blackKing-f.dy p.blackKing q.blackKing|≤16:=by
  have u:=d.1
  have z:-8≤ f.zAv l q.blackKing∧f.zAv l q.blackKing≤8:=dq.1
  unfold dx dy
  unfold zAv at u z
  rw [abs_eq_max_neg];lia
 change _≤ _+6*(f.x q.blackKing-f.x p.blackKing) at pay
 change _≤6*(f.x q.blackKing-f.x q.whiteKing) at lq
 have hit:f.x q.blackKing=goal:=by
  by_contra ne
  have rm:=room q.blackKing (by lia) (by lia) drift
  exact fin.elim (by lia) (fun bad=>bad rm)
 exact ⟨q,j,k,a,hj,w,path,hit,drift,by lia⟩
end zAa
end KBNK
namespace KBNK.zAa
open zAg (Node)
open zAb
variable {N:ℕ} (f:zAa N) {g:ℕ} {l:ℤ}
variable {p q:Position N}
theorem zJF {t k a} {l g} {finish:Position N→ Prop}
  (h:(f.zBt l g).Path finish p q t k a):zDu p q t a:=by
 induction h with
 | done=>exact .nil
 | more _ _ _ w b _ rest ih=>
  obtain ⟨_,_,r,_,hr,_⟩:=(zAp.zFK rest).1
  exact .cons w b ⟨r,hr⟩ ih
theorem zJE {t a} (h:zDu p q t a) (l:p.legal):q.legal:=by
 induction h with
 | nil=>exact l
 | cons _ b _ _ ih=>exact ih b.1
theorem zJD {t a} (h:zDu p q t a) {k z}
  (hk:p.knight=some k) (hz:q.knight=some z):
  |f.u k z|≤3*a∧ |f.v k z|≤3*a∧a≤ t∧f.dx p.blackKing q.blackKing≤ t∧
   f.dx p.whiteKing q.whiteKing≤ t:=by
 induction h generalizing k with
 | nil=>
  rw [hz,Option.some.injEq] at hk
  subst k
  simp [u,v,dx,dy]
 | @cons p q r u' t a w b yr _ ih=>
  obtain ⟨y,hr⟩:=yr
  have hq:=zBU (show (zAk q r.blackKing).knight=some y from by
   rw [← hr,b.2.2.2.2.1];rfl)
  have kk:=f.zFz w hk hq
  obtain ⟨i,j,c,d,e⟩:=ih hr hz
  have st:=f.lip b.2.2.1
  rw [w.2.1] at st
  have wk:f.x q.whiteKing≤ f.x p.whiteKing+1:=by
   rcases w.2.2 with ⟨m,_⟩|⟨e,_⟩|⟨e,_⟩
   ·have:=f.lip m;unfold zAb.Unit at this;lia
   ·rw [e];lia
   ·rw [e];lia
  simp only [u,v,dx,dy,zAb.Unit,abs_eq_max_neg,b.2.1] at i j d e kk st ⊢
  lia
variable {s t:Node N} {m:ℕ} {e L:ℤ}
def Gate (s:Node N) (e:ℤ):=
 let l:=f.x s.pos.blackKing-f.y s.pos.blackKing-e
 f.Fit l s.pos∧(f.zBt l (zA4 grid 12)).lead s.pos
def Lane (s:Node N) (L:ℤ):=
 ∀ z,-24≤ f.dx s.pos.blackKing z→ f.dx s.pos.blackKing z< L→
  |f.v s.pos.blackKing z|≤40→ f.Room z
structure zDN (s t:Node N) (e L:ℤ):Prop where
 east:f.dx s.pos.blackKing t.pos.blackKing=L
 range:-8≤ e∧e≤8
 shift:-8≤ e+f.v s.pos.blackKing t.pos.blackKing∧e+f.v s.pos.blackKing t.pos.blackKing≤8
 hue:(t.v f+(e+f.v s.pos.blackKing t.pos.blackKing))%2=1
 king:t.x f≤ -2∧t.x f+(e+f.v s.pos.blackKing t.pos.blackKing)≤ -2
 slip:t.x f≤ s.x f+36
 sum: |f.u s.knight t.knight|≤700-18*t.x f
 diff: |f.v s.knight t.knight|≤700-18*t.x f
theorem zEK (hn:2≤ N) (win:matesWithin m s.pos) (gate:f.Gate s e)
  (len:13≤ L) (lane:f.Lane s L):
  ∃ t:Node N,∃ j≤ m,L≤ m-j∧matesWithin j t.pos∧f.zDN s t e L:=by
 let l:=f.x s.pos.blackKing-f.y s.pos.blackKing-e
 have near:∀ z,f.Near s.pos.blackKing z 12→ f.Room z:=by
  intro z h
  simp only [Near,abs_eq_max_neg] at h
  apply lane <;> first | lia | (unfold v;rw [abs_eq_max_neg];lia)
 obtain ⟨p,i,hi,d,wi,hp,dp,lp,a,tr⟩:=f.zMK (l:=l) hn win
  zKh gate.1 gate.2 near
 simp only [Near,abs_eq_max_neg,dx,dy] at hp
 let goal:=f.x s.pos.blackKing+L
 have cor:f.zHy p.blackKing goal:=by
  intro z lo h lt
  unfold goal at h
  simp only [dx,dy,abs_eq_max_neg] at lt
  apply lane <;> simp only [v,dx,dy,abs_eq_max_neg] <;> lia
 obtain ⟨q,j,k,b,hj,wj,path,endx,_,pay,kq⟩:=
  f.zCV zEt hn wi dp lp (by unfold goal;lia) cor
 obtain ⟨_,dq,_,_,_,_,_,km,_⟩:=zAp.zFK path
 obtain ⟨bd,B,K,hb,hk,col⟩:=dq
 have low:=(f.zAW zEt dp).1
 obtain ⟨_,_,r,_,hr,_⟩:=dp
 let t:Node N:=⟨q,B,K,hb,hk,0,0,(by unfold zAg.Fits;decide),zJE (f.zJF path) (zJE tr s.legal)⟩
 have l0:-8≤ e∧e≤8:=by
  have a0:-8≤ f.zAv l s.pos.blackKing∧f.zAv l s.pos.blackKing≤8:=gate.1.1
  unfold zAv l at a0;lia
 obtain ⟨u1,v1,c1,x1,y1⟩:=f.zJD tr s.hk hr
 obtain ⟨u2,v2,_,x2,_⟩:=f.zJD (f.zJF path) hr hk
 change f.x q.whiteKing≤ f.x p.whiteKing+k at km
 change -8≤ f.zAv l q.blackKing∧f.zAv l q.blackKing≤8 at bd
 unfold zAv l goal at*
 unfold dx at x1 x2 y1
 have init:f.x p.whiteKing+2≤ f.x p.blackKing:=by
  change _≤6*(f.x p.blackKing-f.x p.whiteKing) at lp
  lia
 have bnd:3*a+3*b≤700-18*t.x f:=by
  change 3*a+3*b≤700-18*(f.x q.whiteKing-f.x q.blackKing)
  lia
 refine ⟨t,j,by lia,by lia,wj,?_⟩
 constructor
 ·exact show f.x q.blackKing-f.x s.pos.blackKing=L by lia
 ·exact l0
 ·simp only [t,v,dx,dy];lia
 ·simp only [Node.v,t,v,dx,dy];lia
 ·simp only [Node.x,t,v,dx,dy];lia
 ·simp only [Node.x,t,dx];lia
 ·change |f.u s.knight K|≤ _
  simp only [u,dx,dy,abs_eq_max_neg] at u1 u2 ⊢
  lia
 ·change |f.v s.knight K|≤ _
  simp only [v,dx,dy,abs_eq_max_neg] at v1 v2 ⊢
  lia
end KBNK.zAa
namespace KBNK.zAa
open zAg (Node)
open zAb zAn
variable {N:ℕ} (f:zAa N) {s:Node N} {e:ℤ}
theorem zEv (b:-8≤ e∧e≤8) (c:(s.v f+e)%2=1)
  (h:(byte zBO (cell (s.u f) (s.v f) (f.dx s.pos.blackKing s.knight)
   (f.dy s.pos.blackKing s.knight) e):ℤ)≤ -6*s.x f):
  f.Gate s e:=by
 let l:=f.x s.pos.blackKing-f.y s.pos.blackKing-e
 have a:f.zAv l s.pos.blackKing=e:=by unfold zAv l;lia
 change f.Fit l s.pos∧_
 refine ⟨⟨by rw [a];exact b,s.bishop,s.knight,s.hb,s.hk,?_⟩,?_⟩
 ·unfold Node.v v dx dy at c
  unfold l
  lia
 ·unfold zAp.lead
  rw [f.zAD s.hb s.hk,zEC,code,a]
  change _≤6*(f.x s.pos.blackKing-f.x s.pos.whiteKing)
  unfold Node.u Node.v Node.x dx at h
  simpa only [dx,show 6*(f.x s.pos.blackKing-f.x s.pos.whiteKing)=
   -6*(f.x s.pos.whiteKing-f.x s.pos.blackKing) by lia] using h
theorem zGL (c:f.Hue s 0) (lead:s.x f≤ -7):f.Gate s 0:=by
 apply f.zEv (by decide) c.2.2
 have t:=zA6 (s.u f) (s.v f) (f.dx s.pos.blackKing s.knight) (f.dy s.pos.blackKing s.knight)
 have le:∀ i,byte (zA4 grid i) (cell (s.u f) (s.v f) (f.dx s.pos.blackKing s.knight)
   (f.dy s.pos.blackKing s.knight) 0)≤42:=by
  intro i
  induction i with
  | zero=>simpa only [zA4,Function.iterate_zero_apply] using t
  | succ i ih=>
   rw [zA4,Function.iterate_succ_apply',zAb.zBb,
    zBL (zAX _ _ _ _ (by decide:(-8:ℤ)≤0∧(0:ℤ)≤8))]
   exact (min_le_left _ _).trans ih
 have v:=le 12
 rw [zEC] at v
 lia
theorem zIm (c:f.Hue s 0) (lead:s.x f≤ -4) (side:f.dy s.pos.blackKing s.knight≤0):
  f.Gate s (-6):=by
 have v1:=c.2.2
 have v0:(s.v f)%2=1:=by lia
 have u0:(s.u f)%2=1:=by
  simp only [Node.u,Node.v,u,v,dx,dy] at v0 ⊢
  lia
 apply f.zEv (by decide) (by lia)
 have t:=zKN (x:=f.dx s.pos.blackKing s.knight) u0 v0 side
 rw [zEC] at t
 lia
def flip:zAa N where
 x:=f.x
 y a:=-f.y a
 metric a b:=by
  simp only [show -f.y a- -f.y b=-(f.y a-f.y b) by lia,abs_neg]
  exact f.metric a b
theorem zOg (c:f.Hue s 0) (lead:s.x f≤ -4):
  f.Gate s (-6)∨f.flip.Gate s (-6):=by
 by_cases side:f.dy s.pos.blackKing s.knight≤0
 ·exact .inl (f.zIm c lead side)
 right
 refine f.flip.zIm ⟨le_rfl,by decide,?_⟩ lead ?_
 ·have:=c.2.2
  simp only [Node.v,flip,v,dx,dy] at this ⊢
  lia
 ·simp only [flip,dy] at side ⊢
  lia
variable {m R:ℕ} {c:ℤ}
theorem zGK (col:f.Hue s c):f.flip.Hue s c:=by
 simp only [Hue,Node.v,flip,v,dx,dy] at col ⊢
 lia
theorem zIj {a z:Square N} (h:f.flip.Near a z R):f.Near a z R:=by
 simp only [Near,flip,dx,dy,abs_eq_max_neg] at h ⊢
 lia
theorem zFu {z:Square N} (h:f.Room z):f.flip.Room z:=by
 intro i j m
 obtain ⟨a,u,w⟩:=h i (-j) (by unfold zAb.Unit at*;lia)
 exact ⟨a,u,by simp only [flip];lia⟩
def zAN (s:Node N) (R:ℕ):=
 ∀ z,f.Near s.pos.blackKing z R→ f.Room z
theorem zK9 (h:f.zAN s R):f.flip.zAN s R:=
 fun z t=>f.zFu (h z (f.zIj t))
theorem zIn (hn:2≤ N) (win:matesWithin m s.pos) (col:f.Hue s c)
  (lead:s.x f≤ -2) (pos:0< R) (room:f.zAN s R)
  (far:11≤ |f.v s.pos.blackKing s.knight|):
  ∃ t:Node N,∃ j< m,matesWithin j t.pos∧f.Hue t 0∧
   f.Near s.pos.blackKing t.pos.blackKing R∧f.dx s.pos.blackKing t.pos.blackKing=m-j∧
   t.x f≤ -2∧f.dx s.knight t.knight≤6∧(m-j=R∨t.x f≤ -4):=by
 have step:=room s.pos.blackKing (by simp [Near,dx,dy])
 have path:f.zDr s c R:=by
  intro z r rp rl x y
  apply room
  have:=col.1
  have:=col.2.1
  rw [Near,x,y,abs_eq_max_neg,abs_eq_max_neg];lia
 obtain ⟨t,j,a,l,w,h,k,d,n,b⟩:=f.zFJ hn win col lead pos step path (g:=2)
  (by decide) (.inl (by have:=col.2.1;lia))
 have g:=k.king
 have z:=k.low
 have u1:=col.1
 have u2:=col.2.1
 refine ⟨t,j,l,w,h,?_,by rw [k.east];lia,by lia,?_,by lia⟩
 ·rw [Near,k.east,k.north,abs_eq_max_neg,abs_eq_max_neg];lia
 ·have v1:=k.diff
  have v2:=k.sum
  simp only [u,v,abs_eq_max_neg] at v1 v2
  lia
theorem zOv (hn:2≤ N) (win:matesWithin m s.pos) (col:f.Hue s c)
  (lead:s.x f≤ -2) (pos:0< R) (room:f.zAN s R)
  (far:11≤ |f.v s.pos.blackKing s.knight|∨11≤ |s.w f|):
  ∃ t:Node N,∃ j< m,matesWithin j t.pos∧
   f.Near s.pos.blackKing t.pos.blackKing R∧f.dx s.pos.blackKing t.pos.blackKing=m-j∧
   t.x f≤ -2∧f.dx s.knight t.knight≤6∧
   (m-j=R∨f.Gate t (-6)∨f.flip.Gate t (-6)):=by
 have z:∃ t:Node N,∃ j< m,matesWithin j t.pos∧f.Hue t 0∧
   f.Near s.pos.blackKing t.pos.blackKing R∧f.dx s.pos.blackKing t.pos.blackKing=m-j∧
   t.x f≤ -2∧f.dx s.knight t.knight≤6∧(m-j=R∨t.x f≤ -4):=by
  rcases far with h|h
  ·exact f.zIn hn win col lead pos room h
  have vh:11≤ |f.flip.v s.pos.blackKing s.knight|:=by
   simp only [Node.w,flip,u,v,dx,dy,abs_eq_max_neg] at h ⊢
   lia
  obtain ⟨t,j,l,w,c1,d,b⟩:=f.flip.zIn hn win (f.zGK col) lead pos (f.zK9 room) vh
  refine ⟨t,j,l,w,?_,f.zIj d,b⟩
  simp only [Hue,Node.v,flip,v,dx,dy] at c1 ⊢
  lia
 obtain ⟨t,j,l,w,h,k,x,ld,kn,z⟩:=z
 exact ⟨t,j,l,w,k,x,ld,kn,z.imp_right (f.zOg h)⟩
end KBNK.zAa
namespace KBNK.zAe
open zAn
open zAg (Node)
open zAb (zBO)
variable {N:ℕ} (f:zAa N) {s:Node N} {c:ℤ}
def zAu (w:Way):zAa N where
 x a:=w.a (f.x a) (f.y a)
 y a:=w.b (f.x a) (f.y a)
 metric a b:=by
  have h:=f.metric a b
  cases w <;> simp only [Way.a,Way.b,neg_sub_neg,abs_sub_comm (f.x b),abs_sub_comm (f.y b)] <;>
   first | exact h | exact h.elim (fun z=> .inr z.symm) (fun z=> .inl z.symm)
theorem zIQ (w:Way) (a b:Square N):
  (zAu f w).dx a b=w.a (f.dx a b) (f.dy a b):=by
 cases w <;> simp only [zAu,zAa.dx,zAa.dy,Way.a] <;> lia
theorem zLZ (w:Way) (a b:Square N):
  (zAu f w).dy a b=w.b (f.dx a b) (f.dy a b):=by
 cases w <;> rfl
theorem zLY (w:Way) (h:f.Hue s c):(zAu f w).Hue s c:=by
 cases w <;> simp only [zAa.Hue,Node.v,zAa.v,zAu,zAa.dx,zAa.dy,Way.a,Way.b] at h ⊢ <;> lia
theorem zHC (col:f.Hue s c) (h:(fee (zDb zBO)
  (f.dx s.pos.blackKing s.knight) (f.dy s.pos.blackKing s.knight) c:ℤ)≤ -6*s.x f):
  f.Gate s (-6+c):=by
 obtain ⟨lo,hi,par⟩:=col
 have pu:(s.u f+c)%2=1:=by
  simp only [Node.u,Node.v,zAa.u,zAa.v,zAa.dx,zAa.dy] at par ⊢
  lia
 refine f.zEv (by lia) (by lia) ?_
 exact le_trans (Int.ofNat_le.mpr (zK6 ⟨lo,hi⟩ pu par zBO _ _)) h
def zDd (s:Node N) (c:ℤ):=
 ∃ w:Way,w≠ .south∧((zAu f w).Gate s (-6+c)∨(zAu f w).flip.Gate s (-6+c))
theorem zGB (col:f.Hue s c) {h:ℕ} (hh:h<9)
  (a:bit (zC2 (zDb zBO)) (loc (f.dx s.pos.blackKing s.knight)
   (f.dy s.pos.blackKing s.knight) c (s.x f) (s.y f) (s.u f) (s.v f)) h):
  zDd f s c:=by
 obtain ⟨w,n,k⟩:=zKI (show zAx c from ⟨col.1,col.2.1⟩) hh a
 unfold Node.x Node.y at k
 rw [← zIQ,← zLZ,← zIQ,due,Nat.cast_min,min_le_iff] at k
 have hw:=zLY f w col
 refine ⟨w,n,k.imp (zHC _ hw) ?_⟩
 intro l
 apply zHC _ ((zAu f w).zGK hw)
 rw [show (zAu f w).flip.dy s.pos.blackKing s.knight=
  -(zAu f w).dy s.pos.blackKing s.knight by simp only [zAa.flip,zAa.dy];lia]
 exact l
end KBNK.zAe
namespace KBNK.zAe
open zAn
open zAg (Node)
variable {N:ℕ} (f:zAa N) {p q:Position N} {s:Node N} {b k z:Square N}
 {c i j:ℤ} {g t h:ℕ}
def key (s:Node N) (c:ℤ):=
 loc (f.dx s.pos.blackKing s.knight) (f.dy s.pos.blackKing s.knight) c
  (s.x f) (s.y f) (s.u f) (s.v f)
theorem zIh (s:Node N) (l:s.pos.legal):
  zEe (f.dx s.pos.blackKing s.knight) (f.dy s.pos.blackKing s.knight)
   (s.x f) (s.y f) (s.u f) (s.v f):=by
 refine ⟨?_,?_,?_⟩
 ·have m:=f.metric s.pos.whiteKing s.pos.blackKing
  have:=zDS l
  unfold zBp at this
  unfold Node.x Node.y zAa.dx zAa.dy
  lia
 ·intro e
  unfold zAa.dx zAa.dy at e
  exact (l.2.2.2 _ s.hk).2 (f.inj (by lia) (by lia))
 ·intro e
  simp only [Node.u,Node.v,zAa.u,zAa.v,zAa.dx,zAa.dy] at e
  exact (l.2.2.1 _ s.hb).2.1 (f.inj (by lia) (by lia))
theorem zMH (w:whiteMove s.pos q) (col:f.Hue s c) (hh:h<9)
  (ok:¬bit (zBw g) (key f s c) h):
  ∃ t:Node N,t.pos=q∧f.Hue t c∧¬bit g (key f t c) h:=by
 obtain ⟨b,k,m,hb,hk,act,_,_,_⟩:=f.act w s.hb s.hk
 let t:Node N:=⟨q,b,k,hb,hk,0,0,(by unfold zAg.Fits;decide),w.1⟩
 have par:=col.2.2
 unfold Node.v zAa.v zAa.dx zAa.dy at par
 have f1:=f.zCh (l:=f.x s.pos.blackKing-f.y s.pos.blackKing-c) act (by lia)
 refine ⟨t,rfl,⟨col.1,col.2.1,?_⟩,?_⟩
 ·change (f.v q.blackKing b+c)%2=1
  rw [w.2.1]
  unfold zAa.v zAa.dx zAa.dy;lia
 intro no
 apply ok
 simp only [key,Node.x,Node.y,Node.u,Node.v,t,w.2.1] at no ⊢
 refine zJP (w:=m) ⟨col.1,col.2.1⟩ hh ?_ no
 by_cases eq:q.whiteKing=s.pos.whiteKing
 ·exact .inr ⟨by rw [eq],by rw [eq],act⟩
 left
 rcases w.2.2 with ⟨km,d,e⟩|⟨e,_⟩|⟨e,_⟩
 ·rw [s.hb,hb,Option.some.injEq] at d
  rw [s.hk,hk,Option.some.injEq] at e
  subst b k
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  simpa only [zAa.dx,zAa.dy,sub_sub_sub_cancel_right] using zAg.zGT f km
 ·contradiction
 ·contradiction
theorem land (l:q.legal) (hb:q.bishop=some b) (hk:q.knight=some k)
  (m:(i,j) ∈ zAb.moves)
  (ex:f.x z=f.x q.blackKing+i) (ey:f.y z=f.y q.blackKing+j)
  (far:¬(|f.dx q.blackKing q.whiteKing-i|≤1∧ |f.dy q.blackKing q.whiteKing-j|≤1))
  (kn:¬zAb.zDo (f.dx q.blackKing k) (f.dy q.blackKing k) i j)
  (bi:f.u q.blackKing b=i+j↔f.v q.blackKing b=i-j):
  blackMove q (zAk q z):=by
 apply zA5 l (f.step m ex ey)
 ·have metric:=f.metric q.whiteKing z
  simp only [zAa.dx,zAa.dy,abs_eq_max_neg] at far
  simp only [abs_eq_max_neg] at metric
  unfold zBp
  lia
 rintro (⟨a,ha,att⟩|⟨a,ha,att⟩)
 ·have e:=zBU ha
  rw [hb,Option.some.injEq] at e
  subst a
  have diag:=f.diag (a:=b) (b:=z) att.2.1
  apply att.1
  apply zAg.zEo f _ _ ex ey <;>
   simp only [zAa.u,zAa.v,zAa.dx,zAa.dy] at bi ⊢ <;> lia
 ·have e:=zBU ha
  rw [hk,Option.some.injEq] at e
  subst a
  have back:knightStep z k:=by
   change knightStep k z at att
   unfold knightStep distance at att ⊢;lia
  exact kn ⟨_,f.leap back,by unfold zAa.dx;lia,by unfold zAa.dy;lia⟩
variable {a d:ℤ}
theorem zM3 {g:Rows} (hc:f.Hue s c) (hh:Box a d)
  (l:s.pos.legal) (rm:f.Room s.pos.blackKing)
  (live:¬bit (zDa t g d) (key f s c) (seat a d)):
  ∃ r,blackMove s.pos r∧(zBq r∨
   ∃ u:Node N,∃ c',u.pos=r∧f.Hue u c'∧
    zE1 t g (f.dx r.blackKing u.knight) (f.dy r.blackKing u.knight)
     c' (u.x f) (u.y f) (u.u f) (u.v f)
     (a+f.dx s.pos.blackKing r.blackKing) (d+f.dy s.pos.blackKing r.blackKing)):=by
 unfold key at live
 obtain ⟨i,j,m,k,n,b,z⟩:=zGi (t:=t) (g:=g) (c:=c) ⟨hc.1,hc.2.1⟩ hh (zIh f s l) live
 obtain ⟨q,ex,ey⟩:=rm i j (zAb.zA1 m).1
 have r:=land f l s.hb s.hk m ex ey k n b
 refine ⟨_,r,?_⟩
 by_cases eb:s.bishop=q
 ·exact .inl (.inl (by simp [zAk,s.hb,eb]))
 by_cases ek:s.knight=q
 ·exact .inl (.inr (by simp [zAk,s.hk,ek]))
 right
 rcases z with h|h|h
 ·simp only [zAa.dx,zAa.dy] at h
  exact (ek (f.inj (by lia) (by lia))).elim
 ·exact (eb (zAg.zEo f h.1 h.2 ex ey)).elim
 let u:Node N:=⟨zAk s.pos q,s.bishop,s.knight,by simp [zAk,s.hb,eb],
  by simp [zAk,s.hk,ek],0,0,(by unfold zAg.Fits;decide),r.1⟩
 refine ⟨u,(c+i+j)%2,rfl,⟨by lia,by lia,?_⟩,?_⟩
 ·have p:=hc.2.2
  simp only [Node.v,u,zAk,zAa.v,zAa.dx,zAa.dy] at p ⊢
  lia
 ·simp only [Node.x,Node.y,Node.u,Node.v,u,zAk,zAa.u,zAa.v,zAa.dx,zAa.dy] at h ⊢
  convert h using 1 <;> lia
end KBNK.zAe
namespace KBNK.zAe
open zAn
open zAg (Node)
variable {N:ℕ} (f:zAa N) {t:ℕ} {g:Rows} {s:Node N} {c:ℤ}
structure zDP (t:ℕ) (g:Rows):Prop where
 zCa:t=base (zDb zAb.zBO)
 closure:∀ b,-3≤ b→ b≤3→ t &&& zBw (zDa t g b)=g b
 start:g 0 &&& fill count 16=0
def Safe (g:Rows) (o:Square N) (p:Position N):=
 ∃ u:Node N,∃ e,u.pos=p∧f.Hue u e∧p.legal∧
  (f.Near o p.blackKing 5∧zDd f u e∨
   Box (f.dx o p.blackKing) (f.dy o p.blackKing)∧
   ¬bit (g (f.dy o p.blackKing)) (key f u e) (seat (f.dx o p.blackKing) (f.dy o p.blackKing)))
theorem zJc (v:zDP t g) (h:f.Hue s c) (l:s.pos.legal):
  Safe f g s.pos.blackKing s.pos:=by
 refine ⟨s,c,rfl,h,l,.inr ⟨by simp [Box,zAa.dx,zAa.dy],?_⟩⟩
 have hi:key f s c< count:=zDF ⟨h.1,h.2.1⟩ _ _ _ _ _ _
 intro bad
 have z:bit (g 0 &&& fill count 16) (key f s c) 4:=by
  rw [band,zFd (by decide:4<9) (fill count 16),zCN hi (by decide)]
  exact ⟨by simpa [seat,zAa.dx,zAa.dy] using bad,by decide⟩
 simp [v.start,bit] at z
theorem zIH (v:zDP t g) (h:f.Hue s c) (l:s.pos.legal)
  {k:ℕ} (hk:k<9) (z:¬bit t (key f s c) k):
  zDd f s c:=by
 have hv:=h.2.2
 have hu:(s.u f+c)%2=1:=by
  simp only [Node.u,Node.v,zAa.u,zAa.v,zAa.dx,zAa.dy] at hv ⊢
  lia
 apply zGB f h hk
 by_contra nc
 apply z
 rw [v.zCa]
 exact zLk ⟨h.1,h.2.1⟩ hk (zIh f s l) hu hv nc
def Open (p:Position N):=
 ∃ u:Node N,∃ e,u.pos=p∧f.Hue u e∧zDd f u e
theorem next (v:zDP t g) {o:Square N} {p:Position N}
  (rm:∀ z,f.Near o z 4→ f.Room z) (a:Safe f g o p):
  f.Near o p.blackKing 5∧(Open f p∨
   ∀ q,whiteMove p q→ ∃ z,blackMove q z∧(zBq z∨Safe f g o z)):=by
 obtain ⟨s,c,rfl,h,l,d⟩:=a
 rcases d with ⟨k,z⟩|⟨m,b⟩
 ·exact ⟨k,.inl ⟨_,_,rfl,h,z⟩⟩
 have n:f.Near o s.pos.blackKing 4:=by
  rw [zAa.Near,abs_eq_max_neg,abs_eq_max_neg];unfold Box at m;lia
 refine ⟨by unfold zAa.Near at n ⊢;lia,?_⟩
 by_cases op:zDd f s c
 ·exact .inl ⟨_,_,rfl,h,op⟩
 right
 rw [← v.closure _ m.2.2.1 m.2.2.2,band] at b
 have a1:=mt (And.intro (of_not_not (fun z=>op (zIH f v h l (zAA m) z)))) b
 intro q w
 obtain ⟨u,rfl,hu,no⟩:=zMH f w h (zAA m) a1
 obtain ⟨r,br,z⟩:=zM3 f hu m w.1 (by rw [w.2.1];exact rm _ n) no
 refine ⟨r,br,z.imp_right ?_⟩
 rintro ⟨u',c',rfl,col,a⟩
 refine ⟨_,_,rfl,col,br.1,?_⟩
 rw [w.2.1,show f.dx o s.pos.blackKing+f.dx s.pos.blackKing u'.pos.blackKing=
   f.dx o u'.pos.blackKing by unfold zAa.dx;lia,
  show f.dy o s.pos.blackKing+f.dy s.pos.blackKing u'.pos.blackKing=
   f.dy o u'.pos.blackKing by unfold zAa.dy;lia] at a
 unfold zE1 at a
 split at a
 ·exact .inr ⟨by assumption,a⟩
 ·obtain ⟨k,hk,e⟩:=a
  have step:=f.lip br.2.2.1
  rw [w.2.1] at step
  refine .inl ⟨?_,zIH f v col br.1 hk e⟩
  simp only [zAa.Near,zAa.dx,zAa.dy,zAb.Unit,abs_eq_max_neg] at step n ⊢
  lia
theorem hold (v:zDP t g) (h:f.Hue s c) (l:s.pos.legal)
  (rm:∀ z,f.Near s.pos.blackKing z 4→ f.Room z)
  (p:zCZ N)
  (d:∀ q,p.loss q-p.loss s.pos=f.v s.pos.blackKing q.blackKing)
  (y:∀ q,p.height q-p.height s.pos=f.dy s.pos.blackKing q.blackKing)
  (b:∀ q,Open f q→ p.bail q):p.Hold s.pos:=by
 refine ⟨Safe f g s.pos.blackKing,zJc f v h l,?_⟩
 intro r a
 obtain ⟨e,j⟩:=next f v rm a
 rw [d,y]
 simp only [zAa.Near,zAa.v,abs_eq_max_neg] at e ⊢
 exact ⟨by lia,by lia,j.imp_left (b r)⟩
theorem zEQ (v:zDP t g) (hn:2≤ N) (h:f.Hue s c) (l:s.pos.legal)
  (rm:∀ z,f.Near s.pos.blackKing z 4→ f.Room z) {m:ℕ} (w:matesWithin m s.pos):
  ∃ u:Node N,∃ j≤ m,matesWithin j u.pos∧f.Near s.pos.blackKing u.pos.blackKing 5∧
   ∃ d,f.Hue u d∧zDd f u d:=by
 suffices ∀ k p,matesWithin k p→ Safe f g s.pos.blackKing p→
   ∃ u:Node N,∃ j≤ k,matesWithin j u.pos∧f.Near s.pos.blackKing u.pos.blackKing 5∧
    ∃ d,f.Hue u d∧zDd f u d from this m _ w (zJc f v h l)
 intro k
 induction k with
 | zero=>intro p z;simp [matesWithin] at z
 | succ k ih=>
  intro p win a
  obtain ⟨e,⟨u,d,rfl,b⟩|step⟩:=next f v rm a
  ·exact ⟨u,_,le_rfl,win,e,d,b⟩
  apply zCB hn win
  intro q act all _
  obtain ⟨r,m,z⟩:=step q act
  obtain ⟨ns,wr⟩:=all r m
  obtain ⟨u,j,hj,t⟩:=ih r wr (z.resolve_left ns)
  exact ⟨u,j,by lia,t⟩
end KBNK.zAe
namespace KBNK.zAe
open zAn
theorem zES:zDP zBA rows:=
 by
  refine ⟨zKt.symm,?_,zKu⟩
  intro b lo hi
  change rise zBA rows b=rows b
  interval_cases b
  ·exact zKm
  ·exact zKn
  ·exact zKo
  ·exact zKp
  ·exact zKq
  ·exact zKr
  ·exact zKs
open zAg (Node)
theorem zLa {N:ℕ} (f:zAa N) {s:Node N} {c:ℤ} {m:ℕ}
  (hn:2≤ N) (h:f.Hue s c) (l:s.pos.legal)
  (rm:∀ z,f.Near s.pos.blackKing z 4→ f.Room z) (w:matesWithin m s.pos):
  ∃ u:Node N,∃ j≤ m,matesWithin j u.pos∧f.Near s.pos.blackKing u.pos.blackKing 5∧
   ∃ d,f.Hue u d∧zDd f u d:=zEQ f zES hn h l rm w
end KBNK.zAe
namespace KBNK.Duel
open zAg (Node)
structure Cell where
 x:ℤ
 y:ℤ
 u:ℤ
 v:ℤ
 w:ℤ
 z:ℤ
def Cell.shift (s:Cell) (i j:ℤ):Cell:=
 ⟨s.x-i,s.y-j,s.u-(i+j),s.v-(i-j),s.w-(i+j),s.z-(i-j)⟩
def Cell.zAM (s:Cell):=
 zAg.Free s.x s.y 0 0∧(s.w≠0∨s.z≠0)∧(s.u≠0∨s.v≠0)∧
 (s.u≠s.x+s.y∨s.v≠s.x-s.y)∧(s.w-s.z)%2=0∧(s.u-s.v)%2=0
def Cell.Safe (s:Cell):=
 zAg.Free s.x s.y 0 0∧¬ jump s.w s.z 0 0∧
  (s.u=0→ s.v=0∨(s.w=0∧zBz s.v s.z 0))∧
  (s.v=0→ s.u=0∨(s.z=0∧zBz s.u s.w 0))
variable {N:ℕ} (f:zAa N) {s:Node N} {b k z:Square N} {i j:ℤ}
def view (s:Node N):Cell:=
 ⟨s.x f,s.y f,s.u f,s.v f,s.w f,f.v s.pos.blackKing s.knight⟩
theorem zDj (l:s.pos.legal):(view f s).zAM:=by
 have m:=f.metric s.pos.whiteKing s.pos.blackKing
 have a:=zDS l
 unfold zBp at a
 simp only [Cell.zAM,view,Node.x,Node.y,Node.u,Node.v,Node.w,zAa.u,zAa.v,zAa.dx,zAa.dy,
  zAg.Free,sub_zero]
 refine ⟨by lia,?_,?_,?_,by lia⟩
 ·by_contra! h
  exact (l.2.2.2 _ s.hk).2 (f.inj (by lia) (by lia))
 ·by_contra! h
  exact (l.2.2.1 _ s.hb).2.1 (f.inj (by lia) (by lia))
 ·by_contra! h
  exact (l.2.2.1 _ s.hb).1 (f.inj (by lia) (by lia))
theorem zEp (h:f.u z b=0∨f.v z b=0):
  distance b.1 z.1= |f.x b-f.x z|∧distance b.2 z.2= |f.x b-f.x z|:=by
 have a:=f.metric b z
 have: |f.x b-f.x z|= |f.y b-f.y z|:=by
  simp only [zAa.u,zAa.v,zAa.dx,zAa.dy] at h
  rw [abs_eq_max_neg,abs_eq_max_neg]
  lia
 lia
theorem mid {x y z:ℕ} (a:0< distance x y) (b:0< distance y z)
  (h:distance x z=distance x y+distance y z):between x y z:=by
 unfold distance at*
 unfold between
 lia
theorem cut {occ:Square N→ Prop} (busy:occ k)
  (h:(f.u z b=0∧f.u z k=0∧zBz (f.v z b) (f.v z k) 0)∨
   (f.v z b=0∧f.v z k=0∧zBz (f.u z b) (f.u z k) 0)):
  ¬ bishopStep b z occ:=by
 obtain ⟨h1,h2,h3,t⟩:
   (f.u z b=0∨f.v z b=0)∧(f.u z k=0∨f.v z k=0)∧
   (f.u k b=0∨f.v k b=0)∧zBz (f.x b) (f.x k) (f.x z):=by
  simp only [zAa.u,zAa.v,zAa.dx,zAa.dy,zBz] at h ⊢;lia
 have:=zEp f h1
 have:=zEp f h2
 have:=zEp f h3
 unfold zBz at t
 rintro ⟨_,_,free⟩
 apply free k _ _ (by lia) busy
 all_goals
  simp only [abs_eq_max_neg] at*
  apply mid <;> lia
theorem zLp (h:knightStep k z):jump (f.u z k) (f.v z k) 0 0:=by
 have a:=f.metric k z
 unfold knightStep at h
 have t: |f.x k-f.x z|+ |f.y k-f.y z|=3∧ |f.x k-f.x z|≤2∧ |f.y k-f.y z|≤2:=by
  lia
 clear h a
 simp only [jump,zAa.u,zAa.v,zAa.dx,zAa.dy,abs_eq_max_neg] at t ⊢;lia
theorem hit (l:s.pos.legal) (mv:(i,j) ∈ zAb.moves)
  (x:f.x z=f.x s.pos.blackKing+i) (y:f.y z=f.y s.pos.blackKing+j)
  (h:((view f s).shift i j).Safe):
  blackMove s.pos (zAk s.pos z):=by
 have sh:(view f s).shift i j=
   ⟨f.dx z s.pos.whiteKing,f.dy z s.pos.whiteKing,f.u z s.bishop,f.v z s.bishop,
    f.u z s.knight,f.v z s.knight⟩:=by
  simp only [Cell.shift,view,Node.x,Node.y,Node.u,Node.v,Node.w,zAa.u,zAa.v,zAa.dx,zAa.dy,
   Cell.mk.injEq];lia
 rw [sh] at h
 obtain ⟨free,n,u,v⟩:=h
 dsimp only at free n u v
 apply zA5 l (f.step mv x y)
 ·have:=f.metric s.pos.whiteKing z
  simp only [zAg.Free,zAa.dx,zAa.dy,sub_zero] at free
  unfold zBp
  lia
 rintro (⟨b,hb,a⟩|⟨k,hk,a⟩)
 ·have e:=zBU hb
  rw [s.hb,Option.some.injEq] at e
  subst b
  change bishopStep s.bishop z (fun k=>k=s.pos.whiteKing∨(zAk s.pos z).knight=some k) at a
  have both:f.u z s.bishop=0→ f.v z s.bishop=0→ False:=by
   intro l r
   simp only [zAa.u,zAa.v,zAa.dx,zAa.dy] at l r
   exact a.1 (f.inj (by lia) (by lia))
  have diag:f.u z s.bishop=0∨f.v z s.bishop=0:=by
   have:=f.diag a.2.1
   simp only [zAa.u,zAa.v,zAa.dx,zAa.dy];lia
  have bl:=diag.imp (fun e=>And.intro e ((u e).resolve_left (both e)))
   (fun e=>And.intro e ((v e).resolve_left (fun h=>both h e)))
  have nz:s.knight≠z:=by
   intro eq
   simp only [eq,zAa.u,zAa.v,zAa.dx,zAa.dy,zBz] at bl
   lia
  exact cut f (k:=s.knight) (.inr (by simp [zAk,s.hk,nz])) bl a
 ·have e:=zBU hk
  rw [s.hk,Option.some.injEq] at e
  subst k
  exact n (zLp f a)
def Cell.Take (s:Cell):=(s.u=0∧s.v=0)∨(s.w=0∧s.z=0)
theorem zFA (x:f.x z=f.x s.pos.blackKing+i) (y:f.y z=f.y s.pos.blackKing+j)
  (survive:¬ zBq (zAk s.pos z)) (l:(zAk s.pos z).legal):
  ¬ ((view f s).shift i j).Take∧
  ∃ t:Node N,t.pos=zAk s.pos z∧view f t=(view f s).shift i j:=by
 have bn:s.bishop≠z:=by
  intro h
  exact survive (.inl (by simp [zAk,s.hb,h]))
 have kn:s.knight≠z:=by
  intro h
  exact survive (.inr (by simp [zAk,s.hk,h]))
 constructor
 ·simp only [Cell.Take,Cell.shift,view,Node.u,Node.v,Node.w,zAa.u,zAa.v,zAa.dx,zAa.dy]
  rintro (a|a)
  ·exact bn (f.inj (by lia) (by lia))
  ·exact kn (f.inj (by lia) (by lia))
 ·refine ⟨⟨zAk s.pos z,s.bishop,s.knight,by simp [zAk,s.hb,bn],by simp [zAk,s.hk,kn],
    0,0,(by unfold zAg.Fits;decide),l⟩,rfl,?_⟩
  simp only [Cell.shift,view,Node.x,Node.y,Node.u,Node.v,Node.w,zAa.u,zAa.v,zAa.dx,zAa.dy,
   Cell.mk.injEq,zAk]
  lia
end KBNK.Duel
namespace KBNK.Duel
open zAg (Node)
inductive zBe (s:Cell):Cell→ Prop where
 | king (i j:ℤ):(i,j) ∈ zAb.moves→
   zBe s { s with x:=s.x+i,y:=s.y+j }
 | knight (i j:ℤ):(i,j) ∈ zAb.zA2→
   zBe s { s with w:=s.w+(i+j),z:=s.z+(i-j) }
 | bishop (a b:ℤ):(a=s.u∨b=s.v)→(a≠s.u∨b≠s.v)→(b-s.v)%2=0→
   zBe s { s with u:=a,v:=b }
variable {N:ℕ} (f:zAa N) {s:Node N} {q:Position N}
theorem act (w:whiteMove s.pos q):∃ t:Node N,t.pos=q∧zBe (view f s) (view f t):=by
 obtain ⟨l,e,⟨mv,hb,hk⟩|⟨x,hk,b,c,hb,hc,m⟩|⟨x,hb,k,r,hk,hr,m⟩⟩:=w
 ·refine ⟨⟨q,s.bishop,s.knight,hb.trans s.hb,hk.trans s.hk,0,0,(by unfold zAg.Fits;decide),l⟩,rfl,?_⟩
  have h:=zBe.king (s:=view f s) _ _ (zAg.zGT f mv)
  convert h using 1
  simp only [view,Node.x,Node.y,Node.u,Node.v,Node.w,zAa.dx,zAa.dy,e,Cell.mk.injEq,and_true];lia
 ·rw [s.hb,Option.some.injEq] at hb
  subst b
  refine ⟨⟨q,c,s.knight,hc,hk.trans s.hk,0,0,(by unfold zAg.Fits;decide),l⟩,rfl,?_⟩
  simp only [view,Node.x,Node.y,Node.u,Node.v,Node.w,x,e]
  have a:=f.diag m.2.1
  apply zBe.bishop
  ·simp only [zAa.u,zAa.v,zAa.dx,zAa.dy];lia
  ·simp only [zAa.u,zAa.v,zAa.dx,zAa.dy]
   by_contra! eq
   exact m.1 (f.inj (by lia) (by lia))
  ·simp only [zAa.v,zAa.dx,zAa.dy];lia
 ·rw [s.hk,Option.some.injEq] at hk
  subst k
  refine ⟨⟨q,s.bishop,r,hb.trans s.hb,hr,0,0,(by unfold zAg.Fits;decide),l⟩,rfl,?_⟩
  have h:=zBe.knight (s:=view f s) _ _ (f.leap m)
  convert h using 1
  simp only [view,Node.x,Node.y,Node.u,Node.v,Node.w,zAa.u,zAa.v,zAa.dx,zAa.dy,e,x,
   Cell.mk.injEq,true_and];lia
structure Book where
 cost:Cell→ ℤ
 fee:Bool→ Cell→ ℤ
 zCP:Cell→ ℤ→ Prop
namespace Book
variable (b:Book) (o:Square N) (D:ℤ)
structure zAV:Prop where
 bound:∀ s,s.zAM→ -15≤ b.cost s∧∀ h,8*b.cost s≤ b.fee h s∧b.fee h s≤8*b.cost s+6
 step:∀ s,s.zAM→ b.zCP s (b.cost s)∨
  ∀ t,zBe s t→ t.zAM→ ∀ h:Bool,∃ i j,(i,j) ∈ zAb.moves∧
   (t.shift i j).Safe∧((t.shift i j).Take∨
    8*(i-j)+b.fee h (t.shift i j)+(if h then j else -j)≤ b.fee h s)
def zDI (p:Position N):Cell:=
 let a:=p.blackKing
 let bishop:=p.bishop.getD a
 let knight:=p.knight.getD a
 ⟨f.dx a p.whiteKing,f.dy a p.whiteKing,f.u a bishop,f.v a bishop,f.u a knight,f.v a knight⟩
theorem zDJ (s:Node N):zDI f s.pos=view f s:=by
 simp [zDI,view,s.hb,s.hk,Node.x,Node.y,Node.u,Node.v,Node.w]
def game:zCZ N where
 zBm p:=p.legal∧∃ s:Node N,s.pos=p
 loss p:=f.v o p.blackKing
 height p:=f.dy o p.blackKing
 zAq p:=b.cost (zDI f p)
 up p:=b.fee true (zDI f p)
 down p:=b.fee false (zDI f p)
 leave p:=b.zCP (zDI f p)
 bail:=zAe.Open f
def zAN:=∀ a,-1000000001≤ f.v o a-D→ f.v o a-D≤15→ |f.dy o a|≤8000000135→
 ∀ z,f.Near a z 4→ f.Room z
theorem zBr (v:b.zAV) (zAZ:zAN f o D):(b.game f o).zAV D:=by
 constructor
 ·rintro p ⟨l,s,rfl⟩
  obtain ⟨lo,k⟩:=v.bound _ (zDj f l)
  simp only [game,zDJ]
  exact ⟨lo,(k true).1,(k true).2,k false⟩
 ·rintro p ⟨l,s,rfl⟩ ⟨lo,hi,dy⟩
  rcases v.step _ (zDj f l) with a|a
  ·left
   simp only [game,zDJ]
   exact ⟨_,a,le_rfl⟩
  right
  intro q w
  obtain ⟨t,rfl,ac⟩:=act f w
  let h:=decide (0≤ f.dy o s.pos.blackKing)
  obtain ⟨i,j,mv,safe,pay⟩:=a _ ac (zDj f w.1) h
  have u:zAb.Unit i j:=(zAb.zA1 mv).1
  obtain ⟨z,ex,ey⟩:=zAZ _ lo hi dy s.pos.blackKing (by simp [zAa.Near,zAa.dx,zAa.dy]) _ _ u
  have x:=ex.trans (congrArg (fun a=>f.x a+i) w.2.1.symm)
  have y:=ey.trans (congrArg (fun a=>f.y a+j) w.2.1.symm)
  have legal:=hit f w.1 mv x y safe
  refine ⟨_,legal,or_iff_not_imp_left.mpr fun ns=> ?_⟩
  obtain ⟨nt,r,e,eq⟩:=zFA f x y ns legal.1
  have k:=pay.resolve_left nt
  have d1:f.v o r.pos.blackKing-f.v o s.pos.blackKing=i-j:=by
   rw [e];simp only [zAk,zAa.v,zAa.dx,zAa.dy];lia
  have d2:f.dy o r.pos.blackKing-f.dy o s.pos.blackKing=j:=by
   rw [e];simp only [zAk,zAa.dy];lia
  refine ⟨⟨legal.1,r,e⟩,?_⟩
  rw [← e]
  unfold zAb.Unit at u
  have tilt:(b.game f o).Tilt s.pos=fun p=>b.fee h (zDI f p):=by
   unfold zCZ.Tilt
   split <;> rename_i sign
   ·change 0≤ f.dy o s.pos.blackKing at sign
    simp only [h,sign,decide_true];rfl
   ·change ¬0≤ f.dy o s.pos.blackKing at sign
    simp only [h,sign,decide_false];rfl
  simp only [tilt,zDJ,eq]
  by_cases sign:0≤ f.dy o s.pos.blackKing
  all_goals
   simp only [game,sign,if_true,if_false,h,decide_true,decide_false,Bool.false_eq_true,
    d1,d2,abs_eq_max_neg] at k ⊢
   lia
 ·rintro p ⟨l,s,rfl⟩ ⟨lo,hi,y⟩ _
  apply zAe.hold f zAe.zES (c:=(s.v f+1)%2) (by unfold zAa.Hue;lia) l
   (zAZ _ lo hi y)
  ·intro q
   simp only [game,zAa.v,zAa.dx,zAa.dy];lia
  ·intro q
   simp only [game,zAa.dy];lia
  ·exact fun _ h=>h
theorem play (v:b.zAV) {m:ℕ} (hn:2≤ N) (w:matesWithin m s.pos)
  (l:s.pos.legal) (p:b.cost (view f s)≤ D) (zHW:-15≤ D∧D≤15)
  (zAZ:f.zAN s 9100000000):
  ∃ t:Node N,∃ j≤ m,matesWithin j t.pos∧f.Near s.pos.blackKing t.pos.blackKing 9100000000∧
   ((∃ r,b.zCP (view f t) r∧f.v s.pos.blackKing t.pos.blackKing+r≤ D)∨
   (zAe.Open f t.pos∧f.v s.pos.blackKing t.pos.blackKing≤ -999999975)):=by
 have rm:zAN f s.pos.blackKing D:=by
  intro a x y z u c
  apply zAZ
  simp only [zAa.Near,zAa.v,zAa.dy,zAa.dx,abs_eq_max_neg] at x y z c ⊢
  lia
 have a:=zBr f b _ _ v rm
 have start:=zCZ.start a (p:=s.pos) ⟨l,s,rfl⟩
  (by simp only [game,zAa.v,zAa.dx,zAa.dy];lia)
  (by simp only [game,zDJ,zAa.v,zAa.dx,zAa.dy];lia)
  (by simp [game,zAa.dy])
 obtain ⟨q,j,jm,wj,h⟩:=zCZ.play hn a w start (fun _=>False)
 rcases h with ⟨ok,h⟩|⟨op,x,y,z⟩
 ·obtain ⟨_,t,rfl⟩:=ok.1
  obtain ⟨x,y,z⟩:=zCZ.zHV a ok
  obtain ⟨r,zCP,fee⟩:=h.resolve_left id
  simp only [game,zDJ] at zCP
  refine ⟨t,j,jm,wj,?_,.inl ⟨r,zCP,fee⟩⟩
  simp only [game,zAa.Near,zAa.v,abs_eq_max_neg] at x y z ⊢;lia
 ·obtain ⟨t,c,rfl,hue,la⟩:=op
  refine ⟨t,j,jm,wj,?_,.inr ⟨⟨t,c,rfl,hue,la⟩,?_⟩⟩ <;>
   simp only [game,zAa.Near,zAa.v,abs_eq_max_neg] at x y z ⊢ <;> lia
end Book
end KBNK.Duel
namespace KBNK.Duel
open zAn
abbrev zAh:=23166
def U:Axis:=⟨2,9,1287⟩
def V:Axis:=⟨18,9,143⟩
def W:Axis:=⟨162,13,11⟩
def Z:Axis:=⟨2106,11,1⟩
def slot (h:Bool) (u v w z:ℤ):=
 h.toNat+2*(u+4).toNat+18*(v+4).toNat+162*(w+6).toNat+2106*(z+5).toNat
def loc (h:Bool) (u v w z:ℤ):=slot h (clip 4 u) (clip 4 v) (clip 6 w) (clip 5 z)
def zAJ (h:Bool) (a:Cell):=loc h (a.u/2) (a.v/2) (a.w/2) (a.z/2)
theorem hlt (h:Bool):h.toNat≤1:=by cases h <;> decide
theorem zGV (h:Bool) (u v w z:ℤ):loc h u v w z< zAh:=by
 have:=hlt h
 unfold loc slot clip zAh
 lia
theorem zA8 (h:Bool) (s:Cell):zAJ h s< zAh:=zGV _ _ _ _ _
theorem sU (h:Bool) (v w z:ℤ):
  U.zAI 4 (fun u=>slot h u (clip 4 v) (clip 6 w) (clip 5 z)):=by
 refine ⟨by decide,rfl,?_,?_⟩
 ·intro u l b
  have:=hlt h
  have:=zAb.zAf 4 v (by decide)
  have:=zAb.zAf 6 w (by decide)
  have:=zAb.zAf 5 z (by decide)
  simp only [U,Axis.count,Axis.zAt,slot]
  exact ⟨by lia,zAb.zBv _ _ _ _ (1*((clip 4 v)+4).toNat+9*((clip 6 w)+6).toNat+117*((clip 5 z)+5).toNat) (by lia) (by lia) (by lia)⟩
 ·intro u l b
  simp only [slot,U];lia
theorem sV (h:Bool) (u w z:ℤ):
  V.zAI 4 (fun v=>slot h (clip 4 u) v (clip 6 w) (clip 5 z)):=by
 refine ⟨by decide,rfl,?_,?_⟩
 ·intro v l b
  have:=hlt h
  have:=zAb.zAf 4 u (by decide)
  have:=zAb.zAf 6 w (by decide)
  have:=zAb.zAf 5 z (by decide)
  simp only [V,Axis.count,Axis.zAt,slot]
  exact ⟨by lia,zAb.zBv _ _ _ _ (1*((clip 6 w)+6).toNat+13*((clip 5 z)+5).toNat) (by lia) (by lia) (by lia)⟩
 ·intro v l b
  simp only [slot,V];lia
theorem sW (h:Bool) (u v z:ℤ):
  W.zAI 6 (fun w=>slot h (clip 4 u) (clip 4 v) w (clip 5 z)):=by
 refine ⟨by decide,rfl,?_,?_⟩
 ·intro w l b
  have:=hlt h
  have:=zAb.zAf 4 u (by decide)
  have:=zAb.zAf 4 v (by decide)
  have:=zAb.zAf 5 z (by decide)
  simp only [W,Axis.count,Axis.zAt,slot]
  exact ⟨by lia,zAb.zBv _ _ _ _ (1*((clip 5 z)+5).toNat) (by lia) (by lia) (by lia)⟩
 ·intro w l b
  simp only [slot,W];lia
theorem sZ (h:Bool) (u v w:ℤ):
  Z.zAI 5 (fun z=>slot h (clip 4 u) (clip 4 v) (clip 6 w) z):=by
 refine ⟨by decide,rfl,?_,?_⟩
 ·intro z l b
  have:=hlt h
  have:=zAb.zAf 4 u (by decide)
  have:=zAb.zAf 4 v (by decide)
  have:=zAb.zAf 6 w (by decide)
  simp only [Z,Axis.count,Axis.zAt,slot]
  exact ⟨by lia,zAb.zBv _ _ _ _ (0) (by lia) (by lia) (by lia)⟩
 ·intro z l b
  simp only [slot,Z];lia
variable {a:Cell} {i j:ℤ} (h:Bool) (g:ℕ)
def tag (p i:ℤ):=(p+i)/2
def zA2 (p i j:ℤ) (g:ℕ):=
 W.walk (tag p (i+j)) (Z.walk (tag p (i-j)) g)
def shift (c p i j:ℤ) (g:ℕ):=
 U.walk (tag c (-i-j)) (V.walk (tag c (j-i)) (zA2 p (-i) (-j) g))
theorem zD8 {x p d:ℤ} (eq:x%2=p) (b:-3≤ d∧d≤3):
  (x+d)/2=x/2+tag p d∧-2≤ tag p d∧tag p d≤2:=by unfold tag;lia
theorem zIu {u v w z:ℤ} (eq:(w-z)%2=0) (l:-3≤ i+j∧i+j≤3)
  (r:-3≤ i-j∧i-j≤3):
  byte g (loc h u v ((w+(i+j))/2) ((z+(i-j))/2))≤
   byte (zA2 (w%2) i j g) (loc h u v (w/2) (z/2)):=by
 have a:=zD8 (x:=w) rfl l
 have b:=zD8 (show z%2=w%2 by lia) r
 rw [a.1,b.1]
 exact ((sZ h u v (w/2+tag (w%2) (i+j))).zBF _ _ _ b.2).trans
  ((sW h u v (z/2)).zBF _ _ _ a.2)
theorem zNp (e:a.zAM) (m:(i,j) ∈ zAb.moves):
  byte g (zAJ h (a.shift i j))≤
   byte (shift (a.u%2) (a.w%2) i j g) (zAJ h a):=by
 have unit:zAb.Unit i j:=(zAb.zA1 m).1
 unfold zAb.Unit at unit
 have eq:=e.2.2.2.2
 have r:=zD8 (x:=a.u) (d:=-i-j) rfl (by lia)
 have t:=zD8 (show a.v%2=a.u%2 by lia) (d:=j-i) (by lia)
 simp only [zAJ,Cell.shift,show a.u-(i+j)=a.u+(-i-j) by lia,
  show a.v-(i-j)=a.v+(j-i) by lia,show a.w-(i+j)=a.w+(-i+-j) by lia,
  show a.z-(i-j)=a.z+(-i- -j) by lia,r.1,t.1]
 refine (zIu h g eq.1 (by lia) (by lia)).trans ?_
 exact ((sV h _ (a.w/2) (a.z/2)).zBF _ _ _ t.2).trans
  ((sU h (a.v/2) (a.w/2) (a.z/2)).zBF _ _ _ r.2)
def scan (a:Axis) (up:Bool) (x:ℕ):=
 a.bump up ((fun y=>zAl a.count x (a.bump up y))^[8] x)
def rays (a:Axis) (x:ℕ):=zAl a.count (scan a true x) (scan a false x)
theorem zJd {a:Axis} {f:ℤ→ ℕ} (s:a.zAI 4 f)
  (up:Bool) (x y:ℤ) (r:ℕ)
  (d:if up then x≤ y∧y≤ x+r else y≤ x∧x≤ y+r):
  byte g (f (clip 4 y))≤ byte ((fun z=>zAl a.count g (a.bump up z))^[r] g)
   (f (clip 4 x)):=by
 induction r generalizing x with
 | zero=>
  have:x=y:=by split at d <;> lia
  subst y
  exact le_rfl
 | succ n ih=>
  have hi:=(s.addr (clip 4 x) (by unfold clip;lia) (by unfold clip;lia)).1
  rw [Function.iterate_succ_apply',zAC hi]
  by_cases w:x=y
  ·subst y;exact le_max_left _ _
  apply le_max_of_le_right
  cases up
  ·exact (ih (x-1) (by simp only [Bool.false_eq_true,if_false] at d ⊢;lia)).trans (s.back x _)
  ·exact (ih (x+1) (by simp only [if_true] at d ⊢;lia)).trans (s.fwd x _)
theorem zIX {a:Axis} {f:ℤ→ ℕ} (s:a.zAI 4 f) (x y:ℤ) (ne:x≠y):
  byte g (f (clip 4 y))≤ byte (rays a g) (f (clip 4 x)):=by
 have hi:=(s.addr (clip 4 x) (by unfold clip;lia) (by unfold clip;lia)).1
 rw [rays,zAC hi]
 rcases lt_or_gt_of_ne ne with l|l
 ·apply le_max_of_le_left
  let t:=min 4 (max (-5) x)
  let z:=max (t+1) (clip 4 y)
  have eq:clip 4 x=clip 4 t∧clip 4 y=clip 4 z∧t+1≤ z∧z≤ t+1+8:=by
   unfold z t clip;lia
  rw [eq.1,eq.2.1]
  exact (zJd g s true (t+1) z 8 (by simpa using eq.2.2)).trans (s.fwd t _)
 ·apply le_max_of_le_right
  let t:=max (-4) (min 5 x)
  let z:=min (t-1) (clip 4 y)
  have eq:clip 4 x=clip 4 t∧clip 4 y=clip 4 z∧z≤ t-1∧t-1≤ z+8:=by
   unfold z t clip;lia
  rw [eq.1,eq.2.1]
  exact (zJd g s false (t-1) z 8 (by simpa using eq.2.2)).trans (s.back t _)
theorem zHU {u v w z u' v':ℤ} (d:u'=u∨v'=v) (ne:u'≠u∨v'≠v)
  (p:(u-v)%2=0) (p':(u'-v')%2=0) (q:(v'-v)%2=0):
  byte g (loc h (u'/2) (v'/2) w z)≤
  byte (zAl zAh (rays U g) (rays V g)) (loc h (u/2) (v/2) w z):=by
 rw [zAC (zGV _ _ _ _ _)]
 rcases d with rfl|rfl
 ·exact le_max_of_le_right (zIX g (sV h _ w z) _ _ (by lia))
 ·exact le_max_of_le_left (zIX g (sU h _ w z) _ _ (by lia))
end KBNK.Duel
namespace KBNK.Duel
open zAn
open zAb (moves)
structure Key where
 x:ℤ
 y:ℤ
 c:ℤ
 p:ℤ
def key (r:ℤ) (a:Cell):Key:=⟨clip r a.x,clip r a.y,a.u%2,a.w%2⟩
abbrev zAm:=Key→ ℕ
def zAq (r:ℤ) (g:zAm) (h:Bool) (a:Cell):=byte (g (key r a)) (zAJ h a)
def join (x y:ℕ):=zAl zAh x y
def pool {α:Type} (l:List α) (v:α→ ℕ):=l.foldr (fun p z=>join (v p) z) 0
def walk (r x i:ℤ) (v:ℤ→ ℕ):=
 let n:=v (clip r (x+i))
 if x=-r∧i > 0∨x=r∧i<0 then join n (v x) else n
def zEy (r:ℤ) (t:Key) (g:zAm) (i j:ℤ):=
 walk r t.x i fun x=>walk r t.y j fun y=>g {t with x,y}
def zBw (r:ℤ) (t:Key) (g:zAm):=
 let b:=g t
 join (join (rays U b) (rays V b)) (join
  (pool moves fun d=>zEy r t g d.1 d.2)
  (pool zAb.zA2 fun d=>zA2 t.p d.1 d.2 (g {t with p:=1-t.p})))
def next (r:ℤ) (t:Key) (g:zAm) (i j:ℤ):=
 let d:=i+j
 shift t.c t.p i j (zEy r {t with c:=(t.c-d)%2,p:=(t.p-d)%2} g (-i) (-j))
variable {m:ℕ} {x y i j r:ℤ} {a b:Cell} (h:Bool) (g:zAm)
theorem zGU {α:Type} {l:List α} {v:α→ ℕ} {p:α} (hi:m< zAh) (hp:p ∈ l):
  byte (v p) m≤ byte (pool l v) m:=by
 induction l with
 | nil=>cases hp
 | cons a l ih=>
  rw [pool,List.foldr_cons,join,zAC hi]
  rcases List.mem_cons.mp hp with rfl|t
  ·exact le_max_left _ _
  ·exact le_max_of_le_right (ih t)
theorem zIy (hi:m< zAh) (hr:1≤ r) (u:-1≤ i∧i≤1) (v:ℤ→ ℕ):
  byte (v (clip r (x+i))) m≤ byte (walk r (clip r x) i v) m:=by
 unfold walk
 split
 ·rw [join,zAC hi]
  have eq:clip r (x+i)=clip r (clip r x+i)∨clip r (x+i)=clip r x:=by
   unfold clip;lia
  exact eq.elim (fun e=>le_max_of_le_left (le_of_eq (by rw [e])))
   (fun e=>le_max_of_le_right (le_of_eq (by rw [e])))
 ·rw [show clip r (x+i)=clip r (clip r x+i) by unfold clip at*;lia]
theorem zFB {c p:ℤ} (hi:m< zAh) (hr:1≤ r) (u:zAb.Unit i j):
  byte (g ⟨clip r (x+i),clip r (y+j),c,p⟩) m≤
   byte (zEy r ⟨clip r x,clip r y,c,p⟩ g i j) m:=by
 unfold zAb.Unit at u
 refine (zIy (x:=y) (i:=j) hi hr (by lia)
  (fun b=>g ⟨clip r (x+i),b,c,p⟩)).trans ?_
 exact zIy (x:=x) (i:=i) hi hr (by lia)
  (fun z=>walk r (clip r y) j fun b=>g ⟨z,b,c,p⟩)
theorem zOo (hr:1≤ r) (p:a.zAM) (q:b.zAM) (ac:zBe a b):
  zAq r g h b≤ zAq r (fun t=>zBw r t g) h a:=by
 simp only [zAq]
 rw [zBw,join,zAC (zA8 h a)]
 have par:=p.2.2.2.2
 cases ac with
 | king i j mv=>
  refine le_max_of_le_right ?_
  rw [join,zAC (zA8 h a)]
  apply le_max_of_le_left
  refine le_trans ?_ (zGU (p:=(i,j)) (zA8 h a) mv)
  exact zFB (x:=a.x) (y:=a.y) (c:=a.u%2) (p:=a.w%2) g
   (zA8 h a) hr (show zAb.Unit i j from (zAb.zA1 mv).1)
 | knight i j mv=>
  refine le_max_of_le_right ?_
  rw [join,zAC (zA8 h a)]
  have k:(a.w+(i+j))%2=1-a.w%2∧-3≤ i+j∧i+j≤3∧-3≤ i-j∧i-j≤3:=by
   simp only [zAb.zA2,List.mem_cons,List.not_mem_nil,Prod.ext_iff,or_false] at mv;omega
  simp only [key,zAJ,k.1]
  apply le_max_of_le_right
  refine le_trans ?_ (zGU (p:=(i,j)) (zA8 h a) mv)
  exact zIu h _ par.1 ⟨k.2.1,k.2.2.1⟩ k.2.2.2
 | bishop u v d ne t=>
  have par':(u-v)%2=0:=q.2.2.2.2.2
  have e:u%2=a.u%2:=by omega
  simp only [key,zAJ,e]
  exact le_max_of_le_left (zHU h _ d ne par.2 par' t)
theorem zLO (hr:1≤ r) (p:a.zAM) (mv:(i,j) ∈ moves):
  zAq r g h (a.shift i j)≤ zAq r (fun t=>next r t g i j) h a:=by
 have m:zAb.Unit i j:=(zAb.zA1 mv).1
 have w:zAb.Unit (-i) (-j):=by unfold zAb.Unit at*;lia
 simp only [zAq,next]
 refine le_trans ?_ (zNp h _ p mv)
 have z:(a.u-(i+j))%2=(a.u%2-(i+j))%2∧
   (a.w-(i+j))%2=(a.w%2-(i+j))%2:=by lia
 simp only [key,Cell.shift,z.1,z.2,show a.x-i=a.x+-i by lia,show a.y-j=a.y+-j by lia]
 exact zFB g (zA8 _ _) hr w
end KBNK.Duel
namespace KBNK.Duel
open zAn
def pair (x y:ℕ):=tile 2 11583 (x+512*y)
def base (g:ℕ):=g &&& fill zAh 248
def zCl (g:ℕ):=
 let b:=base g
 let lo:=pair 255 0
 let h:=zBu zAh b (fill zAh 6)
 (join g (fill zAh 220)==fill zAh 220) &&
  (join g h==h) && ((b &&& lo)==((b >>> 9) &&& lo))
def fee (r:ℤ) (g:zAm) (h:Bool) (a:Cell):=(zAq r g h a:ℤ)-120
def cost (r:ℤ) (g:zAm) (a:Cell):=(zAq r g false a:ℤ)/8-15
variable {m x y g:ℕ} {a:Cell} {r i j:ℤ}
theorem zGk (lo:x<256) (hi:y<256) (a:Cell) (h:Bool):
  byte (pair x y) (zAJ h a)=if h then y else x:=by
 rw [pair,zEO (by decide) (by norm_num;lia) (zA8 h a)]
 have d:zAJ h a%2=h.toNat:=by unfold zAJ loc slot;cases h <;> simp <;> lia
 rw [d]
 cases h <;> simp [byte,Nat.shiftRight_eq_div_pow] <;> lia
theorem zGm (l:m< zAh):byte (base g) m=8*(byte g m/8):=by
 rw [base,zAo,zAi l (by decide)]
 have b:∀ i:Fin 256,i.val &&& 248=8*(i.val/8):=by decide+kernel
 exact b ⟨_,zCg g m⟩
theorem zFS (e:zCl g=true) (l:m< zAh):
  byte g m≤220∧byte g m≤8*(byte g m/8)+6:=by
 simp only [zCl,Bool.and_eq_true,beq_iff_eq,join] at e
 have c:=congrArg (fun z=>byte z m) e.1.1
 have d:=congrArg (fun z=>byte z m) e.1.2
 rw [zAC l,zAi l (by decide)] at c
 have z:=zCJ l (base g) (fill zAh 6)
 rw [zAi l (by decide),zGm l] at z
 rw [zAC l,zC6 z (by lia)] at d
 lia
theorem zID (e:zCl g=true) (a:Cell):
  byte g (zAJ true a)/8=byte g (zAJ false a)/8:=by
 simp only [zCl,Bool.and_eq_true,beq_iff_eq] at e
 have c:=congrArg (fun z=>byte z (zAJ false a)) e.2
 have d:zAJ false a+1=zAJ true a:=by
  unfold zAJ loc slot;simp;lia
 rw [zAo,zAo,zGk (by decide) (by decide),if_neg (by decide),
  Axis.zA7,Axis.zA7,show 9=9*1 by rfl,zCu,d,
  zGm (zA8 _ _),zGm (zA8 _ _)] at c
 lia
theorem zMC {t:zAm} (e:zCl (t (key r a))=true):
  -15≤ cost r t a∧∀ h,8*cost r t a≤ fee r t h a∧fee r t h a≤8*cost r t a+6:=by
 unfold cost fee zAq
 refine ⟨by lia,fun h=> ?_⟩
 have:=(zFS e (zA8 h a)).2
 have eq:=zID e a
 cases h <;> lia
def zDB (n g z:ℕ):=
 let lo:=fill n 17
 let b:=zAY n g (fill n 220)
 let c:=zBu n b z
 diff n (zAl n c lo) lo
theorem zKK {n v z:ℕ} (hi:m< n) (le:v≤ byte g m) (cap:v≤220)
  (zAA:byte z m≤34):v+byte z m≤ byte (zDB n g z) m+17:=by
 have e:=zCJ hi (zAY n g (fill n 220)) z
 rw [zBL hi,zAi hi (by decide)] at e
 simp only [zDB]
 rw [← low (diff _ _ _),zFp hi,zAC hi,zC6 e (by lia),zAi hi (by decide)]
 lia
def zAs (i j:ℤ) (g:ℕ):=
 let d:=17+8*(i-j)
 zDB zAh g (pair (d-j).toNat (d+j).toNat)
theorem zKk (a:Cell) (h:Bool) (u:zAb.Unit i j) (v:ℕ)
  (le:v≤ byte g (zAJ h a)) (cap:v≤220):
  8*(i-j)+(v:ℤ)+(if h then j else -j)≤ byte (zAs i j g) (zAJ h a):=by
 let d:=17+8*(i-j)
 have b:0≤ d-j∧d-j≤34∧0≤ d+j∧d+j≤34:=by
  unfold zAb.Unit at u;unfold d;lia
 have e:=zGk (x:=(d-j).toNat) (y:=(d+j).toNat) (by lia) (by lia) a h
 have k:=zKK (z:=pair (d-j).toNat (d+j).toNat) (zA8 h a) le cap
  (by rw [e];split <;> lia)
 rw [e] at k
 change _≤(byte (zDB zAh g (pair (d-j).toNat (d+j).toNat)) (zAJ h a):ℤ)
 split_ifs at k ⊢ <;> lia
end KBNK.Duel
namespace KBNK.Duel
open zAn
open zAb (P moves)
structure zBQ where
 live:zAm
 zCo:zAm
 wall:P→ zAm
 keep:P→ zAm
namespace zBQ
def one (d:zBQ) (r:ℤ) (g:zAm) (t:Key) (p:P):=
 d.wall p t ||| (d.keep p t &&& zAs p.1 p.2 (next r t g p.1 p.2))
def post (d:zBQ) (r:ℤ) (g:zAm) (t:Key):=
 d.live t &&& moves.foldr (fun p a=>zAY zAh (d.one r g t p) a) (fill zAh 255)
def zDm (d:zBQ) (r:ℤ) (g:zAm) (t:Key):=
 d.live t &&& zAY zAh (d.zCo t) (zBw r t (d.post r g))
def zF9 (d:zBQ) (r:ℤ) (g:zAm) (t:Key):=
 zCl (g t) && (join (g t) (d.zDm r g t)==g t)
structure zEX (d:zBQ) (r:ℤ) (exit:Cell→ ℤ→ Prop):Prop where
 live:∀ a,a.zAM→ ∀ h,zAq r d.live h a=255
 zCo:∀ a,a.zAM→ ∀ h,∀ p:ℤ,p≤220→
  (zAq r d.zCo h a:ℤ)≤ p→ exit a (p/8-15)
 wall:∀ a,a.zAM→ ∀ i j,(i,j) ∈ moves→ ∀ h,zAq r (d.wall (i,j)) h a<255→
  (a.shift i j).Safe
 keep:∀ a,a.zAM→ ∀ i j,(i,j) ∈ moves→ ∀ h,¬(a.shift i j).Take→
  zAq r (d.keep (i,j)) h a=255
variable {m:ℕ} {d:zBQ} {r:ℤ} {a b:Cell} {g:zAm} {exit:Cell→ ℤ→ Prop}
theorem zOs {n pad:ℕ} (top:byte pad m=255) {l:List P} {v:P→ ℕ} (hi:m< n)
  (lt:byte (l.foldr (fun p z=>zAY n (v p) z) pad) m<255):
  ∃ p ∈ l,byte (v p) m≤ byte (l.foldr (fun p z=>zAY n (v p) z) pad) m:=by
 induction l with
 | nil=>rw [List.foldr_nil,top] at lt;exact (lt_irrefl _ lt).elim
 | cons p l ih=>
  simp only [List.foldr_cons,zBL hi] at lt ⊢
  by_cases h:byte (v p) m≤ byte (l.foldr (fun q z=>zAY n (v q) z) pad) m
  ·exact ⟨p,List.mem_cons_self,le_min le_rfl h⟩
  obtain ⟨q,mem,b⟩:=ih (by lia)
  exact ⟨q,List.mem_cons_of_mem _ mem,by lia⟩
theorem zLd (ok:d.zEX r exit) (hr:1≤ r)
  (reg:∀ t:Cell,zCl (g (key r t))=true)
  (l:b.zAM) (h:Bool) (p:zAq r (d.post r g) h b≤ zAq r g h a):
  ∃ i j,(i,j) ∈ moves∧(b.shift i j).Safe∧
   ((b.shift i j).Take∨
    8*(i-j)+fee r g h (b.shift i j)+(if h then j else -j)≤ fee r g h a):=by
 have hi:=zA8 h b
 have hold:byte (d.live (key r b)) (zAJ h b)=255:=ok.live b l h
 have cap:=(zFS (reg a) (zA8 h a)).1
 unfold zAq post at p
 rw [zAo,hold,Nat.and_comm,Axis.zA7] at p
 obtain ⟨⟨i,j⟩,mv,c⟩:=zOs (v:=d.one r g (key r b)) (l:=moves) (zAi hi (by decide:255<256)) hi (lt_of_le_of_lt p (cap.trans_lt (by decide)))
 have le:=c.trans p
 simp only [one,zAF,zAo] at le
 have w:zAq r (d.wall (i,j)) h b<255:=by
  exact lt_of_le_of_lt (Nat.left_le_or.trans le) (cap.trans_lt (by decide))
 refine ⟨i,j,mv,ok.wall b l i j mv h w,or_iff_not_imp_left.mpr fun ne=> ?_⟩
 have k:byte (d.keep (i,j) (key r b)) (zAJ h b)=255:=ok.keep b l i j mv h ne
 rw [k,Nat.and_comm,Axis.zA7] at le
 have e:=zKk b h (show zAb.Unit i j from (zAb.zA1 mv).1) _
  (zLO h g hr l mv) (zFS (reg _) (zA8 h (b.shift i j))).1
 have m:=Nat.right_le_or.trans le
 simp only [fee,zAq] at e m ⊢;lia
theorem bound (ok:d.zEX r exit) (l:a.zAM) (h:Bool)
  (v:d.zF9 r g (key r a)=true):
  min (zAq r d.zCo h a) (zAq r (fun t=>zBw r t (d.post r g)) h a)≤ zAq r g h a:=by
 have hi:=zA8 h a
 simp only [zF9,Bool.and_eq_true,beq_iff_eq] at v
 have e:=congrArg (fun x=>byte x (zAJ h a)) v.2
 have hold:byte (d.live (key r a)) (zAJ h a)=255:=ok.live a l h
 rw [join,zAC hi,zDm,zAo,hold,Nat.and_comm,Axis.zA7,zBL hi] at e
 exact (le_max_right _ _).trans e.le
def book (r:ℤ) (g:zAm) (exit:Cell→ ℤ→ Prop):Book:=
 ⟨cost r g,fee r g,exit⟩
theorem zNy (ok:d.zEX r exit) (hr:1≤ r)
  (zES:∀ t:Cell,d.zF9 r g (key r t)=true):
  (book r g exit).zAV:=by
 have reg (t:Cell):zCl (g (key r t))=true:=by
  have e:=zES t
  simp only [zF9,Bool.and_eq_true] at e
  exact e.1
 refine ⟨fun s _=>zMC (reg s),?_⟩
 intro s l
 by_cases z:exit s (cost r g s)
 ·exact .inl z
 right
 intro t ac q h
 apply zLd ok hr reg q h
 apply (zOo h (d.post r g) hr l q ac).trans
 rcases min_le_iff.mp (bound ok l h (zES s)) with x|x
 ·exfalso
  have m:=ok.zCo s l h (zAq r g h s) (by
   exact_mod_cast (zFS (reg s) (zA8 h s)).1) (by exact_mod_cast x)
  apply z
  cases h
  ·exact m
  ·have k:=zID (reg s) s
   have u:(zAq r g true s:ℤ)/8=(zAq r g false s:ℤ)/8:=by unfold zAq;lia
   rw [u] at m
   exact m
 ·exact x
end zBQ
end KBNK.Duel
namespace KBNK.Duel
open zAn
open zAb (mark zAG zCQ)
open scoped Classical
def zAB (a:Axis) (c:ℤ) (test:ℤ→ Bool):=
 (List.range a.size).foldr (fun (i:ℕ) m=>
  (if test (2*((i:ℤ)-(a.size/2:ℕ))+c) then a.mask i else 0) ||| m) 0
def eqn (a:Axis) (c d:ℤ):=zAB a c fun z=>z==d
def past (a:Axis) (c d t:ℤ):=zAB a c fun z=>
 decide (z< d∧d< t∨t< d∧d< z)
structure zBH (a:Axis) (m:ℕ) (c x:ℤ):Prop where
 hi:m< a.count
 zBx:c=x%2
 radius:4≤ a.size/2
 code:a.zAt m=(clip (a.size/2:ℕ) (x/2)+(a.size/2:ℕ)).toNat
variable {a:Axis} {m:ℕ} {c x d t:ℤ} {s:Cell}
theorem zBH.read (q:zBH a m c x) (f:ℤ→ Bool):
  byte (zAB a c f) m=mark (f (2*clip (a.size/2:ℕ) (x/2)+c)):=by
 have lm:a.zAt m< a.size:=by
  have:=q.radius
  exact Nat.mod_lt _ (by lia)
 unfold zAB
 rw [zCQ _ (fun (i:ℕ)=>f (2*((i:ℤ)-(a.size/2:ℕ))+c)=true∧a.zAt m=i) (by
  intro i hi
  rw [List.mem_range] at hi
  split
  ·rename_i h
   rw [zAG q.hi hi];simp only [h,true_and]
  ·simp_all [mark,byte])]
 congr 1
 have b:(a.zAt m:ℤ)- (a.size/2:ℕ)=clip (a.size/2:ℕ) (x/2):=by
  rw [q.code];unfold clip;lia
 apply propext
 constructor
 ·rintro ⟨i,_,u,rfl⟩
  rwa [b] at u
 ·exact fun k=>⟨_,List.mem_range.mpr lm,by rwa [b],rfl⟩
theorem zBH.eqn (q:zBH a m c x) (b:-6≤ d∧d≤6):
  byte (Duel.eqn a c d) m=mark (x=d):=by
 rw [Duel.eqn,q.read]
 simp only [beq_iff_eq]
 congr 1
 have:=q.radius
 rw [q.zBx]
 apply propext
 unfold clip;lia
theorem zBH.past (q:zBH a m c x) (b:-5≤ d∧d≤5):
  byte (Duel.past a c d t) m=mark (zBz x d t):=by
 rw [Duel.past,q.read]
 simp only [decide_eq_true_eq]
 congr 1
 have:=q.radius
 rw [q.zBx]
 apply propext
 unfold clip zBz;lia
variable (h:Bool) (r:ℤ)
theorem seeU (s:Cell):zBH U (zAJ h s) (key r s).c s.u:=
 ⟨zA8 _ _,rfl,by decide,((sU h (s.v/2) (s.w/2) (s.z/2)).addr _
  (zAb.zAf 4 (s.u/2) (by decide)).1 (zAb.zAf 4 (s.u/2) (by decide)).2).2⟩
theorem seeV (p:s.zAM):zBH V (zAJ h s) (key r s).c s.v:=
 ⟨zA8 _ _,by have:=p.2.2.2.2.2;simp only [key];lia,by decide,
  ((sV h (s.u/2) (s.w/2) (s.z/2)).addr _
  (zAb.zAf 4 (s.v/2) (by decide)).1 (zAb.zAf 4 (s.v/2) (by decide)).2).2⟩
theorem seeW (s:Cell):zBH W (zAJ h s) (key r s).p s.w:=
 ⟨zA8 _ _,rfl,by decide,((sW h (s.u/2) (s.v/2) (s.z/2)).addr _
  (zAb.zAf 6 (s.w/2) (by decide)).1 (zAb.zAf 6 (s.w/2) (by decide)).2).2⟩
theorem seeZ (p:s.zAM):zBH Z (zAJ h s) (key r s).p s.z:=
 ⟨zA8 _ _,by have:=p.2.2.2.2.1;simp only [key];lia,by decide,
  ((sZ h (s.u/2) (s.v/2) (s.w/2)).addr _
  (zAb.zAf 5 (s.z/2) (by decide)).1 (zAb.zAf 5 (s.z/2) (by decide)).2).2⟩
end KBNK.Duel
namespace KBNK.Duel
open zAn
open zAb (mark zAT zBi zCE)
def inv (g:ℕ):=fill zAh 255 ^^^ g
def bishop (k:Key) (u v:ℤ):=eqn U k.c u &&& eqn V k.c v
def knight (k:Key) (w z:ℤ):=eqn W k.p w &&& eqn Z k.p z
def zDZ (r:ℤ) (k:Key):=
 if |k.x|< r∧ |k.y|< r∧ |k.x+k.y|≤5∧ |k.x-k.y|≤5
 then bishop k (k.x+k.y) (k.x-k.y) else 0
def live (r:ℤ) (k:Key):=
 if |k.x|≤1∧ |k.y|≤1 then 0
 else inv (bishop k 0 0 ||| knight k 0 0 ||| zDZ r k)
def keep (p:zAb.P) (k:Key):=
 inv (bishop k (p.1+p.2) (p.1-p.2) ||| knight k (p.1+p.2) (p.1-p.2))
variable {s:Cell} {r i j:ℤ} (h:Bool)
theorem atB (p:s.zAM) (r:ℤ) (x:-6≤ i∧i≤6) (y:-6≤ j∧j≤6):
  byte (bishop (key r s) i j) (zAJ h s)=mark (s.u=i∧s.v=j):=by
 rw [bishop,zAo,(seeU h r s).eqn x,(seeV h r p).eqn y,zBi]
theorem atN (p:s.zAM) (r:ℤ) (x:-6≤ i∧i≤6) (y:-6≤ j∧j≤6):
  byte (knight (key r s) i j) (zAJ h s)=mark (s.w=i∧s.z=j):=by
 rw [knight,zAo,(seeW h r s).eqn x,(seeZ h r p).eqn y,zBi]
theorem zKx (p:s.zAM):
  byte (zDZ r (key r s)) (zAJ h s)=0:=by
 rw [zDZ]
 split
 ·rename_i b
  simp only [key,abs_eq_max_neg] at b
  have x:clip r s.x=s.x:=by unfold clip at*;lia
  have y:clip r s.y=s.y:=by unfold clip at*;lia
  have u:(key r s).x=s.x:=x
  have v:(key r s).y=s.y:=y
  have:=p.2.2.2.1
  rw [u,v,atB h p r (by lia) (by lia),mark,if_neg (by lia)]
 ·simp [byte]
theorem zCb (p:s.zAM) (hr:3≤ r):zAq r (live r) h s=255:=by
 have k:=p.1
 have b:=p.2.1
 have n:=p.2.2.1
 have safe:¬(|(key r s).x|≤1∧ |(key r s).y|≤1):=by
  simp only [zAg.Free,key,clip,abs_eq_max_neg] at k ⊢;lia
 rw [zAq,live,if_neg safe,inv,zBB,zAi (zA8 h s) (by decide),zAF,zAF,
  zKx h p,atB h p r (by decide) (by decide),atN h p r (by decide) (by decide),zAT,
  mark,if_neg (by lia)]
 rfl
theorem zLq (p:s.zAM) (r:ℤ) (m:zAb.Unit i j) (nt:¬(s.shift i j).Take):
  zAq r (keep (i,j)) h s=255:=by
 unfold zAb.Unit at m
 simp only [Cell.Take,Cell.shift] at nt
 simp only [zAq,keep,inv]
 rw [zBB,zAi (zA8 h s) (by decide),zAF,atB h p r (by lia) (by lia),
  atN h p r (by lia) (by lia),zAT,mark,if_neg (by lia)]
 rfl
end KBNK.Duel
namespace KBNK.Duel
open zAn
open zAb (mark zAT zBi zCE zCQ)
def zDW (a:Axis) (p d e:ℤ):=eqn a p (d-e) ||| eqn a p (d+e)
def zHn (k:Key) (u v:ℤ):=
 (zDW W k.p u 1 &&& zDW Z k.p v 3) ||| (zDW W k.p u 3 &&& zDW Z k.p v 1)
def zGn (b n:Axis) (k:Key) (t:ℤ):=
 (List.range 11).foldr (fun (i:ℕ) m=>
  let d:=(i:ℤ)-5
  ((eqn n k.p d) &&& past b k.c d t) ||| m) 0
def beam (a b w z:Axis) (k:Key) (u v:ℤ):=
 eqn a k.c u &&& inv (eqn b k.c v ||| (eqn w k.p u &&& zGn b z k v))
def zGl (c q i j:ℤ):=
 let k:Key:=⟨0,0,c,q⟩
 let u:=i+j
 let v:=i-j
 zHn k u v ||| beam U V W Z k u v ||| beam V U Z W k v u
def zG0:=(List.range 36).map fun n=>
 zGl (n/18:ℕ) (n/9%2:ℕ) ((n/3%3:ℕ)-1) ((n%3:ℕ)-1)
set_option maxHeartbeats 10000000 in
def zJf:List ℕ:=eval% zG0
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
theorem zNm:zJf=zG0:=by decide+kernel
def zHd (c q i j:ℤ):=
 zJf[(18*c+9*q+3*(i+1)+j+1).toNat]?.getD 0
theorem zNl (c q i j:ℤ) (a:0≤ c∧c≤1) (b:0≤ q∧q≤1)
  (d:-1≤ i∧i≤1) (e:-1≤ j∧j≤1):
  zHd c q i j=zGl c q i j:=by
 let n:=(18*c+9*q+3*(i+1)+j+1).toNat
 have h:n<(List.range 36).length:=by rw [List.length_range];lia
 rw [zHd,zNm,zG0,List.getElem?_map,List.getElem?_eq_getElem h,List.getElem_range]
 change zGl (n/18:ℕ) (n/9%2:ℕ) ((n/3%3:ℕ)-1) ((n%3:ℕ)-1)=_
 congr 1 <;> lia
def wall (p:zAb.P) (k:Key):=
 if |k.x-p.1|≤1∧ |k.y-p.2|≤1 then fill zAh 255 else
  zHd k.c k.p p.1 p.2
variable {m:ℕ} {u v i j r c y:ℤ} {a b w z:Axis} {s:Cell} {k:Key}
theorem zFq (e:zBH a m c y) (l:-2≤ u∧u≤2) (t:1≤ v∧v≤3):
  byte (zDW a c u v) m=mark (|y-u|=v):=by
 rw [zDW,zAF,e.eqn (by lia),e.eqn (by lia),zAT]
 congr 1;apply propext;rw [abs_eq_max_neg];lia
theorem pin {x:ℤ} (b0:zBH b m k.c x) (z0:zBH z m k.p y):
  byte (zGn b z k v) m=mark (y ∈ Set.Icc (-5) 5∧zBz x y v):=by
 unfold zGn
 rw [zCQ _ (fun i:ℕ=>y=(i:ℤ)-5∧zBz x ((i:ℤ)-5) v) (by
  intro i e
  rw [List.mem_range] at e
  rw [zAo,z0.eqn (by lia),b0.past (by lia),zBi])]
 congr 1
 apply propext
 simp only [List.mem_range,Set.mem_Icc]
 constructor
 ·rintro ⟨i,e,rfl,h⟩;exact ⟨by lia,h⟩
 ·rintro ⟨e,h⟩
  exact ⟨(y+5).toNat,by lia,by lia,by rwa [show ((y+5).toNat:ℤ)-5=y by lia]⟩
theorem zHR {x i' j':ℤ} (hi:m< zAh)
  (a0:zBH a m k.c x) (b0:zBH b m k.c y)
  (w0:zBH w m k.p i') (z0:zBH z m k.p j')
  (l:-2≤ u∧u≤2) (h:-2≤ v∧v≤2):
  byte (beam a b w z k u v) m=
   mark (x=u∧¬ (y=v∨(i'=u∧j' ∈ Set.Icc (-5) 5∧zBz y j' v))):=by
 rw [beam,zAo,inv,zBB,zAi hi (by decide),zAF,zAo,
  a0.eqn (by lia),b0.eqn (by lia),w0.eqn (by lia),pin b0 z0,zBi,zAT,zCE,zBi]
theorem zJ4 (h:Bool) (hr:3≤ r) (p:s.zAM) (m:zAb.Unit i j)
  (e:zAq r (wall (i,j)) h s<255):(s.shift i j).Safe:=by
 have hi:=zA8 h s
 unfold zAb.Unit at m
 have a:=seeU h r s
 have b:=seeV h r p
 have w:=seeW h r s
 have z:=seeZ h r p
 simp only [zAq,wall] at e
 split at e
 ·rw [zAi hi (by decide)] at e;lia
 rename_i sep
 rw [zNl _ _ _ _ (by simp only [key];lia) (by simp only [key];lia)
  (by lia) (by lia)] at e
 change byte (zHn (key r s) (i+j) (i-j) |||
  beam U V W Z (key r s) (i+j) (i-j) ||| beam V U Z W (key r s) (i-j) (i+j)) _<255 at e
 rw [zAF,zAF,zHn,zAF,zAo,zAo,
  zFq w (by lia) (by decide),zFq z (by lia) (by decide),
  zFq w (by lia) (by decide),zFq z (by lia) (by decide),
  zHR hi a b w z (by lia) (by lia),zHR hi b a z w (by lia) (by lia),
  zBi,zBi,zAT,zAT,zAT,mark] at e
 split at e
 ·lia
 rename_i bad
 clear a b w z p hi e
 rw [not_or,not_or] at bad
 refine ⟨?_,?_,?_,?_⟩
 ·clear bad
  simp only [key,Cell.shift,zAg.Free,clip,abs_eq_max_neg] at sep ⊢;lia
 ·simp only [Cell.shift,jump,sub_zero];exact bad.1.1
 ·have:=bad.1.2
  clear bad
  simp only [Cell.shift,zBz,Set.mem_Icc] at this ⊢
  lia
 ·have:=bad.2
  clear bad
  simp only [Cell.shift,zBz,Set.mem_Icc] at this ⊢
  lia
end KBNK.Duel
namespace KBNK.zAa
open zAg (Node)
variable {N:ℕ} (f:zAa N) {s:Node N} {e:ℤ} {m r:ℕ}
theorem zOf (hn:2≤ N) (win:matesWithin (m+1) s.pos)
  (zCh:(s.v f+e)%2=1) (lead:s.x f+max 0 e≤ -2)
  (far:s.w f≤ -9) (room:f.Room s.pos.blackKing)
  (bad:¬ (e≤0∧e%2=0)):
  ∃ t:Node N,matesWithin m t.pos∧f.Near s.pos.blackKing t.pos.blackKing 1∧
   |f.u s.knight t.knight|≤3∧ |f.v s.knight t.knight|≤3∧
   let d:=e+f.v s.pos.blackKing t.pos.blackKing
   (t.v f+d)%2=1∧t.x f+max 0 d≤ -2∧max 0 d+d%2< max 0 e+e%2∧min 0 e≤ d:=by
 obtain ⟨i,j,mv,one,zB4⟩:∃ i j:ℤ,(i,j) ∈ zAb.moves∧zAb.Unit i j∧
   (i=1∧j=0∧e<0∧e%2=1∨i=0∧j=1∧e > 0∧e%2=1∨
    i=-1∧j=1∧e ≥ 2∧e%2=0):=by
  by_cases z:e<0
  ·exact ⟨1,0,by decide,by unfold zAb.Unit;decide,by lia⟩
  by_cases h:e%2=1
  ·exact ⟨0,1,by decide,by unfold zAb.Unit;decide,by lia⟩
  exact ⟨-1,1,by decide,by unfold zAb.Unit;decide,by lia⟩
 apply zCB hn win
 intro q w all _
 obtain ⟨b,k,_,hb,hk,act,_,wk,_⟩:=f.act w s.hb s.hk
 obtain ⟨_,hi,kk,sm,df⟩:=f.zFz w s.hk hk
 obtain ⟨z,ex,ey⟩:=room i j one
 have zBx:(f.v z b)%2=1:=by
  unfold Node.v v dx dy at zCh
  have:=(f.zCh (l:=f.x s.pos.blackKing-f.y s.pos.blackKing-e)
   act (by lia)).1
  unfold v dx dy
  lia
 unfold Node.x dx at lead
 have legal:=zAg.zEz f w.1 hb hk
  (by rw [w.2.1];simp only [Node.w,u,dx,dy,abs_eq_max_neg] at sm far ⊢;lia)
  mv (by rw [w.2.1];exact ex) (by rw [w.2.1];exact ey)
  (by rw [w.2.1];unfold zAg.Free dx dy;rw [abs_eq_max_neg];lia)
  (by rw [w.2.1];simp only [u,v,dx,dy] at zBx ⊢;lia)
 obtain ⟨ns,wz⟩:=all _ legal
 have bn:b≠z:=by rintro rfl;simp [v,dx,dy] at zBx
 have kn:k≠z:=by
  rintro rfl
  exact ns (.inr (by simp [zAk,hk]))
 let t:Node N:=⟨zAk q z,b,k,by simp [zAk,hb,bn],by simp [zAk,hk,kn],
  0,0,(by unfold zAg.Fits;decide),legal.1⟩
 refine ⟨t,wz,?_,by change |f.u s.knight k|≤ _;lia,
  by change |f.v s.knight k|≤ _;lia,?_⟩
 ·simp only [Near,t,zAk,dx,dy,abs_eq_max_neg];lia
 ·simp only [t,Node.v,Node.x,zAk,v,dx,dy] at zBx ⊢
  lia
theorem trim (hn:2≤ N) (win:matesWithin m s.pos)
  (zCh:(s.v f+e)%2=1) (lead:s.x f+max 0 e≤ -2)
  (time:max 0 e+e%2≤ r) (far:s.w f≤ -9-5*r) (room:f.zAN s r):
  ∃ t:Node N,∃ j≤ m,matesWithin j t.pos∧f.Near s.pos.blackKing t.pos.blackKing r∧
   |f.u s.knight t.knight|≤3*r∧ |f.v s.knight t.knight|≤3*r∧
   f.Hue t 0∧t.x f≤ -2∧min 0 e≤ e+f.v s.pos.blackKing t.pos.blackKing∧
   e+f.v s.pos.blackKing t.pos.blackKing≤0:=by
 induction r generalizing m s e
 all_goals
  by_cases z:e≤0∧e%2=0
  ·refine ⟨s,m,le_rfl,win,?_⟩
   simp only [Near,Hue,u,v,dx,dy,abs_eq_max_neg];lia
 ·lia
 ·rename_i r ih
  cases m with
  | zero=>exact False.elim win
  | succ m=>
   obtain ⟨t,w,near,a,b,c,h,d,p⟩:=f.zOf hn win zCh lead (by lia)
    (room _ (by simp [Near,dx,dy];lia)) z
   have next:∀ u,f.Near t.pos.blackKing u r→ f.Near s.pos.blackKing u (r+1):=by
    intro u k
    simp only [Near,dx,dy,abs_eq_max_neg] at k near ⊢;lia
   obtain ⟨u,j,l,wj,loc,a',b',c',h',v',z'⟩:=
    ih w c h (by lia) (by
     simp only [Node.w,u,Near,dx,dy,abs_eq_max_neg] at far near a ⊢
     lia) (fun _ k=>room _ (next _ k))
   refine ⟨u,j,by lia,wj,next _ loc,?_,?_,c',h',?_⟩
   ·simp only [zAa.u,dx,dy,abs_eq_max_neg] at a a' ⊢;lia
   ·simp only [v,dx,dy,abs_eq_max_neg] at b b' ⊢;lia
   ·simp only [v,dx,dy] at p v' z' ⊢;lia
structure zB6 (s t:Node N) (L e C:ℤ):Prop where
 hue:f.Hue t 0
 lead:t.x f≤ -2
 lag:t.w f≤ -12
 loss:-8≤ e+f.v s.pos.blackKing t.pos.blackKing∧e+f.v s.pos.blackKing t.pos.blackKing≤0
 place: |f.dx s.pos.blackKing t.pos.blackKing-L|≤8
 sum: |f.u s.knight t.knight|≤724+18*C
 diff: |f.v s.knight t.knight|≤724+18*C
theorem dash {L C:ℤ} (hn:2≤ N) (win:matesWithin m s.pos)
  (gate:f.Gate s e) (len:13≤ L) (lane:f.Lane s (L+9))
  (past:s.w f+800+18*C≤2*L):
  ∃ t:Node N,∃ j≤ m,L≤ m-j∧matesWithin j t.pos∧
   (f.zB6 s t L e C∨(t.x f≤ -C∧f.zDN s t e L)):=by
 obtain ⟨t,j,h,l,w,arr⟩:=f.zEK hn win gate len (fun z a b=>lane z a (by lia))
 by_cases endNow:t.x f≤ -C
 ·exact ⟨t,j,h,l,w,.inr ⟨endNow,arr⟩⟩
 obtain ⟨x,⟨d1,d2⟩,⟨e1,e2⟩,hue,⟨k1,k2⟩,_,sm,df⟩:=arr
 have lag:t.w f≤ -60:=by
  simp only [Node.w,u,v,dx,dy,abs_eq_max_neg] at past x sm e1 e2 ⊢
  lia
 have rm:f.zAN t 8:=by
  intro z a
  simp only [Near,dx,dy,v,abs_eq_max_neg] at x a e1 e2
  apply lane <;> simp only [v,dx,dy,abs_eq_max_neg] <;> lia
 obtain ⟨q,i,b,wq,near,a1,a2,hq,kq,low,up⟩:=f.trim hn w hue (by lia)
  (by lia) (by lia) rm
 refine ⟨q,i,by lia,by lia,wq,.inl ⟨hq,kq,?_,?_,?_,?_,?_⟩⟩
 ·simp only [Node.w,u,Near,dx,dy,abs_eq_max_neg] at near a1 lag ⊢
  lia
 ·simp only [v,dx,dy] at low up e1 ⊢
  lia
 ·simp only [Near,dx,dy,abs_eq_max_neg] at near x ⊢
  lia
 ·simp only [u,dx,dy,abs_eq_max_neg] at sm a1 ⊢
  lia
 ·simp only [v,dx,dy,abs_eq_max_neg] at df a2 ⊢
  lia
end KBNK.zAa
namespace KBNK.Duel
open zAg (Node)
open zAb (zBO cell)
variable {N:ℕ} (f:zAa N) {s:Node N}
def back:zAa N:=(zAe.zAu f .south).flip
def away:zAa N:=(zAe.zAu f .west).flip
def Cell.back (a:Cell):Cell:=⟨-a.y,-a.x,-a.u,a.v,-a.w,a.z⟩
def Cell.away (a:Cell):Cell:=⟨-a.x,-a.y,-a.u,-a.v,-a.w,-a.z⟩
theorem zJ2:view (back f) s=(view f s).back:=by
 simp only [view,Cell.back,Node.x,Node.y,Node.u,Node.v,Node.w,zAa.u,zAa.v,zAa.dx,zAa.dy,
  back,zAe.zAu,zAe.Way.a,zAe.Way.b,zAa.flip,Cell.mk.injEq];lia
theorem zHJ:view (away f) s=(view f s).away:=by
 simp only [view,Cell.away,Node.x,Node.y,Node.u,Node.v,Node.w,zAa.u,zAa.v,zAa.dx,zAa.dy,
  away,zAe.zAu,zAe.Way.a,zAe.Way.b,zAa.flip,Cell.mk.injEq];lia
def Cell.Gate (a:Cell):=
 a.v%2=1∧a.w≤10∧
 (zAn.byte zBO (cell a.u a.v ((a.w+a.z)/2) ((a.w-a.z)/2) 0):ℤ)≤ -6*a.x
def Cell.Run (a:Cell):=a.Gate∨(a.v%2=1∧a.x≤ -2∧a.w≤ -9)
def Cell.Exit (two:Bool) (a:Cell) (p:ℤ):=
 (0≤ p∧a.Run)∨(two=true∧((0≤ p∧a.back.Run)∨a.away.Gate∨a.back.away.Gate))
theorem zEQ (a:(view f s).Gate):f.Gate s 0∧s.w f≤10:=by
 obtain ⟨par,up,h⟩:=a
 refine ⟨f.zEv (by decide) (by rw [add_zero];exact par) ?_,up⟩
 let o:=s.pos.blackKing
 have d:((view f s).w+(view f s).z)/2=f.dx o s.knight∧
   ((view f s).w-(view f s).z)/2=f.dy o s.knight:=by
  simp only [view,Node.w,zAa.u,zAa.v,o];lia
 rw [d.1,d.2] at h
 exact h
def zDQ (s:Node N):=
 (f.Gate s 0∧s.w f≤10)∨(f.Hue s 0∧s.x f≤ -2∧s.w f≤ -9)
theorem run (a:(view f s).Run):zDQ f s:=
 a.imp (zEQ f) (fun h=>⟨⟨le_rfl,by decide,by rw [add_zero];exact h.1⟩,h.2⟩)
theorem zCP {p:ℤ} {two:Bool} (a:Cell.Exit two (view f s) p):
  (0≤ p∧zDQ f s)∨(two=true∧((0≤ p∧zDQ (back f) s)∨
  (away f).Gate s 0∨(away (back f)).Gate s 0)):=by
 unfold Cell.Exit at a
 rw [← zJ2,← zHJ,← zHJ] at a
 exact a.imp (And.imp_right (run f)) (And.imp_right
  (Or.imp (And.imp_right (run _)) (Or.imp (fun h=>(zEQ _ h).1) (fun h=>(zEQ _ h).1))))
variable {m L:ℕ} {C:ℤ}
def Gone {s:Node N} (t:Node N) (C:ℤ) (L:ℕ):=
 (t.x f≤ -C∧f.v s.pos.blackKing t.pos.blackKing≤8)∨
 (f.Hue t 0∧t.x f≤ -2∧t.w f≤ -(L:ℤ)∧f.v s.pos.blackKing t.pos.blackKing≤0)
theorem finish (hn:2≤ N) (win:matesWithin m s.pos) (len:1000+18*C≤ L)
  (pos:0≤ C) (room:f.zAN s (L+50))
  (zBN:f.Gate s 0) (sum:s.w f≤10):
  ∃ t:Node N,∃ j< m,matesWithin j t.pos∧f.Near s.pos.blackKing t.pos.blackKing (L+20)∧
   -8≤ f.v s.pos.blackKing t.pos.blackKing∧Gone (s:=s) f t C L:=by
 have lane:f.Lane s (L+9):=by
  intro z a b d
  apply room
  simp only [zAa.Near,zAa.v,abs_eq_max_neg] at d ⊢
  lia
 obtain ⟨t,j,k,u,w,h⟩:=f.dash (C:=C) hn win zBN (by lia) lane (by lia)
 refine ⟨t,j,by lia,w,?_⟩
 rcases h with ⟨col,ld,_,a,b,g,_⟩|⟨big,h⟩
 ·have behind:t.w f≤ -(L:ℤ):=by
   simp only [Node.w,zAa.u,zAa.v,zAa.dx,zAa.dy,abs_eq_max_neg] at sum a b g ⊢
   lia
  refine ⟨?_,by lia,.inr ⟨col,ld,behind,by lia⟩⟩
  simp only [zAa.Near,zAa.v,abs_eq_max_neg] at a b ⊢;lia
 ·have x:=h.east
  have y:=h.shift
  refine ⟨?_,by lia,.inl ⟨big,by lia⟩⟩
  simp only [zAa.Near,zAa.v,abs_eq_max_neg] at x y ⊢;lia
theorem zGB (hn:2≤ N) (win:matesWithin m s.pos) (len:1000+18*C≤ L)
  (pos:0≤ C) (room:f.zAN s (2*L+50)) (zBN:zDQ f s):
  ∃ t:Node N,∃ j< m,matesWithin j t.pos∧f.Near s.pos.blackKing t.pos.blackKing (2*L+20)∧
   -8≤ f.v s.pos.blackKing t.pos.blackKing∧Gone (s:=s) f t C L:=by
 have go:∀ u:Node N,∀ k≤ m,matesWithin k u.pos→
   f.Near s.pos.blackKing u.pos.blackKing L→ f.v s.pos.blackKing u.pos.blackKing=0→
   f.Gate u 0→ u.w f≤10→
    ∃ t:Node N,∃ j< m,matesWithin j t.pos∧f.Near s.pos.blackKing t.pos.blackKing (2*L+20)∧
     -8≤ f.v s.pos.blackKing t.pos.blackKing∧Gone (s:=s) f t C L:=by
  intro u k lk wk near zAq gate sum
  have rm:f.zAN u (L+50):=by
   intro z h
   apply room
   simp only [zAa.Near,zAa.dx,zAa.dy,abs_eq_max_neg] at h near ⊢;lia
  obtain ⟨t,j,hj,wj,loc,lo,g⟩:=finish f hn wk len pos rm gate sum
  have eq:f.v s.pos.blackKing t.pos.blackKing=f.v u.pos.blackKing t.pos.blackKing:=by
   simp only [zAa.v,zAa.dx,zAa.dy] at zAq ⊢;lia
  refine ⟨t,j,by lia,wj,?_,by rw [eq];exact lo,?_⟩
  ·simp only [zAa.Near,zAa.dx,zAa.dy,abs_eq_max_neg] at loc near ⊢;lia
  ·unfold Gone;rw [eq];exact g
 rcases zBN with ⟨gate,sum⟩|⟨col,ld,lag⟩
 ·exact go s m le_rfl win (by simp [zAa.Near,zAa.dx,zAa.dy])
   (by simp [zAa.v,zAa.dx,zAa.dy]) gate sum
 have first:=room s.pos.blackKing (by simp [zAa.Near,zAa.dx,zAa.dy];lia)
 have path:f.zDr s 0 L:=by
  intro z r _ _ a b
  apply room
  rw [zAa.Near,a,b,abs_eq_max_neg,abs_eq_max_neg];lia
 obtain ⟨u,k,_,hk,wk,c,b,z,h,a⟩:=f.zFJ hn win col ld (by lia) first path (g:=5)
  (by decide) (.inr (by lia))
 have x:=b.east
 have y:=b.north
 have p:f.v s.pos.blackKing u.pos.blackKing=0:=by unfold zAa.v;lia
 have v:=b.king
 have q:=(b.zAW f).1
 rw [abs_eq_max_neg] at q
 rcases z with z|z
 ·refine ⟨u,k,hk,wk,?_,by lia,.inr ⟨c,by lia,by lia,by lia⟩⟩
  rw [zAa.Near,x,y,abs_eq_max_neg,abs_eq_max_neg];lia
 ·refine go u k hk.le wk ?_ p (f.zGL c (by lia)) (by lia)
  rw [zAa.Near,x,y,abs_eq_max_neg,abs_eq_max_neg];lia
end KBNK.Duel
namespace KBNK.Duel
open zAn
def zC5 (b:ℕ) (f:ℕ→ ℕ):ℕ→ ℕ→ ℕ
 | _,0=>0
 | k,n+1=>(f k % (1<<<(9*b))) ||| ((zC5 b f (k+1) n)<<<(9*b))
theorem zGt {i b:ℕ} (x:ℕ) (h:i< b):
  byte (x % (1<<<(9*b))) i=byte x i:=by
 rw [← low,← low x i,zAD,zAD,Nat.shiftLeft_eq,one_mul,pow_mul,
  show 2^9=512 by decide,← Nat.mod_mul_right_div_self,← pow_succ,
  Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ h),pow_succ,Nat.mod_mul_right_div_self]
theorem zGM {i b n j:ℕ} (f:ℕ→ ℕ) (k:ℕ) (hi:i< n) (hj:j< b):
  byte (zC5 b f k n) (j+b*i)=byte (f (k+i)) j:=by
 induction n generalizing k i with
 | zero=>lia
 | succ n ih=>
  rw [zC5,zAF]
  cases i with
  | zero=>
   rw [Nat.mul_zero,Nat.add_zero,Nat.add_zero,zGX _ hj,zGt _ hj,Nat.or_zero,Nat.add_zero]
  | succ i=>
   have le:b≤ j+b*(i+1):=by rw [Nat.mul_succ];lia
   have l:f k % (1<<<(9*b))<2^(9*(j+b*(i+1))):=by
    rw [Nat.shiftLeft_eq,one_mul]
    exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by decide) (by lia))
   have e:byte (f k % (1<<<(9*b))) (j+b*(i+1))=0:=by
    rw [byte,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt l,Nat.zero_mod]
   rw [e,Nat.zero_or,zCS _ le,Nat.mul_succ,← add_assoc,Nat.add_sub_cancel,
    ih _ (by lia),show k+1+i=k+(i+1) by lia]
def root (u v:ℤ):=(clip 4 u+4).toNat+9*(clip 4 v+4).toNat
def zAv (x y:ℤ):=81*(clip 5 x+5).toNat+891*(clip 5 y+5).toNat+78408
def zG3 (g:ℕ) (x y:ℤ):=(g >>> (9*zAv x y)) % (1<<<(9*81))
theorem zME (u v x y:ℤ) (g:ℕ):
  byte (zG3 g x y) (root u v)=byte g (zAb.cell u v x y 0):=by
 rw [zG3,zGt _ (by unfold root clip;lia),zCu]
 apply congrArg (byte g)
 simp only [root,zAv,zAb.cell,zAb.idx,Int.reduceAdd];lia
def sign (b:Bool) (i:ℤ):=if b then -i else i
def zGF (g:ℕ) (l d:Bool):=
 zC5 2 (fun (i:ℕ)=>
  let u:=2*((i%9:ℕ)- (4:ℤ))+1
  let v:=2*((i/9:ℕ)- (4:ℤ))+1
  513*byte g (root (sign l u) (sign d v))) 0 81
def fees (g:ℕ) (l d:Bool) (p:ℤ):=
 zC5 162 (fun (j:ℕ)=>
  let w:=sign l (2*((j%13:ℕ)- (6:ℤ))+p)
  let z:=sign d (2*((j/13:ℕ)- (5:ℤ))+p)
  if |w|≤10∧ |z|≤6 then zGF (zG3 g ((w+z)/2) ((w-z)/2)) l d
  else fill 162 255) 0 143
theorem zOh (x:ℕ) (hx:x<256) (h:Bool):byte (513*x) h.toNat=x:=by
 have e:513*x/512=x:=Nat.div_eq_of_lt_le (by lia) (by lia)
 cases h <;> simp [byte,Nat.shiftRight_eq_div_pow,e,Nat.mod_eq_of_lt hx]
 lia
def zBR (s:Cell):=(clip 4 (s.u/2)+4).toNat+9*(clip 4 (s.v/2)+4).toNat
def zCM (s:Cell):=(clip 6 (s.w/2)+6).toNat+13*(clip 5 (s.z/2)+5).toNat
theorem zH0 (x:ℤ) (h:x%2=1) (l:Bool):
  clip 4 (sign l (2*clip 4 (x/2)+1))=clip 4 (sign l x):=by
 unfold sign clip
 split <;> lia
theorem zK4 (g:ℕ) (l d h:Bool) (a:Cell) (c:a.u%2=1) (b:a.v%2=1):
  byte (zGF g l d) (h.toNat+2*zBR a)=
  byte g (root (sign l a.u) (sign d a.v)):=by
 have len:zBR a<81:=by unfold zBR clip;lia
 have u:((zBR a%9:ℕ):ℤ)-4=clip 4 (a.u/2):=by unfold zBR clip;lia
 have v:((zBR a/9:ℕ):ℤ)-4=clip 4 (a.v/2):=by unfold zBR clip;lia
 rw [zGF,zGM _ _ len (by have:=hlt h;lia),Nat.zero_add]
 dsimp only
 rw [u,v,zOh _ (zCg _ _),root,zH0 _ c,zH0 _ b]
 rfl
theorem zJX (g:ℕ) (l d h:Bool) (a:Cell) (c:a.u%2=1) (b:a.v%2=1)
  (par:(a.w-a.z)%2=0):
  byte (fees g l d (a.w%2)) (zAJ h a)=
  if |a.w|≤10∧ |a.z|≤6 then
   byte g (zAb.cell (sign l a.u) (sign d a.v)
    ((sign l a.w+sign d a.z)/2) ((sign l a.w-sign d a.z)/2) 0)
  else 255:=by
 have e:zAJ h a=h.toNat+2*zBR a+162*zCM a:=by
  unfold zAJ loc slot zBR zCM;lia
 have mid:h.toNat+2*zBR a<162:=by
  have:=hlt h
  unfold zBR clip;lia
 have len:zCM a<143:=by unfold zCM clip;lia
 have w:((zCM a%13:ℕ):ℤ)-6=clip 6 (a.w/2):=by unfold zCM clip;lia
 have z:((zCM a/13:ℕ):ℤ)-5=clip 5 (a.z/2):=by unfold zCM clip;lia
 rw [e,fees,zGM _ _ len mid,Nat.zero_add]
 dsimp only
 rw [w,z]
 by_cases k: |a.w|≤10∧ |a.z|≤6
 ·have r:2*clip 6 (a.w/2)+a.w%2=a.w∧2*clip 5 (a.z/2)+a.w%2=a.z:=by
   rw [abs_eq_max_neg,abs_eq_max_neg] at k
   unfold clip;lia
  rw [r.1,r.2,if_pos k,if_pos (by unfold sign;split_ifs <;> simpa only [abs_neg] using k),
   zK4 _ _ _ _ _ c b,zME]
 ·rw [if_neg k,if_neg,zAi mid (by decide)]
  simp only [sign,clip,abs_eq_max_neg] at k ⊢
  split_ifs <;> lia
end KBNK.Duel
namespace KBNK.Duel
open zAn
open zAb (zBO cell zA1)
def zHl (f:Bool→ Bool→ ℤ→ ℕ):=(List.range 8).map fun i=>
 f (i ≥ 4) (i%4 ≥ 2) (i%2:ℕ)
set_option maxHeartbeats 10000000 in
def zIW:List ℕ:=eval% zHl (fees zBO)
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
theorem zMW:zIW=zHl (fees zBO):=by decide+kernel
def rate (l d:Bool) (p:ℤ):=
 zIW[4*l.toNat+2*d.toNat+p.toNat]?.getD 0
theorem zNM (f:Bool→ Bool→ ℤ→ ℕ) (l d:Bool) (w:ℤ):
  (zHl f)[4*l.toNat+2*d.toNat+(w%2).toNat]?.getD 0=f l d (w%2):=by
 rcases show w%2=0∨w%2=1 by lia with h|h <;> rw [h] <;> cases l <;> cases d <;> rfl
theorem zMV (l d:Bool) (w:ℤ):
  rate l d (w%2)=fees zBO l d (w%2):=by
 rw [rate,zMW,zNM]
def aim (l d:Bool) (x:ℤ) (p:ℤ) (n:ℕ):=
 if x≤ -2 then mux zAh (zBW zAh (fill zAh (-6*x).toNat)
  (rate l d p)) (fill zAh n) (fill zAh 255) else fill zAh 255
def tail (k:Key):=
 if k.x≤ -2 then mux zAh (zAB W k.p (fun w=>decide (w≤ -11)))
  (fill zAh 120) (fill zAh 255) else fill zAh 255
def zCo (two:Bool) (k:Key):=
 if k.c=1 then zAY zAh (aim false false k.x k.p 120)
  (if two then zAY zAh (aim true false (-k.y) k.p 120)
   (zAY zAh (aim true true (-k.x) k.p 0)
    (aim false true k.y k.p 0)) else tail k)
 else fill zAh 255
variable {r p:ℤ} {a:Cell}
theorem zE9 (h l d:Bool) (hr:3≤ r) (hi:r≤5) (q:a.zAM)
  (c:a.u%2=1) (b:Cell)
  (u:b.u=sign l a.u) (v:b.v=sign d a.v)
  (w:b.w=sign l a.w) (z:b.z=sign d a.z)
  (n:ℕ) (hn:n<256) (hp:p≤220)
  (ok:(byte (aim l d (clip r b.x) (a.w%2) n) (zAJ h a):ℤ)≤ p):
  (n:ℤ)≤ p∧b.Gate:=by
 have m:=zA8 h a
 have e:a.v%2=1:=by have:=q.2.2.2.2.2;lia
 unfold aim at ok
 split at ok
 ·rename_i t
  have bnd:(-6*clip r b.x).toNat<256:=by unfold clip;lia
  rw [zMV,zDK m (zDE m _ _),zAi m bnd,zAi m hn,
   zAi m (by decide),zJX _ _ _ _ _ c e q.2.2.2.2.1] at ok
  split at ok
  ·rename_i s
   split at ok
   ·rename_i lt
    refine ⟨ok,by rw [v,sign];split <;> lia,?_,?_⟩
    ·rw [w,sign]
     rw [abs_eq_max_neg] at s
     split <;> lia
    ·rw [u,v,w,z]
     unfold clip at*;lia
   ·lia
  ·rw [if_neg (by lia)] at ok;lia
 ·rw [zAi m (by decide)] at ok;lia
noncomputable def zFG (two:Bool) (r:ℤ):zBQ:=⟨live r,zCo two,wall,keep⟩
theorem zJO (two:Bool) (hr:3≤ r) (hi:r≤5):
  (zFG two r).zEX r (Cell.Exit two):=by
 refine ⟨fun _ q h=>zCb h q hr,?_,
  fun _ q _ _ m h=>zJ4 h hr q (zA1 m).1,
  fun _ q _ _ m h=>zLq h q r (zA1 m).1⟩
 intro a q h p hp ok
 have m:=zA8 h a
 change (byte (zCo two (key r a)) (zAJ h a):ℤ)≤ p at ok
 rw [zCo] at ok
 split at ok
 case isFalse=>rw [zAi m (by decide)] at ok;lia
 rename_i c
 change a.u%2=1 at c
 rw [zBL m,Nat.cast_min,min_le_iff] at ok
 rcases ok with t|t
 ·obtain ⟨l,v⟩:=zE9 h false false hr hi q c a rfl rfl rfl rfl 120 (by decide) hp t
  exact .inl ⟨by lia,.inl v⟩
 split at t
 ·rename_i tt
  refine .inr ⟨tt,?_⟩
  have e:-(key r a).y=clip r a.back.x:=by simp only [key,clip,Cell.back];lia
  have u:-(key r a).x=clip r a.away.x:=by simp only [key,clip,Cell.away];lia
  rw [zBL m,zBL m,Nat.cast_min,Nat.cast_min,min_le_iff,min_le_iff,e,u] at t
  rcases t with i|i|i
  ·obtain ⟨l,v⟩:=zE9 h true false hr hi q c a.back rfl rfl rfl rfl 120 (by decide) hp i
   exact .inl ⟨by lia,.inl v⟩
  ·exact .inr (.inl (zE9 h true true hr hi q c a.away rfl rfl rfl rfl 0 (by decide) hp i).2)
  ·have y:(key r a).y=clip r a.back.away.x:=by simp [key,Cell.away,Cell.back]
   rw [y] at i
   exact .inr (.inr (zE9 h false true hr hi q c a.back.away
    (by simp [Cell.away,Cell.back,sign]) rfl (by simp [Cell.away,Cell.back,sign])
    rfl 0 (by decide) hp i).2)
 ·unfold tail at t
  split at t
  case isFalse=>rw [zAi m (by decide)] at t;lia
  rename_i x
  have e:=(seeW h r a).read (fun w=>decide (w≤ -11))
  simp only [zAb.mark,decide_eq_true_eq] at e
  rw [zDK m e,zAi m (by decide),zAi m (by decide)] at t
  have:=q.2.2.2.2.2
  refine .inl ⟨?_,.inr ⟨by lia,?_,?_⟩⟩
  ·split at t <;> lia
  ·simp only [key,clip] at x;lia
  ·change (↑(if 2*clip 6 (a.w/2)+a.w%2≤ -11 then 120 else 255:ℕ):ℤ)≤ p at t
   unfold clip at t
   split at t <;> lia
end KBNK.Duel
namespace KBNK.Duel
open zAn
open zAb (moves P)
def num (r:ℤ) (k:Key):=
 ((((k.x+r)*(2*r+1)+k.y+r)*2+k.c)*2+k.p).toNat
def keys (r:ℤ):=
 let n:=(2*r+1).toNat
 (List.range (n*n*4)).map fun i=>
  Key.mk ((i/4/n:ℕ)-r) ((i/4%n:ℕ)-r) (i/2%2:ℕ) (i%2:ℕ)
namespace zCx
def high:=fill zAh 256
def zFa:=fill zAh 255
def mx (x y:ℕ):=
 let t:=((x ||| high)- y) &&& high
 ((t-(t >>> 8)) &&& (x ^^^ y)) ^^^ y
def mn (x y:ℕ):=
 let t:=((x ||| high)- y) &&& high
 ((t-(t >>> 8)) &&& (x ^^^ y)) ^^^ x
def move (a:Axis):(ℤ→ ℕ→ ℕ)×Unit:=
 let bot:=a.mask 0
 let top:=a.mask (a.size-1)
 let sides:=bot ||| top
 let up:=zFa ^^^ top
 let dn:=zFa ^^^ bot
 let b:=9*a.stride
 let f:=fun x=>mx ((x >>> b) &&& up) (x &&& sides)
 let g:=fun x=>mx ((x<<< b) &&& dn) (x &&& sides)
 (fun i=>match i with
  | 0=>id
  | 1=>f
  | -1=>g
  | 2=>f ∘ f
  | _=>g ∘ g,())
def mu:=(move U).1
def mv:=(move V).1
def mw:=(move W).1
def mz:=(move Z).1
def line (a:Axis):(ℕ→ ℕ)×Unit:=
 let d:=9*a.stride
 let ray (up:Bool):=
  let f:=if up then Nat.shiftRight else Nat.shiftLeft
  let m:=zFa ^^^ a.mask (if up then 8 else 0)
  let b:=m &&& f m d
  let c:=b &&& f b (2*d)
  fun x=>
   let y:=mx x (m &&& f x d)
   let z:=mx y (b &&& f y (2*d))
   m &&& f (mx z (c &&& f z (4*d))) d
 let u:=ray true
 let v:=ray false
 let m:=a.mask 0 ||| a.mask 8
 (fun x=>mx (x &&& m) (mx (u x) (v x)),())
def zFC (b:ℕ):=mx ((line U).1 b) ((line V).1 b)
def zIv (p i j:ℤ) (x:ℕ):=
 mw (tag p (i+j)) (mz (tag p (i-j)) x)
def norm (x:ℕ):=
 let u:=(mx x (x >>> 9)+pair 1 0) &&& pair 248 0
 mx x (u ||| (u<<<9))
abbrev A:=Array ℕ
def get (r:ℤ) (g:A) (k:Key):=g[num r k]?.getD 0
structure Edge where
 i:ℤ
 j:ℤ
 t:Key
 w:ℕ
 m:ℕ
 z:ℕ
structure Row where
 k:Key
 onB:ℕ
 stop:ℕ
 edges:List Edge
def zKa (two:Bool) (r:ℤ) (k:Key):Row:=
 let ps:=moves.filterMap fun p=>
  if |k.x-p.1|≤1∧ |k.y-p.2|≤1 then none else
  let i:=p.1
  let j:=p.2
  let d:=i+j
  let e:=17+8*(i-j)
  let t:Key:={k with c:=(k.c-d)%2,p:=(k.p-d)%2}
  some (Edge.mk i j t (wall p k) (keep p k) (pair (e-j).toNat (e+j).toNat))
 ⟨k,live r k,zCo two k,ps⟩
def near (r x i:ℤ) (v:ℤ→ ℕ):=
 let n:=v (clip r (x+i))
 if x=-r∧i > 0∨x=r∧i<0 then mx n (v x) else n
def zB4 (r:ℤ) (t:Key) (g:zAm) (i j:ℤ):=
 near r t.x i fun x=>near r t.y j fun y=>g {t with x,y}
def zHZ (r:ℤ) (new old:A) (t:Key) (i j:ℤ):=
 let test:=fun x y=>
  let k:={t with x,y}
  get r new k !=get r old k
 let x:=clip r (t.x+i)
 let y:=clip r (t.y+j)
 test x y || (|t.x|==r && test t.x y) ||
  (|t.y|==r && (test x t.y || (|t.x|==r && test t.x t.y)))
def zFj (r:ℤ) (g:A) (b:Row):ℕ:=
 if b.onB==0 then 0 else b.onB &&& b.edges.foldl (fun v e=>
  let i:=e.i
  let j:=e.j
  let y:=zB4 r e.t (get r g) (-i) (-j)
  let x:=mu (tag b.k.c (-i-j)) (mv (tag b.k.c (j-i)) (zIv b.k.p (-i) (-j) y))
  mn v (e.w ||| (e.m &&& (mx (x+e.z) (fill zAh 17)- fill zAh 17)))) zFa
def zOp (low:ℕ) (r:ℤ) (a prev:A) (row:Row) (old:ℕ):ℕ:=
 if row.onB==0 then 0 else
 let k:=row.k
 let b:=get r a k
 let f:={k with p:=1-k.p}
 let n:=get r a f
 let d:=if b==get r prev k then 0 else zFC b
 let c:=if n==get r prev f then d else
  zAb.zA2.foldl (fun v p=>mx v (zIv k.p p.1 p.2 n)) d
 let y:=moves.foldl (fun v p=>
  if zHZ r a prev k p.1 p.2 then mx v (zB4 r k (get r a) p.1 p.2) else v) c
 if y==0 && old !=0 then old else
 row.onB &&& norm (mx old (mx low (mn row.stop y)))
def zJb (bs:List Row) (f:Row→ ℕ):A:=
 let n:=(bs.length+7)/8
 let tasks:=(List.range 8).map fun i=>
  Task.spawn fun _=>((bs.drop (n*i)).take n).map f
 (tasks.flatMap Task.get).toArray
def step (r:ℤ) (low:ℕ) (bs:List Row) (s:A×A×A):=
 let (x,old,prev):=s
 let a:=zJb bs fun b=>
  if prev.isEmpty || b.edges.any (fun e=>zHZ r x old e.t (-e.i) (-e.j))
  then zFj r x b else get r prev b.k
 (zJb bs (fun b=>zOp low r a prev b (get r x b.k)),x,a)
def seed (b:Row):=
 let k:=b.k
 let v:=if -1≤ k.x∧k.x≤1∧2≤ k.y∧k.y≤3∧k.c=k.p
  then (162+8*k.c).toNat<<<(9*slot false 4 (-1) 6 0) else 0
 b.onB &&& mx (fill zAh 120) v
def zD6 (two:Bool) (r:ℤ) (n:ℕ):=
 let bs:=(keys r).map (zKa two r)
 let low:=if two then fill zAh 104 else fill zAh 120
 let init:=if two then #[] else (bs.map seed).toArray
 let x:=((step r low bs)^[n] (init,#[],#[])).1
 (x.toList,bs.map (zFj r x))
end zCx
end KBNK.Duel
namespace KBNK.Duel
open zAn
def zCW (r:ℤ) (i:ℕ):Key:=
 let n:=(2*r+1).toNat
 ⟨(i/4/n:ℕ)-r,(i/4%n:ℕ)-r,(i/2%2:ℕ),(i%2:ℕ)⟩
def zGz (r:ℤ):=(2*r+1).toNat ^ 2*4
def zCD (r:ℤ) (xs:List ℕ) (k:Key):=xs.getD (num r k) 0
noncomputable def zGu (two:Bool) (r:ℤ) (u v:List ℕ) (k:Key):=
 if -r≤ k.x∧k.x≤ r∧-r≤ k.y∧k.y≤ r∧
   0≤ k.c∧k.c≤1∧0≤ k.p∧k.p≤1 then
  zCD r v k
 else (zFG two r).post r (zCD r u) k
def zM9 (d:zBQ) (r:ℤ) (g a:zAm) (k:Key):=
 let v:=g k
 zCl v && (join v (d.live k &&& zAY zAh (d.zCo k) (zBw r k a))==v)
abbrev Data:=List ℕ×List ℕ
noncomputable def zFx (two:Bool) (r:ℤ) (s:Data) (i:ℕ):=
 let d:=zFG two r
 let k:=zCW r i
 let g:=zCD r s.1
 (d.post r g k==zCD r s.2 k) && zM9 d r g (zGu two r s.1 s.2) k
def zAc (f:ℕ→ Bool) (m n:ℕ):=
 (List.range (n-m)).all fun i=>f (m+i)
def zCw (f:ℕ→ Bool) (n:ℕ):=∀ i< n,f i=true
theorem zEW {f:ℕ→ Bool}:zCw f 0:=fun _ h=>(Nat.not_lt_zero _ h).elim
theorem zAd {f:ℕ→ Bool} {m n:ℕ} (x:zCw f m)
  (y:zAc f m n=true):zCw f n:=by
 intro i hi
 by_cases h:i< m
 ·exact x i h
 simpa only [Nat.add_sub_of_le (le_of_not_gt h)] using
  (List.all_eq_true.mp y (i-m) (List.mem_range.mpr (by lia)))
theorem zFr {r:ℤ} (hr:r=3∨r=5) {k:Key}
  (b:-r≤ k.x∧k.x≤ r∧-r≤ k.y∧k.y≤ r∧
   0≤ k.c∧k.c≤1∧0≤ k.p∧k.p≤1):
  num r k< zGz r∧zCW r (num r k)=k:=by
 cases k
 rcases hr with rfl|rfl <;>
  norm_num [num,zGz,zCW,Key.mk.injEq] at b ⊢ <;> lia
theorem zIz {r:ℤ} {two:Bool} {s:Data}
  (hr:r=3∨r=5) (ok:zCw (zFx two r s) (zGz r)):
  (zBQ.book r (zCD r s.1) (Cell.Exit two)).zAV:=by
 let both (k:Key) (b:-r≤ k.x∧k.x≤ r∧-r≤ k.y∧k.y≤ r∧
   0≤ k.c∧k.c≤1∧0≤ k.p∧k.p≤1):=by
  obtain ⟨t,e⟩:=zFr hr b
  have v:=ok _ t
  simp only [zFx,e,Bool.and_eq_true,beq_iff_eq] at v
  exact v
 have rwc:zGu two r s.1 s.2=(zFG two r).post r (zCD r s.1):=by
  funext k
  unfold zGu
  split
  ·rename_i b;exact (both k b).1.symm
  ·rfl
 apply zBQ.zNy (zJO two (by lia) (by lia)) (by lia)
 intro a
 have q:=(both (key r a) (by simp only [key,clip];lia)).2
 rw [rwc] at q
 exact q
def zCa (t:zAm) (k:Key):=
 if k.x≤ -3∧k.c=1 then
  let mask:=zAB W k.p (fun w=>decide (4≤ w∧w≤8))
  join (t k &&& mask) (fill zAh 127)==fill zAh 127
 else true
theorem zLn {t : zAm} {a : Cell} (ok : zCw (fun i => zCa t (zCW 3 i)) 196)
    (x : a.x ≤ -3) (c : a.u%2=1) (w : 4 ≤ a.w ∧ a.w ≤ 8) :
    cost 3 t a ≤ 0 := by
  have b := zFr (k := key 3 a) (r := 3) (.inl rfl) (by simp only [key,clip]; lia)
  have e := ok _ b.1
  dsimp only at e
  rw [b.2,zCa,if_pos (by simp only [key,clip]; lia),beq_iff_eq] at e
  have h := congrArg (fun y => byte y (zAJ false a)) e
  have hi := zA8 false a
  have m := (seeW false 3 a).read (fun u => decide (4 ≤ u ∧ u ≤ 8))
  simp only [zAb.mark,decide_eq_true_eq] at m
  rw [if_pos (by change 4 ≤ 2*clip 6 (a.w/2)+a.w%2 ∧ 2*clip 6 (a.w/2)+a.w%2 ≤ 8
                 unfold clip; lia)] at m
  rw [join,zAC hi,zAo,m,Axis.zA7,zAi hi (by decide)] at h
  unfold cost zAq; lia
end KBNK.Duel
namespace KBNK.Duel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
noncomputable def zGq:Data:=eval% zCx.zD6 true 3 70
noncomputable def zBl:=zFx true 3 zGq
noncomputable def zGr:=zCD 3 zGq.1
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
mutual
theorem zGw:zAc (fun i=>zCa zGr (zCW 3 i)) 0 196=true:=by decide+kernel
theorem b0:zAc zBl 0 8=true:=by decide+kernel
theorem b8:zAc zBl 8 16=true:=by decide+kernel
theorem b16:zAc zBl 16 24=true:=by decide+kernel
theorem b24:zAc zBl 24 32=true:=by decide+kernel
theorem b32:zAc zBl 32 40=true:=by decide+kernel
theorem b40:zAc zBl 40 48=true:=by decide+kernel
theorem b48:zAc zBl 48 56=true:=by decide+kernel
theorem b56:zAc zBl 56 64=true:=by decide+kernel
theorem b64:zAc zBl 64 72=true:=by decide+kernel
theorem b72:zAc zBl 72 80=true:=by decide+kernel
theorem b80:zAc zBl 80 88=true:=by decide+kernel
theorem b88:zAc zBl 88 96=true:=by decide+kernel
theorem b96:zAc zBl 96 104=true:=by decide+kernel
theorem b104:zAc zBl 104 112=true:=by decide+kernel
theorem b112:zAc zBl 112 120=true:=by decide+kernel
theorem b120:zAc zBl 120 128=true:=by decide+kernel
theorem b128:zAc zBl 128 136=true:=by decide+kernel
theorem b136:zAc zBl 136 144=true:=by decide+kernel
theorem b144:zAc zBl 144 152=true:=by decide+kernel
theorem b152:zAc zBl 152 160=true:=by decide+kernel
theorem b160:zAc zBl 160 168=true:=by decide+kernel
theorem b168:zAc zBl 168 176=true:=by decide+kernel
theorem b176:zAc zBl 176 184=true:=by decide+kernel
theorem b184:zAc zBl 184 192=true:=by decide+kernel
theorem b192:zAc zBl 192 196=true:=by decide+kernel
end
theorem zJ7:zCw zBl 196:=
 zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zEW) b0) b8) b16) b24) b32) b40) b48) b56) b64) b72) b80) b88) b96) b104) b112) b120) b128) b136) b144) b152) b160) b168) b176) b184) b192
theorem zJ8:(zBQ.book 3 zGr (Cell.Exit true)).zAV:=
 zIz (s:=zGq) (by decide) zJ7
end KBNK.Duel
namespace KBNK.Duel.zAL
open zAn
open zAb (moves zA1)
def side (a:Cell):=decide ((a.w+a.u)%2=0)
def code (a:Cell):Key:={key 5 a with p:=0}
def atN (a:Cell) (n:ℕ) (p:Bool):=
 loc p (a.u/2) (a.v/2) ((n%13:ℕ)-6) ((n/13:ℕ)-5)
def val (g:zAm) (a:Cell) (n:ℕ):=byte (g (code a)) (atN a n (side a))
variable {n:ℕ} {a b:Cell} {i j:ℤ}
theorem zAA (a:Cell) (n:ℕ) (p:Bool):atN a n p< zAh:=zGV ..
theorem zDh (p:Bool) (h:n<143):
  atN a n p=p.toNat+2*zBR a+162*n:=by
 unfold atN loc slot zBR clip
 lia
theorem zGW (a:Cell) (p:Bool):p.toNat+2*zBR a<162:=by
 have:=hlt p;unfold zBR clip;lia
def swap (g:ℕ):=((g >>> 9) &&& pair 255 0) ||| ((g<<<9) &&& pair 0 255)
theorem lane (x y:ℕ) (lx:x<256) (ly:y<256) (p:Bool) (a:Cell) (n:ℕ):
  byte (pair x y) (atN a n p)=if p then y else x:=by
 rw [pair,zEO (by decide) (by norm_num;lia) (zAA a n p)]
 have e:atN a n p%2=p.toNat:=by unfold atN loc slot;cases p <;> simp <;> lia
 rw [e]
 cases p <;> simp [byte,Nat.shiftRight_eq_div_pow] <;> lia
theorem zHj (g:ℕ) (a:Cell) (n:ℕ) (p:Bool):
  byte (swap g) (atN a n p)=byte g (atN a n (!p)):=by
 have e:atN a n true=atN a n false+1:=by unfold atN loc slot;simp;lia
 rw [swap,zAF,zAo,zAo,lane _ _ (by decide) (by decide),
  lane _ _ (by decide) (by decide)]
 cases p
 ·simp only [Bool.false_eq_true,if_false,Nat.and_zero,Nat.or_zero,Axis.zA7,Bool.not_false]
  rw [e];exact zCu g _ 1
 ·simp only [if_true,Nat.and_zero,Nat.zero_or,Axis.zA7,Bool.not_true]
  rw [e,show 9=9*1 by rfl,zCS _ (by lia),Nat.add_sub_cancel]
def kb (g:zAm) (k:Key):=
 join (join (rays U (g k)) (rays V (g k)))
  (pool moves fun p=>zEy 5 k g p.1 p.2)
def pre (g:zAm) (f:ℕ→ ℕ) (k:Key):=join (kb g k) (f (swap (g k)))
def toll (a b:Cell):=if side a=side b then (0:ℕ) else 1
theorem zHS (g:zAm) (f:ℕ→ ℕ) (h:a.zAM) (q:b.zAM) (ac:zBe a b)
  (n:ℕ) (z:ℕ) (zGp:byte (swap (g (code a))) (atN a n (side a))+z≤
   byte (f (swap (g (code a)))) (atN a n (side a))):
  val g b n+toll a b*z≤ val (pre g f) a n:=by
 simp only [val,pre,join,zAC (zAA a n (side a))]
 have par:=h.2.2.2.2.2
 cases ac with
 | king i j m=>
  simp only [toll,side,if_true,zero_mul,add_zero]
  apply le_max_of_le_left
  rw [kb,join,zAC (zAA ..)]
  apply le_max_of_le_right
  refine le_trans ?_ (zGU (p:=(i,j)) (zAA ..) m)
  exact zFB (x:=a.x) (y:=a.y) (c:=a.u%2) (p:=0) g
   (zAA ..) (by decide) (show zAb.Unit i j from (zA1 m).1)
 | bishop u v d ne t=>
  have par':(u-v)%2=0:=q.2.2.2.2.2
  have e:u%2=a.u%2:=by lia
  have f:(a.w+u)%2=(a.w+a.u)%2:=by lia
  simp only [toll,side,f,if_true,zero_mul,add_zero]
  apply le_max_of_le_left
  rw [kb,join,zAC (zAA ..)]
  simp only [code,key,e,atN]
  exact le_max_of_le_left (zHU _ _ d ne par par' t)
 | knight i j m=>
  have e:side {a with w:=a.w+(i+j),z:=a.z+(i-j)}=!(side a):=by
   simp only [zAb.zA2,List.mem_cons,List.not_mem_nil,Prod.ext_iff,or_false] at m
   apply Bool.eq_iff_iff.mpr
   simp only [side,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
   lia
  rw [toll,e,if_neg (by cases side a <;> decide),one_mul]
  apply le_max_of_le_right
  apply le_trans _ zGp
  rw [zHj]
  exact le_rfl
def zCV (g:zAm) (i j:ℤ) (k:Key):=
 U.walk (tag k.c (-i-j)) (V.walk (tag k.c (j-i))
  (zEy 5 {k with c:=(k.c-(i+j))%2} g (-i) (-j)))
theorem zNr (a:Cell) (i j:ℤ):side (a.shift i j)=side a:=by
 simp only [side,Cell.shift,show (a.w-(i+j)+(a.u-(i+j)))%2=(a.w+a.u)%2 by lia]
theorem zHD (g:zAm) (e:a.zAM) (m:(i,j) ∈ moves) (n:ℕ):
  val g (a.shift i j) n≤ val (zCV g i j) a n:=by
 have u:zAb.Unit i j:=(zA1 m).1
 unfold zAb.Unit at u
 have eq:=e.2.2.2.2.2
 have r:=zD8 (x:=a.u) (d:=-i-j) rfl (by lia)
 have t:=zD8 (show a.v%2=a.u%2 by lia) (d:=j-i) (by lia)
 let w:ℤ:=(n%13:ℕ)-6
 let z:ℤ:=(n/13:ℕ)-5
 have l (b:ℕ):byte b (atN (a.shift i j) n (side a))≤
   byte (U.walk (tag (a.u%2) (-i-j)) (V.walk (tag (a.u%2) (j-i)) b)) (atN a n (side a)):=by
  simp only [atN,Cell.shift,show a.u-(i+j)=a.u+(-i-j) by lia,
   show a.v-(i-j)=a.v+(j-i) by lia,r.1,t.1]
  exact ((sV (side a) _ w z).zBF _ _ _ t.2).trans
   ((sU (side a) (a.v/2) w z).zBF _ _ _ r.2)
 simp only [val,zNr,zCV]
 refine le_trans ?_ (l _)
 simp only [code,key,Cell.shift,show a.x-i=a.x+-i by lia,show a.y-j=a.y+-j by lia,
  show (a.u-(i+j))%2=(a.u%2-(i+j))%2 by lia]
 exact zFB g (zAA ..) (by decide) (by unfold zAb.Unit;lia)
end KBNK.Duel.zAL
namespace KBNK.Duel.zAL
open zAn
def zC9 (e:zAm) (k:Key):=
 if |k.x|≤1∧ |k.y|≤1 then 0
 else zCV e 1 k.c k
def zGA (e:zAm) (k:Key):=
 if k.x≤ -2 then
  let x:=pre (zC9 e) id k &&& fill 162 255
  let y:=if k.c=1 then x else zBu 162 x (fill 162 8)
  zAl 162 y (e k)==e k && zAl 162 x (fill 162 240)==fill 162 240
 else true
def zHo (x:ℕ):=tile 162 143 (x % (1<<<(9*162)))
def zAu (e:zAm) (k:Key):=
 let v:=e {k with p:=0}
 zHo (if (k.p+k.c)%2=0 then swap v else v)
def zB2 (near:Bool) (w:ℤ):=
 if near then decide (4≤ w∧w≤8) else decide (12≤ w)
def zFn (near:Bool) (g e:zAm) (k:Key):=
 if near∧(k.c=0∨-2< k.x) then true else
 let m:=zAB W k.p (zB2 near) &&& pair 255 0
 let v:=zAu e k
 join (g k &&& m) v==v
def bill (e:zAm) (a:Cell):=(val e a 0:ℤ)/8-15
variable {g e:zAm} {a b:Cell}
theorem zN9 (x n:ℕ):x % (1<<<(9*n))<512^n:=by
 rw [Nat.shiftLeft_eq,one_mul,pow_mul,show 2^9=(512:ℕ) by decide]
 exact Nat.mod_lt _ (Nat.pow_pos (by decide))
theorem upAt (x:ℕ) (a:Cell):
  byte (zHo x) (zAJ false a)=byte x (atN a 0 false):=by
 have l:=zGW a false
 have c:zAJ false a=(false.toNat+2*zBR a)+162*zCM a:=by
  unfold zAJ loc slot zBR zCM;lia
 rw [zHo,zEO (by decide) (zN9 x _) (zA8 ..),c,Nat.add_mul_mod_self_left,
  Nat.mod_eq_of_lt l,zGt _ l,zDh _ (by decide:0<143),Nat.mul_zero,Nat.add_zero]
theorem zIO {near:Bool} (ok:zFn near g e (key 5 a)=true)
  (t:near=true→ a.u%2=1∧a.x≤ -2) (w:zB2 near a.w=true):
  cost 5 g a≤ bill e a:=by
 have h:=zA8 false a
 have test:=(seeW false 5 a).read (zB2 near)
 have l:zB2 near (2*clip 6 (a.w/2)+a.w%2)=true:=by
  have d:2*clip 6 (a.w/2)+a.w%2=a.w∨
    (12≤ a.w∧12≤2*clip 6 (a.w/2)+a.w%2)∨
    (a.w<4∧2*clip 6 (a.w/2)+a.w%2<4):=by unfold clip;lia
  rcases d with e|e|e
  ·rwa [e]
  all_goals cases near <;> simp [zB2] at w ⊢ <;> lia
 have x:¬(near=true∧((key 5 a).c=0∨-2<(key 5 a).x)):=by
  simp only [key,clip];intro s;have:=t s.1;lia
 rw [zFn,if_neg x] at ok
 simp only [beq_iff_eq] at ok
 have m:=congrArg (fun y=>byte y (zAJ false a)) ok
 have se:(key 5 a).p=a.w%2:=rfl
 rw [se,show ((W.size/2:ℕ):ℤ)=6 by rfl,l,zAb.mark,if_pos rfl] at test
 rw [join,zAC h,zAo,zAo,se,test,zGk (by decide) (by decide),
  if_neg (by decide),Nat.and_self,Axis.zA7] at m
 have o:byte (zAu e (key 5 a)) (zAJ false a)=val e a 0:=by
  simp only [zAu,key,upAt,val,code,side,
   show (a.w%2+a.u%2)%2=(a.w+a.u)%2 by lia]
  split
  ·rename_i y;rw [zHj,decide_eq_true y];rfl
  ·rename_i y;rw [decide_eq_false y]
 rw [o] at m
 unfold bill cost zAq
 lia
theorem zER (a:Cell):atN a 0 (side a)<162:=by
 rw [zDh _ (by decide:0<143),Nat.mul_zero,Nat.add_zero];exact zGW ..
theorem zMT {x y n i v:ℕ} (u:ℤ) (h:i< n)
  (l:v≤ byte x i)
  (ok:(zAl n (if u%2=1 then x &&& fill n 255 else
   zBu n (x &&& fill n 255) (fill n 8)) y=y)∧
   zAl n (x &&& fill n 255) (fill n 240)=fill n 240):
  1-u%2+((v:ℤ)/8-15)≤(byte y i:ℤ)/8-15:=by
 have g:=congrArg (fun a=>byte a i) ok.2
 have j:=congrArg (fun a=>byte a i) ok.1
 rw [zAC h,zAo,zAi h (by decide),Axis.zA7,zAi h (by decide)] at g
 rw [zAC h] at j
 split at j
 ·rw [zAo,zAi h (by decide),Axis.zA7] at j
  lia
 ·have d:=zCJ h (x &&& fill n 255) (fill n 8)
  rw [zAo,zAi h (by decide),Axis.zA7,zAi h (by decide)] at d
  rw [zC6 d (by lia)] at j
  lia
theorem zNF (ok:zGA e (code a)=true)
  (x:a.x≤ -2) (l:a.zAM) (q:b.zAM) (m:zBe a b):
  1-a.u%2+bill e (b.shift 1 (a.u%2))≤ bill e a:=by
 have c:b.u%2=a.u%2:=by
  have h:=l.2.2.2.2.2
  cases m with
  | king=>rfl
  | knight=>rfl
  | bishop u v d ne t=>
   have r:(u-v)%2=0:=q.2.2.2.2.2
   change u%2=_;omega
 have u:(1,a.u%2) ∈ zAb.moves:=by
  rcases (show a.u%2=0∨a.u%2=1 by omega) with t|t <;> rw [t] <;> decide
 have ap:¬ (|(code b).x|≤1∧ |(code b).y|≤1):=by
  have:=q.1
  simp only [zAg.Free,code,key,clip,abs_eq_max_neg] at this ⊢;omega
 have r:=(zHD e q u 0).trans (show val (zCV e 1 (a.u%2)) b 0≤
   val (zC9 e) b 0 by
  rw [val,val,zC9,if_neg ap,show (code b).c=a.u%2 from c])
 have z:=zHS (zC9 e) id l q m 0 0 le_rfl
 rw [Nat.mul_zero,Nat.add_zero] at z
 have t:=r.trans z
 rw [zGA,if_pos (by simp only [code,key,clip];omega)] at ok
 simp only [Bool.and_eq_true,beq_iff_eq] at ok
 exact zMT a.u (zER a) t ok
end KBNK.Duel.zAL
namespace KBNK.Duel.zAL
open zAn
def zEN:=(List.range 242).map fun i=>zCW 5 (2*i)
def read (l:List ℕ) (k:Key):=l.getD (num 5 k/2) 0
def zDb (g:zAm) (near:Bool) (k:Key):=
 let one:=fun (p:ℤ)=>
  let x:=g {k with p} &&& zAB W p (zB2 near) &&& pair 255 0
  (List.range 143).foldl (fun m i=>zAl 162 m ((x >>> (1458*i)) &&& fill 162 255)) 0
 let f:=one 0
 let t:=one 1
 if near then f ||| (t<<<9) else
  let b:=zAl 162 f t
  b ||| (b<<<9)
def zMS (x:List ℕ):=
 let a:=zEN.map (zC9 (read x))
 zEN.map fun (k:Key)=>
  let y:=read x k
  if k.x≤ -2 then
   let g:=read a
   let b:=g k
   let z:=zCx.mx (swap b) (zCx.zFC b)
   let u:=zAb.moves.foldl (fun v p=>zCx.mx v (zCx.zB4 5 k g p.1 p.2)) z
   zCx.mx y ((u &&& fill 162 255)+if k.c=1 then 0 else fill 162 8)
  else y
def zLF (g:zAm):Data:=
 let e:=zEN.map fun (k:Key)=>
  if k.c=1∧k.x≤ -2 then zDb g true k else 0
 ((zMS^[20] e),zEN.map (zDb g false))
def zHs (g:zAm) (s:Data) (i:ℕ):=
 let k:=zCW 5 i
 let e:=read s.1
 (k.p !=0 || zGA e k) &&
  zFn true g e k && zFn false g (read s.2) k
def zEf (g e j:zAm):Prop:=
 (∀ a:Cell,a.x≤ -2→ a.u%2=1→4≤ a.w∧a.w≤8→ cost 5 g a≤ bill e a)∧
 (∀ a:Cell,12≤ a.w→ cost 5 g a≤ bill j a)∧
 ∀ a b:Cell,a.x≤ -2→ a.zAM→ b.zAM→ zBe a b→
  1-a.u%2+bill e (b.shift 1 (a.u%2))≤ bill e a
theorem zD0 {s:Data} {g:zAm} (v:zCw (zHs g s) 484):
  zEf g (read s.1) (read s.2):=by
 let h (k:Key) (b:-5≤ k.x∧k.x≤5∧-5≤ k.y∧k.y≤5∧
   0≤ k.c∧k.c≤1∧0≤ k.p∧k.p≤1):=by
  have r:=zFr (r:=5) (k:=k) (.inr rfl) b
  have t:=v _ r.1
  simp only [zHs,r.2,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne] at t
  exact t
 let t (a:Cell):=h (key 5 a) (by simp only [key,clip];lia)
 refine ⟨fun a x c w=>zIO (t a).1.2 (fun _=>⟨c,x⟩) (by simpa [zB2] using w),
  fun a w=>zIO (t a).2 (by simp) (by simpa [zB2] using w),?_⟩
 intro a b x l q m
 exact zNF ((h (code a) (by simp only [code,key,clip];lia)).1.1.resolve_left
  (by simp [code])) x l q m
end KBNK.Duel.zAL
namespace KBNK.Duel.zAL
open zAn
open zAb (moves P)
def zBa (d h:ℤ):=(16*(d+2)+h).toNat
def Area (d h:ℤ):=-2≤ d∧d≤2∧0≤ h∧h<16
def zFZ (f:ℤ→ ℤ→ ℕ):=
 zC5 162 (fun i=>f ((i/16:ℕ)- (2:ℤ)) (i%16:ℕ)) 0 80
def zG5 (i j:ℤ):=
 zFZ fun d h=>
  if -2≤ d+i-j∧d+i-j≤2∧0≤ h+j∧h+j<16 then 0 else fill 162 255
def zCz (i j:ℤ) (g:ℕ):=
 let n:=1458*(16*(i-j)+j)
 if 0≤ n then g >>> n.toNat else g<<<(-n).toNat
def stop (k:Key) (i j:ℤ):=
 if |k.x-i|≤1∧ |k.y-j|≤1 then fill zAh 255
 else (zG5 i j &&& inv (bishop k (i+j) (i-j))) ||| (eqn U k.c (i+j) ^^^ eqn V k.c (i-j))
def zEU (k:Key):=
 if |k.x|≤1∧ |k.y|≤1 then 0 else inv (bishop k 0 0 ||| zDZ 5 k)
def opt (k:Key) (g:zAm) (p:P):=
 let i:=p.1
 let j:=p.2
 stop k i j ||| (inv (bishop k (i+j) (i-j)) &&& zCz i j (zCV g i j k))
def zA5 (g:zAm) (k:Key):=
 zEU k &&& moves.foldr (fun p z=>zAY zAh (opt k g p) z) (fill zAh 60)
def zED (v:ℕ) (t:ℤ):=
 zFZ fun d _=>zBW 162 (fill 162 (8*(t+15-d)+7).toNat) v
def zFt (e:zAm) (k:Key):=
 if 2≤ k.x∨k.y≤ -2 then fill zAh 255
 else if k.x≤ -2 then zED (e k) 4 else 0
def zDv (e j:zAm) (k:Key):=
 zED (j k) 6 ||| (if k.x≤ -2 then zED (e k) 6 else 0)
def zFk (g:ℕ):=zBu zAh g (fill zAh 6)
def need (e j a:zAm) (k:Key):=
 inv (zFt e k) &&& (inv (zDv e j k) ||| pre a zFk k)
def due (g:ℕ):=
 mux zAh (zBW zAh g (fill zAh 60)) (fill zAh 255)
  (zAY zAh (fill zAh 59) (zBu zAh g (fill zAh 1)))
def start (g:zAm) (k:Key):=
 if 2≤ k.y∧k.c=1 then
  let v:=(g k >>> (1458*40)) &&& fill 162 255
  zAl 162 v (fill 162 30)==fill 162 30
 else true
def zDz (e j g a:zAm) (k:Key):=
 let v:=due (g k)
 start g k && (zA5 g k==a k) && (join (need e j a k) v==v)
end KBNK.Duel.zAL
namespace KBNK.Duel.zAL
open zAn
open zCx (mx mn zB4 mu mv zFC)
open zAb (moves)
structure Dir where
 i:ℤ
 j:ℤ
 w:ℕ
 m:ℕ
structure Work where
 k:Key
 onB:ℕ
 openB:ℕ
 forceB:ℕ
 dirs:List Dir
def zNk (e j:zAm) (k:Key):Work:=
 let ds:=moves.filterMap fun p=>
  let i:=p.1
  let y:=p.2
  if |k.x-i|≤1∧ |k.y-y|≤1 then none else
  some (Dir.mk i y (stop k i y) (inv (bishop k (i+y) (i-y))))
 ⟨k,zEU k,inv (zFt e k),inv (zDv e j k),ds⟩
def turn (g:zAm) (b:Work):=
 if b.onB==0 then 0 else
 let k:=b.k
 b.onB &&& b.dirs.foldl (fun v u=>
  let i:=u.i
  let j:=u.j
  let t:=zB4 5 {k with c:=(k.c-(i+j))%2} g (-i) (-j)
  let y:=mu (tag k.c (-i-j)) (mv (tag k.c (j-i)) t)
  mn v (u.w ||| (u.m &&& zCz i j y))) (fill zAh 60)
def zLR (a:zAm) (r:Work):=
 if r.openB==0 then 0 else
 let k:=r.k
 let b:=a k
 let x:=mx (swap b+fill zAh 6) (zFC b)
 let y:=moves.foldl (fun v p=>mx v (zB4 5 k a p.1 p.2)) x
 let u:=mn (fill zAh 60) (r.openB &&& (r.forceB ||| y))
 let t:=((u ||| zCx.high)- fill zAh 60) &&& zCx.high
 (mx u (fill zAh 1)- fill zAh 1)+(t >>> 8)
def arr (x:Array ℕ) (k:Key):=x[num 5 k/2]?.getD 0
def zOj (bs:List Work) (x:Array ℕ):=
 let a:=(bs.map (turn (arr x))).toArray
 (bs.map (zLR (arr a))).toArray
def zLG (s:Data):Data:=
 let bs:=zEN.map (zNk (read s.1) (read s.2))
 let u:=(zOj bs)^[90] #[]
 (u.toList,bs.map (turn (arr u)))
end KBNK.Duel.zAL
namespace KBNK.Duel.zAL
def aux (g:zAm) (l:List ℕ) (k:Key):=
 if -5≤ k.x∧k.x≤5∧-5≤ k.y∧k.y≤5∧0≤ k.c∧k.c≤1∧k.p=0
 then read l k else zA5 g k
def zHp (s t:Data) (i:ℕ):=
 let g:=read t.1
 zDz (read s.1) (read s.2) g (aux g t.2) (zCW 5 (2*i))
theorem zOa {s t:Data} (ok:zCw (zHp s t) 242) (a:Cell):
  let g:=read t.1
  zDz (read s.1) (read s.2) g (zA5 g) (code a)=true:=by
 let h (k:Key) (b:-5≤ k.x∧k.x≤5∧-5≤ k.y∧k.y≤5∧
   0≤ k.c∧k.c≤1∧k.p=0):=by
  have r:=zFr (r:=5) (k:=k) (.inr rfl) (by lia)
  have n:num 5 k<484:=r.1
  have v:=ok (num 5 k/2) (by lia)
  have e:2*(num 5 k/2)=num 5 k:=by unfold num;lia
  simp only [zHp,e,r.2] at v
  exact v
 have eq:aux (read t.1) t.2=zA5 (read t.1):=by
  funext k
  rw [aux]
  split
  ·rename_i b
   have z:=h k b
   simp only [zDz,Bool.and_eq_true,beq_iff_eq] at z
   have x:=z.1.2
   rw [aux,if_pos b] at x
   exact x.symm
  ·rfl
 have x:=h (code a) (by
  have u:=zAb.zAf 5 a.x (by decide)
  have v:=zAb.zAf 5 a.y (by decide)
  exact ⟨u.1,u.2,v.1,v.2,show 0≤ a.u%2 by lia,show a.u%2≤1 by lia,rfl⟩)
 rw [eq] at x
 exact x
def zLE:Data×Data×Data:=
 let d:=zCx.zD6 false 5 100
 let s:=zLF (zCD 5 d.1)
 (d,s,zLG s)
end KBNK.Duel.zAL
namespace KBNK.Duel.zAL
set_option maxRecDepth 12000 in
set_option maxHeartbeats 50000000 in
noncomputable def zCp:Data×Data×Data:=eval% zLE
end KBNK.Duel.zAL
namespace KBNK.Duel
noncomputable def zGC:Data:=zAL.zCp.1
noncomputable def zAr:=zFx false 5 zGC
noncomputable def zIa:=zCD 5 zGC.1
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
mutual
theorem d0:zAc zAr 0 8=true:=by decide+kernel
theorem d8:zAc zAr 8 16=true:=by decide+kernel
theorem d16:zAc zAr 16 24=true:=by decide+kernel
theorem d24:zAc zAr 24 32=true:=by decide+kernel
theorem d32:zAc zAr 32 40=true:=by decide+kernel
theorem d40:zAc zAr 40 48=true:=by decide+kernel
theorem d48:zAc zAr 48 56=true:=by decide+kernel
theorem d56:zAc zAr 56 64=true:=by decide+kernel
theorem d64:zAc zAr 64 72=true:=by decide+kernel
theorem d72:zAc zAr 72 80=true:=by decide+kernel
theorem d80:zAc zAr 80 88=true:=by decide+kernel
theorem d88:zAc zAr 88 96=true:=by decide+kernel
theorem d96:zAc zAr 96 104=true:=by decide+kernel
theorem d104:zAc zAr 104 112=true:=by decide+kernel
theorem d112:zAc zAr 112 120=true:=by decide+kernel
theorem d120:zAc zAr 120 128=true:=by decide+kernel
theorem d128:zAc zAr 128 136=true:=by decide+kernel
theorem d136:zAc zAr 136 144=true:=by decide+kernel
theorem d144:zAc zAr 144 152=true:=by decide+kernel
theorem d152:zAc zAr 152 160=true:=by decide+kernel
theorem d160:zAc zAr 160 168=true:=by decide+kernel
theorem d168:zAc zAr 168 176=true:=by decide+kernel
theorem d176:zAc zAr 176 184=true:=by decide+kernel
theorem d184:zAc zAr 184 192=true:=by decide+kernel
theorem d192:zAc zAr 192 200=true:=by decide+kernel
theorem d200:zAc zAr 200 208=true:=by decide+kernel
theorem d208:zAc zAr 208 216=true:=by decide+kernel
theorem d216:zAc zAr 216 224=true:=by decide+kernel
theorem d224:zAc zAr 224 232=true:=by decide+kernel
theorem d232:zAc zAr 232 240=true:=by decide+kernel
theorem d240:zAc zAr 240 248=true:=by decide+kernel
theorem d248:zAc zAr 248 256=true:=by decide+kernel
theorem d256:zAc zAr 256 264=true:=by decide+kernel
theorem d264:zAc zAr 264 272=true:=by decide+kernel
theorem d272:zAc zAr 272 280=true:=by decide+kernel
theorem d280:zAc zAr 280 288=true:=by decide+kernel
theorem d288:zAc zAr 288 296=true:=by decide+kernel
theorem d296:zAc zAr 296 304=true:=by decide+kernel
theorem d304:zAc zAr 304 312=true:=by decide+kernel
theorem d312:zAc zAr 312 320=true:=by decide+kernel
theorem d320:zAc zAr 320 328=true:=by decide+kernel
theorem d328:zAc zAr 328 336=true:=by decide+kernel
theorem d336:zAc zAr 336 344=true:=by decide+kernel
theorem d344:zAc zAr 344 352=true:=by decide+kernel
theorem d352:zAc zAr 352 360=true:=by decide+kernel
theorem d360:zAc zAr 360 368=true:=by decide+kernel
theorem d368:zAc zAr 368 376=true:=by decide+kernel
theorem d376:zAc zAr 376 384=true:=by decide+kernel
theorem d384:zAc zAr 384 392=true:=by decide+kernel
theorem d392:zAc zAr 392 400=true:=by decide+kernel
theorem d400:zAc zAr 400 408=true:=by decide+kernel
theorem d408:zAc zAr 408 416=true:=by decide+kernel
theorem d416:zAc zAr 416 424=true:=by decide+kernel
theorem d424:zAc zAr 424 432=true:=by decide+kernel
theorem d432:zAc zAr 432 440=true:=by decide+kernel
theorem d440:zAc zAr 440 448=true:=by decide+kernel
theorem d448:zAc zAr 448 456=true:=by decide+kernel
theorem d456:zAc zAr 456 464=true:=by decide+kernel
theorem d464:zAc zAr 464 472=true:=by decide+kernel
theorem d472:zAc zAr 472 480=true:=by decide+kernel
theorem d480:zAc zAr 480 484=true:=by decide+kernel
end
theorem zKP:zCw zAr 484:=
 zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zEW) d0) d8) d16) d24) d32) d40) d48) d56) d64) d72) d80) d88) d96) d104) d112) d120) d128) d136) d144) d152) d160) d168) d176) d184) d192) d200) d208) d216) d224) d232) d240) d248) d256) d264) d272) d280) d288) d296) d304) d312) d320) d328) d336) d344) d352) d360) d368) d376) d384) d392) d400) d408) d416) d424) d432) d440) d448) d456) d464) d472) d480
theorem zKQ:(zBQ.book 5 zIa (Cell.Exit false)).zAV:=
 zIz (s:=zGC) (by decide) zKP
end KBNK.Duel
namespace KBNK.Duel.zAL
open zAn
open zAb (mark)
variable {d h i j:ℤ} {a:Cell}
theorem zBq (v:Area d h):zBa d h<143:=by unfold Area zBa at*;lia
theorem zHH (a:Cell) (v:Area d h) (f:ℤ→ ℤ→ ℕ):
  byte (zFZ f) (atN a (zBa d h) (side a))=
   byte (f d h) (atN a 0 (side a)):=by
 have b:zBa d h<80:=by unfold Area zBa at*;lia
 rw [zFZ,zDh _ (zBq v),zGM _ _ b (zGW ..),Nat.zero_add,
  zDh _ (by decide:0<143),Nat.mul_zero,Nat.add_zero]
 have s:((zBa d h/16:ℕ):ℤ)-2=d∧((zBa d h%16:ℕ):ℤ)=h:=by
  unfold Area zBa at*;lia
 rw [s.1,s.2]
theorem zML (a:Cell) (v:Area d h) (i j:ℤ):
  byte (zG5 i j) (atN a (zBa d h) (side a))=
   mark (¬Area (d+i-j) (h+j)):=by
 rw [zG5,zHH a v]
 unfold Area mark
 split
 ·simp [byte]
 ·rw [zAi (zER _) (by decide)]
theorem zJS (a:Cell) (x:ℕ) (v:Area d h) (t:Area (d+i-j) (h+j)):
  byte (zCz i j x) (atN a (zBa d h) (side a))=
   byte x (atN a (zBa (d+i-j) (h+j)) (side a)):=by
 let n:=162*(16*(i-j)+j)
 have e:(atN a (zBa d h) (side a):ℤ)+n=
   atN a (zBa (d+i-j) (h+j)) (side a):=by
  rw [zDh _ (zBq v),zDh _ (zBq t)]
  unfold Area zBa at*
  unfold n;lia
 simp only [zCz]
 split
 ·rw [show (1458*(16*(i-j)+j)).toNat=9*n.toNat by unfold n;lia,zCu]
  congr 1;unfold n at*;lia
 ·rw [show (-(1458*(16*(i-j)+j))).toNat=9*(-n).toNat by unfold n;lia,
   zCS _ (by lia)]
  congr 1;unfold n at*;lia
theorem zG6 (e:zAm) (t:ℤ) (v:Area d h) (b:4≤ t∧t≤6):
  byte (zED (e (code a)) t) (atN a (zBa d h) (side a))=
   mark (d+bill e a≤ t):=by
 have g:(8*(t+15-d)+7).toNat<256:=by unfold Area at v;lia
 rw [zED,zHH a v,zDE (zER _),zAi (zER _) g]
 unfold mark bill val
 unfold Area at v
 split_ifs <;> lia
end KBNK.Duel.zAL
namespace KBNK.Duel.zAL
open zAn
open zAb (moves zA1 mark zAT zBi zEV zCE)
open scoped Classical
variable {a:Cell} {d h i j:ℤ} {g:zAm}
theorem zJJ (a:Cell) (n:ℕ):zBH U (atN a n (side a)) (code a).c a.u:=
 ⟨zAA ..,rfl,by decide,((sU (side a) (a.v/2) ((n%13:ℕ)-6) ((n/13:ℕ)-5)).addr _
  (zAb.zAf 4 (a.u/2) (by decide)).1 (zAb.zAf 4 (a.u/2) (by decide)).2).2⟩
theorem zJK (p:a.zAM) (n:ℕ):zBH V (atN a n (side a)) (code a).c a.v:=
 ⟨zAA ..,by have:=p.2.2.2.2.2;change a.u%2=_;lia,by decide,
  ((sV (side a) (a.u/2) ((n%13:ℕ)-6) ((n/13:ℕ)-5)).addr _
  (zAb.zAf 4 (a.v/2) (by decide)).1 (zAb.zAf 4 (a.v/2) (by decide)).2).2⟩
theorem zFi (p:a.zAM) (n:ℕ) (x:-6≤ i∧i≤6) (y:-6≤ j∧j≤6):
  byte (bishop (code a) i j) (atN a n (side a))=mark (a.u=i∧a.v=j):=by
 rw [bishop,zAo,(zJJ a n).eqn x,(zJK p n).eqn y,zBi]
theorem on (p:a.zAM) (n:ℕ):val zEU a n=255:=by
 have free:=p.1
 have b:=p.2.2.1
 have ap:¬(|(code a).x|≤1∧ |(code a).y|≤1):=by
  simp only [zAg.Free,code,key,clip,abs_eq_max_neg] at free ⊢;lia
 have e:byte (zDZ 5 (code a)) (atN a n (side a))=0:=by
  rw [zDZ]
  split
  ·rename_i t
   simp only [code,key,abs_eq_max_neg] at t
   have x:(code a).x=a.x:=by change clip 5 a.x=_;unfold clip at*;lia
   have y:(code a).y=a.y:=by change clip 5 a.y=_;unfold clip at*;lia
   have:=p.2.2.2.1
   rw [x,y,zFi p n (by unfold clip at*;lia) (by unfold clip at*;lia),
    mark,if_neg (by lia)]
  ·simp [byte]
 rw [val,zEU,if_neg ap,inv,zBB,zAi (zAA ..) (by decide),zAF,e,
  zFi p n (by decide) (by decide),mark,if_neg (by lia)]
 rfl
theorem safe (p:a.zAM) (v:Area d h) (m:(i,j) ∈ moves)
  (z:byte (stop (code a) i j) (atN a (zBa d h) (side a))<255):
  (¬(a.u=i+j∧a.v=i-j)→ Area (d+i-j) (h+j))∧zAg.Free a.x a.y i j∧(a.u=i+j↔a.v=i-j):=by
 have b:zAb.Unit i j:=(zA1 m).1
 unfold zAb.Unit at b
 rw [stop] at z
 split at z
 ·rw [zAi (zAA ..) (by decide)] at z;lia
 rename_i t
 rw [zAF,zAo,zML a v,inv,zBB,zAi (zAA ..) (by decide),
  zFi p _ (by lia) (by lia),zCE,zBi,zBB,(zJJ a _).eqn (by lia),
  (zJK p _).eqn (by lia),zEV,zAT,mark] at z
 split at z
 ·lia
 rename_i q
 rw [not_or,not_not] at q
 refine ⟨fun nt=>Classical.byContradiction fun bad=>q.1 ⟨bad,nt⟩,?_,q.2⟩
 simp only [code,key,clip,zAg.Free,abs_eq_max_neg] at t ⊢;lia
theorem zLD {m n pad:ℕ} {l:List zAb.P} {f:zAb.P→ ℕ}
  (hi:m< n) (t:byte pad m=60)
  (h:byte (l.foldr (fun p z=>zAY n (f p) z) pad) m<60):
  ∃ p ∈ l,byte (f p) m≤ byte (l.foldr (fun p z=>zAY n (f p) z) pad) m:=by
 induction l with
 | nil=>rw [List.foldr_nil,t] at h;exact (lt_irrefl _ h).elim
 | cons p l ih=>
  simp only [List.foldr_cons,zBL hi] at h ⊢
  by_cases b:byte (f p) m≤ byte (l.foldr (fun q z=>zAY n (f q) z) pad) m
  ·exact ⟨p,List.mem_cons_self,le_min le_rfl b⟩
  obtain ⟨q,mem,c⟩:=ih (by lia)
  exact ⟨q,List.mem_cons_of_mem _ mem,by lia⟩
theorem zNh {m pad mask:ℕ} {l:List zAb.P} {f:zAb.P→ ℕ}
  (hi:m< zAh) (top:byte mask m=255) (t:byte pad m=60)
  (z:byte (mask &&& l.foldr (fun p z=>zAY zAh (f p) z) pad) m<60):
  ∃ p ∈ l,byte (f p) m≤ byte (mask &&& l.foldr (fun q z=>zAY zAh (f q) z) pad) m:=by
 rw [zAo,top,Nat.and_comm,Axis.zA7] at z ⊢
 exact zLD hi t z
theorem best {n:ℕ} (p:a.zAM) (z:val (zA5 g) a n<60):
  ∃ ij ∈ moves,byte (opt (code a) g ij) (atN a n (side a))≤ val (zA5 g) a n:=
 zNh (f:=opt (code a) g) (l:=moves) (mask:=zEU (code a))
  (pad:=fill zAh 60) (zAA a n (side a)) (on p n) (zAi (zAA ..) (by decide)) z
theorem zGi (p:a.zAM) (v:Area d h) (z:val (zA5 g) a (zBa d h)<60):
  ∃ i j,(i,j) ∈ moves∧zAg.Free a.x a.y i j∧
   (a.u=i+j↔a.v=i-j)∧((a.u=i+j∧a.v=i-j)∨
   Area (d+i-j) (h+j)∧val g (a.shift i j) (zBa (d+i-j) (h+j))≤ val (zA5 g) a (zBa d h)):=by
 have hi:=zAA a (zBa d h) (side a)
 obtain ⟨⟨i,j⟩,m,t⟩:=best p z
 simp only [opt,zAF,zAo] at t
 have lt:byte (stop (code a) i j) (atN a (zBa d h) (side a))<255:=
  (Nat.left_le_or.trans t).trans_lt (z.trans (by decide))
 have r:=safe p v m lt
 refine ⟨i,j,m,r.2.1,r.2.2,or_iff_not_imp_left.mpr fun nt=>⟨r.1 nt,?_⟩⟩
 have u:zAb.Unit i j:=(zA1 m).1
 unfold zAb.Unit at u
 have b:byte (inv (bishop (code a) (i+j) (i-j))) (atN a (zBa d h) (side a))=255:=by
  rw [inv,zBB,zAi hi (by decide),zFi p _ (by lia) (by lia),mark,if_neg nt]
  rfl
 rw [b,Nat.and_comm 255,Axis.zA7,zJS a _ v (r.1 nt)] at t
 exact (zHD g p m _).trans (Nat.right_le_or.trans t)
end KBNK.Duel.zAL
namespace KBNK.Duel.zAL
open zAn
open zAb (mark zAT zBi zCE moves P)
open scoped Classical
def zCY (e:zAm) (a:Cell) (d:ℤ):=
 2≤ a.x∨a.y≤ -2∨(a.x≤ -2∧d+bill e a≤4)
def Late (e j:zAm) (a:Cell) (d:ℤ):=
 d+bill j a≤6∨(a.x≤ -2∧d+bill e a≤6)
def zAO (g:zAm) (a:Cell) (d h:ℤ):=val g a (zBa d h)
variable {a b:Cell} {g e j:zAm} {d h:ℤ}
theorem zBk (v:Area d h) (e j:zAm) (a:Cell):
  zAO (zDv e j) a d h=mark (Late e j a d):=by
 rw [zAO,val,zDv,zAF,zG6 j _ v (by decide)]
 split
 ·rename_i x
  rw [zG6 e _ v (by decide),zAT,Late,and_iff_right (show a.x≤ -2 by
   simp only [code,key,clip] at x;lia)]
 ·rename_i x
  have b:¬ a.x≤ -2:=by simp only [code,key,clip] at x;lia
  simp [byte,Late,b]
theorem zM4 (v:Area d h) (u:¬zCY e a d):
  zAO (zFt e) a d h=0:=by
 rw [zAO,val,zFt,if_neg (by simp only [zCY,code,key,clip] at u ⊢;lia)]
 split
 ·rename_i x
  rw [zG6 e _ v (by decide),mark,if_neg (by simp only [zCY,code,key,clip] at u x;lia)]
 ·simp [byte]
theorem zJ9 {x i:ℕ} (hi:i< zAh) (t:byte x i<60):
  byte (due x) i=min 59 (byte x i+1):=by
 have r:=zCJ hi x (fill zAh 1)
 rw [zAi hi (by decide)] at r
 rw [due,zDK hi (zDE hi _ _),zAi hi (by decide),if_neg (by lia),
  zBL hi,zAi hi (by decide),zC6 r (by lia)]
theorem zNz (ok:zDz e j g (zA5 g) (code a)=true) (v:Area d h)
  (u:¬zCY e a d) (c:zAO g a d h<60):
  Late e j a d∧zAO (pre (zA5 g) zFk) a d h≤ min 59 (zAO g a d h+1):=by
 have hi:=zAA a (zBa d h) (side a)
 have r:=zM4 v u
 have s:=zBk v e j a
 simp only [zDz,Bool.and_eq_true,beq_iff_eq] at ok
 have t:=congrArg (fun z=>byte z (atN a (zBa d h) (side a))) ok.2
 unfold zAO val at c r s ⊢
 rw [join,zAC hi,zJ9 hi c,need,zAo,inv,zBB,r,Nat.xor_zero,
  zAi hi (by decide),Nat.and_comm,Axis.zA7,zAF,inv,zBB,
  zAi hi (by decide),s,zCE] at t
 have b:=(le_max_left _ _).trans t.le
 refine ⟨?_,Nat.right_le_or.trans b⟩
 have y:=Nat.left_le_or.trans b
 rw [mark] at y;split at y
 ·lia
 ·exact not_not.mp (by assumption)
theorem zKf {n m pad:ℕ} (h:m< n) (s:byte pad m≤60)
  (l:List P) (f:P→ ℕ):
  byte (l.foldr (fun p z=>zAY n (f p) z) pad) m≤60:=by
 induction l with
 | nil=>exact s
 | cons p l ih=>
  rw [List.foldr_cons,zBL h]
  exact (min_le_right _ _).trans ih
theorem zGp (g:zAm) (a:Cell) (n:ℕ):
  byte (swap (zA5 g (code a))) (atN a n (side a))+6≤
   byte (zFk (swap (zA5 g (code a)))) (atN a n (side a)):=by
 have t:byte (swap (zA5 g (code a))) (atN a n (side a))≤60:=by
  rw [zHj,zA5,zAo]
  exact Nat.and_le_right.trans (zKf (zAA ..) (le_of_eq
   (zAi (zAA ..) (by decide:60<256))) moves (opt (code a) g))
 have w:=zCJ (zAA a n (side a)) (swap (zA5 g (code a))) (fill zAh 6)
 rw [zAi (zAA ..) (by decide)] at w
 exact (zC6 w (by lia)).ge
def Turn (e j g:zAm):=
 (∀ a:Cell,2≤ a.y→ a.u%2=1→ zAO g a 0 8≤30)∧
 ∀ a d h,Area d h→ zAO g a d h<60→ ¬ zCY e a d→
  Late e j a d∧(a.zAM→ ∀ b:Cell,b.zAM→ zBe a b→
  ∃ i k,(i,k) ∈ moves∧zAg.Free b.x b.y i k∧
   (b.u=i+k↔b.v=i-k)∧((b.u=i+k∧b.v=i-k)∨
    (Area (d+i-k) (h+k)∧zAO g (b.shift i k) (d+i-k) (h+k)<60∧
    zAO g (b.shift i k) (d+i-k) (h+k)+toll a b*6≤ zAO g a d h+1)))
theorem first (z:start g (code a)=true) (y:2≤ a.y) (c:a.u%2=1):
  zAO g a 0 8≤30:=by
 have hi:=zER a
 rw [start,if_pos (by simp only [code,key,clip];lia)] at z
 simp only [beq_iff_eq] at z
 have b:=congrArg (fun x=>byte x (atN a 0 (side a))) z
 rw [zAC hi,zAo,zAi hi (by decide),Axis.zA7,zAi hi (by decide),
   show 1458*40=9*(162*40) by rfl,zCu] at b
 have r:atN a (zBa 0 8) (side a)=atN a 0 (side a)+162*40:=by
  rw [zDh _ (show zBa 0 8<143 by decide),zDh _ (by decide:0<143),
   Nat.mul_zero,Nat.add_zero]
  rfl
 rw [zAO,val,r]
 exact (le_max_left _ _).trans b.le
theorem zNa (ok:∀ a,zDz e j g (zA5 g) (code a)=true):
  Turn e j g:=by
 refine ⟨?_,?_⟩
 ·intro a
  have e:=ok a
  simp only [zDz,Bool.and_eq_true] at e
  exact first e.1.1
 intro a d h v c u
 obtain ⟨l,p⟩:=zNz (ok a) v u c
 refine ⟨l,?_⟩
 intro q b r m
 have z:=(zHS (zA5 g) zFk q r m _ 6 (zGp g a _)).trans p
 have t:val (zA5 g) b (zBa d h)<60:=by lia
 obtain ⟨i,k,mv,f,y,w⟩:=zGi r v t
 refine ⟨i,k,mv,f,y,w.imp_right ?_⟩
 rintro ⟨s,hb⟩
 exact ⟨s,hb.trans_lt t,(Nat.add_le_add_right hb _).trans (z.trans (min_le_right _ _))⟩
end KBNK.Duel.zAL
namespace KBNK.Duel.zAL
noncomputable def zBo:=zHs (zCD 5 zCp.1.1) zCp.2.1
noncomputable def zAH:=zHp zCp.2.1 zCp.2.2
set_option maxRecDepth 12000 in
set_option maxHeartbeats 50000000 in
mutual
theorem q0:zAc zBo 0 20=true:=by decide+kernel
theorem q20:zAc zBo 20 40=true:=by decide+kernel
theorem q40:zAc zBo 40 60=true:=by decide+kernel
theorem q60:zAc zBo 60 80=true:=by decide+kernel
theorem q80:zAc zBo 80 100=true:=by decide+kernel
theorem q100:zAc zBo 100 120=true:=by decide+kernel
theorem q120:zAc zBo 120 140=true:=by decide+kernel
theorem q140:zAc zBo 140 160=true:=by decide+kernel
theorem q160:zAc zBo 160 180=true:=by decide+kernel
theorem q180:zAc zBo 180 200=true:=by decide+kernel
theorem q200:zAc zBo 200 220=true:=by decide+kernel
theorem q220:zAc zBo 220 240=true:=by decide+kernel
theorem q240:zAc zBo 240 260=true:=by decide+kernel
theorem q260:zAc zBo 260 280=true:=by decide+kernel
theorem q280:zAc zBo 280 300=true:=by decide+kernel
theorem q300:zAc zBo 300 320=true:=by decide+kernel
theorem q320:zAc zBo 320 340=true:=by decide+kernel
theorem q340:zAc zBo 340 360=true:=by decide+kernel
theorem q360:zAc zBo 360 380=true:=by decide+kernel
theorem q380:zAc zBo 380 400=true:=by decide+kernel
theorem q400:zAc zBo 400 420=true:=by decide+kernel
theorem q420:zAc zBo 420 440=true:=by decide+kernel
theorem q440:zAc zBo 440 460=true:=by decide+kernel
theorem q460:zAc zBo 460 480=true:=by decide+kernel
theorem q480:zAc zBo 480 484=true:=by decide+kernel
theorem t0:zAc zAH 0 6=true:=by decide+kernel
theorem t6:zAc zAH 6 12=true:=by decide+kernel
theorem t12:zAc zAH 12 18=true:=by decide+kernel
theorem t18:zAc zAH 18 24=true:=by decide+kernel
theorem t24:zAc zAH 24 30=true:=by decide+kernel
theorem t30:zAc zAH 30 36=true:=by decide+kernel
theorem t36:zAc zAH 36 42=true:=by decide+kernel
theorem t42:zAc zAH 42 48=true:=by decide+kernel
theorem t48:zAc zAH 48 54=true:=by decide+kernel
theorem t54:zAc zAH 54 60=true:=by decide+kernel
theorem t60:zAc zAH 60 66=true:=by decide+kernel
theorem t66:zAc zAH 66 72=true:=by decide+kernel
theorem t72:zAc zAH 72 78=true:=by decide+kernel
theorem t78:zAc zAH 78 84=true:=by decide+kernel
theorem t84:zAc zAH 84 90=true:=by decide+kernel
theorem t90:zAc zAH 90 96=true:=by decide+kernel
theorem t96:zAc zAH 96 102=true:=by decide+kernel
theorem t102:zAc zAH 102 108=true:=by decide+kernel
theorem t108:zAc zAH 108 114=true:=by decide+kernel
theorem t114:zAc zAH 114 120=true:=by decide+kernel
theorem t120:zAc zAH 120 126=true:=by decide+kernel
theorem t126:zAc zAH 126 132=true:=by decide+kernel
theorem t132:zAc zAH 132 138=true:=by decide+kernel
theorem t138:zAc zAH 138 144=true:=by decide+kernel
theorem t144:zAc zAH 144 150=true:=by decide+kernel
theorem t150:zAc zAH 150 156=true:=by decide+kernel
theorem t156:zAc zAH 156 162=true:=by decide+kernel
theorem t162:zAc zAH 162 168=true:=by decide+kernel
theorem t168:zAc zAH 168 174=true:=by decide+kernel
theorem t174:zAc zAH 174 180=true:=by decide+kernel
theorem t180:zAc zAH 180 186=true:=by decide+kernel
theorem t186:zAc zAH 186 192=true:=by decide+kernel
theorem t192:zAc zAH 192 198=true:=by decide+kernel
theorem t198:zAc zAH 198 204=true:=by decide+kernel
theorem t204:zAc zAH 204 210=true:=by decide+kernel
theorem t210:zAc zAH 210 216=true:=by decide+kernel
theorem t216:zAc zAH 216 222=true:=by decide+kernel
theorem t222:zAc zAH 222 228=true:=by decide+kernel
theorem t228:zAc zAH 228 234=true:=by decide+kernel
theorem t234:zAc zAH 234 240=true:=by decide+kernel
theorem t240:zAc zAH 240 242=true:=by decide+kernel
end
theorem zMP:zCw zBo 484:=
 zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zEW) q0) q20) q40) q60) q80) q100) q120) q140) q160) q180) q200) q220) q240) q260) q280) q300) q320) q340) q360) q380) q400) q420) q440) q460) q480
theorem zNK:zCw zAH 242:=
 zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zAd (zEW) t0) t6) t12) t18) t24) t30) t36) t42) t48) t54) t60) t66) t72) t78) t84) t90) t96) t102) t108) t114) t120) t126) t132) t138) t144) t150) t156) t162) t168) t174) t180) t186) t192) t198) t204) t210) t216) t222) t228) t234) t240
noncomputable def zB9:=read zCp.2.1.1
noncomputable def late:=read zCp.2.1.2
noncomputable def zJw:=read zCp.2.2.1
theorem zMR:zEf (zCD 5 zCp.1.1) zB9 late:=
 zD0 (s:=zCp.2.1) zMP
theorem paid:Turn zB9 late zJw:=
 zNa (zOa (s:=zCp.2.1) (t:=zCp.2.2) zNK)
end KBNK.Duel.zAL
namespace KBNK.zAg
open zAn
variable {N:ℕ} (f:zAa N) {p q:Position N} {b k:Square N} {s:Node N}
 {g zAs:ℕ}
def zDn (s t:Node N):=
 t.d=s.d+f.v s.pos.blackKing t.pos.blackKing∧
 t.h=s.h+f.dy s.pos.blackKing t.pos.blackKing
theorem zJU (hq:q.legal) (hb:q.bishop=some b):
  Free (f.dx q.blackKing q.whiteKing) (f.dy q.blackKing q.whiteKing) 0 0∧
  ¬ (f.u q.blackKing b=f.dx q.blackKing q.whiteKing+f.dy q.blackKing q.whiteKing∧
    f.v q.blackKing b=f.dx q.blackKing q.whiteKing-f.dy q.blackKing q.whiteKing):=by
 constructor
 ·have a:=zDS hq
  have m:=f.metric q.whiteKing q.blackKing
  unfold zBp at a
  unfold Free zAa.dx zAa.dy
  rw [sub_zero,sub_zero]
  lia
 ·rintro ⟨u,v⟩
  apply (hq.2.2.1 b hb).1
  exact zEo f u v (by unfold zAa.dx;lia) (by unfold zAa.dy;lia)
theorem zM7 (w:whiteMove s.pos q) (col:s.zAx f) (far:9≤ |s.w f|)
  (room:f.Room s.pos.blackKing) (hf:zAs≤20)
  (lt:byte (zCm zAs (zBj g)) (s.zAy f)<124):
  (∃ r,blackMove q r∧zBq r)∨∃ t:Node N,
   blackMove q t.pos∧t.zAx f∧zDn f s t∧
   (byte g (t.zAy f):ℤ)+zAs*zAp.zAE s.pos q≤
    byte (zCm zAs (zBj g)) (s.zAy f):=by
 obtain ⟨b,k,hb,hk,dist,pu,pv,pay⟩:=zBw (g:=g) f hf col far w
 obtain ⟨a,v⟩:=zJU f w.1 hb
 have nr:0≤(zAs:ℤ)*zAp.zAE s.pos q:=by
  unfold zAp.zAE;split <;> simp
 rw [← w.2.1] at room
 rcases zM6 (g:=g) s.fits pu pv a v (by omega) with
  ⟨⟨i,j⟩,m,⟨e1,e2⟩,ok⟩ | ⟨i,j,m,ok,ne1,ne2,bd,paid⟩
 ·obtain ⟨z,x,y⟩:=room _ _ (zAb.zA1 m).1
  have eq:b=z:=zEo f e1 e2 x y
  exact .inl ⟨_,zEz f w.1 hb hk dist m x y ok (iff_of_true e1 e2),
   Or.inl (by simp [zAk,hb,eq])⟩
 obtain ⟨z,x,y⟩:=room _ _ (zAb.zA1 m).1
 change f.x z=f.x q.blackKing+i at x
 change f.y z=f.y q.blackKing+j at y
 have legal:=zEz f w.1 hb hk dist m x y ok (iff_of_false ne1 ne2)
 by_cases sh:zBq (zAk q z)
 ·exact .inl ⟨_,legal,sh⟩
 have hb':(zAk q z).bishop=some b:=by
  change (if q.bishop=some z then none else q.bishop)=some b
  split
  ·exact False.elim (sh (Or.inl (by simp only [zAk,if_pos (by assumption)])))
  exact hb
 have hk':(zAk q z).knight=some k:=by
  change (if q.knight=some z then none else q.knight)=some k
  split
  ·exact False.elim (sh (Or.inr (by simp only [zAk,if_pos (by assumption)])))
  exact hk
 let t:Node N:=⟨zAk q z,b,k,hb',hk',s.d+(i-j),s.h+j,bd,legal.1⟩
 have u:t.u f=f.u q.blackKing b+(-i-j):=by
  change f.u z b=_
  unfold zAa.u zAa.dx zAa.dy;omega
 have v:t.v f=f.v q.blackKing b+(j-i):=by
  change f.v z b=_
  unfold zAa.v zAa.dx zAa.dy;omega
 have dx:t.x f=f.dx q.blackKing q.whiteKing+-i:=by
  change f.dx z q.whiteKing=_
  unfold zAa.dx;omega
 have dy:t.y f=f.dy q.blackKing q.whiteKing+-j:=by
  change f.dy z q.whiteKing=_
  unfold zAa.dy;omega
 refine .inr ⟨t,legal,?_,?_,?_⟩
 ·unfold Node.zAx;rw [u,v]
  change (s.d+(i-j)+_)%2=1∧(s.d+(i-j)+_)%2=1
  omega
 ·change s.d+(i-j)=s.d+f.v s.pos.blackKing z∧s.h+j=s.h+f.dy s.pos.blackKing z
  rw [← w.2.1]
  unfold zAa.v zAa.dx zAa.dy
  omega
 ·unfold Node.zAy
  rw [u,v,dx,dy]
  exact (add_le_add_left (Int.ofNat_le.mpr paid) _).trans pay
end KBNK.zAg
namespace KBNK.zAg
open zAn
open zAb (P moves mark zAT zBi zCE zAG zCQ zAf zA1 Unit)
open scoped Classical
variable {u v x y d h j k:ℤ} {i g:ℕ}
def Done (x y d:ℤ):=2≤ x∨y≤ -2∨(d≤0∧x≤ -2)
def zB6 (y d:ℤ):=(d=-2∨d=0)∧2≤ y
theorem zFs (a:Fits d h):
  byte done (cell u v x y d h)=mark (Done x y d)∧
  byte zCk (cell u v x y d h)=mark (zB6 y d):=by
 have m:=zAX u v x y a
 have l:X.zAt (cell u v x y d h)=(clip 3 x+3).toNat∧
   Y.zAt (cell u v x y d h)=(clip 3 y+3).toNat:=zDw a
 have w:=atD u v x y a
 unfold Fits at a
 simp only [done,zDX,zIA,zCk,zF8,zI7,zAF,zAo,
  zAG (a:=X) m (by decide:0< X.size),zAG (a:=X) m (by decide:1< X.size),
  zAG (a:=X) m (by decide:5< X.size),zAG (a:=X) m (by decide:6< X.size),
  zAG (a:=Y) m (by decide:0< Y.size),zAG (a:=Y) m (by decide:1< Y.size),
  zAG (a:=Y) m (by decide:5< Y.size),zAG (a:=Y) m (by decide:6< Y.size),
  zAG (a:=D) m (by decide:0< D.size),zAG (a:=D) m (by decide:1< D.size),
  zAG (a:=D) m (by decide:2< D.size),zAG (a:=D) m (by decide:3< D.size),
  zAT,zBi,l.1,l.2,w]
 constructor <;> congr 1 <;> apply propext <;> simp only [Done,zB6,clip] <;> omega
theorem zJ5 (z:2≤ y):byte zCa (cell u v x y 0 0)=255:=by
 have a:Fits 0 0:=by unfold Fits;decide
 have m:=zAX u v x y a
 have l:Y.zAt (cell u v x y 0 0)=(clip 3 y+3).toNat:=(zDw a).2
 rw [zCa,zAo,zAo,zF8,zAF,zAG (a:=D) m (by decide),
  zAG (a:=H) m (by decide),zAG (a:=Y) m (by decide),zAG (a:=Y) m (by decide),
  zAT,zBi,zBi,l,atD _ _ _ _ a,atH _ _ _ _ a,mark,if_pos]
 unfold clip;lia
theorem zM5 {r:ℕ} (a:Fits d h) (hr:r≤12) (vg:zAV g=true)
  (lt:byte (zCR r g) (cell u v x y d h)<124):
  zB6 y d∧h<0∧byte (zCR r g) (cell u v x y d h)=
   byte g (cell u v x y 0 0)+r*(-h).toNat:=by
 have hi:=zAX u v x y a
 have e:=(zFs (u:=u) (v:=v) (x:=x) (y:=y) a).2
 have ah:=atH u v x y a
 have h0:=zAG (a:=H) hi (by decide:0< H.size)
 have h1:=zAG (a:=H) hi (by decide:1< H.size)
 have h2:=zAG (a:=H) hi (by decide:2< H.size)
 rw [ah] at h0 h1 h2
 have m:byte (zCk &&& (H.mask 0 ||| H.mask 1 ||| H.mask 2)) (cell u v x y d h)=
   mark (zB6 y d∧h<0):=by
  rw [zAo,e,zAF,zAF,h0,h1,h2,zAT,zAT,zBi]
  congr 1;apply propext;apply and_congr_right;intro;unfold Fits at a;omega
 simp only [zCR] at lt ⊢
 rw [zBh hi m,fail,zAi hi (by decide)] at lt
 have good:zB6 y d∧h<0:=by split at lt <;> first | assumption | omega
 refine ⟨good.1,good.2,?_⟩
 rw [zBh hi m,if_pos good,← low,zCJ hi]
 let q:=mux n (D.mask 1) (g >>> (9*(2*D.stride))) g
 have z:byte q (cell u v x y d 0)=byte g (cell u v x y 0 0):=by
  have b:Fits d 0:=⟨a.1,a.2.1,by decide,by decide⟩
  have hi':=zAX u v x y b
  unfold q
  rw [zBh hi' (zAG (a:=D) hi' (by decide)),atD _ _ _ _ b]
  rcases good.1.1 with rfl|rfl
  ·rw [if_pos (by decide),zCu]
   apply congrArg (byte g);unfold cell idx;simp only [D];omega
  ·rw [if_neg (by decide)]
 have height:byte ((H.mask 0 &&& fill n (3*r)) ||| (H.mask 1 &&& fill n (2*r)) |||
   (H.mask 2 &&& fill n r)) (cell u v x y d h)=r*(-h).toNat:=by
  rw [zAF,zAF,zAo,zAo,zAo,h0,h1,h2,mark,mark,mark]
  have hn:=good.2
  have lower:=a.2.2.1
  have cases:h=-3∨h=-2∨h=-1:=by omega
  rcases cases with rfl|rfl|rfl <;>
   norm_num [Int.toNat,Nat.and_comm 255,Axis.zA7] <;>
   rw [zAi hi (by omega)] <;> exact mul_comm _ _
 have levels:byte (mux n (H.mask 0) (q >>> (9*(3*H.stride)))
   (mux n (H.mask 1) (q >>> (9*(2*H.stride))) (q >>> (9*H.stride))))
   (cell u v x y d h)=byte g (cell u v x y 0 0):=by
  rw [zBh hi h0,zBh hi h1,← z]
  have hn:=good.2
  have lower:=a.2.2.1
  split_ifs <;> rw [zCu] <;> apply congrArg (byte q) <;>
   unfold cell idx <;> simp only [H] <;> omega
 rw [height,levels,Nat.mod_eq_of_lt]
 have z':=(zMU vg (zAX u v x y (show Fits 0 0 by unfold Fits;decide))).2
 have c:=Nat.mul_le_mul hr (show (-h).toNat≤3 by have:=a.2.2.1;omega)
 omega
end KBNK.zAg
namespace KBNK
structure Pace {n:ℕ} (σ:Type) where
 pos:σ→ Position n
 zAO:σ→ ℕ
 rate:ℕ
 zAs:ℕ
 allowance:ℕ
 exit:σ→ Prop
 zCR:σ→ σ→ ℕ→ Prop
 next:σ→ σ→ Prop
namespace Pace
variable {n:ℕ} {σ:Type} (g:Pace (n:=n) σ)
def zAV:=
 ∀ s,¬ g.exit s→
  (∃ r a,g.zCR s r a∧g.pos r=g.pos s∧
   0< g.rate*a∧g.zAO r+g.rate*a≤ g.zAO s)∨
  (∀ q,whiteMove (g.pos s) q→(q.blackInCheck∨∃ r,blackMove q r)→
   (∃ r,blackMove q r∧zBq r)∨
   ∃ r,blackMove q (g.pos r)∧g.next s r∧
    (g.zAO r:ℤ)+g.zAs*zAp.zAE (g.pos s) q≤
    (g.zAO s:ℤ)+g.allowance)
inductive Path:σ→ σ→ ℕ→ ℕ→ ℤ→ Prop where
 | done {s}:g.exit s→ Path s s 0 0 0
 | resetStep {s r u t a b k}:¬ g.exit s→ g.zCR s r a→ g.pos r=g.pos s→
   g.zAO r+g.rate*a≤ g.zAO s→ Path r u t b k→ Path s u t (a+b) k
 | round {s r u q t b k}:¬ g.exit s→ whiteMove (g.pos s) q→
   blackMove q (g.pos r)→ ¬ zBq (g.pos r)→ g.next s r→
   (g.zAO r:ℤ)+g.zAs*zAp.zAE (g.pos s) q≤
    (g.zAO s:ℤ)+g.allowance→
   Path r u t b k→ Path s u (t+1) b (zAp.zAE (g.pos s) q+k)
variable {g} {s u:σ} {t a:ℕ} {k:ℤ}
theorem play (hn:2≤ n) (v:g.zAV) {m:ℕ} (w:matesWithin m (g.pos s)):
  ∃ u j a k,j≤ m∧matesWithin j (g.pos u)∧g.Path s u (m-j) a k:=by
 induction m generalizing s with
 | zero=>simp [matesWithin] at w
 | succ m ih=>
  generalize hc:g.zAO s=c
  induction c using Nat.strong_induction_on generalizing s with
  | h c rec=>
   by_cases x:g.exit s
   ·exact ⟨s,m+1,0,0,le_rfl,w,by rw [Nat.sub_self];exact .done x⟩
   rcases v s x with ⟨r,a,z,p,h,l⟩|step
   ·obtain ⟨u,j,b,k,le,w',path⟩:=
     rec (g.zAO r) (by lia) (s:=r) (by rwa [p]) rfl
    exact ⟨u,j,a+b,k,le,w',.resetStep x z p l path⟩
   apply zCB hn w
   intro q hq all hm
   rcases step q hq hm.symm with ⟨r,hr,sr⟩|⟨r,hr,e,l⟩
   ·exact False.elim ((all r hr).1 sr)
   obtain ⟨ns,wr⟩:=all _ hr
   obtain ⟨u,j,b,k,le,w',path⟩:=ih wr
   refine ⟨u,j,b,zAp.zAE (g.pos s) q+k,by lia,w',?_⟩
   rw [show m+1-j=m-j+1 by lia]
   exact .round x hq hr ns e l path
theorem pay (p:g.Path s u t a k):g.exit u∧
  (g.zAO u:ℤ)+g.rate*(a:ℤ)+g.zAs*k≤
  (g.zAO s:ℤ)+g.allowance*(t:ℤ):=by
 induction p with
 | done e=>exact ⟨e,by simp⟩
 | resetStep _ _ _ h _ ih=>
  refine ⟨ih.1,?_⟩
  have le:=Int.ofNat_le.mpr h
  simp only [Nat.cast_add,Nat.cast_mul] at le ⊢
  linarith [ih.2]
 | round _ _ _ _ _ h _ ih=>
  refine ⟨ih.1,?_⟩
  push_cast
  linarith [ih.2]
def sum (n:ℕ) (k:Option (Square n)):ℤ:=
 match k with
 | some a=>(a.1.val:ℤ)+a.2.val
 | none=>0
theorem zLt {p q r:Position n} (w:whiteMove p q) (b:blackMove q r)
  (f:¬ zBq r):
  |sum n r.knight-sum n p.knight|≤3*zAp.zAE p q:=by
 have e:=b.2.2.2.2.1
 split at e
 ·exact False.elim (f (Or.inr e))
 rw [e]
 unfold zAp.zAE
 split
 ·rename_i h
  simp [h]
 rename_i h
 rcases w.2.2 with ⟨_,_,a⟩|⟨_,a,_⟩|⟨_,_,i,j,a,c,m⟩
 ·contradiction
 ·contradiction
 rw [a,c]
 unfold knightStep distance at m
 simp only [sum,abs_eq_max_neg]
 lia
theorem zMN (p:g.Path s u t a k):
  |sum n (g.pos u).knight-sum n (g.pos s).knight|≤3*k:=by
 induction p with
 | done=>simp
 | resetStep _ _ e _ _ ih=>rwa [e] at ih
 | round _ w b f _ _ _ ih=>
  have h:=zLt w b f
  simp only [abs_eq_max_neg] at ih h ⊢
  lia
theorem zOt (p:g.Path s u t a k):
  3*g.rate*(a:ℤ)+g.zAs* |sum n (g.pos u).knight-sum n (g.pos s).knight|≤
  3*((g.zAO s:ℤ)+g.allowance*(t:ℤ)):=by
 have h:=mul_le_mul_of_nonneg_left (zMN p) (Int.natCast_nonneg g.zAs)
 linarith [(pay p).2,Int.natCast_nonneg (g.zAO u)]
end Pace
end KBNK
namespace KBNK.zAg
open zAn
variable {N:ℕ}
def Node.home (s:Node N):Node N:=
 {s with d:=0,h:=0,fits:=by unfold Fits;decide}
abbrev Row (f:zAa N) (g:ℕ):=
 {s:Node N // s.zAx f∧byte g (s.zAy f)<124}
def exit (f:zAa N) (s:Node N):=
 Done (s.x f) (s.y f) s.d∨ |s.w f|<9∨¬ f.Room s.pos.blackKing
def zCt (f:zAa N) (g rate zAs allowance:ℕ) (stop:Node N→ Prop):
  Pace (n:=N) (Row f g) where
 pos s:=s.val.pos
 zAO s:=byte g (s.val.zAy f)
 rate:=rate
 zAs:=zAs
 allowance:=allowance
 exit s:=exit f s.val∨stop s.val
 zCR s t m:=t.val=s.val.home∧s.val.d≤0∧s.val.h<0∧m=(-s.val.h).toNat∧0< rate
 next s t:=zDn f s.val t.val
def zG1 (f:zAa N) (g:ℕ):=
 zCt f g 0 1 0 (fun s=>zB6 (s.y f) s.d)
variable {f:zAa N} {g rate zAs allowance stop:ℕ}
theorem zJa (hf:zAs≤20) (s:Row f g)
  (ok:¬ exit f s.val)
  (lt:byte (zCm zAs (zBj g)) (s.val.zAy f)<124)
  (pay:byte (zCm zAs (zBj g)) (s.val.zAy f)≤
   byte g (s.val.zAy f)+allowance)
  (q:Position N) (w:whiteMove s.val.pos q):
  (∃ r,blackMove q r∧zBq r)∨
   ∃ t:Row f g,blackMove q t.val.pos∧zDn f s.val t.val∧
    (byte g (t.val.zAy f):ℤ)+zAs*zAp.zAE s.val.pos q≤
     (byte g (s.val.zAy f):ℤ)+allowance:=by
 unfold exit at ok
 push Not at ok
 rcases zM7 f w s.property.1 ok.2.1 ok.2.2 hf lt with z|⟨t,b,col,move,h⟩
 ·exact Or.inl z
 have nz:0≤(zAs:ℤ)*zAp.zAE s.val.pos q:=by unfold zAp.zAE;split <;> simp
 exact .inr ⟨⟨t,col,by omega⟩,b,move,by simpa using h.trans (Int.ofNat_le.mpr pay)⟩
theorem zMB (st:zD7 stop=stop):(zG1 f stop).zAV:=by
 intro s e
 change ¬ (exit f s.val∨zB6 (s.val.y f) s.val.d) at e
 obtain ⟨ok,no⟩:=not_or.mp e
 have nd:¬ Done (s.val.x f) (s.val.y f) s.val.d:=fun t=>ok (.inl t)
 have h:=zFs (u:=s.val.u f) (v:=s.val.v f) (x:=s.val.x f)
  (y:=s.val.y f) s.val.fits
 have lim:=s.property.2
 have zAq:=zNA (s.val.zEw f) st lim (by
  rw [Node.zAy,zAF,h.1,h.2,zAb.zAT,zAb.mark,if_neg (not_or.mpr ⟨nd,no⟩)])
 right
 intro q w _
 exact zJa (allowance:=0) (by decide:1≤20) s ok (zAq.trans_lt lim) zAq q w
theorem zNb (cert:zAw stop rate zAs g=true)
  (hr:rate≤12) (hf:zAs≤20) (finish:Node N→ Prop):
  (zCt f g rate zAs 4 finish).zAV:=by
 intro s e
 change ¬ (exit f s.val∨finish s.val) at e
 have ok:=(not_or.mp e).1
 have nd:¬ Done (s.val.x f) (s.val.y f) s.val.d:=fun t=>ok (.inl t)
 have m:=(zFs (u:=s.val.u f) (v:=s.val.v f) (x:=s.val.x f)
  (y:=s.val.y f) s.val.fits).1
 have lt:=s.property.2
 have h:=zId (s.val.zEw f) cert lt (by rw [Node.zAy,m,zAb.mark,if_neg nd])
 rcases h.2 with ⟨a,b⟩|⟨r,b⟩
 ·right
  intro q w _
  exact zJa (allowance:=4) hf s ok a b q w
 left
 have zBr:=cert
 simp only [zAw,Bool.and_eq_true] at zBr
 obtain ⟨z,neg,eq⟩:=zM5 s.val.fits hr zBr.1.1 (b.trans_lt lt)
 have le:byte g (s.val.home.zAy f)+rate*(-s.val.h).toNat≤ byte g (s.val.zAy f):=
  eq.symm.le.trans b
 have col:s.val.home.zAx f:=by
  obtain ⟨a,c⟩:=s.property.1
  change (0+s.val.u f)%2=1∧(0+s.val.v f)%2=1
  unfold zB6 at z
  lia
 refine ⟨⟨s.val.home,col,by lia⟩,(-s.val.h).toNat,⟨rfl,?_,neg,rfl,r⟩,rfl,
  Nat.mul_pos r (by lia),le⟩
 unfold zB6 at z;lia
theorem zNC {s:Node N} (cert:zAw stop rate zAs g=true)
  (d:s.d=0) (h:s.h=0) (y:2≤ s.y f):byte g (s.zAy f)≤108:=by
 apply zNB cert (s.zEw f)
 rw [Node.zAy,d,h]
 exact zJ5 y
theorem zKe {s:Node N} (cert:zAw stop rate zAs g=true)
  (ok:¬ exit f s) (b:byte g (s.zAy f)<124):byte stop (s.zAy f)<124:=by
 apply (zId (s.zEw f) cert b _).1
 have nd:¬ Done (s.x f) (s.y f) s.d:=fun t=>ok (.inl t)
 rw [Node.zAy,(zFs s.fits).1,zAb.mark,if_neg nd]
theorem zCV {finish:Node N→ Prop} {s u:Row f g} {t a:ℕ} {k:ℤ}
  (p:(zCt f g rate zAs allowance finish).Path s u t a k):
  0≤ k∧k≤ t∧(a:ℤ)≤ t+(3-s.val.h)∧
  f.dy s.val.pos.blackKing u.val.pos.blackKing=u.val.h-s.val.h-a∧
  f.v s.val.pos.blackKing u.val.pos.blackKing≤ u.val.d-s.val.d∧
  |(f.x u.val.knight+f.y u.val.knight)- (f.x s.val.knight+f.y s.val.knight)|≤3*k:=by
 induction p with
 | @done s _=>
  have:=s.val.fits.2.2.2
  simp only [zAa.v,zAa.dx,zAa.dy,abs_eq_max_neg];lia
 | @resetStep s r u t a b k _ step _ _ _ ih=>
  change r.val=s.val.home∧s.val.d≤0∧s.val.h<0∧a=(-s.val.h).toNat∧0< rate at step
  have bh:-3≤ s.val.h:=s.val.fits.2.2.1
  have hu:u.val.h≤3:=u.val.fits.2.2.2
  rw [step.1] at ih
  simp only [Node.home,zAa.v,zAa.dx,zAa.dy,abs_eq_max_neg] at ih ⊢
  lia
 | @round s r u q t a k _ w b ns step _ _ ih=>
  change whiteMove s.val.pos q at w
  change blackMove q r.val.pos at b
  change ¬ zBq r.val.pos at ns
  change zDn f s.val r.val at step
  have nk:0≤ zAp.zAE s.val.pos q∧zAp.zAE s.val.pos q≤1:=by
   unfold zAp.zAE;split <;> decide
  have rk:q.knight=some r.val.knight:=zBU (b.2.2.2.2.1.symm.trans r.val.hk)
  have proj: |(f.x r.val.knight+f.y r.val.knight) -
    (f.x s.val.knight+f.y s.val.knight)|≤3*zAp.zAE s.val.pos q:=by
   unfold zAp.zAE
   split
   ·rename_i eq
    rw [eq,s.val.hk,Option.some.injEq] at rk
    simp [rk]
   rename_i ne
   rcases w.2.2 with ⟨_,_,e⟩|⟨_,e,_⟩|⟨_,_,i,j,hi,hj,m⟩
   ·contradiction
   ·contradiction
   rw [s.val.hk,Option.some.injEq] at hi
   rw [rk,Option.some.injEq] at hj
   subst i j
   have v:=leap f s.val.pos.blackKing m
   simp only [zAa.u,zAa.dx,zAa.dy,abs_eq_max_neg] at v ⊢
   lia
  have stepY:f.y s.val.pos.blackKing-1≤ f.y r.val.pos.blackKing:=by
   have m:=f.lip b.2.2.1
   rw [w.2.1] at m
   unfold zAb.Unit at m
   lia
  obtain ⟨m,bh⟩:=step
  have hu:u.val.h≤3:=u.val.fits.2.2.2
  have hs:-3≤ s.val.h:=s.val.fits.2.2.1
  simp only [zCt,zAa.v,zAa.dx,zAa.dy,abs_eq_max_neg] at proj m bh ih ⊢
  lia
theorem zF5 {finish:Node N→ Prop} {s u:Row f g} {t a:ℕ} {k:ℤ}
  (p:(zCt f g 0 zAs allowance finish).Path s u t a k):a=0:=by
 induction p with
 | done=>rfl
 | resetStep _ z _ _ _ _=>simp [zCt] at z
 | round _ _ _ _ _ _ _ ih=>exact ih
def proj (f:zAa N) (s:Node N):ℤ:=f.x s.knight+f.y s.knight
structure zDs (st:ℕ) (g rate zAs:ℕ):Prop where
 stable:zD7 st=st
 zBr:zAw st rate zAs g=true
 rateLimit:rate≤12
 chargeLimit:zAs≤20
theorem zHt:zDs zC8 zC7 0 12:=
 ⟨zHh.2,zNG,by decide,by decide⟩
theorem zLJ:zDs zC8 zIF 6 20:=
 ⟨zHh.2,zLK,by decide,by decide⟩
theorem zJl:zDs zC8 slow 12 16:=
 ⟨zHh.2,zNw,by decide,by decide⟩
end KBNK.zAg
namespace KBNK.Duel.zAL
open zAg (Node)
variable {N m:ℕ} (f:zAa N) {s t:Node N} {e j g:zAm} {d h:ℤ}
theorem zHY {a b:Cell} (v:zBe a b):
  |b.w-a.w|≤3*(toll a b:ℤ)∧ |b.z-a.z|≤3*(toll a b:ℤ):=by
 cases v with
 | king=>simp
 | bishop=>simp
 | knight i k mv=>
  have r:(a.w+(i+k)+a.u)%2≠(a.w+a.u)%2∧ |i+k|≤3∧ |i-k|≤3:=by
   simp only [zAb.zA2,List.mem_cons,Prod.ext_iff,List.not_mem_nil,or_false] at mv
   rw [abs_eq_max_neg,abs_eq_max_neg]
   omega
  have t:decide ((a.w+a.u)%2=0)≠decide ((a.w+(i+k)+a.u)%2=0):=by
   intro eq
   have u:=Bool.eq_iff_iff.mp eq
   simp only [decide_eq_true_eq] at u
   omega
  rw [toll,if_neg (show side a≠side {a with w:=a.w+(i+k),z:=a.z+(i-k)} from t),
   Nat.cast_one,mul_one]
  simp only [add_sub_cancel_left]
  exact r.2
theorem zOm (ok:Turn e j g) (hn:2≤ N) (w:matesWithin (m+1) s.pos)
  (l:s.pos.legal) (far:10≤ s.w f) (zAZ:f.Room s.pos.blackKing)
  (v:Area d h) (r:zAO g (view f s) d h<60) (u:¬zCY e (view f s) d)
  (zCh:(s.v f+d)%2=1):
  ∃ t:Node N,∃ d' h',matesWithin m t.pos∧t.pos.legal∧
   d'=d+f.v s.pos.blackKing t.pos.blackKing∧h'=h+f.dy s.pos.blackKing t.pos.blackKing∧
   (t.v f+d')%2=1∧Area d' h'∧zAO g (view f t) d' h'<60∧s.w f-5≤ t.w f∧
   2*|f.u s.knight t.knight|+(zAO g (view f t) d' h':ℤ)≤ zAO g (view f s) d h+1∧
   2*|f.v s.knight t.knight|+(zAO g (view f t) d' h':ℤ)≤ zAO g (view f s) d h+1:=by
 apply zCB hn w
 intro q mv all _
 obtain ⟨b,rfl,ac⟩:=act f mv
 obtain ⟨i,k,mv',free,eq,good⟩:=(ok.2 _ _ _ v r u).2 (zDj f l) _ (zDj f mv.1) ac
 have unit:zAb.Unit i k:=(zAb.zA1 mv').1
 obtain ⟨z,ex,ey⟩:=zAZ i k unit
 have x:=ex.trans (congrArg (fun a=>f.x a+i) mv.2.1.symm)
 have y:=ey.trans (congrArg (fun a=>f.y a+k) mv.2.1.symm)
 have a:=zHY ac
 have tl:toll (view f s) (view f b)≤1:=by unfold toll;split <;> decide
 have high:6≤ |f.u b.pos.blackKing b.knight|:=by
  change 6≤ |b.w f|
  simp only [view,abs_eq_max_neg] at a tl
  rw [abs_eq_max_neg];lia
 have leg:=zAg.zEz f mv.1 b.hb b.hk high mv' x y free eq
 obtain ⟨ns,win⟩:=all _ leg
 obtain ⟨nt,t,et,vt⟩:=zFA f x y ns leg.1
 have p:=good.resolve_left (fun h=>nt (.inl (by simp only [Cell.shift];lia)))
 have e1:f.dx s.pos.blackKing t.pos.blackKing=i:=by rw [et];simp [zAk,zAa.dx,ex]
 have e2:f.dy s.pos.blackKing t.pos.blackKing=k:=by rw [et];simp [zAk,zAa.dy,ey]
 have col:(b.v f+d)%2=1:=by
  have ch:∀ {v a:Cell},zBe v a→(v.v+d)%2=1→(a.v+d)%2=1:=by
   intro v a h p
   cases h <;> dsimp only <;> lia
  exact ch ac zCh
 have cp:t.v f=b.v f-(i-k):=congrArg Cell.v vt
 refine ⟨t,d+i-k,h+k,et.symm ▸ win,et.symm ▸ leg.1,by rw [zAa.v,e1,e2];lia,
  by rw [e2],by lia,p.1,by rw [vt];exact p.2.1,?_⟩
 have pay:=p.2.2
 rw [← vt] at pay
 have bw:t.w f=b.w f-(i+k):=congrArg Cell.w vt
 have bz:f.v t.pos.blackKing t.knight=f.v b.pos.blackKing b.knight-(i-k):=
  congrArg Cell.z vt
 have turn:=mv.2.1
 unfold zAb.Unit at unit
 simp only [view,Node.w,zAa.u,zAa.v,zAa.dx,zAa.dy,turn,abs_eq_max_neg] at a bw bz e1 e2 ⊢
 simp only [view,Node.w,zAa.u,zAa.v,zAa.dx,zAa.dy,turn] at pay tl
 lia
def zCe (f:zAa N) (e j:zAm) (s t:Node N) (r:ℕ) (B:ℤ):=
 let d:=f.v s.pos.blackKing t.pos.blackKing
 Area d (8+f.dy s.pos.blackKing t.pos.blackKing)∧
 (t.v f+d)%2=1∧B-4≤ t.w f∧(zCY e (view f t) d∨(t.w f≤ B∧Late e j (view f t) d))∧
 2*|f.u s.knight t.knight|≤(r:ℤ)+30∧2*|f.v s.knight t.knight|≤(r:ℤ)+30
theorem zOl (ok:Turn e j g) (hn:2≤ N) (win:matesWithin m s.pos)
  (l:s.pos.legal) (y:2≤ s.y f) (c:s.u f%2=1) (zAZ:f.zAN s 10)
  {B:ℤ} (zAR:10≤ B) (far:B-4≤ s.w f):
  ∃ t:Node N,∃ k≤ m,matesWithin k t.pos∧t.pos.legal∧zCe f e j s t (m-k) B:=by
 let D:=fun t:Node N=>f.v s.pos.blackKing t.pos.blackKing
 let H:=fun t:Node N=>8+f.dy s.pos.blackKing t.pos.blackKing
 let V:=fun t:Node N=>(zAO g (view f t) (D t) (H t):ℤ)
 suffices ∀ i≤ m,∀ t:Node N,matesWithin i t.pos→ t.pos.legal→
   Area (D t) (H t)→ V t<60→(t.v f+D t)%2=1→ B-4≤ t.w f→
   2*|f.u s.knight t.knight|+V t≤(m:ℤ)-i+30→
   2*|f.v s.knight t.knight|+V t≤(m:ℤ)-i+30→
   ∃ t:Node N,∃ k≤ m,matesWithin k t.pos∧t.pos.legal∧zCe f e j s t (m-k) B by
  have h:=ok.1 (view f s) y c
  have v:V s≤30:=by
   simpa [V,D,H,zAa.v,zAa.dx,zAa.dy] using h
  refine this m le_rfl s win l (by simp [D,H,Area,zAa.v,zAa.dx,zAa.dy]) (by lia) ?_ far ?_ ?_
  ·simp only [Node.u,Node.v,D,zAa.v,zAa.u,zAa.dx,zAa.dy] at c ⊢;lia
  all_goals simp [zAa.u,zAa.v,zAa.dx,zAa.dy,v]
 intro i
 induction i with
 | zero=>intro _ t h;simp [matesWithin] at h
 | succ i ih=>
  intro li t w lt room cap col lag x z
  have zAq:zAO g (view f t) (D t) (H t)<60:=by unfold V at cap;lia
  have leave (e':zCY e (view f t) (D t)∨(t.w f≤ B∧Late e j (view f t) (D t))):
    ∃ t:Node N,∃ k≤ m,matesWithin k t.pos∧t.pos.legal∧zCe f e j s t (m-k) B:=by
   have:0≤ V t:=by unfold V;lia
   exact ⟨t,i+1,li,w,lt,room,col,lag,e',by lia,by lia⟩
  by_cases u:zCY e (view f t) (D t)
  ·exact leave (.inl u)
  by_cases b:t.w f≤ B
  ·exact leave (.inr ⟨b,(ok.2 _ _ _ room zAq u).1⟩)
  have rm:f.Room t.pos.blackKing:=by
   apply zAZ
   simp only [D,H,Area,zAa.v,zAa.Near,abs_eq_max_neg] at room ⊢;lia
  obtain ⟨r,d,h,wr,lr,dx,dy,cp,ar,cr,fr,px,pz⟩:=
   zOm f ok hn w lt (by lia) rm room zAq u col
  have rr:d=D r∧h=H r:=by
   simp only [D,H,zAa.v,zAa.dx,zAa.dy] at dx dy ⊢;lia
  obtain ⟨rfl,rfl⟩:=rr
  change 2*|f.u t.knight r.knight|+V r≤ V t+1 at px
  change 2*|f.v t.knight r.knight|+V r≤ V t+1 at pz
  refine ih (by lia) r wr lr ar (by unfold V;lia) cp (by lia) ?_ ?_
  ·clear*- px x
   simp only [zAa.u,zAa.dx,zAa.dy,abs_eq_max_neg] at px x ⊢;lia
  ·clear*- pz z
   simp only [zAa.v,zAa.dx,zAa.dy,abs_eq_max_neg] at pz z ⊢;lia
end KBNK.Duel.zAL
namespace KBNK.zAa
open zAg (Node)
open zAb zAn
variable {N:ℕ} (f:zAa N) {b r:Square N} {p q:Position N}
theorem zKR {l:ℤ} {g:ℕ} (e:zBD g) (h:f.Fit l p) (room:f.Room p.blackKing)
  (w:whiteMove p q) (far:∀ z,kingStep p.blackKing z→ zBp q.whiteKing z):
  ∃ u,blackMove q u∧(zBq u∨f.Fit l u∧
   (f.zBt l g).G u+6*zAp.zBc p q≤(f.zBt l g).G p+6*f.dx p.blackKing u.blackKing):=by
 obtain ⟨a,b,r,hb,hr,c⟩:=h
 obtain ⟨b',r',t,hb',hr',act,wt,k,nn⟩:=f.act w hb hr
 obtain ⟨c',pu,pv⟩:=f.zCh act c
 have pay:=e.zAs a act
 have lim:=(e.zCs (zAX (f.u p.blackKing b) (f.v p.blackKing b)
  (f.dx p.blackKing r) (f.dy p.blackKing r) a)).2
 obtain ⟨i,j,m,v⟩:=e.zCl.zA5 a pu pv (x:=f.dx p.blackKing r') (y:=f.dy p.blackKing r')
  (by lia)
 obtain ⟨z,ex,ey⟩:=room i j (zA1 m).1
 have next:=f.land (q:=q) (l:=l) (g:=g) (m:=byte (zAK g) (f.code l p.blackKing b' r'))
  w.1 hb' hr' c' m (by rw [w.2.1];exact ex) (by rw [w.2.1];exact ey)
  (.inr (far z (f.step m ex ey))) (by rw [w.2.1];exact v)
 refine ⟨zAk q z,next.1,next.2.imp_right ?_⟩
 rintro ⟨dom,pr⟩
 refine ⟨dom,?_⟩
 rw [f.zAD hb hr]
 change _≤ _+6*(f.x z-f.x p.blackKing)
 unfold code at pr ⊢
 lia
variable (a:zAa N) {s:Node N} {m L:ℕ}
theorem zMM {o z:Square N} {r:ℤ} (x: |f.dx o z|≤ r) (y: |f.dy o z|≤ r):
  |a.dx o z|≤ r:=by
 have:=f.metric z o
 have:=a.metric z o
 unfold dx dy at*
 lia
theorem zJr (w:whiteMove p q):
  0≤ zAp.zBc p q∧f.x q.whiteKing≤ f.x p.whiteKing+zAp.zBc p q:=by
 unfold zAp.zBc
 rcases w.2.2 with ⟨mv,_⟩|⟨eq,_⟩|⟨eq,_⟩
 ·rw [if_neg mv.1.symm]
  have:=f.lip mv
  unfold zAb.Unit at this
  lia
 all_goals rw [eq,if_pos rfl];lia
theorem zOn {g:ℕ} (e:zBD g) (hn:2≤ N) (w:matesWithin m s.pos)
  (lead:s.x a≤ -3*(L:ℤ)-120) (lane:f.Lane s L):
  ∃ (t:Node N) (j:ℕ),j≤ m∧matesWithin j t.pos∧
   f.dx s.pos.blackKing t.pos.blackKing=L∧ |f.v s.pos.blackKing t.pos.blackKing|≤16∧
   t.x a≤ -50:=by
 let o:=s.pos.blackKing
 let l:=f.x o-f.y o+8-(f.v o s.bishop+1)%2
 have init:f.Fit l s.pos:=by
  refine ⟨?_,s.bishop,s.knight,s.hb,s.hk,?_⟩ <;>
   simp only [zAv,l,o,v,dx,dy] <;> lia
 let cost (p:Position N):=(f.zBt l g).G p+6*((L:ℤ)-f.dx o p.blackKing)
 suffices ∀ k p,matesWithin k p→ p.legal→ f.Fit l p→ f.dx o p.blackKing≤ L→
   cost p≤6*((L:ℤ)+14)→6*a.dx o p.whiteKing+cost p≤ -6*(2*(L:ℤ)+100)→
   ∃ (t:Node N) (j:ℕ),j≤ k∧matesWithin j t.pos∧
    f.dx o t.pos.blackKing=L∧ |f.v o t.pos.blackKing|≤16∧t.x a≤ -50 by
  have z:=(f.zAW e init).2.1
  apply this m _ w s.legal init <;> simp only [cost,o,Node.x,dx] at lead ⊢ <;> lia
 intro k
 induction k with
 | zero=>intro p h;simp [matesWithin] at h
 | succ k ih=>
  intro p win lg fit dxp bound sep
  have low:=(f.zAW e fit).1
  have range:=fit.1
  have base:-8≤ f.zAv l o∧f.zAv l o≤8:=init.1
  have side: |f.v o p.blackKing|≤16:=by
   simp only [zAv,v,dx,dy,abs_eq_max_neg] at range base ⊢;lia
  have lo:-12≤ f.dx o p.blackKing:=by unfold cost at bound;lia
  have dist: |a.dx o p.blackKing|≤ L+28:=by
   apply f.zMM <;> simp only [v,abs_eq_max_neg] at side ⊢ <;> lia
  have kk:a.x p.whiteKing+50≤ a.x p.blackKing:=by
   unfold cost at sep
   unfold dx at*
   rw [abs_eq_max_neg] at dist;lia
  by_cases atEnd:f.dx o p.blackKing=L
  ·obtain ⟨_,b,r,hb,hr,_⟩:=fit
   exact ⟨⟨p,b,r,hb,hr,0,0,(by unfold zAg.Fits;decide),lg⟩,_,le_rfl,win,atEnd,side,
    show a.x p.whiteKing-a.x p.blackKing≤ -50 by lia⟩
  apply zCB hn win
  intro q act all _
  obtain ⟨kl,ku⟩:=a.zJr act
  have far:∀ z,kingStep p.blackKing z→ zBp q.whiteKing z:=by
   intro z mv
   have:=a.lip mv
   have cap:zAp.zBc p q≤1:=by unfold zAp.zBc;split <;> lia
   apply a.far
   unfold zAb.Unit at this;lia
  obtain ⟨r,br,n⟩:=f.zKR e fit (lane _ (by change -24≤ f.dx o _;lia) (by change f.dx o _< _;lia) (side.trans (by decide))) act far
  obtain ⟨ns,wr⟩:=all r br
  obtain ⟨dom,pay⟩:=n.resolve_left ns
  have gain:cost r+6*zAp.zBc p q≤ cost p:=by
   simp only [cost,dx] at pay ⊢;lia
  have st:=f.lip br.2.2.1
  rw [act.2.1] at st
  have hit:f.dx o r.blackKing≤ L:=by
   simp only [zAb.Unit,dx] at st dxp atEnd ⊢;lia
  have ne:6*a.dx o r.whiteKing+cost r≤ -6*(2*(L:ℤ)+100):=by
   rw [br.2.1]
   unfold dx at sep ⊢;lia
  obtain ⟨t,j,u,h⟩:=ih _ wr br.1 dom hit (by lia) ne
  exact ⟨t,j,by lia,h⟩
end KBNK.zAa
namespace KBNK.zAa
open zAg (Node)
variable {N m:ℕ} (f:zAa N) {s t:Node N} {L e c:ℤ}
def Wide (s:Node N) (L:ℤ):=
 ∀ z,-24≤ f.dx s.pos.blackKing z→ f.dx s.pos.blackKing z< L→
  |f.v s.pos.blackKing z|≤120→ f.Room z
structure zEb (s t:Node N) (L:ℤ):Prop where
 low:L-13≤ f.dx s.pos.blackKing t.pos.blackKing
 high:f.dx s.pos.blackKing t.pos.blackKing≤ L
 tilt: |f.v s.pos.blackKing t.pos.blackKing|≤90
 lead:t.x f≤ -2
 moves: |f.dx s.knight t.knight|≤750-18*t.x f
 sum: |f.u s.knight t.knight|≤750-18*t.x f
theorem zDN.knight (a:f.zDN s t e L):
  |f.dx s.knight t.knight|≤700-18*t.x f:=by
 have h:=a.sum
 have k:=a.diff
 simp only [u,v,abs_eq_max_neg] at h k ⊢
 lia
theorem zDN.zGJ (a:f.zDN s t e L):f.zEb s t L:=by
 have:=a.range
 have:=a.shift
 refine ⟨by rw [a.east];lia,a.east.le,?_,a.king.1,by linarith [a.knight f],by linarith [a.sum]⟩
 rw [abs_eq_max_neg];lia
theorem zIc (hn:2≤ N) (w:matesWithin m s.pos) (lead:s.x f≤ -2)
  (far:20≤ |f.v s.pos.blackKing s.knight|∨s.w f≤ -10)
  (len:13≤ L) (lane:∀ z,-24≤ f.dx s.pos.blackKing z→ f.dx s.pos.blackKing z< L→
   |f.v s.pos.blackKing z|≤50→ f.Room z) (col:f.Hue s c):
  ∃ (t:Node N) (j:ℕ),j< m∧matesWithin j t.pos∧
   L-13≤ f.dx s.pos.blackKing t.pos.blackKing∧f.dx s.pos.blackKing t.pos.blackKing≤ L∧
   |f.v s.pos.blackKing t.pos.blackKing|≤9∧t.x f≤ -2∧
   |f.dx s.knight t.knight|≤715-18*t.x f∧
   |f.u s.knight t.knight|≤715-18*t.x f:=by
 have c1:=col.1
 have c2:=col.2.1
 have path:f.zDr s c L.toNat:=by
  intro z r i j x y
  apply lane <;> simp only [v,x,y,abs_eq_max_neg] <;> omega
 have rm:=lane s.pos.blackKing (by simp [dx]) (by simp [dx];omega) (by simp [v,dx,dy])
 obtain ⟨r,k,a,lt,wk,h,g,b,u,p⟩:=f.zFJ hn w col lead (by omega:0< L.toNat)
  rm path (g:=5) (by decide) (by rcases far with i|i;left;omega;right;omega)
 have x:=g.east
 have y:=g.north
 have lo:=g.low
 have q:=g.king
 have sm:=g.sum
 have df:=g.diff
 have n: |f.dx s.knight r.knight|≤15:=by
  simp only [zAa.u,v,abs_eq_max_neg] at sm df ⊢;omega
 by_cases endNow:L-13≤(m-k:ℕ)
 ·refine ⟨r,k,lt,wk,?_⟩
  simp only [v,x,y,abs_eq_max_neg] at n sm ⊢;omega
 have zBN:=f.zGL h (by omega)
 have road:f.Lane r (L-(m-k:ℕ)):=by
  intro z i j d
  apply lane <;> simp only [v,dx,dy,abs_eq_max_neg] at x y i j d ⊢ <;> omega
 obtain ⟨t,j,jk,_,wj,arr⟩:=f.zEK hn wk zBN (by omega) road
 have hx:=arr.east
 have hy:=arr.shift
 have ki:=arr.king
 have mv:=arr.knight f
 have us:=arr.sum
 refine ⟨t,j,by omega,wj,?_⟩
 simp only [zAa.u,v,dx,dy,abs_eq_max_neg] at x y hx hy mv n sm us ⊢;omega
open zAb zAn
theorem zNI (lead:s.x f≤ -14) (h:f.Hue s c):f.Gate s (c-8):=by
 have b:-8≤ c-8∧c-8≤8:=by unfold Hue at h;lia
 apply f.zEv b (by unfold Hue at h;lia)
 have le:∀ i,byte (zA4 grid i) (cell (s.u f) (s.v f) (f.dx s.pos.blackKing s.knight)
   (f.dy s.pos.blackKing s.knight) (c-8))≤84:=by
  intro i
  induction i with
  | zero=>
   rw [zA4,Function.iterate_zero_apply]
   exact (zEt.zCs (zAX _ _ _ _ b)).2
  | succ i ih=>
   rw [zA4,Function.iterate_succ_apply',zAb.zBb,zBL (zAX _ _ _ _ b)]
   exact (min_le_left _ _).trans ih
 have t:=le 12
 rw [zEC] at t
 lia
def Can (s:Node N):=s.x f≤ -2∧
 (s.x f≤ -14∨20≤ |f.v s.pos.blackKing s.knight|∨20≤ |s.w f|)
theorem fly (hn:2≤ N) (w:matesWithin m s.pos) (ok:f.Can s)
  (len:100≤ L) (lane:f.Wide s L):
  ∃ (t:Node N) (j:ℕ),j< m∧matesWithin j t.pos∧f.zEb s t L:=by
 let c:=(s.v f+1)%2
 have col:f.Hue s c:=by unfold Hue c;lia
 have c1:=col.1
 have c2:=col.2.1
 obtain ⟨lead,k⟩:=ok
 by_cases side:20≤ |f.v s.pos.blackKing s.knight|
 ·obtain ⟨t,j,h,wj,x,y,v1,q,u1,u2⟩:=f.zIc hn w lead (.inl side) (by lia:13≤ L)
   (fun z a b r=>lane z a b (by lia)) col
  exact ⟨t,j,h,wj,x,y,by lia,q,by lia,by lia⟩
 have rm:=lane s.pos.blackKing (by simp [dx]) (by simp [dx];lia) (by simp [v,dx,dy])
 by_cases ahead:20≤ |s.w f|
 ·have path:f.flip.zDr s c 30:=by
   intro z r i j x y
   apply f.zFu
   apply lane <;> simp only [flip,v,dx,dy,abs_eq_max_neg] at x y ⊢ <;> lia
  have far:4+3*5+c≤ |f.flip.v s.pos.blackKing s.knight|:=by
   simp only [flip,Node.w,u,v,dx,dy,abs_eq_max_neg] at ahead ⊢;lia
  obtain ⟨r,i,a,hi,wi,h,g,b,u1,p⟩:=f.flip.zFJ hn w (f.zGK col) lead
   (by decide:0<30) (f.zFu rm) path (g:=5) (by decide) (.inl far)
  have x:=g.east
  have y:=g.north
  have q:r.x f+a≤ s.x f:=g.king
  have lo:=g.low
  have sm:=g.sum
  have df:=g.diff
  have n: |f.dx s.knight r.knight|≤15:=by
   simp only [flip,zAa.u,v,dx,dy,abs_eq_max_neg] at sm df ⊢;lia
  have col':f.Hue r 0:=by
   simp only [Hue,Node.v,flip,v,dx,dy] at h ⊢;lia
  have shift {z} (e:-24≤ f.dx r.pos.blackKing z)
    (b:f.dx r.pos.blackKing z< L-(m-i:ℕ)) (d: |f.v r.pos.blackKing z|≤50):f.Room z:=by
   apply lane <;> simp only [flip,v,dx,dy,abs_eq_max_neg] at x y e b d ⊢ <;> lia
  have next:∃ t:Node N,∃ j< i,matesWithin j t.pos∧
    L-(m-i:ℕ)-13≤ f.dx r.pos.blackKing t.pos.blackKing∧
    f.dx r.pos.blackKing t.pos.blackKing≤ L-(m-i:ℕ)∧
    |f.v r.pos.blackKing t.pos.blackKing|≤9∧t.x f≤ -2∧
    |f.dx r.knight t.knight|≤715-18*t.x f∧
   |f.u r.knight t.knight|≤715-18*t.x f:=by
   rcases b with b|b
   ·apply f.zIc hn wi (by lia) _ (by lia) (fun _=>shift) col'
    left
    simp only [flip,zAa.u,v,dx,dy,abs_eq_max_neg] at sm side x y ⊢;lia
   obtain ⟨t,j,l,d,wj,ar⟩:=f.zEK hn wi (f.zGL col' (by lia))
    (by lia:13≤ L-(m-i:ℕ)) (fun _ e u v1=>shift e u (by lia))
   have:=ar.east
   have:=ar.shift
   exact ⟨t,j,by lia,wj,by lia,by lia,by rw [abs_eq_max_neg];lia,
    ar.king.1,by linarith [ar.knight f],by linarith [ar.sum]⟩
  obtain ⟨t,j,jl,wj,h1,h2,h3,h4,h5,h6⟩:=next
  refine ⟨t,j,by lia,wj,?_,?_,?_,h4,?_,?_⟩ <;>
   simp only [flip,zAa.u,v,dx,dy,abs_eq_max_neg] at x y h1 h2 h3 h5 h6 n df ⊢ <;> lia
 have hi:=(k.resolve_right (fun h=>h.elim side ahead))
 obtain ⟨t,j,l,d,wj,ar⟩:=f.zEK hn w (f.zNI hi col)
  (by lia:13≤ L) (fun z x y h=>lane z x y (by lia))
 exact ⟨t,j,by lia,wj,ar.zGJ f⟩
end KBNK.zAa
namespace KBNK.zAa
open zAg (Node)
variable {N m:ℕ} (f:zAa N) {s t:Node N} {L e:ℤ} {R:ℕ}
def zBJ (s:Node N):=
 s.x f≤ -2∧(s.x f≤ -14∨20≤ |f.dx s.pos.blackKing s.knight|)
theorem zC1 (h:f.zBJ s):f.Can s∧f.flip.Can s:=by
 unfold zBJ at h
 simp only [Can,flip,Node.x,Node.w,u,v,dx,dy,abs_eq_max_neg] at h ⊢
 lia
theorem zDM (a:f.zEb s t L) (d:1050≤ |f.dx s.pos.blackKing s.knight-L|):
  f.zBJ t:=by
 refine ⟨a.lead,?_⟩
 have x:=a.low
 have y:=a.high
 have k:=a.moves
 simp only [dx,abs_eq_max_neg] at x y d k ⊢
 lia
theorem zHg (h:f.zAN s R) (l:0≤ L) (b:L+150≤ R):f.Wide s L:=by
 intro z a c d
 apply h
 simp only [Near,v,abs_eq_max_neg] at d ⊢;lia
theorem zEb.near (a:f.zEb s t L) (lo:100≤ L) (hi:L+90≤ R):
  f.Near s.pos.blackKing t.pos.blackKing R:=by
 have i:=a.low
 have j:=a.high
 have k:=a.tilt
 simp only [Near,v,abs_eq_max_neg] at k ⊢;lia
theorem zH8 (hn:2≤ N) (w:matesWithin m s.pos) (zCP:f.Gate s e)
  (rm:f.zAN s 4200):
  ∃ t:Node N,∃ j< m,matesWithin j t.pos∧f.Near s.pos.blackKing t.pos.blackKing 4090∧
   f.zBJ t:=by
 obtain ⟨z,lo,hi,d⟩:∃ z:ℤ,1900≤ z∧z≤4000∧1050≤ |f.dx s.pos.blackKing s.knight-z|:=by
  by_cases h:f.dx s.pos.blackKing s.knight≤2950
  ·exact ⟨4000,by decide,by decide,by rw [abs_eq_max_neg];lia⟩
  exact ⟨1900,by decide,by decide,by rw [abs_eq_max_neg];lia⟩
 have road:=f.zHg rm (L:=z) (by lia) (by lia)
 obtain ⟨t,j,a,b,wj,ar⟩:=f.zEK hn w zCP (by lia:13≤ z)
  (fun u x y h=>road u x y (by lia))
 exact ⟨t,j,by lia,wj,(ar.zGJ f).near f (by lia) (by lia),f.zDM (ar.zGJ f) d⟩
theorem zLA (hn:2≤ N) (w:matesWithin m s.pos) (start:f.Can s)
  (rm:f.zAN s 10000003000):
  ∃ t:Node N,∃ j< m,matesWithin j t.pos∧f.Near s.pos.blackKing t.pos.blackKing 10000002500∧
   19000000000≤ f.u s.pos.blackKing t.pos.blackKing∧f.zBJ t:=by
 obtain ⟨z,lo,hi,d⟩:∃ z:ℤ,10000000000≤ z∧z≤10000002200∧
   1050≤ |f.dx s.pos.blackKing s.knight-z|:=by
  by_cases h:f.dx s.pos.blackKing s.knight≤10000001100
  ·exact ⟨10000002200,by decide,by decide,by rw [abs_eq_max_neg];lia⟩
  exact ⟨10000000000,by decide,by decide,by rw [abs_eq_max_neg];lia⟩
 obtain ⟨t,j,a,wj,ar⟩:=f.fly hn w start (by lia:100≤ z)
  (f.zHg rm (by lia) (by lia))
 refine ⟨t,j,a,wj,ar.near f (by lia) (by lia),?_,f.zDM ar d⟩
 have x:=ar.low
 have y:=ar.tilt
 simp only [u,v,abs_eq_max_neg] at y ⊢;lia
theorem zMX (hn:2≤ N) (w:matesWithin m s.pos) (start:f.zBJ s)
  (len:100≤ L) (room:f.Wide s (L+100000000000000)):
  ∃ t:Node N,∃ j< m,matesWithin j t.pos∧
   |f.u s.pos.blackKing t.pos.blackKing-2*L|≤300000000000000∧
   |f.v s.pos.blackKing t.pos.blackKing|≤90∧t.x f≤ -2∧
   (t.x f≤ -1000000000000∨60000000000000≤ |t.w f|):=by
 obtain ⟨b,lo,hi,gap⟩:∃ b:ℤ,L≤ b∧b≤ L+100000000000000∧
   100000000000000≤ |s.w f-2*b|:=by
  by_cases h:s.w f≤2*L+100000000000000
  ·exact ⟨L+100000000000000,by lia,le_rfl,by rw [abs_eq_max_neg];lia⟩
  exact ⟨L,le_rfl,by lia,by rw [abs_eq_max_neg];lia⟩
 obtain ⟨t,j,k,wj,a⟩:=f.fly hn w (f.zC1 start).1 (by lia:100≤ b)
  (fun z x y=>room z x (by lia))
 have p:=a.low
 have q:=a.high
 have m:=a.sum
 have v:=a.tilt
 refine ⟨t,j,k,wj,?_,v,a.lead,?_⟩ <;>
  simp only [Node.w,zAa.u,zAa.v,zAa.dx,zAa.dy,abs_eq_max_neg] at gap m v p q ⊢ <;> lia
end KBNK.zAa
namespace KBNK.zAa
open zAg (Node)
variable {N:ℕ} {f g:zAa N} {a b c:Square N} {R S T:ℕ} {s t:Node N}
theorem Near.zBg (h:f.Near a b R) (g:zAa N):g.Near a b R:=by
 have:=f.metric b a
 have:=g.metric b a
 simp only [Near,dx,dy] at h ⊢;lia
theorem Near.join (h:f.Near a b R) (k:g.Near b c S) (u:R+S≤ T):f.Near a c T:=by
 have:=k.zBg f
 simp only [Near,dx,dy,abs_eq_max_neg] at h this ⊢;lia
theorem Room.zBg (h:f.Room a) (g:zAa N):g.Room a:=by
 have sq (p:Fin 3×Fin 3):∃ z,f.x z=f.x a+((p.1:ℤ)-1)∧
   f.y z=f.y a+((p.2:ℤ)-1):=h _ _ (by unfold zAb.Unit;omega)
 choose z zk using sq
 have zC2 (p:Fin 3×Fin 3):∃ q:Fin 3×Fin 3,
   g.x (z p)=g.x a+((q.1:ℤ)-1)∧g.y (z p)=g.y a+((q.2:ℤ)-1):=by
  have u:=zk p
  have n:f.Near a (z p) 1:=by simp only [Near,dx,dy,abs_eq_max_neg];omega
  have k:=n.zBg g
  simp only [Near,dx,dy,abs_eq_max_neg] at k
  exact ⟨(⟨(g.x (z p)-g.x a+1).toNat,by omega⟩,⟨(g.y (z p)-g.y a+1).toNat,by omega⟩),
   by simp only;omega,by simp only;omega⟩
 choose r rk using zC2
 have inj:Function.Injective r:=by
  intro p q e
  have u:=rk p
  rw [e] at u
  have k:=rk q
  have same:z p=z q:=g.inj (by omega) (by omega)
  have t:=zk p
  rw [same] at t
  have:=zk q
  ext <;> omega
 intro i j d
 unfold zAb.Unit at d
 obtain ⟨p,ep⟩:=(Finite.injective_iff_surjective.mp inj)
  (⟨(i+1).toNat,by omega⟩,⟨(j+1).toNat,by omega⟩)
 have t:=rk p
 rw [ep] at t
 simp only at t
 exact ⟨z p,by omega,by omega⟩
theorem zAN.via (h:f.zAN s R) (g:zAa N) (k:S≤ R):g.zAN s S:=by
 intro z a
 apply Room.zBg (g:=g) (h z ?_)
 have:=a.zBg f
 unfold Near at*;lia
theorem zAN.shift (h:f.zAN s R) (u:f.Near s.pos.blackKing t.pos.blackKing S)
  (g:zAa N) (k:S+T≤ R):g.zAN t T:=
 fun z a=>(h z (u.join a k)).zBg g
end KBNK.zAa
namespace KBNK.Duel.zAL
open zAg (Node)
variable {N:ℕ} {s t:Node N} {e:zAm} {c:ℤ} (f:zAa N)
theorem zG2 {g j:zAm} (ok:zEf g e j)
  (tr:f.zBI s t c) (l:s.pos.legal):
  t.pos.legal∧c+bill e (view f t)≤ bill e (view f s):=by
 induction tr with
 | more _ _ ih jh=>
  obtain ⟨m,u⟩:=ih l
  obtain ⟨n,v⟩:=jh m
  exact ⟨n,by lia⟩
 | step s t c q z col lead w ht ns l' x y=>
  obtain ⟨b,rfl,m⟩:=act f w
  have p:=ok.2.2 _ _ lead (zDj f l) (zDj f w.1) m
  have par:(view f s).u%2=1-c:=by
   simp only [zAa.Hue,view,Node.u,Node.v,zAa.v,zAa.u,zAa.dx,zAa.dy] at col ⊢
   lia
  rw [par,show 1-(1-c)=c by lia] at p
  have a:=x.trans (congrArg (fun v=>f.x v+1) w.2.1.symm)
  have u:=y.trans (congrArg (fun v=>f.y v+(1-c)) w.2.1.symm)
  rw [ht] at ns
  obtain ⟨_,r,h,v⟩:=zFA f a u ns (ht ▸ l')
  rw [← v,← Book.zDJ,h,← ht,Book.zDJ] at p
  exact ⟨l',p⟩
end KBNK.Duel.zAL
namespace KBNK.Duel
open zAg (Node)
variable {N m:ℕ} (f:zAa N) {s t:Node N} {c:ℤ}
theorem zEj:back (back f)=f:=by
 have x:(back (back f)).x=f.x:=by
  funext z
  simp only [back,zAe.zAu,zAe.Way.a,zAe.Way.b,zAa.flip,neg_neg]
 have y:(back (back f)).y=f.y:=by
  funext z
  simp only [back,zAe.zAu,zAe.Way.a,zAe.Way.b,zAa.flip,neg_neg]
 exact (show ∀ u v:zAa N,u.x=v.x→ u.y=v.y→ u=v by
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩ rfl rfl;rfl) _ _ x y
theorem zCK (a b:Square N):(back f).v a b=f.v a b:=by
 simp only [back,zAe.zAu,zAe.Way.a,zAe.Way.b,zAa.flip,zAa.v,zAa.dx,zAa.dy]
 lia
theorem zDx (a b:Square N):(back f).u a b=-f.u a b:=by
 simp only [back,zAe.zAu,zAe.Way.a,zAe.Way.b,zAa.flip,zAa.u,zAa.dx,zAa.dy]
 lia
def zCf (s:Node N):=f.Can s∨(back f).Can s∨(away f).Can s∨(away (back f)).Can s
theorem zD2:zCf (back f) s↔zCf f s:=by
 unfold zCf
 rw [zEj]
 tauto
def zDt (s:Node N):=f.zBJ s∨(away f).zBJ s∨(away (back f)).zBJ s
theorem zH9 (hn:2≤ N) (w:matesWithin m s.pos) (rm:f.zAN s 5000):
  ∃ t:Node N,∃ j< m,matesWithin j t.pos∧f.Near s.pos.blackKing t.pos.blackKing 4095∧
   zDt f t:=by
 obtain ⟨r,i,h,wi,n,c,_,a,ha,g⟩:=zAe.zLa f hn
  (c:=(s.v f+1)%2) (by unfold zAa.Hue;lia) s.legal (rm.via f (by decide)) w
 have go (u:zAa N) (gate:u.Gate r (-6+c))
   (convert:∀ t,u.zBJ t→ zDt f t):
   ∃ t:Node N,∃ j< m,matesWithin j t.pos∧f.Near s.pos.blackKing t.pos.blackKing 4095∧
    zDt f t:=by
  obtain ⟨t,j,l,wj,d,k⟩:=u.zH8 hn wi gate (rm.shift n u (by decide))
  exact ⟨t,j,by lia,wj,n.join d (by decide),convert t k⟩
 rcases g with g|g
 all_goals
  apply go _ g
  intro t k
  unfold zDt
  cases a
  ·exact .inl k
  ·exact .inr (.inl k)
  ·right;right
   simp only [zAa.zBJ,Node.x,back,zAe.zAu,zAe.Way.a,zAe.Way.b,zAa.flip,away,zAa.dx,neg_neg] at k ⊢
   exact k
  ·contradiction
theorem zI6 (hn:2≤ N) (w:matesWithin m s.pos) (rm:f.zAN s 5000):
  ∃ t:Node N,∃ j< m,matesWithin j t.pos∧f.Near s.pos.blackKing t.pos.blackKing 4095∧
   zCf f t:=by
 obtain ⟨t,j,k,wj,n,e⟩:=zH9 f hn w rm
 refine ⟨t,j,k,wj,n,?_⟩
 rcases e with h|h|h
 ·exact .inl (f.zC1 h).1
 ·exact .inr (.inr (.inl ((away f).zC1 h).1))
 exact .inr (.inr (.inr ((away (back f)).zC1 h).1))
def zDp (s:Node N) (m:ℕ):=
 ∃ t:Node N,∃ j≤ m,matesWithin j t.pos∧f.Near s.pos.blackKing t.pos.blackKing 11000000000∧
  f.v s.pos.blackKing t.pos.blackKing≤ -18900000000∧zCf f t
theorem zEl:zDp (back f) s m→ zDp f s m:=by
 rintro ⟨t,j,l,w,n,d,h⟩
 rw [zCK] at d
 exact ⟨t,j,l,w,n.zBg f,d,(zD2 f).mp h⟩
theorem big (hn:2≤ N) (w:matesWithin m s.pos) (lead:s.x f≤ -1000000000000)
  (rm:f.zAN s 11000000000):zDp f s m:=by
 let a:=(away f).flip
 have road:=a.zHg (rm.via a (by decide:11000000000≤11000000000))
  (L:=10000000000) (by decide) (by decide)
 obtain ⟨t,j,k,wj,x,y,h⟩:=a.zOn f zAb.zEt hn w
  (L:=10000000000) (by lia) (fun z u v b=>road z u v (by lia))
 refine ⟨t,j,k,wj,?_,?_,.inl ⟨by lia,.inl (by lia)⟩⟩ <;>
  simp only [a,away,zAa.Near,zAe.zAu,zAe.Way.a,zAe.Way.b,zAa.flip,
   zAa.v,zAa.dx,zAa.dy,abs_eq_max_neg] at x y ⊢ <;> lia
theorem west (hn:2≤ N) (w:matesWithin m s.pos)
  (rm:f.zAN s 11000000000)
  (zBN:(away f).Gate s 0∨(2≤ s.x f∧(20≤ |s.w f|∨20≤ |f.v s.pos.blackKing s.knight|))):
  zDp f s m:=by
 let a:=(away f).flip
 have go:∃ r:Node N,∃ i≤ m,matesWithin i r.pos∧
   f.Near s.pos.blackKing r.pos.blackKing 4090∧a.Can r:=by
  rcases zBN with k|⟨h,d⟩
  ·obtain ⟨r,i,l,wi,n,b⟩:=(away f).zH8 hn w k (rm.via _ (by decide))
   exact ⟨r,i,l.le,wi,n.zBg f,((away f).zC1 b).2⟩
  refine ⟨s,m,le_rfl,w,by simp [zAa.Near,zAa.dx,zAa.dy],?_,.inr ?_⟩ <;>
   simp only [a,away,Node.x,Node.w,zAe.zAu,zAe.Way.a,zAe.Way.b,
    zAa.flip,zAa.v,zAa.u,zAa.dx,zAa.dy,abs_eq_max_neg] at h d ⊢ <;> lia
 obtain ⟨r,i,l,wi,n,k⟩:=go
 obtain ⟨t,j,b,wj,p,drop,u⟩:=a.zLA hn wi k (rm.shift n a (by decide))
 have turn:(away f).zBJ t:=u
 refine ⟨t,j,by lia,wj,n.join p (by decide),?_,.inr (.inr (.inl ((away f).zC1 turn).1))⟩
 simp only [a,away,zAa.Near,zAe.zAu,zAe.Way.a,zAe.Way.b,zAa.flip,
  zAa.v,zAa.u,zAa.dx,zAa.dy,abs_eq_max_neg] at drop n ⊢;lia
theorem flee (hn:2≤ N) (w:matesWithin m s.pos)
  (rm:f.zAN s 11000000000) (far:20≤ |s.w f|)
  (esc:2≤ s.x f∨s.y f≤ -2):zDp f s m:=by
 rcases esc with h|h
 ·exact west f hn w rm (.inr ⟨h,.inl far⟩)
 apply zEl
 refine west _ hn w (rm.via _ le_rfl) (.inr ⟨?_,.inl ?_⟩)
 ·simp only [Node.x,Node.y,back,zAe.zAu,zAe.Way.a,zAe.Way.b,zAa.flip,zAa.dx,zAa.dy] at h ⊢;lia
 ·rwa [Node.w,zDx,abs_neg]
end KBNK.Duel
namespace KBNK.Duel
open zAg (Node)
variable {N m:ℕ} (f:zAa N) {s t:Node N} {d:ℤ} {two:Bool}
def zB5 (s:Node N):=
 f.Hue s 0∧s.x f≤ -2∧s.w f≤ -20000000000000
def zDc (two:Bool) (s t:Node N) (d:ℤ):=
 let x:=f.v s.pos.blackKing t.pos.blackKing
 (x≤ -600000000∧zCf f t)∨(x≤ d∧(zB5 f t∨two=true∧zB5 (back f) t))
theorem zHk (hn:2≤ N) (w:matesWithin m s.pos) (k:zDQ f s)
  (rm:f.zAN s 41000000000000):
  ∃ t:Node N,∃ j≤ m,matesWithin j t.pos∧f.Near s.pos.blackKing t.pos.blackKing 41000000000000∧
   ((f.v s.pos.blackKing t.pos.blackKing≤ -1000000000∧zCf f t)∨
    (f.v s.pos.blackKing t.pos.blackKing≤0∧zB5 f t)):=by
 obtain ⟨r,i,l,wi,n,_,h⟩:=zGB f hn w (C:=1000000000000) (L:=20000000000000)
  (by decide) (by decide) (rm.via f (by decide)) k
 rcases h with ⟨b,x⟩|⟨c,ld,q,y⟩
 ·obtain ⟨t,j,a,wj,u,p,v⟩:=big f hn wi b (rm.shift n f (by decide))
  refine ⟨t,j,a.trans l.le,wj,n.join u (by decide),.inl ⟨?_,v⟩⟩
  simp only [zAa.v,zAa.dx,zAa.dy] at x p ⊢;lia
 exact ⟨r,i,l.le,wi,by unfold zAa.Near at n ⊢;lia,.inr ⟨y,c,ld,q⟩⟩
theorem zGE {r:ℤ} {g:zAm}
  (ok:(zBQ.book r g (Cell.Exit two)).zAV)
  (hn:2≤ N) (w:matesWithin m s.pos) (rm:f.zAN s 42000000000000)
  (p:cost r g (view f s)≤ d) (d1:-15≤ d) (d2:d≤15):
  ∃ t:Node N,∃ j≤ m,matesWithin j t.pos∧f.Near s.pos.blackKing t.pos.blackKing 42000000000000∧
   zDc f two s t d:=by
 obtain ⟨u,i,l,wi,n,launches⟩:=Book.play f _ d ok hn w s.legal p ⟨d1,d2⟩
  (rm.via f (by decide))
 rcases launches with ⟨k,run,b⟩|⟨_,a⟩
 ·have zDX (v:zDp f u i):∃ t:Node N,∃ j≤ m,matesWithin j t.pos∧
    f.Near s.pos.blackKing t.pos.blackKing 42000000000000∧zDc f two s t d:=by
   obtain ⟨t,j,b,wj,a,h,z⟩:=v
   refine ⟨t,j,b.trans l,wj,n.join a (by decide),.inl ⟨?_,z⟩⟩
   simp only [zAa.Near,zAa.v,zAa.dx,zAa.dy,abs_eq_max_neg] at n h ⊢;lia
  rcases zCP f (p:=k) (two:=two) run with ⟨k0,v⟩|⟨twoE,⟨k0,v⟩|v|v⟩
  ·obtain ⟨t,j,a,wj,h,z⟩:=zHk f hn wi v (rm.shift n f (by decide))
   refine ⟨t,j,a.trans l,wj,n.join h (by decide),?_⟩
   rcases z with ⟨x,y⟩|⟨x,y⟩
   ·exact .inl ⟨by simp only [zAa.v,zAa.dx,zAa.dy] at x b ⊢;lia,y⟩
   exact .inr ⟨by simp only [zAa.v,zAa.dx,zAa.dy] at x b ⊢;lia,.inl y⟩
  ·obtain ⟨t,j,a,wj,h,z⟩:=zHk (back f) hn wi v (rm.shift n _ (by decide))
   refine ⟨t,j,a.trans l,wj,n.join h (by decide),?_⟩
   rw [zCK] at z
   rcases z with ⟨x,y⟩|⟨x,y⟩
   ·exact .inl ⟨by simp only [zAa.v,zAa.dx,zAa.dy] at x b ⊢;lia,(zD2 f).mp y⟩
   exact .inr ⟨by simp only [zAa.v,zAa.dx,zAa.dy] at x b ⊢;lia,.inr ⟨twoE,y⟩⟩
  ·exact zDX (west f hn wi (rm.shift n f (by decide)) (.inl v))
  exact zDX (zEl f (west _ hn wi (rm.shift n _ (by decide)) (.inl v)))
 obtain ⟨t,j,a',wj,h,z⟩:=zI6 f hn wi (rm.shift n f (by decide))
 refine ⟨t,j,by lia,wj,n.join h (by decide),.inl ⟨?_,z⟩⟩
 simp only [zAa.Near,zAa.v,zAa.dx,zAa.dy,abs_eq_max_neg] at h a ⊢;lia
end KBNK.Duel
namespace KBNK.Duel
open zAg (Node)
variable {N m:ℕ} (f:zAa N) {s:Node N}
theorem fork (hn:2≤ N) (w:matesWithin (m+1) s.pos) (l:s.x f≤ -2)
  (h:f.Hue s 0) (far:96≤ s.w f∧s.w f≤100) (rm:f.Room s.pos.blackKing):
  ∃ t:Node N,matesWithin m t.pos∧f.Near s.pos.blackKing t.pos.blackKing 1∧
   f.v s.pos.blackKing t.pos.blackKing=0∧f.Hue t 0∧90≤ t.w f∧t.w f≤106∧
   (t.x f≤ -3∨2≤ t.y f∨t.y f≤ -2):=by
 apply zCB hn w
 intro q mv all _
 obtain ⟨b,rfl,ac⟩:=act f mv
 have a:=zAL.zHY ac
 have tl:zAL.toll (view f s) (view f b)≤1:=by unfold zAL.toll;split <;> decide
 have kn:93≤ b.w f∧b.w f≤103:=by
  simp only [view,abs_eq_max_neg] at a tl;lia
 have ld:b.x f≤ -1:=by
  have v:=(f.zJr mv).2
  have cap:zAp.zBc s.pos b.pos≤1:=by unfold zAp.zBc;split <;> lia
  simp only [Node.x,zAa.dx,mv.2.1] at l ⊢;lia
 obtain ⟨i,r,free,out⟩:∃ i:ℤ,(i=1∨i=-1)∧zAg.Free (b.x f) (b.y f) i i∧
   (b.x f-i≤ -3∨2≤ b.y f-i∨b.y f-i≤ -2):=by
  have v:=(zDj f b.legal).1
  simp only [view,zAg.Free,abs_eq_max_neg] at v ⊢
  by_cases u:b.x f=-1∧2≤ b.y f
  ·exact ⟨-1,by lia⟩
  exact ⟨1,by lia⟩
 have im:(i,i) ∈ zAb.moves:=by rcases r with rfl|rfl <;> decide
 obtain ⟨z,x,y⟩:=rm i i (zAb.zA1 im).1
 rw [← mv.2.1] at x y
 obtain ⟨pu,pv⟩:(b.u f)%2=1∧(b.v f)%2=1:=by
  obtain ⟨k,t,j,hh,hk,u,_⟩:=f.act mv s.hb s.hk
  rw [b.hb,Option.some.injEq] at hh
  rw [b.hk,Option.some.injEq] at hk
  subst k t
  have par:=h.2.2
  simp only [Node.v,zAa.v,zAa.dx,zAa.dy] at par
  have a:=(f.zCh (l:=f.x s.pos.blackKing-f.y s.pos.blackKing) u (by lia)).1
  simp only [Node.u,Node.v,zAa.u,zAa.v,zAa.dx,zAa.dy,mv.2.1];lia
 have leg:=zAg.zEz f b.legal b.hb b.hk
  (by change 6≤ |b.w f|;rw [abs_eq_max_neg];lia) im x y free
  (by change b.u f=_↔b.v f=_;lia)
 obtain ⟨ns,win⟩:=all _ leg
 obtain ⟨_,t,e,v⟩:=zFA f x y ns leg.1
 simp only [view,Cell.shift,Cell.mk.injEq] at v
 refine ⟨t,e.symm ▸ win,?_,?_,⟨le_rfl,by decide,by lia⟩,by lia⟩ <;>
  rw [e] <;> simp only [zAk,zAa.Near,zAa.v,zAa.dx,zAa.dy,mv.2.1,abs_eq_max_neg] at x y ⊢ <;>
  lia
def zE2 (g:zAm):=
 (zBQ.book 3 g (Cell.Exit true)).zAV∧
  ∀ a:Cell,a.x≤ -3→ a.u%2=1→4≤ a.w∧a.w≤8→ cost 3 g a≤0
theorem zLM {g} (ok:zE2 g) (hn:2≤ N) (w:matesWithin m s.pos)
  (rm:f.zAN s 54000000000000) (l:s.x f≤ -3)
  (h:f.Hue s 0) (far:90≤ s.w f∧s.w f≤106):
  ∃ t:Node N,∃ j≤ m,matesWithin j t.pos∧f.Near s.pos.blackKing t.pos.blackKing 54000000000000∧
   zDc f true s t 0:=by
 have path:f.zDr s 0 10000000000000:=by
  intro z r a b x y
  apply rm
  rw [zAa.Near,x,y,abs_eq_max_neg,abs_eq_max_neg];lia
 obtain ⟨u,i,a,b,wi,col,k,mx,lo,up⟩:=f.meet hn w h (by lia) (by decide:0<10000000000000)
  (rm _ (by simp [zAa.Near,zAa.dx,zAa.dy])) path (by lia)
 have n:f.Near s.pos.blackKing u.pos.blackKing 10000000000000:=by
  rw [zAa.Near,k.east,k.north,abs_eq_max_neg,abs_eq_max_neg];lia
 have z:f.v s.pos.blackKing u.pos.blackKing=0:=by rw [zAa.v,k.east,k.north];lia
 by_cases cut:u.x f≤ -1000000000000
 ·obtain ⟨t,j,d,wj,q,zAq,r⟩:=big f hn wi cut (rm.shift n f (by decide))
  refine ⟨t,j,by lia,wj,n.join q (by decide),.inl ⟨?_,r⟩⟩
  simp only [zAa.v,zAa.dx,zAa.dy] at zAq z ⊢;lia
 have enough:=k.king
 have change:=(k.zAW f).1
 rw [abs_eq_max_neg] at change
 have bill:=ok.2 (view f u) (by change u.x f≤ -3;have:=k.low;lia)
  (by
   have:=col.2.2
   simp only [view,Node.u,Node.v,zAa.u,zAa.v,zAa.dx,zAa.dy] at this ⊢;lia)
  (by change 4≤ u.w f∧u.w f≤8;lia)
 obtain ⟨t,j,d,wj,q,out⟩:=zGE f ok.1 hn wi (rm.shift n f (by decide)) bill (by decide) (by decide)
 refine ⟨t,j,by lia,wj,n.join q (by decide),?_⟩
 unfold zDc at out ⊢
 rw [show f.v s.pos.blackKing t.pos.blackKing=f.v u.pos.blackKing t.pos.blackKing by
  simp only [zAa.v,zAa.dx,zAa.dy] at z ⊢;lia]
 exact out
theorem zKv {g} (ok:zE2 g) (hn:2≤ N) (w:matesWithin m s.pos)
  (rm:f.zAN s 55000000000000) (l:s.x f≤ -2)
  (h:f.Hue s 0) (far:96≤ s.w f∧s.w f≤100):
  ∃ t:Node N,∃ j≤ m,matesWithin j t.pos∧f.Near s.pos.blackKing t.pos.blackKing 55000000000000∧
   zDc f true s t 0:=by
 cases m with
 | zero=>simp [matesWithin] at w
 | succ m=>
  obtain ⟨u,wi,n,x,c,a,b,k⟩:=fork f hn w l h far (rm _ (by simp [zAa.Near,zAa.dx,zAa.dy]))
  have go:∃ t:Node N,∃ j≤ m,matesWithin j t.pos∧
    f.Near u.pos.blackKing t.pos.blackKing 54000000000000∧zDc f true u t 0:=by
   rcases k with r|r|r
   ·exact zLM f ok hn wi (rm.shift n f (by decide)) r c ⟨a,b⟩
   ·have st:zDQ (back f) u:=by
     right
     refine ⟨?_,?_,?_⟩
     ·simpa only [zAa.Hue,Node.v,zCK] using c
     ·simp only [Node.x,Node.y,back,zAe.zAu,zAe.Way.a,zAe.Way.b,zAa.flip,zAa.dx,zAa.dy] at r ⊢;lia
     ·rw [Node.w,zDx];unfold Node.w at a;lia
    obtain ⟨t,j,d,wj,q,o⟩:=zHk (back f) hn wi st (rm.shift n _ (by decide))
    rw [zCK] at o
    refine ⟨t,j,d,wj,?_,?_⟩
    ·have:=q.zBg f;unfold zAa.Near at this ⊢;lia
    rcases o with ⟨y,z⟩|⟨y,z⟩
    ·exact .inl ⟨by lia,(zD2 f).mp z⟩
    exact .inr ⟨y,.inr ⟨rfl,z⟩⟩
   obtain ⟨t,j,d,wj,q,o,v⟩:=flee f hn wi (rm.shift n f (by decide))
    (by rw [abs_eq_max_neg];lia) (.inr r)
   exact ⟨t,j,d,wj,by unfold zAa.Near at q ⊢;lia,.inl ⟨by lia,v⟩⟩
  obtain ⟨t,j,d,wj,q,o⟩:=go
  refine ⟨t,j,by lia,wj,n.join q (by decide),?_⟩
  unfold zDc at o ⊢
  rw [show f.v s.pos.blackKing t.pos.blackKing=f.v u.pos.blackKing t.pos.blackKing by
   simp only [zAa.v,zAa.dx,zAa.dy] at x ⊢;lia]
  exact o
end KBNK.Duel
namespace KBNK.zAg
open zAn
variable {N:ℕ} {f:zAa N} {g rate zAs allowance stop:ℕ}
def zBV (f:zAa N) (s:Node N) (L A B r:ℤ) (t:Node N):=
 t.h-f.dy s.pos.blackKing t.pos.blackKing≤ L+r∧
 A-r≤ proj f t∧proj f t≤ B+r∧
 -1000000000-r≤ f.v s.pos.blackKing t.pos.blackKing
theorem ends {s u:Row f g} {t a:ℕ} {k L A B:ℤ} {o:Node N}
  (p:(zCt f g rate zAs allowance (fun z=> ¬zBV f o L A B 0 z)).Path s u t a k)
  (start:zBV f o L A B 3 s.val):zBV f o L A B 3 u.val:=by
 induction p with
 | done=>exact start
 | @resetStep s r u t a b k nf v _ _ _ ih=>
  have h:zBV f o L A B 0 s.val:=of_not_not fun e=>nf (.inr e)
  change r.val=s.val.home∧_ at v
  apply ih
  rw [v.1]
  have:=s.val.fits.2.2.1
  simp only [zBV,proj,Node.home] at h ⊢;lia
 | @round s r u q t b k nf w m ns next _ _ ih=>
  have h:zBV f o L A B 0 s.val:=of_not_not fun e=>nf (.inr e)
  change whiteMove s.val.pos q at w
  change blackMove q r.val.pos at m
  change zDn f s.val r.val at next
  have rk:q.knight=some r.val.knight:=zBU (m.2.2.2.2.1.symm.trans r.val.hk)
  obtain ⟨_,hi,_,sm,_⟩:=f.zFz w s.val.hk rk
  have st:=f.lip m.2.2.1
  rw [w.2.1] at st
  apply ih
  simp only [zBV,proj,zAa.u,zAa.v,zAa.dx,zAa.dy,zAb.Unit,zDn,abs_eq_max_neg]
   at h st sm next ⊢
  lia
theorem zK1 {finish:Node N→ Prop} {s u:Row f g} {t a:ℕ} {k:ℤ}
  (p:(zCt f g 0 zAs allowance finish).Path s u t a k):
  f.v s.val.pos.blackKing u.val.pos.blackKing=u.val.d-s.val.d:=by
 induction p with
 | done=>simp [zAa.v,zAa.dx,zAa.dy]
 | resetStep _ z _ _ _ _=>simp [zCt] at z
 | round _ _ _ _ step _ _ ih=>
  simp only [zCt,zDn,zAa.v,zAa.dx,zAa.dy] at step ih ⊢;lia
theorem park (hn:2≤ N) {s:Node N} {m:ℕ} (win:matesWithin m s.pos)
  (cert:zD7 stop=stop) (col:s.zAx f) (lt:byte stop (s.zAy f)<124):
  ∃ u:Node N,∃ j≤ m,matesWithin j u.pos∧u.zAx f∧
   (exit f u∨zB6 (u.y f) u.d)∧ |proj f u-proj f s|≤369∧
   f.dy s.pos.blackKing u.pos.blackKing=u.h-s.h∧
   f.v s.pos.blackKing u.pos.blackKing=u.d-s.d:=by
 let start:Row f stop:=⟨s,col,lt⟩
 obtain ⟨u,j,a,k,le,w,p⟩:=Pace.play (s:=start) hn (zMB cert) win
 obtain ⟨e,h⟩:=Pace.pay p
 unfold zG1 at p
 obtain ⟨_,_,_,dy,_,pr⟩:=zCV p
 have:=zF5 p
 simp only [zG1,zCt,start,Nat.cast_zero,Nat.cast_one] at h
 refine ⟨u.val,j,le,w,u.property.1,e,?_,?_,zK1 p⟩
 ·change |proj f u.val-proj f s|≤3*k at pr
  lia
 ·simpa only [this,Nat.cast_zero,sub_zero] using dy
theorem zOr (hn:2≤ N) {s:Node N} {m:ℕ} (win:matesWithin m s.pos)
  (speed:zDs stop g rate zAs) (col:s.zAx f)
  (d:s.d=0) (h:s.h=0) (y:2≤ s.y f) {L A B:ℤ}
  (window:zBV f s L A B 3 s):
  ∃ t u:Node N,∃ j≤ m,∃ a:ℕ,matesWithin j u.pos∧u.zAx f∧
   zBV f s L A B 3 t∧(exit f u∨¬zBV f s L A B 0 t)∧(exit f u∨zB6 (u.y f) u.d)∧
   (rate=0→ a=0)∧
   3*(rate:ℤ)*a+zAs* |proj f t-proj f s|≤3*(108+4*((m-j:ℕ):ℤ))∧
   |proj f u-proj f t|≤369∧
   f.dy s.pos.blackKing t.pos.blackKing=t.h-a∧
   f.dy s.pos.blackKing u.pos.blackKing=u.h-a∧
   f.v s.pos.blackKing t.pos.blackKing≤ t.d∧
   f.v s.pos.blackKing u.pos.blackKing=f.v s.pos.blackKing t.pos.blackKing+u.d-t.d:=by
 let finish:=fun z=> ¬zBV f s L A B 0 z
 have zAq:=zNC speed.zBr d h y
 let start:Row f g:=⟨s,col,by lia⟩
 obtain ⟨t,i,a,k,lt,w,p⟩:=Pace.play (s:=start) hn
  (zNb speed.zBr speed.rateLimit speed.chargeLimit finish) win
 obtain ⟨endAt,pay⟩:=Pace.pay p
 obtain ⟨_,_,_,dy,dv,pr⟩:=zCV p
 simp only [start,h,d,sub_zero] at dy dv pr
 simp only [zCt,start,Nat.cast_ofNat] at pay
 have rest:∃ u:Node N,∃ j≤ i,matesWithin j u.pos∧u.zAx f∧
   (exit f u∨finish t.val)∧(exit f u∨zB6 (u.y f) u.d)∧ |proj f u-proj f t.val|≤369∧
   f.dy t.val.pos.blackKing u.pos.blackKing=u.h-t.val.h∧
   f.v t.val.pos.blackKing u.pos.blackKing=u.d-t.val.d:=by
  by_cases z:exit f t.val
  ·exact ⟨t.val,i,le_rfl,w,t.property.1,Or.inl z,Or.inl z,by simp [zAa.dy,zAa.dx,zAa.v]⟩
  obtain ⟨u,j,l,wj,c,v⟩:=park hn w speed.stable t.property.1 (zKe speed.zBr z t.property.2)
  exact ⟨u,j,l,wj,c,.inr (Or.resolve_left endAt z),v⟩
 obtain ⟨u,j,l,wj,cu,why,endU,hp,hy,hv⟩:=rest
 refine ⟨t.val,u,j,l.trans lt,a,wj,cu,ends p window,why,endU,?_,?_,hp,dy,?_,dv,?_⟩
 ·intro r;subst rate;exact zF5 p
 ·have mult:=mul_le_mul_of_nonneg_left pr (Int.natCast_nonneg zAs)
  have tim:((m-i:ℕ):ℤ)≤((m-j:ℕ):ℤ):=by lia
  unfold proj
  linarith [Int.natCast_nonneg (byte g (t.val.zAy f))]
 ·unfold zAa.dy at dy hy ⊢;lia
 ·unfold zAa.v zAa.dx zAa.dy at dv hv ⊢;lia
end KBNK.zAg
namespace KBNK.Duel
open zAg (Node)
variable {N m:ℕ} (f:zAa N) {s t:Node N} {L A B:ℤ}
def dx (s t:Node N):=f.u s.pos.blackKing t.pos.blackKing
def dj (s t:Node N):=f.u s.knight t.knight
def loss (s t:Node N):=f.v s.pos.blackKing t.pos.blackKing
def zBI (s:Node N) (L:ℤ):=
 ∀ z,-400000000000000≤ f.u s.pos.blackKing z→
  f.u s.pos.blackKing z≤ L+400000000000000→ |f.v s.pos.blackKing z|≤300000000000000→
  f.Room z
theorem zFD (h:zBI f s L) (a:-200000000000000≤ dx f s t)
  (b:dx f s t≤ L+200000000000000) (c: |loss f s t|≤100000000000000):
  f.zAN t 60000000000000:=by
 intro z n
 apply h <;> simp only [dx,loss,zAa.u,zAa.v,zAa.Near,zAa.dx,zAa.dy,abs_eq_max_neg]
  at n a b c ⊢ <;> lia
def zBf (s:Node N):=f.Hue s 0∧s.x f≤ -2
def zCI (s:Node N) (m:ℕ) (L:ℤ):=
 ∃ t:Node N,∃ j≤ m,matesWithin j t.pos∧zCf f t∧
  -200000000000000≤ dx f s t∧dx f s t≤ L+200000000000000∧
  -200000000000000≤ loss f s t∧loss f s t≤ -500000000
theorem zJ3:s.x (back f)=-s.y f:=by
 simp only [Node.x,Node.y,back,zAe.zAu,zAe.Way.a,zAe.Way.b,zAa.flip,zAa.dx,zAa.dy];lia
theorem zHP:s.y (back f)=-s.x f:=by
 simp only [Node.x,Node.y,back,zAe.zAu,zAe.Way.a,zAe.Way.b,zAa.flip,zAa.dx,zAa.dy];lia
theorem zCq:s.w (back f)=-s.w f:=zDx f _ _
theorem zG9 {c}:(back f).Hue s c↔f.Hue s c:=by
 simp only [zAa.Hue,Node.v,zCK]
theorem addX (s t r:Node N):dx f s r=dx f s t+dx f t r:=by
 simp only [dx,zAa.u,zAa.dx,zAa.dy];lia
theorem addJ (s t r:Node N):dj f s r=dj f s t+dj f t r:=by
 simp only [dj,zAa.u,zAa.dx,zAa.dy];lia
theorem addD (s t r:Node N):loss f s r=loss f s t+loss f t r:=by
 simp only [loss,zAa.v,zAa.dx,zAa.dy];lia
theorem lag (s t:Node N):t.w f=s.w f+dj f s t-dx f s t:=by
 simp only [dx,dj,Node.w,zAa.u,zAa.dx,zAa.dy];lia
theorem zDG {k:ℕ} (n:f.Near s.pos.blackKing t.pos.blackKing k):
  |dx f s t|≤2*k∧ |loss f s t|≤2*k:=by
 simp only [dx,loss,zAa.Near,zAa.v,zAa.u,abs_eq_max_neg] at n ⊢;lia
theorem zG8 (h:zDp f t m) {i} (l:m≤ i)
  (x:-100000000000000≤ dx f s t) (y:dx f s t≤ L+100000000000000)
  (d:-100000000000000≤ loss f s t) (p:loss f s t≤10000000000):
  zCI f s i L:=by
 obtain ⟨u,j,le,wj,n,k,v⟩:=h
 have z:=zDG f n
 change loss f t u≤ _ at k
 refine ⟨u,j,le.trans l,wj,v,?_⟩
 rw [addX f s t,addD f s t]
 simp only [abs_eq_max_neg] at z
 lia
theorem zDe (hn:2≤ N) (w:matesWithin m s.pos) (rm:f.Room s.pos.blackKing)
  (lead:s.x f≤ -2) (far:20≤ |s.w f|) {c:ℤ} (col:f.Hue s c):
  ∃ t:Node N,∃ j< m,matesWithin j t.pos∧zBf f t∧
   1≤ dx f s t∧dx f s t≤2∧ |dj f s t|≤3∧loss f s t=c:=by
 cases m with
 | zero=>simp [matesWithin] at w
 | succ m=>
  obtain ⟨t,a,wt,h,p⟩:=f.zHu hn w col lead rm
   (.inl (by have:=col.1;have:=col.2.1;rw [abs_eq_max_neg] at far ⊢;lia))
  have:=p.king
  have:=p.low
  have:=p.high
  have:=p.sum
  have:=col.1
  have:=col.2.1
  refine ⟨t,m,by lia,wt,⟨h,by lia⟩,?_⟩
  simp only [dx,loss,dj,zAa.u,zAa.v,p.east,p.north,Nat.cast_one]
  unfold zAa.u at*
  lia
structure zJL (s u:Node N) (L A B:ℤ) (rate zAs m j:ℕ):Prop where
 cost:∃ a q:ℤ,0≤ a∧a≤ L+6∧A-3≤ q∧q≤ B+3∧
  (rate=0→ a=0)∧
  3*rate*a+2*zAs*|q|≤648+24*((m-j:ℕ):ℤ)∧
  |dx f s u-a|≤2000000000∧ |dj f s u-q|≤400∧
  -2000000000≤ loss f s u∧loss f s u≤0∧
  (zBf (back f) u∨(zBf f u∧(L≤ a∨q< A∨B< q)))
variable {st g rate zAs:ℕ}
theorem zFy (hn:2≤ N) (w:matesWithin m s.pos) (start:zBf f s)
  (v:zAg.zDs st g rate zAs) (road:zBI f s L)
  (len:0≤ L) (lo:A≤0) (hi:0≤ B)
  (far:s.w f+B≤ -3000000000∨L+3000000000≤ s.w f+A):
  zCI f s m L∨∃ u:Node N,∃ j≤ m,matesWithin j u.pos∧zJL f s u L A B rate zAs m j:=by
 let b:=back f
 let z:=zAg.proj b s
 have cl:s.home.zAx b:=by
  have h:=((zG9 f).mpr start.1).2.2
  simp only [Node.zAx,Node.home,Node.u,Node.v,zAa.u,zAa.v,zAa.dx,zAa.dy,b] at h ⊢
  lia
 have w0:zAg.zBV b s.home (L/2) (z-B) (z-A) 3 s.home:=by
  simp only [zAg.zBV,Node.home,z,zAg.proj,zAa.v,zAa.dy,zAa.dx];lia
 have y:2≤ s.home.y b:=by
  change 2≤ s.y (back f)
  rw [zHP];have:=start.2;lia
 obtain ⟨t,u,i,k,a,wi,col,wd,why,last,zC7,paid,stop,x,y,td,ud⟩:=
  zAg.zOr hn (s:=s.home) w v cl rfl rfl y w0
 let q:=z-zAg.proj b t
 change b.dy s.pos.blackKing t.pos.blackKing=t.h-a at x
 change b.dy s.pos.blackKing u.pos.blackKing=u.h-a at y
 change b.v s.pos.blackKing t.pos.blackKing≤ t.d at td
 change b.v s.pos.blackKing u.pos.blackKing=b.v s.pos.blackKing t.pos.blackKing+u.d-t.d at ud
 have box:2*(a:ℤ)≤ L+6∧A-3≤ q∧q≤ B+3∧
   -1000000003≤ b.v s.pos.blackKing t.pos.blackKing:=by
  change zAg.zBV b s.home _ _ _ _ _ at wd
  simp only [zAg.zBV,Node.home,x] at wd
  unfold q;lia
 have p:3*(rate:ℤ)*(2*a)+2*zAs*|q|≤648+24*((m-i:ℕ):ℤ):=by
  change 3*(rate:ℤ)*a+zAs* |zAg.proj b t-z|≤ _ at paid
  rw [abs_sub_comm] at paid
  unfold q;linarith
 have kin: |dj f s u-q|≤369:=by
  have eq:dj f s u=z-zAg.proj b u:=by
   rw [show dj f s u=-(b.u s.knight u.knight) from (neg_eq_iff_eq_neg.mpr (zDx f _ _)).symm]
   simp only [z,zAg.proj,zAa.u,zAa.dx,zAa.dy];lia
  rw [eq];unfold q;rw [abs_eq_max_neg] at stop ⊢;lia
 have ld:-1000000008≤ loss f s u∧loss f s u≤ u.d:=by
  have:=u.fits
  have:=t.fits
  have e:b.v s.pos.blackKing u.pos.blackKing=loss f s u:=zCK f _ _
  unfold zAg.Fits at*
  lia
 have loc: |dx f s u-2*a|≤1000000020:=by
  have:=u.fits
  have e:b.u s.pos.blackKing u.pos.blackKing=-dx f s u:=zDx f _ _
  have d:b.v s.pos.blackKing u.pos.blackKing=loss f s u:=zCK f _ _
  simp only [zAg.Fits,zAa.u,zAa.v,abs_eq_max_neg] at this e d ⊢
  lia
 have lim:=u.fits
 unfold zAg.Fits at lim
 rw [abs_eq_max_neg] at loc kin
 have room:=zFD f road (t:=u) (by lia) (by lia) (by rw [abs_eq_max_neg];lia)
 have zAP:=room u.pos.blackKing (by simp [zAa.Near,zAa.dx,zAa.dy])
 have gap:20≤ |u.w f|:=by rw [lag f s,abs_eq_max_neg];lia
 have gap':20≤ |u.w b|:=by change 20≤ |u.w (back f)|;rwa [zCq,abs_neg]
 have leave:zAg.exit b u→ zAg.Done (u.x b) (u.y b) u.d:=by
  rintro (d|zAA|bad)
  ·exact d
  ·lia
  exact (bad (zAP.zBg b)).elim
 by_cases low:loss f s u≤ -600000000
 ·left
  obtain ⟨r,j,a,wj,n,sv⟩:=zI6 f hn wi (room.via f (by decide))
  have z:=zDG f n
  simp only [abs_eq_max_neg] at z
  refine ⟨r,j,by lia,wj,sv,?_⟩
  rw [addX f s u,addD f s u];lia
 have zero (r:rate=0):2*(a:ℤ)=0:=by rw [zC7 r];simp
 by_cases e:zAg.exit b u
 ·rcases leave e with esc|esc|⟨d,lead⟩
  ·exact .inl (zG8 f (zEl f (flee b hn wi (room.via b (by decide))
    gap' (.inl esc))) k (by lia) (by lia) (by lia) (by lia))
  ·exact .inl (zG8 f (zEl f (flee b hn wi (room.via b (by decide))
    gap' (.inr esc))) k (by lia) (by lia) (by lia) (by lia))
  have hue:b.Hue u (u.d%2):=by
   have:=col.2
   unfold zAa.Hue;lia
  obtain ⟨r,j,l,wj,run,xl,xu,kn,dv⟩:=zDe b hn wi (zAP.zBg b) lead gap' hue
  have eq:dx f u r=-dx b u r∧dj f u r=-dj b u r∧loss f u r=loss b u r:=by
   simp only [dx,dj,loss,b,zDx,zCK,neg_neg,and_self]
  right
  refine ⟨r,j,by lia,wj,⟨2*a,q,by lia,box.1,box.2.1,box.2.2.1,zero,by lia,
   ?_,?_,?_,?_,.inl run⟩⟩
  all_goals
   simp only [addX f s u r,addJ f s u r,addD f s u r,abs_eq_max_neg] at kn ⊢
   lia
 obtain ⟨d,lead⟩:=last.resolve_left e
 have stopAt:=why.resolve_left e
 have zDH:L≤2*(a:ℤ)∨q< A∨B< q:=by
  have h:b.v s.pos.blackKing u.pos.blackKing=loss f s u:=zCK f _ _
  have h1:=t.fits
  unfold zAg.Fits at h1
  simp only [zAg.zBV,Node.home,x] at stopAt
  unfold q;lia
 have run:zBf f u:=by
  have:=col.2
  change 2≤ u.y (back f) at lead
  rw [zHP] at lead
  have k:b.Hue u 0:=by unfold zAa.Hue;lia
  exact ⟨(zG9 f).mp k,by lia⟩
 right
 refine ⟨u,i,k,wi,⟨2*a,q,by lia,box.1,box.2.1,box.2.2.1,zero,p,
  ?_,?_,by lia,by lia,.inr ⟨run,zDH⟩⟩⟩ <;> rw [abs_eq_max_neg] <;> lia
end KBNK.Duel
namespace KBNK.Duel
open zAg (Node)
variable {N m:ℕ} (f:zAa N) {s t:Node N} {L A c:ℤ}
theorem rush (hn:2≤ N) (w:matesWithin m s.pos) (col:f.Hue s c)
  (lead:s.x f≤ -2) (road:zBI f s L) (len:0≤ L)
  (threshold:8≤ A) (far:A< s.w f∨s.w f≤ -1000000000010):
  zCI f s m L∨
  ∃ t:Node N,∃ j< m,matesWithin j t.pos∧zBf f t∧
   dx f s t=2*((m-j:ℕ):ℤ)-c∧dx f s t≤ L+2∧loss f s t=c∧
   |dj f s t|≤3000000000000∧f.zBI s t c∧
   (s.w f≤ A∨A-4≤ t.w f)∧(L≤ dx f s t∨(A< s.w f∧t.w f≤ A)):=by
 let stop (t:Node N) (r:ℕ) (_:ℤ):=
  L≤2*(r:ℤ)-c∨t.x f≤ -1000000000000∨(A< s.w f∧t.w f≤ A)
 have h:=col.1
 have b:=col.2.1
 have first:f.Room s.pos.blackKing∧f.zCA s c:=by
  refine ⟨road _ ?_ ?_ ?_,.inl ?_⟩ <;>
   simp only [zAa.u,zAa.v,zAa.dx,zAa.dy,sub_self,abs_eq_max_neg] <;> lia
 have next:∀ t r a,1≤ r→ f.Gain s t r a c→ f.Hue t 0→
   ¬stop t r a→ f.Room t.pos.blackKing∧f.zCA t 0:=by
  intro t r a _ k _ no
  have:=k.king
  have:=k.high
  have z:=(k.zAW f).1
  rw [abs_eq_max_neg] at z
  unfold stop at no
  refine ⟨road _ ?_ ?_ ?_,.inl ?_⟩ <;>
   simp only [zAa.u,zAa.v,k.east,k.north,abs_eq_max_neg] <;> lia
 obtain ⟨t,j,a,l,wj,u,k,z,p⟩:=f.zC9 hn w stop col lead first next
 have mv:dx f s t=2*((m-j:ℕ):ℤ)-c:=by rw [dx,zAa.u,k.east,k.north];lia
 have d:loss f s t=c:=by rw [loss,zAa.v,k.east,k.north];lia
 have endAt:dx f s t≤ L+2∧(s.w f≤ A∨A-4≤ t.w f):=by
  rcases p with e|⟨r,g,_,ns,_,_,k1⟩
  ·have:=k.high
   have v:=(k.zAW f).1
   rw [abs_eq_max_neg] at v
   lia
  unfold stop at ns;lia
 unfold stop at z
 by_cases cut:t.x f≤ -1000000000000
 ·have room:=zFD f road (t:=t) (by lia) (by lia) (by rw [d,abs_eq_max_neg];lia)
  exact .inl (zG8 f (big f hn wj cut (room.via f (by decide))) l.le
   (by lia) (by lia) (by lia) (by lia))
 have ld:=k.king
 have lo:=k.low
 have kn: |dj f s t|≤3*a:=k.sum
 exact .inr ⟨t,j,l,wj,⟨u,by lia⟩,mv,endAt.1,d,by lia,k.track,endAt.2,by lia⟩
theorem fast (hn:2≤ N) (w:matesWithin m s.pos) (run:zBf f s)
  (road:zBI f s L) (len:0≤ L)
  (far:L+4000000000000≤ s.w f∨s.w f≤ -1000000000010):
  zCI f s m L∨∃ t:Node N,∃ j< m,matesWithin j t.pos∧zBf f t∧
   dx f s t=2*((m-j:ℕ):ℤ)∧L≤ dx f s t∧dx f s t≤ L+2∧loss f s t=0∧
   |dj f s t|≤3000000000000:=by
 rcases rush f hn w run.1 run.2 road len (by decide:(8:ℤ)≤8) (by lia) with z|a
 ·exact .inl z
 obtain ⟨t,j,l,wj,r,x,hi,d,p,_,_,z⟩:=a
 have:=lag f s t
 rw [abs_eq_max_neg] at p
 exact .inr ⟨t,j,l,wj,r,by lia,by lia,hi,d,by rw [abs_eq_max_neg];lia⟩
def Met (s:Node N) (m:ℕ) (two:Bool) (d:ℤ):=
 ∃ t:Node N,∃ j≤ m,matesWithin j t.pos∧
  |dx f s t-s.w f|≤120000000000000∧s.w f≤2*((m-j:ℕ):ℤ)+4000000000000∧
  -120000000000000≤ loss f s t∧loss f s t≤ d∧
  (zB5 f t∨two=true∧zB5 (back f) t)
theorem zH7 {two:Bool} {d:ℤ} (hn:2≤ N) (w:matesWithin m s.pos)
  (col:f.Hue s c) (lead:s.x f≤ -2) (road:zBI f s L)
  (lo:8≤ A) (hi:A≤100) (far:A< s.w f) (len:s.w f+4000000000000≤ L)
  (zD6:∀ t:Node N,∀ j< m,matesWithin j t.pos→ zBf f t→ f.zBI s t c→
    A-4≤ t.w f→ t.w f≤ A→ f.zAN t 60000000000000→
    ∃ u:Node N,∃ i≤ j,matesWithin i u.pos∧f.Near t.pos.blackKing u.pos.blackKing 55000000000000∧
     zDc f two t u (d-c)):zCI f s m L∨Met f s m two d:=by
 rcases rush f hn w col lead road (by lia) lo (.inl far) with z|a
 ·exact .inl z
 obtain ⟨t,j,l,wj,r,x,hh,p,n,tr,b,z⟩:=a
 have:=lag f s t
 have:=col.1
 have:=col.2.1
 rw [abs_eq_max_neg] at n
 obtain ⟨u,i,k,wi,v,h⟩:=zD6 t j l wj r tr (by lia) (by lia)
  (zFD f road (by lia) (by lia) (by rw [abs_eq_max_neg];lia))
 have a:=zDG f v
 simp only [abs_eq_max_neg] at a
 have t1:=addX f s t u
 have t2:=addD f s t u
 change (loss f t u≤ _∧_)∨(loss f t u≤ _∧_) at h
 rcases h with ⟨e,sv⟩|⟨q,zBN⟩
 ·exact .inl ⟨u,i,by lia,wi,sv,by lia⟩
 exact .inr ⟨u,i,by lia,wi,by rw [abs_eq_max_neg];lia,by lia,by lia,by lia,zBN⟩
theorem zIl {g} (ok:zE2 g) (hn:2≤ N) (w:matesWithin m s.pos)
  (run:zBf f s) (road:zBI f s L) (far:100< s.w f)
  (len:s.w f+4000000000000≤ L):zCI f s m L∨Met f s m true 0:=by
 refine zH7 f hn w run.1 run.2 road (by decide) le_rfl far len ?_
 intro t j _ wj r _ a b rm
 exact zKv f ok hn wj (rm.via f (by decide)) r.2 r.1 ⟨a,b⟩
end KBNK.Duel
namespace KBNK.Duel
open zAg (Node)
open zAL (zEf bill)
structure zBs where
 both:zAm
 g:zAm
 e:zAm
 j:zAm
 p:zAm
 free:zE2 both
 zBr:(zBQ.book 5 g (Cell.Exit false)).zAV
 zD0:zEf g e j
 turns:zAL.Turn e j p
variable {N m:ℕ} (f:zAa N) {s t:Node N} (g:zBs) {L d c:ℤ}
theorem zIR (hn:2≤ N) (w:matesWithin m s.pos) (col:f.Hue s c) (lead:s.x f≤ -2)
  (road:zBI f s L) (far:8< s.w f) (len:s.w f+4000000000000≤ L)
  (ok:bill g.e (view f s)≤ d) (a:2≤ d) (b:d≤8):
  zCI f s m L∨Met f s m false d:=by
 refine zH7 f hn w col lead road le_rfl (by decide) far len ?_
 intro t j _ wj r tr lo hi rm
 have bound:=(zAL.zG2 f g.zD0 tr s.legal).2
 have ch:=r.1.2.2
 have u:(view f t).u%2=1:=by
  simp only [view,Node.u,Node.v,zAa.u,zAa.v,zAa.dx,zAa.dy] at ch ⊢;lia
 have p:=g.zD0.1 (view f t) r.2 u ⟨lo,hi⟩
 have:=col.1
 have:=col.2.1
 obtain ⟨v,i,l,wi,n,z⟩:=zGE f g.zBr hn wj (rm.via f (by decide))
  (d:=d-c) (by lia) (by lia) (by lia)
 exact ⟨v,i,l,wi,by unfold zAa.Near at n ⊢;lia,z⟩
theorem zLx (hn:2≤ N) (w:matesWithin m s.pos)
  (road:zBI f s 5000000000000) (far:9996≤ s.w f) (len:s.w f≤10000)
  (a:-2≤ d) (b:d≤2) (col:f.Hue s (d%2)) (ok:zAL.Late g.e g.j (view f s) d):
  zCI f s m 5000000000000∨Met f s m false (6-d):=by
 rcases ok with v|⟨k,h⟩
 ·have r:=g.zD0.2.1 (view f s) (show 12≤ s.w f by lia)
  have n:=zFD f road (t:=s) (by simp [dx,zAa.u,zAa.dx,zAa.dy])
   (by simp [dx,zAa.u,zAa.dx,zAa.dy]) (by simp [loss,zAa.v,zAa.dx,zAa.dy])
  obtain ⟨t,j,k,wj,mv,o⟩:=zGE f g.zBr hn w (n.via f (by decide))
   (d:=6-d) (by lia) (by lia) (by lia)
  have l:=zDG f mv
  simp only [abs_eq_max_neg] at l
  change (loss f s t≤ _∧_)∨(loss f s t≤ _∧_) at o
  rcases o with ⟨x,y⟩|⟨x,y⟩
  ·exact .inl ⟨t,j,k,wj,y,by lia⟩
  exact .inr ⟨t,j,k,wj,by rw [abs_eq_max_neg];lia,by lia,by lia,x,y⟩
 exact zIR f g hn w col k road (by lia) (by lia) (by lia) (by lia) (by lia)
theorem zKL (hn:2≤ N) (w:matesWithin m s.pos) (zCk:zBf (back f) s)
  (room:f.zAN s 10) (far:9996≤ s.w f):
  ∃ t:Node N,∃ j≤ m,matesWithin j t.pos∧
   |dx f s t|≤20∧-2≤ loss f s t∧loss f s t≤2∧
   f.Hue t (loss f s t%2)∧9996≤ t.w f∧2*|dj f s t|≤((m-j:ℕ):ℤ)+30∧
   (2≤ t.x f∨t.y f≤ -2∨
    (t.x f≤ -2∧bill g.e (view f t)≤4-loss f s t)∨
    (t.w f≤10000∧zAL.Late g.e g.j (view f t) (loss f s t))):=by
 have y:=zCk.2
 rw [zJ3] at y
 have col:=((zG9 f).mp zCk.1).2.2
 have c:s.u f%2=1:=by
  simp only [Node.u,Node.v,zAa.u,zAa.v,zAa.dx,zAa.dy] at col ⊢;lia
 obtain ⟨t,j,k,wj,_,v⟩:=zAL.zOl f g.turns hn w s.legal (by lia) c room
  (B:=10000) (by decide) far
 obtain ⟨⟨a,b,u,p⟩,cl,l,e,h,_⟩:=v
 refine ⟨t,j,k,wj,?_,a,b,?_,l,h,?_⟩
 ·simp only [dx,zAa.u,zAa.v,abs_eq_max_neg] at a b ⊢;lia
 ·unfold zAa.Hue loss;lia
 rcases e with (x|x|⟨x,z⟩)|v
 ·exact .inl x
 ·exact .inr (.inl x)
 ·exact .inr (.inr (.inl ⟨x,by unfold loss;lia⟩))
 exact .inr (.inr (.inr v))
end KBNK.Duel
namespace KBNK.Duel
noncomputable def zLe:zBs where
 both:=zGr
 g:=zIa
 e:=zAL.zB9
 j:=zAL.late
 p:=zAL.zJw
 free:=⟨zJ8,fun _=>zLn (zAd zEW zGw)⟩
 zBr:=zKQ
 zD0:=zAL.zMR
 turns:=zAL.paid
end KBNK.Duel
namespace KBNK.Duel.zAj
def clip (d j:ℤ):=max 0 (min j (100000*d))
def g (d j:ℤ):=
 if j≤50000*d then 26600*j else if j≤80000*d then 32500*j-295000000*d
  else 40000*j-895000000*d
def mid (d j:ℤ):=
 if j≤50000*d then 26600*j-305000000*d else if j≤80000*d then 26000*j-275000000*d
  else 40000*j-1395000000*d
def slow (d j:ℤ):=
 if j≤50000*d then 24200*j-1235000000*d else if j≤80000*d then 11000*j-575000000*d
  else 40000*j-2895000000*d
def U (d j:ℤ):=(g d j-mid d j)/5000
def P (d x j:ℤ):=max (10000*x+g d j) (max (15000*x+mid d j) (30000*x+slow d j))
def H (d j:ℤ):=10000*j+g d j
def Q (d x j:ℤ):=max (1188000000*d+26600*j) (H d j+10000*j)- 10000*x
def W (d x j:ℤ):=2360000000*d+26600*j-30000*x
def V (d j:ℤ):=860000000*d+20000*j
variable {d x y j q a t:ℤ}
theorem zAW (h:0≤ d) (j:ℤ):0≤ clip d j∧clip d j≤100000*d:=by
 unfold clip;omega
theorem distance (d j q:ℤ): |clip d j-clip d q|≤ |j-q|:=by
 simp only [clip,abs_eq_max_neg];lia
theorem vary (h:0≤ d) (j q:ℤ):
  g d q≤ g d j+40000*|q-j|∧mid d q≤ mid d j+40000*|q-j|∧
  slow d q≤ slow d j+40000*|q-j|:=by
 simp only [g,mid,slow,abs_eq_max_neg]
 split_ifs <;> lia
theorem zDT (h:0≤ d) (x j y q:ℤ):
  P d y q≤ P d x j+30000*|y-x|+40000*|q-j|:=by
 have:=vary h j q
 simp only [P,abs_eq_max_neg] at this ⊢
 lia
theorem zFO (_h:0≤ d) (a:0≤ j) (b:j≤100000*d):
  P d j j=H d j∧P d (100000*d) j=3000000000*d+slow d j∧
  61000*d≤ U d j∧j≤ U d j∧U d j≤100000*d∧
  0≤ H d j∧H d j≤4105000000*d:=by
 simp only [P,H,U,g,mid,slow]
 split_ifs <;> lia
theorem zKM (h:0≤ d) (a:0≤ x) (b:x≤100000*d) (l:j≤ x):
  P d x j≤ H d x:=by
 rw [← (zFO h a b).1]
 have p:g d j≤ g d x∧mid d j≤ mid d x∧slow d j≤ slow d x:=by
  simp only [g,mid,slow]
  split_ifs <;> lia
 unfold P;lia
theorem zHz (h:0≤ d) (j q:ℤ):H d q≤ H d j+50000*max (q-j) 0:=by
 simp only [H,g];split_ifs <;> lia
theorem reverse (h:0≤ d) (x0:60900*d≤ x) (x1:j+9000*d≤ x):
  Q d x j+29000000*d≤ P d x j:=by
 apply le_max_of_le_left
 simp only [Q,H,g];split_ifs <;> lia
theorem zHQ (_h:0≤ d) (a:0≤ j) (b:j≤79900*d):
  61000*d≤ U d j∧U d j≤99900*d∧j+11000*d≤ U d j:=by
 simp only [U,g,mid];split_ifs <;> lia
theorem zMQ (lo:0≤ j) (h:0≤ d) (a:y≤ U d j):
  P d y j≤ P d x j+10000*(y-x):=by
 have u:5000*y+mid d j≤ g d j∧15000*y+slow d j≤ mid d j:=by
  simp only [U,g,mid,slow] at a ⊢
  split_ifs at* <;> lia
 unfold P;lia
theorem zKX (h:0≤ d) (a:79900*d≤ j∨99990*d≤ x) (b:x≤100000*d):
  P d (100000*d) j≤ P d x j+10000*(100000*d-x)+2150000*d:=by
 simp only [P,g,mid,slow];split_ifs <;> lia
theorem zLu (_h:0≤ d) (b:j≤80000*d) (c:q≤80000*d):
  3*(g d q-g d j)≤100000*|q-j|∧
  3*(mid d q-mid d j)≤80000*|q-j|∧
  3*(slow d q-slow d j)≤80000*|q-j|:=by
 simp only [g,mid,slow,abs_eq_max_neg];split_ifs <;> lia
theorem zNv (lo:0≤ q) (h:1≤ d) (b:j≤79900*d) (c: |q-j|≤6*d)
  (l:x≤ y) (r:y≤ x+6*d):
  (x≤ U d j+10*d→3*(P d y q-P d x j)≤45000*(y-x)+100000*|q-j|)∧
  (U d j+10*d< x→3*(P d y q-P d x j)≤90000*(y-x)+80000*|q-j|):=by
 have near:q≤80000*d:=by rw [abs_eq_max_neg] at c;lia
 have t:=zLu (by lia:0≤ d) (by lia:j≤80000*d) near
 have e:(x≤ U d j+10*d→15000*y+slow d q≤ mid d q)∧
   (U d j+10*d< x→ g d q≤5000*y+mid d q):=by
  simp only [U,g,mid,slow,abs_eq_max_neg] at c ⊢
  split_ifs <;> lia
 have:=abs_nonneg (q-j)
 unfold P;lia
theorem stay (h:0≤ d) (a:50000*d≤ j) (b:j≤80000*d)
  (c:50000*d≤ q) (e:q≤80000*d):
  P d (100000*d) q≤ P d (100000*d) j+20000*|q-j|:=by
 rw [(zFO h (by lia) (by lia:q≤100000*d)).2.1,
  (zFO h (by lia) (by lia:j≤100000*d)).2.1]
 simp only [slow,abs_eq_max_neg];split_ifs <;> lia
theorem turn (h:0≤ d) (a:0≤ j) (b:j≤100000*d) (c:0≤ q) (e:q≤100000*d)
  (gate:j≤50002*d∨79898*d≤ j):
  (q≤67000*d→ Q d (100000*d) q+2*670100000*d+60000000*d≤
   P d (100000*d) j+40000*|q-j|)∧
  (67000*d≤ q→ H d (100000*d-q)+4*670100000*d+60000000*d≤
   P d (100000*d) j+40000*|q-j|+10000*(100000*d-q))∧
  6*670100000*d+60000000*d≤ P d (100000*d) j+40000*(100000*d-j):=by
 rw [(zFO h a b).2.1]
 simp only [Q,H,g,slow,abs_eq_max_neg]
 split_ifs <;> lia
theorem zLI (_h:0≤ d) (a:49980*d≤ j) (x:ℤ):
  max (H d j) (H d (100000*d-j))≤ Q d x j+10000*(x-j):=by
 simp only [Q,H,g];split_ifs <;> lia
theorem zKj (h:0≤ d) (x j y q:ℤ):
  Q d y q≤ Q d x j+10000*(x-y)+60000*|q-j|:=by
 have:=zHz h j q
 simp only [Q,abs_eq_max_neg];lia
theorem zJk (_h:0≤ d) (c:0≤ q) (e:q≤50000*d) (u:y≤58601*d):
  P d y q≤ W d y q∧
  W d y q≤ Q d x j+10000*(x-58600*d)+30000*(58600*d-y)+26600*|q-j|:=by
 simp only [P,W,Q,H,mid,slow,g,abs_eq_max_neg];split_ifs <;> lia
theorem zF5 (h:0≤ d) (c:0≤ q) (e:q≤50000*d) (u:y≤50001*d):
  P d y q≤ V d q∧V d q≤ W d y q+30000*d∧
  V d q≤ V d j+20000*|q-j|∧
  (49980*d≤ q→ max (H d q) (H d (100000*d-q))≤ V d q):=by
 simp only [P,W,V,H,mid,slow,g,abs_eq_max_neg];split_ifs <;> lia
end KBNK.Duel.zAj
namespace KBNK.Duel
open zAg (Node)
open zAj (P Q H)
structure Line (N:ℕ) where
 f:zAa N
 d:ℤ
 o:ℤ
 k:ℤ
namespace Line
variable {N m i:ℕ} (l:Line N) {s t:Node N} {L R z p e:ℤ}
def X (s:Node N):=l.f.x s.pos.blackKing+l.f.y s.pos.blackKing-l.o
def Z (s:Node N):=l.f.x s.pos.blackKing-l.f.y s.pos.blackKing-l.k
def K (s:Node N):=l.X s+s.w l.f
def J (s:Node N):=zAj.clip l.d (l.K s)
def rev:Line N:=⟨back l.f,l.d,-l.o-100000*l.d,l.k⟩
def zAD (s:Node N):=P l.d (l.X s) (l.J s)
structure Safe:Prop where
 zAR:1000000000000000000000000000000≤ l.d
 zAZ:∀ a,-10000000000000000000000000≤ l.f.x a+l.f.y a-l.o→
  l.f.x a+l.f.y a-l.o≤100000*l.d+10000000000000000000000000→
  |l.f.x a-l.f.y a-l.k|≤1000000000000000→ l.f.Room a
theorem flip:l.rev.rev=l:=by
 simp only [rev,zEj,show -(-l.o-100000*l.d)-100000*l.d=l.o by lia]
theorem revX (s:Node N):l.rev.X s=100000*l.d-l.X s:=by
 simp only [rev,X,back,zAe.zAu,zAe.Way.a,zAe.Way.b,zAa.flip];lia
theorem revZ (s:Node N):l.rev.Z s=l.Z s:=by
 simp only [rev,Z,back,zAe.zAu,zAe.Way.a,zAe.Way.b,zAa.flip];lia
theorem revK (s:Node N):l.rev.K s=100000*l.d-l.K s:=by
 rw [K,K,revX];change _+s.w (back l.f)=_
 rw [zCq];lia
theorem zFY (a:l.Safe):l.rev.Safe:=by
 refine ⟨a.zAR,?_⟩
 intro z x y k
 apply zAa.Room.zBg (g:=l.rev.f)
 apply a.zAZ z <;>
  simp only [rev,back,zAe.zAu,zAe.Way.a,zAe.Way.b,zAa.flip,abs_eq_max_neg] at x y k ⊢ <;> lia
theorem move (s t:Node N):
  l.X t=l.X s+dx l.f s t∧l.Z t=l.Z s+loss l.f s t∧l.K t=l.K s+dj l.f s t:=by
 simp only [K,X,Z,Node.w,dx,dj,loss,zAa.u,zAa.v,zAa.dx,zAa.dy];lia
theorem zD1 (s t:Node N):
  l.X t=l.X s-dx (back l.f) s t∧l.Z t=l.Z s+loss (back l.f) s t∧
   l.K t=l.K s-dj (back l.f) s t:=by
 have h:=l.rev.move s t
 rw [revX,revX,revK,revK,revZ,revZ] at h
 have e:l.rev.f=back l.f:=rfl
 rw [e] at h;lia
theorem diff (s t:Node N): |l.J t-l.J s|≤ |l.K t-l.K s|:=
 zAj.distance _ _ _
theorem zAW (a:l.Safe) (s:Node N):0≤ l.J s∧l.J s≤100000*l.d:=
 zAj.zAW (by have:=a.zAR;omega) _
def zAS (s:Node N):=
 -1000000000000000000000000≤ l.X s∧l.X s≤100000*l.d+1000000000000000000000000∧
 -200000000000000≤ l.Z s∧l.Z s≤110000000
theorem road (a:l.Safe) (r:l.zAS s)
  (b:l.X s+L≤100000*l.d+2000000000000000000000000):zBI l.f s L:=by
 intro t x y z
 apply a.zAZ <;> simp only [zAS,X,Z,zAa.u,zAa.v,zAa.dx,zAa.dy,abs_eq_max_neg]
  at r b x y z ⊢ <;> lia
theorem zEH (a:l.Safe) (r:l.zAS s)
  (b:L≤ l.X s+2000000000000000000000000):zBI (back l.f) s L:=by
 apply l.rev.road (l.zFY a)
 ·unfold zAS at r ⊢
  rw [revX,revZ];change -_≤ _∧_≤100000*l.d+_∧_;lia
 rw [revX];change _≤100000*l.d+_;lia
theorem zAZ (a:l.Safe) (r:l.zAS s):l.f.zAN s 60000000000000:=by
 intro t n
 apply a.zAZ <;> simp only [zAS,X,Z,zAa.Near,zAa.dx,zAa.dy,abs_eq_max_neg]
  at r n ⊢ <;> lia
def Exit (m:ℕ):=
 ∃ t:Node N,∃ i≤ m,matesWithin i t.pos∧zCf l.f t∧
  -2000000000000000000000000≤ l.X t∧l.X t≤100000*l.d+2000000000000000000000000∧
  -500000000000000≤ l.Z t∧l.Z t≤ -10000
def Out (m:ℕ) (R z p:ℤ):=
 l.Exit m∨∃ t:Node N,∃ i≤ m,matesWithin i t.pos∧
  -R≤ l.X t∧l.X t≤100000*l.d+R∧-500000000000000≤ l.Z t∧l.Z t≤ z∧
  ((zB5 l.f t∧l.zAD t≤ p+20002*((m:ℤ)-i))∨
  (zB5 (back l.f) t∧l.rev.zAD t≤ p+20002*((m:ℤ)-i)))
def zCy (m:ℕ) (R z p:ℤ):=
 ∃ e:ℤ,0≤ e∧e≤6∧l.Out m R (z+e) (p-e*(670100000*l.d))
theorem Out.zA9 {l:Line N} {z' p':ℤ} (o:l.Out i R z p)
  (k:i≤ m) (a:z≤ z') (b:p≤ p'+20002*((m:ℤ)-i)):l.Out m R z' p':=by
 rcases o with ⟨t,j,h,w,u⟩|⟨t,j,h,w,x,y,v,c,u⟩
 ·exact .inl ⟨t,j,h.trans k,w,u⟩
 right
 refine ⟨t,j,h.trans k,w,x,y,v,by lia,?_⟩
 exact u.imp (And.imp_right (by lia)) (And.imp_right (by lia))
theorem zCy.zA9 {l:Line N} {z' p':ℤ} (o:l.zCy i R z p)
  (k:i≤ m) (a:z≤ z') (b:p≤ p'+20002*((m:ℤ)-i)):l.zCy m R z' p':=by
 obtain ⟨e,g,h,r⟩:=o
 exact ⟨e,g,h,r.zA9 k (by lia) (by lia)⟩
theorem free (o:l.Exit m):l.zCy m R z p:=
 ⟨0,le_rfl,by decide,.inl o⟩
end Line
end KBNK.Duel
namespace KBNK.Duel.Line
open zAg (Node)
open zAj (P Q H W V)
variable {N m i:ℕ} (l:Line N) {s t:Node N} {L R z p e:ℤ}
theorem zD9 (r:l.zAS s) (h:l.X s+L≤100000*l.d+1000000000000000000000000)
  (a:zCI l.f s m L):l.Exit m:=by
 obtain ⟨t,j,k,w,v,b⟩:=a
 have:=l.move s t
 unfold zAS at r
 exact ⟨t,j,k,w,v,by lia⟩
theorem zEr (r:l.zAS s) (h:L≤ l.X s+1000000000000000000000000)
  (a:zCI (back l.f) s m L):l.Exit m:=by
 obtain ⟨t,j,k,w,v,b⟩:=a
 have:=l.zD1 s t
 unfold zAS at r
 exact ⟨t,j,k,w,(zD2 _).mp v,by lia⟩
theorem zIY (a:l.Safe) (r:0≤ R) (b:R≤1000000000000000000000000)
  (lo:-R≤ l.X t) (hi:l.X t≤100000*l.d+R)
  (lag:zB5 l.f t) {q} (x: |l.X t-q|≤120000000000000):
  l.zAD t≤ H l.d (zAj.clip l.d q)+l.d:=by
 have d:=a.zAR
 have p:0≤ l.d:=by lia
 have k:l.J t≤ zAj.clip l.d (l.X t):=by
  have:=lag.2.2
  unfold J K zAj.clip;lia
 obtain ⟨u,v⟩:=zAj.zAW p (l.X t)
 have cost:=zAj.zKM p u v k
 have change:=zAj.zDT p (zAj.clip l.d (l.X t)) (l.J t) (l.X t) (l.J t)
 have y:=zAj.zHz p (zAj.clip l.d q) (zAj.clip l.d (l.X t))
 have z:=zAj.distance l.d (l.X t) q
 have n: |l.X t-zAj.clip l.d (l.X t)|≤ R:=by
  simp only [zAj.clip,abs_eq_max_neg];lia
 rw [sub_self,abs_zero] at change
 unfold zAD
 simp only [abs_eq_max_neg] at z n x change;lia
theorem zGj {two:Bool} (a:l.Safe) (r:l.zAS s)
  (rg:1000000000000000≤ R∧R≤1000000000000000000000000)
  (lo:0≤ l.K s) (hi:l.K s≤100000*l.d+R-120000000000000)
  (h:Met (back l.f) s m two e)
  (zAq:H l.d (100000*l.d-l.J s)+l.d≤ p+10000*s.w (back l.f)- l.d)
  (price':two=true→ H l.d (l.J s)+l.d≤ p+10000*s.w (back l.f)- l.d):
  l.Out m R (l.Z s+e) p:=by
 obtain ⟨t,j,k,w,n,b,low,up,z⟩:=h
 have mv:=l.zD1 s t
 have d:=a.zAR
 have eq:=zCq l.f (s:=s)
 have h1:l.K s=l.X s+s.w l.f:=rfl
 rw [abs_eq_max_neg] at n
 have x:-R≤ l.X t:=by lia
 have y:l.X t≤100000*l.d+R:=by lia
 have:=r.2.2
 right
 refine ⟨t,j,k,w,x,y,by lia,by lia,?_⟩
 rcases z with z|⟨b',z⟩
 ·have v:=l.rev.zIY (l.zFY a) (by lia:0≤ R) rg.2
   (by rw [revX];lia:-R≤ l.rev.X t)
   (by rw [revX];change _≤100000*l.d+_;lia) z
   (q:=100000*l.d-l.K s) (by rw [revX,abs_eq_max_neg];lia)
  have q:zAj.clip l.rev.d (100000*l.d-l.K s)=100000*l.d-l.J s:=by
   simp only [J,zAj.clip,rev];lia
  rw [q] at v
  have de:l.rev.d=l.d:=rfl
  rw [de] at v
  exact .inr ⟨z,by lia⟩
 rw [zEj] at z
 have v:=l.zIY a (by lia:0≤ R) rg.2 x y z (q:=l.K s) (by rw [abs_eq_max_neg];lia)
 change l.zAD t≤ H l.d (l.J s)+l.d at v
 have:=price' b'
 exact .inl ⟨z,by lia⟩
theorem zFX (a:l.Safe) (g:zBs) (hn:2≤ N) (w:matesWithin m s.pos)
  (r:l.zAS s) (rg:1000000000000000≤ R∧R≤1000000000000000000000000)
  (hi:l.X s≤100000*l.d+R-120000000000000)
  (run:zBf (back l.f) s) (far:100< s.w (back l.f)) (q:49980*l.d≤ l.J s)
  (zAq:max (H l.d (l.J s)) (H l.d (100000*l.d-l.J s))≤ p+10000*s.w (back l.f)-2*l.d):
  l.Out m R (l.Z s) p:=by
 have d:=a.zAR
 have eq:=zCq l.f (s:=s)
 have x:0≤ l.K s:=by unfold J zAj.clip at q;lia
 have cap:l.K s≤100000*l.d+R-120000000000000:=by unfold K;lia
 let L:=s.w (back l.f)+4000000000000
 have len:L≤ l.X s+1000000000000000000000000:=by unfold L;unfold K at x;lia
 rcases zIl _ g.free hn w run (l.zEH a r (by lia:L≤ _)) far le_rfl with h|h
 ·exact .inl (l.zEr r len h)
 rw [← add_zero (l.Z s)]
 refine l.zGj a r rg x cap h ?_ (fun _=> ?_) <;> lia
end KBNK.Duel.Line
namespace KBNK.Duel.Line
open zAg (Node)
open zAj (P Q H)
variable {N m i:ℕ} (l:Line N) {s t:Node N} {L R z p e:ℤ}
theorem zI9 (a:l.Safe) (t:Node N) (_x:49999*l.d≤ l.X t)
  (y:l.X t≤58601*l.d) (q:l.J t≤50000*l.d):
  l.zAD t≤ zAj.W l.d (l.X t) (l.J t)∧
  (49980*l.d≤ l.J t→ max (H l.d (l.J t)) (H l.d (100000*l.d-l.J t))≤ zAj.W l.d (l.X t) (l.J t))∧
  (l.X t≤50001*l.d→ l.zAD t≤ zAj.V l.d (l.J t)∧zAj.V l.d (l.J t)≤ zAj.W l.d (l.X t) (l.J t)+30000*l.d∧
  (49980*l.d≤ l.J t→ max (H l.d (l.J t)) (H l.d (100000*l.d-l.J t))≤ zAj.V l.d (l.J t))):=by
 have:=a.zAR
 have h:=(l.zAW a t).1
 refine ⟨(zAj.zJk (x:=0) (j:=0) (by lia) h q y).1,?_,?_⟩
 ·intro k
  simp only [zAj.W,H,zAj.g];split_ifs <;> lia
 intro high
 obtain ⟨r,u,_,s⟩:=zAj.zF5 (j:=0) (by lia) h q high
 exact ⟨r,u,s⟩
theorem zI8 {st g rate zAs:ℕ} (a:l.Safe) (hn:2≤ N) (w:matesWithin m s.pos)
  (v:zAg.zDs st g rate zAs)
  (r:l.zAS s) (run:zBf (back l.f) s)
  (_x:49999*l.d≤ l.X s) (q:l.J s≤49990*l.d)
  (lb:0< L) (ub:L≤ l.X s-49999*l.d):
  l.Exit m∨∃ t:Node N,∃ j≤ m,matesWithin j t.pos∧
   -2000000000≤ l.Z t-l.Z s∧l.Z t≤ l.Z s∧l.J t≤50000*l.d∧
   t.w l.f≤ -20000000000000∧
   ∃ b:ℤ,0≤ b∧b≤ L+6∧(rate=0→ b=0)∧
    |l.X s-l.X t-b|≤2000000000∧
    3*rate*b+2*zAs*|l.J t-l.J s|≤20000+24*((m:ℤ)-j)∧
    (zBf l.f t∨(zBf (back l.f) t∧(49980*l.d≤ l.J t∨L≤ b))):=by
 let A:=l.K s-49990*l.d
 let B:=2*(N:ℤ)+1000
 have d:=a.zAR
 have gap:s.w (back l.f)=l.X s-l.K s:=by rw [zCq,K];lia
 have lo:A≤0:=by unfold A;unfold J zAj.clip at q;lia
 have len:L≤ l.X s+1000000000000000000000000:=by lia
 rcases zFy _ hn w run v (l.zEH a r (by lia:L≤ _)) (by lia)
   lo (by unfold B;lia:0≤ B) (.inr (by unfold A;lia)) with e|u
 ·exact .inl (l.zEr r len e)
 obtain ⟨t,j,k,wj,⟨b,y,g1,g2,g3,g4,z,p,n,h,ll,e,stop⟩⟩:=u
 have mv:=l.zD1 s t
 have far:y≤ B:=by
  have:=(back l.f).metric t.knight s.knight
  simp only [dj,zAa.u,zAa.dx,zAa.dy,distance,abs_eq_max_neg,B] at h this ⊢;lia
 have cap:l.K t≤49991*l.d:=by rw [abs_eq_max_neg] at h;unfold A at g3;lia
 have near:l.J t≤50000*l.d:=by unfold J zAj.clip;lia
 have cost:3*rate*b+2*zAs*|l.J t-l.J s|≤20000+24*((m:ℤ)-j):=by
  have step: |l.J t-l.J s|≤ |y|+400:=by
   have:=l.diff s t
   simp only [abs_eq_max_neg] at this h ⊢;lia
  have c:=mul_le_mul_of_nonneg_left step (show (0:ℤ)≤ zAs by lia)
  have:=v.chargeLimit
  rw [Nat.cast_sub k] at p
  linarith
 have loc: |l.X s-l.X t-b|≤2000000000:=by rw [abs_eq_max_neg] at n ⊢;lia
 have lag:t.w l.f≤ -20000000000000:=by
  unfold K at cap
  rw [abs_eq_max_neg] at loc
  lia
 refine .inr ⟨t,j,k,wj,by lia,by lia,near,lag,b,g1,g2,z,loc,cost,?_⟩
 rw [zEj] at stop
 rcases stop with z|⟨u,h'⟩
 ·exact .inl z
 refine .inr ⟨u,?_⟩
 unfold A at h'
 rw [abs_eq_max_neg] at h
 unfold J zAj.clip;lia
end KBNK.Duel.Line
namespace KBNK.Duel.Line
open zAg (Node)
open zAj (P Q H)
variable {N m i:ℕ} (l:Line N) {s t:Node N} {L R z p e:ℤ}
theorem zHO (a:l.Safe) (g:zBs) (hn:2≤ N) (w:matesWithin m s.pos)
  (rg:1000000000000000≤ R∧R≤1000000000000000000000000)
  (z:-100000000000≤ l.Z s∧l.Z s≤110000000)
  (x:49999*l.d≤ l.X s∧l.X s≤58601*l.d)
  (lag:s.w l.f≤ -20000000000000)
  (act:zBf l.f s∨(zBf (back l.f) s∧49980*l.d≤ l.J s))
  (h:l.zAD s≤ p)
  (k:49980*l.d≤ l.J s→ max (H l.d (l.J s)) (H l.d (100000*l.d-l.J s))≤ p):
  l.Out m R (l.Z s) (p+2*l.d):=by
 have:=a.zAR
 rcases act with ⟨c,y⟩|⟨b,q⟩
 ·exact .inr ⟨s,m,le_rfl,w,by lia,by lia,by lia,le_rfl,
   .inl ⟨⟨c,y,lag⟩,by lia⟩⟩
 have:=zCq l.f (s:=s)
 have:=k q
 exact l.zFX a g hn w (by unfold zAS;lia) rg (by lia) b (by lia) q (by lia)
theorem zJ1 (a:l.Safe) (g:zBs) (hn:2≤ N) (w:matesWithin m s.pos)
  (rg:1000000000000000≤ R∧R≤1000000000000000000000000)
  (z:-90000000000≤ l.Z s∧l.Z s≤110000000)
  (x:50000*l.d-10000000000≤ l.X s∧l.X s≤50000*l.d+10000000000)
  (q:l.J s≤49990*l.d) (run:zBf (back l.f) s):
  l.Out m R (l.Z s) (zAj.V l.d (l.J s)+10*l.d):=by
 have d:=a.zAR
 rcases l.zI8 a hn w zAg.zHt (by unfold zAS;lia) run
  (by lia) q (by decide:(0:ℤ)<1) (by lia) with h|b
 ·exact .inl h
 obtain ⟨t,j,k,wj,lo,up,e,lag,b,_,_,stop,sx,cost,r⟩:=b
 have z0:=stop rfl
 rw [abs_eq_max_neg] at sx cost
 obtain ⟨_,_,pr⟩:=l.zI9 a t (by lia) (by lia) e
 obtain ⟨u,_,p⟩:=pr (by lia)
 have o:=l.zHO a g hn wj rg (by lia) (by lia) lag
  (r.imp_right (And.imp_right (by lia))) u p
 apply o.zA9 k up
 unfold zAj.V
 lia
theorem zJ0 (a:l.Safe) (g:zBs) (hn:2≤ N) (w:matesWithin m s.pos)
  (rg:1000000000000000≤ R∧R≤1000000000000000000000000)
  (z:-80000000000≤ l.Z s∧l.Z s≤110000000)
  (x:58600*l.d-2≤ l.X s∧l.X s≤58600*l.d+2)
  (q:l.J s≤49990*l.d) (run:zBf (back l.f) s):
  l.Out m R (l.Z s) (zAj.W l.d (l.X s) (l.J s)+40000*l.d):=by
 have d:=a.zAR
 rcases l.zI8 a hn w zAg.zJl (by unfold zAS;lia) run
  (by lia) q (L:=l.X s-50000*l.d) (by lia) (by lia) with h|b
 ·exact .inl h
 obtain ⟨t,j,k,wj,lo,up,e,lag,b,g1,g2,_,sx,cost,r⟩:=b
 rw [abs_eq_max_neg] at sx cost
 have y:49999*l.d≤ l.X t∧l.X t≤58601*l.d:=by lia
 obtain ⟨u,p,pr⟩:=l.zI9 a t y.1 y.2 e
 have pay:zAj.W l.d (l.X t) (l.J t)≤
   zAj.W l.d (l.X s) (l.J s)+l.d+20002*((m:ℤ)-j):=by unfold zAj.W;lia
 by_cases h:zBf l.f t∨(zBf (back l.f) t∧49980*l.d≤ l.J t)
 ·exact (l.zHO a g hn wj rg (by lia) y lag h u p).zA9 k up (by lia)
 obtain ⟨rn,f⟩:=r.resolve_left (fun r=>h (.inl r))
 have nah:¬49980*l.d≤ l.J t:=fun a=>h (.inr ⟨rn,a⟩)
 have pr':=(pr (by lia)).2.1
 exact (l.zJ1 a g hn wj rg (by lia) (by lia) (by lia) rn).zA9 k up (by lia)
theorem zI0 (a:l.Safe) (g:zBs) (hn:2≤ N) (w:matesWithin m s.pos)
  (rg:1000000000000000≤ R∧R≤1000000000000000000000000)
  (z:-70000000000≤ l.Z s∧l.Z s≤110000000)
  (x:60900*l.d≤ l.X s∧l.X s≤100000*l.d+R-120000000000000)
  (far:100< s.w (back l.f)) (run:zBf (back l.f) s):
  l.Out m R (l.Z s) (Q l.d (l.X s) (l.J s)+200000*l.d):=by
 have d:=a.zAR
 have gap:s.w (back l.f)=l.X s-l.K s:=by rw [zCq,K];lia
 have reg:l.zAS s:=by unfold zAS;lia
 by_cases near:49980*l.d≤ l.J s
 ·have pr:=zAj.zLI (by lia) near (l.X s)
  have h:l.X s-l.J s≤ s.w (back l.f)+R:=by unfold J zAj.clip;lia
  exact l.zFX a g hn w reg rg x.2 run far near (by lia)
 let L:=l.X s-58600*l.d
 have len:L≤ l.X s+1000000000000000000000000:=by unfold L;lia
 have f:l.K s<49980*l.d:=by unfold J zAj.clip at near;lia
 rcases fast _ hn w run (l.zEH a reg (by lia:L≤ _)) (by unfold L;lia)
   (.inl (by unfold L;lia)) with h|b
 ·exact .inl (l.zEr reg len h)
 obtain ⟨t,j,k,wj,r,h,l1,l2,v,mv⟩:=b
 have m1:=l.zD1 s t
 have df:=l.diff s t
 unfold L at l1 l2
 rw [abs_eq_max_neg] at mv
 simp only [abs_eq_max_neg] at df
 have hi:l.J t≤49990*l.d:=by lia
 have res:=l.zJ0 a g hn wj rg (by lia) (by lia) hi r
 have ht:l.X t≤58601*l.d:=by lia
 have p:=(zAj.zJk (x:=l.X s) (j:=l.J s) (by lia) (l.zAW a t).1 (by lia) ht).2
 rw [abs_eq_max_neg] at p
 exact res.zA9 k.le (by lia) (by lia)
end KBNK.Duel.Line
namespace KBNK.Duel.Line
open zAg (Node)
open zAj (P Q H)
variable {N m i:ℕ} (l:Line N) {s t:Node N} {L R z p e:ℤ}
theorem Exit.zBb {l:Line N} (o:l.Exit i) (k:i≤ m):l.Exit m:=by
 obtain ⟨u,j,h,w,r⟩:=o
 exact ⟨u,j,h.trans k,w,r⟩
set_option maxHeartbeats 800000 in
theorem zIT (a:l.Safe) (g:zBs) (hn:2≤ N) (w:matesWithin m s.pos)
  (rg:1000000000000000≤ R∧R≤1000000000000000000000000)
  (z:-30000000000≤ l.Z s∧l.Z s≤100000000)
  (x:100000*l.d-R+500000000000000≤ l.X s∧l.X s≤100000*l.d+R-500000000000000)
  (run:zBf l.f s) (sep:9996≤ s.w (back l.f))
  (gate:l.J s≤50002*l.d∨79898*l.d≤ l.J s):
  l.zCy m R (l.Z s) (P l.d (100000*l.d) (l.J s)-50000000*l.d):=by
 have d:=a.zAR
 have r:l.zAS s:=by unfold zAS;lia
 let f:=back l.f
 have rb:zBf (back f) s:=by unfold f;rwa [zEj]
 obtain ⟨t,j,k,wj,u,lo,hi,col,far,zAq,e⟩:=
  zKL f g hn w rb ((l.zAZ a r).via f (by decide)) sep
 have mv:=l.zD1 s t
 rw [abs_eq_max_neg] at u zAq
 unfold f at*
 have reg:l.zAS t:=by unfold zAS;lia
 have c:40000*|l.J t-l.J s|≤20002*((m:ℤ)-j)+l.d:=by
  have:=l.diff s t
  simp only [abs_eq_max_neg] at this ⊢;lia
 have gap:t.w (back l.f)=l.X t-l.K t:=by rw [zCq,K];lia
 obtain ⟨a1,a2⟩:=l.zAW a s
 obtain ⟨b1,b2⟩:=l.zAW a t
 obtain ⟨zB9,pass,late⟩:=zAj.turn (by lia) a1 a2 b1 b2 gate
 have bail (esc:2≤ t.x (back l.f)∨t.y (back l.f)≤ -2):l.Exit m:=by
  obtain ⟨v,i,y,wi,n,h,k'⟩:=zEl l.f (flee _ hn wj
   ((l.zAZ a reg).via _ (by decide)) (by rw [abs_eq_max_neg];lia) esc)
  have:=l.move t v
  have pr:=zDG l.f n
  change loss l.f t v≤ _ at h
  simp only [abs_eq_max_neg] at pr
  exact ⟨v,i,y.trans k,wi,k',by lia⟩
 rcases e with esc|esc|⟨lead,bill⟩|⟨near,h⟩
 ·exact l.free (bail (.inl esc))
 ·exact l.free (bail (.inr esc))
 ·by_cases zAA:l.J t≤67000*l.d
  ·obtain ⟨v,i,y,wi,rn,x1,x2,kn,fee⟩:=zDe _ hn wj
    (((l.zAZ a reg) t.pos.blackKing (by simp [zAa.Near,zAa.dx,zAa.dy])).zBg _)
    lead (by rw [abs_eq_max_neg];lia) col
   have mt:=l.zD1 t v
   have h1:=lag (back l.f) t v
   rw [abs_eq_max_neg] at kn
   have o:=l.zI0 a g hn wi rg (by lia) (by lia) (by lia) rn
   have dif:=l.diff t v
   have pq:=zAj.zKj (by lia:0≤ l.d) (100000*l.d) (l.J t) (l.X v) (l.J v)
   have pr:=zB9 zAA
   simp only [abs_eq_max_neg] at dif pq
   exact ⟨2,by decide,by decide,o.zA9 (by lia) (by lia) (by lia)⟩
  have big:=pass (by lia)
  have hv:0≤ l.K t:=by unfold J zAj.clip at zAA;lia
  have cost:10000*(100000*l.d-l.J t)≤10000*t.w (back l.f)+l.d:=by
   unfold J zAj.clip;lia
  let L:=t.w (back l.f)+4000000000000
  have len:L≤ l.X t+1000000000000000000000000:=by unfold L;lia
  rcases zIR _ g hn wj col lead (l.zEH a reg (by lia:L≤ _))
    (by lia) le_rfl bill (by lia) (by lia) with ex|met
  ·exact l.free (l.zEr reg len ex |>.zBb k)
  have res:=l.zGj a reg rg hv (by lia) met
   (p:=H l.d (100000*l.d-l.J t)- 10000*t.w (back l.f)+2*l.d) (by lia) (by simp)
  exact ⟨4,by decide,by decide,res.zA9 k (by lia) (by lia)⟩
 have len:(5000000000000:ℤ)≤ l.X t+1000000000000000000000000:=by lia
 rcases zLx _ g hn wj (l.zEH a reg (by lia:(5000000000000:ℤ)≤ _))
   far near lo hi col h with ex|met
 ·exact l.free (l.zEr reg len ex |>.zBb k)
 have close:100000*l.d-l.J t≤ R:=by unfold J zAj.clip;lia
 have zAA:H l.d (100000*l.d-l.J t)≤ l.d:=by
  simp only [H,zAj.g];split_ifs <;> lia
 have res:=l.zGj a reg rg (by lia) (by lia) met
  (p:=3*l.d) (by lia) (by simp)
 simp only [abs_eq_max_neg] at c
 exact ⟨6,by decide,by decide,res.zA9 k (by lia) (by lia)⟩
end KBNK.Duel.Line
namespace KBNK.Duel.Line
open zAg (Node)
open zAj (P Q H)
variable {N m i:ℕ} (l:Line N) {s t:Node N} {L R z p e:ℤ}
theorem reverse (a:l.Safe) (g:zBs) (hn:2≤ N) (w:matesWithin m s.pos)
  (rg:1000000000000000≤ R∧R≤1000000000000000000000000)
  (z:-70000000000≤ l.Z s∧l.Z s≤110000000)
  (x:60900*l.d≤ l.X s∧l.X s≤100000*l.d+R-120000000000000)
  (far:l.J s+9000*l.d≤ l.X s) (sep:100< s.w (back l.f)) (run:zBf (back l.f) s):
  l.zCy m R (l.Z s) (l.zAD s-28000000*l.d):=by
 have:=zAj.reverse (by have:=a.zAR;lia:0≤ l.d) x.1 far
 have:=a.zAR
 refine ⟨0,le_rfl,by decide,(l.zI0 a g hn w rg z x sep run).zA9 le_rfl (by lia) ?_⟩
 unfold zAD;rw [zero_mul];lia
set_option maxHeartbeats 600000 in
theorem zKY (a:l.Safe) (g:zBs) (hn:2≤ N) (w:matesWithin m s.pos)
  (rg:1000000000000000≤ R∧R≤1000000000000000000000000)
  (z:-10000000000≤ l.Z s∧l.Z s≤100000000)
  (x:100000*l.d≤ l.X s∧l.X s≤100000*l.d+R-600000000000000)
  (run:zBf l.f s) (sep:9996≤ s.w (back l.f)):
  l.zCy m R (l.Z s) (P l.d (100000*l.d) (l.J s)-27000000*l.d):=by
 have d:=a.zAR
 by_cases gate:l.J s≤50002*l.d∨79898*l.d≤ l.J s
 ·exact (l.zIT a g hn w rg (by lia) (by lia) run sep gate).zA9 le_rfl le_rfl (by lia)
 let A:=50001*l.d-l.J s
 let B:=79899*l.d-l.J s
 have eq:l.K s=l.J s:=by unfold J zAj.clip at*;lia
 have gap:s.w l.f=l.J s-l.X s:=by unfold K at eq;lia
 have reg:l.zAS s:=by unfold zAS;lia
 have room:l.X s+1≤100000*l.d+1000000000000000000000000:=by lia
 rcases zFy l.f hn w run zAg.zHt (l.road a reg (by lia:l.X s+1≤ _))
   (by decide) (by unfold A;lia:A≤0) (by unfold B;lia:0≤ B)
   (.inl (by unfold B;lia)) with h|b
 ·exact l.free (l.zD9 reg room h)
 obtain ⟨t,j,k,wj,⟨b,q,_,_,lo,hi,stop,cost,u,v,h1,h2,e⟩⟩:=b
 have mv:=l.move s t
 have st:=stop rfl
 unfold A at lo e
 unfold B at hi e
 simp only [abs_eq_max_neg] at u v cost
 have q':l.J t=l.K t:=by unfold J zAj.clip;lia
 have far:9996≤ t.w (back l.f):=by rw [zCq,lag l.f s];lia
 have p:=zAj.stay (by lia:0≤ l.d) (by lia:50000*l.d≤ l.J s) (by lia)
  (by lia:50000*l.d≤ l.J t) (by lia)
 have time:P l.d (100000*l.d) (l.J t)≤
   P l.d (100000*l.d) (l.J s)+20002*((m:ℤ)-j)+l.d:=by rw [abs_eq_max_neg] at p;lia
 rcases e with rev|⟨r,zDH⟩
 ·have change:=zAj.zDT (by lia:0≤ l.d) (100000*l.d) (l.J t) (l.X t) (l.J t)
  rw [sub_self,abs_zero,abs_eq_max_neg] at change
  have o:=l.reverse a g hn wj rg (by lia) (by lia) (by lia) (by lia) rev
  unfold zAD at o
  exact o.zA9 k (by lia) (by lia)
 have o:=l.zIT a g hn wj rg (by lia) (by lia) r far (by lia)
 exact o.zA9 k (by lia) (by lia)
theorem zKW (a:l.Safe) (g:zBs) (hn:2≤ N) (w:matesWithin m s.pos)
  (rg:1000000000000000≤ R∧R≤1000000000000000000000000)
  (z:-10000000000≤ l.Z s∧l.Z s≤100000000)
  (x:-R≤ l.X s∧l.X s≤100000*l.d+R-700000000000000)
  (run:zB5 l.f s) (gate:79900*l.d≤ l.J s∨99990*l.d≤ l.X s):
  l.zCy m R (l.Z s) (l.zAD s-20000000*l.d):=by
 have d:=a.zAR
 let L:=max 0 (100000*l.d-l.X s)
 have cap:l.X s+L≤100000*l.d+1000000000000000000000000:=by unfold L;lia
 have r:l.zAS s:=by unfold zAS;lia
 rcases fast l.f hn w ⟨run.1,run.2.1⟩ (l.road a r (by lia:l.X s+L≤ _))
   (le_max_left _ _) (.inr (by have:=run.2.2;lia)) with y|a'
 ·exact l.free (l.zD9 r cap y)
 obtain ⟨t,j,k,wj,rn,x1,x2,x3,u,v⟩:=a'
 have mt:=l.move s t
 have df:=l.diff s t
 simp only [abs_eq_max_neg] at df v
 unfold L at x2 x3
 have far:9996≤ t.w (back l.f):=by rw [zCq,lag l.f s];have:=run.2.2;lia
 have out:=l.zKY a g hn wj rg (by lia) (by lia) rn far
 have c:=zAj.zDT (by lia:0≤ l.d) (100000*l.d) (l.J s) (100000*l.d) (l.J t)
 rw [sub_self,abs_zero,abs_eq_max_neg] at c
 refine out.zA9 k.le (by lia) ?_
 unfold zAD
 by_cases b:l.X s≤100000*l.d
 ·have:=zAj.zKX (by lia) gate b;lia
 have:=zAj.zDT (by lia:0≤ l.d) (l.X s) (l.J s) (100000*l.d) (l.J s)
 rw [sub_self,abs_zero,abs_eq_max_neg] at this
 lia
end KBNK.Duel.Line
namespace KBNK.Duel.Line
open zAg (Node)
open zAj (P Q H)
variable {N m i:ℕ} (l:Line N) {s t:Node N} {L R z p e:ℤ}
theorem work (a:l.Safe) (_k:i≤ m) (h:l.J s≤79900*l.d) {b q:ℤ}
  (b1:0≤ b) (b2:b≤5*l.d+6) (q1:-5*l.d-3≤ q) (q2:q≤5*l.d+3)
  (x: |dx l.f s t-b|≤2000000000) (y: |dj l.f s t-q|≤400)
  (p:(l.X s≤ zAj.U l.d (l.J s)+10*l.d∧18*b+40*|q|≤648+24*((m:ℤ)-i))∨
   (zAj.U l.d (l.J s)+10*l.d< l.X s∧36*b+32*|q|≤648+24*((m:ℤ)-i))):
  l.zAD t≤ l.zAD s+20000*((m:ℤ)-i)+l.d∧
  (5*l.d≤ b∨q< -5*l.d∨5*l.d< q→(i:ℤ)+l.d≤ m):=by
 have d:=a.zAR
 have mv:=l.move s t
 have df:=l.diff s t
 have pr:=zAj.zDT (by lia:0≤ l.d) (l.X s+b) (l.J t) (l.X t) (l.J t)
 rw [sub_self,abs_zero] at pr
 have v: |l.J t-l.J s|≤6*l.d:=by simp only [abs_eq_max_neg] at df y ⊢;lia
 have r:=zAj.zNv (l.zAW a t).1 (by lia) h v (x:=l.X s) (y:=l.X s+b)
  (by lia) (by lia)
 unfold zAD
 simp only [abs_eq_max_neg] at df x y v p pr r
 lia
structure zDR (s:Node N) (R:ℤ):Prop where
 run:zB5 l.f s
 z:-10000000000≤ l.Z s∧l.Z s≤100000000
 x:-R≤ l.X s∧l.X s≤100000*l.d+R-700000000000000
def More (s:Node N) (m:ℕ) (R:ℤ):=
 ∃ t:Node N,∃ i< m,matesWithin i t.pos∧l.zDR t R∧
  l.Z t≤ l.Z s∧l.zAD t≤ l.zAD s+20002*((m:ℤ)-i)
theorem zKy (a:l.Safe) (hn:2≤ N) (w:matesWithin m s.pos)
  (rg:1000000000000000≤ R∧R≤1000000000000000000000000)
  (st:l.zDR s R) (h:l.J s≤79900*l.d)
  (x:l.X s< zAj.U l.d (l.J s)-2*l.d):l.Exit m∨l.More s m R:=by
 have d:=a.zAR
 obtain ⟨lo,hi,_⟩:=zAj.zHQ (by lia) (l.zAW a s).1 h
 obtain ⟨⟨c,y,far⟩,z,r⟩:=st
 have reg:l.zAS s:=by unfold zAS;lia
 let L:=zAj.U l.d (l.J s)-l.X s-l.d
 have len:l.X s+L≤100000*l.d+1000000000000000000000000:=by unfold L;lia
 rcases fast l.f hn w ⟨c,y⟩ (l.road a reg (by lia:l.X s+L≤ _))
   (by unfold L;lia) (.inr (by lia)) with v|b
 ·exact .inl (l.zD9 reg len v)
 obtain ⟨t,j,k,wj,⟨ct,yt⟩,v,b1,b2,fee,kn⟩:=b
 have mv:=l.move s t
 have df:=l.diff s t
 have:=lag l.f s t
 unfold L at b1 b2
 simp only [abs_eq_max_neg] at kn df
 refine .inr ⟨t,j,k,wj,⟨⟨ct,yt,by lia⟩,by lia,by lia⟩,by lia,?_⟩
 have u:=zAj.zMQ (l.zAW a s).1 (by lia) (x:=l.X s)
  (show l.X t≤ zAj.U l.d (l.J s) by lia)
 have p:=zAj.zDT (by lia:0≤ l.d) (l.X t) (l.J s) (l.X t) (l.J t)
 rw [sub_self,abs_zero,abs_eq_max_neg] at p
 unfold zAD;lia
end KBNK.Duel.Line
namespace KBNK.Duel.Line
open zAg (Node)
open zAj (P Q H)
variable {N m i:ℕ} (l:Line N) {s t:Node N} {L R z p e:ℤ}
set_option maxHeartbeats 800000 in
theorem zM8 (a:l.Safe) (g:zBs) (hn:2≤ N) (w:matesWithin m s.pos)
  (rg:1000000000000000≤ R∧R≤1000000000000000000000000)
  (st:l.zDR s R) (z:-10000< l.Z s) (h:l.J s≤79900*l.d)
  (x:zAj.U l.d (l.J s)-2*l.d≤ l.X s∧l.X s≤99990*l.d):
  l.zCy m R (l.Z s) (l.zAD s-10000000*l.d)∨l.More s m R:=by
 have d:=a.zAR
 have band:=zAj.zHQ (by lia) (l.zAW a s).1 h
 have sep:s.w l.f+5*l.d≤ -3000000000:=by unfold J zAj.clip K at h band x;lia
 obtain ⟨⟨c,y,_⟩,zr,_⟩:=st
 have reg:l.zAS s:=by unfold zAS;lia
 obtain ⟨u,v,r,b,speed,ch⟩:∃ u v r b,zAg.zDs u v r b∧
   ((l.X s≤ zAj.U l.d (l.J s)+10*l.d∧r=6∧b=20)∨
   (zAj.U l.d (l.J s)+10*l.d< l.X s∧r=12∧b=16)):=by
  rcases le_or_gt (l.X s) (zAj.U l.d (l.J s)+10*l.d) with t|t
  ·exact ⟨_,_,_,_,zAg.zLJ,.inl ⟨t,rfl,rfl⟩⟩
  exact ⟨_,_,_,_,zAg.zJl,.inr ⟨t,rfl,rfl⟩⟩
 rcases zFy l.f hn w ⟨c,y⟩ speed (l.road a reg (L:=5*l.d) (by lia))
   (by lia) (A:=-5*l.d) (by lia) (by lia) (.inl sep) with e|o
 ·exact .inl (l.free (l.zD9 reg (by lia) e))
 obtain ⟨t,i,k,wi,⟨p,q,p1,p2,q1,q2,_,cost,xx,yy,low,hi,stop⟩⟩:=o
 rw [Nat.cast_sub k] at cost
 obtain ⟨pay,time⟩:=l.work a k h p1 p2 q1 q2 xx yy (by
  rcases ch with ⟨h,rfl,rfl⟩|⟨h,rfl,rfl⟩ <;> norm_num at cost <;> lia)
 have mv:=l.move s t
 have df:=l.diff s t
 have lag':=lag l.f s t
 have gap:s.w l.f≤ l.J s-l.X s:=by unfold J zAj.clip K at h ⊢;lia
 simp only [abs_eq_max_neg] at xx yy df
 rcases stop with rn|⟨⟨ct,yt⟩,full⟩
 ·have out:=l.reverse a g hn wi rg (by lia) (by lia) (by lia) (by rw [zCq];lia) rn
  exact .inl (out.zA9 k (by lia) (by lia))
 have:=time full
 exact .inr ⟨t,i,by lia,wi,⟨⟨ct,yt,by lia⟩,by lia,by lia⟩,by lia,by lia⟩
theorem zEG (run:zB5 l.f s):zCf l.f s:=
 .inl ⟨run.2.1,.inr (.inr (by have:=run.2.2;rw [abs_eq_max_neg];lia))⟩
theorem zCv (a:l.Safe) (g:zBs) (hn:2≤ N) (w:matesWithin m s.pos)
  (rg:1000000000000000≤ R∧R≤1000000000000000000000000) (st:l.zDR s R):
  l.zCy m R (l.Z s) (l.zAD s-10000000*l.d):=by
 induction m using Nat.strong_induction_on generalizing s with
 | h m ih=>
  have d:=a.zAR
  by_cases z:l.Z s≤ -10000
  ·have:=st.x
   have:=st.z
   exact l.free ⟨s,m,le_rfl,w,l.zEG st.run,by lia⟩
  by_cases h:79900*l.d≤ l.J s∨99990*l.d≤ l.X s
  ·exact (l.zKW a g hn w rg st.z st.x st.run h).zA9 le_rfl le_rfl (by lia)
  suffices l.zCy m R (l.Z s) (l.zAD s-10000000*l.d)∨l.More s m R by
   rcases this with o|⟨t,i,k,wi,st',zz,p⟩
   ·exact o
   exact (ih i k wi st').zA9 k.le zz (by lia)
  by_cases x:l.X s< zAj.U l.d (l.J s)-2*l.d
  ·exact (l.zKy a hn w rg st (by lia) x).imp_left (l.free)
  exact l.zM8 a g hn w rg st (by lia) (by lia) (by lia)
end KBNK.Duel.Line
namespace KBNK.Duel.Line
open zAg (Node)
open zAj (P Q H)
variable {N m i:ℕ} (l:Line N) {s t:Node N} {L R z p e:ℤ}
def zCe (m:ℕ) (p:ℤ):=
 ∃ t:Node N,∃ i≤ m,matesWithin i t.pos∧zCf l.f t∧
  -2000000000000000000000000≤ l.X t∧l.X t≤100000*l.d+2000000000000000000000000∧
  -500000000000000≤ l.Z t∧l.Z t≤100000000∧
  (l.Z t≤ -10000∨l.Z t*(670100000*l.d)≤ p+20002*((m:ℤ)-i))
theorem zB9 (r:l.Exit m):l.zCe m p:=by
 obtain ⟨t,i,k,w,h,x,y,z,b⟩:=r
 exact ⟨t,i,k,w,h,x,y,z,by lia,.inl b⟩
theorem zCe.zGa {l:Line N} {q} (o:l.zCe i p) (k:i≤ m)
  (h:p≤ q+20002*((m:ℤ)-i)):l.zCe m q:=by
 obtain ⟨t,j,e,w,v,x,y,z,b,r⟩:=o
 exact ⟨t,j,e.trans k,w,v,x,y,z,b,r.imp_right (by lia)⟩
theorem turn (o:l.rev.zCe m p):l.zCe m p:=by
 obtain ⟨t,j,e,w,v,x,y,z,b,r⟩:=o
 rw [revX] at x y
 rw [revZ] at z b r
 rw [show l.rev.d=l.d from rfl] at y r
 exact ⟨t,j,e,w,(zD2 _).mp v,by lia,by lia,z,b,r⟩
theorem zNj (a:l.Safe) (g:zBs) (hn:2≤ N) (w:matesWithin m s.pos)
  (n:ℕ) (rg:1000000000000000≤ R∧R+n*1000000000000000≤1000000000000000000000000)
  (st:l.zDR s R) (z:l.Z s+6*n≤100000000):
  l.zCe m (l.zAD s+l.Z s*(670100000*l.d)+l.d-(n:ℤ)*(10000000*l.d)):=by
 induction n generalizing l s R m with
 | zero=>
  have d:=a.zAR
  have x:=st.x
  have b:=st.z
  have low:-l.d≤ l.zAD s:=by
   have:=l.zAW a s
   unfold zAD P zAj.g;split_ifs <;> lia
  refine ⟨s,m,le_rfl,w,l.zEG st.run,by lia,by lia,by lia,b.2,.inr ?_⟩
  simp;lia
 | succ n ih=>
  push_cast at rg z ⊢
  rw [add_mul,one_mul]
  obtain ⟨e,h,b,o⟩:=l.zCv a g hn w (by lia:1000000000000000≤ R∧_) st
  rcases o with o|⟨t,i,k,wi,x,y,v,c,r⟩
  ·exact l.zB9 o
  by_cases zz:l.Z t≤ -10000
  ·have saved:zCf l.f t:=r.elim (fun b=>l.zEG b.1)
    (fun b=>(zD2 _).mp (l.rev.zEG b.1))
   exact l.zB9 ⟨t,i,k,wi,saved,by lia,by lia,v,zz⟩
  have dr:=a.zAR
  have a1:=mul_le_mul_of_nonneg_right c (show 0≤670100000*l.d by lia)
  rw [add_mul] at a1
  let R':=R+1000000000000000
  have rg':1000000000000000≤ R'∧R'+n*1000000000000000≤1000000000000000000000000:=by
   unfold R';lia
  rcases r with ⟨rt,p⟩|⟨rt,p⟩
  ·have u:=ih l a wi rg' ⟨rt,by lia,by unfold R';lia⟩ (by lia)
   exact u.zGa k (by lia)
  have st':l.rev.zDR t R':=⟨rt,by rw [revZ];lia,by
   rw [revX];change -R'≤ _∧_≤100000*l.d+R'-_;unfold R';lia⟩
  have u:=l.turn (ih l.rev (l.zFY a) wi rg' st' (by rw [revZ];lia))
  rw [revZ,show l.rev.d=l.d from rfl] at u
  exact u.zGa k (by lia)
def Paid (m:ℕ):=l.zCe m (-6701000000000*l.d)
theorem Paid.zBb {l:Line N} (a:l.Paid i) (k:i≤ m):l.Paid m:=
 zCe.zGa a k (by lia)
theorem zGx (a:l.Safe) (g:zBs) (hn:2≤ N) (w:matesWithin m s.pos)
  (run:zB5 l.f s) (x:-1000000000000000000≤ l.X s∧l.X s≤100000*l.d+1000000000000000000)
  (z:-500000000000000≤ l.Z s∧l.Z s≤20000):l.Paid m:=by
 by_cases low:l.Z s≤ -10000
 ·exact l.zB9 ⟨s,m,le_rfl,w,l.zEG run,by lia⟩
 have d:=a.zAR
 have b:=l.zAW a s
 have hi:l.zAD s≤6000000000*l.d:=by
  unfold zAD P zAj.mid zAj.slow zAj.g
  split_ifs <;> lia
 have fee:=mul_le_mul_of_nonneg_right z.2 (by lia:0≤670100000*l.d)
 have o:=l.zNj a g hn w 10000000 (R:=2000000000000000000) (by norm_num)
  ⟨run,by lia,by lia⟩ (by lia)
 exact o.zGa le_rfl (by push_cast;lia)
theorem zC5 (a:l.Safe) (g:zBs) (hn:2≤ N) (w:matesWithin m s.pos)
  (run:zB5 l.f s∨zB5 (back l.f) s)
  (x:-1000000000000000000≤ l.X s∧l.X s≤100000*l.d+1000000000000000000)
  (z:-500000000000000≤ l.Z s∧l.Z s≤20000):l.Paid m:=by
 rcases run with r|r
 ·exact l.zGx a g hn w r x z
 apply l.turn
 exact l.rev.zGx (l.zFY a) g hn w r (by rw [revX];change _∧_≤100000*l.d+_;lia)
  (by rwa [revZ])
end KBNK.Duel.Line
namespace KBNK.Duel.Line
open zAg (Node)
open zAj (P Q H)
variable {N m i:ℕ} (l:Line N) {s t:Node N} {L R z p e:ℤ}
theorem zJV (a:l.Safe) (g:zBs) (hn:2≤ N) (w:matesWithin m s.pos) (run:zBf l.f s)
  (x: |l.X s|≤2000000000000000) (z: |l.Z s|≤10000) (far:50000000000000≤ s.w l.f):
  l.Paid m:=by
 have d:=a.zAR
 rw [abs_eq_max_neg] at x z
 have r:l.zAS s:=by unfold zAS;lia
 let B:=2*(N:ℤ)+500
 rcases zFy l.f hn w run zAg.zHt (l.road a r (L:=1) (by lia))
   (by decide) (A:=50000000000000-s.w l.f) (by lia) (B:=B)
   (by unfold B;lia) (.inr (by lia)) with e|b
 ·exact l.zB9 (l.zD9 r (by lia) e)
 obtain ⟨t,i,k,wi,⟨p,q,_,_,low,_,zC7,_,xx,yy,lb,hi,stop⟩⟩:=b
 have zero:=zC7 rfl
 have mv:=l.move s t
 have lag':=lag l.f s t
 rw [abs_eq_max_neg] at xx yy
 have bd:dj l.f s t≤2*(N:ℤ):=by
  have v:=l.f.metric t.knight s.knight
  simp only [dj,zAa.u,zAa.dx,zAa.dy,distance,abs_eq_max_neg] at v ⊢
  lia
 unfold B at stop
 rcases stop with ⟨c,y⟩|⟨rn,hit⟩
 ·exact (l.zC5 a g hn wi (.inr ⟨c,y,by rw [zCq];lia⟩) (by lia) (by lia)).zBb k
 have reg:l.zAS t:=by unfold zAS;lia
 rcases zIl l.f g.free hn wi rn (l.road a reg (L:=55000000000000) (by lia))
   (by lia) (by lia) with e|b
 ·exact l.zB9 ((l.zD9 reg (by lia) e).zBb k)
 obtain ⟨u,j,h,wj,y,_,_,_,v⟩:=b
 have:=l.move t u
 rw [abs_eq_max_neg] at y
 exact (l.zC5 a g hn wj (v.imp_right And.right) (by lia) (by lia)).zBb (h.trans k)
theorem zJ6 (a:l.Safe) (g:zBs) (hn:2≤ N) (w:matesWithin m s.pos)
  (x: |l.X s|≤1000000000000000) (z: |l.Z s|≤9900) (lead:s.x l.f≤ -2)
  (sep:s.x l.f≤ -1000000000000∨60000000000000≤ |s.w l.f|):
  l.Paid m:=by
 have d:=a.zAR
 rw [abs_eq_max_neg] at x z
 have r:l.zAS s:=by unfold zAS;lia
 have room:=l.zAZ a r
 rcases sep with huge|far
 ·obtain ⟨t,j,k,wj,n,h,v⟩:=big l.f hn w huge (room.via l.f (by decide))
  have:=l.move s t
  have b:=zDG l.f n
  change loss l.f s t≤ _ at h
  simp only [abs_eq_max_neg] at b
  exact l.zB9 ⟨t,j,k,wj,v,by lia⟩
 obtain ⟨t,j,k,wj,rn,lo,hi,kn,fee⟩:=zDe l.f hn w
  (room _ (by simp [zAa.Near,zAa.dx,zAa.dy])) lead (by lia)
  (c:=(s.v l.f+1)%2) (by unfold zAa.Hue;lia)
 have:=l.move s t
 have lag':=lag l.f s t
 rw [abs_eq_max_neg] at far kn
 by_cases h:t.w l.f≤ -20000000000000
 ·exact (l.zGx a g hn wj ⟨rn.1,rn.2,h⟩ (by lia) (by lia)).zBb k.le
 exact (l.zJV a g hn wj rn (by rw [abs_eq_max_neg];lia)
  (by rw [abs_eq_max_neg];lia) (by lia)).zBb k.le
end KBNK.Duel.Line
namespace KBNK.Duel
open zAg (Node)
variable {N m i:ℕ} (f:zAa N) {s t p:Node N} {T B M:ℤ}
def zE8 (p:Node N) (T:ℤ):=
 ∀ z,-1000000000000000000≤ f.u p.pos.blackKing z→
  f.u p.pos.blackKing z≤2*T+1000000000000000000→
  |f.v p.pos.blackKing z|≤10000000000000000→ f.Room z
set_option maxHeartbeats 800000 in
theorem zLf (hn:2≤ N) (w:matesWithin m s.pos) (road:zE8 f p T)
  (low:10000000000000000≤ dx f p s) (high:dx f p s≤2*T-10000000000000000)
  (v: |loss f p s|≤500000000000000) (b: |B|≤1000000000000000)
  (saved:zCf f s):
  ∃ t:Node N,∃ i< m,matesWithin i t.pos∧ |loss f s t|≤90∧
   (|dx f p t-2*T|≤120∨ |dx f p t-2*B|≤120):=by
 have fly (g:zAa N) (cap:g.Can s)
   (side:∀ z, |g.v s.pos.blackKing z|= |f.v s.pos.blackKing z|)
   (zEi:(∀ z,g.u s.pos.blackKing z=f.u s.pos.blackKing z)∨
    (∀ z,g.u s.pos.blackKing z=-f.u s.pos.blackKing z)):
   ∃ t:Node N,∃ i< m,matesWithin i t.pos∧ |loss f s t|≤90∧
    (|dx f p t-2*T|≤120∨ |dx f p t-2*B|≤120):=by
  let h:=dx f p s
  obtain ⟨L,r,a⟩:∃ L:ℤ,100≤ L∧
    ((2*L≤2*T-h∧2*T-h≤2*L+1∧∀ z,g.u s.pos.blackKing z=f.u s.pos.blackKing z)∨
     (2*L≤ h-2*B∧h-2*B≤2*L+1∧∀ z,g.u s.pos.blackKing z=-f.u s.pos.blackKing z)):=by
   unfold h
   rw [abs_eq_max_neg] at b
   rcases zEi with a|a
   ·exact ⟨(2*T-dx f p s)/2,by lia,.inl ⟨by lia,by lia,a⟩⟩
   exact ⟨(dx f p s-2*B)/2,by lia,.inr ⟨by lia,by lia,a⟩⟩
  have wide:g.Wide s L:=by
   intro z x y k
   have sum:-168≤ g.u s.pos.blackKing z∧g.u s.pos.blackKing z≤2*L+120:=by
    simp only [zAa.u,zAa.v,abs_eq_max_neg] at k ⊢;lia
   rw [side] at k
   apply zAa.Room.zBg (f:=f)
   apply road
   all_goals
    rcases a with ⟨lo,hi,e⟩|⟨lo,hi,e⟩ <;> rw [e] at sum <;>
     simp only [h,dx,loss,zAa.u,zAa.v,zAa.dx,zAa.dy,abs_eq_max_neg] at low high lo hi b v k sum ⊢ <;> lia
  obtain ⟨t,i,k,wi,q⟩:=g.fly hn w cap r wide
  have y:=q.tilt
  have x:=q.low
  have z:=q.high
  have u: |g.u s.pos.blackKing t.pos.blackKing-2*L|≤116:=by
   simp only [zAa.u,zAa.v,abs_eq_max_neg] at y ⊢;lia
  rw [side] at y
  refine ⟨t,i,k,wi,y,?_⟩
  rw [addX f p s]
  rcases a with ⟨lo,hi,e⟩|⟨lo,hi,e⟩ <;> rw [e] at u <;>
   simp only [h,dx,abs_eq_max_neg] at lo hi u ⊢ <;> lia
 rcases saved with h|h|h|h
 ·exact fly _ h (by intro;rfl) (.inl (by intro;rfl))
 ·exact fly _ h (by intro;rw [zCK]) (.inr (by intro;rw [zDx]))
 ·apply fly _ h
  ·intro;simp only [away,zAe.zAu,zAe.Way.a,zAe.Way.b,zAa.flip,zAa.v,
    zAa.dx,zAa.dy,abs_eq_max_neg];lia
  right;intro;simp only [away,zAe.zAu,zAe.Way.a,zAe.Way.b,zAa.flip,zAa.u,
   zAa.dx,zAa.dy];lia
 apply fly _ h
 ·intro;simp only [away,back,zAe.zAu,zAe.Way.a,zAe.Way.b,zAa.flip,zAa.v,
   zAa.dx,zAa.dy,abs_eq_max_neg];lia
 left;intro;simp only [away,back,zAe.zAu,zAe.Way.a,zAe.Way.b,zAa.flip,zAa.u,
  zAa.dx,zAa.dy];lia
end KBNK.Duel
namespace KBNK.Duel
open zAg (Node)
variable {N m i:ℕ} (f:zAa N) {s t p:Node N} {T B M:ℤ}
def span (M T:ℤ):=(2*T-4*M)/100000
def zCn (p:Node N) (M T:ℤ):Line N:=
 ⟨f,span M T,f.x p.pos.blackKing+f.y p.pos.blackKing+2*M,f.x p.pos.blackKing-f.y p.pos.blackKing⟩
theorem zI4 (p s:Node N) (M T:ℤ):
  (zCn f p M T).X s=dx f p s-2*M∧(zCn f p M T).Z s=loss f p s:=by
 simp only [zCn,Line.X,Line.Z,dx,loss,zAa.u,zAa.v,zAa.dx,zAa.dy];lia
def zE7 (M T:ℤ) (p t:Node N) (m i:ℕ):=
 |loss f p t|≤600000000000000∧loss f p t≤1000000000∧
  loss f p t*(670100000*span M T)≤20002*((m:ℤ)-i)
theorem zJG (hn:2≤ N) (g:zBs) (w:matesWithin m s.pos)
  (zAR:10000000000000000000000000000000000000000≤ M)
  (len:45*M≤ T) (b: |B|≤1000000000000000) (road:zE8 f p T)
  (near:f.Near p.pos.blackKing s.pos.blackKing 4095) (start:f.zBJ s):
  ∃ t:Node N,∃ i< m,matesWithin i t.pos∧zE7 f M T p t m i∧
   (|dx f p t-2*T|≤120∨ |dx f p t-2*B|≤120):=by
 let l:=zCn f p M T
 have e:l.d=span M T:=rfl
 have a:l.Safe:=by
  constructor
  ·rw [e];unfold span;lia
  intro z x y v
  change f.Room z
  apply road <;> simp only [l,zCn,span,zAa.u,zAa.v,zAa.dx,zAa.dy,abs_eq_max_neg] at x y v ⊢ <;> lia
 have wide:f.Wide s (M+100000000000000):=by
  intro z x y u
  apply road <;> simp only [zAa.Near,zAa.u,zAa.v,zAa.dx,zAa.dy,abs_eq_max_neg] at near x y u ⊢ <;> lia
 obtain ⟨r,j,h,wj,u,v,lead,far⟩:=f.zMX hn w start (by lia:100≤ M) wide
 have x:=zDG f near
 have rel:=zI4 f p r M T
 change |dx f s r-2*M|≤ _ at u
 change |loss f s r|≤ _ at v
 rw [addX f p s,addD f p s] at rel
 simp only [abs_eq_max_neg] at x u v
 obtain ⟨t,i,k,wi,save,lo,hi,v1,v2,pay⟩:=l.zJ6 a g hn wj
  (by change |(zCn f p M T).X _|≤ _;rw [abs_eq_max_neg];lia)
  (by change |(zCn f p M T).Z _|≤ _;rw [abs_eq_max_neg];lia) lead far
 have eq:=zI4 f p t M T
 change l.X t=_∧l.Z t=_ at eq
 have ld:2*T-4*M-100000≤100000*l.d∧100000*l.d≤2*T-4*M:=by
  rw [e];unfold span;lia
 obtain ⟨q,y,tj,wy,fine,endAt⟩:=zLf f hn wi road (by lia) (by lia)
  (by rw [abs_eq_max_neg];lia) b save
 refine ⟨q,y,by lia,wy,?_,endAt⟩
 unfold zE7
 rw [addD f p t,← e]
 rw [abs_eq_max_neg] at fine ⊢
 refine ⟨by lia,by lia,?_⟩
 have d:=a.zAR
 rcases pay with low|cost
 ·exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by lia) (by lia)) (by lia)
 have q:=mul_le_mul_of_nonneg_right (show loss f p t+loss f t q≤ l.Z t+10000 by lia)
  (show 0≤670100000*l.d by lia)
 rw [add_mul (l.Z t)] at q
 lia
end KBNK.Duel
namespace KBNK.Duel
open zAg (Node)
variable {N m i:ℕ} (f:zAa N) {s t p:Node N} {T B M:ℤ}
def zGd (p:Node N) (X Y:ℤ):=
 ∀ z,f.x p.pos.blackKing-20000≤ f.x z→ f.x z≤ X+20000→
  min (f.y p.pos.blackKing) Y-20000≤ f.y z→
  2*f.y z≤ X-f.x p.pos.blackKing+Y+f.y p.pos.blackKing+40000→ f.Room z
set_option maxHeartbeats 600000 in
theorem zJp (hn:2≤ N) (w:matesWithin m s.pos)
  (near:f.Near p.pos.blackKing s.pos.blackKing 4095)
  (start:f.zBJ s) {X Y:ℤ}
  (len: |Y-f.y p.pos.blackKing|+30000≤ X-f.x p.pos.blackKing)
  (road:zGd f p X Y):
  ∃ t:Node N,∃ i< m,matesWithin i t.pos∧
   |f.x t.pos.blackKing-X|≤13∧ |f.y t.pos.blackKing-Y|≤5000:=by
 let L:=X-f.x s.pos.blackKing
 let D:=Y-f.y s.pos.blackKing
 simp only [zAa.Near,zAa.dx,zAa.dy,abs_eq_max_neg] at near len
 have dl: |D|+10000≤ L:=by unfold D L;rw [abs_eq_max_neg];lia
 obtain ⟨b,lo,hi,far⟩:∃ b:ℤ,L+D-1≤2*b∧2*b≤ L+D+4400∧
   1050≤ |f.dx s.pos.blackKing s.knight-b|:=by
  by_cases z:f.dx s.pos.blackKing s.knight≤(L+D)/2+1100
  ·exact ⟨(L+D)/2+2200,by lia,by lia,by rw [abs_eq_max_neg];lia⟩
  exact ⟨(L+D)/2,by lia,by lia,by rw [abs_eq_max_neg];lia⟩
 rw [abs_eq_max_neg] at dl
 have path:f.Wide s b:=by
  intro z x y v
  apply road <;> simp only [L,D,zAa.v,zAa.dx,zAa.dy,abs_eq_max_neg] at x y v lo hi ⊢ <;> lia
 obtain ⟨u,j,k,wj,a⟩:=f.fly hn w (f.zC1 start).1 (by lia:100≤ b) path
 have q:=f.zDM a far
 have x:=a.low
 have y:=a.high
 have v:=a.tilt
 let c:=X-f.x u.pos.blackKing
 simp only [L,D,zAa.v,zAa.dx,zAa.dy,abs_eq_max_neg] at x y v lo hi dl
 have path':f.flip.Wide u c:=by
  intro z e g h
  apply f.zFu
  apply road <;> simp only [c,zAa.flip,zAa.v,zAa.dx,zAa.dy,abs_eq_max_neg] at e g h ⊢ <;> lia
 obtain ⟨t,i,r,wi,h⟩:=f.flip.fly hn wj (f.zC1 q).2 (by unfold c;lia:100≤ c) path'
 have a1:=h.low
 have a2:=h.high
 have a3:=h.tilt
 refine ⟨t,i,r.trans k,wi,?_⟩
 simp only [c,zAa.flip,zAa.v,zAa.dx,zAa.dy,abs_eq_max_neg] at a1 a2 a3 ⊢
 lia
end KBNK.Duel
namespace KBNK.Duel
open zAg (Node)
structure zBC where
 M:ℤ
 c:ℤ
 big:10000000000000000000000000000000000000000≤ M
 scale:999999*M≤ c
namespace zBC
variable {N m i:ℕ} (b:zBC) (f:zAa N) {s t p:Node N} {v T:ℤ}
def H:=b.M/10
def zA6 (p:Node N):=max (100*b.M) (f.x p.pos.blackKing-f.y p.pos.blackKing)
def rim (p:Node N):=min (b.c-30*b.M) (f.y p.pos.blackKing-f.x p.pos.blackKing)
def zDq:=∀ z,-b.c≤ f.x z→ f.x z≤ b.c→ -b.c≤ f.y z→ f.y z≤ b.c→ f.Room z
def zE6:=∀ z,0≤ f.x z→ f.x z≤2*b.c→0≤ f.y z→ f.y z≤2*b.c→ f.Room z
def zDO:=∀ z,-2*b.c≤ f.x z→ f.x z≤0→0≤ f.y z→ f.y z≤2*b.c→ f.Room z
def Core (p:Node N):=
 b.zDq f∧ |f.x p.pos.blackKing-3*b.M|≤1000000000000000∧
 f.y p.pos.blackKing≤ -50*b.M∧b.zA6 f p≤ b.c-20*b.M+1000000000
def Edge (p:Node N):=
 b.zDO f∧ |f.y p.pos.blackKing-b.H|≤1000000000000000∧
  -b.c≤ f.x p.pos.blackKing∧f.x p.pos.blackKing≤0
def Pay (v u:ℤ) (m i:ℕ):=0< u→ u≤ b.M∧67*(v-110*b.M)*u≤100*((m:ℤ)-i)
def Next (N:ℕ) (v:ℤ) (m:ℕ):=
 ∃ (t:Node N) (g:zAa N),∃ i< m,matesWithin i t.pos∧
  ((b.Core g t∧b.Pay v (b.zA6 g t-v) m i)∨
   (b.c-30*b.M≤ v∧b.Edge g t∧b.rim g t=b.c-30*b.M))
def zE3 (N:ℕ) (v:ℤ) (m:ℕ):=
 ∃ (t:Node N) (g:zAa N),∃ i< m,matesWithin i t.pos∧
  b.Edge g t∧b.Pay v (v-b.rim g t) m i
theorem zAq {u:ℤ} (a:zE7 f b.M T p t m i)
  (l:45*b.M≤ T) (h:v≤ T+106*b.M) (k:i≤ m)
  (x:0< u→ u≤ loss f p t):b.Pay v u m i:=by
 intro z
 obtain ⟨_,zAA,cost⟩:=a
 have y:=x z
 have big:=b.big
 have pos:0≤ span b.M T:=by unfold span;lia
 have D:2*(v-110*b.M)≤100000*span b.M T:=by unfold span;lia
 have e:=mul_le_mul_of_nonneg_right D z.le
 have q:=mul_le_mul_of_nonneg_right y (show 0≤670100000*span b.M T by lia)
 refine ⟨by lia,?_⟩
 linarith only [e,q,cost,show (i:ℤ)≤ m by lia]
def zAv (i j:ℤ):zAa N where
 x z:=f.x z+i
 y z:=f.y z+j
 metric a d:=by simpa only [add_sub_add_right_eq_sub] using f.metric a d
def zEE:=zAv (away f).flip (-2*b.c) 0
def dock:=zAv (back f) 0 (2*b.c)
theorem zI3 (h:b.zDO f):b.zDO (b.zEE f):=by
 intro z a x y d
 apply zAa.Room.zBg (f:=f)
 apply h <;> simp only [zEE,zAv,away,zAe.zAu,zAe.Way.a,zAe.Way.b,zAa.flip] at a x y d ⊢ <;> lia
theorem zIb (h:b.zE6 f):b.zDO (b.dock f):=by
 intro z a x y d
 apply zAa.Room.zBg (f:=f)
 apply h <;> simp only [dock,zAv,back,zAe.zAu,zAe.Way.a,zAe.Way.b,zAa.flip] at a x y d ⊢ <;> lia
end zBC
end KBNK.Duel
namespace KBNK.Duel.zBC
open zAg (Node)
variable {N m i:ℕ} (b:zBC) (f:zAa N) {s t p:Node N} {v T:ℤ}
theorem choose (o:b.zDO f)
  (x:-b.c-b.M≤ f.x p.pos.blackKing∧f.x p.pos.blackKing≤0)
  (h: |f.y p.pos.blackKing-b.H|≤1000000000000000):
  ∃ g,b.Edge g p∧b.rim g p=b.rim f p:=by
 by_cases r:-b.c≤ f.x p.pos.blackKing
 ·exact ⟨f,⟨o,h,r,x.2⟩,rfl⟩
 have:=b.big
 have:=b.scale
 refine ⟨b.zEE f,⟨b.zI3 f o,?_,?_⟩,?_⟩ <;>
  simp only [H,rim,zEE,zAv,away,zAe.zAu,zAe.Way.a,zAe.Way.b,zAa.flip,abs_eq_max_neg] at h ⊢ <;> lia
theorem zIp (o:b.zE6 f)
  (x: |f.x t.pos.blackKing-(2*b.c-b.H)|≤1000000000000000)
  (y: |f.y t.pos.blackKing-b.c|≤22*b.M):
  ∃ g,b.Edge g t∧b.rim g t=b.c-30*b.M:=by
 have:=b.big
 have:=b.scale
 have z: |(b.dock f).y t.pos.blackKing-b.H|≤1000000000000000:=by
  simp only [dock,zAv,back,zAe.zAu,zAe.Way.a,zAe.Way.b,zAa.flip,abs_eq_max_neg] at x ⊢;lia
 have u: |(b.dock f).x t.pos.blackKing+b.c|≤22*b.M:=by
  simp only [dock,zAv,back,zAe.zAu,zAe.Way.a,zAe.Way.b,zAa.flip,abs_eq_max_neg] at y ⊢;lia
 rw [abs_eq_max_neg] at z u
 by_cases r:-b.c≤(b.dock f).x t.pos.blackKing
 ·exact ⟨_,⟨b.zIb f o,by rw [abs_eq_max_neg];lia,by lia⟩,by unfold rim;unfold H at z;lia⟩
 generalize he:b.dock f=a at*
 have base:=b.zIb f o
 rw [he] at base
 refine ⟨_,⟨b.zI3 a base,?_,?_⟩,?_⟩ <;>
  simp only [rim,H,zEE,zAv,away,zAe.zAu,zAe.Way.a,zAe.Way.b,zAa.flip,abs_eq_max_neg] at z ⊢ <;> lia
theorem zKU (hn:2≤ N) (g:zBs) (w:matesWithin m s.pos)
  (near:f.Near p.pos.blackKing s.pos.blackKing 4095)
  (e:b.Edge f p) (lo:100*b.M≤ b.rim f p) (start:f.zBJ s):
  b.zE3 N (b.rim f p) m:=by
 have:=b.big
 have:=b.scale
 obtain ⟨o,h,x⟩:=e
 rw [abs_eq_max_neg] at h
 let T:=-f.x p.pos.blackKing-b.H
 let B:=b.H-f.y p.pos.blackKing
 have hh:9*b.H≤ b.M∧b.M≤10*b.H+9:=by unfold H;lia
 have len:45*b.M≤ T:=by unfold T;unfold rim at lo;lia
 have road:zE8 f p T:=by
  intro z a c k
  apply o <;> simp only [T,zAa.u,zAa.v,zAa.dx,zAa.dy,abs_eq_max_neg] at a c k <;> lia
 obtain ⟨t,j,k,wj,pay,stop⟩:=zJG f hn g w b.big len
  (by unfold B;rw [abs_eq_max_neg];lia: |B|≤1000000000000000) road near start
 have fee:=pay.1
 have make (u:zAa N) (d:b.zDO u) (y: |u.y t.pos.blackKing-b.H|≤1000000000000000)
   (r:u.y t.pos.blackKing-u.x t.pos.blackKing=
    f.y p.pos.blackKing-f.x p.pos.blackKing-loss f p t):
   b.zE3 N (b.rim f p) m:=by
  obtain ⟨v,hv,eq⟩:=b.choose u d (by rw [abs_eq_max_neg] at fee y;unfold rim at lo;lia) y
  refine ⟨t,v,j,k,wj,hv,b.zAq f pay len (by unfold rim T;lia) k.le ?_⟩
  rw [eq]
  unfold rim;lia
 rcases stop with hi|low
 ·apply make (back f)
  ·intro z a c d e
   apply zAa.Room.zBg (f:=f)
   apply o <;> simp only [back,zAe.zAu,zAe.Way.a,zAe.Way.b,zAa.flip] at a c d e ⊢ <;> lia
  all_goals simp only [back,zAe.zAu,zAe.Way.a,zAe.Way.b,zAa.flip,T,dx,loss,zAa.u,zAa.v,zAa.dx,zAa.dy,abs_eq_max_neg] at hi fee ⊢;lia
 apply make f o <;>
  simp only [B,dx,loss,zAa.u,zAa.v,zAa.dx,zAa.dy,abs_eq_max_neg] at low fee ⊢ <;> lia
theorem zJq (hn:2≤ N) (w:matesWithin m s.pos)
  (near:f.Near p.pos.blackKing s.pos.blackKing 4095)
  (start:f.zBJ s) (o:b.zE6 f)
  (x:1000000≤ f.x p.pos.blackKing∧f.x p.pos.blackKing≤ b.c)
  (y:1000000≤ f.y p.pos.blackKing∧f.y p.pos.blackKing≤ b.c)
  (r:v≤ b.c-30*b.M):b.zE3 N v m:=by
 have:=b.big
 have:=b.scale
 have hh:9*b.H≤ b.M∧b.M≤10*b.H+9:=by unfold H;lia
 have road:zGd f p (2*b.c-b.H) (b.c-2*b.M):=by
  intro z a c d e
  apply o <;> lia
 obtain ⟨t,i,k,wi,hi,lo⟩:=zJp f hn w near start (by rw [abs_eq_max_neg];lia) road
 rw [abs_eq_max_neg] at hi lo
 obtain ⟨u,q,e⟩:=b.zIp f (t:=t) o (by rw [abs_eq_max_neg];lia) (by rw [abs_eq_max_neg];lia)
 exact ⟨t,u,i,k,wi,q,by rw [e];intro;lia⟩
theorem zL0 (hn : 2 ≤ N) (g : zBs) (w : matesWithin m s.pos)
    (near : f.Near p.pos.blackKing s.pos.blackKing 4095)
    (e : b.Edge f p) (lo : 100*b.M ≤ b.rim f p) (start : zDt f s) :
    b.zE3 N (b.rim f p) m := by
  rcases start with a|a|a
  · exact b.zKU f hn g w near e lo a
  all_goals
    have := b.big
    have := b.scale
    obtain ⟨o,h,x⟩ := e
    simp only [abs_eq_max_neg,H] at h
    unfold rim at lo
    first | apply b.zJq (away f).flip hn w (near.zBg _) a
          | apply b.zJq (away (back f)).flip hn w (near.zBg _) a
    · intro z h i j k
      apply zAa.Room.zBg (f:=f)
      apply o <;> simp only [away,back,zAe.zAu,zAe.Way.a,zAe.Way.b,zAa.flip] at h i j k ⊢ <;> lia
    all_goals simp only [rim,away,back,zAe.zAu,zAe.Way.a,zAe.Way.b,zAa.flip]; lia
theorem zKV (e:b.Edge f p) (lo:100*b.M≤ b.rim f p):f.zAN p 5000:=by
 intro z n
 have:=b.big
 have:=b.scale
 obtain ⟨o,h,x⟩:=e
 apply o <;> simp only [zAa.Near,zAa.dx,zAa.dy,H,rim,abs_eq_max_neg] at h lo n <;> lia
end KBNK.Duel.zBC
namespace KBNK.Duel.zBC
open zAg (Node)
variable {N m i:ℕ} (b:zBC) (f:zAa N) {s t p:Node N} {v T:ℤ}
theorem zIr (o:b.zDq f):b.zDq (back f):=by
 intro z a c d h
 apply zAa.Room.zBg (f:=f)
 apply o <;> simp only [back,zAe.zAu,zAe.Way.a,zAe.Way.b,zAa.flip] at a c d h ⊢ <;> lia
theorem zKE (e:b.Core f p):f.zAN p 5000:=by
 intro z n
 have:=b.big
 have:=b.scale
 obtain ⟨o,h,x,y⟩:=e
 apply o <;> simp only [zAa.Near,zAa.dx,zAa.dy,zA6,abs_eq_max_neg] at h y n <;> lia
theorem zKD (g:zBs) (hn:2≤ N) (w:matesWithin m s.pos)
  (near:f.Near p.pos.blackKing s.pos.blackKing 4095)
  (e:b.Core f p) (start:f.zBJ s)
  (lo:f.y p.pos.blackKing≤ -55*b.M) (zAA:b.zA6 f p≤ b.c-20*b.M):
  b.Next N (b.zA6 f p) m:=by
 have:=b.big
 have:=b.scale
 obtain ⟨o,h,x,y⟩:=e
 rw [abs_eq_max_neg] at h
 unfold zA6 at y zAA
 let T:=-f.y p.pos.blackKing-3*b.M
 let B:=3*b.M-f.x p.pos.blackKing
 have len:45*b.M≤ T:=by unfold T;lia
 have road:zE8 f p T:=by
  intro z a c k
  apply o <;> simp only [T,zAa.u,zAa.v,zAa.dx,zAa.dy,abs_eq_max_neg] at a c k <;> lia
 obtain ⟨t,j,k,wj,pay,stop⟩:=zJG f hn g w b.big len
  (by unfold B;rw [abs_eq_max_neg];lia: |B|≤1000000000000000) road near start
 obtain ⟨fee,cost,_⟩:=show zE7 f b.M T p t m j from pay
 have make (u:zAa N) (d:b.zDq u) (z: |u.x t.pos.blackKing-3*b.M|≤1000000000000000)
   (r:u.x t.pos.blackKing-u.y t.pos.blackKing=
    f.x p.pos.blackKing-f.y p.pos.blackKing+loss f p t):
   b.Next N (b.zA6 f p) m:=by
  have q:b.Core u t:=by
   rw [abs_eq_max_neg] at fee
   refine ⟨d,z,?_,?_⟩ <;> simp only [zA6,abs_eq_max_neg] at z ⊢ <;> lia
  refine ⟨t,u,j,k,wj,.inl ⟨q,b.zAq f pay len (by unfold zA6 T;lia) k.le ?_⟩⟩
  unfold zA6;lia
 rcases stop with hi|low
 ·apply make (back f) (b.zIr f o)
  all_goals simp only [back,zAe.zAu,zAe.Way.a,zAe.Way.b,zAa.flip,T,dx,loss,zAa.u,zAa.v,zAa.dx,zAa.dy,abs_eq_max_neg] at hi fee ⊢;lia
 apply make f o <;> simp only [B,dx,loss,zAa.u,zAa.v,zAa.dx,zAa.dy,abs_eq_max_neg] at low fee ⊢ <;> lia
theorem zOc (hn:2≤ N) (w:matesWithin m s.pos)
  (near:f.Near p.pos.blackKing s.pos.blackKing 4095)
  (e:b.Core f p) (start:f.zBJ s)
  (lo:b.c-20*b.M≤ b.zA6 f p):
  b.Next N (b.zA6 f p) m:=by
 have:=b.big
 have:=b.scale
 obtain ⟨o,h,x,y⟩:=e
 rw [abs_eq_max_neg] at h
 unfold zA6 at lo y
 have hh:9*b.H≤ b.M∧b.M≤10*b.H+9:=by unfold H;lia
 let L:=b.c-b.H-f.x s.pos.blackKing
 simp only [zAa.Near,zAa.dx,zAa.dy,abs_eq_max_neg] at near
 have path:f.Wide s L:=by
  intro z a c k
  apply o <;> simp only [L,zAa.v,zAa.dx,zAa.dy,abs_eq_max_neg] at a c k <;> lia
 obtain ⟨t,j,k,wj,r⟩:=f.fly hn w (f.zC1 start).1 (by unfold L;lia:100≤ L) path
 have a:=r.low
 have z:=r.high
 have v:=r.tilt
 have base:b.zE6 (zAv f b.c b.c):=by
  intro z a c d e
  apply zAa.Room.zBg (f:=f)
  apply o <;> simp only [zAv] at a c d e <;> lia
 simp only [L,zAa.v,zAa.dx,zAa.dy,abs_eq_max_neg] at a z v
 obtain ⟨u,eu,ru⟩:=b.zIp _ (t:=t) base (by simp only [zAv,abs_eq_max_neg];lia)
  (by simp only [zAv,abs_eq_max_neg];lia)
 exact ⟨t,u,j,k,wj,.inr ⟨by unfold zA6;lia,eu,ru⟩⟩
end KBNK.Duel.zBC
namespace KBNK.Duel.zBC
open zAg (Node)
variable {N m i:ℕ} (b:zBC) (f:zAa N) {s t p:Node N} {v T:ℤ}
theorem aim (hn:2≤ N) (w:matesWithin m s.pos)
  (near:f.Near p.pos.blackKing s.pos.blackKing 4095)
  (start:f.zBJ s) (o:b.zDq f) {X Y:ℤ}
  (ys:Y=-3*b.M∨Y=3*b.M)
  (lo:55*b.M≤ X) (hi:X+3*b.M+100000≤ v∧v≤ b.c-20*b.M+1000000000∧100*b.M≤ v)
  (len: |Y-f.y p.pos.blackKing|+30000≤ X-f.x p.pos.blackKing)
  (room:zGd f p X Y):
  b.Next N v m:=by
 have:=b.big
 obtain ⟨t,j,k,wj,x,y⟩:=zJp f hn w near start len room
 rw [abs_eq_max_neg] at x y
 have make (u:zAa N) (base:b.zDq u)
   (h: |u.x t.pos.blackKing-3*b.M|≤5000)
   (z:u.y t.pos.blackKing=-f.x t.pos.blackKing):b.Next N v m:=by
  rw [abs_eq_max_neg] at h
  have low:b.zA6 u t≤ v:=by unfold zA6;lia
  refine ⟨t,u,j,k,wj,.inl ⟨⟨base,by rw [abs_eq_max_neg];lia,by lia,by lia⟩,?_⟩⟩
  intro;lia
 rcases ys with rfl|rfl
 ·apply make (back f) (b.zIr f o) <;>
   simp only [back,zAe.zAu,zAe.Way.a,zAe.Way.b,zAa.flip,abs_eq_max_neg];lia
 apply make (away (back f)).flip
 ·intro z a c d h
  apply zAa.Room.zBg (f:=f)
  apply o <;> simp only [away,back,zAe.zAu,zAe.Way.a,zAe.Way.b,zAa.flip] at a c d h ⊢ <;> lia
 all_goals simp only [away,back,zAe.zAu,zAe.Way.a,zAe.Way.b,zAa.flip,abs_eq_max_neg];lia
set_option maxHeartbeats 600000 in
theorem zLl (g : zBs) (hn : 2 ≤ N) (w : matesWithin m s.pos)
    (near : f.Near p.pos.blackKing s.pos.blackKing 4095)
    (e : b.Core f p)
    (start : zDt f s) : b.Next N (b.zA6 f p) m := by
  have := b.big
  have := b.scale
  obtain ⟨o,h,x,y⟩ := e
  rw [abs_eq_max_neg] at h
  unfold zA6 at y
  rcases start with r|r|r
  · by_cases low : f.y p.pos.blackKing ≤ -55*b.M
    · rcases le_total (b.zA6 f p) (b.c-20*b.M) with u|u
      · exact b.zKD f g hn w near ⟨o,by rw [abs_eq_max_neg]; lia,x,y⟩ r low u
      exact b.zOc f hn w near ⟨o,by rw [abs_eq_max_neg]; lia,x,y⟩ r u
    apply b.aim f hn w near r o (X:=60*b.M) (Y:=-3*b.M) (.inl rfl)
    · lia
    · unfold zA6; lia
    · rw [abs_eq_max_neg]; lia
    intro z a c d e
    apply o <;> lia
  · let Q := max (55*b.M) (-f.y p.pos.blackKing-b.M)
    apply b.aim (away f) hn w (near.zBg _) r _ (X:=Q) (Y:=3*b.M) (.inr rfl)
    all_goals first
      | intro z a c d e
        apply zAa.Room.zBg (f:=f)
        apply o <;> simp only [Q,away,zAe.zAu,zAe.Way.a,zAe.Way.b,zAa.flip] at a c d e ⊢ <;> lia
      | simp only [Q,zA6,away,zAe.zAu,zAe.Way.a,zAe.Way.b,zAa.flip,abs_eq_max_neg]; lia
  apply b.aim (away (back f)) hn w (near.zBg _) r _ (X:=60*b.M) (Y:=3*b.M) (.inr rfl)
  all_goals first
    | intro z a c d e
      apply zAa.Room.zBg (f:=f)
      apply o <;> simp only [away,back,zAe.zAu,zAe.Way.a,zAe.Way.b,zAa.flip] at a c d e ⊢ <;> lia
    | lia
    | simp only [zA6,away,back,zAe.zAu,zAe.Way.a,zAe.Way.b,zAa.flip,abs_eq_max_neg]; lia
end KBNK.Duel.zBC
namespace KBNK
def zEZ (M s Δ T:ℝ):Prop:=
 0< Δ→ Δ≤ M∧0.67*(s-110*M)*Δ≤ T
noncomputable def pot (M s:ℝ):=0.335*(max 0 (s-111*M))^2
theorem zG4 {M s:ℝ} (h:s≤111*M):pot M s=0:=by
 simp [pot,max_eq_left (sub_nonpos.mpr h)]
theorem zFN (M:ℝ) {a b:ℝ} (h:a≤ b):pot M a≤ pot M b:=by
 unfold pot
 exact mul_le_mul_of_nonneg_left
  (pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (sub_le_sub h le_rfl)) _) (by norm_num)
theorem zIU {M a b s T:ℝ} (hT:0≤ T) (hs:a≤ s)
  (h:zEZ M s (b-a) T):pot M b≤ pot M a+T:=by
 rcases le_or_gt b a with l|l
 ·exact (zFN M l).trans (le_add_of_nonneg_right hT)
 obtain ⟨hm,hp⟩:=h (sub_pos.mpr l)
 have h1:0≤ max 0 (a-111*M):=le_max_left _ _
 have h2:a-111*M≤ max 0 (a-111*M):=le_max_right _ _
 rcases le_or_gt b (111*M) with hb|hb
 ·rw [zG4 hb]
  unfold pot
  positivity
 unfold pot
 rw [max_eq_right (by linarith:0≤ b-111*M)]
 have hx:=mul_nonneg (by linarith:0≤ s-110*M-(b-111*M)) (sub_nonneg.mpr l.le)
 have hy:=mul_nonneg (by linarith:0≤ max 0 (a-111*M)- (a-111*M))
  (by linarith:0≤ b-111*M)
 nlinarith [sq_nonneg (b-111*M-max 0 (a-111*M))]
structure zCX {n:ℕ} (start:Position n) (M A:ℝ) where
 inner:Position n→ ℝ→ Prop
 outer:Position n→ ℝ→ Prop
 zBN:inner start (100*M)
 zAP:∀ {p s k},inner p s→ matesWithin k p→
  ∃ r u j,j< k∧matesWithin j r∧
   ((inner r u∧zEZ M s (u-s) (k-j:ℝ))∨
    (A-31*M≤ s∧A-31*M≤ u∧outer r u))
 outside:∀ {p s k},outer p s→100*M≤ s→ matesWithin k p→
  ∃ r u j,j< k∧matesWithin j r∧outer r u∧zEZ M s (s-u) (k-j:ℝ)
namespace zCX
variable {n:ℕ} {start:Position n} {M A:ℝ}
theorem edge (d:zCX start M A) (hM:0≤ M) {p s k}
  (e:d.outer p s) (w:matesWithin k p):pot M s≤ k:=by
 induction k using Nat.strong_induction_on generalizing p s with
 | h k ih=>
  rcases le_or_gt (100*M) s with a|a
  ·obtain ⟨r,u,j,lt,wr,er,b⟩:=d.outside e a w
   have jl:(j:ℝ)< k:=by exact_mod_cast lt
   rcases le_or_gt u s with us|us
   ·have hb:=zIU (sub_nonneg.mpr jl.le) us b
    linarith [ih j lt er wr]
   ·linarith [zFN M us.le,ih j lt er wr]
  ·rw [zG4 (by linarith)]
   positivity
theorem zA6 (d:zCX start M A) (hM:0≤ M) {p s k}
  (e:d.inner p s) (w:matesWithin k p):
  2*pot M (A-31*M)≤ pot M s+k:=by
 induction k using Nat.strong_induction_on generalizing p s with
 | h k ih=>
  obtain ⟨r,u,j,lt,wr,h⟩:=d.zAP e w
  have jl:(j:ℝ)< k:=by exact_mod_cast lt
  rcases h with ⟨er,b⟩ | ⟨a,c,er⟩
  ·have hb:=zIU (sub_nonneg.mpr jl.le) le_rfl b
   linarith [ih j lt er wr]
  ·linarith [zFN M a,zFN M c,d.edge hM er wr]
theorem bound (d:zCX start M A) (hM:0≤ M) (ha:142*M≤ A)
  {k} (w:matesWithin k start):0.67*(A-142*M)^2≤ k:=by
 have h:=d.zA6 hM d.zBN w
 rw [zG4 (by linarith:100*M≤111*M),pot,
  max_eq_right (by linarith:0≤ A-31*M-111*M)] at h
 linarith
end zCX
end KBNK
namespace KBNK.Duel.zBC
open zAg (Node)
variable {N m i:ℕ} (b:zBC) (f:zAa N) {s t p:Node N} {v T:ℤ}
def zHx (N:ℕ):=
 ∀ (u:zAa N) {k:ℕ} {r:Node N},2≤ N→ matesWithin k r.pos→ u.zAN r 5000→
  ∃ t:Node N,∃ j< k,matesWithin j t.pos∧u.Near r.pos.blackKing t.pos.blackKing 4095∧
   zDt u t
theorem zAs {u x:ℤ} {j:ℕ} (p:b.Pay v (u-x) m i) (k:m≤ j):
  zEZ b.M v ((u:ℝ)-x) ((j:ℝ)-i):=by
 intro z
 have q:0< u-x:=by exact_mod_cast z
 obtain ⟨a,r⟩:=p q
 have t:67*((v:ℝ)-110*b.M)*(u-x)≤100*((m:ℝ)-i):=by exact_mod_cast r
 have h:(m:ℝ)≤ j:=by exact_mod_cast k
 exact ⟨by exact_mod_cast a,by linarith⟩
theorem zJW (g:zBs) (hn:2≤ N) (boot:zHx N)
  (a:b.Core f p) (start:b.zA6 f p=100*b.M):
  Nonempty (zCX p.pos b.M (b.c+5)):=by
 refine ⟨⟨(fun r v=> ∃ (u:zAa N) (s:Node N),s.pos=r∧b.Core u s∧(b.zA6 u s:ℝ)=v),
  (fun r v=> ∃ (u:zAa N) (s:Node N),s.pos=r∧b.Edge u s∧(b.rim u s:ℝ)=v),
  ⟨f,p,rfl,a,by rw [start];push_cast;rfl⟩,?_,?_⟩⟩
 ·rintro _ _ k ⟨u,s,rfl,h,rfl⟩ w
  obtain ⟨t,j,l,wj,n,e⟩:=boot u hn w (b.zKE u h)
  obtain ⟨r,v,i,lt,wi,out⟩:=b.zLl u g hn wj n h e
  rcases out with ⟨z,d⟩|⟨z,d,q⟩
  ·exact ⟨r.pos,_,i,lt.trans l,wi,.inl ⟨⟨v,r,rfl,z,rfl⟩,b.zAs d l.le⟩⟩
  refine ⟨r.pos,_,i,lt.trans l,wi,.inr ⟨?_,?_,v,r,rfl,d,rfl⟩⟩
  all_goals
   have:=b.big
   exact_mod_cast (show b.c+5-31*b.M≤ _ by lia)
 rintro _ _ k ⟨u,s,rfl,h,rfl⟩ z w
 have lo:100*b.M≤ b.rim u s:=by exact_mod_cast z
 obtain ⟨t,j,l,wj,n,e⟩:=boot u hn w (b.zKV u h lo)
 obtain ⟨r,v,i,lt,wi,er,d⟩:=b.zL0 u hn g wj n h lo e
 refine ⟨r.pos,_,i,lt.trans l,wi,⟨v,r,rfl,er,rfl⟩,?_⟩
 exact b.zAs d l.le
end KBNK.Duel.zBC
namespace KBNK.Duel.zBC
open zAg (Node)
def axes (t:ℕ):zAa (side t) where
 x z:=(z.1.val:ℤ)- half t
 y z:=(z.2.val:ℤ)- half t
 metric a d:=by
  left
  simp only [distance,abs_eq_max_neg]
  omega
theorem zJY {t:ℕ} (b:zBC) (h:b.c=(half t:ℤ)-5):b.zDq (axes t):=by
 intro z a c d e i j step
 simp only [axes] at a c d e ⊢
 unfold zAb.Unit at step
 refine ⟨(⟨((z.1.val:ℤ)+i).toNat,?_⟩,⟨((z.2.val:ℤ)+j).toNat,?_⟩),?_,?_⟩ <;>
  simp only [side] <;> omega
theorem zGG (g:zBs) (t:ℕ) (ht:1000000≤ t) (boot:zHx (side t)):
  Nonempty (zCX (zDk t ht).start (KBNK.zAh t) (half t)):=by
 have big:10000000000000000000000000000000000000000≤(KBNK.zAh t:ℤ):=by
  have p:=Nat.pow_le_pow_left (by lia:1000000≤2*t) 9
  unfold KBNK.zAh
  lia
 have h:=zAR ht
 let b:zBC:=⟨KBNK.zAh t,(half t:ℤ)-5,big,by lia⟩
 let s:=zDk t ht
 let p:Node (side t):=⟨s.start,⟨⟨s.p-1,by have:=s.east;lia⟩,⟨s.h,by have:=s.north;lia⟩⟩,
   ⟨⟨s.p-10,by have:=s.east;lia⟩,⟨s.h+25,s.north⟩⟩,rfl,rfl,0,0,
   by unfold zAg.Fits;decide,s.zCa.1⟩
 have x:(axes t).x p.pos.blackKing=3*b.M:=by
  change ((half t+3*KBNK.zAh t:ℕ):ℤ)- half t=3*(KBNK.zAh t:ℤ)
  lia
 have y:(axes t).y p.pos.blackKing=-60*b.M:=by
  change ((half t-60*KBNK.zAh t:ℕ):ℤ)- half t=-60*(KBNK.zAh t:ℤ)
  lia
 have e:=b.big
 have u:=b.scale
 have zBN:b.Core (axes t) p:=by
  refine ⟨b.zJY rfl,?_,?_,?_⟩ <;> (try simp only [zA6,abs_eq_max_neg]) <;> lia
 have bound:=b.zJW (axes t) g (by unfold side;lia) boot zBN (by unfold zA6;lia)
 change Nonempty (zCX (zDk t ht).start ((KBNK.zAh t:ℤ):ℝ) (((half t:ℤ)-5:ℤ)+(5:ℝ))) at bound
 push_cast at bound
 simpa using bound
end KBNK.Duel.zBC
namespace KBNK
open Filter
def White:Prop:=
 ∀ᶠ t:ℕ in atTop,∀ ht:1000000≤ t,(zDk t ht).Won
theorem zOq {b:zA0.Zone.Book} (h:zA0.Zone.zBG b)
  (u:zA0.Zone.zEa b):White:=by
 filter_upwards with t ht
 exact zA0.zGG ht (fun _ _=>zA0.Zone.zLW h u)
def zHw:Prop:=
 ∀ᶠ t:ℕ in atTop,∀ ht:1000000≤ t,
  Nonempty (zCX (zDk t ht).start (zAh t) (half t))
theorem zFj:zHw:=by
 filter_upwards with t ht
 apply Duel.zBC.zGG Duel.zLe t ht
 intro f k s hn w room
 exact Duel.zH9 f hn w room
theorem zKB {a m:ℝ} (hm:1≤ m) (ha:1000000*m≤ a):
  1.001*((2*a)^2 / 6+3*(2*a))≤0.67*(a-142*m)^2:=by
 have h:1000000≤ a:=by linarith
 have k:0.999*a≤ a-142*m:=by linarith
 nlinarith [mul_nonneg (sub_nonneg.mpr h) (by linarith:0≤ a),
  pow_le_pow_left₀ (by linarith:0≤0.999*a) k 2]
theorem zMZ (hw:White) (hb:zHw):
  ¬ Tendsto (fun n:ℕ=>(longestMate n:ℝ) /
   ((n:ℝ) ^ 2 / 6+(if Even n then 3 else 2)*(n:ℝ)))
   atTop (nhds (1:ℝ)):=by
 intro htend
 obtain ⟨N,hN⟩:=eventually_atTop.1
  (htend.eventually (gt_mem_nhds (by norm_num:(1:ℝ)<1.001)))
 obtain ⟨t,ht,hT,w,b⟩:=
  ((eventually_ge_atTop 1000000).and ((eventually_ge_atTop N).and
   (Eventually.and hw hb))).exists
 obtain ⟨d⟩:=b ht
 have he:Even (side t):=even_two_mul _
 obtain ⟨hm,ha,ht'⟩:=zAR ht
 have hm':(1:ℝ)≤ zAh t:=by exact_mod_cast hm
 have ha':1000000*(zAh t:ℝ)≤ half t:=by exact_mod_cast ha
 have room:(zDk t ht).p+1< side t:=by
  change half t+3*zAh t+1<2*half t
  lia
 have h:=d.bound (by positivity) (by linarith)
  (zKC he (zCH.win room (w ht)))
 have hz:=hN (side t) (by unfold side;lia)
 simp only [if_pos he] at hz
 simp only [side,Nat.cast_mul,Nat.cast_ofNat] at hz
 have hp:(0:ℝ)< half t:=by linarith
 exact (not_lt_of_ge ((zKB hm' ha').trans h))
  ((div_lt_iff₀ (by positivity)).mp hz)
end KBNK
namespace KBNK.zA0.Zone
theorem zBw:White:=zOq zNd zNe
end KBNK.zA0.Zone
end OMA.S_oeis_a225556
open OMA.S_oeis_a225556.KBNK
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a225556.main) :=
  zMZ zA0.Zone.zBw zFj
