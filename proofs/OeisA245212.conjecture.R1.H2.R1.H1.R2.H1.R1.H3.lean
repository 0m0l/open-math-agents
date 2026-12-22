import OMAReductions.R_OeisA245212_conjecture_R1_H2_R1_H1_R2_H1_R1

/-!
Finite negative-correction arm of the two-block bound.
All pruning lemmas below are mathematical consequences of the hypotheses.
In particular the tested q is the lower quotient, with no primality test.
The columns partition by the prime base p and the dyadic index t; their
short intervals limit reduction depth. Only exact kernel computation is used.
-/
namespace RankTwo245212
def Stride (e f : ℕ) : Prop :=
  e%4=0 ∧ f%4=0 ∨ e%4=2 ∧ f%2=1 ∨ e%2=1 ∧ f%4=2
end RankTwo245212

namespace RankTwo245212
def weight (p e : ℕ) := ((e*(p-1)-1)*p^e+1)/((p-1)^2)
def blockK (C p e : ℕ) := C*((e+1)*p^e)
def blockD (V C p e : ℕ) := V*((e+1)*p^e+weight p e)-C*weight p e
def blockW (V C p e : ℕ) := (C-V*p+(V*p-C))*weight p e
def lead (K D H : ℕ) (lo : Bool) (f : ℕ) :=
  if lo then (f*f*K+H)/(f*(f*D-H))+1 else (f*K-1)/(f*D+H)
def eliminate (K D H : ℕ) (lo : Bool) (p f : ℕ) : Bool :=
  let q := lead K D H lo f
  q <= p || q % 2 == 0 || (if lo then K+H else K-H) % q != 0 ||
  let Y := weight q f
  let T := (f+1)*q^f-(q-1)*Y
  if lo then q*D*Y != K*Y+H*T else q*D*Y+H*T != K*Y

def smallGap (t V p q e f : ℕ) : Prop :=
  let B := 3*p*q*(p*(e+1)+q*(f+1))
  let U := t*(max e f+1)^2*p^2*q^2
  V < 24*(t*(max e f+1)^2)*B^3 ∧ (6*U≤V → p^e<2*B ∨ q^f<2*B) ∧
    (12*U*B≤V → p^e<(2*B)^2 ∧ q^f<(2*B)^2)

structure Point (t V C p q e f : ℕ) : Prop where
  ht : 2≤t
  hv : V+1=2^t
  hc : C=t*(V+1)
  hp : 3≤p
  hpp : p.Prime
  hpq : p<q
  he : 2≤e
  hf : 2≤f
  hp3 : p<3*t
  hpc : V*p<2*C
  hc2 : 2*C<(3*p+1)*V
  ht5 : t<512
  htu : t<p → t<224
  hlo : max e f<80*t
  hhi : 16≤t → max e f<16*t
  hq : q<64*C^6*(e+1)^3
  hq3 : 48≤t → q<16384*t^5
  hq4 : t<p → q*(V*p-C)<C*(p-1)
  hbp : p^e<(V*(3*p*q*(p*(e+1)+q*(f+1))))^2
  hbq : q^f<(V*(3*p*q*(p*(e+1)+q*(f+1))))^2
  hs : max e f+1<p → smallGap t V p q e f
  heh : p≤t → e*(C-V*p)<(p+1)*V
  hd : 0<blockD V C p e
  hlf : p≤t → blockW V C p e<f*blockD V C p e
  hqL : p≤t → ∀ r : ℕ, r≤f →
    q*(r*blockD V C p e-blockW V C p e)≤(r+1)*blockK C p e
  row : eliminate (blockK C p e) (blockD V C p e) (blockW V C p e)
    (decide (p≤t)) p f = false

structure Valid (t V C p q e f : ℕ) : Prop extends Point t V C p q e f where
  sf : Stride e f
  arm : t<p

end RankTwo245212

namespace RankTwo245212

def trim (p M l r : ℕ) : ℕ → ℕ
  | 0 => r
  | i+1 =>
    let h := (l+r)/2
    if M <= p^h then trim p M l h i else trim p M (h+1) r i

def tighten (p M G : ℕ) := trim p M 0 G 6

def budget (p Q G : ℕ) := 3*p*Q*((p+Q)*G)

def sharpen (p V Q G : ℕ) :=
  tighten p ((V*budget p Q G)^2) G

def trialBound (p V Q g : ℕ) (w : ℕ) :=
  if (V*budget p Q g)^2 <= p^w then w
  else sharpen p V Q (sharpen p V Q g)

def centeredBound (t V p Q G : ℕ) :=
  let B := budget p Q G
  let U := t*G^2*p^2*Q^2
  if G < p && 12*U*B <= V then tighten p ((2*B)^2) G else G

def excluded (t V p Q G : ℕ) : Bool :=
  G < p && 24*(t*G^2)*(budget p Q G)^3 <= V

def lastExp (t V p Q G e : ℕ) :=
  let B := budget p Q G
  let U := t*G^2*p^2*Q^2
  if G < p && 6*U <= V && 2*B <= p^e then tighten p (2*B) G else
  if G < p && 12*U*B <= V then tighten p ((2*B)^2) G else G

def smallEnd (t V p Q G : ℕ) :=
  if G < p && 6*(t*G^2*p^2*Q^2) <= V then tighten p (2*budget p Q G) G else G

def scanF (K D H : ℕ) (lo : Bool) (p s d : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => eliminate K D H lo p (s+d*i) && scanF K D H lo p s d i

def strides (K D H : ℕ) (lo : Bool) (p e s F : ℕ) : Bool :=
  if e % 2 == 1 then
    let a := (s+1)/4
    scanF K D H lo p (2+4*a) 4 ((F+1)/4-a)
  else if e % 4 == 2 then
    let a := s/2
    scanF K D H lo p (1+2*a) 2 (F/2-a)
  else
    let a := (s+3)/4
    scanF K D H lo p (4*a) 4 ((F+3)/4-a)

def earlyStart (t V C p G E : ℕ) :=
  if t < 112 || t < p then 2 else
  let z := min E ((2*(p-1)*V-1)/(3*(C-V*p)))
  let d := 2*V*(p-1)-3*z*(C-V*p)
  if d > 0 && excluded t V p (3*C*(z+1)*(p-1)/d) G then z+1 else 2

def scanRow (t V C p Q G e : ℕ) : Bool :=
  let D := blockD V C p e
  let K := blockK C p e
  let H := blockW V C p e
  if t < p then
    let l := smallEnd t V p Q G
    strides K D H false p e 2 (if e<l then G else l)
  else
    if D == 0 then true else
    let s := max 2 (H/D+1)
    if s >= G then true else
    let R := min Q ((s+1)*K/(s*D-H))
    if R <= p || excluded t V p R G then true else
    let L := sharpen p V R G
    if L <= s || L <= e || excluded t V p R L then true else
    strides K D H true p e s (lastExp t V p R L e)

def scanE (t V C p Q G z : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => scanRow t V C p Q G (z+i) && scanE t V C p Q G z i

def scanPair (p t : ℕ) : Bool :=
  if t<p then
    let V := 2^t-1
    let C := t*2^t
    if V*p>=2*C || 2*C>=(3*p+1)*V || (t<p && 224<=t) then true else
    let g := if 16<=t then 16*t else 80*t
    let Q := if t<p then C*(p-1)/(V*p-C)
      else if 48<=t then 16384*t^5 else 64*C^6*g^3
    let G₀ := trialBound p V Q g (if 112<=t then t/3+37 else 0)
    let G := centeredBound t V p Q G₀
    if excluded t V p Q G₀ || excluded t V p Q G then true else
    let E := if p<=t then min G ((p+1)*V/(C-V*p)+1) else G
    let z := earlyStart t V C p G E
    scanE t V C p Q G z (E-z)
  else true

def scanT (p s : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => scanPair p (s+i) && scanT p s i

theorem scan_fails {p t : ℕ} (h : scanPair p t=false) {a u : ℕ}
    (ha : a≤t) (hb : t<a+u) : scanT p a u=false := by
  induction u with
  | zero => omega
  | succ i ih =>
    rw [scanT]
    by_cases h0 : t=a+i
    · rw [←h0,h,Bool.false_and]
    · rw [ih (by omega),Bool.and_false]

def Verified (p a b : ℕ) : Prop :=
  ∀ t : ℕ, a≤t → t<b → scanPair p t=false → False

theorem confirm (p a b : ℕ) (h : scanT p a (b-a)=true) : Verified p a b := by
  intro t ha hb ht
  exact Bool.false_ne_true ((scan_fails ht ha (by omega : t<a+(b-a))).symm.trans h)

theorem combine {p a b c : ℕ} (hl : Verified p a b) (hr : Verified p b c) :
    Verified p a c := by
  intro t ha hb ht
  rcases lt_or_ge t b with h|h
  · exact hl t ha h ht
  · exact hr t h hb ht

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c3_1 : Verified 3 1 5 :=
  (confirm 3 1 5 (by decide +kernel))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c5_2 : Verified 5 2 8 :=
  (combine (confirm 5 2 5 (by decide +kernel)) (confirm 5 5 8 (by decide +kernel)))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c7_3 : Verified 7 3 11 :=
  (combine (confirm 7 3 7 (by decide +kernel)) (combine (confirm 7 7 9 (by decide +kernel)) (confirm 7 9 11 (by decide +kernel))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c11_5 : Verified 11 5 17 :=
  (combine (confirm 11 5 11 (by decide +kernel)) (combine (confirm 11 11 12 (by decide +kernel)) (confirm 11 12 17 (by decide +kernel))))
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem c13_6 : Verified 13 6 20 :=
  (combine (combine (confirm 13 6 12 (by decide +kernel)) (confirm 13 12 13 (by decide +kernel))) (combine (confirm 13 13 14 (by decide +kernel)) (confirm 13 14 20 (by decide +kernel))))
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem c17_8 : Verified 17 8 26 :=
  (combine (combine (confirm 17 8 14 (by decide +kernel)) (confirm 17 14 17 (by decide +kernel))) (combine (confirm 17 17 18 (by decide +kernel)) (confirm 17 18 26 (by decide +kernel))))
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
theorem c19_9 : Verified 19 9 29 :=
  (combine (combine (confirm 19 9 15 (by decide +kernel)) (confirm 19 15 18 (by decide +kernel))) (combine (confirm 19 18 19 (by decide +kernel)) (combine (confirm 19 19 20 (by decide +kernel)) (confirm 19 20 29 (by decide +kernel)))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c23_11 : Verified 23 11 35 :=
  (combine (combine (confirm 23 11 17 (by decide +kernel)) (combine (confirm 23 17 20 (by decide +kernel)) (confirm 23 20 23 (by decide +kernel)))) (combine (confirm 23 23 24 (by decide +kernel)) (combine (confirm 23 24 29 (by decide +kernel)) (confirm 23 29 35 (by decide +kernel)))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c29_14 : Verified 29 14 30 :=
  (combine (combine (confirm 29 14 20 (by decide +kernel)) (combine (confirm 29 20 23 (by decide +kernel)) (confirm 29 23 26 (by decide +kernel)))) (combine (confirm 29 26 28 (by decide +kernel)) (combine (confirm 29 28 29 (by decide +kernel)) (confirm 29 29 30 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c29_30 : Verified 29 30 44 :=
  (combine (confirm 29 30 32 (by decide +kernel)) (confirm 29 32 44 (by decide +kernel)))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c31_15 : Verified 31 15 32 :=
  (combine (combine (confirm 31 15 21 (by decide +kernel)) (combine (confirm 31 21 24 (by decide +kernel)) (confirm 31 24 27 (by decide +kernel)))) (combine (confirm 31 27 29 (by decide +kernel)) (combine (confirm 31 29 31 (by decide +kernel)) (confirm 31 31 32 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c31_32 : Verified 31 32 47 :=
  (combine (confirm 31 32 34 (by decide +kernel)) (combine (confirm 31 34 46 (by decide +kernel)) (confirm 31 46 47 (by decide +kernel))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c37_18 : Verified 37 18 36 :=
  (combine (combine (confirm 37 18 24 (by decide +kernel)) (combine (confirm 37 24 27 (by decide +kernel)) (confirm 37 27 30 (by decide +kernel)))) (combine (confirm 37 30 32 (by decide +kernel)) (combine (confirm 37 32 34 (by decide +kernel)) (confirm 37 34 36 (by decide +kernel)))))
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
theorem c37_36 : Verified 37 36 56 :=
  (combine (combine (confirm 37 36 37 (by decide +kernel)) (confirm 37 37 38 (by decide +kernel))) (combine (confirm 37 38 39 (by decide +kernel)) (combine (confirm 37 39 43 (by decide +kernel)) (confirm 37 43 56 (by decide +kernel)))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c41_20 : Verified 41 20 38 :=
  (combine (combine (confirm 41 20 26 (by decide +kernel)) (combine (confirm 41 26 29 (by decide +kernel)) (confirm 41 29 32 (by decide +kernel)))) (combine (confirm 41 32 34 (by decide +kernel)) (combine (confirm 41 34 36 (by decide +kernel)) (confirm 41 36 38 (by decide +kernel)))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c41_38 : Verified 41 38 58 :=
  (combine (combine (confirm 41 38 40 (by decide +kernel)) (combine (confirm 41 40 41 (by decide +kernel)) (confirm 41 41 42 (by decide +kernel)))) (combine (confirm 41 42 43 (by decide +kernel)) (combine (confirm 41 43 46 (by decide +kernel)) (confirm 41 46 58 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c41_58 : Verified 41 58 62 :=
  (confirm 41 58 62 (by decide +kernel))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c43_21 : Verified 43 21 39 :=
  (combine (combine (confirm 43 21 27 (by decide +kernel)) (combine (confirm 43 27 30 (by decide +kernel)) (confirm 43 30 33 (by decide +kernel)))) (combine (confirm 43 33 35 (by decide +kernel)) (combine (confirm 43 35 37 (by decide +kernel)) (confirm 43 37 39 (by decide +kernel)))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c43_39 : Verified 43 39 48 :=
  (combine (combine (confirm 43 39 41 (by decide +kernel)) (combine (confirm 43 41 42 (by decide +kernel)) (confirm 43 42 43 (by decide +kernel)))) (combine (confirm 43 43 44 (by decide +kernel)) (combine (confirm 43 44 45 (by decide +kernel)) (confirm 43 45 48 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c43_48 : Verified 43 48 65 :=
  (combine (confirm 43 48 59 (by decide +kernel)) (confirm 43 59 65 (by decide +kernel)))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c47_23 : Verified 47 23 40 :=
  (combine (combine (confirm 47 23 29 (by decide +kernel)) (combine (confirm 47 29 32 (by decide +kernel)) (confirm 47 32 34 (by decide +kernel)))) (combine (confirm 47 34 36 (by decide +kernel)) (combine (confirm 47 36 38 (by decide +kernel)) (confirm 47 38 40 (by decide +kernel)))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c47_40 : Verified 47 40 48 :=
  (combine (combine (confirm 47 40 42 (by decide +kernel)) (combine (confirm 47 42 44 (by decide +kernel)) (confirm 47 44 45 (by decide +kernel)))) (combine (confirm 47 45 46 (by decide +kernel)) (combine (confirm 47 46 47 (by decide +kernel)) (confirm 47 47 48 (by decide +kernel)))))
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem c47_48 : Verified 47 48 71 :=
  (combine (combine (confirm 47 48 49 (by decide +kernel)) (confirm 47 49 51 (by decide +kernel))) (combine (confirm 47 51 57 (by decide +kernel)) (confirm 47 57 71 (by decide +kernel))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c53_26 : Verified 53 26 43 :=
  (combine (combine (confirm 53 26 32 (by decide +kernel)) (combine (confirm 53 32 35 (by decide +kernel)) (confirm 53 35 37 (by decide +kernel)))) (combine (confirm 53 37 39 (by decide +kernel)) (combine (confirm 53 39 41 (by decide +kernel)) (confirm 53 41 43 (by decide +kernel)))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c53_43 : Verified 53 43 64 :=
  (combine (combine (confirm 53 43 46 (by decide +kernel)) (combine (confirm 53 46 50 (by decide +kernel)) (confirm 53 50 53 (by decide +kernel)))) (combine (confirm 53 53 55 (by decide +kernel)) (combine (confirm 53 55 58 (by decide +kernel)) (confirm 53 58 64 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c53_64 : Verified 53 64 80 :=
  (confirm 53 64 80 (by decide +kernel))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c59_29 : Verified 59 29 50 :=
  (combine (combine (confirm 59 29 35 (by decide +kernel)) (combine (confirm 59 35 38 (by decide +kernel)) (confirm 59 38 40 (by decide +kernel)))) (combine (confirm 59 40 42 (by decide +kernel)) (combine (confirm 59 42 45 (by decide +kernel)) (confirm 59 45 50 (by decide +kernel)))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c59_50 : Verified 59 50 84 :=
  (combine (combine (confirm 59 50 54 (by decide +kernel)) (combine (confirm 59 54 58 (by decide +kernel)) (confirm 59 58 61 (by decide +kernel)))) (combine (confirm 59 61 64 (by decide +kernel)) (combine (confirm 59 64 70 (by decide +kernel)) (confirm 59 70 84 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c59_84 : Verified 59 84 89 :=
  (confirm 59 84 89 (by decide +kernel))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c61_30 : Verified 61 30 53 :=
  (combine (combine (confirm 61 30 36 (by decide +kernel)) (combine (confirm 61 36 39 (by decide +kernel)) (confirm 61 39 41 (by decide +kernel)))) (combine (confirm 61 41 43 (by decide +kernel)) (combine (confirm 61 43 48 (by decide +kernel)) (confirm 61 48 53 (by decide +kernel)))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c61_53 : Verified 61 53 85 :=
  (combine (combine (confirm 61 53 57 (by decide +kernel)) (combine (confirm 61 57 60 (by decide +kernel)) (confirm 61 60 63 (by decide +kernel)))) (combine (confirm 61 63 66 (by decide +kernel)) (combine (confirm 61 66 72 (by decide +kernel)) (confirm 61 72 85 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c61_85 : Verified 61 85 92 :=
  (confirm 61 85 92 (by decide +kernel))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c67_33 : Verified 67 33 58 :=
  (combine (combine (confirm 67 33 39 (by decide +kernel)) (combine (confirm 67 39 41 (by decide +kernel)) (confirm 67 41 44 (by decide +kernel)))) (combine (confirm 67 44 49 (by decide +kernel)) (combine (confirm 67 49 54 (by decide +kernel)) (confirm 67 54 58 (by decide +kernel)))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c67_58 : Verified 67 58 84 :=
  (combine (combine (confirm 67 58 62 (by decide +kernel)) (combine (confirm 67 62 65 (by decide +kernel)) (confirm 67 65 68 (by decide +kernel)))) (combine (confirm 67 68 71 (by decide +kernel)) (combine (confirm 67 71 76 (by decide +kernel)) (confirm 67 76 84 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c67_84 : Verified 67 84 101 :=
  (confirm 67 84 101 (by decide +kernel))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c71_35 : Verified 71 35 60 :=
  (combine (combine (confirm 71 35 40 (by decide +kernel)) (combine (confirm 71 40 42 (by decide +kernel)) (confirm 71 42 46 (by decide +kernel)))) (combine (confirm 71 46 51 (by decide +kernel)) (combine (confirm 71 51 56 (by decide +kernel)) (confirm 71 56 60 (by decide +kernel)))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c71_60 : Verified 71 60 82 :=
  (combine (combine (confirm 71 60 64 (by decide +kernel)) (combine (confirm 71 64 68 (by decide +kernel)) (confirm 71 68 71 (by decide +kernel)))) (combine (confirm 71 71 73 (by decide +kernel)) (combine (confirm 71 73 77 (by decide +kernel)) (confirm 71 77 82 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c71_82 : Verified 71 82 107 :=
  (combine (confirm 71 82 92 (by decide +kernel)) (confirm 71 92 107 (by decide +kernel)))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c73_36 : Verified 73 36 63 :=
  (combine (combine (confirm 73 36 41 (by decide +kernel)) (combine (confirm 73 41 45 (by decide +kernel)) (confirm 73 45 50 (by decide +kernel)))) (combine (confirm 73 50 55 (by decide +kernel)) (combine (confirm 73 55 59 (by decide +kernel)) (confirm 73 59 63 (by decide +kernel)))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c73_63 : Verified 73 63 84 :=
  (combine (combine (confirm 73 63 67 (by decide +kernel)) (combine (confirm 73 67 70 (by decide +kernel)) (confirm 73 70 73 (by decide +kernel)))) (combine (confirm 73 73 75 (by decide +kernel)) (combine (confirm 73 75 79 (by decide +kernel)) (confirm 73 79 84 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c73_84 : Verified 73 84 110 :=
  (combine (confirm 73 84 95 (by decide +kernel)) (confirm 73 95 110 (by decide +kernel)))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c79_39 : Verified 79 39 69 :=
  (combine (combine (confirm 79 39 47 (by decide +kernel)) (combine (confirm 79 47 52 (by decide +kernel)) (confirm 79 52 57 (by decide +kernel)))) (combine (confirm 79 57 61 (by decide +kernel)) (combine (confirm 79 61 65 (by decide +kernel)) (confirm 79 65 69 (by decide +kernel)))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c79_69 : Verified 79 69 92 :=
  (combine (combine (confirm 79 69 73 (by decide +kernel)) (combine (confirm 79 73 76 (by decide +kernel)) (confirm 79 76 79 (by decide +kernel)))) (combine (confirm 79 79 81 (by decide +kernel)) (combine (confirm 79 81 85 (by decide +kernel)) (confirm 79 85 92 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c79_92 : Verified 79 92 119 :=
  (combine (confirm 79 92 105 (by decide +kernel)) (confirm 79 105 119 (by decide +kernel)))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c83_41 : Verified 83 41 72 :=
  (combine (combine (confirm 83 41 50 (by decide +kernel)) (combine (confirm 83 50 55 (by decide +kernel)) (confirm 83 55 60 (by decide +kernel)))) (combine (confirm 83 60 64 (by decide +kernel)) (combine (confirm 83 64 68 (by decide +kernel)) (confirm 83 68 72 (by decide +kernel)))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c83_72 : Verified 83 72 98 :=
  (combine (combine (confirm 83 72 76 (by decide +kernel)) (combine (confirm 83 76 79 (by decide +kernel)) (confirm 83 79 83 (by decide +kernel)))) (combine (confirm 83 83 85 (by decide +kernel)) (combine (confirm 83 85 90 (by decide +kernel)) (confirm 83 90 98 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c83_98 : Verified 83 98 125 :=
  (combine (confirm 83 98 116 (by decide +kernel)) (confirm 83 116 125 (by decide +kernel)))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c89_44 : Verified 89 44 75 :=
  (combine (combine (confirm 89 44 53 (by decide +kernel)) (combine (confirm 89 53 58 (by decide +kernel)) (confirm 89 58 63 (by decide +kernel)))) (combine (confirm 89 63 67 (by decide +kernel)) (combine (confirm 89 67 71 (by decide +kernel)) (confirm 89 71 75 (by decide +kernel)))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c89_75 : Verified 89 75 102 :=
  (combine (combine (confirm 89 75 79 (by decide +kernel)) (combine (confirm 89 79 83 (by decide +kernel)) (confirm 89 83 87 (by decide +kernel)))) (combine (confirm 89 87 90 (by decide +kernel)) (combine (confirm 89 90 94 (by decide +kernel)) (confirm 89 94 102 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c89_102 : Verified 89 102 134 :=
  (combine (confirm 89 102 117 (by decide +kernel)) (confirm 89 117 134 (by decide +kernel)))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c97_48 : Verified 97 48 77 :=
  (combine (combine (confirm 97 48 56 (by decide +kernel)) (combine (confirm 97 56 61 (by decide +kernel)) (confirm 97 61 65 (by decide +kernel)))) (combine (confirm 97 65 69 (by decide +kernel)) (combine (confirm 97 69 73 (by decide +kernel)) (confirm 97 73 77 (by decide +kernel)))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c97_77 : Verified 97 77 99 :=
  (combine (combine (confirm 97 77 81 (by decide +kernel)) (combine (confirm 97 81 85 (by decide +kernel)) (confirm 97 85 89 (by decide +kernel)))) (combine (confirm 97 89 93 (by decide +kernel)) (combine (confirm 97 93 96 (by decide +kernel)) (confirm 97 96 99 (by decide +kernel)))))
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem c97_99 : Verified 97 99 146 :=
  (combine (combine (confirm 97 99 104 (by decide +kernel)) (confirm 97 104 115 (by decide +kernel))) (combine (confirm 97 115 141 (by decide +kernel)) (confirm 97 141 146 (by decide +kernel))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c101_50 : Verified 101 50 79 :=
  (combine (combine (confirm 101 50 58 (by decide +kernel)) (combine (confirm 101 58 63 (by decide +kernel)) (confirm 101 63 67 (by decide +kernel)))) (combine (confirm 101 67 71 (by decide +kernel)) (combine (confirm 101 71 75 (by decide +kernel)) (confirm 101 75 79 (by decide +kernel)))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c101_79 : Verified 101 79 102 :=
  (combine (combine (confirm 101 79 84 (by decide +kernel)) (combine (confirm 101 84 88 (by decide +kernel)) (confirm 101 88 92 (by decide +kernel)))) (combine (confirm 101 92 96 (by decide +kernel)) (combine (confirm 101 96 99 (by decide +kernel)) (confirm 101 99 102 (by decide +kernel)))))
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem c101_102 : Verified 101 102 152 :=
  (combine (combine (confirm 101 102 105 (by decide +kernel)) (confirm 101 105 114 (by decide +kernel))) (combine (confirm 101 114 131 (by decide +kernel)) (confirm 101 131 152 (by decide +kernel))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c103_51 : Verified 103 51 80 :=
  (combine (combine (confirm 103 51 59 (by decide +kernel)) (combine (confirm 103 59 64 (by decide +kernel)) (confirm 103 64 68 (by decide +kernel)))) (combine (confirm 103 68 72 (by decide +kernel)) (combine (confirm 103 72 76 (by decide +kernel)) (confirm 103 76 80 (by decide +kernel)))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c103_80 : Verified 103 80 103 :=
  (combine (combine (confirm 103 80 85 (by decide +kernel)) (combine (confirm 103 85 89 (by decide +kernel)) (confirm 103 89 93 (by decide +kernel)))) (combine (confirm 103 93 97 (by decide +kernel)) (combine (confirm 103 97 100 (by decide +kernel)) (confirm 103 100 103 (by decide +kernel)))))
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
theorem c103_103 : Verified 103 103 155 :=
  (combine (combine (confirm 103 103 105 (by decide +kernel)) (confirm 103 105 110 (by decide +kernel))) (combine (confirm 103 110 121 (by decide +kernel)) (combine (confirm 103 121 147 (by decide +kernel)) (confirm 103 147 155 (by decide +kernel)))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c107_53 : Verified 107 53 83 :=
  (combine (combine (confirm 107 53 61 (by decide +kernel)) (combine (confirm 107 61 66 (by decide +kernel)) (confirm 107 66 70 (by decide +kernel)))) (combine (confirm 107 70 74 (by decide +kernel)) (combine (confirm 107 74 78 (by decide +kernel)) (confirm 107 78 83 (by decide +kernel)))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c107_83 : Verified 107 83 105 :=
  (combine (combine (confirm 107 83 87 (by decide +kernel)) (combine (confirm 107 87 91 (by decide +kernel)) (confirm 107 91 95 (by decide +kernel)))) (combine (confirm 107 95 99 (by decide +kernel)) (combine (confirm 107 99 102 (by decide +kernel)) (confirm 107 102 105 (by decide +kernel)))))
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
theorem c107_105 : Verified 107 105 161 :=
  (combine (combine (confirm 107 105 108 (by decide +kernel)) (confirm 107 108 111 (by decide +kernel))) (combine (confirm 107 111 120 (by decide +kernel)) (combine (confirm 107 120 138 (by decide +kernel)) (confirm 107 138 161 (by decide +kernel)))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c109_54 : Verified 109 54 84 :=
  (combine (combine (confirm 109 54 62 (by decide +kernel)) (combine (confirm 109 62 67 (by decide +kernel)) (confirm 109 67 71 (by decide +kernel)))) (combine (confirm 109 71 75 (by decide +kernel)) (combine (confirm 109 75 79 (by decide +kernel)) (confirm 109 79 84 (by decide +kernel)))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c109_84 : Verified 109 84 106 :=
  (combine (combine (confirm 109 84 88 (by decide +kernel)) (combine (confirm 109 88 92 (by decide +kernel)) (confirm 109 92 96 (by decide +kernel)))) (combine (confirm 109 96 100 (by decide +kernel)) (combine (confirm 109 100 103 (by decide +kernel)) (confirm 109 103 106 (by decide +kernel)))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c109_106 : Verified 109 106 164 :=
  (combine (combine (confirm 109 106 109 (by decide +kernel)) (combine (confirm 109 109 111 (by decide +kernel)) (confirm 109 111 115 (by decide +kernel)))) (combine (confirm 109 115 126 (by decide +kernel)) (combine (confirm 109 126 155 (by decide +kernel)) (confirm 109 155 164 (by decide +kernel)))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c113_56 : Verified 113 56 87 :=
  (combine (combine (confirm 113 56 64 (by decide +kernel)) (combine (confirm 113 64 69 (by decide +kernel)) (confirm 113 69 73 (by decide +kernel)))) (combine (confirm 113 73 77 (by decide +kernel)) (combine (confirm 113 77 82 (by decide +kernel)) (confirm 113 82 87 (by decide +kernel)))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c113_87 : Verified 113 87 109 :=
  (combine (combine (confirm 113 87 91 (by decide +kernel)) (combine (confirm 113 91 95 (by decide +kernel)) (confirm 113 95 99 (by decide +kernel)))) (combine (confirm 113 99 103 (by decide +kernel)) (combine (confirm 113 103 106 (by decide +kernel)) (confirm 113 106 109 (by decide +kernel)))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c113_109 : Verified 113 109 170 :=
  (combine (combine (confirm 113 109 112 (by decide +kernel)) (combine (confirm 113 112 114 (by decide +kernel)) (confirm 113 114 117 (by decide +kernel)))) (combine (confirm 113 117 125 (by decide +kernel)) (combine (confirm 113 125 144 (by decide +kernel)) (confirm 113 144 170 (by decide +kernel)))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c127_63 : Verified 127 63 95 :=
  (combine (combine (confirm 127 63 71 (by decide +kernel)) (combine (confirm 127 71 76 (by decide +kernel)) (confirm 127 76 81 (by decide +kernel)))) (combine (confirm 127 81 86 (by decide +kernel)) (combine (confirm 127 86 91 (by decide +kernel)) (confirm 127 91 95 (by decide +kernel)))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c127_95 : Verified 127 95 118 :=
  (combine (combine (confirm 127 95 99 (by decide +kernel)) (combine (confirm 127 99 103 (by decide +kernel)) (confirm 127 103 107 (by decide +kernel)))) (combine (confirm 127 107 111 (by decide +kernel)) (combine (confirm 127 111 115 (by decide +kernel)) (confirm 127 115 118 (by decide +kernel)))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c127_118 : Verified 127 118 147 :=
  (combine (combine (confirm 127 118 121 (by decide +kernel)) (combine (confirm 127 121 124 (by decide +kernel)) (confirm 127 124 127 (by decide +kernel)))) (combine (confirm 127 127 129 (by decide +kernel)) (combine (confirm 127 129 133 (by decide +kernel)) (confirm 127 133 147 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c127_147 : Verified 127 147 191 :=
  (combine (confirm 127 147 183 (by decide +kernel)) (confirm 127 183 191 (by decide +kernel)))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c131_65 : Verified 131 65 96 :=
  (combine (combine (confirm 131 65 73 (by decide +kernel)) (combine (confirm 131 73 78 (by decide +kernel)) (confirm 131 78 83 (by decide +kernel)))) (combine (confirm 131 83 88 (by decide +kernel)) (combine (confirm 131 88 92 (by decide +kernel)) (confirm 131 92 96 (by decide +kernel)))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c131_96 : Verified 131 96 120 :=
  (combine (combine (confirm 131 96 100 (by decide +kernel)) (combine (confirm 131 100 104 (by decide +kernel)) (confirm 131 104 108 (by decide +kernel)))) (combine (confirm 131 108 112 (by decide +kernel)) (combine (confirm 131 112 116 (by decide +kernel)) (confirm 131 116 120 (by decide +kernel)))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c131_120 : Verified 131 120 145 :=
  (combine (combine (confirm 131 120 123 (by decide +kernel)) (combine (confirm 131 123 126 (by decide +kernel)) (confirm 131 126 129 (by decide +kernel)))) (combine (confirm 131 129 132 (by decide +kernel)) (combine (confirm 131 132 135 (by decide +kernel)) (confirm 131 135 145 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c131_145 : Verified 131 145 197 :=
  (combine (confirm 131 145 171 (by decide +kernel)) (confirm 131 171 197 (by decide +kernel)))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c137_68 : Verified 137 68 99 :=
  (combine (combine (confirm 137 68 76 (by decide +kernel)) (combine (confirm 137 76 81 (by decide +kernel)) (confirm 137 81 86 (by decide +kernel)))) (combine (confirm 137 86 91 (by decide +kernel)) (combine (confirm 137 91 95 (by decide +kernel)) (confirm 137 95 99 (by decide +kernel)))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c137_99 : Verified 137 99 123 :=
  (combine (combine (confirm 137 99 103 (by decide +kernel)) (combine (confirm 137 103 107 (by decide +kernel)) (confirm 137 107 111 (by decide +kernel)))) (combine (confirm 137 111 115 (by decide +kernel)) (combine (confirm 137 115 119 (by decide +kernel)) (confirm 137 119 123 (by decide +kernel)))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c137_123 : Verified 137 123 152 :=
  (combine (combine (confirm 137 123 127 (by decide +kernel)) (combine (confirm 137 127 131 (by decide +kernel)) (confirm 137 131 135 (by decide +kernel)))) (combine (confirm 137 135 138 (by decide +kernel)) (combine (confirm 137 138 141 (by decide +kernel)) (confirm 137 141 152 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c137_152 : Verified 137 152 206 :=
  (combine (confirm 137 152 182 (by decide +kernel)) (confirm 137 182 206 (by decide +kernel)))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c139_69 : Verified 139 69 100 :=
  (combine (combine (confirm 139 69 77 (by decide +kernel)) (combine (confirm 139 77 82 (by decide +kernel)) (confirm 139 82 87 (by decide +kernel)))) (combine (confirm 139 87 92 (by decide +kernel)) (combine (confirm 139 92 96 (by decide +kernel)) (confirm 139 96 100 (by decide +kernel)))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c139_100 : Verified 139 100 124 :=
  (combine (combine (confirm 139 100 104 (by decide +kernel)) (combine (confirm 139 104 108 (by decide +kernel)) (confirm 139 108 112 (by decide +kernel)))) (combine (confirm 139 112 116 (by decide +kernel)) (combine (confirm 139 116 120 (by decide +kernel)) (confirm 139 120 124 (by decide +kernel)))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c139_124 : Verified 139 124 161 :=
  (combine (combine (confirm 139 124 129 (by decide +kernel)) (combine (confirm 139 129 134 (by decide +kernel)) (confirm 139 134 139 (by decide +kernel)))) (combine (confirm 139 139 141 (by decide +kernel)) (combine (confirm 139 141 145 (by decide +kernel)) (confirm 139 145 161 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c139_161 : Verified 139 161 209 :=
  (combine (confirm 139 161 199 (by decide +kernel)) (confirm 139 199 209 (by decide +kernel)))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c149_74 : Verified 149 74 104 :=
  (combine (combine (confirm 149 74 82 (by decide +kernel)) (combine (confirm 149 82 87 (by decide +kernel)) (confirm 149 87 92 (by decide +kernel)))) (combine (confirm 149 92 96 (by decide +kernel)) (combine (confirm 149 96 100 (by decide +kernel)) (confirm 149 100 104 (by decide +kernel)))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c149_104 : Verified 149 104 151 :=
  (combine (combine (confirm 149 104 108 (by decide +kernel)) (combine (confirm 149 108 112 (by decide +kernel)) (confirm 149 112 116 (by decide +kernel)))) (combine (confirm 149 116 120 (by decide +kernel)) (combine (confirm 149 120 148 (by decide +kernel)) (confirm 149 148 151 (by decide +kernel)))))
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem c149_151 : Verified 149 151 224 :=
  (combine (combine (confirm 149 151 156 (by decide +kernel)) (confirm 149 156 175 (by decide +kernel))) (combine (confirm 149 175 216 (by decide +kernel)) (confirm 149 216 224 (by decide +kernel))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c151_75 : Verified 151 75 105 :=
  (combine (combine (confirm 151 75 83 (by decide +kernel)) (combine (confirm 151 83 88 (by decide +kernel)) (confirm 151 88 93 (by decide +kernel)))) (combine (confirm 151 93 97 (by decide +kernel)) (combine (confirm 151 97 101 (by decide +kernel)) (confirm 151 101 105 (by decide +kernel)))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c151_105 : Verified 151 105 155 :=
  (combine (combine (confirm 151 105 109 (by decide +kernel)) (combine (confirm 151 109 113 (by decide +kernel)) (confirm 151 113 117 (by decide +kernel)))) (combine (confirm 151 117 122 (by decide +kernel)) (combine (confirm 151 122 152 (by decide +kernel)) (confirm 151 152 155 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c151_155 : Verified 151 155 227 :=
  (combine (confirm 151 155 166 (by decide +kernel)) (combine (confirm 151 166 196 (by decide +kernel)) (confirm 151 196 227 (by decide +kernel))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c157_78 : Verified 157 78 108 :=
  (combine (combine (confirm 157 78 86 (by decide +kernel)) (combine (confirm 157 86 91 (by decide +kernel)) (confirm 157 91 96 (by decide +kernel)))) (combine (confirm 157 96 100 (by decide +kernel)) (combine (confirm 157 100 104 (by decide +kernel)) (confirm 157 104 108 (by decide +kernel)))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c157_108 : Verified 157 108 194 :=
  (combine (combine (confirm 157 108 112 (by decide +kernel)) (combine (confirm 157 112 116 (by decide +kernel)) (confirm 157 116 125 (by decide +kernel)))) (combine (confirm 157 125 160 (by decide +kernel)) (combine (confirm 157 160 168 (by decide +kernel)) (confirm 157 168 194 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c157_194 : Verified 157 194 236 :=
  (confirm 157 194 236 (by decide +kernel))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c163_81 : Verified 163 81 110 :=
  (combine (combine (confirm 163 81 88 (by decide +kernel)) (combine (confirm 163 88 93 (by decide +kernel)) (confirm 163 93 98 (by decide +kernel)))) (combine (confirm 163 98 102 (by decide +kernel)) (combine (confirm 163 102 106 (by decide +kernel)) (confirm 163 106 110 (by decide +kernel)))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c163_110 : Verified 163 110 215 :=
  (combine (combine (confirm 163 110 114 (by decide +kernel)) (combine (confirm 163 114 118 (by decide +kernel)) (confirm 163 118 164 (by decide +kernel)))) (combine (confirm 163 164 168 (by decide +kernel)) (combine (confirm 163 168 182 (by decide +kernel)) (confirm 163 182 215 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c163_215 : Verified 163 215 245 :=
  (confirm 163 215 245 (by decide +kernel))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c167_83 : Verified 167 83 112 :=
  (combine (combine (confirm 167 83 90 (by decide +kernel)) (combine (confirm 167 90 95 (by decide +kernel)) (confirm 167 95 100 (by decide +kernel)))) (combine (confirm 167 100 104 (by decide +kernel)) (combine (confirm 167 104 108 (by decide +kernel)) (confirm 167 108 112 (by decide +kernel)))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c167_112 : Verified 167 112 247 :=
  (combine (combine (confirm 167 112 116 (by decide +kernel)) (combine (confirm 167 116 167 (by decide +kernel)) (confirm 167 167 170 (by decide +kernel)))) (combine (confirm 167 170 178 (by decide +kernel)) (combine (confirm 167 178 203 (by decide +kernel)) (confirm 167 203 247 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c167_247 : Verified 167 247 251 :=
  (confirm 167 247 251 (by decide +kernel))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c173_86 : Verified 173 86 115 :=
  (combine (combine (confirm 173 86 93 (by decide +kernel)) (combine (confirm 173 93 98 (by decide +kernel)) (confirm 173 98 103 (by decide +kernel)))) (combine (confirm 173 103 107 (by decide +kernel)) (combine (confirm 173 107 111 (by decide +kernel)) (confirm 173 111 115 (by decide +kernel)))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c173_115 : Verified 173 115 260 :=
  (combine (combine (confirm 173 115 173 (by decide +kernel)) (combine (confirm 173 173 176 (by decide +kernel)) (confirm 173 176 184 (by decide +kernel)))) (combine (confirm 173 184 208 (by decide +kernel)) (combine (confirm 173 208 250 (by decide +kernel)) (confirm 173 250 260 (by decide +kernel)))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c179_89 : Verified 179 89 117 :=
  (combine (combine (confirm 179 89 96 (by decide +kernel)) (combine (confirm 179 96 101 (by decide +kernel)) (confirm 179 101 105 (by decide +kernel)))) (combine (confirm 179 105 109 (by decide +kernel)) (combine (confirm 179 109 113 (by decide +kernel)) (confirm 179 113 117 (by decide +kernel)))))
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
theorem c179_117 : Verified 179 117 269 :=
  (combine (combine (confirm 179 117 181 (by decide +kernel)) (confirm 179 181 186 (by decide +kernel))) (combine (confirm 179 186 203 (by decide +kernel)) (combine (confirm 179 203 238 (by decide +kernel)) (confirm 179 238 269 (by decide +kernel)))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c181_90 : Verified 181 90 169 :=
  (combine (combine (confirm 181 90 97 (by decide +kernel)) (combine (confirm 181 97 102 (by decide +kernel)) (confirm 181 102 106 (by decide +kernel)))) (combine (confirm 181 106 110 (by decide +kernel)) (combine (confirm 181 110 114 (by decide +kernel)) (confirm 181 114 169 (by decide +kernel)))))
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
theorem c181_169 : Verified 181 169 272 :=
  (combine (combine (confirm 181 169 184 (by decide +kernel)) (confirm 181 184 191 (by decide +kernel))) (combine (confirm 181 191 212 (by decide +kernel)) (combine (confirm 181 212 252 (by decide +kernel)) (confirm 181 252 272 (by decide +kernel)))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c191_95 : Verified 191 95 194 :=
  (combine (combine (confirm 191 95 102 (by decide +kernel)) (combine (confirm 191 102 107 (by decide +kernel)) (confirm 191 107 111 (by decide +kernel)))) (combine (confirm 191 111 115 (by decide +kernel)) (combine (confirm 191 115 191 (by decide +kernel)) (confirm 191 191 194 (by decide +kernel)))))
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem c191_194 : Verified 191 194 287 :=
  (combine (combine (confirm 191 194 201 (by decide +kernel)) (confirm 191 201 221 (by decide +kernel))) (combine (confirm 191 221 259 (by decide +kernel)) (confirm 191 259 287 (by decide +kernel))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c193_96 : Verified 193 96 198 :=
  (combine (combine (confirm 193 96 103 (by decide +kernel)) (combine (confirm 193 103 108 (by decide +kernel)) (confirm 193 108 112 (by decide +kernel)))) (combine (confirm 193 112 116 (by decide +kernel)) (combine (confirm 193 116 194 (by decide +kernel)) (confirm 193 194 198 (by decide +kernel)))))
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem c193_198 : Verified 193 198 290 :=
  (combine (combine (confirm 193 198 210 (by decide +kernel)) (confirm 193 210 238 (by decide +kernel))) (combine (confirm 193 238 282 (by decide +kernel)) (confirm 193 282 290 (by decide +kernel))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c197_98 : Verified 197 98 207 :=
  (combine (combine (confirm 197 98 105 (by decide +kernel)) (combine (confirm 197 105 110 (by decide +kernel)) (confirm 197 110 114 (by decide +kernel)))) (combine (confirm 197 114 197 (by decide +kernel)) (combine (confirm 197 197 200 (by decide +kernel)) (confirm 197 200 207 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c197_207 : Verified 197 207 296 :=
  (combine (confirm 197 207 227 (by decide +kernel)) (combine (confirm 197 227 264 (by decide +kernel)) (confirm 197 264 296 (by decide +kernel))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c199_99 : Verified 199 99 209 :=
  (combine (combine (confirm 199 99 106 (by decide +kernel)) (combine (confirm 199 106 111 (by decide +kernel)) (confirm 199 111 115 (by decide +kernel)))) (combine (confirm 199 115 199 (by decide +kernel)) (combine (confirm 199 199 202 (by decide +kernel)) (confirm 199 202 209 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c199_209 : Verified 199 209 299 :=
  (combine (confirm 199 209 229 (by decide +kernel)) (combine (confirm 199 229 265 (by decide +kernel)) (confirm 199 265 299 (by decide +kernel))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c211_105 : Verified 211 105 256 :=
  (combine (combine (confirm 211 105 112 (by decide +kernel)) (combine (confirm 211 112 123 (by decide +kernel)) (confirm 211 123 213 (by decide +kernel)))) (combine (confirm 211 213 217 (by decide +kernel)) (combine (confirm 211 217 229 (by decide +kernel)) (confirm 211 229 256 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c211_256 : Verified 211 256 317 :=
  (combine (confirm 211 256 298 (by decide +kernel)) (confirm 211 298 317 (by decide +kernel)))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c223_111 : Verified 223 111 305 :=
  (combine (combine (confirm 223 111 181 (by decide +kernel)) (combine (confirm 223 181 225 (by decide +kernel)) (confirm 223 225 229 (by decide +kernel)))) (combine (confirm 223 229 240 (by decide +kernel)) (combine (confirm 223 240 265 (by decide +kernel)) (confirm 223 265 305 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c223_305 : Verified 223 305 335 :=
  (confirm 223 305 335 (by decide +kernel))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c227_113 : Verified 227 113 326 :=
  (combine (combine (confirm 227 113 227 (by decide +kernel)) (combine (confirm 227 227 230 (by decide +kernel)) (confirm 227 230 236 (by decide +kernel)))) (combine (confirm 227 236 252 (by decide +kernel)) (combine (confirm 227 252 282 (by decide +kernel)) (confirm 227 282 326 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c227_326 : Verified 227 326 341 :=
  (confirm 227 326 341 (by decide +kernel))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c229_114 : Verified 229 114 321 :=
  (combine (combine (confirm 229 114 229 (by decide +kernel)) (combine (confirm 229 229 232 (by decide +kernel)) (confirm 229 232 237 (by decide +kernel)))) (combine (confirm 229 237 251 (by decide +kernel)) (combine (confirm 229 251 279 (by decide +kernel)) (confirm 229 279 321 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c229_321 : Verified 229 321 344 :=
  (confirm 229 321 344 (by decide +kernel))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c233_116 : Verified 233 116 339 :=
  (combine (combine (confirm 233 116 234 (by decide +kernel)) (combine (confirm 233 234 237 (by decide +kernel)) (confirm 233 237 244 (by decide +kernel)))) (combine (confirm 233 244 262 (by decide +kernel)) (combine (confirm 233 262 294 (by decide +kernel)) (confirm 233 294 339 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c233_339 : Verified 233 339 350 :=
  (confirm 233 339 350 (by decide +kernel))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c239_119 : Verified 239 119 342 :=
  (combine (combine (confirm 239 119 240 (by decide +kernel)) (combine (confirm 239 240 243 (by decide +kernel)) (confirm 239 243 250 (by decide +kernel)))) (combine (confirm 239 250 267 (by decide +kernel)) (combine (confirm 239 267 298 (by decide +kernel)) (confirm 239 298 342 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c239_342 : Verified 239 342 359 :=
  (confirm 239 342 359 (by decide +kernel))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c241_120 : Verified 241 120 344 :=
  (combine (combine (confirm 241 120 242 (by decide +kernel)) (combine (confirm 241 242 245 (by decide +kernel)) (confirm 241 245 252 (by decide +kernel)))) (combine (confirm 241 252 269 (by decide +kernel)) (combine (confirm 241 269 300 (by decide +kernel)) (confirm 241 300 344 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c241_344 : Verified 241 344 362 :=
  (confirm 241 344 362 (by decide +kernel))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c251_125 : Verified 251 125 345 :=
  (combine (combine (confirm 251 125 252 (by decide +kernel)) (combine (confirm 251 252 255 (by decide +kernel)) (confirm 251 255 261 (by decide +kernel)))) (combine (confirm 251 261 276 (by decide +kernel)) (combine (confirm 251 276 304 (by decide +kernel)) (confirm 251 304 345 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c251_345 : Verified 251 345 377 :=
  (confirm 251 345 377 (by decide +kernel))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c257_128 : Verified 257 128 351 :=
  (combine (combine (confirm 257 128 258 (by decide +kernel)) (combine (confirm 257 258 261 (by decide +kernel)) (confirm 257 261 267 (by decide +kernel)))) (combine (confirm 257 267 282 (by decide +kernel)) (combine (confirm 257 282 310 (by decide +kernel)) (confirm 257 310 351 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c257_351 : Verified 257 351 386 :=
  (confirm 257 351 386 (by decide +kernel))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c263_131 : Verified 263 131 352 :=
  (combine (combine (confirm 263 131 264 (by decide +kernel)) (combine (confirm 263 264 267 (by decide +kernel)) (confirm 263 267 273 (by decide +kernel)))) (combine (confirm 263 273 287 (by decide +kernel)) (combine (confirm 263 287 313 (by decide +kernel)) (confirm 263 313 352 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c263_352 : Verified 263 352 395 :=
  (confirm 263 352 395 (by decide +kernel))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c269_134 : Verified 269 134 357 :=
  (combine (combine (confirm 269 134 270 (by decide +kernel)) (combine (confirm 269 270 273 (by decide +kernel)) (confirm 269 273 279 (by decide +kernel)))) (combine (confirm 269 279 293 (by decide +kernel)) (combine (confirm 269 293 319 (by decide +kernel)) (confirm 269 319 357 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c269_357 : Verified 269 357 404 :=
  (confirm 269 357 404 (by decide +kernel))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c271_135 : Verified 271 135 341 :=
  (combine (combine (confirm 271 135 272 (by decide +kernel)) (combine (confirm 271 272 274 (by decide +kernel)) (confirm 271 274 278 (by decide +kernel)))) (combine (confirm 271 278 288 (by decide +kernel)) (combine (confirm 271 288 308 (by decide +kernel)) (confirm 271 308 341 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c271_341 : Verified 271 341 407 :=
  (combine (confirm 271 341 386 (by decide +kernel)) (confirm 271 386 407 (by decide +kernel)))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c277_138 : Verified 277 138 346 :=
  (combine (combine (confirm 277 138 278 (by decide +kernel)) (combine (confirm 277 278 280 (by decide +kernel)) (confirm 277 280 284 (by decide +kernel)))) (combine (confirm 277 284 294 (by decide +kernel)) (combine (confirm 277 294 314 (by decide +kernel)) (confirm 277 314 346 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c277_346 : Verified 277 346 416 :=
  (combine (confirm 277 346 390 (by decide +kernel)) (confirm 277 390 416 (by decide +kernel)))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c281_140 : Verified 281 140 350 :=
  (combine (combine (confirm 281 140 282 (by decide +kernel)) (combine (confirm 281 282 284 (by decide +kernel)) (confirm 281 284 288 (by decide +kernel)))) (combine (confirm 281 288 298 (by decide +kernel)) (combine (confirm 281 298 318 (by decide +kernel)) (confirm 281 318 350 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c281_350 : Verified 281 350 422 :=
  (combine (confirm 281 350 394 (by decide +kernel)) (confirm 281 394 422 (by decide +kernel)))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c283_141 : Verified 283 141 352 :=
  (combine (combine (confirm 283 141 284 (by decide +kernel)) (combine (confirm 283 284 286 (by decide +kernel)) (confirm 283 286 290 (by decide +kernel)))) (combine (confirm 283 290 300 (by decide +kernel)) (combine (confirm 283 300 320 (by decide +kernel)) (confirm 283 320 352 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c283_352 : Verified 283 352 425 :=
  (combine (confirm 283 352 395 (by decide +kernel)) (confirm 283 395 425 (by decide +kernel)))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c293_146 : Verified 293 146 357 :=
  (combine (combine (confirm 293 146 294 (by decide +kernel)) (combine (confirm 293 294 296 (by decide +kernel)) (confirm 293 296 300 (by decide +kernel)))) (combine (confirm 293 300 309 (by decide +kernel)) (combine (confirm 293 309 327 (by decide +kernel)) (confirm 293 327 357 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c293_357 : Verified 293 357 440 :=
  (combine (confirm 293 357 398 (by decide +kernel)) (confirm 293 398 440 (by decide +kernel)))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c307_153 : Verified 307 153 360 :=
  (combine (combine (confirm 307 153 308 (by decide +kernel)) (combine (confirm 307 308 310 (by decide +kernel)) (confirm 307 310 313 (by decide +kernel)))) (combine (confirm 307 313 320 (by decide +kernel)) (combine (confirm 307 320 335 (by decide +kernel)) (confirm 307 335 360 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c307_360 : Verified 307 360 461 :=
  (combine (confirm 307 360 397 (by decide +kernel)) (confirm 307 397 461 (by decide +kernel)))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c311_155 : Verified 311 155 364 :=
  (combine (combine (confirm 311 155 312 (by decide +kernel)) (combine (confirm 311 312 314 (by decide +kernel)) (confirm 311 314 317 (by decide +kernel)))) (combine (confirm 311 317 324 (by decide +kernel)) (combine (confirm 311 324 339 (by decide +kernel)) (confirm 311 339 364 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c311_364 : Verified 311 364 467 :=
  (combine (confirm 311 364 400 (by decide +kernel)) (confirm 311 400 467 (by decide +kernel)))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c313_156 : Verified 313 156 364 :=
  (combine (combine (confirm 313 156 314 (by decide +kernel)) (combine (confirm 313 314 316 (by decide +kernel)) (confirm 313 316 319 (by decide +kernel)))) (combine (confirm 313 319 326 (by decide +kernel)) (combine (confirm 313 326 340 (by decide +kernel)) (confirm 313 340 364 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c313_364 : Verified 313 364 470 :=
  (combine (confirm 313 364 399 (by decide +kernel)) (confirm 313 399 470 (by decide +kernel)))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c317_158 : Verified 317 158 368 :=
  (combine (combine (confirm 317 158 318 (by decide +kernel)) (combine (confirm 317 318 320 (by decide +kernel)) (confirm 317 320 323 (by decide +kernel)))) (combine (confirm 317 323 330 (by decide +kernel)) (combine (confirm 317 330 344 (by decide +kernel)) (confirm 317 344 368 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c317_368 : Verified 317 368 476 :=
  (combine (confirm 317 368 403 (by decide +kernel)) (confirm 317 403 476 (by decide +kernel)))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c331_165 : Verified 331 165 380 :=
  (combine (combine (confirm 331 165 332 (by decide +kernel)) (combine (confirm 331 332 334 (by decide +kernel)) (confirm 331 334 337 (by decide +kernel)))) (combine (confirm 331 337 344 (by decide +kernel)) (combine (confirm 331 344 357 (by decide +kernel)) (confirm 331 357 380 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c331_380 : Verified 331 380 497 :=
  (combine (confirm 331 380 413 (by decide +kernel)) (confirm 331 413 497 (by decide +kernel)))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c337_168 : Verified 337 168 382 :=
  (combine (combine (confirm 337 168 338 (by decide +kernel)) (combine (confirm 337 338 340 (by decide +kernel)) (confirm 337 340 343 (by decide +kernel)))) (combine (confirm 337 343 349 (by decide +kernel)) (combine (confirm 337 349 361 (by decide +kernel)) (confirm 337 361 382 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c337_382 : Verified 337 382 506 :=
  (combine (confirm 337 382 413 (by decide +kernel)) (confirm 337 413 506 (by decide +kernel)))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c347_173 : Verified 347 173 392 :=
  (combine (combine (confirm 347 173 348 (by decide +kernel)) (combine (confirm 347 348 350 (by decide +kernel)) (confirm 347 350 353 (by decide +kernel)))) (combine (confirm 347 353 359 (by decide +kernel)) (combine (confirm 347 359 371 (by decide +kernel)) (confirm 347 371 392 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c347_392 : Verified 347 392 512 :=
  (combine (confirm 347 392 423 (by decide +kernel)) (confirm 347 423 512 (by decide +kernel)))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c349_174 : Verified 349 174 394 :=
  (combine (combine (confirm 349 174 350 (by decide +kernel)) (combine (confirm 349 350 352 (by decide +kernel)) (confirm 349 352 355 (by decide +kernel)))) (combine (confirm 349 355 361 (by decide +kernel)) (combine (confirm 349 361 373 (by decide +kernel)) (confirm 349 373 394 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c349_394 : Verified 349 394 512 :=
  (combine (confirm 349 394 426 (by decide +kernel)) (confirm 349 426 512 (by decide +kernel)))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c353_176 : Verified 353 176 397 :=
  (combine (combine (confirm 353 176 354 (by decide +kernel)) (combine (confirm 353 354 356 (by decide +kernel)) (confirm 353 356 359 (by decide +kernel)))) (combine (confirm 353 359 365 (by decide +kernel)) (combine (confirm 353 365 377 (by decide +kernel)) (confirm 353 377 397 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c353_397 : Verified 353 397 512 :=
  (combine (confirm 353 397 442 (by decide +kernel)) (confirm 353 442 512 (by decide +kernel)))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c359_179 : Verified 359 179 403 :=
  (combine (combine (confirm 359 179 360 (by decide +kernel)) (combine (confirm 359 360 362 (by decide +kernel)) (confirm 359 362 365 (by decide +kernel)))) (combine (confirm 359 365 371 (by decide +kernel)) (combine (confirm 359 371 383 (by decide +kernel)) (confirm 359 383 403 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c359_403 : Verified 359 403 512 :=
  (combine (confirm 359 403 485 (by decide +kernel)) (confirm 359 485 512 (by decide +kernel)))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c367_183 : Verified 367 183 409 :=
  (combine (combine (confirm 367 183 368 (by decide +kernel)) (combine (confirm 367 368 370 (by decide +kernel)) (confirm 367 370 373 (by decide +kernel)))) (combine (confirm 367 373 379 (by decide +kernel)) (combine (confirm 367 379 390 (by decide +kernel)) (confirm 367 390 409 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c367_409 : Verified 367 409 512 :=
  (confirm 367 409 512 (by decide +kernel))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c373_186 : Verified 373 186 415 :=
  (combine (combine (confirm 373 186 374 (by decide +kernel)) (combine (confirm 373 374 376 (by decide +kernel)) (confirm 373 376 379 (by decide +kernel)))) (combine (confirm 373 379 385 (by decide +kernel)) (combine (confirm 373 385 396 (by decide +kernel)) (confirm 373 396 415 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c373_415 : Verified 373 415 512 :=
  (confirm 373 415 512 (by decide +kernel))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c379_189 : Verified 379 189 410 :=
  (combine (combine (confirm 379 189 380 (by decide +kernel)) (combine (confirm 379 380 382 (by decide +kernel)) (confirm 379 382 384 (by decide +kernel)))) (combine (confirm 379 384 388 (by decide +kernel)) (combine (confirm 379 388 396 (by decide +kernel)) (confirm 379 396 410 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c379_410 : Verified 379 410 512 :=
  (combine (confirm 379 410 502 (by decide +kernel)) (confirm 379 502 512 (by decide +kernel)))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c383_191 : Verified 383 191 414 :=
  (combine (combine (confirm 383 191 384 (by decide +kernel)) (combine (confirm 383 384 386 (by decide +kernel)) (confirm 383 386 388 (by decide +kernel)))) (combine (confirm 383 388 392 (by decide +kernel)) (combine (confirm 383 392 400 (by decide +kernel)) (confirm 383 400 414 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c383_414 : Verified 383 414 512 :=
  (confirm 383 414 512 (by decide +kernel))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c389_194 : Verified 389 194 420 :=
  (combine (combine (confirm 389 194 390 (by decide +kernel)) (combine (confirm 389 390 392 (by decide +kernel)) (confirm 389 392 394 (by decide +kernel)))) (combine (confirm 389 394 398 (by decide +kernel)) (combine (confirm 389 398 406 (by decide +kernel)) (confirm 389 406 420 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c389_420 : Verified 389 420 512 :=
  (confirm 389 420 512 (by decide +kernel))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c397_198 : Verified 397 198 458 :=
  (combine (combine (confirm 397 198 398 (by decide +kernel)) (combine (confirm 397 398 400 (by decide +kernel)) (confirm 397 400 402 (by decide +kernel)))) (combine (confirm 397 402 406 (by decide +kernel)) (combine (confirm 397 406 414 (by decide +kernel)) (confirm 397 414 458 (by decide +kernel)))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c397_458 : Verified 397 458 512 :=
  (confirm 397 458 512 (by decide +kernel))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c401_200 : Verified 401 200 512 :=
  (combine (combine (confirm 401 200 402 (by decide +kernel)) (combine (confirm 401 402 404 (by decide +kernel)) (confirm 401 404 406 (by decide +kernel)))) (combine (confirm 401 406 410 (by decide +kernel)) (combine (confirm 401 410 418 (by decide +kernel)) (confirm 401 418 512 (by decide +kernel)))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem c409_204 : Verified 409 204 512 :=
  (combine (combine (confirm 409 204 410 (by decide +kernel)) (combine (confirm 409 410 412 (by decide +kernel)) (confirm 409 412 414 (by decide +kernel)))) (combine (confirm 409 414 418 (by decide +kernel)) (combine (confirm 409 418 425 (by decide +kernel)) (confirm 409 425 512 (by decide +kernel)))))
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem c419_209 : Verified 419 209 512 :=
  (combine (combine (confirm 419 209 420 (by decide +kernel)) (confirm 419 420 422 (by decide +kernel))) (combine (confirm 419 422 424 (by decide +kernel)) (confirm 419 424 512 (by decide +kernel))))
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem c421_210 : Verified 421 210 512 :=
  (combine (combine (confirm 421 210 422 (by decide +kernel)) (confirm 421 422 424 (by decide +kernel))) (combine (confirm 421 424 474 (by decide +kernel)) (confirm 421 474 512 (by decide +kernel))))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c431_215 : Verified 431 215 512 :=
  (confirm 431 215 512 (by decide +kernel))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c433_216 : Verified 433 216 512 :=
  (confirm 433 216 512 (by decide +kernel))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c439_219 : Verified 439 219 512 :=
  (confirm 439 219 512 (by decide +kernel))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c443_221 : Verified 443 221 512 :=
  (confirm 443 221 512 (by decide +kernel))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c449_224 : Verified 449 224 512 :=
  (confirm 449 224 512 (by decide +kernel))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c457_228 : Verified 457 228 512 :=
  (confirm 457 228 512 (by decide +kernel))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c461_230 : Verified 461 230 512 :=
  (confirm 461 230 512 (by decide +kernel))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c463_231 : Verified 463 231 512 :=
  (confirm 463 231 512 (by decide +kernel))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c467_233 : Verified 467 233 512 :=
  (confirm 467 233 512 (by decide +kernel))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c479_239 : Verified 479 239 512 :=
  (confirm 479 239 512 (by decide +kernel))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c487_243 : Verified 487 243 512 :=
  (confirm 487 243 512 (by decide +kernel))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c491_245 : Verified 491 245 512 :=
  (confirm 491 245 512 (by decide +kernel))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c499_249 : Verified 499 249 512 :=
  (confirm 499 249 512 (by decide +kernel))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c503_251 : Verified 503 251 512 :=
  (confirm 503 251 512 (by decide +kernel))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem c509_254 : Verified 509 254 512 :=
  (confirm 509 254 512 (by decide +kernel))

theorem trim_ok {p M r e : ℕ} (hp : 0<p) (hm : p^e<M) (he : e<r)
    (l i : ℕ) : e<trim p M l r i := by
  induction i generalizing l r with
  | zero => exact he
  | succ i ih =>
    rw [trim]
    split
    · next h =>
      apply ih
      by_contra! hn
      exact (Nat.not_le_of_lt hm) (h.trans (Nat.pow_le_pow_right hp hn))
    · exact ih he _

theorem majorant {p q Q e f G : ℕ} (_hpq : p<q) (hq : q≤Q) (hg : max e f<G) :
    3*p*q*(p*(e+1)+q*(f+1)) ≤ budget p Q G := by
  unfold budget
  rw [add_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hq)
    (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul hq (by omega)))

theorem auxbound {t p q Q e f G : ℕ} (hq : q≤Q) (hg : max e f<G) :
    t*(max e f+1)^2*p^2*q^2 ≤ t*G^2*p^2*Q^2 :=
  Nat.mul_le_mul (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hg _))) (Nat.pow_le_pow_left hq _)

variable {t V C p q e f Q G : ℕ}

theorem sharpen_ok (h : Point t V C p q e f) (hq : q≤Q) (hg : max e f<G) :
    max e f < sharpen p V Q G := by
  have hp := h.hp
  have hw := majorant h.hpq hq hg
  have hl : p^(max e f)<(V*(3*p*q*(p*(e+1)+q*(f+1))))^2 := by
    rcases le_total e f with hef|hfe
    · rw [max_eq_right hef]
      exact (Nat.pow_le_pow_left h.hpq.le _).trans_lt h.hbq
    · rw [max_eq_left hfe]
      exact h.hbp
  exact trim_ok (by omega) (hl.trans_le (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hw) 2)) hg _ _

theorem trialBound_ok (h : Point t V C p q e f) (hq : q≤Q) (hg : max e f<G) (w : ℕ) :
    max e f < trialBound p V Q G w := by
  unfold trialBound
  split
  · next hw =>
    have hp := h.hp
    have hn : p^(max e f)<(V*(3*p*q*(p*(e+1)+q*(f+1))))^2 := by
      rcases le_total e f with hef|hfe
      · rw [max_eq_right hef]
        exact (Nat.pow_le_pow_left h.hpq.le _).trans_lt h.hbq
      · rw [max_eq_left hfe]
        exact h.hbp
    have hlt := hn.trans_le ((Nat.pow_le_pow_left
      (Nat.mul_le_mul_left _ (majorant h.hpq hq hg)) 2).trans hw)
    by_contra! hle
    exact Nat.not_le_of_lt hlt (Nat.pow_le_pow_right (by omega) hle)
  · exact sharpen_ok h hq (sharpen_ok h hq hg)

theorem centeredBound_ok (h : Point t V C p q e f) (hq : q≤Q) (hg : max e f<G) :
    max e f < centeredBound t V p Q G := by
  unfold centeredBound
  dsimp only
  split
  · next hh =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
    have hp := h.hp
    have hw := majorant h.hpq hq hg
    have hu := auxbound (t:=t) (p:=p) hq hg
    obtain ⟨hl,hr⟩ := (h.hs (by omega)).2.2
      ((Nat.mul_le_mul (Nat.mul_le_mul_left _ hu) hw).trans hh.2)
    have hn : p^(max e f)<(2*(3*p*q*(p*(e+1)+q*(f+1))))^2 := by
      rcases le_total e f with hef|hfe
      · rw [max_eq_right hef]
        exact (Nat.pow_le_pow_left h.hpq.le _).trans_lt hr
      · rw [max_eq_left hfe]
        exact hl
    exact trim_ok (by omega) (hn.trans_le
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hw) 2)) hg _ _
  · exact hg

theorem excluded_ok (h : Point t V C p q e f) (hq : q≤Q) (hg : max e f<G) :
    excluded t V p Q G=false := by
  unfold excluded
  by_cases hh : G<p
  · have hv := (h.hs (by omega)).1
    have hu : V<24*(t*G^2)*(budget p Q G)^3 :=
      hv.trans_le (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left hg _))) (Nat.pow_le_pow_left (majorant h.hpq hq hg) _))
    simp [Nat.not_le_of_lt hu]
  · simp [hh]

theorem lastExp_ok (h : Point t V C p q e f) (hq : q≤Q) (hg : max e f<G) :
    f < lastExp t V p Q G e := by
  have hp := h.hp
  have hf : f<G := by omega
  have hw := majorant h.hpq hq hg
  have hu := auxbound (t:=t) (p:=p) hq hg
  unfold lastExp
  dsimp only
  split
  · next hh =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
    have hs := (h.hs (by omega)).2.1
      ((Nat.mul_le_mul_left _ hu).trans hh.1.2)
    have hn := hs.resolve_left (Nat.not_lt.mpr ((Nat.mul_le_mul_left 2 hw).trans hh.2))
    exact trim_ok (by omega) ((Nat.pow_le_pow_left h.hpq.le _).trans_lt
      (hn.trans_le (Nat.mul_le_mul_left _ hw))) hf _ _
  · split
    · next hh =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
      have hn := ((h.hs (by omega)).2.2
        ((Nat.mul_le_mul (Nat.mul_le_mul_left _ hu) hw).trans hh.2)).2
      exact trim_ok (by omega) ((Nat.pow_le_pow_left h.hpq.le _).trans_lt
        (hn.trans_le (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hw) 2))) hf _ _
    · exact hf
end RankTwo245212

namespace RankTwo245212
variable {t V C p q e f Q G : ℕ}

theorem smallEnd_ok (h : Point t V C p q e f) (hq : q≤Q) (hg : max e f<G) :
    e<smallEnd t V p Q G ∨ f<smallEnd t V p Q G := by
  have hp := h.hp
  have hw := majorant h.hpq hq hg
  have hu := auxbound (t:=t) (p:=p) hq hg
  unfold smallEnd
  split
  · next hh =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
    rcases (h.hs (by omega)).2.1 ((Nat.mul_le_mul_left _ hu).trans hh.2) with hl|hr
    · exact Or.inl (trim_ok (by omega) (hl.trans_le (Nat.mul_le_mul_left _ hw))
        (by omega : e<G) _ _)
    · exact Or.inr (trim_ok (by omega) ((Nat.pow_le_pow_left h.hpq.le _).trans_lt
        (hr.trans_le (Nat.mul_le_mul_left _ hw))) (by omega : f<G) _ _)
  · omega

theorem scanF_bad {K D H s d b : ℕ} {lo : Bool} (hf : ∃ i<b, f=s+d*i)
    (h : eliminate K D H lo p f = false) : scanF K D H lo p s d b=false := by
  obtain ⟨j,hj,rfl⟩ := hf
  induction b with
  | zero => omega
  | succ i ih =>
    rw [scanF]
    by_cases h0 : j=i
    · rw [←h0,h,Bool.false_and]
    · rw [ih (by omega),Bool.and_false]

theorem strides_bad {K D H s F : ℕ} {lo : Bool} (hs : s≤f) (hF : f<F)
    (hp : Stride e f) (h : eliminate K D H lo p f = false) :
    strides K D H lo p e s F=false := by
  unfold strides
  unfold Stride at hp
  split
  · next hh =>
    simp only [beq_iff_eq] at hh
    apply scanF_bad _ h
    exact ⟨(f+1)/4-(s+1)/4,by omega,by omega⟩
  · next hh =>
    simp only [beq_iff_eq] at hh
    split
    · next ha =>
      simp only [beq_iff_eq] at ha
      apply scanF_bad _ h
      exact ⟨f/2-s/2,by omega,by omega⟩
    · next ha =>
      simp only [beq_iff_eq] at ha
      apply scanF_bad _ h
      exact ⟨f/4-(s+3)/4,by omega,by omega⟩

theorem scanRow_bad (h : Valid t V C p q e f) (hq : q≤Q) (hg : max e f<G) :
    scanRow t V C p Q G e=false := by
  let D := blockD V C p e
  let H := blockW V C p e
  let K := blockK C p e
  have hd : 0<D := h.hd
  have hf := h.hf
  have hrow := h.row
  unfold scanRow
  dsimp only
  by_cases ht : t<p
  · rw [if_pos ht]
    rw [decide_eq_false (not_le.mpr ht)] at hrow
    apply strides_bad hf _ h.sf hrow
    have := smallEnd_ok h.toPoint hq hg
    split <;> omega
  have hpt : p≤t := by omega
  rw [if_neg ht]
  rw [decide_eq_true hpt] at hrow
  let s := max 2 (H/D+1)
  let R := min Q ((s+1)*K/(s*D-H))
  let L := sharpen p V R G
  have hs : s≤f := max_le hf ((Nat.div_lt_iff_lt_mul hd).2 (h.hlf hpt))
  have hr : q≤R := by
    refine le_min hq ?_
    have hs' : H/D<s := by unfold s;omega
    have hpos := (Nat.div_lt_iff_lt_mul hd).mp hs'
    exact (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hpos)).2 (h.hqL hpt s hs)
  have hsG : s<G := by omega
  have hpR := h.hpq.trans_le hr
  have hgl : max e f<L := sharpen_ok h.toPoint hr hg
  have he' : e<L := by omega
  have hs' : s<L := by omega
  have hex₀ : excluded t V p R G=false := excluded_ok h.toPoint hr hg
  have hex : excluded t V p R L=false := excluded_ok h.toPoint hr hgl
  have hlast : strides K D H true p e s (lastExp t V p R L e)=false := strides_bad hs (lastExp_ok h.toPoint hr hgl) h.sf hrow
  change (if D == 0 then true else if s>=G then true else if R<=p || excluded t V p R G then true else
    if L<=s || L<=e || excluded t V p R L then true else
      strides K D H true p e s (lastExp t V p R L e))=false
  simp [hd.ne',Nat.not_le_of_lt hsG,Nat.not_le_of_lt hpR,Nat.not_le_of_lt hs',
    Nat.not_le_of_lt he',hex₀,hex,hlast]

theorem scanE_bad {u z : ℕ} (h : Valid t V C p q e f) (hq : q≤Q) (hg : max e f<G)
    (hz : z≤e) (hu : e<z+u) : scanE t V C p Q G z u=false := by
  induction u with
  | zero => omega
  | succ i ih =>
    rw [scanE]
    by_cases h0 : e=z+i
    · rw [←h0,scanRow_bad h hq hg,Bool.false_and]
    · rw [ih (by omega),Bool.and_false]
end RankTwo245212
namespace RankTwo245212
theorem dyadic_span {t : ℕ} (ht : 2≤t) : 3*t+2≤2*2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ];omega

end RankTwo245212

namespace RankTwo245212
variable {t V C p q e f : ℕ}

theorem pt_dyad (h : Point t V C p q e f) :
    3*t≤2*V ∧ 0<V ∧ (C<V*p ↔ t<p) ∧ (p≤t → V*p<C) := by
  have hx := dyadic_span h.ht
  have hv := h.hv
  have hc := h.hc
  have ht := h.ht
  have hl : p≤t → V*p<C := fun hp => by
    linarith only [Nat.mul_le_mul_left V hp,hc,ht]
  have hh : t<p → C<V*p := fun hp => by
    linarith only [Nat.mul_le_mul_left V (show t+1≤p by omega),hc,ht,
      show 3*t≤2*V by omega]
  exact ⟨by omega,by omega,⟨fun he => lt_of_not_ge fun hp => (hl hp).not_ge he.le,hh⟩,hl⟩

end RankTwo245212
namespace RankTwo245212
variable {t V C p q e f : ℕ}

theorem prefix_edge (h : Point t V C p q e f) (hpt : p≤t) (z : ℕ) (hz : e≤z)
    (hz' : 3*z*(C-V*p)<2*V*(p-1)) :
    q ≤ 3*C*(z+1)*(p-1)/(2*V*(p-1)-3*z*(C-V*p)) := by
  let m := p^e
  let b := p-1
  let X := weight p e
  let D := blockD V C p e
  let W := blockW V C p e
  let u := C-V*p
  have hp := h.hp
  have he := h.he
  have p1 : b+1=p := by unfold b;omega
  have bpos : 0<b := by omega
  have he1 : 1≤e*b := (by nlinarith)
  have hm : 0< m := Nat.pow_pos (by omega)
  have hb : b*X≤e*m := by
    have hb1 : b^2*X ≤ (e*b-1)*m+1 := Nat.mul_div_le _ _
    have hb2 := Nat.mul_le_mul_right m (show (e*b-1)+1≤e*b by omega)
    apply Nat.le_of_mul_le_mul_left _ bpos
    linarith only [hb1,hb2,hm]
  have hu : u+V*p=C := by
    have := (pt_dyad h).2.2.2 hpt
    unfold u;omega
  have hh : W=u*X := by
    have := (pt_dyad h).2.2.2 hpt
    unfold W u blockW X
    rw [Nat.sub_eq_zero_of_le this.le,add_zero]
  have hD : V*((e+1)*m+X)≤D+C*X := by unfold D blockD X m;omega
  have hvb := Nat.mul_le_mul_left (2*V*b+3*u) hb
  have hbz := Nat.mul_le_mul_left (3*u*m) hz
  have hcore : (2*V*b-3*z*u)*m≤b*(2*D-W) := by
    have hs : (2*V*b-3*z*u)+3*z*u=2*V*b := Nat.sub_add_cancel hz'.le
    linarith only [hvb,hbz,Nat.mul_le_mul_left (2*b) hD,
      Nat.mul_le_mul_left b (show 2*D≤2*D-W+W by omega),
      congrArg (fun a => 2*b*X*a) hu,congrArg (fun a => 2*b*X*V*a) p1,
      congrArg (fun a => b*a) hh,congrArg (fun a => a*m) hs]
  have hrow : q*(2*D-W)≤3*(C*((e+1)*m)) := h.hqL hpt 2 h.hf
  apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hz')).2
  apply Nat.le_of_mul_le_mul_right _ hm
  change q*(2*V*b-3*z*u)*m≤3*C*(z+1)*b*m
  linarith only [Nat.mul_le_mul_left q hcore, Nat.mul_le_mul_left b hrow,
    Nat.mul_le_mul_left (3*C*b*m) hz]

end RankTwo245212
namespace RankTwo245212
variable {t V C p q e f : ℕ}
theorem prefix_ok {E G : ℕ} (h : Point t V C p q e f) (hg : max e f<G) :
    earlyStart t V C p G E≤e := by
  have he := h.he
  unfold earlyStart
  split
  · exact he
  · next hs =>
    simp only [Bool.or_eq_true,decide_eq_true_eq] at hs
    let z := min E ((2*(p-1)*V-1)/(3*(C-V*p)))
    dsimp only
    split
    · next hh =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
      by_contra! hbad
      have hz : e≤z := Nat.lt_succ_iff.mp hbad
      have hr := prefix_edge h (by omega) z hz (Nat.lt_of_sub_pos hh.1)
      exact Bool.false_ne_true ((excluded_ok h hr hg).symm.trans hh.2)
    · exact he

theorem scanPair_bad (h : Valid t V C p q e f) : scanPair p t=false := by
  let g := if 16≤t then 16*t else 80*t
  let Q := if t<p then C*(p-1)/(V*p-C)
    else if 48≤t then 16384*t^5 else 64*C^6*g^3
  let G₀ := trialBound p V Q g (if 112<=t then t/3+37 else 0)
  let G := centeredBound t V p Q G₀
  let E := if p≤t then min G ((p+1)*V/(C-V*p)+1) else G
  obtain ⟨_,_,hc',hpc'⟩ := pt_dyad h.toPoint
  have hg : max e f < g := by
    unfold g
    split
    · exact h.hhi (by assumption)
    · exact h.hlo
  have hQ : q≤Q := by
    unfold Q
    split
    · next htp =>
      exact (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt (hc'.mpr htp))).2 (h.hq4 htp).le
    · split
      · exact (h.hq3 (by assumption)).le
      · exact h.hq.le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hG₀ : max e f<G₀ := trialBound_ok h.toPoint hQ hg _
  have hG : max e f<G := centeredBound_ok h.toPoint hQ hG₀
  have hE : e<E := by
    unfold E
    split
    · next hpt =>
      apply lt_min (by omega)
      exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt (hpc' hpt))).2
        (h.heh hpt).le)
    · omega
  let z := earlyStart t V C p G E
  have hz' : z≤e := prefix_ok h.toPoint hG
  have hs : scanE t V C p Q G z (E-z)=false := scanE_bad h hQ hG hz' (by omega)
  have h0 : V=2^t-1 := by have := h.hv;omega
  have h1 : C=t*2^t := h.hc.trans (by rw [h.hv])
  have hex₀ : excluded t V p Q G₀=false := excluded_ok h.toPoint hQ hG₀
  have hex : excluded t V p Q G=false := excluded_ok h.toPoint hQ hG
  have hz : (decide (V*p>=2*C) || decide (2*C>=(3*p+1)*V) ||
      decide (t<p) && decide (224<=t))=false := by
    simp [Nat.not_le_of_lt h.hpc,Nat.not_le_of_lt h.hc2]
    by_cases htp : t<p
    · simp [htp,h.htu htp]
    · simp [htp]
  unfold scanPair
  rw [if_pos h.arm]
  rw [←h0,←h1]
  change (if V*p>=2*C || 2*C>=(3*p+1)*V || (t<p && 224<=t) then true else
    if excluded t V p Q G₀ || excluded t V p Q G then true else scanE t V C p Q G z (E-z))=false
  simp only [hz,hex₀,hex,hs,Bool.false_or,Bool.false_eq_true,ite_false]

theorem point_band (h : Point t V C p q e f) :
    3≤p ∧ p≤511 ∧ p/2≤t ∧ t< min 512 (3*p/2+1) := by
  obtain ⟨htv,hv,_,_⟩ := pt_dyad h
  have hl : p<2*t+2 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=V)
    linarith only [h.hpc,h.hc,htv,hv]
  have hu : 2*t<3*p+1 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=V)
    linarith only [h.hc2,h.hc,h.ht]
  have ht := h.ht5
  have htp := h.htu
  exact ⟨h.hp,by omega,by omega,by omega⟩
end RankTwo245212

namespace RankTwo245212
def Strip (a b : ℕ) : Prop :=
  ∀ p t V C q e f : ℕ, a≤p → p<b → Valid t V C p q e f → False

theorem strip_one {p : ℕ} (h : Verified p (p/2) (min 512 (3*p/2+1))) :
    Strip p (p+1) := by
  intro u t V C q e f hu hu' ht
  obtain rfl : u=p := by omega
  obtain ⟨_,_,ha,hb⟩ := point_band ht.toPoint
  exact h _ ha hb (scanPair_bad ht)

theorem strip_union {a b c : ℕ} (hl : Strip a b) (hr : Strip b c) : Strip a c := by
  intro p t V C q e f ha hb ht
  rcases lt_or_ge p b with h|h
  · exact hl p t V C q e f ha h ht
  · exact hr p t V C q e f h hb ht

def sieve (a : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => (!decide (a+i).Prime) && sieve a i

theorem sieve_ok {p a u : ℕ} (hp : p.Prime) (ha : a≤p) (hu : p<a+u) :
    sieve a u=false := by
  induction u with
  | zero => omega
  | succ i ih =>
    rw [sieve]
    by_cases h : p=a+i
    · rw [←h,decide_eq_true hp];rfl
    · rw [ih (by omega),Bool.and_false]

theorem strip_none (a b : ℕ) (h : sieve a (b-a)=true) : Strip a b := by
  intro p t V C q e f ha hb ht
  exact Bool.false_ne_true ((sieve_ok ht.hpp ha (by omega : p<a+(b-a))).symm.trans h)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem all_strips : Strip 3 512 :=
  (strip_union (strip_union (strip_union (strip_union (strip_union (strip_union (strip_union (strip_one (p:=3) c3_1) (strip_union (strip_none 4 5 (by decide +kernel)) (strip_one (p:=5) c5_2))) (strip_union (strip_none 6 7 (by decide +kernel)) (strip_union (strip_one (p:=7) c7_3) (strip_none 8 11 (by decide +kernel))))) (strip_union (strip_union (strip_one (p:=11) c11_5) (strip_union (strip_none 12 13 (by decide +kernel)) (strip_one (p:=13) c13_6))) (strip_union (strip_none 14 17 (by decide +kernel)) (strip_union (strip_one (p:=17) c17_8) (strip_none 18 19 (by decide +kernel)))))) (strip_union (strip_union (strip_union (strip_one (p:=19) c19_9) (strip_union (strip_none 20 23 (by decide +kernel)) (strip_one (p:=23) c23_11))) (strip_union (strip_none 24 29 (by decide +kernel)) (strip_union (strip_one (p:=29) (combine c29_14 c29_30)) (strip_none 30 31 (by decide +kernel))))) (strip_union (strip_union (strip_one (p:=31) (combine c31_15 c31_32)) (strip_union (strip_none 32 37 (by decide +kernel)) (strip_one (p:=37) (combine c37_18 c37_36)))) (strip_union (strip_none 38 41 (by decide +kernel)) (strip_union (strip_one (p:=41) (combine c41_20 (combine c41_38 c41_58))) (strip_none 42 43 (by decide +kernel))))))) (strip_union (strip_union (strip_union (strip_union (strip_one (p:=43) (combine c43_21 (combine c43_39 c43_48))) (strip_union (strip_none 44 47 (by decide +kernel)) (strip_one (p:=47) (combine c47_23 (combine c47_40 c47_48))))) (strip_union (strip_none 48 53 (by decide +kernel)) (strip_union (strip_one (p:=53) (combine c53_26 (combine c53_43 c53_64))) (strip_none 54 59 (by decide +kernel))))) (strip_union (strip_union (strip_one (p:=59) (combine c59_29 (combine c59_50 c59_84))) (strip_union (strip_none 60 61 (by decide +kernel)) (strip_one (p:=61) (combine c61_30 (combine c61_53 c61_85))))) (strip_union (strip_none 62 67 (by decide +kernel)) (strip_union (strip_one (p:=67) (combine c67_33 (combine c67_58 c67_84))) (strip_none 68 71 (by decide +kernel)))))) (strip_union (strip_union (strip_union (strip_one (p:=71) (combine c71_35 (combine c71_60 c71_82))) (strip_union (strip_none 72 73 (by decide +kernel)) (strip_one (p:=73) (combine c73_36 (combine c73_63 c73_84))))) (strip_union (strip_none 74 79 (by decide +kernel)) (strip_union (strip_one (p:=79) (combine c79_39 (combine c79_69 c79_92))) (strip_none 80 83 (by decide +kernel))))) (strip_union (strip_union (strip_one (p:=83) (combine c83_41 (combine c83_72 c83_98))) (strip_union (strip_none 84 89 (by decide +kernel)) (strip_one (p:=89) (combine c89_44 (combine c89_75 c89_102))))) (strip_union (strip_none 90 97 (by decide +kernel)) (strip_union (strip_one (p:=97) (combine c97_48 (combine c97_77 c97_99))) (strip_none 98 101 (by decide +kernel)))))))) (strip_union (strip_union (strip_union (strip_union (strip_union (strip_one (p:=101) (combine c101_50 (combine c101_79 c101_102))) (strip_union (strip_none 102 103 (by decide +kernel)) (strip_one (p:=103) (combine c103_51 (combine c103_80 c103_103))))) (strip_union (strip_none 104 107 (by decide +kernel)) (strip_union (strip_one (p:=107) (combine c107_53 (combine c107_83 c107_105))) (strip_none 108 109 (by decide +kernel))))) (strip_union (strip_union (strip_one (p:=109) (combine c109_54 (combine c109_84 c109_106))) (strip_union (strip_none 110 113 (by decide +kernel)) (strip_one (p:=113) (combine c113_56 (combine c113_87 c113_109))))) (strip_union (strip_none 114 127 (by decide +kernel)) (strip_union (strip_one (p:=127) (combine (combine c127_63 c127_95) (combine c127_118 c127_147))) (strip_none 128 131 (by decide +kernel)))))) (strip_union (strip_union (strip_union (strip_one (p:=131) (combine (combine c131_65 c131_96) (combine c131_120 c131_145))) (strip_union (strip_none 132 137 (by decide +kernel)) (strip_one (p:=137) (combine (combine c137_68 c137_99) (combine c137_123 c137_152))))) (strip_union (strip_none 138 139 (by decide +kernel)) (strip_union (strip_one (p:=139) (combine (combine c139_69 c139_100) (combine c139_124 c139_161))) (strip_none 140 149 (by decide +kernel))))) (strip_union (strip_union (strip_one (p:=149) (combine c149_74 (combine c149_104 c149_151))) (strip_union (strip_none 150 151 (by decide +kernel)) (strip_one (p:=151) (combine c151_75 (combine c151_105 c151_155))))) (strip_union (strip_none 152 157 (by decide +kernel)) (strip_union (strip_one (p:=157) (combine c157_78 (combine c157_108 c157_194))) (strip_none 158 163 (by decide +kernel))))))) (strip_union (strip_union (strip_union (strip_union (strip_one (p:=163) (combine c163_81 (combine c163_110 c163_215))) (strip_union (strip_none 164 167 (by decide +kernel)) (strip_one (p:=167) (combine c167_83 (combine c167_112 c167_247))))) (strip_union (strip_none 168 173 (by decide +kernel)) (strip_union (strip_one (p:=173) (combine c173_86 c173_115)) (strip_none 174 179 (by decide +kernel))))) (strip_union (strip_union (strip_one (p:=179) (combine c179_89 c179_117)) (strip_union (strip_none 180 181 (by decide +kernel)) (strip_one (p:=181) (combine c181_90 c181_169)))) (strip_union (strip_none 182 191 (by decide +kernel)) (strip_union (strip_one (p:=191) (combine c191_95 c191_194)) (strip_none 192 193 (by decide +kernel)))))) (strip_union (strip_union (strip_union (strip_one (p:=193) (combine c193_96 c193_198)) (strip_union (strip_none 194 197 (by decide +kernel)) (strip_one (p:=197) (combine c197_98 c197_207)))) (strip_union (strip_none 198 199 (by decide +kernel)) (strip_union (strip_one (p:=199) (combine c199_99 c199_209)) (strip_none 200 211 (by decide +kernel))))) (strip_union (strip_union (strip_one (p:=211) (combine c211_105 c211_256)) (strip_union (strip_none 212 223 (by decide +kernel)) (strip_one (p:=223) (combine c223_111 c223_305)))) (strip_union (strip_none 224 227 (by decide +kernel)) (strip_union (strip_one (p:=227) (combine c227_113 c227_326)) (strip_none 228 229 (by decide +kernel))))))))) (strip_union (strip_union (strip_union (strip_union (strip_union (strip_union (strip_one (p:=229) (combine c229_114 c229_321)) (strip_union (strip_none 230 233 (by decide +kernel)) (strip_one (p:=233) (combine c233_116 c233_339)))) (strip_union (strip_none 234 239 (by decide +kernel)) (strip_union (strip_one (p:=239) (combine c239_119 c239_342)) (strip_none 240 241 (by decide +kernel))))) (strip_union (strip_union (strip_one (p:=241) (combine c241_120 c241_344)) (strip_union (strip_none 242 251 (by decide +kernel)) (strip_one (p:=251) (combine c251_125 c251_345)))) (strip_union (strip_none 252 257 (by decide +kernel)) (strip_union (strip_one (p:=257) (combine c257_128 c257_351)) (strip_none 258 263 (by decide +kernel)))))) (strip_union (strip_union (strip_union (strip_one (p:=263) (combine c263_131 c263_352)) (strip_union (strip_none 264 269 (by decide +kernel)) (strip_one (p:=269) (combine c269_134 c269_357)))) (strip_union (strip_none 270 271 (by decide +kernel)) (strip_union (strip_one (p:=271) (combine c271_135 c271_341)) (strip_none 272 277 (by decide +kernel))))) (strip_union (strip_union (strip_one (p:=277) (combine c277_138 c277_346)) (strip_union (strip_none 278 281 (by decide +kernel)) (strip_one (p:=281) (combine c281_140 c281_350)))) (strip_union (strip_none 282 283 (by decide +kernel)) (strip_union (strip_one (p:=283) (combine c283_141 c283_352)) (strip_none 284 293 (by decide +kernel))))))) (strip_union (strip_union (strip_union (strip_union (strip_one (p:=293) (combine c293_146 c293_357)) (strip_union (strip_none 294 307 (by decide +kernel)) (strip_one (p:=307) (combine c307_153 c307_360)))) (strip_union (strip_none 308 311 (by decide +kernel)) (strip_union (strip_one (p:=311) (combine c311_155 c311_364)) (strip_none 312 313 (by decide +kernel))))) (strip_union (strip_union (strip_one (p:=313) (combine c313_156 c313_364)) (strip_union (strip_none 314 317 (by decide +kernel)) (strip_one (p:=317) (combine c317_158 c317_368)))) (strip_union (strip_none 318 331 (by decide +kernel)) (strip_union (strip_one (p:=331) (combine c331_165 c331_380)) (strip_none 332 337 (by decide +kernel)))))) (strip_union (strip_union (strip_union (strip_one (p:=337) (combine c337_168 c337_382)) (strip_union (strip_none 338 347 (by decide +kernel)) (strip_one (p:=347) (combine c347_173 c347_392)))) (strip_union (strip_none 348 349 (by decide +kernel)) (strip_union (strip_one (p:=349) (combine c349_174 c349_394)) (strip_none 350 353 (by decide +kernel))))) (strip_union (strip_union (strip_one (p:=353) (combine c353_176 c353_397)) (strip_union (strip_none 354 359 (by decide +kernel)) (strip_one (p:=359) (combine c359_179 c359_403)))) (strip_union (strip_none 360 367 (by decide +kernel)) (strip_union (strip_one (p:=367) (combine c367_183 c367_409)) (strip_none 368 373 (by decide +kernel)))))))) (strip_union (strip_union (strip_union (strip_union (strip_union (strip_one (p:=373) (combine c373_186 c373_415)) (strip_union (strip_none 374 379 (by decide +kernel)) (strip_one (p:=379) (combine c379_189 c379_410)))) (strip_union (strip_none 380 383 (by decide +kernel)) (strip_union (strip_one (p:=383) (combine c383_191 c383_414)) (strip_none 384 389 (by decide +kernel))))) (strip_union (strip_union (strip_one (p:=389) (combine c389_194 c389_420)) (strip_union (strip_none 390 397 (by decide +kernel)) (strip_one (p:=397) (combine c397_198 c397_458)))) (strip_union (strip_none 398 401 (by decide +kernel)) (strip_union (strip_one (p:=401) c401_200) (strip_none 402 409 (by decide +kernel)))))) (strip_union (strip_union (strip_union (strip_one (p:=409) c409_204) (strip_union (strip_none 410 419 (by decide +kernel)) (strip_one (p:=419) c419_209))) (strip_union (strip_none 420 421 (by decide +kernel)) (strip_union (strip_one (p:=421) c421_210) (strip_none 422 431 (by decide +kernel))))) (strip_union (strip_union (strip_one (p:=431) c431_215) (strip_union (strip_none 432 433 (by decide +kernel)) (strip_one (p:=433) c433_216))) (strip_union (strip_none 434 439 (by decide +kernel)) (strip_union (strip_one (p:=439) c439_219) (strip_none 440 443 (by decide +kernel))))))) (strip_union (strip_union (strip_union (strip_union (strip_one (p:=443) c443_221) (strip_union (strip_none 444 449 (by decide +kernel)) (strip_one (p:=449) c449_224))) (strip_union (strip_none 450 457 (by decide +kernel)) (strip_union (strip_one (p:=457) c457_228) (strip_none 458 461 (by decide +kernel))))) (strip_union (strip_union (strip_one (p:=461) c461_230) (strip_union (strip_none 462 463 (by decide +kernel)) (strip_one (p:=463) c463_231))) (strip_union (strip_none 464 467 (by decide +kernel)) (strip_union (strip_one (p:=467) c467_233) (strip_none 468 479 (by decide +kernel)))))) (strip_union (strip_union (strip_union (strip_one (p:=479) c479_239) (strip_union (strip_none 480 487 (by decide +kernel)) (strip_one (p:=487) c487_243))) (strip_union (strip_none 488 491 (by decide +kernel)) (strip_union (strip_one (p:=491) c491_245) (strip_none 492 499 (by decide +kernel))))) (strip_union (strip_union (strip_one (p:=499) c499_249) (strip_union (strip_none 500 503 (by decide +kernel)) (strip_one (p:=503) c503_251))) (strip_union (strip_none 504 509 (by decide +kernel)) (strip_union (strip_one (p:=509) c509_254) (strip_none 510 512 (by decide +kernel))))))))))

theorem no_point : ∀ t V C p q e f : ℕ, Valid t V C p q e f → False := by
  intro t V C p q e f h
  obtain ⟨ha,hb,_⟩ := point_band h.toPoint
  exact all_strips _ _ _ _ _ _ _ ha (by omega) h

theorem held {K D H p q f : ℕ} (hq' : lead K D H false f=q) (hpq : p<q)
    (hqo : Odd q) (hv : q∣K-H)
    (heq : let Y := weight q f
           let T := (f+1)*q^f-(q-1)*Y
           q*D*Y+H*T=K*Y) :
    eliminate K D H false p f=false := by
  dsimp only at heq
  simp [eliminate,hq',Nat.not_le.mpr hpq,Nat.odd_iff.mp hqo,Nat.mod_eq_zero_of_dvd hv,heq]

theorem finite_result : OMA.R_OeisA245212_conjecture_R1_H2_R1_H1_R2_H1_R1.H3 := by
  intro t p e f ht ht2 hp hpp hpt he hf hs V C g X K D H q Y T B U
    hp3 hpc hc2 hlo hhi hpq hqo hq hq3 hbp hbq hgap hd hq4 hdiv hrow
  have hv : V+1=2^t := Nat.sub_add_cancel (Nat.one_le_pow t 2 (by decide))
  have hc : C=t*(V+1) := by rw [hv]
  have htv := dyadic_span ht
  have hdV : 3*t≤2*V := by omega
  have hsign : C≤V*p := by
    linarith only [hc,hdV,ht,Nat.mul_le_mul_left V (show t+1≤p from hpt)]
  have hw : blockW V C p e = H := by
    unfold blockW
    rw [Nat.sub_eq_zero_of_le hsign,zero_add]
    rfl
  have hr : eliminate (blockK C p e) (blockD V C p e) (blockW V C p e)
      (decide (p≤t)) p f=false := by
    rw [hw,decide_eq_false (not_le.mpr hpt)]
    exact held (K:=K) (D:=D) (H:=H) (f:=f) rfl hpq hqo hdiv hrow
  have hnot : ¬p≤t := not_le.mpr hpt
  apply no_point t V C p q e f
  refine ⟨⟨ht,hv,hc,hp,hpp,hpq,he,hf,hp3,hpc,hc2,ht2.trans (by decide),fun _ => ht2,
    hlo,hhi,hq,hq3,fun _ => hq4,hbp,hbq,hgap,fun h => (hnot h).elim,
    hd,?_,?_,hr⟩,hs,hpt⟩
  · exact fun h => (hnot h).elim
  · exact fun h => (hnot h).elim
end RankTwo245212

theorem OMA.solution : OMA.R_OeisA245212_conjecture_R1_H2_R1_H1_R2_H1_R1.H3 := RankTwo245212.finite_result
