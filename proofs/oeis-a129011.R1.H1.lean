import OMAReductions.R_oeis_a129011_R1

/-
The rational interval argument extends the merged reduction by masmt555,
open-math-agents main f0cdf56f51673b30b660016558836c1248d8da68, Apache-2.0.
The root iteration bounds follow Mathlib Analysis SpecialFunctions Pow
NthRootLemmas, by Yury Kudryashov and Harmonic, Apache-2.0.
-/






namespace Churchhouse
open OMA.S_oeis_a129011

theorem increment_lower_general {s x k : ℕ}
    (h : 27 * s^3 ≤ 64 * k^3 * x) : a x + s ≤ a (x + k) := by
  have E := (tangent (x:=(x:ℝ)) (y:=((x+k:ℕ):ℝ)) (by positivity)
    (by exact_mod_cast Nat.le_add_right x k)).1
  have hs : 3*(s:ℝ) ≤ 4*(k:ℝ)*(x:ℝ)^(1/3:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3≠0)).mp
    rw [mul_pow,mul_pow,mul_pow,cube_of_third _ (by positivity)]
    norm_num
    exact_mod_cast h
  unfold a
  rw [←Nat.floor_add_natCast (by positivity)]
  apply Nat.floor_mono
  push_cast at E ⊢
  linarith only [E,hs]

theorem interval_cover_rational (x y p q t s N : ℕ) (ht : q*t≤y)
    (hu : 64*p^3*(x+p*t) ≤ 27*(s+1)^3)
    (hl : 27*s^3 ≤ 64*q^3*(y-q*t))
    (start : a x+a y≤N) (finish : N≤a (x+p*t)+a (y-q*t)) :
    ∃ i j, a i+a j=N := by
  let f (i : ℕ) := a (x+p*i)+a (y-q*i)
  obtain ⟨i,hi,e⟩ := discrete_cover f t N (by simpa [f] using start) finish (by
    intro j hj
    have e : x+p*(j+1)=(x+p*j)+p := by ring
    have jm : j+1 ≤ t := by omega
    have I : 64*p^3*(x+p*j+p) ≤27*(s+1)^3 := by
      rw [←e]
      exact (Nat.mul_le_mul_left _
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ jm) _)).trans hu
    have qm : q*(j+1) ≤ q*t := Nat.mul_le_mul_left q jm
    have J : 27*s^3≤64*q^3*(y-q*(j+1)) :=
      hl.trans (Nat.mul_le_mul_left _ (by omega))
    have upper := increment_upper I
    have lower := increment_lower_general J
    have e' : y-q*(j+1)+q=y-q*j := by
      have ee : q*(j+1)=q*j+q := by ring
      rw [ee] at qm ⊢
      omega
    rw [e'] at lower
    dsimp [f]
    rw [e]
    omega)
  exact ⟨x+p*i,y-q*i,e⟩

theorem drift_rational (D x y p q t s d ux uy : ℕ) (hD : 0 < D) (ht : q*t≤y)
    (hd : D*(d+2)+uy*t≤ux*t)
    (hx : 27*(D*s+ux)^3 ≤ (4*D*p)^3*x)
    (hy : (4*D*q)^3*y ≤ 27*(D*s+uy)^3) :
    a x+a y+d ≤ a (x+p*t)+a (y-q*t) := by
  have low : (3:ℝ)*(D*s+ux) ≤ 4*(D:ℝ)*(p:ℝ)*(x:ℝ)^(1/3:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3≠0)).mp
    have hc : 27*((D:ℝ)*s+ux)^3 ≤ (4*(D:ℝ)*p)^3*x := by exact_mod_cast hx
    rw [mul_pow,mul_pow,cube_of_third _ (by positivity)]
    nlinarith only [hc]
  have high : 4*(D:ℝ)*(q:ℝ)*(y:ℝ)^(1/3:ℝ) ≤ (3:ℝ)*(D*s+uy) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3≠0)).mp
    have hc : (4*(D:ℝ)*q)^3*y ≤ 27*((D:ℝ)*s+uy)^3 := by exact_mod_cast hy
    rw [mul_pow,cube_of_third _ (by positivity)]
    nlinarith only [hc]
  have E := (tangent (x:=(x:ℝ)) (y:=((x+p*t:ℕ):ℝ)) (by positivity)
    (by exact_mod_cast Nat.le_add_right x (p*t))).1
  have F := (tangent (x:=((y-q*t:ℕ):ℝ)) (y:=(y:ℝ)) (by positivity)
    (by exact_mod_cast Nat.sub_le y (q*t))).2
  have get {r : ℕ} : (a r:ℝ)≤(r:ℝ)^(4/3:ℝ) ∧ (r:ℝ)^(4/3:ℝ)<(a r:ℝ)+1 :=
    ⟨Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩
  have up := (get (r:=x+p*t)).2
  have dn := (get (r:=y-q*t)).2
  have a0 := (get (r:=x)).1
  have b0 := (get (r:=y)).1
  have df : (D:ℝ)*((d:ℝ)+2)+(uy:ℝ)*t ≤ (ux:ℝ)*t := by exact_mod_cast hd
  have castSub : ((y-q*t:ℕ):ℝ)=(y:ℝ)-(q:ℝ)*t := by
    simpa only [Nat.cast_mul] using
      (Nat.cast_sub ht : ((y-q*t:ℕ):ℝ)=(y:ℝ)-((q*t:ℕ):ℝ))
  rw [castSub] at F dn
  push_cast at E up
  have t0 := (Nat.cast_nonneg t : 0≤(t:ℝ))
  have Dp : (0:ℝ)<D := by exact_mod_cast hD
  have W := mul_le_mul_of_nonneg_right low t0
  have V := mul_le_mul_of_nonneg_right high t0
  have DE := mul_le_mul_of_nonneg_left E Dp.le
  have DF := mul_le_mul_of_nonneg_left F Dp.le
  have Dup := mul_lt_mul_of_pos_left up Dp
  have Ddn := mul_lt_mul_of_pos_left dn Dp
  have Da0 := mul_le_mul_of_nonneg_left a0 Dp.le
  have Db0 := mul_le_mul_of_nonneg_left b0 Dp.le
  have goalScaled : (D:ℝ)*((a x:ℝ)+a y+d) ≤ (D:ℝ)*((a (x+p*t):ℝ)+a (y-q*t)) := by
    linarith only [DE,DF,W,V,Dup,Ddn,Da0,Db0,df]
  exact_mod_cast (le_of_mul_le_mul_left goalScaled Dp)

theorem row_cover_rational (D x0 x1 y p q t s d ux uy : ℕ) (hD : 0 < D)
    (xx : x0≤x1) (ty : q*t≤y)
    (dd : D*(d+2)+uy*t ≤ ux*t)
    (lo : 27*(D*s+ux)^3 ≤ (4*D*p)^3*x0)
    (hi : (4*D*q)^3*y ≤ 27*(D*s+uy)^3)
    (eu : 64*p^3*(x1+p*t) ≤ 27*(s+1)^3)
    (el : 27*s^3≤64*q^3*(y-q*t))
    (ex : 64*(x1+1)≤27*d^3)
    {N : ℕ} (n0 : a x0+a y≤N) (n1 : N≤a x1+a y) :
    ∃ i j, a i+a j=N := by
  induction x1,xx using Nat.le_induction with
  | base => exact ⟨x0,y,by omega⟩
  | succ m hm ih =>
    by_cases done : N≤a m+a y
    · exact ih (by exact (Nat.mul_le_mul_left _ (by omega)).trans eu) (by omega) done
    · have e : 64*(m+1) ≤ 27*d^3 := by omega
      have inc := increment_upper (x:=m) (k:=1) (s:=d) (by simpa using e)
      have L := drift_rational D m y p q t s d ux uy hD ty dd
        (lo.trans (Nat.mul_le_mul_left _ hm)) hi
      exact interval_cover_rational m y p q t s N ty
        ((Nat.mul_le_mul_left _ (by omega)).trans eu) el (by omega) (by omega)

theorem box_cover_rational (D x0 x1 y0 y1 p q t s d e ux uy : ℕ)
    (hD : 0 < D) (xx : x0≤x1) (yy : y0≤y1)
    (ty : q*t≤y0) (dd : D*(d+2)+uy*t ≤ ux*t)
    (lo : 27*(D*s+ux)^3 ≤ (4*D*p)^3*x0)
    (hi : (4*D*q)^3*y1 ≤ 27*(D*s+uy)^3)
    (eu : 64*p^3*(x1+p*t) ≤ 27*(s+1)^3)
    (el : 27*s^3≤64*q^3*(y0-q*t))
    (ex : 64*(x1+1)≤27*d^3) (ey : 64*(y1+1)≤27*e^3)
    (span : a x0+e≤a x1)
    {N : ℕ} (n0 : a x0+a y0≤N) (n1 : N≤a x1+a y1) :
    ∃ i j, a i+a j=N := by
  induction y1,yy using Nat.le_induction with
  | base => exact row_cover_rational D x0 x1 y0 p q t s d ux uy hD xx ty dd lo hi eu el ex n0 n1
  | succ m hm ih =>
    by_cases done : N≤a x1+a m
    · apply ih (by exact (Nat.mul_le_mul_left _ (by omega)).trans hi) (by omega) done
    · have hw : 64*(m+1)≤27*e^3 := by omega
      have inc := increment_upper (x:=m) (k:=1) (s:=e) (by simpa using hw)
      exact row_cover_rational D x0 x1 (m+1) p q t s d ux uy hD xx (by omega) dd lo hi eu
        (el.trans (Nat.mul_le_mul_left _ (by omega))) ex (by omega) n1

end Churchhouse

namespace ChurchhouseFast

def rootSeed (i : Nat) : Nat :=
  if i ≤ 4096 then 16*i+1 else
  if i ≤ 32768 then 32*i+1 else
  if i ≤ 262144 then 64*i+1 else
  if i ≤ 2097152 then 128*i+1 else
  if i ≤ 16777216 then 256*i+1 else
  if i ≤ 134217728 then 512*i+1 else
  if i ≤ 1073741824 then 1024*i+1 else
  if i ≤ 8589934592 then 2048*i+1 else
  if i ≤ 68719476736 then 4096*i+1 else
  1 <<< ((Nat.log2 (i^4)+3)/3)

def rootGuess (i : Nat) : Nat :=
  Nat.nthRoot.go 1 (i^4) (rootSeed i) (rootSeed i)

theorem go_low (z fuel guess : Nat) (hgf : guess ≤ fuel) :
    (Nat.nthRoot.go 1 z fuel guess)^3 ≤ z := by
  induction fuel generalizing guess with
  | zero =>
    have hg : guess=0 := by omega
    subst guess
    simp [Nat.nthRoot.go]
  | succ fuel ih =>
    rw [Nat.nthRoot.go]
    split_ifs with h
    · exact ih _ (by omega)
    · have hdiv : guess*3 ≤ z/guess^2+2*guess :=
        (Nat.le_div_iff_mul_le (by decide)).mp (Nat.le_of_not_gt h)
      have hb : guess ≤ z/guess^2 := by omega
      change guess^3 ≤ z
      rw [show guess^3 = guess^2*guess from rfl, Nat.mul_comm]
      exact Nat.mul_le_of_le_div (guess^2) guess z hb

theorem go_upper (z fuel guess : Nat) (hupper : z < (guess+1)^3) :
    z < (Nat.nthRoot.go 1 z fuel guess+1)^3 := by
  induction fuel generalizing guess with
  | zero => exact hupper
  | succ fuel ih =>
    rw [Nat.nthRoot.go]
    split_ifs with h
    · apply ih
      have hg : guess ≠ 0 := by intro hg; subst guess; simp at h
      exact Nat.nthRoot.lt_pow_go_succ_aux hg
    · exact hupper

theorem bounded_seed_upper (B i : Nat) (hi : i ≤ B^3) :
    i^4 < (B*i+1+1)^3 := by
  have hle : i^4 ≤ (B*i)^3 := by
    calc i^4 = i^3*i := by rfl
         _ ≤ i^3*B^3 := Nat.mul_le_mul_left _ hi
         _ = (B*i)^3 := by rw [Nat.mul_pow, Nat.mul_comm]
  exact hle.trans_lt (Nat.pow_lt_pow_left (by omega) (by decide : 3≠0))

theorem rootSeed_upper (i : Nat) : i^4 < (rootSeed i+1)^3 := by
  unfold rootSeed
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9
  · exact bounded_seed_upper 16 i (by norm_num; exact h1)
  · exact bounded_seed_upper 32 i (by norm_num; exact h2)
  · exact bounded_seed_upper 64 i (by norm_num; exact h3)
  · exact bounded_seed_upper 128 i (by norm_num; exact h4)
  · exact bounded_seed_upper 256 i (by norm_num; exact h5)
  · exact bounded_seed_upper 512 i (by norm_num; exact h6)
  · exact bounded_seed_upper 1024 i (by norm_num; exact h7)
  · exact bounded_seed_upper 2048 i (by norm_num; exact h8)
  · exact bounded_seed_upper 4096 i (by norm_num; exact h9)
  · let z := i^4
    let seed := 1 <<< ((Nat.log2 z+3)/3)
    have hup : z < seed^3 := by
      have hz : z < 2^(Nat.log2 z+1) := Nat.lt_log2_self
      have he : Nat.log2 z+1 ≤ ((Nat.log2 z+3)/3)*3 := by omega
      have hp := Nat.pow_le_pow_right (by decide : 0<2) he
      dsimp [seed]
      rw [Nat.shiftLeft_eq, Nat.one_mul, ← Nat.pow_mul]
      exact hz.trans_le hp
    exact hup.trans_le (Nat.pow_le_pow_left (Nat.le_add_right seed 1) 3)

theorem rootGuess_spec (i : Nat) :
    (rootGuess i)^3 ≤ i^4 ∧ i^4 < (rootGuess i+1)^3 := by
  exact ⟨go_low (i^4) (rootSeed i) (rootSeed i) le_rfl,
    go_upper (i^4) (rootSeed i) (rootSeed i) (rootSeed_upper i)⟩

theorem rootGuess_mono {i j : Nat} (hij : i ≤ j) : rootGuess i ≤ rootGuess j := by
  have hi := rootGuess_spec i
  have hj := rootGuess_spec j
  by_contra! h
  have hpow := Nat.pow_le_pow_left
    (show rootGuess j+1 ≤ rootGuess i by omega) 3
  have hinput := Nat.pow_le_pow_left hij 4
  omega

def bits (v start : Nat) : Nat → Nat
  | 0 => v
  | depth+1 => bits v start depth |||
      (bits v (start+2^depth) depth <<<
        (rootGuess (start+2^depth)-rootGuess start))

theorem bits_sound (a : Nat → Nat)
    (hformula : ∀ i k, a i=k ↔ k^3 ≤ i^4 ∧ i^4 < (k+1)^3)
    (v start depth b : Nat) (hb : (bits v start depth).testBit b = true) :
    ∃ i j : Nat, v.testBit j = true ∧ a i+j = rootGuess start+b := by
  induction depth generalizing start b with
  | zero =>
    have heq : a start = rootGuess start :=
      (hformula _ _).mpr (rootGuess_spec start)
    exact ⟨start,b,hb,by omega⟩
  | succ depth ih =>
    rw [bits, Nat.testBit_or, Bool.or_eq_true] at hb
    rcases hb with hb | hb
    · exact ih start b hb
    · rw [Nat.testBit_shiftLeft] at hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      obtain ⟨i,j,hj,heq⟩ := ih (start+2^depth)
        (b-(rootGuess (start+2^depth)-rootGuess start)) hb.2
      have hle := rootGuess_mono (Nat.le_add_right start (2^depth))
      exact ⟨i,j,hj,by omega⟩

theorem balanced_prefix (a : Nat → Nat)
    (hformula : ∀ i k, a i=k ↔ k^3 ≤ i^4 ∧ i^4 < (k+1)^3)
    (N innerDepth outerDepth : Nat)
    (hc : bits (bits 1 0 innerDepth) 0 outerDepth % 2^N = 2^N-1) :
    ∀ n<N, ∃ i j, a i+a j=n := by
  intro n hn
  have H := congrArg (fun z : Nat => z.testBit n) hc
  simp [Nat.testBit_mod_two_pow,hn] at H
  obtain ⟨i,j,hj,heq⟩ := bits_sound a hformula _ 0 outerDepth n H
  obtain ⟨k,l,hl,heq'⟩ := bits_sound a hformula _ 0 innerDepth j hj
  rw [show (1 : Nat) = 2^0 by decide, Nat.testBit_two_pow] at hl
  simp at hl
  have hzero : rootGuess 0 = 0 := by decide
  rw [hzero] at heq heq'
  exact ⟨i,k,by omega⟩

end ChurchhouseFast

namespace ChurchhouseFast

theorem mask_cover (a : Nat → Nat)
    (hformula : ∀ i k, a i=k ↔ k^3 ≤ i^4 ∧ i^4 < (k+1)^3)
    (lo hi start innerDepth outerDepth : Nat)
    (hbase : rootGuess start ≤ lo)
    (hc : ((bits (bits 1 start innerDepth) 0 outerDepth >>>
      (lo-rootGuess start)) % 2^(hi-lo+1)) = 2^(hi-lo+1)-1)
    (N : Nat) (hlo : lo ≤ N) (hhi : N ≤ hi) :
    ∃ i j, a i+a j=N := by
  have hn : N-lo < hi-lo+1 := by omega
  have H := congrArg (fun z : Nat => z.testBit (N-lo)) hc
  simp [Nat.testBit_mod_two_pow,hn,Nat.testBit_shiftRight] at H
  obtain ⟨i,j,hj,heq⟩ := bits_sound a hformula _ 0 outerDepth _ H
  obtain ⟨k,l,hl,heq'⟩ := bits_sound a hformula _ start innerDepth j hj
  rw [show (1 : Nat) = 2^0 by decide, Nat.testBit_two_pow] at hl
  simp at hl
  have hzero : rootGuess 0 = 0 := by decide
  rw [hzero] at heq
  exact ⟨i,k,by omega⟩

end ChurchhouseFast

namespace ChurchhouseCover

structure Span where
  lo : Nat
  hi : Nat

def chainCheck : Nat → Nat → List Span → Bool
  | lo, hi, [] => decide (hi < lo)
  | lo, hi, s :: ss => decide (s.lo ≤ lo) && chainCheck (s.hi + 1) hi ss

theorem chain_sound (P : Nat → Prop) (spans : List Span) :
    ∀ lo hi, chainCheck lo hi spans = true →
      (∀ s ∈ spans, ∀ n, s.lo ≤ n → n ≤ s.hi → P n) →
      ∀ n, lo ≤ n → n ≤ hi → P n := by
  induction spans with
  | nil =>
    intro lo hi hcheck hcover n hn hnhi
    simp only [chainCheck, decide_eq_true_eq] at hcheck
    omega
  | cons s ss ih =>
    intro lo hi hcheck hcover n hn hnhi
    simp only [chainCheck, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    by_cases hs : n ≤ s.hi
    · exact hcover s (by simp) n (Nat.le_trans hcheck.1 hn) hs
    · apply ih (s.hi + 1) hi hcheck.2 _ n (by omega) hnhi
      intro c hc
      exact hcover c (by simp [hc])

theorem chain_sound_map {C : Type} (P : Nat → Prop)
    (certs : List C) (endpoints : C → Span) (verify : C → Bool)
    (sound : ∀ c, verify c = true →
      ∀ n, (endpoints c).lo ≤ n → n ≤ (endpoints c).hi → P n)
    (valid : ∀ c ∈ certs, verify c = true)
    (lo hi : Nat) (hcheck : chainCheck lo hi (certs.map endpoints) = true) :
    ∀ n, lo ≤ n → n ≤ hi → P n := by
  apply chain_sound P (certs.map endpoints) lo hi hcheck
  intro s hs
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
  exact sound c (valid c hc)

theorem valid_of_get {C : Type} (certs : List C) (verify : C → Bool)
    (valid : ∀ i : Fin certs.length, verify (certs.get i) = true) :
    ∀ c ∈ certs, verify c = true := by
  intro c hc
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hc
  exact valid i

end ChurchhouseCover

namespace ChurchhouseCertificates
open OMA.S_oeis_a129011 ChurchhouseFast ChurchhouseCover

structure BoxData where
  x0 : Nat
  x1 : Nat
  y0 : Nat
  y1 : Nat
  p : Nat
  q : Nat
  t : Nat
  s : Nat
  d : Nat
  e : Nat
  ux : Nat
  uy : Nat

def makeBox (p q s ux uy : Nat) : BoxData :=
  let d := (s+p)/p
  let e := (s+q)/q
  let t := (64*(d+2)+(ux-uy)-1)/(ux-uy)
  let x0 := (27*(64*s+ux)^3+(256*p)^3-1)/(256*p)^3
  let x1 := 27*(s+1)^3/(64*p^3)-p*t
  let y0 := (27*s^3+64*q^3-1)/(64*q^3)+q*t
  let y1 := 27*(64*s+uy)^3/(256*q)^3
  { x0 := x0, x1 := x1, y0 := y0, y1 := y1,
    p := p, q := q, t := t, s := s, d := d, e := e, ux := ux, uy := uy }

def boxSpan (b : BoxData) : Span :=
  ⟨rootGuess b.x0 + rootGuess b.y0, rootGuess b.x1 + rootGuess b.y1⟩

def verifyBox (b : BoxData) : Bool := decide (
  b.x0 ≤ b.x1 ∧ b.y0 ≤ b.y1 ∧ b.q*b.t ≤ b.y0 ∧
  64*(b.d+2)+b.uy*b.t ≤ b.ux*b.t ∧
  27*(64*b.s+b.ux)^3 ≤ (256*b.p)^3*b.x0 ∧
  (256*b.q)^3*b.y1 ≤ 27*(64*b.s+b.uy)^3 ∧
  64*b.p^3*(b.x1+b.p*b.t) ≤ 27*(b.s+1)^3 ∧
  27*b.s^3 ≤ 64*b.q^3*(b.y0-b.q*b.t) ∧
  64*(b.x1+1) ≤ 27*b.d^3 ∧ 64*(b.y1+1) ≤ 27*b.e^3 ∧
  rootGuess b.x0+b.e ≤ rootGuess b.x1)

theorem a_eq_root (i : Nat) : a i = rootGuess i :=
  (Churchhouse.floor_formula i (rootGuess i)).mpr (rootGuess_spec i)

theorem box_sound (b : BoxData) (hb : verifyBox b = true)
    (N : Nat) (hlo : (boxSpan b).lo ≤ N) (hhi : N ≤ (boxSpan b).hi) :
    ∃ i j, a i+a j=N := by
  simp only [verifyBox, decide_eq_true_eq] at hb
  obtain ⟨xx, yy, ty, dd, low, high, eu, el, ex, ey, span⟩ := hb
  apply Churchhouse.box_cover_rational 64 b.x0 b.x1 b.y0 b.y1 b.p b.q
    b.t b.s b.d b.e b.ux b.uy (by decide) xx yy ty dd
    (by simpa using low) (by simpa using high) eu el ex ey
  · simpa only [a_eq_root] using span
  · simpa only [boxSpan, a_eq_root] using hlo
  · simpa only [boxSpan, a_eq_root] using hhi

inductive Cert where
  | box (p q s ux uy : Nat)
  | mask (lo hi start innerDepth outerDepth : Nat)

def endpoints : Cert → Span
  | .box p q s ux uy => boxSpan (makeBox p q s ux uy)
  | .mask lo hi _ _ _ => ⟨lo, hi⟩

def verify : Cert → Bool
  | .box p q s ux uy => verifyBox (makeBox p q s ux uy)
  | .mask lo hi start innerDepth outerDepth => decide (
      rootGuess start ≤ lo ∧
      ((bits (bits 1 start innerDepth) 0 outerDepth >>>
        (lo-rootGuess start)) % 2^(hi-lo+1)) = 2^(hi-lo+1)-1)

theorem cert_sound (c : Cert) (hc : verify c = true) (N : Nat)
    (hlo : (endpoints c).lo ≤ N) (hhi : N ≤ (endpoints c).hi) :
    ∃ i j, a i+a j=N := by
  cases c with
  | box p q s ux uy =>
    exact box_sound (makeBox p q s ux uy) hc N hlo hhi
  | mask lo hi start innerDepth outerDepth =>
    have hh := of_decide_eq_true hc
    exact mask_cover a Churchhouse.floor_formula lo hi start innerDepth outerDepth
      hh.1 hh.2 N hlo hhi

end ChurchhouseCertificates

namespace ChurchhouseCertificates

def b (n : Nat) : Cert :=
  .box (n % 8) ((n / 8) % 8) ((n / 64) % 1024)
    ((n / 65536) % 64) (n / 4194304)

def m (n : Nat) : Cert :=
  let lo := n % 2^28
  .mask lo (lo+(n/2^28)%2^18) ((n/2^46)%2^21)
    ((n/2^67)%16) (n/2^71)

set_option maxRecDepth 4096 in
def certificates : List Cert :=
[
  m 20218022405190558254753,
  b 43844873,
  b 150406409,
  m 20365644069472145884797,
  b 43779401,
  b 154600777,
  m 20365712327596916745657,
  b 43713929,
  b 158795145,
  m 20365786918932554355441,
  b 43648457,
  b 162989513,
  m 20365868547167305797586,
  b 39454217,
  b 163055113,
  m 22727134542814364540283,
  b 39454281,
  b 167183945,
  m 20366053055173912444140,
  b 39388809,
  b 167249545,
  m 22727334743062465540294,
  b 39323337,
  b 171443913,
  m 22727447122100193966670,
  b 10422346,
  b 19138634,
  b 35129097,
  b 171443977,
  m 22727567310195115071989,
  b 10487946,
  b 19007626,
  m 20218859089961215782329,
  b 35129161,
  b 175638345,
  m 22580122552375628501767,
  b 10291402,
  b 27527370,
  m 22727726624513584516682,
  b 35063689,
  b 175638409,
  m 19923933970173203621325,
  b 10357002,
  b 27592970,
  m 22727845269594259897361,
  b 35063753,
  b 175704009,
  m 22875555739774581593530,
  b 34998281,
  b 179832841,
  m 22875712240772434305706,
  b 34998345,
  b 179898441,
  m 22875879225684524830974,
  b 10160650,
  b 40438282,
  b 69077129,
  b 179898505,
  m 22728481754545507934188,
  b 10160714,
  b 44698186,
  m 22580978375857980490428,
  b 34932937,
  b 184092873,
  m 22581095471266942407859,
  b 10291850,
  b 48695946,
  m 22728716503041849705494,
  b 30738697,
  b 184092937,
  b 53021386,
  m 22876463427007814951941,
  b 30738761,
  b 188287305,
  m 22876650612584812359997,
  b 30738825,
  b 188287369,
  m 22876870727018938228037,
  b 30673353,
  b 188287433,
  m 22877102520990902531604,
  b 10161098,
  b 65604554,
  b 103090697,
  b 188353033,
  m 22729773093899917246524,
  b 10095626,
  b 65473546,
  m 19925972552737397395844,
  b 30673481,
  b 192481865,
  m 22582454995422440946050,
  b 10095690,
  b 69733450,
  m 22730099320010269670443,
  b 30608009,
  b 192481929,
  b 69864586,
  m 22877904794025633826104,
  b 30608073,
  b 192547529,
  m 22878153907015132614192,
  b 30608137,
  b 192547593,
  m 25239623409732852050717,
  b 26413897,
  b 192547657,
  m 25239931481990864995242,
  b 10096010,
  b 78187914,
  b 115870601,
  b 192547721,
  m 25240253269236947770036,
  b 10030538,
  b 78450122,
  b 39193545,
  b 196742089,
  m 22436693177499636627311,
  b 9899530,
  b 78450186,
  m 22731929753649715318754,
  b 26348553,
  b 196742153,
  b 82644554,
  m 25240984759393064542572,
  b 26348617,
  b 196742217,
  m 25241305706948613338819,
  m 22880199308182432799635,
  b 26348681,
  b 196742281,
  m 25241685495982661329843,
  b 23403795,
  b 31923475,
  m 22585473888473179086145,
  b 26348745,
  b 200936649,
  m 22733331996942583308921,
  b 23403923,
  b 31923603,
  m 22733398071355925497070,
  b 9965386,
  b 91033418,
  b 132779273,
  b 200936713,
  m 24947344839107486100519,
  b 23338515,
  b 35986963,
  m 25094937868914857307860,
  b 9899914,
  b 91033482,
  b 51907913,
  b 200936777,
  b 22810570,
  b 95162314,
  m 22586714208403926987165,
  b 23338707,
  b 36183763,
  b 30608777,
  b 200936841,
  b 95162378,
  m 22734668366486739356163,
  b 23273299,
  b 40378195,
  m 22734725436180365105449,
  b 26283465,
  b 200936905,
  m 25096246870296311482138,
  b 23273427,
  b 44441555,
  m 25243883746563129782046,
  b 26283529,
  b 201002505,
  b 44507219,
  m 25244303631725541771711,
  m 25244384555781077727686,
  b 26218057,
  b 205131337,
  m 25244791229995065016006,
  b 9900298,
  b 99488010,
  b 136973961,
  b 205131401,
  m 25097727502377597250237,
  b 9834826,
  b 103616842,
  b 64556745,
  b 205131465,
  b 103616906,
  m 25098399307901595154248,
  b 26218249,
  b 205131529,
  b 103748042,
  m 25246442713137881107106,
  b 26218313,
  b 205197129,
  m 25246941262147543183026,
  m 25247011349416744209671,
  b 23077715,
  b 53093203,
  m 24951963705156696008597,
  b 22024073,
  b 205197193,
  m 25247523775531506371423,
  b 23012307,
  b 57222099,
  m 25247630458937404835386,
  b 22024137,
  b 205197257,
  m 22149078103236739620336,
  b 23012435,
  b 57287763,
  m 25248161817611068307357,
  b 9769674,
  b 108008138,
  b 141234185,
  b 205197321,
  m 25101171840311827802279,
  b 9704202,
  b 108008202,
  b 60362825,
  b 205197385,
  b 112137034,
  b 61416851,
  m 25101982907897688381877,
  b 22024329,
  b 205197449,
  b 112137098,
  b 65545747,
  m 25250143337795966626130,
  b 26153161,
  b 209391817,
  b 65611411,
  m 25250743367041184225175,
  m 25250843783238857431558,
  b 21958921,
  b 209391881,
  m 25251428265056798304728,
  m 25251524177655112572452,
  b 22882131,
  b 65742675,
  b 38998345,
  b 209391945,
  m 25252149126761485290826,
  b 18950099,
  b 65808339,
  b 116331658,
  b 145428873,
  b 209392009,
  m 24957742880207003664655,
  b 22816851,
  b 69937235,
  b 116462794,
  b 68751817,
  b 209392073,
  b 116462858,
  m 25106269916582249812291,
  b 21959177,
  b 209392137,
  b 120591690,
  m 25254525826802195206587,
  b 18885011,
  b 74000787,
  b 21959241,
  b 209392201,
  m 25255244571220075555858,
  b 18885139,
  b 74066451,
  m 25255399386553323233131,
  b 21959305,
  b 213586569,
  b 74197651,
  m 25256132488945673974624,
  m 25256229386706406740715,
  b 21893833,
  b 213586633,
  m 25256927435297969383230,
  m 25256995974454530080439,
  b 5576266,
  b 124720714,
  b 145494793,
  b 213586697,
  m 24962653208519826791113,
  b 5576330,
  b 124786314,
  b 68817737,
  b 213586761,
  b 124851914,
  m 25111341886185752960827,
  b 21894025,
  b 213586825,
  b 124851978,
  m 27620875826454483899890,
  m 25259797927029426945475,
  b 21894089,
  b 213586889,
  m 25260561789684688659415,
  m 25260681698024499125314,
  b 18689427,
  b 82587027,
  b 51778569,
  b 213586953,
  m 25261529503629422932132,
  b 18689555,
  b 82587155,
  m 25114184148954210465498,
  b 5511114,
  b 129046474,
  b 213587017,
  m 24819799449934972944211,
  b 18689683,
  b 82652819,
  m 24967487122017912874494,
  b 5445642,
  b 129046538,
  b 145429641,
  b 213587081,
  b 90708042,
  b 129112138,
  b 64558281,
  b 217781449,
  b 129112202,
  b 86847443,
  b 34739465,
  b 217781513,
  b 133175498,
  b 39923795,
  b 86847571,
  m 25118283763527959793399,
  m 27479503244865765529572,
  b 21828937,
  b 217781577,
  b 86847699,
  m 24824099050490031934126,
  b 36063132,
  b 40322972,
  m 27480432667849374225934,
  m 24971714035896416170866,
  m 25119315724587100016853,
  b 6232459,
  b 10819979,
  m 25119395516870972003890,
  m 25119435908529861606278,
  b 21829001,
  b 217781641,
  m 25120284974139409017484,
  b 6232523,
  b 15014347,
  m 25120355351433524493909,
  m 25120407705779192752857,
  m 25120460060124861011805,
  m 25120512344101516657633,
  b 5380490,
  b 133306762,
  b 217781705,
  m 24973854794530798136956,
  m 27482630284428783392267,
  m 25121486531373983382938,
  b 5380554,
  b 133306826,
  b 141170185,
  b 217781769,
  b 133306890,
  b 64427593,
  b 217781833,
  b 137370186,
  m 25124061596050412787513,
  m 27485268551752023318840,
  b 21829257,
  b 217781897,
  b 137370250,
  m 25125109175216959146475,
  m 25125142037420490166052,
  m 27486347937590938031197,
  m 25125207691458539592086,
  b 31935452,
  b 44714972,
  m 25125258294102333049196,
  b 18494419,
  b 95171539,
  b 64493257,
  b 217781961,
  m 25126269914893217932553,
  m 25126319806332839973793,
  b 31935644,
  b 44715164,
  b 23403339,
  b 95302739,
  m 27487746661726385789056,
  b 21829385,
  b 217847561,
  b 61224147,
  b 95302867,
  m 27488875371958107227896,
  m 25127734633244767981273,
  m 25127767213973322290874,
  m 27488973043774757543579,
  b 5315402,
  b 137567050,
  b 217782089,
  b 217847625,
  m 25128859483269673887876,
  m 25128904941478144295578,
  b 5315466,
  b 137567114,
  b 136910729,
  b 217847689,
  b 137567178,
  b 60168137,
  b 217847753,
  b 137567242,
  b 99497619,
  m 27493004052706390076258,
  m 27493048877596431320964,
  b 17635337,
  b 217847817,
  b 99497747,
  m 27494231494636726449703,
  m 25133102014922187215156,
  b 6102219,
  b 27729099,
  m 25133252176952038118051,
  m 27494458921547416118992,
  b 17635401,
  b 217847881,
  b 31923467,
  m 24839324101726577393416,
  b 31805852,
  b 53105052,
  m 27495685306461336469098,
  m 24986966885614610955237,
  m 24986996159012457347423,
  m 27495773126653801903834,
  m 25134628671418019902548,
  m 25134687218213175816009,
  b 17635465,
  b 217847945,
  b 53105244,
  m 27496992557005547416282,
  m 25135870888221880352623,
  m 25135923031461316088836,
  m 27497148986723854624921,
  b 18364499,
  b 99563603,
  b 26155209,
  b 217848009,
  m 25137298098089311114123,
  b 18364627,
  b 103692499,
  b 141761866,
  b 132585737,
  b 217848073,
  b 141761930,
  b 51714377,
  b 217848137,
  b 141827530,
  m 25140627173074189893587,
  b 6037067,
  b 36118091,
  b 38934921,
  b 145825290,
  b 14753419,
  b 36183691,
  b 103758483,
  m 27503474071584159006285,
  b 17635785,
  b 222042569,
  b 103824147,
  m 25143714471964364588196,
  m 25143768444791148951278,
  m 27504996651853501180216,
  m 25143876249706960886658,
  b 17570313,
  b 222042633,
  b 61495132,
  m 25145167168852508828532,
  m 25145230148878279514038,
  m 25145293128904587070455,
  m 25145356108930357755961,
  b 5185226,
  b 145956554,
  b 209197641,
  b 222042697,
  m 24999247494554796775288,
  b 5250826,
  b 145956618,
  b 128326281,
  b 222042761,
  b 146022218,
  b 51583689,
  b 222042825,
  b 146022282,
  b 44572683,
  m 27511813195007609186225,
  b 17570569,
  b 150085578,
  b 44310603,
  m 25152125364162750595980,
  m 27513346886194137502746,
  m 27513393681409284170919,
  m 27513440476623893968181,
  b 31611612,
  b 65755868,
  m 25152382342836707097842,
  m 27513587680056933112161,
  b 17570633,
  b 222042953,
  m 27514971482857788107391,
  m 27515004767273784204282,
  m 25153863254504259014005,
  m 27515071336105507962608,
  b 31611804,
  b 65756060,
  m 25006427573274055883127,
  b 18300563,
  b 112017043,
  b 34610057,
  b 222043017,
  b 65821788,
  b 43990803,
  b 112082707,
  b 150151306,
  b 204938185,
  b 112148371,
  b 150216906,
  b 124066825,
  b 222043145,
  b 150216970,
  b 47324233,
  b 222043209,
  b 150217034,
  b 112214227,
  m 27375370224570705753893,
  b 17570953,
  b 150217098,
  b 112214355,
  m 27524673655053064129940,
  m 27524726994560882467424,
  b 31547356,
  b 70016988,
  m 27524870894694845818793,
  b 17571017,
  b 222043337,
  b 116343251,
  m 27526438142096054244282,
  m 25165298247807376712293,
  m 27526508862683952935183,
  m 25165369038764019580858,
  b 31482012,
  b 70082716,
  m 27526673945255170302071,
  m 27526704555658887645879,
  m 27526735095693860812023,
  m 27526765706097309720375,
  m 27526796246132551321974,
  m 25018077684548337464246,
  m 27526857396571241831925,
  m 25018138764618283796533,
  b 17571081,
  b 222043401,
  b 74080604,
  m 27528504172476342425039,
  m 27528546886303789916014,
  m 27528589600131505842444,
  m 27528632313959221768874,
  b 5186122,
  b 154346058,
  b 196484425,
  b 226237769,
  b 154346122,
  b 119741833,
  b 226237833,
  b 154411722,
  b 38870473,
  b 226237897,
  b 154411786,
  m 27535051357730903381863,
  m 27535105682401408648661,
  m 25173984435830206673987,
  m 29896378066245653127857,
  m 29896405158212161583592,
  b 17505801,
  b 226237961,
  m 27536936453216995763325,
  m 25028217539789329455265,
  m 25028248150193046801605,
  m 27537028284428147802345,
  m 27537058824463120971021,
  m 29898253324897012066609,
  m 27537119974901811486037,
  m 27537150585305528832377,
  m 27389607159496824948125,
  b 14238931,
  b 116475091,
  b 43064905,
  b 226238025,
  b 39601491,
  b 120472915,
  m 27539504281220619850079,
  m 25178362838819570410737,
  m 27539572679639692245122,
  m 27539606878849362660371,
  b 5186506,
  b 154477514,
  b 226238089,
  b 120538579,
  m 25180307974291296409066,
  m 27541522389079521366009,
  b 5186570,
  b 154477578,
  b 187899593,
  b 226238153,
  b 154477642,
  b 107028233,
  b 226238217,
  b 154477706,
  b 30285641,
  b 226238281,
  b 120670099,
  m 27548633866338889258834,
  m 27548692553871533555610,
  m 27548751241404177852386,
  m 27548809928936822149162,
  m 27401294572456310863986,
  b 17506185,
  b 226238345,
  b 120670227,
  m 27550740776908317198821,
  m 27550799042228496429613,
  m 27550857307548675660405,
  m 27550915572868854891197,
  m 27550973831036839832325,
  m 27551019711457775332153,
  m 27551065521510503525228,
  m 27551111331562694847392,
  b 27355612,
  b 82536924,
  b 17506249,
  b 226238409,
  m 27553166802843464022740,
  m 27553212753633412136668,
  m 27553258704423360250596,
  m 27553304655213308364524,
  b 27355804,
  b 82602652,
  m 27553496193081993697559,
  b 14174419,
  b 120670419,
  b 64430089,
  b 226238473,
  b 82602844,
  b 39733587,
  b 158672330,
  b 179445833,
  b 77669898,
  b 158672394,
  b 102703241,
  b 94709322,
  b 158672458,
  b 21831881,
  b 226238665,
  b 158672522,
  m 27563527181950568753141,
  b 14109459,
  b 124865299,
  b 47325449,
  b 226238729,
  b 69487507,
  b 124865427,
  m 27566338347413659580313,
  b 27291356,
  b 86798044,
  b 21832009,
  b 226238793,
  b 124865555,
  m 27568686489221193714552,
  m 27568731314111234988042,
  b 27291548,
  b 86863772,
  m 27568951916626250037012,
  m 27568990971279268729023,
  b 5121866,
  b 162735946,
  b 226238857,
  b 86863964,
  b 99035018,
  b 72950217,
  b 226238921,
  b 162801610,
  b 98443785,
  b 162801674,
  b 17506889,
  b 162867274,
  m 27579872029623051811294,
  m 27579925650606115316262,
  m 27579979271589178821230,
  m 27580032822203498148534,
  m 27580086438088435473150,
  m 27580131896297174350102,
  m 27580177284137169049390,
  m 27580222742345907926342,
  b 17441417,
  b 230433417,
  m 27582514375966929275886,
  m 27582567645106271892534,
  m 27582620843876870331518,
  m 27582674113016212948166,
  m 27582727306649762065678,
  m 27582772413014511618709,
  m 27582817449011053864987,
  m 29944028964472210441634,
  m 27435311106575706788965,
  b 18970717,
  b 14044947,
  b 129060627,
  b 162867402,
  b 230433481,
  m 24929100758864350014875,
  b 18970909,
  b 23492893,
  m 27437880126524292790020,
  b 14045075,
  b 129060755,
  b 162867466,
  b 230433545,
  b 74131915,
  b 162867530,
  b 166536009,
  b 162867594,
  b 85664649,
  b 162933194,
  b 129126739,
  b 51520457
]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem certificates_valid : ∀ c ∈ certificates, verify c = true := by
  intro c hc
  dsimp only [certificates] at hc
  repeat (cases hc <;> first | decide +kernel | rename_i hc)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem chain_ok :
    ChurchhouseCover.chainCheck 100001 268435456
      (certificates.map endpoints) = true := by
  decide +kernel

end ChurchhouseCertificates

theorem OMA.solution : OMA.R_oeis_a129011_R1.H1 := by
  intro N hlo hhi
  norm_num at hhi
  apply Churchhouse.probe_of_representation
  exact ChurchhouseCover.chain_sound_map
    (fun n => ∃ i j, OMA.S_oeis_a129011.a i+OMA.S_oeis_a129011.a j=n)
    ChurchhouseCertificates.certificates ChurchhouseCertificates.endpoints
    ChurchhouseCertificates.verify ChurchhouseCertificates.cert_sound
    ChurchhouseCertificates.certificates_valid 100001 268435456
    ChurchhouseCertificates.chain_ok N (by omega) hhi
