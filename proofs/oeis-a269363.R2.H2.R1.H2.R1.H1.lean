import OMAReductions.R_oeis_a269363_R2_H2_R1_H2_R1
import Mathlib

/-!
# Repeating binary blocks for multiples of Mersenne numbers

Each row specifies a,b,y for one residue class of the exponent m.
With G = 2^m and u = t*(G-1), set w = (a*G+b)/(3*t). Both u*w and
w*y split into blocks. A low block L satisfying D*L+f = s*G+e grows
by appending the fixed block s*(R-1)/D when G is multiplied by R.
The finite tests certify the block contents and the boundary digits.
The join argument follows the spaced-block proof of the common
neighbor step of this problem.
-/


namespace MerAtlas
open OMA.S_oeis_a269363

private lemma join {a b k : ℕ} (ha : IsFibbinary a) (hb : IsFibbinary b)
    (small : a < 2 ^ k) : IsFibbinary (a + 2 ^ (k+1) * b) := by
  have sm : a < 2 ^ (k+1) := small.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have low (j : ℕ) (hj : j < k+1) :
      (a + 2^(k+1)*b).testBit j = a.testBit j := by
    have e := Nat.testBit_mod_two_pow (a + 2^(k+1)*b) (k+1) j
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt sm, hj] using e.symm
  have high (j : ℕ) :
      (a + 2^(k+1)*b).testBit (j+(k+1)) = b.testBit j := by
    rw [Nat.testBit_add, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt sm, zero_add]
  intro i
  rcases lt_trichotomy i k with h|rfl|h
  · rw [low i (by omega),low (i+1) (by omega)]
    exact ha i
  · rw [low i (by omega),Nat.testBit_lt_two_pow small]
    simp
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ i by omega)
    rw [add_comm (k+1) j,show j+(k+1)+1=(j+1)+(k+1) by omega,high,high]
    exact hb j

private lemma pack {a b k : ℕ} (ha : IsFibbinary a) (hb : IsFibbinary b)
    (h : a < 2^k) (ok : 2*a < 2^k ∨ b%2=0) : IsFibbinary (a + 2^k*b) := by
  rcases ok with lt|even
  · cases k with
    | zero =>
      have : a = 0 := by norm_num at lt; omega
      simpa [this] using hb
    | succ k =>
      rw [pow_succ] at lt
      exact join ha hb (by omega)
  · have half : IsFibbinary (b/2) := by
      intro i
      have h := hb (i+1)
      rw [Nat.testBit_succ, Nat.testBit_succ b (i+1)] at h
      exact h
    rw [show 2^k*b=2^(k+1)*(b/2) by
      rw [pow_succ,mul_assoc,show 2*(b/2)=b by omega]]
    exact join ha half h

private abbrev clean (a : ℕ) : Prop := a &&& (2*a) = 0

private abbrev part (G R D s e f cap : ℕ) : Prop :=
  let L := (s*G+e-f)/D
  let c := s*(R-1)/D
  D*L+f = s*G+e ∧ D*c+s = s*R ∧
  L < G ∧ c < R ∧ clean L ∧ clean c ∧
  ((2*L<G ∧ 2*c<R) ∨ (c%2=0 ∧ cap%2=0))

private lemma repeatPart {g r D s e f cap : ℕ} (hg : 0 < g) (hr : 0 < r)
    (ok : part (2^g) (2^r) D s e f cap) (n : ℕ) :
    ∃ L : ℕ, D*L+f = s*(2^g*(2^r)^n)+e ∧ L%2=((s*2^g+e-f)/D)%2 ∧
      ∀ b : ℕ, IsFibbinary b → (b%2=cap%2 ∨
        (2*((s*2^g+e-f)/D)<2^g ∧ 2*(s*(2^r-1)/D)<2^r)) →
        IsFibbinary (L+2^g*(2^r)^n*b) := by
  let x := (s*2^g+e-f)/D
  let c := s*(2^r-1)/D
  obtain ⟨hx,hc,lx,lc,fx,fc,sep⟩ := ok
  have fx' : IsFibbinary x := OMA.R_oeis_a269363_R2.fib_of_zero_and fx
  have fc' : IsFibbinary c := OMA.R_oeis_a269363_R2.fib_of_zero_and fc
  have eg : 2 ∣ 2^g := pow_dvd_pow 2 hg
  have er : 2 ∣ 2^r := pow_dvd_pow 2 hr
  change D*x+f=s*2^g+e at hx
  change D*c+s=s*2^r at hc
  change (2*x<2^g ∧ 2*c<2^r) ∨ (c%2=0 ∧ cap%2=0) at sep
  induction n with
  | zero =>
    rw [pow_zero,mul_one]
    refine ⟨x,hx,rfl,fun b hb he => pack fx' hb lx ?_⟩
    change b%2=cap%2 ∨ (2*x<2^g ∧ 2*c<2^r) at he
    omega
  | succ n ih =>
    obtain ⟨L,hl,he,hfib⟩ := ih
    refine ⟨L+2^g*(2^r)^n*c,?_,?_,?_⟩
    · rw [pow_succ]
      linear_combination hl + 2^g*(2^r)^n * hc
    · rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left eg _) _)]
      simpa using he
    · intro b hb hpar
      change b%2=cap%2 ∨ (2*x<2^g ∧ 2*c<2^r) at hpar
      have step : IsFibbinary (c+2^r*b) := pack fc' hb lc (by omega)
      rw [pow_succ,show L+2^g*(2^r)^n*c+2^g*((2^r)^n*2^r)*b =
        L+2^g*(2^r)^n*(c+2^r*b) by ring]
      apply hfib _ step
      change (c+2^r*b)%2=cap%2 ∨ (2*x<2^g ∧ 2*c<2^r)
      rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left er _)]
      omega

private abbrev valid (t g r a b y : ℕ) : Prop :=
  let D := 3*t
  let G := 2^g
  let R := 2^r
  let s := 3-a%3
  let j := a%3
  let h := a/3
  let v := a*y%D
  let k := a*y/D
  0 < t ∧ 0 < g ∧ 0 < r ∧ 0 < y ∧ y ≤ 200000 ∧
  0 < b ∧ a+1 ≤ D*t ∧ b+D*t ≤ G ∧ R%D=1 ∧ (a*G+b)%D=0 ∧
  s+j=3 ∧ 3*h+j=a ∧ D*k+v=a*y ∧ clean h ∧ clean k ∧
  part G R 3 s 0 b ((j*G+b-(a+s))/3) ∧
  part G R 3 j b (a+s) h ∧
  part G R D v (b*y) 0 k

private abbrev goal (t m : ℕ) : Prop :=
  ∃ w y : ℕ, 0 < w ∧ w ≤ t*(2^m-1) ∧ IsFibbinary (t*(2^m-1)*w) ∧
    0 < y ∧ y ≤ 200000 ∧ IsFibbinary (w*y)

set_option maxHeartbeats 1200000 in
private theorem applyRow {t g r a b y : ℕ} (ok : valid t g r a b y) (n : ℕ) :
    goal t (g+r*n) := by
  obtain ⟨ht,hg,hr,hy,ly,hb,ha,hbg,hrm,hw,hs,hh,hk,fh,fk,p,q,l⟩ := ok
  let G := 2^g*(2^r)^n
  let D := 3*t
  have hd : 0 < D := by unfold D; omega
  have hG : 2^g ≤ G := Nat.le_mul_of_pos_right _ (by positivity)
  have pos : 0 < G := by unfold G; positivity
  have modG : G ≡ 2^g [MOD D] := by
    have e : 2^r ≡ 1 [MOD D] := by
      change 2^r % D = 1 % D
      rwa [Nat.mod_eq_of_lt (by unfold D; omega : 1 < D)]
    simpa [G] using (e.pow n).mul_left (2^g)
  have div : D ∣ a*G+b :=
    Nat.dvd_of_mod_eq_zero (Eq.trans ((modG.mul_left a).add_right b) hw)
  obtain ⟨w,ew⟩ := div
  have wp : 0 < w := by
    by_contra! h
    rw [show w=0 by omega,mul_zero] at ew
    omega
  have wl : w ≤ t*(G-1) := by
    apply Nat.le_of_mul_le_mul_left _ hd
    rw [← ew, ← mul_assoc D t (G-1), Nat.mul_sub, mul_one]
    have p1 := Nat.mul_le_mul_right G ha
    rw [add_mul,one_mul] at p1
    unfold D
    omega
  unfold goal
  rw [pow_add,pow_mul]
  refine ⟨w,y,wp,wl,?_,hy,ly,?_⟩
  · obtain ⟨x,ex,_,fx⟩ := repeatPart hg hr p n
    obtain ⟨u,eu,pu,fu⟩ := repeatPart hg hr q n
    have f := fx _ (fu _ (OMA.R_oeis_a269363_R2.fib_of_zero_and fh) (.inl rfl)) (.inl (by
      have eg : 2 ∣ 2^g := pow_dvd_pow 2 hg
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left eg _) _)]
      simpa using pu))
    let s := 3-a%3
    let j := a%3
    let h := a/3
    change 3*x+b=s*G+0 at ex
    change 3*u+(a+s)=j*G+b at eu
    change 3*h+j=a at hh
    change a*G+b=3*t*w at ew
    have eq : t*(G-1)*w = x+G*(u+G*h) := by
      have es : G-1+1=G := by omega
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
      linear_combination (G-1)*ew.symm + ex.symm + G*eu.symm + G^2*hh.symm + (a*G+b)*es
    change IsFibbinary (t*(G-1)*w)
    rwa [eq]
  · obtain ⟨v,ev,_,fv⟩ := repeatPart hg hr l n
    have f := fv _ (OMA.R_oeis_a269363_R2.fib_of_zero_and fk) (.inl rfl)
    let k := a*y/D
    let c := a*y%D
    change D*v+0=c*G+b*y at ev
    change D*k+c=a*y at hk
    have eq : w*y=v+G*k := by
      apply Nat.eq_of_mul_eq_mul_left hd
      linear_combination y*ew.symm + ev.symm + G*hk.symm
    rwa [eq]


private abbrev passes (t r : ℕ) (rows : Fin r → ℕ × ℕ × ℕ) : Prop :=
  ∀ i : Fin r, valid t (32+i.val) r (rows i).1 (rows i).2.1 (rows i).2.2

private lemma allPeriods {t r : ℕ} (hr : 0 < r) (rows : Fin r → ℕ × ℕ × ℕ)
    (pass : passes t r rows) (m : ℕ) (hm : 32 ≤ m) : goal t m := by
  let i : Fin r := ⟨(m-32)%r, Nat.mod_lt _ hr⟩
  have eq : 32+i.val+r*((m-32)/r) = m := by
    have := Nat.mod_add_div (m-32) r
    change 32+(m-32)%r+r*((m-32)/r) = m
    omega
  exact eq ▸ applyRow (pass i) ((m-32)/r)

private def row1 : Fin 2 → ℕ × ℕ × ℕ :=
  ![(2,1,3),
    (1,1,3)]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem pass1 : passes 1 2 row1 := by decide +kernel

private def row5 : Fin 4 → ℕ × ℕ × ℕ :=
  ![(32,13,75),
    (7,1,11),
    (26,1,75),
    (26,17,75)]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem pass5 : passes 5 4 row5 := by decide +kernel

private def row9 : Fin 18 → ℕ × ℕ × ℕ :=
  ![(121,65,243),
    (128,65,27),
    (104,1,135),
    (109,13,135),
    (26,1,135),
    (32,17,27),
    (128,1,27),
    (218,65,135),
    (32,1,27),
    (32,29,135),
    (8,1,27),
    (98,65,567),
    (2,1,27),
    (1,1,27),
    (128,13,135),
    (8,5,27),
    (32,13,135),
    (128,77,3591)]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem pass9 : passes 9 18 row9 := by decide +kernel

private def row13 : Fin 12 → ℕ × ℕ × ℕ :=
  ![(416,13,195),
    (13,13,195),
    (416,13,195),
    (13,13,195),
    (416,13,195),
    (13,13,195),
    (416,13,195),
    (32,17,39),
    (416,13,195),
    (13,13,195),
    (416,13,195),
    (13,13,195)]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem pass13 : passes 13 12 row13 := by decide +kernel

private def row17 : Fin 8 → ℕ × ℕ × ℕ :=
  ![(512,49,1071),
    (122,113,1071),
    (128,49,1071),
    (121,1,459),
    (392,1,1071),
    (512,497,867),
    (98,1,1071),
    (104,101,663)]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem pass17 : passes 17 8 row17 := by decide +kernel

private def row21 : Fin 6 → ℕ × ℕ × ℕ :=
  ![(488,1,567),
    (242,17,1071),
    (877,269,315),
    (218,17,315),
    (128,61,567),
    (409,1,42903)]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem pass21 : passes 21 6 row21 := by decide +kernel

private def row25 : Fin 20 → ℕ × ℕ × ℕ :=
  ![(985,65,675),
    (1664,1037,375),
    (1568,13,1575),
    (109,13,375),
    (61,29,675),
    (512,461,375),
    (205,5,15375),
    (512,269,375),
    (512,13,375),
    (488,449,6375),
    (128,13,375),
    (26,17,375),
    (32,13,375),
    (416,413,375),
    (416,1,375),
    (32,29,375),
    (104,1,375),
    (1597,61,6375),
    (26,1,375),
    (416,257,375)]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem pass25 : passes 25 20 row25 := by decide +kernel

private def row29 : Fin 28 → ℕ × ℕ × ℕ :=
  ![(2048,205,435),
    (8,5,87),
    (512,205,435),
    (416,257,435),
    (122,1,783),
    (890,113,1827),
    (1640,1,435),
    (968,5,1479),
    (410,1,435),
    (1945,1,1479),
    (512,193,7395),
    (1645,13,435),
    (1658,49,1827),
    (200,5,1131),
    (13,5,1131),
    (128,65,87),
    (1658,1,1827),
    (512,257,87),
    (1664,61,1827),
    (488,485,7395),
    (2048,829,1827),
    (872,65,435),
    (1562,1,1827),
    (218,65,435),
    (2041,1265,23751),
    (872,257,435),
    (1544,1,7395),
    (416,413,435)]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem pass29 : passes 29 28 row29 := by decide +kernel

private def row33 : Fin 30 → ℕ × ℕ × ℕ :=
  ![(1658,1,2079),
    (128,65,99),
    (2048,1,99),
    (3170,1025,2079),
    (512,1,99),
    (1645,13,495),
    (128,1,99),
    (410,257,495),
    (32,1,99),
    (109,13,495),
    (8,1,99),
    (3176,101,1287),
    (2,1,99),
    (1,1,99),
    (877,269,495),
    (32,29,495),
    (13,5,1287),
    (32,17,99),
    (512,49,2079),
    (482,257,1683),
    (986,577,891),
    (416,269,495),
    (1645,1037,495),
    (2048,1025,99),
    (1568,1,2079),
    (781,781,2079),
    (392,1,2079),
    (872,257,495),
    (968,517,1683),
    (416,257,495)]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem pass33 : passes 33 30 row33 := by decide +kernel

private def row37 : Fin 36 → ℕ × ℕ × ℕ :=
  ![(2048,205,555),
    (512,269,555),
    (512,205,555),
    (3482,257,555),
    (1664,1,555),
    (3901,2077,999),
    (416,1,555),
    (2048,1265,1887),
    (104,1,555),
    (218,17,555),
    (26,1,555),
    (2048,1037,555),
    (512,241,1887),
    (128,65,111),
    (61,29,999),
    (410,257,555),
    (3290,2113,555),
    (26,17,555),
    (386,1,9435),
    (872,257,555),
    (1928,1,1887),
    (3290,17,555),
    (2048,13,555),
    (2048,1025,111),
    (512,13,555),
    (416,257,555),
    (128,13,555),
    (986,65,999),
    (32,13,555),
    (968,65,999),
    (1640,1,555),
    (1562,1025,2331),
    (410,1,555),
    (416,413,555),
    (877,269,555),
    (1664,1613,2331)]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem pass37 : passes 37 36 row37 := by decide +kernel

private def row41 : Fin 20 → ℕ × ℕ × ℕ :=
  ![(877,269,615),
    (205,205,615),
    (1658,1,2583),
    (205,205,615),
    (1952,1,1107),
    (205,205,615),
    (488,1,1107),
    (205,205,615),
    (122,1,1107),
    (205,205,615),
    (1952,925,1107),
    (205,205,615),
    (392,1,2583),
    (205,205,615),
    (98,1,2583),
    (205,205,615),
    (2048,61,1107),
    (205,205,615),
    (512,61,1107),
    (109,13,615)]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem pass41 : passes 41 20 row41 := by decide +kernel

private def row45 : Fin 36 → ℕ × ℕ × ℕ :=
  ![(985,65,1215),
    (3865,2065,2295),
    (3890,2065,2295),
    (109,13,675),
    (968,517,2295),
    (512,461,675),
    (506,1,4995),
    (2048,1841,4995),
    (968,577,1215),
    (3170,1025,2835),
    (2048,13,675),
    (3560,1025,2835),
    (512,13,675),
    (205,205,675),
    (128,13,675),
    (1640,1025,675),
    (32,13,675),
    (3488,269,675),
    (416,1,675),
    (26,17,675),
    (104,1,675),
    (416,413,675),
    (26,1,675),
    (200,5,1755),
    (3901,29,1215),
    (4058,449,9855),
    (1754,529,675),
    (32,29,675),
    (3290,2065,675),
    (1664,1037,675),
    (1664,49,2835),
    (205,205,675),
    (1664,61,2835),
    (1640,1025,675),
    (3578,2353,4995),
    (416,257,675)]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem pass45 : passes 45 36 row45 := by decide +kernel

private def row49 : Fin 42 → ℕ × ℕ × ℕ :=
  ![(968,517,2499),
    (2048,1025,147),
    (6272,49,3087),
    (49,49,3087),
    (985,65,1323),
    (6560,6557,735),
    (3944,3649,1323),
    (1741,205,735),
    (6272,49,3087),
    (49,49,3087),
    (6272,49,3087),
    (3890,305,2499),
    (3944,2305,1323),
    (512,461,735),
    (2048,13,735),
    (410,257,735),
    (512,13,735),
    (8,5,147),
    (128,13,735),
    (242,17,2499),
    (32,13,735),
    (512,269,735),
    (128,61,1323),
    (49,49,3087),
    (61,29,1323),
    (1945,1,2499),
    (1928,1,2499),
    (218,17,735),
    (6560,13,735),
    (3872,257,1323),
    (1664,1,735),
    (32,17,147),
    (416,1,735),
    (1664,1037,735),
    (104,1,735),
    (6656,4097,735),
    (26,1,735),
    (3488,257,735),
    (3872,2077,1323),
    (872,257,735),
    (6272,49,3087),
    (512,257,147)]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem pass49 : passes 49 42 row49 := by decide +kernel

private def row53 : Fin 52 → ℕ × ℕ × ℕ :=
  ![(506,1,5883),
    (109,13,795),
    (877,269,795),
    (872,257,795),
    (3872,2065,2703),
    (1741,205,795),
    (1645,1037,795),
    (3488,1025,795),
    (7808,13,3339),
    (122,65,1431),
    (241,17,2703),
    (3290,65,795),
    (3944,2305,1431),
    (3890,305,2703),
    (6272,61,3339),
    (512,461,795),
    (3901,1853,1431),
    (1645,13,795),
    (122,49,3339),
    (416,269,795),
    (4045,1997,5883),
    (1952,1025,1431),
    (8192,781,3339),
    (3872,29,1431),
    (2048,781,3339),
    (3890,17,2703),
    (3578,2353,5883),
    (7801,3649,1431),
    (7808,577,1431),
    (6656,4109,795),
    (8192,3889,2703),
    (26,17,795),
    (3290,2113,795),
    (890,65,3339),
    (1658,1,3339),
    (32,29,795),
    (7808,1,1431),
    (8192,4097,159),
    (1952,1,1431),
    (512,269,795),
    (488,1,1431),
    (6554,4097,795),
    (122,1,1431),
    (242,17,2703),
    (8192,829,3339),
    (872,65,795),
    (2048,829,3339),
    (218,65,795),
    (7778,1,2703),
    (416,413,795),
    (6637,6605,3975),
    (32,17,159)]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem pass53 : passes 53 52 row53 := by decide +kernel

private def row57 : Fin 18 → ℕ × ℕ × ℕ :=
  ![(8192,1,171),
    (6554,4097,855),
    (2048,1,171),
    (512,257,171),
    (512,1,171),
    (6656,4301,855),
    (128,1,171),
    (1945,1,2907),
    (32,1,171),
    (1741,205,855),
    (8,1,171),
    (2048,1025,171),
    (2,1,171),
    (1,1,171),
    (8192,3901,1539),
    (218,17,855),
    (3872,2077,1539),
    (512,497,2907)]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem pass57 : passes 57 18 row57 := by decide +kernel

private def row61 : Fin 60 → ℕ × ℕ × ℕ :=
  ![(7808,61,1647),
    (8192,4109,915),
    (8192,3277,915),
    (3488,413,915),
    (7808,61,1647),
    (61,61,1647),
    (7802,3649,1647),
    (1645,13,915),
    (3290,2065,915),
    (61,61,1647),
    (7801,7745,1647),
    (61,61,1647),
    (3290,2113,915),
    (3290,17,915),
    (7808,61,1647),
    (61,61,1647),
    (968,577,1647),
    (8,5,183),
    (3944,3649,1647),
    (61,61,1647),
    (7808,61,1647),
    (410,257,915),
    (7808,61,1647),
    (3488,257,915),
    (7808,61,1647),
    (2048,1025,183),
    (986,577,1647),
    (3488,269,915),
    (7808,61,1647),
    (512,257,183),
    (121,65,1647),
    (61,61,1647),
    (7808,61,1647),
    (416,413,915),
    (7808,61,1647),
    (61,61,1647),
    (7808,61,1647),
    (512,461,915),
    (7808,61,1647),
    (61,61,1647),
    (6554,1,915),
    (61,61,1647),
    (7808,61,1647),
    (61,61,1647),
    (7016,2113,915),
    (61,61,1647),
    (7808,61,1647),
    (872,65,915),
    (985,65,1647),
    (218,65,915),
    (7808,61,1647),
    (61,61,1647),
    (7808,61,1647),
    (128,65,183),
    (1754,529,915),
    (61,61,1647),
    (7808,61,1647),
    (416,269,915),
    (7808,61,1647),
    (61,61,1647)]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem pass61 : passes 61 60 row61 := by decide +kernel

private def row65 : Fin 12 → ℕ × ℕ × ℕ :=
  ![(6649,6641,4875),
    (8096,4253,7995),
    (1945,1025,3315),
    (1952,1949,1755),
    (7808,577,1755),
    (3578,449,16575),
    (7802,577,1755),
    (3872,29,1755),
    (8072,133,6435),
    (2017,1,6435),
    (6176,1,16575),
    (3890,305,3315)]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem pass65 : passes 65 12 row65 := by decide +kernel

theorem solve : OMA.R_oeis_a269363_R2_H2_R1_H2_R1.H1 := by
  intro t m ht lt hm
  have cases : t=1 ∨ t=5 ∨ t=9 ∨ t=13 ∨ t=17 ∨ t=21 ∨ t=25 ∨ t=29 ∨ t=33 ∨ t=37 ∨ t=41 ∨ t=45 ∨ t=49 ∨ t=53 ∨ t=57 ∨ t=61 ∨ t=65 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact allPeriods (by decide : 0 < 2) row1 pass1 m hm
  · exact allPeriods (by decide : 0 < 4) row5 pass5 m hm
  · exact allPeriods (by decide : 0 < 18) row9 pass9 m hm
  · exact allPeriods (by decide : 0 < 12) row13 pass13 m hm
  · exact allPeriods (by decide : 0 < 8) row17 pass17 m hm
  · exact allPeriods (by decide : 0 < 6) row21 pass21 m hm
  · exact allPeriods (by decide : 0 < 20) row25 pass25 m hm
  · exact allPeriods (by decide : 0 < 28) row29 pass29 m hm
  · exact allPeriods (by decide : 0 < 30) row33 pass33 m hm
  · exact allPeriods (by decide : 0 < 36) row37 pass37 m hm
  · exact allPeriods (by decide : 0 < 20) row41 pass41 m hm
  · exact allPeriods (by decide : 0 < 36) row45 pass45 m hm
  · exact allPeriods (by decide : 0 < 42) row49 pass49 m hm
  · exact allPeriods (by decide : 0 < 52) row53 pass53 m hm
  · exact allPeriods (by decide : 0 < 18) row57 pass57 m hm
  · exact allPeriods (by decide : 0 < 60) row61 pass61 m hm
  · exact allPeriods (by decide : 0 < 12) row65 pass65 m hm

end MerAtlas

theorem OMA.solution : OMA.R_oeis_a269363_R2_H2_R1_H2_R1.H1 := MerAtlas.solve
