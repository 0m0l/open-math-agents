import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R2_H2_R1_H1_R1
import Mathlib

-- Step BealConjecture.beal_conjecture.R1.H2.R2.H2.R1.H1.R1.H1 (hypothesis H1 of reduction BealConjecture.beal_conjecture.R1.H2.R2.H2.R1.H1.R1)
-- Credit: @sturdy4days (cyclotomic division and 2-adic determinant proof)
-- Credit: @maz777 (parent reduction, PR #38826)
-- Credit: @njridings (the existing split of this step at BealConjecture.beal_conjecture.R1.H2.R2.H2.R1.H1.R1.H1.R1)
-- Apache-2.0

/-!
# Primitive quartic sums at powers of one prime

Suppose s⁴+t⁴ = qᵉ and a⁴+b⁴ = (s⁴+t⁴)ᵖ with both pairs coprime
and p odd, p > 1. Write s odd and t = 2y. A signed permutation of
a and b makes at ≡ bs modulo q. Work in ℤ[z] with z⁴ = −1.

Multiplying the cofactor of a+bz by t³ and substituting tz = −s
produces a scalar prime to q. Bézout then shows that G = (s+tz)ᵖ
divides a+bz. The quotient has norm one. Its ratio to its complex
conjugate is a signed power of z, and parity leaves just 1 or z².
The resulting equation in a and b forces one of two minors to vanish.

For the first minor, expand (s+tz)^(p−1). For the second, multiply G
by s⁴+t⁴ to use the expansion of (s+tz)^(p+1). Repeated squaring in
the basis 1, yz, y²z², y³z³ keeps track of the exact power of two in
the z² coefficient. After removing a nonzero factor, each minor is odd.

This argument treats both branches of the split by @njridings directly.
In the base-17 branch, a separate route using the classification by
E. V. Flynn and J. L. Wetherell, “Covering collections and a challenge
problem of Serre”, https://doi.org/10.4064/aa98-2-9, is recorded in the
parent reduction. For p ≡ 1 modulo 4 it sets Z = 17^((p−1)/4) in
X⁴ + Y⁴ = 17Z⁴. The proof below requires no such classification.
-/

namespace QuarticPrimePower

/-- The four coefficients in the basis 1, z, z², z³ with z⁴ = −1. -/
structure C where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq

private lemma ccExt_iff (x y : C) :
    x = y ↔ x.a = y.a ∧ x.b = y.b ∧ x.c = y.c ∧ x.d = y.d := by
  cases x
  cases y
  simp

private lemma ccExt {x y : C} (ha : x.a = y.a) (hb : x.b = y.b)
    (hc : x.c = y.c) (hd : x.d = y.d) : x = y :=
  (ccExt_iff x y).mpr ⟨ha,hb,hc,hd⟩

instance : Add C := ⟨fun x y ↦ ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩⟩
instance : Neg C := ⟨fun x ↦ ⟨-x.a,-x.b,-x.c,-x.d⟩⟩
instance : Mul C := ⟨fun x y ↦
  ⟨x.a*y.a-x.b*y.d-x.c*y.c-x.d*y.b,
   x.a*y.b+x.b*y.a-x.c*y.d-x.d*y.c,
   x.a*y.c+x.b*y.b+x.c*y.a-x.d*y.d,
   x.a*y.d+x.b*y.c+x.c*y.b+x.d*y.a⟩⟩
instance : Zero C := ⟨⟨0,0,0,0⟩⟩
instance : One C := ⟨⟨1,0,0,0⟩⟩
def sc (t : ℤ) : C := ⟨t,0,0,0⟩

private lemma ccAdd (x y : C) : x + y = ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩ := rfl
private lemma ccNeg (x : C) : -x = ⟨-x.a,-x.b,-x.c,-x.d⟩ := rfl
private lemma ccOne : (1 : C) = ⟨1,0,0,0⟩ := rfl
private lemma ccZero : (0 : C) = ⟨0,0,0,0⟩ := rfl
private lemma ccMul (x y : C) : x*y =
  ⟨x.a*y.a-x.b*y.d-x.c*y.c-x.d*y.b,
   x.a*y.b+x.b*y.a-x.c*y.d-x.d*y.c,
   x.a*y.c+x.b*y.b+x.c*y.a-x.d*y.d,
   x.a*y.d+x.b*y.c+x.c*y.b+x.d*y.a⟩ := rfl

instance : CommRing C where
  add_assoc := by intros; apply ccExt <;> simp [ccAdd, add_assoc]
  zero_add := by intros; apply ccExt <;> simp [ccAdd, ccZero]
  add_zero := by intros; apply ccExt <;> simp [ccAdd, ccZero]
  add_comm := by intros; apply ccExt <;> simp [ccAdd, add_comm]
  neg_add_cancel := by intros; apply ccExt <;> simp [ccAdd, ccNeg, ccZero]
  mul_assoc := by intros; apply ccExt <;> simp only [ccMul] <;> ring
  mul_comm := by intros; apply ccExt <;> simp only [ccMul] <;> ring
  one_mul := by intros; apply ccExt <;> simp [ccMul, ccOne]
  mul_one := by intros; apply ccExt <;> simp [ccMul, ccOne]
  zero_mul := by intros; apply ccExt <;> simp [ccMul, ccZero]
  mul_zero := by intros; apply ccExt <;> simp [ccMul, ccZero]
  left_distrib := by intros; apply ccExt <;> simp only [ccMul, ccAdd] <;> ring
  right_distrib := by intros; apply ccExt <;> simp only [ccMul, ccAdd] <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  natCast n := sc n
  natCast_zero := rfl
  natCast_succ := by intro n; apply ccExt <;> simp [sc, ccAdd, ccOne]
  intCast n := sc n
  intCast_ofNat := by intros; rfl
  intCast_negSucc := by intro n; change sc _ = -sc (↑(n+1):ℤ); apply ccExt <;> simp [sc,ccNeg]; omega

private def bar (x : C) : C := ⟨x.a,-x.d,-x.c,-x.b⟩
private def norm (x : C) : ℤ := (x.a^2+x.b^2+x.c^2+x.d^2)^2 -
  2 * (x.a * (x.b-x.d) + x.c * (x.b+x.d))^2

private lemma bar_mul (x y : C) : bar (x*y) = bar x * bar y := by
  apply ccExt <;> simp only [bar, ccMul] <;> ring

private def line (a b : ℤ) : C := ⟨a,b,0,0⟩
private def adj (a b : ℤ) : C := ⟨a^3,-a^2*b,a*b^2,-b^3⟩

private lemma line_adj (a b : ℤ) : line a b * adj a b = sc (a^4 + b^4) := by
  apply ccExt <;> simp only [line,adj,sc,ccMul] <;> ring

private lemma norm_line (s t : ℤ) (x : C) : norm (line s t*x) = (s^4+t^4) * norm x := by
  simp only [norm,line,ccMul]
  ring

private lemma norm_line_pow (s t : ℤ) (x : C) (p : ℕ) :
    norm (line s t ^ p * x) = (s^4+t^4)^p * norm x := by
  induction p with
  | zero => simp
  | succ p ih => rw [pow_succ',mul_assoc,norm_line,ih,pow_succ' (s^4+t^4) p,mul_assoc]

private lemma sc_pow (x : ℤ) (n : ℕ) : sc (x^n) = sc x ^ n := by
  change (((x^n) : ℤ) : C) = (x:C)^n
  exact Int.cast_pow _ _

/- Multiplying the cofactor of a+bz by t³ lets us substitute tz = −s
   modulo s+tz. The resulting scalar is a unit modulo q, hence modulo qᵉ. -/
private lemma line_coprime (a b s t q : ℤ) (e : ℕ)
    (pr : Prime q) (odd : ¬q ∣ 2) (ha : ¬q ∣ a) (ht : ¬q ∣ t)
    (hl : q ∣ a*t - b*s) (hs : s^4+t^4 = q^e) :
    IsCoprime (line s t) (adj a b) := by
  let c := (a*t)^3 + (a*t)^2*(b*s) + (a*t)*(b*s)^2 + (b*s)^3
  have hp : IsCoprime q c := by
    apply pr.irreducible.coprime_iff_not_dvd.mpr
    intro hc
    have hd : q ∣ 2*2*(a*t)^3 := by
      have he : 2*2*(a*t)^3 = c + (a*t-b*s)*(3*(a*t)^2+2*(a*t)*(b*s)+(b*s)^2) := by
        unfold c
        ring
      rw [he]
      exact dvd_add hc (dvd_mul_of_dvd_left hl _)
    have hn : ¬ q ∣ 2*2 := fun h => (pr.dvd_or_dvd h).elim odd odd
    exact (pr.dvd_or_dvd (pr.dvd_of_dvd_pow ((pr.dvd_or_dvd hd).resolve_left hn))).elim ha ht
  have hs' : IsCoprime (sc (s^4+t^4)) (sc c) := by
    rw [hs]
    exact (hp.pow_left (m := e)).intCast
  have hf : IsCoprime (line s t) (sc c) :=
    hs'.of_isCoprime_of_dvd_left ⟨adj s t, (line_adj s t).symm⟩
  let v : C := ⟨b*((a*t)^2+(a*t)*(b*s)+(b*s)^2),-b^2*t*(a*t+b*s),b^3*t^2,0⟩
  have he : sc c = sc (t^3)*adj a b + line s t*v := by
    apply ccExt <;> simp only [c,sc,adj,line,v,ccMul,ccAdd] <;> ring
  rw [he] at hf
  exact hf.of_add_mul_left_right.of_mul_right_right

private lemma get_factor (a b s t q : ℤ) (p e : ℕ)
    (pr : Prime q) (odd : ¬q ∣ 2) (ha : ¬q ∣ a) (ht : ¬q ∣ t)
    (hl : q ∣ a*t - b*s) (hs : s^4+t^4 = q^e)
    (h : a^4+b^4 = (s^4+t^4)^p) :
    ∃ x : C, line a b = line s t ^ p * x ∧ norm x = 1 := by
  have hc := line_coprime a b s t q e pr odd ha ht hl hs
  have hd : line s t ^ p ∣ line a b := by
    apply hc.pow_left.dvd_of_dvd_mul_right
    rw [line_adj,h,sc_pow]
    exact pow_dvd_pow_of_dvd ⟨adj s t, (line_adj s t).symm⟩ p
  obtain ⟨x,hx⟩ := hd
  refine ⟨x,hx,?_⟩
  have hn : norm (line a b) = (s^4+t^4)^p := by rw [← h]; unfold norm line; ring
  rw [hx,norm_line_pow] at hn
  exact mul_left_cancel₀ (show (s^4+t^4)^p ≠ 0 by rw [hs]; exact pow_ne_zero _ (pow_ne_zero _ pr.ne_zero))
    (hn.trans (mul_one _).symm)

/- The relative norm to the real quadratic subfield is x * bar x.
   Its conjugate in that subfield supplies an integral inverse when norm x = 1. -/
private def co (x : C) : C :=
  let v := x.a*(x.b-x.d) + x.c*(x.b+x.d)
  ⟨x.a^2+x.b^2+x.c^2+x.d^2,-v,0,v⟩

private lemma norm_identity (x : C) : x * bar x * co x = sc (norm x) := by
  apply ccExt <;> simp only [ccMul,bar,co,norm,sc] <;> ring

private lemma phase_of_norm (x : C) (h : norm x = 1) :
    ∃ t : C, t * bar t = 1 ∧ x = t * bar x := by
  have h0 : x * bar x * co x = 1 := by rw [norm_identity,h]; rfl
  refine ⟨x*x*co x, ?_, ?_⟩
  · have hc : bar (co x) = co x := by apply ccExt <;> simp [co,bar]
    rw [bar_mul,bar_mul,hc]
    calc
      _ = (x * bar x * co x)^2 := by ring
      _ = 1 := by rw [h0,one_pow]
  · calc
      x = x * (x * bar x * co x) := by rw [h0,mul_one]
      _ = _ := by ring

private lemma sq_abs_of_le {n : ℤ} (h : n^2 ≤ 1) : n^2 = |n| := by
  have hl : -1 ≤ n := by nlinarith
  have hu : n ≤ 1 := by nlinarith
  interval_cases n <;> norm_num

private lemma phase_cases (t : C) (h : t*bar t = 1) :
    t = 1 ∨ t = ⟨-1,0,0,0⟩ ∨ t = ⟨0,1,0,0⟩ ∨ t = ⟨0,-1,0,0⟩ ∨
    t = ⟨0,0,1,0⟩ ∨ t = ⟨0,0,-1,0⟩ ∨ t = ⟨0,0,0,1⟩ ∨ t = ⟨0,0,0,-1⟩ := by
  have h0 : t.a^2 + t.b^2 + t.c^2 + t.d^2 = 1 := by
    have ha := congrArg C.a h
    simp only [ccMul,bar,ccOne] at ha
    linear_combination ha
  rw [sq_abs_of_le (n := t.a) (by nlinarith [sq_nonneg t.b,sq_nonneg t.c,sq_nonneg t.d]),
      sq_abs_of_le (n := t.b) (by nlinarith [sq_nonneg t.c,sq_nonneg t.d,abs_nonneg t.a]),
      sq_abs_of_le (n := t.c) (by nlinarith [sq_nonneg t.d,abs_nonneg t.a,abs_nonneg t.b]),
      sq_abs_of_le (n := t.d) (by nlinarith [abs_nonneg t.a,abs_nonneg t.b,abs_nonneg t.c])] at h0
  simp only [ccOne,ccExt_iff]
  simp only [abs_eq_max_neg] at h0
  by_cases ha : t.a = 0
  · right; right
    by_cases hb : t.b = 0
    · right; right
      by_cases hc : t.c = 0
      · right; right; omega
      · rcases lt_or_gt_of_ne hc with h|h
        · right; left; omega
        · left; omega
    · rcases lt_or_gt_of_ne hb with h|h
      · right; left; omega
      · left; omega
  · rcases lt_or_gt_of_ne ha with h|h
    · right; left; omega
    · left; omega

/- Scaling the basis by 1,y,y²,y³ records the powers of y even when
   y is even. We will take the two input coordinates to be s and 2y. -/
private def wt (y : ℤ) (u : C) : C := ⟨u.a,y*u.b,y^2*u.c,y^3*u.d⟩

private def prod (y : ℤ) (u v : C) : C :=
  ⟨u.a*v.a-y^4*(u.b*v.d+u.c*v.c+u.d*v.b),
   u.a*v.b+u.b*v.a-y^4*(u.c*v.d+u.d*v.c),
   u.a*v.c+u.b*v.b+u.c*v.a-y^4*u.d*v.d,
   u.a*v.d+u.b*v.c+u.c*v.b+u.d*v.a⟩

private lemma wt_prod (y : ℤ) (u v : C) : wt y (prod y u v) = wt y u * wt y v := by
  apply ccExt <;> simp only [wt,prod,ccMul] <;> ring

private lemma wt_add (y : ℤ) (u v : C) : wt y (u+v) = wt y u + wt y v := by
  apply ccExt <;> simp only [wt,ccAdd] <;> ring

private lemma wt_scale (y r : ℤ) (u : C) : wt y ((r:C)*u) = (r:C)*wt y u := by
  change wt y (sc r*u) = sc r * wt y u
  apply ccExt <;> simp only [wt,sc,ccMul] <;> ring

private lemma scale_c (r : ℤ) (u : C) : ((r:C)*u).c = r*u.c := by
  change (sc r*u).c = _
  simp [sc,ccMul]

private def step (s : ℤ) : C := ⟨0,s,1,0⟩

private lemma line_sq (s y : ℤ) :
    line s (2*y)^2 = ((s^2:ℤ):C) + ((4:ℤ):C)*wt y (step s) := by
  change line s (2*y)^2 = sc (s^2) + sc 4 * wt y (step s)
  apply ccExt <;> simp only [line,step,wt,sc,sq,ccMul,ccAdd] <;> ring

private def block (y r k : ℤ) (u : C) : C :=
  (r:C) + ((4*k:ℤ):C)*wt y u

private lemma sq_block (y r k : ℤ) (u : C) (hr : Odd r) (hu : Odd u.c) :
    ∃ w : C, Odd w.c ∧ block y r k u ^ 2 = block y (r^2) (2*k) w := by
  refine ⟨(r:C)*u + ((2*k:ℤ):C) * prod y u u, ?_, ?_⟩
  · rw [ccAdd]
    change Odd (((r:C)*u).c + (((2*k:ℤ):C)*prod y u u).c)
    rw [scale_c,scale_c,mul_assoc]
    exact (hr.mul hu).add_even (even_two_mul _)
  · unfold block
    rw [wt_add,wt_scale,wt_scale,wt_prod]
    push_cast
    ring

private lemma odd_block (y s r k : ℤ) (w : C) (hr : Odd r) :
    ∃ v : C, Odd v.c ∧ block y r (2*k) w * line s (2*y)^2 = block y (r*s^2) 1 v := by
  let t := ((s^2:ℤ):C)*w + ((4:ℤ):C) * prod y w (step s)
  refine ⟨(r:C)*step s + ((2*k:ℤ):C)*t, ?_, ?_⟩
  · rw [ccAdd]
    change Odd (((r:C)*step s).c + (((2*k:ℤ):C)*t).c)
    rw [scale_c,scale_c,mul_assoc]
    change Odd (r*1 + 2*(k*t.c))
    rw [mul_one]
    exact hr.add_even (even_two_mul _)
  · unfold block t
    rw [line_sq,wt_add,wt_scale,wt_scale,wt_add,wt_scale,wt_scale,wt_prod]
    push_cast
    ring

/-- After removing a scalar part, the z² coefficient detects the exact
power of two in every positive even power of s+2yz. -/
private lemma even_power (y s : ℤ) (hs : Odd s) (n : ℕ) :
    ∃ (r k : ℤ) (u : C), Odd r ∧ Odd u.c ∧ (0 < n → k ≠ 0) ∧
      line s (2*y)^(2*n) = block y r k u := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      exact ⟨1,0,step s,by decide,show Odd (1:ℤ) by decide,by omega,by simp [block]⟩
    let m := n / 2
    obtain ⟨r,k,u,hr,hu,hk,hg⟩ := ih m (by unfold m; omega)
    obtain ⟨w,hw,hw'⟩ := sq_block y r k u hr hu
    rw [← hg,← pow_mul] at hw'
    rcases (show n = 2*m ∨ n = 2*m+1 by unfold m; omega) with he|he
    · refine ⟨r^2,2*k,w,hr.pow,hw,fun _ => mul_ne_zero (by decide) (hk (by omega)),?_⟩
      rw [show 2*n = 2*m*2 by omega,hw']
    · obtain ⟨v,hv,hv'⟩ := odd_block y s (r^2) k w hr.pow
      refine ⟨r^2*s^2,1,v,hr.pow.mul hs.pow,hv,by simp,?_⟩
      rw [show 2*n = 2*m*2+2 by omega,pow_add,hw',hv']

private lemma odd_pow_line (s y : ℤ) (hs : Odd s) (p : ℕ) :
    ∃ w : C, line s (2*y)^p = 1 + (2:C)*w := by
  obtain ⟨k,hk⟩ := hs.exists_bit1
  have h : line s (2*y) = 1 + (2:C)*line k y := by
    rw [hk]
    apply ccExt <;> simp only [line,show (2:C) = sc 2 by rfl,sc,ccMul,ccOne,ccAdd] <;> ring
  induction p with
  | zero => exact ⟨0, by simp⟩
  | succ p ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨v+line k y+2*v*line k y,?_⟩
    rw [pow_succ,hv,h]
    ring

private lemma bar_two (u : C) : bar (1 + (2:C)*u) = 1 + 2 * bar u := by
  apply ccExt <;> simp only [bar,show (2:C) = sc 2 by rfl,sc,ccMul,ccOne,ccAdd] <;> ring

private lemma reduce_phase (a b : ℤ) (g t : C)
    (ho : Odd (a+b)) (hg : ∃ v : C, g = 1+2*v) (ht : t*bar t = 1)
    (he : line a b * bar g = t * bar (line a b) * g) : t = 1 ∨ t = ⟨0,0,1,0⟩ := by
  let l := line a b * bar g
  have eq : l = t * bar l := by
    unfold l
    rw [bar_mul,show bar (bar g) = g by apply ccExt <;> simp [bar],← mul_assoc]
    exact he
  obtain ⟨v,hv⟩ := hg
  have hL : l = line a b + 2 * (line a b * bar v) := by
    unfold l
    rw [hv,bar_two]
    ring
  have hl : Odd (l.a+l.b) ∧ 2 ∣ l.c ∧ 2 ∣ l.d := by
    generalize line a b * bar v = w at hL
    rw [hL]
    simp only [line,ccAdd,show (2:C) = sc 2 by rfl,sc,ccMul]
    rw [Int.odd_iff] at ho ⊢
    omega
  rw [Int.odd_iff] at hl
  rcases phase_cases t ht with h|h|h|h|h|h|h|h
  · exact Or.inl h
  all_goals try exact Or.inr h
  all_goals
    rw [h] at eq
    simp [ccExt_iff,ccMul,bar] at eq
    omega

private def first (g : C) : ℤ := (g.b+g.d)*g.d + (g.a-g.c)*g.c
private def second (g : C) : ℤ := (g.a+g.c)*g.c - (g.b+g.d)*g.b

private lemma minor_zero (a b : ℤ) (g x : C) (ha : a ≠ 0) (hb : b ≠ 0)
    (ho : Odd (a+b)) (hg : ∃ v : C, g = 1+2*v) (hx : line a b = g*x) (hu : norm x = 1) :
    first g = 0 ∨ second g = 0 := by
  obtain ⟨t,h1,h2⟩ := phase_of_norm x hu
  have eq : line a b * bar g = t * bar (line a b) * g := by
    rw [hx,bar_mul]
    calc
      _ = g * (t * bar x) * bar g := congrArg (fun r => g*r*bar g) h2
      _ = _ := by ring
  rcases reduce_phase a b g t ho hg h1 eq with ht|ht
  · left
    rw [ht,one_mul] at eq
    have hB := congrArg C.b eq
    have hC := congrArg C.c eq
    simp only [line,bar,ccMul] at hB hC
    apply mul_left_cancel₀ (show 2*a ≠ 0 by omega)
    unfold first
    linear_combination (-2*g.d)*hB - (g.a-g.c)*hC
  · right
    rw [ht] at eq
    have hA := congrArg C.a eq
    have hD := congrArg C.d eq
    simp only [line,bar,ccMul] at hA hD
    apply mul_left_cancel₀ (show 2*b ≠ 0 by omega)
    unfold second
    linear_combination (-2*g.b)*hA - (g.a+g.c)*hD

/- Each determinant factors as 4ky² times an odd integer. For the second
   one, multiply through by the norm of s+2yz before using the expansion. -/
private lemma odd_ne {x : ℤ} (h : Odd x) : x ≠ 0 := by rw [Int.odd_iff] at h; omega

private lemma first_ne (s y r k : ℤ) (w : C) (hs : Odd s) (hy : y ≠ 0) (hr : Odd r)
    (hk : k ≠ 0) (hw : Odd w.c) :
    first (sc r * line s (2*y) + sc (4*k)*wt y w) ≠ 0 := by
  let j := r*y^2*w.d + 2*k*(y^2*(w.b+y^2*w.d)*w.d + (w.a-y^2*w.c)*w.c)
  have he : first (sc r * line s (2*y) + sc (4*k)*wt y w) =
      4*k*y^2 * (r*s*w.c + 2*j) := by
    simp only [first,line,sc,ccMul,ccAdd,wt,j]
    ring
  rw [he]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) hk) (pow_ne_zero _ hy))
    (odd_ne (((hr.mul hs).mul hw).add_even (even_two_mul j)))

private lemma second_ne (s y r k : ℤ) (w : C) (hs : Odd s) (hy : y ≠ 0) (hr : Odd r)
    (hk : k ≠ 0) (hw : Odd w.c) :
    second (sc r * adj s (2*y) + sc (4*k)*wt y w) ≠ 0 := by
  let j := 2*r*s*w.a + 4*r*s*y^2*w.c + 2*r*s^2*w.b + y^2*(4*r*w.b+r*s^2*w.d) +
    2*k*((w.a+y^2*w.c)*w.c - (w.b+y^2*w.d)*w.b)
  have he : second (sc r * adj s (2*y) + sc (4*k)*wt y w) =
      4*k*y^2 * (r*s^3*w.c + 2*j) := by
    simp only [second,adj,sc,ccMul,ccAdd,wt,j]
    ring
  rw [he]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) hk) (pow_ne_zero _ hy))
    (odd_ne (((hr.mul hs.pow).mul hw).add_even (even_two_mul j)))

private lemma first_power (s y : ℤ) (p : ℕ) (hs : Odd s) (hy : y ≠ 0)
    (hp : 1 < p) (ho : p%2 = 1) : first (line s (2*y)^p) ≠ 0 := by
  obtain ⟨r,k,u,hr,hu,hk,he⟩ := even_power y s hs (p/2)
  let w := prod y u ⟨s,2,0,0⟩
  have hw : Odd w.c := by
    rw [show w.c = u.c*s + 2*u.b by simp only [w,prod]; ring]
    exact (hu.mul hs).add_even (even_two_mul _)
  have hmul : wt y w = wt y u * line s (2*y) := by
    unfold w
    rw [wt_prod]
    congr 1
    apply ccExt <;> simp [wt,line,mul_comm]
  have hg : line s (2*y)^p = sc r * line s (2*y) + sc (4*k)*wt y w := by
    rw [show p = 2*(p/2)+1 by omega,pow_succ,he,hmul]
    change (sc r + sc (4*k)*wt y u) * _ = _
    ring
  rw [hg]
  exact first_ne s y r k w hs hy hr (hk (by omega)) hw

private lemma second_power (s y : ℤ) (p : ℕ) (hs : Odd s) (hy : y ≠ 0)
    (hp : 1 < p) (ho : p%2 = 1) : second (line s (2*y)^p) ≠ 0 := by
  obtain ⟨r,k,u,hr,hu,hk,he⟩ := even_power y s hs ((p+1)/2)
  let w := prod y u ⟨s^3,-2*s^2,4*s,-8⟩
  have hw : Odd w.c := by
    rw [show w.c = u.c*s^3 + 2*(2*s*u.a-s^2*u.b+4*y^4*u.d) by simp only [w,prod]; ring]
    exact (hu.mul hs.pow).add_even (even_two_mul _)
  have hmul : wt y w = wt y u * adj s (2*y) := by
    unfold w
    rw [wt_prod]
    congr 1
    apply ccExt <;> simp only [wt,adj] <;> ring
  have hg : line s (2*y)^p * sc (s^4+(2*y)^4) =
      sc r * adj s (2*y) + sc (4*k)*wt y w := by
    rw [← line_adj,← mul_assoc,← pow_succ,show p+1 = 2*((p+1)/2) by omega,he,hmul]
    change (sc r + sc (4*k)*wt y u) * _ = _
    ring
  have hmul' (g : C) (z : ℤ) : second (g * sc z) = z^2 * second g := by
    simp only [second,ccMul,sc]
    ring
  intro h
  apply second_ne s y r k w hs hy hr (hk (by omega)) hw
  rw [← hg,hmul',h,mul_zero]

private lemma aligned (a b s t q : ℤ) (p e : ℕ)
    (pr : Prime q) (odd : ¬q ∣ 2) (ha : ¬q ∣ a) (hb : ¬q ∣ b) (ht : ¬q ∣ t)
    (ho : Odd (a+b)) (hs : Odd s) (he : 2 ∣ t) (hp : 1 < p) (hop : p%2 = 1)
    (hl : q ∣ a*t - b*s) (hN : s^4+t^4 = q^e) :
    a^4+b^4 ≠ (s^4+t^4)^p := by
  obtain ⟨y,hy⟩ := he
  subst t
  have hy : y ≠ 0 := by intro h; apply ht; rw [h,mul_zero]; exact dvd_zero _
  have ha' : a ≠ 0 := fun h => ha (h ▸ dvd_zero _)
  have hb' : b ≠ 0 := fun h => hb (h ▸ dvd_zero _)
  intro h
  obtain ⟨x,hx,hu⟩ := get_factor a b s (2*y) q p e pr odd ha ht hl hN h
  exact (minor_zero a b _ x ha' hb' ho (odd_pow_line s y hs p) hx hu).elim
    (first_power s y p hs hy hp hop) (second_power s y p hs hy hp hop)

private lemma orient (a b s t q : ℤ) (p e : ℕ)
    (pr : Prime q) (odd : ¬q ∣ 2) (ha : ¬q ∣ a) (hb : ¬q ∣ b) (ht : ¬q ∣ t)
    (ho : Odd (a+b)) (hs : Odd s) (he : 2 ∣ t) (hp : 1 < p) (hop : p%2 = 1)
    (he' : 0 < e) (hN : s^4+t^4 = q^e) :
    a^4+b^4 ≠ (s^4+t^4)^p := by
  intro h
  have hd : q ∣ s^4+t^4 := hN.symm ▸ dvd_pow_self q he'.ne'
  have hd' : q ∣ a^4+b^4 := h.symm ▸ dvd_pow hd (show p ≠ 0 by omega)
  have hm : q ∣ (a*t-b*s)*(a*t+b*s)*((a*s-b*t)*(a*s+b*t)) := by
    rw [show (a*t-b*s)*(a*t+b*s)*((a*s-b*t)*(a*s+b*t)) =
      (a^4+b^4)*(s^2*t^2) - (s^4+t^4)*(a^2*b^2) by ring]
    exact dvd_sub (dvd_mul_of_dvd_left hd' _) (dvd_mul_of_dvd_left hd _)
  rcases pr.dvd_or_dvd hm with h₁|h₂
  · rcases pr.dvd_or_dvd h₁ with h₁|h₁
    · exact aligned a b s t q p e pr odd ha hb ht ho hs he hp hop h₁ hN h
    · apply aligned a (-b) s t q p e pr odd ha (by simpa using hb) ht
        (by rw [Int.odd_iff] at ho ⊢; omega) hs he hp hop (by simpa using h₁) hN
      rw [← h]
      ring
  · rcases pr.dvd_or_dvd h₂ with h₂|h₂
    · apply aligned b a s t q p e pr odd hb ha ht (by rwa [add_comm]) hs he hp hop
        (by rw [← neg_sub]; exact dvd_neg.mpr h₂) hN
      rw [← h]
      ring
    · apply aligned b (-a) s t q p e pr odd hb (by simpa using ha) ht
        (by rw [Int.odd_iff] at ho ⊢; omega) hs he hp hop (by simpa [add_comm] using h₂) hN
      rw [← h]
      ring

private lemma fourth_mod (a : ℕ) : a^4%4 = a%2 := by
  have h : a%4 = 0 ∨ a%4 = 1 ∨ a%4 = 2 ∨ a%4 = 3 := by omega
  rw [Nat.pow_mod]
  rcases h with h|h|h|h <;> rw [h] <;> omega

private lemma fourth_pair (a b : ℕ) (h : ¬2 ∣ a^4+b^4) :
    (a%2 = 1 ∧ 2 ∣ b) ∨ (b%2 = 1 ∧ 2 ∣ a) := by
  have ha := fourth_mod a
  have hb := fourth_mod b
  omega

private lemma coordinate (a b q : ℕ) (hq : q.Prime) (hc : a.Coprime b) (hd : q ∣ a^4+b^4) :
    ¬(q:ℤ) ∣ (a:ℤ) := by
  intro hx
  have ha : q ∣ a := Int.natCast_dvd_natCast.mp hx
  have hb : q ∣ b := by
    apply hq.dvd_of_dvd_pow (n := 4)
    have hm := Nat.dvd_sub hd (dvd_pow ha (by decide : 4 ≠ 0))
    simpa using hm
  have hg := Nat.dvd_gcd ha hb
  rw [hc.gcd_eq_one] at hg
  exact hq.not_dvd_one hg

/-- A primitive sum of two fourth powers which is a prime power
cannot have another primitive representation after raising it to
any odd power greater than one. -/
theorem exclusion {a b s t p q e : ℕ}
    (ab : a.Coprime b) (st : s.Coprime t) (hp : 1 < p) (hop : p%2 = 1)
    (hq : q.Prime) (he : 0 < e) (hs : s^4+t^4 = q^e) :
    a^4+b^4 ≠ (s^4+t^4)^p := by
  intro h
  have hn : ¬2 ∣ s^4+t^4 := by
    intro h2
    have h4 : 4 ∣ a^4+b^4 := by
      rw [h]
      exact dvd_trans (pow_dvd_pow_of_dvd h2 2) (pow_dvd_pow (s^4+t^4) hp)
    have hx := fourth_mod a
    have hy := fourth_mod b
    have hg := Nat.dvd_gcd (show 2 ∣ a by omega) (show 2 ∣ b by omega)
    rw [ab.gcd_eq_one] at hg
    omega
  have hn' : ¬2 ∣ a^4+b^4 := by
    rw [h]
    exact fun hd => hn (Nat.prime_two.dvd_of_dvd_pow hd)
  have ho : Odd ((a:ℤ)+b) := by
    rw [Int.odd_iff]
    rcases fourth_pair a b hn' with h₁|h₂ <;> omega
  have hd : q ∣ s^4+t^4 := by rw [hs]; exact dvd_pow_self q he.ne'
  have hd' : q ∣ a^4+b^4 := by rw [h]; exact dvd_pow hd (by omega)
  have odd : ¬ (q:ℤ) ∣ 2 := by
    intro hq2
    have h₂ : q ∣ 2 := by exact_mod_cast hq2
    exact hn ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h₂ ▸ hd)
  have ha := coordinate a b q hq ab hd'
  have hb := coordinate b a q hq ab.symm (by rwa [add_comm])
  have pr := Nat.prime_iff_prime_int.mp hq
  rcases fourth_pair s t hn with ⟨hos,het⟩|⟨hot,hes⟩
  · have ht := coordinate t s q hq st.symm (by rwa [add_comm])
    apply orient a b s t q p e pr odd ha hb ht ho (by rw [Int.odd_iff]; omega)
      (by exact_mod_cast het) hp hop he (by exact_mod_cast hs)
    exact_mod_cast h
  · have hsn := coordinate s t q hq st hd
    apply orient a b t s q p e pr odd ha hb hsn ho (by rw [Int.odd_iff]; omega)
      (by exact_mod_cast hes) hp hop he (by rw [add_comm]; exact_mod_cast hs)
    rw [add_comm ((t:ℤ)^4)]
    exact_mod_cast h

end QuarticPrimePower

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H2_R1_H1_R1.H1 := by
  intro a b s t p q e _ _ _ _ ab st _ hp _ hq he hN hmod _ _
  exact QuarticPrimePower.exclusion ab st (by omega) (by omega) hq he hN
