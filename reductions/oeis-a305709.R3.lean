import OMAStatements.S_oeis_a305709

-- Reduction oeis-a305709.R3
-- Credit: @Cameron-Lyons

/- Square-product triples on the negative Pell orbit.
Source: https://oeis.org/A305709. See also my notes 2954489–2954491.

New here is a supply of successes with bounded gaps on every arithmetic
progression of Pell indices (everyStride). The bound can depend on the
stride. The construction lifts the signed residues of two linear forms
associated to the conic s² + D² = 2t². Using balanced points for all powers
of seven permits arbitrary strides, even those divisible by high powers
of seven. A separate uniform test, wideSieve, needs no bound on D and
has no asymptotic error.

The two remaining steps ask for backward propagation in the two residue
classes of b modulo four. Only boundaries escaping all the balanced tests
need be considered. Each class may choose any fixed positive stride h
in units of six ordinary Pell steps. The later boundary is given by
multiplication by (99 + 70√2)^(2h). In particular a putative failure need
only imply another failure one such stride later. Forward iteration would
contradict everyStride. These transfer questions are open.

The final reduction away from the Pell orbit reuses @jh005479-sudo's
R2 proof, cited below. -/

namespace OMA.R_oeis_a305709_R3
open OMA.S_oeis_a305709

def H1 : Prop := ∃ h B : ℕ, 0<h ∧
  ∀ a b a' : ℕ, B<a → 8*a*(a+1)+1=b^2 → b%4=1 →
    (∀ s t D C : ℤ, 0<t → t<D → s^2+D^2=2*t^2 →
      D < |2*t*(2*(a:ℤ)+1)-s*(b:ℤ)-2*D^2*C|) →
    ((⟨99,70⟩ : ℤ√2)^(2*h)*⟨(b:ℤ),2*(a:ℤ)+1⟩).im=2*(a':ℤ)+1 →
    (∃ x y z : ℕ, 2*a'^2 < x ∧ x < y ∧ y < 2*(a'+1)^2 ∧ 2*a'^2*x*y=z^2) →
      ∃ x y z : ℕ, 2*a^2 < x ∧ x < y ∧ y < 2*(a+1)^2 ∧ 2*a^2*x*y=z^2

def H2 : Prop := ∃ h B : ℕ, 0<h ∧
  ∀ a b a' : ℕ, B<a → 8*a*(a+1)+1=b^2 → b%4=3 →
    (∀ s t D C : ℤ, 0<t → t<D → s^2+D^2=2*t^2 →
      D < |2*t*(2*(a:ℤ)+1)-s*(b:ℤ)-2*D^2*C|) →
    ((⟨99,70⟩ : ℤ√2)^(2*h)*⟨(b:ℤ),2*(a:ℤ)+1⟩).im=2*(a':ℤ)+1 →
    (∃ x y z : ℕ, 2*a'^2 < x ∧ x < y ∧ y < 2*(a'+1)^2 ∧ 2*a'^2*x*y=z^2) →
      ∃ x y z : ℕ, 2*a^2 < x ∧ x < y ∧ y < 2*(a+1)^2 ∧ 2*a^2*x*y=z^2

/-- Convert a norm equation and a strict interval to a square-product witness.
The parity follows from the norm equation, even for nonprimitive triples. -/
lemma fromNorm {a : ℕ} {L D W : ℤ} (hd : 0 < D)
    (hn : L^2 - D^2 = 2*W^2)
    (lo : 4*(a:ℤ)^2 < L-D) (hi : L+D < 4*((a:ℤ)+1)^2) :
    ∃ x y z : ℕ, 2*a^2 < x ∧ x < y ∧ y < 2*(a+1)^2 ∧ 2*a^2*x*y=z^2 := by
  have he : (L-D)%2=0 := by
    have h : (L-D)^2%2=0 := by
      rw [show (L-D)^2 = 2*(W^2 + D^2 - L*D) by linear_combination hn]
      simp
    rw [pow_two, Int.mul_emod] at h
    by_contra bad
    rw [show (L-D)%2=1 by omega] at h
    contradiction
  let x := ((L-D)/2).toNat
  let y := ((L+D)/2).toNat
  have hx : L-D=2*(x:ℤ) := by unfold x; have := sq_nonneg (a:ℤ); omega
  have hy : L+D=2*(y:ℤ) := by unfold y; have := sq_nonneg (a:ℤ); omega
  refine ⟨x,y,a*W.natAbs,?_,?_,?_,?_⟩
  · zify
    linarith
  · omega
  · zify
    linarith
  · zify
    have hxy : 2*(x:ℤ)*y=W^2 := by
      have h : 2*W^2=2*(x:ℤ)*(2*y) := by
        rw [← hx, ← hy, ← hn]
        ring
      linarith
    rw [mul_pow, sq_abs, ← hxy]
    ring

/- A signed residue test at a Pell boundary. It only uses three integers
on s² + D² = 2t². With M = 2tA + sb, J = 2tA - sb and r = J mod 2D²,
the exact centred error is s² - 2D² - rM, in units of 1/(2D²). -/
set_option maxHeartbeats 900000 in
lemma pointCheck {a : ℕ} {A b s t D C r : ℤ}
    (ha : A=2*(a:ℤ)+1) (hb : b^2=2*A^2-1)
    (hd : 0<D) (pt : s^2+D^2=2*t^2)
    (res : 2*t*A-s*b=2*D^2*C+r) (hp : r<2*t*A-s*b)
    (fit : |s^2-2*D^2-r*(2*t*A+s*b)| + D*(2*t*A-s*b-r) < 4*A*D^2) :
    ∃ x y z : ℕ, 2*a^2 < x ∧ x < y ∧ y < 2*(a+1)^2 ∧ 2*a^2*x*y=z^2 := by
  let M := 2*t*A+s*b
  let J := 2*t*A-s*b
  have hp2 : 0<2*D^2 := by positivity
  have hc : 0<C := pos_of_mul_pos_right (show 0<2*D^2*C by linarith) hp2.le
  have hn : M^2-D^2=2*(s*A+t*b)^2 := by
    unfold M
    linear_combination (s^2-2*t^2)*hb - pt
  have id : J*M=2*A^2*D^2+s^2 := by
    unfold M J
    linear_combination -s^2*hb - 2*A^2*pt
  change J=2*D^2*C+r at res
  rw [res] at id
  have delta : 2*D^2*(C*M-(A^2+1))=s^2-2*D^2-r*M := by linear_combination id
  change |s^2-2*D^2-r*M| + D*(J-r) < 4*A*D^2 at fit
  rw [← delta, res, abs_mul, abs_of_pos hp2] at fit
  have small : |C*M-(A^2+1)|+C*D < 2*A := by
    apply lt_of_mul_lt_mul_left _ hp2.le
    linear_combination fit
  obtain ⟨low,high⟩ := abs_lt.mp (lt_sub_iff_add_lt.mpr small)
  apply fromNorm (L := C*M) (W := C*(s*A+t*b)) (mul_pos hc hd)
  · linear_combination C^2*hn
  · rw [ha] at low
    linarith
  · rw [ha] at high
    linarith

/-- Norm identities and positivity of the two linear forms. -/
lemma lineBounds {A b D s t : ℤ} (ha : 0<A) (hb : b^2=2*A^2-1)
    (hd : 0<D) (ht : 0<t) (pt : s^2+D^2=2*t^2) :
    0 < 2*t*A+s*b ∧ 0 < 2*t*A-s*b ∧
    (2*t*A+s*b)*(2*t*A-s*b) = 2*A^2*D^2+s^2 ∧ D ≤ 2*t*A-s*b := by
  have id : (2*t*A+s*b)*(2*t*A-s*b) = 2*A^2*D^2+s^2 := by
    linear_combination -s^2*hb - 2*A^2*pt
  have pos : 0<(2*t*A+s*b)*(2*t*A-s*b) := by rw [id]; positivity
  have hs : 0<2*t*A := by positivity
  obtain ⟨l,r⟩ | ⟨l,r⟩ := mul_pos_iff.mp pos
  · have h : (2*t*A-s*b)^2-D^2 = 2*(s*A-t*b)^2 := by
      linear_combination (s^2-2*t^2)*hb - pt
    refine ⟨l,r,id,?_⟩
    nlinarith [sq_nonneg (s*A-t*b)]
  · omega

lemma sq4 (x : ℤ) : x^2%4=0 ∨ x^2%4=1 := by
  rw [pow_two, Int.mul_emod]
  rcases (show x%4=0 ∨ x%4=1 ∨ x%4=2 ∨ x%4=3 by omega) with h|h|h|h <;>
    rw [h] <;> decide

lemma twoGap {s t D : ℤ} (htd : t<D) (pt : s^2+D^2=2*t^2) : t+2≤D := by
  by_contra! bad
  rw [show D=t+1 by omega] at pt
  have : (t-1)^2=s^2+2 := by linear_combination -pt
  have := sq4 (t-1)
  have := sq4 s
  omega

/- No restriction on the modulus is necessary. Any sufficiently small
signed residue forces D ≤ 2A on its own. The factor of two is absorbed
by the gap between the first two positive entries in a balanced triple. -/
set_option maxHeartbeats 1000000 in
lemma wideSieve {a : ℕ} {A b s t D C : ℤ}
    (ha : A=2*(a:ℤ)+1) (hb : b^2=2*A^2-1)
    (ht : 0<t) (htd : t<D) (pt : s^2+D^2=2*t^2)
    (close : |2*t*A-s*b-2*D^2*C| ≤ D) :
    ∃ x y z : ℕ, 2*a^2 < x ∧ x < y ∧ y < 2*(a+1)^2 ∧ 2*a^2*x*y=z^2 := by
  have hd : 0<D := by omega
  have hA : 0<A := by omega
  let r := 2*t*A-s*b-2*D^2*C
  have hr : |r|≤D := close
  obtain ⟨hm,hj,_,hle⟩ := lineBounds hA hb hd ht pt
  have st : |s|<t := by rw [abs_lt]; constructor <;> nlinarith
  have hjd : D<2*t*A-s*b := by
    by_contra! bad
    have he : 2*t*A-s*b=D := by omega
    have h : (2*t*A-s*b)^2-D^2 = 2*(s*A-t*b)^2 := by
      linear_combination (s^2-2*t^2)*hb - pt
    rw [he] at h
    have hv : s*A=t*b := by nlinarith
    have hba : A≤|b| := by nlinarith [sq_abs b,abs_nonneg b]
    have e : |s| * A = t * |b| := by
      simpa [abs_mul,abs_of_pos ht,abs_of_pos hA] using congrArg abs hv
    exact (ne_of_lt (lt_of_lt_of_le (mul_lt_mul_of_pos_right st hA)
      (mul_le_mul_of_nonneg_left hba ht.le))) e
  have hrd := abs_le.mp hr
  have rc : 0<C := by
    apply pos_of_mul_pos_right (a := 2*D^2) _ (by positivity)
    unfold r at hrd
    linarith
  have hda : D≤2*A := by
    have hj4 : 2*t*A-s*b < 4*D*A := by nlinarith
    have hC := mul_le_mul_of_nonneg_left (show 1≤C by omega) (show 0≤2*D^2 by positivity)
    by_contra! bad
    have := mul_le_mul_of_nonneg_left (show 2*A+1≤D by omega) hd.le
    unfold r at hrd
    linarith
  apply pointCheck ha hb hd pt (C := C) (r := r) (by unfold r; ring) (hrd.2.trans_lt hjd)
  have h1 : |s^2-2*D^2|≤2*D^2 := by rw [abs_le]; constructor <;> nlinarith
  have h2 : |r*(2*t*A+s*b)| ≤ D*(2*t*A+s*b) := by
    rw [abs_mul, abs_of_pos hm]
    exact mul_le_mul_of_nonneg_right hr hm.le
  have h3 := abs_sub (s^2-2*D^2) (r*(2*t*A+s*b))
  have h4 := mul_le_mul_of_nonneg_left (neg_le.mp hrd.1) hd.le
  have h5 := mul_le_mul_of_nonneg_right (twoGap htd pt) (show 0≤4*D*A by positivity)
  have h6 := mul_le_mul_of_nonneg_left hda hd.le
  linarith only [h1,h2,h3,h4,h5,h6,show 0<D^2 by positivity]

lemma invertSlope {A b D s t : ℤ} (hb : b^2=2*A^2-1)
    (pt : s^2+D^2=2*t^2) (prim : IsCoprime t D) :
    IsCoprime (t*b-s*A) D := by
  obtain ⟨a,c,h⟩ := prim
  have id : (t*b-s*A)*(t*b+s*A)=D^2*A^2-t^2 := by
    linear_combination t^2*hb - A^2*pt
  refine ⟨-a^2*(t*b+s*A), 2*a*c*t+c^2*D+a^2*D*A^2, ?_⟩
  linear_combination -a^2*id + (a*t+c*D+1)*h

/-- One of D successive lifts has its signed residue in [-D,D). -/
lemma centredLift (J : ℤ) {D N : ℤ} (hd : 0<D) (inv : IsCoprime N D) :
    ∃ k : ℕ, (k:ℤ) < D ∧ ∃ C : ℤ, |J+2*D*N*k-2*D^2*C| ≤ D := by
  let q := (J+D)/(2*D)
  have small : |J-2*D*q|≤D := by
    have he := Int.emod_add_mul_ediv (J+D) (2*D)
    have hp := Int.emod_nonneg (J+D) (show 2*D≠0 by omega)
    have hl := Int.emod_lt_of_pos (J+D) (show 0<2*D by omega)
    rw [abs_le]
    unfold q
    omega
  obtain ⟨u,v,h⟩ := inv
  let k := ((-u*q)%D).toNat
  have hk : (k:ℤ)=(-u*q)%D := Int.toNat_of_nonneg (Int.emod_nonneg _ hd.ne')
  refine ⟨k,by rw [hk]; exact Int.emod_lt_of_pos _ hd,v*q-N*((-u*q)/D),?_⟩
  have id : J+2*D*N*k-2*D^2*(v*q-N*((-u*q)/D))=J-2*D*q := by
    rw [hk]
    linear_combination 2*D*N*(Int.emod_add_mul_ediv (-u*q) D) - 2*D*q*h
  rwa [id]

/- First-order expansion modulo D² of powers of a norm-one unit,
retaining an extra factor two in its real coordinate. -/
set_option maxHeartbeats 1200000 in
lemma liftExpansion {W Z : ℤ√2} {D g w : ℤ}
    (hu : W.re = 1+2*D^2*g) (hv : W.im=D*w) (k : ℕ) :
    ∃ x y : ℤ,
    (W^k*Z).re=Z.re+2*D*w*Z.im*k+2*D^2*x ∧
    (W^k*Z).im=Z.im+D*w*Z.re*k+D^2*y := by
  induction k with
  | zero => exact ⟨0,0,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨x,y,hx,hy⟩ := ih
    refine ⟨x+g*(W^k*Z).re+w^2*Z.re*k+D*w*y,
      y+2*g*(W^k*Z).im+2*w^2*Z.im*k+2*D*w*x, ?_, ?_⟩
    · rw [pow_succ', mul_assoc, Zsqrtd.re_mul, hu,hv, Nat.cast_succ]
      linear_combination hx + 2*D*w*hy
    · rw [pow_succ', mul_assoc, Zsqrtd.im_mul, hu,hv, Nat.cast_succ]
      linear_combination hy + D*w*hx

/-- The input point supplies a good residue in every block of D lifts.
No primality or choice of fundamental unit is needed. -/
lemma liftResidue {W Z : ℤ√2} {D g w s t : ℤ}
    (hu : W.re = 1+2*D^2*g) (hv : W.im=D*w)
    (hw : IsCoprime w D) (hz : Z.re^2=2*Z.im^2-1)
    (hd : 0<D) (pt : s^2+D^2=2*t^2) (prim : IsCoprime t D) :
    ∃ k : ℕ, (k:ℤ) < D ∧ ∃ C : ℤ, |2*t*(W^k*Z).im-s*(W^k*Z).re-2*D^2*C| ≤ D := by
  obtain ⟨k,lt,C,small⟩ := centredLift (2*t*Z.im-s*Z.re) hd (hw.mul_left (invertSlope hz pt prim))
  obtain ⟨x,y,hx,hy⟩ := liftExpansion (Z := Z) hu hv k
  refine ⟨k,lt,C+t*y-s*x,?_⟩
  rw [hx,hy]
  convert small using 2
  ring

lemma rotatedPell {W Z : ℤ√2}
    (hu : 1≤W.re) (hv : 0≤W.im) (huo : W.re%2=1) (hve : W.im%2=0)
    (hw : W.re^2 = 2*W.im^2+1) (hb : 0<Z.re) (ha : 0<Z.im)
    (ho : Z.im%2=1) (hz : Z.re^2=2*Z.im^2-1) (k : ℕ) :
    0<(W^k*Z).re ∧ Z.im≤(W^k*Z).im ∧ (W^k*Z).im%2=1 ∧
      (W^k*Z).re^2=2*(W^k*Z).im^2-1 := by
  induction k with
  | zero => simpa using (show 0<Z.re ∧ Z.im≤Z.im ∧ Z.im%2=1 ∧ Z.re^2=2*Z.im^2-1 from
      ⟨hb, le_rfl, ho, hz⟩)
  | succ k ih =>
    obtain ⟨b,a,o,z⟩ := ih
    have pos := ha.trans_le a
    rw [pow_succ', mul_assoc W (W^k) Z, Zsqrtd.re_mul W (W^k*Z), Zsqrtd.im_mul W (W^k*Z)]
    refine ⟨?_,?_,?_,?_⟩
    · have pu : 0<W.re := by omega
      positivity
    · exact a.trans (le_add_of_le_of_nonneg (le_mul_of_one_le_left pos.le hu)
        (mul_nonneg hv b.le))
    · rw [Int.add_emod, Int.mul_emod, Int.mul_emod W.im, huo, hve, o]
      simp
    · linear_combination ((W^k*Z).re^2-2*(W^k*Z).im^2)*hw + z

/- Use either 11 + 6√2 or its associate 9 - 4√2 to stay balanced.
Both choices preserve the primitive line s = 3t modulo seven. -/
set_option maxHeartbeats 650000 in
lemma sevenStep (n : ℕ) :
    ∃ s t : ℤ, -t<s ∧ s<t ∧ (s-3*t)%7=0 ∧ t%7≠0 ∧
      s^2+((7:ℤ)^(n+1))^2=2*t^2 := by
  induction n with
  | zero => exact ⟨1,5,by decide⟩
  | succ n ih =>
    obtain ⟨s,t,l,h,hs,ht,id⟩ := ih
    rw [pow_succ (7:ℤ) (n+1)]
    by_cases tc : 5*s+t<0
    · refine ⟨11*s+12*t,6*s+11*t,by omega,by omega,by omega,by omega,?_⟩
      linear_combination 49*id
    · refine ⟨9*s-8*t,9*t-4*s,by omega,by omega,by omega,by omega,?_⟩
      linear_combination 49*id

lemma sevenUnit {a : ℤ} (h : a%7≠0) (n : ℕ) : IsCoprime a ((7:ℤ)^n) := by
  have hp : Prime (7:ℤ) := by decide
  exact ((hp.irreducible.coprime_iff_not_dvd.mpr
    (show ¬(7:ℤ)∣a from fun d => h (Int.emod_eq_zero_of_dvd d))).symm).pow_right

lemma sevenPoint {n : ℕ} (hn : 0<n) :
    ∃ s t : ℤ, 0<t ∧ t<(7:ℤ)^n ∧ s^2+((7:ℤ)^n)^2=2*t^2 ∧
      IsCoprime t ((7:ℤ)^n) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨s,t,l,h,_,ht,id⟩ := sevenStep k
  refine ⟨s,t,by omega,?_,id,sevenUnit ht _⟩
  have hs : s^2<t^2 := by nlinarith
  have hd : 0<(7:ℤ)^(k+1) := by positivity
  change t < (7:ℤ)^(k+1)
  by_contra! bad
  linarith [pow_le_pow_left₀ hd.le bad 2]

/-- From any positive norm-one unit congruent to 1 modulo seven, read off
an admissible modulus using the full seven-part of its second coordinate. -/
lemma sevenPart {W : ℤ√2}
    (hv : 0<W.im) (hu : W.re%7=1) (h7 : W.im%7=0)
    (ho : W.re%2=1) (norm : W.re^2=2*W.im^2+1) :
    ∃ (n : ℕ) (g w : ℤ), 0<n ∧ W.re=1+2*((7:ℤ)^n)^2*g ∧
      W.im=(7:ℤ)^n*w ∧ IsCoprime w ((7:ℤ)^n) := by
  obtain ⟨n,m,hm,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show W.im.toNat≠0 by omega) 7 (by decide)
  have h : W.im = (7:ℤ)^n * m := by
    have e := congrArg (fun v : ℕ => (v:ℤ)) eq
    simpa [Int.toNat_of_nonneg hv.le] using e
  have nz : (m:ℤ)%7≠0 := by omega
  have hn : 0<n := by
    by_contra! bad
    rw [show n=0 by omega, pow_zero, one_mul] at h
    omega
  have hp : Prime (7:ℤ) := by decide
  have dv : (7:ℤ)^(n*2) ∣ (W.re+1)*(W.re-1) := by
    refine ⟨2*m^2,?_⟩
    rw [h] at norm
    rw [pow_mul]
    linear_combination norm
  have dv' := hp.pow_dvd_of_dvd_mul_left _ (show ¬(7:ℤ) ∣ W.re+1 by omega) dv
  have d2 : (2:ℤ) ∣ W.re-1 := by omega
  have cp : IsCoprime (2:ℤ) ((7:ℤ)^(n*2)) := sevenUnit (by decide) _
  obtain ⟨g,hg⟩ := cp.mul_dvd d2 dv'
  refine ⟨n,g,m,hn,?_,h,sevenUnit nz _⟩
  rw [pow_mul] at hg
  linarith

lemma stepPower (h : ℕ) :
    let W := (⟨99,70⟩ : ℤ√2)^h
    1 ≤ W.re ∧ (h:ℤ) ≤ W.im ∧ W.re%7=1 ∧ W.im%7=0 ∧
      W.re%2=1 ∧ W.im%2=0 ∧ W.re^2 = 2*W.im^2+1 := by
  induction h with
  | zero => decide
  | succ h ih =>
    dsimp only at ih ⊢
    obtain ⟨u,v,x,y,a,b,n⟩ := ih
    rw [pow_succ']
    let W := (⟨99,70⟩ : ℤ√2)^h
    change 1≤99*W.re+2*70*W.im ∧ ((h+1:ℕ):ℤ)≤99*W.im+70*W.re ∧
      (99*W.re+2*70*W.im)%7=1 ∧ (99*W.im+70*W.re)%7=0 ∧
      (99*W.re+2*70*W.im)%2=1 ∧ (99*W.im+70*W.re)%2=0 ∧
      (99*W.re+2*70*W.im)^2=2*(99*W.im+70*W.re)^2+1
    unfold W
    refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
    linear_combination n

/- In every arithmetic progression of Pell indices, successful boundaries
have bounded gaps. The bound depends only on the stride. Since
99 + 70√2 = (3 + 2√2)^3, the starting index can be arbitrary, and
the step h on this display moves 3h ordinary indices. -/
set_option maxHeartbeats 750000 in
theorem everyStride (h : ℕ) (hh : 0<h) :
    ∃ L : ℕ, ∀ Z : ℤ√2, 0<Z.re → 0<Z.im → Z.im%2=1 →
    Z.re^2=2*Z.im^2-1 → ∃ k a x y z : ℕ, k<L ∧
      (((⟨99,70⟩ : ℤ√2)^h)^k*Z).im=2*(a:ℤ)+1 ∧
      2*a^2 < x ∧ x < y ∧ y < 2*(a+1)^2 ∧ 2*a^2*x*y=z^2 := by
  let W := (⟨99,70⟩ : ℤ√2)^h
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := stepPower h
  obtain ⟨n,g,w,np,hu,hv,hw⟩ := sevenPart (W := W) (by unfold W; omega) h3 h4 h5 h7
  obtain ⟨s,t,ht,htd,pt,prim⟩ := sevenPoint np
  refine ⟨7^n,?_⟩
  intro Z hb ha ho hz
  obtain ⟨k,hk,C,hC⟩ := liftResidue hu hv hw hz (ht.trans htd) pt prim
  obtain ⟨_,h',par,p⟩ := rotatedPell h1 (by omega) h5 h6 h7 hb ha ho hz k
  let a := ((W^k*Z).im/2).toNat
  have id : (W^k*Z).im=2*(a:ℤ)+1 := by unfold a W; omega
  obtain ⟨x,y,z,wit⟩ := wideSieve id p ht htd pt hC
  exact ⟨k,a,x,y,z,by exact_mod_cast hk,id,wit⟩

lemma certifyStart {a b : ℕ} (he : 8*a*(a+1)+1=b^2) :
    0<(b:ℤ) ∧ (b:ℤ)^2=2*(2*(a:ℤ)+1)^2-1 := by
  zify at he
  constructor <;> nlinarith

lemma forward {a b : ℕ} (he : 8*a*(a+1)+1=b^2) (h : ℕ) :
    ∃ c d : ℕ, a≤c ∧ 8*c*(c+1)+1=d^2 ∧ d%4=b%4 ∧
      (⟨99,70⟩ : ℤ√2)^(2*h)*⟨(b:ℤ),2*(a:ℤ)+1⟩=⟨(d:ℤ),2*(c:ℤ)+1⟩ := by
  let Z : ℤ√2 := ⟨(b:ℤ),2*(a:ℤ)+1⟩
  let W := (⟨99,70⟩ : ℤ√2)^(2*h)
  obtain ⟨u,v,_,_,o,e,n⟩ := stepPower (2*h)
  have ho : W.re%4=1 := by
    unfold W
    rw [show 2*h=h+h by omega, pow_add, Zsqrtd.re_mul]
    obtain ⟨_,_,_,_,o',e',_⟩ := stepPower h
    generalize (⟨99,70⟩ : ℤ√2)^h=T at o' e' ⊢
    obtain ⟨g,hg⟩ : ∃ g : ℤ, T.re=2*g+1 := ⟨T.re/2,by omega⟩
    obtain ⟨f,hf⟩ : ∃ f : ℤ, T.im=2*f := ⟨T.im/2,by omega⟩
    rw [hg,hf, show (2*g+1)*(2*g+1)+2*(2*f)*(2*f)=4*(g^2+g+2*f^2)+1 by ring]
    omega
  obtain ⟨hb,hz⟩ := certifyStart he
  have hz' : Z.re^2=2*Z.im^2-1 := hz
  have a0 : 0<Z.im := by change 0<2*(a:ℤ)+1; omega
  have a1 : Z.im%2=1 := by change (2*(a:ℤ)+1)%2=1; omega
  have v0 : 0≤W.im := by unfold W; omega
  have hh := rotatedPell (W := W) u v0 o e n hb a0 a1 hz' 1
  rw [pow_one] at hh
  obtain ⟨b0,ge,par,id⟩ := hh
  change 2*(a:ℤ)+1≤(W*Z).im at ge
  let c := ((W*Z).im/2).toNat
  let d := (W*Z).re.toNat
  have ci : (W*Z).im=2*(c:ℤ)+1 := by unfold c; omega
  have dr : (W*Z).re=(d:ℤ) := by unfold d; omega
  refine ⟨c,d,by omega,?_,?_,?_⟩
  · rw [ci,dr] at id
    zify
    linarith
  · have hm : (W*Z).re%4=(b:ℤ)%4 := by
      rw [Zsqrtd.re_mul,Int.add_emod,Int.mul_emod W.re,ho]
      have eW : W.im%2=0 := e
      have ev : 4 ∣ 2*W.im*Z.im := dvd_mul_of_dvd_left (by omega) _
      rw [Int.emod_eq_zero_of_dvd ev]
      change (1*((b:ℤ)%4)%4+0)%4=(b:ℤ)%4
      simp
    omega
  · exact Zsqrtd.ext dr ci

/- Backward propagation is required only at points missed by every
balanced conic test. Stepping six ordinary Pell indices preserves the
modulo-four split. Each side may choose its own multiple of six. -/
set_option maxHeartbeats 850000 in
lemma stepsSuffice {r h B : ℕ} (hp : 0<h)
    (transfer : ∀ a b a' : ℕ, B<a → 8*a*(a+1)+1=b^2 → b%4=r →
    (∀ s t D C : ℤ, 0<t → t<D → s^2+D^2=2*t^2 →
      D < |2*t*(2*(a:ℤ)+1)-s*(b:ℤ)-2*D^2*C|) →
    ((⟨99,70⟩ : ℤ√2)^(2*h)*⟨(b:ℤ),2*(a:ℤ)+1⟩).im=2*(a':ℤ)+1 →
    (∃ x y z : ℕ, 2*a'^2 < x ∧ x < y ∧ y < 2*(a'+1)^2 ∧ 2*a'^2*x*y=z^2) →
      ∃ x y z : ℕ, 2*a^2 < x ∧ x < y ∧ y < 2*(a+1)^2 ∧ 2*a^2*x*y=z^2) :
    ∀ a b : ℕ, B<a → 8*a*(a+1)+1=b^2 → b%4=r →
      ∃ x y z : ℕ, 2*a^2 < x ∧ x < y ∧ y < 2*(a+1)^2 ∧ 2*a^2*x*y=z^2 := by
  intro a b big he modr
  let W := (⟨99,70⟩ : ℤ√2)^(2*h)
  have back (k a b f : ℕ) (ha : B<a) (e : 8*a*(a+1)+1=b^2) (m : b%4=r)
      (id : (W^k*⟨(b:ℤ),2*(a:ℤ)+1⟩).im = 2*(f:ℤ)+1)
      (atf : ∃ x y z : ℕ, 2*f^2 < x ∧ x < y ∧ y < 2*(f+1)^2 ∧ 2*f^2*x*y=z^2) :
      ∃ x y z : ℕ, 2*a^2 < x ∧ x < y ∧ y < 2*(a+1)^2 ∧ 2*a^2*x*y=z^2 := by
    induction k generalizing a b with
    | zero =>
      rw [pow_zero, one_mul] at id
      change 2*(a:ℤ)+1=2*(f:ℤ)+1 at id
      rwa [show a=f by omega]
    | succ k ih =>
      obtain ⟨c,d,le,ec,md,p⟩ := forward e h
      change W*⟨(b:ℤ),2*(a:ℤ)+1⟩=⟨(d:ℤ),2*(c:ℤ)+1⟩ at p
      rw [pow_succ,mul_assoc,p] at id
      have atc := ih c d (ha.trans_le le) ec (md.trans m) id
      by_cases hlocal : ∀ s t D C : ℤ, 0<t → t<D → s^2+D^2=2*t^2 →
          D < |2*t*(2*(a:ℤ)+1)-s*(b:ℤ)-2*D^2*C|
      · exact transfer a b c ha e m hlocal (congrArg Zsqrtd.im p) atc
      · push Not at hlocal
        obtain ⟨s,t,D,C,ht,lt,pt,close⟩ := hlocal
        exact wideSieve rfl (certifyStart e).2 ht lt pt close
  obtain ⟨u,w⟩ := certifyStart he
  obtain ⟨_,hits⟩ := everyStride (2*h) (by omega)
  obtain ⟨k,f,x,y,z,_,id,wit⟩ := hits ⟨(b:ℤ),2*(a:ℤ)+1⟩ u (by dsimp; omega) (by dsimp; omega) w
  exact back k a b f big he modr id ⟨x,y,z,wit⟩

-- Credit: @jh005479-sudo. The adjacent rational approximants in natural_dichotomy
-- reduce the general problem to the exceptional core-two Pell boundaries.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a305709.R2.lean (via LTS Wiki)
section

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 6000 in
private theorem natural_dichotomy (p a : Nat) (hp : 2≤p) (ha : 0 < a) (ns : ∀ k : Nat, p≠k^2) :
    (∃ x y z : Nat, p*a^2 < x ∧ x < y ∧ y < p*(a+1)^2 ∧ p*a^2*x*y=z^2) ∨
      (p=2 ∧ ∃ b : Nat, 8*a*(a+1)+1=b^2) := by
  let Good (p a : Int) : Prop :=
    ∃ x y z : Int, p*a^2 < x ∧ x < y ∧ y < p*(a+1)^2 ∧ p*a^2*x*y = z^2

  have scale {p a L H u v : Int} (pp : 0 < p) (lpos : 0 < L) (lt : L < H)
      (prod : L*H = p*(u*v)^2)
      (gap : (p*a^2+L)*H < p*(a+1)^2*L) : Good p a := by
    let n := p*a^2
    let q := n/L+1
    have npos : 0≤n := Int.mul_nonneg (by omega) (Int.sq_nonneg _)
    have rpos := Int.emod_nonneg n (show L≠0 by omega)
    have rlt := Int.emod_lt_of_pos n lpos
    have div := Int.emod_add_mul_ediv n L
    have bounds : n < q*L ∧ q*L ≤ n+L := by dsimp [q];grind
    have pq : 0 < q := by
      apply Classical.byContradiction
      intro h
      have := Int.mul_nonpos_of_nonpos_of_nonneg (show q≤0 by omega) (show 0≤L by omega)
      omega
    have upper := Int.mul_le_mul_of_nonneg_right bounds.2 (show 0≤H by omega)
    have high : q*H < p*(a+1)^2 := by
      apply Int.lt_of_mul_lt_mul_right (a:=L)
      · calc q*H*L = q*L*H := by ac_rfl
             _ < p*(a+1)^2*L := Int.lt_of_le_of_lt upper gap
      · omega
    exact ⟨q*L,q*H,p*a*q*u*v,bounds.1,Int.mul_lt_mul_of_pos_left lt pq,high,by
      calc p*a^2*(q*L)*(q*H) = p*a^2*q^2*(L*H) := by grind
           _ = (p*a*q*u*v)^2 := by rw [prod];grind⟩

  -- Writing D=H−L turns a lower bound on the interval length into a single
  -- squared-distance test. The lemma applies to any squarefree part p.
  have window_test {p a L H D u v : Int} (pp : 0 < p) (lp : 0 < L) (dp : 0 < D)
      (diff : H=L+D) (prod : L*H=p*(u*v)^2)
      (inside : (D*a-L)^2 < (p-D)*(u*v)^2) : Good p a := by
    have identity : D*(p*(a+1)^2*L-(p*a^2+L)*H) =
        p*((p-D)*(u*v)^2 - (D*a-L)^2) := by
      calc _ = (p-D)*(L*H)-p*(D*a-L)^2 := by rw [diff];grind
           _ = _ := by rw [prod];grind
    have pos := Int.mul_pos pp (show 0 < (p-D)*(u*v)^2-(D*a-L)^2 by omega)
    apply scale pp lp (by omega) prod
    apply Classical.byContradiction
    intro h
    have := Int.mul_nonpos_of_nonneg_of_nonpos (show 0≤D by omega)
      (show p*(a+1)^2*L-(p*a^2+L)*H ≤ 0 by omega)
    omega

  have natural_witnesses {p a : Nat} (h : Good p a) :
      ∃ x y z : Nat, p*a^2 < x ∧ x < y ∧ y < p*(a+1)^2 ∧ p*a^2*x*y = z^2 := by
    obtain ⟨x,y,z,l,m,r,sq⟩ := h
    have base : 0 ≤ (p:Int)*(a:Int)^2 :=
      Int.mul_nonneg (by omega) (Int.sq_nonneg _)
    have hx := Int.natAbs_of_nonneg (show 0≤x by omega)
    have hy := Int.natAbs_of_nonneg (show 0≤y by omega)
    refine ⟨x.natAbs,y.natAbs,z.natAbs,Int.ofNat_lt.mp ?_,Int.ofNat_lt.mp ?_,Int.ofNat_lt.mp ?_,?_⟩
    · simpa only [Int.natCast_mul,Int.natCast_pow,hx] using l
    · simpa only [hx,hy] using m
    · simpa only [Int.natCast_mul,Int.natCast_pow,Int.natCast_succ,hy] using r
    · simpa only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] using congrArg Int.natAbs sq

  let gap (p L H a : Int) := p*(a+1)^2*L-(p*a^2+L)*H

  have from_gap {p a L H u v : Int} (pp : 0 < p) (lp : 0 < L) (lt : L < H)
      (prod : L*H=p*(u*v)^2) (g : 0 < gap p L H a) : Good p a := by
    let D := H-L
    have dp : 0 < D := by dsimp [D];omega
    apply window_test (D:=D) pp lp dp (show H=L+D by dsimp [D];omega) prod
    have id : D*gap p L H a = p*((p-D)*(u*v)^2-(D*a-L)^2) := by
      calc _ = (p-D)*(L*H)-p*(D*a-L)^2 := by dsimp [D,gap];grind
           _ = _ := by rw [prod];grind
    have pos := Int.mul_pos dp g
    apply Classical.byContradiction
    intro h
    have := Int.mul_nonpos_of_nonneg_of_nonpos (show 0≤p by omega)
      (show (p-D)*(u*v)^2-(D*a-L)^2≤0 by omega)
    omega

  have interior {p L H b c a : Int} (pp : 0 < p) (lt : L < H)
      (l : b < a) (r : a < c) (gb : 0≤gap p L H b) (gc : 0≤gap p L H c) :
      0 < gap p L H a := by
    have id : (c-b)*gap p L H a = (c-a)*gap p L H b + (a-b)*gap p L H c +
        p*(H-L)*(c-b)*(a-b)*(c-a) := by unfold gap;grind
    have left := Int.mul_nonneg (show 0≤c-a by omega) gb
    have right := Int.mul_nonneg (show 0≤a-b by omega) gc
    have extra := Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos pp (show 0 < H-L by omega))
      (show 0 < c-b by omega)) (show 0 < a-b by omega)) (show 0 < c-a by omega)
    apply Classical.byContradiction
    intro h
    have := Int.mul_nonpos_of_nonneg_of_nonpos (show 0≤c-b by omega) (show gap p L H a≤0 by omega)
    omega

  let Adj (p u v w z : Int) := 0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < z ∧
    u^2 < p*v^2 ∧ p*z^2 < w^2 ∧ u*z+1=v*w

  have left_gap {p u v w z : Int} (h : Adj p u v w z) :
      gap p (u^2) (p*v^2) (u*z) = (u^2*(p*v^2))*(w^2-p*z^2-1) := by
    obtain ⟨_,_,_,_,_,_,det⟩ := h
    unfold gap;rw [det];grind

  have right_gap {p u v w z : Int} (h : Adj p u v w z) :
      gap p (p*z^2) (w^2) (u*z) = (p*z^2*w^2)*(p*v^2-u^2-1) := by
    obtain ⟨_,_,_,_,_,_,det⟩ := h
    unfold gap;rw [det];grind

  have sqpos {x : Int} (h : 0 < x) : 0 < x^2 := by have := Int.mul_pos h h;grind

  have left_cap {p u v w z : Int} (pp : 0 < p) (h : Adj p u v w z) :
      0≤gap p (u^2) (p*v^2) (u*z) := by
    have r := h.2.2.2.2.2.1
    rw [left_gap h]
    exact Int.mul_nonneg (Int.le_of_lt (Int.mul_pos (sqpos h.1) (Int.mul_pos pp (sqpos h.2.1))))
      (by omega)

  have right_cap {p u v w z : Int} (pp : 0 < p) (h : Adj p u v w z) :
      0≤gap p (p*z^2) (w^2) (u*z) := by
    have l := h.2.2.2.2.1
    rw [right_gap h]
    exact Int.mul_nonneg (Int.le_of_lt (Int.mul_pos (Int.mul_pos pp (sqpos h.2.2.2.1)) (sqpos h.2.2.1)))
      (by omega)

  -- At a cross-product with two unit norms the difference vector takes over,
  -- provided p≥3. Its norm is ±2r where r²=p−1.
  have unit_corner {p u v w z : Int} (hp : 3≤p)
      (h : Adj p u v w z) (l : p*v^2=u^2+1) (r : w^2=p*z^2+1) : Good p (u*z) := by
    obtain ⟨pu,pv,pw,pz,_,_,det⟩ := h
    let B := u*w-p*v*z
    have unit : B^2=p-1 := by
      calc B^2 = (u^2-p*v^2)*(w^2-p*z^2)+p*(v*w-u*z)^2 := by dsimp [B];grind
           _ = p-1 := by rw [show u^2-p*v^2 = -1 by omega,show w^2-p*z^2=1 by omega,
                               show v*w-u*z=1 by omega];grind
    have wu : w = -B*u+p*v := by
      calc w = (p*v^2-u^2)*w := by rw [show p*v^2-u^2=1 by omega];simp
           _ = -B*u+p*v*(v*w-u*z) := by dsimp [B];grind
           _ = _ := by rw [show v*w-u*z=1 by omega];grind
    have zu : z = -B*v+u := by
      calc z = (p*v^2-u^2)*z := by rw [show p*v^2-u^2=1 by omega];simp
           _ = -B*v+u*(v*w-u*z) := by dsimp [B];grind
           _ = _ := by rw [show v*w-u*z=1 by omega];grind
    have uw : u = B*w+p*z := by
      calc u = (w^2-p*z^2)*u := by rw [show w^2-p*z^2=1 by omega];simp
           _ = B*w+p*z*(v*w-u*z) := by dsimp [B];grind
           _ = _ := by rw [show v*w-u*z=1 by omega];grind
    have vw : v = B*z+w := by
      calc v = (w^2-p*z^2)*v := by rw [show w^2-p*z^2=1 by omega];simp
           _ = B*z+w*(v*w-u*z) := by dsimp [B];grind
           _ = _ := by rw [show v*w-u*z=1 by omega];grind
    have separated : B ≤ -2 ∨ 2 ≤ B := by
      by_cases q : B ≤ -2
      · exact Or.inl q
      · apply Or.inr
        by_cases f : B= -1 ∨ B=0 ∨ B=1
        · rcases f with t|t|t <;> rw [t] at unit <;> grind
        · omega
    have vsmall : v≤u := by
      apply Classical.byContradiction
      intro bad
      have e := Int.mul_nonneg (show 0≤v-u by omega) (show 0≤v+u by omega)
      have big := Int.mul_le_mul_of_nonneg_right hp (Int.le_of_lt (sqpos pv))
      have pos := sqpos pv
      grind
    have zsmall : z≤w := by
      apply Classical.byContradiction
      intro bad
      have e := Int.mul_nonneg (show 0≤z-w by omega) (show 0≤z+w by omega)
      have big := Int.mul_le_mul_of_nonneg_right hp (Int.le_of_lt (sqpos pz))
      have pos := sqpos pz
      grind
    have margin (t x y : Int) (ht : 2≤t) (py : 0 < y) (xy : y≤x) :
        let U := (t-1)*x+p*y
        let V := x+(t-1)*y
        0 < U ∧ 0 < V ∧ t*x*y < (t-1)*U*V := by
      dsimp
      have px : 0 < x := by omega
      have py' := Int.mul_pos (show 0 < p by omega) py
      have tx := Int.mul_le_mul_of_nonneg_right (show 1≤t-1 by omega) (show 0≤x by omega)
      have ty := Int.mul_pos (show 0 < t by omega) py
      let U := (t-1)*x+p*y
      let V := x+(t-1)*y
      have ux : x < U := by dsimp [U];grind
      have vy : t*y≤V := by dsimp [V];grind
      have uv := Int.mul_lt_mul_of_pos_right ux ty
      have uv' := Int.mul_le_mul_of_nonneg_left vy (show 0≤U by omega)
      have uv'' := Int.mul_le_mul_of_nonneg_right (show 1≤t-1 by omega)
        (Int.mul_nonneg (show 0≤U by omega) (show 0≤V by omega))
      change 0 < U ∧ 0 < V ∧ t*x*y < (t-1)*U*V
      exact ⟨by omega,by omega,by grind⟩
    rcases separated with neg | pos
    · let t := -B
      let U := (t-1)*u+p*v
      let V := u+(t-1)*v
      have ht : 2≤t := by dsimp [t];omega
      have normp : p=t^2+1 := by dsimp [t];grind
      have bounds := margin t u v ht pv vsmall
      change 0 < U ∧ 0 < V ∧ t*u*v < (t-1)*U*V at bounds
      have Ueq : U=w-u := by dsimp [U,t];grind
      have Veq : V=z-v := by dsimp [V,t];grind
      have eq : U^2=p*V^2+2*t := by rw [Ueq,Veq];dsimp [t,B];grind
      have id : p*V-(t-1)*U=2*t*u := by dsimp [U,V];rw [normp];grind
      have aeq : 2*t*(u*z)-p*V^2+(t-1)*U*V=2*t*u*v := by
        calc _ = 2*t*(u*z)-(p*V-(t-1)*U)*V := by grind
             _ = 2*t*u*v := by rw [id,Veq];grind
      have po := Int.mul_pos (Int.mul_pos (show 0 < 2*t by omega) pu) pv
      have inside := Int.mul_pos (show 0 < (t-1)*U*V+(2*t*(u*z)-p*V^2) by grind)
        (show 0 < (t-1)*U*V-(2*t*(u*z)-p*V^2) by grind)
      apply window_test (u:=U) (v:=V) (D:=2*t) (H:=U^2) (by omega)
        (Int.mul_pos (show 0 < p by omega) (sqpos bounds.2.1)) (by omega) eq (by grind)
      have rad : p-2*t=(t-1)^2 := by rw [normp];grind
      rw [rad];grind
    · let t := B
      let U := (t-1)*w+p*z
      let V := w+(t-1)*z
      have normp : p=t^2+1 := by dsimp [t];omega
      have bounds := margin t w z pos pz zsmall
      change 0 < U ∧ 0 < V ∧ t*w*z < (t-1)*U*V at bounds
      have Ueq : U=u-w := by dsimp [U,t];grind
      have Veq : V=v-z := by dsimp [V,t];grind
      have eq : p*V^2=U^2+2*t := by rw [Ueq,Veq];dsimp [t,B];grind
      have id : U-(t-1)*V=2*t*z := by dsimp [U,V];rw [normp];grind
      have aeq : 2*t*(u*z)-U^2+(t-1)*U*V=2*t*w*z := by
        calc _ = 2*t*(u*z)-(U-(t-1)*V)*U := by grind
             _ = 2*t*w*z := by rw [id,Ueq];grind
      have po := Int.mul_pos (Int.mul_pos (show 0 < 2*t by omega) pw) pz
      have inside := Int.mul_pos (show 0 < (t-1)*U*V+(2*t*(u*z)-U^2) by grind)
        (show 0 < (t-1)*U*V-(2*t*(u*z)-U^2) by grind)
      apply window_test (u:=U) (v:=V) (D:=2*t) (H:=p*V^2) (by omega)
        (sqpos bounds.1) (by omega) eq (by grind)
      have rad : p-2*t=(t-1)^2 := by rw [normp];grind
      rw [rad];grind

  let SquareAlternative (p a : Int) :=
    Good p a ∨ (p=2 ∧ ∃ b : Int, 8*a*(a+1)+1=b^2)

  have corner {p u v w z : Int} (hp : 2≤p) (h : Adj p u v w z) : SquareAlternative p (u*z) := by
    have pp : 0 < p := by omega
    have lt := h.2.2.2.2.1
    have rt := h.2.2.2.2.2.1
    by_cases big : 1 < w^2-p*z^2
    · left
      apply from_gap (u:=u) (v:=v) pp (sqpos h.1) lt (by grind)
      rw [left_gap h]
      exact Int.mul_pos (Int.mul_pos (sqpos h.1) (Int.mul_pos pp (sqpos h.2.1))) (by omega)
    by_cases other : 1 < p*v^2-u^2
    · left
      apply from_gap (u:=w) (v:=z) pp (Int.mul_pos pp (sqpos h.2.2.2.1)) rt (by grind)
      rw [right_gap h]
      exact Int.mul_pos (Int.mul_pos (Int.mul_pos pp (sqpos h.2.2.2.1)) (sqpos h.2.2.1)) (by omega)
    by_cases large : 3≤p
    · exact Or.inl (unit_corner large h (by omega) (by omega))
    have p2 : p=2 := by omega
    subst p
    obtain ⟨_,_,_,_,_,_,det⟩ := h
    have l : u^2-2*v^2 = -1 := by omega
    have r : w^2-2*z^2 = 1 := by omega
    have norm : (u*w-2*v*z)^2 = 1 := by
      calc _ = (u^2-2*v^2)*(w^2-2*z^2)+2*(v*w-u*z)^2 := by grind
           _ = 1 := by rw [l,r,show v*w-u*z=1 by omega];decide
    right
    exact ⟨rfl,u*w+2*v*z,by
      calc 8*(u*z)*(u*z+1)+1 = 8*(u*z)*(v*w)+(u*w-2*v*z)^2 := by rw [norm,det]
           _ = _ := by grind⟩

  have cover {p a : Int} (hp : 2≤p)
      (irr : ∀ x y : Int, 0 < y → x^2 ≠ p*y^2) (fuel : Nat)
      (u v w z : Int) (adj : Adj p u v w z) (left : u*z≤a) (reach : a≤u*z+fuel) : SquareAlternative p a := by
    induction fuel generalizing u v w z with
    | zero =>
      have eq : a=u*z := by omega
      rw [eq];exact corner hp adj
    | succ k ih =>
      by_cases same : a=u*z
      · rw [same];exact corner hp adj
      have old := adj
      obtain ⟨pu,pv,pw,pz,l,r,det⟩ := adj
      have pp : 0 < p := by omega
      by_cases low : (u+w)^2 < p*(v+z)^2
      · have next : Adj p (u+w) (v+z) w z := ⟨by omega,by omega,pw,pz,low,r,by grind⟩
        have inc : u*z < (u+w)*z := by have := Int.mul_pos pw pz;grind
        by_cases early : a < (u+w)*z
        · left
          apply from_gap (u:=w) (v:=z) pp (Int.mul_pos pp (sqpos pz)) r (by grind)
          exact interior pp r (by omega) early (right_cap pp old) (right_cap pp next)
        · exact ih (u+w) (v+z) w z next (by omega) (by omega)
      · have ne := irr (u+w) (v+z) (by omega)
        have high : p*(v+z)^2 < (u+w)^2 := by omega
        have next : Adj p u v (u+w) (v+z) := ⟨pu,pv,by omega,by omega,l,high,by grind⟩
        have inc : u*z < u*(v+z) := by have := Int.mul_pos pu pv;grind
        by_cases early : a < u*(v+z)
        · left
          apply from_gap (u:=u) (v:=v) pp (sqpos pu) l (by grind)
          exact interior pp l (by omega) early (left_cap pp old) (left_cap pp next)
        · exact ih u v (u+w) (v+z) next (by omega) (by omega)

  have no_ratio {p : Nat} (ns : ∀ k : Nat, p≠k^2) (u v : Int) (pv : 0 < v) :
      u^2 ≠ (p:Int)*v^2 := by
    intro eq
    have eq' := congrArg Int.natAbs eq
    simp only [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_natCast] at eq'
    have pos : 0 < v.natAbs := by have := Int.natAbs_of_nonneg (show 0≤v by omega);omega
    have dvd : v.natAbs ∣ u.natAbs := (Nat.pow_dvd_pow_iff (n:=2) (by decide)).mp
      ⟨p,by rw [eq',Nat.mul_comm]⟩
    obtain ⟨m,hm⟩ := dvd
    apply ns m
    apply Nat.mul_left_cancel (Nat.pow_pos (n:=2) pos)
    calc v.natAbs^2*p = u.natAbs^2 := by rw [eq',Nat.mul_comm]
         _ = v.natAbs^2*m^2 := by rw [hm,Nat.mul_pow]

  -- Every possible exception has core 2 and satisfies a square condition.
  have core_dichotomy {p : Nat} (hp : 2≤p) (ns : ∀ k : Nat, p≠k^2) (a : Nat) (pa : 0 < a)
      (r : Nat) (lower : r^2 < p) (upper : p < (r+1)^2) : SquareAlternative p a := by
    have ir := no_ratio ns
    have hp' : 2≤(p:Int) := by omega
    have pp : 0 < (p:Int) := by omega
    have lo : (r:Int)^2 < p := by simpa only [← Int.natCast_pow] using Int.ofNat_lt.mpr lower
    have hi : (p:Int) < ((r:Int)+1)^2 := by
      simpa only [Int.natCast_pow,Int.natCast_succ] using Int.ofNat_lt.mpr upper
    have pr : 0 < (r:Int) := by
      by_cases z : r=0
      · subst r; simp at hi;omega
      · omega
    have adj : Adj p r 1 (r+1) 1 := ⟨pr,by decide,by omega,by decide,by simpa using lo,
      by simpa using hi,by grind⟩
    by_cases start : (r:Int) ≤ a
    · exact cover hp' ir a r 1 (r+1) 1 adj (by simpa using start) (by grind)
    have bound : ((r:Int)+1)^2 < 2*(p:Int) := by
      by_cases small : r=1
      · subst r;omega
      · have x : 2≤(r:Int) := by omega
        have ineq := Int.mul_nonneg (show 0≤(r:Int)-2 by omega) (show 0≤(r:Int) by omega)
        grind
    have one : 0 < gap p ((p:Int)*1^2) (((r:Int)+1)^2) 1 := by
      have extra := Int.mul_pos (show 0 < 2*(p:Int) by omega) (show 0 < 2*(p:Int)-((r:Int)+1)^2 by omega)
      unfold gap;grind
    left
    apply from_gap (L:=(p:Int)*1^2) (H:=((r:Int)+1)^2) (u:=(r:Int)+1) (v:=1) pp (by simpa using pp) (by simpa using hi) (by grind)
    by_cases first : a=1
    · subst a;exact one
    · exact interior pp (by simpa using hi) (by omega) (show (a:Int) < (r:Int)*1 by omega)
        (Int.le_of_lt one) (right_cap pp adj)
  have choose := core_dichotomy hp ns a ha (Nat.sqrt p) (by
    have le := Nat.sqrt_le p
    have ne := ns (Nat.sqrt p)
    rw [Nat.pow_two] at ne ⊢
    omega) (by simpa only [Nat.pow_two] using Nat.lt_succ_sqrt p)
  rcases choose with good | ⟨p2,b,hb⟩
  · exact Or.inl (natural_witnesses good)
  · right
    refine ⟨by omega,b.natAbs,?_⟩
    have eq : ((8*a*(a+1)+1:Nat):Int) = b^2 := by
      rw [Int.natCast_add,Int.natCast_mul,Int.natCast_mul,Int.natCast_add]
      exact hb
    simpa only [Int.natAbs_natCast,Int.natAbs_pow] using congrArg Int.natAbs eq

private theorem least_endpoint {d a : Nat} (hd : 0 < d) (ha : 0 < a)
    (radical : ∀ r, d ∣ r^2 → d ∣ r) :
    (d*a^2 < d*(a+1)^2 ∧ ∃ s, (d*a^2)*(d*(a+1)^2) = s^2) ∧
    ∀ k, d*a^2 < k → (∃ r, d*a^2*k = r^2) → d*(a+1)^2 ≤ k := by
  constructor
  · refine ⟨Nat.mul_lt_mul_of_pos_left ?_ hd, d*a*(a+1), ?_⟩
    · simp only [Nat.pow_two,Nat.succ_mul,Nat.mul_succ]; omega
    · simp only [Nat.pow_two]; ac_rfl
  · rintro k above ⟨r,hr⟩
    have ar : a ∣ r := (Nat.pow_dvd_pow_iff (n:=2) (by decide)).mp
      ⟨d*k,by rw [← hr]; ac_rfl⟩
    obtain ⟨v,rfl⟩ := ar
    have eq : d*k = v^2 := Nat.mul_left_cancel (Nat.pow_pos (n:=2) ha) (by
      calc a^2*(d*k) = d*a^2*k := by ac_rfl
           _ = (a*v)^2 := hr
           _ = a^2*v^2 := Nat.mul_pow _ _ _)
    obtain ⟨j,rfl⟩ := radical v ⟨k,eq.symm⟩
    have kj : k = d*j^2 := Nat.mul_left_cancel hd (by
      calc d*k = (d*j)^2 := eq
           _ = d*(d*j^2) := by simp only [Nat.pow_two]; ac_rfl)
    rw [kj] at above ⊢
    have more : a < j := by
      apply Classical.byContradiction
      intro h
      have q := Nat.mul_le_mul_left d (Nat.pow_le_pow_left (show j ≤ a by omega) 2)
      omega
    exact Nat.mul_le_mul_left d (Nat.pow_le_pow_left more 2)

private theorem root_residue (a b : Nat) (eq : 8*a*(a+1)+1=b^2) :
    b%4=1 ∨ b%4=3 := by
  have left : (8*a*(a+1)+1)%4=1 := by
    rw [show 8*a*(a+1)+1=4*(2*a*(a+1))+1 by grind];omega
  rw [eq,Nat.pow_mod] at left
  rcases (show b%4=0 ∨ b%4=1 ∨ b%4=2 ∨ b%4=3 by omega) with h|h|h|h
  · rw [h] at left;contradiction
  · exact Or.inl h
  · rw [h] at left;contradiction
  · exact Or.inr h

end

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a305709.main := by
  rintro ⟨j,B,p,h1⟩ ⟨k,C,q,h2⟩
  have hB := stepsSuffice p h1
  have hC := stepsSuffice q h2
  apply (Set.finite_Iic (2*(max B C)^2)).subset
  rintro n ⟨hn,hnonsquare,hfail⟩
  change n ≤ 2*(max B C)^2
  obtain ⟨d,t,hd,ht,hdt,hs⟩ := Nat.sq_mul_squarefree_of_pos hn
  have ne : n=d*t^2 := by rw [← hdt,Nat.mul_comm]
  rw [ne] at hnonsquare hfail ⊢
  have big : 2≤d := by
    by_cases one : d=1
    · subst d;exact False.elim (hnonsquare ⟨t,by rw [Nat.one_mul,Nat.pow_two]⟩)
    · omega
  have radical (r : Nat) (h : d ∣ r^2) : d ∣ r := (hs.dvd_pow_iff_dvd (n:=2) (by decide)).mp h
  have ns (k : Nat) : d ≠ k^2 := by
    intro bad
    have dvd := radical k (bad ▸ Nat.dvd_refl _)
    have kp : 0 < k := by
      by_cases z : k=0
      · subst k;simp at bad;omega
      · omega
    have le := Nat.le_of_dvd kp dvd
    by_cases one : k=1
    · subst k;simp at bad;omega
    · have twice := Nat.mul_le_mul_right k (show 2≤k by omega)
      rw [Nat.pow_two] at bad
      omega
  have endpoint := least_endpoint hd ht radical
  have nonempty : {k : ℕ | d*t^2 < k ∧ IsSquare (k * (d*t^2))}.Nonempty := by
    obtain ⟨lt,z,eq⟩ := endpoint.1
    exact ⟨d*(t+1)^2,lt,z,by rw [Nat.mul_comm,eq,Nat.pow_two]⟩
  have low : d*(t+1)^2 ≤ A072905 (d*t^2) := by
    have hmem := Nat.sInf_mem nonempty
    obtain ⟨lt,z,eq⟩ := hmem
    apply endpoint.2 _ lt
    exact ⟨z,by rw [Nat.mul_comm,eq,Nat.pow_two]⟩
  have noTriple : ¬ ∃ x y z : ℕ, d*t^2 < x ∧ x < y ∧ y < d*(t+1)^2 ∧ d*t^2*x*y=z^2 := by
    rintro ⟨x,y,z,hx,hy,hy',hz⟩
    have ay : a (d*t^2) ≤ y := Nat.sInf_le ⟨x,hx,hy,z,by rw [hz,Nat.pow_two]⟩
    omega
  rcases natural_dichotomy d t big ht ns with good | ⟨two,b,square⟩
  · exact False.elim (noTriple good)
  subst d
  by_cases small : t ≤ max B C
  · exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left small 2)
  exfalso
  rcases root_residue t b square with mod1|mod3
  · exact noTriple (hB t b (by omega) square mod1)
  · exact noTriple (hC t b (by omega) square mod3)

end OMA.R_oeis_a305709_R3
