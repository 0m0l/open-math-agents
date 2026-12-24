import OMAStatements.S_oeis_a358782

-- Credit: @Smart-turtle
-- Source: proofs/oeis-a358783.lean
-- Source: https://oeis.org/A358782
-- Source: https://oeis.org/A358783
-- Source: https://github.com/lefttosolve2/open-math-agents/issues/266869
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/919e00d67c59cc5c72c6646c55f2468a26ae9772/proofs/oeis-a358783.lean
/-!
Simple crossings in odd regular polygons
========================================

**Mathematical credit.** The short-chord bound, simultaneous squaring
and classification of exceptional orders follow the strategy of
Qianfanshuihe in PR #279525 (permanent source link above).
This is a fresh Lean implementation. The earlier construction in issue
number 266869 used a different reduction based on cyclotomic traces.

The three diameter equations of a hypothetical triple crossing
determine the point uniquely. All field conjugates must still give
intersections.
We bound the order of a chord disjoint from another one, then use
certified cosine inequalities to restrict the second chord.

Two further tests handle the remaining possibilities. First, a quadratic
bound on the number of images controls a shared endpoint. We test the
resulting finite grids by specializing an integral determinant. Second,
the orders 3 and 5 give equations for traces of roots of unity. Two
polynomial certificates modulo 91 suffice since a nontrivial root of
unity cannot reduce to 1 modulo 91 in the ring of algebraic integers.

The bounds are on relative orders. The number of polygon vertices
remains arbitrary throughout.
-/

namespace Crossing
open scoped ComplexConjugate
open Real
noncomputable section
variable {n m d k l : ℕ} {a b c u v w x y z : ℂ}

/-! ## Rotations and the field action -/

section
abbrev Sym := ℂ ≃+* ℂ
def rot (t : ℝ) := Complex.exp (t * Complex.I)
def gen (m : ℕ) := rot (2 * π / m)

lemma rot_abs (t : ℝ) : ‖rot t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma rot_add (s t : ℝ) : rot (s + t) = rot s * rot t := by
  simp only [rot, Complex.ofReal_add, add_mul, Complex.exp_add]

lemma rot_mul (t : ℝ) (k : ℕ) : rot t ^ k = rot (↑k * t) := by
  simp only [rot, ← Complex.exp_nat_mul, Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc]

lemma rot_re (t : ℝ) : (rot t).re = cos t := by
  simp [rot,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]

lemma generator (hn : 0 < n) : IsPrimitiveRoot (gen n) n := by
  simpa only [gen,rot, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_ofNat, div_mul_eq_mul_div] using Complex.isPrimitiveRoot_exp n hn.ne'

lemma absGen (n : ℕ) : ‖gen n‖ = 1 := rot_abs _
lemma nz (h : ‖z‖ = 1) : z ≠ 0 := by rintro rfl; simp at h
lemma inv_conj (h : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj,← Complex.sq_norm, h]; norm_num
lemma conj_inv (h : ‖z‖ = 1) : conj z = z⁻¹ := by
  exact eq_inv_of_mul_eq_one_right (inv_conj h)
lemma unit_coord (h : ‖z‖ = 1) : z.re^2+z.im^2=1 := by
  have hv := Complex.sq_norm z
  rw [h,Complex.normSq_apply] at hv
  nlinarith
lemma unit_sq (h : ‖z‖ = 1) : (z^2).re=2*z.re^2-1 := by
  rw [sq,Complex.mul_re]; nlinarith [unit_coord h]

lemma rootAbs (hn : Odd n) (h : z^n=1) : ‖z‖=1 :=
  Complex.norm_eq_one_of_pow_eq_one h hn.pos.ne'
lemma subOdd (hn : Odd n) (hm : m ∣ n) : Odd m :=
  Nat.coprime_two_left.mp (hn.coprime_two_left.of_dvd_right hm)
lemma rootOdd (hn : Odd n) (h : z^n=1) : Odd (orderOf z) :=
  subOdd hn (orderOf_dvd_of_pow_eq_one h)
lemma rootRaise (h : z^m=1) (hd : m ∣ n) : z^n=1 := by
  obtain ⟨i,rfl⟩ := hd
  rw [pow_mul,h,one_pow]
lemma rootDiv (h : z^n=1) (g : w^n=1) : (z/w)^n=1 := by rw [div_pow,h,g,div_one]
lemma rootMap (σ : Sym) (h : z^n=1) : σ z^n=1 := by rw [← map_pow,h,map_one]
lemma rootConj (hn : Odd n) (h : z^n=1) (σ : Sym) : σ (conj z)=conj (σ z) := by
  rw [conj_inv (rootAbs hn h),conj_inv (rootAbs hn (rootMap σ h)),map_inv₀]
lemma actOrder (σ : Sym) (z : ℂ) : orderOf (σ z) = orderOf z := by
  apply dvd_antisymm
  · exact orderOf_dvd_of_pow_eq_one (rootMap σ (pow_orderOf_eq_one z))
  · apply orderOf_dvd_of_pow_eq_one
    apply σ.injective
    rw [map_one,map_pow,pow_orderOf_eq_one]

lemma noOpposite (hn : Odd n) (ha : a^n=1) (hb : b^n=1) : a+b≠0 := by
  intro h
  rw [eq_neg_of_add_eq_zero_left h,hn.neg_pow,hb] at ha
  norm_num at ha

lemma sq_inj (hn : Odd n) (ha : a^n=1) (hb : b^n=1) (h : a^2=b^2) : a=b := by
  obtain h|h := sq_eq_sq_iff_eq_or_eq_neg.mp h
  · exact h
  · exact False.elim (noOpposite hn ha hb (by rw [h,neg_add_cancel]))

lemma expand_gen (hd : d ∣ n) (hd' : 0<d) (hn : 0<n) :
    gen n ^ (n / d) = gen d := by
  unfold gen
  rw [rot_mul,Nat.cast_div hd (by positivity)]
  congr 1
  field_simp

lemma to_index (h : z^n=1) (hn : 0<n) : ∃ j<n, gen n ^ j=z := by
  let : NeZero n := ⟨hn.ne'⟩
  exact (generator hn).eq_pow_of_pow_eq_one h

lemma order_ge (hn : Odd n) (ha : a^n=1) (hh : a≠1) : 3 ≤ orderOf a := by
  have h := mt orderOf_eq_one_iff.mp hh
  obtain ⟨t,ht⟩ := rootOdd hn ha
  omega
end

section
-- Extend a coefficient automorphism by fixing a transcendence basis.
lemma extendK (K : Type) [Field K] [Algebra K ℂ] (f : K ≃+* K) :
    ∃ σ : Sym, ∀ u : K, σ (algebraMap K ℂ u)=algebraMap K ℂ (f u) := by
  obtain ⟨ι,t,h⟩ := exists_isTranscendenceBasis' K ℂ
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis t h
  let R := Algebra.adjoin K (Set.range t)
  let g := h.1.aevalEquiv
  let e : R ≃+* R := g.symm.toRingEquiv.trans ((MvPolynomial.mapEquiv ι f).trans g.toRingEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ e, fun u => ?_⟩
  have ht (a : K) : algebraMap K ℂ a = algebraMap R ℂ (algebraMap K R a) := rfl
  rw [ht u,IsAlgClosure.equivOfEquiv_algebraMap,ht (f u)]
  apply congrArg (algebraMap R ℂ)
  change g (MvPolynomial.mapEquiv ι f (g.symm (algebraMap K R u))) = _
  rw [g.symm.commutes,MvPolynomial.mapEquiv_apply]
  change g (MvPolynomial.map f.toRingHom (MvPolynomial.C u)) = _
  rw [MvPolynomial.map_C]
  exact g.commutes (f u)

lemma sendPrimitive (hn : 0<n) (hx : IsPrimitiveRoot x n) (hy : IsPrimitiveRoot y n) :
    ∃ σ : Sym, σ x = y := by
  let K := algebraicClosure ℚ ℂ
  let : NeZero n := ⟨hn.ne'⟩
  let X : K := ⟨x, mem_algebraicClosure_iff.mpr (IsIntegral.of_pow (R:=ℚ) (x:=x) hn (by rw [hx.pow_eq_one]; exact isIntegral_one)).isAlgebraic⟩
  let Y : K := ⟨y, mem_algebraicClosure_iff.mpr (IsIntegral.of_pow (R:=ℚ) (x:=y) hn (by rw [hy.pow_eq_one]; exact isIntegral_one)).isAlgebraic⟩
  have lift {a : K} (ha : IsPrimitiveRoot (a:ℂ) n) : IsPrimitiveRoot a n := by
    constructor
    · apply Subtype.ext; simpa using ha.pow_eq_one
    · intro i hi; exact ha.dvd_of_pow_eq_one i (by simpa using congrArg K.val hi)
  have I := Polynomial.cyclotomic.irreducible_rat hn
  have h : IsConjRoot ℚ Y X := by
    exact ((lift (a:=Y) hy).minpoly_eq_cyclotomic_of_irreducible I).symm.trans
      ((lift (a:=X) hx).minpoly_eq_cyclotomic_of_irreducible I)
  let : IsAlgClosure ℚ K := algebraicClosure.isAlgClosure ℚ ℂ
  let : Normal ℚ K := IsAlgClosure.normal ℚ K
  obtain ⟨f,hf⟩ := h.exists_algEquiv
  obtain ⟨σ,hσ⟩ := extendK K f.toRingEquiv
  exact ⟨σ,(hσ X).trans (congrArg (algebraMap K ℂ) hf)⟩

lemma turnAll (hn : 0<n) (hk : k.Coprime n) :
    ∃ σ : Sym, ∀ a : ℂ, a^n=1 → σ a=a^k := by
  obtain ⟨σ,hσ⟩ := sendPrimitive hn (generator hn) ((generator hn).pow_of_coprime k hk)
  refine ⟨σ,fun a ha => ?_⟩
  obtain ⟨i,_,rfl⟩ := to_index ha hn
  rw [map_pow,hσ,pow_right_comm]

lemma squareAll (hn : Odd n) : ∃ σ : Sym, ∀ a : ℂ, a^n=1 → σ a=a^2 :=
  turnAll hn.pos hn.coprime_two_left
end

/-! ## Transport of incidence -/

section
def onD (a b z : ℂ) : Prop := ‖2*z-(a+b)‖=‖a-b‖

lemma onD.rev (h : onD a b z) : onD b a z := by
  simpa only [onD,add_comm b a,norm_sub_rev b a] using h

lemma onD.scale (h : onD a b z) (u : ℂ) : onD (a/u) (b/u) (z/u) := by
  unfold onD at *
  rw [← mul_div_assoc,← add_div,← sub_div,← sub_div,norm_div,norm_div,h]

lemma ns (z : ℂ) : (↑(‖z‖^2) : ℂ)=z*conj z := by
  rw [Complex.mul_conj,Complex.sq_norm]

lemma onPoly : onD a b z ↔ (z-a)*(conj z-conj b)+(z-b)*(conj z-conj a)=0 := by
  unfold onD
  rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2:ℕ)≠0),
    ← Complex.ofReal_inj,ns,ns]
  simp only [map_sub,map_add,map_mul,map_ofNat]
  constructor <;> intro h
  · linear_combination h / 2
  · linear_combination 2*h

def axis (s r z w : ℂ) := (s-z)*(r-w) = 2-z*w

lemma onAxis (ha : ‖a‖=1) (hb : ‖b‖=1) :
    onD a b z ↔ axis (a+b) (conj (a+b)) z (conj z) := by
  rw [onPoly,axis,map_add]
  constructor <;> intro h
  · linear_combination h + inv_conj ha + inv_conj hb
  · linear_combination h - inv_conj ha - inv_conj hb

def area (s t r : ℂ) :=
  (s-t)*(conj s-conj r)-(s-r)*(conj s-conj t)

set_option maxHeartbeats 900000 in
lemma area_nonzero (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (ha : axis a (conj a) z (conj z)) (hb : axis b (conj b) z (conj z))
    (hc : axis c (conj c) z (conj z)) : area a b c ≠ 0 := by
  unfold axis at *
  have ne : 2-z*conj z ≠ 0 := by
    intro h
    have eq {s : ℂ} (e : (s-z)*(conj s-conj z)=2-z*conj z) : s=z := by
      rcases mul_eq_zero.mp (e.trans h) with h|h
      · exact sub_eq_zero.mp h
      · exact (starRingEnd ℂ).injective (sub_eq_zero.mp h)
    exact hab ((eq ha).trans (eq hb).symm)
  intro h
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero ne (sub_ne_zero.mpr hab))
    (sub_ne_zero.mpr hac)) (sub_ne_zero.mpr hbc)
  unfold area at h
  linear_combination (b-z)*(c-z)*(c-b)*ha + (a-z)*(c-z)*(a-c)*hb +
    (a-z)*(b-z)*(b-a)*hc - (a-z)*(b-z)*(c-z)*h

lemma axis_unique {w' : ℂ} (h : area a b c ≠ 0)
    (ha : axis a (conj a) z w) (hb : axis b (conj b) z w)
    (hc : axis c (conj c) z w) (ha' : axis a (conj a) x w')
    (hb' : axis b (conj b) x w') (hc' : axis c (conj c) x w') : z=x := by
  unfold axis at *
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show area a b c * (z-x)=0 from ?_)).resolve_left h
  unfold area
  linear_combination (b-c)*(ha-ha')+(c-a)*(hb-hb')+(a-b)*(hc-hc')

lemma axis.flip (h : axis a (conj a) z w) : axis a (conj a) (conj w) (conj z) := by
  unfold axis at *
  simpa [map_ofNat,mul_comm] using congrArg (starRingEnd ℂ) h

lemma onMap (hn : Odd n) (σ : Sym) (ha : a^n=1) (hb : b^n=1)
    (h : onD a b z) : axis (σ (a+b)) (conj (σ (a+b))) (σ z) (σ (conj z)) := by
  have g := (onAxis (rootAbs hn ha) (rootAbs hn hb)).mp h
  unfold axis at *
  simpa only [map_mul,map_sub,map_ofNat,map_add,rootConj hn ha,rootConj hn hb]
    using congrArg σ g

lemma onPush (hn : Odd n) (σ : Sym) (ha : a^n=1) (hb : b^n=1)
    (h : onD a b z) (hh : σ (conj z) = conj (σ z)) : onD (σ a) (σ b) (σ z) := by
  apply (onAxis (rootAbs hn (rootMap σ ha)) (rootAbs hn (rootMap σ hb))).mpr
  simpa only [map_add,hh] using onMap hn σ ha hb h

def travels (z : ℂ) := ∀ σ : Sym, σ (conj z)=conj (σ z)

lemma twirl (hn : Odd n) {s t : ℂ}
    (ha : a^n=1) (hb : b^n=1) (hx : x^n=1) (hy : y^n=1)
    (hs : s^n=1) (ht : t^n=1)
    (h₁ : onD a b z) (h₂ : onD x y z) (h₃ : onD s t z)
    (h₁₂ : a+b≠x+y) (h₁₃ : a+b≠s+t) (h₂₃ : x+y≠s+t) :
    travels z := by
  intro σ
  have hd := area_nonzero h₁₂ h₁₃ h₂₃
    ((onAxis (rootAbs hn ha) (rootAbs hn hb)).mp h₁)
    ((onAxis (rootAbs hn hx) (rootAbs hn hy)).mp h₂)
    ((onAxis (rootAbs hn hs) (rootAbs hn ht)).mp h₃)
  have ee : area (σ (a+b)) (σ (x+y)) (σ (s+t)) ≠ 0 := by
    simpa only [area,map_mul,map_sub,map_add,rootConj hn ha,rootConj hn hb,
      rootConj hn hx,rootConj hn hy,rootConj hn hs,rootConj hn ht] using
      (map_ne_zero_iff σ σ.injective).mpr hd
  have A := onMap hn σ ha hb h₁
  have B := onMap hn σ hx hy h₂
  have C := onMap hn σ hs ht h₃
  simpa using congrArg (starRingEnd ℂ) (axis_unique ee A.flip B.flip C.flip A B C)

def orbit (a b x y : ℂ) := ∀ σ : Sym, ∃ w, onD (σ a) (σ b) w ∧ onD (σ x) (σ y) w

lemma orbit.move (o : orbit a b x y) (σ : Sym) : orbit (σ a) (σ b) (σ x) (σ y) :=
  fun τ => o (σ.trans τ)
lemma orbit.shift (o : orbit a b x y) (u : ℂ) : orbit (a/u) (b/u) (x/u) (y/u) := by
  intro σ
  obtain ⟨z,f,g⟩ := o σ
  simp only [map_div₀]
  exact ⟨_,f.scale (σ u),g.scale (σ u)⟩
lemma orbit.inter (o : orbit a b x y) : orbit x y a b := by
  intro σ
  obtain ⟨z,f,g⟩ := o σ
  exact ⟨z,g,f⟩
lemma orbit.rev (o : orbit a b x y) : orbit a b y x := by
  intro σ
  obtain ⟨z,f,g⟩ := o σ
  exact ⟨z,f,g.rev⟩
end

/-! ## Metric constraints on a pair of chords -/

section
-- Lengths from a point e on the unit circle to the two ends of a second chord.
-- h is the distance of its midpoint to the origin.  A common point is within B of e.
structure Lens (A C h D B : ℝ) : Prop where
  nn : 0 ≤ h
  dn : 0 ≤ D
  tri : D ≤ A + C
  diam : D^2 + 4*h^2 = 4
  bound : h*A*C ≤ B*(D+B)
  side : D^2=A^2+C^2-2*h*A*C ∨
    (D^2=A^2+C^2+2*h*A*C ∧ (2*B ≤ D → h*A*C ≤ B*(D-B)))

variable {A C H D B t : ℝ}
set_option maxHeartbeats 4000000 in
lemma Lens.small (s : Lens A C H D B) (sH : 1/2 ≤ H) (b : 0 < B) (b' : B ≤ 0.224)
    (a : 8/3*B ≤ A) (c : 8/3*B ≤ C) : False := by
  have r := s.diam
  have i := s.tri
  have dn := s.dn
  have hv := s.bound
  have bp : 0 < 8/3*B := by linarith
  have ap : 0 < A := by linarith
  have cp : 0 < C := by linarith
  rcases s.side with h|⟨h,j⟩
  · have V (x y : ℝ) (hx : 8/3*B ≤ x) (hy : 8/3*B ≤ y)
        (hs : x ≤ y) (h₁ : D^2=x^2+y^2-2*H*x*y) (h₂ : H*x*y ≤ B*(D+B)) : False := by
      have xp : 0<x := by linarith
      have yp : 0<y := by linarith
      have hD : D ≤ y := by
        nlinarith [mul_nonneg (sub_nonneg.mpr sH) (mul_pos xp yp).le,
          mul_le_mul_of_nonneg_left hs xp.le]
      have hu : 8/3*H*y ≤ y+B := by
        apply le_of_mul_le_mul_left _ b
        nlinarith [mul_le_mul_of_nonneg_left hx (mul_nonneg (le_trans (by norm_num) sH) yp.le),
          mul_le_mul_of_nonneg_left hD b.le]
      have hh : H < 0.52 := by nlinarith
      have hd : D ≤ 3*B := by nlinarith
      nlinarith
    rcases le_total A C with h'|h'
    · exact V A C a c h' h hv
    · exact V C A c a h' (by nlinarith) (by nlinarith)
  · have db : 2*B ≤ D := by nlinarith [show 0<H*A*C from mul_pos (mul_pos (by linarith) ap) cp]
    have low := j db
    have ha : 0 ≤ (A-8/3*B)*(C-8/3*B) := mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr c)
    have hh : H < 0.61 := by
      by_contra! he
      nlinarith [mul_nonneg (sub_nonneg.mpr he) (mul_pos ap cp).le, mul_le_mul_of_nonneg_left i b.le,
        mul_le_mul_of_nonneg_left a b.le, mul_le_mul_of_nonneg_left c b.le]
    have c0 : 2.47-1.5*H ≤ D := by nlinarith [mul_nonneg (sub_nonneg.mpr sH) (sub_nonneg.mpr hh.le)]
    have h0 : H*(8/3*D-64/9*B) ≤ D-B := by
      apply le_of_mul_le_mul_left _ b
      have hh' : 0≤H := s.nn
      nlinarith [mul_nonneg hh' ha,mul_le_mul_of_nonneg_left i (mul_nonneg hh' b.le)]
    nlinarith [mul_nonneg (show 0≤8/3*H-1 by linarith) (sub_nonneg.mpr c0),
      mul_nonneg (show 0≤64/9*H-1 by linarith) (sub_nonneg.mpr b'),
      mul_nonneg (sub_nonneg.mpr sH) (sub_nonneg.mpr hh.le)]

set_option maxHeartbeats 1200000 in
lemma lens_extra (s : Lens A C H D B) (hh : 0.8 ≤ H) (hb : 0<B)
    (ha : B ≤ 0.56*A) (hc : 8/3*B ≤ C) : False := by
  have ap : 0<A := by linarith
  have cp : 0<C := by linarith
  have hp : 0<H := by linarith
  have G : 0.8*A*C ≤ H*A*C := by
    nlinarith [mul_le_mul_of_nonneg_right hh (mul_pos ap cp).le]
  rcases s.side with h|⟨h,f⟩
  · rcases le_total A C with h'|h'
    · have d : D ≤ C := by nlinarith [mul_le_mul_of_nonneg_left h' ap.le]
      nlinarith [s.bound,mul_le_mul_of_nonneg_right ha cp.le,
        mul_le_mul_of_nonneg_left d hb.le,mul_le_mul_of_nonneg_left hc hb.le]
    · have d : D ≤ A := by nlinarith [mul_le_mul_of_nonneg_left h' cp.le]
      nlinarith [s.bound,mul_le_mul_of_nonneg_right hc ap.le,
        mul_le_mul_of_nonneg_left d hb.le,mul_le_mul_of_nonneg_left ha hb.le]
  · have db : 2*B ≤ D := by nlinarith [s.dn,mul_pos ap cp]
    nlinarith [f db, mul_le_mul_of_nonneg_left s.tri hb.le,
      mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hc),mul_le_mul_of_nonneg_left ha hb.le,
      mul_le_mul_of_nonneg_left hc hb.le, mul_le_mul_of_nonneg_left hc ap.le, mul_le_mul_of_nonneg_left ha cp.le]

lemma chord_sum (x y : ℂ) : ‖x+y‖^2 + ‖x-y‖^2 = 2*‖x‖^2+2*‖y‖^2 := by
  simp only [Complex.sq_norm,Complex.normSq_add,Complex.normSq_sub]; ring

lemma chord_power_id (hz : ‖z‖=1) (hx : ‖x‖=1) (hy : ‖y‖=1) :
    |‖z-x‖^2+‖z-y‖^2-‖x-y‖^2|=‖z-x‖*‖z-y‖*‖x+y‖ := by
  have id : ((↑(‖z-x‖^2+‖z-y‖^2-‖x-y‖^2) : ℂ))*(z*x*y) =
      -(z-x)*(z-y)*(x+y) := by
    simp only [Complex.ofReal_sub,Complex.ofReal_add,ns,map_sub]
    linear_combination (2*z-x-y)*x*y*inv_conj hz +
      (y-z)*z*y*inv_conj hx + (x-z)*z*x*inv_conj hy
  simpa only [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,hz,hx,hy,mul_one] using congrArg norm id

lemma lens_make (hz : ‖z‖=1) (hx : ‖x‖=1) (hy : ‖y‖=1)
    (h : onD x y w) (hb : ‖2*z-2*w‖ ≤ 2*B) :
    Lens ‖z-x‖ ‖z-y‖ (‖x+y‖/2) ‖x-y‖ B := by
  let P := ‖2*z-(x+y)‖
  have hP : 0 ≤ P := norm_nonneg _
  have I : |P-‖x-y‖| ≤ 2*B := by
    unfold P
    rw [← show ‖2*w-(x+y)‖=‖x-y‖ from h]
    apply (abs_norm_sub_norm_le _ _).trans
    rwa [sub_sub_sub_cancel_right]
  have par : P^2 + ‖x-y‖^2=2*‖z-x‖^2+2*‖z-y‖^2 := by
    have e := chord_sum (z-x) (z-y)
    rw [show z-x+(z-y)=2*z-(x+y) by ring,show z-x-(z-y)=-(x-y) by ring,norm_neg] at e
    exact e
  have tr : ‖x-y‖ ≤ ‖z-x‖ + ‖z-y‖ := by
    simpa [sub_add_sub_cancel,norm_sub_rev x z] using norm_add_le (x-z) (z-y)
  have hB := (abs_nonneg _).trans I
  have hD := norm_nonneg (x-y)
  have hh := chord_power_id hz hx hy
  have p1 := (abs_le.mp I).1
  have p2 := (abs_le.mp I).2
  have p3 := chord_sum x y
  rw [hx,hy] at p3
  refine ⟨by positivity,hD,tr,by linarith,?_,?_⟩
  · rcases le_total 0 (‖z-x‖^2+‖z-y‖^2-‖x-y‖^2) with hd|hd
    · rw [abs_of_nonneg hd] at hh; nlinarith
    · rw [abs_of_nonpos hd] at hh
      nlinarith [mul_nonneg (show 0≤P-‖x-y‖+2*B by linarith) (show 0≤P+‖x-y‖ by linarith)]
  · rcases le_total 0 (‖z-x‖^2+‖z-y‖^2-‖x-y‖^2) with hd|hd
    · rw [abs_of_nonneg hd] at hh; left; linarith
    rw [abs_of_nonpos hd] at hh
    refine Or.inr ⟨by linarith,fun hdb => ?_⟩
    nlinarith [mul_nonneg (show 0≤P-‖x-y‖+2*B by linarith)
      (show 0≤P+‖x-y‖-2*B by nlinarith)]
end

section
def ang (m : ℕ) : ℝ := π / m
def tip (m : ℕ) := rot (ang m)
def gap (t : ℝ) := t + t^2/2
def radius (m : ℕ) := 8/3 * gap (2 * ang m)

lemma tip2 (m : ℕ) : tip m ^ 2 = gen m := by
  simp only [tip,ang,gen,rot_mul,Nat.cast_ofNat,mul_div_assoc]
lemma tipU (m : ℕ) : ‖tip m‖=1 := rot_abs _
lemma tipM (hm : 0 < m) : tip m ^ m = -1 := by
  rw [tip,rot_mul,ang,mul_div_cancel₀ _ (by positivity),rot,Complex.exp_pi_mul_I]

lemma chord (t : ℝ) : ‖1-rot t ^ 2‖ = 2 * |sin t| := by
  apply (pow_left_inj₀ (by positivity) (by positivity) (by decide : (2:ℕ)≠0)).mp
  rw [mul_pow,sq_abs,Complex.sq_norm,Complex.normSq_sub,Complex.normSq_one,
    ← Complex.sq_norm,norm_pow,rot_abs,one_mul,Complex.conj_re,unit_sq (rot_abs _),rot_re]
  nlinarith [sin_sq_add_cos_sq t]

lemma proj (t : ℝ) : ‖1-rot t‖^2 = 2-2*cos t := by
  rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_one,← Complex.sq_norm,rot_abs,
    one_mul,Complex.conj_re,rot_re];ring

lemma gen_chord (m i : ℕ) : ‖1-gen m ^ i‖ = 2*|sin (i * ang m)| := by
  rw [← tip2, pow_right_comm,tip,rot_mul,chord]

lemma gapNear {t : ℝ} (ht : 0 ≤ t) (h : onD 1 (rot t ^ 2) z) :
    ‖2 * rot t - 2*z‖ ≤ 2*gap t := by
  have g := dist_triangle (2 * rot t) (1 + rot t^2) (2*z)
  simp only [dist_eq_norm] at g
  rw [norm_sub_rev (1+_) _,show ‖2*z-(1+rot t ^ 2)‖=‖1-rot t ^ 2‖ from h,
    show 2*rot t-(1+rot t^2) = -(1-rot t)^2 by ring,norm_neg,norm_pow,proj,chord] at g
  have hs := abs_sin_le_abs (x:=t)
  rw [abs_of_nonneg ht] at hs
  unfold gap
  linarith [one_sub_sq_div_two_le_cos (x:=t)]

lemma ang_bounds (hm : 31 ≤ m) : 0<ang m ∧ ang m < 0.1014 := by
  have u : (31:ℝ) ≤ m := by exact_mod_cast hm
  unfold ang
  exact ⟨by positivity,(div_lt_iff₀ (by positivity : 0<(m:ℝ))).mpr (by linarith [pi_lt_d20])⟩

lemma gap_bounds (hm : 31 ≤ m) :
    0<gap (ang m) ∧ gap (ang m)<0.107 ∧ 2*gap (ang m) ≤ gap (2*ang m) ∧
    gap (2*ang m)<0.224 ∧ radius m < 0.6 ∧ radius m < 2*sin (3*ang m) := by
  obtain ⟨p,q⟩ := ang_bounds hm
  have e : (ang m)^3 < 0.1014^2*ang m := by
    nlinarith [mul_lt_mul_of_pos_right (show ang m ^ 2 < 0.1014^2 by nlinarith) p]
  have u := sin_gt_sub_cube (show 0 < 3*ang m by positivity)
  unfold radius gap
  refine ⟨by positivity,by nlinarith,by nlinarith,by nlinarith,by nlinarith,?_⟩
  nlinarith [mul_lt_mul_of_pos_right q p]

lemma spread (hu : ‖u‖=1) (hv : ‖v‖=1) :
    ‖u^2+v^2‖ / 2 = |2*(‖u+v‖/2)^2-1| := by
  have eq : (u^2+v^2)=(u*v)*(↑(‖u+v‖^2)-2) := by
    rw [ns,map_add]
    linear_combination -v*(u+v)*inv_conj hu-u*(u+v)*inv_conj hv
  rw [eq,norm_mul,norm_mul,hu,hv,one_mul,one_mul,
    show (↑(‖u+v‖^2)-2:ℂ)=Complex.ofReal (‖u+v‖^2-2) by push_cast; rfl,
    Complex.norm_real,Real.norm_eq_abs,
    show 2*(‖u+v‖/2)^2-1=(‖u+v‖^2-2)/2 by ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]

lemma close_sq (m : ℕ) (hu : ‖u‖=1) : ‖gen m-u^2‖ ≤ 2*‖tip m-u‖ := by
  rw [← tip2,sq_sub_sq,norm_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [norm_add_le (tip m) u,tipU m])
    (norm_nonneg _)

def Near (m : ℕ) (u : ℂ) := ‖gen m-u^2‖ < radius m

lemma lenses (hm : 31 ≤ m) (hn : Odd n) (hd : m ∣ n) (ha : a^n=1) (hb : b^n=1)
    (o : orbit 1 (gen m) a b) :
    Lens ‖tip m-a‖ ‖tip m-b‖ (‖a+b‖/2) ‖a-b‖ (gap (ang m)) ∧
    Lens ‖gen m-a^2‖ ‖gen m-b^2‖ (‖a^2+b^2‖/2) ‖a^2-b^2‖ (gap (2*ang m)) := by
  have ua := rootAbs hn ha
  have ub := rootAbs hn hb
  have p := (ang_bounds hm).1
  constructor
  · obtain ⟨z,h,g⟩ := o (RingEquiv.refl ℂ)
    change onD 1 (gen m) z at h
    rw [← tip2] at h
    exact lens_make (tipU m) ua ub g (gapNear p.le h)
  obtain ⟨σ,f⟩ := squareAll hn
  obtain ⟨z,h,g⟩ := o σ
  rw [map_one,f _ (rootRaise (generator (show 0 < m by omega)).pow_eq_one hd)] at h
  rw [f _ ha,f _ hb] at g
  have e : gen m = rot (2 * ang m) := by unfold gen ang;rw [mul_div_assoc]
  rw [e] at h ⊢
  exact lens_make (rot_abs _) (by rw [norm_pow,ua,one_pow]) (by rw [norm_pow,ub,one_pow]) g
    (gapNear (by positivity) h)

lemma split_near (hm : 31 ≤ m) (hn : Odd n) (hd : m ∣ n) (ha : a^n=1) (hb : b^n=1)
    (o : orbit 1 (gen m) a b) : Near m a ∨ Near m b := by
  obtain ⟨s,t⟩ := lenses hm hn hd ha hb o
  obtain ⟨p,q,r,g,_⟩ := gap_bounds hm
  unfold Near radius
  by_contra! h
  by_cases e : 1/2 ≤ ‖a+b‖/2
  · apply s.small e p (by linarith)
    · linarith [close_sq m (rootAbs hn ha),h.1]
    · linarith [close_sq m (rootAbs hn hb),h.2]
  apply t.small _ (by linarith) g.le h.1 h.2
  rw [spread (rootAbs hn ha) (rootAbs hn hb)]
  exact le_trans (by nlinarith [norm_nonneg (a+b)]) (neg_le_abs _)
end

/-! ## Bounding the orbit in a short arc -/

section
def fixes (m : ℕ) (σ : Sym) := ∀ x : ℂ, x^m=1 → σ x=x
def locked (m : ℕ) (c : ℝ) (u w : ℂ) :=
  ∀ σ : Sym, fixes m σ → c < (w*σ u).re

variable {q p r j : ℕ} {c₀ : ℝ}
lemma actShift (hq : 0<q) (hp : 0<p) (hi : (1+q*j).Coprime p) :
    ∃ σ : Sym, fixes q σ ∧ ∀ a : ℂ, a^(q*p)=1 → σ a=a*(a^q)^j := by
  have e := (Nat.coprime_add_mul_left_left 1 q j).mpr (Nat.coprime_one_left _)
  obtain ⟨σ,f⟩ := turnAll (Nat.mul_pos hq hp) (e.mul_right hi)
  refine ⟨σ,?_,?_⟩
  · intro a ha
    rw [f _ (rootRaise ha (dvd_mul_right q p)),pow_add,pow_mul,ha,one_pow,pow_one,mul_one]
  · intro a ha
    rw [f _ ha,pow_add,pow_mul,pow_one]

lemma omitOne (hp : p.Prime) (q : ℕ) :
    ∃ i<p, ∀ j<p, j≠i → (1+q*j).Coprime p := by
  by_cases h : ∃ i<p, p ∣ 1+q*i
  · obtain ⟨i,hi,hd⟩ := h
    refine ⟨i,hi,fun j hj e => (hp.coprime_iff_not_dvd.mpr fun dj => e ?_).symm⟩
    have nq : ¬p∣q := by
      intro hq
      exact hp.not_dvd_one ((Nat.dvd_add_left (Nat.dvd_mul_right_of_dvd hq i)).mp hd)
    have hj' : 1+q*j ≡ 1+q*i [MOD p] := by
      change _ % _ = _ % _
      rw [Nat.mod_eq_zero_of_dvd hd,Nat.mod_eq_zero_of_dvd dj]
    exact ((Nat.ModEq.add_left_cancel (Nat.ModEq.refl 1) hj').cancel_left_of_coprime
      (hp.coprime_iff_not_dvd.mpr nq)).eq_of_lt_of_lt hj hi
  exact ⟨0,hp.pos,fun j hj _ => (hp.coprime_iff_not_dvd.mpr (fun f => h ⟨j,hj,f⟩)).symm⟩

lemma by_divisor {σ : Sym} (h : fixes q σ) (d : m ∣ q) : fixes m σ :=
  fun x hx => h x (rootRaise hx d)

lemma allowedAll (h : p ∣ q) (i : ℕ) : (1+q*i).Coprime p := by
  exact ((Nat.coprime_add_mul_left_left 1 q i).mpr (Nat.coprime_one_left _)).of_dvd_right h

-- Bracket the opposite direction by two successive points of a regular polygon.
lemma bracket (hp : 3 ≤ p) (h : ‖z‖=1) :
    ∃ x y : ℂ, x^p=1 ∧ y^p=1 ∧ x≠y ∧
      (z*x).re ≤ -cos (2*π/p) ∧ (z*y).re ≤ -cos (2*π/p) ∧
      ((z*x).re ≤ -cos (π/p) ∨ (z*y).re ≤ -cos (π/p)) := by
  let t := 2*π/(p:ℝ)
  have hpp : (3:ℝ) ≤ p := by exact_mod_cast hp
  have h₀ : 0<t := by dsimp [t]; positivity
  have hπ : t ≤ π := by unfold t; rw [div_le_iff₀ (by positivity : (0:ℝ)<p)];nlinarith [pi_pos]
  have hw : rot z.arg = z := by simpa [rot,h] using Complex.norm_mul_exp_arg_mul_I z
  let j := ⌊(π-z.arg)/t⌋₊
  have lo : (j:ℝ)*t ≤ π-z.arg := (le_div_iff₀ h₀).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr (Complex.arg_le_pi z)) h₀.le))
  have hi : π-z.arg < (j+1:ℝ)*t := (div_lt_iff₀ h₀).mp (Nat.lt_floor_add_one _)
  have gf := generator (show 0 < p by omega)
  let a := π-z.arg-j*t
  have aa : 0≤a := by unfold a;linarith
  have ab : a≤t := by unfold a;linarith
  have E (k : ℕ) : (z*gen p^k).re = -cos (π-z.arg-k*t) := by
    calc
      _ = (rot (z.arg+k*t)).re := by
        rw [rot_add,hw,gen,rot_mul]
      _ = _ := by rw [rot_re,sub_sub,cos_pi_sub,neg_neg]
  refine ⟨gen p^j,gen p^(j+1),by rw [pow_right_comm,gf.pow_eq_one,one_pow],
    by rw [pow_right_comm,gf.pow_eq_one,one_pow],?_,?_,?_,?_⟩
  · intro he
    rw [pow_succ] at he
    exact gf.ne_one (by omega) (mul_left_cancel₀ (pow_ne_zero _ (nz (absGen p))) (by rw [mul_one]; exact he.symm))
  · rw [E];exact neg_le_neg (cos_le_cos_of_nonneg_of_le_pi aa hπ ab)
  · rw [E,Nat.cast_add,Nat.cast_one,show π-z.arg-(↑j+1)*t = -(t-a) by unfold a;ring,cos_neg]
    exact neg_le_neg (cos_le_cos_of_nonneg_of_le_pi (by linarith) hπ (by linarith))
  · rw [E,E,Nat.cast_add,Nat.cast_one,show π-z.arg-(↑j+1)*t = -(t-a) by unfold a;ring,cos_neg]
    have eq : π/p=t/2 := by unfold t;ring
    rw [eq]
    change -cos a ≤ _ ∨ _
    rcases le_total a (t/2) with hq|hq
    · left;exact neg_le_neg (cos_le_cos_of_nonneg_of_le_pi aa (by linarith) hq)
    right;exact neg_le_neg (cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith))

lemma lock_act (h : locked m c₀ u w) (hm : 0 < m) (hk : 0<orderOf (u^m))
    (hd : p ∣ orderOf (u^m)) (hp : 0<p) :
    let q := m*(orderOf (u^m)/p)
    ∃ v : ℂ, IsPrimitiveRoot v p ∧ ∀ i : ℕ, (1+q*i).Coprime p → c₀ < (w*u*v^i).re := by
  intro q
  have hp' : IsPrimitiveRoot (u^q) p := by
    rw [IsPrimitiveRoot.iff_orderOf, show q=m*(orderOf (u^m)/p) from rfl,pow_mul]
    exact orderOf_pow_orderOf_div hk.ne' hd
  have hq : 0<q := Nat.mul_pos hm (Nat.div_pos (Nat.le_of_dvd hk hd) hp)
  refine ⟨_,hp',fun i hi => ?_⟩
  obtain ⟨σ,f,g⟩ := actShift hq hp hi
  have he := h σ (by_divisor f (dvd_mul_right m _))
  rwa [g u (by rw [pow_mul,hp'.pow_eq_one]),←mul_assoc] at he

lemma lock_cut (h : locked m c₀ u w) (hm : 0 < m) (hk : 0<orderOf (u^m))
    (hu : ‖u‖=1) (hw : ‖w‖=1) (hd : p ∣ orderOf (u^m)) (hp : 3 ≤ p) :
    (p.Prime → c₀ < -cos (2*π/p)) ∧
    ((∀ i : ℕ, (1+m*(orderOf (u^m)/p)*i).Coprime p) → c₀ < -cos (π/p)) := by
  have hp' : 0<p := by omega
  let : NeZero p := ⟨hp'.ne'⟩
  obtain ⟨v,hv,g⟩ := lock_act h hm hk hd hp'
  obtain ⟨x,y,hx,hy,hxy,h1,h2,h3⟩ := bracket hp (show ‖w*u‖=1 by rw [norm_mul,hu,hw,one_mul])
  obtain ⟨i,hi,rfl⟩ := hv.eq_pow_of_pow_eq_one hx
  obtain ⟨j,hj,rfl⟩ := hv.eq_pow_of_pow_eq_one hy
  constructor
  · intro pp
    obtain ⟨b,_,hb⟩ := omitOne pp (m*(orderOf (u^m)/p))
    by_cases hh : i=b
    · exact (g j (hb j hj (by intro e;rw [hh,e] at hxy;contradiction))).trans_le h2
    exact (g i (hb i hi hh)).trans_le h1
  · intro ha
    exact h3.elim (fun e => (g i (ha i)).trans_le e) (fun e => (g j (ha j)).trans_le e)
end

section
-- A positive-width arc containing a complete relative orbit bounds its degree.
def allowance (m : ℕ) (c : ℝ) (d : ℕ) : Prop :=
  (c=1/2 ∧ d=1) ∨ (c = -0.3 ∧ d=3) ∨
  (c = -0.4 ∧ d=5 ∧ 3 ∣ m) ∨ (c = -0.7 ∧ d=15 ∧ 21 ∣ m)

lemma prime_gap {r : ℕ} (h : ¬ r ∣ d) :
    ∃ p, p.Prime ∧ p ∣ r ∧ (p ∣ d → p ∣ r/p) := by
  have a := Nat.gcd_dvd_left r d
  have b := Nat.gcd_dvd_right r d
  have ne : r/r.gcd d ≠ 1 := by
    intro e
    have c := Nat.div_mul_cancel a
    rw [e,one_mul] at c
    exact h (c ▸ b)
  obtain ⟨p,hp,x⟩ := Nat.exists_prime_and_dvd ne
  have f := dvd_trans x (Nat.div_dvd_of_dvd a)
  refine ⟨p,hp,f,fun g => (Nat.dvd_div_iff_mul_dvd f).mpr ?_⟩
  exact dvd_trans (Nat.mul_dvd_mul (Nat.dvd_gcd f g) (dvd_refl p)) ((Nat.dvd_div_iff_mul_dvd a).mp x)

lemma lowCos {t : ℝ} (ht : 0≤t) (ht' : t ≤ 2*π/3) : -cos t ≤ 1/2 := by
  have h := cos_le_cos_of_nonneg_of_le_pi ht (show 2*π/3≤π by linarith [pi_pos]) ht'
  rw [show 2*π/3=2*(π/3) by ring,cos_two_mul,cos_pi_div_three] at h
  linarith

lemma lock_order {s : ℝ} (hm : 0 < m) (hk : Odd (orderOf (u^m))) (hu : ‖u‖=1) (hw : ‖w‖=1)
    (h : locked m s u w) (pol : allowance m s d) : u^(m*d)=1 := by
  rw [pow_mul, (IsPrimitiveRoot.orderOf _).pow_eq_one_iff_dvd]
  by_contra hn
  obtain ⟨p,hp,hd,he⟩ := prime_gap hn
  obtain ⟨t,ht⟩ := subOdd hk hd
  have hp2 := hp.two_le
  have hp3 : 3 ≤ p := by omega
  have ⟨e,f⟩ := lock_cut h hm hk.pos hu hw hd hp3
  have b := e hp
  have large (g : p ∣ m ∨ p ∣ d) : s < -cos (π / p) := by
    apply f
    exact fun i => allowedAll (g.elim (fun z => dvd_mul_of_dvd_left z _)
      (fun z => dvd_mul_of_dvd_right (he z) _)) i
  have ls : -0.7 ≤ s := by unfold allowance at pol;rcases pol with a|a|a|a <;> linarith [a.1]
  have hpp : (3:ℝ) ≤ p := by exact_mod_cast hp3
  have e2 : 0 < 2*π/p := by positivity
  have lb : s < 1/2 := b.trans_le (lowCos e2.le
    (by rw [div_le_iff₀ (by positivity : (0:ℝ)<p)];nlinarith [pi_pos]))
  by_cases g : 11 ≤ p
  · have g' : (11:ℝ) ≤ p := by exact_mod_cast g
    have bd : 2*π/p ≤ 0.6 := by
      rw [div_le_iff₀ (by positivity : (0:ℝ)<p)]
      linarith [pi_lt_d2]
    nlinarith [one_sub_sq_div_two_le_cos (x:=2*π/p)]
  have pCase : p=3 ∨ p=5 ∨ p=7 := by
    have : p≠9 := fun e => (by decide : ¬ Nat.Prime 9) (e ▸ hp)
    omega
  rcases pCase with rfl|rfl|rfl
  · have ll : 3∣ m ∨ 3∣d := by
      unfold allowance at pol;rcases pol with a|a|a|a
      · linarith [a.1]
      · right;rw [a.2]
      · exact Or.inl a.2.2
      · exact Or.inl (dvd_trans (by decide : 3 ∣ 21) a.2.2)
    have L := large ll
    norm_num [cos_pi_div_three] at L
    obtain ⟨_,rfl,_,hm'⟩ : s = -0.7 ∧ d=15 ∧ 21 ∣ m ∧ 3 ∣ m := by
      unfold allowance at pol;rcases pol with a|a|a|a
      · linarith [a.1]
      · linarith [a.1]
      · linarith [a.1]
      · exact ⟨a.1,a.2.1,a.2.2,dvd_trans (by decide : 3 ∣ 21) a.2.2⟩
    have h9 : 9 ∣ orderOf (u^m) := (Nat.dvd_div_iff_mul_dvd hd).mp (he (by decide))
    have z := (lock_cut h hm hk.pos hu hw h9 (by decide)).2
      (fun i => ((allowedAll (dvd_mul_of_dvd_left hm' (orderOf (u^m)/9)) i).pow_right 2))
    norm_num at z
    nlinarith [one_sub_sq_div_two_le_cos (x:=π/9),pi_lt_d2,pi_pos]
  · norm_num at b
    rw [show 2*π/5=2*(π/5) by ring,cos_two_mul,cos_pi_div_five] at b
    have sq := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
    have hi : 2.23 < √5 := by nlinarith [sqrt_nonneg (5:ℝ)]
    have e5 : 5 ∣ d := by
      unfold allowance at pol; rcases pol with a|a|a|a
      · linarith [a.1]
      · nlinarith [a.1]
      · rw [a.2.1]
      · rw [a.2.1];decide
    have L := large (Or.inr e5)
    norm_num [cos_pi_div_five] at L
    linarith
  · norm_num at b
    have h7 : 7∣ m := by
      have small : s < -0.4 := by
        nlinarith [one_sub_sq_div_two_le_cos (x:=2*π/7),pi_lt_d2,pi_pos]
      unfold allowance at pol;rcases pol with a|a|a|a
      · linarith [a.1]
      · linarith [a.1]
      · linarith [a.1]
      · exact dvd_trans (by decide : 7 ∣ 21) a.2.2
    have L := large (Or.inl h7)
    norm_num at L
    nlinarith [one_sub_sq_div_two_le_cos (x:=π/7),pi_lt_d2,pi_pos]

lemma lock_half (hm : 0 < m) (hn : Odd n) (hu : u^n=1) (hw : ‖w‖=1)
    (h : locked m (1/2) u w) : u^m=1 := by
  have hp : (u^m)^n=1 := by rw [pow_right_comm,hu,one_pow]
  simpa using lock_order hm (rootOdd hn hp) (rootAbs hn hu) hw h
    (d:=1) (.inl ⟨rfl,rfl⟩)
end

/-! ## Simultaneous estimates for large orders -/

section
open Finset
variable {p : ℕ}

lemma third_re (h : ‖z‖=1) : (z^3).re = 4*z.re^3-3*z.re := by
  rw [show z^3=z*z*z by ring,Complex.mul_re,Complex.mul_re,Complex.mul_im]
  linear_combination -3*z.re * unit_coord h

lemma wave_sum (hv : IsPrimitiveRoot v p) {j : ℕ}
    (hj : 0<j) (hj' : j<p) (z : ℂ) : ∑ i ∈ range p, ((z*v^i)^j).re = 0 := by
  have h : v^j ≠ 1 := fun e => (Nat.not_dvd_of_pos_of_lt hj hj') ((hv.pow_eq_one_iff_dvd _).mp e)
  have s : ∑ i ∈ range p, (v^j)^i = 0 := by
    apply (mul_eq_zero.mp (show (∑ i ∈ range p, (v^j)^i) * (v^j-1) = 0 from ?_)).resolve_right
      (sub_ne_zero.mpr h)
    rw [geom_sum_mul,pow_right_comm,hv.pow_eq_one,one_pow,sub_self]
  rw [← Complex.re_sum]
  simp_rw [mul_pow,show ∀ i : ℕ, (v ^ i)^j=(v^j)^i from fun i => pow_right_comm _ _ _]
  rw [← Finset.mul_sum,s,mul_zero,Complex.zero_re]

def mass (z : ℂ) : ℝ := 8*(z.re^2+z.re)^2
lemma mass_total (hp : 5≤p) (hv : IsPrimitiveRoot v p) (hz : ‖z‖=1) :
    ∑ i ∈ range p, mass (z*v^i) = 7*(p:ℝ) := by
  have eq (a : ℂ) (ha : ‖a‖=1) :
      mass a = 7 + 12*(a^1).re + 8*(a^2).re + 4*(a^3).re + (a^4).re := by
    rw [show a^4=(a^2)^2 by ring,unit_sq (show ‖a^2‖=1 by rw [norm_pow,ha,one_pow]),
      third_re ha,unit_sq ha,pow_one,mass];ring
  have e (i : ℕ) : ‖z*v^i‖=1 := by rw [norm_mul,norm_pow,hz,hv.norm'_eq_one (by omega),one_pow,one_mul]
  simp_rw [fun i => eq _ (e i),sum_add_distrib,← Finset.mul_sum]
  have f {j : ℕ} := wave_sum hv (j:=j)
  rw [f (j:=1) (by decide) (by omega),f (j:=2) (by decide) (by omega),
    f (j:=3) (by decide) (by omega),f (j:=4) (by decide) (by omega)]
  simp [mul_comm]

lemma mass_big (h : 0.82<z.re) : 17.6 < mass z := by
  have hi : 1.49 < z.re^2+z.re := by nlinarith
  unfold mass; nlinarith

lemma thin (hp : 5≤p) (hu : IsPrimitiveRoot u p) (hv : IsPrimitiveRoot v p)
    (hx : ‖x‖=1) (hy : ‖y‖=1) (j : ℕ) (hj : j<p)
    (h : ∀ i<p, i≠j → 0.82 < (x*u^i).re ∨ 0.82 < (y*v^i).re) : False := by
  have hj' := mem_range.mpr hj
  have E : (∑ _i ∈ (range p).erase j, (17.6:ℝ)) ≤
      ∑ i ∈ (range p).erase j, (mass (x*u^i) + mass (y*v^i)) := by
    apply sum_le_sum
    intro i hi
    obtain ⟨ne,he⟩ := mem_erase.mp hi
    have G (a : ℂ) : 0 ≤ mass a := by unfold mass; positivity
    rcases h i (mem_range.mp he) ne with r|r
    · linarith [mass_big r,G (y*v^i)]
    · linarith [mass_big r,G (x*u^i)]
  rw [sum_const,card_erase_of_mem hj',card_range,nsmul_eq_mul,sum_erase_eq_sub hj',
    sum_add_distrib,mass_total hp hu hx,mass_total hp hv hy,Nat.cast_sub (by omega : 1≤p),Nat.cast_one] at E
  have g : (5:ℝ) ≤ p := by exact_mod_cast hp
  unfold mass at E
  nlinarith [sq_nonneg ((x*u^j).re^2+(x*u^j).re),sq_nonneg ((y*v^j).re^2+(y*v^j).re)]

lemma no_three (hu : IsPrimitiveRoot u 3) (hv : IsPrimitiveRoot v 3)
    (hx : ‖x‖=1) (hy : ‖y‖=1)
    (h : ∀ i<3, 0.82 < (x*u^i).re ∨ 0.82 < (y*v^i).re) : False := by
  let T := fun z : ℂ => (1+z.re)^2
  have N {w v : ℂ} (hw : ‖w‖=1) (h₁ : IsPrimitiveRoot v 3) :
      ∑ i ∈ range 3, T (w*v^i) = 4.5 := by
    have r (i : ℕ) : T (w*v^i) = 1.5+2*((w*v^i)^1).re+0.5*((w*v^i)^2).re := by
      have g : ‖w*v^i‖=1 := by rw [norm_mul,hw,norm_pow,h₁.norm'_eq_one (by decide),one_pow,one_mul]
      rw [unit_sq g,pow_one];unfold T;ring
    simp_rw [r,sum_add_distrib,← Finset.mul_sum]
    rw [wave_sum h₁ (j:=1) (by decide) (by decide),
      wave_sum h₁ (j:=2) (by decide) (by decide)]
    norm_num
  have E : (∑ _i ∈ range 3, (3.1:ℝ)) ≤ ∑ i ∈ range 3, (T (x*u^i) + T (y*v^i)) := by
    apply sum_le_sum
    intro i hi
    unfold T
    rcases h i (mem_range.mp hi) with e|e <;> nlinarith [sq_nonneg (1+(x*u^i).re),sq_nonneg (1+(y*v^i).re)]
  rw [sum_add_distrib,N hx hu,N hy hv] at E
  norm_num at E
end

section
def seen (m : ℕ) (z : ℂ) := (z^2/gen m).re

lemma unitDiff (hx : ‖x‖=1) (hy : ‖y‖=1) : ‖x-y‖^2=2-2*(y/x).re := by
  rw [norm_sub_rev,Complex.sq_norm,Complex.normSq_sub,←Complex.sq_norm,←Complex.sq_norm,
    hx,hy,conj_inv hx,div_eq_mul_inv];ring

lemma high (hm : 31 ≤ m) (hu : ‖u‖=1) (h : Near m u) : 0.82 < seen m u := by
  have g := unitDiff (absGen m) (show ‖u^2‖=1 by rw [norm_pow,hu,one_pow])
  have e := (gap_bounds hm).2.2.2.2.1
  unfold Near at h
  unfold seen
  nlinarith [norm_nonneg (gen m-u^2)]

lemma either_high (hm : 31 ≤ m) (hn : Odd n) (hd : m ∣ n)
    (ha : a^n=1) (hb : b^n=1) (o : orbit 1 (gen m) a b) {σ : Sym} (f : fixes m σ) :
    0.82 < seen m (σ a) ∨ 0.82 < seen m (σ b) := by
  have M := o.move σ
  rw [map_one,f _ (generator (by omega : 0 < m)).pow_eq_one] at M
  have A := rootMap σ ha
  have B := rootMap σ hb
  exact (split_near hm hn hd A B M).imp (high hm (rootAbs hn A)) (high hm (rootAbs hn B))

lemma must_fix (hd : 0 < d) (hn : Odd n) (ha : a^n=1)
    (h : ∀ σ : Sym, fixes d σ → 0.82 < seen m (σ a)) : a^d=1 := by
  have E := lock_half (u:=a^2) hd hn (by rw [pow_right_comm,ha,one_pow])
    (w:=(gen m)⁻¹) (by rw [norm_inv,absGen,inv_one])
    (by
      intro σ f
      rw [map_pow,mul_comm,←div_eq_mul_inv]
      exact lt_trans (by norm_num) (h σ f))
  apply sq_inj hn (by rw [pow_right_comm,ha,one_pow]) (one_pow n)
  rwa [pow_right_comm,one_pow]

lemma out_turn (hm : 0 < m) (hn : Odd n) (ha : a^n=1) (h : a^m≠1) :
    ∃ σ : Sym, fixes m σ ∧ seen m (σ a) ≤ 0.82 := by
  by_contra! e
  exact h (must_fix hm hn ha e)

lemma balance_dvd (hm : 31 ≤ m) (hn : Odd n) (hd : m ∣ n)
    (ha : a^n=1) (hb : b^n=1) (h : b^m≠1) (o : orbit 1 (gen m) a b) :
    orderOf (a^m) ∣ orderOf (b^m) := by
  obtain ⟨σ,f,B⟩ := out_turn (by omega : 0 < m) hn hb h
  have J : Odd (orderOf (b^m)) := rootOdd hn (by rw [pow_right_comm,hb,one_pow])
  apply orderOf_dvd_of_pow_eq_one
  rw [← pow_mul]
  apply σ.injective
  rw [map_one,map_pow]
  apply must_fix (m:=m) (Nat.mul_pos (by omega) J.pos) hn (rootMap σ ha)
  intro τ hτ
  have fixB : τ (σ b) = σ b := hτ _ (by rw [←map_pow,pow_mul,pow_orderOf_eq_one,map_one])
  have both : fixes m (σ.trans τ) := by
    intro z hz
    rw [RingEquiv.trans_apply,f _ hz]
    exact by_divisor hτ (dvd_mul_right m _) _ hz
  have E := either_high hm hn hd ha hb o both
  simp only [RingEquiv.trans_apply,fixB] at E
  exact E.resolve_right (not_lt.mpr B)

lemma seen_re (m : ℕ) (a : ℂ) : seen m a = ((a / tip m)^2).re := by
  rw [div_pow,tip2,seen]

lemma seen_shift {σ : Sym} (m i q : ℕ) (g : σ a = a*(a^q)^i) :
    seen m (σ a) = (a^2/gen m*((a^q)^2)^i).re := by
  simp only [seen,g,mul_pow,pow_right_comm (a^q),div_mul_eq_mul_div]

lemma no_p (hm : 31 ≤ m) (hn : Odd n) (hd : m ∣ n)
    (ha : a^n=1) (hb : b^n=1) (o : orbit 1 (gen m) a b)
    {p : ℕ} (hp : p.Prime) (dp : p ∣ orderOf (a^m))
    (eq : orderOf (a^m)=orderOf (b^m)) :
    p=3 ∧ ¬3 ∣ m*(orderOf (a^m)/p) := by
  have J : Odd (orderOf (a^m)) := rootOdd hn (by rw [pow_right_comm,ha,one_pow])
  have hp' := subOdd J dp
  have pd := hp.two_le
  let q := m*(orderOf (a^m)/p)
  have hq : 0<q := Nat.mul_pos (by omega) (Nat.div_pos (Nat.le_of_dvd J.pos dp) hp.pos)
  have R {z : ℂ} (e : orderOf (a^m)=orderOf (z^m)) : IsPrimitiveRoot (z^q) p := by
    rw [IsPrimitiveRoot.iff_orderOf,show q=m*(orderOf (z^m)/p) by rw [←e],pow_mul]
    rw [e] at J dp
    exact orderOf_pow_orderOf_div J.pos.ne' dp
  have A := R (z:=a) rfl
  have B := R (z:=b) eq
  have hr (i : ℕ) (hi : (1+q*i).Coprime p) :
      0.82 < (a^2/gen m*((a^q)^2)^i).re ∨ 0.82 < (b^2/gen m*((b^q)^2)^i).re := by
    obtain ⟨σ,f,g⟩ := actShift hq hp.pos hi
    have E := either_high hm hn hd ha hb o (by_divisor f (dvd_mul_right m _))
    rwa [seen_shift m i q (g a (by rw [pow_mul,A.pow_eq_one])),
      seen_shift m i q (g b (by rw [pow_mul,B.pow_eq_one]))] at E
  have A₂ := A.pow_of_coprime 2 hp'.coprime_two_left
  have B₂ := B.pow_of_coprime 2 hp'.coprime_two_left
  have ax : ‖a^2/gen m‖=1 := by rw [norm_div,norm_pow,rootAbs hn ha,one_pow,absGen,div_one]
  have bx : ‖b^2/gen m‖=1 := by rw [norm_div,norm_pow,rootAbs hn hb,one_pow,absGen,div_one]
  by_cases h : p=3
  · subst p
    exact ⟨rfl,fun hh => no_three A₂ B₂ ax bx (fun i _ => hr i (allowedAll hh i))⟩
  obtain ⟨i,hi,g⟩ := omitOne hp q
  obtain ⟨l,hl⟩ := hp'
  exact False.elim (thin (by omega) A₂ B₂ ax bx i hi (fun j h₁ h₂ => hr j (g j h₁ h₂)))

lemma only3 (hm : 31 ≤ m) (hn : Odd n) (hd : m ∣ n)
    (ha : a^n=1) (hb : b^n=1) (o : orbit 1 (gen m) a b)
    (h : a^m≠1) (g : b^m≠1) :
    IsPrimitiveRoot (a^m) 3 ∧ IsPrimitiveRoot (b^m) 3 ∧ ¬3 ∣ m := by
  have e := dvd_antisymm (balance_dvd hm hn hd ha hb g o) (balance_dvd hm hn hd hb ha h o.rev)
  have f := no_p hm hn hd ha hb o (eq:=e) (p:=3) (by decide)
  have hh : orderOf (a^m) ∣ 3 := by
    by_contra H
    obtain ⟨p,hp,hp',d⟩ := prime_gap H
    obtain ⟨rfl,ne⟩ := no_p hm hn hd ha hb o hp hp' e
    exact ne (dvd_mul_of_dvd_right (d (dvd_refl _)) _)
  have h3 := ((show Nat.Prime 3 by decide).eq_one_or_self_of_dvd _ hh).resolve_left (mt orderOf_eq_one_iff.mp h)
  exact ⟨IsPrimitiveRoot.iff_orderOf.mpr h3, IsPrimitiveRoot.iff_orderOf.mpr (e.symm.trans h3),
    fun hm' => (f (h3.symm ▸ dvd_refl 3)).2 (dvd_mul_of_dvd_left hm' _)⟩
end

/-! ## Positions near the short chord -/

section
lemma divU (ha : ‖a‖=1) (hb : ‖b‖=1) : ‖a/b‖=1 := by rw [norm_div,ha,hb,div_one]
lemma re_lower (x : ℂ) : -‖x‖ ≤ x.re := (abs_le.mp (Complex.abs_re_le_norm _)).1

lemma horizontal {t : ℝ} (ha : ‖a‖=1) (hb : ‖b‖=1)
    (h : onD 1 (rot t^2) z) (g : onD a b z) :
    2*cos t-2*|sin t| ≤ (a/rot t).re+(b/rot t).re + ‖a-b‖ ∧
    ((a/rot t).re+(b/rot t).re)^2+‖a-b‖^2 ≤ 4 := by
  have e := rot_abs t
  have h1 := re_lower ((2*z-(1+rot t^2))/rot t)
  have h2 := Complex.re_le_norm ((2*z-(a+b))/rot t)
  have h3 := Complex.abs_re_le_norm ((a+b)/rot t)
  unfold onD at *
  rw [norm_div,e,div_one,h,chord,sub_div,add_div,one_div,←conj_inv e,sq, mul_div_cancel_right₀ _ (nz e),
    Complex.sub_re,Complex.add_re,Complex.conj_re,rot_re] at h1
  rw [norm_div,e,div_one,g,sub_div,add_div,Complex.sub_re,Complex.add_re] at h2
  rw [norm_div,e,div_one,add_div,Complex.add_re] at h3
  have c := chord_sum a b
  rw [ha,hb] at c
  exact ⟨by linarith,by nlinarith [sq_le_sq.mpr (h3.trans (le_abs_self _))]⟩

lemma footBound {t : ℝ} (ha : ‖a‖=1) (hb : ‖b‖=1)
    (h : onD 1 (rot t^2) z) (g : onD a b z) (ht : 0 ≤ t) :
    (t ≤ 0.1014 → -0.214 < (a/rot t).re+(b/rot t).re) ∧
    (t ≤ 0.3042 → -0.61 < (a/rot t).re+(b/rot t).re) := by
  have ⟨s,d⟩ := horizontal ha hb h g
  have c := one_sub_sq_div_two_le_cos (x:=t)
  have p := abs_sin_le_abs (x:=t)
  rw [abs_of_nonneg ht] at p
  constructor <;> intro h' <;> by_contra! lim
  · have i : 2 ≤ ‖a-b‖ := by nlinarith
    nlinarith
  · have i : 1.908 ≤ ‖a-b‖ := by nlinarith
    nlinarith

lemma floor1 (hm : 31 ≤ m) (ha : ‖a‖=1) (hb : ‖b‖=1)
    (o : orbit 1 (gen m) a b) : -0.214 < (a/tip m).re+(b/tip m).re := by
  obtain ⟨z,h,g⟩ := o (RingEquiv.refl ℂ)
  change onD 1 (gen m) z at h
  rw [← tip2] at h
  exact (footBound ha hb h g (ang_bounds hm).1.le).1 (ang_bounds hm).2.le

lemma cubeRel (ha : IsPrimitiveRoot a 3) : 1+a+a^2=0 := by
  simpa [Finset.sum_range_succ,add_assoc] using ha.geom_sum_eq_zero (by decide)

lemma cubeRe (ha : IsPrimitiveRoot a 3) (hx : ‖x‖=1)
    (h : 0.82 < ((x*a)^2).re) : x.re < 0.739 := by
  have hu := ha.norm'_eq_one (by decide)
  have e : a.re = -1/2 := by
    have g := congrArg (starRingEnd ℂ) ha.pow_eq_one
    have c : conj a=a^2 := by
      apply mul_left_cancel₀ (nz hu)
      rw [inv_conj hu,←pow_succ',ha.pow_eq_one]
    have l := cubeRel ha
    rw [← c] at l
    have hr := congrArg Complex.re l
    simp at hr
    linarith
  have f := unit_coord hu
  rw [e] at f
  have d : (x*a).re^2+x.re*(x*a).re+x.re^2=3/4 := by
    rw [Complex.mul_re,e]
    linear_combination x.im^2 * f + 3/4 * unit_coord hx
  rw [unit_sq (by rw [norm_mul,hx,hu,one_mul])] at h
  by_contra! l
  have i : (x*a).re < -0.9539 ∨ 0.9539 < (x*a).re := by
    by_contra! hh
    nlinarith
  rcases i with i|i
  · nlinarith [sq_nonneg ((x*a).re+0.9539+(x.re-0.739)),sq_nonneg ((x*a).re+0.9539),sq_nonneg (x.re-0.739)]
  · nlinarith

lemma both_high (ha : IsPrimitiveRoot a 3) (hx : ‖x‖=1)
    (h : 0.82 < ((x*a)^2).re) (h' : 0.82 < (x^2).re) : False := by
  have h1 := cubeRe ha hx h
  have h2 := cubeRe ha (x:= -x) (by rw [norm_neg,hx]) (by simpa only [neg_mul,neg_sq] using h)
  rw [Complex.neg_re] at h2
  rw [unit_sq hx] at h'
  nlinarith

lemma goodCube (hx : ‖x‖=1) (hs : -0.214 < x.re+y.re)
    (hx' : 0.82 < (x^2).re) (hy' : y.re < 0.739) : 0.61 < (x^3).re := by
  rw [unit_sq hx] at hx'
  rw [third_re hx]
  have h : 0.9539 < x.re := by nlinarith
  nlinarith [mul_lt_mul_of_pos_right hx' (show 0 < x.re by linarith)]

lemma two_cubes (ha : IsPrimitiveRoot a 3) (hb : IsPrimitiveRoot b 3)
    (hx : ‖x‖=1) (hy : ‖y‖=1) (hs : -0.214<x.re+y.re)
    (ht : -0.214<(x*a).re+(y*b).re) (h : 0.82<(x^2).re)
    (g : 0.82<((y*b)^2).re) : 0.61 < (x^3).re ∧ 0.61 < (y^3).re := by
  have A := ha.pow_of_coprime 2 (by decide)
  have X : ‖x*a‖=1 := by rw [norm_mul,hx,ha.norm'_eq_one (by decide),one_mul]
  have Y : ‖y*b‖=1 := by rw [norm_mul,hy,hb.norm'_eq_one (by decide),one_mul]
  refine ⟨goodCube hx hs h (cubeRe hb hy g),?_⟩
  have f := cubeRe A X (by rw [mul_assoc,←pow_succ',ha.pow_eq_one,mul_one];exact h)
  have r := goodCube Y (y:=x*a) (by linarith) g f
  rwa [mul_pow,hb.pow_eq_one,mul_one] at r

lemma cube_stop (hm : 31 ≤ m) (hn : ¬3 ∣ m) (h₁ : IsPrimitiveRoot (a^m) 3)
    (h₂ : IsPrimitiveRoot (b^m) 3) (ha : ‖a‖=1) (hb : ‖b‖=1)
    (o : orbit 1 (gen m) a b) (f : 0.61 < ((a/tip m)^3).re) (g : 0.61 < ((b/tip m)^3).re) : False := by
  have A := ang_bounds hm
  have h3 : (3:ℕ).Coprime m := (show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr hn
  have val (i : ℕ) (hi : i.Coprime 3) :
      -0.61 < ((a/tip m)^3*(a^m)^i).re + ((b/tip m)^3*(b^m)^i).re := by
    have hkm := (Nat.coprime_add_mul_left_left 3 m i).mpr h3
    have hk3 : (3+m*i).Coprime 3 := Nat.coprime_self_add_left.mpr (h3.symm.mul_left hi)
    obtain ⟨σ,E⟩ := turnAll (by omega : 0 < m*3) (hkm.mul_right hk3)
    obtain ⟨z,p,q⟩ := o σ
    have ht : gen m^3 = rot (3*ang m)^2 := by rw [←tip2,pow_right_comm,tip,rot_mul];norm_num
    have V := (generator (by omega : 0 < m)).pow_eq_one
    rw [map_one,E _ (rootRaise V (dvd_mul_right m 3)),pow_add,pow_mul,V,one_pow,mul_one,ht] at p
    have U := (footBound (by simp [E _ (show a^(m*3)=1 by rw [pow_mul,h₁.pow_eq_one]),norm_pow,ha] : ‖σ a‖=1)
      (by simp [E _ (show b^(m*3)=1 by rw [pow_mul,h₂.pow_eq_one]),norm_pow,hb] : ‖σ b‖=1) p q
      (by linarith)).2 (by linarith)
    have J : rot (3*ang m)=tip m^3 := by rw [tip,rot_mul];norm_num
    rw [J,E a (by rw [pow_mul,h₁.pow_eq_one]),E b (by rw [pow_mul,h₂.pow_eq_one]),pow_add,pow_add,pow_mul,pow_mul] at U
    simpa only [div_pow,div_mul_eq_mul_div] using U
  have V (x y : ℂ) (hy : IsPrimitiveRoot y 3) : (x*y^1).re+(x*y^2).re= -x.re := by
    rw [pow_one,←Complex.add_re,←mul_add,show y+y^2 = -1 by linear_combination cubeRel hy]
    simp
  linarith [val 1 (by decide),val 2 (by decide),V ((a/tip m)^3) _ h₁,V ((b/tip m)^3) _ h₂]
end

section
lemma collideOutside (hm : 31 ≤ m) (hn : Odd n) (hd : m ∣ n)
    (ha : a^n=1) (hb : b^n=1) (o : orbit 1 (gen m) a b)
    (h : a^m≠1) (g : b^m≠1) : False := by
  obtain ⟨A,B,N⟩ := only3 hm hn hd ha hb o h g
  obtain ⟨i,hi,hc⟩ : ∃ i : ℕ, i.Coprime 3 ∧ (1+m*i).Coprime 3 := by
    obtain ⟨j,hj,f⟩ := omitOne (by decide : Nat.Prime 3) m
    by_cases e : j=1
    · exact ⟨2,by decide,f 2 (by decide) (by omega)⟩
    · exact ⟨1,by decide,f 1 (by decide) (Ne.symm e)⟩
  obtain ⟨σ,F,M⟩ := actShift (by omega : 0 < m) (by decide : 0<3) hc
  have a' := A.pow_of_coprime i hi
  have b' := B.pow_of_coprime i hi
  have ea : σ a / tip m = (a / tip m)*(a^m)^i := by
    rw [M _ (by rw [pow_mul,A.pow_eq_one]),div_mul_eq_mul_div]
  have eb : σ b / tip m = (b / tip m)*(b^m)^i := by
    rw [M _ (by rw [pow_mul,B.pow_eq_one]),div_mul_eq_mul_div]
  have ua := rootAbs hn ha
  have ub := rootAbs hn hb
  have xa := divU ua (tipU m)
  have xb := divU ub (tipU m)
  have s := floor1 hm ua ub o
  have p := o.move σ
  rw [map_one,F _ (generator (by omega : 0 < m)).pow_eq_one] at p
  have t := floor1 hm (rootAbs hn (rootMap σ ha)) (rootAbs hn (rootMap σ hb)) p
  rw [ea,eb] at t
  have e := either_high hm hn hd ha hb o F
  rw [seen_re,seen_re,ea,eb] at e
  have e₀ := either_high hm hn hd ha hb o (σ:=RingEquiv.refl ℂ) (fun _ _ => rfl)
  change 0.82 < seen m a ∨ 0.82 < seen m b at e₀
  rw [seen_re,seen_re] at e₀
  suffices r : 0.61 < ((a/tip m)^3).re ∧ 0.61 < ((b/tip m)^3).re from cube_stop hm N A B ua ub o r.1 r.2
  rcases e₀ with H|H
  · exact two_cubes a' b' xa xb s t H (e.resolve_left (fun q => both_high a' xa q H))
  · rw [add_comm] at t s
    exact (two_cubes b' a' xb xa s t H (e.resolve_right (fun q => both_high b' xb q H))).symm

lemma near_member (hm : 31 ≤ m) (hn : Odd n) (hd : m ∣ n)
    (ha : a^n=1) (hb : b^n=1) (o : orbit 1 (gen m) a b) (h : a^m=1)
    (far : ¬ Near m a) : b^m=1 := by
  apply must_fix (m:=m) (by omega : 0 < m) hn hb
  intro σ f
  have p := o.move σ
  rw [map_one,f _ (generator (by omega : 0 < m)).pow_eq_one,f a h] at p
  exact high hm (rootAbs hn (rootMap σ hb)) ((split_near hm hn hd ha (rootMap σ hb) p).resolve_left far)

lemma one_inside (hm : 31 ≤ m) (hn : Odd n) (hd : m ∣ n)
    (ha : a^n=1) (hb : b^n=1) (o : orbit 1 (gen m) a b) :
    (a^m=1 ∧ Near m a) ∨ (b^m=1 ∧ Near m b) := by
  by_cases A : a^m=1
  · by_cases h : Near m a
    · exact .inl ⟨A,h⟩
    exact .inr ⟨near_member hm hn hd ha hb o A h,(split_near hm hn hd ha hb o).resolve_left h⟩
  have B : b^m=1 := Classical.byContradiction (collideOutside hm hn hd ha hb o A)
  exact .inr ⟨B,Classical.byContradiction (fun h => A (near_member hm hn hd hb ha o.rev B h))⟩
end

section
lemma divDist (hx : ‖x‖=1) : ‖1-y/x‖=‖x-y‖ := by
  rw [show 1-y/x=(x-y)/x by rw [sub_div,div_self (nz hx)],norm_div,hx,div_one]

lemma index_cut (hm : 31 ≤ m) (hx : x^m=1) (h : ‖1-x‖ < radius m) :
    ∃ i≤2, x=gen m^i ∨ x*gen m^i=1 := by
  have pm : 0 < m := by omega
  have key (i : ℕ) (hi : 2*i ≤ m) (g : ‖1-gen m^i‖ = ‖1-x‖) : i≤2 := by
    by_contra! ne
    have e := (gap_bounds hm).2.2.2.2.2
    have le : i*ang m ≤ π/2 := by
      have r : 2*(i:ℝ) ≤ m := by exact_mod_cast hi
      rw [ang,← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (m:ℝ))]
      nlinarith [pi_pos]
    have d : (3:ℝ) ≤ i := by exact_mod_cast (show 3 ≤ i by omega)
    have z := (ang_bounds hm).1
    have s := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos] : -(π/2) ≤ 3*ang m) le
      (mul_le_mul_of_nonneg_right d z.le)
    rw [gen_chord] at g
    linarith [le_abs_self (sin (i*ang m))]
  obtain ⟨j,hj,y⟩ := to_index hx pm
  by_cases e : 2*j ≤ m
  · exact ⟨j,key j e (by rw [y]),.inl y.symm⟩
  have f : x*gen m^(m-j)=1 := by
    rw [← y,← pow_add,Nat.add_sub_of_le hj.le,(generator pm).pow_eq_one]
  refine ⟨m-j,key _ (by omega) ?_,.inr f⟩
  have u := Complex.norm_eq_one_of_pow_eq_one hx pm.ne'
  rw [←one_mul ‖1-gen m^(m-j)‖,← u,←norm_mul,mul_sub,mul_one,f,norm_sub_rev]

lemma tip_near (hm : 31 ≤ m) (ho : Odd m) (ha : a^m=1) (h1 : a≠1) (h2 : a≠gen m)
    (h : Near m a) :
    ‖tip m+a‖ < 0.204 ∧ 1.98 < ‖tip m-a‖ ∧
      (a= -tip m ∨ gap (2*ang m) ≤ 0.56*‖gen m-a^2‖) := by
  have V := (generator ho.pos).pow_eq_one
  have e : (-tip m)^m=1 := by rw [ho.neg_pow,tipM ho.pos,neg_neg]
  let x := a / -tip m
  have hx : x^m=1 := rootDiv ha e
  have se : x^2=a^2/gen m := by rw [show x=a / -tip m from rfl,div_pow,neg_sq,tip2]
  have i : ‖1-x^2‖=‖gen m-a^2‖ := by rw [se,divDist (absGen m)]
  have j : ‖1-x‖=‖tip m+a‖ := by
    unfold x
    rw [divDist (show ‖-tip m‖=1 by rw [norm_neg,tipU]),show -tip m-a= -(tip m+a) by ring,norm_neg]
  have E : a= -tip m ∨ (‖tip m+a‖=‖1-gen m‖ ∧ ‖gen m-a^2‖=‖1-gen m^2‖) := by
    obtain ⟨r,hr,hh⟩ := index_cut hm (x:=x^2) (by rw [pow_right_comm,hx,one_pow]) (by rwa [i])
    interval_cases r
    · simp only [pow_zero,mul_one,or_self] at hh
      exact .inl ((div_eq_one_iff_eq (neg_ne_zero.mpr (nz (tipU m)))).mp
        (sq_inj ho hx (one_pow m) (by rw [hh,one_pow])))
    · rw [se,pow_one] at hh
      rcases hh with h|h
      · exact False.elim (h2 (sq_inj ho ha V (by rw [sq (gen m)];exact (div_eq_iff (nz (absGen m))).mp h)))
      · rw [div_mul_cancel₀ _ (nz (absGen m))] at h
        exact False.elim (h1 (sq_inj ho ha (one_pow m) (by rw [one_pow];exact h)))
    · right
      rw [← i,← j]
      rcases hh with h|h
      · rw [sq_inj ho hx V h];simp
      · have r : x*gen m=1 := sq_inj ho (by rw [mul_pow,hx,V,one_mul]) (one_pow m)
          (by rw [mul_pow,h,one_pow])
        have E (z w : ℂ) (hz : ‖z‖=1) (he : z*w=1) : ‖1-z‖=‖1-w‖ := by
          rw [← one_mul ‖1-w‖,←hz,←norm_mul,mul_sub,mul_one,he,norm_sub_rev]
        exact ⟨E _ _ (rootAbs ho hx) r,E _ _ (by rw [norm_pow,rootAbs ho hx,one_pow]) h⟩
  have ⟨p,q⟩ := ang_bounds hm
  have b : ‖tip m+a‖ < 0.204 := by
    rcases E with rfl|⟨g,_⟩
    · simp;norm_num
    rw [g,← tip2,tip,chord]
    have s := abs_sin_le_abs (x:=ang m)
    rw [abs_of_pos p] at s
    linarith
  refine ⟨b,?_,E.imp_right (fun f => ?_)⟩
  · have par := chord_sum (tip m) a
    rw [tipU,rootAbs ho ha] at par
    nlinarith [norm_nonneg (tip m-a),norm_nonneg (tip m+a)]
  · rw [f.2,gen_chord,Nat.cast_ofNat]
    have s := sin_gt_sub_cube (show 0<2*ang m by positivity)
    have k := mul_lt_mul_of_pos_right q p
    have l := mul_lt_mul_of_pos_right k p
    unfold gap
    nlinarith [le_abs_self (sin (2*ang m))]

lemma pinch (hm : 31 ≤ m) (hn : Odd n) (hd : m ∣ n)
    (ha : a^n=1) (hb : b^n=1) (o : orbit 1 (gen m) a b)
    (U : ‖tip m+a‖ < 0.204) (V : 1.98 < ‖tip m-a‖) :
    ‖a+b‖ < 0.62 ∧ ‖tip m-b‖ < 1 := by
  obtain ⟨g,_⟩ := lenses hm hn hd ha hb o
  have f : ‖a+b‖ ≤ ‖tip m+a‖ + ‖tip m-b‖ := by
    simpa only [show tip m+a-(tip m-b)=a+b by ring] using norm_sub_le (tip m+a) (tip m-b)
  have hv := g.bound
  have u : ‖a-b‖ ≤ 2 := by linarith [norm_sub_le a b,rootAbs hn ha,rootAbs hn hb]
  have h : ‖a+b‖ < 0.62 := by
    by_contra! he
    have e : 0.416 ≤ ‖tip m-b‖ := by linarith
    have ⟨p,q,_⟩ := gap_bounds hm
    have k : 0.31 * 1.98 * 0.416 ≤ ‖a+b‖/2*‖tip m-a‖*‖tip m-b‖ := by
      gcongr; linarith
    nlinarith [mul_le_mul_of_nonneg_left u p.le]
  have w : ‖tip m-b‖ ≤ ‖tip m+a‖+‖a+b‖ := by
    simpa only [show tip m+a-(a+b)=tip m-b by ring] using norm_sub_le (tip m+a) (a+b)
  exact ⟨h,by linarith⟩
end

section
def off (m : ℕ) (x : ℂ) := x≠1 ∧ x≠gen m

lemma fix_tip (hm : 31 ≤ m) (hn : Odd n) (hd : m ∣ n)
    (ha : a^n=1) (hb : b^n=1) (o : orbit 1 (gen m) a b)
    (ua : off m a) (ub : off m b) (hu : a^m=1) (nu : Near m a) :
    a= -tip m ∧ b^m=1 := by
  have ho := subOdd hn hd
  obtain ⟨U,V,H⟩ := tip_near hm ho hu ua.1 ua.2 nu
  have F : b^m=1 := by
    apply lock_half (w:=(tip m)⁻¹) ho.pos hn hb (by rw [norm_inv,tipU,inv_one])
    intro σ hs
    have O := o.move σ
    rw [map_one,hs _ (generator ho.pos).pow_eq_one,hs _ hu] at O
    have hh := (pinch hm hn hd ha (rootMap σ hb) O U V).2
    have dt := unitDiff (tipU m) (rootAbs hn (rootMap σ hb))
    rw [div_eq_mul_inv,mul_comm (σ b)] at dt
    nlinarith [norm_nonneg (tip m-σ b)]
  have C := (pinch hm hn hd ha hb o U V).1
  have R : ¬ Near m b := by
    intro f
    have E := (tip_near hm ho F ub.1 ub.2 f).1
    have eq := norm_sub_le (tip m+b) (a+b)
    rw [show tip m+b-(a+b)=tip m-a by ring] at eq
    linarith
  have co : 0.8 ≤ ‖a^2+b^2‖/2 := by
    rw [spread (rootAbs hn ha) (rootAbs hn hb)]
    nlinarith [neg_le_abs (2*(‖a+b‖/2)^2-1),norm_nonneg (a+b)]
  have p := (ang_bounds hm).1
  exact ⟨H.resolve_right (fun h => lens_extra (lenses hm hn hd ha hb o).2 co
    (by unfold gap; positivity) h (le_of_not_gt R)),F⟩

lemma pinned (hm : 31 ≤ m) (hn : Odd n) (hd : m ∣ n)
    (ha : a^n=1) (hb : b^n=1) (o : orbit 1 (gen m) a b) (ua : off m a) (ub : off m b) :
    (a= -tip m ∧ b^m=1) ∨ (b= -tip m ∧ a^m=1) := by
  rcases one_inside hm hn hd ha hb o with ⟨f,h⟩|⟨f,h⟩
  · exact .inl (fix_tip hm hn hd ha hb o ua ub f h)
  · exact .inr (fix_tip hm hn hd hb ha o.rev ub ua f h)

lemma forced (hm : 31 ≤ m) (hn : Odd n) (hd : m ∣ n) (hx : IsPrimitiveRoot x m)
    (ha : a^n=1) (hb : b^n=1) (o : orbit 1 x a b)
    (p : a≠1) (q : b≠1) (r : a≠x) (s : b≠x) : a^2=x ∨ b^2=x := by
  have pm : 0 < m := by omega
  obtain ⟨σ,f⟩ := sendPrimitive pm hx (generator pm)
  have O := o.move σ
  rw [map_one,f] at O
  have A : off m (σ a) := by rw [off,←f,←map_one σ,σ.injective.ne_iff,σ.injective.ne_iff];exact ⟨p,r⟩
  have B : off m (σ b) := by rw [off,←f,←map_one σ,σ.injective.ne_iff,σ.injective.ne_iff];exact ⟨q,s⟩
  rcases pinned hm hn hd (rootMap σ ha) (rootMap σ hb) O A B with ⟨e,_⟩|⟨e,_⟩
  · left;apply σ.injective;rw [map_pow,e,neg_sq,tip2,f]
  · right;apply σ.injective;rw [map_pow,e,neg_sq,tip2,f]
end

/-! ## Excluding the limiting positions -/

section
lemma law (ha : ‖a‖=1) (hb : ‖b‖=1) : ‖a-b‖^2=2-2*(a*conj b).re := by
  rw [Complex.sq_norm,Complex.normSq_sub,←Complex.sq_norm,←Complex.sq_norm,ha,hb];ring

lemma common (ha : ‖a‖=1) (hb : ‖b‖=1) (hx : ‖x‖=1) (hy : ‖y‖=1)
    (h : onD a b z) (g : onD x y z) :
    |2*((a*conj b).re+(x*conj y).re)-((a+b)*conj (x+y)).re| ≤ ‖a-b‖*‖x-y‖ := by
  have f := norm_sub_le (2*z-(x+y)) (2*z-(a+b))
  have k := abs_norm_sub_norm_le (2*z-(x+y)) (2*z-(a+b))
  unfold onD at h g
  rw [sub_sub_sub_cancel_left,g,h] at f k
  have l := sq_le_sq.mpr ((k.trans (le_abs_self _)))
  have j := sq_le_sq.mpr (show |‖a+b-(x+y)‖| ≤ |‖x-y‖+‖a-b‖| by
    rw [abs_of_nonneg (norm_nonneg _),abs_of_nonneg (by positivity)]; exact f)
  have r (u v : ℂ) (U : ‖u‖=1) (V : ‖v‖=1) :
      Complex.normSq (u+v)=2+2*(u*conj v).re := by
    rw [Complex.normSq_add,←Complex.sq_norm,←Complex.sq_norm,U,V];ring
  have e : ‖a+b-(x+y)‖^2 = 4+2*((a*conj b).re+(x*conj y).re)-2*((a+b)*conj (x+y)).re := by
    rw [Complex.sq_norm,Complex.normSq_sub,r _ _ ha hb,r _ _ hx hy];ring
  exact abs_le.mpr ⟨by linarith [law ha hb,law hx hy],by linarith [law ha hb,law hx hy]⟩

def permits (t s : ℝ) := (1-t)*(t+s)^2 ≤ s*(1+t)

lemma permits_pair (hx : ‖x‖=1) (hb : ‖b‖=1) (f : onD 1 b z) (g : onD x (conj x) z) :
    permits x.re ((1-b.re)/2) := by
  have H : ‖conj x‖=1 := by rw [Complex.norm_conj,hx]
  have C := common norm_one hb hx H f g
  have p := sq_le_sq.mpr (C.trans (le_abs_self _))
  rw [mul_pow,law norm_one hb,law hx H,starRingEnd_apply] at p
  simp only [one_mul,← starRingEnd_apply,← sq,
    Complex.conj_re,map_add,Complex.mul_re,Complex.add_re,Complex.one_re,
    Complex.conj_im,Complex.add_im,Complex.one_im] at p
  simp only [neg_neg,←sq] at p
  rw [show x.im^2=1-x.re^2 by linarith [unit_coord hx]] at p
  have y := (Complex.re_le_norm x).trans_eq hx
  unfold permits
  rcases y.eq_or_lt with he|hi
  · rw [he]
    nlinarith [(Complex.re_le_norm b).trans_eq hb]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hi)
  linarith

lemma permits_double (h : Odd n) (ha : a^n=1) (hb : b^n=1)
    (o : orbit 1 b a (conj a)) :
    permits a.re ((1-b.re)/2) ∧ permits (2*a.re^2-1) (4*((1-b.re)/2)*(1-(1-b.re)/2)) := by
  have A := rootAbs h ha
  have B := rootAbs h hb
  obtain ⟨z,f,g⟩ := o (RingEquiv.refl ℂ)
  refine ⟨permits_pair A B f g,?_⟩
  obtain ⟨σ,hσ⟩ := squareAll h
  obtain ⟨w,r,s⟩ := o σ
  rw [map_one,hσ _ hb] at r
  rw [rootConj h ha,hσ _ ha] at s
  have E := permits_pair (x:=a^2) (b:=b^2) (by rw [norm_pow,A,one_pow]) (by rw [norm_pow,B,one_pow]) r s
  rw [unit_sq A,unit_sq B,show (1-(2*b.re^2-1))/2=4*((1-b.re)/2)*(1-(1-b.re)/2) by ring] at E
  exact E

lemma stop_low {t s b : ℝ} (f : permits t s) (e : t ≤ -b) (u : s ≤ b) (s0 : 0 ≤ s) :
    (1+b)*(b-s)^2 ≤ s*(1-b) := by
  have ee : (b-s)^2 ≤ (t+s)^2 := by nlinarith
  exact (mul_le_mul (by linarith : 1+b ≤ 1-t) ee (by positivity) (by linarith)).trans
    (f.trans (mul_le_mul_of_nonneg_left (by linarith) s0))

lemma boost {t s : ℝ} (f : permits t s) (g : permits (2*t^2-1) (4*s*(1-s)))
    (hs : 0 ≤ s) (hl : s ≤ 0.118) :
    0 < t ∧ (s ≤ 0.082 → 1/2 < t) := by
  have t₀ : -0.36 < t := by
    by_contra! h
    have a := stop_low f (b:=0.36) h (by linarith) hs
    nlinarith
  have t₁ : 0.36 < t := by
    by_contra! h
    have a : 2*t^2-1 ≤ -0.74 := by nlinarith
    have e : 4*s*(1-s) ≤ 0.417 := by nlinarith
    have r := stop_low g a (by linarith) (mul_nonneg (by positivity) (by linarith))
    generalize 4*s*(1-s) = u at r e
    nlinarith
  refine ⟨by linarith,fun hs' => ?_⟩
  by_contra! i
  have one : (1-t)*t^2 ≥ (1-0.36)*0.36^2 := by
    have E : 0 ≤ t+0.36-(t^2+0.36*t+0.36^2) := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr t₁.le) E]
  unfold permits at f
  nlinarith [mul_nonneg hs (show 0≤t-2*t^2 by nlinarith),
    mul_nonneg (show 0≤1-t by linarith) (sq_nonneg s)]
end

section
lemma small_aperture (hl : 9≤ l) :
    0 ≤ (1-(gen l).re)/2 ∧ (1-(gen l).re)/2 ≤ 0.118 ∧
    (11≤ l → (1-(gen l).re)/2 ≤ 0.082) := by
  have ll : (9:ℝ) ≤ l := by exact_mod_cast hl
  let a := π / l
  have e : (1-(gen l).re)/2 = sin a ^ 2 := by
    rw [gen,rot_re,mul_div_assoc,cos_two_mul,sin_sq];unfold a; ring
  have ap : 0<a := by unfold a;positivity
  have h : a ≤ 0.35 := by
    rw [show a=π/l from rfl,div_le_iff₀ (by positivity : (0:ℝ)< l)]
    linarith [pi_lt_d2]
  have s := sin_le ap.le
  have j := sin_nonneg_of_nonneg_of_le_pi ap.le (by linarith [pi_gt_d2])
  rw [e]
  refine ⟨sq_nonneg _,?_,fun he => ?_⟩
  · have m := (abs_le.mp (sin_bound (show |a|≤1 by rw [abs_of_pos ap];linarith))).2
    rw [abs_of_pos ap] at m
    have v : a^5 ≤ 0.35^5 := by gcongr
    have k : sin a ≤ 0.3435 := by
      by_cases hk : a ≤ 0.3435
      · linarith
      have u : 0.3435^3 ≤ a^3 := by gcongr;linarith
      nlinarith
    nlinarith
  · have r : (11:ℝ) ≤ l := by exact_mod_cast he
    have le : a ≤ 0.286 := by
      rw [show a=π/l from rfl,div_le_iff₀ (by positivity : (0:ℝ)< l)]
      linarith [pi_lt_d20]
    nlinarith

lemma limit_axis (hm : 31 ≤ m) (ho : Odd m) (hx : IsPrimitiveRoot x m)
    (hw : w^m=1) (o : orbit 1 w x (conj x)) (hl : 9 ≤ orderOf w) :
    31 ≤ orderOf w := by
  let l := orderOf w
  have L : Odd l := rootOdd ho hw
  obtain ⟨σ,hσ⟩ := sendPrimitive L.pos (IsPrimitiveRoot.orderOf w) (generator L.pos)
  have o' := o.move σ
  rw [map_one,hσ,rootConj ho hx.pow_eq_one] at o'
  have e := rootMap σ hx.pow_eq_one
  have r := actOrder σ x
  rw [←hx.eq_orderOf] at r
  have key (τ : Sym) (hτ : fixes l τ) :
      0 < (τ (σ x)).re ∧ (11≤ l → 1/2 < (τ (σ x)).re) := by
    have o'' := o'.move τ
    rw [map_one,hτ _ (generator L.pos).pow_eq_one,rootConj ho e] at o''
    have ⟨f,g⟩ := permits_double ho (rootMap τ e)
      (rootRaise (generator L.pos).pow_eq_one (orderOf_dvd_of_pow_eq_one hw)) o''
    obtain ⟨a,b,c⟩ := small_aperture hl
    obtain ⟨j,t⟩ := boost f g a b
    exact ⟨j,fun h => t (c h)⟩
  by_cases big : 11 ≤ l
  · have t : locked l (1/2) (σ x) 1 := by
      intro τ hτ;rw [one_mul];exact (key τ hτ).2 big
    have hd := orderOf_dvd_of_pow_eq_one (lock_half L.pos ho e norm_one t)
    rw [r] at hd
    exact hm.trans (Nat.le_of_dvd L.pos hd)
  have eq : l=9 := by
    obtain ⟨i,hi⟩ := L
    change 9≤ l at hl
    omega
  have t : locked l (-0.3) (σ x) 1 := by
    intro τ hτ;rw [one_mul];linarith [(key τ hτ).1]
  have he := lock_order L.pos (rootOdd (z:=(σ x)^l) ho (by rw [pow_right_comm,e,one_pow]))
    (rootAbs ho e) norm_one t (d:=3) (.inr (.inl ⟨rfl,rfl⟩))
  have h := orderOf_dvd_of_pow_eq_one he
  rw [r,eq] at h
  have hh := Nat.le_of_dvd (by decide : 0<9*3) h
  omega

lemma tip_large (hm : 31 ≤ m) (ho : Odd m) (hx : x= -tip m) (hy : y^m=1)
    (h : orbit 1 (gen m) x y) : 9 ≤ orderOf (y/x) := by
  have U := tipU m
  have H : x^m=1 := by rw [hx,ho.neg_pow,tipM ho.pos,neg_neg]
  let w := y/x
  let l := orderOf w
  have hw : w^m=1 := rootDiv hy H
  have hd : l ∣ m := orderOf_dvd_of_pow_eq_one hw
  have L := subOdd ho hd
  have v : ‖tip m-y‖=‖1+w‖ := by
    rw [show w=y/x from rfl,hx,div_neg_eq_neg_div,←sub_eq_add_neg,divDist U]
  have e : ‖1+w‖^2 ≤ gap (ang m)*(2+gap (ang m)) := by
    have s := (lenses hm ho (dvd_refl _) H hy h).1.bound
    have i : ‖x-y‖≤2 := by linarith [norm_sub_le x y,rootAbs ho H,rootAbs ho hy]
    have j : ‖tip m-x‖=2 := by
      rw [hx,sub_neg_eq_add,←two_mul,norm_mul,U];norm_num
    have k : ‖x+y‖=‖1+w‖ := by rw [hx,neg_add_eq_sub,norm_sub_rev,v]
    rw [v,j,k] at s
    nlinarith [mul_le_mul_of_nonneg_left i (gap_bounds hm).1.le]
  by_contra! hL
  change l<9 at hL
  obtain ⟨i,hi,hh⟩ := to_index (show w^l=1 from pow_orderOf_eq_one _) L.pos
  have angle : ‖1+w‖^2 ≥ 4 * (sin (π/(2*l)))^2 := by
    have hl : 1 ≤ (l:ℝ) := by exact_mod_cast L.pos
    have dh := div_le_self pi_pos.le (by linarith : 1 ≤ 2*(l:ℝ))
    have R : ‖1+w‖^2 = 2+2*w.re := by
      rw [Complex.sq_norm,Complex.normSq_add,Complex.normSq_one,←Complex.sq_norm,
        rootAbs ho hw,one_mul,Complex.conj_re];ring
    rw [R,←hh,gen,rot_mul,rot_re]
    have hp : (0:ℝ)< l := by linarith
    have hodd : 2*i≠l := by obtain ⟨b,hb⟩ := L;omega
    have geo : π/l ≤ |π-i*(2*π/l)| := by
      rw [←mul_div_assoc]
      rcases lt_or_gt_of_ne hodd with he|he
      · have u : (2:ℝ)*i+1 ≤ l := by exact_mod_cast he
        apply le_trans _ (le_abs_self _)
        rw [le_sub_iff_add_le,←add_div,div_le_iff₀ hp]
        nlinarith [pi_pos]
      have u : (l:ℝ)+1 ≤ 2*i := by exact_mod_cast he
      apply le_trans _ (neg_le_abs _)
      rw [neg_sub,le_sub_iff_add_le,div_add',div_le_div_iff_of_pos_right hp]
      · nlinarith [pi_pos]
      · exact hp.ne'
    have pos : 0 < π/l := by positivity
    have i' : (i:ℝ) ≤ l := by exact_mod_cast hi.le
    have kk : |π-i*(2*π/l)| ≤ π := by
      rw [abs_le]
      have u : (i:ℝ)*(2*π/l) ≤ 2*π := by rw [←mul_div_assoc,div_le_iff₀ hp];nlinarith [pi_pos]
      constructor <;> nlinarith [pi_pos,show 0≤(i:ℝ)*(2*π/l) by positivity]
    have co := cos_le_cos_of_nonneg_of_le_pi pos.le kk geo
    rw [cos_abs,cos_pi_sub,show π/l=2*(π/(2*l)) by ring,cos_two_mul] at co
    nlinarith [sin_sq_add_cos_sq (π/(2*l))]
  have G : gap (ang m)*(2+gap (ang m)) < 4*(sin (π/(2*l)))^2 := by
    have s₁ : 0<(l:ℝ) := by exact_mod_cast L.pos
    have s₂ : (l:ℝ) ≥ 1 := by exact_mod_cast L.pos
    have s₃ : π/(2*l) ≤ π/2 := by rw [div_le_iff₀ (by positivity : (0:ℝ)<2*l)];nlinarith [pi_pos]
    have ⟨j,hj⟩ := gap_bounds hm
    by_cases tl : l≤5
    · have tt : (l:ℝ) ≤ 5 := by exact_mod_cast tl
      have lo : 0.3 ≤ π/(2*l) := by rw [le_div_iff₀ (by positivity : (0:ℝ)<2*l)];linarith [pi_gt_d2]
      have f := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) s₃ lo
      nlinarith [sin_gt_sub_cube (by norm_num : (0:ℝ)<0.3),hj.1]
    have l7 : l=7 := by obtain ⟨r,hr⟩ := L;omega
    have m35 : 35 ≤ m := by rw [l7] at hd;omega
    have ll : (35:ℝ) ≤ m := by exact_mod_cast m35
    have av : ang m < 0.0898 := by rw [ang,div_lt_iff₀ (by positivity : (0:ℝ)< m)];linarith [pi_lt_d20]
    have b : gap (ang m)<0.094 := by unfold gap; nlinarith [(ang_bounds hm).1]
    have lo : 0.224 ≤ π/(2*l) := by rw [l7];norm_num; linarith [pi_gt_d2]
    have f := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) s₃ lo
    nlinarith [sin_gt_sub_cube (by norm_num : (0:ℝ)<0.224)]
  linarith
end

section
lemma last_tip (hm : 31 ≤ m) (ho : Odd m) (ha : off m a) (hb : off m b)
    (h : orbit 1 (gen m) a b) (e : a= -tip m) (g : b^m=1) : False := by
  have A : a^m=1 := by rw [e,ho.neg_pow,tipM ho.pos,neg_neg]
  have U := rootAbs ho A
  have an := nz U
  have aa : a^2=gen m := by rw [e,neg_sq,tip2]
  have R : IsPrimitiveRoot a m := by
    have G := generator ho.pos
    refine ⟨A,fun k h => G.dvd_of_pow_eq_one _ ?_⟩
    rw [← aa,pow_right_comm,h,one_pow]
  have s := (h.inter.shift a)
  rw [div_self an,← aa,sq a,mul_div_cancel_left₀ _ an,one_div,←conj_inv U] at s
  have S := limit_axis hm ho R (rootDiv g A) s.rev (tip_large hm ho e g h)
  have u : conj a ≠ 1 := by rw [conj_inv U,inv_ne_one];exact ha.1
  have v : conj a ≠ b/a := by
    rw [conj_inv U,←one_div]
    intro h'
    apply hb.1
    calc
      b = b/a*a := (div_mul_cancel₀ _ an).symm
      _ = 1 := by rw [←h',div_mul_cancel₀ _ an]
  have w : a ≠ b/a := by
    intro h'
    exact hb.2 (by rw [←aa,sq];exact ((eq_div_iff an).mp h').symm)
  have Y := forced S ho (orderOf_dvd_of_pow_eq_one (rootDiv g A)) (IsPrimitiveRoot.orderOf _)
    A (by rw [←map_pow,A,map_one]) s.rev ha.1 u w v
  have V : (b/a).re = (gen m).re := by
    rcases Y with y|y
    · rw [←y,aa]
    · rw [←y,←map_pow,aa,Complex.conj_re]
  have N := tip_near hm ho A ha.1 ha.2 (by
    rw [Near,aa,sub_self,norm_zero,radius]
    have z := (ang_bounds hm).1
    unfold gap;positivity)
  have p := (pinch hm ho (dvd_refl _) A g h N.1 N.2.1).2
  have W : (tip m) = -a := by rw [e,neg_neg]
  have T := unitDiff (tipU m) (rootAbs ho g)
  rw [W,div_neg_eq_neg_div,Complex.neg_re,V] at T
  rw [←W] at T
  have c : 0 ≤ (gen m).re := by
    rw [gen,rot_re,mul_div_assoc]
    have H := ang_bounds hm
    change 0 ≤ cos (2*ang m)
    nlinarith [one_sub_sq_div_two_le_cos (x:=2*ang m),H.1,H.2]
  nlinarith [norm_nonneg (tip m-b)]

lemma cutoff (hn : Odd n) (ha : a^n=1) (hb : b^n=1) (hx : x^n=1)
    (o : orbit 1 x a b) (p : a≠1) (q : b≠1) (r : a≠x) (s : b≠x) :
    orderOf x < 31 := by
  by_contra! h
  let m := orderOf x
  have hd : m ∣ n := orderOf_dvd_of_pow_eq_one hx
  have ho := subOdd hn hd
  obtain ⟨σ,f⟩ := sendPrimitive ho.pos (IsPrimitiveRoot.orderOf x) (generator ho.pos)
  have O := o.move σ
  rw [map_one,f] at O
  have A : off m (σ a) := by rw [off,←f,←map_one σ,σ.injective.ne_iff,σ.injective.ne_iff];exact ⟨p,r⟩
  have B : off m (σ b) := by rw [off,←f,←map_one σ,σ.injective.ne_iff,σ.injective.ne_iff];exact ⟨q,s⟩
  rcases pinned h hn hd (rootMap σ ha) (rootMap σ hb) O A B with ⟨e,g⟩|⟨e,g⟩
  · exact last_tip h ho A B O e g
  · exact last_tip h ho B A O.rev e g
end

/-! ## Rational bounds for cosine -/

section
-- Fixed-point cosine bounds.  Compute an initial enclosure at t/2^20
-- and propagate it by the double-angle identity, keeping integer arithmetic.
def prec : ℤ := 10^28
def tol : ℤ := 10^19
def piFloor : ℤ := 314159265358979
def seed (n i : ℤ) := prec - (i*piFloor)^2/(2*(1048576*n)^2)
def grow : ℕ → ℤ → ℤ
  | 0,z => z
  | s+1,z => let y := grow s z; 2*y*y/prec-prec
def wave (n : ℕ) (i : ℤ) := grow 20 (seed n (i%(2*n)))
def cosAt (n : ℕ) (i : ℤ) := cos ((i:ℝ)*π/n)

lemma floorI {a b : ℤ} (h : 0<b) :
    (↑(a/b):ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b ≤ (↑(a/b):ℝ)+1 := by
  have hp : 0 < (b:ℝ) := by exact_mod_cast h
  have e := Int.emod_add_mul_ediv a b
  have g := Int.emod_nonneg a h.ne'
  have l := Int.emod_lt_of_pos a h
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> exact_mod_cast (by nlinarith : _)

lemma startBound {n i : ℤ} (hn : 0 < n) (hi : 0 ≤ i) (hi' : i<2*n) :
    |(seed n i:ℝ)| ≤ prec ∧
    |(seed n i:ℝ)-prec*cos ((i:ℝ)*π/n/1048576)| ≤ 2000000 := by
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  have l : 0 ≤ (i:ℝ) := by exact_mod_cast hi
  have h : (i:ℝ)<2*n := by exact_mod_cast hi'
  let x := (i:ℝ)/n
  have hx : 0 ≤ x := div_nonneg l p.le
  have xx : x ≤ 2 := (div_le_iff₀ p).mpr h.le
  have hd : 0 < 2 * (1048576*n)^2 := by positivity
  obtain ⟨g₁,g₂⟩ := floorI (a:=(i*piFloor)^2) hd
  push_cast at g₁ g₂
  let U := Int.cast (R:=ℝ) ((i*piFloor)^2/(2*(1048576*n)^2))
  have eq : ((i:ℝ)*piFloor)^2/(2*(1048576*(n:ℝ))^2) = (x*piFloor/1048576)^2/2 := by
    unfold x; field_simp
  rw [eq] at g₁ g₂
  change U ≤ _ at g₁
  change _ ≤ U + 1 at g₂
  have v : 0 ≤ U := by unfold U; exact_mod_cast (Int.ediv_nonneg (sq_nonneg (i*piFloor)) hd.le)
  have r : x*piFloor/1048576 ≤ 600000000 := by norm_num [piFloor];linarith
  have t0 : 0 ≤ x*piFloor/1048576 := by unfold piFloor; positivity
  let t := x*π/1048576
  have tp : 0 ≤ t := by unfold t;positivity
  have tq : t ≤ 0.000006 := by unfold t; nlinarith [pi_lt_d20,pi_pos]
  have cst : 0 ≤ t*10^14 - x*piFloor/1048576 ∧
      t*10^14 - x*piFloor/1048576 ≤ 0.000002 := by
    unfold t;norm_num [piFloor];constructor <;> nlinarith [pi_lt_d20,pi_gt_d20]
  have cb := cos_bound (x:=t) (by rw [abs_of_nonneg tp];linarith)
  rw [abs_of_nonneg tp] at cb
  have cb' : |cos t-(1-t^2/2)| ≤ (0.000006:ℝ)^4*(5/96) :=
    cb.trans (by gcongr)
  have e : (t*10^14)^2/2 ≤ (x*piFloor/1048576)^2/2 + 1300 := by
    nlinarith [mul_le_mul cst.2 (show t*10^14+x*piFloor/1048576 ≤ 1200000000 by linarith)
      (by linarith : 0≤t*10^14+x*piFloor/1048576) (by norm_num : (0:ℝ)≤0.000002)]
  have r' : (x*piFloor/1048576)^2/2 ≤ (t*10^14)^2/2 := by gcongr;linarith [cst.1]
  have s : (seed n i:ℝ)=(prec:ℝ)-U := by rw [seed,Int.cast_sub]
  rw [s,show (i:ℝ)*π/n/1048576=t by unfold t x; ring]
  have pr : (prec:ℝ)=10^28 := by norm_num [prec]
  rw [pr]
  constructor
  · exact abs_le.mpr ⟨by nlinarith,by linarith⟩
  · exact abs_le.mpr ⟨by linarith [(abs_le.mp cb').2],by linarith [(abs_le.mp cb').1]⟩

lemma growBound {z : ℤ} {a : ℝ} (s : ℕ) (h : |(z:ℝ)| ≤ prec)
    (e : |(z:ℝ)-prec*cos a| ≤ 2000000) :
    |(grow s z:ℝ)| ≤ prec ∧
    |(grow s z:ℝ)-prec*cos (2^s*a)| ≤ 2000001*(4:ℝ)^s-1 := by
  have P : 0 < prec := by norm_num [prec]
  have R : (0:ℝ) < prec := by exact_mod_cast P
  induction s with
  | zero => rw [grow,pow_zero,pow_zero,one_mul];exact ⟨h,by linarith⟩
  | succ s ih =>
    let y := grow s z
    let c := cos (2^s*a)
    have hc : |c| ≤ 1 := abs_cos_le_one _
    have hy : |(y:ℝ)| ≤ prec := ih.1
    have he : |(y:ℝ)-prec*c| ≤ 2000001*(4:ℝ)^s-1 := ih.2
    have E : |(y:ℝ)/prec+c| ≤ 2 := by
      apply (abs_add_le _ _).trans
      rw [abs_div,abs_of_pos R];linarith [(div_le_iff₀ R).mpr (show |(y:ℝ)|≤1*prec by linarith)]
    have B := mul_le_mul he E (abs_nonneg _) ((abs_nonneg _).trans he)
    rw [← abs_mul,show ((y:ℝ)-prec*c)*(y/prec+c)=y*y/prec-prec*c^2 by field_simp;ring] at B
    have ⟨f,g⟩ := floorI (a:=2*y*y) P
    push_cast at f g
    have w : (2:ℝ)*y*y/prec ≤ 2*prec := by
      rw [div_le_iff₀ R]
      nlinarith [abs_le.mp hy |>.1,abs_le.mp hy |>.2]
    have w' : 0 ≤ (↑(2*y*y/prec) : ℝ) := by exact_mod_cast Int.ediv_nonneg (show 0≤2*y*y by nlinarith only [sq_nonneg y]) P.le
    rw [grow,Int.cast_sub,show (2:ℝ)^(s+1)*a=2*(2^s*a) by ring,cos_two_mul,pow_succ (4:ℝ)]
    change |(↑(2*y*y/prec) : ℝ) - prec| ≤ _ ∧ |(↑(2*y*y/prec) : ℝ) - prec - prec*(2*c^2-1)| ≤ _
    have hh : (2:ℝ)*y*y/prec=2*(y*y/prec:ℝ) := by ring
    exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,
      abs_le.mpr ⟨by linarith [(abs_le.mp B).1],by linarith [(abs_le.mp B).2]⟩⟩

lemma approx (hn : 0 < n) (i : ℤ) :
    |(wave n i:ℝ)-prec*cosAt n i| ≤ tol := by
  have np : (0:ℤ) < n := by exact_mod_cast hn
  have mp : (0:ℤ)<2*n := by omega
  obtain ⟨h,e⟩ := startBound np (Int.emod_nonneg i mp.ne') (Int.emod_lt_of_pos i mp)
  have y := (growBound 20 h e).2
  have J : (↑(i%(2*n:ℤ)):ℝ)*π/n/1048576*(2:ℝ)^20 = (i:ℝ)*π/n - ↑(i/(2*n:ℤ))*(2*π) := by
    have X : (0:ℝ) < n := by exact_mod_cast hn
    rw [Int.emod_def]; push_cast;field_simp;ring
  rw [Int.cast_natCast,mul_comm ((2:ℝ)^20),J,Real.cos_sub_int_mul_two_pi] at y
  exact y.trans (by norm_num [tol])
end

section
lemma conjRot (t : ℝ) : conj (rot t) = rot (-t) := by
  rw [conj_inv (rot_abs _),rot,rot,Complex.ofReal_neg,neg_mul,Complex.exp_neg]

lemma lineSum (t : ℝ) : 1+rot t^2=(2:ℂ)*(↑(cos t):ℂ)*rot t := by
  have g : (2:ℂ)*(↑(cos t):ℂ)=rot t+conj (rot t) := by
    rw [←rot_re];apply Complex.ext <;> simp <;> ring
  rw [g,add_mul,mul_comm (conj _),inv_conj (rot_abs _),sq,add_comm]

lemma frame {a b : ℝ} (hw : ‖w‖=1) (f : onD 1 (rot a^2) z)
    (g : onD w (w*rot b^2) z) :
    |cos (2*a)+cos (2*b)-(cos (a-b)+cos (a+b))*(rot (b-a)*w).re| ≤
      |cos (a-b)-cos (a+b)| := by
  have u (t : ℝ) : ‖rot t^2‖=1 := by rw [norm_pow,rot_abs,one_pow]
  have p := common norm_one (u a) hw (by rw [norm_mul,hw,u,one_mul]) f g
  have h : w*conj (w*rot b^2) = conj (rot b^2) := by
    rw [map_mul,←mul_assoc,inv_conj hw,one_mul]
  have e (t : ℝ) : (conj (rot t^2)).re=cos (2*t) := by
    rw [Complex.conj_re,rot_mul,rot_re,Nat.cast_ofNat]
  have n : ‖w-w*rot b^2‖=2*|sin b| := by
    rw [show w-w*rot b^2=w*(1-rot b^2) by ring,norm_mul,hw,one_mul,chord]
  have E : ((1+rot a^2)*conj (w+w*rot b^2)).re =
      4*cos a*cos b*(rot (b-a)*w).re := by
    rw [show w+w*rot b^2=w*(1+rot b^2) by ring,lineSum,lineSum,←Complex.conj_re, map_mul,
      Complex.conj_conj,map_mul,map_mul,map_ofNat,Complex.conj_ofReal,conjRot]
    have ef : 2*↑(cos a)*rot (-a)*(w*(2*↑(cos b)*rot b)) =
        (↑(4*cos a*cos b):ℂ)*(rot (b-a)*w) := by
      rw [sub_eq_add_neg,rot_add];push_cast;ring
    rw [ef,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [one_mul,h,e,e,E,n,chord] at p
  rw [cos_sub,cos_add,show cos a*cos b+sin a*sin b+(cos a*cos b-sin a*sin b)=2*cos a*cos b by ring,
    show cos a*cos b+sin a*sin b-(cos a*cos b-sin a*sin b)=2*sin a*sin b by ring,abs_mul,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [abs_le] at p ⊢
  constructor <;> linarith [p.1,p.2]

def spin (n k j : ℕ) := (k:ℝ)*j*π/n
def X (n a b k : ℕ) := wave n (2*k*a) + wave n (2*k*b)
def Y (n a b k : ℕ) := wave n (k*(a-(b:ℤ))) + wave n (k*(a+(b:ℤ)))
def Z (n a b k : ℕ) := wave n (k*(a-(b:ℤ))) - wave n (k*(a+(b:ℤ)))
def ray (n a b k : ℕ) := rot (spin n k b - spin n k a)

lemma spinGen (n j k : ℕ) : (gen n^j)^k = rot (spin n k j)^2 := by
  simp only [gen,spin,rot_mul,Nat.cast_ofNat];congr 1;ring

lemma xy_sum {x y x' y' : ℝ} (a : |x-x'| ≤ tol) (b : |y-y'| ≤ tol) :
    |(x+y)-(x'+y')| ≤ 2*tol ∧ |(x-y)-(x'-y')| ≤ 2*tol := by
  rw [abs_le] at a b
  constructor <;> rw [abs_le] <;> constructor <;> linarith

set_option maxRecDepth 9000 in
lemma xyz (hn : 0 < n) (a b k : ℕ) :
    |(X n a b k:ℝ)-prec*(cos (2*spin n k a)+cos (2*spin n k b))| ≤ 2*tol ∧
    |(Y n a b k:ℝ)-prec*(cos (spin n k a-spin n k b)+cos (spin n k a+spin n k b))| ≤ 2*tol ∧
    |(Z n a b k:ℝ)-prec*(cos (spin n k a-spin n k b)-cos (spin n k a+spin n k b))| ≤ 2*tol := by
  have f (i : ℕ) : |(wave n (2*k*i):ℝ)-prec*cos (2*spin n k i)| ≤ tol := by
    have h := approx hn (2*k*i)
    rw [cosAt,show (↑(2*(k:ℤ)*i):ℝ)*π/n = 2*spin n k i by unfold spin;push_cast;ring] at h
    exact h
  have g := approx hn (k*(a-(b:ℤ)))
  have h := approx hn (k*(a+(b:ℤ)))
  rw [cosAt,show (↑((k:ℤ)*(a-(b:ℤ))):ℝ)*π/n=spin n k a-spin n k b by unfold spin;push_cast;ring] at g
  rw [cosAt,show (↑((k:ℤ)*(a+(b:ℤ))):ℝ)*π/n=spin n k a+spin n k b by unfold spin;push_cast;ring] at h
  simp only [X,Y,Z,Int.cast_add,Int.cast_sub,mul_add (↑prec : ℝ),mul_sub (↑prec : ℝ)]
  exact ⟨(xy_sum (f a) (f b)).1,xy_sum g h⟩

lemma gate_noise {a b c X Y Z r : ℝ}
    (f : |a-b*r| ≤ |c|) (hr : |r| ≤ 1)
    (x : |X-prec*a| ≤ 2*tol) (y : |Y-prec*b| ≤ 2*tol) (z : |Z-prec*c| ≤ 2*tol) :
    |X-Y*r| ≤ |Z|+6*tol := by
  have g : |(Y-prec*b)*r| ≤ 2*tol := by
    rw [abs_mul];simpa using mul_le_mul y hr (abs_nonneg _) ((abs_nonneg _).trans y)
  have pp : 0 ≤ (prec:ℝ) := by norm_num [prec]
  have p := mul_le_mul_of_nonneg_left f pp
  rw [←abs_of_nonneg pp,←abs_mul,←abs_mul] at p
  have t : |(prec:ℝ)*c| ≤ |Z|+2*tol := by
    rw [abs_le] at z ⊢
    constructor <;> linarith [le_abs_self Z,neg_le_abs Z]
  rw [abs_le] at p g x ⊢
  constructor <;> linarith
lemma gate (hn : 0 < n) (a b k : ℕ) (hw : ‖w‖=1)
    (e : onD 1 ((gen n^a)^k) z) (f : onD w (w*(gen n^b)^k) z) :
    |(X n a b k:ℝ)-(Y n a b k:ℝ)*(ray n a b k*w).re| ≤ |(Z n a b k:ℝ)|+6*tol := by
  rw [spinGen] at e f
  obtain ⟨i,j,l⟩ := xyz hn a b k
  exact gate_noise (frame hw e f) ((Complex.abs_re_le_norm _).trans (by rw [norm_mul,ray,rot_abs,hw,one_mul]))
    i j l

lemma ySmall {n : ℕ} (hn : 0 < n) (a b k : ℕ) : |Y n a b k| ≤ 3*prec := by
  have y := (xyz hn a b k).2.1
  have l := abs_le.mp (abs_cos_le_one (spin n k a-spin n k b))
  have r := abs_le.mp (abs_cos_le_one (spin n k a+spin n k b))
  have pp : (0:ℝ) ≤ prec := by norm_num [prec]
  have pt : (2:ℝ)*tol ≤ prec := by norm_num [prec,tol]
  have e : |(Y n a b k:ℝ)| ≤ 3*prec := by
    rw [abs_le] at y ⊢
    constructor <;> nlinarith
  exact_mod_cast e
end

/-! ## Finite tests and the lists of surviving pairs -/

section
def allLT : ℕ → (ℕ → Bool) → Bool
  | 0,_ => true
  | n+1,f => f n && allLT n f
def existsLT : ℕ → (ℕ → Bool) → Bool
  | 0,_ => false
  | n+1,f => f n || existsLT n f
def isUnitAt (k n : ℕ) : Bool := k.gcd n == 1
def level (b : ℕ) : ℤ := if b=1 then 5 else if b=3 then -3 else if b=5 then -4 else -7
def mask (n a b k : ℕ) (d : ℕ) : Bool :=
  decide (10*|X n a b k| - level d * |Y n a b k| > 10*|Z n a b k|+60*tol)
structure Probe where
  k : ℕ
  lo : ℕ
  tail : ℕ

-- Only the first excluded position on each side is needed.
def beyond (x y z w : ℤ) : Bool := decide (prec*(|z|+9*tol)<y*w-prec*x)
def edge (n j : ℕ) (x y z : ℤ) : Bool :=
  j==0 || (j≤n && (if 0≤y then beyond x y z (wave n (j-1:ℕ))
                    else beyond (-x) (-y) z (wave n (j-1:ℕ))))
def safe (n a b : ℕ) (r : Probe) : Bool :=
  let k := r.k
  let x := X n a b k
  let y := Y n a b k
  let z := Z n a b k
  isUnitAt k n && a≤n && edge n r.lo x y z && edge n r.tail x (-y) z
def foldAt (n t : ℕ) :=
  let j := t%(2*n)
  min j (2*n-j)
def passes (n a b i : ℕ) (r : Probe) : Bool :=
  let j := foldAt n (r.k*(2*i+b+2*n-a))
  r.lo ≤ j && r.tail ≤ n-j
def roster (m : ℕ) := if m=7 then 105 else if m=9 then 45 else if m=15 then 15 else 3*m
abbrev Duo := ℕ × ℕ
def inBook (book : List Duo) (x y : ℕ) : Bool := book.any (fun t => t.1 == min x y && t.2 == max x y)
def entry (g n i j : ℕ) (book : List Duo) : Bool :=
  (i*g % n == 0) && (j*g % n == 0) && inBook book (i*g/n) (j*g/n)
structure Trial where
  len : ℕ
  pos : ℕ
  mult : ℕ
  cap : ℕ
  probes : List Probe
def scan (m : ℕ) (book : List Duo) (r : Trial) : Bool :=
  let L := Nat.lcm m r.len
  let n := L*r.mult
  let a := n/m
  let b := n/r.len*r.pos
  (0 < r.len && 0 < r.mult &&
    (r.mult == 1 || r.mult == 3 || (r.mult == 5 && L%3==0) || (r.mult == 15 && L%21==0))) &&
    isUnitAt r.cap L && mask n a b r.cap r.mult && r.probes.all (safe n a b) &&
    allLT n (fun i =>
      let j := (i+b)%n
      i==0 || i==a || j==0 || j==a ||
        !(r.probes.all (passes n a b i)) || entry (roster m) n i j book)

def auditPaths (m : ℕ) (trials : List Trial) : Bool :=
  allLT (m+1) (fun l => l < 3 || l%2 == 0 ||
    allLT l (fun j => !(isUnitAt j l) ||
      existsLT l (fun i =>
        let k := 1+m*i
        isUnitAt k l && trials.any (fun r => r.len == l && (j*k%l == r.pos || j*k%l+r.pos==l)))))

def closedBook (m : ℕ) (book : List Duo) : Bool :=
  let g := roster m
  allLT g (fun i => !(isUnitAt i g && i%m==1) ||
    book.all (fun t => inBook book (t.1*i%g) (t.2*i%g)))
end

/-! ## Why the finite tests cover the possible positions -/

section
variable {i j g : ℕ} {f : ℕ → Bool} {book : List Duo}
lemma each (e : allLT n f) (h : i < n) : f i := by
  induction n with
  | zero => omega
  | succ n a =>
    rw [allLT,Bool.and_eq_true] at e
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with t|rfl
    · exact a e.2 t
    · exact e.1

lemma someLT (e : existsLT n f) : ∃ i < n, f i := by
  induction n with
  | zero => simp [existsLT] at e
  | succ n a =>
    rw [existsLT,Bool.or_eq_true] at e
    rcases e with h|h
    · exact ⟨n,Nat.lt_succ_self _,h⟩
    obtain ⟨j,hj,b⟩ := a h
    exact ⟨j,by omega,b⟩

lemma is_u (h : isUnitAt i n) : i.Coprime n := by
  simpa only [isUnitAt,beq_iff_eq] using h
lemma eqMod (h : z^n=1) (i : ℕ) : z^(i%n)=z^i :=
  pow_eq_pow_of_modEq (show i%n ≡ i [MOD n] from Nat.mod_mod _ _) h
lemma eqGen (hn : 0 < n) (i : ℕ) : gen n^(i%n)=gen n^i := eqMod (generator hn).pow_eq_one _
lemma equal_angles (hn : 0 < n) (hg : 0<g) (h : n ∣ i*g) :
    gen g^(i*g/n)=gen n^i := by
  rw [gen,gen,rot_mul,rot_mul]
  congr 1
  rw [Nat.cast_div h (by positivity),Nat.cast_mul]
  field_simp

def known (m : ℕ) (book : List Duo) (a b : ℂ) :=
  ∃ t ∈ book,
    (a=gen (roster m)^t.1 ∧ b=gen (roster m)^t.2) ∨
    (b=gen (roster m)^t.1 ∧ a=gen (roster m)^t.2)

lemma known.swap (h : known m book a b) : known m book b a := by
  obtain ⟨r,f,H⟩ := h
  exact ⟨r,f,H.symm⟩

lemma record (h : inBook book i j) :
    known m book (gen (roster m)^i) (gen (roster m)^j) := by
  simp only [inBook,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨t,ht,hi,hj⟩ := h
  refine ⟨t,ht,?_⟩
  rcases le_total i j with h|h
  · left;rw [hi,hj,min_eq_left h,max_eq_right h];exact ⟨rfl,rfl⟩
  · right;rw [hi,hj,min_eq_right h,max_eq_left h];exact ⟨rfl,rfl⟩

lemma size_ok (hm : 0 < m) : 0 < roster m ∧ m ∣ roster m := by
  unfold roster
  split_ifs <;> subst_vars <;> constructor <;> first | decide | positivity | exact dvd_mul_left _ _

lemma record_from (hm : 0 < m) (hn : 0 < n) (e : entry (roster m) n i j book) :
    known m book (gen n^i) (gen n^j) := by
  simp only [entry,Bool.and_eq_true,beq_iff_eq] at e
  have H := record (m:=m) e.2
  rw [equal_angles hn (size_ok hm).1 (Nat.dvd_of_mod_eq_zero e.1.1),
    equal_angles hn (size_ok hm).1 (Nat.dvd_of_mod_eq_zero e.1.2)] at H
  exact H

lemma known_action (H : known m book a b) (hc : closedBook m book)
    (hm : 1 < m) (σ : Sym) (f : σ (gen m)=gen m) : known m book (σ a) (σ b) := by
  let g := roster m
  have hp : 0 < m := by omega
  obtain ⟨hg,hd⟩ := size_ok hp
  let : NeZero g := ⟨hg.ne'⟩
  have S : IsPrimitiveRoot (σ (gen g)) g := by
    rw [IsPrimitiveRoot.iff_orderOf,actOrder,←(generator hg).eq_orderOf]
  obtain ⟨i,hi,u,he⟩ := (generator hg).isPrimitiveRoot_iff.mp S
  have eq : i%m=1 := by
    have e : gen m^i=gen m := by
      rw [←expand_gen hd hp hg,pow_right_comm,he,←map_pow,expand_gen hd hp hg,f]
    exact (generator hp).pow_inj (Nat.mod_lt _ hp) hm (by rw [eqGen hp,e,pow_one])
  have E := each (show allLT g _ = true from hc) hi
  have k : isUnitAt i (roster m) := by simpa only [isUnitAt,beq_iff_eq] using u
  simp only [k,eq,beq_self_eq_true,Bool.and_self,Bool.not_true,Bool.false_or,List.all_eq_true] at E
  obtain ⟨r,hr,h⟩ := H
  have Q := record (m:=m) (E r hr)
  rw [eqGen hg,eqGen hg,pow_mul,pow_mul,pow_right_comm,pow_right_comm (gen (roster m)) r.2,he,←map_pow,←map_pow] at Q
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Q
  · exact Q.swap
end

section
variable {j i L N A B : ℕ}
lemma aligned {c X Y b : ℝ} (gap : 10*|X|-c*|Y| > 10*b) (hu : ‖u‖=1)
    (h : ∀ σ : Sym, fixes L σ → |X-Y*(u*σ a).re| ≤ b) :
    ∃ w : ℂ, ‖w‖=1 ∧ locked L (c/10) a w := by
  have test {v r : ℝ} (hv : 0≤v) (hh : c*v<10*(v*r)) : c/10 < r := by
    by_contra! e
    nlinarith [mul_le_mul_of_nonneg_left e hv]
  rcases le_total 0 X with xp|xp <;> rcases le_total 0 Y with yp|yp
  · rw [abs_of_nonneg xp,abs_of_nonneg yp] at gap
    exact ⟨u,hu,fun σ hσ => test yp (by linarith [(abs_le.mp (h σ hσ)).2])⟩
  · rw [abs_of_nonneg xp,abs_of_nonpos yp] at gap
    refine ⟨-u,by rwa [norm_neg],fun σ hσ => ?_⟩
    rw [neg_mul,Complex.neg_re]
    exact test (neg_nonneg.mpr yp) (by linarith [(abs_le.mp (h σ hσ)).2])
  · rw [abs_of_nonpos xp,abs_of_nonneg yp] at gap
    refine ⟨-u,by rwa [norm_neg],fun σ hσ => ?_⟩
    rw [neg_mul,Complex.neg_re]
    exact test yp (by linarith [(abs_le.mp (h σ hσ)).1])
  · rw [abs_of_nonpos xp,abs_of_nonpos yp] at gap
    exact ⟨u,hu,fun σ hσ => test (neg_nonneg.mpr yp) (by linarith [(abs_le.mp (h σ hσ)).1])⟩

lemma mask_order (hn : Odd n) (hu : u^n=1) (hN : 0<N) (hL : 0<L)
    (hm : mask N A B k d) (h : allowance L ((level d:ℝ)/10) d)
    (f : ∀ τ : Sym, fixes L τ → ∃ z : ℂ, onD 1 ((gen N^A)^k) z ∧
      onD (τ u) (τ u*(gen N^B)^k) z) :
    u^(L*d)=1 := by
  have P : 10*|(X N A B k:ℝ)|-(level d:ℝ)*|(Y N A B k:ℝ)| > 10*(|(Z N A B k:ℝ)|+6*tol) := by
    rw [mul_add,← mul_assoc (10:ℝ) 6,show (10:ℝ)*6=60 by norm_num]
    unfold mask at hm
    exact_mod_cast of_decide_eq_true hm
  have T (τ : Sym) (hτ : fixes L τ) :
      |(X N A B k:ℝ)-Y N A B k*(ray N A B k*τ u).re| ≤ |(Z N A B k:ℝ)|+6*tol := by
    obtain ⟨z,r,s⟩ := f τ hτ
    exact gate hN A B k (rootAbs hn (rootMap τ hu)) r s
  obtain ⟨w,hw,hw'⟩ := aligned P (show ‖ray N A B k‖=1 by apply rot_abs) T
  exact lock_order hL (rootOdd hn (by rw [pow_right_comm,hu,one_pow]))
    (rootAbs hn hu) hw hw' h

lemma mask_lift (hn : Odd n) (hu : u^n=1) (hL : 0<L) (hd : 0 < d)
    (hk : k.Coprime L) (hN : N=L*d)
    (ha : (gen N^A)^L=1) (hb : (gen N^B)^L=1)
    (o : orbit 1 (gen N^A) u (u*gen N^B))
    (hm : mask N A B k d) (h : allowance L ((level d:ℝ)/10) d) :
    u^N=1 := by
  obtain ⟨σ,hσ⟩ := turnAll hL hk
  have e : 0<N := hN.symm ▸ Nat.mul_pos hL hd
  apply σ.injective
  rw [map_one,map_pow,hN]
  apply mask_order hn (rootMap σ hu) e hL hm h
  intro τ ht
  have f := o (σ.trans τ)
  have Q {x : ℂ} (hx : x^L=1) : τ (σ x)=x^k := by rw [hσ _ hx,map_pow,ht _ hx]
  simpa only [RingEquiv.trans_apply,map_one,map_mul,Q ha,Q hb] using f
end

section
variable {i j N A B : ℕ}

lemma fold_le (n t : ℕ) : foldAt n t ≤ n := by
  unfold foldAt
  dsimp
  omega

lemma fold_cos (hn : 0 < n) (t : ℕ) :
    cos ((foldAt n t:ℝ)*π/n)=cos ((t:ℝ)*π/n) := by
  let j := t%(2*n)
  let d := t/(2*n)
  have l : j < 2*n := Nat.mod_lt _ (by omega)
  have h : (j:ℝ)+2*n*d=t := by exact_mod_cast Nat.mod_add_div t (2*n)
  have g : cos ((j:ℝ)*π/n)=cos ((t:ℝ)*π/n) := by
    have f : (j:ℝ)*π/n=(t:ℝ)*π/n-↑(d:ℤ)*(2*π) := by
      push_cast
      rw [←h];field_simp;ring
    rw [f,cos_sub_int_mul_two_pi]
  rw [←g]
  change cos ((↑(min j (2*n-j)):ℝ)*π/n)=_
  rcases le_total j (2*n-j) with p|p
  · rw [min_eq_left p]
  rw [min_eq_right p,Nat.cast_sub l.le,Nat.cast_mul,Nat.cast_ofNat,
    show ((2:ℝ)*n-j)*π/n=2*π-j*π/n by field_simp,cos_two_pi_sub]

lemma fold_argument (hn : 0 < N) (ha : A≤N) (k i B : ℕ) :
    cosAt N (k*(2*(i:ℤ)+B-A))=cos ((foldAt N (k*(2*i+B+2*N-A)):ℝ)*π/N) := by
  rw [fold_cos hn,cosAt,Nat.cast_mul,Nat.cast_sub (by omega)]
  push_cast
  rw [show (k:ℝ)*(2*i+B-A)*π/N=(k:ℝ)*(2*i+B+2*N-A)*π/N-↑(k:ℤ)*(2*π) by
    push_cast;field_simp;ring,cos_sub_int_mul_two_pi]

lemma cannot_exceed {X Y Z : ℤ} {r s : ℝ} (hY : |Y|≤3*prec)
    (gate : |(X:ℝ)-Y*r| ≤ |(Z:ℝ)|+6*tol)
    (h : (Y:ℝ)*s≤Y*r) {w : ℤ} (hw : |(w:ℝ)-prec*s| ≤ tol)
    (g : beyond X Y Z w) : False := by
  have P : (0:ℝ) ≤ prec := by norm_num [prec]
  have y : |(Y:ℝ)|≤3*prec := by exact_mod_cast hY
  have e := mul_le_mul y hw (abs_nonneg _) ((abs_nonneg _).trans y)
  rw [←abs_mul] at e
  have f : (prec:ℝ)*(|(Z:ℝ)|+9*tol)<Y*(w:ℝ)-prec*(X:ℝ) := by
    unfold beyond at g
    exact_mod_cast of_decide_eq_true g
  have c : (Y:ℝ)*s-X ≤ |(Z:ℝ)|+6*tol := by linarith [(abs_le.mp gate).1]
  linarith only [mul_le_mul_of_nonneg_left c P,(abs_le.mp e).2,f]

lemma edge_ok {X Y Z : ℤ} (hn : 0 < n) (hy : |Y|≤3*prec) (e : edge n j X Y Z)
    (g : |(X:ℝ)-Y*cos ((i:ℝ)*π/n)| ≤ |(Z:ℝ)|+6*tol) : j ≤ i := by
  by_contra! h
  simp only [edge,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,decide_eq_true_eq] at e
  obtain ⟨p,c⟩ := e.resolve_left (by omega)
  have v : ((j-1:ℕ):ℝ)≤n := by exact_mod_cast (by omega : j-1≤n)
  have u : (i:ℝ)≤(j-1:ℕ) := by exact_mod_cast (by omega : i ≤ j-1)
  have l : cos (((j-1:ℕ):ℝ)*π/n) ≤ cos ((i:ℝ)*π/n) := by
    apply cos_le_cos_of_nonneg_of_le_pi (by positivity)
    · rw [div_le_iff₀ (by positivity : (0:ℝ)<n),mul_comm π]
      exact mul_le_mul_of_nonneg_right v pi_pos.le
    · gcongr
  have t := approx hn (j-1:ℕ)
  unfold cosAt at t
  rw [Int.cast_natCast] at t
  split_ifs at c with f
  · exact cannot_exceed hy g (mul_le_mul_of_nonneg_left l (by exact_mod_cast f)) t c
  · have z : (0:ℝ)≤↑(-Y) := by exact_mod_cast (by omega : 0 ≤ -Y)
    have s : |(↑(-X):ℝ)-↑(-Y)*cos ((i:ℝ)*π/n)| ≤ |(Z:ℝ)|+6*tol := by
      rw [Int.cast_neg,Int.cast_neg,neg_mul,neg_sub_neg,abs_sub_comm]
      exact g
    exact cannot_exceed (by rwa [abs_neg]) s (mul_le_mul_of_nonneg_left l z) t c

lemma pass_one {r : Probe} (hN : 0<N) (c : safe N A B r)
    (o : orbit 1 (gen N^A) (gen N^i) (gen N^i*gen N^B)) :
    passes N A B i r := by
  simp only [safe,Bool.and_eq_true,decide_eq_true_eq] at c
  obtain ⟨⟨⟨hk,hA⟩,l⟩,u⟩ := c
  let k := r.k
  obtain ⟨σ,f⟩ := turnAll hN (is_u hk)
  have e (j : ℕ) : σ (gen N^j)=(gen N^j)^k :=
    f _ (by rw [pow_right_comm,(generator hN).pow_eq_one,one_pow])
  obtain ⟨z,p,q⟩ := o σ
  rw [map_one,e] at p
  rw [map_mul,e,e] at q
  have U : ‖(gen N^i)^k‖=1 := by simp only [norm_pow,absGen,one_pow]
  have g := gate hN A B k U p q
  have T : (ray N A B k*(gen N^i)^k).re = cosAt N (k*(2*(i:ℤ)+B-A)) := by
    rw [ray,gen,rot_mul,rot_mul,← rot_add,rot_re,cosAt]
    unfold spin;push_cast;congr 1;ring
  rw [T,fold_argument hN hA] at g
  have y := ySmall hN A B k
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨edge_ok hN y l g,edge_ok hN (by rw [abs_neg];exact y) u ?_⟩
  let j := foldAt N (k*(2*i+B+2*N-A))
  have hj : j≤N := fold_le _ _
  rw [Nat.cast_sub hj,show ((N:ℝ)-j)*π/N=π-j*π/N by field_simp,
    cos_pi_sub,Int.cast_neg,neg_mul_neg]
  exact g
end

section
variable {book : List Duo} {i j N A B g : ℕ}

lemma level_check (d L : ℕ)
    (h : d=1 ∨ d=3 ∨ d=5 ∧ L%3=0 ∨ d=15 ∧ L%21=0) :
    allowance L ((level d:ℝ)/10) d := by
  rcases h with rfl|rfl|⟨rfl,f⟩|⟨rfl,f⟩
  · exact .inl ⟨by norm_num [level],rfl⟩
  · exact .inr (.inl ⟨by norm_num [level],rfl⟩)
  · exact .inr (.inr (.inl ⟨by norm_num [level],rfl,Nat.dvd_of_mod_eq_zero f⟩))
  · exact .inr (.inr (.inr ⟨by norm_num [level],rfl,Nat.dvd_of_mod_eq_zero f⟩))

lemma readChecks (hm : 0 < m) (hN : 0 < N) (ks : List Probe)
    (hK : ks.all (safe N A B)) (hi : i<N) (E : gen N^A=gen m)
    (p : off m (gen N^i)) (q : off m (gen N^i*gen N^B))
    (o : orbit 1 (gen N^A) (gen N^i) (gen N^i*gen N^B))
    (g : allLT N (fun i =>
      let j := (i+B)%N
      i==0 || i==A || j==0 || j==A || !(ks.all (passes N A B i)) ||
        entry (roster m) N i j book)) :
    known m book (gen N^i) (gen N^i*gen N^B) := by
  have ok : ks.all (passes N A B i) := List.all_eq_true.mpr (fun k hk =>
    pass_one hN (List.all_eq_true.mp hK k hk) o)
  have e := each g hi
  have f : gen N^((i+B)%N)=gen N^i*gen N^B := by rw [eqGen hN,pow_add]
  have L (j : ℕ) (u : off m (gen N^j)) : j≠0 ∧ j≠A :=
    ⟨fun h => u.1 (by rw [h,pow_zero]),fun h => u.2 (by rw [h,E])⟩
  rw [←f] at q ⊢
  apply record_from hm hN
  simpa only [ok,Bool.not_true,Bool.or_eq_true,beq_iff_eq,(L _ p).1,(L _ p).2,
    (L _ q).1,(L _ q).2,false_or,Bool.false_eq_true] using e

set_option maxRecDepth 9000 in
lemma readTrial (hm : 0 < m) (hn : Odd n) (ha : a^n=1) (p : off m a) (q : off m b)
    (o : orbit 1 (gen m) a b) (r : Trial) (h : scan m book r)
    (e : b=a*gen r.len^r.pos) : known m book a b := by
  simp only [scan,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hl,hd⟩,hc⟩,hu⟩,hp⟩,hk⟩,he⟩ := h
  let L := m.lcm r.len
  let N := L*r.mult
  have hL := Nat.lcm_pos hm hl
  have hN := Nat.mul_pos hL hd
  have hm' : m ∣ L := Nat.dvd_lcm_left _ _
  have hl' : r.len ∣ L := Nat.dvd_lcm_right _ _
  have da := expand_gen (dvd_mul_of_dvd_left hm' r.mult) hm hN
  have db : gen N^(N/r.len*r.pos)=gen r.len^r.pos := by
    rw [pow_mul,expand_gen (dvd_mul_of_dvd_left hl' r.mult) hl hN]
  subst b
  rw [←db] at q o ⊢
  conv at o => arg 2; rw [←da]
  have ga : (gen N^(N/m))^L=1 := by rw [da];exact rootRaise (generator hm).pow_eq_one hm'
  have gb : (gen N^(N/r.len*r.pos))^L=1 := by
    rw [db,pow_right_comm,rootRaise (generator hl).pow_eq_one hl',one_pow]
  have ord := mask_lift hn ha hL hd (is_u hu) rfl ga gb o hp (level_check _ _ (by tauto))
  obtain ⟨i,hi,rfl⟩ := to_index ord hN
  exact readChecks hm hN _ hk hi da p q o he

def reach (m : ℕ) (book : List Duo) :=
  ∀ {n : ℕ} {a b : ℂ}, Odd n → a^n=1 → b^n=1 → a≠b → off m a → off m b →
    orderOf (b/a) ≤ m → orbit 1 (gen m) a b → known m book a b

lemma relateIndex {x y : ℂ} (hy : y≠0) (e : x/y=gen l^i)
    (g : i=j ∨ i+j=l) (hl : 0 < l) :
    x=y*gen l^j ∨ y=x*gen l^j := by
  have f := (div_eq_iff hy).mp e
  rcases g with rfl|h
  · exact .inl (f.trans (mul_comm _ _))
  · right;rw [f,mul_right_comm,←pow_add,h,(generator hl).pow_eq_one,one_mul]

set_option maxRecDepth 8000 in
lemma reach_ok {rs : List Trial} (hm : 1 < m) (all : rs.all (scan m book))
    (h : auditPaths m rs) (cl : closedBook m book) : reach m book := by
  intro n a b hn ha hb ne p q hd o
  have an := nz (rootAbs hn ha)
  have hroot := rootDiv hb ha
  let l := orderOf (b/a)
  have hl := rootOdd hn hroot
  have hg : 3 ≤ l := order_ge hn hroot (fun w => ne ((div_eq_one_iff_eq an).mp w).symm)
  let : NeZero l := ⟨hl.pos.ne'⟩
  obtain ⟨j,hj,ju,e⟩ := (generator hl.pos).isPrimitiveRoot_iff.mp (IsPrimitiveRoot.orderOf (b/a))
  have hs := each (show allLT (m+1) _ from h) (Nat.lt_succ_of_le hd)
  have he : l%2≠0 := by obtain ⟨i,t⟩ := hl;change l=2*i+1 at t;omega
  have h₃ : ¬ l < 3 := by omega
  change (decide (l<3) || l%2==0 || _) = true at hs
  simp only [h₃,decide_false,beq_iff_eq,Bool.or_eq_true,Bool.false_eq_true,he,false_or] at hs
  have hx := each hs hj
  have ui : isUnitAt j l := by simpa only [isUnitAt,beq_iff_eq] using ju
  rw [ui,Bool.not_true,Bool.false_or] at hx
  obtain ⟨i,hi,F⟩ := someLT hx
  simp only [Bool.and_eq_true,List.any_eq_true,beq_iff_eq,Bool.or_eq_true] at F
  obtain ⟨F, r,hr,rl,c⟩ := F
  let k := 1+m*i
  have hu : k.Coprime l := is_u F
  have hkm : k.Coprime m := (Nat.coprime_add_mul_left_left 1 m i).mpr (Nat.coprime_one_left _)
  have pm := Nat.zero_lt_of_lt hm
  obtain ⟨σ,f⟩ := turnAll (Nat.mul_pos pm hl.pos) (hkm.mul_right hu)
  have G : σ (gen m) = gen m := by
    rw [f _ (rootRaise (generator pm).pow_eq_one (dvd_mul_right m l)),
      show k=1+m*i from rfl,pow_add,pow_one,pow_mul,(generator pm).pow_eq_one,one_pow,mul_one]
  have GG : σ.symm (gen m)=gen m := by exact (σ.symm_apply_eq.mpr G.symm)
  have T : σ b / σ a=gen l^(j*k%l) := by
    rw [← map_div₀,←e,map_pow,f _ (rootRaise (generator hl.pos).pow_eq_one (dvd_mul_left l m)),
      eqGen hl.pos,pow_mul,pow_right_comm]
  have O := o.move σ
  rw [map_one,G] at O
  have P (z : ℂ) (hz : off m z) : off m (σ z) := by
    rw [off,←map_one σ,←G,σ.injective.ne_iff,σ.injective.ne_iff]
    exact hz
  have V : known m book (σ a) (σ b) := by
    have W := List.all_eq_true.mp all r hr
    have I := relateIndex (j:=r.pos) (by rw [←map_zero σ,σ.injective.ne_iff];exact an) T c hl.pos
    change r.len = l at rl
    rw [←rl] at I
    rcases I with Z|Z
    · exact readTrial pm hn (rootMap σ ha) (P _ p) (P _ q) O r W Z
    · exact (readTrial pm hn (rootMap σ hb) (P _ q) (P _ p) O.rev r W Z).swap
  simpa using known_action V cl hm σ.symm GG
end

def book7 : List Duo := [(3, 87),(5, 40),(5, 80),(10, 40),(10, 80),(12, 33),(18, 39),(18, 81),(20, 55),(20, 65),
    (24, 66),(25, 60),(39, 102),(54, 96),(55, 100),(60, 95),(65, 100),(81, 102)]
def tracks7 : List Trial := [
  ⟨3,1,15,1,[⟨1,25,81⟩,⟨83,25,81⟩,⟨41,25,81⟩,⟨8,25,81⟩,⟨13,25,81⟩,⟨127,25,81⟩,⟨71,25,81⟩]⟩,
  ⟨5,1,3,1,[⟨1,5,63⟩,⟨29,5,63⟩,⟨34,5,63⟩]⟩,
  ⟨7,1,1,1,[⟨1,0,5⟩]⟩,
  ⟨7,2,3,1,[⟨1,2,9⟩,⟨8,9,2⟩]⟩,
  ⟨7,3,3,2,[⟨2,9,2⟩,⟨5,9,2⟩]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk7 : ((tracks7.all (scan 7 book7) && auditPaths 7 tracks7 && closedBook 7 book7) = true) := by decide +kernel

def book9 : List Duo := [(2, 38),(3, 12),(11, 29),(21, 39)]
def tracks9 : List Trial := [
  ⟨3,1,5,1,[⟨1,7,18⟩,⟨19,7,18⟩,⟨8,7,18⟩]⟩,
  ⟨5,1,3,19,[⟨1,11,88⟩,⟨19,11,88⟩,⟨26,11,88⟩]⟩,
  ⟨7,1,1,1,[⟨1,2,46⟩,⟨8,2,46⟩,⟨19,32,9⟩]⟩,
  ⟨9,1,1,1,[⟨1,0,7⟩]⟩,
  ⟨9,2,3,1,[⟨1,3,17⟩,⟨8,17,3⟩]⟩,
  ⟨9,4,3,2,[⟨2,17,3⟩,⟨7,3,17⟩]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk9 : ((tracks9.all (scan 9 book9) && auditPaths 9 tracks9 && closedBook 9 book9) = true) := by decide +kernel

def book11 : List Duo := [(1, 23),(2, 13),(4, 26),(5, 16),(10, 32),(20, 31)]
def tracks11 : List Trial := [
  ⟨3,1,3,1,[⟨1,17,45⟩,⟨10,17,45⟩,⟨23,17,45⟩,⟨34,17,45⟩]⟩,
  ⟨5,1,1,21,[⟨1,6,38⟩,⟨9,29,1⟩,⟨19,2,15⟩]⟩,
  ⟨7,1,1,34,[⟨1,4,58⟩,⟨12,43,12⟩,⟨8,7,35⟩]⟩,
  ⟨9,1,1,1,[⟨1,2,78⟩,⟨8,13,53⟩,⟨10,2,78⟩]⟩,
  ⟨11,1,1,1,[⟨1,0,9⟩]⟩,
  ⟨11,2,1,1,[⟨1,1,8⟩]⟩,
  ⟨11,3,3,1,[⟨1,5,19⟩,⟨7,13,6⟩]⟩,
  ⟨11,4,3,3,[⟨8,5,19⟩,⟨10,13,6⟩]⟩,
  ⟨11,5,1,2,[⟨2,8,1⟩]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk11 : ((tracks11.all (scan 11 book11) && auditPaths 11 tracks11 && closedBook 11 book11) = true) := by decide +kernel

def book13 : List Duo := [(1, 14),(2, 28),(4, 17),(25, 38)]
def tracks13 : List Trial := [
  ⟨3,1,3,1,[⟨1,23,58⟩,⟨14,23,58⟩,⟨25,23,58⟩]⟩,
  ⟨5,1,1,14,[⟨1,8,46⟩,⟨11,38,3⟩,⟨12,19,10⟩]⟩,
  ⟨7,1,1,27,[⟨1,6,70⟩,⟨12,53,16⟩,⟨15,61,1⟩]⟩,
  ⟨9,1,1,1,[⟨1,4,95⟩,⟨10,12,71⟩,⟨17,54,16⟩]⟩,
  ⟨11,1,1,12,[⟨1,2,119⟩,⟨10,18,91⟩,⟨12,2,119⟩]⟩,
  ⟨13,1,1,1,[⟨1,0,11⟩]⟩,
  ⟨13,2,1,1,[⟨1,1,10⟩]⟩,
  ⟨13,3,3,1,[⟨1,6,26⟩,⟨4,22,8⟩]⟩,
  ⟨13,4,3,3,[⟨10,6,26⟩,⟨1,8,22⟩]⟩,
  ⟨13,5,3,3,[⟨2,21,3⟩,⟨5,7,14⟩,⟨11,21,3⟩]⟩,
  ⟨13,6,1,2,[⟨2,10,1⟩]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk13 : ((tracks13.all (scan 13 book13) && auditPaths 13 tracks13 && closedBook 13 book13) = true) := by decide +kernel

def book15 : List Duo := [(2, 8),(8, 14)]
def tracks15 : List Trial := [
  ⟨3,1,3,1,[⟨1,10,24⟩,⟨13,14,5⟩,⟨14,10,24⟩]⟩,
  ⟨5,1,1,1,[⟨1,2,11⟩]⟩,
  ⟨5,2,3,2,[⟨2,28,3⟩,⟨13,3,28⟩,⟨14,16,9⟩]⟩,
  ⟨7,1,1,29,[⟨1,8,82⟩,⟨13,73,1⟩,⟨16,63,20⟩]⟩,
  ⟨9,1,1,1,[⟨1,2,37⟩,⟨16,31,7⟩]⟩,
  ⟨11,1,1,1,[⟨1,4,139⟩,⟨14,30,102⟩,⟨13,7,106⟩]⟩,
  ⟨13,1,1,14,[⟨1,2,167⟩,⟨14,2,167⟩,⟨16,29,132⟩]⟩,
  ⟨15,1,1,1,[⟨1,0,13⟩]⟩,
  ⟨15,2,1,1,[⟨1,1,12⟩]⟩,
  ⟨15,4,3,4,[⟨1,8,29⟩,⟨4,29,8⟩]⟩,
  ⟨15,7,1,2,[⟨2,12,1⟩]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk15 : ((tracks15.all (scan 15 book15) && auditPaths 15 tracks15 && closedBook 15 book15) = true) := by decide +kernel

def book17 : List Duo := [(1, 35),(2, 19),(4, 38),(16, 50)]
def tracks17 : List Trial := [
  ⟨3,1,3,16,[⟨1,35,83⟩,⟨16,35,83⟩]⟩,
  ⟨5,1,1,16,[⟨1,12,62⟩,⟨14,2,46⟩,⟨16,12,62⟩]⟩,
  ⟨7,1,1,50,[⟨1,10,94⟩,⟨13,64,9⟩,⟨15,86,3⟩]⟩,
  ⟨9,1,1,35,[⟨1,8,127⟩,⟨16,107,23⟩,⟨19,116,1⟩]⟩,
  ⟨11,1,1,67,[⟨1,6,159⟩,⟨32,146,5⟩,⟨12,30,100⟩]⟩,
  ⟨13,1,1,1,[⟨1,4,191⟩,⟨14,21,161⟩,⟨12,40,125⟩]⟩,
  ⟨15,1,1,16,[⟨1,2,223⟩,⟨14,27,189⟩,⟨16,2,223⟩]⟩,
  ⟨17,1,1,1,[⟨1,0,15⟩]⟩,
  ⟨17,2,1,1,[⟨1,1,14⟩]⟩,
  ⟨17,3,1,1,[⟨1,2,13⟩]⟩,
  ⟨17,4,1,1,[⟨1,3,12⟩]⟩,
  ⟨17,5,1,3,[⟨1,4,11⟩]⟩,
  ⟨17,6,1,3,[⟨1,4,9⟩]⟩,
  ⟨17,7,1,2,[⟨5,4,11⟩]⟩,
  ⟨17,8,1,2,[⟨2,14,1⟩]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk17 : ((tracks17.all (scan 17 book17) && auditPaths 17 tracks17 && closedBook 17 book17) = true) := by decide +kernel

def book19 : List Duo := [(4, 23),(37, 56)]
def tracks19 : List Trial := [
  ⟨3,1,3,20,[⟨1,41,95⟩,⟨20,41,95⟩,⟨16,8,27⟩]⟩,
  ⟨5,1,1,39,[⟨1,14,70⟩,⟨16,4,54⟩,⟨14,3,29⟩]⟩,
  ⟨7,1,1,1,[⟨1,12,106⟩,⟨15,77,8⟩,⟨6,44,12⟩]⟩,
  ⟨9,1,1,37,[⟨1,10,143⟩,⟨17,132,1⟩,⟨20,121,27⟩]⟩,
  ⟨11,1,1,1,[⟨1,8,179⟩,⟨18,104,51⟩,⟨12,33,73⟩]⟩,
  ⟨13,1,1,77,[⟨1,6,215⟩,⟨14,40,152⟩,⟨17,36,117⟩]⟩,
  ⟨15,1,1,134,[⟨1,4,251⟩,⟨14,49,180⟩,⟨16,25,218⟩]⟩,
  ⟨17,1,1,1,[⟨1,2,287⟩,⟨16,31,250⟩,⟨18,2,287⟩]⟩,
  ⟨19,1,1,1,[⟨1,0,17⟩]⟩,
  ⟨19,2,1,1,[⟨1,1,16⟩]⟩,
  ⟨19,3,1,1,[⟨1,2,15⟩]⟩,
  ⟨19,4,1,1,[⟨1,3,14⟩]⟩,
  ⟨19,5,1,4,[⟨1,4,13⟩]⟩,
  ⟨19,6,1,3,[⟨1,5,12⟩]⟩,
  ⟨19,7,1,3,[⟨1,5,10⟩]⟩,
  ⟨19,8,1,2,[⟨7,10,5⟩]⟩,
  ⟨19,9,1,2,[⟨2,16,1⟩]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk19 : ((tracks19.all (scan 19 book19) && auditPaths 19 tracks19 && closedBook 19 book19) = true) := by decide +kernel

def book21 : List Duo := []
def tracks21 : List Trial := [
  ⟨3,1,3,1,[⟨1,16,36⟩,⟨19,28,11⟩,⟨20,16,36⟩]⟩,
  ⟨5,1,1,41,[⟨1,16,78⟩,⟨16,3,41⟩,⟨19,71,10⟩]⟩,
  ⟨7,1,1,1,[⟨1,2,17⟩]⟩,
  ⟨7,2,3,1,[⟨1,14,40⟩,⟨25,3,39⟩]⟩,
  ⟨7,3,1,2,[⟨2,16,1⟩,⟨5,2,12⟩]⟩,
  ⟨9,1,1,1,[⟨1,4,53⟩,⟨17,42,5⟩]⟩,
  ⟨11,1,1,1,[⟨1,10,199⟩,⟨20,176,30⟩,⟨23,187,1⟩]⟩,
  ⟨13,1,1,1,[⟨1,8,239⟩,⟨22,165,63⟩,⟨16,1,76⟩]⟩,
  ⟨15,1,1,1,[⟨1,2,93⟩,⟨16,17,70⟩]⟩,
  ⟨17,1,1,1,[⟨1,4,319⟩,⟨16,59,242⟩,⟨19,8,277⟩]⟩,
  ⟨19,1,1,1,[⟨1,2,359⟩,⟨20,2,359⟩,⟨17,30,267⟩]⟩,
  ⟨21,1,1,1,[⟨1,0,19⟩]⟩,
  ⟨21,2,1,1,[⟨1,1,18⟩]⟩,
  ⟨21,4,1,1,[⟨1,3,16⟩]⟩,
  ⟨21,5,1,4,[⟨1,4,15⟩]⟩,
  ⟨21,8,3,2,[⟨2,39,8⟩,⟨16,39,8⟩]⟩,
  ⟨21,10,1,2,[⟨2,18,1⟩]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk21 : ((tracks21.all (scan 21 book21) && auditPaths 21 tracks21 && closedBook 21 book21) = true) := by decide +kernel

def book23 : List Duo := []
def tracks23 : List Trial := [
  ⟨3,1,3,22,[⟨1,52,119⟩,⟨22,52,119⟩,⟨20,21,65⟩]⟩,
  ⟨5,1,1,24,[⟨1,18,86⟩,⟨19,62,3⟩,⟨21,79,12⟩]⟩,
  ⟨7,1,1,22,[⟨1,16,130⟩,⟨20,2,113⟩,⟨22,16,130⟩]⟩,
  ⟨9,1,1,91,[⟨1,14,175⟩,⟨17,114,25⟩,⟨19,142,12⟩]⟩,
  ⟨11,1,1,45,[⟨1,12,219⟩,⟨21,207,1⟩,⟨19,92,14⟩]⟩,
  ⟨13,1,1,1,[⟨1,10,263⟩,⟨22,183,71⟩,⟨14,51,97⟩]⟩,
  ⟨15,1,1,1,[⟨1,8,307⟩,⟨44,291,7⟩,⟨14,70,129⟩]⟩,
  ⟨17,1,1,137,[⟨1,6,351⟩,⟨18,57,275⟩,⟨16,82,229⟩]⟩,
  ⟨19,1,1,208,[⟨1,4,395⟩,⟨18,67,311⟩,⟨20,33,355⟩]⟩,
  ⟨21,1,1,1,[⟨1,2,439⟩,⟨20,39,395⟩,⟨22,2,439⟩]⟩,
  ⟨23,1,1,1,[⟨1,0,21⟩]⟩,
  ⟨23,2,1,1,[⟨1,1,20⟩]⟩,
  ⟨23,3,1,1,[⟨1,2,19⟩]⟩,
  ⟨23,4,1,1,[⟨1,3,18⟩]⟩,
  ⟨23,5,1,1,[⟨1,4,17⟩]⟩,
  ⟨23,6,1,4,[⟨1,5,16⟩]⟩,
  ⟨23,7,1,3,[⟨1,6,15⟩]⟩,
  ⟨23,8,1,3,[⟨1,6,13⟩]⟩,
  ⟨23,9,1,5,[⟨5,4,17⟩]⟩,
  ⟨23,10,1,2,[⟨7,15,6⟩]⟩,
  ⟨23,11,1,2,[⟨2,20,1⟩]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk23 : ((tracks23.all (scan 23 book23) && auditPaths 23 tracks23 && closedBook 23 book23) = true) := by decide +kernel

def book25 : List Duo := []
def tracks25 : List Trial := [
  ⟨3,1,3,26,[⟨1,58,131⟩,⟨26,58,131⟩,⟨22,27,80⟩]⟩,
  ⟨5,1,1,1,[⟨1,4,19⟩]⟩,
  ⟨5,2,1,2,[⟨2,18,3⟩,⟨1,7,12⟩]⟩,
  ⟨7,1,1,1,[⟨1,18,143⟩,⟨22,4,125⟩,⟨6,92,13⟩]⟩,
  ⟨9,1,1,26,[⟨1,16,191⟩,⟨19,132,24⟩,⟨17,96,31⟩]⟩,
  ⟨11,1,1,1,[⟨1,14,239⟩,⟨21,201,18⟩,⟨23,227,3⟩]⟩,
  ⟨13,1,1,1,[⟨1,12,287⟩,⟨24,260,36⟩,⟨22,140,40⟩]⟩,
  ⟨15,1,1,1,[⟨1,2,67⟩,⟨16,17,35⟩]⟩,
  ⟨15,2,1,23,[⟨1,7,62⟩,⟨7,46,14⟩]⟩,
  ⟨17,1,1,1,[⟨1,8,383⟩,⟨18,83,264⟩,⟨21,23,211⟩]⟩,
  ⟨19,1,1,1,[⟨1,6,431⟩,⟨18,97,300⟩,⟨21,24,337⟩]⟩,
  ⟨21,1,1,1,[⟨1,4,479⟩,⟨22,37,435⟩,⟨19,64,322⟩]⟩,
  ⟨23,1,1,1,[⟨1,2,527⟩,⟨22,43,479⟩,⟨24,2,527⟩]⟩,
  ⟨25,1,1,1,[⟨1,0,23⟩]⟩,
  ⟨25,2,1,1,[⟨1,1,22⟩]⟩,
  ⟨25,3,1,1,[⟨1,2,21⟩]⟩,
  ⟨25,4,1,1,[⟨1,3,20⟩]⟩,
  ⟨25,6,1,4,[⟨1,5,18⟩]⟩,
  ⟨25,7,1,3,[⟨1,6,17⟩]⟩,
  ⟨25,8,1,3,[⟨1,7,16⟩]⟩,
  ⟨25,9,1,3,[⟨1,7,14⟩]⟩,
  ⟨25,11,1,2,[⟨9,7,14⟩]⟩,
  ⟨25,12,1,2,[⟨2,22,1⟩]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk25 : ((tracks25.all (scan 25 book25) && auditPaths 25 tracks25 && closedBook 25 book25) = true) := by decide +kernel

def book27 : List Duo := []
def tracks27 : List Trial := [
  ⟨3,1,3,1,[⟨1,22,48⟩,⟨25,41,16⟩,⟨26,22,48⟩]⟩,
  ⟨5,1,1,26,[⟨1,22,102⟩,⟨26,22,102⟩,⟨28,64,39⟩]⟩,
  ⟨7,1,1,1,[⟨1,20,155⟩,⟨20,16,92⟩,⟨8,75,18⟩]⟩,
  ⟨9,1,1,1,[⟨1,2,23⟩]⟩,
  ⟨9,2,1,1,[⟨1,5,20⟩]⟩,
  ⟨9,4,1,2,[⟨2,22,1⟩,⟨5,1,13⟩]⟩,
  ⟨11,1,1,109,[⟨1,16,259⟩,⟨23,221,16⟩,⟨25,179,51⟩]⟩,
  ⟨13,1,1,1,[⟨1,14,311⟩,⟨25,297,1⟩,⟨22,48,10⟩]⟩,
  ⟨15,1,1,1,[⟨1,4,121⟩,⟨26,92,29⟩]⟩,
  ⟨17,1,1,188,[⟨1,10,415⟩,⟨50,360,40⟩,⟨16,95,161⟩]⟩,
  ⟨19,1,1,134,[⟨1,8,467⟩,⟨20,96,339⟩,⟨23,25,291⟩]⟩,
  ⟨21,1,1,1,[⟨1,2,173⟩,⟨20,37,127⟩]⟩,
  ⟨23,1,1,1,[⟨1,4,571⟩,⟨22,84,473⟩,⟨25,8,518⟩]⟩,
  ⟨25,1,1,1,[⟨1,2,623⟩,⟨26,2,623⟩,⟨22,38,442⟩]⟩,
  ⟨27,1,1,1,[⟨1,0,25⟩]⟩,
  ⟨27,2,1,1,[⟨1,1,24⟩]⟩,
  ⟨27,4,1,1,[⟨1,3,22⟩]⟩,
  ⟨27,5,1,1,[⟨1,4,21⟩]⟩,
  ⟨27,7,1,4,[⟨1,6,19⟩]⟩,
  ⟨27,8,3,1,[⟨1,20,52⟩,⟨10,43,23⟩]⟩,
  ⟨27,10,3,8,[⟨8,52,20⟩,⟨1,23,43⟩]⟩,
  ⟨27,11,1,5,[⟨5,4,21⟩]⟩,
  ⟨27,13,1,2,[⟨2,24,1⟩]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk27 : ((tracks27.all (scan 27 book27) && auditPaths 27 tracks27 && closedBook 27 book27) = true) := by decide +kernel

def book29 : List Duo := []
def tracks29 : List Trial := [
  ⟨3,1,3,28,[⟨1,70,156⟩,⟨28,70,156⟩,⟨26,39,108⟩]⟩,
  ⟨5,1,1,1,[⟨1,24,110⟩,⟨24,4,79⟩,⟨21,36,5⟩]⟩,
  ⟨7,1,1,1,[⟨1,22,167⟩,⟨22,15,106⟩,⟨6,119,11⟩]⟩,
  ⟨9,1,1,28,[⟨1,20,223⟩,⟨26,2,202⟩,⟨28,20,223⟩]⟩,
  ⟨11,1,1,144,[⟨1,18,279⟩,⟨21,181,48⟩,⟨23,213,33⟩]⟩,
  ⟨13,1,1,144,[⟨1,16,335⟩,⟨25,292,22⟩,⟨27,321,3⟩]⟩,
  ⟨15,1,1,59,[⟨1,14,391⟩,⟨28,361,42⟩,⟨26,242,56⟩]⟩,
  ⟨17,1,1,86,[⟨1,12,447⟩,⟨28,279,138⟩,⟨18,113,218⟩]⟩,
  ⟨19,1,1,1,[⟨1,10,503⟩,⟨56,483,9⟩,⟨18,135,255⟩]⟩,
  ⟨21,1,1,1,[⟨1,8,559⟩,⟨22,110,420⟩,⟨20,141,365⟩]⟩,
  ⟨23,1,1,231,[⟨1,6,615⟩,⟨22,123,465⟩,⟨24,83,517⟩]⟩,
  ⟨25,1,1,1,[⟨1,4,671⟩,⟨24,93,566⟩,⟨26,46,619⟩]⟩,
  ⟨27,1,1,1,[⟨1,2,727⟩,⟨26,51,671⟩,⟨28,2,727⟩]⟩,
  ⟨29,1,1,1,[⟨1,0,27⟩]⟩,
  ⟨29,2,1,1,[⟨1,1,26⟩]⟩,
  ⟨29,3,1,1,[⟨1,2,25⟩]⟩,
  ⟨29,4,1,1,[⟨1,3,24⟩]⟩,
  ⟨29,5,1,1,[⟨1,4,23⟩]⟩,
  ⟨29,6,1,5,[⟨1,5,22⟩]⟩,
  ⟨29,7,1,4,[⟨1,6,21⟩]⟩,
  ⟨29,8,1,4,[⟨1,7,20⟩]⟩,
  ⟨29,9,1,3,[⟨1,8,19⟩]⟩,
  ⟨29,10,1,3,[⟨1,8,17⟩]⟩,
  ⟨29,11,1,3,[⟨1,9,16⟩]⟩,
  ⟨29,12,1,5,[⟨2,22,3⟩,⟨1,9,13⟩]⟩,
  ⟨29,13,1,2,[⟨9,8,19⟩]⟩,
  ⟨29,14,1,2,[⟨2,26,1⟩]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk29 : ((tracks29.all (scan 29 book29) && auditPaths 29 tracks29 && closedBook 29 book29) = true) := by decide +kernel

/-! ## Recovering a missing endpoint from at most two images -/

section
-- Three different images of one root over μ_m would contradict a quadratic.
lemma two_only {A B C r s t : ℂ} (h : A ≠ 0)
    (f : A*r^2+B*r+C=0) (g : A*s^2+B*s+C=0) (j : A*t^2+B*t+C=0)
    (u : r ≠ s) (v : r ≠ t) (w : s ≠ t) : False := by
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero h (sub_ne_zero.mpr u))
    (sub_ne_zero.mpr v)) (sub_ne_zero.mpr w)
  linear_combination (s-t)*f+(t-r)*g+(r-s)*j

def few (m : ℕ) (a : ℂ) :=
  ∀ σ τ ρ : Sym, fixes m σ → fixes m τ → fixes m ρ →
    σ a ≠ τ a → σ a ≠ ρ a → τ a ≠ ρ a → False

lemma three_indices {p q : ℕ} (hp : p.Prime) (h : 3 ≤ p) (e : 3 ∣ q) :
    ∃ i j k : ℕ, i<j ∧ j<k ∧ k<p ∧
      (1+q*i).Coprime p ∧ (1+q*j).Coprime p ∧ (1+q*k).Coprime p := by
  by_cases g : p = 3
  · subst p
    exact ⟨0,1,2,by decide,by decide,by decide,allowedAll e _,allowedAll e _,allowedAll e _⟩
  obtain ⟨b,hb,f⟩ := omitOne hp q
  by_cases a : b=0
  · exact ⟨1,2,3,by omega,by omega,by omega,f _ (by omega) (by omega),
      f _ (by omega) (by omega),f _ (by omega) (by omega)⟩
  by_cases c : b=1
  · exact ⟨0,2,3,by omega,by omega,by omega,f _ (by omega) (by omega),
      f _ (by omega) (by omega),f _ (by omega) (by omega)⟩
  by_cases r : b=2
  · exact ⟨0,1,3,by omega,by omega,by omega,f _ (by omega) (by omega),
      f _ (by omega) (by omega),f _ (by omega) (by omega)⟩
  exact ⟨0,1,2,by omega,by omega,by omega,f _ (by omega) (by omega),
    f _ (by omega) (by omega),f _ (by omega) (by omega)⟩

lemma few.fixed (hm : 0 < m) (h3 : 3 ∣ m) (hn : Odd n) (hu : u^n=1)
    (h : few m u) : u^m=1 := by
  by_contra h₀
  have E : Odd (orderOf (u^m)) := rootOdd hn (by rw [pow_right_comm,hu,one_pow])
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp h₀)
  have hp₂ := hp.two_le
  obtain ⟨l,hl⟩ := subOdd E d
  let q := m*(orderOf (u^m)/p)
  have qp := Nat.mul_pos hm (Nat.div_pos (Nat.le_of_dvd E.pos d) hp.pos)
  have G : IsPrimitiveRoot (u^q) p := by
    rw [IsPrimitiveRoot.iff_orderOf,show q=m*(orderOf (u^m)/p) from rfl,pow_mul]
    exact orderOf_pow_orderOf_div E.pos.ne' d
  obtain ⟨i,j,k,a,b,c,g₁,g₂,g₃⟩ := three_indices hp (by omega)
    (show 3 ∣ q from dvd_mul_of_dvd_left h3 _)
  have lift (i : ℕ) (f : (1+q*i).Coprime p) :
      ∃ σ : Sym, fixes m σ ∧ σ u = u*(u^q)^i := by
    obtain ⟨σ,F,H⟩ := actShift qp hp.pos f
    exact ⟨σ,by_divisor F (dvd_mul_right _ _), H _ (by rw [pow_mul,G.pow_eq_one])⟩
  obtain ⟨σ,S,s⟩ := lift i g₁
  obtain ⟨τ,T,t⟩ := lift j g₂
  obtain ⟨ρ,R,r⟩ := lift k g₃
  have sep {i j : ℕ} (a : i<j) (b : j<p) : u*(u^q)^i ≠ u*(u^q)^j :=
    fun he => a.ne (G.pow_inj (a.trans b) b (mul_left_cancel₀ (nz (rootAbs hn hu)) he))
  apply h σ τ ρ S T R <;> simp only [s,t,r] <;> exact sep (by omega) (by omega)
end

section
lemma root_mul (ha : a^n=1) (hb : b^n=1) : (a*b)^n=1 := by rw [mul_pow,ha,hb,one_mul]

lemma conj_separate (e : z≠a) : conj z-conj a ≠ 0 :=
  sub_ne_zero.mpr ((starRingEnd ℂ).injective.ne e)

lemma slope (hb : ‖b‖=1) (hc : ‖c‖=1) (bc : b ≠ c)
    (A : onD a b z) (B : onD a c z) :
    z-a=b*c*(conj z-conj a) := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr bc)
  linear_combination b*c*(onPoly.mp A - onPoly.mp B) +
    (z-a)*(c*inv_conj hb-b*inv_conj hc)

lemma normal_slope (ha : z≠a) (A : onD a b z) (e : z-a=b*c*(conj z-conj a)) :
    z-b= -(b*c)*(conj z-conj b) := by
  apply mul_right_cancel₀ (conj_separate ha)
  linear_combination onPoly.mp A - (conj z-conj b)*e

lemma right_foot (hb : ‖b‖=1) (hc : ‖c‖=1) (bc : b ≠ c) (h : z≠1)
    (A : onD 1 b z) (B : onD 1 c z) : 2*z=1+b+(1-b)*c := by
  have e := slope hb hc bc A B
  have f := normal_slope h A e
  rw [map_one] at e
  linear_combination e+f+c*inv_conj hb

lemma excludes_arm (hn : Odd n) (ha : a^n=1) (hb : b^n=1) (hc : c^n=1) (hu : u^n=1)
    (bc : b≠c) (h : z≠a) (A : onD a b z) (B : onD a c z)
    (C : onD b u z) (hu' : a≠u) (hz : z≠b) : False := by
  have e := slope (rootAbs hn hb) (rootAbs hn hc) bc A B
  have f := normal_slope h A e
  have g := slope (rootAbs hn ha) (rootAbs hn hu) hu' A.rev C
  have H := mul_right_cancel₀ (conj_separate hz) (g.symm.trans f)
  exact noOpposite hn (root_mul ha hu) (root_mul hb hc) (by rw [H,neg_add_cancel])

lemma excludes_hub (hb : ‖b‖=1) (hc : ‖c‖=1) (hu : ‖u‖=1)
    (bc : b≠c) (bu : b≠u) (cu : c≠u) (h : z≠a)
    (A : onD a b z) (B : onD a c z) (C : onD a u z) : False := by
  have e := (slope hb hc bc A B).symm.trans (slope hb hu bu A C)
  exact cu (mul_left_cancel₀ (nz hb) (mul_right_cancel₀ (conj_separate h) e))

-- Eliminating the conjugate coordinate between two distinct circles.
lemma intersection_eq {s t : ℂ} (A : axis s (conj s) z w) (B : axis t (conj t) z w) :
    (2*(conj s-conj t))*z^2 + (2*(t*conj t-s*conj s)+s*conj t-t*conj s)*z +
      (t*(s*conj s-2)-s*(t*conj t-2))=0 := by
  unfold axis at *
  linear_combination (t-2*z)*A + (2*z-s)*B

lemma fixed_circle {s t : ℂ} (e : s ≠ t)
    (h : ∀ σ : Sym, fixes m σ → axis s (conj s) (σ z) (conj (σ z)) ∧
      axis t (conj t) (σ z) (conj (σ z))) : few m z := by
  have H (σ : Sym) (f : fixes m σ) := intersection_eq (h σ f).1 (h σ f).2
  exact fun σ τ ρ S T R =>
    two_only (mul_ne_zero two_ne_zero (conj_separate e)) (H σ S) (H τ T) (H ρ R)
end

section
lemma noncentral (hn : Odd n) (ha : a^n=1) (hb : b^n=1) (h : onD a b z) :
    z ≠ 0 := by
  rintro rfl
  have e := onPoly.mp h
  rw [map_zero] at e
  apply noOpposite hn (root_mul ha ha) (root_mul hb hb)
  linear_combination a*b*e - a^2*inv_conj (rootAbs hn hb) - b^2*inv_conj (rootAbs hn ha)

lemma get_arm (hm : 0 < m) (h3 : 3 ∣ m) (hn : Odd n)
    (hb : b^n=1) (hc : c^n=1) (hu : u^n=1) (hv : v^n=1)
    (gb : b^m=1) (gu : u^m=1) (gv : v^m=1) (h : travels z)
    (A : onD 1 b z) (B : onD 1 c z) (C : onD u v z)
    (hz : z≠1) (nb : 1≠b) (bc : b≠c) (ne : 1+b≠u+v) : c^m=1 := by
  have F : few m z := by
    apply fixed_circle ne
    intro σ f
    have a := onMap hn σ (one_pow _) hb A
    have c := onMap hn σ hu hv C
    rw [map_add,map_one,f _ gb,h σ] at a
    rw [map_add,f _ gu,f _ gv,h σ] at c
    exact ⟨a,c⟩
  have t := right_foot (rootAbs hn hb) (rootAbs hn hc) bc hz A B
  have J (σ : Sym) (f : fixes m σ) : 2*σ z=1+b+(1-b)*σ c := by
    simpa only [map_mul,map_ofNat,map_one,map_add,map_sub,f _ gb] using congrArg σ t
  apply few.fixed hm h3 hn hc
  intro σ τ ρ S T R i j k
  have P {σ τ : Sym} (s : fixes m σ) (t : fixes m τ) (u : σ c≠τ c) : σ z ≠ τ z := by
    intro e
    apply u
    have eq := J σ s
    rw [e,J τ t] at eq
    exact mul_left_cancel₀ (sub_ne_zero.mpr nb) (add_left_cancel eq.symm)
  exact F σ τ ρ S T R (P S T i) (P S R j) (P T R k)

lemma get_free (hm : 0 < m) (h3 : 3 ∣ m) (hn : Odd n)
    (hb : b^n=1) (hc : c^n=1) (hu : u^n=1) (hv : v^n=1)
    (gb : b^m=1) (gc : c^m=1) (gr : (v/u)^m=1) (h : travels z)
    (A : onD 1 b z) (B : onD 1 c z) (C : onD u v z)
    (hz : z≠1) (bc : b≠c) : u^m=1 ∧ v^m=1 := by
  have t := right_foot (rootAbs hn hb) (rootAbs hn hc) bc hz A B
  have Z (σ : Sym) (f : fixes m σ) : σ z=z := by
    apply mul_left_cancel₀ (by norm_num : (2:ℂ)≠0)
    rw [t]
    simpa only [map_mul,map_ofNat,map_one,map_add,map_sub,f _ gb,f _ gc] using congrArg σ t
  let r := 1+v/u
  have E : u*r=u+v := by unfold r; rw [mul_add,mul_one,mul_div_cancel₀ _ (nz (rootAbs hn hu))]
  have nr : r≠0 := fun e => noOpposite hn hu hv (by rw [←E,e,mul_zero])
  have R (σ : Sym) (f : fixes m σ) : σ (u+v)=σ u*r := by
    rw [←E,map_mul];unfold r;rw [map_add,map_one,f _ gr]
  let L := r*conj r
  have J (σ : Sym) (f : fixes m σ) :
      conj z*(σ (u+v))^2 + (2-L-2*z*conj z)*σ (u+v) + z*L=0 := by
    have e := onMap hn σ hu hv C
    rw [h σ,Z σ f] at e
    have g : σ (u+v)*conj (σ (u+v))=L := by
      rw [R σ f,map_mul,mul_mul_mul_comm,inv_conj (rootAbs hn (rootMap σ hu)),one_mul]
    unfold axis at e
    linear_combination -σ (u+v)*e+(σ (u+v)-z)*g
  have nz' : conj z≠0 := by simpa using (noncentral hn hu hv C)
  have F : few m u := by
    intro σ τ ρ S T W i j k
    apply two_only nz' (J σ S) (J τ T) (J ρ W)
    · rw [R σ S,R τ T];exact mt (mul_right_cancel₀ nr) i
    · rw [R σ S,R ρ W];exact mt (mul_right_cancel₀ nr) j
    · rw [R τ T,R ρ W];exact mt (mul_right_cancel₀ nr) k
  have H := F.fixed hm h3 hn hu
  exact ⟨H,by rwa [div_pow,H,div_one] at gr⟩
end

/-! ## The integral incidence determinant and its reductions -/

section
-- The residual of the first incidence equation after solving the two
-- affine differences. It still vanishes if the determinant degenerates.
def residual {R : Type*} [CommRing R] (s t x y u v : R) :=
  let i := s*t-x*y
  let j := s*t-u*v
  let D := (t-y)*(s-u)-(t-v)*(s-x)
  let P := i*(s-u)-j*(s-x)
  let Q := (t-y)*j-(t-v)*i
  2*P*Q - (t*P+s*Q-(s*t-2)*D)*D

lemma residual_zero {s t : ℂ} (A : axis s t z w) (B : axis x y z w) (C : axis u v z w) :
    residual s t x y u v = 0 := by
  let D := (t-y)*(s-u)-(t-v)*(s-x)
  have P : (s*t-x*y)*(s-u)-(s*t-u*v)*(s-x)=z*D := by
    unfold D;unfold axis at *
    linear_combination (s-u)*(A-B)-(s-x)*(A-C)
  have Q : (t-y)*(s*t-u*v)-(t-v)*(s*t-x*y)=w*D := by
    unfold D;unfold axis at *
    linear_combination (t-y)*(A-C)-(t-v)*(A-B)
  unfold residual
  dsimp only
  rw [P,Q]
  change 2*(z*D)*(w*D)-(t*(z*D)+s*(w*D)-(s*t-2)*D)*D=0
  unfold axis at A
  linear_combination D^2*A

variable {G p g : ℕ} {r s t : Duo}
def forward {R : Type*} [CommRing R] (f : ℕ → R) (r : Duo) := f r.1+f r.2
def backward {R : Type*} [CommRing R] (G : ℕ) (f : ℕ → R) (r : Duo) :=
  f (G-r.1%G)+f (G-r.2%G)
def checkAt {R : Type*} [CommRing R] (G : ℕ) (f : ℕ → R) (r s t : Duo) :=
  residual (forward f r) (backward G f r) (forward f s) (backward G f s)
    (forward f t) (backward G f t)

def mark (G : ℕ) (r : Duo) := gen G^r.1+gen G^r.2

lemma anti (h : 0<G) (i : ℕ) : gen G^(G-i%G)=conj (gen G^i) := by
  have a := absGen G
  rw [conj_inv (by rw [norm_pow,a,one_pow])]
  apply eq_inv_of_mul_eq_one_left
  rw [←eqGen h i,←pow_add,Nat.sub_add_cancel (Nat.mod_lt _ h).le,(generator h).pow_eq_one]

lemma at_mark (h : 0<G)
    (A : axis (mark G r) (conj (mark G r)) z (conj z))
    (B : axis (mark G s) (conj (mark G s)) z (conj z))
    (C : axis (mark G t) (conj (mark G t)) z (conj z)) :
    checkAt G (fun i => gen G^i) r s t=0 := by
  simpa only [checkAt,forward,backward,anti h,mark,map_add] using residual_zero A B C

open Polynomial in
lemma vanish {K : Type*} [Field K] [NeZero (G : K)] {b : K}
    (h : 0 < G) (e : IsPrimitiveRoot b G) (q : ℤ[X])
    (H : aeval (gen G) q = 0) : aeval b q = 0 := by
  have D : cyclotomic G ℤ ∣ q := by
    rw [cyclotomic_eq_minpoly (generator h) h]
    exact minpoly.isIntegrallyClosed_dvd ((generator h).isIntegral h) H
  obtain ⟨a,rfl⟩ := D
  rw [map_mul,aeval_def,eval₂_eq_eval_map,map_cyclotomic]
  exact mul_eq_zero_of_left (isRoot_cyclotomic_iff.mpr e) _

def rejects (G p g : ℕ) (r s t : Duo) : Bool :=
  checkAt G (fun i => ((g^i%p : ℕ) : ℤ)) r s t % p != 0
def suitable (G p g : ℕ) : Bool :=
  0 < G && G < p && decide (Nat.Prime p) && g^G%p == 1%p &&
    allLT G (fun i => i==0 || g^i%p != 1%p)

lemma finite_gen (h : suitable G p g) : IsPrimitiveRoot (g:ZMod p) G := by
  have e (k : ℕ) : (g:ZMod p)^k=1 ↔ g^k%p=1%p := by
    rw [←Nat.cast_pow,← Nat.cast_one,ZMod.natCast_eq_natCast_iff']
  simp only [suitable,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  have c := orderOf_dvd_of_pow_eq_one ((e _).mpr h.1.2)
  have q := h.1.1.1.1
  rw [IsPrimitiveRoot.iff_orderOf]
  apply le_antisymm (Nat.le_of_dvd q c)
  by_contra! H
  have U := each h.2 H
  have W := (e _).mp (pow_orderOf_eq_one (g:ZMod p))
  have J := (Nat.pos_of_dvd_of_pos c q).ne'
  simp [W,J] at U

open Polynomial in
lemma reject_sound (h : suitable G p g) (e : rejects G p g r s t)
    (A : axis (mark G r) (conj (mark G r)) z (conj z))
    (B : axis (mark G s) (conj (mark G s)) z (conj z))
    (C : axis (mark G t) (conj (mark G t)) z (conj z)) : False := by
  have h' := h
  simp only [suitable,Bool.and_eq_true,decide_eq_true_eq] at h'
  have pos := h'.1.1.1.1
  let : Fact p.Prime := ⟨h'.1.1.2⟩
  let : NeZero (G : ZMod p) := ⟨fun H => Nat.not_dvd_of_pos_of_lt pos h'.1.1.1.2
    ((ZMod.natCast_eq_zero_iff _ _).mp H)⟩
  let F := checkAt G (fun i => (Polynomial.X:ℤ[X])^i) r s t
  have a : aeval (gen G) F = 0 := by
    simpa only [F,checkAt,forward,backward,residual,map_mul,map_add,map_sub,map_pow,
      map_ofNat,aeval_X] using at_mark pos A B C
  have b := vanish pos (finite_gen h) F a
  have f (i : ℕ) : ((g^i%p:ℕ):ZMod p)=(g:ZMod p)^i := by
    rw [←Nat.cast_pow,ZMod.natCast_eq_natCast_iff',Nat.mod_mod]
  have R : (↑(checkAt G (fun i => ((g^i%p : ℕ) : ℤ)) r s t):ZMod p)=0 := by
    simpa only [F,checkAt,forward,backward,residual,map_mul,map_add,map_sub,map_pow,
      map_ofNat,aeval_X,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,f] using b
  have D := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp R
  unfold rejects at e
  rw [Int.emod_eq_zero_of_dvd D] at e
  contradiction
end

/-! ## Checking the remaining positions -/

section
variable {G p g i j k : ℕ} {book : List Duo}

def spoke (G m : ℕ) : Duo := (0,G/m)
def along (G m p g : ℕ) (r : Duo) :=
  allLT G (fun j => j==0 || j==G/m || rejects G p g (spoke G m) r (0,j))

def clearance (m p g : ℕ) (book : List Duo) :=
  let G := roster m
  suitable G p g && book.all (fun r =>
    along G m p g r && book.all (fun s => r == s || rejects G p g (spoke G m) r s))

def minor (m p g : ℕ) :=
  suitable 15 p g && allLT 15 (fun i => i==0 || i==15/m ||
    allLT 15 (fun j => j==0 || j==15/m || i==j || along 15 m p g (i,j)))

def incident (G : ℕ) (z : ℂ) (r : Duo) :=
  axis (mark G r) (conj (mark G r)) z (conj z)

lemma as_incident (hn : Odd n) (ha : a^n=1) (hb : b^n=1)
    (H : onD a b z) {r : Duo} (E : a+b=mark G r) : incident G z r := by
  unfold incident
  rw [← E]
  exact (onAxis (rootAbs hn ha) (rootAbs hn hb)).mp H

lemma lay (hm : 0 < m) (hG : 0<G) (d : m ∣ G) :
    1+gen m=mark G (spoke G m) := by simp only [spoke,mark,pow_zero,expand_gen d hm hG]

lemma along_ok {r : Duo} (hG : 0 < G) (hm : 0 < m) (d : m ∣ G)
    (hs : suitable G p g) (H : along G m p g r)
    (F : incident G z (spoke G m)) (R : incident G z r)
    (hc : c^G=1) (h : off m c) (A : onD 1 c z) : False := by
  obtain ⟨i,hi,e⟩ := to_index hc hG
  have g := each H hi
  have a : i≠0 := by intro y;apply h.1;rw [←e,y,pow_zero]
  have b : i≠G/m := by intro y;apply h.2;rw [←e,y,expand_gen d hm hG]
  simp only [Bool.or_eq_true,beq_iff_eq,a,b,false_or] at g
  apply reject_sound hs g F R
  have L : mark G (0,i)=1+c := by simp only [mark,pow_zero,e]
  rw [L]
  exact (onAxis (by norm_num : ‖(1:ℂ)‖=1) (Complex.norm_eq_one_of_pow_eq_one hc hG.ne')).mp A

lemma index_off (hm : 0 < m) (hG : 0 < G) (d : m ∣ G) (h : off m (gen G^i)) :
    i≠0 ∧ i≠G/m :=
  ⟨fun e => h.1 (by rw [e,pow_zero]),fun e => h.2 (by rw [e,expand_gen d hm hG])⟩

lemma minor_ok (hm : 0 < m) (d : m ∣ 15) (w : minor m p g)
    (C : onD 1 (gen m) z) (B : onD u v z) (A : onD 1 c z)
    (hu : u^15=1) (hv : v^15=1) (hc : c^15=1) (uv : u≠v)
    (U : off m u) (V : off m v) (E : off m c) : False := by
  obtain ⟨i,hi,rfl⟩ := to_index hu (by decide)
  obtain ⟨j,hj,rfl⟩ := to_index hv (by decide)
  have I := index_off hm (by decide) d U
  have J := index_off hm (by decide) d V
  have ij : i≠j := fun e => uv (by rw [e])
  simp only [minor,Bool.and_eq_true] at w
  obtain ⟨s,w⟩ := w
  have k := each w hi
  simp only [Bool.or_eq_true,beq_iff_eq,I.1,I.2,false_or] at k
  have K := each k hj
  simp only [Bool.or_eq_true,beq_iff_eq,J.1,J.2,ij,false_or] at K
  apply along_ok (by decide) hm d s K _ _ hc E A
  · exact as_incident (by decide : Odd 15) (one_pow _) (rootRaise (generator hm).pow_eq_one d)
      C (lay hm (by decide) d)
  · exact as_incident (by decide : Odd 15) hu hv B rfl

lemma known.marked (H : known m book a b) :
    ∃ r ∈ book, a+b=mark (roster m) r ∧ a^roster m=1 ∧ b^roster m=1 := by
  obtain ⟨r,t,e⟩ := H
  have hh : 0 < roster m ∨ roster m=0 := (Nat.eq_zero_or_pos _).symm
  have F (i : ℕ) : (gen (roster m)^i)^roster m=1 := by
    rcases hh with h|h
    · rw [pow_right_comm,(generator h).pow_eq_one,one_pow]
    · rw [h,pow_zero]
  refine ⟨r,t,?_⟩
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨rfl,F _,F _⟩
  · exact ⟨add_comm _ _,F _,F _⟩

lemma clear_pair (hm : 0 < m) (w : clearance m p g book)
    (hn : Odd n) (h : gen m^n=1) (ha : a^n=1) (hb : b^n=1) (hu : u^n=1) (hv : v^n=1)
    (C : onD 1 (gen m) z) (A : onD a b z) (B : onD u v z)
    (H : known m book a b) (K : known m book u v) (ne : a+b≠u+v) : False := by
  obtain ⟨r,hr,e,_⟩ := H.marked
  obtain ⟨s,hs,f,_⟩ := K.marked
  have nr : r≠s := fun h => ne (by rw [e,f,h])
  simp only [clearance,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at w
  have l := ((w.2 r hr).2 s hs).resolve_left nr
  obtain ⟨hG,d⟩ := size_ok hm
  exact reject_sound w.1 l (as_incident hn (one_pow _) h C (lay hm hG d))
    (as_incident hn ha hb A e) (as_incident hn hu hv B f)

lemma clear_arm (hm : 0 < m) (w : clearance m p g book)
    (hn : Odd n) (h : gen m^n=1) (hu : u^n=1) (hv : v^n=1)
    (C : onD 1 (gen m) z) (B : onD u v z) (A : onD 1 c z)
    (K : known m book u v) (hc : c^roster m=1) (E : off m c) : False := by
  obtain ⟨s,hs,f,_⟩ := K.marked
  simp only [clearance,Bool.and_eq_true,List.all_eq_true] at w
  obtain ⟨hG,d⟩ := size_ok hm
  exact along_ok hG hm d w.1 (w.2 s hs).1 (as_incident hn (one_pow _) h C (lay hm hG d))
    (as_incident hn hu hv B f) hc E A
end

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma pin3 : minor 3 421 383 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma pin5 : minor 5 271 90 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma pin7 : clearance 7 1051 81 book7 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma pin9 : clearance 9 271 44 book9 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma pin11 : clearance 11 199 132 book11 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma pin13 : clearance 13 313 256 book13 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma pin15 : clearance 15 31 9 book15 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma pin17 : clearance 17 409 309 book17 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma pin19 : clearance 19 229 151 book19 = true := by decide +kernel

section
def stocked (m : ℕ) : Prop :=
  ∃ book, reach m book ∧ (book ≠ [] → ∃ p g, clearance m p g book)

lemma unload {book : List Duo} {ts : List Trial} (hm : 1 < m)
    (e : (ts.all (scan m book) && auditPaths m ts && closedBook m book) = true) :
    reach m book := by
  simp only [Bool.and_eq_true] at e
  exact reach_ok hm e.1.1 e.1.2 e.2

lemma stock (h : Odd m) (l : 7 ≤ m) (u : m < 31) : stocked m := by
  have h' : m=7 ∨ m=9 ∨ m=11 ∨ m=13 ∨ m=15 ∨ m=17 ∨ m=19 ∨ m=21 ∨ m=23 ∨ m=25 ∨ m=27 ∨ m=29 := by
    obtain ⟨i,hi⟩ := h
    omega
  rcases h' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨book7,unload (by decide) chk7,fun _ => ⟨_,_,pin7⟩⟩
  · exact ⟨book9,unload (by decide) chk9,fun _ => ⟨_,_,pin9⟩⟩
  · exact ⟨book11,unload (by decide) chk11,fun _ => ⟨_,_,pin11⟩⟩
  · exact ⟨book13,unload (by decide) chk13,fun _ => ⟨_,_,pin13⟩⟩
  · exact ⟨book15,unload (by decide) chk15,fun _ => ⟨_,_,pin15⟩⟩
  · exact ⟨book17,unload (by decide) chk17,fun _ => ⟨_,_,pin17⟩⟩
  · exact ⟨book19,unload (by decide) chk19,fun _ => ⟨_,_,pin19⟩⟩
  · exact ⟨book21,unload (by decide) chk21,fun h => (h rfl).elim⟩
  · exact ⟨book23,unload (by decide) chk23,fun h => (h rfl).elim⟩
  · exact ⟨book25,unload (by decide) chk25,fun h => (h rfl).elim⟩
  · exact ⟨book27,unload (by decide) chk27,fun h => (h rfl).elim⟩
  · exact ⟨book29,unload (by decide) chk29,fun h => (h rfl).elim⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1500000 in
lemma same_test : scan 5 [] ⟨5,1,3,1,[⟨1,0,8⟩,⟨4,0,8⟩]⟩ = true := by decide +kernel

lemma tiny_five (hn : Odd n) (ha : a^n=1) (p : off 5 a) (q : off 5 b)
    (o : orbit 1 (gen 5) a b) (f : b=a*gen 5) : False := by
  have F : b=a*gen 5^1 := by rw [pow_one];exact f
  have K : known 5 [] a b := readTrial (book:=[]) (by decide) hn ha p q o
    ⟨5,1,3,1,[⟨1,0,8⟩,⟨4,0,8⟩]⟩ same_test F
  obtain ⟨i,hi,_⟩ := K
  contradiction

lemma small_pin (h : m=3 ∨ m=5) : ∃ p g, minor m p g := by
  rcases h with rfl|rfl
  · exact ⟨_,_,pin3⟩
  · exact ⟨_,_,pin5⟩
end

/-! ## Integral certificates for the two mixed orders -/

-- Each certificate expresses a target polynomial as an integral
-- linear combination of trace equations plus 91 times the witness.
-- The equations of degrees four and eight come from the square
-- and the fourth power of the original roots of unity. The coefficients
-- are in Horner form. No unverified search result is used here.
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma congr335 {K : Type*} [CommRing K] (x y b : K)
    (hb : b^2+b-1=0)
    (h0 : ((y-x)*y-x^2-2)*b+(-y-x)*y-x^2+2=0)
    (h1 : ((-b-2)*y^2+(x^2+2)*b+8)*y^2+((x^2-6)*x^2+6)*b-4=0)
    (h2 : ((((-b-1)*x^2+8*b+8)*x^2+((-b-1)*y^2+4*b+4)*y^2-22*b-22)*x^2+((4*b+4)*y^2-16*b-16)*y^2+24*b+24)*
        x^2+((((b-1)*y^2-8*b+8)*y^2+18*b-22)*y^2-8*b+24)*y^2-6*b-10=0)
    : (91:K) ∣ x^2-1 := by
  refine ⟨(((((((((-y-2*b*x)*y+b*x^2-b+4)*y+(x^2+6*b+1)*x)*y+(b*x^2-4*b)*x^2+9*b-5)*y+((-x^2-b)*x^2-4*b-1)*
        x)*y+(((-b-1)*x^2+2)*x^2+2*b-6)*x^2-17*b+12)*y+(((-x^2+2*b+3)*x^2+b-11)*x^2+3*b+3)*x)*y+(((2*b+1)*
        x^2-3*b-5)*x^2+6*b+7)*x^2+9*b-15)*y+(((4*x^2-7*b-10)*x^2+3*b+13)*x^2-3*b-3)*x)*y+((-5*b*x^2+7*b+4)*
        x^2-13*b)*x^2+4*b+1,?_⟩
  linear_combination
    (((((((((19*b-7)*y+(-32*b+31)*x)*y+(22*b+11)*x^2-34*b-9)*y+((-26*b+34)*x^2-26*b-44)*x)*y+((-11*b-39)*x^2-
        18*b-4)*x^2-28*b+24)*y+(((-23*b-25)*x^2+26*b+10)*x^2-23*b+24)*x)*y+(((-20*b-13)*x^2+23*b+44)*x^2+41*
        b-37)*x^2-18*b+1)*y+((((28*b+18)*x^2+23*b-33)*x^2+32*b-42)*x^2-38*b-38)*x)*y+(((21*b-35)*x^2+21*b-
        21)*x^2+36*b-29)*x^2+4*b-9) * h0 +
    ((((((-34*y+x*b-43*x)*y-25*b+4)*y-38*x*b+27*x)*y+23*b+26)*y+20*x)*y+35*b+13) * h1 +
    (((-8*b-5)*y-28*x*b-18*x)*y-21*b+35) * h2 +
    ((((((((((-11*y+80*x)*y-35*x^2+4)*y+(15*x^2-336)*x)*y+(-x^2+59)*x^2+9)*y+((-43*x^2+34)*x^2+517)*x)*y+
        ((-14*x^2-1)*x^2-345)*x^2+415)*y+(((-71*x^2+130)*x^2-638)*x^2-22)*x)*y+(((0*x^2+49)*x^2-17)*x^2-51)*
        x^2-464)*y+((((0*x^2+324)*x^2-517)*x^2+734)*x^2-240)*x)*y+(((0*x^2+231)*x^2-419)*x^2+790)*x^2-328) * hb

-- Use the trace coordinates x+y and b*x-(b+1)*y, invariant under
-- interchanging the pentagon coefficients and the two traces.
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma symm355 {K : Type*} [CommRing K] (x y u : K)
    (h0 : ((-u+3)*x+(u+2)*y)*x+(u+2)*y^2+5*u^2-20=0)
    (h1 : (-2*x-5*u+7*y+20)*x+(-5*u+10*y+20)*u-3*y^2+30=0)
    (h2 : (((-6*x-14*y)*x-13*y^2-11*u^2+84)*x+(-6*y^2-14*u^2+96)*y)*x+(-y^2-4*u^2+36)*y^2+(-5*u^2+80)*u^2-290=0)
    (h3 : (((-125*u^2+1000)*u^2+(((-20*y+60*x)*y-30*x^2+400)*y+(40*x^2-600)*x)*y+(5*x^2+100)*x^2-3000)*u^2+
        (((80*y-240*x)*y+120*x^2-1600)*y+(-160*x^2+2400)*x)*y+(-20*x^2-400)*x^2+4000)*u^2+(((((((-y+4*x)*y-6*
        x^2+40)*y+(24*x^2-120)*x)*y+(15*x^2+140)*x^2-500)*y+((32*x^2-320)*x^2+1200)*x)*y+((22*x^2-140)*x^2-
        400)*x^2+2000)*y+(((12*x^2-160)*x^2+1200)*x^2-4000)*x)*y+((2*x^2-20)*x^2+100)*x^4-1250=0)
    : (91:K) ∣ u^2+u-1 := by
  refine ⟨(((((((((((15*u+50*y-35*x+10)*u+(-14*y+x+50)*y+(4*x-25)*x-165)*u+((7*y-7)*y+(x+3)*x-420)*y+((-3*x-
        3)*x+310)*x-80)*u+(((2*y-4*x-22)*y+(5*x+55)*x+11)*y+((-x-1)*x-19)*x-465)*y+(((2*x+3)*x-11)*x+140)*x+
        750)*u+((((4*y-22*x-6)*y+(28*x+7)*x-177)*y+((-22*x-6)*x+332)*x+91)*y+(((6*x+2)*x-224)*x-19)*x+1325)*
        y+(((x^2+46)*x-56)*x-890)*x+90)*u+(((((4*y-2*x+15)*y+(-x-43)*x-21)*y+((8*x+25)*x-7)*x-50)*y+(((-x-
        25)*x-11)*x-154)*x+410)*y+((((2*x-4)*x+15)*x-139)*x-70)*x+1695)*y+((((x-9)*x-36)*x+70)*x-645)*x-
        1670)*u+((((((-6*y+5*x-10)*y+(-3*x+17)*x-25)*y+((-4*x-7)*x+118)*x+41)*y+(((2*x-5)*x-113)*x-109)*x+
        652)*y+(((-5*x-2)*x+110)*x^2-1441)*x-333)*y+(((((2*x-18)*x-65)*x+16)*x+835)*x-23)*x-1845)*y+((((((-2*
        x+2)*x-19)*x-26)*x-97)*x-2)*x+840)*x+505)*u+(((((((6*y-5*x+4)*y+(6*x+9)*x-37)*y+((-5*x-26)*x+12)*x-
        13)*y+(((-3*x+14)*x+12)*x-116)*x+127)*y+((((-7*x-23)*x+10)*x+192)*x-11)*x+469)*y+(((((-2*x-11)*x+28)*
        x+56)*x-127)*x-198)*x-1485)*y+((((((2*x-3)*x-7)*x-26)*x-144)*x+729)*x+115)*x-2945)*y+(((((((-2*x+9)*
        x+4)*x-21)*x-18)*x-28)*x-175)*x+1410)*x+2100)*u+((((((((-4*y+x-2)*y-x^2-1)*y+((-11*x-11)*x+41)*x+12)*
        y+(((6*x-6)*x-87)*x-32)*x+209)*y+((((-4*x-2)*x+145)*x+3)*x-666)*x-239)*y+((((-3*x+5)*x-42)*x^2+491)*
        x+300)*x-979)*y+((((((3*x-3)*x+16)*x+13)*x-589)*x-96)*x+2236)*x+936)*y+(((((((4*x+6)*x-24)*x+8)*x+
        296)*x-38)*x-1096)*x-314)*x+1070)*y+(((((((5*x+3)*x+5)*x+29)*x-1)*x-55)*x+109)*x+10)*x-1005)*u+
        (((((((((3*y+4)*y+(3*x-1)*x-15)*y+((7*x-6)*x-41)*x-33)*y+(((-4*x-22)*x-18)*x+19)*x+44)*y+((((9*x-16)*
        x-42)*x+35)*x+10)*x+26)*y+(((((4*x-1)*x+7)*x+87)*x-42)*x+382)*x-566)*y+(((((x+4)*x+14)*x+93)*x^2-
        759)*x+188)*x-1076)*y+((((((2*x+4)*x+47)*x-123)*x-481)*x+680)*x+1655)*x+2115)*y+(((((((x+11)*x-12)*x-
        67)*x+173)*x+276)*x-1553)*x-175)*x+2210)*y+(((((((2*x+13)*x+2)*x+11)*x+25)*x+109)*x+110)*x-1450)*x-
        1249)*u+((((((((((-y+2*x-3)*y+(2*x+10)*x+3)*y+((x+7)*x-6)*x-8)*y+(((-4*x-1)*x+5)*x-18)*x-22)*y+
        ((((-3*x-4)*x-10)*x+16)*x+15)*x-77)*y+(((((2*x-3)*x-4)*x-75)*x-7)*x+219)*x-63)*y+(((((-x+14)*x+5)*x-
        17)*x-100)*x+121)*x+426)*y+((((((x+10)*x-27)*x-23)*x+296)*x+32)*x-979)*x+236)*y+(((((((2*x+1)*x+15)*
        x-30)*x+36)*x+109)*x+60)*x-339)*x-633)*y+((((((-7*x-14)*x+38)*x+93)*x-309)*x-261)*x+1012)*x-160)*y+
        (((((((3*x-11)*x-3)*x-3)*x-46)*x+15)*x-52)*x-110)*x+471)*u+((((((((((y+(3*x-2)*x-1)*y+((5*x+3)*x-15)*
        x-13)*y+(((10*x+14)*x-41)*x-43)*x+23)*y+((((-x-7)*x-13)*x+79)*x+79)*x+23)*y+(((((-x-13)*x-9)*x-94)*x+
        32)*x+259)*x-199)*y+(((((-13*x+18)*x+129)*x-67)*x-524)*x+244)*x+76)*y+((((((-12*x+22)*x+77)*x-166)*x+
        149)*x+317)*x-828)*x+693)*y+(((((((-8*x+5)*x+46)*x-122)*x-490)*x+287)*x+1282)*x-730)*x+809)*y+
        (((((((-2*x+2)*x-70)*x-81)*x+524)*x+661)*x-1576)*x-1911)*x-706)*y+(((((((x+13)*x+59)*x+59)*x-392)*x-
        242)*x+1451)*x+234)*x-490)*y+((((((-8*x^2+16)*x-40)*x-20)*x+35)*x-44)*x+360)*x+349,?_⟩
  linear_combination
    (((((((((28*y-29*u-7*x-20)*y+(19*u+41*x-19)*u+26*x-23)*y+((31*u+10*x+44)*u-9*x-26)*u-19*x-45)*y+(((-38*u+
        x+41)*u+9*x-32)*u-13*x-9)*u-15*x)*y+((((-24*u-21*x-40)*u-23*x+21)*u-33*x+8)*u+25*x-42)*u+x-36)*y+
        (((((-6*u+36*x+21)*u-15*x+45)*u-11*x+42)*u-41*x-28)*u-37*x+42)*u-22*x+7)*y+((((((22*u+12*x+6)*u-26*x+
        5)*u-16*x+23)*u+9*x-32)*u-30*x-40)*u-36*x+40)*u-14*x+41)*y+(((((((25*u+5*x+7)*u-45*x+4)*u-13*x-33)*u-
        36*x+12)*u+x-7)*u-23*x-1)*u-44*x-35)*u-4*x+21)*y+((((((((10*u-42*x)*u-42*x-26)*u-3*x+40)*u+14*x-38)*
        u+23*x+15)*u-19*x+33)*u+29*x+43)*u+22*x-40)*u-35*x+4) * h0 +
    ((((((((((-21*u-8*x+43)*y+(17*u-8*x+31)*u+(-11*x-30)*x-33)*y+((-35*u+4*x+13)*u+(21*x+2)*x+41)*u+((-34*x-
        43)*x+33)*x+43)*y+(((34*u+12*x+29)*u+(34*x+7)*x-17)*u+((-8*x+18)*x-40)*x-43)*u+(((40*x+31)*x+36)*x-
        18)*x+5)*y+((((-23*u+10*x+13)*u+(-15*x-24)*x+33)*u+((37*x+45)*x+11)*x-18)*u+(((36*x+19)*x+23)*x+8)*x+
        20)*u+((((19*x-8)*x+24)*x+6)*x-44)*x-19)*y+(((((37*u+35*x+19)*u+(6*x-45)*x-40)*u+((32*x+12)*x+41)*x+
        30)*u+(((-36*x+12)*x-20)*x+31)*x-30)*u+((((-5*x-24)*x-35)*x+10)*x-29)*x-19)*u+(((((2*x-33)*x-33)*x+
        22)*x+36)*x+15)*x-14)*y+((((((39*u-30*x+24)*u+(40*x-37)*x+4)*u+((32*x-4)*x-4)*x+9)*u+((-8*x-4)*x^2+
        26)*x+8)*u+((((-40*x+8)*x+6)*x+20)*x+38)*x+37)*u+((((-39*x-38)*x-13)*x-42)*x-5)*x+40)*u+(((((42*x+
        45)*x-39)*x-36)*x+45)*x+23)*x+4)*y+(((((((-33*u+37*x-32)*u+(11*x-28)*x-42)*u+((-x-43)*x-7)*x+14)*u+
        (((13*x+32)*x-30)*x-27)*x+7)*u+((((17*x-23)*x+4)*x+37)*x+41)*x-14)*u+(((((-9*x+33)*x+38)*x+18)*x-39)*
        x+19)*x+5)*u+(((((-33*x-13)*x+28)*x+7)*x+34)*x-11)*x-16)*u+((((((44*x-23)*x+11)*x+41)*x+4)*x+45)*x-
        5)*x+10)*y+((((((((11*u+33*x-41)*u+(13*x+31)*x+14)*u+((-9*x+20)*x+12)*x+23)*u+(((35*x+17)*x-42)*x-
        44)*x-22)*u+((((40*x+23)*x-34)*x+43)*x+32)*x+27)*u+(((((-30*x+17)*x+2)*x-6)*x-18)*x+26)*x)*u+
        (((((-20*x-3)*x-17)*x-25)*x+18)*x-18)*x+20)*u+(((((22*x+16)*x-30)*x+20)*x-19)*x+6)*x-35)*u+((((((-36*
        x-41)*x+25)*x-8)*x+19)*x+44)*x-18)*x+27)*y+(((((((((u+42*x-24)*u+(-20*x-45)*x+44)*u+((23*x-5)*x+26)*
        x+21)*u+(((5*x+31)*x+33)*x+21)*x+6)*u+((((14*x+36)*x+40)*x+10)*x+33)*x-8)*u+(((((-16*x+12)*x+22)*x-
        13)*x-42)*x+1)*x+20)*u+((((((-26*x+2)*x+19)*x-15)*x-3)*x+44)*x-36)*x-23)*u+((((((-11*x-35)*x-1)*x+
        26)*x-21)*x-8)*x-1)*x+44)*u+((((((-6*x+18)*x+27)*x+36)*x-2)*x+7)*x+30)*x-23)*u+((((((33*x-19)*x-25)*
        x+43)*x-34)*x+10)*x-4)*x+4) * h1 +
    ((((((((22*u+26*y-30*x+45)*u+(9*y-3)*y+19*x-10)*u+(45*y+30)*y-24*x+9)*u+(-21*y+22)*y-40*x+21)*u+(27*y+
        36)*y+25*x-4)*u+(-8*y-22)*y+43*x-39)*u+(30*y-2)*y-9*x+45)*u+(((((((-2*y+44*x+30)*y-21*x+6)*y-31*x+
        12)*y-3*x-21)*y+12*x+32)*y-5*x+15)*y+37*x+20)*y-27*x+45) * h2 +
    ((((10*u+35*y-26*x+7)*u+(-9*y+39)*y-11*x-31)*u+(-14*y-11)*y-6*x+24)*u+(((2*y-12)*y+44*x-30)*y-36*x-40)*y+
        33*x+15) * h3

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma congr355 {K : Type*} [CommRing K] (x y u b : K)
    (hb : b^2+b-1=0)
    (h0 : (x-u*y)*x+y^2+u^2-4=0)
    (h1 : ((2*b-1)*x-y+2*u*b-u+4)*x+((-2*b-3)*y-2*u*b-3*u+4)*y+(-u+4)*u+6=0)
    (h2 : ((-2*b-3)*x^2-y^2+(-2*b-3)*u^2+12*b+24)*x^2+((2*b-1)*y^2+(2*b-1)*u^2-12*b+12)*y^2+(-u^2+16)*u^2-58=0)
    (h3 : ((((2*b-1)*x^2-16*b+8)*x^2+(-y^2+4)*y^2+((2*b-1)*u^2-8*b+4)*u^2+44*b-20)*x^2+(4*y^2-16)*y^2+((-8*b+
        4)*u^2+32*b-16)*u^2-48*b+16)*x^2+((((-2*b-3)*y^2+16*b+24)*y^2+((-2*b-3)*u^2+8*b+12)*u^2-44*b-64)*y^2+
        ((8*b+12)*u^2-32*b-48)*u^2+48*b+64)*y^2+(((-u^2+8)*u^2-24)*u^2+32)*u^2-10=0)
    : (91:K) ∣ u^2+u-1 := by
  apply symm355 (x+y) (b*x-(b+1)*y) u
  · linear_combination 5 * h0 +
      (((u+2)*x+(-2*u-4)*y)*x+(u+2)*y^2) * hb
  · linear_combination 5 * h1 +
      ((-3*x+6*y)*x-3*y^2) * hb
  · linear_combination 5 * h2 +
      ((((((-b-5)*b-9)*x+((4*b+12)*b+10)*y)*x+((-6*b-6)*b+2)*y^2-4*u^2+36)*x+(((4*b-4)*b+2)*y^2+8*u^2-72)*y)*
        x+(((-b+3)*b-5)*y^2-4*u^2+36)*y^2) * hb
  · linear_combination 125 * h3 +
      ((((((((((((((-b+5)*b-12)*b+41)*b-38)*b+111)*b-127)*x+((((((8*b-24)*b+28)*b-64)*b-28)*b-32)*b-4)*y)*x+
        ((((((-28*b+28)*b+32)*b-76)*b+78)*b-38)*b+6)*y^2+(((40*b-160)*b+340)*b-820)*b+1020)*x+(((((((56*b+
        56)*b-108)*b+64)*b+228)*b-56)*b+40)*y^2+(((-240*b+480)*b-400)*b+320)*b-40)*y)*x+(((((((-70*b-210)*b-
        80)*b+190)*b-100)*b-230)*b-30)*y^2+((600*b^2-740)*b+1060)*b+140)*y^2+(((-20*b+80)*b-130)*u^2+(80*b-
        320)*b+520)*u^2+(-500*b+1700)*b-2600)*x+((((((((56*b+280)*b+452)*b+64)*b-332)*b-56)*b+152)*y^2+
        (((-800*b-1600)*b+160)*b+960)*b-960)*y^2+(((80*b-120)*b+20)*u^2+(-320*b+480)*b-80)*u^2+(2000*b-2400)*
        b+800)*y)*x+((((((((-28*b-196)*b-528)*b-636)*b-202)*b+242)*b+174)*y^2+(((600*b+2400)*b+2860)*b-140)*
        b-1060)*y^2+(((-120*b-120)*b+120)*u^2+(480*b+480)*b-480)*u^2+(-3000*b-3000)*b+1400)*y^2+(400*u^2-
        1600)*u^2+2000)*x+(((((((((8*b+72)*b+268)*b+576)*b+692)*b+448)*b+124)*y^2+(((-240*b-1440)*b-3280)*b-
        3520)*b-1480)*y^2+(((80*b+280)*b+220)*u^2+(-320*b-1120)*b-880)*u^2+(2000*b+6400)*b+5200)*y^2+(-800*
        u^2+3200)*u^2-4000)*y)*x+(((((((((-b-11)*b-52)*b-159)*b-298)*b-389)*b-335)*y^2+(((40*b+320)*b+1060)*
        b+2140)*b+2380)*y^2+(((-20*b-120)*b-230)*u^2+(80*b+480)*b+920)*u^2+(-500*b-2700)*b-4800)*y^2+(400*
        u^2-1600)*u^2+2000)*y^2) * hb

/-! ## Lifting congruences between roots of unity -/

section
-- A multiple of 91 cannot be a rational prime, even in the ring
-- of algebraic integers. This suffices for lifting the two congruences.
abbrev Integers := integralClosure ℤ ℂ

lemma no_prime {p : ℕ} (hp : p.Prime) (h : (91:Integers) ∣ (p:Integers)) : False := by
  obtain ⟨r,H⟩ := h
  have e : (↑((p:ℚ)/91):ℂ) = (r:ℂ) := by
    push_cast
    rw [div_eq_iff (by norm_num : (91:ℂ)≠0),mul_comm]
    have W := congrArg (integralClosure ℤ ℂ).val H
    rw [map_natCast,map_mul,map_ofNat] at W
    exact W
  have J : IsIntegral ℤ ((p:ℚ)/91) := IsIntegral.ratCast_iff.mp (by rw [e];exact r.2)
  obtain ⟨k,E⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral J
  have D : (91:ℤ) ∣ (p:ℤ) := by
    refine ⟨k,?_⟩
    have U : (k:ℚ)=(p:ℚ)/91 := by simpa using E
    rw [eq_div_iff (by norm_num : (91:ℚ)≠0),mul_comm] at U
    exact_mod_cast U.symm
  have d : 91 ∣ p := by exact_mod_cast D
  have f := (hp.eq_one_or_self_of_dvd 91 d).resolve_left (by decide)
  exact (by decide : ¬Nat.Prime 91) (f.symm ▸ hp)

lemma lift_torsion (hn : 0 < n) {r : Integers} (h : r^n=1)
    (D : (91:Integers) ∣ r-1) : r=1 := by
  by_contra n1
  obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp n1)
  obtain ⟨i,hi⟩ := dp
  have T := Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one h) hn
  have G : IsPrimitiveRoot (r^i) p := (IsPrimitiveRoot.orderOf r).pow T
    (hi.trans (mul_comm _ _))
  apply no_prime hp
  have d (j : ℕ) : (91:Integers) ∣ 1-(r^i)^j := by
    rw [←pow_mul,←one_pow (i*j)]
    exact dvd_trans (dvd_sub_comm.mp D) (sub_dvd_pow_sub_pow _ _ _)
  have e := Finset.dvd_sum (s:=Finset.range p) (fun j _ => d j)
  simpa only [Finset.sum_sub_distrib,G.geom_sum_eq_zero hp.one_lt,sub_zero,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] using e

def asInt (a : ℂ) {n : ℕ} (hn : Odd n) (ha : a^n=1) : Integers :=
  ⟨a,IsIntegral.of_pow hn.pos (by rw [ha];exact isIntegral_one)⟩

lemma lift_six {a b : Integers} (hn : Odd n) (ha : a^n=1) (e : a*b=1)
    (d : (91:Integers) ∣ (a+b)^2-1) : (a^2)^3=1 := by
  apply lift_torsion hn.pos
  · rw [pow_right_comm,pow_right_comm a,ha,one_pow,one_pow]
  have f : (a^2)^3-1=(a^2-1)*a^2*((a+b)^2-1) := by
    linear_combination -(a^2-1)*(2*a^2+a*b+1)*e
  rw [f];exact dvd_mul_of_dvd_right d _

lemma lift_five {a b : Integers} (hn : Odd n) (ha : a^n=1) (e : a*b=1)
    (d : (91:Integers) ∣ (a+b)^2+(a+b)-1) : a^5=1 ∧ a≠1 := by
  constructor
  · apply lift_torsion hn.pos (by rw [pow_right_comm,ha,one_pow])
    have f : a^5-1=(a-1)*a^2*((a+b)^2+(a+b)-1) := by
      linear_combination -(a-1)*(2*a^2+a*b+a+1)*e
    rw [f];exact dvd_mul_of_dvd_right d _
  intro h
  rw [h,one_mul] at e
  rw [h,e,show (1+1:Integers)^2+(1+1)-1=5 by norm_num] at d
  exact no_prime (p:=5) (by decide) (by simpa using d)
end

/-! ## Trace identities and simultaneous squaring -/

section
-- Traces of a unit, a second unit and their quotient.
def trU (x : ℂ) := x+conj x
def tri {R : Type*} [CommRing R] (x y u : R) := (x-u*y)*x+y^2+u^2-4
def sqT {R : Type*} [CommRing R] (x : R) := x^2-2
def eqA {R : Type*} [CommRing R] (x y b : R) :=
  ((y-x)*y-x^2-2)*b+(-y-x)*y-x^2+2
def eqB {R : Type*} [CommRing R] (x y u b : R) :=
  ((2*b-1)*x-y+2*u*b-u+4)*x+((-2*b-3)*y-2*u*b-3*u+4)*y+(-u+4)*u+6

lemma trU_self (x : ℂ) : conj (trU x)=trU x := by simp [trU,add_comm]
lemma trU_sq (hx : ‖x‖=1) : trU (x^2)=sqT (trU x) := by
  unfold trU sqT
  rw [map_pow]
  linear_combination -2*inv_conj hx

lemma trU_turn (hn : Odd n) (hx : x^n=1) {σ : Sym} (H : ∀ a : ℂ, a^n=1 → σ a=a^2) :
    σ (trU x)=sqT (trU x) := by
  rw [←trU_sq (rootAbs hn hx),trU,map_add,rootConj hn hx,H x hx]
  rfl

lemma golden (h : IsPrimitiveRoot x 5) : trU x^2+trU x-1=0 := by
  have inv := inv_conj (rootAbs (by decide : Odd 5) h.pow_eq_one)
  have g := h.geom_sum_eq_zero (by decide : 1<5)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one] at g
  apply mul_left_cancel₀ (pow_ne_zero 2 (nz (rootAbs (by decide : Odd 5) h.pow_eq_one)))
  unfold trU
  linear_combination g+(2*x^2+x*conj x+x+1)*inv

lemma trU_golden {σ : Sym} (hn : Odd n) (hx : x^n=1)
    (H : ∀ a : ℂ, a^n=1 → σ a=a^2) (e : trU x^2+trU x-1=0) :
    σ (trU x) = -1-trU x := by
  rw [trU_turn hn hx H,sqT]
  linear_combination e

lemma tri_zero (hx : ‖x‖=1) (hy : ‖y‖=1) :
    tri (trU x) (trU y) (trU (x/y))=0 := by
  rw [div_eq_mul_inv,←conj_inv hy]
  simp only [tri,trU,map_mul,starRingEnd_self_apply]
  linear_combination (2-y^2-conj y^2)*inv_conj hx +
    (2-x^2-conj x^2)*inv_conj hy

lemma eqA_zero (hx : ‖x‖=1) (hy : ‖y‖=1) (ne : x≠conj x)
    (hb : b^2+b-1=0)
    (A : axis (-x) (-conj x) z (conj z))
    (B : axis (-conj x) (-x) z (conj z))
    (C : axis (b*y) (b*conj y) z (conj z)) :
    eqA (trU x) (trU y) b=0 := by
  unfold axis at *
  have E : z=conj z := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination B-A
  have t : 2*z^2+trU x*z-1=0 := by
    rw [←E] at A
    unfold trU
    linear_combination A-inv_conj hx
  have f : (b*trU y+trU x)*z= -b := by
    rw [←E] at C
    unfold trU at *
    linear_combination t-C+b^2*inv_conj hy+hb
  let L := b*trU y+trU x
  have j : 2*b^2-trU x*b*L-L^2=0 := by
    change L*z= -b at f
    linear_combination L^2*t-(2*(L*z-b)+trU x*L)*f
  unfold eqA
  unfold L at j
  linear_combination j-(2-trU x*trU y-trU y^2)*hb
end

section
-- Express the determinant in the three real traces. The two pentagon
-- coefficients are the distinct roots of B²+B−1.
set_option maxHeartbeats 3000000 in
lemma eqB_zero (hx : ‖x‖=1) (hy : ‖y‖=1) (hb : b^2+b-1=0)
    (A : axis (-1) (-1) z (conj z))
    (B : axis (b*x) (b*conj x) z (conj z))
    (C : axis ((-1-b)*y) ((-1-b)*conj y) z (conj z)) :
    eqB (trU x) (trU y) (trU (x/y)) b=0 := by
  have J := residual_zero A B C
  rw [div_eq_mul_inv,←conj_inv hy]
  simp only [eqB,trU,map_mul,starRingEnd_self_apply]
  unfold residual at J
  linear_combination J +
    (b*(b*(b*(b*(b*(b*(x*(2*conj x+2*conj y)+2*conj x*y+4)+x*(conj x*(-2*y-2*conj y+4)+conj y*(6-conj y)-1)+
        conj x*(y*(6-y)-1)-y-conj y+12)+x*(conj x*(-2*y-2*conj y+4)-y+conj y*(5-2*conj y)-2)+conj x*(y*(5-2*
        y)-conj y-2)+y*(1-y)+conj y*(1-conj y)+6)+x*(-y+conj y*(1-conj y)+1)+conj x*(y*(1-y)-conj y+1)+y*(8-
        2*y)+conj y*(8-2*conj y)-12)+y*(6-y)+conj y*(6-conj y)-10)+2*y+2*conj y+4)-y-conj y-4) * inv_conj hx +
    (b*(b*(b*(b*(b*(b*x*(x*conj x*(2*conj x+2*conj y)+conj x*(2*conj x*y+2*y*conj y+2))+x*(x*(conj x*(4*
        conj x+6*conj y-1)+conj y)+conj x*(conj x*(6*y-1)+y*(8*conj y+1)+conj y+8)+2*y*conj y+2)+conj x*
        (conj x*y+2*y*conj y+2))+x*(x*(conj x*(2*conj x+6*conj y-2)+3*conj y-1)+conj x*(conj x*(6*y-2)+y*(12*
        conj y+3)+3*conj y+2)+y*(8*conj y-1)-conj y+8)+conj x*(conj x*(3*y-1)+y*(8*conj y-1)-conj y+8)+2*y*
        conj y+2)+x*(x*(conj x*(2*conj y-1)+3*conj y-2)+conj x*(conj x*(2*y-1)+y*(8*conj y+3)+3*conj y-12)+y*
        (12*conj y-3)-3*conj y+7)+conj x*(conj x*(3*y-2)+y*(12*conj y-3)-3*conj y+7)+y*(8*conj y-2)-2*conj y+
        8)+x*(x*(conj y-1)+conj x*(y*(2*conj y+1)+conj y-8)+y*(8*conj y-3)-3*conj y-2)+conj x*(conj x*(y-1)+
        y*(8*conj y-3)-3*conj y-2)+y*(12*conj y-6)-6*conj y+10)+x*(y*(2*conj y-1)-conj y-5)+conj x*(y*(2*
        conj y-1)-conj y-5)+y*(8*conj y-6)-6*conj y)+x*(-2*conj x-3)-3*conj x+y*(2*conj y-2)-2*conj y-6) * inv_conj hy +
    (b*(b*(b*(b*(2*x*conj y+2*conj x*y+4)+x*(x*conj y+conj y*(4-conj y)+1)+conj x*(conj x*y+y*(4-y)+1)-y-
        conj y+8)+x*(x*(conj y*(conj y+2)-1)-2*y+conj y*(2-conj y)+5)+conj x*(conj x*(y*(y+2)-1)+y*(2-y)-2*
        conj y+5)+y*(2-y)+conj y*(2-conj y)+4)+x*(x*(conj y*(conj y-1)-1)-2*y+2*conj y^2+4)+conj x*(conj x*
        (y*(y-1)-1)+2*y^2-2*conj y+4)+y*(3-y)+conj y*(3-conj y))+x*(x*(conj y*(conj y+1)+1)+y+conj y*(3*
        conj y-3)-1)+conj x*(conj x*(y*(y+1)+1)+y*(3*y-3)+conj y-1)+y*(y-1)+conj y*(conj y-1)+4) * hb
end

section
lemma sendA (σ : Sym) (H : eqA x y b=0) : eqA (σ x) (σ y) (σ b)=0 := by
  simpa only [eqA,map_mul,map_pow,map_ofNat,map_neg,map_sub,map_add,map_zero] using congrArg σ H

lemma sendB (σ : Sym) (H : eqB x y u b=0) : eqB (σ x) (σ y) (σ u) (σ b)=0 := by
  simpa only [eqB,map_mul,map_pow,map_ofNat,map_one,map_neg,map_sub,map_add,map_zero]
    using congrArg σ H

lemma twice (σ : Sym) (e : σ x=sqT x) : σ (sqT x)=sqT (sqT x) := by
  unfold sqT at *
  rw [map_sub,map_pow,map_ofNat,e]

lemma forA (σ : Sym) (i : σ x=sqT x) (j : σ y=sqT y) (t : σ b= -1-b)
    (E : eqA x y b=0) :
    eqA (sqT x) (sqT y) (-1-b)=0 ∧ eqA (sqT (sqT x)) (sqT (sqT y)) b=0 := by
  have f := sendA σ E
  rw [i,j,t] at f
  have g := sendA σ f
  rw [twice σ i,twice σ j,map_sub,map_neg,map_one,t,sub_sub_cancel] at g
  exact ⟨f,g⟩

lemma forB (σ : Sym) (i : σ x=sqT x) (j : σ y=sqT y) (k : σ u=sqT u)
    (t : σ b= -1-b) (E : eqB x y u b=0) :
    eqB (sqT x) (sqT y) (sqT u) (-1-b)=0 ∧
    eqB (sqT (sqT x)) (sqT (sqT y)) (sqT (sqT u)) b=0 := by
  have f := sendB σ E
  rw [i,j,k,t] at f
  have g := sendB σ f
  rw [twice σ i,twice σ j,twice σ k,map_sub,map_neg,map_one,t,sub_sub_cancel] at g
  exact ⟨f,g⟩
end

section
set_option maxHeartbeats 1500000 in
lemma deriveA {K : Type*} [CommRing K] (x y b : K) (hb : b^2+b-1=0)
    (a : eqA x y b=0) (c : eqA (sqT x) (sqT y) (-1-b)=0)
    (d : eqA (sqT (sqT x)) (sqT (sqT y)) b=0) : (91:K) ∣ x^2-1 := by
  apply congr335 x y b hb a
  · unfold eqA sqT at c
    linear_combination c
  · unfold eqA sqT at d
    linear_combination d

set_option maxHeartbeats 2500000 in
lemma deriveB {K : Type*} [CommRing K] (x y u b : K) (hb : b^2+b-1=0) (g : tri x y u=0)
    (a : eqB x y u b=0) (c : eqB (sqT x) (sqT y) (sqT u) (-1-b)=0)
    (d : eqB (sqT (sqT x)) (sqT (sqT y)) (sqT (sqT u)) b=0) :
    (91:K) ∣ u^2+u-1 := by
  apply congr355 x y u b hb g a
  · unfold eqB sqT at c
    linear_combination c
  · unfold eqB sqT at d
    linear_combination d

def incZ : Integers →+* ℂ := (integralClosure ℤ ℂ).val
lemma inc_inj : Function.Injective incZ := fun _ _ h => Subtype.ext h
lemma up_zero {r : Integers} (h : incZ r=0) : r=0 :=
  inc_inj (h.trans (map_zero incZ).symm)
lemma cx_root (h : x^n=1) : (conj x)^n=1 := by rw [←map_pow,h,map_one]
def it (hn : Odd n) (hx : x^n=1) := asInt x hn hx + asInt (conj x) hn (cx_root hx)
lemma it_cast (hn : Odd n) (hx : x^n=1) : incZ (it hn hx)=trU x := rfl
lemma it_pow (hn : Odd n) (hx : x^n=1) : (asInt x hn hx)^n=1 := by
  apply inc_inj;rw [map_pow,map_one];exact hx
lemma it_inv (hn : Odd n) (hx : x^n=1) :
    asInt x hn hx * asInt (conj x) hn (cx_root hx)=1 := by
  apply inc_inj;rw [map_mul,map_one];exact inv_conj (rootAbs hn hx)

lemma fromA (hn : Odd n) (hx : x^n=1) (hy : y^n=1) (ha : a^n=1)
    (g : IsPrimitiveRoot a 5) (A : eqA (trU x) (trU y) (trU a)=0) : (x^2)^3=1 := by
  have b := golden g
  obtain ⟨σ,H⟩ := squareAll hn
  obtain ⟨e,f⟩ := forA σ (trU_turn hn hx H) (trU_turn hn hy H) (trU_golden hn ha H b) A
  have D : (91:Integers) ∣ it hn hx ^ 2-1 := by
    apply deriveA (it hn hx) (it hn hy) (it hn ha) <;>
      apply up_zero <;>
      simp only [eqA,sqT,map_pow,map_mul,map_add,map_sub,map_neg,map_ofNat,map_one,it_cast] <;>
      first | exact b | exact A | exact e | exact f
  have R := lift_six hn (it_pow hn hx) (it_inv hn hx) D
  have E := congrArg incZ R
  rw [map_pow,map_pow,map_one] at E
  exact E

lemma fromB (hn : Odd n) (hx : x^n=1) (hy : y^n=1) (ha : a^n=1)
    (g : IsPrimitiveRoot a 5) (A : eqB (trU x) (trU y) (trU (x/y)) (trU a)=0) :
    (x/y)^5=1 ∧ x/y≠1 := by
  have hu := rootDiv hx hy
  have b := golden g
  obtain ⟨σ,H⟩ := squareAll hn
  obtain ⟨e,f⟩ := forB σ (trU_turn hn hx H) (trU_turn hn hy H) (trU_turn hn hu H)
    (trU_golden hn ha H b) A
  have D : (91:Integers) ∣ it hn hu ^ 2 + it hn hu-1 := by
    apply deriveB (it hn hx) (it hn hy) (it hn hu) (it hn ha) <;>
      apply up_zero <;>
      simp only [eqB,tri,sqT,map_pow,map_mul,map_add,map_sub,map_neg,map_ofNat,map_one,it_cast] <;>
      first | exact b | exact A | exact e | exact f | exact tri_zero (rootAbs hn hx) (rootAbs hn hy)
  obtain ⟨r,s⟩ := lift_five hn (it_pow hn hu) (it_inv hn hu) D
  have E := congrArg incZ r
  rw [map_pow,map_one] at E
  refine ⟨E,fun h => s (inc_inj ?_)⟩
  rw [map_one];exact h
end

/-! ## Chords, their directions and normalization -/

section
-- Work with directed representatives and keep incidence in the type.
structure Rod (n : ℕ) (z : ℂ) where
  p : ℂ
  q : ℂ
  hp : p^n=1
  hq : q^n=1
  diff : p≠q
  hit : onD p q z

namespace Rod
variable (A B C : Rod n z)
def total := A.p+A.q
def step := A.q/A.p
def rank := orderOf A.step
def sep := A.p≠B.p ∧ A.p≠B.q ∧ A.q≠B.p ∧ A.q≠B.q
def flip : Rod n z := ⟨A.q,A.p,A.hq,A.hp,A.diff.symm,A.hit.rev⟩
lemma root : A.step^n=1 := rootDiv A.hq A.hp
lemma dv : A.rank ∣ n := orderOf_dvd_of_pow_eq_one A.root
lemma odd (hn : Odd n) : Odd A.rank := subOdd hn A.dv
lemma ge (hn : Odd n) : 3 ≤ A.rank :=
  order_ge hn A.root (fun e => A.diff ((div_eq_one_iff_eq (nz (rootAbs hn A.hp))).mp e).symm)
lemma primitive : IsPrimitiveRoot A.step A.rank := IsPrimitiveRoot.orderOf _
lemma back : A.flip.step=A.step⁻¹ := by simp [step,flip]
lemma keep : A.flip.rank=A.rank := by
  have d (B : Rod n z) : B.flip.rank ∣ B.rank := by
    apply orderOf_dvd_of_pow_eq_one
    rw [back,inv_pow,B.primitive.pow_eq_one,inv_one]
  exact dvd_antisymm (d A) (d A.flip)
lemma same : A.flip.total=A.total := add_comm _ _
lemma hits (hn : Odd n) : axis A.total (conj A.total) z (conj z) :=
  (onAxis (rootAbs hn A.hp) (rootAbs hn A.hq)).mp A.hit

variable {A B C}
lemma sep.other (h : A.sep B) : B.sep A := ⟨h.1.symm,h.2.2.1.symm,h.2.1.symm,h.2.2.2.symm⟩
lemma sep.reverse (h : A.sep B) : A.flip.sep B := ⟨h.2.2.1,h.2.2.2,h.1,h.2.1⟩
lemma sep.ends (h : A.sep B) : A.sep B.flip := h.other.reverse.other
lemma open_hub (h : ¬A.sep B) :
    A.p=B.p ∨ A.p=B.q ∨ A.q=B.p ∨ A.q=B.q := by
  unfold sep at h;tauto

lemma through (hn : Odd n) (A B : Rod n z) (h : travels z) :
    orbit A.p A.q B.p B.q :=
  fun σ => ⟨_,onPush hn σ A.hp A.hq A.hit (h σ),onPush hn σ B.hp B.hq B.hit (h σ)⟩

lemma limit (hn : Odd n) (h : A.sep B) (T : travels z) : A.rank < 31 := by
  have u := nz (rootAbs hn A.hp)
  have o := (through hn A B T).shift A.p
  rw [div_self u] at o
  exact cutoff hn (rootDiv B.hp A.hp) (rootDiv B.hq A.hp) A.root o
    (mt (div_eq_one_iff_eq u).mp h.1.symm) (mt (div_eq_one_iff_eq u).mp h.2.1.symm)
    (mt (div_left_inj' u).mp h.2.2.1.symm) (mt (div_left_inj' u).mp h.2.2.2.symm)

lemma away (hn : Odd n) (hz : z^n≠1) (e : A.p=C.p)
    (AC : A.total≠C.total) (AB : A.total≠B.total) (CB : C.total≠B.total) : A.sep B := by
  have ne : A.q≠C.q := fun f => AC (by rw [total,total,e,f])
  have av : z≠A.p := fun e => hz (by rw [e,A.hp])
  have bv : z≠A.q := fun e => hz (by rw [e,A.hq])
  have ch : onD A.p C.q z := e.symm ▸ C.hit
  have F (D : Rod n z) (ad : A.total≠D.total) (cd : C.total≠D.total) :
      A.p≠D.p ∧ A.q≠D.p := by
    constructor
    · intro g
      have bq : A.q≠D.q := fun k => ad (by rw [total,total,g,k])
      have cq : C.q≠D.q := fun k => cd (by rw [total,total,←e,g,k])
      exact excludes_hub (rootAbs hn A.hq) (rootAbs hn C.hq) (rootAbs hn D.hq)
        ne bq cq av A.hit ch (g.symm ▸ D.hit)
    · intro g
      have k : A.p≠D.q := fun h => ad (by rw [total,total,h,g,add_comm])
      exact excludes_arm hn A.hp A.hq C.hq D.hq ne av A.hit ch (g.symm ▸ D.hit) k bv
  have P := F B AB CB
  have Q := F B.flip (by rw [same];exact AB) (by rw [same];exact CB)
  exact ⟨P.1,Q.1,P.2,Q.2⟩

lemma odd_sqrt (hn : Odd n) (ha : a^n=1) : ∃ r : ℂ, r^n=1 ∧ r^2=a := by
  obtain ⟨j,t⟩ := hn
  refine ⟨a^(j+1),by rw [pow_right_comm,ha,one_pow],?_⟩
  rw [←pow_mul,show (j+1)*2=n+1 by omega,pow_succ,ha,one_mul]

structure Polar (A : Rod n z) where
  d : ℂ
  t : ℂ
  hd : d^n=1
  ht : t^n=1
  gp : IsPrimitiveRoot t A.rank
  left : A.p=d*conj t
  right : A.q=d*t

lemma polar (hn : Odd n) (A : Rod n z) : Nonempty (Polar A) := by
  obtain ⟨t,ht,e⟩ := odd_sqrt hn A.root
  have k : orderOf t=A.rank := by
    have g := (IsPrimitiveRoot.orderOf t).pow_of_coprime 2 (rootOdd hn ht).coprime_two_left
    rw [e] at g
    exact g.eq_orderOf
  refine ⟨⟨A.p*t,t,root_mul A.hp ht,ht,IsPrimitiveRoot.iff_orderOf.mpr k,?_,?_⟩⟩
  · rw [mul_assoc,inv_conj (rootAbs hn ht),mul_one]
  · rw [mul_assoc,←sq,e,step,mul_div_cancel₀ _ (nz (rootAbs hn A.hp))]

namespace Polar
variable (P : Polar A)
lemma prim {k : ℕ} (e : A.rank=k) : IsPrimitiveRoot P.t k := e ▸ P.gp
lemma sq_step (hn : Odd n) : P.t^2=A.step := by
  apply (eq_div_iff (nz (rootAbs hn A.hp))).mpr
  rw [P.right,P.left]
  linear_combination P.d*P.t*inv_conj (rootAbs hn P.ht)
lemma sum_eq : A.total=trU P.t*P.d := by rw [total,P.left,P.right,trU];ring
lemma to_axis (hn : Odd n) (hu : u^n=1) :
    axis (trU P.t*(P.d/u)) (trU P.t*conj (P.d/u)) (z/u) (conj (z/u)) := by
  have L := (onAxis (rootAbs hn (rootDiv A.hp hu)) (rootAbs hn (rootDiv A.hq hu))).mp
    (A.hit.scale u)
  rw [←add_div,show A.p+A.q=trU P.t*P.d from P.sum_eq,mul_div_assoc,map_mul,trU_self] at L
  exact L
lemma third (e : A.rank=3) : trU P.t= -1 := by
  have H := P.prim e
  have g := H.geom_sum_eq_zero (by decide : 1<3)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one] at g
  apply mul_left_cancel₀ (nz (rootAbs (by decide : Odd 3) H.pow_eq_one))
  unfold trU
  linear_combination g+inv_conj (rootAbs (by decide : Odd 3) H.pow_eq_one)
end Polar
end Rod
end

section
namespace Rod
variable {A B C : Rod n z}

def view (σ : Sym) (a : ℂ) (x : ℂ) := σ (x/a)

lemma view_inj (σ : Sym) (ha : a≠0) : Function.Injective (view σ a) :=
  fun _ _ e => (div_left_inj' ha).mp (σ.injective e)
lemma view_one (σ : Sym) (ha : a≠0) : view σ a a=1 := by rw [view,div_self ha,map_one]
lemma view_mul (σ : Sym) (ha : a≠0) :
    view σ a y / view σ a x = σ (y/x) := by
  rw [view,view,←map_div₀,div_div_div_cancel_right₀ ha]
lemma view_travel (hn : Odd n) (ha : a^n=1) (σ : Sym) (t : travels z) :
    travels (view σ a z) := by
  intro τ
  have f (γ : Sym) : γ (conj (z/a))=conj (γ (z/a)) := by
    simp only [map_div₀,t γ,rootConj hn ha]
  unfold view
  rw [←f σ]
  exact f (σ.trans τ)

def maps (A : Rod n z) (hn : Odd n) (ha : a^n=1) (σ : Sym) (t : travels z) :
    Rod n (view σ a z) where
  p := view σ a A.p
  q := view σ a A.q
  hp := rootMap σ (rootDiv A.hp ha)
  hq := rootMap σ (rootDiv A.hq ha)
  diff := (view_inj σ (nz (rootAbs hn ha))).ne A.diff
  hit := onPush hn σ (rootDiv A.hp ha) (rootDiv A.hq ha) (A.hit.scale a)
    (by simp only [map_div₀,t σ,rootConj hn ha])

lemma maps_rank (A : Rod n z) (hn : Odd n) (ha : a^n=1) (σ : Sym) (t : travels z) :
    (A.maps hn ha σ t).rank = A.rank := by
  change orderOf (view σ a A.q / view σ a A.p)=_
  rw [view_mul σ (nz (rootAbs hn ha)),actOrder]
  rfl

lemma maps_diff (hn : Odd n) (ha : a^n=1) (σ : Sym) (t : travels z) (e : A.total≠B.total) :
    (A.maps hn ha σ t).total ≠ (B.maps hn ha σ t).total := by
  simp only [total,maps,view,←map_add,←add_div,σ.injective.ne_iff,
    ne_eq,div_left_inj' (nz (rootAbs hn ha))]
  exact e

lemma after (h : A.sep B) {σ : Sym} (hn : Odd n) (g : σ A.step=gen m) :
    off m (view σ A.p B.p) ∧ off m (view σ A.p B.q) := by
  have J := view_inj σ (nz (rootAbs hn A.hp))
  have e : view σ A.p A.q=gen m := g
  rw [off,off,←e,←view_one σ (nz (rootAbs hn A.hp))]
  exact ⟨⟨J.ne h.1.symm,J.ne h.2.2.1.symm⟩,J.ne h.2.1.symm,J.ne h.2.2.2.symm⟩

lemma ax5 (hn : Odd n) (t : travels z) (h : A.sep B) (l : A.rank=5) (e : A.step=B.step)
    (small : ∀ {n : ℕ} {a b : ℂ}, Odd n → a^n=1 → off 5 a → off 5 b →
      orbit 1 (gen 5) a b → b=a*gen 5 → False) : False := by
  obtain ⟨σ,g⟩ := sendPrimitive (by decide : 0 < 5) (show IsPrimitiveRoot A.step 5 from l ▸ A.primitive)
    (generator (by decide))
  have u := nz (rootAbs hn A.hp)
  have o := ((through hn A B t).shift A.p).move σ
  rw [div_self u,map_one,show σ (A.q/A.p)=gen 5 from g] at o
  obtain ⟨p,q⟩ := after h hn g
  apply small hn (rootMap σ (rootDiv B.hp A.hp)) p q o
  have R : view σ A.p B.q / view σ A.p B.p=gen 5 := by
    rw [view_mul σ u]
    exact (congrArg σ e.symm).trans g
  exact ((div_eq_iff (nz (rootAbs hn (rootMap σ (rootDiv B.hp A.hp))))).mp R).trans (mul_comm _ _)
end Rod
end

/-! ## The small orders -/

section
namespace Rod
variable {A B C : Rod n z}

lemma no_equal (hn : Odd n) (A B C : Rod n z)
    (ab : A.total≠B.total) (ac : A.total≠C.total) (bc : B.total≠C.total)
    (l : A.rank=3) (j : B.rank=3) (k : C.rank=3) : False := by
  have one (R : Rod n z) (e : R.rank=3) : R.total*conj R.total=1 := by
    obtain ⟨P⟩ := polar hn R
    rw [P.sum_eq,P.third e,neg_one_mul,map_neg,neg_mul_neg,inv_conj (rootAbs hn P.hd)]
  have a := A.hits hn
  have b := B.hits hn
  have c := C.hits hn
  apply mul_ne_zero (area_nonzero ab ac bc a b c) (noncentral hn A.hp A.hq A.hit)
  unfold area
  unfold axis at a b c
  linear_combination (B.total-C.total)*(a-one A l)+(C.total-A.total)*(b-one B j)+
    (A.total-B.total)*(c-one C k)

lemma third_conflict (hn : Odd n) (h : A.sep B) (i : A.rank=3) (j : B.rank=3)
    (P : Polar A) (Q : Polar B) (f : (P.d/Q.d)^3=1) : False := by
  have p := (P.prim i).pow_eq_one
  have q := (Q.prim j).pow_eq_one
  have D : A.p^3=B.p^3 ∧ A.q^3=B.p^3 := by
    have E := (div_eq_one_iff_eq (pow_ne_zero 3 (nz (rootAbs hn Q.hd)))).mp
      ((div_pow P.d Q.d 3).symm.trans f)
    simp only [P.left,P.right,Q.left,mul_pow,←map_pow,p,q,E,map_one,mul_one,and_self]
  have V : B.q^3=B.p^3 := by
    simp only [Q.left,Q.right,mul_pow,←map_pow,q,map_one,mul_one]
  have eq (a : ℂ) (e : a^3=B.p^3) (ne : a≠B.p) :
      (1:ℂ)*a^2+B.p*a+B.p^2=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination e
  exact two_only one_ne_zero (eq A.p D.1 h.1) (eq A.q D.2 h.2.2.1)
    (eq B.q V B.diff.symm) A.diff h.2.1 h.2.2.2

lemma thirds (hn : Odd n) (h : A.sep B) (ne : A.total≠B.total)
    (i : A.rank=3) (j : B.rank=3) (k : C.rank=5) : False := by
  obtain ⟨P⟩ := polar hn A
  obtain ⟨Q⟩ := polar hn B
  obtain ⟨R⟩ := polar hn C
  obtain ⟨r,hr,e⟩ := odd_sqrt hn (root_mul P.hd Q.hd)
  have nr := nz (rootAbs hn hr)
  have np := nz (rootAbs hn P.hd)
  have nq := nz (rootAbs hn Q.hd)
  have E : Q.d/r=conj (P.d/r) := by
    rw [conj_inv (rootAbs hn (rootDiv P.hd hr))]
    apply eq_inv_of_mul_eq_one_left
    rw [div_mul_div_comm,←sq,e,mul_comm,div_self (mul_ne_zero np nq)]
  have N : P.d/r ≠ conj (P.d/r) := by
    rw [←E]
    intro f
    apply ne
    rw [P.sum_eq,Q.sum_eq,P.third i,Q.third j,(div_left_inj' nr).mp f]
  have F := P.to_axis hn hr
  have G := Q.to_axis hn hr
  rw [P.third i,neg_one_mul,neg_one_mul] at F
  rw [Q.third j,E,starRingEnd_self_apply,neg_one_mul,neg_one_mul] at G
  have S := eqA_zero (rootAbs hn (rootDiv P.hd hr)) (rootAbs hn (rootDiv R.hd hr)) N
    (golden (R.prim k)) F G (R.to_axis hn hr)
  have Z := fromA hn (rootDiv P.hd hr) (rootDiv R.hd hr) R.ht (R.prim k) S
  rw [div_pow,e,sq,mul_div_mul_left _ _ np] at Z
  exact third_conflict hn h i j P Q Z
end Rod
end

section
-- Pentagonal phases other than t and its inverse are t² or its inverse.
lemma trace_eq (hx : ‖x‖=1) (hy : ‖y‖=1) (h : trU x=trU y) : x=y ∨ x=conj y := by
  rw [← sub_eq_zero (a:=x) (b:=y),← sub_eq_zero (a:=x) (b:=conj y),←mul_eq_zero]
  unfold trU at h
  linear_combination x*h - inv_conj hx + inv_conj hy

lemma steps5 (he : IsPrimitiveRoot x 5) (hg : IsPrimitiveRoot y 5)
    (d : trU x≠trU y) : trU y= -1-trU x := by
  have f : (trU x-trU y)*(trU x+trU y+1)=0 := by
    linear_combination golden he - golden hg
  have g := (mul_eq_zero.mp f).resolve_left (sub_ne_zero.mpr d)
  linear_combination g

lemma five_products (h : IsPrimitiveRoot a 5) (k : IsPrimitiveRoot b 5)
    (ne : trU a≠trU b) (hw : w^5=1) (e : w≠1) :
    w*a=b ∨ w*a=conj b ∨ w*conj a=b ∨ w*conj a=conj b := by
  have P := rootAbs (by decide : Odd 5) h.pow_eq_one
  have Q := rootAbs (by decide : Odd 5) k.pow_eq_one
  have D : trU b=trU (a^2) := by
    rw [trU_sq P,sqT,steps5 h k ne]
    linear_combination -(golden h)
  have r : conj a=a^4 := by
    rw [conj_inv P]
    exact (eq_inv_of_mul_eq_one_left (by rw [←pow_succ];exact h.pow_eq_one)).symm
  have R : conj (a^2)=a^3 := by
    rw [conj_inv (by rw [norm_pow,P,one_pow])]
    exact (eq_inv_of_mul_eq_one_left (by rw [←pow_add];exact h.pow_eq_one)).symm
  have N : w*a=a^2 ∨ w*a=a^3 ∨ w*conj a=a^2 ∨ w*conj a=a^3 := by
    obtain ⟨i,hi,rfl⟩ := h.eq_pow_of_pow_eq_one hw
    rw [r]
    interval_cases i
    · exact absurd (pow_zero _) e
    · exact .inl (by ring)
    · exact .inr (.inl (by ring))
    · exact .inr (.inr (.inl (by rw [←pow_add,show (3:ℕ)+4=5+2 by decide,pow_add,h.pow_eq_one,one_mul])))
    · exact .inr (.inr (.inr (by rw [←pow_add,show (4:ℕ)+4=5+3 by decide,pow_add,h.pow_eq_one,one_mul])))
  rcases trace_eq Q (by rw [norm_pow,P,one_pow]) D with J|J
  · rw [J,R];exact N
  · rw [J,starRingEnd_self_apply,R];tauto
end

section
namespace Rod
variable {A B C : Rod n z}

lemma different (hn : Odd n) (T : travels z) (h : A.sep B) (i : A.rank=5)
    (P : Polar A) (Q : Polar B) : trU P.t≠trU Q.t := by
  intro e
  rcases trace_eq (rootAbs hn P.ht) (rootAbs hn Q.ht) e with f|f
  · exact ax5 hn T h i (by rw [←P.sq_step hn,←Q.sq_step hn,f]) tiny_five
  · apply ax5 hn T h.ends i _ tiny_five
    rw [back,←P.sq_step hn,←Q.sq_step hn,f,conj_inv (rootAbs hn Q.ht),inv_pow]

lemma square_different (hn : Odd n) (T : travels z) (h : A.sep B) (i : A.rank=5)
    (j : B.rank=5) (P : Polar A) (Q : Polar B) :
    trU Q.t= -1-trU P.t :=
  steps5 (P.prim i) (Q.prim j) (different hn T h i P Q)

lemma fifth_conflict (hn : Odd n) (h : A.sep B) (i : A.rank=5) (j : B.rank=5)
    (P : Polar A) (Q : Polar B) (ne : trU P.t ≠ trU Q.t)
    (F : (P.d/Q.d)^5=1 ∧ P.d/Q.d ≠ 1) : False := by
  have f {a b : ℂ} (e : P.d/Q.d*a=b) : P.d*a=Q.d*b := by
    rw [div_mul_eq_mul_div] at e
    exact ((div_eq_iff (nz (rootAbs hn Q.hd))).mp e).trans (mul_comm _ _)
  obtain ⟨u,v,w,r⟩ := h
  rw [P.left,Q.left] at u
  rw [P.left,Q.right] at v
  rw [P.right,Q.left] at w
  rw [P.right,Q.right] at r
  rcases five_products (P.prim i) (Q.prim j) ne F.1 F.2 with k|k|k|k
  · exact r (f k)
  · exact w (f k)
  · exact v (f k)
  · exact u (f k)

lemma fifths (hn : Odd n) (T : travels z) (h : A.sep B)
    (i : A.rank=5) (j : B.rank=5) (k : C.rank=3) : False := by
  obtain ⟨P⟩ := polar hn A
  obtain ⟨Q⟩ := polar hn B
  obtain ⟨R⟩ := polar hn C
  have F := P.to_axis hn R.hd
  have G := Q.to_axis hn R.hd
  have H := R.to_axis hn R.hd
  have u := nz (rootAbs hn R.hd)
  rw [square_different hn T h i j P Q] at G
  rw [div_self u,R.third k,map_one,mul_one] at H
  have p := rootDiv P.hd R.hd
  have q := rootDiv Q.hd R.hd
  have d := eqB_zero (rootAbs hn p) (rootAbs hn q) (golden (P.prim i)) H F G
  have e := fromB hn p q P.ht (P.prim i) d
  rw [div_div_div_cancel_right₀ u] at e
  exact fifth_conflict hn h i j P Q (different hn T h i P Q) e

lemma all_fifth (hn : Odd n) (T : travels z) (h : A.sep B) (g : A.sep C) (f : B.sep C)
    (i : A.rank=5) (j : B.rank=5) (k : C.rank=5) : False := by
  obtain ⟨P⟩ := polar hn A
  obtain ⟨Q⟩ := polar hn B
  obtain ⟨R⟩ := polar hn C
  exact different hn T f j Q R ((square_different hn T h i j P Q).trans
    (square_different hn T g i k P R).symm)

lemma low_order (hn : Odd n) (h : A.rank≤5) : A.rank=3 ∨ A.rank=5 := by
  have f := A.ge hn
  obtain ⟨j,q⟩ := A.odd hn
  omega

lemma low_div (hn : Odd n) (h : A.rank≤5) : A.step^15=1 := by
  apply rootRaise A.primitive.pow_eq_one
  rcases low_order hn h with e|e <;> rw [e] <;> decide

lemma low (hn : Odd n) (T : travels z) (h : A.sep B) (g : A.sep C) (f : B.sep C)
    (u : A.total≠B.total) (v : A.total≠C.total) (w : B.total≠C.total)
    (i : A.rank≤5) (j : B.rank≤5) (k : C.rank≤5) : False := by
  rcases low_order hn i with a|a <;> rcases low_order hn j with b|b <;>
    rcases low_order hn k with c|c
  · exact no_equal hn A B C u v w a b c
  · exact thirds hn h u a b c
  · exact thirds hn g v a c b
  · exact fifths hn T f b c a
  · exact thirds hn f w b c a
  · exact fifths hn T g a c b
  · exact fifths hn T h a b c
  · exact all_fifth hn T h g f a b c
end Rod
end

/-! ## Combining the order bounds with the finite tests -/

section
namespace Rod
variable {A B C : Rod n z}

def placed (m : ℕ) (B : Rod n z) := off m B.p ∧ off m B.q

lemma identify {book : List Duo} (hn : Odd n) (T : travels z)
    (h : gen m^n=1) (L : onD 1 (gen m) z) (s : reach m book)
    (j : B.rank ≤ m) (g : placed m B) : known m book B.p B.q := by
  apply s hn B.hp B.hq B.diff g.1 g.2 j
  exact fun σ => ⟨_,onPush hn σ (one_pow _) h L (T σ),onPush hn σ B.hp B.hq B.hit (T σ)⟩

lemma from_hub (hp : C.p=1) (d : 1+gen m≠C.total) :
    off m C.q ∧ onD 1 C.q z := by
  have ne := C.diff
  rw [hp] at ne
  exact ⟨⟨ne.symm,fun g => d (by rw [total,hp,g])⟩,by rw [←hp];exact C.hit⟩

lemma station (hn : Odd n) (T : travels z) (hz : z≠1) (ho : Odd m)
    (l : 3 ≤ m) (u : m < 31) (h : gen m^n=1) (L : onD 1 (gen m) z)
    (g : placed m B) (f : C.p=1 ∨ placed m C)
    (d : 1+gen m≠B.total) (e : 1+gen m≠C.total) (r : B.total≠C.total)
    (regime : (7 ≤ m ∧ B.rank ≤ m ∧ C.rank ≤ m) ∨ (m≤5 ∧ B.rank≤5 ∧ C.rank≤5 ∧ C.p=1)) :
    False := by
  have hm := ho.pos
  rcases regime with ⟨a,j,k⟩|⟨a,j,k,p⟩
  · obtain ⟨book,s,F⟩ := stock ho a u
    have H := identify hn T h L s j g
    obtain ⟨t,ht,_,i₁,i₂⟩ := H.marked
    obtain ⟨p,b,hb⟩ := F (by intro E;rw [E] at ht;contradiction)
    rcases f with v|v
    · obtain ⟨w,M⟩ := from_hub v e
      obtain ⟨pos,D⟩ := size_ok hm
      have third : 3 ∣ roster m := by
        unfold roster
        split_ifs <;> first | decide | exact dvd_mul_right 3 _
      have nc : 1≠gen m := ((generator hm).ne_one (by omega)).symm
      have y := get_arm pos third hn h C.hq B.hp B.hq
        (rootRaise (generator hm).pow_eq_one D) i₁ i₂ T L M B.hit hz nc w.2.symm d
      exact clear_arm hm hb hn h B.hp B.hq L B.hit M H y w
    exact clear_pair hm hb hn h B.hp B.hq C.hp C.hq L B.hit C.hit H
      (identify hn T h L s k v) r
  · obtain ⟨w,M⟩ := from_hub p e
    have c := low_div hn k
    rw [step,p,div_one] at c
    have cas : m=3 ∨ m=5 := by obtain ⟨i,hi⟩ := ho;omega
    have dm : m ∣ 15 := by rcases cas with i|i <;> rw [i] <;> decide
    obtain ⟨p',g',f'⟩ := small_pin cas
    have J := get_free (by decide : 0<15) (by decide) hn h C.hq B.hp B.hq
      (rootRaise (generator hm).pow_eq_one dm) c (low_div hn j) T L M B.hit hz w.2.symm
    exact minor_ok hm dm f' L B.hit M J.1 J.2 c B.diff g.1 g.2 w

def regime (A B C : Rod n z) :=
  (7≤A.rank ∧ B.rank≤A.rank ∧ C.rank≤A.rank) ∨
  (A.rank≤5 ∧ B.rank≤5 ∧ C.rank≤5)

lemma arrange (hn : Odd n) (hz : z^n≠1) (T : travels z) (g : A.sep B)
    (f : A.p=C.p ∨ A.sep C) (d : A.total≠B.total) (e : A.total≠C.total) (r : B.total≠C.total)
    (reg : (7≤A.rank ∧ B.rank≤A.rank ∧ C.rank≤A.rank) ∨
      (A.rank≤5 ∧ B.rank≤5 ∧ C.rank≤5 ∧ A.p=C.p)) : False := by
  have pos := (A.odd hn).pos
  obtain ⟨σ,F⟩ := sendPrimitive pos A.primitive (generator pos)
  have p := nz (rootAbs hn A.hp)
  let D := A.maps hn A.hp σ T
  let E := B.maps hn A.hp σ T
  let J := C.maps hn A.hp σ T
  have P : D.p=1 := view_one σ p
  have Q : D.q=gen A.rank := F
  have S : D.total=1+gen A.rank := by rw [total,P,Q]
  have H := D.hit
  rw [P,Q] at H
  have V : view σ A.p z ≠ 1 := by
    rw [←view_one σ p]
    exact (view_inj σ p).ne (fun h => hz (by rw [h,A.hp]))
  have U (q : A.p=C.p) : J.p=1 := (congrArg (view σ A.p) q.symm).trans P
  have DB : D.total≠E.total := maps_diff hn A.hp σ T d
  have DC : D.total≠J.total := maps_diff hn A.hp σ T e
  rw [S] at DB DC
  apply station (B:=E) (C:=J) hn (view_travel hn A.hp σ T) V (A.odd hn)
    (A.ge hn) (limit hn g T) (by rw [←Q];exact D.hq) H (after g hn F)
    (f.imp U (fun x => after x hn F)) DB DC (maps_diff hn A.hp σ T r)
  have l : E.rank=B.rank := maps_rank B hn A.hp σ T
  have b : J.rank=C.rank := maps_rank C hn A.hp σ T
  rw [l,b]
  exact reg.imp_right (fun ⟨x,y,w,v⟩ => ⟨x,y,w,U v⟩)
end Rod
end

section
namespace Rod
variable {A B C : Rod n z}

lemma hub (hn : Odd n) (hz : z^n≠1) (T : travels z) (g : A.p=C.p)
    (d : A.total≠B.total) (e : A.total≠C.total) (r : B.total≠C.total)
    (w : regime A B C) : False := by
  have G := away hn hz g e d r.symm
  exact arrange hn hz T G (.inl g) d e r (w.imp_right (fun ⟨a,b,c⟩ => ⟨a,b,c,g⟩))

lemma link (hn : Odd n) (hz : z^n≠1) (T : travels z) (g : ¬A.sep C)
    (d : A.total≠B.total) (e : A.total≠C.total) (r : B.total≠C.total)
    (w : regime A B C) : False := by
  rcases open_hub g with h|h|h|h
  · exact hub hn hz T h d e r w
  · apply hub (A:=A) (B:=B) (C:=C.flip) hn hz T h d <;> (try simp only [same,regime,keep]) <;> assumption
  · apply hub (A:=A.flip) (B:=B) (C:=C) hn hz T h <;> (try simp only [same,regime,keep]) <;> assumption
  · apply hub (A:=A.flip) (B:=B) (C:=C.flip) hn hz T h <;> (try simp only [same,regime,keep]) <;> assumption

lemma peak (hn : Odd n) (hz : z^n≠1) (T : travels z)
    (d : A.total≠B.total) (e : A.total≠C.total) (r : B.total≠C.total)
    (j : B.rank≤A.rank) (k : C.rank≤A.rank) : False := by
  by_cases t : 7≤A.rank
  · by_cases f : A.sep C
    · by_cases g : A.sep B
      · exact arrange hn hz T g (.inr f) d e r (.inl ⟨t,j,k⟩)
      exact link hn hz T g e d r.symm (.inl ⟨t,k,j⟩)
    exact link hn hz T f d e r (.inl ⟨t,j,k⟩)
  have a : A.rank≤5 := by obtain ⟨i,h⟩ := A.odd hn;omega
  have b := j.trans a
  have c := k.trans a
  by_cases g : A.sep B
  · by_cases f : A.sep C
    · by_cases h : B.sep C
      · exact low hn T g f h d e r a b c
      exact link hn hz T h d.symm r e (.inr ⟨b,a,c⟩)
    exact link hn hz T f d e r (.inr ⟨a,b,c⟩)
  exact link hn hz T g e d r.symm (.inr ⟨a,c,b⟩)

lemma impossible (hn : Odd n) (hz : z^n≠1) (A B C : Rod n z)
    (d : A.total≠B.total) (e : A.total≠C.total) (r : B.total≠C.total) : False := by
  have T := twirl hn A.hp A.hq B.hp B.hq C.hp C.hq A.hit B.hit C.hit d e r
  rcases le_total A.rank B.rank with ab|ab
  · rcases le_total B.rank C.rank with bc|bc
    · exact peak hn hz T e.symm r.symm d (ab.trans bc) bc
    exact peak hn hz T d.symm r e ab bc
  rcases le_total A.rank C.rank with ac|ac
  · exact peak hn hz T e.symm r.symm d ac (ab.trans ac)
  exact peak hn hz T d e r ab ac
end Rod
end

/-! ## From vertices to unordered chords -/

section
open OMA.S_oeis_a358782

lemma vertex_eq (n k : ℕ) : OMA.S_oeis_a358782.z n k = gen n^k := by
  rw [gen,rot_mul,rot,OMA.S_oeis_a358782.z]
  push_cast
  congr 1
  ring

lemma vertex_root (hn : Odd n) (k : ℕ) : OMA.S_oeis_a358782.z n k^n=1 := by
  rw [vertex_eq,pow_right_comm,(generator hn.pos).pow_eq_one,one_pow]

lemma endpoints (hn : Odd n) (ha : a^n=1) (hb : b^n=1) (hu : u^n=1) (hv : v^n=1)
    (e : a+b=u+v) : (a=u ∧ b=v) ∨ (a=v ∧ b=u) := by
  have f {a b : ℂ} (p : a^n=1) (q : b^n=1) : a*b*conj (a+b)=a+b := by
    rw [map_add]
    linear_combination b*inv_conj (rootAbs hn p)+a*inv_conj (rootAbs hn q)
  have g : a*b=u*v := by
    apply mul_right_cancel₀ ((map_ne_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mpr (noOpposite hn hu hv))
    rw [f hu hv,←e,f ha hb]
  have S : (a-u)*(a-v)=0 := by linear_combination a*e-g
  rcases mul_eq_zero.mp S with h|h
  · left
    have H := sub_eq_zero.mp h
    exact ⟨H,add_left_cancel (H ▸ e)⟩
  · right
    have H := sub_eq_zero.mp h
    rw [H,add_comm u] at e
    exact ⟨H,add_left_cancel e⟩

def ticketFin (n : ℕ) (p : ℂ) (r : Fin n × Fin n) :=
  r.1 < r.2 ∧ OnCircle n r.1 r.2 p

lemma point_inj (hn : Odd n) {i j : ℕ} (hi : i<n) (hj : j<n)
    (e : OMA.S_oeis_a358782.z n i=OMA.S_oeis_a358782.z n j) : i=j :=
  (generator hn.pos).pow_inj hi hj (by rwa [←vertex_eq,←vertex_eq])

def lineOfFin (hn : Odd n) {p : ℂ} {r : Fin n × Fin n} (h : ticketFin n p r) : Rod n p where
  p := OMA.S_oeis_a358782.z n r.1
  q := OMA.S_oeis_a358782.z n r.2
  hp := vertex_root hn _
  hq := vertex_root hn _
  diff := fun e => (Fin.lt_def.mp h.1).ne (point_inj hn r.1.isLt r.2.isLt e)
  hit := by
    unfold onD
    have f := h.2
    unfold OnCircle at f
    rw [show 2*p-(OMA.S_oeis_a358782.z n r.1+OMA.S_oeis_a358782.z n r.2)=
        2*(p-(OMA.S_oeis_a358782.z n r.1+OMA.S_oeis_a358782.z n r.2)/2) by ring,norm_mul,f]
    norm_num
    ring

lemma line_neFin (hn : Odd n) {p : ℂ} {r s : Fin n × Fin n} (h : ticketFin n p r) (g : ticketFin n p s)
    (ne : r≠s) : (lineOfFin hn h).total≠(lineOfFin hn g).total := by
  intro e
  have f := endpoints hn (vertex_root hn r.1) (vertex_root hn r.2)
    (vertex_root hn s.1) (vertex_root hn s.2) e
  rcases f with ⟨hp,hq⟩|⟨hp,hq⟩
  · exact ne (Prod.ext (Fin.ext (point_inj hn r.1.isLt s.1.isLt hp))
      (Fin.ext (point_inj hn r.2.isLt s.2.isLt hq)))
  · have P := point_inj hn r.1.isLt s.2.isLt hp
    have Q := point_inj hn r.2.isLt s.1.isLt hq
    have R := Fin.lt_def.mp h.1
    have S := Fin.lt_def.mp g.1
    omega
end

end
end Crossing

open Crossing in
theorem OMA.solution : type_of% @OMA.S_oeis_a358782.main := by
  intro n hn _ p hp
  have w : p^n≠1 := by
    intro h
    obtain ⟨i,hi,rfl⟩ := to_index h hn.pos
    exact hp ⟨i,hi⟩ (vertex_eq _ _).symm
  let S := {r : Fin n × Fin n | ticketFin n p r}
  change S.ncard ≤ 2
  have fin : S.Finite := Set.toFinite S
  by_contra! e
  obtain ⟨a,b,c,ha,hb,hc,i,j,k⟩ := (Set.two_lt_ncard_iff fin).mp e
  exact Rod.impossible hn w (lineOfFin hn ha) (lineOfFin hn hb) (lineOfFin hn hc)
    (line_neFin hn ha hb i) (line_neFin hn ha hc j) (line_neFin hn hb hc k)
