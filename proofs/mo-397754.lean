import OMAStatements.S_mo_397754

/-! Vieta descent and the lattice coordinates of a Markoff form. -/

namespace Markoff
open OMA.S_mo_397754

structure Triple (r s m : ℤ) : Prop where
  left : 0 < r
  right : 0 < s
  pos : 0 < m
  eqn : r^2 + s^2 + m^2 = 3*r*s*m

variable {r s m : ℤ}

lemma triple_cast {a b n : ℕ} (h : IsOrderedMarkoffTriple a b n) :
    Triple a b n := by
  obtain ⟨ha, hab, hb, e⟩ := h
  exact ⟨by omega, by omega, by omega, by exact_mod_cast e⟩

lemma Triple.flip (h : Triple r s m) : Triple s r m :=
  ⟨h.right, h.left, h.pos, by linarith [h.eqn]⟩

lemma Triple.rot (h : Triple r s m) : Triple s m r :=
  ⟨h.right, h.pos, h.left, by linarith [h.eqn]⟩

lemma Triple.step (h : Triple r s m) : Triple r s (3*r*s-m) := by
  have hr := h.left
  have hs := h.right
  have hm := h.pos
  have hp : 0 < m*(3*r*s-m) := by nlinarith [h.eqn, sq_pos_of_pos hr]
  exact ⟨hr, hs, pos_of_mul_pos_right hp hm.le, by linarith [h.eqn]⟩

lemma Triple.smaller (h : Triple r s m) (hrs : r ≤ s) (hsm : s ≤ m) (hm : 1 < m) :
    3*r*s-m < m := by
  have hr := h.left
  have hs := h.right
  have h1 : s ≤ r*s := by nlinarith
  have h2 : r^2 ≤ s^2 := by gcongr
  by_cases e : s = m
  · subst s
    have ht : m^2 < r*m^2 := by
      have : r ≠ 1 := by
        intro he
        subst r
        nlinarith [h.eqn]
      nlinarith [mul_pos (show 0 < r-1 by omega) (sq_pos_of_pos (show 0 < m by omega))]
    nlinarith [h.eqn]
  · have hb : r^2 + 2*s^2 ≤ 3*r*s*s := by nlinarith
    have hn : (m-s)*(3*r*s-m-s) ≤ 0 := by nlinarith [h.eqn]
    have : 3*r*s-m ≤ s := by
      by_contra! hh
      exact (not_lt_of_ge hn) (mul_pos (by omega) (by omega))
    omega

lemma Triple.drop (h : Triple r s m) (hr : r ≤ m) (hs : s ≤ m) (hm : 1 < m) :
    3*r*s-m < m := by
  rcases le_total r s with e | e
  · exact h.smaller e hs hm
  · linarith [h.flip.smaller e hr hm]

lemma Triple.bound (h : Triple r s m) (hr : r ≤ m) (hs : s ≤ m) : r*s ≤ m := by
  have := h.left
  have := h.right
  by_cases e : 1 < m
  · nlinarith [h.drop hr hs e]
  · rw [show r = 1 by omega]
    simpa using hs

lemma Triple.induct {P : ℤ → ℤ → ℤ → Prop}
    (base : P 1 1 1)
    (step : ∀ {a b n}, Triple a b n → a ≤ n → b ≤ n → 1 < n →
      P a b (3*a*b-n) → P a b n)
    (rot : ∀ {a b n}, P a b n → P b n a)
    (h : Triple r s m) : P r s m := by
  have hr := h.left
  have hs := h.right
  have hm := h.pos
  induction hk : (r+s+m).toNat using Nat.strong_induction_on generalizing r s m with
  | h k ih =>
    have top : ∀ {a b n}, Triple a b n → a ≤ n → b ≤ n → a+b+n = r+s+m → P a b n := by
      intro a b n t ha hb e
      have := t.left
      have := t.right
      by_cases hn : 1 < n
      · have hd := t.drop ha hb hn
        exact step t ha hb hn (ih _ (show (a+b+(3*a*b-n)).toNat < k by omega)
          t.step t.left t.right t.step.pos rfl)
      · rwa [show a = 1 by omega, show b = 1 by omega, show n = 1 by omega]
    rcases le_total r s with e | e
    · rcases le_total s m with f | f
      · exact top h (e.trans f) f rfl
      · exact rot (top h.rot.rot f e (by ring))
    · rcases le_total r m with f | f
      · exact top h f (e.trans f) rfl
      · exact rot (rot (top h.rot e f (by ring)))

lemma Triple.coprimes (h : Triple r s m) :
    IsCoprime r s ∧ IsCoprime s m ∧ IsCoprime m r := by
  apply Triple.induct (P := fun a b n => IsCoprime a b ∧ IsCoprime b n ∧ IsCoprime n a)
    _ _ _ h
  · simp
    exact ⟨1,0,by norm_num⟩
  · rintro a b n _ _ _ _ ⟨h₁, ⟨u,v,e⟩, ⟨x,y,f⟩⟩
    exact ⟨h₁, ⟨u+3*a*v,-v,by linarith⟩, ⟨-x,y+3*b*x,by linarith⟩⟩
  · rintro a b n ⟨x,y,z⟩
    exact ⟨y,z,x⟩

lemma Triple.other (h : Triple r s m) {q z : ℤ} (e : m ∣ r*z-s*q) :
    m ∣ s*z+r*q := by
  apply h.coprimes.2.2.dvd_of_dvd_mul_left
  obtain ⟨t, ht⟩ := e
  refine ⟨s*t + (3*r*s-m)*q, ?_⟩
  linear_combination s*ht + q*h.eqn

end Markoff

namespace Markoff
open OMA.S_mo_397754

structure Form (m : ℤ) (x : ℝ) where
  r : ℤ
  s : ℤ
  u : ℤ
  triple : Triple r s m
  cong : m ∣ r*u-s
  root : x = (2 * (u : ℝ) - 3 * m + Real.sqrt (9 * (m : ℝ)^2 - 4)) / (2*m)

lemma ofRep {n : ℕ} {x : ℝ} (h : IsRepresentative n x) : Nonempty (Form n x) := by
  obtain ⟨r,s,u,t,hu,hx⟩ := h
  have ht := triple_cast t
  rcases hu.1.2 with he | he
  · have hd := (Int.natCast_modEq_iff.mpr he).symm.dvd
    push_cast at hd
    exact ⟨⟨s,r,u,ht.flip,by rwa [mul_comm (s : ℤ)],by push_cast; exact hx⟩⟩
  · have hd := Int.ofNat_dvd.mpr he
    push_cast at hd
    have hh := ht.flip.other (q := -1) (z := u) (by
      rw [mul_neg_one, sub_neg_eq_add, mul_comm (s : ℤ)]
      exact hd)
    rw [mul_neg_one, ← sub_eq_add_neg] at hh
    exact ⟨⟨r,s,u,ht,hh,by push_cast; exact hx⟩⟩

noncomputable def disc (m : ℤ) : ℝ := Real.sqrt (9 * (m : ℝ)^2 - 4)
noncomputable def level (n : ℕ) : ℝ := Real.sqrt (9 - 4 / (n : ℝ)^2)
noncomputable def smallRoot (m : ℤ) : ℝ := (3 * (m : ℝ) - disc m) / 2

variable {m q z : ℤ} {x : ℝ}

lemma disc_sq (hm : 0 < m) : disc m ^ 2 = 9 * (m : ℝ)^2 - 4 := by
  have h : (1 : ℝ) ≤ m := by exact_mod_cast (show (1 : ℤ) ≤ m by omega)
  exact Real.sq_sqrt (by nlinarith)

lemma disc_level {n : ℕ} (hn : 0 < n) : disc n = level n * n := by
  unfold disc level
  push_cast
  conv_rhs => rhs; rw [← Real.sqrt_sq (show (0 : ℝ) ≤ n by positivity)]
  rw [← Real.sqrt_mul' _ (sq_nonneg _)]
  congr 1
  field_simp

lemma level_pos {n : ℕ} (hn : 0 < n) : 0 < level n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  apply Real.sqrt_pos_of_pos
  have : 4 / (n : ℝ)^2 < 9 := (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
  linarith

lemma level_lt {n k : ℕ} (hn : 0 < n) (h : n < k) : level n < level k := by
  apply Real.sqrt_lt_sqrt
  · have := level_pos hn
    exact (Real.sqrt_pos.mp this).le
  · have he : (n : ℝ) < k := by exact_mod_cast h
    exact sub_lt_sub_left (div_lt_div_of_pos_left (by norm_num) (by positivity)
      (by gcongr)) _

lemma smallRoot_eq (hm : 0 < m) :
    smallRoot m ^ 2 - 3*m*smallRoot m + 1 = 0 := by
  unfold smallRoot
  linarith [disc_sq hm]

lemma smallRoot_bounds (hm : 0 < m) : 0 < smallRoot m ∧ smallRoot m < 1 := by
  have h : (1 : ℝ) ≤ m := by exact_mod_cast (show (1 : ℤ) ≤ m by omega)
  have hd : 0 ≤ disc m := Real.sqrt_nonneg _
  unfold smallRoot
  constructor <;> nlinarith [disc_sq hm]

def energy (m q z : ℤ) : ℤ := q^2 - 3*m*q*z + z^2

lemma factor (hm : 0 < m) (q z : ℤ) :
    (energy m q z : ℝ) = (smallRoot m*q-z)*(disc m*q+(smallRoot m*q-z)) := by
  unfold energy
  push_cast
  have hd : disc m = 3*m-2*smallRoot m := by unfold smallRoot; ring
  rw [hd]
  linear_combination (q : ℝ)^2 * smallRoot_eq hm

lemma Form.err (f : Form m x) (p q : ℤ) :
    smallRoot m*q-((f.u*q-m*p : ℤ) : ℝ) = m*((p : ℝ)-x*q) := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast f.triple.pos.ne'
  conv_rhs => rw [f.root]
  unfold smallRoot disc
  push_cast
  field_simp
  ring

lemma Form.lattice (f : Form m x) (p q : ℤ) :
    m ∣ f.r*(f.u*q-m*p)-f.s*q := by
  obtain ⟨k,hk⟩ := f.cong
  exact ⟨k*q-f.r*p, by linear_combination q*hk⟩

lemma Form.vector (f : Form m x) (he : m ∣ f.r*z-f.s*q) :
    ∃ p : ℤ, z = f.u*q-m*p := by
  have hd : m ∣ f.u*q-z := by
    apply f.triple.coprimes.2.2.dvd_of_dvd_mul_left
    obtain ⟨k,hk⟩ := f.cong
    obtain ⟨l,hl⟩ := he
    exact ⟨k*q-l, by linear_combination q*hk - hl⟩
  obtain ⟨p,hp⟩ := hd
  exact ⟨p, by linarith⟩

end Markoff

/-! Reduce arbitrary lattice vectors to the fundamental range, then descend the tree. -/

namespace Markoff

variable {r s m q z : ℤ}

def Small (r s m : ℤ) : Prop :=
  ∀ {q z : ℤ}, 0 < q → q < m → 0 < z → z < m → m ∣ r*z-s*q →
    m^2 ≤ 3*m*q*z-q^2-z^2

lemma Triple.change (_h : Triple r s m) (e : m ∣ r*z-s*q) : m ∣ s*q-r*z := by
  rw [← neg_sub]
  exact dvd_neg.mpr e

lemma Triple.fromParent (h : Triple r s m) (hr : r ≤ m) (hs : s ≤ m)
    (ih : Small (3*r*s-m) s r) (hq : 0 < q) (hqr : q < r)
    (hz : 0 < z) (hzm : z < m) (e : m ∣ r*z-s*q) :
    m^2 ≤ 3*m*q*z-q^2-z^2 := by
  have hp := h.pos
  have ha := h.left
  have hb := h.right
  obtain ⟨w, hw⟩ := e
  have hw0 : 0 < w := by
    have hw1 : -1 < w := by
      apply lt_of_mul_lt_mul_left _ hp.le
      nlinarith [h.bound hr hs, mul_pos ha hz]
    have hw2 : w ≠ 0 := by
      rintro rfl
      have hd : r ∣ q := h.coprimes.1.dvd_of_dvd_mul_left ⟨z, by linarith⟩
      exact (not_le_of_gt hqr) (Int.le_of_dvd hq hd)
    omega
  have hwr : w < r := by
    apply lt_of_mul_lt_mul_left _ hp.le
    nlinarith [mul_pos hb hq]
  have he : r ∣ (3*r*s-m)*w-s*q := ⟨3*s*w-z, by linarith⟩
  have hi := ih hq hqr hw0 hwr he
  have hle : s*w ≤ m*q := by nlinarith [h.bound hr hs]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
  have hn := mul_nonneg (sq_nonneg m) (sub_nonneg.mpr hi)
  have ht := mul_nonneg (show 0 ≤ 2*m*q by positivity) (sub_nonneg.mpr hle)
  linear_combination hn + ht - (3*m*r*q-r*z-s*q-m*w)*hw + q^2*h.eqn

lemma Triple.box (h : Triple r s m) (hr : r ≤ q) (hs : s ≤ z)
    (hqm : q < m) (hzm : z < m) : m^2 ≤ 3*m*q*z-q^2-z^2 := by
  have ha := h.left
  have hb := h.right
  have hp := h.pos
  have h1 : q+r ≤ 3*m*z := by nlinarith
  have h2 : z+s ≤ 3*m*r := by nlinarith
  nlinarith [h.eqn, mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr h1),
    mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr h2)]

lemma Triple.small (h : Triple r s m) : Small r s m := by
  induction hk : (r+s+m).toNat using Nat.strong_induction_on generalizing r s m with
  | h k ih =>
    intro q z hq hqm hz hzm e
    have ha := h.left
    have hb := h.right
    have hp := h.pos
    have aux : ∀ {a b n}, Triple a b n → a+b+n < r+s+m → Small a b n := by
      intro a b n t ht
      exact ih _ (show (a+b+n).toNat < k by omega) t rfl
    by_cases hmax : r ≤ m ∧ s ≤ m
    · obtain ⟨hr, hs⟩ := hmax
      have hd := h.drop hr hs (by omega)
      rcases lt_or_ge q r with hl | hl
      · exact h.fromParent hr hs (aux h.step.rot.flip (by omega)) hq hl hz hzm e
      rcases lt_or_ge z s with hu | hu
      · have t := h.flip
        have hf := t.drop hs hr (by omega)
        have hres := t.fromParent hs hr (aux t.step.rot.flip (by omega))
          hz hu hq hqm (h.change e)
        linarith
      exact h.box hl hu hqm hzm
    · rcases le_total s r with hs | hr
      · have hd := h.rot.drop hs (by omega) (by omega)
        obtain ⟨t, ht⟩ := h.other e
        exact aux h.rot.step.rot.rot.flip (by omega) hq hqm hz hzm ⟨t-3*s*q, by linarith⟩
      · have hd := h.rot.rot.drop (by omega) hr (by omega)
        obtain ⟨t, ht⟩ := h.other e
        exact aux h.rot.rot.step.rot.flip (by omega) hq hqm hz hzm ⟨3*r*z-t, by linarith⟩

end Markoff

namespace Markoff

variable {r s m q z : ℤ}

lemma Triple.inside (h : Triple r s m) (hq : 0 < q) (hq' : q < m) (hz : |z| < m)
    (e : m ∣ r*z-s*q) : m^2 ≤ |3*m*q*z-q^2-z^2| := by
  have := abs_lt.mp hz
  rcases lt_trichotomy z 0 with h₁ | h₁ | h₁
  · obtain ⟨k,hk⟩ := h.other e
    have he : m ∣ r*q-s*(-z) := ⟨k, by linarith⟩
    have hb := h.small (neg_pos.mpr h₁) (by omega) hq hq' he
    apply le_trans _ (neg_le_abs _)
    nlinarith [sq_nonneg q, sq_nonneg z]
  · subst z
    have hd : m ∣ q := h.coprimes.2.1.symm.dvd_of_dvd_mul_left (by simpa using e)
    exact (hq'.not_ge (Int.le_of_dvd hq hd)).elim
  · exact (h.small hq hq' h₁ (by omega) e).trans (le_abs_self _)

lemma Triple.minimum (h : Triple r s m) (hne : q ≠ 0 ∨ z ≠ 0)
    (e : m ∣ r*z-s*q) : m^2 ≤ |3*m*q*z-q^2-z^2| := by
  induction hk : q.natAbs + z.natAbs using Nat.strong_induction_on generalizing r s q z with
  | h k ih =>
    by_contra! bad
    have aux : ∀ {a b x y : ℤ}, Triple a b m → m ∣ a*y-b*x →
        |3*m*x*y-x^2-y^2| < m^2 → x.natAbs+y.natAbs = k →
        (x ≠ 0 ∨ y ≠ 0) → |x| ≤ |y| → False := by
      intro a b x y t he hb heq hne' hxy
      by_cases hy : |y| < m
      · have := abs_lt.mp (hxy.trans_lt hy)
        rcases lt_trichotomy x 0 with hx | hx | hx
        · obtain ⟨d, hd⟩ := he
          have hl := t.inside (neg_pos.mpr hx) (by omega) (show |-y| < m by simpa)
            ⟨-d, by linarith⟩
          rw [show 3*m*(-x)*(-y)-(-x)^2-(-y)^2 = 3*m*x*y-x^2-y^2 by ring] at hl
          exact hb.not_ge hl
        · subst x
          have hd : m ∣ y := t.coprimes.2.2.dvd_of_dvd_mul_left (by simpa using he)
          have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by rw [← Int.natCast_natAbs] at hy; omega)
          omega
        · exact hb.not_ge (t.inside hx (by omega) hy he)
      have hmp := h.pos
      have hmy : m^2 ≤ y^2 := by nlinarith [sq_abs y]
      have hsq : x^2 ≤ y^2 := by nlinarith [sq_abs x, sq_abs y, abs_nonneg x]
      obtain ⟨hlo,hhi⟩ := abs_lt.mp hb
      have hpos : 0 < 3*m*x*y := by nlinarith [sq_nonneg x]
      have hx : x ≠ 0 := by intro h0; simp [h0] at hpos
      have hlt : |3*m*x-y| < |y| := by
        by_contra! hge
        have hs : y^2 ≤ (3*m*x-y)^2 := by
          rw [← sq_abs y, ← sq_abs (3*m*x-y)]
          gcongr
        have hlow : 2*y^2 ≤ 3*m*x*y := by
          apply le_of_mul_le_mul_left _ hpos
          nlinarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg y)]
        have hu : 3*m*x*y < 3*y^2 := by linarith
        have hd : (m*x)^2 < y^2 := by
          apply lt_of_mul_lt_mul_right _ (sq_nonneg y)
          nlinarith only [mul_pos (sub_pos.mpr hu) (show 0 < 3*y^2+3*m*x*y by linarith)]
        have hg : m^2+x^2 ≤ (m*x)^2+1 := by
          nlinarith [mul_nonneg (show 0 ≤ m^2-1 by nlinarith) (show 0 ≤ x^2-1 by nlinarith)]
        omega
      rw [← Int.natCast_natAbs, ← Int.natCast_natAbs] at hlt
      obtain ⟨d, hd⟩ := t.other he
      have he' : m ∣ a*x-b*(3*m*x-y) := ⟨d-3*b*x, by linarith⟩
      have hl := ih _ (show (3*m*x-y).natAbs+x.natAbs < k by omega)
        t (by omega) he' rfl
      rw [show 3*m*(3*m*x-y)*x-(3*m*x-y)^2-x^2 = 3*m*x*y-x^2-y^2 by ring] at hl
      exact hb.not_ge hl
    rcases le_total |q| |z| with hq | hz
    · exact aux h e bad hk hne hq
    · have he := h.change e
      exact aux h.flip he (by rwa [show 3*m*z*q-z^2-q^2 = 3*m*q*z-q^2-z^2 by ring])
        (by omega) hne.symm hz

end Markoff

/-! The transformed error factors and the two orbits of opposite signs. -/

namespace Markoff
open OMA.S_mo_397754

structure Chart (x y : ℝ) where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  unit : |a*d-b*c| = 1
  nz : c*x+d ≠ 0
  act : y = (a*x+b)/(c*x+d)

variable {x y : ℝ} {m : ℤ}

lemma chart_of_equiv (h : Equivalent x y) : Nonempty (Chart x y) := by
  obtain ⟨a,b,c,d,e,h1,h2⟩ := h
  exact ⟨⟨a,b,c,d,e,h1,h2⟩⟩

noncomputable def val (y D K : ℝ) (p q : ℤ) : ℝ :=
  (p-y*q)*(D*q+K*(p-y*q))

namespace Chart
variable (g : Chart x y)

noncomputable def den : ℝ := g.c*x+g.d
def det : ℤ := g.a*g.d-g.b*g.c
def num (p q : ℤ) : ℤ := g.a*p+g.b*q
def bottom (p q : ℤ) : ℤ := g.c*p+g.d*q
noncomputable def coeff (m : ℤ) : ℝ := m*g.den^2-disc m*g.c*g.den

lemma det_sq : g.det^2 = 1 := by
  rw [← sq_abs, show |g.det| = 1 from g.unit, one_pow]

lemma onto (p q : ℤ) : ∃ a b, g.num a b = p ∧ g.bottom a b = q := by
  refine ⟨g.det*(g.d*p-g.b*q), g.det*(g.a*q-g.c*p), ?_, ?_⟩
  · have h := g.det_sq
    unfold num det at *
    linear_combination p*h
  · have h := g.det_sq
    unfold bottom det at *
    linear_combination q*h

lemma error (p q : ℤ) :
    (g.num p q : ℝ)-y*g.bottom p q = g.det*((p : ℝ)-x*q)/g.den := by
  conv_lhs => rhs; lhs; rw [g.act]
  have hn := g.nz
  unfold num bottom det den
  push_cast
  apply (eq_div_iff hn).mpr
  rw [sub_mul, mul_right_comm (_ / _) _ _, div_mul_cancel₀ _ hn]
  ring

lemma pull (f : Form m x) (p q : ℤ) :
    m * val y (disc m*g.det) (g.coeff m) (g.num p q) (g.bottom p q) =
    (energy m q (f.u*q-m*p) : ℝ) := by
  rw [factor f.triple.pos, f.err]
  unfold val coeff
  rw [g.error]
  have hd : (g.det : ℝ)^2 = 1 := by exact_mod_cast g.det_sq
  have hb : (g.bottom p q : ℝ) = g.den*q+g.c*((p : ℝ)-x*q) := by
    unfold bottom den
    push_cast
    ring
  rw [hb]
  have hn : g.den ≠ 0 := g.nz
  field_simp
  ring_nf
  simp only [hd]
  ring

lemma lower (f : Form m x) {p q : ℤ} (he : p ≠ 0 ∨ q ≠ 0) :
    (m : ℝ) ≤ |val y (disc m*g.det) (g.coeff m) p q| := by
  obtain ⟨a,b,rfl,rfl⟩ := g.onto p q
  have hm : (0 : ℝ) < m := by exact_mod_cast f.triple.pos
  have hne : b ≠ 0 ∨ f.u*b-m*a ≠ 0 := by
    by_contra! hh
    obtain ⟨rfl,ha⟩ := hh
    have : a = 0 := by simpa [f.triple.pos.ne'] using ha
    simp [this,num,bottom] at he
  have hh : m^2 ≤ |energy m b (f.u*b-m*a)| := by
    unfold energy
    rw [← abs_neg, show -(b^2-3*m*b*(f.u*b-m*a)+(f.u*b-m*a)^2) =
      3*m*b*(f.u*b-m*a)-b^2-(f.u*b-m*a)^2 by ring]
    exact f.triple.minimum hne (f.lattice a b)
  apply le_of_mul_le_mul_left _ hm
  conv_rhs => lhs; rw [← abs_of_pos hm]
  rw [← abs_mul, g.pull f, ← sq]
  exact_mod_cast hh

end Chart
end Markoff

namespace Markoff

variable {m : ℤ} {x y : ℝ}

lemma Form.iterate (f : Form m x) {q z : ℤ} (he : m ∣ f.r*z-f.s*q) (n : ℕ) :
    ∃ a b : ℤ, m ∣ f.r*b-f.s*a ∧ energy m a b = energy m q z ∧
      smallRoot m*a-b = smallRoot m^n*(smallRoot m*q-z) := by
  induction n with
  | zero => exact ⟨q,z,he,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨a,b,hab,hv,hp⟩ := ih
    obtain ⟨k,hk⟩ := f.triple.other hab
    refine ⟨3*m*a-b,a,⟨k-3*f.s*a, by linarith⟩, ?_, ?_⟩
    · rw [← hv]
      unfold energy
      ring
    · push_cast
      rw [pow_succ', mul_assoc (smallRoot m) (smallRoot m^n), ← hp]
      linear_combination -(a : ℝ) * smallRoot_eq f.triple.pos

lemma Chart.close (g : Chart x y) (f : Form m x) {q z : ℤ}
    (he : m ∣ f.r*z-f.s*q) {ε : ℝ} (hε : 0 < ε) :
    ∃ p' q' : ℤ, |(p' : ℝ)-y*q'| < ε ∧
      m * val y (disc m*g.det) (g.coeff m) p' q' = (energy m q z : ℝ) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast f.triple.pos
  have hd : 0 < |g.den| := abs_pos.mpr g.nz
  have hs := smallRoot_bounds f.triple.pos
  let e := |smallRoot m*q-z|
  have he0 : 0 ≤ e := abs_nonneg _
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one
    (show 0 < ε*|g.den| *m/(e+1) by positivity) hs.2
  obtain ⟨a,b,hab,hv,hp⟩ := f.iterate he n
  obtain ⟨p,rfl⟩ := f.vector hab
  refine ⟨g.num p a,g.bottom p a,?_,by rw [g.pull f,hv]⟩
  rw [g.error, abs_div, abs_mul, show |(g.det : ℝ)| = 1 by
    exact_mod_cast (show |g.det| = 1 from g.unit), one_mul, div_lt_iff₀ hd]
  apply lt_of_mul_lt_mul_right _ hm.le
  conv_lhs => rw [mul_comm, ← abs_of_pos hm, ← abs_mul, ← f.err, hp, abs_mul,
    abs_pow, abs_of_pos hs.1]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (show e ≤ e+1 by linarith)
    (pow_nonneg hs.1.le n)) ((lt_div_iff₀ (by positivity : 0 < e+1)).mp hn)

lemma Chart.signs (g : Chart x y) (f : Form m x) {ε : ℝ} (hε : 0 < ε)
    {s : ℝ} (hs : s = m ∨ s = -(m : ℝ)) :
    ∃ p q : ℤ, |(p : ℝ)-y*q| < ε ∧ val y (disc m*g.det) (g.coeff m) p q = s := by
  have hm : (0 : ℝ) < m := by exact_mod_cast f.triple.pos
  have seed : ∃ q z : ℤ, m ∣ f.r*z-f.s*q ∧ (energy m q z : ℝ) = m*s := by
    rcases hs with rfl | rfl
    · exact ⟨0,m,⟨f.r,by ring⟩,by simp [energy,sq]⟩
    · refine ⟨f.r,f.s,⟨0,by ring⟩,?_⟩
      have e : energy m f.r f.s = m*(-m) := by unfold energy; linarith [f.triple.eqn]
      exact_mod_cast e
  obtain ⟨q,z,he,hv⟩ := seed
  obtain ⟨p,b,hp,hb⟩ := g.close f he hε
  exact ⟨p,b,hp,mul_left_cancel₀ hm.ne' (hb.trans hv)⟩

end Markoff

/-! The exact strict threshold on each representative class. -/

namespace Markoff

def Often (y c : ℝ) : Prop :=
  Set.Infinite {q : ℕ | 0 < q ∧ ∃ p : ℤ,
    |y - (p : ℝ) / q| < 1 / (c * (q : ℝ)^2)}

variable {y c D K M : ℝ}

lemma quality (hc : 0 < c) (p : ℤ) {q : ℕ} (hq : 0 < q) :
    |y - (p : ℝ) / q| < 1 / (c * (q : ℝ)^2) ↔ |(p : ℝ)-y*q| *q < 1/c := by
  have h : (0 : ℝ) < q := by exact_mod_cast hq
  rw [abs_sub_comm, div_sub' h.ne', mul_comm (q : ℝ) y, abs_div, abs_of_pos h,
    div_lt_div_iff₀ h (by positivity), lt_div_iff₀ hc]
  simpa only [mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm,sq] using
    (mul_lt_mul_iff_left₀ h (b := |(p : ℝ)-y*q| *q*c) (c := 1))

lemma not_often (hc : 0 < c) (hd : |D| < M*c)
    (hmin : ∀ p q : ℤ, p ≠ 0 ∨ q ≠ 0 → M ≤ |val y D K p q|) :
    ¬ Often y c := by
  intro h
  have hgap : 0 < M-|D| /c := sub_pos.mpr ((div_lt_iff₀ hc).mpr hd)
  let δ := min 1 ((M-|D| /c)/(|K| +1))
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (1/c/δ)
  obtain ⟨q,⟨hq,p,hp⟩,hqn⟩ := Set.infinite_iff_exists_gt.mp h n
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have he := (quality hc p hq).mp hp
  let e := (p : ℝ)-y*q
  have hsmall : |e| < δ := by
    have hl : 1/c/δ < q := hn.trans (by exact_mod_cast hqn)
    apply lt_of_mul_lt_mul_right _ hq'.le
    exact he.trans (by simpa [mul_comm] using (div_lt_iff₀ hδ).mp hl)
  have he1 : |e| < 1 := hsmall.trans_le (min_le_left _ _)
  have he2 : |e| *(|K| +1) < M-|D| /c :=
    (lt_div_iff₀ (by positivity : 0 < |K| +1)).mp (hsmall.trans_le (min_le_right _ _))
  have hb := hmin p q (Or.inr (by omega))
  unfold val at hb
  push_cast at hb
  change M ≤ |e*(D*q+K*e)| at hb
  rw [mul_add, mul_left_comm e K, ← sq] at hb
  have hupper := hb.trans (abs_add_le _ _)
  rw [abs_mul, abs_mul, abs_of_pos hq', abs_mul, abs_pow] at hupper
  have hmain : |e| *(|D| *q) ≤ |D| /c := by
    rw [show |e| *(|D| *q) = |D| *(|e| *q) by ring, ← mul_one_div]
    exact mul_le_mul_of_nonneg_left he.le (abs_nonneg _)
  have herr : |K| *|e| ^2 < M-|D| /c := by
    have hl : |e| ^2 ≤ |e| := by nlinarith [abs_nonneg e]
    nlinarith [mul_le_mul_of_nonneg_left hl (abs_nonneg K), abs_nonneg e]
  linarith

lemma signed_bound {e v : ℝ} (hv : |v| = M) (hs : 0 < K*v)
    (he : e ≠ 0) (ht : |K| *|e| ^2 < M/2) :
    M/2 < |v-K*e^2| ∧ |v-K*e^2| < M := by
  have hp := sq_pos_of_ne_zero he
  rw [sq_abs] at ht
  rcases mul_pos_iff.mp hs with ⟨hk,hv'⟩ | ⟨hk,hv'⟩
  · rw [abs_of_pos hk] at ht
    rw [abs_of_pos hv'] at hv
    rw [abs_of_pos (show 0 < v-K*e^2 by linarith)]
    constructor <;> linarith [mul_pos hk hp]
  · rw [abs_of_neg hk] at ht
    rw [abs_of_neg hv'] at hv
    rw [abs_of_neg (show v-K*e^2 < 0 by linarith)]
    constructor <;> linarith [mul_neg_of_neg_of_pos hk hp]

end Markoff

namespace Markoff

variable {y c D K M : ℝ}

lemma Often.of_signed (hc : 0 < c)
    (h : ∀ n : ℕ, ∃ p q : ℤ, (n : ℝ) < |(q : ℝ)| ∧
      |(p : ℝ)-y*q| * |(q : ℝ)| < 1/c) : Often y c := by
  apply Set.infinite_iff_exists_gt.mpr
  intro n
  obtain ⟨p,q,hq,he⟩ := h n
  have ha : (q.natAbs : ℝ) = |(q : ℝ)| := by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [← ha] at hq he
  have hq' : n < q.natAbs := by exact_mod_cast hq
  have hpos : 0 < q.natAbs := by omega
  refine ⟨q.natAbs, ⟨hpos, ?_⟩, hq'⟩
  rcases le_total 0 (q : ℝ) with h0 | h0
  · refine ⟨p,(quality hc p hpos).mpr ?_⟩
    rw [ha, abs_of_nonneg h0] at he ⊢
    exact he
  · refine ⟨-p,(quality hc (-p) hpos).mpr ?_⟩
    rw [ha, abs_of_nonpos h0] at he ⊢
    rw [Int.cast_neg, mul_neg y, neg_sub_neg]
    simpa [abs_sub_comm] using he

lemma sharp (hM : 0 < M) (hc : 0 < c) (hd : M*c ≤ |D|) (hk : K ≠ 0)
    (hs : ∀ ε : ℝ, 0 < ε → ∀ s : ℝ, s = M ∨ s = -M →
      ∃ p q : ℤ, |(p : ℝ)-y*q| < ε ∧ val y D K p q = s) : Often y c := by
  apply Often.of_signed hc
  intro n
  obtain ⟨s,hs₁,hs₂,hs₃⟩ : ∃ s : ℝ, (s = M ∨ s = -M) ∧ |s| = M ∧ 0 < K*s := by
    rcases lt_or_gt_of_ne hk with hl | hl
    · exact ⟨-M,Or.inr rfl,by simp [hM.le],mul_pos_of_neg_of_neg hl (by linarith)⟩
    · exact ⟨M,Or.inl rfl,abs_of_pos hM,mul_pos hl hM⟩
  let B := |K| + |D| * n + 1
  have hb : 0 < B := by unfold B; positivity
  obtain ⟨p,q,he,hv⟩ := hs (min 1 (M/2/B)) (by positivity) s hs₁
  let e := (p : ℝ)-y*q
  have h0 : e ≠ 0 := by
    intro hz
    change e*(D*q+K*e) = s at hv
    rw [hz,zero_mul] at hv
    rw [← hv,abs_zero] at hs₂
    linarith
  have he1 : |e| < 1 := he.trans_le (min_le_left _ _)
  have he2 : |e| * B < M/2 := (lt_div_iff₀ hb).mp (he.trans_le (min_le_right _ _))
  have hk' : |K| * |e| ^2 < M/2 := by
    have hl : |e| ^2 ≤ |e| := by nlinarith [abs_nonneg e]
    have hb' : |K| ≤ B := by unfold B; linarith [mul_nonneg (abs_nonneg D) (Nat.cast_nonneg (α := ℝ) n)]
    exact lt_of_le_of_lt (by rw [mul_comm]; exact mul_le_mul hl hb' (abs_nonneg _) (abs_nonneg _)) he2
  have hv' : s-K*e^2 = e*(D*q) := by
    change e*(D*q+K*e) = s at hv
    rw [← hv]
    ring
  have hbounds := signed_bound hs₂ hs₃ h0 hk'
  rw [hv',abs_mul,abs_mul] at hbounds
  refine ⟨p,q,?_,?_⟩
  · by_contra! h
    have hi : |D| * |(q : ℝ)| ≤ B := by
      unfold B
      linarith [mul_le_mul_of_nonneg_left h (abs_nonneg D), abs_nonneg K]
    exact hbounds.1.not_ge ((mul_le_mul_of_nonneg_left hi (abs_nonneg _)).trans he2.le)
  · apply (lt_div_iff₀ hc).mpr
    apply lt_of_mul_lt_mul_left _ hM.le
    change M*(|e| * |(q : ℝ)| *c) < M*1
    nlinarith only [mul_le_mul_of_nonneg_right hd
      (mul_nonneg (abs_nonneg e) (abs_nonneg (q : ℝ))), hbounds.2]

end Markoff

namespace Markoff
open OMA.S_mo_397754

variable {x y : ℝ} {m n : ℕ}

theorem representative_iff (hr : IsRepresentative n x) (hg : Equivalent x y)
    (hm : 0 < m) : Often y (level m) ↔ m ≤ n := by
  obtain ⟨f⟩ := ofRep hr
  obtain ⟨g⟩ := chart_of_equiv hg
  have hn : 0 < n := by exact_mod_cast f.triple.pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : |disc n*g.det| = (n : ℝ)*level n := by
    rw [abs_mul, show |(g.det : ℝ)| = 1 by exact_mod_cast (show |g.det| = 1 from g.unit),
        disc_level hn, abs_of_pos (mul_pos (level_pos hn) hn'), mul_one, mul_comm]
  have hl : ∀ p q : ℤ, p ≠ 0 ∨ q ≠ 0 →
      (n : ℝ) ≤ |val y (disc n*g.det) (g.coeff n) p q| := by
    intro p q he
    simpa only [Int.cast_natCast] using g.lower f he
  constructor
  · intro h
    by_contra! hlt
    exact not_often (level_pos hm) (hd.trans_lt (mul_lt_mul_of_pos_left
      (level_lt hn hlt) hn')) hl h
  · intro h
    have hkn : g.coeff n ≠ 0 := by
      intro he
      have ha := hl 1 0 (by simp)
      simp [val,he] at ha
      omega
    have hc : level m ≤ level n := by
      rcases h.eq_or_lt with he | he
      · exact le_of_eq (congrArg level he)
      · exact (level_lt hm he).le
    apply sharp hn' (level_pos hm) ((mul_le_mul_of_nonneg_left hc hn'.le).trans hd.ge) hkn
    intro ε hε s hs
    exact g.signs f hε (by simpa only [Int.cast_natCast] using hs)

theorem forward (hm : 0 < m) (h : Often y (level m)) :
    ¬ ∃ n : ℕ, n < m ∧ ∃ x : ℝ, IsRepresentative n x ∧ Equivalent x y := by
  rintro ⟨n,hlt,x,hr,hg⟩
  exact hlt.not_ge ((representative_iff hr hg hm).mp h)

theorem boundary (hr : IsRepresentative m x) (hg : Equivalent x y) : Often y (level m) := by
  obtain ⟨f⟩ := ofRep hr
  exact (representative_iff hr hg (by exact_mod_cast f.triple.pos : 0 < m)).mpr le_rfl

end Markoff

/-! Classify a limiting pair by nested intervals with integral endpoints in homogeneous coordinates. -/

namespace Markoff

structure Node (a r u m b s : ℤ) : Prop where
  triple : Triple r s m
  hr : r ≤ m
  hs : s ≤ m
  left : u*r-a*m = s
  right : b*m-u*s = r

variable {a r u m b s : ℤ}

lemma Node.flip (t : Node a r u m b s) : Node (-b) s (-u) m (-a) r :=
  ⟨t.triple.flip,t.hs,t.hr,by linarith [t.right],by linarith [t.left]⟩

lemma Node.grows (t : Node a r u m b s) : m < 3*r*m-s := by
  have := t.triple.left
  have := t.triple.pos
  nlinarith [t.hs]

lemma Node.child (t : Node a r u m b s) : Node a r (3*r*u-b) (3*r*m-s) u m := by
  refine ⟨t.triple.rot.rot.flip.step,t.hr.trans t.grows.le,t.grows.le,?_,by linarith [t.right]⟩
  apply mul_left_cancel₀ t.triple.pos.ne'
  linear_combination (3*r*m-s)*t.left - r*t.right - t.triple.eqn

lemma Node.gap (t : Node a r u m b s) :
    let d := (u : ℝ)/m-(a : ℝ)/r
    0 < d ∧ d ≤ 1 ∧ d*(3-d) = 1/(r : ℝ)^2 + 1/(m : ℝ)^2 := by
  have hr : (0 : ℝ) < r := by exact_mod_cast t.triple.left
  have hm : (0 : ℝ) < m := by exact_mod_cast t.triple.pos
  have hs : (0 : ℝ) < s := by exact_mod_cast t.triple.right
  have h1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r from t.triple.left)
  have h2 : (s : ℝ) ≤ m := by exact_mod_cast t.hs
  have he : (u : ℝ)*r-a*m = s := by exact_mod_cast t.left
  have hd : (u : ℝ)/m-(a : ℝ)/r = s/((m : ℝ)*r) := by
    field_simp
    linarith
  dsimp
  rw [hd]
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by nlinarith), ?_⟩
  have ht : (r : ℝ)^2+s^2+m^2 = 3*r*s*m := by exact_mod_cast t.triple.eqn
  field_simp
  linarith

def Safe (v w : ℝ) : Prop :=
  ∀ (a r : ℤ), 0 < r →
    1/(r : ℝ)^2 ≤ |(v-a/r)*(3-(w-a/r))| ∧
    1/(r : ℝ)^2 ≤ |(a/r-w)*(3-(a/r-v))|

variable {v w : ℝ}

lemma Safe.flip (h : Safe v w) : Safe (-w) (-v) := by
  intro k n hn
  obtain ⟨hl,hr⟩ := h (-k) n hn
  rw [Int.cast_neg,neg_div] at hl hr
  constructor
  · convert hr using 2
    ring_nf
  · convert hl using 2
    ring_nf

lemma Safe.ne (h : Safe v w) (hm : 0 < m) : v ≠ (u : ℝ)/m ∧ w ≠ (u : ℝ)/m := by
  have hp : 0 < 1/(m : ℝ)^2 := by positivity
  obtain ⟨hl,hr⟩ := h u m hm
  constructor
  · intro e
    rw [e,sub_self,zero_mul,abs_zero] at hl
    exact hp.not_ge hl
  · intro e
    rw [e,sub_self,zero_mul,abs_zero] at hr
    exact hp.not_ge hr

lemma Node.narrow (t : Node a r u m b s) (h : Safe v w) (hv : (a : ℝ)/r < v)
    (hvw : v < w) (hw : w < (u : ℝ)/m) : w-v < 1/(m : ℝ)^2 := by
  obtain ⟨_,hd,he⟩ := t.gap
  have hl := (h a r t.triple.left).1
  rw [abs_of_pos (mul_pos (sub_pos.mpr hv) (by linarith : 0 < 3-(w-a/r)))] at hl
  nlinarith [mul_nonneg (show 0 ≤ (u : ℝ)/m-v by linarith)
      (show 0 ≤ 2-((u : ℝ)/m-a/r)-(v-a/r) by linarith),
    mul_nonneg (sub_nonneg.mpr hv.le) (sub_nonneg.mpr hvw.le)]

lemma Node.touch (t : Node a r u m b s) (h : Safe v w)
    (hv : (a : ℝ)/r < v) (hl : v < (u : ℝ)/m) (_hw : (u : ℝ)/m < w)
    (hr : w < (b : ℝ)/s) (ho : (u : ℝ)/m-v ≤ w-u/m) :
    (u : ℝ)/m-v = w-u/m ∧ ((u : ℝ)/m-v)*(3-(w-u/m)) = 1/(m : ℝ)^2 := by
  obtain ⟨hd,hd1,he⟩ := t.gap
  have hd2 := t.flip.gap.2.1
  rw [Int.cast_neg,Int.cast_neg,neg_div,neg_div] at hd2
  have ha := (h a r t.triple.left).1
  rw [abs_of_pos (mul_pos (sub_pos.mpr hv) (by linarith : 0 < 3-(w-a/r)))] at ha
  have hu := (h u m t.triple.pos).1
  rw [abs_of_neg (mul_neg_of_neg_of_pos (sub_neg.mpr hl)
    (by linarith : 0 < 3-(w-u/m)))] at hu
  constructor
  · by_contra hn
    nlinarith [mul_pos hd (sub_pos.mpr (lt_of_le_of_ne ho hn))]
  · nlinarith [mul_nonneg hd.le (sub_nonneg.mpr ho)]

end Markoff

namespace Markoff

variable {a r u m b s : ℤ} {v w : ℝ}

lemma Node.split (t : Node a r u m b s) (h : Safe v w) (hv : (a : ℝ)/r < v)
    (hw : w < (b : ℝ)/s) (hvw : v < w) :
    ∃ a r u m b s : ℤ, Node a r u m b s ∧ (a : ℝ)/r < v ∧
      v < (u : ℝ)/m ∧ (u : ℝ)/m < w ∧ w < (b : ℝ)/s := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1/(w-v))
  induction hk : ((N : ℤ)+1-m).toNat using Nat.strong_induction_on
      generalizing a r u m b s with
  | h k ih =>
    have bound : w-v < 1/(m : ℝ)^2 → m < N := by
      intro hn
      have hm : (0 : ℝ) < m := by exact_mod_cast t.triple.pos
      have hu := (lt_div_iff₀ (by positivity : 0 < (m : ℝ)^2)).mp hn
      have hb := (div_lt_iff₀ (sub_pos.mpr hvw)).mp hN
      have hd : (m : ℝ)^2 < N := by
        apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr hvw.le)
        linarith
      have ht : m^2 < (N : ℤ) := by exact_mod_cast hd
      nlinarith [t.triple.pos]
    rcases (h.ne (u := u) t.triple.pos).1.lt_or_gt with hl | hl
    · rcases (h.ne (u := u) t.triple.pos).2.lt_or_gt with hr | hr
      · have := bound (t.narrow h hv hvw hr)
        have := t.grows
        exact ih _ (show ((N : ℤ)+1-(3*r*m-s)).toNat < k by omega)
          t.child hv hr rfl
      · exact ⟨a,r,u,m,b,s,t,hv,hl,hr,hw⟩
    · have hn := t.flip.narrow h.flip (by rw [Int.cast_neg,neg_div]; linarith)
        (by linarith) (by rw [Int.cast_neg,neg_div]; linarith)
      have := bound (by linarith)
      have := t.flip.grows
      have ht := t.flip.child.flip
      rw [neg_neg,neg_neg] at ht
      exact ih _ (show ((N : ℤ)+1-(3*s*m-r)).toNat < k by omega)
        ht hl hw rfl

lemma Safe.center (h : Safe v w) (hv : 0 ≤ v) (hv1 : v ≤ 1) (hvw : v < w)
    (hl : 1 ≤ 3+v-w) :
    ∃ a r u m b s : ℤ, Node a r u m b s ∧
      v = (u : ℝ)/m-smallRoot m/m ∧ w = (u : ℝ)/m+smallRoot m/m ∧
      3+v-w = disc m/m := by
  have h0 := (h 0 1 (by decide)).1
  norm_num at h0
  rw [abs_of_nonneg hv, abs_of_nonneg (show 0 ≤ 3-w by linarith)] at h0
  have hv0 : 0 < v := by nlinarith
  have hw : w < 2 := by
    have ht := (h.ne (u := 2) (m := 1) (by decide)).2
    norm_num at ht
    apply lt_of_le_of_ne _ ht
    by_contra! hh
    nlinarith [mul_pos hv0 (sub_pos.mpr hh)]
  have t0 : Node 0 1 1 1 2 1 := by
    constructor
    · constructor <;> decide
    all_goals decide
  obtain ⟨a,r,u,m,b,s,t,ha,hl',hr',hb⟩ :=
    t0.split h (by simpa using hv0) (by simpa using hw) hvw
  have both : (u : ℝ)/m-v = w-u/m ∧ ((u : ℝ)/m-v)*(3-(w-u/m)) = 1/(m : ℝ)^2 := by
    rcases le_total ((u : ℝ)/m-v) (w-u/m) with ho | ho
    · exact t.touch h ha hl' hr' hb ho
    · have ht := t.flip.touch h.flip
        (by rw [Int.cast_neg,neg_div]; linarith) (by rw [Int.cast_neg,neg_div]; linarith)
        (by rw [Int.cast_neg,neg_div]; linarith) (by rw [Int.cast_neg,neg_div]; linarith)
        (by rw [Int.cast_neg,neg_div]; linarith)
      simp only [Int.cast_neg,neg_div] at ht
      constructor <;> nlinarith [ht.1,ht.2]
  have hm : (0 : ℝ) < m := by exact_mod_cast t.triple.pos
  have hb' := both.2
  field_simp at hb'
  have hq : ((3+v-w)*m)^2 = (disc m)^2 := by
    rw [disc_sq t.triple.pos]
    have hh := congrArg (fun z : ℝ => z*(m : ℝ)) both.1
    field_simp at hh
    linear_combination -4*hb' + (6*m+2*u-v*m-w*m)*hh
  have hd : 3+v-w = disc m/m := by
    apply (eq_div_iff hm.ne').mpr
    have hh : 0 ≤ (3+v-w)*m := mul_nonneg (by linarith) hm.le
    nlinarith [show 0 ≤ disc m from Real.sqrt_nonneg _]
  refine ⟨a,r,u,m,b,s,t,?_,?_,hd⟩
  all_goals
    unfold smallRoot
    have h1 := both.1
    field_simp at h1 hd ⊢
    linarith

end Markoff

/-! Relate either orientation of a marked interval to the least positive residue. -/

namespace Markoff
open OMA.S_mo_397754

lemma compose {x y z : ℝ} (h : Equivalent x y) (g : Equivalent y z) : Equivalent x z := by
  obtain ⟨a,b,c,d,h₁,h₂,rfl⟩ := h
  obtain ⟨e,f,g,k,h₃,h₄,rfl⟩ := g
  refine ⟨e*a+f*c,e*b+f*d,g*a+k*c,g*b+k*d,?_,?_,?_⟩
  · rw [show (e*a+f*c)*(g*b+k*d)-(e*b+f*d)*(g*a+k*c) =
      (a*d-b*c)*(e*k-f*g) by ring,abs_mul,h₁,h₃,one_mul]
  · push_cast
    convert mul_ne_zero h₄ h₂ using 1
    conv_rhs => rw [add_mul,mul_assoc,div_mul_cancel₀ _ h₂]
    ring
  · push_cast
    rw [← mul_div_mul_right _ _ h₂,add_mul,add_mul,mul_assoc,mul_assoc,
      div_mul_cancel₀ _ h₂]
    congr 1 <;> ring

lemma translate (x : ℝ) (k : ℤ) : Equivalent x (x+k) :=
  ⟨1,k,0,1,by simp,by simp,by simp⟩

noncomputable def rootAt (m u : ℤ) : ℝ := (u-smallRoot m)/m

variable {a r u m b s : ℤ}

lemma Node.form (t : Node a r u m b s) : Nonempty (Form m (rootAt m u)) := by
  refine ⟨⟨r,s,u,t.triple,⟨a,by linarith [t.left]⟩,?_⟩⟩
  have hp : (0 : ℝ) < m := by exact_mod_cast t.triple.pos
  unfold rootAt smallRoot disc
  field_simp
  ring

lemma Node.mirror (t : Node a r u m b s) : Equivalent (rootAt m u) (rootAt m (-u)) := by
  have hr : (0 : ℝ) < r := by exact_mod_cast t.triple.left
  have hm : (0 : ℝ) < m := by exact_mod_cast t.triple.pos
  have hd : r ∣ a^2+1 := by
    apply (t.triple.coprimes.2.2.symm.mul_right t.triple.coprimes.2.2.symm).dvd_of_dvd_mul_left
    refine ⟨r*u^2-2*u*s+3*s*m-r,?_⟩
    linear_combination -(a*m+u*r-s)*t.left + t.triple.eqn
  obtain ⟨k,hk⟩ := hd
  have ht : (r : ℝ)^2+s^2+m^2 = 3*r*s*m := by exact_mod_cast t.triple.eqn
  have hu : (u : ℝ)*r-a*m = s := by exact_mod_cast t.left
  have hk' : (a : ℝ)^2+1 = r*k := by exact_mod_cast hk
  let x := rootAt m u
  let y := rootAt m (-u)
  have hprod : (r*x-a)*(r*(-y-3)-a) = -1 := by
    unfold x y rootAt
    push_cast
    field_simp
    linear_combination (u*r-a*m+s-3*r*m)*hu + ht - (r : ℝ)^2*smallRoot_eq t.triple.pos
  have hne : r*x-a ≠ 0 := left_ne_zero_of_mul (hprod.trans_ne (by norm_num))
  refine ⟨-a-3*r,k+3*a,r,-a,?_,?_,?_⟩
  · rw [show (-a-3*r)*(-a)-(k+3*a)*r = -1 by linarith, abs_neg, abs_one]
  · simpa [sub_eq_add_neg] using hne
  · push_cast
    apply (eq_div_iff (show r*x + - (a : ℝ) ≠ 0 by simpa [sub_eq_add_neg] using hne)).mpr
    apply mul_left_cancel₀ hr.ne'
    change (r : ℝ)*(y*(r*x + - (a : ℝ))) = _
    unfold x y at *
    linarith

lemma move {v : ℤ} (hm : 0 < m) (h : m ∣ v-u) : Equivalent (rootAt m u) (rootAt m v) := by
  obtain ⟨k,hk⟩ := h
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  have he : (v : ℝ)-u = m*k := by exact_mod_cast hk
  have : rootAt m v = rootAt m u + k := by
    unfold rootAt
    field_simp
    linarith
  rw [this]
  exact translate _ _

end Markoff

namespace Markoff
open OMA.S_mo_397754

variable {a r u m b s : ℤ}

lemma Node.sorted (t : Node a r u m b s) (hrs : r ≤ s) :
    ∃ x : ℝ, IsRepresentative m.toNat x ∧ Equivalent x (rootAt m u) ∧
      Equivalent x (rootAt m (-u)) := by
  have hr := t.triple.left
  have hs := t.triple.right
  have hm := t.triple.pos
  have htr : IsOrderedMarkoffTriple r.toNat s.toNat m.toNat := by
    refine ⟨by omega,by omega,by have := t.hs; omega,?_⟩
    apply Int.ofNat_inj.mp
    push_cast
    rw [Int.toNat_of_nonneg hr.le,Int.toNat_of_nonneg hs.le,Int.toNat_of_nonneg hm.le]
    exact t.triple.eqn
  let P := fun k : ℕ => 0 < k ∧
    (Nat.ModEq m.toNat (k*s.toNat) r.toNat ∨ m.toNat ∣ k*s.toNat+r.toNat)
  have hex : ∃ k, P k := by
    have hh := Int.emod_nonneg u hm.ne'
    refine ⟨(u%m+m).toNat,by omega,Or.inr ?_⟩
    apply Int.ofNat_dvd.mp
    push_cast
    rw [Int.toNat_of_nonneg hr.le,Int.toNat_of_nonneg hs.le,Int.toNat_of_nonneg hm.le,
      Int.toNat_of_nonneg (show 0 ≤ u%m+m by omega)]
    rw [Int.emod_def]
    exact ⟨b+s-s*(u/m),by linarith [t.right]⟩
  classical
  let k := Nat.find hex
  have hk : P k := Nat.find_spec hex
  refine ⟨rootAt m k,⟨r.toNat,s.toNat,k,htr,⟨hk,fun _ he => Nat.find_min' hex he⟩,?_⟩,?_⟩
  · unfold rootAt smallRoot disc
    rw [← Int.cast_natCast (R := ℝ) m.toNat,Int.toNat_of_nonneg hm.le]
    push_cast
    field_simp
    ring
  · rcases hk.2 with hd | hd
    · have he := (Int.natCast_modEq_iff.mpr hd).dvd
      push_cast at he
      rw [Int.toNat_of_nonneg hr.le,Int.toNat_of_nonneg hs.le,Int.toNat_of_nonneg hm.le] at he
      obtain ⟨z,hz⟩ := he
      have hh : m ∣ -u-k := t.triple.coprimes.2.1.symm.dvd_of_dvd_mul_right
        ⟨z-b, by linarith [t.right]⟩
      have h := move hm hh
      have h' := t.flip.mirror
      rw [neg_neg] at h'
      exact ⟨compose h h',h⟩
    · have he := Int.ofNat_dvd.mpr hd
      push_cast at he
      rw [Int.toNat_of_nonneg hr.le,Int.toNat_of_nonneg hs.le,Int.toNat_of_nonneg hm.le] at he
      obtain ⟨z,hz⟩ := he
      have hh : m ∣ u-k := t.triple.coprimes.2.1.symm.dvd_of_dvd_mul_right
        ⟨b-z, by linarith [t.right]⟩
      have h := move hm hh
      exact ⟨h,compose h t.mirror⟩

lemma Node.rep (t : Node a r u m b s) :
    ∃ x : ℝ, IsRepresentative m.toNat x ∧ Equivalent x (rootAt m (-u)) := by
  rcases le_total r s with h | h
  · obtain ⟨x,hx,_,he⟩ := t.sorted h
    exact ⟨x,hx,he⟩
  · obtain ⟨x,hx,he,_⟩ := t.flip.sorted h
    exact ⟨x,hx,he⟩

end Markoff

/-! Choose primitive approximations arbitrarily close to the lower limit. -/

namespace Markoff

def Lower (y B : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ p q : ℤ, 0 < |(p : ℝ)-y*q| → |(p : ℝ)-y*q| < δ →
    B ≤ |(p : ℝ)-y*q| * |(q : ℝ)|

variable {y c B : ℝ}

lemma small_error (hy : Irrational y) (N : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p q : ℤ, 0 < |(p : ℝ)-y*q| → |(p : ℝ)-y*q| < δ →
      (N : ℝ) < |(q : ℝ)| := by
  induction N with
  | zero =>
    refine ⟨1,one_pos,?_⟩
    intro p q hp he
    simp only [Nat.cast_zero,abs_pos,Int.cast_ne_zero]
    rintro rfl
    simp only [Int.cast_zero,mul_zero,sub_zero] at he hp
    have : |p| < 1 := by exact_mod_cast he
    have := abs_lt.mp this
    rw [show p = 0 by omega] at hp
    simp at hp
  | succ n ih =>
    obtain ⟨δ,hδ,h⟩ := ih
    let a : ℝ := y*(n.succ : ℝ)
    have ha : 0 < |a-round a| := abs_pos.mpr (sub_ne_zero.mpr
      ((hy.mul_natCast (Nat.succ_ne_zero n)).ne_int _))
    refine ⟨min δ |a-round a|,lt_min hδ ha,?_⟩
    intro p q hp he
    have hl := h p q hp (lt_min_iff.mp he).1
    have hu := (lt_min_iff.mp he).2
    by_contra! hq
    have hl' : (n : ℤ) < |q| := by exact_mod_cast hl
    have hq' : |q| ≤ (n.succ : ℤ) := by exact_mod_cast hq
    have hh := le_abs_self q
    have hh' := neg_le_abs q
    rcases le_total 0 q with h0 | h0
    · rw [abs_of_nonneg h0] at hl'
      rw [show q = (n.succ : ℤ) by omega,Int.cast_natCast,abs_sub_comm] at hu
      exact hu.not_ge (round_le a p)
    · rw [abs_of_nonpos h0] at hl'
      rw [show q = -(n.succ : ℤ) by omega,Int.cast_neg,Int.cast_natCast,mul_neg,sub_neg_eq_add,
        add_comm] at hu
      have hb := round_le a (-p)
      rw [Int.cast_neg,sub_neg_eq_add] at hb
      exact hu.not_ge hb

lemma lower_of_failure (hy : Irrational y) (hc : 0 < c) (hf : ¬ Often y c) :
    Lower y (1/c) := by
  by_contra hn
  unfold Lower at hn
  push Not at hn
  apply hf
  apply Often.of_signed hc
  intro n
  obtain ⟨δ,hδ,h⟩ := small_error hy n
  obtain ⟨p,q,hp,he,hb⟩ := hn δ hδ
  exact ⟨p,q,h p q hp he,hb⟩

lemma Lower.le_one (h : Lower y B) (hy : Irrational y) : B ≤ 1 := by
  obtain ⟨δ,hδ,he⟩ := h
  obtain ⟨n,hn⟩ := exists_nat_gt (1/δ)
  have hn0 : 0 < n := by exact_mod_cast lt_trans (show (0 : ℝ) < 1/δ by positivity) hn
  obtain ⟨p,q,hq,hqn,hp⟩ := Real.exists_int_int_abs_mul_sub_le y hn0
  rw [mul_comm,abs_sub_comm] at hp
  have ht : 0 < |(p : ℝ)-y*q| := abs_pos.mpr
    (sub_ne_zero.mpr ((hy.mul_intCast hq.ne').ne_int p).symm)
  have hsmall : 1/((n : ℝ)+1) < δ := by
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith [(div_lt_iff₀ hδ).mp hn]
  have hb := he p q ht (hp.trans_lt hsmall)
  rw [abs_of_pos (by exact_mod_cast hq : (0 : ℝ) < q)] at hb
  have hl : (q : ℝ) ≤ n := by exact_mod_cast hqn
  nlinarith [(le_div_iff₀ (by positivity : 0 < (n : ℝ)+1)).mp hp]

lemma extremal (hy : Irrational y) (hc : 0 < c) (hf : ¬ Often y c) :
    ∃ B : ℝ, 1/c ≤ B ∧ B ≤ 1 ∧
      (∀ b < B, Lower y b) ∧ (∀ b > B, ¬ Lower y b) := by
  let S := {b : ℝ | Lower y b}
  have h : 1/c ∈ S := lower_of_failure hy hc hf
  have hl : ∀ b ∈ S, b ≤ 1 := fun b hb => Lower.le_one hb hy
  have hb : BddAbove S := ⟨1,hl⟩
  refine ⟨sSup S,le_csSup hb h,csSup_le ⟨_,h⟩ hl,?_,?_⟩
  · intro b hlt
    obtain ⟨b',hm,hh⟩ := exists_lt_of_lt_csSup ⟨_,h⟩ hlt
    obtain ⟨δ,hδ,he⟩ := (show Lower y b' from hm)
    exact ⟨δ,hδ,fun p q hp hq => hh.le.trans (he p q hp hq)⟩
  · intro b hgt hm
    exact hgt.not_ge (le_csSup hb hm)

end Markoff

namespace Markoff

variable {y B : ℝ}

lemma primitive {p q : ℤ} {δ : ℝ} (hB : 0 < B)
    (hl : ∀ a b : ℤ, 0 < |(a : ℝ)-y*b| → |(a : ℝ)-y*b| < δ →
      B/2 ≤ |(a : ℝ)-y*b| * |(b : ℝ)|)
    (hq : 0 < q) (hp : 0 < |(p : ℝ)-y*q|) (he : |(p : ℝ)-y*q| < δ)
    (hb : |(p : ℝ)-y*q| * q < 2*B) : IsCoprime p q := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  by_contra hn
  let g : ℕ := Int.gcd p q
  obtain ⟨a,ha⟩ := (show (g : ℤ) ∣ p from Int.gcd_dvd_left ..)
  obtain ⟨b,hb'⟩ := (show (g : ℤ) ∣ q from Int.gcd_dvd_right ..)
  have hg : g ≠ 0 := by
    intro hz
    rw [hz,Nat.cast_zero,zero_mul] at hb'
    omega
  have h2 : (2 : ℝ) ≤ g := by
    have : g ≠ 1 := hn
    exact_mod_cast (show 2 ≤ g by omega)
  have hd : |(p : ℝ)-y*q| = g*|(a : ℝ)-y*b| := by
    rw [ha,hb']
    push_cast
    rw [show (g : ℝ)*a-y*(g*b) = g*(a-y*b) by ring,abs_mul,Nat.abs_cast]
  rw [hd] at hp he hb
  have h0 := pos_of_mul_pos_right hp (Nat.cast_nonneg g)
  have hh := hl a b h0 (by nlinarith)
  have hq' : |(q : ℝ)| = g*|(b : ℝ)| := by
    rw [hb',Int.cast_mul,Int.cast_natCast,abs_mul,Nat.abs_cast]
  rw [abs_of_pos (by exact_mod_cast hq : (0 : ℝ) < q)] at hq'
  rw [hq'] at hb
  nlinarith only [hb,hB,mul_le_mul_of_nonneg_left hh (sq_nonneg (g : ℝ)),
    mul_le_mul_of_nonneg_right (show 4 ≤ (g : ℝ)^2 by nlinarith) hB.le]

lemma near (hy : Irrational y) (hB : 0 < B) (hl : ∀ b < B, Lower y b)
    (hu : ∀ b > B, ¬ Lower y b) {ε : ℝ} (hε : 0 < ε) :
    ∃ p q : ℤ, 0 < q ∧ IsCoprime p q ∧ 0 < |(p : ℝ)-y*q| ∧
      |(p : ℝ)-y*q| < ε ∧ |(|(p : ℝ)-y*q| * q)-B| < ε := by
  obtain ⟨δ,hδ,hd⟩ := hl (B/2) (by linarith)
  obtain ⟨η,hη,he⟩ := hl (B-ε/2) (by linarith)
  obtain ⟨θ,hθ,ht⟩ := small_error hy 0
  have hn := hu (min (B+ε) (2*B)) (lt_min (by linarith) (by linarith))
  unfold Lower at hn
  push Not at hn
  obtain ⟨a,b,h0,h1,h2⟩ := hn (min δ (min ε (min η θ))) (by positivity)
  simp only [lt_min_iff] at h1 h2
  have hz := ht a b h0 h1.2.2.2
  have hl' := he a b h0 h1.2.2.1
  obtain ⟨p,q,hq,hp,hb⟩ : ∃ p q : ℤ, 0 < q ∧ |(p : ℝ)-y*q| = |(a : ℝ)-y*b| ∧
      (q : ℝ) = |(b : ℝ)| := by
    have : b ≠ 0 := by simpa using hz
    rcases lt_or_gt_of_ne this with hb | hb
    · refine ⟨-a,-b,by omega,?_,?_⟩
      · rw [Int.cast_neg,Int.cast_neg,mul_neg,neg_sub_neg,abs_sub_comm]
      · rw [Int.cast_neg,abs_of_neg (by exact_mod_cast hb : (b : ℝ) < 0)]
    · exact ⟨a,b,hb,rfl,(abs_of_pos (by exact_mod_cast hb : (0 : ℝ) < b)).symm⟩
  refine ⟨p,q,hq,primitive hB hd hq (by rwa [hp]) (by rw [hp]; exact h1.1)
    (by rw [hp,hb]; exact h2.2),?_⟩
  rw [hp,hb]
  exact ⟨h0,h1.2.1,abs_lt.mpr ⟨by linarith,by linarith [h2.1]⟩⟩

end Markoff

/-! Complete a primitive vector to a basis and take a subsequential limit. -/

namespace Markoff
open OMA.S_mo_397754

structure Frame (y E B v : ℝ) : Prop where
  pos : 0 < E
  bound : 0 < B
  range : v ∈ Set.Icc (0 : ℝ) 1
  equiv : Equivalent (1/B-v) y
  transfer : ∀ p q : ℤ, q ≠ 0 → ∃ P Q : ℤ,
    0 < |(P : ℝ)-y*Q| ∧
    |(P : ℝ)-y*Q| = E*|(p : ℝ)-(1/B-v)*q| ∧
    |(P : ℝ)-y*Q| * |(Q : ℝ)| = B*|(p : ℝ)-(1/B-v)*q| * |(p : ℝ)+v*q|

lemma make_frame {y : ℝ} (hy : Irrational y) {a b : ℤ} (hb : 0 < b)
    (hc : IsCoprime a b) (he : 0 < |(a : ℝ)-y*b|) :
    ∃ v, Frame y |(a : ℝ)-y*b| (|(a : ℝ)-y*b| * b) v := by
  let e := (a : ℝ)-y*b
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  obtain ⟨c,d,hd,hs⟩ : ∃ c d : ℤ, |a*d-b*c| = 1 ∧ (a*d-b*c : ℤ)*|e| = e := by
    obtain ⟨u,v,h⟩ := hc
    rcases le_total 0 e with h0 | h0
    · refine ⟨-v,u,?_,?_⟩ <;> rw [show a*u-b*(-v) = 1 by linarith]
      · simp
      · simp [abs_of_nonneg h0]
    · refine ⟨v,-u,?_,?_⟩ <;> rw [show a*(-u)-b*v = -1 by linarith]
      · simp
      · simp [abs_of_nonpos h0]
  let D := d%b
  let C := c-a*(d/b)
  have hh : a*D-b*C = a*d-b*c := by unfold D C; rw [Int.emod_def]; ring
  let v := (D : ℝ)/b
  have hv : v*b = D := div_mul_cancel₀ _ hb'.ne'
  let t := 1/(|e| * b)-v
  have ht : b*t+D = 1/|e| := by
    unfold t v
    have hp : 0 < |e| := he
    field_simp
    all_goals ring
  have hrel : (C : ℝ)-y*D = -e*t := by
    have hp : 0 < |e| := he
    rw [← hh] at hs
    push_cast at hs
    apply mul_left_cancel₀ hb'.ne'
    apply mul_left_cancel₀ hp.ne'
    unfold t v
    field_simp
    unfold e at *
    linarith
  refine ⟨v, ⟨he, mul_pos he hb',⟨div_nonneg (by exact_mod_cast Int.emod_nonneg d hb.ne') hb'.le,
    (div_le_one hb').mpr (by exact_mod_cast (Int.emod_lt_of_pos d hb).le)⟩,
    ⟨a,C,b,D,by rwa [mul_comm C,hh],?_,?_⟩,?_⟩⟩
  · change (b : ℝ)*t+D ≠ 0
    rw [ht]
    exact (one_div_pos.mpr he).ne'
  · change y = (a*t+C)/(b*t+D)
    apply (eq_div_iff (by rw [ht]; exact (one_div_pos.mpr he).ne')).mpr
    unfold e at hrel
    linarith
  · intro p q hq
    let P := a*p+C*q
    let Q := b*p+D*q
    have hQ : (Q : ℝ) = b*(p+v*q) := by
      unfold Q
      push_cast
      linear_combination -(q : ℝ)*hv
    have hP : (P : ℝ)-y*Q = e*(p-t*q) := by
      unfold Q P
      push_cast
      unfold e at hrel ⊢
      linear_combination (q : ℝ)*hrel
    refine ⟨P,Q,abs_pos.mpr (sub_ne_zero.mpr ?_),?_,?_⟩
    · by_cases hz : Q = 0
      · rw [hz,Int.cast_zero,mul_zero,Int.cast_ne_zero]
        intro hp
        have hd' : a*Q-b*P = (a*d-b*c)*q := by unfold P Q; linear_combination q*hh
        rw [hz,hp] at hd'
        have : a*d-b*c ≠ 0 := by intro h; simp [h] at hd
        exact mul_ne_zero this hq (by linarith)
      · exact ((hy.mul_intCast hz).ne_int P).symm
    · rw [hP,abs_mul]
    · rw [hP,hQ,abs_mul,abs_mul,abs_of_pos hb']
      change |e| * |(p : ℝ)-t*q| * (b*|(p : ℝ)+v*q|) = |e| * b*|(p : ℝ)-t*q| * |(p : ℝ)+v*q|
      ring

end Markoff

namespace Markoff
open Filter Topology

structure Limit (y B v : ℝ) (E b V : ℕ → ℝ) : Prop where
  frame : ∀ n, Frame y (E n) (b n) (V n)
  err : Tendsto E atTop (𝓝 0)
  cost : Tendsto b atTop (𝓝 B)
  point : Tendsto V atTop (𝓝 v)
  pos : 0 < B
  lower : ∀ c < B, Lower y c

variable {y B v : ℝ} {E b V : ℕ → ℝ}

lemma extract_limit (hy : Irrational y) (hB : 0 < B) (hl : ∀ c < B, Lower y c)
    (hu : ∀ c > B, ¬ Lower y c) :
    ∃ v ∈ Set.Icc (0 : ℝ) 1, ∃ E b V, Limit y B v E b V := by
  let ε := fun n : ℕ => 1/((n : ℝ)+1)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hn : ∀ n : ℕ, ∃ e c u, Frame y e c u ∧ e < ε n ∧ |c-B| < ε n := by
    intro n
    obtain ⟨p,q,hq,hc,hp,he,ht⟩ := near hy hB hl hu (show 0 < ε n by unfold ε; positivity)
    obtain ⟨u,hf⟩ := make_frame hy hq hc hp
    exact ⟨_,_,u,hf,he,ht⟩
  choose E b V hf he ht using hn
  have hE : Tendsto E atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hε (fun n => (hf n).pos.le) (fun n => (he n).le)
  have hb : Tendsto b atTop (𝓝 B) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [hε.eventually (gt_mem_nhds hδ)] with n h
    rw [Real.dist_eq]
    exact (ht n).trans h
  obtain ⟨v,hv,φ,hφ,hv'⟩ := isCompact_Icc.tendsto_subseq (fun n => (hf n).range)
  exact ⟨v,hv,E ∘ φ,b ∘ φ,V ∘ φ,fun n => hf (φ n),hE.comp hφ.tendsto_atTop,
    hb.comp hφ.tendsto_atTop,hv',hB,hl⟩

lemma Limit.tail (l : Limit y B v E b V) :
    Tendsto (fun n => 1/b n-V n) atTop (𝓝 (1/B-v)) :=
  (tendsto_const_nhds.div l.cost l.pos.ne').sub l.point

lemma Limit.test (l : Limit y B v E b V) (p q : ℤ) (hq : 0 < q) :
    1 ≤ |(p : ℝ)-(1/B-v)*q| * |(p : ℝ)+v*q| := by
  let f := fun n => |(p : ℝ)-(1/b n-V n)*q|
  let g := fun n => |(p : ℝ)+V n*q|
  have hf : Tendsto f atTop (𝓝 |(p : ℝ)-(1/B-v)*q|) :=
    (tendsto_const_nhds.sub (l.tail.mul_const _)).abs
  have hg : Tendsto g atTop (𝓝 |(p : ℝ)+v*q|) :=
    (tendsto_const_nhds.add (l.point.mul_const _)).abs
  have he : Tendsto (fun n => E n*f n) atTop (𝓝 0) := by simpa using l.err.mul hf
  apply le_of_mul_le_mul_left _ l.pos
  rw [mul_one, ← mul_assoc]
  apply le_of_forall_lt_imp_le_of_dense
  intro c hc
  obtain ⟨δ,hδ,h⟩ := l.lower c hc
  apply ge_of_tendsto ((l.cost.mul hf).mul hg)
  filter_upwards [he.eventually (gt_mem_nhds hδ)] with n hn
  obtain ⟨P,Q,h0,h1,h2⟩ := (l.frame n).transfer p q hq.ne'
  exact (h P Q h0 (h1.trans_lt hn)).trans_eq h2

lemma Limit.safe (l : Limit y B v E b V) : Safe v (3+v-1/B) := by
  intro a r hr
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have aux : ∀ p : ℤ, 1/(r : ℝ)^2 ≤
      |((p : ℝ)/r-(1/B-v))*(p/r+v)| := by
    intro p
    rw [div_le_iff₀ (sq_pos_of_pos hr')]
    have h := l.test p r hr
    rw [← abs_mul] at h
    rw [← abs_of_pos (sq_pos_of_pos hr'), ← abs_mul]
    rw [show ((p : ℝ)/r-(1/B-v))*(p/r+v)*(r : ℝ)^2 =
      (p-(1/B-v)*r)*(p+v*r) by field_simp]
    exact h
  constructor
  · rw [← abs_neg]
    convert aux (-a) using 2
    push_cast
    rw [neg_div]
    ring
  · rw [← abs_neg]
    convert aux (3*r-a) using 2
    push_cast
    field_simp
    ring

end Markoff

/-! Select a Pell iterate whose error decreases by a fixed factor after perturbation. -/

namespace Markoff

variable {m : ℤ} {x B : ℝ}

lemma Form.scales (f : Form m x) (_hB : 0 < B)
    (hD : disc m*B = m) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, ∃ p q : ℤ,
      ((p : ℝ)-x*q)^2 = A*(smallRoot m^2)^n ∧
      ((p : ℝ)-x*q)*q = B*(s-((p : ℝ)-x*q)^2) := by
  have hp : (0 : ℝ) < m := by exact_mod_cast f.triple.pos
  obtain ⟨a,b,he,hv⟩ : ∃ a b : ℤ, m ∣ f.r*b-f.s*a ∧
      (energy m a b : ℝ) = s*(m : ℝ)^2 := by
    rcases hs with rfl | rfl
    · exact ⟨0,m,⟨f.r,by ring⟩,by simp [energy]⟩
    · refine ⟨f.r,f.s,⟨0,by ring⟩,?_⟩
      have h : energy m f.r f.s = -1*m^2 := by unfold energy; linarith [f.triple.eqn]
      exact_mod_cast h
  have hn : smallRoot m*a-b ≠ 0 := by
    intro h
    rw [factor f.triple.pos,h,zero_mul] at hv
    rcases hs with rfl | rfl <;> nlinarith
  refine ⟨((smallRoot m*a-b)/m)^2,sq_pos_of_ne_zero (div_ne_zero hn hp.ne'),?_⟩
  intro n
  obtain ⟨q,z,hq,hh,hz⟩ := f.iterate he n
  obtain ⟨p,rfl⟩ := f.vector hq
  rw [f.err] at hz
  refine ⟨p,q,?_,?_⟩
  · rw [div_pow,div_mul_eq_mul_div,eq_div_iff (by positivity)]
    rw [← pow_mul, mul_comm 2 n, pow_mul]
    linear_combination (m*((p : ℝ)-x*q)+smallRoot m^n*(smallRoot m*a-b))*hz
  · rw [← hh,factor f.triple.pos,f.err] at hv
    apply mul_left_cancel₀ (show (m : ℝ)^2 ≠ 0 by positivity)
    linear_combination B*hv - (m : ℝ)*((p : ℝ)-x*q)*q*hD

lemma scale_pick {A ρ d : ℝ} (ha : 0 < A) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hd : 0 < d) (hsmall : 4*d ≤ A) :
    ∃ n : ℕ, A*ρ^n*ρ < 4*d ∧ 4*d ≤ A*ρ^n := by
  obtain ⟨n,hl,hr⟩ := exists_nat_pow_near_of_lt_one
    (show 0 < 4*d/A by positivity) ((div_le_one ha).mpr hsmall) hρ hρ1
  rw [pow_succ,lt_div_iff₀ ha] at hl
  rw [div_le_iff₀ ha] at hr
  exact ⟨n,by linarith,by linarith⟩

lemma scale_estimate {H Q s d ρ : ℝ} (hb : 0 < B) (hb' : B ≤ 1)
    (_hr : 0 < ρ) (hs : s = 1 ∨ s = -1) (hd : 0 < d)
    (he : H*Q = B*(s-H^2)) (hl : H^2*ρ < 4*d) (hu : 4*d ≤ H^2)
    (ht : H^2 < 1/2) :
    ∃ W : ℝ, 0 ≤ W ∧ W ≤ 1-B*ρ/8 ∧ H-s*d*Q = W*H := by
  have hH : 0 < H^2 := by linarith
  have hlo : B/2 ≤ s*(H*Q) := by
    rcases hs with rfl | rfl <;> nlinarith
  have hhi : s*(H*Q) ≤ 2 := by
    rcases hs with rfl | rfl <;> nlinarith
  refine ⟨1-d*(s*(H*Q))/H^2,?_,?_,?_⟩
  · apply sub_nonneg.mpr
    apply (div_le_one hH).mpr
    nlinarith
  · apply sub_le_sub_left
    apply (le_div_iff₀ hH).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hlo hd.le,
      mul_lt_mul_of_pos_left hl hb]
  · have h : H ≠ 0 := by intro hz; rw [hz] at hH; norm_num at hH
    field_simp

end Markoff

namespace Markoff

lemma improved {H Q s W b B ρ : ℝ} (hb : 0 < B) (hb' : B ≤ 1)
    (hr : 0 < ρ) (hs : s = 1 ∨ s = -1) (he : H*Q = B*(s-H^2))
    (hw : 0 ≤ W) (hw' : W ≤ 1-B*ρ/8) (h0 : 0 < b) (h1 : b < 2)
    (ht : H^2 < B^2*ρ/64) :
    |W*H*Q+b*(W*H)^2| < B-B^2*ρ/16 := by
  have hw1 : W ≤ 1 := by nlinarith
  have hu : |b*W-B| ≤ 2 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hi : |B*s+(b*W-B)*H^2| ≤ B+2*H^2 := by
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_mul,abs_of_pos hb,abs_of_nonneg (sq_nonneg H),
      show |s| = 1 by rcases hs with rfl | rfl <;> norm_num,mul_one]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hu (sq_nonneg H))
  rw [show W*H*Q+b*(W*H)^2 = W*(B*s+(b*W-B)*H^2) by
    linear_combination W*he,abs_mul,abs_of_nonneg hw]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hi hw)
  nlinarith only [ht,mul_le_mul_of_nonneg_right hw' hb.le,
    mul_le_mul_of_nonneg_right hw1 (sq_nonneg H),
    mul_pos (sq_pos_of_pos hb) hr]

lemma improve_near {x s B ρ A b v : ℝ} (hB : 0 < B) (hb : B ≤ 1)
    (hr : 0 < ρ) (hr1 : ρ < 1) (hs : s = 1 ∨ s = -1)
    (hA : 0 < A) (hscale : ∀ n : ℕ, ∃ p q : ℤ,
      ((p : ℝ)-x*q)^2 = A*ρ^n ∧
      ((p : ℝ)-x*q)*q = B*(s-((p : ℝ)-x*q)^2))
    (hb0 : 0 < b) (hb1 : b < 2)
    {d : ℝ} (hd : 0 < d) (ht : 1/b-v = x+s*d)
    (hd1 : 4*d ≤ A) (hd2 : 4*d < (B^2*ρ/64)*ρ) :
    ∃ p q : ℤ, q ≠ 0 ∧ |(p : ℝ)-(1/b-v)*q| < 1 ∧
      b*|(p : ℝ)-(1/b-v)*q| * |(p : ℝ)+v*q| < B-B^2*ρ/16 := by
  obtain ⟨n,hlo,hhi⟩ := scale_pick hA hr hr1 hd hd1
  obtain ⟨p,q,hpq,he⟩ := hscale n
  rw [← hpq] at hlo hhi
  let H := (p : ℝ)-x*q
  have ht' : H^2 < B^2*ρ/64 := lt_of_mul_lt_mul_right (hlo.trans hd2) hr.le
  have ht1 : H^2 < 1/2 := by
    nlinarith [mul_le_of_le_one_left hr.le
      (show B^2 ≤ 1 by nlinarith)]
  change H*q = B*(s-H^2) at he
  obtain ⟨W,hw,hw',hW⟩ := scale_estimate hB hb hr hs hd he hlo hhi ht1
  have hx : (p : ℝ)-(1/b-v)*q = W*H := by
    rw [ht]
    change H-s*d*q = W*H at hW
    unfold H at *
    linarith
  have hh : b*((p : ℝ)+v*q) = q+b*(W*H) := by
    rw [← hx]
    field_simp
    ring
  refine ⟨p,q,?_,?_,?_⟩
  · intro hq
    rw [hq,Int.cast_zero,mul_zero] at he
    rcases hs with rfl | rfl <;> nlinarith
  · rw [hx,abs_mul,abs_of_nonneg hw]
    have h1 : W ≤ 1 := by nlinarith
    have h2 : |H| < 1 := by nlinarith [sq_abs H]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg H) h1) h2
  · rw [hx,mul_comm b, mul_assoc, ← abs_of_pos hb0, ← abs_mul, ← abs_mul,hh, mul_add]
    rw [show W*H*(b*(W*H)) = b*(W*H)^2 by ring]
    exact improved hB hb hr hs he hw hw' hb0 hb1 ht'

end Markoff

/-! Rigidity and the exceptional classes.

First apply the interval classification to a limiting basis.

Write B for the lower limit of the product of the denominator and the
absolute linear error. At a Markoff limit, both signs of the quadratic
form give sequences of errors in geometric progression. If a nearby
basis has a different tail, select the sequence with the appropriate
sign and an error whose square is comparable to the displacement.
This gives a product strictly below B by a uniform amount, which
contradicts the defining lower bound. Thus a tail is exactly equal to
the Markoff root, giving a unimodular change of variables. -/

namespace Markoff
open Filter Topology OMA.S_mo_397754

variable {y B v : ℝ} {E b V : ℕ → ℝ}

lemma Limit.rigid (l : Limit y B v E b V) (hb : B ≤ 1)
    {m : ℤ} (f : Form m (1/B-v)) (hD : disc m*B = m) :
    Equivalent (1/B-v) y := by
  let ρ := smallRoot m^2
  have hs := smallRoot_bounds f.triple.pos
  have hr : 0 < ρ := sq_pos_of_pos hs.1
  have hr1 : ρ < 1 := by unfold ρ; nlinarith [hs.1,hs.2]
  have hB := l.pos
  have hgap : B-B^2*ρ/16 < B := by
    linarith [mul_pos (sq_pos_of_pos hB) hr]
  obtain ⟨δ,hδ,hd⟩ := l.lower _ hgap
  obtain ⟨A,hA,hp⟩ := f.scales hB hD (s := 1) (Or.inl rfl)
  obtain ⟨C,hC,hm⟩ := f.scales hB hD (s := -1) (Or.inr rfl)
  have hlim : Tendsto (fun n => 4*|(1/b n-V n)-(1/B-v)|) atTop (𝓝 0) := by
    simpa using ((l.tail.sub_const (1/B-v)).abs.const_mul 4)
  obtain ⟨n,hE,hb1,h1,h2,h3⟩ := (show ∀ᶠ n in atTop, E n < δ ∧ b n < 2 ∧
      4*|(1/b n-V n)-(1/B-v)| < A ∧ 4*|(1/b n-V n)-(1/B-v)| < C ∧
      4*|(1/b n-V n)-(1/B-v)| < B^2*ρ/64*ρ from
    (l.err.eventually (gt_mem_nhds hδ)).and
      ((l.cost.eventually (gt_mem_nhds (show B < 2 by linarith))).and
        ((hlim.eventually (gt_mem_nhds hA)).and
          ((hlim.eventually (gt_mem_nhds hC)).and
            (hlim.eventually (gt_mem_nhds (by positivity))))))).exists
  have ht := l.frame n
  by_cases h : 1/b n - V n = 1/B-v
  · exact h ▸ ht.equiv
  have he : ∃ p q : ℤ, q ≠ 0 ∧ |(p : ℝ)-(1/b n-V n)*q| < 1 ∧
      b n*|(p : ℝ)-(1/b n-V n)*q| * |(p : ℝ)+V n*q| < B-B^2*ρ/16 := by
    have h0 := abs_pos.mpr (sub_ne_zero.mpr h)
    rcases lt_or_gt_of_ne h with hl | hl
    · exact improve_near hB hb hr hr1 (Or.inr rfl) hC hm ht.bound hb1 h0
        (by rw [abs_of_neg (sub_neg.mpr hl)]; ring) h2.le h3
    · exact improve_near hB hb hr hr1 (Or.inl rfl) hA hp ht.bound hb1 h0
        (by rw [abs_of_pos (sub_pos.mpr hl)]; ring) h1.le h3
  obtain ⟨p,q,hq,he1,hval⟩ := he
  obtain ⟨P,Q,h0,he2,he3⟩ := ht.transfer p q hq
  have he4 := hd P Q h0 (he2.trans_lt ((mul_lt_of_lt_one_right ht.pos he1).trans hE))
  exact (hval.not_ge (he4.trans_eq he3)).elim

theorem classify (hy : Irrational y) {c : ℝ} (hc : 0 < c) (hc3 : c < 3)
    (hf : ¬ Often y c) : ∃ n : ℕ, ∃ x, IsRepresentative n x ∧ Equivalent x y := by
  obtain ⟨B,hBc,hb,hl,hu⟩ := extremal hy hc hf
  have hB := lt_of_lt_of_le (one_div_pos.mpr hc) hBc
  obtain ⟨v,hv,E,b,V,l⟩ := extract_limit hy hB hl hu
  let w := 3+v-1/B
  have hw : v < w := by
    have h : 1/B ≤ c := (div_le_iff₀ hB).mpr (by linarith [(div_le_iff₀ hc).mp hBc])
    unfold w
    linarith
  have hw' : 1 ≤ 3+v-w := by
    have h : 1 ≤ 1/B := (le_div_iff₀ hB).mpr (by linarith)
    unfold w
    linarith
  obtain ⟨a,r,u,m,d,s,t,_,he,hD⟩ := l.safe.center hv.1 hv.2 hw hw'
  have hm : (0 : ℝ) < m := by exact_mod_cast t.triple.pos
  have hdisc : disc m*B = m := by
    rw [show 3+v-(3+v-1/B) = 1/B by ring] at hD
    field_simp at hD
    linarith
  have hx : 1/B-v = rootAt m (-u)+3 := by
    unfold rootAt
    push_cast
    rw [sub_div,neg_div]
    linarith
  obtain ⟨x,hr,hg⟩ := t.rep
  obtain ⟨f⟩ := t.flip.form
  have hfr : Nonempty (Form m (1/B-v)) := by
    refine ⟨⟨f.r,f.s,f.u+3*m,f.triple,?_,?_⟩⟩
    · obtain ⟨k,hk⟩ := f.cong
      exact ⟨k+3*f.r,by linarith⟩
    · rw [hx]
      have hh := f.root
      push_cast
      field_simp at hh ⊢
      linarith
  obtain ⟨g⟩ := hfr
  refine ⟨_,x,hr,compose (compose hg ?_) (l.rigid hb g hdisc)⟩
  rw [hx]
  simpa using translate (rootAt m (-u)) 3

end Markoff

open Markoff OMA.S_mo_397754

theorem OMA.solution : type_of% @OMA.S_mo_397754.main := by
  intro m h α hα
  obtain ⟨r,s,ht⟩ := h
  have hm : 0 < m := by exact_mod_cast (triple_cast ht).pos
  constructor
  · exact forward hm
  · intro hn
    change Often α (level m)
    by_contra hf
    have hc : level m < 3 := by
      have hh := (Real.sq_sqrt (Real.sqrt_pos.mp (level_pos hm)).le)
      change level m ^ 2 = 9-4/(m : ℝ)^2 at hh
      nlinarith [show 0 < 4/(m : ℝ)^2 by positivity]
    obtain ⟨n,x,hr,hg⟩ := classify hα (level_pos hm) hc hf
    have hmn : m ≤ n := le_of_not_gt fun h => hn ⟨n,h,x,hr,hg⟩
    exact hf ((representative_iff hr hg hm).mpr hmn)
