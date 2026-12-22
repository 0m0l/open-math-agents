import OMAStatements.S_mo_512731

namespace OMA.P_mo_512731

open Filter Topology

noncomputable def IsAx (t : ℝ) (n : ℝ × ℝ) : Prop :=
  n = (Real.cos t, Real.sin t) ∨ n = (-Real.cos t, -Real.sin t) ∨
    n = (-Real.sin t, Real.cos t) ∨ n = (Real.sin t, -Real.cos t)

noncomputable def G (a b : ℝ) : ℝ :=
  |Real.cos a * Real.cos b + Real.sin a * Real.sin b| +
    |Real.cos a * Real.sin b - Real.sin a * Real.cos b|

def sqr (c : ℝ × ℝ) (t : ℝ) : Set (ℝ × ℝ) :=
  {p | |(p.1 - c.1) * Real.cos t + (p.2 - c.2) * Real.sin t| < 1 / 2 ∧
    |(p.2 - c.2) * Real.cos t - (p.1 - c.1) * Real.sin t| < 1 / 2}

theorem quad_case (p q m1 m2 D1 D2 : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : 0 < p + q)
    (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hm : m1 ^ 2 + m2 ^ 2 = 1)
    (f1 : D1 < (1 + m1 + m2) / 2) (f2 : D2 < (1 + m1 + m2) / 2)
    (f3 : m1 * D1 + m2 * D2 < (1 + m1 + m2) / 2) :
    p * D1 + q * D2 < (p + q + (p * m1 + q * m2) + |q * m1 - p * m2|) / 2 := by
  rcases le_total 0 (q * m1 - p * m2) with hd | hd
  · rw [abs_of_nonneg hd]
    rcases hm1.lt_or_eq with hm1p | hm1z
    · have iden : m1 * ((p + q + (p * m1 + q * m2) + (q * m1 - p * m2)) / 2 - (p * D1 + q * D2)) =
          p * ((1 + m1 + m2) / 2 - (m1 * D1 + m2 * D2)) +
            (q * m1 - p * m2) * ((1 + m1 + m2) / 2 - D2) := by
        linear_combination (p / 2) * hm
      have A : 0 < (1 + m1 + m2) / 2 - (m1 * D1 + m2 * D2) := by linarith
      have C : 0 < (1 + m1 + m2) / 2 - D2 := by linarith
      have pos : 0 < p * ((1 + m1 + m2) / 2 - (m1 * D1 + m2 * D2)) +
          (q * m1 - p * m2) * ((1 + m1 + m2) / 2 - D2) := by
        rcases hp.lt_or_eq with hpp | hpz
        · have := mul_pos hpp A
          have := mul_nonneg hd C.le
          linarith
        · rw [← hpz] at hpq ⊢
          have : 0 < q * m1 - 0 * m2 := by
            have := mul_pos (show 0 < q by linarith) hm1p
            linarith
          have := mul_pos this C
          linarith
      have : 0 < m1 * ((p + q + (p * m1 + q * m2) + (q * m1 - p * m2)) / 2 - (p * D1 + q * D2)) := by
        rw [iden]; exact pos
      have := (pos_iff_pos_of_mul_pos this).1 hm1p
      linarith
    · rw [← hm1z] at hd hm f1 f2 f3 ⊢
      have hm2' : m2 = 1 := by nlinarith
      rw [hm2'] at hd f1 f2 f3 ⊢
      have hp0 : p = 0 := by linarith
      rw [hp0]
      have hq' : 0 < q := by linarith
      have := mul_pos hq' (show 0 < 1 - D2 by linarith)
      linarith
  · rw [abs_of_nonpos hd]
    rcases hm2.lt_or_eq with hm2p | hm2z
    · have iden : m2 * ((p + q + (p * m1 + q * m2) + -(q * m1 - p * m2)) / 2 - (p * D1 + q * D2)) =
          q * ((1 + m1 + m2) / 2 - (m1 * D1 + m2 * D2)) +
            (p * m2 - q * m1) * ((1 + m1 + m2) / 2 - D1) := by
        linear_combination (q / 2) * hm
      have A : 0 < (1 + m1 + m2) / 2 - (m1 * D1 + m2 * D2) := by linarith
      have C : 0 < (1 + m1 + m2) / 2 - D1 := by linarith
      have pos : 0 < q * ((1 + m1 + m2) / 2 - (m1 * D1 + m2 * D2)) +
          (p * m2 - q * m1) * ((1 + m1 + m2) / 2 - D1) := by
        rcases hq.lt_or_eq with hqp | hqz
        · have := mul_pos hqp A
          have := mul_nonneg (show 0 ≤ p * m2 - q * m1 by linarith) C.le
          linarith
        · rw [← hqz] at hpq ⊢
          have : 0 < p * m2 - 0 * m1 := by
            have := mul_pos (show 0 < p by linarith) hm2p
            linarith
          have := mul_pos this C
          linarith
      have : 0 < m2 * ((p + q + (p * m1 + q * m2) + -(q * m1 - p * m2)) / 2 - (p * D1 + q * D2)) := by
        rw [iden]; exact pos
      have := (pos_iff_pos_of_mul_pos this).1 hm2p
      linarith
    · rw [← hm2z] at hd hm f1 f2 f3 ⊢
      have hm1' : m1 = 1 := by nlinarith
      rw [hm1'] at hd f1 f2 f3 ⊢
      have hq0 : q = 0 := by linarith
      rw [hq0]
      have hp' : 0 < p := by linarith
      have := mul_pos hp' (show 0 < 1 - D1 by linarith)
      linarith

theorem oct_pos (p q x y D1 D2 T : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : 0 < p + q)
    (hxy : x ^ 2 + y ^ 2 = 1) (hT : T = (1 + |x| + |y|) / 2)
    (b1 : D1 < T) (b2 : D2 < T) (b3 : |x * D1 + y * D2| < T) (b4 : |-(y * D1) + x * D2| < T) :
    p * D1 + q * D2 < (p + q + |p * x + q * y| + |-(p * y) + q * x|) / 2 := by
  subst hT
  have b3' := abs_lt.1 b3
  have b4' := abs_lt.1 b4
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy] at b1 b2 b3' b4'
    have k := quad_case p q x y D1 D2 hp hq hpq hx hy hxy b1 b2 (by linarith)
    rw [abs_of_nonneg (show 0 ≤ p * x + q * y by positivity)]
    have : |-(p * y) + q * x| = |q * x - p * y| := by ring_nf
    rw [this]
    linarith
  · rw [abs_of_nonneg hx, abs_of_nonpos hy] at b1 b2 b3' b4'
    have k := quad_case p q (-y) x D1 D2 hp hq hpq (by linarith) hx (by linarith) (by linarith)
      (by linarith) (by linarith)
    have e1 : |p * x + q * y| = |q * -y - p * x| := by
      rw [← abs_neg]; ring_nf
    have e2 : -(p * y) + q * x = p * -y + q * x := by ring
    rw [e1, e2, abs_of_nonneg (show 0 ≤ p * -y + q * x by
      have := mul_nonneg hp (show 0 ≤ -y by linarith)
      have := mul_nonneg hq hx
      linarith)]
    linarith
  · rw [abs_of_nonpos hx, abs_of_nonneg hy] at b1 b2 b3' b4'
    have k := quad_case p q y (-x) D1 D2 hp hq hpq hy (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
    have e1 : |p * x + q * y| = |q * y - p * -x| := by ring_nf
    have e2 : -(p * y) + q * x = -(p * y + q * -x) := by ring
    rw [e1, e2, abs_neg, abs_of_nonneg (show 0 ≤ p * y + q * -x by
      have := mul_nonneg hp hy
      have := mul_nonneg hq (show 0 ≤ -x by linarith)
      linarith)]
    linarith
  · rw [abs_of_nonpos hx, abs_of_nonpos hy] at b1 b2 b3' b4'
    have k := quad_case p q (-x) (-y) D1 D2 hp hq hpq (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
    have e1 : |p * x + q * y| = |p * -x + q * -y| := by
      rw [← abs_neg]; ring_nf
    have e2 : |-(p * y) + q * x| = |q * -x - p * -y| := by
      rw [← abs_neg]; ring_nf
    rw [e1, e2, abs_of_nonneg (show 0 ≤ p * -x + q * -y by
      have := mul_nonneg hp (show 0 ≤ -x by linarith)
      have := mul_nonneg hq (show 0 ≤ -y by linarith)
      linarith)]
    linarith

theorem oct (p q x y D1 D2 : ℝ) (hpq : p ≠ 0 ∨ q ≠ 0) (hxy : x ^ 2 + y ^ 2 = 1)
    (b1 : |D1| < (1 + |x| + |y|) / 2) (b2 : |D2| < (1 + |x| + |y|) / 2)
    (b3 : |x * D1 + y * D2| < (1 + |x| + |y|) / 2)
    (b4 : |-(y * D1) + x * D2| < (1 + |x| + |y|) / 2) :
    p * D1 + q * D2 < (|p| + |q| + |p * x + q * y| + |-(p * y) + q * x|) / 2 := by
  have b1' := abs_lt.1 b1
  have b2' := abs_lt.1 b2
  set T := (1 + |x| + |y|) / 2 with hT
  have hpos : 0 < |p| + |q| := by
    rcases hpq with h | h
    · have := abs_pos.2 h; have := abs_nonneg q; linarith
    · have := abs_pos.2 h; have := abs_nonneg p; linarith
  have hxy' : (-x) ^ 2 + (-y) ^ 2 = 1 := by rw [neg_sq, neg_sq]; exact hxy
  have hxy1 : x ^ 2 + (-y) ^ 2 = 1 := by rw [neg_sq]; exact hxy
  have hxy2 : (-x) ^ 2 + y ^ 2 = 1 := by rw [neg_sq]; exact hxy
  have r1 : -(p * y) + q * x = -(p * y - q * x) := by ring
  rcases le_total 0 p with hp | hp <;> rcases le_total 0 q with hq | hq
  · rw [abs_of_nonneg hp, abs_of_nonneg hq] at hpos ⊢
    exact oct_pos p q x y D1 D2 T hp hq hpos hxy hT b1'.2 b2'.2 b3 b4
  · rw [abs_of_nonneg hp, abs_of_nonpos hq] at hpos ⊢
    have k := oct_pos p (-q) x (-y) D1 (-D2) T hp (by linarith) hpos hxy1
      (by rw [hT, abs_neg]) b1'.2 (by linarith)
      (by rw [show x * D1 + -y * -D2 = x * D1 + y * D2 by ring]; exact b3)
      (by rw [show -(-y * D1) + x * -D2 = -(-(y * D1) + x * D2) by ring, abs_neg]; exact b4)
    rw [show p * x + -q * -y = p * x + q * y by ring,
      show -(p * -y) + -q * x = p * y - q * x by ring] at k
    rw [r1, abs_neg]
    linarith
  · rw [abs_of_nonpos hp, abs_of_nonneg hq] at hpos ⊢
    have k := oct_pos (-p) q (-x) y (-D1) D2 T (by linarith) hq hpos hxy2
      (by rw [hT, abs_neg]) (by linarith) b2'.2
      (by rw [show -x * -D1 + y * D2 = x * D1 + y * D2 by ring]; exact b3)
      (by rw [show -(y * -D1) + -x * D2 = -(-(y * D1) + x * D2) by ring, abs_neg]; exact b4)
    rw [show -p * -x + q * y = p * x + q * y by ring,
      show -(-p * y) + q * -x = p * y - q * x by ring] at k
    rw [r1, abs_neg]
    linarith
  · rw [abs_of_nonpos hp, abs_of_nonpos hq] at hpos ⊢
    have k := oct_pos (-p) (-q) (-x) (-y) (-D1) (-D2) T (by linarith) (by linarith) hpos hxy'
      (by rw [hT, abs_neg, abs_neg]) (by linarith) (by linarith)
      (by rw [show -x * -D1 + -y * -D2 = x * D1 + y * D2 by ring]; exact b3)
      (by rw [show -(-y * -D1) + -x * -D2 = -(y * D1) + x * D2 by ring]; exact b4)
    rw [show -p * -x + -q * -y = p * x + q * y by ring,
      show -(-p * -y) + -q * -x = -(p * y) + q * x by ring] at k
    linarith

theorem sqr_open (c : ℝ × ℝ) (t : ℝ) : IsOpen (sqr c t) := by
  have e : sqr c t = {p : ℝ × ℝ | |(p.1 - c.1) * Real.cos t + (p.2 - c.2) * Real.sin t| < 1 / 2} ∩
      {p : ℝ × ℝ | |(p.2 - c.2) * Real.cos t - (p.1 - c.1) * Real.sin t| < 1 / 2} := rfl
  rw [e]
  apply IsOpen.inter
  · exact isOpen_lt (f := fun p : ℝ × ℝ => |(p.1 - c.1) * Real.cos t + (p.2 - c.2) * Real.sin t|)
      (by fun_prop) continuous_const
  · exact isOpen_lt (f := fun p : ℝ × ℝ => |(p.2 - c.2) * Real.cos t - (p.1 - c.1) * Real.sin t|)
      (by fun_prop) continuous_const

theorem conv_aux (a b X Y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hX : |X| < 1 / 2)
    (hY : |Y| < 1 / 2) : |a * X + b * Y| < 1 / 2 := by
  have k : |a * X + b * Y| ≤ a * |X| + b * |Y| := by
    calc |a * X + b * Y| ≤ |a * X| + |b * Y| := abs_add_le _ _
      _ = a * |X| + b * |Y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  rcases ha.lt_or_eq with hap | haz
  · have k1 : a * |X| < a * (1 / 2) := mul_lt_mul_of_pos_left hX hap
    have k2 : b * |Y| ≤ b * (1 / 2) := mul_le_mul_of_nonneg_left hY.le hb
    linarith
  · have hb1 : b = 1 := by linarith
    rw [← haz, hb1]
    simp only [zero_mul, one_mul, zero_add]
    exact hY

theorem sqr_convex (c : ℝ × ℝ) (t : ℝ) : Convex ℝ (sqr c t) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  constructor
  · have e : ((a • x + b • y).1 - c.1) * Real.cos t + ((a • x + b • y).2 - c.2) * Real.sin t =
        a * ((x.1 - c.1) * Real.cos t + (x.2 - c.2) * Real.sin t) +
          b * ((y.1 - c.1) * Real.cos t + (y.2 - c.2) * Real.sin t) := by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination (c.1 * Real.cos t + c.2 * Real.sin t) * hab
    rw [e]
    exact conv_aux a b _ _ ha hb hab hx1 hy1
  · have e : ((a • x + b • y).2 - c.2) * Real.cos t - ((a • x + b • y).1 - c.1) * Real.sin t =
        a * ((x.2 - c.2) * Real.cos t - (x.1 - c.1) * Real.sin t) +
          b * ((y.2 - c.2) * Real.cos t - (y.1 - c.1) * Real.sin t) := by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination (c.2 * Real.cos t - c.1 * Real.sin t) * hab
    rw [e]
    exact conv_aux a b _ _ ha hb hab hx2 hy2

theorem sup_bound (A1 A2 F u0 : ℝ)
    (h : ∀ s t : ℝ, |s| < 1 / 2 → |t| < 1 / 2 → F + s * A1 + t * A2 < u0) :
    F + (|A1| + |A2|) / 2 ≤ u0 := by
  by_contra hc
  have hc := not_le.1 hc
  set g := F + (|A1| + |A2|) / 2 - u0 with hg
  have hg0 : 0 < g := by linarith
  set K := |A1| + |A2| with hK
  have hK0 : 0 ≤ K := by positivity
  rcases hK0.lt_or_eq with hKp | hKz
  · set r := K / (2 * (K + g)) with hr
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r < 1 / 2 := by
      rw [hr, div_lt_iff₀ (by positivity)]
      linarith
    have hs : ∃ s : ℝ, |s| = r ∧ s * A1 = r * |A1| := by
      rcases le_total 0 A1 with h1 | h1
      · exact ⟨r, abs_of_nonneg hr0, by rw [abs_of_nonneg h1]⟩
      · exact ⟨-r, by rw [abs_neg, abs_of_nonneg hr0], by rw [abs_of_nonpos h1]; ring⟩
    have ht : ∃ t : ℝ, |t| = r ∧ t * A2 = r * |A2| := by
      rcases le_total 0 A2 with h1 | h1
      · exact ⟨r, abs_of_nonneg hr0, by rw [abs_of_nonneg h1]⟩
      · exact ⟨-r, by rw [abs_neg, abs_of_nonneg hr0], by rw [abs_of_nonpos h1]; ring⟩
    obtain ⟨s, hs1, hs2⟩ := hs
    obtain ⟨t, ht1, ht2⟩ := ht
    have k := h s t (by rw [hs1]; exact hr1) (by rw [ht1]; exact hr1)
    rw [hs2, ht2] at k
    have : r * |A1| + r * |A2| = r * K := by rw [hK]; ring
    have hrK : r * K = K ^ 2 / (2 * (K + g)) := by rw [hr]; field_simp
    have big : K / 2 - g ≤ K ^ 2 / (2 * (K + g)) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg g]
    linarith
  · have k := h 0 0 (by norm_num) (by norm_num)
    rw [← hKz] at hc
    simp only [zero_mul, add_zero] at k
    linarith

theorem clm_coord (f : StrongDual ℝ (ℝ × ℝ)) (z : ℝ × ℝ) :
    f z = z.1 * f (1, 0) + z.2 * f (0, 1) := by
  have : z = z.1 • ((1 : ℝ), (0 : ℝ)) + z.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [this]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem sat (P Q : ℝ × ℝ) (α β : ℝ) (hd : Disjoint (sqr P α) (sqr Q β)) :
    ∃ n : ℝ × ℝ, (IsAx α n ∨ IsAx β n) ∧
      (1 + G α β) / 2 ≤ (Q.1 - P.1) * n.1 + (Q.2 - P.2) * n.2 := by
  obtain ⟨f, u0, hf1, hf2⟩ :=
    geometric_hahn_banach_open_open (sqr_convex P α) (sqr_open P α) (sqr_convex Q β)
      (sqr_open Q β) hd
  set w1 := f (1, 0) with hw1
  set w2 := f (0, 1) with hw2
  have hf : ∀ z : ℝ × ℝ, f z = z.1 * w1 + z.2 * w2 := fun z => clm_coord f z
  have ca := Real.sin_sq_add_cos_sq α
  have cb := Real.sin_sq_add_cos_sq β
  set A1 := w1 * Real.cos α + w2 * Real.sin α with hA1
  set A2 := -(w1 * Real.sin α) + w2 * Real.cos α with hA2
  set B1 := w1 * Real.cos β + w2 * Real.sin β with hB1
  set B2 := -(w1 * Real.sin β) + w2 * Real.cos β with hB2
  have kP : f P + (|A1| + |A2|) / 2 ≤ u0 := by
    apply sup_bound
    intro s t hs ht
    have mem : (P.1 + s * Real.cos α - t * Real.sin α, P.2 + s * Real.sin α + t * Real.cos α) ∈
        sqr P α := by
      constructor
      · have : (P.1 + s * Real.cos α - t * Real.sin α - P.1) * Real.cos α +
            (P.2 + s * Real.sin α + t * Real.cos α - P.2) * Real.sin α = s := by
          linear_combination s * ca
        simp only
        rw [this]
        exact hs
      · have : (P.2 + s * Real.sin α + t * Real.cos α - P.2) * Real.cos α -
            (P.1 + s * Real.cos α - t * Real.sin α - P.1) * Real.sin α = t := by
          linear_combination t * ca
        simp only
        rw [this]
        exact ht
    have k := hf1 _ mem
    rw [hf] at k
    rw [hf P]
    have e : (P.1 + s * Real.cos α - t * Real.sin α) * w1 + (P.2 + s * Real.sin α + t * Real.cos α) * w2 =
        P.1 * w1 + P.2 * w2 + s * A1 + t * A2 := by
      rw [hA1, hA2]; ring
    simp only at k
    linarith
  have kQ : -f Q + (|B1| + |B2|) / 2 ≤ -u0 := by
    have : -f Q + (|-B1| + |-B2|) / 2 ≤ -u0 := by
      apply sup_bound
      intro s t hs ht
      have mem : (Q.1 + s * Real.cos β - t * Real.sin β, Q.2 + s * Real.sin β + t * Real.cos β) ∈
          sqr Q β := by
        constructor
        · have : (Q.1 + s * Real.cos β - t * Real.sin β - Q.1) * Real.cos β +
              (Q.2 + s * Real.sin β + t * Real.cos β - Q.2) * Real.sin β = s := by
            linear_combination s * cb
          simp only
          rw [this]
          exact hs
        · have : (Q.2 + s * Real.sin β + t * Real.cos β - Q.2) * Real.cos β -
              (Q.1 + s * Real.cos β - t * Real.sin β - Q.1) * Real.sin β = t := by
            linear_combination t * cb
          simp only
          rw [this]
          exact ht
      have k := hf2 _ mem
      rw [hf] at k
      rw [hf Q]
      have e : (Q.1 + s * Real.cos β - t * Real.sin β) * w1 + (Q.2 + s * Real.sin β + t * Real.cos β) * w2 =
          Q.1 * w1 + Q.2 * w2 + s * B1 + t * B2 := by
        rw [hB1, hB2]; ring
      simp only at k
      linarith
    rwa [abs_neg, abs_neg] at this
  set D1 := (Q.1 - P.1) * Real.cos α + (Q.2 - P.2) * Real.sin α with hD1
  set D2 := -((Q.1 - P.1) * Real.sin α) + (Q.2 - P.2) * Real.cos α with hD2
  set x := Real.cos α * Real.cos β + Real.sin α * Real.sin β with hx
  set y := Real.cos α * Real.sin β - Real.sin α * Real.cos β with hy
  have hxy : x ^ 2 + y ^ 2 = 1 := by
    have : x ^ 2 + y ^ 2 = (Real.sin α ^ 2 + Real.cos α ^ 2) * (Real.sin β ^ 2 + Real.cos β ^ 2) := by
      rw [hx, hy]; ring
    rw [this, ca, cb]; ring
  have i0 : (Q.1 - P.1) * w1 + (Q.2 - P.2) * w2 = A1 * D1 + A2 * D2 := by
    rw [hA1, hA2, hD1, hD2]
    linear_combination (-((Q.1 - P.1) * w1 + (Q.2 - P.2) * w2)) * ca
  have i1 : B1 = A1 * x + A2 * y := by
    rw [hA1, hA2, hB1, hx, hy]
    linear_combination (-(w1 * Real.cos β + w2 * Real.sin β)) * ca
  have i2 : B2 = -(A1 * y) + A2 * x := by
    rw [hA1, hA2, hB2, hx, hy]
    linear_combination (-(-(w1 * Real.sin β) + w2 * Real.cos β)) * ca
  have hfP := hf P
  have hfQ := hf Q
  have main : A1 * D1 + A2 * D2 ≥ (|A1| + |A2| + |A1 * x + A2 * y| + |-(A1 * y) + A2 * x|) / 2 := by
    rw [← i0, ← i1, ← i2]
    rw [hfP] at kP
    rw [hfQ] at kQ
    linarith
  have hA : A1 ≠ 0 ∨ A2 ≠ 0 := by
    by_contra hc
    have hc' : A1 = 0 ∧ A2 = 0 := by
      constructor
      · by_contra h1; exact hc (Or.inl h1)
      · by_contra h2; exact hc (Or.inr h2)
    have e1 : w1 = 0 := by
      have : w1 = A1 * Real.cos α - A2 * Real.sin α := by
        rw [hA1, hA2]; linear_combination (-w1) * ca
      rw [this, hc'.1, hc'.2]; ring
    have e2 : w2 = 0 := by
      have : w2 = A1 * Real.sin α + A2 * Real.cos α := by
        rw [hA1, hA2]; linear_combination (-w2) * ca
      rw [this, hc'.1, hc'.2]; ring
    have k1 := hf1 P (by
      constructor <;> simp)
    have k2 := hf2 Q (by
      constructor <;> simp)
    rw [hf, e1, e2] at k1 k2
    linarith
  have hG : G α β = |x| + |y| := by
    unfold G
    rw [hx, hy]
  by_contra hcon
  have hcon' : ∀ n : ℝ × ℝ, (IsAx α n ∨ IsAx β n) →
      (Q.1 - P.1) * n.1 + (Q.2 - P.2) * n.2 < (1 + |x| + |y|) / 2 := by
    intro n hn
    by_contra h2
    exact hcon ⟨n, hn, by rw [hG, ← add_assoc]; exact not_lt.1 h2⟩
  have c1 := hcon' (Real.cos α, Real.sin α) (Or.inl (Or.inl rfl))
  have c2 := hcon' (-Real.cos α, -Real.sin α) (Or.inl (Or.inr (Or.inl rfl)))
  have c3 := hcon' (-Real.sin α, Real.cos α) (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
  have c4 := hcon' (Real.sin α, -Real.cos α) (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
  have c5 := hcon' (Real.cos β, Real.sin β) (Or.inr (Or.inl rfl))
  have c6 := hcon' (-Real.cos β, -Real.sin β) (Or.inr (Or.inr (Or.inl rfl)))
  have c7 := hcon' (-Real.sin β, Real.cos β) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have c8 := hcon' (Real.sin β, -Real.cos β) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  simp only at c1 c2 c3 c4 c5 c6 c7 c8
  have j1 : x * D1 + y * D2 = (Q.1 - P.1) * Real.cos β + (Q.2 - P.2) * Real.sin β := by
    rw [hx, hy, hD1, hD2]
    linear_combination ((Q.1 - P.1) * Real.cos β + (Q.2 - P.2) * Real.sin β) * ca
  have j2 : -(y * D1) + x * D2 = (Q.1 - P.1) * -Real.sin β + (Q.2 - P.2) * Real.cos β := by
    rw [hx, hy, hD1, hD2]
    linear_combination ((Q.1 - P.1) * -Real.sin β + (Q.2 - P.2) * Real.cos β) * ca
  have b1 : |D1| < (1 + |x| + |y|) / 2 := by
    rw [abs_lt]; constructor
    · rw [hD1]; linarith
    · rw [hD1]; linarith
  have b2 : |D2| < (1 + |x| + |y|) / 2 := by
    rw [abs_lt]; constructor
    · rw [hD2]; linarith
    · rw [hD2]; linarith
  have b3 : |x * D1 + y * D2| < (1 + |x| + |y|) / 2 := by
    rw [j1, abs_lt]; constructor <;> linarith
  have b4 : |-(y * D1) + x * D2| < (1 + |x| + |y|) / 2 := by
    rw [j2, abs_lt]; constructor <;> linarith
  have k := oct A1 A2 x y D1 D2 hA hxy b1 b2 b3 b4
  linarith

def d4 (x y : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  x.1.1 * y.1.1 + x.1.2 * y.1.2 + x.2.1 * y.2.1 + x.2.2 * y.2.2

theorem d4_cs (x y : (ℝ × ℝ) × (ℝ × ℝ)) : d4 x y ^ 2 ≤ d4 x x * d4 y y := by
  unfold d4
  nlinarith [sq_nonneg (x.1.1 * y.1.2 - x.1.2 * y.1.1), sq_nonneg (x.1.1 * y.2.1 - x.2.1 * y.1.1),
    sq_nonneg (x.1.1 * y.2.2 - x.2.2 * y.1.1), sq_nonneg (x.1.2 * y.2.1 - x.2.1 * y.1.2),
    sq_nonneg (x.1.2 * y.2.2 - x.2.2 * y.1.2), sq_nonneg (x.2.1 * y.2.2 - x.2.2 * y.2.1)]

theorem d4_self_nonneg (x : (ℝ × ℝ) × (ℝ × ℝ)) : 0 ≤ d4 x x := by
  unfold d4
  nlinarith [sq_nonneg x.1.1, sq_nonneg x.1.2, sq_nonneg x.2.1, sq_nonneg x.2.2]

theorem quad_nonneg (A B δ : ℝ) (hδ : 0 < δ)
    (h : ∀ t : ℝ, 0 < t → t ≤ δ → 0 ≤ A * t + B * t ^ 2) : 0 ≤ A := by
  by_contra hA
  have hA := not_le.1 hA
  have hb : 0 < |B| + 1 := by positivity
  set t := min δ (-A / (|B| + 1)) with ht
  have ht0 : 0 < t := lt_min hδ (div_pos (by linarith) hb)
  have ht1 : t ≤ δ := min_le_left _ _
  have ht2 : t ≤ -A / (|B| + 1) := min_le_right _ _
  have k := h t ht0 ht1
  have hB : B * t ^ 2 ≤ |B| * t ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)
  have k2 : |B| * t ≤ |B| * (-A / (|B| + 1)) := mul_le_mul_of_nonneg_left ht2 (abs_nonneg B)
  have k3 : |B| * (-A / (|B| + 1)) < -A := by
    rw [← mul_div_assoc, div_lt_iff₀ hb]
    nlinarith [abs_nonneg B]
  have k4 : A + |B| * t < 0 := by linarith
  have k5 : t * (A + |B| * t) < 0 := mul_neg_of_pos_of_neg ht0 k4
  nlinarith

set_option maxHeartbeats 1600000 in
theorem farkas (a1 a2 a3 g w : (ℝ × ℝ) × (ℝ × ℝ)) (hw1 : 0 < d4 a1 w) (hw2 : 0 < d4 a2 w)
    (hw3 : 0 < d4 a3 w)
    (h : ∀ v, 0 ≤ d4 a1 v → 0 ≤ d4 a2 v → 0 ≤ d4 a3 v → 0 ≤ d4 g v) :
    ∃ l1 l2 l3 : ℝ, 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧
      ∀ v, d4 g v = l1 * d4 a1 v + l2 * d4 a2 v + l3 * d4 a3 v := by
  set c := min (d4 a1 w) (min (d4 a2 w) (d4 a3 w)) with hc
  have hc0 : 0 < c := lt_min hw1 (lt_min hw2 hw3)
  have hc1 : c ≤ d4 a1 w := min_le_left _ _
  have hc2 : c ≤ d4 a2 w := le_trans (min_le_right _ _) (min_le_left _ _)
  have hc3 : c ≤ d4 a3 w := le_trans (min_le_right _ _) (min_le_right _ _)
  have hgg := d4_self_nonneg g
  have hww := d4_self_nonneg w
  set R := 2 * (d4 g g + 1) * (d4 w w + 1) / c + 1 with hR
  have hRc : 2 * (d4 g g + 1) * (d4 w w + 1) ≤ R * c := by
    rw [hR, add_mul, div_mul_cancel₀ _ hc0.ne']
    linarith
  have hR0 : 0 < R := by
    rw [hR]
    have : 0 ≤ 2 * (d4 g g + 1) * (d4 w w + 1) / c := by positivity
    linarith
  let r : ℝ → ℝ → ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun x y z => g - (x • a1 + y • a2 + z • a3)
  let φ : ℝ × ℝ × ℝ → ℝ := fun l => d4 (r l.1 l.2.1 l.2.2) (r l.1 l.2.1 l.2.2)
  have hφc : Continuous φ := by
    simp only [φ, r, d4, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    fun_prop
  have hK : IsCompact (Set.Icc ((0 : ℝ), (0 : ℝ), (0 : ℝ)) (R, R, R)) := isCompact_Icc
  have hKne : (Set.Icc ((0 : ℝ), (0 : ℝ), (0 : ℝ)) (R, R, R)).Nonempty :=
    ⟨(0, 0, 0), by simp [Set.mem_Icc, Prod.le_def, hR0.le]⟩
  obtain ⟨⟨l1, l2, l3⟩, hlK, hlmin⟩ := hK.exists_isMinOn hKne hφc.continuousOn
  have hmin := isMinOn_iff.1 hlmin
  simp only [Set.mem_Icc, Prod.mk_le_mk] at hlK
  obtain ⟨⟨hl1, hl2, hl3⟩, hu1, hu2, hu3⟩ := hlK
  have expand : ∀ x y z : ℝ, φ (x, y, z) = d4 g g - 2 * (x * d4 a1 g + y * d4 a2 g + z * d4 a3 g) +
      d4 (x • a1 + y • a2 + z • a3) (x • a1 + y • a2 + z • a3) := by
    intro x y z
    simp only [φ, r, d4, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    ring
  have big : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → (R ≤ x ∨ R ≤ y ∨ R ≤ z) →
      d4 g g < φ (x, y, z) := by
    intro x y z hx hy hz hxyz
    set Y := x • a1 + y • a2 + z • a3 with hY
    have hYw : d4 Y w = x * d4 a1 w + y * d4 a2 w + z * d4 a3 w := by
      simp only [hY, d4, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hYg : d4 Y g = x * d4 a1 g + y * d4 a2 g + z * d4 a3 g := by
      simp only [hY, d4, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hRY : R * c ≤ d4 Y w := by
      rw [hYw]
      have e1 := mul_le_mul_of_nonneg_left hc1 hx
      have e2 := mul_le_mul_of_nonneg_left hc2 hy
      have e3 := mul_le_mul_of_nonneg_left hc3 hz
      have f1 : 0 ≤ x * c := mul_nonneg hx hc0.le
      have f2 : 0 ≤ y * c := mul_nonneg hy hc0.le
      have f3 : 0 ≤ z * c := mul_nonneg hz hc0.le
      rcases hxyz with h1 | h1 | h1
      · have := mul_le_mul_of_nonneg_right h1 hc0.le; linarith
      · have := mul_le_mul_of_nonneg_right h1 hc0.le; linarith
      · have := mul_le_mul_of_nonneg_right h1 hc0.le; linarith
    have hYY := d4_self_nonneg Y
    have cs1 := d4_cs Y w
    have cs2 := d4_cs Y g
    have hpos : 0 < 2 * (d4 g g + 1) * (d4 w w + 1) := by positivity
    have q1 : (2 * (d4 g g + 1) * (d4 w w + 1)) ^ 2 ≤ d4 Y Y * d4 w w := by
      have : (2 * (d4 g g + 1) * (d4 w w + 1)) ^ 2 ≤ d4 Y w ^ 2 := by
        apply pow_le_pow_left₀ hpos.le
        linarith
      linarith
    have q2 : 4 * (d4 g g + 1) ≤ d4 Y Y := by
      by_contra hq
      have hq := not_le.1 hq
      have : d4 Y Y * d4 w w ≤ 4 * (d4 g g + 1) * d4 w w :=
        mul_le_mul_of_nonneg_right hq.le hww
      nlinarith
    have q3 : 2 * d4 Y g < d4 Y Y := by
      by_contra hq
      have hq := not_lt.1 hq
      have hY0 : 0 < d4 Y Y := by linarith
      have : d4 Y Y ^ 2 ≤ (2 * d4 Y g) ^ 2 := by
        apply pow_le_pow_left₀ hYY hq
      nlinarith
    rw [expand, ← hYg]
    linarith
  have hφ0 : φ (0, 0, 0) = d4 g g := by
    rw [expand]
    simp only [zero_smul, add_zero, zero_mul]
    simp [d4]
  have m0 := hmin (0, 0, 0) (by simp [Set.mem_Icc, Prod.le_def, hR0.le])
  rw [hφ0] at m0
  have lt1 : l1 < R := by
    by_contra hh
    have := big l1 l2 l3 hl1 hl2 hl3 (Or.inl (not_lt.1 hh))
    linarith
  have lt2 : l2 < R := by
    by_contra hh
    have := big l1 l2 l3 hl1 hl2 hl3 (Or.inr (Or.inl (not_lt.1 hh)))
    linarith
  have lt3 : l3 < R := by
    by_contra hh
    have := big l1 l2 l3 hl1 hl2 hl3 (Or.inr (Or.inr (not_lt.1 hh)))
    linarith
  set rs := r l1 l2 l3 with hrs
  have pert : ∀ (a : (ℝ × ℝ) × (ℝ × ℝ)) (t : ℝ),
      d4 (rs - t • a) (rs - t • a) = d4 rs rs - 2 * t * d4 rs a + t ^ 2 * d4 a a := by
    intro a t
    simp only [d4, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have r1 : ∀ t : ℝ, r (l1 + t) l2 l3 = rs - t • a1 := by
    intro t
    simp only [hrs, r, add_smul]
    abel
  have r2 : ∀ t : ℝ, r l1 (l2 + t) l3 = rs - t • a2 := by
    intro t
    simp only [hrs, r, add_smul]
    abel
  have r3 : ∀ t : ℝ, r l1 l2 (l3 + t) = rs - t • a3 := by
    intro t
    simp only [hrs, r, add_smul]
    abel
  have hφl : φ (l1, l2, l3) = d4 rs rs := rfl
  have up1 : d4 rs a1 ≤ 0 := by
    have := quad_nonneg (-2 * d4 rs a1) (d4 a1 a1) (R - l1) (by linarith) (by
      intro t ht htd
      have k := hmin (l1 + t, l2, l3) (by
        simp only [Set.mem_Icc, Prod.mk_le_mk]
        exact ⟨⟨by linarith, hl2, hl3⟩, by linarith, hu2, hu3⟩)
      have e : φ (l1 + t, l2, l3) = d4 (rs - t • a1) (rs - t • a1) := by
        show d4 (r (l1 + t) l2 l3) (r (l1 + t) l2 l3) = _
        rw [r1]
      rw [e, pert, hφl] at k
      linarith)
    linarith
  have up2 : d4 rs a2 ≤ 0 := by
    have := quad_nonneg (-2 * d4 rs a2) (d4 a2 a2) (R - l2) (by linarith) (by
      intro t ht htd
      have k := hmin (l1, l2 + t, l3) (by
        simp only [Set.mem_Icc, Prod.mk_le_mk]
        exact ⟨⟨hl1, by linarith, hl3⟩, hu1, by linarith, hu3⟩)
      have e : φ (l1, l2 + t, l3) = d4 (rs - t • a2) (rs - t • a2) := by
        show d4 (r l1 (l2 + t) l3) (r l1 (l2 + t) l3) = _
        rw [r2]
      rw [e, pert, hφl] at k
      linarith)
    linarith
  have up3 : d4 rs a3 ≤ 0 := by
    have := quad_nonneg (-2 * d4 rs a3) (d4 a3 a3) (R - l3) (by linarith) (by
      intro t ht htd
      have k := hmin (l1, l2, l3 + t) (by
        simp only [Set.mem_Icc, Prod.mk_le_mk]
        exact ⟨⟨hl1, hl2, by linarith⟩, hu1, hu2, by linarith⟩)
      have e : φ (l1, l2, l3 + t) = d4 (rs - t • a3) (rs - t • a3) := by
        show d4 (r l1 l2 (l3 + t)) (r l1 l2 (l3 + t)) = _
        rw [r3]
      rw [e, pert, hφl] at k
      linarith)
    linarith
  have cs1 : l1 * d4 rs a1 = 0 := by
    rcases hl1.lt_or_eq with hp | hz
    · have down : 0 ≤ d4 rs a1 := by
        have := quad_nonneg (2 * d4 rs a1) (d4 a1 a1) l1 hp (by
          intro t ht htd
          have k := hmin (l1 + -t, l2, l3) (by
            simp only [Set.mem_Icc, Prod.mk_le_mk]
            exact ⟨⟨by linarith, hl2, hl3⟩, by linarith, hu2, hu3⟩)
          have e : φ (l1 + -t, l2, l3) = d4 (rs - (-t) • a1) (rs - (-t) • a1) := by
            show d4 (r (l1 + -t) l2 l3) (r (l1 + -t) l2 l3) = _
            rw [r1]
          rw [e, pert, hφl] at k
          nlinarith)
        linarith
      have : d4 rs a1 = 0 := le_antisymm up1 down
      rw [this, mul_zero]
    · rw [← hz, zero_mul]
  have cs2 : l2 * d4 rs a2 = 0 := by
    rcases hl2.lt_or_eq with hp | hz
    · have down : 0 ≤ d4 rs a2 := by
        have := quad_nonneg (2 * d4 rs a2) (d4 a2 a2) l2 hp (by
          intro t ht htd
          have k := hmin (l1, l2 + -t, l3) (by
            simp only [Set.mem_Icc, Prod.mk_le_mk]
            exact ⟨⟨hl1, by linarith, hl3⟩, hu1, by linarith, hu3⟩)
          have e : φ (l1, l2 + -t, l3) = d4 (rs - (-t) • a2) (rs - (-t) • a2) := by
            show d4 (r l1 (l2 + -t) l3) (r l1 (l2 + -t) l3) = _
            rw [r2]
          rw [e, pert, hφl] at k
          nlinarith)
        linarith
      have : d4 rs a2 = 0 := le_antisymm up2 down
      rw [this, mul_zero]
    · rw [← hz, zero_mul]
  have cs3 : l3 * d4 rs a3 = 0 := by
    rcases hl3.lt_or_eq with hp | hz
    · have down : 0 ≤ d4 rs a3 := by
        have := quad_nonneg (2 * d4 rs a3) (d4 a3 a3) l3 hp (by
          intro t ht htd
          have k := hmin (l1, l2, l3 + -t) (by
            simp only [Set.mem_Icc, Prod.mk_le_mk]
            exact ⟨⟨hl1, hl2, by linarith⟩, hu1, hu2, by linarith⟩)
          have e : φ (l1, l2, l3 + -t) = d4 (rs - (-t) • a3) (rs - (-t) • a3) := by
            show d4 (r l1 l2 (l3 + -t)) (r l1 l2 (l3 + -t)) = _
            rw [r3]
          rw [e, pert, hφl] at k
          nlinarith)
        linarith
      have : d4 rs a3 = 0 := le_antisymm up3 down
      rw [this, mul_zero]
    · rw [← hz, zero_mul]
  have hneg := h (-rs) (by
      have : d4 a1 (-rs) = -d4 rs a1 := by
        simp only [d4, Prod.fst_neg, Prod.snd_neg]; ring
      rw [this]; linarith) (by
      have : d4 a2 (-rs) = -d4 rs a2 := by
        simp only [d4, Prod.fst_neg, Prod.snd_neg]; ring
      rw [this]; linarith) (by
      have : d4 a3 (-rs) = -d4 rs a3 := by
        simp only [d4, Prod.fst_neg, Prod.snd_neg]; ring
      rw [this]; linarith)
  have hgr : d4 g (-rs) = -d4 rs g := by
    simp only [d4, Prod.fst_neg, Prod.snd_neg]; ring
  have hrr : d4 rs rs = d4 rs g - (l1 * d4 rs a1 + l2 * d4 rs a2 + l3 * d4 rs a3) := by
    simp only [hrs, r, d4, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    ring
  have hzero : d4 rs rs = 0 := by
    have := d4_self_nonneg rs
    rw [hgr] at hneg
    linarith
  refine ⟨l1, l2, l3, hl1, hl2, hl3, ?_⟩
  intro v
  have h0 : rs.1.1 = 0 ∧ rs.1.2 = 0 ∧ rs.2.1 = 0 ∧ rs.2.2 = 0 := by
    unfold d4 at hzero
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      nlinarith [sq_nonneg rs.1.1, sq_nonneg rs.1.2, sq_nonneg rs.2.1, sq_nonneg rs.2.2]
  have e : d4 rs v = d4 g v - (l1 * d4 a1 v + l2 * d4 a2 v + l3 * d4 a3 v) := by
    simp only [hrs, r, d4, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    ring
  have e2 : d4 rs v = 0 := by
    unfold d4
    rw [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2]
    ring
  linarith

theorem side_ge (p1 p2 m1 m2 H : ℝ) (hm : m1 ^ 2 + m2 ^ 2 = 1) (hH : 1 ≤ H)
    (h : H ≤ p1 * m1 + p2 * m2) : 1 ≤ p1 ^ 2 + p2 ^ 2 := by
  have lag : (p1 * m1 + p2 * m2) ^ 2 + (p1 * m2 - p2 * m1) ^ 2 =
      (p1 ^ 2 + p2 ^ 2) * (m1 ^ 2 + m2 ^ 2) := by ring
  rw [hm, mul_one] at lag
  have h1 : 1 ≤ p1 * m1 + p2 * m2 := le_trans hH h
  nlinarith [sq_nonneg (p1 * m2 - p2 * m1)]

theorem subcrit (p1 p2 q1 q2 : ℝ) (hp : 1 ≤ p1 ^ 2 + p2 ^ 2) (hq : 1 ≤ q1 ^ 2 + q2 ^ 2)
    (hqp : 1 ≤ (q1 - p1) ^ 2 + (q2 - p2) ^ 2) (o1 : 0 ≤ p1 * q1 + p2 * q2)
    (o2 : 0 ≤ -p1 * (q1 - p1) + -p2 * (q2 - p2)) (o3 : 0 ≤ -q1 * (p1 - q1) + -q2 * (p2 - q2)) :
    p1 ^ 2 + p2 ^ 2 ≤ 2 * (p1 * q2 - p2 * q1) ^ 2 := by
  obtain ⟨L, hL⟩ : ∃ L, L = p1 ^ 2 + p2 ^ 2 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = p1 * q1 + p2 * q2 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = p1 * q2 - p2 * q1 := ⟨_, rfl⟩
  obtain ⟨Qn, hQ⟩ : ∃ Qn, Qn = q1 ^ 2 + q2 ^ 2 := ⟨_, rfl⟩
  have lag : a ^ 2 + D ^ 2 = L * Qn := by rw [ha, hD, hL, hQ]; ring
  have lag2 : (L - a) ^ 2 + D ^ 2 = L * ((q1 - p1) ^ 2 + (q2 - p2) ^ 2) := by
    rw [ha, hD, hL]; ring
  have hLa : 0 ≤ L - a := by
    have : -p1 * (q1 - p1) + -p2 * (q2 - p2) = L - a := by rw [hL, ha]; ring
    linarith
  have hQa : 0 ≤ Qn - a := by
    have : -q1 * (p1 - q1) + -q2 * (p2 - q2) = Qn - a := by rw [hQ, ha]; ring
    linarith
  have ha0 : 0 ≤ a := by rw [ha]; exact o1
  rw [← hL, ← hD]
  rw [← hL] at hp
  rw [← hQ] at hq
  by_contra hcon
  have hcon := not_le.1 hcon
  have hL0 : 0 < L := by linarith
  have h1 : L / 2 < a ^ 2 := by
    have : L ≤ L * Qn := by nlinarith
    linarith
  have h2 : L / 2 < (L - a) ^ 2 := by
    have : L ≤ L * ((q1 - p1) ^ 2 + (q2 - p2) ^ 2) := by nlinarith
    linarith
  have h3 : a * (L - a) ≤ D ^ 2 := by
    have : L * a ≤ L * Qn := mul_le_mul_of_nonneg_left (by linarith) hL0.le
    nlinarith
  have h4 : L / 2 < a * (L - a) := by
    have hpos : 0 ≤ a * (L - a) := mul_nonneg ha0 hLa
    have hsq : (L / 2) ^ 2 < (a * (L - a)) ^ 2 := by
      rw [mul_pow]
      have := mul_lt_mul'' h1 h2 (by positivity) (by positivity)
      nlinarith
    by_contra hh
    have hh := not_lt.1 hh
    have : (a * (L - a)) ^ 2 ≤ (L / 2) ^ 2 := pow_le_pow_left₀ hpos hh 2
    linarith
  linarith

theorem ev_pos (f : ℝ → ℝ) (hf : Continuous f) (h0 : 0 < f 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f t :=
  (continuousAt_const.eventually_lt hf.continuousAt h0).filter_mono nhdsWithin_le_nhds

theorem var_step (n1 n2 n3 : ℝ × ℝ) (H1 H2 H3 D0 P1 P2 Q1 Q2 : ℝ)
    (hmin : ∀ a b c d : ℝ, H1 ≤ a * n1.1 + b * n1.2 → H2 ≤ (c - a) * n2.1 + (d - b) * n2.2 →
      H3 ≤ -c * n3.1 + -d * n3.2 → 0 ≤ a * c + b * d → 0 ≤ -a * (c - a) + -b * (d - b) →
      0 ≤ -c * (a - c) + -d * (b - d) → 0 ≤ a * d - b * c → a * d - b * c ≤ D0 →
      P1 * Q2 - P2 * Q1 ≤ a * d - b * c)
    (c1 : H1 ≤ P1 * n1.1 + P2 * n1.2) (c2 : H2 ≤ (Q1 - P1) * n2.1 + (Q2 - P2) * n2.2)
    (c3 : H3 ≤ -Q1 * n3.1 + -Q2 * n3.2) (s1 : 0 < P1 * Q1 + P2 * Q2)
    (s2 : 0 < -P1 * (Q1 - P1) + -P2 * (Q2 - P2)) (s3 : 0 < -Q1 * (P1 - Q1) + -Q2 * (P2 - Q2))
    (hD : 0 < P1 * Q2 - P2 * Q1) (hDD : P1 * Q2 - P2 * Q1 ≤ D0)
    (V1 V2 W1 W2 : ℝ) (h1 : 0 ≤ V1 * n1.1 + V2 * n1.2)
    (h2 : 0 ≤ (W1 - V1) * n2.1 + (W2 - V2) * n2.2) (h3 : 0 ≤ -W1 * n3.1 + -W2 * n3.2) :
    0 ≤ V1 * Q2 - V2 * Q1 + P1 * W2 - P2 * W1 := by
  by_contra hneg
  have hneg := not_le.1 hneg
  have E1 := ev_pos (fun t => (P1 + t * V1) * (Q1 + t * W1) + (P2 + t * V2) * (Q2 + t * W2))
    (by fun_prop) (by simpa using s1)
  have E2 := ev_pos (fun t => -(P1 + t * V1) * ((Q1 + t * W1) - (P1 + t * V1)) +
      -(P2 + t * V2) * ((Q2 + t * W2) - (P2 + t * V2))) (by fun_prop) (by simpa using s2)
  have E3 := ev_pos (fun t => -(Q1 + t * W1) * ((P1 + t * V1) - (Q1 + t * W1)) +
      -(Q2 + t * W2) * ((P2 + t * V2) - (Q2 + t * W2))) (by fun_prop) (by simpa using s3)
  have E4 := ev_pos (fun t => (P1 + t * V1) * (Q2 + t * W2) - (P2 + t * V2) * (Q1 + t * W1))
    (by fun_prop) (by simpa using hD)
  have E5 := ev_pos (fun t => -((V1 * Q2 - V2 * Q1 + P1 * W2 - P2 * W1) + t * (V1 * W2 - V2 * W1)))
    (by fun_prop) (by simpa using hneg)
  obtain ⟨t, ⟨⟨k1, k2⟩, ⟨k3, k4⟩, k5, ht⟩⟩ :=
    ((E1.and E2).and ((E3.and E4).and (E5.and self_mem_nhdsWithin))).exists
  have ht : 0 < t := ht
  have iD : (P1 + t * V1) * (Q2 + t * W2) - (P2 + t * V2) * (Q1 + t * W1) =
      (P1 * Q2 - P2 * Q1) + t * ((V1 * Q2 - V2 * Q1 + P1 * W2 - P2 * W1) + t * (V1 * W2 - V2 * W1)) := by
    ring
  have kneg : t * ((V1 * Q2 - V2 * Q1 + P1 * W2 - P2 * W1) + t * (V1 * W2 - V2 * W1)) < 0 :=
    mul_neg_of_pos_of_neg ht (by linarith)
  have m := hmin (P1 + t * V1) (P2 + t * V2) (Q1 + t * W1) (Q2 + t * W2)
    (by
      have e : (P1 + t * V1) * n1.1 + (P2 + t * V2) * n1.2 =
          (P1 * n1.1 + P2 * n1.2) + t * (V1 * n1.1 + V2 * n1.2) := by ring
      have := mul_nonneg ht.le h1
      linarith)
    (by
      have e : ((Q1 + t * W1) - (P1 + t * V1)) * n2.1 + ((Q2 + t * W2) - (P2 + t * V2)) * n2.2 =
          ((Q1 - P1) * n2.1 + (Q2 - P2) * n2.2) + t * ((W1 - V1) * n2.1 + (W2 - V2) * n2.2) := by
        ring
      have := mul_nonneg ht.le h2
      linarith)
    (by
      have e : -(Q1 + t * W1) * n3.1 + -(Q2 + t * W2) * n3.2 =
          (-Q1 * n3.1 + -Q2 * n3.2) + t * (-W1 * n3.1 + -W2 * n3.2) := by ring
      have := mul_nonneg ht.le h3
      linarith)
    k1.le k2.le k3.le k4.le (by linarith)
  linarith

theorem coord_bound (a b : ℝ) (h : a ^ 2 + b ^ 2 ≤ 2) : -2 ≤ a ∧ a ≤ 2 ∧ -2 ≤ b ∧ b ≤ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg a, sq_nonneg b]

set_option maxHeartbeats 1600000 in
theorem frozen (n1 n2 n3 : ℝ × ℝ) (H1 H2 H3 : ℝ)
    (hn1 : n1.1 ^ 2 + n1.2 ^ 2 = 1) (hn2 : n2.1 ^ 2 + n2.2 ^ 2 = 1)
    (hn3 : n3.1 ^ 2 + n3.2 ^ 2 = 1)
    (hH1 : 1 ≤ H1) (hH2 : 1 ≤ H2) (hH3 : 1 ≤ H3) (p0 q0 : ℝ × ℝ)
    (b1 : H1 ≤ p0.1 * n1.1 + p0.2 * n1.2)
    (b2 : H2 ≤ (q0.1 - p0.1) * n2.1 + (q0.2 - p0.2) * n2.2)
    (b3 : H3 ≤ -q0.1 * n3.1 + -q0.2 * n3.2)
    (o1 : 0 ≤ p0.1 * q0.1 + p0.2 * q0.2)
    (o2 : 0 ≤ -p0.1 * (q0.1 - p0.1) + -p0.2 * (q0.2 - p0.2))
    (o3 : 0 ≤ -q0.1 * (p0.1 - q0.1) + -q0.2 * (p0.2 - q0.2))
    (hD0 : 0 ≤ p0.1 * q0.2 - p0.2 * q0.1) (hD1 : p0.1 * q0.2 - p0.2 * q0.1 < 1) :
    ∃ l1 l2 l3 T1 T2 T3 : ℝ, 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧ H1 ≤ T1 ∧ H2 ≤ T2 ∧ H3 ≤ T3 ∧
      T1 = l2 * (n1.1 * n2.2 - n1.2 * n2.1) + l3 * (n3.1 * n1.2 - n3.2 * n1.1) ∧
      T2 = l3 * (n2.1 * n3.2 - n2.2 * n3.1) + l1 * (n1.1 * n2.2 - n1.2 * n2.1) ∧
      T3 = l1 * (n3.1 * n1.2 - n3.2 * n1.1) + l2 * (n2.1 * n3.2 - n2.2 * n3.1) ∧
      l1 * T1 + l2 * T2 + l3 * T3 < 2 := by
  set D0 := p0.1 * q0.2 - p0.2 * q0.1 with hD0def
  let S : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {x | H1 ≤ x.1.1 * n1.1 + x.1.2 * n1.2 ∧
      H2 ≤ (x.2.1 - x.1.1) * n2.1 + (x.2.2 - x.1.2) * n2.2 ∧
      H3 ≤ -x.2.1 * n3.1 + -x.2.2 * n3.2 ∧
      0 ≤ x.1.1 * x.2.1 + x.1.2 * x.2.2 ∧
      0 ≤ -x.1.1 * (x.2.1 - x.1.1) + -x.1.2 * (x.2.2 - x.1.2) ∧
      0 ≤ -x.2.1 * (x.1.1 - x.2.1) + -x.2.2 * (x.1.2 - x.2.2) ∧
      0 ≤ x.1.1 * x.2.2 - x.1.2 * x.2.1 ∧ x.1.1 * x.2.2 - x.1.2 * x.2.1 ≤ D0}
  have hS : ∀ x ∈ S, x.1.1 ^ 2 + x.1.2 ^ 2 ≤ 2 * (x.1.1 * x.2.2 - x.1.2 * x.2.1) ^ 2 ∧
      x.2.1 ^ 2 + x.2.2 ^ 2 ≤ 2 * (x.1.1 * x.2.2 - x.1.2 * x.2.1) ^ 2 ∧
      (x.2.1 - x.1.1) ^ 2 + (x.2.2 - x.1.2) ^ 2 ≤ 2 * (x.1.1 * x.2.2 - x.1.2 * x.2.1) ^ 2 ∧
      1 ≤ x.1.1 ^ 2 + x.1.2 ^ 2 ∧ 1 ≤ x.2.1 ^ 2 + x.2.2 ^ 2 ∧
      1 ≤ (x.2.1 - x.1.1) ^ 2 + (x.2.2 - x.1.2) ^ 2 := by
    intro x hx
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hx
    have l1 := side_ge x.1.1 x.1.2 n1.1 n1.2 H1 hn1 hH1 c1
    have l2 := side_ge (x.2.1 - x.1.1) (x.2.2 - x.1.2) n2.1 n2.2 H2 hn2 hH2 c2
    have l3' := side_ge (-x.2.1) (-x.2.2) n3.1 n3.2 H3 hn3 hH3 (by linarith)
    have l3 : 1 ≤ x.2.1 ^ 2 + x.2.2 ^ 2 := by rw [neg_sq, neg_sq] at l3'; exact l3'
    refine ⟨subcrit _ _ _ _ l1 l3 l2 c4 c5 c6, ?_, ?_, l1, l3, l2⟩
    · have e1 : (x.1.1 - x.2.1) ^ 2 + (x.1.2 - x.2.2) ^ 2 =
          (x.2.1 - x.1.1) ^ 2 + (x.2.2 - x.1.2) ^ 2 := by ring
      have e2 : x.2.1 * x.1.1 + x.2.2 * x.1.2 = x.1.1 * x.2.1 + x.1.2 * x.2.2 := by ring
      have k := subcrit x.2.1 x.2.2 x.1.1 x.1.2 l3 l1 (by rw [e1]; exact l2)
        (by rw [e2]; exact c4) c6 c5
      have e3 : (x.2.1 * x.1.2 - x.2.2 * x.1.1) ^ 2 = (x.1.1 * x.2.2 - x.1.2 * x.2.1) ^ 2 := by
        ring
      rw [e3] at k
      exact k
    · have e1 : (-x.1.1) ^ 2 + (-x.1.2) ^ 2 = x.1.1 ^ 2 + x.1.2 ^ 2 := by ring
      have e2 : (-x.1.1 - (x.2.1 - x.1.1)) ^ 2 + (-x.1.2 - (x.2.2 - x.1.2)) ^ 2 =
          x.2.1 ^ 2 + x.2.2 ^ 2 := by ring
      have e3 : (x.2.1 - x.1.1) * -x.1.1 + (x.2.2 - x.1.2) * -x.1.2 =
          -x.1.1 * (x.2.1 - x.1.1) + -x.1.2 * (x.2.2 - x.1.2) := by ring
      have e4 : -(x.2.1 - x.1.1) * (-x.1.1 - (x.2.1 - x.1.1)) +
          -(x.2.2 - x.1.2) * (-x.1.2 - (x.2.2 - x.1.2)) =
          -x.2.1 * (x.1.1 - x.2.1) + -x.2.2 * (x.1.2 - x.2.2) := by ring
      have e5 : - -x.1.1 * (x.2.1 - x.1.1 - -x.1.1) + - -x.1.2 * (x.2.2 - x.1.2 - -x.1.2) =
          x.1.1 * x.2.1 + x.1.2 * x.2.2 := by ring
      have k := subcrit (x.2.1 - x.1.1) (x.2.2 - x.1.2) (-x.1.1) (-x.1.2) l2
        (by rw [e1]; exact l1) (by rw [e2]; exact l3) (by rw [e3]; exact c5) (by rw [e4]; exact c6)
        (by rw [e5]; exact c4)
      have e6 : ((x.2.1 - x.1.1) * -x.1.2 - (x.2.2 - x.1.2) * -x.1.1) ^ 2 =
          (x.1.1 * x.2.2 - x.1.2 * x.2.1) ^ 2 := by ring
      rw [e6] at k
      exact k
  have hSclosed : IsClosed S := by
    simp only [S, Set.ofPred_and]
    repeat' apply IsClosed.inter
    all_goals exact isClosed_le (by fun_prop) (by fun_prop)
  have hsub : S ⊆ Set.Icc ((-2, -2), (-2, -2)) ((2, 2), (2, 2)) := by
    intro x hx
    obtain ⟨k1, k2, -, -, -, -⟩ := hS x hx
    obtain ⟨-, -, -, -, -, -, c7, c8⟩ := hx
    have hD2 : (x.1.1 * x.2.2 - x.1.2 * x.2.1) ^ 2 ≤ 1 :=
      pow_le_one₀ c7 (by linarith)
    obtain ⟨a1, a2, a3, a4⟩ := coord_bound x.1.1 x.1.2 (by linarith)
    obtain ⟨a5, a6, a7, a8⟩ := coord_bound x.2.1 x.2.2 (by linarith)
    simp only [Set.mem_Icc]
    exact ⟨⟨⟨a1, a3⟩, a5, a7⟩, ⟨a2, a4⟩, a6, a8⟩
  have hcomp : IsCompact S := isCompact_Icc.of_isClosed_subset hSclosed hsub
  have hne : S.Nonempty := ⟨(p0, q0), b1, b2, b3, o1, o2, o3, hD0, le_refl _⟩
  have hcont : ContinuousOn (fun x : (ℝ × ℝ) × (ℝ × ℝ) => x.1.1 * x.2.2 - x.1.2 * x.2.1) S :=
    (by fun_prop : Continuous fun x : (ℝ × ℝ) × (ℝ × ℝ) => x.1.1 * x.2.2 - x.1.2 * x.2.1).continuousOn
  obtain ⟨⟨⟨P1, P2⟩, ⟨Q1, Q2⟩⟩, hxs, hmin⟩ := hcomp.exists_isMinOn hne hcont
  have hmin' := isMinOn_iff.1 hmin
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hS _ hxs
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hxs
  simp only at k1 k2 k3 k4 k5 k6 c1 c2 c3 c4 c5 c6 c7 c8
  have hDlt : P1 * Q2 - P2 * Q1 < 1 := lt_of_le_of_lt c8 hD1
  have hDpos : 0 < P1 * Q2 - P2 * Q1 := by
    rcases c7.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h] at k1
      linarith
  have s1 : 0 < P1 * Q1 + P2 * Q2 := by
    rcases c4.lt_or_eq with h | h
    · exact h
    · exfalso
      have lag : (P1 * Q1 + P2 * Q2) ^ 2 + (P1 * Q2 - P2 * Q1) ^ 2 =
          (P1 ^ 2 + P2 ^ 2) * (Q1 ^ 2 + Q2 ^ 2) := by ring
      rw [← h] at lag
      nlinarith
  have s2 : 0 < -P1 * (Q1 - P1) + -P2 * (Q2 - P2) := by
    rcases c5.lt_or_eq with h | h
    · exact h
    · exfalso
      have lag : (-P1 * (Q1 - P1) + -P2 * (Q2 - P2)) ^ 2 + (P1 * Q2 - P2 * Q1) ^ 2 =
          (P1 ^ 2 + P2 ^ 2) * ((Q1 - P1) ^ 2 + (Q2 - P2) ^ 2) := by ring
      rw [← h] at lag
      nlinarith
  have s3 : 0 < -Q1 * (P1 - Q1) + -Q2 * (P2 - Q2) := by
    rcases c6.lt_or_eq with h | h
    · exact h
    · exfalso
      have lag : (-Q1 * (P1 - Q1) + -Q2 * (P2 - Q2)) ^ 2 + (P1 * Q2 - P2 * Q1) ^ 2 =
          (Q1 ^ 2 + Q2 ^ 2) * ((Q1 - P1) ^ 2 + (Q2 - P2) ^ 2) := by ring
      rw [← h] at lag
      nlinarith
  have hvar : ∀ v : (ℝ × ℝ) × (ℝ × ℝ), 0 ≤ d4 ((n1.1, n1.2), (0, 0)) v →
      0 ≤ d4 ((-n2.1, -n2.2), (n2.1, n2.2)) v → 0 ≤ d4 ((0, 0), (-n3.1, -n3.2)) v →
      0 ≤ d4 ((Q2, -Q1), (-P2, P1)) v := by
    intro v h1 h2 h3
    obtain ⟨⟨V1, V2⟩, ⟨W1, W2⟩⟩ := v
    simp only [d4] at h1 h2 h3 ⊢
    have k := var_step n1 n2 n3 H1 H2 H3 D0 P1 P2 Q1 Q2 (fun a b c d e1 e2 e3 e4 e5 e6 e7 e8 =>
      hmin' ((a, b), (c, d)) ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩) c1 c2 c3 s1 s2 s3 hDpos c8
      V1 V2 W1 W2 (by linarith) (by linarith) (by linarith)
    linarith
  obtain ⟨l1, l2, l3, hl1, hl2, hl3, hl⟩ := farkas ((n1.1, n1.2), (0, 0))
    ((-n2.1, -n2.2), (n2.1, n2.2)) ((0, 0), (-n3.1, -n3.2)) ((Q2, -Q1), (-P2, P1))
    ((P1, P2), (Q1, Q2)) (by simp only [d4]; linarith) (by simp only [d4]; linarith)
    (by simp only [d4]; linarith) hvar
  have E1 := hl ((1, 0), (0, 0))
  have E2 := hl ((0, 1), (0, 0))
  have E3 := hl ((0, 0), (1, 0))
  have E4 := hl ((0, 0), (0, 1))
  have E5 := hl ((P1, P2), (Q1, Q2))
  simp only [d4] at E1 E2 E3 E4 E5
  refine ⟨l1, l2, l3, P1 * n1.1 + P2 * n1.2, (Q1 - P1) * n2.1 + (Q2 - P2) * n2.2,
    -Q1 * n3.1 + -Q2 * n3.2, hl1, hl2, hl3, c1, c2, c3, ?_, ?_, ?_, ?_⟩
  · linear_combination n1.1 * E4 - n1.2 * E3
  · linear_combination n2.1 * (-E2) - n2.1 * E4 + n2.2 * E1 + n2.2 * E3
  · linear_combination (-n3.1) * (-E2) - n3.2 * E1
  · linarith

theorem trans_alg (c s l1 l2 l3 T1 T2 T3 : ℝ) (hc : 0 < c) (hs : 0 < s)
    (hcs : c ^ 2 + s ^ 2 = 1) (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hl3 : 0 ≤ l3)
    (e1 : T1 = c * l2 + l3) (e2 : T2 = c * l1 + s * l3) (e3 : T3 = l1 + s * l2)
    (h1 : (1 + c + s) / 2 ≤ T1) (h2 : 1 ≤ T2) (h3 : 1 ≤ T3)
    (h23 : (1 + c + s) / 2 + 1 ≤ T2 + T3) :
    2 ≤ l1 * T1 + l2 * T2 + l3 * T3 := by
  have hc1 : c ≤ 1 := by nlinarith
  have hs1 : s ≤ 1 := by nlinarith
  have hsc : 1 - c ≤ s := by nlinarith
  have hK : 0 ≤ c ^ 2 + 2 * c + c * s + 5 * s - 3 := by nlinarith
  have iden : 2 * (1 + c + s) * ((1 + c + s) / 2 * l1 + l2 + l3 - 2) =
      s * (1 + c) * (T3 - 1) + (2 + s) * (T2 + T3 - (1 + c + s) / 2 - 1) +
        (1 + c) ^ 2 * (T1 - (1 + c + s) / 2) +
          c * (c ^ 2 + 2 * c + c * s + 5 * s - 3) / 2 := by
    rw [e1, e2, e3]
    linear_combination (1 / 2 + l1 - 2 * l2 - l3 - c * l2) * hcs
  have t1 : 0 ≤ s * (1 + c) * (T3 - 1) := by
    apply mul_nonneg (by positivity) (by linarith)
  have t2 : 0 ≤ (2 + s) * (T2 + T3 - (1 + c + s) / 2 - 1) := by
    apply mul_nonneg (by positivity) (by linarith)
  have t3 : 0 ≤ (1 + c) ^ 2 * (T1 - (1 + c + s) / 2) := by
    apply mul_nonneg (by positivity) (by linarith)
  have t4 : 0 ≤ c * (c ^ 2 + 2 * c + c * s + 5 * s - 3) / 2 := by
    apply div_nonneg (mul_nonneg hc.le hK) (by norm_num)
  have key : 2 ≤ (1 + c + s) / 2 * l1 + l2 + l3 := by
    have hpos : 0 < 2 * (1 + c + s) := by linarith
    by_contra hcon
    have hcon := not_le.1 hcon
    have : 2 * (1 + c + s) * ((1 + c + s) / 2 * l1 + l2 + l3 - 2) < 0 :=
      mul_neg_of_pos_of_neg hpos (by linarith)
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 hl1, mul_le_mul_of_nonneg_left h2 hl2,
    mul_le_mul_of_nonneg_left h3 hl3]

theorem wcs (x1 x2 x3 a1 a2 a3 : ℝ) (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3)
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3) :
    (x1 + x2 + x3) ^ 2 ≤ (x1 / a1 + x2 / a2 + x3 / a3) * (x1 * a1 + x2 * a2 + x3 * a3) := by
  set y1 := x1 / a1 with hy1
  set y2 := x2 / a2 with hy2
  set y3 := x3 / a3 with hy3
  have e1 : x1 = y1 * a1 := by rw [hy1]; field_simp
  have e2 : x2 = y2 * a2 := by rw [hy2]; field_simp
  have e3 : x3 = y3 * a3 := by rw [hy3]; field_simp
  have p1 : 0 ≤ y1 := div_nonneg hx1 ha1.le
  have p2 : 0 ≤ y2 := div_nonneg hx2 ha2.le
  have p3 : 0 ≤ y3 := div_nonneg hx3 ha3.le
  rw [e1, e2, e3]
  nlinarith [mul_nonneg (mul_nonneg p1 p2) (sq_nonneg (a1 - a2)),
    mul_nonneg (mul_nonneg p1 p3) (sq_nonneg (a1 - a3)),
    mul_nonneg (mul_nonneg p2 p3) (sq_nonneg (a2 - a3))]

theorem scalar1 (u v w : ℝ) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hu1 : u ≤ 1)
    (hv1 : v ≤ 1) (hw1 : w ≤ 1) (h : u * v + v * w + w * u = 1) :
    4 ≤ (1 + u) / (u + v) + (1 + v) / (v + w) + (1 + w) / (w + u) := by
  have huv : 0 < u + v := by linarith
  have hvw : 0 < v + w := by linarith
  have hwu : 0 < w + u := by linarith
  have r1 : (1 + u) / (u + v) = 1 + (1 - v) / (u + v) := by field_simp; ring
  have r2 : (1 + v) / (v + w) = 1 + (1 - w) / (v + w) := by field_simp; ring
  have r3 : (1 + w) / (w + u) = 1 + (1 - u) / (w + u) := by field_simp; ring
  rw [r1, r2, r3]
  have cs := wcs (1 - v) (1 - w) (1 - u) (u + v) (v + w) (w + u) (by linarith) (by linarith)
    (by linarith) huv hvw hwu
  set R := (1 - v) / (u + v) + (1 - w) / (v + w) + (1 - u) / (w + u) with hR
  have hRn : 0 ≤ R := by
    rw [hR]
    have := div_nonneg (show (0:ℝ) ≤ 1 - v by linarith) huv.le
    have := div_nonneg (show (0:ℝ) ≤ 1 - w by linarith) hvw.le
    have := div_nonneg (show (0:ℝ) ≤ 1 - u by linarith) hwu.le
    linarith
  set S := (1 - v) * (u + v) + (1 - w) * (v + w) + (1 - u) * (w + u) with hS
  set Tt := (1 - v) + (1 - w) + (1 - u) with hT
  have hST : Tt ^ 2 - S = 2 * (Tt - 1) ^ 2 := by rw [hS, hT]; nlinarith [h]
  have hSn : 0 ≤ S := by
    rw [hS]
    have := mul_nonneg (show (0:ℝ) ≤ 1 - v by linarith) huv.le
    have := mul_nonneg (show (0:ℝ) ≤ 1 - w by linarith) hvw.le
    have := mul_nonneg (show (0:ℝ) ≤ 1 - u by linarith) hwu.le
    linarith
  have hSp : 0 < S := by
    rcases hSn.lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      rw [← heq] at cs
      have hT0 : Tt = 0 := by nlinarith [sq_nonneg Tt]
      rw [hT] at hT0
      nlinarith
  have : 1 ≤ R := by
    by_contra hc
    have hc := not_le.1 hc
    nlinarith [sq_nonneg (Tt - 1)]
  linarith

theorem scalar2 (u v w : ℝ) (hu : 1 < u) (hv : 0 < v) (hw : 0 < w)
    (h : u * v + v * w + w * u = 1) :
    4 ≤ u * (1 + u) / (u + v) + (1 + v) / (v + w) + (1 + w) / (w + u) := by
  have hv1 : v < 1 := by nlinarith
  have hw1 : w < 1 := by nlinarith
  have hu0 : 0 < u := by linarith
  have huv : 0 < u + v := by linarith
  have hvw : 0 < v + w := by linarith
  have hwu : 0 < w + u := by linarith
  have a : u + (1 - v) / (1 + v) ≤ u * (1 + u) / (u + v) := by
    rw [← sub_nonneg]
    have hv' : (0:ℝ) < 1 + v := by linarith
    have : u * (1 + u) / (u + v) - (u + (1 - v) / (1 + v)) =
        v * (1 - v) * (u - 1) / ((u + v) * (1 + v)) := by
      field_simp
      ring
    rw [this]
    apply div_nonneg
    · exact mul_nonneg (mul_nonneg hv.le (by linarith)) (by linarith)
    · positivity
  have b : 1 / u ≤ (1 + w) / (w + u) := by
    rw [div_le_div_iff₀ hu0 hwu]
    nlinarith [mul_nonneg hw.le (sub_nonneg.2 hu.le)]
  have c : (1 + v) ^ 2 / (1 + v ^ 2) ≤ (1 + v) / (v + w) := by
    rw [div_le_div_iff₀ (by positivity) hvw]
    have : (v + w) * (1 + v) ≤ 1 + v ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.2 hu.le) hvw.le]
    nlinarith
  have d : 2 ≤ (1 + v) ^ 2 / (1 + v ^ 2) + (1 - v) / (1 + v) := by
    rw [div_add_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg v) (sub_nonneg.2 hv1.le)]
  have e : 2 ≤ u + 1 / u := by
    rw [← sub_nonneg]
    have : u + 1 / u - 2 = (u - 1) ^ 2 / u := by field_simp; ring
    rw [this]
    positivity
  linarith

theorem scalar (u v w : ℝ) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (h : u * v + v * w + w * u = 1) :
    4 ≤ (1 + u) * max 1 u / (u + v) + (1 + v) * max 1 v / (v + w) +
      (1 + w) * max 1 w / (w + u) := by
  by_cases hu1 : 1 < u
  · have hv1 : v < 1 := by nlinarith
    have hw1 : w < 1 := by nlinarith
    rw [max_eq_right hu1.le, max_eq_left hv1.le, max_eq_left hw1.le, mul_one, mul_one,
      mul_comm (1 + u) u]
    exact scalar2 u v w hu1 hv hw h
  by_cases hv1 : 1 < v
  · have hu1' : u < 1 := by nlinarith
    have hw1 : w < 1 := by nlinarith
    rw [max_eq_right hv1.le, max_eq_left hu1'.le, max_eq_left hw1.le, mul_one, mul_one,
      mul_comm (1 + v) v]
    have := scalar2 v w u hv1 hw hu (by linarith)
    linarith
  by_cases hw1 : 1 < w
  · have hu1' : u < 1 := by nlinarith
    have hv1' : v < 1 := by nlinarith
    rw [max_eq_right hw1.le, max_eq_left hu1'.le, max_eq_left hv1'.le, mul_one, mul_one,
      mul_comm (1 + w) w]
    have := scalar2 w u v hw1 hu hv (by linarith)
    linarith
  have hu1 := not_lt.1 hu1
  have hv1 := not_lt.1 hv1
  have hw1 := not_lt.1 hw1
  rw [max_eq_left hu1, max_eq_left hv1, max_eq_left hw1, mul_one, mul_one, mul_one]
  exact scalar1 u v w hu hv hw hu1 hv1 hw1 h

theorem excess (x1 y1 x2 y2 : ℝ) (h1 : x1 ^ 2 + y1 ^ 2 = 1) (h2 : x2 ^ 2 + y2 ^ 2 = 1) :
    |x1 * x2 + y1 * y2| + |x1 * y2 - y1 * x2| + 1 ≤ |x1| + |y1| + |x2| + |y2| := by
  have ha1 : |x1| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg y1]
  have hb1 : |y1| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg x1]
  set A := |x2 + y2| with hA
  set B := |x2 - y2| with hB
  have hAB : A ^ 2 + B ^ 2 = 2 := by
    rw [hA, hB, sq_abs, sq_abs]; nlinarith
  have hAm : A ≤ |x2| + |y2| := abs_add_le x2 y2
  have hBm : B ≤ |x2| + |y2| := by
    have := abs_sub x2 y2
    linarith
  have hA0 : 0 ≤ A := abs_nonneg _
  have hB0 : 0 ≤ B := abs_nonneg _
  have k1 : |x1| * A + |y1| * B + 1 ≤ |x1| + |y1| + |x2| + |y2| := by
    rcases le_total B A with hBA | hAB'
    · have hA1 : 1 ≤ A := by nlinarith
      have hB1 : B ≤ 1 := by nlinarith
      nlinarith [mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 hA1),
        mul_nonneg (abs_nonneg y1) (sub_nonneg.2 hB1)]
    · have hB1 : 1 ≤ B := by nlinarith
      have hA1 : A ≤ 1 := by nlinarith
      nlinarith [mul_nonneg (abs_nonneg x1) (sub_nonneg.2 hA1),
        mul_nonneg (sub_nonneg.2 hb1) (sub_nonneg.2 hB1)]
  have k2 : |x1| * B + |y1| * A + 1 ≤ |x1| + |y1| + |x2| + |y2| := by
    rcases le_total B A with hBA | hAB'
    · have hA1 : 1 ≤ A := by nlinarith
      have hB1 : B ≤ 1 := by nlinarith
      nlinarith [mul_nonneg (abs_nonneg x1) (sub_nonneg.2 hB1),
        mul_nonneg (sub_nonneg.2 hb1) (sub_nonneg.2 hA1)]
    · have hB1 : 1 ≤ B := by nlinarith
      have hA1 : A ≤ 1 := by nlinarith
      nlinarith [mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 hB1),
        mul_nonneg (abs_nonneg y1) (sub_nonneg.2 hA1)]
  have q1 : |x1 * (x2 + y2) + y1 * (y2 - x2)| ≤ |x1| * A + |y1| * B := by
    calc |x1 * (x2 + y2) + y1 * (y2 - x2)| ≤ |x1 * (x2 + y2)| + |y1 * (y2 - x2)| :=
          abs_add_le _ _
      _ = |x1| * A + |y1| * B := by rw [abs_mul, abs_mul, hA, hB, abs_sub_comm y2 x2]
  have q2 : |x1 * (x2 - y2) + y1 * (y2 + x2)| ≤ |x1| * B + |y1| * A := by
    calc |x1 * (x2 - y2) + y1 * (y2 + x2)| ≤ |x1 * (x2 - y2)| + |y1 * (y2 + x2)| :=
          abs_add_le _ _
      _ = |x1| * B + |y1| * A := by rw [abs_mul, abs_mul, hA, hB, add_comm y2 x2]
  rcases le_total 0 (x1 * x2 + y1 * y2) with hX | hX <;>
    rcases le_total 0 (x1 * y2 - y1 * x2) with hY | hY
  · rw [abs_of_nonneg hX, abs_of_nonneg hY]
    have : x1 * x2 + y1 * y2 + (x1 * y2 - y1 * x2) ≤ |x1 * (x2 + y2) + y1 * (y2 - x2)| := by
      have := le_abs_self (x1 * (x2 + y2) + y1 * (y2 - x2))
      linarith
    linarith
  · rw [abs_of_nonneg hX, abs_of_nonpos hY]
    have : x1 * x2 + y1 * y2 - (x1 * y2 - y1 * x2) ≤ |x1 * (x2 - y2) + y1 * (y2 + x2)| := by
      have := le_abs_self (x1 * (x2 - y2) + y1 * (y2 + x2))
      linarith
    linarith
  · rw [abs_of_nonpos hX, abs_of_nonneg hY]
    have : -(x1 * x2 + y1 * y2) + (x1 * y2 - y1 * x2) ≤ |x1 * (x2 - y2) + y1 * (y2 + x2)| := by
      have := neg_abs_le (x1 * (x2 - y2) + y1 * (y2 + x2))
      linarith
    linarith
  · rw [abs_of_nonpos hX, abs_of_nonpos hY]
    have : -(x1 * x2 + y1 * y2) - (x1 * y2 - y1 * x2) ≤ |x1 * (x2 + y2) + y1 * (y2 - x2)| := by
      have := neg_abs_le (x1 * (x2 + y2) + y1 * (y2 - x2))
      linarith
    linarith

theorem one_le_abs_add (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (hs : 0 ≤ s) : 1 ≤ |c| + s := by
  have hc := abs_nonneg c
  have e : (|c| + s) ^ 2 = c ^ 2 + s ^ 2 + 2 * (|c| * s) := by
    rw [add_sq, sq_abs]
    ring
  have h2 : 1 ≤ (|c| + s) ^ 2 := by
    rw [e, h]
    nlinarith [mul_nonneg hc hs]
  nlinarith

theorem half_angle (c s : ℝ) (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) :
    0 < (1 + c) / s ∧ s * (1 + ((1 + c) / s) ^ 2) = 2 * ((1 + c) / s) ∧
      c * (1 + ((1 + c) / s) ^ 2) = ((1 + c) / s) ^ 2 - 1 := by
  have hc : 0 < 1 + c := by nlinarith
  refine ⟨div_pos hc hs, ?_, ?_⟩
  · field_simp
    nlinarith
  · field_simp
    nlinarith

theorem hterm (q c s : ℝ) (hq : 0 < q) (k1 : s * (1 + q ^ 2) = 2 * q)
    (k2 : c * (1 + q ^ 2) = q ^ 2 - 1) :
    (1 + |c| + s) / 2 * (1 + q ^ 2) = (1 + q) * max 1 q := by
  have hp : 0 < 1 + q ^ 2 := by positivity
  have ha : |c| * (1 + q ^ 2) = |q ^ 2 - 1| := by
    rw [← k2, abs_mul, abs_of_pos hp]
  rcases le_total q 1 with h | h
  · rw [max_eq_left h]
    have : |q ^ 2 - 1| = 1 - q ^ 2 := by
      rw [abs_of_nonpos (by nlinarith)]
      ring
    nlinarith
  · rw [max_eq_right h]
    have : |q ^ 2 - 1| = q ^ 2 - 1 := by
      rw [abs_of_nonneg (by nlinarith)]
    nlinarith

theorem cyc_uvw (c1 s1 c2 s2 c3 s3 : ℝ) (hs1 : 0 < s1) (hs2 : 0 < s2) (hs3 : 0 < s3)
    (h1 : c1 ^ 2 + s1 ^ 2 = 1) (h2 : c2 ^ 2 + s2 ^ 2 = 1)
    (hc3 : c3 = c1 * c2 - s1 * s2) (hs3e : s3 = -(c1 * s2 + s1 * c2)) :
    ∃ u v w : ℝ, 0 < u ∧ 0 < v ∧ 0 < w ∧ u * v + v * w + w * u = 1 ∧
      s1 * (1 + u ^ 2) = 2 * u ∧ c1 * (1 + u ^ 2) = u ^ 2 - 1 ∧
      s2 * (1 + v ^ 2) = 2 * v ∧ c2 * (1 + v ^ 2) = v ^ 2 - 1 ∧
      s3 * (1 + w ^ 2) = 2 * w ∧ c3 * (1 + w ^ 2) = w ^ 2 - 1 := by
  have h3 : c3 ^ 2 + s3 ^ 2 = 1 := by
    rw [hc3, hs3e]
    linear_combination (c1 ^ 2 + s1 ^ 2) * h2 + h1
  obtain ⟨hu, k1, k1'⟩ := half_angle c1 s1 hs1 h1
  obtain ⟨hv, k2, k2'⟩ := half_angle c2 s2 hs2 h2
  obtain ⟨hw, k3, k3'⟩ := half_angle c3 s3 hs3 h3
  have hws : (1 + c3) / s3 * s3 = 1 + c3 := by field_simp
  generalize (1 + c1) / s1 = u at hu k1 k1'
  generalize (1 + c2) / s2 = v at hv k2 k2'
  generalize (1 + c3) / s3 = w at hw k3 k3' hws
  refine ⟨u, v, w, hu, hv, hw, ?_, k1, k1', k2, k2', k3, k3'⟩
  have hA : s3 * ((1 + u ^ 2) * (1 + v ^ 2)) = -2 * (u * v - 1) * (u + v) := by
    rw [hs3e]
    linear_combination (-(s2 * (1 + v ^ 2))) * k1' + (-(u ^ 2 - 1)) * k2 +
      (-(c2 * (1 + v ^ 2))) * k1 + (-(2 * u)) * k2'
  have hB : (1 + c3) * ((1 + u ^ 2) * (1 + v ^ 2)) = 2 * (u * v - 1) ^ 2 := by
    rw [hc3]
    linear_combination (c2 * (1 + v ^ 2)) * k1' + (u ^ 2 - 1) * k2' +
      (-(s2 * (1 + v ^ 2))) * k1 + (-(2 * u)) * k2
  have huv0 : 0 < u + v := by linarith
  have hneg : u * v - 1 < 0 := by
    have hp : 0 < s3 * ((1 + u ^ 2) * (1 + v ^ 2)) := by positivity
    rw [hA] at hp
    by_contra hc
    have hc := not_lt.1 hc
    have := mul_nonneg hc huv0.le
    linarith
  have e2 : w * (s3 * ((1 + u ^ 2) * (1 + v ^ 2))) =
      (1 + c3) * ((1 + u ^ 2) * (1 + v ^ 2)) := by
    rw [← hws]
    ring
  rw [hA, hB] at e2
  have e : (u * v - 1) * (w * (u + v) - (1 - u * v)) = 0 := by
    linear_combination (-1 / 2) * e2
  rcases mul_eq_zero.1 e with e | e
  · linarith
  · linarith

theorem cyc_main (c1 s1 c2 s2 c3 s3 l1 l2 l3 T1 T2 T3 : ℝ) (hs1 : 0 < s1) (hs2 : 0 < s2)
    (hs3 : 0 < s3) (h1 : c1 ^ 2 + s1 ^ 2 = 1) (h2 : c2 ^ 2 + s2 ^ 2 = 1)
    (hc3 : c3 = c1 * c2 - s1 * s2) (hs3e : s3 = -(c1 * s2 + s1 * c2))
    (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hl3 : 0 ≤ l3)
    (e1 : T1 = l2 * s1 + l3 * s3) (e2 : T2 = l3 * s2 + l1 * s1) (e3 : T3 = l1 * s3 + l2 * s2)
    (hT : ((1 + |c1| + s1) / 2 ≤ T1 ∧ (1 + |c2| + s2) / 2 ≤ T2 ∧ (1 + |c3| + s3) / 2 ≤ T3) ∨
      ((1 + |c3| + s3) / 2 ≤ T1 ∧ (1 + |c1| + s1) / 2 ≤ T2 ∧ (1 + |c2| + s2) / 2 ≤ T3)) :
    2 ≤ l1 * T1 + l2 * T2 + l3 * T3 := by
  have h3 : c3 ^ 2 + s3 ^ 2 = 1 := by
    rw [hc3, hs3e]
    linear_combination (c1 ^ 2 + s1 ^ 2) * h2 + h1
  obtain ⟨u, v, w, hu, hv, hw, hcon, k1, k1', k2, k2', k3, k3'⟩ :=
    cyc_uvw c1 s1 c2 s2 c3 s3 hs1 hs2 hs3 h1 h2 hc3 hs3e
  have q1 : 1 + u ^ 2 = (u + v) * (u + w) := by linear_combination (-1 : ℝ) * hcon
  have q2 : 1 + v ^ 2 = (v + w) * (v + u) := by linear_combination (-1 : ℝ) * hcon
  have q3 : 1 + w ^ 2 = (w + u) * (w + v) := by linear_combination (-1 : ℝ) * hcon
  have P1 : s1 * (u + v) * (u + w) = 2 * u := by rw [mul_assoc, ← q1]; exact k1
  have P2 : s2 * (v + w) * (v + u) = 2 * v := by rw [mul_assoc, ← q2]; exact k2
  have P3 : s3 * (w + u) * (w + v) = 2 * w := by rw [mul_assoc, ← q3]; exact k3
  have huv : 0 < u + v := by linarith
  have hvw : 0 < v + w := by linarith
  have hwu : 0 < w + u := by linarith
  have K1 : s1 * (u + v) + s3 * (v + w) = 2 := by
    apply mul_left_cancel₀ (show u + w ≠ 0 by linarith)
    linear_combination P1 + P3
  have K2 : s1 * (u + w) + s2 * (v + w) = 2 := by
    apply mul_left_cancel₀ (show u + v ≠ 0 by linarith)
    linear_combination P1 + P2
  have K3 : s3 * (u + w) + s2 * (u + v) = 2 := by
    apply mul_left_cancel₀ (show v + w ≠ 0 by linarith)
    linear_combination P3 + P2
  have W : 2 * (l1 + l2 + l3) = T1 * (u + w) + T2 * (u + v) + T3 * (v + w) := by
    rw [e1, e2, e3]
    linear_combination (-l1) * K1 + (-l2) * K2 + (-l3) * K3
  have g1 := hterm u c1 s1 hu k1 k1'
  have g2 := hterm v c2 s2 hv k2 k2'
  have g3 := hterm w c3 s3 hw k3 k3'
  have m1 := one_le_abs_add c1 s1 h1 hs1.le
  have m2 := one_le_abs_add c2 s2 h2 hs2.le
  have m3 := one_le_abs_add c3 s3 h3 hs3.le
  have hsum : 2 ≤ l1 + l2 + l3 := by
    rcases hT with ⟨t1, t2, t3⟩ | ⟨t1, t2, t3⟩
    · have a1 := mul_le_mul_of_nonneg_right t1 hwu.le
      have a2 := mul_le_mul_of_nonneg_right t2 huv.le
      have a3 := mul_le_mul_of_nonneg_right t3 hvw.le
      have sc := scalar u v w hu hv hw hcon
      have b1 : (1 + |c1| + s1) / 2 * (w + u) = (1 + u) * max 1 u / (u + v) := by
        rw [eq_div_iff huv.ne', ← g1, q1]
        ring
      have b2 : (1 + |c2| + s2) / 2 * (u + v) = (1 + v) * max 1 v / (v + w) := by
        rw [eq_div_iff hvw.ne', ← g2, q2]
        ring
      have b3 : (1 + |c3| + s3) / 2 * (v + w) = (1 + w) * max 1 w / (w + u) := by
        rw [eq_div_iff hwu.ne', ← g3, q3]
        ring
      linarith
    · have a1 := mul_le_mul_of_nonneg_right t1 hwu.le
      have a2 := mul_le_mul_of_nonneg_right t2 huv.le
      have a3 := mul_le_mul_of_nonneg_right t3 hvw.le
      have sc := scalar w v u hw hv hu (by linarith)
      have b1 : (1 + |c3| + s3) / 2 * (w + u) = (1 + w) * max 1 w / (w + v) := by
        rw [eq_div_iff (by linarith), ← g3, q3]
        ring
      have b2 : (1 + |c1| + s1) / 2 * (u + v) = (1 + u) * max 1 u / (u + w) := by
        rw [eq_div_iff (by linarith), ← g1, q1]
        ring
      have b3 : (1 + |c2| + s2) / 2 * (v + w) = (1 + v) * max 1 v / (v + u) := by
        rw [eq_div_iff (by linarith), ← g2, q2]
        ring
      linarith
  have t1 : 1 ≤ T1 := by rcases hT with ⟨t1, -, -⟩ | ⟨t1, -, -⟩ <;> linarith
  have t2 : 1 ≤ T2 := by rcases hT with ⟨-, t2, -⟩ | ⟨-, t2, -⟩ <;> linarith
  have t3 : 1 ≤ T3 := by rcases hT with ⟨-, -, t3⟩ | ⟨-, -, t3⟩ <;> linarith
  have x1 := mul_le_mul_of_nonneg_left t1 hl1
  have x2 := mul_le_mul_of_nonneg_left t2 hl2
  have x3 := mul_le_mul_of_nonneg_left t3 hl3
  linarith

theorem nonpos_case (s1 s2 s3 l1 l2 l3 T1 T2 T3 : ℝ) (hs1 : s1 ≤ 1) (hs2 : s2 ≤ 1)
    (hs3 : s3 ≤ 1) (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hl3 : 0 ≤ l3)
    (e1 : T1 = l2 * s1 + l3 * s3) (e2 : T2 = l3 * s2 + l1 * s1) (e3 : T3 = l1 * s3 + l2 * s2)
    (t1 : 1 ≤ T1) (t2 : 1 ≤ T2) (t3 : 1 ≤ T3) (hneg : s1 ≤ 0 ∨ s2 ≤ 0 ∨ s3 ≤ 0) :
    2 ≤ l1 * T1 + l2 * T2 + l3 * T3 := by
  have hsum : 2 ≤ l1 + l2 + l3 := by
    rcases hneg with h | h | h
    · nlinarith [mul_le_mul_of_nonneg_left hs2 hl3, mul_nonpos_of_nonneg_of_nonpos hl1 h,
        mul_le_mul_of_nonneg_left hs3 hl1, mul_le_mul_of_nonneg_left hs2 hl2]
    · nlinarith [mul_le_mul_of_nonneg_left hs3 hl1, mul_nonpos_of_nonneg_of_nonpos hl2 h,
        mul_le_mul_of_nonneg_left hs1 hl2, mul_le_mul_of_nonneg_left hs3 hl3]
    · nlinarith [mul_le_mul_of_nonneg_left hs1 hl2, mul_nonpos_of_nonneg_of_nonpos hl3 h,
        mul_le_mul_of_nonneg_left hs2 hl3, mul_le_mul_of_nonneg_left hs1 hl1]
  nlinarith [mul_le_mul_of_nonneg_left t1 hl1, mul_le_mul_of_nonneg_left t2 hl2,
    mul_le_mul_of_nonneg_left t3 hl3]

theorem perp_of (x1 x2 z1 z2 : ℝ) (hx : x1 ^ 2 + x2 ^ 2 = 1) (hz : z1 ^ 2 + z2 ^ 2 = 1)
    (hor : x1 * z1 + x2 * z2 = 0 ∨ x1 * z2 - x2 * z1 = 0) (hpos : 0 < z1 * x2 - z2 * x1) :
    z1 = x2 ∧ z2 = -x1 := by
  rcases hor with h | h
  · have hd : (z1 * x2 - z2 * x1) ^ 2 = 1 := by nlinarith
    have hd1 : z1 * x2 - z2 * x1 = 1 := by nlinarith
    have hsq : (z1 - x2) ^ 2 + (z2 + x1) ^ 2 = 0 := by nlinarith
    constructor <;> nlinarith [sq_nonneg (z1 - x2), sq_nonneg (z2 + x1)]
  · exfalso
    linarith

theorem ax_unit (t : ℝ) (n : ℝ × ℝ) (h : IsAx t n) : n.1 ^ 2 + n.2 ^ 2 = 1 := by
  have := Real.sin_sq_add_cos_sq t
  rcases h with rfl | rfl | rfl | rfl <;> simp only [neg_sq] <;> linarith

theorem ax_same (t : ℝ) (n m : ℝ × ℝ) (hn : IsAx t n) (hm : IsAx t m) :
    n.1 * m.1 + n.2 * m.2 = 0 ∨ n.1 * m.2 - n.2 * m.1 = 0 := by
  rcases hn with rfl | rfl | rfl | rfl <;> rcases hm with rfl | rfl | rfl | rfl <;>
    first
    | (left; ring1)
    | (right; ring1)

theorem absum (X Y X' Y' : ℝ) (h : (X' ^ 2 = X ^ 2 ∧ Y' ^ 2 = Y ^ 2) ∨ (X' ^ 2 = Y ^ 2 ∧ Y' ^ 2 = X ^ 2)) :
    |X'| + |Y'| = |X| + |Y| := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [sq_eq_sq_iff_abs_eq_abs] at h1 h2
    rw [h1, h2]
  · rw [sq_eq_sq_iff_abs_eq_abs] at h1 h2
    rw [h1, h2, add_comm]

theorem ax_G (t u : ℝ) (n m : ℝ × ℝ) (hn : IsAx t n) (hm : IsAx u m) :
    |n.1 * m.1 + n.2 * m.2| + |n.1 * m.2 - n.2 * m.1| = G t u := by
  unfold G
  apply absum
  rcases hn with rfl | rfl | rfl | rfl <;> rcases hm with rfl | rfl | rfl | rfl <;>
    first
    | (left; constructor <;> ring1)
    | (right; constructor <;> ring1)

theorem G_ge (a b : ℝ) : 1 ≤ G a b := by
  unfold G
  set x := Real.cos a * Real.cos b + Real.sin a * Real.sin b
  set y := Real.cos a * Real.sin b - Real.sin a * Real.cos b
  have hxy : x ^ 2 + y ^ 2 = 1 := by
    have h1 := Real.sin_sq_add_cos_sq a
    have h2 := Real.sin_sq_add_cos_sq b
    have : x ^ 2 + y ^ 2 = (Real.sin a ^ 2 + Real.cos a ^ 2) * (Real.sin b ^ 2 + Real.cos b ^ 2) := by
      ring
    rw [this, h1, h2]
    ring
  have hx := abs_nonneg x
  have hy := abs_nonneg y
  have : (|x| + |y|) ^ 2 ≥ 1 := by
    have e : (|x| + |y|) ^ 2 = x ^ 2 + y ^ 2 + 2 * (|x| * |y|) := by
      rw [add_sq, sq_abs, sq_abs]
      ring
    rw [e, hxy]
    nlinarith [mul_nonneg hx hy]
  nlinarith

theorem G_excess (a b c : ℝ) : G a b + 1 ≤ G b c + G c a := by
  have hc := Real.sin_sq_add_cos_sq c
  have ha := Real.sin_sq_add_cos_sq a
  have hb := Real.sin_sq_add_cos_sq b
  set x1 := Real.cos a * Real.cos c + Real.sin a * Real.sin c with hx1
  set y1 := Real.cos c * Real.sin a - Real.sin c * Real.cos a with hy1
  set x2 := Real.cos b * Real.cos c + Real.sin b * Real.sin c with hx2
  set y2 := Real.cos c * Real.sin b - Real.sin c * Real.cos b with hy2
  have n1 : x1 ^ 2 + y1 ^ 2 = 1 := by
    have : x1 ^ 2 + y1 ^ 2 = (Real.sin a ^ 2 + Real.cos a ^ 2) * (Real.sin c ^ 2 + Real.cos c ^ 2) := by
      rw [hx1, hy1]; ring
    rw [this, ha, hc]; ring
  have n2 : x2 ^ 2 + y2 ^ 2 = 1 := by
    have : x2 ^ 2 + y2 ^ 2 = (Real.sin b ^ 2 + Real.cos b ^ 2) * (Real.sin c ^ 2 + Real.cos c ^ 2) := by
      rw [hx2, hy2]; ring
    rw [this, hb, hc]; ring
  have ex := excess x1 y1 x2 y2 n1 n2
  have i1 : x1 * x2 + y1 * y2 = Real.cos a * Real.cos b + Real.sin a * Real.sin b := by
    rw [hx1, hy1, hx2, hy2]
    linear_combination (Real.cos a * Real.cos b + Real.sin a * Real.sin b) * hc
  have i2 : x1 * y2 - y1 * x2 = Real.cos a * Real.sin b - Real.sin a * Real.cos b := by
    rw [hx1, hy1, hx2, hy2]
    linear_combination (Real.cos a * Real.sin b - Real.sin a * Real.cos b) * hc
  have j1 : G b c = |x2| + |y2| := by
    unfold G
    rw [hx2, hy2]
    congr 1
    rw [← abs_neg]
    congr 1
    ring
  have j2 : G c a = |x1| + |y1| := by
    unfold G
    rw [hx1, hy1]
    congr 1
    · congr 1; ring
  have j3 : G a b = |x1 * x2 + y1 * y2| + |x1 * y2 - y1 * x2| := by
    unfold G
    rw [i1, i2]
  rw [j1, j2, j3]
  linarith

theorem sin_le_one' (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : s ≤ 1 := by
  nlinarith [sq_nonneg c, sq_nonneg (s - 1)]

theorem close (α β γ : ℝ) (n1 n2 n3 : ℝ × ℝ) (l1 l2 l3 T1 T2 T3 : ℝ)
    (o1 : IsAx α n1 ∨ IsAx β n1) (o2 : IsAx β n2 ∨ IsAx γ n2) (o3 : IsAx γ n3 ∨ IsAx α n3)
    (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hl3 : 0 ≤ l3)
    (t1 : (1 + G α β) / 2 ≤ T1) (t2 : (1 + G β γ) / 2 ≤ T2) (t3 : (1 + G γ α) / 2 ≤ T3)
    (e1 : T1 = l2 * (n1.1 * n2.2 - n1.2 * n2.1) + l3 * (n3.1 * n1.2 - n3.2 * n1.1))
    (e2 : T2 = l3 * (n2.1 * n3.2 - n2.2 * n3.1) + l1 * (n1.1 * n2.2 - n1.2 * n2.1))
    (e3 : T3 = l1 * (n3.1 * n1.2 - n3.2 * n1.1) + l2 * (n2.1 * n3.2 - n2.2 * n3.1)) :
    2 ≤ l1 * T1 + l2 * T2 + l3 * T3 := by
  have hn1 : n1.1 ^ 2 + n1.2 ^ 2 = 1 := by rcases o1 with h | h <;> exact ax_unit _ _ h
  have hn2 : n2.1 ^ 2 + n2.2 ^ 2 = 1 := by rcases o2 with h | h <;> exact ax_unit _ _ h
  have hn3 : n3.1 ^ 2 + n3.2 ^ 2 = 1 := by rcases o3 with h | h <;> exact ax_unit _ _ h
  have g1 := G_ge α β
  have g2 := G_ge β γ
  have g3 := G_ge γ α
  have x12 := G_excess α β γ
  have x23 := G_excess β γ α
  have x31 := G_excess γ α β
  obtain ⟨c1, hc1⟩ : ∃ c : ℝ, c = n1.1 * n2.1 + n1.2 * n2.2 := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c : ℝ, c = n2.1 * n3.1 + n2.2 * n3.2 := ⟨_, rfl⟩
  obtain ⟨c3, hc3⟩ : ∃ c : ℝ, c = n3.1 * n1.1 + n3.2 * n1.2 := ⟨_, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ s : ℝ, s = n1.1 * n2.2 - n1.2 * n2.1 := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ s : ℝ, s = n2.1 * n3.2 - n2.2 * n3.1 := ⟨_, rfl⟩
  obtain ⟨s3, hs3⟩ : ∃ s : ℝ, s = n3.1 * n1.2 - n3.2 * n1.1 := ⟨_, rfl⟩
  rw [← hs1, ← hs3] at e1
  rw [← hs2, ← hs1] at e2
  rw [← hs3, ← hs2] at e3
  have u1 : c1 ^ 2 + s1 ^ 2 = 1 := by
    rw [hc1, hs1]
    linear_combination (n2.1 ^ 2 + n2.2 ^ 2) * hn1 + hn2
  have u2 : c2 ^ 2 + s2 ^ 2 = 1 := by
    rw [hc2, hs2]
    linear_combination (n3.1 ^ 2 + n3.2 ^ 2) * hn2 + hn3
  have u3 : c3 ^ 2 + s3 ^ 2 = 1 := by
    rw [hc3, hs3]
    linear_combination (n1.1 ^ 2 + n1.2 ^ 2) * hn3 + hn1
  have r3 : c3 = c1 * c2 - s1 * s2 := by
    rw [hc1, hc2, hc3, hs1, hs2]
    linear_combination (-(n3.1 * n1.1 + n3.2 * n1.2)) * hn2
  have r3' : s3 = -(c1 * s2 + s1 * c2) := by
    rw [hc1, hc2, hs1, hs2, hs3]
    linear_combination (-(n3.1 * n1.2 - n3.2 * n1.1)) * hn2
  have sl1 := sin_le_one' c1 s1 u1
  have sl2 := sin_le_one' c2 s2 u2
  have sl3 := sin_le_one' c3 s3 u3
  have tt1 : 1 ≤ T1 := by linarith
  have tt2 : 1 ≤ T2 := by linarith
  have tt3 : 1 ≤ T3 := by linarith
  by_cases hneg : s1 ≤ 0 ∨ s2 ≤ 0 ∨ s3 ≤ 0
  · exact nonpos_case s1 s2 s3 l1 l2 l3 T1 T2 T3 sl1 sl2 sl3 hl1 hl2 hl3 e1 e2 e3 tt1 tt2 tt3 hneg
  have p1 : 0 < s1 := by
    by_contra h
    exact hneg (Or.inl (not_lt.1 h))
  have p2 : 0 < s2 := by
    by_contra h
    exact hneg (Or.inr (Or.inl (not_lt.1 h)))
  have p3 : 0 < s3 := by
    by_contra h
    exact hneg (Or.inr (Or.inr (not_lt.1 h)))
  rcases o1 with a1 | a1
  · rcases o2 with a2 | a2
    · rcases o3 with a3 | a3
      · have k1 := ax_G α β n1 n2 a1 a2
        have k2 := ax_G β γ n2 n3 a2 a3
        have k3 := ax_G γ α n3 n1 a3 a1
        rw [← hc1, ← hs1, abs_of_pos p1] at k1
        rw [← hc2, ← hs2, abs_of_pos p2] at k2
        rw [← hc3, ← hs3, abs_of_pos p3] at k3
        exact cyc_main c1 s1 c2 s2 c3 s3 l1 l2 l3 T1 T2 T3 p1 p2 p3 u1 u2 r3 r3' hl1 hl2 hl3
          e1 e2 e3 (Or.inl ⟨by linarith, by linarith, by linarith⟩)
      · obtain ⟨z1, z2⟩ := perp_of n1.1 n1.2 n3.1 n3.2 hn1 hn3 (ax_same α n1 n3 a1 a3)
          (by linarith)
        have q3 : s3 = 1 := by
          rw [hs3, z1, z2]
          linear_combination hn1
        have q1 : c1 = -s2 := by
          rw [hs2, hc1, z1, z2]
          ring
        have k1 := ax_G α β n1 n2 a1 a2
        rw [← hc1, ← hs1, abs_of_pos p1, q1, abs_neg, abs_of_pos p2] at k1
        exact trans_alg s1 s2 l1 l2 l3 T1 T2 T3 p1 p2
          (by rw [q1] at u1; linear_combination u1) hl1 hl2 hl3
          (by rw [e1, q3]; ring) (by rw [e2]; ring) (by rw [e3, q3]; ring)
          (by linarith) tt2 tt3 (by linarith)
    · rcases o3 with a3 | a3
      · obtain ⟨z1, z2⟩ := perp_of n3.1 n3.2 n2.1 n2.2 hn3 hn2 (ax_same γ n3 n2 a3 a2)
          (by linarith)
        have q2 : s2 = 1 := by
          rw [hs2, z1, z2]
          linear_combination hn3
        have q1 : c3 = -s1 := by
          rw [hs1, hc3, z1, z2]
          ring
        have k3 := ax_G γ α n3 n1 a3 a1
        rw [← hc3, ← hs3, abs_of_pos p3, q1, abs_neg, abs_of_pos p1] at k3
        have := trans_alg s3 s1 l3 l1 l2 T3 T1 T2 p3 p1
          (by rw [q1] at u3; linear_combination u3) hl3 hl1 hl2
          (by rw [e3, q2]; ring) (by rw [e1]; ring) (by rw [e2, q2]; ring)
          (by linarith) tt1 tt2 (by linarith)
        linarith
      · obtain ⟨z1, z2⟩ := perp_of n1.1 n1.2 n3.1 n3.2 hn1 hn3 (ax_same α n1 n3 a1 a3)
          (by linarith)
        have q3 : s3 = 1 := by
          rw [hs3, z1, z2]
          linear_combination hn1
        have q1 : c2 = -s1 := by
          rw [hs1, hc2, z1, z2]
          ring
        have hc : c1 = -s2 := by
          rw [hs2, hc1, z1, z2]
          ring
        have k3 := ax_G γ α n2 n3 a2 a3
        rw [← hc2, ← hs2, abs_of_pos p2, q1, abs_neg, abs_of_pos p1] at k3
        have := trans_alg s2 s1 l3 l2 l1 T3 T2 T1 p2 p1
          (by rw [hc] at u1; linear_combination u1) hl3 hl2 hl1
          (by rw [e3, q3]; ring) (by rw [e2]; ring) (by rw [e1, q3]; ring)
          (by linarith) tt2 tt1 (by linarith)
        linarith
  · rcases o2 with a2 | a2
    · rcases o3 with a3 | a3
      · obtain ⟨z1, z2⟩ := perp_of n2.1 n2.2 n1.1 n1.2 hn2 hn1 (ax_same β n2 n1 a2 a1)
          (by linarith)
        have q1 : s1 = 1 := by
          rw [hs1, z1, z2]
          linear_combination hn2
        have hc : c2 = -s3 := by
          rw [hs3, hc2, z1, z2]
          ring
        have k2 := ax_G β γ n2 n3 a2 a3
        rw [← hc2, ← hs2, abs_of_pos p2, hc, abs_neg, abs_of_pos p3] at k2
        have := trans_alg s2 s3 l2 l3 l1 T2 T3 T1 p2 p3
          (by rw [hc] at u2; linear_combination u2) hl2 hl3 hl1
          (by rw [e2, q1]; ring) (by rw [e3]; ring) (by rw [e1, q1]; ring)
          (by linarith) tt3 tt1 (by linarith)
        linarith
      · obtain ⟨z1, z2⟩ := perp_of n2.1 n2.2 n1.1 n1.2 hn2 hn1 (ax_same β n2 n1 a2 a1)
          (by linarith)
        have q1 : s1 = 1 := by
          rw [hs1, z1, z2]
          linear_combination hn2
        have hc : c3 = -s2 := by
          rw [hs2, hc3, z1, z2]
          ring
        have k1 := ax_G α β n3 n1 a3 a1
        rw [← hc3, ← hs3, abs_of_pos p3, hc, abs_neg, abs_of_pos p2] at k1
        have := trans_alg s3 s2 l1 l3 l2 T1 T3 T2 p3 p2
          (by rw [hc] at u3; linear_combination u3) hl1 hl3 hl2
          (by rw [e1, q1]; ring) (by rw [e3]; ring) (by rw [e2, q1]; ring)
          (by linarith) tt3 tt2 (by linarith)
        linarith
    · rcases o3 with a3 | a3
      · obtain ⟨z1, z2⟩ := perp_of n3.1 n3.2 n2.1 n2.2 hn3 hn2 (ax_same γ n3 n2 a3 a2)
          (by linarith)
        have q2 : s2 = 1 := by
          rw [hs2, z1, z2]
          linear_combination hn3
        have hc : c1 = -s3 := by
          rw [hs3, hc1, z1, z2]
          ring
        have k2 := ax_G β γ n1 n2 a1 a2
        rw [← hc1, ← hs1, abs_of_pos p1, hc, abs_neg, abs_of_pos p3] at k2
        have := trans_alg s1 s3 l2 l1 l3 T2 T1 T3 p1 p3
          (by rw [hc] at u1; linear_combination u1) hl2 hl1 hl3
          (by rw [e2, q2]; ring) (by rw [e1]; ring) (by rw [e3, q2]; ring)
          (by linarith) tt1 tt3 (by linarith)
        linarith
      · have k1 := ax_G α β n3 n1 a3 a1
        have k2 := ax_G β γ n1 n2 a1 a2
        have k3 := ax_G γ α n2 n3 a2 a3
        rw [← hc3, ← hs3, abs_of_pos p3] at k1
        rw [← hc1, ← hs1, abs_of_pos p1] at k2
        rw [← hc2, ← hs2, abs_of_pos p2] at k3
        exact cyc_main c1 s1 c2 s2 c3 s3 l1 l2 l3 T1 T2 T3 p1 p2 p3 u1 u2 r3 r3' hl1 hl2 hl3
          e1 e2 e3 (Or.inr ⟨by linarith, by linarith, by linarith⟩)

theorem main_pos (A B C : ℝ × ℝ) (α β γ : ℝ) (dAB : Disjoint (sqr A α) (sqr B β))
    (dBC : Disjoint (sqr B β) (sqr C γ)) (dCA : Disjoint (sqr C γ) (sqr A α))
    (h1 : 0 ≤ (B.1 - A.1) * (C.1 - A.1) + (B.2 - A.2) * (C.2 - A.2))
    (h2 : 0 ≤ (A.1 - B.1) * (C.1 - B.1) + (A.2 - B.2) * (C.2 - B.2))
    (h3 : 0 ≤ (A.1 - C.1) * (B.1 - C.1) + (A.2 - C.2) * (B.2 - C.2))
    (hD : 0 ≤ (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)) :
    1 ≤ (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1) := by
  by_contra hlt
  have hlt := not_le.1 hlt
  obtain ⟨n1, o1, b1⟩ := sat A B α β dAB
  obtain ⟨n2, o2, b2⟩ := sat B C β γ dBC
  obtain ⟨n3, o3, b3⟩ := sat C A γ α dCA
  have hn1 : n1.1 ^ 2 + n1.2 ^ 2 = 1 := by rcases o1 with h | h <;> exact ax_unit _ _ h
  have hn2 : n2.1 ^ 2 + n2.2 ^ 2 = 1 := by rcases o2 with h | h <;> exact ax_unit _ _ h
  have hn3 : n3.1 ^ 2 + n3.2 ^ 2 = 1 := by rcases o3 with h | h <;> exact ax_unit _ _ h
  have g1 := G_ge α β
  have g2 := G_ge β γ
  have g3 := G_ge γ α
  obtain ⟨l1, l2, l3, T1, T2, T3, hl1, hl2, hl3, t1, t2, t3, e1, e2, e3, hsum⟩ :=
    frozen n1 n2 n3 ((1 + G α β) / 2) ((1 + G β γ) / 2) ((1 + G γ α) / 2) hn1 hn2 hn3
      (by linarith) (by linarith) (by linarith) (B.1 - A.1, B.2 - A.2) (C.1 - A.1, C.2 - A.2)
      b1
      (by
        show (1 + G β γ) / 2 ≤ ((C.1 - A.1) - (B.1 - A.1)) * n2.1 + ((C.2 - A.2) - (B.2 - A.2)) * n2.2
        exact le_of_le_of_eq b2 (by ring))
      (by
        show (1 + G γ α) / 2 ≤ -(C.1 - A.1) * n3.1 + -(C.2 - A.2) * n3.2
        exact le_of_le_of_eq b3 (by ring))
      h1
      (by
        show 0 ≤ -(B.1 - A.1) * ((C.1 - A.1) - (B.1 - A.1)) +
          -(B.2 - A.2) * ((C.2 - A.2) - (B.2 - A.2))
        exact le_of_le_of_eq h2 (by ring))
      (by
        show 0 ≤ -(C.1 - A.1) * ((B.1 - A.1) - (C.1 - A.1)) +
          -(C.2 - A.2) * ((B.2 - A.2) - (C.2 - A.2))
        exact le_of_le_of_eq h3 (by ring))
      hD hlt
  have := close α β γ n1 n2 n3 l1 l2 l3 T1 T2 T3 o1 o2 o3 hl1 hl2 hl3 t1 t2 t3 e1 e2 e3
  linarith

theorem final :
    ∀ (A B C : ℝ × ℝ) (α β γ : ℝ),
      (let I : ℝ × ℝ → ℝ → Set (ℝ × ℝ) := fun c t =>
          {p | |(p.1 - c.1) * Real.cos t + (p.2 - c.2) * Real.sin t| < 1 / 2 ∧
            |(p.2 - c.2) * Real.cos t - (p.1 - c.1) * Real.sin t| < 1 / 2};
        Disjoint (I A α) (I B β) ∧ Disjoint (I A α) (I C γ) ∧ Disjoint (I B β) (I C γ)) →
      0 ≤ (B.1 - A.1) * (C.1 - A.1) + (B.2 - A.2) * (C.2 - A.2) →
      0 ≤ (A.1 - B.1) * (C.1 - B.1) + (A.2 - B.2) * (C.2 - B.2) →
      0 ≤ (A.1 - C.1) * (B.1 - C.1) + (A.2 - C.2) * (B.2 - C.2) →
      1 / 2 ≤ |(B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)| / 2 := by
  intro A B C α β γ hd h1 h2 h3
  obtain ⟨dAB, dAC, dBC⟩ := hd
  have eAB : Disjoint (sqr A α) (sqr B β) := dAB
  have eAC : Disjoint (sqr A α) (sqr C γ) := dAC
  have eBC : Disjoint (sqr B β) (sqr C γ) := dBC
  rcases le_or_gt 0 ((B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)) with hD | hD
  · have k := main_pos A B C α β γ eAB eBC eAC.symm h1 h2 h3 hD
    rw [abs_of_nonneg hD]
    linarith
  · have k := main_pos A C B α γ β eAC eBC.symm eAB.symm (by linarith) h3 h2 (by linarith)
    rw [abs_of_neg hD]
    linarith

end OMA.P_mo_512731

open OMA.P_mo_512731 in
theorem OMA.solution : type_of% @OMA.S_mo_512731.main := final
