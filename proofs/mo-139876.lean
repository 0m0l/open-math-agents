import OMAStatements.S_mo_139876
import Mathlib

open MeasureTheory Set in
open scoped NNReal ENNReal in
lemma OMA.mo139876_moment (μ : Measure (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (hf : Continuous f)
    (c : ℝ≥0) (lo hi : ℝ) (hlh : lo ≤ hi)
    (h : ∀ a b : ℝ, μ (f ⁻¹' Ioc a b) = c * volume (Ioc a b ∩ Icc lo hi)) :
    Integrable f μ ∧ ∫ x, f x ∂μ = c * ((hi ^ 2 - lo ^ 2) / 2) := by
  have hmap : (c : ℝ≥0∞) • volume.restrict (Icc lo hi) = μ.map f := by
    refine Measure.ext_of_Ioc' _ _ (fun a b _ => ?_) (fun a b _ => ?_)
    · rw [Measure.smul_apply, Measure.restrict_apply measurableSet_Ioc, smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top
        ((measure_mono inter_subset_left).trans_lt measure_Ioc_lt_top).ne
    · rw [Measure.map_apply hf.measurable measurableSet_Ioc, h, Measure.smul_apply,
        Measure.restrict_apply measurableSet_Ioc, smul_eq_mul]
  have hint : Integrable (fun t : ℝ => t) (μ.map f) := by
    rw [← hmap]
    exact (show Integrable (fun t : ℝ => t) (volume.restrict (Icc lo hi)) from
      continuous_id.integrableOn_Icc).smul_measure ENNReal.coe_ne_top
  constructor
  · exact (integrable_map_measure hint.aestronglyMeasurable hf.aemeasurable).mp hint
  · rw [← integral_map hf.aemeasurable hint.aestronglyMeasurable, ← hmap,
      integral_smul_measure, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hlh, integral_id]
    simp

lemma OMA.mo139876_cone_aux (A B Z1 Z2 N S : ℝ)
    (huu : 3 / 4 = A * A - A * B / 2 - B * A / 2 + B * B)
    (huz : 3 / 4 * S = A * Z1 - A * Z2 / 2 - B * Z1 / 2 + B * Z2)
    (hA : 1 / 2 ≤ A) (hB : 1 / 2 ≤ B) (hN : 0 ≤ N) (h1 : N ≤ 2 * Z1) (h2 : N ≤ 2 * Z2) :
    0 ≤ S := by
  have hB1 : B ≤ 1 := by nlinarith [sq_nonneg (A - B / 2)]
  have hA1 : A ≤ 1 := by nlinarith [sq_nonneg (B - A / 2)]
  have hal : 0 ≤ A - B / 2 := by linarith
  have hbe : 0 ≤ B - A / 2 := by linarith
  have hz0 : 0 ≤ Z1 := by linarith
  have hz0' : 0 ≤ Z2 := by linarith
  nlinarith [mul_nonneg hal hz0, mul_nonneg hbe hz0']

lemma OMA.mo139876_cone (z1 z2 u1 u2 p1 p2 q1 q2 : ℝ)
    (hp : p1 ^ 2 + p2 ^ 2 = 1) (hq : q1 ^ 2 + q2 ^ 2 = 1) (hpq : p1 * q1 + p2 * q2 = 1 / 2)
    (hu : u1 ^ 2 + u2 ^ 2 = 1)
    (hA : (u1 - p1) ^ 2 + (u2 - p2) ^ 2 ≤ 1) (hB : (u1 - q1) ^ 2 + (u2 - q2) ^ 2 ≤ 1)
    (hz1 : (z1 - p1) ^ 2 + (z2 - p2) ^ 2 ≤ 1) (hz2 : (z1 - q1) ^ 2 + (z2 - q2) ^ 2 ≤ 1) :
    0 ≤ u1 * z1 + u2 * z2 := by
  have iden : ∀ a1 a2 b1 b2 : ℝ, (p1 * q2 - p2 * q1) ^ 2 * (a1 * b1 + a2 * b2) =
      (a1 * p1 + a2 * p2) * (b1 * p1 + b2 * p2) * (q1 ^ 2 + q2 ^ 2)
      - (a1 * p1 + a2 * p2) * (b1 * q1 + b2 * q2) * (p1 * q1 + p2 * q2)
      - (a1 * q1 + a2 * q2) * (b1 * p1 + b2 * p2) * (p1 * q1 + p2 * q2)
      + (a1 * q1 + a2 * q2) * (b1 * q1 + b2 * q2) * (p1 ^ 2 + p2 ^ 2) := by
    intro a1 a2 b1 b2; ring
  have hD : (p1 * q2 - p2 * q1) ^ 2 = 3 / 4 := by
    have : (p1 * q2 - p2 * q1) ^ 2 = (p1 ^ 2 + p2 ^ 2) * (q1 ^ 2 + q2 ^ 2)
      - (p1 * q1 + p2 * q2) ^ 2 := by ring
    rw [this, hp, hq, hpq]; norm_num
  have huu := iden u1 u2 u1 u2
  have huz := iden u1 u2 z1 z2
  have hu' : u1 * u1 + u2 * u2 = 1 := by nlinarith
  rw [hD, hp, hq, hpq, hu'] at huu
  rw [hD, hp, hq, hpq] at huz
  refine OMA.mo139876_cone_aux (u1 * p1 + u2 * p2) (u1 * q1 + u2 * q2) (z1 * p1 + z2 * p2)
    (z1 * q1 + z2 * q2) (z1 ^ 2 + z2 ^ 2) _ (by linear_combination huu)
    (by linear_combination huz) ?_ ?_ (by positivity) ?_ ?_
  · linear_combination (1/2 : ℝ) * hA - (1/2 : ℝ) * hu - (1/2 : ℝ) * hp
  · linear_combination (1/2 : ℝ) * hB - (1/2 : ℝ) * hu - (1/2 : ℝ) * hq
  · linear_combination hz1 - hp
  · linear_combination hz2 - hq

lemma OMA.mo139876_arc (a b pa pb qa qb u1 u2 x1 x2 : ℝ)
    (hp : (pa - a) ^ 2 + (pb - b) ^ 2 = 1) (hq : (qa - a) ^ 2 + (qb - b) ^ 2 = 1)
    (hpq : (pa - a) * (qa - a) + (pb - b) * (qb - b) = 1 / 2)
    (hu : u1 ^ 2 + u2 ^ 2 = 1)
    (hUP : (a + u1 - pa) ^ 2 + (b + u2 - pb) ^ 2 ≤ 1)
    (hUQ : (a + u1 - qa) ^ 2 + (b + u2 - qb) ^ 2 ≤ 1)
    (hxV : (x1 - a) ^ 2 + (x2 - b) ^ 2 ≤ 1)
    (hxP : (x1 - pa) ^ 2 + (x2 - pb) ^ 2 ≤ 1)
    (hxQ : (x1 - qa) ^ 2 + (x2 - qb) ^ 2 ≤ 1) :
    u1 * a + u2 * b ≤ u1 * x1 + u2 * x2 ∧ u1 * x1 + u2 * x2 ≤ u1 * a + u2 * b + 1 := by
  constructor
  · have := OMA.mo139876_cone (x1 - a) (x2 - b) u1 u2 (pa - a) (pb - b) (qa - a) (qb - b)
      hp hq hpq hu (by linear_combination hUP) (by linear_combination hUQ)
      (by linear_combination hxP) (by linear_combination hxQ)
    linarith
  · nlinarith [sq_nonneg (x1 - a - u1), sq_nonneg (x2 - b - u2)]

noncomputable def OMA.mo139876_K : Set (ℝ × ℝ) :=
  {x | x.1 ^ 2 + x.2 ^ 2 ≤ 1 ∧ (x.1 - 1) ^ 2 + x.2 ^ 2 ≤ 1 ∧
    (x.1 - 1 / 2) ^ 2 + (x.2 - Real.sqrt 3 / 2) ^ 2 ≤ 1}

lemma OMA.mo139876_width (u1 u2 : ℝ) (hu : u1 ^ 2 + u2 ^ 2 = 1) :
    ∃ a : ℝ, (∀ x ∈ OMA.mo139876_K, a ≤ u1 * x.1 + u2 * x.2 ∧ u1 * x.1 + u2 * x.2 ≤ a + 1) ∧
      (∃ x ∈ OMA.mo139876_K, u1 * x.1 + u2 * x.2 = a) ∧
      (∃ x ∈ OMA.mo139876_K, u1 * x.1 + u2 * x.2 = a + 1) := by
  set r := Real.sqrt 3 with hr_def
  have hr : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  -- generic: from a vertex V and the arc property get the width data
  have plus : ∀ a b : ℝ, (a, b) ∈ OMA.mo139876_K → (a + u1, b + u2) ∈ OMA.mo139876_K →
      (∀ v1 v2 : ℝ, ∀ x ∈ OMA.mo139876_K, (∀ w1 w2 : ℝ, (a + w1, b + w2) ∈ OMA.mo139876_K →
        w1 ^ 2 + w2 ^ 2 = 1 → v1 = w1 → v2 = w2 →
        v1 * a + v2 * b ≤ v1 * x.1 + v2 * x.2 ∧ v1 * x.1 + v2 * x.2 ≤ v1 * a + v2 * b + 1)) →
      ∃ a' : ℝ, (∀ x ∈ OMA.mo139876_K, a' ≤ u1 * x.1 + u2 * x.2 ∧
        u1 * x.1 + u2 * x.2 ≤ a' + 1) ∧
        (∃ x ∈ OMA.mo139876_K, u1 * x.1 + u2 * x.2 = a') ∧
        (∃ x ∈ OMA.mo139876_K, u1 * x.1 + u2 * x.2 = a' + 1) := by
    intro a b hV hVu harc
    refine ⟨u1 * a + u2 * b, fun x hx => harc u1 u2 x hx u1 u2 hVu hu rfl rfl,
      ⟨(a, b), hV, rfl⟩, ⟨(a + u1, b + u2), hVu, ?_⟩⟩
    simp only; nlinarith
  have minus : ∀ a b : ℝ, (a, b) ∈ OMA.mo139876_K → (a + -u1, b + -u2) ∈ OMA.mo139876_K →
      (∀ v1 v2 : ℝ, ∀ x ∈ OMA.mo139876_K, (∀ w1 w2 : ℝ, (a + w1, b + w2) ∈ OMA.mo139876_K →
        w1 ^ 2 + w2 ^ 2 = 1 → v1 = w1 → v2 = w2 →
        v1 * a + v2 * b ≤ v1 * x.1 + v2 * x.2 ∧ v1 * x.1 + v2 * x.2 ≤ v1 * a + v2 * b + 1)) →
      ∃ a' : ℝ, (∀ x ∈ OMA.mo139876_K, a' ≤ u1 * x.1 + u2 * x.2 ∧
        u1 * x.1 + u2 * x.2 ≤ a' + 1) ∧
        (∃ x ∈ OMA.mo139876_K, u1 * x.1 + u2 * x.2 = a') ∧
        (∃ x ∈ OMA.mo139876_K, u1 * x.1 + u2 * x.2 = a' + 1) := by
    intro a b hV hVu harc
    have hu' : (-u1) ^ 2 + (-u2) ^ 2 = 1 := by linear_combination hu
    refine ⟨u1 * a + u2 * b - 1, fun x hx => ?_,
      ⟨(a + -u1, b + -u2), hVu, ?_⟩, ⟨(a, b), hV, ?_⟩⟩
    · have := harc (-u1) (-u2) x hx (-u1) (-u2) hVu hu' rfl rfl
      constructor <;> linarith [this.1, this.2]
    · simp only; nlinarith
    · simp only; ring
  have arc0 : ∀ v1 v2 : ℝ, ∀ x ∈ OMA.mo139876_K, (∀ w1 w2 : ℝ, ((0:ℝ) + w1, (0:ℝ) + w2) ∈
      OMA.mo139876_K → w1 ^ 2 + w2 ^ 2 = 1 → v1 = w1 → v2 = w2 →
      v1 * 0 + v2 * 0 ≤ v1 * x.1 + v2 * x.2 ∧ v1 * x.1 + v2 * x.2 ≤ v1 * 0 + v2 * 0 + 1) := by
    rintro v1 v2 x ⟨h1, h2, h3⟩ w1 w2 ⟨g1, g2, g3⟩ hw rfl rfl
    exact OMA.mo139876_arc 0 0 1 0 (1/2) (r/2) v1 v2 x.1 x.2 (by norm_num)
      (by linear_combination hr / 4) (by ring) hw (by linear_combination g2)
      (by linear_combination g3) (by linear_combination h1) (by linear_combination h2) h3
  have arc1 : ∀ v1 v2 : ℝ, ∀ x ∈ OMA.mo139876_K, (∀ w1 w2 : ℝ, ((1:ℝ) + w1, (0:ℝ) + w2) ∈
      OMA.mo139876_K → w1 ^ 2 + w2 ^ 2 = 1 → v1 = w1 → v2 = w2 →
      v1 * 1 + v2 * 0 ≤ v1 * x.1 + v2 * x.2 ∧ v1 * x.1 + v2 * x.2 ≤ v1 * 1 + v2 * 0 + 1) := by
    rintro v1 v2 x ⟨h1, h2, h3⟩ w1 w2 ⟨g1, g2, g3⟩ hw rfl rfl
    exact OMA.mo139876_arc 1 0 0 0 (1/2) (r/2) v1 v2 x.1 x.2 (by norm_num)
      (by linear_combination hr / 4) (by ring) hw (by linear_combination g1)
      (by linear_combination g3) (by linear_combination h2) (by linear_combination h1) h3
  have arc2 : ∀ v1 v2 : ℝ, ∀ x ∈ OMA.mo139876_K, (∀ w1 w2 : ℝ, ((1/2:ℝ) + w1, r/2 + w2) ∈
      OMA.mo139876_K → w1 ^ 2 + w2 ^ 2 = 1 → v1 = w1 → v2 = w2 →
      v1 * (1/2) + v2 * (r/2) ≤ v1 * x.1 + v2 * x.2 ∧
      v1 * x.1 + v2 * x.2 ≤ v1 * (1/2) + v2 * (r/2) + 1) := by
    rintro v1 v2 x ⟨h1, h2, h3⟩ w1 w2 ⟨g1, g2, g3⟩ hw rfl rfl
    exact OMA.mo139876_arc (1/2) (r/2) 0 0 1 0 v1 v2 x.1 x.2
      (by linear_combination hr / 4) (by linear_combination hr / 4)
      (by linear_combination hr / 4) hw (by linear_combination g1)
      (by linear_combination g2) h3 (by linear_combination h1) (by linear_combination h2)
  have V0 : ((0:ℝ), (0:ℝ)) ∈ OMA.mo139876_K := by
    refine ⟨by norm_num, by norm_num, ?_⟩
    simp only; nlinarith
  have V1 : ((1:ℝ), (0:ℝ)) ∈ OMA.mo139876_K := by
    refine ⟨by norm_num, by norm_num, ?_⟩
    simp only; nlinarith
  have V2 : ((1/2:ℝ), r/2) ∈ OMA.mo139876_K := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only <;> nlinarith
  -- the six sectors
  have mem : ∀ y : ℝ × ℝ, y.1 ^ 2 + y.2 ^ 2 ≤ 1 → (y.1 - 1) ^ 2 + y.2 ^ 2 ≤ 1 →
      (y.1 - 1 / 2) ^ 2 + (y.2 - r / 2) ^ 2 ≤ 1 → y ∈ OMA.mo139876_K :=
    fun y h1 h2 h3 => ⟨h1, h2, h3⟩
  rcases le_or_gt (1/2) u1 with hd1 | hd1
  · rcases le_or_gt (1/2) (u1 / 2 + r * u2 / 2) with hd2 | hd2
    · exact plus 0 0 V0 (mem _ (by simp only; nlinarith) (by simp only; nlinarith)
        (by simp only; nlinarith)) arc0
    · rcases le_or_gt (-u1 / 2 + r * u2 / 2) (-1/2) with hd3 | hd3
      · exact minus 1 0 V1 (mem _ (by simp only; nlinarith) (by simp only; nlinarith)
          (by simp only; nlinarith)) arc1
      · exfalso; nlinarith
  · rcases le_or_gt u1 (-1/2) with hd1' | hd1'
    · rcases le_or_gt (u1 / 2 + r * u2 / 2) (-1/2) with hd2 | hd2
      · exact minus 0 0 V0 (mem _ (by simp only; nlinarith) (by simp only; nlinarith)
          (by simp only; nlinarith)) arc0
      · rcases le_or_gt (1/2) (-u1 / 2 + r * u2 / 2) with hd3 | hd3
        · exact plus 1 0 V1 (mem _ (by simp only; nlinarith) (by simp only; nlinarith)
            (by simp only; nlinarith)) arc1
        · exfalso; nlinarith
    · rcases le_or_gt (1/2) (u1 / 2 + r * u2 / 2) with hd2 | hd2
      · exact minus (1/2) (r/2) V2 (mem _ (by simp only; nlinarith) (by simp only; nlinarith)
          (by simp only; nlinarith)) arc2
      · rcases le_or_gt (u1 / 2 + r * u2 / 2) (-1/2) with hd2' | hd2'
        · exact plus (1/2) (r/2) V2 (mem _ (by simp only; nlinarith) (by simp only; nlinarith)
            (by simp only; nlinarith)) arc2
        · exfalso; nlinarith

lemma OMA.mo139876_compact : IsCompact OMA.mo139876_K := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have e : OMA.mo139876_K = {x : ℝ × ℝ | x.1 ^ 2 + x.2 ^ 2 ≤ 1} ∩
        ({x : ℝ × ℝ | (x.1 - 1) ^ 2 + x.2 ^ 2 ≤ 1} ∩
        {x : ℝ × ℝ | (x.1 - 1 / 2) ^ 2 + (x.2 - Real.sqrt 3 / 2) ^ 2 ≤ 1}) := rfl
    rw [e]
    refine IsClosed.inter (isClosed_le (by fun_prop) continuous_const)
      (IsClosed.inter (isClosed_le (by fun_prop) continuous_const)
        (isClosed_le (by fun_prop) continuous_const))
  · refine (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := 1)).subset ?_
    rintro x ⟨h1, -, -⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_le, abs_le]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [sq_nonneg x.1, sq_nonneg x.2]

lemma OMA.mo139876_cvx_aux (x1 x2 y1 y2 c1 c2 a : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ 1 - a)
    (hx : (x1 - c1) ^ 2 + (x2 - c2) ^ 2 ≤ 1) (hy : (y1 - c1) ^ 2 + (y2 - c2) ^ 2 ≤ 1) :
    (a * x1 + (1 - a) * y1 - c1) ^ 2 + (a * x2 + (1 - a) * y2 - c2) ^ 2 ≤ 1 := by
  have e : (a * x1 + (1 - a) * y1 - c1) ^ 2 + (a * x2 + (1 - a) * y2 - c2) ^ 2 =
      a * ((x1 - c1) ^ 2 + (x2 - c2) ^ 2) + (1 - a) * ((y1 - c1) ^ 2 + (y2 - c2) ^ 2)
      - a * (1 - a) * ((x1 - y1) ^ 2 + (x2 - y2) ^ 2) := by ring
  rw [e]
  have h1 := mul_le_mul_of_nonneg_left hx ha
  have h2 := mul_le_mul_of_nonneg_left hy hb
  have h3 := mul_nonneg (mul_nonneg ha hb) (add_nonneg (sq_nonneg (x1 - y1)) (sq_nonneg (x2 - y2)))
  linarith

lemma OMA.mo139876_convex : Convex ℝ OMA.mo139876_K := by
  rintro x ⟨hx1, hx2, hx3⟩ y ⟨hy1, hy2, hy3⟩ a b ha hb hab
  have hb' : b = 1 - a := by linarith
  subst hb'
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  · have h := OMA.mo139876_cvx_aux x.1 x.2 y.1 y.2 0 0 a ha hb (by linear_combination hx1)
      (by linear_combination hy1)
    linear_combination h
  · have h := OMA.mo139876_cvx_aux x.1 x.2 y.1 y.2 1 0 a ha hb (by linear_combination hx2)
      (by linear_combination hy2)
    linear_combination h
  · exact OMA.mo139876_cvx_aux x.1 x.2 y.1 y.2 (1 / 2) (Real.sqrt 3 / 2) a ha hb hx3 hy3

lemma OMA.mo139876_interior : (interior OMA.mo139876_K).Nonempty := by
  have hr : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr1 : Real.sqrt 3 < 7 / 4 := by nlinarith [Real.sqrt_nonneg 3]
  have hr2 : 3 / 2 < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  refine ⟨(1 / 2, Real.sqrt 3 / 6), mem_interior.2 ⟨Metric.ball (1 / 2, Real.sqrt 3 / 6) (1 / 10),
    ?_, Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩⟩
  intro x hx
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt,
    abs_lt] at hx
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hx
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

open MeasureTheory Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_139876.main) := by
  intro H
  have hW : ∀ u : ℝ × ℝ, u.1 ^ 2 + u.2 ^ 2 = 1 → ∃ a : ℝ,
      (∀ x ∈ OMA.mo139876_K, a ≤ u.1 * x.1 + u.2 * x.2 ∧ u.1 * x.1 + u.2 * x.2 ≤ a + 1) ∧
      (∃ x ∈ OMA.mo139876_K, u.1 * x.1 + u.2 * x.2 = a) ∧
      (∃ x ∈ OMA.mo139876_K, u.1 * x.1 + u.2 * x.2 = a + 1) :=
    fun u hu => OMA.mo139876_width u.1 u.2 hu
  let m : ℝ × ℝ → ℝ := fun u =>
    if h : u.1 ^ 2 + u.2 ^ 2 = 1 then Classical.choose (hW u h) + 1 / 2 else 0
  have hm : ∀ u : ℝ × ℝ, ∀ hu : u.1 ^ 2 + u.2 ^ 2 = 1,
      m u = Classical.choose (hW u hu) + 1 / 2 := by
    intro u hu; simp only [m, dif_pos hu]
  have hwid : ∀ u : ℝ × ℝ, u.1 ^ 2 + u.2 ^ 2 = 1 →
      IsLeast (OMA.S_mo_139876.proj u '' OMA.mo139876_K) (m u - 1 / 2) ∧
      IsGreatest (OMA.S_mo_139876.proj u '' OMA.mo139876_K) (m u + 1 / 2) := by
    intro u hu
    obtain ⟨hb, ⟨x, hx, hxe⟩, ⟨y, hy, hye⟩⟩ := Classical.choose_spec (hW u hu)
    rw [hm u hu]
    refine ⟨⟨⟨x, hx, ?_⟩, ?_⟩, ⟨⟨y, hy, ?_⟩, ?_⟩⟩
    · simp only [OMA.S_mo_139876.proj]; linarith
    · rintro _ ⟨z, hz, rfl⟩
      simp only [OMA.S_mo_139876.proj]; linarith [(hb z hz).1]
    · simp only [OMA.S_mo_139876.proj]; linarith
    · rintro _ ⟨z, hz, rfl⟩
      simp only [OMA.S_mo_139876.proj]; linarith [(hb z hz).2]
  obtain ⟨μ, c, hc, -, hμ⟩ := H OMA.mo139876_K 1 m OMA.mo139876_compact OMA.mo139876_convex
    OMA.mo139876_interior one_pos hwid
  set r := Real.sqrt 3 with hr_def
  have hr : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have mom : ∀ u : ℝ × ℝ, u.1 ^ 2 + u.2 ^ 2 = 1 →
      Integrable (OMA.S_mo_139876.proj u) μ ∧
        ∫ x, OMA.S_mo_139876.proj u x ∂μ = c * m u := by
    intro u hu
    obtain ⟨h1, h2⟩ := OMA.mo139876_moment μ (OMA.S_mo_139876.proj u)
      (by unfold OMA.S_mo_139876.proj; fun_prop) c (m u - 1 / 2) (m u + 1 / 2)
      (by linarith) (hμ u hu)
    refine ⟨h1, ?_⟩
    rw [h2]; ring
  have hu0 : ((-r / 2 : ℝ), (-1 / 2 : ℝ)).1 ^ 2 + ((-r / 2 : ℝ), (-1 / 2 : ℝ)).2 ^ 2 = 1 := by
    simp only; nlinarith
  have hu1 : ((r / 2 : ℝ), (-1 / 2 : ℝ)).1 ^ 2 + ((r / 2 : ℝ), (-1 / 2 : ℝ)).2 ^ 2 = 1 := by
    simp only; nlinarith
  have hu2 : ((0 : ℝ), (1 : ℝ)).1 ^ 2 + ((0 : ℝ), (1 : ℝ)).2 ^ 2 = 1 := by norm_num
  obtain ⟨i0, e0⟩ := mom _ hu0
  obtain ⟨i1, e1⟩ := mom _ hu1
  obtain ⟨i2, e2⟩ := mom _ hu2
  have hsum : ∫ x, (OMA.S_mo_139876.proj (-r / 2, -1 / 2) x +
      OMA.S_mo_139876.proj (r / 2, -1 / 2) x + OMA.S_mo_139876.proj (0, 1) x) ∂μ = 0 := by
    have : (fun x => OMA.S_mo_139876.proj (-r / 2, -1 / 2) x +
      OMA.S_mo_139876.proj (r / 2, -1 / 2) x + OMA.S_mo_139876.proj (0, 1) x) =
        fun _ => (0 : ℝ) := by
      funext x; simp only [OMA.S_mo_139876.proj]; ring
    rw [this]; simp
  have hA := integral_add (i0.add i1) i2
  have hB := integral_add i0 i1
  simp only [Pi.add_apply] at hA hB
  rw [hA, hB, e0, e1, e2] at hsum
  have hc' : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hm0 : m (-r / 2, -1 / 2) + m (r / 2, -1 / 2) + m (0, 1) = 0 := by
    have : (c : ℝ) * (m (-r / 2, -1 / 2) + m (r / 2, -1 / 2) + m (0, 1)) = 0 := by
      linear_combination hsum
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact h
  -- the vertices lie in K
  have V0 : ((0:ℝ), (0:ℝ)) ∈ OMA.mo139876_K := by
    refine ⟨by norm_num, by norm_num, ?_⟩
    simp only; nlinarith
  have V1 : ((1:ℝ), (0:ℝ)) ∈ OMA.mo139876_K := by
    refine ⟨by norm_num, by norm_num, ?_⟩
    simp only; nlinarith
  have V2 : ((1/2:ℝ), r/2) ∈ OMA.mo139876_K := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only <;> nlinarith
  have g0 := (hwid _ hu0).2.2 ⟨_, V0, rfl⟩
  have g1 := (hwid _ hu1).2.2 ⟨_, V1, rfl⟩
  have g2 := (hwid _ hu2).2.2 ⟨_, V2, rfl⟩
  simp only [OMA.S_mo_139876.proj] at g0 g1 g2
  nlinarith
