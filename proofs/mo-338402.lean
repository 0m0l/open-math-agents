import OMAStatements.S_mo_338402
import Mathlib

namespace OMA_H_S

lemma cyc {X : Type*} [PseudoMetricSpace X] (p0 p1 p2 p3 : X) (a ε : ℝ)
    (ha : 0 < a) (h01 : dist p0 p1 = a) (h12 : dist p1 p2 = a) (h23 : dist p2 p3 = a)
    (h30 : dist p3 p0 = a) (h02 : dist p0 p2 = 2 * a) (h13 : dist p1 p3 = 2 * a)
    (f : X → ℝ) (hf : ∀ x y : X, abs (|f x - f y| - dist x y) ≤ ε) : a / 2 ≤ ε := by
  by_contra h
  push Not at h
  have k : ∀ x y, dist x y - ε ≤ |f x - f y| ∧ |f x - f y| ≤ dist x y + ε := by
    intro x y
    have := abs_le.1 (hf x y)
    constructor <;> linarith [this.1, this.2]
  have a01 := (k p0 p1).2
  have a12 := (k p1 p2).2
  have a23 := (k p2 p3).2
  have a30 := (k p3 p0).2
  have b02 := (k p0 p2).1
  have b13 := (k p1 p3).1
  rw [h01] at a01
  rw [h12] at a12
  rw [h23] at a23
  rw [h30] at a30
  rw [h02] at b02
  rw [h13] at b13
  rw [abs_le] at a01 a12 a23 a30
  rw [le_abs] at b02 b13
  rcases b02 with b | b <;> rcases b13 with c | c <;> linarith [a01.1, a01.2, a12.1, a12.2, a23.1, a23.2, a30.1, a30.2]

lemma nhalf (p : ℝ) (hp : 0 < p) : ‖((p/2 : ℝ) : AddCircle p)‖ = p/2 := by
  rw [AddCircle.norm_half_period_eq, abs_of_pos hp]

lemma nquart (p : ℝ) (hp : 0 < p) : ‖((p/4 : ℝ) : AddCircle p)‖ = p/4 := by
  have := (AddCircle.norm_coe_eq_abs_iff p (x := p/4) hp.ne').2 (by
    rw [abs_of_pos hp, abs_of_pos (by linarith)]; linarith)
  rw [this, abs_of_pos (by linarith)]

lemma circ (p : ℝ) (hp : 0 < p) : ∃ q0 q1 q2 q3 : AddCircle p,
    ‖q0 - q1‖ = p/4 ∧ ‖q1 - q2‖ = p/4 ∧ ‖q2 - q3‖ = p/4 ∧ ‖q3 - q0‖ = p/4 ∧
    ‖q0 - q2‖ = p/2 ∧ ‖q1 - q3‖ = p/2 := by
  refine ⟨0, ((p/4 : ℝ) : AddCircle p), ((p/2 : ℝ) : AddCircle p), -((p/4 : ℝ) : AddCircle p), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [zero_sub, norm_neg, nquart p hp]
  · have e : ((p/4 : ℝ) : AddCircle p) - ((p/2 : ℝ) : AddCircle p) = -((p/4 : ℝ) : AddCircle p) := by
      rw [← AddCircle.coe_sub, ← AddCircle.coe_neg]; congr 1; ring
    rw [e, norm_neg, nquart p hp]
  · have e : ((p/2 : ℝ) : AddCircle p) - -((p/4 : ℝ) : AddCircle p) = -((p/4 : ℝ) : AddCircle p) := by
      rw [sub_neg_eq_add, ← AddCircle.coe_add, ← AddCircle.coe_neg]
      have : p/2 + p/4 = -(p/4) + p := by ring
      rw [this, AddCircle.coe_add_period]
    rw [e, norm_neg, nquart p hp]
  · rw [sub_zero, norm_neg, nquart p hp]
  · rw [zero_sub, norm_neg, nhalf p hp]
  · have e : ((p/4 : ℝ) : AddCircle p) - -((p/4 : ℝ) : AddCircle p) = ((p/2 : ℝ) : AddCircle p) := by
      rw [sub_neg_eq_add, ← AddCircle.coe_add]; congr 1; ring
    rw [e, nhalf p hp]

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_338402.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro α _ μ _ g K hg hK h1 hI
    have h2 : ∫ _ : α, (-1:ℝ) ∂μ ≤ ∫ x, K x ∂μ :=
      MeasureTheory.integral_mono (MeasureTheory.integrable_const _) hK h1
    rw [MeasureTheory.integral_const, hI, smul_eq_mul] at h2
    have hg' : (2:ℝ) ≤ g := by exact_mod_cast hg
    have := Real.pi_pos
    constructor
    · nlinarith
    · nlinarith
  · intro χ
    refine ⟨?_, ?_, ?_⟩
    · intro a b; simp only [χ]; push_cast; ring
    · intro a b; omega
    · simp [χ]
  · intro X _ p0 p1 p2 p3 a ε ha h01 h12 h23 h30 h02 h13 f hf
    exact OMA_H_S.cyc p0 p1 p2 p3 a ε ha h01 h12 h23 h30 h02 h13 f hf
  · intro r1 r2 hr1 hr2 _ _ d f ε hf
    have hpi := Real.pi_pos
    have key : ∀ (a : ℝ), 0 < a → ∀ p0 p1 p2 p3 : AddCircle (2 * Real.pi * r1) × AddCircle (2 * Real.pi * r2),
        d p0 p1 = a → d p1 p2 = a → d p2 p3 = a → d p3 p0 = a → d p0 p2 = 2*a → d p1 p3 = 2*a → a/2 ≤ ε := by
      intro a ha p0 p1 p2 p3 h01 h12 h23 h30 h02 h13
      have k : ∀ x y, d x y - ε ≤ |f x - f y| ∧ |f x - f y| ≤ d x y + ε := by
        intro x y
        have := abs_le.1 (hf x y)
        constructor <;> linarith [this.1, this.2]
      by_contra h
      push Not at h
      have a01 := (k p0 p1).2
      have a12 := (k p1 p2).2
      have a23 := (k p2 p3).2
      have a30 := (k p3 p0).2
      have b02 := (k p0 p2).1
      have b13 := (k p1 p3).1
      rw [h01] at a01
      rw [h12] at a12
      rw [h23] at a23
      rw [h30] at a30
      rw [h02] at b02
      rw [h13] at b13
      rw [abs_le] at a01 a12 a23 a30
      rw [le_abs] at b02 b13
      rcases b02 with b | b <;> rcases b13 with c | c <;> linarith [a01.1, a01.2, a12.1, a12.2, a23.1, a23.2, a30.1, a30.2]
    rcases le_total r2 r1 with h | h
    · rw [max_eq_left h]
      obtain ⟨q0, q1, q2, q3, e1, e2, e3, e4, e5, e6⟩ := OMA_H_S.circ (2 * Real.pi * r1) (by positivity)
      have hd : ∀ x y : AddCircle (2 * Real.pi * r1), d (x, 0) (y, 0) = ‖x - y‖ := by
        intro x y; simp [d, Real.sqrt_sq (norm_nonneg _)]
      have := key (2 * Real.pi * r1 / 4) (by positivity) (q0,0) (q1,0) (q2,0) (q3,0)
        (by rw [hd, e1]) (by rw [hd, e2]) (by rw [hd, e3]) (by rw [hd, e4])
        (by rw [hd, e5]; ring) (by rw [hd, e6]; ring)
      linarith
    · rw [max_eq_right h]
      obtain ⟨q0, q1, q2, q3, e1, e2, e3, e4, e5, e6⟩ := OMA_H_S.circ (2 * Real.pi * r2) (by positivity)
      have hd : ∀ x y : AddCircle (2 * Real.pi * r2), d (0, x) (0, y) = ‖x - y‖ := by
        intro x y; simp [d, Real.sqrt_sq (norm_nonneg _)]
      have := key (2 * Real.pi * r2 / 4) (by positivity) (0,q0) (0,q1) (0,q2) (0,q3)
        (by rw [hd, e1]) (by rw [hd, e2]) (by rw [hd, e3]) (by rw [hd, e4])
        (by rw [hd, e5]; ring) (by rw [hd, e6]; ring)
      linarith
  · intro ε L hε hL _ d
    refine ⟨fun y => ⟨(0, y), rfl⟩, ?_, ?_⟩
    · intro p q
      have h1 : ‖p.1 - q.1‖ ≤ Real.pi * ε := by
        have := AddCircle.norm_le_half_period (2 * Real.pi * ε) (x := p.1 - q.1) (by positivity)
        rw [abs_of_pos (by positivity)] at this
        linarith
      have h0 := norm_nonneg (p.1 - q.1)
      set t : ℝ := (p.2:ℝ) - q.2
      have l : |t| ≤ d p q := by
        apply Real.abs_le_sqrt
        nlinarith
      have u : d p q ≤ ‖p.1 - q.1‖ + |t| := by
        apply Real.sqrt_le_iff.2
        refine ⟨by positivity, ?_⟩
        nlinarith [sq_abs t, abs_nonneg t, mul_nonneg h0 (abs_nonneg t)]
      constructor <;> linarith
    · have : Filter.Tendsto (fun s : ℝ => 2 * Real.pi * s * L) (nhds 0) (nhds (2 * Real.pi * 0 * L)) :=
        (Continuous.tendsto (by fun_prop) 0)
      simp only [mul_zero, zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
