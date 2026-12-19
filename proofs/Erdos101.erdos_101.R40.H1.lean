import OMAReductions.R_Erdos101_erdos_101_R40

open EuclideanGeometry
open scoped EuclideanGeometry

lemma mem_pair_iff (p q x : ℝ²) :
    x ∈ affineSpan ℝ {p, q} ↔ ∃ r : ℝ, r • (q - p) = x - p := by
  rw [← vsub_vadd x p, vadd_left_mem_affineSpan_pair]
  simp [vsub_eq_sub]

lemma eq_of_coords {u v : ℝ²} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma coord_ne_or (p q : ℝ²) (h : p ≠ q) : q 0 - p 0 ≠ 0 ∨ q 1 - p 1 ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  have h0 : p 0 = q 0 := by linear_combination -hc.1
  have h1 : p 1 = q 1 := by linear_combination -hc.2
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma line_covector {p q : ℝ²} (h : p ≠ q) :
    ∃ a b c : ℝ, 0 < a ^ 2 + b ^ 2 ∧
      ∀ x : ℝ², x ∈ affineSpan ℝ {p, q} ↔ a * x 0 + b * x 1 + c = 0 := by
  refine ⟨q 1 - p 1, -(q 0 - p 0),
    -((q 1 - p 1) * p 0 + (-(q 0 - p 0)) * p 1), ?_, ?_⟩
  · rcases coord_ne_or p q h with hdx | hdy
    · exact add_pos_of_nonneg_of_pos (pow_two_nonneg _)
        (pow_two_pos_of_ne_zero (neg_ne_zero.mpr hdx))
    · exact add_pos_of_pos_of_nonneg (pow_two_pos_of_ne_zero hdy) (pow_two_nonneg _)
  · intro x
    have keyform : ∀ x : ℝ²,
        (q 1 - p 1) * x 0 + (-(q 0 - p 0)) * x 1 +
          -((q 1 - p 1) * p 0 + (-(q 0 - p 0)) * p 1)
        = (q 1 - p 1) * (x 0 - p 0) - (q 0 - p 0) * (x 1 - p 1) := fun _ => by ring
    constructor
    · intro hx
      rw [mem_pair_iff] at hx
      obtain ⟨r, hr⟩ := hx
      have h0 : r * (q 0 - p 0) = x 0 - p 0 := by
        have hh := congrArg (fun v : ℝ² => v 0) hr
        simpa using hh
      have h1 : r * (q 1 - p 1) = x 1 - p 1 := by
        have hh := congrArg (fun v : ℝ² => v 1) hr
        simpa using hh
      rw [keyform, ← h0, ← h1]
      ring
    · intro hx
      rw [keyform] at hx
      rw [mem_pair_iff]
      rcases coord_ne_or p q h with hdx | hdy
      · refine ⟨(x 0 - p 0) / (q 0 - p 0), eq_of_coords ?_ ?_⟩
        · simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          rw [div_mul_cancel₀ _ hdx]
        · simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          rw [div_mul_eq_mul_div, div_eq_iff hdx]
          linear_combination hx
      · refine ⟨(x 1 - p 1) / (q 1 - p 1), eq_of_coords ?_ ?_⟩
        · simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          rw [div_mul_eq_mul_div, div_eq_iff hdy]
          linear_combination -hx
        · simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          rw [div_mul_cancel₀ _ hdy]

lemma proportional_of_det_zero {a1 b1 a2 b2 : ℝ}
    (h1 : 0 < a1 ^ 2 + b1 ^ 2) (h2 : 0 < a2 ^ 2 + b2 ^ 2)
    (hdet : a1 * b2 - a2 * b1 = 0) :
    ∃ lam : ℝ, lam ≠ 0 ∧ a2 = lam * a1 ∧ b2 = lam * b1 := by
  obtain ⟨lam, ha, hb⟩ : ∃ lam : ℝ, a2 = lam * a1 ∧ b2 = lam * b1 := by
    by_cases h : a1 = 0
    · have hb : b1 ≠ 0 := by rintro rfl; simp [h] at h1
      refine ⟨b2 / b1, ?_, (div_mul_cancel₀ _ hb).symm⟩
      rw [div_mul_eq_mul_div, eq_div_iff hb]
      linear_combination -hdet
    · refine ⟨a2 / a1, (div_mul_cancel₀ _ h).symm, ?_⟩
      rw [div_mul_eq_mul_div, eq_div_iff h]
      linear_combination hdet
  refine ⟨lam, ?_, ha, hb⟩
  rintro rfl
  simp_all

lemma cramer_point {a1 b1 c1 a2 b2 c2 : ℝ}
    (hΔ : a1 * b2 - a2 * b1 ≠ 0) :
    ∃ p : ℝ²,
      a1 * p 0 + b1 * p 1 + c1 = 0 ∧
      a2 * p 0 + b2 * p 1 + c2 = 0 ∧
      (∀ q : ℝ², a1 * q 0 + b1 * q 1 + c1 = 0 → a2 * q 0 + b2 * q 1 + c2 = 0 → q = p) ∧
      (a1 * b2 - a2 * b1) * p 0 = b1 * c2 - b2 * c1 ∧
      (a1 * b2 - a2 * b1) * p 1 = c1 * a2 - c2 * a1 ∧
      ∀ a3 b3 c3 : ℝ, (a3 * p 0 + b3 * p 1 + c3 = 0 ↔
        a1 * (b2 * c3 - b3 * c2) - b1 * (a2 * c3 - a3 * c2) + c1 * (a2 * b3 - a3 * b2) = 0) := by
  set X : ℝ := (b1 * c2 - b2 * c1) / (a1 * b2 - a2 * b1) with hXdef
  set Y : ℝ := (c1 * a2 - c2 * a1) / (a1 * b2 - a2 * b1) with hYdef
  have hX : (a1 * b2 - a2 * b1) * X = b1 * c2 - b2 * c1 := by
    rw [hXdef, mul_div_assoc', mul_div_cancel_left₀ _ hΔ]
  have hY : (a1 * b2 - a2 * b1) * Y = c1 * a2 - c2 * a1 := by
    rw [hYdef, mul_div_assoc', mul_div_cancel_left₀ _ hΔ]
  have hp0 : (WithLp.toLp 2 ![X, Y] : ℝ²) 0 = X := by simp
  have hp1 : (WithLp.toLp 2 ![X, Y] : ℝ²) 1 = Y := by simp
  refine ⟨WithLp.toLp 2 ![X, Y], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hm : (a1 * b2 - a2 * b1) * (a1 * X + b1 * Y + c1) = 0 := by
      linear_combination a1 * hX + b1 * hY
    rw [hp0, hp1]
    exact (mul_eq_zero.mp hm).resolve_left hΔ
  · have hm : (a1 * b2 - a2 * b1) * (a2 * X + b2 * Y + c2) = 0 := by
      linear_combination a2 * hX + b2 * hY
    rw [hp0, hp1]
    exact (mul_eq_zero.mp hm).resolve_left hΔ
  · intro q hq1 hq2
    have hq0 : (a1 * b2 - a2 * b1) * q 0 = b1 * c2 - b2 * c1 := by
      linear_combination b2 * hq1 - b1 * hq2
    have hq1c : (a1 * b2 - a2 * b1) * q 1 = c1 * a2 - c2 * a1 := by
      linear_combination -a2 * hq1 + a1 * hq2
    apply eq_of_coords
    · rw [hp0]
      exact mul_left_cancel₀ hΔ (by rw [hq0, hX])
    · rw [hp1]
      exact mul_left_cancel₀ hΔ (by rw [hq1c, hY])
  · rw [hp0]
    exact hX
  · rw [hp1]
    exact hY
  · intro a3 b3 c3
    have hid : (a1 * b2 - a2 * b1) * (a3 * X + b3 * Y + c3)
        = a1 * (b2 * c3 - b3 * c2) - b1 * (a2 * c3 - a3 * c2) + c1 * (a2 * b3 - a3 * b2) := by
      linear_combination a3 * hX + b3 * hY
    rw [hp0, hp1]
    constructor
    · intro h
      rw [← hid, h, mul_zero]
    · intro h
      rw [← hid] at h
      exact (mul_eq_zero.mp h).resolve_left hΔ

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R40.H1 := by
  intro S B hB
  have rep_all : ∀ L : AffineSubspace ℝ ℝ², ∃ a b c : ℝ,
      L ∈ B → 0 < a ^ 2 + b ^ 2 ∧ ∀ p : ℝ², p ∈ L ↔ a * p 0 + b * p 1 + c = 0 := by
    intro L
    by_cases hL : L ∈ B
    · obtain ⟨⟨p, _hp, q, _hq, hpq, he⟩, _hcard⟩ := hB L hL
      obtain ⟨a, b, c, hpos, hiff⟩ := line_covector hpq
      exact ⟨a, b, c, fun _ => ⟨hpos, fun x => by rw [← he]; exact hiff x⟩⟩
    · exact ⟨1, 0, 0, fun h => absurd h hL⟩
  choose aL bL cL hrep using rep_all
  refine ⟨aL, bL, cL, ?_, ?_, ?_⟩
  · intro L hL
    exact hrep L hL
  · intro L1 h1 L2 h2 hne hdet p hp
    obtain ⟨hnd1, hiff1⟩ := hrep L1 h1
    obtain ⟨hnd2, hiff2⟩ := hrep L2 h2
    have he1 : aL L1 * p 0 + bL L1 * p 1 + cL L1 = 0 := (hiff1 p).mp hp.1
    have he2 : aL L2 * p 0 + bL L2 * p 1 + cL L2 = 0 := (hiff2 p).mp hp.2
    obtain ⟨lam, hlam, ha, hb⟩ := proportional_of_det_zero hnd1 hnd2 hdet
    have hc : cL L2 = lam * cL L1 := by
      linear_combination he2 - lam * he1 - (p 0) * ha - (p 1) * hb
    have heq : L1 = L2 := by
      apply SetLike.ext
      intro x
      rw [hiff1 x, hiff2 x]
      have hscale : aL L2 * x 0 + bL L2 * x 1 + cL L2
          = lam * (aL L1 * x 0 + bL L1 * x 1 + cL L1) := by
        rw [ha, hb, hc]
        ring
      rw [hscale, mul_eq_zero]
      simp [hlam]
    exact hne heq
  · intro L1 h1 L2 h2 hΔ
    obtain ⟨_hnd1, hiff1⟩ := hrep L1 h1
    obtain ⟨_hnd2, hiff2⟩ := hrep L2 h2
    obtain ⟨p, he1, he2, huniq, hcoord0, hcoord1, hthird⟩ :=
      cramer_point (c1 := cL L1) (c2 := cL L2) hΔ
    refine ⟨p, (hiff1 p).mpr he1, (hiff2 p).mpr he2, ?_, hcoord0, hcoord1, ?_⟩
    · intro q hq1 hq2
      exact huniq q ((hiff1 q).mp hq1) ((hiff2 q).mp hq2)
    · intro L3 h3
      obtain ⟨_hnd3, hiff3⟩ := hrep L3 h3
      rw [hiff3 p]
      exact hthird (aL L3) (bL L3) (cL L3)
