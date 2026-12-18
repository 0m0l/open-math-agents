import OMAStatements.S_mo_447594

-- Problem: A regular $n$-gon contains a regular $m$-gon, with $n,m$ coprime, no sides coinciding. What is the maximum number of contact points between them?
-- Upstream: formal-conjectures statements/mo-447594.lean:0 (declaration OMA.S_mo_447594.main)
-- Credit: @kent234535 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Mo447594Proof

section Polygon

open OMA.S_mo_447594 Complex Real

/-! ### Section 1: Explicit 4-contact witness (regular pentagon in axis-aligned square) -/

private lemma exp_real_mul_I (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

private lemma vertex_re (c : ℂ) (r θ : ℝ) (n k : ℕ) :
    (vertex c r θ n k).re = c.re + r * Real.cos (θ + 2 * Real.pi * k / n) := by
  unfold vertex
  rw [exp_real_mul_I]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero]

private lemma vertex_im (c : ℂ) (r θ : ℝ) (n k : ℕ) :
    (vertex c r θ n k).im = c.im + r * Real.sin (θ + 2 * Real.pi * k / n) := by
  unfold vertex
  rw [exp_real_mul_I]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add, zero_mul]

private lemma sq_vertex_0 : vertex 0 (Real.sqrt 2) (Real.pi / 4) 4 0 = 1 + Complex.I := by
  apply Complex.ext
  · rw [vertex_re]; simp [Real.cos_pi_div_four]; field_simp; norm_num
  · rw [vertex_im]; simp [Real.sin_pi_div_four]; field_simp; norm_num

private lemma sq_vertex_1 : vertex 0 (Real.sqrt 2) (Real.pi / 4) 4 1 = -1 + Complex.I := by
  apply Complex.ext
  · rw [vertex_re]
    have h : Real.pi / 4 + 2 * Real.pi * (1 : ℕ) / (4 : ℕ) = Real.pi - Real.pi / 4 := by
      push_cast; ring
    rw [h, Real.cos_pi_sub, Real.cos_pi_div_four]
    simp; field_simp; norm_num
  · rw [vertex_im]
    have h : Real.pi / 4 + 2 * Real.pi * (1 : ℕ) / (4 : ℕ) = Real.pi - Real.pi / 4 := by
      push_cast; ring
    rw [h, Real.sin_pi_sub, Real.sin_pi_div_four]
    simp; field_simp; norm_num

private lemma sq_vertex_2 : vertex 0 (Real.sqrt 2) (Real.pi / 4) 4 2 = -1 - Complex.I := by
  apply Complex.ext
  · rw [vertex_re]
    have h : Real.pi / 4 + 2 * Real.pi * (2 : ℕ) / (4 : ℕ) = Real.pi / 4 + Real.pi := by
      push_cast; ring
    rw [h, Real.cos_add_pi, Real.cos_pi_div_four]
    simp; field_simp; norm_num
  · rw [vertex_im]
    have h : Real.pi / 4 + 2 * Real.pi * (2 : ℕ) / (4 : ℕ) = Real.pi / 4 + Real.pi := by
      push_cast; ring
    rw [h, Real.sin_add_pi, Real.sin_pi_div_four]
    simp; field_simp; norm_num

private lemma sq_vertex_3 : vertex 0 (Real.sqrt 2) (Real.pi / 4) 4 3 = 1 - Complex.I := by
  apply Complex.ext
  · rw [vertex_re]
    have h : Real.pi / 4 + 2 * Real.pi * (3 : ℕ) / (4 : ℕ) = 2 * Real.pi - Real.pi / 4 := by
      push_cast; ring
    rw [h, Real.cos_two_pi_sub, Real.cos_pi_div_four]
    simp; field_simp; norm_num
  · rw [vertex_im]
    have h : Real.pi / 4 + 2 * Real.pi * (3 : ℕ) / (4 : ℕ) = 2 * Real.pi - Real.pi / 4 := by
      push_cast; ring
    rw [h, Real.sin_two_pi_sub, Real.sin_pi_div_four]
    simp; field_simp; norm_num

private lemma sq_vertex_4 : vertex 0 (Real.sqrt 2) (Real.pi / 4) 4 4 = 1 + Complex.I := by
  apply Complex.ext
  · rw [vertex_re]
    have h : Real.pi / 4 + 2 * Real.pi * (4 : ℕ) / (4 : ℕ) = Real.pi / 4 + 2 * Real.pi := by
      push_cast; ring
    rw [h, Real.cos_add_two_pi, Real.cos_pi_div_four]
    simp; field_simp; norm_num
  · rw [vertex_im]
    have h : Real.pi / 4 + 2 * Real.pi * (4 : ℕ) / (4 : ℕ) = Real.pi / 4 + 2 * Real.pi := by
      push_cast; ring
    rw [h, Real.sin_add_two_pi, Real.sin_pi_div_four]
    simp; field_simp; norm_num

private lemma mem_sq_region_iff (z : ℂ) :
    z ∈ region 0 (Real.sqrt 2) (Real.pi / 4) 4 ↔ |z.re| ≤ 1 ∧ |z.im| ≤ 1 := by
  constructor
  · intro hz
    have hconv : Convex ℝ {w : ℂ | |w.re| ≤ 1 ∧ |w.im| ≤ 1} := by
      intro x hx y hy a b ha hb hab
      change |x.re| ≤ 1 ∧ |x.im| ≤ 1 at hx
      change |y.re| ≤ 1 ∧ |y.im| ≤ 1 at hy
      change |(a • x + b • y).re| ≤ 1 ∧ |(a • x + b • y).im| ≤ 1
      have hx1 := abs_le.mp hx.1
      have hx2 := abs_le.mp hx.2
      have hy1 := abs_le.mp hy.1
      have hy2 := abs_le.mp hy.2
      refine ⟨?_, ?_⟩
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [abs_le]; constructor <;> nlinarith
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        rw [abs_le]; constructor <;> nlinarith
    have hsub : region 0 (Real.sqrt 2) (Real.pi / 4) 4 ⊆ {w : ℂ | |w.re| ≤ 1 ∧ |w.im| ≤ 1} := by
      unfold region
      apply convexHull_min _ hconv
      rintro _ ⟨k, hk, rfl⟩
      simp only [Finset.coe_range, Set.mem_Iio] at hk
      dsimp only
      interval_cases k
      · rw [sq_vertex_0]; simp
      · rw [sq_vertex_1]; simp
      · rw [sq_vertex_2]; simp
      · rw [sq_vertex_3]; simp
    exact hsub hz
  · rintro ⟨hre, him⟩
    rw [abs_le] at hre him
    let v0 := vertex 0 (Real.sqrt 2) (Real.pi / 4) 4 0
    let v1 := vertex 0 (Real.sqrt 2) (Real.pi / 4) 4 1
    let v2 := vertex 0 (Real.sqrt 2) (Real.pi / 4) 4 2
    let v3 := vertex 0 (Real.sqrt 2) (Real.pi / 4) 4 3
    have hv0 : v0 ∈ region 0 (Real.sqrt 2) (Real.pi / 4) 4 :=
      subset_convexHull ℝ _ ⟨0, by simp, rfl⟩
    have hv1 : v1 ∈ region 0 (Real.sqrt 2) (Real.pi / 4) 4 :=
      subset_convexHull ℝ _ ⟨1, by simp, rfl⟩
    have hv2 : v2 ∈ region 0 (Real.sqrt 2) (Real.pi / 4) 4 :=
      subset_convexHull ℝ _ ⟨2, by simp, rfl⟩
    have hv3 : v3 ∈ region 0 (Real.sqrt 2) (Real.pi / 4) 4 :=
      subset_convexHull ℝ _ ⟨3, by simp, rfl⟩
    have hconv : Convex ℝ (region 0 (Real.sqrt 2) (Real.pi / 4) 4) := convex_convexHull ℝ _
    let a : ℝ := (1 + z.re) / 2
    let b : ℝ := (1 + z.im) / 2
    have ha0 : 0 ≤ a := by dsimp [a]; linarith
    have ha1 : 0 ≤ 1 - a := by dsimp [a]; linarith
    have hb0 : 0 ≤ b := by dsimp [b]; linarith
    have hb1 : 0 ≤ 1 - b := by dsimp [b]; linarith
    have htop : a • v0 + (1 - a) • v1 ∈ region 0 (Real.sqrt 2) (Real.pi / 4) 4 :=
      hconv hv0 hv1 ha0 ha1 (by ring)
    have hbot : a • v3 + (1 - a) • v2 ∈ region 0 (Real.sqrt 2) (Real.pi / 4) 4 :=
      hconv hv3 hv2 ha0 ha1 (by ring)
    have hmid : b • (a • v0 + (1 - a) • v1) + (1 - b) • (a • v3 + (1 - a) • v2) ∈
        region 0 (Real.sqrt 2) (Real.pi / 4) 4 :=
      hconv htop hbot hb0 hb1 (by ring)
    have heq : b • (a • v0 + (1 - a) • v1) + (1 - b) • (a • v3 + (1 - a) • v2) = z := by
      apply Complex.ext
      · dsimp [v0, v1, v2, v3, a, b]
        rw [sq_vertex_0, sq_vertex_1, sq_vertex_2, sq_vertex_3]
        simp; ring
      · dsimp [v0, v1, v2, v3, a, b]
        rw [sq_vertex_0, sq_vertex_1, sq_vertex_2, sq_vertex_3]
        simp; ring
    rwa [heq] at hmid

private lemma mem_sq_side_0 {z : ℂ} :
    z ∈ side 0 (Real.sqrt 2) (Real.pi / 4) 4 0 ↔ z.im = 1 ∧ |z.re| ≤ 1 := by
  unfold side
  rw [sq_vertex_0, sq_vertex_1, segment_eq_image]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    simp only [Complex.real_smul, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.I_re,
      Complex.I_im, Complex.neg_re, Complex.neg_im, mul_one, sub_zero, add_zero, zero_mul]
    refine ⟨by ring, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · rintro ⟨him, hre⟩
    rw [abs_le] at hre
    refine ⟨(1 - z.re) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    apply Complex.ext <;> simp [Complex.real_smul] <;> linarith

private lemma mem_sq_side_1 {z : ℂ} :
    z ∈ side 0 (Real.sqrt 2) (Real.pi / 4) 4 1 ↔ z.re = -1 ∧ |z.im| ≤ 1 := by
  unfold side
  rw [sq_vertex_1, sq_vertex_2, segment_eq_image]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    simp only [Complex.real_smul, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
      Complex.one_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im,
      sub_zero, add_zero, zero_mul]
    refine ⟨by ring, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · rintro ⟨hre, him⟩
    rw [abs_le] at him
    refine ⟨(1 - z.im) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    apply Complex.ext <;> simp [Complex.real_smul] <;> linarith

private lemma mem_sq_side_2 {z : ℂ} :
    z ∈ side 0 (Real.sqrt 2) (Real.pi / 4) 4 2 ↔ z.im = -1 ∧ |z.re| ≤ 1 := by
  unfold side
  rw [sq_vertex_2, sq_vertex_3, segment_eq_image]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    simp only [Complex.real_smul, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
      Complex.one_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im,
      mul_one, sub_zero, add_zero, zero_mul]
    refine ⟨by ring, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · rintro ⟨him, hre⟩
    rw [abs_le] at hre
    refine ⟨(1 + z.re) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    apply Complex.ext <;> simp [Complex.real_smul] <;> linarith

private lemma mem_sq_side_3 {z : ℂ} :
    z ∈ side 0 (Real.sqrt 2) (Real.pi / 4) 4 3 ↔ z.re = 1 ∧ |z.im| ≤ 1 := by
  unfold side
  rw [sq_vertex_3, sq_vertex_4, segment_eq_image]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    simp only [Complex.real_smul, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
      Complex.one_im, Complex.I_re, Complex.I_im, mul_one, sub_zero, add_zero, zero_mul]
    refine ⟨by ring, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · rintro ⟨hre, him⟩
    rw [abs_le] at him
    refine ⟨(1 + z.im) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    apply Complex.ext <;> simp [Complex.real_smul] <;> linarith

private lemma mem_sq_boundary_iff {z : ℂ} :
    z ∈ boundaryPoly 0 (Real.sqrt 2) (Real.pi / 4) 4 ↔
      (z.im = 1 ∧ |z.re| ≤ 1) ∨ (z.re = -1 ∧ |z.im| ≤ 1) ∨
      (z.im = -1 ∧ |z.re| ≤ 1) ∨ (z.re = 1 ∧ |z.im| ≤ 1) := by
  unfold boundaryPoly
  simp only [Set.mem_iUnion, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, hzk⟩
    interval_cases k
    · exact Or.inl (mem_sq_side_0.mp hzk)
    · exact Or.inr (Or.inl (mem_sq_side_1.mp hzk))
    · exact Or.inr (Or.inr (Or.inl (mem_sq_side_2.mp hzk)))
    · exact Or.inr (Or.inr (Or.inr (mem_sq_side_3.mp hzk)))
  · rintro (h | h | h | h)
    · exact ⟨0, by omega, mem_sq_side_0.mpr h⟩
    · exact ⟨1, by omega, mem_sq_side_1.mpr h⟩
    · exact ⟨2, by omega, mem_sq_side_2.mpr h⟩
    · exact ⟨3, by omega, mem_sq_side_3.mpr h⟩

private noncomputable def pentM : ℝ := Real.cos (3 * Real.pi / 20)
private noncomputable def pentL : ℝ := Real.cos (Real.pi / 20)
private noncomputable def pentR : ℝ := 2 / (pentM + pentL)
private noncomputable def pentT : ℝ := (pentL - pentM) / (pentL + pentM)
private noncomputable def pentC : ℂ := (pentT : ℂ) + (pentT : ℂ) * Complex.I

private lemma pent_cos_chain :
    0 < Real.cos (9 * Real.pi / 20) ∧
    Real.cos (9 * Real.pi / 20) < Real.cos (7 * Real.pi / 20) ∧
    Real.cos (7 * Real.pi / 20) < Real.cos (5 * Real.pi / 20) ∧
    Real.cos (5 * Real.pi / 20) < pentM ∧
    pentM < pentL := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h0 : 0 < Real.cos (9 * Real.pi / 20) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h1 : Real.cos (9 * Real.pi / 20) < Real.cos (7 * Real.pi / 20) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have h2 : Real.cos (7 * Real.pi / 20) < Real.cos (5 * Real.pi / 20) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have h3 : Real.cos (5 * Real.pi / 20) < pentM :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have h4 : pentM < pentL :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  exact ⟨h0, h1, h2, h3, h4⟩

private lemma pent_sum_pos : 0 < pentM + pentL := by
  have h := pent_cos_chain; linarith

private lemma pent_r_pos : 0 < pentR := by
  unfold pentR; exact div_pos (by norm_num) pent_sum_pos

private lemma pent_affine_eq (x : ℝ) :
    pentT + pentR * x = (pentL - pentM + 2 * x) / (pentL + pentM) := by
  unfold pentT pentR
  have hpos : pentL + pentM ≠ 0 := by linarith [pent_sum_pos]
  have hpos' : pentM + pentL ≠ 0 := by linarith [pent_sum_pos]
  field_simp [hpos, hpos']
  ring

private lemma pent_affine_lt_one {x : ℝ} (hx : x < pentM) : pentT + pentR * x < 1 := by
  rw [pent_affine_eq, div_lt_one (by linarith [pent_sum_pos])]; linarith

private lemma pent_affine_gt_neg_one {x : ℝ} (hx : -pentL < x) : -1 < pentT + pentR * x := by
  rw [pent_affine_eq, lt_div_iff₀ (by linarith [pent_sum_pos])]; linarith

private lemma pent_affine_eq_one : pentT + pentR * pentM = 1 := by
  rw [pent_affine_eq, div_eq_one_iff_eq (by linarith [pent_sum_pos])]; ring

private lemma pent_affine_eq_neg_one : pentT + pentR * (-pentL) = -1 := by
  rw [pent_affine_eq, div_eq_iff (by linarith [pent_sum_pos])]; ring

private lemma pent_v0_coords :
    (vertex pentC pentR (Real.pi / 4) 5 0).re = pentT + pentR * Real.cos (5 * Real.pi / 20) ∧
    (vertex pentC pentR (Real.pi / 4) 5 0).im = pentT + pentR * Real.cos (5 * Real.pi / 20) := by
  have ha : Real.pi / 4 + 2 * Real.pi * (0 : ℕ) / (5 : ℕ) = 5 * Real.pi / 20 := by push_cast; ring
  have hs : Real.sin (5 * Real.pi / 20) = Real.cos (5 * Real.pi / 20) := by
    have : 5 * Real.pi / 20 = Real.pi / 2 - 5 * Real.pi / 20 := by ring
    conv_lhs => rw [this, Real.sin_pi_div_two_sub]
  constructor
  · rw [vertex_re, ha]; simp [pentC]
  · rw [vertex_im, ha, hs]; simp [pentC]

private lemma pent_v1_coords :
    (vertex pentC pentR (Real.pi / 4) 5 1).re = pentT + pentR * (-Real.cos (7 * Real.pi / 20)) ∧
    (vertex pentC pentR (Real.pi / 4) 5 1).im = 1 := by
  have ha : Real.pi / 4 + 2 * Real.pi * (1 : ℕ) / (5 : ℕ) = 13 * Real.pi / 20 := by push_cast; ring
  have hc : Real.cos (13 * Real.pi / 20) = -Real.cos (7 * Real.pi / 20) := by
    have : 13 * Real.pi / 20 = Real.pi - 7 * Real.pi / 20 := by ring
    rw [this, Real.cos_pi_sub]
  have hs : Real.sin (13 * Real.pi / 20) = pentM := by
    have : 13 * Real.pi / 20 = 3 * Real.pi / 20 + Real.pi / 2 := by ring
    rw [this, Real.sin_add_pi_div_two]; rfl
  constructor
  · rw [vertex_re, ha, hc]; simp [pentC]
  · rw [vertex_im, ha, hs]; simp [pentC, pent_affine_eq_one]

private lemma pent_v2_coords :
    (vertex pentC pentR (Real.pi / 4) 5 2).re = -1 ∧
    (vertex pentC pentR (Real.pi / 4) 5 2).im = pentT + pentR * (-Real.cos (9 * Real.pi / 20)) := by
  have ha : Real.pi / 4 + 2 * Real.pi * (2 : ℕ) / (5 : ℕ) = 21 * Real.pi / 20 := by push_cast; ring
  have hc : Real.cos (21 * Real.pi / 20) = -pentL := by
    have : 21 * Real.pi / 20 = Real.pi / 20 + Real.pi := by ring
    rw [this, Real.cos_add_pi]; rfl
  have hs : Real.sin (21 * Real.pi / 20) = -Real.cos (9 * Real.pi / 20) := by
    have h1 : 21 * Real.pi / 20 = Real.pi / 20 + Real.pi := by ring
    have h2 : Real.pi / 20 = Real.pi / 2 - 9 * Real.pi / 20 := by ring
    rw [h1, Real.sin_add_pi, h2, Real.sin_pi_div_two_sub]
  constructor
  · rw [vertex_re, ha, hc]; simp only [pentC, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero]
    linarith [pent_affine_eq_neg_one]
  · rw [vertex_im, ha, hs]; simp [pentC]

private lemma pent_v3_coords :
    (vertex pentC pentR (Real.pi / 4) 5 3).re = pentT + pentR * (-Real.cos (9 * Real.pi / 20)) ∧
    (vertex pentC pentR (Real.pi / 4) 5 3).im = -1 := by
  have ha : Real.pi / 4 + 2 * Real.pi * (3 : ℕ) / (5 : ℕ) = 29 * Real.pi / 20 := by push_cast; ring
  have hc : Real.cos (29 * Real.pi / 20) = -Real.cos (9 * Real.pi / 20) := by
    have : 29 * Real.pi / 20 = 9 * Real.pi / 20 + Real.pi := by ring
    rw [this, Real.cos_add_pi]
  have hs : Real.sin (29 * Real.pi / 20) = -pentL := by
    have h1 : 29 * Real.pi / 20 = 9 * Real.pi / 20 + Real.pi := by ring
    have h2 : 9 * Real.pi / 20 = Real.pi / 2 - Real.pi / 20 := by ring
    rw [h1, Real.sin_add_pi, h2, Real.sin_pi_div_two_sub]; rfl
  constructor
  · rw [vertex_re, ha, hc]; simp [pentC]
  · rw [vertex_im, ha, hs]; simp only [pentC, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add]
    exact pent_affine_eq_neg_one

private lemma pent_v4_coords :
    (vertex pentC pentR (Real.pi / 4) 5 4).re = 1 ∧
    (vertex pentC pentR (Real.pi / 4) 5 4).im = pentT + pentR * (-Real.cos (7 * Real.pi / 20)) := by
  have ha : Real.pi / 4 + 2 * Real.pi * (4 : ℕ) / (5 : ℕ) = 37 * Real.pi / 20 := by push_cast; ring
  have hc : Real.cos (37 * Real.pi / 20) = pentM := by
    have : 37 * Real.pi / 20 = 2 * Real.pi - 3 * Real.pi / 20 := by ring
    rw [this, Real.cos_two_pi_sub]; rfl
  have hs : Real.sin (37 * Real.pi / 20) = -Real.cos (7 * Real.pi / 20) := by
    have h1 : 37 * Real.pi / 20 = 2 * Real.pi - 3 * Real.pi / 20 := by ring
    have h2 : 3 * Real.pi / 20 = Real.pi / 2 - 7 * Real.pi / 20 := by ring
    rw [h1, Real.sin_two_pi_sub, h2, Real.sin_pi_div_two_sub]
  constructor
  · rw [vertex_re, ha, hc]; simp [pentC, pent_affine_eq_one]
  · rw [vertex_im, ha, hs]; simp [pentC]

private lemma pent_v5_eq_v0 :
    vertex pentC pentR (Real.pi / 4) 5 5 = vertex pentC pentR (Real.pi / 4) 5 0 := by
  apply Complex.ext
  · rw [vertex_re, vertex_re]
    have h : Real.pi / 4 + 2 * Real.pi * (5 : ℕ) / (5 : ℕ) =
        (Real.pi / 4 + 2 * Real.pi * (0 : ℕ) / (5 : ℕ)) + 2 * Real.pi := by push_cast; ring
    rw [h, Real.cos_add_two_pi]
  · rw [vertex_im, vertex_im]
    have h : Real.pi / 4 + 2 * Real.pi * (5 : ℕ) / (5 : ℕ) =
        (Real.pi / 4 + 2 * Real.pi * (0 : ℕ) / (5 : ℕ)) + 2 * Real.pi := by push_cast; ring
    rw [h, Real.sin_add_two_pi]

private lemma pent_vertex_bounds :
    (let p := vertex pentC pentR (Real.pi / 4) 5
     (|(p 0).re| < 1 ∧ |(p 0).im| < 1) ∧
     (|(p 1).re| < 1 ∧ (p 1).im = 1) ∧
     ((p 2).re = -1 ∧ |(p 2).im| < 1) ∧
     (|(p 3).re| < 1 ∧ (p 3).im = -1) ∧
     ((p 4).re = 1 ∧ |(p 4).im| < 1)) := by
  have ⟨h0, h1, h2, h3, h4⟩ := pent_cos_chain
  have ⟨r0, i0⟩ := pent_v0_coords
  have ⟨r1, i1⟩ := pent_v1_coords
  have ⟨r2, i2⟩ := pent_v2_coords
  have ⟨r3, i3⟩ := pent_v3_coords
  have ⟨r4, i4⟩ := pent_v4_coords
  refine ⟨⟨?_, ?_⟩, ⟨?_, i1⟩, ⟨r2, ?_⟩, ⟨?_, i3⟩, ⟨r4, ?_⟩⟩
  · rw [r0, abs_lt]; exact ⟨pent_affine_gt_neg_one (by linarith), pent_affine_lt_one h3⟩
  · rw [i0, abs_lt]; exact ⟨pent_affine_gt_neg_one (by linarith), pent_affine_lt_one h3⟩
  · rw [r1, abs_lt]; exact ⟨pent_affine_gt_neg_one (by linarith), pent_affine_lt_one (by linarith)⟩
  · rw [i2, abs_lt]; exact ⟨pent_affine_gt_neg_one (by linarith), pent_affine_lt_one (by linarith)⟩
  · rw [r3, abs_lt]; exact ⟨pent_affine_gt_neg_one (by linarith), pent_affine_lt_one (by linarith)⟩
  · rw [i4, abs_lt]; exact ⟨pent_affine_gt_neg_one (by linarith), pent_affine_lt_one (by linarith)⟩

private lemma four_mem_target :
    ∃ (n m : ℕ) (c₁ c₂ : ℂ) (r₁ r₂ θ₁ θ₂ : ℝ),
      3 ≤ n ∧ 3 ≤ m ∧ Nat.Coprime n m ∧ 0 < r₁ ∧ 0 < r₂ ∧
      region c₂ r₂ θ₂ m ⊆ region c₁ r₁ θ₁ n ∧
      (∀ i ∈ Finset.range n, ∀ j ∈ Finset.range m,
        (side c₁ r₁ θ₁ n i ∩ side c₂ r₂ θ₂ m j).Subsingleton) ∧
      4 = (boundaryPoly c₁ r₁ θ₁ n ∩ boundaryPoly c₂ r₂ θ₂ m).ncard := by
  refine ⟨4, 5, 0, pentC, Real.sqrt 2, pentR, Real.pi / 4, Real.pi / 4,
    by omega, by omega, by decide, Real.sqrt_pos.mpr (by norm_num), pent_r_pos, ?_, ?_, ?_⟩
  · -- Containment: every vertex of pentagon lies in [-1, 1]^2
    apply convexHull_min _ (convex_convexHull ℝ _)
    rintro _ ⟨j, hj, rfl⟩
    change vertex pentC pentR (Real.pi / 4) 5 j ∈ region 0 (Real.sqrt 2) (Real.pi / 4) 4
    rw [mem_sq_region_iff]
    have hb := pent_vertex_bounds
    simp only [Finset.coe_range, Set.mem_Iio] at hj
    interval_cases j
    · exact ⟨le_of_lt hb.1.1, le_of_lt hb.1.2⟩
    · exact ⟨le_of_lt hb.2.1.1, by rw [hb.2.1.2]; norm_num⟩
    · exact ⟨by rw [hb.2.2.1.1]; norm_num, le_of_lt hb.2.2.1.2⟩
    · exact ⟨le_of_lt hb.2.2.2.1.1, by rw [hb.2.2.2.1.2]; norm_num⟩
    · exact ⟨by rw [hb.2.2.2.2.1]; norm_num, le_of_lt hb.2.2.2.2.2⟩
  · -- Subsingleton of side intersections
    intro i hi j hj
    have hb := pent_vertex_bounds
    let p := vertex pentC pentR (Real.pi / 4) 5
    have hp5 : p 5 = p 0 := pent_v5_eq_v0
    have seg_sub (f : ℂ → ℝ) (hf : ∀ (t : ℝ) (a b : ℂ), f ((1 - t) • a + t • b) = (1 - t) * f a + t * f b)
        (a b : ℂ) (c : ℝ) (ha : f a ≤ c) (hb' : f b ≤ c) (hnot : f a < c ∨ f b < c) :
        {z | f z = c ∧ z ∈ segment ℝ a b}.Subsingleton := by
      rintro z₁ ⟨hz1, hs1⟩ z₂ ⟨hz2, hs2⟩
      rw [segment_eq_image] at hs1 hs2
      rcases hs1 with ⟨t1, ⟨ht10, ht11⟩, rfl⟩
      rcases hs2 with ⟨t2, ⟨ht20, ht21⟩, rfl⟩
      rw [hf] at hz1 hz2
      rcases hnot with hlt | hlt
      · have h1 : t1 = 1 := by nlinarith
        have h2 : t2 = 1 := by nlinarith
        rw [h1, h2]
      · have h1 : t1 = 0 := by nlinarith
        have h2 : t2 = 0 := by nlinarith
        rw [h1, h2]
    have hf_re : ∀ (t : ℝ) (a b : ℂ), ((1 - t) • a + t • b).re = (1 - t) * a.re + t * b.re := by
      intro t a b; simp [Complex.real_smul]
    have hf_nre : ∀ (t : ℝ) (a b : ℂ), -((1 - t) • a + t • b).re = (1 - t) * (-a.re) + t * (-b.re) := by
      intro t a b; simp [Complex.real_smul]; ring
    have hf_im : ∀ (t : ℝ) (a b : ℂ), ((1 - t) • a + t • b).im = (1 - t) * a.im + t * b.im := by
      intro t a b; simp [Complex.real_smul]
    have hf_nim : ∀ (t : ℝ) (a b : ℂ), -((1 - t) • a + t • b).im = (1 - t) * (-a.im) + t * (-b.im) := by
      intro t a b; simp [Complex.real_smul]; ring
    have hre_le : ∀ k : ℕ, k ≤ 5 → (p k).re ≤ 1 := by
      intro k hk; interval_cases k
      · linarith [(abs_lt.mp hb.1.1).2]
      · linarith [(abs_lt.mp hb.2.1.1).2]
      · linarith [hb.2.2.1.1]
      · linarith [(abs_lt.mp hb.2.2.2.1.1).2]
      · linarith [hb.2.2.2.2.1]
      · rw [hp5]; linarith [(abs_lt.mp hb.1.1).2]
    have hnre_le : ∀ k : ℕ, k ≤ 5 → -(p k).re ≤ 1 := by
      intro k hk; interval_cases k
      · linarith [(abs_lt.mp hb.1.1).1]
      · linarith [(abs_lt.mp hb.2.1.1).1]
      · linarith [hb.2.2.1.1]
      · linarith [(abs_lt.mp hb.2.2.2.1.1).1]
      · linarith [hb.2.2.2.2.1]
      · rw [hp5]; linarith [(abs_lt.mp hb.1.1).1]
    have him_le : ∀ k : ℕ, k ≤ 5 → (p k).im ≤ 1 := by
      intro k hk; interval_cases k
      · linarith [(abs_lt.mp hb.1.2).2]
      · linarith [hb.2.1.2]
      · linarith [(abs_lt.mp hb.2.2.1.2).2]
      · linarith [hb.2.2.2.1.2]
      · linarith [(abs_lt.mp hb.2.2.2.2.2).2]
      · rw [hp5]; linarith [(abs_lt.mp hb.1.2).2]
    have hnim_le : ∀ k : ℕ, k ≤ 5 → -(p k).im ≤ 1 := by
      intro k hk; interval_cases k
      · linarith [(abs_lt.mp hb.1.2).1]
      · linarith [hb.2.1.2]
      · linarith [(abs_lt.mp hb.2.2.1.2).1]
      · linarith [hb.2.2.2.1.2]
      · linarith [(abs_lt.mp hb.2.2.2.2.2).1]
      · rw [hp5]; linarith [(abs_lt.mp hb.1.2).1]
    rw [Finset.mem_range] at hi hj
    interval_cases i
    · apply (seg_sub Complex.im hf_im (p j) (p (j + 1)) 1 (him_le j (by omega))
        (him_le (j + 1) (by omega)) ?_).anti
      · rintro z ⟨hz1, hz2⟩; exact ⟨(mem_sq_side_0.mp hz1).1, hz2⟩
      · interval_cases j
        · exact Or.inl (abs_lt.mp hb.1.2).2
        · exact Or.inr (abs_lt.mp hb.2.2.1.2).2
        · exact Or.inl (abs_lt.mp hb.2.2.1.2).2
        · exact Or.inl (by linarith [hb.2.2.2.1.2])
        · exact Or.inl (abs_lt.mp hb.2.2.2.2.2).2
    · apply (seg_sub (fun z => -z.re) hf_nre (p j) (p (j + 1)) 1 (hnre_le j (by omega))
        (hnre_le (j + 1) (by omega)) ?_).anti
      · rintro z ⟨hz1, hz2⟩; exact ⟨by linarith [(mem_sq_side_1.mp hz1).1], hz2⟩
      · interval_cases j
        · exact Or.inl (by linarith [(abs_lt.mp hb.1.1).1])
        · exact Or.inl (by linarith [(abs_lt.mp hb.2.1.1).1])
        · exact Or.inr (by linarith [(abs_lt.mp hb.2.2.2.1.1).1])
        · exact Or.inl (by linarith [(abs_lt.mp hb.2.2.2.1.1).1])
        · exact Or.inl (by linarith [hb.2.2.2.2.1])
    · apply (seg_sub (fun z => -z.im) hf_nim (p j) (p (j + 1)) 1 (hnim_le j (by omega))
        (hnim_le (j + 1) (by omega)) ?_).anti
      · rintro z ⟨hz1, hz2⟩; exact ⟨by linarith [(mem_sq_side_2.mp hz1).1], hz2⟩
      · interval_cases j
        · exact Or.inl (by linarith [(abs_lt.mp hb.1.2).1])
        · exact Or.inl (by linarith [hb.2.1.2])
        · exact Or.inl (by linarith [(abs_lt.mp hb.2.2.1.2).1])
        · exact Or.inr (by linarith [(abs_lt.mp hb.2.2.2.2.2).1])
        · exact Or.inl (by linarith [(abs_lt.mp hb.2.2.2.2.2).1])
    · apply (seg_sub Complex.re hf_re (p j) (p (j + 1)) 1 (hre_le j (by omega))
        (hre_le (j + 1) (by omega)) ?_).anti
      · rintro z ⟨hz1, hz2⟩; exact ⟨(mem_sq_side_3.mp hz1).1, hz2⟩
      · interval_cases j
        · exact Or.inl (abs_lt.mp hb.1.1).2
        · exact Or.inl (abs_lt.mp hb.2.1.1).2
        · exact Or.inl (by linarith [hb.2.2.1.1])
        · exact Or.inl (abs_lt.mp hb.2.2.2.1.1).2
        · exact Or.inr (by rw [hp5]; exact (abs_lt.mp hb.1.1).2)
  · -- Exact boundary intersection = {p 1, p 2, p 3, p 4} of cardinality 4
    let p := vertex pentC pentR (Real.pi / 4) 5
    have hb := pent_vertex_bounds
    have hp5 : p 5 = p 0 := pent_v5_eq_v0
    have hset : boundaryPoly 0 (Real.sqrt 2) (Real.pi / 4) 4 ∩
        boundaryPoly pentC pentR (Real.pi / 4) 5 = {p 1, p 2, p 3, p 4} := by
      ext z
      constructor
      · rintro ⟨hz1, hz2⟩
        rw [mem_sq_boundary_iff] at hz1
        unfold boundaryPoly at hz2
        simp only [Set.mem_iUnion, Finset.mem_range] at hz2
        rcases hz2 with ⟨j, hj, hzj⟩
        unfold side at hzj
        rw [segment_eq_image] at hzj
        rcases hzj with ⟨t, ⟨ht0, ht1⟩, rfl⟩
        change (((1 - t) • p j + t • p (j + 1)).im = 1 ∧ _) ∨
          (((1 - t) • p j + t • p (j + 1)).re = -1 ∧ _) ∨
          (((1 - t) • p j + t • p (j + 1)).im = -1 ∧ _) ∨
          (((1 - t) • p j + t • p (j + 1)).re = 1 ∧ _) at hz1
        have hre : ((1 - t) • p j + t • p (j + 1)).re = (1 - t) * (p j).re + t * (p (j + 1)).re := by
          simp [Complex.real_smul]
        have him : ((1 - t) • p j + t • p (j + 1)).im = (1 - t) * (p j).im + t * (p (j + 1)).im := by
          simp [Complex.real_smul]
        change (1 - t) • p j + t • p (j + 1) ∈ ({p 1, p 2, p 3, p 4} : Set ℂ)
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        interval_cases j
        · obtain ⟨hr0l, hr0u⟩ := abs_lt.mp hb.1.1
          obtain ⟨hi0l, hi0u⟩ := abs_lt.mp hb.1.2
          obtain ⟨hr1l, hr1u⟩ := abs_lt.mp hb.2.1.1
          have hi1 : (p 1).im = 1 := hb.2.1.2
          simp only [Nat.zero_add] at hre him hz1 ⊢
          rcases hz1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · rw [him] at h; dsimp only [p] at h hi1; have : t = 1 := by nlinarith
            subst this; left; simp
          · rw [hre] at h; dsimp only [p] at h; rcases eq_or_lt_of_le ht0 with rfl | ht0' <;> nlinarith
          · rw [him] at h; dsimp only [p] at h hi1; rcases eq_or_lt_of_le ht0 with rfl | ht0' <;> nlinarith
          · rw [hre] at h; dsimp only [p] at h; rcases eq_or_lt_of_le ht0 with rfl | ht0' <;> nlinarith
        · have hr1 : -1 < (p 1).re ∧ (p 1).re < 1 := abs_lt.mp hb.2.1.1
          have hi1 : (p 1).im = 1 := hb.2.1.2
          have hr2 : (p 2).re = -1 := hb.2.2.1.1
          have hi2 : -1 < (p 2).im ∧ (p 2).im < 1 := abs_lt.mp hb.2.2.1.2
          rcases hz1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · rw [him] at h; have : t = 0 := by nlinarith
            subst this; left; simp
          · rw [hre] at h; have : t = 1 := by nlinarith
            subst this; right; left; simp
          · rw [him] at h; nlinarith
          · rw [hre] at h; nlinarith
        · have hr2 : (p 2).re = -1 := hb.2.2.1.1
          have hi2 : -1 < (p 2).im ∧ (p 2).im < 1 := abs_lt.mp hb.2.2.1.2
          have hr3 : -1 < (p 3).re ∧ (p 3).re < 1 := abs_lt.mp hb.2.2.2.1.1
          have hi3 : (p 3).im = -1 := hb.2.2.2.1.2
          rcases hz1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · rw [him] at h; nlinarith
          · rw [hre] at h; have : t = 0 := by nlinarith
            subst this; right; left; simp
          · rw [him] at h; have : t = 1 := by nlinarith
            subst this; right; right; left; simp
          · rw [hre] at h; nlinarith
        · have hr3 : -1 < (p 3).re ∧ (p 3).re < 1 := abs_lt.mp hb.2.2.2.1.1
          have hi3 : (p 3).im = -1 := hb.2.2.2.1.2
          have hr4 : (p 4).re = 1 := hb.2.2.2.2.1
          have hi4 : -1 < (p 4).im ∧ (p 4).im < 1 := abs_lt.mp hb.2.2.2.2.2
          rcases hz1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · rw [him] at h; nlinarith
          · rw [hre] at h; nlinarith
          · rw [him] at h; have : t = 0 := by nlinarith
            subst this; right; right; left; simp
          · rw [hre] at h; have : t = 1 := by nlinarith
            subst this; right; right; right; simp
        · have hr4 : (p 4).re = 1 := hb.2.2.2.2.1
          obtain ⟨hi4l, hi4u⟩ := abs_lt.mp hb.2.2.2.2.2
          obtain ⟨hr0l, hr0u⟩ := abs_lt.mp hb.1.1
          obtain ⟨hi0l, hi0u⟩ := abs_lt.mp hb.1.2
          rw [show (4 : ℕ) + 1 = 5 by rfl, hp5] at hre him hz1 ⊢
          rcases hz1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · rw [him] at h; dsimp only [p] at h; rcases eq_or_lt_of_le ht0 with rfl | ht0' <;> nlinarith
          · rw [hre] at h; dsimp only [p] at h hr4; rcases eq_or_lt_of_le ht0 with rfl | ht0' <;> nlinarith
          · rw [him] at h; dsimp only [p] at h; rcases eq_or_lt_of_le ht0 with rfl | ht0' <;> nlinarith
          · rw [hre] at h; dsimp only [p] at h hr4; have : t = 0 := by nlinarith
            subst this; right; right; right; simp
      · intro hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        have hmem_bp (k : ℕ) (hk : k < 5) : p k ∈ boundaryPoly pentC pentR (Real.pi / 4) 5 := by
          unfold boundaryPoly side
          simp only [Set.mem_iUnion, Finset.mem_range]
          exact ⟨k, hk, left_mem_segment ℝ _ _⟩
        rcases hz with rfl | rfl | rfl | rfl
        · exact ⟨mem_sq_boundary_iff.mpr (Or.inl ⟨hb.2.1.2, le_of_lt hb.2.1.1⟩), hmem_bp 1 (by omega)⟩
        · exact ⟨mem_sq_boundary_iff.mpr (Or.inr (Or.inl ⟨hb.2.2.1.1, le_of_lt hb.2.2.1.2⟩)), hmem_bp 2 (by omega)⟩
        · exact ⟨mem_sq_boundary_iff.mpr (Or.inr (Or.inr (Or.inl ⟨hb.2.2.2.1.2, le_of_lt hb.2.2.2.1.1⟩))), hmem_bp 3 (by omega)⟩
        · exact ⟨mem_sq_boundary_iff.mpr (Or.inr (Or.inr (Or.inr ⟨hb.2.2.2.2.1, le_of_lt hb.2.2.2.2.2⟩))), hmem_bp 4 (by omega)⟩
    rw [hset]
    have h12 : p 1 ≠ p 2 := by intro h; have := congrArg Complex.im h; linarith [hb.2.1.2, (abs_lt.mp hb.2.2.1.2).2]
    have h13 : p 1 ≠ p 3 := by intro h; have := congrArg Complex.im h; linarith [hb.2.1.2, hb.2.2.2.1.2]
    have h14 : p 1 ≠ p 4 := by intro h; have := congrArg Complex.im h; linarith [hb.2.1.2, (abs_lt.mp hb.2.2.2.2.2).2]
    have h23 : p 2 ≠ p 3 := by intro h; have := congrArg Complex.re h; linarith [hb.2.2.1.1, (abs_lt.mp hb.2.2.2.1.1).1]
    have h24 : p 2 ≠ p 4 := by intro h; have := congrArg Complex.re h; linarith [hb.2.2.1.1, hb.2.2.2.2.1]
    have h34 : p 3 ≠ p 4 := by intro h; have := congrArg Complex.im h; linarith [hb.2.2.2.1.2, (abs_lt.mp hb.2.2.2.2.2).1]
    have hf : ({p 1, p 2, p 3, p 4} : Set ℂ) = ↑({p 1, p 2, p 3, p 4} : Finset ℂ) := by simp
    rw [hf, Set.ncard_coe_finset]
    simp [h12, h13, h14, h23, h24, h34]

/-! ### Section 2: Polygon-to-Torus Reduction -/

private lemma cos_le_cos_pi_div_n {n : ℕ} (hn : 3 ≤ n) (d : ℤ) :
    Real.cos ((2 * (d : ℝ) - 1) * Real.pi / n) ≤ Real.cos (Real.pi / n) ∧
    (Real.cos ((2 * (d : ℝ) - 1) * Real.pi / n) = Real.cos (Real.pi / n) ↔
      d % (n : ℤ) = 0 ∨ d % (n : ℤ) = 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hpi : 0 < Real.pi := Real.pi_pos
  set r : ℤ := d % (n : ℤ)
  set q : ℤ := d / (n : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg d (by omega)
  have hrn : r < (n : ℤ) := Int.emod_lt_of_pos d (by omega)
  have hd : (d : ℝ) = (n : ℝ) * (q : ℝ) + (r : ℝ) := by
    have hZ : (n : ℤ) * q + r = d := Int.mul_ediv_add_emod d (n : ℤ)
    exact_mod_cast hZ.symm
  have hshift : (2 * (d : ℝ) - 1) * Real.pi / n =
      (2 * (r : ℝ) - 1) * Real.pi / n + (q : ℝ) * (2 * Real.pi) := by
    rw [hd]; field_simp [ne_of_gt hn_pos]; ring
  rw [hshift, Real.cos_add_int_mul_two_pi]
  by_cases hr_zero : r = 0
  · rw [hr_zero]
    have heq : (2 * ((0 : ℤ) : ℝ) - 1) * Real.pi / n = -(Real.pi / n) := by push_cast; ring
    rw [heq, Real.cos_neg]
    exact ⟨le_rfl, ⟨fun _ => Or.inl rfl, fun _ => rfl⟩⟩
  · by_cases hr_one : r = 1
    · rw [hr_one]
      have heq : (2 * ((1 : ℤ) : ℝ) - 1) * Real.pi / n = Real.pi / n := by push_cast; ring
      rw [heq]
      exact ⟨le_rfl, ⟨fun _ => Or.inr rfl, fun _ => rfl⟩⟩
    · have hr2 : 2 ≤ r := by omega
      have hlt : Real.cos ((2 * (r : ℝ) - 1) * Real.pi / n) < Real.cos (Real.pi / n) := by
        by_cases hhalf : 2 * r - 1 ≤ (n : ℤ)
        · apply Real.cos_lt_cos_of_nonneg_of_le_pi
          · positivity
          · rw [div_le_iff₀ hn_pos]
            have : (2 * (r : ℝ) - 1) ≤ (n : ℝ) := by exact_mod_cast hhalf
            nlinarith
          · rw [div_lt_div_iff_of_pos_right hn_pos]
            have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
            nlinarith
        · have hbig : (n : ℤ) < 2 * r - 1 := by omega
          have hsub : Real.cos ((2 * (r : ℝ) - 1) * Real.pi / n) =
              Real.cos ((2 * (n : ℝ) - (2 * (r : ℝ) - 1)) * Real.pi / n) := by
            have : (2 * (r : ℝ) - 1) * Real.pi / n =
                2 * Real.pi - (2 * (n : ℝ) - (2 * (r : ℝ) - 1)) * Real.pi / n := by
              field_simp [ne_of_gt hn_pos]; ring
            rw [this, Real.cos_two_pi_sub]
          rw [hsub]
          apply Real.cos_lt_cos_of_nonneg_of_le_pi
          · positivity
          · rw [div_le_iff₀ hn_pos]
            have : (n : ℝ) < 2 * (r : ℝ) - 1 := by exact_mod_cast hbig
            nlinarith
          · rw [div_lt_div_iff_of_pos_right hn_pos]
            have : (r : ℝ) ≤ (n : ℝ) - 1 := by
              have : r ≤ (n : ℤ) - 1 := by omega
              exact_mod_cast this
            nlinarith
      exact ⟨le_of_lt hlt, ⟨fun heq => absurd heq (ne_of_lt hlt), fun h => by
        rcases h with h | h <;> contradiction⟩⟩

private noncomputable def outerNormal (θ₁ : ℝ) (n k : ℕ) : ℂ :=
  Complex.exp (((θ₁ + Real.pi / n + 2 * Real.pi * k / n : ℝ) : ℂ) * Complex.I)

private lemma vertex_dot_normal (c₁ : ℂ) (r₁ θ₁ : ℝ) {n : ℕ} (hn : 3 ≤ n) (k j : ℕ) :
    ((vertex c₁ r₁ θ₁ n j - c₁) * starRingEnd ℂ (outerNormal θ₁ n k)).re =
      r₁ * Real.cos ((2 * (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) - 1) * Real.pi / n) := by
  unfold vertex outerNormal
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [add_sub_cancel_left]
  have hconj : starRingEnd ℂ (Complex.exp (((θ₁ + Real.pi / n + 2 * Real.pi * k / n : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (((-(θ₁ + Real.pi / n + 2 * Real.pi * k / n) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_conj]
    congr 1
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
    ring
  rw [hconj, mul_assoc, ← Complex.exp_add]
  have harg : ((θ₁ + 2 * Real.pi * j / n : ℝ) : ℂ) * Complex.I +
      ((-(θ₁ + Real.pi / n + 2 * Real.pi * k / n) : ℝ) : ℂ) * Complex.I =
      (((2 * (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) - 1) * Real.pi / n : ℝ) : ℂ) * Complex.I := by
    rw [← add_mul, ← Complex.ofReal_add]
    congr 2
    push_cast
    field_simp [hn0]
    ring
  rw [harg, exp_real_mul_I]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero]

private lemma apothem_pos {n : ℕ} (hn : 3 ≤ n) {r₁ : ℝ} (hr₁ : 0 < r₁) :
    0 < r₁ * Real.cos (Real.pi / n) := by
  apply mul_pos hr₁
  apply Real.cos_pos_of_mem_Ioo
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · have hpos : 0 < Real.pi / n := div_pos Real.pi_pos hn_pos
    linarith [Real.pi_pos]
  · rw [div_lt_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [Real.pi_pos]

private lemma region_dot_normal_le {c₁ : ℂ} {r₁ θ₁ : ℝ} {n : ℕ} (hn : 3 ≤ n) (hr₁ : 0 < r₁)
    (k : ℕ) {z : ℂ} (hz : z ∈ region c₁ r₁ θ₁ n) :
    ((z - c₁) * starRingEnd ℂ (outerNormal θ₁ n k)).re ≤ r₁ * Real.cos (Real.pi / n) := by
  let S : Set ℂ := {w | ((w - c₁) * starRingEnd ℂ (outerNormal θ₁ n k)).re ≤ r₁ * Real.cos (Real.pi / n)}
  have hconv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    change ((x - c₁) * starRingEnd ℂ (outerNormal θ₁ n k)).re ≤ r₁ * Real.cos (Real.pi / n) at hx
    change ((y - c₁) * starRingEnd ℂ (outerNormal θ₁ n k)).re ≤ r₁ * Real.cos (Real.pi / n) at hy
    change ((a • x + b • y - c₁) * starRingEnd ℂ (outerNormal θ₁ n k)).re ≤ r₁ * Real.cos (Real.pi / n)
    have hsplit : a • x + b • y - c₁ = a • (x - c₁) + b • (y - c₁) := by
      simp only [Complex.real_smul]
      have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
      calc (a : ℂ) * x + (b : ℂ) * y - c₁
          = (a : ℂ) * x + (b : ℂ) * y - ((a : ℂ) + (b : ℂ)) * c₁ := by rw [habC, one_mul]
        _ = (a : ℂ) * (x - c₁) + (b : ℂ) * (y - c₁) := by ring
    rw [hsplit, add_mul, Complex.add_re]
    have hsmul : ∀ (t : ℝ) (u : ℂ),
        ((t : ℂ) * u * starRingEnd ℂ (outerNormal θ₁ n k)).re =
          t * (u * starRingEnd ℂ (outerNormal θ₁ n k)).re := by
      intro t u; simp [mul_assoc]
    simp only [Complex.real_smul]
    rw [hsmul, hsmul]
    have h1 := mul_le_mul_of_nonneg_left hx ha
    have h2 := mul_le_mul_of_nonneg_left hy hb
    have h3 : a * (r₁ * Real.cos (Real.pi / n)) + b * (r₁ * Real.cos (Real.pi / n)) =
        r₁ * Real.cos (Real.pi / n) := by
      rw [← add_mul, hab, one_mul]
    linarith only [h1, h2, h3]
  have hsub : region c₁ r₁ θ₁ n ⊆ S := by
    unfold region
    apply convexHull_min _ hconv
    rintro _ ⟨j, _, rfl⟩
    change ((vertex c₁ r₁ θ₁ n j - c₁) * starRingEnd ℂ (outerNormal θ₁ n k)).re ≤ _
    rw [vertex_dot_normal c₁ r₁ θ₁ hn k j]
    exact mul_le_mul_of_nonneg_left (cos_le_cos_pi_div_n hn ((j : ℤ) - (k : ℤ))).1 (le_of_lt hr₁)
  exact hsub hz

private lemma side_dot_normal_eq {c₁ : ℂ} {r₁ θ₁ : ℝ} {n : ℕ} (hn : 3 ≤ n)
    (k : ℕ) {z : ℂ} (hz : z ∈ side c₁ r₁ θ₁ n k) :
    ((z - c₁) * starRingEnd ℂ (outerNormal θ₁ n k)).re = r₁ * Real.cos (Real.pi / n) := by
  unfold side at hz
  rw [segment_eq_image] at hz
  rcases hz with ⟨t, ⟨_, _⟩, rfl⟩
  have hsplit : (1 - t) • vertex c₁ r₁ θ₁ n k + t • vertex c₁ r₁ θ₁ n (k + 1) - c₁ =
      (1 - t) • (vertex c₁ r₁ θ₁ n k - c₁) + t • (vertex c₁ r₁ θ₁ n (k + 1) - c₁) := by
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
  rw [hsplit, add_mul, Complex.add_re]
  have hsmul : ∀ (s : ℝ) (u : ℂ),
      (s • u * starRingEnd ℂ (outerNormal θ₁ n k)).re =
        s * (u * starRingEnd ℂ (outerNormal θ₁ n k)).re := by
    intro s u; simp [Complex.real_smul, mul_assoc]
  rw [hsmul, hsmul, vertex_dot_normal c₁ r₁ θ₁ hn k k, vertex_dot_normal c₁ r₁ θ₁ hn k (k + 1)]
  have h1 : (2 * (((k : ℤ) - (k : ℤ) : ℤ) : ℝ) - 1) * Real.pi / n = -(Real.pi / n) := by
    push_cast; ring
  have h2 : (2 * ((((k + 1 : ℕ) : ℤ) - (k : ℤ) : ℤ) : ℝ) - 1) * Real.pi / n = Real.pi / n := by
    push_cast; ring
  rw [h1, h2, Real.cos_neg]; ring

private lemma vertex_mod_eq (c : ℂ) (r θ : ℝ) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    vertex c r θ n (k % n) = vertex c r θ n k := by
  unfold vertex
  congr 2
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv : (k : ℝ) = (n : ℝ) * ((k / n : ℕ) : ℝ) + ((k % n : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod k n).symm
  have hargR : θ + 2 * Real.pi * (k : ℕ) / n =
      (θ + 2 * Real.pi * (k % n : ℕ) / n) + ((k / n : ℕ) : ℝ) * (2 * Real.pi) := by
    rw [hdiv]; field_simp [hn0]; ring
  have harg : ((θ + 2 * Real.pi * (k : ℕ) / n : ℝ) : ℂ) * Complex.I =
      ((θ + 2 * Real.pi * (k % n : ℕ) / n : ℝ) : ℂ) * Complex.I +
        ((k / n : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hargR]; push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

private lemma mem_side_of_region_and_dot_eq {c₁ : ℂ} {r₁ θ₁ : ℝ} {n : ℕ} (hn : 3 ≤ n) (hr₁ : 0 < r₁)
    {k : ℕ} (hk : k < n) {z : ℂ} (hz : z ∈ region c₁ r₁ θ₁ n)
    (heq : ((z - c₁) * starRingEnd ℂ (outerNormal θ₁ n k)).re = r₁ * Real.cos (Real.pi / n)) :
    z ∈ side c₁ r₁ θ₁ n k := by
  unfold region at hz
  rw [convexHull_eq] at hz
  rcases hz with ⟨ι, t, w, p, hw0, hw1, hp, rfl⟩
  let f : ℂ → ℝ := fun u => ((u - c₁) * starRingEnd ℂ (outerNormal θ₁ n k)).re
  have hf_sum : f (t.centerMass w p) = ∑ i ∈ t, w i * f (p i) := by
    rw [Finset.centerMass_eq_of_sum_1 t p hw1]
    have hsub : (∑ i ∈ t, w i • p i) - c₁ = ∑ i ∈ t, w i • (p i - c₁) := by
      have h1 : (∑ i ∈ t, w i • c₁) = c₁ := by rw [← Finset.sum_smul, hw1, one_smul]
      calc (∑ i ∈ t, w i • p i) - c₁
          = (∑ i ∈ t, w i • p i) - (∑ i ∈ t, w i • c₁) := by rw [h1]
        _ = ∑ i ∈ t, (w i • p i - w i • c₁) := by rw [← Finset.sum_sub_distrib]
        _ = ∑ i ∈ t, w i • (p i - c₁) := Finset.sum_congr rfl fun i _ => (smul_sub (w i) (p i) c₁).symm
    change (((∑ i ∈ t, w i • p i) - c₁) * starRingEnd ℂ (outerNormal θ₁ n k)).re = _
    rw [hsub, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [f, Complex.real_smul, mul_assoc]
  have hle : ∀ i ∈ t, f (p i) ≤ r₁ * Real.cos (Real.pi / n) := by
    intro i hi
    rcases hp i hi with ⟨j, _, hpi⟩
    rw [← hpi]
    dsimp [f]
    rw [vertex_dot_normal c₁ r₁ θ₁ hn k j]
    exact mul_le_mul_of_nonneg_left (cos_le_cos_pi_div_n hn ((j : ℤ) - (k : ℤ))).1 (le_of_lt hr₁)
  have hzero : ∀ i ∈ t, w i ≠ 0 → f (p i) = r₁ * Real.cos (Real.pi / n) := by
    intro i hi hwi
    by_contra hne
    have hlt : f (p i) < r₁ * Real.cos (Real.pi / n) := lt_of_le_of_ne (hle i hi) hne
    have hsum_lt : ∑ i' ∈ t, w i' * f (p i') < ∑ i' ∈ t, w i' * (r₁ * Real.cos (Real.pi / n)) := by
      apply Finset.sum_lt_sum
      · intro i' hi'; exact mul_le_mul_of_nonneg_left (hle i' hi') (hw0 i' hi')
      · exact ⟨i, hi, mul_lt_mul_of_pos_left hlt (lt_of_le_of_ne (hw0 i hi) (Ne.symm hwi))⟩
    rw [← Finset.sum_mul, hw1, one_mul] at hsum_lt
    linarith [hf_sum, heq]
  have hmem_seg : ∀ i ∈ t, w i ≠ 0 → p i ∈ side c₁ r₁ θ₁ n k := by
    intro i hi hwi
    rcases hp i hi with ⟨j, hj, hpi⟩
    simp only [Finset.coe_range, Set.mem_Iio] at hj
    have hfeq := hzero i hi hwi
    rw [← hpi] at hfeq
    dsimp [f] at hfeq
    rw [vertex_dot_normal c₁ r₁ θ₁ hn k j] at hfeq
    have hcos : Real.cos ((2 * (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) - 1) * Real.pi / n) = Real.cos (Real.pi / n) :=
      mul_left_cancel₀ (ne_of_gt hr₁) hfeq
    have hmod := (cos_le_cos_pi_div_n hn ((j : ℤ) - (k : ℤ))).2.mp hcos
    rw [← hpi]
    dsimp only
    unfold side
    have hdiv := Int.mul_ediv_add_emod ((j : ℤ) - (k : ℤ)) (n : ℤ)
    rcases hmod with h0 | h1
    · rw [h0, add_zero] at hdiv
      set qz := ((j : ℤ) - (k : ℤ)) / (n : ℤ)
      have hqz : qz = 0 := by nlinarith
      rw [hqz] at hdiv
      have hjk : j = k := by omega
      subst hjk; exact left_mem_segment ℝ _ _
    · rw [h1] at hdiv
      set qz := ((j : ℤ) - (k : ℤ)) / (n : ℤ)
      have hqz : qz = 0 ∨ qz = -1 := by
        have : -1 ≤ qz := by nlinarith
        have : qz ≤ 0 := by nlinarith
        omega
      rcases hqz with hqz | hqz
      · rw [hqz] at hdiv
        have hjk : j = k + 1 := by omega
        rw [hjk]; exact right_mem_segment ℝ _ _
      · rw [hqz] at hdiv
        have hjk : j = 0 ∧ k + 1 = n := by omega
        rw [hjk.1]
        have hv0 : vertex c₁ r₁ θ₁ n 0 = vertex c₁ r₁ θ₁ n (k + 1) := by
          rw [hjk.2, ← vertex_mod_eq c₁ r₁ θ₁ (by omega) n, Nat.mod_self]
        rw [hv0]; exact right_mem_segment ℝ _ _
  rw [Finset.centerMass_eq_of_sum_1 t p hw1]
  let t' := t.filter (fun i => w i ≠ 0)
  have hsum_eq : ∑ i ∈ t, w i • p i = ∑ i ∈ t', w i • p i := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hni
    simp only [Finset.mem_filter, not_and, Decidable.not_not] at hni
    rw [hni hi, zero_smul]
  have hw1' : ∑ i ∈ t', w i = 1 := by
    rw [← hw1]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hni
    simp only [Finset.mem_filter, not_and, Decidable.not_not] at hni
    exact hni hi
  rw [hsum_eq]
  have hconv : Convex ℝ (side c₁ r₁ θ₁ n k) := convex_segment _ _
  exact hconv.sum_mem (fun i hi => hw0 i (Finset.mem_of_mem_filter i hi)) hw1'
    (fun i hi => hmem_seg i (Finset.mem_of_mem_filter i hi) (Finset.mem_filter.mp hi).2)

private lemma vertex_injective_mod {c : ℂ} {r θ : ℝ} {n : ℕ} (hn : 3 ≤ n) (hr : 0 < r)
    {j₁ j₂ : ℕ} (hj₁ : j₁ < n) (hj₂ : j₂ < n)
    (heq : vertex c r θ n j₁ = vertex c r θ n j₂) : j₁ = j₂ := by
  unfold vertex at heq
  have h1 : Complex.exp (((θ + 2 * Real.pi * j₁ / n : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((θ + 2 * Real.pi * j₂ / n : ℝ) : ℂ) * Complex.I) := by
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
    exact mul_left_cancel₀ hrC (add_left_cancel heq)
  rw [Complex.exp_eq_exp_iff_exists_int] at h1
  rcases h1 with ⟨k, hk⟩
  have hkR : (θ + 2 * Real.pi * j₁ / n) = (θ + 2 * Real.pi * j₂ / n) + (k : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.im hk
    simp [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at this
    linarith
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi0 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hdiff : ((j₁ : ℝ) - (j₂ : ℝ)) = (k : ℝ) * (n : ℝ) := by
    have h2 : 2 * Real.pi * ((j₁ : ℝ) - (j₂ : ℝ)) / n = (k : ℝ) * (2 * Real.pi) := by
      have : 2 * Real.pi * (j₁ : ℝ) / n - 2 * Real.pi * (j₂ : ℝ) / n = (k : ℝ) * (2 * Real.pi) := by linarith
      linarith [show 2 * Real.pi * ((j₁ : ℝ) - (j₂ : ℝ)) / n =
        2 * Real.pi * (j₁ : ℝ) / n - 2 * Real.pi * (j₂ : ℝ) / n by ring]
    have h3 : ((j₁ : ℝ) - (j₂ : ℝ)) / n = (k : ℝ) := by
      apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hpi0)
      calc 2 * Real.pi * (((j₁ : ℝ) - (j₂ : ℝ)) / n)
          = 2 * Real.pi * ((j₁ : ℝ) - (j₂ : ℝ)) / n := by ring
        _ = (k : ℝ) * (2 * Real.pi) := h2
        _ = 2 * Real.pi * (k : ℝ) := by ring
    exact (div_eq_iff hn0).mp h3
  have hdiffZ : (j₁ : ℤ) - (j₂ : ℤ) = k * (n : ℤ) := by exact_mod_cast hdiff
  have hk0 : k = 0 := by nlinarith
  subst hk0; omega

private lemma contact_is_inner_vertex {n m : ℕ} {c₁ c₂ : ℂ} {r₁ r₂ θ₁ θ₂ : ℝ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hsub : region c₂ r₂ θ₂ m ⊆ region c₁ r₁ θ₁ n)
    (hss : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range m,
      (side c₁ r₁ θ₁ n i ∩ side c₂ r₂ θ₂ m j).Subsingleton)
    {p : ℂ} (hp : p ∈ boundaryPoly c₁ r₁ θ₁ n ∩ boundaryPoly c₂ r₂ θ₂ m) :
    ∃ i < n, ∃ j < m, p = vertex c₂ r₂ θ₂ m j ∧
      ((vertex c₂ r₂ θ₂ m j - c₁) * starRingEnd ℂ (outerNormal θ₁ n i)).re =
        r₁ * Real.cos (Real.pi / n) := by
  rcases hp with ⟨hp1, hp2⟩
  unfold boundaryPoly at hp1 hp2
  simp only [Set.mem_iUnion, Finset.mem_range] at hp1 hp2
  rcases hp1 with ⟨i, hi, hpi⟩
  rcases hp2 with ⟨j, hj, hpj⟩
  have hdotp : ((p - c₁) * starRingEnd ℂ (outerNormal θ₁ n i)).re = r₁ * Real.cos (Real.pi / n) :=
    side_dot_normal_eq hn i hpi
  have hu0 : vertex c₂ r₂ θ₂ m j ∈ region c₁ r₁ θ₁ n :=
    hsub (subset_convexHull ℝ _ ⟨j, Finset.mem_range.mpr hj, rfl⟩)
  have hu1 : vertex c₂ r₂ θ₂ m (j + 1) ∈ region c₁ r₁ θ₁ n := by
    rw [← vertex_mod_eq c₂ r₂ θ₂ (by omega) (j + 1)]
    exact hsub (subset_convexHull ℝ _ ⟨(j + 1) % m, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), rfl⟩)
  have hle0 := region_dot_normal_le hn hr₁ i hu0
  have hle1 := region_dot_normal_le hn hr₁ i hu1
  unfold side at hpj
  rw [segment_eq_image] at hpj
  rcases hpj with ⟨t, ⟨ht0, ht1⟩, hp_eq⟩
  have hdot_combo : ((p - c₁) * starRingEnd ℂ (outerNormal θ₁ n i)).re =
      (1 - t) * ((vertex c₂ r₂ θ₂ m j - c₁) * starRingEnd ℂ (outerNormal θ₁ n i)).re +
      t * ((vertex c₂ r₂ θ₂ m (j + 1) - c₁) * starRingEnd ℂ (outerNormal θ₁ n i)).re := by
    rw [← hp_eq]
    have hsplit : (1 - t) • vertex c₂ r₂ θ₂ m j + t • vertex c₂ r₂ θ₂ m (j + 1) - c₁ =
        (1 - t) • (vertex c₂ r₂ θ₂ m j - c₁) + t • (vertex c₂ r₂ θ₂ m (j + 1) - c₁) := by
      simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
    rw [hsplit, add_mul, Complex.add_re]
    have hsmul : ∀ (s : ℝ) (u : ℂ),
        (s • u * starRingEnd ℂ (outerNormal θ₁ n i)).re =
          s * (u * starRingEnd ℂ (outerNormal θ₁ n i)).re := by
      intro s u; simp [Complex.real_smul, mul_assoc]
    rw [hsmul, hsmul]
  by_cases ht_zero : t = 0
  · subst ht_zero
    simp only [sub_zero, one_smul, zero_smul, add_zero] at hp_eq
    refine ⟨i, hi, j, hj, hp_eq.symm, ?_⟩
    rw [hp_eq]; exact hdotp
  · by_cases ht_one : t = 1
    · subst ht_one
      simp only [sub_self, zero_smul, one_smul, zero_add] at hp_eq
      refine ⟨i, hi, (j + 1) % m, Nat.mod_lt _ (by omega), ?_, ?_⟩
      · rw [vertex_mod_eq c₂ r₂ θ₂ (by omega), hp_eq]
      · rw [vertex_mod_eq c₂ r₂ θ₂ (by omega), hp_eq]; exact hdotp
    · exfalso
      have ht0' : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_zero)
      have ht1' : 0 < 1 - t := by linarith [lt_of_le_of_ne ht1 ht_one]
      have heq0 : ((vertex c₂ r₂ θ₂ m j - c₁) * starRingEnd ℂ (outerNormal θ₁ n i)).re =
          r₁ * Real.cos (Real.pi / n) := by nlinarith
      have heq1 : ((vertex c₂ r₂ θ₂ m (j + 1) - c₁) * starRingEnd ℂ (outerNormal θ₁ n i)).re =
          r₁ * Real.cos (Real.pi / n) := by nlinarith
      have hs0 : vertex c₂ r₂ θ₂ m j ∈ side c₁ r₁ θ₁ n i ∩ side c₂ r₂ θ₂ m j :=
        ⟨mem_side_of_region_and_dot_eq hn hr₁ hi hu0 heq0, left_mem_segment ℝ _ _⟩
      have hs1 : vertex c₂ r₂ θ₂ m (j + 1) ∈ side c₁ r₁ θ₁ n i ∩ side c₂ r₂ θ₂ m j :=
        ⟨mem_side_of_region_and_dot_eq hn hr₁ hi hu1 heq1, right_mem_segment ℝ _ _⟩
      have hsame := hss i (Finset.mem_range.mpr hi) j (Finset.mem_range.mpr hj) hs0 hs1
      rw [← vertex_mod_eq c₂ r₂ θ₂ (by omega) (j + 1)] at hsame
      have hjeq := vertex_injective_mod hm hr₂ hj (Nat.mod_lt _ (by omega)) hsame
      have : (j + 1) % m ≠ j := by
        by_cases hjm : j + 1 < m
        · rw [Nat.mod_eq_of_lt hjm]; omega
        · have : j + 1 = m := by omega
          rw [this, Nat.mod_self]; omega
      exact this hjeq.symm

/-! ### Section 3: Torus Formulation and Reparametrization -/

private noncomputable def torusPt (u v : ℝ) : Fin 4 → ℝ :=
  ![Real.cos u, Real.sin u, Real.cos v, Real.sin v]

private noncomputable def toPt (q ν : ℕ) (k s : ℤ) : Fin 4 → ℝ :=
  torusPt (2 * Real.pi * (k : ℝ) / (q : ℝ)) (2 * Real.pi * (s : ℝ) / ((q : ℝ) * (ν : ℝ)))

private noncomputable def gammaPt (q ν p : ℕ) (x : Fin q × Fin ν) : Fin 4 → ℝ :=
  toPt q ν (x.1.val : ℤ) ((x.1.val : ℤ) * (p : ℤ) + (x.2.val : ℤ) * (q : ℤ))

private lemma dot_torusPt (ρ : Fin 4 → ℝ) (u v : ℝ) :
    ρ ⬝ᵥ torusPt u v =
      ρ 0 * Real.cos u + ρ 1 * Real.sin u + ρ 2 * Real.cos v + ρ 3 * Real.sin v := by
  simp [dotProduct, torusPt, Fin.sum_univ_four]

private lemma contacts_le_torus_hits {n m : ℕ} {c₁ c₂ : ℂ} {r₁ r₂ θ₁ θ₂ : ℝ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) (hcop : Nat.Coprime n m) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hsub : region c₂ r₂ θ₂ m ⊆ region c₁ r₁ θ₁ n)
    (hss : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range m,
      (side c₁ r₁ θ₁ n i ∩ side c₂ r₂ θ₂ m j).Subsingleton) :
    ∃ (p : ℕ), 0 < p ∧ p < n ∧ Nat.Coprime p n ∧
      ∃ (ρ : Fin 4 → ℝ), (ρ 2 ≠ 0 ∨ ρ 3 ≠ 0) ∧
        (∀ x : Fin n × Fin m, ρ ⬝ᵥ gammaPt n m p x ≤ 1) ∧
        (boundaryPoly c₁ r₁ θ₁ n ∩ boundaryPoly c₂ r₂ θ₂ m).ncard ≤
          (Finset.univ.filter (fun x : Fin n × Fin m => ρ ⬝ᵥ gammaPt n m p x = 1)).card := by
  have hm_mod_ne : m % n ≠ 0 := by
    intro h0
    have hdvd : n ∣ m := Nat.dvd_of_mod_eq_zero h0
    have hg : n ∣ Nat.gcd n m := Nat.dvd_gcd dvd_rfl hdvd
    rw [hcop.gcd_eq_one] at hg
    have := Nat.le_of_dvd one_pos hg
    omega
  have hm_mod_lt : m % n < n := Nat.mod_lt m (by omega)
  let p : ℕ := n - m % n
  have hp0 : 0 < p := by dsimp [p]; omega
  have hpn : p < n := by dsimp [p]; omega
  let c : ℕ := m / n + 1
  have hpm : p + m = c * n := by
    have hdiv := Nat.div_add_mod m n
    have hmul : (m / n + 1) * n = n * (m / n) + n := by ring
    dsimp [p, c]; omega
  have hcop_pn : Nat.Coprime p n := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have h1 : Nat.gcd p n ∣ p := Nat.gcd_dvd_left p n
    have h2 : Nat.gcd p n ∣ n := Nat.gcd_dvd_right p n
    have h3 : Nat.gcd p n ∣ c * n := dvd_mul_of_dvd_right h2 c
    have h4 : Nat.gcd p n ∣ m := by
      have : p + m = c * n := hpm
      exact (Nat.dvd_add_right h1).mp (this.symm ▸ h3)
    have h5 : Nat.gcd p n ∣ Nat.gcd n m := Nat.dvd_gcd h2 h4
    rw [hcop.gcd_eq_one] at h5
    exact Nat.eq_one_of_dvd_one h5
  let a₁ : ℝ := r₁ * Real.cos (Real.pi / n)
  have ha₁ : 0 < a₁ := apothem_pos hn hr₁
  let φ₁ : ℝ := θ₁ + Real.pi / n
  let w : ℂ := (c₂ - c₁) * Complex.exp (((-φ₁ : ℝ) : ℂ) * Complex.I) / (a₁ : ℂ)
  let s : ℂ := ((r₂ / a₁ : ℝ) : ℂ) * Complex.exp (((θ₂ - φ₁ : ℝ) : ℂ) * Complex.I)
  let ρ : Fin 4 → ℝ := ![w.re, w.im, s.re, -s.im]
  have hs_ne : ρ 2 ≠ 0 ∨ ρ 3 ≠ 0 := by
    by_contra h
    push Not at h
    have hsre : s.re = 0 := h.1
    have hsim : s.im = 0 := by have := h.2; dsimp [ρ] at this; linarith
    have hs0 : s = 0 := Complex.ext hsre hsim
    have hr2a : ((r₂ / a₁ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (div_pos hr₂ ha₁))
    exact mul_ne_zero hr2a (Complex.exp_ne_zero _) hs0
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdot_eq : ∀ (k : ℕ) (r : ℕ) (hk : k < n) (hr : r < m),
      ((vertex c₂ r₂ θ₂ m ((c * k + r) % m) - c₁) * starRingEnd ℂ (outerNormal θ₁ n k)).re / a₁ =
        ρ ⬝ᵥ gammaPt n m p (⟨k, hk⟩, ⟨r, hr⟩) := by
    intro k r hk hr
    set j := (c * k + r) % m
    have hconj : starRingEnd ℂ (outerNormal θ₁ n k) =
        Complex.exp (((-φ₁ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((-(2 * Real.pi * k / n) : ℝ) : ℂ) * Complex.I) := by
      unfold outerNormal
      rw [← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
      dsimp [φ₁]; push_cast; ring
    have hv_sub : (vertex c₂ r₂ θ₂ m j - c₁) * starRingEnd ℂ (outerNormal θ₁ n k) / (a₁ : ℂ) =
        w * Complex.exp (((-(2 * Real.pi * k / n) : ℝ) : ℂ) * Complex.I) +
        s * Complex.exp (((2 * Real.pi * j / m - 2 * Real.pi * k / n : ℝ) : ℂ) * Complex.I) := by
      unfold vertex
      rw [hconj]
      have ha₁C : (a₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ha₁)
      have hexp2 : Complex.exp (((θ₂ + 2 * Real.pi * j / m : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (((-φ₁ : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((-(2 * Real.pi * k / n) : ℝ) : ℂ) * Complex.I)) =
          Complex.exp (((θ₂ - φ₁ : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((2 * Real.pi * j / m - 2 * Real.pi * k / n : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      dsimp [w, s]
      calc (c₂ + (r₂ : ℂ) * Complex.exp (((θ₂ + 2 * Real.pi * j / m : ℝ) : ℂ) * Complex.I) - c₁) *
            (Complex.exp (((-φ₁ : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((-(2 * Real.pi * k / n) : ℝ) : ℂ) * Complex.I)) / (a₁ : ℂ)
          = (c₂ - c₁) * Complex.exp (((-φ₁ : ℝ) : ℂ) * Complex.I) / (a₁ : ℂ) *
              Complex.exp (((-(2 * Real.pi * k / n) : ℝ) : ℂ) * Complex.I) +
            ((r₂ : ℂ) / (a₁ : ℂ)) *
              (Complex.exp (((θ₂ + 2 * Real.pi * j / m : ℝ) : ℂ) * Complex.I) *
                (Complex.exp (((-φ₁ : ℝ) : ℂ) * Complex.I) *
                  Complex.exp (((-(2 * Real.pi * k / n) : ℝ) : ℂ) * Complex.I))) := by ring
        _ = (c₂ - c₁) * Complex.exp (((-φ₁ : ℝ) : ℂ) * Complex.I) / (a₁ : ℂ) *
              Complex.exp (((-(2 * Real.pi * k / n) : ℝ) : ℂ) * Complex.I) +
            ((r₂ / a₁ : ℝ) : ℂ) * Complex.exp (((θ₂ - φ₁ : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((2 * Real.pi * j / m - 2 * Real.pi * k / n : ℝ) : ℂ) * Complex.I) := by
            rw [hexp2, Complex.ofReal_div]; ring
    have hre_div : ((vertex c₂ r₂ θ₂ m j - c₁) * starRingEnd ℂ (outerNormal θ₁ n k)).re / a₁ =
        ((vertex c₂ r₂ θ₂ m j - c₁) * starRingEnd ℂ (outerNormal θ₁ n k) / (a₁ : ℂ)).re := by
      rw [Complex.div_ofReal_re]
    rw [hre_div, hv_sub, Complex.add_re, exp_real_mul_I, exp_real_mul_I]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, add_zero, Real.cos_neg, Real.sin_neg]
    unfold gammaPt toPt
    rw [dot_torusPt]
    simp only [ρ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    have hangle : 2 * Real.pi * ((k : ℤ) * (p : ℤ) + (r : ℤ) * (n : ℤ) : ℝ) / ((n : ℝ) * (m : ℝ)) =
        (2 * Real.pi * (j : ℝ) / (m : ℝ) - 2 * Real.pi * (k : ℝ) / (n : ℝ)) +
          (((c * k + r) / m : ℕ) : ℤ) * (2 * Real.pi) := by
      have hpR : (p : ℝ) = (c : ℝ) * (n : ℝ) - (m : ℝ) := by
        have : (p : ℝ) + (m : ℝ) = (c : ℝ) * (n : ℝ) := by exact_mod_cast hpm
        linarith
      have hdivR : (c : ℝ) * (k : ℝ) + (r : ℝ) =
          (m : ℝ) * (((c * k + r) / m : ℕ) : ℝ) + (j : ℝ) := by
        have := Nat.div_add_mod (c * k + r) m
        exact_mod_cast this.symm
      push_cast
      rw [hpR]
      have hrat_eq : ((k : ℝ) * ((c : ℝ) * (n : ℝ) - (m : ℝ)) + (r : ℝ) * (n : ℝ)) / ((n : ℝ) * (m : ℝ)) =
          (j : ℝ) / (m : ℝ) - (k : ℝ) / (n : ℝ) + (((c * k + r) / m : ℕ) : ℝ) := by
        field_simp [hn0, hm0]
        nlinarith [hdivR]
      calc 2 * Real.pi * ((k : ℝ) * ((c : ℝ) * (n : ℝ) - (m : ℝ)) + (r : ℝ) * (n : ℝ)) / ((n : ℝ) * (m : ℝ))
          = 2 * Real.pi * (((k : ℝ) * ((c : ℝ) * (n : ℝ) - (m : ℝ)) + (r : ℝ) * (n : ℝ)) / ((n : ℝ) * (m : ℝ))) := by ring
        _ = 2 * Real.pi * ((j : ℝ) / (m : ℝ) - (k : ℝ) / (n : ℝ) + (((c * k + r) / m : ℕ) : ℝ)) := by rw [hrat_eq]
        _ = 2 * Real.pi * (j : ℝ) / (m : ℝ) - 2 * Real.pi * (k : ℝ) / (n : ℝ) +
              (((c * k + r) / m : ℕ) : ℝ) * (2 * Real.pi) := by ring
    have hcos_eq : Real.cos (2 * Real.pi * (((k : ℤ) * (p : ℤ) + (r : ℤ) * (n : ℤ) : ℤ) : ℝ) / ((n : ℝ) * (m : ℝ))) =
        Real.cos (2 * Real.pi * (j : ℝ) / (m : ℝ) - 2 * Real.pi * (k : ℝ) / (n : ℝ)) := by
      have hangle' : 2 * Real.pi * (((k : ℤ) * (p : ℤ) + (r : ℤ) * (n : ℤ) : ℤ) : ℝ) / ((n : ℝ) * (m : ℝ)) =
          (2 * Real.pi * (j : ℝ) / (m : ℝ) - 2 * Real.pi * (k : ℝ) / (n : ℝ)) +
            (((c * k + r) / m : ℕ) : ℤ) * (2 * Real.pi) := by
        simpa using hangle
      rw [hangle', Real.cos_add_int_mul_two_pi]
    have hsin_eq : Real.sin (2 * Real.pi * (((k : ℤ) * (p : ℤ) + (r : ℤ) * (n : ℤ) : ℤ) : ℝ) / ((n : ℝ) * (m : ℝ))) =
        Real.sin (2 * Real.pi * (j : ℝ) / (m : ℝ) - 2 * Real.pi * (k : ℝ) / (n : ℝ)) := by
      have hangle' : 2 * Real.pi * (((k : ℤ) * (p : ℤ) + (r : ℤ) * (n : ℤ) : ℤ) : ℝ) / ((n : ℝ) * (m : ℝ)) =
          (2 * Real.pi * (j : ℝ) / (m : ℝ) - 2 * Real.pi * (k : ℝ) / (n : ℝ)) +
            (((c * k + r) / m : ℕ) : ℤ) * (2 * Real.pi) := by
        simpa using hangle
      rw [hangle', Real.sin_add_int_mul_two_pi]
    rw [hcos_eq, hsin_eq]
    push_cast
    ring
  refine ⟨p, hp0, hpn, hcop_pn, ρ, hs_ne, ?_, ?_⟩
  · intro ⟨⟨k, hk⟩, ⟨r, hr⟩⟩
    rw [← hdot_eq k r hk hr, div_le_one ha₁]
    have hv_mem : vertex c₂ r₂ θ₂ m ((c * k + r) % m) ∈ region c₁ r₁ θ₁ n :=
      hsub (subset_convexHull ℝ _ ⟨(c * k + r) % m, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), rfl⟩)
    exact region_dot_normal_le hn hr₁ k hv_mem
  · let hitSet := Finset.univ.filter (fun x : Fin n × Fin m => ρ ⬝ᵥ gammaPt n m p x = 1)
    let decode : Fin n × Fin m → ℂ := fun x => vertex c₂ r₂ θ₂ m ((c * x.1.val + x.2.val) % m)
    have hsubset : boundaryPoly c₁ r₁ θ₁ n ∩ boundaryPoly c₂ r₂ θ₂ m ⊆
        ↑(hitSet.image decode) := by
      intro pt hpt
      rcases contact_is_inner_vertex hn hm hr₁ hr₂ hsub hss hpt with ⟨k, hk, j, hj, hpt_eq, hdot⟩
      let r : ℕ := (j + m - (c * k) % m) % m
      have hr : r < m := Nat.mod_lt _ (by omega)
      have hmod : (c * k + r) % m = j := by
        have hlt : (c * k) % m < m := Nat.mod_lt _ (by omega)
        have h1 : (c * k + r) % m = ((c * k) % m + (j + m - (c * k) % m)) % m := by
          dsimp [r]
          rw [Nat.add_mod, Nat.mod_mod]
          conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
        rw [h1]
        have h2 : (c * k) % m + (j + m - (c * k) % m) = j + m := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨(⟨k, hk⟩, ⟨r, hr⟩), ?_, ?_⟩
      · simp only [hitSet, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hdot_eq k r hk hr, hmod, hdot, div_self (ne_of_gt ha₁)]
      · dsimp [decode]; rw [hmod, ← hpt_eq]
    calc (boundaryPoly c₁ r₁ θ₁ n ∩ boundaryPoly c₂ r₂ θ₂ m).ncard
        ≤ (↑(hitSet.image decode) : Set ℂ).ncard := Set.ncard_le_ncard hsubset (Finset.finite_toSet _)
      _ = (hitSet.image decode).card := Set.ncard_coe_finset _
      _ ≤ hitSet.card := Finset.card_image_le


end Polygon

section Torus

open Real

/-! ### Section 4: Analytical & Convexity Lemmas for Gueritaud's Facet Proof -/

/-- For `0 < r < 1`, `u ↦ sin (r * u) / sin u` is strictly increasing on `(0, π/2]`. -/
private lemma sin_mul_div_sin_strictMono {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    StrictMonoOn (fun u => Real.sin (r * u) / Real.sin u) (Set.Ioc 0 (Real.pi / 2)) := by
  let h : ℝ → ℝ := fun u => r * Real.cos (r * u) * Real.sin u - Real.sin (r * u) * Real.cos u
  have hderiv_h : ∀ u : ℝ, HasDerivAt h ((1 - r ^ 2) * Real.sin (r * u) * Real.sin u) u := by
    intro u
    have h1 : HasDerivAt (fun x => r * x) r u := by
      simpa using (hasDerivAt_id u).const_mul r
    have hcos : HasDerivAt (fun x => Real.cos (r * x)) (-Real.sin (r * u) * r) u :=
      (Real.hasDerivAt_cos (r * u)).comp u h1
    have hsin : HasDerivAt (fun x => Real.sin (r * x)) (Real.cos (r * u) * r) u :=
      (Real.hasDerivAt_sin (r * u)).comp u h1
    have ha := (hcos.const_mul r).mul (Real.hasDerivAt_sin u)
    have hb := hsin.mul (Real.hasDerivAt_cos u)
    have hsub := ha.sub hb
    have heq : r * (-Real.sin (r * u) * r) * Real.sin u + r * Real.cos (r * u) * Real.cos u -
        (Real.cos (r * u) * r * Real.cos u + Real.sin (r * u) * -Real.sin u) =
        (1 - r ^ 2) * Real.sin (r * u) * Real.sin u := by ring
    exact heq ▸ hsub
  have h_pos : ∀ u ∈ Set.Ioc 0 (Real.pi / 2), 0 < h u := by
    intro u ⟨hu0, hupi⟩
    have hmono : StrictMonoOn h (Set.Icc 0 (Real.pi / 2)) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
      · exact (continuous_iff_continuousAt.mpr fun x => (hderiv_h x).continuousAt).continuousOn
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hderiv_h x).deriv]
        have h1 : 0 < 1 - r ^ 2 := by nlinarith
        have h2 : 0 < Real.sin (r * x) :=
          Real.sin_pos_of_pos_of_lt_pi (mul_pos hr0 hx.1) (by nlinarith [hx.2, Real.pi_pos])
        have h3 : 0 < Real.sin x :=
          Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
        exact mul_pos (mul_pos h1 h2) h3
    have h0 : h 0 = 0 := by simp [h]
    rw [← h0]
    exact hmono ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨le_of_lt hu0, hupi⟩ hu0
  apply strictMonoOn_of_deriv_pos (convex_Ioc 0 (Real.pi / 2))
  · refine ContinuousOn.div ?_ Real.continuous_sin.continuousOn ?_
    · exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
    · intro u hu
      exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos]))
  · intro u hu
    rw [interior_Ioc] at hu
    have hsin_ne : Real.sin u ≠ 0 :=
      ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos]))
    have h1 : HasDerivAt (fun x => Real.sin (r * x)) (Real.cos (r * u) * r) u :=
      (Real.hasDerivAt_sin (r * u)).comp u (by simpa using (hasDerivAt_id u).const_mul r)
    have hdiv := h1.div (Real.hasDerivAt_sin u) hsin_ne
    have heq : (Real.cos (r * u) * r * Real.sin u - Real.sin (r * u) * Real.cos u) / Real.sin u ^ 2 =
        h u / Real.sin u ^ 2 := by dsimp [h]; ring
    have hd : HasDerivAt (fun x => Real.sin (r * x) / Real.sin x) (h u / Real.sin u ^ 2) u :=
      heq ▸ hdiv
    rw [hd.deriv]
    exact div_pos (h_pos u ⟨hu.1, le_of_lt hu.2⟩) (sq_pos_of_ne_zero hsin_ne)

/-- Proposition 5 of Gueritaud (extended to `t, t' ≤ π/2`). -/
private lemma sin_div_sin_lt {s t s' t' : ℝ}
    (hs : 0 < s) (hst : s < t) (ht : t ≤ Real.pi / 2)
    (hs' : 0 < s') (hst' : s' < t') (ht' : t' ≤ Real.pi / 2)
    (hss' : s < s') (hratio : s / t ≤ s' / t') :
    Real.sin s / Real.sin t < Real.sin s' / Real.sin t' := by
  have ht_pos : 0 < t := lt_trans hs hst
  have ht'_pos : 0 < t' := lt_trans hs' hst'
  let r : ℝ := s' / t'
  have hr0 : 0 < r := div_pos hs' ht'_pos
  have hr1 : r < 1 := (div_lt_one ht'_pos).mpr hst'
  let t0 : ℝ := s / r
  have ht0_pos : 0 < t0 := div_pos hs hr0
  have ht0_lt_t' : t0 < t' := by
    dsimp [t0, r]
    rw [div_div_eq_mul_div, div_lt_iff₀ hs']
    nlinarith
  have ht0_le_t : t0 ≤ t := by
    dsimp [t0]
    rw [div_le_iff₀ hr0]
    have hmul := mul_le_mul_of_nonneg_right hratio (le_of_lt ht_pos)
    rw [div_mul_cancel₀ _ (ne_of_gt ht_pos)] at hmul
    change s ≤ t * (s' / t')
    linarith
  have hsin_le : Real.sin t0 ≤ Real.sin t :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) ht ht0_le_t
  have hsin_t0_pos : 0 < Real.sin t0 :=
    Real.sin_pos_of_pos_of_lt_pi ht0_pos (by linarith [ht0_lt_t', ht', Real.pi_pos])
  have hsin_s_pos : 0 < Real.sin s :=
    Real.sin_pos_of_pos_of_lt_pi hs (by linarith [hst, ht, Real.pi_pos])
  have hstep1 : Real.sin s / Real.sin t ≤ Real.sin s / Real.sin t0 :=
    div_le_div_of_nonneg_left (le_of_lt hsin_s_pos) hsin_t0_pos hsin_le
  have hstep2 : Real.sin (r * t0) / Real.sin t0 < Real.sin (r * t') / Real.sin t' :=
    sin_mul_div_sin_strictMono hr0 hr1 ⟨ht0_pos, le_trans (le_of_lt ht0_lt_t') ht'⟩
      ⟨ht'_pos, ht'⟩ ht0_lt_t'
  have hr_t0 : r * t0 = s := mul_div_cancel₀ s (ne_of_gt hr0)
  have hr_t' : r * t' = s' := div_mul_cancel₀ s' (ne_of_gt ht'_pos)
  rw [hr_t0, hr_t'] at hstep2
  exact lt_of_le_of_lt hstep1 hstep2

/-- For `r > 1`, `u ↦ tan (r * u) / tan u` is strictly increasing on `(0, π / (2 * r))`. -/
private lemma tan_mul_div_tan_strictMono {r : ℝ} (hr : 1 < r) :
    StrictMonoOn (fun u => Real.tan (r * u) / Real.tan u) (Set.Ioo 0 (Real.pi / (2 * r))) := by
  have hr0 : 0 < r := by linarith
  let k : ℝ → ℝ := fun t => r * Real.sin t - Real.sin (r * t)
  have hk_deriv : ∀ t : ℝ, HasDerivAt k (r * (Real.cos t - Real.cos (r * t))) t := by
    intro t
    have h1 := (Real.hasDerivAt_sin t).const_mul r
    have h2 := (Real.hasDerivAt_sin (r * t)).comp t (by simpa using (hasDerivAt_id t).const_mul r)
    have hsub := h1.sub h2
    have heq : r * Real.cos t - Real.cos (r * t) * r = r * (Real.cos t - Real.cos (r * t)) := by ring
    exact heq ▸ hsub
  have hk_pos : ∀ t ∈ Set.Ioo 0 (Real.pi / r), 0 < k t := by
    intro t ⟨ht0, htr⟩
    have hmono : StrictMonoOn k (Set.Icc 0 (Real.pi / r)) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / r))
      · exact (continuous_iff_continuousAt.mpr fun x => (hk_deriv x).continuousAt).continuousOn
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hk_deriv x).deriv]
        apply mul_pos hr0
        have hrx_lt : r * x < Real.pi := by
          have := mul_lt_mul_of_pos_left hx.2 hr0
          rwa [mul_div_cancel₀ _ (ne_of_gt hr0)] at this
        have hlt : Real.cos (r * x) < Real.cos x :=
          Real.cos_lt_cos_of_nonneg_of_le_pi (le_of_lt hx.1) (le_of_lt hrx_lt)
            (by nlinarith [hx.1, hr])
        linarith
    have hk0 : k 0 = 0 := by simp [k]
    rw [← hk0]
    exact hmono ⟨le_rfl, le_of_lt (div_pos Real.pi_pos hr0)⟩ ⟨le_of_lt ht0, le_of_lt htr⟩ ht0
  have hcos_pos : ∀ u ∈ Set.Ioo 0 (Real.pi / (2 * r)), 0 < Real.cos u ∧ 0 < Real.cos (r * u) := by
    intro u ⟨hu0, hur⟩
    have hru : r * u < Real.pi / 2 := by
      have := mul_lt_mul_of_pos_left hur hr0
      have heq : r * (Real.pi / (2 * r)) = Real.pi / 2 := by field_simp [ne_of_gt hr0]
      linarith
    have hu_lt : u < Real.pi / 2 := by nlinarith
    exact ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hu_lt⟩,
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, mul_pos hr0 hu0], hru⟩⟩
  have hsin_pos : ∀ u ∈ Set.Ioo 0 (Real.pi / (2 * r)), 0 < Real.sin u := by
    intro u ⟨hu0, hur⟩
    have hru : r * u < Real.pi / 2 := by
      have := mul_lt_mul_of_pos_left hur hr0
      have heq : r * (Real.pi / (2 * r)) = Real.pi / 2 := by field_simp [ne_of_gt hr0]
      linarith
    exact Real.sin_pos_of_pos_of_lt_pi hu0 (by nlinarith [Real.pi_pos])
  have htan_deriv : ∀ u ∈ Set.Ioo 0 (Real.pi / (2 * r)),
      HasDerivAt (fun x => Real.tan (r * x) / Real.tan x)
        (k (2 * u) / (2 * Real.cos (r * u) ^ 2 * Real.cos u ^ 2) / Real.tan u ^ 2) u := by
    intro u hu
    have ⟨hcu, hcru⟩ := hcos_pos u hu
    have hsu := hsin_pos u hu
    have htan_ne : Real.tan u ≠ 0 := by
      rw [Real.tan_eq_sin_div_cos]; exact div_ne_zero (ne_of_gt hsu) (ne_of_gt hcu)
    have hderiv_tan : ∀ t : ℝ, Real.cos t ≠ 0 → HasDerivAt Real.tan (1 / Real.cos t ^ 2) t := by
      intro t hct
      have hdiv := (Real.hasDerivAt_sin t).div (Real.hasDerivAt_cos t) hct
      have hfn : Real.sin / Real.cos = Real.tan := by
        ext x; exact (Real.tan_eq_sin_div_cos x).symm
      rw [hfn] at hdiv
      have hval : (Real.cos t * Real.cos t - Real.sin t * -Real.sin t) / Real.cos t ^ 2 =
          1 / Real.cos t ^ 2 := by
        have := Real.sin_sq_add_cos_sq t
        congr 1; nlinarith
      exact hval ▸ hdiv
    have hd1 : HasDerivAt (fun x => Real.tan (r * x)) (r / Real.cos (r * u) ^ 2) u := by
      have hcomp := (hderiv_tan (r * u) (ne_of_gt hcru)).comp u
        (by simpa using (hasDerivAt_id u).const_mul r)
      have heq : 1 / Real.cos (r * u) ^ 2 * r = r / Real.cos (r * u) ^ 2 := by ring
      exact heq ▸ hcomp
    have hd2 : HasDerivAt Real.tan (1 / Real.cos u ^ 2) u := hderiv_tan u (ne_of_gt hcu)
    have hdiv : HasDerivAt (fun x => Real.tan (r * x) / Real.tan x)
        ((r / Real.cos (r * u) ^ 2 * Real.tan u - Real.tan (r * u) * (1 / Real.cos u ^ 2)) /
          Real.tan u ^ 2) u := hd1.div hd2 htan_ne
    have hnum_eq : r / Real.cos (r * u) ^ 2 * Real.tan u - Real.tan (r * u) * (1 / Real.cos u ^ 2) =
        k (2 * u) / (2 * Real.cos (r * u) ^ 2 * Real.cos u ^ 2) := by
      dsimp [k]
      rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.sin_two_mul,
        show r * (2 * u) = 2 * (r * u) by ring, Real.sin_two_mul]
      field_simp [ne_of_gt hcu, ne_of_gt hcru]
    exact (congrArg (· / Real.tan u ^ 2) hnum_eq) ▸ hdiv
  apply strictMonoOn_of_deriv_pos (convex_Ioo 0 (Real.pi / (2 * r)))
  · intro u hu
    exact (htan_deriv u hu).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ioo] at hu
    have ⟨hcu, hcru⟩ := hcos_pos u hu
    have hsu := hsin_pos u hu
    have htan_ne : Real.tan u ≠ 0 := by
      rw [Real.tan_eq_sin_div_cos]; exact div_ne_zero (ne_of_gt hsu) (ne_of_gt hcu)
    rw [(htan_deriv u hu).deriv]
    have h2u : 2 * u ∈ Set.Ioo 0 (Real.pi / r) := by
      refine ⟨by linarith [hu.1], ?_⟩
      have := hu.2
      have : Real.pi / (2 * r) = (Real.pi / r) / 2 := by ring
      linarith
    exact div_pos (div_pos (hk_pos (2 * u) h2u) (by positivity)) (sq_pos_of_ne_zero htan_ne)

/-- Strict concavity of `f(x) = arccos((Z - U cos x) / V)` on `[-xMax, xMax]`
when `U, V, Z > 0` and `|V - U| < Z < V + U`. -/
private lemma arccos_level_strictConcaveOn {U V Z : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hZ : 0 < Z)
    (hlow : |V - U| < Z) (hhigh : Z < V + U) :
    let xMax := Real.arccos ((Z - V) / U)
    StrictConcaveOn ℝ (Set.Icc (-xMax) xMax) (fun x => Real.arccos ((Z - U * Real.cos x) / V)) := by
  intro xMax
  have hZV_gt : -1 < (Z - V) / U := by
    rw [lt_div_iff₀ hU]; linarith [(abs_lt.mp hlow).2]
  have hZV_lt : (Z - V) / U < 1 := by
    rw [div_lt_one hU]; linarith
  have hxMax_pos : 0 < xMax := by
    dsimp [xMax]
    rw [← Real.arccos_one]
    exact Real.arccos_lt_arccos (by linarith) hZV_lt (by norm_num)
  have hxMax_lt_pi : xMax < Real.pi := by
    dsimp [xMax]
    rw [← Real.arccos_neg_one]
    exact Real.arccos_lt_arccos (by norm_num) hZV_gt (by linarith)
  have hcos_xMax : Real.cos xMax = (Z - V) / U :=
    Real.cos_arccos (le_of_lt hZV_gt) (le_of_lt hZV_lt)
  let g : ℝ → ℝ := fun x => (Z - U * Real.cos x) / V
  let f : ℝ → ℝ := fun x => Real.arccos (g x)
  have hg_bounds : ∀ x ∈ Set.Ioo (-xMax) xMax, -1 < g x ∧ g x < 1 := by
    intro x ⟨hx1, hx2⟩
    have habs : |x| < xMax := abs_lt.mpr ⟨hx1, hx2⟩
    have hcos_gt : Real.cos xMax < Real.cos x := by
      rw [← Real.cos_abs x]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg x) (le_of_lt hxMax_lt_pi) habs
    rw [hcos_xMax] at hcos_gt
    have hZU : -V < Z - U := by linarith [(abs_lt.mp hlow).1]
    constructor
    · dsimp [g]; rw [lt_div_iff₀ hV]; nlinarith [Real.cos_le_one x]
    · dsimp [g]; rw [div_lt_one hV]
      have := (div_lt_iff₀ hU).mp hcos_gt
      linarith
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (U * Real.sin x / V) x := by
    intro x
    have h1 := (((Real.hasDerivAt_cos x).const_mul U).const_sub Z).div_const V
    have heq : -(U * -Real.sin x) / V = U * Real.sin x / V := by ring
    exact heq ▸ h1
  have hderiv1 : ∀ x ∈ Set.Ioo (-xMax) xMax,
      HasDerivAt f (-(U * Real.sin x / V) / Real.sqrt (1 - g x ^ 2)) x := by
    intro x hx
    have ⟨hg1, hg2⟩ := hg_bounds x hx
    have hf_d := (Real.hasDerivAt_arccos (ne_of_gt hg1) (ne_of_lt hg2)).comp x (hg_deriv x)
    have heq : -(1 / Real.sqrt (1 - g x ^ 2)) * (U * Real.sin x / V) =
        -(U * Real.sin x / V) / Real.sqrt (1 - g x ^ 2) := by ring
    exact heq ▸ hf_d
  have hderiv2 : ∀ x ∈ Set.Ioo (-xMax) xMax,
      HasDerivAt (deriv f)
        (-(U ^ 2 * Z * Real.cos x ^ 2 + U * (V ^ 2 - Z ^ 2 - U ^ 2) * Real.cos x + U ^ 2 * Z) /
          (V ^ 3 * (Real.sqrt (1 - g x ^ 2)) ^ 3)) x := by
    intro x hx
    have hopen : Set.Ioo (-xMax) xMax ∈ nhds x := Ioo_mem_nhds hx.1 hx.2
    have hEq : deriv f =ᶠ[nhds x] fun t => -(U * Real.sin t / V) / Real.sqrt (1 - g t ^ 2) := by
      filter_upwards [hopen] with t ht
      exact (hderiv1 t ht).deriv
    apply HasDerivAt.congr_of_eventuallyEq _ hEq
    have ⟨hg1, hg2⟩ := hg_bounds x hx
    have h1mg : 0 < 1 - g x ^ 2 := by nlinarith
    have hsq_pos : 0 < Real.sqrt (1 - g x ^ 2) := Real.sqrt_pos.mpr h1mg
    have hsq_ne : Real.sqrt (1 - g x ^ 2) ≠ 0 := ne_of_gt hsq_pos
    have hsq_sq : Real.sqrt (1 - g x ^ 2) ^ 2 = 1 - g x ^ 2 := Real.sq_sqrt (le_of_lt h1mg)
    have hnum_d : HasDerivAt (fun t => -(U * Real.sin t / V)) (-(U * Real.cos x / V)) x :=
      (((Real.hasDerivAt_sin x).const_mul U).div_const V).neg
    have hrad_d : HasDerivAt (fun t => 1 - g t ^ 2) (-2 * g x * (U * Real.sin x / V)) x := by
      have h1 := ((hg_deriv x).pow 2).const_sub 1
      have heq : -(2 * g x ^ (2 - 1) * (U * Real.sin x / V)) =
          -2 * g x * (U * Real.sin x / V) := by ring
      exact heq ▸ h1
    have hden_d : HasDerivAt (fun t => Real.sqrt (1 - g t ^ 2))
        ((1 / (2 * Real.sqrt (1 - g x ^ 2))) * (-2 * g x * (U * Real.sin x / V))) x :=
      (Real.hasDerivAt_sqrt (ne_of_gt h1mg)).comp x hrad_d
    have hq := hnum_d.div hden_d hsq_ne
    have hval : (-(U * Real.cos x / V) * Real.sqrt (1 - g x ^ 2) -
          -(U * Real.sin x / V) *
            (1 / (2 * Real.sqrt (1 - g x ^ 2)) * (-2 * g x * (U * Real.sin x / V)))) /
          Real.sqrt (1 - g x ^ 2) ^ 2 =
        -(U ^ 2 * Z * Real.cos x ^ 2 + U * (V ^ 2 - Z ^ 2 - U ^ 2) * Real.cos x + U ^ 2 * Z) /
          (V ^ 3 * Real.sqrt (1 - g x ^ 2) ^ 3) := by
      have hsin2 : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := Real.sin_sq x
      have hVne : V ≠ 0 := ne_of_gt hV
      have hmul_ne : V ^ 3 * Real.sqrt (1 - g x ^ 2) ^ 3 ≠ 0 := by positivity
      have hstep : (-(U * Real.cos x / V) * Real.sqrt (1 - g x ^ 2) -
            -(U * Real.sin x / V) *
              (1 / (2 * Real.sqrt (1 - g x ^ 2)) * (-2 * g x * (U * Real.sin x / V)))) *
            (V ^ 3 * Real.sqrt (1 - g x ^ 2) ^ 3) =
          -(U ^ 2 * Z * Real.cos x ^ 2 + U * (V ^ 2 - Z ^ 2 - U ^ 2) * Real.cos x + U ^ 2 * Z) *
            Real.sqrt (1 - g x ^ 2) ^ 2 := by
        have hLHS : (-(U * Real.cos x / V) * Real.sqrt (1 - g x ^ 2) -
              -(U * Real.sin x / V) *
                (1 / (2 * Real.sqrt (1 - g x ^ 2)) * (-2 * g x * (U * Real.sin x / V)))) *
              (V ^ 3 * Real.sqrt (1 - g x ^ 2) ^ 3) =
            (-U * Real.cos x * V ^ 2 * Real.sqrt (1 - g x ^ 2) ^ 2 -
              U ^ 2 * Real.sin x ^ 2 * V * g x) * Real.sqrt (1 - g x ^ 2) ^ 2 := by
          field_simp [hsq_ne, hVne]
        rw [hLHS, hsq_sq, hsin2]
        dsimp [g]
        field_simp [hVne]
        ring
      exact (div_eq_div_iff (sq_pos_of_ne_zero hsq_ne).ne' hmul_ne).mpr hstep
    exact hval ▸ hq
  apply strictConcaveOn_of_deriv2_neg (convex_Icc (-xMax) xMax)
  · exact (Real.continuous_arccos.comp
      ((continuous_const.sub (continuous_const.mul Real.continuous_cos)).div_const V)).continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    change deriv (deriv f) x < 0
    rw [(hderiv2 x hx).deriv]
    have ⟨hg1, hg2⟩ := hg_bounds x hx
    have h1mg : 0 < 1 - g x ^ 2 := by nlinarith
    have hden : 0 < V ^ 3 * (Real.sqrt (1 - g x ^ 2)) ^ 3 :=
      mul_pos (pow_pos hV 3) (pow_pos (Real.sqrt_pos.mpr h1mg) 3)
    have hquad_pos : 0 < U ^ 2 * Z * Real.cos x ^ 2 +
        U * (V ^ 2 - Z ^ 2 - U ^ 2) * Real.cos x + U ^ 2 * Z := by
      have hdisc : (V ^ 2 - Z ^ 2 - U ^ 2) ^ 2 < 4 * U ^ 2 * Z ^ 2 := by
        have h1 : V < Z + U := by linarith [(abs_lt.mp hlow).2]
        have h2 : U - Z < V := by linarith [(abs_lt.mp hlow).1]
        have h3 : Z - U < V := by linarith
        have hfact : 4 * U ^ 2 * Z ^ 2 - (V ^ 2 - Z ^ 2 - U ^ 2) ^ 2 =
            ((Z + U) - V) * ((Z + U) + V) * (V - (Z - U)) * (V + (Z - U)) := by ring
        have hp : 0 < ((Z + U) - V) * ((Z + U) + V) * (V - (Z - U)) * (V + (Z - U)) :=
          mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
        linarith
      have hsq_id : 4 * Z * (U ^ 2 * Z * Real.cos x ^ 2 +
          U * (V ^ 2 - Z ^ 2 - U ^ 2) * Real.cos x + U ^ 2 * Z) =
          (2 * U * Z * Real.cos x + (V ^ 2 - Z ^ 2 - U ^ 2)) ^ 2 +
          (4 * U ^ 2 * Z ^ 2 - (V ^ 2 - Z ^ 2 - U ^ 2) ^ 2) := by ring
      nlinarith [sq_nonneg (2 * U * Z * Real.cos x + (V ^ 2 - Z ^ 2 - U ^ 2))]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hquad_pos) hden

/-- Strict convexity of the superlevel set `{p ∈ [-π, π]² | U cos p.1 + V cos p.2 ≥ Z}`. -/
private lemma cosine_level_strict_convex {U V Z : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hZ : 0 < Z)
    (hlow : |V - U| < Z) (hhigh : Z < V + U)
    {p₁ p₂ : ℝ × ℝ} (hp₁ : |p₁.1| ≤ Real.pi ∧ |p₁.2| ≤ Real.pi)
    (hp₂ : |p₂.1| ≤ Real.pi ∧ |p₂.2| ≤ Real.pi)
    (hne : p₁ ≠ p₂)
    (h1 : Z ≤ U * Real.cos p₁.1 + V * Real.cos p₁.2)
    (h2 : Z ≤ U * Real.cos p₂.1 + V * Real.cos p₂.2)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    Z < U * Real.cos (a * p₁.1 + b * p₂.1) + V * Real.cos (a * p₁.2 + b * p₂.2) := by
  let xMax := Real.arccos ((Z - V) / U)
  let f : ℝ → ℝ := fun x => Real.arccos ((Z - U * Real.cos x) / V)
  have hconc := arccos_level_strictConcaveOn hU hV hZ hlow hhigh
  have hZV_gt : -1 < (Z - V) / U := by rw [lt_div_iff₀ hU]; linarith [(abs_lt.mp hlow).2]
  have hZV_lt : (Z - V) / U < 1 := by rw [div_lt_one hU]; linarith
  have hxMax_lt_pi : xMax < Real.pi := by
    dsimp [xMax]; rw [← Real.arccos_neg_one]
    exact Real.arccos_lt_arccos (by norm_num) hZV_gt (by linarith)
  have hcos_xMax : Real.cos xMax = (Z - V) / U :=
    Real.cos_arccos (le_of_lt hZV_gt) (le_of_lt hZV_lt)
  have hmem_of_ge : ∀ p : ℝ × ℝ, |p.1| ≤ Real.pi → |p.2| ≤ Real.pi →
      Z ≤ U * Real.cos p.1 + V * Real.cos p.2 → |p.1| ≤ xMax ∧ |p.2| ≤ f p.1 := by
    intro p hpi1 hpi2 hp
    have hc1 : (Z - V) / U ≤ Real.cos |p.1| := by
      rw [Real.cos_abs, div_le_iff₀ hU]; nlinarith [Real.cos_le_one p.2]
    have hx : |p.1| ≤ xMax := by
      by_contra hgt
      have hgt' : xMax < |p.1| := lt_of_not_ge hgt
      have := Real.cos_lt_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) hpi1 hgt'
      linarith [hcos_xMax]
    have harg_gt : -1 < (Z - U * Real.cos p.1) / V := by
      rw [lt_div_iff₀ hV]; nlinarith [Real.cos_le_one p.1, (abs_lt.mp hlow).1]
    have harg_le : (Z - U * Real.cos p.1) / V ≤ 1 := by
      rw [div_le_one hV]
      have : Real.cos xMax ≤ Real.cos |p.1| :=
        Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (le_of_lt hxMax_lt_pi) hx
      rw [hcos_xMax, Real.cos_abs] at this
      have := (div_le_iff₀ hU).mp this
      linarith
    have hcos_f : Real.cos (f p.1) = (Z - U * Real.cos p.1) / V :=
      Real.cos_arccos (le_of_lt harg_gt) harg_le
    have hy : |p.2| ≤ f p.1 := by
      by_contra hgt
      have hgt' : f p.1 < |p.2| := lt_of_not_ge hgt
      have := Real.cos_lt_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) hpi2 hgt'
      rw [Real.cos_abs, hcos_f] at this
      have := (lt_div_iff₀ hV).mp this
      linarith
    exact ⟨hx, hy⟩
  have hgt_of_lt : ∀ x y : ℝ, |x| < xMax → |y| < f x → Z < U * Real.cos x + V * Real.cos y := by
    intro x y hx hy
    have hf_lt_pi : f x < Real.pi := by
      dsimp [f]; rw [← Real.arccos_neg_one]
      have harg_gt : -1 < (Z - U * Real.cos x) / V := by
        rw [lt_div_iff₀ hV]; nlinarith [Real.cos_le_one x, (abs_lt.mp hlow).1]
      have harg_lt : (Z - U * Real.cos x) / V < 1 := by
        rw [div_lt_one hV]
        have := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (le_of_lt hxMax_lt_pi) hx
        rw [hcos_xMax, Real.cos_abs] at this
        have := (div_lt_iff₀ hU).mp this
        linarith
      exact Real.arccos_lt_arccos (by norm_num) harg_gt (le_of_lt harg_lt)
    have hcos_f : Real.cos (f x) = (Z - U * Real.cos x) / V := by
      apply Real.cos_arccos
      · rw [le_div_iff₀ hV]; nlinarith [Real.cos_le_one x, (abs_lt.mp hlow).1]
      · rw [div_le_one hV]
        have := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (le_of_lt hxMax_lt_pi) (le_of_lt hx)
        rw [hcos_xMax, Real.cos_abs] at this
        have := (div_le_iff₀ hU).mp this
        linarith
    have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg y) (le_of_lt hf_lt_pi) hy
    rw [Real.cos_abs, hcos_f] at hlt
    have := (div_lt_iff₀ hV).mp hlt
    linarith
  have ⟨hx1, hy1⟩ := hmem_of_ge p₁ hp₁.1 hp₁.2 h1
  have ⟨hx2, hy2⟩ := hmem_of_ge p₂ hp₂.1 hp₂.2 h2
  set mx := a * p₁.1 + b * p₂.1
  set my := a * p₁.2 + b * p₂.2
  by_cases hxeq : p₁.1 = p₂.1
  · have hmx : mx = p₁.1 := by dsimp [mx]; rw [hxeq]; linear_combination p₂.1 * hab
    have hyne : p₁.2 ≠ p₂.2 := fun h => hne (Prod.ext hxeq h)
    have hmy_lt : |my| < f mx := by
      rw [hmx]
      rw [hxeq] at hy1
      rw [abs_le] at hy1 hy2
      rw [abs_lt]
      rw [← hxeq] at hy1 hy2
      constructor
      · by_cases heq1 : p₁.2 = -f p₁.1
        · have hgt2 : -f p₁.1 < p₂.2 := lt_of_le_of_ne hy2.1 (by intro h; exact hyne (by linarith))
          dsimp [my]; nlinarith
        · have hgt1 : -f p₁.1 < p₁.2 := lt_of_le_of_ne hy1.1 (Ne.symm heq1)
          dsimp [my]; nlinarith
      · by_cases heq1 : p₁.2 = f p₁.1
        · have hlt2 : p₂.2 < f p₁.1 := lt_of_le_of_ne hy2.2 (by intro h; exact hyne (by linarith))
          dsimp [my]; nlinarith
        · have hlt1 : p₁.2 < f p₁.1 := lt_of_le_of_ne hy1.2 heq1
          dsimp [my]; nlinarith
    have hf_pos : 0 < f mx := lt_of_le_of_lt (abs_nonneg my) hmy_lt
    have hmx_lt : |mx| < xMax := by
      rw [hmx]
      apply lt_of_le_of_ne hx1
      intro heq
      have harg1 : (Z - U * Real.cos p₁.1) / V = 1 := by
        rw [← Real.cos_abs p₁.1, heq, hcos_xMax]
        have hU0 : U ≠ 0 := ne_of_gt hU
        have hV0 : V ≠ 0 := ne_of_gt hV
        field_simp [hU0, hV0]; ring
      have hf0 : f mx = 0 := by rw [hmx]; dsimp [f]; rw [harg1, Real.arccos_one]
      linarith
    exact hgt_of_lt mx my hmx_lt hmy_lt
  · have hmx_lt : |mx| < xMax := by
      rw [abs_le] at hx1 hx2
      rw [abs_lt]
      constructor
      · by_cases h : p₁.1 = -xMax
        · have : -xMax < p₂.1 := lt_of_le_of_ne hx2.1 (by intro h'; exact hxeq (by linarith))
          dsimp [mx]; nlinarith
        · have : -xMax < p₁.1 := lt_of_le_of_ne hx1.1 (Ne.symm h)
          dsimp [mx]; nlinarith
      · by_cases h : p₁.1 = xMax
        · have : p₂.1 < xMax := lt_of_le_of_ne hx2.2 (by intro h'; exact hxeq (by linarith))
          dsimp [mx]; nlinarith
        · have : p₁.1 < xMax := lt_of_le_of_ne hx1.2 h
          dsimp [mx]; nlinarith
    have hf_lt : a * f p₁.1 + b * f p₂.1 < f mx :=
      hconc.2 (abs_le.mp hx1) (abs_le.mp hx2) hxeq ha hb hab
    have hmy_lt : |my| < f mx := by
      have htri : |my| ≤ a * |p₁.2| + b * |p₂.2| := by
        dsimp [my]
        calc |a * p₁.2 + b * p₂.2| ≤ |a * p₁.2| + |b * p₂.2| := abs_add_le _ _
          _ = a * |p₁.2| + b * |p₂.2| := by rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
      nlinarith
    exact hgt_of_lt mx my hmx_lt hmy_lt

private lemma cosine_level_convex {U V Z : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hZ : 0 < Z)
    (hlow : |V - U| < Z) (hhigh : Z < V + U)
    {p₁ p₂ : ℝ × ℝ} (hp₁ : |p₁.1| ≤ Real.pi ∧ |p₁.2| ≤ Real.pi)
    (hp₂ : |p₂.1| ≤ Real.pi ∧ |p₂.2| ≤ Real.pi)
    (h1 : Z ≤ U * Real.cos p₁.1 + V * Real.cos p₁.2)
    (h2 : Z ≤ U * Real.cos p₂.1 + V * Real.cos p₂.2)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Z ≤ U * Real.cos (a * p₁.1 + b * p₂.1) + V * Real.cos (a * p₁.2 + b * p₂.2) := by
  by_cases ha0 : a = 0
  · subst ha0; have hb1 : b = 1 := by linarith
    subst hb1; simpa using h2
  · by_cases hb0 : b = 0
    · subst hb0; have ha1 : a = 1 := by linarith
      subst ha1; simpa using h1
    · by_cases hpeq : p₁ = p₂
      · subst hpeq
        have h1' : a * p₁.1 + b * p₁.1 = p₁.1 := by linear_combination p₁.1 * hab
        have h2' : a * p₁.2 + b * p₁.2 = p₁.2 := by linear_combination p₁.2 * hab
        rw [h1', h2']; exact h1
      · exact le_of_lt (cosine_level_strict_convex hU hV hZ hlow hhigh hp₁ hp₂ hpeq h1 h2
          (lt_of_le_of_ne ha (Ne.symm ha0)) (lt_of_le_of_ne hb (Ne.symm hb0)) hab)

private lemma cosine_level_triple_contra {U V Z : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hZ : 0 < Z)
    (hlow : |V - U| < Z) (hhigh : Z < V + U)
    {p₁ p₂ p₃ q : ℝ × ℝ}
    (hp₁ : |p₁.1| ≤ Real.pi ∧ |p₁.2| ≤ Real.pi)
    (hp₂ : |p₂.1| ≤ Real.pi ∧ |p₂.2| ≤ Real.pi)
    (hp₃ : |p₃.1| ≤ Real.pi ∧ |p₃.2| ≤ Real.pi)
    (h1 : Z ≤ U * Real.cos p₁.1 + V * Real.cos p₁.2)
    (h2 : Z ≤ U * Real.cos p₂.1 + V * Real.cos p₂.2)
    (h3 : Z ≤ U * Real.cos p₃.1 + V * Real.cos p₃.2)
    (hq_eq : U * Real.cos q.1 + V * Real.cos q.2 = Z)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (hc1 : c < 1)
    (habc : a + b + c = 1)
    (hq1 : q.1 = a * p₁.1 + b * p₂.1 + c * p₃.1)
    (hq2 : q.2 = a * p₁.2 + b * p₂.2 + c * p₃.2)
    (hne : q ≠ p₃) : False := by
  have h1mc : 0 < 1 - c := by linarith
  let m : ℝ × ℝ := ((a / (1 - c)) * p₁.1 + (b / (1 - c)) * p₂.1,
    (a / (1 - c)) * p₁.2 + (b / (1 - c)) * p₂.2)
  have hab' : a / (1 - c) + b / (1 - c) = 1 := by
    field_simp [ne_of_gt h1mc]; linarith
  have hm_pi : |m.1| ≤ Real.pi ∧ |m.2| ≤ Real.pi := by
    have ha' : 0 ≤ a / (1 - c) := div_nonneg ha (le_of_lt h1mc)
    have hb' : 0 ≤ b / (1 - c) := div_nonneg hb (le_of_lt h1mc)
    constructor
    · calc |m.1| ≤ |(a / (1 - c)) * p₁.1| + |(b / (1 - c)) * p₂.1| := abs_add_le _ _
        _ = (a / (1 - c)) * |p₁.1| + (b / (1 - c)) * |p₂.1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha', abs_of_nonneg hb']
        _ ≤ (a / (1 - c)) * Real.pi + (b / (1 - c)) * Real.pi := by nlinarith [hp₁.1, hp₂.1]
        _ = Real.pi := by linear_combination Real.pi * hab'
    · calc |m.2| ≤ |(a / (1 - c)) * p₁.2| + |(b / (1 - c)) * p₂.2| := abs_add_le _ _
        _ = (a / (1 - c)) * |p₁.2| + (b / (1 - c)) * |p₂.2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha', abs_of_nonneg hb']
        _ ≤ (a / (1 - c)) * Real.pi + (b / (1 - c)) * Real.pi := by nlinarith [hp₁.2, hp₂.2]
        _ = Real.pi := by linear_combination Real.pi * hab'
  have hm_ge : Z ≤ U * Real.cos m.1 + V * Real.cos m.2 :=
    cosine_level_convex hU hV hZ hlow hhigh hp₁ hp₂ h1 h2
      (div_nonneg ha (le_of_lt h1mc)) (div_nonneg hb (le_of_lt h1mc)) hab'
  have hq_eq1 : q.1 = (1 - c) * m.1 + c * p₃.1 := by
    rw [hq1]; dsimp [m]; field_simp [ne_of_gt h1mc]
  have hq_eq2 : q.2 = (1 - c) * m.2 + c * p₃.2 := by
    rw [hq2]; dsimp [m]; field_simp [ne_of_gt h1mc]
  have hm_ne : m ≠ p₃ := by
    intro h
    apply hne
    apply Prod.ext
    · rw [hq_eq1, h]; ring
    · rw [hq_eq2, h]; ring
  have hlt := cosine_level_strict_convex hU hV hZ hlow hhigh hm_pi hp₃ hm_ne hm_ge h3 h1mc hc (by ring)
  rw [← hq_eq1, ← hq_eq2] at hlt
  linarith

/-- Helper: clean linear combination with common denominator `D ≠ 0`. -/
private lemma eq_div_lin3 {q x y w A B D : ℝ} (hD : D ≠ 0)
    (h : D * q = A * x + B * y + w) :
    q = A / D * x + B / D * y + 1 / D * w := by
  have h1 : A / D * x + B / D * y + 1 / D * w = (A * x + B * y + w) / D := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, ← add_div, ← add_div]
  rw [h1, eq_div_iff hD, mul_comm]; exact h

/-- Proposition 3 of Gueritaud (`prop:convexmiss`) directly for the cosine superlevel set. -/
private lemma cosine_level_lattice_miss {U V Z : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hZ : 0 < Z)
    (hlow : |V - U| < Z) (hhigh : Z < V + U)
    {u v c : ℝ × ℝ} (hdet : u.1 * v.2 - u.2 * v.1 ≠ 0)
    (h0_pi : |-c.1| ≤ Real.pi ∧ |-c.2| ≤ Real.pi)
    (hu_pi : |u.1 - c.1| ≤ Real.pi ∧ |u.2 - c.2| ≤ Real.pi)
    (hv_pi : |v.1 - c.1| ≤ Real.pi ∧ |v.2 - c.2| ≤ Real.pi)
    (huv_pi : |u.1 + v.1 - c.1| ≤ Real.pi ∧ |u.2 + v.2 - c.2| ≤ Real.pi)
    (h0_eq : U * Real.cos (-c.1) + V * Real.cos (-c.2) = Z)
    (hu_eq : U * Real.cos (u.1 - c.1) + V * Real.cos (u.2 - c.2) = Z)
    (hv_eq : U * Real.cos (v.1 - c.1) + V * Real.cos (v.2 - c.2) = Z)
    (huv_eq : U * Real.cos (u.1 + v.1 - c.1) + V * Real.cos (u.2 + v.2 - c.2) = Z)
    {i j : ℤ}
    (hw_pi : |(i : ℝ) * u.1 + (j : ℝ) * v.1 - c.1| ≤ Real.pi ∧
             |(i : ℝ) * u.2 + (j : ℝ) * v.2 - c.2| ≤ Real.pi)
    (hw_ge : Z ≤ U * Real.cos ((i : ℝ) * u.1 + (j : ℝ) * v.1 - c.1) +
                 V * Real.cos ((i : ℝ) * u.2 + (j : ℝ) * v.2 - c.2)) :
    (i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1) := by
  set p0 : ℝ × ℝ := (-c.1, -c.2)
  set pu : ℝ × ℝ := (u.1 - c.1, u.2 - c.2)
  set pv : ℝ × ℝ := (v.1 - c.1, v.2 - c.2)
  set puv : ℝ × ℝ := (u.1 + v.1 - c.1, u.2 + v.2 - c.2)
  set pw : ℝ × ℝ := ((i : ℝ) * u.1 + (j : ℝ) * v.1 - c.1, (i : ℝ) * u.2 + (j : ℝ) * v.2 - c.2)
  have hp0_pi : |p0.1| ≤ Real.pi ∧ |p0.2| ≤ Real.pi := h0_pi
  have hpu_pi : |pu.1| ≤ Real.pi ∧ |pu.2| ≤ Real.pi := hu_pi
  have hpv_pi : |pv.1| ≤ Real.pi ∧ |pv.2| ≤ Real.pi := hv_pi
  have hpuv_pi : |puv.1| ≤ Real.pi ∧ |puv.2| ≤ Real.pi := huv_pi
  have hpw_pi : |pw.1| ≤ Real.pi ∧ |pw.2| ≤ Real.pi := hw_pi
  have hp0_eq : U * Real.cos p0.1 + V * Real.cos p0.2 = Z := h0_eq
  have hpu_eq : U * Real.cos pu.1 + V * Real.cos pu.2 = Z := hu_eq
  have hpv_eq : U * Real.cos pv.1 + V * Real.cos pv.2 = Z := hv_eq
  have hpuv_eq : U * Real.cos puv.1 + V * Real.cos puv.2 = Z := huv_eq
  have hpw_ge : Z ≤ U * Real.cos pw.1 + V * Real.cos pw.2 := hw_ge
  have hlin : ∀ (a b : ℝ), a * u.1 + b * v.1 = 0 → a * u.2 + b * v.2 = 0 → a = 0 ∧ b = 0 := by
    intro a b h1 h2
    have h1' : a * (u.1 * v.2 - u.2 * v.1) = 0 := by linear_combination v.2 * h1 - v.1 * h2
    have h2' : b * (u.1 * v.2 - u.2 * v.1) = 0 := by linear_combination -u.2 * h1 + u.1 * h2
    exact ⟨(mul_eq_zero.mp h1').resolve_right hdet, (mul_eq_zero.mp h2').resolve_right hdet⟩
  by_contra hnot
  rcases le_or_gt i 0 with hi0 | hi1 <;> rcases le_or_gt j 0 with hj0 | hj1
  · have hne_ij : ¬ (i = 0 ∧ j = 0) := fun ⟨h1, h2⟩ => hnot ⟨Or.inl h1, Or.inl h2⟩
    have hD_int : (2 : ℤ) ≤ 1 - i - j := by omega
    have hD_ge : (2 : ℝ) ≤ 1 - (i : ℝ) - (j : ℝ) := by exact_mod_cast hD_int
    set D : ℝ := 1 - (i : ℝ) - (j : ℝ)
    have hD0 : 0 < D := by linarith
    have hDn : D ≠ 0 := ne_of_gt hD0
    have hA : (0 : ℝ) ≤ -(j : ℝ) := by exact_mod_cast Int.neg_nonneg_of_nonpos hj0
    have hB : (0 : ℝ) ≤ -(i : ℝ) := by exact_mod_cast Int.neg_nonneg_of_nonpos hi0
    have hsum : (-(j : ℝ)) / D + (-(i : ℝ)) / D + 1 / D = 1 := by
      rw [← add_div, ← add_div, div_eq_one_iff_eq hDn]; dsimp [D]; ring
    have hc1 : p0.1 = (-(j : ℝ)) / D * pv.1 + (-(i : ℝ)) / D * pu.1 + 1 / D * pw.1 :=
      eq_div_lin3 hDn (by dsimp [p0, pv, pu, pw, D]; ring)
    have hc2 : p0.2 = (-(j : ℝ)) / D * pv.2 + (-(i : ℝ)) / D * pu.2 + 1 / D * pw.2 :=
      eq_div_lin3 hDn (by dsimp [p0, pv, pu, pw, D]; ring)
    have hne : p0 ≠ pw := by
      intro heq
      have h1 : (i : ℝ) * u.1 + (j : ℝ) * v.1 = 0 := by linarith [congrArg Prod.fst heq]
      have h2 : (i : ℝ) * u.2 + (j : ℝ) * v.2 = 0 := by linarith [congrArg Prod.snd heq]
      have ⟨hzi, hzj⟩ := hlin (i : ℝ) (j : ℝ) h1 h2
      exact hne_ij ⟨by exact_mod_cast hzi, by exact_mod_cast hzj⟩
    exact cosine_level_triple_contra hU hV hZ hlow hhigh hpv_pi hpu_pi hpw_pi
      (le_of_eq hpv_eq.symm) (le_of_eq hpu_eq.symm) hpw_ge hp0_eq
      (div_nonneg hA (le_of_lt hD0)) (div_nonneg hB (le_of_lt hD0))
      (div_pos one_pos hD0) ((div_lt_one hD0).mpr (by linarith)) hsum hc1 hc2 hne
  · have hne_ij : ¬ (i = 0 ∧ j = 1) := fun ⟨h1, h2⟩ => hnot ⟨Or.inl h1, Or.inr h2⟩
    have hD_int : (2 : ℤ) ≤ j - i := by omega
    have hD_ge : (2 : ℝ) ≤ (j : ℝ) - (i : ℝ) := by exact_mod_cast hD_int
    set D : ℝ := (j : ℝ) - (i : ℝ)
    have hD0 : 0 < D := by linarith
    have hDn : D ≠ 0 := ne_of_gt hD0
    have hA : (0 : ℝ) ≤ (j : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      linarith
    have hB : (0 : ℝ) ≤ -(i : ℝ) := by exact_mod_cast Int.neg_nonneg_of_nonpos hi0
    have hsum : ((j : ℝ) - 1) / D + (-(i : ℝ)) / D + 1 / D = 1 := by
      rw [← add_div, ← add_div, div_eq_one_iff_eq hDn]; dsimp [D]; ring
    have hc1 : pv.1 = ((j : ℝ) - 1) / D * p0.1 + (-(i : ℝ)) / D * puv.1 + 1 / D * pw.1 :=
      eq_div_lin3 hDn (by dsimp [pv, p0, puv, pw, D]; ring)
    have hc2 : pv.2 = ((j : ℝ) - 1) / D * p0.2 + (-(i : ℝ)) / D * puv.2 + 1 / D * pw.2 :=
      eq_div_lin3 hDn (by dsimp [pv, p0, puv, pw, D]; ring)
    have hne : pv ≠ pw := by
      intro heq
      have h1 : (i : ℝ) * u.1 + ((j : ℝ) - 1) * v.1 = 0 := by linarith [congrArg Prod.fst heq]
      have h2 : (i : ℝ) * u.2 + ((j : ℝ) - 1) * v.2 = 0 := by linarith [congrArg Prod.snd heq]
      have ⟨hzi, hzj⟩ := hlin (i : ℝ) ((j : ℝ) - 1) h1 h2
      have hj1' : (j : ℝ) = 1 := by linarith
      exact hne_ij ⟨by exact_mod_cast hzi, by exact_mod_cast hj1'⟩
    exact cosine_level_triple_contra hU hV hZ hlow hhigh hp0_pi hpuv_pi hpw_pi
      (le_of_eq hp0_eq.symm) (le_of_eq hpuv_eq.symm) hpw_ge hpv_eq
      (div_nonneg hA (le_of_lt hD0)) (div_nonneg hB (le_of_lt hD0))
      (div_pos one_pos hD0) ((div_lt_one hD0).mpr (by linarith)) hsum hc1 hc2 hne
  · have hne_ij : ¬ (i = 1 ∧ j = 0) := fun ⟨h1, h2⟩ => hnot ⟨Or.inr h1, Or.inl h2⟩
    have hD_int : (2 : ℤ) ≤ i - j := by omega
    have hD_ge : (2 : ℝ) ≤ (i : ℝ) - (j : ℝ) := by exact_mod_cast hD_int
    set D : ℝ := (i : ℝ) - (j : ℝ)
    have hD0 : 0 < D := by linarith
    have hDn : D ≠ 0 := ne_of_gt hD0
    have hA : (0 : ℝ) ≤ -(j : ℝ) := by exact_mod_cast Int.neg_nonneg_of_nonpos hj0
    have hB : (0 : ℝ) ≤ (i : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
      linarith
    have hsum : (-(j : ℝ)) / D + ((i : ℝ) - 1) / D + 1 / D = 1 := by
      rw [← add_div, ← add_div, div_eq_one_iff_eq hDn]; dsimp [D]; ring
    have hc1 : pu.1 = (-(j : ℝ)) / D * puv.1 + ((i : ℝ) - 1) / D * p0.1 + 1 / D * pw.1 :=
      eq_div_lin3 hDn (by dsimp [pu, puv, p0, pw, D]; ring)
    have hc2 : pu.2 = (-(j : ℝ)) / D * puv.2 + ((i : ℝ) - 1) / D * p0.2 + 1 / D * pw.2 :=
      eq_div_lin3 hDn (by dsimp [pu, puv, p0, pw, D]; ring)
    have hne : pu ≠ pw := by
      intro heq
      have h1 : ((i : ℝ) - 1) * u.1 + (j : ℝ) * v.1 = 0 := by linarith [congrArg Prod.fst heq]
      have h2 : ((i : ℝ) - 1) * u.2 + (j : ℝ) * v.2 = 0 := by linarith [congrArg Prod.snd heq]
      have ⟨hzi, hzj⟩ := hlin ((i : ℝ) - 1) (j : ℝ) h1 h2
      have hi1' : (i : ℝ) = 1 := by linarith
      exact hne_ij ⟨by exact_mod_cast hi1', by exact_mod_cast hzj⟩
    exact cosine_level_triple_contra hU hV hZ hlow hhigh hpuv_pi hp0_pi hpw_pi
      (le_of_eq hpuv_eq.symm) (le_of_eq hp0_eq.symm) hpw_ge hpu_eq
      (div_nonneg hA (le_of_lt hD0)) (div_nonneg hB (le_of_lt hD0))
      (div_pos one_pos hD0) ((div_lt_one hD0).mpr (by linarith)) hsum hc1 hc2 hne
  · have hne_ij : ¬ (i = 1 ∧ j = 1) := fun ⟨h1, h2⟩ => hnot ⟨Or.inr h1, Or.inr h2⟩
    have hD_int : (2 : ℤ) ≤ i + j - 1 := by omega
    have hD_ge : (2 : ℝ) ≤ (i : ℝ) + (j : ℝ) - 1 := by exact_mod_cast hD_int
    set D : ℝ := (i : ℝ) + (j : ℝ) - 1
    have hD0 : 0 < D := by linarith
    have hDn : D ≠ 0 := ne_of_gt hD0
    have hA : (0 : ℝ) ≤ (j : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      linarith
    have hB : (0 : ℝ) ≤ (i : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
      linarith
    have hsum : ((j : ℝ) - 1) / D + ((i : ℝ) - 1) / D + 1 / D = 1 := by
      rw [← add_div, ← add_div, div_eq_one_iff_eq hDn]; dsimp [D]; ring
    have hc1 : puv.1 = ((j : ℝ) - 1) / D * pu.1 + ((i : ℝ) - 1) / D * pv.1 + 1 / D * pw.1 :=
      eq_div_lin3 hDn (by dsimp [puv, pu, pv, pw, D]; ring)
    have hc2 : puv.2 = ((j : ℝ) - 1) / D * pu.2 + ((i : ℝ) - 1) / D * pv.2 + 1 / D * pw.2 :=
      eq_div_lin3 hDn (by dsimp [puv, pu, pv, pw, D]; ring)
    have hne : puv ≠ pw := by
      intro heq
      have h1 : ((i : ℝ) - 1) * u.1 + ((j : ℝ) - 1) * v.1 = 0 := by linarith [congrArg Prod.fst heq]
      have h2 : ((i : ℝ) - 1) * u.2 + ((j : ℝ) - 1) * v.2 = 0 := by linarith [congrArg Prod.snd heq]
      have ⟨hzi, hzj⟩ := hlin ((i : ℝ) - 1) ((j : ℝ) - 1) h1 h2
      have hi1' : (i : ℝ) = 1 := by linarith
      have hj1' : (j : ℝ) = 1 := by linarith
      exact hne_ij ⟨by exact_mod_cast hi1', by exact_mod_cast hj1'⟩
    exact cosine_level_triple_contra hU hV hZ hlow hhigh hpu_pi hpv_pi hpw_pi
      (le_of_eq hpu_eq.symm) (le_of_eq hpv_eq.symm) hpw_ge hpuv_eq
      (div_nonneg hA (le_of_lt hD0)) (div_nonneg hB (le_of_lt hD0))
      (div_pos one_pos hD0) ((div_lt_one hD0).mpr (by linarith)) hsum hc1 hc2 hne

private lemma toPt_add_q (q ν : ℕ) (hq : 0 < q) (k s t : ℤ) :
    toPt q ν (k + t * (q : ℤ)) s = toPt q ν k s := by
  unfold toPt torusPt
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hu : 2 * Real.pi * ((k : ℝ) + (t : ℝ) * (q : ℝ)) / (q : ℝ) =
      2 * Real.pi * (k : ℝ) / (q : ℝ) + (t : ℝ) * (2 * Real.pi) := by
    field_simp [hq0]
  ext i
  fin_cases i <;> dsimp only
  · change Real.cos (2 * Real.pi * (((k + t * (q : ℤ) : ℤ) : ℝ)) / (q : ℝ)) = Real.cos (2 * Real.pi * (k : ℝ) / (q : ℝ))
    push_cast; rw [hu, Real.cos_add_int_mul_two_pi]
  · change Real.sin (2 * Real.pi * (((k + t * (q : ℤ) : ℤ) : ℝ)) / (q : ℝ)) = Real.sin (2 * Real.pi * (k : ℝ) / (q : ℝ))
    push_cast; rw [hu, Real.sin_add_int_mul_two_pi]
  · rfl
  · rfl

private lemma toPt_add_qν (q ν : ℕ) (hq : 0 < q) (hν : 0 < ν) (k s t : ℤ) :
    toPt q ν k (s + t * ((q : ℤ) * (ν : ℤ))) = toPt q ν k s := by
  unfold toPt torusPt
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hν0 : (ν : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hv : 2 * Real.pi * ((s : ℝ) + (t : ℝ) * ((q : ℝ) * (ν : ℝ))) / ((q : ℝ) * (ν : ℝ)) =
      2 * Real.pi * (s : ℝ) / ((q : ℝ) * (ν : ℝ)) + (t : ℝ) * (2 * Real.pi) := by
    field_simp [hq0, hν0]
  ext i
  fin_cases i <;> dsimp only
  · rfl
  · rfl
  · change Real.cos (2 * Real.pi * (((s + t * ((q : ℤ) * (ν : ℤ)) : ℤ) : ℝ)) / ((q : ℝ) * (ν : ℝ))) =
      Real.cos (2 * Real.pi * (s : ℝ) / ((q : ℝ) * (ν : ℝ)))
    push_cast; rw [hv, Real.cos_add_int_mul_two_pi]
  · change Real.sin (2 * Real.pi * (((s + t * ((q : ℤ) * (ν : ℤ)) : ℤ) : ℝ)) / ((q : ℝ) * (ν : ℝ))) =
      Real.sin (2 * Real.pi * (s : ℝ) / ((q : ℝ) * (ν : ℝ)))
    push_cast; rw [hv, Real.sin_add_int_mul_two_pi]

/-- Orthogonal rotation on `Fin 4 → ℝ` rotating `(0,1)` by `α` and `(2,3)` by `β`. -/
private noncomputable def rotVec (α β : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![Real.cos α * x 0 - Real.sin α * x 1,
    Real.sin α * x 0 + Real.cos α * x 1,
    Real.cos β * x 2 - Real.sin β * x 3,
    Real.sin β * x 2 + Real.cos β * x 3]

private lemma rotVec_add (α β : ℝ) (x y : Fin 4 → ℝ) :
    rotVec α β (x + y) = rotVec α β x + rotVec α β y := by
  ext i; fin_cases i <;> simp [rotVec] <;> ring

private lemma rotVec_smul (α β c : ℝ) (x : Fin 4 → ℝ) :
    rotVec α β (c • x) = c • rotVec α β x := by
  ext i; fin_cases i <;> simp [rotVec] <;> ring

private noncomputable def rotLin (α β : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun := rotVec α β
  map_add' := rotVec_add α β
  map_smul' := rotVec_smul α β

private lemma rotVec_neg_comp (α β : ℝ) (x : Fin 4 → ℝ) :
    rotVec (-α) (-β) (rotVec α β x) = x := by
  ext i
  fin_cases i <;> simp [rotVec, Real.cos_neg, Real.sin_neg]
  · linear_combination x 0 * Real.cos_sq_add_sin_sq α
  · linear_combination x 1 * Real.cos_sq_add_sin_sq α
  · linear_combination x 2 * Real.cos_sq_add_sin_sq β
  · linear_combination x 3 * Real.cos_sq_add_sin_sq β

private noncomputable def rotEquiv (α β : ℝ) : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) :=
  LinearEquiv.ofLinearMap (rotLin α β) (rotLin (-α) (-β))
    (LinearMap.ext fun x => by simpa [rotLin] using rotVec_neg_comp (-α) (-β) x)
    (LinearMap.ext fun x => by simpa [rotLin] using rotVec_neg_comp α β x)

private lemma rotVec_dot (α β : ℝ) (x y : Fin 4 → ℝ) :
    rotVec α β x ⬝ᵥ rotVec α β y = x ⬝ᵥ y := by
  simp only [dotProduct, rotVec, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  have h1 := Real.sin_sq_add_cos_sq α
  have h2 := Real.sin_sq_add_cos_sq β
  linear_combination (x 0 * y 0 + x 1 * y 1) * h1 + (x 2 * y 2 + x 3 * y 3) * h2

private lemma rotVec_torusPt (α β u v : ℝ) :
    rotVec α β (torusPt u v) = torusPt (u + α) (v + β) := by
  ext i
  fin_cases i <;> simp [rotVec, torusPt, Real.cos_add, Real.sin_add] <;> ring

private lemma rotVec_toPt (q ν : ℕ) (k₀ s₀ k s : ℤ) :
    rotVec (2 * Real.pi * (k₀ : ℝ) / (q : ℝ)) (2 * Real.pi * (s₀ : ℝ) / ((q : ℝ) * (ν : ℝ)))
      (toPt q ν k s) = toPt q ν (k + k₀) (s + s₀) := by
  unfold toPt
  rw [rotVec_torusPt]
  congr 1 <;> push_cast <;> ring

/-! ### Section 5A: Oriented Farey Pairs and Farey Chain -/

/-- Oriented Farey pair `A = α/a < p/q < β/b = B` with `β a - α b = 1` and `¬(a' = 1 ∧ b' = 1)`. -/
private structure FareyPair (q p : ℕ) where
  α : ℕ
  a : ℕ
  β : ℕ
  b : ℕ
  ha : 0 < a
  hb : 0 < b
  hdet : α * b + 1 = β * a
  hAlt : α * q < a * p
  hBgt : b * p < β * q
  hnot : ¬ (a * p - α * q = 1 ∧ β * q - b * p = 1)

namespace FareyPair

variable {q p : ℕ}

private def a' (fp : FareyPair q p) : ℕ := fp.a * p - fp.α * q
private def b' (fp : FareyPair q p) : ℕ := fp.β * q - fp.b * p

private lemma a'_pos (fp : FareyPair q p) : 0 < fp.a' := Nat.sub_pos_of_lt fp.hAlt
private lemma b'_pos (fp : FareyPair q p) : 0 < fp.b' := Nat.sub_pos_of_lt fp.hBgt

private lemma abab (fp : FareyPair q p) : fp.a' * fp.b + fp.b' * fp.a = q := by
  have h1 : (fp.a' : ℤ) = (fp.a : ℤ) * (p : ℤ) - (fp.α : ℤ) * (q : ℤ) := by
    have := fp.hAlt; unfold a'; omega
  have h2 : (fp.b' : ℤ) = (fp.β : ℤ) * (q : ℤ) - (fp.b : ℤ) * (p : ℤ) := by
    have := fp.hBgt; unfold b'; omega
  have hdetZ : (fp.α : ℤ) * (fp.b : ℤ) + 1 = (fp.β : ℤ) * (fp.a : ℤ) := by exact_mod_cast fp.hdet
  have hZ : (fp.a' : ℤ) * (fp.b : ℤ) + (fp.b' : ℤ) * (fp.a : ℤ) = (q : ℤ) := by
    rw [h1, h2]
    linear_combination (q : ℤ) * hdetZ.symm
  exact_mod_cast hZ

private lemma a_plus_b_lt_q (fp : FareyPair q p) : fp.a + fp.b < q := by
  have h := fp.abab
  have ha' := fp.a'_pos
  have hb' := fp.b'_pos
  have ha := fp.ha
  have hb := fp.hb
  have hnot : ¬ (fp.a' = 1 ∧ fp.b' = 1) := fp.hnot
  have hor : 2 ≤ fp.a' ∨ 2 ≤ fp.b' := by omega
  rcases hor with h2 | h2 <;> nlinarith

private lemma a_lt_q (fp : FareyPair q p) : fp.a < q := by
  have := fp.a_plus_b_lt_q; have := fp.hb; omega

private lemma b_lt_q (fp : FareyPair q p) : fp.b < q := by
  have := fp.a_plus_b_lt_q; have := fp.ha; omega

private lemma a'_plus_b'_le_q (fp : FareyPair q p) : fp.a' + fp.b' ≤ q := by
  have h := fp.abab; have := fp.ha; have := fp.hb; nlinarith

private lemma a'_ne_b' (hcop : Nat.Coprime p q) (fp : FareyPair q p) : fp.a' ≠ fp.b' := by
  intro heq
  have h1 : (fp.a' : ℤ) = (fp.a : ℤ) * (p : ℤ) - (fp.α : ℤ) * (q : ℤ) := by
    have := fp.hAlt; unfold a'; omega
  have h2 : (fp.b' : ℤ) = (fp.β : ℤ) * (q : ℤ) - (fp.b : ℤ) * (p : ℤ) := by
    have := fp.hBgt; unfold b'; omega
  have hdetZ : (fp.α : ℤ) * (fp.b : ℤ) + 1 = (fp.β : ℤ) * (fp.a : ℤ) := by exact_mod_cast fp.hdet
  have hq : fp.a' * (fp.b + fp.a) = q := by
    have := fp.abab; rw [heq] at this ⊢; linarith
  have hpZ : (fp.β : ℤ) * (fp.a' : ℤ) + (fp.α : ℤ) * (fp.b' : ℤ) = (p : ℤ) := by
    rw [h1, h2]; linear_combination (p : ℤ) * hdetZ.symm
  have hp : fp.a' * (fp.β + fp.α) = p := by
    have hpN : fp.β * fp.a' + fp.α * fp.b' = p := by exact_mod_cast hpZ
    rw [heq] at hpN ⊢; linarith
  have hdvd_p : fp.a' ∣ p := ⟨fp.β + fp.α, hp.symm⟩
  have hdvd_q : fp.a' ∣ q := ⟨fp.b + fp.a, hq.symm⟩
  have hg : fp.a' ∣ Nat.gcd p q := Nat.dvd_gcd hdvd_p hdvd_q
  rw [hcop.gcd_eq_one] at hg
  have ha'1 : fp.a' = 1 := Nat.eq_one_of_dvd_one hg
  have hb'1 : fp.b' = 1 := heq ▸ ha'1
  exact fp.hnot ⟨ha'1, hb'1⟩

private lemma not_both_half_q (fp : FareyPair q p) : ¬ (q ≤ 2 * fp.a ∧ q ≤ 2 * fp.b) := by
  intro ⟨h1, h2⟩
  have h := fp.a_plus_b_lt_q
  omega

/-- Next Farey pair in the mediant descent (when not at the last pair). -/
private def stepRight (fp : FareyPair q p) (hgt : fp.b' < fp.a') (hnot' : ¬ (fp.a' - fp.b' = 1 ∧ fp.b' = 1)) :
    FareyPair q p where
  α := fp.α + fp.β
  a := fp.a + fp.b
  β := fp.β
  b := fp.b
  ha := by have := fp.ha; omega
  hb := fp.hb
  hdet := by have := fp.hdet; nlinarith
  hAlt := by
    have h1 : (fp.a' : ℤ) = (fp.a : ℤ) * (p : ℤ) - (fp.α : ℤ) * (q : ℤ) := by
      have := fp.hAlt; unfold a'; omega
    have h2 : (fp.b' : ℤ) = (fp.β : ℤ) * (q : ℤ) - (fp.b : ℤ) * (p : ℤ) := by
      have := fp.hBgt; unfold b'; omega
    have hgtZ : (fp.b' : ℤ) < (fp.a' : ℤ) := by exact_mod_cast hgt
    have hZ : ((fp.α + fp.β : ℕ) : ℤ) * (q : ℤ) < ((fp.a + fp.b : ℕ) : ℤ) * (p : ℤ) := by
      push_cast; linarith
    exact_mod_cast hZ
  hBgt := fp.hBgt
  hnot := by
    intro ⟨h1, h2⟩
    apply hnot'
    refine ⟨?_, h2⟩
    have ha'Z : (fp.a' : ℤ) = (fp.a : ℤ) * (p : ℤ) - (fp.α : ℤ) * (q : ℤ) := by
      have := fp.hAlt; unfold a'; omega
    have hb'Z : (fp.b' : ℤ) = (fp.β : ℤ) * (q : ℤ) - (fp.b : ℤ) * (p : ℤ) := by
      have := fp.hBgt; unfold b'; omega
    have hgtZ : (fp.b' : ℤ) < (fp.a' : ℤ) := by exact_mod_cast hgt
    have hle : (fp.α + fp.β) * q ≤ (fp.a + fp.b) * p := by
      have hZ : ((fp.α + fp.β : ℕ) : ℤ) * (q : ℤ) < ((fp.a + fp.b : ℕ) : ℤ) * (p : ℤ) := by
        push_cast; linarith
      have : (fp.α + fp.β) * q < (fp.a + fp.b) * p := by exact_mod_cast hZ
      omega
    have h1Z : ((fp.a + fp.b : ℕ) : ℤ) * (p : ℤ) - ((fp.α + fp.β : ℕ) : ℤ) * (q : ℤ) = 1 := by
      have : (((fp.a + fp.b) * p - (fp.α + fp.β) * q : ℕ) : ℤ) = 1 := by exact_mod_cast h1
      omega
    have hsubZ : ((fp.a' - fp.b' : ℕ) : ℤ) = 1 := by
      have : ((fp.a' - fp.b' : ℕ) : ℤ) = (fp.a' : ℤ) - (fp.b' : ℤ) := by omega
      push_cast at h1Z; linarith
    exact_mod_cast hsubZ

private def stepLeft (fp : FareyPair q p) (hgt : fp.a' < fp.b') (hnot' : ¬ (fp.a' = 1 ∧ fp.b' - fp.a' = 1)) :
    FareyPair q p where
  α := fp.α
  a := fp.a
  β := fp.α + fp.β
  b := fp.a + fp.b
  ha := fp.ha
  hb := by have := fp.hb; omega
  hdet := by have := fp.hdet; nlinarith
  hAlt := fp.hAlt
  hBgt := by
    have h1 : (fp.a' : ℤ) = (fp.a : ℤ) * (p : ℤ) - (fp.α : ℤ) * (q : ℤ) := by
      have := fp.hAlt; unfold a'; omega
    have h2 : (fp.b' : ℤ) = (fp.β : ℤ) * (q : ℤ) - (fp.b : ℤ) * (p : ℤ) := by
      have := fp.hBgt; unfold b'; omega
    have hgtZ : (fp.a' : ℤ) < (fp.b' : ℤ) := by exact_mod_cast hgt
    have hZ : ((fp.a + fp.b : ℕ) : ℤ) * (p : ℤ) < ((fp.α + fp.β : ℕ) : ℤ) * (q : ℤ) := by
      push_cast; linarith
    exact_mod_cast hZ
  hnot := by
    intro ⟨h1, h2⟩
    apply hnot'
    refine ⟨h1, ?_⟩
    have ha'Z : (fp.a' : ℤ) = (fp.a : ℤ) * (p : ℤ) - (fp.α : ℤ) * (q : ℤ) := by
      have := fp.hAlt; unfold a'; omega
    have hb'Z : (fp.b' : ℤ) = (fp.β : ℤ) * (q : ℤ) - (fp.b : ℤ) * (p : ℤ) := by
      have := fp.hBgt; unfold b'; omega
    have hgtZ : (fp.a' : ℤ) < (fp.b' : ℤ) := by exact_mod_cast hgt
    have hle : (fp.a + fp.b) * p ≤ (fp.α + fp.β) * q := by
      have hZ : ((fp.a + fp.b : ℕ) : ℤ) * (p : ℤ) < ((fp.α + fp.β : ℕ) : ℤ) * (q : ℤ) := by
        push_cast; linarith
      have : (fp.a + fp.b) * p < (fp.α + fp.β) * q := by exact_mod_cast hZ
      omega
    have h2Z : ((fp.α + fp.β : ℕ) : ℤ) * (q : ℤ) - ((fp.a + fp.b : ℕ) : ℤ) * (p : ℤ) = 1 := by
      have : (((fp.α + fp.β) * q - (fp.a + fp.b) * p : ℕ) : ℤ) = 1 := by exact_mod_cast h2
      omega
    have hsubZ : ((fp.b' - fp.a' : ℕ) : ℤ) = 1 := by
      have : ((fp.b' - fp.a' : ℕ) : ℤ) = (fp.b' : ℤ) - (fp.a' : ℤ) := by omega
      push_cast at h2Z; linarith
    exact_mod_cast hsubZ

private lemma stepRight_lt (fp : FareyPair q p) (hgt : fp.b' < fp.a') (hnot' : ¬ (fp.a' - fp.b' = 1 ∧ fp.b' = 1)) :
    (fp.stepRight hgt hnot').a' + (fp.stepRight hgt hnot').b' < fp.a' + fp.b' := by
  have ha'Z : (fp.a' : ℤ) = (fp.a : ℤ) * (p : ℤ) - (fp.α : ℤ) * (q : ℤ) := by
    have := fp.hAlt; unfold a'; omega
  have hb'Z : (fp.b' : ℤ) = (fp.β : ℤ) * (q : ℤ) - (fp.b : ℤ) * (p : ℤ) := by
    have := fp.hBgt; unfold b'; omega
  have ha'2Z : ((fp.stepRight hgt hnot').a' : ℤ) =
      ((fp.a + fp.b : ℕ) : ℤ) * (p : ℤ) - ((fp.α + fp.β : ℕ) : ℤ) * (q : ℤ) := by
    have hle : (fp.α + fp.β) * q ≤ (fp.a + fp.b) * p := le_of_lt (fp.stepRight hgt hnot').hAlt
    change (((fp.a + fp.b) * p - (fp.α + fp.β) * q : ℕ) : ℤ) = _
    rw [Nat.cast_sub hle]; push_cast; ring
  have hb'2 : (fp.stepRight hgt hnot').b' = fp.b' := rfl
  have hb'_pos : 0 < (fp.b' : ℤ) := by exact_mod_cast fp.b'_pos
  have hZ : ((fp.stepRight hgt hnot').a' : ℤ) + ((fp.stepRight hgt hnot').b' : ℤ) <
      (fp.a' : ℤ) + (fp.b' : ℤ) := by
    rw [hb'2]; push_cast at ha'2Z; linarith
  exact_mod_cast hZ

private lemma stepLeft_lt (fp : FareyPair q p) (hgt : fp.a' < fp.b') (hnot' : ¬ (fp.a' = 1 ∧ fp.b' - fp.a' = 1)) :
    (fp.stepLeft hgt hnot').a' + (fp.stepLeft hgt hnot').b' < fp.a' + fp.b' := by
  have ha'Z : (fp.a' : ℤ) = (fp.a : ℤ) * (p : ℤ) - (fp.α : ℤ) * (q : ℤ) := by
    have := fp.hAlt; unfold a'; omega
  have hb'Z : (fp.b' : ℤ) = (fp.β : ℤ) * (q : ℤ) - (fp.b : ℤ) * (p : ℤ) := by
    have := fp.hBgt; unfold b'; omega
  have hb'2Z : ((fp.stepLeft hgt hnot').b' : ℤ) =
      ((fp.α + fp.β : ℕ) : ℤ) * (q : ℤ) - ((fp.a + fp.b : ℕ) : ℤ) * (p : ℤ) := by
    have hle : (fp.a + fp.b) * p ≤ (fp.α + fp.β) * q := le_of_lt (fp.stepLeft hgt hnot').hBgt
    change (((fp.α + fp.β) * q - (fp.a + fp.b) * p : ℕ) : ℤ) = _
    rw [Nat.cast_sub hle]; push_cast; ring
  have ha'2 : (fp.stepLeft hgt hnot').a' = fp.a' := rfl
  have ha'_pos : 0 < (fp.a' : ℤ) := by exact_mod_cast fp.a'_pos
  have hZ : ((fp.stepLeft hgt hnot').a' : ℤ) + ((fp.stepLeft hgt hnot').b' : ℤ) <
      (fp.a' : ℤ) + (fp.b' : ℤ) := by
    rw [ha'2]; push_cast at hb'2Z; linarith
  exact_mod_cast hZ

/-- Build the Farey chain starting from `fp`, terminating by well-founded recursion on `fp.a' + fp.b'`. -/
private def buildChain (hcop : Nat.Coprime p q) (fp : FareyPair q p) : List (FareyPair q p) :=
  if hgt : fp.b' < fp.a' then
    if hlast : fp.a' - fp.b' = 1 ∧ fp.b' = 1 then [fp]
    else fp :: buildChain hcop (fp.stepRight hgt hlast)
  else
    have hlt : fp.a' < fp.b' := lt_of_le_of_ne (not_lt.mp hgt) (fp.a'_ne_b' hcop)
    if hlast : fp.a' = 1 ∧ fp.b' - fp.a' = 1 then [fp]
    else fp :: buildChain hcop (fp.stepLeft hlt hlast)
termination_by fp.a' + fp.b'
decreasing_by
  · exact fp.stepRight_lt hgt hlast
  · exact fp.stepLeft_lt hlt hlast

/-- Initial Type (2) Farey pair `0/1 < p/q < 1/1`. -/
private def initPair (hq : 3 ≤ q) (hp0 : 0 < p) (hpq : p < q) : FareyPair q p where
  α := 0
  a := 1
  β := 1
  b := 1
  ha := by omega
  hb := by omega
  hdet := by omega
  hAlt := by simp [hp0]
  hBgt := by simp [hpq]
  hnot := by simp; omega

private lemma buildChain_ne_nil (hcop : Nat.Coprime p q) (fp : FareyPair q p) :
    buildChain hcop fp ≠ [] := by
  unfold buildChain
  split_ifs <;> simp

private lemma buildChain_head (hcop : Nat.Coprime p q) (fp : FareyPair q p) :
    (buildChain hcop fp).head (buildChain_ne_nil hcop fp) = fp := by
  unfold buildChain
  split_ifs <;> rfl

/-- Adjacent pairs in `buildChain` are related by `stepRight` or `stepLeft`, and the last pair
has `(a' = 2 ∧ b' = 1) ∨ (a' = 1 ∧ b' = 2)`. -/
private def IsStep (fp₁ fp₂ : FareyPair q p) : Prop :=
  (fp₂.α = fp₁.α + fp₁.β ∧ fp₂.a = fp₁.a + fp₁.b ∧ fp₂.β = fp₁.β ∧ fp₂.b = fp₁.b) ∨
  (fp₂.α = fp₁.α ∧ fp₂.a = fp₁.a ∧ fp₂.β = fp₁.α + fp₁.β ∧ fp₂.b = fp₁.a + fp₁.b)

private lemma buildChain_adj (hcop : Nat.Coprime p q) (fp : FareyPair q p) :
    ∀ i : ℕ, (hi : i + 1 < (buildChain hcop fp).length) →
      IsStep ((buildChain hcop fp)[i]'(by omega)) ((buildChain hcop fp)[i + 1]'hi) := by
  unfold buildChain
  split_ifs with hgt hlast hlast2
  · intro i hi; simp at hi
  · intro i hi
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ]
      have hhead := buildChain_head hcop (fp.stepRight hgt hlast)
      rw [← List.head_eq_getElem_zero (buildChain_ne_nil hcop _), hhead]
      exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
    | succ j =>
      simp only [List.getElem_cons_succ]
      exact buildChain_adj hcop (fp.stepRight hgt hlast) j (by simpa using hi)
  · intro i hi; simp at hi
  · intro i hi
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ]
      have hlt : fp.a' < fp.b' := lt_of_le_of_ne (not_lt.mp hgt) (fp.a'_ne_b' hcop)
      have hhead := buildChain_head hcop (fp.stepLeft hlt hlast2)
      rw [← List.head_eq_getElem_zero (buildChain_ne_nil hcop _), hhead]
      exact Or.inr ⟨rfl, rfl, rfl, rfl⟩
    | succ j =>
      simp only [List.getElem_cons_succ]
      have hlt : fp.a' < fp.b' := lt_of_le_of_ne (not_lt.mp hgt) (fp.a'_ne_b' hcop)
      exact buildChain_adj hcop (fp.stepLeft hlt hlast2) j (by simpa using hi)
termination_by fp.a' + fp.b'
decreasing_by
  · exact fp.stepRight_lt hgt hlast
  · exact fp.stepLeft_lt hlt hlast2

private lemma buildChain_last (hcop : Nat.Coprime p q) (fp : FareyPair q p) :
    let last := (buildChain hcop fp).getLast (buildChain_ne_nil hcop fp)
    (last.a' = 2 ∧ last.b' = 1) ∨ (last.a' = 1 ∧ last.b' = 2) := by
  unfold buildChain
  split_ifs with hgt hlast hlast2
  · simp; left; omega
  · simp only [List.getLast_cons (buildChain_ne_nil hcop _)]
    exact buildChain_last hcop (fp.stepRight hgt hlast)
  · simp; right; have hlt : fp.a' < fp.b' := lt_of_le_of_ne (not_lt.mp hgt) (fp.a'_ne_b' hcop); omega
  · simp only [List.getLast_cons (buildChain_ne_nil hcop _)]
    have hlt : fp.a' < fp.b' := lt_of_le_of_ne (not_lt.mp hgt) (fp.a'_ne_b' hcop)
    exact buildChain_last hcop (fp.stepLeft hlt hlast2)
termination_by fp.a' + fp.b'
decreasing_by
  · exact fp.stepRight_lt hgt hlast
  · exact fp.stepLeft_lt hlt hlast2

/-! ### Section 5B: Tetrahedron Facet Functional & Non-degeneracy -/

private noncomputable def U0 (ν : ℕ) (fp : FareyPair q p) : ℝ :=
  Real.sin ((fp.a' : ℝ) * Real.pi / ((ν : ℝ) * (q : ℝ))) *
    Real.sin ((fp.b' : ℝ) * Real.pi / ((ν : ℝ) * (q : ℝ)))

private noncomputable def V0 (fp : FareyPair q p) : ℝ :=
  Real.sin ((fp.a : ℝ) * Real.pi / (q : ℝ)) * Real.sin ((fp.b : ℝ) * Real.pi / (q : ℝ))

private noncomputable def cu (fp : FareyPair q p) : ℝ :=
  ((fp.a : ℝ) + (fp.b : ℝ)) * Real.pi / (q : ℝ)

private noncomputable def cv (ν : ℕ) (fp : FareyPair q p) : ℝ :=
  ((fp.a' : ℝ) - (fp.b' : ℝ)) * Real.pi / ((ν : ℝ) * (q : ℝ))

private noncomputable def Zval (ν : ℕ) (fp : FareyPair q p) : ℝ :=
  fp.U0 ν * Real.cos (fp.cu) + fp.V0 * Real.cos (fp.cv ν)

private noncomputable def rawFunc (ν : ℕ) (fp : FareyPair q p) : Fin 4 → ℝ :=
  ![fp.U0 ν * Real.cos fp.cu, fp.U0 ν * Real.sin fp.cu,
    fp.V0 * Real.cos (fp.cv ν), fp.V0 * Real.sin (fp.cv ν)]

private noncomputable def normFunc (ν : ℕ) (fp : FareyPair q p) : Fin 4 → ℝ :=
  (1 / fp.Zval ν) • fp.rawFunc ν

private lemma rawFunc_dot_torusPt (ν : ℕ) (fp : FareyPair q p) (u v : ℝ) :
    fp.rawFunc ν ⬝ᵥ torusPt u v =
      fp.U0 ν * Real.cos (u - fp.cu) + fp.V0 * Real.cos (v - fp.cv ν) := by
  rw [dot_torusPt]
  simp only [rawFunc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Real.cos_sub]
  ring

private lemma U0_pos {ν : ℕ} (hq : 3 ≤ q) (hν : 3 ≤ ν) (fp : FareyPair q p) : 0 < fp.U0 ν := by
  unfold U0
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hν0 : (0 : ℝ) < ν := Nat.cast_pos.mpr (by omega)
  have ha'0 : (0 : ℝ) < fp.a' := Nat.cast_pos.mpr fp.a'_pos
  have hb'0 : (0 : ℝ) < fp.b' := Nat.cast_pos.mpr fp.b'_pos
  have ha'q : (fp.a' : ℝ) ≤ q := by exact_mod_cast le_trans (Nat.le_add_right _ _) fp.a'_plus_b'_le_q
  have hb'q : (fp.b' : ℝ) ≤ q := by exact_mod_cast le_trans (Nat.le_add_left _ _) fp.a'_plus_b'_le_q
  have hν3 : (3 : ℝ) ≤ ν := by exact_mod_cast hν
  apply mul_pos
  · apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ (mul_pos hν0 hq0)]
    have hlt : (fp.a' : ℝ) < (ν : ℝ) * (q : ℝ) := by nlinarith
    exact mul_lt_mul_of_pos_right hlt Real.pi_pos |>.trans_eq (mul_comm _ _)
  · apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ (mul_pos hν0 hq0)]
    have hlt : (fp.b' : ℝ) < (ν : ℝ) * (q : ℝ) := by nlinarith
    exact mul_lt_mul_of_pos_right hlt Real.pi_pos |>.trans_eq (mul_comm _ _)

private lemma V0_pos (hq : 3 ≤ q) (fp : FareyPair q p) : 0 < fp.V0 := by
  unfold V0
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have ha0 : (0 : ℝ) < fp.a := Nat.cast_pos.mpr fp.ha
  have hb0 : (0 : ℝ) < fp.b := Nat.cast_pos.mpr fp.hb
  have haq : (fp.a : ℝ) < q := by exact_mod_cast fp.a_lt_q
  have hbq : (fp.b : ℝ) < q := by exact_mod_cast fp.b_lt_q
  apply mul_pos
  · apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ hq0]; nlinarith [Real.pi_pos]
  · apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ hq0]; nlinarith [Real.pi_pos]

private lemma two_mul_Zval (ν : ℕ) (fp : FareyPair q p) :
    2 * fp.Zval ν =
      Real.cos (((fp.a' : ℝ) - (fp.b' : ℝ)) * Real.pi / ((ν : ℝ) * (q : ℝ))) *
        Real.cos (((fp.a : ℝ) - (fp.b : ℝ)) * Real.pi / (q : ℝ)) -
      Real.cos (((fp.a : ℝ) + (fp.b : ℝ)) * Real.pi / (q : ℝ)) *
        Real.cos (((fp.a' : ℝ) + (fp.b' : ℝ)) * Real.pi / ((ν : ℝ) * (q : ℝ))) := by
  unfold Zval U0 V0 cu cv
  have h1 : 2 * (Real.sin ((fp.a' : ℝ) * Real.pi / ((ν : ℝ) * (q : ℝ))) *
      Real.sin ((fp.b' : ℝ) * Real.pi / ((ν : ℝ) * (q : ℝ)))) =
      Real.cos (((fp.a' : ℝ) - (fp.b' : ℝ)) * Real.pi / ((ν : ℝ) * (q : ℝ))) -
      Real.cos (((fp.a' : ℝ) + (fp.b' : ℝ)) * Real.pi / ((ν : ℝ) * (q : ℝ))) := by
    have hsub : ((fp.a' : ℝ) - (fp.b' : ℝ)) * Real.pi / ((ν : ℝ) * (q : ℝ)) =
        (fp.a' : ℝ) * Real.pi / ((ν : ℝ) * (q : ℝ)) - (fp.b' : ℝ) * Real.pi / ((ν : ℝ) * (q : ℝ)) := by ring
    have hadd : ((fp.a' : ℝ) + (fp.b' : ℝ)) * Real.pi / ((ν : ℝ) * (q : ℝ)) =
        (fp.a' : ℝ) * Real.pi / ((ν : ℝ) * (q : ℝ)) + (fp.b' : ℝ) * Real.pi / ((ν : ℝ) * (q : ℝ)) := by ring
    rw [hsub, hadd, Real.cos_sub, Real.cos_add]; ring
  have h2 : 2 * (Real.sin ((fp.a : ℝ) * Real.pi / (q : ℝ)) *
      Real.sin ((fp.b : ℝ) * Real.pi / (q : ℝ))) =
      Real.cos (((fp.a : ℝ) - (fp.b : ℝ)) * Real.pi / (q : ℝ)) -
      Real.cos (((fp.a : ℝ) + (fp.b : ℝ)) * Real.pi / (q : ℝ)) := by
    have hsub : ((fp.a : ℝ) - (fp.b : ℝ)) * Real.pi / (q : ℝ) =
        (fp.a : ℝ) * Real.pi / (q : ℝ) - (fp.b : ℝ) * Real.pi / (q : ℝ) := by ring
    have hadd : ((fp.a : ℝ) + (fp.b : ℝ)) * Real.pi / (q : ℝ) =
        (fp.a : ℝ) * Real.pi / (q : ℝ) + (fp.b : ℝ) * Real.pi / (q : ℝ) := by ring
    rw [hsub, hadd, Real.cos_sub, Real.cos_add]; ring
  linear_combination
    Real.cos (((fp.a : ℝ) + (fp.b : ℝ)) * Real.pi / (q : ℝ)) * h1 +
    Real.cos (((fp.a' : ℝ) - (fp.b' : ℝ)) * Real.pi / ((ν : ℝ) * (q : ℝ))) * h2

/-- Exact triangle inequalities `|V0 - U0| < Zval < V0 + U0` (hence `0 < Zval`). -/
private lemma Zval_bounds {ν : ℕ} (hq : 3 ≤ q) (hν : 3 ≤ ν) (hcop : Nat.Coprime p q)
    (fp : FareyPair q p) :
    |fp.V0 - fp.U0 ν| < fp.Zval ν ∧ fp.Zval ν < fp.V0 + fp.U0 ν := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hν0 : (0 : ℝ) < ν := Nat.cast_pos.mpr (by omega)
  have hν3 : (3 : ℝ) ≤ ν := by exact_mod_cast hν
  have hU := fp.U0_pos hq hν
  have hV := fp.V0_pos hq
  have hhigh : fp.Zval ν < fp.V0 + fp.U0 ν := by
    unfold Zval
    have hcu_pos : 0 < fp.cu := by unfold cu; have := fp.ha; positivity
    have hcu_lt : fp.cu < Real.pi := by
      unfold cu; rw [div_lt_iff₀ hq0]
      have : (fp.a : ℝ) + (fp.b : ℝ) < q := by exact_mod_cast fp.a_plus_b_lt_q
      nlinarith [Real.pi_pos]
    have hcos_lt : Real.cos fp.cu < 1 := by
      rw [← Real.cos_zero]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (le_of_lt hcu_lt) hcu_pos
    nlinarith [Real.cos_le_one (fp.cv ν)]
  -- Set x = a + b, y = |a - b|, x' = |a' - b'|, y' = a' + b'
  let x : ℝ := (fp.a : ℝ) + (fp.b : ℝ)
  let y : ℝ := |(fp.a : ℝ) - (fp.b : ℝ)|
  let x' : ℝ := |(fp.a' : ℝ) - (fp.b' : ℝ)|
  let y' : ℝ := (fp.a' : ℝ) + (fp.b' : ℝ)
  have hababR : (fp.a' : ℝ) * (fp.b : ℝ) + (fp.b' : ℝ) * (fp.a : ℝ) = (q : ℝ) := by
    exact_mod_cast fp.abab
  have hx_lt_q : x < q := by dsimp [x]; exact_mod_cast fp.a_plus_b_lt_q
  have hy_lt_x : y < x := by
    dsimp [x, y]; have : (0 : ℝ) < fp.a := Nat.cast_pos.mpr fp.ha
    have : (0 : ℝ) < fp.b := Nat.cast_pos.mpr fp.hb
    rw [abs_lt]; constructor <;> linarith
  have hx'_pos : 0 < x' := by
    dsimp [x']; rw [abs_pos, sub_ne_zero]
    exact Nat.cast_injective.ne (fp.a'_ne_b' hcop)
  have hx'_lt_y' : x' < y' := by
    dsimp [x', y']; have : (0 : ℝ) < fp.a' := Nat.cast_pos.mpr fp.a'_pos
    have : (0 : ℝ) < fp.b' := Nat.cast_pos.mpr fp.b'_pos
    rw [abs_lt]; constructor <;> linarith
  have hy'_le_q : y' ≤ q := by dsimp [y']; exact_mod_cast fp.a'_plus_b'_le_q
  have h2Z : 2 * fp.Zval ν =
      Real.cos (x' * Real.pi / ((ν : ℝ) * (q : ℝ))) * Real.cos (y * Real.pi / (q : ℝ)) -
      Real.cos (x * Real.pi / (q : ℝ)) * Real.cos (y' * Real.pi / ((ν : ℝ) * (q : ℝ))) := by
    rw [fp.two_mul_Zval]
    have hcx' : Real.cos (x' * Real.pi / ((ν : ℝ) * (q : ℝ))) =
        Real.cos (((fp.a' : ℝ) - (fp.b' : ℝ)) * Real.pi / ((ν : ℝ) * (q : ℝ))) := by
      dsimp [x']; rcases le_or_gt 0 ((fp.a' : ℝ) - (fp.b' : ℝ)) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, neg_mul, neg_div, Real.cos_neg]
    have hcy : Real.cos (y * Real.pi / (q : ℝ)) =
        Real.cos (((fp.a : ℝ) - (fp.b : ℝ)) * Real.pi / (q : ℝ)) := by
      dsimp [y]; rcases le_or_gt 0 ((fp.a : ℝ) - (fp.b : ℝ)) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, neg_mul, neg_div, Real.cos_neg]
    rw [hcx', hcy]
  have h2U : 2 * fp.U0 ν =
      Real.cos (x' * Real.pi / ((ν : ℝ) * (q : ℝ))) -
      Real.cos (y' * Real.pi / ((ν : ℝ) * (q : ℝ))) := by
    unfold U0
    have hcx' : Real.cos (x' * Real.pi / ((ν : ℝ) * (q : ℝ))) =
        Real.cos (((fp.a' : ℝ) - (fp.b' : ℝ)) * Real.pi / ((ν : ℝ) * (q : ℝ))) := by
      dsimp [x']; rcases le_or_gt 0 ((fp.a' : ℝ) - (fp.b' : ℝ)) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, neg_mul, neg_div, Real.cos_neg]
    rw [hcx']
    have hsub : ((fp.a' : ℝ) - (fp.b' : ℝ)) * Real.pi / ((ν : ℝ) * (q : ℝ)) =
        (fp.a' : ℝ) * Real.pi / ((ν : ℝ) * (q : ℝ)) - (fp.b' : ℝ) * Real.pi / ((ν : ℝ) * (q : ℝ)) := by ring
    have hadd : y' * Real.pi / ((ν : ℝ) * (q : ℝ)) =
        (fp.a' : ℝ) * Real.pi / ((ν : ℝ) * (q : ℝ)) + (fp.b' : ℝ) * Real.pi / ((ν : ℝ) * (q : ℝ)) := by
      dsimp [y']; ring
    rw [hsub, hadd, Real.cos_sub, Real.cos_add]; ring
  have h2V : 2 * fp.V0 =
      Real.cos (y * Real.pi / (q : ℝ)) - Real.cos (x * Real.pi / (q : ℝ)) := by
    unfold V0
    have hcy : Real.cos (y * Real.pi / (q : ℝ)) =
        Real.cos (((fp.a : ℝ) - (fp.b : ℝ)) * Real.pi / (q : ℝ)) := by
      dsimp [y]; rcases le_or_gt 0 ((fp.a : ℝ) - (fp.b : ℝ)) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, neg_mul, neg_div, Real.cos_neg]
    rw [hcy]
    have hsub : ((fp.a : ℝ) - (fp.b : ℝ)) * Real.pi / (q : ℝ) =
        (fp.a : ℝ) * Real.pi / (q : ℝ) - (fp.b : ℝ) * Real.pi / (q : ℝ) := by ring
    have hadd : x * Real.pi / (q : ℝ) =
        (fp.a : ℝ) * Real.pi / (q : ℝ) + (fp.b : ℝ) * Real.pi / (q : ℝ) := by
      dsimp [x]; ring
    rw [hsub, hadd, Real.cos_sub, Real.cos_add]; ring
  -- Key algebraic bound: y' * x - x' * y ≤ 2 * q
  have hkey_alg : y' * x - x' * y ≤ 2 * (q : ℝ) := by
    have hprod : x' * y = |((fp.a' : ℝ) - (fp.b' : ℝ)) * ((fp.a : ℝ) - (fp.b : ℝ))| :=
      (abs_mul _ _).symm
    have hid : 2 * (q : ℝ) - (y' * x - x' * y) =
        ((fp.a' : ℝ) - (fp.b' : ℝ)) * ((fp.b : ℝ) - (fp.a : ℝ)) +
          |((fp.a' : ℝ) - (fp.b' : ℝ)) * ((fp.a : ℝ) - (fp.b : ℝ))| := by
      rw [hprod]; dsimp [x, y']; linarith [hababR]
    have hnonneg : 0 ≤ ((fp.a' : ℝ) - (fp.b' : ℝ)) * ((fp.b : ℝ) - (fp.a : ℝ)) +
        |((fp.a' : ℝ) - (fp.b' : ℝ)) * ((fp.a : ℝ) - (fp.b : ℝ))| := by
      have hneg : ((fp.a' : ℝ) - (fp.b' : ℝ)) * ((fp.b : ℝ) - (fp.a : ℝ)) =
          -(((fp.a' : ℝ) - (fp.b' : ℝ)) * ((fp.a : ℝ) - (fp.b : ℝ))) := by ring
      rw [hneg]
      linarith [le_abs_self (((fp.a' : ℝ) - (fp.b' : ℝ)) * ((fp.a : ℝ) - (fp.b : ℝ)))]
    linarith
  -- Half-angle identities: 1 - cos t = 2 sin(t/2)^2, 1 + cos t = 2 cos(t/2)^2
  have hcos_sub_one (t : ℝ) : Real.cos t - 1 = -2 * Real.sin (t / 2) ^ 2 := by
    have := Real.cos_two_mul' (t / 2)
    have ht : 2 * (t / 2) = t := by ring
    rw [ht] at this
    nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
  have hcos_add_one (t : ℝ) : Real.cos t + 1 = 2 * Real.cos (t / 2) ^ 2 := by
    have := Real.cos_two_mul (t / 2)
    have ht : 2 * (t / 2) = t := by ring
    rw [ht] at this; linarith
  have hy'_lt_νq : y' < (ν : ℝ) * (q : ℝ) := by nlinarith only [hy'_le_q, hq0, hν3]
  have hx'_lt_νq : x' < (ν : ℝ) * (q : ℝ) := lt_trans hx'_lt_y' hy'_lt_νq
  -- Prove |V0 - U0| < Zval via the two inequalities V0 - U0 < Zval and U0 - V0 < Zval
  refine ⟨abs_lt.mpr ⟨?_, ?_⟩, hhigh⟩
  · -- U0 - V0 < Zval  <==>  2 * Zval + 2 * V0 - 2 * U0 > 0
    -- <==> (cos(x'pi/(νq)) + 1)(cos(y pi/q) - 1) > (cos(x pi/q) - 1)(cos(y'pi/(νq)) + 1)
    suffices h : (Real.cos (x' * Real.pi / ((ν : ℝ) * (q : ℝ))) + 1) *
        (Real.cos (y * Real.pi / (q : ℝ)) - 1) >
        (Real.cos (x * Real.pi / (q : ℝ)) - 1) *
        (Real.cos (y' * Real.pi / ((ν : ℝ) * (q : ℝ))) + 1) by
      linarith only [h, h2Z, h2U, h2V]
    rw [hcos_add_one, hcos_sub_one, hcos_sub_one, hcos_add_one]
    have hgoal : Real.cos (x' * Real.pi / ((ν : ℝ) * (q : ℝ)) / 2) *
        Real.sin (y * Real.pi / (q : ℝ) / 2) <
        Real.sin (x * Real.pi / (q : ℝ) / 2) *
        Real.cos (y' * Real.pi / ((ν : ℝ) * (q : ℝ)) / 2) := by
      have hsin_x_pos : 0 < Real.sin (x * Real.pi / (q : ℝ) / 2) := by
        apply Real.sin_pos_of_pos_of_lt_pi (by dsimp [x]; have := fp.ha; positivity)
        have : x * Real.pi / (q : ℝ) / 2 < Real.pi / 2 := by
          rw [div_lt_div_iff_of_pos_right two_pos, div_lt_iff₀ hq0]
          nlinarith only [hx_lt_q, Real.pi_pos]
        linarith only [this, Real.pi_pos]
      have hcos_y'_pos : 0 < Real.cos (y' * Real.pi / ((ν : ℝ) * (q : ℝ)) / 2) := by
        apply Real.cos_pos_of_mem_Ioo
        have hpos : 0 < y' * Real.pi / ((ν : ℝ) * (q : ℝ)) / 2 := by
          dsimp [y']; have := fp.a'_pos; positivity
        have hlt : y' * Real.pi / ((ν : ℝ) * (q : ℝ)) / 2 < Real.pi / 2 := by
          rw [div_lt_div_iff_of_pos_right two_pos, div_lt_iff₀ (mul_pos hν0 hq0)]
          nlinarith only [hy'_lt_νq, Real.pi_pos]
        exact ⟨by linarith only [hpos, Real.pi_pos], hlt⟩
      by_cases hy0 : y = 0
      · rw [hy0]; simp [mul_pos hsin_x_pos hcos_y'_pos]
      · have hy_pos : 0 < y := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hy0)
        -- Rewrite cos(u) = sin(pi/2 - u)
        have hc1 : Real.cos (x' * Real.pi / ((ν : ℝ) * (q : ℝ)) / 2) =
            Real.sin (((ν : ℝ) * (q : ℝ) - x') * Real.pi / (2 * ((ν : ℝ) * (q : ℝ)))) := by
          rw [← Real.sin_pi_div_two_sub]; congr 1
          field_simp [ne_of_gt hν0, ne_of_gt hq0]
        have hc2 : Real.cos (y' * Real.pi / ((ν : ℝ) * (q : ℝ)) / 2) =
            Real.sin (((ν : ℝ) * (q : ℝ) - y') * Real.pi / (2 * ((ν : ℝ) * (q : ℝ)))) := by
          rw [← Real.sin_pi_div_two_sub]; congr 1
          field_simp [ne_of_gt hν0, ne_of_gt hq0]
        rw [hc1, hc2]
        have hs1 : y * Real.pi / (q : ℝ) / 2 = y * Real.pi / (2 * (q : ℝ)) := by ring
        have hs2 : x * Real.pi / (q : ℝ) / 2 = x * Real.pi / (2 * (q : ℝ)) := by ring
        rw [hs1, hs2]
        have hs_lt : y * Real.pi / (2 * (q : ℝ)) <
            ((ν : ℝ) * (q : ℝ) - y') * Real.pi / (2 * ((ν : ℝ) * (q : ℝ))) := by
          have hlin : (ν : ℝ) * y + y' < (ν : ℝ) * (q : ℝ) := by
            have hyy' : y + y' ≤ (q : ℝ) := by
              have ha1 : (1 : ℝ) ≤ fp.a := by exact_mod_cast fp.ha
              have hb1 : (1 : ℝ) ≤ fp.b := by exact_mod_cast fp.hb
              have ha'1 : (1 : ℝ) ≤ fp.a' := by exact_mod_cast fp.a'_pos
              have hb'1 : (1 : ℝ) ≤ fp.b' := by exact_mod_cast fp.b'_pos
              dsimp [y, y']
              rcases le_or_gt (fp.b : ℝ) (fp.a : ℝ) with hba | hab
              · rw [abs_of_nonneg (by linarith only [hba])]; nlinarith only [hababR, ha1, hb1, ha'1, hb'1]
              · rw [abs_of_neg (by linarith only [hab])]; nlinarith only [hababR, ha1, hb1, ha'1, hb'1]
            have h1 : y < (q : ℝ) := lt_trans hy_lt_x hx_lt_q
            nlinarith only [hyy', h1, hy'_le_q, hν3, hy_pos]
          have hmul : y * ((ν : ℝ) * (q : ℝ)) < ((ν : ℝ) * (q : ℝ) - y') * (q : ℝ) := by
            have : (ν : ℝ) * y < (ν : ℝ) * (q : ℝ) - y' := by linarith only [hlin]
            nlinarith only [this, hq0]
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          have hL : y * Real.pi * (2 * ((ν : ℝ) * (q : ℝ))) = (y * ((ν : ℝ) * (q : ℝ))) * (2 * Real.pi) := by ring
          have hR : ((ν : ℝ) * (q : ℝ) - y') * Real.pi * (2 * (q : ℝ)) = (((ν : ℝ) * (q : ℝ) - y') * (q : ℝ)) * (2 * Real.pi) := by ring
          rw [hL, hR]
          exact mul_lt_mul_of_pos_right hmul (by positivity)
        have hrat : (y * Real.pi / (2 * (q : ℝ))) / (x * Real.pi / (2 * (q : ℝ))) ≤
            (((ν : ℝ) * (q : ℝ) - y') * Real.pi / (2 * ((ν : ℝ) * (q : ℝ)))) /
            (((ν : ℝ) * (q : ℝ) - x') * Real.pi / (2 * ((ν : ℝ) * (q : ℝ)))) := by
          have hpi0 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
          have hL : (y * Real.pi / (2 * (q : ℝ))) / (x * Real.pi / (2 * (q : ℝ))) = y / x := by
            field_simp [hpi0, ne_of_gt hq0]
          have hR : (((ν : ℝ) * (q : ℝ) - y') * Real.pi / (2 * ((ν : ℝ) * (q : ℝ)))) /
              (((ν : ℝ) * (q : ℝ) - x') * Real.pi / (2 * ((ν : ℝ) * (q : ℝ)))) =
              ((ν : ℝ) * (q : ℝ) - y') / ((ν : ℝ) * (q : ℝ) - x') := by
            field_simp [hpi0, ne_of_gt hν0, ne_of_gt hq0]
          rw [hL, hR, div_le_div_iff₀ (by linarith only [hy_pos, hy_lt_x]) (by linarith only [hx'_lt_νq])]
          have hxy2 : 2 ≤ x - y := by
            have ha1 : (1 : ℝ) ≤ fp.a := by exact_mod_cast fp.ha
            have hb1 : (1 : ℝ) ≤ fp.b := by exact_mod_cast fp.hb
            dsimp [x, y]; rcases le_or_gt (fp.b : ℝ) (fp.a : ℝ) with h | h
            · rw [abs_of_nonneg (by linarith only [h])]; linarith only [hb1]
            · rw [abs_of_neg (by linarith only [h])]; linarith only [ha1]
          have hνq_ge : 2 * (q : ℝ) ≤ (ν : ℝ) * (q : ℝ) := by nlinarith only [hq0, hν3]
          have hνq_mul : 2 * (q : ℝ) ≤ (ν : ℝ) * (q : ℝ) * (x - y) := by nlinarith only [hνq_ge, hxy2, hq0]
          linarith only [hνq_mul, hkey_alg]
        have hdiv := sin_div_sin_lt
          (s := y * Real.pi / (2 * (q : ℝ))) (t := x * Real.pi / (2 * (q : ℝ)))
          (s' := ((ν : ℝ) * (q : ℝ) - y') * Real.pi / (2 * ((ν : ℝ) * (q : ℝ))))
          (t' := ((ν : ℝ) * (q : ℝ) - x') * Real.pi / (2 * ((ν : ℝ) * (q : ℝ))))
          (by positivity)
          (by rw [div_lt_div_iff_of_pos_right (by positivity)]; exact mul_lt_mul_of_pos_right hy_lt_x Real.pi_pos)
          (by rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith only [hx_lt_q, Real.pi_pos])
          (by apply div_pos (mul_pos (by linarith only [hy'_lt_νq]) Real.pi_pos) (by positivity))
          (by rw [div_lt_div_iff_of_pos_right (by positivity)]; exact mul_lt_mul_of_pos_right (by linarith only [hx'_lt_y']) Real.pi_pos)
          (by rw [div_le_div_iff₀ (by positivity) two_pos]
              have hle : ((ν : ℝ) * (q : ℝ) - x') * 2 ≤ 2 * ((ν : ℝ) * (q : ℝ)) := by linarith only [hx'_pos]
              have := mul_le_mul_of_nonneg_right hle (le_of_lt Real.pi_pos); linarith only [this])
          hs_lt hrat
        have ht1_pos : 0 < Real.sin (x * Real.pi / (2 * (q : ℝ))) := by simpa [hs2] using hsin_x_pos
        have ht2_pos : 0 < Real.sin (((ν : ℝ) * (q : ℝ) - x') * Real.pi / (2 * ((ν : ℝ) * (q : ℝ)))) := by
          apply Real.sin_pos_of_pos_of_lt_pi (by apply div_pos (mul_pos (by linarith only [hx'_lt_νq]) Real.pi_pos) (by positivity))
          rw [div_lt_iff₀ (by positivity)]
          have hlt : (ν : ℝ) * (q : ℝ) - x' < 2 * ((ν : ℝ) * (q : ℝ)) := by nlinarith only [hx'_pos, hν0, hq0]
          have := mul_lt_mul_of_pos_right hlt Real.pi_pos; linarith only [this]
        have := (div_lt_div_iff₀ ht1_pos ht2_pos).mp hdiv
        linarith only [this]
    have hnonnegL : 0 ≤ Real.cos (x' * Real.pi / ((ν : ℝ) * (q : ℝ)) / 2) *
        Real.sin (y * Real.pi / (q : ℝ) / 2) := by
      apply mul_nonneg
      · apply Real.cos_nonneg_of_mem_Icc
        have h1 : 0 ≤ x' * Real.pi / ((ν : ℝ) * (q : ℝ)) / 2 := by positivity
        have h2 : x' * Real.pi / ((ν : ℝ) * (q : ℝ)) / 2 ≤ Real.pi / 2 := by
          rw [div_le_div_iff_of_pos_right two_pos, div_le_iff₀ (mul_pos hν0 hq0)]
          nlinarith only [hx'_lt_νq, Real.pi_pos]
        exact ⟨by linarith only [h1, Real.pi_pos], h2⟩
      · apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        have : y * Real.pi / (q : ℝ) / 2 ≤ Real.pi / 2 := by
          rw [div_le_div_iff_of_pos_right two_pos, div_le_iff₀ hq0]
          nlinarith only [hy_lt_x, hx_lt_q, Real.pi_pos]
        linarith only [this, Real.pi_pos]
    have hsq : (Real.cos (x' * Real.pi / ((ν : ℝ) * (q : ℝ)) / 2) * Real.sin (y * Real.pi / (q : ℝ) / 2)) ^ 2 <
        (Real.sin (x * Real.pi / (q : ℝ) / 2) * Real.cos (y' * Real.pi / ((ν : ℝ) * (q : ℝ)) / 2)) ^ 2 := by
      nlinarith only [hgoal, hnonnegL]
    have hL : (2 * Real.cos (x' * Real.pi / ((ν : ℝ) * (q : ℝ)) / 2) ^ 2) *
        (-2 * Real.sin (y * Real.pi / (q : ℝ) / 2) ^ 2) =
        -4 * (Real.cos (x' * Real.pi / ((ν : ℝ) * (q : ℝ)) / 2) * Real.sin (y * Real.pi / (q : ℝ) / 2)) ^ 2 := by ring
    have hR : (-2 * Real.sin (x * Real.pi / (q : ℝ) / 2) ^ 2) *
        (2 * Real.cos (y' * Real.pi / ((ν : ℝ) * (q : ℝ)) / 2) ^ 2) =
        -4 * (Real.sin (x * Real.pi / (q : ℝ) / 2) * Real.cos (y' * Real.pi / ((ν : ℝ) * (q : ℝ)) / 2)) ^ 2 := by ring
    rw [hL, hR]; linarith only [hsq]
  · -- V0 - U0 < Zval  <==>  2 * Zval + 2 * U0 - 2 * V0 > 0
    -- <==> (cos(x'pi/(νq)) - 1)(cos(y pi/q) + 1) > (cos(x pi/q) + 1)(cos(y'pi/(νq)) - 1)
    suffices h : (Real.cos (x' * Real.pi / ((ν : ℝ) * (q : ℝ))) - 1) *
        (Real.cos (y * Real.pi / (q : ℝ)) + 1) >
        (Real.cos (x * Real.pi / (q : ℝ)) + 1) *
        (Real.cos (y' * Real.pi / ((ν : ℝ) * (q : ℝ))) - 1) by
      linarith only [h, h2Z, h2U, h2V]
    rw [hcos_sub_one, hcos_add_one, hcos_add_one, hcos_sub_one]
    have hgoal : Real.sin (x' * Real.pi / ((ν : ℝ) * (q : ℝ)) / 2) *
        Real.cos (y * Real.pi / (q : ℝ) / 2) <
        Real.cos (x * Real.pi / (q : ℝ) / 2) *
        Real.sin (y' * Real.pi / ((ν : ℝ) * (q : ℝ)) / 2) := by
      have hc1 : Real.cos (x * Real.pi / (q : ℝ) / 2) =
          Real.sin (((q : ℝ) - x) * Real.pi / (2 * (q : ℝ))) := by
        rw [← Real.sin_pi_div_two_sub]; congr 1; field_simp [ne_of_gt hq0]
      have hc2 : Real.cos (y * Real.pi / (q : ℝ) / 2) =
          Real.sin (((q : ℝ) - y) * Real.pi / (2 * (q : ℝ))) := by
        rw [← Real.sin_pi_div_two_sub]; congr 1; field_simp [ne_of_gt hq0]
      rw [hc1, hc2]
      have hs1 : x' * Real.pi / ((ν : ℝ) * (q : ℝ)) / 2 = x' * Real.pi / (2 * ((ν : ℝ) * (q : ℝ))) := by ring
      have hs2 : y' * Real.pi / ((ν : ℝ) * (q : ℝ)) / 2 = y' * Real.pi / (2 * ((ν : ℝ) * (q : ℝ))) := by ring
      rw [hs1, hs2]
      have hs_lt : x' * Real.pi / (2 * ((ν : ℝ) * (q : ℝ))) <
          ((q : ℝ) - x) * Real.pi / (2 * (q : ℝ)) := by
        have hlin : x' + (ν : ℝ) * x < (ν : ℝ) * (q : ℝ) := by
          have ha'1 : (1 : ℝ) ≤ fp.a' := by exact_mod_cast fp.a'_pos
          have hb'1 : (1 : ℝ) ≤ fp.b' := by exact_mod_cast fp.b'_pos
          have ha1 : (1 : ℝ) ≤ fp.a := by exact_mod_cast fp.ha
          have hb1 : (1 : ℝ) ≤ fp.b := by exact_mod_cast fp.hb
          have hxx' : x + x' ≤ (q : ℝ) := by
            dsimp [x, x']
            rcases le_or_gt (fp.b' : ℝ) (fp.a' : ℝ) with hba' | hab'
            · rw [abs_of_nonneg (by linarith only [hba'])]; nlinarith only [hababR, ha1, hb1, ha'1, hb'1]
            · rw [abs_of_neg (by linarith only [hab'])]; nlinarith only [hababR, ha1, hb1, ha'1, hb'1]
          nlinarith only [hxx', hx_lt_q, hx'_pos, hν3]
        have hmul : x' * (q : ℝ) < ((q : ℝ) - x) * ((ν : ℝ) * (q : ℝ)) := by
          have : x' < (ν : ℝ) * ((q : ℝ) - x) := by linarith only [hlin]
          nlinarith only [this, hq0]
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have hL : x' * Real.pi * (2 * (q : ℝ)) = (x' * (q : ℝ)) * (2 * Real.pi) := by ring
        have hR : ((q : ℝ) - x) * Real.pi * (2 * ((ν : ℝ) * (q : ℝ))) =
            (((q : ℝ) - x) * ((ν : ℝ) * (q : ℝ))) * (2 * Real.pi) := by ring
        rw [hL, hR]
        exact mul_lt_mul_of_pos_right hmul (by positivity)
      have hrat : (x' * Real.pi / (2 * ((ν : ℝ) * (q : ℝ)))) / (y' * Real.pi / (2 * ((ν : ℝ) * (q : ℝ)))) ≤
          (((q : ℝ) - x) * Real.pi / (2 * (q : ℝ))) / (((q : ℝ) - y) * Real.pi / (2 * (q : ℝ))) := by
        have hpi0 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        have hL : (x' * Real.pi / (2 * ((ν : ℝ) * (q : ℝ)))) / (y' * Real.pi / (2 * ((ν : ℝ) * (q : ℝ)))) =
            x' / y' := by field_simp [hpi0, ne_of_gt hν0, ne_of_gt hq0]
        have hR : (((q : ℝ) - x) * Real.pi / (2 * (q : ℝ))) / (((q : ℝ) - y) * Real.pi / (2 * (q : ℝ))) =
            ((q : ℝ) - x) / ((q : ℝ) - y) := by field_simp [hpi0, ne_of_gt hq0]
        rw [hL, hR, div_le_div_iff₀ (by linarith only [hx'_pos, hx'_lt_y']) (by linarith only [hy_lt_x, hx_lt_q])]
        have hy'x'2 : 2 ≤ y' - x' := by
          have ha'1 : (1 : ℝ) ≤ fp.a' := by exact_mod_cast fp.a'_pos
          have hb'1 : (1 : ℝ) ≤ fp.b' := by exact_mod_cast fp.b'_pos
          dsimp [x', y']; rcases le_or_gt (fp.b' : ℝ) (fp.a' : ℝ) with h | h
          · rw [abs_of_nonneg (by linarith only [h])]; linarith only [hb'1]
          · rw [abs_of_neg (by linarith only [h])]; linarith only [ha'1]
        nlinarith only [hkey_alg, hy'x'2, hq0]
      have hdiv := sin_div_sin_lt
        (s := x' * Real.pi / (2 * ((ν : ℝ) * (q : ℝ))))
        (t := y' * Real.pi / (2 * ((ν : ℝ) * (q : ℝ))))
        (s' := ((q : ℝ) - x) * Real.pi / (2 * (q : ℝ)))
        (t' := ((q : ℝ) - y) * Real.pi / (2 * (q : ℝ)))
        (by positivity)
        (by rw [div_lt_div_iff_of_pos_right (by positivity)]; exact mul_lt_mul_of_pos_right hx'_lt_y' Real.pi_pos)
        (by rw [div_le_div_iff₀ (by positivity) two_pos]
            have hle : y' * 2 ≤ 2 * ((ν : ℝ) * (q : ℝ)) := by linarith only [hy'_lt_νq]
            have := mul_le_mul_of_nonneg_right hle (le_of_lt Real.pi_pos); linarith only [this])
        (by apply div_pos (mul_pos (by linarith only [hx_lt_q]) Real.pi_pos) (by positivity))
        (by rw [div_lt_div_iff_of_pos_right (by positivity)]; exact mul_lt_mul_of_pos_right (by linarith only [hy_lt_x]) Real.pi_pos)
        (by rw [div_le_div_iff₀ (by positivity) two_pos]
            have hle : ((q : ℝ) - y) * 2 ≤ 2 * (q : ℝ) := by have : 0 ≤ y := abs_nonneg _; linarith only [this]
            have := mul_le_mul_of_nonneg_right hle (le_of_lt Real.pi_pos); linarith only [this])
        hs_lt hrat
      have ht1_pos : 0 < Real.sin (y' * Real.pi / (2 * ((ν : ℝ) * (q : ℝ)))) := by
        apply Real.sin_pos_of_pos_of_lt_pi (by dsimp [y']; have := fp.a'_pos; positivity)
        rw [div_lt_iff₀ (by positivity)]
        have hlt : y' < 2 * ((ν : ℝ) * (q : ℝ)) := by nlinarith only [hy'_lt_νq, hν0, hq0]
        have := mul_lt_mul_of_pos_right hlt Real.pi_pos; linarith only [this]
      have ht2_pos : 0 < Real.sin (((q : ℝ) - y) * Real.pi / (2 * (q : ℝ))) := by
        apply Real.sin_pos_of_pos_of_lt_pi (by apply div_pos (mul_pos (by linarith only [hy_lt_x, hx_lt_q]) Real.pi_pos) (by positivity))
        rw [div_lt_iff₀ (by positivity)]
        have hlt : (q : ℝ) - y < 2 * (q : ℝ) := by have : 0 ≤ y := abs_nonneg _; linarith only [this, hq0]
        have := mul_lt_mul_of_pos_right hlt Real.pi_pos; linarith only [this]
      have := (div_lt_div_iff₀ ht1_pos ht2_pos).mp hdiv
      linarith only [this]
    have hnonnegL : 0 ≤ Real.sin (x' * Real.pi / ((ν : ℝ) * (q : ℝ)) / 2) *
        Real.cos (y * Real.pi / (q : ℝ) / 2) := by
      apply mul_nonneg
      · apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        have : x' * Real.pi / ((ν : ℝ) * (q : ℝ)) / 2 ≤ Real.pi / 2 := by
          rw [div_le_div_iff_of_pos_right two_pos, div_le_iff₀ (mul_pos hν0 hq0)]
          nlinarith only [hx'_lt_νq, Real.pi_pos]
        linarith only [this, Real.pi_pos]
      · apply Real.cos_nonneg_of_mem_Icc
        have h1 : 0 ≤ y * Real.pi / (q : ℝ) / 2 := by positivity
        have h2 : y * Real.pi / (q : ℝ) / 2 ≤ Real.pi / 2 := by
          rw [div_le_div_iff_of_pos_right two_pos, div_le_iff₀ hq0]
          nlinarith only [hy_lt_x, hx_lt_q, Real.pi_pos]
        exact ⟨by linarith only [h1, Real.pi_pos], h2⟩
    have hsq : (Real.sin (x' * Real.pi / ((ν : ℝ) * (q : ℝ)) / 2) * Real.cos (y * Real.pi / (q : ℝ) / 2)) ^ 2 <
        (Real.cos (x * Real.pi / (q : ℝ) / 2) * Real.sin (y' * Real.pi / ((ν : ℝ) * (q : ℝ)) / 2)) ^ 2 := by
      nlinarith only [hgoal, hnonnegL]
    have hL : (-2 * Real.sin (x' * Real.pi / ((ν : ℝ) * (q : ℝ)) / 2) ^ 2) *
        (2 * Real.cos (y * Real.pi / (q : ℝ) / 2) ^ 2) =
        -4 * (Real.sin (x' * Real.pi / ((ν : ℝ) * (q : ℝ)) / 2) * Real.cos (y * Real.pi / (q : ℝ) / 2)) ^ 2 := by ring
    have hR : (2 * Real.cos (x * Real.pi / (q : ℝ) / 2) ^ 2) *
        (-2 * Real.sin (y' * Real.pi / ((ν : ℝ) * (q : ℝ)) / 2) ^ 2) =
        -4 * (Real.cos (x * Real.pi / (q : ℝ) / 2) * Real.sin (y' * Real.pi / ((ν : ℝ) * (q : ℝ)) / 2)) ^ 2 := by ring
    rw [hL, hR]; linarith only [hsq]

private lemma Zval_pos {ν : ℕ} (hq : 3 ≤ q) (hν : 3 ≤ ν) (hcop : Nat.Coprime p q)
    (fp : FareyPair q p) : 0 < fp.Zval ν :=
  lt_of_le_of_lt (abs_nonneg _) (fp.Zval_bounds hq hν hcop).1

/-- Value of `rawFunc` on all 4 base vertices equals `Zval`. -/
private lemma rawFunc_on_verts (ν : ℕ) (fp : FareyPair q p) :
    fp.rawFunc ν ⬝ᵥ toPt q ν 0 0 = fp.Zval ν ∧
    fp.rawFunc ν ⬝ᵥ toPt q ν (fp.a : ℤ) (fp.a' : ℤ) = fp.Zval ν ∧
    fp.rawFunc ν ⬝ᵥ toPt q ν (fp.b : ℤ) (-(fp.b' : ℤ)) = fp.Zval ν ∧
    fp.rawFunc ν ⬝ᵥ toPt q ν ((fp.a : ℤ) + (fp.b : ℤ)) ((fp.a' : ℤ) - (fp.b' : ℤ)) = fp.Zval ν := by
  have h0 : fp.rawFunc ν ⬝ᵥ toPt q ν 0 0 = fp.Zval ν := by
    unfold toPt; rw [fp.rawFunc_dot_torusPt]
    simp [Zval, Real.cos_neg]
  have h3 : fp.rawFunc ν ⬝ᵥ toPt q ν ((fp.a : ℤ) + (fp.b : ℤ)) ((fp.a' : ℤ) - (fp.b' : ℤ)) = fp.Zval ν := by
    unfold toPt; rw [fp.rawFunc_dot_torusPt]
    have hu : 2 * Real.pi * (((fp.a : ℤ) + (fp.b : ℤ) : ℤ) : ℝ) / (q : ℝ) - fp.cu = fp.cu := by
      unfold cu; push_cast; ring
    have hv : 2 * Real.pi * (((fp.a' : ℤ) - (fp.b' : ℤ) : ℤ) : ℝ) / ((q : ℝ) * (ν : ℝ)) - fp.cv ν = fp.cv ν := by
      unfold cv; push_cast; ring
    rw [hu, hv]; rfl
  have h1 : fp.rawFunc ν ⬝ᵥ toPt q ν (fp.a : ℤ) (fp.a' : ℤ) = fp.Zval ν := by
    unfold toPt; rw [fp.rawFunc_dot_torusPt]
    have hu : 2 * Real.pi * ((fp.a : ℤ) : ℝ) / (q : ℝ) - fp.cu =
        ((fp.a : ℝ) - (fp.b : ℝ)) * Real.pi / (q : ℝ) := by unfold cu; push_cast; ring
    have hv : 2 * Real.pi * ((fp.a' : ℤ) : ℝ) / ((q : ℝ) * (ν : ℝ)) - fp.cv ν =
        ((fp.a' : ℝ) + (fp.b' : ℝ)) * Real.pi / ((ν : ℝ) * (q : ℝ)) := by unfold cv; push_cast; ring
    rw [hu, hv]
    have h2Z := fp.two_mul_Zval ν
    have hU : 2 * fp.U0 ν =
        Real.cos (((fp.a' : ℝ) - (fp.b' : ℝ)) * Real.pi / ((ν : ℝ) * (q : ℝ))) -
        Real.cos (((fp.a' : ℝ) + (fp.b' : ℝ)) * Real.pi / ((ν : ℝ) * (q : ℝ))) := by
      unfold U0
      have hs : ((fp.a' : ℝ) - (fp.b' : ℝ)) * Real.pi / ((ν : ℝ) * (q : ℝ)) =
          (fp.a' : ℝ) * Real.pi / ((ν : ℝ) * (q : ℝ)) - (fp.b' : ℝ) * Real.pi / ((ν : ℝ) * (q : ℝ)) := by ring
      have ha : ((fp.a' : ℝ) + (fp.b' : ℝ)) * Real.pi / ((ν : ℝ) * (q : ℝ)) =
          (fp.a' : ℝ) * Real.pi / ((ν : ℝ) * (q : ℝ)) + (fp.b' : ℝ) * Real.pi / ((ν : ℝ) * (q : ℝ)) := by ring
      rw [hs, ha, Real.cos_sub, Real.cos_add]; ring
    have hV : 2 * fp.V0 =
        Real.cos (((fp.a : ℝ) - (fp.b : ℝ)) * Real.pi / (q : ℝ)) -
        Real.cos (((fp.a : ℝ) + (fp.b : ℝ)) * Real.pi / (q : ℝ)) := by
      unfold V0
      have hs : ((fp.a : ℝ) - (fp.b : ℝ)) * Real.pi / (q : ℝ) =
          (fp.a : ℝ) * Real.pi / (q : ℝ) - (fp.b : ℝ) * Real.pi / (q : ℝ) := by ring
      have ha : ((fp.a : ℝ) + (fp.b : ℝ)) * Real.pi / (q : ℝ) =
          (fp.a : ℝ) * Real.pi / (q : ℝ) + (fp.b : ℝ) * Real.pi / (q : ℝ) := by ring
      rw [hs, ha, Real.cos_sub, Real.cos_add]; ring
    linear_combination
      (1 / 2 : ℝ) * Real.cos (((fp.a : ℝ) - (fp.b : ℝ)) * Real.pi / (q : ℝ)) * hU +
      (1 / 2 : ℝ) * Real.cos (((fp.a' : ℝ) + (fp.b' : ℝ)) * Real.pi / ((ν : ℝ) * (q : ℝ))) * hV -
      (1 / 2 : ℝ) * h2Z
  have h2 : fp.rawFunc ν ⬝ᵥ toPt q ν (fp.b : ℤ) (-(fp.b' : ℤ)) = fp.Zval ν := by
    unfold toPt; rw [fp.rawFunc_dot_torusPt]
    have hu : 2 * Real.pi * ((fp.b : ℤ) : ℝ) / (q : ℝ) - fp.cu =
        -(((fp.a : ℝ) - (fp.b : ℝ)) * Real.pi / (q : ℝ)) := by unfold cu; push_cast; ring
    have hv : 2 * Real.pi * ((-(fp.b' : ℤ) : ℤ) : ℝ) / ((q : ℝ) * (ν : ℝ)) - fp.cv ν =
        -(((fp.a' : ℝ) + (fp.b' : ℝ)) * Real.pi / ((ν : ℝ) * (q : ℝ))) := by unfold cv; push_cast; ring
    rw [hu, hv, Real.cos_neg, Real.cos_neg]
    have hu1 : 2 * Real.pi * ((fp.a : ℤ) : ℝ) / (q : ℝ) - fp.cu =
        ((fp.a : ℝ) - (fp.b : ℝ)) * Real.pi / (q : ℝ) := by unfold cu; push_cast; ring
    have hv1 : 2 * Real.pi * ((fp.a' : ℤ) : ℝ) / ((q : ℝ) * (ν : ℝ)) - fp.cv ν =
        ((fp.a' : ℝ) + (fp.b' : ℝ)) * Real.pi / ((ν : ℝ) * (q : ℝ)) := by unfold cv; push_cast; ring
    rw [← hu1, ← hv1]
    simpa [toPt, fp.rawFunc_dot_torusPt] using h1
  exact ⟨h0, h1, h2, h3⟩

/-- Every lattice point `(k, s)` with `q ∣ s - k * p` has `normFunc ⬝ᵥ toPt q ν k s ≤ 1`,
with equality iff `toPt q ν k s` is one of the 4 tetrahedron vertices! -/
private lemma normFunc_spec {ν : ℕ} (hq : 3 ≤ q) (hν : 3 ≤ ν) (hcop : Nat.Coprime p q)
    (fp : FareyPair q p) (k s : ℤ) (hdvd : (q : ℤ) ∣ s - k * (p : ℤ)) :
    fp.normFunc ν ⬝ᵥ toPt q ν k s ≤ 1 ∧
    (fp.normFunc ν ⬝ᵥ toPt q ν k s = 1 ↔
      toPt q ν k s = toPt q ν 0 0 ∨
      toPt q ν k s = toPt q ν (fp.a : ℤ) (fp.a' : ℤ) ∨
      toPt q ν k s = toPt q ν (fp.b : ℤ) (-(fp.b' : ℤ)) ∨
      toPt q ν k s = toPt q ν ((fp.a : ℤ) + (fp.b : ℤ)) ((fp.a' : ℤ) - (fp.b' : ℤ))) := by
  have hZ := fp.Zval_pos hq hν hcop
  have hU := fp.U0_pos hq hν
  have hV := fp.V0_pos hq
  have ⟨hlow, hhigh⟩ := fp.Zval_bounds hq hν hcop
  have hverts := fp.rawFunc_on_verts ν
  have hscale : ∀ x : Fin 4 → ℝ, fp.normFunc ν ⬝ᵥ x = (fp.rawFunc ν ⬝ᵥ x) / fp.Zval ν := by
    intro x; unfold normFunc; rw [smul_dotProduct]; ring
  -- Shift (k, s) by (t1 * q, t2 * q * ν) so angles land in (cu - pi, cu + pi] x (cv - pi, cv + pi]
  have shift_int : ∀ (x c : ℝ), ∃ t : ℤ, |x + (t : ℝ) * (2 * Real.pi) - c| ≤ Real.pi := by
    intro x c
    let t : ℤ := -⌊(x - c) / (2 * Real.pi) + 1 / 2⌋
    refine ⟨t, ?_⟩
    have hfl := Int.floor_le ((x - c) / (2 * Real.pi) + 1 / 2)
    have hlt := Int.lt_floor_add_one ((x - c) / (2 * Real.pi) + 1 / 2)
    have h2pi : 0 < 2 * Real.pi := by positivity
    rw [abs_le]
    have htR : (t : ℝ) = -(⌊(x - c) / (2 * Real.pi) + 1 / 2⌋ : ℝ) := by dsimp [t]; push_cast; ring
    rw [htR]
    have hfl' := mul_le_mul_of_nonneg_right hfl (le_of_lt h2pi)
    have hlt' := mul_le_mul_of_nonneg_right (le_of_lt hlt) (le_of_lt h2pi)
    have heq : ((x - c) / (2 * Real.pi) + 1 / 2) * (2 * Real.pi) = x - c + Real.pi := by
      field_simp [ne_of_gt h2pi]
    rw [heq] at hfl' hlt'
    constructor <;> linarith
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hν0 : (0 : ℝ) < ν := Nat.cast_pos.mpr (by omega)
  obtain ⟨t1, ht1⟩ := shift_int (2 * Real.pi * (k : ℝ) / (q : ℝ)) fp.cu
  obtain ⟨t2, ht2⟩ := shift_int (2 * Real.pi * (s : ℝ) / ((q : ℝ) * (ν : ℝ))) (fp.cv ν)
  let k' : ℤ := k + t1 * (q : ℤ)
  let s' : ℤ := s + t2 * ((q : ℤ) * (ν : ℤ))
  have hpt_eq : toPt q ν k' s' = toPt q ν k s := by
    dsimp [k', s']
    rw [toPt_add_qν q ν (by omega) (by omega), toPt_add_q q ν (by omega)]
  have hdvd' : (q : ℤ) ∣ s' - k' * (p : ℤ) := by
    rcases hdvd with ⟨r, hr⟩
    refine ⟨r + t2 * (ν : ℤ) - t1 * (p : ℤ), ?_⟩
    dsimp [k', s']; linear_combination hr
  rcases hdvd' with ⟨r, hr⟩
  have hs'_eq : s' = k' * (p : ℤ) + (q : ℤ) * r := by linarith
  -- Express (k', s') as exact integer combination i * (a, a') + j * (b, -b')
  let i : ℤ := (fp.β : ℤ) * k' + (fp.b : ℤ) * r
  let j : ℤ := -((fp.α : ℤ) * k' + (fp.a : ℤ) * r)
  have hdetZ : (fp.α : ℤ) * (fp.b : ℤ) + 1 = (fp.β : ℤ) * (fp.a : ℤ) := by exact_mod_cast fp.hdet
  have ha'Z : (fp.a' : ℤ) = (fp.a : ℤ) * (p : ℤ) - (fp.α : ℤ) * (q : ℤ) := by
    have := fp.hAlt; unfold a'; omega
  have hb'Z : (fp.b' : ℤ) = (fp.β : ℤ) * (q : ℤ) - (fp.b : ℤ) * (p : ℤ) := by
    have := fp.hBgt; unfold b'; omega
  have hk'_lin : i * (fp.a : ℤ) + j * (fp.b : ℤ) = k' := by
    dsimp [i, j]; linear_combination -k' * hdetZ
  have hs'_lin : i * (fp.a' : ℤ) + j * (-(fp.b' : ℤ)) = s' := by
    dsimp [i, j]; rw [ha'Z, hb'Z, hs'_eq]; linear_combination -(k' * (p : ℤ) + (q : ℤ) * r) * hdetZ
  -- Setup for cosine_level_lattice_miss
  let u : ℝ × ℝ := (2 * Real.pi * (fp.a : ℝ) / (q : ℝ), 2 * Real.pi * (fp.a' : ℝ) / ((q : ℝ) * (ν : ℝ)))
  let v : ℝ × ℝ := (2 * Real.pi * (fp.b : ℝ) / (q : ℝ), 2 * Real.pi * (-(fp.b' : ℝ)) / ((q : ℝ) * (ν : ℝ)))
  let c : ℝ × ℝ := (fp.cu, fp.cv ν)
  have hdet_uv : u.1 * v.2 - u.2 * v.1 ≠ 0 := by
    dsimp [u, v]
    have hababR : (fp.a' : ℝ) * (fp.b : ℝ) + (fp.b' : ℝ) * (fp.a : ℝ) = (q : ℝ) := by
      exact_mod_cast fp.abab
    have hcalc : (2 * Real.pi * (fp.a : ℝ) / (q : ℝ)) * (2 * Real.pi * -(fp.b' : ℝ) / ((q : ℝ) * (ν : ℝ))) -
        (2 * Real.pi * (fp.a' : ℝ) / ((q : ℝ) * (ν : ℝ))) * (2 * Real.pi * (fp.b : ℝ) / (q : ℝ)) =
        -(4 * Real.pi ^ 2 / ((q : ℝ) * (ν : ℝ))) := by
      have hnum : (2 * Real.pi * (fp.a : ℝ)) * (2 * Real.pi * -(fp.b' : ℝ)) -
          (2 * Real.pi * (fp.a' : ℝ)) * (2 * Real.pi * (fp.b : ℝ)) = -4 * Real.pi ^ 2 * (q : ℝ) := by
        linear_combination -4 * Real.pi ^ 2 * hababR
      have hrewrite : (2 * Real.pi * (fp.a : ℝ) / (q : ℝ)) * (2 * Real.pi * -(fp.b' : ℝ) / ((q : ℝ) * (ν : ℝ))) -
          (2 * Real.pi * (fp.a' : ℝ) / ((q : ℝ) * (ν : ℝ))) * (2 * Real.pi * (fp.b : ℝ) / (q : ℝ)) =
          ((2 * Real.pi * (fp.a : ℝ)) * (2 * Real.pi * -(fp.b' : ℝ)) -
            (2 * Real.pi * (fp.a' : ℝ)) * (2 * Real.pi * (fp.b : ℝ))) / ((q : ℝ) ^ 2 * (ν : ℝ)) := by
        field_simp [ne_of_gt hq0, ne_of_gt hν0]
      rw [hrewrite, hnum]; field_simp [ne_of_gt hq0, ne_of_gt hν0]
    rw [hcalc]
    exact neg_ne_zero.mpr (by positivity)
  have hpi_bounds :
      (|-c.1| ≤ Real.pi ∧ |-c.2| ≤ Real.pi) ∧
      (|u.1 - c.1| ≤ Real.pi ∧ |u.2 - c.2| ≤ Real.pi) ∧
      (|v.1 - c.1| ≤ Real.pi ∧ |v.2 - c.2| ≤ Real.pi) ∧
      (|u.1 + v.1 - c.1| ≤ Real.pi ∧ |u.2 + v.2 - c.2| ≤ Real.pi) := by
    have h1 : (fp.a : ℝ) + (fp.b : ℝ) < q := by exact_mod_cast fp.a_plus_b_lt_q
    have h2 : (fp.a' : ℝ) + (fp.b' : ℝ) ≤ q := by exact_mod_cast fp.a'_plus_b'_le_q
    have hν3 : (3 : ℝ) ≤ ν := by exact_mod_cast hν
    have ha0 : (0 : ℝ) < fp.a := Nat.cast_pos.mpr fp.ha
    have hb0 : (0 : ℝ) < fp.b := Nat.cast_pos.mpr fp.hb
    have ha'0 : (0 : ℝ) < fp.a' := Nat.cast_pos.mpr fp.a'_pos
    have hb'0 : (0 : ℝ) < fp.b' := Nat.cast_pos.mpr fp.b'_pos
    have hcu_le : |fp.cu| ≤ Real.pi := by
      unfold cu; rw [abs_le]; constructor
      · linarith [show 0 < ((fp.a : ℝ) + (fp.b : ℝ)) * Real.pi / (q : ℝ) by positivity, Real.pi_pos]
      · rw [div_le_iff₀ hq0]
        have := mul_le_mul_of_nonneg_right (le_of_lt h1) (le_of_lt Real.pi_pos); linarith
    have hcv_le : |fp.cv ν| ≤ Real.pi := by
      unfold cv; rw [abs_le]; constructor
      · rw [le_div_iff₀ (mul_pos hν0 hq0)]
        have hle : -((ν : ℝ) * (q : ℝ)) ≤ (fp.a' : ℝ) - (fp.b' : ℝ) := by nlinarith
        have := mul_le_mul_of_nonneg_right hle (le_of_lt Real.pi_pos); linarith
      · rw [div_le_iff₀ (mul_pos hν0 hq0)]
        have hle : (fp.a' : ℝ) - (fp.b' : ℝ) ≤ (ν : ℝ) * (q : ℝ) := by nlinarith
        have := mul_le_mul_of_nonneg_right hle (le_of_lt Real.pi_pos); linarith
    have hdiff_u : |u.1 - c.1| ≤ Real.pi := by
      have : u.1 - c.1 = ((fp.a : ℝ) - (fp.b : ℝ)) * Real.pi / (q : ℝ) := by dsimp [u, c, cu]; ring
      rw [this, abs_le]; constructor
      · rw [le_div_iff₀ hq0]
        have := mul_le_mul_of_nonneg_right (show -(q : ℝ) ≤ (fp.a : ℝ) - (fp.b : ℝ) by linarith) (le_of_lt Real.pi_pos)
        linarith
      · rw [div_le_iff₀ hq0]
        have := mul_le_mul_of_nonneg_right (show (fp.a : ℝ) - (fp.b : ℝ) ≤ (q : ℝ) by linarith) (le_of_lt Real.pi_pos)
        linarith
    have hdiff_v : |u.2 - c.2| ≤ Real.pi := by
      have : u.2 - c.2 = ((fp.a' : ℝ) + (fp.b' : ℝ)) * Real.pi / ((ν : ℝ) * (q : ℝ)) := by
        dsimp [u, c, cv]; ring
      rw [this, abs_le]; constructor
      · linarith [show 0 < ((fp.a' : ℝ) + (fp.b' : ℝ)) * Real.pi / ((ν : ℝ) * (q : ℝ)) by positivity, Real.pi_pos]
      · rw [div_le_iff₀ (mul_pos hν0 hq0)]
        have hle : (fp.a' : ℝ) + (fp.b' : ℝ) ≤ (ν : ℝ) * (q : ℝ) := by nlinarith
        have := mul_le_mul_of_nonneg_right hle (le_of_lt Real.pi_pos); linarith
    refine ⟨⟨by simpa [c] using hcu_le, by simpa [c] using hcv_le⟩, ⟨hdiff_u, hdiff_v⟩, ?_, ?_⟩
    · constructor
      · have : v.1 - c.1 = -(u.1 - c.1) := by dsimp [u, v, c, cu]; ring
        rw [this, abs_neg]; exact hdiff_u
      · have : v.2 - c.2 = -(u.2 - c.2) := by dsimp [u, v, c, cv]; ring
        rw [this, abs_neg]; exact hdiff_v
    · constructor
      · have : u.1 + v.1 - c.1 = c.1 := by dsimp [u, v, c, cu]; ring
        rw [this]; exact hcu_le
      · have : u.2 + v.2 - c.2 = c.2 := by dsimp [u, v, c, cv]; ring
        rw [this]; exact hcv_le
  have hmain_ge : fp.Zval ν ≤ fp.rawFunc ν ⬝ᵥ toPt q ν k s →
      toPt q ν k s = toPt q ν 0 0 ∨
      toPt q ν k s = toPt q ν (fp.a : ℤ) (fp.a' : ℤ) ∨
      toPt q ν k s = toPt q ν (fp.b : ℤ) (-(fp.b' : ℤ)) ∨
      toPt q ν k s = toPt q ν ((fp.a : ℤ) + (fp.b : ℤ)) ((fp.a' : ℤ) - (fp.b' : ℤ)) := by
    intro hge
    rw [← hpt_eq] at hge ⊢
    have hu_eq : (i : ℝ) * u.1 + (j : ℝ) * v.1 = 2 * Real.pi * (k' : ℝ) / (q : ℝ) := by
      have hk'R : (i : ℝ) * (fp.a : ℝ) + (j : ℝ) * (fp.b : ℝ) = (k' : ℝ) := by exact_mod_cast hk'_lin
      dsimp [u, v]; rw [← hk'R]; ring
    have hv_eq : (i : ℝ) * u.2 + (j : ℝ) * v.2 = 2 * Real.pi * (s' : ℝ) / ((q : ℝ) * (ν : ℝ)) := by
      have hs'R : (i : ℝ) * (fp.a' : ℝ) + (j : ℝ) * (-(fp.b' : ℝ)) = (s' : ℝ) := by exact_mod_cast hs'_lin
      dsimp [u, v]; rw [← hs'R]; ring
    have hwk1 : |(i : ℝ) * u.1 + (j : ℝ) * v.1 - c.1| ≤ Real.pi := by
      rw [hu_eq]
      have : 2 * Real.pi * (k' : ℝ) / (q : ℝ) = 2 * Real.pi * (k : ℝ) / (q : ℝ) + (t1 : ℝ) * (2 * Real.pi) := by
        dsimp [k']; push_cast; field_simp [ne_of_gt hq0]
      rw [this]; exact ht1
    have hwk2 : |(i : ℝ) * u.2 + (j : ℝ) * v.2 - c.2| ≤ Real.pi := by
      rw [hv_eq]
      have : 2 * Real.pi * (s' : ℝ) / ((q : ℝ) * (ν : ℝ)) =
          2 * Real.pi * (s : ℝ) / ((q : ℝ) * (ν : ℝ)) + (t2 : ℝ) * (2 * Real.pi) := by
        dsimp [s']; push_cast; field_simp [ne_of_gt hq0, ne_of_gt hν0]
      rw [this]; exact ht2
    have hw_ge : fp.Zval ν ≤ fp.U0 ν * Real.cos ((i : ℝ) * u.1 + (j : ℝ) * v.1 - c.1) +
        fp.V0 * Real.cos ((i : ℝ) * u.2 + (j : ℝ) * v.2 - c.2) := by
      rw [hu_eq, hv_eq]
      simpa [toPt, fp.rawFunc_dot_torusPt, c] using hge
    have h0_eq : fp.U0 ν * Real.cos (-c.1) + fp.V0 * Real.cos (-c.2) = fp.Zval ν := by
      simpa [toPt, fp.rawFunc_dot_torusPt, c] using hverts.1
    have hu_eq' : fp.U0 ν * Real.cos (u.1 - c.1) + fp.V0 * Real.cos (u.2 - c.2) = fp.Zval ν := by
      simpa [toPt, fp.rawFunc_dot_torusPt, u, c] using hverts.2.1
    have hv_eq' : fp.U0 ν * Real.cos (v.1 - c.1) + fp.V0 * Real.cos (v.2 - c.2) = fp.Zval ν := by
      simpa [toPt, fp.rawFunc_dot_torusPt, v, c] using hverts.2.2.1
    have huv_eq' : fp.U0 ν * Real.cos (u.1 + v.1 - c.1) + fp.V0 * Real.cos (u.2 + v.2 - c.2) = fp.Zval ν := by
      have ha1 : u.1 + v.1 = 2 * Real.pi * (((fp.a : ℤ) + (fp.b : ℤ) : ℤ) : ℝ) / (q : ℝ) := by
        dsimp [u, v]; push_cast; ring
      have ha2 : u.2 + v.2 = 2 * Real.pi * (((fp.a' : ℤ) - (fp.b' : ℤ) : ℤ) : ℝ) / ((q : ℝ) * (ν : ℝ)) := by
        dsimp [u, v]; push_cast; ring
      rw [ha1, ha2]
      simpa [toPt, fp.rawFunc_dot_torusPt, c] using hverts.2.2.2
    have hij := cosine_level_lattice_miss hU hV hZ hlow hhigh hdet_uv
      hpi_bounds.1 hpi_bounds.2.1 hpi_bounds.2.2.1 hpi_bounds.2.2.2
      h0_eq hu_eq' hv_eq' huv_eq' ⟨hwk1, hwk2⟩ hw_ge
    rcases hij with ⟨hi | hi, hj | hj⟩
    · left; congr 1 <;> (rw [hi, hj] at hk'_lin hs'_lin; linarith)
    · right; right; left; congr 1 <;> (rw [hi, hj] at hk'_lin hs'_lin; linarith)
    · right; left; congr 1 <;> (rw [hi, hj] at hk'_lin hs'_lin; linarith)
    · right; right; right; congr 1 <;> (rw [hi, hj] at hk'_lin hs'_lin; linarith)
  have hle_raw : fp.rawFunc ν ⬝ᵥ toPt q ν k s ≤ fp.Zval ν := by
    by_contra hgt
    have hgt' : fp.Zval ν < fp.rawFunc ν ⬝ᵥ toPt q ν k s := lt_of_not_ge hgt
    rcases hmain_ge (le_of_lt hgt') with h | h | h | h <;> rw [h] at hgt'
    · linarith [hverts.1]
    · linarith [hverts.2.1]
    · linarith [hverts.2.2.1]
    · linarith [hverts.2.2.2]
  constructor
  · rw [hscale, div_le_one hZ]; exact hle_raw
  · rw [hscale, div_eq_one_iff_eq (ne_of_gt hZ)]
    constructor
    · intro heq; exact hmain_ge (le_of_eq heq.symm)
    · rintro (h | h | h | h) <;> rw [h]
      · exact hverts.1
      · exact hverts.2.1
      · exact hverts.2.2.1
      · exact hverts.2.2.2

/-- The 4 vertices of every Farey tetrahedron are linearly independent in `Fin 4 → ℝ`
(Gueritaud Section 6 non-degeneracy). -/
private lemma tet_linearIndependent {ν : ℕ} (hq : 3 ≤ q) (hν : 3 ≤ ν) (fp : FareyPair q p) :
    LinearIndependent ℝ ![toPt q ν 0 0, toPt q ν (fp.a : ℤ) (fp.a' : ℤ),
      toPt q ν (fp.b : ℤ) (-(fp.b' : ℤ)),
      toPt q ν ((fp.a : ℤ) + (fp.b : ℤ)) ((fp.a' : ℤ) - (fp.b' : ℤ))] := by
  -- Rotate by (-cu, -cv) to make the 4x4 determinant factor cleanly
  let R := rotEquiv (-fp.cu) (-(fp.cv ν))
  rw [← LinearMap.linearIndependent_iff_of_injOn (R.toLinearMap) (R.injective.injOn)]
  let α : ℝ := (fp.a : ℝ) * Real.pi / (q : ℝ)
  let β : ℝ := (fp.b : ℝ) * Real.pi / (q : ℝ)
  let α' : ℝ := (fp.a' : ℝ) * Real.pi / ((ν : ℝ) * (q : ℝ))
  let β' : ℝ := (fp.b' : ℝ) * Real.pi / ((ν : ℝ) * (q : ℝ))
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (fun i j =>
    (R (![toPt q ν 0 0, toPt q ν (fp.a : ℤ) (fp.a' : ℤ),
      toPt q ν (fp.b : ℤ) (-(fp.b' : ℤ)),
      toPt q ν ((fp.a : ℤ) + (fp.b : ℤ)) ((fp.a' : ℤ) - (fp.b' : ℤ))] i)) j)
  -- Show M.det != 0, hence rows of M are linearly independent
  have hrow0 : ∀ j, M 0 j = torusPt (-(α + β)) (-(α' - β')) j := by
    intro j
    change rotVec (-fp.cu) (-fp.cv ν) (toPt q ν 0 0) j = _
    unfold toPt; rw [rotVec_torusPt]
    refine congrFun (congrArg₂ torusPt ?_ ?_) j
    · unfold cu α β; push_cast; ring
    · unfold cv α' β'; push_cast; ring
  have hrow1 : ∀ j, M 1 j = torusPt (α - β) (α' + β') j := by
    intro j
    change rotVec (-fp.cu) (-fp.cv ν) (toPt q ν (fp.a : ℤ) (fp.a' : ℤ)) j = _
    unfold toPt; rw [rotVec_torusPt]
    refine congrFun (congrArg₂ torusPt ?_ ?_) j
    · unfold cu α β; push_cast; ring
    · unfold cv α' β'; push_cast; ring
  have hrow2 : ∀ j, M 2 j = torusPt (-(α - β)) (-(α' + β')) j := by
    intro j
    change rotVec (-fp.cu) (-fp.cv ν) (toPt q ν (fp.b : ℤ) (-(fp.b' : ℤ))) j = _
    unfold toPt; rw [rotVec_torusPt]
    refine congrFun (congrArg₂ torusPt ?_ ?_) j
    · unfold cu α β; push_cast; ring
    · unfold cv α' β'; push_cast; ring
  have hrow3 : ∀ j, M 3 j = torusPt (α + β) (α' - β') j := by
    intro j
    change rotVec (-fp.cu) (-fp.cv ν) (toPt q ν ((fp.a : ℤ) + (fp.b : ℤ)) ((fp.a' : ℤ) - (fp.b' : ℤ))) j = _
    unfold toPt; rw [rotVec_torusPt]
    refine congrFun (congrArg₂ torusPt ?_ ?_) j
    · unfold cu α β; push_cast; ring
    · unfold cv α' β'; push_cast; ring
  let F1 : ℝ := Real.cos α * Real.cos β * Real.sin α' * Real.sin β' +
      Real.sin α * Real.sin β * Real.cos α' * Real.cos β'
  let F2 : ℝ := Real.sin α * Real.cos β * Real.sin β' * Real.cos α' +
      Real.sin β * Real.cos α * Real.sin α' * Real.cos β'
  have hdet_eq : M.det = 16 * F1 * F2 := by
    have hdet4 : M.det =
        M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 - M 1 2 * M 2 1 * M 3 3 +
                 M 1 2 * M 2 3 * M 3 1 + M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1) -
        M 0 1 * (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2 - M 1 2 * M 2 0 * M 3 3 +
                 M 1 2 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 2 - M 1 3 * M 2 2 * M 3 0) +
        M 0 2 * (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1 - M 1 1 * M 2 0 * M 3 3 +
                 M 1 1 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0) -
        M 0 3 * (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1 - M 1 1 * M 2 0 * M 3 2 +
                 M 1 1 * M 2 2 * M 3 0 + M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0) := by
      rw [Matrix.det_succ_row_zero]
      simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply]
      have hs : ∀ (i : Fin 4) (j : Fin 3),
          i.succAbove j = if j.val < i.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩ := by
        intro i j; fin_cases i <;> fin_cases j <;> rfl
      simp only [hs, Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num
      have h2 : (⟨2, by omega⟩ : Fin 4) = 2 := rfl
      have h3 : (⟨3, by omega⟩ : Fin 4) = 3 := rfl
      have hs2 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
      simp only [h2, h3, hs2]
      ring
    rw [hdet4]
    simp only [hrow0, hrow1, hrow2, hrow3, torusPt,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Real.cos_neg, Real.sin_neg]
    have hfac1 : Real.cos (α + β) * Real.cos (α' + β') - Real.cos (α - β) * Real.cos (α' - β') = -2 * F1 := by
      rw [Real.cos_add, Real.cos_add, Real.cos_sub, Real.cos_sub]; dsimp [F1]; ring
    have hfac2 : Real.sin (α + β) * Real.sin (α' + β') - Real.sin (α - β) * Real.sin (α' - β') = 2 * F2 := by
      rw [Real.sin_add, Real.sin_add, Real.sin_sub, Real.sin_sub]; dsimp [F2]; ring
    have hfac_det :
        Real.cos (α + β) * (Real.sin (α - β) * Real.cos (α' + β') * Real.sin (α' - β') -
          Real.sin (α - β) * -Real.sin (α' + β') * Real.cos (α' - β') -
          Real.cos (α' + β') * -Real.sin (α - β) * Real.sin (α' - β') +
          Real.cos (α' + β') * -Real.sin (α' + β') * Real.sin (α + β) +
          Real.sin (α' + β') * -Real.sin (α - β) * Real.cos (α' - β') -
          Real.sin (α' + β') * Real.cos (α' + β') * Real.sin (α + β)) -
        -Real.sin (α + β) * (Real.cos (α - β) * Real.cos (α' + β') * Real.sin (α' - β') -
          Real.cos (α - β) * -Real.sin (α' + β') * Real.cos (α' - β') -
          Real.cos (α' + β') * Real.cos (α - β) * Real.sin (α' - β') +
          Real.cos (α' + β') * -Real.sin (α' + β') * Real.cos (α + β) +
          Real.sin (α' + β') * Real.cos (α - β) * Real.cos (α' - β') -
          Real.sin (α' + β') * Real.cos (α' + β') * Real.cos (α + β)) +
        Real.cos (α' - β') * (Real.cos (α - β) * -Real.sin (α - β) * Real.sin (α' - β') -
          Real.cos (α - β) * -Real.sin (α' + β') * Real.sin (α + β) -
          Real.sin (α - β) * Real.cos (α - β) * Real.sin (α' - β') +
          Real.sin (α - β) * -Real.sin (α' + β') * Real.cos (α + β) +
          Real.sin (α' + β') * Real.cos (α - β) * Real.sin (α + β) -
          Real.sin (α' + β') * -Real.sin (α - β) * Real.cos (α + β)) -
        -Real.sin (α' - β') * (Real.cos (α - β) * -Real.sin (α - β) * Real.cos (α' - β') -
          Real.cos (α - β) * Real.cos (α' + β') * Real.sin (α + β) -
          Real.sin (α - β) * Real.cos (α - β) * Real.cos (α' - β') +
          Real.sin (α - β) * Real.cos (α' + β') * Real.cos (α + β) +
          Real.cos (α' + β') * Real.cos (α - β) * Real.sin (α + β) -
          Real.cos (α' + β') * -Real.sin (α - β) * Real.cos (α + β)) =
        -4 * (Real.cos (α + β) * Real.cos (α' + β') - Real.cos (α - β) * Real.cos (α' - β')) *
             (Real.sin (α + β) * Real.sin (α' + β') - Real.sin (α - β) * Real.sin (α' - β')) := by
      ring
    rw [hfac_det, hfac1, hfac2]; ring
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hν0 : (0 : ℝ) < ν := Nat.cast_pos.mpr (by omega)
  have hν3 : (3 : ℝ) ≤ ν := by exact_mod_cast hν
  have ha0 : 0 < α := by dsimp [α]; have := fp.ha; positivity
  have hb0 : 0 < β := by dsimp [β]; have := fp.hb; positivity
  have ha_lt_pi : α < Real.pi := by
    dsimp [α]; rw [div_lt_iff₀ hq0]
    have : (fp.a : ℝ) < q := by exact_mod_cast fp.a_lt_q
    nlinarith [Real.pi_pos]
  have hb_lt_pi : β < Real.pi := by
    dsimp [β]; rw [div_lt_iff₀ hq0]
    have : (fp.b : ℝ) < q := by exact_mod_cast fp.b_lt_q
    nlinarith [Real.pi_pos]
  have hsin_a : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi ha0 ha_lt_pi
  have hsin_b : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hb0 hb_lt_pi
  have ha'_lt : α' < Real.pi / 2 := by
    dsimp [α']; rw [div_lt_div_iff₀ (mul_pos hν0 hq0) two_pos]
    have h1 : (fp.a' : ℝ) ≤ q := by exact_mod_cast le_trans (Nat.le_add_right _ _) fp.a'_plus_b'_le_q
    have h2 : (fp.a' : ℝ) * 2 < (ν : ℝ) * (q : ℝ) := by nlinarith
    have := mul_lt_mul_of_pos_right h2 Real.pi_pos; linarith
  have hb'_lt : β' < Real.pi / 2 := by
    dsimp [β']; rw [div_lt_div_iff₀ (mul_pos hν0 hq0) two_pos]
    have h1 : (fp.b' : ℝ) ≤ q := by exact_mod_cast le_trans (Nat.le_add_left _ _) fp.a'_plus_b'_le_q
    have h2 : (fp.b' : ℝ) * 2 < (ν : ℝ) * (q : ℝ) := by nlinarith
    have := mul_lt_mul_of_pos_right h2 Real.pi_pos; linarith
  have ha'0 : 0 < α' := by dsimp [α']; have := fp.a'_pos; positivity
  have hb'0 : 0 < β' := by dsimp [β']; have := fp.b'_pos; positivity
  have hsin_a' : 0 < Real.sin α' := Real.sin_pos_of_pos_of_lt_pi ha'0 (by linarith [Real.pi_pos])
  have hsin_b' : 0 < Real.sin β' := Real.sin_pos_of_pos_of_lt_pi hb'0 (by linarith [Real.pi_pos])
  have hcos_a' : 0 < Real.cos α' := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ha'_lt⟩
  have hcos_b' : 0 < Real.cos β' := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hb'_lt⟩
  -- Helper for the symmetric case where one of a, b exceeds q/2
  have hlarge_case : ∀ (aL bS a'S b'L : ℕ),
      0 < bS → 2 ≤ b'L → a'S = 1 → b'L * bS + aL = q → q < 2 * aL →
      let tL : ℝ := (aL : ℝ) * Real.pi / (q : ℝ)
      let tS : ℝ := (bS : ℝ) * Real.pi / (q : ℝ)
      let t'S : ℝ := (a'S : ℝ) * Real.pi / ((ν : ℝ) * (q : ℝ))
      let t'L : ℝ := (b'L : ℝ) * Real.pi / ((ν : ℝ) * (q : ℝ))
      (Real.cos tL * Real.cos tS * Real.sin t'L * Real.sin t'S +
        Real.sin tL * Real.sin tS * Real.cos t'L * Real.cos t'S ≠ 0) ∧
      (Real.sin tL * Real.cos tS * Real.sin t'S * Real.cos t'L +
        Real.sin tS * Real.cos tL * Real.sin t'L * Real.cos t'S ≠ 0) := by
    intro aL bS a'S b'L hbS hb'L ha'S hab hbig tL tS t'S t'L
    let tL' : ℝ := ((b'L : ℝ) * (bS : ℝ)) * Real.pi / (q : ℝ)
    have htL_eq : tL = Real.pi - tL' := by
      dsimp [tL, tL']
      have habR : (b'L : ℝ) * (bS : ℝ) + (aL : ℝ) = (q : ℝ) := by exact_mod_cast hab
      rw [eq_sub_iff_add_eq, ← add_div, ← add_mul, add_comm, habR]
      field_simp [ne_of_gt hq0]
    have hcos_tL : Real.cos tL = -Real.cos tL' := by rw [htL_eq, Real.cos_pi_sub]
    have hsin_tL : Real.sin tL = Real.sin tL' := by rw [htL_eq, Real.sin_pi_sub]
    have hbS_pos : (0 : ℝ) < bS := Nat.cast_pos.mpr hbS
    have hb'L_ge : (2 : ℝ) ≤ b'L := by exact_mod_cast hb'L
    have htL'_lt : tL' < Real.pi / 2 := by
      dsimp [tL']; rw [div_lt_div_iff₀ hq0 two_pos]
      have h1 : (q : ℝ) < 2 * (aL : ℝ) := by exact_mod_cast hbig
      have h2 : (b'L : ℝ) * (bS : ℝ) + (aL : ℝ) = (q : ℝ) := by exact_mod_cast hab
      have h3 : (b'L : ℝ) * (bS : ℝ) * 2 < (q : ℝ) := by linarith only [h1, h2]
      have := mul_lt_mul_of_pos_right h3 Real.pi_pos; linarith only [this]
    have htS_lt : tS < tL' := by
      dsimp [tS, tL']; rw [div_lt_div_iff_of_pos_right hq0]
      exact mul_lt_mul_of_pos_right (by nlinarith only [hbS_pos, hb'L_ge]) Real.pi_pos
    have ht'S_lt : t'S < tS := by
      dsimp [t'S, tS]; rw [ha'S]; push_cast
      rw [div_lt_div_iff₀ (mul_pos hν0 hq0) hq0]
      have h1 : (1 : ℝ) ≤ bS := by exact_mod_cast hbS
      have hlt1 : (1 : ℝ) < (bS : ℝ) * (ν : ℝ) := by nlinarith only [h1, hν3]
      have h2 : (1 : ℝ) * (q : ℝ) < (bS : ℝ) * ((ν : ℝ) * (q : ℝ)) := by
        nlinarith only [mul_lt_mul_of_pos_right hlt1 hq0]
      have := mul_lt_mul_of_pos_right h2 Real.pi_pos; linarith only [this]
    have ht'L_lt : t'L < tL' := by
      dsimp [t'L, tL']; rw [div_lt_div_iff₀ (mul_pos hν0 hq0) hq0]
      have h1 : (1 : ℝ) ≤ bS := by exact_mod_cast hbS
      have h2 : (b'L : ℝ) * (q : ℝ) < (b'L : ℝ) * (bS : ℝ) * ((ν : ℝ) * (q : ℝ)) := by
        have hlt1 : (1 : ℝ) < (bS : ℝ) * (ν : ℝ) := by nlinarith only [h1, hν3]
        have hpos : 0 < (b'L : ℝ) * (q : ℝ) := by positivity
        nlinarith only [mul_lt_mul_of_pos_left hlt1 hpos]
      have := mul_lt_mul_of_pos_right h2 Real.pi_pos; linarith only [this]
    have ht'S_pos : 0 < t'S := by dsimp [t'S]; rw [ha'S]; positivity
    have ht'L_pos : 0 < t'L := by dsimp [t'L]; positivity
    have hsin_t'S_pos : 0 < Real.sin t'S := Real.sin_pos_of_pos_of_lt_pi ht'S_pos (by linarith only [ht'S_lt, htS_lt, htL'_lt, Real.pi_pos])
    have hsin_t'L_pos : 0 < Real.sin t'L := Real.sin_pos_of_pos_of_lt_pi ht'L_pos (by linarith only [ht'L_lt, htL'_lt, Real.pi_pos])
    have hcos_tL'_pos : 0 < Real.cos tL' := Real.cos_pos_of_mem_Ioo ⟨by linarith only [ht'L_pos, ht'L_lt, Real.pi_pos], htL'_lt⟩
    have hcos_tS_pos : 0 < Real.cos tS := Real.cos_pos_of_mem_Ioo ⟨by linarith only [ht'S_pos, ht'S_lt, Real.pi_pos], by linarith only [htS_lt, htL'_lt]⟩
    have hcos_t'L_pos : 0 < Real.cos t'L := Real.cos_pos_of_mem_Ioo ⟨by linarith only [ht'L_pos, Real.pi_pos], by linarith only [ht'L_lt, htL'_lt]⟩
    have hcos_t'S_pos : 0 < Real.cos t'S := Real.cos_pos_of_mem_Ioo ⟨by linarith only [ht'S_pos, Real.pi_pos], by linarith only [ht'S_lt, htS_lt, htL'_lt]⟩
    rw [hcos_tL, hsin_tL]
    constructor
    · -- First factor > 0 termwise
      have h1 : Real.sin t'L < Real.sin tL' :=
        Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) (le_of_lt htL'_lt) ht'L_lt
      have h2 : Real.sin t'S < Real.sin tS :=
        Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) ht'S_lt
      have h3 : Real.cos tL' < Real.cos t'L :=
        Real.cos_lt_cos_of_nonneg_of_le_pi (le_of_lt ht'L_pos) (by linarith [Real.pi_pos]) ht'L_lt
      have h4 : Real.cos tS < Real.cos t'S :=
        Real.cos_lt_cos_of_nonneg_of_le_pi (le_of_lt ht'S_pos) (by linarith [Real.pi_pos]) ht'S_lt
      have hp1 : Real.cos tL' * Real.cos tS < Real.cos t'L * Real.cos t'S :=
        mul_lt_mul'' h3 h4 (le_of_lt hcos_tL'_pos) (le_of_lt hcos_tS_pos)
      have hp2 : Real.sin t'L * Real.sin t'S < Real.sin tL' * Real.sin tS :=
        mul_lt_mul'' h1 h2 (le_of_lt hsin_t'L_pos) (le_of_lt hsin_t'S_pos)
      have hp3 : Real.cos tL' * Real.cos tS * (Real.sin t'L * Real.sin t'S) <
          Real.cos t'L * Real.cos t'S * (Real.sin tL' * Real.sin tS) :=
        mul_lt_mul'' hp1 hp2 (by positivity) (by positivity)
      linarith
    · -- Second factor > 0 via tan(b'L * u) / tan u strictly increasing!
      have hr : (1 : ℝ) < (b'L : ℝ) := by linarith
      have htS_mem : tS ∈ Set.Ioo 0 (Real.pi / (2 * (b'L : ℝ))) := by
        refine ⟨by dsimp [tS]; positivity, ?_⟩
        have : (b'L : ℝ) * tS = tL' := by dsimp [tS, tL']; ring
        rw [lt_div_iff₀ (by positivity)]; linarith
      have ht'S_mem : t'S ∈ Set.Ioo 0 (Real.pi / (2 * (b'L : ℝ))) :=
        ⟨ht'S_pos, lt_trans ht'S_lt htS_mem.2⟩
      have htan_lt := tan_mul_div_tan_strictMono hr ht'S_mem htS_mem ht'S_lt
      have hmul1 : (b'L : ℝ) * t'S = t'L := by dsimp [t'S, t'L]; rw [ha'S]; push_cast; ring
      have hmul2 : (b'L : ℝ) * tS = tL' := by dsimp [tS, tL']; ring
      dsimp only at htan_lt
      rw [hmul1, hmul2, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos,
        Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos] at htan_lt
      have hL : Real.sin t'L / Real.cos t'L / (Real.sin t'S / Real.cos t'S) =
          (Real.sin t'L * Real.cos t'S) / (Real.cos t'L * Real.sin t'S) := by
        field_simp [ne_of_gt hcos_t'L_pos, ne_of_gt hcos_t'S_pos, ne_of_gt hsin_t'S_pos]
      have hR : Real.sin tL' / Real.cos tL' / (Real.sin tS / Real.cos tS) =
          (Real.sin tL' * Real.cos tS) / (Real.cos tL' * Real.sin tS) := by
        have hsin_tS_pos : 0 < Real.sin tS := Real.sin_pos_of_pos_of_lt_pi (by dsimp [tS]; positivity) (by linarith [Real.pi_pos])
        field_simp [ne_of_gt hcos_tL'_pos, ne_of_gt hcos_tS_pos, ne_of_gt hsin_tS_pos]
      rw [hL, hR] at htan_lt
      have hsin_tS_pos : 0 < Real.sin tS := Real.sin_pos_of_pos_of_lt_pi (by dsimp [tS]; positivity) (by linarith [Real.pi_pos])
      have hcross := (div_lt_div_iff₀ (mul_pos hcos_t'L_pos hsin_t'S_pos) (mul_pos hcos_tL'_pos hsin_tS_pos)).mp htan_lt
      linarith
  have hF1F2 : F1 ≠ 0 ∧ F2 ≠ 0 := by
    by_cases ha_half : 2 * fp.a < q
    · have hcos_a : 0 < Real.cos α := by
        apply Real.cos_pos_of_mem_Ioo
        refine ⟨by linarith [Real.pi_pos], ?_⟩
        dsimp [α]; rw [div_lt_div_iff₀ hq0 two_pos]
        have : (2 : ℝ) * (fp.a : ℝ) < q := by exact_mod_cast ha_half
        nlinarith [Real.pi_pos]
      by_cases hb_half : 2 * fp.b < q
      · have hcos_b : 0 < Real.cos β := by
          apply Real.cos_pos_of_mem_Ioo
          refine ⟨by linarith [Real.pi_pos], ?_⟩
          dsimp [β]; rw [div_lt_div_iff₀ hq0 two_pos]
          have : (2 : ℝ) * (fp.b : ℝ) < q := by exact_mod_cast hb_half
          nlinarith [Real.pi_pos]
        exact ⟨by dsimp [F1]; positivity, by dsimp [F2]; positivity⟩
      · by_cases hb_eq : 2 * fp.b = q
        · have hβ : β = Real.pi / 2 := by
            dsimp [β]; have : (2 : ℝ) * (fp.b : ℝ) = q := by exact_mod_cast hb_eq
            field_simp [ne_of_gt hq0]; linarith
          have hcos_b0 : Real.cos β = 0 := by rw [hβ, Real.cos_pi_div_two]
          exact ⟨by dsimp [F1]; rw [hcos_b0]; simp only [mul_zero, zero_mul, zero_add]; exact ne_of_gt (by positivity),
            by dsimp [F2]; rw [hcos_b0]; simp only [mul_zero, zero_mul, zero_add]; exact ne_of_gt (by positivity)⟩
        · have hb_big : q < 2 * fp.b := by omega
          have ha'1 : fp.a' = 1 := by
            have h := fp.abab; have h1 := fp.a'_pos; have h2 := fp.b'_pos; have h3 := fp.ha
            nlinarith only [h, h1, h2, h3, hb_big]
          have hb'2 : 2 ≤ fp.b' := by
            have := fp.hnot; have := fp.b'_pos; unfold a' b' at *; omega
          have hab : fp.b' * fp.a + fp.b = q := by
            have h := fp.abab; rw [ha'1] at h; linarith only [h]
          have ⟨h1, h2⟩ := hlarge_case fp.b fp.a fp.a' fp.b' fp.ha hb'2 ha'1 hab hb_big
          exact ⟨by dsimp [F1, α, β, α', β']; convert h1 using 2; ring,
            by dsimp [F2, α, β, α', β']; convert h2 using 2; ring⟩
    · have hb_half : 2 * fp.b < q := by
        have := fp.not_both_half_q; omega
      have hcos_b : 0 < Real.cos β := by
        apply Real.cos_pos_of_mem_Ioo
        refine ⟨by linarith only [hb0, Real.pi_pos], ?_⟩
        dsimp [β]; rw [div_lt_div_iff₀ hq0 two_pos]
        have h2b : (2 : ℝ) * (fp.b : ℝ) < q := by exact_mod_cast hb_half
        nlinarith only [h2b, Real.pi_pos]
      by_cases ha_eq : 2 * fp.a = q
      · have hα : α = Real.pi / 2 := by
          dsimp [α]; have h2a : (2 : ℝ) * (fp.a : ℝ) = q := by exact_mod_cast ha_eq
          field_simp [ne_of_gt hq0]; linarith only [h2a]
        have hcos_a0 : Real.cos α = 0 := by rw [hα, Real.cos_pi_div_two]
        exact ⟨by dsimp [F1]; rw [hcos_a0]; simp only [zero_mul, zero_add]; exact ne_of_gt (by positivity),
          by dsimp [F2]; rw [hcos_a0]; simp only [mul_zero, zero_mul, add_zero]; exact ne_of_gt (by positivity)⟩
      · have ha_big : q < 2 * fp.a := by omega
        have hb'1 : fp.b' = 1 := by
          have h := fp.abab; have h1 := fp.a'_pos; have h2 := fp.b'_pos; have h3 := fp.hb
          nlinarith only [h, h1, h2, h3, ha_big]
        have ha'2 : 2 ≤ fp.a' := by
          have := fp.hnot; have := fp.a'_pos; unfold a' b' at *; omega
        have hab : fp.a' * fp.b + fp.a = q := by
          have h := fp.abab; rw [hb'1] at h; linarith only [h]
        have ⟨h1, h2⟩ := hlarge_case fp.a fp.b fp.b' fp.a' fp.hb ha'2 hb'1 hab ha_big
        exact ⟨by dsimp [F1, α, β, α', β']; convert h1 using 2,
          by dsimp [F2, α, β, α', β']; convert h2 using 2⟩
  have hdet_ne : M.det ≠ 0 := by
    rw [hdet_eq]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hF1F2.1) hF1F2.2
  exact Matrix.linearIndependent_rows_of_det_ne_zero hdet_ne

end FareyPair

/-! ### Part A: Generic Cone-Covering Completeness Theorem in `Fin 4 → ℝ` -/

private lemma dot_continuous (u : Fin 4 → ℝ) : Continuous (fun p : Fin 4 → ℝ => u ⬝ᵥ p) := by
  simp only [dotProduct, Fin.sum_univ_four]
  fun_prop

private lemma exists_not_mem_finset_subspace {ι : Type*} (s : Finset ι)
    (W : ι → Submodule ℝ (Fin 4 → ℝ)) (hW : ∀ i ∈ s, W i ≠ ⊤) :
    ∃ d : Fin 4 → ℝ, ∀ i ∈ s, d ∉ W i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨d₁, hd₁⟩ := ih (fun i hi => hW i (Finset.mem_insert_of_mem hi))
    have ha_ne : W a ≠ ⊤ := hW a (Finset.mem_insert_self a s)
    have ⟨d₂, hd₂⟩ : ∃ v : Fin 4 → ℝ, v ∉ W a := by
      by_contra hall
      push Not at hall
      apply ha_ne
      exact top_unique fun v _ => hall v
    by_cases h1 : d₁ ∉ W a
    · refine ⟨d₁, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact h1
      · exact hd₁ i hi'
    · -- For each i in insert a s, at most one t : ℝ satisfies d₁ + t • d₂ ∈ W i
      have hsub : ∀ i ∈ insert a s, ({t : ℝ | d₁ + t • d₂ ∈ W i}).Subsingleton := by
        intro i hi t₁ ht₁ t₂ ht₂
        change d₁ + t₁ • d₂ ∈ W i at ht₁
        change d₁ + t₂ • d₂ ∈ W i at ht₂
        have hdiff : (t₁ - t₂) • d₂ ∈ W i := by
          have := (W i).sub_mem ht₁ ht₂
          simpa [sub_smul] using this
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · by_contra hne
          have hinv : d₂ ∈ W i := by
            have := (W i).smul_mem (t₁ - t₂)⁻¹ hdiff
            rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at this
          exact hd₂ hinv
        · by_cases hd2W : d₂ ∈ W i
          · exfalso
            have := (W i).sub_mem ht₁ ((W i).smul_mem t₁ hd2W)
            simp only [add_sub_cancel_right] at this
            exact hd₁ i hi' this
          · by_contra hne
            have hinv : d₂ ∈ W i := by
              have := (W i).smul_mem (t₁ - t₂)⁻¹ hdiff
              rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at this
            exact hd2W hinv
      have hfin : (⋃ i ∈ (insert a s : Finset ι), {t : ℝ | d₁ + t • d₂ ∈ W i}).Finite :=
        (insert a s).finite_toSet.biUnion fun i hi => (hsub i hi).finite
      obtain ⟨t, ht⟩ := Set.Infinite.exists_notMem_finset Set.infinite_univ hfin.toFinset
      refine ⟨d₁ + t • d₂, fun i hi hmem => ht.2 ?_⟩
      rw [Set.Finite.mem_toFinset]
      exact Set.mem_biUnion hi hmem

private lemma exists_mem_open_avoiding_subspaces {O : Set (Fin 4 → ℝ)}
    (hO : IsOpen O) {w₀ : Fin 4 → ℝ} (hw₀ : w₀ ∈ O)
    {ι : Type*} (s : Finset ι) (W : ι → Submodule ℝ (Fin 4 → ℝ))
    (hW : ∀ i ∈ s, W i ≠ ⊤) :
    ∃ w ∈ O, ∀ i ∈ s, w ∉ W i := by
  obtain ⟨d, hd⟩ := exists_not_mem_finset_subspace s W hW
  have hcont : Continuous (fun t : ℝ => w₀ + t • d) := by fun_prop
  have hmem0 : (0 : ℝ) ∈ (fun t : ℝ => w₀ + t • d) ⁻¹' O := by simpa using hw₀
  have hopen : IsOpen ((fun t : ℝ => w₀ + t • d) ⁻¹' O) := hO.preimage hcont
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen 0 hmem0
  have hsub : ∀ i ∈ s, ({t : ℝ | w₀ + t • d ∈ W i}).Subsingleton := by
    intro i hi t₁ ht₁ t₂ ht₂
    change w₀ + t₁ • d ∈ W i at ht₁
    change w₀ + t₂ • d ∈ W i at ht₂
    have hdiff : (t₁ - t₂) • d ∈ W i := by
      have := (W i).sub_mem ht₁ ht₂
      simpa [sub_smul] using this
    by_contra hne
    have hinv : d ∈ W i := by
      have := (W i).smul_mem (t₁ - t₂)⁻¹ hdiff
      rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at this
    exact hd i hi hinv
  have hfin : (⋃ i ∈ s, {t : ℝ | w₀ + t • d ∈ W i}).Finite :=
    s.finite_toSet.biUnion fun i hi => (hsub i hi).finite
  have hinf : (Set.Ioo (0 : ℝ) δ).Infinite := Set.Ioo_infinite hδ
  obtain ⟨t, ht_ioo, ht_not⟩ := hinf.exists_notMem_finset hfin.toFinset
  refine ⟨w₀ + t • d, ?_, fun i hi hmem => ht_not ?_⟩
  · apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_ioo.1]
    exact ht_ioo.2
  · rw [Set.Finite.mem_toFinset]
    exact Set.mem_biUnion hi hmem

private lemma span_three_ne_top (a b c : Fin 4 → ℝ) :
    Submodule.span ℝ ({a, b, c} : Set (Fin 4 → ℝ)) ≠ ⊤ := by
  intro htop
  have h1 : Module.finrank ℝ (Submodule.span ℝ ({a, b, c} : Set (Fin 4 → ℝ))) = 4 := by
    rw [htop, finrank_top, Module.finrank_fin_fun]
  have hcoe : (({a, b, c} : Finset (Fin 4 → ℝ)) : Set (Fin 4 → ℝ)) = {a, b, c} := by simp
  have h2 : Module.finrank ℝ (Submodule.span ℝ ({a, b, c} : Set (Fin 4 → ℝ))) ≤
      ({a, b, c} : Finset (Fin 4 → ℝ)).card := by
    rw [← hcoe]
    have hle := finrank_span_le_card (R := ℝ) (({a, b, c} : Finset (Fin 4 → ℝ)) : Set (Fin 4 → ℝ))
    simpa [Fintype.card_coe] using hle
  have h3 : ({a, b, c} : Finset (Fin 4 → ℝ)).card ≤ 3 := by
    calc ({a, b, c} : Finset (Fin 4 → ℝ)).card
        ≤ ({b, c} : Finset (Fin 4 → ℝ)).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({c} : Finset (Fin 4 → ℝ)).card + 1 + 1 := by
          have := Finset.card_insert_le b ({c} : Finset (Fin 4 → ℝ)); omega
      _ = 3 := by simp
  omega

private lemma dot_eq_of_mem_convexHull {V : Finset (Fin 4 → ℝ)} {u : Fin 4 → ℝ} {c : ℝ}
    (hV : ∀ v ∈ V, u ⬝ᵥ v = c) {y : Fin 4 → ℝ} (hy : y ∈ convexHull ℝ (V : Set (Fin 4 → ℝ))) :
    u ⬝ᵥ y = c := by
  rw [convexHull_eq] at hy
  rcases hy with ⟨ι, t, w, p, _, hw1, hp, rfl⟩
  rw [Finset.centerMass_eq_of_sum_1 t p hw1, dotProduct_sum]
  have : ∑ i ∈ t, u ⬝ᵥ (w i • p i) = ∑ i ∈ t, w i * c := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [dotProduct_smul, smul_eq_mul, hV (p i) (hp i hi)]
  rw [this, ← Finset.sum_mul, hw1, one_mul]

private lemma dot_le_of_mem_convexHull {V : Finset (Fin 4 → ℝ)} {u : Fin 4 → ℝ} {c : ℝ}
    (hV : ∀ v ∈ V, u ⬝ᵥ v ≤ c) {y : Fin 4 → ℝ} (hy : y ∈ convexHull ℝ (V : Set (Fin 4 → ℝ))) :
    u ⬝ᵥ y ≤ c := by
  rw [convexHull_eq] at hy
  rcases hy with ⟨ι, t, w, p, hw0, hw1, hp, rfl⟩
  rw [Finset.centerMass_eq_of_sum_1 t p hw1, dotProduct_sum]
  calc ∑ i ∈ t, u ⬝ᵥ (w i • p i)
      = ∑ i ∈ t, w i * (u ⬝ᵥ p i) := Finset.sum_congr rfl fun i _ => by rw [dotProduct_smul, smul_eq_mul]
    _ ≤ ∑ i ∈ t, w i * c := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hV (p i) (hp i hi)) (hw0 i hi)
    _ = c := by rw [← Finset.sum_mul, hw1, one_mul]

/-- If `y ∈ convexHull ℝ V` has `u ⬝ᵥ y = c` while `u ⬝ᵥ v ≤ c` on `V`, then `y` lies in
`convexHull ℝ (V.filter (fun v => u ⬝ᵥ v = c))`. -/
private lemma mem_convexHull_face_of_dot_eq {V : Finset (Fin 4 → ℝ)} {u : Fin 4 → ℝ} {c : ℝ}
    (hV : ∀ v ∈ V, u ⬝ᵥ v ≤ c) {y : Fin 4 → ℝ}
    (hy : y ∈ convexHull ℝ (V : Set (Fin 4 → ℝ))) (heq : u ⬝ᵥ y = c) :
    y ∈ convexHull ℝ ((V.filter (fun v => u ⬝ᵥ v = c) : Finset (Fin 4 → ℝ)) : Set (Fin 4 → ℝ)) := by
  classical
  rw [convexHull_eq] at hy
  rcases hy with ⟨ι, t, w, p, hw0, hw1, hp, rfl⟩
  have hsum_eq : ∑ i ∈ t, w i * (u ⬝ᵥ p i) = c := by
    rw [Finset.centerMass_eq_of_sum_1 t p hw1, dotProduct_sum] at heq
    rw [← heq]
    refine Finset.sum_congr rfl fun i _ => by rw [dotProduct_smul, smul_eq_mul]
  have hzero : ∀ i ∈ t, w i ≠ 0 → u ⬝ᵥ p i = c := by
    intro i hi hwi
    by_contra hne
    have hlt : u ⬝ᵥ p i < c := lt_of_le_of_ne (hV (p i) (hp i hi)) hne
    have hsum_lt : ∑ i' ∈ t, w i' * (u ⬝ᵥ p i') < ∑ i' ∈ t, w i' * c := by
      apply Finset.sum_lt_sum
      · intro i' hi'; exact mul_le_mul_of_nonneg_left (hV (p i') (hp i' hi')) (hw0 i' hi')
      · exact ⟨i, hi, mul_lt_mul_of_pos_left hlt (lt_of_le_of_ne (hw0 i hi) (Ne.symm hwi))⟩
    rw [← Finset.sum_mul, hw1, one_mul] at hsum_lt
    linarith
  rw [Finset.centerMass_eq_of_sum_1 t p hw1]
  let t' := t.filter (fun i => w i ≠ 0)
  have hsum' : ∑ i ∈ t, w i • p i = ∑ i ∈ t', w i • p i := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hni
    simp only [Finset.mem_filter, not_and, Decidable.not_not] at hni
    rw [hni hi, zero_smul]
  have hw1' : ∑ i ∈ t', w i = 1 := by
    rw [← hw1]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hni
    simp only [Finset.mem_filter, not_and, Decidable.not_not] at hni
    exact hni hi
  rw [hsum']
  refine (convex_convexHull ℝ _).sum_mem
    (fun i hi => hw0 i (Finset.mem_of_mem_filter i hi)) hw1' fun i hi => ?_
  apply subset_convexHull ℝ
  rw [Finset.mem_coe, Finset.mem_filter]
  exact ⟨hp i (Finset.mem_of_mem_filter i hi),
    hzero i (Finset.mem_of_mem_filter i hi) (Finset.mem_filter.mp hi).2⟩

private lemma isClosed_cone_of_finset {V : Finset (Fin 4 → ℝ)} {u : Fin 4 → ℝ}
    (hVne : V.Nonempty) (hV : ∀ v ∈ V, u ⬝ᵥ v = 1) :
    IsClosed {p : Fin 4 → ℝ | ∃ t : ℝ, 0 ≤ t ∧ ∃ y ∈ convexHull ℝ (V : Set (Fin 4 → ℝ)), p = t • y} := by
  let K : Set (Fin 4 → ℝ) := convexHull ℝ (V : Set (Fin 4 → ℝ))
  have hKcomp : IsCompact K := V.finite_toSet.isCompact_convexHull ℝ
  have hKclosed : IsClosed K := hKcomp.isClosed
  have hKbdd : Bornology.IsBounded K := hKcomp.isBounded
  obtain ⟨R, hR⟩ := hKbdd.subset_closedBall (0 : Fin 4 → ℝ)
  rw [← isSeqClosed_iff_isClosed]
  intro p_seq p hp_mem hp_lim
  choose t_seq ht_nonneg y_seq hy_mem hp_eq using hp_mem
  have ht_eq : ∀ n, t_seq n = u ⬝ᵥ p_seq n := by
    intro n
    rw [hp_eq n, dotProduct_smul, smul_eq_mul, dot_eq_of_mem_convexHull hV (hy_mem n), mul_one]
  have ht_lim : Filter.Tendsto t_seq Filter.atTop (nhds (u ⬝ᵥ p)) := by
    have hfn : t_seq = fun n => u ⬝ᵥ p_seq n := funext ht_eq
    rw [hfn]
    exact ((dot_continuous u).tendsto p).comp hp_lim
  have ht0 : 0 ≤ u ⬝ᵥ p := ge_of_tendsto ht_lim (Filter.Eventually.of_forall ht_nonneg)
  by_cases hup : u ⬝ᵥ p = 0
  · have hp0 : p = 0 := by
      have hnorm_lim : Filter.Tendsto (fun n => ‖p_seq n‖) Filter.atTop (nhds 0) := by
        apply squeeze_zero (g := fun n => t_seq n * R) (fun n => norm_nonneg _)
        · intro n
          rw [hp_eq n, norm_smul, Real.norm_of_nonneg (ht_nonneg n)]
          have hy_norm : ‖y_seq n‖ ≤ R := by
            have := hR (hy_mem n)
            rwa [Metric.mem_closedBall, dist_zero_right] at this
          exact mul_le_mul_of_nonneg_left hy_norm (ht_nonneg n)
        · have := ht_lim.mul_const R
          simpa [hup] using this
      have hnorm_p : Filter.Tendsto (fun n => ‖p_seq n‖) Filter.atTop (nhds ‖p‖) :=
        (continuous_norm.tendsto p).comp hp_lim
      have : ‖p‖ = 0 := tendsto_nhds_unique hnorm_p hnorm_lim
      exact norm_eq_zero.mp this
    rcases hVne with ⟨v₀, hv₀⟩
    exact ⟨0, le_rfl, v₀, subset_convexHull ℝ _ hv₀, by simp [hp0]⟩
  · have hup_pos : 0 < u ⬝ᵥ p := lt_of_le_of_ne ht0 (Ne.symm hup)
    have hinv_lim : Filter.Tendsto (fun n => (t_seq n)⁻¹ • p_seq n) Filter.atTop
        (nhds ((u ⬝ᵥ p)⁻¹ • p)) :=
      (ht_lim.inv₀ hup).smul hp_lim
    have hev_mem : ∀ᶠ n in Filter.atTop, (t_seq n)⁻¹ • p_seq n ∈ K := by
      have hev_pos : ∀ᶠ n in Filter.atTop, 0 < t_seq n :=
        ht_lim.eventually (Ioi_mem_nhds hup_pos)
      filter_upwards [hev_pos] with n hn
      rw [hp_eq n, inv_smul_smul₀ (ne_of_gt hn)]
      exact hy_mem n
    have hy_mem_p : (u ⬝ᵥ p)⁻¹ • p ∈ K := hKclosed.mem_of_tendsto hinv_lim hev_mem
    exact ⟨u ⬝ᵥ p, ht0, (u ⬝ᵥ p)⁻¹ • p, hy_mem_p, by rw [smul_inv_smul₀ hup]⟩

/-- Generic cone-covering completeness theorem for exposed faces of `conv(Γ)` in `Fin 4 → ℝ`. -/
private theorem cone_cover_exposed_face
    {C : Type*} [Fintype C] [DecidableEq C]
    (Γ : Finset (Fin 4 → ℝ))
    (verts : C → Finset (Fin 4 → ℝ))
    (func : C → Fin 4 → ℝ)
    (neighbors : C → Finset C)
    (hsub : ∀ c, verts c ⊆ Γ)
    (hVne : ∀ c, (verts c).Nonempty)
    (hfunc_eq : ∀ c, ∀ v ∈ verts c, func c ⬝ᵥ v = 1)
    (hfunc_lt : ∀ c, ∀ v ∈ Γ, v ∉ verts c → func c ⬝ᵥ v < 1)
    (hnonempty : ∃ c₀ : C, ∃ v₀ : Fin 4 → ℝ,
      0 < func c₀ ⬝ᵥ v₀ ∧ ∀ c' ∈ neighbors c₀, 0 < (func c₀ - func c') ⬝ᵥ v₀)
    (hsymm : ∀ c c', c' ∈ neighbors c → c ∈ neighbors c')
    (hHRep : ∀ c p, (0 < func c ⬝ᵥ p ∧ ∀ c' ∈ neighbors c, 0 ≤ (func c - func c') ⬝ᵥ p) →
      ∃ t : ℝ, 0 < t ∧ ∃ y ∈ convexHull ℝ (verts c : Set (Fin 4 → ℝ)), p = t • y)
    (hridge_inter : ∀ c, ∀ c₁ ∈ neighbors c, ∀ c₂ ∈ neighbors c, c₁ ≠ c₂ →
      (verts c ∩ verts c₁ ∩ verts c₂).card ≤ 2)
    (ρ : Fin 4 → ℝ) (hρ_le : ∀ v ∈ Γ, ρ ⬝ᵥ v ≤ 1)
    (hF_ne : (Γ.filter (fun v => ρ ⬝ᵥ v = 1)).Nonempty) :
    ∃ c : C, Γ.filter (fun v => ρ ⬝ᵥ v = 1) ⊆ verts c := by
  classical
  let cellCone (c : C) : Set (Fin 4 → ℝ) :=
    {p | ∃ t : ℝ, 0 ≤ t ∧ ∃ y ∈ convexHull ℝ (verts c : Set (Fin 4 → ℝ)), p = t • y}
  let U : Set (Fin 4 → ℝ) := ⋃ c : C, cellCone c
  have hU_closed : IsClosed U :=
    isClosed_iUnion_of_finite fun c => isClosed_cone_of_finset (hVne c) (hfunc_eq c)
  -- Helper: any p in cellCone c with p != 0 satisfies H-rep inequalities
  have hcone_to_hrep : ∀ c p, p ∈ cellCone c → p ≠ 0 →
      0 < func c ⬝ᵥ p ∧ ∀ c' ∈ neighbors c, 0 ≤ (func c - func c') ⬝ᵥ p := by
    rintro c p ⟨t, ht0, y, hy, rfl⟩ hpne
    have ht_pos : 0 < t := lt_of_le_of_ne ht0 (fun h => hpne (by simp [← h]))
    refine ⟨?_, fun c' _ => ?_⟩
    · rw [dotProduct_smul, smul_eq_mul, dot_eq_of_mem_convexHull (hfunc_eq c) hy, mul_one]; exact ht_pos
    · rw [sub_dotProduct, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        dot_eq_of_mem_convexHull (hfunc_eq c) hy, mul_one]
      have hle' : func c' ⬝ᵥ y ≤ 1 := by
        apply dot_le_of_mem_convexHull (V := verts c) _ hy
        intro v hv
        by_cases hv' : v ∈ verts c'
        · exact le_of_eq (hfunc_eq c' v hv')
        · exact le_of_lt (hfunc_lt c' v (hsub c hv) hv')
      nlinarith
  -- Step 1: Prove U = Set.univ
  have hU_univ : U = Set.univ := by
    by_contra hnot_univ
    have hUc_ne : Uᶜ.Nonempty := Set.nonempty_compl.mpr hnot_univ
    obtain ⟨w₀, hw₀⟩ := hUc_ne
    obtain ⟨c₀, v₀, hv₀_pos, hv₀_nb⟩ := hnonempty
    obtain ⟨w, hw_Uc, hw_avoid⟩ := exists_mem_open_avoiding_subspaces hU_closed.isOpen_compl hw₀
      (Γ ×ˢ Γ) (fun ab => Submodule.span ℝ ({v₀, ab.1, ab.2} : Set (Fin 4 → ℝ)))
      (fun ab _ => span_three_ne_top v₀ ab.1 ab.2)
    have hΓ_ne : Γ.Nonempty := hF_ne.mono (Finset.filter_subset _ _)
    let γ : ℝ → Fin 4 → ℝ := fun t => (1 - t) • v₀ + t • w
    have hγ_cont : Continuous γ := by fun_prop
    let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | γ t ∈ U}
    have hv₀_U : v₀ ∈ U := by
      have ⟨t, ht, y, hy, heq⟩ := hHRep c₀ v₀ ⟨hv₀_pos, fun c' hc' => le_of_lt (hv₀_nb c' hc')⟩
      exact Set.mem_iUnion.mpr ⟨c₀, ⟨t, le_of_lt ht, y, hy, heq⟩⟩
    have h0_S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, by simpa [γ] using hv₀_U⟩
    have hS_closed : IsClosed S := isClosed_Icc.inter (hU_closed.preimage hγ_cont)
    have hS_bdd : BddAbove S := ⟨1, fun t ht => ht.1.2⟩
    set tStar : ℝ := sSup S
    have htStar_mem : tStar ∈ S := hS_closed.csSup_mem ⟨0, h0_S⟩ hS_bdd
    have htStar_lt_one : tStar < 1 := by
      apply lt_of_le_of_ne htStar_mem.1.2
      intro h1
      have : γ 1 ∈ U := h1 ▸ htStar_mem.2
      have hγ1 : γ 1 = w := by simp [γ]
      exact hw_Uc (hγ1 ▸ this)
    -- Show 0 < tStar since γ(t) ∈ cellCone c₀ for small t > 0
    have htStar_pos : 0 < tStar := by
      let open0 : Set ℝ := {t | 0 < func c₀ ⬝ᵥ γ t} ∩
          ⋂ c' ∈ neighbors c₀, {t | 0 < (func c₀ - func c') ⬝ᵥ γ t}
      have hopen0 : IsOpen open0 := by
        refine (isOpen_lt continuous_const ((dot_continuous (func c₀)).comp hγ_cont)).inter ?_
        exact isOpen_biInter_finset fun c' _ =>
          isOpen_lt continuous_const ((dot_continuous (func c₀ - func c')).comp hγ_cont)
      have h0_open0 : (0 : ℝ) ∈ open0 := by
        refine ⟨by simpa [γ] using hv₀_pos, Set.mem_iInter₂.mpr fun c' hc' => ?_⟩
        simpa [γ] using hv₀_nb c' hc'
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen0 0 h0_open0
      let ε : ℝ := min (δ / 2) (1 / 2)
      have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
      have hε_open0 : ε ∈ open0 := hball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
      have hε_U : γ ε ∈ U := by
        have ⟨t, ht, y, hy, heq⟩ := hHRep c₀ (γ ε) ⟨hε_open0.1,
          fun c' hc' => le_of_lt (Set.mem_iInter₂.mp hε_open0.2 c' hc')⟩
        exact Set.mem_iUnion.mpr ⟨c₀, ⟨t, le_of_lt ht, y, hy, heq⟩⟩
      have hε_S : ε ∈ S := ⟨⟨le_of_lt hε_pos, le_trans (min_le_right _ _) (by norm_num)⟩, hε_U⟩
      exact lt_of_lt_of_le hε_pos (le_csSup hS_bdd hε_S)
    set p : Fin 4 → ℝ := γ tStar
    have hp_ne : p ≠ 0 := by
      intro hp0
      obtain ⟨a, ha⟩ := hΓ_ne
      apply hw_avoid (a, a) (Finset.mem_product.mpr ⟨ha, ha⟩)
      have hw_eq : w = (-((1 - tStar) / tStar)) • v₀ := by
        have ht0 : tStar ≠ 0 := ne_of_gt htStar_pos
        have h1 : (1 - tStar) • v₀ + tStar • w = 0 := hp0
        have h2 : tStar • w = (-(1 - tStar)) • v₀ := by
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h1
        calc w = tStar⁻¹ • (tStar • w) := (inv_smul_smul₀ ht0 w).symm
          _ = tStar⁻¹ • ((-(1 - tStar)) • v₀) := by rw [h2]
          _ = (-((1 - tStar) / tStar)) • v₀ := by rw [smul_smul]; congr 1; ring
      rw [hw_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    have hp_avoid2 : ∀ a ∈ Γ, ∀ b ∈ Γ, p ∉ Submodule.span ℝ ({a, b} : Set (Fin 4 → ℝ)) := by
      intro a ha b hb hp_span
      apply hw_avoid (a, b) (Finset.mem_product.mpr ⟨ha, hb⟩)
      have ht0 : tStar ≠ 0 := ne_of_gt htStar_pos
      have hw_eq : w = tStar⁻¹ • p + (-((1 - tStar) / tStar)) • v₀ := by
        have h1 : tStar • w = p - (1 - tStar) • v₀ := eq_sub_of_add_eq' rfl
        calc w = tStar⁻¹ • (tStar • w) := (inv_smul_smul₀ ht0 w).symm
          _ = tStar⁻¹ • (p - (1 - tStar) • v₀) := by rw [h1]
          _ = tStar⁻¹ • p + (-((1 - tStar) / tStar)) • v₀ := by
              rw [smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul]; congr 2; ring
      rw [hw_eq]
      apply Submodule.add_mem
      · apply Submodule.smul_mem
        exact Submodule.span_mono (by intro x hx; simp at hx ⊢; tauto) hp_span
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    -- Helper: if p ∈ cellCone c, at most one neighbor c' has (func c - func c') ⬝ᵥ p = 0
    have huniq_zero : ∀ c, p ∈ cellCone c →
        ∀ c₁ ∈ neighbors c, ∀ c₂ ∈ neighbors c,
        (func c - func c₁) ⬝ᵥ p = 0 → (func c - func c₂) ⬝ᵥ p = 0 → c₁ = c₂ := by
      intro c ⟨t, ht0, y, hy, hp_eq⟩ c₁ hc₁ c₂ hc₂ hz₁ hz₂
      by_contra hne
      have ht_pos : 0 < t := lt_of_le_of_ne ht0 (fun h => hp_ne (by simp [hp_eq, ← h]))
      have hle_c (c' : C) : ∀ v ∈ verts c, func c' ⬝ᵥ v ≤ 1 := fun v hv =>
        if hv' : v ∈ verts c' then le_of_eq (hfunc_eq c' v hv')
        else le_of_lt (hfunc_lt c' v (hsub c hv) hv')
      have heq_y (c' : C) (hz : (func c - func c') ⬝ᵥ p = 0) : func c' ⬝ᵥ y = 1 := by
        rw [hp_eq, sub_dotProduct, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          dot_eq_of_mem_convexHull (hfunc_eq c) hy, mul_one] at hz
        have : t * (1 - func c' ⬝ᵥ y) = 0 := by linarith
        linarith [(mul_eq_zero.mp this).resolve_left (ne_of_gt ht_pos)]
      have hfilt_eq (c' : C) : (verts c).filter (fun v => func c' ⬝ᵥ v = 1) = verts c ∩ verts c' := by
        ext v; simp only [Finset.mem_filter, Finset.mem_inter]
        constructor
        · rintro ⟨hv, hfv⟩
          refine ⟨hv, ?_⟩
          by_contra hnv
          linarith [hfunc_lt c' v (hsub c hv) hnv]
        · rintro ⟨hv, hv'⟩; exact ⟨hv, hfunc_eq c' v hv'⟩
      have hy1 : y ∈ convexHull ℝ ((verts c ∩ verts c₁ : Finset (Fin 4 → ℝ)) : Set (Fin 4 → ℝ)) := by
        rw [← hfilt_eq c₁]
        exact mem_convexHull_face_of_dot_eq (hle_c c₁) hy (heq_y c₁ hz₁)
      have hy12 : y ∈ convexHull ℝ ((verts c ∩ verts c₁ ∩ verts c₂ : Finset (Fin 4 → ℝ)) : Set (Fin 4 → ℝ)) := by
        have hle12 : ∀ v ∈ verts c ∩ verts c₁, func c₂ ⬝ᵥ v ≤ 1 :=
          fun v hv => hle_c c₂ v (Finset.mem_inter.mp hv).1
        have hfilt12 : (verts c ∩ verts c₁).filter (fun v => func c₂ ⬝ᵥ v = 1) =
            verts c ∩ verts c₁ ∩ verts c₂ := by
          ext v; simp only [Finset.mem_filter, Finset.mem_inter]
          constructor
          · rintro ⟨⟨hv, hv1⟩, hfv⟩
            refine ⟨⟨hv, hv1⟩, ?_⟩
            by_contra hnv
            linarith [hfunc_lt c₂ v (hsub c hv) hnv]
          · rintro ⟨⟨hv, hv1⟩, hv2⟩; exact ⟨⟨hv, hv1⟩, hfunc_eq c₂ v hv2⟩
        rw [← hfilt12]
        exact mem_convexHull_face_of_dot_eq hle12 hy1 (heq_y c₂ hz₂)
      set I := verts c ∩ verts c₁ ∩ verts c₂
      have hI_card : I.card ≤ 2 := hridge_inter c c₁ hc₁ c₂ hc₂ hne
      have hI_sub : I ⊆ Γ := fun v hv => hsub c (Finset.mem_inter.mp (Finset.mem_inter.mp hv).1).1
      have hy_span : y ∈ Submodule.span ℝ (I : Set (Fin 4 → ℝ)) :=
        convexHull_min Submodule.subset_span (Submodule.convex (Submodule.span ℝ (I : Set (Fin 4 → ℝ)))) hy12
      -- Since I.card ≤ 2, I ⊆ {a, b} for some a, b ∈ Γ
      have hex_ab : ∃ a ∈ Γ, ∃ b ∈ Γ, (I : Set (Fin 4 → ℝ)) ⊆ {a, b} := by
        by_cases hI0 : I = ∅
        · obtain ⟨a, ha⟩ := hΓ_ne
          exact ⟨a, ha, a, ha, by simp [hI0]⟩
        · obtain ⟨a, haI⟩ := Finset.nonempty_iff_ne_empty.mpr hI0
          by_cases hI1 : (I.erase a) = ∅
          · refine ⟨a, hI_sub haI, a, hI_sub haI, fun v hv => ?_⟩
            rw [Finset.mem_coe] at hv
            have hva : v = a := by
              by_contra hne_va
              have : v ∈ I.erase a := Finset.mem_erase.mpr ⟨hne_va, hv⟩
              rw [hI1] at this; exact Finset.notMem_empty v this
            simp [hva]
          · obtain ⟨b, hbI⟩ := Finset.nonempty_iff_ne_empty.mpr hI1
            have hb_mem : b ∈ I := Finset.mem_of_mem_erase hbI
            have hab_ne : b ≠ a := (Finset.mem_erase.mp hbI).1
            refine ⟨a, hI_sub haI, b, hI_sub hb_mem, fun v hv => ?_⟩
            rw [Finset.mem_coe] at hv
            by_contra hnotab
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnotab
            have h3 : ({v, a, b} : Finset (Fin 4 → ℝ)) ⊆ I := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> assumption
            have hcard3 : ({v, a, b} : Finset (Fin 4 → ℝ)).card = 3 := by
              simp [hnotab.1, hnotab.2, hab_ne.symm]
            have := Finset.card_le_card h3
            omega
      obtain ⟨a, ha, b, hb, hIab⟩ := hex_ab
      apply hp_avoid2 a ha b hb
      rw [hp_eq]
      exact Submodule.smul_mem _ t (Submodule.span_mono hIab hy_span)
    -- Now pick c with p ∈ cellCone c
    obtain ⟨c, hc_mem⟩ := Set.mem_iUnion.mp htStar_mem.2
    have ⟨hfc_pos, hfc_nb⟩ := hcone_to_hrep c p hc_mem hp_ne
    by_cases hex_zero : ∃ c' ∈ neighbors c, (func c - func c') ⬝ᵥ p = 0
    · obtain ⟨c', hc'_nb, hz'⟩ := hex_zero
      -- Show p ∈ cellCone c' as well
      have hc'_mem : p ∈ cellCone c' := by
        rcases hc_mem with ⟨t, ht0, y, hy, hp_eq⟩
        have hp_eq' : p = t • y := hp_eq
        have ht_pos : 0 < t := lt_of_le_of_ne ht0 (fun h => hp_ne (by rw [hp_eq', ← h, zero_smul]))
        have hle_c' : ∀ v ∈ verts c, func c' ⬝ᵥ v ≤ 1 := fun v hv =>
          if hv' : v ∈ verts c' then le_of_eq (hfunc_eq c' v hv')
          else le_of_lt (hfunc_lt c' v (hsub c hv) hv')
        have heq_y : func c' ⬝ᵥ y = 1 := by
          rw [hp_eq', sub_dotProduct, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
            dot_eq_of_mem_convexHull (hfunc_eq c) hy, mul_one] at hz'
          have : t * (1 - func c' ⬝ᵥ y) = 0 := by linarith
          linarith [(mul_eq_zero.mp this).resolve_left (ne_of_gt ht_pos)]
        have hy_face := mem_convexHull_face_of_dot_eq hle_c' hy heq_y
        have hsub' : ((verts c).filter (fun v => func c' ⬝ᵥ v = 1) : Set (Fin 4 → ℝ)) ⊆
            (verts c' : Set (Fin 4 → ℝ)) := by
          intro v hv
          rw [Finset.mem_coe, Finset.mem_filter] at hv
          rw [Finset.mem_coe]
          by_contra hnv
          linarith [hfunc_lt c' v (hsub c hv.1) hnv]
        exact ⟨t, ht0, y, convexHull_mono hsub' hy_face, hp_eq⟩
      have ⟨hfc'_pos, hfc'_nb⟩ := hcone_to_hrep c' p hc'_mem hp_ne
      have hc_nb' : c ∈ neighbors c' := hsymm c c' hc'_nb
      have hz_symm : (func c' - func c) ⬝ᵥ p = 0 := by
        rw [sub_dotProduct] at hz' ⊢; linarith
      -- Open neighborhood of tStar where all OTHER neighbor inequalities are strict
      let openN : Set ℝ :=
        {t | 0 < func c ⬝ᵥ γ t} ∩ {t | 0 < func c' ⬝ᵥ γ t} ∩
        (⋂ c'' ∈ (neighbors c).erase c', {t | 0 < (func c - func c'') ⬝ᵥ γ t}) ∩
        (⋂ d ∈ (neighbors c').erase c, {t | 0 < (func c' - func d) ⬝ᵥ γ t})
      have hopenN : IsOpen openN := by
        refine (((isOpen_lt continuous_const ((dot_continuous (func c)).comp hγ_cont)).inter
          (isOpen_lt continuous_const ((dot_continuous (func c')).comp hγ_cont))).inter ?_).inter ?_
        · exact isOpen_biInter_finset fun c'' _ =>
            isOpen_lt continuous_const ((dot_continuous (func c - func c'')).comp hγ_cont)
        · exact isOpen_biInter_finset fun d _ =>
            isOpen_lt continuous_const ((dot_continuous (func c' - func d)).comp hγ_cont)
      have htStar_openN : tStar ∈ openN := by
        refine ⟨⟨⟨hfc_pos, hfc'_pos⟩, Set.mem_iInter₂.mpr fun c'' hc'' => ?_⟩,
          Set.mem_iInter₂.mpr fun d hd => ?_⟩
        · have ⟨hne'', hmem''⟩ := Finset.mem_erase.mp hc''
          exact lt_of_le_of_ne (hfc_nb c'' hmem'') fun heq =>
            hne'' (huniq_zero c hc_mem c'' hmem'' c' hc'_nb heq.symm hz')
        · have ⟨hne_d, hmem_d⟩ := Finset.mem_erase.mp hd
          exact lt_of_le_of_ne (hfc'_nb d hmem_d) fun heq =>
            hne_d (huniq_zero c' hc'_mem d hmem_d c hc_nb' heq.symm hz_symm)
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopenN tStar htStar_openN
      let t1 : ℝ := tStar + min (δ / 2) ((1 - tStar) / 2)
      have ht1_gt : tStar < t1 := by
        dsimp [t1]; linarith [lt_min (show 0 < δ / 2 by linarith) (show 0 < (1 - tStar) / 2 by linarith)]
      have ht1_le : t1 ≤ 1 := by
        dsimp [t1]; linarith [min_le_right (δ / 2) ((1 - tStar) / 2)]
      have ht1_openN : t1 ∈ openN := hball (by
        rw [Metric.mem_ball, Real.dist_eq]
        have hsub_eq : t1 - tStar = min (δ / 2) ((1 - tStar) / 2) := by dsimp [t1]; ring
        rw [hsub_eq, abs_of_pos (lt_min (by linarith) (by linarith))]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
      have ht1_U : γ t1 ∈ U := by
        rcases le_total (func c' ⬝ᵥ γ t1) (func c ⬝ᵥ γ t1) with hle | hle
        · have ⟨t, ht, y, hy, heq⟩ := hHRep c (γ t1) ⟨ht1_openN.1.1.1, fun c'' hc'' => by
            by_cases hcc' : c'' = c'
            · subst hcc'; rw [sub_dotProduct]; linarith
            · exact le_of_lt (Set.mem_iInter₂.mp ht1_openN.1.2 c'' (Finset.mem_erase.mpr ⟨hcc', hc''⟩))⟩
          exact Set.mem_iUnion.mpr ⟨c, ⟨t, le_of_lt ht, y, hy, heq⟩⟩
        · have ⟨t, ht, y, hy, heq⟩ := hHRep c' (γ t1) ⟨ht1_openN.1.1.2, fun d hd => by
            by_cases hdc : d = c
            · subst hdc; rw [sub_dotProduct]; linarith
            · exact le_of_lt (Set.mem_iInter₂.mp ht1_openN.2 d (Finset.mem_erase.mpr ⟨hdc, hd⟩))⟩
          exact Set.mem_iUnion.mpr ⟨c', ⟨t, le_of_lt ht, y, hy, heq⟩⟩
      have ht1_S : t1 ∈ S := ⟨⟨by linarith, ht1_le⟩, ht1_U⟩
      exact not_lt_of_ge (le_csSup hS_bdd ht1_S) ht1_gt
    · -- No neighbor vanishes: p is strictly interior to cellCone c!
      push Not at hex_zero
      let openN : Set ℝ :=
        {t | 0 < func c ⬝ᵥ γ t} ∩ ⋂ c' ∈ neighbors c, {t | 0 < (func c - func c') ⬝ᵥ γ t}
      have hopenN : IsOpen openN :=
        (isOpen_lt continuous_const ((dot_continuous (func c)).comp hγ_cont)).inter
          (isOpen_biInter_finset fun c' _ =>
            isOpen_lt continuous_const ((dot_continuous (func c - func c')).comp hγ_cont))
      have htStar_openN : tStar ∈ openN :=
        ⟨hfc_pos, Set.mem_iInter₂.mpr fun c' hc' =>
          lt_of_le_of_ne (hfc_nb c' hc') (Ne.symm (hex_zero c' hc'))⟩
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopenN tStar htStar_openN
      let t1 : ℝ := tStar + min (δ / 2) ((1 - tStar) / 2)
      have ht1_gt : tStar < t1 := by
        dsimp [t1]; linarith [lt_min (show 0 < δ / 2 by linarith) (show 0 < (1 - tStar) / 2 by linarith)]
      have ht1_le : t1 ≤ 1 := by
        dsimp [t1]; linarith [min_le_right (δ / 2) ((1 - tStar) / 2)]
      have ht1_openN : t1 ∈ openN := hball (by
        rw [Metric.mem_ball, Real.dist_eq]
        have hsub_eq : t1 - tStar = min (δ / 2) ((1 - tStar) / 2) := by dsimp [t1]; ring
        rw [hsub_eq, abs_of_pos (lt_min (by linarith) (by linarith))]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
      have ht1_U : γ t1 ∈ U := by
        have ⟨t, ht, y, hy, heq⟩ := hHRep c (γ t1) ⟨ht1_openN.1,
          fun c' hc' => le_of_lt (Set.mem_iInter₂.mp ht1_openN.2 c' hc')⟩
        exact Set.mem_iUnion.mpr ⟨c, ⟨t, le_of_lt ht, y, hy, heq⟩⟩
      have ht1_S : t1 ∈ S := ⟨⟨by linarith, ht1_le⟩, ht1_U⟩
      exact not_lt_of_ge (le_csSup hS_bdd ht1_S) ht1_gt
  -- Step 2: Apply U = Set.univ to barycenter of F
  set F := Γ.filter (fun v => ρ ⬝ᵥ v = 1)
  have hF_pos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hF_ne.card_pos
  let b : Fin 4 → ℝ := ((F.card : ℝ)⁻¹) • ∑ v ∈ F, v
  have hb_mem : b ∈ U := hU_univ ▸ Set.mem_univ b
  obtain ⟨c, t, ht0, y, hy, hb_eq⟩ := Set.mem_iUnion.mp hb_mem
  have hρb : ρ ⬝ᵥ b = 1 := by
    dsimp [b]
    rw [dotProduct_smul, smul_eq_mul, dotProduct_sum]
    have hsum : ∑ v ∈ F, ρ ⬝ᵥ v = (F.card : ℝ) := by
      calc ∑ v ∈ F, ρ ⬝ᵥ v = ∑ _v ∈ F, (1 : ℝ) :=
            Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2
        _ = (F.card : ℝ) := by simp
    rw [hsum, inv_mul_cancel₀ (ne_of_gt hF_pos)]
  have hρy : ρ ⬝ᵥ y ≤ 1 :=
    dot_le_of_mem_convexHull (fun v hv => hρ_le v (hsub c hv)) hy
  have ht_ge_one : 1 ≤ t := by
    have h1 : 1 = t * (ρ ⬝ᵥ y) := by
      rw [← hρb, hb_eq, dotProduct_smul, smul_eq_mul]
    nlinarith
  refine ⟨c, fun v hv => ?_⟩
  by_contra hnv
  have hfc_b : func c ⬝ᵥ b = t := by
    rw [hb_eq, dotProduct_smul, smul_eq_mul, dot_eq_of_mem_convexHull (hfunc_eq c) hy, mul_one]
  have hsum_lt : ∑ v' ∈ F, func c ⬝ᵥ v' < ∑ _v' ∈ F, (1 : ℝ) := by
    apply Finset.sum_lt_sum
    · intro v' hv'
      have hv'Γ := (Finset.mem_filter.mp hv').1
      by_cases hvc : v' ∈ verts c
      · exact le_of_eq (hfunc_eq c v' hvc)
      · exact le_of_lt (hfunc_lt c v' hv'Γ hvc)
    · exact ⟨v, hv, hfunc_lt c v (Finset.mem_filter.mp hv).1 hnv⟩
  have hfc_b_lt : func c ⬝ᵥ b < 1 := by
    dsimp [b]
    rw [dotProduct_smul, smul_eq_mul, dotProduct_sum]
    have hcard : ∑ _v' ∈ F, (1 : ℝ) = (F.card : ℝ) := by simp
    rw [hcard] at hsum_lt
    calc (F.card : ℝ)⁻¹ * ∑ v' ∈ F, func c ⬝ᵥ v'
        < (F.card : ℝ)⁻¹ * (F.card : ℝ) := mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hF_pos)
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hF_pos)
  linarith

/-! ### Part B: Purely Algebraic 2D Cyclic Polygon H-Rep Sector Lemma -/

private def cross2 (a b : ℝ × ℝ) : ℝ := a.1 * b.2 - a.2 * b.1

private lemma cross2_add_left (a b c : ℝ × ℝ) :
    cross2 (a.1 + b.1, a.2 + b.2) c = cross2 a c + cross2 b c := by
  unfold cross2; ring

private lemma cross2_sum_left {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ) (z : ℝ × ℝ) :
    cross2 (∑ i ∈ s, (f i).1, ∑ i ∈ s, (f i).2) z = ∑ i ∈ s, cross2 (f i) z := by
  unfold cross2
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]

/-- Purely algebraic 2D polygon H-rep lemma:
if `w : Fin K → ℝ × ℝ` (`K ≥ 3`) satisfies `∑ w_k = (0, 0)` and `cross2 (w k) (w (k+1)) > 0`
for all `k`, and `z : ℝ × ℝ` satisfies `L k z ≥ 0` where each linear functional `L k` equals
`0` on `w k` and `w (k+1)` and is `> 0` at `(0, 0)` (i.e. `f k z ≤ c k` with `f k (w k) = f k (w (k+1)) = c k > 0`),
then `z ∈ convexHull ℝ (Set.range w)`. -/
private lemma mem_convexHull_cyclic2D {K : ℕ} (hK : 3 ≤ K) (w : Fin K → ℝ × ℝ)
    (hsum1 : ∑ k : Fin K, (w k).1 = 0) (hsum2 : ∑ k : Fin K, (w k).2 = 0)
    (hcross : ∀ k : Fin K, 0 < cross2 (w k) (w ⟨(k.val + 1) % K, Nat.mod_lt _ (by omega)⟩))
    (z : ℝ × ℝ)
    (hineq : ∀ k : Fin K,
      ∃ (f : ℝ × ℝ → ℝ) (c : ℝ), 0 < c ∧
        (∀ a b : ℝ, ∀ u v : ℝ × ℝ, f (a * u.1 + b * v.1, a * u.2 + b * v.2) = a * f u + b * f v) ∧
        f (w k) = c ∧ f (w ⟨(k.val + 1) % K, Nat.mod_lt _ (by omega)⟩) = c ∧ f z ≤ c) :
    z ∈ convexHull ℝ (Set.range w) := by
  have h0_mem : ((0 : ℝ), (0 : ℝ)) ∈ convexHull ℝ (Set.range w) := by
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum_w : ∑ k : Fin K, ((K : ℝ)⁻¹) • w k = ((0 : ℝ), (0 : ℝ)) := by
      apply Prod.ext
      · rw [Prod.fst_sum]
        simp only [Prod.smul_fst, smul_eq_mul, ← Finset.mul_sum, hsum1, mul_zero]
      · rw [Prod.snd_sum]
        simp only [Prod.smul_snd, smul_eq_mul, ← Finset.mul_sum, hsum2, mul_zero]
    rw [← hsum_w]
    exact (convex_convexHull ℝ _).sum_mem (fun _ _ => inv_nonneg.mpr (le_of_lt hKpos))
      (by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hKpos)])
      (fun k _ => subset_convexHull ℝ _ ⟨k, rfl⟩)
  by_cases hall0 : ∀ k : Fin K, cross2 (w k) z = 0
  · -- z = 0 since w 0 and w 1 have cross2 > 0
    let k0 : Fin K := ⟨0, by omega⟩
    let k1 : Fin K := ⟨1 % K, Nat.mod_lt _ (by omega)⟩
    have hc01 : 0 < cross2 (w k0) (w k1) := hcross k0
    have h1 := hall0 k0
    have h2 := hall0 k1
    unfold cross2 at hc01 h1 h2
    have hz1 : z.1 = 0 := by
      have : z.1 * ((w k0).1 * (w k1).2 - (w k0).2 * (w k1).1) = 0 := by
        linear_combination (w k1).1 * h1 - (w k0).1 * h2
      exact (mul_eq_zero.mp this).resolve_right (ne_of_gt hc01)
    have hz2 : z.2 = 0 := by
      have : z.2 * ((w k0).1 * (w k1).2 - (w k0).2 * (w k1).1) = 0 := by
        linear_combination (w k1).2 * h1 - (w k0).2 * h2
      exact (mul_eq_zero.mp this).resolve_right (ne_of_gt hc01)
    have hz0 : z = (0, 0) := Prod.ext hz1 hz2
    rw [hz0]; exact h0_mem
  · -- Find k with cross2 (w k) z > 0 and cross2 (w (k+1)) z ≤ 0
    have hsum_cross : ∑ k : Fin K, cross2 (w k) z = 0 := by
      rw [← cross2_sum_left, hsum1, hsum2]; simp [cross2]
    have hex_pos : ∃ k₀ : Fin K, 0 < cross2 (w k₀) z := by
      by_contra hle
      push Not at hle
      obtain ⟨k, hk⟩ : ∃ k, cross2 (w k) z ≠ 0 := by push Not at hall0; exact hall0
      have hlt : cross2 (w k) z < 0 := lt_of_le_of_ne (hle k) hk
      have hsum_lt : ∑ i : Fin K, cross2 (w i) z < ∑ _i : Fin K, (0 : ℝ) :=
        Finset.sum_lt_sum (fun i _ => hle i) ⟨k, Finset.mem_univ k, hlt⟩
      simp at hsum_lt; linarith
    have hex_nonpos : ∃ k₁ : Fin K, cross2 (w k₁) z ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have hsum_gt : ∑ _i : Fin K, (0 : ℝ) < ∑ i : Fin K, cross2 (w i) z :=
        Finset.sum_lt_sum (fun i _ => le_of_lt (hpos i)) ⟨⟨0, by omega⟩, Finset.mem_univ _, hpos _⟩
      simp at hsum_gt; linarith
    obtain ⟨k₀, hk₀⟩ := hex_pos
    obtain ⟨k₁, hk₁⟩ := hex_nonpos
    -- Walk forward from k₀ to find the first step dropping to ≤ 0
    have hex_step : ∃ k : Fin K, 0 < cross2 (w k) z ∧
        cross2 (w ⟨(k.val + 1) % K, Nat.mod_lt _ (by omega)⟩) z ≤ 0 := by
      let idx (m : ℕ) : Fin K := ⟨(k₀.val + m) % K, Nat.mod_lt _ (by omega)⟩
      have hstart : 0 < cross2 (w (idx 0)) z := by
        simpa [idx, Nat.mod_eq_of_lt k₀.isLt] using hk₀
      let d : ℕ := (k₁.val + K - k₀.val) % K
      have hend : cross2 (w (idx d)) z ≤ 0 := by
        have hd : (k₀.val + d) % K = k₁.val := by
          dsimp [d]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : k₀.val + (k₁.val + K - k₀.val) = k₁.val + K := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k₁.isLt]
        have hidx : idx d = k₁ := Fin.ext hd
        rw [hidx]; exact hk₁
      -- By induction on d, find m < d with idx m > 0 and idx (m + 1) ≤ 0
      suffices h : ∀ n : ℕ, cross2 (w (idx n)) z ≤ 0 →
          ∃ m, 0 < cross2 (w (idx m)) z ∧ cross2 (w (idx (m + 1))) z ≤ 0 by
        obtain ⟨m, hm1, hm2⟩ := h d hend
        refine ⟨idx m, hm1, ?_⟩
        have hsucc : (⟨((idx m).val + 1) % K, Nat.mod_lt _ (by omega)⟩ : Fin K) = idx (m + 1) := by
          apply Fin.ext; dsimp [idx]; rw [Nat.mod_add_mod, add_assoc]
        rwa [hsucc]
      intro n
      induction n with
      | zero => intro h0; linarith
      | succ n ih =>
        intro hn1
        by_cases hn : cross2 (w (idx n)) z ≤ 0
        · exact ih hn
        · exact ⟨n, lt_of_not_ge hn, hn1⟩
    obtain ⟨k, hk_pos, hk_nonpos⟩ := hex_step
    let k' : Fin K := ⟨(k.val + 1) % K, Nat.mod_lt _ (by omega)⟩
    have hD_pos : 0 < cross2 (w k) (w k') := hcross k
    let α : ℝ := (-cross2 (w k') z) / cross2 (w k) (w k')
    let β : ℝ := cross2 (w k) z / cross2 (w k) (w k')
    have hα : 0 ≤ α := div_nonneg (by linarith) (le_of_lt hD_pos)
    have hβ : 0 ≤ β := div_nonneg (le_of_lt hk_pos) (le_of_lt hD_pos)
    have hz_eq : z = (α * (w k).1 + β * (w k').1, α * (w k).2 + β * (w k').2) := by
      have hDne : cross2 (w k) (w k') ≠ 0 := ne_of_gt hD_pos
      apply Prod.ext
      · dsimp [α, β]; field_simp [hDne]; dsimp [cross2]; ring
      · dsimp [α, β]; field_simp [hDne]; dsimp [cross2]; ring
    obtain ⟨f, c, hc_pos, hf_lin, hfk, hfk', hfz⟩ := hineq k
    have hαβ : α + β ≤ 1 := by
      have h1 : f z = (α + β) * c := by
        rw [hz_eq, hf_lin, hfk, hfk']; ring
      nlinarith
    have hz_conv : z = α • w k + β • w k' + (1 - α - β) • ((0 : ℝ), (0 : ℝ)) := by
      rw [hz_eq]; apply Prod.ext <;> simp [Prod.smul_mk]
    rw [hz_conv]
    have hconv := convex_convexHull ℝ (Set.range w)
    have hw_k : w k ∈ convexHull ℝ (Set.range w) := subset_convexHull ℝ _ ⟨k, rfl⟩
    have hw_k' : w k' ∈ convexHull ℝ (Set.range w) := subset_convexHull ℝ _ ⟨k', rfl⟩
    by_cases hsum0 : α + β = 0
    · have ha0 : α = 0 := by linarith
      have hb0 : β = 0 := by linarith
      simp [ha0, hb0, h0_mem]
    · have hsum_pos : 0 < α + β := lt_of_le_of_ne (by linarith) (Ne.symm hsum0)
      let m : ℝ × ℝ := (α / (α + β)) • w k + (β / (α + β)) • w k'
      have hm_mem : m ∈ convexHull ℝ (Set.range w) :=
        hconv hw_k hw_k' (div_nonneg hα (le_of_lt hsum_pos)) (div_nonneg hβ (le_of_lt hsum_pos))
          (by field_simp [ne_of_gt hsum_pos])
      have heq_m : α • w k + β • w k' + (1 - α - β) • ((0 : ℝ), (0 : ℝ)) =
          (α + β) • m + (1 - (α + β)) • ((0 : ℝ), (0 : ℝ)) := by
        dsimp [m]
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ (ne_of_gt hsum_pos),
          mul_div_cancel₀ _ (ne_of_gt hsum_pos), show 1 - α - β = 1 - (α + β) by ring]
      rw [heq_m]
      exact hconv hm_mem h0_mem (le_of_lt hsum_pos) (by linarith) (by ring)

/-- If `0 < |θ| < 2π`, then `cos θ < 1`. -/
private lemma cos_lt_one_of_pos_of_lt_two_pi {θ : ℝ} (h0 : 0 < |θ|) (h2 : |θ| < 2 * Real.pi) :
    Real.cos θ < 1 := by
  have hcos_abs : Real.cos θ = Real.cos |θ| := by
    rcases le_or_gt 0 θ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, Real.cos_neg]
  rw [hcos_abs, ← Real.cos_zero]
  by_cases hpi : |θ| ≤ Real.pi
  · exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hpi h0
  · have hsub : Real.cos |θ| = Real.cos (2 * Real.pi - |θ|) := by
      rw [Real.cos_two_pi_sub]
    rw [hsub]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by linarith)

/-- If `(cos α, sin α) = (cos β, sin β)` and `|α - β| < 2π`, then `α = β`. -/
private lemma eq_of_cos_sin_eq_of_abs_sub_lt {α β : ℝ}
    (hc : Real.cos α = Real.cos β) (hs : Real.sin α = Real.sin β)
    (hlt : |α - β| < 2 * Real.pi) : α = β := by
  by_contra hne
  have hpos : 0 < |α - β| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have h1 : Real.cos (α - β) = 1 := by
    rw [Real.cos_sub, hc, hs]; nlinarith [Real.sin_sq_add_cos_sq β]
  linarith [cos_lt_one_of_pos_of_lt_two_pi hpos hlt]

private lemma toPt_ne_of_k_ne {q ν : ℕ} (hq : 3 ≤ q) {k₁ s₁ k₂ s₂ : ℤ}
    (hne : k₁ % (q : ℤ) ≠ k₂ % (q : ℤ)) : toPt q ν k₁ s₁ ≠ toPt q ν k₂ s₂ := by
  intro heq
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hqZ : (0 : ℤ) < (q : ℤ) := by omega
  let r₁ := k₁ % (q : ℤ)
  let r₂ := k₂ % (q : ℤ)
  have hpt1 : toPt q ν r₁ s₁ = toPt q ν k₁ s₁ := by
    have hk : k₁ = r₁ + (k₁ / (q : ℤ)) * (q : ℤ) := by
      have := Int.mul_ediv_add_emod k₁ (q : ℤ); dsimp [r₁]; linarith
    conv_rhs => rw [hk]
    exact (toPt_add_q q ν (by omega) r₁ s₁ _).symm
  have hpt2 : toPt q ν r₂ s₂ = toPt q ν k₂ s₂ := by
    have hk : k₂ = r₂ + (k₂ / (q : ℤ)) * (q : ℤ) := by
      have := Int.mul_ediv_add_emod k₂ (q : ℤ); dsimp [r₂]; linarith
    conv_rhs => rw [hk]
    exact (toPt_add_q q ν (by omega) r₂ s₂ _).symm
  rw [← hpt1, ← hpt2] at heq
  have hc : Real.cos (2 * Real.pi * (r₁ : ℝ) / (q : ℝ)) = Real.cos (2 * Real.pi * (r₂ : ℝ) / (q : ℝ)) :=
    congrFun heq 0
  have hs : Real.sin (2 * Real.pi * (r₁ : ℝ) / (q : ℝ)) = Real.sin (2 * Real.pi * (r₂ : ℝ) / (q : ℝ)) :=
    congrFun heq 1
  have hr1_0 : 0 ≤ r₁ := Int.emod_nonneg k₁ (by omega)
  have hr1_q : r₁ < (q : ℤ) := Int.emod_lt_of_pos k₁ hqZ
  have hr2_0 : 0 ≤ r₂ := Int.emod_nonneg k₂ (by omega)
  have hr2_q : r₂ < (q : ℤ) := Int.emod_lt_of_pos k₂ hqZ
  have hlt : |2 * Real.pi * (r₁ : ℝ) / (q : ℝ) - 2 * Real.pi * (r₂ : ℝ) / (q : ℝ)| < 2 * Real.pi := by
    have hdiff : 2 * Real.pi * (r₁ : ℝ) / (q : ℝ) - 2 * Real.pi * (r₂ : ℝ) / (q : ℝ) =
        2 * Real.pi * ((r₁ : ℝ) - (r₂ : ℝ)) / (q : ℝ) := by ring
    rw [hdiff, abs_lt]
    have h1 : (0 : ℝ) ≤ r₁ := by exact_mod_cast hr1_0
    have h2 : (r₁ : ℝ) < q := by exact_mod_cast hr1_q
    have h3 : (0 : ℝ) ≤ r₂ := by exact_mod_cast hr2_0
    have h4 : (r₂ : ℝ) < q := by exact_mod_cast hr2_q
    constructor
    · rw [lt_div_iff₀ hq0]; nlinarith [Real.pi_pos]
    · rw [div_lt_iff₀ hq0]; nlinarith [Real.pi_pos]
  have heq_ang := eq_of_cos_sin_eq_of_abs_sub_lt hc hs hlt
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have hr_eq : (r₁ : ℝ) = (r₂ : ℝ) := by
    have h' := heq_ang
    field_simp [ne_of_gt hq0, hpi] at h'
    exact h'
  exact hne (by exact_mod_cast hr_eq)

private lemma toPt_ne_of_s_ne {q ν : ℕ} (hq : 3 ≤ q) (hν : 3 ≤ ν) {k₁ s₁ k₂ s₂ : ℤ}
    (hne : s₁ ≠ s₂) (hlt : |s₁ - s₂| < (q : ℤ) * (ν : ℤ)) :
    toPt q ν k₁ s₁ ≠ toPt q ν k₂ s₂ := by
  intro heq
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hν0 : (0 : ℝ) < ν := Nat.cast_pos.mpr (by omega)
  have hc : Real.cos (2 * Real.pi * (s₁ : ℝ) / ((q : ℝ) * (ν : ℝ))) =
      Real.cos (2 * Real.pi * (s₂ : ℝ) / ((q : ℝ) * (ν : ℝ))) := congrFun heq 2
  have hs : Real.sin (2 * Real.pi * (s₁ : ℝ) / ((q : ℝ) * (ν : ℝ))) =
      Real.sin (2 * Real.pi * (s₂ : ℝ) / ((q : ℝ) * (ν : ℝ))) := congrFun heq 3
  have hlt_ang : |2 * Real.pi * (s₁ : ℝ) / ((q : ℝ) * (ν : ℝ)) -
      2 * Real.pi * (s₂ : ℝ) / ((q : ℝ) * (ν : ℝ))| < 2 * Real.pi := by
    have hdiff : 2 * Real.pi * (s₁ : ℝ) / ((q : ℝ) * (ν : ℝ)) -
        2 * Real.pi * (s₂ : ℝ) / ((q : ℝ) * (ν : ℝ)) =
        2 * Real.pi * ((s₁ : ℝ) - (s₂ : ℝ)) / ((q : ℝ) * (ν : ℝ)) := by ring
    rw [hdiff, abs_lt]
    have habs : |(s₁ : ℝ) - (s₂ : ℝ)| < (q : ℝ) * (ν : ℝ) := by exact_mod_cast hlt
    rw [abs_lt] at habs
    constructor
    · rw [lt_div_iff₀ (mul_pos hq0 hν0)]; nlinarith [Real.pi_pos]
    · rw [div_lt_iff₀ (mul_pos hq0 hν0)]; nlinarith [Real.pi_pos]
  have heq_ang := eq_of_cos_sin_eq_of_abs_sub_lt hc hs hlt_ang
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have hs_eq : (s₁ : ℝ) = (s₂ : ℝ) := by
    have h' := heq_ang
    field_simp [ne_of_gt hq0, ne_of_gt hν0, hpi] at h'
    exact h'
  exact hne (by exact_mod_cast hs_eq)

private lemma gammaPt_injective {q ν p : ℕ} (hq : 3 ≤ q) (hν : 3 ≤ ν) :
    Function.Injective (gammaPt q ν p) := by
  intro x y hxy
  have hk_eq : x.1 = y.1 := by
    by_contra hne
    apply toPt_ne_of_k_ne hq (k₁ := (x.1.val : ℤ)) (k₂ := (y.1.val : ℤ))
      (s₁ := (x.1.val : ℤ) * (p : ℤ) + (x.2.val : ℤ) * (q : ℤ))
      (s₂ := (y.1.val : ℤ) * (p : ℤ) + (y.2.val : ℤ) * (q : ℤ)) _ hxy
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)]
    exact fun h => hne (Fin.ext (by omega))
  have hr_eq : x.2 = y.2 := by
    by_contra hne
    have hs_ne : (x.1.val : ℤ) * (p : ℤ) + (x.2.val : ℤ) * (q : ℤ) ≠
        (y.1.val : ℤ) * (p : ℤ) + (y.2.val : ℤ) * (q : ℤ) := by
      rw [hk_eq]
      intro h
      have : (x.2.val : ℤ) * (q : ℤ) = (y.2.val : ℤ) * (q : ℤ) := by linarith
      have : (x.2.val : ℤ) = (y.2.val : ℤ) := mul_right_cancel₀ (by omega) this
      exact hne (Fin.ext (by omega))
    have hs_lt : |((x.1.val : ℤ) * (p : ℤ) + (x.2.val : ℤ) * (q : ℤ)) -
        ((y.1.val : ℤ) * (p : ℤ) + (y.2.val : ℤ) * (q : ℤ))| < (q : ℤ) * (ν : ℤ) := by
      rw [hk_eq]
      have hsub : ((y.1.val : ℤ) * (p : ℤ) + (x.2.val : ℤ) * (q : ℤ)) -
          ((y.1.val : ℤ) * (p : ℤ) + (y.2.val : ℤ) * (q : ℤ)) =
          ((x.2.val : ℤ) - (y.2.val : ℤ)) * (q : ℤ) := by ring
      rw [hsub, abs_lt]
      have hx2 := x.2.isLt
      have hy2 := y.2.isLt
      constructor <;> nlinarith
    exact toPt_ne_of_s_ne hq hν hs_ne hs_lt hxy
  exact Prod.ext hk_eq hr_eq

/-- Canonical encoder from `(k, s) : ℤ × ℤ` (with `q ∣ s - k * p`) to `Fin q × Fin ν`. -/
private def encodeIdx (q ν p : ℕ) (hq : 0 < q) (hν : 0 < ν) (k s : ℤ) : Fin q × Fin ν :=
  let k' : ℤ := k % (q : ℤ)
  let r' : ℤ := ((s - k' * (p : ℤ)) / (q : ℤ)) % (ν : ℤ)
  (⟨k'.toNat, by
      have h1 : 0 ≤ k' := Int.emod_nonneg k (by omega)
      have h2 : k' < (q : ℤ) := Int.emod_lt_of_pos k (by omega)
      omega⟩,
   ⟨r'.toNat, by
      have h1 : 0 ≤ r' := Int.emod_nonneg _ (by omega)
      have h2 : r' < (ν : ℤ) := Int.emod_lt_of_pos _ (by omega)
      omega⟩)

private lemma gammaPt_encodeIdx {q ν p : ℕ} (hq : 0 < q) (hν : 0 < ν) {k s : ℤ}
    (hdvd : (q : ℤ) ∣ s - k * (p : ℤ)) :
    gammaPt q ν p (encodeIdx q ν p hq hν k s) = toPt q ν k s := by
  unfold gammaPt encodeIdx
  simp only
  set k' : ℤ := k % (q : ℤ)
  have hk'_nn : 0 ≤ k' := Int.emod_nonneg k (by omega)
  have hk'_cast : ((k'.toNat : ℕ) : ℤ) = k' := Int.toNat_of_nonneg hk'_nn
  set m : ℤ := (s - k' * (p : ℤ)) / (q : ℤ)
  set r' : ℤ := m % (ν : ℤ)
  have hr'_nn : 0 ≤ r' := Int.emod_nonneg m (by omega)
  have hr'_cast : ((r'.toNat : ℕ) : ℤ) = r' := Int.toNat_of_nonneg hr'_nn
  rw [hk'_cast, hr'_cast]
  have hk_eq : k = k' + (k / (q : ℤ)) * (q : ℤ) := by
    have := Int.mul_ediv_add_emod k (q : ℤ); dsimp [k']; linarith
  have hdvd' : (q : ℤ) ∣ s - k' * (p : ℤ) := by
    rcases hdvd with ⟨t, ht⟩
    refine ⟨t + (k / (q : ℤ)) * (p : ℤ), ?_⟩
    linear_combination ht + (p : ℤ) * hk_eq
  have hm_eq : s - k' * (p : ℤ) = (q : ℤ) * m := (Int.mul_ediv_cancel' hdvd').symm
  have hs_eq : s = (k' * (p : ℤ) + r' * (q : ℤ)) + (m / (ν : ℤ)) * ((q : ℤ) * (ν : ℤ)) := by
    have hm_div := Int.mul_ediv_add_emod m (ν : ℤ)
    have hr'_def : (ν : ℤ) * (m / (ν : ℤ)) + r' = m := hm_div
    linear_combination hm_eq - (q : ℤ) * hr'_def
  conv_rhs => rw [hk_eq, hs_eq]
  rw [toPt_add_q q ν hq, toPt_add_qν q ν hq hν]

/-- Group shift on `Fin q × Fin ν` by lattice vector `(dk, ds)`. -/
private def gAdd {q ν : ℕ} (p : ℕ) (hq : 0 < q) (hν : 0 < ν) (x : Fin q × Fin ν) (dk ds : ℤ) :
    Fin q × Fin ν :=
  encodeIdx q ν p hq hν ((x.1.val : ℤ) + dk)
    ((x.1.val : ℤ) * (p : ℤ) + (x.2.val : ℤ) * (q : ℤ) + ds)

private lemma gammaPt_gAdd {q ν : ℕ} (p : ℕ) (hq : 0 < q) (hν : 0 < ν) (x : Fin q × Fin ν)
    {dk ds : ℤ} (hdvd : (q : ℤ) ∣ ds - dk * (p : ℤ)) :
    gammaPt q ν p (gAdd p hq hν x dk ds) =
      toPt q ν ((x.1.val : ℤ) + dk) ((x.1.val : ℤ) * (p : ℤ) + (x.2.val : ℤ) * (q : ℤ) + ds) := by
  apply gammaPt_encodeIdx hq hν
  rcases hdvd with ⟨t, ht⟩
  refine ⟨(x.2.val : ℤ) + t, ?_⟩
  linear_combination ht

private lemma gAdd_gAdd {q ν : ℕ} (p : ℕ) (hq : 3 ≤ q) (hν : 3 ≤ ν) (x : Fin q × Fin ν)
    {dk₁ ds₁ dk₂ ds₂ : ℤ}
    (h1 : (q : ℤ) ∣ ds₁ - dk₁ * (p : ℤ)) (h2 : (q : ℤ) ∣ ds₂ - dk₂ * (p : ℤ)) :
    gAdd p (by omega) (by omega) (gAdd p (by omega) (by omega) x dk₁ ds₁) dk₂ ds₂ =
      gAdd p (by omega) (by omega) x (dk₁ + dk₂) (ds₁ + ds₂) := by
  apply gammaPt_injective (p := p) hq hν
  have h12 : (q : ℤ) ∣ (ds₁ + ds₂) - (dk₁ + dk₂) * (p : ℤ) := by
    rcases h1 with ⟨t₁, ht₁⟩; rcases h2 with ⟨t₂, ht₂⟩
    exact ⟨t₁ + t₂, by linear_combination ht₁ + ht₂⟩
  rw [gammaPt_gAdd p _ _ _ h2, gammaPt_gAdd p _ _ _ h12]
  have hstep := gammaPt_gAdd (p := p) (by omega : 0 < q) (by omega : 0 < ν) x h1
  unfold gammaPt at hstep
  have hrot := congrArg (rotVec (2 * Real.pi * (dk₂ : ℝ) / (q : ℝ))
    (2 * Real.pi * (ds₂ : ℝ) / ((q : ℝ) * (ν : ℝ)))) hstep
  rw [rotVec_toPt, rotVec_toPt] at hrot
  simpa [add_assoc] using hrot

private lemma gAdd_zero {q ν : ℕ} (p : ℕ) (hq : 3 ≤ q) (hν : 3 ≤ ν) (x : Fin q × Fin ν) :
    gAdd p (by omega) (by omega) x 0 0 = x := by
  apply gammaPt_injective (p := p) hq hν
  rw [gammaPt_gAdd p _ _ _ (by simp)]
  simp [gammaPt]

private lemma gAdd_period_q {q ν : ℕ} (p : ℕ) (hq : 3 ≤ q) (hν : 3 ≤ ν) (x : Fin q × Fin ν) :
    gAdd p (by omega) (by omega) x (q : ℤ) 0 = x := by
  apply gammaPt_injective (p := p) hq hν
  rw [gammaPt_gAdd p _ _ _ ⟨-(p : ℤ), by ring⟩]
  have := toPt_add_q q ν (by omega) (x.1.val : ℤ) ((x.1.val : ℤ) * (p : ℤ) + (x.2.val : ℤ) * (q : ℤ)) 1
  simpa [gammaPt] using this

private def finAdd1 {q : ℕ} (hq : 0 < q) (k : Fin q) : Fin q :=
  ⟨(k.val + 1) % q, Nat.mod_lt _ hq⟩

private def finSub1 {q : ℕ} (hq : 0 < q) (k : Fin q) : Fin q :=
  ⟨(k.val + q - 1) % q, Nat.mod_lt _ hq⟩

private lemma finAdd1_finSub1 {q : ℕ} (hq : 0 < q) (k : Fin q) :
    finAdd1 hq (finSub1 hq k) = k := by
  apply Fin.ext; dsimp [finAdd1, finSub1]
  rw [Nat.mod_add_mod]
  have : k.val + q - 1 + 1 = k.val + q := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]

private lemma finSub1_finAdd1 {q : ℕ} (hq : 0 < q) (k : Fin q) :
    finSub1 hq (finAdd1 hq k) = k := by
  apply Fin.ext; dsimp [finAdd1, finSub1]
  have h1 : (k.val + 1) % q + q - 1 = ((k.val + 1) % q + (q - 1)) := by omega
  rw [h1, Nat.mod_add_mod]
  have h2 : k.val + 1 + (q - 1) = k.val + q := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]

private lemma finAdd1_ne_self {q : ℕ} (hq : 3 ≤ q) (k : Fin q) : finAdd1 (by omega) k ≠ k := by
  intro h; have hv := congrArg Fin.val h; dsimp [finAdd1] at hv
  by_cases hlt : k.val + 1 < q
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have : k.val + 1 = q := by have := k.isLt; omega
    rw [this, Nat.mod_self] at hv; omega

private lemma finSub1_ne_self {q : ℕ} (hq : 3 ≤ q) (k : Fin q) : finSub1 (by omega) k ≠ k := by
  intro h
  have := congrArg (finAdd1 (by omega)) h
  rw [finAdd1_finSub1] at this
  exact finAdd1_ne_self hq k this.symm

private lemma finSub1_ne_finAdd1 {q : ℕ} (hq : 3 ≤ q) (k : Fin q) :
    finSub1 (by omega) k ≠ finAdd1 (by omega) k := by
  intro h; have hv := congrArg Fin.val h; dsimp [finSub1, finAdd1] at hv
  have hk := k.isLt
  by_cases h0 : k.val = 0
  · rw [h0] at hv; simp [Nat.mod_eq_of_lt (by omega : q - 1 < q), Nat.mod_eq_of_lt (by omega : 1 < q)] at hv; omega
  · by_cases hlast : k.val + 1 = q
    · have h1 : (k.val + q - 1) % q = q - 2 := by
        have : k.val + q - 1 = (q - 2) + q := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, hlast, Nat.mod_self] at hv; omega
    · have h1 : (k.val + q - 1) % q = k.val - 1 := by
        have : k.val + q - 1 = (k.val - 1) + q := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, Nat.mod_eq_of_lt (by omega)] at hv; omega

/-! ### Trigonometric finite-sum identities (`∑ cos = 0`, `∑ sin = 0`) -/

private lemma sum_cos_regular {ν : ℕ} (hν : 3 ≤ ν) (θ₀ : ℝ) :
    ∑ r : Fin ν, Real.cos (θ₀ + 2 * Real.pi * (r.val : ℝ) / (ν : ℝ)) = 0 := by
  have hν0 : (0 : ℝ) < ν := Nat.cast_pos.mpr (by omega)
  have hν3 : (3 : ℝ) ≤ ν := by exact_mod_cast hν
  have hsin_pos : 0 < Real.sin (Real.pi / (ν : ℝ)) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ hν0]; nlinarith [Real.pi_pos]
  let f (j : ℕ) : ℝ := Real.sin (θ₀ + (2 * (j : ℝ) - 1) * Real.pi / (ν : ℝ))
  have hterm : ∀ r : Fin ν,
      2 * Real.sin (Real.pi / (ν : ℝ)) * Real.cos (θ₀ + 2 * Real.pi * (r.val : ℝ) / (ν : ℝ)) =
        f (r.val + 1) - f r.val := by
    intro r
    dsimp [f]
    have h1 : θ₀ + (2 * ((r.val + 1 : ℕ) : ℝ) - 1) * Real.pi / (ν : ℝ) =
        (θ₀ + 2 * Real.pi * (r.val : ℝ) / (ν : ℝ)) + Real.pi / (ν : ℝ) := by
      push_cast; ring
    have h2 : θ₀ + (2 * (r.val : ℝ) - 1) * Real.pi / (ν : ℝ) =
        (θ₀ + 2 * Real.pi * (r.val : ℝ) / (ν : ℝ)) - Real.pi / (ν : ℝ) := by ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
  have hmul : 2 * Real.sin (Real.pi / (ν : ℝ)) *
      ∑ r : Fin ν, Real.cos (θ₀ + 2 * Real.pi * (r.val : ℝ) / (ν : ℝ)) = 0 := by
    rw [Finset.mul_sum]
    have hsum_eq : ∑ r : Fin ν, 2 * Real.sin (Real.pi / (ν : ℝ)) *
          Real.cos (θ₀ + 2 * Real.pi * (r.val : ℝ) / (ν : ℝ)) =
        ∑ r ∈ Finset.range ν, (f (r + 1) - f r) := by
      rw [← Fin.sum_univ_eq_sum_range (fun r => f (r + 1) - f r)]
      exact Finset.sum_congr rfl fun r _ => hterm r
    rw [hsum_eq, Finset.sum_range_sub f ν]
    dsimp [f]
    have hper : θ₀ + (2 * (ν : ℝ) - 1) * Real.pi / (ν : ℝ) =
        (θ₀ + (2 * ((0 : ℕ) : ℝ) - 1) * Real.pi / (ν : ℝ)) + 2 * Real.pi := by
      push_cast; field_simp [ne_of_gt hν0]; ring
    rw [hper, Real.sin_add_two_pi]; ring
  exact (mul_eq_zero.mp hmul).resolve_left (by positivity)

private lemma sum_sin_regular {ν : ℕ} (hν : 3 ≤ ν) (θ₀ : ℝ) :
    ∑ r : Fin ν, Real.sin (θ₀ + 2 * Real.pi * (r.val : ℝ) / (ν : ℝ)) = 0 := by
  have h := sum_cos_regular hν (θ₀ - Real.pi / 2)
  have hcongr : ∀ r : Fin ν,
      Real.sin (θ₀ + 2 * Real.pi * (r.val : ℝ) / (ν : ℝ)) =
      Real.cos (θ₀ - Real.pi / 2 + 2 * Real.pi * (r.val : ℝ) / (ν : ℝ)) := by
    intro r
    have : θ₀ - Real.pi / 2 + 2 * Real.pi * (r.val : ℝ) / (ν : ℝ) =
        (θ₀ + 2 * Real.pi * (r.val : ℝ) / (ν : ℝ)) - Real.pi / 2 := by ring
    rw [this, Real.cos_sub_pi_div_two]
  simp_rw [hcongr]; exact h

/-! ### Antiprism Functional & Geometry -/

private noncomputable def antiFunc0 (q : ℕ) : Fin 4 → ℝ :=
  ![1, Real.tan (Real.pi / (q : ℝ)), 0, 0]

private noncomputable def antiFunc (q : ℕ) (k : Fin q) : Fin 4 → ℝ :=
  rotVec (2 * Real.pi * (k.val : ℝ) / (q : ℝ)) 0 (antiFunc0 q)

private lemma antiFunc0_dot_torusPt {q : ℕ} (hq : 3 ≤ q) (u v : ℝ) :
    antiFunc0 q ⬝ᵥ torusPt u v =
      Real.cos (u - Real.pi / (q : ℝ)) / Real.cos (Real.pi / (q : ℝ)) := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hcos_pos : 0 < Real.cos (Real.pi / (q : ℝ)) := by
    apply Real.cos_pos_of_mem_Ioo
    refine ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos hq0], ?_⟩
    rw [div_lt_div_iff₀ hq0 two_pos]; nlinarith [Real.pi_pos]
  rw [dot_torusPt]
  simp only [antiFunc0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Real.tan_eq_sin_div_cos, Real.cos_sub]
  field_simp [ne_of_gt hcos_pos]; ring

private lemma antiFunc_spec {q ν : ℕ} (hq : 3 ≤ q) (k₀ : Fin q) (k s : ℤ) :
    antiFunc q k₀ ⬝ᵥ toPt q ν k s ≤ 1 ∧
    (antiFunc q k₀ ⬝ᵥ toPt q ν k s = 1 ↔
      k % (q : ℤ) = (k₀.val : ℤ) ∨ k % (q : ℤ) = ((k₀.val + 1) % q : ℕ)) := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hcos_pos : 0 < Real.cos (Real.pi / (q : ℝ)) := by
    apply Real.cos_pos_of_mem_Ioo
    refine ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos hq0], ?_⟩
    rw [div_lt_div_iff₀ hq0 two_pos]; nlinarith [Real.pi_pos]
  have hdot : antiFunc q k₀ ⬝ᵥ toPt q ν k s =
      Real.cos ((2 * ((k - (k₀.val : ℤ) : ℤ) : ℝ) - 1) * Real.pi / (q : ℝ)) /
        Real.cos (Real.pi / (q : ℝ)) := by
    unfold antiFunc
    rw [← rotVec_dot (-(2 * Real.pi * (k₀.val : ℝ) / (q : ℝ))) (-0), rotVec_neg_comp]
    unfold toPt
    rw [rotVec_torusPt, antiFunc0_dot_torusPt hq]
    congr 2; push_cast; ring
  rw [hdot]
  have ⟨hle, heq_iff⟩ := cos_le_cos_pi_div_n hq (k - (k₀.val : ℤ))
  refine ⟨(div_le_one hcos_pos).mpr hle, ?_⟩
  rw [div_eq_one_iff_eq (ne_of_gt hcos_pos), heq_iff]
  have hk₀ := k₀.isLt
  have hqZ : (0 : ℤ) < (q : ℤ) := by omega
  have hmod_iff0 : (k - (k₀.val : ℤ)) % (q : ℤ) = 0 ↔ k % (q : ℤ) = (k₀.val : ℤ) := by
    constructor
    · intro h
      have hd : (q : ℤ) ∣ k - (k₀.val : ℤ) := Int.dvd_of_emod_eq_zero h
      rcases hd with ⟨t, ht⟩
      have hk_eq : k = (k₀.val : ℤ) + (q : ℤ) * t := by linarith
      rw [hk_eq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    · intro h
      have h1 := Int.mul_ediv_add_emod k (q : ℤ)
      rw [h] at h1
      have hk_sub : k - (k₀.val : ℤ) = (q : ℤ) * (k / (q : ℤ)) := by linarith
      rw [hk_sub, Int.mul_emod_right]
  have hmod_iff1 : (k - (k₀.val : ℤ)) % (q : ℤ) = 1 ↔ k % (q : ℤ) = ((k₀.val + 1) % q : ℕ) := by
    constructor
    · intro h
      have h1 := Int.mul_ediv_add_emod (k - (k₀.val : ℤ)) (q : ℤ)
      rw [h] at h1
      have hk_eq : k = ((k₀.val : ℤ) + 1) + (q : ℤ) * ((k - (k₀.val : ℤ)) / (q : ℤ)) := by linarith
      rw [hk_eq, Int.add_mul_emod_self_left]
      exact_mod_cast (by rfl : (k₀.val + 1) % q = (k₀.val + 1) % q)
    · intro h
      have h1 := Int.mul_ediv_add_emod k (q : ℤ)
      rw [h] at h1
      have hmodN : (((k₀.val + 1) % q : ℕ) : ℤ) = ((k₀.val : ℤ) + 1) % (q : ℤ) := by
        exact_mod_cast (by rfl : (k₀.val + 1) % q = (k₀.val + 1) % q)
      rw [hmodN] at h1
      have h2 := Int.mul_ediv_add_emod ((k₀.val : ℤ) + 1) (q : ℤ)
      have hk_sub : k - (k₀.val : ℤ) =
          1 + (q : ℤ) * (k / (q : ℤ) - ((k₀.val : ℤ) + 1) / (q : ℤ)) := by linarith
      rw [hk_sub, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [hmod_iff0, hmod_iff1]

/-! ### Cell Complex Definition -/

private inductive CellIdx (q ν len : ℕ) where
  | tet (idx : Fin len) (x : Fin q × Fin ν) : CellIdx q ν len
  | anti (k : Fin q) : CellIdx q ν len
  deriving DecidableEq

private def cellIdxEquiv (q ν len : ℕ) :
    CellIdx q ν len ≃ (Fin len × (Fin q × Fin ν)) ⊕ Fin q where
  toFun
    | .tet i x => Sum.inl (i, x)
    | .anti k => Sum.inr k
  invFun
    | Sum.inl (i, x) => .tet i x
    | Sum.inr k => .anti k
  left_inv c := by cases c <;> rfl
  right_inv s := by rcases s with ⟨i, x⟩ | k <;> rfl

private instance (q ν len : ℕ) : Fintype (CellIdx q ν len) :=
  Fintype.ofEquiv _ (cellIdxEquiv q ν len).symm

private structure TorusParams where
  q : ℕ
  ν : ℕ
  p : ℕ
  hq : 3 ≤ q
  hν : 3 ≤ ν
  hp0 : 0 < p
  hpq : p < q
  hcop : Nat.Coprime p q

namespace TorusParams

variable (P : TorusParams)

private lemma hqpos : 0 < P.q := by have := P.hq; omega
private lemma hνpos : 0 < P.ν := by have := P.hν; omega

private noncomputable def Γ : Finset (Fin 4 → ℝ) :=
  Finset.univ.image (gammaPt P.q P.ν P.p)

private def fp₀ : FareyPair P.q P.p :=
  FareyPair.initPair P.hq P.hp0 P.hpq

private def L : List (FareyPair P.q P.p) :=
  FareyPair.buildChain P.hcop P.fp₀

private lemma hL_ne : P.L ≠ [] :=
  FareyPair.buildChain_ne_nil P.hcop P.fp₀

private lemma hL_len_pos : 0 < P.L.length :=
  List.length_pos_of_ne_nil P.hL_ne

private lemma hL_head : P.L[0]'P.hL_len_pos = P.fp₀ := by
  rw [← List.head_eq_getElem_zero P.hL_ne]
  exact FareyPair.buildChain_head P.hcop P.fp₀

private lemma hL_adj : ∀ i : ℕ, (hi : i + 1 < P.L.length) →
    FareyPair.IsStep (P.L[i]'(by omega)) (P.L[i + 1]'hi) :=
  FareyPair.buildChain_adj P.hcop P.fp₀

private lemma hL_last :
    (P.L[P.L.length - 1]'(by have := P.hL_len_pos; omega)).a' = 2 ∧
      (P.L[P.L.length - 1]'(by have := P.hL_len_pos; omega)).b' = 1 ∨
    (P.L[P.L.length - 1]'(by have := P.hL_len_pos; omega)).a' = 1 ∧
      (P.L[P.L.length - 1]'(by have := P.hL_len_pos; omega)).b' = 2 := by
  have := FareyPair.buildChain_last P.hcop P.fp₀
  simpa [L, List.getLast_eq_getElem] using this

private lemma hdvd_A (fp : FareyPair P.q P.p) : (P.q : ℤ) ∣ (fp.a' : ℤ) - (fp.a : ℤ) * (P.p : ℤ) := by
  refine ⟨-(fp.α : ℤ), ?_⟩
  have : (fp.a' : ℤ) = (fp.a : ℤ) * (P.p : ℤ) - (fp.α : ℤ) * (P.q : ℤ) := by
    unfold FareyPair.a'; have := fp.hAlt; omega
  linarith

private lemma hdvd_B (fp : FareyPair P.q P.p) : (P.q : ℤ) ∣ (-(fp.b' : ℤ)) - (fp.b : ℤ) * (P.p : ℤ) := by
  refine ⟨-(fp.β : ℤ), ?_⟩
  have : (fp.b' : ℤ) = (fp.β : ℤ) * (P.q : ℤ) - (fp.b : ℤ) * (P.p : ℤ) := by
    unfold FareyPair.b'; have := fp.hBgt; omega
  linarith

private lemma hdvd_negA (fp : FareyPair P.q P.p) : (P.q : ℤ) ∣ (-(fp.a' : ℤ)) - (-(fp.a : ℤ)) * (P.p : ℤ) := by
  rcases P.hdvd_A fp with ⟨t, ht⟩; exact ⟨-t, by linear_combination -ht⟩

private lemma hdvd_negB (fp : FareyPair P.q P.p) : (P.q : ℤ) ∣ (fp.b' : ℤ) - (-(fp.b : ℤ)) * (P.p : ℤ) := by
  rcases P.hdvd_B fp with ⟨t, ht⟩; exact ⟨-t, by linear_combination -ht⟩

private lemma hdvd_AB (fp : FareyPair P.q P.p) :
    (P.q : ℤ) ∣ ((fp.a' : ℤ) - (fp.b' : ℤ)) - ((fp.a : ℤ) + (fp.b : ℤ)) * (P.p : ℤ) := by
  rcases P.hdvd_A fp with ⟨t1, ht1⟩; rcases P.hdvd_B fp with ⟨t2, ht2⟩
  exact ⟨t1 + t2, by linear_combination ht1 + ht2⟩

private noncomputable def tetV (idx : Fin P.L.length) (x : Fin P.q × Fin P.ν) : Fin 4 → Fin 4 → ℝ :=
  let fp := P.L[idx.val]
  let k₀ : ℤ := x.1.val
  let s₀ : ℤ := (x.1.val : ℤ) * (P.p : ℤ) + (x.2.val : ℤ) * (P.q : ℤ)
  ![toPt P.q P.ν k₀ s₀,
    toPt P.q P.ν (k₀ + (fp.a : ℤ)) (s₀ + (fp.a' : ℤ)),
    toPt P.q P.ν (k₀ + (fp.b : ℤ)) (s₀ - (fp.b' : ℤ)),
    toPt P.q P.ν (k₀ + (fp.a : ℤ) + (fp.b : ℤ)) (s₀ + (fp.a' : ℤ) - (fp.b' : ℤ))]

private noncomputable def baseB (k : Fin P.q) : Finset (Fin 4 → ℝ) :=
  Finset.univ.image (fun r : Fin P.ν => gammaPt P.q P.ν P.p (k, r))

private noncomputable def verts : CellIdx P.q P.ν P.L.length → Finset (Fin 4 → ℝ)
  | .tet idx x => {P.tetV idx x 0, P.tetV idx x 1, P.tetV idx x 2, P.tetV idx x 3}
  | .anti k => P.baseB k ∪ P.baseB (finAdd1 P.hqpos k)

private lemma tetV_zero (idx : Fin P.L.length) (x : Fin P.q × Fin P.ν) :
    P.tetV idx x 0 = toPt P.q P.ν (x.1.val : ℤ)
      ((x.1.val : ℤ) * (P.p : ℤ) + (x.2.val : ℤ) * (P.q : ℤ)) := rfl

private lemma tetV_one (idx : Fin P.L.length) (x : Fin P.q × Fin P.ν) :
    P.tetV idx x 1 = toPt P.q P.ν ((x.1.val : ℤ) + (P.L[idx.val].a : ℤ))
      ((x.1.val : ℤ) * (P.p : ℤ) + (x.2.val : ℤ) * (P.q : ℤ) + (P.L[idx.val].a' : ℤ)) := rfl

private lemma tetV_two (idx : Fin P.L.length) (x : Fin P.q × Fin P.ν) :
    P.tetV idx x 2 = toPt P.q P.ν ((x.1.val : ℤ) + (P.L[idx.val].b : ℤ))
      ((x.1.val : ℤ) * (P.p : ℤ) + (x.2.val : ℤ) * (P.q : ℤ) - (P.L[idx.val].b' : ℤ)) := rfl

private lemma tetV_three (idx : Fin P.L.length) (x : Fin P.q × Fin P.ν) :
    P.tetV idx x 3 = toPt P.q P.ν ((x.1.val : ℤ) + (P.L[idx.val].a : ℤ) + (P.L[idx.val].b : ℤ))
      ((x.1.val : ℤ) * (P.p : ℤ) + (x.2.val : ℤ) * (P.q : ℤ) + (P.L[idx.val].a' : ℤ) - (P.L[idx.val].b' : ℤ)) := rfl

private lemma mem_verts_tet (idx : Fin P.L.length) (x : Fin P.q × Fin P.ν) (j : Fin 4) :
    P.tetV idx x j ∈ P.verts (CellIdx.tet idx x) := by
  fin_cases j <;> simp only [verts, Finset.mem_insert, Finset.mem_singleton] <;> tauto

private noncomputable def func : CellIdx P.q P.ν P.L.length → Fin 4 → ℝ
  | .tet idx x =>
      let fp := P.L[idx.val]
      let k₀ : ℤ := x.1.val
      let s₀ : ℤ := (x.1.val : ℤ) * (P.p : ℤ) + (x.2.val : ℤ) * (P.q : ℤ)
      rotVec (2 * Real.pi * (k₀ : ℝ) / (P.q : ℝ)) (2 * Real.pi * (s₀ : ℝ) / ((P.q : ℝ) * (P.ν : ℝ)))
        (fp.normFunc P.ν)
  | .anti k => antiFunc P.q k

private def tetNb (idx : Fin P.L.length) (x : Fin P.q × Fin P.ν) (j : Fin 4) : CellIdx P.q P.ν P.L.length :=
  let fp := P.L[idx.val]
  match j with
  | ⟨0, _⟩ =>
    if h0 : idx.val = 0 then CellIdx.anti (finAdd1 P.hqpos x.1)
    else
      let prev := P.L[idx.val - 1]'(by omega)
      if fp.b = prev.b then CellIdx.tet ⟨idx.val - 1, by omega⟩ (gAdd P.p P.hqpos P.hνpos x (prev.b : ℤ) (-(prev.b' : ℤ)))
      else CellIdx.tet ⟨idx.val - 1, by omega⟩ (gAdd P.p P.hqpos P.hνpos x (prev.a : ℤ) (prev.a' : ℤ))
  | ⟨1, _⟩ =>
    if hnext : idx.val + 1 < P.L.length then
      let nxt := P.L[idx.val + 1]'hnext
      if nxt.b = fp.b then CellIdx.tet ⟨idx.val + 1, hnext⟩ x
      else CellIdx.tet ⟨idx.val + 1, hnext⟩ (gAdd P.p P.hqpos P.hνpos x (-(fp.a : ℤ)) (-(fp.a' : ℤ)))
    else
      if fp.a' = 2 then CellIdx.tet idx (gAdd P.p P.hqpos P.hνpos x (fp.b : ℤ) (-(fp.b' : ℤ)))
      else CellIdx.tet idx (gAdd P.p P.hqpos P.hνpos x (-(fp.a : ℤ)) (-(fp.a' : ℤ)))
  | ⟨2, _⟩ =>
    if hnext : idx.val + 1 < P.L.length then
      let nxt := P.L[idx.val + 1]'hnext
      if nxt.b = fp.b then CellIdx.tet ⟨idx.val + 1, hnext⟩ (gAdd P.p P.hqpos P.hνpos x (-(fp.b : ℤ)) (fp.b' : ℤ))
      else CellIdx.tet ⟨idx.val + 1, hnext⟩ x
    else
      if fp.a' = 2 then CellIdx.tet idx (gAdd P.p P.hqpos P.hνpos x (-(fp.b : ℤ)) (fp.b' : ℤ))
      else CellIdx.tet idx (gAdd P.p P.hqpos P.hνpos x (fp.a : ℤ) (fp.a' : ℤ))
  | ⟨3, _⟩ =>
    if h0 : idx.val = 0 then CellIdx.anti x.1
    else CellIdx.tet ⟨idx.val - 1, by omega⟩ x

private def neighbors : CellIdx P.q P.ν P.L.length → Finset (CellIdx P.q P.ν P.L.length)
  | .tet idx x => {P.tetNb idx x 0, P.tetNb idx x 1, P.tetNb idx x 2, P.tetNb idx x 3}
  | .anti k =>
      {CellIdx.anti (finSub1 P.hqpos k), CellIdx.anti (finAdd1 P.hqpos k)} ∪
      Finset.univ.image (fun r : Fin P.ν => CellIdx.tet ⟨0, P.hL_len_pos⟩ (k, r)) ∪
      Finset.univ.image (fun r : Fin P.ν => CellIdx.tet ⟨0, P.hL_len_pos⟩ (finSub1 P.hqpos k, r))

private lemma hmem_Γ (k s : ℤ) (hdvd : (P.q : ℤ) ∣ s - k * (P.p : ℤ)) : toPt P.q P.ν k s ∈ P.Γ := by
  rw [← gammaPt_encodeIdx P.hqpos P.hνpos hdvd]
  exact Finset.mem_image.mpr ⟨encodeIdx P.q P.ν P.p P.hqpos P.hνpos k s, Finset.mem_univ _, rfl⟩

private lemma hgamma_dvd (x : Fin P.q × Fin P.ν) :
    (P.q : ℤ) ∣ ((x.1.val : ℤ) * (P.p : ℤ) + (x.2.val : ℤ) * (P.q : ℤ)) - (x.1.val : ℤ) * (P.p : ℤ) :=
  ⟨(x.2.val : ℤ), by ring⟩

private lemma hstep_cases (i : ℕ) (hi : i + 1 < P.L.length) :
    let fp₁ := P.L[i]'(by omega)
    let fp₂ := P.L[i + 1]'hi
    (fp₂.b = fp₁.b →
      fp₂.a = fp₁.a + fp₁.b ∧ fp₂.b = fp₁.b ∧
      (fp₂.a' : ℤ) = (fp₁.a' : ℤ) - (fp₁.b' : ℤ) ∧ fp₂.b' = fp₁.b') ∧
    (fp₂.b ≠ fp₁.b →
      fp₂.a = fp₁.a ∧ fp₂.b = fp₁.a + fp₁.b ∧
      fp₂.a' = fp₁.a' ∧ (fp₂.b' : ℤ) = (fp₁.b' : ℤ) - (fp₁.a' : ℤ)) := by
  intro fp₁ fp₂
  have hadj := P.hL_adj i hi
  have ha1 := fp₁.ha
  have hb1 := fp₁.hb
  have ha'1 : (fp₁.a' : ℤ) = (fp₁.a : ℤ) * (P.p : ℤ) - (fp₁.α : ℤ) * (P.q : ℤ) := by
    unfold FareyPair.a'; have := fp₁.hAlt; omega
  have hb'1 : (fp₁.b' : ℤ) = (fp₁.β : ℤ) * (P.q : ℤ) - (fp₁.b : ℤ) * (P.p : ℤ) := by
    unfold FareyPair.b'; have := fp₁.hBgt; omega
  have ha'2 : (fp₂.a' : ℤ) = (fp₂.a : ℤ) * (P.p : ℤ) - (fp₂.α : ℤ) * (P.q : ℤ) := by
    unfold FareyPair.a'; have := fp₂.hAlt; omega
  have hb'2 : (fp₂.b' : ℤ) = (fp₂.β : ℤ) * (P.q : ℤ) - (fp₂.b : ℤ) * (P.p : ℤ) := by
    unfold FareyPair.b'; have := fp₂.hBgt; omega
  constructor
  · intro hbeq
    rcases hadj with ⟨hα, ha, hβ, hb⟩ | ⟨hα, ha, hβ, hb⟩
    · refine ⟨ha, hb, ?_, ?_⟩
      · rw [ha'2, ha'1, hb'1, hα, ha]; push_cast; ring
      · have : (fp₂.b' : ℤ) = (fp₁.b' : ℤ) := by rw [hb'2, hb'1, hβ, hb]
        exact_mod_cast this
    · dsimp [fp₁, fp₂] at hbeq ha1 hb; omega
  · intro hbne
    rcases hadj with ⟨hα, ha, hβ, hb⟩ | ⟨hα, ha, hβ, hb⟩
    · exact absurd hb hbne
    · refine ⟨ha, hb, ?_, ?_⟩
      · have : (fp₂.a' : ℤ) = (fp₁.a' : ℤ) := by rw [ha'2, ha'1, hα, ha]
        exact_mod_cast this
      · rw [hb'2, hb'1, ha'1, hβ, hb]; push_cast; ring

private lemma verts_subset_Γ (c : CellIdx P.q P.ν P.L.length) : P.verts c ⊆ P.Γ := by
  cases c with
  | tet idx x =>
    intro v hv
    simp only [verts, Finset.mem_insert, Finset.mem_singleton] at hv
    let fp := P.L[idx.val]
    let k₀ : ℤ := x.1.val
    let s₀ : ℤ := (x.1.val : ℤ) * (P.p : ℤ) + (x.2.val : ℤ) * (P.q : ℤ)
    rcases hv with rfl | rfl | rfl | rfl
    · exact P.hmem_Γ k₀ s₀ (P.hgamma_dvd x)
    · exact P.hmem_Γ (k₀ + fp.a) (s₀ + fp.a') (by
        rcases P.hdvd_A fp with ⟨t, ht⟩; exact ⟨(x.2.val : ℤ) + t, by dsimp [k₀, s₀]; linear_combination ht⟩)
    · exact P.hmem_Γ (k₀ + fp.b) (s₀ - fp.b') (by
        rcases P.hdvd_B fp with ⟨t, ht⟩; exact ⟨(x.2.val : ℤ) + t, by dsimp [k₀, s₀]; linear_combination ht⟩)
    · exact P.hmem_Γ (k₀ + fp.a + fp.b) (s₀ + fp.a' - fp.b') (by
        rcases P.hdvd_AB fp with ⟨t, ht⟩; exact ⟨(x.2.val : ℤ) + t, by dsimp [k₀, s₀]; linear_combination ht⟩)
  | anti k =>
    intro v hv
    simp only [verts, baseB, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact Finset.mem_image.mpr ⟨(k, r), Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨(finAdd1 P.hqpos k, r), Finset.mem_univ _, rfl⟩

private lemma verts_nonempty (c : CellIdx P.q P.ν P.L.length) : (P.verts c).Nonempty := by
  cases c with
  | tet idx x => exact ⟨P.tetV idx x 0, by simp [verts]⟩
  | anti k =>
    refine ⟨gammaPt P.q P.ν P.p (k, ⟨0, P.hνpos⟩), ?_⟩
    simp only [verts, baseB, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl ⟨⟨0, P.hνpos⟩, rfl⟩

private lemma func_spec (c : CellIdx P.q P.ν P.L.length) (v : Fin 4 → ℝ) (hv : v ∈ P.Γ) :
    P.func c ⬝ᵥ v ≤ 1 ∧ (P.func c ⬝ᵥ v = 1 ↔ v ∈ P.verts c) := by
  rcases Finset.mem_image.mp hv with ⟨y, _, rfl⟩
  let ky : ℤ := y.1.val
  let sy : ℤ := (y.1.val : ℤ) * (P.p : ℤ) + (y.2.val : ℤ) * (P.q : ℤ)
  cases c with
  | tet idx x =>
    let fp := P.L[idx.val]
    let k₀ : ℤ := x.1.val
    let s₀ : ℤ := (x.1.val : ℤ) * (P.p : ℤ) + (x.2.val : ℤ) * (P.q : ℤ)
    have hdot : P.func (CellIdx.tet idx x) ⬝ᵥ gammaPt P.q P.ν P.p y =
        fp.normFunc P.ν ⬝ᵥ toPt P.q P.ν (ky - k₀) (sy - s₀) := by
      dsimp [func, gammaPt]
      rw [← rotVec_dot (-(2 * Real.pi * (k₀ : ℝ) / (P.q : ℝ)))
        (-(2 * Real.pi * (s₀ : ℝ) / ((P.q : ℝ) * (P.ν : ℝ)))), rotVec_neg_comp]
      have hrot := rotVec_toPt P.q P.ν (-k₀) (-s₀) ky sy
      have harg1 : 2 * Real.pi * ((-k₀ : ℤ) : ℝ) / (P.q : ℝ) = -(2 * Real.pi * (k₀ : ℝ) / (P.q : ℝ)) := by
        push_cast; ring
      have harg2 : 2 * Real.pi * ((-s₀ : ℤ) : ℝ) / ((P.q : ℝ) * (P.ν : ℝ)) =
          -(2 * Real.pi * (s₀ : ℝ) / ((P.q : ℝ) * (P.ν : ℝ))) := by
        push_cast; ring
      rw [harg1, harg2] at hrot
      rw [hrot]
      congr 2
    rw [hdot]
    have hdvd_diff : (P.q : ℤ) ∣ (sy - s₀) - (ky - k₀) * (P.p : ℤ) :=
      ⟨(y.2.val : ℤ) - (x.2.val : ℤ), by dsimp [ky, sy, k₀, s₀]; ring⟩
    have ⟨hle, hiff⟩ := fp.normFunc_spec P.hq P.hν P.hcop (ky - k₀) (sy - s₀) hdvd_diff
    refine ⟨hle, hiff.trans ?_⟩
    have hrot_iff : ∀ a b : ℤ, toPt P.q P.ν (ky - k₀) (sy - s₀) = toPt P.q P.ν a b ↔
        gammaPt P.q P.ν P.p y = toPt P.q P.ν (k₀ + a) (s₀ + b) := by
      intro a b
      have heq_y : gammaPt P.q P.ν P.p y =
          rotVec (2 * Real.pi * (k₀ : ℝ) / (P.q : ℝ)) (2 * Real.pi * (s₀ : ℝ) / ((P.q : ℝ) * (P.ν : ℝ)))
            (toPt P.q P.ν (ky - k₀) (sy - s₀)) := by
        rw [rotVec_toPt]; unfold gammaPt; congr 1 <;> [dsimp [ky]; dsimp [sy]] <;> ring
      have heq_ab : toPt P.q P.ν (k₀ + a) (s₀ + b) =
          rotVec (2 * Real.pi * (k₀ : ℝ) / (P.q : ℝ)) (2 * Real.pi * (s₀ : ℝ) / ((P.q : ℝ) * (P.ν : ℝ)))
            (toPt P.q P.ν a b) := by
        rw [rotVec_toPt]; congr 1 <;> ring
      rw [heq_y, heq_ab]
      exact (rotEquiv _ _).injective.eq_iff.symm
    rw [hrot_iff, hrot_iff, hrot_iff, hrot_iff]
    simp only [verts, tetV, Finset.mem_insert, Finset.mem_singleton, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    have ha0 : k₀ + 0 = k₀ := by ring
    have hs0 : s₀ + 0 = s₀ := by ring
    have hsub1 : s₀ + -(fp.b' : ℤ) = s₀ - (fp.b' : ℤ) := by ring
    have hadd2 : k₀ + ((fp.a : ℤ) + (fp.b : ℤ)) = k₀ + (fp.a : ℤ) + (fp.b : ℤ) := by ring
    have hsub2 : s₀ + ((fp.a' : ℤ) - (fp.b' : ℤ)) = s₀ + (fp.a' : ℤ) - (fp.b' : ℤ) := by ring
    rw [ha0, hs0, hsub1, hadd2, hsub2]
  | anti k =>
    have ⟨hle, hiff⟩ := antiFunc_spec (ν := P.ν) P.hq k ky sy
    refine ⟨hle, hiff.trans ?_⟩
    have hmod : ky % (P.q : ℤ) = (y.1.val : ℤ) :=
      Int.emod_eq_of_lt (by omega) (by dsimp [ky]; exact_mod_cast y.1.isLt)
    rw [hmod]
    simp only [verts, baseB, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (h | h)
      · left; refine ⟨y.2, ?_⟩
        congr 1; exact Prod.ext (Fin.ext (by exact_mod_cast h.symm)) rfl
      · right; refine ⟨y.2, ?_⟩
        congr 1; exact Prod.ext (Fin.ext (by dsimp [finAdd1]; exact_mod_cast h.symm)) rfl
    · rintro (⟨r, hr⟩ | ⟨r, hr⟩)
      · have hxy := gammaPt_injective P.hq P.hν hr
        have hk1 := congrArg Prod.fst hxy
        left; exact_mod_cast (congrArg Fin.val hk1).symm
      · have hxy := gammaPt_injective P.hq P.hν hr
        have hk1 := congrArg Prod.fst hxy
        right; exact_mod_cast (congrArg Fin.val hk1).symm

private lemma func_eq (c : CellIdx P.q P.ν P.L.length) (v : Fin 4 → ℝ) (hv : v ∈ P.verts c) :
    P.func c ⬝ᵥ v = 1 :=
  (P.func_spec c v (P.verts_subset_Γ c hv)).2.mpr hv

private lemma func_lt (c : CellIdx P.q P.ν P.L.length) (v : Fin 4 → ℝ) (hv : v ∈ P.Γ) (hnv : v ∉ P.verts c) :
    P.func c ⬝ᵥ v < 1 :=
  lt_of_le_of_ne (P.func_spec c v hv).1 fun heq => hnv ((P.func_spec c v hv).2.mp heq)

private lemma tetV_gAdd (x : Fin P.q × Fin P.ν) (idx' : Fin P.L.length) (dk ds : ℤ)
    (hdvd : (P.q : ℤ) ∣ ds - dk * (P.p : ℤ)) :
    let fp' := P.L[idx'.val]
    let k₀ : ℤ := x.1.val
    let s₀ : ℤ := (x.1.val : ℤ) * (P.p : ℤ) + (x.2.val : ℤ) * (P.q : ℤ)
    P.tetV idx' (gAdd P.p P.hqpos P.hνpos x dk ds) 0 = toPt P.q P.ν (k₀ + dk) (s₀ + ds) ∧
    P.tetV idx' (gAdd P.p P.hqpos P.hνpos x dk ds) 1 = toPt P.q P.ν (k₀ + dk + fp'.a) (s₀ + ds + fp'.a') ∧
    P.tetV idx' (gAdd P.p P.hqpos P.hνpos x dk ds) 2 = toPt P.q P.ν (k₀ + dk + fp'.b) (s₀ + ds - fp'.b') ∧
    P.tetV idx' (gAdd P.p P.hqpos P.hνpos x dk ds) 3 =
      toPt P.q P.ν (k₀ + dk + fp'.a + fp'.b) (s₀ + ds + fp'.a' - fp'.b') := by
  intro fp' k₀ s₀
  have h0 : P.tetV idx' (gAdd P.p P.hqpos P.hνpos x dk ds) 0 = toPt P.q P.ν (k₀ + dk) (s₀ + ds) := by
    simpa [tetV, gammaPt, k₀, s₀] using gammaPt_gAdd P.p P.hqpos P.hνpos x hdvd
  have hshift : ∀ da ds',
      toPt P.q P.ν (((gAdd P.p P.hqpos P.hνpos x dk ds).1.val : ℤ) + da)
        (((gAdd P.p P.hqpos P.hνpos x dk ds).1.val : ℤ) * (P.p : ℤ) +
          ((gAdd P.p P.hqpos P.hνpos x dk ds).2.val : ℤ) * (P.q : ℤ) + ds') =
      toPt P.q P.ν (k₀ + dk + da) (s₀ + ds + ds') := by
    intro da ds'
    have := congrArg (rotVec (2 * Real.pi * (da : ℝ) / (P.q : ℝ))
      (2 * Real.pi * (ds' : ℝ) / ((P.q : ℝ) * (P.ν : ℝ)))) h0
    simpa [tetV, rotVec_toPt, add_assoc] using this
  refine ⟨h0, hshift _ _, ?_, ?_⟩
  · simpa [tetV, sub_eq_add_neg] using hshift (fp'.b : ℤ) (-(fp'.b' : ℤ))
  · simpa [tetV, add_assoc, sub_eq_add_neg] using
      hshift ((fp'.a : ℤ) + (fp'.b : ℤ)) ((fp'.a' : ℤ) - (fp'.b' : ℤ))

private lemma not_in_tet (s k k1 s1 k2 s2 k3 s3 k4 s4 : ℤ)
    (h1 : s ≠ s1 ∧ |s - s1| < (P.q : ℤ) * (P.ν : ℤ))
    (h2 : s ≠ s2 ∧ |s - s2| < (P.q : ℤ) * (P.ν : ℤ))
    (h3 : s ≠ s3 ∧ |s - s3| < (P.q : ℤ) * (P.ν : ℤ))
    (h4 : s ≠ s4 ∧ |s - s4| < (P.q : ℤ) * (P.ν : ℤ)) :
    toPt P.q P.ν k s ∉ ({toPt P.q P.ν k1 s1, toPt P.q P.ν k2 s2, toPt P.q P.ν k3 s3, toPt P.q P.ν k4 s4} : Finset _) := by
  intro hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h
  · exact toPt_ne_of_s_ne P.hq P.hν h1.1 h1.2 h
  · exact toPt_ne_of_s_ne P.hq P.hν h2.1 h2.2 h
  · exact toPt_ne_of_s_ne P.hq P.hν h3.1 h3.2 h
  · exact toPt_ne_of_s_ne P.hq P.hν h4.1 h4.2 h

private lemma mem_anti_iff (k : Fin P.q) (kk ss : ℤ) (hdvd : (P.q : ℤ) ∣ ss - kk * (P.p : ℤ)) :
    toPt P.q P.ν kk ss ∈ P.verts (CellIdx.anti k) ↔
      kk % (P.q : ℤ) = (k.val : ℤ) ∨ kk % (P.q : ℤ) = ((k.val + 1) % P.q : ℕ) := by
  have h1 := (P.func_spec (CellIdx.anti k) (toPt P.q P.ν kk ss) (P.hmem_Γ kk ss hdvd)).2
  have h2 := (antiFunc_spec (ν := P.ν) P.hq k kk ss).2
  exact h1.symm.trans h2

private lemma tetNb_face_0 (idx : Fin P.L.length) (x : Fin P.q × Fin P.ν) :
    (∀ j : Fin 4, j ≠ 0 → P.tetV idx x j ∈ P.verts (P.tetNb idx x 0)) ∧
    P.tetV idx x 0 ∉ P.verts (P.tetNb idx x 0) := by
  dsimp only [tetNb]
  set fp := P.L[idx.val]
  have hfp_def : P.L[idx.val] = fp := rfl
  let k₀ : ℤ := x.1.val
  let s₀ : ℤ := (x.1.val : ℤ) * (P.p : ℤ) + (x.2.val : ℤ) * (P.q : ℤ)
  have htetV_gAdd := P.tetV_gAdd x
  have hnot_in_tet := P.not_in_tet
  have hmem_anti := P.mem_anti_iff
  have ha'_pos : 0 < fp.a' := fp.a'_pos
  have hb'_pos : 0 < fp.b' := fp.b'_pos
  have hab'_le : fp.a' + fp.b' ≤ P.q := fp.a'_plus_b'_le_q
  have ha'_ne_b' : fp.a' ≠ fp.b' := fp.a'_ne_b' P.hcop
  have hq := P.hq; have hν := P.hν
  split_ifs with h0 hbeq
  · -- idx = 0: neighbor is anti (finAdd1 x.1), fp = initPair
    have hfp : fp = P.fp₀ := by dsimp [fp]; simp [h0, P.hL_head]
    have ha1 : fp.a = 1 := by rw [hfp]; rfl
    have hb1 : fp.b = 1 := by rw [hfp]; rfl
    have hmem_v : ∀ j : Fin 4, j ≠ 0 → P.tetV idx x j ∈ P.verts (CellIdx.anti (finAdd1 P.hqpos x.1)) := by
      intro j hj
      have hv_sub : P.tetV idx x j ∈ P.Γ := P.verts_subset_Γ (CellIdx.tet idx x) (by fin_cases j <;> simp [verts])
      have hkx := x.1.isLt
      fin_cases j <;> dsimp only
      · exact absurd rfl hj
      · change P.tetV idx x 1 ∈ _
        rw [show P.tetV idx x 1 = toPt P.q P.ν (k₀ + 1) (s₀ + fp.a') by simp [tetV, k₀, s₀, fp, ha1]]
        rw [hmem_anti _ _ _ (by rcases P.hdvd_A fp with ⟨t, ht⟩; rw [ha1] at ht; exact ⟨(x.2.val : ℤ) + t, by dsimp [k₀, s₀]; linear_combination ht⟩)]
        left; dsimp [finAdd1, k₀]
      · change P.tetV idx x 2 ∈ _
        rw [show P.tetV idx x 2 = toPt P.q P.ν (k₀ + 1) (s₀ - fp.b') by simp [tetV, k₀, s₀, fp, hb1]]
        rw [hmem_anti _ _ _ (by rcases P.hdvd_B fp with ⟨t, ht⟩; rw [hb1] at ht; exact ⟨(x.2.val : ℤ) + t, by dsimp [k₀, s₀]; linear_combination ht⟩)]
        left; dsimp [finAdd1, k₀]
      · change P.tetV idx x 3 ∈ _
        rw [show P.tetV idx x 3 = toPt P.q P.ν (k₀ + 2) (s₀ + fp.a' - fp.b') by simp [tetV, k₀, s₀, fp, ha1, hb1]; try ring_nf]
        rw [hmem_anti _ _ _ (by rcases P.hdvd_AB fp with ⟨t, ht⟩; rw [ha1, hb1] at ht; exact ⟨(x.2.val : ℤ) + t, by dsimp [k₀, s₀]; linear_combination ht⟩)]
        right; dsimp [finAdd1, k₀]
        have hmod2 : ((x.1.val + 1) % P.q + 1) % P.q = (x.1.val + 2) % P.q := by
          rw [Nat.mod_add_mod]
        exact_mod_cast hmod2.symm
    refine ⟨hmem_v, ?_⟩
    rw [show P.tetV idx x 0 = toPt P.q P.ν k₀ s₀ by rfl]
    rw [hmem_anti _ _ _ (P.hgamma_dvd x)]
    have hk0_mod : k₀ % (P.q : ℤ) = (x.1.val : ℤ) :=
      Int.emod_eq_of_lt (by omega) (by dsimp [k₀]; exact_mod_cast x.1.isLt)
    rw [hk0_mod]
    rintro (h | h)
    · exact finAdd1_ne_self hq x.1 (Fin.ext (by exact_mod_cast h.symm))
    · have hN0 : x.1.val = ((x.1.val + 1) % P.q + 1) % P.q := by
        dsimp [finAdd1] at h; exact_mod_cast h
      have hN : x.1.val = (x.1.val + 2) % P.q := by
        rwa [Nat.mod_add_mod] at hN0
      have hx1 := x.1.isLt
      by_cases hlt : x.1.val + 2 < P.q
      · rw [Nat.mod_eq_of_lt hlt] at hN; omega
      · have : (x.1.val + 2) % P.q = x.1.val + 2 - P.q := by
          have h1 : x.1.val + 2 = (x.1.val + 2 - P.q) + P.q := by omega
          conv_lhs => rw [h1]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [this] at hN; omega
  · -- idx > 0, stepRight (prev → fp): neighbor is tet (idx - 1) (x + vB_prev)
    have hi_lt : (idx.val - 1) + 1 < P.L.length := by omega
    have hidx_eq : P.L[(idx.val - 1) + 1]'hi_lt = fp := by dsimp [fp]; congr 1; omega
    have hstep := (P.hstep_cases (idx.val - 1) hi_lt).1 (by rw [hidx_eq]; exact hbeq)
    rw [hidx_eq] at hstep
    set prev := P.L[idx.val - 1]'(by omega)
    have hprev_def : P.L[idx.val - 1]'(by omega) = prev := rfl
    have ⟨ha_eq, hb_eq, ha'_eq, hb'_eq⟩ := hstep
    have hv := htetV_gAdd ⟨idx.val - 1, by omega⟩ (prev.b : ℤ) (-(prev.b' : ℤ)) (P.hdvd_B prev)
    have hqν3 : 3 * (P.q : ℤ) ≤ (P.q : ℤ) * (P.ν : ℤ) := by nlinarith
    have hV0 : P.tetV ⟨idx.val - 1, by omega⟩ (gAdd P.p P.hqpos P.hνpos x prev.b (-prev.b')) 0 = P.tetV idx x 2 := by
      rw [hv.1, P.tetV_two]; rw [hfp_def]; congr 1
      · have : (fp.b : ℤ) = (prev.b : ℤ) := by exact_mod_cast hb_eq
        linarith
      · have : (fp.b' : ℤ) = (prev.b' : ℤ) := by exact_mod_cast hb'_eq
        linarith
    have hV1 : P.tetV ⟨idx.val - 1, by omega⟩ (gAdd P.p P.hqpos P.hνpos x prev.b (-prev.b')) 1 = P.tetV idx x 1 := by
      rw [hv.2.1, P.tetV_one]; dsimp only [k₀, s₀]; rw [hfp_def, hprev_def]
      congr 1
      · have : (fp.a : ℤ) = (prev.a : ℤ) + (prev.b : ℤ) := by exact_mod_cast ha_eq
        linarith
      · linarith
    have hV3 : P.tetV ⟨idx.val - 1, by omega⟩ (gAdd P.p P.hqpos P.hνpos x prev.b (-prev.b')) 3 = P.tetV idx x 3 := by
      rw [hv.2.2.2, P.tetV_three]; dsimp only [k₀, s₀]; rw [hfp_def, hprev_def]
      congr 1
      · have : (fp.a : ℤ) = (prev.a : ℤ) + (prev.b : ℤ) := by exact_mod_cast ha_eq
        have : (fp.b : ℤ) = (prev.b : ℤ) := by exact_mod_cast hb_eq
        linarith
      · have : (fp.b' : ℤ) = (prev.b' : ℤ) := by exact_mod_cast hb'_eq
        linarith
    refine ⟨fun j hj => ?_, ?_⟩
    · fin_cases j <;> dsimp only
      · exact absurd rfl hj
      · change P.tetV idx x 1 ∈ _; rw [← hV1]; exact P.mem_verts_tet _ _ 1
      · change P.tetV idx x 2 ∈ _; rw [← hV0]; exact P.mem_verts_tet _ _ 0
      · change P.tetV idx x 3 ∈ _; rw [← hV3]; exact P.mem_verts_tet _ _ 3
    · dsimp only [verts]
      rw [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, P.tetV_zero]
      dsimp only [k₀, s₀]; simp only [hprev_def]
      exact hnot_in_tet _ _ _ _ _ _ _ _ _ _
        ⟨by omega, by rw [abs_lt]; constructor <;> omega⟩
        ⟨by omega, by rw [abs_lt]; constructor <;> omega⟩
        ⟨by omega, by rw [abs_lt]; constructor <;> omega⟩
        ⟨by omega, by rw [abs_lt]; constructor <;> omega⟩
  · -- idx > 0, stepLeft (prev → fp): neighbor is tet (idx - 1) (x + vA_prev)
    have hi_lt : (idx.val - 1) + 1 < P.L.length := by omega
    have hidx_eq : P.L[(idx.val - 1) + 1]'hi_lt = fp := by dsimp [fp]; congr 1; omega
    have hstep := (P.hstep_cases (idx.val - 1) hi_lt).2 (by rw [hidx_eq]; exact hbeq)
    rw [hidx_eq] at hstep
    set prev := P.L[idx.val - 1]'(by omega)
    have hprev_def : P.L[idx.val - 1]'(by omega) = prev := rfl
    have ⟨ha_eq, hb_eq, ha'_eq, hb'_eq⟩ := hstep
    have hv := htetV_gAdd ⟨idx.val - 1, by omega⟩ (prev.a : ℤ) (prev.a' : ℤ) (P.hdvd_A prev)
    have hqν3 : 3 * (P.q : ℤ) ≤ (P.q : ℤ) * (P.ν : ℤ) := by nlinarith
    have hV0 : P.tetV ⟨idx.val - 1, by omega⟩ (gAdd P.p P.hqpos P.hνpos x prev.a prev.a') 0 = P.tetV idx x 1 := by
      rw [hv.1, P.tetV_one]; rw [hfp_def]; congr 1
      · have : (fp.a : ℤ) = (prev.a : ℤ) := by exact_mod_cast ha_eq
        linarith
      · have : (fp.a' : ℤ) = (prev.a' : ℤ) := by exact_mod_cast ha'_eq
        linarith
    have hV2 : P.tetV ⟨idx.val - 1, by omega⟩ (gAdd P.p P.hqpos P.hνpos x prev.a prev.a') 2 = P.tetV idx x 2 := by
      rw [hv.2.2.1, P.tetV_two]; dsimp only [k₀, s₀]; rw [hfp_def, hprev_def]
      congr 1
      · have : (fp.b : ℤ) = (prev.a : ℤ) + (prev.b : ℤ) := by exact_mod_cast hb_eq
        linarith
      · linarith
    have hV3 : P.tetV ⟨idx.val - 1, by omega⟩ (gAdd P.p P.hqpos P.hνpos x prev.a prev.a') 3 = P.tetV idx x 3 := by
      rw [hv.2.2.2, P.tetV_three]; dsimp only [k₀, s₀]; rw [hfp_def, hprev_def]
      congr 1
      · have : (fp.a : ℤ) = (prev.a : ℤ) := by exact_mod_cast ha_eq
        have : (fp.b : ℤ) = (prev.a : ℤ) + (prev.b : ℤ) := by exact_mod_cast hb_eq
        linarith
      · have : (fp.a' : ℤ) = (prev.a' : ℤ) := by exact_mod_cast ha'_eq
        linarith
    refine ⟨fun j hj => ?_, ?_⟩
    · fin_cases j <;> dsimp only
      · exact absurd rfl hj
      · change P.tetV idx x 1 ∈ _; rw [← hV0]; exact P.mem_verts_tet _ _ 0
      · change P.tetV idx x 2 ∈ _; rw [← hV2]; exact P.mem_verts_tet _ _ 2
      · change P.tetV idx x 3 ∈ _; rw [← hV3]; exact P.mem_verts_tet _ _ 3
    · dsimp only [verts]
      rw [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, P.tetV_zero]
      dsimp only [k₀, s₀]; simp only [hprev_def]
      exact hnot_in_tet _ _ _ _ _ _ _ _ _ _
        ⟨by omega, by rw [abs_lt]; constructor <;> omega⟩
        ⟨by omega, by rw [abs_lt]; constructor <;> omega⟩
        ⟨by omega, by rw [abs_lt]; constructor <;> omega⟩
        ⟨by omega, by rw [abs_lt]; constructor <;> omega⟩

private lemma tetNb_face_1_lt_right (idx : Fin P.L.length) (x : Fin P.q × Fin P.ν)
    (hnext : idx.val + 1 < P.L.length) (hbeq : (P.L[idx.val + 1]'hnext).b = P.L[idx.val].b) :
    (∀ j : Fin 4, j ≠ 1 → P.tetV idx x j ∈ P.verts (P.tetNb idx x 1)) ∧
    P.tetV idx x 1 ∉ P.verts (P.tetNb idx x 1) := by
  dsimp only [tetNb]; rw [dif_pos hnext, if_pos hbeq]
  have hstep := (P.hstep_cases idx.val hnext).1 hbeq
  set fp := P.L[idx.val]; have hfp_def : P.L[idx.val] = fp := rfl
  set nxt := P.L[idx.val + 1]'hnext; have hnxt_def : P.L[idx.val + 1]'hnext = nxt := rfl
  have ⟨ha_eq, hb_eq, ha'_eq, hb'_eq⟩ := hstep
  have ha'_pos : 0 < fp.a' := fp.a'_pos
  have hb'_pos : 0 < fp.b' := fp.b'_pos
  have hab'_le : fp.a' + fp.b' ≤ P.q := fp.a'_plus_b'_le_q
  have ha'_ne_b' : fp.a' ≠ fp.b' := fp.a'_ne_b' P.hcop
  have hnxt_a'_pos : 0 < nxt.a' := nxt.a'_pos
  have hnxt_b'_pos : 0 < nxt.b' := nxt.b'_pos
  have hq := P.hq; have hν := P.hν
  have hqν3 : 3 * (P.q : ℤ) ≤ (P.q : ℤ) * (P.ν : ℤ) := by nlinarith
  have hV0 : P.tetV ⟨idx.val + 1, hnext⟩ x 0 = P.tetV idx x 0 := by rw [P.tetV_zero, P.tetV_zero]
  have hV1 : P.tetV ⟨idx.val + 1, hnext⟩ x 1 = P.tetV idx x 3 := by
    rw [P.tetV_one, P.tetV_three]; dsimp only; rw [hnxt_def, hfp_def]; congr 1
    · have : (nxt.a : ℤ) = (fp.a : ℤ) + (fp.b : ℤ) := by exact_mod_cast ha_eq
      linarith
    · linarith
  have hV2 : P.tetV ⟨idx.val + 1, hnext⟩ x 2 = P.tetV idx x 2 := by
    rw [P.tetV_two, P.tetV_two]; dsimp only; rw [hnxt_def, hfp_def]; congr 1
    · have : (nxt.b : ℤ) = (fp.b : ℤ) := by exact_mod_cast hb_eq
      linarith
    · have : (nxt.b' : ℤ) = (fp.b' : ℤ) := by exact_mod_cast hb'_eq
      linarith
  refine ⟨fun j hj => ?_, ?_⟩
  · fin_cases j <;> dsimp only
    · change P.tetV idx x 0 ∈ _; rw [← hV0]; exact P.mem_verts_tet _ _ 0
    · exact absurd rfl hj
    · change P.tetV idx x 2 ∈ _; rw [← hV2]; exact P.mem_verts_tet _ _ 2
    · change P.tetV idx x 3 ∈ _; rw [← hV1]; exact P.mem_verts_tet _ _ 1
  · dsimp only [verts]
    rw [P.tetV_zero, P.tetV_one, P.tetV_one, P.tetV_two, P.tetV_three]
    dsimp only; simp only [hfp_def, hnxt_def]
    exact P.not_in_tet _ _ _ _ _ _ _ _ _ _
      ⟨by omega, by rw [abs_lt]; constructor <;> omega⟩
      ⟨by omega, by rw [abs_lt]; constructor <;> omega⟩
      ⟨by omega, by rw [abs_lt]; constructor <;> omega⟩
      ⟨by omega, by rw [abs_lt]; constructor <;> omega⟩

private lemma tetNb_face_1_lt_left (idx : Fin P.L.length) (x : Fin P.q × Fin P.ν)
    (hnext : idx.val + 1 < P.L.length) (hbeq : (P.L[idx.val + 1]'hnext).b ≠ P.L[idx.val].b) :
    (∀ j : Fin 4, j ≠ 1 → P.tetV idx x j ∈ P.verts (P.tetNb idx x 1)) ∧
    P.tetV idx x 1 ∉ P.verts (P.tetNb idx x 1) := by
  dsimp only [tetNb]; rw [dif_pos hnext, if_neg hbeq]
  have hstep := (P.hstep_cases idx.val hnext).2 hbeq
  set fp := P.L[idx.val]; have hfp_def : P.L[idx.val] = fp := rfl
  set nxt := P.L[idx.val + 1]'hnext; have hnxt_def : P.L[idx.val + 1]'hnext = nxt := rfl
  have ⟨ha_eq, hb_eq, ha'_eq, hb'_eq⟩ := hstep
  have ha'_pos : 0 < fp.a' := fp.a'_pos
  have hb'_pos : 0 < fp.b' := fp.b'_pos
  have hab'_le : fp.a' + fp.b' ≤ P.q := fp.a'_plus_b'_le_q
  have ha'_ne_b' : fp.a' ≠ fp.b' := fp.a'_ne_b' P.hcop
  have hnxt_a'_pos : 0 < nxt.a' := nxt.a'_pos
  have hnxt_b'_pos : 0 < nxt.b' := nxt.b'_pos
  have hq := P.hq; have hν := P.hν
  have hqν3 : 3 * (P.q : ℤ) ≤ (P.q : ℤ) * (P.ν : ℤ) := by nlinarith
  have hv := P.tetV_gAdd x ⟨idx.val + 1, hnext⟩ (-(fp.a : ℤ)) (-(fp.a' : ℤ)) (P.hdvd_negA fp)
  have hV1 : P.tetV ⟨idx.val + 1, hnext⟩ (gAdd P.p P.hqpos P.hνpos x (-fp.a) (-fp.a')) 1 = P.tetV idx x 0 := by
    rw [hv.2.1, P.tetV_zero]; dsimp only; rw [hnxt_def]; congr 1
    · have : (nxt.a : ℤ) = (fp.a : ℤ) := by exact_mod_cast ha_eq
      linarith
    · have : (nxt.a' : ℤ) = (fp.a' : ℤ) := by exact_mod_cast ha'_eq
      linarith
  have hV2 : P.tetV ⟨idx.val + 1, hnext⟩ (gAdd P.p P.hqpos P.hνpos x (-fp.a) (-fp.a')) 2 = P.tetV idx x 2 := by
    rw [hv.2.2.1, P.tetV_two]; dsimp only; rw [hnxt_def, hfp_def]; congr 1
    · have : (nxt.b : ℤ) = (fp.a : ℤ) + (fp.b : ℤ) := by exact_mod_cast hb_eq
      linarith
    · linarith
  have hV3 : P.tetV ⟨idx.val + 1, hnext⟩ (gAdd P.p P.hqpos P.hνpos x (-fp.a) (-fp.a')) 3 = P.tetV idx x 3 := by
    rw [hv.2.2.2, P.tetV_three]; dsimp only; rw [hnxt_def, hfp_def]; congr 1
    · have : (nxt.a : ℤ) = (fp.a : ℤ) := by exact_mod_cast ha_eq
      have : (nxt.b : ℤ) = (fp.a : ℤ) + (fp.b : ℤ) := by exact_mod_cast hb_eq
      linarith
    · have : (nxt.a' : ℤ) = (fp.a' : ℤ) := by exact_mod_cast ha'_eq
      linarith
  refine ⟨fun j hj => ?_, ?_⟩
  · fin_cases j <;> dsimp only
    · change P.tetV idx x 0 ∈ _; rw [← hV1]; exact P.mem_verts_tet _ _ 1
    · exact absurd rfl hj
    · change P.tetV idx x 2 ∈ _; rw [← hV2]; exact P.mem_verts_tet _ _ 2
    · change P.tetV idx x 3 ∈ _; rw [← hV3]; exact P.mem_verts_tet _ _ 3
  · dsimp only [verts]
    rw [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, P.tetV_one]
    dsimp only; simp only [hfp_def, hnxt_def]
    exact P.not_in_tet _ _ _ _ _ _ _ _ _ _
      ⟨by omega, by rw [abs_lt]; constructor <;> omega⟩
      ⟨by omega, by rw [abs_lt]; constructor <;> omega⟩
      ⟨by omega, by rw [abs_lt]; constructor <;> omega⟩
      ⟨by omega, by rw [abs_lt]; constructor <;> omega⟩

private lemma tetNb_face_1_last (idx : Fin P.L.length) (x : Fin P.q × Fin P.ν)
    (hnext : ¬ idx.val + 1 < P.L.length) :
    (∀ j : Fin 4, j ≠ 1 → P.tetV idx x j ∈ P.verts (P.tetNb idx x 1)) ∧
    P.tetV idx x 1 ∉ P.verts (P.tetNb idx x 1) := by
  dsimp only [tetNb]
  set fp := P.L[idx.val]
  have hfp_def : P.L[idx.val] = fp := rfl
  let k₀ : ℤ := x.1.val
  let s₀ : ℤ := (x.1.val : ℤ) * (P.p : ℤ) + (x.2.val : ℤ) * (P.q : ℤ)
  have htetV_gAdd := P.tetV_gAdd x
  have hnot_in_tet := P.not_in_tet
  have ha'_pos : 0 < fp.a' := fp.a'_pos
  have hb'_pos : 0 < fp.b' := fp.b'_pos
  have hab'_le : fp.a' + fp.b' ≤ P.q := fp.a'_plus_b'_le_q
  have ha'_ne_b' : fp.a' ≠ fp.b' := fp.a'_ne_b' P.hcop
  have hq := P.hq; have hν := P.hν
  have hqν3 : 3 * (P.q : ℤ) ≤ (P.q : ℤ) * (P.ν : ℤ) := by nlinarith
  rw [dif_neg hnext]
  split_ifs with ha'2
  · have hlast_idx : idx.val = P.L.length - 1 := by omega
    have hfp_last : fp = P.L[P.L.length - 1]'(by omega) := by dsimp [fp]; congr 1
    have hb'1 : fp.b' = 1 := by
      rcases P.hL_last with ⟨_, h2⟩ | ⟨h1, _⟩
      · rw [hfp_last]; exact h2
      · rw [hfp_last] at ha'2; omega
    have hab_q : fp.a + 2 * fp.b = P.q := by
      have := fp.abab; rw [ha'2, hb'1] at this; linarith
    have hv := htetV_gAdd idx (fp.b : ℤ) (-(fp.b' : ℤ)) (P.hdvd_B fp)
    have hV0 : P.tetV idx (gAdd P.p P.hqpos P.hνpos x fp.b (-fp.b')) 0 = P.tetV idx x 2 := by
      rw [hv.1, P.tetV_two, hfp_def, sub_eq_add_neg]
    have hV1 : P.tetV idx (gAdd P.p P.hqpos P.hνpos x fp.b (-fp.b')) 1 = P.tetV idx x 3 := by
      rw [hv.2.1, P.tetV_three]; rw [hfp_def]; congr 1 <;> ring
    have hV3 : P.tetV idx (gAdd P.p P.hqpos P.hνpos x fp.b (-fp.b')) 3 = P.tetV idx x 0 := by
      rw [hv.2.2.2, P.tetV_zero]; rw [hfp_def]
      have hk : (x.1.val : ℤ) + (fp.b : ℤ) + (fp.a : ℤ) + (fp.b : ℤ) = (x.1.val : ℤ) + 1 * (P.q : ℤ) := by
        have : (fp.a : ℤ) + 2 * (fp.b : ℤ) = (P.q : ℤ) := by exact_mod_cast hab_q
        linarith
      have hs : ((x.1.val : ℤ) * (P.p : ℤ) + (x.2.val : ℤ) * (P.q : ℤ)) + -(fp.b' : ℤ) + (fp.a' : ℤ) - (fp.b' : ℤ) =
          (x.1.val : ℤ) * (P.p : ℤ) + (x.2.val : ℤ) * (P.q : ℤ) := by
        rw [ha'2, hb'1]; push_cast; ring
      rw [hk, hs, toPt_add_q P.q P.ν P.hqpos]
    refine ⟨fun j hj => ?_, ?_⟩
    · fin_cases j <;> dsimp only
      · change P.tetV idx x 0 ∈ _; rw [← hV3]; exact P.mem_verts_tet _ _ 3
      · exact absurd rfl hj
      · change P.tetV idx x 2 ∈ _; rw [← hV0]; exact P.mem_verts_tet _ _ 0
      · change P.tetV idx x 3 ∈ _; rw [← hV1]; exact P.mem_verts_tet _ _ 1
    · dsimp only [verts]
      rw [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, P.tetV_one]
      simp only [hfp_def]
      exact hnot_in_tet _ _ _ _ _ _ _ _ _ _
        ⟨by omega, by rw [abs_lt]; constructor <;> omega⟩
        ⟨by omega, by rw [abs_lt]; constructor <;> omega⟩
        ⟨by omega, by rw [abs_lt]; constructor <;> omega⟩
        ⟨by omega, by rw [abs_lt]; constructor <;> omega⟩
  · have hlast_idx : idx.val = P.L.length - 1 := by omega
    have hfp_last : fp = P.L[P.L.length - 1]'(by omega) := by dsimp [fp]; congr 1
    have ⟨ha'1, hb'2⟩ : fp.a' = 1 ∧ fp.b' = 2 := by
      rcases P.hL_last with ⟨h1, _⟩ | ⟨h1, h2⟩
      · rw [hfp_last] at ha'2; omega
      · rw [hfp_last]; exact ⟨h1, h2⟩
    have hab_q : 2 * fp.a + fp.b = P.q := by
      have := fp.abab; rw [ha'1, hb'2] at this; linarith
    have hv := htetV_gAdd idx (-(fp.a : ℤ)) (-(fp.a' : ℤ)) (P.hdvd_negA fp)
    have hV0 : P.tetV idx (gAdd P.p P.hqpos P.hνpos x (-fp.a) (-fp.a')) 0 = P.tetV idx x 3 := by
      rw [hv.1, P.tetV_three]; rw [hfp_def]
      have hk : (x.1.val : ℤ) + -(fp.a : ℤ) = ((x.1.val : ℤ) + (fp.a : ℤ) + (fp.b : ℤ)) + (-1 : ℤ) * (P.q : ℤ) := by
        have : 2 * (fp.a : ℤ) + (fp.b : ℤ) = (P.q : ℤ) := by exact_mod_cast hab_q
        linarith
      have hs : ((x.1.val : ℤ) * (P.p : ℤ) + (x.2.val : ℤ) * (P.q : ℤ)) + -(fp.a' : ℤ) =
          (x.1.val : ℤ) * (P.p : ℤ) + (x.2.val : ℤ) * (P.q : ℤ) + (fp.a' : ℤ) - (fp.b' : ℤ) := by
        rw [ha'1, hb'2]; push_cast; ring
      rw [hk, hs, toPt_add_q P.q P.ν P.hqpos]
    have hV1 : P.tetV idx (gAdd P.p P.hqpos P.hνpos x (-fp.a) (-fp.a')) 1 = P.tetV idx x 0 := by
      rw [hv.2.1, P.tetV_zero]; rw [hfp_def]; congr 1 <;> ring
    have hV3 : P.tetV idx (gAdd P.p P.hqpos P.hνpos x (-fp.a) (-fp.a')) 3 = P.tetV idx x 2 := by
      rw [hv.2.2.2, P.tetV_two]; rw [hfp_def]; congr 1 <;> ring
    refine ⟨fun j hj => ?_, ?_⟩
    · fin_cases j <;> dsimp only
      · change P.tetV idx x 0 ∈ _; rw [← hV1]; exact P.mem_verts_tet _ _ 1
      · exact absurd rfl hj
      · change P.tetV idx x 2 ∈ _; rw [← hV3]; exact P.mem_verts_tet _ _ 3
      · change P.tetV idx x 3 ∈ _; rw [← hV0]; exact P.mem_verts_tet _ _ 0
    · dsimp only [verts]
      rw [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, P.tetV_one]
      simp only [hfp_def]
      exact hnot_in_tet _ _ _ _ _ _ _ _ _ _
        ⟨by omega, by rw [abs_lt]; constructor <;> omega⟩
        ⟨by omega, by rw [abs_lt]; constructor <;> omega⟩
        ⟨by omega, by rw [abs_lt]; constructor <;> omega⟩
        ⟨by omega, by rw [abs_lt]; constructor <;> omega⟩

private lemma tetNb_face_1 (idx : Fin P.L.length) (x : Fin P.q × Fin P.ν) :
    (∀ j : Fin 4, j ≠ 1 → P.tetV idx x j ∈ P.verts (P.tetNb idx x 1)) ∧
    P.tetV idx x 1 ∉ P.verts (P.tetNb idx x 1) := by
  by_cases hnext : idx.val + 1 < P.L.length
  · by_cases hbeq : (P.L[idx.val + 1]'hnext).b = P.L[idx.val].b
    · exact P.tetNb_face_1_lt_right idx x hnext hbeq
    · exact P.tetNb_face_1_lt_left idx x hnext hbeq
  · exact P.tetNb_face_1_last idx x hnext

private lemma tetNb_face_2_lt_right (idx : Fin P.L.length) (x : Fin P.q × Fin P.ν)
    (hnext : idx.val + 1 < P.L.length) (hbeq : (P.L[idx.val + 1]'hnext).b = P.L[idx.val].b) :
    (∀ j : Fin 4, j ≠ 2 → P.tetV idx x j ∈ P.verts (P.tetNb idx x 2)) ∧
    P.tetV idx x 2 ∉ P.verts (P.tetNb idx x 2) := by
  dsimp only [tetNb]; rw [dif_pos hnext, if_pos hbeq]
  have hstep := (P.hstep_cases idx.val hnext).1 hbeq
  set fp := P.L[idx.val]; have hfp_def : P.L[idx.val] = fp := rfl
  set nxt := P.L[idx.val + 1]'hnext; have hnxt_def : P.L[idx.val + 1]'hnext = nxt := rfl
  have ⟨ha_eq, hb_eq, ha'_eq, hb'_eq⟩ := hstep
  have ha'_pos : 0 < fp.a' := fp.a'_pos
  have hb'_pos : 0 < fp.b' := fp.b'_pos
  have hab'_le : fp.a' + fp.b' ≤ P.q := fp.a'_plus_b'_le_q
  have ha'_ne_b' : fp.a' ≠ fp.b' := fp.a'_ne_b' P.hcop
  have hnxt_a'_pos : 0 < nxt.a' := nxt.a'_pos
  have hnxt_b'_pos : 0 < nxt.b' := nxt.b'_pos
  have hq := P.hq; have hν := P.hν
  have hqν3 : 3 * (P.q : ℤ) ≤ (P.q : ℤ) * (P.ν : ℤ) := by nlinarith
  have hv := P.tetV_gAdd x ⟨idx.val + 1, hnext⟩ (-(fp.b : ℤ)) (fp.b' : ℤ) (P.hdvd_negB fp)
  have hV1 : P.tetV ⟨idx.val + 1, hnext⟩ (gAdd P.p P.hqpos P.hνpos x (-fp.b) fp.b') 1 = P.tetV idx x 1 := by
    rw [hv.2.1, P.tetV_one]; dsimp only; rw [hnxt_def, hfp_def]; congr 1
    · have : (nxt.a : ℤ) = (fp.a : ℤ) + (fp.b : ℤ) := by exact_mod_cast ha_eq
      linarith
    · linarith
  have hV2 : P.tetV ⟨idx.val + 1, hnext⟩ (gAdd P.p P.hqpos P.hνpos x (-fp.b) fp.b') 2 = P.tetV idx x 0 := by
    rw [hv.2.2.1, P.tetV_zero]; dsimp only; rw [hnxt_def]; congr 1
    · have : (nxt.b : ℤ) = (fp.b : ℤ) := by exact_mod_cast hb_eq
      linarith
    · have : (nxt.b' : ℤ) = (fp.b' : ℤ) := by exact_mod_cast hb'_eq
      linarith
  have hV3 : P.tetV ⟨idx.val + 1, hnext⟩ (gAdd P.p P.hqpos P.hνpos x (-fp.b) fp.b') 3 = P.tetV idx x 3 := by
    rw [hv.2.2.2, P.tetV_three]; dsimp only; rw [hnxt_def, hfp_def]; congr 1
    · have : (nxt.a : ℤ) = (fp.a : ℤ) + (fp.b : ℤ) := by exact_mod_cast ha_eq
      have : (nxt.b : ℤ) = (fp.b : ℤ) := by exact_mod_cast hb_eq
      linarith
    · have : (nxt.b' : ℤ) = (fp.b' : ℤ) := by exact_mod_cast hb'_eq
      linarith
  refine ⟨fun j hj => ?_, ?_⟩
  · fin_cases j <;> dsimp only
    · change P.tetV idx x 0 ∈ _; rw [← hV2]; exact P.mem_verts_tet _ _ 2
    · change P.tetV idx x 1 ∈ _; rw [← hV1]; exact P.mem_verts_tet _ _ 1
    · exact absurd rfl hj
    · change P.tetV idx x 3 ∈ _; rw [← hV3]; exact P.mem_verts_tet _ _ 3
  · dsimp only [verts]
    rw [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, P.tetV_two]
    dsimp only; simp only [hfp_def, hnxt_def]
    exact P.not_in_tet _ _ _ _ _ _ _ _ _ _
      ⟨by omega, by rw [abs_lt]; constructor <;> omega⟩
      ⟨by omega, by rw [abs_lt]; constructor <;> omega⟩
      ⟨by omega, by rw [abs_lt]; constructor <;> omega⟩
      ⟨by omega, by rw [abs_lt]; constructor <;> omega⟩

private lemma tetNb_face_2_lt_left (idx : Fin P.L.length) (x : Fin P.q × Fin P.ν)
    (hnext : idx.val + 1 < P.L.length) (hbeq : (P.L[idx.val + 1]'hnext).b ≠ P.L[idx.val].b) :
    (∀ j : Fin 4, j ≠ 2 → P.tetV idx x j ∈ P.verts (P.tetNb idx x 2)) ∧
    P.tetV idx x 2 ∉ P.verts (P.tetNb idx x 2) := by
  dsimp only [tetNb]; rw [dif_pos hnext, if_neg hbeq]
  have hstep := (P.hstep_cases idx.val hnext).2 hbeq
  set fp := P.L[idx.val]; have hfp_def : P.L[idx.val] = fp := rfl
  set nxt := P.L[idx.val + 1]'hnext; have hnxt_def : P.L[idx.val + 1]'hnext = nxt := rfl
  have ⟨ha_eq, hb_eq, ha'_eq, hb'_eq⟩ := hstep
  have ha'_pos : 0 < fp.a' := fp.a'_pos
  have hb'_pos : 0 < fp.b' := fp.b'_pos
  have hab'_le : fp.a' + fp.b' ≤ P.q := fp.a'_plus_b'_le_q
  have ha'_ne_b' : fp.a' ≠ fp.b' := fp.a'_ne_b' P.hcop
  have hnxt_a'_pos : 0 < nxt.a' := nxt.a'_pos
  have hnxt_b'_pos : 0 < nxt.b' := nxt.b'_pos
  have hq := P.hq; have hν := P.hν
  have hqν3 : 3 * (P.q : ℤ) ≤ (P.q : ℤ) * (P.ν : ℤ) := by nlinarith
  have hV0 : P.tetV ⟨idx.val + 1, hnext⟩ x 0 = P.tetV idx x 0 := by rw [P.tetV_zero, P.tetV_zero]
  have hV1 : P.tetV ⟨idx.val + 1, hnext⟩ x 1 = P.tetV idx x 1 := by
    rw [P.tetV_one, P.tetV_one]; dsimp only; rw [hnxt_def, hfp_def]; congr 1
    · have : (nxt.a : ℤ) = (fp.a : ℤ) := by exact_mod_cast ha_eq
      linarith
    · have : (nxt.a' : ℤ) = (fp.a' : ℤ) := by exact_mod_cast ha'_eq
      linarith
  have hV2 : P.tetV ⟨idx.val + 1, hnext⟩ x 2 = P.tetV idx x 3 := by
    rw [P.tetV_two, P.tetV_three]; dsimp only; rw [hnxt_def, hfp_def]; congr 1
    · have : (nxt.b : ℤ) = (fp.a : ℤ) + (fp.b : ℤ) := by exact_mod_cast hb_eq
      linarith
    · linarith
  refine ⟨fun j hj => ?_, ?_⟩
  · fin_cases j <;> dsimp only
    · change P.tetV idx x 0 ∈ _; rw [← hV0]; exact P.mem_verts_tet _ _ 0
    · change P.tetV idx x 1 ∈ _; rw [← hV1]; exact P.mem_verts_tet _ _ 1
    · exact absurd rfl hj
    · change P.tetV idx x 3 ∈ _; rw [← hV2]; exact P.mem_verts_tet _ _ 2
  · dsimp only [verts]
    rw [P.tetV_zero, P.tetV_one, P.tetV_two, P.tetV_two, P.tetV_three]
    dsimp only; simp only [hfp_def, hnxt_def]
    exact P.not_in_tet _ _ _ _ _ _ _ _ _ _
      ⟨by omega, by rw [abs_lt]; constructor <;> omega⟩
      ⟨by omega, by rw [abs_lt]; constructor <;> omega⟩
      ⟨by omega, by rw [abs_lt]; constructor <;> omega⟩
      ⟨by omega, by rw [abs_lt]; constructor <;> omega⟩

private lemma tetNb_face_2_last (idx : Fin P.L.length) (x : Fin P.q × Fin P.ν)
    (hnext : ¬ idx.val + 1 < P.L.length) :
    (∀ j : Fin 4, j ≠ 2 → P.tetV idx x j ∈ P.verts (P.tetNb idx x 2)) ∧
    P.tetV idx x 2 ∉ P.verts (P.tetNb idx x 2) := by
  dsimp only [tetNb]
  set fp := P.L[idx.val]
  have hfp_def : P.L[idx.val] = fp := rfl
  let k₀ : ℤ := x.1.val
  let s₀ : ℤ := (x.1.val : ℤ) * (P.p : ℤ) + (x.2.val : ℤ) * (P.q : ℤ)
  have htetV_gAdd := P.tetV_gAdd x
  have hnot_in_tet := P.not_in_tet
  have ha'_pos : 0 < fp.a' := fp.a'_pos
  have hb'_pos : 0 < fp.b' := fp.b'_pos
  have hab'_le : fp.a' + fp.b' ≤ P.q := fp.a'_plus_b'_le_q
  have ha'_ne_b' : fp.a' ≠ fp.b' := fp.a'_ne_b' P.hcop
  have hq := P.hq; have hν := P.hν
  have hqν3 : 3 * (P.q : ℤ) ≤ (P.q : ℤ) * (P.ν : ℤ) := by nlinarith
  rw [dif_neg hnext]
  split_ifs with ha'2
  · have hlast_idx : idx.val = P.L.length - 1 := by omega
    have hfp_last : fp = P.L[P.L.length - 1]'(by omega) := by dsimp [fp]; congr 1
    have hb'1 : fp.b' = 1 := by
      rcases P.hL_last with ⟨_, h2⟩ | ⟨h1, _⟩
      · rw [hfp_last]; exact h2
      · rw [hfp_last] at ha'2; omega
    have hab_q : fp.a + 2 * fp.b = P.q := by
      have := fp.abab; rw [ha'2, hb'1] at this; linarith
    have hv := htetV_gAdd idx (-(fp.b : ℤ)) (fp.b' : ℤ) (P.hdvd_negB fp)
    have hV0 : P.tetV idx (gAdd P.p P.hqpos P.hνpos x (-fp.b) fp.b') 0 = P.tetV idx x 3 := by
      rw [hv.1, P.tetV_three]; rw [hfp_def]
      have hk : (x.1.val : ℤ) + -(fp.b : ℤ) = ((x.1.val : ℤ) + (fp.a : ℤ) + (fp.b : ℤ)) + (-1 : ℤ) * (P.q : ℤ) := by
        have : (fp.a : ℤ) + 2 * (fp.b : ℤ) = (P.q : ℤ) := by exact_mod_cast hab_q
        linarith
      have hs : ((x.1.val : ℤ) * (P.p : ℤ) + (x.2.val : ℤ) * (P.q : ℤ)) + (fp.b' : ℤ) =
          (x.1.val : ℤ) * (P.p : ℤ) + (x.2.val : ℤ) * (P.q : ℤ) + (fp.a' : ℤ) - (fp.b' : ℤ) := by
        rw [ha'2, hb'1]; push_cast; ring
      rw [hk, hs, toPt_add_q P.q P.ν P.hqpos]
    have hV2 : P.tetV idx (gAdd P.p P.hqpos P.hνpos x (-fp.b) fp.b') 2 = P.tetV idx x 0 := by
      rw [hv.2.2.1, P.tetV_zero]; rw [hfp_def]; congr 1 <;> ring
    have hV3 : P.tetV idx (gAdd P.p P.hqpos P.hνpos x (-fp.b) fp.b') 3 = P.tetV idx x 1 := by
      rw [hv.2.2.2, P.tetV_one]; rw [hfp_def]; congr 1 <;> ring
    refine ⟨fun j hj => ?_, ?_⟩
    · fin_cases j <;> dsimp only
      · change P.tetV idx x 0 ∈ _; rw [← hV2]; exact P.mem_verts_tet _ _ 2
      · change P.tetV idx x 1 ∈ _; rw [← hV3]; exact P.mem_verts_tet _ _ 3
      · exact absurd rfl hj
      · change P.tetV idx x 3 ∈ _; rw [← hV0]; exact P.mem_verts_tet _ _ 0
    · dsimp only [verts]
      rw [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, P.tetV_two]
      simp only [hfp_def]
      exact hnot_in_tet _ _ _ _ _ _ _ _ _ _
        ⟨by omega, by rw [abs_lt]; constructor <;> omega⟩
        ⟨by omega, by rw [abs_lt]; constructor <;> omega⟩
        ⟨by omega, by rw [abs_lt]; constructor <;> omega⟩
        ⟨by omega, by rw [abs_lt]; constructor <;> omega⟩
  · have hlast_idx : idx.val = P.L.length - 1 := by omega
    have hfp_last : fp = P.L[P.L.length - 1]'(by omega) := by dsimp [fp]; congr 1
    have ⟨ha'1, hb'2⟩ : fp.a' = 1 ∧ fp.b' = 2 := by
      rcases P.hL_last with ⟨h1, _⟩ | ⟨h1, h2⟩
      · rw [hfp_last] at ha'2; omega
      · rw [hfp_last]; exact ⟨h1, h2⟩
    have hab_q : 2 * fp.a + fp.b = P.q := by
      have := fp.abab; rw [ha'1, hb'2] at this; linarith
    have hv := htetV_gAdd idx (fp.a : ℤ) (fp.a' : ℤ) (P.hdvd_A fp)
    have hV0 : P.tetV idx (gAdd P.p P.hqpos P.hνpos x fp.a fp.a') 0 = P.tetV idx x 1 := hv.1
    have hV2 : P.tetV idx (gAdd P.p P.hqpos P.hνpos x fp.a fp.a') 2 = P.tetV idx x 3 := by
      rw [hv.2.2.1, P.tetV_three]
    have hV3 : P.tetV idx (gAdd P.p P.hqpos P.hνpos x fp.a fp.a') 3 = P.tetV idx x 0 := by
      rw [hv.2.2.2, P.tetV_zero]; rw [hfp_def]
      have hk : (x.1.val : ℤ) + (fp.a : ℤ) + (fp.a : ℤ) + (fp.b : ℤ) = (x.1.val : ℤ) + 1 * (P.q : ℤ) := by
        have : 2 * (fp.a : ℤ) + (fp.b : ℤ) = (P.q : ℤ) := by exact_mod_cast hab_q
        linarith
      have hs : ((x.1.val : ℤ) * (P.p : ℤ) + (x.2.val : ℤ) * (P.q : ℤ)) + (fp.a' : ℤ) + (fp.a' : ℤ) - (fp.b' : ℤ) =
          (x.1.val : ℤ) * (P.p : ℤ) + (x.2.val : ℤ) * (P.q : ℤ) := by
        rw [ha'1, hb'2]; push_cast; ring
      rw [hk, hs, toPt_add_q P.q P.ν P.hqpos]
    refine ⟨fun j hj => ?_, ?_⟩
    · fin_cases j <;> dsimp only
      · change P.tetV idx x 0 ∈ _; rw [← hV3]; exact P.mem_verts_tet _ _ 3
      · change P.tetV idx x 1 ∈ _; rw [← hV0]; exact P.mem_verts_tet _ _ 0
      · exact absurd rfl hj
      · change P.tetV idx x 3 ∈ _; rw [← hV2]; exact P.mem_verts_tet _ _ 2
    · dsimp only [verts]
      rw [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, P.tetV_two]
      simp only [hfp_def]
      exact hnot_in_tet _ _ _ _ _ _ _ _ _ _
        ⟨by omega, by rw [abs_lt]; constructor <;> omega⟩
        ⟨by omega, by rw [abs_lt]; constructor <;> omega⟩
        ⟨by omega, by rw [abs_lt]; constructor <;> omega⟩
        ⟨by omega, by rw [abs_lt]; constructor <;> omega⟩

private lemma tetNb_face_2 (idx : Fin P.L.length) (x : Fin P.q × Fin P.ν) :
    (∀ j : Fin 4, j ≠ 2 → P.tetV idx x j ∈ P.verts (P.tetNb idx x 2)) ∧
    P.tetV idx x 2 ∉ P.verts (P.tetNb idx x 2) := by
  by_cases hnext : idx.val + 1 < P.L.length
  · by_cases hbeq : (P.L[idx.val + 1]'hnext).b = P.L[idx.val].b
    · exact P.tetNb_face_2_lt_right idx x hnext hbeq
    · exact P.tetNb_face_2_lt_left idx x hnext hbeq
  · exact P.tetNb_face_2_last idx x hnext

private lemma tetNb_face_3_zero (idx : Fin P.L.length) (x : Fin P.q × Fin P.ν) (h0 : idx.val = 0) :
    (∀ j : Fin 4, j ≠ 3 → P.tetV idx x j ∈ P.verts (P.tetNb idx x 3)) ∧
    P.tetV idx x 3 ∉ P.verts (P.tetNb idx x 3) := by
  dsimp only [tetNb]; rw [dif_pos h0]
  set fp := P.L[idx.val]
  let k₀ : ℤ := x.1.val
  let s₀ : ℤ := (x.1.val : ℤ) * (P.p : ℤ) + (x.2.val : ℤ) * (P.q : ℤ)
  have hmem_anti := P.mem_anti_iff
  have hq := P.hq
  have hfp : fp = P.fp₀ := by dsimp [fp]; simp [h0, P.hL_head]
  have ha1 : fp.a = 1 := by rw [hfp]; rfl
  have hb1 : fp.b = 1 := by rw [hfp]; rfl
  have hmem_v : ∀ j : Fin 4, j ≠ 3 → P.tetV idx x j ∈ P.verts (CellIdx.anti x.1) := by
    intro j hj
    fin_cases j <;> dsimp only
    · change P.tetV idx x 0 ∈ _
      rw [show P.tetV idx x 0 = toPt P.q P.ν k₀ s₀ by rfl]
      rw [hmem_anti _ _ _ (P.hgamma_dvd x)]
      left; exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast x.1.isLt)
    · change P.tetV idx x 1 ∈ _
      rw [show P.tetV idx x 1 = toPt P.q P.ν (k₀ + 1) (s₀ + fp.a') by simp [tetV, k₀, s₀, fp, ha1]]
      rw [hmem_anti _ _ _ (by rcases P.hdvd_A fp with ⟨t, ht⟩; rw [ha1] at ht; exact ⟨(x.2.val : ℤ) + t, by dsimp [k₀, s₀]; linear_combination ht⟩)]
      right; dsimp [k₀]
    · change P.tetV idx x 2 ∈ _
      rw [show P.tetV idx x 2 = toPt P.q P.ν (k₀ + 1) (s₀ - fp.b') by simp [tetV, k₀, s₀, fp, hb1]]
      rw [hmem_anti _ _ _ (by rcases P.hdvd_B fp with ⟨t, ht⟩; rw [hb1] at ht; exact ⟨(x.2.val : ℤ) + t, by dsimp [k₀, s₀]; linear_combination ht⟩)]
      right; dsimp [k₀]
    · exact absurd rfl hj
  refine ⟨hmem_v, ?_⟩
  rw [show P.tetV idx x 3 = toPt P.q P.ν (k₀ + 2) (s₀ + fp.a' - fp.b') by simp [tetV, k₀, s₀, fp, ha1, hb1]; try ring_nf]
  rw [hmem_anti _ _ _ (by rcases P.hdvd_AB fp with ⟨t, ht⟩; rw [ha1, hb1] at ht; exact ⟨(x.2.val : ℤ) + t, by dsimp [k₀, s₀]; linear_combination ht⟩)]
  have hmod2 : (k₀ + 2) % (P.q : ℤ) = (((x.1.val + 2) % P.q : ℕ) : ℤ) := by dsimp [k₀]
  rw [hmod2]
  have hx1 := x.1.isLt
  rintro (h | h)
  · have hN : (x.1.val + 2) % P.q = x.1.val := by exact_mod_cast h
    by_cases hlt : x.1.val + 2 < P.q
    · rw [Nat.mod_eq_of_lt hlt] at hN; omega
    · have : (x.1.val + 2) % P.q = x.1.val + 2 - P.q := by
        have h1 : x.1.val + 2 = (x.1.val + 2 - P.q) + P.q := by omega
        conv_lhs => rw [h1]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [this] at hN; omega
  · have hN : (x.1.val + 2) % P.q = (x.1.val + 1) % P.q := by exact_mod_cast h
    by_cases hlt : x.1.val + 2 < P.q
    · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)] at hN; omega
    · by_cases hlt1 : x.1.val + 1 < P.q
      · have : x.1.val + 2 = P.q := by omega
        rw [this, Nat.mod_self, Nat.mod_eq_of_lt hlt1] at hN; omega
      · have : x.1.val + 1 = P.q := by omega
        have h2 : x.1.val + 2 = 1 + P.q := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), this, Nat.mod_self] at hN; omega

private lemma tetNb_face_3_pos_right (idx : Fin P.L.length) (x : Fin P.q × Fin P.ν)
    (h0 : idx.val ≠ 0) (hbeq : P.L[idx.val].b = (P.L[idx.val - 1]'(by omega)).b) :
    (∀ j : Fin 4, j ≠ 3 → P.tetV idx x j ∈ P.verts (P.tetNb idx x 3)) ∧
    P.tetV idx x 3 ∉ P.verts (P.tetNb idx x 3) := by
  dsimp only [tetNb]; rw [dif_neg h0]
  have hi_lt : (idx.val - 1) + 1 < P.L.length := by omega
  have hidx_eq : P.L[(idx.val - 1) + 1]'hi_lt = P.L[idx.val] := by congr 1; omega
  have hstep := (P.hstep_cases (idx.val - 1) hi_lt).1 (by rw [hidx_eq]; exact hbeq)
  rw [hidx_eq] at hstep
  set fp := P.L[idx.val]; have hfp_def : P.L[idx.val] = fp := rfl
  set prev := P.L[idx.val - 1]'(by omega); have hprev_def : P.L[idx.val - 1]'(by omega) = prev := rfl
  have ⟨ha_eq, hb_eq, ha'_eq, hb'_eq⟩ := hstep
  have ha'_pos : 0 < fp.a' := fp.a'_pos
  have hb'_pos : 0 < fp.b' := fp.b'_pos
  have hab'_le : fp.a' + fp.b' ≤ P.q := fp.a'_plus_b'_le_q
  have ha'_ne_b' : fp.a' ≠ fp.b' := fp.a'_ne_b' P.hcop
  have hprev_a'_pos : 0 < prev.a' := prev.a'_pos
  have hprev_b'_pos : 0 < prev.b' := prev.b'_pos
  have hprev_ab'_le : prev.a' + prev.b' ≤ P.q := prev.a'_plus_b'_le_q
  have hq := P.hq; have hν := P.hν
  have hqν3 : 3 * (P.q : ℤ) ≤ (P.q : ℤ) * (P.ν : ℤ) := by nlinarith
  have hV0 : P.tetV ⟨idx.val - 1, by omega⟩ x 0 = P.tetV idx x 0 := by rw [P.tetV_zero, P.tetV_zero]
  have hV2 : P.tetV ⟨idx.val - 1, by omega⟩ x 2 = P.tetV idx x 2 := by
    rw [P.tetV_two, P.tetV_two]; dsimp only; rw [hprev_def, hfp_def]; congr 1
    · have : (fp.b : ℤ) = (prev.b : ℤ) := by exact_mod_cast hb_eq
      linarith
    · have : (fp.b' : ℤ) = (prev.b' : ℤ) := by exact_mod_cast hb'_eq
      linarith
  have hV3 : P.tetV ⟨idx.val - 1, by omega⟩ x 3 = P.tetV idx x 1 := by
    rw [P.tetV_three, P.tetV_one]; dsimp only; rw [hprev_def, hfp_def]; congr 1
    · have : (fp.a : ℤ) = (prev.a : ℤ) + (prev.b : ℤ) := by exact_mod_cast ha_eq
      linarith
    · linarith
  refine ⟨fun j hj => ?_, ?_⟩
  · fin_cases j <;> dsimp only
    · change P.tetV idx x 0 ∈ _; rw [← hV0]; exact P.mem_verts_tet _ _ 0
    · change P.tetV idx x 1 ∈ _; rw [← hV3]; exact P.mem_verts_tet _ _ 3
    · change P.tetV idx x 2 ∈ _; rw [← hV2]; exact P.mem_verts_tet _ _ 2
    · exact absurd rfl hj
  · dsimp only [verts]
    rw [P.tetV_zero, P.tetV_one, P.tetV_two, P.tetV_three, P.tetV_three]
    dsimp only; simp only [hfp_def, hprev_def]
    exact P.not_in_tet _ _ _ _ _ _ _ _ _ _
      ⟨by omega, by rw [abs_lt]; constructor <;> omega⟩
      ⟨by omega, by rw [abs_lt]; constructor <;> omega⟩
      ⟨by omega, by rw [abs_lt]; constructor <;> omega⟩
      ⟨by omega, by rw [abs_lt]; constructor <;> omega⟩

private lemma tetNb_face_3_pos_left (idx : Fin P.L.length) (x : Fin P.q × Fin P.ν)
    (h0 : idx.val ≠ 0) (hbeq : P.L[idx.val].b ≠ (P.L[idx.val - 1]'(by omega)).b) :
    (∀ j : Fin 4, j ≠ 3 → P.tetV idx x j ∈ P.verts (P.tetNb idx x 3)) ∧
    P.tetV idx x 3 ∉ P.verts (P.tetNb idx x 3) := by
  dsimp only [tetNb]; rw [dif_neg h0]
  have hi_lt : (idx.val - 1) + 1 < P.L.length := by omega
  have hidx_eq : P.L[(idx.val - 1) + 1]'hi_lt = P.L[idx.val] := by congr 1; omega
  have hstep := (P.hstep_cases (idx.val - 1) hi_lt).2 (by rw [hidx_eq]; exact hbeq)
  rw [hidx_eq] at hstep
  set fp := P.L[idx.val]; have hfp_def : P.L[idx.val] = fp := rfl
  set prev := P.L[idx.val - 1]'(by omega); have hprev_def : P.L[idx.val - 1]'(by omega) = prev := rfl
  have ⟨ha_eq, hb_eq, ha'_eq, hb'_eq⟩ := hstep
  have ha'_pos : 0 < fp.a' := fp.a'_pos
  have hb'_pos : 0 < fp.b' := fp.b'_pos
  have hab'_le : fp.a' + fp.b' ≤ P.q := fp.a'_plus_b'_le_q
  have ha'_ne_b' : fp.a' ≠ fp.b' := fp.a'_ne_b' P.hcop
  have hprev_a'_pos : 0 < prev.a' := prev.a'_pos
  have hprev_b'_pos : 0 < prev.b' := prev.b'_pos
  have hprev_ab'_le : prev.a' + prev.b' ≤ P.q := prev.a'_plus_b'_le_q
  have hq := P.hq; have hν := P.hν
  have hqν3 : 3 * (P.q : ℤ) ≤ (P.q : ℤ) * (P.ν : ℤ) := by nlinarith
  have hV0 : P.tetV ⟨idx.val - 1, by omega⟩ x 0 = P.tetV idx x 0 := by rw [P.tetV_zero, P.tetV_zero]
  have hV1 : P.tetV ⟨idx.val - 1, by omega⟩ x 1 = P.tetV idx x 1 := by
    rw [P.tetV_one, P.tetV_one]; dsimp only; rw [hprev_def, hfp_def]; congr 1
    · have : (fp.a : ℤ) = (prev.a : ℤ) := by exact_mod_cast ha_eq
      linarith
    · have : (fp.a' : ℤ) = (prev.a' : ℤ) := by exact_mod_cast ha'_eq
      linarith
  have hV3 : P.tetV ⟨idx.val - 1, by omega⟩ x 3 = P.tetV idx x 2 := by
    rw [P.tetV_three, P.tetV_two]; dsimp only; rw [hprev_def, hfp_def]; congr 1
    · have : (fp.b : ℤ) = (prev.a : ℤ) + (prev.b : ℤ) := by exact_mod_cast hb_eq
      linarith
    · linarith
  refine ⟨fun j hj => ?_, ?_⟩
  · fin_cases j <;> dsimp only
    · change P.tetV idx x 0 ∈ _; rw [← hV0]; exact P.mem_verts_tet _ _ 0
    · change P.tetV idx x 1 ∈ _; rw [← hV1]; exact P.mem_verts_tet _ _ 1
    · change P.tetV idx x 2 ∈ _; rw [← hV3]; exact P.mem_verts_tet _ _ 3
    · exact absurd rfl hj
  · dsimp only [verts]
    rw [P.tetV_zero, P.tetV_one, P.tetV_two, P.tetV_three, P.tetV_three]
    dsimp only; simp only [hfp_def, hprev_def]
    exact P.not_in_tet _ _ _ _ _ _ _ _ _ _
      ⟨by omega, by rw [abs_lt]; constructor <;> omega⟩
      ⟨by omega, by rw [abs_lt]; constructor <;> omega⟩
      ⟨by omega, by rw [abs_lt]; constructor <;> omega⟩
      ⟨by omega, by rw [abs_lt]; constructor <;> omega⟩

private lemma tetNb_face_3 (idx : Fin P.L.length) (x : Fin P.q × Fin P.ν) :
    (∀ j : Fin 4, j ≠ 3 → P.tetV idx x j ∈ P.verts (P.tetNb idx x 3)) ∧
    P.tetV idx x 3 ∉ P.verts (P.tetNb idx x 3) := by
  by_cases h0 : idx.val = 0
  · exact P.tetNb_face_3_zero idx x h0
  · by_cases hbeq : P.L[idx.val].b = (P.L[idx.val - 1]'(by omega)).b
    · exact P.tetNb_face_3_pos_right idx x h0 hbeq
    · exact P.tetNb_face_3_pos_left idx x h0 hbeq

private lemma tetNb_face (idx : Fin P.L.length) (x : Fin P.q × Fin P.ν) (i : Fin 4) :
    (∀ j : Fin 4, j ≠ i → P.tetV idx x j ∈ P.verts (P.tetNb idx x i)) ∧
    P.tetV idx x i ∉ P.verts (P.tetNb idx x i) := by
  fin_cases i
  · exact P.tetNb_face_0 idx x
  · exact P.tetNb_face_1 idx x
  · exact P.tetNb_face_2 idx x
  · exact P.tetNb_face_3 idx x

private lemma nonempty_interior :
    ∃ c₀ : CellIdx P.q P.ν P.L.length, ∃ v₀ : Fin 4 → ℝ,
      0 < P.func c₀ ⬝ᵥ v₀ ∧ ∀ c' ∈ P.neighbors c₀, 0 < (P.func c₀ - P.func c') ⬝ᵥ v₀ := by
  let idx0 : Fin P.L.length := ⟨0, P.hL_len_pos⟩
  let x0 : Fin P.q × Fin P.ν := (⟨0, P.hqpos⟩, ⟨0, P.hνpos⟩)
  let c₀ : CellIdx P.q P.ν P.L.length := CellIdx.tet idx0 x0
  let v₀ : Fin 4 → ℝ := ∑ j : Fin 4, P.tetV idx0 x0 j
  refine ⟨c₀, v₀, ?_, ?_⟩
  · dsimp [v₀]
    rw [dotProduct_sum]
    have : ∑ j : Fin 4, P.func c₀ ⬝ᵥ P.tetV idx0 x0 j = ∑ _j : Fin 4, (1 : ℝ) :=
      Finset.sum_congr rfl fun j _ => P.func_eq c₀ _ (by fin_cases j <;> simp [c₀, verts])
    rw [this]; norm_num
  · intro c' hc'
    simp only [c₀, neighbors, Finset.mem_insert, Finset.mem_singleton] at hc'
    have hex_i : ∃ i : Fin 4, c' = P.tetNb idx0 x0 i := by
      rcases hc' with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    rcases hex_i with ⟨i, rfl⟩
    dsimp [v₀]
    rw [dotProduct_sum]
    have hpos_i : 0 < (P.func c₀ - P.func (P.tetNb idx0 x0 i)) ⬝ᵥ P.tetV idx0 x0 i := by
      rw [sub_dotProduct, P.func_eq c₀ _ (by fin_cases i <;> simp [c₀, verts])]
      have hlt := P.func_lt (P.tetNb idx0 x0 i) (P.tetV idx0 x0 i)
        (P.verts_subset_Γ c₀ (by fin_cases i <;> simp [c₀, verts])) (P.tetNb_face idx0 x0 i).2
      linarith
    have hnonneg : ∀ j : Fin 4, 0 ≤ (P.func c₀ - P.func (P.tetNb idx0 x0 i)) ⬝ᵥ P.tetV idx0 x0 j := by
      intro j
      rw [sub_dotProduct, P.func_eq c₀ _ (by fin_cases j <;> simp [c₀, verts])]
      have hle := (P.func_spec (P.tetNb idx0 x0 i) (P.tetV idx0 x0 j)
        (P.verts_subset_Γ c₀ (by fin_cases j <;> simp [c₀, verts]))).1
      linarith
    have hsum_gt : ∑ _j : Fin 4, (0 : ℝ) < ∑ j : Fin 4, (P.func c₀ - P.func (P.tetNb idx0 x0 i)) ⬝ᵥ P.tetV idx0 x0 j :=
      Finset.sum_lt_sum (fun j _ => hnonneg j) ⟨i, Finset.mem_univ i, hpos_i⟩
    simpa using hsum_gt

private lemma neighbors_symm (c c' : CellIdx P.q P.ν P.L.length) (hc' : c' ∈ P.neighbors c) :
    c ∈ P.neighbors c' := by
  cases c with
  | tet idx x =>
    simp only [neighbors, Finset.mem_insert, Finset.mem_singleton] at hc'
    let fp := P.L[idx.val]
    rcases hc' with rfl | rfl | rfl | rfl
    · -- c' = tetNb idx x 0
      dsimp only [tetNb]
      split_ifs with h0 hbeq
      · simp only [neighbors, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        right; refine ⟨x.2, ?_⟩
        rw [finSub1_finAdd1]
        congr 1; exact Fin.ext h0.symm
      · set prev := P.L[idx.val - 1]'(by omega)
        have hi_lt : (idx.val - 1) + 1 < P.L.length := by omega
        have hidx_eq : P.L[(idx.val - 1) + 1]'hi_lt = fp := by dsimp [fp]; congr 1; omega
        simp only [neighbors, Finset.mem_insert, Finset.mem_singleton]
        right; right; left
        dsimp only [tetNb]
        rw [dif_pos hi_lt, if_pos (by rw [hidx_eq]; exact hbeq)]
        congr 1
        · exact Fin.ext (by dsimp only; omega)
        · rw [gAdd_gAdd P.p P.hq P.hν x (P.hdvd_B prev) (P.hdvd_negB prev)]
          convert (gAdd_zero P.p P.hq P.hν x).symm using 2 <;> ring
      · set prev := P.L[idx.val - 1]'(by omega)
        have hi_lt : (idx.val - 1) + 1 < P.L.length := by omega
        have hidx_eq : P.L[(idx.val - 1) + 1]'hi_lt = fp := by dsimp [fp]; congr 1; omega
        simp only [neighbors, Finset.mem_insert, Finset.mem_singleton]
        right; left
        dsimp only [tetNb]
        rw [dif_pos hi_lt, if_neg (by rw [hidx_eq]; exact hbeq)]
        congr 1
        · exact Fin.ext (by dsimp only; omega)
        · rw [gAdd_gAdd P.p P.hq P.hν x (P.hdvd_A prev) (P.hdvd_negA prev)]
          convert (gAdd_zero P.p P.hq P.hν x).symm using 2 <;> ring
    · -- c' = tetNb idx x 1
      dsimp only [tetNb]
      split_ifs with hnext hbeq ha'2
      · simp only [neighbors, Finset.mem_insert, Finset.mem_singleton]
        right; right; right
        dsimp only [tetNb]
        rw [dif_neg (by omega)]
        congr 1
      · simp only [neighbors, Finset.mem_insert, Finset.mem_singleton]
        left
        dsimp only [tetNb]
        rw [dif_neg (by omega)]
        have hprev_eq : P.L[idx.val + 1 - 1]'(by omega) = fp := by dsimp [fp]
        rw [if_neg (by rw [hprev_eq]; exact hbeq)]
        congr 1
        rw [hprev_eq, gAdd_gAdd P.p P.hq P.hν x (P.hdvd_negA fp) (P.hdvd_A fp)]
        convert (gAdd_zero P.p P.hq P.hν x).symm using 2 <;> ring
      · simp only [neighbors, Finset.mem_insert, Finset.mem_singleton]
        right; right; left
        dsimp only [tetNb]
        rw [dif_neg hnext, if_pos ha'2]
        congr 1
        rw [gAdd_gAdd P.p P.hq P.hν x (P.hdvd_B fp) (P.hdvd_negB fp)]
        convert (gAdd_zero P.p P.hq P.hν x).symm using 2 <;> ring
      · simp only [neighbors, Finset.mem_insert, Finset.mem_singleton]
        right; right; left
        dsimp only [tetNb]
        rw [dif_neg hnext, if_neg ha'2]
        congr 1
        rw [gAdd_gAdd P.p P.hq P.hν x (P.hdvd_negA fp) (P.hdvd_A fp)]
        convert (gAdd_zero P.p P.hq P.hν x).symm using 2 <;> ring
    · -- c' = tetNb idx x 2
      dsimp only [tetNb]
      split_ifs with hnext hbeq ha'2
      · simp only [neighbors, Finset.mem_insert, Finset.mem_singleton]
        left
        dsimp only [tetNb]
        rw [dif_neg (by omega)]
        have hprev_eq : P.L[idx.val + 1 - 1]'(by omega) = fp := by dsimp [fp]
        rw [if_pos (by rw [hprev_eq]; exact hbeq)]
        congr 1
        rw [hprev_eq, gAdd_gAdd P.p P.hq P.hν x (P.hdvd_negB fp) (P.hdvd_B fp)]
        convert (gAdd_zero P.p P.hq P.hν x).symm using 2 <;> ring
      · simp only [neighbors, Finset.mem_insert, Finset.mem_singleton]
        right; right; right
        dsimp only [tetNb]
        rw [dif_neg (by omega)]
        congr 1
      · simp only [neighbors, Finset.mem_insert, Finset.mem_singleton]
        right; left
        dsimp only [tetNb]
        rw [dif_neg hnext, if_pos ha'2]
        congr 1
        rw [gAdd_gAdd P.p P.hq P.hν x (P.hdvd_negB fp) (P.hdvd_B fp)]
        convert (gAdd_zero P.p P.hq P.hν x).symm using 2 <;> ring
      · simp only [neighbors, Finset.mem_insert, Finset.mem_singleton]
        right; left
        dsimp only [tetNb]
        rw [dif_neg hnext, if_neg ha'2]
        congr 1
        rw [gAdd_gAdd P.p P.hq P.hν x (P.hdvd_A fp) (P.hdvd_negA fp)]
        convert (gAdd_zero P.p P.hq P.hν x).symm using 2 <;> ring
    · -- c' = tetNb idx x 3
      dsimp only [tetNb]
      split_ifs with h0
      · simp only [neighbors, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        left; right; refine ⟨x.2, ?_⟩
        congr 1; exact Fin.ext h0.symm
      · set prev := P.L[idx.val - 1]'(by omega)
        have hi_lt : (idx.val - 1) + 1 < P.L.length := by omega
        have hidx_eq : P.L[(idx.val - 1) + 1]'hi_lt = fp := by dsimp [fp]; congr 1; omega
        simp only [neighbors, Finset.mem_insert, Finset.mem_singleton]
        by_cases hbeq : fp.b = prev.b
        · right; left; dsimp only [tetNb]
          rw [dif_pos hi_lt, if_pos (by rw [hidx_eq]; exact hbeq)]
          congr 1; exact Fin.ext (by dsimp only; omega)
        · right; right; left; dsimp only [tetNb]
          rw [dif_pos hi_lt, if_neg (by rw [hidx_eq]; exact hbeq)]
          congr 1; exact Fin.ext (by dsimp only; omega)
  | anti k =>
    simp only [neighbors, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and] at hc'
    rcases hc' with ((rfl | rfl) | ⟨r, rfl⟩) | ⟨r, rfl⟩
    · simp only [neighbors, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      left; left; right; rw [finAdd1_finSub1]
    · simp only [neighbors, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      left; left; left; rw [finSub1_finAdd1]
    · simp only [neighbors, Finset.mem_insert, Finset.mem_singleton]
      right; right; right; simp [tetNb]
    · simp only [neighbors, Finset.mem_insert, Finset.mem_singleton]
      left; simp [tetNb, finAdd1_finSub1]

private lemma tet_li (idx : Fin P.L.length) (x : Fin P.q × Fin P.ν) :
    LinearIndependent ℝ (P.tetV idx x) := by
  let fp := P.L[idx.val]
  let k₀ : ℤ := x.1.val
  let s₀ : ℤ := (x.1.val : ℤ) * (P.p : ℤ) + (x.2.val : ℤ) * (P.q : ℤ)
  let R := rotEquiv (2 * Real.pi * (k₀ : ℝ) / (P.q : ℝ)) (2 * Real.pi * (s₀ : ℝ) / ((P.q : ℝ) * (P.ν : ℝ)))
  have hcomp : P.tetV idx x = R ∘ ![toPt P.q P.ν 0 0, toPt P.q P.ν (fp.a : ℤ) (fp.a' : ℤ),
      toPt P.q P.ν (fp.b : ℤ) (-(fp.b' : ℤ)),
      toPt P.q P.ν ((fp.a : ℤ) + (fp.b : ℤ)) ((fp.a' : ℤ) - (fp.b' : ℤ))] := by
    ext i j
    fin_cases i
    · change toPt P.q P.ν k₀ s₀ j = (rotVec _ _ (toPt P.q P.ν 0 0)) j
      rw [rotVec_toPt]; exact congrFun (congrArg₂ (toPt P.q P.ν) (by ring) (by ring)) j
    · change toPt P.q P.ν (k₀ + fp.a) (s₀ + fp.a') j = (rotVec _ _ (toPt P.q P.ν fp.a fp.a')) j
      rw [rotVec_toPt]; exact congrFun (congrArg₂ (toPt P.q P.ν) (by ring) (by ring)) j
    · change toPt P.q P.ν (k₀ + fp.b) (s₀ - fp.b') j = (rotVec _ _ (toPt P.q P.ν fp.b (-fp.b'))) j
      rw [rotVec_toPt]; exact congrFun (congrArg₂ (toPt P.q P.ν) (by ring) (by ring)) j
    · change toPt P.q P.ν (k₀ + fp.a + fp.b) (s₀ + fp.a' - fp.b') j =
          (rotVec _ _ (toPt P.q P.ν (fp.a + fp.b) (fp.a' - fp.b'))) j
      rw [rotVec_toPt]; exact congrFun (congrArg₂ (toPt P.q P.ν) (by ring) (by ring)) j
  rw [hcomp]
  exact (fp.tet_linearIndependent P.hq P.hν).map' R.toLinearMap R.ker

private lemma hrep_tet (idx : Fin P.L.length) (x : Fin P.q × Fin P.ν) (p_vec : Fin 4 → ℝ)
    (hp_pos : 0 < P.func (CellIdx.tet idx x) ⬝ᵥ p_vec)
    (hp_nb : ∀ c' ∈ P.neighbors (CellIdx.tet idx x), 0 ≤ (P.func (CellIdx.tet idx x) - P.func c') ⬝ᵥ p_vec) :
    ∃ t : ℝ, 0 < t ∧ ∃ y ∈ convexHull ℝ (P.verts (CellIdx.tet idx x) : Set (Fin 4 → ℝ)), p_vec = t • y := by
  let B : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank (P.tet_li idx x) (by simp)
  have hB_apply : ∀ j : Fin 4, B j = P.tetV idx x j := fun j =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank (P.tet_li idx x) (by simp)) j
  let coeff : Fin 4 → ℝ := fun j => B.repr p_vec j
  have hp_expand : p_vec = ∑ j : Fin 4, coeff j • P.tetV idx x j := by
    have h := (B.sum_repr p_vec).symm
    simpa only [hB_apply] using h
  have hcoeff_nn : ∀ i : Fin 4, 0 ≤ coeff i := by
    intro i
    have hnb_mem : P.tetNb idx x i ∈ P.neighbors (CellIdx.tet idx x) := by
      fin_cases i <;> simp [neighbors]
    have hineq := hp_nb (P.tetNb idx x i) hnb_mem
    rw [hp_expand, dotProduct_sum] at hineq
    have hsum_single : ∑ j : Fin 4, (P.func (CellIdx.tet idx x) - P.func (P.tetNb idx x i)) ⬝ᵥ
          (coeff j • P.tetV idx x j) =
        coeff i * ((P.func (CellIdx.tet idx x) - P.func (P.tetNb idx x i)) ⬝ᵥ P.tetV idx x i) := by
      rw [Finset.sum_eq_single i]
      · rw [dotProduct_smul, smul_eq_mul]
      · intro j _ hji
        rw [dotProduct_smul, smul_eq_mul, sub_dotProduct,
          P.func_eq (CellIdx.tet idx x) _ (by fin_cases j <;> simp [verts]),
          P.func_eq (P.tetNb idx x i) _ ((P.tetNb_face idx x i).1 j hji), sub_self, mul_zero]
      · intro hni; exact absurd (Finset.mem_univ i) hni
    rw [hsum_single] at hineq
    have hpos_i : 0 < (P.func (CellIdx.tet idx x) - P.func (P.tetNb idx x i)) ⬝ᵥ P.tetV idx x i := by
      rw [sub_dotProduct, P.func_eq (CellIdx.tet idx x) _ (by fin_cases i <;> simp [verts])]
      linarith [P.func_lt (P.tetNb idx x i) (P.tetV idx x i)
        (P.verts_subset_Γ (CellIdx.tet idx x) (by fin_cases i <;> simp [verts])) (P.tetNb_face idx x i).2]
    nlinarith
  let t : ℝ := P.func (CellIdx.tet idx x) ⬝ᵥ p_vec
  have ht_eq : t = ∑ j : Fin 4, coeff j := by
    dsimp [t]; rw [hp_expand, dotProduct_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dotProduct_smul, smul_eq_mul,
      P.func_eq (CellIdx.tet idx x) _ (by fin_cases j <;> simp [verts]), mul_one]
  let y : Fin 4 → ℝ := t⁻¹ • p_vec
  refine ⟨t, hp_pos, y, ?_, by dsimp [y]; rw [smul_inv_smul₀ (ne_of_gt hp_pos)]⟩
  have hy_sum : y = ∑ j : Fin 4, (t⁻¹ * coeff j) • P.tetV idx x j := by
    dsimp [y]; rw [hp_expand, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [smul_smul]
  rw [hy_sum]
  refine (convex_convexHull ℝ _).sum_mem
    (fun j _ => mul_nonneg (inv_nonneg.mpr (le_of_lt hp_pos)) (hcoeff_nn j))
    (by rw [← Finset.mul_sum, ← ht_eq, inv_mul_cancel₀ (ne_of_gt hp_pos)])
    fun j _ => subset_convexHull ℝ _ (by fin_cases j <;> simp [verts])

private lemma anti_base_not_sub (y : Fin P.q × Fin P.ν) (kk : Fin P.q) :
    ¬ (P.baseB kk ⊆ P.verts (CellIdx.tet ⟨0, P.hL_len_pos⟩ y)) := by
  let c' := CellIdx.tet ⟨0, P.hL_len_pos⟩ y
  intro hsub_c'
  have hq := P.hq; have hν := P.hν
  -- tet 0 y has vertices at k-coords y.1, y.1+1, y.1+1, y.1+2 (all distinct mod q since q ≥ 3)
  -- so at most 2 vertices of verts c' can lie in baseB kk!
  have hfp0 : P.L[0]'P.hL_len_pos = P.fp₀ := P.hL_head
  have ha1 : (P.L[0]'P.hL_len_pos).a = 1 := by rw [hfp0]; rfl
  have hb1 : (P.L[0]'P.hL_len_pos).b = 1 := by rw [hfp0]; rfl
  have hcard_base : (P.baseB kk).card = P.ν := by
    dsimp [baseB]
    rw [Finset.card_image_of_injective _ fun r₁ r₂ h => by
      exact congrArg Prod.snd (gammaPt_injective hq hν h)]
    simp
  have hcard_le2 : (P.baseB kk ∩ P.verts c').card ≤ 2 := by
    -- Look at k-coord of the 4 vertices of c': v0 at y.1, v1 & v2 at y.1+1, v3 at y.1+2
    have hk_ne : ∀ (a b : ℤ) (sa sb : ℤ), a % (P.q : ℤ) ≠ b % (P.q : ℤ) →
        toPt P.q P.ν a sa ≠ toPt P.q P.ν b sb := fun a b sa sb h => toPt_ne_of_k_ne hq h
    have hmem_base : ∀ v ∈ P.baseB kk, ∃ r : Fin P.ν, v = gammaPt P.q P.ν P.p (kk, r) := by
      intro v hv; rcases Finset.mem_image.mp hv with ⟨r, _, rfl⟩; exact ⟨r, rfl⟩
    have hsub2 : ∃ w₁ w₂ : Fin 4 → ℝ, P.baseB kk ∩ P.verts c' ⊆ {w₁, w₂} := by
      by_cases hkk0 : kk = y.1
      · refine ⟨P.tetV ⟨0, P.hL_len_pos⟩ y 0, P.tetV ⟨0, P.hL_len_pos⟩ y 0, fun v hv => ?_⟩
        rcases Finset.mem_inter.mp hv with ⟨hvb, hvc⟩
        rcases hmem_base v hvb with ⟨r, rfl⟩
        simp only [c', verts, Finset.mem_insert, Finset.mem_singleton] at hvc
        rcases hvc with h | h | h | h
        · simp [h]
        · exfalso; apply hk_ne (kk.val : ℤ) ((y.1.val : ℤ) + 1) _ _ _ (by simpa [gammaPt, tetV, ha1] using h)
          rw [hkk0, Int.emod_eq_of_lt (by omega) (by exact_mod_cast y.1.isLt)]
          intro heq; exact finAdd1_ne_self hq y.1 (Fin.ext (by
            dsimp [finAdd1]
            have : ((y.1.val : ℤ) + 1) % (P.q : ℤ) = (((y.1.val + 1) % P.q : ℕ) : ℤ) := by
              have : (y.1.val : ℤ) + 1 = ((y.1.val + 1 : ℕ) : ℤ) := by push_cast; ring
              rw [this]; exact_mod_cast (by rfl : (y.1.val + 1) % P.q = (y.1.val + 1) % P.q)
            rw [this] at heq; exact_mod_cast heq.symm))
        · exfalso; apply hk_ne (kk.val : ℤ) ((y.1.val : ℤ) + 1) _ _ _ (by simpa [gammaPt, tetV, hb1] using h)
          rw [hkk0, Int.emod_eq_of_lt (by omega) (by exact_mod_cast y.1.isLt)]
          intro heq; exact finAdd1_ne_self hq y.1 (Fin.ext (by
            dsimp [finAdd1]
            have : ((y.1.val : ℤ) + 1) % (P.q : ℤ) = (((y.1.val + 1) % P.q : ℕ) : ℤ) := by
              have : (y.1.val : ℤ) + 1 = ((y.1.val + 1 : ℕ) : ℤ) := by push_cast; ring
              rw [this]; exact_mod_cast (by rfl : (y.1.val + 1) % P.q = (y.1.val + 1) % P.q)
            rw [this] at heq; exact_mod_cast heq.symm))
        · exfalso; apply hk_ne (kk.val : ℤ) ((y.1.val : ℤ) + 2) _ _ _ (by
            simpa [gammaPt, tetV, ha1, hb1, add_assoc] using h)
          rw [hkk0, Int.emod_eq_of_lt (by omega) (by exact_mod_cast y.1.isLt)]
          intro heq
          have hmod2 : ((y.1.val : ℤ) + 2) % (P.q : ℤ) = (((y.1.val + 2) % P.q : ℕ) : ℤ) := by
            have : (y.1.val : ℤ) + 2 = ((y.1.val + 2 : ℕ) : ℤ) := by push_cast; ring
            rw [this]; exact_mod_cast (by rfl : (y.1.val + 2) % P.q = (y.1.val + 2) % P.q)
          rw [hmod2] at heq
          have hN : y.1.val = (y.1.val + 2) % P.q := by exact_mod_cast heq
          have hy1 := y.1.isLt
          by_cases hlt : y.1.val + 2 < P.q
          · rw [Nat.mod_eq_of_lt hlt] at hN; omega
          · have : (y.1.val + 2) % P.q = y.1.val + 2 - P.q := by
              have h1 : y.1.val + 2 = (y.1.val + 2 - P.q) + P.q := by omega
              conv_lhs => rw [h1]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [this] at hN; omega
      · by_cases hkk1 : kk = finAdd1 P.hqpos y.1
        · refine ⟨P.tetV ⟨0, P.hL_len_pos⟩ y 1, P.tetV ⟨0, P.hL_len_pos⟩ y 2, fun v hv => ?_⟩
          rcases Finset.mem_inter.mp hv with ⟨hvb, hvc⟩
          rcases hmem_base v hvb with ⟨r, rfl⟩
          simp only [c', verts, Finset.mem_insert, Finset.mem_singleton] at hvc
          rcases hvc with h | h | h | h
          · exfalso; apply hk_ne (kk.val : ℤ) (y.1.val : ℤ) _ _ _ (by simpa [gammaPt, tetV] using h)
            rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast kk.isLt),
              Int.emod_eq_of_lt (by omega) (by exact_mod_cast y.1.isLt)]
            exact fun heq => hkk0 (Fin.ext (by exact_mod_cast heq))
          · simp [h]
          · simp [h]
          · exfalso; apply hk_ne (kk.val : ℤ) ((y.1.val : ℤ) + 2) _ _ _ (by
              simpa [gammaPt, tetV, ha1, hb1, add_assoc] using h)
            rw [hkk1, Int.emod_eq_of_lt (by omega) (by exact_mod_cast (finAdd1 P.hqpos y.1).isLt)]
            intro heq
            have hmod2 : ((y.1.val : ℤ) + 2) % (P.q : ℤ) = (((y.1.val + 2) % P.q : ℕ) : ℤ) := by
              have : (y.1.val : ℤ) + 2 = ((y.1.val + 2 : ℕ) : ℤ) := by push_cast; ring
              rw [this]; exact_mod_cast (by rfl : (y.1.val + 2) % P.q = (y.1.val + 2) % P.q)
            rw [hmod2] at heq
            have hN : (y.1.val + 1) % P.q = (y.1.val + 2) % P.q := by exact_mod_cast heq
            have hy1 := y.1.isLt
            by_cases hlt : y.1.val + 2 < P.q
            · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)] at hN; omega
            · by_cases hlt1 : y.1.val + 1 < P.q
              · have : y.1.val + 2 = P.q := by omega
                rw [this, Nat.mod_self, Nat.mod_eq_of_lt hlt1] at hN; omega
              · have : y.1.val + 1 = P.q := by omega
                have h2 : y.1.val + 2 = 1 + P.q := by omega
                rw [this, Nat.mod_self, h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hN; omega
        · refine ⟨P.tetV ⟨0, P.hL_len_pos⟩ y 3, P.tetV ⟨0, P.hL_len_pos⟩ y 3, fun v hv => ?_⟩
          rcases Finset.mem_inter.mp hv with ⟨hvb, hvc⟩
          rcases hmem_base v hvb with ⟨r, rfl⟩
          simp only [c', verts, Finset.mem_insert, Finset.mem_singleton] at hvc
          rcases hvc with h | h | h | h
          · exfalso; apply hk_ne (kk.val : ℤ) (y.1.val : ℤ) _ _ _ (by simpa [gammaPt, tetV] using h)
            rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast kk.isLt),
              Int.emod_eq_of_lt (by omega) (by exact_mod_cast y.1.isLt)]
            exact fun heq => hkk0 (Fin.ext (by exact_mod_cast heq))
          · exfalso; apply hk_ne (kk.val : ℤ) ((y.1.val : ℤ) + 1) _ _ _ (by simpa [gammaPt, tetV, ha1] using h)
            rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast kk.isLt)]
            intro heq; apply hkk1; apply Fin.ext; dsimp [finAdd1]
            have : ((y.1.val : ℤ) + 1) % (P.q : ℤ) = (((y.1.val + 1) % P.q : ℕ) : ℤ) := by
              have : (y.1.val : ℤ) + 1 = ((y.1.val + 1 : ℕ) : ℤ) := by push_cast; ring
              rw [this]; exact_mod_cast (by rfl : (y.1.val + 1) % P.q = (y.1.val + 1) % P.q)
            rw [this] at heq; exact_mod_cast heq
          · exfalso; apply hk_ne (kk.val : ℤ) ((y.1.val : ℤ) + 1) _ _ _ (by simpa [gammaPt, tetV, hb1] using h)
            rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast kk.isLt)]
            intro heq; apply hkk1; apply Fin.ext; dsimp [finAdd1]
            have : ((y.1.val : ℤ) + 1) % (P.q : ℤ) = (((y.1.val + 1) % P.q : ℕ) : ℤ) := by
              have : (y.1.val : ℤ) + 1 = ((y.1.val + 1 : ℕ) : ℤ) := by push_cast; ring
              rw [this]; exact_mod_cast (by rfl : (y.1.val + 1) % P.q = (y.1.val + 1) % P.q)
            rw [this] at heq; exact_mod_cast heq
          · simp [h]
    rcases hsub2 with ⟨w₁, w₂, hsub_w⟩
    calc (P.baseB kk ∩ P.verts c').card
        ≤ ({w₁, w₂} : Finset (Fin 4 → ℝ)).card := Finset.card_le_card hsub_w
      _ ≤ 2 := by have := Finset.card_insert_le w₁ ({w₂} : Finset _); simp at this; omega
  have hge : P.ν ≤ (P.baseB kk ∩ P.verts c').card := by
    rw [Finset.inter_eq_left.mpr hsub_c', hcard_base]
  omega

private lemma mem_convexHull_regular_poly {ν : ℕ} (hν : 3 ≤ ν) (φ₀ : ℝ)
    (hsin_δ : 0 < Real.sin (2 * Real.pi / (ν : ℝ))) (z : ℝ × ℝ)
    (hedge : ∀ r : Fin ν, ∃ (f : ℝ × ℝ → ℝ) (c : ℝ),
      0 < c ∧
      (∀ a b : ℝ, ∀ w₁ w₂ : ℝ × ℝ, f (a * w₁.1 + b * w₂.1, a * w₁.2 + b * w₂.2) = a * f w₁ + b * f w₂) ∧
      f (Real.cos (φ₀ + (r.val : ℝ) * (2 * Real.pi / (ν : ℝ))),
         Real.sin (φ₀ + (r.val : ℝ) * (2 * Real.pi / (ν : ℝ)))) = c ∧
      f (Real.cos (φ₀ + (((r.val + 1) % ν : ℕ) : ℝ) * (2 * Real.pi / (ν : ℝ))),
         Real.sin (φ₀ + (((r.val + 1) % ν : ℕ) : ℝ) * (2 * Real.pi / (ν : ℝ)))) = c ∧
      f z ≤ c) :
    z ∈ convexHull ℝ (Set.range (fun r : Fin ν =>
      (Real.cos (φ₀ + (r.val : ℝ) * (2 * Real.pi / (ν : ℝ))),
       Real.sin (φ₀ + (r.val : ℝ) * (2 * Real.pi / (ν : ℝ)))))) := by
  have hν0R : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr (by omega)
  let δ : ℝ := 2 * Real.pi / (ν : ℝ)
  let w : Fin ν → ℝ × ℝ := fun r => (Real.cos (φ₀ + (r.val : ℝ) * δ), Real.sin (φ₀ + (r.val : ℝ) * δ))
  change z ∈ convexHull ℝ (Set.range w)
  apply mem_convexHull_cyclic2D hν w
  · refine (Finset.sum_congr rfl fun r _ => ?_).trans (sum_cos_regular hν φ₀)
    dsimp [w, δ]; congr 1; ring
  · refine (Finset.sum_congr rfl fun r _ => ?_).trans (sum_sin_regular hν φ₀)
    dsimp [w, δ]; congr 1; ring
  · intro r
    change 0 < cross2 (w r) (w ⟨(r.val + 1) % ν, Nat.mod_lt _ (by omega)⟩)
    have hsucc : w ⟨(r.val + 1) % ν, Nat.mod_lt _ (by omega)⟩ =
        (Real.cos (φ₀ + (((r.val : ℤ) + 1 : ℤ) : ℝ) * δ),
         Real.sin (φ₀ + (((r.val : ℤ) + 1 : ℤ) : ℝ) * δ)) := by
      dsimp [w]
      by_cases hlt : r.val + 1 < ν
      · rw [Nat.mod_eq_of_lt hlt]; push_cast; rfl
      · have heq : r.val + 1 = ν := by have := r.isLt; omega
        rw [heq, Nat.mod_self]
        have h1 : φ₀ + (((r.val : ℤ) + 1 : ℤ) : ℝ) * δ = (φ₀ + (0 : ℝ) * δ) + (1 : ℤ) * (2 * Real.pi) := by
          have hrν : (r.val : ℝ) + 1 = (ν : ℝ) := by exact_mod_cast heq
          dsimp [δ]; push_cast; field_simp [ne_of_gt hν0R]; linear_combination 2 * Real.pi * hrν
        rw [h1, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]; simp
    rw [hsucc]; unfold cross2; dsimp [w]
    have hsub : Real.cos (φ₀ + (r.val : ℝ) * δ) * Real.sin (φ₀ + (((r.val : ℤ) + 1 : ℤ) : ℝ) * δ) -
        Real.sin (φ₀ + (r.val : ℝ) * δ) * Real.cos (φ₀ + (((r.val : ℤ) + 1 : ℤ) : ℝ) * δ) =
        Real.sin ((φ₀ + (((r.val : ℤ) + 1 : ℤ) : ℝ) * δ) - (φ₀ + (r.val : ℝ) * δ)) := by
      rw [Real.sin_sub]; ring
    rw [hsub]
    have hdiff : (φ₀ + (((r.val : ℤ) + 1 : ℤ) : ℝ) * δ) - (φ₀ + (r.val : ℝ) * δ) = δ := by push_cast; ring
    rw [hdiff]; exact hsin_δ
  · intro r; exact hedge r

private lemma mem_convexHull_antiprism_slice {ν : ℕ} (hν : 3 ≤ ν) (φ t : ℝ)
    (ht_pos : 0 < t) (h1mt_pos : 0 < 1 - t)
    (hsin_δ : 0 < Real.sin (2 * Real.pi / (ν : ℝ)))
    (hsin_φ : 0 < Real.sin φ)
    (hsin_δφ : 0 < Real.sin (2 * Real.pi / (ν : ℝ) - φ))
    (z : ℝ × ℝ)
    (heven_edge : ∀ r : Fin ν, ∃ (f : ℝ × ℝ → ℝ) (c : ℝ),
      0 < c ∧
      (∀ a b : ℝ, ∀ w₁ w₂ : ℝ × ℝ, f (a * w₁.1 + b * w₂.1, a * w₁.2 + b * w₂.2) = a * f w₁ + b * f w₂) ∧
      f ((1 - t) * Real.cos ((r.val : ℝ) * (2 * Real.pi / (ν : ℝ))) +
           t * Real.cos (φ + (((r.val + ν - 1) % ν : ℕ) : ℝ) * (2 * Real.pi / (ν : ℝ))),
         (1 - t) * Real.sin ((r.val : ℝ) * (2 * Real.pi / (ν : ℝ))) +
           t * Real.sin (φ + (((r.val + ν - 1) % ν : ℕ) : ℝ) * (2 * Real.pi / (ν : ℝ)))) = c ∧
      f ((1 - t) * Real.cos ((r.val : ℝ) * (2 * Real.pi / (ν : ℝ))) +
           t * Real.cos (φ + (r.val : ℝ) * (2 * Real.pi / (ν : ℝ))),
         (1 - t) * Real.sin ((r.val : ℝ) * (2 * Real.pi / (ν : ℝ))) +
           t * Real.sin (φ + (r.val : ℝ) * (2 * Real.pi / (ν : ℝ)))) = c ∧
      f z ≤ c)
    (hodd_edge : ∀ r : Fin ν, ∃ (f : ℝ × ℝ → ℝ) (c : ℝ),
      0 < c ∧
      (∀ a b : ℝ, ∀ w₁ w₂ : ℝ × ℝ, f (a * w₁.1 + b * w₂.1, a * w₁.2 + b * w₂.2) = a * f w₁ + b * f w₂) ∧
      f ((1 - t) * Real.cos ((r.val : ℝ) * (2 * Real.pi / (ν : ℝ))) +
           t * Real.cos (φ + (r.val : ℝ) * (2 * Real.pi / (ν : ℝ))),
         (1 - t) * Real.sin ((r.val : ℝ) * (2 * Real.pi / (ν : ℝ))) +
           t * Real.sin (φ + (r.val : ℝ) * (2 * Real.pi / (ν : ℝ)))) = c ∧
      f ((1 - t) * Real.cos ((((r.val + 1) % ν : ℕ) : ℝ) * (2 * Real.pi / (ν : ℝ))) +
           t * Real.cos (φ + (r.val : ℝ) * (2 * Real.pi / (ν : ℝ))),
         (1 - t) * Real.sin ((((r.val + 1) % ν : ℕ) : ℝ) * (2 * Real.pi / (ν : ℝ))) +
           t * Real.sin (φ + (r.val : ℝ) * (2 * Real.pi / (ν : ℝ)))) = c ∧
      f z ≤ c) :
    z ∈ convexHull ℝ (Set.range (fun j : Fin (2 * ν) =>
      if j.val % 2 = 0 then
        ((1 - t) * Real.cos (((j.val / 2 : ℕ) : ℝ) * (2 * Real.pi / (ν : ℝ))) +
           t * Real.cos (φ + ((((j.val / 2) + ν - 1) % ν : ℕ) : ℝ) * (2 * Real.pi / (ν : ℝ))),
         (1 - t) * Real.sin (((j.val / 2 : ℕ) : ℝ) * (2 * Real.pi / (ν : ℝ))) +
           t * Real.sin (φ + ((((j.val / 2) + ν - 1) % ν : ℕ) : ℝ) * (2 * Real.pi / (ν : ℝ))))
      else
        ((1 - t) * Real.cos (((j.val / 2 : ℕ) : ℝ) * (2 * Real.pi / (ν : ℝ))) +
           t * Real.cos (φ + (((j.val / 2 : ℕ) : ℝ)) * (2 * Real.pi / (ν : ℝ))),
         (1 - t) * Real.sin (((j.val / 2 : ℕ) : ℝ) * (2 * Real.pi / (ν : ℝ))) +
           t * Real.sin (φ + (((j.val / 2 : ℕ) : ℝ)) * (2 * Real.pi / (ν : ℝ)))))) := by
  have hνpos : 0 < ν := by omega
  have hν0R : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr hνpos
  let δ : ℝ := 2 * Real.pi / (ν : ℝ)
  let u2 : ℝ → ℝ × ℝ := fun θ => (Real.cos θ, Real.sin θ)
  let ca : ℕ → ℝ × ℝ := fun r => u2 ((r : ℝ) * δ)
  let cb : ℕ → ℝ × ℝ := fun r => u2 (φ + (r : ℝ) * δ)
  let w : Fin (2 * ν) → ℝ × ℝ := fun j =>
    if j.val % 2 = 0 then
      ((1 - t) * (ca (j.val / 2)).1 + t * (cb ((j.val / 2 + ν - 1) % ν)).1,
       (1 - t) * (ca (j.val / 2)).2 + t * (cb ((j.val / 2 + ν - 1) % ν)).2)
    else
      ((1 - t) * (ca (j.val / 2)).1 + t * (cb (j.val / 2)).1,
       (1 - t) * (ca (j.val / 2)).2 + t * (cb (j.val / 2)).2)
  have hcross_u2 : ∀ a b : ℝ, cross2 (u2 a) (u2 b) = Real.sin (b - a) := by
    intro a b; unfold cross2 u2; rw [Real.sin_sub]; ring
  have hu2_per : ∀ θ : ℝ, ∀ m : ℤ, u2 (θ + (m : ℝ) * (2 * Real.pi)) = u2 θ := by
    intro θ m; unfold u2
    rw [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  have hca_succ : ∀ r : Fin ν, ca ((r.val + 1) % ν) = u2 (((r.val : ℤ) + 1 : ℤ) * δ) := by
    intro r; dsimp [ca]
    by_cases hlt : r.val + 1 < ν
    · rw [Nat.mod_eq_of_lt hlt]; push_cast; rfl
    · have heq : r.val + 1 = ν := by have := r.isLt; omega
      rw [heq, Nat.mod_self]
      have h1 : (((r.val : ℤ) + 1 : ℤ) : ℝ) * δ = (0 : ℝ) * δ + (1 : ℤ) * (2 * Real.pi) := by
        have : (r.val : ℝ) + 1 = (ν : ℝ) := by exact_mod_cast heq
        dsimp [δ]; push_cast; field_simp [ne_of_gt hν0R]; linarith
      rw [h1, hu2_per]; simp
  have hcb_pred : ∀ r : Fin ν, cb ((r.val + ν - 1) % ν) = u2 (φ + ((r.val : ℤ) - 1 : ℤ) * δ) := by
    intro r; dsimp [cb]
    by_cases h0 : r.val = 0
    · rw [h0]; simp only [zero_add, Nat.mod_eq_of_lt (by omega : ν - 1 < ν), Nat.cast_zero, zero_sub]
      have h1 : φ + ((ν - 1 : ℕ) : ℝ) * δ = (φ + (-1 : ℤ) * δ) + (1 : ℤ) * (2 * Real.pi) := by
        have : ((ν - 1 : ℕ) : ℝ) = (ν : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ ν)
        dsimp [δ]; push_cast; rw [this]; field_simp [ne_of_gt hν0R]; ring
      rw [h1, hu2_per]
    · have heq : (r.val + ν - 1) % ν = r.val - 1 := by
        have h1 : r.val + ν - 1 = (r.val - 1) + ν := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := r.isLt; omega)]
      rw [heq]
      have hcast : ((r.val - 1 : ℕ) : ℝ) = (r.val : ℝ) - 1 := by
        exact_mod_cast Nat.cast_sub (by omega : 1 ≤ r.val)
      push_cast; rw [hcast]
  let hpair_equiv : (Fin ν × Fin 2) ≃ Fin (2 * ν) :=
    { toFun := fun ⟨r, b⟩ => ⟨2 * r.val + b.val, by have := r.isLt; have := b.isLt; omega⟩
      invFun := fun j => (⟨j.val / 2, by have := j.isLt; omega⟩, ⟨j.val % 2, Nat.mod_lt _ two_pos⟩)
      left_inv := fun ⟨r, b⟩ => by have := b.isLt; ext <;> dsimp <;> omega
      right_inv := fun j => by ext; dsimp; omega }
  change z ∈ convexHull ℝ (Set.range w)
  apply mem_convexHull_cyclic2D (by omega : 3 ≤ 2 * ν) w
  · rw [← Equiv.sum_comp hpair_equiv, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, hpair_equiv, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one]
    have hterm : ∀ r : Fin ν,
        (w ⟨2 * r.val + 0, by have := r.isLt; omega⟩).1 +
        (w ⟨2 * r.val + 1, by have := r.isLt; omega⟩).1 =
        2 * (1 - t) * (ca r.val).1 + t * (cb ((r.val + ν - 1) % ν)).1 + t * (cb r.val).1 := by
      intro r
      have h0 : (2 * r.val + 0) % 2 = 0 := by omega
      have h1 : (2 * r.val + 1) % 2 ≠ 0 := by omega
      have hd0 : (2 * r.val + 0) / 2 = r.val := by omega
      have hd1 : (2 * r.val + 1) / 2 = r.val := by omega
      simp only [w, h0, h1, ↓reduceIte, hd0, hd1]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hs1 : ∑ r : Fin ν, (ca r.val).1 = 0 := by
      have h0 := sum_cos_regular hν 0
      refine (Finset.sum_congr rfl fun r _ => ?_).trans h0
      dsimp [ca, u2, δ]; congr 1; ring
    have hs2 : ∑ r : Fin ν, (cb ((r.val + ν - 1) % ν)).1 = 0 := by
      have h0 := sum_cos_regular hν (φ - δ)
      refine (Finset.sum_congr rfl fun r _ => ?_).trans h0
      rw [hcb_pred r]; dsimp [u2, δ]; congr 1; push_cast; ring
    have hs3 : ∑ r : Fin ν, (cb r.val).1 = 0 := by
      have h0 := sum_cos_regular hν φ
      refine (Finset.sum_congr rfl fun r _ => ?_).trans h0
      dsimp [cb, u2, δ]; congr 1; ring
    rw [hs1, hs2, hs3]; ring
  · rw [← Equiv.sum_comp hpair_equiv, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, hpair_equiv, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one]
    have hterm : ∀ r : Fin ν,
        (w ⟨2 * r.val + 0, by have := r.isLt; omega⟩).2 +
        (w ⟨2 * r.val + 1, by have := r.isLt; omega⟩).2 =
        2 * (1 - t) * (ca r.val).2 + t * (cb ((r.val + ν - 1) % ν)).2 + t * (cb r.val).2 := by
      intro r
      have h0 : (2 * r.val + 0) % 2 = 0 := by omega
      have h1 : (2 * r.val + 1) % 2 ≠ 0 := by omega
      have hd0 : (2 * r.val + 0) / 2 = r.val := by omega
      have hd1 : (2 * r.val + 1) / 2 = r.val := by omega
      simp only [w, h0, h1, ↓reduceIte, hd0, hd1]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hs1 : ∑ r : Fin ν, (ca r.val).2 = 0 := by
      have h0 := sum_sin_regular hν 0
      refine (Finset.sum_congr rfl fun r _ => ?_).trans h0
      dsimp [ca, u2, δ]; congr 1; ring
    have hs2 : ∑ r : Fin ν, (cb ((r.val + ν - 1) % ν)).2 = 0 := by
      have h0 := sum_sin_regular hν (φ - δ)
      refine (Finset.sum_congr rfl fun r _ => ?_).trans h0
      rw [hcb_pred r]; dsimp [u2, δ]; congr 1; push_cast; ring
    have hs3 : ∑ r : Fin ν, (cb r.val).2 = 0 := by
      have h0 := sum_sin_regular hν φ
      refine (Finset.sum_congr rfl fun r _ => ?_).trans h0
      dsimp [cb, u2, δ]; congr 1; ring
    rw [hs1, hs2, hs3]; ring
  · intro j
    let r : Fin ν := ⟨j.val / 2, by have := j.isLt; omega⟩
    let j' : Fin (2 * ν) := ⟨(j.val + 1) % (2 * ν), Nat.mod_lt _ (by omega)⟩
    have hcross_bilin : ∀ (a₁ b₁ a₂ b₂ : ℝ) (p₁ q₁ p₂ q₂ : ℝ × ℝ),
        cross2 (a₁ * p₁.1 + b₁ * q₁.1, a₁ * p₁.2 + b₁ * q₁.2)
               (a₂ * p₂.1 + b₂ * q₂.1, a₂ * p₂.2 + b₂ * q₂.2) =
        a₁ * a₂ * cross2 p₁ p₂ + a₁ * b₂ * cross2 p₁ q₂ +
        b₁ * a₂ * cross2 q₁ p₂ + b₁ * b₂ * cross2 q₁ q₂ := by
      intro a₁ b₁ a₂ b₂ p₁ q₁ p₂ q₂; unfold cross2; ring
    have hcross_self : ∀ pt : ℝ × ℝ, cross2 pt pt = 0 := fun pt => by unfold cross2; ring
    by_cases heven : j.val % 2 = 0
    · have hj'_val : j'.val = j.val + 1 := Nat.mod_eq_of_lt (by have := j.isLt; omega)
      have hj'_odd : j'.val % 2 ≠ 0 := by omega
      have hj'_div : j'.val / 2 = r.val := by dsimp [r]; omega
      have hw1 : w j = ((1 - t) * (ca r.val).1 + t * (cb ((r.val + ν - 1) % ν)).1,
          (1 - t) * (ca r.val).2 + t * (cb ((r.val + ν - 1) % ν)).2) := by
        simp only [w, heven, ↓reduceIte, r]
      have hw2 : w j' = ((1 - t) * (ca r.val).1 + t * (cb r.val).1,
          (1 - t) * (ca r.val).2 + t * (cb r.val).2) := by
        simp only [w, hj'_odd, ↓reduceIte, hj'_div]
      change 0 < cross2 (w j) (w j')
      rw [hw1, hw2, hcross_bilin, hcross_self, hcb_pred r]
      dsimp [ca, cb]
      rw [hcross_u2, hcross_u2, hcross_u2]
      have h1 : φ + (r.val : ℝ) * δ - (r.val : ℝ) * δ = φ := by ring
      have h2 : (r.val : ℝ) * δ - (φ + (((r.val : ℤ) - 1 : ℤ) : ℝ) * δ) = δ - φ := by push_cast; ring
      have h3 : (φ + (r.val : ℝ) * δ) - (φ + (((r.val : ℤ) - 1 : ℤ) : ℝ) * δ) = δ := by push_cast; ring
      rw [h1, h2, h3]
      have hp1 : 0 < (1 - t) * t * Real.sin φ := mul_pos (mul_pos h1mt_pos ht_pos) hsin_φ
      have hp2 : 0 < t * (1 - t) * Real.sin (δ - φ) := mul_pos (mul_pos ht_pos h1mt_pos) hsin_δφ
      have hp3 : 0 < t * t * Real.sin δ := mul_pos (mul_pos ht_pos ht_pos) hsin_δ
      linarith only [hp1, hp2, hp3]
    · have hj'_even : j'.val % 2 = 0 := by
        dsimp [j']; by_cases hlt : j.val + 1 < 2 * ν
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · have : j.val + 1 = 2 * ν := by have := j.isLt; omega
          rw [this, Nat.mod_self]
      have hj'_div : j'.val / 2 = (r.val + 1) % ν := by
        dsimp [j', r]; by_cases hlt : j.val + 1 < 2 * ν
        · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]; omega
        · have : j.val + 1 = 2 * ν := by have := j.isLt; omega
          have : r.val + 1 = ν := by dsimp [r]; omega
          rw [‹j.val + 1 = 2 * ν›, Nat.mod_self, ‹r.val + 1 = ν›, Nat.mod_self]
      have hpred_r1 : ((r.val + 1) % ν + ν - 1) % ν = r.val := by
        have := congrArg Fin.val (finSub1_finAdd1 hνpos r)
        simpa [finAdd1, finSub1] using this
      have hw1 : w j = ((1 - t) * (ca r.val).1 + t * (cb r.val).1,
          (1 - t) * (ca r.val).2 + t * (cb r.val).2) := by
        simp only [w, heven, ↓reduceIte, r]
      have hw2 : w j' = ((1 - t) * (ca ((r.val + 1) % ν)).1 + t * (cb r.val).1,
          (1 - t) * (ca ((r.val + 1) % ν)).2 + t * (cb r.val).2) := by
        simp only [w, hj'_even, ↓reduceIte, hj'_div, hpred_r1]
      change 0 < cross2 (w j) (w j')
      rw [hw1, hw2, hcross_bilin, hcross_self, hca_succ r]
      dsimp [ca, cb]
      rw [hcross_u2, hcross_u2, hcross_u2]
      have h1 : (((r.val : ℤ) + 1 : ℤ) : ℝ) * δ - (r.val : ℝ) * δ = δ := by push_cast; ring
      have h2 : (φ + (r.val : ℝ) * δ) - (r.val : ℝ) * δ = φ := by ring
      have h3 : (((r.val : ℤ) + 1 : ℤ) : ℝ) * δ - (φ + (r.val : ℝ) * δ) = δ - φ := by push_cast; ring
      rw [h1, h2, h3]
      have hp1 : 0 < (1 - t) * (1 - t) * Real.sin δ := mul_pos (mul_pos h1mt_pos h1mt_pos) hsin_δ
      have hp2 : 0 < (1 - t) * t * Real.sin φ := mul_pos (mul_pos h1mt_pos ht_pos) hsin_φ
      have hp3 : 0 < t * (1 - t) * Real.sin (δ - φ) := mul_pos (mul_pos ht_pos h1mt_pos) hsin_δφ
      linarith only [hp1, hp2, hp3]
  · intro j
    let r : Fin ν := ⟨j.val / 2, by have := j.isLt; omega⟩
    let j' : Fin (2 * ν) := ⟨(j.val + 1) % (2 * ν), Nat.mod_lt _ (by omega)⟩
    by_cases heven : j.val % 2 = 0
    · have hj'_val : j'.val = j.val + 1 := Nat.mod_eq_of_lt (by have := j.isLt; omega)
      have hj'_odd : j'.val % 2 ≠ 0 := by omega
      have hj'_div : j'.val / 2 = r.val := by dsimp [r]; omega
      have hwj : w j = ((1 - t) * (ca r.val).1 + t * (cb ((r.val + ν - 1) % ν)).1,
          (1 - t) * (ca r.val).2 + t * (cb ((r.val + ν - 1) % ν)).2) := by
        simp only [w, heven, ↓reduceIte, r]
      have hwj' : w j' = ((1 - t) * (ca r.val).1 + t * (cb r.val).1,
          (1 - t) * (ca r.val).2 + t * (cb r.val).2) := by
        simp only [w, hj'_odd, ↓reduceIte, hj'_div]
      rcases heven_edge r with ⟨f, c, hc, hlin, he1, he2, hfz⟩
      exact ⟨f, c, hc, hlin, by rw [hwj]; exact he1, by change f (w j') = c; rw [hwj']; exact he2, hfz⟩
    · have hj'_even : j'.val % 2 = 0 := by
        dsimp [j']; by_cases hlt : j.val + 1 < 2 * ν
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · have : j.val + 1 = 2 * ν := by have := j.isLt; omega
          rw [this, Nat.mod_self]
      have hj'_div : j'.val / 2 = (r.val + 1) % ν := by
        dsimp [j', r]; by_cases hlt : j.val + 1 < 2 * ν
        · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]; omega
        · have : j.val + 1 = 2 * ν := by have := j.isLt; omega
          have : r.val + 1 = ν := by dsimp [r]; omega
          rw [‹j.val + 1 = 2 * ν›, Nat.mod_self, ‹r.val + 1 = ν›, Nat.mod_self]
      have hpred_r1 : ((r.val + 1) % ν + ν - 1) % ν = r.val := by
        have := congrArg Fin.val (finSub1_finAdd1 hνpos r)
        simpa [finAdd1, finSub1] using this
      have hwj : w j = ((1 - t) * (ca r.val).1 + t * (cb r.val).1,
          (1 - t) * (ca r.val).2 + t * (cb r.val).2) := by
        simp only [w, heven, ↓reduceIte, r]
      have hwj' : w j' = ((1 - t) * (ca ((r.val + 1) % ν)).1 + t * (cb r.val).1,
          (1 - t) * (ca ((r.val + 1) % ν)).2 + t * (cb r.val).2) := by
        simp only [w, hj'_even, ↓reduceIte, hj'_div, hpred_r1]
      rcases hodd_edge r with ⟨f, c, hc, hlin, ho1, ho2, hfz⟩
      exact ⟨f, c, hc, hlin, by rw [hwj]; exact ho1, by change f (w j') = c; rw [hwj']; exact ho2, hfz⟩

private lemma hrep_anti (k : Fin P.q) (p_vec : Fin 4 → ℝ)
    (hp_pos : 0 < P.func (CellIdx.anti k) ⬝ᵥ p_vec)
    (hp_nb : ∀ c' ∈ P.neighbors (CellIdx.anti k), 0 ≤ (P.func (CellIdx.anti k) - P.func c') ⬝ᵥ p_vec) :
    ∃ t : ℝ, 0 < t ∧ ∃ y ∈ convexHull ℝ (P.verts (CellIdx.anti k) : Set (Fin 4 → ℝ)), p_vec = t • y := by
  have hq := P.hq; have hν := P.hν; have hp0 := P.hp0; have hpq := P.hpq
  -- Normalize p_vec by T = func (anti k) ⬝ᵥ p_vec > 0
  let T : ℝ := P.func (CellIdx.anti k) ⬝ᵥ p_vec
  let q₀ : Fin 4 → ℝ := T⁻¹ • p_vec
  have hq0_dot : P.func (CellIdx.anti k) ⬝ᵥ q₀ = 1 := by
    dsimp [q₀, T]; rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ (ne_of_gt hp_pos)]
  have hq0_nb : ∀ c' ∈ P.neighbors (CellIdx.anti k), 0 ≤ (P.func (CellIdx.anti k) - P.func c') ⬝ᵥ q₀ := by
    intro c' hc'; dsimp [q₀]; rw [dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt hp_pos)) (hp_nb c' hc')
  refine ⟨T, hp_pos, q₀, ?_, by dsimp [q₀]; rw [smul_inv_smul₀ (ne_of_gt hp_pos)]⟩
  -- Rotate to standard position (k=0, s_base=0)
  let α₀ : ℝ := 2 * Real.pi * (k.val : ℝ) / (P.q : ℝ)
  let β₀ : ℝ := 2 * Real.pi * ((k.val : ℝ) * (P.p : ℝ)) / ((P.q : ℝ) * (P.ν : ℝ))
  let y₀ : Fin 4 → ℝ := rotVec (-α₀) (-β₀) q₀
  have hRinv_anti0 : rotVec α₀ β₀ (antiFunc0 P.q) = P.func (CellIdx.anti k) := by
    ext i; fin_cases i <;> simp [func, antiFunc, antiFunc0, rotVec, α₀]
  have hy0_dot : antiFunc0 P.q ⬝ᵥ y₀ = 1 := by
    dsimp [y₀]
    rw [← rotVec_dot α₀ β₀, hRinv_anti0]
    have hcomp : rotVec α₀ β₀ (rotVec (-α₀) (-β₀) q₀) = q₀ := by
      simpa using rotVec_neg_comp (-α₀) (-β₀) q₀
    rw [hcomp]; exact hq0_dot
  have hy0_nb : ∀ c' ∈ P.neighbors (CellIdx.anti k),
      0 ≤ (antiFunc0 P.q - rotVec (-α₀) (-β₀) (P.func c')) ⬝ᵥ y₀ := by
    intro c' hc'
    have hrot_sub : rotVec α₀ β₀ (antiFunc0 P.q - rotVec (-α₀) (-β₀) (P.func c')) =
        P.func (CellIdx.anti k) - P.func c' := by
      have hadd := rotVec_add α₀ β₀ (antiFunc0 P.q) (-(rotVec (-α₀) (-β₀) (P.func c')))
      have hneg : rotVec α₀ β₀ (-(rotVec (-α₀) (-β₀) (P.func c'))) = -(P.func c') := by
        have h1 := rotVec_smul α₀ β₀ (-1 : ℝ) (rotVec (-α₀) (-β₀) (P.func c'))
        have h2 : rotVec α₀ β₀ (rotVec (-α₀) (-β₀) (P.func c')) = P.func c' := by
          simpa using rotVec_neg_comp (-α₀) (-β₀) (P.func c')
        simpa [h2] using h1
      rw [sub_eq_add_neg, hadd, hRinv_anti0, hneg, ← sub_eq_add_neg]
    rw [← rotVec_dot α₀ β₀, hrot_sub]
    have hcomp : rotVec α₀ β₀ y₀ = q₀ := by simpa [y₀] using rotVec_neg_comp (-α₀) (-β₀) q₀
    rw [hcomp]; exact hq0_nb c' hc'
  have hq0R : (0 : ℝ) < P.q := Nat.cast_pos.mpr P.hqpos
  have hν0R : (0 : ℝ) < P.ν := Nat.cast_pos.mpr P.hνpos
  have hq3R : (3 : ℝ) ≤ P.q := by exact_mod_cast hq
  have hν3R : (3 : ℝ) ≤ P.ν := by exact_mod_cast hν
  have hsin2q_pos : 0 < Real.sin (2 * Real.pi / (P.q : ℝ)) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ hq0R]; nlinarith [Real.pi_pos]
  have hcosq_pos : 0 < Real.cos (Real.pi / (P.q : ℝ)) := by
    apply Real.cos_pos_of_mem_Ioo
    refine ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos hq0R], ?_⟩
    rw [div_lt_div_iff₀ hq0R two_pos]; nlinarith [Real.pi_pos]
  let lift (s : ℝ) (w : ℝ × ℝ) : Fin 4 → ℝ :=
    ![(1 - s) + s * Real.cos (2 * Real.pi / (P.q : ℝ)), s * Real.sin (2 * Real.pi / (P.q : ℝ)), w.1, w.2]
  let t : ℝ := y₀ 1 / Real.sin (2 * Real.pi / (P.q : ℝ))
  let z : ℝ × ℝ := (y₀ 2, y₀ 3)
  have hy0_eq : y₀ = lift t z := by
    have hdot0 : y₀ 0 + Real.tan (Real.pi / (P.q : ℝ)) * y₀ 1 = 1 := by
      have := hy0_dot
      simp only [dotProduct, antiFunc0, Fin.sum_univ_four, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, one_mul, zero_mul, add_zero] at this
      exact this
    have hsin_tan : Real.sin (2 * Real.pi / (P.q : ℝ)) * Real.tan (Real.pi / (P.q : ℝ)) =
        1 - Real.cos (2 * Real.pi / (P.q : ℝ)) := by
      have h2 : 2 * Real.pi / (P.q : ℝ) = 2 * (Real.pi / (P.q : ℝ)) := by ring
      rw [h2, Real.sin_two_mul, Real.cos_two_mul', Real.tan_eq_sin_div_cos]
      field_simp [ne_of_gt hcosq_pos]
      nlinarith [Real.sin_sq_add_cos_sq (Real.pi / (P.q : ℝ))]
    have ht1 : t * Real.sin (2 * Real.pi / (P.q : ℝ)) = y₀ 1 :=
      div_mul_cancel₀ _ (ne_of_gt hsin2q_pos)
    ext i
    fin_cases i
    · change y₀ 0 = 1 - t + t * Real.cos (2 * Real.pi / (P.q : ℝ))
      have : Real.tan (Real.pi / (P.q : ℝ)) * y₀ 1 = t * (1 - Real.cos (2 * Real.pi / (P.q : ℝ))) := by
        rw [← ht1]; linear_combination t * hsin_tan
      linarith
    · change y₀ 1 = t * Real.sin (2 * Real.pi / (P.q : ℝ)); exact ht1.symm
    · simp [lift, z]
    · simp [lift, z]
  -- Standard 2D base vertices ca, cb
  let u2 (θ : ℝ) : ℝ × ℝ := (Real.cos θ, Real.sin θ)
  let δ : ℝ := 2 * Real.pi / (P.ν : ℝ)
  let φ : ℝ := 2 * Real.pi * (P.p : ℝ) / ((P.q : ℝ) * (P.ν : ℝ))
  let ca (r : ℕ) : ℝ × ℝ := u2 ((r : ℝ) * δ)
  let cb (r : ℕ) : ℝ × ℝ := u2 (φ + (r : ℝ) * δ)
  have hlift_a : ∀ r : ℤ, lift 0 (u2 ((r : ℝ) * δ)) = toPt P.q P.ν 0 (r * (P.q : ℤ)) := by
    intro r; ext i
    fin_cases i <;> simp [lift, u2, toPt, torusPt, δ]
    · congr 1; field_simp [ne_of_gt hq0R, ne_of_gt hν0R]
    · congr 1; field_simp [ne_of_gt hq0R, ne_of_gt hν0R]
  have hlift_b : ∀ r : ℤ, lift 1 (u2 (φ + (r : ℝ) * δ)) = toPt P.q P.ν 1 ((P.p : ℤ) + r * (P.q : ℤ)) := by
    intro r; ext i
    fin_cases i <;> simp [lift, u2, toPt, torusPt, φ, δ]
    · congr 1; field_simp [ne_of_gt hq0R, ne_of_gt hν0R]
    · congr 1; field_simp [ne_of_gt hq0R, ne_of_gt hν0R]
  have hRinv_toPt : ∀ kk ss : ℤ,
      rotVec α₀ β₀ (toPt P.q P.ν kk ss) = toPt P.q P.ν (kk + (k.val : ℤ)) (ss + (k.val : ℤ) * (P.p : ℤ)) := by
    intro kk ss
    have := rotVec_toPt P.q P.ν (k.val : ℤ) ((k.val : ℤ) * (P.p : ℤ)) kk ss
    simpa [α₀, β₀] using this
  have hmem_a_anti : ∀ r : ℤ, rotVec α₀ β₀ (lift 0 (u2 ((r : ℝ) * δ))) ∈ P.verts (CellIdx.anti k) := by
    intro r
    rw [hlift_a, hRinv_toPt]
    have hdvd : (P.q : ℤ) ∣ (r * (P.q : ℤ) + (k.val : ℤ) * (P.p : ℤ)) - (0 + (k.val : ℤ)) * (P.p : ℤ) :=
      ⟨r, by ring⟩
    have h1 := (P.func_spec (CellIdx.anti k) _ (P.hmem_Γ _ _ hdvd)).2
    have h2 := (antiFunc_spec (ν := P.ν) hq k (0 + (k.val : ℤ)) (r * (P.q : ℤ) + (k.val : ℤ) * (P.p : ℤ))).2
    rw [← h1]; dsimp only [func]; rw [h2]
    left; rw [zero_add]; exact Int.emod_eq_of_lt (Int.natCast_nonneg k.val) (by exact_mod_cast k.isLt)
  have hmem_b_anti : ∀ r : ℤ, rotVec α₀ β₀ (lift 1 (u2 (φ + (r : ℝ) * δ))) ∈ P.verts (CellIdx.anti k) := by
    intro r
    rw [hlift_b, hRinv_toPt]
    have hdvd : (P.q : ℤ) ∣ (((P.p : ℤ) + r * (P.q : ℤ)) + (k.val : ℤ) * (P.p : ℤ)) - (1 + (k.val : ℤ)) * (P.p : ℤ) :=
      ⟨r, by ring⟩
    have h1 := (P.func_spec (CellIdx.anti k) _ (P.hmem_Γ _ _ hdvd)).2
    have h2 := (antiFunc_spec (ν := P.ν) hq k (1 + (k.val : ℤ)) (((P.p : ℤ) + r * (P.q : ℤ)) + (k.val : ℤ) * (P.p : ℤ))).2
    rw [← h1]; dsimp only [func]; rw [h2]
    right
    have : (1 + (k.val : ℤ)) % (P.q : ℤ) = (((k.val + 1) % P.q : ℕ) : ℤ) := by
      have : (1 + (k.val : ℤ)) = ((k.val + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [this]; exact_mod_cast (by rfl : (k.val + 1) % P.q = (k.val + 1) % P.q)
    exact this
  -- Step 1: 0 ≤ t ≤ 1 from base neighbors anti (finSub1 k) and anti (finAdd1 k)
  have ht_bounds : 0 ≤ t ∧ t ≤ 1 := by
    have hbase_dot : ∀ (k' : Fin P.q),
        (antiFunc0 P.q - rotVec (-α₀) (-β₀) (P.func (CellIdx.anti k'))) ⬝ᵥ lift t z =
        (1 - t) * ((antiFunc0 P.q - rotVec (-α₀) (-β₀) (P.func (CellIdx.anti k'))) ⬝ᵥ lift 0 (0, 0)) +
        t * ((antiFunc0 P.q - rotVec (-α₀) (-β₀) (P.func (CellIdx.anti k'))) ⬝ᵥ lift 1 (0, 0)) := by
      intro k'
      have hz2 : rotVec (-α₀) (-β₀) (P.func (CellIdx.anti k')) 2 = 0 := by
        simp [func, antiFunc, antiFunc0, rotVec]
      have hz3 : rotVec (-α₀) (-β₀) (P.func (CellIdx.anti k')) 3 = 0 := by
        simp [func, antiFunc, antiFunc0, rotVec]
      simp only [dotProduct, Fin.sum_univ_four, Pi.sub_apply, lift, antiFunc0,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, hz2, hz3, sub_zero, zero_mul, add_zero]
      ring
    have hdot_at : ∀ (k' : Fin P.q) (s : ℝ) (w : ℝ × ℝ),
        (antiFunc0 P.q - rotVec (-α₀) (-β₀) (P.func (CellIdx.anti k'))) ⬝ᵥ lift s (0, 0) =
        (antiFunc0 P.q - rotVec (-α₀) (-β₀) (P.func (CellIdx.anti k'))) ⬝ᵥ lift s w := by
      intro k' s w
      have hz2 : rotVec (-α₀) (-β₀) (P.func (CellIdx.anti k')) 2 = 0 := by
        simp [func, antiFunc, antiFunc0, rotVec]
      have hz3 : rotVec (-α₀) (-β₀) (P.func (CellIdx.anti k')) 3 = 0 := by
        simp [func, antiFunc, antiFunc0, rotVec]
      simp only [dotProduct, Fin.sum_univ_four, Pi.sub_apply, lift, antiFunc0,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, hz2, hz3, sub_zero, zero_mul, add_zero]
    have hdot_Rinv : ∀ (c' : CellIdx P.q P.ν P.L.length) (v : Fin 4 → ℝ),
        (antiFunc0 P.q - rotVec (-α₀) (-β₀) (P.func c')) ⬝ᵥ v =
        (P.func (CellIdx.anti k) - P.func c') ⬝ᵥ rotVec α₀ β₀ v := by
      intro c' v
      rw [← rotVec_dot α₀ β₀]
      have hsub_r : rotVec α₀ β₀ (antiFunc0 P.q - rotVec (-α₀) (-β₀) (P.func c')) =
          P.func (CellIdx.anti k) - P.func c' := by
        have hadd := rotVec_add α₀ β₀ (antiFunc0 P.q) (-(rotVec (-α₀) (-β₀) (P.func c')))
        have hneg : rotVec α₀ β₀ (-(rotVec (-α₀) (-β₀) (P.func c'))) = -(P.func c') := by
          have h1 := rotVec_smul α₀ β₀ (-1 : ℝ) (rotVec (-α₀) (-β₀) (P.func c'))
          have h2 : rotVec α₀ β₀ (rotVec (-α₀) (-β₀) (P.func c')) = P.func c' := by
            simpa using rotVec_neg_comp (-α₀) (-β₀) (P.func c')
          simpa [h2] using h1
        rw [sub_eq_add_neg, hadd, hRinv_anti0, hneg, ← sub_eq_add_neg]
      rw [hsub_r]
    constructor
    · -- 0 ≤ t from anti (finSub1 k)
      have hineq := hy0_nb (CellIdx.anti (finSub1 P.hqpos k)) (by simp [neighbors])
      rw [hy0_eq, hbase_dot, hdot_at _ 0 (u2 0), hdot_at _ 1 (u2 φ), hdot_Rinv, hdot_Rinv] at hineq
      have ha0 : rotVec α₀ β₀ (lift 0 (u2 0)) ∈ P.verts (CellIdx.anti (finSub1 P.hqpos k)) := by
        have := hlift_a 0; simp only [Int.cast_zero, zero_mul] at this
        rw [this, hRinv_toPt]
        have hdvd : (P.q : ℤ) ∣ (0 + (k.val : ℤ) * (P.p : ℤ)) - (0 + (k.val : ℤ)) * (P.p : ℤ) := ⟨0, by ring⟩
        rw [← (P.func_spec (CellIdx.anti (finSub1 P.hqpos k)) _ (P.hmem_Γ _ _ hdvd)).2]; dsimp only [func]; rw [(antiFunc_spec (ν := P.ν) hq _ _ _).2]
        right
        have hk_eq : ((finSub1 P.hqpos k).val + 1) % P.q = k.val :=
          congrArg Fin.val (finAdd1_finSub1 P.hqpos k)
        rw [hk_eq, zero_add, Int.emod_eq_of_lt (by omega) (by exact_mod_cast k.isLt)]
      have hb0_not : rotVec α₀ β₀ (lift 1 (u2 φ)) ∉ P.verts (CellIdx.anti (finSub1 P.hqpos k)) := by
        have := hlift_b 0; simp only [Int.cast_zero, zero_mul, add_zero] at this
        rw [this, hRinv_toPt]
        have hdvd : (P.q : ℤ) ∣ ((P.p : ℤ) + (k.val : ℤ) * (P.p : ℤ)) - (1 + (k.val : ℤ)) * (P.p : ℤ) := ⟨0, by ring⟩
        rw [← (P.func_spec (CellIdx.anti (finSub1 P.hqpos k)) _ (P.hmem_Γ _ _ hdvd)).2]; dsimp only [func]; rw [(antiFunc_spec (ν := P.ν) hq _ _ _).2]
        have hmod1 : (1 + (k.val : ℤ)) % (P.q : ℤ) = (((finAdd1 P.hqpos k).val : ℕ) : ℤ) := by
          dsimp [finAdd1]
          have : 1 + (k.val : ℤ) = ((k.val + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [this]; exact_mod_cast (by rfl : (k.val + 1) % P.q = (k.val + 1) % P.q)
        rw [hmod1]
        rintro (h | h)
        · exact finSub1_ne_finAdd1 hq k (Fin.ext (by exact_mod_cast h.symm))
        · have hk_eq : ((finSub1 P.hqpos k).val + 1) % P.q = k.val :=
            congrArg Fin.val (finAdd1_finSub1 P.hqpos k)
          rw [hk_eq] at h
          exact finAdd1_ne_self hq k (Fin.ext (by exact_mod_cast h))
      have hzero : (P.func (CellIdx.anti k) - P.func (CellIdx.anti (finSub1 P.hqpos k))) ⬝ᵥ
          rotVec α₀ β₀ (lift 0 (u2 0)) = 0 := by
        rw [sub_dotProduct, P.func_eq (CellIdx.anti k) _ (by simpa using hmem_a_anti 0),
          P.func_eq (CellIdx.anti (finSub1 P.hqpos k)) _ ha0, sub_self]
      have hpos : 0 < (P.func (CellIdx.anti k) - P.func (CellIdx.anti (finSub1 P.hqpos k))) ⬝ᵥ
          rotVec α₀ β₀ (lift 1 (u2 φ)) := by
        rw [sub_dotProduct, P.func_eq (CellIdx.anti k) _ (by simpa using hmem_b_anti 0)]
        linarith [P.func_lt (CellIdx.anti (finSub1 P.hqpos k)) _
          (P.verts_subset_Γ (CellIdx.anti k) (by simpa using hmem_b_anti 0)) hb0_not]
      nlinarith
    · -- t ≤ 1 from anti (finAdd1 k)
      have hineq := hy0_nb (CellIdx.anti (finAdd1 P.hqpos k)) (by simp [neighbors])
      rw [hy0_eq, hbase_dot, hdot_at _ 0 (u2 0), hdot_at _ 1 (u2 φ), hdot_Rinv, hdot_Rinv] at hineq
      have hb0 : rotVec α₀ β₀ (lift 1 (u2 φ)) ∈ P.verts (CellIdx.anti (finAdd1 P.hqpos k)) := by
        have := hlift_b 0; simp only [Int.cast_zero, zero_mul, add_zero] at this
        rw [this, hRinv_toPt]
        have hdvd : (P.q : ℤ) ∣ ((P.p : ℤ) + (k.val : ℤ) * (P.p : ℤ)) - (1 + (k.val : ℤ)) * (P.p : ℤ) := ⟨0, by ring⟩
        rw [← (P.func_spec (CellIdx.anti (finAdd1 P.hqpos k)) _ (P.hmem_Γ _ _ hdvd)).2]; dsimp only [func]; rw [(antiFunc_spec (ν := P.ν) hq _ _ _).2]
        left
        dsimp [finAdd1]
        have : 1 + (k.val : ℤ) = ((k.val + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [this]; exact_mod_cast (by rfl : (k.val + 1) % P.q = (k.val + 1) % P.q)
      have ha0_not : rotVec α₀ β₀ (lift 0 (u2 0)) ∉ P.verts (CellIdx.anti (finAdd1 P.hqpos k)) := by
        have := hlift_a 0; simp only [Int.cast_zero, zero_mul] at this
        rw [this, hRinv_toPt]
        have hdvd : (P.q : ℤ) ∣ (0 + (k.val : ℤ) * (P.p : ℤ)) - (0 + (k.val : ℤ)) * (P.p : ℤ) := ⟨0, by ring⟩
        rw [← (P.func_spec (CellIdx.anti (finAdd1 P.hqpos k)) _ (P.hmem_Γ _ _ hdvd)).2]; dsimp only [func]; rw [(antiFunc_spec (ν := P.ν) hq _ _ _).2]
        rw [zero_add, Int.emod_eq_of_lt (by omega) (by exact_mod_cast k.isLt)]
        rintro (h | h)
        · exact finAdd1_ne_self hq k (Fin.ext (by exact_mod_cast h.symm))
        · have hmod2 : ((finAdd1 P.hqpos k).val + 1) % P.q = (k.val + 2) % P.q := by
            dsimp [finAdd1]; rw [Nat.mod_add_mod]
          rw [hmod2] at h
          have hN : k.val = (k.val + 2) % P.q := by exact_mod_cast h
          have hk := k.isLt
          by_cases hlt : k.val + 2 < P.q
          · rw [Nat.mod_eq_of_lt hlt] at hN; omega
          · have : (k.val + 2) % P.q = k.val + 2 - P.q := by
              have h1 : k.val + 2 = (k.val + 2 - P.q) + P.q := by omega
              conv_lhs => rw [h1]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [this] at hN; omega
      have hzero : (P.func (CellIdx.anti k) - P.func (CellIdx.anti (finAdd1 P.hqpos k))) ⬝ᵥ
          rotVec α₀ β₀ (lift 1 (u2 φ)) = 0 := by
        rw [sub_dotProduct, P.func_eq (CellIdx.anti k) _ (by simpa using hmem_b_anti 0),
          P.func_eq (CellIdx.anti (finAdd1 P.hqpos k)) _ hb0, sub_self]
      have hpos : 0 < (P.func (CellIdx.anti k) - P.func (CellIdx.anti (finAdd1 P.hqpos k))) ⬝ᵥ
          rotVec α₀ β₀ (lift 0 (u2 0)) := by
        rw [sub_dotProduct, P.func_eq (CellIdx.anti k) _ (by simpa using hmem_a_anti 0)]
        linarith [P.func_lt (CellIdx.anti (finAdd1 P.hqpos k)) _
          (P.verts_subset_Γ (CellIdx.anti k) (by simpa using hmem_a_anti 0)) ha0_not]
      nlinarith
  -- Helper: for any lateral neighbor c' = tet 0 y, the center functional c(t) > 0, and
  -- f_{c'}(w) = (u' 2)*w.1 + (u' 3)*w.2 satisfies f_{c'}(w) = c(t) - (antiFunc0 - u') ⬝ᵥ lift t w
  have hlat_fn : ∀ (y : Fin P.q × Fin P.ν), CellIdx.tet ⟨0, P.hL_len_pos⟩ y ∈ P.neighbors (CellIdx.anti k) →
      let c' := CellIdx.tet ⟨0, P.hL_len_pos⟩ y
      let u' := rotVec (-α₀) (-β₀) (P.func c')
      let f : ℝ × ℝ → ℝ := fun w => u' 2 * w.1 + u' 3 * w.2
      let cval : ℝ := (antiFunc0 P.q - u') ⬝ᵥ lift t (0, 0)
      0 < cval ∧
      (∀ a b : ℝ, ∀ w₁ w₂ : ℝ × ℝ, f (a * w₁.1 + b * w₂.1, a * w₁.2 + b * w₂.2) = a * f w₁ + b * f w₂) ∧
      f z ≤ cval ∧
      (∀ w : ℝ × ℝ, (antiFunc0 P.q - u') ⬝ᵥ lift t w = 0 → f w = cval) := by
    intro y hy_nb c' u' f cval
    have hdecomp : ∀ w : ℝ × ℝ, (antiFunc0 P.q - u') ⬝ᵥ lift t w = cval - f w := by
      intro w; dsimp [cval, f]
      simp only [dotProduct, Fin.sum_univ_four, Pi.sub_apply, lift, antiFunc0,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    have hlin : ∀ a b : ℝ, ∀ w₁ w₂ : ℝ × ℝ,
        f (a * w₁.1 + b * w₂.1, a * w₁.2 + b * w₂.2) = a * f w₁ + b * f w₂ := by
      intro a b w₁ w₂; dsimp [f]; ring
    have hfz : f z ≤ cval := by
      have := hy0_nb c' hy_nb
      rw [hy0_eq, hdecomp z] at this; linarith
    have hfeq : ∀ w : ℝ × ℝ, (antiFunc0 P.q - u') ⬝ᵥ lift t w = 0 → f w = cval := by
      intro w hw; rw [hdecomp w] at hw; linarith
    -- Show 0 < cval by averaging over base B_k (at s=0) and base B_{k+1} (at s=1)
    have havg0 : lift 0 (0, 0) = ((P.ν : ℝ)⁻¹) • ∑ r : Fin P.ν, lift 0 (ca r.val) := by
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      fin_cases i
      · simp [lift, inv_mul_cancel₀ (ne_of_gt hν0R)]
      · simp [lift]
      · change (0 : ℝ) = (P.ν : ℝ)⁻¹ * ∑ r : Fin P.ν, Real.cos ((r.val : ℝ) * (2 * Real.pi / (P.ν : ℝ)))
        have h0 := sum_cos_regular hν 0
        have hcongr : ∑ r : Fin P.ν, Real.cos ((r.val : ℝ) * (2 * Real.pi / (P.ν : ℝ))) =
            ∑ r : Fin P.ν, Real.cos (0 + 2 * Real.pi * (r.val : ℝ) / (P.ν : ℝ)) :=
          Finset.sum_congr rfl fun r _ => by congr 1; ring
        rw [hcongr, h0, mul_zero]
      · change (0 : ℝ) = (P.ν : ℝ)⁻¹ * ∑ r : Fin P.ν, Real.sin ((r.val : ℝ) * (2 * Real.pi / (P.ν : ℝ)))
        have h0 := sum_sin_regular hν 0
        have hcongr : ∑ r : Fin P.ν, Real.sin ((r.val : ℝ) * (2 * Real.pi / (P.ν : ℝ))) =
            ∑ r : Fin P.ν, Real.sin (0 + 2 * Real.pi * (r.val : ℝ) / (P.ν : ℝ)) :=
          Finset.sum_congr rfl fun r _ => by congr 1; ring
        rw [hcongr, h0, mul_zero]
    have havg1 : lift 1 (0, 0) = ((P.ν : ℝ)⁻¹) • ∑ r : Fin P.ν, lift 1 (cb r.val) := by
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      fin_cases i
      · simp [lift]; field_simp [ne_of_gt hν0R]
      · simp [lift]; field_simp [ne_of_gt hν0R]
      · change (0 : ℝ) = (P.ν : ℝ)⁻¹ * ∑ r : Fin P.ν, Real.cos (φ + (r.val : ℝ) * (2 * Real.pi / (P.ν : ℝ)))
        have h0 := sum_cos_regular hν φ
        have hcongr : ∑ r : Fin P.ν, Real.cos (φ + (r.val : ℝ) * (2 * Real.pi / (P.ν : ℝ))) =
            ∑ r : Fin P.ν, Real.cos (φ + 2 * Real.pi * (r.val : ℝ) / (P.ν : ℝ)) :=
          Finset.sum_congr rfl fun r _ => by congr 1; ring
        rw [hcongr, h0, mul_zero]
      · change (0 : ℝ) = (P.ν : ℝ)⁻¹ * ∑ r : Fin P.ν, Real.sin (φ + (r.val : ℝ) * (2 * Real.pi / (P.ν : ℝ)))
        have h0 := sum_sin_regular hν φ
        have hcongr : ∑ r : Fin P.ν, Real.sin (φ + (r.val : ℝ) * (2 * Real.pi / (P.ν : ℝ))) =
            ∑ r : Fin P.ν, Real.sin (φ + 2 * Real.pi * (r.val : ℝ) / (P.ν : ℝ)) :=
          Finset.sum_congr rfl fun r _ => by congr 1; ring
        rw [hcongr, h0, mul_zero]
    have hdot_Rinv' : ∀ v : Fin 4 → ℝ,
        (antiFunc0 P.q - u') ⬝ᵥ v = (P.func (CellIdx.anti k) - P.func c') ⬝ᵥ rotVec α₀ β₀ v := by
      intro v; rw [← rotVec_dot α₀ β₀]
      have hsub_r : rotVec α₀ β₀ (antiFunc0 P.q - u') = P.func (CellIdx.anti k) - P.func c' := by
        have hadd := rotVec_add α₀ β₀ (antiFunc0 P.q) (-u')
        have hneg : rotVec α₀ β₀ (-u') = -(P.func c') := by
          have h1 := rotVec_smul α₀ β₀ (-1 : ℝ) u'
          have h2 : rotVec α₀ β₀ u' = P.func c' := by simpa [u'] using rotVec_neg_comp (-α₀) (-β₀) (P.func c')
          simpa [h2] using h1
        rw [sub_eq_add_neg, hadd, hRinv_anti0, hneg, ← sub_eq_add_neg]
      rw [hsub_r]
    -- Neither base can be completely contained in verts (tet 0 y) because base has ν ≥ 3
    -- points while tet 0 y has at most 2 points with any given k-coordinate (since a=b=1, q≥3)!
    have hbase_not_sub : ∀ (kk : Fin P.q), ¬ (P.baseB kk ⊆ P.verts c') := P.anti_base_not_sub y
    have hc0_pos : 0 < (antiFunc0 P.q - u') ⬝ᵥ lift 0 (0, 0) := by
      rw [havg0, dotProduct_smul, smul_eq_mul, dotProduct_sum]
      have hnn : ∀ r : Fin P.ν, 0 ≤ (antiFunc0 P.q - u') ⬝ᵥ lift 0 (ca r.val) := by
        intro r; rw [hdot_Rinv', sub_dotProduct]
        have hmem : rotVec α₀ β₀ (lift 0 (ca r.val)) ∈ P.verts (CellIdx.anti k) := by
          simpa [ca] using hmem_a_anti (r.val : ℤ)
        rw [P.func_eq (CellIdx.anti k) _ hmem]
        linarith [(P.func_spec c' _ (P.verts_subset_Γ (CellIdx.anti k) hmem)).1]
      have hex : ∃ r : Fin P.ν, 0 < (antiFunc0 P.q - u') ⬝ᵥ lift 0 (ca r.val) := by
        have hnot := hbase_not_sub k
        rw [Finset.not_subset] at hnot
        rcases hnot with ⟨v, hvb, hnv⟩
        rcases Finset.mem_image.mp hvb with ⟨r, _, rfl⟩
        refine ⟨r, ?_⟩
        have hpt : rotVec α₀ β₀ (lift 0 (ca r.val)) = gammaPt P.q P.ν P.p (k, r) := by
          have h1 := hlift_a (r.val : ℤ)
          simpa [ca, hRinv_toPt, gammaPt, add_comm] using congrArg (rotVec α₀ β₀) h1
        rw [hdot_Rinv', hpt, sub_dotProduct,
          P.func_eq (CellIdx.anti k) _ (Finset.mem_union_left _ hvb)]
        linarith [P.func_lt c' _ (P.verts_subset_Γ (CellIdx.anti k) (Finset.mem_union_left _ hvb)) hnv]
      rcases hex with ⟨r₀, hr₀⟩
      have hsum_pos : 0 < ∑ r : Fin P.ν, (antiFunc0 P.q - u') ⬝ᵥ lift 0 (ca r.val) := by
        have := Finset.sum_lt_sum (fun r _ => hnn r) ⟨r₀, Finset.mem_univ r₀, hr₀⟩
        simpa using this
      exact mul_pos (inv_pos.mpr hν0R) hsum_pos
    have hc1_pos : 0 < (antiFunc0 P.q - u') ⬝ᵥ lift 1 (0, 0) := by
      rw [havg1, dotProduct_smul, smul_eq_mul, dotProduct_sum]
      have hnn : ∀ r : Fin P.ν, 0 ≤ (antiFunc0 P.q - u') ⬝ᵥ lift 1 (cb r.val) := by
        intro r; rw [hdot_Rinv', sub_dotProduct]
        have hmem : rotVec α₀ β₀ (lift 1 (cb r.val)) ∈ P.verts (CellIdx.anti k) := by
          simpa [cb] using hmem_b_anti (r.val : ℤ)
        rw [P.func_eq (CellIdx.anti k) _ hmem]
        linarith [(P.func_spec c' _ (P.verts_subset_Γ (CellIdx.anti k) hmem)).1]
      have hex : ∃ r : Fin P.ν, 0 < (antiFunc0 P.q - u') ⬝ᵥ lift 1 (cb r.val) := by
        have hnot := hbase_not_sub (finAdd1 P.hqpos k)
        rw [Finset.not_subset] at hnot
        rcases hnot with ⟨v, hvb, hnv⟩
        rcases Finset.mem_image.mp hvb with ⟨r', _, rfl⟩
        -- Express gammaPt (finAdd1 k, r') = rotVec α₀ β₀ (lift 1 (cb r)) for some r : Fin ν
        -- Specifically, k + 1 = (finAdd1 k).val + d * q where d ∈ {0, 1}, so
        -- (finAdd1 k)*p + r'*q = (k + 1)*p + (r' - d*p)*q!
        let d : ℤ := ((k.val : ℤ) + 1) / (P.q : ℤ)
        let rZ : ℤ := ((r'.val : ℤ) - d * (P.p : ℤ)) % (P.ν : ℤ)
        let r : Fin P.ν := ⟨rZ.toNat, by
          have h1 : 0 ≤ rZ := Int.emod_nonneg _ (by omega)
          have h2 : rZ < (P.ν : ℤ) := Int.emod_lt_of_pos _ (by omega)
          omega⟩
        refine ⟨r, ?_⟩
        have hpt : rotVec α₀ β₀ (lift 1 (cb r.val)) = gammaPt P.q P.ν P.p (finAdd1 P.hqpos k, r') := by
          have h1 := hlift_b (r.val : ℤ)
          have h2 : rotVec α₀ β₀ (lift 1 (cb r.val)) =
              toPt P.q P.ν (1 + (k.val : ℤ)) (((P.p : ℤ) + (r.val : ℤ) * (P.q : ℤ)) + (k.val : ℤ) * (P.p : ℤ)) := by
            simpa [cb, hRinv_toPt] using congrArg (rotVec α₀ β₀) h1
          rw [h2]
          have hk_div : 1 + (k.val : ℤ) = ((finAdd1 P.hqpos k).val : ℤ) + d * (P.q : ℤ) := by
            have hm := Int.mul_ediv_add_emod ((k.val : ℤ) + 1) (P.q : ℤ)
            have hmod : ((k.val : ℤ) + 1) % (P.q : ℤ) = ((finAdd1 P.hqpos k).val : ℤ) := by
              change ((k.val : ℤ) + 1) % (P.q : ℤ) = (((k.val + 1) % P.q : ℕ) : ℤ)
              have h1 : (k.val : ℤ) + 1 = ((k.val + 1 : ℕ) : ℤ) := (Nat.cast_succ k.val).symm
              rw [h1]; exact_mod_cast (by rfl : (k.val + 1) % P.q = (k.val + 1) % P.q)
            dsimp [d]; linarith
          have hr_cast : (r.val : ℤ) = rZ := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
          have hs_div : ((P.p : ℤ) + (r.val : ℤ) * (P.q : ℤ)) + (k.val : ℤ) * (P.p : ℤ) =
              (((finAdd1 P.hqpos k).val : ℤ) * (P.p : ℤ) + (r'.val : ℤ) * (P.q : ℤ)) +
                (-(((r'.val : ℤ) - d * (P.p : ℤ)) / (P.ν : ℤ))) * ((P.q : ℤ) * (P.ν : ℤ)) := by
            have hm := Int.mul_ediv_add_emod ((r'.val : ℤ) - d * (P.p : ℤ)) (P.ν : ℤ)
            rw [hr_cast]; dsimp [rZ]
            linear_combination (P.p : ℤ) * hk_div + (P.q : ℤ) * hm
          rw [hk_div, hs_div, toPt_add_q P.q P.ν P.hqpos, toPt_add_qν P.q P.ν P.hqpos P.hνpos]
          rfl
        rw [hdot_Rinv', hpt, sub_dotProduct,
          P.func_eq (CellIdx.anti k) _ (Finset.mem_union_right _ hvb)]
        linarith [P.func_lt c' _ (P.verts_subset_Γ (CellIdx.anti k) (Finset.mem_union_right _ hvb)) hnv]
      rcases hex with ⟨r₀, hr₀⟩
      have hsum_pos : 0 < ∑ r : Fin P.ν, (antiFunc0 P.q - u') ⬝ᵥ lift 1 (cb r.val) := by
        have := Finset.sum_lt_sum (fun r _ => hnn r) ⟨r₀, Finset.mem_univ r₀, hr₀⟩
        simpa using this
      exact mul_pos (inv_pos.mpr hν0R) hsum_pos
    have hcval_pos : 0 < cval := by
      have hlift_comb : lift t (0, 0) = (1 - t) • lift 0 (0, 0) + t • lift 1 (0, 0) := by
        ext i; fin_cases i <;> simp [lift]
      dsimp [cval]
      rw [hlift_comb, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      rcases ht_bounds with ⟨ht0, ht1⟩
      rcases eq_or_lt_of_le ht0 with ht0_eq | ht0'
      · rw [← ht0_eq]; linarith only [hc0_pos]
      · nlinarith only [ht0', ht1, hc0_pos, hc1_pos]
    exact ⟨hcval_pos, hlin, hfz, hfeq⟩
  -- Helper: lift t preserves convex hull (via Rinv ∘ lift t affine)
  have hlift_convexHull : ∀ {K : ℕ} (w : Fin K → ℝ × ℝ),
      (∀ j : Fin K, rotVec α₀ β₀ (lift t (w j)) ∈ convexHull ℝ (P.verts (CellIdx.anti k) : Set (Fin 4 → ℝ))) →
      z ∈ convexHull ℝ (Set.range w) →
      q₀ ∈ convexHull ℝ (P.verts (CellIdx.anti k) : Set (Fin 4 → ℝ)) := by
    intro K w hw_mem hz_mem
    rw [convexHull_eq] at hz_mem
    rcases hz_mem with ⟨ι, s, wt, pt, hwt0, hwt1, hpt, hz_eq⟩
    rw [Finset.centerMass_eq_of_sum_1 s pt hwt1] at hz_eq
    have hq0_eq : q₀ = ∑ i ∈ s, wt i • rotVec α₀ β₀ (lift t (pt i)) := by
      have h1 : q₀ = rotVec α₀ β₀ (lift t z) := by
        rw [← hy0_eq]; simpa [y₀] using (rotVec_neg_comp (-α₀) (-β₀) q₀).symm
      rw [h1]
      have hlift_sum : lift t z = ∑ i ∈ s, wt i • lift t (pt i) := by
        ext d
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        fin_cases d
        · change 1 - t + t * Real.cos (2 * Real.pi / (P.q : ℝ)) =
              ∑ x ∈ s, wt x * (1 - t + t * Real.cos (2 * Real.pi / (P.q : ℝ)))
          rw [← Finset.sum_mul, hwt1, one_mul]
        · change t * Real.sin (2 * Real.pi / (P.q : ℝ)) =
              ∑ x ∈ s, wt x * (t * Real.sin (2 * Real.pi / (P.q : ℝ)))
          rw [← Finset.sum_mul, hwt1, one_mul]
        · change z.1 = ∑ x ∈ s, wt x * (pt x).1
          have := congrArg Prod.fst hz_eq
          simpa [Prod.fst_sum, Prod.smul_mk] using this.symm
        · change z.2 = ∑ x ∈ s, wt x * (pt x).2
          have := congrArg Prod.snd hz_eq
          simpa [Prod.snd_sum, Prod.smul_mk] using this.symm
      rw [hlift_sum]
      change (rotLin α₀ β₀) (∑ i ∈ s, wt i • lift t (pt i)) = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl
    rw [hq0_eq]
    refine (convex_convexHull ℝ _).sum_mem hwt0 hwt1 fun i hi => ?_
    rcases hpt i hi with ⟨j, hj⟩
    rw [← hj]; exact hw_mem j
  -- Helper: the two lateral triangle families in neighbors (anti k)
  -- 1) Downward triangle c_down r = tet 0 (k, r) contains {a_r, b_r, b_{r-1}} (after Rinv)
  -- 2) Upward triangle c_up r = tet 0 (gAdd (k, r) (-1) (q - p)) contains {a_r, a_{r+1}, b_r} (after Rinv)
  have hfp0_eq : P.L[0]'P.hL_len_pos = P.fp₀ := P.hL_head
  have ha0_1 : (P.L[0]'P.hL_len_pos).a = 1 := by rw [hfp0_eq]; rfl
  have hb0_1 : (P.L[0]'P.hL_len_pos).b = 1 := by rw [hfp0_eq]; rfl
  have ha'0_p : (P.L[0]'P.hL_len_pos).a' = P.p := by
    rw [hfp0_eq]; simp [fp₀, FareyPair.initPair, FareyPair.a']
  have hb'0_qp : (P.L[0]'P.hL_len_pos).b' = P.q - P.p := by
    rw [hfp0_eq]; simp [fp₀, FareyPair.initPair, FareyPair.b']
  have hdown_verts : ∀ r : Fin P.ν,
      let c' := CellIdx.tet ⟨0, P.hL_len_pos⟩ (k, r)
      c' ∈ P.neighbors (CellIdx.anti k) ∧
      rotVec α₀ β₀ (lift 0 (ca r.val)) ∈ P.verts c' ∧
      rotVec α₀ β₀ (lift 1 (cb r.val)) ∈ P.verts c' ∧
      rotVec α₀ β₀ (lift 1 (u2 (φ + ((r.val : ℤ) - 1 : ℤ) * δ))) ∈ P.verts c' := by
    intro r c'
    refine ⟨by simp [neighbors, c'], ?_, ?_, ?_⟩
    · have h1 := hlift_a (r.val : ℤ)
      have h2 : rotVec α₀ β₀ (lift 0 (ca r.val)) = P.tetV ⟨0, P.hL_len_pos⟩ (k, r) 0 := by
        simpa [ca, hRinv_toPt, tetV, add_comm] using congrArg (rotVec α₀ β₀) h1
      rw [h2]; simp [c', verts]
    · have h1 := hlift_b (r.val : ℤ)
      have h2 : rotVec α₀ β₀ (lift 1 (cb r.val)) = P.tetV ⟨0, P.hL_len_pos⟩ (k, r) 1 := by
        have := congrArg (rotVec α₀ β₀) h1
        rw [hRinv_toPt] at this
        simpa [cb, tetV, ha0_1, ha'0_p] using this.trans (by congr 1 <;> ring)
      rw [h2]; simp [c', verts]
    · have h1 := hlift_b ((r.val : ℤ) - 1)
      have h2 : rotVec α₀ β₀ (lift 1 (u2 (φ + ((r.val : ℤ) - 1 : ℤ) * δ))) =
          P.tetV ⟨0, P.hL_len_pos⟩ (k, r) 2 := by
        have := congrArg (rotVec α₀ β₀) h1
        rw [hRinv_toPt] at this
        have hb'Z : ((P.L[0]'P.hL_len_pos).b' : ℤ) = (P.q : ℤ) - (P.p : ℤ) := by
          rw [hb'0_qp]; omega
        simp only [tetV, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hb0_1, hb'Z]
        exact this.trans (by congr 1 <;> [push_cast; push_cast] <;> ring)
      rw [h2]; simp [c', verts]
  have hup_verts : ∀ r : Fin P.ν,
      let y := gAdd P.p P.hqpos P.hνpos (k, r) (-1) ((P.q : ℤ) - (P.p : ℤ))
      let c' := CellIdx.tet ⟨0, P.hL_len_pos⟩ y
      c' ∈ P.neighbors (CellIdx.anti k) ∧
      rotVec α₀ β₀ (lift 0 (ca r.val)) ∈ P.verts c' ∧
      rotVec α₀ β₀ (lift 0 (u2 (((r.val : ℤ) + 1 : ℤ) * δ))) ∈ P.verts c' ∧
      rotVec α₀ β₀ (lift 1 (cb r.val)) ∈ P.verts c' := by
    intro r y c'
    have hdvd_up : (P.q : ℤ) ∣ ((P.q : ℤ) - (P.p : ℤ)) - (-1 : ℤ) * (P.p : ℤ) := ⟨1, by ring⟩
    have hy_fst : y.1 = finSub1 P.hqpos k := by
      apply Fin.ext; dsimp [y, gAdd, encodeIdx, finSub1]
      have hmod : ((k.val : ℤ) + -1) % (P.q : ℤ) = (((k.val + P.q - 1) % P.q : ℕ) : ℤ) := by
        have h1 : (k.val : ℤ) + -1 = ((k.val + P.q - 1 : ℕ) : ℤ) + (-1 : ℤ) * (P.q : ℤ) := by
          have := k.isLt; omega
        rw [h1, Int.add_mul_emod_self_right]
        exact_mod_cast (by rfl : (k.val + P.q - 1) % P.q = (k.val + P.q - 1) % P.q)
      rw [hmod]; exact Int.toNat_natCast _
    have hc'_nb : c' ∈ P.neighbors (CellIdx.anti k) := by
      simp only [neighbors, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      right; refine ⟨y.2, ?_⟩
      dsimp [c']; congr 1; exact Prod.ext hy_fst.symm rfl
    have hv0 : P.tetV ⟨0, P.hL_len_pos⟩ y 0 =
        toPt P.q P.ν ((k.val : ℤ) - 1) ((k.val : ℤ) * (P.p : ℤ) + (r.val : ℤ) * (P.q : ℤ) + (P.q : ℤ) - (P.p : ℤ)) := by
      have := gammaPt_gAdd P.p P.hqpos P.hνpos (k, r) hdvd_up
      simpa [y, tetV, gammaPt, sub_eq_add_neg, add_assoc] using this
    have hshift_y : ∀ da ds : ℤ,
        toPt P.q P.ν ((y.1.val : ℤ) + da)
          ((y.1.val : ℤ) * (P.p : ℤ) + (y.2.val : ℤ) * (P.q : ℤ) + ds) =
        toPt P.q P.ν ((k.val : ℤ) - 1 + da)
          ((k.val : ℤ) * (P.p : ℤ) + (r.val : ℤ) * (P.q : ℤ) + (P.q : ℤ) - (P.p : ℤ) + ds) := by
      intro da ds
      have := congrArg (rotVec (2 * Real.pi * (da : ℝ) / (P.q : ℝ))
        (2 * Real.pi * (ds : ℝ) / ((P.q : ℝ) * (P.ν : ℝ)))) hv0
      simpa [tetV, rotVec_toPt, add_assoc] using this
    have hb'Z : ((P.L[0]'P.hL_len_pos).b' : ℤ) = (P.q : ℤ) - (P.p : ℤ) := by rw [hb'0_qp]; omega
    refine ⟨hc'_nb, ?_, ?_, ?_⟩
    · -- rotVec (lift 0 (ca r)) = tetV 0 y 2
      have h1 := hlift_a (r.val : ℤ)
      have h2 : rotVec α₀ β₀ (lift 0 (ca r.val)) = P.tetV ⟨0, P.hL_len_pos⟩ y 2 := by
        have := congrArg (rotVec α₀ β₀) h1
        rw [hRinv_toPt] at this
        simp only [tetV, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hb0_1, hb'Z]
        rw [sub_eq_add_neg, hshift_y]
        simpa [ca] using this.trans (by congr 1 <;> ring)
      rw [h2]; simp [c', verts]
    · -- rotVec (lift 0 (u2 ((r+1)*δ))) = tetV 0 y 1
      have h1 := hlift_a ((r.val : ℤ) + 1)
      have h2 : rotVec α₀ β₀ (lift 0 (u2 (((r.val : ℤ) + 1 : ℤ) * δ))) = P.tetV ⟨0, P.hL_len_pos⟩ y 1 := by
        have := congrArg (rotVec α₀ β₀) h1
        rw [hRinv_toPt] at this
        simp only [tetV, Matrix.cons_val_one, ha0_1, ha'0_p]
        rw [hshift_y]
        exact this.trans (by congr 1 <;> [push_cast; push_cast] <;> ring)
      rw [h2]; simp [c', verts]
    · -- rotVec (lift 1 (cb r)) = tetV 0 y 3
      have h1 := hlift_b (r.val : ℤ)
      have h2 : rotVec α₀ β₀ (lift 1 (cb r.val)) = P.tetV ⟨0, P.hL_len_pos⟩ y 3 := by
        have := congrArg (rotVec α₀ β₀) h1
        rw [hRinv_toPt] at this
        simp only [tetV, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, ha0_1, hb0_1, ha'0_p, hb'Z]
        have h3 := hshift_y ((1 : ℤ) + (1 : ℤ)) ((P.p : ℤ) - ((P.q : ℤ) - (P.p : ℤ)))
        have h3' : toPt P.q P.ν ((y.1.val : ℤ) + 1 + 1)
            ((y.1.val : ℤ) * (P.p : ℤ) + (y.2.val : ℤ) * (P.q : ℤ) + (P.p : ℤ) - ((P.q : ℤ) - (P.p : ℤ))) =
            toPt P.q P.ν ((k.val : ℤ) - 1 + (1 + 1))
            ((k.val : ℤ) * (P.p : ℤ) + (r.val : ℤ) * (P.q : ℤ) + (P.q : ℤ) - (P.p : ℤ) + ((P.p : ℤ) - ((P.q : ℤ) - (P.p : ℤ)))) := by
          simpa [add_assoc, sub_eq_add_neg] using h3
        push_cast
        rw [h3']
        simpa [cb] using this.trans (by congr 1 <;> ring)
      rw [h2]; simp [c', verts]
  -- Useful cross2 & periodicity helpers for u2
  have hcross_u2 : ∀ a b : ℝ, cross2 (u2 a) (u2 b) = Real.sin (b - a) := by
    intro a b; unfold cross2 u2; rw [Real.sin_sub]; ring
  have hu2_per : ∀ θ : ℝ, ∀ m : ℤ, u2 (θ + (m : ℝ) * (2 * Real.pi)) = u2 θ := by
    intro θ m; unfold u2
    rw [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_lt_pi : δ < Real.pi := by
    dsimp [δ]; rw [div_lt_iff₀ hν0R]; nlinarith [Real.pi_pos]
  have hφ_pos : 0 < φ := by dsimp [φ]; have : (0 : ℝ) < P.p := Nat.cast_pos.mpr hp0; positivity
  have hφ_lt_δ : φ < δ := by
    dsimp [φ, δ]; rw [div_lt_div_iff₀ (mul_pos hq0R hν0R) hν0R]
    have hpqR : (P.p : ℝ) < P.q := by exact_mod_cast hpq
    have h1 : (P.p : ℝ) * (P.ν : ℝ) < (P.q : ℝ) * (P.ν : ℝ) := by nlinarith
    have := mul_lt_mul_of_pos_left h1 (show 0 < 2 * Real.pi by positivity); linarith
  have hsin_δ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ_pos hδ_lt_pi
  have hsin_φ : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ_pos (lt_trans hφ_lt_δ hδ_lt_pi)
  have hsin_δφ : 0 < Real.sin (δ - φ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  -- Helper: vanishing of (antiFunc0 - R (func c')) on a vertex in verts (anti k) ∩ verts c'
  have hvanish : ∀ (c' : CellIdx P.q P.ν P.L.length) (v : Fin 4 → ℝ),
      rotVec α₀ β₀ v ∈ P.verts (CellIdx.anti k) → rotVec α₀ β₀ v ∈ P.verts c' →
      (antiFunc0 P.q - rotVec (-α₀) (-β₀) (P.func c')) ⬝ᵥ v = 0 := by
    intro c' v hv1 hv2
    rw [← rotVec_dot α₀ β₀]
    have hsub_r : rotVec α₀ β₀ (antiFunc0 P.q - rotVec (-α₀) (-β₀) (P.func c')) =
        P.func (CellIdx.anti k) - P.func c' := by
      have hadd := rotVec_add α₀ β₀ (antiFunc0 P.q) (-(rotVec (-α₀) (-β₀) (P.func c')))
      have hneg : rotVec α₀ β₀ (-(rotVec (-α₀) (-β₀) (P.func c'))) = -(P.func c') := by
        have h1 := rotVec_smul α₀ β₀ (-1 : ℝ) (rotVec (-α₀) (-β₀) (P.func c'))
        have h2 : rotVec α₀ β₀ (rotVec (-α₀) (-β₀) (P.func c')) = P.func c' := by
          simpa using rotVec_neg_comp (-α₀) (-β₀) (P.func c')
        simpa [h2] using h1
      rw [sub_eq_add_neg, hadd, hRinv_anti0, hneg, ← sub_eq_add_neg]
    rw [hsub_r, sub_dotProduct, P.func_eq (CellIdx.anti k) _ hv1, P.func_eq c' _ hv2, sub_self]
  -- Helper: wraparound for ca ((r+1)%ν) and cb ((r+ν-1)%ν)
  have hca_succ : ∀ r : Fin P.ν,
      ca ((r.val + 1) % P.ν) = u2 (((r.val : ℤ) + 1 : ℤ) * δ) := by
    intro r; dsimp [ca]
    by_cases hlt : r.val + 1 < P.ν
    · rw [Nat.mod_eq_of_lt hlt]; push_cast; rfl
    · have heq : r.val + 1 = P.ν := by have := r.isLt; omega
      rw [heq, Nat.mod_self]
      have h1 : (((r.val : ℤ) + 1 : ℤ) : ℝ) * δ = (0 : ℝ) * δ + (1 : ℤ) * (2 * Real.pi) := by
        have : (r.val : ℝ) + 1 = (P.ν : ℝ) := by exact_mod_cast heq
        dsimp [δ]; push_cast; field_simp [ne_of_gt hν0R]; linarith
      rw [h1, hu2_per]; simp
  have hcb_pred : ∀ r : Fin P.ν,
      cb ((r.val + P.ν - 1) % P.ν) = u2 (φ + ((r.val : ℤ) - 1 : ℤ) * δ) := by
    intro r; dsimp [cb]
    by_cases h0 : r.val = 0
    · rw [h0]; simp only [zero_add, Nat.mod_eq_of_lt (by omega : P.ν - 1 < P.ν), Nat.cast_zero, zero_sub]
      have h1 : φ + ((P.ν - 1 : ℕ) : ℝ) * δ = (φ + (-1 : ℤ) * δ) + (1 : ℤ) * (2 * Real.pi) := by
        have : ((P.ν - 1 : ℕ) : ℝ) = (P.ν : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ P.ν)
        dsimp [δ]; push_cast; rw [this]; field_simp [ne_of_gt hν0R]; ring
      rw [h1, hu2_per]
    · have heq : (r.val + P.ν - 1) % P.ν = r.val - 1 := by
        have h1 : r.val + P.ν - 1 = (r.val - 1) + P.ν := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := r.isLt; omega)]
      rw [heq]
      have hcast : ((r.val - 1 : ℕ) : ℝ) = (r.val : ℝ) - 1 := by
        exact_mod_cast Nat.cast_sub (by omega : 1 ≤ r.val)
      push_cast; rw [hcast]
  -- Now split into 3 cases: t = 0, t = 1, and 0 < t < 1!
  have hmem_a_nat : ∀ r : ℕ, rotVec α₀ β₀ (lift 0 (ca r)) ∈ P.verts (CellIdx.anti k) := by
    intro r; dsimp only [ca]; rw [← Int.cast_natCast r]; exact hmem_a_anti (r : ℤ)
  have hmem_b_nat : ∀ r : ℕ, rotVec α₀ β₀ (lift 1 (cb r)) ∈ P.verts (CellIdx.anti k) := by
    intro r; dsimp only [cb]; rw [← Int.cast_natCast r]; exact hmem_b_anti (r : ℤ)
  by_cases ht0 : t = 0
  · -- Case t = 0: ν-gon w r = ca r
    let w : Fin P.ν → ℝ × ℝ := fun r => ca r.val
    have hz_hull : z ∈ convexHull ℝ (Set.range w) := by
      have h0 := mem_convexHull_regular_poly hν 0 hsin_δ z (fun r => by
        have ⟨hc'_nb, ha_r, ha_r1, _⟩ := hup_verts r
        have ⟨hc_pos, hf_lin, hf_z, hf_eq⟩ := hlat_fn _ hc'_nb
        refine ⟨fun w => rotVec (-α₀) (-β₀) (P.func _) 2 * w.1 + rotVec (-α₀) (-β₀) (P.func _) 3 * w.2,
          _, hc_pos, hf_lin, ?_, ?_, hf_z⟩
        · apply hf_eq; rw [ht0]
          change (antiFunc0 P.q - _) ⬝ᵥ lift 0 (Real.cos (0 + (r.val : ℝ) * δ), Real.sin (0 + (r.val : ℝ) * δ)) = 0
          rw [zero_add]; exact hvanish _ _ (hmem_a_nat r.val) ha_r
        · apply hf_eq; rw [ht0]
          change (antiFunc0 P.q - _) ⬝ᵥ lift 0 (Real.cos (0 + (((r.val + 1) % P.ν : ℕ) : ℝ) * δ),
            Real.sin (0 + (((r.val + 1) % P.ν : ℕ) : ℝ) * δ)) = 0
          rw [zero_add]
          change (antiFunc0 P.q - _) ⬝ᵥ lift 0 (ca ((r.val + 1) % P.ν)) = 0
          rw [hca_succ]; exact hvanish _ _ (hmem_a_anti ((r.val : ℤ) + 1)) ha_r1)
      convert h0 using 2; ext pt; simp [w, ca, u2, δ]
    exact hlift_convexHull w (fun r => by rw [ht0]; exact subset_convexHull ℝ _ (hmem_a_nat r.val)) hz_hull
  · by_cases ht1 : t = 1
    · -- Case t = 1: ν-gon w r = cb r
      let w : Fin P.ν → ℝ × ℝ := fun r => cb r.val
      have hz_hull : z ∈ convexHull ℝ (Set.range w) := by
        exact mem_convexHull_regular_poly hν φ hsin_δ z (fun r => by
          let r1 : Fin P.ν := ⟨(r.val + 1) % P.ν, Nat.mod_lt _ P.hνpos⟩
          have ⟨hc'_nb, _, hb_r1, hb_r⟩ := hdown_verts r1
          have ⟨hc_pos, hf_lin, hf_z, hf_eq⟩ := hlat_fn _ hc'_nb
          have hpred : ((r1.val + P.ν - 1) % P.ν) = r.val := by
            have := congrArg Fin.val (finSub1_finAdd1 P.hνpos r)
            simpa [r1, finAdd1, finSub1] using this
          have hb_r' : rotVec α₀ β₀ (lift 1 (cb r.val)) ∈ P.verts (CellIdx.tet ⟨0, P.hL_len_pos⟩ (k, r1)) := by
            rw [← hpred, hcb_pred r1]; exact hb_r
          refine ⟨fun w => rotVec (-α₀) (-β₀) (P.func _) 2 * w.1 + rotVec (-α₀) (-β₀) (P.func _) 3 * w.2,
            _, hc_pos, hf_lin, ?_, ?_, hf_z⟩
          · apply hf_eq; rw [ht1]; exact hvanish _ _ (hmem_b_nat r.val) hb_r'
          · apply hf_eq; rw [ht1]; exact hvanish _ _ (hmem_b_nat r1.val) hb_r1)
      exact hlift_convexHull w (fun r => by rw [ht1]; exact subset_convexHull ℝ _ (hmem_b_nat r.val)) hz_hull
    · -- Case 0 < t < 1: 2ν-gon alternating (1-t)•ca r + t•cb (r-1) and (1-t)•ca r + t•cb r
      have ht_pos : 0 < t := lt_of_le_of_ne ht_bounds.1 (Ne.symm ht0)
      have h1mt_pos : 0 < 1 - t := by linarith [lt_of_le_of_ne ht_bounds.2 ht1]
      let w : Fin (2 * P.ν) → ℝ × ℝ := fun j =>
        if j.val % 2 = 0 then
          ((1 - t) * (ca (j.val / 2)).1 + t * (cb ((j.val / 2 + P.ν - 1) % P.ν)).1,
           (1 - t) * (ca (j.val / 2)).2 + t * (cb ((j.val / 2 + P.ν - 1) % P.ν)).2)
        else
          ((1 - t) * (ca (j.val / 2)).1 + t * (cb (j.val / 2)).1,
           (1 - t) * (ca (j.val / 2)).2 + t * (cb (j.val / 2)).2)
      have hlift_seg0 : ∀ a b : ℝ × ℝ,
          lift t ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2) =
          (1 - t) • lift 0 a + t • lift 1 b := by
        intro a b; ext d; fin_cases d <;> simp [lift]
      have hz_hull : z ∈ convexHull ℝ (Set.range w) := by
        apply mem_convexHull_antiprism_slice hν φ t ht_pos h1mt_pos hsin_δ hsin_φ hsin_δφ z
        · intro r
          have ⟨hc'_nb, ha_r, hb_r, hb_rm1⟩ := hdown_verts r
          have ⟨hc_pos, hf_lin, hf_z, hf_eq⟩ := hlat_fn _ hc'_nb
          refine ⟨fun w => rotVec (-α₀) (-β₀) (P.func _) 2 * w.1 + rotVec (-α₀) (-β₀) (P.func _) 3 * w.2,
            _, hc_pos, hf_lin, ?_, ?_, hf_z⟩
          · apply hf_eq
            change (antiFunc0 P.q - _) ⬝ᵥ lift t ((1 - t) * (ca r.val).1 + t * (cb ((r.val + P.ν - 1) % P.ν)).1,
              (1 - t) * (ca r.val).2 + t * (cb ((r.val + P.ν - 1) % P.ν)).2) = 0
            rw [hlift_seg0, dotProduct_add, dotProduct_smul, dotProduct_smul,
              smul_eq_mul, smul_eq_mul, hcb_pred r,
              hvanish _ _ (hmem_a_nat r.val) ha_r,
              hvanish _ _ (hmem_b_anti ((r.val : ℤ) - 1)) hb_rm1]
            ring
          · apply hf_eq
            change (antiFunc0 P.q - _) ⬝ᵥ lift t ((1 - t) * (ca r.val).1 + t * (cb r.val).1,
              (1 - t) * (ca r.val).2 + t * (cb r.val).2) = 0
            rw [hlift_seg0, dotProduct_add, dotProduct_smul, dotProduct_smul,
              smul_eq_mul, smul_eq_mul,
              hvanish _ _ (hmem_a_nat r.val) ha_r,
              hvanish _ _ (hmem_b_nat r.val) hb_r]
            ring
        · intro r
          have ⟨hc'_nb, ha_r, ha_r1, hb_r⟩ := hup_verts r
          have ⟨hc_pos, hf_lin, hf_z, hf_eq⟩ := hlat_fn _ hc'_nb
          refine ⟨fun w => rotVec (-α₀) (-β₀) (P.func _) 2 * w.1 + rotVec (-α₀) (-β₀) (P.func _) 3 * w.2,
            _, hc_pos, hf_lin, ?_, ?_, hf_z⟩
          · apply hf_eq
            change (antiFunc0 P.q - _) ⬝ᵥ lift t ((1 - t) * (ca r.val).1 + t * (cb r.val).1,
              (1 - t) * (ca r.val).2 + t * (cb r.val).2) = 0
            rw [hlift_seg0, dotProduct_add, dotProduct_smul, dotProduct_smul,
              smul_eq_mul, smul_eq_mul,
              hvanish _ _ (hmem_a_nat r.val) ha_r,
              hvanish _ _ (hmem_b_nat r.val) hb_r]
            ring
          · apply hf_eq
            change (antiFunc0 P.q - _) ⬝ᵥ lift t ((1 - t) * (ca ((r.val + 1) % P.ν)).1 + t * (cb r.val).1,
              (1 - t) * (ca ((r.val + 1) % P.ν)).2 + t * (cb r.val).2) = 0
            rw [hlift_seg0, dotProduct_add, dotProduct_smul, dotProduct_smul,
              smul_eq_mul, smul_eq_mul, hca_succ r,
              hvanish _ _ (hmem_a_anti ((r.val : ℤ) + 1)) ha_r1,
              hvanish _ _ (hmem_b_nat r.val) hb_r]
            ring
      -- Finally show each rotVec α₀ β₀ (lift t (w j)) lies in convexHull ℝ (verts (anti k))
      have hlift_seg : ∀ a b : ℝ × ℝ,
          rotVec α₀ β₀ (lift t ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2)) =
          (1 - t) • rotVec α₀ β₀ (lift 0 a) + t • rotVec α₀ β₀ (lift 1 b) := fun a b => by
        rw [hlift_seg0, rotVec_add, rotVec_smul, rotVec_smul]
      exact hlift_convexHull w (fun j => by
        let r : Fin P.ν := ⟨j.val / 2, by have := j.isLt; omega⟩
        by_cases heven : j.val % 2 = 0
        · have hwj : w j = ((1 - t) * (ca r.val).1 + t * (cb ((r.val + P.ν - 1) % P.ν)).1,
              (1 - t) * (ca r.val).2 + t * (cb ((r.val + P.ν - 1) % P.ν)).2) := by
            simp only [w, heven, ↓reduceIte, r]
          rw [hwj, hlift_seg, hcb_pred r]
          exact convex_convexHull ℝ _
            (subset_convexHull ℝ _ (hmem_a_nat r.val))
            (subset_convexHull ℝ _ (hmem_b_anti ((r.val : ℤ) - 1)))
            (le_of_lt h1mt_pos) (le_of_lt ht_pos) (by ring)
        · have hwj : w j = ((1 - t) * (ca r.val).1 + t * (cb r.val).1,
              (1 - t) * (ca r.val).2 + t * (cb r.val).2) := by
            simp only [w, heven, ↓reduceIte, r]
          rw [hwj, hlift_seg]
          exact convex_convexHull ℝ _
            (subset_convexHull ℝ _ (hmem_a_nat r.val))
            (subset_convexHull ℝ _ (hmem_b_nat r.val))
            (le_of_lt h1mt_pos) (le_of_lt ht_pos) (by ring)) hz_hull

private lemma hrep (c : CellIdx P.q P.ν P.L.length) (p_vec : Fin 4 → ℝ)
    (h : 0 < P.func c ⬝ᵥ p_vec ∧ ∀ c' ∈ P.neighbors c, 0 ≤ (P.func c - P.func c') ⬝ᵥ p_vec) :
    ∃ t : ℝ, 0 < t ∧ ∃ y ∈ convexHull ℝ (P.verts c : Set (Fin 4 → ℝ)), p_vec = t • y := by
  cases c with
  | tet idx x => exact P.hrep_tet idx x p_vec h.1 h.2
  | anti k => exact P.hrep_anti k p_vec h.1 h.2

private lemma ridge_inter_tet (idx : Fin P.L.length) (x : Fin P.q × Fin P.ν)
    (c₁ : CellIdx P.q P.ν P.L.length) (hc₁ : c₁ ∈ P.neighbors (CellIdx.tet idx x))
    (c₂ : CellIdx P.q P.ν P.L.length) (hc₂ : c₂ ∈ P.neighbors (CellIdx.tet idx x)) (hne : c₁ ≠ c₂) :
    (P.verts (CellIdx.tet idx x) ∩ P.verts c₁ ∩ P.verts c₂).card ≤ 2 := by
  have hcard_pair : ∀ a b : Fin 4 → ℝ, ({a, b} : Finset (Fin 4 → ℝ)).card ≤ 2 := by
    intro a b; have := Finset.card_insert_le a ({b} : Finset _); simp at this; omega
  simp only [neighbors, Finset.mem_insert, Finset.mem_singleton] at hc₁ hc₂
  have hex₁ : ∃ i : Fin 4, c₁ = P.tetNb idx x i := by
    rcases hc₁ with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  have hex₂ : ∃ j : Fin 4, c₂ = P.tetNb idx x j := by
    rcases hc₂ with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  rcases hex₁ with ⟨i, rfl⟩
  rcases hex₂ with ⟨j, rfl⟩
  have hij : i ≠ j := fun h => hne (by rw [h])
  have hnot_i : P.tetV idx x i ∉ P.verts (P.tetNb idx x i) := (P.tetNb_face idx x i).2
  have hnot_j : P.tetV idx x j ∉ P.verts (P.tetNb idx x j) := (P.tetNb_face idx x j).2
  have hsub_pair : ∀ a b : Fin 4,
      (∀ m : Fin 4, m = i ∨ m = j ∨ m = a ∨ m = b) →
      P.verts (CellIdx.tet idx x) ∩ P.verts (P.tetNb idx x i) ∩ P.verts (P.tetNb idx x j) ⊆
        {P.tetV idx x a, P.tetV idx x b} := by
    intro a b hall v hv
    rcases Finset.mem_inter.mp hv with ⟨hv1, hvj⟩
    rcases Finset.mem_inter.mp hv1 with ⟨hvc, hvi⟩
    simp only [verts, Finset.mem_insert, Finset.mem_singleton] at hvc
    have hex_m : ∃ m : Fin 4, v = P.tetV idx x m := by
      rcases hvc with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    rcases hex_m with ⟨m, rfl⟩
    rcases hall m with rfl | rfl | rfl | rfl
    · exact absurd hvi hnot_i
    · exact absurd hvj hnot_j
    · simp
    · simp
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact le_trans (Finset.card_le_card (hsub_pair 2 3 fun m => by fin_cases m <;> simp)) (hcard_pair _ _)
  · exact le_trans (Finset.card_le_card (hsub_pair 1 3 fun m => by fin_cases m <;> simp)) (hcard_pair _ _)
  · exact le_trans (Finset.card_le_card (hsub_pair 1 2 fun m => by fin_cases m <;> simp)) (hcard_pair _ _)
  · exact le_trans (Finset.card_le_card (hsub_pair 2 3 fun m => by fin_cases m <;> simp)) (hcard_pair _ _)
  · exact absurd rfl hij
  · exact le_trans (Finset.card_le_card (hsub_pair 0 3 fun m => by fin_cases m <;> simp)) (hcard_pair _ _)
  · exact le_trans (Finset.card_le_card (hsub_pair 0 2 fun m => by fin_cases m <;> simp)) (hcard_pair _ _)
  · exact le_trans (Finset.card_le_card (hsub_pair 1 3 fun m => by fin_cases m <;> simp)) (hcard_pair _ _)
  · exact le_trans (Finset.card_le_card (hsub_pair 0 3 fun m => by fin_cases m <;> simp)) (hcard_pair _ _)
  · exact absurd rfl hij
  · exact le_trans (Finset.card_le_card (hsub_pair 0 1 fun m => by fin_cases m <;> simp)) (hcard_pair _ _)
  · exact le_trans (Finset.card_le_card (hsub_pair 1 2 fun m => by fin_cases m <;> simp)) (hcard_pair _ _)
  · exact le_trans (Finset.card_le_card (hsub_pair 0 2 fun m => by fin_cases m <;> simp)) (hcard_pair _ _)
  · exact le_trans (Finset.card_le_card (hsub_pair 0 1 fun m => by fin_cases m <;> simp)) (hcard_pair _ _)
  · exact absurd rfl hij

private lemma ridge_inter_anti (k : Fin P.q)
    (c₁ : CellIdx P.q P.ν P.L.length) (hc₁ : c₁ ∈ P.neighbors (CellIdx.anti k))
    (c₂ : CellIdx P.q P.ν P.L.length) (hc₂ : c₂ ∈ P.neighbors (CellIdx.anti k)) (hne : c₁ ≠ c₂) :
    (P.verts (CellIdx.anti k) ∩ P.verts c₁ ∩ P.verts c₂).card ≤ 2 := by
  have hcard_pair : ∀ a b : Fin 4 → ℝ, ({a, b} : Finset (Fin 4 → ℝ)).card ≤ 2 := by
    intro a b; have := Finset.card_insert_le a ({b} : Finset _); simp at this; omega
  have hq := P.hq; have hν := P.hν
  -- Analyze intersection of each neighbor of anti k with baseB k and baseB (finAdd1 k)
  have hfp0 : P.L[0]'P.hL_len_pos = P.fp₀ := P.hL_head
  have ha1 : (P.L[0]'P.hL_len_pos).a = 1 := by rw [hfp0]; rfl
  have hb1 : (P.L[0]'P.hL_len_pos).b = 1 := by rw [hfp0]; rfl
  have hbase_disj : ∀ k₁ k₂ : Fin P.q, k₁ ≠ k₂ → Disjoint (P.baseB k₁) (P.baseB k₂) := by
    intro k₁ k₂ hk12
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_image.mp hv1 with ⟨r₁, _, rfl⟩
    rcases Finset.mem_image.mp hv2 with ⟨r₂, _, h2⟩
    exact hk12 (congrArg Prod.fst (gammaPt_injective hq hν h2.symm))
  have hmem_base_k_ne : ∀ (k₁ : Fin P.q) (kk ss : ℤ),
      kk % (P.q : ℤ) ≠ (k₁.val : ℤ) → toPt P.q P.ν kk ss ∉ P.baseB k₁ := by
    intro k₁ kk ss hmod hv
    rcases Finset.mem_image.mp hv with ⟨r, _, heq⟩
    exact toPt_ne_of_k_ne hq (by
      rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast k₁.isLt)]; exact hmod.symm) heq
  -- Helper: k-mod facts for finAdd1, finSub1, +2
  have hmod_add1 : ∀ k₁ : Fin P.q, ((k₁.val : ℤ) + 1) % (P.q : ℤ) = ((finAdd1 P.hqpos k₁).val : ℤ) := by
    intro k₁; dsimp [finAdd1]
  have hmod_add2 : ∀ k₁ : Fin P.q, ((k₁.val : ℤ) + 2) % (P.q : ℤ) = ((finAdd1 P.hqpos (finAdd1 P.hqpos k₁)).val : ℤ) := by
    intro k₁; dsimp [finAdd1]
    have hN : ((k₁.val + 1) % P.q + 1) % P.q = (k₁.val + 2) % P.q := Nat.mod_add_mod _ _ _
    exact_mod_cast hN.symm
  have hadd2_ne_self : ∀ k₁ : Fin P.q, finAdd1 P.hqpos (finAdd1 P.hqpos k₁) ≠ k₁ := by
    intro k₁ h
    have := congrArg (finSub1 P.hqpos) h
    rw [finSub1_finAdd1] at this
    exact finSub1_ne_finAdd1 hq k₁ this.symm
  -- Exact intersections with baseB k and baseB (finAdd1 k) for the 4 neighbor types:
  have hsub_anti_sub : P.verts (CellIdx.anti k) ∩ P.verts (CellIdx.anti (finSub1 P.hqpos k)) ⊆ P.baseB k := by
    intro v hv
    rcases Finset.mem_inter.mp hv with ⟨hv1, hv2⟩
    simp only [verts, Finset.mem_union] at hv1 hv2
    rw [finAdd1_finSub1] at hv2
    rcases hv1 with h | h
    · exact h
    · rcases hv2 with h2 | h2
      · exact absurd h2 (Finset.disjoint_left.mp (hbase_disj _ _ (finSub1_ne_finAdd1 hq k).symm) h)
      · exact h2
  have hsub_anti_add : P.verts (CellIdx.anti k) ∩ P.verts (CellIdx.anti (finAdd1 P.hqpos k)) ⊆
      P.baseB (finAdd1 P.hqpos k) := by
    intro v hv
    rcases Finset.mem_inter.mp hv with ⟨hv1, hv2⟩
    simp only [verts, Finset.mem_union] at hv1 hv2
    rcases hv1 with h | h
    · rcases hv2 with h2 | h2
      · exact h2
      · exact absurd h2 (Finset.disjoint_left.mp (hbase_disj _ _ (hadd2_ne_self k).symm) h)
    · exact h
  have hdown_base0 : ∀ r : Fin P.ν,
      P.baseB k ∩ P.verts (CellIdx.tet ⟨0, P.hL_len_pos⟩ (k, r)) ⊆ {P.tetV ⟨0, P.hL_len_pos⟩ (k, r) 0} := by
    intro r v hv
    rcases Finset.mem_inter.mp hv with ⟨hvb, hvc⟩
    simp only [verts, Finset.mem_insert, Finset.mem_singleton] at hvc
    rcases hvc with rfl | rfl | rfl | rfl
    · simp
    · exfalso; apply hmem_base_k_ne k ((k.val : ℤ) + 1) _ _ (by simpa [tetV, ha1] using hvb)
      rw [hmod_add1]; exact fun h => finAdd1_ne_self hq k (Fin.ext (by exact_mod_cast h))
    · exfalso; apply hmem_base_k_ne k ((k.val : ℤ) + 1) _ _ (by simpa [tetV, hb1] using hvb)
      rw [hmod_add1]; exact fun h => finAdd1_ne_self hq k (Fin.ext (by exact_mod_cast h))
    · exfalso; apply hmem_base_k_ne k ((k.val : ℤ) + 2) _ _ (by simpa [gammaPt, tetV, ha1, hb1, add_assoc] using hvb)
      rw [hmod_add2]; exact fun h => hadd2_ne_self k (Fin.ext (by exact_mod_cast h))
  have hdown_base1 : ∀ r : Fin P.ν,
      P.baseB (finAdd1 P.hqpos k) ∩ P.verts (CellIdx.tet ⟨0, P.hL_len_pos⟩ (k, r)) ⊆
        {P.tetV ⟨0, P.hL_len_pos⟩ (k, r) 1, P.tetV ⟨0, P.hL_len_pos⟩ (k, r) 2} := by
    intro r v hv
    rcases Finset.mem_inter.mp hv with ⟨hvb, hvc⟩
    simp only [verts, Finset.mem_insert, Finset.mem_singleton] at hvc
    rcases hvc with rfl | rfl | rfl | rfl
    · exfalso; apply hmem_base_k_ne (finAdd1 P.hqpos k) (k.val : ℤ) _ _ (by simpa [tetV] using hvb)
      rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast k.isLt)]
      exact fun h => finAdd1_ne_self hq k (Fin.ext (by exact_mod_cast h.symm))
    · simp
    · simp
    · exfalso; apply hmem_base_k_ne (finAdd1 P.hqpos k) ((k.val : ℤ) + 2) _ _
        (by simpa [gammaPt, tetV, ha1, hb1, add_assoc] using hvb)
      rw [hmod_add2]; exact fun h => finAdd1_ne_self hq (finAdd1 P.hqpos k) (Fin.ext (by exact_mod_cast h))
  have hup_base0 : ∀ r : Fin P.ν,
      P.baseB k ∩ P.verts (CellIdx.tet ⟨0, P.hL_len_pos⟩ (finSub1 P.hqpos k, r)) ⊆
        {P.tetV ⟨0, P.hL_len_pos⟩ (finSub1 P.hqpos k, r) 1, P.tetV ⟨0, P.hL_len_pos⟩ (finSub1 P.hqpos k, r) 2} := by
    intro r v hv
    rcases Finset.mem_inter.mp hv with ⟨hvb, hvc⟩
    simp only [verts, Finset.mem_insert, Finset.mem_singleton] at hvc
    rcases hvc with rfl | rfl | rfl | rfl
    · exfalso; apply hmem_base_k_ne k ((finSub1 P.hqpos k).val : ℤ) _ _ (by simpa [tetV] using hvb)
      rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast (finSub1 P.hqpos k).isLt)]
      exact fun h => finSub1_ne_self hq k (Fin.ext (by exact_mod_cast h))
    · simp
    · simp
    · exfalso; apply hmem_base_k_ne k (((finSub1 P.hqpos k).val : ℤ) + 2) _ _
        (by simpa [gammaPt, tetV, ha1, hb1, add_assoc] using hvb)
      rw [hmod_add2, finAdd1_finSub1]
      exact fun h => finAdd1_ne_self hq k (Fin.ext (by exact_mod_cast h))
  have hup_base1 : ∀ r : Fin P.ν,
      P.baseB (finAdd1 P.hqpos k) ∩ P.verts (CellIdx.tet ⟨0, P.hL_len_pos⟩ (finSub1 P.hqpos k, r)) ⊆
        {P.tetV ⟨0, P.hL_len_pos⟩ (finSub1 P.hqpos k, r) 3} := by
    intro r v hv
    rcases Finset.mem_inter.mp hv with ⟨hvb, hvc⟩
    simp only [verts, Finset.mem_insert, Finset.mem_singleton] at hvc
    rcases hvc with rfl | rfl | rfl | rfl
    · exfalso; apply hmem_base_k_ne (finAdd1 P.hqpos k) ((finSub1 P.hqpos k).val : ℤ) _ _
        (by simpa [tetV] using hvb)
      rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast (finSub1 P.hqpos k).isLt)]
      exact fun h => finSub1_ne_finAdd1 hq k (Fin.ext (by exact_mod_cast h))
    · exfalso; apply hmem_base_k_ne (finAdd1 P.hqpos k) (((finSub1 P.hqpos k).val : ℤ) + 1) _ _
        (by simpa [tetV, ha1] using hvb)
      rw [hmod_add1, finAdd1_finSub1]
      exact fun h => finAdd1_ne_self hq k (Fin.ext (by exact_mod_cast h.symm))
    · exfalso; apply hmem_base_k_ne (finAdd1 P.hqpos k) (((finSub1 P.hqpos k).val : ℤ) + 1) _ _
        (by simpa [tetV, hb1] using hvb)
      rw [hmod_add1, finAdd1_finSub1]
      exact fun h => finAdd1_ne_self hq k (Fin.ext (by exact_mod_cast h.symm))
    · simp
  -- Helper: symmetric intersection bound via base split
  have hsymm_card : ∀ a b : CellIdx P.q P.ν P.L.length,
      (P.verts (CellIdx.anti k) ∩ P.verts a ∩ P.verts b).card =
      (P.verts (CellIdx.anti k) ∩ P.verts b ∩ P.verts a).card := by
    intro a b; congr 1; ext v; simp only [Finset.mem_inter]; tauto
  have hsplit_sub : ∀ {a b : CellIdx P.q P.ν P.L.length} {S : Finset (Fin 4 → ℝ)},
      (∀ v, v ∈ P.baseB k → v ∈ P.verts a → v ∈ P.verts b → v ∈ S) →
      (∀ v, v ∈ P.baseB (finAdd1 P.hqpos k) → v ∈ P.verts a → v ∈ P.verts b → v ∈ S) →
      P.verts (CellIdx.anti k) ∩ P.verts a ∩ P.verts b ⊆ S := by
    intro a b S h0 h1 v hv
    rcases Finset.mem_inter.mp hv with ⟨hv1, hvb⟩
    rcases Finset.mem_inter.mp hv1 with ⟨hvk, hva⟩
    rcases Finset.mem_union.mp hvk with hk0 | hk1
    · exact h0 v hk0 hva hvb
    · exact h1 v hk1 hva hvb
  -- Unpack c₁, c₂ ∈ neighbors (anti k)
  simp only [neighbors, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_univ, true_and] at hc₁ hc₂
  have hpair_anti_down : ∀ r : Fin P.ν,
      (P.verts (CellIdx.anti k) ∩ P.verts (CellIdx.anti (finSub1 P.hqpos k)) ∩
        P.verts (CellIdx.tet ⟨0, P.hL_len_pos⟩ (k, r))).card ≤ 2 := fun r => by
    have hsub1 : P.verts (CellIdx.anti k) ∩ P.verts (CellIdx.anti (finSub1 P.hqpos k)) ∩
        P.verts (CellIdx.tet ⟨0, P.hL_len_pos⟩ (k, r)) ⊆ {P.tetV ⟨0, P.hL_len_pos⟩ (k, r) 0} := by
      intro v hv
      rcases Finset.mem_inter.mp hv with ⟨h1, h2⟩
      exact hdown_base0 r (Finset.mem_inter.mpr ⟨hsub_anti_sub h1, h2⟩)
    exact le_trans (Finset.card_le_card hsub1) (by simp)
  have hpair_anti_up : ∀ r : Fin P.ν,
      (P.verts (CellIdx.anti k) ∩ P.verts (CellIdx.anti (finSub1 P.hqpos k)) ∩
        P.verts (CellIdx.tet ⟨0, P.hL_len_pos⟩ (finSub1 P.hqpos k, r))).card ≤ 2 := fun r => by
    have hsub1 : P.verts (CellIdx.anti k) ∩ P.verts (CellIdx.anti (finSub1 P.hqpos k)) ∩
        P.verts (CellIdx.tet ⟨0, P.hL_len_pos⟩ (finSub1 P.hqpos k, r)) ⊆
        {P.tetV ⟨0, P.hL_len_pos⟩ (finSub1 P.hqpos k, r) 1, P.tetV ⟨0, P.hL_len_pos⟩ (finSub1 P.hqpos k, r) 2} := by
      intro v hv
      rcases Finset.mem_inter.mp hv with ⟨h1, h2⟩
      exact hup_base0 r (Finset.mem_inter.mpr ⟨hsub_anti_sub h1, h2⟩)
    exact le_trans (Finset.card_le_card hsub1) (hcard_pair _ _)
  have hpair_anti1_down : ∀ r : Fin P.ν,
      (P.verts (CellIdx.anti k) ∩ P.verts (CellIdx.anti (finAdd1 P.hqpos k)) ∩
        P.verts (CellIdx.tet ⟨0, P.hL_len_pos⟩ (k, r))).card ≤ 2 := fun r => by
    have hsub1 : P.verts (CellIdx.anti k) ∩ P.verts (CellIdx.anti (finAdd1 P.hqpos k)) ∩
        P.verts (CellIdx.tet ⟨0, P.hL_len_pos⟩ (k, r)) ⊆
        {P.tetV ⟨0, P.hL_len_pos⟩ (k, r) 1, P.tetV ⟨0, P.hL_len_pos⟩ (k, r) 2} := by
      intro v hv
      rcases Finset.mem_inter.mp hv with ⟨h1, h2⟩
      exact hdown_base1 r (Finset.mem_inter.mpr ⟨hsub_anti_add h1, h2⟩)
    exact le_trans (Finset.card_le_card hsub1) (hcard_pair _ _)
  have hpair_anti1_up : ∀ r : Fin P.ν,
      (P.verts (CellIdx.anti k) ∩ P.verts (CellIdx.anti (finAdd1 P.hqpos k)) ∩
        P.verts (CellIdx.tet ⟨0, P.hL_len_pos⟩ (finSub1 P.hqpos k, r))).card ≤ 2 := fun r => by
    have hsub1 : P.verts (CellIdx.anti k) ∩ P.verts (CellIdx.anti (finAdd1 P.hqpos k)) ∩
        P.verts (CellIdx.tet ⟨0, P.hL_len_pos⟩ (finSub1 P.hqpos k, r)) ⊆
        {P.tetV ⟨0, P.hL_len_pos⟩ (finSub1 P.hqpos k, r) 3} := by
      intro v hv
      rcases Finset.mem_inter.mp hv with ⟨h1, h2⟩
      exact hup_base1 r (Finset.mem_inter.mpr ⟨hsub_anti_add h1, h2⟩)
    exact le_trans (Finset.card_le_card hsub1) (by simp)
  have hpair_down_up : ∀ r₁ r₂ : Fin P.ν,
      (P.verts (CellIdx.anti k) ∩ P.verts (CellIdx.tet ⟨0, P.hL_len_pos⟩ (k, r₁)) ∩
        P.verts (CellIdx.tet ⟨0, P.hL_len_pos⟩ (finSub1 P.hqpos k, r₂))).card ≤ 2 := fun r₁ r₂ => by
    have hsub1 : P.verts (CellIdx.anti k) ∩ P.verts (CellIdx.tet ⟨0, P.hL_len_pos⟩ (k, r₁)) ∩
        P.verts (CellIdx.tet ⟨0, P.hL_len_pos⟩ (finSub1 P.hqpos k, r₂)) ⊆
        {P.tetV ⟨0, P.hL_len_pos⟩ (k, r₁) 0, P.tetV ⟨0, P.hL_len_pos⟩ (finSub1 P.hqpos k, r₂) 3} := by
      apply hsplit_sub
      · intro v hv0 hva _
        have := Finset.mem_singleton.mp (hdown_base0 r₁ (Finset.mem_inter.mpr ⟨hv0, hva⟩))
        simp [this]
      · intro v hv1 _ hvb
        have := Finset.mem_singleton.mp (hup_base1 r₂ (Finset.mem_inter.mpr ⟨hv1, hvb⟩))
        simp [this]
    exact le_trans (Finset.card_le_card hsub1) (hcard_pair _ _)
  rcases hc₁ with ((rfl | rfl) | ⟨r₁, rfl⟩) | ⟨r₁, rfl⟩ <;>
    rcases hc₂ with ((rfl | rfl) | ⟨r₂, rfl⟩) | ⟨r₂, rfl⟩
  · exact absurd rfl hne
  · have hempty : P.verts (CellIdx.anti k) ∩ P.verts (CellIdx.anti (finSub1 P.hqpos k)) ∩
        P.verts (CellIdx.anti (finAdd1 P.hqpos k)) = ∅ := by
      ext v; simp only [Finset.notMem_empty, iff_false]
      intro hv
      rcases Finset.mem_inter.mp hv with ⟨h1, h2⟩
      have hb0 := hsub_anti_sub h1
      have hb1 := hsub_anti_add (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h1).1, h2⟩)
      exact Finset.disjoint_left.mp (hbase_disj _ _ (finAdd1_ne_self hq k).symm) hb0 hb1
    rw [hempty]; simp
  · exact hpair_anti_down r₂
  · exact hpair_anti_up r₂
  · rw [hsymm_card]
    have hempty : P.verts (CellIdx.anti k) ∩ P.verts (CellIdx.anti (finSub1 P.hqpos k)) ∩
        P.verts (CellIdx.anti (finAdd1 P.hqpos k)) = ∅ := by
      ext v; simp only [Finset.notMem_empty, iff_false]
      intro hv
      rcases Finset.mem_inter.mp hv with ⟨h1, h2⟩
      have hb0 := hsub_anti_sub h1
      have hb1 := hsub_anti_add (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h1).1, h2⟩)
      exact Finset.disjoint_left.mp (hbase_disj _ _ (finAdd1_ne_self hq k).symm) hb0 hb1
    rw [hempty]; simp
  · exact absurd rfl hne
  · exact hpair_anti1_down r₂
  · exact hpair_anti1_up r₂
  · rw [hsymm_card]; exact hpair_anti_down r₁
  · rw [hsymm_card]; exact hpair_anti1_down r₁
  · -- Two distinct downward triangles: r₁ ≠ r₂
    have hr12 : r₁ ≠ r₂ := fun h => hne (by rw [h])
    have hsub1 : P.verts (CellIdx.anti k) ∩ P.verts (CellIdx.tet ⟨0, P.hL_len_pos⟩ (k, r₁)) ∩
        P.verts (CellIdx.tet ⟨0, P.hL_len_pos⟩ (k, r₂)) ⊆
        {P.tetV ⟨0, P.hL_len_pos⟩ (k, r₁) 1, P.tetV ⟨0, P.hL_len_pos⟩ (k, r₁) 2} := by
      apply hsplit_sub
      · intro v hv0 hva hvb
        have h1 := Finset.mem_singleton.mp (hdown_base0 r₁ (Finset.mem_inter.mpr ⟨hv0, hva⟩))
        have h2 := Finset.mem_singleton.mp (hdown_base0 r₂ (Finset.mem_inter.mpr ⟨hv0, hvb⟩))
        have heq : gammaPt P.q P.ν P.p (k, r₁) = gammaPt P.q P.ν P.p (k, r₂) := h1.symm.trans h2
        exact absurd (congrArg Prod.snd (gammaPt_injective hq hν heq)) hr12
      · intro v hv1 hva _
        exact hdown_base1 r₁ (Finset.mem_inter.mpr ⟨hv1, hva⟩)
    exact le_trans (Finset.card_le_card hsub1) (hcard_pair _ _)
  · exact hpair_down_up r₁ r₂
  · rw [hsymm_card]; exact hpair_anti_up r₁
  · rw [hsymm_card]; exact hpair_anti1_up r₁
  · rw [hsymm_card]; exact hpair_down_up r₂ r₁
  · -- Two distinct upward triangles: r₁ ≠ r₂
    have hr12 : r₁ ≠ r₂ := fun h => hne (by rw [h])
    have hsub1 : P.verts (CellIdx.anti k) ∩ P.verts (CellIdx.tet ⟨0, P.hL_len_pos⟩ (finSub1 P.hqpos k, r₁)) ∩
        P.verts (CellIdx.tet ⟨0, P.hL_len_pos⟩ (finSub1 P.hqpos k, r₂)) ⊆
        {P.tetV ⟨0, P.hL_len_pos⟩ (finSub1 P.hqpos k, r₁) 1, P.tetV ⟨0, P.hL_len_pos⟩ (finSub1 P.hqpos k, r₁) 2} := by
      apply hsplit_sub
      · intro v hv0 hva _
        exact hup_base0 r₁ (Finset.mem_inter.mpr ⟨hv0, hva⟩)
      · intro v hv1 hva hvb
        have h1 := Finset.mem_singleton.mp (hup_base1 r₁ (Finset.mem_inter.mpr ⟨hv1, hva⟩))
        have h2 := Finset.mem_singleton.mp (hup_base1 r₂ (Finset.mem_inter.mpr ⟨hv1, hvb⟩))
        have heq : P.tetV ⟨0, P.hL_len_pos⟩ (finSub1 P.hqpos k, r₁) 3 =
            P.tetV ⟨0, P.hL_len_pos⟩ (finSub1 P.hqpos k, r₂) 3 := h1.symm.trans h2
        exfalso
        apply toPt_ne_of_s_ne hq hν (k₁ := ((finSub1 P.hqpos k).val : ℤ) + _ + _)
          (k₂ := ((finSub1 P.hqpos k).val : ℤ) + _ + _) _ _ heq
        · intro hs
          have : (r₁.val : ℤ) * (P.q : ℤ) = (r₂.val : ℤ) * (P.q : ℤ) := by linarith
          have : (r₁.val : ℤ) = (r₂.val : ℤ) := mul_right_cancel₀ (by omega) this
          exact hr12 (Fin.ext (by omega))
        · have hdiff : (((finSub1 P.hqpos k).val : ℤ) * (P.p : ℤ) + (r₁.val : ℤ) * (P.q : ℤ) +
              ((P.L[0]'P.hL_len_pos).a' : ℤ) - ((P.L[0]'P.hL_len_pos).b' : ℤ)) -
            (((finSub1 P.hqpos k).val : ℤ) * (P.p : ℤ) + (r₂.val : ℤ) * (P.q : ℤ) +
              ((P.L[0]'P.hL_len_pos).a' : ℤ) - ((P.L[0]'P.hL_len_pos).b' : ℤ)) =
            ((r₁.val : ℤ) - (r₂.val : ℤ)) * (P.q : ℤ) := by ring
          rw [hdiff, abs_lt]
          have hr1 := r₁.isLt; have hr2 := r₂.isLt
          constructor <;> nlinarith
    exact le_trans (Finset.card_le_card hsub1) (hcard_pair _ _)

private lemma ridge_inter (c : CellIdx P.q P.ν P.L.length)
    (c₁ : CellIdx P.q P.ν P.L.length) (hc₁ : c₁ ∈ P.neighbors c)
    (c₂ : CellIdx P.q P.ν P.L.length) (hc₂ : c₂ ∈ P.neighbors c) (hne : c₁ ≠ c₂) :
    (P.verts c ∩ P.verts c₁ ∩ P.verts c₂).card ≤ 2 := by
  cases c with
  | tet idx x => exact P.ridge_inter_tet idx x c₁ hc₁ c₂ hc₂ hne
  | anti k => exact P.ridge_inter_anti k c₁ hc₁ c₂ hc₂ hne

private lemma base_hits_le_two (ρ : Fin 4 → ℝ) (hρ_rot : ρ 2 ≠ 0 ∨ ρ 3 ≠ 0) (kk : Fin P.q) :
    ((P.Γ.filter (fun v => ρ ⬝ᵥ v = 1)) ∩ P.baseB kk).card ≤ 2 := by
  by_contra hgt
  have h3 : 2 < ((P.Γ.filter (fun v => ρ ⬝ᵥ v = 1)) ∩ P.baseB kk).card := by omega
  obtain ⟨v₁, hv₁, v₂, hv₂, v₃, hv₃, h12, h13, h23⟩ := Finset.two_lt_card.mp h3
  have hget : ∀ v ∈ (P.Γ.filter (fun v => ρ ⬝ᵥ v = 1)) ∩ P.baseB kk,
      ρ ⬝ᵥ v = 1 ∧ ∃ r : Fin P.ν, v = gammaPt P.q P.ν P.p (kk, r) := by
    intro v hv
    rcases Finset.mem_inter.mp hv with ⟨hf, hb⟩
    rcases Finset.mem_image.mp hb with ⟨r, _, rfl⟩
    exact ⟨(Finset.mem_filter.mp hf).2, r, rfl⟩
  obtain ⟨hρ1, r₁, rfl⟩ := hget v₁ hv₁
  obtain ⟨hρ2, r₂, rfl⟩ := hget v₂ hv₂
  obtain ⟨hρ3, r₃, rfl⟩ := hget v₃ hv₃
  -- On baseB kk, coords 0 and 1 are fixed! Let M = 1 - (ρ 0 * c0 + ρ 1 * s0).
  let c0 : ℝ := Real.cos (2 * Real.pi * (kk.val : ℝ) / (P.q : ℝ))
  let s0 : ℝ := Real.sin (2 * Real.pi * (kk.val : ℝ) / (P.q : ℝ))
  let M : ℝ := 1 - (ρ 0 * c0 + ρ 1 * s0)
  let xOf (r : Fin P.ν) : ℝ := Real.cos (2 * Real.pi * ((kk.val : ℤ) * (P.p : ℤ) + (r.val : ℤ) * (P.q : ℤ) : ℝ) / ((P.q : ℝ) * (P.ν : ℝ)))
  let yOf (r : Fin P.ν) : ℝ := Real.sin (2 * Real.pi * ((kk.val : ℤ) * (P.p : ℤ) + (r.val : ℤ) * (P.q : ℤ) : ℝ) / ((P.q : ℝ) * (P.ν : ℝ)))
  have hlin_r : ∀ r : Fin P.ν, ρ ⬝ᵥ gammaPt P.q P.ν P.p (kk, r) = 1 →
      ρ 2 * xOf r + ρ 3 * yOf r = M := by
    intro r hr
    unfold gammaPt toPt at hr; rw [dot_torusPt] at hr
    dsimp [M, c0, s0, xOf, yOf] at hr ⊢
    push_cast at hr ⊢; linarith
  have hcirc_r : ∀ r : Fin P.ν, xOf r ^ 2 + yOf r ^ 2 = 1 := fun r =>
    Real.cos_sq_add_sin_sq _
  have hxy_ne : ∀ r a : Fin P.ν, gammaPt P.q P.ν P.p (kk, r) ≠ gammaPt P.q P.ν P.p (kk, a) →
      xOf r ≠ xOf a ∨ yOf r ≠ yOf a := by
    intro r a hne
    by_contra hboth; push Not at hboth
    apply hne; ext i
    fin_cases i
    · rfl
    · rfl
    · simpa [gammaPt, toPt, torusPt, xOf] using hboth.1
    · simpa [gammaPt, toPt, torusPt, yOf] using hboth.2
  -- Quadratic equation: a * x + b * y = M and x^2 + y^2 = 1 has at most 2 solutions (x, y)
  have hquad : ∀ (a b : ℝ) (hba : a ≠ 0) (x₁ y₁ x₂ y₂ x₃ y₃ : ℝ),
      a * x₁ + b * y₁ = M → x₁ ^ 2 + y₁ ^ 2 = 1 →
      a * x₂ + b * y₂ = M → x₂ ^ 2 + y₂ ^ 2 = 1 →
      a * x₃ + b * y₃ = M → x₃ ^ 2 + y₃ ^ 2 = 1 →
      (x₁ = x₂ ∧ y₁ = y₂) ∨ (x₁ = x₃ ∧ y₁ = y₃) ∨ (x₂ = x₃ ∧ y₂ = y₃) := by
    intro a b ha x₁ y₁ x₂ y₂ x₃ y₃ he1 hc1 he2 hc2 he3 hc3
    have hA_pos : 0 < a ^ 2 + b ^ 2 := by positivity
    have hq_eq : ∀ x y : ℝ, a * x + b * y = M → x ^ 2 + y ^ 2 = 1 →
        (a ^ 2 + b ^ 2) * y ^ 2 - 2 * M * b * y + (M ^ 2 - a ^ 2) = 0 := by
      intro x y he hc
      have h1 : (a * x) ^ 2 = (M - b * y) ^ 2 := by rw [show a * x = M - b * y by linarith]
      nlinarith
    have hq1 := hq_eq x₁ y₁ he1 hc1
    have hq2 := hq_eq x₂ y₂ he2 hc2
    have hq3 := hq_eq x₃ y₃ he3 hc3
    have hx_of_y : ∀ x y x' y' : ℝ, a * x + b * y = M → a * x' + b * y' = M → y = y' → x = x' := by
      intro x y x' y' h1 h2 hy
      have : a * (x - x') = 0 := by rw [hy] at h1; linarith
      have := (mul_eq_zero.mp this).resolve_left ha
      linarith
    by_cases hy12 : y₁ = y₂
    · exact Or.inl ⟨hx_of_y _ _ _ _ he1 he2 hy12, hy12⟩
    · by_cases hy13 : y₁ = y₃
      · exact Or.inr (Or.inl ⟨hx_of_y _ _ _ _ he1 he3 hy13, hy13⟩)
      · have hs12 : (a ^ 2 + b ^ 2) * (y₁ + y₂) - 2 * M * b = 0 := by
          have : (y₁ - y₂) * ((a ^ 2 + b ^ 2) * (y₁ + y₂) - 2 * M * b) = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hy12)
        have hs13 : (a ^ 2 + b ^ 2) * (y₁ + y₃) - 2 * M * b = 0 := by
          have : (y₁ - y₃) * ((a ^ 2 + b ^ 2) * (y₁ + y₃) - 2 * M * b) = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hy13)
        have hy23 : y₂ = y₃ := by
          have : (a ^ 2 + b ^ 2) * (y₂ - y₃) = 0 := by linarith
          have := (mul_eq_zero.mp this).resolve_left (ne_of_gt hA_pos)
          linarith
        exact Or.inr (Or.inr ⟨hx_of_y _ _ _ _ he2 he3 hy23, hy23⟩)
  rcases hρ_rot with hρ2_ne | hρ3_ne
  · rcases hquad (ρ 2) (ρ 3) hρ2_ne (xOf r₁) (yOf r₁) (xOf r₂) (yOf r₂) (xOf r₃) (yOf r₃)
        (hlin_r r₁ hρ1) (hcirc_r r₁) (hlin_r r₂ hρ2) (hcirc_r r₂) (hlin_r r₃ hρ3) (hcirc_r r₃) with
        ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rcases hxy_ne r₁ r₂ h12 with h | h <;> contradiction
    · rcases hxy_ne r₁ r₃ h13 with h | h <;> contradiction
    · rcases hxy_ne r₂ r₃ h23 with h | h <;> contradiction
  · rcases hquad (ρ 3) (ρ 2) hρ3_ne (yOf r₁) (xOf r₁) (yOf r₂) (xOf r₂) (yOf r₃) (xOf r₃)
        (by linarith [hlin_r r₁ hρ1]) (by linarith [hcirc_r r₁])
        (by linarith [hlin_r r₂ hρ2]) (by linarith [hcirc_r r₂])
        (by linarith [hlin_r r₃ hρ3]) (by linarith [hcirc_r r₃]) with
        ⟨hy, hx⟩ | ⟨hy, hx⟩ | ⟨hy, hx⟩
    · rcases hxy_ne r₁ r₂ h12 with h | h <;> contradiction
    · rcases hxy_ne r₁ r₃ h13 with h | h <;> contradiction
    · rcases hxy_ne r₂ r₃ h23 with h | h <;> contradiction

end TorusParams

/-- `torus_max_le_four`: Every exposed face of `conv(Γ)` whose defining functional has
nonzero `(2, 3)` component contains at most `4` vertices of `Γ`. -/
private theorem torus_max_le_four {q ν p : ℕ}
    (hq : 3 ≤ q) (hν : 3 ≤ ν) (hp0 : 0 < p) (hpq : p < q) (hcop : Nat.Coprime p q)
    (ρ : Fin 4 → ℝ) (hρ_rot : ρ 2 ≠ 0 ∨ ρ 3 ≠ 0)
    (hρ_le : ∀ x : Fin q × Fin ν, ρ ⬝ᵥ gammaPt q ν p x ≤ 1) :
    (Finset.univ.filter (fun x : Fin q × Fin ν => ρ ⬝ᵥ gammaPt q ν p x = 1)).card ≤ 4 := by
  classical
  let P : TorusParams := ⟨q, ν, p, hq, hν, hp0, hpq, hcop⟩
  have hcard_eq : (Finset.univ.filter (fun x : Fin q × Fin ν => ρ ⬝ᵥ gammaPt q ν p x = 1)).card =
      (P.Γ.filter (fun v => ρ ⬝ᵥ v = 1)).card := by
    have himg : P.Γ.filter (fun v => ρ ⬝ᵥ v = 1) =
        (Finset.univ.filter (fun x : Fin q × Fin ν => ρ ⬝ᵥ gammaPt q ν p x = 1)).image
          (gammaPt q ν p) := by
      ext v
      simp only [TorusParams.Γ, P, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨x, rfl⟩, hv⟩; exact ⟨x, hv, rfl⟩
      · rintro ⟨x, hv, rfl⟩; exact ⟨⟨x, rfl⟩, hv⟩
    rw [himg, Finset.card_image_of_injective _ (gammaPt_injective hq hν)]
  rw [hcard_eq]
  by_cases hF_empty : (P.Γ.filter (fun v => ρ ⬝ᵥ v = 1)) = ∅
  · rw [hF_empty]; simp
  have hF_ne : (P.Γ.filter (fun v => ρ ⬝ᵥ v = 1)).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr hF_empty
  have hρ_Γ : ∀ v ∈ P.Γ, ρ ⬝ᵥ v ≤ 1 := by
    intro v hv; rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩; exact hρ_le x
  obtain ⟨c, hF_sub⟩ := cone_cover_exposed_face P.Γ P.verts P.func P.neighbors
    P.verts_subset_Γ P.verts_nonempty P.func_eq P.func_lt P.nonempty_interior
    P.neighbors_symm P.hrep P.ridge_inter ρ hρ_Γ hF_ne
  cases c with
  | tet idx x =>
    calc (P.Γ.filter (fun v => ρ ⬝ᵥ v = 1)).card
        ≤ (P.verts (CellIdx.tet idx x)).card := Finset.card_le_card hF_sub
      _ ≤ 4 := by
          dsimp [TorusParams.verts]
          have h1 := Finset.card_insert_le (P.tetV idx x 0) {P.tetV idx x 1, P.tetV idx x 2, P.tetV idx x 3}
          have h2 := Finset.card_insert_le (P.tetV idx x 1) {P.tetV idx x 2, P.tetV idx x 3}
          have h3 := Finset.card_insert_le (P.tetV idx x 2) ({P.tetV idx x 3} : Finset _)
          simp at h3; omega
  | anti k =>
    have hF_split : P.Γ.filter (fun v => ρ ⬝ᵥ v = 1) ⊆
        ((P.Γ.filter (fun v => ρ ⬝ᵥ v = 1)) ∩ P.baseB k) ∪
        ((P.Γ.filter (fun v => ρ ⬝ᵥ v = 1)) ∩ P.baseB (finAdd1 P.hqpos k)) := by
      intro v hv
      rcases Finset.mem_union.mp (hF_sub hv) with h0 | h1
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, h0⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hv, h1⟩)
    calc (P.Γ.filter (fun v => ρ ⬝ᵥ v = 1)).card
        ≤ (((P.Γ.filter (fun v => ρ ⬝ᵥ v = 1)) ∩ P.baseB k) ∪
            ((P.Γ.filter (fun v => ρ ⬝ᵥ v = 1)) ∩ P.baseB (finAdd1 P.hqpos k))).card :=
          Finset.card_le_card hF_split
      _ ≤ ((P.Γ.filter (fun v => ρ ⬝ᵥ v = 1)) ∩ P.baseB k).card +
          ((P.Γ.filter (fun v => ρ ⬝ᵥ v = 1)) ∩ P.baseB (finAdd1 P.hqpos k)).card :=
          Finset.card_union_le _ _
      _ ≤ 2 + 2 := add_le_add (P.base_hits_le_two ρ hρ_rot k) (P.base_hits_le_two ρ hρ_rot (finAdd1 P.hqpos k))
      _ = 4 := by norm_num

end Torus

end Mo447594Proof

theorem OMA.solution : type_of% @OMA.S_mo_447594.main := by
  refine ⟨Mo447594Proof.four_mem_target, ?_⟩
  rintro N ⟨n, m, c₁, c₂, r₁, r₂, θ₁, θ₂, hn, hm, hcop, hr₁, hr₂, hsub, hss, rfl⟩
  obtain ⟨p, hp0, hpn, hcop_pn, ρ, hρ_rot, hρ_le, hle_hits⟩ :=
    Mo447594Proof.contacts_le_torus_hits hn hm hcop hr₁ hr₂ hsub hss
  exact le_trans hle_hits (Mo447594Proof.torus_max_le_four hn hm hp0 hpn hcop_pn ρ hρ_rot hρ_le)
