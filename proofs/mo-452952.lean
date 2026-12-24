import OMAStatements.S_mo_452952

namespace Sol

open OMA.S_mo_452952
open scoped RealInnerProductSpace

/-! # Refutation of `OMA.S_mo_452952.main`

Plan (see `blueprint.md`):
* Geometry: two prisms glued along a face with perpendicular axes are determined by the face
  (`glue_image`), so in a chain `a, b, c` with `a '' prism ≠ c '' prism` the axes of `a` and `c`
  make an angle of 60° or 120° (`KG`).
* Algebra: a closed sequence of unit vectors with consecutive ones orthogonal and
  `⟪v k, v (k+2)⟫ = ±1/2` cannot exist (`no_cycle`), by a 2-adic argument in `ℤ[√3]`.
-/

/-! ## Section 1. Concrete frame data for the three square faces -/

/-- Start corner of the triangle edge under face `i`. -/
noncomputable def pvec : Fin 3 → E3
  | 0 => !₂[0, 0, 0]
  | 1 => !₂[1, 0, 0]
  | 2 => !₂[1/2, √3/2, 0]

/-- Unit direction of the triangle edge under face `i`. -/
noncomputable def dvec : Fin 3 → E3
  | 0 => !₂[1, 0, 0]
  | 1 => !₂[-1/2, √3/2, 0]
  | 2 => !₂[-1/2, -√3/2, 0]

/-- Unit inward normal of face `i` (pointing into the prism). -/
noncomputable def nvec : Fin 3 → E3
  | 0 => !₂[0, 1, 0]
  | 1 => !₂[-√3/2, -1/2, 0]
  | 2 => !₂[√3/2, -1/2, 0]

/-- Coordinate of `x` along the edge of face `i`. -/
noncomputable def ca (i : Fin 3) (x : E3) : ℝ := ⟪x - pvec i, dvec i⟫

/-- Coordinate of `x` along the inward normal of face `i`. -/
noncomputable def cn (i : Fin 3) (x : E3) : ℝ := ⟪x - pvec i, nvec i⟫

/-- The prism glued on the outside of face `m` with axis along `dvec m`. -/
def nbr (m : Fin 3) : Set E3 :=
  {y | 0 ≤ ca m y ∧ ca m y ≤ 1 ∧ 0 ≤ -cn m y ∧ -cn m y ≤ √3 * y 2 ∧
    -cn m y ≤ √3 * (1 - y 2)}

theorem inner_axisDir (x : E3) : ⟪x, axisDir⟫ = x 2 := by
  rw [axisDir, EuclideanSpace.inner_single_right]
  simp

theorem pvec_two (i : Fin 3) : (pvec i) 2 = 0 := by
  fin_cases i <;> simp [pvec]

section
open OMA.S_mo_452952
open scoped RealInnerProductSpace

theorem frame_inner (i : Fin 3) :
    ⟪dvec i, dvec i⟫ = 1 ∧ ⟪nvec i, nvec i⟫ = 1 ∧ ⟪dvec i, nvec i⟫ = 0 ∧
      (dvec i) 2 = 0 ∧ (nvec i) 2 = 0 := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  fin_cases i <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  simp only [dvec, nvec, PiLp.inner_apply, Fin.sum_univ_three, WithLp.ofLp_toLp,
    PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, RCLike.inner_apply, conj_trivial, Fin.zero_eta,
    Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
  linarith [h3]
end

section
open OMA.S_mo_452952
open scoped RealInnerProductSpace

theorem frame_expand (i : Fin 3) (y : E3) :
    y = ⟪y, dvec i⟫ • dvec i + y 2 • axisDir + ⟪y, nvec i⟫ • nvec i := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  ext j
  fin_cases i <;> fin_cases j <;>
  simp only [dvec, nvec, axisDir, PiLp.inner_apply, Fin.sum_univ_three, WithLp.ofLp_toLp,
    PiLp.toLp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, RCLike.inner_apply,
    conj_trivial, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
    ↓reduceIte] <;>
  first
  | ring1
  | linear_combination (-(y 0) / 4) * h3
  | linear_combination (-(y 1) / 4) * h3
end

theorem inner_frame (i : Fin 3) (y z : E3) :
    ⟪y, z⟫ = ⟪y, dvec i⟫ * ⟪z, dvec i⟫ + y 2 * z 2 + ⟪y, nvec i⟫ * ⟪z, nvec i⟫ := by
  obtain ⟨hdd, hnn, hdn, hd2, hn2⟩ := frame_inner i
  have hz := frame_expand i z
  conv_lhs => rw [hz]
  simp only [inner_add_right, real_inner_smul_right, inner_axisDir]
  ring

section
open OMA.S_mo_452952
open scoped RealInnerProductSpace

theorem dvec_inner_ne (i k : Fin 3) (h : i ≠ k) : ⟪dvec i, dvec k⟫ = -1/2 := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  fin_cases i <;> fin_cases k <;>
  first
  | exact absurd rfl h
  | (simp only [dvec, PiLp.inner_apply, Fin.sum_univ_three, WithLp.ofLp_toLp,
      PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, RCLike.inner_apply, conj_trivial, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
     linarith [h3])
end

section
open OMA.S_mo_452952
open scoped RealInnerProductSpace

theorem mem_prism_iff_c0 (x : E3) : ca 0 x = x 0 ∧ cn 0 x = x 1 := by
  simp only [ca, cn, dvec, nvec, pvec, PiLp.inner_apply, Fin.sum_univ_three, WithLp.ofLp_toLp,
    PiLp.toLp_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, RCLike.inner_apply, conj_trivial]
  constructor <;> ring

theorem mem_prism_iff_c1 (x : E3) :
    ca 1 x = (1 - x 0) / 2 + √3 / 2 * x 1 ∧ cn 1 x = (√3 * (1 - x 0) - x 1) / 2 := by
  simp only [ca, cn, dvec, nvec, pvec, PiLp.inner_apply, Fin.sum_univ_three, WithLp.ofLp_toLp,
    PiLp.toLp_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, RCLike.inner_apply, conj_trivial]
  constructor <;> ring

theorem mem_prism_iff_c2 (x : E3) :
    ca 2 x = 1 - x 0 / 2 - √3 / 2 * x 1 ∧ cn 2 x = (√3 * x 0 - x 1) / 2 := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  simp only [ca, cn, dvec, nvec, pvec, PiLp.inner_apply, Fin.sum_univ_three, WithLp.ofLp_toLp,
    PiLp.toLp_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, RCLike.inner_apply, conj_trivial]
  constructor
  · linear_combination (1/4 : ℝ) * h3
  · ring

theorem mem_prism_iff (i : Fin 3) (x : E3) :
    x ∈ prism ↔ (0 ≤ x 2 ∧ x 2 ≤ 1 ∧ 0 ≤ cn i x ∧ cn i x ≤ √3 * ca i x ∧
      cn i x ≤ √3 * (1 - ca i x)) := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  show (0 ≤ x 1 ∧ x 1 ≤ √3 * x 0 ∧ x 1 ≤ √3 * (1 - x 0) ∧ 0 ≤ x 2 ∧ x 2 ≤ 1) ↔ _
  match i with
  | 0 =>
    obtain ⟨ha, hc⟩ := mem_prism_iff_c0 x
    rw [ha, hc]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨h4, h5, h1, h2, h3⟩
    · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨h3, h4, h5, h1, h2⟩
  | 1 =>
    obtain ⟨ha, hc⟩ := mem_prism_iff_c1 x
    have e1 : √3 * ca 1 x - cn 1 x = 2 * x 1 := by
      rw [ha, hc]; linear_combination (x 1 / 2) * h3
    have e2 : √3 * (1 - ca 1 x) - cn 1 x = √3 * x 0 - x 1 := by
      rw [ha, hc]; linear_combination (-(x 1) / 2) * h3
    constructor
    · rintro ⟨h1, h2, h4, h5, h6⟩
      refine ⟨h5, h6, ?_, ?_, ?_⟩ <;> nlinarith
    · rintro ⟨h1, h2, h4, h5, h6⟩
      refine ⟨?_, ?_, ?_, h1, h2⟩ <;> nlinarith
  | 2 =>
    obtain ⟨ha, hc⟩ := mem_prism_iff_c2 x
    have e1 : √3 * ca 2 x - cn 2 x = √3 * (1 - x 0) - x 1 := by
      rw [ha, hc]; linear_combination (-(x 1) / 2) * h3
    have e2 : √3 * (1 - ca 2 x) - cn 2 x = 2 * x 1 := by
      rw [ha, hc]; linear_combination (x 1 / 2) * h3
    constructor
    · rintro ⟨h1, h2, h4, h5, h6⟩
      refine ⟨h5, h6, ?_, ?_, ?_⟩ <;> nlinarith
    · rintro ⟨h1, h2, h4, h5, h6⟩
      refine ⟨?_, ?_, ?_, h1, h2⟩ <;> nlinarith
end

section
open OMA.S_mo_452952
open scoped RealInnerProductSpace

theorem mem_squareFace_iff_cn_c0 (x : E3) : cn 0 x = x 1 := by
  simp only [cn, nvec, pvec, PiLp.inner_apply, Fin.sum_univ_three, WithLp.ofLp_toLp,
    PiLp.toLp_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, RCLike.inner_apply, conj_trivial]
  ring

theorem mem_squareFace_iff_cn_c1 (x : E3) : cn 1 x = (√3 * (1 - x 0) - x 1) / 2 := by
  simp only [cn, nvec, pvec, PiLp.inner_apply, Fin.sum_univ_three, WithLp.ofLp_toLp,
    PiLp.toLp_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, RCLike.inner_apply, conj_trivial]
  ring

theorem mem_squareFace_iff_cn_c2 (x : E3) : cn 2 x = (√3 * x 0 - x 1) / 2 := by
  simp only [cn, nvec, pvec, PiLp.inner_apply, Fin.sum_univ_three, WithLp.ofLp_toLp,
    PiLp.toLp_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, RCLike.inner_apply, conj_trivial]
  ring

theorem mem_squareFace_iff_cn (i : Fin 3) (x : E3) :
    x ∈ squareFace i ↔ (x ∈ prism ∧ cn i x = 0) := by
  match i with
  | 0 =>
    simp only [squareFace, Set.mem_setOf_eq]
    rw [mem_squareFace_iff_cn_c0]
  | 1 =>
    simp only [squareFace, Set.mem_setOf_eq]
    rw [mem_squareFace_iff_cn_c1]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨h, by rw [h']; ring⟩
    · rintro ⟨h, h'⟩
      exact ⟨h, by linarith⟩
  | 2 =>
    simp only [squareFace, Set.mem_setOf_eq]
    rw [mem_squareFace_iff_cn_c2]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨h, by rw [h']; ring⟩
    · rintro ⟨h, h'⟩
      exact ⟨h, by linarith⟩
end

theorem mem_squareFace_iff (i : Fin 3) (x : E3) :
    x ∈ squareFace i ↔ (0 ≤ x 2 ∧ x 2 ≤ 1 ∧ 0 ≤ ca i x ∧ ca i x ≤ 1 ∧ cn i x = 0) := by
  have h3 : (0 : ℝ) < √3 := by positivity
  rw [mem_squareFace_iff_cn, mem_prism_iff i x]
  constructor
  · rintro ⟨⟨h1, h2, -, h4, h5⟩, h6⟩
    rw [h6] at h4 h5
    exact ⟨h1, h2, nonneg_of_mul_nonneg_right (by linarith) h3,
      by nlinarith [mul_nonneg h3.le (sub_nonneg.2 (le_refl (1:ℝ)))], h6⟩
  · rintro ⟨h1, h2, h4, h5, h6⟩
    rw [h6]
    exact ⟨⟨h1, h2, le_refl 0, mul_nonneg h3.le h4, mul_nonneg h3.le (by linarith)⟩, rfl⟩

/-! ## Section 2. Affine isometries -/

theorem norm_axis (g : E3 ≃ᵃⁱ[ℝ] E3) : ‖g.linear axisDir‖ = 1 := by
  simp [axisDir]

theorem map_add_linear (κ : E3 ≃ᵃⁱ[ℝ] E3) (p v : E3) : κ (p + v) = κ p + κ.linear v := by
  have h := κ.map_vadd p v
  rw [vadd_eq_add, vadd_eq_add] at h
  rw [add_comm p v, h, add_comm]
  simp

theorem inner_linear (κ : E3 ≃ᵃⁱ[ℝ] E3) (x y : E3) : ⟪κ.linear x, κ.linear y⟫ = ⟪x, y⟫ := by
  simp

section
open OMA.S_mo_452952
open scoped RealInnerProductSpace

theorem affine_expand (κ : E3 ≃ᵃⁱ[ℝ] E3) (i : Fin 3) (x : E3) :
    κ x = κ (pvec i) + (ca i x • κ.linear (dvec i) + x 2 • κ.linear axisDir +
      cn i x • κ.linear (nvec i)) := by
  have h1 : x = pvec i + (x - pvec i) := by abel
  have h2 := frame_expand i (x - pvec i)
  have h3 : (x - pvec i) 2 = x 2 := by
    rw [PiLp.sub_apply, pvec_two, sub_zero]
  have h4 : κ x = κ (pvec i) + κ.linear (x - pvec i) := by
    conv_lhs => rw [h1]
    exact map_add_linear κ (pvec i) (x - pvec i)
  rw [h4]
  conv_lhs => rw [h2]
  rw [map_add, map_add, map_smul, map_smul, map_smul, h3]
  try rfl
end

section
open OMA.S_mo_452952
open scoped RealInnerProductSpace

theorem image_coords_ca (m : Fin 3) (y v : E3) : ca m (y + v) = ca m y + ⟪v, dvec m⟫ := by
  show ⟪y + v - pvec m, dvec m⟫ = ⟪y - pvec m, dvec m⟫ + ⟪v, dvec m⟫
  rw [add_sub_right_comm, inner_add_left]

theorem image_coords_cn (m : Fin 3) (y v : E3) : cn m (y + v) = cn m y + ⟪v, nvec m⟫ := by
  show ⟪y + v - pvec m, nvec m⟫ = ⟪y - pvec m, nvec m⟫ + ⟪v, nvec m⟫
  rw [add_sub_right_comm, inner_add_left]

theorem image_coords (κ : E3 ≃ᵃⁱ[ℝ] E3) (i m : Fin 3) (x : E3) :
    ca m (κ x) = ca m (κ (pvec i)) + ca i x * ⟪κ.linear (dvec i), dvec m⟫ +
        x 2 * ⟪κ.linear axisDir, dvec m⟫ + cn i x * ⟪κ.linear (nvec i), dvec m⟫ ∧
      (κ x) 2 = (κ (pvec i)) 2 + ca i x * (κ.linear (dvec i)) 2 +
        x 2 * (κ.linear axisDir) 2 + cn i x * (κ.linear (nvec i)) 2 ∧
      cn m (κ x) = cn m (κ (pvec i)) + ca i x * ⟪κ.linear (dvec i), nvec m⟫ +
        x 2 * ⟪κ.linear axisDir, nvec m⟫ + cn i x * ⟪κ.linear (nvec i), nvec m⟫ := by
  rw [affine_expand κ i x]
  refine ⟨?_, ?_, ?_⟩
  · rw [image_coords_ca]
    simp only [inner_add_left, real_inner_smul_left]
    ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · rw [image_coords_cn]
    simp only [inner_add_left, real_inner_smul_left]
    ring
end

theorem image_trans_symm (a b : E3 ≃ᵃⁱ[ℝ] E3) (S : Set E3) :
    b '' ((a.trans b.symm) '' S) = a '' S := by
  rw [Set.image_image]
  congr 1
  funext x
  simp [AffineIsometryEquiv.coe_trans]

theorem trans_symm_linear (a b : E3 ≃ᵃⁱ[ℝ] E3) (v : E3) :
    b.linear ((a.trans b.symm).linear v) = a.linear v := by
  show b.linear (b.linear.symm (a.linear v)) = a.linear v
  exact b.linear.apply_symm_apply _

/-! ## Section 3. Gluing two prisms along a face -/

section
open OMA.S_mo_452952
open scoped RealInnerProductSpace

theorem glue_real (s t r a₁ a₂ a₃ b₁ b₂ b₃ : ℝ)
    (h0 : 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧ r = 0)
    (hA : 0 ≤ s + a₁ ∧ s + a₁ ≤ 1 ∧ 0 ≤ t + a₂ ∧ t + a₂ ≤ 1 ∧ r + a₃ = 0)
    (hB : 0 ≤ s + b₁ ∧ s + b₁ ≤ 1 ∧ 0 ≤ t + b₂ ∧ t + b₂ ≤ 1 ∧ r + b₃ = 0)
    (hAn : a₁ * a₁ + a₂ * a₂ + a₃ * a₃ = 1) (hBn : b₁ * b₁ + b₂ * b₂ + b₃ * b₃ = 1)
    (hAB : a₁ * b₁ + a₂ * b₂ + a₃ * b₃ = 0) (hb₂ : b₂ = 0) :
    a₁ = 0 ∧ a₃ = 0 ∧ b₃ = 0 ∧ ((b₁ = 1 ∧ s = 0) ∨ (b₁ = -1 ∧ s = 1)) ∧
      ((a₂ = 1 ∧ t = 0) ∨ (a₂ = -1 ∧ t = 1)) := by
  obtain ⟨hs0, hs1, ht0, ht1, hr⟩ := h0
  obtain ⟨-, -, hA3, hA4, hA5⟩ := hA
  obtain ⟨hB1, hB2, -, -, hB5⟩ := hB
  subst hr
  have ha3 : a₃ = 0 := by linarith
  have hb3 : b₃ = 0 := by linarith
  subst ha3 hb3 hb₂
  have ha1 : a₁ = 0 := by linear_combination b₁ * hAB - a₁ * hBn
  subst ha1
  have hb : (b₁ - 1) * (b₁ + 1) = 0 := by linear_combination hBn
  have ha : (a₂ - 1) * (a₂ + 1) = 0 := by linear_combination hAn
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · rcases mul_eq_zero.1 hb with h | h
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  · rcases mul_eq_zero.1 ha with h | h
    · left; constructor <;> linarith
    · right; constructor <;> linarith
end

section
open OMA.S_mo_452952
open scoped RealInnerProductSpace

theorem glue_real_c (a₂ b₁ c₁ c₂ c₃ : ℝ) (ha : a₂ = 1 ∨ a₂ = -1) (hb : b₁ = 1 ∨ b₁ = -1)
    (hcA : c₂ * a₂ = 0) (hcB : c₁ * b₁ = 0) (hcn : c₁ * c₁ + c₂ * c₂ + c₃ * c₃ = 1) :
    c₁ = 0 ∧ c₂ = 0 ∧ (c₃ = 1 ∨ c₃ = -1) := by
  have h1 : c₁ = 0 := by
    rcases hb with h | h <;> subst h <;> linarith
  have h2 : c₂ = 0 := by
    rcases ha with h | h <;> subst h <;> linarith
  subst h1 h2
  refine ⟨rfl, rfl, ?_⟩
  have h : (c₃ - 1) * (c₃ + 1) = 0 := by linear_combination hcn
  rcases mul_eq_zero.1 h with h | h
  · left; linarith
  · right; linarith
end

section
open OMA.S_mo_452952
open scoped RealInnerProductSpace

theorem glue_pts_ca (m : Fin 3) (X A : E3) : ca m (X + A) = ca m X + ⟪A, dvec m⟫ := by
  unfold ca
  rw [add_sub_right_comm, inner_add_left]

theorem glue_pts_cn (m : Fin 3) (X A : E3) : cn m (X + A) = cn m X + ⟪A, nvec m⟫ := by
  unfold cn
  rw [add_sub_right_comm, inner_add_left]

theorem glue_pts_mem (κ : E3 ≃ᵃⁱ[ℝ] E3) (i m : Fin 3) (hF : κ '' squareFace i ⊆ squareFace m)
    (x : E3) (hx : x ∈ squareFace i) :
    0 ≤ ca m (κ x) ∧ ca m (κ x) ≤ 1 ∧ 0 ≤ (κ x) 2 ∧ (κ x) 2 ≤ 1 ∧ cn m (κ x) = 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := (mem_squareFace_iff m (κ x)).1 (hF ⟨x, hx, rfl⟩)
  exact ⟨h3, h4, h1, h2, h5⟩

theorem glue_pts (κ : E3 ≃ᵃⁱ[ℝ] E3) (i m : Fin 3) (hF : κ '' squareFace i ⊆ squareFace m) :
    (0 ≤ ca m (κ (pvec i)) ∧ ca m (κ (pvec i)) ≤ 1 ∧ 0 ≤ (κ (pvec i)) 2 ∧
        (κ (pvec i)) 2 ≤ 1 ∧ cn m (κ (pvec i)) = 0) ∧
      (0 ≤ ca m (κ (pvec i)) + ⟪κ.linear (dvec i), dvec m⟫ ∧
        ca m (κ (pvec i)) + ⟪κ.linear (dvec i), dvec m⟫ ≤ 1 ∧
        0 ≤ (κ (pvec i)) 2 + (κ.linear (dvec i)) 2 ∧
        (κ (pvec i)) 2 + (κ.linear (dvec i)) 2 ≤ 1 ∧
        cn m (κ (pvec i)) + ⟪κ.linear (dvec i), nvec m⟫ = 0) ∧
      (0 ≤ ca m (κ (pvec i)) + ⟪κ.linear axisDir, dvec m⟫ ∧
        ca m (κ (pvec i)) + ⟪κ.linear axisDir, dvec m⟫ ≤ 1 ∧
        0 ≤ (κ (pvec i)) 2 + (κ.linear axisDir) 2 ∧
        (κ (pvec i)) 2 + (κ.linear axisDir) 2 ≤ 1 ∧
        cn m (κ (pvec i)) + ⟪κ.linear axisDir, nvec m⟫ = 0) := by
  obtain ⟨hdd, hnn, hdn, hd2, hn2⟩ := frame_inner i
  have hez2 : axisDir 2 = 1 := by simp [axisDir]
  have hp0 : pvec i ∈ squareFace i := by
    have e1 : ca i (pvec i) = 0 := by unfold ca; rw [sub_self, inner_zero_left]
    have e2 : cn i (pvec i) = 0 := by unfold cn; rw [sub_self, inner_zero_left]
    rw [mem_squareFace_iff, pvec_two, e1, e2]
    norm_num
  have hp1 : pvec i + dvec i ∈ squareFace i := by
    have e0 : (pvec i + dvec i) 2 = 0 := by rw [PiLp.add_apply, pvec_two, hd2, add_zero]
    have e1 : ca i (pvec i + dvec i) = 1 := by unfold ca; rw [add_sub_cancel_left, hdd]
    have e2 : cn i (pvec i + dvec i) = 0 := by unfold cn; rw [add_sub_cancel_left, hdn]
    rw [mem_squareFace_iff, e0, e1, e2]
    norm_num
  have hp2 : pvec i + axisDir ∈ squareFace i := by
    have e0 : (pvec i + axisDir) 2 = 1 := by rw [PiLp.add_apply, pvec_two, hez2, zero_add]
    have e1 : ca i (pvec i + axisDir) = 0 := by
      unfold ca; rw [add_sub_cancel_left, real_inner_comm, inner_axisDir, hd2]
    have e2 : cn i (pvec i + axisDir) = 0 := by
      unfold cn; rw [add_sub_cancel_left, real_inner_comm, inner_axisDir, hn2]
    rw [mem_squareFace_iff, e0, e1, e2]
    norm_num
  have g0 := glue_pts_mem κ i m hF _ hp0
  have g1 := glue_pts_mem κ i m hF _ hp1
  have g2 := glue_pts_mem κ i m hF _ hp2
  rw [map_add_linear, glue_pts_ca, glue_pts_cn, PiLp.add_apply] at g1 g2
  exact ⟨g0, g1, g2⟩
end

section
open OMA.S_mo_452952
open scoped RealInnerProductSpace

theorem glue_frame (κ : E3 ≃ᵃⁱ[ℝ] E3) (i m : Fin 3) (hF : κ '' squareFace i ⊆ squareFace m)
    (hperp : ⟪κ.linear axisDir, axisDir⟫ = 0) :
    cn m (κ (pvec i)) = 0 ∧
      ((κ.linear axisDir = dvec m ∧ ca m (κ (pvec i)) = 0) ∨
        (κ.linear axisDir = -dvec m ∧ ca m (κ (pvec i)) = 1)) ∧
      ((κ.linear (dvec i) = axisDir ∧ (κ (pvec i)) 2 = 0) ∨
        (κ.linear (dvec i) = -axisDir ∧ (κ (pvec i)) 2 = 1)) := by
  obtain ⟨h0, hA, hB⟩ := glue_pts κ i m hF
  obtain ⟨hddi, -, -, hd2i, -⟩ := frame_inner i
  have hez2 : axisDir 2 = 1 := by simp [axisDir]
  have eAA := inner_frame m (κ.linear (dvec i)) (κ.linear (dvec i))
  have eBB := inner_frame m (κ.linear axisDir) (κ.linear axisDir)
  have eAB := inner_frame m (κ.linear (dvec i)) (κ.linear axisDir)
  have lAA := inner_linear κ (dvec i) (dvec i)
  have lBB := inner_linear κ axisDir axisDir
  have lAB := inner_linear κ (dvec i) axisDir
  have zBB := inner_axisDir axisDir
  have zAB := inner_axisDir (dvec i)
  have hAn : ⟪κ.linear (dvec i), dvec m⟫ * ⟪κ.linear (dvec i), dvec m⟫ +
      (κ.linear (dvec i)) 2 * (κ.linear (dvec i)) 2 +
      ⟪κ.linear (dvec i), nvec m⟫ * ⟪κ.linear (dvec i), nvec m⟫ = 1 := by
    rw [← eAA, lAA, hddi]
  have hBn : ⟪κ.linear axisDir, dvec m⟫ * ⟪κ.linear axisDir, dvec m⟫ +
      (κ.linear axisDir) 2 * (κ.linear axisDir) 2 +
      ⟪κ.linear axisDir, nvec m⟫ * ⟪κ.linear axisDir, nvec m⟫ = 1 := by
    rw [← eBB, lBB, zBB, hez2]
  have hAB : ⟪κ.linear (dvec i), dvec m⟫ * ⟪κ.linear axisDir, dvec m⟫ +
      (κ.linear (dvec i)) 2 * (κ.linear axisDir) 2 +
      ⟪κ.linear (dvec i), nvec m⟫ * ⟪κ.linear axisDir, nvec m⟫ = 0 := by
    rw [← eAB, lAB, zAB, hd2i]
  have hb₂ : (κ.linear axisDir) 2 = 0 := (inner_axisDir _).symm.trans hperp
  obtain ⟨ha1, ha3, hb3, hs, ht⟩ := glue_real _ _ _ _ _ _ _ _ _ h0 hA hB hAn hBn hAB hb₂
  have hBe := frame_expand m (κ.linear axisDir)
  have hAe := frame_expand m (κ.linear (dvec i))
  refine ⟨h0.2.2.2.2, ?_, ?_⟩
  · rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      refine ⟨?_, h2⟩
      rw [h1, hb₂, hb3] at hBe
      simp only [one_smul, zero_smul, add_zero] at hBe
      exact hBe
    · right
      refine ⟨?_, h2⟩
      rw [h1, hb₂, hb3] at hBe
      simp only [neg_smul, one_smul, zero_smul, add_zero] at hBe
      exact hBe
  · rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      refine ⟨?_, h2⟩
      rw [ha1, h1, ha3] at hAe
      simp only [one_smul, zero_smul, add_zero, zero_add] at hAe
      exact hAe
    · right
      refine ⟨?_, h2⟩
      rw [ha1, h1, ha3] at hAe
      simp only [neg_smul, one_smul, zero_smul, add_zero, zero_add] at hAe
      exact hAe
end

theorem glue_axis (κ : E3 ≃ᵃⁱ[ℝ] E3) (i m : Fin 3) (hF : κ '' squareFace i ⊆ squareFace m)
    (hperp : ⟪κ.linear axisDir, axisDir⟫ = 0) :
    κ.linear axisDir = dvec m ∨ κ.linear axisDir = -dvec m := by
  rcases (glue_frame κ i m hF hperp).2.1 with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

section
open OMA.S_mo_452952
open scoped RealInnerProductSpace

theorem glue_normal (κ : E3 ≃ᵃⁱ[ℝ] E3) (i m : Fin 3) (hF : κ '' squareFace i ⊆ squareFace m)
    (hperp : ⟪κ.linear axisDir, axisDir⟫ = 0) :
    κ.linear (nvec i) = nvec m ∨ κ.linear (nvec i) = -nvec m := by
  obtain ⟨-, hB, hA⟩ := glue_frame κ i m hF hperp
  obtain ⟨-, hnn, hdn, -, hn2⟩ := frame_inner i
  have hCB : ⟪κ.linear (nvec i), κ.linear axisDir⟫ = 0 := by
    rw [inner_linear, inner_axisDir, hn2]
  have hCA : ⟪κ.linear (nvec i), κ.linear (dvec i)⟫ = 0 := by
    rw [inner_linear, real_inner_comm, hdn]
  have hCC : ⟪κ.linear (nvec i), κ.linear (nvec i)⟫ = 1 := by
    rw [inner_linear, hnn]
  have hc1 : ⟪κ.linear (nvec i), dvec m⟫ = 0 := by
    rcases hB with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h] at hCB; exact hCB
    · rw [h, inner_neg_right, neg_eq_zero] at hCB; exact hCB
  have hc2 : (κ.linear (nvec i)) 2 = 0 := by
    rcases hA with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h, inner_axisDir] at hCA; exact hCA
    · rw [h, inner_neg_right, inner_axisDir, neg_eq_zero] at hCA; exact hCA
  have hfr := inner_frame m (κ.linear (nvec i)) (κ.linear (nvec i))
  rw [hCC, hc1, hc2] at hfr
  have hc3 : ⟪κ.linear (nvec i), nvec m⟫ * ⟪κ.linear (nvec i), nvec m⟫ = 1 := by linarith
  have hexp := frame_expand m (κ.linear (nvec i))
  rw [hc1, hc2] at hexp
  simp only [zero_smul, zero_add] at hexp
  rcases mul_self_eq_one_iff.1 hc3 with h | h
  · left; rw [hexp, h, one_smul]
  · right; rw [hexp, h, neg_one_smul]
end

section
open OMA.S_mo_452952
open scoped RealInnerProductSpace

theorem glue_inward (κ : E3 ≃ᵃⁱ[ℝ] E3) (i m : Fin 3) (hF : κ '' squareFace i ⊆ squareFace m)
    (hP : κ '' prism ∩ prism ⊆ squareFace m) (hperp : ⟪κ.linear axisDir, axisDir⟫ = 0) :
    κ.linear (nvec i) = -nvec m := by
  rcases glue_normal κ i m hF hperp with hC | hC
  · exfalso
    obtain ⟨hr, hB, hA⟩ := glue_frame κ i m hF hperp
    obtain ⟨hdd, hnn, hdn, hd2, hn2⟩ := frame_inner m
    obtain ⟨hdd', hnn', hdn', hd2', hn2'⟩ := frame_inner i
    have hez_d : ⟪axisDir, dvec m⟫ = 0 := by rw [real_inner_comm, inner_axisDir, hd2]
    have hez_n : ⟪axisDir, nvec m⟫ = 0 := by rw [real_inner_comm, inner_axisDir, hn2]
    have hnd : ⟪nvec m, dvec m⟫ = 0 := by rw [real_inner_comm, hdn]
    have hez_d' : ⟪axisDir, dvec i⟫ = 0 := by rw [real_inner_comm, inner_axisDir, hd2']
    have hez_n' : ⟪axisDir, nvec i⟫ = 0 := by rw [real_inner_comm, inner_axisDir, hn2']
    have hnd' : ⟪nvec i, dvec i⟫ = 0 := by rw [real_inner_comm, hdn']
    have hez2 : axisDir 2 = 1 := by simp [axisDir]
    obtain ⟨x, hx⟩ : ∃ x : E3, x = pvec i + ((1/2 : ℝ) • dvec i + (1/2 : ℝ) • axisDir +
        (1/10 : ℝ) • nvec i) := ⟨_, rfl⟩
    have hsub : x - pvec i = (1/2 : ℝ) • dvec i + (1/2 : ℝ) • axisDir + (1/10 : ℝ) • nvec i := by
      rw [hx, add_sub_cancel_left]
    have hca : ca i x = 1/2 := by
      rw [ca, hsub]
      simp only [inner_add_left, real_inner_smul_left, hdd', hez_d', hnd']
      norm_num
    have hx2 : x 2 = 1/2 := by
      rw [hx]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pvec_two, hd2', hez2, hn2']
      norm_num
    have hcn : cn i x = 1/10 := by
      rw [cn, hsub]
      simp only [inner_add_left, real_inner_smul_left, hdn', hez_n', hnn']
      norm_num
    have h3 : (1 : ℝ) ≤ √3 := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
    have hxP : x ∈ prism := by
      rw [mem_prism_iff i x, hca, hx2, hcn]
      refine ⟨by norm_num, by norm_num, by norm_num, by linarith, by linarith⟩
    obtain ⟨e1, e2, e3⟩ := image_coords κ i m x
    rw [hca, hx2, hcn, hC] at e1 e2 e3
    have key : ca m (κ x) = 1/2 ∧ (κ x) 2 = 1/2 ∧ cn m (κ x) = 1/10 := by
      rcases hA with ⟨hA1, hA2⟩ | ⟨hA1, hA2⟩ <;> rcases hB with ⟨hB1, hB2⟩ | ⟨hB1, hB2⟩ <;>
        rw [hA1, hB1] at e1 e2 e3 <;> rw [hA2] at e2 <;> rw [hB2] at e1 <;> rw [hr] at e3 <;>
        simp only [inner_neg_left, PiLp.neg_apply, hez_d, hdd, hnd, hez2, hd2, hn2, hez_n, hdn,
          hnn] at e1 e2 e3 <;>
        exact ⟨by linarith, by linarith, by linarith⟩
    have hkP : κ x ∈ prism := by
      rw [mem_prism_iff m (κ x), key.1, key.2.1, key.2.2]
      refine ⟨by norm_num, by norm_num, by norm_num, by linarith, by linarith⟩
    have hF' : κ x ∈ squareFace m := hP (Set.mem_inter (Set.mem_image_of_mem κ hxP) hkP)
    have h0 := ((mem_squareFace_iff_cn m (κ x)).1 hF').2
    rw [key.2.2] at h0
    norm_num at h0
  · exact hC
end

section
open OMA.S_mo_452952
open scoped RealInnerProductSpace

theorem nbr_real (s t a b g ε₁ ε₂ : ℝ) (hs : (ε₁ = 1 ∧ s = 0) ∨ (ε₁ = -1 ∧ s = 1))
    (ht : (ε₂ = 1 ∧ t = 0) ∨ (ε₂ = -1 ∧ t = 1)) :
    (0 ≤ s + b * ε₁ ∧ s + b * ε₁ ≤ 1 ∧ 0 ≤ g ∧ g ≤ √3 * (t + a * ε₂) ∧
        g ≤ √3 * (1 - (t + a * ε₂))) ↔
      (0 ≤ b ∧ b ≤ 1 ∧ 0 ≤ g ∧ g ≤ √3 * a ∧ g ≤ √3 * (1 - a)) := by
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    constructor <;> rintro ⟨h1, h2, h3, h4, h5⟩ <;>
    exact ⟨by linarith, by linarith, h3, by linarith, by linarith⟩
end

theorem glue_image_coords (κ : E3 ≃ᵃⁱ[ℝ] E3) (i m : Fin 3)
    (hF : κ '' squareFace i ⊆ squareFace m) (hP : κ '' prism ∩ prism ⊆ squareFace m)
    (hperp : ⟪κ.linear axisDir, axisDir⟫ = 0) :
    ∃ s t ε₁ ε₂ : ℝ, ((ε₁ = 1 ∧ s = 0) ∨ (ε₁ = -1 ∧ s = 1)) ∧
      ((ε₂ = 1 ∧ t = 0) ∨ (ε₂ = -1 ∧ t = 1)) ∧
      ∀ x : E3, ca m (κ x) = s + x 2 * ε₁ ∧ (κ x) 2 = t + ca i x * ε₂ ∧
        -cn m (κ x) = cn i x := by
  obtain ⟨hr, hB, hA⟩ := glue_frame κ i m hF hperp
  have hC := glue_inward κ i m hF hP hperp
  obtain ⟨hdd, hnn, hdn, hd2, hn2⟩ := frame_inner m
  have hez_d : ⟪axisDir, dvec m⟫ = 0 := by rw [real_inner_comm, inner_axisDir, hd2]
  have hez_n : ⟪axisDir, nvec m⟫ = 0 := by rw [real_inner_comm, inner_axisDir, hn2]
  have hnd : ⟪nvec m, dvec m⟫ = 0 := by rw [real_inner_comm, hdn]
  have hez2 : axisDir 2 = 1 := by simp [axisDir]
  refine ⟨ca m (κ (pvec i)), (κ (pvec i)) 2, ⟪κ.linear axisDir, dvec m⟫,
    (κ.linear (dvec i)) 2, ?_, ?_, ?_⟩
  · rcases hB with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; rw [h1, hdd, h2]; exact ⟨rfl, rfl⟩
    · right; rw [h1, inner_neg_left, hdd, h2]; exact ⟨rfl, rfl⟩
  · rcases hA with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; rw [h1, hez2, h2]; exact ⟨rfl, rfl⟩
    · right; rw [h1, PiLp.neg_apply, hez2, h2]; exact ⟨rfl, rfl⟩
  · intro x
    obtain ⟨e1, e2, e3⟩ := image_coords κ i m x
    have hA' : ⟪κ.linear (dvec i), dvec m⟫ = 0 ∧ ⟪κ.linear (dvec i), nvec m⟫ = 0 := by
      rcases hA with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> simp [inner_neg_left, hez_d, hez_n]
    have hB' : (κ.linear axisDir) 2 = 0 ∧ ⟪κ.linear axisDir, nvec m⟫ = 0 := by
      rcases hB with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> simp [hd2, hdn]
    have hC' : ⟪κ.linear (nvec i), dvec m⟫ = 0 ∧ (κ.linear (nvec i)) 2 = 0 ∧
        ⟪κ.linear (nvec i), nvec m⟫ = -1 := by
      rw [hC]
      exact ⟨by rw [inner_neg_left, hnd, neg_zero], by rw [PiLp.neg_apply, hn2, neg_zero],
        by rw [inner_neg_left, hnn]⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [e1, hA'.1, hC'.1]; ring
    · rw [e2, hB'.1, hC'.2.1]; ring
    · rw [e3, hr, hA'.2, hB'.2, hC'.2.2]; ring

theorem glue_image (κ : E3 ≃ᵃⁱ[ℝ] E3) (i m : Fin 3) (hF : κ '' squareFace i ⊆ squareFace m)
    (hP : κ '' prism ∩ prism ⊆ squareFace m) (hperp : ⟪κ.linear axisDir, axisDir⟫ = 0) :
    κ '' prism = nbr m := by
  obtain ⟨s, t, ε₁, ε₂, hs, ht, hx⟩ := glue_image_coords κ i m hF hP hperp
  have key : ∀ x, κ x ∈ nbr m ↔ x ∈ prism := by
    intro x
    obtain ⟨h1, h2, h3⟩ := hx x
    rw [mem_prism_iff i x, ← nbr_real s t (ca i x) (x 2) (cn i x) ε₁ ε₂ hs ht]
    show (0 ≤ ca m (κ x) ∧ ca m (κ x) ≤ 1 ∧ 0 ≤ -cn m (κ x) ∧ -cn m (κ x) ≤ √3 * (κ x) 2 ∧
      -cn m (κ x) ≤ √3 * (1 - (κ x) 2)) ↔ _
    rw [h1, h2, h3]
  ext y
  constructor
  · rintro ⟨x, hx', rfl⟩
    exact (key x).2 hx'
  · intro hy
    refine ⟨κ.symm y, (key _).1 ?_, κ.apply_symm_apply y⟩
    rwa [κ.apply_symm_apply]

theorem KG_local (κ μ : E3 ≃ᵃⁱ[ℝ] E3) (i i' k k' : Fin 3)
    (hκP : κ '' prism ∩ prism = κ '' squareFace i) (hκF : κ '' squareFace i = squareFace i')
    (hκ : ⟪κ.linear axisDir, axisDir⟫ = 0)
    (hμP : μ '' prism ∩ prism = squareFace k) (hμF : μ '' squareFace k' = squareFace k)
    (hμ : ⟪μ.linear axisDir, axisDir⟫ = 0) (hne : κ '' prism ≠ μ '' prism) :
    ⟪κ.linear axisDir, μ.linear axisDir⟫ = 1/2 ∨
      ⟪κ.linear axisDir, μ.linear axisDir⟫ = -1/2 := by
  have hκF' : κ '' squareFace i ⊆ squareFace i' := hκF.subset
  have hκP' : κ '' prism ∩ prism ⊆ squareFace i' := (hκP.trans hκF).subset
  have hμF' : μ '' squareFace k' ⊆ squareFace k := hμF.subset
  have hμP' : μ '' prism ∩ prism ⊆ squareFace k := hμP.subset
  by_cases hik : i' = k
  · subst hik
    exact absurd ((glue_image κ i i' hκF' hκP' hκ).trans
      (glue_image μ k' i' hμF' hμP' hμ).symm) hne
  · have hd := dvec_inner_ne i' k hik
    rcases glue_axis κ i i' hκF' hκ with h | h <;>
      rcases glue_axis μ k' k hμF' hμ with h' | h' <;>
      rw [h, h'] <;> simp only [inner_neg_left, inner_neg_right, neg_neg, hd] <;> norm_num

theorem KG (a b c : E3 ≃ᵃⁱ[ℝ] E3) (hab : IntersectNicely a b) (hbc : IntersectNicely b c)
    (hne : a '' prism ≠ c '' prism) :
    ⟪a.linear axisDir, c.linear axisDir⟫ = 1/2 ∨
      ⟪a.linear axisDir, c.linear axisDir⟫ = -1/2 := by
  obtain ⟨⟨i, i', h1, h2⟩, h3⟩ := hab
  obtain ⟨⟨k, k', h4, h5⟩, h6⟩ := hbc
  have inj : Function.Injective (Set.image b) := Set.image_injective.2 b.injective
  have hA : ∀ S, b '' ((a.trans b.symm) '' S) = a '' S := image_trans_symm a b
  have hC : ∀ S, b '' ((c.trans b.symm) '' S) = c '' S := image_trans_symm c b
  have hLa : ∀ v, b.linear ((a.trans b.symm).linear v) = a.linear v := trans_symm_linear a b
  have hLc : ∀ v, b.linear ((c.trans b.symm).linear v) = c.linear v := trans_symm_linear c b
  have hκF : (a.trans b.symm) '' squareFace i = squareFace i' :=
    inj (show b '' ((a.trans b.symm) '' squareFace i) = b '' squareFace i' by rw [hA, h2])
  have hκP : (a.trans b.symm) '' prism ∩ prism = (a.trans b.symm) '' squareFace i :=
    inj (show b '' ((a.trans b.symm) '' prism ∩ prism) = b '' ((a.trans b.symm) '' squareFace i) by
      rw [Set.image_inter b.injective, hA, hA, h1])
  have hκ : ⟪(a.trans b.symm).linear axisDir, axisDir⟫ = 0 := by
    rw [← inner_linear b, hLa]
    exact h3
  have hμF : (c.trans b.symm) '' squareFace k' = squareFace k :=
    inj (show b '' ((c.trans b.symm) '' squareFace k') = b '' squareFace k by rw [hC, h5])
  have hμP : (c.trans b.symm) '' prism ∩ prism = squareFace k :=
    inj (show b '' ((c.trans b.symm) '' prism ∩ prism) = b '' squareFace k by
      rw [Set.image_inter b.injective, hC, Set.inter_comm, h4])
  have hμ : ⟪(c.trans b.symm).linear axisDir, axisDir⟫ = 0 := by
    rw [← inner_linear b, hLc, real_inner_comm]
    exact h6
  have hne' : (a.trans b.symm) '' prism ≠ (c.trans b.symm) '' prism := by
    intro h
    apply hne
    rw [← hA, ← hC, h]
  have key := KG_local (a.trans b.symm) (c.trans b.symm) i i' k k' hκP hκF hκ hμP hμF hμ hne'
  rw [← hLa, ← hLc, inner_linear]
  exact key

/-! ## Section 4. Cross product and the moving frame -/

/-- Coordinate cross product. -/
noncomputable def cross (x y : E3) : E3 :=
  !₂[x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

theorem inner_cross (x y : E3) : ⟪cross x y, x⟫ = 0 ∧ ⟪cross x y, y⟫ = 0 := by
  simp only [cross, PiLp.inner_apply, Fin.sum_univ_three, WithLp.ofLp_toLp, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, RCLike.inner_apply, conj_trivial]
  constructor <;> ring

theorem inner_cross_cross (x y z w : E3) :
    ⟪cross x y, cross z w⟫ = ⟪x, z⟫ * ⟪y, w⟫ - ⟪x, w⟫ * ⟪y, z⟫ := by
  simp only [cross, PiLp.inner_apply, Fin.sum_univ_three, WithLp.ofLp_toLp, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, RCLike.inner_apply, conj_trivial]
  ring

theorem inner_cross_cyclic (x y z : E3) : ⟪x, cross y z⟫ = ⟪cross x y, z⟫ := by
  simp only [cross, PiLp.inner_apply, Fin.sum_univ_three, WithLp.ofLp_toLp, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, RCLike.inner_apply, conj_trivial]
  ring

theorem triple_sq (x y z : E3) :
    ⟪cross x y, z⟫ ^ 2 = ⟪x, x⟫ * ⟪y, y⟫ * ⟪z, z⟫ + 2 * (⟪x, y⟫ * ⟪y, z⟫ * ⟪x, z⟫) -
      ⟪x, x⟫ * ⟪y, z⟫ ^ 2 - ⟪y, y⟫ * ⟪x, z⟫ ^ 2 - ⟪z, z⟫ * ⟪x, y⟫ ^ 2 := by
  simp only [cross, PiLp.inner_apply, Fin.sum_univ_three, WithLp.ofLp_toLp, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, RCLike.inner_apply, conj_trivial]
  ring

theorem parseval3 (e : Fin 3 → E3) (he : Orthonormal ℝ e) (x y : E3) :
    ⟪x, y⟫ = ∑ a, ⟪x, e a⟫ * ⟪e a, y⟫ := by
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ E3 := by simp
  let b := basisOfOrthonormalOfCardEqFinrank he hcard
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range e) := by
    rw [← coe_basisOfOrthonormalOfCardEqFinrank he hcard, b.span_eq]
  have := (OrthonormalBasis.mk he hsp).sum_inner_mul_inner x y
  simp only [OrthonormalBasis.coe_mk] at this
  exact this.symm

/-- The moving frame `(v k, v (k+1), v k × v (k+1))`. -/
noncomputable def frame (v : ℕ → E3) (k : ℕ) : Fin 3 → E3 :=
  ![v k, v (k + 1), cross (v k) (v (k + 1))]

/-- Gram matrix between the frame at `0` and the frame at `k`. -/
noncomputable def Psi (v : ℕ → E3) (k : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b => ⟪frame v 0 a, frame v k b⟫

/-- Transition matrix between consecutive frames. -/
noncomputable def Mk (v : ℕ → E3) (k : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b => ⟪frame v k a, frame v (k + 1) b⟫

section
open OMA.S_mo_452952
open scoped RealInnerProductSpace

theorem frame_orthonormal (v : ℕ → E3) (k : ℕ) (h0 : ‖v k‖ = 1) (h1 : ‖v (k + 1)‖ = 1)
    (h01 : ⟪v k, v (k + 1)⟫ = 0) : Orthonormal ℝ (frame v k) := by
  have e0 : ⟪v k, v k⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h0]; norm_num
  have e1 : ⟪v (k + 1), v (k + 1)⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h1]; norm_num
  have e10 : ⟪v (k + 1), v k⟫ = 0 := by rw [real_inner_comm, h01]
  obtain ⟨c0, c1⟩ := inner_cross (v k) (v (k + 1))
  have c0' : ⟪v k, cross (v k) (v (k + 1))⟫ = 0 := by rw [real_inner_comm, c0]
  have c1' : ⟪v (k + 1), cross (v k) (v (k + 1))⟫ = 0 := by rw [real_inner_comm, c1]
  have cc : ⟪cross (v k) (v (k + 1)), cross (v k) (v (k + 1))⟫ = 1 := by
    rw [inner_cross_cross, e0, e1, h01, e10]; norm_num
  rw [orthonormal_iff_ite]
  intro a b
  fin_cases a <;> fin_cases b <;>
    simp only [frame, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, e0, e1, h01, e10, c0, c1, c0', c1', cc] <;> simp
end

theorem Psi_succ (v : ℕ → E3) (k : ℕ) (hon : Orthonormal ℝ (frame v k)) :
    Psi v (k + 1) = Psi v k * Mk v k := by
  ext a b
  simp only [Psi, Mk, Matrix.mul_apply, Matrix.of_apply]
  exact parseval3 (frame v k) hon _ _

theorem Psi_zero (v : ℕ → E3) (hon : Orthonormal ℝ (frame v 0)) : Psi v 0 = 1 := by
  ext a b
  rw [Psi, Matrix.of_apply, Matrix.one_apply]
  exact orthonormal_iff_ite.1 hon a b

theorem Psi_period (v : ℕ → E3) (n : ℕ) (hper : ∀ k, v (k + n) = v k) :
    Psi v n = Psi v 0 := by
  have h0 : v n = v 0 := by simpa using hper 0
  have h1 : v (n + 1) = v (0 + 1) := by rw [add_comm n 1, hper 1]
  simp only [Psi, frame, h0, h1]

section
open OMA.S_mo_452952
open scoped RealInnerProductSpace

theorem Mk_form (v : ℕ → E3) (k : ℕ) (h0 : ‖v k‖ = 1) (h1 : ‖v (k + 1)‖ = 1)
    (h2 : ‖v (k + 2)‖ = 1) (h01 : ⟪v k, v (k + 1)⟫ = 0) (h12 : ⟪v (k + 1), v (k + 2)⟫ = 0)
    (h02 : ⟪v k, v (k + 2)⟫ = 1/2 ∨ ⟪v k, v (k + 2)⟫ = -1/2) :
    ∃ s D : ℝ, (s = 1 ∨ s = -1) ∧ (D = √3/2 ∨ D = -√3/2) ∧
      Mk v k = !![0, s/2, D; 1, 0, 0; 0, D, -s/2] := by
  have haa : ⟪v k, v k⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h0]; norm_num
  have hbb : ⟪v (k + 1), v (k + 1)⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h1]; norm_num
  have hcc : ⟪v (k + 2), v (k + 2)⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h2]; norm_num
  have hσ2 : ⟪v k, v (k + 2)⟫ ^ 2 = 1/4 := by
    rcases h02 with h | h <;> rw [h] <;> norm_num
  have hDsq : ⟪cross (v k) (v (k + 1)), v (k + 2)⟫ ^ 2 = 3/4 := by
    have ht := triple_sq (v k) (v (k + 1)) (v (k + 2))
    rw [haa, hbb, hcc, h01, h12, hσ2] at ht
    linear_combination ht
  have hDc : ⟪cross (v k) (v (k + 1)), v (k + 2)⟫ = √3/2 ∨
      ⟪cross (v k) (v (k + 1)), v (k + 2)⟫ = -√3/2 := by
    have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hm : (⟪cross (v k) (v (k + 1)), v (k + 2)⟫ - √3/2) *
        (⟪cross (v k) (v (k + 1)), v (k + 2)⟫ + √3/2) = 0 := by
      linear_combination hDsq - h3 / 4
    rcases mul_eq_zero.1 hm with h | h
    · left; linarith
    · right; linarith
  have e02 : ⟪v k, cross (v (k + 1)) (v (k + 2))⟫ = ⟪cross (v k) (v (k + 1)), v (k + 2)⟫ :=
    inner_cross_cyclic _ _ _
  have e12 : ⟪v (k + 1), cross (v (k + 1)) (v (k + 2))⟫ = 0 := by
    rw [real_inner_comm]; exact (inner_cross _ _).1
  have e20 : ⟪cross (v k) (v (k + 1)), v (k + 1)⟫ = 0 := (inner_cross _ _).2
  have e22 : ⟪cross (v k) (v (k + 1)), cross (v (k + 1)) (v (k + 2))⟫ = -⟪v k, v (k + 2)⟫ := by
    rw [inner_cross_cross, h01, h12, hbb]; ring
  have eM : Mk v k = Matrix.of fun a b =>
      ⟪(![v k, v (k + 1), cross (v k) (v (k + 1))] : Fin 3 → E3) a,
        (![v (k + 1), v (k + 2), cross (v (k + 1)) (v (k + 2))] : Fin 3 → E3) b⟫ := rfl
  rcases h02 with h | h
  · refine ⟨1, ⟪cross (v k) (v (k + 1)), v (k + 2)⟫, Or.inl rfl, hDc, ?_⟩
    rw [eM]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.empty_val',
        Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Fin.isValue,
        e02, e12, e20, e22, h01, h12, hbb, h] <;> norm_num
  · refine ⟨-1, ⟪cross (v k) (v (k + 1)), v (k + 2)⟫, Or.inr rfl, hDc, ?_⟩
    rw [eM]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.empty_val',
        Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Fin.isValue,
        e02, e12, e20, e22, h01, h12, hbb, h] <;> norm_num
end

/-! ## Section 5. The 2-adic argument in `ℤ[√3]` -/

/-- `r ∈ ℤ[√3]`. -/
def Z3 (r : ℝ) : Prop := ∃ a b : ℤ, r = a + b * √3

/-- The common reduction mod 2 of all matrices `2 • Mk v k`. -/
noncomputable def Bm : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, √3; 0, 0, 0; 0, √3, 1]

/-- `X ≡ Bm (mod 2 ℤ[√3])` entrywise. -/
def Good (X : Matrix (Fin 3) (Fin 3) ℝ) : Prop := ∀ i j, Z3 ((X i j - Bm i j) / 2)

theorem Z3_add {r s : ℝ} (hr : Z3 r) (hs : Z3 s) : Z3 (r + s) := by
  obtain ⟨a, b, rfl⟩ := hr
  obtain ⟨c, d, rfl⟩ := hs
  exact ⟨a + c, b + d, by push_cast; ring⟩

theorem Z3_mul {r s : ℝ} (hr : Z3 r) (hs : Z3 s) : Z3 (r * s) := by
  obtain ⟨a, b, rfl⟩ := hr
  obtain ⟨c, d, rfl⟩ := hs
  refine ⟨a * c + 3 * b * d, a * d + b * c, ?_⟩
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  push_cast
  linear_combination (b * d : ℝ) * h3

theorem Z3_intCast (a : ℤ) : Z3 a := ⟨a, 0, by simp⟩

theorem Z3_sqrt3 : Z3 √3 := ⟨0, 1, by simp⟩

theorem not_Z3_neg_half : ¬ Z3 (-1/2) := by
  rintro ⟨a, b, h⟩
  by_cases hb : b = 0
  · subst hb
    simp at h
    have : (2 * a : ℝ) = -1 := by linarith
    have h2 : (2 * a : ℤ) = -1 := by exact_mod_cast this
    omega
  · have hirr : Irrational √3 := by
      simpa using Nat.Prime.irrational_sqrt (p := 3) (by norm_num)
    apply hirr
    refine ⟨((-1/2 - a) / b : ℚ), ?_⟩
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    push_cast
    field_simp
    linarith

section
open OMA.S_mo_452952
open scoped RealInnerProductSpace

theorem Z3_Bm (i j : Fin 3) : Z3 (Bm i j) := by
  have z0 : Z3 0 := ⟨0, 0, by simp⟩
  have z1 : Z3 1 := ⟨1, 0, by simp⟩
  have zs : Z3 √3 := ⟨0, 1, by simp⟩
  fin_cases i <;> fin_cases j <;> simp [Bm] <;> first | exact z0 | exact z1 | exact zs
end

section
open OMA.S_mo_452952
open scoped RealInnerProductSpace

theorem Z3_Bm_sq_val (i j : Fin 3) :
    ((Bm * Bm) i j - Bm i j) / 2 = ((if i = 0 ∧ j = 1 then 1 else 0 : ℤ) : ℝ) := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;>
    simp [Bm, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith

theorem Z3_Bm_sq (i j : Fin 3) : Z3 (((Bm * Bm) i j - Bm i j) / 2) := by
  rw [Z3_Bm_sq_val]
  exact Z3_intCast _
end

section
open OMA.S_mo_452952
open scoped RealInnerProductSpace

theorem good_mul {X Y : Matrix (Fin 3) (Fin 3) ℝ} (hX : Good X) (hY : Good Y) :
    Good (X * Y) := by
  intro i j
  have key : ((X * Y) i j - Bm i j) / 2 = ((Bm * Bm) i j - Bm i j) / 2 +
      ∑ c : Fin 3, ((X i c - Bm i c) / 2 * Bm c j + Bm i c * ((Y c j - Bm c j) / 2) +
        2 * ((X i c - Bm i c) / 2) * ((Y c j - Bm c j) / 2)) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    ring
  rw [key]
  refine Z3_add (Z3_Bm_sq i j) ?_
  have h2 : Z3 2 := ⟨2, 0, by norm_num⟩
  have t : ∀ c, Z3 ((X i c - Bm i c) / 2 * Bm c j + Bm i c * ((Y c j - Bm c j) / 2) +
        2 * ((X i c - Bm i c) / 2) * ((Y c j - Bm c j) / 2)) := fun c =>
    Z3_add (Z3_add (Z3_mul (hX i c) (Z3_Bm c j)) (Z3_mul (Z3_Bm i c) (hY c j)))
      (Z3_mul (Z3_mul h2 (hX i c)) (hY c j))
  rw [Fin.sum_univ_three]
  exact Z3_add (Z3_add (t 0) (t 1)) (t 2)
end

section
open OMA.S_mo_452952
open scoped RealInnerProductSpace

theorem good_two_M (s D : ℝ) (hs : s = 1 ∨ s = -1) (hD : D = √3/2 ∨ D = -√3/2) :
    Good ((2:ℝ) • !![0, s/2, D; 1, 0, 0; 0, D, -s/2]) := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  intro i j
  rcases hs with rfl | rfl <;> rcases hD with rfl | rfl <;>
    fin_cases i <;> fin_cases j <;> simp [Bm] <;>
    first
    | (refine ⟨0, 0, ?_⟩; push_cast; ring1)
    | (refine ⟨1, 0, ?_⟩; push_cast; ring1)
    | (refine ⟨-1, 0, ?_⟩; push_cast; ring1)
    | (refine ⟨0, 1, ?_⟩; push_cast; ring1)
    | (refine ⟨0, -1, ?_⟩; push_cast; ring1)
    | (refine ⟨1, 0, ?_⟩; push_cast; linear_combination (1/2:ℝ) * h3)
    | (refine ⟨0, 0, ?_⟩; push_cast; linear_combination (1/2:ℝ) * h3)
end

theorem not_good_pow (n : ℕ) : ¬ Good ((2:ℝ) ^ n • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  intro h
  have h01 := h 0 1
  have e : (((2:ℝ) ^ n • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 1 - Bm 0 1) / 2 = -1/2 := by
    norm_num [Bm, Matrix.one_apply]
  rw [e] at h01
  exact not_Z3_neg_half h01

theorem good_Psi (v : ℕ → E3) (hnorm : ∀ k, ‖v k‖ = 1) (horth : ∀ k, ⟪v k, v (k + 1)⟫ = 0)
    (hsixty : ∀ k, ⟪v k, v (k + 2)⟫ = 1/2 ∨ ⟪v k, v (k + 2)⟫ = -1/2) (k : ℕ) :
    Good ((2:ℝ) ^ (k + 1) • Psi v (k + 1)) := by
  have hon : ∀ k, Orthonormal ℝ (frame v k) := fun k =>
    frame_orthonormal v k (hnorm k) (hnorm (k + 1)) (horth k)
  have hM : ∀ k, Good ((2:ℝ) • Mk v k) := by
    intro k
    obtain ⟨s, D, hs, hD, hMk⟩ := Mk_form v k (hnorm k) (hnorm (k + 1)) (hnorm (k + 2))
      (horth k) (horth (k + 1)) (hsixty k)
    rw [hMk]
    exact good_two_M s D hs hD
  induction k with
  | zero =>
    rw [Psi_succ v 0 (hon 0), Psi_zero v (hon 0), Matrix.one_mul, zero_add, pow_one]
    exact hM 0
  | succ k ih =>
    rw [Psi_succ v (k + 1) (hon (k + 1))]
    have e : (2:ℝ) ^ (k + 1 + 1) • (Psi v (k + 1) * Mk v (k + 1)) =
        ((2:ℝ) ^ (k + 1) • Psi v (k + 1)) * ((2:ℝ) • Mk v (k + 1)) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ (2:ℝ) (k + 1)]
    rw [e]
    exact good_mul ih (hM (k + 1))

theorem no_cycle (n : ℕ) (hn : 0 < n) (v : ℕ → E3) (hper : ∀ k, v (k + n) = v k)
    (hnorm : ∀ k, ‖v k‖ = 1) (horth : ∀ k, ⟪v k, v (k + 1)⟫ = 0)
    (hsixty : ∀ k, ⟪v k, v (k + 2)⟫ = 1/2 ∨ ⟪v k, v (k + 2)⟫ = -1/2) : False := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 := good_Psi v hnorm horth hsixty m
  rw [Psi_period v (m + 1) hper, Psi_zero v (frame_orthonormal v 0 (hnorm 0) (hnorm 1) (horth 0))]
    at h1
  exact not_good_pow (m + 1) h1

end Sol

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_452952.main) := by
  rintro ⟨n, hn, g, ha, -, hc⟩
  refine Sol.no_cycle n hn (fun k => (g (k : ZMod n)).linear OMA.S_mo_452952.axisDir)
    ?_ ?_ ?_ ?_
  · intro k
    show (g ((k + n : ℕ) : ZMod n)).linear OMA.S_mo_452952.axisDir =
      (g (k : ZMod n)).linear OMA.S_mo_452952.axisDir
    rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  · intro k
    exact Sol.norm_axis _
  · intro k
    show inner ℝ ((g (k : ZMod n)).linear OMA.S_mo_452952.axisDir)
      ((g ((k + 1 : ℕ) : ZMod n)).linear OMA.S_mo_452952.axisDir) = 0
    rw [Nat.cast_add, Nat.cast_one]
    exact (ha (k : ZMod n)).2
  · intro k
    have h3 : g (k : ZMod n) '' OMA.S_mo_452952.prism ≠
        g ((k : ZMod n) + 1 + 1) '' OMA.S_mo_452952.prism := by
      have := hc ((k : ZMod n) + 1)
      rwa [add_sub_cancel_right] at this
    have hK := Sol.KG (g (k : ZMod n)) (g ((k : ZMod n) + 1)) (g ((k : ZMod n) + 1 + 1))
      (ha _) (ha _) h3
    have e : ((k + 2 : ℕ) : ZMod n) = (k : ZMod n) + 1 + 1 := by push_cast; ring
    show inner ℝ ((g (k : ZMod n)).linear OMA.S_mo_452952.axisDir)
        ((g ((k + 2 : ℕ) : ZMod n)).linear OMA.S_mo_452952.axisDir) = 1/2 ∨
      inner ℝ ((g (k : ZMod n)).linear OMA.S_mo_452952.axisDir)
        ((g ((k + 2 : ℕ) : ZMod n)).linear OMA.S_mo_452952.axisDir) = -1/2
    rw [e]
    exact hK
