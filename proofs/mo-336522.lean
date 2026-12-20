import OMAStatements.S_mo_336522

namespace S336522Helper

open OMA.S_mo_336522
open scoped RealInnerProductSpace

def vInt : Fin 12 → Fin 3 → ℤ
  | 0 => ![3, 1, 1]
  | 1 => ![1, 3, 1]
  | 2 => ![1, 1, 3]
  | 3 => ![3, -1, -1]
  | 4 => ![1, -3, -1]
  | 5 => ![1, -1, -3]
  | 6 => ![-3, 1, -1]
  | 7 => ![-1, 3, -1]
  | 8 => ![-1, 1, -3]
  | 9 => ![-3, -1, 1]
  | 10 => ![-1, -3, 1]
  | 11 => ![-1, -1, 3]

noncomputable def v (i : Fin 12) : E3 :=
  WithLp.toLp 2 (fun j => (vInt i j : ℝ))

noncomputable def S : Finset E3 := Finset.univ.image v

noncomputable def P₀ : Set E3 := convexHull ℝ (S : Set E3)

lemma v_mem_S (i : Fin 12) : v i ∈ S := Finset.mem_image_of_mem v (Finset.mem_univ i)

lemma v_mem_P₀ (i : Fin 12) : v i ∈ P₀ := subset_convexHull ℝ (S : Set E3) (v_mem_S i)

lemma v_inj : Function.Injective v := by
  intro i j h
  have h' : ∀ k : Fin 3, vInt i k = vInt j k := by
    intro k
    have hk := congr_arg (fun x : E3 => x k) h
    simpa [v] using hk
  have h0 := h' 0; have h1 := h' 1; have h2 := h' 2
  fin_cases i <;> fin_cases j <;> first | rfl | (simp [vInt] at h0 h1 h2)

lemma inner_e3 (x y : E3) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [RCLike.inner_apply, mul_comm]

lemma norm_sq_e3 (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

lemma cross_apply (a b : E3) :
    (cross a b) 0 = a 1 * b 2 - a 2 * b 1 ∧
    (cross a b) 1 = a 2 * b 0 - a 0 * b 2 ∧
    (cross a b) 2 = a 0 * b 1 - a 1 * b 0 := by
  simp [cross, crossProduct]

lemma e3_ext {x y : E3} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext j
  fin_cases j <;> assumption

-- Part 1: IsConvexPolyhedron P₀
noncomputable def axisPt (j : Fin 3) (s : ℝ) : E3 :=
  WithLp.toLp 2 (fun k => if k = j then s else 0)

lemma axisPts_mem_P₀ :
    axisPt 0 3 ∈ P₀ ∧ axisPt 0 (-3) ∈ P₀ ∧
    axisPt 1 3 ∈ P₀ ∧ axisPt 1 (-3) ∈ P₀ ∧
    axisPt 2 3 ∈ P₀ ∧ axisPt 2 (-3) ∈ P₀ ∧
    (0 : E3) ∈ P₀ := by
  have hconv : Convex ℝ P₀ := convex_convexHull ℝ (S : Set E3)
  have half_mem : ∀ a b : E3, a ∈ P₀ → b ∈ P₀ → (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b ∈ P₀ := by
    intro a b ha hb
    exact hconv ha hb (by norm_num) (by norm_num) (by norm_num)
  have hp0 : axisPt 0 3 = (1 / 2 : ℝ) • v 0 + (1 / 2 : ℝ) • v 3 := by
    apply e3_ext <;> simp [axisPt, v, vInt] <;> norm_num
  have hn0 : axisPt 0 (-3) = (1 / 2 : ℝ) • v 6 + (1 / 2 : ℝ) • v 9 := by
    apply e3_ext <;> simp [axisPt, v, vInt] <;> norm_num
  have hp1 : axisPt 1 3 = (1 / 2 : ℝ) • v 1 + (1 / 2 : ℝ) • v 7 := by
    apply e3_ext <;> simp [axisPt, v, vInt] <;> norm_num
  have hn1 : axisPt 1 (-3) = (1 / 2 : ℝ) • v 4 + (1 / 2 : ℝ) • v 10 := by
    apply e3_ext <;> simp [axisPt, v, vInt] <;> norm_num
  have hp2 : axisPt 2 3 = (1 / 2 : ℝ) • v 2 + (1 / 2 : ℝ) • v 11 := by
    apply e3_ext <;> simp [axisPt, v, vInt] <;> norm_num
  have hn2 : axisPt 2 (-3) = (1 / 2 : ℝ) • v 5 + (1 / 2 : ℝ) • v 8 := by
    apply e3_ext <;> simp [axisPt, v, vInt] <;> norm_num
  have h00 : (0 : E3) = (1 / 2 : ℝ) • axisPt 0 3 + (1 / 2 : ℝ) • axisPt 0 (-3) := by
    apply e3_ext <;> simp [axisPt] <;> norm_num
  have mp0 := hp0 ▸ half_mem _ _ (v_mem_P₀ 0) (v_mem_P₀ 3)
  have mn0 := hn0 ▸ half_mem _ _ (v_mem_P₀ 6) (v_mem_P₀ 9)
  have mp1 := hp1 ▸ half_mem _ _ (v_mem_P₀ 1) (v_mem_P₀ 7)
  have mn1 := hn1 ▸ half_mem _ _ (v_mem_P₀ 4) (v_mem_P₀ 10)
  have mp2 := hp2 ▸ half_mem _ _ (v_mem_P₀ 2) (v_mem_P₀ 11)
  have mn2 := hn2 ▸ half_mem _ _ (v_mem_P₀ 5) (v_mem_P₀ 8)
  have m00 := h00 ▸ half_mem _ _ mp0 mn0
  exact ⟨mp0, mn0, mp1, mn1, mp2, mn2, m00⟩

lemma isConvexPolyhedron_P₀ : IsConvexPolyhedron P₀ := by
  refine ⟨S, rfl, ⟨0, mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨1, one_pos, ?_⟩)⟩⟩
  intro y hy
  rw [Metric.mem_ball, dist_zero_right] at hy
  have hcoord : ∀ j : Fin 3, |y j| < 1 := fun j =>
    lt_of_le_of_lt (PiLp.norm_apply_le y j) hy
  have ⟨mp0, mn0, mp1, mn1, mp2, mn2, m00⟩ := axisPts_mem_P₀
  let pts : Fin 7 → E3
    | 0 => axisPt 0 3
    | 1 => axisPt 0 (-3)
    | 2 => axisPt 1 3
    | 3 => axisPt 1 (-3)
    | 4 => axisPt 2 3
    | 5 => axisPt 2 (-3)
    | 6 => 0
  let w : Fin 7 → ℝ
    | 0 => max (y 0) 0 / 3
    | 1 => max (-y 0) 0 / 3
    | 2 => max (y 1) 0 / 3
    | 3 => max (-y 1) 0 / 3
    | 4 => max (y 2) 0 / 3
    | 5 => max (-y 2) 0 / 3
    | 6 => 1 - (|y 0| + |y 1| + |y 2|) / 3
  have hw0 : ∀ k : Fin 7, 0 ≤ w k := by
    intro k
    have h0 := hcoord 0; have h1 := hcoord 1; have h2 := hcoord 2
    fin_cases k <;> dsimp [w] <;> try positivity
    linarith
  have hw1 : ∑ k : Fin 7, w k = 1 := by
    rw [Fin.sum_univ_seven]
    dsimp [w]
    have ha : max (y 0) 0 + max (-y 0) 0 = |y 0| := by
      rcases le_total (y 0) 0 with h | h <;> simp [abs_of_nonpos, abs_of_nonneg, h] <;> linarith
    have hb : max (y 1) 0 + max (-y 1) 0 = |y 1| := by
      rcases le_total (y 1) 0 with h | h <;> simp [abs_of_nonpos, abs_of_nonneg, h] <;> linarith
    have hc : max (y 2) 0 + max (-y 2) 0 = |y 2| := by
      rcases le_total (y 2) 0 with h | h <;> simp [abs_of_nonpos, abs_of_nonneg, h] <;> linarith
    linarith
  have hpts : ∀ k : Fin 7, pts k ∈ P₀ := by
    intro k; fin_cases k <;> assumption
  have hsum : ∑ k : Fin 7, w k • pts k = y := by
    rw [Fin.sum_univ_seven]
    dsimp [w, pts]
    apply e3_ext <;> simp [axisPt]
    · cases le_total (y 0) 0 <;> simp [*] <;> ring
    · cases le_total (y 1) 0 <;> simp [*] <;> ring
    · cases le_total (y 2) 0 <;> simp [*] <;> ring
  rw [← hsum]
  exact (convex_convexHull ℝ (S : Set E3)).sum_mem (fun k _ => hw0 k) hw1 (fun k _ => hpts k)

-- Part 2: Sign vectors and ¬ IsDeltahedron P₀
noncomputable def uOf (s : Fin 3 → ℝ) : E3 :=
  WithLp.toLp 2 (fun j => s j / Real.sqrt 3)

def IsSignVec (s : Fin 3 → ℝ) : Prop := ∀ j, s j = 1 ∨ s j = -1

lemma isSignVec_sq {s : Fin 3 → ℝ} (hs : IsSignVec s) (j : Fin 3) : s j ^ 2 = 1 := by
  rcases hs j with h | h <;> simp [h]

lemma norm_uOf {s : Fin 3 → ℝ} (hs : IsSignVec s) : ‖uOf s‖ = 1 := by
  have hsq : ‖uOf s‖ ^ 2 = 1 := by
    rw [norm_sq_e3]
    simp only [uOf, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    rw [isSignVec_sq hs 0, isSignVec_sq hs 1, isSignVec_sq hs 2]
    norm_num
  nlinarith [norm_nonneg (uOf s)]

noncomputable def u₄ : E3 := uOf (fun _ => -1)

def hexIdx : Finset (Fin 12) := {4, 5, 6, 8, 9, 10}

def dotInt (a b : Fin 3 → ℤ) : ℤ :=
  a 0 * b 0 + a 1 * b 1 + a 2 * b 2

def crossInt (a b : Fin 3 → ℤ) : Fin 3 → ℤ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

lemma hexIdx_sum (i : Fin 12) :
    (i ∈ hexIdx → vInt i 0 + vInt i 1 + vInt i 2 = -3) ∧
    (i ∉ hexIdx → -1 ≤ vInt i 0 + vInt i 1 + vInt i 2) := by
  revert i; decide

lemma inner_v_u₄ (i : Fin 12) :
    ⟪v i, u₄⟫ = -((vInt i 0 + vInt i 1 + vInt i 2 : ℤ) : ℝ) / Real.sqrt 3 := by
  rw [inner_e3]
  simp only [v, u₄, uOf]
  push_cast
  ring

lemma u₄_max_bound (y : E3) (hy : y ∈ P₀) : ⟪y, u₄⟫ ≤ Real.sqrt 3 := by
  have hS : ∀ x ∈ (S : Set E3), ⟪x, u₄⟫ ≤ Real.sqrt 3 := by
    rintro x hx
    rw [Finset.mem_coe, S, Finset.mem_image] at hx
    rcases hx with ⟨i, _, rfl⟩
    rw [inner_v_u₄]
    have hsqrt : (0 : ℝ) < Real.sqrt 3 := by positivity
    have hi : -3 ≤ vInt i 0 + vInt i 1 + vInt i 2 := by
      by_cases h : i ∈ hexIdx
      · rw [(hexIdx_sum i).1 h]
      · linarith [(hexIdx_sum i).2 h]
    have hi' : (-((vInt i 0 + vInt i 1 + vInt i 2 : ℤ) : ℝ)) ≤ 3 := by
      exact_mod_cast (by linarith : -(vInt i 0 + vInt i 1 + vInt i 2) ≤ 3)
    calc (-((vInt i 0 + vInt i 1 + vInt i 2 : ℤ) : ℝ)) / Real.sqrt 3
        ≤ 3 / Real.sqrt 3 := div_le_div_of_nonneg_right hi' hsqrt.le
      _ = Real.sqrt 3 := by rw [div_eq_iff hsqrt.ne', Real.mul_self_sqrt (by norm_num)]
  have hconv : Convex ℝ {x : E3 | ⟪x, u₄⟫ ≤ Real.sqrt 3} := by
    intro x hx y hy a b ha hb hab
    change ⟪x, u₄⟫ ≤ Real.sqrt 3 at hx
    change ⟪y, u₄⟫ ≤ Real.sqrt 3 at hy
    change ⟪a • x + b • y, u₄⟫ ≤ Real.sqrt 3
    rw [inner_add_left, inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real]
    rw [← one_mul (Real.sqrt 3), ← hab, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  exact convexHull_min hS hconv hy

lemma v_mem_face_u₄ {i : Fin 12} (hi : i ∈ hexIdx) : v i ∈ face P₀ u₄ := by
  refine ⟨v_mem_P₀ i, fun y hy => ?_⟩
  have h1 : ⟪y, u₄⟫ ≤ Real.sqrt 3 := u₄_max_bound y hy
  have hsqrt : (0 : ℝ) < Real.sqrt 3 := by positivity
  have h2 : ⟪v i, u₄⟫ = Real.sqrt 3 := by
    rw [inner_v_u₄, (hexIdx_sum i).1 hi]
    push_cast
    rw [neg_neg, div_eq_iff hsqrt.ne', Real.mul_self_sqrt (by norm_num)]
  linarith

lemma isFaceNormal_u₄ : IsFaceNormal P₀ u₄ := by
  refine ⟨norm_uOf (fun _ => Or.inr rfl), ?_⟩
  intro hcol
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  rcases hcol with ⟨p₀, d, hd⟩
  rcases hd (v 4) (v_mem_face_u₄ (by decide)) with ⟨r4, hr4⟩
  rcases hd (v 6) (v_mem_face_u₄ (by decide)) with ⟨r6, hr6⟩
  rcases hd (v 9) (v_mem_face_u₄ (by decide)) with ⟨r9, hr9⟩
  have h64 : v 6 - v 4 = (r6 - r4) • d := by rw [hr6, hr4]; simp [vadd_eq_add, sub_smul]
  have h94 : v 9 - v 4 = (r9 - r4) • d := by rw [hr9, hr4]; simp [vadd_eq_add, sub_smul]
  have c0 := congr_arg (fun x : E3 => x 0) h64
  have c2 := congr_arg (fun x : E3 => x 2) h64
  have d2 := congr_arg (fun x : E3 => x 2) h94
  simp [v, vInt] at c0 c2 d2
  have hr : r6 - r4 ≠ 0 := by intro h; rw [h, zero_mul] at c0; norm_num at c0
  rcases c2 with h | hd2
  · exact absurd h hr
  · rw [hd2, mul_zero] at d2; norm_num at d2

lemma hex_vertex_extreme (i : Fin 12) (hi : i ∈ hexIdx) :
    ∀ y ∈ face P₀ u₄, ⟪y, v i⟫ ≤ ⟪v i, v i⟫ ∧ (⟪y, v i⟫ = ⟪v i, v i⟫ → y = v i) := by
  have hhex_dot : ∀ j : Fin 12, j ∈ hexIdx → j ≠ i →
      dotInt (vInt j) (vInt i) < dotInt (vInt i) (vInt i) := by
    revert i hi; decide
  have hinner : ∀ j : Fin 12, ⟪v j, v i⟫ = (dotInt (vInt j) (vInt i) : ℝ) := by
    intro j; rw [inner_e3]; simp [v, dotInt]
  have hv_le : ∀ j : Fin 12, j ∈ hexIdx → ⟪v j, v i⟫ ≤ ⟪v i, v i⟫ := by
    intro j hj
    by_cases hji : j = i
    · rw [hji]
    · have := hhex_dot j hj hji
      rw [hinner j, hinner i]
      exact_mod_cast this.le
  intro y hy
  have hyP : y ∈ P₀ := hy.1
  have hv4 : ⟪v 4, u₄⟫ = Real.sqrt 3 := by
    rw [inner_v_u₄, (hexIdx_sum 4).1 (by decide)]
    push_cast; rw [neg_neg, div_eq_iff (by positivity), Real.mul_self_sqrt (by norm_num)]
  have hy_max : ⟪y, u₄⟫ = Real.sqrt 3 :=
    le_antisymm (u₄_max_bound y hyP) (hv4 ▸ hy.2 (v 4) (v_mem_P₀ 4))
  rw [P₀, mem_convexHull_iff_exists_fintype] at hyP
  rcases hyP with ⟨ι, _, w, z, hw0, hw1, hzS, rfl⟩
  have hsupp : ∀ k : ι, w k ≠ 0 → ∃ j ∈ hexIdx, z k = v j := by
    intro k hwk
    have hz := hzS k
    rw [Finset.mem_coe, S, Finset.mem_image] at hz
    rcases hz with ⟨j, _, hzj⟩
    refine ⟨j, ?_, hzj.symm⟩
    by_contra hj
    have hsqrt : (0 : ℝ) < Real.sqrt 3 := by positivity
    have hlt : ⟪z k, u₄⟫ < Real.sqrt 3 := by
      rw [← hzj, inner_v_u₄]
      have h1 := (hexIdx_sum j).2 hj
      have h2 : (-((vInt j 0 + vInt j 1 + vInt j 2 : ℤ) : ℝ)) ≤ 1 := by
        exact_mod_cast (by linarith : -(vInt j 0 + vInt j 1 + vInt j 2) ≤ 1)
      calc (-((vInt j 0 + vInt j 1 + vInt j 2 : ℤ) : ℝ)) / Real.sqrt 3
          ≤ 1 / Real.sqrt 3 := div_le_div_of_nonneg_right h2 hsqrt.le
        _ < 3 / Real.sqrt 3 := div_lt_div_of_pos_right (by norm_num) hsqrt
        _ = Real.sqrt 3 := by rw [div_eq_iff hsqrt.ne', Real.mul_self_sqrt (by norm_num)]
    have hsum0 : ∑ m : ι, w m * (Real.sqrt 3 - ⟪z m, u₄⟫) = 0 := by
      have : ∑ m : ι, w m * (Real.sqrt 3 - ⟪z m, u₄⟫) =
          (∑ m : ι, w m) * Real.sqrt 3 - ⟪∑ m : ι, w m • z m, u₄⟫ := by
        simp [sum_inner, inner_smul_left, Finset.sum_sub_distrib, Finset.sum_mul, mul_sub]
      rw [this, hw1, one_mul, hy_max, sub_self]
    have hnonneg : ∀ m ∈ Finset.univ, 0 ≤ w m * (Real.sqrt 3 - ⟪z m, u₄⟫) := by
      intro m _
      have hle : ⟪z m, u₄⟫ ≤ Real.sqrt 3 :=
        u₄_max_bound (z m) (subset_convexHull ℝ (S : Set E3) (hzS m))
      exact mul_nonneg (hw0 m) (sub_nonneg.mpr hle)
    have hk0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 k (Finset.mem_univ k)
    rcases mul_eq_zero.mp hk0 with h | h
    · exact hwk h
    · linarith
  have hle : ⟪∑ k : ι, w k • z k, v i⟫ ≤ ⟪v i, v i⟫ := by
    rw [sum_inner]
    calc ∑ k : ι, ⟪w k • z k, v i⟫
        = ∑ k : ι, w k * ⟪z k, v i⟫ := by simp [inner_smul_left]
      _ ≤ ∑ k : ι, w k * ⟪v i, v i⟫ := by
          apply Finset.sum_le_sum
          intro k _
          by_cases hwk : w k = 0
          · simp [hwk]
          · rcases hsupp k hwk with ⟨j, hj, hzj⟩
            rw [hzj]
            exact mul_le_mul_of_nonneg_left (hv_le j hj) (hw0 k)
      _ = ⟪v i, v i⟫ := by rw [← Finset.sum_mul, hw1, one_mul]
  refine ⟨hle, fun heq => ?_⟩
  have hsum0 : ∑ k : ι, w k * (⟪v i, v i⟫ - ⟪z k, v i⟫) = 0 := by
    have : ∑ k : ι, w k * (⟪v i, v i⟫ - ⟪z k, v i⟫) =
        (∑ k : ι, w k) * ⟪v i, v i⟫ - ⟪∑ k : ι, w k • z k, v i⟫ := by
      simp [sum_inner, inner_smul_left, Finset.sum_sub_distrib, Finset.sum_mul, mul_sub]
    rw [this, hw1, one_mul, heq, sub_self]
  have hnonneg : ∀ k ∈ Finset.univ, 0 ≤ w k * (⟪v i, v i⟫ - ⟪z k, v i⟫) := by
    intro k _
    by_cases hwk : w k = 0
    · simp [hwk]
    · rcases hsupp k hwk with ⟨j, hj, hzj⟩
      rw [hzj]
      exact mul_nonneg (hw0 k) (sub_nonneg.mpr (hv_le j hj))
  have hall : ∀ k : ι, w k ≠ 0 → z k = v i := by
    intro k hwk
    have hk0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 k (Finset.mem_univ k)
    rcases mul_eq_zero.mp hk0 with h | h
    · exact absurd h hwk
    · rcases hsupp k hwk with ⟨j, hj, hzj⟩
      rw [hzj] at h ⊢
      by_cases hji : j = i
      · rw [hji]
      · have hlt := hhex_dot j hj hji
        rw [hinner j, hinner i] at h
        have hlt' : (dotInt (vInt j) (vInt i) : ℝ) < (dotInt (vInt i) (vInt i) : ℝ) := by exact_mod_cast hlt
        linarith
  calc ∑ k : ι, w k • z k
      = ∑ k : ι, w k • v i := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases hwk : w k = 0
        · simp [hwk]
        · rw [hall k hwk]
    _ = (∑ k : ι, w k) • v i := by rw [Finset.sum_smul]
    _ = v i := by rw [hw1, one_smul]

lemma not_isDeltahedron_P₀ : ¬ IsDeltahedron P₀ := by
  intro hdel
  rcases hdel u₄ isFaceNormal_u₄ with ⟨a, b, c, hface, _, _⟩
  have hsub : hexIdx.image v ⊆ {a, b, c} := by
    intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨i, hi, rfl⟩
    have hvi : v i ∈ convexHull ℝ ({a, b, c} : Set E3) := hface ▸ v_mem_face_u₄ hi
    rw [mem_convexHull_iff_exists_fintype] at hvi
    rcases hvi with ⟨ι, _, w, z, hw0, hw1, hz, hsum⟩
    have hne : ∃ k : ι, w k ≠ 0 := by
      by_contra h
      push Not at h
      simp [h] at hw1
    have hex : ∃ k : ι, w k ≠ 0 ∧ ⟪z k, v i⟫ = ⟪v i, v i⟫ := by
      by_contra h
      push Not at h
      have hlt : ⟪∑ k : ι, w k • z k, v i⟫ < ⟪v i, v i⟫ := by
        rw [sum_inner]
        calc ∑ k : ι, ⟪w k • z k, v i⟫
            = ∑ k : ι, w k * ⟪z k, v i⟫ := by simp [inner_smul_left]
          _ < ∑ k : ι, w k * ⟪v i, v i⟫ := by
              apply Finset.sum_lt_sum
              · intro k _
                by_cases hwk : w k = 0
                · simp [hwk]
                · have hzk : z k ∈ face P₀ u₄ := by
                    rw [hface]
                    exact subset_convexHull ℝ {a, b, c} (hz k)
                  exact mul_le_mul_of_nonneg_left (hex_vertex_extreme i hi (z k) hzk).1 (hw0 k)
              · rcases hne with ⟨k, hwk⟩
                refine ⟨k, Finset.mem_univ k, ?_⟩
                have hzk : z k ∈ face P₀ u₄ := by
                  rw [hface]
                  exact subset_convexHull ℝ {a, b, c} (hz k)
                have hle := (hex_vertex_extreme i hi (z k) hzk).1
                have hne' := h k hwk
                exact mul_lt_mul_of_pos_left (lt_of_le_of_ne hle hne') (lt_of_le_of_ne (hw0 k) (Ne.symm hwk))
          _ = ⟪v i, v i⟫ := by rw [← Finset.sum_mul, hw1, one_mul]
      rw [hsum] at hlt
      exact lt_irrefl _ hlt
    rcases hex with ⟨k, _, heq⟩
    have hzk_face : z k ∈ face P₀ u₄ := by
      rw [hface]
      exact subset_convexHull ℝ {a, b, c} (hz k)
    have hzk_eq : z k = v i := (hex_vertex_extreme i hi (z k) hzk_face).2 heq
    rw [← hzk_eq]
    simpa using hz k
  have hcard1 : (hexIdx.image v).card = 6 := by
    rw [Finset.card_image_of_injective _ v_inj]
    decide
  have hcard2 : ({a, b, c} : Finset E3).card ≤ 3 :=
    (Finset.card_insert_le a {b, c}).trans (Nat.succ_le_succ (Finset.card_insert_le b {c}))
  have hle := Finset.card_le_card hsub
  omega

-- Part 3: Classification of all face normals of P₀
lemma collinear_convexHull {s : Set E3} (h : Collinear ℝ s) : Collinear ℝ (convexHull ℝ s) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at h ⊢
  rcases h with ⟨p₀, d, hd⟩
  refine ⟨p₀, d, ?_⟩
  have hconv : Convex ℝ {x : E3 | ∃ r : ℝ, x = r • d +ᵥ p₀} := by
    rintro x ⟨r₁, hx⟩ y ⟨r₂, hy⟩ a b ha hb hab
    rw [hx, hy]
    refine ⟨a * r₁ + b * r₂, ?_⟩
    simp only [vadd_eq_add, smul_add, smul_smul]
    calc (a * r₁) • d + a • p₀ + ((b * r₂) • d + b • p₀)
        = (a * r₁ + b * r₂) • d + (a + b) • p₀ := by rw [add_smul, add_smul]; abel
      _ = (a * r₁ + b * r₂) • d + p₀ := by rw [hab, one_smul]
  exact convexHull_min (fun x hx => hd x hx) hconv

lemma exists_noncollinear_triple {T : Finset (Fin 12)} (hnc : ¬ Collinear ℝ (T.image v : Set E3)) :
    ∃ i₁ ∈ T, ∃ i₂ ∈ T, ∃ i₃ ∈ T, i₁ < i₂ ∧ i₂ < i₃ ∧ ¬ Collinear ℝ ({v i₁, v i₂, v i₃} : Set E3) := by
  by_contra h
  push Not at h
  have hall : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, Collinear ℝ ({v a, v b, v c} : Set E3) := by
    intro a ha b hb c hc
    have hsort : ∀ x y z : Fin 12, x ∈ T → y ∈ T → z ∈ T →
        Collinear ℝ ({v x, v y, v z} : Set E3) := by
      intro x y z hx hy hz
      by_cases hxy : x = y
      · subst hxy
        rw [show ({v x, v x, v z} : Set E3) = {v x, v z} by ext; simp]
        exact collinear_pair ℝ (v x) (v z)
      by_cases hyz : y = z
      · subst hyz
        rw [show ({v x, v y, v y} : Set E3) = {v x, v y} by ext; simp]
        exact collinear_pair ℝ (v x) (v y)
      by_cases hxz : x = z
      · subst hxz
        rw [show ({v x, v y, v x} : Set E3) = {v x, v y} by ext; simp [or_comm]]
        exact collinear_pair ℝ (v x) (v y)
      rcases lt_or_gt_of_ne hxy with h1 | h1 <;>
      rcases lt_or_gt_of_ne hyz with h2 | h2 <;>
      rcases lt_or_gt_of_ne hxz with h3 | h3
      · exact h x hx y hy z hz h1 h2
      · exact h x hx y hy z hz h1 h2
      · rw [show ({v x, v y, v z} : Set E3) = {v x, v z, v y} by ext; simp [or_comm]]
        exact h x hx z hz y hy h3 h2
      · rw [show ({v x, v y, v z} : Set E3) = {v z, v x, v y} by ext; simp [or_comm, or_left_comm]]
        exact h z hz x hx y hy h3 h1
      · rw [show ({v x, v y, v z} : Set E3) = {v y, v x, v z} by ext; simp [or_left_comm]]
        exact h y hy x hx z hz h1 h3
      · rw [show ({v x, v y, v z} : Set E3) = {v y, v z, v x} by ext; simp [or_comm, or_left_comm]]
        exact h y hy z hz x hx h2 h3
      · omega
      · rw [show ({v x, v y, v z} : Set E3) = {v z, v y, v x} by ext; simp [or_comm, or_left_comm]]
        exact h z hz y hy x hx h2 h1
    exact hsort a b c ha hb hc
  apply hnc
  by_cases hsub : (T.image v : Set E3).Subsingleton
  · rw [collinear_iff_exists_forall_eq_smul_vadd]
    by_cases hne : (T.image v : Set E3).Nonempty
    · rcases hne with ⟨p, hp⟩
      exact ⟨p, 0, fun q hq => ⟨0, by simp [hsub hq hp]⟩⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨0, 0, fun q hq => by simp [hne] at hq⟩
  · rw [Set.not_subsingleton_iff] at hsub
    rcases hsub with ⟨x, hx, y, hy, hxy⟩
    rw [Finset.mem_coe, Finset.mem_image] at hx hy
    rcases hx with ⟨i₁, hi₁, rfl⟩
    rcases hy with ⟨i₂, hi₂, rfl⟩
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨v i₁, v i₂ - v i₁, ?_⟩
    intro z hz
    rw [Finset.mem_coe, Finset.mem_image] at hz
    rcases hz with ⟨i₃, hi₃, rfl⟩
    have hcol := hall i₁ hi₁ i₂ hi₂ i₃ hi₃
    rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
    rcases hcol with ⟨p₀, d, hd⟩
    rcases hd (v i₁) (by simp) with ⟨r₁, hr₁⟩
    rcases hd (v i₂) (by simp) with ⟨r₂, hr₂⟩
    rcases hd (v i₃) (by simp) with ⟨r₃, hr₃⟩
    have h12 : v i₂ - v i₁ = (r₂ - r₁) • d := by rw [hr₂, hr₁]; simp [vadd_eq_add, sub_smul]
    have h13 : v i₃ - v i₁ = (r₃ - r₁) • d := by rw [hr₃, hr₁]; simp [vadd_eq_add, sub_smul]
    have hr : r₂ - r₁ ≠ 0 := by
      intro hr0
      apply hxy
      exact (sub_eq_zero.mp (by rw [h12, hr0, zero_smul])).symm
    refine ⟨(r₃ - r₁) / (r₂ - r₁), ?_⟩
    rw [vadd_eq_add, div_eq_mul_inv, h12, smul_smul, mul_assoc, inv_mul_cancel₀ hr, mul_one, ← h13]
    abel

lemma lagrange_cross (a b : E3) :
    ‖cross a b‖ ^ 2 + ⟪a, b⟫ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
  rw [norm_sq_e3, norm_sq_e3, norm_sq_e3, inner_e3]
  have hc := cross_apply a b
  rw [hc.1, hc.2.1, hc.2.2]
  ring

lemma bac_cab (a b c : E3) :
    cross (cross a b) c = ⟪a, c⟫ • b - ⟪b, c⟫ • a := by
  have h1 := cross_apply a b
  have h2 := cross_apply (cross a b) c
  apply e3_ext
  · rw [h2.1, h1.2.1, h1.2.2]; simp [inner_e3]; ring
  · rw [h2.2.1, h1.1, h1.2.2]; simp [inner_e3]; ring
  · rw [h2.2.2, h1.1, h1.2.1]; simp [inner_e3]; ring

lemma parallel_of_cross_eq_zero {a b : E3} (ha : a ≠ 0) (hab : cross a b = 0) :
    b = (⟪a, b⟫ / ‖a‖ ^ 2) • a := by
  have ha2 : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  have hlag := lagrange_cross a b
  rw [hab, norm_zero, zero_pow two_ne_zero, zero_add] at hlag
  have hdiff : ‖‖a‖ ^ 2 • b - ⟪a, b⟫ • a‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    have hba : ⟪b, a⟫ = ⟪a, b⟫ := real_inner_comm a b
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, RCLike.conj_to_real, hba]
    rw [← hlag]; ring
  have h0 : ‖a‖ ^ 2 • b - ⟪a, b⟫ • a = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff)
  have h1 : ‖a‖ ^ 2 • b = ⟪a, b⟫ • a := sub_eq_zero.mp h0
  calc b = (‖a‖ ^ 2)⁻¹ • (‖a‖ ^ 2 • b) := by rw [smul_smul, inv_mul_cancel₀ ha2, one_smul]
    _ = (‖a‖ ^ 2)⁻¹ • (⟪a, b⟫ • a) := by rw [h1]
    _ = (⟪a, b⟫ / ‖a‖ ^ 2) • a := by rw [smul_smul, div_eq_inv_mul]

def allFin12 (f : Fin 12 → Bool) : Bool :=
  f 0 && f 1 && f 2 && f 3 && f 4 && f 5 && f 6 && f 7 && f 8 && f 9 && f 10 && f 11

lemma allFin12_spec {f : Fin 12 → Bool} (h : allFin12 f = true) (i : Fin 12) : f i = true := by
  fin_cases i <;> simp_all [allFin12]

def anyFin12 (f : Fin 12 → Bool) : Bool :=
  f 0 || f 1 || f 2 || f 3 || f 4 || f 5 || f 6 || f 7 || f 8 || f 9 || f 10 || f 11

lemma anyFin12_spec {f : Fin 12 → Bool} (h : anyFin12 f = true) : ∃ i : Fin 12, f i = true := by
  by_contra hc
  push Not at hc
  simp [anyFin12, hc] at h

def allBool3 (f : Bool → Bool → Bool → Bool) : Bool :=
  (f false false false && f false false true && f false true false && f false true true) &&
  (f true false false && f true false true && f true true false && f true true true)

lemma allBool3_spec {f : Bool → Bool → Bool → Bool} (h : allBool3 f = true) (a b c : Bool) :
    f a b c = true := by
  cases a <;> cases b <;> cases c <;> simp_all [allBool3]

def checkTriple (i1 i2 i3 : Fin 12) : Bool :=
  if !(Nat.blt i1.1 i2.1 && Nat.blt i2.1 i3.1) then true
  else
    let d1 : Fin 3 → ℤ := fun j => vInt i2 j - vInt i1 j
    let d2 : Fin 3 → ℤ := fun j => vInt i3 j - vInt i1 j
    let n := crossInt d1 d2
    let isZero := (n 0 == 0) && (n 1 == 0) && (n 2 == 0)
    let maxPos := allFin12 fun i => decide (dotInt (vInt i) n ≤ dotInt (vInt i1) n)
    let maxNeg := allFin12 fun i => decide (dotInt (vInt i1) n ≤ dotInt (vInt i) n)
    let eqSq := (n 0 ^ 2 == n 1 ^ 2) && (n 0 ^ 2 == n 2 ^ 2)
    isZero || (!maxPos && !maxNeg) || eqSq

lemma triples_ok_bool :
    (allFin12 fun i1 => allFin12 fun i2 => allFin12 fun i3 => checkTriple i1 i2 i3) = true := by
  decide

lemma triples_ok (i1 i2 i3 : Fin 12) : checkTriple i1 i2 i3 = true :=
  allFin12_spec (allFin12_spec (allFin12_spec triples_ok_bool i1) i2) i3

lemma classify_faceNormal {u : E3} (hu : IsFaceNormal P₀ u) :
    ∃ s : Fin 3 → ℝ, IsSignVec s ∧ u = uOf s := by
  rcases Finset.exists_max_image (Finset.univ : Finset (Fin 12)) (fun i => ⟪v i, u⟫)
    ⟨0, Finset.mem_univ 0⟩ with ⟨i₀, _, hi₀⟩
  have hmaxP : ∀ y ∈ P₀, ⟪y, u⟫ ≤ ⟪v i₀, u⟫ := by
    have hS : ∀ x ∈ (S : Set E3), ⟪x, u⟫ ≤ ⟪v i₀, u⟫ := by
      rintro x hx
      rw [Finset.mem_coe, S, Finset.mem_image] at hx
      rcases hx with ⟨i, _, rfl⟩
      exact hi₀ i (Finset.mem_univ i)
    have hconv : Convex ℝ {x : E3 | ⟪x, u⟫ ≤ ⟪v i₀, u⟫} := by
      intro x hx y hy a b ha hb hab
      change ⟪x, u⟫ ≤ ⟪v i₀, u⟫ at hx
      change ⟪y, u⟫ ≤ ⟪v i₀, u⟫ at hy
      change ⟪a • x + b • y, u⟫ ≤ ⟪v i₀, u⟫
      rw [inner_add_left, inner_smul_left, inner_smul_left]
      simp only [RCLike.conj_to_real]
      rw [← one_mul ⟪v i₀, u⟫, ← hab, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    exact convexHull_min hS hconv
  let Su : Finset (Fin 12) := Finset.univ.filter (fun i => ⟪v i, u⟫ = ⟪v i₀, u⟫)
  have hi₀Su : i₀ ∈ Su := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, rfl⟩
  have hfaceSub : face P₀ u ⊆ convexHull ℝ (Su.image v : Set E3) := by
    intro x hx
    have hxP : x ∈ P₀ := hx.1
    have hxEq : ⟪x, u⟫ = ⟪v i₀, u⟫ := le_antisymm (hmaxP x hxP) (hx.2 (v i₀) (v_mem_P₀ i₀))
    rw [P₀, mem_convexHull_iff_exists_fintype] at hxP
    rcases hxP with ⟨ι, _, w, z, hw0, hw1, hzS, rfl⟩
    have hsum0 : ∑ k : ι, w k * (⟪v i₀, u⟫ - ⟪z k, u⟫) = 0 := by
      have : ∑ k : ι, w k * (⟪v i₀, u⟫ - ⟪z k, u⟫) =
          (∑ k : ι, w k) * ⟪v i₀, u⟫ - ⟪∑ k : ι, w k • z k, u⟫ := by
        simp [sum_inner, inner_smul_left, Finset.sum_sub_distrib, Finset.sum_mul, mul_sub]
      rw [this, hw1, one_mul, hxEq, sub_self]
    have hnonneg : ∀ k ∈ Finset.univ, 0 ≤ w k * (⟪v i₀, u⟫ - ⟪z k, u⟫) := by
      intro k _
      have hle := hmaxP (z k) (subset_convexHull ℝ (S : Set E3) (hzS k))
      exact mul_nonneg (hw0 k) (sub_nonneg.mpr hle)
    let z' : ι → E3 := fun k => if w k = 0 then v i₀ else z k
    have hz'mem : ∀ k : ι, z' k ∈ (Su.image v : Set E3) := by
      intro k
      dsimp [z']
      split_ifs with hwk
      · exact Finset.mem_coe.mpr (Finset.mem_image_of_mem v hi₀Su)
      · have hk0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 k (Finset.mem_univ k)
        have hzkEq : ⟪z k, u⟫ = ⟪v i₀, u⟫ := by
          rcases mul_eq_zero.mp hk0 with h | h
          · exact absurd h hwk
          · linarith
        have hzkS := hzS k
        rw [Finset.mem_coe, S, Finset.mem_image] at hzkS
        rcases hzkS with ⟨j, _, hj_eq⟩
        rw [← hj_eq] at hzkEq
        rw [← hj_eq]
        exact Finset.mem_coe.mpr (Finset.mem_image_of_mem v (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hzkEq⟩))
    have hsum' : ∑ k : ι, w k • z' k = ∑ k : ι, w k • z k := by
      apply Finset.sum_congr rfl
      intro k _
      dsimp [z']
      split_ifs with hwk <;> simp [hwk]
    rw [← hsum']
    exact (convex_convexHull ℝ (Su.image v : Set E3)).sum_mem (fun k _ => hw0 k) hw1
      (fun k _ => subset_convexHull ℝ (Su.image v : Set E3) (hz'mem k))
  have hnc : ¬ Collinear ℝ (Su.image v : Set E3) := by
    intro hcol
    exact hu.2 ((collinear_convexHull hcol).subset hfaceSub)
  rcases exists_noncollinear_triple hnc with ⟨i₁, hi₁, i₂, hi₂, i₃, hi₃, h12, h23, htri⟩
  have heq1 : ⟪v i₁, u⟫ = ⟪v i₀, u⟫ := (Finset.mem_filter.mp hi₁).2
  have heq2 : ⟪v i₂, u⟫ = ⟪v i₀, u⟫ := (Finset.mem_filter.mp hi₂).2
  have heq3 : ⟪v i₃, u⟫ = ⟪v i₀, u⟫ := (Finset.mem_filter.mp hi₃).2
  let d1Int : Fin 3 → ℤ := fun j => vInt i₂ j - vInt i₁ j
  let d2Int : Fin 3 → ℤ := fun j => vInt i₃ j - vInt i₁ j
  let nInt : Fin 3 → ℤ := crossInt d1Int d2Int
  let n : E3 := cross (v i₂ - v i₁) (v i₃ - v i₁)
  have hn_coord : ∀ j : Fin 3, n j = (nInt j : ℝ) := by
    intro j
    have hc := cross_apply (v i₂ - v i₁) (v i₃ - v i₁)
    fin_cases j
    · change n.ofLp 0 = _; rw [hc.1]; simp [nInt, crossInt, d1Int, d2Int, v]
    · change n.ofLp 1 = _; rw [hc.2.1]; simp [nInt, crossInt, d1Int, d2Int, v]
    · change n.ofLp 2 = _; rw [hc.2.2]; simp [nInt, crossInt, d1Int, d2Int, v]
  have hn_ne : n ≠ 0 := by
    intro hn0
    apply htri
    have ha_ne : v i₂ - v i₁ ≠ 0 := by
      intro h0
      apply htri
      have he : v i₂ = v i₁ := sub_eq_zero.mp h0
      rw [show ({v i₁, v i₂, v i₃} : Set E3) = {v i₁, v i₃} by ext; simp [he]]
      exact collinear_pair ℝ (v i₁) (v i₃)
    have hpar := parallel_of_cross_eq_zero ha_ne hn0
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨v i₁, v i₂ - v i₁, ?_⟩
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · refine ⟨⟪v i₂ - v i₁, v i₃ - v i₁⟫ / ‖v i₂ - v i₁‖ ^ 2, ?_⟩
      rw [vadd_eq_add, ← hpar]
      abel
  have ha_orth : ⟪v i₂ - v i₁, u⟫ = 0 := by rw [inner_sub_left]; linarith
  have hb_orth : ⟪v i₃ - v i₁, u⟫ = 0 := by rw [inner_sub_left]; linarith
  have hcross_nu : cross n u = 0 := by
    dsimp [n]
    rw [bac_cab, ha_orth, hb_orth, zero_smul, zero_smul, sub_self]
  have hu_eq : u = (⟪n, u⟫ / ‖n‖ ^ 2) • n := parallel_of_cross_eq_zero hn_ne hcross_nu
  set c : ℝ := ⟪n, u⟫ / ‖n‖ ^ 2
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hu0 : u = 0 := by rw [hu_eq, hc0, zero_smul]
    have h1 : ‖u‖ = 1 := hu.1
    rw [hu0, norm_zero] at h1
    norm_num at h1
  have hinner_n : ∀ i : Fin 12, ⟪v i, n⟫ = (dotInt (vInt i) nInt : ℝ) := by
    intro i
    rw [inner_e3, hn_coord 0, hn_coord 1, hn_coord 2]
    simp [v, dotInt]
  have hnInt_ne : ¬((nInt 0 == 0) && (nInt 1 == 0) && (nInt 2 == 0)) := by
    intro h0
    apply hn_ne
    apply e3_ext <;> rw [hn_coord] <;> simp_all
  have hmax_or : (∀ i : Fin 12, dotInt (vInt i) nInt ≤ dotInt (vInt i₁) nInt) ∨
      (∀ i : Fin 12, dotInt (vInt i₁) nInt ≤ dotInt (vInt i) nInt) := by
    have hle : ∀ i : Fin 12, c * (dotInt (vInt i) nInt : ℝ) ≤ c * (dotInt (vInt i₁) nInt : ℝ) := by
      intro i
      rw [← hinner_n i, ← hinner_n i₁]
      have h1 : ⟪v i, u⟫ ≤ ⟪v i₁, u⟫ := by linarith [hi₀ i (Finset.mem_univ i)]
      rwa [hu_eq, inner_smul_right, inner_smul_right] at h1
    rcases lt_or_gt_of_ne hc_ne with hcneg | hcpos
    · right
      intro i
      have : (dotInt (vInt i₁) nInt : ℝ) ≤ (dotInt (vInt i) nInt : ℝ) := by nlinarith [hle i]
      exact_mod_cast this
    · left
      intro i
      have : (dotInt (vInt i) nInt : ℝ) ≤ (dotInt (vInt i₁) nInt : ℝ) := by nlinarith [hle i]
      exact_mod_cast this
  have hchk := triples_ok i₁ i₂ i₃
  have hb12 : Nat.blt i₁.1 i₂.1 = true := by simpa [Nat.blt_eq] using h12
  have hb23 : Nat.blt i₂.1 i₃.1 = true := by simpa [Nat.blt_eq] using h23
  dsimp [checkTriple] at hchk
  simp only [hb12, hb23, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  change (((nInt 0 == 0) && (nInt 1 == 0) && (nInt 2 == 0)) ||
    (!(allFin12 fun i => decide (dotInt (vInt i) nInt ≤ dotInt (vInt i₁) nInt)) &&
     !(allFin12 fun i => decide (dotInt (vInt i₁) nInt ≤ dotInt (vInt i) nInt))) ||
    ((nInt 0 ^ 2 == nInt 1 ^ 2) && (nInt 0 ^ 2 == nInt 2 ^ 2))) = true at hchk
  have heqSq : nInt 0 ^ 2 = nInt 1 ^ 2 ∧ nInt 0 ^ 2 = nInt 2 ^ 2 := by
    have hzF : ((nInt 0 == 0) && (nInt 1 == 0) && (nInt 2 == 0)) = false :=
      Bool.eq_false_iff.mpr hnInt_ne
    simp only [hzF, Bool.false_or] at hchk
    rcases Bool.or_eq_true_iff.mp hchk with hmid | heq
    · exfalso
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmid
      rcases hmax_or with hpos | hneg
      · have hp : (allFin12 fun i => decide (dotInt (vInt i) nInt ≤ dotInt (vInt i₁) nInt)) = true := by
          by_contra hc
          have hne : ∃ i : Fin 12, decide (dotInt (vInt i) nInt ≤ dotInt (vInt i₁) nInt) = false := by
            by_contra hall; push Not at hall
            exact hc (by simp [allFin12, hall])
          rcases hne with ⟨i, hi⟩
          exact absurd (decide_eq_true (hpos i)) (by simp [hi])
        exact absurd hp (by simp [hmid.1])
      · have hn : (allFin12 fun i => decide (dotInt (vInt i₁) nInt ≤ dotInt (vInt i) nInt)) = true := by
          by_contra hc
          have hne : ∃ i : Fin 12, decide (dotInt (vInt i₁) nInt ≤ dotInt (vInt i) nInt) = false := by
            by_contra hall; push Not at hall
            exact hc (by simp [allFin12, hall])
          rcases hne with ⟨i, hi⟩
          exact absurd (decide_eq_true (hneg i)) (by simp [hi])
        exact absurd hn (by simp [hmid.2])
    · simpa [Bool.and_eq_true, beq_iff_eq] using heq
  have hn0_ne : nInt 0 ≠ 0 := by
    intro h0
    apply hnInt_ne
    have h1 : nInt 1 = 0 := by nlinarith [heqSq.1]
    have h2 : nInt 2 = 0 := by nlinarith [heqSq.2]
    simp [h0, h1, h2]
  have hn_norm : ‖n‖ = Real.sqrt 3 * |(nInt 0 : ℝ)| := by
    have hsq : ‖n‖ ^ 2 = (Real.sqrt 3 * |(nInt 0 : ℝ)|) ^ 2 := by
      rw [norm_sq_e3, hn_coord 0, hn_coord 1, hn_coord 2, mul_pow, Real.sq_sqrt (by norm_num), sq_abs]
      have h1 : (nInt 1 : ℝ) ^ 2 = (nInt 0 : ℝ) ^ 2 := by exact_mod_cast heqSq.1.symm
      have h2 : (nInt 2 : ℝ) ^ 2 = (nInt 0 : ℝ) ^ 2 := by exact_mod_cast heqSq.2.symm
      linarith
    have hpos1 : 0 ≤ ‖n‖ := norm_nonneg n
    have hpos2 : 0 ≤ Real.sqrt 3 * |(nInt 0 : ℝ)| := by positivity
    nlinarith
  have hc_abs : |c| = 1 / (Real.sqrt 3 * |(nInt 0 : ℝ)|) := by
    have h1 : ‖u‖ = 1 := hu.1
    rw [hu_eq, norm_smul, Real.norm_eq_abs, hn_norm] at h1
    have hpos : Real.sqrt 3 * |(nInt 0 : ℝ)| ≠ 0 := by
      have : (nInt 0 : ℝ) ≠ 0 := by exact_mod_cast hn0_ne
      positivity
    exact eq_div_of_mul_eq hpos h1
  let sgnc : ℝ := if 0 < c then 1 else -1
  let s : Fin 3 → ℝ := fun j => sgnc * (if 0 < nInt j then 1 else -1)
  refine ⟨s, ?_, ?_⟩
  · intro j
    dsimp [s, sgnc]
    split_ifs <;> simp
  · have hj : ∀ j : Fin 3, u j = s j / Real.sqrt 3 := by
      intro j
      have hsqj : (nInt j : ℝ) ^ 2 = (nInt 0 : ℝ) ^ 2 := by
        fin_cases j
        · rfl
        · exact_mod_cast heqSq.1.symm
        · exact_mod_cast heqSq.2.symm
      have habsj : |(nInt j : ℝ)| = |(nInt 0 : ℝ)| := by
        rw [← sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs, hsqj]
      have hnj_ne : (nInt j : ℝ) ≠ 0 := by
        intro h0
        rw [h0, zero_pow two_ne_zero] at hsqj
        exact hn0_ne (by exact_mod_cast sq_eq_zero_iff.mp hsqj.symm)
      have h_eq : c * (nInt j : ℝ) = s j / Real.sqrt 3 := by
        have hc_val : c = sgnc * |c| := by
          dsimp [sgnc]
          rcases lt_or_gt_of_ne hc_ne with h | h
          · simp [not_lt.mpr h.le, abs_of_neg h]
          · simp [h, abs_of_pos h]
        have hnj_val : (nInt j : ℝ) = (if 0 < nInt j then (1 : ℝ) else -1) * |(nInt j : ℝ)| := by
          by_cases h : 0 < nInt j
          · have h' : (0 : ℝ) < (nInt j : ℝ) := by exact_mod_cast h
            simp [h, abs_of_pos h']
          · have h' : (nInt j : ℝ) < 0 := lt_of_le_of_ne (by exact_mod_cast not_lt.mp h) hnj_ne
            simp [h, abs_of_neg h']
        rw [hc_val, hnj_val, hc_abs, habsj]
        have hm : |(nInt 0 : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast hn0_ne)
        have hsq3 : Real.sqrt 3 ≠ 0 := by positivity
        dsimp [s]
        field_simp
      calc u j = (c • n) j := by rw [hu_eq]
        _ = c * n j := rfl
        _ = c * (nInt j : ℝ) := by rw [hn_coord j]
        _ = s j / Real.sqrt 3 := h_eq
    exact e3_ext (hj 0) (hj 1) (hj 2)

-- Part 4: Rotation invariance and twist cen (2π/3) P₀ = P₀
lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  ring

lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]

noncomputable def gMap (s : Fin 3 → ℝ) (x : E3) : E3 :=
  rotAxis (uOf s) (2 * Real.pi / 3) x

lemma gMap_coords {s : Fin 3 → ℝ} (hs : IsSignVec s) (x : E3) :
    (s 0 * s 1 * s 2 = 1 →
      gMap s x = WithLp.toLp 2 ![s 0 * s 2 * x 2, s 1 * s 0 * x 0, s 2 * s 1 * x 1]) ∧
    (s 0 * s 1 * s 2 = -1 →
      gMap s x = WithLp.toLp 2 ![s 0 * s 1 * x 1, s 1 * s 2 * x 2, s 2 * s 0 * x 0]) := by
  have hsqrt : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt_ne : Real.sqrt 3 ≠ 0 := by positivity
  have hcos := cos_two_pi_div_three
  have hsin := sin_two_pi_div_three
  constructor
  · intro hp
    apply e3_ext <;>
      (simp [gMap, rotAxis, hcos, hsin, cross_apply, inner_e3, uOf];
       field_simp [hsqrt_ne]; simp only [hsqrt];
       rcases hs 0 with h0 | h0 <;> rcases hs 1 with h1 | h1 <;> rcases hs 2 with h2 | h2 <;>
         ((try rw [h0, h1, h2] at hp);
          first | (norm_num at hp; done) | (simp [h0, h1, h2]; ring)))
  · intro hp
    apply e3_ext <;>
      (simp [gMap, rotAxis, hcos, hsin, cross_apply, inner_e3, uOf];
       field_simp [hsqrt_ne]; simp only [hsqrt];
       rcases hs 0 with h0 | h0 <;> rcases hs 1 with h1 | h1 <;> rcases hs 2 with h2 | h2 <;>
         ((try rw [h0, h1, h2] at hp);
          first | (norm_num at hp; done) | (simp [h0, h1, h2]; ring)))

lemma isSignVec_prod {s : Fin 3 → ℝ} (hs : IsSignVec s) :
    s 0 * s 1 * s 2 = 1 ∨ s 0 * s 1 * s 2 = -1 := by
  rcases hs 0 with h0 | h0 <;> rcases hs 1 with h1 | h1 <;> rcases hs 2 with h2 | h2 <;>
    simp [h0, h1, h2]

lemma gMap_sub (s : Fin 3 → ℝ) (x y : E3) : gMap s (x - y) = gMap s x - gMap s y := by
  apply e3_ext <;> simp [gMap, rotAxis, cross_apply, inner_e3] <;> ring

lemma gMap_smul (s : Fin 3 → ℝ) (a : ℝ) (x : E3) : gMap s (a • x) = a • gMap s x := by
  apply e3_ext <;> simp [gMap, rotAxis, cross_apply, inner_e3] <;> ring

lemma gMap_add (s : Fin 3 → ℝ) (x y : E3) : gMap s (x + y) = gMap s x + gMap s y := by
  apply e3_ext <;> simp [gMap, rotAxis, cross_apply, inner_e3] <;> ring

lemma gMap_isometry {s : Fin 3 → ℝ} (hs : IsSignVec s) : Isometry (gMap s) := by
  refine Isometry.of_dist_eq fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, ← gMap_sub]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_e3, norm_sq_e3]
  have hs0 := isSignVec_sq hs 0
  have hs1 := isSignVec_sq hs 1
  have hs2 := isSignVec_sq hs 2
  rcases isSignVec_prod hs with hp | hp
  · rw [(gMap_coords hs _).1 hp]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    calc (s 0 * s 2 * (x - y) 2) ^ 2 + (s 1 * s 0 * (x - y) 0) ^ 2 + (s 2 * s 1 * (x - y) 1) ^ 2
        = s 0 ^ 2 * s 2 ^ 2 * (x - y) 2 ^ 2 + s 1 ^ 2 * s 0 ^ 2 * (x - y) 0 ^ 2 +
          s 2 ^ 2 * s 1 ^ 2 * (x - y) 1 ^ 2 := by ring
      _ = (x - y) 0 ^ 2 + (x - y) 1 ^ 2 + (x - y) 2 ^ 2 := by rw [hs0, hs1, hs2]; ring
  · rw [(gMap_coords hs _).2 hp]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    calc (s 0 * s 1 * (x - y) 1) ^ 2 + (s 1 * s 2 * (x - y) 2) ^ 2 + (s 2 * s 0 * (x - y) 0) ^ 2
        = s 0 ^ 2 * s 1 ^ 2 * (x - y) 1 ^ 2 + s 1 ^ 2 * s 2 ^ 2 * (x - y) 2 ^ 2 +
          s 2 ^ 2 * s 0 ^ 2 * (x - y) 0 ^ 2 := by ring
      _ = (x - y) 0 ^ 2 + (x - y) 1 ^ 2 + (x - y) 2 ^ 2 := by rw [hs0, hs1, hs2]; ring

lemma gMap_cube {s : Fin 3 → ℝ} (hs : IsSignVec s) (x : E3) :
    gMap s (gMap s (gMap s x)) = x := by
  have hs0 := isSignVec_sq hs 0
  have hs1 := isSignVec_sq hs 1
  have hs2 := isSignVec_sq hs 2
  rcases isSignVec_prod hs with hp | hp
  · have h (y : E3) := (gMap_coords hs y).1 hp
    rw [h x, h _, h _]
    apply e3_ext <;> simp <;>
      rcases hs 0 with h0 | h0 <;> rcases hs 1 with h1 | h1 <;> rcases hs 2 with h2 | h2 <;> simp [h0, h1, h2]
  · have h (y : E3) := (gMap_coords hs y).2 hp
    rw [h x, h _, h _]
    apply e3_ext <;> simp <;>
      rcases hs 0 with h0 | h0 <;> rcases hs 1 with h1 | h1 <;> rcases hs 2 with h2 | h2 <;> simp [h0, h1, h2]

def gBool (b0 b1 b2 : Bool) (x : Fin 3 → ℤ) : Fin 3 → ℤ :=
  let s0 : ℤ := if b0 then 1 else -1
  let s1 : ℤ := if b1 then 1 else -1
  let s2 : ℤ := if b2 then 1 else -1
  if s0 * s1 * s2 == 1 then
    ![s0 * s2 * x 2, s1 * s0 * x 0, s2 * s1 * x 1]
  else
    ![s0 * s1 * x 1, s1 * s2 * x 2, s2 * s0 * x 0]

lemma gBool_mem_S_bool :
    allBool3 (fun b0 b1 b2 => allFin12 (fun i => anyFin12 (fun j => decide (gBool b0 b1 b2 (vInt i) = vInt j)))) = true := by
  decide

lemma gBool_mem_S (b0 b1 b2 : Bool) (i : Fin 12) :
    ∃ j : Fin 12, gBool b0 b1 b2 (vInt i) = vInt j := by
  have h := anyFin12_spec (allFin12_spec (allBool3_spec gBool_mem_S_bool b0 b1 b2) i)
  rcases h with ⟨j, hj⟩
  exact ⟨j, decide_eq_true_eq.mp hj⟩

lemma gMap_mem_S {s : Fin 3 → ℝ} (hs : IsSignVec s) {x : E3} (hx : x ∈ S) :
    gMap s x ∈ S := by
  rw [S, Finset.mem_image] at hx ⊢
  rcases hx with ⟨i, _, rfl⟩
  let b0 := decide (s 0 = 1)
  let b1 := decide (s 1 = 1)
  let b2 := decide (s 2 = 1)
  have hs0 : s 0 = ((if b0 then (1 : ℤ) else -1) : ℤ) := by rcases hs 0 with h | h <;> simp [b0, h]
  have hs1 : s 1 = ((if b1 then (1 : ℤ) else -1) : ℤ) := by rcases hs 1 with h | h <;> simp [b1, h]
  have hs2 : s 2 = ((if b2 then (1 : ℤ) else -1) : ℤ) := by rcases hs 2 with h | h <;> simp [b2, h]
  rcases gBool_mem_S b0 b1 b2 i with ⟨j, hj⟩
  refine ⟨j, Finset.mem_univ j, ?_⟩
  rcases isSignVec_prod hs with hp | hp
  · have hprod : (if b0 then (1 : ℤ) else -1) * (if b1 then 1 else -1) * (if b2 then 1 else -1) = 1 := by
      have : (((if b0 then (1 : ℤ) else -1) : ℤ) : ℝ) * ((if b1 then (1 : ℤ) else -1) : ℤ) * ((if b2 then (1 : ℤ) else -1) : ℤ) = (1 : ℤ) := by
        rw [← hs0, ← hs1, ← hs2, hp]; norm_num
      exact_mod_cast this
    simp only [gBool] at hj
    rw [hprod] at hj
    simp only [beq_self_eq_true, ↓reduceIte] at hj
    rw [(gMap_coords hs _).1 hp]
    apply e3_ext
    · have hc := congr_fun hj 0; cases b0 <;> cases b2 <;> simp at hc <;> simp [v, hs0, hs2] <;> exact_mod_cast hc.symm
    · have hc := congr_fun hj 1; cases b1 <;> cases b0 <;> simp at hc <;> simp [v, hs1, hs0] <;> exact_mod_cast hc.symm
    · have hc := congr_fun hj 2; cases b2 <;> cases b1 <;> simp at hc <;> simp [v, hs2, hs1] <;> exact_mod_cast hc.symm
  · have hprod : (if b0 then (1 : ℤ) else -1) * (if b1 then 1 else -1) * (if b2 then 1 else -1) = -1 := by
      have : (((if b0 then (1 : ℤ) else -1) : ℤ) : ℝ) * ((if b1 then (1 : ℤ) else -1) : ℤ) * ((if b2 then (1 : ℤ) else -1) : ℤ) = (-1 : ℤ) := by
        rw [← hs0, ← hs1, ← hs2, hp]; norm_num
      exact_mod_cast this
    simp only [gBool] at hj
    rw [hprod] at hj
    have hfalse : (((-1 : ℤ) == 1) = true) = False := by decide
    simp only [hfalse, ↓reduceIte] at hj
    rw [(gMap_coords hs _).2 hp]
    apply e3_ext
    · have hc := congr_fun hj 0; cases b0 <;> cases b1 <;> simp at hc <;> simp [v, hs0, hs1] <;> exact_mod_cast hc.symm
    · have hc := congr_fun hj 1; cases b1 <;> cases b2 <;> simp at hc <;> simp [v, hs1, hs2] <;> exact_mod_cast hc.symm
    · have hc := congr_fun hj 2; cases b2 <;> cases b0 <;> simp at hc <;> simp [v, hs2, hs0] <;> exact_mod_cast hc.symm

lemma gMap_mem_P₀ {s : Fin 3 → ℝ} (hs : IsSignVec s) {x : E3} (hx : x ∈ P₀) :
    gMap s x ∈ P₀ := by
  classical
  rw [P₀, mem_convexHull_iff_exists_fintype] at hx
  rcases hx with ⟨ι, _, w, z, hw0, hw1, hzS, rfl⟩
  have h0 : gMap s 0 = 0 := by apply e3_ext <;> simp [gMap, rotAxis, cross_apply]
  have hsum : ∀ (t : Finset ι), gMap s (∑ k ∈ t, w k • z k) = ∑ k ∈ t, w k • gMap s (z k) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp [h0]
    | @insert a t' ha ih =>
      rw [Finset.sum_insert ha, gMap_add, gMap_smul, ih, Finset.sum_insert ha]
  rw [hsum Finset.univ]
  exact (convex_convexHull ℝ (S : Set E3)).sum_mem (fun k _ => hw0 k) hw1
    (fun k _ => subset_convexHull ℝ (S : Set E3) (gMap_mem_S hs (hzS k)))

lemma gMap_uOf {s : Fin 3 → ℝ} (hs : IsSignVec s) : gMap s (uOf s) = uOf s := by
  have hs0 := isSignVec_sq hs 0
  have hs1 := isSignVec_sq hs 1
  have hs2 := isSignVec_sq hs 2
  rcases isSignVec_prod hs with hp | hp
  · rw [(gMap_coords hs _).1 hp]
    apply e3_ext <;> simp [uOf]
    · rw [mul_div_assoc', mul_assoc, ← sq, hs2, mul_one]
    · rw [mul_div_assoc', mul_assoc, ← sq, hs0, mul_one]
    · rw [mul_div_assoc', mul_assoc, ← sq, hs1, mul_one]
  · rw [(gMap_coords hs _).2 hp]
    apply e3_ext <;> simp [uOf]
    · rw [mul_div_assoc', mul_assoc, ← sq, hs1, mul_one]
    · rw [mul_div_assoc', mul_assoc, ← sq, hs2, mul_one]
    · rw [mul_div_assoc', mul_assoc, ← sq, hs0, mul_one]

lemma gMap_inner {s : Fin 3 → ℝ} (hs : IsSignVec s) (x y : E3) :
    ⟪gMap s x, gMap s y⟫ = ⟪x, y⟫ := by
  have hs0 := isSignVec_sq hs 0
  have hs1 := isSignVec_sq hs 1
  have hs2 := isSignVec_sq hs 2
  rcases isSignVec_prod hs with hp | hp
  · rw [(gMap_coords hs x).1 hp, (gMap_coords hs y).1 hp, inner_e3, inner_e3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    calc s 0 * s 2 * x 2 * (s 0 * s 2 * y 2) + s 1 * s 0 * x 0 * (s 1 * s 0 * y 0) +
          s 2 * s 1 * x 1 * (s 2 * s 1 * y 1)
        = s 0 ^ 2 * s 2 ^ 2 * (x 2 * y 2) + s 1 ^ 2 * s 0 ^ 2 * (x 0 * y 0) +
          s 2 ^ 2 * s 1 ^ 2 * (x 1 * y 1) := by ring
      _ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by rw [hs0, hs1, hs2]; ring
  · rw [(gMap_coords hs x).2 hp, (gMap_coords hs y).2 hp, inner_e3, inner_e3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    calc s 0 * s 1 * x 1 * (s 0 * s 1 * y 1) + s 1 * s 2 * x 2 * (s 1 * s 2 * y 2) +
          s 2 * s 0 * x 0 * (s 2 * s 0 * y 0)
        = s 0 ^ 2 * s 1 ^ 2 * (x 1 * y 1) + s 1 ^ 2 * s 2 ^ 2 * (x 2 * y 2) +
          s 2 ^ 2 * s 0 ^ 2 * (x 0 * y 0) := by ring
      _ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by rw [hs0, hs1, hs2]; ring

lemma gMap_face_eq {s : Fin 3 → ℝ} (hs : IsSignVec s) :
    gMap s '' face P₀ (uOf s) = face P₀ (uOf s) := by
  have hmem : ∀ {x : E3}, x ∈ face P₀ (uOf s) → gMap s x ∈ face P₀ (uOf s) := by
    intro x hx
    refine ⟨gMap_mem_P₀ hs hx.1, fun y hy => ?_⟩
    have hy2 : gMap s (gMap s y) ∈ P₀ := gMap_mem_P₀ hs (gMap_mem_P₀ hs hy)
    have h2 := hx.2 (gMap s (gMap s y)) hy2
    have h3 : ⟪gMap s (gMap s y), uOf s⟫ = ⟪gMap s (gMap s (gMap s y)), gMap s (uOf s)⟫ :=
      (gMap_inner hs _ _).symm
    rw [gMap_cube hs y, gMap_uOf hs] at h3
    calc ⟪y, uOf s⟫ = ⟪gMap s (gMap s y), uOf s⟫ := h3.symm
      _ ≤ ⟪x, uOf s⟫ := h2
      _ = ⟪gMap s x, gMap s (uOf s)⟫ := (gMap_inner hs x (uOf s)).symm
      _ = ⟪gMap s x, uOf s⟫ := by rw [gMap_uOf hs]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hmem hx
  · intro hy
    refine ⟨gMap s (gMap s y), hmem (hmem hy), gMap_cube hs y⟩

lemma rotAbout_eq_gMap {s : Fin 3 → ℝ} (_hs : IsSignVec s) (c : E3) (hc : gMap s c = c) (x : E3) :
    rotAbout c (uOf s) (2 * Real.pi / 3) x = gMap s x := by
  rw [rotAbout]
  change c + gMap s (x - c) = gMap s x
  rw [gMap_sub, hc]
  abel

-- All 12 vertices lie in one of the 4 triangle faces
def triCheckBool (b0 b1 b2 : Bool) : Bool :=
  let s0 : ℤ := if b0 then 1 else -1
  let s1 : ℤ := if b1 then 1 else -1
  let s2 : ℤ := if b2 then 1 else -1
  if s0 * s1 * s2 == 1 then
    (allFin12 fun i => decide (dotInt ![s0, s1, s2] (vInt i) ≤ 5)) &&
    (anyFin12 fun i => decide (vInt i = ![3 * s0, s1, s2])) &&
    (anyFin12 fun i => decide (vInt i = ![s0, 3 * s1, s2])) &&
    (anyFin12 fun i => decide (vInt i = ![s0, s1, 3 * s2]))
  else true

lemma tri_check_bool : allBool3 triCheckBool = true := by
  decide

lemma tri_check_decide (b0 b1 b2 : Bool) : triCheckBool b0 b1 b2 = true :=
  allBool3_spec tri_check_bool b0 b1 b2

lemma vert_cover_bool :
    allFin12 (fun i => anyFin12 (fun k =>
      let b0 := decide (k.1 % 2 = 0)
      let b1 := decide ((k.1 / 2) % 2 = 0)
      let b2 := decide ((k.1 / 4) % 2 = 0)
      let s0 : ℤ := if b0 then 1 else -1
      let s1 : ℤ := if b1 then 1 else -1
      let s2 : ℤ := if b2 then 1 else -1
      (s0 * s1 * s2 == 1) && (dotInt ![s0, s1, s2] (vInt i) == 5))) = true := by
  decide

lemma vert_cover_decide (i : Fin 12) : ∃ b0 b1 b2 : Bool,
      let s0 : ℤ := if b0 then 1 else -1
      let s1 : ℤ := if b1 then 1 else -1
      let s2 : ℤ := if b2 then 1 else -1
      s0 * s1 * s2 = 1 ∧ dotInt ![s0, s1, s2] (vInt i) = 5 := by
  rcases anyFin12_spec (allFin12_spec vert_cover_bool i) with ⟨k, hk⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hk
  exact ⟨decide (k.1 % 2 = 0), decide ((k.1 / 2) % 2 = 0), decide ((k.1 / 4) % 2 = 0), hk.1, hk.2⟩

lemma tri_face_normal (b0 b1 b2 : Bool)
    (hp : (if b0 then (1 : ℤ) else -1) * (if b1 then 1 else -1) * (if b2 then 1 else -1) = 1) :
    let s : Fin 3 → ℝ := fun j => match j with
      | 0 => if b0 then 1 else -1
      | 1 => if b1 then 1 else -1
      | 2 => if b2 then 1 else -1
    IsFaceNormal P₀ (uOf s) ∧
    ∀ i : Fin 12, dotInt ![if b0 then 1 else -1, if b1 then 1 else -1, if b2 then 1 else -1] (vInt i) = 5 →
      v i ∈ face P₀ (uOf s) := by
  intro s
  have hs : IsSignVec s := by
    intro j; fin_cases j <;> dsimp [s] <;> split_ifs <;> simp
  have hchk := tri_check_decide b0 b1 b2
  have hbeq : ((if b0 then (1 : ℤ) else -1) * (if b1 then 1 else -1) * (if b2 then 1 else -1) == 1) = true :=
    beq_iff_eq.mpr hp
  dsimp [triCheckBool] at hchk
  simp only [hbeq, ↓reduceIte, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hmax_b, h0_b⟩, h1_b⟩, h2_b⟩
  have hmax : ∀ i : Fin 12, dotInt ![if b0 then 1 else -1, if b1 then 1 else -1, if b2 then 1 else -1] (vInt i) ≤ 5 :=
    fun i => decide_eq_true_eq.mp (allFin12_spec hmax_b i)
  rcases anyFin12_spec h0_b with ⟨i0, hi0_b⟩
  have hi0 : vInt i0 = ![3 * (if b0 then 1 else -1), if b1 then 1 else -1, if b2 then 1 else -1] :=
    decide_eq_true_eq.mp hi0_b
  rcases anyFin12_spec h1_b with ⟨i1, hi1_b⟩
  have hi1 : vInt i1 = ![if b0 then 1 else -1, 3 * (if b1 then 1 else -1), if b2 then 1 else -1] :=
    decide_eq_true_eq.mp hi1_b
  rcases anyFin12_spec h2_b with ⟨i2, hi2_b⟩
  have hi2 : vInt i2 = ![if b0 then 1 else -1, if b1 then 1 else -1, 3 * (if b2 then 1 else -1)] :=
    decide_eq_true_eq.mp hi2_b
  have hinner : ∀ i : Fin 12, ⟪v i, uOf s⟫ =
      (dotInt ![if b0 then 1 else -1, if b1 then 1 else -1, if b2 then 1 else -1] (vInt i) : ℝ) / Real.sqrt 3 := by
    intro i
    rw [inner_e3]
    simp only [v, uOf, s, dotInt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    cases b0 <;> cases b1 <;> cases b2 <;> simp <;> ring
  have hbound : ∀ y ∈ P₀, ⟪y, uOf s⟫ ≤ 5 / Real.sqrt 3 := by
    have hS : ∀ x ∈ (S : Set E3), ⟪x, uOf s⟫ ≤ 5 / Real.sqrt 3 := by
      rintro x hx
      rw [Finset.mem_coe, S, Finset.mem_image] at hx
      rcases hx with ⟨i, _, rfl⟩
      rw [hinner i]
      have hsqrt : (0 : ℝ) < Real.sqrt 3 := by positivity
      have hm : (dotInt ![if b0 then 1 else -1, if b1 then 1 else -1, if b2 then 1 else -1] (vInt i) : ℝ) ≤ 5 := by
        exact_mod_cast hmax i
      exact div_le_div_of_nonneg_right hm hsqrt.le
    have hconv : Convex ℝ {x : E3 | ⟪x, uOf s⟫ ≤ 5 / Real.sqrt 3} := by
      intro x hx y hy a b ha hb hab
      change ⟪x, uOf s⟫ ≤ 5 / Real.sqrt 3 at hx
      change ⟪y, uOf s⟫ ≤ 5 / Real.sqrt 3 at hy
      change ⟪a • x + b • y, uOf s⟫ ≤ 5 / Real.sqrt 3
      rw [inner_add_left, inner_smul_left, inner_smul_left]
      simp only [RCLike.conj_to_real]
      calc a * ⟪x, uOf s⟫ + b * ⟪y, uOf s⟫
          ≤ a * (5 / Real.sqrt 3) + b * (5 / Real.sqrt 3) := by gcongr
        _ = (a + b) * (5 / Real.sqrt 3) := by ring
        _ = 5 / Real.sqrt 3 := by rw [hab, one_mul]
    exact convexHull_min hS hconv
  have hmem : ∀ i : Fin 12,
      dotInt ![if b0 then 1 else -1, if b1 then 1 else -1, if b2 then 1 else -1] (vInt i) = 5 →
      v i ∈ face P₀ (uOf s) := by
    intro i hi
    refine ⟨v_mem_P₀ i, fun y hy => ?_⟩
    rw [hinner i, hi]
    exact hbound y hy
  have hdot0 : dotInt ![if b0 then 1 else -1, if b1 then 1 else -1, if b2 then 1 else -1] (vInt i0) = 5 := by
    rw [hi0]; simp [dotInt]; cases b0 <;> cases b1 <;> cases b2 <;> norm_num
  have hdot1 : dotInt ![if b0 then 1 else -1, if b1 then 1 else -1, if b2 then 1 else -1] (vInt i1) = 5 := by
    rw [hi1]; simp [dotInt]; cases b0 <;> cases b1 <;> cases b2 <;> norm_num
  have hdot2 : dotInt ![if b0 then 1 else -1, if b1 then 1 else -1, if b2 then 1 else -1] (vInt i2) = 5 := by
    rw [hi2]; simp [dotInt]; cases b0 <;> cases b1 <;> cases b2 <;> norm_num
  refine ⟨⟨norm_uOf hs, ?_⟩, hmem⟩
  intro hcol
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  rcases hcol with ⟨p₀, d, hd⟩
  rcases hd (v i0) (hmem i0 hdot0) with ⟨r0, hr0⟩
  rcases hd (v i1) (hmem i1 hdot1) with ⟨r1, hr1⟩
  rcases hd (v i2) (hmem i2 hdot2) with ⟨r2, hr2⟩
  have h10 : v i1 - v i0 = (r1 - r0) • d := by rw [hr1, hr0]; simp [vadd_eq_add, sub_smul]
  have h20 : v i2 - v i0 = (r2 - r0) • d := by rw [hr2, hr0]; simp [vadd_eq_add, sub_smul]
  have c0 := congr_arg (fun x : E3 => x 0) h10
  have c2 := congr_arg (fun x : E3 => x 2) h10
  have d2 := congr_arg (fun x : E3 => x 2) h20
  simp only [PiLp.sub_apply, v, hi0, hi1, hi2, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_two] at c0 c2 d2
  have hc0_ne : (r1 - r0) * d 0 ≠ 0 := by
    rw [← c0]
    cases b0 <;> norm_num
  have hr : r1 - r0 ≠ 0 := fun h => hc0_ne (by rw [h, zero_mul])
  have hc2_eq : (r1 - r0) * d 2 = 0 := by
    rw [← c2]; cases b2 <;> norm_num
  have hd2 : d 2 = 0 := (mul_eq_zero.mp hc2_eq).resolve_left hr
  rw [hd2, mul_zero] at d2
  cases b2 <;> norm_num at d2

lemma twist_eq_P₀ (cen : Set E3 → E3) (hcen : IsCentreRule cen) :
    twist cen (2 * Real.pi / 3) P₀ = P₀ := by
  have hpiece : ∀ u : E3, IsFaceNormal P₀ u →
      rotAbout (cen (face P₀ u)) u (2 * Real.pi / 3) '' face P₀ u = face P₀ u := by
    intro u hu
    rcases classify_faceNormal hu with ⟨s, hs, rfl⟩
    have hfix : gMap s (cen (face P₀ (uOf s))) = cen (face P₀ (uOf s)) :=
      hcen P₀ (uOf s) isConvexPolyhedron_P₀ hu (gMap s) (gMap_isometry hs) (gMap_face_eq hs)
    have hrot : ∀ x, rotAbout (cen (face P₀ (uOf s))) (uOf s) (2 * Real.pi / 3) x = gMap s x :=
      rotAbout_eq_gMap hs _ hfix
    simp_rw [hrot]
    exact gMap_face_eq hs
  apply Set.Subset.antisymm
  · rw [twist]
    apply convexHull_min _ (convex_convexHull ℝ (S : Set E3))
    intro x hx
    rw [Set.mem_iUnion] at hx
    rcases hx with ⟨u, hu⟩
    rw [Set.mem_iUnion] at hu
    rcases hu with ⟨hnu, hx⟩
    rw [hpiece u hnu] at hx
    exact hx.1
  · rw [P₀]
    apply convexHull_min _ (convex_convexHull ℝ _)
    intro x hx
    rw [Finset.mem_coe, S, Finset.mem_image] at hx
    rcases hx with ⟨i, _, rfl⟩
    rcases vert_cover_decide i with ⟨b0, b1, b2, hp, hdot⟩
    let s : Fin 3 → ℝ := fun j => match j with
      | 0 => if b0 then 1 else -1
      | 1 => if b1 then 1 else -1
      | 2 => if b2 then 1 else -1
    have htri := tri_face_normal b0 b1 b2 hp
    have hface : v i ∈ face P₀ (uOf s) := htri.2 i hdot
    have hsub : face P₀ (uOf s) ⊆
        ⋃ (u : E3) (_ : IsFaceNormal P₀ u), rotAbout (cen (face P₀ u)) u (2 * Real.pi / 3) '' face P₀ u := by
      intro y hy
      rw [Set.mem_iUnion]
      refine ⟨uOf s, Set.mem_iUnion.mpr ⟨htri.1, ?_⟩⟩
      rw [hpiece (uOf s) htri.1]
      exact hy
    exact subset_convexHull ℝ _ (hsub hface)

theorem main_proof :
    ∃ P₀ : Set E3, IsConvexPolyhedron P₀ ∧ ¬ IsDeltahedron P₀ ∧
      ∀ cen : Set E3 → E3, IsCentreRule cen →
        ∃ k : ℕ, 1 ≤ k ∧ IsSimilar P₀ ((twist cen (2 * Real.pi / 3))^[k] P₀) := by
  refine ⟨P₀, isConvexPolyhedron_P₀, not_isDeltahedron_P₀, fun cen hcen => ⟨1, le_refl 1, ?_⟩⟩
  rw [Function.iterate_one, twist_eq_P₀ cen hcen]
  refine ⟨1, one_pos, AffineIsometryEquiv.refl ℝ E3, LinearMap.det_id, ?_⟩
  ext x
  simp

end S336522Helper

theorem OMA.solution : type_of% @OMA.S_mo_336522.main :=
  S336522Helper.main_proof
