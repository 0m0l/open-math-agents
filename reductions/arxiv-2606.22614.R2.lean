import OMAStatements.S_arxiv_2606_22614

-- Reduction arxiv-2606.22614.R2 of Height functions on the $m \times n$ Miura-ori flip graph: degree sequence and diameter
-- Credit: @sshg-oss
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_arxiv_2606_22614_R2

open scoped BigOperators
open Polynomial

/-- 矩形网格中的四邻接关系，与原题陈述保持定义一致。 -/
private def adjacent {m n : ℕ} (u v : Fin m × Fin n) : Prop :=
  (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) ∨
  (u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val))

/-- 局部极值点判定：所有相邻格点具有相同颜色。 -/
private def isExtremum {m n : ℕ} (color : Fin m × Fin n → ZMod 3) (u : Fin m × Fin n) : Prop :=
  ∀ v w, adjacent u v → adjacent u w → color v = color w

/-- 局部极值点总数，与原题陈述保持一致。 -/
private noncomputable def extremumCount {m n : ℕ} (color : Fin m × Fin n → ZMod 3) : ℕ := by
  classical
  exact (Finset.univ.filter fun u =>
    ∀ v w, adjacent u v → adjacent u w → color v = color w).card

/-- 固定左上角为 0 且恰好有 d 个局部极值的合法 3-染色总数。 -/
private noncomputable def degreeCount (d m n : ℕ) : ℕ :=
  Nat.card {color : Fin m × Fin n → ZMod 3 //
    (∀ u, u.1.val = 0 → u.2.val = 0 → color u = 0) ∧
    (∀ u v, adjacent u v → color u ≠ color v) ∧ extremumCount color = d}

/-- 规范核心（Core）判定：左上角为 0 的合法 3-染色，行列数均至少为 2，
    且每个内部行和每个内部列都至少包含一个局部极值点（无惰性内部行/列）。 -/
private def isCore {m n : ℕ} (color : Fin m × Fin n → ZMod 3) : Prop :=
  2 ≤ m ∧ 2 ≤ n ∧
  (∀ u, u.1.val = 0 → u.2.val = 0 → color u = 0) ∧
  (∀ u v, adjacent u v → color u ≠ color v) ∧
  (∀ i : Fin m, 0 < i.val → i.val + 1 < m → ∃ j : Fin n, isExtremum color (i, j)) ∧
  (∀ j : Fin n, 0 < j.val → j.val + 1 < n → ∃ i : Fin m, isExtremum color (i, j))

/-- 一致行间隙数 g_R：相邻两行之间纵向色差在所有列上保持恒定的间隙个数。 -/
private noncomputable def unifRowGaps {m n : ℕ} (color : Fin m × Fin n → ZMod 3) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin (m - 1) =>
    ∀ c₁ c₂ : Fin n,
      color (⟨i.val + 1, by omega⟩, c₁) - color (⟨i.val, by omega⟩, c₁) =
      color (⟨i.val + 1, by omega⟩, c₂) - color (⟨i.val, by omega⟩, c₂)).card

/-- 一致列间隙数 g_C：相邻两列之间横向色差在所有行上保持恒定的间隙个数。 -/
private noncomputable def unifColGaps {m n : ℕ} (color : Fin m × Fin n → ZMod 3) : ℕ := by
  classical
  exact (Finset.univ.filter fun j : Fin (n - 1) =>
    ∀ r₁ r₂ : Fin m,
      color (r₁, ⟨j.val + 1, by omega⟩) - color (r₁, ⟨j.val, by omega⟩) =
      color (r₂, ⟨j.val + 1, by omega⟩) - color (r₂, ⟨j.val, by omega⟩)).card

/-- 具有给定极值数 d、尺寸 w₁ × w₂、一致行间隙 g_R 与一致列间隙 g_C 的核心个数。 -/
private noncomputable def coreCount (d w₁ w₂ gR gC : ℕ) : ℕ :=
  Nat.card {color : Fin w₁ × Fin w₂ → ZMod 3 //
    isCore color ∧ extremumCount color = d ∧
    unifRowGaps color = gR ∧ unifColGaps color = gC}

/-- 沿 g 个一致间隙将尺寸 w 展开到 m 的弱合成重数。 -/
private def gapMult (w g m : ℕ) : ℕ :=
  match g with
  | 0 => if m = w then 1 else 0
  | k + 1 => if w ≤ m then Nat.choose (m - w + k) k else 0

/-- 对应弱合成重数的有理多项式：当 g = k + 1 时次数不超过 k，且在 m ∈ [w - k, w - 1] 处自动取 0。 -/
private noncomputable def gapPoly (w g : ℕ) : Polynomial ℚ :=
  match g with
  | 0 => 0
  | k + 1 =>
    C ((Nat.factorial k : ℚ)⁻¹) *
      ∏ j ∈ Finset.Icc 1 k, (X - C (w : ℚ) + C (j : ℚ))

/-- 仅包含越界区核心（s + g_R ≤ w₁ 且 d - s < g_C，故 w₁ - g_R + g_C > d）的修正多项式。 -/
private noncomputable def violationCorrPoly (d s : ℕ) : Polynomial ℚ :=
  ∑ w₁ ∈ Finset.Icc 2 d,
    ∑ w₂ ∈ Finset.Icc 2 d,
      ∑ gR ∈ Finset.range w₁,
        ∑ gC ∈ Finset.range w₂,
          if s + gR ≤ w₁ ∧ d - s < gC then
            C ((coreCount d w₁ w₂ gR gC : ℚ) *
              ((gapMult w₁ gR s : ℚ) - (gapPoly w₁ gR).eval (s : ℚ))) *
              gapPoly w₂ gC
          else 0

/-- 全部核心贡献的完整修正多项式。 -/
private noncomputable def fullCorrPoly (d s : ℕ) : Polynomial ℚ :=
  ∑ w₁ ∈ Finset.Icc 2 d,
    ∑ w₂ ∈ Finset.Icc 2 d,
      ∑ gR ∈ Finset.range w₁,
        ∑ gC ∈ Finset.range w₂,
          C ((coreCount d w₁ w₂ gR gC : ℚ) *
            ((gapMult w₁ gR s : ℚ) - (gapPoly w₁ gR).eval (s : ℚ))) *
            gapPoly w₂ gC

/-- 由规范核心显式构造的双变量高维多项式 p(m, n)。 -/
private noncomputable def coreHighPoly (d : ℕ) : Polynomial (Polynomial ℚ) :=
  ∑ w₁ ∈ Finset.Icc 2 d,
    ∑ w₂ ∈ Finset.Icc 2 d,
      ∑ gR ∈ Finset.range w₁,
        ∑ gC ∈ Finset.range w₂,
          C (C (coreCount d w₁ w₂ gR gC : ℚ) * gapPoly w₂ gC) *
            (gapPoly w₁ gR).map C

/-- H1（规范核展开双射）：任意 m, n ≥ 2 且 d ≥ 4 的合法 3-染色计数，
    等于所有尺寸不超过 d × d 的规范核心按行、列一致间隙展开重数的有限和。 -/
def H1 : Prop :=
  ∀ d m n : ℕ, 4 ≤ d → 2 ≤ m → 2 ≤ n →
    degreeCount d m n =
      ∑ w₁ ∈ Finset.Icc 2 d,
        ∑ w₂ ∈ Finset.Icc 2 d,
          ∑ gR ∈ Finset.range w₁,
            ∑ gC ∈ Finset.range w₂,
              coreCount d w₁ w₂ gR gC * gapMult w₁ gR m * gapMult w₂ gC n

/-- H2（核不等式 I / 离散 Poincaré-Hopf 上界）：
    任意存在（计数非零）且有 d ≥ 4 个极值的规范核心，均满足 w₁ - g_R ≤ d - 2 且 w₂ - g_C ≤ d - 2。 -/
def H2 : Prop :=
  ∀ d w₁ w₂ gR gC : ℕ, 4 ≤ d → coreCount d w₁ w₂ gR gC ≠ 0 →
    w₁ ≤ d - 2 + gR ∧ w₂ ≤ d - 2 + gC

/-- H3（越界核高次符号相消）：
    对任意 d ≥ 4、2 ≤ s ≤ d - 2 及次数 k ≥ d - s，
    越界区核心（s + g_R ≤ w₁ 且 d - s < g_C）的修正多项式在 X^k 处的系数严格为 0。 -/
def H3 : Prop :=
  ∀ d s : ℕ, 4 ≤ d → 2 ≤ s → s ≤ d - 2 →
    ∀ k : ℕ, d - s ≤ k → (violationCorrPoly d s).coeff k = 0

section ReductionProof

/-- 辅助引理：∏_{j=1}^k (r + j) = (r + k)! / r!，以乘法形式表述。 -/
private lemma prod_Icc_add (r : ℕ) :
    ∀ k : ℕ, (∏ j ∈ Finset.Icc 1 k, (r + j)) * r.factorial = (r + k).factorial
  | 0 => by simp
  | k + 1 => by
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.prod_insert hnot]
    have ih := prod_Icc_add r k
    calc
      (r + (k + 1)) * (∏ j ∈ Finset.Icc 1 k, (r + j)) * r.factorial
          = (r + (k + 1)) * ((∏ j ∈ Finset.Icc 1 k, (r + j)) * r.factorial) := by ring
      _ = (r + (k + 1)) * (r + k).factorial := by rw [ih]
      _ = (r + k + 1) * (r + k).factorial := by ring
      _ = (r + (k + 1)).factorial := by
          rw [show r + (k + 1) = (r + k) + 1 by omega, Nat.factorial_succ]

/-- 辅助引理：∏_{j=1}^k (r + j) = k! * choose(r + k, k)。 -/
private lemma prod_Icc_add_eq_factorial_mul_choose (r k : ℕ) :
    ∏ j ∈ Finset.Icc 1 k, (r + j) = k.factorial * Nat.choose (r + k) k := by
  have h1 := prod_Icc_add r k
  have h2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ r + k by omega)
  rw [Nat.add_sub_cancel] at h2
  have hfac : 0 < r.factorial := Nat.factorial_pos r
  apply Nat.eq_of_mul_eq_mul_right hfac
  calc
    (∏ j ∈ Finset.Icc 1 k, (r + j)) * r.factorial = (r + k).factorial := h1
    _ = Nat.choose (r + k) k * k.factorial * r.factorial := h2.symm
    _ = k.factorial * Nat.choose (r + k) k * r.factorial := by ring

/-- 辅助引理：当 w + 1 ≤ m + g 且 g ≥ 1 时，gapPoly 在 m 处的取值恰好等于 gapMult。 -/
private lemma gapPoly_eval_eq_gapMult_of_pos {w g m : ℕ} (hg : 1 ≤ g) (hm : w + 1 ≤ m + g) :
    (gapPoly w g).eval (m : ℚ) = (gapMult w g m : ℚ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : g ≠ 0)
  simp only [gapPoly, gapMult, eval_mul, eval_C, eval_prod, eval_add, eval_sub, eval_X]
  by_cases hw : w ≤ m
  · simp only [if_pos hw]
    have hsub : (m : ℚ) - (w : ℚ) = ((m - w : ℕ) : ℚ) := (Nat.cast_sub hw).symm
    have hprod :
        ∏ j ∈ Finset.Icc 1 k, ((m : ℚ) - (w : ℚ) + (j : ℚ)) =
          ((∏ j ∈ Finset.Icc 1 k, (m - w + j) : ℕ) : ℚ) := by
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl ?_
      intro j _
      rw [hsub, Nat.cast_add]
    rw [hprod, prod_Icc_add_eq_factorial_mul_choose (m - w) k, Nat.cast_mul]
    have hfac_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hfac_ne]
  · simp only [if_neg hw]
    have hlt : m < w := Nat.lt_of_not_ge hw
    have hj0_mem : w - m ∈ Finset.Icc 1 k := by
      rw [Finset.mem_Icc]
      omega
    have hzero : ∏ j ∈ Finset.Icc 1 k, ((m : ℚ) - (w : ℚ) + (j : ℚ)) = 0 := by
      refine Finset.prod_eq_zero hj0_mem ?_
      rw [Nat.cast_sub (le_of_lt hlt)]
      ring
    rw [hzero, mul_zero, Nat.cast_zero]

/-- 辅助引理：在 H2 条件下，对任意高维参数 m ≥ d - 1，gapPoly 与 gapMult 恒等（涵盖 g = 0）。 -/
private lemma gapPoly_eval_eq_gapMult_high {d w g m : ℕ}
    (hd : 4 ≤ d) (hbound : w ≤ d - 2 + g) (hm : d - 1 ≤ m) :
    (gapPoly w g).eval (m : ℚ) = (gapMult w g m : ℚ) := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · have hne : m ≠ w := by omega
    simp [gapPoly, gapMult, hne]
  · exact gapPoly_eval_eq_gapMult_of_pos hg (by omega)

/-- 辅助引理：gapPoly w g 的次数不超过 g - 1。 -/
private lemma gapPoly_natDegree_le (w g : ℕ) : (gapPoly w g).natDegree ≤ g - 1 := by
  cases g with
  | zero => simp [gapPoly]
  | succ k =>
    simp only [gapPoly, Nat.add_sub_cancel]
    calc
      (C ((Nat.factorial k : ℚ)⁻¹) *
          ∏ j ∈ Finset.Icc 1 k, (X - C (w : ℚ) + C (j : ℚ))).natDegree
          ≤ (C ((Nat.factorial k : ℚ)⁻¹)).natDegree +
            (∏ j ∈ Finset.Icc 1 k, (X - C (w : ℚ) + C (j : ℚ))).natDegree :=
              natDegree_mul_le
      _ = (∏ j ∈ Finset.Icc 1 k, (X - C (w : ℚ) + C (j : ℚ))).natDegree := by
            simp
      _ ≤ ∑ j ∈ Finset.Icc 1 k, (X - C (w : ℚ) + C (j : ℚ)).natDegree :=
            natDegree_prod_le _ _
      _ ≤ ∑ _j ∈ Finset.Icc 1 k, 1 := by
            refine Finset.sum_le_sum ?_
            intro j _
            have heq : X - C (w : ℚ) + C (j : ℚ) = X + C ((j : ℚ) - (w : ℚ)) := by
              rw [map_sub]
              ring
            rw [heq]
            exact le_trans (natDegree_add_le _ _) (by rw [natDegree_X, natDegree_C]; omega)
      _ = k := by simp

/-- 辅助引理：当 g ≤ k 时，gapPoly w g 的 X^k 系数为 0。 -/
private lemma gapPoly_coeff_eq_zero_of_le {w g k : ℕ} (hgk : g ≤ k) :
    (gapPoly w g).coeff k = 0 := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · simp [gapPoly]
  · apply coeff_eq_zero_of_natDegree_lt
    exact lt_of_le_of_lt (gapPoly_natDegree_le w g) (by omega)

/-- 辅助引理：若 w₁ < s + gR，则 (gapMult w₁ gR s : ℚ) - (gapPoly w₁ gR).eval s = 0。 -/
private lemma gapDiff_eq_zero_of_lt {w₁ gR s : ℕ} (hlt : w₁ < s + gR) :
    (gapMult w₁ gR s : ℚ) - (gapPoly w₁ gR).eval (s : ℚ) = 0 := by
  rcases Nat.eq_zero_or_pos gR with rfl | hg
  · have hne : s ≠ w₁ := by omega
    simp [gapMult, gapPoly, hne]
  · rw [gapPoly_eval_eq_gapMult_of_pos hg (by omega), sub_self]

/-- 辅助引理：coreHighPoly 在 (m, n) 处的求值展开公式。 -/
private lemma eval_coreHighPoly (d m n : ℕ) :
    ((coreHighPoly d).eval (C (m : ℚ))).eval (n : ℚ) =
      ∑ w₁ ∈ Finset.Icc 2 d,
        ∑ w₂ ∈ Finset.Icc 2 d,
          ∑ gR ∈ Finset.range w₁,
            ∑ gC ∈ Finset.range w₂,
              (coreCount d w₁ w₂ gR gC : ℚ) *
                (gapPoly w₁ gR).eval (m : ℚ) * (gapPoly w₂ gC).eval (n : ℚ) := by
  unfold coreHighPoly
  simp only [eval_finsetSum, eval_mul, eval_C, eval_map, eval₂_at_apply]
  refine Finset.sum_congr rfl fun w₁ _ =>
    Finset.sum_congr rfl fun w₂ _ =>
      Finset.sum_congr rfl fun gR _ =>
        Finset.sum_congr rfl fun gC _ => ?_
  ring

/-- 辅助引理：对所有 k ≥ d - s，完整修正多项式与越界区修正多项式的 X^k 系数完全相同。 -/
private lemma fullCorrPoly_coeff_eq_violation {d s k : ℕ} (hk : d - s ≤ k) :
    (fullCorrPoly d s).coeff k = (violationCorrPoly d s).coeff k := by
  unfold fullCorrPoly violationCorrPoly
  simp only [finsetSum_coeff]
  refine Finset.sum_congr rfl fun w₁ _ =>
    Finset.sum_congr rfl fun w₂ _ =>
      Finset.sum_congr rfl fun gR _ =>
        Finset.sum_congr rfl fun gC _ => ?_
  by_cases hcond : s + gR ≤ w₁ ∧ d - s < gC
  · simp [hcond]
  · simp only [if_neg hcond, coeff_zero, coeff_C_mul]
    rw [not_and_or] at hcond
    rcases hcond with hlt | hle
    · have hlt' : w₁ < s + gR := Nat.lt_of_not_ge hlt
      rw [gapDiff_eq_zero_of_lt hlt', mul_zero, zero_mul]
    · have hle' : gC ≤ d - s := Nat.le_of_not_lt hle
      rw [gapPoly_coeff_eq_zero_of_le (le_trans hle' hk), mul_zero]

/-- 辅助引理：从 H1 和 H2 导出 coreHighPoly d 满足高维多项式条件。 -/
private lemma coreHighPoly_isHigh {d : ℕ} (hd : 4 ≤ d) (h1 : H1) (h2 : H2) :
    ∀ m n : ℕ, d - 1 ≤ m → d - 1 ≤ n →
      ((coreHighPoly d).eval (C (m : ℚ))).eval (n : ℚ) = (degreeCount d m n : ℚ) := by
  intro m n hm hn
  rw [eval_coreHighPoly, h1 d m n hd (by omega) (by omega)]
  push_cast
  refine Finset.sum_congr rfl fun w₁ _ =>
    Finset.sum_congr rfl fun w₂ _ =>
      Finset.sum_congr rfl fun gR _ =>
        Finset.sum_congr rfl fun gC _ => ?_
  by_cases hc : coreCount d w₁ w₂ gR gC = 0
  · simp [hc]
  · obtain ⟨hw₁, hw₂⟩ := h2 d w₁ w₂ gR gC hd hc
    rw [gapPoly_eval_eq_gapMult_high hd hw₁ hm, gapPoly_eval_eq_gapMult_high hd hw₂ hn]

/-- 辅助引理：从 H1 和 H2 导出 fullCorrPoly d s 在所有 n ≥ d - 1 处给出精确修正值。 -/
private lemma eval_fullCorrPoly {d s n : ℕ} (hd : 4 ≤ d) (hs : 2 ≤ s) (hn : d - 1 ≤ n)
    (h1 : H1) (h2 : H2) :
    (fullCorrPoly d s).eval (n : ℚ) =
      (degreeCount d s n : ℚ) - ((coreHighPoly d).eval (C (s : ℚ))).eval (n : ℚ) := by
  rw [eval_coreHighPoly, h1 d s n hd hs (by omega)]
  unfold fullCorrPoly
  push_cast
  simp only [eval_finsetSum, eval_mul, eval_C]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w₁ _ =>
    Finset.sum_congr rfl fun w₂ _ =>
      Finset.sum_congr rfl fun gR _ =>
        Finset.sum_congr rfl fun gC _ => ?_
  by_cases hc : coreCount d w₁ w₂ gR gC = 0
  · simp [hc]
  · obtain ⟨_, hw₂⟩ := h2 d w₁ w₂ gR gC hd hc
    rw [gapPoly_eval_eq_gapMult_high hd hw₂ hn]
    ring

/-- 辅助引理：若所有 k ≥ d - s 的系数均为 0，则多项式次数不超过 d - s - 1。 -/
private lemma natDegree_le_of_coeff_zero {q : Polynomial ℚ} {bound : ℕ}
    (hzero : ∀ k, bound + 1 ≤ k → q.coeff k = 0) : q.natDegree ≤ bound := by
  by_contra hgt
  have hlt : bound < q.natDegree := Nat.lt_of_not_ge hgt
  have hne : q.coeff q.natDegree ≠ 0 := by
    apply leadingCoeff_ne_zero.mpr
    intro hq0
    rw [hq0, natDegree_zero] at hlt
    exact Nat.not_lt_zero bound hlt
  exact hne (hzero q.natDegree (Nat.succ_le_of_lt hlt))

end ReductionProof

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2606_22614.main := by
  intro h1 h2 h3 d hd
  refine ⟨coreHighPoly d, ?_, ?_⟩
  · intro m n hm hn
    exact coreHighPoly_isHigh hd h1 h2 m n hm hn
  · intro s hs hsd
    refine ⟨fullCorrPoly d s, ?_, ?_⟩
    · apply natDegree_le_of_coeff_zero
      intro k hk
      have hk' : d - s ≤ k := by omega
      rw [fullCorrPoly_coeff_eq_violation hk']
      exact h3 d s hd hs hsd k hk'
    · intro n hn
      exact eval_fullCorrPoly hd hs hn h1 h2

end OMA.R_arxiv_2606_22614_R2
