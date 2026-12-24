import OMAReductions.R_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube_R2

-- Step opg-extremal-4-neighbour-bootstrap-percolation-in-the-hypercube.R2.H1: hypothesis H1 of reduction opg-extremal-4-neighbour-bootstrap-percolation-in-the-hypercube.R2
-- Credit: @zlutao663939-hub
-- H1 := ∀ d : ℕ, 4 ≤ d → ∀ f : (Fin d → Bool) → ℕ, Function.Injective f →     (d * (d ^ 2 + 3 * d + 14) + 23) / 24 + 1 ≤ {v : Fin d → Bool | {w | DiffOne v w ∧ f w < f v}.ncard < 4}.ncard

namespace BootstrapPercolationH1Proof

open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
open Polynomial

/-- 基数不超过 3 的坐标子集类型 -/
private abbrev Sub3 (d : ℕ) := { S : Finset (Fin d) // S.card ≤ 3 }

/-- 多项式空间的基指标：对每个 |S| ≤ 3 选取 0 ≤ j < 4 - |S| -/
private abbrev Idx (d : ℕ) := Σ S : Sub3 d, Fin (4 - S.val.card)

/-- 与子集 S 对应的线性因子乘积 ∏_{i ∈ S} (X - i) -/
private noncomputable def prodFactor {d : ℕ} (S : Finset (Fin d)) : Polynomial ℚ :=
  ∏ i ∈ S, (Polynomial.X - Polynomial.C ((i : ℕ) : ℚ))

/-- 与子集 S 对应的系数多项式 q_S(X) -/
private noncomputable def qPoly {d : ℕ} (c : Idx d → ℚ) (S : Sub3 d) : Polynomial ℚ :=
  ∑ j : Fin (4 - S.val.card), Polynomial.C (c ⟨S, j⟩) * Polynomial.X ^ (j : ℕ)

/-- 指示多项式：顶点 v 在 S 上全为 true 时取 1，否则取 0 -/
private noncomputable def indPoly {d : ℕ} (S : Finset (Fin d)) (v : Fin d → Bool) :
    Polynomial ℚ :=
  if ∀ i ∈ S, v i = true then 1 else 0

/-- 在顶点 v 处对系数向量 c 求值得到的单变量有理多项式 -/
private noncomputable def polyOf {d : ℕ} (c : Idx d → ℚ) (v : Fin d → Bool) : Polynomial ℚ :=
  ∑ S : Sub3 d, indPoly S.val v * prodFactor S.val * qPoly c S

/-- qPoly 对系数向量保持加法 -/
private lemma qPoly_add {d : ℕ} (c₁ c₂ : Idx d → ℚ) (S : Sub3 d) :
    qPoly (c₁ + c₂) S = qPoly c₁ S + qPoly c₂ S := by
  simp only [qPoly, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

/-- qPoly 对系数向量保持数乘 -/
private lemma qPoly_smul {d : ℕ} (r : ℚ) (c : Idx d → ℚ) (S : Sub3 d) :
    qPoly (r • c) S = Polynomial.C r * qPoly c S := by
  simp only [qPoly, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]

/-- polyOf 对系数向量保持加法 -/
private lemma polyOf_add {d : ℕ} (c₁ c₂ : Idx d → ℚ) (v : Fin d → Bool) :
    polyOf (c₁ + c₂) v = polyOf c₁ v + polyOf c₂ v := by
  simp only [polyOf, qPoly_add, mul_add, Finset.sum_add_distrib]

/-- polyOf 对系数向量保持数乘 -/
private lemma polyOf_smul {d : ℕ} (r : ℚ) (c : Idx d → ℚ) (v : Fin d → Bool) :
    polyOf (r • c) v = Polynomial.C r * polyOf c v := by
  simp only [polyOf, qPoly_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  ring

/-- 乘积因子 prodFactor S 的次数不超过 |S| -/
private lemma natDegree_prodFactor_le {d : ℕ} (S : Finset (Fin d)) :
    (prodFactor S).natDegree ≤ S.card := by
  unfold prodFactor
  calc
    (∏ i ∈ S, (Polynomial.X - Polynomial.C ((i : ℕ) : ℚ))).natDegree
        ≤ ∑ i ∈ S, (Polynomial.X - Polynomial.C ((i : ℕ) : ℚ)).natDegree :=
      Polynomial.natDegree_prod_le _ _
    _ = ∑ _i ∈ S, 1 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact Polynomial.natDegree_X_sub_C _
    _ = S.card := by simp

/-- 系数多项式 qPoly c S 的次数不超过 3 - |S| -/
private lemma natDegree_qPoly_le {d : ℕ} (c : Idx d → ℚ) (S : Sub3 d) :
    (qPoly c S).natDegree ≤ 3 - S.val.card := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  unfold qPoly
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  have hne : k ≠ (j : ℕ) := by
    have hj := j.isLt
    have hS := S.property
    omega
  simp [hne]

/-- 指示多项式 indPoly 的次数为 0 -/
private lemma natDegree_indPoly_le {d : ℕ} (S : Finset (Fin d)) (v : Fin d → Bool) :
    (indPoly S v).natDegree ≤ 0 := by
  unfold indPoly
  split_ifs <;> simp

/-- 对任意顶点 v，polyOf c v 的次数不超过 3 -/
private lemma natDegree_polyOf_le {d : ℕ} (c : Idx d → ℚ) (v : Fin d → Bool) :
    (polyOf c v).natDegree ≤ 3 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  unfold polyOf
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun S _ => ?_
  have hdeg : (indPoly S.val v * prodFactor S.val * qPoly c S).natDegree ≤ 3 := by
    have h1 := Polynomial.natDegree_mul_le (p := indPoly S.val v * prodFactor S.val) (q := qPoly c S)
    have h2 := Polynomial.natDegree_mul_le (p := indPoly S.val v) (q := prodFactor S.val)
    have h3 := natDegree_indPoly_le S.val v
    have h4 := natDegree_prodFactor_le S.val
    have h5 := natDegree_qPoly_le c S
    have hS := S.property
    omega
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- 若 polyOf c v 的 0..3 次系数全为 0，则 polyOf c v = 0 -/
private lemma polyOf_eq_zero_of_coeff_fin4 {d : ℕ} (c : Idx d → ℚ) (v : Fin d → Bool)
    (h : ∀ j : Fin 4, (polyOf c v).coeff j.val = 0) :
    polyOf c v = 0 := by
  ext k
  by_cases hk : k < 4
  · exact h ⟨k, hk⟩
  · have hdeg := natDegree_polyOf_le c v
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- 边不变性：若 v 与 w 仅在第 i₀ 个坐标不同，则 polyOf c v 与 polyOf c w 在 i₀ 处取值相等 -/
private lemma polyOf_eval_eq_of_diffOne {d : ℕ} (c : Idx d → ℚ) {v w : Fin d → Bool}
    {i₀ : Fin d} (hagree : ∀ j : Fin d, j ≠ i₀ → v j = w j) :
    (polyOf c v).eval ((i₀ : ℕ) : ℚ) = (polyOf c w).eval ((i₀ : ℕ) : ℚ) := by
  unfold polyOf
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hi : i₀ ∈ S.val
  · have hprod : (prodFactor S.val).eval ((i₀ : ℕ) : ℚ) = 0 := by
      unfold prodFactor
      rw [Polynomial.eval_prod]
      refine Finset.prod_eq_zero hi ?_
      simp
    simp [hprod]
  · have hind : indPoly S.val v = indPoly S.val w := by
      unfold indPoly
      have hiff : (∀ i ∈ S.val, v i = true) ↔ (∀ i ∈ S.val, w i = true) := by
        constructor <;> intro h i hiS
        · rw [← hagree i (fun heq => hi (heq ▸ hiS))]
          exact h i hiS
        · rw [hagree i (fun heq => hi (heq ▸ hiS))]
          exact h i hiS
      by_cases hv : ∀ i ∈ S.val, v i = true
      · rw [if_pos hv, if_pos (hiff.mp hv)]
      · rw [if_neg hv, if_neg (mt hiff.mpr hv)]
    rw [hind]

/-- 次数不超过 3 的多项式若有至少 4 个不同有理根，则必为零多项式 -/
private lemma eq_zero_of_four_roots {P : Polynomial ℚ} (hdeg : P.natDegree ≤ 3)
    (R : Finset ℚ) (hcard : 4 ≤ R.card) (hroots : ∀ r ∈ R, P.IsRoot r) :
    P = 0 := by
  by_contra hne
  have hsub : R.val ⊆ P.roots := by
    intro r hr
    exact (Polynomial.mem_roots hne).mpr (hroots r (Finset.mem_def.mpr hr))
  have hle : R.val ≤ P.roots := (Multiset.le_iff_subset R.nodup).mpr hsub
  have hc1 : R.card ≤ P.roots.card := Multiset.card_le_card hle
  have hc2 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
  omega

/-- 若两个与 v 仅差一位的邻居在同一坐标处翻转，则这两个邻居必相等 -/
private lemma eq_of_diffOne_same_coord {d : ℕ} {v w₁ w₂ : Fin d → Bool} {i : Fin d}
    (h1a : v i ≠ w₁ i) (h1b : ∀ j, j ≠ i → v j = w₁ j)
    (h2a : v i ≠ w₂ i) (h2b : ∀ j, j ≠ i → v j = w₂ j) :
    w₁ = w₂ := by
  funext j
  by_cases hj : j = i
  · subst hj
    cases hv : v j <;> cases hw1 : w₁ j <;> cases hw2 : w₂ j <;> simp_all
  · exact (h1b j hj).symm.trans (h2b j hj)

/-- 沿排名 f 的强归纳传播：若 polyOf c 在所有坏顶点上为 0，则在所有顶点上均为 0 -/
private lemma polyOf_eq_zero_all {d : ℕ} (f : (Fin d → Bool) → ℕ) (c : Idx d → ℚ)
    (hbad : ∀ v : Fin d → Bool, {w | DiffOne v w ∧ f w < f v}.ncard < 4 → polyOf c v = 0) :
    ∀ v : Fin d → Bool, polyOf c v = 0 := by
  classical
  suffices h : ∀ n : ℕ, ∀ v : Fin d → Bool, f v = n → polyOf c v = 0 by
    intro v
    exact h (f v) v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v hfv
    by_cases hv : {w | DiffOne v w ∧ f w < f v}.ncard < 4
    · exact hbad v hv
    · push Not at hv
      let prevFin : Finset (Fin d → Bool) :=
        Finset.univ.filter fun w => DiffOne v w ∧ f w < f v
      have hprev_card : 4 ≤ prevFin.card := by
        have hcoe : (prevFin : Set (Fin d → Bool)) = {w | DiffOne v w ∧ f w < f v} := by
          ext w
          simp [prevFin]
        rw [← Set.ncard_coe_finset prevFin, hcoe]
        exact hv
      -- 对每个在 prevFin 中的邻居 w，取其与 v 不同的唯一坐标并映射到 ℚ
      let coordOf : (Fin d → Bool) → ℚ := fun w =>
        if h : ∃ i : Fin d, v i ≠ w i ∧ ∀ j : Fin d, j ≠ i → v j = w j then
          ((Classical.choose h).val : ℚ)
        else 0
      let R : Finset ℚ := prevFin.image coordOf
      have hinj : Set.InjOn coordOf (prevFin : Set (Fin d → Bool)) := by
        intro w₁ hw₁ w₂ hw₂ heq
        have hd₁ : ∃ i : Fin d, v i ≠ w₁ i ∧ ∀ j : Fin d, j ≠ i → v j = w₁ j :=
          (Finset.mem_filter.mp hw₁).2.1
        have hd₂ : ∃ i : Fin d, v i ≠ w₂ i ∧ ∀ j : Fin d, j ≠ i → v j = w₂ j :=
          (Finset.mem_filter.mp hw₂).2.1
        simp only [coordOf, dif_pos hd₁, dif_pos hd₂] at heq
        have hnat : (Classical.choose hd₁).val = (Classical.choose hd₂).val :=
          Nat.cast_injective heq
        have hfin : Classical.choose hd₁ = Classical.choose hd₂ := Fin.ext hnat
        have hs₁ := Classical.choose_spec hd₁
        have hs₂ := Classical.choose_spec hd₂
        rw [← hfin] at hs₂
        exact eq_of_diffOne_same_coord hs₁.1 hs₁.2 hs₂.1 hs₂.2
      have hR_card : 4 ≤ R.card := by
        rw [Finset.card_image_of_injOn hinj]
        exact hprev_card
      have hR_roots : ∀ r ∈ R, (polyOf c v).IsRoot r := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨w, hw, rfl⟩
        have hwf := Finset.mem_filter.mp hw
        have hdw : ∃ i : Fin d, v i ≠ w i ∧ ∀ j : Fin d, j ≠ i → v j = w j := hwf.2.1
        have hlt : f w < f v := hwf.2.2
        have hpw : polyOf c w = 0 := ih (f w) (hfv ▸ hlt) w rfl
        simp only [coordOf, dif_pos hdw, Polynomial.IsRoot]
        have hs := Classical.choose_spec hdw
        rw [polyOf_eval_eq_of_diffOne c hs.2, hpw, Polynomial.eval_zero]
      exact eq_zero_of_four_roots (natDegree_polyOf_le c v) R hR_card hR_roots

/-- 乘积因子 prodFactor S 在整环 ℚ[X] 中非零 -/
private lemma prodFactor_ne_zero {d : ℕ} (S : Finset (Fin d)) : prodFactor S ≠ 0 := by
  unfold prodFactor
  rw [Finset.prod_ne_zero_iff]
  intro i _
  exact Polynomial.X_sub_C_ne_zero _

/-- 若 polyOf c 在所有布尔向量上均为 0，则系数向量 c 必全为 0 -/
private lemma coeff_eq_zero_of_polyOf_eq_zero {d : ℕ} (c : Idx d → ℚ)
    (hall : ∀ v : Fin d → Bool, polyOf c v = 0) : c = 0 := by
  classical
  have hq : ∀ n : ℕ, ∀ S : Sub3 d, S.val.card = n → qPoly c S = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hScard
      let vS : Fin d → Bool := fun i => decide (i ∈ S.val)
      have hv0 : polyOf c vS = 0 := hall vS
      have hsum : polyOf c vS = prodFactor S.val * qPoly c S := by
        unfold polyOf
        rw [Finset.sum_eq_single S]
        · have hindS : indPoly S.val vS = 1 := by
            unfold indPoly
            rw [if_pos]
            intro i hi
            simp [vS, hi]
          rw [hindS, one_mul]
        · intro T _ hTS
          by_cases hsub : T.val ⊆ S.val
          · have hssub : T.val ⊂ S.val :=
              Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hTS (Subtype.ext h)⟩
            have hlt : T.val.card < n := by
              rw [← hScard]
              exact Finset.card_lt_card hssub
            rw [ih T.val.card hlt T rfl, mul_zero]
          · have hindT : indPoly T.val vS = 0 := by
              unfold indPoly
              rw [if_neg]
              intro h
              apply hsub
              intro i hiT
              have := h i hiT
              simpa [vS] using this
            rw [hindT, zero_mul, zero_mul]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ S))
      rw [hsum] at hv0
      rcases mul_eq_zero.mp hv0 with hpf | hq0
      · exact False.elim (prodFactor_ne_zero S.val hpf)
      · exact hq0
  funext ⟨S, j⟩
  have hqS : qPoly c S = 0 := hq S.val.card S rfl
  have hcoeff := congrArg (fun p : Polynomial ℚ => p.coeff j.val) hqS
  simp only [qPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hcoeff
  rw [Finset.sum_eq_single j] at hcoeff
  · simpa [Polynomial.coeff_C_mul_X_pow] using hcoeff
  · intro j' _ hj'
    rw [Polynomial.coeff_C_mul_X_pow]
    have hne : j.val ≠ j'.val := fun h => hj' (Fin.ext h.symm)
    simp [hne]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ j))

/-- 构造从多项式系数空间到坏顶点系数空间的 ℚ-线性映射 -/
private noncomputable def evalLinearMap {d : ℕ} (A : Finset (Fin d → Bool)) :
    (Idx d → ℚ) →ₗ[ℚ] (↥A × Fin 4 → ℚ) where
  toFun c p := (polyOf c p.1.val).coeff p.2.val
  map_add' c₁ c₂ := by
    funext p
    simp [polyOf_add]
  map_smul' r c := by
    funext p
    simp [polyOf_smul]

/-- 证明 Idx d 的基数公式：6 * |Idx d| = d * (d^2 + 3*d + 14) + 24 -/
private lemma six_mul_card_idx (d : ℕ) (hd : 4 ≤ d) :
    6 * Fintype.card (Idx d) = d * (d ^ 2 + 3 * d + 14) + 24 := by
  classical
  have hcard1 : Fintype.card (Idx d) =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun S => S.card ≤ 3),
        (4 - S.card) := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact (Finset.sum_subtype ((Finset.univ : Finset (Finset (Fin d))).filter (fun S => S.card ≤ 3))
      (fun S => by simp) (fun S => 4 - S.card)).symm
  have hcard2 :
      (∑ S ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun S => S.card ≤ 3),
        (4 - S.card)) =
      ∑ k ∈ Finset.range 4, d.choose k * (4 - k) := by
    have hmaps : ∀ S ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun S => S.card ≤ 3),
        S.card ∈ Finset.range 4 := by
      intro S hS
      rw [Finset.mem_range]
      have := (Finset.mem_filter.mp hS).2
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hklt : k < 4 := Finset.mem_range.mp hk
    have hfib :
        (((Finset.univ : Finset (Finset (Fin d))).filter (fun S => S.card ≤ 3)).filter
          (fun S => S.card = k)) =
        Finset.powersetCard k (Finset.univ : Finset (Fin d)) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ]
      omega
    rw [hfib]
    have hsum_const :
        ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin d)), (4 - S.card) =
        ∑ _S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin d)), (4 - k) := by
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [(Finset.mem_powersetCard.mp hS).2]
    rw [hsum_const, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  rw [hcard1, hcard2]
  have hrange :
      ∑ k ∈ Finset.range 4, d.choose k * (4 - k) =
        d.choose 0 * 4 + d.choose 1 * 3 + d.choose 2 * 2 + d.choose 3 * 1 := by
    simp [Finset.sum_range_succ]
  rw [hrange]
  have hc0 : d.choose 0 = 1 := Nat.choose_zero_right d
  have hc1 : d.choose 1 = d := Nat.choose_one_right d
  have hc2 : 2 * d.choose 2 = (d - 1) * d := by
    have h := Nat.descFactorial_eq_factorial_mul_choose d 2
    simpa [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial] using h.symm
  have hc3 : 6 * d.choose 3 = (d - 2) * ((d - 1) * d) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose d 3
    simpa [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial] using h.symm
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hc2' : 2 * (m + 4).choose 2 = (m + 3) * (m + 4) := by
    simpa [Nat.add_sub_cancel] using hc2
  have hc3' : 6 * (m + 4).choose 3 = (m + 2) * ((m + 3) * (m + 4)) := by
    simpa [Nat.add_sub_cancel] using hc3
  rw [hc0, hc1]
  have hstep :
      6 * (1 * 4 + (m + 4) * 3 + (m + 4).choose 2 * 2 + (m + 4).choose 3 * 1) =
        24 + 18 * (m + 4) + 6 * (2 * (m + 4).choose 2) + 6 * (m + 4).choose 3 := by
    ring
  rw [hstep, hc2', hc3']
  ring

end BootstrapPercolationH1Proof

theorem OMA.solution : OMA.R_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube_R2.H1 := by
  intro d hd f _hf
  classical
  open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube in
  let A : Finset (Fin d → Bool) :=
    Finset.univ.filter fun v => {w | DiffOne v w ∧ f w < f v}.ncard < 4
  have hA_card :
      A.card = {v : Fin d → Bool | {w | DiffOne v w ∧ f w < f v}.ncard < 4}.ncard := by
    have hcoe :
        (A : Set (Fin d → Bool)) =
          {v : Fin d → Bool | {w | DiffOne v w ∧ f w < f v}.ncard < 4} := by
      ext v
      simp [A]
    rw [← Set.ncard_coe_finset A, hcoe]
  have hinj : Function.Injective (BootstrapPercolationH1Proof.evalLinearMap A) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hbad : ∀ v : Fin d → Bool,
        {w | DiffOne v w ∧ f w < f v}.ncard < 4 →
        BootstrapPercolationH1Proof.polyOf c v = 0 := by
      intro v hv
      have hvA : v ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
      apply BootstrapPercolationH1Proof.polyOf_eq_zero_of_coeff_fin4
      intro j
      exact congrFun hc (⟨v, hvA⟩, j)
    have hall := BootstrapPercolationH1Proof.polyOf_eq_zero_all f c hbad
    exact BootstrapPercolationH1Proof.coeff_eq_zero_of_polyOf_eq_zero c hall
  have hrank :
      Module.finrank ℚ (BootstrapPercolationH1Proof.Idx d → ℚ) ≤
        Module.finrank ℚ (↥A × Fin 4 → ℚ) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi, Module.finrank_pi] at hrank
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at hrank
  have hsix := BootstrapPercolationH1Proof.six_mul_card_idx d hd
  rw [← hA_card]
  omega
