import OMAStatements.S_mo_499965

open OMA.S_mo_499965

noncomputable section

private def mkElem (g : SL2C) : InducedModule :=
  Submodule.Quotient.mk (Finsupp.single g (1 : ℂ))

private lemma mkElem_mul_borel (g : SL2C) (b : borelSubgroup) :
    mkElem (g * b.1) = dominantChar b • mkElem g := by
  unfold mkElem
  rw [← Submodule.Quotient.mk_smul inducedRel, Submodule.Quotient.eq]
  exact Submodule.subset_span ⟨g, b, rfl⟩

private lemma act_mkElem (g x : SL2C) : act g (mkElem x) = mkElem (g * x) := by
  unfold act mkElem
  simp only [Submodule.mapQ_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

private def matU (a : ℂ) : SL2C :=
  ⟨!![1, a; 0, 1], by simp [Matrix.det_fin_two]⟩

private def matH (t : ℂ) (ht : t ≠ 0) : SL2C :=
  ⟨!![t, 0; 0, t⁻¹], by simp [Matrix.det_fin_two, ht]⟩

private def matS : SL2C :=
  ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two]⟩

private lemma matU_zero : matU 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matU]

private lemma matU_mul (a b : ℂ) : matU a * matU b = matU (a + b) := by
  apply Subtype.ext
  change (matU a).1 * (matU b).1 = (matU (a + b)).1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matU, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private lemma matU_mem_borel (a : ℂ) : matU a ∈ borelSubgroup := by
  change (matU a).1 1 0 = 0
  simp [matU]

private lemma matH_mem_borel (t : ℂ) (ht : t ≠ 0) : matH t ht ∈ borelSubgroup := by
  change (matH t ht).1 1 0 = 0
  simp [matH]

private lemma matH_mul_matS (t : ℂ) (ht : t ≠ 0) :
    matH t ht * matS = matS * matH t⁻¹ (inv_ne_zero ht) := by
  apply Subtype.ext
  change (matH t ht).1 * matS.1 = matS.1 * (matH t⁻¹ (inv_ne_zero ht)).1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matH, matS, Matrix.mul_apply, Fin.sum_univ_two]

private lemma matH_mul_matU_mul_matS (t : ℂ) (ht : t ≠ 0) (c : ℂ) :
    matH t ht * (matU c * matS) = (matU (c * t ^ 2) * matS) * matH t⁻¹ (inv_ne_zero ht) := by
  apply Subtype.ext
  change (matH t ht).1 * ((matU c).1 * matS.1) =
    ((matU (c * t ^ 2)).1 * matS.1) * (matH t⁻¹ (inv_ne_zero ht)).1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matH, matU, matS, Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp [ht]

private lemma matS_mul_matS : matS * matS = matH (-1) (by norm_num) := by
  apply Subtype.ext
  change matS.1 * matS.1 = (matH (-1) (by norm_num)).1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matS, matH, Matrix.mul_apply, Fin.sum_univ_two]

private lemma matS_mul_matU_mul_matS (c : ℂ) (hc : c ≠ 0) :
    matS * (matU c * matS) =
      (matU (-c⁻¹) * matS) * (matH (-c) (neg_ne_zero.mpr hc) * matU (-c⁻¹)) := by
  apply Subtype.ext
  change matS.1 * ((matU c).1 * matS.1) =
    ((matU (-c⁻¹)).1 * matS.1) * ((matH (-c) (neg_ne_zero.mpr hc)).1 * (matU (-c⁻¹)).1)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matS, matU, matH, Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp [hc]
  · field_simp [hc]; ring
  · field_simp [hc]

private def basisF (c : ℂ) : InducedModule :=
  (-c) • mkElem 1 + mkElem matS - mkElem (matU c * matS)

private lemma basisF_zero : basisF 0 = 0 := by
  simp [basisF, matU_zero]

private lemma toWeyl_mkElem (g : SL2C) : toWeyl (mkElem g) = g.1.mulVec ![1, 0] := by
  unfold toWeyl mkElem
  simp only [Submodule.liftQ_apply, Finsupp.linearCombination_single, one_smul]

private lemma basisF_mem_ker (c : ℂ) : basisF c ∈ kernelSubmodule := by
  rw [kernelSubmodule, LinearMap.mem_ker]
  simp only [basisF, map_sub, map_add, map_smul, toWeyl_mkElem]
  have hmul : (matU c * matS).1 = (matU c).1 * matS.1 := rfl
  rw [hmul]
  ext i
  fin_cases i <;>
    (simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, matS, matU,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq, Matrix.one_apply_ne,
      ne_eq, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.reduceEq, not_false_eq_true]
     ring)

private lemma act_matU_basisF (b c : ℂ) :
    act (matU b) (basisF c) = basisF (b + c) - basisF b := by
  simp only [basisF, map_sub, map_add, map_smul, act_mkElem, mul_one, ← mul_assoc, matU_mul]
  have h1 : mkElem (matU b) = mkElem 1 := by
    have := mkElem_mul_borel 1 ⟨matU b, matU_mem_borel b⟩
    rw [one_mul] at this
    simpa [dominantChar, matU] using this
  rw [h1]
  module

private lemma act_matH_basisF (t : ℂ) (ht : t ≠ 0) (c : ℂ) :
    act (matH t ht) (basisF c) = t⁻¹ • basisF (c * t ^ 2) := by
  simp only [basisF, map_sub, map_add, map_smul, act_mkElem, mul_one]
  have h1 : mkElem (matH t ht) = t • mkElem 1 := by
    have := mkElem_mul_borel 1 ⟨matH t ht, matH_mem_borel t ht⟩
    rw [one_mul] at this
    simpa [dominantChar, matH] using this
  have h2 : mkElem (matH t ht * matS) = t⁻¹ • mkElem matS := by
    rw [matH_mul_matS t ht]
    have := mkElem_mul_borel matS ⟨matH t⁻¹ (inv_ne_zero ht), matH_mem_borel t⁻¹ (inv_ne_zero ht)⟩
    simpa [dominantChar, matH] using this
  have h3 : mkElem (matH t ht * (matU c * matS)) = t⁻¹ • mkElem (matU (c * t ^ 2) * matS) := by
    rw [matH_mul_matU_mul_matS t ht c]
    have := mkElem_mul_borel (matU (c * t ^ 2) * matS)
      ⟨matH t⁻¹ (inv_ne_zero ht), matH_mem_borel t⁻¹ (inv_ne_zero ht)⟩
    simpa [dominantChar, matH] using this
  rw [h1, h2, h3, smul_sub, smul_add, smul_smul, smul_smul]
  have hcoeff : (-c) * t = t⁻¹ * -(c * t ^ 2) := by field_simp [ht]
  rw [hcoeff]

private lemma act_matS_basisF (c : ℂ) (hc : c ≠ 0) :
    act matS (basisF c) = (-c) • basisF (-c⁻¹) := by
  simp only [basisF, map_sub, map_add, map_smul, act_mkElem, mul_one]
  have h1 : mkElem (matS * matS) = (-1 : ℂ) • mkElem 1 := by
    rw [matS_mul_matS]
    have := mkElem_mul_borel 1 ⟨matH (-1) (by norm_num), matH_mem_borel (-1) (by norm_num)⟩
    rw [one_mul] at this
    simpa [dominantChar, matH] using this
  have h2 : mkElem (matS * (matU c * matS)) = (-c) • mkElem (matU (-c⁻¹) * matS) := by
    rw [matS_mul_matU_mul_matS c hc]
    have hmem : matH (-c) (neg_ne_zero.mpr hc) * matU (-c⁻¹) ∈ borelSubgroup :=
      borelSubgroup.mul_mem (matH_mem_borel (-c) (neg_ne_zero.mpr hc)) (matU_mem_borel (-c⁻¹))
    have hchar : dominantChar ⟨matH (-c) (neg_ne_zero.mpr hc) * matU (-c⁻¹), hmem⟩ = -c := by
      change ((matH (-c) (neg_ne_zero.mpr hc)).1 * (matU (-c⁻¹)).1) 0 0 = -c
      simp [matH, matU, Matrix.mul_apply, Fin.sum_univ_two]
    have := mkElem_mul_borel (matU (-c⁻¹) * matS) ⟨_, hmem⟩
    rw [hchar] at this
    exact this
  rw [h1, h2, smul_sub, smul_add, smul_smul]
  have hcoeff : (-c) * -(-c⁻¹) = (-1 : ℂ) := by field_simp [hc]
  rw [hcoeff]
  module

private lemma bruhat_mkElem (g : SL2C) :
    (g.1 1 0 = 0 ∧ mkElem g = (g.1 0 0) • mkElem 1) ∨
    (g.1 1 0 ≠ 0 ∧ mkElem g = (-g.1 1 0) • mkElem (matU (g.1 0 0 / g.1 1 0) * matS)) := by
  by_cases h10 : g.1 1 0 = 0
  · left
    refine ⟨h10, ?_⟩
    have := mkElem_mul_borel 1 ⟨g, h10⟩
    simpa [dominantChar] using this
  · right
    refine ⟨h10, ?_⟩
    set b : ℂ := g.1 0 0 / g.1 1 0
    set t : ℂ := -g.1 1 0
    have ht : t ≠ 0 := neg_ne_zero.mpr h10
    set Bmat : SL2C := ⟨!![t, -g.1 1 1; 0, t⁻¹], by simp [Matrix.det_fin_two, ht]⟩
    have hBmem : Bmat ∈ borelSubgroup := by
      change Bmat.1 1 0 = 0
      simp [Bmat]
    have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
      have hd := g.2
      rw [Matrix.det_fin_two] at hd
      exact hd
    have hmul : g = (matU b * matS) * Bmat := by
      apply Subtype.ext
      change g.1 = ((matU b).1 * matS.1) * Bmat.1
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [matU, matS, Bmat, Matrix.mul_apply, Fin.sum_univ_two, b, t]
      · field_simp [h10]
      · field_simp [h10]
        calc g.1 0 1 * g.1 1 0
            = g.1 0 0 * g.1 1 1 - (g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0) := by ring
          _ = g.1 0 0 * g.1 1 1 + -1 := by rw [hdet]; ring
    rw [hmul]
    have := mkElem_mul_borel (matU b * matS) ⟨Bmat, hBmem⟩
    simpa [dominantChar, Bmat, t] using this

private lemma exists_repr_induced (x : InducedModule) :
    ∃ (a0 : ℂ) (S : Finset ℂ) (a : ℂ → ℂ),
      x = a0 • mkElem 1 + ∑ c ∈ S, a c • mkElem (matU c * matS) := by
  induction x using Submodule.Quotient.induction_on with
  | _ f =>
    induction f using Finsupp.induction_linear with
    | zero =>
      refine ⟨0, ∅, fun _ => 0, ?_⟩
      simp
    | add f₁ f₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨a0₁, S₁, a₁, h₁⟩
      rcases ih₂ with ⟨a0₂, S₂, a₂, h₂⟩
      classical
      refine ⟨a0₁ + a0₂, S₁ ∪ S₂,
        fun c => (if c ∈ S₁ then a₁ c else 0) + (if c ∈ S₂ then a₂ c else 0), ?_⟩
      change Submodule.Quotient.mk (p := inducedRel) f₁ +
        Submodule.Quotient.mk (p := inducedRel) f₂ = _
      rw [h₁, h₂]
      simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
        ← Finset.sum_filter]
      have hf₁ : (S₁ ∪ S₂).filter (· ∈ S₁) = S₁ := by
        ext c; simp
      have hf₂ : (S₁ ∪ S₂).filter (· ∈ S₂) = S₂ := by
        ext c; simp
      rw [hf₁, hf₂]
      module
    | single g r =>
      have hmk : Submodule.Quotient.mk (p := inducedRel) (Finsupp.single g r) = r • mkElem g := by
        have hs : Finsupp.single g r = r • Finsupp.single g (1 : ℂ) := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [hs]
        exact Submodule.Quotient.mk_smul inducedRel r (Finsupp.single g (1 : ℂ))
      rw [hmk]
      rcases bruhat_mkElem g with ⟨_, hg⟩ | ⟨_, hg⟩
      · refine ⟨r * g.1 0 0, ∅, fun _ => 0, ?_⟩
        rw [hg, smul_smul]
        simp
      · refine ⟨0, {g.1 0 0 / g.1 1 0}, fun _ => r * (-g.1 1 0), ?_⟩
        rw [hg, smul_smul]
        simp

private lemma exists_basisF_repr (x : InducedModule) (hx : x ∈ kernelSubmodule) :
    ∃ (S : Finset ℂ) (a : ℂ → ℂ),
      (∀ c ∈ S, c ≠ 0 ∧ a c ≠ 0) ∧ x = ∑ c ∈ S, a c • basisF c := by
  classical
  rcases exists_repr_induced x with ⟨a0, S, a, rfl⟩
  rw [kernelSubmodule, LinearMap.mem_ker] at hx
  have hx0 : a0 - ∑ c ∈ S, a c * c = 0 := by
    have h0 := congrFun hx 0
    simp only [map_add, map_smul, map_sum, toWeyl_mkElem, Pi.add_apply, Pi.smul_apply,
      Finset.sum_apply, Pi.zero_apply, smul_eq_mul] at h0
    have h1 : ((1 : SL2C).1.mulVec ![1, 0]) 0 = 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h2 : ∀ c : ℂ, ((matU c * matS).1.mulVec ![1, 0]) 0 = -c := by
      intro c
      have hmul : (matU c * matS).1 = (matU c).1 * matS.1 := rfl
      rw [hmul]
      simp [matU, matS, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]
    simp only [h1, h2, mul_one, mul_neg, Finset.sum_neg_distrib] at h0
    rw [← h0]; ring
  have hx1 : ∑ c ∈ S, a c = 0 := by
    have h1 := congrFun hx 1
    simp only [map_add, map_smul, map_sum, toWeyl_mkElem, Pi.add_apply, Pi.smul_apply,
      Finset.sum_apply, Pi.zero_apply, smul_eq_mul] at h1
    have h1' : ((1 : SL2C).1.mulVec ![1, 0]) 1 = 0 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h2' : ∀ c : ℂ, ((matU c * matS).1.mulVec ![1, 0]) 1 = -1 := by
      intro c
      have hmul : (matU c * matS).1 = (matU c).1 * matS.1 := rfl
      rw [hmul]
      simp [matU, matS, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]
    simp only [h1', h2', mul_zero, zero_add, mul_neg, mul_one, Finset.sum_neg_distrib,
      neg_eq_zero] at h1
    exact h1
  have hsum : a0 • mkElem 1 + ∑ c ∈ S, a c • mkElem (matU c * matS) =
      ∑ c ∈ S, (-a c) • basisF c := by
    have ha0 : a0 = ∑ c ∈ S, a c * c := sub_eq_zero.mp hx0
    simp only [basisF, smul_sub, smul_add, smul_smul, neg_mul, mul_neg, neg_neg,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_smul]
    rw [ha0]
    have hneg : ∑ c ∈ S, -a c = 0 := by
      rw [Finset.sum_neg_distrib, hx1, neg_zero]
    rw [hneg, zero_smul, add_zero]
    have hswap : ∑ c ∈ S, (-a c) • mkElem (matU c * matS) =
        -(∑ c ∈ S, a c • mkElem (matU c * matS)) := by
      simp [neg_smul, Finset.sum_neg_distrib]
    rw [hswap, sub_neg_eq_add]
  refine ⟨S.filter (fun c => c ≠ 0 ∧ -a c ≠ 0), fun c => -a c, ?_, ?_⟩
  · intro c hc
    exact (Finset.mem_filter.mp hc).2
  · rw [hsum]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro c hc hnot
    simp only [Finset.mem_filter, hc, true_and, not_and, Classical.not_not] at hnot
    by_cases hc0 : c = 0
    · rw [hc0, basisF_zero, smul_zero]
    · dsimp only; rw [hnot hc0, zero_smul]

private lemma basisF_one_ne_zero : basisF 1 ≠ 0 := by
  classical
  let F : SL2C → ℂ := fun g =>
    if g.1 1 0 = 0 then 0 else if g.1 0 0 / g.1 1 0 = 1 then -g.1 1 0 else 0
  let φ : InducedModule →ₗ[ℂ] ℂ :=
    Submodule.liftQ inducedRel (Finsupp.linearCombination ℂ F) (by
      rw [inducedRel, Submodule.span_le]
      rintro _ ⟨g, b, rfl⟩
      change (Finsupp.linearCombination ℂ F)
        (Finsupp.single (g * b.1) 1 - dominantChar b • Finsupp.single g 1) = 0
      simp only [map_sub, map_smul, Finsupp.linearCombination_single, smul_eq_mul, sub_eq_zero]
      have hb0 : b.1.1 1 0 = 0 := b.2
      have hdet : b.1.1 0 0 * b.1.1 1 1 - b.1.1 0 1 * b.1.1 1 0 = 1 := by
        have hd := b.1.2
        rw [Matrix.det_fin_two] at hd
        exact hd
      have ht : b.1.1 0 0 ≠ 0 := by
        intro h0
        rw [h0, hb0] at hdet
        norm_num at hdet
      have h00 : (g * b.1).1 0 0 = g.1 0 0 * b.1.1 0 0 := by
        change (g.1 * b.1.1) 0 0 = _
        simp [Matrix.mul_apply, Fin.sum_univ_two, hb0]
      have h10 : (g * b.1).1 1 0 = g.1 1 0 * b.1.1 0 0 := by
        change (g.1 * b.1.1) 1 0 = _
        simp [Matrix.mul_apply, Fin.sum_univ_two, hb0]
      dsimp only [F, dominantChar]
      rw [h00, h10]
      by_cases hg10 : g.1 1 0 = 0
      · simp [hg10]
      · have hprod : g.1 1 0 * b.1.1 0 0 ≠ 0 := mul_ne_zero hg10 ht
        rw [if_neg hprod, if_neg hg10, mul_div_mul_right _ _ ht]
        by_cases hrat : g.1 0 0 / g.1 1 0 = 1
        · rw [if_pos hrat, if_pos hrat]; ring
        · simp [hrat])
  intro h0
  have hval : φ (basisF 1) = 0 := by rw [h0, map_zero]
  have hcalc : φ (basisF 1) = -1 := by
    simp only [basisF, mkElem, φ, map_sub, map_add, map_smul, Submodule.liftQ_apply,
      Finsupp.linearCombination_single, smul_eq_mul]
    have hF1 : F 1 = 0 := by
      dsimp only [F]
      have : (1 : SL2C).1 1 0 = 0 := by simp
      rw [if_pos this]
    have hFS : F matS = 0 := by
      dsimp only [F]
      have h1 : matS.1 1 0 = -1 := by simp [matS]
      have h0 : matS.1 0 0 = 0 := by simp [matS]
      rw [h1, h0]
      norm_num
    have hFUS : F (matU 1 * matS) = 1 := by
      dsimp only [F]
      have hmul : (matU 1 * matS).1 = (matU 1).1 * matS.1 := rfl
      have h1 : (matU 1 * matS).1 1 0 = -1 := by
        rw [hmul]; simp [matU, matS, Matrix.mul_apply, Fin.sum_univ_two]
      have h0 : (matU 1 * matS).1 0 0 = -1 := by
        rw [hmul]; simp [matU, matS, Matrix.mul_apply, Fin.sum_univ_two]
      rw [h1, h0]
      norm_num
    rw [hF1, hFS, hFUS]
    norm_num
  rw [hcalc] at hval
  norm_num at hval

private lemma exists_sq_eq_complex (h : ℂ) : ∃ t : ℂ, t ^ 2 = h := by
  set r : ℝ := Real.sqrt (h.re ^ 2 + h.im ^ 2)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = h.re ^ 2 + h.im ^ 2 := Real.sq_sqrt (by positivity)
  have hre_le_r : h.re ≤ r := by
    have h1 : h.re ^ 2 ≤ r ^ 2 := by linarith [sq_nonneg h.im]
    nlinarith [sq_abs h.re]
  have hneg_re_le_r : -h.re ≤ r := by
    have h1 : (-h.re) ^ 2 ≤ r ^ 2 := by linarith [sq_nonneg h.im]
    nlinarith [sq_abs h.re]
  set x : ℝ := Real.sqrt ((r + h.re) / 2)
  set y : ℝ := Real.sqrt ((r - h.re) / 2)
  have hx_nonneg : 0 ≤ x := Real.sqrt_nonneg _
  have hy_nonneg : 0 ≤ y := Real.sqrt_nonneg _
  have hx_sq : x ^ 2 = (r + h.re) / 2 := Real.sq_sqrt (by linarith)
  have hy_sq : y ^ 2 = (r - h.re) / 2 := Real.sq_sqrt (by linarith)
  have h2xy_sq : (2 * x * y) ^ 2 = h.im ^ 2 := by
    calc (2 * x * y) ^ 2 = 4 * x ^ 2 * y ^ 2 := by ring
      _ = 4 * ((r + h.re) / 2) * ((r - h.re) / 2) := by rw [hx_sq, hy_sq]
      _ = r ^ 2 - h.re ^ 2 := by ring
      _ = h.im ^ 2 := by linarith
  by_cases him : 0 ≤ h.im
  · refine ⟨⟨x, y⟩, ?_⟩
    have h2xy : 2 * x * y = h.im := by
      have : 0 ≤ 2 * x * y := by positivity
      nlinarith
    apply Complex.ext
    · simp only [sq, Complex.mul_re]
      linarith
    · simp only [sq, Complex.mul_im]
      linarith
  · refine ⟨⟨x, -y⟩, ?_⟩
    have him' : h.im ≤ 0 := le_of_not_ge him
    have h2xy : 2 * x * y = -h.im := by
      have : 0 ≤ 2 * x * y := by positivity
      nlinarith
    apply Complex.ext
    · simp only [sq, Complex.mul_re]
      linarith
    · simp only [sq, Complex.mul_im]
      linarith

private def diffOp (u : ℂ) (φ : ℂ → ℂ) (x : ℂ) : ℂ := φ (x + u) - φ x

private def iterDiff : List ℂ → (ℂ → ℂ) → (ℂ → ℂ)
  | [], φ => φ
  | u :: us, φ => iterDiff us (diffOp u φ)

private lemma iterDiff_eq_zero_of_sum_eq_zero :
    ∀ (m : ℕ) (c : Fin (m + 1) → ℂ), Function.Injective c →
      ∀ (φ : Fin (m + 1) → ℂ → ℂ),
        (∀ b h : ℂ, ∑ i : Fin (m + 1), φ i (b + h * c i) = 0) →
        ∀ (us : List ℂ), us.length = m → ∀ b : ℂ, iterDiff us (φ (Fin.last m)) b = 0 := by
  intro m
  induction m with
  | zero =>
    intro c _ φ hsum us hus b
    cases us with
    | nil =>
      have h0 := hsum b 0
      simpa [iterDiff] using h0
    | cons _ _ =>
      simp at hus
  | succ m ih =>
    intro c hc φ hsum us hus b
    cases us with
    | nil => simp at hus
    | cons u us' =>
      have hus' : us'.length = m := by simpa using hus
      have hne : c (Fin.last (m + 1)) - c 0 ≠ 0 := by
        apply sub_ne_zero.mpr
        intro heq
        have := hc heq
        exact (Fin.succ_ne_zero (Fin.last m)) this
      set k : ℂ := u / (c (Fin.last (m + 1)) - c 0)
      let c' : Fin (m + 1) → ℂ := fun j => c j.succ
      have hc' : Function.Injective c' := hc.comp (Fin.succ_injective _)
      let ψ : Fin (m + 1) → ℂ → ℂ := fun j z => diffOp (k * (c j.succ - c 0)) (φ j.succ) z
      have hsum' : ∀ b' h' : ℂ, ∑ j : Fin (m + 1), ψ j (b' + h' * c' j) = 0 := by
        intro b' h'
        have h1 := hsum (b' - k * c 0) (h' + k)
        have h2 := hsum b' h'
        rw [Fin.sum_univ_succ] at h1 h2
        have h0eq : (b' - k * c 0) + (h' + k) * c 0 = b' + h' * c 0 := by ring
        rw [h0eq] at h1
        have hsub :
            ∑ j : Fin (m + 1), φ j.succ ((b' - k * c 0) + (h' + k) * c j.succ) -
            ∑ j : Fin (m + 1), φ j.succ (b' + h' * c j.succ) = 0 := by
          have hdiff : (φ 0 (b' + h' * c 0) + ∑ j : Fin (m + 1), φ j.succ ((b' - k * c 0) + (h' + k) * c j.succ)) -
              (φ 0 (b' + h' * c 0) + ∑ j : Fin (m + 1), φ j.succ (b' + h' * c j.succ)) = 0 := by
            rw [h1, h2, sub_self]
          rw [add_sub_add_left_eq_sub] at hdiff
          exact hdiff
        rw [← Finset.sum_sub_distrib] at hsub
        convert hsub using 2 with j
        dsimp only [ψ, diffOp, c']
        congr 2
        ring
      have hlast : ψ (Fin.last m) = diffOp u (φ (Fin.last (m + 1))) := by
        ext z
        dsimp only [ψ, diffOp]
        have hfl : (Fin.last m).succ = Fin.last (m + 1) := rfl
        rw [hfl]
        have hku : k * (c (Fin.last (m + 1)) - c 0) = u := div_mul_cancel₀ u hne
        rw [hku]
      have hres := ih c' hc' ψ hsum' us' hus' b
      rw [hlast] at hres
      exact hres

private lemma poly_exists_shift_sub (Q : Polynomial ℂ) :
    ∀ (m : ℕ), (∀ d, m ≤ d → Q.coeff d = 0) →
      ∃ R : Polynomial ℂ, (∀ d, m + 1 ≤ d → R.coeff d = 0) ∧
        ∀ x : ℂ, R.eval (x + 1) - R.eval x = Q.eval x := by
  intro m
  induction m generalizing Q with
  | zero =>
    intro hQ
    refine ⟨0, fun _ _ => by simp, fun x => ?_⟩
    have hQz : Q = 0 := Polynomial.ext fun d => by
      simpa using hQ d (Nat.zero_le d)
    simp [hQz]
  | succ m ih =>
    intro hQ
    set a : ℂ := Q.coeff m
    set c : ℂ := a / ((m + 1 : ℕ) : ℂ)
    let P0 : Polynomial ℂ := Polynomial.C c * Polynomial.X ^ (m + 1)
    let D0 : Polynomial ℂ := P0.comp (Polynomial.X + 1) - P0
    have hD0_deg : ∀ d, m + 1 ≤ d → D0.coeff d = 0 := by
      intro d hd
      have h1 : P0.comp (Polynomial.X + 1) =
          Polynomial.C c * (Polynomial.X + 1) ^ (m + 1) := by
        simp [P0]
      have h2 : (Polynomial.X + 1 : Polynomial ℂ) ^ (m + 1) =
          ∑ k ∈ Finset.range (m + 2), Polynomial.C (((m + 1).choose k : ℕ) : ℂ) * Polynomial.X ^ k := by
        rw [add_pow]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [mul_comm]
      have hD0_eq : D0 =
          ∑ k ∈ Finset.range (m + 1),
            Polynomial.C (c * ((m + 1).choose k : ℂ)) * Polynomial.X ^ k := by
        dsimp only [D0]
        rw [h1, h2, Finset.sum_range_succ, mul_add]
        simp only [Nat.choose_self, Nat.cast_one, map_one, one_mul, P0, add_sub_cancel_right,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← mul_assoc, ← map_mul]
      rw [hD0_eq, Polynomial.finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro k hk
      rw [Polynomial.coeff_C_mul_X_pow]
      have hkd : d ≠ k := by
        have := Finset.mem_range.mp hk
        omega
      simp [hkd]
    have hD0_m : D0.coeff m = a := by
      have h1 : P0.comp (Polynomial.X + 1) =
          Polynomial.C c * (Polynomial.X + 1) ^ (m + 1) := by
        simp [P0]
      have h2 : (Polynomial.X + 1 : Polynomial ℂ) ^ (m + 1) =
          ∑ k ∈ Finset.range (m + 2), Polynomial.C (((m + 1).choose k : ℕ) : ℂ) * Polynomial.X ^ k := by
        rw [add_pow]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [mul_comm]
      have hD0_eq : D0 =
          ∑ k ∈ Finset.range (m + 1),
            Polynomial.C (c * ((m + 1).choose k : ℂ)) * Polynomial.X ^ k := by
        dsimp only [D0]
        rw [h1, h2, Finset.sum_range_succ, mul_add]
        simp only [Nat.choose_self, Nat.cast_one, map_one, one_mul, P0, add_sub_cancel_right,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← mul_assoc, ← map_mul]
      rw [hD0_eq, Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
      · simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte, Nat.choose_succ_self_right]
        have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        exact div_mul_cancel₀ a hm1
      · intro k _ hkm
        rw [Polynomial.coeff_C_mul_X_pow]
        simp [Ne.symm hkm]
      · intro hm
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm
    have hQ'_deg : ∀ d, m ≤ d → (Q - D0).coeff d = 0 := by
      intro d hd
      rw [Polynomial.coeff_sub]
      by_cases hdm : d = m
      · rw [hdm, hD0_m, sub_self]
      · have hd1 : m + 1 ≤ d := by omega
        rw [hQ d hd1, hD0_deg d hd1, sub_zero]
    rcases ih (Q - D0) hQ'_deg with ⟨R', hR'_deg, hR'_eval⟩
    refine ⟨P0 + R', ?_, ?_⟩
    · intro d hd
      rw [Polynomial.coeff_add, hR'_deg d (by omega), add_zero]
      have hP0 : P0.coeff d = 0 := by
        dsimp only [P0]
        rw [Polynomial.coeff_C_mul_X_pow]
        have : d ≠ m + 1 := by omega
        simp [this]
      exact hP0
    · intro x
      have hD0_eval : D0.eval x = P0.eval (x + 1) - P0.eval x := by
        simp [D0, Polynomial.eval_comp]
      have h1 := hR'_eval x
      rw [Polynomial.eval_sub, hD0_eval] at h1
      simp only [Polynomial.eval_add]
      rw [sub_eq_iff_eq_add] at h1
      rw [show Polynomial.eval (x + 1) P0 + Polynomial.eval (x + 1) R' -
          (Polynomial.eval x P0 + Polynomial.eval x R') =
          (Polynomial.eval (x + 1) R' - Polynomial.eval x R') +
          (Polynomial.eval (x + 1) P0 - Polynomial.eval x P0) by ring, h1]
      ring

private lemma int_eq_poly_of_iterDiff_zero :
    ∀ (m : ℕ) (f : ℤ → ℂ),
      (∀ (k : ℤ), iterDiff (List.replicate m (1 : ℂ)) (fun z => f ⌊z.re⌋) (k : ℂ) = 0) →
      ∃ P : Polynomial ℂ, (∀ d, m ≤ d → P.coeff d = 0) ∧ ∀ k : ℤ, f k = P.eval (k : ℂ) := by
  intro m
  induction m with
  | zero =>
    intro f hf
    refine ⟨0, fun _ _ => by simp, fun k => ?_⟩
    have hk := hf k
    simp [iterDiff] at hk
    simpa using hk
  | succ m ih =>
    intro f hf
    let g : ℤ → ℂ := fun k => f (k + 1) - f k
    have hg : ∀ (k : ℤ),
        iterDiff (List.replicate m (1 : ℂ)) (fun z => g ⌊z.re⌋) (k : ℂ) = 0 := by
      intro k
      have hk := hf k
      simp only [List.replicate_succ, iterDiff] at hk
      have hfun : diffOp (1 : ℂ) (fun z => f ⌊z.re⌋) = (fun z => g ⌊z.re⌋) := by
        ext z
        dsimp only [diffOp, g]
        have hre : (z + 1).re = z.re + 1 := by simp
        rw [hre, Int.floor_add_one]
      rw [hfun] at hk
      exact hk
    rcases ih g hg with ⟨Q, hQ_deg, hQ_eval⟩
    rcases poly_exists_shift_sub Q m hQ_deg with ⟨R, hR_deg, hR_eval⟩
    let c0 : ℂ := f 0 - R.eval 0
    refine ⟨R + Polynomial.C c0, ?_, ?_⟩
    · intro d hd
      rw [Polynomial.coeff_add, hR_deg d hd, zero_add]
      have hd0 : d ≠ 0 := by omega
      simp [Polynomial.coeff_C, hd0]
    · intro k
      have hconst : ∀ n : ℤ, f n - R.eval (n : ℂ) = c0 := by
        intro n
        induction n using Int.induction_on with
        | zero => simp [c0]
        | succ n ihn =>
          have hstep := hQ_eval (n : ℤ)
          have hRstep := hR_eval (n : ℂ)
          dsimp only [g] at hstep
          have hcast : ((n : ℤ) : ℂ) = (n : ℂ) := by simp
          rw [hcast] at ihn hstep
          push_cast
          calc f (↑n + 1) - R.eval (↑n + 1)
              = (f ↑n - R.eval ↑n) + (f (↑n + 1) - f ↑n) - (R.eval (↑n + 1) - R.eval ↑n) := by ring
            _ = c0 + Q.eval ↑n - Q.eval ↑n := by rw [ihn, hstep, hRstep]
            _ = c0 := by ring
        | pred n ihn =>
          have hstep := hQ_eval (-(n : ℤ) - 1)
          have hRstep := hR_eval ((-(n : ℤ) - 1 : ℤ) : ℂ)
          dsimp only [g] at hstep
          have h1 : (-(n : ℤ) - 1 + 1 : ℤ) = -(n : ℤ) := by ring
          rw [h1] at hstep
          have h2 : (((-(n : ℤ) - 1 : ℤ) : ℂ) + 1) = ((-(n : ℤ) : ℤ) : ℂ) := by
            push_cast; ring
          rw [h2] at hRstep
          calc f (-(n : ℤ) - 1) - R.eval ((-(n : ℤ) - 1 : ℤ) : ℂ)
              = (f (-(n : ℤ)) - R.eval ((-(n : ℤ) : ℤ) : ℂ)) - (f (-(n : ℤ)) - f (-(n : ℤ) - 1)) +
                  (R.eval ((-(n : ℤ) : ℤ) : ℂ) - R.eval ((-(n : ℤ) - 1 : ℤ) : ℂ)) := by ring
            _ = c0 - Q.eval ((-(n : ℤ) - 1 : ℤ) : ℂ) + Q.eval ((-(n : ℤ) - 1 : ℤ) : ℂ) := by
                rw [ihn, hstep, hRstep]
            _ = c0 := by ring
      have := hconst k
      simp only [Polynomial.eval_add, Polynomial.eval_C]
      rw [← this]
      ring

private lemma iterDiff_comp_mul (r : ℂ) (φ : ℂ → ℂ) :
    ∀ (us : List ℂ) (x : ℂ),
      iterDiff us (fun z => φ (r * z)) x = iterDiff (us.map (r * ·)) φ (r * x) := by
  intro us
  induction us generalizing φ with
  | nil => intro x; rfl
  | cons u us ih =>
    intro x
    simp only [List.map_cons, iterDiff]
    have h : diffOp u (fun z => φ (r * z)) = (fun z => diffOp (r * u) φ (r * z)) := by
      ext z
      dsimp only [diffOp]
      rw [mul_add]
    rw [h]
    exact ih (diffOp (r * u) φ) x

private lemma rat_eq_poly_of_iterDiff_zero (m : ℕ) (φ : ℂ → ℂ) (z : ℂ)
    (hφ : ∀ (us : List ℂ), us.length = m → ∀ b : ℂ, iterDiff us φ b = 0) :
    ∃ P : Polynomial ℂ, (∀ d, m ≤ d → P.coeff d = 0) ∧ ∀ q : ℚ, φ ((q : ℂ) * z) = P.eval (q : ℂ) := by
  have hZ : ∀ (N : ℕ), N ≠ 0 →
      ∃ P : Polynomial ℂ, (∀ d, m ≤ d → P.coeff d = 0) ∧
        ∀ k : ℤ, φ (((k : ℂ) / (N : ℂ)) * z) = P.eval (k : ℂ) := by
    intro N hN
    let f : ℤ → ℂ := fun k => φ (((k : ℂ) / (N : ℂ)) * z)
    have hf : ∀ (k : ℤ),
        iterDiff (List.replicate m (1 : ℂ)) (fun w => f ⌊w.re⌋) (k : ℂ) = 0 := by
      intro k
      have heq : ∀ (us : List ℕ) (w : ℤ),
          iterDiff (us.map (fun _ => (1 : ℂ))) (fun y => f ⌊y.re⌋) (w : ℂ) =
          iterDiff (us.map (fun _ => (1 : ℂ))) (fun y => φ ((y / (N : ℂ)) * z)) (w : ℂ) := by
        intro us
        induction us with
        | nil =>
          intro w
          simp [iterDiff, f]
        | cons _ us' ih =>
          intro w
          simp only [List.map_cons, iterDiff]
          have hshift : ∀ (g : ℂ → ℂ) (l : List ℂ) (x : ℂ),
              iterDiff l (diffOp 1 g) x = iterDiff l g (x + 1) - iterDiff l g x := by
            intro g l
            induction l generalizing g with
            | nil => intro x; rfl
            | cons v l' ihl =>
              intro x
              simp only [iterDiff]
              have hcomm : diffOp v (diffOp 1 g) = diffOp 1 (diffOp v g) := by
                ext y; dsimp only [diffOp]; ring_nf
              rw [hcomm, ihl (diffOp v g) x]
          rw [hshift, hshift]
          have h1 := ih (w + 1)
          have h2 := ih w
          push_cast at h1
          rw [h1, h2]
      have hrep : List.replicate m (1 : ℂ) = (List.replicate m (0 : ℕ)).map (fun _ => (1 : ℂ)) := by
        simp
      rw [hrep, heq, ← hrep]
      have hmul : (fun y : ℂ => φ ((y / (N : ℂ)) * z)) = (fun y : ℂ => φ ((z / (N : ℂ)) * y)) := by
        ext y; ring_nf
      rw [hmul, iterDiff_comp_mul]
      exact hφ _ (by simp) _
    exact int_eq_poly_of_iterDiff_zero m f hf
  rcases hZ 1 one_ne_zero with ⟨P1, hP1_deg, hP1_eval⟩
  refine ⟨P1, hP1_deg, ?_⟩
  intro q
  have hden : q.den ≠ 0 := q.den_nz
  rcases hZ q.den hden with ⟨PN, _, hPN_eval⟩
  have hcomp : PN.comp (Polynomial.C (q.den : ℂ) * Polynomial.X) = P1 := by
    apply sub_eq_zero.mp
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hsub : Set.range (fun k : ℤ => (k : ℂ)) ⊆
        {x : ℂ | (PN.comp (Polynomial.C (q.den : ℂ) * Polynomial.X) - P1).IsRoot x} := by
      rintro _ ⟨k, rfl⟩
      change (PN.comp (Polynomial.C (q.den : ℂ) * Polynomial.X) - P1).IsRoot (k : ℂ)
      simp only [Polynomial.IsRoot, Polynomial.eval_sub,
        Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        sub_eq_zero]
      have h1 := hPN_eval ((q.den : ℤ) * k)
      have h2 := hP1_eval k
      have hdenC : (q.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hden
      have hq1 : ((((q.den : ℤ) * k : ℤ) : ℂ) / (q.den : ℂ)) * z = (k : ℂ) * z := by
        push_cast; field_simp [hdenC]
      have hq2 : (((k : ℂ) / ((1 : ℕ) : ℂ)) * z) = (k : ℂ) * z := by simp
      rw [hq1] at h1
      rw [hq2] at h2
      push_cast at h1
      rw [← h1, h2]
    exact (Set.infinite_range_of_injective Int.cast_injective).mono hsub
  have hq_eq : (q : ℂ) = (q.num : ℂ) / (q.den : ℂ) := by
    exact_mod_cast (Rat.num_div_den q).symm
  have hev := hPN_eval q.num
  rw [← hq_eq] at hev
  rw [hev, ← hcomp, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, hq_eq]
  have hdenC : (q.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hden
  rw [mul_div_cancel₀ _ hdenC]

private lemma poly_eq_zero_of_inv_relation (m : ℕ) (z : ℂ) (hz : z ≠ 0)
    (P R : Polynomial ℂ)
    (hP_deg : ∀ d, m ≤ d → P.coeff d = 0)
    (hP0 : P.eval 0 = 0)
    (hR0 : R.eval 0 = 0)
    (hrel : ∀ q : ℚ, q ≠ 0 → R.eval (q : ℂ) = (q : ℂ) * z⁻¹ * P.eval (q : ℂ)⁻¹) :
    P = 0 := by
  let S_poly : Polynomial ℂ :=
    Polynomial.C z⁻¹ * ∑ j ∈ Finset.Ico 1 m, Polynomial.C (P.coeff j) * Polynomial.X ^ (m + 1 - j)
  have hpoly_eq : Polynomial.X ^ m * R = S_poly := by
    apply sub_eq_zero.mp
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hsub : Set.range (fun n : ℕ => ((n + 1 : ℕ) : ℂ)) ⊆
        {x : ℂ | (Polynomial.X ^ m * R - S_poly).IsRoot x} := by
      rintro _ ⟨n, rfl⟩
      change (Polynomial.X ^ m * R - S_poly).IsRoot ((n + 1 : ℕ) : ℂ)
      simp only [Polynomial.IsRoot, Polynomial.eval_sub, sub_eq_zero]
      set q : ℚ := ((n + 1 : ℕ) : ℚ)
      have hq : q ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hqC : (q : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hq
      have hcast : ((n + 1 : ℕ) : ℂ) = (q : ℂ) := by simp [q]
      rw [hcast, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, hrel q hq]
      have hP_eval : P.eval (q : ℂ)⁻¹ = ∑ j ∈ Finset.Ico 1 m, P.coeff j * ((q : ℂ)⁻¹) ^ j := by
        by_cases hPz : P = 0
        · simp [hPz]
        · have hdeg : P.natDegree < m := by
            by_contra hge
            have hle : m ≤ P.natDegree := Nat.le_of_not_lt hge
            exact Polynomial.leadingCoeff_ne_zero.mpr hPz (hP_deg P.natDegree hle)
          rw [Polynomial.eval_eq_sum_range' hdeg]
          cases m with
          | zero => omega
          | succ m' =>
            rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos m')]
            have hc0 : P.coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero]; exact hP0
            simp [hc0]
      dsimp only [S_poly]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum, hP_eval]
      have hleft : (q : ℂ) ^ m * ((q : ℂ) * z⁻¹ * ∑ j ∈ Finset.Ico 1 m, P.coeff j * ((q : ℂ)⁻¹) ^ j) =
          z⁻¹ * ∑ j ∈ Finset.Ico 1 m, P.coeff j * ((q : ℂ) ^ (m + 1) * ((q : ℂ)⁻¹) ^ j) := by
        rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hleft, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      have hjm : j ≤ m + 1 := by
        have := (Finset.mem_Ico.mp hj).2
        omega
      have hpow : (q : ℂ) ^ (m + 1) * ((q : ℂ)⁻¹) ^ j = (q : ℂ) ^ (m + 1 - j) := by
        rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero j hqC), ← pow_add,
          Nat.sub_add_cancel hjm]
      rw [hpow]
    have hinj : Function.Injective (fun n : ℕ => ((n + 1 : ℕ) : ℂ)) := by
      intro a b hab
      have : a + 1 = b + 1 := Nat.cast_injective hab
      omega
    exact (Set.infinite_range_of_injective hinj).mono hsub
  apply Polynomial.ext
  intro j
  rw [Polynomial.coeff_zero]
  by_cases hj0 : j = 0
  · rw [hj0, Polynomial.coeff_zero_eq_eval_zero]; exact hP0
  · by_cases hjm : m ≤ j
    · exact hP_deg j hjm
    · have hj_mem : j ∈ Finset.Ico 1 m := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hcoeff := congrArg (fun p : Polynomial ℂ => p.coeff (m + 1 - j)) hpoly_eq
      have hlhs : (Polynomial.X ^ m * R).coeff (m + 1 - j) = 0 := by
        rw [Polynomial.coeff_X_pow_mul']
        split_ifs with hle
        · have hsub : m + 1 - j - m = 0 := by omega
          rw [hsub, Polynomial.coeff_zero_eq_eval_zero]; exact hR0
        · rfl
      have hrhs : S_poly.coeff (m + 1 - j) = z⁻¹ * P.coeff j := by
        dsimp only [S_poly]
        rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
        · simp
        · intro k hk hkj
          rw [Polynomial.coeff_C_mul_X_pow]
          have hne : m + 1 - j ≠ m + 1 - k := by
            have hj2 := (Finset.mem_Ico.mp hj_mem).2
            have hk2 := (Finset.mem_Ico.mp hk).2
            omega
          simp [hne]
        · intro hnot
          exact absurd hj_mem hnot
      rw [hlhs, hrhs] at hcoeff
      exact (mul_eq_zero.mp hcoeff.symm).resolve_left (inv_ne_zero hz)

theorem OMA.solution : type_of% @OMA.S_mo_499965.main := by
  constructor
  · intro hbot
    have hmem : basisF 1 ∈ kernelSubmodule := basisF_mem_ker 1
    rw [hbot, Submodule.mem_bot] at hmem
    exact basisF_one_ne_zero hmem
  · intro K hK_le hK_inv
    by_cases hbot : K = ⊥
    · left; exact hbot
    · right
      by_contra hne
      have hlt : K.comap kernelSubmodule.subtype < ⊤ := by
        refine lt_of_le_of_ne le_top ?_
        intro htop
        apply hne
        apply le_antisymm hK_le
        intro x hx
        have : (⟨x, hx⟩ : kernelSubmodule) ∈ K.comap kernelSubmodule.subtype := by
          rw [htop]; trivial
        exact this
      rcases Submodule.exists_le_ker_of_lt_top (K.comap kernelSubmodule.subtype) hlt with
        ⟨Λ, hΛ_ne, hΛ_ker⟩
      have hΛ_K : ∀ x : InducedModule, ∀ hx : x ∈ K, Λ ⟨x, hK_le hx⟩ = 0 := by
        intro x hx
        have : (⟨x, hK_le hx⟩ : kernelSubmodule) ∈ LinearMap.ker Λ := hΛ_ker hx
        exact this
      have hK_nonempty : ∃ ξ ∈ K, ξ ≠ 0 := by
        by_contra hall
        apply hbot
        rw [Submodule.eq_bot_iff]
        intro x hx
        by_contra hx0
        exact hall ⟨x, hx, hx0⟩
      rcases hK_nonempty with ⟨ξ, hξ_K, hξ_ne⟩
      rcases exists_basisF_repr ξ (hK_le hξ_K) with ⟨S, a, hS_prop, hξ_eq⟩
      have hS_nonempty : S.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, Finset.sum_empty] at hξ_eq
        exact hξ_ne hξ_eq
      set m : ℕ := S.card
      have hm_pos : 0 < m := Finset.card_pos.mpr hS_nonempty
      let e : Fin m ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
      let cVec : Fin (m + 1) → ℂ :=
        Fin.cons (0 : ℂ) (fun i : Fin m => (e i).1)
      have hcVec_inj : Function.Injective cVec := by
        intro i j
        refine Fin.cases ?_ (fun i' => ?_) i
        · refine Fin.cases (fun _ => rfl) (fun j' hij => ?_) j
          simp only [cVec, Fin.cons_zero, Fin.cons_succ] at hij
          exact absurd hij.symm (hS_prop (e j').1 (e j').2).1
        · refine Fin.cases (fun hij => ?_) (fun j' hij => ?_) j
          · simp only [cVec, Fin.cons_zero, Fin.cons_succ] at hij
            exact absurd hij (hS_prop (e i').1 (e i').2).1
          · simp only [cVec, Fin.cons_succ] at hij
            congr 1
            exact e.injective (Subtype.ext hij)
      let aVec : Fin (m + 1) → ℂ :=
        Fin.cons (-(∑ i : Fin m, a (e i).1)) (fun i : Fin m => a (e i).1)
      let ψ : ℂ → ℂ := fun c => Λ ⟨basisF c, basisF_mem_ker c⟩
      let ψs : ℂ → ℂ := fun c => Λ ⟨act matS (basisF c), by
        have := basisF_mem_ker c
        by_cases hc : c = 0
        · rw [hc, basisF_zero, map_zero]; exact kernelSubmodule.zero_mem
        · rw [act_matS_basisF c hc]; exact kernelSubmodule.smul_mem _ (basisF_mem_ker _)⟩
      have hψ_diff_eq : ∀ (g : SL2C) (hg : ∀ c, act g (basisF c) ∈ kernelSubmodule)
          (b h : ℂ),
          ∑ i : Fin (m + 1),
            aVec i * Λ ⟨act g (basisF (b + h * cVec i)), hg (b + h * cVec i)⟩ = 0 := by
        intro g hg b h
        by_cases hh : h = 0
        · subst hh
          have hcongr : ∀ i : Fin (m + 1),
              Λ ⟨act g (basisF (b + 0 * cVec i)), hg (b + 0 * cVec i)⟩ =
              Λ ⟨act g (basisF b), hg b⟩ :=
            fun i => congrArg Λ (Subtype.ext (by simp))
          simp_rw [hcongr]
          rw [← Finset.sum_mul]
          have hsum_a : ∑ i : Fin (m + 1), aVec i = 0 := by
            rw [Fin.sum_univ_succ]
            simp [aVec]
          rw [hsum_a, zero_mul]
        · rcases exists_sq_eq_complex h with ⟨t, ht_sq⟩
          have ht : t ≠ 0 := by
            intro ht0
            rw [ht0, zero_pow (by norm_num)] at ht_sq
            exact hh ht_sq.symm
          have hmem : act g (act (matU b) (act (matH t ht) ξ)) ∈ K :=
            hK_inv g _ (hK_inv (matU b) _ (hK_inv (matH t ht) _ hξ_K))
          have hzero := hΛ_K _ hmem
          have hcalc : act g (act (matU b) (act (matH t ht) ξ)) =
              t⁻¹ • ∑ i : Fin m, a (e i).1 •
                (act g (basisF (b + h * (e i).1)) - act g (basisF b)) := by
            rw [hξ_eq]
            simp only [map_sum, map_smul, act_matH_basisF t ht, act_matU_basisF, map_sub]
            have hcomm : ∑ x ∈ S, a x • t⁻¹ • (act g (basisF (b + x * t ^ 2)) - act g (basisF b)) =
                t⁻¹ • ∑ x ∈ S, a x • (act g (basisF (b + x * t ^ 2)) - act g (basisF b)) := by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun x _ => smul_comm (a x) t⁻¹ _
            rw [hcomm]
            congr 1
            symm
            rw [e.sum_comp (fun x : S => a x.1 • (act g (basisF (b + h * x.1)) - act g (basisF b)))]
            rw [Finset.sum_coe_sort S (fun c => a c • (act g (basisF (b + h * c)) - act g (basisF b)))]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [← ht_sq, mul_comm]
          have hsub : (⟨act g (act (matU b) (act (matH t ht) ξ)), hK_le hmem⟩ : kernelSubmodule) =
              t⁻¹ • ∑ i : Fin m, a (e i).1 •
                (⟨act g (basisF (b + h * (e i).1)), hg _⟩ - ⟨act g (basisF b), hg _⟩) := by
            apply Subtype.ext
            simpa [Submodule.coe_sum] using hcalc
          rw [hsub, map_smul, smul_eq_mul, map_sum] at hzero
          have hsum0 := (mul_eq_zero.mp hzero).resolve_left (inv_ne_zero ht)
          rw [Fin.sum_univ_succ]
          simp only [aVec, cVec, Fin.cons_zero, Fin.cons_succ, mul_zero, add_zero]
          simp only [map_smul, map_sub, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
            ← Finset.sum_mul] at hsum0
          rw [neg_mul, add_comm, ← sub_eq_add_neg]
          exact hsum0
      have hψ_iter : ∀ (us : List ℂ), us.length = m → ∀ b : ℂ, iterDiff us ψ b = 0 := by
        intro us hus b
        have hlast_ne : aVec (Fin.last m) ≠ 0 := by
          have : Fin.last m = Fin.succ ⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩ := by
            ext; simp; omega
          rw [this]
          simp only [aVec, Fin.cons_succ]
          exact (hS_prop _ (e _).2).2
        have hact1 : ∀ c, act 1 (basisF c) = basisF c := fun c => by
          simp only [basisF, map_sub, map_add, map_smul, act_mkElem, one_mul]
        have hg1 : ∀ c, act 1 (basisF c) ∈ kernelSubmodule := fun c => by
          rw [hact1 c]; exact basisF_mem_ker c
        have h := iterDiff_eq_zero_of_sum_eq_zero m cVec hcVec_inj
          (fun i z => aVec i * ψ z) (fun b' h' => by
            have heq := hψ_diff_eq 1 hg1 b' h'
            convert heq using 2 with i
            congr 1
            exact congrArg Λ (Subtype.ext (hact1 _).symm))
          us hus b
        have hsmul : ∀ (l : List ℂ) (k : ℂ) (f : ℂ → ℂ) (x : ℂ),
            iterDiff l (fun z => k * f z) x = k * iterDiff l f x := by
          intro l
          induction l with
          | nil => intro _ _ _; rfl
          | cons v l' ihl =>
            intro k f x
            simp only [iterDiff]
            have : diffOp v (fun z => k * f z) = (fun z => k * diffOp v f z) := by
              ext y; dsimp only [diffOp]; ring
            rw [this, ihl]
        rw [hsmul] at h
        exact (mul_eq_zero.mp h).resolve_left hlast_ne
      have hψs_iter : ∀ (us : List ℂ), us.length = m → ∀ b : ℂ, iterDiff us ψs b = 0 := by
        intro us hus b
        have hlast_ne : aVec (Fin.last m) ≠ 0 := by
          have : Fin.last m = Fin.succ ⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩ := by
            ext; simp; omega
          rw [this]
          simp only [aVec, Fin.cons_succ]
          exact (hS_prop _ (e _).2).2
        have h := iterDiff_eq_zero_of_sum_eq_zero m cVec hcVec_inj
          (fun i z => aVec i * ψs z) (fun b' h' => by
            simpa [ψs] using hψ_diff_eq matS (fun c => by
              by_cases hc : c = 0
              · rw [hc, basisF_zero, map_zero]; exact kernelSubmodule.zero_mem
              · rw [act_matS_basisF c hc]; exact kernelSubmodule.smul_mem _ (basisF_mem_ker _)) b' h')
          us hus b
        have hsmul : ∀ (l : List ℂ) (k : ℂ) (f : ℂ → ℂ) (x : ℂ),
            iterDiff l (fun z => k * f z) x = k * iterDiff l f x := by
          intro l
          induction l with
          | nil => intro _ _ _; rfl
          | cons v l' ihl =>
            intro k f x
            simp only [iterDiff]
            have : diffOp v (fun z => k * f z) = (fun z => k * diffOp v f z) := by
              ext y; dsimp only [diffOp]; ring
            rw [this, ihl]
        rw [hsmul] at h
        exact (mul_eq_zero.mp h).resolve_left hlast_ne
      have hψ_zero : ∀ z : ℂ, ψ z = 0 := by
        intro z
        by_cases hz : z = 0
        · rw [hz]
          dsimp only [ψ]
          have : (⟨basisF 0, basisF_mem_ker 0⟩ : kernelSubmodule) = 0 := by
            apply Subtype.ext; exact basisF_zero
          rw [this, map_zero]
        · rcases rat_eq_poly_of_iterDiff_zero m ψ z hψ_iter with ⟨P, hP_deg, hP_eval⟩
          rcases rat_eq_poly_of_iterDiff_zero m ψs (-z⁻¹) hψs_iter with ⟨R, _, hR_eval⟩
          have hP0 : P.eval 0 = 0 := by
            have := hP_eval 0
            simp only [Rat.cast_zero, zero_mul] at this
            rw [← this]
            dsimp only [ψ]
            have : (⟨basisF 0, basisF_mem_ker 0⟩ : kernelSubmodule) = 0 := by
              apply Subtype.ext; exact basisF_zero
            rw [this, map_zero]
          have hR0 : R.eval 0 = 0 := by
            have := hR_eval 0
            simp only [Rat.cast_zero, zero_mul] at this
            rw [← this]
            dsimp only [ψs]
            have h0m : act matS (basisF 0) ∈ kernelSubmodule := by
              rw [basisF_zero, map_zero]; exact kernelSubmodule.zero_mem
            have : (⟨act matS (basisF 0), h0m⟩ : kernelSubmodule) = 0 := by
              apply Subtype.ext; simp [basisF_zero]
            rw [this, map_zero]
          have hrel : ∀ q : ℚ, q ≠ 0 → R.eval (q : ℂ) = (q : ℂ) * z⁻¹ * P.eval (q : ℂ)⁻¹ := by
            intro q hq
            have hqC : (q : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hq
            have hqz : (q : ℂ) * (-z⁻¹) ≠ 0 := mul_ne_zero hqC (neg_ne_zero.mpr (inv_ne_zero hz))
            rw [← hR_eval q]
            have hinv : (-( (q : ℂ) * (-z⁻¹) )⁻¹) = ((q⁻¹ : ℚ) : ℂ) * z := by
              push_cast
              field_simp [hqC, hz]
            have hPe := hP_eval q⁻¹
            rw [← hinv] at hPe
            have hψs_eq : ψs ((q : ℂ) * (-z⁻¹)) =
                ((q : ℂ) * z⁻¹) * ψ (-((q : ℂ) * (-z⁻¹))⁻¹) := by
              dsimp only [ψs, ψ]
              have hact := act_matS_basisF ((q : ℂ) * (-z⁻¹)) hqz
              have hm1 : act matS (basisF ((q : ℂ) * (-z⁻¹))) ∈ kernelSubmodule := by
                rw [act_matS_basisF _ hqz]; exact kernelSubmodule.smul_mem _ (basisF_mem_ker _)
              have hsub : (⟨act matS (basisF ((q : ℂ) * (-z⁻¹))), hm1⟩ : kernelSubmodule) =
                  (-((q : ℂ) * (-z⁻¹))) • ⟨basisF (-((q : ℂ) * (-z⁻¹))⁻¹), basisF_mem_ker _⟩ := by
                apply Subtype.ext; exact hact
              rw [hsub, map_smul, smul_eq_mul]
              ring
            rw [hψs_eq, hPe]
            simp
          have hP_zero := poly_eq_zero_of_inv_relation m z hz P R hP_deg hP0 hR0 hrel
          have := hP_eval 1
          simp only [Rat.cast_one, one_mul, hP_zero, Polynomial.eval_zero] at this
          exact this
      apply hΛ_ne
      ext ⟨x, hx⟩
      rcases exists_basisF_repr x hx with ⟨Sx, ax, _, hx_eq⟩
      have hsub : (⟨x, hx⟩ : kernelSubmodule) =
          ∑ c ∈ Sx, ax c • ⟨basisF c, basisF_mem_ker c⟩ := by
        apply Subtype.ext
        simpa [Submodule.coe_sum] using hx_eq
      rw [hsub, map_sum, LinearMap.zero_apply]
      apply Finset.sum_eq_zero
      intro c _
      rw [map_smul, smul_eq_mul]
      have := hψ_zero c
      dsimp only [ψ] at this
      rw [this, mul_zero]

end
