import OMAStatements.S_mo_149377

-- === CompactOps.lean ===
/-!
# Compact Operators on `ℓ²(X)` as a Simple `NonUnitalCStarAlgebra`

Constructs `CompactAlg X : Type u` as the norm-closure of finite-support operators on
`Hilb X := lp (fun _ : X => ℂ) 2`, equips it with `NonUnitalCStarAlgebra`, proves simplicity,
finite-support norm approximation, and an injective group homomorphism
`Equiv.Perm X →* (CompactAlg X ≃⋆ₐ[ℂ] CompactAlg X)`.
-/

namespace MO149377

universe u

open scoped ComplexOrder BigOperators

section HilbertBasics

variable (X : Type u)

/-- The Hilbert space `ℓ²(X, ℂ)` in universe `u`. -/
noncomputable abbrev Hilb := lp (fun _ : X => ℂ) 2

variable {X}

/-- Orthonormal basis vector `e_x ∈ ℓ²(X)`. -/
noncomputable def basisVec [DecidableEq X] (x : X) : Hilb X :=
  lp.single 2 x (1 : ℂ)

lemma basisVec_apply [DecidableEq X] (x y : X) :
    ((basisVec x : Hilb X) y : ℂ) = if y = x then 1 else 0 := by
  dsimp only [basisVec]
  rw [lp.single_apply]
  by_cases h : y = x
  · subst h; simp
  · simp [h]

lemma norm_basisVec [DecidableEq X] (x : X) : ‖basisVec x‖ = 1 := by
  dsimp only [basisVec]
  rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2)]
  simp

lemma inner_basisVec_left [DecidableEq X] (x : X) (v : Hilb X) :
    inner ℂ (basisVec x) v = (v x : ℂ) := by
  dsimp only [basisVec]
  rw [lp.inner_single_left]
  simp

lemma inner_basisVec_right [DecidableEq X] (x : X) (v : Hilb X) :
    inner ℂ v (basisVec x) = star (v x : ℂ) := by
  dsimp only [basisVec]
  rw [lp.inner_single_right]
  simp [RCLike.inner_apply]

/-- Continuous coordinate functional `v ↦ v x` on `ℓ²(X)`. -/
noncomputable def coordCLM [DecidableEq X] (x : X) : Hilb X →L[ℂ] ℂ :=
  innerSL ℂ (basisVec x)

lemma coordCLM_apply [DecidableEq X] (x : X) (v : Hilb X) :
    coordCLM x v = (v x : ℂ) := by
  dsimp only [coordCLM]
  rw [innerSL_apply_apply]
  exact inner_basisVec_left x v

/-- Matrix entry `⟨e_x, T e_y⟩ = (T e_y) x : ℂ` with explicit `ℂ` codomain. -/
noncomputable def opEntry [DecidableEq X] (T : Hilb X →L[ℂ] Hilb X) (x y : X) : ℂ :=
  coordCLM x (T (basisVec y))

lemma opEntry_eq [DecidableEq X] (T : Hilb X →L[ℂ] Hilb X) (x y : X) :
    opEntry T x y = ((T (basisVec y) : Hilb X) x : ℂ) :=
  coordCLM_apply x (T (basisVec y))

/-- Rank-one matrix unit `E x y : v ↦ (v y) • e_x`. -/
noncomputable def matUnit [DecidableEq X] (x y : X) : Hilb X →L[ℂ] Hilb X :=
  (coordCLM y).smulRight (basisVec x)

lemma matUnit_apply [DecidableEq X] (x y : X) (v : Hilb X) :
    matUnit x y v = (v y : ℂ) • basisVec x := by
  simp [matUnit, coordCLM_apply]

lemma matUnit_apply_basisVec [DecidableEq X] (x y z : X) :
    matUnit x y (basisVec z) = if z = y then basisVec x else 0 := by
  rw [matUnit_apply, basisVec_apply]
  by_cases h : y = z
  · subst h; simp
  · have h' : z ≠ y := Ne.symm h
    simp [h, h']

lemma opEntry_matUnit [DecidableEq X] (a b x y : X) :
    opEntry (matUnit a b) x y = if x = a ∧ y = b then 1 else 0 := by
  rw [opEntry_eq, matUnit_apply_basisVec]
  by_cases hy : y = b
  · subst hy
    rw [if_pos rfl, basisVec_apply]
    by_cases hx : x = a
    · subst hx; simp
    · simp [hx]
  · rw [if_neg hy]
    have hnot : ¬ (x = a ∧ y = b) := fun h => hy h.2
    rw [if_neg hnot]; rfl

lemma matUnit_mul [DecidableEq X] (a b c d : X) :
    matUnit a b * matUnit c d = if b = c then matUnit a d else 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  change matUnit a b (matUnit c d v) = (if b = c then matUnit a d else 0) v
  rw [matUnit_apply, matUnit_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, basisVec_apply]
  by_cases h : b = c
  · subst h; simp [matUnit_apply]
  · simp [h]

lemma star_matUnit [DecidableEq X] (x y : X) :
    star (matUnit x y) = matUnit y x := by
  change ContinuousLinearMap.adjoint (matUnit x y) = matUnit y x
  refine ContinuousLinearMap.ext fun v => ?_
  refine ext_inner_left ℂ fun u => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  rw [matUnit_apply, matUnit_apply, inner_smul_right, inner_smul_left]
  rw [inner_basisVec_right, inner_basisVec_left]
  simp [mul_comm]

lemma op_mul_matUnit_left_right [DecidableEq X] (T : Hilb X →L[ℂ] Hilb X) (a x₀ y₀ b : X) :
    matUnit a x₀ * T * matUnit y₀ b = opEntry T x₀ y₀ • matUnit a b := by
  refine ContinuousLinearMap.ext fun v => ?_
  change matUnit a x₀ (T (matUnit y₀ b v)) = opEntry T x₀ y₀ • matUnit a b v
  rw [opEntry_eq, matUnit_apply, matUnit_apply, map_smul, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, matUnit_apply, smul_smul, mul_comm]

/-- Finite-set orthogonal projection `P F = ∑_{x ∈ F} E x x`. -/
noncomputable def finProj [DecidableEq X] (F : Finset X) : Hilb X →L[ℂ] Hilb X :=
  ∑ x ∈ F, matUnit x x

lemma finProj_apply [DecidableEq X] (F : Finset X) (v : Hilb X) :
    finProj F v = ∑ x ∈ F, (v x : ℂ) • basisVec x := by
  simp [finProj, matUnit_apply]

lemma lp_sum_apply {ι : Type*} (s : Finset ι) (f : ι → Hilb X) (z : X) :
    ((∑ i ∈ s, f i : Hilb X) z : ℂ) = ∑ i ∈ s, ((f i : Hilb X) z : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change ((f a : Hilb X) z : ℂ) + ((∑ i ∈ s, f i : Hilb X) z : ℂ) = _
    rw [ih]

lemma finProj_apply_coord [DecidableEq X] (F : Finset X) (v : Hilb X) (z : X) :
    ((finProj F v : Hilb X) z : ℂ) = if z ∈ F then (v z : ℂ) else 0 := by
  rw [finProj_apply, lp_sum_apply]
  have hterm : ∀ x ∈ F, ((((v x : ℂ) • basisVec x : Hilb X) z) : ℂ) =
      if z = x then (v x : ℂ) else 0 := by
    intro x _
    change (v x : ℂ) * ((basisVec x : Hilb X) z : ℂ) = _
    rw [basisVec_apply]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm]
  by_cases hz : z ∈ F
  · rw [if_pos hz, Finset.sum_eq_single z]
    · simp
    · intro x _ hxz; simp [Ne.symm hxz]
    · intro h; exact (h hz).elim
  · rw [if_neg hz]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hzx : z ≠ x := fun h => hz (h ▸ hx)
    rw [if_neg hzx]

lemma star_finProj [DecidableEq X] (F : Finset X) : star (finProj F) = finProj F := by
  simp [finProj, star_matUnit]

lemma finProj_mul_finProj_of_subset [DecidableEq X] {F₁ F₂ : Finset X} (h : F₁ ⊆ F₂) :
    finProj F₂ * finProj F₁ = finProj F₁ := by
  refine ContinuousLinearMap.ext fun v => lp.ext (funext fun z => ?_)
  change ((finProj F₂ (finProj F₁ v) : Hilb X) z : ℂ) = ((finProj F₁ v : Hilb X) z : ℂ)
  rw [finProj_apply_coord, finProj_apply_coord]
  by_cases hz : z ∈ F₁
  · rw [if_pos (h hz), if_pos hz]
  · rw [if_neg hz]; split_ifs <;> rfl

lemma finProj_mul_finProj_of_subset_right [DecidableEq X] {F₁ F₂ : Finset X} (h : F₁ ⊆ F₂) :
    finProj F₁ * finProj F₂ = finProj F₁ := by
  refine ContinuousLinearMap.ext fun v => lp.ext (funext fun z => ?_)
  change ((finProj F₁ (finProj F₂ v) : Hilb X) z : ℂ) = ((finProj F₁ v : Hilb X) z : ℂ)
  rw [finProj_apply_coord, finProj_apply_coord, finProj_apply_coord]
  by_cases hz : z ∈ F₁
  · simp [hz, h hz]
  · simp [hz]

lemma finProj_idem [DecidableEq X] (F : Finset X) : finProj F * finProj F = finProj F :=
  finProj_mul_finProj_of_subset (Finset.Subset.refl F)

lemma norm_finProj_apply_le [DecidableEq X] (F : Finset X) (v : Hilb X) :
    ‖finProj F v‖ ≤ ‖v‖ := by
  have h1 : ‖finProj F v‖ ^ (2 : ℝ) = ∑' z : X, ‖((finProj F v : Hilb X) z : ℂ)‖ ^ (2 : ℝ) := by
    simpa using lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) (finProj F v)
  have h2 : ‖v‖ ^ (2 : ℝ) = ∑' z : X, ‖(v z : ℂ)‖ ^ (2 : ℝ) := by
    simpa using lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) v
  have hle : ‖finProj F v‖ ^ (2 : ℝ) ≤ ‖v‖ ^ (2 : ℝ) := by
    rw [h1, h2]
    have hsum1 : Summable fun z : X => ‖((finProj F v : Hilb X) z : ℂ)‖ ^ (2 : ℝ) := by
      simpa using (lp.memℓp (finProj F v)).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
    have hsum2 : Summable fun z : X => ‖(v z : ℂ)‖ ^ (2 : ℝ) := by
      simpa using (lp.memℓp v).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
    refine Summable.tsum_le_tsum (fun z => ?_) hsum1 hsum2
    rw [finProj_apply_coord]
    split_ifs
    · exact le_rfl
    · simp only [norm_zero, Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0)]
      positivity
  rw [Real.rpow_two, Real.rpow_two] at hle
  nlinarith [norm_nonneg (finProj F v), norm_nonneg v]

lemma norm_finProj_le [DecidableEq X] (F : Finset X) : ‖finProj F‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  exact norm_finProj_apply_le F v

/-- Every element `v ∈ ℓ²(X)` is approximated in norm by its finite truncations `P F v`. -/
lemma exists_finProj_sub_norm_lt [DecidableEq X] (v : Hilb X) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset X, ‖v - finProj F v‖ < ε := by
  have hsum : Summable fun z : X => ‖(v z : ℂ)‖ ^ (2 : ℝ) := by
    simpa using (lp.memℓp v).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
  have hhas : Filter.Tendsto (fun s : Finset X => ∑ z ∈ s, ‖(v z : ℂ)‖ ^ (2 : ℝ))
      Filter.atTop (nhds (∑' z : X, ‖(v z : ℂ)‖ ^ (2 : ℝ))) := hsum.hasSum
  rw [Metric.tendsto_atTop] at hhas
  obtain ⟨F, hF⟩ := hhas (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨F, ?_⟩
  have hsub_norm : ‖v - finProj F v‖ ^ (2 : ℝ) =
      (∑' z : X, ‖(v z : ℂ)‖ ^ (2 : ℝ)) - ∑ z ∈ F, ‖(v z : ℂ)‖ ^ (2 : ℝ) := by
    have hnorm := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) (v - finProj F v)
    simp only [ENNReal.toReal_ofNat] at hnorm
    rw [hnorm]
    have hterm : ∀ z : X, ‖((v - finProj F v : Hilb X) z : ℂ)‖ ^ (2 : ℝ) =
        if z ∈ F then 0 else ‖(v z : ℂ)‖ ^ (2 : ℝ) := by
      intro z
      change ‖(v z : ℂ) - ((finProj F v : Hilb X) z : ℂ)‖ ^ (2 : ℝ) = _
      rw [finProj_apply_coord]
      split_ifs <;> simp
    simp_rw [hterm]
    have hsplit : (∑' z : X, ‖(v z : ℂ)‖ ^ (2 : ℝ)) =
        (∑ z ∈ F, ‖(v z : ℂ)‖ ^ (2 : ℝ)) +
          ∑' z : X, if z ∈ F then 0 else ‖(v z : ℂ)‖ ^ (2 : ℝ) := by
      have h1 : (∑ z ∈ F, ‖(v z : ℂ)‖ ^ (2 : ℝ)) =
          ∑' z : X, if z ∈ F then ‖(v z : ℂ)‖ ^ (2 : ℝ) else 0 := by
        rw [tsum_eq_sum (s := F) fun z hz => if_neg hz]
        refine Finset.sum_congr rfl fun z hz => (if_pos hz).symm
      rw [h1, ← Summable.tsum_add]
      · refine tsum_congr fun z => ?_
        split_ifs <;> simp
      · exact summable_of_ne_finset_zero (s := F) fun z hz => if_neg hz
      · refine hsum.of_nonneg_of_le (fun z => by split_ifs <;> positivity) (fun z => ?_)
        split_ifs
        · positivity
        · exact le_rfl
    linarith
  have hdist := hF F (Finset.Subset.refl F)
  rw [Real.dist_eq, abs_lt] at hdist
  rw [Real.rpow_two] at hsub_norm
  nlinarith [norm_nonneg (v - finProj F v)]

/-- If `T : Hilb X →L[ℂ] Hilb X` vanishes on all basis vectors, then `T = 0`. -/
lemma eq_zero_of_apply_basisVec_eq_zero [DecidableEq X] (T : Hilb X →L[ℂ] Hilb X)
    (h : ∀ x y : X, opEntry T x y = 0) : T = 0 := by
  have hT_basis : ∀ y : X, T (basisVec y) = 0 := by
    intro y
    refine lp.ext (funext fun x => ?_)
    have hx := h x y
    rw [opEntry_eq] at hx
    exact hx
  refine ContinuousLinearMap.ext fun v => ?_
  change T v = 0
  by_contra hne
  have hpos : 0 < ‖T v‖ := norm_pos_iff.mpr hne
  have hden : 0 < ‖T‖ + 1 := by linarith [norm_nonneg T]
  obtain ⟨F, hF⟩ := exists_finProj_sub_norm_lt v (div_pos hpos hden)
  have hTF : T (finProj F v) = 0 := by
    rw [finProj_apply, map_sum]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [map_smul, hT_basis y, smul_zero]
  have hbound : ‖T v‖ ≤ ‖T‖ * ‖v - finProj F v‖ := by
    calc ‖T v‖ = ‖T (v - finProj F v)‖ := by rw [map_sub, hTF, sub_zero]
      _ ≤ ‖T‖ * ‖v - finProj F v‖ := T.le_opNorm _
  have hmul : ‖T‖ * ‖v - finProj F v‖ < ‖T‖ * (‖T v‖ / (‖T‖ + 1)) := by
    by_cases hT0 : ‖T‖ = 0
    · rw [hT0, zero_mul] at hbound
      linarith
    · exact mul_lt_mul_of_pos_left hF (lt_of_le_of_ne (norm_nonneg T) (Ne.symm hT0))
  have hlt : ‖T‖ * (‖T v‖ / (‖T‖ + 1)) < ‖T v‖ := by
    rw [mul_div_assoc', div_lt_iff₀ hden]
    nlinarith
  linarith

/-- Any operator `T = P F * T * P F` is a finite linear combination of matrix units. -/
lemma finProj_mul_eq_sum_matUnit [DecidableEq X] (F : Finset X) (T : Hilb X →L[ℂ] Hilb X) :
    finProj F * T * finProj F =
      ∑ a ∈ F, ∑ b ∈ F, opEntry T a b • matUnit a b := by
  refine ContinuousLinearMap.ext fun v => ?_
  change finProj F (T (finProj F v)) = (∑ a ∈ F, ∑ b ∈ F, opEntry T a b • matUnit a b) v
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]
  rw [finProj_apply, finProj_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [lp_sum_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, matUnit_apply, opEntry_eq]
  change ((v b : ℂ) * ((T (basisVec b) : Hilb X) a : ℂ)) • basisVec a =
    ((T (basisVec b) : Hilb X) a : ℂ) • (v b : ℂ) • basisVec a
  rw [smul_smul, mul_comm]

end HilbertBasics

section CompactAlgebra

variable (X : Type u) [DecidableEq X]

/-- The non-unital `⋆`-subalgebra of operators supported on finite coordinate subsets `F ⊆ X`. -/
noncomputable def finiteSupportSubalg :
    NonUnitalStarSubalgebra ℂ (Hilb X →L[ℂ] Hilb X) where
  carrier := {T | ∃ F : Finset X, finProj F * T * finProj F = T}
  zero_mem' := ⟨∅, by simp⟩
  add_mem' := by
    rintro S T ⟨F₁, hF₁⟩ ⟨F₂, hF₂⟩
    refine ⟨F₁ ∪ F₂, ?_⟩
    have h1 : finProj (F₁ ∪ F₂) * S * finProj (F₁ ∪ F₂) = S := by
      calc finProj (F₁ ∪ F₂) * S * finProj (F₁ ∪ F₂)
          = finProj (F₁ ∪ F₂) * (finProj F₁ * S * finProj F₁) * finProj (F₁ ∪ F₂) := by rw [hF₁]
        _ = (finProj (F₁ ∪ F₂) * finProj F₁) * S * (finProj F₁ * finProj (F₁ ∪ F₂)) := by
            simp only [mul_assoc]
        _ = finProj F₁ * S * finProj F₁ := by
            rw [finProj_mul_finProj_of_subset Finset.subset_union_left,
              finProj_mul_finProj_of_subset_right Finset.subset_union_left]
        _ = S := hF₁
    have h2 : finProj (F₁ ∪ F₂) * T * finProj (F₁ ∪ F₂) = T := by
      calc finProj (F₁ ∪ F₂) * T * finProj (F₁ ∪ F₂)
          = finProj (F₁ ∪ F₂) * (finProj F₂ * T * finProj F₂) * finProj (F₁ ∪ F₂) := by rw [hF₂]
        _ = (finProj (F₁ ∪ F₂) * finProj F₂) * T * (finProj F₂ * finProj (F₁ ∪ F₂)) := by
            simp only [mul_assoc]
        _ = finProj F₂ * T * finProj F₂ := by
            rw [finProj_mul_finProj_of_subset Finset.subset_union_right,
              finProj_mul_finProj_of_subset_right Finset.subset_union_right]
        _ = T := hF₂
    rw [mul_add, add_mul, h1, h2]
  mul_mem' := by
    rintro S T ⟨F₁, hF₁⟩ ⟨F₂, hF₂⟩
    refine ⟨F₁ ∪ F₂, ?_⟩
    calc finProj (F₁ ∪ F₂) * (S * T) * finProj (F₁ ∪ F₂)
        = (finProj (F₁ ∪ F₂) * finProj F₁) * S * finProj F₁ *
            (finProj F₂ * T * (finProj F₂ * finProj (F₁ ∪ F₂))) := by
          conv_lhs => rw [← hF₁, ← hF₂]
          simp only [mul_assoc]
      _ = (finProj F₁ * S * finProj F₁) * (finProj F₂ * T * finProj F₂) := by
          rw [finProj_mul_finProj_of_subset Finset.subset_union_left,
            finProj_mul_finProj_of_subset_right Finset.subset_union_right]
      _ = S * T := by rw [hF₁, hF₂]
  smul_mem' := by
    rintro c T ⟨F, hF⟩
    refine ⟨F, ?_⟩
    rw [mul_smul_comm, smul_mul_assoc, hF]
  star_mem' := by
    rintro T ⟨F, hF⟩
    refine ⟨F, ?_⟩
    calc finProj F * star T * finProj F
        = star (finProj F) * star T * star (finProj F) := by rw [star_finProj]
      _ = star (finProj F * T * finProj F) := by simp [star_mul, mul_assoc]
      _ = star T := by rw [hF]

/-- The compact operator C*-algebra `𝒦(ℓ²(X))` in universe `u` (opaque `def` to avoid
typeclass diamonds between `NonUnitalStarSubalgebra` and `NonUnitalCStarAlgebra`). -/
def CompactAlg : Type u :=
  (finiteSupportSubalg X).topologicalClosure

noncomputable instance instNonUnitalCStarAlgebraCompactAlg :
    NonUnitalCStarAlgebra (CompactAlg X) :=
  letI : CompleteSpace ((finiteSupportSubalg X).topologicalClosure) := by
    have : IsClosed ((finiteSupportSubalg X).topologicalClosure : Set (Hilb X →L[ℂ] Hilb X)) :=
      (finiteSupportSubalg X).isClosed_topologicalClosure
    exact IsClosed.completeSpace_coe
  letI : CStarRing ((finiteSupportSubalg X).topologicalClosure) :=
    ⟨fun x => CStarRing.norm_mul_self_le x.1⟩
  @NonUnitalCStarAlgebra.mk ((finiteSupportSubalg X).topologicalClosure) _ _ _ _ _ _ _ _

variable {X}

/-- Underlying bounded linear operator on `ℓ²(X)` of an element of `CompactAlg X`. -/
def CompactAlg.toOp (T : CompactAlg X) : Hilb X →L[ℂ] Hilb X := T.1

lemma CompactAlg.ext {S T : CompactAlg X} (h : S.toOp = T.toOp) : S = T :=
  Subtype.ext h

lemma CompactAlg.toOp_zero : (0 : CompactAlg X).toOp = 0 := rfl
lemma CompactAlg.toOp_add (S T : CompactAlg X) : (S + T).toOp = S.toOp + T.toOp := rfl
lemma CompactAlg.toOp_sub (S T : CompactAlg X) : (S - T).toOp = S.toOp - T.toOp := rfl
lemma CompactAlg.toOp_neg (T : CompactAlg X) : (-T).toOp = -T.toOp := rfl
lemma CompactAlg.toOp_mul (S T : CompactAlg X) : (S * T).toOp = S.toOp * T.toOp := rfl
lemma CompactAlg.toOp_smul (c : ℂ) (T : CompactAlg X) : (c • T).toOp = c • T.toOp := rfl
lemma CompactAlg.toOp_star (T : CompactAlg X) : (star T).toOp = star T.toOp := rfl
lemma CompactAlg.norm_eq (T : CompactAlg X) : ‖T‖ = ‖T.toOp‖ := rfl

lemma CompactAlg.toOp_sum {ι : Type*} (s : Finset ι) (f : ι → CompactAlg X) :
    (∑ i ∈ s, f i).toOp = ∑ i ∈ s, (f i).toOp := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [CompactAlg.toOp_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, CompactAlg.toOp_add, ih]

lemma CompactAlg.continuous_toOp : Continuous (CompactAlg.toOp (X := X)) := by
  refine LipschitzWith.continuous (K := 1) fun S T => ?_
  rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
    CompactAlg.norm_eq, CompactAlg.toOp_sub]

lemma matUnit_mem_compactAlg (x y : X) :
    matUnit x y ∈ (finiteSupportSubalg X).topologicalClosure := by
  refine NonUnitalStarSubalgebra.le_topologicalClosure _ ?_
  refine ⟨{x, y}, ?_⟩
  refine ContinuousLinearMap.ext fun v => lp.ext (funext fun z => ?_)
  change ((finProj {x, y} (matUnit x y (finProj {x, y} v)) : Hilb X) z : ℂ) =
    ((matUnit x y v : Hilb X) z : ℂ)
  rw [finProj_apply_coord, matUnit_apply, matUnit_apply]
  change (if z ∈ ({x, y} : Finset X) then
      ((finProj {x, y} v : Hilb X) y : ℂ) * ((basisVec x : Hilb X) z : ℂ) else 0) =
    (v y : ℂ) * ((basisVec x : Hilb X) z : ℂ)
  rw [finProj_apply_coord, basisVec_apply]
  by_cases hzx : z = x
  · subst hzx; simp
  · simp [hzx]

/-- Matrix unit viewed as an element of `CompactAlg X`. -/
noncomputable def cMatUnit (x y : X) : CompactAlg X :=
  ⟨matUnit x y, matUnit_mem_compactAlg x y⟩

lemma cMatUnit_toOp (x y : X) : (cMatUnit x y).toOp = matUnit x y := rfl

lemma cMatUnit_mul (a b c d : X) :
    cMatUnit a b * cMatUnit c d = if b = c then cMatUnit a d else 0 := by
  apply CompactAlg.ext
  rw [CompactAlg.toOp_mul, cMatUnit_toOp, cMatUnit_toOp, matUnit_mul]
  split_ifs <;> rfl

lemma cMatUnit_mul_op_mul (T : CompactAlg X) (a x₀ y₀ b : X) :
    cMatUnit a x₀ * T * cMatUnit y₀ b = opEntry T.toOp x₀ y₀ • cMatUnit a b := by
  apply CompactAlg.ext
  rw [CompactAlg.toOp_mul, CompactAlg.toOp_mul, CompactAlg.toOp_smul,
    cMatUnit_toOp, cMatUnit_toOp, cMatUnit_toOp]
  exact op_mul_matUnit_left_right T.toOp a x₀ y₀ b

lemma finProj_mul_mem_compactAlg (F : Finset X) (T : Hilb X →L[ℂ] Hilb X) :
    finProj F * T * finProj F ∈ (finiteSupportSubalg X).topologicalClosure := by
  refine NonUnitalStarSubalgebra.le_topologicalClosure _ ?_
  refine ⟨F, ?_⟩
  calc finProj F * (finProj F * T * finProj F) * finProj F
      = (finProj F * finProj F) * T * (finProj F * finProj F) := by simp only [mul_assoc]
    _ = finProj F * T * finProj F := by rw [finProj_idem]

/-- Finite-support truncation `T ↦ P F * T * P F` inside `CompactAlg X`. -/
noncomputable def truncCompact (F : Finset X) (T : CompactAlg X) : CompactAlg X :=
  ⟨finProj F * T.toOp * finProj F, finProj_mul_mem_compactAlg F T.toOp⟩

lemma truncCompact_toOp (F : Finset X) (T : CompactAlg X) :
    (truncCompact F T).toOp = finProj F * T.toOp * finProj F := rfl

lemma truncCompact_eq_sum (F : Finset X) (T : CompactAlg X) :
    truncCompact F T = ∑ a ∈ F, ∑ b ∈ F, opEntry T.toOp a b • cMatUnit a b := by
  apply CompactAlg.ext
  rw [truncCompact_toOp, finProj_mul_eq_sum_matUnit, CompactAlg.toOp_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [CompactAlg.toOp_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [CompactAlg.toOp_smul, cMatUnit_toOp]

lemma norm_truncCompact_sub_le (F : Finset X) (S T : CompactAlg X) :
    ‖truncCompact F S - truncCompact F T‖ ≤ ‖S - T‖ := by
  rw [CompactAlg.norm_eq, CompactAlg.norm_eq, CompactAlg.toOp_sub, CompactAlg.toOp_sub,
    truncCompact_toOp, truncCompact_toOp]
  have heq : finProj F * S.toOp * finProj F - finProj F * T.toOp * finProj F =
      finProj F * (S.toOp - T.toOp) * finProj F := by
    rw [mul_sub, sub_mul]
  rw [heq]
  calc ‖finProj F * (S.toOp - T.toOp) * finProj F‖
      ≤ ‖finProj F * (S.toOp - T.toOp)‖ * ‖finProj F‖ := norm_mul_le _ _
    _ ≤ (‖finProj F‖ * ‖S.toOp - T.toOp‖) * ‖finProj F‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (1 * ‖S.toOp - T.toOp‖) * 1 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (norm_finProj_le F) (norm_nonneg _))
          (norm_finProj_le F) (norm_nonneg _) (by positivity)
    _ = ‖S.toOp - T.toOp‖ := by ring

lemma continuous_truncCompact (F : Finset X) : Continuous (truncCompact (X := X) F) := by
  refine LipschitzWith.continuous (K := 1) fun S T => ?_
  rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
  exact ENNReal.ofReal_le_ofReal (norm_truncCompact_sub_le F S T)

lemma exists_finProj_approx (T : CompactAlg X) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset X, ‖truncCompact F T - T‖ < ε := by
  have hmem : T.toOp ∈ closure (finiteSupportSubalg X : Set (Hilb X →L[ℂ] Hilb X)) := T.2
  rw [Metric.mem_closure_iff] at hmem
  obtain ⟨S, ⟨F, hF⟩, hdist⟩ := hmem (ε / 2) (half_pos hε)
  refine ⟨F, ?_⟩
  rw [CompactAlg.norm_eq, CompactAlg.toOp_sub, truncCompact_toOp]
  have hsplit : finProj F * T.toOp * finProj F - T.toOp =
      finProj F * (T.toOp - S) * finProj F + (S - T.toOp) := by
    rw [mul_sub, sub_mul, hF]; abel
  rw [hsplit]
  have h1 : ‖finProj F * (T.toOp - S) * finProj F‖ ≤ ‖T.toOp - S‖ := by
    calc ‖finProj F * (T.toOp - S) * finProj F‖
        ≤ ‖finProj F * (T.toOp - S)‖ * ‖finProj F‖ := norm_mul_le _ _
      _ ≤ (‖finProj F‖ * ‖T.toOp - S‖) * ‖finProj F‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖T.toOp - S‖) * 1 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (norm_finProj_le F) (norm_nonneg _))
            (norm_finProj_le F) (norm_nonneg _) (by positivity)
      _ = ‖T.toOp - S‖ := by ring
  have h2 : ‖T.toOp - S‖ < ε / 2 := by simpa [dist_eq_norm] using hdist
  have h3 : ‖S - T.toOp‖ = ‖T.toOp - S‖ := norm_sub_rev S T.toOp
  calc ‖finProj F * (T.toOp - S) * finProj F + (S - T.toOp)‖
      ≤ ‖finProj F * (T.toOp - S) * finProj F‖ + ‖S - T.toOp‖ := norm_add_le _ _
    _ ≤ ‖T.toOp - S‖ + ‖T.toOp - S‖ := by linarith
    _ < ε := by linarith

lemma exists_finProj_approx_finset {ι : Type*} [Fintype ι] (T : ι → CompactAlg X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset X, ∀ i : ι, ‖truncCompact F (T i) - T i‖ < ε := by
  have hex : ∀ i : ι, ∃ Fi : Finset X, ‖truncCompact Fi (T i) - T i‖ < ε / 2 :=
    fun i => exists_finProj_approx (T i) (half_pos hε)
  choose Fi hFi using hex
  refine ⟨Finset.univ.biUnion Fi, fun i => ?_⟩
  have hsub : Fi i ⊆ Finset.univ.biUnion Fi := Finset.subset_biUnion_of_mem Fi (Finset.mem_univ i)
  have htr : truncCompact (Finset.univ.biUnion Fi) (truncCompact (Fi i) (T i)) =
      truncCompact (Fi i) (T i) := by
    apply CompactAlg.ext
    rw [truncCompact_toOp, truncCompact_toOp]
    calc finProj (Finset.univ.biUnion Fi) * (finProj (Fi i) * (T i).toOp * finProj (Fi i)) *
            finProj (Finset.univ.biUnion Fi)
        = (finProj (Finset.univ.biUnion Fi) * finProj (Fi i)) * (T i).toOp *
            (finProj (Fi i) * finProj (Finset.univ.biUnion Fi)) := by simp only [mul_assoc]
      _ = finProj (Fi i) * (T i).toOp * finProj (Fi i) := by
          rw [finProj_mul_finProj_of_subset hsub, finProj_mul_finProj_of_subset_right hsub]
  have hsplit : truncCompact (Finset.univ.biUnion Fi) (T i) - T i =
      (truncCompact (Finset.univ.biUnion Fi) (T i) -
        truncCompact (Finset.univ.biUnion Fi) (truncCompact (Fi i) (T i))) +
      (truncCompact (Fi i) (T i) - T i) := by
    rw [htr]; abel
  rw [hsplit]
  have h1 : ‖truncCompact (Finset.univ.biUnion Fi) (T i) -
        truncCompact (Finset.univ.biUnion Fi) (truncCompact (Fi i) (T i))‖ ≤
      ‖truncCompact (Fi i) (T i) - T i‖ := by
    have h := norm_truncCompact_sub_le (Finset.univ.biUnion Fi) (T i) (truncCompact (Fi i) (T i))
    have hrev : ‖T i - truncCompact (Fi i) (T i)‖ = ‖truncCompact (Fi i) (T i) - T i‖ :=
      norm_sub_rev _ _
    linarith
  calc ‖(truncCompact (Finset.univ.biUnion Fi) (T i) -
          truncCompact (Finset.univ.biUnion Fi) (truncCompact (Fi i) (T i))) +
        (truncCompact (Fi i) (T i) - T i)‖
      ≤ ‖truncCompact (Finset.univ.biUnion Fi) (T i) -
          truncCompact (Finset.univ.biUnion Fi) (truncCompact (Fi i) (T i))‖ +
        ‖truncCompact (Fi i) (T i) - T i‖ := norm_add_le _ _
    _ ≤ ‖truncCompact (Fi i) (T i) - T i‖ + ‖truncCompact (Fi i) (T i) - T i‖ := by linarith
    _ < ε := by linarith [hFi i]

private lemma twoSidedIdeal_sum_mem {R : Type*} [NonUnitalNonAssocRing R] (I : TwoSidedIdeal R)
    {ι : Type*} (s : Finset ι) (f : ι → R) (hf : ∀ i ∈ s, f i ∈ I) :
    ∑ i ∈ s, f i ∈ I := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [I.zero_mem]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact I.add_mem (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- `CompactAlg X` is a simple C*-algebra whenever `X` is nonempty. -/
theorem compactAlg_isSimple [Nonempty X] :
    OMA.S_mo_149377.IsSimpleCStarAlgebra (CompactAlg X) := by
  constructor
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    refine ⟨⟨cMatUnit x₀ x₀, 0, fun h => ?_⟩⟩
    have hval : matUnit x₀ x₀ (basisVec x₀) = 0 := by
      have h1 := congrArg (fun T : CompactAlg X => T.toOp (basisVec x₀)) h
      simpa [cMatUnit_toOp, CompactAlg.toOp_zero] using h1
    rw [matUnit_apply_basisVec, if_pos rfl] at hval
    have hnorm := norm_basisVec x₀
    rw [hval, norm_zero] at hnorm
    norm_num at hnorm
  · intro I hIclosed
    by_cases hbot : I = ⊥
    · left; exact hbot
    · right
      have hexT : ∃ T : CompactAlg X, T ∈ I ∧ T ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hbot
        exact SetLike.ext fun T => by
          rw [TwoSidedIdeal.mem_bot]
          exact ⟨fun h => hall T h, fun h => h ▸ I.zero_mem⟩
      obtain ⟨T, hTI, hTne⟩ := hexT
      have hT1ne : T.toOp ≠ 0 := fun h => hTne (CompactAlg.ext h)
      have hex_xy : ∃ x₀ y₀ : X, opEntry T.toOp x₀ y₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hT1ne (eq_zero_of_apply_basisVec_eq_zero T.toOp hall)
      obtain ⟨x₀, y₀, hcne⟩ := hex_xy
      set c : ℂ := opEntry T.toOp x₀ y₀
      have hunit_mem : ∀ a b : X, cMatUnit a b ∈ I := by
        intro a b
        have h1 : cMatUnit a x₀ * T * cMatUnit y₀ b ∈ I :=
          I.mul_mem_right _ _ (I.mul_mem_left _ _ hTI)
        rw [cMatUnit_mul_op_mul] at h1
        have h2 : (c⁻¹ • cMatUnit a a) * (c • cMatUnit a b) ∈ I :=
          I.mul_mem_left _ _ h1
        have heq : (c⁻¹ • cMatUnit a a) * (c • cMatUnit a b) = cMatUnit a b := by
          rw [smul_mul_smul_comm, inv_mul_cancel₀ hcne, one_smul, cMatUnit_mul, if_pos rfl]
        rwa [heq] at h2
      have htrunc_mem : ∀ (F : Finset X) (S : CompactAlg X), truncCompact F S ∈ I := by
        intro F S
        have heq : truncCompact F S =
            ∑ a ∈ F, ∑ b ∈ F, (opEntry S.toOp a b • cMatUnit a a) * cMatUnit a b := by
          rw [truncCompact_eq_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [smul_mul_assoc, cMatUnit_mul, if_pos rfl]
        rw [heq]
        refine twoSidedIdeal_sum_mem I F _ fun a _ => twoSidedIdeal_sum_mem I F _ fun b _ => ?_
        exact I.mul_mem_left _ _ (hunit_mem a b)
      refine SetLike.ext fun S => ?_
      simp only [TwoSidedIdeal.mem_top, iff_true]
      change S ∈ (I : Set (CompactAlg X))
      rw [← hIclosed.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨F, hF⟩ := exists_finProj_approx S hε
      refine ⟨truncCompact F S, htrunc_mem F S, ?_⟩
      simpa [dist_eq_norm, norm_sub_rev] using hF

end CompactAlgebra

section PermAction

variable {X : Type u}

private lemma memℓp_perm (σ : Equiv.Perm X) (v : Hilb X) :
    Memℓp (fun x => (v (σ.symm x) : ℂ)) 2 := by
  have hv := lp.memℓp v
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hv ⊢
  exact hv.comp_injective σ.symm.injective

/-- Unitary coordinate permutation on `ℓ²(X)` induced by `σ : Equiv.Perm X`. -/
noncomputable def permHilb (σ : Equiv.Perm X) : Hilb X ≃ₗᵢ[ℂ] Hilb X :=
  { toFun := fun v => ⟨fun x => (v (σ.symm x) : ℂ), memℓp_perm σ v⟩
    invFun := fun v => ⟨fun x => (v (σ x) : ℂ), memℓp_perm σ⁻¹ v⟩
    left_inv := fun v => lp.ext (funext fun x => congrArg (fun y => (v y : ℂ)) (σ.symm_apply_apply x))
    right_inv := fun v => lp.ext (funext fun x => congrArg (fun y => (v y : ℂ)) (σ.apply_symm_apply x))
    map_add' := fun u v => lp.ext (funext fun x => rfl)
    map_smul' := fun c v => lp.ext (funext fun x => rfl)
    norm_map' := fun v => by
      let w : Hilb X := ⟨fun x => (v (σ.symm x) : ℂ), memℓp_perm σ v⟩
      change ‖w‖ = ‖v‖
      have h1 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) v
      have h2 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) w
      simp only [ENNReal.toReal_ofNat] at h1 h2
      have htsum : (∑' x : X, ‖(w x : ℂ)‖ ^ (2 : ℝ)) = ∑' x : X, ‖(v x : ℂ)‖ ^ (2 : ℝ) :=
        Equiv.tsum_eq σ.symm (fun x => ‖(v x : ℂ)‖ ^ (2 : ℝ))
      rw [Real.rpow_two] at h1 h2
      nlinarith [norm_nonneg v, norm_nonneg w] }

lemma permHilb_apply (σ : Equiv.Perm X) (v : Hilb X) (x : X) :
    ((permHilb σ v : Hilb X) x : ℂ) = (v (σ.symm x) : ℂ) := rfl

lemma permHilb_symm_apply (σ : Equiv.Perm X) (v : Hilb X) (x : X) :
    (((permHilb σ).symm v : Hilb X) x : ℂ) = (v (σ x) : ℂ) := rfl

lemma permHilb_symm (σ : Equiv.Perm X) : (permHilb σ).symm = permHilb σ⁻¹ :=
  LinearIsometryEquiv.ext fun _ => lp.ext (funext fun _ => rfl)

lemma permHilb_basisVec [DecidableEq X] (σ : Equiv.Perm X) (x : X) :
    permHilb σ (basisVec x) = basisVec (σ x) := by
  refine lp.ext (funext fun y => ?_)
  rw [permHilb_apply, basisVec_apply, basisVec_apply]
  by_cases h : y = σ x
  · subst h; simp
  · have hne : σ.symm y ≠ x := fun h' => h (by rw [← h', Equiv.apply_symm_apply])
    rw [if_neg hne, if_neg h]

lemma permHilb_trans (σ τ : Equiv.Perm X) (v : Hilb X) :
    permHilb (σ * τ) v = permHilb σ (permHilb τ v) :=
  lp.ext (funext fun _ => rfl)

lemma permHilb_one (v : Hilb X) : permHilb (1 : Equiv.Perm X) v = v :=
  lp.ext (funext fun _ => rfl)

/-- Conjugation `T ↦ U_σ T U_σ⁻¹` on `Hilb X →L[ℂ] Hilb X`. -/
noncomputable def conjCLM (σ : Equiv.Perm X) (T : Hilb X →L[ℂ] Hilb X) : Hilb X →L[ℂ] Hilb X :=
  (permHilb σ).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (T.comp (permHilb σ).symm.toContinuousLinearEquiv.toContinuousLinearMap)

lemma conjCLM_apply (σ : Equiv.Perm X) (T : Hilb X →L[ℂ] Hilb X) (v : Hilb X) :
    conjCLM σ T v = permHilb σ (T ((permHilb σ).symm v)) := rfl

lemma conjCLM_isometry (σ : Equiv.Perm X) : Isometry (conjCLM σ) := by
  refine AddMonoidHomClass.isometry_of_norm
    ({ toFun := conjCLM σ
       map_zero' := ContinuousLinearMap.ext fun v => by simp [conjCLM_apply]
       map_add' := fun S T => ContinuousLinearMap.ext fun v => by simp [conjCLM_apply] } :
      (Hilb X →L[ℂ] Hilb X) →+ _) ?_
  intro T
  change ‖conjCLM σ T‖ = ‖T‖
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v => ?_
    rw [conjCLM_apply, (permHilb σ).norm_map]
    calc ‖T ((permHilb σ).symm v)‖
        ≤ ‖T‖ * ‖(permHilb σ).symm v‖ := T.le_opNorm _
      _ = ‖T‖ * ‖v‖ := by rw [(permHilb σ).symm.norm_map]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    have h1 : ‖T v‖ = ‖conjCLM σ T (permHilb σ v)‖ := by
      rw [conjCLM_apply, (permHilb σ).symm_apply_apply, (permHilb σ).norm_map]
    rw [h1]
    calc ‖conjCLM σ T (permHilb σ v)‖
        ≤ ‖conjCLM σ T‖ * ‖permHilb σ v‖ := (conjCLM σ T).le_opNorm _
      _ = ‖conjCLM σ T‖ * ‖v‖ := by rw [(permHilb σ).norm_map]

lemma conjCLM_finProj [DecidableEq X] (σ : Equiv.Perm X) (F : Finset X) :
    conjCLM σ (finProj F) = finProj (F.image σ) := by
  refine ContinuousLinearMap.ext fun v => lp.ext (funext fun z => ?_)
  rw [conjCLM_apply, permHilb_apply, finProj_apply_coord, finProj_apply_coord]
  by_cases hz : z ∈ F.image σ
  · rw [if_pos hz]
    have hmem : σ.symm z ∈ F := by
      rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
      simpa using ha
    rw [if_pos hmem, permHilb_symm_apply, σ.apply_symm_apply]
  · rw [if_neg hz]
    have hnot : σ.symm z ∉ F := fun h => hz (Finset.mem_image.mpr ⟨σ.symm z, h, σ.apply_symm_apply z⟩)
    rw [if_neg hnot]

lemma conjCLM_mul (σ : Equiv.Perm X) (S T : Hilb X →L[ℂ] Hilb X) :
    conjCLM σ (S * T) = conjCLM σ S * conjCLM σ T :=
  ContinuousLinearMap.ext fun v => by simp [conjCLM_apply]

lemma conjCLM_star (σ : Equiv.Perm X) (T : Hilb X →L[ℂ] Hilb X) :
    conjCLM σ (star T) = star (conjCLM σ T) := by
  refine ContinuousLinearMap.ext fun v => ?_
  refine ext_inner_left ℂ fun u => ?_
  change inner ℂ u (permHilb σ (ContinuousLinearMap.adjoint T ((permHilb σ).symm v))) =
    inner ℂ u (ContinuousLinearMap.adjoint (conjCLM σ T) v)
  rw [ContinuousLinearMap.adjoint_inner_right]
  have h1 : inner ℂ u (permHilb σ (ContinuousLinearMap.adjoint T ((permHilb σ).symm v))) =
      inner ℂ ((permHilb σ).symm u) (ContinuousLinearMap.adjoint T ((permHilb σ).symm v)) := by
    rw [← (permHilb σ).inner_map_map ((permHilb σ).symm u) _, (permHilb σ).apply_symm_apply]
  rw [h1, ContinuousLinearMap.adjoint_inner_right, conjCLM_apply]
  rw [← (permHilb σ).inner_map_map (T ((permHilb σ).symm u)) ((permHilb σ).symm v),
    (permHilb σ).apply_symm_apply]

lemma conjCLM_mem_compactAlg [DecidableEq X] (σ : Equiv.Perm X) (T : CompactAlg X) :
    conjCLM σ T.toOp ∈ (finiteSupportSubalg X).topologicalClosure := by
  have hmem : T.toOp ∈ closure (finiteSupportSubalg X : Set (Hilb X →L[ℂ] Hilb X)) := T.2
  have himg : conjCLM σ T.toOp ∈
      closure (conjCLM σ '' (finiteSupportSubalg X : Set (Hilb X →L[ℂ] Hilb X))) :=
    mem_closure_image (conjCLM_isometry σ).continuous.continuousAt hmem
  refine closure_mono ?_ himg
  rintro _ ⟨S, ⟨F, hF⟩, rfl⟩
  refine ⟨F.image σ, ?_⟩
  rw [← conjCLM_finProj, ← conjCLM_mul, ← conjCLM_mul, hF]

/-- `⋆`-automorphism of `CompactAlg X` induced by a permutation `σ : Equiv.Perm X`. -/
noncomputable def permAut [DecidableEq X] (σ : Equiv.Perm X) : CompactAlg X ≃⋆ₐ[ℂ] CompactAlg X :=
  { toFun := fun T => ⟨conjCLM σ T.toOp, conjCLM_mem_compactAlg σ T⟩
    invFun := fun T => ⟨conjCLM σ⁻¹ T.toOp, conjCLM_mem_compactAlg σ⁻¹ T⟩
    left_inv := fun T => by
      apply CompactAlg.ext
      refine ContinuousLinearMap.ext fun v => ?_
      change conjCLM σ⁻¹ (conjCLM σ T.toOp) v = T.toOp v
      simp [conjCLM_apply, permHilb_symm, ← permHilb_trans, permHilb_one]
    right_inv := fun T => by
      apply CompactAlg.ext
      refine ContinuousLinearMap.ext fun v => ?_
      change conjCLM σ (conjCLM σ⁻¹ T.toOp) v = T.toOp v
      simp [conjCLM_apply, permHilb_symm, ← permHilb_trans, permHilb_one]
    map_mul' := fun S T => by apply CompactAlg.ext; exact conjCLM_mul σ S.toOp T.toOp
    map_add' := fun S T => by
      apply CompactAlg.ext
      refine ContinuousLinearMap.ext fun v => ?_
      change conjCLM σ (S.toOp + T.toOp) v = (conjCLM σ S.toOp + conjCLM σ T.toOp) v
      simp [conjCLM_apply]
    map_smul' := fun c T => by
      apply CompactAlg.ext
      refine ContinuousLinearMap.ext fun v => ?_
      change conjCLM σ (c • T.toOp) v = (c • conjCLM σ T.toOp) v
      simp [conjCLM_apply]
    map_star' := fun T => by apply CompactAlg.ext; exact conjCLM_star σ T.toOp }

lemma permAut_toOp [DecidableEq X] (σ : Equiv.Perm X) (T : CompactAlg X) :
    (permAut σ T).toOp = conjCLM σ T.toOp := rfl

/-- Group homomorphism `Equiv.Perm X →* (CompactAlg X ≃⋆ₐ[ℂ] CompactAlg X)`. -/
noncomputable def permAutHom [DecidableEq X] :
    Equiv.Perm X →* (CompactAlg X ≃⋆ₐ[ℂ] CompactAlg X) where
  toFun := permAut
  map_one' := by
    refine StarAlgEquiv.ext fun T => CompactAlg.ext (ContinuousLinearMap.ext fun v => ?_)
    rw [permAut_toOp, conjCLM_apply, permHilb_symm, permHilb_one]
    simp [permHilb_one]
  map_mul' := fun σ τ => by
    refine StarAlgEquiv.ext fun T => CompactAlg.ext (ContinuousLinearMap.ext fun v => ?_)
    change conjCLM (σ * τ) T.toOp v = conjCLM σ (conjCLM τ T.toOp) v
    simp [conjCLM_apply, permHilb_symm, permHilb_trans, mul_inv_rev]

lemma permAut_cMatUnit [DecidableEq X] (σ : Equiv.Perm X) (x y : X) :
    permAut σ (cMatUnit x y) = cMatUnit (σ x) (σ y) := by
  refine CompactAlg.ext (ContinuousLinearMap.ext fun v => ?_)
  rw [permAut_toOp, cMatUnit_toOp, cMatUnit_toOp, conjCLM_apply, matUnit_apply, matUnit_apply,
    map_smul, permHilb_basisVec, permHilb_symm_apply]

theorem permAutHom_injective [DecidableEq X] : Function.Injective (permAutHom (X := X)) := by
  intro σ τ h
  ext x
  have h1 : permAut σ (cMatUnit x x) = permAut τ (cMatUnit x x) :=
    congrArg (fun e : CompactAlg X ≃⋆ₐ[ℂ] CompactAlg X => e (cMatUnit x x)) h
  rw [permAut_cMatUnit, permAut_cMatUnit] at h1
  have h2 := congrArg (fun T : CompactAlg X => T.toOp (basisVec (σ x))) h1
  rw [cMatUnit_toOp, cMatUnit_toOp, matUnit_apply_basisVec, if_pos rfl, matUnit_apply_basisVec] at h2
  by_contra hne
  rw [if_neg hne] at h2
  have hnorm := norm_basisVec (σ x)
  rw [h2, norm_zero] at hnorm
  norm_num at hnorm

/-- Ambient infinite index type in universe `u` carrying a faithful action of `Homeo(ℝ^{2n})`. -/
abbrev SpaceIdx (n : ℕ) : Type u :=
  ULift ((Fin (2 * n) → ℝ) × ℕ)

/-- Embedding `Homeo(ℝ^{2n}) ↪ Aut(CompactAlg (SpaceIdx n))`. -/
noncomputable def homeoToAut (n : ℕ) :
    ((Fin (2 * n) → ℝ) ≃ₜ (Fin (2 * n) → ℝ)) →*
      (CompactAlg (SpaceIdx n) ≃⋆ₐ[ℂ] CompactAlg (SpaceIdx n)) :=
  permAutHom.comp
    { toFun := fun φ =>
        { toFun := fun z => ULift.up (φ z.down.1, z.down.2)
          invFun := fun z => ULift.up (φ.symm z.down.1, z.down.2)
          left_inv := fun ⟨⟨x, k⟩⟩ => by simp
          right_inv := fun ⟨⟨x, k⟩⟩ => by simp }
      map_one' := by ext ⟨⟨x, k⟩⟩ <;> rfl
      map_mul' := fun φ ψ => by ext ⟨⟨x, k⟩⟩ <;> rfl }

theorem homeoToAut_injective (n : ℕ) : Function.Injective (homeoToAut n) := by
  intro φ ψ h
  have hperm := permAutHom_injective h
  refine Homeomorph.ext fun x => ?_
  exact congrArg (fun e => (e (ULift.up (x, 0))).down.1) hperm

end PermAction

end MO149377

-- === MatrixHomotopy.lean ===
/-!
# Complex Matrix Homotopy & Banach-Algebra Idempotent Retraction

Provides:
1. Path-connectedness of `GL_m(ℂ)` (`gl_path_to_one`);
2. Diagonalization paths and integer-valued homotopy-invariant traces for complex idempotent
   matrices (`idem_path_to_diag`, `idem_trace_eq_nat`, `path_idem_trace_eq`);
3. The explicit Banach-algebra binomial idempotent retraction
   `idemRetract a = (1/2) • (1 + (2a - 1)(1 - 4(a - a²))^{-1/2})` on `{a | ‖a² - a‖ < 1/4}`.
-/

namespace MO149377

open scoped BigOperators Matrix

section ComplexGL

/-- Any nonzero complex number connects continuously to `1` in `{w : ℂ // w ≠ 0}`. -/
lemma complex_path_to_one (z : ℂ) (hz : z ≠ 0) :
    Nonempty (Path (⟨z, hz⟩ : {w : ℂ // w ≠ 0}) ⟨1, one_ne_zero⟩) := by
  have hlin_cont : ∀ a b : ℂ, Continuous fun t : unitInterval =>
      ((1 - (t : ℝ) : ℝ) : ℂ) * a + ((t : ℝ) : ℂ) * b := fun a b =>
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)).mul
      continuous_const).add
      ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)
  by_cases him : z.im ≠ 0
  · have hne : ∀ t : unitInterval, ((1 - (t : ℝ) : ℝ) : ℂ) * z + ((t : ℝ) : ℂ) * 1 ≠ 0 := by
      intro t h0
      by_cases ht1 : (t : ℝ) = 1
      · simp [ht1] at h0
      · have h1t : (1 - (t : ℝ)) ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
        have him0 := congrArg Complex.im h0
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, Complex.one_im, mul_zero, Complex.zero_im] at him0
        exact mul_ne_zero h1t him him0
    refine ⟨⟨⟨fun t => ⟨((1 - (t : ℝ) : ℝ) : ℂ) * z + ((t : ℝ) : ℂ) * 1, hne t⟩,
      Continuous.subtype_mk (hlin_cont z 1) hne⟩, by ext; simp, by ext; simp⟩⟩
  · push Not at him
    have hre : z.re ≠ 0 := fun h0 => hz (Complex.ext h0 him)
    by_cases hpos : 0 < z.re
    · have hne : ∀ t : unitInterval, ((1 - (t : ℝ) : ℝ) : ℂ) * z + ((t : ℝ) : ℂ) * 1 ≠ 0 := by
        intro t h0
        have hre0 := congrArg Complex.re h0
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, mul_one, Complex.zero_re] at hre0
        have ht0 : (0 : ℝ) ≤ t := t.2.1
        have ht1 : (t : ℝ) ≤ 1 := t.2.2
        have h1 : 0 ≤ (1 - (t : ℝ)) * z.re := mul_nonneg (sub_nonneg.mpr ht1) hpos.le
        by_cases hteq : (t : ℝ) = 0
        · rw [hteq, sub_zero, one_mul, add_zero] at hre0; linarith
        · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm hteq)
          linarith
      refine ⟨⟨⟨fun t => ⟨((1 - (t : ℝ) : ℝ) : ℂ) * z + ((t : ℝ) : ℂ) * 1, hne t⟩,
        Continuous.subtype_mk (hlin_cont z 1) hne⟩, by ext; simp, by ext; simp⟩⟩
    · have hne1 : ∀ t : unitInterval, ((1 - (t : ℝ) : ℝ) : ℂ) * z + ((t : ℝ) : ℂ) * Complex.I ≠ 0 := by
        intro t h0
        by_cases ht0 : (t : ℝ) = 0
        · simp [ht0] at h0; exact hz h0
        · have him0 := congrArg Complex.im h0
          simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            him, mul_zero, zero_mul, add_zero, Complex.I_im, mul_one,
            zero_add, Complex.zero_im] at him0
          exact ht0 him0
      have hne2 : ∀ t : unitInterval, ((1 - (t : ℝ) : ℝ) : ℂ) * Complex.I + ((t : ℝ) : ℂ) * 1 ≠ 0 := by
        intro t h0
        by_cases ht1 : (t : ℝ) = 1
        · simp [ht1] at h0
        · have him0 := congrArg Complex.im h0
          simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero,
            Complex.zero_im] at him0
          exact sub_ne_zero.mpr (Ne.symm ht1) him0
      let p1 : Path (⟨z, hz⟩ : {w : ℂ // w ≠ 0}) ⟨Complex.I, Complex.I_ne_zero⟩ :=
        ⟨⟨fun t => ⟨((1 - (t : ℝ) : ℝ) : ℂ) * z + ((t : ℝ) : ℂ) * Complex.I, hne1 t⟩,
          Continuous.subtype_mk (hlin_cont z Complex.I) hne1⟩,
         by ext; simp, by ext; simp⟩
      let p2 : Path (⟨Complex.I, Complex.I_ne_zero⟩ : {w : ℂ // w ≠ 0}) ⟨1, one_ne_zero⟩ :=
        ⟨⟨fun t => ⟨((1 - (t : ℝ) : ℝ) : ℂ) * Complex.I + ((t : ℝ) : ℂ) * 1, hne2 t⟩,
          Continuous.subtype_mk (hlin_cont Complex.I 1) hne2⟩,
         by ext; simp, by ext; simp⟩
      exact ⟨p1.trans p2⟩

/-- Product of two paths in `{A : Matrix (Fin n) (Fin n) ℂ // IsUnit A}`. -/
noncomputable def glPathMul {n : ℕ} {A A' B B' : {M : Matrix (Fin n) (Fin n) ℂ // IsUnit M}}
    (γ₁ : Path A A') (γ₂ : Path B B') :
    Path (⟨A.1 * B.1, A.2.mul B.2⟩ : {M : Matrix (Fin n) (Fin n) ℂ // IsUnit M})
      ⟨A'.1 * B'.1, A'.2.mul B'.2⟩ where
  toFun t := ⟨(γ₁ t).1 * (γ₂ t).1, (γ₁ t).2.mul (γ₂ t).2⟩
  continuous_toFun := Continuous.subtype_mk
    ((continuous_subtype_val.comp γ₁.continuous).mul (continuous_subtype_val.comp γ₂.continuous)) _
  source' := by apply Subtype.ext; simp
  target' := by apply Subtype.ext; simp

/-- Inverse of a path in `{A : Matrix (Fin n) (Fin n) ℂ // IsUnit A}`. -/
noncomputable def glPathInv {n : ℕ} {A A' : {M : Matrix (Fin n) (Fin n) ℂ // IsUnit M}}
    (γ : Path A A') :
    Path (⟨A.1⁻¹, Matrix.isUnit_nonsing_inv_iff.mpr A.2⟩ :
        {M : Matrix (Fin n) (Fin n) ℂ // IsUnit M})
      ⟨A'.1⁻¹, Matrix.isUnit_nonsing_inv_iff.mpr A'.2⟩ where
  toFun t := ⟨(γ t).1⁻¹, Matrix.isUnit_nonsing_inv_iff.mpr (γ t).2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hM : Continuous (fun t : unitInterval => (γ t).1) :=
      continuous_subtype_val.comp γ.continuous
    have hdet : Continuous (fun t : unitInterval => (γ t).1.det) := by
      simp_rw [Matrix.det_apply]
      refine continuous_finsetSum _ fun σ _ => continuous_const.smul ?_
      exact continuous_finsetProd _ fun i _ =>
        (continuous_apply i).comp ((continuous_apply (σ i)).comp hM)
    have hdet_ne : ∀ t : unitInterval, (γ t).1.det ≠ 0 := fun t =>
      ((Matrix.isUnit_iff_isUnit_det _).mp (γ t).2).ne_zero
    have hadj : Continuous (fun t : unitInterval => (γ t).1.adjugate) := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      simp only [Matrix.adjugate_apply, Matrix.det_apply]
      have hupd : Continuous (fun t : unitInterval => (γ t).1.updateRow j (Pi.single i 1)) := by
        refine continuous_pi fun r => continuous_pi fun c => ?_
        by_cases hr : r = j
        · subst hr; simp [Matrix.updateRow_self]; exact continuous_const
        · simp [Matrix.updateRow_ne hr]
          exact (continuous_apply c).comp ((continuous_apply r).comp hM)
      refine continuous_finsetSum _ fun σ _ => continuous_const.smul ?_
      exact continuous_finsetProd _ fun k _ =>
        (continuous_apply k).comp ((continuous_apply (σ k)).comp hupd)
    have hcont : Continuous (fun t : unitInterval => ((γ t).1.det)⁻¹ • (γ t).1.adjugate) :=
      (hdet.inv₀ hdet_ne).smul hadj
    refine hcont.congr fun t => ?_
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  source' := by apply Subtype.ext; simp
  target' := by apply Subtype.ext; simp

lemma isUnit_transvection {n : ℕ} (i j : Fin n) (hij : i ≠ j) (c : ℂ) :
    IsUnit (Matrix.transvection i j c) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transvection_of_ne i j hij]
  exact isUnit_one

lemma gl_path_transvection {n : ℕ} (i j : Fin n) (hij : i ≠ j) (c : ℂ) :
    Nonempty (Path (⟨Matrix.transvection i j c, isUnit_transvection i j hij c⟩ :
      {M : Matrix (Fin n) (Fin n) ℂ // IsUnit M}) ⟨1, isUnit_one⟩) := by
  refine ⟨⟨⟨fun t => ⟨Matrix.transvection i j (((1 - (t : ℝ) : ℝ) : ℂ) * c),
      isUnit_transvection i j hij _⟩, ?_⟩, ?_, ?_⟩⟩
  · refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun r => continuous_pi fun s => ?_
    simp only [Matrix.transvection, Matrix.add_apply]
    by_cases h : r = i ∧ s = j
    · rcases h with ⟨rfl, rfl⟩
      simp only [Matrix.single_apply_same]
      exact continuous_const.add
        ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)).mul
          continuous_const)
    · have h0 : ∀ a : ℂ, Matrix.single i j a r s = 0 := fun a =>
        Matrix.single_apply_of_ne i j a r s (by tauto)
      simp only [h0, add_zero]
      exact continuous_const
  · apply Subtype.ext; ext r s; simp [Matrix.transvection]
  · apply Subtype.ext; ext r s; simp [Matrix.transvection]

lemma isUnit_diag0 {m : ℕ} (c : ℂ) (hc : c ≠ 0) :
    IsUnit (Matrix.diagonal (Function.update (fun _ : Fin (m + 1) => (1 : ℂ)) 0 c)) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
  rw [Fin.prod_univ_succ, Function.update_self]
  have hrest : (∏ i : Fin m, Function.update (fun _ : Fin (m + 1) => (1 : ℂ)) 0 c i.succ) = 1 :=
    Finset.prod_eq_one fun i _ => Function.update_of_ne (Fin.succ_ne_zero i) _ _
  rw [hrest, mul_one]
  exact isUnit_iff_ne_zero.mpr hc

lemma gl_path_diag0 {m : ℕ} (c : ℂ) (hc : c ≠ 0) :
    Nonempty (Path (⟨Matrix.diagonal (Function.update (fun _ : Fin (m + 1) => (1 : ℂ)) 0 c),
      isUnit_diag0 c hc⟩ : {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ // IsUnit M})
      ⟨1, isUnit_one⟩) := by
  obtain ⟨γ⟩ := complex_path_to_one c hc
  refine ⟨⟨⟨fun t => ⟨Matrix.diagonal (Function.update (fun _ : Fin (m + 1) => (1 : ℂ)) 0 (γ t).1),
      isUnit_diag0 (γ t).1 (γ t).2⟩, ?_⟩, ?_, ?_⟩⟩
  · refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun r => continuous_pi fun s => ?_
    by_cases hrs : r = s
    · subst hrs
      simp only [Matrix.diagonal_apply_eq]
      by_cases hr0 : r = 0
      · subst hr0; simp only [Function.update_self]
        exact continuous_subtype_val.comp γ.continuous
      · simp only [Function.update_of_ne hr0]; exact continuous_const
    · simp only [Matrix.diagonal_apply_ne _ hrs]; exact continuous_const
  · apply Subtype.ext; simp
  · apply Subtype.ext
    ext r s
    by_cases hrs : r = s
    · subst hrs
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      by_cases hr0 : r = 0
      · subst hr0; simp
      · simp [hr0]
    · simp [Matrix.diagonal_apply_ne _ hrs, Matrix.one_apply_ne hrs]

private lemma gl_reduceLeft {n : ℕ} (L A : Matrix (Fin n) (Fin n) ℂ) (hL : IsUnit L) (hA : IsUnit A)
    (hγL : Nonempty (Path (⟨L, hL⟩ : {B : Matrix (Fin n) (Fin n) ℂ // IsUnit B}) ⟨1, isUnit_one⟩))
    (hγLA : Nonempty (Path (⟨L * A, hL.mul hA⟩ : {B : Matrix (Fin n) (Fin n) ℂ // IsUnit B}) ⟨1, isUnit_one⟩)) :
    Nonempty (Path (⟨A, hA⟩ : {B : Matrix (Fin n) (Fin n) ℂ // IsUnit B}) ⟨1, isUnit_one⟩) := by
  rcases hγL with ⟨γL⟩
  rcases hγLA with ⟨γLA⟩
  have hprod := glPathMul (glPathInv γL) γLA
  have hsrc : (⟨L⁻¹ * (L * A), (Matrix.isUnit_nonsing_inv_iff.mpr hL).mul (hL.mul hA)⟩ :
      {B : Matrix (Fin n) (Fin n) ℂ // IsUnit B}) = ⟨A, hA⟩ := by
    apply Subtype.ext
    change L⁻¹ * (L * A) = A
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hL),
      Matrix.one_mul]
  have htgt : (⟨(1 : Matrix (Fin n) (Fin n) ℂ)⁻¹ * 1,
      (Matrix.isUnit_nonsing_inv_iff.mpr isUnit_one).mul isUnit_one⟩ :
      {B : Matrix (Fin n) (Fin n) ℂ // IsUnit B}) = ⟨1, isUnit_one⟩ := by
    apply Subtype.ext; simp
  exact ⟨Path.cast hprod hsrc.symm htgt.symm⟩

private lemma gl_reduceRight {n : ℕ} (A R : Matrix (Fin n) (Fin n) ℂ) (hA : IsUnit A) (hR : IsUnit R)
    (hγR : Nonempty (Path (⟨R, hR⟩ : {B : Matrix (Fin n) (Fin n) ℂ // IsUnit B}) ⟨1, isUnit_one⟩))
    (hγAR : Nonempty (Path (⟨A * R, hA.mul hR⟩ : {B : Matrix (Fin n) (Fin n) ℂ // IsUnit B}) ⟨1, isUnit_one⟩)) :
    Nonempty (Path (⟨A, hA⟩ : {B : Matrix (Fin n) (Fin n) ℂ // IsUnit B}) ⟨1, isUnit_one⟩) := by
  rcases hγR with ⟨γR⟩
  rcases hγAR with ⟨γAR⟩
  have hprod := glPathMul γAR (glPathInv γR)
  have hsrc : (⟨(A * R) * R⁻¹, (hA.mul hR).mul (Matrix.isUnit_nonsing_inv_iff.mpr hR)⟩ :
      {B : Matrix (Fin n) (Fin n) ℂ // IsUnit B}) = ⟨A, hA⟩ := by
    apply Subtype.ext
    change (A * R) * R⁻¹ = A
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hR),
      Matrix.mul_one]
  have htgt : (⟨(1 : Matrix (Fin n) (Fin n) ℂ) * 1⁻¹,
      isUnit_one.mul (Matrix.isUnit_nonsing_inv_iff.mpr isUnit_one)⟩ :
      {B : Matrix (Fin n) (Fin n) ℂ // IsUnit B}) = ⟨1, isUnit_one⟩ := by
    apply Subtype.ext; simp
  exact ⟨Path.cast hprod hsrc.symm htgt.symm⟩

/-- `GL_n(ℂ)` is path-connected: every invertible complex matrix connects continuously to `1`. -/
theorem gl_path_to_one : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (hM : IsUnit M),
    Nonempty (Path (⟨M, hM⟩ : {A : Matrix (Fin n) (Fin n) ℂ // IsUnit A}) ⟨1, isUnit_one⟩)
  | 0, M, hM => by
    have h1 : M = 1 := Subsingleton.elim M 1
    subst h1
    exact ⟨Path.refl _⟩
  | m + 1, M, hM => by
    -- Step 1: Find a nonzero entry in column 0 and move it to `(0, 0)` via `L₁ ~ 1`:
    have hex0 : ∃ i : Fin (m + 1), M i 0 ≠ 0 := by
      by_contra hall
      push Not at hall
      have hdet0 : M.det = 0 := Matrix.det_eq_zero_of_column_eq_zero 0 hall
      exact ((Matrix.isUnit_iff_isUnit_det _).mp hM).ne_zero hdet0
    obtain ⟨i₀, hi₀⟩ := hex0
    have hstep1 : ∃ (L₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (hL₁ : IsUnit L₁),
        Nonempty (Path (⟨L₁, hL₁⟩ : {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ // IsUnit A}) ⟨1, isUnit_one⟩) ∧
        (L₁ * M) 0 0 ≠ 0 := by
      by_cases hi : i₀ = 0
      · subst hi
        exact ⟨1, isUnit_one, ⟨Path.refl _⟩, by simpa using hi₀⟩
      · have h0i : (0 : Fin (m + 1)) ≠ i₀ := Ne.symm hi
        let T := Matrix.transvection 0 i₀ (-1 : ℂ) * Matrix.transvection i₀ 0 (1 : ℂ) *
            Matrix.transvection 0 i₀ (-1 : ℂ)
        have hT : IsUnit T := ((isUnit_transvection 0 i₀ h0i (-1)).mul
          (isUnit_transvection i₀ 0 hi 1)).mul (isUnit_transvection 0 i₀ h0i (-1))
        obtain ⟨γ1⟩ := gl_path_transvection 0 i₀ h0i (-1 : ℂ)
        obtain ⟨γ2⟩ := gl_path_transvection i₀ 0 hi (1 : ℂ)
        have hγT : Nonempty (Path (⟨T, hT⟩ : {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ // IsUnit A}) ⟨1, isUnit_one⟩) := by
          have hp := glPathMul (glPathMul γ1 γ2) γ1
          exact ⟨Path.cast hp rfl (by apply Subtype.ext; simp)⟩
        refine ⟨T, hT, hγT, ?_⟩
        have hval : (T * M) 0 0 = -M i₀ 0 := by
          have htr : ∀ (a b : Fin (m + 1)) (c : ℂ) (N : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
              (r : Fin (m + 1)),
              (Matrix.transvection a b c * N) r 0 = N r 0 + (if r = a then c * N b 0 else 0) := by
            intro a b c N r
            rw [Matrix.transvection, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply]
            congr 1
            by_cases hra : r = a
            · subst hra
              rw [if_pos rfl, Finset.sum_eq_single b]
              · simp [Matrix.single_apply_same]
              · intro k _ hkb
                rw [Matrix.single_apply_of_ne r b c r k (by tauto), zero_mul]
              · intro h; exact (h (Finset.mem_univ b)).elim
            · rw [if_neg hra]
              refine Finset.sum_eq_zero fun k _ => ?_
              rw [Matrix.single_apply_of_ne a b c r k (by tauto), zero_mul]
          dsimp only [T]
          rw [Matrix.mul_assoc, Matrix.mul_assoc]
          rw [htr 0 i₀ (-1) _ 0, if_pos rfl, htr i₀ 0 1 _ 0, if_neg h0i, add_zero,
            htr i₀ 0 1 _ i₀, if_pos rfl, htr 0 i₀ (-1) M 0, if_pos rfl,
            htr 0 i₀ (-1) M i₀, if_neg hi, add_zero]
          ring
        rw [hval]
        exact neg_ne_zero.mpr hi₀
    obtain ⟨L₁, hL₁, hγL₁, hM1_00⟩ := hstep1
    refine gl_reduceLeft L₁ M hL₁ hM hγL₁ ?_
    set M₁ := L₁ * M
    have hM₁ : IsUnit M₁ := hL₁.mul hM
    -- Step 2: Scale row 0 by `(M₁ 0 0)⁻¹` so `(0, 0)` entry becomes `1`:
    let L₂ := Matrix.diagonal (Function.update (fun _ : Fin (m + 1) => (1 : ℂ)) 0 (M₁ 0 0)⁻¹)
    have hL₂ : IsUnit L₂ := isUnit_diag0 (M₁ 0 0)⁻¹ (inv_ne_zero hM1_00)
    have hγL₂ := gl_path_diag0 (m := m) (M₁ 0 0)⁻¹ (inv_ne_zero hM1_00)
    refine gl_reduceLeft L₂ M₁ hL₂ hM₁ hγL₂ ?_
    set M₂ := L₂ * M₁
    have hM₂ : IsUnit M₂ := hL₂.mul hM₁
    have hM₂_00 : M₂ 0 0 = 1 := by
      dsimp only [M₂, L₂]
      rw [Matrix.diagonal_mul, Function.update_self, inv_mul_cancel₀ hM1_00]
    -- Step 3: Clear column 0 below `(0, 0)` via lower-triangular unipotent `L₃`:
    let L₃ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
      1 + Matrix.of fun i j => if i ≠ 0 ∧ j = 0 then -M₂ i 0 else 0
    have hL₃_unit : ∀ t : ℝ, IsUnit (1 + Matrix.of fun i j : Fin (m + 1) =>
        if i ≠ 0 ∧ j = 0 then (t : ℂ) * (-M₂ i 0) else 0) := by
      intro t
      rw [Matrix.isUnit_iff_isUnit_det]
      have htri : (1 + Matrix.of fun i j : Fin (m + 1) =>
          if i ≠ 0 ∧ j = 0 then (t : ℂ) * (-M₂ i 0) else 0).BlockTriangular OrderDual.toDual := by
        intro i j hij
        have hlt : i < j := hij
        have hj0 : j ≠ 0 := fun h => by subst h; exact Nat.not_lt_zero i.1 hlt
        simp [Matrix.one_apply_ne (ne_of_lt hlt), hj0]
      rw [Matrix.det_of_isLowerTriangular _ htri]
      have hdiag : (∏ i : Fin (m + 1), (1 + Matrix.of fun a b : Fin (m + 1) =>
          if a ≠ 0 ∧ b = 0 then (t : ℂ) * (-M₂ a 0) else 0) i i) = 1 := by
        refine Finset.prod_eq_one fun i _ => ?_
        by_cases hi : i = 0 <;> simp [hi]
      rw [hdiag]
      exact isUnit_one
    have hL₃ : IsUnit L₃ := by simpa [L₃] using hL₃_unit 1
    have hγL₃ : Nonempty (Path (⟨L₃, hL₃⟩ :
        {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ // IsUnit A}) ⟨1, isUnit_one⟩) := by
      refine ⟨⟨⟨fun t => ⟨1 + Matrix.of fun i j =>
          if i ≠ 0 ∧ j = 0 then ((1 - (t : ℝ) : ℝ) : ℂ) * (-M₂ i 0) else 0,
          by simpa using hL₃_unit (1 - (t : ℝ))⟩, ?_⟩, ?_, ?_⟩⟩
      · refine Continuous.subtype_mk ?_ _
        refine continuous_pi fun r => continuous_pi fun s => ?_
        simp only [Matrix.add_apply, Matrix.of_apply]
        by_cases h : r ≠ 0 ∧ s = 0
        · simp only [if_pos h]
          exact continuous_const.add
            ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)).mul
              continuous_const)
        · simp only [if_neg h]; exact continuous_const
      · apply Subtype.ext; ext r s; simp [L₃]
      · apply Subtype.ext; ext r s; simp
    refine gl_reduceLeft L₃ M₂ hL₃ hM₂ hγL₃ ?_
    set M₃ := L₃ * M₂
    have hM₃ : IsUnit M₃ := hL₃.mul hM₂
    have hM₃_00 : M₃ 0 0 = 1 := by
      dsimp only [M₃, L₃]
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, hM₂_00]
      have h0 : (Matrix.of (fun i j : Fin (m + 1) => if i ≠ 0 ∧ j = 0 then -M₂ i 0 else 0) * M₂) 0 0 = 0 := by
        simp [Matrix.mul_apply]
      rw [h0, add_zero]
    have hM₃_col0 : ∀ i : Fin m, M₃ i.succ 0 = 0 := by
      intro i
      dsimp only [M₃, L₃]
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply]
      rw [Finset.sum_eq_single (0 : Fin (m + 1))]
      · simp [Fin.succ_ne_zero, hM₂_00]
      · intro k _ hk; simp [hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    -- Step 4: Clear row 0 to the right of `(0, 0)` via upper-triangular unipotent `R₁`:
    let R₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
      1 + Matrix.of fun i j => if i = 0 ∧ j ≠ 0 then -M₃ 0 j else 0
    have hR₁_unit : ∀ t : ℝ, IsUnit (1 + Matrix.of fun i j : Fin (m + 1) =>
        if i = 0 ∧ j ≠ 0 then (t : ℂ) * (-M₃ 0 j) else 0) := by
      intro t
      rw [Matrix.isUnit_iff_isUnit_det]
      have htri : (1 + Matrix.of fun i j : Fin (m + 1) =>
          if i = 0 ∧ j ≠ 0 then (t : ℂ) * (-M₃ 0 j) else 0).BlockTriangular id := by
        intro i j hij
        have hlt : j < i := hij
        have hi0 : i ≠ 0 := fun h => by subst h; exact Nat.not_lt_zero j.1 hlt
        simp [Matrix.one_apply_ne (ne_of_gt hlt), hi0]
      rw [Matrix.det_of_isUpperTriangular htri]
      have hdiag : (∏ i : Fin (m + 1), (1 + Matrix.of fun a b : Fin (m + 1) =>
          if a = 0 ∧ b ≠ 0 then (t : ℂ) * (-M₃ 0 b) else 0) i i) = 1 := by
        refine Finset.prod_eq_one fun i _ => ?_
        by_cases hi : i = 0 <;> simp [hi]
      rw [hdiag]
      exact isUnit_one
    have hR₁ : IsUnit R₁ := by simpa [R₁] using hR₁_unit 1
    have hγR₁ : Nonempty (Path (⟨R₁, hR₁⟩ :
        {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ // IsUnit A}) ⟨1, isUnit_one⟩) := by
      refine ⟨⟨⟨fun t => ⟨1 + Matrix.of fun i j =>
          if i = 0 ∧ j ≠ 0 then ((1 - (t : ℝ) : ℝ) : ℂ) * (-M₃ 0 j) else 0,
          by simpa using hR₁_unit (1 - (t : ℝ))⟩, ?_⟩, ?_, ?_⟩⟩
      · refine Continuous.subtype_mk ?_ _
        refine continuous_pi fun r => continuous_pi fun s => ?_
        simp only [Matrix.add_apply, Matrix.of_apply]
        by_cases h : r = 0 ∧ s ≠ 0
        · simp only [if_pos h]
          exact continuous_const.add
            ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)).mul
              continuous_const)
        · simp only [if_neg h]; exact continuous_const
      · apply Subtype.ext; ext r s; simp [R₁]
      · apply Subtype.ext; ext r s; simp
    refine gl_reduceRight M₃ R₁ hM₃ hR₁ hγR₁ ?_
    set M₄ := M₃ * R₁
    have hM₄ : IsUnit M₄ := hM₃.mul hR₁
    have hM₄_00 : M₄ 0 0 = 1 := by
      dsimp only [M₄, R₁]
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, hM₃_00]
      have h0 : (M₃ * Matrix.of (fun i j : Fin (m + 1) => if i = 0 ∧ j ≠ 0 then -M₃ 0 j else 0)) 0 0 = 0 := by
        simp [Matrix.mul_apply]
      rw [h0, add_zero]
    have hM₄_col0 : ∀ i : Fin m, M₄ i.succ 0 = 0 := by
      intro i
      dsimp only [M₄, R₁]
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, hM₃_col0 i, zero_add]
      simp [Matrix.mul_apply]
    have hM₄_row0 : ∀ j : Fin m, M₄ 0 j.succ = 0 := by
      intro j
      dsimp only [M₄, R₁]
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply]
      rw [Finset.sum_eq_single (0 : Fin (m + 1))]
      · simp [Fin.succ_ne_zero, hM₃_00]
      · intro k _ hk; simp [hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    -- Step 5: Block-diagonal reduction to `M' : Matrix (Fin m) (Fin m) ℂ`:
    let M' : Matrix (Fin m) (Fin m) ℂ := fun i j => M₄ i.succ j.succ
    let liftBlock : Matrix (Fin m) (Fin m) ℂ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := fun A =>
      Matrix.of fun i j =>
        Fin.cases (Fin.cases (1 : ℂ) (fun _ => 0) j)
          (fun i' => Fin.cases (0 : ℂ) (fun j' => A i' j') j) i
    have hlift_eq : liftBlock M' = M₄ := by
      ext i j
      refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
      · simpa [liftBlock] using hM₄_00.symm
      · intro j'; simpa [liftBlock] using (hM₄_row0 j').symm
      · intro i'; simpa [liftBlock] using (hM₄_col0 i').symm
      · intro i' j'; simp [liftBlock, M']
    have hdet_lift : ∀ A : Matrix (Fin m) (Fin m) ℂ, (liftBlock A).det = A.det := by
      intro A
      rw [Matrix.det_succ_column_zero]
      rw [Finset.sum_eq_single (0 : Fin (m + 1))]
      · simp [liftBlock, Matrix.submatrix, Fin.succAbove]
        rfl
      · intro i _ hi
        obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi
        simp [liftBlock]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hM' : IsUnit M' := by
      rw [Matrix.isUnit_iff_isUnit_det, ← hdet_lift M', hlift_eq]
      exact (Matrix.isUnit_iff_isUnit_det _).mp hM₄
    obtain ⟨γ'⟩ := gl_path_to_one M' hM'
    refine ⟨⟨⟨fun t => (⟨liftBlock (γ' t).1, by
        rw [Matrix.isUnit_iff_isUnit_det, hdet_lift]
        exact (Matrix.isUnit_iff_isUnit_det _).mp (γ' t).2⟩ :
          {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ // IsUnit A}), ?_⟩, ?_, ?_⟩⟩
    · refine Continuous.subtype_mk ?_ _
      refine continuous_pi fun i => continuous_pi fun j => ?_
      refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
      · simp only [liftBlock, Matrix.of_apply, Fin.cases_zero]; exact continuous_const
      · intro j'; simp only [liftBlock, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]; exact continuous_const
      · intro i'; simp only [liftBlock, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]; exact continuous_const
      · intro i' j'
        simp only [liftBlock, Matrix.of_apply, Fin.cases_succ]
        have hγ'val : Continuous (fun t : unitInterval => (γ' t).1) :=
          continuous_subtype_val.comp γ'.continuous
        exact (continuous_apply i').comp ((continuous_apply j').comp hγ'val)
    · apply Subtype.ext; simpa using hlift_eq
    · apply Subtype.ext
      ext i j
      refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
      · simp [liftBlock]
      · intro j'; simp [liftBlock, Matrix.one_apply_ne (Fin.succ_ne_zero j').symm]
      · intro i'; simp [liftBlock, Matrix.one_apply_ne (Fin.succ_ne_zero i')]
      · intro i' j'; simp [liftBlock, Matrix.one_apply]

end ComplexGL

section IdempotentDiag

/-- Standard diagonal idempotent matrix of size `m` with `r` leading ones. -/
def diagIdem (m r : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.diagonal fun i : Fin m => if i.1 < r then 1 else 0

lemma diagIdem_sq (m r : ℕ) : diagIdem m r * diagIdem m r = diagIdem m r := by
  ext i j
  simp only [diagIdem, Matrix.diagonal_mul_diagonal]
  by_cases hij : i = j
  · subst hij; simp only [Matrix.diagonal_apply_eq]; split_ifs <;> simp
  · simp [Matrix.diagonal_apply_ne _ hij]

lemma diagIdem_trace (m r : ℕ) (hr : r ≤ m) : (diagIdem m r).trace = (r : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, diagIdem, Matrix.diagonal_apply_eq]
  rw [Finset.sum_boole]
  have hcard : (Finset.univ.filter fun i : Fin m => i.1 < r).card = r := by
    have hbij : (Finset.univ.filter fun i : Fin m => i.1 < r).card = (Finset.range r).card := by
      refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i1 _ i2 _ h; exact Fin.ext h
      · intro k hk
        have hkr : k < r := Finset.mem_range.mp hk
        exact ⟨⟨k, lt_of_lt_of_le hkr hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkr⟩, rfl⟩
    rw [hbij, Finset.card_range]
  exact_mod_cast hcard

/-- Every complex idempotent matrix `E` is path-connected in idempotents to `diagIdem m r`,
with `r ≤ m` and `E.trace = r`. -/
theorem idem_path_to_diag {m : ℕ} (E : Matrix (Fin m) (Fin m) ℂ) (hE : E * E = E) :
    ∃ (r : ℕ), r ≤ m ∧
      Nonempty (Path (⟨E, hE⟩ : {A : Matrix (Fin m) (Fin m) ℂ // A * A = A})
        ⟨diagIdem m r, diagIdem_sq m r⟩) ∧
      E.trace = (r : ℂ) := by
  let L : (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ) := E.mulVecLin
  have hL_idem : ∀ v, L (L v) = L v := fun v => by
    change E.mulVec (E.mulVec v) = E.mulVec v
    rw [Matrix.mulVec_mulVec, hE]
  let V₁ : Submodule ℂ (Fin m → ℂ) := LinearMap.range L
  let V₀ : Submodule ℂ (Fin m → ℂ) := LinearMap.ker L
  have hcompl : IsCompl V₁ V₀ := by
    constructor
    · rw [disjoint_iff]
      ext v
      simp only [Submodule.mem_inf, Submodule.mem_bot, V₁, V₀, LinearMap.mem_range,
        LinearMap.mem_ker]
      constructor
      · rintro ⟨⟨w, rfl⟩, h0⟩
        rw [← hL_idem w, h0]
      · rintro rfl; exact ⟨⟨0, map_zero L⟩, map_zero L⟩
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      have hv : v = L v + (v - L v) := by abel
      rw [hv]
      refine Submodule.add_mem_sup ⟨v, rfl⟩ ?_
      change L (v - L v) = 0
      rw [map_sub, hL_idem, sub_self]
  let r : ℕ := Module.finrank ℂ V₁
  let s : ℕ := Module.finrank ℂ V₀
  have hrs : r + s = m := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq V₁ V₀
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_fin_fun] at hsum
    exact hsum.symm
  have hr_le : r ≤ m := by omega
  let b₁ : Module.Basis (Fin r) ℂ V₁ := Module.finBasis ℂ V₁
  let b₀ : Module.Basis (Fin s) ℂ V₀ := Module.finBasis ℂ V₀
  let eIdx : Fin r ⊕ Fin s ≃ Fin m := finSumFinEquiv.trans (finCongr hrs)
  let cols : Fin m → (Fin m → ℂ) := fun j =>
    match eIdx.symm j with
    | Sum.inl i => (b₁ i : Fin m → ℂ)
    | Sum.inr k => (b₀ k : Fin m → ℂ)
  let P : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun row col => cols col row
  have hP_mulVec_single : ∀ j : Fin m, P.mulVec (Pi.single j 1) = cols j := by
    intro j; ext row; simp [P, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hP_inj : Function.Injective P.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hsum : ∑ j : Fin m, x j • cols j = 0 := by
      have hx' : x = ∑ j : Fin m, x j • Pi.single j (1 : ℂ) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs at hx => rw [hx', map_sum]
      simpa [map_smul, hP_mulVec_single] using hx
    have hsplit : (∑ i : Fin r, x (eIdx (Sum.inl i)) • (b₁ i : Fin m → ℂ)) +
        (∑ k : Fin s, x (eIdx (Sum.inr k)) • (b₀ k : Fin m → ℂ)) = 0 := by
      rw [← hsum, ← eIdx.sum_comp, Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_; simp [cols]
      · refine Finset.sum_congr rfl fun k _ => ?_; simp [cols]
    have h1mem : (∑ i : Fin r, x (eIdx (Sum.inl i)) • (b₁ i : Fin m → ℂ)) ∈ V₁ :=
      V₁.sum_mem fun i _ => V₁.smul_mem _ (b₁ i).2
    have h0mem : (∑ k : Fin s, x (eIdx (Sum.inr k)) • (b₀ k : Fin m → ℂ)) ∈ V₀ :=
      V₀.sum_mem fun k _ => V₀.smul_mem _ (b₀ k).2
    have h1_in_V0 : (∑ i : Fin r, x (eIdx (Sum.inl i)) • (b₁ i : Fin m → ℂ)) ∈ V₀ := by
      have heq : (∑ i : Fin r, x (eIdx (Sum.inl i)) • (b₁ i : Fin m → ℂ)) =
          -(∑ k : Fin s, x (eIdx (Sum.inr k)) • (b₀ k : Fin m → ℂ)) :=
        eq_neg_of_add_eq_zero_left hsplit
      rw [heq]; exact V₀.neg_mem h0mem
    have h1zero : (∑ i : Fin r, x (eIdx (Sum.inl i)) • (b₁ i : Fin m → ℂ)) = 0 := by
      have hbot : (∑ i : Fin r, x (eIdx (Sum.inl i)) • (b₁ i : Fin m → ℂ)) ∈ V₁ ⊓ V₀ :=
        ⟨h1mem, h1_in_V0⟩
      rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hbot
      exact hbot
    have h0zero : (∑ k : Fin s, x (eIdx (Sum.inr k)) • (b₀ k : Fin m → ℂ)) = 0 := by
      rw [h1zero, zero_add] at hsplit; exact hsplit
    have h1coeffs : ∀ i : Fin r, x (eIdx (Sum.inl i)) = 0 := by
      have hsub : (∑ i : Fin r, x (eIdx (Sum.inl i)) • b₁ i : V₁) = 0 := by
        apply Subtype.ext; simpa [Submodule.coe_sum] using h1zero
      exact Fintype.linearIndependent_iff.mp b₁.linearIndependent (fun i => x (eIdx (Sum.inl i))) hsub
    have h0coeffs : ∀ k : Fin s, x (eIdx (Sum.inr k)) = 0 := by
      have hsub : (∑ k : Fin s, x (eIdx (Sum.inr k)) • b₀ k : V₀) = 0 := by
        apply Subtype.ext; simpa [Submodule.coe_sum] using h0zero
      exact Fintype.linearIndependent_iff.mp b₀.linearIndependent (fun k => x (eIdx (Sum.inr k))) hsub
    ext j
    rcases hjs : eIdx.symm j with i | k
    · have hj : j = eIdx (Sum.inl i) := by rw [← hjs, eIdx.apply_symm_apply]
      rw [hj]; exact h1coeffs i
    · have hj : j = eIdx (Sum.inr k) := by rw [← hjs, eIdx.apply_symm_apply]
      rw [hj]; exact h0coeffs k
  have hP : IsUnit P := by
    rw [Matrix.isUnit_iff_isUnit_det]
    by_contra hnot
    have hdet0 : P.det = 0 := by simpa [isUnit_iff_ne_zero] using hnot
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    exact hv_ne (hP_inj (by simpa [LinearMap.map_zero] using hv0))
  have hEP : E * P = P * diagIdem m r := by
    have hcol : ∀ j : Fin m, (E * P).mulVec (Pi.single j 1) = (P * diagIdem m r).mulVec (Pi.single j 1) := by
      intro j
      rw [← Matrix.mulVec_mulVec, hP_mulVec_single, ← Matrix.mulVec_mulVec]
      have hdiag_s : (diagIdem m r).mulVec (Pi.single j 1) =
          (if j.1 < r then (1 : ℂ) else 0) • Pi.single j 1 := by
        ext k
        simp only [diagIdem, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases hkj : k = j
        · subst hkj; simp
        · simp [hkj]
      rw [hdiag_s, Matrix.mulVec_smul, hP_mulVec_single]
      rcases hjs : eIdx.symm j with i | k
      · have hjlt : j.1 < r := by
          have hj : j = eIdx (Sum.inl i) := by rw [← hjs, eIdx.apply_symm_apply]
          rw [hj]; exact i.2
        rw [if_pos hjlt, one_smul]
        dsimp only [cols]; rw [hjs]
        rcases (b₁ i).2 with ⟨w, hw⟩
        change L (b₁ i : Fin m → ℂ) = (b₁ i : Fin m → ℂ)
        rw [← hw, hL_idem]
      · have hjge : ¬ (j.1 < r) := by
          have hj : j = eIdx (Sum.inr k) := by rw [← hjs, eIdx.apply_symm_apply]
          rw [hj]; simp [eIdx]
        rw [if_neg hjge, zero_smul]
        dsimp only [cols]; rw [hjs]
        exact (b₀ k).2
    ext row col
    have h := congrFun (hcol col) row
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h
  have hconj : P * diagIdem m r * P⁻¹ = E := by
    rw [← hEP, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hP),
      Matrix.mul_one]
  have htr : E.trace = (r : ℂ) := by
    rw [← hconj, Matrix.trace_mul_cycle,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hP),
      Matrix.one_mul, diagIdem_trace m r hr_le]
  obtain ⟨γP⟩ := gl_path_to_one P hP
  let γPinv := glPathInv γP
  refine ⟨r, hr_le, ⟨⟨⟨fun t => (⟨(γP t).1 * diagIdem m r * (γPinv t).1, by
      have hdet : IsUnit (γP t).1.det := (Matrix.isUnit_iff_isUnit_det _).mp (γP t).2
      have hinv : (γPinv t).1 * (γP t).1 = 1 := Matrix.nonsing_inv_mul _ hdet
      calc ((γP t).1 * diagIdem m r * (γPinv t).1) * ((γP t).1 * diagIdem m r * (γPinv t).1)
          = (γP t).1 * diagIdem m r * ((γPinv t).1 * (γP t).1) * diagIdem m r * (γPinv t).1 := by
            simp only [Matrix.mul_assoc]
        _ = (γP t).1 * (diagIdem m r * diagIdem m r) * (γPinv t).1 := by
            rw [hinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (γP t).1 * diagIdem m r * (γPinv t).1 := by rw [diagIdem_sq]⟩ :
          {A : Matrix (Fin m) (Fin m) ℂ // A * A = A}), ?_⟩, ?_, ?_⟩⟩, htr⟩
  · refine Continuous.subtype_mk ?_ _
    exact ((continuous_subtype_val.comp γP.continuous).mul continuous_const).mul
      (continuous_subtype_val.comp γPinv.continuous)
  · apply Subtype.ext; simpa [γPinv, glPathInv] using hconj
  · apply Subtype.ext; simp [γPinv, glPathInv]

/-- A continuous real function on `unitInterval` taking only integer values is constant. -/
lemma continuous_int_val_const {f : unitInterval → ℝ} (hf : Continuous f)
    (hint : ∀ t : unitInterval, ∃ k : ℤ, f t = (k : ℝ)) :
    f 0 = f 1 := by
  by_contra hne
  obtain ⟨k0, hk0⟩ := hint 0
  obtain ⟨k1, hk1⟩ := hint 1
  have hkne : k0 ≠ k1 := fun h => hne (by rw [hk0, hk1, h])
  have hmid : ∃ y : ℝ, (y ∈ Set.Icc (f 0) (f 1) ∨ y ∈ Set.Icc (f 1) (f 0)) ∧
      ∀ k : ℤ, y ≠ (k : ℝ) := by
    by_cases hlt : k0 < k1
    · refine ⟨(k0 : ℝ) + 1 / 2, Or.inl ⟨by linarith, ?_⟩, ?_⟩
      · have hk : (k0 : ℝ) + 1 ≤ (k1 : ℝ) := by exact_mod_cast hlt
        linarith
      · intro k hk
        have h2 : (2 * k0 + 1 : ℤ) = 2 * k := by
          have : ((2 * k0 + 1 : ℤ) : ℝ) = ((2 * k : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        omega
    · have hgt : k1 < k0 := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hkne)
      refine ⟨(k1 : ℝ) + 1 / 2, Or.inr ⟨by linarith, ?_⟩, ?_⟩
      · have hk : (k1 : ℝ) + 1 ≤ (k0 : ℝ) := by exact_mod_cast hgt
        linarith
      · intro k hk
        have h2 : (2 * k1 + 1 : ℤ) = 2 * k := by
          have : ((2 * k1 + 1 : ℤ) : ℝ) = ((2 * k : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        omega
  obtain ⟨y, hy_mem, hy_not_int⟩ := hmid
  have hconn : IsPreconnected (Set.univ : Set unitInterval) := isPreconnected_univ
  have himg := hconn.image f hf.continuousOn
  have hy_in : y ∈ f '' Set.univ := by
    rcases hy_mem with h | h
    · exact himg.Icc_subset ⟨0, Set.mem_univ _, rfl⟩ ⟨1, Set.mem_univ _, rfl⟩ h
    · exact himg.Icc_subset ⟨1, Set.mem_univ _, rfl⟩ ⟨0, Set.mem_univ _, rfl⟩ h
  rcases hy_in with ⟨t, _, rfl⟩
  obtain ⟨k, hk⟩ := hint t
  exact hy_not_int k hk

lemma idem_trace_eq_nat {m : ℕ} (E : Matrix (Fin m) (Fin m) ℂ) (hE : E * E = E) :
    ∃ r : ℕ, E.trace = (r : ℂ) := by
  obtain ⟨r, _, _, htr⟩ := idem_path_to_diag E hE
  exact ⟨r, htr⟩

lemma path_idem_trace_eq {m : ℕ} {E₁ E₂ : {A : Matrix (Fin m) (Fin m) ℂ // A * A = A}}
    (γ : Path E₁ E₂) : E₁.1.trace = E₂.1.trace := by
  have hre : (E₁.1.trace).re = (E₂.1.trace).re := by
    have hf : Continuous fun t : unitInterval => ((γ t).1.trace).re := by
      have hval : Continuous (fun t : unitInterval => (γ t).1) :=
        continuous_subtype_val.comp γ.continuous
      exact Complex.continuous_re.comp (continuous_finsetSum _ fun i _ =>
        (continuous_apply i).comp ((continuous_apply i).comp hval))
    have hint : ∀ t : unitInterval, ∃ k : ℤ, ((γ t).1.trace).re = (k : ℝ) := fun t => by
      obtain ⟨r, hr⟩ := idem_trace_eq_nat (γ t).1 (γ t).2
      exact ⟨(r : ℤ), by rw [hr]; simp⟩
    have heq := continuous_int_val_const hf hint
    simpa using heq
  obtain ⟨r1, hr1⟩ := idem_trace_eq_nat E₁.1 E₁.2
  obtain ⟨r2, hr2⟩ := idem_trace_eq_nat E₂.1 E₂.2
  rw [hr1, hr2] at hre ⊢
  simp only [Complex.natCast_re] at hre
  exact_mod_cast hre

end IdempotentDiag

section BanachIdemRetract

/-- Positive binomial coefficients `b_k = (-1)^k C(-1/2, k) = C(2k, k) / 4^k`. -/
noncomputable def binomHalf : ℕ → ℝ
  | 0 => 1
  | k + 1 => binomHalf k * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2))

lemma binomHalf_pos : ∀ k : ℕ, 0 < binomHalf k
  | 0 => by simp [binomHalf]
  | k + 1 => mul_pos (binomHalf_pos k) (by positivity)

lemma binomHalf_le_one : ∀ k : ℕ, binomHalf k ≤ 1
  | 0 => by simp [binomHalf]
  | k + 1 => by
    have h1 := binomHalf_le_one k
    have h2 : (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have h3 : 0 ≤ (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) := by positivity
    calc binomHalf (k + 1) = binomHalf k * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) := rfl
      _ ≤ 1 * 1 := mul_le_mul h1 h2 h3 zero_le_one
      _ = 1 := one_mul 1

/-- Pure polynomial-derivative proof that `∑_{i=0}^n binomHalf i * binomHalf (n - i) = 1`. -/
lemma binomHalf_cauchy_sum (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), binomHalf i * binomHalf (n - i) = 1 := by
  let S : Polynomial ℝ := ∑ k ∈ Finset.range (n + 1), Polynomial.C (binomHalf k) * Polynomial.X ^ k
  have hS_coeff : ∀ k : ℕ, S.coeff k = if k ≤ n then binomHalf k else 0 := by
    intro k
    simp only [S, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k ≤ n
    · rw [if_pos hk, Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [Ne.symm hjk]
      · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim
    · rw [if_neg hk]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hne : k ≠ j := fun h => hk (h ▸ hjn)
      simp [hne]
  have hode_coeff : ∀ k : ℕ, k < n →
      (Polynomial.C 2 * (1 - Polynomial.X) * Polynomial.derivative S - S).coeff k = 0 := by
    intro k hkn
    have h1 : ((1 - Polynomial.X) * Polynomial.derivative S).coeff k =
        ((k : ℝ) + 1) * S.coeff (k + 1) - (k : ℝ) * S.coeff k := by
      rw [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_derivative]
      cases k with
      | zero => simp
      | succ k' =>
        rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
        push_cast
        ring
    rw [Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul, h1, hS_coeff (k + 1),
      hS_coeff k, if_pos (Nat.succ_le_of_lt hkn), if_pos (le_of_lt hkn)]
    simp only [binomHalf]
    have hden : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
    field_simp [hden]
    ring
  have hderiv_eq : Polynomial.derivative ((1 - Polynomial.X) * (S * S)) =
      S * (Polynomial.C 2 * (1 - Polynomial.X) * Polynomial.derivative S - S) := by
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X, zero_sub, neg_one_mul, map_ofNat]
    ring
  have hderiv_zero : ∀ k : ℕ, k < n →
      (Polynomial.derivative ((1 - Polynomial.X) * (S * S))).coeff k = 0 := by
    intro k hkn
    rw [hderiv_eq, Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hxsum : x.1 + x.2 = k := by simpa using hx
    have hx2 : x.2 < n := by omega
    rw [hode_coeff x.2 hx2, mul_zero]
  have hdiff_zero : ∀ m : ℕ, 1 ≤ m → m ≤ n → ((1 - Polynomial.X) * (S * S)).coeff m = 0 := by
    intro m hm1 hmn
    have h := hderiv_zero (m - 1) (by omega)
    rw [Polynomial.coeff_derivative] at h
    have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm1
    have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hm_eq
    rw [hm_eq, hcast] at h
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (mul_eq_zero.mp h).resolve_right hm_ne
  have hSS_coeff : ∀ m : ℕ, m ≤ n →
      (S * S).coeff m = ∑ i ∈ Finset.range (m + 1), binomHalf i * binomHalf (m - i) := by
    intro m hmn
    rw [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => S.coeff a * S.coeff b)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have him : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [hS_coeff i, hS_coeff (m - i), if_pos (le_trans him hmn),
      if_pos (le_trans (Nat.sub_le m i) hmn)]
  have hstep : ∀ m : ℕ, m ≤ n → (S * S).coeff m = 1 := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [hSS_coeff 0 (Nat.zero_le n)]
      simp [binomHalf]
    | succ m' ih =>
      intro hm
      have h0 := hdiff_zero (m' + 1) (Nat.succ_pos m') hm
      rw [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul] at h0
      linarith [ih (Nat.le_of_succ_le hm)]
  rw [← hSS_coeff n le_rfl]
  exact hstep n le_rfl

variable {R : Type*} [NormedRing R] [CompleteSpace R] [NormedAlgebra ℂ R]

omit [CompleteSpace R] [NormedAlgebra ℂ R] in
private lemma norm_pow_le_C (d : R) (k : ℕ) : ‖d ^ k‖ ≤ max 1 ‖(1 : R)‖ * ‖d‖ ^ k := by
  cases k with
  | zero => simp
  | succ k' =>
    calc ‖d ^ (k' + 1)‖
        ≤ ‖d‖ ^ (k' + 1) := norm_pow_le' d (Nat.succ_pos k')
      _ = 1 * ‖d‖ ^ (k' + 1) := (one_mul _).symm
      _ ≤ max 1 ‖(1 : R)‖ * ‖d‖ ^ (k' + 1) :=
          mul_le_mul_of_nonneg_right (le_max_left 1 _) (pow_nonneg (norm_nonneg d) _)

/-- Binomial power series `(1 - d)^{-1/2} = ∑' k, binomHalf k • d ^ k` for `‖d‖ < 1`. -/
noncomputable def invSqrtSeries (d : R) : R :=
  ∑' k : ℕ, (binomHalf k : ℂ) • d ^ k

omit [CompleteSpace R] in
lemma summable_norm_invSqrtSeries {d : R} (hd : ‖d‖ < 1) :
    Summable fun k : ℕ => ‖(binomHalf k : ℂ) • d ^ k‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    ((summable_geometric_of_lt_one (norm_nonneg d) hd).mul_left (max 1 ‖(1 : R)‖))
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (binomHalf_pos k).le]
  calc binomHalf k * ‖d ^ k‖
      ≤ 1 * ‖d ^ k‖ := mul_le_mul_of_nonneg_right (binomHalf_le_one k) (norm_nonneg _)
    _ = ‖d ^ k‖ := one_mul _
    _ ≤ max 1 ‖(1 : R)‖ * ‖d‖ ^ k := norm_pow_le_C d k

lemma summable_invSqrtSeries {d : R} (hd : ‖d‖ < 1) :
    Summable fun k : ℕ => (binomHalf k : ℂ) • d ^ k :=
  (summable_norm_invSqrtSeries hd).of_norm

omit [NormedAlgebra ℂ R] in
/-- Cauchy product for absolutely summable series in any complete normed ring. -/
private lemma banach_cauchy_product {f g : ℕ → R}
    (hf : Summable fun n => ‖f n‖) (hg : Summable fun n => ‖g n‖) :
    (∑' i, f i) * (∑' j, g j) = ∑' n, ∑ i ∈ Finset.range (n + 1), f i * g (n - i) := by
  have hf_sum : Summable f := hf.of_norm
  have hg_sum : Summable g := hg.of_norm
  have hnorm_prod : Summable fun p : ℕ × ℕ => ‖f p.1‖ * ‖g p.2‖ :=
    hf.mul_of_nonneg hg (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  -- Compare partial sums on `[0..N] × [0..N]` vs the triangle `{i + j ≤ N}`:
  have hlim_sq : Filter.Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, f i) * (∑ j ∈ Finset.range N, g j))
      Filter.atTop (nhds ((∑' i, f i) * (∑' j, g j))) :=
    (hf_sum.hasSum.tendsto_sum_nat).mul (hg_sum.hasSum.tendsto_sum_nat)
  -- The Cauchy-product series is summable:
  have hcauchy_sum : Summable fun n : ℕ => ∑ i ∈ Finset.range (n + 1), f i * g (n - i) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => ∑ i ∈ Finset.range (n + 1), ‖f i‖ * ‖g (n - i)‖) ?_ ?_
    · refine summable_of_sum_range_le (c := ∑' p : ℕ × ℕ, ‖f p.1‖ * ‖g p.2‖)
        (fun n => Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (fun N => ?_)
      let T : Finset (ℕ × ℕ) := (Finset.range N).biUnion fun n =>
        (Finset.range (n + 1)).image fun i => (i, n - i)
      have hT_eq : (∑ n ∈ Finset.range N, ∑ i ∈ Finset.range (n + 1), ‖f i‖ * ‖g (n - i)‖) =
          ∑ p ∈ T, ‖f p.1‖ * ‖g p.2‖ := by
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.sum_image]
          intro i _ j _ h; exact (Prod.mk.inj h).1
        · intro n1 _ n2 _ hne
          refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
          rcases Finset.mem_image.mp hp1 with ⟨i1, hi1, rfl⟩
          rcases Finset.mem_image.mp hp2 with ⟨i2, hi2, heq⟩
          have h1 : i1 + (n1 - i1) = n1 := Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi1))
          have h2 : i2 + (n2 - i2) = n2 := Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi2))
          rcases Prod.mk.inj heq with ⟨rfl, _⟩
          omega
      rw [hT_eq]
      exact hnorm_prod.sum_le_tsum T (fun p _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    · intro n
      calc ‖∑ i ∈ Finset.range (n + 1), f i * g (n - i)‖
          ≤ ∑ i ∈ Finset.range (n + 1), ‖f i * g (n - i)‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range (n + 1), ‖f i‖ * ‖g (n - i)‖ :=
            Finset.sum_le_sum fun i _ => norm_mul_le _ _
  have hlim_tri : Filter.Tendsto (fun N : ℕ =>
      ∑ n ∈ Finset.range N, ∑ i ∈ Finset.range (n + 1), f i * g (n - i))
      Filter.atTop (nhds (∑' n, ∑ i ∈ Finset.range (n + 1), f i * g (n - i))) :=
    hcauchy_sum.hasSum.tendsto_sum_nat
  -- Show the difference between the square sum `S_N × S_N` and the triangle sum `T_{2N}` tends to `0`:
  have hdiff_zero : Filter.Tendsto (fun N : ℕ =>
      (∑ i ∈ Finset.range N, f i) * (∑ j ∈ Finset.range N, g j) -
      ∑ n ∈ Finset.range (2 * N), ∑ i ∈ Finset.range (n + 1), f i * g (n - i))
      Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hnorm_prod : Summable fun p : ℕ × ℕ => ‖f p.1‖ * ‖g p.2‖ :=
      hf.mul_of_nonneg hg (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    have hhas := hnorm_prod.hasSum
    change Filter.Tendsto (fun s : Finset (ℕ × ℕ) => ∑ p ∈ s, ‖f p.1‖ * ‖g p.2‖)
      Filter.atTop (nhds (∑' p : ℕ × ℕ, ‖f p.1‖ * ‖g p.2‖)) at hhas
    rw [Metric.tendsto_atTop] at hhas
    obtain ⟨S₀, hS₀⟩ := hhas (ε / 2) (half_pos hε)
    -- Pick `N₀` large enough so `S₀ ⊆ range N₀ ×ˢ range N₀`:
    let N₀ : ℕ := (S₀.sup (fun p => max p.1 p.2)) + 1
    refine ⟨N₀, fun N hN => ?_⟩
    rw [dist_zero_right]
    let Sq : Finset (ℕ × ℕ) := Finset.range N ×ˢ Finset.range N
    let Tri : Finset (ℕ × ℕ) := (Finset.range (2 * N)).biUnion fun n =>
      (Finset.range (n + 1)).image fun i => (i, n - i)
    have hSq_eq : (∑ i ∈ Finset.range N, f i) * (∑ j ∈ Finset.range N, g j) =
        ∑ p ∈ Sq, f p.1 * g p.2 := by
      rw [Finset.sum_mul, Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    have hTri_eq : (∑ n ∈ Finset.range (2 * N), ∑ i ∈ Finset.range (n + 1), f i * g (n - i)) =
        ∑ p ∈ Tri, f p.1 * g p.2 := by
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.sum_image]
        intro i _ j _ h; exact (Prod.mk.inj h).1
      · intro n1 _ n2 _ hne
        refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
        rcases Finset.mem_image.mp hp1 with ⟨i1, hi1, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨i2, hi2, heq⟩
        have h1 : i1 + (n1 - i1) = n1 := Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi1))
        have h2 : i2 + (n2 - i2) = n2 := Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi2))
        rcases Prod.mk.inj heq with ⟨rfl, hsub⟩
        omega
    have hSq_sub_Tri : Sq ⊆ Tri := by
      intro ⟨i, j⟩ hij
      rcases Finset.mem_product.mp hij with ⟨hi, hj⟩
      have hiN : i < N := Finset.mem_range.mp hi
      have hjN : j < N := Finset.mem_range.mp hj
      refine Finset.mem_biUnion.mpr ⟨i + j, Finset.mem_range.mpr (by omega), ?_⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), by simp⟩
    have hS₀_sub_Sq : S₀ ⊆ Sq := by
      intro p hp
      have hmax : max p.1 p.2 ≤ S₀.sup (fun q => max q.1 q.2) :=
        Finset.le_sup (f := fun q : ℕ × ℕ => max q.1 q.2) hp
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩
      · exact lt_of_le_of_lt (le_trans (le_max_left _ _) hmax) (by omega)
      · exact lt_of_le_of_lt (le_trans (le_max_right _ _) hmax) (by omega)
    rw [hSq_eq, hTri_eq, ← Finset.sum_sdiff hSq_sub_Tri]
    have hneg : (∑ p ∈ Sq, f p.1 * g p.2) -
        ((∑ p ∈ Tri \ Sq, f p.1 * g p.2) + ∑ p ∈ Sq, f p.1 * g p.2) =
        -(∑ p ∈ Tri \ Sq, f p.1 * g p.2) := by abel
    rw [hneg, norm_neg]
    have hbound : ‖∑ p ∈ Tri \ Sq, f p.1 * g p.2‖ ≤
        (∑ p ∈ Tri, ‖f p.1‖ * ‖g p.2‖) - ∑ p ∈ Sq, ‖f p.1‖ * ‖g p.2‖ := by
      rw [← Finset.sum_sdiff hSq_sub_Tri, add_sub_cancel_right]
      calc ‖∑ p ∈ Tri \ Sq, f p.1 * g p.2‖
          ≤ ∑ p ∈ Tri \ Sq, ‖f p.1 * g p.2‖ := norm_sum_le _ _
        _ ≤ ∑ p ∈ Tri \ Sq, ‖f p.1‖ * ‖g p.2‖ := Finset.sum_le_sum fun p _ => norm_mul_le _ _
    have hd1 := hS₀ Tri (le_trans hS₀_sub_Sq hSq_sub_Tri)
    have hd2 := hS₀ Sq hS₀_sub_Sq
    rw [Real.dist_eq, abs_lt] at hd1 hd2
    linarith
  have hlim_tri2 : Filter.Tendsto (fun N : ℕ =>
      ∑ n ∈ Finset.range (2 * N), ∑ i ∈ Finset.range (n + 1), f i * g (n - i))
      Filter.atTop (nhds (∑' n, ∑ i ∈ Finset.range (n + 1), f i * g (n - i))) :=
    hlim_tri.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
  have hlim_diff := hlim_sq.sub hlim_tri2
  have h0eq : (∑' i, f i) * (∑' j, g j) - (∑' n, ∑ i ∈ Finset.range (n + 1), f i * g (n - i)) = 0 :=
    tendsto_nhds_unique hlim_diff hdiff_zero
  exact sub_eq_zero.mp h0eq

lemma invSqrtSeries_sq_mul {d : R} (hd : ‖d‖ < 1) :
    invSqrtSeries d * invSqrtSeries d * (1 - d) = 1 := by
  have hnorm : Summable fun k : ℕ => ‖(binomHalf k : ℂ) • d ^ k‖ := summable_norm_invSqrtSeries hd
  have hprod : invSqrtSeries d * invSqrtSeries d =
      ∑' n : ℕ, ∑ i ∈ Finset.range (n + 1),
        ((binomHalf i : ℂ) • d ^ i) * ((binomHalf (n - i) : ℂ) • d ^ (n - i)) :=
    banach_cauchy_product hnorm hnorm
  have hgeom : invSqrtSeries d * invSqrtSeries d = ∑' n : ℕ, d ^ n := by
    rw [hprod]
    refine tsum_congr fun n => ?_
    have h1 : (∑ i ∈ Finset.range (n + 1),
        ((binomHalf i : ℂ) • d ^ i) * ((binomHalf (n - i) : ℂ) • d ^ (n - i))) =
        (∑ i ∈ Finset.range (n + 1), ((binomHalf i * binomHalf (n - i) : ℝ) : ℂ)) • d ^ n := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [smul_mul_smul_comm, ← pow_add, Nat.add_sub_of_le hin, Complex.ofReal_mul]
    rw [h1]
    have hcoeff : (∑ i ∈ Finset.range (n + 1), ((binomHalf i * binomHalf (n - i) : ℝ) : ℂ)) = 1 := by
      have := binomHalf_cauchy_sum n
      exact_mod_cast this
    rw [hcoeff, one_smul]
  rw [hgeom, mul_sub, mul_one]
  have hsum_d : Summable fun n : ℕ => d ^ n :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg d) hd).mul_left _)
      (norm_pow_le_C d)
  have hshift : (∑' n : ℕ, d ^ n) * d = ∑' n : ℕ, d ^ (n + 1) := by
    have hmap := hsum_d.hasSum.map (AddMonoidHom.mulRight d) (continuous_id.mul continuous_const)
    change AddMonoidHom.mulRight d (∑' n : ℕ, d ^ n) = ∑' n : ℕ, d ^ (n + 1)
    rw [← hmap.tsum_eq]
    exact tsum_congr fun n => (pow_succ d n).symm
  rw [hshift, hsum_d.tsum_eq_zero_add, pow_zero]
  abel

lemma invSqrtSeries_comm {a d : R} (hd : ‖d‖ < 1) (hcomm : a * d = d * a) :
    a * invSqrtSeries d = invSqrtSeries d * a := by
  have hcomm_pow : ∀ k : ℕ, a * d ^ k = d ^ k * a := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, hcomm, ← mul_assoc]
  have hsum := summable_invSqrtSeries hd
  have hL := (hsum.hasSum.map (AddMonoidHom.mulLeft a) (continuous_const.mul continuous_id)).tsum_eq
  have hR := (hsum.hasSum.map (AddMonoidHom.mulRight a) (continuous_id.mul continuous_const)).tsum_eq
  unfold invSqrtSeries
  change AddMonoidHom.mulLeft a (∑' k, (binomHalf k : ℂ) • d ^ k) =
    AddMonoidHom.mulRight a (∑' k, (binomHalf k : ℂ) • d ^ k)
  rw [← hL, ← hR]
  refine tsum_congr fun k => ?_
  change a * ((binomHalf k : ℂ) • d ^ k) = ((binomHalf k : ℂ) • d ^ k) * a
  rw [mul_smul_comm, smul_mul_assoc, hcomm_pow k]

lemma continuousOn_invSqrtSeries : ContinuousOn (invSqrtSeries (R := R)) {d : R | ‖d‖ < 1} := by
  intro d₀ hd₀
  have hd₀_lt : ‖d₀‖ < 1 := hd₀
  set r : ℝ := (‖d₀‖ + 1) / 2
  have hr_lt : r < 1 := by dsimp only [r]; linarith
  have hr_gt : ‖d₀‖ < r := by dsimp only [r]; linarith
  have hball_sub : Metric.ball d₀ (r - ‖d₀‖) ⊆ {d : R | ‖d‖ ≤ r} := by
    intro d hd
    rw [Metric.mem_ball, dist_eq_norm] at hd
    have htri : ‖d‖ ≤ ‖d - d₀‖ + ‖d₀‖ := by simpa using norm_add_le (d - d₀) d₀
    show ‖d‖ ≤ r
    linarith
  have hcont_ball : ContinuousOn (invSqrtSeries (R := R)) (Metric.ball d₀ (r - ‖d₀‖)) := by
    refine continuousOn_tsum (u := fun k : ℕ => max 1 ‖(1 : R)‖ * r ^ k) (fun k => ?_)
      ((summable_geometric_of_lt_one (by linarith [norm_nonneg d₀]) hr_lt).mul_left _)
      (fun k d hd => ?_)
    · exact (continuous_const.smul (continuous_pow k)).continuousOn
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (binomHalf_pos k).le]
      have hdr : ‖d‖ ≤ r := hball_sub hd
      calc binomHalf k * ‖d ^ k‖
          ≤ 1 * ‖d ^ k‖ := mul_le_mul_of_nonneg_right (binomHalf_le_one k) (norm_nonneg _)
        _ = ‖d ^ k‖ := one_mul _
        _ ≤ max 1 ‖(1 : R)‖ * ‖d‖ ^ k := norm_pow_le_C d k
        _ ≤ max 1 ‖(1 : R)‖ * r ^ k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg d) hdr k) (by positivity)
  exact (hcont_ball.continuousAt (Metric.isOpen_ball.mem_nhds
    (Metric.mem_ball_self (sub_pos.mpr hr_gt)))).continuousWithinAt

/-- Canonical idempotent retraction `a ↦ (1/2) • (1 + (2a - 1) * (1 - 4(a - a²))^{-1/2})`
defined on any complex Banach algebra. -/
noncomputable def idemRetract (a : R) : R :=
  ((1 / 2 : ℂ)) • (1 + ((2 : ℂ) • a - 1) * invSqrtSeries ((4 : ℂ) • (a - a * a)))

lemma idemRetract_sq {a : R} (ha : ‖a * a - a‖ < 1 / 4) :
    idemRetract a * idemRetract a = idemRetract a := by
  set d : R := (4 : ℂ) • (a - a * a)
  have hd : ‖d‖ < 1 := by
    dsimp only [d]
    rw [norm_smul, norm_sub_rev]
    have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [h4]; linarith
  set w : R := ((2 : ℂ) • a - 1) * invSqrtSeries d
  have hcomm : ((2 : ℂ) • a - 1) * d = d * ((2 : ℂ) • a - 1) := by
    dsimp only [d]
    rw [mul_smul_comm, smul_mul_assoc]
    congr 1
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_assoc, smul_sub]
    abel
  have hsq_lin : ((2 : ℂ) • a - 1) * ((2 : ℂ) • a - 1) = 1 - d := by
    dsimp only [d]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, smul_sub]
    have h22 : (2 : ℂ) * 2 = 4 := by norm_num
    have h2add : (2 : ℂ) • a + (2 : ℂ) • a = (4 : ℂ) • a := by
      rw [← add_smul]; norm_num
    rw [h22]
    calc (4 : ℂ) • (a * a) - (2 : ℂ) • a - ((2 : ℂ) • a - 1)
        = 1 + (4 : ℂ) • (a * a) - ((2 : ℂ) • a + (2 : ℂ) • a) := by abel
      _ = 1 + (4 : ℂ) • (a * a) - (4 : ℂ) • a := by rw [h2add]
      _ = 1 - ((4 : ℂ) • a - (4 : ℂ) • (a * a)) := by abel
  have hw2 : w * w = 1 := by
    calc w * w
        = ((2 : ℂ) • a - 1) * (invSqrtSeries d * ((2 : ℂ) • a - 1)) * invSqrtSeries d := by
          simp only [w, mul_assoc]
      _ = (((2 : ℂ) • a - 1) * ((2 : ℂ) • a - 1)) * (invSqrtSeries d * invSqrtSeries d) := by
          rw [← invSqrtSeries_comm hd hcomm]; simp only [mul_assoc]
      _ = (1 - d) * (invSqrtSeries d * invSqrtSeries d) := by rw [hsq_lin]
      _ = (invSqrtSeries d * invSqrtSeries d) * (1 - d) := by
          have hc1 : (1 - d) * invSqrtSeries d = invSqrtSeries d * (1 - d) :=
            invSqrtSeries_comm hd (by rw [sub_mul, mul_sub, one_mul, mul_one])
          rw [← mul_assoc, hc1, mul_assoc, hc1, ← mul_assoc]
      _ = 1 := invSqrtSeries_sq_mul hd
  dsimp only [idemRetract]
  change ((1 / 2 : ℂ) • (1 + w)) * ((1 / 2 : ℂ) • (1 + w)) = (1 / 2 : ℂ) • (1 + w)
  rw [smul_mul_smul_comm, add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hw2]
  have h12 : (1 / 2 : ℂ) * (1 / 2 : ℂ) = 1 / 4 := by norm_num
  rw [h12]
  have hsum : (1 : R) + w + (w + 1) = (2 : ℂ) • (1 + w) := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]; abel
  rw [hsum, smul_smul]
  norm_num

omit [CompleteSpace R] in
lemma idemRetract_of_idem {a : R} (ha : a * a = a) : idemRetract a = a := by
  dsimp only [idemRetract]
  have h0 : (4 : ℂ) • (a - a * a) = 0 := by rw [ha, sub_self, smul_zero]
  rw [h0]
  have hinv0 : invSqrtSeries (0 : R) = 1 := by
    unfold invSqrtSeries
    rw [tsum_eq_single 0]
    · simp [binomHalf]
    · intro k hk
      rw [zero_pow hk, smul_zero]
  rw [hinv0, mul_one]
  have hsimp : (1 : R) + ((2 : ℂ) • a - 1) = (2 : ℂ) • a := by abel
  rw [hsimp, smul_smul]
  norm_num

lemma continuousOn_idemRetract :
    ContinuousOn (idemRetract (R := R)) {a : R | ‖a * a - a‖ < 1 / 4} := by
  unfold idemRetract
  have hd_cont : Continuous (fun a : R => (4 : ℂ) • (a - a * a)) :=
    continuous_const.smul (continuous_id.sub (continuous_id.mul continuous_id))
  have hd_maps : Set.MapsTo (fun a : R => (4 : ℂ) • (a - a * a))
      {a : R | ‖a * a - a‖ < 1 / 4} {d : R | ‖d‖ < 1} := by
    intro a ha
    have ha' : ‖a * a - a‖ < 1 / 4 := ha
    show ‖(4 : ℂ) • (a - a * a)‖ < 1
    rw [norm_smul, norm_sub_rev]
    have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [h4]; linarith
  have hinv : ContinuousOn (fun a : R => invSqrtSeries ((4 : ℂ) • (a - a * a)))
      {a : R | ‖a * a - a‖ < 1 / 4} :=
    continuousOn_invSqrtSeries.comp hd_cont.continuousOn hd_maps
  have hlin : ContinuousOn (fun a : R => (2 : ℂ) • a - 1) {a : R | ‖a * a - a‖ < 1 / 4} :=
    ((continuous_const.smul continuous_id).sub continuous_const).continuousOn
  exact continuousOn_const.smul (continuousOn_const.add (hlin.mul hinv))

/-- Any continuous unital `ℂ`-algebra homomorphism intertwines `idemRetract`. -/
lemma map_idemRetract {S : Type*} [NormedRing S] [CompleteSpace S] [NormedAlgebra ℂ S]
    (φ : R →ₐ[ℂ] S) (hφ : Continuous φ) {a : R} (ha : ‖a * a - a‖ < 1 / 4) :
    φ (idemRetract a) = idemRetract (φ a) := by
  set d : R := (4 : ℂ) • (a - a * a)
  have hd : ‖d‖ < 1 := by
    dsimp only [d]; rw [norm_smul, norm_sub_rev]
    have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [h4]; linarith
  have hmap_inv : φ (invSqrtSeries d) = invSqrtSeries (φ d) := by
    have hhas := (summable_invSqrtSeries hd).hasSum
    have hmap := hhas.map φ.toAddMonoidHom hφ
    change φ.toAddMonoidHom (∑' k : ℕ, (binomHalf k : ℂ) • d ^ k) = _
    rw [← hmap.tsum_eq]
    refine tsum_congr fun k => ?_
    change φ ((binomHalf k : ℂ) • d ^ k) = (binomHalf k : ℂ) • (φ d) ^ k
    rw [map_smul, map_pow]
  dsimp only [idemRetract]
  rw [map_smul, map_add, map_one, map_mul, map_sub, map_smul, map_one]
  change (1 / 2 : ℂ) • (1 + ((2 : ℂ) • φ a - 1) * φ (invSqrtSeries d)) = _
  rw [hmap_inv]
  have hφd : φ d = (4 : ℂ) • (φ a - φ a * φ a) := by
    dsimp only [d]; simp [map_smul, map_sub, map_mul]
  rw [hφd]

end BanachIdemRetract

end MO149377

-- === KTheoryBase.lean ===
/-!
# Base Operator K-Theory Lemmas & Computation of `K_*(ℂ)`

Provides general helpers for `OMA.S_mo_149377.KGroup` and proves:
1. `subsingleton_kGroup_complex_one : Subsingleton (OMA.S_mo_149377.KGroup ℂ 1)`;
2. `kGroupComplexZeroEquivInt : OMA.S_mo_149377.KGroup ℂ 0 ≃+ ℤ`.
-/

namespace MO149377

universe u

open OMA.S_mo_149377
open scoped BigOperators Matrix

section KGroupHelpers

variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- Canonical class of an admissible matrix in `KGroup A degree`. -/
noncomputable def kClass {degree : Fin 2} {n : ℕ} (x : KMatrix A degree n) :
    KGroup A degree :=
  QuotientAddGroup.mk (FreeAbelianGroup.of ⟨n, x⟩)

lemma kClass_eq_of_path {degree : Fin 2} {n : ℕ} {x y : KMatrix A degree n} (p : Path x y) :
    kClass x = kClass y := by
  unfold kClass
  rw [QuotientAddGroup.eq]
  have hmem : FreeAbelianGroup.of (⟨n, x⟩ : KGenerator A degree) -
      FreeAbelianGroup.of ⟨n, y⟩ ∈ AddSubgroup.closure {r | KRelation A degree r} :=
    AddSubgroup.subset_closure (KRelation.homotopy x y p)
  have hneg := AddSubgroup.neg_mem _ hmem
  simpa [sub_eq_add_neg, add_comm] using hneg

lemma kClass_blockSum {degree : Fin 2} {m n : ℕ}
    (x : KMatrix A degree m) (y : KMatrix A degree n) (z : KMatrix A degree (m + n))
    (h : z.val = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks x.val 0 0 y.val)) :
    kClass z = kClass x + kClass y := by
  unfold kClass
  rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq]
  have hmem : FreeAbelianGroup.of (⟨m + n, z⟩ : KGenerator A degree) -
      FreeAbelianGroup.of ⟨m, x⟩ - FreeAbelianGroup.of ⟨n, y⟩ ∈
        AddSubgroup.closure {r | KRelation A degree r} :=
    AddSubgroup.subset_closure (KRelation.blockSum x y z h)
  have hneg := AddSubgroup.neg_mem _ hmem
  have heq : -(FreeAbelianGroup.of (⟨m + n, z⟩ : KGenerator A degree)) +
      (FreeAbelianGroup.of ⟨m, x⟩ + FreeAbelianGroup.of ⟨n, y⟩) =
      -(FreeAbelianGroup.of (⟨m + n, z⟩ : KGenerator A degree) -
        FreeAbelianGroup.of ⟨m, x⟩ - FreeAbelianGroup.of ⟨n, y⟩) := by abel
  rw [heq]
  exact hneg

lemma kClass_scalar {degree : Fin 2} {n : ℕ} (x : KMatrix A degree n)
    (s : Matrix (Fin n) (Fin n) ℂ) (hs : Admissible degree s)
    (h : x.val = s.map (algebraMap ℂ (Unitization ℂ A))) :
    kClass x = 0 := by
  unfold kClass
  rw [QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.subset_closure (KRelation.scalar x s hs h)

/-- Universal property of `KGroup A degree`. -/
noncomputable def kGroupLift {degree : Fin 2} {G : Type*} [AddCommGroup G]
    (f : KGenerator A degree → G)
    (hhom : ∀ {n : ℕ} (x y : KMatrix A degree n), Path x y → f ⟨n, x⟩ = f ⟨n, y⟩)
    (hblk : ∀ {m n : ℕ} (x : KMatrix A degree m) (y : KMatrix A degree n)
      (z : KMatrix A degree (m + n)),
      z.val = Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks x.val 0 0 y.val) →
      f ⟨m + n, z⟩ = f ⟨m, x⟩ + f ⟨n, y⟩)
    (hscal : ∀ {n : ℕ} (x : KMatrix A degree n) (s : Matrix (Fin n) (Fin n) ℂ),
      Admissible degree s → x.val = s.map (algebraMap ℂ (Unitization ℂ A)) → f ⟨n, x⟩ = 0) :
    KGroup A degree →+ G :=
  QuotientAddGroup.lift (AddSubgroup.closure {r | KRelation A degree r})
    (FreeAbelianGroup.lift f) (by
      intro r hr
      refine AddSubgroup.closure_induction ?_ (by simp)
        (fun a b _ _ ha hb => by
          rw [AddMonoidHom.mem_ker] at ha hb ⊢
          rw [map_add, ha, hb, add_zero])
        (fun a _ ha => by
          rw [AddMonoidHom.mem_ker] at ha ⊢
          rw [map_neg, ha, neg_zero]) hr
      intro x hx
      rw [AddMonoidHom.mem_ker]
      cases hx with
      | homotopy x y p =>
        simp [sub_eq_zero.mpr (hhom x y p)]
      | blockSum x y z h =>
        simp [hblk x y z h]
      | scalar x s hs h =>
        simp [hscal x s hs h])

lemma kGroupLift_kClass {degree : Fin 2} {G : Type*} [AddCommGroup G]
    (f : KGenerator A degree → G)
    (hhom : ∀ {n : ℕ} (x y : KMatrix A degree n), Path x y → f ⟨n, x⟩ = f ⟨n, y⟩)
    (hblk : ∀ {m n : ℕ} (x : KMatrix A degree m) (y : KMatrix A degree n)
      (z : KMatrix A degree (m + n)),
      z.val = Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks x.val 0 0 y.val) →
      f ⟨m + n, z⟩ = f ⟨m, x⟩ + f ⟨n, y⟩)
    (hscal : ∀ {n : ℕ} (x : KMatrix A degree n) (s : Matrix (Fin n) (Fin n) ℂ),
      Admissible degree s → x.val = s.map (algebraMap ℂ (Unitization ℂ A)) → f ⟨n, x⟩ = 0)
    {n : ℕ} (x : KMatrix A degree n) :
    kGroupLift f hhom hblk hscal (kClass x) = f ⟨n, x⟩ := by
  simp [kGroupLift, kClass]

/-- Induction principle on `KGroup A degree`: two homomorphisms agreeing on all `kClass x` are equal. -/
lemma kGroup_eq_of_kClass {degree : Fin 2} {G : Type*} [AddCommGroup G]
    (φ₁ φ₂ : KGroup A degree →+ G)
    (h : ∀ {n : ℕ} (x : KMatrix A degree n), φ₁ (kClass x) = φ₂ (kClass x)) :
    φ₁ = φ₂ := by
  refine AddMonoidHom.ext fun g => ?_
  refine QuotientAddGroup.induction_on g fun y => ?_
  refine FreeAbelianGroup.induction_on y (by simp) (fun ⟨n, x⟩ => h x)
    (fun ⟨n, x⟩ _ => by
      rw [QuotientAddGroup.mk_neg, map_neg, map_neg]
      exact congrArg Neg.neg (h x))
    (fun a b ha hb => by
      rw [QuotientAddGroup.mk_add, map_add, map_add, ha, hb])

lemma reindex_mul_reindex {α β R : Type*} [Fintype α] [Fintype β] [Ring R]
    (e : α ≃ β) (M N : Matrix α α R) :
    Matrix.reindex e e M * Matrix.reindex e e N = Matrix.reindex e e (M * N) := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact e.symm.sum_comp (fun k => M (e.symm i) k * N k (e.symm j))

lemma blockSum_admissible {degree : Fin 2} {m n : ℕ}
    (x : KMatrix A degree m) (y : KMatrix A degree n) :
    Admissible degree (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks x.val 0 0 y.val)) := by
  fin_cases degree
  · change (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks x.val 0 0 y.val)) *
        (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks x.val 0 0 y.val)) = _
    have hx : x.val * x.val = x.val := x.2
    have hy : y.val * y.val = y.val := y.2
    rw [reindex_mul_reindex, Matrix.fromBlocks_multiply]
    simp [hx, hy]
  · change IsUnit (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks x.val 0 0 y.val))
    have hx : IsUnit x.val := x.2
    have hy : IsUnit y.val := y.2
    rcases hx with ⟨ux, hux⟩
    rcases hy with ⟨uy, huy⟩
    let u : Matrix (Fin (m + n)) (Fin (m + n)) (Unitization ℂ A) :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (ux.val) 0 0 (uy.val))
    let v : Matrix (Fin (m + n)) (Fin (m + n)) (Unitization ℂ A) :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (ux.inv) 0 0 (uy.inv))
    have huv : u * v = 1 := by
      dsimp only [u, v]
      rw [reindex_mul_reindex, Matrix.fromBlocks_multiply]
      simp
    have hvu : v * u = 1 := by
      dsimp only [u, v]
      rw [reindex_mul_reindex, Matrix.fromBlocks_multiply]
      simp
    have hu : u = Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks x.val 0 0 y.val) := by
      dsimp only [u]; rw [hux, huy]
    rw [← hu]
    exact ⟨⟨u, v, huv, hvu⟩, rfl⟩

lemma matrix_map_isUnit {R S : Type*} [Ring R] [Ring S] {n : ℕ}
    (φ : R →+* S) {M : Matrix (Fin n) (Fin n) R} (hM : IsUnit M) :
    IsUnit (M.map φ) := by
  rcases hM with ⟨u, rfl⟩
  refine ⟨⟨u.val.map φ, u.inv.map φ, ?_, ?_⟩, rfl⟩
  · rw [← Matrix.map_mul, u.val_inv, Matrix.map_one _ (map_zero φ) (map_one φ)]
  · rw [← Matrix.map_mul, u.inv_val, Matrix.map_one _ (map_zero φ) (map_one φ)]

lemma matrix_map_idem {R S : Type*} [Ring R] [Ring S] {n : ℕ}
    (φ : R →+* S) {M : Matrix (Fin n) (Fin n) R} (hM : M * M = M) :
    M.map φ * M.map φ = M.map φ := by
  rw [← Matrix.map_mul, hM]

/-- Integer rank of a complex idempotent matrix `E`, equal to `E.trace`. -/
noncomputable def idemRank {m : ℕ} (E : Matrix (Fin m) (Fin m) ℂ) (hE : E * E = E) : ℕ :=
  Classical.choose (idem_trace_eq_nat E hE)

lemma idemRank_spec {m : ℕ} (E : Matrix (Fin m) (Fin m) ℂ) (hE : E * E = E) :
    E.trace = (idemRank E hE : ℂ) :=
  Classical.choose_spec (idem_trace_eq_nat E hE)

lemma idemRank_eq_of_trace_eq {m₁ m₂ : ℕ}
    {E₁ : Matrix (Fin m₁) (Fin m₁) ℂ} (hE₁ : E₁ * E₁ = E₁)
    {E₂ : Matrix (Fin m₂) (Fin m₂) ℂ} (hE₂ : E₂ * E₂ = E₂)
    (htr : E₁.trace = E₂.trace) :
    idemRank E₁ hE₁ = idemRank E₂ hE₂ := by
  rw [idemRank_spec E₁ hE₁, idemRank_spec E₂ hE₂] at htr
  exact_mod_cast htr

end KGroupHelpers

section KTheoryComplex

/-- Augmentation `Unitization ℂ ℂ →ₐ[ℂ] ℂ`, sending `(a, b) ↦ a`. -/
noncomputable def uC_fst : Unitization ℂ ℂ →ₐ[ℂ] ℂ :=
  Unitization.fstHom ℂ ℂ

/-- Sum character `Unitization ℂ ℂ →ₐ[ℂ] ℂ`, sending `(a, b) ↦ a + b`. -/
noncomputable def uC_sum : Unitization ℂ ℂ →ₐ[ℂ] ℂ :=
  Unitization.lift (NonUnitalAlgHom.id ℂ ℂ)

lemma continuous_uC_fst : Continuous uC_fst := Unitization.continuous_fst

lemma continuous_uC_sum : Continuous uC_sum := by
  have heq : (uC_sum : Unitization ℂ ℂ → ℂ) = fun x => x.toProd.1 + x.toProd.2 := by
    funext x
    refine Unitization.ind (fun r a => ?_) x
    simp [uC_sum, Unitization.lift_apply]
  rw [heq]
  exact Unitization.continuous_fst.add Unitization.continuous_snd

/-- Inverse algebra homomorphism `ℂ × ℂ →+* Unitization ℂ ℂ`, sending `(a, b) ↦ inl a + inr (b - a)`. -/
noncomputable def uC_mk : ℂ × ℂ →+* Unitization ℂ ℂ where
  toFun p := Unitization.inl p.1 + Unitization.inr (p.2 - p.1)
  map_one' := by
    show Unitization.inl (1 : ℂ) + Unitization.inr ((1 : ℂ) - 1) = 1
    rw [sub_self, Unitization.inr_zero, add_zero, Unitization.inl_one]
  map_mul' p q := by
    show Unitization.inl (p.1 * q.1) + Unitization.inr (p.2 * q.2 - p.1 * q.1) =
      (Unitization.inl p.1 + Unitization.inr (p.2 - p.1)) *
      (Unitization.inl q.1 + Unitization.inr (q.2 - q.1))
    rw [add_mul, mul_add, mul_add, ← Unitization.inl_mul, ← Unitization.inr_mul,
      Unitization.inl_mul_inr, Unitization.inr_mul_inl, smul_eq_mul, smul_eq_mul,
      add_assoc, ← Unitization.inr_add, ← Unitization.inr_add]
    congr 2
    ring
  map_zero' := by
    show Unitization.inl (0 : ℂ) + Unitization.inr ((0 : ℂ) - 0) = 0
    rw [sub_self, Unitization.inr_zero, Unitization.inl_zero, add_zero]
  map_add' p q := by
    show Unitization.inl (p.1 + q.1) + Unitization.inr (p.2 + q.2 - (p.1 + q.1)) =
      (Unitization.inl p.1 + Unitization.inr (p.2 - p.1)) +
      (Unitization.inl q.1 + Unitization.inr (q.2 - q.1))
    rw [Unitization.inl_add,
      show p.2 + q.2 - (p.1 + q.1) = (p.2 - p.1) + (q.2 - q.1) by ring,
      Unitization.inr_add]
    abel

lemma continuous_uC_mk : Continuous uC_mk := by
  have h1 : Continuous fun p : ℂ × ℂ => Unitization.inl (A := ℂ) p.1 := by
    have heq : (fun p : ℂ × ℂ => Unitization.inl (A := ℂ) p.1) =
        fun p : ℂ × ℂ => p.1 • (1 : Unitization ℂ ℂ) := by
      funext p
      rw [← Algebra.algebraMap_eq_smul_one]
      rfl
    rw [heq]
    exact continuous_fst.smul continuous_const
  have h2 : Continuous fun p : ℂ × ℂ => Unitization.inr (R := ℂ) (p.2 - p.1) :=
    Unitization.continuous_inr.comp (continuous_snd.sub continuous_fst)
  exact h1.add h2

lemma uC_mk_fst_sum (x : Unitization ℂ ℂ) : uC_mk (uC_fst x, uC_sum x) = x := by
  refine Unitization.ind (fun r a => ?_) x
  show Unitization.inl (uC_fst (Unitization.inl r + Unitization.inr a)) +
    Unitization.inr (uC_sum (Unitization.inl r + Unitization.inr a) -
      uC_fst (Unitization.inl r + Unitization.inr a)) = Unitization.inl r + Unitization.inr a
  have h1 : uC_fst (Unitization.inl r + Unitization.inr a) = r := by
    simp [uC_fst]
  have h2 : uC_sum (Unitization.inl r + Unitization.inr a) = r + a := by
    simp [uC_sum, Unitization.lift_apply]
  rw [h1, h2, add_sub_cancel_left]

lemma uC_fst_mk (a b : ℂ) : uC_fst (uC_mk (a, b)) = a := by
  set c : ℂ := b - a
  show Unitization.fstHom ℂ ℂ (Unitization.inl a + Unitization.inr c) = a
  simp

lemma uC_sum_mk (a b : ℂ) : uC_sum (uC_mk (a, b)) = b := by
  set c : ℂ := b - a
  show uC_sum (Unitization.inl a + Unitization.inr c) = b
  simp [uC_sum, Unitization.lift_apply]
  dsimp only [c]; ring

lemma uC_mk_diag (a : ℂ) : uC_mk (a, a) = algebraMap ℂ (Unitization ℂ ℂ) a := by
  show Unitization.inl a + Unitization.inr (a - a) = algebraMap ℂ (Unitization ℂ ℂ) a
  rw [sub_self, Unitization.inr_zero, add_zero]
  rfl

/-- `K_1(ℂ) = 0`. -/
theorem subsingleton_kGroup_complex_one : Subsingleton (KGroup ℂ 1) := by
  have hall : ∀ g : KGroup ℂ 1, g = 0 := by
    have heq : (AddMonoidHom.id (KGroup ℂ 1)) = (0 : KGroup ℂ 1 →+ KGroup ℂ 1) := by
      refine kGroup_eq_of_kClass _ _ fun {m} x => ?_
      change kClass x = 0
      have hx : IsUnit x.val := x.2
      let S : Matrix (Fin m) (Fin m) ℂ := x.val.map uC_fst
      let T : Matrix (Fin m) (Fin m) ℂ := x.val.map uC_sum
      have hS : IsUnit S := matrix_map_isUnit uC_fst.toRingHom hx
      have hT : IsUnit T := matrix_map_isUnit uC_sum.toRingHom hx
      obtain ⟨γS⟩ := gl_path_to_one S hS
      obtain ⟨γT⟩ := gl_path_to_one T hT
      let liftMat : Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ →
          Matrix (Fin m) (Fin m) (Unitization ℂ ℂ) :=
        fun A B => Matrix.of fun i j => uC_mk (A i j, B i j)
      have hlift_mul : ∀ (A₁ A₂ B₁ B₂ : Matrix (Fin m) (Fin m) ℂ),
          liftMat A₁ B₁ * liftMat A₂ B₂ = liftMat (A₁ * A₂) (B₁ * B₂) := by
        intro A₁ A₂ B₁ B₂
        refine Matrix.ext fun i j => ?_
        simp only [liftMat, Matrix.mul_apply, Matrix.of_apply]
        have hpair : ∀ k, uC_mk (A₁ i k, B₁ i k) * uC_mk (A₂ k j, B₂ k j) =
            uC_mk (A₁ i k * A₂ k j, B₁ i k * B₂ k j) :=
          fun k => (map_mul uC_mk _ _).symm
        simp_rw [hpair, ← map_sum]
        congr 1
        exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
      have hlift_one : liftMat 1 1 = 1 := by
        refine Matrix.ext fun i j => ?_
        simp only [liftMat, Matrix.of_apply, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]; exact map_one uC_mk
        · simp only [if_neg hij]; exact map_zero uC_mk
      have hlift_unit : ∀ (A B : Matrix (Fin m) (Fin m) ℂ), IsUnit A → IsUnit B →
          IsUnit (liftMat A B) := by
        rintro A B ⟨uA, rfl⟩ ⟨uB, rfl⟩
        refine ⟨⟨liftMat uA.val uB.val, liftMat uA.inv uB.inv, ?_, ?_⟩, rfl⟩
        · rw [hlift_mul, uA.val_inv, uB.val_inv, hlift_one]
        · rw [hlift_mul, uA.inv_val, uB.inv_val, hlift_one]
      let x1 : KMatrix ℂ 1 m := ⟨(1 : Matrix (Fin m) (Fin m) ℂ).map (algebraMap ℂ (Unitization ℂ ℂ)),
        matrix_map_isUnit (algebraMap ℂ (Unitization ℂ ℂ)) isUnit_one⟩
      have hγS_val : Continuous (fun t : unitInterval => (γS t).1) :=
        continuous_subtype_val.comp γS.continuous
      have hγT_val : Continuous (fun t : unitInterval => (γT t).1) :=
        continuous_subtype_val.comp γT.continuous
      have hp : Path x x1 :=
        { toFun := fun t => ⟨liftMat (γS t).1 (γT t).1, hlift_unit _ _ (γS t).2 (γT t).2⟩
          continuous_toFun := by
            refine Continuous.subtype_mk ?_ _
            refine continuous_pi fun i => continuous_pi fun j => ?_
            exact continuous_uC_mk.comp
              (((continuous_apply j).comp ((continuous_apply i).comp hγS_val)).prodMk
              ((continuous_apply j).comp ((continuous_apply i).comp hγT_val)))
          source' := by
            apply Subtype.ext; refine Matrix.ext fun i j => ?_
            simp [liftMat, S, T, uC_mk_fst_sum]
          target' := by
            apply Subtype.ext; refine Matrix.ext fun i j => ?_
            simp [liftMat, x1, uC_mk_diag] }
      rw [kClass_eq_of_path hp]
      exact kClass_scalar x1 1 isUnit_one rfl
    intro g
    exact congrArg (fun f : KGroup ℂ 1 →+ KGroup ℂ 1 => f g) heq
  exact ⟨fun a b => by rw [hall a, hall b]⟩

/-- Generator `[1, inr 1]` of `K_0(ℂ)`. -/
noncomputable def genC1 : KMatrix ℂ 0 1 :=
  ⟨Matrix.of fun _ _ => Unitization.inr (1 : ℂ), by
    change Matrix.of (fun _ _ : Fin 1 => Unitization.inr (R := ℂ) (1 : ℂ)) * _ = _
    refine Matrix.ext fun i j => ?_
    simp [Matrix.mul_apply, ← Unitization.inr_mul]⟩

/-- Opposite generator `[1, inl 1 - inr 1]` representing `-genC1` in `K_0(ℂ)`. -/
noncomputable def genC1Neg : KMatrix ℂ 0 1 :=
  ⟨Matrix.of fun _ _ => uC_mk (1, 0), by
    change Matrix.of (fun _ _ : Fin 1 => uC_mk (1, 0)) * _ = _
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.of_apply]
    rw [← map_mul]
    simp⟩

lemma kClass_genC1Neg : kClass genC1Neg = -kClass genC1 := by
  rw [eq_neg_iff_add_eq_zero]
  let z0 : KMatrix ℂ 0 (1 + 1) :=
    ⟨Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks genC1Neg.val 0 0 genC1.val),
      blockSum_admissible genC1Neg genC1⟩
  have hblk : kClass z0 = kClass genC1Neg + kClass genC1 :=
    kClass_blockSum genC1Neg genC1 z0 rfl
  rw [← hblk]
  let S : Matrix (Fin 2) (Fin 2) ℂ := z0.val.map uC_fst
  let T : Matrix (Fin 2) (Fin 2) ℂ := z0.val.map uC_sum
  have hfin0 : finSumFinEquiv.symm (0 : Fin (1 + 1)) = Sum.inl 0 := by decide
  have hfin1 : finSumFinEquiv.symm (1 : Fin (1 + 1)) = Sum.inr 0 := by decide
  have hfst_inr1 : uC_fst (Unitization.inr (1 : ℂ)) = 0 := by simp [uC_fst]
  have hsum_inr1 : uC_sum (Unitization.inr (1 : ℂ)) = 1 := by simp [uC_sum, Unitization.lift_apply]
  have hS_eq : S = diagIdem 2 1 := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [S, z0, genC1Neg, genC1, diagIdem, hfin0, hfin1, uC_fst_mk, hfst_inr1]
  have hT_idem : T * T = T := matrix_map_idem uC_sum.toRingHom z0.2
  have hT_tr : T.trace = (1 : ℂ) := by
    have : T = Matrix.diagonal (fun i : Fin 2 => if i = 1 then (1 : ℂ) else 0) := by
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;>
        simp [T, z0, genC1Neg, genC1, hfin0, hfin1, uC_sum_mk, hsum_inr1]
    rw [this, Matrix.trace_diagonal]
    simp
  obtain ⟨r, hr, ⟨γT⟩, htr⟩ := idem_path_to_diag T hT_idem
  have hr1 : r = 1 := by
    rw [hT_tr] at htr; exact_mod_cast htr.symm
  subst hr1
  let liftMat : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ →
      Matrix (Fin 2) (Fin 2) (Unitization ℂ ℂ) :=
    fun A B => Matrix.of fun i j => uC_mk (A i j, B i j)
  have hlift_idem : ∀ (A B : Matrix (Fin 2) (Fin 2) ℂ), A * A = A → B * B = B →
      liftMat A B * liftMat A B = liftMat A B := by
    intro A B hA hB
    refine Matrix.ext fun i j => ?_
    simp only [liftMat, Matrix.mul_apply, Matrix.of_apply]
    have hpair : ∀ k, uC_mk (A i k, B i k) * uC_mk (A k j, B k j) =
        uC_mk (A i k * A k j, B i k * B k j) := fun k => (map_mul uC_mk _ _).symm
    simp_rw [hpair, ← map_sum]
    have h1 : (∑ k, (A i k * A k j, B i k * B k j)) = ((A * A) i j, (B * B) i j) :=
      Prod.ext (by simp [Matrix.mul_apply]) (by simp [Matrix.mul_apply])
    rw [h1, hA, hB]
  let z1 : KMatrix ℂ 0 (1 + 1) :=
    ⟨(diagIdem 2 1).map (algebraMap ℂ (Unitization ℂ ℂ)),
      matrix_map_idem (algebraMap ℂ (Unitization ℂ ℂ)) (diagIdem_sq 2 1)⟩
  have hγT_val : Continuous (fun t : unitInterval => (γT t).1) :=
    continuous_subtype_val.comp γT.continuous
  have hp : Path z0 z1 :=
    { toFun := fun t => ⟨liftMat (diagIdem 2 1) (γT t).1,
        hlift_idem _ _ (diagIdem_sq 2 1) (γT t).2⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        refine continuous_pi fun i => continuous_pi fun j => ?_
        exact continuous_uC_mk.comp (continuous_const.prodMk
          ((continuous_apply j).comp ((continuous_apply i).comp hγT_val)))
      source' := by
        apply Subtype.ext; refine Matrix.ext fun i j => ?_
        simp [liftMat, ← hS_eq, S, T, uC_mk_fst_sum]
      target' := by
        apply Subtype.ext; refine Matrix.ext fun i j => ?_
        simp [liftMat, z1, uC_mk_diag] }
  rw [kClass_eq_of_path hp]
  exact kClass_scalar z1 (diagIdem 2 1) (diagIdem_sq 2 1) rfl

/-- Diagonal pair idempotent in `KMatrix ℂ 0 m` with `uC_fst = diagIdem m r₁` and `uC_sum = diagIdem m r₂`. -/
noncomputable def diagPairC (m r₁ r₂ : ℕ) : KMatrix ℂ 0 m :=
  ⟨Matrix.of fun i j => uC_mk (diagIdem m r₁ i j, diagIdem m r₂ i j), by
    change Matrix.of (fun i j => uC_mk (diagIdem m r₁ i j, diagIdem m r₂ i j)) * _ = _
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.mul_apply, Matrix.of_apply]
    have hpair : ∀ k, uC_mk (diagIdem m r₁ i k, diagIdem m r₂ i k) *
        uC_mk (diagIdem m r₁ k j, diagIdem m r₂ k j) =
        uC_mk (diagIdem m r₁ i k * diagIdem m r₁ k j, diagIdem m r₂ i k * diagIdem m r₂ k j) :=
      fun k => (map_mul uC_mk _ _).symm
    simp_rw [hpair, ← map_sum]
    have h1 : (∑ k, (diagIdem m r₁ i k * diagIdem m r₁ k j, diagIdem m r₂ i k * diagIdem m r₂ k j)) =
        ((diagIdem m r₁ * diagIdem m r₁) i j, (diagIdem m r₂ * diagIdem m r₂) i j) :=
      Prod.ext (by simp [Prod.fst_sum, Matrix.mul_apply]) (by simp [Prod.snd_sum, Matrix.mul_apply])
    rw [h1, diagIdem_sq, diagIdem_sq]⟩

lemma kClass_diagPairC : ∀ (m r₁ r₂ : ℕ), r₁ ≤ m → r₂ ≤ m →
    kClass (diagPairC m r₁ r₂) = ((r₂ : ℤ) - (r₁ : ℤ)) • kClass genC1
  | 0, r₁, r₂, hr₁, hr₂ => by
    have h1 : r₁ = 0 := Nat.eq_zero_of_le_zero hr₁
    have h2 : r₂ = 0 := Nat.eq_zero_of_le_zero hr₂
    subst h1; subst h2
    simp only [Nat.cast_zero, sub_self, zero_zsmul]
    exact kClass_scalar (diagPairC 0 0 0) 0 (Matrix.ext fun i => i.elim0) (Matrix.ext fun i => i.elim0)
  | m + 1, r₁, r₂, hr₁, hr₂ => by
    let r₁' := min r₁ m
    let r₂' := min r₂ m
    let c₁ : ℂ := if m < r₁ then 1 else 0
    let c₂ : ℂ := if m < r₂ then 1 else 0
    let tail : KMatrix ℂ 0 1 := ⟨Matrix.of fun _ _ => uC_mk (c₁, c₂), by
      change Matrix.of (fun _ _ : Fin 1 => uC_mk (c₁, c₂)) * _ = _
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.of_apply, ← map_mul]
      congr 1; exact Prod.ext (by dsimp only [c₁]; split_ifs <;> simp)
        (by dsimp only [c₂]; split_ifs <;> simp)⟩
    have hblk_eq : (diagPairC (m + 1) r₁ r₂).val =
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (diagPairC m r₁' r₂').val 0 0 tail.val) := by
      refine Matrix.ext fun i j => ?_
      simp only [diagPairC, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
      · have hfi : finSumFinEquiv.symm i = Sum.inl ⟨i.1, hi⟩ := by
          apply finSumFinEquiv.injective; simp
        have hfj : finSumFinEquiv.symm j = Sum.inl ⟨j.1, hj⟩ := by
          apply finSumFinEquiv.injective; simp
        rw [hfi, hfj, Matrix.fromBlocks_apply₁₁]
        simp only [Matrix.of_apply, diagIdem]
        by_cases hij : i = j
        · subst hij
          have h1 : (i.1 < r₁) ↔ (i.1 < r₁') := by dsimp only [r₁']; omega
          have h2 : (i.1 < r₂) ↔ (i.1 < r₂') := by dsimp only [r₂']; omega
          simp [Matrix.diagonal_apply_eq, h1, h2]
        · have hij' : (⟨i.1, hi⟩ : Fin m) ≠ ⟨j.1, hj⟩ :=
            fun h => hij (Fin.ext (congrArg (fun x : Fin m => x.1) h))
          simp [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij']
      · have hfi : finSumFinEquiv.symm i = Sum.inl ⟨i.1, hi⟩ := by
          apply finSumFinEquiv.injective; simp
        have hj_eq : j.1 = m := by omega
        have hfj : finSumFinEquiv.symm j = Sum.inr 0 := by
          apply finSumFinEquiv.injective; simp [Fin.ext_iff, hj_eq]
        have hij : i ≠ j := fun h => by subst h; omega
        rw [hfi, hfj, Matrix.fromBlocks_apply₁₂]
        simp only [diagIdem, Matrix.diagonal_apply_ne _ hij, Matrix.zero_apply]
        exact map_zero uC_mk
      · have hi_eq : i.1 = m := by omega
        have hfi : finSumFinEquiv.symm i = Sum.inr 0 := by
          apply finSumFinEquiv.injective; simp [Fin.ext_iff, hi_eq]
        have hfj : finSumFinEquiv.symm j = Sum.inl ⟨j.1, hj⟩ := by
          apply finSumFinEquiv.injective; simp
        have hij : i ≠ j := fun h => by subst h; omega
        rw [hfi, hfj, Matrix.fromBlocks_apply₂₁]
        simp only [diagIdem, Matrix.diagonal_apply_ne _ hij, Matrix.zero_apply]
        exact map_zero uC_mk
      · have hi_eq : i.1 = m := by omega
        have hj_eq : j.1 = m := by omega
        have hfi : finSumFinEquiv.symm i = Sum.inr 0 := by
          apply finSumFinEquiv.injective; simp [Fin.ext_iff, hi_eq]
        have hfj : finSumFinEquiv.symm j = Sum.inr 0 := by
          apply finSumFinEquiv.injective; simp [Fin.ext_iff, hj_eq]
        have hij : i = j := Fin.ext (by omega)
        subst hij
        rw [hfi, Matrix.fromBlocks_apply₂₂]
        simp [diagIdem, tail, c₁, c₂, hi_eq]
    rw [kClass_blockSum (diagPairC m r₁' r₂') tail (diagPairC (m + 1) r₁ r₂) hblk_eq]
    rw [kClass_diagPairC m r₁' r₂' (min_le_right _ _) (min_le_right _ _)]
    have htail : kClass tail = ((if m < r₂ then (1 : ℤ) else 0) - (if m < r₁ then (1 : ℤ) else 0)) •
        kClass genC1 := by
      by_cases h1 : m < r₁ <;> by_cases h2 : m < r₂
      · simp only [h1, h2, ↓reduceIte, sub_self, zero_zsmul]
        exact kClass_scalar tail 1 (by change (1 : Matrix (Fin 1) (Fin 1) ℂ) * 1 = 1; simp)
          (Matrix.ext fun i j => by
            have hi0 : i = 0 := Subsingleton.elim i 0
            have hj0 : j = 0 := Subsingleton.elim j 0
            subst hi0; subst hj0
            simp [tail, c₁, c₂, h1, h2, uC_mk_diag])
      · simp only [h1, h2, ↓reduceIte, zero_sub, neg_smul, one_zsmul]
        have heq : tail = genC1Neg := by
          apply Subtype.ext; refine Matrix.ext fun i j => ?_
          simp [tail, genC1Neg, c₁, c₂, h1, h2]
        rw [heq, kClass_genC1Neg]
      · simp only [h1, h2, ↓reduceIte, sub_zero, one_zsmul]
        have heq : tail = genC1 := by
          apply Subtype.ext; refine Matrix.ext fun i j => ?_
          simp only [tail, genC1, Matrix.of_apply, c₁, c₂, if_neg h1, if_pos h2]
          show Unitization.inl (0 : ℂ) + Unitization.inr ((1 : ℂ) - 0) = Unitization.inr (1 : ℂ)
          rw [Unitization.inl_zero, zero_add, sub_zero]
        rw [heq]
      · simp only [h1, h2, ↓reduceIte, sub_self, zero_zsmul]
        exact kClass_scalar tail 0 (by change (0 : Matrix (Fin 1) (Fin 1) ℂ) * 0 = 0; simp)
          (Matrix.ext fun i j => by
            simp only [tail, Matrix.of_apply, Matrix.map_apply, Matrix.zero_apply, c₁, c₂,
              if_neg h1, if_neg h2, map_zero]
            exact map_zero uC_mk)
    rw [htail, ← add_zsmul]
    congr 1
    dsimp only [r₁', r₂']
    by_cases h1 : m < r₁ <;> by_cases h2 : m < r₂ <;> simp [h1, h2] <;> omega

/-- Explicit isomorphism `K_0(ℂ) ≃+ ℤ`. -/
noncomputable def kGroupComplexZeroEquivInt : KGroup ℂ 0 ≃+ ℤ := by
  let psi : KGroup ℂ 0 →+ ℤ :=
    kGroupLift
      (fun g => (idemRank (g.2.val.map uC_sum) (matrix_map_idem uC_sum.toRingHom g.2.2) : ℤ) -
        (idemRank (g.2.val.map uC_fst) (matrix_map_idem uC_fst.toRingHom g.2.2) : ℤ))
      (by
        intro n x y p
        dsimp only
        have hp_val : Continuous (fun t : unitInterval => (p t).val) :=
          continuous_subtype_val.comp p.continuous
        let pSum : Path (⟨x.val.map uC_sum, matrix_map_idem uC_sum.toRingHom x.2⟩ :
            {M : Matrix (Fin n) (Fin n) ℂ // M * M = M})
            ⟨y.val.map uC_sum, matrix_map_idem uC_sum.toRingHom y.2⟩ :=
          { toFun := fun t => ⟨(p t).val.map uC_sum, matrix_map_idem uC_sum.toRingHom (p t).2⟩
            continuous_toFun := Continuous.subtype_mk
              (continuous_pi fun i => continuous_pi fun j =>
                continuous_uC_sum.comp ((continuous_apply j).comp ((continuous_apply i).comp hp_val))) _
            source' := by apply Subtype.ext; simp
            target' := by apply Subtype.ext; simp }
        let pFst : Path (⟨x.val.map uC_fst, matrix_map_idem uC_fst.toRingHom x.2⟩ :
            {M : Matrix (Fin n) (Fin n) ℂ // M * M = M})
            ⟨y.val.map uC_fst, matrix_map_idem uC_fst.toRingHom y.2⟩ :=
          { toFun := fun t => ⟨(p t).val.map uC_fst, matrix_map_idem uC_fst.toRingHom (p t).2⟩
            continuous_toFun := Continuous.subtype_mk
              (continuous_pi fun i => continuous_pi fun j =>
                continuous_uC_fst.comp ((continuous_apply j).comp ((continuous_apply i).comp hp_val))) _
            source' := by apply Subtype.ext; simp
            target' := by apply Subtype.ext; simp }
        have h1 : idemRank (x.val.map uC_sum) (matrix_map_idem uC_sum.toRingHom x.2) =
            idemRank (y.val.map uC_sum) (matrix_map_idem uC_sum.toRingHom y.2) :=
          idemRank_eq_of_trace_eq _ _ (path_idem_trace_eq pSum)
        have h2 : idemRank (x.val.map uC_fst) (matrix_map_idem uC_fst.toRingHom x.2) =
            idemRank (y.val.map uC_fst) (matrix_map_idem uC_fst.toRingHom y.2) :=
          idemRank_eq_of_trace_eq _ _ (path_idem_trace_eq pFst)
        rw [h1, h2])
      (by
        intro m n x y z h
        dsimp only
        have htr_map : ∀ (φ : Unitization ℂ ℂ →+* ℂ),
            (z.val.map φ).trace = (x.val.map φ).trace + (y.val.map φ).trace := by
          intro φ
          have hzφ : z.val.map φ = Matrix.reindex finSumFinEquiv finSumFinEquiv
              (Matrix.fromBlocks (x.val.map φ) 0 0 (y.val.map φ)) := by
            rw [h]
            refine Matrix.ext fun i j => ?_
            simp only [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
            cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp
          rw [hzφ]
          simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
          rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
          simp
        have h1 : (idemRank (z.val.map uC_sum) (matrix_map_idem uC_sum.toRingHom z.2) : ℂ) =
            (idemRank (x.val.map uC_sum) (matrix_map_idem uC_sum.toRingHom x.2) : ℂ) +
            (idemRank (y.val.map uC_sum) (matrix_map_idem uC_sum.toRingHom y.2) : ℂ) := by
          rw [← idemRank_spec, ← idemRank_spec, ← idemRank_spec]
          exact htr_map uC_sum.toRingHom
        have h2 : (idemRank (z.val.map uC_fst) (matrix_map_idem uC_fst.toRingHom z.2) : ℂ) =
            (idemRank (x.val.map uC_fst) (matrix_map_idem uC_fst.toRingHom x.2) : ℂ) +
            (idemRank (y.val.map uC_fst) (matrix_map_idem uC_fst.toRingHom y.2) : ℂ) := by
          rw [← idemRank_spec, ← idemRank_spec, ← idemRank_spec]
          exact htr_map uC_fst.toRingHom
        have h1N : idemRank (z.val.map uC_sum) (matrix_map_idem uC_sum.toRingHom z.2) =
            idemRank (x.val.map uC_sum) (matrix_map_idem uC_sum.toRingHom x.2) +
            idemRank (y.val.map uC_sum) (matrix_map_idem uC_sum.toRingHom y.2) := by
          exact_mod_cast h1
        have h2N : idemRank (z.val.map uC_fst) (matrix_map_idem uC_fst.toRingHom z.2) =
            idemRank (x.val.map uC_fst) (matrix_map_idem uC_fst.toRingHom x.2) +
            idemRank (y.val.map uC_fst) (matrix_map_idem uC_fst.toRingHom y.2) := by
          exact_mod_cast h2
        omega)
      (by
        intro n x s hs h
        dsimp only
        have h1 : x.val.map uC_sum = s := by
          refine Matrix.ext fun i j => ?_
          rw [h]; simp [uC_sum, Unitization.lift_apply]
        have h2 : x.val.map uC_fst = s := by
          refine Matrix.ext fun i j => ?_
          rw [h]; simp [uC_fst]
        have heq : idemRank (x.val.map uC_sum) (matrix_map_idem uC_sum.toRingHom x.2) =
            idemRank (x.val.map uC_fst) (matrix_map_idem uC_fst.toRingHom x.2) :=
          idemRank_eq_of_trace_eq _ _ (by rw [h1, h2])
        omega)
  let phi : ℤ →+ KGroup ℂ 0 :=
    { toFun := fun k => k • kClass genC1
      map_zero' := zero_zsmul _
      map_add' := fun a b => add_zsmul (kClass genC1) a b }
  have hpsi_gen : psi (kClass genC1) = 1 := by
    dsimp only [psi]
    rw [kGroupLift_kClass]
    dsimp only
    have h1 : (genC1.val.map uC_sum).trace = (1 : ℂ) := by
      simp [genC1, uC_sum, Unitization.lift_apply, Matrix.trace]
    have h2 : (genC1.val.map uC_fst).trace = (0 : ℂ) := by
      simp [genC1, uC_fst, Matrix.trace]
    have hr1 : idemRank (genC1.val.map uC_sum) (matrix_map_idem uC_sum.toRingHom genC1.2) = 1 := by
      have := idemRank_spec (genC1.val.map uC_sum) (matrix_map_idem uC_sum.toRingHom genC1.2)
      rw [h1] at this; exact_mod_cast this.symm
    have hr2 : idemRank (genC1.val.map uC_fst) (matrix_map_idem uC_fst.toRingHom genC1.2) = 0 := by
      have := idemRank_spec (genC1.val.map uC_fst) (matrix_map_idem uC_fst.toRingHom genC1.2)
      rw [h2] at this; exact_mod_cast this.symm
    omega
  have hleft : ∀ g : KGroup ℂ 0, phi (psi g) = g := by
    have heq : phi.comp psi = AddMonoidHom.id (KGroup ℂ 0) := by
      refine kGroup_eq_of_kClass _ _ fun {m} x => ?_
      change (psi (kClass x)) • kClass genC1 = kClass x
      have hS_idem : x.val.map uC_fst * x.val.map uC_fst = x.val.map uC_fst :=
        matrix_map_idem uC_fst.toRingHom x.2
      have hT_idem : x.val.map uC_sum * x.val.map uC_sum = x.val.map uC_sum :=
        matrix_map_idem uC_sum.toRingHom x.2
      obtain ⟨r₁, hr₁, ⟨γ₁⟩, htr₁⟩ := idem_path_to_diag (x.val.map uC_fst) hS_idem
      obtain ⟨r₂, hr₂, ⟨γ₂⟩, htr₂⟩ := idem_path_to_diag (x.val.map uC_sum) hT_idem
      have hγ₁_val : Continuous (fun t : unitInterval => (γ₁ t).1) :=
        continuous_subtype_val.comp γ₁.continuous
      have hγ₂_val : Continuous (fun t : unitInterval => (γ₂ t).1) :=
        continuous_subtype_val.comp γ₂.continuous
      have hp : Path x (diagPairC m r₁ r₂) :=
        { toFun := fun t => ⟨Matrix.of fun i j => uC_mk ((γ₁ t).1 i j, (γ₂ t).1 i j), by
            change Matrix.of (fun i j => uC_mk ((γ₁ t).1 i j, (γ₂ t).1 i j)) * _ = _
            refine Matrix.ext fun i j => ?_
            simp only [Matrix.mul_apply, Matrix.of_apply]
            have hpair : ∀ k, uC_mk ((γ₁ t).1 i k, (γ₂ t).1 i k) *
                uC_mk ((γ₁ t).1 k j, (γ₂ t).1 k j) =
                uC_mk ((γ₁ t).1 i k * (γ₁ t).1 k j, (γ₂ t).1 i k * (γ₂ t).1 k j) :=
              fun k => (map_mul uC_mk _ _).symm
            simp_rw [hpair, ← map_sum]
            have h1 : (∑ k, ((γ₁ t).1 i k * (γ₁ t).1 k j, (γ₂ t).1 i k * (γ₂ t).1 k j)) =
                (((γ₁ t).1 * (γ₁ t).1) i j, ((γ₂ t).1 * (γ₂ t).1) i j) :=
              Prod.ext (by simp [Prod.fst_sum, Matrix.mul_apply])
                (by simp [Prod.snd_sum, Matrix.mul_apply])
            rw [h1, (γ₁ t).2, (γ₂ t).2]⟩
          continuous_toFun := by
            refine Continuous.subtype_mk ?_ _
            refine continuous_pi fun i => continuous_pi fun j => ?_
            exact continuous_uC_mk.comp
              (((continuous_apply j).comp ((continuous_apply i).comp hγ₁_val)).prodMk
              ((continuous_apply j).comp ((continuous_apply i).comp hγ₂_val)))
          source' := by apply Subtype.ext; refine Matrix.ext fun i j => ?_; simp [uC_mk_fst_sum]
          target' := by apply Subtype.ext; refine Matrix.ext fun i j => ?_; simp [diagPairC] }
      rw [kClass_eq_of_path hp, kClass_diagPairC m r₁ r₂ hr₁ hr₂]
      congr 1
      rw [map_zsmul, hpsi_gen, smul_eq_mul, mul_one]
    intro g
    exact congrArg (fun f : KGroup ℂ 0 →+ KGroup ℂ 0 => f g) heq
  have hright : ∀ k : ℤ, psi (phi k) = k := by
    intro k
    change psi (k • kClass genC1) = k
    rw [map_zsmul, hpsi_gen, smul_eq_mul, mul_one]
  exact
    { toFun := psi
      invFun := phi
      left_inv := hleft
      right_inv := hright
      map_add' := psi.map_add }

end KTheoryComplex

end MO149377

-- === MatBanach.lean ===
/-!
# Scaled Banach Matrix Algebra & Finite-Support Truncation / Restriction

1. `MatAlg m R`: submultiplicative Banach algebra wrapper around `Matrix (Fin m) (Fin m) R`
   with norm `‖M‖ = (m + 1) * ‖M.toFun‖`, enabling `idemRetract` and Neumann-series
   invertibility on `Matrix (Fin m) (Fin m) (Unitization ℂ (CompactAlg X))`.
2. `truncMat F`, `restrictF F`, `embedF F`: finite-support truncation, finite-dimensional
   restriction, and unital `ℂ`-algebra embedding for `CompactAlg X`.
-/

namespace MO149377

universe u

open OMA.S_mo_149377
open scoped BigOperators Matrix

section MatBanach

/-- Wrapper around `Matrix (Fin m) (Fin m) R` carrying the submultiplicative scaled sup-norm
`‖M‖ = (m + 1) * ‖M.toFun‖`. -/
structure MatAlg (m : ℕ) (R : Type*) where
  toMatrix : Matrix (Fin m) (Fin m) R

namespace MatAlg

variable {m : ℕ} {R : Type*}

/-- View `MatAlg m R` as a plain Pi function `Fin m → Fin m → R` carrying `Pi.normedAddCommGroup`. -/
def toFun (A : MatAlg m R) : Fin m → Fin m → R := A.toMatrix

lemma ext {A B : MatAlg m R} (h : A.toMatrix = B.toMatrix) : A = B := by
  cases A; cases B; congr

lemma ext_iff {A B : MatAlg m R} : A = B ↔ A.toMatrix = B.toMatrix :=
  ⟨fun h => congrArg toMatrix h, ext⟩

section RingInst

variable [Ring R]

instance : Zero (MatAlg m R) := ⟨⟨0⟩⟩
instance : One (MatAlg m R) := ⟨⟨1⟩⟩
instance : Add (MatAlg m R) := ⟨fun A B => ⟨A.toMatrix + B.toMatrix⟩⟩
instance : Neg (MatAlg m R) := ⟨fun A => ⟨-A.toMatrix⟩⟩
instance : Sub (MatAlg m R) := ⟨fun A B => ⟨A.toMatrix - B.toMatrix⟩⟩
instance : Mul (MatAlg m R) := ⟨fun A B => ⟨A.toMatrix * B.toMatrix⟩⟩
instance : SMul ℕ (MatAlg m R) := ⟨fun n A => ⟨n • A.toMatrix⟩⟩
instance : SMul ℤ (MatAlg m R) := ⟨fun n A => ⟨n • A.toMatrix⟩⟩
instance : Pow (MatAlg m R) ℕ := ⟨fun A n => ⟨A.toMatrix ^ n⟩⟩
instance : NatCast (MatAlg m R) := ⟨fun n => ⟨(n : Matrix (Fin m) (Fin m) R)⟩⟩
instance : IntCast (MatAlg m R) := ⟨fun n => ⟨(n : Matrix (Fin m) (Fin m) R)⟩⟩

instance : Ring (MatAlg m R) where
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul n a := ⟨n • a.toMatrix⟩
  nsmul_zero _ := ext (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul n a := ⟨n • a.toMatrix⟩
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' n a := ext (SubNegMonoid.zsmul_succ' n a.toMatrix)
  zsmul_neg' n a := ext (SubNegMonoid.zsmul_neg' n a.toMatrix)
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  left_distrib _ _ _ := ext (left_distrib _ _ _)
  right_distrib _ _ _ := ext (right_distrib _ _ _)
  zero_mul _ := ext (zero_mul _)
  mul_zero _ := ext (mul_zero _)
  mul_assoc _ _ _ := ext (mul_assoc _ _ _)
  one_mul _ := ext (one_mul _)
  mul_one _ := ext (mul_one _)
  npow n a := ⟨a.toMatrix ^ n⟩
  npow_zero _ := ext (pow_zero _)
  npow_succ _ _ := ext (pow_succ _ _)
  natCast_zero := ext Nat.cast_zero
  natCast_succ n := ext (Nat.cast_succ n)
  intCast_ofNat n := ext (Int.cast_natCast n)
  intCast_negSucc n := ext (Int.cast_negSucc n)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)

lemma toMatrix_zero : (0 : MatAlg m R).toMatrix = 0 := rfl
lemma toMatrix_one : (1 : MatAlg m R).toMatrix = 1 := rfl
lemma toMatrix_add (A B : MatAlg m R) : (A + B).toMatrix = A.toMatrix + B.toMatrix := rfl
lemma toMatrix_sub (A B : MatAlg m R) : (A - B).toMatrix = A.toMatrix - B.toMatrix := rfl
lemma toMatrix_neg (A : MatAlg m R) : (-A).toMatrix = -A.toMatrix := rfl
lemma toMatrix_mul (A B : MatAlg m R) : (A * B).toMatrix = A.toMatrix * B.toMatrix := rfl
lemma toMatrix_pow (A : MatAlg m R) (k : ℕ) : (A ^ k).toMatrix = A.toMatrix ^ k := rfl

lemma isUnit_iff (A : MatAlg m R) : IsUnit A ↔ IsUnit A.toMatrix := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨⟨u.val.toMatrix, u.inv.toMatrix, ?_, ?_⟩, congrArg toMatrix hu⟩
    · rw [← toMatrix_mul, u.val_inv, toMatrix_one]
    · rw [← toMatrix_mul, u.inv_val, toMatrix_one]
  · rintro ⟨u, hu⟩
    refine ⟨⟨⟨u.val⟩, ⟨u.inv⟩, ext u.val_inv, ext u.inv_val⟩, ext hu⟩

end RingInst

section NormedInst

variable [NormedRing R]

noncomputable instance : Norm (MatAlg m R) :=
  ⟨fun A => ((m + 1 : ℕ) : ℝ) * ‖A.toFun‖⟩

noncomputable instance : Dist (MatAlg m R) :=
  ⟨fun A B => ((m + 1 : ℕ) : ℝ) * dist A.toFun B.toFun⟩

lemma norm_def (A : MatAlg m R) : ‖A‖ = ((m + 1 : ℕ) : ℝ) * ‖A.toFun‖ := rfl

lemma dist_def (A B : MatAlg m R) : dist A B = ((m + 1 : ℕ) : ℝ) * dist A.toFun B.toFun := rfl

private lemma scale_pos (m : ℕ) : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity

noncomputable instance : NormedRing (MatAlg m R) where
  dist_self A := by rw [dist_def, dist_self, mul_zero]
  dist_comm A B := by rw [dist_def, dist_def, dist_comm]
  dist_triangle A B C := by
    rw [dist_def, dist_def, dist_def, ← mul_add]
    exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) (scale_pos m).le
  eq_of_dist_eq_zero {A B} h := by
    rw [dist_def] at h
    have h0 : dist A.toFun B.toFun = 0 :=
      (mul_eq_zero.mp h).resolve_left (scale_pos m).ne'
    have hfun : A.toFun = B.toFun := eq_of_dist_eq_zero h0
    exact ext hfun
  dist_eq A B := by
    rw [dist_def, norm_def, dist_eq_norm]
    congr 1
    rw [← norm_neg]
    congr 1
    funext i j
    change -(A.toMatrix i j - B.toMatrix i j) = -A.toMatrix i j + B.toMatrix i j
    abel
  norm_mul_le A B := by
    rw [norm_def, norm_def, norm_def]
    have hmul_inf : ‖(A * B).toFun‖ ≤ ((m + 1 : ℕ) : ℝ) * (‖A.toFun‖ * ‖B.toFun‖) := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro j
      change ‖(A.toMatrix * B.toMatrix) i j‖ ≤ _
      rw [Matrix.mul_apply]
      calc ‖∑ k : Fin m, A.toMatrix i k * B.toMatrix k j‖
          ≤ ∑ k : Fin m, ‖A.toMatrix i k * B.toMatrix k j‖ := norm_sum_le _ _
        _ ≤ ∑ k : Fin m, ‖A.toMatrix i k‖ * ‖B.toMatrix k j‖ :=
            Finset.sum_le_sum fun k _ => norm_mul_le _ _
        _ ≤ ∑ _k : Fin m, ‖A.toFun‖ * ‖B.toFun‖ := by
            refine Finset.sum_le_sum fun k _ => mul_le_mul ?_ ?_ (norm_nonneg _) (norm_nonneg _)
            · exact (norm_le_pi_norm (A.toFun i) k).trans (norm_le_pi_norm A.toFun i)
            · exact (norm_le_pi_norm (B.toFun k) j).trans (norm_le_pi_norm B.toFun k)
        _ = (m : ℝ) * (‖A.toFun‖ * ‖B.toFun‖) := by simp
        _ ≤ ((m + 1 : ℕ) : ℝ) * (‖A.toFun‖ * ‖B.toFun‖) := by
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            exact_mod_cast Nat.le_succ m
    calc ((m + 1 : ℕ) : ℝ) * ‖(A * B).toFun‖
        ≤ ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * (‖A.toFun‖ * ‖B.toFun‖)) :=
          mul_le_mul_of_nonneg_left hmul_inf (scale_pos m).le
      _ = (((m + 1 : ℕ) : ℝ) * ‖A.toFun‖) * (((m + 1 : ℕ) : ℝ) * ‖B.toFun‖) := by ring

lemma uniformContinuous_toFun : UniformContinuous (toFun (m := m) (R := R)) := by
  refine LipschitzWith.uniformContinuous (K := 1) fun A B => ?_
  rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist, dist_def]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
  nlinarith [dist_nonneg (x := A.toFun) (y := B.toFun)]

lemma uniformContinuous_ofFun :
    UniformContinuous (fun f : Fin m → Fin m → R => (⟨f⟩ : MatAlg m R)) := by
  refine LipschitzWith.uniformContinuous (K := ⟨((m + 1 : ℕ) : ℝ), (scale_pos m).le⟩) fun A B => ?_
  rw [edist_dist, edist_dist, dist_def, ENNReal.ofReal_mul (scale_pos m).le]
  exact le_of_eq (by rw [ENNReal.ofReal_eq_coe_nnreal (scale_pos m).le]; rfl)

lemma continuous_toMatrix : Continuous (toMatrix (m := m) (R := R)) :=
  uniformContinuous_toFun.continuous

lemma continuous_mk : Continuous (mk (m := m) (R := R)) :=
  uniformContinuous_ofFun.continuous

noncomputable instance [CompleteSpace R] : CompleteSpace (MatAlg m R) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hu' : CauchySeq (fun n => (u n).toFun) := uniformContinuous_toFun.comp_cauchySeq hu
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hu'
  refine ⟨⟨L⟩, ?_⟩
  have h := (uniformContinuous_ofFun.continuous.tendsto L).comp hL
  have hfun : ((fun f : Fin m → Fin m → R => (⟨f⟩ : MatAlg m R)) ∘ fun n => (u n).toFun) = u :=
    funext fun _ => rfl
  rwa [hfun] at h

section AlgebraInst

variable [NormedAlgebra ℂ R]

noncomputable instance : SMul ℂ (MatAlg m R) :=
  ⟨fun c A => ⟨c • A.toMatrix⟩⟩

noncomputable instance : Algebra ℂ (MatAlg m R) where
  smul c A := ⟨c • A.toMatrix⟩
  algebraMap :=
    { toFun := fun c => ⟨algebraMap ℂ (Matrix (Fin m) (Fin m) R) c⟩
      map_one' := ext (map_one _)
      map_mul' := fun _ _ => ext (map_mul _ _ _)
      map_zero' := ext (map_zero _)
      map_add' := fun _ _ => ext (map_add _ _ _) }
  commutes' c A := ext (Algebra.commutes c A.toMatrix)
  smul_def' c A := ext (Algebra.smul_def c A.toMatrix)

lemma toMatrix_smul (c : ℂ) (A : MatAlg m R) : (c • A).toMatrix = c • A.toMatrix := rfl

noncomputable instance : NormedAlgebra ℂ (MatAlg m R) where
  norm_smul_le c A := by
    rw [norm_def, norm_def]
    have hsm : (c • A).toFun = c • A.toFun := rfl
    rw [hsm]
    calc ((m + 1 : ℕ) : ℝ) * ‖c • A.toFun‖
        ≤ ((m + 1 : ℕ) : ℝ) * (‖c‖ * ‖A.toFun‖) :=
          mul_le_mul_of_nonneg_left (norm_smul_le c A.toFun) (scale_pos m).le
      _ = ‖c‖ * (((m + 1 : ℕ) : ℝ) * ‖A.toFun‖) := by ring

end AlgebraInst

end NormedInst

end MatAlg

/-- Neumann-series invertibility in any complete normed ring: `‖a - 1‖ < 1 → IsUnit a`. -/
lemma isUnit_of_norm_sub_one_lt_one {R : Type*} [NormedRing R] [CompleteSpace R]
    {a : R} (ha : ‖a - 1‖ < 1) : IsUnit a := by
  set d : R := 1 - a
  have hd : ‖d‖ < 1 := by
    dsimp only [d]; rwa [norm_sub_rev]
  have hpow_le : ∀ k : ℕ, ‖d ^ k‖ ≤ max 1 ‖(1 : R)‖ * ‖d‖ ^ k := by
    intro k
    cases k with
    | zero => simp
    | succ k' =>
      calc ‖d ^ (k' + 1)‖
          ≤ ‖d‖ ^ (k' + 1) := norm_pow_le' d (Nat.succ_pos k')
        _ = 1 * ‖d‖ ^ (k' + 1) := (one_mul _).symm
        _ ≤ max 1 ‖(1 : R)‖ * ‖d‖ ^ (k' + 1) :=
            mul_le_mul_of_nonneg_right (le_max_left 1 _) (pow_nonneg (norm_nonneg d) _)
  have hsum : Summable fun k : ℕ => d ^ k :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg d) hd).mul_left _) hpow_le
  set s : R := ∑' k : ℕ, d ^ k
  have hshiftR : s * d = ∑' k : ℕ, d ^ (k + 1) := by
    have hmap := hsum.hasSum.map (AddMonoidHom.mulRight d) (continuous_id.mul continuous_const)
    change AddMonoidHom.mulRight d (∑' k : ℕ, d ^ k) = _
    rw [← hmap.tsum_eq]
    exact tsum_congr fun k => (pow_succ d k).symm
  have hshiftL : d * s = ∑' k : ℕ, d ^ (k + 1) := by
    have hmap := hsum.hasSum.map (AddMonoidHom.mulLeft d) (continuous_const.mul continuous_id)
    change AddMonoidHom.mulLeft d (∑' k : ℕ, d ^ k) = _
    rw [← hmap.tsum_eq]
    exact tsum_congr fun k => (pow_succ' d k).symm
  have ha_eq : a = 1 - d := by dsimp only [d]; abel
  have hsa : s * a = 1 := by
    rw [ha_eq, mul_sub, mul_one, hshiftR]
    have h0 := hsum.tsum_eq_zero_add
    rw [pow_zero] at h0
    change s - ∑' k : ℕ, d ^ (k + 1) = 1
    have : s = 1 + ∑' k : ℕ, d ^ (k + 1) := h0
    rw [this]; abel
  have has : a * s = 1 := by
    rw [ha_eq, sub_mul, one_mul, hshiftL]
    have h0 := hsum.tsum_eq_zero_add
    rw [pow_zero] at h0
    change s - ∑' k : ℕ, d ^ (k + 1) = 1
    have : s = 1 + ∑' k : ℕ, d ^ (k + 1) := h0
    rw [this]; abel
  exact ⟨⟨a, s, has, hsa⟩, rfl⟩

/-- Explicit proximity radius ensuring `‖y^2 - y‖ < 1/4` near an idempotent `x`. -/
lemma norm_sq_sub_lt_quarter {R : Type*} [NormedRing R] {x y : R}
    (hx : x * x = x) (hxy : ‖y - x‖ < 1 / (8 * (‖x‖ + 1))) :
    ‖y * y - y‖ < 1 / 4 := by
  set e : R := y - x
  have hden : 0 < 8 * (‖x‖ + 1) := by positivity
  have he1 : ‖e‖ < 1 := lt_trans hxy (by rw [div_lt_one hden]; linarith [norm_nonneg x])
  have hsplit : y * y - y = e * e + e * x + x * e - e := by
    have hy : y = x + e := by dsimp only [e]; abel
    rw [hy, mul_add, add_mul, add_mul, hx]
    abel
  rw [hsplit]
  have h1 : ‖e * e + e * x + x * e - e‖ ≤ ‖e‖ * ‖e‖ + ‖e‖ * ‖x‖ + ‖x‖ * ‖e‖ + ‖e‖ := by
    calc ‖e * e + e * x + x * e - e‖
        ≤ ‖e * e + e * x + x * e‖ + ‖e‖ := norm_sub_le _ _
      _ ≤ (‖e * e + e * x‖ + ‖x * e‖) + ‖e‖ := by linarith [norm_add_le (e * e + e * x) (x * e)]
      _ ≤ ((‖e * e‖ + ‖e * x‖) + ‖x * e‖) + ‖e‖ := by linarith [norm_add_le (e * e) (e * x)]
      _ ≤ ((‖e‖ * ‖e‖ + ‖e‖ * ‖x‖) + ‖x‖ * ‖e‖) + ‖e‖ := by
          linarith [norm_mul_le e e, norm_mul_le e x, norm_mul_le x e]
      _ = ‖e‖ * ‖e‖ + ‖e‖ * ‖x‖ + ‖x‖ * ‖e‖ + ‖e‖ := by ring
  have h2 : ‖e‖ * ‖e‖ + ‖e‖ * ‖x‖ + ‖x‖ * ‖e‖ + ‖e‖ ≤ ‖e‖ * (2 * (‖x‖ + 1)) := by
    nlinarith [norm_nonneg e, norm_nonneg x]
  have h3 : ‖e‖ * (2 * (‖x‖ + 1)) < (1 / (8 * (‖x‖ + 1))) * (2 * (‖x‖ + 1)) :=
    mul_lt_mul_of_pos_right hxy (by positivity)
  have h4 : (1 / (8 * (‖x‖ + 1))) * (2 * (‖x‖ + 1)) = 1 / 4 := by
    have hx1 : (‖x‖ + 1) ≠ 0 := by positivity
    field_simp [hx1]
    ring
  linarith

end MatBanach

section FiniteBlockOps

variable {X : Type u} [DecidableEq X]

/-- Augmentation `Unitization ℂ (CompactAlg X) →ₐ[ℂ] ℂ`. -/
noncomputable def uA_fst : Unitization ℂ (CompactAlg X) →ₐ[ℂ] ℂ :=
  Unitization.fstHom ℂ (CompactAlg X)

/-- Compact component `Unitization ℂ (CompactAlg X) → CompactAlg X`. -/
def uA_snd (x : Unitization ℂ (CompactAlg X)) : CompactAlg X := x.toProd.2

lemma continuous_uA_fst : Continuous (uA_fst (X := X)) := Unitization.continuous_fst
lemma continuous_uA_snd : Continuous (uA_snd (X := X)) := Unitization.continuous_snd

lemma uA_decomp (x : Unitization ℂ (CompactAlg X)) :
    x = Unitization.inl (uA_fst x) + Unitization.inr (uA_snd x) := by
  refine Unitization.ind (fun r a => ?_) x
  simp [uA_fst, uA_snd]

lemma uA_fst_inl (c : ℂ) : uA_fst (X := X) (Unitization.inl c) = c := by simp [uA_fst]
lemma uA_fst_inr (T : CompactAlg X) : uA_fst (Unitization.inr T) = 0 := by simp [uA_fst]
lemma uA_snd_inl (c : ℂ) : uA_snd (X := X) (Unitization.inl c) = 0 := by simp [uA_snd]
lemma uA_snd_inr (T : CompactAlg X) : uA_snd (Unitization.inr T) = T := by simp [uA_snd]

/-- Faithful unital representation `Unitization ℂ (CompactAlg X) →ₐ[ℂ] (Hilb X →L[ℂ] Hilb X)`. -/
noncomputable def repOp : Unitization ℂ (CompactAlg X) →ₐ[ℂ] (Hilb X →L[ℂ] Hilb X) :=
  Unitization.lift
    { toFun := CompactAlg.toOp
      map_smul' := CompactAlg.toOp_smul
      map_zero' := CompactAlg.toOp_zero
      map_add' := CompactAlg.toOp_add
      map_mul' := CompactAlg.toOp_mul }

lemma repOp_apply (x : Unitization ℂ (CompactAlg X)) :
    repOp x = algebraMap ℂ (Hilb X →L[ℂ] Hilb X) (uA_fst x) + (uA_snd x).toOp := by
  refine Unitization.ind (fun r a => ?_) x
  simp [repOp, uA_fst, uA_snd, Unitization.lift_apply]

lemma opEntry_repOp (x : Unitization ℂ (CompactAlg X)) (a b : X) :
    opEntry (repOp x) a b = (if a = b then uA_fst x else 0) + opEntry (uA_snd x).toOp a b := by
  rw [repOp_apply, opEntry_eq]
  change ((algebraMap ℂ (Hilb X →L[ℂ] Hilb X) (uA_fst x) (basisVec b) +
      (uA_snd x).toOp (basisVec b) : Hilb X) a : ℂ) = _
  rw [lp.coeFn_add, Pi.add_apply]
  congr 1
  · rw [Algebra.algebraMap_eq_smul_one]
    change ((uA_fst x • (basisVec b : Hilb X)) a : ℂ) = if a = b then uA_fst x else 0
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, basisVec_apply]
    split_ifs <;> simp
  · exact (opEntry_eq _ _ _).symm

/-- Finite-support truncation on `Unitization ℂ (CompactAlg X)`. -/
noncomputable def truncUnit (F : Finset X) (x : Unitization ℂ (CompactAlg X)) :
    Unitization ℂ (CompactAlg X) :=
  Unitization.inl (uA_fst x) + Unitization.inr (truncCompact F (uA_snd x))

lemma continuous_truncUnit (F : Finset X) : Continuous (truncUnit (X := X) F) := by
  have h1 : Continuous fun x : Unitization ℂ (CompactAlg X) =>
      Unitization.inl (A := CompactAlg X) (uA_fst x) := by
    have heq : (fun x : Unitization ℂ (CompactAlg X) => Unitization.inl (A := CompactAlg X) (uA_fst x)) =
        fun x => uA_fst x • (1 : Unitization ℂ (CompactAlg X)) := by
      funext x; rw [← Algebra.algebraMap_eq_smul_one]; rfl
    rw [heq]
    exact continuous_uA_fst.smul continuous_const
  exact h1.add (Unitization.continuous_inr.comp ((continuous_truncCompact F).comp continuous_uA_snd))

lemma uA_fst_truncUnit (F : Finset X) (x : Unitization ℂ (CompactAlg X)) :
    uA_fst (truncUnit F x) = uA_fst x := by
  simp [truncUnit, uA_fst_inl, uA_fst_inr]

lemma uA_snd_truncUnit (F : Finset X) (x : Unitization ℂ (CompactAlg X)) :
    uA_snd (truncUnit F x) = truncCompact F (uA_snd x) := by
  unfold truncUnit uA_snd
  simp

lemma truncUnit_sub (F : Finset X) (x : Unitization ℂ (CompactAlg X)) :
    truncUnit F x - x = Unitization.inr (truncCompact F (uA_snd x) - uA_snd x) := by
  conv_lhs =>
    arg 1
    rw [truncUnit]
  conv_lhs =>
    arg 2
    rw [uA_decomp x]
  rw [add_sub_add_left_eq_sub, Unitization.inr_sub]

lemma norm_truncUnit_sub (F : Finset X) (x : Unitization ℂ (CompactAlg X)) :
    ‖truncUnit F x - x‖ = ‖truncCompact F (uA_snd x) - uA_snd x‖ := by
  rw [truncUnit_sub, Unitization.norm_inr]

lemma truncCompact_zero (F : Finset X) : truncCompact F (0 : CompactAlg X) = 0 :=
  CompactAlg.ext (by simp [truncCompact_toOp, CompactAlg.toOp_zero])

lemma truncUnit_zero (F : Finset X) : truncUnit (X := X) F 0 = 0 := by
  unfold truncUnit
  have h1 : uA_fst (X := X) 0 = 0 := map_zero _
  have h2 : uA_snd (X := X) 0 = 0 := by simp [uA_snd]
  rw [h1, h2, truncCompact_zero, Unitization.inl_zero, Unitization.inr_zero, add_zero]

lemma truncUnit_one (F : Finset X) : truncUnit (X := X) F 1 = 1 := by
  unfold truncUnit
  have h1 : uA_fst (X := X) 1 = 1 := map_one _
  have h2 : uA_snd (X := X) 1 = 0 := by simp [uA_snd]
  rw [h1, h2, truncCompact_zero, Unitization.inr_zero, add_zero, Unitization.inl_one]

lemma truncUnit_add (F : Finset X) (x y : Unitization ℂ (CompactAlg X)) :
    truncUnit F (x + y) = truncUnit F x + truncUnit F y := by
  unfold truncUnit
  have h1 : uA_fst (x + y) = uA_fst x + uA_fst y := map_add _ _ _
  have h2 : uA_snd (x + y) = uA_snd x + uA_snd y := by simp [uA_snd]
  have h3 : truncCompact F (uA_snd x + uA_snd y) =
      truncCompact F (uA_snd x) + truncCompact F (uA_snd y) := by
    apply CompactAlg.ext
    rw [CompactAlg.toOp_add, truncCompact_toOp, truncCompact_toOp, truncCompact_toOp,
      CompactAlg.toOp_add, mul_add, add_mul]
  rw [h1, h2, h3, Unitization.inl_add, Unitization.inr_add]
  abel

lemma truncUnit_smul (F : Finset X) (c : ℂ) (x : Unitization ℂ (CompactAlg X)) :
    truncUnit F (c • x) = c • truncUnit F x := by
  unfold truncUnit
  have h1 : uA_fst (c • x) = c • uA_fst x := map_smul uA_fst c x
  have h2 : uA_snd (c • x) = c • uA_snd x := by simp [uA_snd]
  have h3 : truncCompact F (c • uA_snd x) = c • truncCompact F (uA_snd x) := by
    apply CompactAlg.ext
    rw [CompactAlg.toOp_smul, truncCompact_toOp, truncCompact_toOp, CompactAlg.toOp_smul,
      mul_smul_comm, smul_mul_assoc]
  rw [h1, h2, h3, smul_add, Unitization.inl_smul, Unitization.inr_smul]

lemma truncUnit_mul_of_fixed (F : Finset X) {x y : Unitization ℂ (CompactAlg X)}
    (hx : truncUnit F x = x) (hy : truncUnit F y = y) :
    truncUnit F (x * y) = x * y := by
  have hx' : truncCompact F (uA_snd x) = uA_snd x := by
    have := congrArg uA_snd hx; rwa [uA_snd_truncUnit] at this
  have hy' : truncCompact F (uA_snd y) = uA_snd y := by
    have := congrArg uA_snd hy; rwa [uA_snd_truncUnit] at this
  have hprod : uA_snd (x * y) =
      uA_fst x • uA_snd y + uA_fst y • uA_snd x + uA_snd x * uA_snd y := by
    conv_lhs => rw [uA_decomp x, uA_decomp y]
    rw [add_mul, mul_add, mul_add, ← Unitization.inl_mul, ← Unitization.inr_mul,
      Unitization.inl_mul_inr, Unitization.inr_mul_inl]
    unfold uA_snd
    simp [add_assoc]
  have htr : truncCompact F (uA_snd (x * y)) = uA_snd (x * y) := by
    rw [hprod]
    apply CompactAlg.ext
    rw [truncCompact_toOp, CompactAlg.toOp_add, CompactAlg.toOp_add, CompactAlg.toOp_smul,
      CompactAlg.toOp_smul, CompactAlg.toOp_mul]
    have hxop : finProj F * (uA_snd x).toOp * finProj F = (uA_snd x).toOp :=
      congrArg CompactAlg.toOp hx'
    have hyop : finProj F * (uA_snd y).toOp * finProj F = (uA_snd y).toOp :=
      congrArg CompactAlg.toOp hy'
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hxop, hyop]
    congr 1
    calc finProj F * ((uA_snd x).toOp * (uA_snd y).toOp) * finProj F
        = (finProj F * (finProj F * (uA_snd x).toOp * finProj F)) *
            ((finProj F * (uA_snd y).toOp * finProj F) * finProj F) := by
          rw [hxop, hyop]; simp only [mul_assoc]
      _ = (finProj F * (uA_snd x).toOp * finProj F) * (finProj F * (uA_snd y).toOp * finProj F) := by
          have hL : finProj F * (finProj F * (uA_snd x).toOp * finProj F) =
              finProj F * (uA_snd x).toOp * finProj F := by
            rw [← mul_assoc, ← mul_assoc, finProj_idem]
          have hR : (finProj F * (uA_snd y).toOp * finProj F) * finProj F =
              finProj F * (uA_snd y).toOp * finProj F := by
            rw [mul_assoc, finProj_idem]
          rw [hL, hR]
      _ = (uA_snd x).toOp * (uA_snd y).toOp := by rw [hxop, hyop]
  rw [truncUnit, htr, ← uA_decomp]

/-- Matrix-level finite-support truncation on `Matrix (Fin m) (Fin m) (Unitization ℂ (CompactAlg X))`. -/
noncomputable def truncMat {m : ℕ} (F : Finset X)
    (M : Matrix (Fin m) (Fin m) (Unitization ℂ (CompactAlg X))) :
    Matrix (Fin m) (Fin m) (Unitization ℂ (CompactAlg X)) :=
  M.map (truncUnit F)

lemma continuous_truncMat {m : ℕ} (F : Finset X) :
    Continuous (truncMat (X := X) (m := m) F) :=
  continuous_pi fun i => continuous_pi fun j =>
    (continuous_truncUnit F).comp ((continuous_apply j).comp (continuous_apply i))

lemma truncMat_fixed_of_subset {m : ℕ} {F₁ F₂ : Finset X} (hsub : F₁ ⊆ F₂)
    (M : Matrix (Fin m) (Fin m) (Unitization ℂ (CompactAlg X))) :
    truncMat F₂ (truncMat F₁ M) = truncMat F₁ M := by
  refine Matrix.ext fun i j => ?_
  simp only [truncMat, Matrix.map_apply]
  rw [truncUnit, uA_fst_truncUnit, uA_snd_truncUnit, truncUnit]
  congr 2
  apply CompactAlg.ext
  rw [truncCompact_toOp, truncCompact_toOp]
  calc finProj F₂ * (finProj F₁ * (uA_snd (M i j)).toOp * finProj F₁) * finProj F₂
      = (finProj F₂ * finProj F₁) * (uA_snd (M i j)).toOp * (finProj F₁ * finProj F₂) := by
        simp only [mul_assoc]
    _ = finProj F₁ * (uA_snd (M i j)).toOp * finProj F₁ := by
        rw [finProj_mul_finProj_of_subset hsub, finProj_mul_finProj_of_subset_right hsub]

lemma truncMat_mul_of_fixed {m : ℕ} (F : Finset X)
    {M N : Matrix (Fin m) (Fin m) (Unitization ℂ (CompactAlg X))}
    (hM : truncMat F M = M) (hN : truncMat F N = N) :
    truncMat F (M * N) = M * N := by
  refine Matrix.ext fun i j => ?_
  simp only [truncMat, Matrix.map_apply, Matrix.mul_apply]
  have hsum : ∀ (s : Finset (Fin m)) (f : Fin m → Unitization ℂ (CompactAlg X)),
      truncUnit F (∑ k ∈ s, f k) = ∑ k ∈ s, truncUnit F (f k) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [truncUnit_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, truncUnit_add, ih]
  rw [hsum]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact truncUnit_mul_of_fixed F
    (by simpa [truncMat] using congrArg (fun A => A i k) hM)
    (by simpa [truncMat] using congrArg (fun A => A k j) hN)

lemma truncMat_idemRetract {m : ℕ} (F : Finset X)
    (A : MatAlg m (Unitization ℂ (CompactAlg X)))
    (hfix : truncMat F A.toMatrix = A.toMatrix)
    (hA : ‖A * A - A‖ < 1 / 4) :
    truncMat F (idemRetract A).toMatrix = (idemRetract A).toMatrix := by
  let φ : MatAlg m (Unitization ℂ (CompactAlg X)) →+ MatAlg m (Unitization ℂ (CompactAlg X)) :=
    { toFun := fun B => ⟨truncMat F B.toMatrix⟩
      map_zero' := MatAlg.ext (Matrix.ext fun _ _ => truncUnit_zero F)
      map_add' := fun _ _ => MatAlg.ext (Matrix.ext fun _ _ => truncUnit_add F _ _) }
  have hφ_cont : Continuous φ :=
    MatAlg.continuous_mk.comp ((continuous_truncMat F).comp MatAlg.continuous_toMatrix)
  have hφ_smul : ∀ (c : ℂ) (B : MatAlg m (Unitization ℂ (CompactAlg X))), φ (c • B) = c • φ B :=
    fun c _ => MatAlg.ext (Matrix.ext fun _ _ => truncUnit_smul F c _)
  have hφ_one : φ 1 = 1 := MatAlg.ext (Matrix.ext fun i j => by
    change truncUnit F ((1 : Matrix (Fin m) (Fin m) (Unitization ℂ (CompactAlg X))) i j) =
      (1 : Matrix (Fin m) (Fin m) (Unitization ℂ (CompactAlg X))) i j
    simp only [Matrix.one_apply]
    split_ifs
    · exact truncUnit_one F
    · exact truncUnit_zero F)
  have hφ_A : φ A = A := MatAlg.ext hfix
  have hφ_mul : ∀ {B C : MatAlg m (Unitization ℂ (CompactAlg X))},
      φ B = B → φ C = C → φ (B * C) = B * C :=
    fun hB hC => MatAlg.ext (truncMat_mul_of_fixed F (congrArg MatAlg.toMatrix hB)
      (congrArg MatAlg.toMatrix hC))
  set d : MatAlg m (Unitization ℂ (CompactAlg X)) := (4 : ℂ) • (A - A * A)
  have hφ_d : φ d = d := by
    dsimp only [d]
    rw [hφ_smul, map_sub, hφ_A, hφ_mul hφ_A hφ_A]
  have hφ_dpow : ∀ k : ℕ, φ (d ^ k) = d ^ k := by
    intro k
    induction k with
    | zero => simpa using hφ_one
    | succ k ih => rw [pow_succ]; exact hφ_mul ih hφ_d
  have hd : ‖d‖ < 1 := by
    dsimp only [d]; rw [norm_smul, norm_sub_rev]
    have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [h4]; linarith
  have hφ_inv : φ (invSqrtSeries d) = invSqrtSeries d := by
    have hhas := (summable_invSqrtSeries hd).hasSum
    have hmap := hhas.map φ hφ_cont
    change φ (∑' k : ℕ, (binomHalf k : ℂ) • d ^ k) = ∑' k : ℕ, (binomHalf k : ℂ) • d ^ k
    rw [← hmap.tsum_eq]
    refine tsum_congr fun k => ?_
    change φ ((binomHalf k : ℂ) • d ^ k) = (binomHalf k : ℂ) • d ^ k
    rw [hφ_smul, hφ_dpow k]
  have hφ_lin : φ ((2 : ℂ) • A - 1) = (2 : ℂ) • A - 1 := by
    rw [map_sub, hφ_smul, hφ_A, hφ_one]
  have hφ_idem : φ (idemRetract A) = idemRetract A := by
    unfold idemRetract
    rw [hφ_smul, map_add, hφ_one, hφ_mul hφ_lin hφ_inv]
  exact congrArg MatAlg.toMatrix hφ_idem

lemma exists_truncMat_approx {m : ℕ} (M : Matrix (Fin m) (Fin m) (Unitization ℂ (CompactAlg X)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset X, ‖MatAlg.mk (truncMat F M) - MatAlg.mk M‖ < ε := by
  have hscale : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨F, hF⟩ := exists_finProj_approx_finset
    (fun p : Fin m × Fin m => uA_snd (M p.1 p.2)) (div_pos hε hscale)
  refine ⟨F, ?_⟩
  rw [MatAlg.norm_def]
  have hinf : ‖(MatAlg.mk (truncMat F M) - MatAlg.mk M).toFun‖ < ε / ((m + 1 : ℕ) : ℝ) := by
    rw [pi_norm_lt_iff (div_pos hε hscale)]
    intro i
    rw [pi_norm_lt_iff (div_pos hε hscale)]
    intro j
    have hij := hF (i, j)
    change ‖truncUnit F (M i j) - M i j‖ < ε / ((m + 1 : ℕ) : ℝ)
    rwa [norm_truncUnit_sub]
  calc ((m + 1 : ℕ) : ℝ) * ‖(MatAlg.mk (truncMat F M) - MatAlg.mk M).toFun‖
      < ((m + 1 : ℕ) : ℝ) * (ε / ((m + 1 : ℕ) : ℝ)) := mul_lt_mul_of_pos_left hinf hscale
    _ = ε := mul_div_cancel₀ ε hscale.ne'

/-- Explicit indexing `Fin F.card ≃ {a : X // a ∈ F}` using `Fintype.equivFinOfCardEq`. -/
noncomputable def idxF (F : Finset X) : Fin F.card ≃ {a : X // a ∈ F} :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm

/-- Finite-dimensional restriction `Matrix (Fin m) (Fin m) (Unitization ℂ A) → Matrix (Fin (m * |F|)) (Fin (m * |F|)) ℂ`. -/
noncomputable def restrictF {m : ℕ} (F : Finset X)
    (M : Matrix (Fin m) (Fin m) (Unitization ℂ (CompactAlg X))) :
    Matrix (Fin (m * F.card)) (Fin (m * F.card)) ℂ :=
  Matrix.of fun p q =>
    let ik := finProdFinEquiv.symm p
    let jl := finProdFinEquiv.symm q
    opEntry (repOp (M ik.1 jl.1)) (idxF F ik.2).1 (idxF F jl.2).1

lemma continuous_restrictF {m : ℕ} (F : Finset X) :
    Continuous (restrictF (X := X) (m := m) F) := by
  refine continuous_pi fun p => continuous_pi fun q => ?_
  simp only [restrictF, Matrix.of_apply, opEntry_repOp]
  set ik := finProdFinEquiv.symm p
  set jl := finProdFinEquiv.symm q
  have h1 : Continuous fun M : Matrix (Fin m) (Fin m) (Unitization ℂ (CompactAlg X)) =>
      if (idxF F ik.2).1 = (idxF F jl.2).1 then uA_fst (M ik.1 jl.1) else 0 := by
    by_cases h : (idxF F ik.2).1 = (idxF F jl.2).1
    · simp only [if_pos h]
      exact continuous_uA_fst.comp ((continuous_apply jl.1).comp (continuous_apply ik.1))
    · simp only [if_neg h]; exact continuous_const
  have h2 : Continuous fun M : Matrix (Fin m) (Fin m) (Unitization ℂ (CompactAlg X)) =>
      opEntry (uA_snd (M ik.1 jl.1)).toOp (idxF F ik.2).1 (idxF F jl.2).1 := by
    have hop : Continuous fun T : Hilb X →L[ℂ] Hilb X =>
        opEntry T (idxF F ik.2).1 (idxF F jl.2).1 := by
      unfold opEntry
      exact (coordCLM (idxF F ik.2).1).continuous.comp
        ((ContinuousLinearMap.apply ℂ (Hilb X) (basisVec (idxF F jl.2).1)).continuous)
    exact hop.comp (CompactAlg.continuous_toOp.comp
      (continuous_uA_snd.comp ((continuous_apply jl.1).comp (continuous_apply ik.1))))
  exact h1.add h2

lemma restrictF_mul_of_fixed {m : ℕ} (F : Finset X)
    {M N : Matrix (Fin m) (Fin m) (Unitization ℂ (CompactAlg X))}
    (hM : truncMat F M = M) (hN : truncMat F N = N) :
    restrictF F (M * N) = restrictF F M * restrictF F N := by
  refine Matrix.ext fun p q => ?_
  set ik := finProdFinEquiv.symm p
  set jl := finProdFinEquiv.symm q
  have hfixed_apply : ∀ (T : Unitization ℂ (CompactAlg X)), truncUnit F T = T →
      ∀ (a b : X), b ∈ F →
      opEntry (repOp T) a b = if a ∈ F then opEntry (repOp T) a b else 0 := by
    intro T hT a b hb
    by_cases ha : a ∈ F
    · rw [if_pos ha]
    · rw [if_neg ha, opEntry_repOp]
      have hab : a ≠ b := fun h => ha (h ▸ hb)
      rw [if_neg hab, zero_add]
      have htr : truncCompact F (uA_snd T) = uA_snd T := by
        have := congrArg uA_snd hT; rwa [uA_snd_truncUnit] at this
      rw [← htr, truncCompact_toOp, opEntry_eq]
      change ((finProj F ((uA_snd T).toOp (finProj F (basisVec b))) : Hilb X) a : ℂ) = 0
      rw [finProj_apply_coord, if_neg ha]
  have hprod_entry : ∀ (x y : Unitization ℂ (CompactAlg X)),
      truncUnit F x = x → truncUnit F y = y →
      ∀ (a b : X), a ∈ F → b ∈ F →
      opEntry (repOp (x * y)) a b =
        ∑ t : Fin F.card, opEntry (repOp x) a (idxF F t).1 * opEntry (repOp y) (idxF F t).1 b := by
    intro x y hx hy a b _ hb
    rw [map_mul, opEntry_eq]
    change (((repOp x) ((repOp y) (basisVec b)) : Hilb X) a : ℂ) = _
    have hy_in_F : finProj F ((repOp y) (basisVec b)) = (repOp y) (basisVec b) := by
      refine lp.ext (funext fun z => ?_)
      rw [finProj_apply_coord]
      have hz := hfixed_apply y hy z b hb
      rw [opEntry_eq] at hz
      exact hz.symm
    rw [← hy_in_F, finProj_apply, map_sum, lp_sum_apply]
    have hfinset : (∑ c ∈ F, (((repOp x) (((repOp y) (basisVec b) c : ℂ) • basisVec c) : Hilb X) a : ℂ)) =
        ∑ s : {z : X // z ∈ F}, (((repOp x) (((repOp y) (basisVec b) s.1 : ℂ) • basisVec s.1) : Hilb X) a : ℂ) :=
      (Finset.sum_coe_sort F _).symm
    rw [hfinset, ← (idxF F).sum_comp]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, opEntry_eq, opEntry_eq, mul_comm]
  simp only [restrictF, Matrix.of_apply, Matrix.mul_apply]
  have hsum_op : ∀ (s : Finset (Fin m)) (f : Fin m → Unitization ℂ (CompactAlg X)),
      opEntry (repOp (∑ r ∈ s, f r)) (idxF F ik.2).1 (idxF F jl.2).1 =
        ∑ r ∈ s, opEntry (repOp (f r)) (idxF F ik.2).1 (idxF F jl.2).1 := by
    intro s f
    rw [map_sum, opEntry_eq]
    simp only [FunLike.coe_sum, Finset.sum_apply, lp_sum_apply]
    refine Finset.sum_congr rfl fun r _ => (opEntry_eq _ _ _).symm
  rw [hsum_op]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hMr := hprod_entry (M ik.1 r) (N r jl.1)
    (by simpa [truncMat] using congrArg (fun A => A ik.1 r) hM)
    (by simpa [truncMat] using congrArg (fun A => A r jl.1) hN)
    (idxF F ik.2).1 (idxF F jl.2).1 (idxF F ik.2).2 (idxF F jl.2).2
  rw [hMr]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [ik, jl]

lemma restrictF_trace_eq {m : ℕ} (F : Finset X)
    (M : Matrix (Fin m) (Fin m) (Unitization ℂ (CompactAlg X))) :
    (restrictF F M).trace =
      (F.card : ℂ) * (M.map uA_fst).trace +
        ∑ i : Fin m, ∑ a ∈ F, opEntry (uA_snd (M i i)).toOp a a := by
  simp only [Matrix.trace, Matrix.diag, restrictF, Matrix.of_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, opEntry_repOp, ↓reduceIte, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_coe_sort F (fun a => opEntry (uA_snd (M i i)).toOp a a)]
  exact (idxF F).sum_comp (fun s : {a : X // a ∈ F} => opEntry (uA_snd (M i i)).toOp s.1 s.1)

lemma restrictF_trace_subset {m : ℕ} {F₁ F₂ : Finset X} (hsub : F₁ ⊆ F₂)
    {M : Matrix (Fin m) (Fin m) (Unitization ℂ (CompactAlg X))}
    (hfix : truncMat F₁ M = M) :
    (restrictF F₂ M).trace - (F₂.card : ℂ) * (M.map uA_fst).trace =
      (restrictF F₁ M).trace - (F₁.card : ℂ) * (M.map uA_fst).trace := by
  rw [restrictF_trace_eq F₂ M, restrictF_trace_eq F₁ M]
  simp only [add_sub_cancel_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (Finset.sum_subset hsub fun a _ ha => ?_).symm
  have htr : truncCompact F₁ (uA_snd (M i i)) = uA_snd (M i i) := by
    have := congrArg (fun A => uA_snd (A i i)) hfix
    simpa [truncMat, uA_snd_truncUnit] using this
  rw [← htr, truncCompact_toOp, opEntry_eq]
  change ((finProj F₁ ((uA_snd (M i i)).toOp (finProj F₁ (basisVec a))) : Hilb X) a : ℂ) = 0
  rw [finProj_apply_coord, if_neg ha]

/-- Unital `ℂ`-algebra embedding `M_m(ℂ) × M_{m|F|}(ℂ) → M_m(Unitization ℂ (CompactAlg X))`. -/
noncomputable def embedF {m : ℕ} (F : Finset X)
    (S : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin (m * F.card)) (Fin (m * F.card)) ℂ) :
    Matrix (Fin m) (Fin m) (Unitization ℂ (CompactAlg X)) :=
  Matrix.of fun i j =>
    Unitization.inl (S i j) +
      Unitization.inr (∑ k : Fin F.card, ∑ l : Fin F.card,
        (B (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) - if k = l then S i j else 0) •
          cMatUnit (idxF F k).1 (idxF F l).1)

lemma continuous_embedF {m : ℕ} (F : Finset X) :
    Continuous (fun p : Matrix (Fin m) (Fin m) ℂ × Matrix (Fin (m * F.card)) (Fin (m * F.card)) ℂ =>
      embedF (X := X) F p.1 p.2) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [embedF, Matrix.of_apply]
  have hfst : Continuous (fun p : Matrix (Fin m) (Fin m) ℂ × Matrix (Fin (m * F.card)) (Fin (m * F.card)) ℂ =>
      p.1 i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
  have h1 : Continuous fun p : Matrix (Fin m) (Fin m) ℂ × Matrix (Fin (m * F.card)) (Fin (m * F.card)) ℂ =>
      Unitization.inl (A := CompactAlg X) (p.1 i j) := by
    have heq : (fun p : Matrix (Fin m) (Fin m) ℂ × Matrix (Fin (m * F.card)) (Fin (m * F.card)) ℂ =>
        Unitization.inl (A := CompactAlg X) (p.1 i j)) =
        fun p => (p.1 i j) • (1 : Unitization ℂ (CompactAlg X)) := by
      funext p; rw [← Algebra.algebraMap_eq_smul_one]; rfl
    rw [heq]
    exact hfst.smul continuous_const
  have h2 : Continuous fun p : Matrix (Fin m) (Fin m) ℂ × Matrix (Fin (m * F.card)) (Fin (m * F.card)) ℂ =>
      ∑ k : Fin F.card, ∑ l : Fin F.card,
        (p.2 (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) - if k = l then p.1 i j else 0) •
          cMatUnit (idxF F k).1 (idxF F l).1 := by
    refine continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ => ?_
    have hc1 : Continuous fun p : Matrix (Fin m) (Fin m) ℂ × Matrix (Fin (m * F.card)) (Fin (m * F.card)) ℂ =>
        p.2 (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) :=
      (continuous_apply _).comp ((continuous_apply _).comp continuous_snd)
    have hc2 : Continuous fun p : Matrix (Fin m) (Fin m) ℂ × Matrix (Fin (m * F.card)) (Fin (m * F.card)) ℂ =>
        if k = l then p.1 i j else 0 := by
      by_cases h : k = l
      · simp only [if_pos h]; exact hfst
      · simp only [if_neg h]; exact continuous_const
    exact (hc1.sub hc2).smul continuous_const
  exact h1.add (Unitization.continuous_inr.comp h2)

lemma embedF_mul {m : ℕ} (F : Finset X)
    (S₁ S₂ : Matrix (Fin m) (Fin m) ℂ)
    (B₁ B₂ : Matrix (Fin (m * F.card)) (Fin (m * F.card)) ℂ) :
    embedF F S₁ B₁ * embedF F S₂ B₂ = embedF F (S₁ * S₂) (B₁ * B₂) := by
  refine Matrix.ext fun i j => ?_
  simp only [embedF, Matrix.mul_apply, Matrix.of_apply]
  have hterm : ∀ r : Fin m,
      (Unitization.inl (S₁ i r) + Unitization.inr (∑ k : Fin F.card, ∑ l : Fin F.card,
          (B₁ (finProdFinEquiv (i, k)) (finProdFinEquiv (r, l)) - if k = l then S₁ i r else 0) •
            cMatUnit (idxF F k).1 (idxF F l).1)) *
      (Unitization.inl (S₂ r j) + Unitization.inr (∑ k : Fin F.card, ∑ l : Fin F.card,
          (B₂ (finProdFinEquiv (r, k)) (finProdFinEquiv (j, l)) - if k = l then S₂ r j else 0) •
            cMatUnit (idxF F k).1 (idxF F l).1)) =
      Unitization.inl (S₁ i r * S₂ r j) +
        Unitization.inr (∑ k : Fin F.card, ∑ l : Fin F.card,
          ((∑ t : Fin F.card, B₁ (finProdFinEquiv (i, k)) (finProdFinEquiv (r, t)) *
              B₂ (finProdFinEquiv (r, t)) (finProdFinEquiv (j, l))) -
            if k = l then S₁ i r * S₂ r j else 0) •
            cMatUnit (idxF F k).1 (idxF F l).1) := by
    intro r
    set c₁ : Fin F.card → Fin F.card → ℂ :=
      fun k l => B₁ (finProdFinEquiv (i, k)) (finProdFinEquiv (r, l)) - if k = l then S₁ i r else 0
    set c₂ : Fin F.card → Fin F.card → ℂ :=
      fun k l => B₂ (finProdFinEquiv (r, k)) (finProdFinEquiv (j, l)) - if k = l then S₂ r j else 0
    rw [add_mul, mul_add, mul_add, ← Unitization.inl_mul, ← Unitization.inr_mul,
      Unitization.inl_mul_inr, Unitization.inr_mul_inl, add_assoc,
      ← Unitization.inr_add, ← Unitization.inr_add]
    congr 2
    have hmul_sum : (∑ k : Fin F.card, ∑ t : Fin F.card, c₁ k t • cMatUnit (idxF F k).1 (idxF F t).1) *
        (∑ t' : Fin F.card, ∑ l : Fin F.card, c₂ t' l • cMatUnit (idxF F t').1 (idxF F l).1) =
        ∑ k : Fin F.card, ∑ l : Fin F.card,
          (∑ t : Fin F.card, c₁ k t * c₂ t l) • cMatUnit (idxF F k).1 (idxF F l).1 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]
      have hinner : ∀ t : Fin F.card,
          (c₁ k t • cMatUnit (idxF F k).1 (idxF F t).1) *
            (∑ t' : Fin F.card, ∑ l : Fin F.card, c₂ t' l • cMatUnit (idxF F t').1 (idxF F l).1) =
          ∑ l : Fin F.card, (c₁ k t * c₂ t l) • cMatUnit (idxF F k).1 (idxF F l).1 := by
        intro t
        rw [Finset.mul_sum]
        rw [Finset.sum_eq_single t]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [smul_mul_smul_comm, cMatUnit_mul, if_pos rfl]
        · intro t' _ ht'
          rw [Finset.mul_sum]
          refine Finset.sum_eq_zero fun l _ => ?_
          have hne : (idxF F t).1 ≠ (idxF F t').1 := fun h =>
            ht' ((idxF F).injective (Subtype.ext h)).symm
          rw [smul_mul_smul_comm, cMatUnit_mul, if_neg hne, smul_zero]
        · intro h; exact (h (Finset.mem_univ t)).elim
      simp_rw [hinner]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_smul.symm
    rw [hmul_sum, Finset.smul_sum, Finset.smul_sum]
    simp_rw [Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib, ← add_smul]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    congr 1
    have hexpand : ∑ t : Fin F.card, c₁ k t * c₂ t l =
        (∑ t : Fin F.card, B₁ (finProdFinEquiv (i, k)) (finProdFinEquiv (r, t)) *
          B₂ (finProdFinEquiv (r, t)) (finProdFinEquiv (j, l))) -
        S₁ i r * B₂ (finProdFinEquiv (r, k)) (finProdFinEquiv (j, l)) -
        S₂ r j * B₁ (finProdFinEquiv (i, k)) (finProdFinEquiv (r, l)) +
        (if k = l then S₁ i r * S₂ r j else 0) := by
      have hterm_t : ∀ t : Fin F.card, c₁ k t * c₂ t l =
          B₁ (finProdFinEquiv (i, k)) (finProdFinEquiv (r, t)) *
            B₂ (finProdFinEquiv (r, t)) (finProdFinEquiv (j, l)) -
          (if k = t then S₁ i r * B₂ (finProdFinEquiv (r, t)) (finProdFinEquiv (j, l)) else 0) -
          (if t = l then B₁ (finProdFinEquiv (i, k)) (finProdFinEquiv (r, t)) * S₂ r j else 0) +
          (if k = t ∧ t = l then S₁ i r * S₂ r j else 0) := by
        intro t
        dsimp only [c₁, c₂]
        by_cases h1 : k = t <;> by_cases h2 : t = l
        · subst h1; subst h2; simp; ring
        · subst h1; simp [h2]; ring
        · subst h2; simp [h1]; ring
        · simp [h1, h2]
      simp_rw [hterm_t, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hs1 : (∑ t : Fin F.card, if k = t then S₁ i r * B₂ (finProdFinEquiv (r, t)) (finProdFinEquiv (j, l)) else 0) =
          S₁ i r * B₂ (finProdFinEquiv (r, k)) (finProdFinEquiv (j, l)) := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro t _ ht; simp [Ne.symm ht]
        · intro h; exact (h (Finset.mem_univ k)).elim
      have hs2 : (∑ t : Fin F.card, if t = l then B₁ (finProdFinEquiv (i, k)) (finProdFinEquiv (r, t)) * S₂ r j else 0) =
          S₂ r j * B₁ (finProdFinEquiv (i, k)) (finProdFinEquiv (r, l)) := by
        rw [Finset.sum_eq_single l]
        · simp [mul_comm]
        · intro t _ ht; simp [ht]
        · intro h; exact (h (Finset.mem_univ l)).elim
      have hs3 : (∑ t : Fin F.card, if k = t ∧ t = l then S₁ i r * S₂ r j else 0) =
          if k = l then S₁ i r * S₂ r j else 0 := by
        by_cases hkl : k = l
        · subst hkl
          rw [if_pos rfl, Finset.sum_eq_single k]
          · simp
          · intro t _ ht; simp [ht]
          · intro h; exact (h (Finset.mem_univ k)).elim
        · rw [if_neg hkl]
          refine Finset.sum_eq_zero fun t _ => ?_
          have hnot : ¬ (k = t ∧ t = l) := fun ⟨h1, h2⟩ => hkl (h1.trans h2)
          rw [if_neg hnot]
      rw [hs1, hs2, hs3]
    rw [hexpand]
    by_cases hkl : k = l
    · simp only [if_pos hkl]; ring
    · simp only [if_neg hkl]; ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  have hsum_inl : ∀ (s : Finset (Fin m)) (f : Fin m → ℂ),
      (∑ r ∈ s, Unitization.inl (A := CompactAlg X) (f r)) = Unitization.inl (∑ r ∈ s, f r) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, Unitization.inl_add]
  have hsum_inr : ∀ (s : Finset (Fin m)) (f : Fin m → CompactAlg X),
      (∑ r ∈ s, Unitization.inr (R := ℂ) (f r)) = Unitization.inr (∑ r ∈ s, f r) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, Unitization.inr_add]
  rw [hsum_inl, hsum_inr]
  congr 2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  rw [Finset.sum_sub_distrib, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  congr 1
  by_cases hkl : k = l <;> simp [hkl]

lemma embedF_one {m : ℕ} (F : Finset X) :
    embedF (X := X) (m := m) F 1 1 = 1 := by
  refine Matrix.ext fun i j => ?_
  simp only [embedF, Matrix.of_apply, Matrix.one_apply]
  have hzero : ∀ k l : Fin F.card,
      ((if finProdFinEquiv (i, k) = finProdFinEquiv (j, l) then (1 : ℂ) else 0) -
        if k = l then (if i = j then (1 : ℂ) else 0) else 0) = 0 := by
    intro k l
    by_cases hij : i = j <;> by_cases hkl : k = l <;> simp [hij, hkl]
  simp_rw [hzero, zero_smul, Finset.sum_const_zero, Unitization.inr_zero, add_zero]
  by_cases hij : i = j <;> simp [hij]

lemma embedF_truncMat {m : ℕ} (F : Finset X)
    (M : Matrix (Fin m) (Fin m) (Unitization ℂ (CompactAlg X))) :
    embedF F (M.map uA_fst) (restrictF F M) = truncMat F M := by
  refine Matrix.ext fun i j => ?_
  simp only [embedF, truncMat, truncUnit, Matrix.of_apply, Matrix.map_apply]
  congr 2
  rw [truncCompact_eq_sum]
  rw [← Finset.sum_coe_sort F]
  rw [← (idxF F).sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_coe_sort F]
  rw [← (idxF F).sum_comp]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  simp only [restrictF, Matrix.of_apply, Equiv.symm_apply_apply, opEntry_repOp]
  have hiff : ((idxF F k).1 = (idxF F l).1) ↔ (k = l) :=
    ⟨fun h => (idxF F).injective (Subtype.ext h), fun h => by subst h; rfl⟩
  by_cases hkl : k = l
  · rw [if_pos (hiff.mpr hkl), if_pos hkl]; ring
  · rw [if_neg (mt hiff.mp hkl), if_neg hkl]; ring

end FiniteBlockOps

end MO149377

-- === KTheoryCompact.lean ===
/-!
# K-Theory of the Compact Operator C*-Algebra `CompactAlg X`

Proves for any nonempty `[DecidableEq X]` type `X : Type u`:
1. `subsingleton_kGroup_compactAlg_one : Subsingleton (OMA.S_mo_149377.KGroup (CompactAlg X) 1)`;
2. `kGroupCompactAlgZeroEquivInt : OMA.S_mo_149377.KGroup (CompactAlg X) 0 ≃+ ℤ`;
3. `kGroup_compactAlg_equiv_complex : ∀ degree : Fin 2, Nonempty (KGroup (CompactAlg X) degree ≃+ KGroup ℂ degree)`.
-/

namespace MO149377

universe u

open OMA.S_mo_149377
open scoped BigOperators Matrix

section CompactK1

variable {X : Type u} [DecidableEq X]

private lemma isUnit_restrictF_of_fixed {m : ℕ} (F : Finset X)
    {M : Matrix (Fin m) (Fin m) (Unitization ℂ (CompactAlg X))}
    (hfix : truncMat F M = M) (hM : IsUnit M) :
    IsUnit (restrictF F M) := by
  rcases hM with ⟨u, hu⟩
  rw [Matrix.isUnit_iff_isUnit_det]
  by_contra hnot
  have hdet0 : (restrictF F M).det = 0 := by simpa [isUnit_iff_ne_zero] using hnot
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  -- Lift `v` to `w : Fin m → Hilb X` supported on `F`:
  let w : Fin m → Hilb X := fun j =>
    ∑ l : Fin F.card, v (finProdFinEquiv (j, l)) • basisVec (idxF F l).1
  -- Show `∑ j, repOp (M i j) (w j) = 0` for every `i : Fin m`:
  have hMw : ∀ i : Fin m, ∑ j : Fin m, repOp (M i j) (w j) = 0 := by
    intro i
    refine lp.ext (funext fun z => ?_)
    rw [lp_sum_apply]
    change (∑ j : Fin m, ((repOp (M i j) (w j) : Hilb X) z : ℂ)) = 0
    have hterm_j : ∀ j : Fin m, ((repOp (M i j) (w j) : Hilb X) z : ℂ) =
        ∑ l : Fin F.card, v (finProdFinEquiv (j, l)) * opEntry (repOp (M i j)) z (idxF F l).1 := by
      intro j
      dsimp only [w]
      rw [map_sum, lp_sum_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, opEntry_eq]
    simp_rw [hterm_j]
    by_cases hz : z ∈ F
    · let k : Fin F.card := (idxF F).symm ⟨z, hz⟩
      have hk : (idxF F k).1 = z := by simp [k]
      have hv_row := congrFun hv0 (finProdFinEquiv (i, k))
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hv_row
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type] at hv_row
      have heq : (∑ j : Fin m, ∑ l : Fin F.card,
            v (finProdFinEquiv (j, l)) * opEntry (repOp (M i j)) z (idxF F l).1) =
          ∑ j : Fin m, ∑ l : Fin F.card,
            restrictF F M (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) *
              v (finProdFinEquiv (j, l)) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
        simp only [restrictF, Matrix.of_apply, Equiv.symm_apply_apply, hk]
        ring
      rw [heq, hv_row]
    · refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => ?_
      have hMij : truncUnit F (M i j) = M i j := by
        simpa [truncMat] using congrArg (fun A => A i j) hfix
      have htr : truncCompact F (uA_snd (M i j)) = uA_snd (M i j) := by
        have := congrArg uA_snd hMij; rwa [uA_snd_truncUnit] at this
      have hop0 : opEntry (repOp (M i j)) z (idxF F l).1 = 0 := by
        rw [opEntry_repOp]
        have hne : z ≠ (idxF F l).1 := fun h => hz (h ▸ (idxF F l).2)
        rw [if_neg hne, zero_add, ← htr, truncCompact_toOp, opEntry_eq]
        change ((finProj F ((uA_snd (M i j)).toOp (finProj F (basisVec (idxF F l).1))) : Hilb X) z : ℂ) = 0
        rw [finProj_apply_coord, if_neg hz]
      rw [hop0, mul_zero]
  -- Left-multiply by `u.inv` via `repOp` to get `w = 0`:
  have hw0 : ∀ j : Fin m, w j = 0 := by
    intro j
    let V : Matrix (Fin m) (Fin m) (Unitization ℂ (CompactAlg X)) := u.inv
    have hinv : V * M = 1 := by dsimp only [V]; rw [← hu]; exact u.inv_val
    have hcalc : w j = ∑ i : Fin m, repOp (V j i) (∑ r : Fin m, repOp (M i r) (w r)) := by
      have h1 : (∑ i : Fin m, repOp (V j i) (∑ r : Fin m, repOp (M i r) (w r))) =
          ∑ r : Fin m, repOp ((V * M) j r) (w r) := by
        conv_lhs =>
          arg 2
          ext i
          rw [map_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hmul_sum : repOp ((V * M) j r) = ∑ i : Fin m, repOp (V j i * M i r) := by
          rw [Matrix.mul_apply, map_sum]
        rw [hmul_sum]
        have heval := map_sum (ContinuousLinearMap.apply ℂ (Hilb X) (w r)).toAddMonoidHom
          (fun i => repOp (V j i * M i r)) Finset.univ
        change ∑ i, repOp (V j i) (repOp (M i r) (w r)) =
          (ContinuousLinearMap.apply ℂ (Hilb X) (w r)).toAddMonoidHom (∑ i, repOp (V j i * M i r))
        rw [heval]
        refine Finset.sum_congr rfl fun i _ => ?_
        change repOp (V j i) (repOp (M i r) (w r)) = repOp (V j i * M i r) (w r)
        rw [map_mul]
        rfl
      rw [h1, hinv]
      rw [Finset.sum_eq_single j]
      · simp
      · intro r _ hrj; simp [Matrix.one_apply_ne (Ne.symm hrj)]
      · intro h; exact (h (Finset.mem_univ j)).elim
    rw [hcalc]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hMw i, map_zero]
  -- Extract `v = 0` from `w = 0`:
  apply hv_ne
  funext q
  rcases hq : finProdFinEquiv.symm q with ⟨j, l⟩
  have hq' : q = finProdFinEquiv (j, l) := by rw [← hq, Equiv.apply_symm_apply]
  rw [hq']
  have hwj := congrArg (fun u : Hilb X => (u (idxF F l).1 : ℂ)) (hw0 j)
  dsimp only [w] at hwj
  rw [lp_sum_apply] at hwj
  have hsum_single : (∑ t : Fin F.card, (((v (finProdFinEquiv (j, t)) • basisVec (idxF F t).1 : Hilb X)
      (idxF F l).1) : ℂ)) = v (finProdFinEquiv (j, l)) := by
    rw [Finset.sum_eq_single l]
    · rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, basisVec_apply, if_pos rfl, mul_one]
    · intro t _ htl
      have hne : (idxF F l).1 ≠ (idxF F t).1 := fun h =>
        htl ((idxF F).injective (Subtype.ext h)).symm
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, basisVec_apply, if_neg hne, mul_zero]
    · intro h; exact (h (Finset.mem_univ l)).elim
  rw [hsum_single] at hwj
  exact hwj

/-- `K_1(CompactAlg X) = 0`. -/
theorem subsingleton_kGroup_compactAlg_one : Subsingleton (KGroup (CompactAlg X) 1) := by
  have hall : ∀ g : KGroup (CompactAlg X) 1, g = 0 := by
    have heq : (AddMonoidHom.id (KGroup (CompactAlg X) 1)) =
        (0 : KGroup (CompactAlg X) 1 →+ KGroup (CompactAlg X) 1) := by
      refine kGroup_eq_of_kClass _ _ fun {m} x => ?_
      change kClass x = 0
      have hx_alg : IsUnit (MatAlg.mk x.val) := (MatAlg.isUnit_iff _).mpr x.2
      rcases hx_alg with ⟨u, hu⟩
      have hden : (0 : ℝ) < ‖u.inv‖ + 1 := by linarith [norm_nonneg u.inv]
      obtain ⟨F, hF⟩ := exists_truncMat_approx x.val (div_pos one_pos hden)
      -- Step 1: Linear homotopy from `x` to `truncMat F x.val` inside `GL_m(Unitization ℂ A)`:
      let seg : unitInterval → MatAlg m (Unitization ℂ (CompactAlg X)) := fun t =>
        ((1 - (t : ℝ) : ℝ) : ℂ) • MatAlg.mk x.val + ((t : ℝ) : ℂ) • MatAlg.mk (truncMat F x.val)
      have hseg_unit : ∀ t : unitInterval, IsUnit (seg t).toMatrix := by
        intro t
        rw [← MatAlg.isUnit_iff]
        have hfac : seg t = u.val * (1 + ((t : ℝ) : ℂ) • (u.inv * (MatAlg.mk (truncMat F x.val) - MatAlg.mk x.val))) := by
          dsimp only [seg]
          rw [mul_add, mul_one, mul_smul_comm, ← mul_assoc, u.val_inv, one_mul, hu, smul_sub]
          have hc : ((1 - (t : ℝ) : ℝ) : ℂ) = 1 - ((t : ℝ) : ℂ) := by push_cast; ring
          rw [hc, sub_smul, one_smul]
          abel
        rw [hfac]
        refine IsUnit.mul u.isUnit (isUnit_of_norm_sub_one_lt_one ?_)
        rw [add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_of_nonneg t.2.1]
        have hnorm1 : ‖u.inv * (MatAlg.mk (truncMat F x.val) - MatAlg.mk x.val)‖ ≤
            ‖u.inv‖ * ‖MatAlg.mk (truncMat F x.val) - MatAlg.mk x.val‖ := norm_mul_le _ _
        have hnorm2 : ‖u.inv‖ * ‖MatAlg.mk (truncMat F x.val) - MatAlg.mk x.val‖ < 1 := by
          by_cases hu0 : ‖u.inv‖ = 0
          · rw [hu0, zero_mul]; exact one_pos
          · have hpos : 0 < ‖u.inv‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0)
            calc ‖u.inv‖ * ‖MatAlg.mk (truncMat F x.val) - MatAlg.mk x.val‖
                < ‖u.inv‖ * (1 / (‖u.inv‖ + 1)) := mul_lt_mul_of_pos_left hF hpos
              _ < 1 := by rw [mul_one_div, div_lt_one hden]; linarith
        calc (t : ℝ) * ‖u.inv * (MatAlg.mk (truncMat F x.val) - MatAlg.mk x.val)‖
            ≤ 1 * ‖u.inv * (MatAlg.mk (truncMat F x.val) - MatAlg.mk x.val)‖ :=
              mul_le_mul_of_nonneg_right t.2.2 (norm_nonneg _)
          _ = ‖u.inv * (MatAlg.mk (truncMat F x.val) - MatAlg.mk x.val)‖ := one_mul _
          _ ≤ ‖u.inv‖ * ‖MatAlg.mk (truncMat F x.val) - MatAlg.mk x.val‖ := hnorm1
          _ < 1 := hnorm2
      have hseg_cont : Continuous seg :=
        ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)).smul
          continuous_const).add
        ((Complex.continuous_ofReal.comp continuous_subtype_val).smul continuous_const)
      let xTr : KMatrix (CompactAlg X) 1 m := ⟨truncMat F x.val, by
        have h1 := hseg_unit 1
        have heq1 : (seg 1).toMatrix = truncMat F x.val := by simp [seg]
        rwa [heq1] at h1⟩
      have hp1 : Path x xTr :=
        { toFun := fun t => ⟨(seg t).toMatrix, hseg_unit t⟩
          continuous_toFun := Continuous.subtype_mk (MatAlg.continuous_toMatrix.comp hseg_cont) hseg_unit
          source' := by apply Subtype.ext; simp [seg]
          target' := by apply Subtype.ext; simp [seg, xTr] }
      -- Step 2: Connect `xTr = embedF F S B` to `1` via `gl_path_to_one` on `S` and `B`:
      have hTr_fix : truncMat F xTr.val = xTr.val := truncMat_fixed_of_subset Finset.Subset.rfl x.val
      let S : Matrix (Fin m) (Fin m) ℂ := xTr.val.map uA_fst
      let B : Matrix (Fin (m * F.card)) (Fin (m * F.card)) ℂ := restrictF F xTr.val
      have hS : IsUnit S := matrix_map_isUnit uA_fst.toRingHom xTr.2
      have hB : IsUnit B := isUnit_restrictF_of_fixed F hTr_fix xTr.2
      obtain ⟨γS⟩ := gl_path_to_one S hS
      obtain ⟨γB⟩ := gl_path_to_one B hB
      have hembed_unit : ∀ (P : Matrix (Fin m) (Fin m) ℂ)
          (Q : Matrix (Fin (m * F.card)) (Fin (m * F.card)) ℂ),
          IsUnit P → IsUnit Q → IsUnit (embedF F P Q) := by
        rintro P Q ⟨uP, rfl⟩ ⟨uQ, rfl⟩
        refine ⟨⟨embedF F uP.val uQ.val, embedF F uP.inv uQ.inv, ?_, ?_⟩, rfl⟩
        · rw [embedF_mul, uP.val_inv, uQ.val_inv, embedF_one]
        · rw [embedF_mul, uP.inv_val, uQ.inv_val, embedF_one]
      let x1 : KMatrix (CompactAlg X) 1 m :=
        ⟨(1 : Matrix (Fin m) (Fin m) ℂ).map (algebraMap ℂ (Unitization ℂ (CompactAlg X))),
          matrix_map_isUnit (algebraMap ℂ (Unitization ℂ (CompactAlg X))) isUnit_one⟩
      have hγS_val : Continuous (fun t : unitInterval => (γS t).1) :=
        continuous_subtype_val.comp γS.continuous
      have hγB_val : Continuous (fun t : unitInterval => (γB t).1) :=
        continuous_subtype_val.comp γB.continuous
      have hp2 : Path xTr x1 :=
        { toFun := fun t => ⟨embedF F (γS t).1 (γB t).1, hembed_unit _ _ (γS t).2 (γB t).2⟩
          continuous_toFun := Continuous.subtype_mk
            ((continuous_embedF F).comp (hγS_val.prodMk hγB_val)) _
          source' := by
            apply Subtype.ext
            change embedF F (γS 0).1 (γB 0).1 = xTr.val
            simp only [Path.source, S, B]
            rw [embedF_truncMat, hTr_fix]
          target' := by
            apply Subtype.ext
            change embedF F (γS 1).1 (γB 1).1 = x1.val
            simp only [Path.target, embedF_one, x1]
            exact (Matrix.map_one (algebraMap ℂ (Unitization ℂ (CompactAlg X)))
              (map_zero _) (map_one _)).symm }
      rw [kClass_eq_of_path hp1, kClass_eq_of_path hp2]
      exact kClass_scalar x1 1 isUnit_one rfl
    intro g
    exact congrArg (fun f : KGroup (CompactAlg X) 1 →+ KGroup (CompactAlg X) 1 => f g) heq
  exact ⟨fun a b => by rw [hall a, hall b]⟩

end CompactK1

section CompactK0

variable {X : Type u} [DecidableEq X]

/-- Proximity radius around `A` ensuring `‖B^2 - B‖ < 1/4` whenever `A^2 = A` and `‖B - A‖ < proxRad A`. -/
noncomputable def proxRad {m : ℕ} (A : MatAlg m (Unitization ℂ (CompactAlg X))) : ℝ :=
  1 / (8 * (‖A‖ + 1))

lemma proxRad_pos {m : ℕ} (A : MatAlg m (Unitization ℂ (CompactAlg X))) : 0 < proxRad A := by
  unfold proxRad; positivity

lemma continuous_proxRad {m : ℕ} : Continuous (proxRad (X := X) (m := m)) := by
  unfold proxRad
  refine continuous_const.div (continuous_const.mul (continuous_norm.add continuous_const)) fun A => ?_
  positivity

/-- `F` is fine for idempotent `x` when `truncMat F x` lies within `proxRad x` of `x`. -/
def IsFine {m : ℕ} (F : Finset X) (x : KMatrix (CompactAlg X) 0 m) : Prop :=
  ‖MatAlg.mk (truncMat F x.val) - MatAlg.mk x.val‖ < proxRad (MatAlg.mk x.val)

lemma norm_truncMat_sub_subset_le {m : ℕ} {F₁ F₂ : Finset X} (hsub : F₁ ⊆ F₂)
    (M : Matrix (Fin m) (Fin m) (Unitization ℂ (CompactAlg X))) :
    ‖MatAlg.mk (truncMat F₂ M) - MatAlg.mk M‖ ≤
      2 * ‖MatAlg.mk (truncMat F₁ M) - MatAlg.mk M‖ := by
  rw [MatAlg.norm_def, MatAlg.norm_def]
  have hinf : ‖(MatAlg.mk (truncMat F₂ M) - MatAlg.mk M).toFun‖ ≤
      2 * ‖(MatAlg.mk (truncMat F₁ M) - MatAlg.mk M).toFun‖ := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro j
    change ‖truncUnit F₂ (M i j) - M i j‖ ≤ 2 * ‖(MatAlg.mk (truncMat F₁ M) - MatAlg.mk M).toFun‖
    rw [norm_truncUnit_sub]
    have htr : truncCompact F₂ (truncCompact F₁ (uA_snd (M i j))) = truncCompact F₁ (uA_snd (M i j)) := by
      have := congrArg (fun A => uA_snd (A i j)) (truncMat_fixed_of_subset hsub M)
      simpa [truncMat, uA_snd_truncUnit] using this
    have hsplit : truncCompact F₂ (uA_snd (M i j)) - uA_snd (M i j) =
        (truncCompact F₂ (uA_snd (M i j)) - truncCompact F₂ (truncCompact F₁ (uA_snd (M i j)))) +
        (truncCompact F₁ (uA_snd (M i j)) - uA_snd (M i j)) := by
      rw [htr]; abel
    have h1 : ‖truncCompact F₂ (uA_snd (M i j)) - truncCompact F₂ (truncCompact F₁ (uA_snd (M i j)))‖ ≤
        ‖truncCompact F₁ (uA_snd (M i j)) - uA_snd (M i j)‖ := by
      have h := norm_truncCompact_sub_le F₂ (uA_snd (M i j)) (truncCompact F₁ (uA_snd (M i j)))
      rwa [norm_sub_rev (uA_snd (M i j))] at h
    have h2 : ‖truncCompact F₁ (uA_snd (M i j)) - uA_snd (M i j)‖ ≤
        ‖(MatAlg.mk (truncMat F₁ M) - MatAlg.mk M).toFun‖ := by
      rw [← norm_truncUnit_sub]
      exact (norm_le_pi_norm ((MatAlg.mk (truncMat F₁ M) - MatAlg.mk M).toFun i) j).trans
        (norm_le_pi_norm (MatAlg.mk (truncMat F₁ M) - MatAlg.mk M).toFun i)
    rw [hsplit]
    calc ‖(truncCompact F₂ (uA_snd (M i j)) - truncCompact F₂ (truncCompact F₁ (uA_snd (M i j)))) +
            (truncCompact F₁ (uA_snd (M i j)) - uA_snd (M i j))‖
        ≤ ‖truncCompact F₂ (uA_snd (M i j)) - truncCompact F₂ (truncCompact F₁ (uA_snd (M i j)))‖ +
          ‖truncCompact F₁ (uA_snd (M i j)) - uA_snd (M i j)‖ := norm_add_le _ _
      _ ≤ 2 * ‖truncCompact F₁ (uA_snd (M i j)) - uA_snd (M i j)‖ := by linarith
      _ ≤ 2 * ‖(MatAlg.mk (truncMat F₁ M) - MatAlg.mk M).toFun‖ := by linarith
  have hscale : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by positivity
  nlinarith

/-- Continuous unital `ℂ`-algebra homomorphism `MatAlg m (Unitization ℂ A) →ₐ[ℂ] MatAlg m ℂ`. -/
noncomputable def mapFstAlg (m : ℕ) :
    MatAlg m (Unitization ℂ (CompactAlg X)) →ₐ[ℂ] MatAlg m ℂ where
  toFun A := ⟨A.toMatrix.map uA_fst⟩
  map_one' := MatAlg.ext (Matrix.ext fun i j => by
    simp only [MatAlg.toMatrix_one, Matrix.map_apply, Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij])
  map_mul' A B := MatAlg.ext (Matrix.ext fun i j => by
    simp [MatAlg.toMatrix_mul, Matrix.mul_apply, map_sum, map_mul])
  map_zero' := MatAlg.ext (Matrix.ext fun _ _ => map_zero (uA_fst (X := X)))
  map_add' A B := MatAlg.ext (Matrix.ext fun _ _ => map_add (uA_fst (X := X)) _ _)
  commutes' c := MatAlg.ext (Matrix.ext fun i j => by
    simp only [Matrix.map_apply]
    change uA_fst (algebraMap ℂ (Matrix (Fin m) (Fin m) (Unitization ℂ (CompactAlg X))) c i j) =
      algebraMap ℂ (Matrix (Fin m) (Fin m) ℂ) c i j
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    simp only [Matrix.smul_apply, Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij])

lemma continuous_mapFstAlg (m : ℕ) : Continuous (mapFstAlg (X := X) m) :=
  MatAlg.continuous_mk.comp
    (continuous_pi fun i => continuous_pi fun j =>
      continuous_uA_fst.comp ((continuous_apply j).comp ((continuous_apply i).comp
        MatAlg.continuous_toMatrix)))

lemma map_uA_fst_idemRetract {m : ℕ}
    {A : MatAlg m (Unitization ℂ (CompactAlg X))} (hA : ‖A * A - A‖ < 1 / 4)
    (hfst : A.toMatrix.map uA_fst * A.toMatrix.map uA_fst = A.toMatrix.map uA_fst) :
    (idemRetract A).toMatrix.map uA_fst = A.toMatrix.map uA_fst := by
  have h1 := map_idemRetract (mapFstAlg (X := X) m) (continuous_mapFstAlg m) hA
  have hid : mapFstAlg (X := X) m A * mapFstAlg (X := X) m A = mapFstAlg (X := X) m A :=
    MatAlg.ext hfst
  rw [idemRetract_of_idem hid] at h1
  exact congrArg MatAlg.toMatrix h1

lemma isFine_sq_sub {m : ℕ} {F : Finset X} {x : KMatrix (CompactAlg X) 0 m} (hF : IsFine F x) :
    ‖MatAlg.mk (truncMat F x.val) * MatAlg.mk (truncMat F x.val) - MatAlg.mk (truncMat F x.val)‖ < 1 / 4 := by
  have hxsq : x.val * x.val = x.val := x.2
  exact norm_sq_sub_lt_quarter (MatAlg.ext hxsq) hF

lemma restrictF_idem_of_fine {m : ℕ} {F : Finset X} {x : KMatrix (CompactAlg X) 0 m} (hF : IsFine F x) :
    let e := idemRetract (MatAlg.mk (truncMat F x.val))
    restrictF F e.toMatrix * restrictF F e.toMatrix = restrictF F e.toMatrix := by
  intro e
  have hsq : ‖MatAlg.mk (truncMat F x.val) * MatAlg.mk (truncMat F x.val) -
      MatAlg.mk (truncMat F x.val)‖ < 1 / 4 := isFine_sq_sub hF
  have he_sq : e.toMatrix * e.toMatrix = e.toMatrix := congrArg MatAlg.toMatrix (idemRetract_sq hsq)
  have he_fix : truncMat F e.toMatrix = e.toMatrix :=
    truncMat_idemRetract F _ (truncMat_fixed_of_subset Finset.Subset.rfl x.val) hsq
  rw [← restrictF_mul_of_fixed F he_fix he_fix, he_sq]

/-- Finite-cutoff Fredholm index `rank(restrictF F (idemRetract (truncMat F x))) - |F| * rank(uA_fst x)`. -/
noncomputable def indF {m : ℕ} (F : Finset X) (x : KMatrix (CompactAlg X) 0 m) (hF : IsFine F x) : ℤ :=
  (idemRank (restrictF F (idemRetract (MatAlg.mk (truncMat F x.val))).toMatrix)
      (restrictF_idem_of_fine hF) : ℤ) -
    (F.card : ℤ) * (idemRank (x.val.map uA_fst) (matrix_map_idem uA_fst.toRingHom x.2) : ℤ)

lemma indF_subset {m : ℕ} {F₁ F₂ : Finset X} (hsub : F₁ ⊆ F₂)
    (x : KMatrix (CompactAlg X) 0 m) (h₁ : IsFine F₁ x) (h₂ : IsFine F₂ x) :
    indF F₁ x h₁ = indF F₂ x h₂ := by
  let a : unitInterval → MatAlg m (Unitization ℂ (CompactAlg X)) := fun t =>
    ((1 - (t : ℝ) : ℝ) : ℂ) • MatAlg.mk (truncMat F₁ x.val) +
      ((t : ℝ) : ℂ) • MatAlg.mk (truncMat F₂ x.val)
  have ha_cont : Continuous a :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)).smul
      continuous_const).add
    ((Complex.continuous_ofReal.comp continuous_subtype_val).smul continuous_const)
  have ha_close : ∀ t : unitInterval, ‖a t - MatAlg.mk x.val‖ < proxRad (MatAlg.mk x.val) := by
    intro t
    have hsplit : a t - MatAlg.mk x.val =
        ((1 - (t : ℝ) : ℝ) : ℂ) • (MatAlg.mk (truncMat F₁ x.val) - MatAlg.mk x.val) +
        ((t : ℝ) : ℂ) • (MatAlg.mk (truncMat F₂ x.val) - MatAlg.mk x.val) := by
      dsimp only [a]
      rw [smul_sub, smul_sub]
      have hsum1 : ((1 - (t : ℝ) : ℝ) : ℂ) • MatAlg.mk x.val + ((t : ℝ) : ℂ) • MatAlg.mk x.val =
          MatAlg.mk x.val := by
        rw [← add_smul]
        have : ((1 - (t : ℝ) : ℝ) : ℂ) + ((t : ℝ) : ℂ) = 1 := by push_cast; ring
        rw [this, one_smul]
      calc ((1 - (t : ℝ) : ℝ) : ℂ) • MatAlg.mk (truncMat F₁ x.val) +
              ((t : ℝ) : ℂ) • MatAlg.mk (truncMat F₂ x.val) - MatAlg.mk x.val
          = ((1 - (t : ℝ) : ℝ) : ℂ) • MatAlg.mk (truncMat F₁ x.val) +
              ((t : ℝ) : ℂ) • MatAlg.mk (truncMat F₂ x.val) -
              (((1 - (t : ℝ) : ℝ) : ℂ) • MatAlg.mk x.val + ((t : ℝ) : ℂ) • MatAlg.mk x.val) := by
            rw [hsum1]
        _ = _ := by abel
    rw [hsplit]
    have ht0 : (0 : ℝ) ≤ t := t.2.1
    have ht1 : (0 : ℝ) ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
    have htri : ‖((1 - (t : ℝ) : ℝ) : ℂ) • (MatAlg.mk (truncMat F₁ x.val) - MatAlg.mk x.val) +
          ((t : ℝ) : ℂ) • (MatAlg.mk (truncMat F₂ x.val) - MatAlg.mk x.val)‖ ≤
        (1 - (t : ℝ)) * ‖MatAlg.mk (truncMat F₁ x.val) - MatAlg.mk x.val‖ +
          (t : ℝ) * ‖MatAlg.mk (truncMat F₂ x.val) - MatAlg.mk x.val‖ := by
      calc _ ≤ ‖((1 - (t : ℝ) : ℝ) : ℂ) • (MatAlg.mk (truncMat F₁ x.val) - MatAlg.mk x.val)‖ +
              ‖((t : ℝ) : ℂ) • (MatAlg.mk (truncMat F₂ x.val) - MatAlg.mk x.val)‖ := norm_add_le _ _
        _ = (1 - (t : ℝ)) * ‖MatAlg.mk (truncMat F₁ x.val) - MatAlg.mk x.val‖ +
            (t : ℝ) * ‖MatAlg.mk (truncMat F₂ x.val) - MatAlg.mk x.val‖ := by
            rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg ht1, Real.norm_of_nonneg ht0]
    have hlt : (1 - (t : ℝ)) * ‖MatAlg.mk (truncMat F₁ x.val) - MatAlg.mk x.val‖ +
        (t : ℝ) * ‖MatAlg.mk (truncMat F₂ x.val) - MatAlg.mk x.val‖ < proxRad (MatAlg.mk x.val) := by
      have h1' : ‖MatAlg.mk (truncMat F₁ x.val) - MatAlg.mk x.val‖ < proxRad (MatAlg.mk x.val) := h₁
      have h2' : ‖MatAlg.mk (truncMat F₂ x.val) - MatAlg.mk x.val‖ < proxRad (MatAlg.mk x.val) := h₂
      by_cases ht : (t : ℝ) = 0
      · rw [ht]; linarith
      · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm ht)
        have ha1 : (1 - (t : ℝ)) * ‖MatAlg.mk (truncMat F₁ x.val) - MatAlg.mk x.val‖ ≤
            (1 - (t : ℝ)) * proxRad (MatAlg.mk x.val) := mul_le_mul_of_nonneg_left h1'.le ht1
        have ha2 : (t : ℝ) * ‖MatAlg.mk (truncMat F₂ x.val) - MatAlg.mk x.val‖ <
            (t : ℝ) * proxRad (MatAlg.mk x.val) := mul_lt_mul_of_pos_left h2' htpos
        linarith
    linarith
  have ha_sq : ∀ t : unitInterval, ‖a t * a t - a t‖ < 1 / 4 := by
    have hxsq : x.val * x.val = x.val := x.2
    exact fun t => norm_sq_sub_lt_quarter (MatAlg.ext hxsq) (ha_close t)
  have ha_fix2 : ∀ t : unitInterval, truncMat F₂ (a t).toMatrix = (a t).toMatrix := by
    intro t
    refine Matrix.ext fun i j => ?_
    change truncUnit F₂ (((1 - (t : ℝ) : ℝ) : ℂ) • truncUnit F₁ (x.val i j) +
        ((t : ℝ) : ℂ) • truncUnit F₂ (x.val i j)) =
      ((1 - (t : ℝ) : ℝ) : ℂ) • truncUnit F₁ (x.val i j) +
        ((t : ℝ) : ℂ) • truncUnit F₂ (x.val i j)
    rw [truncUnit_add, truncUnit_smul, truncUnit_smul]
    have h1 := congrArg (fun M => M i j) (truncMat_fixed_of_subset hsub x.val)
    have h2 := congrArg (fun M => M i j) (truncMat_fixed_of_subset (Finset.Subset.refl F₂) x.val)
    simp only [truncMat, Matrix.map_apply] at h1 h2
    rw [h1, h2]
  have he_fix2 : ∀ t : unitInterval,
      truncMat F₂ (idemRetract (a t)).toMatrix = (idemRetract (a t)).toMatrix :=
    fun t => truncMat_idemRetract F₂ (a t) (ha_fix2 t) (ha_sq t)
  have he_idem2 : ∀ t : unitInterval,
      restrictF F₂ (idemRetract (a t)).toMatrix * restrictF F₂ (idemRetract (a t)).toMatrix =
        restrictF F₂ (idemRetract (a t)).toMatrix := by
    intro t
    rw [← restrictF_mul_of_fixed F₂ (he_fix2 t) (he_fix2 t)]
    exact congrArg (restrictF F₂) (congrArg MatAlg.toMatrix (idemRetract_sq (ha_sq t)))
  have he_cont : Continuous (fun t : unitInterval => idemRetract (a t)) :=
    continuousOn_idemRetract.comp_continuous ha_cont ha_sq
  let γ : Path (⟨restrictF F₂ (idemRetract (a 0)).toMatrix, he_idem2 0⟩ :
      {M : Matrix (Fin (m * F₂.card)) (Fin (m * F₂.card)) ℂ // M * M = M})
      ⟨restrictF F₂ (idemRetract (a 1)).toMatrix, he_idem2 1⟩ :=
    { toFun := fun t => ⟨restrictF F₂ (idemRetract (a t)).toMatrix, he_idem2 t⟩
      continuous_toFun := Continuous.subtype_mk
        ((continuous_restrictF F₂).comp (MatAlg.continuous_toMatrix.comp he_cont)) he_idem2
      source' := rfl
      target' := rfl }
  have htr_path : (restrictF F₂ (idemRetract (a 0)).toMatrix).trace =
      (restrictF F₂ (idemRetract (a 1)).toMatrix).trace := path_idem_trace_eq γ
  have ha0 : a 0 = MatAlg.mk (truncMat F₁ x.val) := by
    apply MatAlg.ext; simp [a]
  have ha1 : a 1 = MatAlg.mk (truncMat F₂ x.val) := by
    apply MatAlg.ext; simp [a]
  rw [ha0, ha1] at htr_path
  set e₁ := idemRetract (MatAlg.mk (truncMat F₁ x.val))
  set e₂ := idemRetract (MatAlg.mk (truncMat F₂ x.val))
  have he₁_fix1 : truncMat F₁ e₁.toMatrix = e₁.toMatrix :=
    truncMat_idemRetract F₁ _ (truncMat_fixed_of_subset Finset.Subset.rfl x.val) (isFine_sq_sub h₁)
  have htr_sub := restrictF_trace_subset hsub he₁_fix1
  have he₁_fst : e₁.toMatrix.map uA_fst = x.val.map uA_fst := by
    have htr_fst : (truncMat F₁ x.val).map uA_fst = x.val.map uA_fst :=
      Matrix.ext fun i j => by simp [truncMat, uA_fst_truncUnit]
    have hmap := map_uA_fst_idemRetract (isFine_sq_sub h₁)
      (by rw [htr_fst]; exact matrix_map_idem uA_fst.toRingHom x.2)
    rwa [htr_fst] at hmap
  rw [he₁_fst, htr_path] at htr_sub
  -- Convert the complex trace identity to an integer equality:
  have hC : ((indF F₂ x h₂ : ℤ) : ℂ) = ((indF F₁ x h₁ : ℤ) : ℂ) := by
    unfold indF
    push_cast
    rw [← idemRank_spec (restrictF F₂ e₂.toMatrix) (restrictF_idem_of_fine h₂),
      ← idemRank_spec (restrictF F₁ e₁.toMatrix) (restrictF_idem_of_fine h₁),
      ← idemRank_spec (x.val.map uA_fst) (matrix_map_idem uA_fst.toRingHom x.2)]
    exact htr_sub
  exact_mod_cast hC.symm

lemma indF_eq {m : ℕ} {F₁ F₂ : Finset X} (x : KMatrix (CompactAlg X) 0 m)
    (h₁ : IsFine F₁ x) (h₂ : IsFine F₂ x) :
    indF F₁ x h₁ = indF F₂ x h₂ := by
  obtain ⟨F₃, hF₃⟩ := exists_truncMat_approx x.val (half_pos (proxRad_pos (MatAlg.mk x.val)))
  let F₄ : Finset X := F₁ ∪ F₂ ∪ F₃
  have h₄ : IsFine F₄ x := by
    have hsub3 : F₃ ⊆ F₄ := Finset.subset_union_right
    have hle := norm_truncMat_sub_subset_le hsub3 x.val
    unfold IsFine
    linarith
  have h14 := indF_subset (Finset.subset_union_left.trans Finset.subset_union_left) x h₁ h₄
  have h24 := indF_subset (Finset.subset_union_right.trans Finset.subset_union_left) x h₂ h₄
  rw [h14, h24]

/-- Well-defined Fredholm index `KMatrix (CompactAlg X) 0 m → ℤ`. -/
noncomputable def indA {m : ℕ} (x : KMatrix (CompactAlg X) 0 m) : ℤ :=
  indF (Classical.choose (exists_truncMat_approx x.val (proxRad_pos (MatAlg.mk x.val)))) x
    (Classical.choose_spec (exists_truncMat_approx x.val (proxRad_pos (MatAlg.mk x.val))))

lemma indA_eq_indF {m : ℕ} (F : Finset X) (x : KMatrix (CompactAlg X) 0 m) (hF : IsFine F x) :
    indA x = indF F x hF :=
  indF_eq x _ hF

lemma indA_eq_of_path {m : ℕ} {x y : KMatrix (CompactAlg X) 0 m} (p : Path x y) :
    indA x = indA y := by
  have hcont : Continuous (fun t : unitInterval => (indA (p t) : ℝ)) := by
    rw [continuous_iff_continuousAt]
    intro t₀
    obtain ⟨F, hF⟩ := exists_truncMat_approx (p t₀).val (proxRad_pos (MatAlg.mk (p t₀).val))
    have hp_alg : Continuous (fun t : unitInterval => MatAlg.mk (p t).val) :=
      MatAlg.continuous_mk.comp (continuous_subtype_val.comp p.continuous)
    have htr_alg : Continuous (fun t : unitInterval => MatAlg.mk (truncMat F (p t).val)) :=
      MatAlg.continuous_mk.comp ((continuous_truncMat F).comp (continuous_subtype_val.comp p.continuous))
    have hopen : IsOpen {t : unitInterval | IsFine F (p t)} := by
      change IsOpen {t : unitInterval |
        ‖MatAlg.mk (truncMat F (p t).val) - MatAlg.mk (p t).val‖ < proxRad (MatAlg.mk (p t).val)}
      exact isOpen_lt (continuous_norm.comp (htr_alg.sub hp_alg)) (continuous_proxRad.comp hp_alg)
    have ht₀_mem : t₀ ∈ {t : unitInterval | IsFine F (p t)} := hF
    -- Define the continuous real-valued trace function on the open neighborhood:
    let g : unitInterval → ℝ := fun t =>
      ((restrictF F (idemRetract (MatAlg.mk (truncMat F (p t).val))).toMatrix).trace).re -
        (F.card : ℝ) * (((p t).val.map uA_fst).trace).re
    have hg_contAt : ContinuousAt g t₀ := by
      have hre_idem : ContinuousOn
          (fun t : unitInterval =>
            ((restrictF F (idemRetract (MatAlg.mk (truncMat F (p t).val))).toMatrix).trace).re)
          {t : unitInterval | IsFine F (p t)} := by
        have hmaps : Set.MapsTo (fun t : unitInterval => MatAlg.mk (truncMat F (p t).val))
            {t : unitInterval | IsFine F (p t)} {A | ‖A * A - A‖ < 1 / 4} :=
          fun t ht => isFine_sq_sub ht
        have hidem_on : ContinuousOn
            (fun t : unitInterval => idemRetract (MatAlg.mk (truncMat F (p t).val)))
            {t : unitInterval | IsFine F (p t)} :=
          continuousOn_idemRetract.comp htr_alg.continuousOn hmaps
        have hmat_on : ContinuousOn
            (fun t : unitInterval => restrictF F (idemRetract (MatAlg.mk (truncMat F (p t).val))).toMatrix)
            {t : unitInterval | IsFine F (p t)} :=
          (continuous_restrictF F).comp_continuousOn (MatAlg.continuous_toMatrix.comp_continuousOn hidem_on)
        have htr_cont : Continuous (fun M : Matrix (Fin (m * F.card)) (Fin (m * F.card)) ℂ => M.trace.re) :=
          Complex.continuous_re.comp (continuous_finsetSum _ fun i _ =>
            (continuous_apply i).comp (continuous_apply i))
        exact htr_cont.comp_continuousOn hmat_on
      have hre_fst : Continuous (fun t : unitInterval => (((p t).val.map uA_fst).trace).re) := by
        have hp_val : Continuous (fun t : unitInterval => (p t).val) :=
          continuous_subtype_val.comp p.continuous
        exact Complex.continuous_re.comp (continuous_finsetSum _ fun i _ =>
          continuous_uA_fst.comp ((continuous_apply i).comp ((continuous_apply i).comp hp_val)))
      exact (hre_idem.continuousAt (hopen.mem_nhds ht₀_mem)).sub
        (continuous_const.mul hre_fst).continuousAt
    have hev : (fun t : unitInterval => (indA (p t) : ℝ)) =ᶠ[nhds t₀] g := by
      filter_upwards [hopen.mem_nhds ht₀_mem] with t ht
      rw [indA_eq_indF F (p t) ht]
      unfold indF g
      push_cast
      have h1 := idemRank_spec (restrictF F (idemRetract (MatAlg.mk (truncMat F (p t).val))).toMatrix)
        (restrictF_idem_of_fine ht)
      have h2 := idemRank_spec ((p t).val.map uA_fst) (matrix_map_idem uA_fst.toRingHom (p t).2)
      have h1r : ((restrictF F (idemRetract (MatAlg.mk (truncMat F (p t).val))).toMatrix).trace).re =
          (idemRank (restrictF F (idemRetract (MatAlg.mk (truncMat F (p t).val))).toMatrix)
            (restrictF_idem_of_fine ht) : ℝ) := by
        rw [h1]; simp
      have h2r : (((p t).val.map uA_fst).trace).re =
          (idemRank ((p t).val.map uA_fst) (matrix_map_idem uA_fst.toRingHom (p t).2) : ℝ) := by
        rw [h2]; simp
      rw [h1r, h2r]
    exact hg_contAt.congr hev.symm
  have heq := continuous_int_val_const hcont (fun t => ⟨indA (p t), rfl⟩)
  simp only [Path.source, Path.target] at heq
  exact_mod_cast heq

private lemma idemRetract_fromBlocks {m n : ℕ}
    {A : MatAlg m (Unitization ℂ (CompactAlg X))}
    {B : MatAlg n (Unitization ℂ (CompactAlg X))}
    (hA : ‖A * A - A‖ < 1 / 4) (hB : ‖B * B - B‖ < 1 / 4)
    {C : MatAlg (m + n) (Unitization ℂ (CompactAlg X))}
    (hC : C.toMatrix = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks A.toMatrix 0 0 B.toMatrix))
    (_hCsq : ‖C * C - C‖ < 1 / 4) :
    (idemRetract C).toMatrix =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (idemRetract A).toMatrix 0 0 (idemRetract B).toMatrix) := by
  let blk : MatAlg m (Unitization ℂ (CompactAlg X)) → MatAlg n (Unitization ℂ (CompactAlg X)) →
      MatAlg (m + n) (Unitization ℂ (CompactAlg X)) := fun P Q =>
    ⟨Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks P.toMatrix 0 0 Q.toMatrix)⟩
  have hblk_one : blk 1 1 = 1 := MatAlg.ext (Matrix.ext fun i j => by
    simp only [blk, MatAlg.toMatrix_one, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
    rcases hi : finSumFinEquiv.symm i with a | a <;> rcases hj : finSumFinEquiv.symm j with b | b
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab
        have hij : i = j := finSumFinEquiv.symm.injective (hi.trans hj.symm)
        simp [hij]
      · have hij : i ≠ j := fun h => by subst h; rw [hi] at hj; exact hab (Sum.inl.inj hj)
        simp [hab, hij]
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      have hij : i ≠ j := fun h => by subst h; simp [hi] at hj
      simp [hij]
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      have hij : i ≠ j := fun h => by subst h; simp [hi] at hj
      simp [hij]
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab
        have hij : i = j := finSumFinEquiv.symm.injective (hi.trans hj.symm)
        simp [hij]
      · have hij : i ≠ j := fun h => by subst h; rw [hi] at hj; exact hab (Sum.inr.inj hj)
        simp [hab, hij])
  have hblk_add : ∀ P₁ P₂ Q₁ Q₂, blk (P₁ + P₂) (Q₁ + Q₂) = blk P₁ Q₁ + blk P₂ Q₂ :=
    fun _ _ _ _ => MatAlg.ext (Matrix.ext fun i j => by
      simp only [blk, MatAlg.toMatrix_add, Matrix.add_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp)
  have hblk_sub : ∀ P₁ P₂ Q₁ Q₂, blk (P₁ - P₂) (Q₁ - Q₂) = blk P₁ Q₁ - blk P₂ Q₂ :=
    fun _ _ _ _ => MatAlg.ext (Matrix.ext fun i j => by
      simp only [blk, MatAlg.toMatrix_sub, Matrix.sub_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp)
  have hblk_smul : ∀ (c : ℂ) P Q, blk (c • P) (c • Q) = c • blk P Q :=
    fun _ _ _ => MatAlg.ext (Matrix.ext fun i j => by
      simp only [blk, MatAlg.toMatrix_smul, Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp)
  have hblk_mul : ∀ P₁ P₂ Q₁ Q₂, blk P₁ Q₁ * blk P₂ Q₂ = blk (P₁ * P₂) (Q₁ * Q₂) :=
    fun _ _ _ _ => MatAlg.ext (by
      change Matrix.reindex finSumFinEquiv finSumFinEquiv _ *
          Matrix.reindex finSumFinEquiv finSumFinEquiv _ = _
      rw [reindex_mul_reindex, Matrix.fromBlocks_multiply]
      simp [blk, Matrix.reindex_apply]
      rfl)
  have hblk_pow : ∀ P Q (k : ℕ), blk P Q ^ k = blk (P ^ k) (Q ^ k) := by
    intro P Q k
    induction k with
    | zero => simpa using hblk_one.symm
    | succ k ih => rw [pow_succ, pow_succ, pow_succ, ih, hblk_mul]
  let blkL : MatAlg m (Unitization ℂ (CompactAlg X)) →+ MatAlg (m + n) (Unitization ℂ (CompactAlg X)) :=
    { toFun := fun P => blk P 0
      map_zero' := MatAlg.ext (Matrix.ext fun i j => by
        simp only [blk, MatAlg.toMatrix_zero, Matrix.reindex_apply, Matrix.submatrix_apply]
        cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp)
      map_add' := fun P₁ P₂ => by simpa using hblk_add P₁ P₂ 0 0 }
  let blkR : MatAlg n (Unitization ℂ (CompactAlg X)) →+ MatAlg (m + n) (Unitization ℂ (CompactAlg X)) :=
    { toFun := fun Q => blk 0 Q
      map_zero' := MatAlg.ext (Matrix.ext fun i j => by
        simp only [blk, MatAlg.toMatrix_zero, Matrix.reindex_apply, Matrix.submatrix_apply]
        cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp)
      map_add' := fun Q₁ Q₂ => by simpa using hblk_add 0 0 Q₁ Q₂ }
  have hblkL_cont : Continuous blkL := by
    refine MatAlg.continuous_mk.comp (continuous_pi fun i => continuous_pi fun j => ?_)
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    cases hi : finSumFinEquiv.symm i <;> cases hj : finSumFinEquiv.symm j
    · simp only [Matrix.fromBlocks_apply₁₁]
      exact (continuous_apply _).comp ((continuous_apply _).comp MatAlg.continuous_toMatrix)
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]; exact continuous_const
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]; exact continuous_const
    · simp only [Matrix.fromBlocks_apply₂₂, MatAlg.toMatrix_zero, Matrix.zero_apply]; exact continuous_const
  have hblkR_cont : Continuous blkR := by
    refine MatAlg.continuous_mk.comp (continuous_pi fun i => continuous_pi fun j => ?_)
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    cases hi : finSumFinEquiv.symm i <;> cases hj : finSumFinEquiv.symm j
    · simp only [Matrix.fromBlocks_apply₁₁, MatAlg.toMatrix_zero, Matrix.zero_apply]; exact continuous_const
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]; exact continuous_const
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]; exact continuous_const
    · simp only [Matrix.fromBlocks_apply₂₂]
      exact (continuous_apply _).comp ((continuous_apply _).comp MatAlg.continuous_toMatrix)
  have hblk_split : ∀ P Q, blk P Q = blkL P + blkR Q := fun P Q => by
    have := hblk_add P 0 0 Q
    simpa [blkL, blkR] using this
  have hC_eq : C = blk A B := MatAlg.ext hC
  set dA := (4 : ℂ) • (A - A * A)
  set dB := (4 : ℂ) • (B - B * B)
  set dC := (4 : ℂ) • (C - C * C)
  have hdA : ‖dA‖ < 1 := by
    dsimp only [dA]; rw [norm_smul, norm_sub_rev, show ‖(4 : ℂ)‖ = 4 by norm_num]; linarith
  have hdB : ‖dB‖ < 1 := by
    dsimp only [dB]; rw [norm_smul, norm_sub_rev, show ‖(4 : ℂ)‖ = 4 by norm_num]; linarith
  have hdC_eq : dC = blk dA dB := by
    dsimp only [dC, dA, dB]; rw [hC_eq, hblk_mul, ← hblk_sub, ← hblk_smul]
  have hinv_eq : invSqrtSeries dC = blk (invSqrtSeries dA) (invSqrtSeries dB) := by
    rw [hblk_split]
    have hL := (summable_invSqrtSeries hdA).hasSum.map blkL hblkL_cont
    have hR := (summable_invSqrtSeries hdB).hasSum.map blkR hblkR_cont
    have hLR := hL.add hR
    have hterm : ∀ k : ℕ, (blkL ((binomHalf k : ℂ) • dA ^ k) + blkR ((binomHalf k : ℂ) • dB ^ k)) =
        (binomHalf k : ℂ) • dC ^ k := by
      intro k
      rw [← hblk_split, hblk_smul, ← hblk_pow, ← hdC_eq]
    have hLR' : HasSum (fun k : ℕ => (binomHalf k : ℂ) • dC ^ k)
        (blkL (invSqrtSeries dA) + blkR (invSqrtSeries dB)) :=
      hLR.congr_fun fun k => (hterm k).symm
    exact hLR'.tsum_eq
  have hidem : idemRetract C = blk (idemRetract A) (idemRetract B) := by
    unfold idemRetract
    change (1 / 2 : ℂ) • (1 + ((2 : ℂ) • C - 1) * invSqrtSeries dC) =
      blk ((1 / 2 : ℂ) • (1 + ((2 : ℂ) • A - 1) * invSqrtSeries dA))
        ((1 / 2 : ℂ) • (1 + ((2 : ℂ) • B - 1) * invSqrtSeries dB))
    rw [hC_eq, hinv_eq, ← hblk_one, ← hblk_smul, ← hblk_sub, hblk_mul, ← hblk_add, ← hblk_smul]
  exact congrArg MatAlg.toMatrix hidem

lemma indA_blockSum {m n : ℕ} (x : KMatrix (CompactAlg X) 0 m) (y : KMatrix (CompactAlg X) 0 n)
    (z : KMatrix (CompactAlg X) 0 (m + n))
    (h : z.val = Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks x.val 0 0 y.val)) :
    indA z = indA x + indA y := by
  obtain ⟨Fx, hFx⟩ := exists_truncMat_approx x.val (half_pos (proxRad_pos (MatAlg.mk x.val)))
  obtain ⟨Fy, hFy⟩ := exists_truncMat_approx y.val (half_pos (proxRad_pos (MatAlg.mk y.val)))
  obtain ⟨Fz, hFz⟩ := exists_truncMat_approx z.val (half_pos (proxRad_pos (MatAlg.mk z.val)))
  let F : Finset X := Fx ∪ Fy ∪ Fz
  have hsubx : Fx ⊆ F := Finset.subset_union_left.trans Finset.subset_union_left
  have hsuby : Fy ⊆ F := Finset.subset_union_right.trans Finset.subset_union_left
  have hsubz : Fz ⊆ F := Finset.subset_union_right
  have hxF : IsFine F x := by
    have hle := norm_truncMat_sub_subset_le hsubx x.val
    unfold IsFine; linarith
  have hyF : IsFine F y := by
    have hle := norm_truncMat_sub_subset_le hsuby y.val
    unfold IsFine; linarith
  have hzF : IsFine F z := by
    have hle := norm_truncMat_sub_subset_le hsubz z.val
    unfold IsFine; linarith
  rw [indA_eq_indF F z hzF, indA_eq_indF F x hxF, indA_eq_indF F y hyF]
  have htr_blk : truncMat F z.val = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (truncMat F x.val) 0 0 (truncMat F y.val)) := by
    refine Matrix.ext fun i j => ?_
    rw [h]
    simp only [truncMat, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;>
      simp [truncUnit_zero]
  have hidem_blk := idemRetract_fromBlocks (isFine_sq_sub hxF) (isFine_sq_sub hyF) htr_blk (isFine_sq_sub hzF)
  set ex := (idemRetract (MatAlg.mk (truncMat F x.val))).toMatrix
  set ey := (idemRetract (MatAlg.mk (truncMat F y.val))).toMatrix
  set ez := (idemRetract (MatAlg.mk (truncMat F z.val))).toMatrix
  have htr_diag : ∀ (f : Unitization ℂ (CompactAlg X) → ℂ) (hf0 : f 0 = 0),
      ∀ (P : Matrix (Fin m) (Fin m) (Unitization ℂ (CompactAlg X)))
        (Q : Matrix (Fin n) (Fin n) (Unitization ℂ (CompactAlg X)))
        (R : Matrix (Fin (m + n)) (Fin (m + n)) (Unitization ℂ (CompactAlg X))),
        R = Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks P 0 0 Q) →
        (∑ i : Fin (m + n), f (R i i)) = (∑ i : Fin m, f (P i i)) + ∑ j : Fin n, f (Q j j) := by
    intro f _ P Q R hR
    rw [hR, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  have htr_fst : (z.val.map uA_fst).trace = (x.val.map uA_fst).trace + (y.val.map uA_fst).trace := by
    simpa [Matrix.trace, Matrix.diag] using htr_diag uA_fst (map_zero _) x.val y.val z.val h
  have htr_res : (restrictF F ez).trace = (restrictF F ex).trace + (restrictF F ey).trace := by
    rw [restrictF_trace_eq F ez, restrictF_trace_eq F ex, restrictF_trace_eq F ey]
    have h1 : (ez.map uA_fst).trace = (ex.map uA_fst).trace + (ey.map uA_fst).trace := by
      simpa [Matrix.trace, Matrix.diag] using htr_diag uA_fst (map_zero _) ex ey ez hidem_blk
    have h2 : (∑ i : Fin (m + n), ∑ a ∈ F, opEntry (uA_snd (ez i i)).toOp a a) =
        (∑ i : Fin m, ∑ a ∈ F, opEntry (uA_snd (ex i i)).toOp a a) +
        (∑ j : Fin n, ∑ a ∈ F, opEntry (uA_snd (ey j j)).toOp a a) := by
      refine htr_diag (fun w => ∑ a ∈ F, opEntry (uA_snd w).toOp a a) ?_ ex ey ez hidem_blk
      refine Finset.sum_eq_zero fun a _ => ?_
      have h0 : uA_snd (X := X) 0 = 0 := by simp [uA_snd]
      rw [h0, CompactAlg.toOp_zero, opEntry_eq]
      rfl
    rw [h1, h2]; ring
  have hC : ((indF F z hzF : ℤ) : ℂ) = ((indF F x hxF + indF F y hyF : ℤ) : ℂ) := by
    unfold indF
    push_cast
    rw [← idemRank_spec (restrictF F ez) (restrictF_idem_of_fine hzF),
      ← idemRank_spec (restrictF F ex) (restrictF_idem_of_fine hxF),
      ← idemRank_spec (restrictF F ey) (restrictF_idem_of_fine hyF),
      ← idemRank_spec (z.val.map uA_fst) (matrix_map_idem uA_fst.toRingHom z.2),
      ← idemRank_spec (x.val.map uA_fst) (matrix_map_idem uA_fst.toRingHom x.2),
      ← idemRank_spec (y.val.map uA_fst) (matrix_map_idem uA_fst.toRingHom y.2),
      htr_res, htr_fst]
    ring
  exact_mod_cast hC

lemma indA_scalar {m : ℕ} (x : KMatrix (CompactAlg X) 0 m) (s : Matrix (Fin m) (Fin m) ℂ)
    (h : x.val = s.map (algebraMap ℂ (Unitization ℂ (CompactAlg X)))) :
    indA x = 0 := by
  have htr0 : truncMat (∅ : Finset X) x.val = x.val := by
    refine Matrix.ext fun i j => ?_
    rw [h]
    simp only [truncMat, Matrix.map_apply, truncUnit]
    have h1 : uA_fst (algebraMap ℂ (Unitization ℂ (CompactAlg X)) (s i j)) = s i j := by
      change uA_fst (Unitization.inl (s i j)) = s i j
      exact uA_fst_inl _
    have h2 : uA_snd (algebraMap ℂ (Unitization ℂ (CompactAlg X)) (s i j)) = 0 := by
      change uA_snd (Unitization.inl (s i j)) = 0
      exact uA_snd_inl _
    rw [h1, h2, truncCompact_zero, Unitization.inr_zero, add_zero]
    rfl
  have hfine : IsFine (∅ : Finset X) x := by
    unfold IsFine
    rw [htr0, sub_self, norm_zero]
    exact proxRad_pos _
  rw [indA_eq_indF ∅ x hfine]
  unfold indF
  have hcard : (∅ : Finset X).card = 0 := Finset.card_empty
  have htr_res : (restrictF (∅ : Finset X)
      (idemRetract (MatAlg.mk (truncMat ∅ x.val))).toMatrix).trace = 0 := by
    rw [restrictF_trace_eq]
    simp
  have hr0 : idemRank (restrictF (∅ : Finset X)
      (idemRetract (MatAlg.mk (truncMat ∅ x.val))).toMatrix) (restrictF_idem_of_fine hfine) = 0 := by
    have := idemRank_spec (restrictF (∅ : Finset X)
      (idemRetract (MatAlg.mk (truncMat ∅ x.val))).toMatrix) (restrictF_idem_of_fine hfine)
    rw [htr_res] at this
    exact_mod_cast this.symm
  rw [hr0, hcard]
  simp

/-- `1 × 1` idempotent `[0, P]` in `KMatrix (CompactAlg X) 0 1` from an idempotent `P : CompactAlg X`. -/
noncomputable def proj1 (P : CompactAlg X) (hP : P * P = P) : KMatrix (CompactAlg X) 0 1 :=
  ⟨Matrix.of fun _ _ => Unitization.inr P, by
    change Matrix.of (fun _ _ : Fin 1 => Unitization.inr (R := ℂ) P) * _ = _
    refine Matrix.ext fun i j => ?_
    simp [Matrix.mul_apply, ← Unitization.inr_mul, hP]⟩

/-- `1 × 1` idempotent `[1, -P]` in `KMatrix (CompactAlg X) 0 1` from an idempotent `P : CompactAlg X`. -/
noncomputable def oneSubProj1 (P : CompactAlg X) (hP : P * P = P) : KMatrix (CompactAlg X) 0 1 :=
  ⟨Matrix.of fun _ _ => Unitization.inl 1 - Unitization.inr P, by
    change Matrix.of (fun _ _ : Fin 1 => Unitization.inl (1 : ℂ) - Unitization.inr P) * _ = _
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.of_apply, sub_mul, mul_sub, Unitization.inl_one, one_mul, mul_one,
      ← Unitization.inr_mul, hP]
    abel⟩

/-- Rank-one matrix unit idempotent `genA1 x₀ = [0, E_{x₀, x₀}]`. -/
noncomputable def genA1 (x₀ : X) : KMatrix (CompactAlg X) 0 1 :=
  proj1 (cMatUnit x₀ x₀) (by rw [cMatUnit_mul, if_pos rfl])

/-- All rank-one projections `genA1 a` represent the same class in `K_0(CompactAlg X)`. -/
lemma kClass_genA1_eq (a b : X) : kClass (genA1 a) = kClass (genA1 b) := by
  by_cases hab : a = b
  · subst hab; rfl
  · have hba : b ≠ a := Ne.symm hab
    let c : unitInterval → ℂ := fun t => ((Real.cos (Real.pi / 2 * (t : ℝ)) : ℝ) : ℂ)
    let s : unitInterval → ℂ := fun t => ((Real.sin (Real.pi / 2 * (t : ℝ)) : ℝ) : ℂ)
    have hcs : ∀ t : unitInterval, c t * c t + s t * s t = 1 := by
      intro t
      dsimp only [c, s]
      have := Real.cos_sq_add_sin_sq (Real.pi / 2 * (t : ℝ))
      have h1 : (Real.cos (Real.pi / 2 * (t : ℝ)) : ℂ) * (Real.cos (Real.pi / 2 * (t : ℝ)) : ℂ) +
          (Real.sin (Real.pi / 2 * (t : ℝ)) : ℂ) * (Real.sin (Real.pi / 2 * (t : ℝ)) : ℂ) =
          (((Real.cos (Real.pi / 2 * (t : ℝ))) ^ 2 + (Real.sin (Real.pi / 2 * (t : ℝ))) ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [h1, this]; simp
    let P : unitInterval → CompactAlg X := fun t =>
      (c t * c t) • cMatUnit a a + (c t * s t) • cMatUnit a b +
      (c t * s t) • cMatUnit b a + (s t * s t) • cMatUnit b b
    have hP_sq : ∀ t : unitInterval, P t * P t = P t := by
      intro t
      dsimp only [P]
      simp only [add_mul, mul_add, smul_mul_smul_comm, cMatUnit_mul, ↓reduceIte, if_neg hab,
        if_neg hba, smul_zero, add_zero, zero_add]
      have h1 : ((c t * c t) * (c t * c t)) • cMatUnit a a + ((c t * s t) * (c t * s t)) • cMatUnit a a =
          (c t * c t) • cMatUnit a a := by
        rw [← add_smul]; congr 1
        calc (c t * c t) * (c t * c t) + (c t * s t) * (c t * s t)
            = (c t * c t) * (c t * c t + s t * s t) := by ring
          _ = c t * c t := by rw [hcs t, mul_one]
      have h2 : ((c t * c t) * (c t * s t)) • cMatUnit a b + ((c t * s t) * (s t * s t)) • cMatUnit a b =
          (c t * s t) • cMatUnit a b := by
        rw [← add_smul]; congr 1
        calc (c t * c t) * (c t * s t) + (c t * s t) * (s t * s t)
            = (c t * s t) * (c t * c t + s t * s t) := by ring
          _ = c t * s t := by rw [hcs t, mul_one]
      have h3 : ((c t * s t) * (c t * c t)) • cMatUnit b a + ((s t * s t) * (c t * s t)) • cMatUnit b a =
          (c t * s t) • cMatUnit b a := by
        rw [← add_smul]; congr 1
        calc (c t * s t) * (c t * c t) + (s t * s t) * (c t * s t)
            = (c t * s t) * (c t * c t + s t * s t) := by ring
          _ = c t * s t := by rw [hcs t, mul_one]
      have h4 : ((c t * s t) * (c t * s t)) • cMatUnit b b + ((s t * s t) * (s t * s t)) • cMatUnit b b =
          (s t * s t) • cMatUnit b b := by
        rw [← add_smul]; congr 1
        calc (c t * s t) * (c t * s t) + (s t * s t) * (s t * s t)
            = (s t * s t) * (c t * c t + s t * s t) := by ring
          _ = s t * s t := by rw [hcs t, mul_one]
      rw [← h1, ← h2, ← h3, ← h4]
      abel
    have hc_cont : Continuous c :=
      Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val))
    have hs_cont : Continuous s :=
      Complex.continuous_ofReal.comp (Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val))
    have hP_cont : Continuous P :=
      ((((hc_cont.mul hc_cont).smul continuous_const).add ((hc_cont.mul hs_cont).smul continuous_const)).add
        ((hc_cont.mul hs_cont).smul continuous_const)).add ((hs_cont.mul hs_cont).smul continuous_const)
    have hp : Path (genA1 a) (genA1 b) :=
      { toFun := fun t => proj1 (P t) (hP_sq t)
        continuous_toFun := Continuous.subtype_mk
          (continuous_pi fun _ => continuous_pi fun _ => Unitization.continuous_inr.comp hP_cont) _
        source' := by
          apply Subtype.ext; refine Matrix.ext fun i j => ?_
          simp [genA1, proj1, P, c, s]
        target' := by
          apply Subtype.ext; refine Matrix.ext fun i j => ?_
          simp [genA1, proj1, P, c, s] }
    exact kClass_eq_of_path hp

/-- Orthogonal idempotents in `CompactAlg X` add inside `K_0(CompactAlg X)`. -/
lemma kClass_proj1_add_orth {P Q : CompactAlg X} (hP : P * P = P) (hQ : Q * Q = Q)
    (hPQ : P * Q = 0) (hQP : Q * P = 0) :
    kClass (proj1 (P + Q) (by rw [add_mul, mul_add, mul_add, hP, hQ, hPQ, hQP, add_zero, zero_add])) =
      kClass (proj1 P hP) + kClass (proj1 Q hQ) := by
  have hPQ_sq : (P + Q) * (P + Q) = P + Q := by
    rw [add_mul, mul_add, mul_add, hP, hQ, hPQ, hQP, add_zero, zero_add]
  let z0 : KMatrix (CompactAlg X) 0 (1 + 1) :=
    ⟨Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (proj1 (P + Q) hPQ_sq).val 0 0 (proj1 0 (mul_zero 0)).val),
      blockSum_admissible (proj1 (P + Q) hPQ_sq) (proj1 0 (mul_zero 0))⟩
  let z1 : KMatrix (CompactAlg X) 0 (1 + 1) :=
    ⟨Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (proj1 P hP).val 0 0 (proj1 Q hQ).val),
      blockSum_admissible (proj1 P hP) (proj1 Q hQ)⟩
  have hzero : kClass (proj1 (0 : CompactAlg X) (mul_zero 0)) = 0 :=
    kClass_scalar (proj1 0 (mul_zero 0)) 0 (by change (0 : Matrix (Fin 1) (Fin 1) ℂ) * 0 = 0; simp)
      (Matrix.ext fun i j => by simp [proj1])
  have hblk0 : kClass z0 = kClass (proj1 (P + Q) hPQ_sq) := by
    rw [kClass_blockSum (proj1 (P + Q) hPQ_sq) (proj1 0 (mul_zero 0)) z0 rfl, hzero, add_zero]
  have hblk1 : kClass z1 = kClass (proj1 P hP) + kClass (proj1 Q hQ) :=
    kClass_blockSum (proj1 P hP) (proj1 Q hQ) z1 rfl
  rw [← hblk0, ← hblk1]
  -- Explicit `2 × 2` rotation path on `Q` keeping `P` fixed:
  let c : unitInterval → ℂ := fun t => ((Real.cos (Real.pi / 2 * (t : ℝ)) : ℝ) : ℂ)
  let s : unitInterval → ℂ := fun t => ((Real.sin (Real.pi / 2 * (t : ℝ)) : ℝ) : ℂ)
  have hcs : ∀ t : unitInterval, c t * c t + s t * s t = 1 := by
    intro t; dsimp only [c, s]
    have := Real.cos_sq_add_sin_sq (Real.pi / 2 * (t : ℝ))
    have h1 : (Real.cos (Real.pi / 2 * (t : ℝ)) : ℂ) * (Real.cos (Real.pi / 2 * (t : ℝ)) : ℂ) +
        (Real.sin (Real.pi / 2 * (t : ℝ)) : ℂ) * (Real.sin (Real.pi / 2 * (t : ℝ)) : ℂ) =
        (((Real.cos (Real.pi / 2 * (t : ℝ))) ^ 2 + (Real.sin (Real.pi / 2 * (t : ℝ))) ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [h1, this]; simp
  let M : unitInterval → Matrix (Fin (1 + 1)) (Fin (1 + 1)) (Unitization ℂ (CompactAlg X)) := fun t =>
    Matrix.of fun i j =>
      if i = 0 ∧ j = 0 then Unitization.inr (P + (c t * c t) • Q)
      else if i = 0 ∧ j = 1 then Unitization.inr ((c t * s t) • Q)
      else if i = 1 ∧ j = 0 then Unitization.inr ((c t * s t) • Q)
      else Unitization.inr ((s t * s t) • Q)
  have hM_sq : ∀ t : unitInterval, M t * M t = M t := by
    intro t
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp only [M, Matrix.of_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        and_self, and_true, ↓reduceIte, zero_ne_one, one_ne_zero, and_false,
        ← Unitization.inr_mul, ← Unitization.inr_add]
    · congr 1
      simp only [add_mul, mul_add, hP, mul_smul_comm, smul_mul_assoc, hPQ, hQP,
        smul_zero, add_zero, zero_add, hQ, add_assoc, smul_smul]
      rw [← add_smul]
      congr 2
      calc (c t * c t) * (c t * c t) + (c t * s t) * (c t * s t)
          = (c t * c t) * (c t * c t + s t * s t) := by ring
        _ = c t * c t := by rw [hcs t, mul_one]
    · congr 1
      simp only [add_mul, mul_smul_comm, smul_mul_assoc, hPQ, zero_add, hQ, smul_smul]
      rw [← add_smul]
      congr 1
      calc (c t * s t) * (c t * c t) + (s t * s t) * (c t * s t)
          = (c t * s t) * (c t * c t + s t * s t) := by ring
        _ = c t * s t := by rw [hcs t, mul_one]
    · congr 1
      simp only [mul_add, mul_smul_comm, smul_mul_assoc, hQP, smul_zero, zero_add, hQ, smul_smul]
      rw [← add_smul]
      congr 1
      calc (c t * c t) * (c t * s t) + (c t * s t) * (s t * s t)
          = (c t * s t) * (c t * c t + s t * s t) := by ring
        _ = c t * s t := by rw [hcs t, mul_one]
    · congr 1
      simp only [smul_mul_smul_comm, hQ, ← add_smul]
      congr 1
      calc (c t * s t) * (c t * s t) + (s t * s t) * (s t * s t)
          = (s t * s t) * (c t * c t + s t * s t) := by ring
        _ = s t * s t := by rw [hcs t, mul_one]
  have hc_cont : Continuous c :=
    Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val))
  have hs_cont : Continuous s :=
    Complex.continuous_ofReal.comp (Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val))
  have hM_cont : Continuous M := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;>
      simp only [M, Matrix.of_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        and_self, and_true, ↓reduceIte, zero_ne_one, one_ne_zero, and_false]
    · exact Unitization.continuous_inr.comp (continuous_const.add ((hc_cont.mul hc_cont).smul continuous_const))
    · exact Unitization.continuous_inr.comp ((hc_cont.mul hs_cont).smul continuous_const)
    · exact Unitization.continuous_inr.comp ((hc_cont.mul hs_cont).smul continuous_const)
    · exact Unitization.continuous_inr.comp ((hs_cont.mul hs_cont).smul continuous_const)
  have hfin0 : finSumFinEquiv.symm (0 : Fin (1 + 1)) = Sum.inl 0 := by decide
  have hfin1 : finSumFinEquiv.symm (1 : Fin (1 + 1)) = Sum.inr 0 := by decide
  have hp : Path z0 z1 :=
    { toFun := fun t => ⟨M t, hM_sq t⟩
      continuous_toFun := Continuous.subtype_mk hM_cont hM_sq
      source' := by
        apply Subtype.ext; refine Matrix.ext fun i j => ?_
        fin_cases i <;> fin_cases j <;>
          simp [M, z0, proj1, c, s, hfin0, hfin1]
      target' := by
        apply Subtype.ext; refine Matrix.ext fun i j => ?_
        fin_cases i <;> fin_cases j <;>
          simp [M, z1, proj1, c, s, hfin0, hfin1] }
  exact kClass_eq_of_path hp

/-- Complementary idempotent relation `[1, -P] = -[0, P]` in `K_0(CompactAlg X)`. -/
lemma kClass_oneSubProj1 {P : CompactAlg X} (hP : P * P = P) :
    kClass (oneSubProj1 P hP) = -kClass (proj1 P hP) := by
  rw [eq_neg_iff_add_eq_zero]
  let z0 : KMatrix (CompactAlg X) 0 (1 + 1) :=
    ⟨Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (oneSubProj1 P hP).val 0 0 (proj1 P hP).val),
      blockSum_admissible (oneSubProj1 P hP) (proj1 P hP)⟩
  rw [← kClass_blockSum (oneSubProj1 P hP) (proj1 P hP) z0 rfl]
  let z1 : KMatrix (CompactAlg X) 0 (1 + 1) :=
    ⟨(diagIdem 2 1).map (algebraMap ℂ (Unitization ℂ (CompactAlg X))),
      matrix_map_idem (algebraMap ℂ (Unitization ℂ (CompactAlg X))) (diagIdem_sq 2 1)⟩
  let c : unitInterval → ℂ := fun t => ((Real.cos (Real.pi / 2 * (t : ℝ)) : ℝ) : ℂ)
  let s : unitInterval → ℂ := fun t => ((Real.sin (Real.pi / 2 * (t : ℝ)) : ℝ) : ℂ)
  have hcs : ∀ t : unitInterval, c t * c t + s t * s t = 1 := by
    intro t; dsimp only [c, s]
    have := Real.cos_sq_add_sin_sq (Real.pi / 2 * (t : ℝ))
    have h1 : (Real.cos (Real.pi / 2 * (t : ℝ)) : ℂ) * (Real.cos (Real.pi / 2 * (t : ℝ)) : ℂ) +
        (Real.sin (Real.pi / 2 * (t : ℝ)) : ℂ) * (Real.sin (Real.pi / 2 * (t : ℝ)) : ℂ) =
        (((Real.cos (Real.pi / 2 * (t : ℝ))) ^ 2 + (Real.sin (Real.pi / 2 * (t : ℝ))) ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [h1, this]; simp
  let N : unitInterval → Matrix (Fin (1 + 1)) (Fin (1 + 1)) (Unitization ℂ (CompactAlg X)) := fun t =>
    Matrix.of fun i j =>
      if i = 0 ∧ j = 0 then Unitization.inl 1 - Unitization.inr ((c t * c t) • P)
      else if i = 0 ∧ j = 1 then Unitization.inr ((-(c t * s t)) • P)
      else if i = 1 ∧ j = 0 then Unitization.inr ((-(c t * s t)) • P)
      else Unitization.inr ((c t * c t) • P)
  have hN_sq : ∀ t : unitInterval, N t * N t = N t := by
    intro t
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp only [N, Matrix.of_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        and_self, and_true, ↓reduceIte, zero_ne_one, one_ne_zero, and_false]
    · simp only [sub_mul, mul_sub, Unitization.inl_one, one_mul, mul_one,
        ← Unitization.inr_mul, smul_mul_smul_comm, hP]
      have hcomb : (1 : Unitization ℂ (CompactAlg X)) - Unitization.inr ((c t * c t) • P) -
            (Unitization.inr ((c t * c t) • P) - Unitization.inr (((c t * c t) * (c t * c t)) • P)) +
            Unitization.inr (((-(c t * s t)) * (-(c t * s t))) • P) =
          1 - Unitization.inr ((c t * c t + c t * c t -
            ((c t * c t) * (c t * c t) + (-(c t * s t)) * (-(c t * s t)))) • P) := by
        rw [sub_smul, add_smul, add_smul, Unitization.inr_sub, Unitization.inr_add, Unitization.inr_add]
        abel
      rw [hcomb]
      congr 3
      calc c t * c t + c t * c t - ((c t * c t) * (c t * c t) + -(c t * s t) * -(c t * s t))
          = 2 * (c t * c t) - (c t * c t) * (c t * c t + s t * s t) := by ring
        _ = c t * c t := by rw [hcs t]; ring
    · rw [sub_mul, Unitization.inl_one, one_mul, ← Unitization.inr_mul, ← Unitization.inr_mul,
        smul_mul_smul_comm, smul_mul_smul_comm, hP]
      rw [sub_add, ← Unitization.inr_sub, ← sub_smul]
      have h0 : (c t * c t) * -(c t * s t) - -(c t * s t) * (c t * c t) = 0 := by ring
      rw [h0, zero_smul, Unitization.inr_zero, sub_zero]
    · rw [mul_sub, Unitization.inl_one, mul_one, ← Unitization.inr_mul, ← Unitization.inr_mul,
        smul_mul_smul_comm, smul_mul_smul_comm, hP]
      rw [sub_add, ← Unitization.inr_sub, ← sub_smul]
      have h0 : -(c t * s t) * (c t * c t) - (c t * c t) * -(c t * s t) = 0 := by ring
      rw [h0, zero_smul, Unitization.inr_zero, sub_zero]
    · rw [← Unitization.inr_mul, ← Unitization.inr_mul, ← Unitization.inr_add,
        smul_mul_smul_comm, smul_mul_smul_comm, hP, ← add_smul]
      congr 2
      calc -(c t * s t) * -(c t * s t) + (c t * c t) * (c t * c t)
          = (c t * c t) * (c t * c t + s t * s t) := by ring
        _ = c t * c t := by rw [hcs t, mul_one]
  have hc_cont : Continuous c :=
    Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val))
  have hs_cont : Continuous s :=
    Complex.continuous_ofReal.comp (Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val))
  have hN_cont : Continuous N := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;>
      simp only [N, Matrix.of_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        and_self, and_true, ↓reduceIte, zero_ne_one, one_ne_zero, and_false]
    · exact continuous_const.sub (Unitization.continuous_inr.comp ((hc_cont.mul hc_cont).smul continuous_const))
    · exact Unitization.continuous_inr.comp ((hc_cont.mul hs_cont).neg.smul continuous_const)
    · exact Unitization.continuous_inr.comp ((hc_cont.mul hs_cont).neg.smul continuous_const)
    · exact Unitization.continuous_inr.comp ((hc_cont.mul hc_cont).smul continuous_const)
  have hfin0 : finSumFinEquiv.symm (0 : Fin (1 + 1)) = Sum.inl 0 := by decide
  have hfin1 : finSumFinEquiv.symm (1 : Fin (1 + 1)) = Sum.inr 0 := by decide
  have hp : Path z0 z1 :=
    { toFun := fun t => ⟨N t, hN_sq t⟩
      continuous_toFun := Continuous.subtype_mk hN_cont hN_sq
      source' := by
        apply Subtype.ext; refine Matrix.ext fun i j => ?_
        fin_cases i <;> fin_cases j <;>
          simp [N, z0, oneSubProj1, proj1, c, s, hfin0, hfin1]
      target' := by
        apply Subtype.ext; refine Matrix.ext fun i j => ?_
        fin_cases i <;> fin_cases j <;>
          simp [N, z1, diagIdem, c, s, Unitization.inl_one] }
  rw [kClass_eq_of_path hp]
  exact kClass_scalar z1 (diagIdem 2 1) (diagIdem_sq 2 1) rfl

private lemma finset_sum_cMatUnit_sq (G : Finset X) :
    (∑ a ∈ G, cMatUnit a a) * (∑ a ∈ G, cMatUnit a a) = ∑ a ∈ G, cMatUnit a a := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single a]
  · rw [cMatUnit_mul, if_pos rfl]
  · intro b _ hba; rw [cMatUnit_mul, if_neg (Ne.symm hba)]
  · intro h; exact (h ha).elim

private lemma kClass_finset_sum_cMatUnit (x₀ : X) (G : Finset X) :
    kClass (proj1 (∑ a ∈ G, cMatUnit a a) (finset_sum_cMatUnit_sq G)) =
      (G.card : ℤ) • kClass (genA1 x₀) := by
  induction G using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_zsmul]
    exact kClass_scalar (proj1 0 _) 0 (by change (0 : Matrix (Fin 1) (Fin 1) ℂ) * 0 = 0; simp)
      (Matrix.ext fun _ _ => by simp [proj1])
  | insert a G ha ih =>
    have hsum_ins : ∑ b ∈ insert a G, cMatUnit b b = cMatUnit a a + ∑ b ∈ G, cMatUnit b b :=
      Finset.sum_insert ha
    have hP : cMatUnit a a * cMatUnit a a = cMatUnit a a := by rw [cMatUnit_mul, if_pos rfl]
    have hQ : (∑ b ∈ G, cMatUnit b b) * (∑ b ∈ G, cMatUnit b b) = ∑ b ∈ G, cMatUnit b b :=
      finset_sum_cMatUnit_sq G
    have hPQ : cMatUnit a a * (∑ b ∈ G, cMatUnit b b) = 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hab : a ≠ b := fun h => ha (h ▸ hb)
      rw [cMatUnit_mul, if_neg hab]
    have hQP : (∑ b ∈ G, cMatUnit b b) * cMatUnit a a = 0 := by
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hba : b ≠ a := fun h => ha (h ▸ hb)
      rw [cMatUnit_mul, if_neg hba]
    have heq_proj : proj1 (∑ b ∈ insert a G, cMatUnit b b) (finset_sum_cMatUnit_sq (insert a G)) =
        proj1 (cMatUnit a a + ∑ b ∈ G, cMatUnit b b)
          (by rw [add_mul, mul_add, mul_add, hP, hQ, hPQ, hQP, add_zero, zero_add]) := by
      apply Subtype.ext; refine Matrix.ext fun _ _ => by simp [proj1, hsum_ins]
    rw [heq_proj, kClass_proj1_add_orth hP hQ hPQ hQP, ih]
    have hgen : kClass (proj1 (cMatUnit a a) hP) = kClass (genA1 x₀) := kClass_genA1_eq a x₀
    rw [hgen, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul, add_comm]

/-- Diagonal `embedF` idempotent class evaluates to `(r₂ - |F| * r₁) • [genA1 x₀]`. -/
private lemma kClass_embedF_diag (x₀ : X) (F : Finset X) :
    ∀ (m r₁ r₂ : ℕ), r₁ ≤ m → r₂ ≤ m * F.card →
    kClass (⟨embedF F (diagIdem m r₁) (diagIdem (m * F.card) r₂), by
      change embedF F (diagIdem m r₁) (diagIdem (m * F.card) r₂) * _ = _
      rw [embedF_mul, diagIdem_sq, diagIdem_sq]⟩ : KMatrix (CompactAlg X) 0 m) =
      ((r₂ : ℤ) - (F.card : ℤ) * (r₁ : ℤ)) • kClass (genA1 x₀) := by
  intro m
  induction m with
  | zero =>
    intro r₁ r₂ hr₁ hr₂
    have h1 : r₁ = 0 := Nat.eq_zero_of_le_zero hr₁
    have h2 : r₂ = 0 := Nat.eq_zero_of_le_zero (by simpa using hr₂)
    subst h1; subst h2
    simp only [Nat.cast_zero, mul_zero, sub_self, zero_zsmul]
    exact kClass_scalar _ 0 (Matrix.ext fun i => i.elim0) (Matrix.ext fun i => i.elim0)
  | succ m ih =>
    intro r₁ r₂ hr₁ hr₂
    let r₁' := min r₁ m
    let r₂' := min r₂ (m * F.card)
    let c₁ : ℂ := if m < r₁ then 1 else 0
    let tail : KMatrix (CompactAlg X) 0 1 :=
      ⟨Matrix.of fun _ _ =>
        Unitization.inl c₁ + Unitization.inr (∑ k : Fin F.card,
          ((if (finProdFinEquiv (Fin.last m, k)).1 < r₂ then (1 : ℂ) else 0) - c₁) •
            cMatUnit (idxF F k).1 (idxF F k).1), by
        change Matrix.of _ * Matrix.of _ = Matrix.of _
        refine Matrix.ext fun _ _ => ?_
        simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          Matrix.of_apply]
        set d : Fin F.card → ℂ := fun k =>
          (if (finProdFinEquiv (Fin.last m, k)).1 < r₂ then (1 : ℂ) else 0) - c₁
        rw [add_mul, mul_add, mul_add, ← Unitization.inl_mul, ← Unitization.inr_mul,
          Unitization.inl_mul_inr, Unitization.inr_mul_inl, add_assoc, ← Unitization.inr_add,
          ← Unitization.inr_add]
        have hc1_sq : c₁ * c₁ = c₁ := by dsimp only [c₁]; split_ifs <;> simp
        rw [hc1_sq]
        congr 2
        have hsq_sum : (∑ k : Fin F.card, d k • cMatUnit (idxF F k).1 (idxF F k).1) *
            (∑ l : Fin F.card, d l • cMatUnit (idxF F l).1 (idxF F l).1) =
            ∑ k : Fin F.card, (d k * d k) • cMatUnit (idxF F k).1 (idxF F k).1 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum, Finset.sum_eq_single k]
          · rw [smul_mul_smul_comm, cMatUnit_mul, if_pos rfl]
          · intro l _ hlk
            have hne : (idxF F k).1 ≠ (idxF F l).1 := fun h =>
              hlk ((idxF F).injective (Subtype.ext h)).symm
            rw [smul_mul_smul_comm, cMatUnit_mul, if_neg hne, smul_zero]
          · intro h; exact (h (Finset.mem_univ k)).elim
        rw [hsq_sum, Finset.smul_sum]
        simp_rw [smul_smul, ← Finset.sum_add_distrib, ← add_smul]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        dsimp only [d, c₁]
        split_ifs <;> ring⟩
    let prev : KMatrix (CompactAlg X) 0 m :=
      ⟨embedF F (diagIdem m r₁') (diagIdem (m * F.card) r₂'), by
        change embedF F (diagIdem m r₁') (diagIdem (m * F.card) r₂') * _ = _
        rw [embedF_mul, diagIdem_sq, diagIdem_sq]⟩
    let cur : KMatrix (CompactAlg X) 0 (m + 1) :=
      ⟨embedF F (diagIdem (m + 1) r₁) (diagIdem ((m + 1) * F.card) r₂), by
        change embedF F (diagIdem (m + 1) r₁) (diagIdem ((m + 1) * F.card) r₂) * _ = _
        rw [embedF_mul, diagIdem_sq, diagIdem_sq]⟩
    have hblk_eq : cur.val = Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks prev.val 0 0 tail.val) := by
      refine Matrix.ext fun i j => ?_
      simp only [cur, prev, tail, embedF, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
      · have hfi : finSumFinEquiv.symm i = Sum.inl ⟨i.1, hi⟩ := by
          apply finSumFinEquiv.injective; simp
        have hfj : finSumFinEquiv.symm j = Sum.inl ⟨j.1, hj⟩ := by
          apply finSumFinEquiv.injective; simp
        rw [hfi, hfj, Matrix.fromBlocks_apply₁₁]
        simp only [Matrix.of_apply]
        by_cases hij : i = j
        · subst hij
          have h1 : (i.1 < r₁) ↔ (i.1 < r₁') := by dsimp only [r₁']; omega
          have hS : diagIdem (m + 1) r₁ i i = diagIdem m r₁' ⟨i.1, hi⟩ ⟨i.1, hi⟩ := by
            simp [diagIdem, h1]
          rw [hS]
          congr 2
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          congr 1; congr 1
          by_cases hkl : k = l
          · subst hkl
            simp only [diagIdem, Matrix.diagonal_apply_eq]
            have hval_eq : (finProdFinEquiv (i, k)).1 = (finProdFinEquiv ((⟨i.1, hi⟩ : Fin m), k)).1 := by
              simp [finProdFinEquiv]
            have hlt_bound : (finProdFinEquiv ((⟨i.1, hi⟩ : Fin m), k)).1 < m * F.card :=
              (finProdFinEquiv ((⟨i.1, hi⟩ : Fin m), k)).2
            have h2 : ((finProdFinEquiv (i, k)).1 < r₂) ↔
                ((finProdFinEquiv ((⟨i.1, hi⟩ : Fin m), k)).1 < r₂') := by
              rw [hval_eq]; dsimp only [r₂']; omega
            exact if_congr h2 rfl rfl
          · have hne1 : finProdFinEquiv (i, k) ≠ finProdFinEquiv (i, l) :=
              fun h => hkl (Prod.mk.inj (finProdFinEquiv.injective h)).2
            have hne2 : finProdFinEquiv ((⟨i.1, hi⟩ : Fin m), k) ≠
                finProdFinEquiv ((⟨i.1, hi⟩ : Fin m), l) :=
              fun h => hkl (Prod.mk.inj (finProdFinEquiv.injective h)).2
            simp [diagIdem, Matrix.diagonal_apply_ne _ hne1, Matrix.diagonal_apply_ne _ hne2]
        · have hij' : (⟨i.1, hi⟩ : Fin m) ≠ ⟨j.1, hj⟩ :=
            fun h => hij (Fin.ext (congrArg (fun x : Fin m => x.1) h))
          have hS1 : diagIdem (m + 1) r₁ i j = 0 := Matrix.diagonal_apply_ne _ hij
          have hS2 : diagIdem m r₁' ⟨i.1, hi⟩ ⟨j.1, hj⟩ = 0 := Matrix.diagonal_apply_ne _ hij'
          rw [hS1, hS2]
          congr 2
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          have hne1 : finProdFinEquiv (i, k) ≠ finProdFinEquiv (j, l) :=
            fun h => hij (Prod.mk.inj (finProdFinEquiv.injective h)).1
          have hne2 : finProdFinEquiv ((⟨i.1, hi⟩ : Fin m), k) ≠
              finProdFinEquiv ((⟨j.1, hj⟩ : Fin m), l) :=
            fun h => hij' (Prod.mk.inj (finProdFinEquiv.injective h)).1
          simp [diagIdem, Matrix.diagonal_apply_ne _ hne1, Matrix.diagonal_apply_ne _ hne2]
      · have hfi : finSumFinEquiv.symm i = Sum.inl ⟨i.1, hi⟩ := by
          apply finSumFinEquiv.injective; simp
        have hj_eq : j.1 = m := by omega
        have hfj : finSumFinEquiv.symm j = Sum.inr 0 := by
          apply finSumFinEquiv.injective; simp [Fin.ext_iff, hj_eq]
        have hij : i ≠ j := fun h => by subst h; omega
        rw [hfi, hfj, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        have hS1 : diagIdem (m + 1) r₁ i j = 0 := Matrix.diagonal_apply_ne _ hij
        rw [hS1]
        have hzero : ∀ k l : Fin F.card,
            (diagIdem ((m + 1) * F.card) r₂ (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) -
              if k = l then (0 : ℂ) else 0) = 0 := by
          intro k l
          have hne : finProdFinEquiv (i, k) ≠ finProdFinEquiv (j, l) :=
            fun h => hij (Prod.mk.inj (finProdFinEquiv.injective h)).1
          simp [diagIdem, Matrix.diagonal_apply_ne _ hne]
        simp_rw [hzero, zero_smul, Finset.sum_const_zero, Unitization.inl_zero, Unitization.inr_zero, add_zero]
      · have hi_eq : i.1 = m := by omega
        have hfi : finSumFinEquiv.symm i = Sum.inr 0 := by
          apply finSumFinEquiv.injective; simp [Fin.ext_iff, hi_eq]
        have hfj : finSumFinEquiv.symm j = Sum.inl ⟨j.1, hj⟩ := by
          apply finSumFinEquiv.injective; simp
        have hij : i ≠ j := fun h => by subst h; omega
        rw [hfi, hfj, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        have hS1 : diagIdem (m + 1) r₁ i j = 0 := Matrix.diagonal_apply_ne _ hij
        rw [hS1]
        have hzero : ∀ k l : Fin F.card,
            (diagIdem ((m + 1) * F.card) r₂ (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) -
              if k = l then (0 : ℂ) else 0) = 0 := by
          intro k l
          have hne : finProdFinEquiv (i, k) ≠ finProdFinEquiv (j, l) :=
            fun h => hij (Prod.mk.inj (finProdFinEquiv.injective h)).1
          simp [diagIdem, Matrix.diagonal_apply_ne _ hne]
        simp_rw [hzero, zero_smul, Finset.sum_const_zero, Unitization.inl_zero, Unitization.inr_zero, add_zero]
      · have hi_eq : i = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
        have hj_eq : j = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
        subst hi_eq; subst hj_eq
        have hfl : finSumFinEquiv.symm (Fin.last m) = Sum.inr 0 := by
          apply finSumFinEquiv.injective; simp
        rw [hfl, Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
        have hS : diagIdem (m + 1) r₁ (Fin.last m) (Fin.last m) = c₁ := by
          simp [diagIdem, c₁]
        rw [hS]
        congr 2
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single k]
        · simp [diagIdem]
        · intro l _ hlk
          simp [diagIdem, Ne.symm hlk]
        · intro h; exact (h (Finset.mem_univ k)).elim
    rw [kClass_blockSum prev tail cur hblk_eq, ih r₁' r₂' (min_le_right _ _) (min_le_right _ _)]
    -- Count how many `k : Fin F.card` have `(finProdFinEquiv (Fin.last m, k)).1 < r₂`:
    let S_on : Finset (Fin F.card) := Finset.univ.filter fun k => (finProdFinEquiv (Fin.last m, k)).1 < r₂
    let S_off : Finset (Fin F.card) := Finset.univ.filter fun k => ¬ ((finProdFinEquiv (Fin.last m, k)).1 < r₂)
    have hcard_on : S_on.card = r₂ - r₂' := by
      have hbij : S_on.card = (Finset.range (r₂ - r₂')).card := by
        refine Finset.card_bij (fun k _ => k.1) ?_ ?_ ?_
        · intro k hk
          have hlt : (finProdFinEquiv (Fin.last m, k)).1 < r₂ := (Finset.mem_filter.mp hk).2
          have hval : (finProdFinEquiv (Fin.last m, k)).1 = m * F.card + k.1 := by
            simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_last]; ring
          rw [hval] at hlt
          exact Finset.mem_range.mpr (by dsimp only [r₂']; omega)
        · intro k₁ _ k₂ _ h; exact Fin.ext h
        · intro t ht
          have ht_lt : t < r₂ - r₂' := Finset.mem_range.mp ht
          have ht_F : t < F.card := by
            dsimp only [r₂'] at ht_lt
            have : r₂ ≤ m * F.card + F.card := by simpa [Nat.succ_mul] using hr₂
            omega
          refine ⟨⟨t, ht_F⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          have hval : (finProdFinEquiv (Fin.last m, (⟨t, ht_F⟩ : Fin F.card))).1 = m * F.card + t := by
            simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_last]; ring
          rw [hval]; dsimp only [r₂'] at ht_lt; omega
      rw [hbij, Finset.card_range]
    have hcard_off : S_off.card + S_on.card = F.card := by
      have hdisj : Disjoint S_off S_on :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
      have hunion : S_off ∪ S_on = Finset.univ := by
        ext k; simp only [S_off, S_on, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]; exact (Classical.em _).symm
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have htail : kClass tail =
        ((S_on.card : ℤ) - (if m < r₁ then (F.card : ℤ) else 0)) • kClass (genA1 x₀) := by
      by_cases hm1 : m < r₁
      · simp only [if_pos hm1]
        let G : Finset X := S_off.image fun k => (idxF F k).1
        have hG_card : G.card = S_off.card :=
          Finset.card_image_of_injective S_off fun k₁ k₂ h => (idxF F).injective (Subtype.ext h)
        have htail_eq : tail = oneSubProj1 (∑ a ∈ G, cMatUnit a a) (finset_sum_cMatUnit_sq G) := by
          apply Subtype.ext; refine Matrix.ext fun _ _ => ?_
          simp only [tail, oneSubProj1, Matrix.of_apply, c₁, if_pos hm1]
          rw [sub_eq_add_neg, ← Unitization.inr_neg]
          congr 2
          rw [Finset.sum_image (fun k₁ _ k₂ _ h => (idxF F).injective (Subtype.ext h)), ← Finset.sum_neg_distrib]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : (finProdFinEquiv (Fin.last m, k)).1 < r₂
          · rw [if_pos hk, if_neg (not_not.mpr hk)]; simp
          · rw [if_neg hk, if_pos hk]; simp
        rw [htail_eq, kClass_oneSubProj1, kClass_finset_sum_cMatUnit x₀ G, hG_card, ← neg_smul]
        congr 1; omega
      · simp only [if_neg hm1, sub_zero]
        let G : Finset X := S_on.image fun k => (idxF F k).1
        have hG_card : G.card = S_on.card :=
          Finset.card_image_of_injective S_on fun k₁ k₂ h => (idxF F).injective (Subtype.ext h)
        have htail_eq : tail = proj1 (∑ a ∈ G, cMatUnit a a) (finset_sum_cMatUnit_sq G) := by
          apply Subtype.ext; refine Matrix.ext fun _ _ => ?_
          simp only [tail, proj1, Matrix.of_apply, c₁, if_neg hm1, Unitization.inl_zero, zero_add, sub_zero]
          congr 1
          rw [Finset.sum_image (fun k₁ _ k₂ _ h => (idxF F).injective (Subtype.ext h)), Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : (finProdFinEquiv (Fin.last m, k)).1 < r₂
          · rw [if_pos hk, if_pos hk]; simp
          · rw [if_neg hk, if_neg hk]; simp
        rw [htail_eq, kClass_finset_sum_cMatUnit x₀ G, hG_card]
    rw [htail, ← add_zsmul]
    congr 1
    rw [hcard_on]
    have hr1_diff : (r₁ : ℤ) - (r₁' : ℤ) = if m < r₁ then 1 else 0 := by
      dsimp only [r₁']; split_ifs <;> omega
    have hr2_le : r₂' ≤ r₂ := min_le_left _ _
    have hr2_cast : ((r₂ - r₂' : ℕ) : ℤ) = (r₂ : ℤ) - (r₂' : ℤ) := Int.ofNat_sub hr2_le
    rw [hr2_cast]
    by_cases hm1 : m < r₁
    · simp only [if_pos hm1] at hr1_diff ⊢
      have : (r₁ : ℤ) = (r₁' : ℤ) + 1 := by linarith
      rw [this]; ring
    · simp only [if_neg hm1] at hr1_diff ⊢
      have : (r₁ : ℤ) = (r₁' : ℤ) := by linarith
      rw [this]; ring

/-- Explicit isomorphism `K_0(CompactAlg X) ≃+ ℤ` for nonempty `X`. -/
noncomputable def kGroupCompactAlgZeroEquivInt [Nonempty X] :
    KGroup (CompactAlg X) 0 ≃+ ℤ := by
  let x₀ : X := Classical.arbitrary X
  let psi : KGroup (CompactAlg X) 0 →+ ℤ :=
    kGroupLift (fun g => indA g.2)
      (fun x y p => indA_eq_of_path p)
      (fun x y z h => indA_blockSum x y z h)
      (fun x s _ h => indA_scalar x s h)
  let phi : ℤ →+ KGroup (CompactAlg X) 0 :=
    { toFun := fun k => k • kClass (genA1 x₀)
      map_zero' := zero_zsmul _
      map_add' := fun a b => add_zsmul (kClass (genA1 x₀)) a b }
  have hpsi_gen : psi (kClass (genA1 x₀)) = 1 := by
    dsimp only [psi]
    rw [kGroupLift_kClass]
    dsimp only
    have htr_fix : truncMat ({x₀} : Finset X) (genA1 x₀).val = (genA1 x₀).val := by
      refine Matrix.ext fun _ _ => ?_
      simp only [truncMat, Matrix.map_apply, truncUnit, genA1, proj1, Matrix.of_apply,
        uA_fst_inr, uA_snd_inr, Unitization.inl_zero, zero_add]
      congr 1
      rw [truncCompact_eq_sum]
      simp [cMatUnit_toOp, opEntry_matUnit]
    have hfine : IsFine ({x₀} : Finset X) (genA1 x₀) := by
      unfold IsFine; rw [htr_fix, sub_self, norm_zero]; exact proxRad_pos _
    rw [indA_eq_indF {x₀} (genA1 x₀) hfine]
    unfold indF
    have hid : idemRetract (MatAlg.mk (truncMat ({x₀} : Finset X) (genA1 x₀).val)) =
        MatAlg.mk (genA1 x₀).val := by
      rw [htr_fix]; exact idemRetract_of_idem (MatAlg.ext (genA1 x₀).2)
    have hfst0 : ((genA1 x₀).val.map uA_fst).trace = 0 := by
      simp [genA1, proj1, uA_fst_inr, Matrix.trace]
    have hres1 : (restrictF ({x₀} : Finset X)
        (idemRetract (MatAlg.mk (truncMat ({x₀} : Finset X) (genA1 x₀).val))).toMatrix).trace = 1 := by
      rw [hid, restrictF_trace_eq, hfst0]
      simp [genA1, proj1, uA_snd_inr, cMatUnit_toOp, opEntry_matUnit]
    have hr1 : idemRank (restrictF ({x₀} : Finset X)
        (idemRetract (MatAlg.mk (truncMat ({x₀} : Finset X) (genA1 x₀).val))).toMatrix)
        (restrictF_idem_of_fine hfine) = 1 := by
      have := idemRank_spec (restrictF ({x₀} : Finset X)
        (idemRetract (MatAlg.mk (truncMat ({x₀} : Finset X) (genA1 x₀).val))).toMatrix)
        (restrictF_idem_of_fine hfine)
      rw [hres1] at this; exact_mod_cast this.symm
    have hr0 : idemRank ((genA1 x₀).val.map uA_fst) (matrix_map_idem uA_fst.toRingHom (genA1 x₀).2) = 0 := by
      have := idemRank_spec ((genA1 x₀).val.map uA_fst) (matrix_map_idem uA_fst.toRingHom (genA1 x₀).2)
      rw [hfst0] at this; exact_mod_cast this.symm
    rw [hr1, hr0]; simp
  have hleft : ∀ g : KGroup (CompactAlg X) 0, phi (psi g) = g := by
    have heq : phi.comp psi = AddMonoidHom.id (KGroup (CompactAlg X) 0) := by
      refine kGroup_eq_of_kClass _ _ fun {m} x => ?_
      change (psi (kClass x)) • kClass (genA1 x₀) = kClass x
      obtain ⟨F, hF⟩ := exists_truncMat_approx x.val (proxRad_pos (MatAlg.mk x.val))
      -- Path 1: `x` → `e = idemRetract (truncMat F x)`:
      let seg : unitInterval → MatAlg m (Unitization ℂ (CompactAlg X)) := fun t =>
        ((1 - (t : ℝ) : ℝ) : ℂ) • MatAlg.mk x.val + ((t : ℝ) : ℂ) • MatAlg.mk (truncMat F x.val)
      have hseg_cont : Continuous seg :=
        ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)).smul
          continuous_const).add
        ((Complex.continuous_ofReal.comp continuous_subtype_val).smul continuous_const)
      have hxsq : x.val * x.val = x.val := x.2
      have hseg_sq : ∀ t : unitInterval, ‖seg t * seg t - seg t‖ < 1 / 4 := by
        intro t
        refine norm_sq_sub_lt_quarter (x := MatAlg.mk x.val) (MatAlg.ext hxsq) ?_
        have hsub : seg t - MatAlg.mk x.val =
            ((t : ℝ) : ℂ) • (MatAlg.mk (truncMat F x.val) - MatAlg.mk x.val) := by
          dsimp only [seg]
          have hc : ((1 - (t : ℝ) : ℝ) : ℂ) = 1 - ((t : ℝ) : ℂ) := by push_cast; ring
          rw [hc, sub_smul, one_smul, smul_sub]; abel
        rw [hsub, norm_smul, Complex.norm_real, Real.norm_of_nonneg t.2.1]
        calc (t : ℝ) * ‖MatAlg.mk (truncMat F x.val) - MatAlg.mk x.val‖
            ≤ 1 * ‖MatAlg.mk (truncMat F x.val) - MatAlg.mk x.val‖ :=
              mul_le_mul_of_nonneg_right t.2.2 (norm_nonneg _)
          _ = ‖MatAlg.mk (truncMat F x.val) - MatAlg.mk x.val‖ := one_mul _
          _ < proxRad (MatAlg.mk x.val) := hF
      let e : KMatrix (CompactAlg X) 0 m :=
        ⟨(idemRetract (MatAlg.mk (truncMat F x.val))).toMatrix,
          congrArg MatAlg.toMatrix (idemRetract_sq (isFine_sq_sub hF))⟩
      have hp1 : Path x e :=
        { toFun := fun t => ⟨(idemRetract (seg t)).toMatrix,
            congrArg MatAlg.toMatrix (idemRetract_sq (hseg_sq t))⟩
          continuous_toFun := Continuous.subtype_mk
            (MatAlg.continuous_toMatrix.comp (continuousOn_idemRetract.comp_continuous hseg_cont hseg_sq)) _
          source' := by
            apply Subtype.ext
            have h0 : seg 0 = MatAlg.mk x.val := MatAlg.ext (by simp [seg])
            change (idemRetract (seg 0)).toMatrix = x.val
            rw [h0, idemRetract_of_idem (MatAlg.ext hxsq)]
          target' := by
            apply Subtype.ext
            have h1 : seg 1 = MatAlg.mk (truncMat F x.val) :=
              MatAlg.ext (by simp [seg])
            change (idemRetract (seg 1)).toMatrix = e.val
            rw [h1] }
      -- Path 2: `e = embedF F S B` → `embedF F (diagIdem m r₁) (diagIdem (m * |F|) r₂)`:
      have he_fix : truncMat F e.val = e.val :=
        truncMat_idemRetract F _ (truncMat_fixed_of_subset Finset.Subset.rfl x.val) (isFine_sq_sub hF)
      let S : Matrix (Fin m) (Fin m) ℂ := e.val.map uA_fst
      let B : Matrix (Fin (m * F.card)) (Fin (m * F.card)) ℂ := restrictF F e.val
      have hS_idem : S * S = S := matrix_map_idem uA_fst.toRingHom e.2
      have hB_idem : B * B = B := restrictF_idem_of_fine hF
      obtain ⟨r₁, hr₁, ⟨γS⟩, _⟩ := idem_path_to_diag S hS_idem
      obtain ⟨r₂, hr₂, ⟨γB⟩, _⟩ := idem_path_to_diag B hB_idem
      let dMat : KMatrix (CompactAlg X) 0 m :=
        ⟨embedF F (diagIdem m r₁) (diagIdem (m * F.card) r₂), by
          change embedF F (diagIdem m r₁) (diagIdem (m * F.card) r₂) * _ = _
          rw [embedF_mul, diagIdem_sq, diagIdem_sq]⟩
      have hγS_val : Continuous (fun t : unitInterval => (γS t).1) :=
        continuous_subtype_val.comp γS.continuous
      have hγB_val : Continuous (fun t : unitInterval => (γB t).1) :=
        continuous_subtype_val.comp γB.continuous
      have hembed_idem : ∀ t : unitInterval, Admissible 0 (embedF F (γS t).1 (γB t).1) := fun t => by
        change embedF F (γS t).1 (γB t).1 * _ = _
        rw [embedF_mul, (γS t).2, (γB t).2]
      have hp2 : Path e dMat :=
        { toFun := fun t => ⟨embedF F (γS t).1 (γB t).1, hembed_idem t⟩
          continuous_toFun := Continuous.subtype_mk
            ((continuous_embedF F).comp (hγS_val.prodMk hγB_val)) hembed_idem
          source' := by
            apply Subtype.ext
            change embedF F (γS 0).1 (γB 0).1 = e.val
            simp only [Path.source, S, B]
            rw [embedF_truncMat, he_fix]
          target' := by
            apply Subtype.ext
            change embedF F (γS 1).1 (γB 1).1 = dMat.val
            simp [dMat] }
      rw [kClass_eq_of_path hp1, kClass_eq_of_path hp2, kClass_embedF_diag x₀ F m r₁ r₂ hr₁ hr₂]
      congr 1
      rw [map_zsmul, hpsi_gen, smul_eq_mul, mul_one]
    intro g
    exact congrArg (fun f : KGroup (CompactAlg X) 0 →+ KGroup (CompactAlg X) 0 => f g) heq
  have hright : ∀ k : ℤ, psi (phi k) = k := by
    intro k
    change psi (k • kClass (genA1 x₀)) = k
    rw [map_zsmul, hpsi_gen, smul_eq_mul, mul_one]
  exact
    { toFun := psi
      invFun := phi
      left_inv := hleft
      right_inv := hright
      map_add' := psi.map_add }

/-- Final K-theory isomorphism `K_*(CompactAlg X) ≃+ K_*(ℂ)` for both `degree ∈ {0, 1}`. -/
theorem kGroup_compactAlg_equiv_complex [Nonempty X] (degree : Fin 2) :
    Nonempty (KGroup (CompactAlg X) degree ≃+ KGroup ℂ degree) := by
  fin_cases degree
  · exact ⟨kGroupCompactAlgZeroEquivInt.trans kGroupComplexZeroEquivInt.symm⟩
  · change Nonempty (KGroup (CompactAlg X) 1 ≃+ KGroup ℂ 1)
    have : Subsingleton (KGroup (CompactAlg X) 1) := subsingleton_kGroup_compactAlg_one
    have : Subsingleton (KGroup ℂ 1) := subsingleton_kGroup_complex_one
    exact ⟨{
      toFun := fun _ => 0
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      map_add' := fun _ _ => by simp }⟩

end CompactK0

end MO149377

-- === Main.lean ===
open MO149377

theorem OMA.solution : type_of% @OMA.S_mo_149377.main := by
  intro n
  have : Nonempty (SpaceIdx n) := ⟨ULift.up (0, 0)⟩
  refine ⟨CompactAlg (SpaceIdx n), inferInstance, ?_, ?_, ?_⟩
  · exact compactAlg_isSimple
  · intro degree
    exact kGroup_compactAlg_equiv_complex degree
  · exact ⟨homeoToAut n, homeoToAut_injective n⟩
