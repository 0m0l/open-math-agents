import OMAStatements.S_mo_272631

open OMA.S_mo_272631
open scoped BigOperators Matrix.Norms.Operator Topology

private noncomputable def rowEval {I : Type} [Fintype I]
    (i : I) (f : I → ℝ) : Matrix I I ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => ∑ j, A i j * f j
      map_add' := by intro A B; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro c A; simp [Finset.mul_sum, mul_assoc] }

private theorem rowEval_apply {I : Type} [Fintype I]
    (i : I) (f : I → ℝ) (A : Matrix I I ℝ) :
    rowEval i f A = ∑ j, A i j * f j := rfl

private noncomputable def entryEval {I : Type} [Fintype I]
    (i j : I) : Matrix I I ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private theorem exp_nonnegative {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (hA : ∀ i j, 0 ≤ A i j) :
    ∀ i j, 0 ≤ NormedSpace.exp A i j := by
  have hpow : ∀ n : ℕ, ∀ i j, 0 ≤ (A ^ n) i j := by
    intro n
    induction n with
    | zero =>
      intro i j
      simp only [pow_zero, Matrix.one_apply]
      split <;> norm_num
    | succ n ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (hA l j)
  intro i j
  change 0 ≤ entryEval i j (NormedSpace.exp A)
  rw [NormedSpace.exp_eq_tsum ℝ, (entryEval i j).map_tsum
    (NormedSpace.expSeries_summable' (𝕂 := ℝ) A)]
  exact tsum_nonneg fun n =>
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hpow n i j)

private theorem exp_row_one {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (hA : ∀ i, ∑ j, A i j = 0) :
    ∀ i, ∑ j, NormedSpace.exp A i j = 1 := by
  let v : I → ℝ := fun _ => 1
  have hz : A.mulVec v = 0 := by
    funext i
    simpa [v, Matrix.mulVec, dotProduct] using hA i
  have hp (n : ℕ) : (A ^ (n + 1)).mulVec v = 0 := by
    rw [pow_succ, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero]
  intro i
  have hr (B : Matrix I I ℝ) : rowEval i v B = B.mulVec v i := rfl
  have he (n : ℕ) (hn : n ≠ 0) :
      rowEval i v (((n.factorial : ℝ)⁻¹) • A ^ n) = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [hr, Matrix.smul_mulVec, hp]
    simp
  have hs : rowEval i v (NormedSpace.exp A) = 1 := by
    rw [NormedSpace.exp_eq_tsum ℝ, (rowEval i v).map_tsum
      (NormedSpace.expSeries_summable' (𝕂 := ℝ) A), tsum_eq_single 0 he]
    simp [hr, v, Matrix.one_mulVec]
  simpa [rowEval_apply, v] using hs

private theorem exp_of_generator_nonnegative {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (hA : ∀ i j, i ≠ j → 0 ≤ A i j)
    (c : ℝ) (hc : ∀ i, 0 ≤ A i i + c) (t : ℝ) (ht : 0 ≤ t) :
    ∀ i j, 0 ≤ NormedSpace.exp (t • A) i j := by
  let B := A + c • (1 : Matrix I I ℝ)
  have hb : ∀ i j, 0 ≤ (t • B) i j := by
    intro i j
    by_cases hij : i = j
    · subst j
      simpa [B, Matrix.one_apply] using mul_nonneg ht (hc i)
    · simpa [B, Matrix.one_apply, hij] using mul_nonneg ht (hA i j hij)
  have heq : t • A = t • B + (-(t * c)) • (1 : Matrix I I ℝ) := by
    simp only [B, smul_add, smul_smul, neg_smul, add_neg_cancel_right]
  have hcom : Commute (t • B) ((-(t * c)) • (1 : Matrix I I ℝ)) :=
    (Commute.one_right (t • B)).smul_right _
  have hscalar :
      NormedSpace.exp ((-(t * c)) • (1 : Matrix I I ℝ)) =
        Real.exp (-(t * c)) • 1 := by
    let a := -(t * c)
    let L : ℝ →L[ℝ] Matrix I I ℝ :=
      LinearMap.toContinuousLinearMap (Algebra.linearMap ℝ (Matrix I I ℝ))
    have hL (r : ℝ) : L r = r • 1 := Algebra.algebraMap_eq_smul_one r
    change NormedSpace.exp (a • (1 : Matrix I I ℝ)) = Real.exp a • 1
    rw [← hL (Real.exp a), Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ (𝔸 := ℝ),
      L.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℝ) a),
      NormedSpace.exp_eq_tsum ℝ (𝔸 := Matrix I I ℝ)]
    apply tsum_congr
    intro n
    simp [hL, smul_pow, smul_smul, smul_eq_mul]
  intro i j
  rw [heq, Matrix.exp_add_of_commute _ _ hcom, hscalar, mul_smul_comm, mul_one]
  exact mul_nonneg (Real.exp_nonneg _) (exp_nonnegative _ hb i j)

private theorem rate_action {S : Type} [Fintype S] [DecidableEq S]
    (p : S → S → ℝ) (g : ℕ → ℝ) {k : ℕ} (η : Config S k) (f : Config S k → ℝ) :
    ∑ ξ, rate p g η ξ * f ξ =
      ∑ x, ∑ y, p x y * g (η.val x) * f (jump η x y) := by
  classical
  simp only [rate, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  simp [mul_ite, ite_mul]

private theorem generator_action {S : Type} [Fintype S] [DecidableEq S]
    (p : S → S → ℝ) (g : ℕ → ℝ) (k : ℕ) (η : Config S k) (f : Config S k → ℝ) :
    ∑ ξ, generator p g k η ξ * f ξ =
      ∑ x, ∑ y, p x y * g (η.val x) * (f (jump η x y) - f η) := by
  classical
  simp only [generator, sub_mul, Finset.sum_sub_distrib, mul_sub]
  rw [rate_action]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have h := rate_action p g η (fun _ => (1 : ℝ))
  simp only [mul_one] at h
  rw [h]
  simp only [Finset.sum_mul]

private theorem expectation_bound {S : Type} [Fintype S]
    {P : (k : ℕ) → ℝ → Matrix (Config S k) (Config S k) ℝ}
    {k : ℕ} {t : ℝ} {η : Config S k}
    (hpos : ∀ ξ, 0 ≤ P k t η ξ) (hsum : ∑ ξ, P k t η ξ = 1)
    {f : (k : ℕ) → Config S k → ℝ} {a : ℝ}
    (hf : ∀ ξ, |f k ξ| ≤ a) : |act P t f k η| ≤ a := by
  calc
    |act P t f k η| ≤ ∑ ξ, |P k t η ξ * f k ξ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ξ, P k t η ξ * a := by
      apply Finset.sum_le_sum
      intro ξ _
      rw [abs_mul, abs_of_nonneg (hpos ξ)]
      exact mul_le_mul_of_nonneg_left (hf ξ) (hpos ξ)
    _ = a := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Exponentiate the finite generator in each particle-count sector and use
the uniform contraction bound to control the tail of the disjoint union. -/
theorem OMA.solution : type_of% @OMA.S_mo_272631.main := by
  classical
  intro S _ _ p g hp _ _ hg _
  let Q := generator p g
  let P (k : ℕ) (t : ℝ) := NormedSpace.exp (t • Q k)
  have hzero (k : ℕ) : P k 0 = 1 := by simp [P, NormedSpace.exp_zero]
  have hadd (k : ℕ) (s t : ℝ) : P k (s + t) = P k s * P k t := by
    simp only [P, add_smul]
    apply Matrix.exp_add_of_commute
    exact ((Commute.refl (Q k)).smul_left s).smul_right t
  have hr (k : ℕ) (η ξ : Config S k) : 0 ≤ rate p g η ξ := by
    simp only [rate]
    apply Finset.sum_nonneg
    intro x _
    apply Finset.sum_nonneg
    intro y _
    exact mul_nonneg (mul_nonneg (hp x y) (hg (η.val x))) (by split <;> norm_num)
  have hpos (k : ℕ) (t : ℝ) (ht : 0 ≤ t) : ∀ η ξ, 0 ≤ P k t η ξ := by
    let c := ∑ η : Config S k, ∑ ξ : Config S k, rate p g η ξ
    apply exp_of_generator_nonnegative (Q k) _ c _ t ht
    · intro η ξ h
      simpa [Q, generator, h] using hr k η ξ
    · intro η
      have hc : (∑ ξ, rate p g η ξ) ≤ c :=
        Finset.single_le_sum (fun ζ _ => Finset.sum_nonneg fun ξ _ => hr k ζ ξ)
          (Finset.mem_univ η)
      simp only [Q, generator, if_true]
      have := hr k η η
      linarith
  have hsum (k : ℕ) (t : ℝ) : ∀ η, ∑ ξ, P k t η ξ = 1 := by
    apply exp_row_one
    intro η
    have h := generator_action p g k η (fun _ => 1)
    simp only [mul_one, sub_self, mul_zero, Finset.sum_const_zero] at h
    simp [Q, Matrix.smul_apply, ← Finset.mul_sum, h]
  have hder (k : ℕ) (η : Config S k) (f : Config S k → ℝ) :
      HasDerivAt (fun t => ∑ ξ, P k t η ξ * f ξ) (zeroRange p g η f) 0 := by
    have h := hasDerivAt_exp_smul_const (Q k) (0 : ℝ)
    simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h
    have hm := (rowEval η f).hasFDerivAt.comp_hasDerivAt 0 h
    change HasDerivAt (fun t => rowEval η f (P k t)) (rowEval η f (Q k)) 0 at hm
    simpa only [rowEval_apply, Q, generator_action, zeroRange] using hm
  have hinit (f : (k : ℕ) → Config S k → ℝ) (k : ℕ) (η : Config S k) :
      act P 0 f k η = f k η := by
    simp [act, hzero, Matrix.one_apply, ite_mul]
  refine ⟨P, ⟨hzero, fun k s t _ _ => hadd k s t, hpos, fun k t _ => hsum k t, ?_, ?_⟩,
    hder, ?_⟩
  · intro t ht f hf ε hε
    obtain ⟨N, hN⟩ := hf (ε / 2) (by positivity)
    refine ⟨N, fun k hk η => ?_⟩
    have h := expectation_bound (P := P) (η := η)
      (hpos k t ht η) (hsum k t η) (fun ξ => (hN k hk ξ).le)
    exact lt_of_le_of_lt h (by linarith)
  · intro f hf ε hε
    obtain ⟨N, hN⟩ := hf (ε / 3) (by positivity)
    let I := Σ k : Fin N, Config S k.val
    have hloc (i : I) : ∀ᶠ t : ℝ in 𝓝 0,
        |act P t f i.1.val i.2 - f i.1.val i.2| < ε := by
      have hcont : ContinuousAt (fun t => act P t f i.1.val i.2) 0 :=
        (hder i.1.val i.2 (f i.1.val)).continuousAt
      rw [ContinuousAt, hinit f, Metric.tendsto_nhds] at hcont
      simpa [Real.dist_eq] using hcont ε hε
    have hall := Filter.eventually_all.mpr hloc
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hall
    refine ⟨δ, hδ, fun t ht htδ k η => ?_⟩
    by_cases hk : k < N
    · exact hball (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg ht] using htδ)
        ⟨⟨k, hk⟩, η⟩
    · have htail := hN k (by omega)
      have h := expectation_bound (P := P) (η := η)
        (hpos k t ht η) (hsum k t η) (fun ξ => (htail ξ).le)
      exact (abs_sub _ _).trans_lt (by linarith [htail η])
  · intro f hf ε hε
    obtain ⟨N, hN⟩ := hf
    let I := Σ k : Fin N, Config S k.val
    have hslope (i : I) :
        HasDerivAt (fun t => act P t f i.1.val i.2)
          (zeroRange p g i.2 (f i.1.val)) 0 := hder i.1.val i.2 (f i.1.val)
    have hloc (i : I) : ∀ᶠ t : ℝ in 𝓝[>] 0,
        |t⁻¹ * (act P t f i.1.val i.2 - f i.1.val i.2) -
          zeroRange p g i.2 (f i.1.val)| < ε := by
      have h := Metric.tendsto_nhds.mp (hslope i).tendsto_slope_zero_right ε hε
      simpa [zero_add, smul_eq_mul, Real.dist_eq, hinit f] using h
    have hall := eventually_nhdsWithin_iff.mp (Filter.eventually_all.mpr hloc)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hall
    refine ⟨δ, hδ, fun t ht htδ k η => ?_⟩
    by_cases hk : k < N
    · exact hball (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg ht.le] using htδ)
        ht ⟨⟨k, hk⟩, η⟩
    · have htail := hN k (by omega)
      simpa [act, zeroRange, htail] using hε
