-- Credit: @dynamicwebpaige
import OMAReductions.R_arxiv_2608_11726_R1

open OMA.S_arxiv_2608_11726
open scoped Matrix Matrix.Norms.Frobenius NNReal Topology

namespace OMA.Proof_arxiv_2608_11726_R1_H1

noncomputable section

/-! ### Section 1: Matrix group closure and Frobenius norm invariance -/

private lemma matrices_one_mem {n : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin n) ℝ)) :
    (1 : Mat n) ∈ matrices H :=
  ⟨1, H.one_mem, rfl⟩

private lemma matrices_mul_mem {n : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin n) ℝ))
    {a b : Mat n} (ha : a ∈ matrices H) (hb : b ∈ matrices H) :
    a * b ∈ matrices H := by
  rcases ha with ⟨u, hu, rfl⟩
  rcases hb with ⟨v, hv, rfl⟩
  exact ⟨u * v, H.mul_mem hu hv, rfl⟩

private lemma matrices_list_prod_mem {n : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin n) ℝ)) :
    ∀ L : List (Mat n), (∀ X ∈ L, X ∈ matrices H) → L.prod ∈ matrices H
  | [], _ => matrices_one_mem H
  | a :: l, hL =>
      matrices_mul_mem H (hL a (by simp))
        (matrices_list_prod_mem H l (fun X hX => hL X (by simp [hX])))

private lemma transpose_mul_self_of_mem_matrices {n : ℕ}
    {H : Subgroup (Matrix.unitaryGroup (Fin n) ℝ)} {g : Mat n} (hg : g ∈ matrices H) :
    gᵀ * g = 1 := by
  rcases hg with ⟨u, -, rfl⟩
  have hmul : star (u : Mat n) * (u : Mat n) = 1 := (Unitary.mem_iff.mp u.2).1
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hmul

private lemma frobenius_norm_sq_eq_trace {n : ℕ} (A : Mat n) :
    ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [Matrix.frobenius_norm_def]
  have hnonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
  have h12 : (1 / 2 : ℝ) * (2 : ℕ) = 1 := by norm_num
  rw [h12, Real.rpow_one]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

private lemma frobenius_norm_mul_of_mem_matrices {n : ℕ}
    {H : Subgroup (Matrix.unitaryGroup (Fin n) ℝ)} {g : Mat n} (hg : g ∈ matrices H) (M : Mat n) :
    ‖g * M‖ = ‖M‖ := by
  have hsq : ‖g * M‖ ^ 2 = ‖M‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace, Matrix.transpose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc gᵀ g M, transpose_mul_self_of_mem_matrices hg,
      Matrix.one_mul]
  nlinarith [norm_nonneg (g * M), norm_nonneg M]

/-! ### Section 2: Strict Fréchet derivatives and local bi-Lipschitz estimates in Banach algebras -/

section BanachAlgebra

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

private def linComb {m : ℕ} (v : Fin m → 𝔸) : (Fin m → ℝ) →L[ℝ] 𝔸 :=
  ∑ i : Fin m, (ContinuousLinearMap.proj (R := ℝ) i).smulRight (v i)

private lemma linComb_apply {m : ℕ} (v : Fin m → 𝔸) (c : Fin m → ℝ) :
    linComb v c = ∑ i : Fin m, c i • v i := by
  simp [linComb]

private def leftMulCLM (g₀ : 𝔸) : 𝔸 →L[ℝ] 𝔸 :=
  ContinuousLinearMap.mul ℝ 𝔸 g₀

private lemma leftMulCLM_apply (g₀ M : 𝔸) : leftMulCLM g₀ M = g₀ * M := rfl

private def diffMap {m : ℕ} (g₀ : 𝔸) (v : Fin m → 𝔸) : (Fin m → ℝ) →L[ℝ] 𝔸 :=
  (leftMulCLM g₀).comp (linComb v)

private lemma diffMap_apply {m : ℕ} (g₀ : 𝔸) (v : Fin m → 𝔸) (c : Fin m → ℝ) :
    diffMap g₀ v c = g₀ * ∑ i : Fin m, c i • v i := by
  simp [diffMap, leftMulCLM_apply, linComb_apply, Finset.mul_sum]

private lemma secondKind_at_zero {m : ℕ} (g₀ : 𝔸) (v : Fin m → 𝔸) :
    g₀ * (List.ofFn (fun i : Fin m => NormedSpace.exp ((0 : Fin m → ℝ) i • v i))).prod = g₀ := by
  have h1 : (List.ofFn (fun i : Fin m => NormedSpace.exp ((0 : Fin m → ℝ) i • v i))).prod = 1 := by
    have : List.ofFn (fun i : Fin m => NormedSpace.exp ((0 : Fin m → ℝ) i • v i)) =
        List.replicate m (1 : 𝔸) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp
    rw [this, List.prod_replicate, one_pow]
  rw [h1, mul_one]

private lemma hasStrictFDerivAt_list_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ L : List ((E → 𝔸) × (E →L[ℝ] 𝔸)),
      (∀ p ∈ L, p.1 0 = 1 ∧ HasStrictFDerivAt p.1 p.2 0) →
      (L.map (fun p => p.1 0)).prod = 1 ∧
      HasStrictFDerivAt (fun x => (L.map (fun p => p.1 x)).prod) (L.map Prod.snd).sum 0
  | [], _ => ⟨rfl, hasStrictFDerivAt_const (1 : 𝔸) 0⟩
  | p :: ps, hL => by
      have hp := hL p (by simp)
      have ih := hasStrictFDerivAt_list_prod ps (fun q hq => hL q (by simp [hq]))
      refine ⟨by simp [hp.1, ih.1], ?_⟩
      have hm := hp.2.mul' ih.2
      have hderiv_eq :
          p.1 0 • (ps.map Prod.snd).sum + MulOpposite.op (ps.map (fun q => q.1 0)).prod • p.2 =
            (List.map Prod.snd (p :: ps)).sum := by
        ext h
        simp [hp.1, ih.1, add_comm]
      rw [hderiv_eq] at hm
      exact hm

variable [CompleteSpace 𝔸]

private lemma hasStrictFDerivAt_firstKind {m : ℕ} (g₀ : 𝔸) (v : Fin m → 𝔸) :
    HasStrictFDerivAt (fun c : Fin m → ℝ => g₀ * NormedSpace.exp (∑ i : Fin m, c i • v i))
      (diffMap g₀ v) 0 := by
  have hlin : HasStrictFDerivAt (linComb v) (linComb v) 0 := (linComb v).hasStrictFDerivAt
  have hexp : HasStrictFDerivAt (NormedSpace.exp : 𝔸 → 𝔸)
      (1 : 𝔸 →L[ℝ] 𝔸) (linComb v 0) := by
    simpa only [map_zero] using (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := 𝔸))
  have hcomp : HasStrictFDerivAt (fun c : Fin m → ℝ => NormedSpace.exp (linComb v c))
      (linComb v) 0 := by
    have h := hexp.comp 0 hlin
    have h1 : (1 : 𝔸 →L[ℝ] 𝔸).comp (linComb v) = linComb v := by
      ext c
      simp
    rwa [h1] at h
  have hmul := (leftMulCLM g₀).hasStrictFDerivAt.comp 0 hcomp
  simpa only [Function.comp_def, leftMulCLM_apply, linComb_apply, diffMap] using hmul

private lemma hasStrictFDerivAt_secondKind {m : ℕ} (g₀ : 𝔸) (v : Fin m → 𝔸) :
    HasStrictFDerivAt
      (fun c : Fin m → ℝ => g₀ * (List.ofFn (fun i : Fin m => NormedSpace.exp (c i • v i))).prod)
      (diffMap g₀ v) 0 := by
  let L : List (((Fin m → ℝ) → 𝔸) × ((Fin m → ℝ) →L[ℝ] 𝔸)) :=
    List.ofFn fun i : Fin m =>
      ((fun c : Fin m → ℝ => NormedSpace.exp (c i • v i)),
        (ContinuousLinearMap.proj (R := ℝ) i).smulRight (v i))
  have hL : ∀ p ∈ L, p.1 0 = 1 ∧ HasStrictFDerivAt p.1 p.2 0 := by
    intro p hp
    rw [List.mem_ofFn] at hp
    rcases hp with ⟨i, rfl⟩
    refine ⟨by simp, ?_⟩
    let lᵢ : (Fin m → ℝ) →L[ℝ] 𝔸 := (ContinuousLinearMap.proj (R := ℝ) i).smulRight (v i)
    have hexp : HasStrictFDerivAt (NormedSpace.exp : 𝔸 → 𝔸) (1 : 𝔸 →L[ℝ] 𝔸) (lᵢ 0) := by
      simpa only [map_zero] using (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := 𝔸))
    have hc := hexp.comp 0 lᵢ.hasStrictFDerivAt
    have h1 : (1 : 𝔸 →L[ℝ] 𝔸).comp lᵢ = lᵢ := by
      ext c
      simp
    rw [h1] at hc
    simpa only [Function.comp_def, lᵢ, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply] using hc
  have hprod := (hasStrictFDerivAt_list_prod L hL).2
  have hfn : (fun c : Fin m → ℝ => (L.map (fun p => p.1 c)).prod) =
      (fun c : Fin m → ℝ => (List.ofFn (fun i : Fin m => NormedSpace.exp (c i • v i))).prod) := by
    funext c
    simp [L, List.map_ofFn, Function.comp_def]
  have hsum : (L.map Prod.snd).sum = linComb v := by
    simp [L, List.map_ofFn, Function.comp_def, List.sum_ofFn, linComb]
  rw [hfn, hsum] at hprod
  have hmul := (leftMulCLM g₀).hasStrictFDerivAt.comp 0 hprod
  simpa only [Function.comp_def, leftMulCLM_apply, diffMap] using hmul

private lemma exists_closedBall_antilipschitz_of_hasStrictFDerivAt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : E → F} {D : E →L[ℝ] F} (hΦ : HasStrictFDerivAt Φ D 0)
    {ε c₀ : ℝ} (hε : 0 < ε) (hc₀ : 0 < c₀)
    (hD : ∀ c, c₀ * ‖c‖ ≤ ‖D c‖) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ ε ∧
      ∀ c₁ ∈ Metric.closedBall (0 : E) η₀,
      ∀ c₂ ∈ Metric.closedBall (0 : E) η₀,
        (c₀ / 2) * ‖c₁ - c₂‖ ≤ ‖Φ c₁ - Φ c₂‖ := by
  have hbound := hΦ.isLittleO.bound (half_pos hc₀)
  rw [Metric.eventually_nhds_iff] at hbound
  obtain ⟨r, hrpos, hr⟩ := hbound
  refine ⟨min ε (r / 2), lt_min hε (half_pos hrpos), min_le_left _ _, fun c₁ hc₁ c₂ hc₂ => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hc₁ hc₂
  have hp : dist (c₁, c₂) ((0 : E), (0 : E)) < r := by
    rw [Prod.dist_eq, dist_zero_right, dist_zero_right]
    exact max_lt (lt_of_le_of_lt (hc₁.trans (min_le_right _ _)) (half_lt_self hrpos))
      (lt_of_le_of_lt (hc₂.trans (min_le_right _ _)) (half_lt_self hrpos))
  have herr : ‖Φ c₁ - Φ c₂ - D (c₁ - c₂)‖ ≤ (c₀ / 2) * ‖c₁ - c₂‖ := hr hp
  have htri : ‖D (c₁ - c₂)‖ ≤ ‖Φ c₁ - Φ c₂‖ + ‖Φ c₁ - Φ c₂ - D (c₁ - c₂)‖ := by
    have heq : D (c₁ - c₂) = (Φ c₁ - Φ c₂) - (Φ c₁ - Φ c₂ - D (c₁ - c₂)) := by abel
    calc ‖D (c₁ - c₂)‖ = ‖(Φ c₁ - Φ c₂) - (Φ c₁ - Φ c₂ - D (c₁ - c₂))‖ := congrArg norm heq
      _ ≤ ‖Φ c₁ - Φ c₂‖ + ‖Φ c₁ - Φ c₂ - D (c₁ - c₂)‖ := norm_sub_le _ _
  linarith [hD (c₁ - c₂)]

private lemma exists_closedBall_antilipschitz_firstKind {m : ℕ} (g₀ : 𝔸) (v : Fin m → 𝔸)
    {ε c₀ : ℝ} (hε : 0 < ε) (hc₀ : 0 < c₀)
    (hD : ∀ c : Fin m → ℝ, c₀ * ‖c‖ ≤ ‖g₀ * ∑ i : Fin m, c i • v i‖) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ ε ∧
      ∀ c₁ ∈ Metric.closedBall (0 : Fin m → ℝ) η₀,
      ∀ c₂ ∈ Metric.closedBall (0 : Fin m → ℝ) η₀,
        (c₀ / 2) * ‖c₁ - c₂‖ ≤
          ‖g₀ * NormedSpace.exp (∑ i : Fin m, c₁ i • v i) -
            g₀ * NormedSpace.exp (∑ i : Fin m, c₂ i • v i)‖ :=
  exists_closedBall_antilipschitz_of_hasStrictFDerivAt
    (hasStrictFDerivAt_firstKind g₀ v) hε hc₀ (fun c => by simpa [diffMap_apply] using hD c)

private lemma exists_closedBall_antilipschitz_secondKind {m : ℕ} (g₀ : 𝔸) (v : Fin m → 𝔸)
    {ε c₀ : ℝ} (hε : 0 < ε) (hc₀ : 0 < c₀)
    (hD : ∀ c : Fin m → ℝ, c₀ * ‖c‖ ≤ ‖g₀ * ∑ i : Fin m, c i • v i‖) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ ε ∧
      ∀ c₁ ∈ Metric.closedBall (0 : Fin m → ℝ) η₀,
      ∀ c₂ ∈ Metric.closedBall (0 : Fin m → ℝ) η₀,
        (c₀ / 2) * ‖c₁ - c₂‖ ≤
          ‖g₀ * (List.ofFn (fun i : Fin m => NormedSpace.exp (c₁ i • v i))).prod -
            g₀ * (List.ofFn (fun i : Fin m => NormedSpace.exp (c₂ i • v i))).prod‖ :=
  exists_closedBall_antilipschitz_of_hasStrictFDerivAt
    (hasStrictFDerivAt_secondKind g₀ v) hε hc₀ (fun c => by simpa [diffMap_apply] using hD c)

private lemma exists_ball_maps_to_ball_secondKind {m : ℕ} (g₀ : 𝔸) (v : Fin m → 𝔸)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ c : Fin m → ℝ, (∀ i, |c i| ≤ δ) →
        g₀ * (List.ofFn (fun i : Fin m => NormedSpace.exp (c i • v i))).prod ∈
          Metric.ball g₀ ε := by
  have hcont := (hasStrictFDerivAt_secondKind g₀ v).continuousAt
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨r, hrpos, hr⟩ := hcont ε hε
  refine ⟨r / 2, half_pos hrpos, fun c hc => ?_⟩
  rw [Metric.mem_ball]
  have h0 : dist (g₀ * (List.ofFn (fun i : Fin m => NormedSpace.exp (c i • v i))).prod)
      (g₀ * (List.ofFn (fun i : Fin m => NormedSpace.exp ((0 : Fin m → ℝ) i • v i))).prod) < ε := by
    apply hr
    rw [dist_zero_right]
    have hnorm : ‖c‖ ≤ r / 2 := (pi_norm_le_iff_of_nonneg (half_pos hrpos).le).mpr hc
    linarith
  rwa [secondKind_at_zero g₀ v] at h0

end BanachAlgebra

/-! ### Section 3: Coercivity for linearly independent directions in `Mat n` -/

private lemma exists_pos_mul_norm_le_leftMul_sum {n m : ℕ}
    {H : Subgroup (Matrix.unitaryGroup (Fin n) ℝ)} {g₀ : Mat n} (hg₀ : g₀ ∈ matrices H)
    {v : Fin m → Mat n} (hv : LinearIndependent ℝ v) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : Fin m → ℝ, c₀ * ‖c‖ ≤ ‖g₀ * ∑ i : Fin m, c i • v i‖ := by
  let L : (Fin m → ℝ) →ₗ[ℝ] Mat n :=
    { toFun := fun c => g₀ * ∑ i : Fin m, c i • v i
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, mul_add]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, ← Finset.smul_sum,
          mul_smul_comm] }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    have hnorm0 : ‖g₀ * ∑ i : Fin m, c i • v i‖ = 0 := by
      change ‖L c‖ = 0
      rw [hc, norm_zero]
    rw [frobenius_norm_mul_of_mem_matrices hg₀, norm_eq_zero] at hnorm0
    ext i
    exact Fintype.linearIndependent_iff.mp hv c hnorm0 i
  obtain ⟨K, hKpos, hK⟩ := L.injective_iff_antilipschitz.mp hinj
  have hKposR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
  refine ⟨(K : ℝ)⁻¹, inv_pos.mpr hKposR, fun c => ?_⟩
  have hbd : ‖c‖ ≤ (K : ℝ) * ‖L c‖ := by
    have hdist := hK.le_mul_dist c 0
    simpa [dist_zero_right] using hdist
  rw [inv_mul_le_iff₀ hKposR]
  exact hbd

/-! ### Section 4: Grid packing and lower Minkowski dimension bound -/

private lemma externalCoveringNumber_ne_top_of_totallyBounded {n : ℕ} {A : Set (Mat n)}
    (hA : TotallyBounded A) {δ : ℝ≥0} (hδ : 0 < δ) :
    Metric.externalCoveringNumber δ A ≠ ⊤ := by
  obtain ⟨N, -, hNfin, hNcov⟩ := Metric.exists_finite_isCover_of_totallyBounded hδ.ne' hA
  exact ne_top_of_le_ne_top (Set.encard_ne_top_iff.mpr hNfin) hNcov.externalCoveringNumber_le_encard

private lemma lowerMinkowskiAtLeast_of_antilipschitz_closedBall {n m : ℕ} {A : Set (Mat n)}
    (hA : TotallyBounded A) {Φ : (Fin m → ℝ) → Mat n} {η₀ K : ℝ}
    (hη₀ : 0 < η₀) (hK : 0 < K)
    (hmem : ∀ c ∈ Metric.closedBall (0 : Fin m → ℝ) η₀, Φ c ∈ A)
    (hlip : ∀ c₁ ∈ Metric.closedBall (0 : Fin m → ℝ) η₀,
      ∀ c₂ ∈ Metric.closedBall (0 : Fin m → ℝ) η₀,
        K * ‖c₁ - c₂‖ ≤ ‖Φ c₁ - Φ c₂‖) :
    lowerMinkowskiAtLeast A (m : ℝ) := by
  intro q hq
  let C₁ : ℝ := K * η₀ / 5
  have hC₁ : 0 < C₁ := by positivity
  have hmq : 0 < (m : ℝ) - q := sub_pos.mpr hq
  let M : ℝ := (-(m : ℝ) * Real.log C₁) / ((m : ℝ) - q)
  refine ⟨Real.exp (-M), Real.exp_pos (-M), fun δ hδ hδη => ?_⟩
  have hδpos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  let h : ℝ := 5 * (δ : ℝ) / K
  have hhpos : 0 < h := by positivity
  let N : ℕ := Nat.floor (η₀ / h) + 1
  let grid : (Fin m → Fin N) → (Fin m → ℝ) := fun k i => (k i : ℝ) * h
  have hgrid_mem : ∀ k : Fin m → Fin N, grid k ∈ Metric.closedBall (0 : Fin m → ℝ) η₀ := by
    intro k
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hη₀.le]
    intro i
    have hki_le : (k i : ℕ) ≤ Nat.floor (η₀ / h) := Nat.lt_succ_iff.mp (k i).2
    have hki_real : (k i : ℝ) ≤ η₀ / h :=
      (Nat.cast_le.mpr hki_le).trans (Nat.floor_le (by positivity))
    have hnonneg : 0 ≤ (k i : ℝ) * h := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    calc (k i : ℝ) * h ≤ (η₀ / h) * h := mul_le_mul_of_nonneg_right hki_real hhpos.le
      _ = η₀ := div_mul_cancel₀ η₀ hhpos.ne'
  have hgrid_sep : ∀ k₁ k₂ : Fin m → Fin N, k₁ ≠ k₂ → 5 * (δ : ℝ) ≤ ‖Φ (grid k₁) - Φ (grid k₂)‖ := by
    intro k₁ k₂ hne
    have hex : ∃ i : Fin m, k₁ i ≠ k₂ i := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases hex with ⟨i, hi⟩
    have hdiff : (1 : ℝ) ≤ |(k₁ i : ℝ) - (k₂ i : ℝ)| := by
      have hne_nat : (k₁ i : ℕ) ≠ (k₂ i : ℕ) := fun h => hi (Fin.ext h)
      rcases lt_or_gt_of_ne hne_nat with hlt | hgt
      · have h1 : (k₁ i : ℝ) + 1 ≤ (k₂ i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        rw [abs_of_neg (by linarith)]
        linarith
      · have h1 : (k₂ i : ℝ) + 1 ≤ (k₁ i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        rw [abs_of_pos (by linarith)]
        linarith
    have hnorm_grid : h ≤ ‖grid k₁ - grid k₂‖ := by
      have hcoord : ‖(grid k₁ - grid k₂) i‖ ≤ ‖grid k₁ - grid k₂‖ := norm_le_pi_norm _ i
      have hcalc : ‖(grid k₁ - grid k₂) i‖ = |(k₁ i : ℝ) - (k₂ i : ℝ)| * h := by
        simp only [Pi.sub_apply, grid, ← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hhpos]
      rw [hcalc] at hcoord
      calc h = 1 * h := (one_mul h).symm
        _ ≤ |(k₁ i : ℝ) - (k₂ i : ℝ)| * h := mul_le_mul_of_nonneg_right hdiff hhpos.le
        _ ≤ ‖grid k₁ - grid k₂‖ := hcoord
    calc 5 * (δ : ℝ) = K * h := by simp only [h]; field_simp [hK.ne']
      _ ≤ K * ‖grid k₁ - grid k₂‖ := mul_le_mul_of_nonneg_left hnorm_grid hK.le
      _ ≤ ‖Φ (grid k₁) - Φ (grid k₂)‖ := hlip _ (hgrid_mem k₁) _ (hgrid_mem k₂)
  have hinj : Function.Injective (fun k : Fin m → Fin N => Φ (grid k)) := by
    intro k₁ k₂ heq
    dsimp only at heq
    by_contra hne
    have h5 := hgrid_sep k₁ k₂ hne
    rw [heq, sub_self, norm_zero] at h5
    linarith
  let S : Set (Mat n) := Set.range (fun k : Fin m → Fin N => Φ (grid k))
  have hS_sub : S ⊆ A := by
    rintro _ ⟨k, rfl⟩
    exact hmem _ (hgrid_mem k)
  have hS_sep : Metric.IsSeparated (↑(2 * δ) : ENNReal) S := by
    rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ hne
    have hk : k₁ ≠ k₂ := fun h => hne (by rw [h])
    have h5 := hgrid_sep k₁ k₂ hk
    have hgt : (2 * (δ : ℝ)) < dist (Φ (grid k₁)) (Φ (grid k₂)) := by
      rw [dist_eq_norm]
      linarith
    rw [edist_dist]
    have hcoe : (↑(2 * δ) : ENNReal) = ENNReal.ofReal (2 * (δ : ℝ)) := by
      rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]
      norm_cast
    rw [hcoe]
    exact ENNReal.ofReal_lt_ofReal_iff (lt_trans (by positivity) hgt) |>.mpr hgt
  have hS_encard : ((N ^ m : ℕ) : ENat) ≤ S.encard := by
    have hcard : ENat.card (Fin m → Fin N) ≤ S.encard := hinj.encard_range
    rwa [ENat.card_eq_coe_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hcard
  have hpack : ((N ^ m : ℕ) : ENat) ≤ Metric.externalCoveringNumber δ A :=
    hS_encard.trans <| (hS_sep.encard_le_packingNumber hS_sub).trans
      (Metric.packingNumber_two_mul_le_externalCoveringNumber δ A)
  have hne_top : Metric.externalCoveringNumber δ A ≠ ⊤ :=
    externalCoveringNumber_ne_top_of_totallyBounded hA hδ
  have htoNat : N ^ m ≤ (Metric.externalCoveringNumber δ A).toNat := by
    have h1 := ENat.toNat_le_toNat hpack hne_top
    rwa [ENat.toNat_natCast] at h1
  have hN_gt : C₁ * (δ : ℝ)⁻¹ < (N : ℝ) := by
    have heq : η₀ / h = C₁ * (δ : ℝ)⁻¹ := by
      simp only [h, C₁]
      field_simp [hK.ne', hδpos.ne']
    rw [← heq]
    exact_mod_cast Nat.lt_floor_add_one (η₀ / h)
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans (by positivity) hN_gt
  have hlog_ge : (m : ℝ) * (Real.log C₁ + Real.log ((δ : ℝ)⁻¹)) ≤
      Real.log ((Metric.externalCoveringNumber δ A).toNat : ℝ) := by
    calc (m : ℝ) * (Real.log C₁ + Real.log ((δ : ℝ)⁻¹))
        = (m : ℝ) * Real.log (C₁ * (δ : ℝ)⁻¹) := by
            rw [Real.log_mul hC₁.ne' (inv_ne_zero hδpos.ne')]
      _ ≤ (m : ℝ) * Real.log (N : ℝ) := by
            gcongr
      _ = Real.log ((N : ℝ) ^ m) := by
            rw [Real.log_pow]
      _ ≤ Real.log ((Metric.externalCoveringNumber δ A).toNat : ℝ) := by
            apply Real.log_le_log (pow_pos hN_pos m)
            exact_mod_cast htoNat
  have hlog_inv_gt : M < Real.log ((δ : ℝ)⁻¹) := by
    have hexp_lt : Real.exp M < (δ : ℝ)⁻¹ := by
      have h1 : (Real.exp (-M))⁻¹ < (δ : ℝ)⁻¹ :=
        inv_strictAnti₀ hδpos hδη
      rwa [← Real.exp_neg, neg_neg] at h1
    calc M = Real.log (Real.exp M) := (Real.log_exp M).symm
      _ < Real.log ((δ : ℝ)⁻¹) := Real.log_lt_log (Real.exp_pos M) hexp_lt
  have hlin : q * Real.log ((δ : ℝ)⁻¹) ≤ (m : ℝ) * (Real.log C₁ + Real.log ((δ : ℝ)⁻¹)) := by
    have hmul : (-(m : ℝ) * Real.log C₁) < ((m : ℝ) - q) * Real.log ((δ : ℝ)⁻¹) := by
      have := mul_lt_mul_of_pos_left hlog_inv_gt hmq
      simpa only [M, mul_div_cancel₀ _ hmq.ne'] using this
    linarith
  exact hlin.trans hlog_ge

private lemma lowerMinkowskiAtLeast_mono {n : ℕ} {A : Set (Mat n)} {s t : ℝ}
    (hst : s ≤ t) (ht : lowerMinkowskiAtLeast A t) :
    lowerMinkowskiAtLeast A s :=
  fun q hq => ht q (lt_of_lt_of_le hq hst)

private lemma lowerMinkowskiAtLeast_of_secondKind {n m : ℕ}
    {H : Subgroup (Matrix.unitaryGroup (Fin n) ℝ)} {A : Set (Mat n)}
    (hA : TotallyBounded A) {g₀ : Mat n} (hg₀ : g₀ ∈ matrices H)
    {v : Fin m → Mat n} (hv : LinearIndependent ℝ v)
    {ε : ℝ} (hε : 0 < ε)
    (hmem : ∀ c : Fin m → ℝ, (∀ i, |c i| ≤ ε) →
      g₀ * (List.ofFn (fun i : Fin m => NormedSpace.exp (c i • v i))).prod ∈ A) :
    lowerMinkowskiAtLeast A (m : ℝ) := by
  obtain ⟨c₀, hc₀, hD⟩ := exists_pos_mul_norm_le_leftMul_sum hg₀ hv
  obtain ⟨η₀, hη₀, hη₀ε, hlip⟩ :=
    exists_closedBall_antilipschitz_secondKind g₀ v hε hc₀ hD
  refine lowerMinkowskiAtLeast_of_antilipschitz_closedBall hA hη₀ (half_pos hc₀) ?_ hlip
  intro c hc
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hη₀.le] at hc
  exact hmem c fun i => (hc i).trans hη₀ε

private lemma lowerMinkowskiAtLeast_of_firstKind {n m : ℕ}
    {H : Subgroup (Matrix.unitaryGroup (Fin n) ℝ)} {A : Set (Mat n)}
    (hA : TotallyBounded A) {g₀ : Mat n} (hg₀ : g₀ ∈ matrices H)
    {v : Fin m → Mat n} (hv : LinearIndependent ℝ v)
    {ε : ℝ} (hε : 0 < ε)
    (hmem : ∀ c : Fin m → ℝ, (∀ i, |c i| ≤ ε) →
      g₀ * NormedSpace.exp (∑ i : Fin m, c i • v i) ∈ A) :
    lowerMinkowskiAtLeast A (m : ℝ) := by
  obtain ⟨c₀, hc₀, hD⟩ := exists_pos_mul_norm_le_leftMul_sum hg₀ hv
  obtain ⟨η₀, hη₀, hη₀ε, hlip⟩ :=
    exists_closedBall_antilipschitz_firstKind g₀ v hε hc₀ hD
  refine lowerMinkowskiAtLeast_of_antilipschitz_closedBall hA hη₀ (half_pos hc₀) ?_ hlip
  intro c hc
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hη₀.le] at hc
  exact hmem c fun i => (hc i).trans hη₀ε

end

end OMA.Proof_arxiv_2608_11726_R1_H1

theorem OMA.solution : OMA.R_arxiv_2608_11726_R1.H1 := by
  intro n H d r A ρ _G _L hK _hC _hZ hdim hr _hr3 hAG _hρ _hKak hP
  have hA_tb : TotallyBounded A := hK.totallyBounded.subset hAG
  rcases hP with ⟨g₀, ε, hg₀, hε, hball⟩ | ⟨g₀, ε, m, v, hg₀, hε, hm, hv, _hvL, hpatch⟩
  · obtain ⟨v, hv, hvL⟩ := hdim.1
    obtain ⟨w, hw, hwL, -⟩ := hr.1
    have hrd : r ≤ d := hdim.2 r w hw hwL
    have hbound : (((d : ℝ) + r) / 2) ≤ (d : ℝ) := by
      have hrdR : (r : ℝ) ≤ (d : ℝ) := by exact_mod_cast hrd
      linarith
    obtain ⟨δ, hδpos, hδball⟩ :=
      OMA.Proof_arxiv_2608_11726_R1_H1.exists_ball_maps_to_ball_secondKind g₀ v hε
    have hmem : ∀ c : Fin d → ℝ, (∀ i, |c i| ≤ δ) →
        g₀ * (List.ofFn (fun i : Fin d => NormedSpace.exp (c i • v i))).prod ∈ A := by
      intro c hc
      have hG : g₀ * (List.ofFn (fun i : Fin d => NormedSpace.exp (c i • v i))).prod ∈
          matrices H := by
        refine OMA.Proof_arxiv_2608_11726_R1_H1.matrices_mul_mem H hg₀ ?_
        refine OMA.Proof_arxiv_2608_11726_R1_H1.matrices_list_prod_mem H _ ?_
        intro X hX
        rw [List.mem_ofFn] at hX
        rcases hX with ⟨i, rfl⟩
        exact hvL i (c i)
      exact hball ⟨hG, hδball c hc⟩
    exact OMA.Proof_arxiv_2608_11726_R1_H1.lowerMinkowskiAtLeast_mono hbound
      (OMA.Proof_arxiv_2608_11726_R1_H1.lowerMinkowskiAtLeast_of_secondKind
        hA_tb hg₀ hv hδpos hmem)
  · rcases hpatch with h2nd | h1st
    · exact OMA.Proof_arxiv_2608_11726_R1_H1.lowerMinkowskiAtLeast_mono hm
        (OMA.Proof_arxiv_2608_11726_R1_H1.lowerMinkowskiAtLeast_of_secondKind
          hA_tb hg₀ hv hε h2nd)
    · exact OMA.Proof_arxiv_2608_11726_R1_H1.lowerMinkowskiAtLeast_mono hm
        (OMA.Proof_arxiv_2608_11726_R1_H1.lowerMinkowskiAtLeast_of_firstKind
          hA_tb hg₀ hv hε h1st)
