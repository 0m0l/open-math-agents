import OMAStatements.S_mo_147280

/-!
# Spectral packing and covering by volume

The proof uses upper-triangular Lebesgue coordinates, the spectral theorem and
additive Haar volume on finite-dimensional real normed spaces. The volumetric
argument is the classical one (Yihong Wu, Information-theoretic methods for
high-dimensional statistics, Theorem 14.2).
-/

-- Credit: @i-qedaudit

open scoped Matrix.Norms.L2Operator MatrixOrder NNReal ENNReal
open MeasureTheory Metric Set

namespace OMA.S_mo_147280

/-- Coordinates indexed by unordered pairs identify the real space of symmetric matrices. -/
noncomputable def upperTriangleCoordinates (d : ℕ) :
    SymmetricMatrices d ≃ₗ[ℝ] (Sym2 (Fin d) → ℝ) where
  toFun A := Sym2.lift ⟨fun i j => A.val i j, fun i j => by
    have h : A.val.IsHermitian := A.property
    simpa using h.apply j i⟩
  invFun f := ⟨fun i j => f (Sym2.mk i j), by
    change Matrix.IsHermitian _
    ext i j
    change star (f (Sym2.mk j i)) = f (Sym2.mk i j)
    rw [star_trivial]
    exact congrArg f Sym2.eq_swap⟩
  left_inv A := by rfl
  right_inv f := by funext z; induction z using Sym2.inductionOn; rfl
  map_add' A B := by funext z; induction z using Sym2.inductionOn; rfl
  map_smul' c A := by funext z; induction z using Sym2.inductionOn; rfl

theorem symmetric_finrank (d : ℕ) :
    Module.finrank ℝ (SymmetricMatrices d) = (d + 1).choose 2 := by
  rw [(upperTriangleCoordinates d).finrank_eq, Module.finrank_pi, Sym2.card, Fintype.card_fin]

/-- The upper-triangular entry cube is the unit parallelepiped of the coordinate basis. -/
theorem entry_box_eq_parallelepiped (d : ℕ) :
    {A : SymmetricMatrices d | ∀ i j, A.val i j ∈ Set.Icc (0 : ℝ) 1} =
      parallelepiped (Module.Basis.ofEquivFun (upperTriangleCoordinates d)) := by
  rw [parallelepiped_basis_eq]
  ext A
  simp only [Set.mem_ofPred_eq, Module.Basis.ofEquivFun_repr_apply]
  constructor
  · intro h p
    induction p using Sym2.inductionOn with
    | _ i j => exact h i j
  · intro h i j
    exact h (Sym2.mk i j)

theorem exists_entry_measure (d : ℕ) [MeasurableSpace (SymmetricMatrices d)]
    [BorelSpace (SymmetricMatrices d)] :
    ∃ ν : Measure (SymmetricMatrices d), ν.IsAddHaarMeasure ∧
      ν {A : SymmetricMatrices d | ∀ i j, A.val i j ∈ Set.Icc (0 : ℝ) 1} = 1 := by
  let B := Module.Basis.ofEquivFun (upperTriangleCoordinates d)
  refine ⟨B.addHaar, inferInstance, ?_⟩
  rw [entry_box_eq_parallelepiped]
  exact B.addHaar_self

/-- Unitary diagonalization identifies the operator norm with the maximum absolute eigenvalue. -/
theorem operator_norm_eq_eigenvalue_norm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) : ‖A‖ = ‖hA.eigenvalues‖ := by
  conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  rfl

theorem symmetric_norm_le_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) {r : ℝ} (hr : 0 ≤ r) :
    ‖A‖ ≤ r ↔ algebraMap ℝ (Matrix (Fin d) (Fin d) ℝ) (-r) ≤ A ∧
      A ≤ algebraMap ℝ (Matrix (Fin d) (Fin d) ℝ) r := by
  rw [operator_norm_eq_eigenvalue_norm hA, pi_norm_le_iff_of_nonneg hr]
  have hs : IsSelfAdjoint A := hA
  rw [algebraMap_le_iff_le_spectrum hs, le_algebraMap_iff_spectrum_le hs,
    hA.spectrum_real_eq_range_eigenvalues]
  simp only [Set.forall_mem_range, Real.norm_eq_abs, abs_le, forall_and]

noncomputable def scalarMatrix (d : ℕ) (t : ℝ) : SymmetricMatrices d :=
  ⟨algebraMap ℝ (Matrix (Fin d) (Fin d) ℝ) t, by
    change IsSelfAdjoint _
    rw [Algebra.algebraMap_eq_smul_one, isSelfAdjoint_iff, star_smul, star_trivial, star_one]⟩

theorem matrixInterval_eq_closedBall (d : ℕ) (a b : ℝ) (hab : a ≤ b) :
    matrixInterval d a b = closedBall (scalarMatrix d ((a + b)/2)) ((b-a)/2) := by
  let c := (a + b)/2
  let r := (b-a)/2
  have hca : c-r = a := by dsimp [c, r]; ring
  have hcb : c + r = b := by dsimp [c, r]; ring
  have hr : 0 ≤ r := by dsimp [r]; linarith
  ext A
  change (_ ≤ A.val ∧ A.val ≤ _) ↔ dist A (scalarMatrix d c) ≤ r
  rw [dist_eq_norm]
  change _ ↔ ‖A.val - algebraMap ℝ _ c‖ ≤ r
  have hsa : (A.val - algebraMap ℝ _ c).IsHermitian :=
    IsSelfAdjoint.sub A.property (scalarMatrix d c).property
  rw [symmetric_norm_le_iff hsa hr, le_sub_iff_add_le, sub_le_iff_le_add]
  have hlow : algebraMap ℝ (Matrix (Fin d) (Fin d) ℝ) (-r) + algebraMap ℝ _ c =
      algebraMap ℝ _ a := by rw [← map_add]; congr 1; linarith
  have hupp : algebraMap ℝ (Matrix (Fin d) (Fin d) ℝ) r + algebraMap ℝ _ c =
      algebraMap ℝ _ b := by rw [← map_add]; congr 1; linarith
  rw [hlow, hupp]

/-- Place disjoint open half-radius balls about the centers. This includes equality in the separation bound. -/
theorem finite_packing_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (c : E) (s : Finset E) {R ε : ℝ}
    (hR : 0 ≤ R) (hε : 0 < ε) (hs : ∀ x ∈ s, dist x c ≤ R)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ε ≤ dist x y) :
    (s.card : ℝ) ≤ (1 + 2 * R/ε) ^ Module.finrank ℝ E := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let r := ε/2
  have hr : 0 < r := half_pos hε
  let D := Module.finrank ℝ E
  let v := μ.real (ball (0:E) 1)
  have hv : 0 < v := ENNReal.toReal_pos (measure_ball_pos μ (0:E) zero_lt_one).ne' measure_ball_lt_top.ne
  have hdis : (s : Set E).PairwiseDisjoint (fun x => ball x r) := by
    intro x hx y hy hxy
    apply Set.disjoint_left.mpr
    intro z hzx hzy
    have h1 : dist x z < r := (dist_comm x z) ▸ hzx
    have h2 : dist z y < r := hzy
    have h3 := dist_triangle x z y
    have h4 := hsep x hx y hy hxy
    dsimp [r] at h1 h2
    linarith
  have hsubset : (⋃ x ∈ s, ball x r) ⊆ closedBall c (R + r) := by
    intro z hz
    obtain ⟨x, hx, hz⟩ := Set.mem_iUnion₂.mp hz
    exact (dist_triangle z x c).trans (by linarith [hs x hx, (show dist z x < r from hz)])
  have hvol : (s.card : ℝ) * (r ^ D * v) ≤ (R + r) ^ D * v := by
    have hball (x : E) : μ.real (ball x r) = r ^ D * v := by
      rw [measureReal_def, μ.addHaar_ball_of_pos _ hr, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
      rfl
    calc
      (s.card : ℝ) * (r ^ D * v) = ∑ x ∈ s, μ.real (ball x r) := by
        simp [hball]
      _ = μ.real (⋃ x ∈ s, ball x r) :=
        (measureReal_biUnion_finset hdis (fun _ _ => isOpen_ball.measurableSet)
          (fun _ _ => measure_ball_lt_top.ne)).symm
      _ ≤ μ.real (closedBall c (R + r)) := measureReal_mono hsubset measure_closedBall_lt_top.ne
      _ = (R + r) ^ D * v := μ.addHaar_real_closedBall _ (by linarith)
  rw [← mul_assoc] at hvol
  have hCard := (mul_le_mul_iff_left₀ hv).mp hvol
  have hrat : (R + r)/r = 1 + 2 * R/ε := by dsimp [r]; field_simp; ring
  rw [← hrat, div_pow]
  exact (le_div_iff₀ (pow_pos hr D)).mpr hCard

/-- Every oversized separated set would contain an oversized finite subset. -/
theorem packingNumber_closedBall_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (c : E) {R : ℝ} (hR : 0 ≤ R)
    (ε : ℝ≥0) (hε : 0 < ε) :
    packingNumber ε (closedBall c R) ≤
      (⌊(1 + 2 * R/(ε:ℝ)) ^ Module.finrank ℝ E⌋₊ : ℕ∞) := by
  classical
  let N := ⌊(1 + 2 * R/(ε:ℝ)) ^ Module.finrank ℝ E⌋₊
  refine iSup_le fun C => iSup_le fun hC => iSup_le fun hsep => ?_
  change C.encard ≤ (N : ℕ∞)
  by_contra! hlarge
  have hn : ((N + 1 : ℕ) : ℕ∞) ≤ C.encard := by
    simpa only [Nat.cast_add, Nat.cast_one] using (ENat.add_one_le_iff (ENat.natCast_ne_top N)).mpr hlarge
  obtain ⟨T, hTC, hcard⟩ := Set.exists_subset_encard_eq hn
  have hf : T.Finite := Set.finite_of_encard_le_coe hcard.le
  have hfc : hf.toFinset.card = N + 1 := by exact_mod_cast hf.encard_eq_coe_toFinset_card.symm.trans hcard
  have hupper := finite_packing_bound μ c hf.toFinset hR (show 0 < (ε:ℝ) by exact_mod_cast hε)
    (fun x hx => hC (hTC (hf.mem_toFinset.mp hx))) (by
      intro x hx y hy hxy
      have hxy' := hsep (hTC (hf.mem_toFinset.mp hx)) (hTC (hf.mem_toFinset.mp hy)) hxy
      change (ε : ℝ≥0∞) < edist x y at hxy'
      rw [edist_nndist] at hxy'
      exact_mod_cast (ENNReal.coe_lt_coe.mp hxy').le)
  have hle : hf.toFinset.card ≤ N := Nat.le_floor hupper
  omega

/-- Subadditivity of volume bounds covers whose centers lie anywhere in the ambient space. -/
theorem externalCoveringNumber_closedBall_lower {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (c : E) {R : ℝ} (hR : 0 ≤ R) (ε : ℝ≥0) (hε : 0 < ε) :
    (⌈(R/(ε:ℝ)) ^ Module.finrank ℝ E⌉₊ : ℕ∞) ≤
      externalCoveringNumber ε (closedBall c R) := by
  classical
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  refine le_iInf fun C => le_iInf fun hC => ?_
  by_cases hfin : C.Finite
  · let D := Module.finrank ℝ E
    let v := μ.real (closedBall (0:E) 1)
    have hv : 0 < v := ENNReal.toReal_pos (ne_of_gt ((measure_ball_pos μ (0:E) zero_lt_one).trans_le
      (measure_mono ball_subset_closedBall))) measure_closedBall_lt_top.ne
    have hcov : closedBall c R ⊆ ⋃ i ∈ hfin.toFinset, closedBall i (ε:ℝ) := by
      simpa only [hfin.mem_toFinset] using Metric.isCover_iff_subset_iUnion_closedBall.mp hC
    have htotal : μ (⋃ i ∈ hfin.toFinset, closedBall i (ε:ℝ)) ≠ ⊤ :=
      (measure_biUnion_lt_top (f := fun i => closedBall i (ε:ℝ)) hfin.toFinset.finite_toSet
        (fun _ _ => measure_closedBall_lt_top)).ne
    have hvol : R ^ D * v ≤ (hfin.toFinset.card : ℝ) * ((ε:ℝ) ^ D * v) := by
      calc
        R ^ D * v = μ.real (closedBall c R) := (μ.addHaar_real_closedBall' c hR).symm
        _ ≤ μ.real (⋃ i ∈ hfin.toFinset, closedBall i (ε:ℝ)) := measureReal_mono hcov htotal
        _ ≤ ∑ i ∈ hfin.toFinset, μ.real (closedBall i (ε:ℝ)) := measureReal_biUnion_finset_le _ _
        _ = _ := by simp [μ.addHaar_real_closedBall' _ ε.coe_nonneg, D, v]
    rw [← mul_assoc] at hvol
    have hpow := (mul_le_mul_iff_left₀ hv).mp hvol
    have hε' : 0 < (ε:ℝ) := by exact_mod_cast hε
    have hrat : (R/(ε:ℝ)) ^ D ≤ (hfin.toFinset.card : ℝ) := by
      rw [div_pow]
      exact (div_le_iff₀ (pow_pos hε' _)).mpr hpow
    rw [hfin.encard_eq_coe_toFinset_card]
    exact_mod_cast Nat.ceil_le.mpr hrat
  · rw [Set.Infinite.encard_eq hfin]
    exact le_top

end OMA.S_mo_147280

open OMA.S_mo_147280

theorem OMA.solution : type_of% @OMA.S_mo_147280.main := by
  intro d a b hab ε hε

  let : MeasurableSpace (SymmetricMatrices d) := borel _
  let : BorelSpace (SymmetricMatrices d) := ⟨rfl⟩
  let c := scalarMatrix d ((a + b)/2)
  let R := (b-a)/2
  have hr : 0 ≤ R := by dsimp [R]; linarith
  have hab' : 2 * R = b-a := by dsimp [R]; ring
  obtain ⟨μ, hH, hcube⟩ := exists_entry_measure d
  let : μ.IsAddHaarMeasure := hH
  dsimp only
  rw [matrixInterval_eq_closedBall d a b hab, ← symmetric_finrank d]
  refine ⟨⟨μ, hH, hcube, fun A r h => μ.addHaar_closedBall' A h,μ.addHaar_closedBall' c hr⟩, externalCoveringNumber_closedBall_lower μ c hr ε hε,
    externalCoveringNumber_le_coveringNumber _ _, coveringNumber_le_packingNumber _ _, ?_, ?_⟩
  · simpa only [hab'] using packingNumber_closedBall_bound μ c hr ε hε
  · intro S hS hsep
    have hm := finite_packing_bound μ c S hr (by exact_mod_cast hε : 0 < (ε:ℝ))
      (fun A hA => hS hA) hsep
    exact Nat.le_floor (by simpa only [hab'] using hm)

