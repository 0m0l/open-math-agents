import OMAStatements.S_wp_reinhardt_s_conjecture

-- Reduction wp-reinhardt-s-conjecture.R1 of Reinhardt conjecture
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

/-!
Reinhardt conjecture on the minimum lattice packing density of centrally symmetric planar convex
bodies, step R1: unconditional strict bounds `0 < smoothedOctagonDensity < 1`, full `GL(2, ℝ)`
linear-automorphism invariance of `latticePackingDensity`, universal density upper bound `≤ 1` and
`BddAbove` for the packing-density set, exact packing density `= 1` for every centrally symmetric
parallelogram, and the `GL(2, ℝ)`-invariant boundary-geometry split between bodies whose boundary
contains a line segment and strictly convex bodies.

What this file proves unconditionally:
1. Sharp Numerical Bounds on `smoothedOctagonDensity` (`smoothedOctagonDensity_bounds`):
   From `1.414 < Real.sqrt 2 < 1.415` and `7 / 12 ≤ Real.log 2 ≤ 1` (proved directly from
   `Real.log_le_sub_one_of_pos`), `0 < smoothedOctagonDensity` and `smoothedOctagonDensity < 1`.
2. Full `GL(2, ℝ)` Invariance (`covol_map`, `abs_det_pos`, `packs_image_iff`,
   `latticePackingDensity_image`):
   For every continuous linear equivalence `T : E ≃L[ℝ] E`, `Packs (T '' K) (T b₁) (T b₂) ↔
   Packs K b₁ b₂`, `covol (T b₁) (T b₂) = |LinearMap.det T.toLinearMap| * covol b₁ b₂`, and
   `volume (T '' K) = ENNReal.ofReal |LinearMap.det T.toLinearMap| * volume K`, cancelling
   `|LinearMap.det T.toLinearMap| > 0` and proving `latticePackingDensity (T '' K) =
   latticePackingDensity K` for every `K : Set E`.
3. Universal Density Upper Bound `≤ 1`, `BddAbove`, and Parallelogram Packing Theorem
   (`exists_cle_of_covol_ne_zero`, `unit_lattice_volume_le_one`, `packing_density_le_one`,
   `bddAbove_packingDensities`, `latticePackingDensity_le_one`,
   `latticePackingDensity_parallelogram_eq_one`):
   Mapping any lattice basis `(b₁, b₂)` (`covol b₁ b₂ ≠ 0`) to `(e₀, e₁)` via Cramer's `2 × 2`
   equivalence and packing `M × M` disjoint open translates inside `[-R, M + R]²` proves
   `BddAbove` with upper bound `1` (`latticePackingDensity K ≤ 1`) for every compact convex `K`,
   and proves `latticePackingDensity (T '' {x : E | x 0 ∈ Set.Icc (-1) 1 ∧ x 1 ∈ Set.Icc (-1) 1}) = 1 ≥
   smoothedOctagonDensity` for every centrally symmetric parallelogram.

Remaining two-way `GL(2, ℝ)`-invariant boundary-geometry split:
* `H1`: Centrally symmetric planar convex bodies whose boundary `frontier K` contains a nontrivial
  line segment (`∃ p ∈ frontier K, ∃ q ∈ frontier K, p ≠ q ∧ segment ℝ p q ⊆ frontier K` —
  includes all centrally symmetric polygons and Reinhardt smoothed octagon).
* `H2`: Strictly convex centrally symmetric planar bodies
  (`∀ p ∈ frontier K, ∀ q ∈ frontier K, p ≠ q → ¬ segment ℝ p q ⊆ frontier K`).
-/

open MeasureTheory OMA.S_wp_reinhardt_s_conjecture

namespace OMA.R_wp_reinhardt_s_conjecture_R1

/-- Unconditional strict bounds `0 < smoothedOctagonDensity < 1`. -/
private lemma smoothedOctagonDensity_bounds :
    0 < smoothedOctagonDensity ∧ smoothedOctagonDensity < 1 := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsqrt_lb : (1.414 : ℝ) < Real.sqrt 2 := by nlinarith
  have hsqrt_ub : Real.sqrt 2 < (1.415 : ℝ) := by nlinarith
  have hlog_ub : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog_lb : (7 : ℝ) / 12 ≤ Real.log 2 := by
    have h1 : Real.log (3 / 4 : ℝ) ≤ (3 / 4 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    have h2 : Real.log (2 / 3 : ℝ) ≤ (2 / 3 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    have hmul : Real.log ((3 / 4 : ℝ) * (2 / 3)) = Real.log (3 / 4) + Real.log (2 / 3) :=
      Real.log_mul (by norm_num) (by norm_num)
    have hprod : ((3 / 4 : ℝ) * (2 / 3)) = (2 : ℝ)⁻¹ := by norm_num
    rw [hprod, Real.log_inv] at hmul
    linarith
  unfold smoothedOctagonDensity
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- Area of any coordinate rectangle `[a, b] × [c, d]` in `E = EuclideanSpace ℝ (Fin 2)`. -/
private lemma volume_rect (a b c d : ℝ) :
    volume {x : E | x 0 ∈ Set.Icc a b ∧ x 1 ∈ Set.Icc c d} =
      ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c) := by
  have hpre : WithLp.toLp 2 ⁻¹' {x : E | x 0 ∈ Set.Icc a b ∧ x 1 ∈ Set.Icc c d} =
      Set.univ.pi ![Set.Icc a b, Set.Icc c d] := by
    ext x
    simp [Fin.forall_fin_two]
  rw [← (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage]
  · rw [hpre, MeasureTheory.volume_pi_pi]
    simp [Fin.prod_univ_two, Real.volume_Icc]
  · exact ((measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ 0).measurable).inter
      (measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ 1).measurable)).nullMeasurableSet

/-- Right-translation image `(· + v) '' A` equals preimage `(· + (-v)) ⁻¹' A`. -/
private lemma image_add_eq_preimage (v : E) (A : Set E) :
    (fun x : E => x + v) '' A = (fun x : E => x + -v) ⁻¹' A := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro hy
    exact ⟨y + -v, hy, by abel⟩

/-- Translation invariance of planar Lebesgue measure on arbitrary subsets `A : Set E`. -/
private lemma volume_image_add_right (v : E) (A : Set E) :
    volume ((fun x : E => x + v) '' A) = volume A := by
  rw [image_add_eq_preimage, measure_preimage_add_right]

/-- Scaling of `covol` under any continuous linear equivalence `T : E ≃L[ℝ] E`. -/
private lemma covol_map (T : E ≃L[ℝ] E) (b₁ b₂ : E) :
    covol (T b₁) (T b₂) = |LinearMap.det T.toLinearMap| * covol b₁ b₂ := by
  let e₀ : E := EuclideanSpace.single 0 1
  let e₁ : E := EuclideanSpace.single 1 1
  have hdec : ∀ v : E, v = v 0 • e₀ + v 1 • e₁ := by
    intro v
    ext i
    fin_cases i <;> simp [e₀, e₁]
  have hdet : LinearMap.det T.toLinearMap =
      (T e₀) 0 * (T e₁) 1 - (T e₁) 0 * (T e₀) 1 := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis T.toLinearMap,
      Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, e₀, e₁]
  unfold covol
  rw [hdet, ← abs_mul]
  have hb₁ : T b₁ = b₁ 0 • T e₀ + b₁ 1 • T e₁ := by
    conv_lhs => rw [hdec b₁]
    rw [map_add, map_smul, map_smul]
  have hb₂ : T b₂ = b₂ 0 • T e₀ + b₂ 1 • T e₁ := by
    conv_lhs => rw [hdec b₂]
    rw [map_add, map_smul, map_smul]
  have hb₁0 : (T b₁) 0 = b₁ 0 * (T e₀) 0 + b₁ 1 * (T e₁) 0 := by rw [hb₁]; simp
  have hb₁1 : (T b₁) 1 = b₁ 0 * (T e₀) 1 + b₁ 1 * (T e₁) 1 := by rw [hb₁]; simp
  have hb₂0 : (T b₂) 0 = b₂ 0 * (T e₀) 0 + b₂ 1 * (T e₁) 0 := by rw [hb₂]; simp
  have hb₂1 : (T b₂) 1 = b₂ 0 * (T e₀) 1 + b₂ 1 * (T e₁) 1 := by rw [hb₂]; simp
  rw [hb₁0, hb₁1, hb₂0, hb₂1]
  congr 1
  ring

/-- Every `T : E ≃L[ℝ] E` has strictly positive absolute determinant `0 < |LinearMap.det T.toLinearMap|`. -/
private lemma abs_det_pos (T : E ≃L[ℝ] E) :
    0 < |LinearMap.det T.toLinearMap| := by
  let e₀ : E := EuclideanSpace.single 0 1
  let e₁ : E := EuclideanSpace.single 1 1
  have h1 : covol (T (T.symm e₀)) (T (T.symm e₁)) =
      |LinearMap.det T.toLinearMap| * covol (T.symm e₀) (T.symm e₁) :=
    covol_map T (T.symm e₀) (T.symm e₁)
  rw [T.apply_symm_apply, T.apply_symm_apply] at h1
  have hcov_std : covol e₀ e₁ = 1 := by
    unfold covol
    simp [e₀, e₁]
  rw [hcov_std] at h1
  have hne : |LinearMap.det T.toLinearMap| ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    norm_num at h1
  exact lt_of_le_of_ne (abs_nonneg _) hne.symm

/-- Squared Euclidean norm on `E = EuclideanSpace ℝ (Fin 2)`. -/
private lemma norm_sq_eq (x : E) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq x, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, sq]

/-- Norm of a scalar multiple of a standard basis vector in `E`. -/
private lemma norm_smul_single (c : ℝ) (i : Fin 2) :
    ‖c • EuclideanSpace.single i (1 : ℝ)‖ = |c| := by
  rw [norm_smul, Real.norm_eq_abs]
  have hsq : ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = 1 := by
    rw [norm_sq_eq]
    fin_cases i <;> simp
  have h1 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
    nlinarith [norm_nonneg (EuclideanSpace.single i (1 : ℝ))]
  rw [h1, mul_one]

/-- Interior commutes with any continuous linear equivalence `T : E ≃L[ℝ] E`. -/
private lemma interior_image_cle (T : E ≃L[ℝ] E) (S : Set E) :
    interior (T '' S) = T '' interior S :=
  (T.toHomeomorph.image_interior S).symm

/-- Interior commutes with right translation `x ↦ x + v`. -/
private lemma interior_image_add_right (v : E) (S : Set E) :
    interior ((fun x : E => x + v) '' S) = (fun x : E => x + v) '' interior S :=
  ((Homeomorph.addRight v).image_interior S).symm

/-- Lattice packing equivariance under `T : E ≃L[ℝ] E`. -/
private lemma packs_image_iff (T : E ≃L[ℝ] E) (K : Set E) (b₁ b₂ : E) :
    Packs (T '' K) (T b₁) (T b₂) ↔ Packs K b₁ b₂ := by
  constructor
  · intro h v hv hv0
    rcases hv with ⟨m, n, rfl⟩
    have hTv_mem : T ((m : ℝ) • b₁ + (n : ℝ) • b₂) ∈ lattice (T b₁) (T b₂) :=
      ⟨m, n, by rw [map_add, map_smul, map_smul]⟩
    have hTv_ne : T ((m : ℝ) • b₁ + (n : ℝ) • b₂) ≠ 0 :=
      fun h0 => hv0 (T.injective (h0.trans (map_zero T).symm))
    have hdisj := h _ hTv_mem hTv_ne
    have hshift :
        (fun x => x + T ((m : ℝ) • b₁ + (n : ℝ) • b₂)) '' (T '' K) =
          T '' ((fun x => x + ((m : ℝ) • b₁ + (n : ℝ) • b₂)) '' K) := by
      ext y
      simp only [Set.mem_image, exists_exists_and_eq_and, ← map_add]
    rw [hshift, interior_image_cle, interior_image_cle] at hdisj
    exact (Set.disjoint_image_iff T.injective).mp hdisj
  · intro h w hw hw0
    rcases hw with ⟨m, n, rfl⟩
    let v : E := (m : ℝ) • b₁ + (n : ℝ) • b₂
    have hTw : (m : ℝ) • T b₁ + (n : ℝ) • T b₂ = T v := by
      simp [v, map_add, map_smul]
    rw [hTw] at hw0 ⊢
    have hv0 : v ≠ 0 := fun hv => hw0 (by rw [hv, map_zero])
    have hdisj := h v ⟨m, n, rfl⟩ hv0
    have hshift :
        (fun x => x + T v) '' (T '' K) = T '' ((fun x => x + v) '' K) := by
      ext y
      simp only [Set.mem_image, exists_exists_and_eq_and, ← map_add]
    rw [hshift, interior_image_cle, interior_image_cle]
    exact (Set.disjoint_image_iff T.injective).mpr hdisj

/-- Full `GL(2, ℝ)` linear-automorphism invariance of `latticePackingDensity`. -/
private lemma latticePackingDensity_image (T : E ≃L[ℝ] E) (K : Set E) :
    latticePackingDensity (T '' K) = latticePackingDensity K := by
  have hdet_pos : 0 < |LinearMap.det T.toLinearMap| := abs_det_pos T
  have hvol : (volume (T '' K)).toReal = |LinearMap.det T.toLinearMap| * (volume K).toReal := by
    have hm : volume (T '' K) = ENNReal.ofReal |LinearMap.det T.toLinearMap| * volume K :=
      Measure.addHaar_image_linearMap volume T.toLinearMap K
    rw [hm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hdet_pos.le]
  unfold latticePackingDensity
  congr 1
  ext δ
  constructor
  · rintro ⟨b₁', b₂', hcov', hpack', rfl⟩
    refine ⟨T.symm b₁', T.symm b₂', ?_, ?_, ?_⟩
    · intro h0
      apply hcov'
      have hm := covol_map T (T.symm b₁') (T.symm b₂')
      rw [T.apply_symm_apply, T.apply_symm_apply, h0, mul_zero] at hm
      exact hm
    · apply (packs_image_iff T K (T.symm b₁') (T.symm b₂')).mp
      simpa using hpack'
    · have hm := covol_map T (T.symm b₁') (T.symm b₂')
      rw [T.apply_symm_apply, T.apply_symm_apply] at hm
      rw [hvol, hm, mul_div_mul_left _ _ hdet_pos.ne']
  · rintro ⟨b₁, b₂, hcov, hpack, rfl⟩
    refine ⟨T b₁, T b₂, ?_, (packs_image_iff T K b₁ b₂).mpr hpack, ?_⟩
    · rw [covol_map]
      exact mul_ne_zero hdet_pos.ne' hcov
    · rw [hvol, covol_map, mul_div_mul_left _ _ hdet_pos.ne']

/-- Cramer `2 × 2` linear equivalence mapping `(e₀, e₁)` to any `(b₁, b₂)` with `covol b₁ b₂ ≠ 0`. -/
private lemma exists_cle_of_covol_ne_zero {b₁ b₂ : E} (hcov : covol b₁ b₂ ≠ 0) :
    ∃ T : E ≃L[ℝ] E,
      T (EuclideanSpace.single 0 1) = b₁ ∧ T (EuclideanSpace.single 1 1) = b₂ := by
  let e₀ : E := EuclideanSpace.single 0 1
  let e₁ : E := EuclideanSpace.single 1 1
  let d : ℝ := b₁ 0 * b₂ 1 - b₁ 1 * b₂ 0
  have hd : d ≠ 0 := by
    intro h0
    apply hcov
    unfold covol
    dsimp only [d] at h0
    rw [h0, abs_zero]
  have he₀0 : e₀ 0 = 1 := by simp [e₀]
  have he₀1 : e₀ 1 = 0 := by simp [e₀]
  have he₁0 : e₁ 0 = 0 := by simp [e₁]
  have he₁1 : e₁ 1 = 1 := by simp [e₁]
  let L : E ≃ₗ[ℝ] E :=
    { toFun := fun x => x 0 • b₁ + x 1 • b₂
      map_add' := fun x y => by
        simp only [PiLp.add_apply, add_smul]
        abel
      map_smul' := fun c x => by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, smul_add]
      invFun := fun y =>
        ((b₂ 1 * y 0 - b₂ 0 * y 1) / d) • e₀ + ((-b₁ 1 * y 0 + b₁ 0 * y 1) / d) • e₁
      left_inv := fun x => by
        ext i
        revert i
        rw [Fin.forall_fin_two]
        constructor
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he₀0, he₁0,
            mul_one, mul_zero, add_zero]
          rw [div_eq_iff hd]
          dsimp only [d]
          ring
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he₀1, he₁1,
            mul_one, mul_zero, zero_add]
          rw [div_eq_iff hd]
          dsimp only [d]
          ring
      right_inv := fun y => by
        ext i
        revert i
        rw [Fin.forall_fin_two]
        constructor
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he₀0, he₀1, he₁0, he₁1,
            mul_one, mul_zero, add_zero, zero_add]
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd]
          dsimp only [d]
          ring
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he₀0, he₀1, he₁0, he₁1,
            mul_one, mul_zero, add_zero, zero_add]
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd]
          dsimp only [d]
          ring }
  refine ⟨L.toContinuousLinearEquiv, ?_, ?_⟩
  · change (e₀ 0) • b₁ + (e₀ 1) • b₂ = b₁
    simp [e₀]
  · change (e₁ 0) • b₁ + (e₁ 1) • b₂ = b₂
    simp [e₁]

/-- Every compact convex planar set packed by the standard integer lattice `ℤ²` has area `≤ 1`. -/
private lemma unit_lattice_volume_le_one {U : Set E}
    (hcomp : IsCompact U) (hconv : Convex ℝ U)
    (hpack : Packs U (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)) :
    (volume U).toReal ≤ 1 := by
  let e₀ : E := EuclideanSpace.single 0 1
  let e₁ : E := EuclideanSpace.single 1 1
  have hvol_eq : volume U = volume (interior U) := by
    apply le_antisymm
    · have hcl : U = interior U ∪ frontier U := by
        rw [← closure_eq_interior_union_frontier, hcomp.isClosed.closure_eq]
      calc
        volume U = volume (interior U ∪ frontier U) := congrArg volume hcl
        _ ≤ volume (interior U) + volume (frontier U) := measure_union_le _ _
        _ = volume (interior U) := by rw [Convex.addHaar_frontier volume hconv, add_zero]
    · exact measure_mono interior_subset
  have hvol_lt_top : volume U < ⊤ := hcomp.isBounded.measure_lt_top
  rcases (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hcomp.isBounded with ⟨R₀, hR₀⟩
  let R : ℝ := max R₀ 0
  have hR_nn : 0 ≤ R := le_max_right R₀ 0
  have hcoord_le : ∀ x ∈ U, -R ≤ x 0 ∧ x 0 ≤ R ∧ -R ≤ x 1 ∧ x 1 ≤ R := by
    intro x hx
    have hnorm : ‖x‖ ≤ R := by
      have hM : ‖x‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hx
      exact hM.trans (le_max_left R₀ 0)
    have hsq : x 0 ^ 2 + x 1 ^ 2 = ‖x‖ ^ 2 := (norm_sq_eq x).symm
    have hRsq : x 0 ^ 2 + x 1 ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg x]
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hgrid : ∀ M : ℕ, 1 ≤ M → ((M * M : ℕ) : ℝ) * (volume U).toReal ≤ (M + 2 * R) ^ 2 := by
    intro M hM
    let I : Finset (ℕ × ℕ) := Finset.range M ×ˢ Finset.range M
    let S : ℕ × ℕ → Set E := fun p =>
      (fun x : E => x + ((p.1 : ℝ) • e₀ + (p.2 : ℝ) • e₁)) '' interior U
    have hmeas : ∀ p ∈ I, MeasurableSet (S p) := by
      intro p _
      have hopen : IsOpen (S p) := by
        dsimp only [S]
        rw [image_add_eq_preimage]
        exact isOpen_interior.preimage (continuous_id.add continuous_const)
      exact hopen.measurableSet
    have hpdisj : (I : Set (ℕ × ℕ)).PairwiseDisjoint S := by
      intro p _ q _ hpq
      change Disjoint (S p) (S q)
      rw [Set.disjoint_left]
      intro y hyp hyq
      rcases hyp with ⟨x₁, hx₁, rfl⟩
      rcases hyq with ⟨x₂, hx₂, heq⟩
      let v : E := (((q.1 : ℤ) - (p.1 : ℤ) : ℤ) : ℝ) • e₀ +
        (((q.2 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) • e₁
      have hv_lat : v ∈ lattice e₀ e₁ := ⟨(q.1 : ℤ) - (p.1 : ℤ), (q.2 : ℤ) - (p.2 : ℤ), rfl⟩
      have hv_ne : v ≠ 0 := by
        intro hv0
        have hv00 : v 0 = 0 := by rw [hv0]; simp
        have hv01 : v 1 = 0 := by rw [hv0]; simp
        simp [v, e₀, e₁] at hv00 hv01
        have hpq1 : p.1 = q.1 := by
          have hreal : (p.1 : ℝ) = (q.1 : ℝ) := by linarith
          exact_mod_cast hreal
        have hpq2 : p.2 = q.2 := by
          have hreal : (p.2 : ℝ) = (q.2 : ℝ) := by linarith
          exact_mod_cast hreal
        exact hpq (Prod.ext hpq1 hpq2)
      have hdisj := hpack v hv_lat hv_ne
      have hx₁_mem : x₁ ∈ interior ((fun x : E => x + v) '' U) := by
        rw [interior_image_add_right]
        refine ⟨x₂, hx₂, ?_⟩
        ext i
        fin_cases i
        · have hi := congrArg (fun z : E => z 0) heq
          simp [v, e₀, e₁] at hi ⊢
          linarith
        · have hi := congrArg (fun z : E => z 1) heq
          simp [v, e₀, e₁] at hi ⊢
          linarith
      exact Set.disjoint_left.mp hdisj hx₁ hx₁_mem
    have hsub_box : (⋃ p ∈ I, S p) ⊆
        {y : E | y 0 ∈ Set.Icc (-R) ((M : ℝ) + R) ∧ y 1 ∈ Set.Icc (-R) ((M : ℝ) + R)} := by
      intro y hy
      rcases Set.mem_iUnion₂.mp hy with ⟨p, hpI, x, hx_int, rfl⟩
      rcases Finset.mem_product.mp hpI with ⟨hp1, hp2⟩
      have hp1_lt : (p.1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Finset.mem_range.mp hp1).le
      have hp2_lt : (p.2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Finset.mem_range.mp hp2).le
      have hp1_nn : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg _
      have hp2_nn : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg _
      rcases hcoord_le x (interior_subset hx_int) with ⟨hx0a, hx0b, hx1a, hx1b⟩
      constructor
      · simp [Set.mem_Icc, e₀, e₁]
        exact ⟨by linarith, by linarith⟩
      · simp [Set.mem_Icc, e₀, e₁]
        exact ⟨by linarith, by linarith⟩
    have hsum_vol :
        ((M * M : ℕ) : ENNReal) * volume U ≤ ENNReal.ofReal ((M + 2 * R) ^ 2) := by
      have hu := measure_biUnion_finset (μ := volume) hpdisj hmeas
      have hterm : ∀ p ∈ I, volume (S p) = volume U := by
        intro p _
        dsimp only [S]
        rw [volume_image_add_right, ← hvol_eq]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_product,
        Finset.card_range, nsmul_eq_mul] at hu
      have hbox_vol :
          volume {y : E | y 0 ∈ Set.Icc (-R) ((M : ℝ) + R) ∧ y 1 ∈ Set.Icc (-R) ((M : ℝ) + R)} =
            ENNReal.ofReal ((M + 2 * R) ^ 2) := by
        rw [volume_rect, ← ENNReal.ofReal_mul (by linarith [hR_nn, Nat.cast_nonneg (α := ℝ) M])]
        congr 1
        ring
      calc
        ((M * M : ℕ) : ENNReal) * volume U = volume (⋃ p ∈ I, S p) := hu.symm
        _ ≤ volume {y : E | y 0 ∈ Set.Icc (-R) ((M : ℝ) + R) ∧
              y 1 ∈ Set.Icc (-R) ((M : ℝ) + R)} := measure_mono hsub_box
        _ = ENNReal.ofReal ((M + 2 * R) ^ 2) := hbox_vol
    have htoReal := ENNReal.toReal_mono (ENNReal.ofReal_lt_top.ne) hsum_vol
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by positivity)] at htoReal
    exact htoReal
  by_contra hgt1
  have hpos_eps : 0 < (volume U).toReal - 1 := by linarith
  let ε : ℝ := (volume U).toReal - 1
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (max 1 ((4 * R + 4 * R ^ 2 + 1) / ε))
  have hM_ge1_real : (1 : ℝ) < (M : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM_gt
  have hM1 : 1 ≤ M := by
    have : 0 < M := by exact_mod_cast (lt_trans zero_lt_one hM_ge1_real)
    omega
  have hM_bound : (4 * R + 4 * R ^ 2 + 1) / ε < (M : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hM_gt
  have hmul_eps : 4 * R + 4 * R ^ 2 + 1 < (M : ℝ) * ε :=
    (div_lt_iff₀ hpos_eps).mp hM_bound
  have hineq := hgrid M hM1
  push_cast at hineq
  have hvol_eps : (volume U).toReal = 1 + ε := by dsimp [ε]; ring
  rw [hvol_eps] at hineq
  nlinarith

/-- Universal density upper bound `≤ 1` for every lattice packing of any compact convex planar set. -/
private lemma packing_density_le_one {K : Set E} (hcomp : IsCompact K) (hconv : Convex ℝ K)
    {b₁ b₂ : E} (hcov : covol b₁ b₂ ≠ 0) (hpack : Packs K b₁ b₂) :
    (volume K).toReal / covol b₁ b₂ ≤ 1 := by
  let e₀ : E := EuclideanSpace.single 0 1
  let e₁ : E := EuclideanSpace.single 1 1
  rcases exists_cle_of_covol_ne_zero hcov with ⟨T, hTe0, hTe1⟩
  let U : Set E := T.symm '' K
  have hTU : T '' U = K := by
    ext x
    simp [U]
  have hU_comp : IsCompact U := hcomp.image T.symm.continuous
  have hU_conv : Convex ℝ U := hconv.linear_image T.symm.toLinearMap
  have hpack_U : Packs U e₀ e₁ := by
    apply (packs_image_iff T U e₀ e₁).mp
    rwa [hTU, hTe0, hTe1]
  have hdet_pos : 0 < |LinearMap.det T.toLinearMap| := abs_det_pos T
  have hvolK : (volume K).toReal = |LinearMap.det T.toLinearMap| * (volume U).toReal := by
    have hm : volume (T '' U) = ENNReal.ofReal |LinearMap.det T.toLinearMap| * volume U :=
      Measure.addHaar_image_linearMap volume T.toLinearMap U
    rw [← hTU, hm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hdet_pos.le]
  have hcov_eq : covol b₁ b₂ = |LinearMap.det T.toLinearMap| := by
    rw [← hTe0, ← hTe1, covol_map]
    have hcov_std : covol e₀ e₁ = 1 := by
      unfold covol
      simp [e₀, e₁]
    rw [hcov_std, mul_one]
  rw [hvolK, hcov_eq, mul_div_cancel_left₀ _ hdet_pos.ne']
  exact unit_lattice_volume_le_one hU_comp hU_conv hpack_U

/-- The set of lattice packing densities of any compact convex planar set is `BddAbove` by `1`. -/
private lemma bddAbove_packingDensities {K : Set E} (hcomp : IsCompact K) (hconv : Convex ℝ K) :
    BddAbove {δ | ∃ b₁ b₂ : E, covol b₁ b₂ ≠ 0 ∧ Packs K b₁ b₂ ∧
      δ = (volume K).toReal / covol b₁ b₂} := by
  refine ⟨1, ?_⟩
  rintro _ ⟨b₁, b₂, hcov, hpack, rfl⟩
  exact packing_density_le_one hcomp hconv hcov hpack

/-- Every compact convex planar set satisfies `latticePackingDensity K ≤ 1`. -/
private lemma latticePackingDensity_le_one {K : Set E}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) :
    latticePackingDensity K ≤ 1 := by
  unfold latticePackingDensity
  by_cases hne : {δ | ∃ b₁ b₂ : E, covol b₁ b₂ ≠ 0 ∧ Packs K b₁ b₂ ∧
      δ = (volume K).toReal / covol b₁ b₂}.Nonempty
  · refine csSup_le hne ?_
    rintro _ ⟨b₁, b₂, hcov, hpack, rfl⟩
    exact packing_density_le_one hcomp hconv hcov hpack
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    norm_num

/-- Every centrally symmetric parallelogram `T '' [-1, 1]²` has exact lattice packing density `1`,
resolving Reinhardt conjecture unconditionally for all parallelograms. -/
private lemma latticePackingDensity_parallelogram_eq_one (T : E ≃L[ℝ] E) :
    latticePackingDensity (T '' {x : E | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1}) =
      1 ∧
    smoothedOctagonDensity ≤
      latticePackingDensity (T '' {x : E | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1}) := by
  let Q : Set E := {x : E | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1}
  have hQ_closed : IsClosed Q :=
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1))
  have hQ_sub : Q ⊆ Metric.closedBall 0 2 := by
    intro x ⟨hx0, hx1⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    rcases hx0 with ⟨hx0a, hx0b⟩
    rcases hx1 with ⟨hx1a, hx1b⟩
    have hsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := norm_sq_eq x
    nlinarith [norm_nonneg x]
  have hQ_comp : IsCompact Q :=
    Metric.isCompact_of_isClosed_isBounded hQ_closed (Metric.isBounded_closedBall.subset hQ_sub)
  have hQ_conv : Convex ℝ Q := by
    intro x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ a b ha hb hab
    exact ⟨(convex_Icc (-1 : ℝ) 1) hx0 hy0 ha hb hab,
      (convex_Icc (-1 : ℝ) 1) hx1 hy1 ha hb hab⟩
  let b₁ : E := (2 : ℝ) • EuclideanSpace.single 0 1
  let b₂ : E := (2 : ℝ) • EuclideanSpace.single 1 1
  have hcov4 : covol b₁ b₂ = 4 := by
    unfold covol
    simp [b₁, b₂]
    norm_num
  have hint_sub : interior Q ⊆ {x : E | |x 0| < 1 ∧ |x 1| < 1} := by
    intro x hx
    rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx) with ⟨r, hr, hball⟩
    let δ : ℝ := r / 2
    have hδ_pos : 0 < δ := by positivity
    have hδ_lt : δ < r := half_lt_self hr
    have hstep0p : x + δ • EuclideanSpace.single 0 1 ∈ Q := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul_single, abs_of_pos hδ_pos]
      exact hδ_lt
    have hstep0m : x + (-δ) • EuclideanSpace.single 0 1 ∈ Q := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul_single, abs_neg,
        abs_of_pos hδ_pos]
      exact hδ_lt
    have hstep1p : x + δ • EuclideanSpace.single 1 1 ∈ Q := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul_single, abs_of_pos hδ_pos]
      exact hδ_lt
    have hstep1m : x + (-δ) • EuclideanSpace.single 1 1 ∈ Q := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul_single, abs_neg,
        abs_of_pos hδ_pos]
      exact hδ_lt
    have h0p := hstep0p.1.2
    have h0m := hstep0m.1.1
    have h1p := hstep1p.2.2
    have h1m := hstep1m.2.1
    simp at h0p h0m h1p h1m
    exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  have hpack_Q : Packs Q b₁ b₂ := by
    rintro v ⟨m, n, rfl⟩ hv0
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    rw [interior_image_add_right] at hy₂
    rcases hy₂ with ⟨z, hz, rfl⟩
    rcases hint_sub hy₁ with ⟨hy0, hy1⟩
    rcases hint_sub hz with ⟨hz0, hz1⟩
    rcases abs_lt.mp hy0 with ⟨hy0a, hy0b⟩
    rcases abs_lt.mp hy1 with ⟨hy1a, hy1b⟩
    rcases abs_lt.mp hz0 with ⟨hz0a, hz0b⟩
    rcases abs_lt.mp hz1 with ⟨hz1a, hz1b⟩
    simp [b₁, b₂] at hy0a hy0b hy1a hy1b
    have hm_zero : m = 0 := by
      have hm_lt1 : (-1 : ℝ) < (m : ℝ) := by linarith
      have hm_gt1 : (m : ℝ) < (1 : ℝ) := by linarith
      have hm_int1 : (-1 : ℤ) < m := by exact_mod_cast hm_lt1
      have hm_int2 : m < (1 : ℤ) := by exact_mod_cast hm_gt1
      omega
    have hn_zero : n = 0 := by
      have hn_lt1 : (-1 : ℝ) < (n : ℝ) := by linarith
      have hn_gt1 : (n : ℝ) < (1 : ℝ) := by linarith
      have hn_int1 : (-1 : ℤ) < n := by exact_mod_cast hn_lt1
      have hn_int2 : n < (1 : ℤ) := by exact_mod_cast hn_gt1
      omega
    apply hv0
    rw [hm_zero, hn_zero]
    simp
  have hvolQ : (volume Q).toReal = 4 := by
    have hv : volume Q = ENNReal.ofReal (1 - -1) * ENNReal.ofReal (1 - -1) :=
      volume_rect (-1) 1 (-1) 1
    rw [hv, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hQ_ge1 : 1 ≤ latticePackingDensity Q := by
    unfold latticePackingDensity
    refine le_csSup (bddAbove_packingDensities hQ_comp hQ_conv) ?_
    refine ⟨b₁, b₂, ?_, hpack_Q, ?_⟩
    · rw [hcov4]
      norm_num
    · rw [hvolQ, hcov4]
      norm_num
  have hQ_eq1 : latticePackingDensity Q = 1 :=
    le_antisymm (latticePackingDensity_le_one hQ_comp hQ_conv) hQ_ge1
  have hTQ_eq1 : latticePackingDensity (T '' Q) = 1 := by
    rw [latticePackingDensity_image, hQ_eq1]
  exact ⟨hTQ_eq1, by linarith [smoothedOctagonDensity_bounds.2, hTQ_eq1]⟩

/-- Centrally symmetric planar convex bodies whose boundary `frontier K` contains a nontrivial
line segment (including all centrally symmetric polygons and Reinhardt smoothed octagon). -/
def H1 : Prop :=
  ∀ K : Set E,
    IsCompact K →
    Convex ℝ K →
    (interior K).Nonempty →
    (∀ x ∈ K, -x ∈ K) →
    (0 < smoothedOctagonDensity ∧ smoothedOctagonDensity < 1) →
    BddAbove {δ | ∃ b₁ b₂ : E, covol b₁ b₂ ≠ 0 ∧ Packs K b₁ b₂ ∧
      δ = (volume K).toReal / covol b₁ b₂} →
    latticePackingDensity K ≤ 1 →
    (∀ T : E ≃L[ℝ] E, latticePackingDensity (T '' K) = latticePackingDensity K) →
    (∃ p ∈ frontier K, ∃ q ∈ frontier K, p ≠ q ∧ segment ℝ p q ⊆ frontier K) →
    smoothedOctagonDensity ≤ latticePackingDensity K

/-- Strictly convex centrally symmetric planar bodies (`frontier K` contains no nontrivial line
segment). -/
def H2 : Prop :=
  ∀ K : Set E,
    IsCompact K →
    Convex ℝ K →
    (interior K).Nonempty →
    (∀ x ∈ K, -x ∈ K) →
    (0 < smoothedOctagonDensity ∧ smoothedOctagonDensity < 1) →
    BddAbove {δ | ∃ b₁ b₂ : E, covol b₁ b₂ ≠ 0 ∧ Packs K b₁ b₂ ∧
      δ = (volume K).toReal / covol b₁ b₂} →
    latticePackingDensity K ≤ 1 →
    (∀ T : E ≃L[ℝ] E, latticePackingDensity (T '' K) = latticePackingDensity K) →
    (∀ p ∈ frontier K, ∀ q ∈ frontier K, p ≠ q → ¬ segment ℝ p q ⊆ frontier K) →
    smoothedOctagonDensity ≤ latticePackingDensity K

theorem main : H1 → H2 → type_of% @OMA.S_wp_reinhardt_s_conjecture.main := by
  intro h1 h2 K hcomp hconv hne hsymm
  have hbounds := smoothedOctagonDensity_bounds
  have hbdd := bddAbove_packingDensities hcomp hconv
  have hle1 := latticePackingDensity_le_one hcomp hconv
  have hgl2 : ∀ T : E ≃L[ℝ] E, latticePackingDensity (T '' K) = latticePackingDensity K :=
    fun T => latticePackingDensity_image T K
  by_cases hseg : ∃ p ∈ frontier K, ∃ q ∈ frontier K, p ≠ q ∧ segment ℝ p q ⊆ frontier K
  · exact h1 K hcomp hconv hne hsymm hbounds hbdd hle1 hgl2 hseg
  · have hstrict : ∀ p ∈ frontier K, ∀ q ∈ frontier K, p ≠ q → ¬ segment ℝ p q ⊆ frontier K :=
      fun p hp q hq hpq hsub => hseg ⟨p, hp, q, hq, hpq, hsub⟩
    exact h2 K hcomp hconv hne hsymm hbounds hbdd hle1 hgl2 hstrict

end OMA.R_wp_reinhardt_s_conjecture_R1
