import OMAReductions.R_mo_271972_R1

open MeasureTheory Set Filter Topology
open OMA.R_mo_271972_R1

namespace OMA_mo_271972_R1_H2

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev SO3Set : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
  (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ))
instance : FirstCountableTopology (Matrix (Fin 3) (Fin 3) ℝ) :=
  show FirstCountableTopology (Fin 3 → Fin 3 → ℝ) from inferInstance

abbrev Orth2Set : Set (E3 × E3) :=
  {p : E3 × E3 | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ inner ℝ p.1 p.2 = 0}

/-! ## General 1D unique-root continuity -/

lemma continuousOn_unique_root_mono {X : Type*} [TopologicalSpace X]
    {S : Set X} {a b : ℝ} (_hab : a ≤ b)
    {f : X → ℝ → ℝ} {g r : X → ℝ}
    (hf : ContinuousOn (fun p : X × ℝ => f p.1 p.2) (S ×ˢ Icc a b))
    (hg : ContinuousOn g S)
    (hmono : ∀ x ∈ S, StrictMonoOn (f x) (Icc a b))
    (hr_mem : ∀ x ∈ S, r x ∈ Icc a b)
    (hr_eq : ∀ x ∈ S, f x (r x) = g x) :
    ContinuousOn r S := by
  intro x₀ hx₀
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have h_upper : ∀ᶠ x in 𝓝[S] x₀, r x < r x₀ + ε := by
    by_cases hb : r x₀ < b
    · set t := min b (r x₀ + ε)
      have ht_gt : r x₀ < t := lt_min hb (by linarith)
      have ht_mem : t ∈ Icc a b := ⟨le_trans (hr_mem x₀ hx₀).1 ht_gt.le, min_le_left _ _⟩
      have hpos : 0 < f x₀ t - g x₀ := by
        rw [← hr_eq x₀ hx₀]
        exact sub_pos.2 (hmono x₀ hx₀ (hr_mem x₀ hx₀) ht_mem ht_gt)
      have hcont : ContinuousWithinAt (fun x => f x t - g x) S x₀ := by
        have hft : ContinuousWithinAt (fun x => f x t) S x₀ := by
          have hf_at : ContinuousWithinAt (fun p : X × ℝ => f p.1 p.2) (S ×ˢ Icc a b) (x₀, t) :=
            hf (x₀, t) ⟨hx₀, ht_mem⟩
          have hpair : ContinuousWithinAt (fun x => (x, t)) S x₀ :=
            continuousWithinAt_id.prodMk continuousWithinAt_const
          have hmap : MapsTo (fun x => (x, t)) S (S ×ˢ Icc a b) := fun x hx => ⟨hx, ht_mem⟩
          exact ContinuousWithinAt.comp (g := fun p : X × ℝ => f p.1 p.2) (f := fun x => (x, t)) hf_at hpair hmap
        exact hft.sub (hg x₀ hx₀)
      have hev : ∀ᶠ x in 𝓝[S] x₀, 0 < f x t - g x :=
        hcont.eventually (Ioi_mem_nhds hpos)
      filter_upwards [hev, self_mem_nhdsWithin] with x hx hxS
      have hlt : r x < t := by
        by_contra hge
        push Not at hge
        have hle : f x t ≤ f x (r x) := (hmono x hxS).monotoneOn ht_mem (hr_mem x hxS) hge
        rw [hr_eq x hxS] at hle
        linarith
      exact lt_of_lt_of_le hlt (min_le_right _ _)
    · have heq : r x₀ = b := le_antisymm (hr_mem x₀ hx₀).2 (not_lt.1 hb)
      filter_upwards [self_mem_nhdsWithin] with x hxS
      have hle : r x ≤ b := (hr_mem x hxS).2
      linarith
  have h_lower : ∀ᶠ x in 𝓝[S] x₀, r x₀ - ε < r x := by
    by_cases ha : a < r x₀
    · set t := max a (r x₀ - ε)
      have ht_lt : t < r x₀ := max_lt ha (by linarith)
      have ht_mem : t ∈ Icc a b := ⟨le_max_left _ _, le_trans ht_lt.le (hr_mem x₀ hx₀).2⟩
      have hpos : 0 < g x₀ - f x₀ t := by
        rw [← hr_eq x₀ hx₀]
        exact sub_pos.2 (hmono x₀ hx₀ ht_mem (hr_mem x₀ hx₀) ht_lt)
      have hcont : ContinuousWithinAt (fun x => g x - f x t) S x₀ := by
        have hft : ContinuousWithinAt (fun x => f x t) S x₀ := by
          have hf_at : ContinuousWithinAt (fun p : X × ℝ => f p.1 p.2) (S ×ˢ Icc a b) (x₀, t) :=
            hf (x₀, t) ⟨hx₀, ht_mem⟩
          have hpair : ContinuousWithinAt (fun x => (x, t)) S x₀ :=
            continuousWithinAt_id.prodMk continuousWithinAt_const
          have hmap : MapsTo (fun x => (x, t)) S (S ×ˢ Icc a b) := fun x hx => ⟨hx, ht_mem⟩
          exact ContinuousWithinAt.comp (g := fun p : X × ℝ => f p.1 p.2) (f := fun x => (x, t)) hf_at hpair hmap
        exact (hg x₀ hx₀).sub hft
      have hev : ∀ᶠ x in 𝓝[S] x₀, 0 < g x - f x t :=
        hcont.eventually (Ioi_mem_nhds hpos)
      filter_upwards [hev, self_mem_nhdsWithin] with x hx hxS
      have hgt : t < r x := by
        by_contra hle
        push Not at hle
        have hle' : f x (r x) ≤ f x t := (hmono x hxS).monotoneOn (hr_mem x hxS) ht_mem hle
        rw [hr_eq x hxS] at hle'
        linarith
      exact lt_of_le_of_lt (le_max_right _ _) hgt
    · have heq : r x₀ = a := le_antisymm (not_lt.1 ha) (hr_mem x₀ hx₀).1
      filter_upwards [self_mem_nhdsWithin] with x hxS
      have hge : a ≤ r x := (hr_mem x hxS).1
      linarith
  filter_upwards [h_upper, h_lower] with x hu hl
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

lemma continuousOn_unique_root_anti {X : Type*} [TopologicalSpace X]
    {S : Set X} {a b : ℝ} (_hab : a ≤ b)
    {f : X → ℝ → ℝ} {g r : X → ℝ}
    (hf : ContinuousOn (fun p : X × ℝ => f p.1 p.2) (S ×ˢ Icc a b))
    (hg : ContinuousOn g S)
    (hanti : ∀ x ∈ S, StrictAntiOn (f x) (Icc a b))
    (hr_mem : ∀ x ∈ S, r x ∈ Icc a b)
    (hr_eq : ∀ x ∈ S, f x (r x) = g x) :
    ContinuousOn r S := by
  refine continuousOn_unique_root_mono (f := fun x t => -f x t) (g := fun x => -g x)
    _hab hf.neg hg.neg ?_ hr_mem ?_
  · intro x hx
    exact (hanti x hx).neg
  · intro x hx
    simp [hr_eq x hx]

/-! ## Symmetric convex body basics -/

lemma zero_mem_interior_of_symm {K : Set E3} (hKconv : Convex ℝ K)
    (hKint : (interior K).Nonempty) (hKsym : ∀ x ∈ K, -x ∈ K) :
    (0 : E3) ∈ interior K := by
  rcases hKint with ⟨x₀, hx₀⟩
  have hneg_mem : -x₀ ∈ interior K := by
    have hsub : -(interior K) ⊆ K := by
      intro y hy
      have hy' : -y ∈ interior K := by simpa using hy
      have : -(-y) ∈ K := hKsym (-y) (interior_subset hy')
      simpa using this
    have hopen : IsOpen (-(interior K)) := isOpen_interior.neg
    have hsub_int : -(interior K) ⊆ interior K := interior_maximal hsub hopen
    exact hsub_int (by simpa using hx₀)
  have h0 : (0 : E3) = (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • (-x₀) := by
    rw [smul_neg, add_neg_cancel]
  rw [h0]
  exact hKconv.interior hx₀ hneg_mem (by norm_num) (by norm_num) (by norm_num)

lemma exists_ball_subset_K {K : Set E3} (hKconv : Convex ℝ K)
    (hKint : (interior K).Nonempty) (hKsym : ∀ x ∈ K, -x ∈ K) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.ball (0 : E3) δ ⊆ K := by
  have h0 := zero_mem_interior_of_symm hKconv hKint hKsym
  rcases Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h0) with ⟨δ, hδ, hsub⟩
  exact ⟨δ, hδ, hsub⟩

lemma exists_K_subset_closedBall {K : Set E3} (hKcomp : IsCompact K) :
    ∃ R : ℝ, 0 < R ∧ K ⊆ Metric.closedBall (0 : E3) R := by
  rcases hKcomp.isBounded.subset_closedBall (0 : E3) with ⟨R, hR⟩
  refine ⟨max R 1, by positivity, hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))⟩

/-! ## SO(3) rows and orthonormal frames -/

def row (U : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) : E3 :=
  WithLp.toLp 2 (U i)

lemma continuous_row (i : Fin 3) : Continuous (fun U : Matrix (Fin 3) (Fin 3) ℝ => row U i) := by
  unfold row
  have h1 : Continuous (fun U : Matrix (Fin 3) (Fin 3) ℝ => U i) :=
    continuous_pi fun j => (continuous_apply j).comp (continuous_apply i)
  exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.continuous_of_finiteDimensional.comp h1

lemma inner_row_eq (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : U ∈ SO3Set) (i j : Fin 3) :
    inner ℝ (row U i) (row U j) = if i = j then 1 else 0 := by
  have horth : U * U.transpose = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1 hU.1
  have hij := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) horth
  rw [Matrix.mul_apply, Matrix.one_apply] at hij
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, row, WithLp.ofLp_toLp]
  simpa [Matrix.transpose_apply, mul_comm] using hij

lemma norm_row (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : U ∈ SO3Set) (i : Fin 3) :
    ‖row U i‖ = 1 := by
  have h := inner_row_eq U hU i i
  simp only [↓reduceIte, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (row U i)]

lemma row_g1 (U : Matrix (Fin 3) (Fin 3) ℝ) :
    row (Matrix.of ![-U 0, U 1, -U 2]) 0 = -row U 0 ∧
    row (Matrix.of ![-U 0, U 1, -U 2]) 1 = row U 1 ∧
    row (Matrix.of ![-U 0, U 1, -U 2]) 2 = -row U 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext j <;> simp [row]

lemma row_g2 (U : Matrix (Fin 3) (Fin 3) ℝ) :
    row (Matrix.of ![U 0, U 2, -U 1]) 0 = row U 0 ∧
    row (Matrix.of ![U 0, U 2, -U 1]) 1 = row U 2 ∧
    row (Matrix.of ![U 0, U 2, -U 1]) 2 = -row U 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext j <;> simp [row]

/-! ## Embedding E2 into E3 and Hausdorff measure -/

def embed (u₁ u₂ : E3) : E2 →ₗ[ℝ] E3 where
  toFun y := y 0 • u₁ + y 1 • u₂
  map_add' y z := by simp [add_smul]; abel
  map_smul' c y := by simp [smul_add, mul_smul]

lemma continuous_embed_uncurry :
    Continuous (fun p : (E3 × E3) × E2 => embed p.1.1 p.1.2 p.2) := by
  unfold embed
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  have h0 : Continuous (fun y : E2 => y 0) :=
    (continuous_apply (0 : Fin 2)).comp
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).continuous_of_finiteDimensional
  have h1 : Continuous (fun y : E2 => y 1) :=
    (continuous_apply (1 : Fin 2)).comp
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).continuous_of_finiteDimensional
  exact ((h0.comp continuous_snd).smul (continuous_fst.comp continuous_fst)).add
    ((h1.comp continuous_snd).smul (continuous_snd.comp continuous_fst))

lemma norm_embed {u₁ u₂ : E3} (h1 : ‖u₁‖ = 1) (h2 : ‖u₂‖ = 1) (h12 : inner ℝ u₁ u₂ = 0)
    (y : E2) : ‖embed u₁ u₂ y‖ = ‖y‖ := by
  have h21 : inner ℝ u₂ u₁ = 0 := by rw [real_inner_comm, h12]
  have hsq : ‖embed u₁ u₂ y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    have hL : inner ℝ (embed u₁ u₂ y) (embed u₁ u₂ y) = (y 0) ^ 2 + (y 1) ^ 2 := by
      simp only [embed, LinearMap.coe_mk, AddHom.coe_mk, inner_add_left, inner_add_right,
        inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, h1, h2, h12, h21,
        conj_trivial]
      ring
    have hR : inner ℝ y y = (y 0) ^ 2 + (y 1) ^ 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Fin.sum_univ_two]
      ring
    rw [hL, hR]
  nlinarith [norm_nonneg (embed u₁ u₂ y), norm_nonneg y]

lemma isometry_embed {u₁ u₂ : E3} (h1 : ‖u₁‖ = 1) (h2 : ‖u₂‖ = 1) (h12 : inner ℝ u₁ u₂ = 0) :
    Isometry (embed u₁ u₂) :=
  AddMonoidHomClass.isometry_of_norm (embed u₁ u₂) (norm_embed h1 h2 h12)

lemma range_embed_eq_plane (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : U ∈ SO3Set) :
    Set.range (embed (row U 1) (row U 2)) = {x : E3 | inner ℝ (row U 0) x = 0} := by
  have h01 : inner ℝ (row U 0) (row U 1) = 0 := by simpa using inner_row_eq U hU 0 1
  have h02 : inner ℝ (row U 0) (row U 2) = 0 := by simpa using inner_row_eq U hU 0 2
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    simp only [mem_ofPred_eq, embed, LinearMap.coe_mk, AddHom.coe_mk, inner_add_right,
      inner_smul_right, h01, h02]
    norm_num
  · intro hx
    refine ⟨WithLp.toLp 2 ![inner ℝ (row U 1) x, inner ℝ (row U 2) x], ?_⟩
    have hbasis : ∀ v : E3, v = inner ℝ (row U 0) v • row U 0 +
        inner ℝ (row U 1) v • row U 1 + inner ℝ (row U 2) v • row U 2 := by
      intro v
      have horth : U.transpose * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).1 hU.1
      ext j
      have hsum : ∑ i : Fin 3, (row U i j) * (inner ℝ (row U i) v) = v j := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, row,
          WithLp.ofLp_toLp, Finset.mul_sum]
        rw [Finset.sum_comm]
        have h2 : ∀ k : Fin 3, ∑ i : Fin 3, U i j * (v k * U i k) =
            (U.transpose * U) j k * v k := by
          intro k
          rw [Matrix.mul_apply]
          simp only [Matrix.transpose_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        simp_rw [h2, horth, Matrix.one_apply]
        simp
      have h3 := hsum.symm
      rw [Fin.sum_univ_three] at h3
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith
    have hx' := hbasis x
    simp only [mem_ofPred_eq] at hx
    rw [hx, zero_smul, zero_add] at hx'
    simp only [embed, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact hx'.symm

lemma hausdorffMeasure_E2_eq_smul_volume :
    ∃ c : ENNReal, c ≠ 0 ∧ c ≠ ⊤ ∧ (μH[2] : Measure E2) = c • volume := by
  have hinst : Measure.IsAddHaarMeasure (μH[2] : Measure E2) := by
    have hfin : (Module.finrank ℝ E2 : ℝ) = 2 := by simp [E2]
    rw [← hfin]
    exact MeasureTheory.isAddHaarMeasure_hausdorffMeasure
  have heq : (μH[2] : Measure E2) =
      Measure.addHaarScalarFactor (μH[2] : Measure E2) volume • volume :=
    Measure.isAddLeftInvariant_eq_smul (μH[2] : Measure E2) volume
  refine ⟨Measure.addHaarScalarFactor (μH[2] : Measure E2) volume, ?_, ?_, heq⟩
  · exact ENNReal.coe_ne_zero.2 (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne'
  · exact ENNReal.coe_ne_top

/-! ## Step 1: 2D quadrant-bisecting angle `tStar` -/

def K2 (K : Set E3) (U : Matrix (Fin 3) (Fin 3) ℝ) : Set E2 :=
  {y : E2 | embed (row U 1) (row U 2) y ∈ K}

def S2 (K : Set E3) (U : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) : Set E2 :=
  K2 K U ∩ {y : E2 | 0 < y 0 * Real.cos t + y 1 * Real.sin t ∧
    0 < y 0 * Real.cos t - y 1 * Real.sin t}

lemma convex_K2 {K : Set E3} (hKconv : Convex ℝ K) (U : Matrix (Fin 3) (Fin 3) ℝ) :
    Convex ℝ (K2 K U) :=
  hKconv.linear_preimage (embed (row U 1) (row U 2))

lemma isClosed_K2 {K : Set E3} (hKcomp : IsCompact K) (U : Matrix (Fin 3) (Fin 3) ℝ) :
    IsClosed (K2 K U) :=
  hKcomp.isClosed.preimage (embed (row U 1) (row U 2)).continuous_of_finiteDimensional

lemma measurableSet_S2 {K : Set E3} (hKcomp : IsCompact K)
    (U : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) :
    MeasurableSet (S2 K U t) := by
  have h0 : Continuous (fun y : E2 => y 0) :=
    (continuous_apply (0 : Fin 2)).comp
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).continuous_of_finiteDimensional
  have h1 : Continuous (fun y : E2 => y 1) :=
    (continuous_apply (1 : Fin 2)).comp
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).continuous_of_finiteDimensional
  have ho1 : IsOpen {y : E2 | 0 < y 0 * Real.cos t + y 1 * Real.sin t} :=
    isOpen_lt continuous_const ((h0.mul continuous_const).add (h1.mul continuous_const))
  have ho2 : IsOpen {y : E2 | 0 < y 0 * Real.cos t - y 1 * Real.sin t} :=
    isOpen_lt continuous_const ((h0.mul continuous_const).sub (h1.mul continuous_const))
  exact (isClosed_K2 hKcomp U).measurableSet.inter (ho1.inter ho2).measurableSet

lemma K2_subset_closedBall {K : Set E3} {R : ℝ} (hKR : K ⊆ Metric.closedBall (0 : E3) R)
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ SO3Set) :
    K2 K U ⊆ Metric.closedBall (0 : E2) R := by
  intro y hy
  have h1 : ‖embed (row U 1) (row U 2) y‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hKR hy
  rw [norm_embed (norm_row U hU 1) (norm_row U hU 2) (by simpa using inner_row_eq U hU 1 2)] at h1
  simpa [Metric.mem_closedBall, dist_zero_right] using h1

lemma ball_subset_K2 {K : Set E3} {δ : ℝ} (hKδ : Metric.ball (0 : E3) δ ⊆ K)
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ SO3Set) :
    Metric.ball (0 : E2) δ ⊆ K2 K U := by
  intro y hy
  apply hKδ
  rw [Metric.mem_ball, dist_zero_right,
    norm_embed (norm_row U hU 1) (norm_row U hU 2) (by simpa using inner_row_eq U hU 1 2)]
  simpa [Metric.mem_ball, dist_zero_right] using hy

lemma volume_K2_ne_top {K : Set E3} (hKcomp : IsCompact K)
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ SO3Set) :
    volume (K2 K U) ≠ ⊤ := by
  rcases exists_K_subset_closedBall hKcomp with ⟨R, _, hKR⟩
  exact ne_top_of_le_ne_top (measure_closedBall_lt_top.ne)
    (measure_mono (K2_subset_closedBall hKR hU))

lemma volume_K2_pos {K : Set E3} (hKconv : Convex ℝ K) (hKcomp : IsCompact K)
    (hKint : (interior K).Nonempty) (hKsym : ∀ x ∈ K, -x ∈ K)
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ SO3Set) :
    0 < (volume (K2 K U)).toReal := by
  rcases exists_ball_subset_K hKconv hKint hKsym with ⟨δ, hδ, hKδ⟩
  have hpos : 0 < volume (K2 K U) :=
    lt_of_lt_of_le (Metric.measure_ball_pos volume 0 hδ) (measure_mono (ball_subset_K2 hKδ hU))
  exact ENNReal.toReal_pos hpos.ne' (volume_K2_ne_top hKcomp hU)

lemma embed_mem_interior_of_mem_interior_K2 {K : Set E3} (hKconv : Convex ℝ K)
    {δ : ℝ} (hδ : 0 < δ) (hKδ : Metric.ball (0 : E3) δ ⊆ K)
    (U : Matrix (Fin 3) (Fin 3) ℝ) {y : E2} (hy : y ∈ interior (K2 K U)) :
    embed (row U 1) (row U 2) y ∈ interior K := by
  rcases Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hy) with ⟨r, hr, hball⟩
  set ε : ℝ := r / (2 * (‖y‖ + 1))
  have hε : 0 < ε := by positivity
  have hyε : (1 + ε) • y ∈ K2 K U := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : (1 + ε) • y - y = ε • y := by rw [add_smul, one_smul, add_sub_cancel_left]
    rw [hsub, norm_smul, Real.norm_of_nonneg hε.le]
    have h1 : ε * ‖y‖ = r / 2 * (‖y‖ / (‖y‖ + 1)) := by dsimp [ε]; field_simp
    have h2 : ‖y‖ / (‖y‖ + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    nlinarith
  have h_emb : embed (row U 1) (row U 2) ((1 + ε) • y) ∈ K := hyε
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨ε / (1 + ε) * δ, by positivity, ?_⟩
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  set w : E3 := ((1 + ε) / ε) • (z - embed (row U 1) (row U 2) y)
  have hw : w ∈ K := by
    apply hKδ
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hmul : (1 + ε) / ε * (ε / (1 + ε) * δ) = δ := by field_simp
    calc (1 + ε) / ε * ‖z - embed (row U 1) (row U 2) y‖
        < (1 + ε) / ε * (ε / (1 + ε) * δ) := by gcongr
      _ = δ := hmul
  have hz_eq : z = (1 / (1 + ε)) • embed (row U 1) (row U 2) ((1 + ε) • y) +
      (ε / (1 + ε)) • w := by
    rw [map_smul, smul_smul, smul_smul]
    have h1 : 1 / (1 + ε) * (1 + ε) = 1 := by field_simp
    have h2 : ε / (1 + ε) * ((1 + ε) / ε) = 1 := by field_simp
    rw [h1, h2, one_smul, one_smul, add_sub_cancel]
  rw [hz_eq]
  exact hKconv h_emb hw (by positivity) (by positivity) (by field_simp)

lemma line_null_E2 (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    volume {y : E2 | y 0 * a + y 1 * b = 0} = 0 := by
  let L : E2 →ₗ[ℝ] ℝ :=
    { toFun := fun y => y 0 * a + y 1 * b
      map_add' := fun x y => by simp; ring
      map_smul' := fun c x => by simp; ring }
  have hker : {y : E2 | y 0 * a + y 1 * b = 0} = (LinearMap.ker L : Set E2) := by
    ext y; simp [L]
  rw [hker]
  apply Measure.addHaar_submodule
  intro htop
  have h1 : L (WithLp.toLp 2 ![a, b]) = 0 := by
    have : WithLp.toLp 2 ![a, b] ∈ LinearMap.ker L := by rw [htop]; trivial
    exact this
  simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
  rcases hab with ha | hb
  · nlinarith [mul_self_pos.2 ha, mul_self_nonneg b]
  · nlinarith [mul_self_pos.2 hb, mul_self_nonneg a]

lemma continuousOn_area2 {K : Set E3} (hKconv : Convex ℝ K) (hKcomp : IsCompact K)
    (hKint : (interior K).Nonempty) (hKsym : ∀ x ∈ K, -x ∈ K) :
    ContinuousOn (fun U => (volume (K2 K U)).toReal) SO3Set := by
  classical
  rcases exists_ball_subset_K hKconv hKint hKsym with ⟨δ, hδ, hKδ⟩
  rcases exists_K_subset_closedBall hKcomp with ⟨R, _, hKR⟩
  intro U₀ hU₀
  rw [ContinuousWithinAt, tendsto_iff_seq_tendsto]
  intro u hu
  have h_eq : ∀ U, (volume (K2 K U)).toReal =
      ∫ y : E2, (K2 K U).indicator (1 : E2 → ℝ) y := by
    intro U
    rw [integral_indicator_one (isClosed_K2 hKcomp U).measurableSet]
    rfl
  have hu_mem : ∀ᶠ n in atTop, u n ∈ SO3Set := hu.eventually self_mem_nhdsWithin
  have hu_val : Tendsto u atTop (𝓝 U₀) := tendsto_nhds_of_tendsto_nhdsWithin hu
  -- Pass to a tail or use indicator on u n ∈ SO3Set
  have htail : Tendsto (fun n => ∫ y : E2,
      (if u n ∈ SO3Set then K2 K (u n) else ∅).indicator (1 : E2 → ℝ) y) atTop
      (𝓝 (∫ y : E2, (K2 K U₀).indicator (1 : E2 → ℝ) y)) := by
    refine tendsto_integral_of_dominated_convergence
      (bound := (Metric.closedBall (0 : E2) R).indicator (fun _ => (1 : ℝ))) ?_ ?_ ?_ ?_
    · intro n
      by_cases hn : u n ∈ SO3Set
      · simp only [hn, ↓reduceIte]
        exact aestronglyMeasurable_const.indicator (isClosed_K2 hKcomp (u n)).measurableSet
      · simp only [hn, ↓reduceIte, indicator_empty]; exact aestronglyMeasurable_const
    · exact (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
    · intro n
      filter_upwards with y
      by_cases hn : u n ∈ SO3Set
      · simp only [hn, ↓reduceIte]
        by_cases hy : y ∈ K2 K (u n)
        · have hyR := K2_subset_closedBall hKR hn hy
          simp [hy, hyR]
        · by_cases hyR : y ∈ Metric.closedBall (0 : E2) R <;> simp [hy, hyR]
      · by_cases hyR : y ∈ Metric.closedBall (0 : E2) R <;> simp [hn, hyR]
    · have hfront : volume (frontier (K2 K U₀)) = 0 :=
        (convex_K2 hKconv U₀).addHaar_frontier (μ := volume)
      have hfront_ae : ∀ᵐ y ∂volume, y ∉ frontier (K2 K U₀) := by
        rw [ae_iff]; simpa using hfront
      filter_upwards [hfront_ae] with y hy
      have hemb : Tendsto (fun n => embed (row (u n) 1) (row (u n) 2) y) atTop
          (𝓝 (embed (row U₀ 1) (row U₀ 2) y)) := by
        have h1 := (continuous_row 1).tendsto U₀ |>.comp hu_val
        have h2 := (continuous_row 2).tendsto U₀ |>.comp hu_val
        exact (tendsto_const_nhds.smul h1).add (tendsto_const_nhds.smul h2)
      by_cases hyK : y ∈ K2 K U₀
      · have hy_int : y ∈ interior (K2 K U₀) := by
          have hcl : y ∈ closure (K2 K U₀) := subset_closure hyK
          by_contra hni
          exact hy ⟨hcl, hni⟩
        have hK_int := embed_mem_interior_of_mem_interior_K2 hKconv hδ hKδ U₀ hy_int
        have hev : ∀ᶠ n in atTop, embed (row (u n) 1) (row (u n) 2) y ∈ K :=
          hemb.eventually (mem_interior_iff_mem_nhds.1 hK_int)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hu_mem, hev] with n hmem hn
        have hn' : y ∈ K2 K (u n) := hn
        simp [hmem, hyK, hn']
      · have hnotK : embed (row U₀ 1) (row U₀ 2) y ∈ Kᶜ := hyK
        have hev : ∀ᶠ n in atTop, embed (row (u n) 1) (row (u n) 2) y ∈ Kᶜ :=
          hemb.eventually (hKcomp.isClosed.isOpen_compl.mem_nhds hnotK)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hu_mem, hev] with n hmem hn
        have hn' : y ∉ K2 K (u n) := hn
        simp [hmem, hyK, hn']
  rw [h_eq U₀]
  refine htail.congr' ?_
  filter_upwards [hu_mem] with n hmem
  simp [hmem, h_eq (u n)]

lemma continuousOn_sec2 {K : Set E3} (hKconv : Convex ℝ K) (hKcomp : IsCompact K)
    (hKint : (interior K).Nonempty) (hKsym : ∀ x ∈ K, -x ∈ K) :
    ContinuousOn (fun p : Matrix (Fin 3) (Fin 3) ℝ × ℝ => (volume (S2 K p.1 p.2)).toReal)
      (SO3Set ×ˢ Icc 0 (Real.pi / 2)) := by
  classical
  rcases exists_ball_subset_K hKconv hKint hKsym with ⟨δ, hδ, hKδ⟩
  rcases exists_K_subset_closedBall hKcomp with ⟨R, _, hKR⟩
  intro p₀ hp₀
  rw [ContinuousWithinAt, tendsto_iff_seq_tendsto]
  intro u hu
  have h_eq : ∀ p : Matrix (Fin 3) (Fin 3) ℝ × ℝ,
      (volume (S2 K p.1 p.2)).toReal =
      ∫ y : E2, (S2 K p.1 p.2).indicator (1 : E2 → ℝ) y := by
    intro p
    rw [integral_indicator_one (measurableSet_S2 hKcomp p.1 p.2)]
    rfl
  have hu_mem : ∀ᶠ n in atTop, u n ∈ SO3Set ×ˢ Icc 0 (Real.pi / 2) :=
    hu.eventually self_mem_nhdsWithin
  have hu_val : Tendsto u atTop (𝓝 p₀) := tendsto_nhds_of_tendsto_nhdsWithin hu
  have htail : Tendsto (fun n => ∫ y : E2,
      (if (u n).1 ∈ SO3Set then S2 K (u n).1 (u n).2 else ∅).indicator (1 : E2 → ℝ) y) atTop
      (𝓝 (∫ y : E2, (S2 K p₀.1 p₀.2).indicator (1 : E2 → ℝ) y)) := by
    refine tendsto_integral_of_dominated_convergence
      (bound := (Metric.closedBall (0 : E2) R).indicator (fun _ => (1 : ℝ))) ?_ ?_ ?_ ?_
    · intro n
      by_cases hn : (u n).1 ∈ SO3Set
      · simp only [hn, ↓reduceIte]
        exact aestronglyMeasurable_const.indicator (measurableSet_S2 hKcomp (u n).1 (u n).2)
      · simp only [hn, ↓reduceIte, indicator_empty]; exact aestronglyMeasurable_const
    · exact (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
    · intro n
      filter_upwards with y
      by_cases hn : (u n).1 ∈ SO3Set
      · simp only [hn, ↓reduceIte]
        by_cases hy : y ∈ S2 K (u n).1 (u n).2
        · have hyR := K2_subset_closedBall hKR hn hy.1
          simp [hy, hyR]
        · by_cases hyR : y ∈ Metric.closedBall (0 : E2) R <;> simp [hy, hyR]
      · by_cases hyR : y ∈ Metric.closedBall (0 : E2) R <;> simp [hn, hyR]
    · have hfront : volume (frontier (K2 K p₀.1)) = 0 :=
        (convex_K2 hKconv p₀.1).addHaar_frontier (μ := volume)
      have hcs : Real.cos p₀.2 ≠ 0 ∨ Real.sin p₀.2 ≠ 0 := by
        by_contra h
        push Not at h
        have h1 := Real.cos_sq_add_sin_sq p₀.2
        rw [h.1, h.2] at h1
        norm_num at h1
      have hcs' : Real.cos p₀.2 ≠ 0 ∨ -Real.sin p₀.2 ≠ 0 := by
        rcases hcs with h | h
        · exact Or.inl h
        · exact Or.inr (neg_ne_zero.2 h)
      have hl1 : volume {y : E2 | y 0 * Real.cos p₀.2 + y 1 * Real.sin p₀.2 = 0} = 0 :=
        line_null_E2 _ _ hcs
      have hl2 : volume {y : E2 | y 0 * Real.cos p₀.2 + y 1 * (-Real.sin p₀.2) = 0} = 0 :=
        line_null_E2 _ _ hcs'
      have hfront_ae : ∀ᵐ (y : E2) ∂volume, y ∉ frontier (K2 K p₀.1) := by
        rw [ae_iff]; simpa using hfront
      have hl1_ae : ∀ᵐ (y : E2) ∂volume, y 0 * Real.cos p₀.2 + y 1 * Real.sin p₀.2 ≠ 0 := by
        rw [ae_iff]; simpa using hl1
      have hl2_ae : ∀ᵐ (y : E2) ∂volume, y 0 * Real.cos p₀.2 + y 1 * (-Real.sin p₀.2) ≠ 0 := by
        rw [ae_iff]; simpa using hl2
      filter_upwards [hfront_ae, hl1_ae, hl2_ae] with y hyf hyl1 hyl2
      have hU : Tendsto (fun n => (u n).1) atTop (𝓝 p₀.1) :=
        continuous_fst.tendsto p₀ |>.comp hu_val
      have ht : Tendsto (fun n => (u n).2) atTop (𝓝 p₀.2) :=
        continuous_snd.tendsto p₀ |>.comp hu_val
      have hemb : Tendsto (fun n => embed (row (u n).1 1) (row (u n).1 2) y) atTop
          (𝓝 (embed (row p₀.1 1) (row p₀.1 2) y)) := by
        have h1 := (continuous_row 1).tendsto p₀.1 |>.comp hU
        have h2 := (continuous_row 2).tendsto p₀.1 |>.comp hU
        exact (tendsto_const_nhds.smul h1).add (tendsto_const_nhds.smul h2)
      have hlin1 : Tendsto (fun n => y 0 * Real.cos (u n).2 + y 1 * Real.sin (u n).2) atTop
          (𝓝 (y 0 * Real.cos p₀.2 + y 1 * Real.sin p₀.2)) :=
        (tendsto_const_nhds.mul (Real.continuous_cos.tendsto _ |>.comp ht)).add
          (tendsto_const_nhds.mul (Real.continuous_sin.tendsto _ |>.comp ht))
      have hlin2 : Tendsto (fun n => y 0 * Real.cos (u n).2 - y 1 * Real.sin (u n).2) atTop
          (𝓝 (y 0 * Real.cos p₀.2 - y 1 * Real.sin p₀.2)) :=
        (tendsto_const_nhds.mul (Real.continuous_cos.tendsto _ |>.comp ht)).sub
          (tendsto_const_nhds.mul (Real.continuous_sin.tendsto _ |>.comp ht))
      have hyl2' : y 0 * Real.cos p₀.2 - y 1 * Real.sin p₀.2 ≠ 0 := by
        intro h; apply hyl2; linarith
      by_cases hyS : y ∈ S2 K p₀.1 p₀.2
      · have hy_int : y ∈ interior (K2 K p₀.1) := by
          have hcl : y ∈ closure (K2 K p₀.1) := subset_closure hyS.1
          by_contra hni; exact hyf ⟨hcl, hni⟩
        have hK_int := embed_mem_interior_of_mem_interior_K2 hKconv hδ hKδ p₀.1 hy_int
        have hevK : ∀ᶠ n in atTop, y ∈ K2 K (u n).1 :=
          hemb.eventually (mem_interior_iff_mem_nhds.1 hK_int)
        have hev1 : ∀ᶠ n in atTop, 0 < y 0 * Real.cos (u n).2 + y 1 * Real.sin (u n).2 :=
          hlin1.eventually (Ioi_mem_nhds hyS.2.1)
        have hev2 : ∀ᶠ n in atTop, 0 < y 0 * Real.cos (u n).2 - y 1 * Real.sin (u n).2 :=
          hlin2.eventually (Ioi_mem_nhds hyS.2.2)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hu_mem, hevK, hev1, hev2] with n hmem hK' h1' h2'
        have hn : y ∈ S2 K (u n).1 (u n).2 := ⟨hK', h1', h2'⟩
        simp [hmem.1, hyS, hn]
      · have hnot : y ∉ K2 K p₀.1 ∨
            y 0 * Real.cos p₀.2 + y 1 * Real.sin p₀.2 < 0 ∨
            y 0 * Real.cos p₀.2 - y 1 * Real.sin p₀.2 < 0 := by
          by_contra h
          push Not at h
          have h1 : 0 < y 0 * Real.cos p₀.2 + y 1 * Real.sin p₀.2 :=
            lt_of_le_of_ne h.2.1 (Ne.symm hyl1)
          have h2 : 0 < y 0 * Real.cos p₀.2 - y 1 * Real.sin p₀.2 :=
            lt_of_le_of_ne h.2.2 (Ne.symm hyl2')
          exact hyS ⟨h.1, h1, h2⟩
        have hev_not : ∀ᶠ n in atTop, y ∉ S2 K (u n).1 (u n).2 := by
          rcases hnot with hnotK | hneg1 | hneg2
          · have hevK : ∀ᶠ n in atTop, embed (row (u n).1 1) (row (u n).1 2) y ∈ Kᶜ :=
              hemb.eventually (hKcomp.isClosed.isOpen_compl.mem_nhds hnotK)
            filter_upwards [hevK] with n hn hmem
            exact hn hmem.1
          · have hev1 : ∀ᶠ n in atTop, y 0 * Real.cos (u n).2 + y 1 * Real.sin (u n).2 < 0 :=
              hlin1.eventually (Iio_mem_nhds hneg1)
            filter_upwards [hev1] with n hn hmem
            linarith [hmem.2.1]
          · have hev2 : ∀ᶠ n in atTop, y 0 * Real.cos (u n).2 - y 1 * Real.sin (u n).2 < 0 :=
              hlin2.eventually (Iio_mem_nhds hneg2)
            filter_upwards [hev2] with n hn hmem
            linarith [hmem.2.2]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hu_mem, hev_not] with n hmem hn
        simp [hmem.1, hyS, hn]
  rw [h_eq p₀]
  refine htail.congr' ?_
  filter_upwards [hu_mem] with n hmem
  simp [hmem.1, h_eq (u n)]

lemma strictAntiOn_sec2 {K : Set E3} (hKconv : Convex ℝ K) (hKcomp : IsCompact K)
    (hKint : (interior K).Nonempty) (hKsym : ∀ x ∈ K, -x ∈ K)
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ SO3Set) :
    StrictAntiOn (fun t => (volume (S2 K U t)).toReal) (Icc 0 (Real.pi / 2)) := by
  rcases exists_ball_subset_K hKconv hKint hKsym with ⟨δ, hδ, hKδ⟩
  intro t₁ ht₁ t₂ ht₂ hlt
  have hsub : S2 K U t₂ ⊆ S2 K U t₁ := by
    intro y hy
    have h1 := hy.2.1
    have h2 := hy.2.2
    have hcos2 : 0 ≤ Real.cos t₂ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht₂.1, Real.pi_pos], ht₂.2⟩
    have hcos1_gt : Real.cos t₂ < Real.cos t₁ :=
      Real.strictAntiOn_cos ⟨ht₁.1, by linarith [ht₁.2, Real.pi_pos]⟩
        ⟨ht₂.1, by linarith [ht₂.2, Real.pi_pos]⟩ hlt
    have hcos1_pos : 0 < Real.cos t₁ := lt_of_le_of_lt hcos2 hcos1_gt
    have hsin1_lt : Real.sin t₁ < Real.sin t₂ :=
      Real.strictMonoOn_sin ⟨by linarith [ht₁.1, Real.pi_pos], ht₁.2⟩
        ⟨by linarith [ht₂.1, Real.pi_pos], ht₂.2⟩ hlt
    have hsin1_nn : 0 ≤ Real.sin t₁ :=
      Real.sin_nonneg_of_nonneg_of_le_pi ht₁.1 (by linarith [ht₁.2, Real.pi_pos])
    have hy0_pos : 0 < y 0 := by nlinarith
    have habs : |y 1| * Real.sin t₂ < y 0 * Real.cos t₂ := by
      rcases le_or_gt 0 (y 1) with h | h
      · rw [abs_of_nonneg h]; linarith
      · rw [abs_of_neg h]; linarith
    have habs1 : |y 1| * Real.sin t₁ < y 0 * Real.cos t₁ := by
      calc |y 1| * Real.sin t₁ ≤ |y 1| * Real.sin t₂ := by gcongr
        _ < y 0 * Real.cos t₂ := habs
        _ < y 0 * Real.cos t₁ := by gcongr
    refine ⟨hy.1, ?_, ?_⟩
    · rcases le_or_gt 0 (y 1) with h | h
      · linarith [mul_pos hy0_pos hcos1_pos, mul_nonneg h hsin1_nn]
      · rw [abs_of_neg h] at habs1; linarith
    · rcases le_or_gt 0 (y 1) with h | h
      · rw [abs_of_nonneg h] at habs1; linarith
      · linarith [mul_pos hy0_pos hcos1_pos, mul_nonneg (neg_nonneg.2 h.le) hsin1_nn]
  set θ := (t₁ + t₂) / 2 with hθ_def
  set y₀ : E2 := (δ / 2) • WithLp.toLp 2 ![Real.sin θ, Real.cos θ]
  set W : Set E2 := Metric.ball (0 : E2) δ ∩
    {y : E2 | 0 < y 0 * Real.cos t₁ + y 1 * Real.sin t₁} ∩
    {y : E2 | 0 < y 0 * Real.cos t₁ - y 1 * Real.sin t₁} ∩
    {y : E2 | y 0 * Real.cos t₂ - y 1 * Real.sin t₂ < 0}
  have hW_open : IsOpen W := by
    have h0 : Continuous (fun y : E2 => y 0) :=
      (continuous_apply (0 : Fin 2)).comp
        (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).continuous_of_finiteDimensional
    have h1 : Continuous (fun y : E2 => y 1) :=
      (continuous_apply (1 : Fin 2)).comp
        (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).continuous_of_finiteDimensional
    exact ((Metric.isOpen_ball.inter
      (isOpen_lt continuous_const ((h0.mul continuous_const).add (h1.mul continuous_const)))).inter
      (isOpen_lt continuous_const ((h0.mul continuous_const).sub (h1.mul continuous_const)))).inter
      (isOpen_lt ((h0.mul continuous_const).sub (h1.mul continuous_const)) continuous_const)
  have hy₀_mem : y₀ ∈ W := by
    have hnorm : ‖y₀‖ = δ / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have h1 : ‖(WithLp.toLp 2 ![Real.sin θ, Real.cos θ] : E2)‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, dotProduct, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have := Real.sin_sq_add_cos_sq θ
        nlinarith
      have h2 : ‖(WithLp.toLp 2 ![Real.sin θ, Real.cos θ] : E2)‖ = 1 := by
        nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.sin θ, Real.cos θ] : E2)]
      rw [h2, mul_one]
    have hy0_0 : y₀ 0 = (δ / 2) * Real.sin θ := by simp [y₀]
    have hy0_1 : y₀ 1 = (δ / 2) * Real.cos θ := by simp [y₀]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, hnorm]; linarith
    · simp only [mem_ofPred_eq, hy0_0, hy0_1]
      have htrig : δ / 2 * Real.sin θ * Real.cos t₁ + δ / 2 * Real.cos θ * Real.sin t₁ =
          δ / 2 * Real.sin (θ + t₁) := by rw [Real.sin_add]; ring
      rw [htrig]
      exact mul_pos (by positivity)
        (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht₁.1, hθ_def]) (by linarith [ht₂.2, hθ_def]))
    · simp only [mem_ofPred_eq, hy0_0, hy0_1]
      have htrig : δ / 2 * Real.sin θ * Real.cos t₁ - δ / 2 * Real.cos θ * Real.sin t₁ =
          δ / 2 * Real.sin (θ - t₁) := by rw [Real.sin_sub]; ring
      rw [htrig]
      exact mul_pos (by positivity)
        (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ_def])
          (by linarith [ht₁.1, ht₂.2, Real.pi_pos, hθ_def]))
    · simp only [mem_ofPred_eq, hy0_0, hy0_1]
      have htrig : δ / 2 * Real.sin θ * Real.cos t₂ - δ / 2 * Real.cos θ * Real.sin t₂ =
          -(δ / 2 * Real.sin (t₂ - θ)) := by rw [Real.sin_sub]; ring
      rw [htrig]
      have hpos : 0 < δ / 2 * Real.sin (t₂ - θ) :=
        mul_pos (by positivity)
          (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ_def])
            (by linarith [ht₁.1, ht₂.2, Real.pi_pos, hθ_def]))
      linarith
  have hW_sub : W ⊆ S2 K U t₁ \ S2 K U t₂ := by
    intro y hy
    refine ⟨⟨ball_subset_K2 hKδ hU hy.1.1.1, hy.1.1.2, hy.1.2⟩, fun hmem => ?_⟩
    have hlt' : y 0 * Real.cos t₂ - y 1 * Real.sin t₂ < 0 := hy.2
    linarith [hmem.2.2]
  have hW_pos : 0 < volume W := hW_open.measure_pos volume ⟨y₀, hy₀_mem⟩
  have hfin1 : volume (S2 K U t₁) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_K2_ne_top hKcomp hU) (measure_mono inter_subset_left)
  have hlt_meas : volume (S2 K U t₂) < volume (S2 K U t₁) := by
    have hdiff : volume (S2 K U t₁) = volume (S2 K U t₂) + volume (S2 K U t₁ \ S2 K U t₂) := by
      rw [← measure_union disjoint_sdiff_self_right
        ((measurableSet_S2 hKcomp U t₁).diff (measurableSet_S2 hKcomp U t₂)),
        union_sdiff_cancel hsub]
    rw [hdiff]
    have hpos_diff : 0 < volume (S2 K U t₁ \ S2 K U t₂) := lt_of_lt_of_le hW_pos (measure_mono hW_sub)
    have hfin2 : volume (S2 K U t₂) ≠ ⊤ := ne_top_of_le_ne_top hfin1 (measure_mono hsub)
    exact ENNReal.lt_add_right hfin2 hpos_diff.ne'
  exact ENNReal.toReal_strict_mono hfin1 hlt_meas

lemma sec2_zero {K : Set E3} (hKcomp : IsCompact K) (hKsym : ∀ x ∈ K, -x ∈ K)
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ SO3Set) :
    (volume (S2 K U 0)).toReal = (volume (K2 K U)).toReal / 2 := by
  have hS0 : S2 K U 0 = K2 K U ∩ {y : E2 | 0 < y 0} := by
    ext y; simp [S2]
  rw [hS0]
  have hneg_K2 : ∀ y : E2, y ∈ K2 K U → -y ∈ K2 K U := by
    intro y hy
    change embed (row U 1) (row U 2) (-y) ∈ K
    rw [map_neg]
    exact hKsym _ hy
  have hsym : volume (K2 K U ∩ {y : E2 | 0 < y 0}) = volume (K2 K U ∩ {y : E2 | y 0 < 0}) := by
    rw [← Measure.measure_neg volume]
    congr 1
    ext y
    simp only [Set.mem_neg, mem_inter_iff, mem_ofPred_eq, PiLp.neg_apply]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by simpa using hneg_K2 (-y) h1, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨hneg_K2 y h1, by linarith⟩
  have h0 : volume (K2 K U ∩ {y : E2 | y 0 = 0}) = 0 := by
    apply measure_mono_null inter_subset_right
    have heq : {y : E2 | y 0 = 0} = {y : E2 | y 0 * 1 + y 1 * 0 = 0} := by ext y; simp
    rw [heq]
    exact line_null_E2 1 0 (Or.inl one_ne_zero)
  have hm : MeasurableSet {y : E2 | 0 < y 0} := by
    have hcont : Continuous (fun y : E2 => y 0) :=
      (continuous_apply (0 : Fin 2)).comp
        (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).continuous_of_finiteDimensional
    exact (isOpen_lt continuous_const hcont).measurableSet
  have hsplit : volume (K2 K U ∩ {y : E2 | 0 < y 0}) + volume (K2 K U ∩ {y : E2 | y 0 < 0}) =
      volume (K2 K U) := by
    rw [← measure_inter_add_sdiff (K2 K U) hm]
    congr 1
    apply le_antisymm
    · apply measure_mono; intro y hy
      have h1 : y 0 < 0 := hy.2
      refine ⟨hy.1, fun h => ?_⟩
      have h2 : 0 < y 0 := h
      linarith
    · calc volume (K2 K U \ {y : E2 | 0 < y 0})
          ≤ volume ((K2 K U ∩ {y : E2 | y 0 < 0}) ∪ (K2 K U ∩ {y : E2 | y 0 = 0})) := by
            apply measure_mono; intro y hy
            have h2 : ¬ (0 < y 0) := hy.2
            rcases lt_or_eq_of_le (not_lt.1 h2) with h | h
            · exact Or.inl ⟨hy.1, h⟩
            · exact Or.inr ⟨hy.1, h⟩
        _ ≤ volume (K2 K U ∩ {y : E2 | y 0 < 0}) + volume (K2 K U ∩ {y : E2 | y 0 = 0}) :=
            measure_union_le _ _
        _ = volume (K2 K U ∩ {y : E2 | y 0 < 0}) := by rw [h0, add_zero]
  have hreal := toReal_add_eq hsplit (volume_K2_ne_top hKcomp hU)
  have hsymR := congrArg ENNReal.toReal hsym
  linarith

lemma sec2_pi_div_two {K : Set E3} (U : Matrix (Fin 3) (Fin 3) ℝ) :
    (volume (S2 K U (Real.pi / 2))).toReal = 0 := by
  have hempty : S2 K U (Real.pi / 2) = ∅ := by
    ext y
    simp only [S2, mem_inter_iff, mem_ofPred_eq, Real.cos_pi_div_two, Real.sin_pi_div_two,
      mul_zero, zero_add, zero_sub, mul_one, mem_empty_iff_false, iff_false, not_and]
    intro _ h1 h2
    linarith
  simp [hempty]

lemma exists_tStar {K : Set E3} (hKconv : Convex ℝ K) (hKcomp : IsCompact K)
    (hKint : (interior K).Nonempty) (hKsym : ∀ x ∈ K, -x ∈ K)
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ SO3Set) :
    ∃ t ∈ Ioo 0 (Real.pi / 2), (volume (S2 K U t)).toReal = (volume (K2 K U)).toReal / 4 := by
  have hcont : ContinuousOn (fun t => (volume (S2 K U t)).toReal) (Icc 0 (Real.pi / 2)) :=
    (continuousOn_sec2 hKconv hKcomp hKint hKsym).comp
      (f := fun t : ℝ => (U, t))
      (continuousOn_const.prodMk continuousOn_id)
      (fun t ht => ⟨hU, ht⟩)
  have hpos := volume_K2_pos hKconv hKcomp hKint hKsym hU
  have hmem : (volume (K2 K U)).toReal / 4 ∈
      Icc ((volume (S2 K U (Real.pi / 2))).toReal) ((volume (S2 K U 0)).toReal) := by
    rw [sec2_pi_div_two, sec2_zero hKcomp hKsym hU]
    exact ⟨by linarith, by linarith⟩
  rcases intermediate_value_Icc' (by positivity : (0 : ℝ) ≤ Real.pi / 2) hcont hmem with
    ⟨t, ht, hteq⟩
  dsimp only at hteq
  refine ⟨t, ⟨?_, ?_⟩, hteq⟩
  · refine lt_of_le_of_ne ht.1 ?_
    rintro rfl
    rw [sec2_zero hKcomp hKsym hU] at hteq
    linarith
  · refine lt_of_le_of_ne ht.2 ?_
    rintro rfl
    rw [sec2_pi_div_two] at hteq
    linarith

noncomputable def tStar {K : Set E3} (hKconv : Convex ℝ K) (hKcomp : IsCompact K)
    (hKint : (interior K).Nonempty) (hKsym : ∀ x ∈ K, -x ∈ K)
    (U : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := by
  classical
  exact if hU : U ∈ SO3Set then Classical.choose (exists_tStar hKconv hKcomp hKint hKsym hU) else 0

lemma tStar_mem {K : Set E3} (hKconv : Convex ℝ K) (hKcomp : IsCompact K)
    (hKint : (interior K).Nonempty) (hKsym : ∀ x ∈ K, -x ∈ K)
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ SO3Set) :
    tStar hKconv hKcomp hKint hKsym U ∈ Ioo 0 (Real.pi / 2) := by
  classical
  simp only [tStar, dif_pos hU]
  exact (Classical.choose_spec (exists_tStar hKconv hKcomp hKint hKsym hU)).1

lemma tStar_eq {K : Set E3} (hKconv : Convex ℝ K) (hKcomp : IsCompact K)
    (hKint : (interior K).Nonempty) (hKsym : ∀ x ∈ K, -x ∈ K)
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ SO3Set) :
    (volume (S2 K U (tStar hKconv hKcomp hKint hKsym U))).toReal =
      (volume (K2 K U)).toReal / 4 := by
  classical
  simp only [tStar, dif_pos hU]
  exact (Classical.choose_spec (exists_tStar hKconv hKcomp hKint hKsym hU)).2

lemma tStar_unique {K : Set E3} (hKconv : Convex ℝ K) (hKcomp : IsCompact K)
    (hKint : (interior K).Nonempty) (hKsym : ∀ x ∈ K, -x ∈ K)
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ SO3Set) {t : ℝ}
    (ht : t ∈ Icc 0 (Real.pi / 2))
    (heq : (volume (S2 K U t)).toReal = (volume (K2 K U)).toReal / 4) :
    t = tStar hKconv hKcomp hKint hKsym U := by
  have hanti := strictAntiOn_sec2 hKconv hKcomp hKint hKsym hU
  have ht0 := tStar_mem hKconv hKcomp hKint hKsym hU
  have heq0 := tStar_eq hKconv hKcomp hKint hKsym hU
  exact hanti.injOn ht ⟨ht0.1.le, ht0.2.le⟩ (heq.trans heq0.symm)

lemma continuousOn_tStar {K : Set E3} (hKconv : Convex ℝ K) (hKcomp : IsCompact K)
    (hKint : (interior K).Nonempty) (hKsym : ∀ x ∈ K, -x ∈ K) :
    ContinuousOn (tStar hKconv hKcomp hKint hKsym) SO3Set := by
  refine continuousOn_unique_root_anti (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    (continuousOn_sec2 hKconv hKcomp hKint hKsym)
    ((continuousOn_area2 hKconv hKcomp hKint hKsym).div_const 4)
    (fun U hU => strictAntiOn_sec2 hKconv hKcomp hKint hKsym hU)
    (fun U hU => let h := tStar_mem hKconv hKcomp hKint hKsym hU; ⟨h.1.le, h.2.le⟩)
    (fun U hU => tStar_eq hKconv hKcomp hKint hKsym hU)

/-! ## Equivariance of `tStar` and 2D normals `w1, w2` -/

noncomputable def w1 (U : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) : E3 :=
  Real.cos t • row U 1 + Real.sin t • row U 2

noncomputable def w2 (U : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) : E3 :=
  Real.cos t • row U 1 - Real.sin t • row U 2

lemma w1_w2_orth {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ SO3Set) (t : ℝ) :
    ‖w1 U t‖ = 1 ∧ ‖w2 U t‖ = 1 ∧
    inner ℝ (row U 0) (w1 U t) = 0 ∧ inner ℝ (row U 0) (w2 U t) = 0 := by
  have h11 : ‖row U 1‖ = 1 := norm_row U hU 1
  have h22 : ‖row U 2‖ = 1 := norm_row U hU 2
  have h12 : inner ℝ (row U 1) (row U 2) = 0 := by simpa using inner_row_eq U hU 1 2
  have h21 : inner ℝ (row U 2) (row U 1) = 0 := by simpa using inner_row_eq U hU 2 1
  have h01 : inner ℝ (row U 0) (row U 1) = 0 := by simpa using inner_row_eq U hU 0 1
  have h02 : inner ℝ (row U 0) (row U 2) = 0 := by simpa using inner_row_eq U hU 0 2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsq : ‖w1 U t‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [w1, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, h11, h22, h12, h21, conj_trivial]
      have := Real.cos_sq_add_sin_sq t
      nlinarith
    nlinarith [norm_nonneg (w1 U t)]
  · have hsq : ‖w2 U t‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [w2, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, h11, h22, h12, h21, conj_trivial]
      have := Real.cos_sq_add_sin_sq t
      nlinarith
    nlinarith [norm_nonneg (w2 U t)]
  · simp [w1, inner_add_right, inner_smul_right, h01, h02]
  · simp [w2, inner_sub_right, inner_smul_right, h01, h02]

lemma embed_image_K2 {K : Set E3} {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ SO3Set) :
    embed (row U 1) (row U 2) '' K2 K U = K ∩ {x : E3 | inner ℝ (row U 0) x = 0} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨hy, ?_⟩
    have hmem : embed (row U 1) (row U 2) y ∈ Set.range (embed (row U 1) (row U 2)) := ⟨y, rfl⟩
    rwa [range_embed_eq_plane U hU] at hmem
  · rintro ⟨hxK, hxP⟩
    rw [← range_embed_eq_plane U hU] at hxP
    rcases hxP with ⟨y, rfl⟩
    exact ⟨y, hxK, rfl⟩

lemma embed_image_S2 {K : Set E3} {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ SO3Set) (t : ℝ) :
    embed (row U 1) (row U 2) '' S2 K U t =
      K ∩ {x : E3 | inner ℝ (row U 0) x = 0 ∧ 0 < inner ℝ (w1 U t) x ∧
        0 < inner ℝ (w2 U t) x} := by
  have h11 : inner ℝ (row U 1) (row U 1) = 1 := by simpa using inner_row_eq U hU 1 1
  have h22 : inner ℝ (row U 2) (row U 2) = 1 := by simpa using inner_row_eq U hU 2 2
  have h12 : inner ℝ (row U 1) (row U 2) = 0 := by simpa using inner_row_eq U hU 1 2
  have h21 : inner ℝ (row U 2) (row U 1) = 0 := by simpa using inner_row_eq U hU 2 1
  have hw1 : ∀ y : E2, inner ℝ (w1 U t) (embed (row U 1) (row U 2) y) =
      y 0 * Real.cos t + y 1 * Real.sin t := by
    intro y
    simp only [w1, embed, LinearMap.coe_mk, AddHom.coe_mk, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, h11, h22, h12, h21, conj_trivial]
    ring
  have hw2 : ∀ y : E2, inner ℝ (w2 U t) (embed (row U 1) (row U 2) y) =
      y 0 * Real.cos t - y 1 * Real.sin t := by
    intro y
    simp only [w2, embed, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_left, inner_add_right,
      inner_smul_left, inner_smul_right, h11, h22, h12, h21, conj_trivial]
    ring
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hxP : inner ℝ (row U 0) (embed (row U 1) (row U 2) y) = 0 := by
      have hmem : embed (row U 1) (row U 2) y ∈ Set.range (embed (row U 1) (row U 2)) := ⟨y, rfl⟩
      rwa [range_embed_eq_plane U hU] at hmem
    refine ⟨hy.1, hxP, ?_, ?_⟩
    · rw [hw1]; exact hy.2.1
    · rw [hw2]; exact hy.2.2
  · rintro ⟨hxK, hxP, h1, h2⟩
    have hxR : x ∈ Set.range (embed (row U 1) (row U 2)) := by
      rw [range_embed_eq_plane U hU]; exact hxP
    rcases hxR with ⟨y, rfl⟩
    refine ⟨y, ⟨hxK, ?_, ?_⟩, rfl⟩
    · rw [← hw1]; exact h1
    · rw [← hw2]; exact h2

lemma tStar_g1 {K : Set E3} (hKconv : Convex ℝ K) (hKcomp : IsCompact K)
    (hKint : (interior K).Nonempty) (hKsym : ∀ x ∈ K, -x ∈ K)
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ SO3Set) :
    tStar hKconv hKcomp hKint hKsym (Matrix.of ![-U 0, U 1, -U 2]) =
      tStar hKconv hKcomp hKint hKsym U := by
  set U' := Matrix.of ![-U 0, U 1, -U 2]
  have hU' : U' ∈ SO3Set := g1_mem U hU
  set t := tStar hKconv hKcomp hKint hKsym U
  have ht := tStar_mem hKconv hKcomp hKint hKsym hU
  symm
  refine tStar_unique hKconv hKcomp hKint hKsym hU' ⟨ht.1.le, ht.2.le⟩ ?_
  have hr := row_g1 U
  have hr0 : row U' 0 = -row U 0 := hr.1
  have hplane : K ∩ {x : E3 | inner ℝ (row U' 0) x = 0} =
      K ∩ {x : E3 | inner ℝ (row U 0) x = 0} := by
    ext x; simp [hr0, inner_neg_left]
  have hw1' : w1 U' t = w2 U t := by
    simp [U', w1, w2, hr.2.1, hr.2.2, smul_neg, sub_eq_add_neg]
  have hw2' : w2 U' t = w1 U t := by
    simp [U', w1, w2, hr.2.1, hr.2.2, smul_neg, sub_neg_eq_add]
  have hS : K ∩ {x : E3 | inner ℝ (row U' 0) x = 0 ∧ 0 < inner ℝ (w1 U' t) x ∧
      0 < inner ℝ (w2 U' t) x} =
      K ∩ {x : E3 | inner ℝ (row U 0) x = 0 ∧ 0 < inner ℝ (w1 U t) x ∧
        0 < inner ℝ (w2 U t) x} := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, hr0, inner_neg_left, neg_eq_zero, hw1', hw2']
    tauto
  rcases hausdorffMeasure_E2_eq_smul_volume with ⟨c, hc0, hcT, hc⟩
  have hiso := isometry_embed (norm_row U hU 1) (norm_row U hU 2)
    (by simpa using inner_row_eq U hU 1 2)
  have hiso' := isometry_embed (norm_row U' hU' 1) (norm_row U' hU' 2)
    (by simpa using inner_row_eq U' hU' 1 2)
  have hK_eq : volume (K2 K U') = volume (K2 K U) := by
    have h1 : c * volume (K2 K U') = c * volume (K2 K U) := by
      calc c * volume (K2 K U')
          = μH[2] (K2 K U') := by rw [hc]; rfl
        _ = μH[2] (embed (row U' 1) (row U' 2) '' K2 K U') :=
            (hiso'.hausdorffMeasure_image (Or.inl (by norm_num)) _).symm
        _ = μH[2] (K ∩ {x : E3 | inner ℝ (row U' 0) x = 0}) := by rw [embed_image_K2 hU']
        _ = μH[2] (K ∩ {x : E3 | inner ℝ (row U 0) x = 0}) := by rw [hplane]
        _ = μH[2] (embed (row U 1) (row U 2) '' K2 K U) := by rw [embed_image_K2 hU]
        _ = μH[2] (K2 K U) := hiso.hausdorffMeasure_image (Or.inl (by norm_num)) _
        _ = c * volume (K2 K U) := by rw [hc]; rfl
    exact (ENNReal.mul_right_inj hc0 hcT).1 h1
  have hS_eq : volume (S2 K U' t) = volume (S2 K U t) := by
    have h1 : c * volume (S2 K U' t) = c * volume (S2 K U t) := by
      calc c * volume (S2 K U' t)
          = μH[2] (S2 K U' t) := by rw [hc]; rfl
        _ = μH[2] (embed (row U' 1) (row U' 2) '' S2 K U' t) :=
            (hiso'.hausdorffMeasure_image (Or.inl (by norm_num)) _).symm
        _ = μH[2] (K ∩ {x : E3 | inner ℝ (row U' 0) x = 0 ∧ 0 < inner ℝ (w1 U' t) x ∧
              0 < inner ℝ (w2 U' t) x}) := by rw [embed_image_S2 hU' t]
        _ = μH[2] (K ∩ {x : E3 | inner ℝ (row U 0) x = 0 ∧ 0 < inner ℝ (w1 U t) x ∧
              0 < inner ℝ (w2 U t) x}) := by rw [hS]
        _ = μH[2] (embed (row U 1) (row U 2) '' S2 K U t) := by rw [embed_image_S2 hU t]
        _ = μH[2] (S2 K U t) := hiso.hausdorffMeasure_image (Or.inl (by norm_num)) _
        _ = c * volume (S2 K U t) := by rw [hc]; rfl
    exact (ENNReal.mul_right_inj hc0 hcT).1 h1
  rw [hS_eq, hK_eq]
  exact tStar_eq hKconv hKcomp hKint hKsym hU

lemma tStar_g2 {K : Set E3} (hKconv : Convex ℝ K) (hKcomp : IsCompact K)
    (hKint : (interior K).Nonempty) (hKsym : ∀ x ∈ K, -x ∈ K)
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ SO3Set) :
    tStar hKconv hKcomp hKint hKsym (Matrix.of ![U 0, U 2, -U 1]) =
      Real.pi / 2 - tStar hKconv hKcomp hKint hKsym U := by
  set U' := Matrix.of ![U 0, U 2, -U 1]
  have hU' : U' ∈ SO3Set := g2_mem U hU
  set t := tStar hKconv hKcomp hKint hKsym U
  have ht := tStar_mem hKconv hKcomp hKint hKsym hU
  symm
  refine tStar_unique hKconv hKcomp hKint hKsym hU' ⟨by linarith [ht.2], by linarith [ht.1]⟩ ?_
  have hr := row_g2 U
  have hr0 : row U' 0 = row U 0 := hr.1
  have hplane : K ∩ {x : E3 | inner ℝ (row U' 0) x = 0} =
      K ∩ {x : E3 | inner ℝ (row U 0) x = 0} := by
    simp [hr0]
  have hw1' : w1 U' (Real.pi / 2 - t) = -w2 U t := by
    simp only [U', w1, w2, hr.2.1, hr.2.2, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
      smul_neg, neg_sub]
    abel
  have hw2' : w2 U' (Real.pi / 2 - t) = w1 U t := by
    simp only [U', w1, w2, hr.2.1, hr.2.2, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
      smul_neg, sub_neg_eq_add]
    abel
  rcases hausdorffMeasure_E2_eq_smul_volume with ⟨c, hc0, hcT, hc⟩
  have hiso := isometry_embed (norm_row U hU 1) (norm_row U hU 2)
    (by simpa using inner_row_eq U hU 1 2)
  have hiso' := isometry_embed (norm_row U' hU' 1) (norm_row U' hU' 2)
    (by simpa using inner_row_eq U' hU' 1 2)
  set P : Set E3 := K ∩ {x : E3 | inner ℝ (row U 0) x = 0} with hP_def
  have hP_sym : ∀ x ∈ P, -x ∈ P := by
    rintro x ⟨hxK, hx0⟩
    have hx0' : inner ℝ (row U 0) x = 0 := hx0
    exact ⟨hKsym x hxK, by simp [inner_neg_right, hx0']⟩
  have hP_fin : μH[2] P ≠ ⊤ := by
    have h1 : μH[2] P = c * volume (K2 K U) := by
      rw [hP_def, ← embed_image_K2 hU, hiso.hausdorffMeasure_image (Or.inl (by norm_num)), hc]; rfl
    rw [h1]
    exact ENNReal.mul_ne_top hcT (volume_K2_ne_top hKcomp hU)
  have hw1_0 : inner ℝ (w1 U t) (row U 0) = 0 := by
    rw [real_inner_comm]; exact (w1_w2_orth hU t).2.2.1
  have hw2_0 : inner ℝ (w2 U t) (row U 0) = 0 := by
    rw [real_inner_comm]; exact (w1_w2_orth hU t).2.2.2
  have hlin1 : LinearIndependent ℝ ![row U 0, w1 U t] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : g 0 = 0 := by
      have := congrArg (inner ℝ (row U 0)) hg
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, inner_add_right, inner_smul_right, inner_zero_right,
        real_inner_self_eq_norm_sq, norm_row U hU 0, (w1_w2_orth hU t).2.2.1] at this
      linarith
    have h1 : g 1 = 0 := by
      have := congrArg (inner ℝ (w1 U t)) hg
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, inner_add_right, inner_smul_right, inner_zero_right,
        real_inner_self_eq_norm_sq, (w1_w2_orth hU t).1, hw1_0] at this
      linarith
    intro i; fin_cases i <;> assumption
  have hlin2 : LinearIndependent ℝ ![row U 0, w2 U t] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : g 0 = 0 := by
      have := congrArg (inner ℝ (row U 0)) hg
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, inner_add_right, inner_smul_right, inner_zero_right,
        real_inner_self_eq_norm_sq, norm_row U hU 0, (w1_w2_orth hU t).2.2.2] at this
      linarith
    have h1 : g 1 = 0 := by
      have := congrArg (inner ℝ (w2 U t)) hg
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, inner_add_right, inner_smul_right, inner_zero_right,
        real_inner_self_eq_norm_sq, (w1_w2_orth hU t).2.1, hw2_0] at this
      linarith
    intro i; fin_cases i <;> assumption
  have hnull1 : μH[2] (P ∩ {x : E3 | inner ℝ (w1 U t) x = 0}) = 0 :=
    line_null (row U 0) (w1 U t) hlin1 K
  have hnull2 : μH[2] (P ∩ {x : E3 | inner ℝ (w2 U t) x = 0}) = 0 :=
    line_null (row U 0) (w2 U t) hlin2 K
  have hhalf1 : (μH[2] (P ∩ {x : E3 | 0 < inner ℝ (w1 U t) x})).toReal = (μH[2] P).toReal / 2 := by
    have hsp := split_meas (μH[2]) P (w1 U t) hnull1
    have hsym : μH[2] (P ∩ {x : E3 | 0 < inner ℝ (w1 U t) x}) =
        μH[2] (P ∩ {x : E3 | inner ℝ (w1 U t) x < 0}) := by
      rw [← haus_neg]
      congr 1
      ext x
      simp only [Set.mem_neg, mem_inter_iff, mem_ofPred_eq, inner_neg_right]
      exact ⟨fun ⟨h1, h2⟩ => ⟨by simpa using hP_sym _ h1, by linarith⟩,
        fun ⟨h1, h2⟩ => ⟨hP_sym _ h1, by linarith⟩⟩
    have hr1 := toReal_add_eq hsp hP_fin
    have hr2 := congrArg ENNReal.toReal hsym
    linarith
  have hsplit2 : μH[2] ((P ∩ {x : E3 | 0 < inner ℝ (w1 U t) x}) ∩ {x : E3 | 0 < inner ℝ (w2 U t) x}) +
      μH[2] ((P ∩ {x : E3 | 0 < inner ℝ (w1 U t) x}) ∩ {x : E3 | inner ℝ (w2 U t) x < 0}) =
      μH[2] (P ∩ {x : E3 | 0 < inner ℝ (w1 U t) x}) :=
    split_meas (μH[2]) _ (w2 U t)
      (measure_mono_null (inter_subset_inter_left _ inter_subset_left) hnull2)
  have hfin_half : μH[2] (P ∩ {x : E3 | 0 < inner ℝ (w1 U t) x}) ≠ ⊤ :=
    ne_top_of_le_ne_top hP_fin (measure_mono inter_subset_left)
  have hsum_real := toReal_add_eq hsplit2 hfin_half
  have hQ1 : (P ∩ {x : E3 | 0 < inner ℝ (w1 U t) x}) ∩ {x : E3 | 0 < inner ℝ (w2 U t) x} =
      embed (row U 1) (row U 2) '' S2 K U t := by
    rw [embed_image_S2 hU t]
    ext x; simp only [P, mem_inter_iff, mem_ofPred_eq]; tauto
  have hQ2 : (P ∩ {x : E3 | 0 < inner ℝ (w1 U t) x}) ∩ {x : E3 | inner ℝ (w2 U t) x < 0} =
      embed (row U' 1) (row U' 2) '' S2 K U' (Real.pi / 2 - t) := by
    rw [embed_image_S2 hU' (Real.pi / 2 - t)]
    ext x
    simp only [P, hr0, hw1', hw2', mem_inter_iff, mem_ofPred_eq, inner_neg_left]
    constructor
    · rintro ⟨⟨⟨hK, h0⟩, h1⟩, h2⟩; exact ⟨hK, h0, by linarith, h1⟩
    · rintro ⟨hK, h0, h2, h1⟩; exact ⟨⟨⟨hK, h0⟩, h1⟩, by linarith⟩
  rw [hQ1, hQ2, hiso.hausdorffMeasure_image (Or.inl (by norm_num)),
    hiso'.hausdorffMeasure_image (Or.inl (by norm_num)), hhalf1] at hsum_real
  have hμP : (μH[2] P).toReal = c.toReal * (volume (K2 K U)).toReal := by
    have h1 : μH[2] P = c * volume (K2 K U) := by
      rw [hP_def, ← embed_image_K2 hU, hiso.hausdorffMeasure_image (Or.inl (by norm_num)), hc]; rfl
    rw [h1, ENNReal.toReal_mul]
  have hμP' : (μH[2] P).toReal = c.toReal * (volume (K2 K U')).toReal := by
    have h1 : μH[2] P = c * volume (K2 K U') := by
      rw [← hplane, ← embed_image_K2 hU',
        hiso'.hausdorffMeasure_image (Or.inl (by norm_num)), hc]; rfl
    rw [h1, ENNReal.toReal_mul]
  have hμS1 : (μH[2] (S2 K U t)).toReal = c.toReal * (volume (S2 K U t)).toReal := by
    rw [hc]; exact ENNReal.toReal_mul
  have hμS2 : (μH[2] (S2 K U' (Real.pi / 2 - t))).toReal =
      c.toReal * (volume (S2 K U' (Real.pi / 2 - t))).toReal := by
    rw [hc]; exact ENNReal.toReal_mul
  rw [hμS1, hμS2, tStar_eq hKconv hKcomp hKint hKsym hU] at hsum_real
  have hc_pos : 0 < c.toReal := ENNReal.toReal_pos hc0 hcT
  have hK_eq : (volume (K2 K U')).toReal = (volume (K2 K U)).toReal := by
    nlinarith
  rw [hμP] at hsum_real
  nlinarith

/-! ## Step 2: 3D tilting angle `alphaStar` -/

noncomputable def nVec (u w : E3) (α : ℝ) : E3 :=
  Real.cos α • w + Real.sin α • u

def H3set (K : Set E3) (u w : E3) (α : ℝ) : Set E3 :=
  K ∩ {x : E3 | 0 < inner ℝ u x ∧ 0 < inner ℝ (nVec u w α) x}

lemma norm_nVec {u w : E3} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (huw : inner ℝ u w = 0) (α : ℝ) :
    ‖nVec u w α‖ = 1 := by
  have hwu : inner ℝ w u = 0 := by rw [real_inner_comm, huw]
  have hsq : ‖nVec u w α‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [nVec, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, hu, hw, huw, hwu, conj_trivial]
    have := Real.cos_sq_add_sin_sq α
    nlinarith
  nlinarith [norm_nonneg (nVec u w α)]

lemma measurableSet_H3set {K : Set E3} (hKcomp : IsCompact K) (u w : E3) (α : ℝ) :
    MeasurableSet (H3set K u w α) := by
  have ho1 : IsOpen {x : E3 | 0 < inner ℝ u x} :=
    isOpen_lt continuous_const (continuous_const.inner continuous_id)
  have ho2 : IsOpen {x : E3 | 0 < inner ℝ (nVec u w α) x} :=
    isOpen_lt continuous_const (continuous_const.inner continuous_id)
  exact hKcomp.isClosed.measurableSet.inter (ho1.inter ho2).measurableSet

lemma continuousOn_vol3 {K : Set E3} (hKcomp : IsCompact K) :
    ContinuousOn (fun q : (E3 × E3) × ℝ => (volume (H3set K q.1.1 q.1.2 q.2)).toReal)
      (Orth2Set ×ˢ Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
  intro q₀ hq₀
  rw [ContinuousWithinAt, tendsto_iff_seq_tendsto]
  intro u hu
  have h_eq : ∀ q : (E3 × E3) × ℝ,
      (volume (H3set K q.1.1 q.1.2 q.2)).toReal =
      ∫ x : E3, (H3set K q.1.1 q.1.2 q.2).indicator (1 : E3 → ℝ) x := by
    intro q
    rw [integral_indicator_one (measurableSet_H3set hKcomp q.1.1 q.1.2 q.2)]
    rfl
  have hu_val : Tendsto u atTop (𝓝 q₀) := tendsto_nhds_of_tendsto_nhdsWithin hu
  change Tendsto (fun n => (volume (H3set K (u n).1.1 (u n).1.2 (u n).2)).toReal) atTop _
  simp_rw [h_eq]
  refine tendsto_integral_of_dominated_convergence
    (bound := K.indicator (fun _ => (1 : ℝ))) ?_ ?_ ?_ ?_
  · intro n
    exact aestronglyMeasurable_const.indicator
      (measurableSet_H3set hKcomp (u n).1.1 (u n).1.2 (u n).2)
  · exact (integrableOn_const hKcomp.measure_lt_top.ne).integrable_indicator
      hKcomp.isClosed.measurableSet
  · intro n
    filter_upwards with x
    by_cases hx : x ∈ H3set K (u n).1.1 (u n).1.2 (u n).2
    · simp [hx, hx.1]
    · by_cases hxK : x ∈ K <;> simp [hx, hxK]
  · have hu0_ne : q₀.1.1 ≠ 0 := by
      intro h; have := hq₀.1.1; simp [h] at this
    have hn0_ne : nVec q₀.1.1 q₀.1.2 q₀.2 ≠ 0 := by
      intro h
      have := norm_nVec hq₀.1.1 hq₀.1.2.1 hq₀.1.2.2 q₀.2
      simp [h] at this
    have hp1 : volume {x : E3 | inner ℝ q₀.1.1 x = 0} = 0 := by
      have := plane_null q₀.1.1 hu0_ne univ
      simpa using this
    have hp2 : volume {x : E3 | inner ℝ (nVec q₀.1.1 q₀.1.2 q₀.2) x = 0} = 0 := by
      have := plane_null (nVec q₀.1.1 q₀.1.2 q₀.2) hn0_ne univ
      simpa using this
    have hp1_ae : ∀ᵐ (x : E3) ∂volume, inner ℝ q₀.1.1 x ≠ 0 := by
      rw [ae_iff]; simpa using hp1
    have hp2_ae : ∀ᵐ (x : E3) ∂volume, inner ℝ (nVec q₀.1.1 q₀.1.2 q₀.2) x ≠ 0 := by
      rw [ae_iff]; simpa using hp2
    filter_upwards [hp1_ae, hp2_ae] with x hx1 hx2
    have hu1 : Tendsto (fun n => (u n).1.1) atTop (𝓝 q₀.1.1) :=
      (continuous_fst.comp continuous_fst).tendsto q₀ |>.comp hu_val
    have hu2 : Tendsto (fun n => (u n).1.2) atTop (𝓝 q₀.1.2) :=
      (continuous_snd.comp continuous_fst).tendsto q₀ |>.comp hu_val
    have hα : Tendsto (fun n => (u n).2) atTop (𝓝 q₀.2) :=
      continuous_snd.tendsto q₀ |>.comp hu_val
    have hn : Tendsto (fun n => nVec (u n).1.1 (u n).1.2 (u n).2) atTop
        (𝓝 (nVec q₀.1.1 q₀.1.2 q₀.2)) :=
      ((Real.continuous_cos.tendsto _ |>.comp hα).smul hu2).add
        ((Real.continuous_sin.tendsto _ |>.comp hα).smul hu1)
    have hi1 : Tendsto (fun n => inner ℝ (u n).1.1 x) atTop (𝓝 (inner ℝ q₀.1.1 x)) :=
      hu1.inner tendsto_const_nhds
    have hi2 : Tendsto (fun n => inner ℝ (nVec (u n).1.1 (u n).1.2 (u n).2) x) atTop
        (𝓝 (inner ℝ (nVec q₀.1.1 q₀.1.2 q₀.2) x)) :=
      hn.inner tendsto_const_nhds
    by_cases hxH : x ∈ H3set K q₀.1.1 q₀.1.2 q₀.2
    · have hev1 : ∀ᶠ n in atTop, 0 < inner ℝ (u n).1.1 x :=
        hi1.eventually (Ioi_mem_nhds hxH.2.1)
      have hev2 : ∀ᶠ n in atTop, 0 < inner ℝ (nVec (u n).1.1 (u n).1.2 (u n).2) x :=
        hi2.eventually (Ioi_mem_nhds hxH.2.2)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev1, hev2] with n h1' h2'
      have hn' : x ∈ H3set K (u n).1.1 (u n).1.2 (u n).2 := ⟨hxH.1, h1', h2'⟩
      simp [hxH, hn']
    · have hnot : x ∉ K ∨ inner ℝ q₀.1.1 x < 0 ∨
          inner ℝ (nVec q₀.1.1 q₀.1.2 q₀.2) x < 0 := by
        by_contra h
        push Not at h
        have h1 : 0 < inner ℝ q₀.1.1 x := lt_of_le_of_ne h.2.1 (Ne.symm hx1)
        have h2 : 0 < inner ℝ (nVec q₀.1.1 q₀.1.2 q₀.2) x :=
          lt_of_le_of_ne h.2.2 (Ne.symm hx2)
        exact hxH ⟨h.1, h1, h2⟩
      have hev_not : ∀ᶠ n in atTop, x ∉ H3set K (u n).1.1 (u n).1.2 (u n).2 := by
        rcases hnot with hnotK | hneg1 | hneg2
        · exact Eventually.of_forall fun n hmem => hnotK hmem.1
        · filter_upwards [hi1.eventually (Iio_mem_nhds hneg1)] with n hn hmem
          linarith [hmem.2.1]
        · filter_upwards [hi2.eventually (Iio_mem_nhds hneg2)] with n hn hmem
          linarith [hmem.2.2]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev_not] with n hn
      simp [hxH, hn]

lemma strictMonoOn_vol3 {K : Set E3} (hKconv : Convex ℝ K) (hKcomp : IsCompact K)
    (hKint : (interior K).Nonempty) (hKsym : ∀ x ∈ K, -x ∈ K)
    {p : E3 × E3} (hp : p ∈ Orth2Set) :
    StrictMonoOn (fun α => (volume (H3set K p.1 p.2 α)).toReal)
      (Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
  rcases exists_ball_subset_K hKconv hKint hKsym with ⟨δ, hδ, hKδ⟩
  have hp21 : inner ℝ p.2 p.1 = 0 := by rw [real_inner_comm, hp.2.2]
  intro α₁ hα₁ α₂ hα₂ hlt
  have hsub : H3set K p.1 p.2 α₁ ⊆ H3set K p.1 p.2 α₂ := by
    intro x hx
    refine ⟨hx.1, hx.2.1, ?_⟩
    by_cases hleft : α₁ = -(Real.pi / 2)
    · exfalso
      have h2 := hx.2.2
      rw [hleft] at h2
      simp only [nVec, Real.cos_neg, Real.cos_pi_div_two, zero_smul, Real.sin_neg,
        Real.sin_pi_div_two, zero_add, neg_smul, one_smul, inner_neg_left] at h2
      linarith [hx.2.1]
    · have hα₁_gt : -(Real.pi / 2) < α₁ := lt_of_le_of_ne hα₁.1 (Ne.symm hleft)
      have hcos1 : 0 < Real.cos α₁ := Real.cos_pos_of_mem_Ioo ⟨hα₁_gt, by linarith [hα₂.2]⟩
      have hcos2 : 0 ≤ Real.cos α₂ := Real.cos_nonneg_of_mem_Icc hα₂
      have hsin_diff : 0 < Real.sin (α₂ - α₁) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hα₂.2])
      have hid : Real.cos α₁ * inner ℝ (nVec p.1 p.2 α₂) x =
          Real.cos α₂ * inner ℝ (nVec p.1 p.2 α₁) x +
            Real.sin (α₂ - α₁) * inner ℝ p.1 x := by
        simp only [nVec, inner_add_left, inner_smul_left, conj_trivial]
        rw [Real.sin_sub]
        ring
      have hpos : 0 < Real.cos α₁ * inner ℝ (nVec p.1 p.2 α₂) x := by
        rw [hid]
        have h1 : 0 ≤ Real.cos α₂ * inner ℝ (nVec p.1 p.2 α₁) x :=
          mul_nonneg hcos2 hx.2.2.le
        have h2 : 0 < Real.sin (α₂ - α₁) * inner ℝ p.1 x :=
          mul_pos hsin_diff hx.2.1
        linarith
      exact (mul_pos_iff_of_pos_left hcos1).1 hpos
  set θ := (α₁ + α₂) / 2 with hθ_def
  set x₀ : E3 := (δ / 2) • (Real.cos θ • p.1 - Real.sin θ • p.2)
  set W : Set E3 := Metric.ball (0 : E3) δ ∩
    {x : E3 | 0 < inner ℝ p.1 x} ∩
    {x : E3 | 0 < inner ℝ (nVec p.1 p.2 α₂) x} ∩
    {x : E3 | inner ℝ (nVec p.1 p.2 α₁) x < 0}
  have hW_open : IsOpen W :=
    ((Metric.isOpen_ball.inter (isOpen_lt continuous_const (continuous_const.inner continuous_id))).inter
      (isOpen_lt continuous_const (continuous_const.inner continuous_id))).inter
      (isOpen_lt (continuous_const.inner continuous_id) continuous_const)
  have hx₀_mem : x₀ ∈ W := by
    have hnorm : ‖x₀‖ = δ / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hsq : ‖Real.cos θ • p.1 - Real.sin θ • p.2‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          real_inner_self_eq_norm_sq, hp.1, hp.2.1, hp.2.2, hp21, conj_trivial]
        have := Real.cos_sq_add_sin_sq θ
        nlinarith
      have h1 : ‖Real.cos θ • p.1 - Real.sin θ • p.2‖ = 1 := by
        nlinarith [norm_nonneg (Real.cos θ • p.1 - Real.sin θ • p.2)]
      rw [h1, mul_one]
    have hi_u : inner ℝ p.1 x₀ = (δ / 2) * Real.cos θ := by
      simp only [x₀, inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, hp.1, hp.2.2]
      ring
    have hi_n : ∀ α : ℝ, inner ℝ (nVec p.1 p.2 α) x₀ = (δ / 2) * Real.sin (α - θ) := by
      intro α
      simp only [x₀, nVec, inner_smul_right, inner_sub_right, inner_add_left, inner_smul_left,
        real_inner_self_eq_norm_sq, hp.1, hp.2.1, hp.2.2, hp21, conj_trivial]
      rw [Real.sin_sub]
      ring
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, hnorm]; linarith
    · simp only [mem_ofPred_eq, hi_u]
      exact mul_pos (by positivity)
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [hα₁.1, hθ_def], by linarith [hα₂.2, hθ_def]⟩)
    · simp only [mem_ofPred_eq, hi_n]
      exact mul_pos (by positivity)
        (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ_def])
          (by linarith [hα₁.1, hα₂.2, Real.pi_pos, hθ_def]))
    · simp only [mem_ofPred_eq, hi_n]
      have hneg : Real.sin (α₁ - θ) = -Real.sin (θ - α₁) := by
        rw [← Real.sin_neg]; congr 1; ring
      rw [hneg]
      have hpos : 0 < δ / 2 * Real.sin (θ - α₁) :=
        mul_pos (by positivity)
          (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ_def])
            (by linarith [hα₁.1, hα₂.2, Real.pi_pos, hθ_def]))
      linarith
  have hW_sub : W ⊆ H3set K p.1 p.2 α₂ \ H3set K p.1 p.2 α₁ := by
    intro x hx
    refine ⟨⟨hKδ hx.1.1.1, hx.1.1.2, hx.1.2⟩, fun hmem => ?_⟩
    have hlt' : inner ℝ (nVec p.1 p.2 α₁) x < 0 := hx.2
    linarith [hmem.2.2]
  have hW_pos : 0 < volume W := hW_open.measure_pos volume ⟨x₀, hx₀_mem⟩
  have hfin2 : volume (H3set K p.1 p.2 α₂) ≠ ⊤ :=
    ne_top_of_le_ne_top hKcomp.measure_lt_top.ne (measure_mono inter_subset_left)
  have hlt_meas : volume (H3set K p.1 p.2 α₁) < volume (H3set K p.1 p.2 α₂) := by
    have hdiff : volume (H3set K p.1 p.2 α₂) =
        volume (H3set K p.1 p.2 α₁) + volume (H3set K p.1 p.2 α₂ \ H3set K p.1 p.2 α₁) := by
      rw [← measure_union disjoint_sdiff_self_right
        ((measurableSet_H3set hKcomp p.1 p.2 α₂).diff (measurableSet_H3set hKcomp p.1 p.2 α₁)),
        union_sdiff_cancel hsub]
    rw [hdiff]
    have hpos_diff : 0 < volume (H3set K p.1 p.2 α₂ \ H3set K p.1 p.2 α₁) :=
      lt_of_lt_of_le hW_pos (measure_mono hW_sub)
    have hfin1 : volume (H3set K p.1 p.2 α₁) ≠ ⊤ := ne_top_of_le_ne_top hfin2 (measure_mono hsub)
    exact ENNReal.lt_add_right hfin1 hpos_diff.ne'
  exact ENNReal.toReal_strict_mono hfin2 hlt_meas

lemma vol3_neg_pi_div_two {K : Set E3} (u w : E3) :
    (volume (H3set K u w (-(Real.pi / 2)))).toReal = 0 := by
  have hempty : H3set K u w (-(Real.pi / 2)) = ∅ := by
    ext x
    simp only [H3set, nVec, Real.cos_neg, Real.cos_pi_div_two, zero_smul, Real.sin_neg,
      Real.sin_pi_div_two, zero_add, neg_smul, one_smul, inner_neg_left, mem_inter_iff,
      mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro _ h1 h2
    linarith
  simp [hempty]

lemma vol_half_K {K : Set E3} (hKcomp : IsCompact K) (hKsym : ∀ x ∈ K, -x ∈ K)
    {u : E3} (hu : u ≠ 0) :
    (volume (K ∩ {x : E3 | 0 < inner ℝ u x})).toReal = (volume K).toReal / 2 := by
  have hsp := split_meas volume K u (plane_null u hu K)
  have hsym : volume (K ∩ {x : E3 | 0 < inner ℝ u x}) =
      volume (K ∩ {x : E3 | inner ℝ u x < 0}) := by
    rw [← vol_neg]
    congr 1
    ext x
    simp only [Set.mem_neg, mem_inter_iff, mem_ofPred_eq, inner_neg_right]
    exact ⟨fun ⟨h1, h2⟩ => ⟨by simpa using hKsym _ h1, by linarith⟩,
      fun ⟨h1, h2⟩ => ⟨hKsym _ h1, by linarith⟩⟩
  have hr1 := toReal_add_eq hsp hKcomp.measure_lt_top.ne
  have hr2 := congrArg ENNReal.toReal hsym
  linarith

lemma vol3_pi_div_two {K : Set E3} (hKcomp : IsCompact K) (hKsym : ∀ x ∈ K, -x ∈ K)
    {u w : E3} (hu : u ≠ 0) :
    (volume (H3set K u w (Real.pi / 2))).toReal = (volume K).toReal / 2 := by
  have heq : H3set K u w (Real.pi / 2) = K ∩ {x : E3 | 0 < inner ℝ u x} := by
    ext x
    simp [H3set, nVec, Real.cos_pi_div_two, Real.sin_pi_div_two]
  rw [heq]
  exact vol_half_K hKcomp hKsym hu

lemma exists_alphaStar {K : Set E3} (hKconv : Convex ℝ K) (hKcomp : IsCompact K)
    (hKint : (interior K).Nonempty) (hKsym : ∀ x ∈ K, -x ∈ K)
    {p : E3 × E3} (hp : p ∈ Orth2Set) :
    ∃ α ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
      (volume (H3set K p.1 p.2 α)).toReal = (volume K).toReal / 4 := by
  have hu_ne : p.1 ≠ 0 := by intro h; have := hp.1; simp [h] at this
  have hcont : ContinuousOn (fun α => (volume (H3set K p.1 p.2 α)).toReal)
      (Icc (-(Real.pi / 2)) (Real.pi / 2)) :=
    (continuousOn_vol3 hKcomp).comp (f := fun α : ℝ => (p, α))
      (continuousOn_const.prodMk continuousOn_id) (fun α hα => ⟨hp, hα⟩)
  rcases exists_ball_subset_K hKconv hKint hKsym with ⟨δ, hδ, hKδ⟩
  have hKpos : 0 < (volume K).toReal :=
    ENNReal.toReal_pos
      (lt_of_lt_of_le (Metric.measure_ball_pos volume 0 hδ) (measure_mono hKδ)).ne'
      hKcomp.measure_lt_top.ne
  have hmem : (volume K).toReal / 4 ∈
      Icc ((volume (H3set K p.1 p.2 (-(Real.pi / 2)))).toReal)
        ((volume (H3set K p.1 p.2 (Real.pi / 2))).toReal) := by
    rw [vol3_neg_pi_div_two, vol3_pi_div_two hKcomp hKsym hu_ne]
    exact ⟨by linarith, by linarith⟩
  rcases intermediate_value_Icc (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 2)
      hcont hmem with ⟨α, hα, hαeq⟩
  dsimp only at hαeq
  refine ⟨α, ⟨?_, ?_⟩, hαeq⟩
  · refine lt_of_le_of_ne hα.1 ?_
    rintro rfl
    rw [vol3_neg_pi_div_two] at hαeq
    linarith
  · refine lt_of_le_of_ne hα.2 ?_
    rintro rfl
    rw [vol3_pi_div_two hKcomp hKsym hu_ne] at hαeq
    linarith

noncomputable def alphaStar {K : Set E3} (hKconv : Convex ℝ K) (hKcomp : IsCompact K)
    (hKint : (interior K).Nonempty) (hKsym : ∀ x ∈ K, -x ∈ K) (p : E3 × E3) : ℝ := by
  classical
  exact if hp : p ∈ Orth2Set then Classical.choose (exists_alphaStar hKconv hKcomp hKint hKsym hp) else 0

lemma alphaStar_mem {K : Set E3} (hKconv : Convex ℝ K) (hKcomp : IsCompact K)
    (hKint : (interior K).Nonempty) (hKsym : ∀ x ∈ K, -x ∈ K)
    {p : E3 × E3} (hp : p ∈ Orth2Set) :
    alphaStar hKconv hKcomp hKint hKsym p ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  classical
  simp only [alphaStar, dif_pos hp]
  exact (Classical.choose_spec (exists_alphaStar hKconv hKcomp hKint hKsym hp)).1

lemma alphaStar_eq {K : Set E3} (hKconv : Convex ℝ K) (hKcomp : IsCompact K)
    (hKint : (interior K).Nonempty) (hKsym : ∀ x ∈ K, -x ∈ K)
    {p : E3 × E3} (hp : p ∈ Orth2Set) :
    (volume (H3set K p.1 p.2 (alphaStar hKconv hKcomp hKint hKsym p))).toReal =
      (volume K).toReal / 4 := by
  classical
  simp only [alphaStar, dif_pos hp]
  exact (Classical.choose_spec (exists_alphaStar hKconv hKcomp hKint hKsym hp)).2

lemma alphaStar_unique {K : Set E3} (hKconv : Convex ℝ K) (hKcomp : IsCompact K)
    (hKint : (interior K).Nonempty) (hKsym : ∀ x ∈ K, -x ∈ K)
    {p : E3 × E3} (hp : p ∈ Orth2Set) {α : ℝ}
    (hα : α ∈ Icc (-(Real.pi / 2)) (Real.pi / 2))
    (heq : (volume (H3set K p.1 p.2 α)).toReal = (volume K).toReal / 4) :
    α = alphaStar hKconv hKcomp hKint hKsym p := by
  have hmono := strictMonoOn_vol3 hKconv hKcomp hKint hKsym hp
  have hα0 := alphaStar_mem hKconv hKcomp hKint hKsym hp
  have heq0 := alphaStar_eq hKconv hKcomp hKint hKsym hp
  exact hmono.injOn hα ⟨hα0.1.le, hα0.2.le⟩ (heq.trans heq0.symm)

lemma continuousOn_alphaStar {K : Set E3} (hKconv : Convex ℝ K) (hKcomp : IsCompact K)
    (hKint : (interior K).Nonempty) (hKsym : ∀ x ∈ K, -x ∈ K) :
    ContinuousOn (alphaStar hKconv hKcomp hKint hKsym) Orth2Set := by
  refine continuousOn_unique_root_mono (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 2)
    (continuousOn_vol3 hKcomp)
    continuousOn_const
    (fun p hp => strictMonoOn_vol3 hKconv hKcomp hKint hKsym hp)
    (fun p hp => let h := alphaStar_mem hKconv hKcomp hKint hKsym hp; ⟨h.1.le, h.2.le⟩)
    (fun p hp => alphaStar_eq hKconv hKcomp hKint hKsym hp)

lemma alphaStar_neg_left {K : Set E3} (hKconv : Convex ℝ K) (hKcomp : IsCompact K)
    (hKint : (interior K).Nonempty) (hKsym : ∀ x ∈ K, -x ∈ K)
    {u w : E3} (hp : (u, w) ∈ Orth2Set) :
    alphaStar hKconv hKcomp hKint hKsym (-u, w) = -alphaStar hKconv hKcomp hKint hKsym (u, w) := by
  have hp' : (-u, w) ∈ Orth2Set := by
    refine ⟨by simpa using hp.1, hp.2.1, by simp [inner_neg_left, hp.2.2]⟩
  set α := alphaStar hKconv hKcomp hKint hKsym (u, w)
  have hα := alphaStar_mem hKconv hKcomp hKint hKsym hp
  symm
  refine alphaStar_unique hKconv hKcomp hKint hKsym hp' ⟨by linarith [hα.2], by linarith [hα.1]⟩ ?_
  have hn_eq : nVec (-u) w (-α) = nVec u w α := by
    simp [nVec, Real.cos_neg, Real.sin_neg, smul_neg]
  have hu_ne : u ≠ 0 := by intro h; have := hp.1; simp [h] at this
  have hn_ne : nVec u w α ≠ 0 := by
    intro h; have := norm_nVec hp.1 hp.2.1 hp.2.2 α; simp [h] at this
  have hsp := split_meas volume (K ∩ {x : E3 | 0 < inner ℝ (nVec u w α) x}) u
    (measure_mono_null (inter_subset_inter_left _ inter_subset_left) (plane_null u hu_ne K))
  have hfin : volume (K ∩ {x : E3 | 0 < inner ℝ (nVec u w α) x}) ≠ ⊤ :=
    ne_top_of_le_ne_top hKcomp.measure_lt_top.ne (measure_mono inter_subset_left)
  have hsum := toReal_add_eq hsp hfin
  have h1 : (K ∩ {x : E3 | 0 < inner ℝ (nVec u w α) x}) ∩ {x : E3 | 0 < inner ℝ u x} =
      H3set K u w α := by
    ext x; simp only [H3set, mem_inter_iff, mem_ofPred_eq]; tauto
  have h2 : (K ∩ {x : E3 | 0 < inner ℝ (nVec u w α) x}) ∩ {x : E3 | inner ℝ u x < 0} =
      H3set K (-u) w (-α) := by
    ext x
    simp only [H3set, hn_eq, mem_inter_iff, mem_ofPred_eq, inner_neg_left]
    constructor
    · rintro ⟨⟨hK, hn⟩, hu'⟩; exact ⟨hK, by linarith, hn⟩
    · rintro ⟨hK, hu', hn⟩; exact ⟨⟨hK, hn⟩, by linarith⟩
  rw [h1, h2, alphaStar_eq hKconv hKcomp hKint hKsym hp, vol_half_K hKcomp hKsym hn_ne] at hsum
  linarith

lemma alphaStar_neg_right {K : Set E3} (hKconv : Convex ℝ K) (hKcomp : IsCompact K)
    (hKint : (interior K).Nonempty) (hKsym : ∀ x ∈ K, -x ∈ K)
    {u w : E3} (hp : (u, w) ∈ Orth2Set) :
    alphaStar hKconv hKcomp hKint hKsym (u, -w) = -alphaStar hKconv hKcomp hKint hKsym (u, w) := by
  have hp' : (u, -w) ∈ Orth2Set := by
    refine ⟨hp.1, by simpa using hp.2.1, by simp [inner_neg_right, hp.2.2]⟩
  set α := alphaStar hKconv hKcomp hKint hKsym (u, w)
  have hα := alphaStar_mem hKconv hKcomp hKint hKsym hp
  symm
  refine alphaStar_unique hKconv hKcomp hKint hKsym hp' ⟨by linarith [hα.2], by linarith [hα.1]⟩ ?_
  have hn_eq : nVec u (-w) (-α) = -nVec u w α := by
    simp only [nVec, Real.cos_neg, Real.sin_neg, smul_neg, neg_smul]
    abel
  have hu_ne : u ≠ 0 := by intro h; have := hp.1; simp [h] at this
  have hn_ne : nVec u w α ≠ 0 := by
    intro h; have := norm_nVec hp.1 hp.2.1 hp.2.2 α; simp [h] at this
  have hsp := split_meas volume (K ∩ {x : E3 | 0 < inner ℝ u x}) (nVec u w α)
    (measure_mono_null (inter_subset_inter_left _ inter_subset_left) (plane_null _ hn_ne K))
  have hfin : volume (K ∩ {x : E3 | 0 < inner ℝ u x}) ≠ ⊤ :=
    ne_top_of_le_ne_top hKcomp.measure_lt_top.ne (measure_mono inter_subset_left)
  have hsum := toReal_add_eq hsp hfin
  have h1 : (K ∩ {x : E3 | 0 < inner ℝ u x}) ∩ {x : E3 | 0 < inner ℝ (nVec u w α) x} =
      H3set K u w α := by
    ext x; simp only [H3set, mem_inter_iff, mem_ofPred_eq]; tauto
  have h2 : (K ∩ {x : E3 | 0 < inner ℝ u x}) ∩ {x : E3 | inner ℝ (nVec u w α) x < 0} =
      H3set K u (-w) (-α) := by
    ext x
    simp only [H3set, hn_eq, mem_inter_iff, mem_ofPred_eq, inner_neg_left]
    constructor
    · rintro ⟨⟨hK, hu'⟩, hn⟩; exact ⟨hK, hu', by linarith⟩
    · rintro ⟨hK, hu', hn⟩; exact ⟨⟨hK, hu'⟩, by linarith⟩
  rw [h1, h2, alphaStar_eq hKconv hKcomp hKint hKsym hp, vol_half_K hKcomp hKsym hu_ne] at hsum
  linarith

/-! ## Step 3: Assemble `Φ` and prove `H2` -/

theorem prove_H2 : OMA.R_mo_271972_R1.H2 := by
  intro K hKconv hKcomp hKint hKsym
  let tS := tStar hKconv hKcomp hKint hKsym
  let αS := alphaStar hKconv hKcomp hKint hKsym
  let N : E3 → E3 → E3 := fun u w => nVec u w (αS (u, w))
  let Φ : Matrix (Fin 3) (Fin 3) ℝ → (Fin 3 → E3) := fun U =>
    ![row U 0, N (row U 0) (w1 U (tS U)), N (row U 0) (w2 U (tS U))]
  have hN_neg_left : ∀ {u w : E3}, (u, w) ∈ Orth2Set → N (-u) w = N u w := by
    intro u w hp
    dsimp only [N, αS]
    rw [alphaStar_neg_left hKconv hKcomp hKint hKsym hp]
    simp [nVec, Real.cos_neg, Real.sin_neg, smul_neg]
  have hN_neg_right : ∀ {u w : E3}, (u, w) ∈ Orth2Set → N u (-w) = -N u w := by
    intro u w hp
    dsimp only [N, αS]
    rw [alphaStar_neg_right hKconv hKcomp hKint hKsym hp]
    simp only [nVec, Real.cos_neg, Real.sin_neg, smul_neg, neg_smul]
    abel
  have hcont_tS : ContinuousOn tS SO3Set := continuousOn_tStar hKconv hKcomp hKint hKsym
  have hcont_w1 : ContinuousOn (fun U => w1 U (tS U)) SO3Set :=
    ((Real.continuous_cos.comp_continuousOn hcont_tS).smul (continuous_row 1).continuousOn).add
      ((Real.continuous_sin.comp_continuousOn hcont_tS).smul (continuous_row 2).continuousOn)
  have hcont_w2 : ContinuousOn (fun U => w2 U (tS U)) SO3Set :=
    ((Real.continuous_cos.comp_continuousOn hcont_tS).smul (continuous_row 1).continuousOn).sub
      ((Real.continuous_sin.comp_continuousOn hcont_tS).smul (continuous_row 2).continuousOn)
  have hmap1 : MapsTo (fun U => (row U 0, w1 U (tS U))) SO3Set Orth2Set := fun U hU =>
    ⟨norm_row U hU 0, (w1_w2_orth hU (tS U)).1, (w1_w2_orth hU (tS U)).2.2.1⟩
  have hmap2 : MapsTo (fun U => (row U 0, w2 U (tS U))) SO3Set Orth2Set := fun U hU =>
    ⟨norm_row U hU 0, (w1_w2_orth hU (tS U)).2.1, (w1_w2_orth hU (tS U)).2.2.2⟩
  have hcont_α1 : ContinuousOn (fun U => αS (row U 0, w1 U (tS U))) SO3Set :=
    (continuousOn_alphaStar hKconv hKcomp hKint hKsym).comp
      ((continuous_row 0).continuousOn.prodMk hcont_w1) hmap1
  have hcont_α2 : ContinuousOn (fun U => αS (row U 0, w2 U (tS U))) SO3Set :=
    (continuousOn_alphaStar hKconv hKcomp hKint hKsym).comp
      ((continuous_row 0).continuousOn.prodMk hcont_w2) hmap2
  have hcont_N1 : ContinuousOn (fun U => N (row U 0) (w1 U (tS U))) SO3Set :=
    ((Real.continuous_cos.comp_continuousOn hcont_α1).smul hcont_w1).add
      ((Real.continuous_sin.comp_continuousOn hcont_α1).smul (continuous_row 0).continuousOn)
  have hcont_N2 : ContinuousOn (fun U => N (row U 0) (w2 U (tS U))) SO3Set :=
    ((Real.continuous_cos.comp_continuousOn hcont_α2).smul hcont_w2).add
      ((Real.continuous_sin.comp_continuousOn hcont_α2).smul (continuous_row 0).continuousOn)
  refine ⟨Φ, ?_, ?_⟩
  · rw [continuousOn_pi]
    intro i
    fin_cases i
    · exact (continuous_row 0).continuousOn
    · exact hcont_N1
    · exact hcont_N2
  · intro U hU
    have ht : tS U ∈ Ioo 0 (Real.pi / 2) := tStar_mem hKconv hKcomp hKint hKsym hU
    have hp1 : (row U 0, w1 U (tS U)) ∈ Orth2Set := hmap1 hU
    have hp2 : (row U 0, w2 U (tS U)) ∈ Orth2Set := hmap2 hU
    have hα1 : αS (row U 0, w1 U (tS U)) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      alphaStar_mem hKconv hKcomp hKint hKsym hp1
    have hα2 : αS (row U 0, w2 U (tS U)) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      alphaStar_mem hKconv hKcomp hKint hKsym hp2
    have hcos_t : 0 < Real.cos (tS U) := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
    have hsin_t : 0 < Real.sin (tS U) := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])
    have hcos_α1 : 0 < Real.cos (αS (row U 0, w1 U (tS U))) := Real.cos_pos_of_mem_Ioo hα1
    have hcos_α2 : 0 < Real.cos (αS (row U 0, w2 U (tS U))) := Real.cos_pos_of_mem_Ioo hα2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- LinearIndependent ℝ (Φ U)
      rw [Fintype.linearIndependent_iff]
      intro c hc
      set a1 := αS (row U 0, w1 U (tS U))
      set a2 := αS (row U 0, w2 U (tS U))
      have h00 : inner ℝ (row U 0) (row U 0) = 1 := by simpa using inner_row_eq U hU 0 0
      have h10 : inner ℝ (row U 1) (row U 0) = 0 := by simpa using inner_row_eq U hU 1 0
      have h12 : inner ℝ (row U 1) (row U 2) = 0 := by simpa using inner_row_eq U hU 1 2
      have h20 : inner ℝ (row U 2) (row U 0) = 0 := by simpa using inner_row_eq U hU 2 0
      have h21 : inner ℝ (row U 2) (row U 1) = 0 := by simpa using inner_row_eq U hU 2 1
      have h1w1 : inner ℝ (row U 1) (w1 U (tS U)) = Real.cos (tS U) := by
        simp [w1, inner_add_right, inner_smul_right, norm_row U hU 1, h12]
      have h1w2 : inner ℝ (row U 1) (w2 U (tS U)) = Real.cos (tS U) := by
        simp [w2, inner_sub_right, inner_smul_right, norm_row U hU 1, h12]
      have h2w1 : inner ℝ (row U 2) (w1 U (tS U)) = Real.sin (tS U) := by
        simp [w1, inner_add_right, inner_smul_right, h21, norm_row U hU 2]
      have h2w2 : inner ℝ (row U 2) (w2 U (tS U)) = -Real.sin (tS U) := by
        simp [w2, inner_sub_right, inner_smul_right, h21, norm_row U hU 2]
      have eq1 : c 1 * Real.cos a1 * Real.cos (tS U) + c 2 * Real.cos a2 * Real.cos (tS U) = 0 := by
        have := congrArg (inner ℝ (row U 1)) hc
        simp only [Fin.sum_univ_three, Φ, N, nVec, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          inner_add_right, inner_smul_right, inner_zero_right, h10, h1w1, h1w2] at this
        linarith
      have eq2 : c 1 * Real.cos a1 * Real.sin (tS U) - c 2 * Real.cos a2 * Real.sin (tS U) = 0 := by
        have := congrArg (inner ℝ (row U 2)) hc
        simp only [Fin.sum_univ_three, Φ, N, nVec, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          inner_add_right, inner_smul_right, inner_zero_right, h20, h2w1, h2w2] at this
        linarith
      have hc12_add : c 1 * Real.cos a1 + c 2 * Real.cos a2 = 0 := by
        have : (c 1 * Real.cos a1 + c 2 * Real.cos a2) * Real.cos (tS U) = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right hcos_t.ne'
      have hc12_sub : c 1 * Real.cos a1 - c 2 * Real.cos a2 = 0 := by
        have : (c 1 * Real.cos a1 - c 2 * Real.cos a2) * Real.sin (tS U) = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right hsin_t.ne'
      have hc1 : c 1 = 0 := by
        have : c 1 * Real.cos a1 = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right hcos_α1.ne'
      have hc2 : c 2 = 0 := by
        have : c 2 * Real.cos a2 = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right hcos_α2.ne'
      have hc0 : c 0 = 0 := by
        have := congrArg (inner ℝ (row U 0)) hc
        simp only [Fin.sum_univ_three, Φ, hc1, hc2, zero_smul, add_zero, Matrix.cons_val_zero,
          inner_smul_right, inner_zero_right, h00] at this
        linarith
      intro i; fin_cases i <;> assumption
    · -- g1 equivariance
      have hr := row_g1 U
      have ht1 : tS (Matrix.of ![-U 0, U 1, -U 2]) = tS U :=
        tStar_g1 hKconv hKcomp hKint hKsym hU
      have hw1' : w1 (Matrix.of ![-U 0, U 1, -U 2]) (tS (Matrix.of ![-U 0, U 1, -U 2])) =
          w2 U (tS U) := by
        rw [ht1]; simp [w1, w2, hr.2.1, hr.2.2, smul_neg, sub_eq_add_neg]
      have hw2' : w2 (Matrix.of ![-U 0, U 1, -U 2]) (tS (Matrix.of ![-U 0, U 1, -U 2])) =
          w1 U (tS U) := by
        rw [ht1]; simp [w1, w2, hr.2.1, hr.2.2, smul_neg, sub_neg_eq_add]
      ext i j
      fin_cases i
      · simp [Φ, hr.1]
      · simp [Φ, hr.1, hw1', hN_neg_left hp2]
      · simp [Φ, hr.1, hw2', hN_neg_left hp1]
    · -- g2 equivariance
      have hr := row_g2 U
      have ht2 : tS (Matrix.of ![U 0, U 2, -U 1]) = Real.pi / 2 - tS U :=
        tStar_g2 hKconv hKcomp hKint hKsym hU
      have hw1' : w1 (Matrix.of ![U 0, U 2, -U 1]) (tS (Matrix.of ![U 0, U 2, -U 1])) =
          -w2 U (tS U) := by
        rw [ht2]
        simp only [w1, w2, hr.2.1, hr.2.2, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
          smul_neg, neg_sub]
        abel
      have hw2' : w2 (Matrix.of ![U 0, U 2, -U 1]) (tS (Matrix.of ![U 0, U 2, -U 1])) =
          w1 U (tS U) := by
        rw [ht2]
        simp only [w1, w2, hr.2.1, hr.2.2, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
          smul_neg, sub_neg_eq_add]
        abel
      ext i j
      fin_cases i
      · simp [Φ, hr.1]
      · simp [Φ, hr.1, hw1', hN_neg_right hp2]
      · simp [Φ, hr.1, hw2']
    · -- volume quarter 1
      have heq := alphaStar_eq hKconv hKcomp hKint hKsym hp1
      have hfin1 : volume (H3set K (row U 0) (w1 U (tS U)) (αS (row U 0, w1 U (tS U)))) ≠ ⊤ :=
        ne_top_of_le_ne_top hKcomp.measure_lt_top.ne (measure_mono inter_subset_left)
      have hfin4 : volume K / 4 ≠ ⊤ := ENNReal.div_ne_top hKcomp.measure_lt_top.ne (by norm_num)
      change volume (H3set K (row U 0) (w1 U (tS U)) (αS (row U 0, w1 U (tS U)))) = volume K / 4
      rw [← ENNReal.toReal_eq_toReal_iff' hfin1 hfin4, heq, ENNReal.toReal_div]
      norm_num
    · -- volume quarter 2
      have heq := alphaStar_eq hKconv hKcomp hKint hKsym hp2
      have hfin1 : volume (H3set K (row U 0) (w2 U (tS U)) (αS (row U 0, w2 U (tS U)))) ≠ ⊤ :=
        ne_top_of_le_ne_top hKcomp.measure_lt_top.ne (measure_mono inter_subset_left)
      have hfin4 : volume K / 4 ≠ ⊤ := ENNReal.div_ne_top hKcomp.measure_lt_top.ne (by norm_num)
      change volume (H3set K (row U 0) (w2 U (tS U)) (αS (row U 0, w2 U (tS U)))) = volume K / 4
      rw [← ENNReal.toReal_eq_toReal_iff' hfin1 hfin4, heq, ENNReal.toReal_div]
      norm_num
    · -- μH[2] quadrant quarter
      have hset : K ∩ {x : E3 | inner ℝ (Φ U 0) x = 0 ∧ 0 < inner ℝ (Φ U 1) x ∧
          0 < inner ℝ (Φ U 2) x} = embed (row U 1) (row U 2) '' S2 K U (tS U) := by
        rw [embed_image_S2 hU (tS U)]
        ext x
        simp only [Φ, N, nVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, mem_inter_iff, mem_ofPred_eq, inner_add_left,
          inner_smul_left, conj_trivial]
        constructor
        · rintro ⟨hxK, hx0, h1, h2⟩
          rw [hx0, mul_zero, add_zero] at h1 h2
          exact ⟨hxK, hx0, (mul_pos_iff_of_pos_left hcos_α1).1 h1,
            (mul_pos_iff_of_pos_left hcos_α2).1 h2⟩
        · rintro ⟨hxK, hx0, h1, h2⟩
          refine ⟨hxK, hx0, ?_, ?_⟩
          · rw [hx0, mul_zero, add_zero]; exact mul_pos hcos_α1 h1
          · rw [hx0, mul_zero, add_zero]; exact mul_pos hcos_α2 h2
      have hP : K ∩ {x : E3 | inner ℝ (Φ U 0) x = 0} =
          embed (row U 1) (row U 2) '' K2 K U := by
        simpa [Φ] using (embed_image_K2 (K := K) hU).symm
      rw [hset, hP]
      rcases hausdorffMeasure_E2_eq_smul_volume with ⟨c, hc0, hcT, hc⟩
      have hiso := isometry_embed (norm_row U hU 1) (norm_row U hU 2)
        (by simpa using inner_row_eq U hU 1 2)
      rw [hiso.hausdorffMeasure_image (Or.inl (by norm_num)),
        hiso.hausdorffMeasure_image (Or.inl (by norm_num)), hc]
      simp only [Measure.smul_apply, smul_eq_mul]
      have hvol_eq : volume (S2 K U (tS U)) = volume (K2 K U) / 4 := by
        have hfinS : volume (S2 K U (tS U)) ≠ ⊤ :=
          ne_top_of_le_ne_top (volume_K2_ne_top hKcomp hU) (measure_mono inter_subset_left)
        have hfinK4 : volume (K2 K U) / 4 ≠ ⊤ :=
          ENNReal.div_ne_top (volume_K2_ne_top hKcomp hU) (by norm_num)
        rw [← ENNReal.toReal_eq_toReal_iff' hfinS hfinK4, tStar_eq hKconv hKcomp hKint hKsym hU,
          ENNReal.toReal_div]
        norm_num
      rw [hvol_eq, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

end OMA_mo_271972_R1_H2

theorem OMA.solution : OMA.R_mo_271972_R1.H2 :=
  OMA_mo_271972_R1_H2.prove_H2
