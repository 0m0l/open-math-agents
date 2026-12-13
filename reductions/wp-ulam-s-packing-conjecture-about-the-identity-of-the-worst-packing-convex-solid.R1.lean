import OMAStatements.S_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid

/-!
Ulam's packing conjecture — R1 Reduction

Source: https://en.wikipedia.org/wiki/Ulam%27s_packing_conjecture
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

This reduction establishes unconditional measure-theoretic and geometric foundations for 3D optimal
packing density and decomposes Ulam's packing conjecture into the centrally symmetric and
asymmetric regimes:
1. Universal density bounds `0 ≤ upperDensity A ≤ 1`, `upperDensity Set.univ = 1`,
   `BddAbove` for the set of packing densities, and `0 ≤ packingDensity K ≤ 1` for every `K : Set E`.
2. Full ambient isometry invariance `packingDensity (g '' K) = packingDensity K` and positive
   homothety invariance `packingDensity ((fun x => c • x) '' K) = packingDensity K` (`0 < c`),
   proving unconditionally that every 3D Euclidean ball `Metric.closedBall x₀ r` (`0 < r`)
   satisfies Ulam's inequality with equality.
3. Complete unconditional proof of Ulam's packing conjecture for all 3D cubes (`packingDensity = 1`)
   via an explicit integer lattice tiling indexed by `Denumerable (ℤ × ℤ × ℤ)`.
4. Translation normalization to `(0 : E) ∈ interior K` (plus proof that any center of symmetry of a
   convex body lies in `interior K`), splitting into centrally symmetric 3D convex bodies (`H1`,
   Minkowski-Hlawka / Koyrakh symmetric regime) and asymmetric 3D convex bodies (`H2`,
   Conway-Torquato dimer-packing regime).
-/

namespace OMA.R_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid_R1

open MeasureTheory
open OMA.S_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid
open scoped Pointwise Classical

private lemma ball_vol_toReal_pos {R : ℝ} (hR : 0 < R) :
    0 < (volume (Metric.ball (0 : E) R)).toReal :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E) hR).ne'
    measure_ball_lt_top.ne

private lemma density_ratio_bounds (A : Set E) (R : ℝ) :
    0 ≤ (volume (A ∩ Metric.ball 0 R)).toReal / (volume (Metric.ball (0 : E) R)).toReal ∧
      (volume (A ∩ Metric.ball 0 R)).toReal / (volume (Metric.ball (0 : E) R)).toReal ≤ 1 := by
  refine ⟨div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ?_⟩
  by_cases hR : 0 < R
  · rw [div_le_one (ball_vol_toReal_pos hR)]
    exact ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono Set.inter_subset_right)
  · have hempty : Metric.ball (0 : E) R = ∅ := Metric.ball_eq_empty.mpr (not_lt.mp hR)
    simp [hempty]

private lemma upperDensity_bounds (A : Set E) :
    0 ≤ upperDensity A ∧ upperDensity A ≤ 1 := by
  rw [upperDensity, Filter.limsup_eq]
  have h1_mem : (1 : ℝ) ∈ {a : ℝ | ∀ᶠ R : ℝ in Filter.atTop,
      (volume (A ∩ Metric.ball 0 R)).toReal /
        (volume (Metric.ball (0 : E) R)).toReal ≤ a} := by
    rw [Set.mem_ofPred_eq, Filter.eventually_atTop]
    exact ⟨0, fun R _ => (density_ratio_bounds A R).2⟩
  have h0_lb : ∀ a ∈ {a : ℝ | ∀ᶠ R : ℝ in Filter.atTop,
      (volume (A ∩ Metric.ball 0 R)).toReal /
        (volume (Metric.ball (0 : E) R)).toReal ≤ a}, 0 ≤ a := by
    intro a ha
    rw [Set.mem_ofPred_eq, Filter.eventually_atTop] at ha
    rcases ha with ⟨R₀, hR₀⟩
    exact le_trans (density_ratio_bounds A R₀).1 (hR₀ R₀ le_rfl)
  exact ⟨le_csInf ⟨1, h1_mem⟩ h0_lb, csInf_le ⟨0, h0_lb⟩ h1_mem⟩

private lemma upperDensity_univ : upperDensity Set.univ = 1 := by
  apply le_antisymm (upperDensity_bounds Set.univ).2
  rw [upperDensity, Filter.limsup_eq]
  have h1_mem : (1 : ℝ) ∈ {a : ℝ | ∀ᶠ R : ℝ in Filter.atTop,
      (volume ((Set.univ : Set E) ∩ Metric.ball 0 R)).toReal /
        (volume (Metric.ball (0 : E) R)).toReal ≤ a} := by
    rw [Set.mem_ofPred_eq, Filter.eventually_atTop]
    exact ⟨0, fun R _ => (density_ratio_bounds Set.univ R).2⟩
  refine le_csInf ⟨1, h1_mem⟩ (fun a ha => ?_)
  rw [Set.mem_ofPred_eq, Filter.eventually_atTop] at ha
  rcases ha with ⟨R₀, hR₀⟩
  have hmax_pos : 0 < max R₀ 1 := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hpos : 0 < (volume (Metric.ball (0 : E) (max R₀ 1))).toReal := ball_vol_toReal_pos hmax_pos
  have hstep := hR₀ (max R₀ 1) (le_max_left R₀ 1)
  rw [Set.univ_inter, div_self hpos.ne'] at hstep
  exact hstep

private lemma bddAbove_packingDensities (K : Set E) :
    BddAbove {d | ∃ φ : ℕ → E ≃ᵢ E, IsPacking K φ ∧ d = upperDensity (⋃ i, φ i '' K)} := by
  refine ⟨1, fun d hd => ?_⟩
  rcases hd with ⟨φ, _, rfl⟩
  exact (upperDensity_bounds _).2

private lemma packingDensity_bounds (K : Set E) :
    0 ≤ packingDensity K ∧ packingDensity K ≤ 1 := by
  refine ⟨?_, Real.sSup_le (fun d hd => ?_) zero_le_one⟩
  · rw [packingDensity]
    by_cases hne : {d | ∃ φ : ℕ → E ≃ᵢ E, IsPacking K φ ∧ d = upperDensity (⋃ i, φ i '' K)}.Nonempty
    · rcases hne with ⟨d, hd⟩
      rcases hd with ⟨φ, hφ, rfl⟩
      exact le_trans (upperDensity_bounds _).1
        (le_csSup (bddAbove_packingDensities K) ⟨φ, hφ, rfl⟩)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
  · rcases hd with ⟨φ, _, rfl⟩
    exact (upperDensity_bounds _).2

private lemma packingDensity_isometry (g : E ≃ᵢ E) (K : Set E) :
    packingDensity (g '' K) = packingDensity K := by
  rw [packingDensity, packingDensity]
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    have himg : ∀ k, (g.trans (ψ k)) '' K = ψ k '' (g '' K) := by
      intro k
      ext y
      simp [IsometryEquiv.trans_apply]
    refine ⟨fun i => g.trans (ψ i), ?_, ?_⟩
    · intro i j hij
      rw [himg i, himg j]
      exact hψ i j hij
    · simp [himg]
  · rintro ⟨φ, hφ, rfl⟩
    have himg : ∀ k, (g.symm.trans (φ k)) '' (g '' K) = φ k '' K := by
      intro k
      ext y
      simp [IsometryEquiv.trans_apply]
    refine ⟨fun i => g.symm.trans (φ i), ?_, ?_⟩
    · intro i j hij
      rw [himg i, himg j]
      exact hφ i j hij
    · simp [himg]

private lemma smul_inter_ball {c : ℝ} (hc : 0 < c) (A : Set E) (R : ℝ) :
    (c • A) ∩ Metric.ball (0 : E) R = c • (A ∩ Metric.ball (0 : E) (R / c)) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_smul_set, Metric.mem_ball, dist_zero_right]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hx⟩
    refine ⟨a, ⟨ha, ?_⟩, rfl⟩
    rw [norm_smul, Real.norm_of_nonneg hc.le] at hx
    exact (lt_div_iff₀ hc).mpr (by linarith)
  · rintro ⟨a, ⟨ha, hball⟩, rfl⟩
    refine ⟨⟨a, ha, rfl⟩, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg hc.le]
    have hlt := (lt_div_iff₀ hc).mp hball
    linarith

private lemma ball_eq_smul_ball {c : ℝ} (hc : 0 < c) (R : ℝ) :
    Metric.ball (0 : E) R = c • Metric.ball (0 : E) (R / c) := by
  have huniv : c • (Set.univ : Set E) = Set.univ := by
    ext x
    exact ⟨fun _ => trivial, fun _ => ⟨c⁻¹ • x, trivial, smul_inv_smul₀ hc.ne' x⟩⟩
  have h := smul_inter_ball hc Set.univ R
  simpa [huniv] using h

private lemma upperDensity_smul {c : ℝ} (hc : 0 < c) (A : Set E) :
    upperDensity ((fun x : E => c • x) '' A) = upperDensity A := by
  rw [Set.image_smul, upperDensity, upperDensity, Filter.limsup_eq, Filter.limsup_eq]
  have hratio : ∀ R : ℝ,
      (volume ((c • A) ∩ Metric.ball (0 : E) R)).toReal /
        (volume (Metric.ball (0 : E) R)).toReal =
      (volume (A ∩ Metric.ball (0 : E) (R / c))).toReal /
        (volume (Metric.ball (0 : E) (R / c))).toReal := by
    intro R
    rw [smul_inter_ball hc A R, ball_eq_smul_ball hc R,
      Measure.addHaar_smul volume c, Measure.addHaar_smul volume c,
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _)]
    have hk : |c ^ Module.finrank ℝ E| ≠ 0 :=
      abs_ne_zero.mpr (pow_ne_zero _ hc.ne')
    exact mul_div_mul_left _ _ hk
  congr 1
  ext a
  simp only [Set.mem_ofPred_eq, Filter.eventually_atTop, hratio]
  constructor
  · rintro ⟨R₀, hR₀⟩
    refine ⟨R₀ / c, fun r hr => ?_⟩
    have hcr : R₀ ≤ c * r := by
      have := (div_le_iff₀ hc).mp hr
      linarith
    have hstep := hR₀ (c * r) hcr
    rwa [mul_div_cancel_left₀ r hc.ne'] at hstep
  · rintro ⟨R₁, hR₁⟩
    refine ⟨c * R₁, fun R hR => hR₁ (R / c) ?_⟩
    exact (le_div_iff₀ hc).mpr (by linarith)

private lemma packingDensity_smul_le {c : ℝ} (hc : 0 < c) (K : Set E) :
    packingDensity K ≤ packingDensity ((fun x : E => c • x) '' K) := by
  rw [packingDensity, packingDensity]
  refine Real.sSup_le (fun d hd => ?_) (packingDensity_bounds ((fun x : E => c • x) '' K)).1
  rcases hd with ⟨φ, hφ, rfl⟩
  let ψ : ℕ → E ≃ᵢ E := fun i =>
    { toEquiv :=
        { toFun := fun x => c • φ i (c⁻¹ • x)
          invFun := fun x => c • (φ i).symm (c⁻¹ • x)
          left_inv := fun x => by
            simp [inv_smul_smul₀ hc.ne', smul_inv_smul₀ hc.ne']
          right_inv := fun x => by
            simp [inv_smul_smul₀ hc.ne', smul_inv_smul₀ hc.ne'] }
      isometry_toFun := Isometry.of_dist_eq fun x y => by
        have hd1 : ∀ (r : ℝ) (u v : E), 0 ≤ r → dist (r • u) (r • v) = r * dist u v := by
          intro r u v hr
          rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hr]
        rw [hd1 c _ _ hc.le, (φ i).dist_eq, hd1 c⁻¹ _ _ (inv_nonneg.mpr hc.le),
          ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] }
  have himg : ∀ i, ψ i '' ((fun x : E => c • x) '' K) = (fun x : E => c • x) '' (φ i '' K) := by
    intro i
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨φ i x, ⟨x, hx, rfl⟩, ?_⟩
      change c • φ i x = c • φ i (c⁻¹ • (c • x))
      rw [inv_smul_smul₀ hc.ne']
    · rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨c • x, ⟨x, hx, rfl⟩, ?_⟩
      change c • φ i (c⁻¹ • (c • x)) = c • φ i x
      rw [inv_smul_smul₀ hc.ne']
  have hpack : IsPacking ((fun x : E => c • x) '' K) ψ := by
    intro i j hij
    rw [himg i, himg j]
    let hhomeo : E ≃ₜ E := Homeomorph.smulOfNeZero c hc.ne'
    have hint : ∀ S : Set E, interior ((fun x : E => c • x) '' S) =
        (fun x : E => c • x) '' interior S := fun S => (hhomeo.image_interior S).symm
    rw [hint, hint]
    exact Set.disjoint_image_of_injective (smul_right_injective E hc.ne') (hφ i j hij)
  have hunion : (⋃ i, ψ i '' ((fun x : E => c • x) '' K)) =
      (fun x : E => c • x) '' (⋃ i, φ i '' K) := by
    rw [Set.image_iUnion]
    exact Set.iUnion_congr himg
  refine le_csSup (bddAbove_packingDensities _) ⟨ψ, hpack, ?_⟩
  rw [hunion, upperDensity_smul hc]

private lemma packingDensity_smul {c : ℝ} (hc : 0 < c) (K : Set E) :
    packingDensity ((fun x : E => c • x) '' K) = packingDensity K := by
  apply le_antisymm
  · have h := packingDensity_smul_le (inv_pos.mpr hc) ((fun x : E => c • x) '' K)
    have hcancel : (fun x : E => c⁻¹ • x) '' ((fun x : E => c • x) '' K) = K := by
      ext x
      simp [inv_smul_smul₀ hc.ne']
    rwa [hcancel] at h
  · exact packingDensity_smul_le hc K

private lemma packingDensity_closedBall (x₀ : E) {r : ℝ} (hr : 0 < r) :
    packingDensity (Metric.closedBall x₀ r) = packingDensity (Metric.closedBall (0 : E) 1) := by
  have heq : Metric.closedBall x₀ r =
      (IsometryEquiv.vaddConst x₀) '' ((fun x : E => r • x) '' Metric.closedBall (0 : E) 1) := by
    ext y
    simp only [Metric.mem_closedBall, dist_eq_norm, sub_zero, Set.mem_image,
      IsometryEquiv.vaddConst_apply, vadd_eq_add]
    constructor
    · intro hy
      refine ⟨r • (r⁻¹ • (y - x₀)), ⟨r⁻¹ • (y - x₀), ?_, rfl⟩, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
        exact (inv_mul_le_iff₀ hr).mpr (by linarith)
      · rw [smul_inv_smul₀ hr.ne', sub_add_cancel]
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hr.le]
      nlinarith
  rw [heq, packingDensity_isometry, packingDensity_smul hr]

private lemma packingDensity_unitCube :
    packingDensity {x : E | ∀ k : Fin 3, |x k| ≤ 1} = 1 := by
  apply le_antisymm (packingDensity_bounds _).2
  let e_fin : (Fin 3 → ℤ) ≃ (ℤ × ℤ × ℤ) :=
    { toFun := fun m => (m 0, m 1, m 2)
      invFun := fun p => ![p.1, p.2.1, p.2.2]
      left_inv := fun m => by ext k; fin_cases k <;> rfl
      right_inv := fun p => by rcases p with ⟨a, b, c⟩; rfl }
  let e : ℕ ≃ (Fin 3 → ℤ) := (Denumerable.eqv (ℤ × ℤ × ℤ)).symm.trans e_fin.symm
  let v : ℕ → E := fun i => WithLp.toLp 2 (fun k : Fin 3 => 2 * ((e i k : ℤ) : ℝ))
  let φ : ℕ → E ≃ᵢ E := fun i => IsometryEquiv.vaddConst (v i)
  have hv_apply : ∀ (i : ℕ) (k : Fin 3), (v i) k = 2 * ((e i k : ℤ) : ℝ) := fun _ _ => rfl
  have hpack : IsPacking {x : E | ∀ k : Fin 3, |x k| ≤ 1} φ := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    have hopen : ∀ m : ℕ, x ∈ interior (φ m '' {y : E | ∀ k : Fin 3, |y k| ≤ 1}) →
        ∀ k : Fin 3, |x k - 2 * ((e m k : ℤ) : ℝ)| < 1 := by
      intro m hxm k
      rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxm) with ⟨ε, hε, hball⟩
      have hnorm_single : ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by simp
      have hp_mem : x + (ε / 2) • EuclideanSpace.single k (1 : ℝ) ∈
          φ m '' {y : E | ∀ l : Fin 3, |y l| ≤ 1} := by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          hnorm_single, mul_one, Real.norm_of_nonneg (by linarith)]
        linarith
      have hm_mem : x - (ε / 2) • EuclideanSpace.single k (1 : ℝ) ∈
          φ m '' {y : E | ∀ l : Fin 3, |y l| ≤ 1} := by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          hnorm_single, mul_one, Real.norm_of_nonneg (by linarith)]
        linarith
      rcases hp_mem with ⟨yp, hyp, hyp_eq⟩
      rcases hm_mem with ⟨ym, hym, hym_eq⟩
      have hyp_k := hyp k
      have hym_k := hym k
      have hp_coord : yp k + 2 * ((e m k : ℤ) : ℝ) = x k + ε / 2 := by
        have := congr_arg (fun z : E => z.ofLp k) hyp_eq
        simpa [φ, IsometryEquiv.vaddConst_apply, vadd_eq_add, hv_apply,
          EuclideanSpace.single, PiLp.single_apply] using this
      have hm_coord : ym k + 2 * ((e m k : ℤ) : ℝ) = x k - ε / 2 := by
        have := congr_arg (fun z : E => z.ofLp k) hym_eq
        simpa [φ, IsometryEquiv.vaddConst_apply, vadd_eq_add, hv_apply,
          EuclideanSpace.single, PiLp.single_apply] using this
      rw [abs_lt]
      rw [abs_le] at hyp_k hym_k
      constructor <;> linarith
    have hne : e i ≠ e j := fun heq => hij (e.injective heq)
    have hex : ∃ k : Fin 3, e i k ≠ e j k := by
      by_contra hall
      apply hne
      ext k
      exact Classical.not_not.mp (fun hk => hall ⟨k, hk⟩)
    rcases hex with ⟨k, hk⟩
    have hi_k := abs_lt.mp (hopen i hxi k)
    have hj_k := abs_lt.mp (hopen j hxj k)
    have hdiff_lt : |((e i k : ℤ) : ℝ) - ((e j k : ℤ) : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    have hint_ge : (1 : ℝ) ≤ |((e i k : ℤ) : ℝ) - ((e j k : ℤ) : ℝ)| := by
      have hne_z : (1 : ℤ) ≤ |e i k - e j k| := Int.one_le_abs (sub_ne_zero.mpr hk)
      have hcast : ((1 : ℤ) : ℝ) ≤ ((|e i k - e j k| : ℤ) : ℝ) := by exact_mod_cast hne_z
      simpa [Int.cast_abs, Int.cast_sub] using hcast
    linarith
  have hunion : (⋃ i, φ i '' {x : E | ∀ k : Fin 3, |x k| ≤ 1}) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    let m : Fin 3 → ℤ := fun k => ⌊(x k + 1) / 2⌋
    refine ⟨e.symm m, x - v (e.symm m), ?_, ?_⟩
    · intro k
      have hm_eq : e (e.symm m) k = m k := by simp
      have hcoord : (x - v (e.symm m)) k = x k - 2 * ((m k : ℤ) : ℝ) := by
        simp [hv_apply, hm_eq]
      rw [hcoord, abs_le]
      have hfl_le : ((m k : ℤ) : ℝ) ≤ (x k + 1) / 2 := Int.floor_le ((x k + 1) / 2)
      have hlt_fl : (x k + 1) / 2 < ((m k : ℤ) : ℝ) + 1 := Int.lt_floor_add_one ((x k + 1) / 2)
      constructor <;> linarith
    · simp [φ, IsometryEquiv.vaddConst_apply, vadd_eq_add]
  refine le_csSup (bddAbove_packingDensities _) ⟨φ, hpack, ?_⟩
  rw [hunion, upperDensity_univ]

private lemma ulam_congruent_cube (g : E ≃ᵢ E) {c : ℝ} (hc : 0 < c) :
    packingDensity (Metric.closedBall (0 : E) 1) ≤
      packingDensity (g '' ((fun x : E => c • x) '' {x : E | ∀ k : Fin 3, |x k| ≤ 1})) := by
  rw [packingDensity_isometry, packingDensity_smul hc, packingDensity_unitCube]
  exact (packingDensity_bounds _).2

private lemma convex_vaddConst (v : E) {K : Set E} (hK : Convex ℝ K) :
    Convex ℝ ((IsometryEquiv.vaddConst v) '' K) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  refine ⟨a • x + b • y, hK hx hy ha hb hab, ?_⟩
  simp only [IsometryEquiv.vaddConst_apply, vadd_eq_add]
  rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]

private lemma center_mem_interior_of_centralSymm {K : Set E} (hK : Convex ℝ K)
    (hint : (interior K).Nonempty) {c : E} (hsym : ∀ x ∈ K, (2 : ℝ) • c - x ∈ K) :
    c ∈ interior K := by
  rcases hint with ⟨x₀, hx₀⟩
  let r : E ≃ᵢ E :=
    { toEquiv :=
        { toFun := fun x => (2 : ℝ) • c - x
          invFun := fun x => (2 : ℝ) • c - x
          left_inv := fun x => sub_sub_cancel _ _
          right_inv := fun x => sub_sub_cancel _ _ }
      isometry_toFun := Isometry.of_dist_eq fun x y => by
        rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev] }
  have hrK : r '' K = K := by
    ext y
    simp only [Set.mem_image]
    exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ hsym x hx,
      fun hy => ⟨r y, hsym y hy, sub_sub_cancel _ _⟩⟩
  have hrx₀ : (2 : ℝ) • c - x₀ ∈ interior K := by
    have hmem : r x₀ ∈ r.toHomeomorph '' interior K := ⟨x₀, hx₀, rfl⟩
    rw [r.toHomeomorph.image_interior K] at hmem
    change r x₀ ∈ interior (r '' K) at hmem
    rwa [hrK] at hmem
  have hmid := hK.interior hx₀ hrx₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have heq : (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • ((2 : ℝ) • c - x₀) = c := by
    rw [smul_sub, smul_smul]
    norm_num
  rwa [heq] at hmid

/-- Centrally symmetric 3D convex bodies containing the origin in their interior
(Minkowski-Hlawka / Koyrakh symmetric regime). -/
def H1 : Prop :=
  ∀ K : Set E, IsCompact K → Convex ℝ K → (0 : E) ∈ interior K →
    (∃ c : E, ∀ x ∈ K, (2 : ℝ) • c - x ∈ K) →
    packingDensity (Metric.closedBall (0 : E) 1) ≤ packingDensity K

/-- Asymmetric 3D convex bodies containing the origin in their interior
(Conway-Torquato dimer-packing regime). -/
def H2 : Prop :=
  ∀ K : Set E, IsCompact K → Convex ℝ K → (0 : E) ∈ interior K →
    ¬ (∃ c : E, ∀ x ∈ K, (2 : ℝ) • c - x ∈ K) →
    packingDensity (Metric.closedBall (0 : E) 1) ≤ packingDensity K

theorem main :
    H1 → H2 →
      type_of% @OMA.S_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid.main := by
  intro h1 h2 K hK_compact hK_convex hK_int
  rcases hK_int with ⟨x₀, hx₀⟩
  let g : E ≃ᵢ E := IsometryEquiv.vaddConst (-x₀)
  have hK₀_compact : IsCompact (g '' K) := hK_compact.image g.continuous
  have hK₀_convex : Convex ℝ (g '' K) := convex_vaddConst (-x₀) hK_convex
  have h0_int : (0 : E) ∈ interior (g '' K) := by
    have hmem : g x₀ ∈ g.toHomeomorph '' interior K := ⟨x₀, hx₀, rfl⟩
    rw [g.toHomeomorph.image_interior K] at hmem
    change g x₀ ∈ interior (g '' K) at hmem
    have hg0 : g x₀ = 0 := by
      simp [g, IsometryEquiv.vaddConst_apply, vadd_eq_add]
    rwa [hg0] at hmem
  rw [← packingDensity_isometry g K]
  by_cases hsym : ∃ c : E, ∀ x ∈ g '' K, (2 : ℝ) • c - x ∈ g '' K
  · exact h1 (g '' K) hK₀_compact hK₀_convex h0_int hsym
  · exact h2 (g '' K) hK₀_compact hK₀_convex h0_int hsym

end OMA.R_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid_R1
