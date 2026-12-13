import OMAStatements.S_wpc_mahler_conjecture

-- Reduction wpc-mahler-conjecture.R1 of Mahler volume-product conjecture
-- Credit: @LAPRAI

/-!
Mahler volume-product conjecture for origin-symmetric convex bodies in `ℝⁿ`, step R1:
unconditional polar-body duality (`IsConvexBody (polarBody K)` and origin-symmetry of `polarBody K`
in all dimensions), complete unconditional resolution of dimension `n = 0` (`1 ≤ 1`) and dimension
`n = 1` (exact Mahler volume identity `volume K * volume (polarBody K) = 4`), and the dimensional
split between `2 ≤ n ≤ 3` (Mahler 1939 and Iriyeh-Shibata 2020) and `4 ≤ n`.

What this file proves unconditionally:
1. Polar Body Geometry and Dual Convex-Body Theorem (`polarBody_antitone`, `zero_mem_polarBody`,
   `convex_polarBody`, `polarBody_symm`, `exists_ball_subset_of_convexBody_symm`,
   `zero_mem_interior_of_convexBody_symm`, `isConvexBody_polarBody`):
   Every origin-symmetric convex body `K ⊆ EuclideanSpace ℝ (Fin n)` contains a centered open ball
   `Metric.ball 0 r ⊆ K` (`0 < r`, hence `0 ∈ interior K` and `0 ∈ K`), and its polar body
   `polarBody K` is itself an origin-symmetric convex body (`IsConvexBody (polarBody K)` and
   `∀ y ∈ polarBody K, -y ∈ polarBody K`).
2. Dimension `n = 0` (`mahler_zero`):
   On `EuclideanSpace ℝ (Fin 0)`, `K = Set.univ` and `polarBody K = Set.univ` both have measure `1`
   via `PiLp.volume_preserving_toLp (Fin 0)`, proving `4 ^ 0 / 0! = 1 ≤ 1 * 1`.
3. Dimension `n = 1` Exact Mahler Volume Product (`mahler_one_eq`, `mahler_one`):
   Via the measure-preserving linear isometry `e : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ` (`x ↦ x 0`),
   every origin-symmetric `1`-dimensional convex body has the form `K = e ⁻¹' Set.Icc (-R) R` with
   `0 < R` and polar `polarBody K = e ⁻¹' Set.Icc (-R⁻¹) R⁻¹`, yielding the exact identity
   `volume K * volume (polarBody K) = ENNReal.ofReal (2 * R) * ENNReal.ofReal (2 * R⁻¹) = 4`.

Remaining two-way dimensional split (`2 ≤ n`, with `0 ∈ interior K`, `IsConvexBody (polarBody K)`,
and `∀ y ∈ polarBody K, -y ∈ polarBody K` supplied):
* `H1`: Dimensions `n = 2` and `n = 3` (`2 ≤ n ∧ n ≤ 3`) — proved theorems by Kurt Mahler (1939)
  for `n = 2` and Hiroshi Iriyeh and Masataka Shibata (2020, Invent. Math.) for `n = 3`.
* `H2`: Dimensions `4 ≤ n` — the open Mahler volume-product conjecture.
-/

open MeasureTheory OMA.S_wpc_mahler_conjecture

namespace OMA.R_wpc_mahler_conjecture_R1

/-- Inclusion-reversing monotonicity of the polar body operator. -/
private lemma polarBody_antitone {n : ℕ} {K₁ K₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hsub : K₁ ⊆ K₂) :
    polarBody K₂ ⊆ polarBody K₁ :=
  fun _ hy x hx => hy x (hsub hx)

/-- The origin belongs to `polarBody K` for every subset `K`. -/
private lemma zero_mem_polarBody {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ polarBody K := by
  intro x _
  rw [inner_zero_right]
  norm_num

/-- `polarBody K` is convex for every subset `K`. -/
private lemma convex_polarBody {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    Convex ℝ (polarBody K) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab x hx
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have h1 : inner ℝ x y₁ ≤ 1 := hy₁ x hx
  have h2 : inner ℝ x y₂ ≤ 1 := hy₂ x hx
  nlinarith

/-- Origin-symmetry of `K` implies origin-symmetry of `polarBody K`. -/
private lemma polarBody_symm {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hsymm : ∀ x ∈ K, -x ∈ K) :
    ∀ y ∈ polarBody K, -y ∈ polarBody K := by
  intro y hy x hx
  have hle : inner ℝ (-x) y ≤ 1 := hy (-x) (hsymm x hx)
  rw [inner_neg_left] at hle
  rw [inner_neg_right]
  linarith

/-- Every origin-symmetric convex body contains an open ball centered at the origin. -/
private lemma exists_ball_subset_of_convexBody_symm {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsConvexBody K) (hsymm : ∀ x ∈ K, -x ∈ K) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r ⊆ K := by
  rcases hK.2.2 with ⟨x₀, hx₀⟩
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀) with ⟨r, hr, hball⟩
  refine ⟨r, hr, fun v hv => ?_⟩
  have hv_norm : ‖v‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hv
  have hp : x₀ + v ∈ K := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hv_norm
  have hm_ball : x₀ - v ∈ K := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
    exact hv_norm
  have hm : v - x₀ ∈ K := by
    have hneg := hsymm (x₀ - v) hm_ball
    simpa [neg_sub] using hneg
  have hmid : (1 / 2 : ℝ) • (x₀ + v) + (1 / 2 : ℝ) • (v - x₀) ∈ K :=
    hK.1 hp hm (by norm_num) (by norm_num) (by norm_num)
  have heq : (1 / 2 : ℝ) • (x₀ + v) + (1 / 2 : ℝ) • (v - x₀) = v := by module
  rwa [heq] at hmid

/-- The origin lies in the interior of every origin-symmetric convex body. -/
private lemma zero_mem_interior_of_convexBody_symm {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsConvexBody K) (hsymm : ∀ x ∈ K, -x ∈ K) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K := by
  rcases exists_ball_subset_of_convexBody_symm hK hsymm with ⟨r, hr, hball⟩
  exact mem_interior.mpr ⟨Metric.ball 0 r, hball, Metric.isOpen_ball, Metric.mem_ball_self hr⟩

/-- For every origin-symmetric convex body `K`, its polar `polarBody K` is also a convex body. -/
private lemma isConvexBody_polarBody {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsConvexBody K) (hsymm : ∀ x ∈ K, -x ∈ K) :
    IsConvexBody (polarBody K) := by
  refine ⟨convex_polarBody K, ?_, ?_⟩
  · have hclosed : IsClosed (polarBody K) := by
      have heq : polarBody K = ⋂ x ∈ K, {y : EuclideanSpace ℝ (Fin n) | inner ℝ x y ≤ (1 : ℝ)} := by
        ext y
        simp [polarBody]
      rw [heq]
      exact isClosed_biInter
        (fun x _ => isClosed_le (continuous_const.inner continuous_id) continuous_const)
    rcases exists_ball_subset_of_convexBody_symm hK hsymm with ⟨r, hr, hball⟩
    have hsub_cb : polarBody K ⊆ Metric.closedBall 0 (2 / r) := by
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right]
      by_cases hy0 : y = 0
      · rw [hy0, norm_zero]
        positivity
      · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        let c : ℝ := (r / 2) / ‖y‖
        have hc_pos : 0 < c := by positivity
        have hx_mem : c • y ∈ K := by
          apply hball
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hc_pos.le]
          dsimp only [c]
          rw [div_mul_cancel₀ _ hy_pos.ne']
          linarith
        have hinner : inner ℝ (c • y) y ≤ 1 := hy (c • y) hx_mem
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at hinner
        have hmul : (r / 2) * ‖y‖ ≤ 1 := by
          dsimp only [c] at hinner
          have hcalc : ((r / 2) / ‖y‖) * ‖y‖ ^ 2 = (r / 2) * ‖y‖ := by
            field_simp [hy_pos.ne']
          linarith
        exact (le_div_iff₀' (by positivity : 0 < r / 2)).mpr hmul |>.trans_eq (by ring)
    exact Metric.isCompact_of_isClosed_isBounded hclosed
      (Metric.isBounded_closedBall.subset hsub_cb)
  · rcases (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))).mp
      hK.2.1.isBounded with ⟨M, hM⟩
    let R : ℝ := max M 1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    have hball_polar : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / R) ⊆ polarBody K := by
      intro y hy x hx
      have hx_norm : ‖x‖ ≤ R := by
        have hxM : ‖x‖ ≤ M := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hM hx
        exact hxM.trans (le_max_left M 1)
      have hy_norm : ‖y‖ ≤ 1 / R :=
        ( by simpa [Metric.mem_ball, dist_zero_right] using hy : ‖y‖ < 1 / R ).le
      calc
        inner ℝ x y ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
        _ ≤ R * (1 / R) := mul_le_mul hx_norm hy_norm (norm_nonneg y) hR_pos.le
        _ = 1 := mul_one_div_cancel hR_pos.ne'
    exact ⟨0, mem_interior.mpr
      ⟨Metric.ball 0 (1 / R), hball_polar, Metric.isOpen_ball,
        Metric.mem_ball_self (by positivity)⟩⟩

/-- Unconditional Mahler inequality in dimension `n = 0`. -/
private lemma mahler_zero (K : Set (EuclideanSpace ℝ (Fin 0))) (hK : IsConvexBody K) :
    (4 : ENNReal) ^ 0 / ((0 : ℕ).factorial : ENNReal) ≤
      volume K * volume (polarBody K) := by
  rcases hK.2.2 with ⟨x₀, hx₀⟩
  have hx₀_mem : x₀ ∈ K := interior_subset hx₀
  have hK_univ : K = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true]
    rwa [Subsingleton.elim x x₀]
  have hP_univ : polarBody K = Set.univ := by
    ext y
    simp only [Set.mem_univ, iff_true]
    rw [Subsingleton.elim y 0]
    exact zero_mem_polarBody K
  have hvol : (1 : ENNReal) ≤ volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) := by
    rw [← (EuclideanSpace.basisFun (Fin 0) ℝ).volume_parallelepiped]
    exact measure_mono (Set.subset_univ _)
  rw [hP_univ, hK_univ]
  simpa using mul_le_mul' hvol hvol

/-- Exact 1-dimensional Mahler volume-product identity: `volume K * volume (polarBody K) = 4`. -/
private lemma mahler_one_eq (K : Set (EuclideanSpace ℝ (Fin 1)))
    (hK : IsConvexBody K) (hsymm : ∀ x ∈ K, -x ∈ K) :
    volume K * volume (polarBody K) = 4 := by
  let L : EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] ℝ :=
    { toFun := fun x => x 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun t => EuclideanSpace.single 0 t
      left_inv := fun x => by
        ext i
        fin_cases i
        simp
      right_inv := fun t => by simp }
  let e : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
    LinearEquiv.isometryOfInner L (fun x y => by
      simp [L, PiLp.inner_apply]
      rfl)
  have he_apply : ∀ x : EuclideanSpace ℝ (Fin 1), e x = x 0 := fun _ => rfl
  have hsingle_eta : ∀ x : EuclideanSpace ℝ (Fin 1), EuclideanSpace.single 0 (x 0) = x := by
    intro x
    ext i
    fin_cases i
    simp
  let S : Set ℝ := (fun t : ℝ => EuclideanSpace.single (0 : Fin 1) t) ⁻¹' K
  have hS_image : S = e '' K := by
    ext t
    constructor
    · intro ht
      exact ⟨EuclideanSpace.single 0 t, ht, by simp [he_apply]⟩
    · rintro ⟨x, hx, rfl⟩
      simpa [S, he_apply, hsingle_eta x] using hx
  have hS_compact : IsCompact S := by
    rw [hS_image]
    exact hK.2.1.image e.continuous
  have hS_closed : IsClosed S := hS_compact.isClosed
  have hS_bdd : BddAbove S := hS_compact.bddAbove
  rcases exists_ball_subset_of_convexBody_symm hK hsymm with ⟨r, hr, hball⟩
  have hr2_mem : r / 2 ∈ S := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right, ← e.norm_map, he_apply]
    have hval : (EuclideanSpace.single (0 : Fin 1) (r / 2)) 0 = r / 2 := by simp
    rw [hval, Real.norm_of_nonneg (by positivity)]
    linarith
  let R : ℝ := sSup S
  have hR_mem : R ∈ S := hS_closed.csSup_mem ⟨r / 2, hr2_mem⟩ hS_bdd
  have hR_pos : 0 < R := by
    have hr2_le : r / 2 ≤ R := le_csSup hS_bdd hr2_mem
    linarith
  have hS_neg : ∀ t ∈ S, -t ∈ S := by
    intro t ht
    have hneg : -EuclideanSpace.single (0 : Fin 1) t ∈ K := hsymm _ ht
    have hneg_eq : -EuclideanSpace.single (0 : Fin 1) t = EuclideanSpace.single 0 (-t) := by
      ext i
      fin_cases i
      simp
    rwa [hneg_eq] at hneg
  have hnR_mem : -R ∈ S := hS_neg R hR_mem
  have hS_eq : S = Set.Icc (-R) R := by
    ext t
    constructor
    · intro ht
      have h1 : t ≤ R := le_csSup hS_bdd ht
      have h2 : -t ≤ R := le_csSup hS_bdd (hS_neg t ht)
      exact ⟨by linarith, h1⟩
    · rintro ⟨ht1, ht2⟩
      let a : ℝ := (R - t) / (2 * R)
      let b : ℝ := (R + t) / (2 * R)
      have ha : 0 ≤ a := div_nonneg (by linarith) (by positivity)
      have hb : 0 ≤ b := div_nonneg (by linarith) (by positivity)
      have hab : a + b = 1 := by
        dsimp only [a, b]
        field_simp [hR_pos.ne']
        ring
      have hcomb :
          a • EuclideanSpace.single (0 : Fin 1) (-R) +
            b • EuclideanSpace.single (0 : Fin 1) R ∈ K :=
        hK.1 hnR_mem hR_mem ha hb hab
      have hcomb_eq :
          a • EuclideanSpace.single (0 : Fin 1) (-R) +
            b • EuclideanSpace.single (0 : Fin 1) R = EuclideanSpace.single 0 t := by
        apply e.injective
        have hs1 : e (EuclideanSpace.single (0 : Fin 1) (-R)) = -R := by simp [he_apply]
        have hs2 : e (EuclideanSpace.single (0 : Fin 1) R) = R := by simp [he_apply]
        have hs3 : e (EuclideanSpace.single (0 : Fin 1) t) = t := by simp [he_apply]
        rw [map_add, map_smul, map_smul, hs1, hs2, hs3, smul_eq_mul, smul_eq_mul]
        dsimp only [a, b]
        field_simp [hR_pos.ne']
        ring
      rwa [hcomb_eq] at hcomb
  have hK_pre : K = e ⁻¹' Set.Icc (-R) R := by
    ext x
    have hx_iff : x ∈ K ↔ x 0 ∈ S := by
      constructor
      · intro hx
        simpa [S, hsingle_eta x] using hx
      · intro hx
        simpa [S, hsingle_eta x] using hx
    rw [hx_iff, hS_eq]
    rfl
  have hP_pre : polarBody K = e ⁻¹' Set.Icc (-R⁻¹) R⁻¹ := by
    ext y
    simp only [Set.mem_preimage, he_apply, Set.mem_Icc]
    constructor
    · intro hy
      have h1 : inner ℝ (EuclideanSpace.single 0 R) y ≤ 1 := hy _ hR_mem
      have h2 : inner ℝ (EuclideanSpace.single 0 (-R)) y ≤ 1 := hy _ hnR_mem
      simp only [PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        PiLp.single_apply, if_true, RCLike.inner_apply, conj_trivial] at h1 h2
      have hub : y 0 ≤ R⁻¹ := by
        have hmul : R * y 0 ≤ R * R⁻¹ := by
          rw [mul_inv_cancel₀ hR_pos.ne']
          linarith
        exact le_of_mul_le_mul_left hmul hR_pos
      have hlb : -R⁻¹ ≤ y 0 := by
        have hmul : R * (-y 0) ≤ R * R⁻¹ := by
          rw [mul_inv_cancel₀ hR_pos.ne']
          linarith
        have hneg_le : -y 0 ≤ R⁻¹ := le_of_mul_le_mul_left hmul hR_pos
        linarith
      exact ⟨hlb, hub⟩
    · rintro ⟨hy1, hy2⟩ x hx
      have hx_mem : x 0 ∈ Set.Icc (-R) R := by
        rw [hK_pre] at hx
        exact hx
      rcases hx_mem with ⟨hx1, hx2⟩
      have hx_abs : |x 0| ≤ R := abs_le.mpr ⟨hx1, hx2⟩
      have hy_abs : |y 0| ≤ R⁻¹ := abs_le.mpr ⟨hy1, hy2⟩
      have hprod : y 0 * x 0 ≤ 1 := by
        calc
          y 0 * x 0 ≤ |y 0 * x 0| := le_abs_self _
          _ = |y 0| * |x 0| := abs_mul _ _
          _ ≤ R⁻¹ * R := mul_le_mul hy_abs hx_abs (abs_nonneg _) (inv_nonneg.mpr hR_pos.le)
          _ = 1 := inv_mul_cancel₀ hR_pos.ne'
      simpa [PiLp.inner_apply] using hprod
  have hvolK : volume K = ENNReal.ofReal (2 * R) := by
    rw [hK_pre, e.measurePreserving.measure_preimage measurableSet_Icc.nullMeasurableSet,
      Real.volume_Icc]
    ring_nf
  have hvolP : volume (polarBody K) = ENNReal.ofReal (2 * R⁻¹) := by
    rw [hP_pre, e.measurePreserving.measure_preimage measurableSet_Icc.nullMeasurableSet,
      Real.volume_Icc]
    ring_nf
  rw [hvolK, hvolP, ← ENNReal.ofReal_mul (by positivity)]
  have hfour : (2 * R) * (2 * R⁻¹) = 4 := by
    field_simp [hR_pos.ne']
    ring
  rw [hfour]
  norm_num

/-- Unconditional Mahler inequality in dimension `n = 1`. -/
private lemma mahler_one (K : Set (EuclideanSpace ℝ (Fin 1)))
    (hK : IsConvexBody K) (hsymm : ∀ x ∈ K, -x ∈ K) :
    (4 : ENNReal) ^ 1 / ((1 : ℕ).factorial : ENNReal) ≤
      volume K * volume (polarBody K) := by
  rw [mahler_one_eq K hK hsymm]
  simp

/-- Low-dimensional Mahler theorems (`2 ≤ n ≤ 3`): proved by Kurt Mahler (1939) for `n = 2` and
Hiroshi Iriyeh and Masataka Shibata (2020) for `n = 3`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))),
    2 ≤ n →
    n ≤ 3 →
    IsConvexBody K →
    (∀ x ∈ K, -x ∈ K) →
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K →
    IsConvexBody (polarBody K) →
    (∀ y ∈ polarBody K, -y ∈ polarBody K) →
    (4 : ENNReal) ^ n / (n.factorial : ENNReal) ≤ volume K * volume (polarBody K)

/-- High-dimensional Mahler volume-product conjecture (`4 ≤ n`). -/
def H2 : Prop :=
  ∀ (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))),
    4 ≤ n →
    IsConvexBody K →
    (∀ x ∈ K, -x ∈ K) →
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K →
    IsConvexBody (polarBody K) →
    (∀ y ∈ polarBody K, -y ∈ polarBody K) →
    (4 : ENNReal) ^ n / (n.factorial : ENNReal) ≤ volume K * volume (polarBody K)

theorem main : H1 → H2 → type_of% @OMA.S_wpc_mahler_conjecture.main := by
  intro h1 h2 n K hK hsymm
  cases n with
  | zero => exact mahler_zero K hK
  | succ m =>
    cases m with
    | zero => exact mahler_one K hK hsymm
    | succ k =>
      have hn2 : 2 ≤ k + 2 := by omega
      have h0 : (0 : EuclideanSpace ℝ (Fin (k + 2))) ∈ interior K :=
        zero_mem_interior_of_convexBody_symm hK hsymm
      have hP : IsConvexBody (polarBody K) := isConvexBody_polarBody hK hsymm
      have hPsymm : ∀ y ∈ polarBody K, -y ∈ polarBody K := polarBody_symm hsymm
      by_cases hle3 : k + 2 ≤ 3
      · exact h1 (k + 2) K hn2 hle3 hK hsymm h0 hP hPsymm
      · have hge4 : 4 ≤ k + 2 := by omega
        exact h2 (k + 2) K hge4 hK hsymm h0 hP hPsymm

end OMA.R_wpc_mahler_conjecture_R1
