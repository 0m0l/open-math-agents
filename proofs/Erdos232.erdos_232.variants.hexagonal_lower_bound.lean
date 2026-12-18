import FormalConjectures.ErdosProblems.«232»

/-! Hexagonal packing lower bound for m1. Discs of radius 1/2 centred at the lattice points
P(a,b) = (2a+b, sqrt3 b) are pairwise at distance at least 2 (since |P|^2 = 4(a^2+ab+b^2) >= 4),
so their union is unit-distance avoiding. Lattice points with |P| <= R-1 give disjoint discs inside
the ball of radius R, while their 2 x sqrt3 rectangular cells (found via floors) cover the ball of
radius R-4; comparing volumes gives density >= pi/(8 sqrt3) (1-4/R)^2, and the limsup comparison
plus le_csSup finishes. Reused from the incumbent: the lattice parametrisation, radius-1/2 discs,
the 2 x sqrt3 floor cells, the choice of points with norm <= R-1 and the covered radius R-4, the
limsup comparison with a tendsto lower bound, and the le_csSup / bounded-by-1 structure.
New: separation via the Eisenstein norm, finiteness via compact balls in the discrete Z x Z,
cells as preimages of boxes under the volume-preserving equivalence, Mathlib ball volume. -/

open scoped EuclideanGeometry
open MeasureTheory Filter Metric Real Set

namespace OMA

noncomputable def P (p : ℤ × ℤ) : ℝ² := !₂[2 * p.1 + p.2, √3 * p.2]

lemma nP (p : ℤ × ℤ) : ‖P p‖ = √((2 * p.1 + p.2) ^ 2 + 3 * p.2 ^ 2) := by
  simp [P, EuclideanSpace.norm_eq, Fin.sum_univ_two, mul_pow]

lemma sep {p q : ℤ × ℤ} (h : p ≠ q) : 2 ≤ dist (P p) (P q) := by
  have e : P p - P q = P (p - q) := by ext i; fin_cases i <;> simp [P] <;> ring
  rw [dist_eq_norm, e, nP, le_sqrt (by norm_num) (by positivity)]
  have h := sub_ne_zero.2 h
  generalize p - q = r at *
  obtain ⟨a, b⟩ := r
  simp only [ne_eq, Prod.mk_eq_zero, not_and_or] at h
  have : (4 : ℤ) ≤ (2 * a + b) ^ 2 + 3 * b ^ 2 := by
    have : 0 < a * a + a * b + b * b := by
      rcases h with h | h <;> nlinarith [sq_pos_of_ne_zero h, sq_nonneg (a + b)]
    nlinarith
  norm_num
  exact_mod_cast this

lemma fin (M : ℝ) : {p | ‖P p‖ ≤ M}.Finite :=
  (isCompact_closedBall (0 : ℤ × ℤ) M).finite_of_discrete.subset fun p (h : ‖P p‖ ≤ M) => by
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Int.norm_eq_abs, Int.norm_eq_abs]
    rw [nP] at h
    constructor <;> refine (abs_le_sqrt ?_).trans h <;> nlinarith [sq_nonneg ((p.1 : ℝ) + p.2)]

noncomputable def H : Set ℝ² := ⋃ p, ball (P p) (1 / 2)

lemma uda : Erdos214.UnitDistanceAvoiding H := by
  intro x hx y hy
  simp only [H, mem_iUnion, mem_ball] at hx hy
  obtain ⟨⟨p, hp⟩, q, hq⟩ := And.intro hx hy
  rcases eq_or_ne p q with rfl | h
  · exact (by linarith [dist_triangle_right x y (P p)] : dist x y < 1).ne
  · exact (by linarith [sep h, dist_triangle4 (P p) x y (P q), dist_comm x (P p)] : 1 < dist x y).ne'

lemma ub (A : Set ℝ²) (R : ℝ) : Erdos232.ballDensity A R ≤ 1 :=
  div_le_one_of_le₀ (ENNReal.toReal_mono measure_ball_lt_top.ne
    (measure_mono inter_subset_right)) ENNReal.toReal_nonneg

lemma main (R : ℝ) (hR : 4 < R) : π / (8 * √3) * (1 - 4 / R) ^ 2 ≤ Erdos232.ballDensity H R := by
  let S := (fin (R - 1)).toFinset
  let C : ℤ × ℤ → Set ℝ² := fun p => (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
    univ.pi ![Ico (P p 0) (P p 0 + 2), Ico (P p 1) (P p 1 + √3)]
  have h3 : 0 < √3 := by positivity
  have hs : (√3) ^ 2 = 3 := sq_sqrt (by norm_num)
  have l : ∑ p ∈ S, volume (ball (P p) (1 / 2)) ≤ volume (H ∩ ball 0 R) := by
    rw [← measure_biUnion_finset (fun p _ q _ h => ball_disjoint_ball (by linarith [sep h]))
      fun _ _ => measurableSet_ball]
    refine measure_mono (iUnion₂_subset fun p hp => subset_inter (subset_iUnion (fun p => ball (P p) (1 / 2)) p) (ball_subset_ball' ?_))
    have : ‖P p‖ ≤ R - 1 := (fin (R - 1)).mem_toFinset.1 hp
    rw [dist_zero_right]
    linarith
  have u : volume (ball (0 : ℝ²) (R - 4)) ≤ ∑ p ∈ S, volume (C p) := by
    refine (measure_mono fun x hx => ?_).trans (measure_biUnion_finset_le S C)
    rw [mem_ball_zero_iff] at hx
    have b1 := Int.floor_le (x 1 / √3)
    have b2 := Int.lt_floor_add_one (x 1 / √3)
    have a1 := Int.floor_le ((x 0 - ⌊x 1 / √3⌋) / 2)
    have a2 := Int.lt_floor_add_one ((x 0 - ⌊x 1 / √3⌋) / 2)
    rw [le_div_iff₀ h3] at b1
    rw [div_lt_iff₀ h3] at b2
    refine mem_iUnion₂.2 ⟨(⌊(x 0 - ⌊x 1 / √3⌋) / 2⌋, ⌊x 1 / √3⌋), (fin _).mem_toFinset.2 ?_, ?_⟩
    · have := norm_sub_norm_le (P (⌊(x 0 - ⌊x 1 / √3⌋) / 2⌋, ⌊x 1 / √3⌋)) x
      have : ‖P (⌊(x 0 - ⌊x 1 / √3⌋) / 2⌋, ⌊x 1 / √3⌋) - x‖ ≤ 3 := by
        rw [← dist_eq_norm, EuclideanSpace.dist_eq, sqrt_le_iff]
        simp [P, Fin.sum_univ_two, Real.dist_eq]
        nlinarith
      show ‖P _‖ ≤ R - 1
      linarith
    · simp [C, P, Fin.forall_fin_two]
      constructor <;> constructor <;> linarith
  simp [C, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _).measure_preimage_equiv, volume_pi_pi, Fin.prod_univ_two] at l u
  have l' := ENNReal.toReal_mono ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne l
  have u' := ENNReal.toReal_mono (by simp [ENNReal.mul_eq_top]) u
  simp [ENNReal.toReal_ofReal, h3.le, pi_pos.le, (by linarith : (0 : ℝ) ≤ R - 4)] at l' u'
  rw [Erdos232.ballDensity, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal pi_pos.le, le_div_iff₀ (by positivity)]
  have : (R - 4) ^ 2 * π / (2 * √3) ≤ S.card := by rw [div_le_iff₀ (by positivity)]; linarith
  calc _ = π / 4 * ((R - 4) ^ 2 * π / (2 * √3)) := by field_simp; ring
    _ ≤ π / 4 * S.card := by gcongr
    _ ≤ _ := by linarith

end OMA

theorem OMA.solution : type_of% @Erdos232.erdos_232.variants.hexagonal_lower_bound := by
  have t : Tendsto (fun R : ℝ => π / (8 * √3) * (1 - 4 / R) ^ 2) atTop (nhds (π / (8 * √3))) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (4 : ℝ))).div_atTop tendsto_id)).pow 2).const_mul (π / (8 * √3))
  refine (t.limsup_eq.symm.trans_le (limsup_le_limsup ((eventually_gt_atTop 4).mono OMA.main)
    t.isBoundedUnder_ge.isCoboundedUnder_le (isBoundedUnder_of ⟨1, OMA.ub _⟩))).trans
    (le_csSup ⟨1, ?_⟩ ⟨OMA.H, (isOpen_iUnion fun _ => isOpen_ball).measurableSet.nullMeasurableSet,
      OMA.uda, rfl⟩)
  rintro _ ⟨A, -, -, rfl⟩
  exact limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun R =>
    div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (.of_forall (OMA.ub A))
