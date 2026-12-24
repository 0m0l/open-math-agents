import OMAStatements.S_mo_380035

/-!
# Counterexample to greedy disk cutting on a 2:1 ellipse

For the compact convex region `R = {(x, y) : x^2 / 4 + y^2 ≤ s^2}` of unit area
(`s = (√(2π))⁻¹`) and `n = 2`, the largest inscribed disk in `R` is uniquely the
center disk `closedBall 0 s`. Any second disk disjoint from its interior has radius
at most `s / 2`, so every greedy run removes area at most `(5 / 8)`. In contrast,
two symmetric disks of radius `(4 / 5) s` centered at `(± (4 / 5) s, 0)` lie inside `R`
with disjoint interiors and remove area `16 / 25 > 5 / 8`.
-/

namespace OMA.Proof_mo_380035

open MeasureTheory Metric Real OMA.S_mo_380035

abbrev E2 := EuclideanSpace ℝ (Fin 2)

def pt (x y : ℝ) : E2 := WithLp.toLp 2 ![x, y]

@[simp] lemma pt_zero (x y : ℝ) : pt x y 0 = x := rfl
@[simp] lemma pt_one (x y : ℝ) : pt x y 1 = y := rfl

lemma dist_sq_eq (p q : E2) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

lemma norm_sq_eq (p : E2) : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
  have h := dist_sq_eq p 0
  rw [dist_zero_right] at h
  simpa using h

lemma mem_closedBall_iff_sq (c x : E2) {r : ℝ} (hr : 0 ≤ r) :
    x ∈ closedBall c r ↔ (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2 ≤ r ^ 2 := by
  rw [mem_closedBall, dist_comm, ← sq_le_sq₀ dist_nonneg hr, dist_sq_eq]
  constructor <;> intro h <;> linarith

noncomputable def s : ℝ := (Real.sqrt (2 * Real.pi))⁻¹

lemma s_pos : 0 < s := by
  dsimp [s]
  positivity

lemma s_sq : 2 * s ^ 2 * Real.pi = 1 := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  dsimp [s]
  rw [inv_pow, Real.sq_sqrt hpi.le]
  field_simp

noncomputable def L : E2 →ₗ[ℝ] E2 where
  toFun v := pt (2 * s * v 0) (s * v 1)
  map_add' u v := by
    ext i
    fin_cases i <;> simp [pt] <;> ring
  map_smul' c v := by
    ext i
    fin_cases i <;> simp [pt] <;> ring

lemma L_apply_zero (v : E2) : L v 0 = 2 * s * v 0 := rfl
lemma L_apply_one (v : E2) : L v 1 = s * v 1 := rfl

lemma det_L : LinearMap.det L = 2 * s ^ 2 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix b b L 0 0 = 2 * s := by
    rw [LinearMap.toMatrix_apply]
    simp [b, L_apply_zero]
  have h01 : LinearMap.toMatrix b b L 0 1 = 0 := by
    rw [LinearMap.toMatrix_apply]
    simp [b, L_apply_zero]
  have h10 : LinearMap.toMatrix b b L 1 0 = 0 := by
    rw [LinearMap.toMatrix_apply]
    simp [b, L_apply_one]
  have h11 : LinearMap.toMatrix b b L 1 1 = s := by
    rw [LinearMap.toMatrix_apply]
    simp [b, L_apply_one]
  rw [h00, h01, h10, h11]
  ring

noncomputable def R : Set E2 := L '' closedBall 0 1

lemma R_compact : IsCompact R :=
  (isCompact_closedBall (0 : E2) 1).image L.continuous_of_finiteDimensional

lemma R_convex : Convex ℝ R :=
  (convex_closedBall (0 : E2) 1).linear_image L

lemma R_volume : volume R = 1 := by
  dsimp [R]
  rw [Measure.addHaar_image_linearMap, EuclideanSpace.volume_closedBall_fin_two, det_L]
  have hpos : 0 < 2 * s ^ 2 := by have := s_pos; positivity
  rw [abs_of_pos hpos, ENNReal.ofReal_one, one_pow, one_mul,
    ← ENNReal.ofReal_mul hpos.le, s_sq, ENNReal.ofReal_one]

lemma mem_R_iff (p : E2) : p ∈ R ↔ (p 0) ^ 2 / 4 + (p 1) ^ 2 ≤ s ^ 2 := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [mem_closedBall_iff_sq _ _ zero_le_one] at hv
    simp only [PiLp.zero_apply, sub_zero, one_pow] at hv
    rw [L_apply_zero, L_apply_one]
    have hcalc : (2 * s * v 0) ^ 2 / 4 + (s * v 1) ^ 2 = s ^ 2 * ((v 0) ^ 2 + (v 1) ^ 2) := by ring
    rw [hcalc]
    exact mul_le_of_le_one_right (sq_nonneg s) hv
  · intro hp
    have hs0 : s ≠ 0 := s_pos.ne'
    refine ⟨pt (p 0 / (2 * s)) (p 1 / s), ?_, ?_⟩
    · rw [mem_closedBall_iff_sq _ _ zero_le_one]
      simp only [PiLp.zero_apply, sub_zero, pt_zero, pt_one, one_pow]
      have hcalc : (p 0 / (2 * s)) ^ 2 + (p 1 / s) ^ 2 = ((p 0) ^ 2 / 4 + (p 1) ^ 2) / s ^ 2 := by
        field_simp
        ring
      rw [hcalc]
      exact (div_le_one (sq_pos_of_pos s_pos)).mpr hp
    · ext i
      fin_cases i
      · simp [L_apply_zero, pt_zero]
        field_simp
      · simp [L_apply_one, pt_one]
        field_simp

lemma disk_in_R_bound {c : E2} {r : ℝ} (hr : 0 < r) (hsub : closedBall c r ⊆ R) :
    (c 0) ^ 2 / 4 + (c 1) ^ 2 + r ^ 2 ≤ s ^ 2 := by
  have hplus : pt (c 0) (c 1 + r) ∈ R := by
    apply hsub
    rw [mem_closedBall_iff_sq _ _ hr.le]
    simp only [pt_zero, pt_one, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_sub_cancel_left, zero_add, le_refl]
  have hminus : pt (c 0) (c 1 - r) ∈ R := by
    apply hsub
    rw [mem_closedBall_iff_sq _ _ hr.le]
    simp only [pt_zero, pt_one, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add]
    nlinarith
  rw [mem_R_iff] at hplus hminus
  simp only [pt_zero, pt_one] at hplus hminus
  nlinarith

lemma disk_in_R_radius_le {c : E2} {r : ℝ} (hr : 0 < r) (hsub : closedBall c r ⊆ R) : r ≤ s := by
  have hb := disk_in_R_bound hr hsub
  have hsq : r ^ 2 ≤ s ^ 2 := by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]
  nlinarith [s_pos]

lemma disk_in_R_eq_center {c : E2} (hsub : closedBall c s ⊆ R) : c = 0 := by
  have hb := disk_in_R_bound s_pos hsub
  have hc0 : c 0 = 0 := by nlinarith [sq_nonneg (c 1)]
  have hc1 : c 1 = 0 := by nlinarith [sq_nonneg (c 0)]
  ext i
  fin_cases i <;> simp [hc0, hc1]

lemma ball_zero_s_subset_R : closedBall (0 : E2) s ⊆ R := by
  intro x hx
  rw [mem_closedBall_iff_sq _ _ s_pos.le] at hx
  rw [mem_R_iff]
  simp only [PiLp.zero_apply, sub_zero] at hx
  nlinarith [sq_nonneg (x 0)]

lemma second_disk_bound {c : E2} {r : ℝ} (hr : 0 < r) (hsub : closedBall c r ⊆ R)
    (hdist : s + r ≤ dist (0 : E2) c) : r ≤ s / 2 := by
  have hrs : r ≤ s := disk_in_R_radius_le hr hsub
  let t : ℝ := |c 0|
  have ht : 0 ≤ t := abs_nonneg _
  have ht2 : t ^ 2 = (c 0) ^ 2 := sq_abs _
  have h1 : (t + r) ^ 2 / 4 + (c 1) ^ 2 ≤ s ^ 2 := by
    by_cases hc0 : 0 ≤ c 0
    · have hp : pt (c 0 + r) (c 1) ∈ R := by
        apply hsub
        rw [mem_closedBall_iff_sq _ _ hr.le]
        simp
      rw [mem_R_iff] at hp
      simpa [t, abs_of_nonneg hc0] using hp
    · have hc0' : c 0 < 0 := lt_of_not_ge hc0
      have hp : pt (c 0 - r) (c 1) ∈ R := by
        apply hsub
        rw [mem_closedBall_iff_sq _ _ hr.le]
        simp
      rw [mem_R_iff] at hp
      simp only [pt_zero, pt_one] at hp
      have hsqeq : (t + r) ^ 2 = (c 0 - r) ^ 2 := by
        rw [show t = -c 0 from abs_of_neg hc0']
        ring
      rwa [hsqeq]
  have hts : 0 ≤ 2 * s - r - t := by
    have htr2 : (t + r) ^ 2 ≤ (2 * s) ^ 2 := by nlinarith [sq_nonneg (c 1)]
    nlinarith [s_pos]
  have h2 : (s + r) ^ 2 ≤ t ^ 2 + (c 1) ^ 2 := by
    have hsq : (s + r) ^ 2 ≤ dist (0 : E2) c ^ 2 :=
      sq_le_sq₀ (by linarith [s_pos]) dist_nonneg |>.mpr hdist
    rw [dist_sq_eq] at hsq
    simp only [PiLp.zero_apply, zero_sub, neg_sq] at hsq
    linarith [ht2]
  have hprod : 0 ≤ (2 * s - r - t) * (6 * s - 5 * r + 3 * t) :=
    mul_nonneg hts (by linarith [s_pos])
  nlinarith [s_pos, h1, h2, hprod]

lemma ball_greedy1_subset_R : closedBall (pt (3 / 2 * s) 0) (s / 2) ⊆ R := by
  intro x hx
  rw [mem_closedBall_iff_sq _ _ (by linarith [s_pos])] at hx
  rw [mem_R_iff]
  simp only [pt_zero, pt_one, sub_zero] at hx
  nlinarith [sq_nonneg (x 0 - 2 * s)]

lemma ball_opt_neg_subset_R : closedBall (pt (-4 / 5 * s) 0) (4 / 5 * s) ⊆ R := by
  intro x hx
  rw [mem_closedBall_iff_sq _ _ (by linarith [s_pos])] at hx
  rw [mem_R_iff]
  simp only [pt_zero, pt_one, sub_zero] at hx
  nlinarith [sq_nonneg (x 0 + 16 / 15 * s), sq_nonneg s]

lemma ball_opt_pos_subset_R : closedBall (pt (4 / 5 * s) 0) (4 / 5 * s) ⊆ R := by
  intro x hx
  rw [mem_closedBall_iff_sq _ _ (by linarith [s_pos])] at hx
  rw [mem_R_iff]
  simp only [pt_zero, pt_one, sub_zero] at hx
  nlinarith [sq_nonneg (x 0 - 16 / 15 * s), sq_nonneg s]

end OMA.Proof_mo_380035

theorem OMA.solution : type_of% @OMA.S_mo_380035.main := by
  classical
  refine ⟨OMA.Proof_mo_380035.R, OMA.Proof_mo_380035.R_compact,
    OMA.Proof_mo_380035.R_convex, OMA.Proof_mo_380035.R_volume, 2, ?_, ?_⟩
  · let cs_g : ℕ → OMA.Proof_mo_380035.E2 :=
      fun k => if k = 0 then 0 else OMA.Proof_mo_380035.pt (3 / 2 * OMA.Proof_mo_380035.s) 0
    let rs_g : ℕ → ℝ :=
      fun k => if k = 0 then OMA.Proof_mo_380035.s else OMA.Proof_mo_380035.s / 2
    refine ⟨cs_g, rs_g, fun k hk => ?_⟩
    interval_cases k
    · refine ⟨⟨OMA.Proof_mo_380035.s_pos, OMA.Proof_mo_380035.ball_zero_s_subset_R,
        fun i hi => by omega⟩, fun c r hcr => ?_⟩
      exact OMA.Proof_mo_380035.disk_in_R_radius_le hcr.1 hcr.2.1
    · refine ⟨⟨by dsimp [rs_g]; linarith [OMA.Proof_mo_380035.s_pos],
        OMA.Proof_mo_380035.ball_greedy1_subset_R, fun i hi => ?_⟩, fun c r hcr => ?_⟩
      · have hi0 : i = 0 := by omega
        subst hi0
        have hd : dist (0 : OMA.Proof_mo_380035.E2)
            (OMA.Proof_mo_380035.pt (3 / 2 * OMA.Proof_mo_380035.s) 0) =
            3 / 2 * OMA.Proof_mo_380035.s := by
          rw [dist_zero_left, ← sq_eq_sq₀ (norm_nonneg _) (by linarith [OMA.Proof_mo_380035.s_pos]),
            OMA.Proof_mo_380035.norm_sq_eq]
          simp
        dsimp [cs_g, rs_g]
        linarith
      · have hdist := hcr.2.2 0 (by omega)
        dsimp [cs_g, rs_g] at hdist
        exact OMA.Proof_mo_380035.second_disk_bound hcr.1 hcr.2.1 hdist
  · let cs' : ℕ → OMA.Proof_mo_380035.E2 :=
      fun k => if k = 0 then OMA.Proof_mo_380035.pt (-4 / 5 * OMA.Proof_mo_380035.s) 0
               else OMA.Proof_mo_380035.pt (4 / 5 * OMA.Proof_mo_380035.s) 0
    let rs' : ℕ → ℝ := fun _ => 4 / 5 * OMA.Proof_mo_380035.s
    refine ⟨cs', rs', fun k hk => ?_, ?_⟩
    · interval_cases k
      · exact ⟨by dsimp [rs']; linarith [OMA.Proof_mo_380035.s_pos],
          OMA.Proof_mo_380035.ball_opt_neg_subset_R, fun i hi => by omega⟩
      · refine ⟨by dsimp [rs']; linarith [OMA.Proof_mo_380035.s_pos],
          OMA.Proof_mo_380035.ball_opt_pos_subset_R, fun i hi => ?_⟩
        have hi0 : i = 0 := by omega
        subst hi0
        have hd : dist (OMA.Proof_mo_380035.pt (-4 / 5 * OMA.Proof_mo_380035.s) 0)
            (OMA.Proof_mo_380035.pt (4 / 5 * OMA.Proof_mo_380035.s) 0) =
            8 / 5 * OMA.Proof_mo_380035.s := by
          rw [← sq_eq_sq₀ dist_nonneg (by linarith [OMA.Proof_mo_380035.s_pos]),
            OMA.Proof_mo_380035.dist_sq_eq]
          simp
          ring
        dsimp [cs', rs']
        linarith
    · intro cs rs hg
      have hg0 := hg 0 (by omega)
      have hg1 := hg 1 (by omega)
      have hrs0_le : rs 0 ≤ OMA.Proof_mo_380035.s :=
        OMA.Proof_mo_380035.disk_in_R_radius_le hg0.1.1 hg0.1.2.1
      have hrs0_ge : OMA.Proof_mo_380035.s ≤ rs 0 :=
        hg0.2 0 OMA.Proof_mo_380035.s
          ⟨OMA.Proof_mo_380035.s_pos, OMA.Proof_mo_380035.ball_zero_s_subset_R,
            fun i hi => by omega⟩
      have hrs0 : rs 0 = OMA.Proof_mo_380035.s := le_antisymm hrs0_le hrs0_ge
      have hcs0 : cs 0 = 0 := by
        apply OMA.Proof_mo_380035.disk_in_R_eq_center
        rw [← hrs0]
        exact hg0.1.2.1
      have hdist1 : OMA.Proof_mo_380035.s + rs 1 ≤ dist (0 : OMA.Proof_mo_380035.E2) (cs 1) := by
        have h := hg1.1.2.2 0 (by omega)
        rwa [hrs0, hcs0] at h
      have hrs1_le : rs 1 ≤ OMA.Proof_mo_380035.s / 2 :=
        OMA.Proof_mo_380035.second_disk_bound hg1.1.1 hg1.1.2.1 hdist1
      have hrs1_pos : 0 < rs 1 := hg1.1.1
      simp only [OMA.S_mo_380035.takenOff, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add]
      have hsq1 : rs 1 ^ 2 ≤ (OMA.Proof_mo_380035.s / 2) ^ 2 := by
        nlinarith [OMA.Proof_mo_380035.s_pos]
      have hpi : 0 < Real.pi := Real.pi_pos
      have hs : 0 < OMA.Proof_mo_380035.s := OMA.Proof_mo_380035.s_pos
      have hlin : OMA.Proof_mo_380035.s ^ 2 + rs 1 ^ 2 <
          (4 / 5 * OMA.Proof_mo_380035.s) ^ 2 + (4 / 5 * OMA.Proof_mo_380035.s) ^ 2 := by
        nlinarith
      rw [hrs0]
      dsimp [rs']
      calc Real.pi * OMA.Proof_mo_380035.s ^ 2 + Real.pi * rs 1 ^ 2
          = Real.pi * (OMA.Proof_mo_380035.s ^ 2 + rs 1 ^ 2) := by ring
        _ < Real.pi * ((4 / 5 * OMA.Proof_mo_380035.s) ^ 2 +
            (4 / 5 * OMA.Proof_mo_380035.s) ^ 2) := mul_lt_mul_of_pos_left hlin hpi
        _ = Real.pi * (4 / 5 * OMA.Proof_mo_380035.s) ^ 2 +
            Real.pi * (4 / 5 * OMA.Proof_mo_380035.s) ^ 2 := by ring
