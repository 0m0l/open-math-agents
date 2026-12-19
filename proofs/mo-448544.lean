import OMAStatements.S_mo_448544
import Mathlib

/-! Disproof of mo-448544: for convex f with locally Lipschitz gradient, Statement 1 implies
Statement 3 (discrete gradient paths have uniformly bounded length). Geometry after
Manselli-Pucci and Daniilidis-David-Durand-Cartagena-Lemenant (self-contracted curves), with the
mean width replaced by a finite net of support directions. -/

open RealInnerProductSpace Metric

namespace OMA.P_mo_448544

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Two unit vectors at distance `< 1` have inner product `> 1/2`. -/
theorem inner_gt_half_of_close {s t : E} (hs : ‖s‖ = 1) (ht : ‖t‖ = 1) (h : ‖s - t‖ < 1) :
    1 / 2 < ⟪s, t⟫ := by
  have h1 := norm_sub_sq_real s t
  rw [hs, ht] at h1
  have h0 := norm_nonneg (s - t)
  have h2 : ‖s - t‖ ^ 2 < 1 := by nlinarith
  nlinarith

open Classical in
/-- One representative of `S` in the ball `ball c (1/2)` (or `0`). -/
noncomputable def rep (S : Set E) (c : E) : E :=
  if h : ∃ s ∈ S, dist s c < 1 / 2 then h.choose else 0

/-- Hemisphere lemma (after Daniilidis–David–Durand-Cartagena–Lemenant, Lemma 3.2), with the
packing count replaced by a finite cover of the unit sphere. -/
theorem hemi : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ ∀ S : Set E, (∀ s ∈ S, ‖s‖ = 1) →
    (∀ s ∈ S, ∀ t ∈ S, -η ≤ ⟪s, t⟫) → ∃ ζ : E, ‖ζ‖ ≤ 1 ∧ ∀ s ∈ S, η ≤ ⟪ζ, s⟫ := by
  obtain ⟨t, -, htf, hcov⟩ := finite_cover_balls_of_compact (isCompact_sphere (0 : E) 1)
    (by norm_num : (0 : ℝ) < 1 / 2)
  set T := htf.toFinset with hT
  set P : ℝ := (T.card : ℝ) with hP
  have hP0 : 0 ≤ P := Nat.cast_nonneg _
  refine ⟨1 / (4 * (P + 1)), by positivity, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  intro S hS hpair
  have hr_norm : ∀ c, ‖rep S c‖ ≤ 1 := by
    intro c
    unfold rep
    split_ifs with h
    · exact (hS _ h.choose_spec.1).le
    · simp
  have hr_inner : ∀ c, ∀ s ∈ S, -(1 / (4 * (P + 1))) ≤ ⟪rep S c, s⟫ := by
    intro c s hs
    unfold rep
    split_ifs with h
    · exact hpair _ h.choose_spec.1 s hs
    · simp only [inner_zero_left, Left.neg_nonpos_iff]; positivity
  refine ⟨(1 / (P + 1)) • ∑ c ∈ T, rep S c, ?_, ?_⟩
  · rw [norm_smul]
    have h1 : ‖∑ c ∈ T, rep S c‖ ≤ P := by
      calc ‖∑ c ∈ T, rep S c‖ ≤ ∑ c ∈ T, ‖rep S c‖ := norm_sum_le _ _
        _ ≤ ∑ c ∈ T, (1 : ℝ) := Finset.sum_le_sum (fun c _ => hr_norm c)
        _ = P := by simp [hP]
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    linarith
  · intro s hs
    have hs_sph : s ∈ sphere (0 : E) 1 := by simpa using hS s hs
    obtain ⟨c, hcT, hsc⟩ := Set.mem_iUnion₂.mp (hcov hs_sph)
    have hex : ∃ s ∈ S, dist s c < 1 / 2 := ⟨s, hs, hsc⟩
    have hrc : rep S c = hex.choose := by unfold rep; rw [dif_pos hex]
    have hc_big : 1 / 2 < ⟪rep S c, s⟫ := by
      rw [hrc]
      apply inner_gt_half_of_close (hS _ hex.choose_spec.1) (hS s hs)
      have h1 := hex.choose_spec.2
      have h2 : dist s c < 1 / 2 := hsc
      rw [← dist_eq_norm]
      calc dist hex.choose s ≤ dist hex.choose c + dist s c := dist_triangle_right _ _ _
        _ < 1 := by linarith
    have hcT' : c ∈ T := by simpa [hT] using hcT
    have hsum : ⟪rep S c, s⟫ + 1 / (4 * (P + 1)) ≤
        ∑ c' ∈ T, (⟪rep S c', s⟫ + 1 / (4 * (P + 1))) :=
      Finset.single_le_sum (f := fun c' => ⟪rep S c', s⟫ + 1 / (4 * (P + 1)))
        (fun c' _ => by have := hr_inner c' s hs; linarith) hcT'
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← hP] at hsum
    rw [real_inner_smul_left, sum_inner]
    have hPq : P * (1 / (4 * (P + 1))) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith
    have hηpos : 0 ≤ 1 / (4 * (P + 1)) := by positivity
    have key : 1 / 4 ≤ ∑ c' ∈ T, ⟪rep S c', s⟫ := by linarith
    calc 1 / (4 * (P + 1)) = (1 / (P + 1)) * (1 / 4) := by field_simp
      _ ≤ (1 / (P + 1)) * ∑ c' ∈ T, ⟪rep S c', s⟫ := by gcongr

/-- If `‖y - z‖ ≤ ‖x - z‖` then `y - x` and `z - x` make a non-obtuse angle. -/
theorem inner_nonneg_of_dist {x y z : E} (h : ‖y - z‖ ≤ ‖x - z‖) : 0 ≤ ⟪y - x, z - x⟫ := by
  have e : y - z = (y - x) - (z - x) := by abel
  have e2 : x - z = -(z - x) := by abel
  rw [e, e2, norm_neg] at h
  have h2 : ‖(y - x) - (z - x)‖ ^ 2 ≤ ‖z - x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [norm_sub_sq_real] at h2
  nlinarith [sq_nonneg ‖y - x‖]

/-- Far tail points seen from `x0` make an angle at most slightly obtuse (DDDL Step 3–4). -/
theorem far_pair {x x0 y z : E} {d δ : ℝ} (hδ : 0 < δ) (hδ' : 8 * δ ≤ 1)
    (hb : ‖x - x0‖ = 2 / 3 * d) (hy : d ≤ 12 * δ * ‖y - x0‖) (hz : d ≤ 12 * δ * ‖z - x0‖)
    (h0 : 0 ≤ ⟪y - x, z - x⟫) :
    -(24 * δ) * (‖y - x0‖ * ‖z - x0‖) ≤ ⟪y - x0, z - x0⟫ := by
  have e1 : y - x0 = (y - x) + (x - x0) := by abel
  have e2 : z - x0 = (z - x) + (x - x0) := by abel
  have hid : ⟪y - x0, z - x0⟫ = ⟪y - x, z - x⟫ + ⟪y - x0, x - x0⟫ + ⟪x - x0, z - x0⟫
      - ⟪x - x0, x - x0⟫ := by
    rw [e1, e2]
    simp only [inner_add_left, inner_add_right]
    ring
  rw [hid, real_inner_self_eq_norm_sq, hb]
  set p := ‖y - x0‖
  set q := ‖z - x0‖
  have hp : 0 ≤ p := norm_nonneg _
  have hq : 0 ≤ q := norm_nonneg _
  have i1 : -(p * (2 / 3 * d)) ≤ ⟪y - x0, x - x0⟫ := by
    have := neg_abs_le ⟪y - x0, x - x0⟫
    have := abs_real_inner_le_norm (y - x0) (x - x0)
    rw [hb] at this; linarith
  have i2 : -((2 / 3 * d) * q) ≤ ⟪x - x0, z - x0⟫ := by
    have := neg_abs_le ⟪x - x0, z - x0⟫
    have := abs_real_inner_le_norm (x - x0) (z - x0)
    rw [hb] at this; linarith
  have hbp : 2 / 3 * d ≤ 8 * δ * p := by linarith
  have hbq : 2 / 3 * d ≤ 8 * δ * q := by linarith
  have hb0 : 0 ≤ 2 / 3 * d := by
    have := norm_nonneg (x - x0); rw [hb] at this; exact this
  have j1 : p * (2 / 3 * d) ≤ p * (8 * δ * q) := mul_le_mul_of_nonneg_left hbq hp
  have j2 : (2 / 3 * d) * q ≤ (8 * δ * p) * q := mul_le_mul_of_nonneg_right hbp hq
  have j3 : (2 / 3 * d) ^ 2 ≤ (8 * δ * p) * (8 * δ * q) := by
    rw [sq]; exact mul_le_mul hbp hbq hb0 (by positivity)
  have j4 : (8 * δ * p) * (8 * δ * q) ≤ 8 * δ * (p * q) := by
    have : 0 ≤ 8 * δ * (p * q) := by positivity
    nlinarith
  nlinarith

/-- One step of the self-contracted geometry: a direction `w` that separates the tail
from the point `x0 = x + (2/3)(x' - x)` with a uniform angular margin. -/
theorem step_dir {η : ℝ} (hη : 0 < η) (hη4 : η ≤ 1 / 4)
    (hH : ∀ S : Set E, (∀ s ∈ S, ‖s‖ = 1) → (∀ s ∈ S, ∀ t ∈ S, -η ≤ ⟪s, t⟫) →
      ∃ ζ : E, ‖ζ‖ ≤ 1 ∧ ∀ s ∈ S, η ≤ ⟪ζ, s⟫)
    (x' x : E) (hd : 0 < ‖x' - x‖) (T : Set E)
    (F1 : ∀ y ∈ T, ‖x - y‖ ≤ ‖x' - y‖) (F2 : ∀ y ∈ T, ∀ z ∈ T, 0 ≤ ⟪y - x, z - x⟫) :
    ∃ w : E, ‖w‖ ≤ 2 ∧ (1 - η / 24) * ‖x' - x‖ ≤ ⟪w, x' - x⟫ ∧
      ∀ y ∈ T, ⟪w, y - (x + (2 / 3 : ℝ) • (x' - x))⟫ ≤
        -(η / 24 * η) * ‖y - (x + (2 / 3 : ℝ) • (x' - x))‖ := by
  set a := x' - x with ha
  set d := ‖a‖ with hd_def
  set x0 := x + (2 / 3 : ℝ) • a with hx0
  set δ := η / 24 with hδ
  have hδpos : 0 < δ := by positivity
  have hδ8 : 8 * δ ≤ 1 := by rw [hδ]; linarith
  have hF1 : ∀ y ∈ T, ⟪a, y - x0⟫ ≤ -(d ^ 2 / 6) := by
    intro y hy
    have h1 := F1 y hy
    have h2 : ‖x - y‖ ^ 2 ≤ ‖x' - y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have e : x' - y = a + (x - y) := by rw [ha]; abel
    rw [e, norm_add_sq_real] at h2
    have e2 : y - x0 = -(x - y) - (2 / 3 : ℝ) • a := by rw [hx0]; abel
    rw [e2, inner_sub_right, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    nlinarith
  have hbx : ‖x - x0‖ = 2 / 3 * d := by
    rw [hx0, show x - (x + (2 / 3 : ℝ) • a) = -((2 / 3 : ℝ) • a) by abel, norm_neg, norm_smul,
      hd_def]
    norm_num
  set S : Set E := {s | ∃ y ∈ T, d ≤ 12 * δ * ‖y - x0‖ ∧ s = ‖y - x0‖⁻¹ • (y - x0)} with hS
  have hfar_pos : ∀ y, d ≤ 12 * δ * ‖y - x0‖ → 0 < ‖y - x0‖ := by
    intro y hy
    by_contra hneg
    have hneg' := not_lt.mp hneg
    have : ‖y - x0‖ = 0 := le_antisymm hneg' (norm_nonneg _)
    rw [this] at hy; linarith
  obtain ⟨ζ, hζ1, hζ⟩ := hH S (by
      rintro s ⟨y, -, hy, rfl⟩
      have hp := hfar_pos y hy
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hp.ne'])
    (by
      rintro s ⟨y, hyT, hy, rfl⟩ t ⟨z, hzT, hz, rfl⟩
      have hp := hfar_pos y hy
      have hq := hfar_pos z hz
      have hfar := far_pair hδpos hδ8 hbx hy hz (F2 y hyT z hzT)
      rw [real_inner_smul_left, real_inner_smul_right]
      calc -η = (‖y - x0‖⁻¹ * ‖z - x0‖⁻¹) * (-(24 * δ) * (‖y - x0‖ * ‖z - x0‖)) := by
            rw [hδ]; field_simp
        _ ≤ (‖y - x0‖⁻¹ * ‖z - x0‖⁻¹) * ⟪y - x0, z - x0⟫ := by gcongr
        _ = ‖y - x0‖⁻¹ * (‖z - x0‖⁻¹ * ⟪y - x0, z - x0⟫) := by ring)
  refine ⟨d⁻¹ • a - δ • ζ, ?_, ?_, ?_⟩
  · calc ‖d⁻¹ • a - δ • ζ‖ ≤ ‖d⁻¹ • a‖ + ‖δ • ζ‖ := norm_sub_le _ _
      _ = 1 + δ * ‖ζ‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_norm,
            abs_of_pos hδpos, inv_mul_cancel₀ hd.ne']
      _ ≤ 2 := by nlinarith
  · rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have h1 : ⟪ζ, a⟫ ≤ d := by
      have := real_inner_le_norm ζ a
      nlinarith [norm_nonneg ζ]
    have h2 : d⁻¹ * d ^ 2 = d := by field_simp
    rw [h2]
    nlinarith
  · intro y hy
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    have hA : d⁻¹ * ⟪a, y - x0⟫ ≤ -(d / 6) := by
      have := hF1 y hy
      have hdi : 0 < d⁻¹ := inv_pos.2 hd
      calc d⁻¹ * ⟪a, y - x0⟫ ≤ d⁻¹ * (-(d ^ 2 / 6)) := by gcongr
        _ = -(d / 6) := by field_simp
    have hY := norm_nonneg (y - x0)
    by_cases hfar : d ≤ 12 * δ * ‖y - x0‖
    · have hp := hfar_pos y hfar
      have hz := hζ _ ⟨y, hy, hfar, rfl⟩
      rw [real_inner_smul_right] at hz
      have hz' : η * ‖y - x0‖ ≤ ⟪ζ, y - x0⟫ := by
        have := mul_le_mul_of_nonneg_left hz hY
        rwa [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul, mul_comm] at this
      nlinarith
    · rw [not_le] at hfar
      have hz : -‖y - x0‖ ≤ ⟪ζ, y - x0⟫ := by
        have := neg_abs_le ⟪ζ, y - x0⟫
        have := abs_real_inner_le_norm ζ (y - x0)
        nlinarith
      have : δ * η * ‖y - x0‖ ≤ δ * ‖y - x0‖ := by
        have : 0 ≤ δ * ‖y - x0‖ := by positivity
        nlinarith
      nlinarith

/-- A finite net of the ball of radius `2`. -/
theorem net_exists (ε : ℝ) (hε : 0 < ε) :
    ∃ Nt : Finset E, ∀ w : E, ‖w‖ ≤ 2 → ∃ u ∈ Nt, ‖w - u‖ < ε := by
  obtain ⟨t, -, htf, hcov⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : E) 2) hε
  refine ⟨htf.toFinset, fun w hw => ?_⟩
  have hw' : w ∈ closedBall (0 : E) 2 := by simpa using hw
  obtain ⟨u, hut, hwu⟩ := Set.mem_iUnion₂.mp (hcov hw')
  exact ⟨u, by simpa using hut, by rw [← dist_eq_norm]; exact hwu⟩

/-- The per-step drop of the potential, with a direction from a fixed finite net. -/
theorem step_u {η : ℝ} (hη : 0 < η) (hη4 : η ≤ 1 / 4)
    (hH : ∀ S : Set E, (∀ s ∈ S, ‖s‖ = 1) → (∀ s ∈ S, ∀ t ∈ S, -η ≤ ⟪s, t⟫) →
      ∃ ζ : E, ‖ζ‖ ≤ 1 ∧ ∀ s ∈ S, η ≤ ⟪ζ, s⟫)
    (Nt : Finset E) (hNt : ∀ w : E, ‖w‖ ≤ 2 → ∃ u ∈ Nt, ‖w - u‖ < η / 24 * η / 2)
    (x' x : E) (hd : 0 < ‖x' - x‖) (T : Set E)
    (F1 : ∀ y ∈ T, ‖x - y‖ ≤ ‖x' - y‖) (F2 : ∀ y ∈ T, ∀ z ∈ T, 0 ≤ ⟪y - x, z - x⟫) :
    ∃ u ∈ Nt, ∀ y ∈ T, ⟪u, y⟫ ≤ ⟪u, x'⟫ - ‖x' - x‖ / 6 := by
  obtain ⟨w, hw2, hwa, hwT⟩ := step_dir hη hη4 hH x' x hd T F1 F2
  obtain ⟨u, huN, hwu⟩ := hNt w hw2
  refine ⟨u, huN, fun y hy => ?_⟩
  set a := x' - x with ha
  set x0 := x + (2 / 3 : ℝ) • a with hx0
  have hY := norm_nonneg (y - x0)
  have hεpos : 0 ≤ η / 24 * η / 2 := by positivity
  have h1 : ⟪u, y - x0⟫ ≤ 0 := by
    have e : ⟪u, y - x0⟫ = ⟪w, y - x0⟫ - ⟪w - u, y - x0⟫ := by rw [inner_sub_left]; ring
    have := neg_abs_le ⟪w - u, y - x0⟫
    have h3 := abs_real_inner_le_norm (w - u) (y - x0)
    have h4 : ‖w - u‖ * ‖y - x0‖ ≤ (η / 24 * η / 2) * ‖y - x0‖ :=
      mul_le_mul_of_nonneg_right hwu.le hY
    have := hwT y hy
    have : 0 ≤ (η / 24 * η / 2) * ‖y - x0‖ := by positivity
    nlinarith
  have h2 : ‖a‖ / 2 ≤ ⟪u, a⟫ := by
    have e : ⟪u, a⟫ = ⟪w, a⟫ - ⟪w - u, a⟫ := by rw [inner_sub_left]; ring
    have := le_abs_self ⟪w - u, a⟫
    have h3 := abs_real_inner_le_norm (w - u) a
    have h4 : ‖w - u‖ * ‖a‖ ≤ (η / 24 * η / 2) * ‖a‖ :=
      mul_le_mul_of_nonneg_right hwu.le (norm_nonneg _)
    have h5 : η / 24 * η / 2 ≤ 1 / 4 := by nlinarith
    have h6 : η / 24 ≤ 1 / 4 := by linarith
    have : 0 ≤ ‖a‖ := norm_nonneg _
    have hA1 : η / 24 * ‖a‖ ≤ 1 / 4 * ‖a‖ := mul_le_mul_of_nonneg_right h6 this
    have hA2 : η / 24 * η / 2 * ‖a‖ ≤ 1 / 4 * ‖a‖ := mul_le_mul_of_nonneg_right h5 this
    have hA3 : (1 - η / 24) * ‖a‖ = ‖a‖ - η / 24 * ‖a‖ := by ring
    linarith
  have ex' : x' = x0 + (1 / 3 : ℝ) • a := by
    rw [hx0, add_assoc, ← add_smul]; norm_num; rw [ha]; abel
  have hux : ⟪u, x'⟫ = ⟪u, x0⟫ + 1 / 3 * ⟪u, a⟫ := by
    conv_lhs => rw [ex']
    rw [inner_add_right, real_inner_smul_right]
  have huy : ⟪u, y⟫ = ⟪u, x0⟫ + ⟪u, y - x0⟫ := by rw [inner_sub_right]; ring
  rw [hux, huy]
  linarith

/-- **Bounded self-contracted sequences have bounded length** (Manselli–Pucci;
Daniilidis–David–Durand-Cartagena–Lemenant, for discontinuous curves), with a constant
depending only on the space. -/
theorem sc_length : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : ℕ → E) (R : ℝ), (∀ k, ‖x k‖ ≤ R) →
    (∀ i j m, i ≤ j → j ≤ m → ‖x j - x m‖ ≤ ‖x i - x m‖) →
    ∀ N, ∑ k ∈ Finset.range N, ‖x (k + 1) - x k‖ ≤ C * R := by
  obtain ⟨η, hη, hη4, hH⟩ := hemi (E := E)
  obtain ⟨Nt, hNt⟩ := net_exists (E := E) (η / 24 * η / 2) (by positivity)
  refine ⟨12 * ∑ u ∈ Nt, ‖u‖, by positivity, ?_⟩
  intro x R hR hSC N
  have hbd : ∀ u : E, ∀ m, ⟪u, x m⟫ ≤ ‖u‖ * R := fun u m =>
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hR _) (norm_nonneg _))
  have hbd' : ∀ u : E, ∀ m, -(‖u‖ * R) ≤ ⟪u, x m⟫ := fun u m => by
    have := neg_abs_le ⟪u, x m⟫
    have := abs_real_inner_le_norm u (x m)
    have := mul_le_mul_of_nonneg_left (hR m) (norm_nonneg u)
    linarith
  set G : E → ℕ → ℝ := fun u k => ⨆ j, ⟪u, x (k + j)⟫ with hG
  have hbdd : ∀ u k, BddAbove (Set.range fun j => ⟪u, x (k + j)⟫) := fun u k =>
    ⟨‖u‖ * R, by rintro _ ⟨j, rfl⟩; exact hbd u _⟩
  have hG_ge : ∀ u k, ⟪u, x k⟫ ≤ G u k := fun u k => by
    have := le_ciSup (hbdd u k) 0
    simpa using this
  have hG_le : ∀ u k, G u k ≤ ‖u‖ * R := fun u k => ciSup_le fun j => hbd u _
  have hG_mono : ∀ u k, G u (k + 1) ≤ G u k := fun u k => ciSup_le fun j => by
    have := le_ciSup (hbdd u k) (j + 1)
    simpa [add_assoc, add_comm 1 j] using this
  have hstep : ∀ k, ‖x (k + 1) - x k‖ / 6 ≤ ∑ u ∈ Nt, (G u k - G u (k + 1)) := by
    intro k
    by_cases hd0 : ‖x (k + 1) - x k‖ = 0
    · rw [hd0, zero_div]
      exact Finset.sum_nonneg fun u _ => sub_nonneg.2 (hG_mono u k)
    have hd : 0 < ‖x k - x (k + 1)‖ := by
      rw [norm_sub_rev]; exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0)
    set T : Set E := {y | ∃ j, y = x (k + 1 + j)} with hT
    obtain ⟨u, huN, hu⟩ := step_u hη hη4 hH Nt hNt (x k) (x (k + 1)) hd T
      (by
        rintro y ⟨j, rfl⟩
        exact hSC k (k + 1) (k + 1 + j) (by omega) (by omega))
      (by
        rintro y ⟨j, rfl⟩ z ⟨m, rfl⟩
        rcases le_total j m with hjm | hmj
        · exact inner_nonneg_of_dist (hSC (k + 1) (k + 1 + j) (k + 1 + m) (by omega) (by omega))
        · rw [real_inner_comm]
          exact inner_nonneg_of_dist (hSC (k + 1) (k + 1 + m) (k + 1 + j) (by omega) (by omega)))
    have hdrop : G u (k + 1) ≤ G u k - ‖x k - x (k + 1)‖ / 6 := by
      have h1 : G u (k + 1) ≤ ⟪u, x k⟫ - ‖x k - x (k + 1)‖ / 6 :=
        ciSup_le fun j => hu _ ⟨j, rfl⟩
      linarith [hG_ge u k]
    rw [norm_sub_rev] at hdrop
    have hsingle : G u k - G u (k + 1) ≤ ∑ u ∈ Nt, (G u k - G u (k + 1)) :=
      Finset.single_le_sum (f := fun u => G u k - G u (k + 1))
        (fun u _ => sub_nonneg.2 (hG_mono u k)) huN
    linarith
  calc ∑ k ∈ Finset.range N, ‖x (k + 1) - x k‖
      = 6 * ∑ k ∈ Finset.range N, ‖x (k + 1) - x k‖ / 6 := by
        rw [Finset.mul_sum]; congr 1; ext k; ring
    _ ≤ 6 * ∑ k ∈ Finset.range N, ∑ u ∈ Nt, (G u k - G u (k + 1)) := by
        gcongr with k hk; exact hstep k
    _ = 6 * ∑ u ∈ Nt, (G u 0 - G u N) := by
        rw [Finset.sum_comm]; congr 1
        exact Finset.sum_congr rfl fun u _ => Finset.sum_range_sub' (G u) N
    _ ≤ 6 * ∑ u ∈ Nt, 2 * (‖u‖ * R) := by
        gcongr with u hu
        have := hG_le u 0
        have := hG_ge u N
        have := hbd' u N
        linarith
    _ = (12 * ∑ u ∈ Nt, ‖u‖) * R := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun u _ => by ring

end OMA.P_mo_448544

open RealInnerProductSpace Metric InnerProductSpace

namespace OMA.P_mo_448544

section Analysis

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

theorem fderiv_apply_eq_inner (f : F → ℝ) (a v : F) : fderiv ℝ f a v = ⟪gradient f a, v⟫ := by
  rw [← toDual_gradient]; rfl

/-- Derivative of `f` along a line. -/
theorem hasDerivAt_line {f : F → ℝ} (hf : Differentiable ℝ f) (a v : F) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (a + s • v)) ⟪gradient f (a + t • v), v⟫ t := by
  have h1 : HasDerivAt (fun s : ℝ => a + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add a
  have h2 := (hf (a + t • v)).hasFDerivAt.comp_hasDerivAt t h1
  rw [fderiv_apply_eq_inner] at h2
  exact h2

/-- First-order characterisation of convexity. -/
theorem convex_first_order {f : F → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hf : Differentiable ℝ f) (a b : F) : f a + ⟪gradient f a, b - a⟫ ≤ f b := by
  have hφ : ConvexOn ℝ Set.univ (fun t : ℝ => f (a + t • (b - a))) := by
    have := hconv.comp_affineMap (AffineMap.lineMap a b)
    rw [Set.preimage_univ] at this
    have heq : f ∘ ⇑(AffineMap.lineMap a b : ℝ →ᵃ[ℝ] F) = fun t : ℝ => f (a + t • (b - a)) := by
      funext t; simp [AffineMap.lineMap_apply_module', add_comm]
    rw [heq] at this
    exact this
  have hd := hasDerivAt_line hf a (b - a) 0
  have := hφ.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one hd
  simp only [zero_smul, add_zero, slope_def_field, one_smul, sub_zero, div_one,
    add_sub_cancel] at this
  linarith

/-- The descent lemma for a gradient that is `L`-Lipschitz on a convex set. -/
theorem descent {f : F → ℝ} (hf : Differentiable ℝ f) {S : Set F} (hS : Convex ℝ S)
    {L : NNReal} (hL : LipschitzOnWith L (gradient f) S) {a b : F} (ha : a ∈ S) (hb : b ∈ S) :
    f b ≤ f a + ⟪gradient f a, b - a⟫ + (L : ℝ) / 2 * ‖b - a‖ ^ 2 := by
  set c₁ := ⟪gradient f a, b - a⟫
  set c₂ := (L : ℝ) / 2 * ‖b - a‖ ^ 2
  set ψ : ℝ → ℝ := fun t => f (a + t • (b - a)) - t * c₁ - (t * t) * c₂ with hψ
  have hder : ∀ t, HasDerivAt ψ (⟪gradient f (a + t • (b - a)), b - a⟫ - 1 * c₁ -
      ((1 * t + t * 1) * c₂)) t := by
    intro t
    exact ((hasDerivAt_line hf a (b - a) t).sub ((hasDerivAt_id' (x := t)).mul_const c₁)).sub
      (((hasDerivAt_id' (x := t)).mul (hasDerivAt_id' (x := t))).mul_const c₂)
  have hanti : AntitoneOn ψ (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · exact fun t _ => (hder t).continuousAt.continuousWithinAt
    · exact fun t _ => (hder t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hder t).deriv]
      have hp : a + t • (b - a) ∈ S := hS.add_smul_sub_mem ha hb ⟨ht.1.le, ht.2.le⟩
      have hlip := hL.dist_le_mul _ hp _ ha
      rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht.1] at hlip
      have hin : ⟪gradient f (a + t • (b - a)), b - a⟫ - c₁ ≤
          ‖gradient f (a + t • (b - a)) - gradient f a‖ * ‖b - a‖ := by
        rw [← inner_sub_left]; exact real_inner_le_norm _ _
      have h3 : ‖gradient f (a + t • (b - a)) - gradient f a‖ * ‖b - a‖ ≤
          (L : ℝ) * (t * ‖b - a‖) * ‖b - a‖ :=
        mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
      have : c₂ = (L : ℝ) / 2 * ‖b - a‖ ^ 2 := rfl
      rw [this]
      nlinarith
  have h01 := hanti (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [hψ, zero_smul, add_zero, zero_mul, sub_zero, one_smul, add_sub_cancel, one_mul]
    at h01
  linarith

/-- One gradient step with step size `α ≤ 1/L`: sufficient decrease, and the step does not
increase the distance to any point of the new sublevel set. -/
theorem gd_step {f : F → ℝ} (hconv : ConvexOn ℝ Set.univ f) (hf : Differentiable ℝ f)
    {S : Set F} (hS : Convex ℝ S) {L : NNReal} (hL : LipschitzOnWith L (gradient f) S)
    {a : F} {α : ℝ} (ha : a ∈ S) (hb : a - α • gradient f a ∈ S) (hα : 0 ≤ α)
    (hαL : α * L ≤ 1) :
    f (a - α • gradient f a) ≤ f a - α / 2 * ‖gradient f a‖ ^ 2 ∧
      ∀ y, f y ≤ f (a - α • gradient f a) → ‖a - α • gradient f a - y‖ ≤ ‖a - y‖ := by
  set g := gradient f a with hg
  have hdesc := descent hf hS hL ha hb
  have e : a - α • g - a = -(α • g) := by abel
  rw [e, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg hα] at hdesc
  have hL0 : (0 : ℝ) ≤ L := L.2
  have hg2 := sq_nonneg ‖g‖
  have key : f (a - α • g) ≤ f a - α / 2 * ‖g‖ ^ 2 := by
    have : (L : ℝ) / 2 * (α * ‖g‖) ^ 2 ≤ α / 2 * ‖g‖ ^ 2 := by
      have h1 : (L : ℝ) / 2 * (α * ‖g‖) ^ 2 = (α * L) * (α / 2 * ‖g‖ ^ 2) := by ring
      rw [h1]
      have : 0 ≤ α / 2 * ‖g‖ ^ 2 := by positivity
      nlinarith
    nlinarith
  refine ⟨key, fun y hy => ?_⟩
  have hfo := convex_first_order hconv hf a y
  have hin : ⟪g, y - a⟫ ≤ -(α / 2 * ‖g‖ ^ 2) := by linarith
  have e2 : a - α • g - y = (a - y) - α • g := by abel
  have hsq : ‖a - α • g - y‖ ^ 2 ≤ ‖a - y‖ ^ 2 := by
    rw [e2, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hα]
    have e3 : ⟪a - y, g⟫ = -⟪g, y - a⟫ := by
      rw [real_inner_comm, ← inner_neg_right, neg_sub]
    rw [e3]
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

end Analysis

end OMA.P_mo_448544

namespace OMA.P_mo_448544

open OMA.S_mo_448544

variable {n : ℕ}

/-- Statement 1 forces a critical point (hence a global minimizer, by convexity). -/
theorem exists_crit (f : EuclideanSpace ℝ (Fin n) → ℝ) (hconv : ConvexOn ℝ Set.univ f)
    (hf : Differentiable ℝ f) (hlip : LocallyLipschitz (gradient f)) (h1 : Stmt1 f) :
    ∃ z, gradient f z = 0 := by
  unfold Stmt1 at h1
  obtain ⟨ab, hab, c₀, hc₀, hbd⟩ := h1 0
  set K := closedBall (0 : EuclideanSpace ℝ (Fin n)) c₀ with hK
  obtain ⟨L, hL⟩ := (hlip.locallyLipschitzOn (s := K)).exists_lipschitzOnWith_of_compact
    (isCompact_closedBall _ _)
  have hL0 : (0 : ℝ) ≤ L := L.2
  set α := min ab (1 / ((L : ℝ) + 1)) with hα
  have hαpos : 0 < α := lt_min hab (by positivity)
  have hαL : α * L ≤ 1 := by
    have : α ≤ 1 / ((L : ℝ) + 1) := min_le_right _ _
    calc α * L ≤ 1 / ((L : ℝ) + 1) * L := mul_le_mul_of_nonneg_right this hL0
      _ ≤ 1 := by rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; linarith
  let s : ℕ → EuclideanSpace ℝ (Fin n) := fun k =>
    Nat.rec (0 : EuclideanSpace ℝ (Fin n)) (fun _ p => p - α • gradient f p) k
  have hs0 : s 0 = 0 := rfl
  have hsS : ∀ k, s (k + 1) = s k - α • gradient f (s k) := fun k => rfl
  have hGD : IsGDSeq f ab s (fun _ => α) := by
    unfold IsGDSeq; exact ⟨fun _ => ⟨hαpos.le, min_le_left _ _⟩, hsS⟩
  have hsK : ∀ k, s k ∈ K := fun k => by
    have := hbd s _ hs0 hGD k
    rw [hK, mem_closedBall, dist_zero_right]; exact this
  have hdec : ∀ k, f (s (k + 1)) ≤ f (s k) - α / 2 * ‖gradient f (s k)‖ ^ 2 := fun k => by
    have h2 : s k - α • gradient f (s k) ∈ K := by rw [← hsS]; exact hsK (k + 1)
    have := (gd_step hconv hf (convex_closedBall _ _) hL (hsK k) h2 hαpos.le hαL).1
    rwa [← hsS] at this
  have hne : K.Nonempty := ⟨0, mem_closedBall_self hc₀.le⟩
  obtain ⟨q, -, hq⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) c₀).exists_isMinOn
    hne hf.continuous.continuousOn
  obtain ⟨p, -, hp⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) c₀).exists_isMinOn
    hne (hlip.continuous.norm.continuousOn)
  refine ⟨p, ?_⟩
  by_contra hne0
  set μ := ‖gradient f p‖ with hμ
  have hμpos : 0 < μ := norm_pos_iff.2 hne0
  have hge : ∀ k, μ ≤ ‖gradient f (s k)‖ := fun k => isMinOn_iff.1 hp _ (hsK k)
  have hiter : ∀ k : ℕ, f (s k) ≤ f 0 - k * (α / 2 * μ ^ 2) := by
    intro k
    induction k with
    | zero => simp [hs0]
    | succ k ih =>
      have h1 := hdec k
      have h2 : μ ^ 2 ≤ ‖gradient f (s k)‖ ^ 2 := pow_le_pow_left₀ hμpos.le (hge k) 2
      have h3 : α / 2 * μ ^ 2 ≤ α / 2 * ‖gradient f (s k)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      push_cast
      linarith
  have hpos : 0 < α / 2 * μ ^ 2 := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt ((f 0 - f q) / (α / 2 * μ ^ 2))
  have h1 := hiter k
  have h2 : f q ≤ f (s k) := isMinOn_iff.1 hq _ (hsK k)
  rw [div_lt_iff₀ hpos] at hk
  linarith

/-- Statement 1 implies Statement 3 for convex functions (finite length of discrete
gradient paths, via self-contractedness). -/
theorem stmt3_of (f : EuclideanSpace ℝ (Fin n) → ℝ) (hconv : ConvexOn ℝ Set.univ f)
    (hf : Differentiable ℝ f) (hlip : LocallyLipschitz (gradient f)) (h1 : Stmt1 f)
    (hsc : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : ℕ → EuclideanSpace ℝ (Fin n)) (R : ℝ),
      (∀ k, ‖x k‖ ≤ R) → (∀ i j m, i ≤ j → j ≤ m → ‖x j - x m‖ ≤ ‖x i - x m‖) →
      ∀ N, ∑ k ∈ Finset.range N, ‖x (k + 1) - x k‖ ≤ C * R) : Stmt3 f := by
  obtain ⟨z, hz⟩ := exists_crit f hconv hf hlip h1
  have hzmin : ∀ y, f z ≤ f y := fun y => by
    have := convex_first_order hconv hf z y
    rwa [hz, inner_zero_left, add_zero] at this
  obtain ⟨C, hC0, hC⟩ := hsc
  unfold Stmt3
  intro X hX
  obtain ⟨ρ₀, hρ₀⟩ := (isBounded_iff_subset_closedBall z).1 hX
  set ρ := max ρ₀ 0 with hρ
  have hρ0 : 0 ≤ ρ := le_max_right _ _
  set K := closedBall z (2 * ρ) with hK
  obtain ⟨L, hL⟩ := (hlip.locallyLipschitzOn (s := K)).exists_lipschitzOnWith_of_compact
    (isCompact_closedBall _ _)
  have hL0 : (0 : ℝ) ≤ L := L.2
  refine ⟨1 / ((L : ℝ) + 1), by positivity, C * ρ + 1, by positivity, ?_⟩
  intro x α hx0 hGD N
  unfold IsGDSeq at hGD
  obtain ⟨hα, hrec⟩ := hGD
  have hαL : ∀ k, α k * L ≤ 1 := fun k => by
    have h := (hα k).2
    calc α k * L ≤ 1 / ((L : ℝ) + 1) * L := mul_le_mul_of_nonneg_right h hL0
      _ ≤ 1 := by rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; linarith
  have hstep : ∀ k, ‖x k - z‖ ≤ ρ → ‖x (k + 1) - z‖ ≤ ‖x k - z‖ ∧
      f (x (k + 1)) ≤ f (x k) ∧
      ∀ y, f y ≤ f (x (k + 1)) → ‖x (k + 1) - y‖ ≤ ‖x k - y‖ := by
    intro k hk
    have hzK : z ∈ K := mem_closedBall_self (by positivity)
    have hkK : x k ∈ K := by
      rw [hK, mem_closedBall, dist_eq_norm]; linarith
    have hg : ‖gradient f (x k)‖ ≤ L * ‖x k - z‖ := by
      have := hL.dist_le_mul _ hkK _ hzK
      rwa [dist_eq_norm, dist_eq_norm, hz, sub_zero] at this
    have hk1K : x k - α k • gradient f (x k) ∈ K := by
      rw [hK, mem_closedBall, dist_eq_norm]
      have e : x k - α k • gradient f (x k) - z = (x k - z) - α k • gradient f (x k) := by abel
      rw [e]
      have h1 : α k * ‖gradient f (x k)‖ ≤ α k * (L * ‖x k - z‖) :=
        mul_le_mul_of_nonneg_left hg (hα k).1
      have h2 : α k * (L * ‖x k - z‖) = (α k * L) * ‖x k - z‖ := by ring
      have h3 : (α k * L) * ‖x k - z‖ ≤ 1 * ρ := mul_le_mul (hαL k) hk (norm_nonneg _) zero_le_one
      calc ‖(x k - z) - α k • gradient f (x k)‖
          ≤ ‖x k - z‖ + ‖α k • gradient f (x k)‖ := norm_sub_le _ _
        _ = ‖x k - z‖ + α k * ‖gradient f (x k)‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hα k).1]
        _ ≤ 2 * ρ := by linarith
    obtain ⟨hdec, hy⟩ := gd_step hconv hf (convex_closedBall _ _) hL hkK hk1K (hα k).1 (hαL k)
    rw [← hrec k] at hy hdec
    have : 0 ≤ α k / 2 * ‖gradient f (x k)‖ ^ 2 := by
      have := (hα k).1; positivity
    exact ⟨hy z (hzmin _), by linarith, hy⟩
  have hball : ∀ k, ‖x k - z‖ ≤ ρ := by
    intro k
    induction k with
    | zero =>
      have := hρ₀ hx0
      rw [mem_closedBall, dist_eq_norm] at this
      exact this.trans (le_max_left _ _)
    | succ k ih => exact (hstep k ih).1.trans ih
  have hfmono : ∀ k m, k ≤ m → f (x m) ≤ f (x k) := by
    intro k m hkm
    induction hkm with
    | refl => exact le_rfl
    | step _ ih => exact ((hstep _ (hball _)).2.1).trans ih
  have hSC : ∀ i j m, i ≤ j → j ≤ m → ‖x j - x m‖ ≤ ‖x i - x m‖ := by
    intro i j m hij
    induction hij with
    | refl => intro _; exact le_rfl
    | @step j' _ ih =>
      intro hjm
      exact ((hstep j' (hball j')).2.2 (x m) (hfmono _ _ hjm)).trans (ih (by omega))
  have hlen := hC (fun k => x k - z) ρ hball
    (fun i j m hij hjm => by simpa using hSC i j m hij hjm) (N + 1)
  simp only [sub_sub_sub_cancel_right] at hlen
  calc ∑ k ∈ Finset.Icc 1 N, ‖x (k + 1) - x k‖
      ≤ ∑ k ∈ Finset.range (N + 1), ‖x (k + 1) - x k‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk => by
            simp only [Finset.mem_Icc] at hk
            simp only [Finset.mem_range]; omega)
          (fun _ _ _ => norm_nonneg _)
    _ ≤ C * ρ := hlen
    _ ≤ C * ρ + 1 := by linarith

end OMA.P_mo_448544

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448544.main) := by
  rintro ⟨n, f, hconv, hf, hlip, h1, h3⟩
  exact h3 (OMA.P_mo_448544.stmt3_of f hconv hf hlip h1 OMA.P_mo_448544.sc_length)
