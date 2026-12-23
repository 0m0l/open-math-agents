import OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2

-- Problem: Erdős Problem 99 (Step R3.H3.R1.H2.R2.H1)
-- Credit: @Stratkoss

/-!
# Diametral Vertex Near-Degree Bound (`Erdos99.erdos_99.R3.H3.R1.H2.R2.H1`)

Credit: `@Stratkoss`

Proves `OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2.H1`: in any `1`-separated finite planar point set `A`
with `diam(A) > 1`, every diametral vertex `p ∈ A` has at most `4` near-neighbors `r ∈ A \ {p}` at
distance `< 2 / sqrt(3)`.

Proof strategy:
1. Pick a diametral partner `q0 ∈ A` with `dist p q0 = D := diam(A) > 1`, and rotate `q0 - p` to
   the positive x-axis.
2. Every near-neighbor `r` of `p` satisfies `dist r q0 <= D`, hence `<q0 - p, r - p> >= dist(p, r)^2 / 2 > 0`,
   so its normalized direction vector `w_r` has strictly positive x-coordinate and polar angle
   `ang(r) ∈ (-pi / 2, pi / 2)`.
3. By `dir_inner_le_five_eighths`, `cos_895_gt`, and `arg_gap_gt_of_inner_le` from `R3.H3.R1`,
   any two distinct near-neighbors have angular separation `> 895 / 1000`.
4. Five near-neighbors would require `4 * (895 / 1000) = 3.58 < pi < 3.1416`, contradiction.
-/

open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal

theorem OMA.solution : OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2.H1 := by
  classical
  intro A hsep hD_gt1 p hp hdiam
  obtain ⟨q0, hq0, hpq0⟩ := hdiam
  let D : ℝ := diam (A : Set ℝ²)
  have hD_pos : 0 < D := lt_trans zero_lt_one hD_gt1
  let e : ℝ² := D⁻¹ • (q0 - p)
  have he_norm : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hD_pos.le), ← dist_eq_norm, dist_comm,
      hpq0, inv_mul_cancel₀ hD_pos.ne']
  have he_sq : e 0 ^ 2 + e 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) he_norm
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  let rot : ℝ² → ℝ² := fun z =>
    WithLp.toLp 2 ![e 0 * z 0 + e 1 * z 1, -e 1 * z 0 + e 0 * z 1]
  have hrot_norm : ∀ z : ℝ², ‖rot z‖ = ‖z‖ := by
    intro z
    have hsq : ‖rot z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [rot, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      linear_combination (z 0 ^ 2 + z 1 ^ 2) * he_sq
    nlinarith [norm_nonneg (rot z), norm_nonneg z]
  have hrot_inner : ∀ z w : ℝ², ⟪rot z, rot w⟫_ℝ = ⟪z, w⟫_ℝ := by
    intro z w
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [rot, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      star_trivial]
    linear_combination (z 0 * w 0 + z 1 * w 1) * he_sq
  let N : Finset ℝ² := (A.erase p).filter (fun r => dist p r < 2 / Real.sqrt 3)
  by_contra! hgt
  have h5 : 5 ≤ N.card := by dsimp only [N] at hgt ⊢; omega
  let dir : ℝ² → ℝ² := fun r => (dist p r)⁻¹ • (r - p)
  let wv : ℝ² → ℝ² := fun r => rot (dir r)
  let ang : ℝ² → ℝ := fun r => (⟨(wv r) 0, (wv r) 1⟩ : ℂ).arg
  have hwv_norm : ∀ r ∈ N, ‖wv r‖ = 1 := by
    intro r hr
    obtain ⟨hr_ne, hrA⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hr).1
    have hd1 : 1 ≤ dist p r := hsep p hp r hrA hr_ne.symm
    have hd_pos : 0 < dist p r := lt_of_lt_of_le zero_lt_one hd1
    dsimp only [wv, dir]
    rw [hrot_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), ← dist_eq_norm,
      dist_comm r p, inv_mul_cancel₀ hd_pos.ne']
  have hwv0_pos : ∀ r ∈ N, 0 < (wv r) 0 := by
    intro r hr
    obtain ⟨hr_ne, hrA⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hr).1
    have hd1 : 1 ≤ dist p r := hsep p hp r hrA hr_ne.symm
    have hd_pos : 0 < dist p r := lt_of_lt_of_le zero_lt_one hd1
    have hrq : dist r q0 ≤ D := dist_le_diam_of_mem A.finite_toSet.isBounded hrA hq0
    have hsq : dist r q0 ^ 2 ≤ dist p q0 ^ 2 := by
      rw [hpq0]
      exact sq_le_sq' (by linarith [dist_nonneg (x := r) (y := q0), hD_pos]) hrq
    have hsp : r - q0 = (p - q0) - (p - r) := by abel
    rw [dist_eq_norm, dist_eq_norm, hsp, norm_sub_sq_real] at hsq
    have hpr_sq : 1 ≤ ‖p - r‖ ^ 2 := by rw [← dist_eq_norm]; nlinarith
    have hin : (1 : ℝ) / 2 ≤ ⟪p - q0, p - r⟫_ℝ := by linarith
    have hsign : ⟪q0 - p, r - p⟫_ℝ = ⟪p - q0, p - r⟫_ℝ := by
      rw [show q0 - p = -(p - q0) by abel, show r - p = -(p - r) by abel,
        inner_neg_left, inner_neg_right, neg_neg]
    have hinner_e : (wv r) 0 = ⟪dir r, e⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [wv, rot, dotProduct, Fin.sum_univ_two, mul_comm]
    rw [hinner_e, real_inner_comm]
    dsimp only [e, dir]
    rw [inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    have hpos_in : 0 < ⟪q0 - p, r - p⟫_ℝ := by linarith
    exact mul_pos (inv_pos.mpr hD_pos) (mul_pos (inv_pos.mpr hd_pos) hpos_in)
  have hang_range : ∀ r ∈ N, -(Real.pi / 2) < ang r ∧ ang r < Real.pi / 2 := by
    intro r hr
    have hre : 0 < (⟨(wv r) 0, (wv r) 1⟩ : ℂ).re := hwv0_pos r hr
    have hcos : 0 < Real.cos (ang r) := by
      have hz : (⟨(wv r) 0, (wv r) 1⟩ : ℂ) ≠ 0 := fun h0 => by
        have := congrArg Complex.re h0; simp at this; linarith
      have hrc := Complex.cos_arg hz
      have hnorm_pos : 0 < ‖(⟨(wv r) 0, (wv r) 1⟩ : ℂ)‖ := norm_pos_iff.mpr hz
      change Real.cos (ang r) = (⟨(wv r) 0, (wv r) 1⟩ : ℂ).re / ‖(⟨(wv r) 0, (wv r) 1⟩ : ℂ)‖ at hrc
      rw [hrc]
      exact div_pos hre hnorm_pos
    have hbd : -Real.pi < ang r ∧ ang r ≤ Real.pi :=
      ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
    have habs_lt : |ang r| < Real.pi / 2 := by
      by_contra! hge
      have hle_pi : |ang r| ≤ Real.pi := abs_le.mpr ⟨hbd.1.le, hbd.2⟩
      have hc := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hle_pi hge
      rw [Real.cos_abs, Real.cos_pi_div_two] at hc
      linarith
    exact abs_lt.mp habs_lt
  have hinner_pair : ∀ r ∈ N, ∀ s ∈ N, r ≠ s → ⟪wv r, wv s⟫_ℝ ≤ 5 / 8 := by
    intro r hr s hs hrs
    obtain ⟨hr_er, hr_hi⟩ := Finset.mem_filter.mp hr
    obtain ⟨hr_ne, hrA⟩ := Finset.mem_erase.mp hr_er
    obtain ⟨hs_er, hs_hi⟩ := Finset.mem_filter.mp hs
    obtain ⟨hs_ne, hsA⟩ := Finset.mem_erase.mp hs_er
    dsimp only [wv]
    rw [hrot_inner]
    exact OMA.R_Erdos99_erdos_99_R3_H3_R1.dir_inner_le_five_eighths
      (hsep p hp r hrA hr_ne.symm) hr_hi.le
      (hsep p hp s hsA hs_ne.symm) hs_hi.le
      (hsep r hrA s hsA hrs)
  have hang_inj : Set.InjOn ang N := by
    intro r hr s hs heq
    by_contra hne
    have hc := OMA.R_Erdos99_erdos_99_R3.unit_inner_of_arg_diff
      (hwv_norm r hr) (hwv_norm s hs) rfl rfl
    change ⟪wv r, wv s⟫_ℝ = Real.cos (ang r - ang s) at hc
    rw [heq, sub_self, Real.cos_zero] at hc
    linarith [hinner_pair r hr s hs hne]
  let θs : Finset ℝ := N.image ang
  have hθcard : 5 ≤ θs.card := by rwa [Finset.card_image_of_injOn hang_inj]
  let L : List ℝ := θs.sort (· ≤ ·)
  have hLlen : 5 ≤ L.length := by simpa [L, Finset.length_sort] using hθcard
  have hLle : L.Pairwise (· ≤ ·) := θs.pairwise_sort (· ≤ ·)
  have hLnodup : L.Nodup := θs.sort_nodup (· ≤ ·)
  let x : Fin 5 → ℝ := fun i => L[i.val]'(lt_of_lt_of_le i.isLt hLlen)
  have hLmem : ∀ i : Fin 5, x i ∈ θs := fun i =>
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  have hLlt : ∀ (i j : Fin 5), i < j → x i < x j := by
    intro i j hij
    have hi : i.val < L.length := lt_of_lt_of_le i.isLt hLlen
    have hj : j.val < L.length := lt_of_lt_of_le j.isLt hLlen
    have hle' : x i ≤ x j := List.pairwise_iff_getElem.mp hLle i.val j.val hi hj hij
    have hne' : x i ≠ x j := fun heq => by
      have hinj := List.nodup_iff_injective_getElem.mp hLnodup
      have := hinj (a₁ := ⟨i.val, hi⟩) (a₂ := ⟨j.val, hj⟩) heq
      have hval : i.val = j.val := congrArg (fun t : Fin L.length => t.val) this
      omega
    exact lt_of_le_of_ne hle' hne'
  have hx_range : ∀ i : Fin 5, -(Real.pi / 2) < x i ∧ x i < Real.pi / 2 := by
    intro i
    obtain ⟨r, hr, hxr⟩ := Finset.mem_image.mp (hLmem i)
    rw [← hxr]
    exact hang_range r hr
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hx_gap : ∀ (i j : Fin 5), i < j → (895 : ℝ) / 1000 < x j - x i := by
    intro i j hij
    obtain ⟨r, hr, hxr⟩ := Finset.mem_image.mp (hLmem i)
    obtain ⟨s, hs, hxs⟩ := Finset.mem_image.mp (hLmem j)
    have hlt := hLlt i j hij
    have hrs : r ≠ s := fun h => by rw [← hxr, ← hxs, h] at hlt; exact lt_irrefl _ hlt
    have hg := (OMA.R_Erdos99_erdos_99_R3_H3_R1.arg_gap_gt_of_inner_le
      (hwv_norm r hr) (hwv_norm s hs) (hinner_pair r hr s hs hrs)
      (by norm_num) (by linarith) OMA.R_Erdos99_erdos_99_R3_H3_R1.cos_895_gt).1
    change (ang r < ang s → 895 / 1000 < ang s - ang r) at hg
    rw [hxr, hxs] at hg
    exact hg hlt
  have g0 := hx_gap 0 1 (by decide)
  have g1 := hx_gap 1 2 (by decide)
  have g2 := hx_gap 2 3 (by decide)
  have g3 := hx_gap 3 4 (by decide)
  have r0 := (hx_range 0).1
  have r4 := (hx_range 4).2
  linarith
