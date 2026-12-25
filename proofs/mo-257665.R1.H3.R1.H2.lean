import OMAReductions.R_mo_257665_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_257665
open scoped unitInterval Topology

namespace OMA.P_mo_257665_R1_H3_R1_H2

lemma exists_max_coord (x : Sphere 3) :
    ∃ j : Fin 4, ∀ k : Fin 4, |x.val k| ≤ |x.val j| := by
  obtain ⟨j, _, hj⟩ :=
    Finset.exists_max_image Finset.univ (fun k : Fin 4 => |x.val k|) Finset.univ_nonempty
  exact ⟨j, fun k => hj k (Finset.mem_univ k)⟩

noncomputable def roundSphere (x : Sphere 3) : Fin 4 × Bool :=
  let j : Fin 4 := Classical.choose (exists_max_coord x)
  (j, decide (x.val j < 0))

lemma roundSphere_max (x : Sphere 3) (k : Fin 4) :
    |x.val k| ≤ |x.val (roundSphere x).1| :=
  Classical.choose_spec (exists_max_coord x) k

lemma roundSphere_sgn (x : Sphere 3) :
    (roundSphere x).2 = decide (x.val (roundSphere x).1 < 0) := rfl

lemma roundSphere_ge_half (x : Sphere 3) :
    (1 / 2 : ℝ) ≤ |x.val (roundSphere x).1| := by
  have hnorm : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have hsq : ‖x.val‖ ^ 2 = 1 := by rw [hnorm]; norm_num
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four] at hsq
  simp only [Real.norm_eq_abs] at hsq
  have h0 : |x.val 0| ≤ |x.val (roundSphere x).1| := roundSphere_max x 0
  have h1 : |x.val 1| ≤ |x.val (roundSphere x).1| := roundSphere_max x 1
  have h2 : |x.val 2| ≤ |x.val (roundSphere x).1| := roundSphere_max x 2
  have h3 : |x.val 3| ≤ |x.val (roundSphere x).1| := roundSphere_max x 3
  have hn0 : 0 ≤ |x.val 0| := abs_nonneg _
  have hn1 : 0 ≤ |x.val 1| := abs_nonneg _
  have hn2 : 0 ≤ |x.val 2| := abs_nonneg _
  have hn3 : 0 ≤ |x.val 3| := abs_nonneg _
  nlinarith

lemma coord_diff_le_dist (x y : Sphere 3) (j : Fin 4) :
    |x.val j - y.val j| ≤ dist x y := by
  have hd : dist x y = ‖x.val - y.val‖ := rfl
  rw [hd]
  have hsq : |x.val j - y.val j| ^ 2 ≤ ‖x.val - y.val‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [PiLp.sub_apply, Real.norm_eq_abs]
    exact Finset.single_le_sum (fun k _ => sq_nonneg |x.val k - y.val k|) (Finset.mem_univ j)
  have hnn : 0 ≤ ‖x.val - y.val‖ := norm_nonneg _
  have habs : 0 ≤ |x.val j - y.val j| := abs_nonneg _
  nlinarith

lemma roundSphere_not_antipodal {x y : Sphere 3} (hdist : dist x y < 1 / 4) :
    ¬ ((roundSphere x).1 = (roundSphere y).1 ∧ (roundSphere x).2 ≠ (roundSphere y).2) := by
  rintro ⟨hj, hb⟩
  let j : Fin 4 := (roundSphere x).1
  have hdiff : |x.val j - y.val j| < 1 / 4 := lt_of_le_of_lt (coord_diff_le_dist x y j) hdist
  have hx_half : (1 / 2 : ℝ) ≤ |x.val j| := roundSphere_ge_half x
  have hy_half : (1 / 2 : ℝ) ≤ |y.val j| := by
    have := roundSphere_ge_half y
    rwa [← hj] at this
  have hbx : (roundSphere x).2 = decide (x.val j < 0) := rfl
  have hby : (roundSphere y).2 = decide (y.val j < 0) := by
    rw [roundSphere_sgn, ← hj]
  rw [hbx, hby] at hb
  by_cases hxn : x.val j < 0
  · have hyn : ¬ (y.val j < 0) := by
      intro hy_lt
      apply hb
      simp [hxn, hy_lt]
    push_neg at hyn
    rw [abs_of_neg hxn] at hx_half
    rw [abs_of_nonneg hyn] at hy_half
    rw [abs_lt] at hdiff
    linarith
  · have hyn : y.val j < 0 := by
      by_contra hy_nlt
      apply hb
      simp [hxn, hy_nlt]
    push_neg at hxn
    rw [abs_of_nonneg hxn] at hx_half
    rw [abs_of_neg hyn] at hy_half
    rw [abs_lt] at hdiff
    linarith

lemma roundSphere_base {x₀ : Sphere 3}
    (hx₀ : ∀ k : Fin 4, x₀.val k = if k = 0 then 1 else 0) :
    roundSphere x₀ = (0, false) := by
  have hj0 : (roundSphere x₀).1 = 0 := by
    have h0 : |x₀.val 0| ≤ |x₀.val (roundSphere x₀).1| := roundSphere_max x₀ 0
    rw [hx₀ 0] at h0
    simp only [↓reduceIte, abs_one] at h0
    by_contra hne
    rw [hx₀ (roundSphere x₀).1, if_neg hne, abs_zero] at h0
    linarith
  apply Prod.ext
  · exact hj0
  · rw [roundSphere_sgn, hj0, hx₀ 0]
    norm_num

end OMA.P_mo_257665_R1_H3_R1_H2

open OMA.P_mo_257665_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_257665_R1_H3_R1.H2 := by
  intro x₀ p hx₀ ⟨H⟩
  have huc : UniformContinuous H := CompactSpace.uniformContinuous_of_continuous H.continuous
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (1 / 4) (by norm_num)
  let N : ℕ := max 14 (Nat.ceil (2 / δ) + 1)
  have hN14 : 14 ≤ N := le_max_left _ _
  have hN_pos_nat : 0 < N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos_nat
  have hinv_lt : 1 / (N : ℝ) < δ := by
    have hceil : 2 / δ ≤ (Nat.ceil (2 / δ) : ℝ) := Nat.le_ceil (2 / δ)
    have hN_gt : (Nat.ceil (2 / δ) : ℝ) + 1 ≤ (N : ℝ) := by
      have : Nat.ceil (2 / δ) + 1 ≤ N := le_max_right _ _
      exact_mod_cast this
    have h2 : 2 / δ < (N : ℝ) := by linarith
    have h3 : 2 < (N : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp h2
    rw [div_lt_iff₀ hN_pos]
    linarith
  let mkI : ℕ → I := fun m =>
    if hm : m ≤ N then
      ⟨(m : ℝ) / (N : ℝ),
        ⟨by positivity, div_le_one_of_le₀ (Nat.cast_le.mpr hm) (Nat.cast_nonneg N)⟩⟩
    else 0
  let gridPt : (Fin 5 → ℕ) → I × (Fin 4 → I) := fun u =>
    (mkI (u 0), fun i => mkI (u i.succ))
  let Φ : (Fin 5 → ℕ) → Fin 4 × Bool := fun u => roundSphere (H (gridPt u))
  refine ⟨N, Φ, hN14, ?_, ?_, ?_⟩
  · intro u w huw
    have hmk_dist : ∀ r : Fin 5, dist (mkI (u r)) (mkI (w r)) < δ := by
      intro r
      obtain ⟨huN, hwN, huw1, hwu1⟩ := huw r
      have hmu : (mkI (u r) : ℝ) = (u r : ℝ) / (N : ℝ) := by simp [mkI, huN]
      have hmw : (mkI (w r) : ℝ) = (w r : ℝ) / (N : ℝ) := by simp [mkI, hwN]
      have hd_eq : dist (mkI (u r)) (mkI (w r)) = |(mkI (u r) : ℝ) - (mkI (w r) : ℝ)| := rfl
      rw [hd_eq, hmu, hmw, ← sub_div, abs_div, abs_of_pos hN_pos]
      have hdiff_le : |(u r : ℝ) - (w r : ℝ)| ≤ 1 := by
        rw [abs_le]
        have h1 : (u r : ℝ) ≤ (w r : ℝ) + 1 := by exact_mod_cast huw1
        have h2 : (w r : ℝ) ≤ (u r : ℝ) + 1 := by exact_mod_cast hwu1
        constructor <;> linarith
      have hdiv_le : |(u r : ℝ) - (w r : ℝ)| / (N : ℝ) ≤ 1 / (N : ℝ) :=
        div_le_div_of_nonneg_right hdiff_le hN_pos.le
      exact lt_of_le_of_lt hdiv_le hinv_lt
    have hprod_dist : dist (gridPt u) (gridPt w) < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨hmk_dist 0, ?_⟩
      rw [dist_pi_lt_iff hδ_pos]
      intro i
      exact hmk_dist i.succ
    exact roundSphere_not_antipodal (hδ hprod_dist)
  · intro u huN hface
    dsimp [Φ]
    have hHx : H (gridPt u) = x₀ := by
      rcases hface with hu0 | ⟨i, hi0 | hiN⟩
      · have hmk1 : mkI (u 0) = 1 := by
          apply Subtype.ext
          simp [mkI, huN 0, hu0, div_self hN_pos.ne']
        change H (mkI (u 0), fun j => mkI (u j.succ)) = x₀
        rw [hmk1]
        exact H.apply_one _
      · have hbd : (fun j : Fin 4 => mkI (u j.succ)) ∈ Cube.boundary (Fin 4) := by
          refine ⟨i, Or.inl ?_⟩
          apply Subtype.ext
          simp [mkI, huN i.succ, hi0]
        change H (mkI (u 0), fun j => mkI (u j.succ)) = x₀
        rw [H.eq_fst _ hbd]
        exact p.property _ hbd
      · have hbd : (fun j : Fin 4 => mkI (u j.succ)) ∈ Cube.boundary (Fin 4) := by
          refine ⟨i, Or.inr ?_⟩
          apply Subtype.ext
          simp [mkI, huN i.succ, hiN, div_self hN_pos.ne']
        change H (mkI (u 0), fun j => mkI (u j.succ)) = x₀
        rw [H.eq_fst _ hbd]
        exact p.property _ hbd
    rw [hHx]
    exact roundSphere_base hx₀
  · intro v hv uPt
    have hgp : gridPt (Fin.cons 0 v) = (0, uPt) := by
      ext
      · change (mkI 0 : ℝ) = 0
        simp [mkI]
      · rename_i i
        change (mkI (v i) : ℝ) = (v i : ℝ) / (N : ℝ)
        simp [mkI, hv i]
    have hΦ : Φ (Fin.cons 0 v) = roundSphere (p.val uPt) := by
      dsimp [Φ]
      rw [hgp, H.apply_zero uPt]
      rfl
    rw [hΦ]
    exact ⟨fun k => roundSphere_max (p.val uPt) k, roundSphere_sgn (p.val uPt)⟩
