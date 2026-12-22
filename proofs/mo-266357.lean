import OMAStatements.S_mo_266357
import Mathlib

open OMA.S_mo_266357 in
theorem OMA.solution : type_of% @OMA.S_mo_266357.main := by
  intro F hF hdiff
  letI : NormedAddCommGroup Mat := Matrix.normedAddCommGroup
  letI : NormedSpace ℝ Mat := Matrix.normedSpace
  have lowb : ∀ a b p q r s : ℝ, 0 ≤ a → 0 ≤ b → p * s - q * r = 0 →
      min a b ^ 2 ≤ (a - p) ^ 2 + (0 - q) ^ 2 + (0 - r) ^ 2 + (b - s) ^ 2 := by
    intro a b p q r s ha hb hdet
    have hqr : 2 * (p * s) ≤ q ^ 2 + r ^ 2 := by nlinarith [sq_nonneg (q - r)]
    rcases le_total a b with hab | hab
    · rw [min_eq_left hab]
      rcases le_or_gt p 0 with hp | hp
      · nlinarith [sq_nonneg (b - s), sq_nonneg q, sq_nonneg r]
      · rcases le_or_gt s 0 with hs | hs
        · nlinarith [sq_nonneg (a - p), sq_nonneg q, sq_nonneg r]
        · nlinarith [sq_nonneg (p + s - b), mul_nonneg hp.le (sub_nonneg.mpr hab)]
    · rw [min_eq_right hab]
      rcases le_or_gt s 0 with hs | hs
      · nlinarith [sq_nonneg (a - p), sq_nonneg q, sq_nonneg r]
      · rcases le_or_gt p 0 with hp | hp
        · nlinarith [sq_nonneg (b - s), sq_nonneg q, sq_nonneg r]
        · nlinarith [sq_nonneg (p + s - a), mul_nonneg hs.le (sub_nonneg.mpr hab)]
  let E : Mat := !![1, 0; 0, -1]
  let Y : ℝ → Mat := fun t => 1 + t • E
  have hY : ∀ t, Y t = !![1 + t, 0; 0, 1 - t] := by
    intro t; ext i j; fin_cases i <;> fin_cases j <;> simp [Y, E] <;> ring
  have hY0 : Y 0 = 1 := by simp [Y]
  have hYd : DifferentiableAt ℝ Y 0 :=
    (differentiableAt_const _).add (differentiableAt_id.smul_const E)
  have hFY : DifferentiableAt ℝ (fun t => F (Y t)) 0 := by
    have : DifferentiableAt ℝ F (Y 0) := by rw [hY0]; exact hdiff
    exact this.comp 0 hYd
  have hent : ∀ (G : ℝ → Mat), DifferentiableAt ℝ G 0 → ∀ i j : Fin 2,
      DifferentiableAt ℝ (fun t => G t i j) 0 := by
    intro G hG i j
    let L : Mat →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)
    exact L.differentiableAt.comp 0 hG
  let g : ℝ → ℝ := fun t => errorSq (Y t) (F (Y t))
  have hg : DifferentiableAt ℝ g 0 := by
    have e := fun i j => ((hent Y hYd i j).sub (hent _ hFY i j)).pow 2
    exact (((e 0 0).add (e 0 1)).add (e 1 0)).add (e 1 1)
  have hval : ∀ t : ℝ, |t| < 1 → g t = (1 - |t|) ^ 2 := by
    intro t ht
    obtain ⟨hdet, hmin⟩ := hF (Y t)
    apply le_antisymm
    · rcases le_or_gt 0 t with h | h
      · have := hmin !![1 + t, 0; 0, 0] (by simp [Matrix.det_fin_two])
        refine this.trans (le_of_eq ?_)
        rw [hY, abs_of_nonneg h]; simp [errorSq]
      · have := hmin !![0, 0; 0, 1 - t] (by simp [Matrix.det_fin_two])
        refine this.trans (le_of_eq ?_)
        rw [hY, abs_of_neg h]; simp [errorSq]
    · have hdet' : (F (Y t)) 0 0 * (F (Y t)) 1 1 - (F (Y t)) 0 1 * (F (Y t)) 1 0 = 0 := by
        rw [← Matrix.det_fin_two]; exact hdet
      have hm : min (1 + t) (1 - t) = 1 - |t| := by
        rcases le_or_gt 0 t with h | h
        · rw [abs_of_nonneg h, min_eq_right (by linarith)]
        · rw [abs_of_neg h, min_eq_left (by linarith)]; ring
      have := lowb (1 + t) (1 - t) _ _ _ _ (by linarith [neg_abs_le t])
        (by linarith [le_abs_self t]) hdet'
      rw [hm] at this
      refine this.trans (le_of_eq ?_)
      show _ = errorSq (Y t) (F (Y t))
      unfold errorSq
      rw [hY t]
      simp
  have hev : g =ᶠ[nhds 0] fun t => (1 - |t|) ^ 2 := by
    have : {t : ℝ | |t| < 1} ∈ nhds (0 : ℝ) := by
      have := Metric.ball_mem_nhds (0 : ℝ) one_pos
      simpa [Metric.ball, Real.dist_eq] using this
    filter_upwards [this] with t ht
    exact hval t ht
  have hh : DifferentiableAt ℝ (fun t : ℝ => (1 - |t|) ^ 2) 0 := hg.congr_of_eventuallyEq hev.symm
  have habs : DifferentiableAt ℝ (fun t : ℝ => |t|) 0 := by
    have : (fun t : ℝ => |t|) = fun t => (1 + t ^ 2 - (1 - |t|) ^ 2) / 2 := by
      funext t
      have : |t| ^ 2 = t ^ 2 := sq_abs t
      nlinarith
    rw [this]
    exact (((differentiableAt_const _).add (differentiableAt_id.pow 2)).sub hh).div_const 2
  exact not_differentiableAt_abs_zero habs
