import OMAStatements.S_mo_474121
import Mathlib

namespace P14mo474121
open OMA.S_mo_474121

noncomputable def sqp : Fin 4 → Fin 2 → ℝ := ![![1, 0], ![0, 1], ![-1, 0], ![0, -1]]

theorem lt2 (a : Fin 2 → ℝ) (i j : Fin 2) :
    levelTwo sqp a i j = a i * a j * (![![0, 1], ![-1, 0]] : Fin 2 → Fin 2 → ℝ) i j := by
  unfold levelTwo
  congr 1
  simp only [Finset.sum_filter, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [sqp] <;> norm_num

theorem f1 (a : Fin 2 → ℝ) : (∑ i, ∑ j, |levelTwo sqp a i j|) = 2 * |a 0 * a 1| := by
  simp only [lt2, Fin.sum_univ_two]
  simp [abs_mul]
  ring

theorem f2 (a : Fin 2 → ℝ) : Real.sqrt (twoNormSq (levelTwo sqp a)) = Real.sqrt (2 * (a 0 * a 1) ^ 2) := by
  unfold twoNormSq
  simp only [lt2, Fin.sum_univ_two]
  congr 1
  simp
  ring

theorem notconv (F : (Fin 2 → ℝ) → ℝ) (h0 : F ![1, 0] = 0) (h1 : F ![0, 1] = 0)
    (hm : 0 < F ((1/2 : ℝ) • ![1, 0] + (1/2 : ℝ) • ![0, 1])) : ¬ ConvexOn ℝ Set.univ F := by
  intro hc
  have := hc.2 (Set.mem_univ (![1, 0] : Fin 2 → ℝ)) (Set.mem_univ (![0, 1] : Fin 2 → ℝ))
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  rw [h0, h1] at this
  simp only [smul_eq_mul, mul_zero, add_zero] at this
  linarith

theorem conv1 (d : ℕ) (p : Fin d → ℝ) :
    ConvexOn ℝ Set.univ (fun a => ∑ i, |levelOne p a i|) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ s t hs ht _
  simp only [levelOne, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  calc |(s * x i + t * y i) * p i| = |s * (x i * p i) + t * (y i * p i)| := by ring_nf
    _ ≤ |s * (x i * p i)| + |t * (y i * p i)| := abs_add_le _ _
    _ = s * |x i * p i| + t * |y i * p i| := by
      rw [abs_mul s, abs_mul t, abs_of_nonneg hs, abs_of_nonneg ht]

noncomputable def lin {d : ℕ} (p : Fin d → ℝ) : (Fin d → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun a := WithLp.toLp 2 (fun i => a i * p i)
  map_add' x y := by
    ext i
    simp [add_mul]
  map_smul' c x := by
    ext i
    simp [mul_assoc]

theorem conv2 (d : ℕ) (p : Fin d → ℝ) :
    ConvexOn ℝ Set.univ (fun a => Real.sqrt (oneNormSq (levelOne p a))) := by
  have h := (convexOn_norm (convex_univ : Convex ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin d))))).comp_linearMap (lin p)
  have he : (fun a => Real.sqrt (oneNormSq (levelOne p a))) = (norm ∘ lin p) := by
    funext a
    simp only [Function.comp, EuclideanSpace.norm_eq, oneNormSq, levelOne, lin,
      LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, sq_abs]
  rw [he]
  simpa using h

end P14mo474121

open P14mo474121 OMA.S_mo_474121 in
theorem OMA.solution : type_of% @OMA.S_mo_474121.main := by
  refine ⟨fun d p => ⟨conv1 d p, conv2 d p⟩, sqp, ?_, ?_⟩
  · apply notconv
    · rw [f1]; simp
    · rw [f1]; simp
    · rw [f1]; norm_num
  · apply notconv
    · rw [f2]; simp
    · rw [f2]; simp
    · rw [f2]; apply Real.sqrt_pos.mpr; norm_num
