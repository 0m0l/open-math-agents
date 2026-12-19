import OMAStatements.S_mo_201951

open OMA.S_mo_201951

namespace OMA.P_mo_201951

lemma pair_bound {d : ℕ} (s : EuclideanSpace ℝ (Fin d)) (hs : ‖s‖ = 1)
    {i j : Fin d} (hij : i ≠ j) : s i ^ 2 + s j ^ 2 ≤ 1 := by
  classical
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (s := ({i,j} : Finset (Fin d))) (t := Finset.univ)
    (f := fun k => s k ^ 2) (Finset.subset_univ _) (fun k _ _ => sq_nonneg (s k))
  rw [Finset.sum_pair hij, ← EuclideanSpace.real_norm_sq_eq, hs] at h
  simpa using h

lemma root_scale (a x : ℝ) (ha : 0 ≤ a) :
    Real.sqrt (a ^ 2 - (a * x) ^ 2) = a * Real.sqrt (1 - x ^ 2) := by
  rw [show a ^ 2 - (a * x) ^ 2 = a ^ 2 * (1 - x ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

end OMA.P_mo_201951

open OMA.P_mo_201951

theorem OMA.solution : type_of% @OMA.S_mo_201951.main := by
  classical
  intro d hd
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := by intro h; have := congrArg Fin.val h; simp [i,j] at this
  let e (k : Fin d) (a : ℝ) := EuclideanSpace.single k a
  let p : Fin 3 → EuclideanSpace ℝ (Fin d) := ![e i 3, e j 2, e j (-2)]
  have hp : Function.Injective p := by
    intro a b h
    have h₀ := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v i) h
    have h₁ := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v j) h
    fin_cases a <;> fin_cases b <;> (try rfl) <;>
      norm_num [p, e, EuclideanSpace.single_apply, hij, Ne.symm hij] at h₀ <;>
      norm_num [p, e, EuclideanSpace.single_apply, hij, Ne.symm hij] at h₁
  have hsq (s : EuclideanSpace ℝ (Fin d)) :
      sqObj p s = 17 - 9 * (s i)^2 - 8 * (s j)^2 := by
    simp [sqObj, Fin.sum_univ_three, p, e, EuclideanSpace.inner_single_left,
      RCLike.conj_to_real, Real.norm_eq_abs]
    ring
  have habs (s : EuclideanSpace ℝ (Fin d)) :
      absObj p s = 3 * Real.sqrt (1 - (s i)^2) + 4 * Real.sqrt (1 - (s j)^2) := by
    simp [absObj, Fin.sum_univ_three, p, e, EuclideanSpace.inner_single_left,
      RCLike.conj_to_real, Real.norm_eq_abs]
    rw [root_scale 3 (s i) (by norm_num), root_scale 2 (s j) (by norm_num)]
    ring
  have hei : ‖e i 1‖ = 1 := by simp [e]
  have hej : ‖e j 1‖ = 1 := by simp [e]
  have sqi : sqObj p (e i 1) = 8 := by
    rw [hsq]
    norm_num [e, EuclideanSpace.single_apply, hij, Ne.symm hij]
  have absj : absObj p (e j 1) = 3 := by
    rw [habs]
    norm_num [e, EuclideanSpace.single_apply, hij, Ne.symm hij]
  have sqmin (s : EuclideanSpace ℝ (Fin d)) (hs : ‖s‖ = 1) :
      8 ≤ sqObj p s := by
    rw [hsq]
    have h := pair_bound s hs hij
    nlinarith [sq_nonneg (s j)]
  have absbound (s : EuclideanSpace ℝ (Fin d)) (hs : ‖s‖ = 1) :
      3 + Real.sqrt (1 - (s j)^2) ≤ absObj p s := by
    have h := pair_bound s hs hij
    let u := Real.sqrt (1 - (s i)^2)
    let v := Real.sqrt (1 - (s j)^2)
    have hu : 0 ≤ u := Real.sqrt_nonneg _
    have hv : 0 ≤ v := Real.sqrt_nonneg _
    have hu2 : u^2 = 1 - (s i)^2 := Real.sq_sqrt (by nlinarith [sq_nonneg (s j)])
    have hv2 : v^2 = 1 - (s j)^2 := Real.sq_sqrt (by nlinarith [sq_nonneg (s i)])
    have huv : 1 ≤ u + v := by
      by_contra! hn
      have hprod := mul_nonneg hu hv
      have hh := mul_pos (sub_pos.mpr hn) (show 0 < 1 + u + v by linarith)
      nlinarith
    rw [habs]
    change 3 + v ≤ 3 * u + 4 * v
    linarith
  refine ⟨3, p, hp, ⟨e i 1, hei, ?_⟩, ⟨e j 1, hej, ?_⟩, ?_⟩
  · intro s hs
    rw [sqi]
    exact sqmin s hs
  · intro s hs
    rw [absj]
    have h := absbound s hs
    linarith [Real.sqrt_nonneg (1 - (s j)^2)]
  · intro s t hs ht hsm htm
    have h1 := hsm (e i 1) hei
    rw [sqi, hsq] at h1
    have hb := pair_bound s hs hij
    have hx : (s i)^2 = 1 := by nlinarith [sq_nonneg (s j)]
    have h2 := htm (e j 1) hej
    rw [absj] at h2
    have h3 := absbound t ht
    have h4 : Real.sqrt (1 - (t j)^2) = 0 := by
      linarith [Real.sqrt_nonneg (1 - (t j)^2)]
    have htbound := pair_bound t ht hij
    have h5 := Real.sq_sqrt (show 0 ≤ 1 - (t j)^2 by nlinarith [sq_nonneg (t i)])
    rw [h4] at h5
    have hti : t i = 0 := by nlinarith [sq_nonneg (t i)]
    have hse : s = e i (s i) := by
      ext k
      change s k = EuclideanSpace.single i (s i) k
      rw [EuclideanSpace.single_apply]
      split_ifs with hk
      · rw [hk]
      · have hb' := pair_bound s hs hk
        rw [hx] at hb'
        nlinarith [sq_nonneg (s k)]
    rw [hse]
    simp [e, EuclideanSpace.inner_single_left, RCLike.conj_to_real, hti]
