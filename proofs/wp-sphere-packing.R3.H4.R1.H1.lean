import OMAReductions.R_wp_sphere_packing_R3_H4_R1

-- Step wp-sphere-packing.R3.H4.R1.H1: hypothesis H1 of reduction wp-sphere-packing.R3.H4.R1
-- Credit: @perturbedmuffin

/-!
The eight words are `0` together with the seven weight-four words of the simplex code, so the
zero set of each nonzero word is a line of the Fano plane.  For `x` in the box `[0,2)^7` put
`s k = |x k - 1| ∈ [0,1]`.  Choosing `z k` optimally (`z k = 1` exactly when the word is `0` at
`k` and `x k > 1`) the squared distance to the translate of `2 ℤ^7` by the word `a` is

  `∑_{k ∈ Z} (1 - s k)^2 + ∑_{k ∉ Z} (s k)^2 = |Z| - 2 ∑_{k ∈ Z} s k + ∑_k (s k)^2`,

where `Z` is the zero set of the word.  Two cases:

* `∑ s ≥ 4`: take the zero word, `Z` everything, and use `(1 - s)^2 ≤ 1 - s` to get
  `∑ (1 - s k)^2 ≤ 7 - ∑ s ≤ 3`.
* `∑ s ≤ 4`: let `i`, `j` carry the two largest values of `s` and take the word whose zero set is
  the Fano line through `i` and `j` (`|Z| = 3`).  Then it suffices that `∑ (s k)^2 ≤ 2 (s i + s j)`,
  which follows from `∑_{k ≠ i,j} (s k)^2 ≤ s j (∑ s - s i - s j) ≤ s j (4 - s i - s j)` and the
  inequality `(s i - s j) (s i - 2) ≤ 0`.
-/

open Finset

namespace OMAStepSpherePacking7

/-- The eight code words as a `0/1` table. -/
private def wd : Fin 8 → Fin 7 → ℕ :=
  ![![0,0,0,0,0,0,0], ![1,0,1,0,1,0,1], ![0,1,1,0,0,1,1], ![1,1,0,0,1,1,0],
    ![0,0,0,1,1,1,1], ![1,0,1,1,0,1,0], ![0,1,1,1,1,0,0], ![1,1,0,1,0,0,1]]

/-- For two distinct coordinates, the word whose zero set is the Fano line through them. -/
private def pick : Fin 7 → Fin 7 → Fin 8 :=
  ![![0,4,4,2,2,6,6], ![4,0,4,1,5,1,5], ![4,4,0,3,7,7,3], ![2,1,3,0,2,1,3],
    ![2,5,7,2,0,7,5], ![6,1,7,1,7,0,6], ![6,5,3,3,5,6,0]]

private lemma wd_bit : ∀ (a : Fin 8) (k : Fin 7), wd a k = 0 ∨ wd a k = 1 := by decide +kernel

private lemma wd_zero : ∀ k : Fin 7, wd 0 k = 0 := by decide +kernel

private lemma pick_spec : ∀ i j : Fin 7, i ≠ j →
    wd (pick i j) i = 0 ∧ wd (pick i j) j = 0 ∧
      (univ.filter fun k => wd (pick i j) k = 0).card = 3 := by decide +kernel

/-- One coordinate of the squared distance, with `z` chosen optimally. -/
private lemma coord (xk : ℝ) (_h0 : 0 ≤ xk) (_h2 : xk < 2) (b : ℕ) (hb : b = 0 ∨ b = 1) :
    (xk - ((b : ℝ) + 2 * (((if b = 0 ∧ 1 < xk then (1 : ℤ) else 0) : ℤ) : ℝ))) ^ 2
      = if b = 0 then (1 - |xk - 1|) ^ 2 else |xk - 1| ^ 2 := by
  rcases hb with rfl | rfl
  · by_cases h : 1 < xk
    · rw [if_pos ⟨rfl, h⟩, if_pos rfl, abs_of_nonneg (by linarith : (0 : ℝ) ≤ xk - 1)]
      push_cast
      ring
    · rw [if_neg (fun hc => h hc.2), if_pos rfl, abs_of_nonpos (by linarith : xk - 1 ≤ 0)]
      push_cast
      ring
  · rw [if_neg (by simp), if_neg (by simp), sq_abs]
    push_cast
    ring

private lemma dist_eq_sqrt (x : EuclideanSpace ℝ (Fin 7)) (hx : ∀ i, 0 ≤ x i ∧ x i < 2)
    (C : Fin 8 → Fin 7 → ℝ) (hC : ∀ a k, C a k = ((wd a k : ℕ) : ℝ)) (a : Fin 8) :
    dist x (WithLp.toLp 2 (fun k => C a k +
        2 * (((if wd a k = 0 ∧ 1 < x k then (1 : ℤ) else 0) : ℤ) : ℝ)))
      = Real.sqrt (∑ k, if wd a k = 0 then (1 - |x k - 1|) ^ 2 else |x k - 1| ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hco : (WithLp.toLp 2 (fun k => C a k +
      2 * (((if wd a k = 0 ∧ 1 < x k then (1 : ℤ) else 0) : ℤ) : ℝ)) :
        EuclideanSpace ℝ (Fin 7)) k
      = C a k + 2 * (((if wd a k = 0 ∧ 1 < x k then (1 : ℤ) else 0) : ℤ) : ℝ) := rfl
  rw [hco, Real.dist_eq, sq_abs, hC]
  exact coord (x k) (hx k).1 (hx k).2 (wd a k) (wd_bit a k)

/-- The key inequality: with `s i`, `s j` the two largest values and `∑ s ≤ 4`. -/
private lemma key (s : Fin 7 → ℝ) (hs0 : ∀ k, 0 ≤ s k) (hs1 : ∀ k, s k ≤ 1)
    (hS : ∑ k, s k ≤ 4) (i j : Fin 7) (hij : i ≠ j)
    (hi : ∀ k, s k ≤ s i) (hj : ∀ k, k ≠ i → s k ≤ s j) :
    ∑ k, (s k) ^ 2 ≤ 2 * (s i + s j) := by
  have hpair : ({i, j} : Finset (Fin 7)) ⊆ univ := subset_univ _
  have hsplit : ∑ k, (s k) ^ 2 = (s i) ^ 2 + (s j) ^ 2 + ∑ k ∈ univ \ {i, j}, (s k) ^ 2 := by
    rw [← Finset.sum_sdiff hpair, Finset.sum_pair hij]
    ring
  have hb : ∑ k ∈ univ \ {i, j}, (s k) ^ 2 ≤ ∑ k ∈ univ \ {i, j}, s j * s k := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hk' : k ∉ ({i, j} : Finset (Fin 7)) := (Finset.mem_sdiff.mp hk).2
    have hki : k ≠ i := fun h => hk' (by simp [h])
    have := hj k hki
    nlinarith [hs0 k]
  have hsum : ∑ k ∈ univ \ {i, j}, s j * s k = s j * ((∑ k, s k) - s i - s j) := by
    rw [← Finset.mul_sum, Finset.sum_sdiff_eq_sub hpair, Finset.sum_pair hij]
    ring
  have hji : s j ≤ s i := hi j
  have hprod : 0 ≤ (s i - s j) * (2 - s i) :=
    mul_nonneg (by linarith) (by linarith [hs1 i])
  nlinarith [hs0 j, hb, hsum, hS]

/-- The sum bound for a word whose zero set is a line through `i` and `j`. -/
private lemma sum_bound (s : Fin 7 → ℝ) (hs0 : ∀ k, 0 ≤ s k) (a : Fin 8)
    (hcard : (univ.filter fun k => wd a k = 0).card = 3) (i j : Fin 7) (hij : i ≠ j)
    (hi : wd a i = 0) (hj : wd a j = 0)
    (hkey : ∑ k, (s k) ^ 2 ≤ 2 * (s i + s j)) :
    (∑ k, if wd a k = 0 then (1 - s k) ^ 2 else (s k) ^ 2) ≤ 3 := by
  have hterm : ∀ k : Fin 7, (if wd a k = 0 then (1 - s k) ^ 2 else (s k) ^ 2)
      = (s k) ^ 2 + (if wd a k = 0 then 1 - 2 * s k else 0) := by
    intro k
    by_cases h : wd a k = 0
    · simp only [if_pos h]
      ring
    · simp only [if_neg h]
      ring
  have hZ : ∑ k, (if wd a k = 0 then (1 : ℝ) - 2 * s k else 0)
      = 3 - 2 * ∑ k ∈ univ.filter fun k => wd a k = 0, s k := by
    rw [← Finset.sum_filter, Finset.sum_sub_distrib, Finset.sum_const, hcard, ← Finset.mul_sum]
    norm_num
  have hsub : ({i, j} : Finset (Fin 7)) ⊆ univ.filter fun k => wd a k = 0 := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> simp [hi, hj]
  have hge : s i + s j ≤ ∑ k ∈ univ.filter fun k => wd a k = 0, s k := by
    have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hs0 k)
    rwa [Finset.sum_pair hij] at this
  rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_add_distrib, hZ]
  linarith

private lemma main_general (C : Fin 8 → Fin 7 → ℝ) (hC : ∀ a k, C a k = ((wd a k : ℕ) : ℝ))
    (x : EuclideanSpace ℝ (Fin 7)) (hx : ∀ i, 0 ≤ x i ∧ x i < 2) :
    ∃ a : Fin 8, ∃ z : Fin 7 → ℤ,
      dist x (WithLp.toLp 2 (fun i => C a i + 2 * (z i : ℝ))) ≤ Real.sqrt 3 := by
  set s : Fin 7 → ℝ := fun k => |x k - 1| with hs
  have hs0 : ∀ k, 0 ≤ s k := fun k => abs_nonneg _
  have hs1 : ∀ k, s k ≤ 1 := by
    intro k
    rcases hx k with ⟨h0, h2⟩
    simp only [hs]
    rw [abs_le]
    constructor <;> linarith
  rcases le_total (∑ k, s k) 4 with hS | hS
  · obtain ⟨i, -, hi⟩ := Finset.exists_max_image (univ : Finset (Fin 7)) s ⟨0, mem_univ 0⟩
    have hne : (univ.erase i).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (mem_univ i), Finset.card_univ,
        Fintype.card_fin]
      norm_num
    obtain ⟨j, hjmem, hj⟩ := Finset.exists_max_image (univ.erase i) s hne
    have hji : j ≠ i := (Finset.mem_erase.mp hjmem).1
    have hij : i ≠ j := Ne.symm hji
    obtain ⟨hz1, hz2, hz3⟩ := pick_spec i j hij
    refine ⟨pick i j, fun k => if wd (pick i j) k = 0 ∧ 1 < x k then 1 else 0, ?_⟩
    rw [dist_eq_sqrt x hx C hC]
    refine Real.sqrt_le_sqrt ?_
    refine sum_bound s hs0 (pick i j) hz3 i j hij hz1 hz2 ?_
    refine key s hs0 hs1 hS i j hij (fun k => hi k (mem_univ k)) ?_
    intro k hk
    exact hj k (Finset.mem_erase.mpr ⟨hk, mem_univ k⟩)
  · refine ⟨0, fun k => if wd 0 k = 0 ∧ 1 < x k then 1 else 0, ?_⟩
    rw [dist_eq_sqrt x hx C hC]
    refine Real.sqrt_le_sqrt ?_
    have hzero : ∀ k : Fin 7, (if wd 0 k = 0 then (1 - s k) ^ 2 else (s k) ^ 2)
        = (1 - s k) ^ 2 := by
      intro k
      simp only [if_pos (wd_zero k)]
    rw [Finset.sum_congr rfl fun k _ => hzero k]
    calc ∑ k, (1 - s k) ^ 2 ≤ ∑ k : Fin 7, (1 - s k) :=
          Finset.sum_le_sum fun k _ => by nlinarith [hs0 k, hs1 k]
      _ = 7 - ∑ k, s k := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          norm_num
      _ ≤ 3 := by linarith

end OMAStepSpherePacking7

theorem OMA.solution : OMA.R_wp_sphere_packing_R3_H4_R1.H1 := by
  intro x hx
  exact OMAStepSpherePacking7.main_general _
    (by intro a k; fin_cases a <;> fin_cases k <;> norm_num [OMAStepSpherePacking7.wd]) x hx
