import OMAStatements.S_mo_248757
import Mathlib

/-!
The missing fraction is `0` when every vertex is drawn (the drawn hull is `K`) and at most `1`
otherwise, so it is at most the number of vertices not drawn. Summing over the draws, vertex `i`
is missed with probability `(1 - p i) ^ n`.
-/

open OMA.S_mo_248757 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_248757.main := by
  intro d m n v p hv hext hvol hp hsum
  have hc : IsCompact (convexHull ℝ (Set.range v)) := (Set.finite_range v).isCompact_convexHull ℝ
  have hK : volume (convexHull ℝ (Set.range v)) ≠ ⊤ := hc.measure_lt_top.ne
  have hf : ∀ a : Fin n → Fin m,
      missingFraction v a ≤ ∑ i, (if i ∈ Set.range a then (0 : ℝ) else 1) := by
    intro a
    by_cases h : ∀ i, i ∈ Set.range a
    · have hr : Set.range (v ∘ a) = Set.range v := by
        rw [Set.range_comp, Set.eq_univ_of_forall h, Set.image_univ]
      have h0 : missingFraction v a = 0 := by
        simp [missingFraction, hr]
      rw [h0]
      exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
    · push Not at h
      obtain ⟨i, hi⟩ := h
      have h1 : missingFraction v a ≤ 1 := by
        unfold missingFraction
        exact div_le_one_of_le₀ (ENNReal.toReal_mono hK (measure_mono Set.sdiff_subset))
          ENNReal.toReal_nonneg
      have h2 : (1 : ℝ) ≤ ∑ j, (if j ∈ Set.range a then (0 : ℝ) else 1) := by
        have := Finset.single_le_sum (f := fun j => if j ∈ Set.range a then (0 : ℝ) else 1)
          (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ i)
        simpa [hi] using this
      linarith
  have hterm : ∀ (a : Fin n → Fin m) (i : Fin m),
      (∏ j, p (a j)) * (if i ∈ Set.range a then (0 : ℝ) else 1) =
        ∏ j, (if a j = i then 0 else p (a j)) := by
    intro a i
    by_cases hi : i ∈ Set.range a
    · obtain ⟨j, hj⟩ := hi
      rw [if_pos ⟨j, hj⟩, mul_zero]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
    · rw [if_neg hi, mul_one]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [if_neg]
      exact fun h => hi ⟨j, h⟩
  have hcount : ∀ i : Fin m,
      ∑ a : Fin n → Fin m, ∏ j, (if a j = i then 0 else p (a j)) = (1 - p i) ^ n := by
    intro i
    rw [← Fintype.prod_sum (fun (_ : Fin n) k => if k = i then 0 else p k)]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    have e : ∀ k, (if k = i then (0 : ℝ) else p k) = p k - (if k = i then p i else 0) := by
      intro k
      split_ifs with h
      · rw [h]; ring
      · ring
    simp only [e, Finset.sum_sub_distrib, hsum, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  calc ∑ a : Fin n → Fin m, (∏ j, p (a j)) * missingFraction v a
      ≤ ∑ a : Fin n → Fin m, (∏ j, p (a j)) * ∑ i, (if i ∈ Set.range a then (0 : ℝ) else 1) :=
        Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (hf a) (Finset.prod_nonneg fun j _ => (hp _).le)
    _ = ∑ i, ∑ a : Fin n → Fin m, ∏ j, (if a j = i then 0 else p (a j)) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => hterm a i
    _ = ∑ i, (1 - p i) ^ n := Finset.sum_congr rfl fun i _ => hcount i
