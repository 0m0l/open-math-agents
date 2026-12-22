import OMAStatements.S_mo_436091
import Mathlib

namespace OMA.P_mo_436091

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem aff_smooth (φ : E →L[ℝ] ℝ) (c : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : E => φ z - c) :=
  (φ.contDiff).sub contDiff_const

theorem aff_iter (φ : E →L[ℝ] ℝ) (c : ℝ) (N : ℕ) (hN : 2 ≤ N) (y : E) :
    ‖iteratedFDeriv ℝ N (fun z : E => φ z - c) y‖ = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 + 1 := ⟨N - 2, by omega⟩
  rw [← norm_iteratedFDeriv_fderiv]
  have h : fderiv ℝ (fun z : E => φ z - c) = fun _ => φ := by
    funext z
    rw [fderiv_sub_const]
    exact φ.fderiv
  rw [h, iteratedFDeriv_succ_const]
  simp

theorem prod_smooth (φ : ℕ → E →L[ℝ] ℝ) (c : ℕ → ℝ) (m : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun y : E => ∏ j ∈ Finset.range m, (φ j y - c j)) := by
  apply contDiff_prod
  intro j _
  exact aff_smooth (φ j) (c j)

theorem prod_iter (φ : ℕ → E →L[ℝ] ℝ) (c : ℕ → ℝ) (m : ℕ) :
    ∀ N, m < N → ∀ y : E,
      ‖iteratedFDeriv ℝ N (fun z : E => ∏ j ∈ Finset.range m, (φ j z - c j)) y‖ = 0 := by
  induction m with
  | zero =>
    intro N hN y
    simp only [Finset.range_zero, Finset.prod_empty]
    rw [iteratedFDeriv_const_of_ne (by omega)]
    simp
  | succ m ih =>
    intro N hN y
    simp only [Finset.prod_range_succ]
    have h := norm_iteratedFDeriv_mul_le (prod_smooth φ c m) (aff_smooth (φ m) (c m)) y
      (n := N) (by exact_mod_cast le_top)
    refine le_antisymm (h.trans ?_) (norm_nonneg _)
    apply Finset.sum_nonpos
    intro i hi
    have hi' : i ≤ N := by
      have := Finset.mem_range.mp hi
      omega
    by_cases h2 : 2 ≤ N - i
    · rw [aff_iter _ _ _ h2]; simp
    · rw [ih i (by omega)]; simp

theorem dense_ne (φ : E →L[ℝ] ℝ) (hφ : φ ≠ 0) (c : ℝ) : Dense {y : E | φ y - c ≠ 0} := by
  obtain ⟨w, hw⟩ : ∃ w, φ w ≠ 0 := by
    by_contra h
    exact hφ (ContinuousLinearMap.ext fun w => by simpa using not_not.mp (not_exists.mp h w))
  rw [Metric.dense_iff]
  intro y r hr
  by_cases hy : φ y - c = 0
  · have hpos : 0 < ‖w‖ + 1 := by positivity
    have ht : 0 < r / (2 * (‖w‖ + 1)) := by positivity
    refine ⟨y + (r / (2 * (‖w‖ + 1))) • w, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have e : y + (r / (2 * (‖w‖ + 1))) • w - y = (r / (2 * (‖w‖ + 1))) • w := by abel
      rw [e, norm_smul, Real.norm_of_nonneg ht.le]
      have h1 : r / (2 * (‖w‖ + 1)) * ‖w‖ ≤ r / (2 * (‖w‖ + 1)) * (‖w‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) ht.le
      have h2 : r / (2 * (‖w‖ + 1)) * (‖w‖ + 1) = r / 2 := by
        field_simp
      linarith
    · show φ (y + (r / (2 * (‖w‖ + 1))) • w) - c ≠ 0
      rw [map_add, map_smul, smul_eq_mul]
      have h3 : φ y + r / (2 * (‖w‖ + 1)) * φ w - c = r / (2 * (‖w‖ + 1)) * φ w := by
        linarith
      rw [h3]
      exact mul_ne_zero ht.ne' hw
  · exact ⟨y, Metric.mem_ball_self hr, hy⟩

theorem exists_ne [CompleteSpace E] (φ : ℕ → E →L[ℝ] ℝ) (hφ : ∀ j, φ j ≠ 0) (c : ℕ → ℝ)
    (m : ℕ) (U : Set E) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ y ∈ U, ∏ j ∈ Finset.range m, (φ j y - c j) ≠ 0 := by
  have hd : Dense (⋂ j : ℕ, {y : E | φ j y - c j ≠ 0}) :=
    dense_iInter_of_isOpen
      (fun j => isOpen_ne_fun ((φ j).continuous.sub continuous_const) continuous_const)
      (fun j => dense_ne _ (hφ j) _)
  obtain ⟨y, hyU, hy⟩ := hd.inter_open_nonempty U hU hne
  refine ⟨y, hyU, Finset.prod_ne_zero_iff.mpr fun j _ => ?_⟩
  exact Set.mem_iInter.mp hy j

end OMA.P_mo_436091

open OMA.P_mo_436091 in
theorem OMA.solution : type_of% @OMA.S_mo_436091.main := by
  intro n k hn hk x K _ _ hint _ ⟨C, hC⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let p0 := x ⟨0, by omega⟩
  let p1 := x ⟨1, by omega⟩
  obtain ⟨a, b, hab, hv⟩ : ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      a * (p1 i0 - p0 i0) + b * (p1 i1 - p0 i1) = 0 := by
    by_cases h : p1 i0 - p0 i0 = 0 ∧ p1 i1 - p0 i1 = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h.1]⟩
    · refine ⟨p1 i1 - p0 i1, -(p1 i0 - p0 i0), ?_, by ring⟩
      by_contra h'
      rw [not_or, not_not, not_not] at h'
      exact h ⟨neg_eq_zero.mp h'.2, h'.1⟩
  let φ0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    a • EuclideanSpace.proj i0 + b • EuclideanSpace.proj i1
  have hφ0 : ∀ y : EuclideanSpace ℝ (Fin n), φ0 y = a * y i0 + b * y i1 := by
    intro y
    simp [φ0]
  let φ : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fun j => if j = 0 then φ0 else EuclideanSpace.proj i0
  let c : ℕ → ℝ :=
    fun j => if j = 0 then φ0 p0 else (if h : j + 1 < k then x ⟨j + 1, h⟩ i0 else 0)
  have h01 : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  have hφ : ∀ j, φ j ≠ 0 := by
    intro j
    by_cases hj : j = 0
    · simp only [φ, hj, if_true]
      intro h0
      have e0 := hφ0 (EuclideanSpace.single i0 1)
      have e1 := hφ0 (EuclideanSpace.single i1 1)
      rw [h0] at e0 e1
      simp [h01, h01.symm] at e0 e1
      rcases hab with h | h
      · exact h e0.symm
      · exact h e1.symm
    · simp only [φ, hj, if_false]
      intro h0
      have e0 : EuclideanSpace.proj i0 (EuclideanSpace.single i0 (1 : ℝ)) = 0 := by
        rw [h0]; rfl
      simp at e0
  have hsm := prod_smooth φ c (k - 1)
  have hz : ∀ i, (fun y => ∏ j ∈ Finset.range (k - 1), (φ j y - c j)) (x i) = 0 := by
    intro i
    by_cases hi : i.val ≤ 1
    · apply Finset.prod_eq_zero (i := 0) (Finset.mem_range.mpr (by omega))
      simp only [φ, c, if_true]
      rw [hφ0, hφ0]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with h | h
      · have : x i = p0 := congrArg x (Fin.ext h)
        rw [this]; ring
      · have : x i = p1 := congrArg x (Fin.ext h)
        rw [this]; linarith
    · have hik := i.isLt
      apply Finset.prod_eq_zero (i := i.val - 1) (Finset.mem_range.mpr (by omega))
      have hne : i.val - 1 ≠ 0 := by omega
      have hlt : i.val - 1 + 1 < k := by omega
      simp only [φ, c, hne, if_false, hlt, dif_pos]
      have : (⟨i.val - 1 + 1, hlt⟩ : Fin k) = i := Fin.ext (by simp; omega)
      rw [this]
      simp
  have hD : ∀ z ∈ K, ‖iteratedFDeriv ℝ k
      (fun y => ∏ j ∈ Finset.range (k - 1), (φ j y - c j)) z‖ ≤ 0 :=
    fun z _ => (prod_iter φ c (k - 1) k (by omega) z).le
  obtain ⟨y, hyU, hy⟩ := exists_ne φ hφ c (k - 1) (interior K) isOpen_interior hint
  have h := hC _ hsm hz 0 hD y (interior_subset hyU)
  rw [mul_zero] at h
  exact hy (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))
