import OMAStatements.S_mo_380464

open OMA.S_mo_380464
open MeasureTheory
open scoped BigOperators ENNReal

namespace OMA.P_mo_380464

noncomputable def P (n : ℕ) : Operators :=
  (lp.singleContinuousLinearMap ℂ (fun _ : ℕ => ℂ) 2 n).comp
    (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 n)

lemma P_apply (n : ℕ) (x : Hilbert) (j : ℕ) :
    P n x j = if j = n then x n else 0 := by
  by_cases h : j = n
  · subst j
    simp [P, lp.single_apply_self]
    rfl
  · simp [P, lp.single_apply_ne, h]

noncomputable def D (n : ℕ) : Operators →L[ℂ] ℂ :=
  (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 n).comp
    (ContinuousLinearMap.apply ℂ Hilbert (lp.single 2 n 1))

lemma D_P (n m : ℕ) : D n (P m) = if n = m then 1 else 0 := by
  change P m (lp.single 2 n 1) n = _
  rw [P_apply]
  split_ifs with h
  · subst m
    exact lp.single_apply_self 2 n 1
  · rfl

lemma D_bound (n : ℕ) (T : Operators) : ‖D n T‖ ≤ ‖T‖ := by
  change ‖T (lp.single 2 n 1) n‖ ≤ ‖T‖
  refine (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) _ _).trans ?_
  simpa [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)] using
    T.le_opNorm (lp.single 2 n 1)

lemma sum_bound (s : Finset ℕ) (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) :
    ‖∑ n ∈ s, a n • P n‖ ≤ 1 := by
  classical
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  rw [one_mul]
  apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  intro j
  have h : (∑ n ∈ s, a n • P n) x j =
      ∑ n ∈ s, a n * (if j = n then x n else 0) := by
    simp only [sum_apply, lp.coeFn_sum, Finset.sum_apply, ContinuousLinearMap.smul_apply,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, P_apply]
  rw [h]
  by_cases hj : j ∈ s
  · rw [Finset.sum_eq_single j]
    · simpa using (mul_le_of_le_one_left (norm_nonneg (x j)) (ha j) :
        ‖a j‖ * ‖x j‖ ≤ ‖x j‖)
    · intro b hb hbj
      simp [Ne.symm hbj]
    · exact fun hn => (hn hj).elim
  · rw [Finset.sum_eq_zero]
    · simp
    · intro i hi
      have hji : j ≠ i := fun he => hj (he ▸ hi)
      simp [hji]

noncomputable def phase (z : ℂ) : ℂ := star z / (‖z‖ : ℂ)

lemma phase_norm (z : ℂ) : ‖phase z‖ ≤ 1 := by
  by_cases h : z = 0
  · simp [h, phase]
  · simp [phase, norm_div, norm_ne_zero_iff.mpr h]

lemma phase_mul (z : ℂ) : phase z * z = (‖z‖ : ℂ) := by
  by_cases h : z = 0
  · simp [h, phase]
  · rw [phase, div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul']
    field_simp [norm_ne_zero_iff.mpr h] <;> ring

lemma weak_integrable (φ : Operators →L[ℂ] ℂ) :
    Integrable (fun n => φ (P n)) Measure.count := by
  rw [integrable_count_iff]
  apply summable_of_sum_le (c := ‖φ‖) (fun _ => norm_nonneg _)
  intro s
  let a : ℕ → ℂ := fun n => phase (φ (P n))
  have h := φ.le_opNorm (∑ n ∈ s, a n • P n)
  have h' : φ (∑ n ∈ s, a n • P n) = ((∑ n ∈ s, ‖φ (P n)‖ : ℝ) : ℂ) := by
    simp [a, map_sum, smul_eq_mul, phase_mul]
  rw [h'] at h
  have hn : 0 ≤ ∑ n ∈ s, ‖φ (P n)‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  rw [Complex.norm_of_nonneg hn] at h
  exact h.trans
    (mul_le_of_le_one_right (norm_nonneg φ) (sum_bound s a (fun n => phase_norm _)))

def S : Submodule ℂ Operators where
  carrier := {T | ∃ N : ℕ, ∀ n ≥ N, D n T = 0}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro T U ⟨N, hN⟩ ⟨M, hM⟩
    exact ⟨max N M, fun n hn => by
      simp [hN n (le_trans (le_max_left _ _) hn), hM n (le_trans (le_max_right _ _) hn)]⟩
  smul_mem' := by
    rintro a T ⟨N, hN⟩
    exact ⟨N, fun n hn => by simp [hN n hn]⟩

lemma P_mem (n : ℕ) : P n ∈ S := by
  refine ⟨n+1, fun j hj => ?_⟩
  rw [D_P, if_neg (by omega)]

lemma not_mem_closure (T : Operators) (h : ∀ n, D n T = 1) :
    T ∉ S.topologicalClosure := by
  intro ht
  have ht' : T ∈ closure (S : Set Operators) := ht
  obtain ⟨U, hU, hdist⟩ := Metric.mem_closure_iff.mp ht' 1 (by norm_num)
  obtain ⟨N, hN⟩ := hU
  have hb := D_bound N (T - U)
  rw [map_sub, h N, hN N le_rfl, sub_zero, norm_one] at hb
  rw [dist_eq_norm] at hdist
  linarith

end OMA.P_mo_380464

open OMA.P_mo_380464

theorem OMA.solution : type_of% @OMA.S_mo_380464.main := by
  refine ⟨P, weak_integrable, ?_⟩
  intro h
  obtain ⟨T, hT⟩ := h Set.univ MeasurableSet.univ
  simp only [Measure.restrict_univ] at hT
  have hd : ∀ n, D n T = 1 := by
    intro n
    rw [← hT (D n), integral_countable (weak_integrable (D n))]
    simp only [count_real_singleton, one_smul, D_P]
    rw [tsum_eq_single n]
    · simp
    · intro b hb
      simp [Ne.symm hb]
  let C := S.topologicalClosure
  haveI : IsClosed (C : Set Operators) := S.isClosed_topologicalClosure
  let q := C.mkQL
  have hqn : ‖q T‖ ≠ 0 := by
    change ‖(T : Operators ⧸ C.toAddSubgroup)‖ ≠ 0
    intro he
    exact not_mem_closure T hd ((QuotientAddGroup.norm_mk_eq_zero (S := C.toAddSubgroup)).mp he)
  obtain ⟨g, hg, hgT⟩ := exists_dual_vector ℂ (q T) hqn
  have hz : ∀ n, q (P n) = 0 := by
    intro n
    change Submodule.Quotient.mk (P n) = (0 : Operators ⧸ C)
    rw [Submodule.Quotient.mk_eq_zero]
    exact S.le_topologicalClosure (P_mem n)
  have H := hT (g.comp q)
  simp [hz] at H
  apply hqn
  have he : (‖q T‖ : ℂ) = 0 := hgT.symm.trans H.symm
  exact_mod_cast he
