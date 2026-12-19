import OMAStatements.S_mo_206710
import Mathlib

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_206710.main := by
  intro Ω _ P _ n m X hlaw hind v ε δ hε hδ hv
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have : {ω : Ω | δ ≤ Real.sqrt (∑ i : Fin 0, (∑ j, X i j ω * v j) ^ 2)} = ∅ := by
      ext ω
      simp [hδ]
    rw [this]
    simp
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  -- every entry is sub-Gaussian with variance proxy 1
  have hae : ∀ i j, AEMeasurable (X i j) P := fun i j =>
    AEMeasurable.of_map_ne_zero (by rw [hlaw i j]; exact IsProbabilityMeasure.ne_zero _)
  have hsub : ∀ i j, HasSubgaussianMGF (X i j) 1 P := by
    intro i j
    refine ⟨fun t => ?_, fun t => ?_⟩
    · have h1 := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t
      rw [← hlaw i j] at h1
      exact (integrable_map_measure (by fun_prop) (hae i j)).mp h1
    · rw [mgf_gaussianReal (hlaw i j)]
      simp
  have hS : ∑ j, v j ^ 2 ≤ ε ^ 2 := (Real.sqrt_le_left hε.le).mp hv
  -- every row is sub-Gaussian with variance proxy ε ^ 2
  have hrow : ∀ i, HasSubgaussianMGF (fun ω => ∑ j, X i j ω * v j) ⟨ε ^ 2, sq_nonneg ε⟩ P := by
    intro i
    have hi : iIndepFun (fun j : Fin m => X i j) P :=
      hind.precomp (g := fun j : Fin m => (i, j)) (fun a b h => by simpa using h)
    have hi2 : iIndepFun (fun j : Fin m => fun ω => v j * X i j ω) P :=
      hi.comp (fun j x => v j * x) (fun j => by fun_prop)
    let c : Fin m → NNReal := fun j => ⟨v j ^ 2, sq_nonneg (v j)⟩
    have h3 := HasSubgaussianMGF.sum_of_iIndepFun hi2 (s := Finset.univ)
      (c := fun j => c j * 1)
      (fun j _ => (hsub i j).const_mul (v j))
    have hc : ((∑ j, c j * 1 : NNReal) : ℝ) ≤ ε ^ 2 := by
      have hcj : ∀ j, ((c j : NNReal) : ℝ) = v j ^ 2 := fun j => rfl
      simp only [NNReal.coe_sum, mul_one, hcj]
      exact hS
    have h4 : (fun ω => ∑ j, X i j ω * v j) = fun ω => ∑ j, v j * X i j ω := by
      funext ω
      exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
    rw [h4]
    refine ⟨h3.integrable_exp_mul, fun t => (h3.mgf_le t).trans (Real.exp_le_exp.mpr ?_)⟩
    have : (0 : ℝ) ≤ t ^ 2 := sq_nonneg t
    show _ ≤ ε ^ 2 * t ^ 2 / 2
    nlinarith
  set t0 : ℝ := δ / Real.sqrt n with ht0
  have hsq : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr hnR
  have ht0pos : 0 < t0 := div_pos hδ hsq
  have ht0sq : t0 ^ 2 = δ ^ 2 / n := by
    rw [ht0, div_pow, Real.sq_sqrt hnR.le]
  have hsub_set : {ω | δ ≤ Real.sqrt (∑ i, (∑ j, X i j ω * v j) ^ 2)} ⊆
      ⋃ i : Fin n, ({ω | t0 ≤ ∑ j, X i j ω * v j} ∪ {ω | t0 ≤ -∑ j, X i j ω * v j}) := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_exists, not_or, not_le] at hcon
    have hlt : ∀ i : Fin n, (∑ j, X i j ω * v j) ^ 2 < t0 ^ 2 := fun i =>
      sq_lt_sq' (by linarith [(hcon i).2]) (hcon i).1
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hsum : ∑ i : Fin n, (∑ j, X i j ω * v j) ^ 2 < ∑ _i : Fin n, t0 ^ 2 :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hlt i)
    have hsum2 : ∑ i : Fin n, (∑ j, X i j ω * v j) ^ 2 < δ ^ 2 := by
      have : ∑ _i : Fin n, t0 ^ 2 = δ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ht0sq]
        field_simp
      linarith
    have : Real.sqrt (∑ i : Fin n, (∑ j, X i j ω * v j) ^ 2) < δ :=
      (Real.sqrt_lt' hδ).mpr hsum2
    exact absurd hω (not_le.mpr this)
  have hexp : -t0 ^ 2 / (2 * ε ^ 2) = -δ ^ 2 / (2 * n * ε ^ 2) := by
    rw [ht0sq]
    field_simp
  have hone : ∀ i : Fin n,
      P.real ({ω | t0 ≤ ∑ j, X i j ω * v j} ∪ {ω | t0 ≤ -∑ j, X i j ω * v j}) ≤
        2 * Real.exp (-δ ^ 2 / (2 * n * ε ^ 2)) := by
    intro i
    have h1 := (hrow i).measure_ge_le ht0pos.le
    have h2 := (hrow i).neg.measure_ge_le ht0pos.le
    have h1' : P.real {ω | t0 ≤ ∑ j, X i j ω * v j} ≤ Real.exp (-δ ^ 2 / (2 * n * ε ^ 2)) := by
      rw [← hexp]; exact h1
    have h2' : P.real {ω | t0 ≤ -∑ j, X i j ω * v j} ≤ Real.exp (-δ ^ 2 / (2 * n * ε ^ 2)) := by
      rw [← hexp]; exact h2
    calc _ ≤ _ := measureReal_union_le _ _
      _ ≤ _ := by linarith
  calc P.real {ω | δ ≤ Real.sqrt (∑ i, (∑ j, X i j ω * v j) ^ 2)}
      ≤ P.real (⋃ i : Fin n, ({ω | t0 ≤ ∑ j, X i j ω * v j} ∪ {ω | t0 ≤ -∑ j, X i j ω * v j})) :=
        measureReal_mono hsub_set
    _ ≤ ∑ i : Fin n, P.real ({ω | t0 ≤ ∑ j, X i j ω * v j} ∪ {ω | t0 ≤ -∑ j, X i j ω * v j}) :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin n, 2 * Real.exp (-δ ^ 2 / (2 * n * ε ^ 2)) :=
        Finset.sum_le_sum (fun i _ => hone i)
    _ = 2 * n * Real.exp (-δ ^ 2 / (2 * n * ε ^ 2)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
