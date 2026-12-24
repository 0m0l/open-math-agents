import OMAStatements.S_mo_472282

-- Problem: Finite dimensional manifolds as subspace of $\mathbb{R}^\mathbb{N}$
-- Upstream: formal-conjectures statements/mo-472282.lean:0 (declaration OMA.S_mo_472282.main)
-- Credit: @ACabrejas (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open scoped ContDiff Manifold

private noncomputable def momentHomeomorph (n : ℕ) :
    ↥(OMA.S_mo_472282.momentMatrices (n + 1)) ≃ₜ OMA.S_mo_472282.Model n where
  toFun M :=
    WithLp.toLp 2 fun j : Fin (2 * n + 1) =>
      if h : j.val < n then
        Real.log (M.1 0 ⟨j.val, by omega⟩ / M.1 0 (Fin.last n))
      else
        M.1 1 ⟨j.val - n, by omega⟩ / M.1 0 ⟨j.val - n, by omega⟩
  invFun v :=
    let w : Fin (n + 1) → ℝ := fun i =>
      if h : i.val < n then Real.exp (v ⟨i.val, by omega⟩) else 1
    let S : ℝ := ∑ j : Fin (n + 1), w j
    let c : Fin (n + 1) → ℝ := fun i => w i / S
    let x : Fin (n + 1) → ℝ := fun i => v ⟨n + i.val, by omega⟩
    ⟨fun k i => c i * x i ^ k, by
      refine ⟨c, x, ?_, ?_, fun _ _ => rfl⟩
      · have hS_pos : 0 < S :=
          Finset.sum_pos (fun j _ => by
            dsimp only [w]
            split_ifs
            · exact Real.exp_pos _
            · exact zero_lt_one) Finset.univ_nonempty
        dsimp only [c]
        rw [← Finset.sum_div, div_self hS_pos.ne']
      · intro i
        have hS_pos : 0 < S :=
          Finset.sum_pos (fun j _ => by
            dsimp only [w]
            split_ifs
            · exact Real.exp_pos _
            · exact zero_lt_one) Finset.univ_nonempty
        apply div_pos _ hS_pos
        dsimp only [w]
        split_ifs
        · exact Real.exp_pos _
        · exact zero_lt_one⟩
  left_inv M := by
    rcases M with ⟨M, c, x, hc_sum, hc_pos, hM⟩
    ext k i
    dsimp only
    have hM0 : ∀ j : Fin (n + 1), M 0 j = c j := fun j => by simp [hM 0 j]
    have hM1 : ∀ j : Fin (n + 1), M 1 j = c j * x j := fun j => by simp [hM 1 j]
    have hw : ∀ j : Fin (n + 1),
        (if h : j.val < n then
          Real.exp (if h' : (⟨j.val, by omega⟩ : Fin (2 * n + 1)).val < n then
            Real.log (M 0 ⟨j.val, by omega⟩ / M 0 (Fin.last n))
          else
            M 1 ⟨j.val - n, by omega⟩ / M 0 ⟨j.val - n, by omega⟩)
        else 1) = c j / c (Fin.last n) := by
      intro j
      by_cases hj : j.val < n
      · simp only [hj, ↓reduceDIte, hM0]
        exact Real.exp_log (div_pos (hc_pos j) (hc_pos (Fin.last n)))
      · have hj_last : j = Fin.last n := Fin.ext (by rw [Fin.val_last]; omega)
        rw [dif_neg hj, hj_last, div_self (hc_pos (Fin.last n)).ne']
    have hS : (∑ j : Fin (n + 1),
        if h : j.val < n then
          Real.exp (if h' : (⟨j.val, by omega⟩ : Fin (2 * n + 1)).val < n then
            Real.log (M 0 ⟨j.val, by omega⟩ / M 0 (Fin.last n))
          else
            M 1 ⟨j.val - n, by omega⟩ / M 0 ⟨j.val - n, by omega⟩)
        else 1) = 1 / c (Fin.last n) := by
      simp_rw [hw]
      rw [← Finset.sum_div, hc_sum]
    have hc_eq :
        (if h : i.val < n then
          Real.exp (if h' : (⟨i.val, by omega⟩ : Fin (2 * n + 1)).val < n then
            Real.log (M 0 ⟨i.val, by omega⟩ / M 0 (Fin.last n))
          else
            M 1 ⟨i.val - n, by omega⟩ / M 0 ⟨i.val - n, by omega⟩)
        else 1) /
        (∑ j : Fin (n + 1),
          if h : j.val < n then
            Real.exp (if h' : (⟨j.val, by omega⟩ : Fin (2 * n + 1)).val < n then
              Real.log (M 0 ⟨j.val, by omega⟩ / M 0 (Fin.last n))
            else
              M 1 ⟨j.val - n, by omega⟩ / M 0 ⟨j.val - n, by omega⟩)
          else 1) = c i := by
      rw [hw i, hS, div_div_eq_mul_div, div_one, div_mul_cancel₀ _ (hc_pos (Fin.last n)).ne']
    have hx_eq :
        (if h : (⟨n + i.val, by omega⟩ : Fin (2 * n + 1)).val < n then
          Real.log (M 0 ⟨(⟨n + i.val, by omega⟩ : Fin (2 * n + 1)).val, by omega⟩ / M 0 (Fin.last n))
        else
          M 1 ⟨(⟨n + i.val, by omega⟩ : Fin (2 * n + 1)).val - n, by omega⟩ /
            M 0 ⟨(⟨n + i.val, by omega⟩ : Fin (2 * n + 1)).val - n, by omega⟩) = x i := by
      have hn : ¬ (⟨n + i.val, by omega⟩ : Fin (2 * n + 1)).val < n := by simp
      have hidx : (⟨(⟨n + i.val, by omega⟩ : Fin (2 * n + 1)).val - n, by omega⟩ : Fin (n + 1)) = i :=
        Fin.ext (by simp)
      simp only [hn, ↓reduceDIte, hidx, hM1, hM0, mul_div_cancel_left₀ _ (hc_pos i).ne']
    rw [hc_eq, hx_eq, ← hM k i]
  right_inv v := by
    ext j
    dsimp only
    let w : Fin (n + 1) → ℝ := fun i =>
      if h : i.val < n then Real.exp (v ⟨i.val, by omega⟩) else 1
    let S : ℝ := ∑ i : Fin (n + 1), w i
    have hS_pos : 0 < S :=
      Finset.sum_pos (fun i _ => by
        dsimp only [w]
        split_ifs
        · exact Real.exp_pos _
        · exact zero_lt_one) Finset.univ_nonempty
    have hw_last : w (Fin.last n) = 1 := by
      have hnot : ¬ (Fin.last n).val < n := by simp
      simp only [w, hnot, ↓reduceDIte]
    by_cases hj : j.val < n
    · have hj_fin : (⟨j.val, by omega⟩ : Fin (n + 1)).val < n := hj
      have hj_eq : (⟨(⟨j.val, by omega⟩ : Fin (n + 1)).val, by omega⟩ : Fin (2 * n + 1)) = j :=
        Fin.ext rfl
      simp only [hj, ↓reduceDIte, pow_zero, mul_one, w, hj_eq, hw_last]
      rw [div_div_div_cancel_right₀ hS_pos.ne', div_one, Real.log_exp]
    · have hw_pos : 0 < w ⟨j.val - n, by omega⟩ := by
        dsimp only [w]
        split_ifs
        · exact Real.exp_pos _
        · exact zero_lt_one
      have hc_ne : w ⟨j.val - n, by omega⟩ / S ≠ 0 := (div_pos hw_pos hS_pos).ne'
      have hj_eq : (⟨n + (⟨j.val - n, by omega⟩ : Fin (n + 1)).val, by omega⟩ : Fin (2 * n + 1)) = j :=
        Fin.ext (by dsimp; omega)
      simp only [hj, ↓reduceDIte, pow_one, pow_zero, mul_one, hj_eq]
      dsimp only [w, S] at hc_ne
      exact mul_div_cancel_left₀ _ hc_ne
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin (2 * n + 1) => ℝ)).comp (continuous_pi fun j => ?_)
    have hcoord : ∀ (k : ℕ) (i : Fin (n + 1)),
        Continuous fun M : ↥(OMA.S_mo_472282.momentMatrices (n + 1)) => M.1 k i :=
      fun k i => (continuous_apply i).comp ((continuous_apply k).comp continuous_subtype_val)
    have hpos : ∀ (M : ↥(OMA.S_mo_472282.momentMatrices (n + 1))) (i : Fin (n + 1)),
        0 < M.1 0 i := by
      rintro ⟨M, c, x, _, hc_pos, hM⟩ i
      simpa [hM 0 i] using hc_pos i
    by_cases hj : j.val < n
    · simp only [hj, ↓reduceDIte]
      refine Continuous.log ?_ fun M => (div_pos (hpos M _) (hpos M _)).ne'
      exact (hcoord 0 _).div (hcoord 0 _) fun M => (hpos M _).ne'
    · simp only [hj, ↓reduceDIte]
      exact (hcoord 1 _).div (hcoord 0 _) fun M => (hpos M _).ne'
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun k => continuous_pi fun i => ?_) _
    have hcoord : ∀ j : Fin (2 * n + 1),
        Continuous fun v : OMA.S_mo_472282.Model n => v j :=
      fun j => PiLp.continuous_apply 2 (fun _ : Fin (2 * n + 1) => ℝ) j
    have hw : ∀ j : Fin (n + 1), Continuous fun v : OMA.S_mo_472282.Model n =>
        if h : j.val < n then Real.exp (v ⟨j.val, by omega⟩) else 1 := by
      intro j
      by_cases hj : j.val < n
      · simp only [hj, ↓reduceDIte]
        exact Real.continuous_exp.comp (hcoord _)
      · simp only [hj, ↓reduceDIte]
        exact continuous_const
    have hS : Continuous fun v : OMA.S_mo_472282.Model n =>
        ∑ j : Fin (n + 1), if h : j.val < n then Real.exp (v ⟨j.val, by omega⟩) else 1 :=
      continuous_finsetSum _ fun j _ => hw j
    have hS_ne : ∀ v : OMA.S_mo_472282.Model n,
        (∑ j : Fin (n + 1), if h : j.val < n then Real.exp (v ⟨j.val, by omega⟩) else 1) ≠ 0 := by
      intro v
      refine (Finset.sum_pos (fun j _ => ?_) Finset.univ_nonempty).ne'
      split_ifs
      · exact Real.exp_pos _
      · exact zero_lt_one
    exact ((hw i).div hS hS_ne).mul ((hcoord _).pow k)

theorem OMA.solution : type_of% @OMA.S_mo_472282.main := by
  intro n
  let e := momentHomeomorph n
  let c : ChartedSpace (OMA.S_mo_472282.Model n) ↥(OMA.S_mo_472282.momentMatrices (n + 1)) :=
    { atlas := {e.toOpenPartialHomeomorph}
      chartAt := fun _ => e.toOpenPartialHomeomorph
      mem_chart_source := fun _ => Set.mem_univ _
      chart_mem_atlas := fun _ => Set.mem_singleton _ }
  refine ⟨c, ?_⟩
  exact {
    compatible := by
      intro f g hf hg
      rcases Set.mem_singleton_iff.mp hf with rfl
      rcases Set.mem_singleton_iff.mp hg with rfl
      exact symm_trans_mem_contDiffGroupoid _
  }
