-- Credit: @GusEllerm
import OMAReductions.R_wpc_log_rank_conjecture_R4

/-!
# Row-count bound for twin-free Boolean matrices (H2)
A Boolean matrix `f : Fin m → Fin n → Bool` with pairwise distinct rows satisfies
`m ≤ 2 ^ (commMatrix f).rank`, since every column lies in the span of a linearly
independent subset of columns of size at most `rank`, so rows are determined by
their values on that subset.
-/

open OMA.S_wpc_log_rank_conjecture in
theorem OMA.solution : OMA.R_wpc_log_rank_conjecture_R4.H2 := by
  classical
  intro m n f hf
  let M : Matrix (Fin m) (Fin n) ℝ := commMatrix f
  let col : Fin n → (Fin m → ℝ) := fun j i => M i j
  have hcol_mem : ∀ j : Fin n, col j ∈ LinearMap.range M.mulVecLin := by
    intro j
    refine ⟨Pi.single j (1 : ℝ), ?_⟩
    ext i
    simp [col, Matrix.mulVec, dotProduct, Pi.single_apply]
  obtain ⟨B, hB_sub, hB_span, hB_ind⟩ := exists_linearIndependent ℝ (Set.range col)
  have hB_fin : B.Finite := (Set.finite_range col).subset hB_sub
  let _ : Fintype B := hB_fin.fintype
  have hB_range : ∀ v : B, v.1 ∈ LinearMap.range M.mulVecLin := by
    intro v
    obtain ⟨j, hj⟩ := hB_sub v.2
    rw [← hj]
    exact hcol_mem j
  have hcard_le_rank : Fintype.card B ≤ M.rank := by
    let g : B → LinearMap.range M.mulVecLin := fun v => ⟨v.1, hB_range v⟩
    have hg_ind : LinearIndependent ℝ g :=
      LinearIndependent.of_comp (LinearMap.range M.mulVecLin).subtype hB_ind
    exact hg_ind.fintype_card_le_finrank
  let Φ : Fin m → (B → Bool) := fun i v => decide (v.1 i = 1)
  have hΦ_inj : Function.Injective Φ := by
    intro i₁ i₂ hΦ
    have hB_eq : ∀ v ∈ B, v i₁ = v i₂ := by
      intro v hv
      have hdec : decide (v i₁ = 1) = decide (v i₂ = 1) := congrFun hΦ ⟨v, hv⟩
      obtain ⟨j, rfl⟩ := hB_sub hv
      have h1 : col j i₁ = if f i₁ j then (1 : ℝ) else 0 := rfl
      have h2 : col j i₂ = if f i₂ j then (1 : ℝ) else 0 := rfl
      rw [h1, h2] at hdec ⊢
      cases h1' : f i₁ j <;> cases h2' : f i₂ j <;> simp [h1', h2'] at hdec ⊢
    have hspan_eq : ∀ w ∈ Submodule.span ℝ B, w i₁ = w i₂ := by
      intro w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · exact hB_eq
      · rfl
      · intro x y _ _ hx hy; simp [hx, hy]
      · intro a x _ hx; simp [hx]
    apply hf
    funext j
    have hj_mem : col j ∈ Submodule.span ℝ B := by
      rw [hB_span]
      exact Submodule.subset_span ⟨j, rfl⟩
    have hcol_eq := hspan_eq (col j) hj_mem
    change (if f i₁ j then (1 : ℝ) else 0) = (if f i₂ j then (1 : ℝ) else 0) at hcol_eq
    cases h1 : f i₁ j <;> cases h2 : f i₂ j <;> simp [h1, h2] at hcol_eq ⊢
  have hm_le : m ≤ 2 ^ Fintype.card B := by
    have := Fintype.card_le_of_injective Φ hΦ_inj
    simpa [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool] using this
  exact le_trans hm_le (Nat.pow_le_pow_right (by norm_num) hcard_le_rank)
