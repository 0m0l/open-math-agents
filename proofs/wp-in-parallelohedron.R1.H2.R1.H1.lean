import OMAReductions.R_wp_in_parallelohedron_R1_H2_R1

-- Credit: @ordinarybob
-- The Cartesian product of two Dirichlet-Voronoi cells is the Dirichlet-Voronoi cell
-- of the orthogonal direct-sum lattice basis, by Pythagorean decomposition of Euclidean norms.

open OMA.S_wp_in_parallelohedron

theorem OMA.solution : OMA.R_wp_in_parallelohedron_R1_H2_R1.H1 := by
  intro d _ P ⟨k, hk, T, b₁, b₂, hP⟩
  let E_split :
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (d - k))) ≃ₗ[ℝ]
        EuclideanSpace ℝ (Fin d) := {
    toFun := fun p => WithLp.toLp 2 (fun idx : Fin d =>
      if h : idx.1 < k then p.1 ⟨idx.1, h⟩ else p.2 ⟨idx.1 - k, by omega⟩)
    invFun := fun x =>
      (WithLp.toLp 2 (fun i : Fin k => x ⟨i.1, by omega⟩),
       WithLp.toLp 2 (fun j : Fin (d - k) => x ⟨k + j.1, by omega⟩))
    map_add' := fun p q => by
      ext idx
      dsimp
      split_ifs <;> rfl
    map_smul' := fun r p => by
      ext idx
      dsimp
      split_ifs <;> rfl
    left_inv := fun p => by
      refine Prod.ext ?_ ?_
      · ext i
        dsimp
        rw [dif_pos i.2]
      · ext j
        dsimp
        have hnot : ¬ (k + j.1 < k) := by omega
        rw [dif_neg hnot]
        have hidx : (⟨k + j.1 - k, by omega⟩ : Fin (d - k)) = j := by
          ext; dsimp; omega
        change p.2.ofLp ⟨k + j.1 - k, by omega⟩ = p.2.ofLp j
        rw [hidx]
    right_inv := fun x => by
      ext idx
      dsimp
      split_ifs with h
      · rfl
      · have hidx : (⟨k + (idx.1 - k), by omega⟩ : Fin d) = idx := by
          ext; dsimp; omega
        change x.ofLp ⟨k + (idx.1 - k), by omega⟩ = x.ofLp idx
        rw [hidx]
  }
  let e_idx : Fin k ⊕ Fin (d - k) ≃ Fin d := finSumFinEquiv.trans (finCongr (by omega))
  let b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
    ((b₁.prod b₂).reindex e_idx).map E_split
  have hnorm_sq : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖x‖ ^ 2 = ‖(E_split.symm x).1‖ ^ 2 + ‖(E_split.symm x).2‖ ^ 2 := by
    intro x
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    rw [← Fintype.sum_equiv e_idx (fun t => ‖x (e_idx t)‖ ^ 2) (fun idx => ‖x idx‖ ^ 2)
      (fun _ => rfl)]
    rw [Fintype.sum_sum_type]
    congr 1
  have hlat_fwd : ∀ v ∈ lattice b,
      (E_split.symm v).1 ∈ lattice b₁ ∧ (E_split.symm v).2 ∈ lattice b₂ := by
    intro v hv
    unfold lattice at hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨idx, rfl⟩
      have hsymm : E_split.symm (b idx) = (b₁.prod b₂) (e_idx.symm idx) := by simp [b]
      rw [hsymm]
      rcases e_idx.symm idx with i | j
      · rw [b₁.prod_apply_inl_fst, b₁.prod_apply_inl_snd]
        exact ⟨Submodule.subset_span ⟨i, rfl⟩, Submodule.zero_mem _⟩
      · rw [b₁.prod_apply_inr_fst, b₁.prod_apply_inr_snd]
        exact ⟨Submodule.zero_mem _, Submodule.subset_span ⟨j, rfl⟩⟩
    · rw [map_zero]
      exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
    · intro x y _ _ hx hy
      rw [map_add]
      exact ⟨Submodule.add_mem _ hx.1 hy.1, Submodule.add_mem _ hx.2 hy.2⟩
    · intro n x _ hx
      rw [map_zsmul]
      exact ⟨Submodule.smul_mem _ n hx.1, Submodule.smul_mem _ n hx.2⟩
  have hinl : ∀ u ∈ lattice b₁, E_split (u, 0) ∈ lattice b := by
    intro u hu
    unfold lattice at hu ⊢
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨i, rfl⟩
      have hbi : b (e_idx (Sum.inl i)) = E_split (b₁ i, 0) := by
        have hpair : (b₁.prod b₂) (Sum.inl i) = (b₁ i, 0) :=
          Prod.ext (b₁.prod_apply_inl_fst b₂ i) (b₁.prod_apply_inl_snd b₂ i)
        simp [b, hpair]
      rw [← hbi]
      exact Submodule.subset_span ⟨e_idx (Sum.inl i), rfl⟩
    · change E_split 0 ∈ _
      rw [map_zero]
      exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      have hadd : (x + y, (0 : EuclideanSpace ℝ (Fin (d - k)))) = (x, 0) + (y, 0) := by
        ext <;> simp
      rw [hadd, map_add]
      exact Submodule.add_mem _ hx hy
    · intro n x _ hx
      have hsmul : (n • x, (0 : EuclideanSpace ℝ (Fin (d - k)))) = n • (x, 0) := by
        ext <;> simp
      rw [hsmul, map_zsmul]
      exact Submodule.smul_mem _ n hx
  have hinr : ∀ w ∈ lattice b₂, E_split (0, w) ∈ lattice b := by
    intro w hw
    unfold lattice at hw ⊢
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨j, rfl⟩
      have hbj : b (e_idx (Sum.inr j)) = E_split (0, b₂ j) := by
        have hpair : (b₁.prod b₂) (Sum.inr j) = (0, b₂ j) :=
          Prod.ext (b₁.prod_apply_inr_fst b₂ j) (b₁.prod_apply_inr_snd b₂ j)
        simp [b, hpair]
      rw [← hbj]
      exact Submodule.subset_span ⟨e_idx (Sum.inr j), rfl⟩
    · change E_split 0 ∈ _
      rw [map_zero]
      exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      have hadd : ((0 : EuclideanSpace ℝ (Fin k)), x + y) = (0, x) + (0, y) := by
        ext <;> simp
      rw [hadd, map_add]
      exact Submodule.add_mem _ hx hy
    · intro n x _ hx
      have hsmul : ((0 : EuclideanSpace ℝ (Fin k)), n • x) = n • (0, x) := by
        ext <;> simp
      rw [hsmul, map_zsmul]
      exact Submodule.smul_mem _ n hx
  refine ⟨T.symm, b, ?_⟩
  rw [hP]
  have himg : T.symm '' (T '' {x : EuclideanSpace ℝ (Fin d) |
      WithLp.toLp 2 (fun i : Fin k => x ⟨i.1, by omega⟩) ∈ voronoiCell b₁ ∧
      WithLp.toLp 2 (fun j : Fin (d - k) => x ⟨k + j.1, by omega⟩) ∈ voronoiCell b₂}) =
      {x : EuclideanSpace ℝ (Fin d) |
        WithLp.toLp 2 (fun i : Fin k => x ⟨i.1, by omega⟩) ∈ voronoiCell b₁ ∧
        WithLp.toLp 2 (fun j : Fin (d - k) => x ⟨k + j.1, by omega⟩) ∈ voronoiCell b₂} := by
    ext x
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rwa [T.symm_apply_apply]
    · intro hx
      exact ⟨T x, ⟨x, hx, rfl⟩, T.symm_apply_apply x⟩
  rw [himg]
  ext x
  constructor
  · rintro ⟨hx₁, hx₂⟩ v hv
    obtain ⟨hv₁, hv₂⟩ := hlat_fwd v hv
    have h1 : ‖(E_split.symm x).1‖ ≤ ‖(E_split.symm x).1 - (E_split.symm v).1‖ := hx₁ _ hv₁
    have h2 : ‖(E_split.symm x).2‖ ≤ ‖(E_split.symm x).2 - (E_split.symm v).2‖ := hx₂ _ hv₂
    have hsq1 : ‖(E_split.symm x).1‖ ^ 2 ≤ ‖(E_split.symm x).1 - (E_split.symm v).1‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hsq2 : ‖(E_split.symm x).2‖ ^ 2 ≤ ‖(E_split.symm x).2 - (E_split.symm v).2‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h2 2
    have hsub : E_split.symm (x - v) = E_split.symm x - E_split.symm v := map_sub _ _ _
    have hsq : ‖x‖ ^ 2 ≤ ‖x - v‖ ^ 2 := by
      rw [hnorm_sq x, hnorm_sq (x - v), hsub]
      change ‖(E_split.symm x).1‖ ^ 2 + ‖(E_split.symm x).2‖ ^ 2 ≤
        ‖(E_split.symm x).1 - (E_split.symm v).1‖ ^ 2 +
        ‖(E_split.symm x).2 - (E_split.symm v).2‖ ^ 2
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  · intro hx
    constructor
    · intro u hu
      have hle := hx (E_split (u, 0)) (hinl u hu)
      have hsq : ‖x‖ ^ 2 ≤ ‖x - E_split (u, 0)‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
      rw [hnorm_sq x, hnorm_sq (x - E_split (u, 0)), map_sub, E_split.symm_apply_apply] at hsq
      have hsq1 : ‖(E_split.symm x).1‖ ^ 2 ≤ ‖(E_split.symm x).1 - u‖ ^ 2 := by
        change ‖(E_split.symm x).1‖ ^ 2 + ‖(E_split.symm x).2‖ ^ 2 ≤
          ‖(E_split.symm x).1 - u‖ ^ 2 + ‖(E_split.symm x).2 - 0‖ ^ 2 at hsq
        rw [sub_zero] at hsq
        linarith
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq1
    · intro w hw
      have hle := hx (E_split (0, w)) (hinr w hw)
      have hsq : ‖x‖ ^ 2 ≤ ‖x - E_split (0, w)‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
      rw [hnorm_sq x, hnorm_sq (x - E_split (0, w)), map_sub, E_split.symm_apply_apply] at hsq
      have hsq2 : ‖(E_split.symm x).2‖ ^ 2 ≤ ‖(E_split.symm x).2 - w‖ ^ 2 := by
        change ‖(E_split.symm x).1‖ ^ 2 + ‖(E_split.symm x).2‖ ^ 2 ≤
          ‖(E_split.symm x).1 - 0‖ ^ 2 + ‖(E_split.symm x).2 - w‖ ^ 2 at hsq
        rw [sub_zero] at hsq
        linarith
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq2
