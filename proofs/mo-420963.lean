import OMAStatements.S_mo_420963

private lemma sum_of_apply {k : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]
    (W : Fin k → Submodule ℝ V) (f : ∀ i : Fin k, W i) (j : Fin k) :
    (∑ i : Fin k, DirectSum.of (fun i => W i) i (f i)) j = f j := by
  rw [DFinsupp.finsetSum_apply, Finset.sum_eq_single j]
  · exact DirectSum.of_eq_same (β := fun i => W i) j (f j)
  · intro i _ hij
    exact DirectSum.of_eq_of_ne (β := fun i => W i) i j (f i) hij.symm
  · intro hj
    exact absurd (Finset.mem_univ j) hj

theorem OMA.solution : type_of% @OMA.S_mo_420963.main := by
  classical
  intro V _ _ _ R k W c hInt hdim hc hEin μ hμ
  rw [Module.End.hasEigenvalue_iff] at hμ
  have hne : ∃ v : V, v ∈ R.eigenspace μ ∧ v ≠ 0 := by
    by_contra h
    push Not at h
    apply hμ
    ext v
    simp only [Submodule.mem_bot]
    exact ⟨h v, fun hv => hv ▸ Submodule.zero_mem _⟩
  rcases hne with ⟨v, hv_eig, hv_ne⟩
  have hRv : R v = μ • v := Module.End.mem_eigenspace_iff.mp hv_eig
  obtain ⟨x, hx⟩ := hInt.2 v
  have hx_ne : x ≠ 0 := by
    intro h0
    apply hv_ne
    rw [← hx, h0, map_zero]
  have hex : ∃ j : Fin k, x j ≠ 0 := by
    by_contra h
    push Not at h
    apply hx_ne
    exact DFinsupp.ext h
  rcases hex with ⟨j, hj⟩
  have hx_eq : x = ∑ i : Fin k, DirectSum.of (fun i => W i) i (x i) :=
    DFinsupp.ext fun i => (sum_of_apply W (fun m => x m) i).symm
  have hx_sum : v = ∑ i : Fin k, (x i : V) := by
    calc
      v = DirectSum.coeAddMonoidHom W x := hx.symm
      _ = DirectSum.coeAddMonoidHom W (∑ i : Fin k, DirectSum.of (fun i => W i) i (x i)) :=
          congrArg (DirectSum.coeAddMonoidHom W) hx_eq
      _ = ∑ i : Fin k, (x i : V) := by
          simp only [map_sum, DirectSum.coeAddMonoidHom_of]
  let y1 : DirectSum (Fin k) (fun i => W i) :=
    ∑ i : Fin k, DirectSum.of (fun i => W i) i (μ • x i)
  let y2 : DirectSum (Fin k) (fun i => W i) :=
    ∑ i : Fin k, DirectSum.of (fun i => W i) i (c i • x i)
  have hy1 : DirectSum.coeAddMonoidHom W y1 = R v := by
    rw [hRv, hx_sum, Finset.smul_sum]
    simp only [y1, map_sum, DirectSum.coeAddMonoidHom_of, SetLike.val_smul]
  have hy2 : DirectSum.coeAddMonoidHom W y2 = R v := by
    simp only [y2, map_sum, DirectSum.coeAddMonoidHom_of, SetLike.val_smul]
    rw [hx_sum, map_sum]
    congr 1
    ext i
    exact (hEin i (x i : V) (x i).2).symm
  have hy_eq : y1 = y2 := hInt.1 (hy1.trans hy2.symm)
  have hμ_cj : μ • x j = c j • x j := by
    have h := congrArg (fun z => z j) hy_eq
    simpa only [y1, y2, sum_of_apply] using h
  have hμ_eq : μ = c j := by
    have hsub : (μ - c j) • x j = 0 := by
      rw [sub_smul, hμ_cj, sub_self]
    rcases smul_eq_zero.mp hsub with h0 | h0
    · linarith
    · exact absurd h0 hj
  refine ⟨hμ_eq ▸ hc j, ?_⟩
  have hle : W j ≤ R.eigenspace μ := by
    intro w hw
    rw [Module.End.mem_eigenspace_iff, hμ_eq]
    exact hEin j w hw
  exact le_trans (hdim j) (Submodule.finrank_mono hle)
