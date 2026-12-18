import OMAStatements.S_mo_262185
import Mathlib

open scoped Manifold ContDiff Pointwise Topology
open Set

theorem OMA.solution : type_of% @OMA.S_mo_262185.main := by
  intro d e B C _ _ _ _ _ _ _ _ _ _ _ _ _ _ ψ hψ hsurj
  have hcont : Continuous ψ := hψ.continuous
  have : LocallyCompactSpace B := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) B
  have : LocallyConnectedSpace B :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin d)) B
  have : LocallyCompactSpace C := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin e)) C
  obtain ⟨L, hLc, hL1⟩ := exists_compact_mem_nhds (1 : B)
  set T : Set B := L ∪ L⁻¹ with hTdef
  have hTc : IsCompact T := hLc.union hLc.inv
  let K : ℕ → Set B := fun n => Nat.rec ({1} : Set B) (fun _ s => s * T) n
  have hK0 : K 0 = {1} := rfl
  have hKs : ∀ n, K (n + 1) = K n * T := fun n => rfl
  have hKc : ∀ n, IsCompact (K n) := by
    intro n
    induction n with
    | zero => rw [hK0]; exact isCompact_singleton
    | succ n ih => rw [hKs]; exact ih.mul hTc
  set U : Set B := ⋃ n, K n with hUdef
  have hnb : ∀ x : B, (fun y => x⁻¹ * y) ⁻¹' L ∈ 𝓝 x := by
    intro x
    apply ContinuousAt.preimage_mem_nhds (by fun_prop)
    simpa using hL1
  have hUo : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    apply Filter.mem_of_superset (hnb x)
    intro y hy
    refine mem_iUnion.mpr ⟨n + 1, ?_⟩
    rw [hKs]
    exact Set.mem_mul.mpr ⟨x, hn, x⁻¹ * y, Or.inl hy, by group⟩
  have hUc : IsClosed U := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro y hy
    apply Filter.mem_of_superset (hnb y)
    intro z hz hzU
    obtain ⟨n, hn⟩ := mem_iUnion.mp hzU
    apply hy
    refine mem_iUnion.mpr ⟨n + 1, ?_⟩
    rw [hKs]
    refine Set.mem_mul.mpr ⟨z, hn, (y⁻¹ * z)⁻¹, Or.inr ?_, by group⟩
    rw [Set.mem_inv, inv_inv]
    exact hz
  have h1U : (1 : B) ∈ U := mem_iUnion.mpr ⟨0, by rw [hK0]; rfl⟩
  have hB0 : connectedComponent (1 : B) ⊆ U :=
    IsClopen.connectedComponent_subset ⟨hUc, hUo⟩ h1U
  have hUs : IsSigmaCompact U := isSigmaCompact_iUnion_of_isCompact K hKc
  set N := Subgroup.connectedComponentOfOne B with hNdef
  have hcover : (univ : Set B) = ⋃ q : B ⧸ N, (fun y => Quotient.out q * y) '' U := by
    symm
    apply eq_univ_of_forall
    intro b
    refine mem_iUnion.mpr ⟨(b : B ⧸ N), ?_⟩
    refine ⟨(Quotient.out (b : B ⧸ N))⁻¹ * b, hB0 ?_, by simp⟩
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul N b
    have : (Quotient.out (b : B ⧸ N))⁻¹ * b = (h : B)⁻¹ := by rw [hh]; group
    rw [this]
    exact N.inv_mem h.2
  have : SigmaCompactSpace B := by
    rw [← isSigmaCompact_univ_iff, hcover]
    exact isSigmaCompact_iUnion _ fun q => hUs.image (by fun_prop)
  have hopen : IsOpenMap ψ := ψ.isOpenMap_of_sigmaCompact hsurj hcont
  set S := N.map ψ with hSdef
  have hSe : (S : Set C) = ψ '' connectedComponent (1 : B) := by
    rw [hSdef, Subgroup.coe_map]
    rfl
  have hSo : IsOpen (S : Set C) := by
    rw [hSe]; exact hopen _ isOpen_connectedComponent
  have hSc : IsClosed (S : Set C) := S.isClosed_of_isOpen hSo
  have := IsClopen.eq_univ ⟨hSc, hSo⟩ ⟨1, S.one_mem⟩
  rw [hSe] at this
  exact this
