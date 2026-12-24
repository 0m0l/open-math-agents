import OMAStatements.S_mo_338642
import Mathlib

namespace OMA.W297_338642

open SimpleGraph

theorem pivot_map {V : Type} {G : SimpleGraph V} (Γ : Subgroup (G ≃g G)) {v : V}
    (hv : OMA.S_mo_338642.IsPivot G Γ v) {γ : G ≃g G} (hγ : γ ∈ Γ) :
    OMA.S_mo_338642.IsPivot G Γ (γ v) := by
  intro w hw
  have hw' : G.Adj v (γ⁻¹ w) := by
    have := (γ⁻¹).map_adj_iff.mpr hw
    rwa [RelIso.inv_apply_self] at this
  obtain ⟨δ, hδ, hδv, hδw⟩ := hv _ hw'
  refine ⟨γ * δ * γ⁻¹, Γ.mul_mem (Γ.mul_mem hγ hδ) (Γ.inv_mem hγ), ?_, ?_⟩
  · simp only [RelIso.mul_apply, RelIso.inv_apply_self, hδv]
  · simp only [RelIso.mul_apply]
    intro h
    apply hδw
    have h2 := congrArg (fun x => γ⁻¹ x) h
    simp only [RelIso.inv_apply_self] at h2
    exact h2

theorem step {V : Type} {G : SimpleGraph V} (hT : G.IsAcyclic) (Γ : Subgroup (G ≃g G)) {a b : V}
    (ha : OMA.S_mo_338642.IsPivot G Γ a) (hb : OMA.S_mo_338642.IsPivot G Γ b)
    (q : G.Walk a b) (hq : q.IsPath) (hl : 0 < q.length) :
    ∃ (c d : V) (q' : G.Walk c d), OMA.S_mo_338642.IsPivot G Γ c ∧
      OMA.S_mo_338642.IsPivot G Γ d ∧ q'.IsPath ∧ q.length + 1 ≤ q'.length := by
  classical
  cases q with
  | nil => simp at hl
  | @cons _ x1 _ h r =>
    rw [Walk.cons_isPath_iff] at hq
    obtain ⟨hr, har⟩ := hq
    obtain ⟨γ, hγ, hγa, hγx⟩ := ha x1 h
    have h' : G.Adj a (γ x1) := by
      have := γ.map_adj_iff.mpr h
      rwa [hγa] at this
    let r' : G.Walk (γ x1) (γ b) := r.map γ.toEmbedding.toHom
    have hr' : r'.IsPath := hr.map γ.injective
    have har' : a ∉ r'.support := by
      simp only [r', Walk.support_map, List.mem_map]
      rintro ⟨y, hy, hya⟩
      have : y = a := γ.injective (hya.trans hγa.symm)
      exact har (this ▸ hy)
    have hdisj : ∀ z, z ∈ r.support → z ∉ r'.support := by
      intro z hz hz'
      let w : G.Walk x1 (γ x1) := (r.takeUntil z hz).append (r'.takeUntil z hz').reverse
      have haw : a ∉ w.support := by
        intro hm
        simp only [w] at hm
        rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hm
        rcases hm with hm | hm
        · exact har (Walk.support_takeUntil_subset_support _ _ hm)
        · exact har' (Walk.support_takeUntil_subset_support _ _ hm)
      have hbr := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT h
      have hmem := SimpleGraph.isBridge_iff_forall_walk_mem_edges.mp hbr (Walk.cons h' w.reverse)
      rw [Walk.edges_cons, List.mem_cons, Walk.edges_reverse, List.mem_reverse] at hmem
      rcases hmem with hm | hm
      · rcases Sym2.eq_iff.mp hm with ⟨-, h2⟩ | ⟨-, h2⟩
        · exact hγx h2.symm
        · exact h.ne h2.symm
      · exact haw (Walk.fst_mem_support_of_mem_edges _ hm)
    refine ⟨b, γ b, r.reverse.append (Walk.cons h.symm (Walk.cons h' r')), hb,
      pivot_map Γ hb hγ, ?_, ?_⟩
    · rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, Walk.support_cons,
        List.tail_cons, Walk.support_reverse, List.nodup_append]
      refine ⟨List.nodup_reverse.mpr hr.support_nodup, List.nodup_cons.mpr ⟨har', hr'.support_nodup⟩, ?_⟩
      intro x hx y hy hxy
      subst hxy
      rw [List.mem_reverse] at hx
      rcases List.mem_cons.mp hy with hy | hy
      · exact har (hy ▸ hx)
      · exact hdisj x hx hy
    · simp [r']

end OMA.W297_338642

theorem OMA.solution : type_of% @OMA.S_mo_338642.main := by
  classical
  intro V _ G hT Γ u v hu hv
  by_contra hne
  have key : ∀ m : ℕ, ∃ (c d : V) (q : G.Walk c d), OMA.S_mo_338642.IsPivot G Γ c ∧
      OMA.S_mo_338642.IsPivot G Γ d ∧ q.IsPath ∧ m + 1 ≤ q.length := by
    intro m
    induction m with
    | zero =>
      obtain ⟨p⟩ := hT.connected.preconnected u v
      refine ⟨u, v, p.bypass, hu, hv, p.bypass_isPath, ?_⟩
      rcases Nat.eq_zero_or_pos p.bypass.length with h0 | h0
      · exact absurd (SimpleGraph.Walk.eq_of_length_eq_zero h0) hne
      · omega
    | succ m ih =>
      obtain ⟨c, d, q, hc, hd, hq, hl⟩ := ih
      obtain ⟨c', d', q', hc', hd', hq', hl'⟩ :=
        OMA.W297_338642.step hT.isAcyclic Γ hc hd q hq (by omega)
      exact ⟨c', d', q', hc', hd', hq', by omega⟩
  obtain ⟨c, d, q, -, -, hq, hl⟩ := key (Fintype.card V)
  have := hq.length_lt
  omega
