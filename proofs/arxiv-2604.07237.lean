import OMAStatements.S_arxiv_2604_07237
import Mathlib

open OMA.S_arxiv_2604_07237

theorem OMA.walk_dist {X : Type*} [MetricSpace X] {r : ℝ} {U : Set X} {u v : U}
    (p : (stepGraph r U).Walk u v) : dist u.val v.val ≤ p.length * r := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rename_i a b c
    have h1 : dist a.val b.val ≤ r := h.2
    calc dist a.val c.val ≤ dist a.val b.val + dist b.val c.val := dist_triangle _ _ _
      _ ≤ r + p.length * r := add_le_add h1 ih
      _ = (SimpleGraph.Walk.cons h p).length * r := by
        simp [SimpleGraph.Walk.length_cons]; ring

theorem OMA.comp_dist {X : Type*} [MetricSpace X] {r : ℝ} (hr : 0 ≤ r) {U : Set X} {N : ℕ}
    (C : (stepGraph r U).ConnectedComponent) (hC : C.supp.encard ≤ N) {u v : U}
    (hu : u ∈ C.supp) (hv : v ∈ C.supp) : dist u.val v.val ≤ N * r := by
  classical
  have hreach : (stepGraph r U).Reachable u v := by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu hv
    exact SimpleGraph.ConnectedComponent.exact (hu.trans hv.symm)
  obtain ⟨p⟩ := hreach
  let q := p.bypass
  have hq : q.IsPath := p.bypass_isPath
  have hsub : (q.support.toFinset : Set U) ⊆ C.supp := by
    intro w hw
    have hw : w ∈ q.support := by simpa using hw
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu ⊢
    rw [← hu]
    exact SimpleGraph.ConnectedComponent.sound ⟨(q.takeUntil w hw).reverse⟩
  have hcard := (Set.encard_le_encard hsub).trans hC
  rw [Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup hq.support_nodup,
    SimpleGraph.Walk.length_support] at hcard
  have hlen : q.length + 1 ≤ N := by exact_mod_cast hcard
  calc dist u.val v.val ≤ q.length * r := OMA.walk_dist q
    _ ≤ N * r := by
      apply mul_le_mul_of_nonneg_right _ hr
      exact_mod_cast (by omega : q.length ≤ N)

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_07237.main := by
  intro X _ d hbg hcov r hr
  obtain ⟨U, N, hU, hN⟩ := hcov (2 * r) (by linarith)
  refine ⟨fun i => Set.range (fun C : (stepGraph (2 * r) (U i)).ConnectedComponent =>
      Subtype.val '' C.supp), N * (2 * r), ?_, ?_, ?_⟩
  · intro x
    obtain ⟨i, hi⟩ := hU x
    exact ⟨i, _, ⟨(stepGraph (2 * r) (U i)).connectedComponentMk ⟨x, hi⟩, rfl⟩,
      ⟨⟨x, hi⟩, SimpleGraph.ConnectedComponent.connectedComponentMk_mem, rfl⟩⟩
  · rintro i S ⟨C, rfl⟩ x ⟨u, hu, rfl⟩ y ⟨v, hv, rfl⟩
    exact OMA.comp_dist (by linarith) C (hN i C) hu hv
  · rintro i S T ⟨C, rfl⟩ ⟨C', rfl⟩ hne
    refine ⟨2 * r, by linarith, ?_⟩
    rintro x ⟨u, hu, rfl⟩ y ⟨v, hv, rfl⟩
    by_contra hlt
    rw [not_le] at hlt
    apply hne
    have hCC : C = C' := by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu hv
      rw [← hu, ← hv]
      apply SimpleGraph.ConnectedComponent.sound
      by_cases huv : u = v
      · rw [huv]
      · exact SimpleGraph.Adj.reachable ⟨huv, hlt.le⟩
    rw [hCC]
