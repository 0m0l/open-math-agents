import OMAStatements.S_mo_206075
import Mathlib

/-!
Extend an independent set through the filtration one level at a time.
Split each spanning expression into old vectors and vectors in the level.
Apply the construction first inside the kernel and then in the whole space.
-/

theorem OMA.solution : type_of% @OMA.S_mo_206075.main := by
  intro k V W _ _ _ _ _ f F n hF hn
  have build (P : ℕ → Submodule k V) (hp : Monotone P)
      (B : Set V) (hb : LinearIndepOn k id B)
      (hc : ∀ i ≤ n, Submodule.span k B ⊓ P i ≤ Submodule.span k (B ∩ (P i : Set V))) :
      ∀ m ≤ n + 1, ∃ T : Set V, B ⊆ T ∧ LinearIndepOn k id T ∧
        T ⊆ B ∪ (P m : Set V) ∧
        ∀ i < m, Submodule.span k (T ∩ (P i : Set V)) = P i := by
    intro m
    induction m with
    | zero =>
      exact fun _ => ⟨B, Set.Subset.rfl, hb, Set.subset_union_left, fun i h => by omega⟩
    | succ m ih =>
      intro h
      obtain ⟨S, hbs, hs, hsub, hold⟩ := ih (by omega)
      obtain ⟨T, ht, hst, hsp, hli⟩ := exists_linearIndepOn_id_extension hs hsub
      have hbt := hbs.trans hst
      refine ⟨T, hbt, hli, ht.trans (Set.union_subset_union_right B (hp (Nat.le_succ m))), ?_⟩
      intro i hi
      refine le_antisymm (Submodule.span_le.mpr Set.inter_subset_right) ?_
      by_cases him : i < m
      · exact (hold i him).symm.le.trans (Submodule.span_mono
          (Set.inter_subset_inter hst Set.Subset.rfl))
      have hie : i = m := by omega
      subst i
      let L := Submodule.span k (T ∩ (P m : Set V))
      have hL : L ≤ P m := Submodule.span_le.mpr Set.inter_subset_right
      have hle : Submodule.span k T ≤ Submodule.span k B ⊔ L := by
        apply Submodule.span_le.mpr
        intro x hx
        rcases ht hx with hxb | hxp
        · exact Submodule.mem_sup_left (Submodule.subset_span hxb)
        · exact Submodule.mem_sup_right (Submodule.subset_span ⟨hx, hxp⟩)
      intro x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (hle (hsp (Or.inr hx)))
      have hyp : y ∈ P m := by simpa using (P m).sub_mem hx (hL hz)
      have hyl : y ∈ L := Submodule.span_mono
        (Set.inter_subset_inter hbt Set.Subset.rfl) (hc m (by omega) ⟨hy, hyp⟩)
      exact L.add_mem hyl hz
  let K := LinearMap.ker f
  obtain ⟨B, _, hb, hsub, hB⟩ := build (fun i => K ⊓ F i)
    (fun _ _ h => inf_le_inf_left K (hF h)) ∅ (linearIndepOn_empty k id)
    (by simp) (n + 1) le_rfl
  have hbk : B ⊆ (K : Set V) := by
    intro x hx
    exact (hsub hx).elim False.elim (fun h => h.1)
  have he : Submodule.span k B = K := by
    have h := hB n (Nat.lt_succ_self n)
    rw [hn, inf_top_eq, Set.inter_eq_self_of_subset_left hbk] at h
    exact h
  have hb' (i : ℕ) (hi : i ≤ n) : Submodule.span k (B ∩ (F i : Set V)) = K ⊓ F i := by
    have hset : B ∩ (F i : Set V) = B ∩ ((K ⊓ F i : Submodule k V) : Set V) :=
      Set.ext fun _ => ⟨fun h => ⟨h.1, hbk h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    rw [hset]
    exact hB i (by omega)
  obtain ⟨T, hbt, ht, _, hT⟩ := build F hF B hb
    (fun i hi => by rw [he, hb' i hi]) (n + 1) le_rfl
  refine ⟨B, T, hbt, ht, he, ?_, fun i hi => ⟨hb' i hi, hT i (by omega)⟩⟩
  simpa [hn] using hT n (Nat.lt_succ_self n)
