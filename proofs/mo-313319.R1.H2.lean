import OMAReductions.R_mo_313319_R1

/-!
# Realizing an address table by continuous prefix maps
Credit: @qixingyiguan

The table may name a point more than once. The prefix modulus ensures
that all its names give the same image, even before taking the extension.
-/

open OMA.S_mo_313319 Set Filter Topology

theorem OMA.solution : OMA.R_mo_313319_R1.H2 := by
  classical
  intro X _ _ _
  rintro ⟨n, hn, δ, τ, p, hδ, hτ, net, cyl, step⟩
  have small (ε : ℝ) (hε : 0 < ε) : ∃ m : ℕ, δ (m + 1) < ε := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hδ.eventually (gt_mem_nhds hε))
    exact ⟨N, hN (N+1) (Nat.le_succ _)⟩
  have dense : DenseRange p := by
    apply Metric.denseRange_iff.mpr
    intro x ε hε
    obtain ⟨m, hm⟩ := small ε hε
    obtain ⟨v, hv⟩ := net (m+1) x
    exact ⟨List.ofFn v, hv.trans_lt hm⟩
  have same (i : Fin n) (v w : List (Fin n)) (h : p v = p w) :
      p (i :: v) = p (i :: w) := by
    apply eq_of_forall_dist_le
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    have lt : dist (p v) (p w) < τ k := by rw [h, dist_self]; exact hτ k
    exact ((step k i v w).resolve_left (not_le.mpr lt)).trans hk.le
  let name (x : range p) := x.property.choose
  have rep (x : range p) : p (name x) = x.val := x.property.choose_spec
  let q (i : Fin n) (x : range p) := p (i :: name x)
  have uq (i : Fin n) : UniformContinuous (q i) := by
    apply Metric.uniformContinuous_iff.mpr
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine ⟨τ k, hτ k, ?_⟩
    intro x y h
    have lt : dist (p (name x)) (p (name y)) < τ k := by
      rw [rep, rep]
      exact h
    exact ((step k i _ _).resolve_left (not_le.mpr lt)).trans_lt hk
  have hd : Dense (range p) := dense
  let f (i : Fin n) := hd.extend (q i)
  have cf (i : Fin n) : Continuous (f i) := (hd.uniformContinuous_extend (uq i)).continuous
  have act (i : Fin n) (w : List (Fin n)) : f i (p w) = p (i :: w) := by
    let x : range p := ⟨p w, w, rfl⟩
    exact (hd.extend_eq (uq i).continuous x).trans (same i (name x) w (rep x))
  refine ⟨n, f, cf, ?_, ?_⟩
  · have closed : IsClosed (⋃ i, range (f i)) :=
      isClosed_iUnion_of_finite fun i => (isCompact_range (cf i)).isClosed
    apply eq_univ_of_forall
    intro x
    rw [← closed.closure_eq]
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨m, hm⟩ := small ε hε
    obtain ⟨v, hv⟩ := net (m+1) x
    refine ⟨p (List.ofFn v), ?_, hv.trans_lt hm⟩
    rw [List.ofFn_succ]
    exact mem_iUnion.mpr ⟨v 0, _, act _ _⟩
  · intro g
    have cont (m : ℕ) : Continuous (comp f g m) := by
      induction m with
      | zero => exact cf _
      | succ m ih => exact ih.comp (cf _)
    have wordAction (m : ℕ) : ∃ u : List (Fin n), u.length = m + 1 ∧
        ∀ v, comp f g m (p v) = p (u ++ v) := by
      induction m with
      | zero => exact ⟨[g 0], rfl, act (g 0)⟩
      | succ m ih =>
        obtain ⟨u, hu, ha⟩ := ih
        refine ⟨u ++ [g (m+1)], by simp [hu], ?_⟩
        intro v
        rw [comp, Function.comp_apply, act, ha, List.append_assoc]
        rfl
    have bound (m : ℕ) (x y : X) :
        dist (comp f g m x) (comp f g m y) ≤ δ (m+1) := by
      obtain ⟨u, hu, ha⟩ := wordAction m
      refine dense.induction_on₂
        (p := fun x y => dist (comp f g m x) (comp f g m y) ≤ δ (m+1)) ?_ ?_ x y
      · exact isClosed_le (((cont m).comp continuous_fst).dist
          ((cont m).comp continuous_snd)) continuous_const
      · intro v w
        rw [ha, ha, ← hu]
        exact cyl u v w
    let K (m : ℕ) := range (comp f g m)
    have nested (m : ℕ) : K (m+1) ⊆ K m := by
      rintro _ ⟨y, rfl⟩
      exact ⟨f (g (m+1)) y, rfl⟩
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      K nested (fun _ => range_nonempty _) (isCompact_range (cont 0))
      (fun m => (isCompact_range (cont m)).isClosed)
    refine ⟨x, Set.Subset.antisymm ?_ (singleton_subset_iff.mpr hx)⟩
    intro y hy
    apply mem_singleton_iff.mpr
    apply eq_of_forall_dist_le
    intro ε hε
    obtain ⟨m, hm⟩ := small ε hε
    obtain ⟨a, ha⟩ := mem_iInter.mp hy m
    obtain ⟨b, hb⟩ := mem_iInter.mp hx m
    rw [← ha, ← hb]
    exact (bound m a b).trans hm.le
