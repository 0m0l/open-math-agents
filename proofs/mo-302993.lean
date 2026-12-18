import OMAStatements.S_mo_302993

/-!
# Nonexistence of a planar, linear, triodic, tree-like continuum

We refute the existence of a planar compact connected set that is simultaneously
linear (bijective continuous image of `[0, 1)`), triodic (contains three arcs sharing
only a branch point `p`), and tree-like (admitting arbitrarily fine open/continuous
`ε`-maps onto finite trees).

Writing `t₀` for the preimage of `p` under the continuous bijection `f : [0, 1) → X`,
pigeonhole places two of the three arc endpoints `aᵢ(1), aⱼ(1)` on the same side of `t₀`,
so their closed interval in `[0, 1) \ {t₀}` maps to a compact connected subset `K ⊆ X \ {p}`
meeting both arcs `aᵢ` and `aⱼ` while missing `p`. Thus `(range aᵢ ∪ range aⱼ) ∩ K` is
disconnected. Choosing `ε > 0` below both the gap between its two compact pieces and the
separation of `range aᵢ ∪ range aⱼ` outside neighborhoods of those pieces yields an `ε`-map
`φ : X → Y` to a finite tree whose compact connected images `φ '' A` and `φ '' K` fail
to have preconnected intersection, contradicting the hereditary unicoherence of `Y`.
-/

namespace OMA.P_mo_302993

lemma two_same_side (t0 : ℝ) (t : Fin 3 → ℝ) (hne : ∀ k : Fin 3, t k ≠ t0) :
    ∃ i j : Fin 3, i ≠ j ∧ ((t i < t0 ∧ t j < t0) ∨ (t0 < t i ∧ t0 < t j)) := by
  rcases lt_or_gt_of_ne (hne 0) with h0 | h0 <;>
    rcases lt_or_gt_of_ne (hne 1) with h1 | h1 <;>
    rcases lt_or_gt_of_ne (hne 2) with h2 | h2
  · exact ⟨0, 1, by decide, Or.inl ⟨h0, h1⟩⟩
  · exact ⟨0, 1, by decide, Or.inl ⟨h0, h1⟩⟩
  · exact ⟨0, 2, by decide, Or.inl ⟨h0, h2⟩⟩
  · exact ⟨1, 2, by decide, Or.inr ⟨h1, h2⟩⟩
  · exact ⟨1, 2, by decide, Or.inl ⟨h1, h2⟩⟩
  · exact ⟨0, 2, by decide, Or.inr ⟨h0, h2⟩⟩
  · exact ⟨0, 1, by decide, Or.inr ⟨h0, h1⟩⟩
  · exact ⟨0, 1, by decide, Or.inr ⟨h0, h1⟩⟩

lemma pos_dist_of_disjoint_compact {X : Type} [MetricSpace X] {S T : Set X}
    (hS : IsCompact S) (hT : IsCompact T) (h_disj : S ∩ T = ∅) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, ∀ y ∈ T, δ ≤ dist x y := by
  by_cases hne : (S ×ˢ T).Nonempty
  · obtain ⟨⟨x0, y0⟩, ⟨hx0, hy0⟩, hmin⟩ :=
      (hS.prod hT).exists_isMinOn hne continuous_dist.continuousOn
    have hne_xy : x0 ≠ y0 := fun h => by
      subst h
      exact (Set.eq_empty_iff_forall_notMem.mp h_disj x0) ⟨hx0, hy0⟩
    refine ⟨dist x0 y0, dist_pos.mpr hne_xy, fun x hx y hy => ?_⟩
    have hmem : (x, y) ∈ S ×ˢ T := ⟨hx, hy⟩
    exact hmin hmem
  · exact ⟨1, one_pos, fun x hx y hy => False.elim (hne ⟨(x, y), hx, hy⟩)⟩

lemma isPreconnected_union_of_mem {X : Type} [TopologicalSpace X] {A B : Set X} {p : X}
    (hA : IsPreconnected A) (hB : IsPreconnected B) (hpA : p ∈ A) (hpB : p ∈ B) :
    IsPreconnected (A ∪ B) := by
  intro U V hU hV hUV ⟨u, huAB, huU⟩ ⟨v, hvAB, hvV⟩
  rcases hUV (Or.inl hpA) with hpU | hpV
  · rcases hvAB with hvA | hvB
    · obtain ⟨w, hwA, hwUV⟩ :=
        hA U V hU hV (Set.subset_union_left.trans hUV) ⟨p, hpA, hpU⟩ ⟨v, hvA, hvV⟩
      exact ⟨w, Or.inl hwA, hwUV⟩
    · obtain ⟨w, hwB, hwUV⟩ :=
        hB U V hU hV (Set.subset_union_right.trans hUV) ⟨p, hpB, hpU⟩ ⟨v, hvB, hvV⟩
      exact ⟨w, Or.inr hwB, hwUV⟩
  · rcases huAB with huA | huB
    · obtain ⟨w, hwA, hwUV⟩ :=
        hA U V hU hV (Set.subset_union_left.trans hUV) ⟨u, huA, huU⟩ ⟨p, hpA, hpV⟩
      exact ⟨w, Or.inl hwA, hwUV⟩
    · obtain ⟨w, hwB, hwUV⟩ :=
        hB U V hU hV (Set.subset_union_right.trans hUV) ⟨u, huB, huU⟩ ⟨p, hpB, hpV⟩
      exact ⟨w, Or.inr hwB, hwUV⟩

end OMA.P_mo_302993

open OMA.P_mo_302993 OMA.S_mo_302993

theorem OMA.solution : type_of% @OMA.S_mo_302993.main := by
  rintro ⟨X, _, _, ⟨f, hf_cont, hf_bij⟩, ⟨p, a, ha_arc, ha_inter⟩, hX_tree⟩
  obtain ⟨t0, ht0⟩ := hf_bij.surjective p
  have hs : ∀ k : Fin 3, ∃ tk : J, f tk = a k oneI := fun k => hf_bij.surjective (a k oneI)
  choose t ht using hs
  have hne_val : ∀ k : Fin 3, (t k : ℝ) ≠ (t0 : ℝ) := by
    intro k h_eq
    have hk_eq : t k = t0 := Subtype.ext h_eq
    have h_img : a k oneI = a k zeroI := by
      calc
        a k oneI = f (t k) := (ht k).symm
        _ = f t0 := by rw [hk_eq]
        _ = p := ht0
        _ = a k zeroI := (ha_arc k).2.symm
    have h01 : oneI = zeroI := (ha_arc k).1.2 h_img
    have h01_real : (1 : ℝ) = 0 := congrArg Subtype.val h01
    norm_num at h01_real
  obtain ⟨i, j, hij, h_side⟩ := two_same_side (t0 : ℝ) (fun k => (t k : ℝ)) hne_val
  let u : ℝ := min (t i : ℝ) (t j : ℝ)
  let v : ℝ := max (t i : ℝ) (t j : ℝ)
  have huv : u ≤ v := min_le_max
  have hu0 : 0 ≤ u := le_min (t i).2.1 (t j).2.1
  have hv1 : v < 1 := max_lt (t i).2.2 (t j).2.2
  have ht0_notMem : (t0 : ℝ) ∉ Set.Icc u v := by
    intro hmem
    rcases h_side with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have : v < (t0 : ℝ) := max_lt hi hj
      linarith [hmem.2]
    · have : (t0 : ℝ) < u := lt_min hi hj
      linarith [hmem.1]
  let κ : Set.Icc u v → X := fun r => f ⟨r.1, ⟨hu0.trans r.2.1, r.2.2.trans_lt hv1⟩⟩
  have hκ_cont : Continuous κ := hf_cont.comp (Continuous.subtype_mk continuous_subtype_val _)
  let K : Set X := Set.range κ
  have : CompactSpace (Set.Icc u v) := isCompact_iff_compactSpace.mp isCompact_Icc
  have : ConnectedSpace (Set.Icc u v) := isConnected_iff_connectedSpace.mp (isConnected_Icc huv)
  have hK_comp : IsCompact K := isCompact_range hκ_cont
  have hK_conn : IsConnected K := isConnected_range hκ_cont
  have h_pi_K : a i oneI ∈ K := by
    refine ⟨⟨(t i : ℝ), ⟨min_le_left _ _, le_max_left _ _⟩⟩, ?_⟩
    exact (congrArg f (Subtype.ext rfl)).trans (ht i)
  have h_pj_K : a j oneI ∈ K := by
    refine ⟨⟨(t j : ℝ), ⟨min_le_right _ _, le_max_right _ _⟩⟩, ?_⟩
    exact (congrArg f (Subtype.ext rfl)).trans (ht j)
  have hp_notK : p ∉ K := by
    rintro ⟨r, hr⟩
    have hr' : f ⟨r.1, ⟨hu0.trans r.2.1, r.2.2.trans_lt hv1⟩⟩ = f t0 := hr.trans ht0.symm
    have hr_eq : (⟨r.1, ⟨hu0.trans r.2.1, r.2.2.trans_lt hv1⟩⟩ : J) = t0 := hf_bij.injective hr'
    have hval : r.1 = (t0 : ℝ) := congrArg Subtype.val hr_eq
    exact ht0_notMem (hval ▸ r.2)
  have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have : ConnectedSpace I := isConnected_iff_connectedSpace.mp (isConnected_Icc (by norm_num))
  let Ai : Set X := Set.range (a i)
  let Aj : Set X := Set.range (a j)
  let A : Set X := Ai ∪ Aj
  have hAi_comp : IsCompact Ai := isCompact_range (ha_arc i).1.1
  have hAj_comp : IsCompact Aj := isCompact_range (ha_arc j).1.1
  have hAi_conn : IsConnected Ai := isConnected_range (ha_arc i).1.1
  have hAj_conn : IsConnected Aj := isConnected_range (ha_arc j).1.1
  have hp_Ai : p ∈ Ai := ⟨zeroI, (ha_arc i).2⟩
  have hp_Aj : p ∈ Aj := ⟨zeroI, (ha_arc j).2⟩
  have hA_comp : IsCompact A := hAi_comp.union hAj_comp
  have hA_conn : IsConnected A :=
    ⟨⟨p, Or.inl hp_Ai⟩, isPreconnected_union_of_mem hAi_conn.isPreconnected hAj_conn.isPreconnected hp_Ai hp_Aj⟩
  let C0 : Set X := Ai ∩ K
  let C1 : Set X := Aj ∩ K
  have hC0_comp : IsCompact C0 := hAi_comp.inter hK_comp
  have hC1_comp : IsCompact C1 := hAj_comp.inter hK_comp
  have hx0_mem : a i oneI ∈ C0 := ⟨⟨oneI, rfl⟩, h_pi_K⟩
  have hx1_mem : a j oneI ∈ C1 := ⟨⟨oneI, rfl⟩, h_pj_K⟩
  have hC01_disj : C0 ∩ C1 = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨hxAi, hxK⟩ ⟨hxAj, _⟩
    have hxp : x ∈ Ai ∩ Aj := ⟨hxAi, hxAj⟩
    rw [ha_inter i j hij, Set.mem_singleton_iff] at hxp
    exact hp_notK (hxp ▸ hxK)
  obtain ⟨d_sep, hd_pos, hd_le⟩ := pos_dist_of_disjoint_compact hC0_comp hC1_comp hC01_disj
  let W0_in : Set X := ⋃ z ∈ C0, Metric.ball z (d_sep / 6)
  let W1_in : Set X := ⋃ z ∈ C1, Metric.ball z (d_sep / 6)
  let W0_out : Set X := ⋃ z ∈ C0, Metric.ball z (d_sep / 3)
  let W1_out : Set X := ⋃ z ∈ C1, Metric.ball z (d_sep / 3)
  have hW0_in_open : IsOpen W0_in := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hW1_in_open : IsOpen W1_in := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hW0_out_open : IsOpen W0_out := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hW1_out_open : IsOpen W1_out := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  let A' : Set X := A \ (W0_in ∪ W1_in)
  have hA'_comp : IsCompact A' := hA_comp.diff (hW0_in_open.union hW1_in_open)
  have hA'K_disj : A' ∩ K = ∅ := by
    ext x
    simp only [A', Set.mem_inter_iff, Set.mem_sdiff, Set.mem_union, Set.mem_empty_iff_false,
      iff_false, not_and]
    rintro ⟨hxA, hx_not⟩ hxK
    have hxAK : x ∈ C0 ∪ C1 := by
      rw [← Set.union_inter_distrib_right]
      exact ⟨hxA, hxK⟩
    rcases hxAK with hxC0 | hxC1
    · exact hx_not (Or.inl (Set.mem_biUnion hxC0 (Metric.mem_ball_self (by linarith))))
    · exact hx_not (Or.inr (Set.mem_biUnion hxC1 (Metric.mem_ball_self (by linarith))))
  obtain ⟨ε₁, hε₁_pos, hε₁_le⟩ := pos_dist_of_disjoint_compact hA'_comp hK_comp hA'K_disj
  let ε : ℝ := min (d_sep / 6) ε₁
  have hε : 0 < ε := lt_min (by linarith) hε₁_pos
  obtain ⟨Y, m, φ, hY_tree, hφ_cont, _, hφ_eps⟩ := hX_tree ε hε
  let : MetricSpace Y := m
  have h_preconn : IsPreconnected ((φ '' A) ∩ (φ '' K)) := by
    refine hY_tree.2.2.2 (φ '' A) (φ '' K)
      (hA_comp.image hφ_cont) (hK_comp.image hφ_cont)
      (hA_conn.image _ hφ_cont.continuousOn) (hK_conn.image _ hφ_cont.continuousOn)
  let F0 : Set Y := φ '' (A \ W0_out)
  let F1 : Set Y := φ '' (A \ W1_out)
  have hV0_open : IsOpen F0ᶜ := ((hA_comp.diff hW0_out_open).image hφ_cont).isClosed.isOpen_compl
  have hV1_open : IsOpen F1ᶜ := ((hA_comp.diff hW1_out_open).image hφ_cont).isClosed.isOpen_compl
  have h_cover : (φ '' A) ∩ (φ '' K) ⊆ F0ᶜ ∪ F1ᶜ := by
    rintro y ⟨⟨a0, ha0, rfl⟩, ⟨k0, hk0, h_eq⟩⟩
    have h_dist_ak : dist a0 k0 < ε := hφ_eps a0 k0 h_eq.symm
    have ha0_in : a0 ∈ W0_in ∪ W1_in := by
      by_contra h_out
      have h1 := hε₁_le a0 ⟨ha0, h_out⟩ k0 hk0
      have h2 : ε ≤ ε₁ := min_le_right _ _
      linarith
    rcases ha0_in with ha0_W0 | ha0_W1
    · left
      intro hyF0
      rcases hyF0 with ⟨a1, ⟨_, ha1_not⟩, ha1_eq⟩
      have h_dist_aa : dist a0 a1 < ε := hφ_eps a0 a1 ha1_eq.symm
      rw [Set.mem_iUnion₂] at ha0_W0
      rcases ha0_W0 with ⟨z0, hz0, ha0_ball⟩
      have h_tri : dist a1 z0 ≤ dist a1 a0 + dist a0 z0 := dist_triangle a1 a0 z0
      have h_ball : a1 ∈ Metric.ball z0 (d_sep / 3) := by
        rw [Metric.mem_ball] at ha0_ball ⊢
        rw [dist_comm a1 a0] at h_tri
        have h_eps_d : ε ≤ d_sep / 6 := min_le_left _ _
        linarith
      exact ha1_not (Set.mem_biUnion hz0 h_ball)
    · right
      intro hyF1
      rcases hyF1 with ⟨a1, ⟨_, ha1_not⟩, ha1_eq⟩
      have h_dist_aa : dist a0 a1 < ε := hφ_eps a0 a1 ha1_eq.symm
      rw [Set.mem_iUnion₂] at ha0_W1
      rcases ha0_W1 with ⟨z1, hz1, ha0_ball⟩
      have h_tri : dist a1 z1 ≤ dist a1 a0 + dist a0 z1 := dist_triangle a1 a0 z1
      have h_ball : a1 ∈ Metric.ball z1 (d_sep / 3) := by
        rw [Metric.mem_ball] at ha0_ball ⊢
        rw [dist_comm a1 a0] at h_tri
        have h_eps_d : ε ≤ d_sep / 6 := min_le_left _ _
        linarith
      exact ha1_not (Set.mem_biUnion hz1 h_ball)
  have h_ne0 : (((φ '' A) ∩ (φ '' K)) ∩ F0ᶜ).Nonempty := by
    refine ⟨φ (a i oneI), ⟨⟨a i oneI, Or.inl ⟨oneI, rfl⟩, rfl⟩, ⟨a i oneI, h_pi_K, rfl⟩⟩, ?_⟩
    rintro ⟨a1, ⟨_, ha1_not⟩, ha1_eq⟩
    have h_dist : dist (a i oneI) a1 < ε := hφ_eps (a i oneI) a1 ha1_eq.symm
    have h_eps_d : ε ≤ d_sep / 6 := min_le_left _ _
    have h_ball : a1 ∈ Metric.ball (a i oneI) (d_sep / 3) := by
      rw [Metric.mem_ball, dist_comm]
      linarith
    exact ha1_not (Set.mem_biUnion hx0_mem h_ball)
  have h_ne1 : (((φ '' A) ∩ (φ '' K)) ∩ F1ᶜ).Nonempty := by
    refine ⟨φ (a j oneI), ⟨⟨a j oneI, Or.inr ⟨oneI, rfl⟩, rfl⟩, ⟨a j oneI, h_pj_K, rfl⟩⟩, ?_⟩
    rintro ⟨a1, ⟨_, ha1_not⟩, ha1_eq⟩
    have h_dist : dist (a j oneI) a1 < ε := hφ_eps (a j oneI) a1 ha1_eq.symm
    have h_eps_d : ε ≤ d_sep / 6 := min_le_left _ _
    have h_ball : a1 ∈ Metric.ball (a j oneI) (d_sep / 3) := by
      rw [Metric.mem_ball, dist_comm]
      linarith
    exact ha1_not (Set.mem_biUnion hx1_mem h_ball)
  obtain ⟨y, ⟨⟨a0, ha0, rfl⟩, _⟩, hyV0, hyV1⟩ :=
    h_preconn F0ᶜ F1ᶜ hV0_open hV1_open h_cover h_ne0 h_ne1
  have ha0_W0 : a0 ∈ W0_out := by
    by_contra h_not
    exact hyV0 ⟨a0, ⟨ha0, h_not⟩, rfl⟩
  have ha0_W1 : a0 ∈ W1_out := by
    by_contra h_not
    exact hyV1 ⟨a0, ⟨ha0, h_not⟩, rfl⟩
  rw [Set.mem_iUnion₂] at ha0_W0
  rw [Set.mem_iUnion₂] at ha0_W1
  rcases ha0_W0 with ⟨z0, hz0, ha0_0⟩
  rcases ha0_W1 with ⟨z1, hz1, ha0_1⟩
  rw [Metric.mem_ball] at ha0_0 ha0_1
  have h_tri : dist z0 z1 ≤ dist z0 a0 + dist a0 z1 := dist_triangle z0 a0 z1
  rw [dist_comm z0 a0] at h_tri
  have hd_z : d_sep ≤ dist z0 z1 := hd_le z0 hz0 z1 hz1
  linarith
