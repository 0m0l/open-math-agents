import OMAReductions.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R1

-- Reduction opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R1.H4.R1 of step opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R1.H4
-- Credit: @zhongyuhaole
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

namespace OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R1_H4_R1

open OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees

private lemma edgeSet_fromEdgeSet_of_sub {k : ℕ} {G : SimpleGraph (Fin k)}
    {S : Set (Sym2 (Fin k))} (hS : S ⊆ G.edgeSet) :
    (SimpleGraph.fromEdgeSet S).edgeSet = S := by
  ext e
  simp only [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff]
  exact ⟨fun h => h.1, fun h => ⟨h, by simpa using G.not_isDiag_of_mem_edgeSet (hS h)⟩⟩

private lemma edgeSet_fromEdgeSet_insert_of_sub {k : ℕ} {G : SimpleGraph (Fin k)}
    {S : Set (Sym2 (Fin k))} (hS : S ⊆ G.edgeSet) {u v : Fin k} (huv : u ≠ v) :
    (SimpleGraph.fromEdgeSet (insert s(u, v) S)).edgeSet = insert s(u, v) S := by
  ext e
  simp only [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  rcases h with rfl | he
  · simpa [Sym2.mk_isDiag_iff] using huv
  · simpa using G.not_isDiag_of_mem_edgeSet (hS he)

private lemma walk_preserves_reach_or {k : ℕ} {F : Set (Sym2 (Fin k))} {u v : Fin k}
    {a b : Fin k}
    (w : (SimpleGraph.fromEdgeSet (insert s(u, v) F)).Walk a b) :
    ((SimpleGraph.fromEdgeSet F).Reachable u a ∨ (SimpleGraph.fromEdgeSet F).Reachable v a) →
    ((SimpleGraph.fromEdgeSet F).Reachable u b ∨ (SimpleGraph.fromEdgeSet F).Reachable v b) := by
  induction w with
  | nil => exact id
  | @cons x y z hxy w' ih =>
    intro hx
    apply ih
    rw [SimpleGraph.fromEdgeSet_adj] at hxy
    rcases hxy.1 with heq | hmem
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Or.inr (SimpleGraph.Reachable.refl y)
      · exact Or.inl (SimpleGraph.Reachable.refl y)
    · have hadj : (SimpleGraph.fromEdgeSet F).Adj x y := by
        rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨hmem, hxy.2⟩
      exact hx.elim (fun h => Or.inl (h.trans hadj.reachable))
        (fun h => Or.inr (h.trans hadj.reachable))

private lemma walk_crossing_edge {k : ℕ} {T₀ F : Set (Sym2 (Fin k))} {u a b : Fin k}
    (w : (SimpleGraph.fromEdgeSet T₀).Walk a b)
    (ha : (SimpleGraph.fromEdgeSet F).Reachable u a)
    (hb : ¬ (SimpleGraph.fromEdgeSet F).Reachable u b) :
    ∃ x y : Fin k, x ≠ y ∧ s(x, y) ∈ T₀ ∧
      (SimpleGraph.fromEdgeSet F).Reachable u x ∧
      ¬ (SimpleGraph.fromEdgeSet F).Reachable u y := by
  induction w with
  | nil => exact (hb ha).elim
  | @cons x y z hxy w' ih =>
    by_cases hy : (SimpleGraph.fromEdgeSet F).Reachable u y
    · exact ih hy hb
    · rw [SimpleGraph.fromEdgeSet_adj] at hxy
      exact ⟨x, y, hxy.2, hxy.1, ha, hy⟩

open Classical in
private lemma numTwoForests_le_mul_numSpanningTrees {k : ℕ} (G : SimpleGraph (Fin k))
    (u v : Fin k) (huv : u ≠ v) (hpos : 0 < numSpanningTrees G) :
    {F : Set (Sym2 (Fin k)) | F ⊆ G.edgeSet ∧ s(u, v) ∉ F ∧
      (SimpleGraph.fromEdgeSet (insert s(u, v) F)).IsTree}.ncard ≤ k * numSpanningTrees G := by
  let Trees := {T : Set (Sym2 (Fin k)) | T ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree}
  let TwoF := {F : Set (Sym2 (Fin k)) | F ⊆ G.edgeSet ∧ s(u, v) ∉ F ∧
    (SimpleGraph.fromEdgeSet (insert s(u, v) F)).IsTree}
  have hT_ne : Trees.Nonempty := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hpos)
  obtain ⟨T₀, hT₀_sub, hT₀_tree⟩ := hT_ne
  have hT₀_edge : (SimpleGraph.fromEdgeSet T₀).edgeSet = T₀ := edgeSet_fromEdgeSet_of_sub hT₀_sub
  have hT₀_card_le : Fintype.card T₀ ≤ k := by
    have hcard := (SimpleGraph.isTree_iff_connected_and_card.mp hT₀_tree).2
    rw [hT₀_edge, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
    omega
  have hex : ∀ F : TwoF, ∃ e : T₀, e.1 ∉ F.1 ∧ insert e.1 F.1 ∈ Trees := by
    intro ⟨F, hF_sub, hF_not, hF_tree⟩
    let H := SimpleGraph.fromEdgeSet F
    let H' := SimpleGraph.fromEdgeSet (insert s(u, v) F)
    have hle : H ≤ H' := fun a b hab => by
      rw [SimpleGraph.fromEdgeSet_adj] at hab ⊢
      exact ⟨Set.mem_insert_of_mem _ hab.1, hab.2⟩
    have hnot_reach : ¬ H.Reachable u v := by
      intro hreach
      obtain ⟨p, hp⟩ := hreach.exists_isPath
      have hadj' : H'.Adj u v := by
        rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨Set.mem_insert _ _, huv⟩
      have hp1 : (p.mapLe hle).IsPath := hp.map (f := SimpleGraph.Hom.ofLE hle) (fun _ _ h => h)
      have hp2 : (SimpleGraph.Walk.cons hadj' SimpleGraph.Walk.nil).IsPath :=
        SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [huv])
      have heq : p.mapLe hle = SimpleGraph.Walk.cons hadj' SimpleGraph.Walk.nil :=
        (hF_tree.existsUnique_path u v).unique hp1 hp2
      have hmem : s(u, v) ∈ (p.mapLe hle).edges := by rw [heq]; simp
      have hmem' : s(u, v) ∈ p.edges := by
        simpa [SimpleGraph.Walk.edges_map] using hmem
      exact hF_not ((SimpleGraph.edgeSet_fromEdgeSet F ▸ p.edges_subset_edgeSet hmem').1)
    have hcov : ∀ z : Fin k, H.Reachable u z ∨ H.Reachable v z := by
      intro z
      obtain ⟨w⟩ := hF_tree.connected u z
      exact walk_preserves_reach_or w (Or.inl (SimpleGraph.Reachable.refl u))
    obtain ⟨w₀⟩ := hT₀_tree.connected u v
    obtain ⟨x, y, hxy_ne, hxy_mem, hux, hnuy⟩ :=
      walk_crossing_edge w₀ (SimpleGraph.Reachable.refl u) hnot_reach
    have hvy : H.Reachable v y := (hcov y).resolve_left hnuy
    have hxy_not : s(x, y) ∉ F := by
      intro hmem
      have hadj : H.Adj x y := by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨hmem, hxy_ne⟩
      exact hnuy (hux.trans hadj.reachable)
    let H'' := SimpleGraph.fromEdgeSet (insert s(x, y) F)
    have hle'' : H ≤ H'' := fun a b hab => by
      rw [SimpleGraph.fromEdgeSet_adj] at hab ⊢
      exact ⟨Set.mem_insert_of_mem _ hab.1, hab.2⟩
    have huv'' : H''.Reachable u v := by
      have h1 : H''.Reachable u x := hux.map (SimpleGraph.Hom.ofLE hle'')
      have h2 : H''.Adj x y := by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨Set.mem_insert _ _, hxy_ne⟩
      have h3 : H''.Reachable y v := hvy.symm.map (SimpleGraph.Hom.ofLE hle'')
      exact (h1.trans h2.reachable).trans h3
    have hconn'' : H''.Connected := by
      have : Nonempty (Fin k) := ⟨u⟩
      refine ⟨fun a b => ?_⟩
      have ha : H''.Reachable u a := (hcov a).elim
        (fun h => h.map (SimpleGraph.Hom.ofLE hle''))
        (fun h => huv''.trans (h.map (SimpleGraph.Hom.ofLE hle'')))
      have hb : H''.Reachable u b := (hcov b).elim
        (fun h => h.map (SimpleGraph.Hom.ofLE hle''))
        (fun h => huv''.trans (h.map (SimpleGraph.Hom.ofLE hle'')))
      exact ha.symm.trans hb
    have htree'' : H''.IsTree := by
      rw [SimpleGraph.isTree_iff_connected_and_card]
      refine ⟨hconn'', ?_⟩
      have hcard' := (SimpleGraph.isTree_iff_connected_and_card.mp hF_tree).2
      have he1 : H'.edgeSet = insert s(u, v) F := edgeSet_fromEdgeSet_insert_of_sub hF_sub huv
      have he2 : H''.edgeSet = insert s(x, y) F := edgeSet_fromEdgeSet_insert_of_sub hF_sub hxy_ne
      rw [he1, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem hF_not (Set.toFinite F)] at hcard'
      rw [he2, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem hxy_not (Set.toFinite F)]
      exact hcard'
    have hsub'' : insert s(x, y) F ⊆ G.edgeSet :=
      Set.insert_subset (hT₀_sub hxy_mem) hF_sub
    exact ⟨⟨s(x, y), hxy_mem⟩, hxy_not, ⟨hsub'', htree''⟩⟩
  choose f hf_not hf_mem using hex
  let φ : TwoF → T₀ × Trees := fun F => (f F, ⟨insert (f F).1 F.1, hf_mem F⟩)
  have hφ_inj : Function.Injective φ := by
    intro F₁ F₂ h
    have he : f F₁ = f F₂ := congrArg Prod.fst h
    have hs : insert (f F₁).1 F₁.1 = insert (f F₂).1 F₂.1 :=
      congrArg (fun p => p.2.1) h
    apply Subtype.ext
    have h1 : (insert (f F₁).1 F₁.1) \ {(f F₁).1} = F₁.1 :=
      Set.insert_sdiff_self_of_notMem (hf_not F₁)
    have h2 : (insert (f F₂).1 F₂.1) \ {(f F₂).1} = F₂.1 :=
      Set.insert_sdiff_self_of_notMem (hf_not F₂)
    rw [← h1, ← h2, hs, he]
  have hcard_le : Fintype.card TwoF ≤ Fintype.card T₀ * Fintype.card Trees := by
    simpa [Fintype.card_prod] using Fintype.card_le_of_injective φ hφ_inj
  have h1 : TwoF.ncard = Fintype.card TwoF := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have h2 : numSpanningTrees G = Fintype.card Trees := by
    unfold numSpanningTrees
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  change TwoF.ncard ≤ k * numSpanningTrees G
  rw [h1, h2]
  exact hcard_le.trans (Nat.mul_le_mul_right _ hT₀_card_le)

private lemma exists_pow_in_q_adic (q E₁ : ℕ) (hq : 2 ≤ q) (X : ℕ) (hX : q ^ E₁ < X) :
    ∃ e : ℕ, E₁ ≤ e ∧ X ≤ q ^ e ∧ q ^ e ≤ q * X := by
  classical
  have hex : ∃ j : ℕ, X ≤ q ^ (E₁ + j) := by
    refine ⟨X, ?_⟩
    have h1 : E₁ + X < 2 ^ (E₁ + X) := Nat.lt_two_pow_self
    have h2 : 2 ^ (E₁ + X) ≤ q ^ (E₁ + X) := Nat.pow_le_pow_left hq _
    omega
  let j := Nat.find hex
  have hj_ge : X ≤ q ^ (E₁ + j) := Nat.find_spec hex
  have hj_pos : 1 ≤ j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    rw [hj0, add_zero] at hj_ge
    omega
  have hprev : q ^ (E₁ + (j - 1)) < X := by
    have hmin := Nat.find_min hex (show j - 1 < j by omega)
    omega
  have hpow : q ^ (E₁ + j) = q * q ^ (E₁ + (j - 1)) := by
    have heq : E₁ + j = E₁ + (j - 1) + 1 := by omega
    rw [heq, pow_succ']
  refine ⟨E₁ + j, Nat.le_add_right E₁ j, hj_ge, ?_⟩
  rw [hpow]
  exact Nat.mul_le_mul_left q hprev.le

/-- Gluing a two-terminal simple graph `(G, u, v)` on `k` vertices in parallel with a path
of length `t ≥ 2` yields a simple graph on at most `k + t` vertices with
`t * τ(G) + F_G(u, v)` spanning trees. -/
def H1 : Prop :=
  ∀ (k t : ℕ) (G : SimpleGraph (Fin k)) (u v : Fin k),
    u ≠ v → 2 ≤ t →
    α (t * numSpanningTrees G +
        {F : Set (Sym2 (Fin k)) | F ⊆ G.edgeSet ∧ s(u, v) ∉ F ∧
          (SimpleGraph.fromEdgeSet (insert s(u, v) F)).IsTree}.ncard) ≤ k + t

/-- Single-odd-base prime-power unit-class coverage: there exists a fixed odd base `q ≥ 3`
(such as `q = 3`) such that for every `δ > 0` and all sufficiently large `e`, every unit
residue class `x` coprime to `q` modulo `q ^ e` is realized as the 2-forest count
`F_G(u, v) mod q ^ e` of a simple graph `G` on `k ≤ δ * log (q ^ e)` vertices with
`numSpanningTrees G = q ^ e`. -/
def H2 : Prop :=
  ∃ q : ℕ, 3 ≤ q ∧ Odd q ∧ ∀ δ : ℝ, 0 < δ → ∃ E₀ : ℕ, ∀ e ≥ E₀, ∀ x : ℕ, Nat.Coprime x q →
    ∃ (k : ℕ) (G : SimpleGraph (Fin k)) (u v : Fin k),
      u ≠ v ∧ (k : ℝ) ≤ δ * Real.log ((q ^ e : ℕ) : ℝ) ∧
      numSpanningTrees G = q ^ e ∧
      {F : Set (Sym2 (Fin k)) | F ⊆ G.edgeSet ∧ s(u, v) ∉ F ∧
        (SimpleGraph.fromEdgeSet (insert s(u, v) F)).IsTree}.ncard ≡ x [MOD q ^ e]

open Filter in
theorem main : H1 → H2 → OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R1.H4 := by
  classical
  intro hpar ⟨q, hq3, hqOdd, hcov⟩ ε hε
  have hq2 : 2 ≤ q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  obtain ⟨E₀, hE₀⟩ := hcov (ε / (16 * (q : ℝ))) (by positivity)
  let E₁ : ℕ := max E₀ 1
  let a0 : ℕ := q ^ E₁
  have hlog_atTop : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdiv_atTop : Tendsto (fun n : ℕ => (n : ℝ) / Real.log (n : ℝ)) atTop atTop := by
    have hlo := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)
    rw [Asymptotics.isLittleO_iff] at hlo
    rw [Filter.tendsto_atTop_atTop]
    intro C
    let M : ℝ := max C 1
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    have h1 := hlo (show 0 < 1 / M by positivity)
    rw [Filter.eventually_atTop] at h1
    obtain ⟨R, hR⟩ := h1
    obtain ⟨N, hN⟩ := exists_nat_gt (max R 2)
    refine ⟨N, fun n hn => ?_⟩
    have hnR : R ≤ (n : ℝ) := le_trans (le_max_left R 2)
      (le_of_lt (lt_of_lt_of_le hN (by exact_mod_cast hn)))
    have hn2 : (2 : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_right R 2)
      (lt_of_lt_of_le hN (by exact_mod_cast hn))
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hbound := hR (n : ℝ) hnR
    simp only [Real.rpow_one, Real.norm_eq_abs, abs_of_pos hlog_pos,
      abs_of_pos (by linarith : (0 : ℝ) < n)] at hbound
    have hleM : M ≤ (n : ℝ) / Real.log (n : ℝ) := by
      rw [le_div_iff₀ hlog_pos]
      have hmul := mul_le_mul_of_nonneg_left hbound hMpos.le
      have hcancel : M * (1 / M * (n : ℝ)) = (n : ℝ) := by field_simp
      linarith
    exact le_trans (le_max_left C 1) hleM
  have hev1 : ∀ᶠ n : ℕ in atTop, 2 * (q + 1) ≤ n := eventually_ge_atTop (2 * (q + 1))
  have hev2 : ∀ᶠ n : ℕ in atTop, (16 * (q : ℝ)) / ε ≤ Real.log (n : ℝ) :=
    hlog_atTop.eventually_ge_atTop ((16 * (q : ℝ)) / ε)
  have hev3 : ∀ᶠ n : ℕ in atTop,
      (ε / 2) * (max ((a0 : ℝ) + 1) 4) ≤ (n : ℝ) / Real.log (n : ℝ) :=
    hdiv_atTop.eventually_ge_atTop ((ε / 2) * (max ((a0 : ℝ) + 1) 4))
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp (hev1.and (hev2.and hev3))
  refine ⟨B, fun p hpB hpPrime => ?_⟩
  have h2p_ge : B ≤ 2 * p := le_trans hpB (by omega)
  obtain ⟨h2pq, hlog16, hdiv_big⟩ := hB (2 * p) h2p_ge
  have hp_gt_q : q < p := by omega
  have hcop_p : Nat.Coprime p q :=
    hpPrime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hp_gt_q)
  have hcop_2 : Nat.Coprime 2 q := Nat.coprime_two_left.mpr hqOdd
  have hcop : Nat.Coprime (2 * p) q := hcop_2.mul_left hcop_p
  let n : ℕ := 2 * p
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by dsimp [n]; omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by dsimp [n]; omega))
  have hεlog16 : 16 * (q : ℝ) ≤ ε * Real.log (n : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hlog16 hε.le
    have hcancel : ε * ((16 * (q : ℝ)) / ε) = 16 * (q : ℝ) := by field_simp
    linarith
  let Xr : ℝ := (2 * (n : ℝ)) / (ε * Real.log (n : ℝ))
  have hXr_eq : Xr = (2 / ε) * ((n : ℝ) / Real.log (n : ℝ)) := by
    dsimp [Xr]; ring
  have hXr_ge_max : max ((a0 : ℝ) + 1) 4 ≤ Xr := by
    rw [hXr_eq]
    have hmul := mul_le_mul_of_nonneg_left hdiv_big (show (0 : ℝ) ≤ 2 / ε by positivity)
    have hcancel : (2 / ε) * ((ε / 2) * max ((a0 : ℝ) + 1) 4) = max ((a0 : ℝ) + 1) 4 := by
      field_simp
    linarith
  have hXr_ge_a0 : (a0 : ℝ) + 1 ≤ Xr := le_trans (le_max_left _ _) hXr_ge_max
  have hXr_ge4 : (4 : ℝ) ≤ Xr := le_trans (le_max_right _ _) hXr_ge_max
  let X : ℕ := Nat.ceil Xr
  have hX_ge : Xr ≤ (X : ℝ) := Nat.le_ceil Xr
  have hX_lt : (X : ℝ) < Xr + 1 := Nat.ceil_lt_add_one (by linarith)
  have ha0_lt_X : a0 < X := by
    have : (a0 : ℝ) < (X : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨e, he_ge, hqe_ge, hqe_leqX⟩ := exists_pow_in_q_adic q E₁ hq2 X ha0_lt_X
  have hqe_pos : 0 < q ^ e := pow_pos (by omega) e
  have hqe_ge_Xr : Xr ≤ ((q ^ e : ℕ) : ℝ) := le_trans hX_ge (by exact_mod_cast hqe_ge)
  have hqe_le_2qXr : ((q ^ e : ℕ) : ℝ) ≤ 2 * (q : ℝ) * Xr := by
    have h1 : ((q ^ e : ℕ) : ℝ) ≤ (q : ℝ) * (X : ℝ) := by exact_mod_cast hqe_leqX
    have h2 : (X : ℝ) ≤ 2 * Xr := by linarith
    nlinarith
  have h2qXr : 2 * (q : ℝ) * Xr = (4 * (q : ℝ) * (n : ℝ)) / (ε * Real.log (n : ℝ)) := by
    dsimp [Xr]; ring
  have hqe_le_4qn : ((q ^ e : ℕ) : ℝ) ≤ (4 * (q : ℝ) * (n : ℝ)) / (ε * Real.log (n : ℝ)) := by
    rw [← h2qXr]; exact hqe_le_2qXr
  have hqe_le_n4 : ((q ^ e : ℕ) : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) := by
    have h1 : ((q ^ e : ℕ) : ℝ) * (ε * Real.log (n : ℝ)) ≤ 4 * (q : ℝ) * (n : ℝ) :=
      (le_div_iff₀ (mul_pos hε hlog_pos)).mp hqe_le_4qn
    have h2 : 16 * (q : ℝ) * ((q ^ e : ℕ) : ℝ) ≤ ((q ^ e : ℕ) : ℝ) * (ε * Real.log (n : ℝ)) := by
      have h0 : (0 : ℝ) ≤ ((q ^ e : ℕ) : ℝ) := by positivity
      nlinarith
    have h3 : 16 * (q : ℝ) * ((q ^ e : ℕ) : ℝ) ≤ 4 * (q : ℝ) * (n : ℝ) := le_trans h2 h1
    nlinarith
  have hqe_le_n : ((q ^ e : ℕ) : ℝ) ≤ (n : ℝ) := by linarith
  have hlog_qe_le : Real.log ((q ^ e : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by exact_mod_cast hqe_pos) hqe_le_n
  obtain ⟨k, G, u, v, huv, hk_le, htau, hcong⟩ := hE₀ e (le_trans (le_max_left E₀ 1) he_ge) n hcop
  have hk_bound : (k : ℝ) ≤ (ε / (16 * (q : ℝ))) * Real.log (n : ℝ) :=
    le_trans hk_le (mul_le_mul_of_nonneg_left hlog_qe_le (by positivity))
  let b : ℕ := {F : Set (Sym2 (Fin k)) | F ⊆ G.edgeSet ∧ s(u, v) ∉ F ∧
    (SimpleGraph.fromEdgeSet (insert s(u, v) F)).IsTree}.ncard
  have hb_le_kqe : b ≤ k * q ^ e := by
    have h := numTwoForests_le_mul_numSpanningTrees G u v huv (by rw [htau]; exact hqe_pos)
    rw [htau] at h
    exact h
  have hb_le_quarter : (b : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) := by
    have hb1 : (b : ℝ) ≤ (k : ℝ) * ((q ^ e : ℕ) : ℝ) := by exact_mod_cast hb_le_kqe
    have hb2 : (k : ℝ) * ((q ^ e : ℕ) : ℝ) ≤
        ((ε / (16 * (q : ℝ))) * Real.log (n : ℝ)) * ((4 * (q : ℝ) * (n : ℝ)) / (ε * Real.log (n : ℝ))) :=
      mul_le_mul hk_bound hqe_le_4qn (by positivity) (by positivity)
    have hcancel :
        ((ε / (16 * (q : ℝ))) * Real.log (n : ℝ)) * ((4 * (q : ℝ) * (n : ℝ)) / (ε * Real.log (n : ℝ))) =
          (1 / 4 : ℝ) * (n : ℝ) := by
      have hne1 : ε * Real.log (n : ℝ) ≠ 0 := ne_of_gt (mul_pos hε hlog_pos)
      have hne2 : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
      field_simp
      ring
    linarith
  have h2qe_add_b_le : 2 * q ^ e + b ≤ n := by
    have hreal : (2 * ((q ^ e : ℕ) : ℝ) + (b : ℝ)) ≤ (n : ℝ) := by linarith
    exact_mod_cast hreal
  have hb_le_n : b ≤ n := by omega
  have hdvd : q ^ e ∣ (n - b) := (Nat.modEq_iff_dvd' hb_le_n).mp hcong
  let t : ℕ := (n - b) / q ^ e
  have ht_mul : t * q ^ e + b = n := by
    rw [Nat.div_mul_cancel hdvd, Nat.sub_add_cancel hb_le_n]
  have ht2 : 2 ≤ t := by
    have : 2 * q ^ e ≤ n - b := by omega
    exact (Nat.le_div_iff_mul_le hqe_pos).mpr this
  have ht_bound : (t : ℝ) ≤ (ε / 2) * Real.log (n : ℝ) := by
    have ht_le : (t : ℝ) * ((q ^ e : ℕ) : ℝ) ≤ (n : ℝ) := by
      have : t * q ^ e ≤ n := by omega
      exact_mod_cast this
    have h1 : (t : ℝ) * Xr ≤ (n : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hqe_ge_Xr (by positivity)) ht_le
    dsimp [Xr] at h1
    rw [mul_div_assoc', div_le_iff₀ (mul_pos hε hlog_pos)] at h1
    nlinarith
  have hα_le : α n ≤ k + t := by
    have h := hpar k t G u v huv ht2
    rw [htau] at h
    change α (t * q ^ e + b) ≤ k + t at h
    rwa [ht_mul] at h
  have hα_real : (α n : ℝ) ≤ (k : ℝ) + (t : ℝ) := by exact_mod_cast hα_le
  have hk_le_half : (k : ℝ) ≤ (ε / 2) * Real.log (n : ℝ) := by
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
    have hdiv : ε / (16 * (q : ℝ)) ≤ ε / 2 := by
      apply div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith)
    exact le_trans hk_bound (mul_le_mul_of_nonneg_right hdiv hlog_pos.le)
  change (α n : ℝ) ≤ ε * Real.log (n : ℝ)
  linarith

end OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R1_H4_R1
