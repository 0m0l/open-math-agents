import FormalConjectures.ErdosProblems.«712»
/-! Katona–Nemetz–Simonovits monotonicity of Turán density (original proof: @ashnewmanjones). -/

open Filter Topology Finset

theorem OMA.solution : type_of% @Erdos712.erdos_712.variants.limit_exists := by
  classical
  intro r k
  let ex (n : ℕ) := Hypergraph.cliqueExtremalNumber n r k
  have L {n b : ℕ} {P} : Hypergraph.extremalNumber n r P ≤ b ↔
      ∀ H ⊆ (univ : Finset (Fin n)).powersetCard r, P H → #H ≤ b := by
    simp [Hypergraph.extremalNumber]
  have st (n : ℕ) (hn : r ≤ n) :
      (ex (n + 1) : ℝ) / ((n + 1).choose r : ℕ) ≤ (ex n : ℝ) / (n.choose r : ℕ) := by
    have hc : 0 < n + 1 - r := by omega
    have hk : ex (n + 1) * (n + 1 - r) ≤ (n + 1) * ex n := by
      rw [← Nat.le_div_iff_mul_le hc]
      refine L.2 fun H h1 h2 => (Nat.le_div_iff_mul_le hc).2 ?_
      have hs : #H * (n + 1 - r) = ∑ v : Fin (n + 1), #(H.filter (v ∉ ·)) := by
        simp_rw [card_filter]
        rw [sum_comm, ← smul_eq_mul, ← sum_const]
        exact sum_congr rfl fun e he => by
          rw [← card_filter, show univ.filter (· ∉ e) = eᶜ by ext; simp,
            card_compl, Fintype.card_fin, (mem_powersetCard.1 (h1 he)).2]
      rw [hs]
      refine (sum_le_sum (g := fun _ => ex n) fun v _ => ?_).trans_eq (by simp)
      let f := v.succAboveEmb
      let G := (univ.powersetCard r).filter (·.map f ∈ H)
      refine (card_le_card (t := G.image (·.map f)) fun e he => ?_).trans <|
        card_image_le.trans <| L.1 le_rfl G (filter_subset _ _) ?_
      · rw [mem_filter] at he
        obtain ⟨u, -, rfl⟩ := subset_map_iff.1 (show e ⊆ univ.map f from fun x hx =>
          let ⟨z, hz⟩ := Fin.exists_succAbove_eq fun h : x = v => he.2 (h ▸ hx)
          mem_map.2 ⟨z, mem_univ _, hz⟩)
        exact mem_image.2 ⟨u, mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _,
          by simpa using (mem_powersetCard.1 (h1 he.1)).2⟩, he.1⟩, rfl⟩
      · rintro ⟨S, hS, hSG⟩
        refine h2 ⟨S.map f, by simp [hS], fun T hT => ?_⟩
        obtain ⟨U, hU, rfl⟩ := subset_map_iff.1 (mem_powersetCard.1 hT).1
        exact (mem_filter.1 (hSG (mem_powersetCard.2 ⟨hU, by simpa using (mem_powersetCard.1 hT).2⟩))).2
    rw [div_le_div_iff₀ (by exact_mod_cast Nat.choose_pos (by omega))
      (by exact_mod_cast Nat.choose_pos hn)]
    exact_mod_cast Nat.le_of_mul_le_mul_right (show ex (n + 1) * n.choose r * (n + 1 - r) ≤
      ex n * (n + 1).choose r * (n + 1 - r) by
      nlinarith [Nat.mul_le_mul_right (n.choose r) hk, Nat.choose_mul_succ_eq n r]) hc
  let b (m : ℕ) : ℝ := (ex (m + r) : ℝ) / ((m + r).choose r : ℕ)
  have hd : BddBelow (Set.range b) := ⟨0, Set.forall_mem_range.2 fun _ => by positivity⟩
  refine ⟨⨅ m, b m, ⟨le_ciInf fun _ => by positivity, (ciInf_le hd 0).trans ?_⟩, ?_⟩
  · simpa [b] using (by exact_mod_cast L.2 fun H h1 _ => (card_le_card h1).trans_eq (by simp) :
      (ex r : ℝ) ≤ (1 : ℕ))
  · rw [← tendsto_add_atTop_iff_nat r]
    exact tendsto_atTop_ciInf (antitone_nat_of_succ_le fun m => by
      simpa only [b, Nat.succ_add] using st (m + r) (by omega)) hd
