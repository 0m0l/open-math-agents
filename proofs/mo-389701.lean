import OMAStatements.S_mo_389701

open OMA.S_mo_389701
open Finset
open scoped Classical

noncomputable def eF389701 {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Sym2 (Fin n)) :=
  univ.filter (fun e => e ∈ G.edgeSet)

lemma mem_eF389701 {n : ℕ} (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) :
    e ∈ eF389701 G ↔ e ∈ G.edgeSet := by
  simp [eF389701]

lemma eF_inj389701 {n : ℕ} {G H : SimpleGraph (Fin n)} (h : eF389701 G = eF389701 H) : G = H := by
  apply SimpleGraph.edgeSet_injective
  ext e
  rw [← mem_eF389701, ← mem_eF389701, h]

lemma nondiag_card389701 (n : ℕ) :
    (univ.filter (fun a : Sym2 (Fin n) => ¬ a.IsDiag)).card = n.choose 2 := by
  have h := Sym2.card_subtype_not_diag (α := Fin n)
  rw [Fintype.card_subtype] at h
  simpa using h

lemma card_graphs389701 (n : ℕ) :
    (univ : Finset (SimpleGraph (Fin n))).card = 2 ^ n.choose 2 := by
  have h1 : (univ : Finset (SimpleGraph (Fin n))).card =
      ((univ.filter (fun a : Sym2 (Fin n) => ¬ a.IsDiag)).powerset).card := by
    apply Finset.card_bij (fun G _ => eF389701 G)
    · intro G _
      rw [mem_powerset]
      intro e he
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rw [mem_eF389701] at he
      exact G.not_isDiag_of_mem_edgeSet he
    · intro G₁ _ G₂ _ h
      exact eF_inj389701 h
    · intro t ht
      rw [mem_powerset] at ht
      refine ⟨SimpleGraph.fromEdgeSet (t : Set (Sym2 (Fin n))), mem_univ _, ?_⟩
      ext e
      rw [mem_eF389701, SimpleGraph.edgeSet_fromEdgeSet]
      constructor
      · intro he
        exact he.1
      · intro he
        refine ⟨he, ?_⟩
        have := ht he
        rw [mem_filter] at this
        exact this.2
  rw [h1, card_powerset, nondiag_card389701]

lemma avoid_card389701 (n : ℕ) (S : Finset (Fin n)) :
    (univ.filter (fun G : SimpleGraph (Fin n) => ∀ a ∈ S, ∀ b ∉ S, ¬ G.Adj a b)).card
      * 2 ^ (S.card * (n - S.card)) ≤ 2 ^ n.choose 2 := by
  set U := univ.filter (fun a : Sym2 (Fin n) => ¬ a.IsDiag) with hU
  set C : Finset (Sym2 (Fin n)) := (S ×ˢ Sᶜ).image (fun p => s(p.1, p.2)) with hC
  have hCcard : C.card = S.card * (n - S.card) := by
    rw [hC, card_image_of_injOn, card_product, card_compl, Fintype.card_fin]
    rintro ⟨a, b⟩ hp ⟨c, d⟩ hq h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_compl] at hp hq
    simp only [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact absurd (h1 ▸ hp.1) hq.2
  have hCU : C ⊆ U := by
    intro e he
    rw [hC, mem_image] at he
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := he
    rw [mem_product, mem_compl] at hp
    rw [hU, mem_filter, Sym2.mk_isDiag_iff]
    refine ⟨mem_univ _, ?_⟩
    intro hab
    exact hp.2 (by rw [← hab]; exact hp.1)
  have hinj : (univ.filter (fun G : SimpleGraph (Fin n) => ∀ a ∈ S, ∀ b ∉ S, ¬ G.Adj a b)).card
      ≤ (powerset (U \ C)).card := by
    apply Finset.card_le_card_of_injOn (fun G => eF389701 G)
    · intro G hG
      rw [coe_filter] at hG
      simp only [mem_univ, true_and] at hG
      simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset]
      intro e he
      rw [mem_sdiff]
      constructor
      · rw [hU, mem_filter]
        rw [mem_eF389701] at he
        exact ⟨mem_univ _, G.not_isDiag_of_mem_edgeSet he⟩
      · intro hec
        rw [hC, mem_image] at hec
        obtain ⟨⟨a, b⟩, hp, rfl⟩ := hec
        rw [mem_product, mem_compl] at hp
        rw [mem_eF389701, SimpleGraph.mem_edgeSet] at he
        exact hG a hp.1 b hp.2 he
    · intro G₁ _ G₂ _ h
      exact eF_inj389701 h
  rw [card_powerset] at hinj
  calc _ ≤ 2 ^ (U \ C).card * 2 ^ (S.card * (n - S.card)) :=
        Nat.mul_le_mul_right _ hinj
    _ = 2 ^ n.choose 2 := by
        rw [← pow_add, ← hCcard, card_sdiff_add_card_eq_card hCU, hU, nondiag_card389701]

lemma small_cut389701 (n : ℕ) (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) (h : ¬ G.Connected) :
    ∃ S : Finset (Fin n), 1 ≤ S.card ∧ 2 * S.card ≤ n ∧ ∀ a ∈ S, ∀ b ∉ S, ¬ G.Adj a b := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [SimpleGraph.connected_iff] at h
  have hp : ¬ G.Preconnected := fun hp => h ⟨hp, inferInstance⟩
  simp only [SimpleGraph.Preconnected, not_forall] at hp
  obtain ⟨u, v, huv⟩ := hp
  set S0 : Finset (Fin n) := univ.filter (fun w => G.Reachable u w) with hS0
  have hu : u ∈ S0 := by simp [hS0]
  have hv : v ∉ S0 := by simp [hS0, huv]
  have hcross : ∀ a ∈ S0, ∀ b ∉ S0, ¬ G.Adj a b := by
    intro a ha b hb hab
    apply hb
    simp only [hS0, mem_filter, mem_univ, true_and] at ha ⊢
    exact ha.trans hab.reachable
  have h1 : 1 ≤ S0.card := Finset.card_pos.mpr ⟨u, hu⟩
  have h2 : 1 ≤ S0ᶜ.card := Finset.card_pos.mpr ⟨v, mem_compl.mpr hv⟩
  rw [card_compl, Fintype.card_fin] at h2
  by_cases hc : 2 * S0.card ≤ n
  · exact ⟨S0, h1, hc, hcross⟩
  · refine ⟨S0ᶜ, ?_, ?_, ?_⟩
    · rw [card_compl, Fintype.card_fin]; exact h2
    · rw [card_compl, Fintype.card_fin]; omega
    · intro a ha b hb hab
      rw [mem_compl] at ha hb
      exact hcross b (not_not.mp hb) a ha hab.symm

lemma disc_bound389701 (n : ℕ) (hn : 1 ≤ n) :
    ((univ.filter (fun G : SimpleGraph (Fin n) => ¬ G.Connected)).card : ℝ) ≤
      (2:ℝ) ^ n.choose 2 * ∑ k ∈ Icc 1 (n / 2), (n:ℝ) ^ k / (2:ℝ) ^ (k * (n - k)) := by
  have hsub : (univ.filter (fun G : SimpleGraph (Fin n) => ¬ G.Connected)) ⊆
      (Icc 1 (n / 2)).biUnion (fun k => (powersetCard k (univ : Finset (Fin n))).biUnion
        (fun S => univ.filter
          (fun G : SimpleGraph (Fin n) => ∀ a ∈ S, ∀ b ∉ S, ¬ G.Adj a b))) := by
    intro G hG
    rw [mem_filter] at hG
    obtain ⟨S, h1, h2, h3⟩ := small_cut389701 n hn G hG.2
    rw [mem_biUnion]
    refine ⟨S.card, mem_Icc.mpr ⟨h1, by omega⟩, ?_⟩
    rw [mem_biUnion]
    refine ⟨S, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩, ?_⟩
    rw [mem_filter]
    exact ⟨mem_univ _, h3⟩
  have h1 := (card_le_card hsub).trans
    (card_biUnion_le.trans (sum_le_sum fun k _ => card_biUnion_le))
  have h2 : ((univ.filter (fun G : SimpleGraph (Fin n) => ¬ G.Connected)).card : ℝ) ≤
      ∑ k ∈ Icc 1 (n / 2), ∑ S ∈ powersetCard k (univ : Finset (Fin n)),
        ((univ.filter (fun G : SimpleGraph (Fin n) => ∀ a ∈ S, ∀ b ∉ S, ¬ G.Adj a b)).card : ℝ) := by
    exact_mod_cast h1
  refine h2.trans ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun k hk => ?_
  have hk' : ∀ S ∈ powersetCard k (univ : Finset (Fin n)),
      ((univ.filter (fun G : SimpleGraph (Fin n) => ∀ a ∈ S, ∀ b ∉ S, ¬ G.Adj a b)).card : ℝ)
        ≤ (2:ℝ) ^ n.choose 2 / (2:ℝ) ^ (k * (n - k)) := by
    intro S hS
    rw [mem_powersetCard] at hS
    have := avoid_card389701 n S
    rw [hS.2] at this
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast this
  calc _ ≤ ∑ S ∈ powersetCard k (univ : Finset (Fin n)),
        (2:ℝ) ^ n.choose 2 / (2:ℝ) ^ (k * (n - k)) := sum_le_sum hk'
    _ = (n.choose k : ℝ) * ((2:ℝ) ^ n.choose 2 / (2:ℝ) ^ (k * (n - k))) := by
        rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (n : ℝ) ^ k * ((2:ℝ) ^ n.choose 2 / (2:ℝ) ^ (k * (n - k))) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast Nat.choose_le_pow n k
    _ = _ := by ring

lemma term_bound389701 (n k : ℕ) (hk : k ∈ Icc 1 (n / 2)) :
    (n:ℝ) ^ k / (2:ℝ) ^ (k * (n - k)) ≤ ((n:ℝ) / (Real.sqrt 2) ^ n) ^ k := by
  rw [mem_Icc] at hk
  have hs : (1:ℝ) ≤ Real.sqrt 2 := by
    rw [Real.one_le_sqrt]; norm_num
  have h1 : n * k ≤ 2 * (k * (n - k)) := by
    have : n ≤ 2 * (n - k) := by omega
    calc n * k ≤ 2 * (n - k) * k := Nat.mul_le_mul_right _ this
      _ = 2 * (k * (n - k)) := by ring
  have h2 : ((Real.sqrt 2) ^ n) ^ k ≤ (2:ℝ) ^ (k * (n - k)) := by
    calc ((Real.sqrt 2) ^ n) ^ k = (Real.sqrt 2) ^ (n * k) := by rw [← pow_mul]
      _ ≤ (Real.sqrt 2) ^ (2 * (k * (n - k))) := pow_le_pow_right₀ hs h1
      _ = (2:ℝ) ^ (k * (n - k)) := by
        rw [pow_mul, Real.sq_sqrt (by norm_num)]
  rw [div_pow]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity) h2

lemma disc_prob389701 (n : ℕ) (hn : 1 ≤ n) (hr : (n:ℝ) / (Real.sqrt 2) ^ n ≤ 1) :
    ((univ.filter (fun G : SimpleGraph (Fin n) => ¬ G.Connected)).card : ℝ) /
      (2:ℝ) ^ n.choose 2 ≤ (n:ℝ) ^ 2 / (Real.sqrt 2) ^ n := by
  have hT : (0:ℝ) < (2:ℝ) ^ n.choose 2 := by positivity
  rw [div_le_iff₀ hT, mul_comm]
  refine (disc_bound389701 n hn).trans ?_
  apply mul_le_mul_of_nonneg_left _ hT.le
  have hr0 : (0:ℝ) ≤ (n:ℝ) / (Real.sqrt 2) ^ n := by positivity
  calc ∑ k ∈ Icc 1 (n / 2), (n:ℝ) ^ k / (2:ℝ) ^ (k * (n - k))
      ≤ ∑ k ∈ Icc 1 (n / 2), (n:ℝ) / (Real.sqrt 2) ^ n := by
        refine sum_le_sum fun k hk => (term_bound389701 n k hk).trans ?_
        have : k ≠ 0 := by
          rw [mem_Icc] at hk; omega
        exact pow_le_of_le_one hr0 hr this
    _ = ((n / 2 : ℕ) : ℝ) * ((n:ℝ) / (Real.sqrt 2) ^ n) := by
        rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
        simp
    _ ≤ (n:ℝ) * ((n:ℝ) / (Real.sqrt 2) ^ n) := by
        apply mul_le_mul_of_nonneg_right _ hr0
        exact_mod_cast Nat.div_le_self n 2
    _ = (n:ℝ) ^ 2 / (Real.sqrt 2) ^ n := by ring

lemma good_bounds389701 (n : ℕ) :
    (2:ℝ) ^ n.choose 2 - 2 * ((univ.filter (fun G : SimpleGraph (Fin n) => ¬ G.Connected)).card : ℝ)
      ≤ (Nat.card {G : SimpleGraph (Fin n) // G.Connected ∧ Gᶜ.Connected} : ℝ) ∧
    (Nat.card {G : SimpleGraph (Fin n) // G.Connected ∧ Gᶜ.Connected} : ℝ)
      ≤ (2:ℝ) ^ n.choose 2 := by
  have hcard : Nat.card {G : SimpleGraph (Fin n) // G.Connected ∧ Gᶜ.Connected} =
      (univ.filter (fun G : SimpleGraph (Fin n) => G.Connected ∧ Gᶜ.Connected)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hT := card_graphs389701 n
  have hBA : (univ.filter (fun G : SimpleGraph (Fin n) => ¬ Gᶜ.Connected)).card ≤
      (univ.filter (fun G : SimpleGraph (Fin n) => ¬ G.Connected)).card := by
    apply card_le_card_of_injOn (fun G => Gᶜ)
    · intro G hG
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hG ⊢
      exact hG
    · intro G₁ _ G₂ _ h
      exact compl_inj_iff.mp h
  have hcov : (univ : Finset (SimpleGraph (Fin n))) ⊆
      (univ.filter (fun G : SimpleGraph (Fin n) => G.Connected ∧ Gᶜ.Connected)) ∪
        (univ.filter (fun G : SimpleGraph (Fin n) => ¬ G.Connected)) ∪
        (univ.filter (fun G : SimpleGraph (Fin n) => ¬ Gᶜ.Connected)) := by
    intro G _
    simp only [mem_union, mem_filter, mem_univ, true_and]
    tauto
  have h1 := (card_le_card hcov).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  rw [hT] at h1
  have h2 : (univ.filter (fun G : SimpleGraph (Fin n) => G.Connected ∧ Gᶜ.Connected)).card ≤
      (univ : Finset (SimpleGraph (Fin n))).card := card_filter_le _ _
  rw [hT] at h2
  rw [hcard]
  constructor
  · have : (2:ℝ) ^ n.choose 2 ≤
        ((univ.filter (fun G : SimpleGraph (Fin n) => G.Connected ∧ Gᶜ.Connected)).card : ℝ) +
        ((univ.filter (fun G : SimpleGraph (Fin n) => ¬ G.Connected)).card : ℝ) +
        ((univ.filter (fun G : SimpleGraph (Fin n) => ¬ Gᶜ.Connected)).card : ℝ) := by
      exact_mod_cast h1
    have h3 : ((univ.filter (fun G : SimpleGraph (Fin n) => ¬ Gᶜ.Connected)).card : ℝ) ≤
        ((univ.filter (fun G : SimpleGraph (Fin n) => ¬ G.Connected)).card : ℝ) := by
      exact_mod_cast hBA
    linarith
  · exact_mod_cast h2

theorem OMA.solution : type_of% @OMA.S_mo_389701.main := by
  have hs : (1:ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have e2 := tendsto_pow_const_div_const_pow_of_one_lt 2 hs
  have e1 := tendsto_pow_const_div_const_pow_of_one_lt 1 hs
  have hlow : Filter.Tendsto
      (fun n : ℕ => 1 - 2 * ((n:ℝ) ^ 2 / (Real.sqrt 2) ^ n)) Filter.atTop (nhds 1) := by
    have := (tendsto_const_nhds (x := (1:ℝ))).sub (e2.const_mul 2)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1, e1.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))]
      with n hn hr
    have hr' : (n:ℝ) / (Real.sqrt 2) ^ n ≤ 1 := by
      simpa using hr.le
    have hT : (0:ℝ) < (2:ℝ) ^ n.choose 2 := by positivity
    have hd := disc_prob389701 n hn hr'
    rw [div_le_iff₀ hT] at hd
    have hb := (good_bounds389701 n).1
    rw [le_div_iff₀ hT]
    nlinarith
  · filter_upwards with n
    have hT : (0:ℝ) < (2:ℝ) ^ n.choose 2 := by positivity
    rw [div_le_one hT]
    exact (good_bounds389701 n).2
